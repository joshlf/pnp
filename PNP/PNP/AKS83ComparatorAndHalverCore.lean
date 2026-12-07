/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# AKS (1983) Comparator Networks, Expander `ε`-Halvers, and `ε`-Near-Sorters

This module develops the foundational comparator-network theory and `ε`-halver / separator
machinery for the logarithmic-depth sorting network construction of M. Ajtai, J. Komlós, and
E. Szemerédi (*"Sorting in `c log n` parallel steps"*, *Combinatorica* 3(1):1–19, 1983,
`doi:10.1007/bf02579338`) and its simplified bag-tree presentation (M. S. Paterson, *Algorithmica*
5:75–92, 1990; J. Seiferas, *Algorithmica* 53(3):374–384, 2009):

1. **Concrete Comparator Networks (`Section 1`):**
   - `CompLayer n` represents a single parallel layer of disjoint standard comparators `(i, j)`
     with `i < j` as an involution `partner : Fin n → Fin n`.
   - `CompNet n := List (CompLayer n)` records exact `depth` (layer count), exact `size`
     (comparator count, with `2 * N.size ≤ N.depth * n`), and deterministic evaluation `N.eval v`
     over any `[LinearOrder α]`.
   - Proves permutation preservation (`CompNet.eval_eq_comp_perm`), monotone-map commutation
     (`CompNet.eval_comp_monotone`), preservation of already-sorted inputs
     (`CompNet.eval_of_monotone`), wire-restriction (`CompNet.restrict`) for reducing power-of-two
     sorting networks to arbitrary `n`, **Knuth's Zero–One Principle**
     (`knuth_zero_one_principle`), and the **Permutation Sorting Principle**
     (`sortingNet_iff_eval_perm_eq_id`).
2. **Parallel Disjoint-Block Execution (`Section 2`):**
   - `parallelBlocks` composes independent comparator networks across any partition of `Fin n`
     into disjoint blocks indexed by `key : Fin n → Option K`, preserving the maximum depth and
     guaranteeing exact block-local evaluation (`parallelBlocks_eval_block`) and invariance of
     unassigned wires (`parallelBlocks_eval_none`).
   - `subintervalNet` embeds a comparator network on `Fin len` into a contiguous subinterval
     `[off, off + len)` of `Fin m`.
3. **König 1-Factorization and Expander-to-`ε`-Halver Construction (`Section 3`):**
   - Proves König's matching decomposition (`konig_regular_bipartite_matching_decomp`) for every
     `d`-regular bipartite multigraph on `Fin s × Fin s` via Mathlib's Hall marriage theorem.
   - Proves the **Bipartite Expander → `ε`-Halver Theorem** (`expander_to_eps_halver`): any
     `d`-regular bipartite graph with expansion `|S| + |N(S)| ≤ s → r * |S| ≤ |S| + |N(S)|`
     (in both directions) yields a depth-`d`, size-`d * s` `r`-halver (error `ε = 1 / r`).
   - Proves unconditional existence of `O(r²)`-degree `r`-halvers (`exists_eps_halver`,
     `canonicalEpsHalver`, depth `halverDepth r = 4 * r ^ 2 + 9 * r + 1`) for every `s : ℕ` and
     `r ≥ 1` via elementary pure-`ℕ` permutation-counting bounds.
4. **Iterated Halving `ε`-Near-Sorter / Separator (`Section 4`):**
   - `epsNearSort r steps m hr h` applies an initial halver on `[0, m')` (`m' = m - m % 2`)
     followed by `steps` halving rounds on both dyadic shrinking prefixes and suffixes down to
     threshold `2 * h`.
   - Proves exact depth `≤ (2 * steps + 1) * halverDepth r` and exact straggler-separation
     bounds for arbitrary downward-closed and upward-closed predicates in division-free `ℕ` form.
-/

namespace PNP.AKS83ComparatorAndHalverCore

open Finset

/-! ## Section 1: Concrete Comparator Networks and Knuth's Zero–One Principle -/

/-- A single parallel layer of disjoint standard comparators on `n` wires, encoded as an
involution `partner : Fin n → Fin n`. Fixed points (`partner i = i`) are idle wires; each
orbit `{i, j}` with `i < j` is a comparator routing `min` to `i` and `max` to `j`. -/
structure CompLayer (n : ℕ) where
  -- Partner wire of each wire `i : Fin n` (`partner i = i` means idle).
  partner : Fin n → Fin n
  -- Involution law ensuring pairs are disjoint and symmetric.
  involutive : Function.Involutive partner

namespace CompLayer

/-- The identity (empty) comparator layer on `n` wires. -/
def id (n : ℕ) : CompLayer n where
  partner := _root_.id
  involutive := fun _ => rfl

/-- A layer consisting of a single comparator between wires `a` and `b` (idle if `a = b`). -/
def single {n : ℕ} (a b : Fin n) : CompLayer n where
  partner := Equiv.swap a b
  involutive := fun x => Equiv.swap_apply_self a b x

/-- The number of active comparators in layer `L`, counted by their lower endpoint `i < partner i`. -/
def size {n : ℕ} (L : CompLayer n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i < L.partner i)).card

/-- Evaluation of a standard comparator layer `L` on a vector `v : Fin n → α`. -/
def eval {n : ℕ} {α : Type*} [LinearOrder α] (L : CompLayer n) (v : Fin n → α) : Fin n → α :=
  fun i =>
    let j := L.partner i
    if i < j then min (v i) (v j)
    else if j < i then max (v j) (v i)
    else v i

/-- The identity layer acts as the identity on all input vectors. -/
@[simp] theorem eval_id {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α) :
    (CompLayer.id n).eval v = v := by
  funext i
  simp [CompLayer.eval, CompLayer.id]

/-- The identity layer has `0` comparators. -/
@[simp] theorem size_id (n : ℕ) : (CompLayer.id n).size = 0 := by
  simp [CompLayer.size, CompLayer.id]

/-- Every comparator uses two distinct wires, so `2 * L.size ≤ n`. -/
theorem two_mul_size_le {n : ℕ} (L : CompLayer n) : 2 * L.size ≤ n := by
  let lo := Finset.univ.filter (fun i : Fin n => i < L.partner i)
  let hi := Finset.univ.filter (fun i : Fin n => L.partner i < i)
  have hdisj : Disjoint lo hi := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact lt_asymm h1 h2
  have hcard : lo.card = hi.card := by
    refine Finset.card_bij (fun i _ => L.partner i) ?_ ?_ ?_
    · intro i hi_mem
      simp only [lo, hi, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem ⊢
      rwa [L.involutive i]
    · intro i₁ _ i₂ _ h
      exact L.involutive.injective h
    · intro j hj
      refine ⟨L.partner j, ?_, L.involutive j⟩
      simp only [lo, hi, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [L.involutive j]
  have hunion : (lo ∪ hi).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, ← hcard, Fintype.card_fin] at hunion
  change 2 * lo.card ≤ n
  omega

/-- Comparator layers commute with every monotone function `f : α → β`. -/
theorem eval_comp_monotone {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (L : CompLayer n) {f : α → β} (hf : Monotone f) (v : Fin n → α) :
    L.eval (f ∘ v) = f ∘ L.eval v := by
  funext i
  simp only [CompLayer.eval, Function.comp_apply]
  split_ifs
  · exact (hf.map_min).symm
  · exact (hf.map_max).symm
  · rfl

/-- The data-dependent wire permutation induced by layer `L` on vector `v`: each comparator
`(i, j)` with `i < j` swaps `i` and `j` iff `v j < v i`. -/
def inducedPerm {n : ℕ} {α : Type*} [LinearOrder α] (L : CompLayer n) (v : Fin n → α) :
    Equiv.Perm (Fin n) where
  toFun i :=
    let j := L.partner i
    if i < j then (if v j < v i then j else i)
    else if j < i then (if v i < v j then j else i)
    else i
  invFun i :=
    let j := L.partner i
    if i < j then (if v j < v i then j else i)
    else if j < i then (if v i < v j then j else i)
    else i
  left_inv i := by
    dsimp only
    by_cases h1 : i < L.partner i
    · simp only [h1, ↓reduceIte]
      by_cases hv : v (L.partner i) < v i
      · have hinv : L.partner (L.partner i) = i := L.involutive i
        have h2 : ¬ L.partner i < i := not_lt.mpr (le_of_lt h1)
        simp only [hv, ↓reduceIte, hinv, h2, h1]
      · simp [hv, h1]
    · by_cases h2 : L.partner i < i
      · simp only [h1, h2, ↓reduceIte]
        by_cases hv : v i < v (L.partner i)
        · have hinv : L.partner (L.partner i) = i := L.involutive i
          simp only [hv, ↓reduceIte, hinv, h2]
        · simp [hv, h1, h2]
      · simp [h1, h2]
  right_inv i := by
    dsimp only
    by_cases h1 : i < L.partner i
    · simp only [h1, ↓reduceIte]
      by_cases hv : v (L.partner i) < v i
      · have hinv : L.partner (L.partner i) = i := L.involutive i
        have h2 : ¬ L.partner i < i := not_lt.mpr (le_of_lt h1)
        simp only [hv, ↓reduceIte, hinv, h2, h1]
      · simp [hv, h1]
    · by_cases h2 : L.partner i < i
      · simp only [h1, h2, ↓reduceIte]
        by_cases hv : v i < v (L.partner i)
        · have hinv : L.partner (L.partner i) = i := L.involutive i
          simp only [hv, ↓reduceIte, hinv, h2]
        · simp [hv, h1, h2]
      · simp [h1, h2]

/-- Evaluating layer `L` on `v` equals pre-composing `v` with `L.inducedPerm v`. -/
theorem eval_eq_comp_inducedPerm {n : ℕ} {α : Type*} [LinearOrder α]
    (L : CompLayer n) (v : Fin n → α) :
    L.eval v = v ∘ L.inducedPerm v := by
  funext i
  simp only [CompLayer.eval, Function.comp_apply, CompLayer.inducedPerm, Equiv.coe_fn_mk]
  by_cases h1 : i < L.partner i
  · simp only [h1, ↓reduceIte]
    by_cases hv : v (L.partner i) < v i
    · simp [hv, min_eq_right (le_of_lt hv)]
    · simp [hv, min_eq_left (not_lt.mp hv)]
  · by_cases h2 : L.partner i < i
    · simp only [h1, h2, ↓reduceIte]
      by_cases hv : v i < v (L.partner i)
      · simp [hv, max_eq_left (le_of_lt hv)]
      · simp [hv, max_eq_right (not_lt.mp hv)]
    · simp [h1, h2]

/-- Every standard comparator layer fixes every monotone vector. -/
theorem eval_of_monotone {n : ℕ} {α : Type*} [LinearOrder α]
    (L : CompLayer n) {v : Fin n → α} (hv : Monotone v) : L.eval v = v := by
  funext i
  simp only [CompLayer.eval]
  split_ifs with h1 h2
  · exact min_eq_left (hv (le_of_lt h1))
  · exact max_eq_right (hv (le_of_lt h2))
  · rfl

/-- Restricting a standard layer on `N` wires to the first `n ≤ N` wires by dropping every
comparator touching a wire `≥ n`. -/
def restrict {N : ℕ} (L : CompLayer N) (n : ℕ) (hn : n ≤ N) : CompLayer n where
  partner i :=
    if hj : (L.partner ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).val < n then
      ⟨(L.partner ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).val, hj⟩
    else i
  involutive i := by
    dsimp only
    by_cases h1 : (L.partner ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).val < n
    · rw [dite_eq_left h1]
      have heq : (⟨(L.partner ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).val,
          lt_of_lt_of_le h1 hn⟩ : Fin N) = L.partner ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ := rfl
      have hback : L.partner ⟨(L.partner ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).val,
          lt_of_lt_of_le h1 hn⟩ = ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ := by
        rw [heq, L.involutive]
      have hv : (L.partner ⟨(L.partner ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).val,
          lt_of_lt_of_le h1 hn⟩).val = i.val := congrArg Fin.val hback
      have h2 : (L.partner ⟨(L.partner ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).val,
          lt_of_lt_of_le h1 hn⟩).val < n := by rw [hv]; exact i.isLt
      rw [dite_eq_left h2]
      exact Fin.ext hv
    · rw [dite_eq_right h1, dite_eq_right h1]

/-- Pad a vector `v : Fin n → α` to `Fin N → WithTop α` with `⊤` on wires `n, ..., N - 1`. -/
def padTop {n N : ℕ} {α : Type*} (_hn : n ≤ N) (v : Fin n → α) : Fin N → WithTop α :=
  fun i => if hi : i.val < n then (v ⟨i.val, hi⟩ : WithTop α) else ⊤

/-- On `⊤`-padded inputs, a standard layer on `N` wires simulates its restriction on `n ≤ N`
wires while keeping all wires `≥ n` equal to `⊤`. -/
theorem eval_padTop {n N : ℕ} {α : Type*} [LinearOrder α]
    (L : CompLayer N) (hn : n ≤ N) (v : Fin n → α) :
    L.eval (padTop hn v) = padTop hn ((L.restrict n hn).eval v) := by
  funext i
  by_cases hi : i.val < n
  · have hpi : (⟨i.val, lt_of_lt_of_le hi hn⟩ : Fin N) = i := Fin.ext rfl
    simp only [padTop, hi, ↓reduceDIte, CompLayer.eval, CompLayer.restrict, hpi]
    by_cases hj : (L.partner i).val < n
    · simp only [hj, ↓reduceDIte]
      have hlt1 : (⟨i.val, hi⟩ : Fin n) < ⟨(L.partner i).val, hj⟩ ↔ i < L.partner i := Iff.rfl
      have hlt2 : (⟨(L.partner i).val, hj⟩ : Fin n) < ⟨i.val, hi⟩ ↔ L.partner i < i := Iff.rfl
      by_cases h1 : i < L.partner i
      · have h1' : (⟨i.val, hi⟩ : Fin n) < ⟨(L.partner i).val, hj⟩ := hlt1.mpr h1
        simp only [h1, h1', ↓reduceIte]
        rfl
      · have h1' : ¬ (⟨i.val, hi⟩ : Fin n) < ⟨(L.partner i).val, hj⟩ := mt hlt1.mp h1
        by_cases h2 : L.partner i < i
        · have h2' : (⟨(L.partner i).val, hj⟩ : Fin n) < ⟨i.val, hi⟩ := hlt2.mpr h2
          simp only [h1, h1', h2, h2', ↓reduceIte]
          rfl
        · have h2' : ¬ (⟨(L.partner i).val, hj⟩ : Fin n) < ⟨i.val, hi⟩ := mt hlt2.mp h2
          simp [h1, h1', h2, h2']
    · have h1 : i < L.partner i := by
        change i.val < (L.partner i).val
        omega
      simp [hj, h1]
  · simp only [padTop, hi, ↓reduceDIte, CompLayer.eval]
    by_cases h1 : i < L.partner i
    · have hj : ¬ (L.partner i).val < n := by
        have : i.val < (L.partner i).val := h1
        omega
      simp [h1, hj]
    · by_cases h2 : L.partner i < i
      · simp [h1, h2]
      · simp [h1, h2]

end CompLayer

/-- A concrete parallel comparator network on `n` wires is a list of parallel comparator layers. -/
abbrev CompNet (n : ℕ) := List (CompLayer n)

namespace CompNet

/-- Parallel depth (number of layers) of a comparator network. -/
def depth {n : ℕ} (N : CompNet n) : ℕ := N.length

/-- Total comparator count of a comparator network. -/
def size {n : ℕ} (N : CompNet n) : ℕ := (N.map CompLayer.size).sum

/-- Sequential evaluation of a comparator network on a vector `v : Fin n → α`. -/
def eval {n : ℕ} {α : Type*} [LinearOrder α] (N : CompNet n) (v : Fin n → α) : Fin n → α :=
  N.foldl (fun w L => L.eval w) v

/-- Evaluating the empty network returns the input unchanged. -/
@[simp] theorem eval_nil {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α) :
    CompNet.eval ([] : CompNet n) v = v := rfl

/-- Evaluating `L :: N` evaluates `L` then `N`. -/
@[simp] theorem eval_cons {n : ℕ} {α : Type*} [LinearOrder α]
    (L : CompLayer n) (N : CompNet n) (v : Fin n → α) :
    CompNet.eval (L :: N) v = CompNet.eval N (L.eval v) := rfl

/-- Evaluating the concatenation `N₁ ++ N₂` evaluates `N₁` then `N₂`. -/
@[simp] theorem eval_append {n : ℕ} {α : Type*} [LinearOrder α]
    (N₁ N₂ : CompNet n) (v : Fin n → α) :
    CompNet.eval (N₁ ++ N₂) v = CompNet.eval N₂ (CompNet.eval N₁ v) := List.foldl_append

/-- Depth of `N₁ ++ N₂` is the sum of depths. -/
@[simp] theorem depth_append {n : ℕ} (N₁ N₂ : CompNet n) :
    CompNet.depth (N₁ ++ N₂) = N₁.depth + N₂.depth := List.length_append

/-- Size of `N₁ ++ N₂` is the sum of sizes. -/
@[simp] theorem size_append {n : ℕ} (N₁ N₂ : CompNet n) :
    CompNet.size (N₁ ++ N₂) = N₁.size + N₂.size := by
  simp [CompNet.size]

/-- Every comparator network satisfies `2 * N.size ≤ N.depth * n`. -/
theorem two_mul_size_le {n : ℕ} (N : CompNet n) : 2 * N.size ≤ N.depth * n := by
  induction N with
  | nil => simp [CompNet.size, CompNet.depth]
  | cons L rest ih =>
    simp only [CompNet.size, CompNet.depth, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have hL := L.two_mul_size_le
    nlinarith

/-- Every comparator network has size at most `N.depth * (n / 2)`. -/
theorem size_le_depth_mul_half {n : ℕ} (N : CompNet n) : N.size ≤ N.depth * (n / 2) := by
  induction N with
  | nil => simp [CompNet.size, CompNet.depth]
  | cons L rest ih =>
    simp only [CompNet.size, CompNet.depth, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have hL : L.size ≤ n / 2 := by
      have := L.two_mul_size_le
      omega
    nlinarith

/-- Comparator networks commute with every monotone map `f : α → β`. -/
theorem eval_comp_monotone {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (N : CompNet n) {f : α → β} (hf : Monotone f) (v : Fin n → α) :
    N.eval (f ∘ v) = f ∘ N.eval v := by
  induction N generalizing v with
  | nil => rfl
  | cons L rest ih =>
    simp only [eval_cons, L.eval_comp_monotone hf v, ih]

/-- Every comparator network permutes its input vector. -/
theorem eval_eq_comp_perm {n : ℕ} {α : Type*} [LinearOrder α]
    (N : CompNet n) (v : Fin n → α) :
    ∃ σ : Equiv.Perm (Fin n), N.eval v = v ∘ σ := by
  induction N generalizing v with
  | nil => exact ⟨Equiv.refl _, rfl⟩
  | cons L rest ih =>
    rcases ih (L.eval v) with ⟨τ, hτ⟩
    refine ⟨L.inducedPerm v * τ, ?_⟩
    rw [eval_cons, hτ, L.eval_eq_comp_inducedPerm v]
    rfl

/-- Evaluating a comparator network preserves the count of wires satisfying any predicate `P`. -/
theorem eval_card_filter_eq {n : ℕ} {α : Type*} [LinearOrder α]
    (N : CompNet n) (v : Fin n → α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin n => P (N.eval v i))).card =
      (Finset.univ.filter (fun i : Fin n => P (v i))).card := by
  rcases N.eval_eq_comp_perm v with ⟨σ, hσ⟩
  rw [hσ]
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hj ⊢
    exact hj

/-- Every standard comparator network fixes every monotone vector. -/
theorem eval_of_monotone {n : ℕ} {α : Type*} [LinearOrder α]
    (N : CompNet n) {v : Fin n → α} (hv : Monotone v) : N.eval v = v := by
  induction N with
  | nil => rfl
  | cons L rest ih =>
    rw [eval_cons, L.eval_of_monotone hv, ih]

/-- Evaluating a comparator network on a permutation of `Fin n` yields a bijection of `Fin n`. -/
theorem eval_perm_bijective {n : ℕ} (N : CompNet n) (σ : Equiv.Perm (Fin n)) :
    Function.Bijective (N.eval σ) := by
  rcases N.eval_eq_comp_perm (σ : Fin n → Fin n) with ⟨τ, hτ⟩
  rw [hτ]
  exact σ.bijective.comp τ.bijective

/-- Restriction of a standard comparator network on `N` wires to `n ≤ N` wires. -/
def restrict {M : ℕ} (net : CompNet M) (n : ℕ) (hn : n ≤ M) : CompNet n :=
  net.map (fun L => L.restrict n hn)

/-- Restricting a network preserves its depth exactly. -/
@[simp] theorem depth_restrict {M : ℕ} (net : CompNet M) (n : ℕ) (hn : n ≤ M) :
    (net.restrict n hn).depth = net.depth := List.length_map _

/-- Evaluating a `⊤`-padded input through `net` simulates `net.restrict n hn`. -/
theorem eval_padTop {n M : ℕ} {α : Type*} [LinearOrder α]
    (net : CompNet M) (hn : n ≤ M) (v : Fin n → α) :
    net.eval (CompLayer.padTop hn v) = CompLayer.padTop hn ((net.restrict n hn).eval v) := by
  induction net generalizing v with
  | nil => rfl
  | cons L rest ih =>
    simp only [restrict, List.map_cons, eval_cons, L.eval_padTop hn v]
    exact ih ((L.restrict n hn).eval v)

end CompNet

/-- A comparator network `N` on `n` wires is a sorting network if it sorts every vector over
every `Type`-level linear order. (`IsSortingNet.eval_monotone` lifts this to any universe `Type u`.) -/
def IsSortingNet {n : ℕ} (N : CompNet n) : Prop :=
  ∀ {α : Type} [LinearOrder α] (v : Fin n → α), Monotone (N.eval v)

/-- **Knuth's Zero–One Principle:** a comparator network sorts every vector over every linear
order (in any universe) iff it sorts every Boolean vector `v : Fin n → Bool`. -/
theorem knuth_zero_one_principle_univ.{u} {n : ℕ} (N : CompNet n) :
    (∀ {α : Type u} [LinearOrder α] (v : Fin n → α), Monotone (N.eval v)) ↔
      (∀ v : Fin n → Bool, Monotone (N.eval v)) := by
  constructor
  · intro h v
    let f : Bool → ULift.{u} Bool := ULift.up
    have hf : Monotone f := fun a b hab => hab
    have hmono := h (f ∘ v)
    rw [N.eval_comp_monotone hf v] at hmono
    intro i j hij
    exact hmono hij
  · intro hbool α _ v i j hij
    by_contra hlt
    have hgt : N.eval v j < N.eval v i := not_le.mp hlt
    let f : α → Bool := fun x => decide (N.eval v i ≤ x)
    have hf : Monotone f := by
      intro a b hab
      simp only [f]
      by_cases ha : N.eval v i ≤ a
      · simp [ha, le_trans ha hab]
      · simp [ha]
    have hmono := hbool (f ∘ v) hij
    rw [N.eval_comp_monotone hf v] at hmono
    simp only [Function.comp_apply, f, le_refl, decide_true,
      decide_eq_false_iff_not.mpr (not_le.mpr hgt)] at hmono
    exact Bool.noConfusion (le_antisymm hmono (Bool.false_le true))

/-- **Knuth's Zero–One Principle:** `IsSortingNet N ↔ ∀ v : Fin n → Bool, Monotone (N.eval v)`. -/
theorem knuth_zero_one_principle {n : ℕ} (N : CompNet n) :
    IsSortingNet N ↔ ∀ v : Fin n → Bool, Monotone (N.eval v) :=
  knuth_zero_one_principle_univ.{0} N

/-- A sorting network sorts vectors over any linear order in any universe `Type u`. -/
theorem IsSortingNet.eval_monotone.{u} {n : ℕ} {N : CompNet n} (hN : IsSortingNet N)
    {α : Type u} [LinearOrder α] (v : Fin n → α) : Monotone (N.eval v) :=
  (knuth_zero_one_principle_univ.{u} N).mpr ((knuth_zero_one_principle N).mp hN) v

/-- Restricting a sorting network on `M` wires to `n ≤ M` wires yields an `n`-wire sorting
network of identical depth. -/
theorem IsSortingNet.restrict {n M : ℕ} {net : CompNet M} (hnet : IsSortingNet net) (hn : n ≤ M) :
    IsSortingNet (net.restrict n hn) := by
  rw [knuth_zero_one_principle]
  intro v i j hij
  have hmono := hnet.eval_monotone (CompLayer.padTop hn v)
    (show (⟨i.val, lt_of_lt_of_le i.isLt hn⟩ : Fin M) ≤ ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ from hij)
  rw [net.eval_padTop hn v] at hmono
  simp only [CompLayer.padTop, i.isLt, j.isLt, ↓reduceDIte] at hmono
  exact WithTop.coe_le_coe.mp hmono

/-- Every Boolean vector `v : Fin n → Bool` is `thresh ∘ σ` for a permutation `σ` and the
monotone threshold function `r ↦ decide (z ≤ r.val)`. -/
theorem exists_perm_threshold_of_bool {n : ℕ} (v : Fin n → Bool) :
    ∃ (z : ℕ) (σ : Equiv.Perm (Fin n)),
      v = (fun r : Fin n => decide (z ≤ r.val)) ∘ σ := by
  let F := Finset.univ.filter (fun i : Fin n => v i = false)
  let T := Finset.univ.filter (fun i : Fin n => v i = true)
  let z := F.card
  have hdisj : Disjoint F T := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : F ∪ T = Finset.univ := by
    ext i
    simp only [F, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases v i <;> simp
  have hcard : z + T.card = n := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  let eF : Fin z ≃ { i : Fin n // i ∈ F } := F.equivFin.symm
  let eT : Fin T.card ≃ { i : Fin n // i ∈ T } := T.equivFin.symm
  let f : Fin n → Fin n := fun r =>
    if hr : r.val < z then (eF ⟨r.val, hr⟩).val
    else (eT ⟨r.val - z, by omega⟩).val
  have hfinj : Function.Injective f := by
    intro r₁ r₂ heq
    dsimp only [f] at heq
    by_cases h1 : r₁.val < z <;> by_cases h2 : r₂.val < z
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hsub := eF.injective (Subtype.ext heq)
      exact Fin.ext (by simpa using congrArg Fin.val hsub)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hm1 : (eF ⟨r₁.val, h1⟩).val ∈ F := (eF ⟨r₁.val, h1⟩).property
      have hm2 : (eT ⟨r₂.val - z, by omega⟩).val ∈ T := (eT ⟨r₂.val - z, by omega⟩).property
      rw [heq] at hm1
      exact absurd hm1 (Finset.disjoint_right.mp hdisj hm2)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hm1 : (eT ⟨r₁.val - z, by omega⟩).val ∈ T := (eT ⟨r₁.val - z, by omega⟩).property
      have hm2 : (eF ⟨r₂.val, h2⟩).val ∈ F := (eF ⟨r₂.val, h2⟩).property
      rw [heq] at hm1
      exact absurd hm2 (Finset.disjoint_right.mp hdisj hm1)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hsub := eT.injective (Subtype.ext heq)
      have hval := congrArg Fin.val hsub
      simp only at hval
      exact Fin.ext (by omega)
  let σinv : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨z, σinv.symm, ?_⟩
  funext i
  simp only [Function.comp_apply]
  set r := σinv.symm i
  have hi : f r = i := σinv.apply_symm_apply i
  rw [← hi]
  dsimp only [f]
  by_cases hr : r.val < z
  · simp only [hr, ↓reduceDIte, show ¬ z ≤ r.val by omega, decide_false]
    have hm := (eF ⟨r.val, hr⟩).property
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  · simp only [hr, ↓reduceDIte, show z ≤ r.val by omega, decide_true]
    have hm := (eT ⟨r.val - z, by omega⟩).property
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm

/-- **Permutation Sorting Principle:** a comparator network sorts every linear order iff it maps
every permutation `σ : Equiv.Perm (Fin n)` to the identity `id : Fin n → Fin n`. -/
theorem sortingNet_iff_eval_perm_eq_id {n : ℕ} (N : CompNet n) :
    IsSortingNet N ↔ ∀ σ : Equiv.Perm (Fin n), N.eval σ = id := by
  constructor
  · intro hN σ
    have hmono : Monotone (N.eval σ) := hN (σ : Fin n → Fin n)
    have hbij : Function.Bijective (N.eval σ) := N.eval_perm_bijective σ
    have hstrict : StrictMono (N.eval σ) := hmono.strictMono_of_injective hbij.injective
    have hle : ∀ i : Fin n, i ≤ N.eval σ i := by
      intro ⟨i, hi⟩
      induction i with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk : k < n := Nat.lt_of_succ_lt hi
        have h1 : (⟨k, hk⟩ : Fin n) ≤ N.eval σ ⟨k, hk⟩ := ih hk
        have h2 : N.eval σ ⟨k, hk⟩ < N.eval σ ⟨k + 1, hi⟩ := hstrict (Nat.lt_succ_self k)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
    have hge : ∀ i : Fin n, N.eval σ i ≤ i := by
      intro i
      by_contra hlt
      have hgt : i < N.eval σ i := not_le.mp hlt
      let S := Finset.univ.filter (fun j : Fin n => i ≤ j)
      have hsub : S.image (N.eval σ) ⊆ S.erase i := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hji : i < N.eval σ j := lt_of_lt_of_le hgt (hmono hj)
        exact ⟨ne_of_gt hji, le_of_lt hji⟩
      have hc1 : (S.image (N.eval σ)).card = S.card :=
        Finset.card_image_of_injective S hbij.injective
      have hc2 : (S.erase i).card < S.card :=
        Finset.card_erase_lt_of_mem (by simp [S])
      have hc3 : (S.image (N.eval σ)).card ≤ (S.erase i).card := Finset.card_le_card hsub
      omega
    funext i
    exact le_antisymm (hge i) (hle i)
  · intro hperm
    rw [knuth_zero_one_principle]
    intro v
    rcases exists_perm_threshold_of_bool v with ⟨z, σ, rfl⟩
    have hth : Monotone (fun r : Fin n => decide (z ≤ r.val)) := by
      intro a b hab
      by_cases ha : z ≤ a.val
      · simp [ha, le_trans ha hab]
      · simp [ha]
    rw [N.eval_comp_monotone hth (σ : Fin n → Fin n), hperm σ]
    exact hth

/-! ## Section 2: Parallel Disjoint-Block Execution and Subinterval Embeddings -/

/-- The `Finset` of wires assigned to block `κ` by `key : Fin n → Option K`. -/
def blockWires {n : ℕ} {K : Type*} [DecidableEq K] (key : Fin n → Option K) (κ : K) :
    Finset (Fin n) :=
  Finset.univ.filter (fun w : Fin n => key w = some κ)

/-- Canonical order-preserving embedding of a block's local wire indices into `Fin n`. -/
def blockEmb {n : ℕ} {K : Type*} [DecidableEq K] (key : Fin n → Option K) (κ : K) :
    Fin (blockWires key κ).card ↪o Fin n :=
  (blockWires key κ).orderEmbOfFin rfl

/-- Every wire `w` with `key w = some κ` lies in the range of `blockEmb key κ`. -/
theorem exists_blockEmb_eq {n : ℕ} {K : Type*} [DecidableEq K]
    (key : Fin n → Option K) {κ : K} {w : Fin n} (hw : key w = some κ) :
    ∃ idx : Fin (blockWires key κ).card, blockEmb key κ idx = w := by
  have hmem : w ∈ (blockWires key κ : Set (Fin n)) := by
    simp [blockWires, hw]
  have hrange : Set.range (blockEmb key κ) = (blockWires key κ : Set (Fin n)) :=
    Finset.range_orderEmbOfFin (blockWires key κ) rfl
  rw [← hrange] at hmem
  exact hmem

/-- The wire `blockEmb key κ idx` has key `some κ`. -/
theorem key_blockEmb {n : ℕ} {K : Type*} [DecidableEq K]
    (key : Fin n → Option K) (κ : K) (idx : Fin (blockWires key κ).card) :
    key (blockEmb key κ idx) = some κ := by
  have hmem : blockEmb key κ idx ∈ blockWires key κ :=
    Finset.orderEmbOfFin_mem (blockWires key κ) rfl idx
  simpa [blockWires] using hmem

private noncomputable def parallelLayerPartner {n : ℕ} {K : Type*} [DecidableEq K]
    (key : Fin n → Option K) (L : (κ : K) → CompLayer (blockWires key κ).card)
    (w : Fin n) : Fin n :=
  match h : key w with
  | none => w
  | some κ => blockEmb key κ ((L κ).partner (Classical.choose (exists_blockEmb_eq key h)))

private theorem parallelLayerPartner_none {n : ℕ} {K : Type*} [DecidableEq K]
    (key : Fin n → Option K) (L : (κ : K) → CompLayer (blockWires key κ).card)
    {w : Fin n} (hw : key w = none) :
    parallelLayerPartner key L w = w := by
  unfold parallelLayerPartner
  split
  · rfl
  · rename_i κ h; rw [hw] at h; cases h

private theorem parallelLayerPartner_block {n : ℕ} {K : Type*} [DecidableEq K]
    (key : Fin n → Option K) (L : (κ : K) → CompLayer (blockWires key κ).card)
    (κ : K) (idx : Fin (blockWires key κ).card) :
    parallelLayerPartner key L (blockEmb key κ idx) = blockEmb key κ ((L κ).partner idx) := by
  unfold parallelLayerPartner
  have hkey : key (blockEmb key κ idx) = some κ := key_blockEmb key κ idx
  split
  · rename_i h; rw [hkey] at h; cases h
  · rename_i κ' h
    have hκ : κ' = κ := Option.some.inj (h.symm.trans hkey)
    subst hκ
    have hspec : blockEmb key κ' (Classical.choose (exists_blockEmb_eq key h)) =
        blockEmb key κ' idx := Classical.choose_spec (exists_blockEmb_eq key h)
    have heq := (blockEmb key κ').injective hspec
    rw [heq]

/-- Merge one comparator layer per block `κ` into a single parallel `CompLayer n`. -/
noncomputable def parallelLayer {n : ℕ} {K : Type*} [DecidableEq K]
    (key : Fin n → Option K) (L : (κ : K) → CompLayer (blockWires key κ).card) : CompLayer n where
  partner := parallelLayerPartner key L
  involutive w := by
    cases h : key w with
    | none =>
      rw [parallelLayerPartner_none key L h, parallelLayerPartner_none key L h]
    | some κ =>
      rcases exists_blockEmb_eq key h with ⟨idx, rfl⟩
      rw [parallelLayerPartner_block, parallelLayerPartner_block, (L κ).involutive]

/-- On wires inside block `κ`, `parallelLayer` partners `blockEmb key κ idx` with
`blockEmb key κ ((L κ).partner idx)`. -/
theorem parallelLayer_partner_block {n : ℕ} {K : Type*} [DecidableEq K]
    (key : Fin n → Option K) (L : (κ : K) → CompLayer (blockWires key κ).card)
    (κ : K) (idx : Fin (blockWires key κ).card) :
    (parallelLayer key L).partner (blockEmb key κ idx) = blockEmb key κ ((L κ).partner idx) :=
  parallelLayerPartner_block key L κ idx

/-- Wires with `key w = none` are fixed by `parallelLayer`. -/
theorem parallelLayer_partner_none {n : ℕ} {K : Type*} [DecidableEq K]
    (key : Fin n → Option K) (L : (κ : K) → CompLayer (blockWires key κ).card)
    {w : Fin n} (hw : key w = none) :
    (parallelLayer key L).partner w = w :=
  parallelLayerPartner_none key L hw

/-- Exact block-local evaluation of `parallelLayer`. -/
theorem parallelLayer_eval_block {n : ℕ} {K : Type*} [DecidableEq K]
    {α : Type*} [LinearOrder α]
    (key : Fin n → Option K) (L : (κ : K) → CompLayer (blockWires key κ).card)
    (v : Fin n → α) (κ : K) :
    (parallelLayer key L).eval v ∘ blockEmb key κ = (L κ).eval (v ∘ blockEmb key κ) := by
  funext idx
  simp only [Function.comp_apply, CompLayer.eval, parallelLayer_partner_block]
  have hlt1 : blockEmb key κ idx < blockEmb key κ ((L κ).partner idx) ↔ idx < (L κ).partner idx :=
    (blockEmb key κ).lt_iff_lt
  have hlt2 : blockEmb key κ ((L κ).partner idx) < blockEmb key κ idx ↔ (L κ).partner idx < idx :=
    (blockEmb key κ).lt_iff_lt
  simp only [hlt1, hlt2]

/-- Wires with `key w = none` are untouched by `parallelLayer.eval`. -/
theorem parallelLayer_eval_none {n : ℕ} {K : Type*} [DecidableEq K]
    {α : Type*} [LinearOrder α]
    (key : Fin n → Option K) (L : (κ : K) → CompLayer (blockWires key κ).card)
    (v : Fin n → α) {w : Fin n} (hw : key w = none) :
    (parallelLayer key L).eval v w = v w := by
  simp [CompLayer.eval, parallelLayer_partner_none key L hw]

/-- Parallel composition of independent networks `pat κ : CompNet (blockWires key κ).card` across
all blocks `κ : K`, padded with identity layers up to uniform depth `D`. -/
noncomputable def parallelBlocks {n : ℕ} {K : Type*} [DecidableEq K]
    (key : Fin n → Option K) (D : ℕ)
    (pat : (κ : K) → CompNet (blockWires key κ).card) : CompNet n :=
  (List.range D).map fun t =>
    parallelLayer key (fun κ => (pat κ).getD t (CompLayer.id _))

/-- `parallelBlocks` has exact depth `D`. -/
@[simp] theorem parallelBlocks_depth {n : ℕ} {K : Type*} [DecidableEq K]
    (key : Fin n → Option K) (D : ℕ)
    (pat : (κ : K) → CompNet (blockWires key κ).card) :
    (parallelBlocks key D pat).depth = D := by
  simp [parallelBlocks, CompNet.depth]

private theorem eval_map_getD_id {m : ℕ} {α : Type*} [LinearOrder α]
    (N : CompNet m) (D : ℕ) (hD : N.depth ≤ D) (v : Fin m → α) :
    CompNet.eval ((List.range D).map (fun t => N.getD t (CompLayer.id m))) v = N.eval v := by
  induction D generalizing N v with
  | zero =>
    have hnil : N = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hD)
    subst hnil
    rfl
  | succ D ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, CompNet.eval_append]
    cases lt_or_eq_of_le hD with
    | inl hlt =>
      have hle : N.depth ≤ D := Nat.lt_succ_iff.mp hlt
      rw [ih N hle v]
      have hge : N.length ≤ D := hle
      have hget : N.getD D (CompLayer.id m) = CompLayer.id m := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rw [hget]
      simp [CompNet.eval]
    | inr heq =>
      have hlen : N.length = D + 1 := heq
      have hne : N ≠ [] := by intro h; simp [h] at hlen
      have hdrop : N = N.dropLast ++ [N.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hdlen : N.dropLast.length = D := by
        rw [List.length_dropLast, hlen]; omega
      have hpref : (List.range D).map (fun t => N.getD t (CompLayer.id m)) =
          (List.range D).map (fun t => N.dropLast.getD t (CompLayer.id m)) := by
        refine List.map_congr_left fun t ht => ?_
        have htD : t < D := List.mem_range.mp ht
        have ht1 : t < N.dropLast.length := by omega
        have ht2 : t < N.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem ht2, List.getElem?_eq_getElem ht1]
        simp [List.getElem_dropLast ht1]
      rw [hpref, ih N.dropLast (by simp [CompNet.depth, hdlen]) v]
      have hlast : N.getD D (CompLayer.id m) = N.getLast hne := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : D < N.length)]
        simp only [Option.getD_some, List.getLast_eq_getElem]
        congr 1
        omega
      rw [hlast]
      conv_rhs => rw [hdrop]
      simp [CompNet.eval_append]

/-- Exact block-local evaluation of `parallelBlocks` when every block has depth `≤ D`. -/
theorem parallelBlocks_eval_block {n : ℕ} {K : Type*} [DecidableEq K]
    {α : Type*} [LinearOrder α]
    (key : Fin n → Option K) (D : ℕ)
    (pat : (κ : K) → CompNet (blockWires key κ).card)
    (hD : ∀ κ, (pat κ).depth ≤ D)
    (v : Fin n → α) (κ : K) :
    (parallelBlocks key D pat).eval v ∘ blockEmb key κ = (pat κ).eval (v ∘ blockEmb key κ) := by
  have hstep : ∀ (ts : List ℕ) (u : Fin n → α),
      CompNet.eval (ts.map fun t => parallelLayer key (fun κ' => (pat κ').getD t (CompLayer.id _))) u ∘
        blockEmb key κ =
      CompNet.eval (ts.map fun t => (pat κ).getD t (CompLayer.id _)) (u ∘ blockEmb key κ) := by
    intro ts
    induction ts with
    | nil => intro u; rfl
    | cons t rest ih =>
      intro u
      simp only [List.map_cons, CompNet.eval_cons]
      rw [ih, parallelLayer_eval_block]
  rw [parallelBlocks, hstep (List.range D) v, eval_map_getD_id (pat κ) D (hD κ)]

/-- Wires with `key w = none` are unchanged by `parallelBlocks`. -/
theorem parallelBlocks_eval_none {n : ℕ} {K : Type*} [DecidableEq K]
    {α : Type*} [LinearOrder α]
    (key : Fin n → Option K) (D : ℕ)
    (pat : (κ : K) → CompNet (blockWires key κ).card)
    (v : Fin n → α) {w : Fin n} (hw : key w = none) :
    (parallelBlocks key D pat).eval v w = v w := by
  have hstep : ∀ (ts : List ℕ) (u : Fin n → α),
      CompNet.eval (ts.map fun t => parallelLayer key (fun κ' => (pat κ').getD t (CompLayer.id _))) u w =
        u w := by
    intro ts
    induction ts with
    | nil => intro u; rfl
    | cons t rest ih =>
      intro u
      simp only [List.map_cons, CompNet.eval_cons]
      rw [ih, parallelLayer_eval_none key _ u hw]
  exact hstep (List.range D) v

/-- Embed a single layer `L : CompLayer len` onto the contiguous subinterval `[off, off + len)`
of `Fin m`. -/
def subintervalLayer {m : ℕ} (off len : ℕ) (hlen : off + len ≤ m) (L : CompLayer len) :
    CompLayer m where
  partner i :=
    if hi : off ≤ i.val ∧ i.val < off + len then
      let q := L.partner ⟨i.val - off, by omega⟩
      ⟨off + q.val, by omega⟩
    else i
  involutive i := by
    dsimp only
    by_cases h1 : off ≤ i.val ∧ i.val < off + len
    · rw [dite_eq_left h1]
      have h2 : off ≤ off + (L.partner ⟨i.val - off, by omega⟩).val ∧
          off + (L.partner ⟨i.val - off, by omega⟩).val < off + len :=
        ⟨Nat.le_add_right _ _, by omega⟩
      rw [dite_eq_left h2]
      have hsub : (⟨off + (L.partner ⟨i.val - off, by omega⟩).val - off, by omega⟩ : Fin len) =
          L.partner ⟨i.val - off, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel_left off _)
      have hback : L.partner ⟨off + (L.partner ⟨i.val - off, by omega⟩).val - off, by omega⟩ =
          ⟨i.val - off, by omega⟩ := by
        rw [hsub]; exact L.involutive _
      apply Fin.ext
      change off + (L.partner ⟨off + (L.partner ⟨i.val - off, by omega⟩).val - off, by omega⟩).val =
        i.val
      rw [hback]
      change off + (i.val - off) = i.val
      omega
    · rw [dite_eq_right h1, dite_eq_right h1]

/-- Embed a comparator network `N : CompNet len` onto the contiguous subinterval `[off, off + len)`
of `Fin m`. -/
def subintervalNet {m : ℕ} (off len : ℕ) (hlen : off + len ≤ m) (N : CompNet len) : CompNet m :=
  N.map (subintervalLayer off len hlen)

/-- `subintervalNet` preserves depth. -/
@[simp] theorem subintervalNet_depth {m : ℕ} (off len : ℕ) (hlen : off + len ≤ m)
    (N : CompNet len) : (subintervalNet off len hlen N).depth = N.depth := List.length_map _

/-- Slice a vector `v : Fin m → α` to the contiguous subinterval `[off, off + len)`. -/
def sliceVec {m : ℕ} {α : Type*} (off len : ℕ) (hlen : off + len ≤ m) (v : Fin m → α) :
    Fin len → α :=
  fun i => v ⟨off + i.val, by omega⟩

/-- Inside `[off, off + len)`, `subintervalLayer` agrees with `L` on `sliceVec`. -/
theorem subintervalLayer_eval_in {m : ℕ} {α : Type*} [LinearOrder α]
    (off len : ℕ) (hlen : off + len ≤ m) (L : CompLayer len) (v : Fin m → α) (i : Fin len) :
    (subintervalLayer off len hlen L).eval v ⟨off + i.val, by omega⟩ =
      L.eval (sliceVec off len hlen v) i := by
  have hi : off ≤ off + i.val ∧ off + i.val < off + len := ⟨Nat.le_add_right _ _, by omega⟩
  have hsub : (⟨off + i.val - off, by omega⟩ : Fin len) = i :=
    Fin.ext (Nat.add_sub_cancel_left off i.val)
  have hp : (subintervalLayer off len hlen L).partner ⟨off + i.val, by omega⟩ =
      ⟨off + (L.partner i).val, by omega⟩ := by
    apply Fin.ext
    dsimp only [subintervalLayer]
    rw [dite_eq_left hi]
    change off + (L.partner ⟨off + i.val - off, by omega⟩).val = off + (L.partner i).val
    rw [hsub]
  simp only [CompLayer.eval, hp, sliceVec]
  have hlt1 : (⟨off + i.val, by omega⟩ : Fin m) < ⟨off + (L.partner i).val, by omega⟩ ↔
      i < L.partner i := by
    change off + i.val < off + (L.partner i).val ↔ i.val < (L.partner i).val
    omega
  have hlt2 : (⟨off + (L.partner i).val, by omega⟩ : Fin m) < ⟨off + i.val, by omega⟩ ↔
      L.partner i < i := by
    change off + (L.partner i).val < off + i.val ↔ (L.partner i).val < i.val
    omega
  simp only [hlt1, hlt2]

/-- Outside `[off, off + len)`, `subintervalLayer` leaves every wire unchanged. -/
theorem subintervalLayer_eval_out {m : ℕ} {α : Type*} [LinearOrder α]
    (off len : ℕ) (hlen : off + len ≤ m) (L : CompLayer len) (v : Fin m → α)
    (i : Fin m) (hi : ¬ (off ≤ i.val ∧ i.val < off + len)) :
    (subintervalLayer off len hlen L).eval v i = v i := by
  have hp : (subintervalLayer off len hlen L).partner i = i := by
    simp [subintervalLayer, hi]
  simp [CompLayer.eval, hp]

/-- Inside `[off, off + len)`, `subintervalNet` evaluates `N` on `sliceVec`. -/
theorem subintervalNet_eval_in {m : ℕ} {α : Type*} [LinearOrder α]
    (off len : ℕ) (hlen : off + len ≤ m) (N : CompNet len) (v : Fin m → α) (i : Fin len) :
    (subintervalNet off len hlen N).eval v ⟨off + i.val, by omega⟩ =
      N.eval (sliceVec off len hlen v) i := by
  induction N generalizing v with
  | nil => rfl
  | cons L rest ih =>
    change CompNet.eval (subintervalLayer off len hlen L :: subintervalNet off len hlen rest) v _ = _
    rw [CompNet.eval_cons, CompNet.eval_cons, ih]
    congr 1
    funext j
    exact subintervalLayer_eval_in off len hlen L v j

/-- Outside `[off, off + len)`, `subintervalNet` leaves every wire unchanged. -/
theorem subintervalNet_eval_out {m : ℕ} {α : Type*} [LinearOrder α]
    (off len : ℕ) (hlen : off + len ≤ m) (N : CompNet len) (v : Fin m → α)
    (i : Fin m) (hi : ¬ (off ≤ i.val ∧ i.val < off + len)) :
    (subintervalNet off len hlen N).eval v i = v i := by
  induction N generalizing v with
  | nil => rfl
  | cons L rest ih =>
    change CompNet.eval (subintervalLayer off len hlen L :: subintervalNet off len hlen rest) v i = _
    rw [CompNet.eval_cons, ih, subintervalLayer_eval_out off len hlen L v i hi]

/-- `subintervalNet` preserves the count of wires satisfying `P` inside `[off, off + len)`. -/
theorem subintervalNet_card_filter_slice {m : ℕ} {α : Type*} [LinearOrder α]
    (off len : ℕ) (hlen : off + len ≤ m) (N : CompNet len) (v : Fin m → α)
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin len =>
      P ((subintervalNet off len hlen N).eval v ⟨off + i.val, by omega⟩))).card =
    (Finset.univ.filter (fun i : Fin len => P (v ⟨off + i.val, by omega⟩))).card := by
  have heq : Finset.univ.filter (fun i : Fin len =>
      P ((subintervalNet off len hlen N).eval v ⟨off + i.val, by omega⟩)) =
      Finset.univ.filter (fun i : Fin len => P (N.eval (sliceVec off len hlen v) i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, subintervalNet_eval_in]
  rw [heq]
  exact N.eval_card_filter_eq (sliceVec off len hlen v) P

/-! ## Section 3: König 1-Factorization and Expander-to-`ε`-Halver Construction -/

/-- Left-half wire index `i : Fin s` embedded into `Fin (2 * s)`. -/
def leftWire {s : ℕ} (i : Fin s) : Fin (2 * s) :=
  ⟨i.val, by omega⟩

/-- Right-half wire index `j : Fin s` embedded into `Fin (2 * s)`. -/
def rightWire {s : ℕ} (j : Fin s) : Fin (2 * s) :=
  ⟨s + j.val, by omega⟩

/-- Every left wire is strictly smaller than every right wire. -/
theorem leftWire_lt_rightWire {s : ℕ} (i j : Fin s) : leftWire i < rightWire j := by
  change i.val < s + j.val
  omega

/-- A comparator network `N` on `2 * s` wires is an `(1 / r)`-halver (written `IsEpsHalver r N`
in division-free `ℕ` form) if for every `0–1` input with `k ≤ s` falses, at most `k / r` falses
remain in the right half, and symmetrically for trues in the left half. -/
def IsEpsHalver {s : ℕ} (r : ℕ) (N : CompNet (2 * s)) : Prop :=
  (∀ v : Fin (2 * s) → Bool,
    (Finset.univ.filter (fun i : Fin (2 * s) => v i = false)).card ≤ s →
    r * (Finset.univ.filter (fun j : Fin s => N.eval v (rightWire j) = false)).card ≤
      (Finset.univ.filter (fun i : Fin (2 * s) => v i = false)).card) ∧
  (∀ v : Fin (2 * s) → Bool,
    (Finset.univ.filter (fun i : Fin (2 * s) => v i = true)).card ≤ s →
    r * (Finset.univ.filter (fun i : Fin s => N.eval v (leftWire i) = true)).card ≤
      (Finset.univ.filter (fun i : Fin (2 * s) => v i = true)).card)

/-- Rational-form restatement of `IsEpsHalver r N` with `ε = (1 : ℚ) / r`. -/
theorem IsEpsHalver.rat_bound {s r : ℕ} {N : CompNet (2 * s)} (hN : IsEpsHalver r N)
    (hr : 0 < r) (v : Fin (2 * s) → Bool)
    (hk : (Finset.univ.filter (fun i : Fin (2 * s) => v i = false)).card ≤ s) :
    ((Finset.univ.filter (fun j : Fin s => N.eval v (rightWire j) = false)).card : ℚ) ≤
      (1 / (r : ℚ)) * ((Finset.univ.filter (fun i : Fin (2 * s) => v i = false)).card : ℚ) := by
  have h1 := hN.1 v hk
  have hrq : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr
  have hq : ((r : ℚ) *
      ((Finset.univ.filter (fun j : Fin s => N.eval v (rightWire j) = false)).card : ℚ)) ≤
      ((Finset.univ.filter (fun i : Fin (2 * s) => v i = false)).card : ℚ) := by
    exact_mod_cast h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hrq]
  exact hq

/-- Splitting a filter count on `Fin (2 * s)` into left-half and right-half counts. -/
theorem card_filter_two_mul {s : ℕ} (P : Fin (2 * s) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun i : Fin s => P (leftWire i))).card +
      (Finset.univ.filter (fun j : Fin s => P (rightWire j))).card := by
  let L := Finset.univ.filter (fun i : Fin (2 * s) => P i ∧ i.val < s)
  let R := Finset.univ.filter (fun i : Fin (2 * s) => P i ∧ s ≤ i.val)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  have hunion : L ∪ R = Finset.univ.filter P := by
    ext i
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hi : i.val < s
      · exact Or.inl ⟨h, hi⟩
      · exact Or.inr ⟨h, not_lt.mp hi⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2.2⟩) ?_ ?_ ?_
    · intro i hi
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨leftWire i, ?_, by ext; rfl⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi, i.isLt⟩
  · refine Finset.card_bij (fun i _ => ⟨i.val - s, by
        have hlt := i.isLt; omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have heq : rightWire ⟨i.val - s, by have := i.isLt; omega⟩ = i := by
        ext; simp only [rightWire]; omega
      rw [heq]; exact hi.1
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv := congrArg Fin.val h
      simp only at hv
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨rightWire j, ?_, by ext; simp [rightWire]⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hj, Nat.le_add_right s j.val⟩

/-- Unified downward-closed predicate bound on the right half of an `r`-halver (covering both
`q ≤ s` and `q > s` in one division-free `ℕ` inequality). -/
theorem IsEpsHalver.downward_right_bound {s r : ℕ} {α : Type*} [LinearOrder α]
    {N : CompNet (2 * s)} (hN : IsEpsHalver r N) (_hr : 1 ≤ r) (v : Fin (2 * s) → α)
    (φ : α → Prop) [DecidablePred φ]
    (hdown : ∀ x y, x ≤ y → φ y → φ x) :
    let q := (Finset.univ.filter (fun i : Fin (2 * s) => φ (v i))).card
    r * (Finset.univ.filter (fun j : Fin s => φ (N.eval v (rightWire j)))).card ≤
      min q s + r * (q - s) := by
  intro q
  let f : α → Bool := fun x => !decide (φ x)
  have hf : Monotone f := by
    intro a b hab
    simp only [f]
    by_cases hb : φ b
    · have ha : φ a := hdown a b hab hb
      simp [ha, hb]
    · simp [hb]
  have hcomp := N.eval_comp_monotone hf v
  have hq_eq : (Finset.univ.filter (fun i : Fin (2 * s) => (f ∘ v) i = false)).card = q := by
    congr 1; ext i; simp [f]
  have hright_eq :
      (Finset.univ.filter (fun j : Fin s => φ (N.eval v (rightWire j)))).card =
      (Finset.univ.filter (fun j : Fin s => N.eval (f ∘ v) (rightWire j) = false)).card := by
    rw [hcomp]
    congr 1; ext j; simp [f]
  rw [hright_eq]
  by_cases hqs : q ≤ s
  · rw [min_eq_left hqs, Nat.sub_eq_zero_of_le hqs, Nat.mul_zero, Nat.add_zero]
    have := hN.1 (f ∘ v) (by rwa [hq_eq])
    rwa [hq_eq] at this
  · push Not at hqs
    rw [min_eq_right (le_of_lt hqs)]
    let cntT := (Finset.univ.filter (fun i : Fin (2 * s) => (f ∘ v) i = true)).card
    have hsum : q + cntT = 2 * s := by
      have h1 : (Finset.univ.filter (fun i : Fin (2 * s) => (f ∘ v) i = false)).card +
          (Finset.univ.filter (fun i : Fin (2 * s) => (f ∘ v) i = true)).card = 2 * s := by
        rw [← Finset.card_union_of_disjoint]
        · convert Finset.card_fin (2 * s)
          ext i; cases (f ∘ v) i <;> simp
        · rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
      rwa [hq_eq] at h1
    have hcntT_le : cntT ≤ s := by omega
    have hleftT := hN.2 (f ∘ v) hcntT_le
    have hsplitF := card_filter_two_mul (fun i : Fin (2 * s) => N.eval (f ∘ v) i = false)
    have htotF := N.eval_card_filter_eq (f ∘ v) (fun b => b = false)
    rw [hq_eq] at htotF
    have hleft_sum :
        (Finset.univ.filter (fun i : Fin s => N.eval (f ∘ v) (leftWire i) = false)).card +
        (Finset.univ.filter (fun i : Fin s => N.eval (f ∘ v) (leftWire i) = true)).card = s := by
      rw [← Finset.card_union_of_disjoint]
      · convert Finset.card_fin s
        ext i; cases N.eval (f ∘ v) (leftWire i) <;> simp
      · rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have hright_sub :
        (Finset.univ.filter (fun j : Fin s => N.eval (f ∘ v) (rightWire j) = false)).card =
        (q - s) + (Finset.univ.filter (fun i : Fin s => N.eval (f ∘ v) (leftWire i) = true)).card := by
      omega
    rw [hright_sub, mul_add]
    have hleftT' : r * (Finset.univ.filter (fun i : Fin s => N.eval (f ∘ v) (leftWire i) = true)).card ≤ s :=
      le_trans hleftT hcntT_le
    omega

/-- Unified upward-closed predicate bound on the left half of an `r`-halver (covering both
`q ≤ s` and `q > s` in one division-free `ℕ` inequality). -/
theorem IsEpsHalver.upward_left_bound {s r : ℕ} {α : Type*} [LinearOrder α]
    {N : CompNet (2 * s)} (hN : IsEpsHalver r N) (_hr : 1 ≤ r) (v : Fin (2 * s) → α)
    (ψ : α → Prop) [DecidablePred ψ]
    (hup : ∀ x y, x ≤ y → ψ x → ψ y) :
    let q := (Finset.univ.filter (fun i : Fin (2 * s) => ψ (v i))).card
    r * (Finset.univ.filter (fun i : Fin s => ψ (N.eval v (leftWire i)))).card ≤
      min q s + r * (q - s) := by
  intro q
  let f : α → Bool := fun x => decide (ψ x)
  have hf : Monotone f := by
    intro a b hab
    simp only [f]
    by_cases ha : ψ a
    · have hb : ψ b := hup a b hab ha
      simp [ha, hb]
    · simp [ha]
  have hcomp := N.eval_comp_monotone hf v
  have hq_eq : (Finset.univ.filter (fun i : Fin (2 * s) => (f ∘ v) i = true)).card = q := by
    congr 1; ext i; simp [f]
  have hleft_eq :
      (Finset.univ.filter (fun i : Fin s => ψ (N.eval v (leftWire i)))).card =
      (Finset.univ.filter (fun i : Fin s => N.eval (f ∘ v) (leftWire i) = true)).card := by
    rw [hcomp]
    congr 1; ext i; simp [f]
  rw [hleft_eq]
  by_cases hqs : q ≤ s
  · rw [min_eq_left hqs, Nat.sub_eq_zero_of_le hqs, Nat.mul_zero, Nat.add_zero]
    have := hN.2 (f ∘ v) (by rwa [hq_eq])
    rwa [hq_eq] at this
  · push Not at hqs
    rw [min_eq_right (le_of_lt hqs)]
    let cntF := (Finset.univ.filter (fun i : Fin (2 * s) => (f ∘ v) i = false)).card
    have hsum : cntF + q = 2 * s := by
      have h1 : (Finset.univ.filter (fun i : Fin (2 * s) => (f ∘ v) i = false)).card +
          (Finset.univ.filter (fun i : Fin (2 * s) => (f ∘ v) i = true)).card = 2 * s := by
        rw [← Finset.card_union_of_disjoint]
        · convert Finset.card_fin (2 * s)
          ext i; cases (f ∘ v) i <;> simp
        · rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
      rwa [hq_eq] at h1
    have hcntF_le : cntF ≤ s := by omega
    have hrightF := hN.1 (f ∘ v) hcntF_le
    have hsplitT := card_filter_two_mul (fun i : Fin (2 * s) => N.eval (f ∘ v) i = true)
    have htotT := N.eval_card_filter_eq (f ∘ v) (fun b => b = true)
    rw [hq_eq] at htotT
    have hright_sum :
        (Finset.univ.filter (fun j : Fin s => N.eval (f ∘ v) (rightWire j) = false)).card +
        (Finset.univ.filter (fun j : Fin s => N.eval (f ∘ v) (rightWire j) = true)).card = s := by
      rw [← Finset.card_union_of_disjoint]
      · convert Finset.card_fin s
        ext j; cases N.eval (f ∘ v) (rightWire j) <;> simp
      · rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have hleft_sub :
        (Finset.univ.filter (fun i : Fin s => N.eval (f ∘ v) (leftWire i) = true)).card =
        (q - s) + (Finset.univ.filter (fun j : Fin s => N.eval (f ∘ v) (rightWire j) = false)).card := by
      omega
    rw [hleft_sub, mul_add]
    have hrightF' : r * (Finset.univ.filter (fun j : Fin s => N.eval (f ∘ v) (rightWire j) = false)).card ≤ s :=
      le_trans hrightF hcntF_le
    omega

/-- A single bipartite matching layer on `2 * s` wires determined by `σ : Equiv.Perm (Fin s)`,
comparing `leftWire i` with `rightWire (σ i)`. -/
def matchingLayer {s : ℕ} (σ : Equiv.Perm (Fin s)) : CompLayer (2 * s) where
  partner w :=
    if hw : w.val < s then rightWire (σ ⟨w.val, hw⟩)
    else leftWire (σ.symm ⟨w.val - s, by omega⟩)
  involutive w := by
    dsimp only
    by_cases hw : w.val < s
    · simp only [hw, ↓reduceDIte, rightWire]
      have hge : ¬ s + (σ ⟨w.val, hw⟩).val < s := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
      ext
      simp [leftWire]
    · simp only [hw, ↓reduceDIte, leftWire]
      have hlt : (σ.symm ⟨w.val - s, by omega⟩).val < s := (σ.symm _).isLt
      simp only [hlt, ↓reduceDIte]
      ext
      simp only [rightWire, Fin.eta, Equiv.apply_symm_apply]
      omega

/-- A matching layer has exactly `s` comparators. -/
theorem matchingLayer_size {s : ℕ} (σ : Equiv.Perm (Fin s)) : (matchingLayer σ).size = s := by
  unfold CompLayer.size
  have heq : Finset.univ.filter (fun i : Fin (2 * s) => i < (matchingLayer σ).partner i) =
      Finset.univ.image (leftWire : Fin s → Fin (2 * s)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hlt
      by_cases hi : i.val < s
      · exact ⟨⟨i.val, hi⟩, rfl⟩
      · simp only [matchingLayer, hi, ↓reduceDIte] at hlt
        change i.val < (σ.symm ⟨i.val - s, by omega⟩).val at hlt
        have hlt2 := (σ.symm ⟨i.val - s, by omega⟩).isLt
        omega
    · rintro ⟨a, rfl⟩
      simp only [matchingLayer, leftWire, a.isLt, ↓reduceDIte]
      exact leftWire_lt_rightWire a (σ a)
  rw [heq, Finset.card_image_of_injective]
  · exact Finset.card_fin s
  · intro a b hab
    exact Fin.ext (by simpa [leftWire] using congrArg Fin.val hab)

/-- Every left wire is non-increasing under a matching layer. -/
theorem matchingLayer_eval_left_le {s : ℕ} {α : Type*} [LinearOrder α]
    (σ : Equiv.Perm (Fin s)) (v : Fin (2 * s) → α) (a : Fin s) :
    (matchingLayer σ).eval v (leftWire a) ≤ v (leftWire a) := by
  have hp : (matchingLayer σ).partner (leftWire a) = rightWire (σ a) := by
    simp [matchingLayer, leftWire, a.isLt]
  have hlt : leftWire a < rightWire (σ a) := leftWire_lt_rightWire a (σ a)
  simp [CompLayer.eval, hp, hlt]

/-- Every right wire is non-decreasing under a matching layer. -/
theorem matchingLayer_eval_right_ge {s : ℕ} {α : Type*} [LinearOrder α]
    (σ : Equiv.Perm (Fin s)) (v : Fin (2 * s) → α) (b : Fin s) :
    v (rightWire b) ≤ (matchingLayer σ).eval v (rightWire b) := by
  have hp : (matchingLayer σ).partner (rightWire b) = leftWire (σ.symm b) := by
    have hge : ¬ (rightWire b).val < s := by simp [rightWire]
    simp [matchingLayer, rightWire]
  have hlt : leftWire (σ.symm b) < rightWire b := leftWire_lt_rightWire (σ.symm b) b
  have hnlt : ¬ rightWire b < leftWire (σ.symm b) := not_lt.mpr (le_of_lt hlt)
  simp [CompLayer.eval, hp, hlt, hnlt]

/-- Immediately after `matchingLayer σ`, every matched edge satisfies `out(left a) ≤ out(right (σ a))`. -/
theorem matchingLayer_eval_edge_le {s : ℕ} {α : Type*} [LinearOrder α]
    (σ : Equiv.Perm (Fin s)) (v : Fin (2 * s) → α) (a : Fin s) :
    (matchingLayer σ).eval v (leftWire a) ≤ (matchingLayer σ).eval v (rightWire (σ a)) := by
  have hpL : (matchingLayer σ).partner (leftWire a) = rightWire (σ a) := by
    simp [matchingLayer, leftWire, a.isLt]
  have hpR : (matchingLayer σ).partner (rightWire (σ a)) = leftWire a := by
    simp [matchingLayer, rightWire]
  have hlt : leftWire a < rightWire (σ a) := leftWire_lt_rightWire a (σ a)
  have hnlt : ¬ rightWire (σ a) < leftWire a := not_lt.mpr (le_of_lt hlt)
  simp only [CompLayer.eval, hpL, hpR, hlt, hnlt, ↓reduceIte]
  exact le_trans (min_le_left _ _) (le_max_left _ _)

/-- A `d`-layer bipartite comparator network formed from `d` matchings `π : Fin d → Equiv.Perm (Fin s)`. -/
def matchingHalverNet {s d : ℕ} (π : Fin d → Equiv.Perm (Fin s)) : CompNet (2 * s) :=
  (List.finRange d).map (fun j => matchingLayer (π j))

/-- Depth of `matchingHalverNet π` is `d`. -/
@[simp] theorem matchingHalverNet_depth {s d : ℕ} (π : Fin d → Equiv.Perm (Fin s)) :
    (matchingHalverNet π).depth = d := by
  simp [matchingHalverNet, CompNet.depth]

/-- Size of `matchingHalverNet π` is `d * s`. -/
theorem matchingHalverNet_size {s d : ℕ} (π : Fin d → Equiv.Perm (Fin s)) :
    (matchingHalverNet π).size = d * s := by
  simp only [matchingHalverNet, CompNet.size, List.map_map]
  have : (List.finRange d).map (CompLayer.size ∘ fun j => matchingLayer (π j)) =
      List.replicate d s := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [matchingLayer_size]
  rw [this, List.sum_replicate]
  simp

private theorem matchingList_left_le {s : ℕ} {α : Type*} [LinearOrder α]
    (ms : List (Equiv.Perm (Fin s))) (v : Fin (2 * s) → α) (a : Fin s) :
    CompNet.eval (ms.map matchingLayer) v (leftWire a) ≤ v (leftWire a) := by
  induction ms generalizing v with
  | nil => exact le_refl _
  | cons σ rest ih =>
    simp only [List.map_cons, CompNet.eval_cons]
    exact le_trans (ih _) (matchingLayer_eval_left_le σ v a)

private theorem matchingList_right_ge {s : ℕ} {α : Type*} [LinearOrder α]
    (ms : List (Equiv.Perm (Fin s))) (v : Fin (2 * s) → α) (b : Fin s) :
    v (rightWire b) ≤ CompNet.eval (ms.map matchingLayer) v (rightWire b) := by
  induction ms generalizing v with
  | nil => exact le_refl _
  | cons σ rest ih =>
    simp only [List.map_cons, CompNet.eval_cons]
    exact le_trans (matchingLayer_eval_right_ge σ v b) (ih _)

private theorem matchingList_edge_le {s : ℕ} {α : Type*} [LinearOrder α]
    (ms : List (Equiv.Perm (Fin s))) {σ : Equiv.Perm (Fin s)} (hσ : σ ∈ ms)
    (v : Fin (2 * s) → α) (a : Fin s) :
    CompNet.eval (ms.map matchingLayer) v (leftWire a) ≤
      CompNet.eval (ms.map matchingLayer) v (rightWire (σ a)) := by
  induction ms generalizing v with
  | nil => simp at hσ
  | cons τ rest ih =>
    simp only [List.map_cons, CompNet.eval_cons]
    rcases List.mem_cons.mp hσ with rfl | hmem
    · exact le_trans (matchingList_left_le rest _ a)
        (le_trans (matchingLayer_eval_edge_le σ v a)
          (matchingList_right_ge rest _ (σ a)))
    · exact ih hmem _

/-- **Bipartite Monotonicity Invariant:** after running `matchingHalverNet π`, every matched edge
`(a, π j a)` satisfies `out (leftWire a) ≤ out (rightWire (π j a))`. -/
theorem matchingHalverNet_edge_le {s d : ℕ} {α : Type*} [LinearOrder α]
    (π : Fin d → Equiv.Perm (Fin s)) (v : Fin (2 * s) → α) (j : Fin d) (a : Fin s) :
    (matchingHalverNet π).eval v (leftWire a) ≤
      (matchingHalverNet π).eval v (rightWire (π j a)) := by
  have hmap : matchingHalverNet π = ((List.finRange d).map π).map matchingLayer := by
    simp [matchingHalverNet, List.map_map]
  rw [hmap]
  exact matchingList_edge_le _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩) v a

/-- **König's 1-Factorization Theorem for `d`-Regular Bipartite Multigraphs:**
Every `d`-regular bipartite multigraph `mult : Fin s → Fin s → ℕ` decomposes into `d` perfect
matchings `π : Fin d → Equiv.Perm (Fin s)` whose edge counts sum to `mult`. -/
theorem konig_regular_bipartite_matching_decomp {s : ℕ} :
    ∀ (d : ℕ) (mult : Fin s → Fin s → ℕ),
      (∀ a : Fin s, ∑ b : Fin s, mult a b = d) →
      (∀ b : Fin s, ∑ a : Fin s, mult a b = d) →
      ∃ π : Fin d → Equiv.Perm (Fin s),
        ∀ a b : Fin s, (Finset.univ.filter (fun j : Fin d => π j a = b)).card = mult a b := by
  intro d
  induction d with
  | zero =>
    intro mult hL _
    refine ⟨fun j => Fin.elim0 j, ?_⟩
    intro a b
    have h0 : ∑ b' : Fin s, mult a b' = 0 := hL a
    have hab : mult a b = 0 :=
      (Finset.sum_eq_zero_iff.mp h0) b (Finset.mem_univ b)
    simp [hab]
  | succ d ih =>
    intro mult hL hR
    let nbr : Fin s → Finset (Fin s) := fun a => Finset.univ.filter (fun b => 0 < mult a b)
    have hHall : ∀ S : Finset (Fin s), S.card ≤ (S.biUnion nbr).card := by
      intro S
      have h1 : (d + 1) * S.card = ∑ a ∈ S, ∑ b : Fin s, mult a b := by
        simp [hL, mul_comm]
      have h2 : ∑ a ∈ S, ∑ b : Fin s, mult a b = ∑ a ∈ S, ∑ b ∈ S.biUnion nbr, mult a b := by
        refine Finset.sum_congr rfl fun a ha => ?_
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
        by_contra hne
        have hpos : 0 < mult a b := Nat.pos_of_ne_zero hne
        exact hb (Finset.mem_biUnion.mpr ⟨a, ha, by simp [nbr, hpos]⟩)
      have h3 : ∑ a ∈ S, ∑ b ∈ S.biUnion nbr, mult a b ≤
          ∑ b ∈ S.biUnion nbr, ∑ a : Fin s, mult a b := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun b _ => ?_
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have h4 : ∑ b ∈ S.biUnion nbr, ∑ a : Fin s, mult a b = (d + 1) * (S.biUnion nbr).card := by
        simp [hR, mul_comm]
      have hle : (d + 1) * S.card ≤ (d + 1) * (S.biUnion nbr).card := by
        calc (d + 1) * S.card = ∑ a ∈ S, ∑ b : Fin s, mult a b := h1
          _ = ∑ a ∈ S, ∑ b ∈ S.biUnion nbr, mult a b := h2
          _ ≤ ∑ b ∈ S.biUnion nbr, ∑ a : Fin s, mult a b := h3
          _ = (d + 1) * (S.biUnion nbr).card := h4
      exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos d)
    rcases (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hHall with ⟨f, hfinj, hfm⟩
    let σ : Equiv.Perm (Fin s) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hpos : ∀ a : Fin s, 0 < mult a (σ a) := by
      intro a
      have := hfm a
      simpa [nbr, σ] using this
    let mult' : Fin s → Fin s → ℕ := fun a b => if b = σ a then mult a b - 1 else mult a b
    have hL' : ∀ a : Fin s, ∑ b : Fin s, mult' a b = d := by
      intro a
      have hadd : (∑ b : Fin s, mult' a b) + 1 = ∑ b : Fin s, mult a b := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ a)),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (σ a))]
        have hrest : ∑ b ∈ Finset.univ.erase (σ a), mult' a b =
            ∑ b ∈ Finset.univ.erase (σ a), mult a b := by
          refine Finset.sum_congr rfl fun b hb => ?_
          simp [mult', (Finset.mem_erase.mp hb).1]
        rw [hrest]
        simp only [mult', ↓reduceIte]
        have hp := hpos a
        omega
      rw [hL a] at hadd
      omega
    have hR' : ∀ b : Fin s, ∑ a : Fin s, mult' a b = d := by
      intro b
      have hadd : (∑ a : Fin s, mult' a b) + 1 = ∑ a : Fin s, mult a b := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ.symm b)),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (σ.symm b))]
        have hrest : ∑ a ∈ Finset.univ.erase (σ.symm b), mult' a b =
            ∑ a ∈ Finset.univ.erase (σ.symm b), mult a b := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have hne : b ≠ σ a := by
            intro heq
            exact (Finset.mem_erase.mp ha).1 (by rw [heq, Equiv.symm_apply_apply])
          simp [mult', hne]
        rw [hrest]
        simp only [mult', Equiv.apply_symm_apply, ↓reduceIte]
        have hp := hpos (σ.symm b)
        rw [Equiv.apply_symm_apply] at hp
        omega
      rw [hR b] at hadd
      omega
    rcases ih mult' hL' hR' with ⟨π', hπ'⟩
    refine ⟨Fin.cons (α := fun _ => Equiv.Perm (Fin s)) σ π', ?_⟩
    intro a b
    have hsplit : (Finset.univ.filter
        (fun j : Fin (d + 1) => (Fin.cons (α := fun _ => Equiv.Perm (Fin s)) σ π' j) a = b)).card =
        (if σ a = b then 1 else 0) +
        (Finset.univ.filter (fun j : Fin d => π' j a = b)).card := by
      have hbij : (Finset.univ.filter (fun j : Fin d => π' j a = b)).card =
          ((Finset.univ.filter (fun j : Fin (d + 1) =>
            (Fin.cons (α := fun _ => Equiv.Perm (Fin s)) σ π' j) a = b)).erase 0).card := by
        refine Finset.card_bij (fun j _ => j.succ) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
          exact ⟨Fin.succ_ne_zero j, by simpa using hj⟩
        · intro j₁ _ j₂ _ h
          exact Fin.succ_injective _ h
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          cases j using Fin.cases with
          | zero => exact absurd rfl hj.1
          | succ j' =>
            refine ⟨j', ?_, rfl⟩
            have hj2 := hj.2
            simp only [Fin.cons_succ] at hj2
            simp [hj2]
      rw [hbij]
      by_cases h0 : σ a = b
      · have hmem : (0 : Fin (d + 1)) ∈
            Finset.univ.filter (fun j : Fin (d + 1) =>
              (Fin.cons (α := fun _ => Equiv.Perm (Fin s)) σ π' j) a = b) := by
          simp [h0]
        simp only [h0, ↓reduceIte]
        have := Finset.card_erase_add_one hmem
        omega
      · have hnot : (0 : Fin (d + 1)) ∉
            Finset.univ.filter (fun j : Fin (d + 1) =>
              (Fin.cons (α := fun _ => Equiv.Perm (Fin s)) σ π' j) a = b) := by
          simp [h0]
        rw [Finset.erase_eq_of_notMem hnot]
        simp [h0]
    rw [hsplit, hπ' a b]
    by_cases h0 : b = σ a
    · subst h0
      have hp := hpos a
      simp [mult']
      omega
    · have h0' : σ a ≠ b := Ne.symm h0
      simp [mult', h0, h0']

/-- Left neighborhood of a right subset `T ⊆ Fin s` under matchings `π : Fin d → Equiv.Perm (Fin s)`. -/
def leftNbr {s d : ℕ} (π : Fin d → Equiv.Perm (Fin s)) (T : Finset (Fin s)) : Finset (Fin s) :=
  Finset.univ.filter (fun a : Fin s => ∃ j : Fin d, π j a ∈ T)

/-- Right neighborhood of a left subset `S ⊆ Fin s` under matchings `π : Fin d → Equiv.Perm (Fin s)`. -/
def rightNbr {s d : ℕ} (π : Fin d → Equiv.Perm (Fin s)) (S : Finset (Fin s)) : Finset (Fin s) :=
  Finset.univ.filter (fun b : Fin s => ∃ j : Fin d, (π j).symm b ∈ S)

/-- Two-sided bipartite expansion condition on a `d`-matching family `π : Fin d → Equiv.Perm (Fin s)`
with inverse-error parameter `r`: every subset `S` with `|S| + |N(S)| ≤ s` expands by at least
`r - 1` (i.e. `r * |S| ≤ |S| + |N(S)|`). -/
def IsBipartiteExpander {s d : ℕ} (r : ℕ) (π : Fin d → Equiv.Perm (Fin s)) : Prop :=
  (∀ T : Finset (Fin s), T.card + (leftNbr π T).card ≤ s →
    r * T.card ≤ T.card + (leftNbr π T).card) ∧
  (∀ S : Finset (Fin s), S.card + (rightNbr π S).card ≤ s →
    r * S.card ≤ S.card + (rightNbr π S).card)

/-- A `d`-matching bipartite expander directly yields a depth-`d`, size-`d * s` `r`-halver. -/
theorem matchingExpander_to_eps_halver {s d r : ℕ} {π : Fin d → Equiv.Perm (Fin s)}
    (hπ : IsBipartiteExpander r π) :
    IsEpsHalver r (matchingHalverNet π) := by
  constructor
  · intro v hk
    let T := Finset.univ.filter (fun b : Fin s => (matchingHalverNet π).eval v (rightWire b) = false)
    have hsub : leftNbr π T ⊆
        Finset.univ.filter (fun a : Fin s => (matchingHalverNet π).eval v (leftWire a) = false) := by
      intro a ha
      simp only [leftNbr, T, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rcases ha with ⟨j, hj⟩
      have hle := matchingHalverNet_edge_le π v j a
      rw [hj] at hle
      exact Bool.eq_false_of_le_false hle
    have hsplit := card_filter_two_mul (fun i : Fin (2 * s) => (matchingHalverNet π).eval v i = false)
    have htot := (matchingHalverNet π).eval_card_filter_eq v (fun b => b = false)
    have hle_sum : T.card + (leftNbr π T).card ≤
        (Finset.univ.filter (fun i : Fin (2 * s) => v i = false)).card := by
      have hc := Finset.card_le_card hsub
      dsimp only [T] at hc ⊢
      omega
    exact le_trans (hπ.1 T (le_trans hle_sum hk)) hle_sum
  · intro v hk
    let S := Finset.univ.filter (fun a : Fin s => (matchingHalverNet π).eval v (leftWire a) = true)
    have hsub : rightNbr π S ⊆
        Finset.univ.filter (fun b : Fin s => (matchingHalverNet π).eval v (rightWire b) = true) := by
      intro b hb
      simp only [rightNbr, S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rcases hb with ⟨j, hj⟩
      have hle := matchingHalverNet_edge_le π v j ((π j).symm b)
      rw [hj, Equiv.apply_symm_apply] at hle
      exact Bool.eq_true_of_true_le hle
    have hsplit := card_filter_two_mul (fun i : Fin (2 * s) => (matchingHalverNet π).eval v i = true)
    have htot := (matchingHalverNet π).eval_card_filter_eq v (fun b => b = true)
    have hle_sum : S.card + (rightNbr π S).card ≤
        (Finset.univ.filter (fun i : Fin (2 * s) => v i = true)).card := by
      have hc := Finset.card_le_card hsub
      dsimp only [S] at hc ⊢
      omega
    exact le_trans (hπ.2 S (le_trans hle_sum hk)) hle_sum

/-- **Bipartite Expander → `ε`-Halver Theorem (`expander_to_eps_halver`):**
Any `d`-regular bipartite multigraph `mult : Fin s → Fin s → ℕ` whose support expands every
subset `X` with `|X| + |N(X)| ≤ s` by `r * |X| ≤ |X| + |N(X)|` (in both directions) yields via
König's 1-factorization a concrete depth-`d`, size-`d * s` `r`-halver. -/
theorem expander_to_eps_halver {s d r : ℕ} (mult : Fin s → Fin s → ℕ)
    (hL : ∀ a : Fin s, ∑ b : Fin s, mult a b = d)
    (hR : ∀ b : Fin s, ∑ a : Fin s, mult a b = d)
    (hexpL : ∀ T : Finset (Fin s),
      let N := Finset.univ.filter (fun a : Fin s => ∃ b ∈ T, 0 < mult a b)
      T.card + N.card ≤ s → r * T.card ≤ T.card + N.card)
    (hexpR : ∀ S : Finset (Fin s),
      let N := Finset.univ.filter (fun b : Fin s => ∃ a ∈ S, 0 < mult a b)
      S.card + N.card ≤ s → r * S.card ≤ S.card + N.card) :
    ∃ N : CompNet (2 * s), N.depth = d ∧ N.size = d * s ∧ IsEpsHalver r N := by
  rcases konig_regular_bipartite_matching_decomp d mult hL hR with ⟨π, hπ⟩
  refine ⟨matchingHalverNet π, matchingHalverNet_depth π, matchingHalverNet_size π, ?_⟩
  apply matchingExpander_to_eps_halver
  constructor
  · intro T
    have hNeq : leftNbr π T = Finset.univ.filter (fun a : Fin s => ∃ b ∈ T, 0 < mult a b) := by
      ext a
      simp only [leftNbr, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨π j a, hj, ?_⟩
        rw [← hπ a (π j a)]
        exact Finset.card_pos.mpr ⟨j, by simp⟩
      · rintro ⟨b, hb, hpos⟩
        rw [← hπ a b] at hpos
        rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j, hj ▸ hb⟩
    rw [hNeq]
    exact hexpL T
  · intro S
    have hNeq : rightNbr π S = Finset.univ.filter (fun b : Fin s => ∃ a ∈ S, 0 < mult a b) := by
      ext b
      simp only [rightNbr, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨(π j).symm b, hj, ?_⟩
        rw [← hπ ((π j).symm b) b]
        exact Finset.card_pos.mpr ⟨j, by simp⟩
      · rintro ⟨a, ha, hpos⟩
        rw [← hπ a b] at hpos
        rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨j, ?_⟩
        rw [← hj, Equiv.symm_apply_apply]
        exact ha
    rw [hNeq]
    exact hexpR S

/-! ### Pure-`ℕ` Counting Proof of Unconditional `O(r²)`-Degree `r`-Halvers -/

/-- Explicit degree `O(r²)` sufficient for unconditional existence of an `r`-halver of every
even width `2 * s`. -/
def halverDepth (r : ℕ) : ℕ := (r + 1) + r * (4 * r + 8)

private theorem two_pow_pred_le_fact : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ Nat.factorial k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := two_pow_pred_le_fact (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih
    change 2 ^ (k + 1) ≤ Nat.factorial (k + 2)
    rw [Nat.pow_succ, Nat.factorial_succ]
    nlinarith

private theorem choose_succ_mul_succ : ∀ n k : ℕ,
    Nat.choose (n + 1) (k + 1) * (k + 1) = (n + 1) * Nat.choose n k
  | 0, 0 => by simp
  | 0, k + 1 => by
    have h0 : Nat.choose 1 (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]
  | n + 1, 0 => by simp [Nat.choose_one_right]
  | n + 1, k + 1 => by
    have h1 := choose_succ_mul_succ n (k + 1)
    have h2 := choose_succ_mul_succ n k
    have h3 : Nat.choose (n + 1) (k + 1) * (k + 2) =
        Nat.choose (n + 1) (k + 1) * (k + 1) + Nat.choose (n + 1) (k + 1) := by ring
    rw [Nat.choose_succ_succ (n + 1) (k + 1), add_mul, h1, h3, h2, Nat.choose_succ_succ n k]
    ring

private theorem choose_mul_fact_le_pow (N k : ℕ) :
    Nat.choose N k * Nat.factorial k ≤ N ^ k := by
  induction k generalizing N with
  | zero => simp
  | succ k ih =>
    cases N with
    | zero => simp
    | succ N =>
      have h1 := choose_succ_mul_succ N k
      calc Nat.choose (N + 1) (k + 1) * Nat.factorial (k + 1)
          = (Nat.choose (N + 1) (k + 1) * (k + 1)) * Nat.factorial k := by
            rw [Nat.factorial_succ]; ring
        _ = (N + 1) * (Nat.choose N k * Nat.factorial k) := by rw [h1]; ring
        _ ≤ (N + 1) * N ^ k := Nat.mul_le_mul_left _ (ih N)
        _ ≤ (N + 1) * (N + 1) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ N) k)
        _ = (N + 1) ^ (k + 1) := by rw [Nat.pow_succ, mul_comm]

private theorem choose_mul_self_pow_le (N k : ℕ) :
    Nat.choose N k * k ^ k ≤ (3 * N) ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    have hfact : k.succ ^ k.succ ≤ 3 ^ k.succ * Nat.factorial k.succ := by
      have haux : ∀ m : ℕ, m ^ m ≤ 3 ^ m * Nat.factorial m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hpow : (m + 1) ^ m ≤ 3 * m ^ m := by
            cases m with
            | zero => simp
            | succ m =>
              have hbin : (m + 1 + 1) ^ (m + 1) =
                  ∑ j ∈ Finset.range (m + 2), Nat.choose (m + 1) j * (m + 1) ^ (m + 1 - j) := by
                have h1 := add_pow 1 (m + 1) (m + 1)
                rw [show 1 + (m + 1) = m + 1 + 1 by omega] at h1
                rw [h1]
                refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
              have hmul : (m + 1 + 1) ^ (m + 1) * 2 ^ m ≤ 3 * (m + 1) ^ (m + 1) * 2 ^ m := by
                rw [hbin, Finset.sum_mul]
                have hsplit : ∑ j ∈ Finset.range (m + 2),
                    Nat.choose (m + 1) j * (m + 1) ^ (m + 1 - j) * 2 ^ m =
                    (m + 1) ^ (m + 1) * 2 ^ m +
                    ∑ j ∈ Finset.range (m + 1),
                      Nat.choose (m + 1) (j + 1) * (m + 1) ^ (m - j) * 2 ^ m := by
                  rw [Finset.sum_range_succ']
                  simp [add_comm]
                rw [hsplit]
                have htail : ∑ j ∈ Finset.range (m + 1),
                    Nat.choose (m + 1) (j + 1) * (m + 1) ^ (m - j) * 2 ^ m ≤
                    ∑ j ∈ Finset.range (m + 1), (m + 1) ^ (m + 1) * 2 ^ (m - j) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                  have h2p : 2 ^ j ≤ Nat.factorial (j + 1) := by
                    simpa using two_pow_pred_le_fact (j + 1) (Nat.succ_pos j)
                  have hcf := choose_mul_fact_le_pow (m + 1) (j + 1)
                  have hc2 : Nat.choose (m + 1) (j + 1) * 2 ^ j ≤ (m + 1) ^ (j + 1) :=
                    le_trans (Nat.mul_le_mul_left _ h2p) hcf
                  have hexp2 : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by
                    rw [← Nat.pow_add, Nat.add_sub_of_le hjm]
                  have hexpm : (m + 1) ^ (m + 1) = (m + 1) ^ (j + 1) * (m + 1) ^ (m - j) := by
                    rw [← Nat.pow_add]
                    congr 1; omega
                  rw [hexp2, hexpm]
                  calc Nat.choose (m + 1) (j + 1) * (m + 1) ^ (m - j) * (2 ^ j * 2 ^ (m - j))
                      = (Nat.choose (m + 1) (j + 1) * 2 ^ j) *
                          ((m + 1) ^ (m - j) * 2 ^ (m - j)) := by ring
                    _ ≤ (m + 1) ^ (j + 1) * ((m + 1) ^ (m - j) * 2 ^ (m - j)) :=
                        Nat.mul_le_mul_right _ hc2
                    _ = (m + 1) ^ (j + 1) * (m + 1) ^ (m - j) * 2 ^ (m - j) := by ring
                have hgeom : ∑ j ∈ Finset.range (m + 1), 2 ^ (m - j) ≤ 2 * 2 ^ m := by
                  have hrev : ∑ j ∈ Finset.range (m + 1), 2 ^ (m - j) =
                      ∑ j ∈ Finset.range (m + 1), 2 ^ j := by
                    refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
                    · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
                    · intro j₁ hj₁ j₂ hj₂ h
                      have h1 := Finset.mem_range.mp hj₁
                      have h2 := Finset.mem_range.mp hj₂
                      omega
                    · intro j hj
                      refine ⟨m - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
                        by have := Finset.mem_range.mp hj; omega⟩
                    · intro _ _; rfl
                  rw [hrev]
                  clear hrev htail hsplit hbin ih
                  induction m with
                  | zero => simp
                  | succ m ihm =>
                    rw [Finset.sum_range_succ, Nat.pow_succ]
                    linarith
                have htail2 : ∑ j ∈ Finset.range (m + 1), (m + 1) ^ (m + 1) * 2 ^ (m - j) ≤
                    2 * (m + 1) ^ (m + 1) * 2 ^ m := by
                  rw [← Finset.mul_sum]
                  calc (m + 1) ^ (m + 1) * ∑ j ∈ Finset.range (m + 1), 2 ^ (m - j)
                      ≤ (m + 1) ^ (m + 1) * (2 * 2 ^ m) := Nat.mul_le_mul_left _ hgeom
                    _ = 2 * (m + 1) ^ (m + 1) * 2 ^ m := by ring
                linarith
              exact Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero (by positivity))
          calc (m + 1) ^ (m + 1) = (m + 1) * (m + 1) ^ m := by rw [Nat.pow_succ, mul_comm]
            _ ≤ (m + 1) * (3 * m ^ m) := Nat.mul_le_mul_left _ hpow
            _ ≤ (m + 1) * (3 * (3 ^ m * Nat.factorial m)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
            _ = 3 ^ (m + 1) * Nat.factorial (m + 1) := by
                rw [Nat.pow_succ, Nat.factorial_succ]; ring
      exact haux k.succ
    have hcf := choose_mul_fact_le_pow N k.succ
    have hmul : Nat.choose N k.succ * k.succ ^ k.succ * Nat.factorial k.succ ≤
        (3 * N) ^ k.succ * Nat.factorial k.succ := by
      calc Nat.choose N k.succ * k.succ ^ k.succ * Nat.factorial k.succ
          ≤ Nat.choose N k.succ * (3 ^ k.succ * Nat.factorial k.succ) * Nat.factorial k.succ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfact)
        _ = 3 ^ k.succ * (Nat.choose N k.succ * Nat.factorial k.succ) * Nat.factorial k.succ := by
            ring
        _ ≤ 3 ^ k.succ * N ^ k.succ * Nat.factorial k.succ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcf)
        _ = (3 * N) ^ k.succ * Nat.factorial k.succ := by rw [mul_pow]
    exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos _)

private theorem choose_ratio_le_pow {s b a : ℕ} (hab : a ≤ b) (hbs : b ≤ s) :
    Nat.choose b a * s ^ a ≤ Nat.choose s a * b ^ a := by
  induction a generalizing b s with
  | zero => simp
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases s with
      | zero => omega
      | succ s =>
        have h1 := choose_succ_mul_succ b a
        have h2 := choose_succ_mul_succ s a
        have hih := ih (by omega : a ≤ b) (by omega : b ≤ s)
        have hstep : b * (s + 1) ≤ (b + 1) * s := by nlinarith
        have hpow : (b * (s + 1)) ^ a ≤ ((b + 1) * s) ^ a := Nat.pow_le_pow_left hstep a
        rw [mul_pow, mul_pow] at hpow
        have hmul : (Nat.choose (b + 1) (a + 1) * (s + 1) ^ (a + 1)) * ((a + 1) * s ^ a) ≤
            (Nat.choose (s + 1) (a + 1) * (b + 1) ^ (a + 1)) * ((a + 1) * s ^ a) := by
          calc (Nat.choose (b + 1) (a + 1) * (s + 1) ^ (a + 1)) * ((a + 1) * s ^ a)
              = (Nat.choose (b + 1) (a + 1) * (a + 1)) * (s + 1) * (s + 1) ^ a * s ^ a := by
                rw [Nat.pow_succ]; ring
            _ = (b + 1) * (s + 1) * (Nat.choose b a * s ^ a) * (s + 1) ^ a := by rw [h1]; ring
            _ ≤ (b + 1) * (s + 1) * (Nat.choose s a * b ^ a) * (s + 1) ^ a :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hih)
            _ = (b + 1) * ((s + 1) * Nat.choose s a) * (b ^ a * (s + 1) ^ a) := by ring
            _ ≤ (b + 1) * ((s + 1) * Nat.choose s a) * ((b + 1) ^ a * s ^ a) :=
                Nat.mul_le_mul_left _ hpow
            _ = (Nat.choose (s + 1) (a + 1) * (b + 1) ^ (a + 1)) * ((a + 1) * s ^ a) := by
                rw [← h2, Nat.pow_succ]; ring
        have hpos : 0 < (a + 1) * s ^ a := by
          have hs : 0 < s ∨ a = 0 := by omega
          rcases hs with hs | rfl
          · exact Nat.mul_pos (Nat.succ_pos a) (Nat.pow_pos hs)
          · simp
        exact Nat.le_of_mul_le_mul_right hmul hpos

private theorem two_mul_pred_pow_le (r : ℕ) (hr : 1 ≤ r) : 2 * (r - 1) ^ r ≤ r ^ r := by
  cases r with
  | zero => omega
  | succ r =>
    simp only [Nat.add_sub_cancel]
    cases r with
    | zero => simp
    | succ r =>
      have hbin := add_pow (r + 1) 1 (r + 2)
      simp only [one_pow, mul_one] at hbin
      have hge : (r + 1) ^ (r + 2) + (r + 2) * (r + 1) ^ (r + 1) ≤ (r + 2) ^ (r + 2) := by
        rw [show r + 2 = (r + 1) + 1 from rfl, hbin]
        have h1 : ({r + 1, r + 2} : Finset ℕ) ⊆ Finset.range (r + 3) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
          omega
        have hle := Finset.sum_le_sum_of_subset (s := {r + 1, r + 2}) (t := Finset.range (r + 3))
          (f := fun i => (r + 1) ^ i * Nat.choose (r + 2) i) h1
        rw [Finset.sum_pair (by omega : r + 1 ≠ r + 2)] at hle
        have hc1 : Nat.choose (r + 2) (r + 1) = r + 2 := by
          rw [← Nat.choose_symm (by omega : r + 1 ≤ r + 2), show r + 2 - (r + 1) = 1 by omega,
            Nat.choose_one_right]
        have hc2 : Nat.choose (r + 2) (r + 2) = 1 := Nat.choose_self _
        simp only [hc1, hc2, mul_one] at hle
        have hsum_eq : ∑ x ∈ Finset.range (r + 3), (r + 1) ^ x * Nat.choose (r + 2) x =
            ∑ m ∈ Finset.range (r + 2 + 1), (r + 1) ^ m * Nat.choose (r + 2) m := rfl
        rw [hsum_eq] at hle
        linarith
      have hterm : (r + 1) ^ (r + 2) ≤ (r + 2) * (r + 1) ^ (r + 1) := by
        rw [Nat.pow_succ, mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      change 2 * (r + 1) ^ (r + 2) ≤ (r + 2) ^ (r + 2)
      linarith

/-- For a fixed `a`-subset `S` and `b`-subset `U` of `Fin s`, the number of permutations
`σ : Equiv.Perm (Fin s)` mapping `S` into `U` satisfies `count * C(s, a) = s! * C(b, a)`. -/
private theorem card_perm_image_subset {s : ℕ} (S U : Finset (Fin s)) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => S.image σ ⊆ U)).card *
        Nat.choose s S.card =
      Nat.factorial s * Nat.choose U.card S.card := by
  let a := S.card
  -- Every a-subset A of Fin s has the same fiber size under σ ↦ S.image σ
  have hfiber : ∀ A : Finset (Fin s), A.card = a →
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => S.image σ = A)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => S.image σ = S)).card := by
    intro A hA
    have hcomp : (Sᶜ : Finset (Fin s)).card = (Aᶜ : Finset (Fin s)).card := by
      rw [Finset.card_compl, Finset.card_compl, hA]
    have e1 : { x : Fin s // x ∈ S } ≃ { x : Fin s // x ∈ A } :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hA.symm)
    have e2 : { x : Fin s // x ∈ Sᶜ } ≃ { x : Fin s // x ∈ Aᶜ } :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcomp)
    let τ : Equiv.Perm (Fin s) :=
      { toFun := fun x => if hx : x ∈ S then (e1 ⟨x, hx⟩).val else (e2 ⟨x, Finset.mem_compl.mpr hx⟩).val
        invFun := fun y => if hy : y ∈ A then (e1.symm ⟨y, hy⟩).val else (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).val
        left_inv := fun x => by
          dsimp only
          by_cases hx : x ∈ S
          · simp only [hx, ↓reduceDIte, (e1 ⟨x, hx⟩).property, Subtype.coe_eta,
              Equiv.symm_apply_apply]
          · have hnot : (e2 ⟨x, Finset.mem_compl.mpr hx⟩).val ∉ A :=
              Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr hx⟩).property
            simp only [hx, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun y => by
          dsimp only
          by_cases hy : y ∈ A
          · simp only [hy, ↓reduceDIte, (e1.symm ⟨y, hy⟩).property, Subtype.coe_eta,
              Equiv.apply_symm_apply]
          · have hnot : (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).val ∉ S :=
              Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).property
            simp only [hy, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
    have hτS : S.image τ = A := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp only [τ, Equiv.coe_fn_mk, hx, ↓reduceDIte]
        exact (e1 ⟨x, hx⟩).property
      · intro hy
        refine ⟨(e1.symm ⟨y, hy⟩).val, (e1.symm ⟨y, hy⟩).property, ?_⟩
        simp only [τ, Equiv.coe_fn_mk, (e1.symm ⟨y, hy⟩).property, ↓reduceDIte,
          Subtype.coe_eta, Equiv.apply_symm_apply]
    refine Finset.card_bij (fun σ _ => τ.symm * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have : S.image (τ.symm * σ) = (S.image σ).image τ.symm := by
        ext z; simp [Finset.mem_image]
      rw [this, hσ, ← hτS]
      ext z; simp
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨τ * σ, ?_, by ext x; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : S.image (τ * σ) = (S.image σ).image τ := by
        ext z; simp [Finset.mem_image]
      rw [this, hσ, hτS]
  let c₀ := (Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => S.image σ = S)).card
  have htot : Nat.factorial s = Nat.choose s a * c₀ := by
    have h1 : (Finset.univ : Finset (Equiv.Perm (Fin s))).card =
        ∑ A ∈ Finset.powersetCard a (Finset.univ : Finset (Fin s)),
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => S.image σ = A)).card := by
      symm
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, Finset.mem_filter, iff_true]
        exact ⟨S.image σ, Finset.card_image_of_injective S σ.injective, rfl⟩
      · intro A₁ _ A₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_filter]
        intro σ _ h1 h2
        exact hne (h1.symm.trans h2)
    have h2 : ∑ A ∈ Finset.powersetCard a (Finset.univ : Finset (Fin s)),
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => S.image σ = A)).card =
        (Finset.powersetCard a (Finset.univ : Finset (Fin s))).card * c₀ := by
      rw [Finset.sum_congr rfl fun A hA => hfiber A (Finset.mem_powersetCard.mp hA).2,
          Finset.sum_const]
      simp [c₀]
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    rw [Finset.card_powersetCard, Finset.card_fin] at h2
    exact h1.trans h2
  have hsub : (Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => S.image σ ⊆ U)).card =
      Nat.choose U.card a * c₀ := by
    have h1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => S.image σ ⊆ U)).card =
        ∑ A ∈ Finset.powersetCard a U,
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => S.image σ = A)).card := by
      symm
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨A, ⟨hAU, _⟩, rfl⟩
          exact hAU
        · intro h
          exact ⟨S.image σ, ⟨h, Finset.card_image_of_injective S σ.injective⟩, rfl⟩
      · intro A₁ _ A₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_filter]
        intro σ _ h1 h2
        exact hne (h1.symm.trans h2)
    have h2 : ∑ A ∈ Finset.powersetCard a U,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => S.image σ = A)).card =
        (Finset.powersetCard a U).card * c₀ := by
      rw [Finset.sum_congr rfl fun A hA => hfiber A (Finset.mem_powersetCard.mp hA).2,
          Finset.sum_const]
      simp [c₀]
    rw [Finset.card_powersetCard] at h2
    exact h1.trans h2
  rw [hsub, htot]
  ring

private theorem card_bad_pair_pow_bound {s d r a b : ℕ} (hr : 1 ≤ r)
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hsum : a + b ≤ s) (hbr : b < (r - 1) * a)
    (hd : d = halverDepth r)
    (S U : Finset (Fin s)) (hS : S.card = a) (hU : U.card = b) :
    4 * (r * a) * 4 ^ a *
      (Finset.univ.filter (fun π : Fin d → Equiv.Perm (Fin s) =>
        ∀ j : Fin d, S.image (π j) ⊆ U)).card * Nat.choose s a * Nat.choose s b ≤
    Nat.factorial s ^ d := by
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    subst hr1; simp at hbr
  have hs2 : 2 ≤ s := by omega
  have hb_lt_ra : b < r * a := by
    have : (r - 1) * a ≤ r * a := Nat.mul_le_mul_right a (Nat.sub_le r 1)
    omega
  have hrb_le : r * b ≤ (r - 1) * s := by
    have h1 : (r - 1) * a + (r - 1) * b ≤ (r - 1) * s := by
      rw [← mul_add]; exact Nat.mul_le_mul_left _ hsum
    have h2 : b + (r - 1) * b = r * b := by
      cases r with | zero => omega | succ r' => simp; ring
    omega
  -- Single permutation bound: cnt1 * s^a <= s! * b^a
  let F1 := Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => S.image σ ⊆ U)
  have hF1 : F1.card * s ^ a ≤ Nat.factorial s * b ^ a := by
    have h1 := card_perm_image_subset S U
    rw [hS, hU] at h1
    have h2 := choose_ratio_le_pow hab (by omega : b ≤ s)
    have hpos : 0 < Nat.choose s a := Nat.choose_pos (by omega)
    have hmul : F1.card * s ^ a * Nat.choose s a ≤ Nat.factorial s * b ^ a * Nat.choose s a := by
      calc F1.card * s ^ a * Nat.choose s a
          = (F1.card * Nat.choose s a) * s ^ a := by ring
        _ = Nat.factorial s * (Nat.choose b a * s ^ a) := by rw [h1]; ring
        _ ≤ Nat.factorial s * (Nat.choose s a * b ^ a) := Nat.mul_le_mul_left _ h2
        _ = Nat.factorial s * b ^ a * Nat.choose s a := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos
  -- d-tuple count equals F1.card ^ d
  have hFd : (Finset.univ.filter (fun π : Fin d → Equiv.Perm (Fin s) =>
      ∀ j : Fin d, S.image (π j) ⊆ U)).card = F1.card ^ d := by
    have hpi : Finset.univ.filter (fun π : Fin d → Equiv.Perm (Fin s) =>
        ∀ j : Fin d, S.image (π j) ⊆ U) =
        Fintype.piFinset (fun _ : Fin d => F1) := by
      ext π
      simp [Fintype.mem_piFinset, F1]
    rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]
  rw [hFd]
  -- Binomial bounds: C(s, a) * b^a <= r^a * (3*s)^a and C(s, b) * b^(r*a) <= (3*s)^(r*a)
  have hCa : Nat.choose s a * b ^ a ≤ r ^ a * (3 * s) ^ a := by
    have h1 := choose_mul_self_pow_le s a
    have hba : b ^ a ≤ r ^ a * a ^ a := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (le_of_lt hb_lt_ra) a
    calc Nat.choose s a * b ^ a
        ≤ Nat.choose s a * (r ^ a * a ^ a) := Nat.mul_le_mul_left _ hba
      _ = r ^ a * (Nat.choose s a * a ^ a) := by ring
      _ ≤ r ^ a * (3 * s) ^ a := Nat.mul_le_mul_left _ h1
  have hCb : Nat.choose s b * b ^ (r * a) ≤ (3 * s) ^ (r * a) := by
    have h1 := choose_mul_self_pow_le s b
    have hble : b ≤ r * a := le_of_lt hb_lt_ra
    have hsub : b ^ (r * a - b) ≤ (3 * s) ^ (r * a - b) :=
      Nat.pow_le_pow_left (by omega : b ≤ 3 * s) _
    calc Nat.choose s b * b ^ (r * a)
        = (Nat.choose s b * b ^ b) * b ^ (r * a - b) := by
          rw [mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hble]
      _ ≤ (3 * s) ^ b * (3 * s) ^ (r * a - b) := Nat.mul_le_mul h1 hsub
      _ = (3 * s) ^ (r * a) := by rw [← Nat.pow_add, Nat.add_sub_of_le hble]
  -- Combine into C(s, a) * C(s, b) * b^((r+1)*a) <= r^a * (3*s)^((r+1)*a)
  have hCab : Nat.choose s a * Nat.choose s b * b ^ ((r + 1) * a) ≤
      r ^ a * (3 * s) ^ ((r + 1) * a) := by
    have hexp : (r + 1) * a = a + r * a := by ring
    rw [hexp, Nat.pow_add, Nat.pow_add]
    calc Nat.choose s a * Nat.choose s b * (b ^ a * b ^ (r * a))
        = (Nat.choose s a * b ^ a) * (Nat.choose s b * b ^ (r * a)) := by ring
      _ ≤ (r ^ a * (3 * s) ^ a) * (3 * s) ^ (r * a) := Nat.mul_le_mul hCa hCb
      _ = r ^ a * ((3 * s) ^ a * (3 * s) ^ (r * a)) := by ring
  -- Raise hF1 to power d = (r + 1) + d2
  let M := 4 * r + 8
  let d2 := r * M
  have hd_eq : d = (r + 1) + d2 := hd
  have hFd_pow : F1.card ^ d * s ^ (d * a) ≤ Nat.factorial s ^ d * b ^ (d * a) := by
    have := Nat.pow_le_pow_left hF1 d
    simpa [mul_pow, ← Nat.pow_mul, Nat.mul_comm a d] using this
  -- 2^(M * a) * b^(d2 * a) <= s^(d2 * a)
  have hdecay : 2 ^ (M * a) * b ^ (d2 * a) ≤ s ^ (d2 * a) := by
    have h2r := two_mul_pred_pow_le r hr
    have h2r_pow : 2 ^ (M * a) * (r - 1) ^ (r * (M * a)) ≤ r ^ (r * (M * a)) := by
      have := Nat.pow_le_pow_left h2r (M * a)
      simpa [mul_pow, ← Nat.pow_mul] using this
    have hrb_pow : r ^ (d2 * a) * b ^ (d2 * a) ≤ (r - 1) ^ (d2 * a) * s ^ (d2 * a) := by
      have := Nat.pow_le_pow_left hrb_le (d2 * a)
      simpa [mul_pow] using this
    have hd2a : d2 * a = r * (M * a) := by simp [d2, mul_assoc]
    have hmul : r ^ (d2 * a) * (2 ^ (M * a) * b ^ (d2 * a)) ≤ r ^ (d2 * a) * s ^ (d2 * a) := by
      calc r ^ (d2 * a) * (2 ^ (M * a) * b ^ (d2 * a))
          = 2 ^ (M * a) * (r ^ (d2 * a) * b ^ (d2 * a)) := by ring
        _ ≤ 2 ^ (M * a) * ((r - 1) ^ (d2 * a) * s ^ (d2 * a)) := Nat.mul_le_mul_left _ hrb_pow
        _ = (2 ^ (M * a) * (r - 1) ^ (r * (M * a))) * s ^ (d2 * a) := by rw [hd2a]; ring
        _ ≤ r ^ (r * (M * a)) * s ^ (d2 * a) := Nat.mul_le_mul_right _ h2r_pow
        _ = r ^ (d2 * a) * s ^ (d2 * a) := by rw [hd2a]
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega : 0 < r))
  -- Slack: 4 * (r * a) * 4^a * r^a * 3^((r+1)*a) <= 2^(M * a)
  have hslack : 4 * (r * a) * 4 ^ a * r ^ a * 3 ^ ((r + 1) * a) ≤ 2 ^ (M * a) := by
    have hr_pow : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
    have h16a : 4 * a ≤ 16 ^ a := by
      have h16aux : ∀ n : ℕ, 1 ≤ n → 4 * n ≤ 16 ^ n := by
        intro n
        induction n with
        | zero => omega
        | succ k ih =>
          intro _
          cases k with
          | zero => norm_num
          | succ k =>
            have ih' := ih (by omega)
            rw [Nat.pow_succ]
            omega
      exact h16aux a ha1
    have h4ra : 4 * (r * a) * 4 ^ a ≤ 2 ^ ((r + 6) * a) := by
      have h2r_a : r ≤ 2 ^ (r * a) :=
        le_trans hr_pow (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right r (by omega)))
      calc 4 * (r * a) * 4 ^ a = r * (4 * a * 4 ^ a) := by ring
        _ ≤ 2 ^ (r * a) * (16 ^ a * 4 ^ a) := Nat.mul_le_mul h2r_a (Nat.mul_le_mul_right _ h16a)
        _ = 2 ^ (r * a) * (2 ^ 4) ^ a * (2 ^ 2) ^ a := by ring
        _ = 2 ^ ((r + 6) * a) := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
          congr 1; ring
    have hr_a : r ^ a ≤ 2 ^ (r * a) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hr_pow a
    have h3_a : 3 ^ ((r + 1) * a) ≤ 2 ^ (2 * (r + 1) * a) := by
      calc 3 ^ ((r + 1) * a) ≤ 4 ^ ((r + 1) * a) := Nat.pow_le_pow_left (by omega) _
        _ = (2 ^ 2) ^ ((r + 1) * a) := by norm_num
        _ = 2 ^ (2 * (r + 1) * a) := by rw [← Nat.pow_mul]; congr 1; ring
    calc 4 * (r * a) * 4 ^ a * r ^ a * 3 ^ ((r + 1) * a)
        ≤ 2 ^ ((r + 6) * a) * 2 ^ (r * a) * 2 ^ (2 * (r + 1) * a) :=
          Nat.mul_le_mul (Nat.mul_le_mul h4ra hr_a) h3_a
      _ = 2 ^ (M * a) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1; simp only [M]; ring
  -- Put everything together and cancel s^(d*a) * b^((r+1)*a) > 0
  have hpos_cancel : 0 < s ^ (d * a) * b ^ ((r + 1) * a) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hbig :
      4 * (r * a) * 4 ^ a * F1.card ^ d * Nat.choose s a * Nat.choose s b *
        (s ^ (d * a) * b ^ ((r + 1) * a)) ≤
      Nat.factorial s ^ d * (s ^ (d * a) * b ^ ((r + 1) * a)) := by
    have hda : d * a = (r + 1) * a + d2 * a := by rw [hd_eq, add_mul]
    calc 4 * (r * a) * 4 ^ a * F1.card ^ d * Nat.choose s a * Nat.choose s b *
          (s ^ (d * a) * b ^ ((r + 1) * a))
        = 4 * (r * a) * 4 ^ a * (F1.card ^ d * s ^ (d * a)) *
            (Nat.choose s a * Nat.choose s b * b ^ ((r + 1) * a)) := by ring
      _ ≤ 4 * (r * a) * 4 ^ a * (Nat.factorial s ^ d * b ^ (d * a)) *
            (r ^ a * (3 * s) ^ ((r + 1) * a)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hFd_pow) hCab
      _ = Nat.factorial s ^ d * (4 * (r * a) * 4 ^ a * r ^ a * 3 ^ ((r + 1) * a)) *
            b ^ (d2 * a) * (s ^ ((r + 1) * a) * b ^ ((r + 1) * a)) := by
          rw [hda, Nat.pow_add, mul_pow]; ring
      _ ≤ Nat.factorial s ^ d * 2 ^ (M * a) * b ^ (d2 * a) *
            (s ^ ((r + 1) * a) * b ^ ((r + 1) * a)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hslack))
      _ = Nat.factorial s ^ d * (2 ^ (M * a) * b ^ (d2 * a)) *
            (s ^ ((r + 1) * a) * b ^ ((r + 1) * a)) := by ring
      _ ≤ Nat.factorial s ^ d * s ^ (d2 * a) *
            (s ^ ((r + 1) * a) * b ^ ((r + 1) * a)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdecay)
      _ = Nat.factorial s ^ d * (s ^ (d * a) * b ^ ((r + 1) * a)) := by
          rw [hda, Nat.pow_add]; ring
  exact Nat.le_of_mul_le_mul_right hbig hpos_cancel

private theorem sum_four_pow_lt (s : ℕ) :
    2 * ∑ a ∈ Finset.Icc 1 s, 4 ^ (s - a) < 4 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsplit : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hshift : ∑ a ∈ Finset.Icc 1 s, 4 ^ (s + 1 - a) =
        4 * ∑ a ∈ Finset.Icc 1 s, 4 ^ (s - a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have has : a ≤ s := (Finset.mem_Icc.mp ha).2
      rw [show s + 1 - a = (s - a) + 1 by omega, Nat.pow_succ, mul_comm]
    rw [Nat.sub_self, pow_zero, hshift, Nat.pow_succ]
    omega

/-- Unconditional existence of a `halverDepth r`-regular two-sided bipartite expander on `Fin s`
for every `s : ℕ` and `r ≥ 1`. -/
theorem exists_bipartite_expander (r s : ℕ) (hr : 1 ≤ r) :
    ∃ π : Fin (halverDepth r) → Equiv.Perm (Fin s), IsBipartiteExpander r π := by
  let d := halverDepth r
  let Ω : Finset (Fin d → Equiv.Perm (Fin s)) := Finset.univ
  have hΩ : Ω.card = Nat.factorial s ^ d := by
    simp [Ω, Fintype.card_perm]
  -- Count tuples failing the right-neighborhood condition:
  -- ∃ S, |S| + |rightNbr π S| ≤ s ∧ |S| + |rightNbr π S| < r * |S|
  -- Note: rightNbr π S = ⋃_j (π j) '' S (since (π j).symm b ∈ S ↔ b ∈ S.image (π j)).
  let badR := Ω.filter (fun π => ¬ ∀ S : Finset (Fin s),
    S.card + (rightNbr π S).card ≤ s → r * S.card ≤ S.card + (rightNbr π S).card)
  let badL := Ω.filter (fun π => ¬ ∀ T : Finset (Fin s),
    T.card + (leftNbr π T).card ≤ s → r * T.card ≤ T.card + (leftNbr π T).card)
  -- Symmetry: badL.card = badR.card via π ↦ (fun j => (π j).symm)
  have hsymm : badL.card = badR.card := by
    refine Finset.card_bij (fun π _ => fun j => (π j).symm) ?_ ?_ ?_
    · intro π hπ
      simp only [badL, badR, Ω, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have heq : ∀ T, rightNbr (fun j => (π j).symm) T = leftNbr π T := by
        intro T; ext a; simp [rightNbr, leftNbr]
      simpa [heq] using hπ
    · intro π₁ _ π₂ _ h
      funext j
      exact Equiv.symm_bijective.injective (congrFun h j)
    · intro π hπ
      refine ⟨fun j => (π j).symm, ?_, by funext j; simp⟩
      simp only [badL, badR, Ω, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have heq : ∀ S, leftNbr (fun j => (π j).symm) S = rightNbr π S := by
        intro S; ext b; simp [rightNbr, leftNbr]
      simpa [heq] using hπ
  -- Bound 2 * badR.card < s! ^ d
  have hbadR : 2 * badR.card < Nat.factorial s ^ d := by
    -- Every π ∈ badR has some pair (S, U) with a = |S| ≥ 1, b = |U|, a ≤ b, a + b ≤ s, b < (r-1)*a,
    -- and ∀ j, S.image (π j) ⊆ U (taking U = rightNbr π S).
    let goodPairs (a b : ℕ) :=
      Finset.powersetCard a (Finset.univ : Finset (Fin s)) ×ˢ
      Finset.powersetCard b (Finset.univ : Finset (Fin s))
    have hcover : badR ⊆ (Finset.Icc 1 s).biUnion fun a =>
        (Finset.range (r * a)).biUnion fun b =>
          if hab : a ≤ b ∧ a + b ≤ s ∧ b < (r - 1) * a then
            (goodPairs a b).biUnion fun p =>
              Ω.filter (fun π => ∀ j : Fin d, p.1.image (π j) ⊆ p.2)
          else ∅ := by
      intro π hπ
      simp only [badR, Ω, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      push Not at hπ
      rcases hπ with ⟨S, hle, hlt⟩
      let U := rightNbr π S
      have hSU : ∀ j : Fin d, S.image (π j) ⊆ U := by
        intro j b hb
        rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
        simp only [U, rightNbr, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, by simpa using ha⟩
      have ha1 : 1 ≤ S.card := by
        by_contra h0
        have hS0 : S.card = 0 := by omega
        rw [hS0] at hlt; simp at hlt
      have hab : S.card ≤ U.card := by
        have hdpos : 0 < d := by dsimp [d, halverDepth]; omega
        have hsub : S.image (π ⟨0, hdpos⟩) ⊆ U := hSU ⟨0, hdpos⟩
        rw [← Finset.card_image_of_injective S (π ⟨0, hdpos⟩).injective]
        exact Finset.card_le_card hsub
      have hbr : U.card < (r - 1) * S.card := by
        cases r with | zero => omega | succ r' => simp at hlt ⊢; nlinarith
      have hbra : U.card < r * S.card := by
        have : (r - 1) * S.card ≤ r * S.card := Nat.mul_le_mul_right _ (Nat.sub_le r 1)
        omega
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_range]
      refine ⟨S.card, ⟨ha1, by omega⟩, U.card, hbra, ?_⟩
      have hcond : S.card ≤ U.card ∧ S.card + U.card ≤ s ∧ U.card < (r - 1) * S.card :=
        ⟨hab, hle, hbr⟩
      rw [dite_eq_left hcond]
      refine Finset.mem_biUnion.mpr ⟨(S, U), ?_, ?_⟩
      · simp [goodPairs, Finset.mem_powersetCard]
      · simp [Ω, hSU]
    have hcard_le : badR.card ≤ ∑ a ∈ Finset.Icc 1 s, ∑ b ∈ Finset.range (r * a),
        if a ≤ b ∧ a + b ≤ s ∧ b < (r - 1) * a then
          ∑ p ∈ goodPairs a b, (Ω.filter (fun π => ∀ j : Fin d, p.1.image (π j) ⊆ p.2)).card
        else 0 := by
      calc badR.card
          ≤ ((Finset.Icc 1 s).biUnion _).card := Finset.card_le_card hcover
        _ ≤ ∑ a ∈ Finset.Icc 1 s, _ := Finset.card_biUnion_le
        _ ≤ ∑ a ∈ Finset.Icc 1 s, ∑ b ∈ Finset.range (r * a), _ :=
            Finset.sum_le_sum fun a _ => Finset.card_biUnion_le
        _ ≤ _ := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            split_ifs
            · exact Finset.card_biUnion_le
            · simp
    -- Multiply by 4^s: each a-term * 4^s <= s!^d * 4^(s - a) / 4? Check:
    -- For each (a, b) valid:
    -- 4 * (r * a) * 4^a * (∑ p ∈ goodPairs a b, cnt(p)) <= s!^d
    have hterm_ab : ∀ a ∈ Finset.Icc 1 s, ∀ b ∈ Finset.range (r * a),
        4 * (r * a) * 4 ^ a *
          (if a ≤ b ∧ a + b ≤ s ∧ b < (r - 1) * a then
            ∑ p ∈ goodPairs a b, (Ω.filter (fun π => ∀ j : Fin d, p.1.image (π j) ⊆ p.2)).card
          else 0) ≤ Nat.factorial s ^ d := by
      intro a ha b _
      split_ifs with hcond
      · rcases hcond with ⟨hab, hsum, hbr⟩
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hgp : (goodPairs a b).card = Nat.choose s a * Nat.choose s b := by
          simp [goodPairs, Finset.card_powersetCard]
        have hsum_le : ∑ p ∈ goodPairs a b,
            (4 * (r * a) * 4 ^ a *
              (Ω.filter (fun π => ∀ j : Fin d, p.1.image (π j) ⊆ p.2)).card *
              (goodPairs a b).card) ≤
            ∑ _p ∈ goodPairs a b, Nat.factorial s ^ d := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [hgp]
          simp only [goodPairs, Finset.mem_product, Finset.mem_powersetCard] at hp
          have hbnd := card_bad_pair_pow_bound hr ha1 hab hsum hbr rfl p.1 p.2 hp.1.2 hp.2.2
          simpa [mul_assoc] using hbnd
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
        have hpull : ∑ p ∈ goodPairs a b,
            (4 * (r * a) * 4 ^ a *
              (Ω.filter (fun π => ∀ j : Fin d, p.1.image (π j) ⊆ p.2)).card *
              (goodPairs a b).card) =
            (goodPairs a b).card * (4 * (r * a) * 4 ^ a *
              ∑ p ∈ goodPairs a b,
                (Ω.filter (fun π => ∀ j : Fin d, p.1.image (π j) ⊆ p.2)).card) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hpull] at hsum_le
        have hgp_pos : 0 < (goodPairs a b).card := by
          rw [hgp]
          exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
        exact Nat.le_of_mul_le_mul_left hsum_le hgp_pos
      · simp
    -- Sum over b ∈ range (r * a): 4 * 4^a * (sum over b) <= s!^d
    have hterm_a : ∀ a ∈ Finset.Icc 1 s,
        4 * 4 ^ a * (∑ b ∈ Finset.range (r * a),
          if a ≤ b ∧ a + b ≤ s ∧ b < (r - 1) * a then
            ∑ p ∈ goodPairs a b, (Ω.filter (fun π => ∀ j : Fin d, p.1.image (π j) ⊆ p.2)).card
          else 0) ≤ Nat.factorial s ^ d := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hra_pos : 0 < r * a := Nat.mul_pos (by omega) (by omega)
      have hsum := Finset.sum_le_sum (s := Finset.range (r * a)) fun b hb => hterm_ab a ha b hb
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      set B_a := ∑ b ∈ Finset.range (r * a),
        if a ≤ b ∧ a + b ≤ s ∧ b < (r - 1) * a then
          ∑ p ∈ goodPairs a b, (Ω.filter (fun π => ∀ j : Fin d, p.1.image (π j) ⊆ p.2)).card
        else 0
      have hre : 4 * (r * a) * 4 ^ a * B_a = (r * a) * (4 * 4 ^ a * B_a) := by ring
      rw [hre] at hsum
      exact Nat.le_of_mul_le_mul_left hsum hra_pos
    -- Multiply by 4^s: 2 * 4^s * badR.card <= 2 * ∑_{a=1}^s 4^(s - a) * s!^d < 4^s * s!^d
    have hmul4 : 4 ^ s * (2 * badR.card) ≤ (2 * ∑ a ∈ Finset.Icc 1 s, 4 ^ (s - a)) * Nat.factorial s ^ d := by
      have hstep1 : 4 ^ s * (2 * badR.card) ≤
          ∑ a ∈ Finset.Icc 1 s, 2 * 4 ^ (s - a) * (4 ^ a *
            (∑ b ∈ Finset.range (r * a),
              if a ≤ b ∧ a + b ≤ s ∧ b < (r - 1) * a then
                ∑ p ∈ goodPairs a b, (Ω.filter (fun π => ∀ j : Fin d, p.1.image (π j) ⊆ p.2)).card
              else 0)) := by
        calc 4 ^ s * (2 * badR.card)
            ≤ 4 ^ s * (2 * ∑ a ∈ Finset.Icc 1 s, _) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard_le)
          _ = ∑ a ∈ Finset.Icc 1 s, 4 ^ s * (2 * _) := by
              rw [Finset.mul_sum, Finset.mul_sum]
          _ = _ := by
              refine Finset.sum_congr rfl fun a ha => ?_
              have has : a ≤ s := (Finset.mem_Icc.mp ha).2
              have h4 : 4 ^ s = 4 ^ (s - a) * 4 ^ a := by
                rw [← Nat.pow_add, Nat.sub_add_cancel has]
              rw [h4]; ring
      have hstep2 : ∑ a ∈ Finset.Icc 1 s, 2 * 4 ^ (s - a) * (4 ^ a *
            (∑ b ∈ Finset.range (r * a),
              if a ≤ b ∧ a + b ≤ s ∧ b < (r - 1) * a then
                ∑ p ∈ goodPairs a b, (Ω.filter (fun π => ∀ j : Fin d, p.1.image (π j) ⊆ p.2)).card
              else 0)) ≤
          ∑ a ∈ Finset.Icc 1 s, 2 * 4 ^ (s - a) * Nat.factorial s ^ d := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hta := hterm_a a ha
        set S_a := ∑ b ∈ Finset.range (r * a),
          if a ≤ b ∧ a + b ≤ s ∧ b < (r - 1) * a then
            ∑ p ∈ goodPairs a b, (Ω.filter (fun π => ∀ j : Fin d, p.1.image (π j) ⊆ p.2)).card
          else 0
        have hle : 4 ^ a * S_a ≤ Nat.factorial s ^ d :=
          le_trans (Nat.mul_le_mul_right S_a (show 4 ^ a ≤ 4 * 4 ^ a by omega)) hta
        exact Nat.mul_le_mul_left _ hle
      calc 4 ^ s * (2 * badR.card)
          ≤ ∑ a ∈ Finset.Icc 1 s, 2 * 4 ^ (s - a) * Nat.factorial s ^ d := le_trans hstep1 hstep2
        _ = (2 * ∑ a ∈ Finset.Icc 1 s, 4 ^ (s - a)) * Nat.factorial s ^ d := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hlt4 : (2 * ∑ a ∈ Finset.Icc 1 s, 4 ^ (s - a)) * Nat.factorial s ^ d <
        4 ^ s * Nat.factorial s ^ d :=
      Nat.mul_lt_mul_of_pos_right (sum_four_pow_lt s) (Nat.pow_pos (Nat.factorial_pos s))
    have hstrict : 4 ^ s * (2 * badR.card) < 4 ^ s * Nat.factorial s ^ d :=
      lt_of_le_of_lt hmul4 hlt4
    exact Nat.lt_of_mul_lt_mul_left hstrict
  have hunion_lt : (badL ∪ badR).card < Ω.card := by
    have h1 := Finset.card_union_le badL badR
    rw [hsymm] at h1
    rw [hΩ]
    omega
  have hne : (Ω \ (badL ∪ badR)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Ω ⊆ badL ∪ badR := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  rcases hne with ⟨π, hπ⟩
  rw [Finset.mem_sdiff, Finset.mem_union] at hπ
  have hnotL : π ∉ badL := fun h => hπ.2 (Or.inl h)
  have hnotR : π ∉ badR := fun h => hπ.2 (Or.inr h)
  simp only [badL, badR, Ω, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotL hnotR
  exact ⟨π, hnotL, hnotR⟩

/-- **Unconditional Existence of `O(r²)`-Depth `r`-Halvers (`exists_eps_halver`):**
For every `r ≥ 1` and every `s : ℕ`, there exists an `r`-halver on `2 * s` wires of depth
`halverDepth r = 4 * r ^ 2 + 9 * r + 1` and size `halverDepth r * s`. -/
theorem exists_eps_halver (r s : ℕ) (hr : 1 ≤ r) :
    ∃ N : CompNet (2 * s),
      N.depth = halverDepth r ∧ N.size = halverDepth r * s ∧ IsEpsHalver r N := by
  rcases exists_bipartite_expander r s hr with ⟨π, hπ⟩
  exact ⟨matchingHalverNet π, matchingHalverNet_depth π, matchingHalverNet_size π,
    matchingExpander_to_eps_halver hπ⟩

/-- Canonical chosen `r`-halver on `2 * s` wires of depth `halverDepth r`. -/
noncomputable def canonicalEpsHalver (r s : ℕ) (hr : 1 ≤ r) : CompNet (2 * s) :=
  Classical.choose (exists_eps_halver r s hr)

/-- Depth of `canonicalEpsHalver r s hr` is `halverDepth r`. -/
theorem canonicalEpsHalver_depth (r s : ℕ) (hr : 1 ≤ r) :
    (canonicalEpsHalver r s hr).depth = halverDepth r :=
  (Classical.choose_spec (exists_eps_halver r s hr)).1

/-- Size of `canonicalEpsHalver r s hr` is `halverDepth r * s`. -/
theorem canonicalEpsHalver_size (r s : ℕ) (hr : 1 ≤ r) :
    (canonicalEpsHalver r s hr).size = halverDepth r * s :=
  (Classical.choose_spec (exists_eps_halver r s hr)).2.1

/-- `canonicalEpsHalver r s hr` satisfies `IsEpsHalver r`. -/
theorem canonicalEpsHalver_spec (r s : ℕ) (hr : 1 ≤ r) :
    IsEpsHalver r (canonicalEpsHalver r s hr) :=
  (Classical.choose_spec (exists_eps_halver r s hr)).2.2

/-! ## Section 4: Iterated Halving `ε`-Near-Sorter / `(ε, k)`-Separator -/

/-- One step of dyadic fringe-shrinking down to threshold `2 * h`: if `2 * h ≤ s`, replace `s` by
`⌈s / 2⌉ = (s + 1) / 2`, otherwise stop. -/
def shrinkStep (h s : ℕ) : ℕ :=
  if 2 * h ≤ s then (s + 1) / 2 else s

/-- `shrinkStep h s` is always at most `s`. -/
theorem shrinkStep_le (h s : ℕ) : shrinkStep h s ≤ s := by
  unfold shrinkStep
  split_ifs <;> omega

/-- Iterating `shrinkStep h` never increases `s`. -/
theorem shrinkStep_iterate_le (h steps s : ℕ) : (shrinkStep h)^[steps] s ≤ s := by
  induction steps with
  | zero => exact le_refl s
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (shrinkStep_le h _) ih

/-- Whenever `2 * h ≤ s` and `1 ≤ h`, `shrinkStep h s ≥ h`. -/
theorem shrinkStep_ge_of_ge {h s : ℕ} (h2 : 2 * h ≤ s) : h ≤ shrinkStep h s := by
  simp only [shrinkStep, h2, ↓reduceIte]
  omega

/-- If `s < 2 * h`, then `shrinkStep h s = s`. -/
theorem shrinkStep_eq_of_lt {h s : ℕ} (hlt : s < 2 * h) : shrinkStep h s = s := by
  simp [shrinkStep, not_le.mpr hlt]

/-- If `s ≤ 2 ^ steps * h` and `1 ≤ h`, then `(shrinkStep h)^[steps] s < 2 * h`. -/
theorem shrinkStep_iterate_lt {h steps s : ℕ} (hh : 1 ≤ h) (hs : s ≤ 2 ^ steps * h) :
    (shrinkStep h)^[steps] s < 2 * h := by
  have haux : ∀ k s₀, s₀ - 1 < 2 ^ k * (2 * h - 1) → (shrinkStep h)^[k] s₀ < 2 * h := by
    intro k
    induction k with
    | zero =>
      intro s₀ hs₀
      simp at hs₀ ⊢
      omega
    | succ k ih =>
      intro s₀ hs₀
      rw [Function.iterate_succ_apply]
      by_cases h2 : 2 * h ≤ s₀
      · simp only [shrinkStep, h2, ↓reduceIte]
        apply ih
        rw [Nat.pow_succ] at hs₀
        have hmul : 2 ^ k * 2 * (2 * h - 1) = 2 * (2 ^ k * (2 * h - 1)) := by ring
        rw [hmul] at hs₀
        omega
      · have hlt : s₀ < 2 * h := not_le.mp h2
        rw [shrinkStep_eq_of_lt hlt]
        have hfix : ∀ t, (shrinkStep h)^[t] s₀ = s₀ := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply', iht, shrinkStep_eq_of_lt hlt]
        rw [hfix]
        exact hlt
  apply haux steps s
  have h1 : h ≤ 2 * h - 1 := by omega
  have h2 : 2 ^ steps * h ≤ 2 ^ steps * (2 * h - 1) := Nat.mul_le_mul_left _ h1
  have hpos : 0 < 2 ^ steps * (2 * h - 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  omega

/-- Left-chain halving network of `steps` rounds shrinking `[0, s)` down to `[0, (shrinkStep h)^[steps] s)`. -/
noncomputable def leftChainNet (r steps m : ℕ) (hr : 1 ≤ r) (h s : ℕ) (hs : s ≤ m) : CompNet m :=
  match steps with
  | 0 => []
  | k + 1 =>
    let stepNet : CompNet m :=
      if h2 : 2 * h ≤ s then
        subintervalNet (s % 2) (2 * (s / 2)) (by omega) (canonicalEpsHalver r (s / 2) hr)
      else []
    stepNet ++ leftChainNet r k m hr h (shrinkStep h s) (le_trans (shrinkStep_le h s) hs)

/-- Right-chain halving network of `steps` rounds shrinking `[m' - s, m')` symmetrically. -/
noncomputable def rightChainNet (r steps m m' : ℕ) (hr : 1 ≤ r) (h s : ℕ)
    (hm' : m' ≤ m) (hs : s ≤ m') : CompNet m :=
  match steps with
  | 0 => []
  | k + 1 =>
    let stepNet : CompNet m :=
      if h2 : 2 * h ≤ s then
        subintervalNet (m' - s) (2 * (s / 2)) (by omega) (canonicalEpsHalver r (s / 2) hr)
      else []
    stepNet ++ rightChainNet r k m m' hr h (shrinkStep h s) hm' (le_trans (shrinkStep_le h s) hs)

/-- Depth of `leftChainNet` is at most `steps * halverDepth r`. -/
theorem leftChainNet_depth_le (r steps m : ℕ) (hr : 1 ≤ r) (h s : ℕ) (hs : s ≤ m) :
    (leftChainNet r steps m hr h s hs).depth ≤ steps * halverDepth r := by
  induction steps generalizing s with
  | zero => simp [leftChainNet, CompNet.depth]
  | succ k ih =>
    unfold leftChainNet
    dsimp only
    rw [CompNet.depth_append]
    have hstep : (if h2 : 2 * h ≤ s then
        subintervalNet (s % 2) (2 * (s / 2)) (by omega) (canonicalEpsHalver r (s / 2) hr)
      else ([] : CompNet m)).depth ≤ halverDepth r := by
      split_ifs
      · simp [canonicalEpsHalver_depth]
      · simp [CompNet.depth]
    have hrest := ih (shrinkStep h s) (le_trans (shrinkStep_le h s) hs)
    rw [Nat.add_mul, one_mul]
    omega

/-- Depth of `rightChainNet` is at most `steps * halverDepth r`. -/
theorem rightChainNet_depth_le (r steps m m' : ℕ) (hr : 1 ≤ r) (h s : ℕ)
    (hm' : m' ≤ m) (hs : s ≤ m') :
    (rightChainNet r steps m m' hr h s hm' hs).depth ≤ steps * halverDepth r := by
  induction steps generalizing s with
  | zero => simp [rightChainNet, CompNet.depth]
  | succ k ih =>
    unfold rightChainNet
    dsimp only
    rw [CompNet.depth_append]
    have hstep : (if h2 : 2 * h ≤ s then
        subintervalNet (m' - s) (2 * (s / 2)) (by omega) (canonicalEpsHalver r (s / 2) hr)
      else ([] : CompNet m)).depth ≤ halverDepth r := by
      split_ifs
      · simp [canonicalEpsHalver_depth]
      · simp [CompNet.depth]
    have hrest := ih (shrinkStep h s) (le_trans (shrinkStep_le h s) hs)
    rw [Nat.add_mul, one_mul]
    omega

/-- `leftChainNet` leaves every wire `≥ s` completely unchanged. -/
theorem leftChainNet_eval_ge {α : Type*} [LinearOrder α]
    (r steps m : ℕ) (hr : 1 ≤ r) (h s : ℕ) (hs : s ≤ m) (v : Fin m → α)
    (i : Fin m) (hi : s ≤ i.val) :
    (leftChainNet r steps m hr h s hs).eval v i = v i := by
  induction steps generalizing s v with
  | zero => rfl
  | succ k ih =>
    simp only [leftChainNet, CompNet.eval_append]
    have hi' : shrinkStep h s ≤ i.val := le_trans (shrinkStep_le h s) hi
    rw [ih (shrinkStep h s) (le_trans (shrinkStep_le h s) hs) _ hi']
    split_ifs with h2
    · exact subintervalNet_eval_out _ _ _ _ v i (by omega)
    · rfl

/-- `rightChainNet` leaves every wire outside `[m' - s, m')` completely unchanged. -/
theorem rightChainNet_eval_out {α : Type*} [LinearOrder α]
    (r steps m m' : ℕ) (hr : 1 ≤ r) (h s : ℕ) (hm' : m' ≤ m) (hs : s ≤ m') (v : Fin m → α)
    (i : Fin m) (hi : i.val < m' - s ∨ m' ≤ i.val) :
    (rightChainNet r steps m m' hr h s hm' hs).eval v i = v i := by
  induction steps generalizing s v with
  | zero => rfl
  | succ k ih =>
    simp only [rightChainNet, CompNet.eval_append]
    have hle := shrinkStep_le h s
    have hi' : i.val < m' - shrinkStep h s ∨ m' ≤ i.val := by omega
    rw [ih (shrinkStep h s) (le_trans hle hs) _ hi']
    split_ifs with h2
    · exact subintervalNet_eval_out _ _ _ _ v i (by omega)
    · rfl

/-- `leftChainNet` preserves the total count of any predicate `P` on `[0, s)`. -/
theorem leftChainNet_card_prefix {α : Type*} [LinearOrder α]
    (r steps m : ℕ) (hr : 1 ≤ r) (h s : ℕ) (hs : s ≤ m) (v : Fin m → α)
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin m =>
      i.val < s ∧ P ((leftChainNet r steps m hr h s hs).eval v i))).card =
    (Finset.univ.filter (fun i : Fin m => i.val < s ∧ P (v i))).card := by
  have htot := (leftChainNet r steps m hr h s hs).eval_card_filter_eq v P
  have hsplit : ∀ u : Fin m → α,
      (Finset.univ.filter (fun i : Fin m => P (u i))).card =
      (Finset.univ.filter (fun i : Fin m => i.val < s ∧ P (u i))).card +
      (Finset.univ.filter (fun i : Fin m => s ≤ i.val ∧ P (u i))).card := by
    intro u
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · intro hp; by_cases hlt : i.val < s <;> [exact Or.inl ⟨hlt, hp⟩; exact Or.inr ⟨not_lt.mp hlt, hp⟩]
      · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hge : (Finset.univ.filter (fun i : Fin m =>
      s ≤ i.val ∧ P ((leftChainNet r steps m hr h s hs).eval v i))).card =
      (Finset.univ.filter (fun i : Fin m => s ≤ i.val ∧ P (v i))).card := by
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun hi => by rw [leftChainNet_eval_ge r steps m hr h s hs v i hi]
  rw [hsplit _, hsplit v, hge] at htot
  omega

/-- `rightChainNet` preserves the total count of any predicate `P` on `[m' - s, m')`. -/
theorem rightChainNet_card_suffix {α : Type*} [LinearOrder α]
    (r steps m m' : ℕ) (hr : 1 ≤ r) (h s : ℕ) (hm' : m' ≤ m) (hs : s ≤ m') (v : Fin m → α)
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin m =>
      m' - s ≤ i.val ∧ i.val < m' ∧
      P ((rightChainNet r steps m m' hr h s hm' hs).eval v i))).card =
    (Finset.univ.filter (fun i : Fin m =>
      m' - s ≤ i.val ∧ i.val < m' ∧ P (v i))).card := by
  have htot := (rightChainNet r steps m m' hr h s hm' hs).eval_card_filter_eq v P
  have hsplit : ∀ u : Fin m → α,
      (Finset.univ.filter (fun i : Fin m => P (u i))).card =
      (Finset.univ.filter (fun i : Fin m =>
        m' - s ≤ i.val ∧ i.val < m' ∧ P (u i))).card +
      (Finset.univ.filter (fun i : Fin m =>
        (i.val < m' - s ∨ m' ≤ i.val) ∧ P (u i))).card := by
    intro u
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · intro hp
        by_cases h1 : m' - s ≤ i.val ∧ i.val < m'
        · exact Or.inl ⟨h1.1, h1.2, hp⟩
        · exact Or.inr ⟨by omega, hp⟩
      · rintro (⟨_, _, hp⟩ | ⟨_, hp⟩) <;> exact hp
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hout : (Finset.univ.filter (fun i : Fin m =>
      (i.val < m' - s ∨ m' ≤ i.val) ∧
      P ((rightChainNet r steps m m' hr h s hm' hs).eval v i))).card =
      (Finset.univ.filter (fun i : Fin m =>
        (i.val < m' - s ∨ m' ≤ i.val) ∧ P (v i))).card := by
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun hi => by rw [rightChainNet_eval_out r steps m m' hr h s hm' hs v i hi]
  rw [hsplit _, hsplit v, hout] at htot
  omega

/-- **Left-Chain Straggler Bound:** for any downward-closed predicate `φ` whose total count on
`[0, s)` is at most `h`, after `leftChainNet` the number of `φ`-items left in the ejected middle
`[(shrinkStep h)^[steps] s, s)` is at most `(steps / r)` times the input count on `[0, s)`. -/
theorem leftChainNet_downward_middle_bound {α : Type*} [LinearOrder α]
    (r steps m : ℕ) (hr : 1 ≤ r) (h s : ℕ) (hs : s ≤ m) (v : Fin m → α)
    (φ : α → Prop) [DecidablePred φ]
    (hdown : ∀ x y, x ≤ y → φ y → φ x)
    (hq : (Finset.univ.filter (fun i : Fin m => i.val < s ∧ φ (v i))).card ≤ h) :
    r * (Finset.univ.filter (fun i : Fin m =>
      (shrinkStep h)^[steps] s ≤ i.val ∧ i.val < s ∧
      φ ((leftChainNet r steps m hr h s hs).eval v i))).card ≤
    steps * (Finset.univ.filter (fun i : Fin m => i.val < s ∧ φ (v i))).card := by
  induction steps generalizing s v with
  | zero =>
    refine le_trans (Nat.mul_le_mul_left r (m := 0) ?_) (by simp)
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    simp only [Function.iterate_zero, id_eq] at h
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [leftChainNet, CompNet.eval_append]
    by_cases h2 : 2 * h ≤ s
    · simp only [h2, ↓reduceDIte]
      set q := s / 2
      set off := s % 2
      set s' := shrinkStep h s
      have hs'_eq : s' = off + q := by
        simp only [s', shrinkStep, h2, ↓reduceIte, off, q]; omega
      set stepN := subintervalNet off (2 * q) (by omega : off + 2 * q ≤ m)
        (canonicalEpsHalver r q hr)
      set v1 := stepN.eval v
      -- Split [f, s) into [f, s') and [s', s) where f = (shrinkStep h)^[k] s'
      set f := (shrinkStep h)^[k] s'
      have hf_le : f ≤ s' := shrinkStep_iterate_le h k s'
      have hs'_le : s' ≤ s := shrinkStep_le h s
      have hdisj_split :
          (Finset.univ.filter (fun i : Fin m =>
            f ≤ i.val ∧ i.val < s ∧
            φ ((leftChainNet r k m hr h s' (le_trans hs'_le hs)).eval v1 i))).card =
          (Finset.univ.filter (fun i : Fin m =>
            f ≤ i.val ∧ i.val < s' ∧
            φ ((leftChainNet r k m hr h s' (le_trans hs'_le hs)).eval v1 i))).card +
          (Finset.univ.filter (fun i : Fin m =>
            s' ≤ i.val ∧ i.val < s ∧
            φ ((leftChainNet r k m hr h s' (le_trans hs'_le hs)).eval v1 i))).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2', hp⟩
            by_cases hlt : i.val < s'
            · exact Or.inl ⟨h1, hlt, hp⟩
            · exact Or.inr ⟨not_lt.mp hlt, h2', hp⟩
          · rintro (⟨h1, h2', hp⟩ | ⟨h1, h2', hp⟩) <;> exact ⟨by omega, by omega, hp⟩
        · rw [Finset.disjoint_filter]; intro i _ h1 h2'; omega
      rw [hdisj_split, mul_add]
      -- On [s', s), leftChainNet leaves wires untouched!
      have hhi_eq :
          (Finset.univ.filter (fun i : Fin m =>
            s' ≤ i.val ∧ i.val < s ∧
            φ ((leftChainNet r k m hr h s' (le_trans hs'_le hs)).eval v1 i))).card =
          (Finset.univ.filter (fun i : Fin m => s' ≤ i.val ∧ i.val < s ∧ φ (v1 i))).card := by
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun hge => and_congr_right fun _ => by
          rw [leftChainNet_eval_ge r k m hr h s' (le_trans hs'_le hs) v1 i hge]
      rw [hhi_eq]
      -- Count on [0, s) is preserved by stepN (which acts only on [off, s) ⊆ [0, s))
      have hcnt_v1_le : (Finset.univ.filter (fun i : Fin m => i.val < s' ∧ φ (v1 i))).card ≤
          (Finset.univ.filter (fun i : Fin m => i.val < s ∧ φ (v i))).card := by
        have hstep_pres : (Finset.univ.filter (fun i : Fin m => i.val < s ∧ φ (v1 i))).card =
            (Finset.univ.filter (fun i : Fin m => i.val < s ∧ φ (v i))).card := by
          have htot := stepN.eval_card_filter_eq v φ
          have hsp : ∀ u : Fin m → α,
              (Finset.univ.filter (fun i : Fin m => φ (u i))).card =
              (Finset.univ.filter (fun i : Fin m => i.val < s ∧ φ (u i))).card +
              (Finset.univ.filter (fun i : Fin m => s ≤ i.val ∧ φ (u i))).card := by
            intro u
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
              constructor
              · intro hp; by_cases hlt : i.val < s <;> [exact Or.inl ⟨hlt, hp⟩; exact Or.inr ⟨not_lt.mp hlt, hp⟩]
              · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
            · rw [Finset.disjoint_filter]; intro i _ h1 h2'; omega
          have hout : (Finset.univ.filter (fun i : Fin m => s ≤ i.val ∧ φ (v1 i))).card =
              (Finset.univ.filter (fun i : Fin m => s ≤ i.val ∧ φ (v i))).card := by
            congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact and_congr_right fun hi => by
              rw [show v1 i = v i from subintervalNet_eval_out off (2 * q) (by omega) _ v i (by omega)]
          rw [hsp v1, hsp v, hout] at htot
          omega
        rw [← hstep_pres]
        refine Finset.card_le_card fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨lt_of_lt_of_le hi.1 hs'_le, hi.2⟩
      -- Apply IH to [f, s')
      have hih := ih s' (le_trans hs'_le hs) v1 (le_trans hcnt_v1_le hq)
      have hih' : r * (Finset.univ.filter (fun i : Fin m =>
          f ≤ i.val ∧ i.val < s' ∧
          φ ((leftChainNet r k m hr h s' (le_trans hs'_le hs)).eval v1 i))).card ≤
          k * (Finset.univ.filter (fun i : Fin m => i.val < s ∧ φ (v i))).card :=
        le_trans hih (Nat.mul_le_mul_left k hcnt_v1_le)
      -- Apply halver bound to [s', s) = right half of canonicalEpsHalver on [off, off + 2*q)
      have hhalv := (canonicalEpsHalver_spec r q hr).downward_right_bound hr
        (sliceVec off (2 * q) (by omega) v) φ hdown
      dsimp only at hhalv
      have hslice_le : (Finset.univ.filter (fun i : Fin (2 * q) =>
          φ (sliceVec off (2 * q) (by omega) v i))).card ≤
          (Finset.univ.filter (fun i : Fin m => i.val < s ∧ φ (v i))).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin (2 * q) => ⟨off + i.val, by omega⟩) ?_ ?_
        · intro i hi
          rw [Finset.mem_coe] at hi ⊢
          have hi' := (Finset.mem_filter.mp hi).2
          simp only [sliceVec] at hi'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, hi'⟩
        · intro i₁ _ i₂ _ heq
          have hv := congrArg Fin.val heq
          simp only at hv
          exact Fin.ext (by omega)
      have hq_ge : h ≤ q := by simp only [q]; omega
      have hslice_le_q : (Finset.univ.filter (fun i : Fin (2 * q) =>
          φ (sliceVec off (2 * q) (by omega) v i))).card ≤ q :=
        le_trans hslice_le (le_trans hq hq_ge)
      have hright_eq :
          (Finset.univ.filter (fun i : Fin m => s' ≤ i.val ∧ i.val < s ∧ φ (v1 i))).card =
          (Finset.univ.filter (fun j : Fin q =>
            φ ((canonicalEpsHalver r q hr).eval (sliceVec off (2 * q) (by omega) v)
              (rightWire j)))).card := by
        refine Finset.card_bij
          (fun i hi => ⟨i.val - s', by
            have hm := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rcases hi with ⟨hge, hlt, hp⟩
          let j : Fin q := ⟨i.val - s', by omega⟩
          have hidx : (⟨off + (rightWire j).val, by omega⟩ : Fin m) = i := by
            ext; simp only [rightWire, j]; omega
          have hev := subintervalNet_eval_in off (2 * q) (by omega)
            (canonicalEpsHalver r q hr) v (rightWire j)
          rw [hidx] at hev
          have hi2 : φ ((subintervalNet off (2 * q) (by omega) (canonicalEpsHalver r q hr)).eval v i) :=
            hp
          rw [hev] at hi2
          exact hi2
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          have hv := congrArg Fin.val heq
          simp only at hv
          exact Fin.ext (by omega)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨off + (rightWire j).val, by omega⟩, ?_, by ext; simp [rightWire]; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simp [rightWire]; omega, by simp [rightWire]; omega, ?_⟩
          have hev := subintervalNet_eval_in off (2 * q) (by omega)
            (canonicalEpsHalver r q hr) v (rightWire j)
          dsimp only [v1, stepN]
          rw [hev]
          exact hj
      rw [hright_eq]
      rw [min_eq_left hslice_le_q, Nat.sub_eq_zero_of_le hslice_le_q, Nat.mul_zero, Nat.add_zero] at hhalv
      have hhi_bnd := le_trans hhalv hslice_le
      rw [Nat.add_mul, one_mul]
      linarith
    · simp only [h2, ↓reduceDIte, CompNet.eval_nil]
      have hs'_eq : shrinkStep h s = s := shrinkStep_eq_of_lt (not_le.mp h2)
      have hih := ih (shrinkStep h s) (le_trans (shrinkStep_le h s) hs) v (by simpa [hs'_eq] using hq)
      simp only [hs'_eq] at hih ⊢
      have hmono : k * (Finset.univ.filter (fun i : Fin m => i.val < s ∧ φ (v i))).card ≤
          (k + 1) * (Finset.univ.filter (fun i : Fin m => i.val < s ∧ φ (v i))).card :=
        Nat.mul_le_mul_right _ (Nat.le_succ k)
      exact le_trans hih hmono

/-- **Right-Chain Straggler Bound:** dual of `leftChainNet_downward_middle_bound` for any
upward-closed predicate `ψ` with count `≤ h` on `[m' - s, m')`. -/
theorem rightChainNet_upward_middle_bound {α : Type*} [LinearOrder α]
    (r steps m m' : ℕ) (hr : 1 ≤ r) (h s : ℕ) (hm' : m' ≤ m) (hs : s ≤ m') (v : Fin m → α)
    (ψ : α → Prop) [DecidablePred ψ]
    (hup : ∀ x y, x ≤ y → ψ x → ψ y)
    (hq : (Finset.univ.filter (fun i : Fin m => m' - s ≤ i.val ∧ i.val < m' ∧ ψ (v i))).card ≤ h) :
    r * (Finset.univ.filter (fun i : Fin m =>
      m' - s ≤ i.val ∧ i.val < m' - (shrinkStep h)^[steps] s ∧
      ψ ((rightChainNet r steps m m' hr h s hm' hs).eval v i))).card ≤
    steps * (Finset.univ.filter (fun i : Fin m =>
      m' - s ≤ i.val ∧ i.val < m' ∧ ψ (v i))).card := by
  induction steps generalizing s v with
  | zero =>
    refine le_trans (Nat.mul_le_mul_left r (m := 0) ?_) (by simp)
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    simp only [Function.iterate_zero, id_eq] at h
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [rightChainNet, CompNet.eval_append]
    by_cases h2 : 2 * h ≤ s
    · simp only [h2, ↓reduceDIte]
      set q := s / 2
      set s' := shrinkStep h s
      have hs'_le : s' ≤ s := shrinkStep_le h s
      have hcut : m' - s' = m' - s + q := by
        simp only [s', shrinkStep, h2, ↓reduceIte, q]; omega
      set stepN := subintervalNet (m' - s) (2 * q) (by omega : m' - s + 2 * q ≤ m)
        (canonicalEpsHalver r q hr)
      set v1 := stepN.eval v
      set f := (shrinkStep h)^[k] s'
      have hf_le : f ≤ s' := shrinkStep_iterate_le h k s'
      -- Split [m' - s, m' - f) into [m' - s, m' - s') and [m' - s', m' - f)
      have hdisj_split :
          (Finset.univ.filter (fun i : Fin m =>
            m' - s ≤ i.val ∧ i.val < m' - f ∧
            ψ ((rightChainNet r k m m' hr h s' hm' (le_trans hs'_le hs)).eval v1 i))).card =
          (Finset.univ.filter (fun i : Fin m =>
            m' - s ≤ i.val ∧ i.val < m' - s' ∧
            ψ ((rightChainNet r k m m' hr h s' hm' (le_trans hs'_le hs)).eval v1 i))).card +
          (Finset.univ.filter (fun i : Fin m =>
            m' - s' ≤ i.val ∧ i.val < m' - f ∧
            ψ ((rightChainNet r k m m' hr h s' hm' (le_trans hs'_le hs)).eval v1 i))).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2', hp⟩
            by_cases hlt : i.val < m' - s'
            · exact Or.inl ⟨h1, hlt, hp⟩
            · exact Or.inr ⟨not_lt.mp hlt, h2', hp⟩
          · rintro (⟨h1, h2', hp⟩ | ⟨h1, h2', hp⟩) <;> exact ⟨by omega, by omega, hp⟩
        · rw [Finset.disjoint_filter]; intro i _ h1 h2'; omega
      rw [hdisj_split, mul_add]
      -- On [m' - s, m' - s'), rightChainNet leaves wires untouched!
      have hlo_eq :
          (Finset.univ.filter (fun i : Fin m =>
            m' - s ≤ i.val ∧ i.val < m' - s' ∧
            ψ ((rightChainNet r k m m' hr h s' hm' (le_trans hs'_le hs)).eval v1 i))).card =
          (Finset.univ.filter (fun i : Fin m =>
            m' - s ≤ i.val ∧ i.val < m' - s' ∧ ψ (v1 i))).card := by
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun _ => and_congr_right fun hlt => by
          rw [rightChainNet_eval_out r k m m' hr h s' hm' (le_trans hs'_le hs) v1 i (Or.inl hlt)]
      rw [hlo_eq]
      -- Count on [m' - s, m') is preserved by stepN (which acts only on [m' - s, m' - s + 2*q) ⊆ [m' - s, m'))
      have hcnt_v1_le :
          (Finset.univ.filter (fun i : Fin m =>
            m' - s' ≤ i.val ∧ i.val < m' ∧ ψ (v1 i))).card ≤
          (Finset.univ.filter (fun i : Fin m =>
            m' - s ≤ i.val ∧ i.val < m' ∧ ψ (v i))).card := by
        have hstep_pres :
            (Finset.univ.filter (fun i : Fin m =>
              m' - s ≤ i.val ∧ i.val < m' ∧ ψ (v1 i))).card =
            (Finset.univ.filter (fun i : Fin m =>
              m' - s ≤ i.val ∧ i.val < m' ∧ ψ (v i))).card := by
          have htot := stepN.eval_card_filter_eq v ψ
          have hsp : ∀ u : Fin m → α,
              (Finset.univ.filter (fun i : Fin m => ψ (u i))).card =
              (Finset.univ.filter (fun i : Fin m =>
                m' - s ≤ i.val ∧ i.val < m' ∧ ψ (u i))).card +
              (Finset.univ.filter (fun i : Fin m =>
                (i.val < m' - s ∨ m' ≤ i.val) ∧ ψ (u i))).card := by
            intro u
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
              constructor
              · intro hp
                by_cases h1 : m' - s ≤ i.val ∧ i.val < m'
                · exact Or.inl ⟨h1.1, h1.2, hp⟩
                · exact Or.inr ⟨by omega, hp⟩
              · rintro (⟨_, _, hp⟩ | ⟨_, hp⟩) <;> exact hp
            · rw [Finset.disjoint_filter]; intro i _ h1 h2'; omega
          have hout : (Finset.univ.filter (fun i : Fin m =>
              (i.val < m' - s ∨ m' ≤ i.val) ∧ ψ (v1 i))).card =
              (Finset.univ.filter (fun i : Fin m =>
                (i.val < m' - s ∨ m' ≤ i.val) ∧ ψ (v i))).card := by
            congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact and_congr_right fun hi => by
              rw [show v1 i = v i from
                subintervalNet_eval_out (m' - s) (2 * q) (by omega) _ v i (by omega)]
          rw [hsp v1, hsp v, hout] at htot
          omega
        rw [← hstep_pres]
        refine Finset.card_le_card fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨by omega, hi.2.1, hi.2.2⟩
      -- Apply IH to [m' - s', m' - f)
      have hih := ih s' (le_trans hs'_le hs) v1 (le_trans hcnt_v1_le hq)
      have hih' : r * (Finset.univ.filter (fun i : Fin m =>
          m' - s' ≤ i.val ∧ i.val < m' - f ∧
          ψ ((rightChainNet r k m m' hr h s' hm' (le_trans hs'_le hs)).eval v1 i))).card ≤
          k * (Finset.univ.filter (fun i : Fin m =>
            m' - s ≤ i.val ∧ i.val < m' ∧ ψ (v i))).card :=
        le_trans hih (Nat.mul_le_mul_left k hcnt_v1_le)
      -- Apply halver bound to [m' - s, m' - s') = left half of canonicalEpsHalver on [m' - s, m' - s + 2*q)
      have hhalv := (canonicalEpsHalver_spec r q hr).upward_left_bound hr
        (sliceVec (m' - s) (2 * q) (by omega) v) ψ hup
      dsimp only at hhalv
      have hslice_le : (Finset.univ.filter (fun i : Fin (2 * q) =>
          ψ (sliceVec (m' - s) (2 * q) (by omega) v i))).card ≤
          (Finset.univ.filter (fun i : Fin m =>
            m' - s ≤ i.val ∧ i.val < m' ∧ ψ (v i))).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin (2 * q) => ⟨(m' - s) + i.val, by omega⟩) ?_ ?_
        · intro i hi
          rw [Finset.mem_coe] at hi ⊢
          have hi' := (Finset.mem_filter.mp hi).2
          simp only [sliceVec] at hi'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, by omega, hi'⟩
        · intro i₁ _ i₂ _ heq
          have hv := congrArg Fin.val heq
          simp only at hv
          exact Fin.ext (by omega)
      have hq_ge : h ≤ q := by simp only [q]; omega
      have hslice_le_q : (Finset.univ.filter (fun i : Fin (2 * q) =>
          ψ (sliceVec (m' - s) (2 * q) (by omega) v i))).card ≤ q :=
        le_trans hslice_le (le_trans hq hq_ge)
      have hleft_eq :
          (Finset.univ.filter (fun i : Fin m =>
            m' - s ≤ i.val ∧ i.val < m' - s' ∧ ψ (v1 i))).card =
          (Finset.univ.filter (fun a : Fin q =>
            ψ ((canonicalEpsHalver r q hr).eval (sliceVec (m' - s) (2 * q) (by omega) v)
              (leftWire a)))).card := by
        refine Finset.card_bij
          (fun i hi => ⟨i.val - (m' - s), by
            have hm := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rcases hi with ⟨hge, hlt, hp⟩
          let a : Fin q := ⟨i.val - (m' - s), by omega⟩
          have hidx : (⟨(m' - s) + (leftWire a).val, by omega⟩ : Fin m) = i := by
            ext; simp only [leftWire, a]; omega
          have hev := subintervalNet_eval_in (m' - s) (2 * q) (by omega)
            (canonicalEpsHalver r q hr) v (leftWire a)
          rw [hidx] at hev
          have hi2 : ψ ((subintervalNet (m' - s) (2 * q) (by omega)
              (canonicalEpsHalver r q hr)).eval v i) := hp
          rw [hev] at hi2
          exact hi2
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          have hv := congrArg Fin.val heq
          simp only at hv
          exact Fin.ext (by omega)
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          refine ⟨⟨(m' - s) + (leftWire a).val, by omega⟩, ?_, by ext; simp [leftWire]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simp [leftWire], by simp [leftWire]; omega, ?_⟩
          have hev := subintervalNet_eval_in (m' - s) (2 * q) (by omega)
            (canonicalEpsHalver r q hr) v (leftWire a)
          dsimp only [v1, stepN]
          rw [hev]
          exact ha
      rw [hleft_eq]
      rw [min_eq_left hslice_le_q, Nat.sub_eq_zero_of_le hslice_le_q, Nat.mul_zero, Nat.add_zero] at hhalv
      have hlo_bnd := le_trans hhalv hslice_le
      rw [Nat.add_mul, one_mul]
      linarith
    · simp only [h2, ↓reduceDIte, CompNet.eval_nil]
      have hs'_eq : shrinkStep h s = s := shrinkStep_eq_of_lt (not_le.mp h2)
      have hih := ih (shrinkStep h s) (le_trans (shrinkStep_le h s) hs) v (by simpa [hs'_eq] using hq)
      simp only [hs'_eq] at hih ⊢
      have hmono : k * (Finset.univ.filter (fun i : Fin m =>
            m' - s ≤ i.val ∧ i.val < m' ∧ ψ (v i))).card ≤
          (k + 1) * (Finset.univ.filter (fun i : Fin m =>
            m' - s ≤ i.val ∧ i.val < m' ∧ ψ (v i))).card :=
        Nat.mul_le_mul_right _ (Nat.le_succ k)
      exact le_trans hih hmono

/-- **AKS / Seiferas `ε`-Near-Sorter (`epsNearSort`):**
Given `m` wires (`m' = 2 * (m / 2)`), applies an initial `r`-halver on `[0, m')`, followed (when
`peel = true`) by `steps` left-chain halving rounds on `[0, m/2)` and `steps` right-chain halving
rounds on `[m/2, m')` down to fringe threshold `2 * h`. When `peel = false` (used at the active
root bag), only the initial `r`-halver is applied. -/
noncomputable def epsNearSort (r steps m : ℕ) (hr : 1 ≤ r) (peel : Bool) (h : ℕ) : CompNet m :=
  let s0 := m / 2
  let m' := 2 * s0
  let sr0 : CompNet m := subintervalNet 0 m' (by omega) (canonicalEpsHalver r s0 hr)
  if peel then
    sr0 ++
    leftChainNet r steps m hr h s0 (by omega) ++
    rightChainNet r steps m m' hr h s0 (by omega) (by omega)
  else
    sr0

/-- Exact depth bound on `epsNearSort`: at most `(2 * steps + 1) * halverDepth r`. -/
theorem epsNearSort_depth_le (r steps m : ℕ) (hr : 1 ≤ r) (peel : Bool) (h : ℕ) :
    (epsNearSort r steps m hr peel h).depth ≤ (2 * steps + 1) * halverDepth r := by
  unfold epsNearSort
  dsimp only
  cases peel
  · simp only [Bool.false_eq_true, ↓reduceIte, subintervalNet_depth, canonicalEpsHalver_depth]
    have h1 : 1 ≤ 2 * steps + 1 := by omega
    calc halverDepth r = 1 * halverDepth r := (one_mul _).symm
      _ ≤ (2 * steps + 1) * halverDepth r := Nat.mul_le_mul_right _ h1
  · simp only [↓reduceIte, CompNet.depth_append, subintervalNet_depth, canonicalEpsHalver_depth]
    have hL := leftChainNet_depth_le r steps m hr h (m / 2) (by omega)
    have hR := rightChainNet_depth_le r steps m (2 * (m / 2)) hr h (m / 2) (by omega) (by omega)
    have hmul : (2 * steps + 1) * halverDepth r =
        halverDepth r + steps * halverDepth r + steps * halverDepth r := by ring
    omega

/-- **Mid-Split Upward-Closed Bound (`epsNearSort_leftHalf_upward_bound`):**
For ANY upward-closed predicate `ψ` (with arbitrary count `q` on `[0, 2*(m/2))`), the number of
`ψ`-items in the entire left half `[0, m/2)` after `epsNearSort` satisfies
`r * count ≤ min q (m/2) + r * (q - m/2)`. -/
theorem epsNearSort_leftHalf_upward_bound {α : Type*} [LinearOrder α]
    (r steps m : ℕ) (hr : 1 ≤ r) (peel : Bool) (h : ℕ) (v : Fin m → α)
    (ψ : α → Prop) [DecidablePred ψ]
    (hup : ∀ x y, x ≤ y → ψ x → ψ y) :
    let s0 := m / 2
    let q := (Finset.univ.filter (fun i : Fin m => i.val < 2 * s0 ∧ ψ (v i))).card
    r * (Finset.univ.filter (fun i : Fin m =>
      i.val < s0 ∧ ψ ((epsNearSort r steps m hr peel h).eval v i))).card ≤
    min q s0 + r * (q - s0) := by
  intro s0 q
  set m' := 2 * s0
  set sr0 : CompNet m := subintervalNet 0 m' (by omega) (canonicalEpsHalver r s0 hr)
  set v0 := sr0.eval v
  have hcnt_eq :
      (Finset.univ.filter (fun i : Fin m =>
        i.val < s0 ∧ ψ ((epsNearSort r steps m hr peel h).eval v i))).card =
      (Finset.univ.filter (fun i : Fin m => i.val < s0 ∧ ψ (v0 i))).card := by
    cases peel
    · rfl
    · unfold epsNearSort
      dsimp only
      simp only [↓reduceIte, CompNet.eval_append]
      have hR_fix : (Finset.univ.filter (fun i : Fin m =>
          i.val < s0 ∧ ψ ((rightChainNet r steps m m' hr h s0 (by omega) (by omega)).eval
            ((leftChainNet r steps m hr h s0 (by omega)).eval v0) i))).card =
          (Finset.univ.filter (fun i : Fin m =>
            i.val < s0 ∧ ψ ((leftChainNet r steps m hr h s0 (by omega)).eval v0 i))).card := by
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun hi => by
          rw [rightChainNet_eval_out r steps m m' hr h s0 (by omega) (by omega) _ i
            (Or.inl (by omega))]
      change (Finset.univ.filter (fun i : Fin m =>
          i.val < s0 ∧ ψ ((rightChainNet r steps m m' hr h s0 (by omega) (by omega)).eval
            ((leftChainNet r steps m hr h s0 (by omega)).eval v0) i))).card = _
      rw [hR_fix, leftChainNet_card_prefix]
  rw [hcnt_eq]
  have hhalv := (canonicalEpsHalver_spec r s0 hr).upward_left_bound hr
    (sliceVec 0 m' (by omega) v) ψ hup
  have hq_eq : (Finset.univ.filter (fun i : Fin (2 * s0) =>
      ψ (sliceVec 0 m' (by omega) v i))).card = q := by
    refine Finset.card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceVec, Nat.zero_add] at hi ⊢
      exact ⟨i.isLt, hi⟩
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.val, hi.1⟩, ?_, by ext; rfl⟩
      simp [sliceVec, hi.2]
  have hlo_eq : (Finset.univ.filter (fun i : Fin m => i.val < s0 ∧ ψ (v0 i))).card =
      (Finset.univ.filter (fun a : Fin s0 =>
        ψ ((canonicalEpsHalver r s0 hr).eval (sliceVec 0 m' (by omega) v) (leftWire a)))).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hev := subintervalNet_eval_in 0 m' (by omega)
        (canonicalEpsHalver r s0 hr) v (leftWire ⟨i.val, hi.1⟩)
      have hidx : (⟨0 + (leftWire ⟨i.val, hi.1⟩).val, by omega⟩ : Fin m) = i := by
        ext; simp [leftWire]
      rw [hidx] at hev
      have hi2 : ψ ((subintervalNet 0 m' (by omega) (canonicalEpsHalver r s0 hr)).eval v i) := hi.2
      rw [hev] at hi2
      exact hi2
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨⟨a.val, by omega⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨a.isLt, ?_⟩
      have hev := subintervalNet_eval_in 0 m' (by omega)
        (canonicalEpsHalver r s0 hr) v (leftWire a)
      have hidx : (⟨0 + (leftWire a).val, by omega⟩ : Fin m) = ⟨a.val, by omega⟩ := by
        ext; simp [leftWire]
      rw [hidx] at hev
      dsimp only [v0, sr0]
      rw [hev]
      exact ha
  rw [hlo_eq]
  simpa [hq_eq] using hhalv

/-- **Mid-Split Downward-Closed Bound (`epsNearSort_rightHalf_downward_bound`):**
Dual of `epsNearSort_leftHalf_upward_bound`: for ANY downward-closed predicate `φ` with count `q`
on `[0, 2*(m/2))`, the number of `φ`-items in `[m/2, 2*(m/2))` after `epsNearSort` satisfies
`r * count ≤ min q (m/2) + r * (q - m/2)`. -/
theorem epsNearSort_rightHalf_downward_bound {α : Type*} [LinearOrder α]
    (r steps m : ℕ) (hr : 1 ≤ r) (peel : Bool) (h : ℕ) (v : Fin m → α)
    (φ : α → Prop) [DecidablePred φ]
    (hdown : ∀ x y, x ≤ y → φ y → φ x) :
    let s0 := m / 2
    let q := (Finset.univ.filter (fun i : Fin m => i.val < 2 * s0 ∧ φ (v i))).card
    r * (Finset.univ.filter (fun i : Fin m =>
      s0 ≤ i.val ∧ i.val < 2 * s0 ∧ φ ((epsNearSort r steps m hr peel h).eval v i))).card ≤
    min q s0 + r * (q - s0) := by
  intro s0 q
  set m' := 2 * s0
  set sr0 : CompNet m := subintervalNet 0 m' (by omega) (canonicalEpsHalver r s0 hr)
  set v0 := sr0.eval v
  have hcnt_eq :
      (Finset.univ.filter (fun i : Fin m =>
        s0 ≤ i.val ∧ i.val < m' ∧ φ ((epsNearSort r steps m hr peel h).eval v i))).card =
      (Finset.univ.filter (fun i : Fin m => s0 ≤ i.val ∧ i.val < m' ∧ φ (v0 i))).card := by
    cases peel
    · rfl
    · unfold epsNearSort
      dsimp only
      simp only [↓reduceIte, CompNet.eval_append]
      have h1 := rightChainNet_card_suffix r steps m m' hr h s0 (by omega) (by omega)
        ((leftChainNet r steps m hr h s0 (by omega)).eval v0) φ
      have hsub : m' - s0 = s0 := by omega
      rw [hsub] at h1
      change (Finset.univ.filter (fun i : Fin m =>
          s0 ≤ i.val ∧ i.val < m' ∧
          φ ((rightChainNet r steps m m' hr h s0 (by omega) (by omega)).eval
            ((leftChainNet r steps m hr h s0 (by omega)).eval v0) i))).card = _
      rw [h1]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hge => and_congr_right fun _ => by
        rw [leftChainNet_eval_ge r steps m hr h s0 (by omega) v0 i hge]
  rw [hcnt_eq]
  have hhalv := (canonicalEpsHalver_spec r s0 hr).downward_right_bound hr
    (sliceVec 0 m' (by omega) v) φ hdown
  have hq_eq : (Finset.univ.filter (fun i : Fin (2 * s0) =>
      φ (sliceVec 0 m' (by omega) v i))).card = q := by
    refine Finset.card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceVec, Nat.zero_add] at hi ⊢
      exact ⟨i.isLt, hi⟩
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.val, hi.1⟩, ?_, by ext; rfl⟩
      simp [sliceVec, hi.2]
  have hhi_eq : (Finset.univ.filter (fun i : Fin m => s0 ≤ i.val ∧ i.val < m' ∧ φ (v0 i))).card =
      (Finset.univ.filter (fun j : Fin s0 =>
        φ ((canonicalEpsHalver r s0 hr).eval (sliceVec 0 m' (by omega) v) (rightWire j)))).card := by
    refine Finset.card_bij
      (fun i hi => ⟨i.val - s0, by
        have hm := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with ⟨hge, hlt, hp⟩
      let j : Fin s0 := ⟨i.val - s0, by omega⟩
      have hev := subintervalNet_eval_in 0 m' (by omega)
        (canonicalEpsHalver r s0 hr) v (rightWire j)
      have hidx : (⟨0 + (rightWire j).val, by omega⟩ : Fin m) = i := by
        ext; simp [rightWire, j]; omega
      rw [hidx] at hev
      have hi2 : φ ((subintervalNet 0 m' (by omega) (canonicalEpsHalver r s0 hr)).eval v i) :=
        hp
      rw [hev] at hi2
      exact hi2
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv := congrArg Fin.val heq
      simp only at hv
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨s0 + j.val, by omega⟩, ?_, by ext; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, by omega, ?_⟩
      have hev := subintervalNet_eval_in 0 m' (by omega)
        (canonicalEpsHalver r s0 hr) v (rightWire j)
      have hidx : (⟨0 + (rightWire j).val, by omega⟩ : Fin m) = ⟨s0 + j.val, by omega⟩ := by
        ext; simp [rightWire]
      rw [hidx] at hev
      dsimp only [v0, sr0]
      rw [hev]
      exact hj
  rw [hhi_eq]
  simpa [hq_eq] using hhalv

/-- **Peeled-Fringe Downward-Closed Bound (`epsNearSort_CL_downward_bound`):**
When `peel = true`, for any downward-closed predicate `φ` whose total count `q` on `[0, 2*(m/2))`
is at most `h`, the number of `φ`-items in the left child output `CL = [f, m/2)` (where
`f = (shrinkStep h)^[steps] (m/2)`) satisfies `r * count ≤ steps * q`. -/
theorem epsNearSort_CL_downward_bound {α : Type*} [LinearOrder α]
    (r steps m : ℕ) (hr : 1 ≤ r) (h : ℕ) (v : Fin m → α)
    (φ : α → Prop) [DecidablePred φ]
    (hdown : ∀ x y, x ≤ y → φ y → φ x)
    (hq : (Finset.univ.filter (fun i : Fin m => i.val < 2 * (m / 2) ∧ φ (v i))).card ≤ h) :
    let s0 := m / 2
    let f := (shrinkStep h)^[steps] s0
    r * (Finset.univ.filter (fun i : Fin m =>
      f ≤ i.val ∧ i.val < s0 ∧
      φ ((epsNearSort r steps m hr true h).eval v i))).card ≤
    steps * (Finset.univ.filter (fun i : Fin m => i.val < 2 * s0 ∧ φ (v i))).card := by
  intro s0 f
  set m' := 2 * s0
  set sr0 : CompNet m := subintervalNet 0 m' (by omega) (canonicalEpsHalver r s0 hr)
  set v0 := sr0.eval v
  have hfix : (Finset.univ.filter (fun i : Fin m =>
      f ≤ i.val ∧ i.val < s0 ∧
      φ ((epsNearSort r steps m hr true h).eval v i))).card =
      (Finset.univ.filter (fun i : Fin m =>
        f ≤ i.val ∧ i.val < s0 ∧
        φ ((leftChainNet r steps m hr h s0 (by omega)).eval v0 i))).card := by
    unfold epsNearSort
    simp only [↓reduceIte, CompNet.eval_append]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ => and_congr_right fun hlt => by
      rw [rightChainNet_eval_out r steps m m' hr h s0 (by omega) (by omega) _ i
        (Or.inl (by omega))]
  rw [hfix]
  have hv0_le : (Finset.univ.filter (fun i : Fin m => i.val < s0 ∧ φ (v0 i))).card ≤
      (Finset.univ.filter (fun i : Fin m => i.val < m' ∧ φ (v i))).card := by
    have hpres : (Finset.univ.filter (fun i : Fin m => i.val < m' ∧ φ (v0 i))).card =
        (Finset.univ.filter (fun i : Fin m => i.val < m' ∧ φ (v i))).card := by
      have htot := sr0.eval_card_filter_eq v φ
      have hsp : ∀ u : Fin m → α,
          (Finset.univ.filter (fun i : Fin m => φ (u i))).card =
          (Finset.univ.filter (fun i : Fin m => i.val < m' ∧ φ (u i))).card +
          (Finset.univ.filter (fun i : Fin m => m' ≤ i.val ∧ φ (u i))).card := by
        intro u
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          constructor
          · intro hp; by_cases hlt : i.val < m' <;> [exact Or.inl ⟨hlt, hp⟩; exact Or.inr ⟨not_lt.mp hlt, hp⟩]
          · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
        · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hout : (Finset.univ.filter (fun i : Fin m => m' ≤ i.val ∧ φ (v0 i))).card =
          (Finset.univ.filter (fun i : Fin m => m' ≤ i.val ∧ φ (v i))).card := by
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun hi => by
          rw [show v0 i = v i from subintervalNet_eval_out 0 m' (by omega) _ v i (by omega)]
      rw [hsp v0, hsp v, hout] at htot
      omega
    rw [← hpres]
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨by omega, hi.2⟩
  have hchain := leftChainNet_downward_middle_bound r steps m hr h s0 (by omega) v0 φ hdown
    (le_trans hv0_le hq)
  exact le_trans hchain (Nat.mul_le_mul_left steps hv0_le)

/-- **Peeled-Fringe Upward-Closed Bound (`epsNearSort_CR_upward_bound`):**
Dual of `epsNearSort_CL_downward_bound`: when `peel = true`, for any upward-closed predicate `ψ`
whose total count `q` on `[0, 2*(m/2))` is at most `h`, the number of `ψ`-items in the right child
output `CR = [m/2, 2*(m/2) - f)` satisfies `r * count ≤ steps * q`. -/
theorem epsNearSort_CR_upward_bound {α : Type*} [LinearOrder α]
    (r steps m : ℕ) (hr : 1 ≤ r) (h : ℕ) (v : Fin m → α)
    (ψ : α → Prop) [DecidablePred ψ]
    (hup : ∀ x y, x ≤ y → ψ x → ψ y)
    (hq : (Finset.univ.filter (fun i : Fin m => i.val < 2 * (m / 2) ∧ ψ (v i))).card ≤ h) :
    let s0 := m / 2
    let f := (shrinkStep h)^[steps] s0
    r * (Finset.univ.filter (fun i : Fin m =>
      s0 ≤ i.val ∧ i.val < 2 * s0 - f ∧
      ψ ((epsNearSort r steps m hr true h).eval v i))).card ≤
    steps * (Finset.univ.filter (fun i : Fin m => i.val < 2 * s0 ∧ ψ (v i))).card := by
  intro s0 f
  set m' := 2 * s0
  set sr0 : CompNet m := subintervalNet 0 m' (by omega) (canonicalEpsHalver r s0 hr)
  set v0 := sr0.eval v
  set v1 := (leftChainNet r steps m hr h s0 (by omega)).eval v0
  have hv1_eq : ∀ i : Fin m, s0 ≤ i.val → v1 i = v0 i :=
    fun i hi => leftChainNet_eval_ge r steps m hr h s0 (by omega) v0 i hi
  have hv1_le : (Finset.univ.filter (fun i : Fin m =>
      m' - s0 ≤ i.val ∧ i.val < m' ∧ ψ (v1 i))).card ≤
      (Finset.univ.filter (fun i : Fin m => i.val < m' ∧ ψ (v i))).card := by
    have hpres : (Finset.univ.filter (fun i : Fin m => i.val < m' ∧ ψ (v0 i))).card =
        (Finset.univ.filter (fun i : Fin m => i.val < m' ∧ ψ (v i))).card := by
      have htot := sr0.eval_card_filter_eq v ψ
      have hsp : ∀ u : Fin m → α,
          (Finset.univ.filter (fun i : Fin m => ψ (u i))).card =
          (Finset.univ.filter (fun i : Fin m => i.val < m' ∧ ψ (u i))).card +
          (Finset.univ.filter (fun i : Fin m => m' ≤ i.val ∧ ψ (u i))).card := by
        intro u
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          constructor
          · intro hp; by_cases hlt : i.val < m' <;> [exact Or.inl ⟨hlt, hp⟩; exact Or.inr ⟨not_lt.mp hlt, hp⟩]
          · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
        · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hout : (Finset.univ.filter (fun i : Fin m => m' ≤ i.val ∧ ψ (v0 i))).card =
          (Finset.univ.filter (fun i : Fin m => m' ≤ i.val ∧ ψ (v i))).card := by
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun hi => by
          rw [show v0 i = v i from subintervalNet_eval_out 0 m' (by omega) _ v i (by omega)]
      rw [hsp v0, hsp v, hout] at htot
      omega
    rw [← hpres]
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hge : s0 ≤ i.val := by omega
    rw [hv1_eq i hge] at hi
    exact ⟨hi.2.1, hi.2.2⟩
  have hchain := rightChainNet_upward_middle_bound r steps m m' hr h s0 (by omega) (by omega) v1
    ψ hup (le_trans hv1_le hq)
  have hsub : m' - s0 = s0 := by omega
  unfold epsNearSort
  simp only [↓reduceIte, CompNet.eval_append]
  rw [hsub] at hchain hv1_le
  exact le_trans hchain (Nat.mul_le_mul_left steps hv1_le)

/-- **Combined `(ε, k)`-Separator Corollary (`epsNearSort_separator_summary`):**
When `peel = true` and `steps ≥ 1`, for any downward-closed `φ` and upward-closed `ψ` each having
total count `≤ h` on `v : Fin m → α`:
- `r * #{i ∈ [f, m/2) | φ (out i)} ≤ steps * #{i | φ (v i)}`,
- `r * #{i ∈ [m/2, 2*(m/2) - f) | φ (out i)} ≤ #{i | φ (v i)}` (when `h ≤ m/2`),
- `r * #{i ∈ [m/2, 2*(m/2) - f) | ψ (out i)} ≤ steps * #{i | ψ (v i)}`,
- `r * #{i ∈ [f, m/2) | ψ (out i)} ≤ #{i | ψ (v i)}` (when `h ≤ m/2`). -/
theorem epsNearSort_separator_summary {α : Type*} [LinearOrder α]
    (r steps m : ℕ) (hr : 1 ≤ r) (h : ℕ) (v : Fin m → α)
    (φ ψ : α → Prop) [DecidablePred φ] [DecidablePred ψ]
    (hdown : ∀ x y, x ≤ y → φ y → φ x)
    (hup : ∀ x y, x ≤ y → ψ x → ψ y)
    (hφ : (Finset.univ.filter (fun i : Fin m => φ (v i))).card ≤ h)
    (hψ : (Finset.univ.filter (fun i : Fin m => ψ (v i))).card ≤ h) :
    let s0 := m / 2
    let f := (shrinkStep h)^[steps] s0
    let out := (epsNearSort r steps m hr true h).eval v
    r * (Finset.univ.filter (fun i : Fin m => f ≤ i.val ∧ i.val < s0 ∧ φ (out i))).card ≤
      steps * (Finset.univ.filter (fun i : Fin m => φ (v i))).card ∧
    r * (Finset.univ.filter (fun i : Fin m => s0 ≤ i.val ∧ i.val < 2 * s0 - f ∧ ψ (out i))).card ≤
      steps * (Finset.univ.filter (fun i : Fin m => ψ (v i))).card := by
  intro s0 f out
  have hφ_sub : (Finset.univ.filter (fun i : Fin m => i.val < 2 * s0 ∧ φ (v i))).card ≤
      (Finset.univ.filter (fun i : Fin m => φ (v i))).card := by
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  have hψ_sub : (Finset.univ.filter (fun i : Fin m => i.val < 2 * s0 ∧ ψ (v i))).card ≤
      (Finset.univ.filter (fun i : Fin m => ψ (v i))).card := by
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  refine ⟨?_, ?_⟩
  · exact le_trans (epsNearSort_CL_downward_bound r steps m hr h v φ hdown (le_trans hφ_sub hφ))
      (Nat.mul_le_mul_left steps hφ_sub)
  · exact le_trans (epsNearSort_CR_upward_bound r steps m hr h v ψ hup (le_trans hψ_sub hψ))
      (Nat.mul_le_mul_left steps hψ_sub)

end PNP.AKS83ComparatorAndHalverCore
