/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import PNP.BFPRT73ComparisonModelCore
import PNP.BFPRT73MedianOfMediansCore

/-!
# BFPRT (`1973`) Linear Selection, Adversary Lower Bounds, and Sorting Separation (`BFPRT73SelectionLowerBoundsTheorem`)

This module proves the three flagship theorems for Blum–Floyd–Pratt–Rivest–Tarjan (`1973`),
*Time bounds for selection*, J. Comput. System Sci. **7**(4):448–461,
`doi:10.1016/s0022-0000(73)80033-9`:

1. **Flagship Theorem 1 (`bfprt73_linear_worst_case_selection`):** Unconditional `O(n)` worst-case
   selection (`≤ 22 * n` comparisons) over every `[LinearOrder α]` and compilation to an explicit
   `CompTree n` of depth `≤ 22 * n`.
2. **Flagship Theorem 2 (`bfprt73_adversary_selection_lower_bounds`):**
   - Exact `n - 1` comparison lower bound for minimum and maximum (`min_max_comp_lb`), proved via
     connected-component shifting along the decision-tree path.
   - Exact tight `⌈3n / 2⌉ - 2` (`= (3 * n + 1) / 2 - 2`) bound for simultaneous min-and-max
     (`minmax_exact_3n_div_2_sub_2`): both the pairwise-tournament upper bound `minMaxTree` and
     the `{U, W, L, B}` value-assigning adversary lower bound.
   - Exact `n - 1 + min(k, n - 1 - k)` (hence `≥ (3 * n) / 2 - 2` for the median) comparison
     lower bound (`selection_adversary_lb`, `median_adversary_lb`), proved via the BFPRT
     crucial-versus-non-crucial `{S, N, L}` adversary partitioning path comparisons into three
     disjoint edge sets `E_S` (`≥ k`), `E_L` (`≥ n - 1 - k`), and `E_SL` (`≥ min(k, n - 1 - k)`).
3. **Flagship Theorem 3 (`bfprt73_selection_vs_sorting_separation` & Concrete Witnesses):**
   - Information-theoretic `n! ≤ 2 ^ T.depth` (`Ω(n log n)`) sorting lower bound
     (`sorting_compTree_depth_lb`) and strict asymptotic separation against `O(n)` BFPRT selection
     (`selection_strictly_beats_sorting`).
   - Concrete kernel-verified witnesses (zero `native_decide`) for `median5`, `sort5`,
     `bfprtSelect` on `n = 11` and `n = 15`, exact tight `n = 4` simultaneous min-and-max (`4`
     comparisons), and exact tight `n = 5` median (`6` comparisons).
-/

namespace PNP.BFPRT73SelectionLowerBoundsTheorem

open scoped List BigOperators
open PNP.BFPRT73ComparisonModelCore
open PNP.BFPRT73MedianOfMediansCore

/-! ### Section 1: Flagship Theorem 1 — Linear Worst-Case Selection -/

/-- **Flagship Theorem 1 (`bfprt73_linear_worst_case_selection`):**
For every `n ≥ 1` and every `k < n`:
1. Over every `[LinearOrder α]` and every list `xs : List α` of length `n`, `bfprtSelect`
   returns the exact `k`-th order statistic `(sortedList xs)[k]` in at most `22 * n` comparisons.
2. There exists an explicit comparison decision tree `T : CompTree n` (`bfprtTree n k hk`)
   satisfying `SelectsKth T k hk` with worst-case comparison depth `T.depth ≤ 22 * n`. -/
theorem bfprt73_linear_worst_case_selection (n k : ℕ) (hk : k < n) :
    (∀ (α : Type) [LinearOrder α] (xs : List α) (hlen : xs.length = n),
      let hk' : k < xs.length := hlen ▸ hk
      (bfprtSelect xs k hk').val = (sortedList xs)[k]'(by simp [hk']) ∧
      (bfprtSelect xs k hk').comps ≤ 22 * n) ∧
    (∃ T : CompTree n, SelectsKth T k hk ∧ T.depth ≤ 22 * n) := by
  refine ⟨fun α _ xs hlen => ?_, ⟨bfprtTree n k hk, bfprtTree_selectsKth n k hk,
    bfprtTree_depth_le n k hk⟩⟩
  have hk' : k < xs.length := hlen ▸ hk
  refine ⟨bfprtSelect_eq_sort_get xs k hk', ?_⟩
  simpa [hlen] using bfprtSelect_comps_le_22 xs k hk'

/-! ### Section 2: Exact `n - 1` Min/Max Lower Bound via Component Shifting -/

/-- Merges the label class of `v` into the label class of `u` on `Fin n`. -/
def mergeLabel {n : ℕ} (lab : Fin n → Fin n) (u v : Fin n) : Fin n → Fin n :=
  fun x => if lab x = lab v then lab u else lab x

/-- Merging one edge decreases the number of distinct labels by at most `1`. -/
theorem card_image_mergeLabel_ge {n : ℕ} (lab : Fin n → Fin n) (u v : Fin n) :
    (Finset.univ.image lab).card - 1 ≤ (Finset.univ.image (mergeLabel lab u v)).card := by
  have hsub : (Finset.univ.image lab).erase (lab v) ⊆ Finset.univ.image (mergeLabel lab u v) := by
    intro y hy
    rcases Finset.mem_erase.mp hy with ⟨hyne, hyim⟩
    rcases Finset.mem_image.mp hyim with ⟨x, _, rfl⟩
    refine Finset.mem_image.mpr ⟨x, Finset.mem_univ x, ?_⟩
    simp [mergeLabel, hyne]
  have hcard1 : ((Finset.univ.image lab).erase (lab v)).card ≤
      (Finset.univ.image (mergeLabel lab u v)).card := Finset.card_le_card hsub
  have hmem : lab v ∈ Finset.univ.image lab := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  rw [Finset.card_erase_of_mem hmem] at hcard1
  exact hcard1

/-- `mergeLabel` preserves all existing label equalities and equates `u` and `v`. -/
theorem mergeLabel_eq {n : ℕ} (lab : Fin n → Fin n) (u v : Fin n) :
    mergeLabel lab u v u = mergeLabel lab u v v ∧
    ∀ a b : Fin n, lab a = lab b → mergeLabel lab u v a = mergeLabel lab u v b := by
  refine ⟨?_, fun a b hab => by simp [mergeLabel, hab]⟩
  unfold mergeLabel
  by_cases h : lab u = lab v <;> simp [h]

/-- Computes connected-component labels on `Fin n` induced by a list of edges `es`. -/
def compLabel {n : ℕ} (es : List (Fin n × Fin n)) : Fin n → Fin n :=
  es.foldl (fun lab e => mergeLabel lab e.1 e.2) id

/-- `compLabel es` equates the endpoints of every edge in `es` and has at least `n - es.length`
distinct component labels. -/
theorem compLabel_spec {n : ℕ} (es : List (Fin n × Fin n)) :
    (∀ e ∈ es, compLabel es e.1 = compLabel es e.2) ∧
    n - es.length ≤ (Finset.univ.image (compLabel es)).card := by
  suffices h : ∀ (es : List (Fin n × Fin n)) (init : Fin n → Fin n),
      let final := es.foldl (fun lab e => mergeLabel lab e.1 e.2) init
      (∀ a b : Fin n, init a = init b → final a = final b) ∧
      (∀ e ∈ es, final e.1 = final e.2) ∧
      (Finset.univ.image init).card - es.length ≤ (Finset.univ.image final).card by
    have h0 := h es id
    have hid : (Finset.univ.image (id : Fin n → Fin n)).card = n := by simp
    refine ⟨h0.2.1, ?_⟩
    have := h0.2.2; rw [hid] at this; exact this
  intro es
  induction es with
  | nil => intro init; simp
  | cons e es ih =>
      intro init
      have hstep := ih (mergeLabel init e.1 e.2)
      have hm := mergeLabel_eq init e.1 e.2
      have hcard := card_image_mergeLabel_ge init e.1 e.2
      simp only [List.foldl_cons, List.length_cons]
      refine ⟨fun a b hab => hstep.1 a b (hm.2 a b hab), fun e' he' => ?_, by omega⟩
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact hstep.1 e'.1 e'.2 hm.1
      · exact hstep.2.1 e' he'

/-- **Exact Minimum and Maximum Comparison Lower Bound (`min_max_comp_lb`):**
Every comparison tree `T : CompTree n` (`n ≥ 1`) that selects the minimum (`k = 0`) OR the
maximum (`k = n - 1`) on injective integer vectors has comparison depth at least `n - 1`. -/
theorem min_max_comp_lb (n : ℕ) (hn : 1 ≤ n) (T : CompTree n) :
    (SelectsKthOnIntInj T 0 (by omega) → n - 1 ≤ T.depth) ∧
    (SelectsKthOnIntInj T (n - 1) (by omega) → n - 1 ≤ T.depth) := by
  let v₀ : Fin n → ℤ := fun i => (i.val : ℤ)
  have hv₀_inj : Function.Injective v₀ := fun a b h => Fin.ext (Int.ofNat.inj h)
  let es := T.pathQueries v₀
  have hes_len : es.length ≤ T.depth := T.pathQueries_length_le_depth v₀
  have hcl := compLabel_spec es
  set lab := compLabel es
  set out := T.eval v₀
  constructor
  · intro hsel
    by_contra hlt
    have hcard : 2 ≤ (Finset.univ.image lab).card := by have := hcl.2; omega
    have hex : ∃ w : Fin n, lab w ≠ lab out := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.image lab ⊆ {lab out} := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        simp [hall x]
      have := Finset.card_le_card hsub
      simp at this; omega
    rcases hex with ⟨w, hwne⟩
    let v₁ : Fin n → ℤ := fun i => if lab i = lab out then (i.val : ℤ) + (n : ℤ) else (i.val : ℤ)
    have hv₁_inj : Function.Injective v₁ := by
      intro a b hab
      dsimp only [v₁] at hab
      split_ifs at hab <;> exact Fin.ext (by omega)
    have hagree : ∀ p ∈ T.pathQueries v₀, (v₀ p.1 < v₀ p.2 ↔ v₁ p.1 < v₁ p.2) := by
      intro p hp
      have heq : lab p.1 = lab p.2 := hcl.1 p hp
      dsimp only [v₀, v₁]
      by_cases h1 : lab p.1 = lab out
      · have h2 : lab p.2 = lab out := heq.symm.trans h1
        simp only [h1, h2, ↓reduceIte]; omega
      · have h2 : lab p.2 ≠ lab out := fun h => h1 (heq.trans h)
        simp only [h1, h2, ↓reduceIte]
    have hev : T.eval v₁ = out := T.eval_congr_of_path v₀ v₁ hagree
    have hrank := (ofFn_sortedList_getElem_iff_card_lt hv₁_inj (by omega) out).mp
      (hev ▸ (hsel v₁ hv₁_inj).symm)
    have hw_lt : v₁ w < v₁ out := by simp only [v₁, hwne, ↓reduceIte]; omega
    have hw_mem : w ∈ Finset.univ.filter (fun j : Fin n => v₁ j < v₁ out) := by simp [hw_lt]
    have hpos : 0 < (Finset.univ.filter (fun j : Fin n => v₁ j < v₁ out)).card :=
      Finset.card_pos.mpr ⟨w, hw_mem⟩
    omega
  · intro hsel
    by_contra hlt
    have hcard : 2 ≤ (Finset.univ.image lab).card := by have := hcl.2; omega
    have hex : ∃ w : Fin n, lab w ≠ lab out := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.image lab ⊆ {lab out} := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        simp [hall x]
      have := Finset.card_le_card hsub
      simp at this; omega
    rcases hex with ⟨w, hwne⟩
    let v₁ : Fin n → ℤ := fun i => if lab i = lab out then (i.val : ℤ) else (i.val : ℤ) + (n : ℤ)
    have hv₁_inj : Function.Injective v₁ := by
      intro a b hab
      dsimp only [v₁] at hab
      split_ifs at hab <;> exact Fin.ext (by omega)
    have hagree : ∀ p ∈ T.pathQueries v₀, (v₀ p.1 < v₀ p.2 ↔ v₁ p.1 < v₁ p.2) := by
      intro p hp
      have heq : lab p.1 = lab p.2 := hcl.1 p hp
      dsimp only [v₀, v₁]
      by_cases h1 : lab p.1 = lab out
      · have h2 : lab p.2 = lab out := heq.symm.trans h1
        simp only [h1, h2, ↓reduceIte]
      · have h2 : lab p.2 ≠ lab out := fun h => h1 (heq.trans h)
        simp only [h1, h2, ↓reduceIte]; omega
    have hev : T.eval v₁ = out := T.eval_congr_of_path v₀ v₁ hagree
    have hrank := (ofFn_sortedList_getElem_iff_card_lt hv₁_inj (by omega) out).mp
      (hev ▸ (hsel v₁ hv₁_inj).symm)
    have hw_gt : v₁ out < v₁ w := by simp only [v₁, hwne, ↓reduceIte]; omega
    have hsub : Finset.univ.filter (fun j : Fin n => v₁ j < v₁ out) ⊆
        (Finset.univ.erase out).erase w := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine Finset.mem_erase.mpr ⟨fun h => by subst h; omega,
        Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ j⟩⟩
    have hwne_out : w ≠ out := fun h => hwne (by rw [h])
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwne_out, Finset.mem_univ w⟩),
      Finset.card_erase_of_mem (Finset.mem_univ out), Finset.card_fin] at hcard_le
    omega

/-! ### Section 3: Exact Simultaneous Min-and-Max Tight Bound `⌈3n / 2⌉ - 2` -/

private theorem bind_depth_eq_m3 {n : ℕ} {β γ : Type*} (t : DecisionTree n β)
    (f : β → DecisionTree n γ) (d : ℕ) (hd : ∀ c, (f c).depth = d) :
    (t.bind f).depth = t.depth + d := by
  induction t with
  | leaf x => simp [DecisionTree.bind, DecisionTree.depth, hd x]
  | node i j l r ihl ihr =>
      simp only [DecisionTree.bind, DecisionTree.depth, ihl, ihr]; omega

/-- Decision tree finding the minimum element of a nonempty index list `l` in `l.length - 1`
comparisons. -/
def minListTree {n : ℕ} : (l : List (Fin n)) → l ≠ [] → CompTree n
  | [a], _ => .leaf a
  | a :: b :: rest, _ =>
      (minListTree (b :: rest) (List.cons_ne_nil b rest)).bind fun m =>
      (DecisionTree.cmp a m).map fun h => if h then a else m

/-- `minListTree` has depth `l.length - 1` and returns a minimum of `l`. -/
theorem minListTree_spec {n : ℕ} :
    ∀ (l : List (Fin n)) (hne : l ≠ []),
      (minListTree l hne).depth = l.length - 1 ∧
      ∀ (α : Type) [LinearOrder α] (v : Fin n → α),
        (minListTree l hne).eval v ∈ l ∧
        ∀ x ∈ l, v ((minListTree l hne).eval v) ≤ v x
  | [a], _ => ⟨rfl, fun _ _ _ => ⟨by simp [minListTree, DecisionTree.eval],
      fun x hx => by simp at hx; subst hx; simp [minListTree, DecisionTree.eval]⟩⟩
  | a :: b :: rest, _ => by
      have ih := minListTree_spec (b :: rest) (List.cons_ne_nil b rest)
      constructor
      · have h1 := bind_depth_eq_m3 (minListTree (b :: rest) (List.cons_ne_nil b rest))
          (fun m => (DecisionTree.cmp a m).map fun (h : Bool) => if h then a else m) 1
          (fun m => by rw [DecisionTree.map_depth, DecisionTree.cmp_depth])
        simp only [minListTree, List.length_cons] at ih ⊢; omega
      · intro α _ v
        have ihv := ih.2 α v
        simp only [minListTree, DecisionTree.bind_eval, DecisionTree.map_eval,
          DecisionTree.cmp_eval]
        by_cases h : v a < v ((minListTree (b :: rest) (List.cons_ne_nil b rest)).eval v)
        · simp only [h, decide_true, ↓reduceIte]
          refine ⟨by simp, fun x hx => ?_⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact le_rfl
          · exact le_trans (le_of_lt h) (ihv.2 x hx)
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨List.mem_cons_of_mem a ihv.1, fun x hx => ?_⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact not_lt.mp h
          · exact ihv.2 x hx

/-- Decision tree finding the maximum element of a nonempty index list `l` in `l.length - 1`
comparisons. -/
def maxListTree {n : ℕ} : (l : List (Fin n)) → l ≠ [] → CompTree n
  | [a], _ => .leaf a
  | a :: b :: rest, _ =>
      (maxListTree (b :: rest) (List.cons_ne_nil b rest)).bind fun m =>
      (DecisionTree.cmp m a).map fun h => if h then a else m

/-- `maxListTree` has depth `l.length - 1` and returns a maximum of `l`. -/
theorem maxListTree_spec {n : ℕ} :
    ∀ (l : List (Fin n)) (hne : l ≠ []),
      (maxListTree l hne).depth = l.length - 1 ∧
      ∀ (α : Type) [LinearOrder α] (v : Fin n → α),
        (maxListTree l hne).eval v ∈ l ∧
        ∀ x ∈ l, v x ≤ v ((maxListTree l hne).eval v)
  | [a], _ => ⟨rfl, fun _ _ _ => ⟨by simp [maxListTree, DecisionTree.eval],
      fun x hx => by simp at hx; subst hx; simp [maxListTree, DecisionTree.eval]⟩⟩
  | a :: b :: rest, _ => by
      have ih := maxListTree_spec (b :: rest) (List.cons_ne_nil b rest)
      constructor
      · have h1 := bind_depth_eq_m3 (maxListTree (b :: rest) (List.cons_ne_nil b rest))
          (fun m => (DecisionTree.cmp m a).map fun (h : Bool) => if h then a else m) 1
          (fun m => by rw [DecisionTree.map_depth, DecisionTree.cmp_depth])
        simp only [maxListTree, List.length_cons] at ih ⊢; omega
      · intro α _ v
        have ihv := ih.2 α v
        simp only [maxListTree, DecisionTree.bind_eval, DecisionTree.map_eval,
          DecisionTree.cmp_eval]
        by_cases h : v ((maxListTree (b :: rest) (List.cons_ne_nil b rest)).eval v) < v a
        · simp only [h, decide_true, ↓reduceIte]
          refine ⟨by simp, fun x hx => ?_⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact le_rfl
          · exact le_trans (ihv.2 x hx) (le_of_lt h)
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨List.mem_cons_of_mem a ihv.1, fun x hx => ?_⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact not_lt.mp h
          · exact ihv.2 x hx

/-- Pairwise tournament splitting `l` into `(losers, winners)` in `l.length / 2` comparisons,
each of length `(l.length + 1) / 2`. -/
def pairSplitTree {n : ℕ} : List (Fin n) → DecisionTree n (List (Fin n) × List (Fin n))
  | [] => .leaf ([], [])
  | [a] => .leaf ([a], [a])
  | a :: b :: rest =>
      (DecisionTree.cmp a b).bind fun h =>
      (pairSplitTree rest).map fun (lo, hi) =>
        if h then (a :: lo, b :: hi) else (b :: lo, a :: hi)

private theorem mem_leaves_map_m3 {n : ℕ} {β γ : Type*} (f : β → γ)
    (t : DecisionTree n β) {y : γ} (hy : y ∈ (t.map f).leaves) :
    ∃ x ∈ t.leaves, f x = y := by
  induction t with
  | leaf x =>
      simp only [DecisionTree.map, DecisionTree.leaves, List.mem_singleton] at hy
      exact ⟨x, by simp [DecisionTree.leaves], hy.symm⟩
  | node i j l r ihl ihr =>
      simp only [DecisionTree.map, DecisionTree.leaves, List.mem_append] at hy ⊢
      rcases hy with hl | hr
      · rcases ihl hl with ⟨x, hx, rfl⟩; exact ⟨x, Or.inl hx, rfl⟩
      · rcases ihr hr with ⟨x, hx, rfl⟩; exact ⟨x, Or.inr hx, rfl⟩

/-- Depth, leaf-length, and min/max dominance specification of `pairSplitTree`. -/
theorem pairSplitTree_spec {n : ℕ} :
    ∀ l : List (Fin n),
      (pairSplitTree l).depth ≤ l.length / 2 ∧
      (∀ p ∈ (pairSplitTree l).leaves,
        p.1.length = (l.length + 1) / 2 ∧ p.2.length = (l.length + 1) / 2) ∧
      (∀ (α : Type) [LinearOrder α] (v : Fin n → α),
        let p := (pairSplitTree l).eval v
        (∀ x ∈ l, ∃ y ∈ p.1, v y ≤ v x) ∧
        (∀ x ∈ l, ∃ z ∈ p.2, v x ≤ v z))
  | [] => by
      refine ⟨by simp [pairSplitTree, DecisionTree.depth], fun p hp => ?_, fun _ _ _ => by simp⟩
      simp only [pairSplitTree, DecisionTree.leaves, List.mem_singleton] at hp; subst hp; simp
  | [a] => by
      refine ⟨by simp [pairSplitTree, DecisionTree.depth], fun p hp => ?_, fun _ _ _ => ?_⟩
      · simp only [pairSplitTree, DecisionTree.leaves, List.mem_singleton] at hp; subst hp; simp
      · simp [pairSplitTree, DecisionTree.eval]
  | a :: b :: rest => by
      have ih := pairSplitTree_spec rest
      refine ⟨?_, ?_, ?_⟩
      · have h1 := DecisionTree.bind_depth_le (DecisionTree.cmp a b)
          (fun h => (pairSplitTree rest).map fun (lo, hi) =>
            if h then (a :: lo, b :: hi) else (b :: lo, a :: hi))
          (rest.length / 2) (fun _ => by rw [DecisionTree.map_depth]; exact ih.1)
        rw [DecisionTree.cmp_depth] at h1
        change ((DecisionTree.cmp a b).bind _).depth ≤ (a :: b :: rest).length / 2
        simp only [List.length_cons]
        exact le_trans h1 (by omega)
      · intro p hp
        simp only [pairSplitTree] at hp
        rcases DecisionTree.mem_leaves_bind hp with ⟨h, _, hp1⟩
        rcases mem_leaves_map_m3 _ _ hp1 with ⟨q, hq, rfl⟩
        have hql := ih.2.1 q hq
        cases h <;> simp [List.length_cons, hql.1, hql.2] <;> omega
      · intro α _ v
        have ihv := ih.2.2 α v
        simp only [pairSplitTree, DecisionTree.bind_eval, DecisionTree.map_eval,
          DecisionTree.cmp_eval]
        by_cases h : v a < v b
        · simp only [h, decide_true, ↓reduceIte]
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · simp only [List.mem_cons] at hx
            rcases hx with hxa | hxb | hx
            · subst hxa; exact ⟨x, by simp, le_rfl⟩
            · subst hxb; exact ⟨a, by simp, le_of_lt h⟩
            · rcases ihv.1 x hx with ⟨y, hy, hle⟩
              exact ⟨y, List.mem_cons_of_mem a hy, hle⟩
          · simp only [List.mem_cons] at hx
            rcases hx with hxa | hxb | hx
            · subst hxa; exact ⟨b, by simp, le_of_lt h⟩
            · subst hxb; exact ⟨x, by simp, le_rfl⟩
            · rcases ihv.2 x hx with ⟨z, hz, hle⟩
              exact ⟨z, List.mem_cons_of_mem b hz, hle⟩
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hba : v b ≤ v a := not_lt.mp h
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · simp only [List.mem_cons] at hx
            rcases hx with hxa | hxb | hx
            · subst hxa; exact ⟨b, by simp, hba⟩
            · subst hxb; exact ⟨x, by simp, le_rfl⟩
            · rcases ihv.1 x hx with ⟨y, hy, hle⟩
              exact ⟨y, List.mem_cons_of_mem b hy, hle⟩
          · simp only [List.mem_cons] at hx
            rcases hx with hxa | hxb | hx
            · subst hxa; exact ⟨x, by simp, le_rfl⟩
            · subst hxb; exact ⟨a, by simp, hba⟩
            · rcases ihv.2 x hx with ⟨z, hz, hle⟩
              exact ⟨z, List.mem_cons_of_mem a hz, hle⟩

/-- Optimal pairwise-tournament comparison tree computing `(argmin v, argmax v)` on `n ≥ 1`
inputs in at most `⌈3n / 2⌉ - 2` (`= (3 * n + 1) / 2 - 2`) comparisons. -/
def minMaxTree (n : ℕ) (hn : 1 ≤ n) : DecisionTree n (Fin n × Fin n) :=
  (pairSplitTree (List.finRange n)).bind fun (lo, hi) =>
    if hne : lo ≠ [] ∧ hi ≠ [] then
      (minListTree lo hne.1).bind fun imin =>
      (maxListTree hi hne.2).map fun imax => (imin, imax)
    else
      .leaf (⟨0, hn⟩, ⟨0, hn⟩)

/-- Upper bound: `minMaxTree n hn` selects exact `(min, max)` with depth `≤ (3 * n + 1) / 2 - 2`. -/
theorem minMaxTree_spec (n : ℕ) (hn : 1 ≤ n) :
    SelectsMinMax (minMaxTree n hn) ∧ (minMaxTree n hn).depth ≤ (3 * n + 1) / 2 - 2 := by
  have hps := pairSplitTree_spec (List.finRange n)
  rw [List.length_finRange] at hps
  constructor
  · intro α _ v
    have hleaf := hps.2.1 _ (DecisionTree.eval_mem_leaves v _)
    have hdom := hps.2.2 α v
    set p := (pairSplitTree (List.finRange n)).eval v
    have hne : p.1 ≠ [] ∧ p.2 ≠ [] :=
      ⟨List.ne_nil_of_length_pos (by omega), List.ne_nil_of_length_pos (by omega)⟩
    simp only [minMaxTree, DecisionTree.bind_eval]
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    simp only [DecisionTree.bind_eval, DecisionTree.map_eval]
    have hmin := (minListTree_spec p.1 hne.1).2 α v
    have hmax := (maxListTree_spec p.2 hne.2).2 α v
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rcases hdom.1 j (List.mem_finRange j) with ⟨y, hy, hle⟩
      exact le_trans (hmin.2 y hy) hle
    · rcases hdom.2 j (List.mem_finRange j) with ⟨z, hz, hle⟩
      exact le_trans hle (hmax.2 z hz)
  · unfold minMaxTree
    refine le_trans (DecisionTree.bind_depth_le_of_mem (pairSplitTree (List.finRange n)) _
      (2 * ((n + 1) / 2 - 1)) fun ⟨lo, hi⟩ hmem => ?_) ?_
    · have hlen := hps.2.1 (lo, hi) hmem
      dsimp only at hlen ⊢
      split_ifs with hne
      · have h1 := (minListTree_spec lo hne.1).1
        have h2 := (maxListTree_spec hi hne.2).1
        have h3 := DecisionTree.bind_depth_le (minListTree lo hne.1)
          (fun imin => (maxListTree hi hne.2).map fun imax => (imin, imax))
          (hi.length - 1) (fun _ => by rw [DecisionTree.map_depth, h2])
        omega
      · simp [DecisionTree.depth]
    · have h1 := hps.1
      have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hpar with h | h <;> omega

/-- Adversary state tags for the simultaneous min-and-max lower bound (`{U, W, L, B}`). -/
inductive MMTag where
  -- Untouched (never compared).
  | U
  -- Won at least once, never lost (candidate for maximum).
  | W
  -- Lost at least once, never won (candidate for minimum).
  | L
  -- Both won and lost (cannot be min or max on injective inputs).
  | B
  deriving DecidableEq

/-- Potential weight of a single `MMTag`: `U ↦ 2`, `W ↦ 1`, `L ↦ 1`, `B ↦ 0`. -/
def MMTag.weight : MMTag → ℕ
  | .U => 2
  | .W => 1
  | .L => 1
  | .B => 0

/-- Total adversary potential `Φ(tag) = 2|U| + |W| + |L|`. -/
def mmPotential {n : ℕ} (tag : Fin n → MMTag) : ℕ :=
  ∑ i : Fin n, (tag i).weight

/-- Number of untouched (`U`) elements. -/
def mmUntouched {n : ℕ} (tag : Fin n → MMTag) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => tag i = .U)).card

/-- State maintained by the value-assigning `{U, W, L, B}` adversary along a path in `T`. -/
structure MMAdvState (n : ℕ) where
  -- Current tag of each index.
  tag : Fin n → MMTag
  -- Concrete integer value assigned to every non-`U` index (positive for `W`, negative for `L`).
  val : Fin n → ℤ
  -- Strict upper bound on `|val x|` for all non-`U` indices `x`.
  bound : ℕ
  -- Observed comparisons `(a, b)` along the path (always satisfying `val a < val b` when `a ≠ b`).
  obs : List (Fin n × Fin n)

/-- Soundness invariant of an `MMAdvState`. -/
def MMAdvValid {n : ℕ} (st : MMAdvState n) : Prop :=
  (∀ x, st.tag x = .W → 0 < st.val x) ∧
  (∀ x, st.tag x = .L → st.val x < 0) ∧
  (∀ x, st.tag x ≠ .U → -(st.bound : ℤ) < st.val x ∧ st.val x < (st.bound : ℤ)) ∧
  (∀ x y, st.tag x ≠ .U → st.tag y ≠ .U → st.val x = st.val y → x = y) ∧
  (∀ p ∈ st.obs, st.tag p.1 ≠ .U ∧ st.tag p.2 ≠ .U ∧
    st.val p.1 < st.val p.2 ∧ st.tag p.1 ≠ .W ∧ st.tag p.2 ≠ .L)

/-- Initial `{U, W, L, B}` adversary state before any comparisons. -/
def mmAdvInit (n : ℕ) : MMAdvState n where
  tag := fun _ => .U
  val := fun _ => 0
  bound := 1
  obs := []

/-- `mmAdvInit n` satisfies `MMAdvValid`, with potential `2 * n` and `n` untouched elements. -/
theorem mmAdvInit_valid (n : ℕ) :
    MMAdvValid (mmAdvInit n) ∧
    mmPotential (mmAdvInit n).tag = 2 * n ∧
    mmUntouched (mmAdvInit n).tag = n := by
  refine ⟨⟨by simp [mmAdvInit], by simp [mmAdvInit], by simp [mmAdvInit],
      by simp [mmAdvInit], by simp [mmAdvInit]⟩, ?_, ?_⟩
  · simp [mmPotential, mmAdvInit, MMTag.weight, Nat.mul_comm]
  · simp [mmUntouched, mmAdvInit]

/-- Helper updating a single index of a function `Fin n → β`. -/
def finSet {n : ℕ} {β : Type*} (f : Fin n → β) (k : Fin n) (v : β) : Fin n → β :=
  fun x => if x = k then v else f x

/-- Potential change when updating one index `k` to tag `t'`. -/
theorem mmPotential_finSet {n : ℕ} (tag : Fin n → MMTag) (k : Fin n) (t' : MMTag) :
    mmPotential (finSet tag k t') + (tag k).weight = mmPotential tag + t'.weight := by
  unfold mmPotential
  have h1 := Finset.add_sum_erase Finset.univ (fun i => (finSet tag k t' i).weight) (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ (fun i => (tag i).weight) (Finset.mem_univ k)
  have hrest : ∑ i ∈ Finset.univ.erase k, (finSet tag k t' i).weight =
      ∑ i ∈ Finset.univ.erase k, (tag i).weight := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [finSet, (Finset.mem_erase.mp hi).1]
  have hk : finSet tag k t' k = t' := by simp [finSet]
  rw [hk] at h1
  rw [← h1, ← h2, hrest]
  omega

/-- Untouched count change when updating one index `k` from `.U` to a non-`.U` tag `t'`. -/
theorem mmUntouched_finSet_of_U {n : ℕ} (tag : Fin n → MMTag) (k : Fin n) (t' : MMTag)
    (hk : tag k = .U) (ht' : t' ≠ .U) :
    mmUntouched (finSet tag k t') + 1 = mmUntouched tag := by
  unfold mmUntouched
  have heq : Finset.univ.filter (fun i : Fin n => finSet tag k t' i = .U) =
      (Finset.univ.filter (fun i : Fin n => tag i = .U)).erase k := by
    ext i
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
    by_cases hik : i = k
    · subst hik; simp [finSet, ht']
    · simp [finSet, hik]
  rw [heq, Finset.card_erase_of_mem (by simp [hk])]
  have hpos : 0 < (Finset.univ.filter (fun i : Fin n => tag i = .U)).card :=
    Finset.card_pos.mpr ⟨k, by simp [hk]⟩
  omega

/-- Untouched count is unchanged when updating an index `k` with `tag k ≠ .U` to `t' ≠ .U`. -/
theorem mmUntouched_finSet_of_ne_U {n : ℕ} (tag : Fin n → MMTag) (k : Fin n) (t' : MMTag)
    (hk : tag k ≠ .U) (ht' : t' ≠ .U) :
    mmUntouched (finSet tag k t') = mmUntouched tag := by
  unfold mmUntouched
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  by_cases hik : i = k
  · subst hik; simp [finSet, hk, ht']
  · simp [finSet, hik]

/-- Single-step `{U, W, L, B}` adversary response to query `i < j`. -/
theorem mmAdv_step {n : ℕ} (st : MMAdvState n) (hval : MMAdvValid st) (i j : Fin n) :
    ∃ (ans : Bool) (st' : MMAdvState n) (uPair : ℕ),
      MMAdvValid st' ∧
      uPair ≤ 1 ∧
      mmPotential st.tag ≤ mmPotential st'.tag + 1 + uPair ∧
      mmUntouched st'.tag + 2 * uPair ≤ mmUntouched st.tag ∧
      (∀ p ∈ st.obs, p ∈ st'.obs) ∧
      (i = j → ans = false) ∧
      (i ≠ j → (ans = true → (i, j) ∈ st'.obs) ∧ (ans = false → (j, i) ∈ st'.obs)) := by
  rcases hval with ⟨hW, hL, hBnd, hInj, hObs⟩
  by_cases hij : i = j
  · exact ⟨false, st, 0, ⟨hW, hL, hBnd, hInj, hObs⟩, by omega, by omega, by omega,
      fun _ hp => hp, fun _ => rfl, fun h => absurd hij h⟩
  · have hlt_step : ∀ (a b : Fin n) (ha : st.tag a ≠ .U) (hb : st.tag b ≠ .U)
        (hab : st.val a < st.val b),
        let ta' : MMTag := if st.tag a = .W then .B else st.tag a
        let tb' : MMTag := if st.tag b = .L then .B else st.tag b
        let tag' := finSet (finSet st.tag a ta') b tb'
        let st' : MMAdvState n := ⟨tag', st.val, st.bound, (a, b) :: st.obs⟩
        MMAdvValid st' ∧
        mmPotential st.tag ≤ mmPotential st'.tag + 1 ∧
        mmUntouched st'.tag ≤ mmUntouched st.tag ∧
        (∀ p ∈ st.obs, p ∈ st'.obs) ∧
        (a, b) ∈ st'.obs := by
      intro a b ha hb hab
      have hne_ab : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
      set ta' : MMTag := if st.tag a = .W then .B else st.tag a
      set tb' : MMTag := if st.tag b = .L then .B else st.tag b
      set tag1 := finSet st.tag a ta'
      set tag' := finSet tag1 b tb'
      have hta_neU : ta' ≠ .U := by dsimp only [ta']; split_ifs <;> simp [ha]
      have htb_neU : tb' ≠ .U := by dsimp only [tb']; split_ifs <;> simp [hb]
      have hta_neW : ta' ≠ .W := by dsimp only [ta']; split_ifs with h <;> simp [h]
      have htb_neL : tb' ≠ .L := by dsimp only [tb']; split_ifs with h <;> simp [h]
      have hnot_both : ¬ (st.tag a = .W ∧ st.tag b = .L) := by
        rintro ⟨h1, h2⟩; have := hW a h1; have := hL b h2; omega
      have hpot1 := mmPotential_finSet st.tag a ta'
      have hpot2 := mmPotential_finSet tag1 b tb'
      have htag1_b : tag1 b = st.tag b := by simp [tag1, finSet, hne_ab.symm]
      have hpot_drop : mmPotential st.tag ≤ mmPotential tag' + 1 := by
        have h1 : mmPotential tag1 + (st.tag a).weight = mmPotential st.tag + ta'.weight := hpot1
        have h2 : mmPotential tag' + (st.tag b).weight = mmPotential tag1 + tb'.weight := by
          rwa [htag1_b] at hpot2
        dsimp only [ta', tb'] at h1 h2
        cases hta : st.tag a <;> cases htb : st.tag b
        all_goals (
          simp only [hta, htb, reduceCtorEq, ↓reduceIte, MMTag.weight] at h1 h2
          first
          | omega
          | exact absurd hta ha
          | exact absurd htb hb
          | exact absurd ⟨hta, htb⟩ hnot_both)
      have hu1 := mmUntouched_finSet_of_ne_U st.tag a ta' ha hta_neU
      have hu2 := mmUntouched_finSet_of_ne_U tag1 b tb' (by rw [htag1_b]; exact hb) htb_neU
      have htag_pres : ∀ x, tag' x ≠ .U ↔ st.tag x ≠ .U := by
        intro x; simp only [tag', tag1, finSet]
        by_cases hxb : x = b
        · subst hxb; simp [htb_neU, hb]
        · by_cases hxa : x = a
          · subst hxa; simp [hxb, hta_neU, ha]
          · simp [hxb, hxa]
      have hW_back : ∀ x, tag' x = .W → st.tag x = .W := by
        intro x hx; simp only [tag', tag1, finSet] at hx
        by_cases hxb : x = b
        · subst hxb; simp only [↓reduceIte] at hx; dsimp only [tb'] at hx
          split_ifs at hx
          exact hx
        · simp only [hxb, ↓reduceIte] at hx
          by_cases hxa : x = a
          · subst hxa; simp only [↓reduceIte] at hx; exact absurd hx hta_neW
          · simp only [hxa, ↓reduceIte] at hx; exact hx
      have hL_back : ∀ x, tag' x = .L → st.tag x = .L := by
        intro x hx; simp only [tag', tag1, finSet] at hx
        by_cases hxb : x = b
        · subst hxb; simp only [↓reduceIte] at hx; exact absurd hx htb_neL
        · simp only [hxb, ↓reduceIte] at hx
          by_cases hxa : x = a
          · subst hxa; simp only [↓reduceIte] at hx; dsimp only [ta'] at hx
            split_ifs at hx
            exact hx
          · simp only [hxa, ↓reduceIte] at hx; exact hx
      have hvalid' : MMAdvValid ⟨tag', st.val, st.bound, (a, b) :: st.obs⟩ := by
        refine ⟨fun x hx => hW x (hW_back x hx), fun x hx => hL x (hL_back x hx),
          fun x hx => hBnd x ((htag_pres x).mp hx),
          fun x y hx hy => hInj x y ((htag_pres x).mp hx) ((htag_pres y).mp hy), fun p hp => ?_⟩
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · refine ⟨(htag_pres a).mpr ha, (htag_pres b).mpr hb, hab, ?_, ?_⟩
          · simp [tag', tag1, finSet, hne_ab, hta_neW]
          · simp [tag', finSet, htb_neL]
        · rcases hObs p hp with ⟨hp1, hp2, hplt, hpnW, hpnL⟩
          exact ⟨(htag_pres p.1).mpr hp1, (htag_pres p.2).mpr hp2, hplt,
            fun h => hpnW (hW_back p.1 h), fun h => hpnL (hL_back p.2 h)⟩
      exact ⟨hvalid', hpot_drop, le_of_eq (hu2.trans hu1),
        fun _ hp => List.mem_cons_of_mem _ hp, by simp⟩
    have hU_nonU : ∀ (u w : Fin n) (hu : st.tag u = .U) (hw : st.tag w ≠ .U),
        ∃ (uLess : Bool) (st' : MMAdvState n),
          MMAdvValid st' ∧
          mmPotential st.tag ≤ mmPotential st'.tag + 1 ∧
          mmUntouched st'.tag ≤ mmUntouched st.tag ∧
          (∀ p ∈ st.obs, p ∈ st'.obs) ∧
          (uLess = true → (u, w) ∈ st'.obs) ∧
          (uLess = false → (w, u) ∈ st'.obs) := by
      intro u w hu hw
      have huw : u ≠ w := fun h => by subst h; exact hw hu
      have hwbnd := hBnd w hw
      by_cases hwpos : 0 ≤ st.val w
      · have hw_neL : st.tag w ≠ .L := fun h => by have := hL w h; omega
        let tag' := finSet st.tag u .L
        let val' := finSet st.val u (-(st.bound + 1 : ℤ))
        let st' : MMAdvState n := ⟨tag', val', st.bound + 2, (u, w) :: st.obs⟩
        have hpot := mmPotential_finSet st.tag u .L
        have hu_cnt := mmUntouched_finSet_of_U st.tag u .L hu (by decide)
        have hval_valid : MMAdvValid st' := by
          refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x y hx hy heq => ?_,
            fun p hp => ?_⟩
          · have hxu : x ≠ u := fun h => by subst h; simp [st', tag', finSet] at hx
            simp only [st', tag', val', finSet, hxu, ↓reduceIte] at hx ⊢
            exact hW x hx
          · by_cases hxu : x = u
            · subst hxu; simp only [st', val', finSet, ↓reduceIte]; omega
            · simp only [st', tag', val', finSet, hxu, ↓reduceIte] at hx ⊢
              exact hL x hx
          · by_cases hxu : x = u
            · subst hxu; simp only [st', val', finSet, ↓reduceIte]; omega
            · simp only [st', tag', val', finSet, hxu, ↓reduceIte] at hx ⊢
              have := hBnd x hx; omega
          · by_cases hxu : x = u <;> by_cases hyu : y = u
            · exact hxu.trans hyu.symm
            · subst hxu
              simp only [st', tag', val', finSet, ↓reduceIte, hyu] at hy heq
              have := hBnd y hy; omega
            · subst hyu
              simp only [st', tag', val', finSet, ↓reduceIte, hxu] at hx heq
              have := hBnd x hx; omega
            · simp only [st', tag', val', finSet, hxu, hyu, ↓reduceIte] at hx hy heq
              exact hInj x y hx hy heq
          · simp only [st', List.mem_cons] at hp
            rcases hp with rfl | hp
            · refine ⟨by simp [st', tag', finSet], by simp [st', tag', finSet, huw.symm, hw], ?_,
                by simp [st', tag', finSet], by simp [st', tag', finSet, huw.symm, hw_neL]⟩
              simp only [st', val', finSet, ↓reduceIte, huw.symm]; omega
            · rcases hObs p hp with ⟨hp1, hp2, hplt, hpnW, hpnL⟩
              have hp1u : p.1 ≠ u := fun h => hp1 (h ▸ hu)
              have hp2u : p.2 ≠ u := fun h => hp2 (h ▸ hu)
              simp only [st', tag', val', finSet, hp1u, hp2u, ↓reduceIte]
              exact ⟨hp1, hp2, hplt, hpnW, hpnL⟩
        exact ⟨true, st', hval_valid,
          by rw [hu] at hpot; simp [MMTag.weight] at hpot
             exact le_of_eq (by dsimp only [st', tag']; omega),
          by dsimp only [st', tag']; omega,
          fun _ hp => List.mem_cons_of_mem _ hp,
          fun _ => by simp [st'], (fun h => by cases h)⟩
      · have hw_neW : st.tag w ≠ .W := fun h => by have := hW w h; omega
        let tag' := finSet st.tag u .W
        let val' := finSet st.val u (st.bound + 1 : ℤ)
        let st' : MMAdvState n := ⟨tag', val', st.bound + 2, (w, u) :: st.obs⟩
        have hpot := mmPotential_finSet st.tag u .W
        have hu_cnt := mmUntouched_finSet_of_U st.tag u .W hu (by decide)
        have hval_valid : MMAdvValid st' := by
          refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x y hx hy heq => ?_,
            fun p hp => ?_⟩
          · by_cases hxu : x = u
            · subst hxu; simp only [st', val', finSet, ↓reduceIte]; omega
            · simp only [st', tag', val', finSet, hxu, ↓reduceIte] at hx ⊢
              exact hW x hx
          · have hxu : x ≠ u := fun h => by subst h; simp [st', tag', finSet] at hx
            simp only [st', tag', val', finSet, hxu, ↓reduceIte] at hx ⊢
            exact hL x hx
          · by_cases hxu : x = u
            · subst hxu; simp only [st', val', finSet, ↓reduceIte]; omega
            · simp only [st', tag', val', finSet, hxu, ↓reduceIte] at hx ⊢
              have := hBnd x hx; omega
          · by_cases hxu : x = u <;> by_cases hyu : y = u
            · exact hxu.trans hyu.symm
            · subst hxu
              simp only [st', tag', val', finSet, ↓reduceIte, hyu] at hy heq
              have := hBnd y hy; omega
            · subst hyu
              simp only [st', tag', val', finSet, ↓reduceIte, hxu] at hx heq
              have := hBnd x hx; omega
            · simp only [st', tag', val', finSet, hxu, hyu, ↓reduceIte] at hx hy heq
              exact hInj x y hx hy heq
          · simp only [st', List.mem_cons] at hp
            rcases hp with rfl | hp
            · refine ⟨by simp [st', tag', finSet, huw.symm, hw], by simp [st', tag', finSet], ?_,
                by simp [st', tag', finSet, huw.symm, hw_neW], by simp [st', tag', finSet]⟩
              simp only [st', val', finSet, ↓reduceIte, huw.symm]; omega
            · rcases hObs p hp with ⟨hp1, hp2, hplt, hpnW, hpnL⟩
              have hp1u : p.1 ≠ u := fun h => hp1 (h ▸ hu)
              have hp2u : p.2 ≠ u := fun h => hp2 (h ▸ hu)
              simp only [st', tag', val', finSet, hp1u, hp2u, ↓reduceIte]
              exact ⟨hp1, hp2, hplt, hpnW, hpnL⟩
        exact ⟨false, st', hval_valid,
          by rw [hu] at hpot; simp [MMTag.weight] at hpot
             exact le_of_eq (by dsimp only [st', tag']; omega),
          by dsimp only [st', tag']; omega,
          fun _ hp => List.mem_cons_of_mem _ hp,
          (fun h => by cases h), fun _ => by simp [st']⟩
    by_cases hiU : st.tag i = .U
    · by_cases hjU : st.tag j = .U
      · let tag1 := finSet st.tag i .L
        let tag' := finSet tag1 j .W
        let val1 := finSet st.val i (-(st.bound + 1 : ℤ))
        let val' := finSet val1 j (st.bound + 1 : ℤ)
        let st' : MMAdvState n := ⟨tag', val', st.bound + 2, (i, j) :: st.obs⟩
        have hpot1 := mmPotential_finSet st.tag i .L
        have hpot2 := mmPotential_finSet tag1 j .W
        have htag1_j : tag1 j = .U := by simp [tag1, finSet, Ne.symm hij, hjU]
        have hu1 := mmUntouched_finSet_of_U st.tag i .L hiU (by decide)
        have hu2 := mmUntouched_finSet_of_U tag1 j .W htag1_j (by decide)
        have hval_valid : MMAdvValid st' := by
          refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x y hx hy heq => ?_,
            fun p hp => ?_⟩
          · by_cases hxj : x = j
            · subst hxj; simp only [st', val', finSet, ↓reduceIte]; omega
            · by_cases hxi : x = i
              · subst hxi; simp [st', tag', tag1, finSet, hij] at hx
              · simp only [st', tag', tag1, val', val1, finSet, hxj, hxi, ↓reduceIte] at hx ⊢
                exact hW x hx
          · by_cases hxj : x = j
            · subst hxj; simp [st', tag', finSet] at hx
            · by_cases hxi : x = i
              · subst hxi; simp only [st', val', val1, finSet, hij, ↓reduceIte]; omega
              · simp only [st', tag', tag1, val', val1, finSet, hxj, hxi, ↓reduceIte] at hx ⊢
                exact hL x hx
          · by_cases hxj : x = j
            · subst hxj; simp only [st', val', finSet, ↓reduceIte]; omega
            · by_cases hxi : x = i
              · subst hxi; simp only [st', val', val1, finSet, hij, ↓reduceIte]; omega
              · simp only [st', tag', tag1, val', val1, finSet, hxj, hxi, ↓reduceIte] at hx ⊢
                have := hBnd x hx; omega
          · by_cases hxj : x = j <;> by_cases hxi : x = i <;>
            by_cases hyj : y = j <;> by_cases hyi : y = i
            all_goals try exact absurd (hxi.symm.trans hxj) hij
            all_goals try exact absurd (hyi.symm.trans hyj) hij
            all_goals try (subst_vars; rfl)
            all_goals (
              simp only [st', tag', tag1, val', val1, finSet, hxj, hxi, hyj, hyi,
                ↓reduceIte] at hx hy heq
              first
              | exact hInj x y hx hy heq
              | (have := hBnd x hx; omega)
              | (have := hBnd y hy; omega)
              | omega)
          · simp only [st', List.mem_cons] at hp
            rcases hp with rfl | hp
            · refine ⟨by simp [st', tag', tag1, finSet, hij], by simp [st', tag', finSet], ?_,
                by simp [st', tag', tag1, finSet, hij], by simp [st', tag', finSet]⟩
              simp only [st', val', val1, finSet, hij, ↓reduceIte]; omega
            · rcases hObs p hp with ⟨hp1, hp2, hplt, hpnW, hpnL⟩
              have hp1i : p.1 ≠ i := fun h => hp1 (h ▸ hiU)
              have hp1j : p.1 ≠ j := fun h => hp1 (h ▸ hjU)
              have hp2i : p.2 ≠ i := fun h => hp2 (h ▸ hiU)
              have hp2j : p.2 ≠ j := fun h => hp2 (h ▸ hjU)
              simp only [st', tag', tag1, val', val1, finSet, hp1i, hp1j, hp2i, hp2j, ↓reduceIte]
              exact ⟨hp1, hp2, hplt, hpnW, hpnL⟩
        refine ⟨true, st', 1, hval_valid, le_rfl, ?_,
          by dsimp only [st', tag', tag1] at hu2 ⊢; omega,
          fun _ hp => List.mem_cons_of_mem _ hp, fun h => absurd h hij,
          fun _ => ⟨fun _ => by simp [st'], (fun h => by cases h)⟩⟩
        rw [hiU] at hpot1; rw [htag1_j] at hpot2
        dsimp only [st', tag', tag1] at hpot2 ⊢
        simp only [MMTag.weight] at hpot1 hpot2; omega
      · rcases hU_nonU i j hiU hjU with ⟨uLess, st', hv', hp', hu', hobs', ht, hf⟩
        exact ⟨uLess, st', 0, hv', by omega, by omega, by omega, hobs',
          fun h => absurd h hij, fun _ => ⟨ht, hf⟩⟩
    · by_cases hjU : st.tag j = .U
      · rcases hU_nonU j i hjU hiU with ⟨uLess, st', hv', hp', hu', hobs', ht, hf⟩
        exact ⟨!uLess, st', 0, hv', by omega, by omega, by omega, hobs',
          fun h => absurd h hij, fun _ => ⟨fun h => hf (by simpa using h),
            fun h => ht (by simpa using h)⟩⟩
      · have hne_val : st.val i ≠ st.val j := fun h => hij (hInj i j hiU hjU h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · rcases hlt_step i j hiU hjU hlt with ⟨hv', hp', hu', hobs', hmem⟩
          exact ⟨true, _, 0, hv', by omega, by omega, by omega, hobs',
            fun h => absurd h hij, fun _ => ⟨fun _ => hmem, (fun h => by cases h)⟩⟩
        · rcases hlt_step j i hjU hiU hgt with ⟨hv', hp', hu', hobs', hmem⟩
          exact ⟨false, _, 0, hv', by omega, by omega, by omega, hobs',
            fun h => absurd h hij, fun _ => ⟨(fun h => by cases h), fun _ => hmem⟩⟩

/-- **Exact Simultaneous Min-and-Max Lower Bound (`minmax_adversary_lb`):**
Every comparison tree `T` computing `(min, max)` on injective integer vectors of length `n ≥ 1`
requires at least `⌈3n / 2⌉ - 2` (`= (3 * n + 1) / 2 - 2`) comparisons. -/
theorem minmax_adversary_lb (n : ℕ) (hn : 1 ≤ n) (T : DecisionTree n (Fin n × Fin n))
    (hMM : SelectsMinMaxOnIntInj T) :
    (3 * n + 1) / 2 - 2 ≤ T.depth := by
  by_cases hn1 : n = 1
  · subst hn1; simp
  have hwalk : ∀ (T' : DecisionTree n (Fin n × Fin n)) (st : MMAdvState n), MMAdvValid st →
      ∃ (out : Fin n × Fin n) (st_f : MMAdvState n) (d uPairs : ℕ),
        MMAdvValid st_f ∧
        d ≤ T'.depth ∧
        mmPotential st.tag ≤ mmPotential st_f.tag + d + uPairs ∧
        mmUntouched st_f.tag + 2 * uPairs ≤ mmUntouched st.tag ∧
        (∀ p ∈ st.obs, p ∈ st_f.obs) ∧
        (∀ v : Fin n → ℤ, (∀ p ∈ st_f.obs, v p.1 < v p.2) → T'.eval v = out) := by
    intro T'
    induction T' with
    | leaf out =>
        intro st hval
        exact ⟨out, st, 0, 0, hval, le_rfl, by omega, by omega, fun _ hp => hp, fun _ _ => rfl⟩
    | node i j l r ihl ihr =>
        intro st hval
        rcases mmAdv_step st hval i j with
          ⟨ans, st1, u1, hval1, hu1, hpot1, hunt1, hobs1, heq_ans, hne_ans⟩
        cases hans : ans
        · rcases ihr st1 hval1 with ⟨out, st_f, d, uPairs, hvalf, hd, hpotf, huntf, hobsf, heval⟩
          refine ⟨out, st_f, d + 1, uPairs + u1, hvalf,
            by simp only [DecisionTree.depth]; omega, by omega, by omega,
            fun p hp => hobsf p (hobs1 p hp), fun v hv => ?_⟩
          simp only [DecisionTree.eval]
          have hnot : ¬ (v i < v j) := by
            by_cases hij : i = j
            · subst hij; exact lt_irrefl _
            · have hji : (j, i) ∈ st_f.obs := hobsf _ ((hne_ans hij).2 hans)
              exact not_lt.mpr (le_of_lt (hv (j, i) hji))
          simp only [hnot, ↓reduceIte]
          exact heval v hv
        · rcases ihl st1 hval1 with ⟨out, st_f, d, uPairs, hvalf, hd, hpotf, huntf, hobsf, heval⟩
          refine ⟨out, st_f, d + 1, uPairs + u1, hvalf,
            by simp only [DecisionTree.depth]; omega, by omega, by omega,
            fun p hp => hobsf p (hobs1 p hp), fun v hv => ?_⟩
          simp only [DecisionTree.eval]
          have hij : i ≠ j := fun h => by have := heq_ans h; rw [hans] at this; cases this
          have hlt : v i < v j := hv (i, j) (hobsf _ ((hne_ans hij).1 hans))
          simp only [hlt, ↓reduceIte]
          exact heval v hv
  by_cases hn1 : n = 1
  · subst hn1; omega
  have hn2 : 2 ≤ n := by omega
  rcases mmAdvInit_valid n with ⟨hinit, hpot0, hunt0⟩
  rcases hwalk T (mmAdvInit n) hinit with
    ⟨out, st_f, d, uPairs, ⟨hW, hL, hBnd, hInj, hObs⟩, hd, hpotf, huntf, _, heval⟩
  let vBase : Fin n → ℤ := fun x =>
    if st_f.tag x = .U then (st_f.bound : ℤ) + (x.val : ℤ) else st_f.val x
  have hvBase_inj : Function.Injective vBase := by
    intro a b hab
    dsimp only [vBase] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (by omega)
    · have := hBnd b hb; omega
    · have := hBnd a ha; omega
    · exact hInj a b ha hb hab
  have hvBase_obs : ∀ p ∈ st_f.obs, vBase p.1 < vBase p.2 := by
    intro p hp
    rcases hObs p hp with ⟨hp1, hp2, hplt, _, _⟩
    simp [vBase, hp1, hp2, hplt]
  have hout_base : T.eval vBase = out := heval vBase hvBase_obs
  have hout_ne : out.1 ≠ out.2 := by
    intro heq
    have hmm := hMM vBase hvBase_inj
    rw [hout_base] at hmm
    have hother : ∃ y : Fin n, y ≠ out.1 := by
      by_cases h0 : out.1 = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, fun h => by rw [h0] at h; simp [Fin.ext_iff] at h⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    rcases hother with ⟨y, hy⟩
    have hle1 := hmm.1 y
    have hle2 := hmm.2 y
    rw [← heq] at hle2
    exact hy (hvBase_inj (le_antisymm hle2 hle1))
  let M : ℤ := (st_f.bound : ℤ) + (n : ℤ) + 10
  have hvBase_range : ∀ x : Fin n, -M < vBase x ∧ vBase x < M := by
    intro x
    dsimp only [vBase, M]
    split_ifs with hx
    · omega
    · have := hBnd x hx; omega
  have hmax_of_not_lost : ∀ x : Fin n, (st_f.tag x = .W ∨ st_f.tag x = .U) → x = out.2 := by
    intro x hx
    let v' : Fin n → ℤ := finSet vBase x M
    have hv'_inj : Function.Injective v' := by
      intro a b hab
      dsimp only [v', finSet] at hab
      split_ifs at hab with ha hb hb
      · exact ha.trans hb.symm
      · have := hvBase_range b; omega
      · have := hvBase_range a; omega
      · exact hvBase_inj hab
    have hv'_obs : ∀ p ∈ st_f.obs, v' p.1 < v' p.2 := by
      intro p hp
      rcases hObs p hp with ⟨hp1, hp2, _, hpnW, _⟩
      have hp1_ne : p.1 ≠ x := by
        intro h; subst h; rcases hx with hW1 | hU1
        · exact hpnW hW1
        · exact hp1 hU1
      dsimp only [v', finSet]
      simp only [hp1_ne, ↓reduceIte]
      by_cases hp2x : p.2 = x
      · simp only [hp2x, ↓reduceIte]; exact (hvBase_range p.1).2
      · simp only [hp2x, ↓reduceIte]; exact hvBase_obs p hp
    have hev' : T.eval v' = out := heval v' hv'_obs
    have hmm := (hMM v' hv'_inj).2 x
    rw [hev'] at hmm
    by_contra hne
    have hlt : v' out.2 < M := by
      simp only [v', finSet, Ne.symm hne, ↓reduceIte]; exact (hvBase_range out.2).2
    have heqx : v' x = M := by simp [v', finSet]
    omega
  have hmin_of_not_won : ∀ x : Fin n, (st_f.tag x = .L ∨ st_f.tag x = .U) → x = out.1 := by
    intro x hx
    let v' : Fin n → ℤ := finSet vBase x (-M)
    have hv'_inj : Function.Injective v' := by
      intro a b hab
      dsimp only [v', finSet] at hab
      split_ifs at hab with ha hb hb
      · exact ha.trans hb.symm
      · have := hvBase_range b; omega
      · have := hvBase_range a; omega
      · exact hvBase_inj hab
    have hv'_obs : ∀ p ∈ st_f.obs, v' p.1 < v' p.2 := by
      intro p hp
      rcases hObs p hp with ⟨hp1, hp2, _, _, hpnL⟩
      have hp2_ne : p.2 ≠ x := by
        intro h; subst h; rcases hx with hL2 | hU2
        · exact hpnL hL2
        · exact hp2 hU2
      dsimp only [v', finSet]
      simp only [hp2_ne, ↓reduceIte]
      by_cases hp1x : p.1 = x
      · simp only [hp1x, ↓reduceIte]; exact (hvBase_range p.2).1
      · simp only [hp1x, ↓reduceIte]; exact hvBase_obs p hp
    have hev' : T.eval v' = out := heval v' hv'_obs
    have hmm := (hMM v' hv'_inj).1 x
    rw [hev'] at hmm
    by_contra hne
    have hgt : -M < v' out.1 := by
      simp only [v', finSet, Ne.symm hne, ↓reduceIte]; exact (hvBase_range out.1).1
    have heqx : v' x = -M := by simp [v', finSet]
    omega
  have hnoU : ∀ x : Fin n, st_f.tag x ≠ .U := fun x hx =>
    hout_ne ((hmin_of_not_won x (Or.inr hx)).symm.trans (hmax_of_not_lost x (Or.inr hx)))
  have hpot_end : mmPotential st_f.tag ≤ 2 := by
    unfold mmPotential
    have hle : ∀ i : Fin n, (st_f.tag i).weight ≤
        (if i = out.1 then 1 else 0) + (if i = out.2 then 1 else 0) := by
      intro i
      cases ht : st_f.tag i
      · exact absurd ht (hnoU i)
      · have := hmax_of_not_lost i (Or.inl ht); subst this; simp [MMTag.weight]
      · have := hmin_of_not_won i (Or.inl ht); subst this; simp [MMTag.weight]
      · simp [MMTag.weight]
    have hsum_ind : ∀ a : Fin n, (∑ i : Fin n, if i = a then (1 : ℕ) else 0) = 1 := by
      intro a
      have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin n => if i = a then (1 : ℕ) else 0)
        (Finset.mem_univ a)
      have h0 : ∑ i ∈ Finset.univ.erase a, (if i = a then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      simp only [↓reduceIte, h0, add_zero] at h1
      exact h1.symm
    calc ∑ i : Fin n, (st_f.tag i).weight
        ≤ ∑ i : Fin n, ((if i = out.1 then 1 else 0) + (if i = out.2 then 1 else 0)) :=
          Finset.sum_le_sum fun i _ => hle i
      _ = (∑ i : Fin n, if i = out.1 then 1 else 0) +
          (∑ i : Fin n, if i = out.2 then 1 else 0) := Finset.sum_add_distrib
      _ = 1 + 1 := by rw [hsum_ind out.1, hsum_ind out.2]
      _ = 2 := rfl
  omega

/-- **Exact Simultaneous Min-and-Max Tight Bound (`minmax_exact_3n_div_2_sub_2`):**
For every `n ≥ 1`, `⌈3n / 2⌉ - 2` (`= (3 * n + 1) / 2 - 2`) comparisons are BOTH necessary
for every valid simultaneous min-and-max decision tree AND sufficient via `minMaxTree n hn`. -/
theorem minmax_exact_3n_div_2_sub_2 (n : ℕ) (hn : 1 ≤ n) :
    (∀ T : DecisionTree n (Fin n × Fin n), SelectsMinMax T →
      (3 * n + 1) / 2 - 2 ≤ T.depth) ∧
    (∃ T : DecisionTree n (Fin n × Fin n), SelectsMinMax T ∧
      T.depth ≤ (3 * n + 1) / 2 - 2) :=
  ⟨fun T hT => minmax_adversary_lb n hn T hT.toIntInj,
   ⟨minMaxTree n hn, (minMaxTree_spec n hn).1, (minMaxTree_spec n hn).2⟩⟩

/-! ### Section 4: BFPRT Crucial-Comparison Adversary (`n - 1 + min(k, n - 1 - k)` & Median `3n/2 - 2`) -/

/-- Adversary set labels for `k`-th order statistic selection: `S` (Small, `< m`), `N` (Neutral),
`L` (Large, `> m`). -/
inductive SelTag where
  -- Placed strictly below the target order statistic (`val < 0`).
  | S
  -- Undecided (neutral).
  | N
  -- Placed strictly above the target order statistic (`val > 0`).
  | L
  deriving DecidableEq

/-- Count of indices currently placed in bucket `t`. -/
def selCount {n : ℕ} (tag : Fin n → SelTag) (t : SelTag) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => tag i = t)).card

/-- State of the BFPRT crucial-versus-non-crucial selection adversary. -/
structure SelAdvState (n : ℕ) where
  -- Current partition into `S`, `N`, `L`.
  tag : Fin n → SelTag
  -- Concrete integer values for `S` (`< 0`) and `L` (`> 0`).
  val : Fin n → ℤ
  -- Directed observed comparisons `(a, b)` along the path (`a ≠ b`, `a < b`).
  obs : List (Fin n × Fin n)
  -- Non-crucial `(S, L)` edges created during `(N, N)` Case 1a steps.
  slPairs : List (Fin n × Fin n)

/-- Soundness invariant of `SelAdvState` for budgets `s = k` and `l = n - 1 - k`. -/
def SelAdvValid {n : ℕ} (s l : ℕ) (st : SelAdvState n) : Prop :=
  selCount st.tag .S ≤ s ∧
  selCount st.tag .L ≤ l ∧
  (∀ x, st.tag x = .S → st.val x < 0) ∧
  (∀ x, st.tag x = .L → 0 < st.val x) ∧
  (∀ x y, st.tag x ≠ .N → st.tag y ≠ .N → st.val x = st.val y → x = y) ∧
  (∀ p ∈ st.obs, p.1 ≠ p.2 ∧
    ¬ (st.tag p.1 = .N ∧ st.tag p.2 = .N) ∧
    (st.tag p.1 = .S → st.tag p.2 = .S → st.val p.1 < st.val p.2) ∧
    (st.tag p.1 = .L → st.tag p.2 = .L → st.val p.1 < st.val p.2) ∧
    (st.tag p.1 ≠ .L ∨ st.tag p.2 = .L) ∧
    (st.tag p.2 ≠ .S ∨ st.tag p.1 = .S)) ∧
  (∀ p ∈ st.slPairs, p ∈ st.obs ∧ st.tag p.1 = .S ∧ st.tag p.2 = .L) ∧
  (st.slPairs.map Prod.fst).Nodup ∧
  (selCount st.tag .S < s → selCount st.tag .L < l →
    st.slPairs.length = selCount st.tag .S ∧ selCount st.tag .S = selCount st.tag .L) ∧
  ((selCount st.tag .S = s ∨ selCount st.tag .L = l) → min s l ≤ st.slPairs.length)

/-- Updating an `N` index `k` to `t' ≠ .N` increases `selCount t'` by `1` and preserves other
non-`N` counts. -/
theorem selCount_finSet_of_N {n : ℕ} (tag : Fin n → SelTag) (k : Fin n) (t' : SelTag)
    (hk : tag k = .N) (ht' : t' ≠ .N) :
    selCount (finSet tag k t') t' = selCount tag t' + 1 ∧
    (∀ t : SelTag, t ≠ .N → t ≠ t' → selCount (finSet tag k t') t = selCount tag t) := by
  constructor
  · unfold selCount
    have heq : Finset.univ.filter (fun i : Fin n => finSet tag k t' i = t') =
        insert k (Finset.univ.filter (fun i : Fin n => tag i = t')) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, finSet]
      by_cases hik : i = k
      · subst hik; simp [hk, ht'.symm]
      · simp [hik]
    rw [heq, Finset.card_insert_of_notMem]
    simp [hk, ht'.symm]
  · intro t ht hne
    unfold selCount
    congr 1
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    by_cases hik : i = k
    · subst hik; simp [finSet, hk, hne.symm, ht.symm]
    · simp [finSet, hik]

/-- Moves an `N` element `u` into `S`, shifting all existing `S` elements down by `-1` and
assigning `u ↦ -1` so every prior `(S, N)` edge `(x, u)` remains strictly ordered `val' x < val' u`. -/
def pushToS {n : ℕ} (st : SelAdvState n) (u : Fin n) : SelAdvState n where
  tag := finSet st.tag u .S
  val := fun x => if x = u then -1 else if st.tag x = .S then st.val x - 1 else st.val x
  obs := st.obs
  slPairs := st.slPairs

/-- Moves an `N` element `u` into `L`, shifting all existing `L` elements up by `+1` and
assigning `u ↦ 1` so every prior `(N, L)` edge `(u, y)` remains strictly ordered `val' u < val' y`. -/
def pushToL {n : ℕ} (st : SelAdvState n) (u : Fin n) : SelAdvState n where
  tag := finSet st.tag u .L
  val := fun x => if x = u then 1 else if st.tag x = .L then st.val x + 1 else st.val x
  obs := st.obs
  slPairs := st.slPairs

/-- Core invariant preservation of `pushToS` (modulo the `s`/`l` budget counters). -/
theorem pushToS_core {n : ℕ} (st : SelAdvState n) (u : Fin n) (hu : st.tag u = .N)
    (hS_val : ∀ x, st.tag x = .S → st.val x < 0)
    (hL_val : ∀ x, st.tag x = .L → 0 < st.val x)
    (hInj : ∀ x y, st.tag x ≠ .N → st.tag y ≠ .N → st.val x = st.val y → x = y)
    (hObs : ∀ p ∈ st.obs, p.1 ≠ p.2 ∧ ¬ (st.tag p.1 = .N ∧ st.tag p.2 = .N) ∧
      (st.tag p.1 = .S → st.tag p.2 = .S → st.val p.1 < st.val p.2) ∧
      (st.tag p.1 = .L → st.tag p.2 = .L → st.val p.1 < st.val p.2) ∧
      (st.tag p.1 ≠ .L ∨ st.tag p.2 = .L) ∧ (st.tag p.2 ≠ .S ∨ st.tag p.1 = .S)) :
    let st' := pushToS st u
    (∀ x, st'.tag x = .S → st'.val x < 0) ∧
    (∀ x, st'.tag x = .L → 0 < st'.val x) ∧
    (∀ x y, st'.tag x ≠ .N → st'.tag y ≠ .N → st'.val x = st'.val y → x = y) ∧
    (∀ p ∈ st'.obs, p.1 ≠ p.2 ∧ ¬ (st'.tag p.1 = .N ∧ st'.tag p.2 = .N) ∧
      (st'.tag p.1 = .S → st'.tag p.2 = .S → st'.val p.1 < st'.val p.2) ∧
      (st'.tag p.1 = .L → st'.tag p.2 = .L → st'.val p.1 < st'.val p.2) ∧
      (st'.tag p.1 ≠ .L ∨ st'.tag p.2 = .L) ∧ (st'.tag p.2 ≠ .S ∨ st'.tag p.1 = .S)) := by
  dsimp only [pushToS]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x y hx hy heq => ?_, fun p hp => ?_⟩
  · by_cases hxu : x = u
    · subst hxu; simp
    · simp only [finSet, hxu, ↓reduceIte] at hx ⊢
      have := hS_val x hx; omega
  · have hxu : x ≠ u := fun h => by subst h; simp [finSet] at hx
    simp only [finSet, hxu, ↓reduceIte] at hx ⊢
    simp only [hx, reduceCtorEq, ↓reduceIte]
    exact hL_val x hx
  · by_cases hxu : x = u <;> by_cases hyu : y = u
    · exact hxu.trans hyu.symm
    · subst hxu
      simp only [finSet, ↓reduceIte, hyu] at hy heq
      cases hty : st.tag y with
      | S => simp only [hty, ↓reduceIte] at heq; have := hS_val y hty; omega
      | N => exact absurd hty hy
      | L => simp only [hty, reduceCtorEq, ↓reduceIte] at heq; have := hL_val y hty; omega
    · subst hyu
      simp only [finSet, ↓reduceIte, hxu] at hx heq
      cases htx : st.tag x with
      | S => simp only [htx, ↓reduceIte] at heq; have := hS_val x htx; omega
      | N => exact absurd htx hx
      | L => simp only [htx, reduceCtorEq, ↓reduceIte] at heq; have := hL_val x htx; omega
    · simp only [finSet, hxu, hyu, ↓reduceIte] at hx hy heq
      cases htx : st.tag x <;> cases hty : st.tag y
      all_goals try exact absurd htx hx
      all_goals try exact absurd hty hy
      · simp only [htx, hty, ↓reduceIte] at heq
        exact hInj x y hx hy (by omega)
      · simp only [htx, hty, ↓reduceIte, reduceCtorEq] at heq
        have := hS_val x htx; have := hL_val y hty; omega
      · simp only [htx, hty, ↓reduceIte, reduceCtorEq] at heq
        have := hL_val x htx; have := hS_val y hty; omega
      · simp only [htx, hty, reduceCtorEq, ↓reduceIte] at heq
        exact hInj x y hx hy heq
  · rcases hObs p hp with ⟨hne, hnn, hSS, hLL, hL1, hS2⟩
    refine ⟨hne, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      have hp1u : p.1 ≠ u := fun h => by subst h; simp [finSet] at h1
      have hp2u : p.2 ≠ u := fun h => by subst h; simp [finSet] at h2
      simp only [finSet, hp1u, hp2u, ↓reduceIte] at h1 h2
      exact hnn ⟨h1, h2⟩
    · intro h1 h2
      by_cases hp1u : p.1 = u
      · have hp2u : p.2 ≠ u := fun h => hne (hp1u.trans h.symm)
        subst hp1u
        simp only [finSet, hp2u, ↓reduceIte] at h2
        rcases hS2 with hneS | h1S
        · exact absurd h2 hneS
        · rw [hu] at h1S; cases h1S
      · by_cases hp2u : p.2 = u
        · subst hp2u
          simp only [finSet, hp1u, ↓reduceIte] at h1
          simp only [hp1u, h1, ↓reduceIte]
          have := hS_val p.1 h1; omega
        · simp only [finSet, hp1u, hp2u, ↓reduceIte] at h1 h2
          simp only [hp1u, hp2u, h1, h2, ↓reduceIte]
          have := hSS h1 h2; omega
    · intro h1 h2
      have hp1u : p.1 ≠ u := fun h => by subst h; simp [finSet] at h1
      have hp2u : p.2 ≠ u := fun h => by subst h; simp [finSet] at h2
      simp only [finSet, hp1u, hp2u, ↓reduceIte] at h1 h2
      simp only [hp1u, hp2u, h1, h2, reduceCtorEq, ↓reduceIte]
      exact hLL h1 h2
    · by_cases hp1u : p.1 = u
      · subst hp1u; left; simp [finSet]
      · by_cases hp2u : p.2 = u
        · subst hp2u
          rcases hL1 with h1nL | h2L
          · left; simp [finSet, hp1u, h1nL]
          · rw [hu] at h2L; cases h2L
        · simp only [finSet, hp1u, hp2u, ↓reduceIte]; exact hL1
    · by_cases hp2u : p.2 = u
      · have hp1u : p.1 ≠ u := fun h => hne (h.trans hp2u.symm)
        subst hp2u
        rcases hObs p hp with ⟨_, hnn', _, _, hL1', _⟩
        cases ht1 : st.tag p.1 with
        | S => right; simp [finSet, hp1u, ht1]
        | N => exact absurd ⟨ht1, hu⟩ hnn'
        | L => rcases hL1' with h1nL | h2L
               · exact absurd ht1 h1nL
               · rw [hu] at h2L; cases h2L
      · by_cases hp1u : p.1 = u
        · subst hp1u; right; simp [finSet]
        · simp only [finSet, hp1u, hp2u, ↓reduceIte]; exact hS2

/-- Core invariant preservation of `pushToL` (modulo the `s`/`l` budget counters). -/
theorem pushToL_core {n : ℕ} (st : SelAdvState n) (u : Fin n) (hu : st.tag u = .N)
    (hS_val : ∀ x, st.tag x = .S → st.val x < 0)
    (hL_val : ∀ x, st.tag x = .L → 0 < st.val x)
    (hInj : ∀ x y, st.tag x ≠ .N → st.tag y ≠ .N → st.val x = st.val y → x = y)
    (hObs : ∀ p ∈ st.obs, p.1 ≠ p.2 ∧ ¬ (st.tag p.1 = .N ∧ st.tag p.2 = .N) ∧
      (st.tag p.1 = .S → st.tag p.2 = .S → st.val p.1 < st.val p.2) ∧
      (st.tag p.1 = .L → st.tag p.2 = .L → st.val p.1 < st.val p.2) ∧
      (st.tag p.1 ≠ .L ∨ st.tag p.2 = .L) ∧ (st.tag p.2 ≠ .S ∨ st.tag p.1 = .S)) :
    let st' := pushToL st u
    (∀ x, st'.tag x = .S → st'.val x < 0) ∧
    (∀ x, st'.tag x = .L → 0 < st'.val x) ∧
    (∀ x y, st'.tag x ≠ .N → st'.tag y ≠ .N → st'.val x = st'.val y → x = y) ∧
    (∀ p ∈ st'.obs, p.1 ≠ p.2 ∧ ¬ (st'.tag p.1 = .N ∧ st'.tag p.2 = .N) ∧
      (st'.tag p.1 = .S → st'.tag p.2 = .S → st'.val p.1 < st'.val p.2) ∧
      (st'.tag p.1 = .L → st'.tag p.2 = .L → st'.val p.1 < st'.val p.2) ∧
      (st'.tag p.1 ≠ .L ∨ st'.tag p.2 = .L) ∧ (st'.tag p.2 ≠ .S ∨ st'.tag p.1 = .S)) := by
  dsimp only [pushToL]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x y hx hy heq => ?_, fun p hp => ?_⟩
  · have hxu : x ≠ u := fun h => by subst h; simp [finSet] at hx
    simp only [finSet, hxu, ↓reduceIte] at hx ⊢
    simp only [hx, reduceCtorEq, ↓reduceIte]
    exact hS_val x hx
  · by_cases hxu : x = u
    · subst hxu; simp
    · simp only [finSet, hxu, ↓reduceIte] at hx ⊢
      have := hL_val x hx; omega
  · by_cases hxu : x = u <;> by_cases hyu : y = u
    · exact hxu.trans hyu.symm
    · subst hxu
      simp only [finSet, ↓reduceIte, hyu] at hy heq
      cases hty : st.tag y with
      | S => simp only [hty, reduceCtorEq, ↓reduceIte] at heq; have := hS_val y hty; omega
      | N => exact absurd hty hy
      | L => simp only [hty, ↓reduceIte] at heq; have := hL_val y hty; omega
    · subst hyu
      simp only [finSet, ↓reduceIte, hxu] at hx heq
      cases htx : st.tag x with
      | S => simp only [htx, reduceCtorEq, ↓reduceIte] at heq; have := hS_val x htx; omega
      | N => exact absurd htx hx
      | L => simp only [htx, ↓reduceIte] at heq; have := hL_val x htx; omega
    · simp only [finSet, hxu, hyu, ↓reduceIte] at hx hy heq
      cases htx : st.tag x <;> cases hty : st.tag y
      all_goals try exact absurd htx hx
      all_goals try exact absurd hty hy
      · simp only [htx, hty, reduceCtorEq, ↓reduceIte] at heq
        exact hInj x y hx hy heq
      · simp only [htx, hty, ↓reduceIte, reduceCtorEq] at heq
        have := hS_val x htx; have := hL_val y hty; omega
      · simp only [htx, hty, ↓reduceIte, reduceCtorEq] at heq
        have := hL_val x htx; have := hS_val y hty; omega
      · simp only [htx, hty, ↓reduceIte] at heq
        exact hInj x y hx hy (by omega)
  · rcases hObs p hp with ⟨hne, hnn, hSS, hLL, hL1, hS2⟩
    refine ⟨hne, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      have hp1u : p.1 ≠ u := fun h => by subst h; simp [finSet] at h1
      have hp2u : p.2 ≠ u := fun h => by subst h; simp [finSet] at h2
      simp only [finSet, hp1u, hp2u, ↓reduceIte] at h1 h2
      exact hnn ⟨h1, h2⟩
    · intro h1 h2
      have hp1u : p.1 ≠ u := fun h => by subst h; simp [finSet] at h1
      have hp2u : p.2 ≠ u := fun h => by subst h; simp [finSet] at h2
      simp only [finSet, hp1u, hp2u, ↓reduceIte] at h1 h2
      simp only [hp1u, hp2u, h1, h2, reduceCtorEq, ↓reduceIte]
      exact hSS h1 h2
    · intro h1 h2
      by_cases hp2u : p.2 = u
      · have hp1u : p.1 ≠ u := fun h => hne (h.trans hp2u.symm)
        subst hp2u
        simp only [finSet, hp1u, ↓reduceIte] at h1
        rcases hL1 with hneL | h2L
        · exact absurd h1 hneL
        · rw [hu] at h2L; cases h2L
      · by_cases hp1u : p.1 = u
        · subst hp1u
          simp only [finSet, hp2u, ↓reduceIte] at h2
          simp only [hp2u, h2, ↓reduceIte]
          have := hL_val p.2 h2; omega
        · simp only [finSet, hp1u, hp2u, ↓reduceIte] at h1 h2
          simp only [hp1u, hp2u, h1, h2, ↓reduceIte]
          have := hLL h1 h2; omega
    · by_cases hp1u : p.1 = u
      · have hp2u : p.2 ≠ u := fun h => hne (hp1u.trans h.symm)
        subst hp1u
        cases ht2 : st.tag p.2 with
        | S => rcases hS2 with h2nS | h1S
               · exact absurd ht2 h2nS
               · rw [hu] at h1S; cases h1S
        | N => exact absurd ⟨hu, ht2⟩ hnn
        | L => right; simp [finSet, hp2u, ht2]
      · by_cases hp2u : p.2 = u
        · subst hp2u; right; simp [finSet]
        · simp only [finSet, hp1u, hp2u, ↓reduceIte]; exact hL1
    · by_cases hp2u : p.2 = u
      · subst hp2u; left; simp [finSet]
      · by_cases hp1u : p.1 = u
        · subst hp1u
          rcases hS2 with h2nS | h1S
          · left; simp [finSet, hp2u, h2nS]
          · rw [hu] at h1S; cases h1S
        · simp only [finSet, hp1u, hp2u, ↓reduceIte]; exact hS2

/-- Initial selection adversary state: all indices in `N`, empty observations. -/
def selAdvInit (n : ℕ) : SelAdvState n where
  tag := fun _ => .N
  val := fun _ => 0
  obs := []
  slPairs := []

/-- `selAdvInit n` satisfies `SelAdvValid s l`. -/
theorem selAdvInit_valid (n s l : ℕ) : SelAdvValid s l (selAdvInit n) := by
  have hS : selCount (selAdvInit n).tag .S = 0 := by simp [selCount, selAdvInit]
  have hL : selCount (selAdvInit n).tag .L = 0 := by simp [selCount, selAdvInit]
  refine ⟨by omega, by omega, by simp [selAdvInit], by simp [selAdvInit],
    by simp [selAdvInit], by simp [selAdvInit], by simp [selAdvInit],
    by simp [selAdvInit],
    by rw [hS, hL]; simp [selAdvInit],
    fun h => by rw [hS, hL] at h; rcases h with h | h <;> simp [selAdvInit] <;> omega⟩

/-- One step of the BFPRT selection adversary on query `i < j`, preserving `SelAdvValid s l`
and adding at most `1` edge to `obs`. -/
theorem selAdv_step {n s l : ℕ} (hsum : s + l + 1 = n)
    (st : SelAdvState n) (hval : SelAdvValid s l st) (i j : Fin n) :
    ∃ (ans : Bool) (st' : SelAdvState n),
      SelAdvValid s l st' ∧
      st'.obs.length ≤ st.obs.length + 1 ∧
      (∀ p ∈ st.obs, p ∈ st'.obs) ∧
      (i = j → ans = false) ∧
      (i ≠ j → (ans = true → (i, j) ∈ st'.obs) ∧ (ans = false → (j, i) ∈ st'.obs)) := by
  rcases hval with ⟨hS_le, hL_le, hS_val, hL_val, hInj, hObs, hSL_mem, hSL_nd, hSL_lt, hSL_full⟩
  by_cases hij : i = j
  · exact ⟨false, st, ⟨hS_le, hL_le, hS_val, hL_val, hInj, hObs, hSL_mem, hSL_nd,
      hSL_lt, hSL_full⟩, by omega, fun _ hp => hp, fun _ => rfl, fun h => absurd hij h⟩
  have hKeep : ∀ (a b : Fin n), a ≠ b → ¬ (st.tag a = .N ∧ st.tag b = .N) →
      (st.tag a = .S → st.tag b = .S → st.val a < st.val b) →
      (st.tag a = .L → st.tag b = .L → st.val a < st.val b) →
      (st.tag a ≠ .L ∨ st.tag b = .L) →
      (st.tag b ≠ .S ∨ st.tag a = .S) →
      let st' : SelAdvState n := ⟨st.tag, st.val, (a, b) :: st.obs, st.slPairs⟩
      SelAdvValid s l st' ∧ st'.obs.length ≤ st.obs.length + 1 ∧
      (∀ p ∈ st.obs, p ∈ st'.obs) ∧ (a, b) ∈ st'.obs := by
    intro a b hab hnn hSS hLL hL1 hS2
    refine ⟨⟨hS_le, hL_le, hS_val, hL_val, hInj, ?_, ?_, hSL_nd, hSL_lt, hSL_full⟩,
      by simp, fun _ hp => List.mem_cons_of_mem _ hp, by simp⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨hab, hnn, hSS, hLL, hL1, hS2⟩
      · exact hObs p hp
    · intro p hp
      rcases hSL_mem p hp with ⟨hm, h1, h2⟩
      exact ⟨List.mem_cons_of_mem _ hm, h1, h2⟩
  cases hti : st.tag i <;> cases htj : st.tag j
  · -- `(S, S)`
    have hne : st.val i ≠ st.val j := fun h => hij (hInj i j (by simp [hti]) (by simp [htj]) h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hKeep i j hij (by simp [hti]) (fun _ _ => hlt) (by simp [hti]) (by simp [hti])
        (by simp [hti]) with ⟨hv', hl', ho', hmem⟩
      exact ⟨true, _, hv', hl', ho', fun h => absurd h hij,
        fun _ => ⟨fun _ => hmem, fun h => by cases h⟩⟩
    · rcases hKeep j i (Ne.symm hij) (by simp [htj]) (fun _ _ => hgt) (by simp [htj])
        (by simp [htj]) (by simp [htj]) with ⟨hv', hl', ho', hmem⟩
      exact ⟨false, _, hv', hl', ho', fun h => absurd h hij,
        fun _ => ⟨(fun h => by cases h), fun _ => hmem⟩⟩
  · -- `(S, N)`: `i < j`
    rcases hKeep i j hij (by simp [hti]) (by simp [htj]) (by simp [hti]) (by simp [hti])
      (by simp [hti]) with ⟨hv', hl', ho', hmem⟩
    exact ⟨true, _, hv', hl', ho', fun h => absurd h hij,
      fun _ => ⟨fun _ => hmem, (fun h => by cases h)⟩⟩
  · -- `(S, L)`: `i < j`
    rcases hKeep i j hij (by simp [hti]) (by simp [htj]) (by simp [hti]) (by simp [hti])
      (by simp [hti]) with ⟨hv', hl', ho', hmem⟩
    exact ⟨true, _, hv', hl', ho', fun h => absurd h hij,
      fun _ => ⟨fun _ => hmem, (fun h => by cases h)⟩⟩
  · -- `(N, S)`: `j < i`
    rcases hKeep j i (Ne.symm hij) (by simp [htj]) (by simp [hti]) (by simp [htj])
      (by simp [htj]) (by simp [htj]) with ⟨hv', hl', ho', hmem⟩
    exact ⟨false, _, hv', hl', ho', fun h => absurd h hij,
      fun _ => ⟨(fun h => by cases h), fun _ => hmem⟩⟩
  · -- `(N, N)` with `i ≠ j`
    by_cases hS_lt : selCount st.tag .S < s
    · by_cases hL_lt : selCount st.tag .L < l
      · -- Case 1a: `pushToS` on `i`, then `pushToL` on `j`, then add `(i, j)` to `obs` and `slPairs`!
        let st1 := pushToS st i
        have hc1 := pushToS_core st i hti hS_val hL_val hInj hObs
        have hst1_j : st1.tag j = .N := by simp [st1, pushToS, finSet, Ne.symm hij, htj]
        let st2 := pushToL st1 j
        have hc2 := pushToL_core st1 j hst1_j hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2
        let st' : SelAdvState n := ⟨st2.tag, st2.val, (i, j) :: st.obs, (i, j) :: st.slPairs⟩
        have hcnt1 := selCount_finSet_of_N st.tag i .S hti (by decide)
        have hcnt2 := selCount_finSet_of_N st1.tag j .L hst1_j (by decide)
        have hS_eq : selCount st2.tag .S = selCount st.tag .S + 1 := by
          change selCount (finSet st1.tag j .L) .S = _
          rw [hcnt2.2 .S (by decide) (by decide)]; exact hcnt1.1
        have hL_eq : selCount st2.tag .L = selCount st.tag .L + 1 := by
          change selCount (finSet st1.tag j .L) .L = _
          rw [hcnt2.1]
          change selCount (finSet st.tag i .S) .L + 1 = _
          rw [hcnt1.2 .L (by decide) (by decide)]
        have hi_not_sl : i ∉ st.slPairs.map Prod.fst := by
          intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨p, hp, rfl⟩
          have := (hSL_mem p hp).2.1; rw [hti] at this; cases this
        have hSL_prev := hSL_lt hS_lt hL_lt
        have hst2_i : st2.tag i = .S := by simp [st2, st1, pushToL, pushToS, finSet, hij]
        have hst2_j : st2.tag j = .L := by simp [st2, pushToL, finSet]
        have hval' : SelAdvValid s l st' := by
          refine ⟨(by change selCount st2.tag .S ≤ s; omega),
            (by change selCount st2.tag .L ≤ l; omega),
            hc2.1, hc2.2.1, hc2.2.2.1, ?_, ?_,
            List.nodup_cons.mpr ⟨hi_not_sl, hSL_nd⟩,
            (fun h1 h2 => by
              change selCount st2.tag .S < s at h1
              change selCount st2.tag .L < l at h2
              change ((i, j) :: st.slPairs).length = selCount st2.tag .S ∧
                selCount st2.tag .S = selCount st2.tag .L
              simp only [List.length_cons]; omega),
            (fun h => by
              change selCount st2.tag .S = s ∨ selCount st2.tag .L = l at h
              change min s l ≤ ((i, j) :: st.slPairs).length
              simp only [List.length_cons]; omega)⟩
          · intro p hp
            simp only [st', List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact ⟨hij, by simp [st', hst2_i], by simp [st', hst2_j], by simp [st', hst2_i],
                Or.inr hst2_j, Or.inr hst2_i⟩
            · exact hc2.2.2.2 p hp
          · intro p hp
            simp only [st', List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact ⟨by simp [st'], hst2_i, hst2_j⟩
            · rcases hSL_mem p hp with ⟨hm, h1, h2⟩
              have hp1i : p.1 ≠ i := fun h => by rw [h, hti] at h1; cases h1
              have hp1j : p.1 ≠ j := fun h => by rw [h, htj] at h1; cases h1
              have hp2i : p.2 ≠ i := fun h => by rw [h, hti] at h2; cases h2
              have hp2j : p.2 ≠ j := fun h => by rw [h, htj] at h2; cases h2
              exact ⟨List.mem_cons_of_mem _ hm,
                by simp [st', st2, st1, pushToL, pushToS, finSet, hp1i, hp1j, h1],
                by simp [st', st2, st1, pushToL, pushToS, finSet, hp2i, hp2j, h2]⟩
        exact ⟨true, st', hval', by simp [st'], fun _ hp => List.mem_cons_of_mem _ hp,
          fun h => absurd h hij, fun _ => ⟨fun _ => by simp [st'], (fun h => by cases h)⟩⟩
      · -- Case 1c: `L` is full (`selCount L = l`), `S` has room (`selCount S < s`): put `i` in `S`, keep `j` in `N`!
        have hL_eq : selCount st.tag .L = l := by omega
        let st1 := pushToS st i
        have hc1 := pushToS_core st i hti hS_val hL_val hInj hObs
        let st' : SelAdvState n := ⟨st1.tag, st1.val, (i, j) :: st.obs, st.slPairs⟩
        have hcnt1 := selCount_finSet_of_N st.tag i .S hti (by decide)
        have hst1_i : st1.tag i = .S := by simp [st1, pushToS, finSet]
        have hst1_j : st1.tag j = .N := by simp [st1, pushToS, finSet, Ne.symm hij, htj]
        have hSL_ge : min s l ≤ st.slPairs.length := hSL_full (Or.inr hL_eq)
        have hval' : SelAdvValid s l st' := by
          refine ⟨(by change selCount st1.tag .S ≤ s
                      rw [show selCount st1.tag .S = _ from hcnt1.1]; omega),
            (by change selCount st1.tag .L ≤ l
                rw [show selCount st1.tag .L = selCount st.tag .L from
                  hcnt1.2 .L (by decide) (by decide)]; omega),
            hc1.1, hc1.2.1, hc1.2.2.1, ?_, ?_, hSL_nd,
            (fun _ hL' => by
              change selCount st1.tag .L < l at hL'
              rw [show selCount st1.tag .L = selCount st.tag .L from
                hcnt1.2 .L (by decide) (by decide)] at hL'; omega),
            fun _ => hSL_ge⟩
          · intro p hp
            simp only [st', List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact ⟨hij, by simp [st', hst1_i], by simp [st', hst1_j], by simp [st', hst1_i],
                Or.inl (by simp [st', hst1_i]), Or.inr hst1_i⟩
            · exact hc1.2.2.2 p hp
          · intro p hp
            rcases hSL_mem p hp with ⟨hm, h1, h2⟩
            have hp1i : p.1 ≠ i := fun h => by rw [h, hti] at h1; cases h1
            have hp2i : p.2 ≠ i := fun h => by rw [h, hti] at h2; cases h2
            exact ⟨List.mem_cons_of_mem _ hm,
              by simp [st', st1, pushToS, finSet, hp1i, h1],
              by simp [st', st1, pushToS, finSet, hp2i, h2]⟩
        exact ⟨true, st', hval', by simp [st'], fun _ hp => List.mem_cons_of_mem _ hp,
          fun h => absurd h hij, fun _ => ⟨fun _ => by simp [st'], (fun h => by cases h)⟩⟩
    · -- `S` is full (`selCount S = s`)!
      have hS_eq : selCount st.tag .S = s := by omega
      by_cases hL_lt : selCount st.tag .L < l
      · -- Case 1b: `S` full, `L` has room: put `j` in `L`, keep `i` in `N`!
        let st1 := pushToL st j
        have hc1 := pushToL_core st j htj hS_val hL_val hInj hObs
        let st' : SelAdvState n := ⟨st1.tag, st1.val, (i, j) :: st.obs, st.slPairs⟩
        have hcnt1 := selCount_finSet_of_N st.tag j .L htj (by decide)
        have hst1_i : st1.tag i = .N := by simp [st1, pushToL, finSet, hij, hti]
        have hst1_j : st1.tag j = .L := by simp [st1, pushToL, finSet]
        have hSL_ge : min s l ≤ st.slPairs.length := hSL_full (Or.inl hS_eq)
        have hval' : SelAdvValid s l st' := by
          refine ⟨(by change selCount st1.tag .S ≤ s
                      rw [show selCount st1.tag .S = selCount st.tag .S from
                        hcnt1.2 .S (by decide) (by decide)]; omega),
            (by change selCount st1.tag .L ≤ l
                rw [show selCount st1.tag .L = _ from hcnt1.1]; omega),
            hc1.1, hc1.2.1, hc1.2.2.1, ?_, ?_, hSL_nd,
            (fun hS' _ => by
              change selCount st1.tag .S < s at hS'
              rw [show selCount st1.tag .S = selCount st.tag .S from
                hcnt1.2 .S (by decide) (by decide)] at hS'; omega),
            fun _ => hSL_ge⟩
          · intro p hp
            simp only [st', List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact ⟨hij, by simp [st', hst1_j], by simp [st', hst1_i], by simp [st', hst1_i],
                Or.inr hst1_j, Or.inl (by simp [st', hst1_j])⟩
            · exact hc1.2.2.2 p hp
          · intro p hp
            rcases hSL_mem p hp with ⟨hm, h1, h2⟩
            have hp1j : p.1 ≠ j := fun h => by rw [h, htj] at h1; cases h1
            have hp2j : p.2 ≠ j := fun h => by rw [h, htj] at h2; cases h2
            exact ⟨List.mem_cons_of_mem _ hm,
              by simp [st', st1, pushToL, finSet, hp1j, h1],
              by simp [st', st1, pushToL, finSet, hp2j, h2]⟩
        exact ⟨true, st', hval', by simp [st'], fun _ hp => List.mem_cons_of_mem _ hp,
          fun h => absurd h hij, fun _ => ⟨fun _ => by simp [st'], (fun h => by cases h)⟩⟩
      · -- Case 1d: BOTH `S` and `L` are full -> `|N| = 1`, contradicting `i ≠ j` in `N`!
        exfalso
        have hL_eq : selCount st.tag .L = l := by omega
        have hdisj1 : Disjoint (Finset.univ.filter (fun x : Fin n => st.tag x = .S))
            (Finset.univ.filter (fun x : Fin n => st.tag x = .L)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          rw [hx1] at hx2; cases hx2
        have hdisj2 : Disjoint ((Finset.univ.filter (fun x : Fin n => st.tag x = .S)) ∪
            (Finset.univ.filter (fun x : Fin n => st.tag x = .L))) {i, j} := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx2 with rfl | rfl <;> rcases hx1 with h | h <;>
            first | (rw [hti] at h; cases h) | (rw [htj] at h; cases h)
        have hcard := Finset.card_le_univ
          (((Finset.univ.filter (fun x : Fin n => st.tag x = .S)) ∪
            (Finset.univ.filter (fun x : Fin n => st.tag x = .L))) ∪ {i, j})
        rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
          Finset.card_pair hij, Fintype.card_fin] at hcard
        unfold selCount at hS_eq hL_eq
        omega
  · -- `(N, L)`: `i < j`
    rcases hKeep i j hij (by simp [htj]) (by simp [hti]) (by simp [hti]) (by simp [htj])
      (by simp [htj]) with ⟨hv', hl', ho', hmem⟩
    exact ⟨true, _, hv', hl', ho', fun h => absurd h hij,
      fun _ => ⟨fun _ => hmem, (fun h => by cases h)⟩⟩
  · -- `(L, S)`: `j < i`
    rcases hKeep j i (Ne.symm hij) (by simp [htj]) (by simp [hti]) (by simp [htj]) (by simp [htj])
      (by simp [htj]) with ⟨hv', hl', ho', hmem⟩
    exact ⟨false, _, hv', hl', ho', fun h => absurd h hij,
      fun _ => ⟨(fun h => by cases h), fun _ => hmem⟩⟩
  · -- `(L, N)`: `j < i`
    rcases hKeep j i (Ne.symm hij) (by simp [hti]) (by simp [hti]) (by simp [htj]) (by simp [hti])
      (by simp [hti]) with ⟨hv', hl', ho', hmem⟩
    exact ⟨false, _, hv', hl', ho', fun h => absurd h hij,
      fun _ => ⟨(fun h => by cases h), fun _ => hmem⟩⟩
  · -- `(L, L)`
    have hne : st.val i ≠ st.val j := fun h => hij (hInj i j (by simp [hti]) (by simp [htj]) h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hKeep i j hij (by simp [hti]) (by simp [hti]) (fun _ _ => hlt) (by simp [htj])
        (by simp [htj]) with ⟨hv', hl', ho', hmem⟩
      exact ⟨true, _, hv', hl', ho', fun h => absurd h hij,
        fun _ => ⟨fun _ => hmem, (fun h => by cases h)⟩⟩
    · rcases hKeep j i (Ne.symm hij) (by simp [htj]) (by simp [htj]) (fun _ _ => hgt)
        (by simp [hti]) (by simp [hti]) with ⟨hv', hl', ho', hmem⟩
      exact ⟨false, _, hv', hl', ho', fun h => absurd h hij,
        fun _ => ⟨(fun h => by cases h), fun _ => hmem⟩⟩

/-- One directed reachability expansion step along edge list `es` on `Fin n`. -/
def dirStep {n : ℕ} (es : List (Fin n × Fin n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ (es.filter (fun e => decide (e.1 ∈ S))).foldl (fun acc e => insert e.2 acc) ∅

/-- Directed reachability from `m` in at most `t` steps along `es`. -/
def dirReach {n : ℕ} (es : List (Fin n × Fin n)) (m : Fin n) : ℕ → Finset (Fin n)
  | 0 => {m}
  | t + 1 => dirStep es (dirReach es m t)

/-- Monotonicity, closure, and incoming-edge properties of `dirReach`. -/
theorem dirReach_spec {n : ℕ} (es : List (Fin n × Fin n)) (m : Fin n) :
    let R := dirReach es m n
    m ∈ R ∧
    (∀ e ∈ es, e.1 ∈ R → e.2 ∈ R) ∧
    (∀ x ∈ R, x = m ∨ ∃ e ∈ es, e.2 = x) := by
  have hfold_mem : ∀ (l : List (Fin n × Fin n)) (acc : Finset (Fin n)) (x : Fin n),
      x ∈ l.foldl (fun a e => insert e.2 a) acc ↔ x ∈ acc ∨ ∃ e ∈ l, e.2 = x := by
    intro l
    induction l with
    | nil => intro acc x; simp
    | cons e l ih =>
        intro acc x
        simp only [List.foldl_cons, ih, Finset.mem_insert, List.mem_cons]
        constructor
        · rintro ((rfl | hacc) | ⟨e', he', rfl⟩)
          · exact Or.inr ⟨e, Or.inl rfl, rfl⟩
          · exact Or.inl hacc
          · exact Or.inr ⟨e', Or.inr he', rfl⟩
        · rintro (hacc | ⟨e', rfl | he', rfl⟩)
          · exact Or.inl (Or.inr hacc)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨e', he', rfl⟩
  have hstep_mem : ∀ (S : Finset (Fin n)) (x : Fin n),
      x ∈ dirStep es S ↔ x ∈ S ∨ ∃ e ∈ es, e.1 ∈ S ∧ e.2 = x := by
    intro S x
    simp only [dirStep, Finset.mem_union, hfold_mem, Finset.notMem_empty, false_or,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨e, ⟨he, h1⟩, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, he, h1, h2⟩
    · rintro (h | ⟨e, he, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, ⟨he, h1⟩, h2⟩
  have hmono : ∀ t, dirReach es m t ⊆ dirReach es m (t + 1) := fun t x hx =>
    (hstep_mem _ _).mpr (Or.inl hx)
  have hm_mem : ∀ t, m ∈ dirReach es m t := by
    intro t
    induction t with
    | zero => simp [dirReach]
    | succ t ih => exact hmono t ih
  have hincoming : ∀ t x, x ∈ dirReach es m t → x = m ∨ ∃ e ∈ es, e.2 = x := by
    intro t
    induction t with
    | zero => intro x hx; simp [dirReach] at hx; exact Or.inl hx
    | succ t ih =>
        intro x hx
        rcases (hstep_mem _ _).mp hx with h | ⟨e, he, _, rfl⟩
        · exact ih x h
        · exact Or.inr ⟨e, he, rfl⟩
  have hfix : ∃ t ≤ n, dirReach es m (t + 1) = dirReach es m t := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ t ≤ n, t + 1 ≤ (dirReach es m t).card := by
      intro t ht
      induction t with
      | zero => simp [dirReach]
      | succ t ih =>
          have hsub := hmono t
          have hne : dirReach es m (t + 1) ≠ dirReach es m t := hno t (by omega)
          have hssub : dirReach es m t ⊂ dirReach es m (t + 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩
          have hlt := Finset.card_lt_card hssub
          have := ih (by omega)
          omega
    have hcn := hgrow n le_rfl
    have hle := Finset.card_le_univ (dirReach es m n)
    rw [Fintype.card_fin] at hle
    omega
  have hconst : ∀ t k, dirReach es m (t + 1) = dirReach es m t →
      dirReach es m (t + k) = dirReach es m t := by
    intro t k hEq
    induction k with
    | zero => rfl
    | succ k ih =>
        calc dirReach es m (t + (k + 1)) = dirStep es (dirReach es m (t + k)) := rfl
          _ = dirStep es (dirReach es m t) := by rw [ih]
          _ = dirReach es m t := hEq
  rcases hfix with ⟨t₀, ht₀, hEq⟩
  have hRn : dirReach es m n = dirReach es m t₀ :=
    (congrArg (dirReach es m) (by omega : n = t₀ + (n - t₀))).trans (hconst t₀ (n - t₀) hEq)
  have hRn1 : dirStep es (dirReach es m n) = dirReach es m n := by
    rw [hRn]; exact hEq
  refine ⟨hm_mem n, fun e he h1 => ?_, hincoming n⟩
  rw [← hRn1, hstep_mem]
  exact Or.inr ⟨e, he, h1, rfl⟩

/-- **Exact BFPRT `k`-th Order Statistic Adversary Lower Bound (`selection_adversary_lb`):**
For every `n ≥ 1`, every `k < n`, and every comparison tree `T : CompTree n` satisfying
`SelectsKthOnIntInj T k hk` (in particular every `SelectsKth T k hk` tree):
`n - 1 + min k (n - 1 - k) ≤ T.depth`.
This matches the exact minimum/maximum bound (`n - 1` at `k = 0` and `k = n - 1`), the exact
median-of-3 bound (`3`), the exact lower-median-of-4 bound (`4`), the exact median-of-5 bound
(`6`), and implies `(3 * n) / 2 - 2 ≤ T.depth` for every median! -/
theorem selection_adversary_lb (n k : ℕ) (hk : k < n) (T : CompTree n)
    (hsel : SelectsKthOnIntInj T k hk) :
    n - 1 + min k (n - 1 - k) ≤ T.depth := by
  set s := k
  set l := n - 1 - k
  have hsum : s + l + 1 = n := by omega
  have hwalk : ∀ (T' : CompTree n) (st : SelAdvState n), SelAdvValid s l st →
      ∃ (out : Fin n) (st_f : SelAdvState n),
        SelAdvValid s l st_f ∧
        st_f.obs.length ≤ st.obs.length + T'.depth ∧
        (∀ p ∈ st.obs, p ∈ st_f.obs) ∧
        (∀ v : Fin n → ℤ, (∀ p ∈ st_f.obs, v p.1 < v p.2) → T'.eval v = out) := by
    intro T'
    induction T' with
    | leaf out =>
        intro st hval
        exact ⟨out, st, hval, by simp [DecisionTree.depth], fun _ hp => hp, fun _ _ => rfl⟩
    | node i j lt ge ihlt ihge =>
        intro st hval
        rcases selAdv_step hsum st hval i j with
          ⟨ans, st1, hval1, hlen1, hobs1, heq_ans, hne_ans⟩
        cases hans : ans
        · rcases ihge st1 hval1 with ⟨out, st_f, hvalf, hlenf, hobsf, heval⟩
          refine ⟨out, st_f, hvalf, by simp only [DecisionTree.depth]; omega,
            fun p hp => hobsf p (hobs1 p hp), fun v hv => ?_⟩
          simp only [DecisionTree.eval]
          have hnot : ¬ (v i < v j) := by
            by_cases hij : i = j
            · subst hij; exact lt_irrefl _
            · exact not_lt.mpr (le_of_lt (hv (j, i) (hobsf _ ((hne_ans hij).2 hans))))
          simp only [hnot, ↓reduceIte]
          exact heval v hv
        · rcases ihlt st1 hval1 with ⟨out, st_f, hvalf, hlenf, hobsf, heval⟩
          refine ⟨out, st_f, hvalf, by simp only [DecisionTree.depth]; omega,
            fun p hp => hobsf p (hobs1 p hp), fun v hv => ?_⟩
          simp only [DecisionTree.eval]
          have hij : i ≠ j := fun h => by have := heq_ans h; rw [hans] at this; cases this
          have hlt : v i < v j := hv (i, j) (hobsf _ ((hne_ans hij).1 hans))
          simp only [hlt, ↓reduceIte]
          exact heval v hv
  rcases hwalk T (selAdvInit n) (selAdvInit_valid n s l) with
    ⟨out, st_f, ⟨hS_le, hL_le, hS_val, hL_val, hInj, hObs, hSL_mem, hSL_nd, _, hSL_full⟩,
      hlen_obs, _, heval⟩
  simp only [selAdvInit, List.length_nil, zero_add] at hlen_obs
  -- Uniform strict upper bound `B` on `|st_f.val x|` over all `x : Fin n`
  let B : ℤ := (∑ x : Fin n, Int.natAbs (st_f.val x) : ℕ) + (n : ℤ) + 10
  have hB_pos : 0 < B := by dsimp only [B]; omega
  have hB_bound : ∀ x : Fin n, -B < st_f.val x ∧ st_f.val x < B := by
    intro x
    have hle : Int.natAbs (st_f.val x) ≤ ∑ y : Fin n, Int.natAbs (st_f.val y) :=
      Finset.single_le_sum (f := fun y : Fin n => Int.natAbs (st_f.val y))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    dsimp only [B]; omega
  -- Helper: any injective assignment placing `S` below `N` below `L` and agreeing with `st_f.val`
  -- on `S` and `L` satisfies all `st_f.obs`!
  -- Specifically, shift `S` by `-B` (`(-2B, -B)`), place `N` in `[0, n)`, shift `L` by `+B` (`(B, 2B)`).
  -- Step A: Show `|N| = 1`, `N = {out}`, `|S| = s`, `|L| = l`!
  let Sset := Finset.univ.filter (fun x : Fin n => st_f.tag x = .S)
  let Nset := Finset.univ.filter (fun x : Fin n => st_f.tag x = .N)
  let Lset := Finset.univ.filter (fun x : Fin n => st_f.tag x = .L)
  have hS_card_le : Sset.card ≤ s := hS_le
  have hL_card_le : Lset.card ≤ l := hL_le
  have hpart_card : Sset.card + Nset.card + Lset.card = n := by
    have hd1 : Disjoint Sset Nset := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Sset, Nset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases h2
    have hd2 : Disjoint (Sset ∪ Nset) Lset := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Sset, Nset, Lset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      rcases h1 with h | h <;> rw [h] at h2 <;> cases h2
    have huniv : (Sset ∪ Nset) ∪ Lset = Finset.univ := by
      ext x; simp only [Sset, Nset, Lset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      cases st_f.tag x <;> simp
    have hc := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_fin] at hc
    exact hc
  have hN_card_ge : 1 ≤ Nset.card := by
    unfold selCount at hS_le hL_le; omega
  -- Prove that EVERY `x ∈ Nset` satisfies `x = out` (so `Nset = {out}`, `|Nset| = 1`)!
  have hN_singleton : ∀ x ∈ Nset, x = out := by
    intro x hx
    by_contra hxne
    -- Since `x ∈ Nset` and `x ≠ out`:
    -- If `out ∉ Nset`, ANY assignment of `Nset` in `[0, n)` gives `out` rank `< s` (if `out ∈ S`)
    -- or `> s` (if `out ∈ L`), contradiction!
    -- If `out ∈ Nset`, we can put `out` at the VERY TOP of `Nset` (giving rank `|S| + |N| - 1`)
    -- or VERY BOTTOM of `Nset` (giving rank `|S|`), and since `|N| ≥ 2`, `|S| < |S| + |N| - 1`,
    -- so at least one of those two ranks `≠ s = k`!
    -- Even cleaner: build two vectors `vLo` (putting `out` smallest in `Nset`) and `vHi`
    -- (putting `out` largest in `Nset`)!
    let vLo : Fin n → ℤ := fun z =>
      match st_f.tag z with
      | .S => st_f.val z - B
      | .N => if z = out then 0 else (z.val : ℤ) + 1
      | .L => st_f.val z + B
    let vHi : Fin n → ℤ := fun z =>
      match st_f.tag z with
      | .S => st_f.val z - B
      | .N => if z = out then (n : ℤ) + 2 else (z.val : ℤ) + 1
      | .L => st_f.val z + B
    have hv_ok : ∀ (v : Fin n → ℤ) (hvS : ∀ z, st_f.tag z = .S → v z = st_f.val z - B)
        (hvL : ∀ z, st_f.tag z = .L → v z = st_f.val z + B)
        (hvN : ∀ z, st_f.tag z = .N → 0 ≤ v z ∧ v z < B)
        (hvN_inj : ∀ a b, st_f.tag a = .N → st_f.tag b = .N → v a = v b → a = b),
        Function.Injective v ∧ (∀ p ∈ st_f.obs, v p.1 < v p.2) := by
      intro v hvS hvL hvN hvN_inj
      constructor
      · intro a b hab
        cases hta : st_f.tag a <;> cases htb : st_f.tag b
        · rw [hvS a hta, hvS b htb] at hab
          exact hInj a b (by simp [hta]) (by simp [htb]) (by omega)
        · rw [hvS a hta] at hab; have := hS_val a hta; have := hvN b htb; omega
        · rw [hvS a hta, hvL b htb] at hab; have := hS_val a hta; have := hL_val b htb; omega
        · rw [hvS b htb] at hab; have := hS_val b htb; have := hvN a hta; omega
        · exact hvN_inj a b hta htb hab
        · rw [hvL b htb] at hab; have := hL_val b htb; have := hvN a hta; omega
        · rw [hvL a hta, hvS b htb] at hab; have := hL_val a hta; have := hS_val b htb; omega
        · rw [hvL a hta] at hab; have := hL_val a hta; have := hvN b htb; omega
        · rw [hvL a hta, hvL b htb] at hab
          exact hInj a b (by simp [hta]) (by simp [htb]) (by omega)
      · intro p hp
        rcases hObs p hp with ⟨_, hnn, hSS, hLL, hL1, hS2⟩
        cases ht1 : st_f.tag p.1 <;> cases ht2 : st_f.tag p.2
        · rw [hvS p.1 ht1, hvS p.2 ht2]; have := hSS ht1 ht2; omega
        · rw [hvS p.1 ht1]; have := hS_val p.1 ht1; have := hvN p.2 ht2; omega
        · rw [hvS p.1 ht1, hvL p.2 ht2]; have := hS_val p.1 ht1; have := hL_val p.2 ht2; omega
        · rcases hS2 with h | h
          · exact absurd ht2 h
          · rw [ht1] at h; cases h
        · exact absurd ⟨ht1, ht2⟩ hnn
        · rw [hvL p.2 ht2]; have := hL_val p.2 ht2; have := hvN p.1 ht1; omega
        · rcases hL1 with h | h
          · exact absurd ht1 h
          · rw [ht2] at h; cases h
        · rcases hL1 with h | h
          · exact absurd ht1 h
          · rw [ht2] at h; cases h
        · rw [hvL p.1 ht1, hvL p.2 ht2]; have := hLL ht1 ht2; omega
    have hvLo_ok := hv_ok vLo
      (fun z hz => by simp [vLo, hz]) (fun z hz => by simp [vLo, hz])
      (fun z hz => by simp only [vLo, hz]; split_ifs <;> dsimp only [B] <;> omega)
      (fun a b ha hb heq => by
        simp only [vLo, ha, hb] at heq; split_ifs at heq with h1 h2 h2
        · exact h1.trans h2.symm
        · omega
        · omega
        · exact Fin.ext (by omega))
    have hvHi_ok := hv_ok vHi
      (fun z hz => by simp [vHi, hz]) (fun z hz => by simp [vHi, hz])
      (fun z hz => by simp only [vHi, hz]; split_ifs <;> dsimp only [B] <;> omega)
      (fun a b ha hb heq => by
        simp only [vHi, ha, hb] at heq; split_ifs at heq with h1 h2 h2
        · exact h1.trans h2.symm
        · omega
        · omega
        · exact Fin.ext (by omega))
    have hrankLo := (ofFn_sortedList_getElem_iff_card_lt hvLo_ok.1 hk out).mp
      (heval vLo hvLo_ok.2 ▸ (hsel vLo hvLo_ok.1).symm)
    have hrankHi := (ofFn_sortedList_getElem_iff_card_lt hvHi_ok.1 hk out).mp
      (heval vHi hvHi_ok.2 ▸ (hsel vHi hvHi_ok.1).symm)
    cases hto : st_f.tag out with
    | S =>
        -- Every `y < vLo out` must be in `Sset` and `≠ out`, so `< |Sset| ≤ s = k`!
        have hsub : Finset.univ.filter (fun j : Fin n => vLo j < vLo out) ⊆ Sset.erase out := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine Finset.mem_erase.mpr ⟨fun h => by subst h; omega, ?_⟩
          simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
          cases htj : st_f.tag j with
          | S => rfl
          | N => simp only [vLo, htj, hto] at hj; have := hS_val out hto; split_ifs at hj <;> omega
          | L => simp only [vLo, htj, hto] at hj; have := hS_val out hto; have := hL_val j htj; omega
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (by simp [Sset, hto])] at hle
        have hSpos : 0 < Sset.card := Finset.card_pos.mpr ⟨out, by simp [Sset, hto]⟩
        omega
    | L =>
        -- Every element of `Sset ∪ Nset` is `< vLo out`, so `|S| + |N| ≤ k = s`,
        -- contradicting `|S| + |N| = n - |L| ≥ s + 1`.
        have hsub : Sset ∪ Nset ⊆ Finset.univ.filter (fun j : Fin n => vLo j < vLo out) := by
          intro j hj
          simp only [Sset, Nset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and] at hj ⊢
          rcases hj with htj | htj
          · simp only [vLo, htj, hto]; have := hS_val j htj; have := hL_val out hto; omega
          · simp only [vLo, htj, hto]; have := hL_val out hto
            split_ifs <;> dsimp only [B] <;> omega
        have hle := Finset.card_le_card hsub
        have hd1 : Disjoint Sset Nset := by
          rw [Finset.disjoint_left]; intro z h1 h2
          simp only [Sset, Nset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rw [h1] at h2; cases h2
        rw [Finset.card_union_of_disjoint hd1] at hle
        omega
    | N =>
        -- `vLo` gives `out` strictly `Sset` below it (`card = |Sset|`), while `vHi` gives `out`
        -- strictly `Sset ∪ {x}` below it (`card ≥ |Sset| + 1`), contradicting both `= k`!
        have hsubLo : Finset.univ.filter (fun j : Fin n => vLo j < vLo out) ⊆ Sset := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sset] at hj ⊢
          cases htj : st_f.tag j with
          | S => rfl
          | N => simp only [vLo, htj, hto, ↓reduceIte] at hj; split_ifs at hj <;> omega
          | L => simp only [vLo, htj, hto, ↓reduceIte] at hj; have := hL_val j htj; omega
        have hsubHi : insert x Sset ⊆ Finset.univ.filter (fun j : Fin n => vHi j < vHi out) := by
          intro j hj
          simp only [Finset.mem_insert, Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rcases hj with hxj | htj
          · subst hxj
            have htx : st_f.tag j = .N := (Finset.mem_filter.mp hx).2
            simp only [vHi, htx, hto, hxne, ↓reduceIte]; omega
          · simp only [vHi, htj, hto, ↓reduceIte]; have := hS_val j htj; omega
        have hx_notS : x ∉ Sset := by
          intro h; have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp h).2
          rw [h1] at h2; cases h2
        have hleLo := Finset.card_le_card hsubLo
        have hleHi := Finset.card_le_card hsubHi
        rw [Finset.card_insert_of_notMem hx_notS] at hleHi
        omega
  -- Hence `Nset = {out}`, `|Nset| = 1`, `|Sset| = s`, `|Lset| = l`!
  have hN_card_eq : Nset.card = 1 := by
    have hsub : Nset ⊆ {out} := fun x hx => Finset.mem_singleton.mpr (hN_singleton x hx)
    have := Finset.card_le_card hsub
    simp at this; omega
  have hout_N : st_f.tag out = .N := by
    rcases Finset.card_pos.mp (by omega : 0 < Nset.card) with ⟨x, hx⟩
    have := hN_singleton x hx; subst this
    exact (Finset.mem_filter.mp hx).2
  have hS_card_eq : Sset.card = s := by omega
  have hL_card_eq : Lset.card = l := by omega
  -- Step B: Define the three pairwise disjoint subsets of `st_f.obs.toFinset`:
  --   `E_L` = edges with both endpoints in `{out} ∪ L`
  --   `E_S` = edges with both endpoints in `S ∪ {out}`
  --   `E_SL` = edges with `p.1 ∈ S` and `p.2 ∈ L`
  let E_L := st_f.obs.filter (fun p => decide (st_f.tag p.1 ≠ .S ∧ st_f.tag p.2 = .L))
  let E_S := st_f.obs.filter (fun p => decide (st_f.tag p.1 = .S ∧ st_f.tag p.2 ≠ .L))
  let E_SL := st_f.obs.filter (fun p => decide (st_f.tag p.1 = .S ∧ st_f.tag p.2 = .L))
  -- B1: Prove every `x ∈ Lset` is reachable from `out` using edges of `E_L`!
  have hL_reach : ∀ x ∈ Lset, x ∈ dirReach E_L out n := by
    intro x hx
    by_contra hxnot
    have hR := dirReach_spec E_L out
    set R := dirReach E_L out n
    -- Shift `Lset \ R` below `out` (`(-B, 0)`), keep `Sset` in `(-3B, -2B)`, `out ↦ 0`, `R ∩ Lset` in `(0, B)`!
    let v' : Fin n → ℤ := fun z =>
      match st_f.tag z with
      | .S => st_f.val z - 2 * B
      | .N => 0
      | .L => if z ∈ R then st_f.val z else st_f.val z - B
    have hv'_inj : Function.Injective v' := by
      intro a b hab
      cases hta : st_f.tag a <;> cases htb : st_f.tag b
      · simp only [v', hta, htb] at hab; exact hInj a b (by simp [hta]) (by simp [htb]) (by omega)
      · simp only [v', hta, htb] at hab; have := hS_val a hta; omega
      · simp only [v', hta, htb] at hab; have := hS_val a hta; have := hL_val b htb
        have := hB_bound b; split_ifs at hab <;> omega
      · simp only [v', hta, htb] at hab; have := hS_val b htb; omega
      · have ha : a = out := hN_singleton a (by simp [Nset, hta])
        have hb : b = out := hN_singleton b (by simp [Nset, htb])
        exact ha.trans hb.symm
      · simp only [v', hta, htb] at hab; have := hL_val b htb; have := hB_bound b
        split_ifs at hab <;> omega
      · simp only [v', hta, htb] at hab; have := hL_val a hta; have := hS_val b htb
        have := hB_bound a; split_ifs at hab <;> omega
      · simp only [v', hta, htb] at hab; have := hL_val a hta; have := hB_bound a
        split_ifs at hab <;> omega
      · simp only [v', hta, htb] at hab; have := hL_val a hta; have := hL_val b htb
        have := hB_bound a; have := hB_bound b
        split_ifs at hab with haR hbR hbR
        · exact hInj a b (by simp [hta]) (by simp [htb]) hab
        · omega
        · omega
        · exact hInj a b (by simp [hta]) (by simp [htb]) (by omega)
    have hv'_obs : ∀ p ∈ st_f.obs, v' p.1 < v' p.2 := by
      intro p hp
      rcases hObs p hp with ⟨_, hnn, hSS, hLL, hL1, hS2⟩
      cases ht1 : st_f.tag p.1 <;> cases ht2 : st_f.tag p.2
      · simp only [v', ht1, ht2]; have := hSS ht1 ht2; omega
      · simp only [v', ht1, ht2]; have := hS_val p.1 ht1; omega
      · simp only [v', ht1, ht2]; have := hS_val p.1 ht1; have := hL_val p.2 ht2
        have := hB_bound p.2; split_ifs <;> omega
      · rcases hS2 with h | h
        · exact absurd ht2 h
        · rw [ht1] at h; cases h
      · exact absurd ⟨ht1, ht2⟩ hnn
      · have hp1_out : p.1 = out := hN_singleton p.1 (by simp [Nset, ht1])
        have hp_EL : p ∈ E_L := List.mem_filter.mpr ⟨hp, by simp [ht1, ht2]⟩
        have hp2_R : p.2 ∈ R := hR.2.1 p hp_EL (hp1_out ▸ hR.1)
        simp only [v', ht1, ht2, hp2_R, ↓reduceIte]; exact hL_val p.2 ht2
      · rcases hL1 with h | h
        · exact absurd ht1 h
        · rw [ht2] at h; cases h
      · rcases hL1 with h | h
        · exact absurd ht1 h
        · rw [ht2] at h; cases h
      · simp only [v', ht1, ht2]
        have hlt := hLL ht1 ht2
        have h1b := hB_bound p.1; have h2b := hB_bound p.2
        have h1p := hL_val p.1 ht1; have h2p := hL_val p.2 ht2
        by_cases h1R : p.1 ∈ R
        · have hp_EL : p ∈ E_L := List.mem_filter.mpr ⟨hp, by simp [ht1, ht2]⟩
          have h2R : p.2 ∈ R := hR.2.1 p hp_EL h1R
          simp only [h1R, h2R, ↓reduceIte]; exact hlt
        · by_cases h2R : p.2 ∈ R
          · simp only [h1R, h2R, ↓reduceIte]; omega
          · simp only [h1R, h2R, ↓reduceIte]; omega
    have hrank := (ofFn_sortedList_getElem_iff_card_lt hv'_inj hk out).mp
      (heval v' hv'_obs ▸ (hsel v' hv'_inj).symm)
    have hsub : insert x Sset ⊆ Finset.univ.filter (fun j : Fin n => v' j < v' out) := by
      intro j hj
      simp only [Finset.mem_insert, Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with rfl | htj
      · have htx : st_f.tag j = .L := (Finset.mem_filter.mp hx).2
        simp only [v', htx, hout_N, hxnot, ↓reduceIte]; have := hB_bound j; omega
      · simp only [v', htj, hout_N]; have := hS_val j htj; omega
    have hx_notS : x ∉ Sset := by
      intro h; have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp h).2
      rw [h1] at h2; cases h2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx_notS] at hle
    omega
  -- B2: Symmetrically, reverse edges in `E_S`: every `x ∈ Sset` is reachable from `out` in `E_S.map Prod.swap`!
  let E_S_rev := E_S.map Prod.swap
  have hS_reach : ∀ x ∈ Sset, x ∈ dirReach E_S_rev out n := by
    intro x hx
    by_contra hxnot
    have hR := dirReach_spec E_S_rev out
    set R := dirReach E_S_rev out n
    -- Shift `Sset \ R` ABOVE `out` (`(0, B)`), keep `R ∩ Sset` in `(-B, 0)`, `out ↦ 0`, `Lset` in `(2B, 3B)`!
    let v' : Fin n → ℤ := fun z =>
      match st_f.tag z with
      | .S => if z ∈ R then st_f.val z else st_f.val z + B
      | .N => 0
      | .L => st_f.val z + 2 * B
    have hv'_inj : Function.Injective v' := by
      intro a b hab
      cases hta : st_f.tag a <;> cases htb : st_f.tag b
      · simp only [v', hta, htb] at hab; have := hS_val a hta; have := hS_val b htb
        have := hB_bound a; have := hB_bound b
        split_ifs at hab with haR hbR hbR
        · exact hInj a b (by simp [hta]) (by simp [htb]) hab
        · omega
        · omega
        · exact hInj a b (by simp [hta]) (by simp [htb]) (by omega)
      · simp only [v', hta, htb] at hab; have := hS_val a hta; have := hB_bound a
        split_ifs at hab <;> omega
      · simp only [v', hta, htb] at hab; have := hS_val a hta; have := hL_val b htb
        have := hB_bound a; split_ifs at hab <;> omega
      · simp only [v', hta, htb] at hab; have := hS_val b htb; have := hB_bound b
        split_ifs at hab <;> omega
      · exact (hN_singleton a (by simp [Nset, hta])).trans
          (hN_singleton b (by simp [Nset, htb])).symm
      · simp only [v', hta, htb] at hab; have := hL_val b htb; omega
      · simp only [v', hta, htb] at hab; have := hL_val a hta; have := hS_val b htb
        have := hB_bound b; split_ifs at hab <;> omega
      · simp only [v', hta, htb] at hab; have := hL_val a hta; omega
      · simp only [v', hta, htb] at hab; exact hInj a b (by simp [hta]) (by simp [htb]) (by omega)
    have hv'_obs : ∀ p ∈ st_f.obs, v' p.1 < v' p.2 := by
      intro p hp
      rcases hObs p hp with ⟨_, hnn, hSS, hLL, hL1, hS2⟩
      cases ht1 : st_f.tag p.1 <;> cases ht2 : st_f.tag p.2
      · simp only [v', ht1, ht2]
        have hlt := hSS ht1 ht2
        have h1b := hB_bound p.1; have h2b := hB_bound p.2
        have h1n := hS_val p.1 ht1; have h2n := hS_val p.2 ht2
        by_cases h2R : p.2 ∈ R
        · have hp_ES : p ∈ E_S := List.mem_filter.mpr ⟨hp, by simp [ht1, ht2]⟩
          have hp_rev : (p.2, p.1) ∈ E_S_rev := List.mem_map.mpr ⟨p, hp_ES, rfl⟩
          have h1R : p.1 ∈ R := hR.2.1 (p.2, p.1) hp_rev h2R
          simp only [h1R, h2R, ↓reduceIte]; exact hlt
        · by_cases h1R : p.1 ∈ R
          · simp only [h1R, h2R, ↓reduceIte]; omega
          · simp only [h1R, h2R, ↓reduceIte]; omega
      · have hp2_out : p.2 = out := hN_singleton p.2 (by simp [Nset, ht2])
        have hp_ES : p ∈ E_S := List.mem_filter.mpr ⟨hp, by simp [ht1, ht2]⟩
        have hp_rev : (p.2, p.1) ∈ E_S_rev := List.mem_map.mpr ⟨p, hp_ES, rfl⟩
        have hp1_R : p.1 ∈ R := hR.2.1 (p.2, p.1) hp_rev (hp2_out ▸ hR.1)
        simp only [v', ht1, ht2, hp1_R, ↓reduceIte]; exact hS_val p.1 ht1
      · simp only [v', ht1, ht2]; have := hS_val p.1 ht1; have := hL_val p.2 ht2
        have := hB_bound p.1; split_ifs <;> omega
      · rcases hS2 with h | h
        · exact absurd ht2 h
        · rw [ht1] at h; cases h
      · exact absurd ⟨ht1, ht2⟩ hnn
      · simp only [v', ht1, ht2]; have := hL_val p.2 ht2; omega
      · rcases hL1 with h | h
        · exact absurd ht1 h
        · rw [ht2] at h; cases h
      · rcases hL1 with h | h
        · exact absurd ht1 h
        · rw [ht2] at h; cases h
      · simp only [v', ht1, ht2]; have := hLL ht1 ht2; omega
    have hrank := (ofFn_sortedList_getElem_iff_card_lt hv'_inj hk out).mp
      (heval v' hv'_obs ▸ (hsel v' hv'_inj).symm)
    -- Now `x ∈ Sset` has `v' x > 0 = v' out`, and every element with `v' j < 0` lies in `Sset.erase x`!
    have hsub : Finset.univ.filter (fun j : Fin n => v' j < v' out) ⊆ Sset.erase x := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine Finset.mem_erase.mpr ⟨fun h => ?_, ?_⟩
      · subst h
        have htx : st_f.tag j = .S := (Finset.mem_filter.mp hx).2
        simp only [v', htx, hout_N, hxnot, ↓reduceIte] at hj; have := hB_bound j; omega
      · simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
        cases htj : st_f.tag j with
        | S => rfl
        | N => simp only [v', htj, hout_N] at hj; omega
        | L => simp only [v', htj, hout_N] at hj; have := hL_val j htj; omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx] at hle
    have hSpos : 0 < Sset.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  -- B3: Surjective maps prove `|Lset| ≤ E_L.length`, `|Sset| ≤ E_S.length`, `min s l ≤ E_SL.length`!
  have hEL_ge : l ≤ E_L.length := by
    rw [← hL_card_eq]
    have hsub : Lset ⊆ (E_L.map Prod.snd).toFinset := by
      intro x hx
      have hmemR := hL_reach x hx
      rcases (dirReach_spec E_L out).2.2 x hmemR with rfl | ⟨e, he, rfl⟩
      · have h1 := (Finset.mem_filter.mp hx).2; rw [hout_N] at h1; cases h1
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
    calc Lset.card ≤ (E_L.map Prod.snd).toFinset.card := Finset.card_le_card hsub
      _ ≤ (E_L.map Prod.snd).length := List.toFinset_card_le _
      _ = E_L.length := List.length_map _
  have hES_ge : s ≤ E_S.length := by
    rw [← hS_card_eq]
    have hsub : Sset ⊆ (E_S.map Prod.fst).toFinset := by
      intro x hx
      have hmemR := hS_reach x hx
      rcases (dirReach_spec E_S_rev out).2.2 x hmemR with rfl | ⟨e, he, rfl⟩
      · have h1 := (Finset.mem_filter.mp hx).2; rw [hout_N] at h1; cases h1
      · rcases List.mem_map.mp he with ⟨e', he', rfl⟩
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e', he', rfl⟩)
    calc Sset.card ≤ (E_S.map Prod.fst).toFinset.card := Finset.card_le_card hsub
      _ ≤ (E_S.map Prod.fst).length := List.toFinset_card_le _
      _ = E_S.length := List.length_map _
  have hESL_ge : min s l ≤ E_SL.length := by
    have h1 : min s l ≤ st_f.slPairs.length := hSL_full (Or.inl hS_card_eq)
    have hsub : (st_f.slPairs.map Prod.fst).toFinset ⊆ (E_SL.map Prod.fst).toFinset := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx ⊢
      rcases hx with ⟨p, hp, rfl⟩
      rcases hSL_mem p hp with ⟨hm, h1p, h2p⟩
      exact ⟨p, List.mem_filter.mpr ⟨hm, by simp [h1p, h2p]⟩, rfl⟩
    calc min s l ≤ st_f.slPairs.length := h1
      _ = (st_f.slPairs.map Prod.fst).length := (List.length_map _).symm
      _ = (st_f.slPairs.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hSL_nd).symm
      _ ≤ (E_SL.map Prod.fst).toFinset.card := Finset.card_le_card hsub
      _ ≤ (E_SL.map Prod.fst).length := List.toFinset_card_le _
      _ = E_SL.length := List.length_map _
  -- B4: Pairwise disjointness of the three filter predicates on `st_f.obs`:
  have hsum_filters : E_L.length + E_S.length + E_SL.length ≤ st_f.obs.length := by
    have haux : ∀ (xs : List (Fin n × Fin n)),
        (xs.filter (fun p => decide (st_f.tag p.1 ≠ .S ∧ st_f.tag p.2 = .L))).length +
        (xs.filter (fun p => decide (st_f.tag p.1 = .S ∧ st_f.tag p.2 ≠ .L))).length +
        (xs.filter (fun p => decide (st_f.tag p.1 = .S ∧ st_f.tag p.2 = .L))).length ≤
          xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons p xs ih =>
          have h123 : (if decide (st_f.tag p.1 ≠ .S ∧ st_f.tag p.2 = .L) then 1 else 0) +
              (if decide (st_f.tag p.1 = .S ∧ st_f.tag p.2 ≠ .L) then 1 else 0) +
              (if decide (st_f.tag p.1 = .S ∧ st_f.tag p.2 = .L) then 1 else 0) ≤ 1 := by
            cases st_f.tag p.1 <;> cases st_f.tag p.2 <;> decide
          have hlen_f : ∀ (q : Fin n × Fin n → Bool),
              ((p :: xs).filter q).length = (if q p then 1 else 0) + (xs.filter q).length := by
            intro q; simp only [List.filter_cons]; cases q p <;> simp [Nat.add_comm]
          rw [hlen_f, hlen_f, hlen_f, List.length_cons]
          omega
    exact haux st_f.obs
  omega

/-- **Exact Median Adversary Lower Bound (`median_adversary_lb`):**
Every comparison tree computing the lower median (`k = (n - 1) / 2`) or upper median
(`k = n / 2`) of `n ≥ 1` elements requires at least `(3 * n) / 2 - 2` comparisons (and in fact
at least `n - 1 + (n - 1) / 2` for the lower median). -/
theorem median_adversary_lb (n : ℕ) (hn : 1 ≤ n) :
    (∀ T : CompTree n, SelectsKthOnIntInj T ((n - 1) / 2) (by omega) →
      (3 * n) / 2 - 2 ≤ T.depth ∧ n - 1 + (n - 1) / 2 ≤ T.depth) ∧
    (∀ T : CompTree n, SelectsKthOnIntInj T (n / 2) (by omega) →
      (3 * n) / 2 - 2 ≤ T.depth) := by
  constructor
  · intro T hT
    have h := selection_adversary_lb n ((n - 1) / 2) (by omega) T hT
    exact ⟨by omega, by omega⟩
  · intro T hT
    have h := selection_adversary_lb n (n / 2) (by omega) T hT
    omega

/-- **Flagship Theorem 2 (`bfprt73_adversary_selection_lower_bounds`):**
Combines all three adversary lower bounds of Blum–Floyd–Pratt–Rivest–Tarjan (`1973`):
1. Exact `n - 1` min and max lower bounds,
2. Exact tight `⌈3n / 2⌉ - 2` simultaneous min-and-max necessity and sufficiency,
3. Exact `n - 1 + min(k, n - 1 - k)` selection lower bound and `(3 * n) / 2 - 2` median lower bound. -/
theorem bfprt73_adversary_selection_lower_bounds (n : ℕ) (hn : 1 ≤ n) :
    (∀ T : CompTree n, SelectsKth T 0 (by omega) → n - 1 ≤ T.depth) ∧
    (∀ T : CompTree n, SelectsKth T (n - 1) (by omega) → n - 1 ≤ T.depth) ∧
    (∀ T : DecisionTree n (Fin n × Fin n), SelectsMinMax T →
      (3 * n + 1) / 2 - 2 ≤ T.depth) ∧
    (∃ T : DecisionTree n (Fin n × Fin n), SelectsMinMax T ∧
      T.depth ≤ (3 * n + 1) / 2 - 2) ∧
    (∀ (k : ℕ) (hk : k < n) (T : CompTree n), SelectsKth T k hk →
      n - 1 + min k (n - 1 - k) ≤ T.depth) ∧
    (∀ T : CompTree n, SelectsKth T ((n - 1) / 2) (by omega) →
      (3 * n) / 2 - 2 ≤ T.depth) :=
  ⟨fun T hT => (min_max_comp_lb n hn T).1 hT.toIntInj,
   fun T hT => (min_max_comp_lb n hn T).2 hT.toIntInj,
   (minmax_exact_3n_div_2_sub_2 n hn).1,
   (minmax_exact_3n_div_2_sub_2 n hn).2,
   fun k hk T hT => selection_adversary_lb n k hk T hT.toIntInj,
   fun T hT => ((median_adversary_lb n hn).1 T hT.toIntInj).1⟩

/-! ### Section 5: Flagship Theorem 3 — `Θ(n)` Selection vs. `Ω(n log n)` Sorting & Concrete Witnesses -/

/-- A monotone bijection `Fin n → Fin n` must be the identity. -/
theorem monotone_perm_eq_id {n : ℕ} (σ : Equiv.Perm (Fin n)) (hmono : Monotone σ) : σ = 1 := by
  ext i
  have hstrict : StrictMono σ := hmono.strictMono_of_injective σ.injective
  have hge : ∀ k : ℕ, (hk : k < n) → k ≤ (σ ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have hlt : σ ⟨k, by omega⟩ < σ ⟨k + 1, hk⟩ := hstrict (by show k < k + 1; omega)
        have := ih (by omega)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt this hlt)
  have hle : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d → (σ i).val ≤ i.val := by
    intro d
    induction d with
    | zero => intro i hi; omega
    | succ d ih =>
        intro i hi
        have hlt : σ i < σ ⟨i.val + 1, by omega⟩ := hstrict (by show i.val < i.val + 1; omega)
        have hnext := ih ⟨i.val + 1, by omega⟩ (by simp; omega)
        simp only at hnext
        have hval : (σ i).val < (σ ⟨i.val + 1, by omega⟩).val := hlt
        omega
  have h1 := hge i.val i.isLt
  simp only [Fin.eta] at h1
  have h2 := hle (n - 1 - i.val) i rfl
  simp only [Equiv.Perm.coe_one, id_eq]
  omega

/-- **Information-Theoretic Sorting Lower Bound (`sorting_compTree_depth_lb`):**
Every comparison decision tree `T` sorting all inputs of length `n` has at least `n!` leaves,
so `n! ≤ 2 ^ T.depth` and `Nat.log 2 (n!) ≤ T.depth`. -/
theorem sorting_compTree_depth_lb (n : ℕ) (T : DecisionTree n (Equiv.Perm (Fin n)))
    (hsort : SortsAll T) :
    Nat.factorial n ≤ 2 ^ T.depth ∧ Nat.log 2 (Nat.factorial n) ≤ T.depth := by
  let f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun π => T.eval (fun i => (π i).val)
  have hf_eq : ∀ π : Equiv.Perm (Fin n), f π = π⁻¹ := by
    intro π
    have hm : Monotone (fun i => (π (f π i)).val) := hsort ℕ (fun i => (π i).val)
    have hcomp : Monotone (π * f π) := fun a b hab => hm hab
    have h1 : π * f π = 1 := monotone_perm_eq_id (π * f π) hcomp
    calc f π = π⁻¹ * (π * f π) := by simp
      _ = π⁻¹ * 1 := by rw [h1]
      _ = π⁻¹ := by simp
  have hf_inj : Function.Injective f := by
    intro π₁ π₂ h
    rw [hf_eq, hf_eq] at h
    exact inv_injective h
  have hsub : Finset.univ.image f ⊆ T.leaves.toFinset := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨π, _, rfl⟩
    exact List.mem_toFinset.mpr (DecisionTree.eval_mem_leaves _ T)
  have hfact : Nat.factorial n ≤ 2 ^ T.depth := by
    have hcard_perm : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
      rw [Fintype.card_perm, Fintype.card_fin]
    calc Nat.factorial n
        = Fintype.card (Equiv.Perm (Fin n)) := hcard_perm.symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ T.leaves.toFinset.card := Finset.card_le_card hsub
      _ ≤ T.leaves.length := List.toFinset_card_le _
      _ ≤ 2 ^ T.depth := DecisionTree.leaves_length_le_two_pow_depth T
  refine ⟨hfact, ?_⟩
  calc Nat.log 2 (Nat.factorial n)
      ≤ Nat.log 2 (2 ^ T.depth) := Nat.log_mono_right hfact
    _ = T.depth := Nat.log_pow (by omega) _

/-- Elementary lower bound `(n / 2) ^ (n / 2) ≤ n!` for every `n : ℕ`. -/
theorem half_pow_le_factorial (n : ℕ) : (n / 2) ^ (n / 2) ≤ Nat.factorial n := by
  have hprod : ∀ m k : ℕ, m ^ k * Nat.factorial m ≤ Nat.factorial (m + k) := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.pow_succ, Nat.mul_comm (m ^ k) m, Nat.mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
        exact Nat.mul_le_mul (by omega : m ≤ m + k + 1) ih
  have h1 := hprod (n / 2) (n / 2)
  have hpos : 1 ≤ Nat.factorial (n / 2) := Nat.factorial_pos _
  have hle_n : n / 2 + n / 2 ≤ n := by omega
  calc (n / 2) ^ (n / 2)
      ≤ (n / 2) ^ (n / 2) * Nat.factorial (n / 2) := Nat.le_mul_of_pos_right _ hpos
    _ ≤ Nat.factorial (n / 2 + n / 2) := h1
    _ ≤ Nat.factorial n := Nat.factorial_le hle_n

/-- **Strict `Θ(n)` Selection vs. `Ω(n log n)` Sorting Separation (`selection_strictly_beats_sorting`):**
1. For every `n ≥ 2 ^ 46`, every `k < n`, and every valid sorting tree `S`, our explicit BFPRT
   selection tree `bfprtTree n k hk` has strictly smaller comparison depth than `S`.
2. More generally, for every linear constant `C : ℕ`, there exists `N₀` such that for all `n ≥ N₀`
   and every valid sorting tree `S`, `C * n < S.depth`. -/
theorem selection_strictly_beats_sorting :
    (∀ (n k : ℕ) (hk : k < n), 2 ^ 46 ≤ n →
      ∀ (S : DecisionTree n (Equiv.Perm (Fin n))),
      SortsAll S → (bfprtTree n k hk).depth < S.depth) ∧
    (∀ C : ℕ, ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ (S : DecisionTree n (Equiv.Perm (Fin n))), SortsAll S → C * n < S.depth) := by
  have hgeneral : ∀ C : ℕ, ∀ (n : ℕ), 2 ^ (2 * C + 2) ≤ n →
      ∀ (S : DecisionTree n (Equiv.Perm (Fin n))), SortsAll S → C * n < S.depth := by
    intro C n hn S hS
    have hlb := (sorting_compTree_depth_lb n S hS).1
    have hhalf := half_pow_le_factorial n
    have hdiv_ge : 2 ^ (2 * C + 1) ≤ n / 2 := by
      have hpow : 2 ^ (2 * C + 2) = 2 * 2 ^ (2 * C + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hpow_lt : 2 ^ (C * n) < 2 ^ S.depth := by
      have h1 : 2 ^ ((2 * C + 1) * (n / 2)) ≤ (n / 2) ^ (n / 2) := by
        rw [Nat.pow_mul]
        exact Nat.pow_le_pow_left hdiv_ge (n / 2)
      have h2 : C * n < (2 * C + 1) * (n / 2) := by
        have h2pow : 4 ≤ 2 ^ (2 * C + 2) := by
          have : 2 ≤ 2 * C + 2 := by omega
          exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) this)
        have h4 : 4 ≤ n := le_trans h2pow hn
        have hrem : n ≤ 2 * (n / 2) + 1 := by omega
        have h2ge : C < n / 2 := by
          have hlt2 : 2 * C + 1 < 2 ^ (2 * C + 1) := Nat.lt_two_pow_self
          omega
        calc C * n ≤ C * (2 * (n / 2) + 1) := Nat.mul_le_mul_left C hrem
          _ = 2 * C * (n / 2) + C := by ring
          _ < 2 * C * (n / 2) + (n / 2) := Nat.add_lt_add_left h2ge _
          _ = (2 * C + 1) * (n / 2) := by ring
      exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) h2) (le_trans h1 (le_trans hhalf hlb))
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
  refine ⟨fun n k hk hn S hS => ?_, fun C => ⟨2 ^ (2 * C + 2), hgeneral C⟩⟩
  have hbfprt := bfprtTree_depth_le n k hk
  have hsort := hgeneral 22 n hn S hS
  omega

/-- **Flagship Theorem 3 (`bfprt73_selection_vs_sorting_separation`):**
Unifies the `O(n)` BFPRT selection tree, the `3n / 2 - 2` median lower bound (establishing exact
`Θ(n)` optimality), and the strict separation from `Ω(n log n)` comparison sorting. -/
theorem bfprt73_selection_vs_sorting_separation :
    (∀ (n : ℕ), 1 ≤ n → ∀ (k : ℕ) (hk : k < n),
      SelectsKth (bfprtTree n k hk) k hk ∧ (bfprtTree n k hk).depth ≤ 22 * n) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (T : CompTree n),
      SelectsKth T ((n - 1) / 2) (by omega) → (3 * n) / 2 - 2 ≤ T.depth) ∧
    (∀ (n : ℕ) (S : DecisionTree n (Equiv.Perm (Fin n))),
      SortsAll S → Nat.factorial n ≤ 2 ^ S.depth ∧ Nat.log 2 (Nat.factorial n) ≤ S.depth) ∧
    (∀ (n k : ℕ) (hk : k < n), 2 ^ 46 ≤ n → ∀ (S : DecisionTree n (Equiv.Perm (Fin n))),
      SortsAll S → (bfprtTree n k hk).depth < S.depth) :=
  ⟨fun n _ k hk => ⟨bfprtTree_selectsKth n k hk, bfprtTree_depth_le n k hk⟩,
   fun n hn T hT => ((median_adversary_lb n hn).1 T hT.toIntInj).1,
   sorting_compTree_depth_lb,
   selection_strictly_beats_sorting.1⟩

/-! ### Section 6: Concrete Kernel-Verified Witnesses (Zero `native_decide`) -/

/-- Concrete `n = 5` input list for kernel-verified `median5` and `sort5` traces. -/
def sample5 : List ℕ := [42, 7, 19, 3, 25]

/-- Concrete `n = 11` input list for kernel-verified `bfprtSelect` trace. -/
def sample11 : List ℕ := [31, 4, 15, 9, 26, 5, 35, 8, 97, 93, 23]

/-- Concrete `n = 15` input list for kernel-verified `bfprtSelect` trace. -/
def sample15 : List ℕ := [14, 1, 13, 2, 12, 3, 11, 4, 10, 5, 9, 6, 8, 7, 0]

/-- Kernel-verified `median5` witness: returns exact median `19` in exactly `6` comparisons. -/
theorem witness_median5 :
    median5 sample5 (by decide) = ⟨19, 6⟩ := rfl

/-- Kernel-verified `sort5` witness: sorts `[42, 7, 19, 3, 25]` to `[3, 7, 19, 25, 42]` in
exactly `7` comparisons. -/
theorem witness_sort5 :
    sort5 sample5 = ⟨[3, 7, 19, 25, 42], 7⟩ := rfl

/-- Kernel-verified `bfprtSelect` witness on `n = 11`: selects exact median `23` (`k = 5`) and
exercises the recursive median-of-medians path within `≤ 22 * 11` comparisons. -/
theorem witness_bfprt_n11 :
    (bfprtSelect sample11 5 (by decide)).val = 23 ∧
    (bfprtSelect sample11 5 (by decide)).comps ≤ 22 * 11 := by
  constructor
  · decide
  · exact bfprtSelect_comps_le_22 sample11 5 (by decide)

/-- Kernel-verified `bfprtSelect` witness on `n = 15`: selects exact median `7` (`k = 7`) and
exercises 3 full 5-groups within `≤ 22 * 15` comparisons. -/
theorem witness_bfprt_n15 :
    (bfprtSelect sample15 7 (by decide)).val = 7 ∧
    (bfprtSelect sample15 7 (by decide)).comps ≤ 22 * 15 := by
  constructor
  · decide
  · exact bfprtSelect_comps_le_22 sample15 7 (by decide)

/-- Kernel-verified exact optimality of simultaneous min-and-max at `n = 4`:
`minMaxTree 4` has exact depth `4 = ⌈3 * 4 / 2⌉ - 2`, and no valid tree has depth `< 4`. -/
theorem witness_minmax_n4_exact :
    (minMaxTree 4 (by omega)).depth = 4 ∧
    SelectsMinMax (minMaxTree 4 (by omega)) ∧
    ∀ T : DecisionTree 4 (Fin 4 × Fin 4), SelectsMinMax T → 4 ≤ T.depth :=
  ⟨by decide, (minMaxTree_spec 4 (by omega)).1,
   fun T hT => (minmax_exact_3n_div_2_sub_2 4 (by omega)).1 T hT⟩

/-- Kernel-verified exact optimality of 5-element median (`n = 5, k = 2`):
`median5Tree (List.finRange 5)` selects the exact median in depth `≤ 6`, and our BFPRT adversary
proves every valid 5-element median tree has depth `≥ 6`. -/
theorem witness_median5_exact_tight :
    (∃ T : CompTree 5, SelectsKth T 2 (by omega) ∧ T.depth ≤ 6) ∧
    (∀ T : CompTree 5, SelectsKth T 2 (by omega) → 6 ≤ T.depth) := by
  constructor
  · have hne5 : List.finRange 5 ≠ [] := List.ne_nil_of_length_pos (by simp)
    refine ⟨median5Tree (List.finRange 5) hne5, ?_,
      (median5Tree_depth_le (List.finRange 5) hne5).1⟩
    intro α _ v
    have hev := median5Tree_eval v (List.finRange 5) hne5 (by simp)
    simp only [List.length_finRange] at hev
    have hmap := map_sortedList_lexKey v
    have hval : v ((median5Tree (List.finRange 5) hne5).eval v) =
        (ofLex (lexKey v ((median5Tree (List.finRange 5) hne5).eval v))).1 := rfl
    rw [hval, hev]
    have hget : ((sortedList ((List.finRange 5).map (lexKey v))).map (fun p => (ofLex p).1))[2]'(by
        simp) =
        (ofLex ((sortedList ((List.finRange 5).map (lexKey v)))[2]'(by simp))).1 := by
      rw [List.getElem_map]
    rw [← hget]
    simp only [hmap]
  · intro T hT
    have h := selection_adversary_lb 5 2 (by omega) T hT.toIntInj
    omega

end PNP.BFPRT73SelectionLowerBoundsTheorem
