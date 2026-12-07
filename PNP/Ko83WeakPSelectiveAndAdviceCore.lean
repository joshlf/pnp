/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ko83SelfReducibilityCore
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log

/-!
# Weak P-Selectivity, Tournament Dominating Sets & `P-Sel ⊆ P/poly` (Ko 1983 Core)

This module formalizes the tournament-dominating-set advice theorem, total-preorder binary-search
linearization, and weak P-selectivity framework of Ker-I Ko, *"On self-reducibility and weak
P-selectivity"*, *Journal of Computer and System Sciences* **26**(2):209–221 (April 1983),
`doi:10.1016/0022-0000(83)90013-2` (building on Selman, 1979):

1. **Finite Tournaments & Edge Double-Counting (`Tournament`, `tournament_exists_high_outdegree`):**
   - Exact finite tournament structure (`irrefl`, `complete_or`, `asym`) with explicit out-degree
     and in-degree sets (`outSet`, `inSet`).
   - Exact edge double-counting `2 * ∑ v ∈ S, |out(v)| = |S| * (|S| - 1)`
     (`tournament_double_count`), proving every nonempty finite tournament contains a vertex of
     out-degree at least `(|S| - 1) / 2` (`tournament_exists_high_outdegree`).
2. **Constructive Greedy Dominating-Set Extraction (`extractDom`,
   `tournament_dominating_set_log_bound`):**
   - Fully executable greedy extractor `extractDom` picking a maximum-out-degree vertex at each
     round and discarding its closed out-neighborhood.
   - Proves exact subset preservation (`extractDom_subset`), full domination
     (`extractDom_dominates`), strict halving `2 * |rem| + 1 ≤ |L|`
     (`tournament_remainingAfter_halves`), and the exact logarithmic size bound
     `|extractDom T.edge L| ≤ ⌈log₂(|L| + 1)⌉` (`tournament_dominating_set_log_bound`).
3. **Selman P-Selectivity & Flagship Theorem 1 (`ko83_pSel_in_Ppoly`):**
   - Concrete P-selectors (`PSelector`, `IsPSelective`), canonical symmetrization (`symmetrize`),
     complement closure via the dual loser selector (`PSelector.dual`, `isPSelective_compl`),
     and the induced tournament `PSelector.toTournament` on `Word`.
   - **Flagship Theorem 1 (`ko83_tournament_advice_lemma`, `ko83_pSel_in_Ppoly`):** For every
     P-selective language `A` (even with a non-transitive selector `f`), the induced tournament on
     `A ∩ {0,1}^n` has a dominating set `D_n` of size `|D_n| ≤ n + 1` (total advice
     `≤ n * (n + 1)` bits) certifying exact membership `x ∈ A ↔ evalDomAdvice f D_n x = true`,
     packaged into a concrete bitstring `PolyAdviceWitness A` (`InConcretePPoly A`), together with
     the complementary dominating-set construction on `Aᶜ ∩ {0,1}^n` (`ko83_pSel_compl_advice`).
4. **Total Preorders, Binary-Search Linearization & Weak P-Selectivity (`IsWeakPSelective`):**
   - Concrete total preorders (`TotalPreorder`), downward-closed initial segments
     (`IsDownwardClosed`, yielding transitive P-selectors with 1-element advice
     `downwardClosed_single_advice`), exact `⌈log₂(N + 1)⌉`-query binary-search cut extraction
     (`ko83_preorder_binary_search_advice`), and polynomial bounded-interval unions
     (`PreorderIntervalWitness`, `preorderIntervals_in_Ppoly`).
   - Concrete weak P-selectivity (`WeakPSelector`, `IsWeakPSelective`) via sound partial
     certification relations with polynomial dominating-cover bounds, proving
     `isPSelective_imp_isWeakPSelective`, `downwardClosed_imp_isWeakPSelective`,
     `sparse_isWeakPSelective`, and `weakPSelective_in_Ppoly`.

## Scope Notes

- Selectors (`PSelector.sel`), total preorders (`TotalPreorder.le`), and weak certification
  relations (`WeakPSelector.cert`) are represented directly as total computable Boolean/word
  functions rather than clocked Turing-machine codes; polynomial-size non-uniform advice is
  modeled concretely via bitstring advice families `PolyAdviceWitness` with explicit
  fixed-width packing/unpacking (`packWordList`/`unpackWordList`).
-/

namespace PNP.Ko83WeakPSelectiveAndAdviceCore

open PNP.Ko83SelfReducibilityCore

/-! ## Section 1: Finite Tournaments & Double-Counting -/

/-- A finite decidable tournament relation on `α`: irreflexive, asymmetric, and complete on
distinct pairs. -/
structure Tournament (α : Type) where
  -- Directed edge predicate: `edge u v = true` means `u` dominates `v`.
  edge : α → α → Bool
  -- No vertex has a self-loop.
  irrefl : ∀ x, edge x x = false
  -- Every pair of distinct vertices has at least one directed edge.
  complete_or : ∀ x y, x ≠ y → edge x y = true ∨ edge y x = true
  -- No pair of vertices has edges in both directions.
  asym : ∀ x y, edge x y = true → edge y x = false

section TournamentCounting

variable {α : Type} [DecidableEq α]

/-- Out-neighborhood of `v` inside a finite vertex set `S`. -/
def outSet (edge : α → α → Bool) (S : Finset α) (v : α) : Finset α :=
  S.filter (fun u => edge v u = true)

/-- In-neighborhood of `v` inside a finite vertex set `S`. -/
def inSet (edge : α → α → Bool) (S : Finset α) (v : α) : Finset α :=
  S.filter (fun u => edge u v = true)

omit [DecidableEq α] in
/-- Out-neighborhood and in-neighborhood of `v` in a tournament are disjoint. -/
theorem tournament_disjoint_out_in (T : Tournament α) (S : Finset α) (v : α) :
    Disjoint (outSet T.edge S v) (inSet T.edge S v) := by
  rw [Finset.disjoint_left]
  intro u huOut huIn
  simp only [outSet, inSet, Finset.mem_filter] at huOut huIn
  have hfalse := T.asym v u huOut.2
  rw [huIn.2] at hfalse
  cases hfalse

/-- For any vertex `v ∈ S`, `outSet ∪ inSet` partitions `S.erase v`. -/
theorem tournament_out_union_in (T : Tournament α) (S : Finset α) (v : α) :
    outSet T.edge S v ∪ inSet T.edge S v = S.erase v := by
  ext u
  simp only [Finset.mem_union, outSet, inSet, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro (⟨huS, hvu⟩ | ⟨huS, huv⟩)
    · refine ⟨fun h => ?_, huS⟩
      subst h; rw [T.irrefl] at hvu; cases hvu
    · refine ⟨fun h => ?_, huS⟩
      subst h; rw [T.irrefl] at huv; cases huv
  · rintro ⟨hne, huS⟩
    rcases T.complete_or v u (Ne.symm hne) with hvu | huv
    · exact Or.inl ⟨huS, hvu⟩
    · exact Or.inr ⟨huS, huv⟩

/-- In a tournament, every vertex `v ∈ S` satisfies `|out(v)| + |in(v)| = |S| - 1`. -/
theorem tournament_out_add_in_card (T : Tournament α) (S : Finset α) {v : α} (hv : v ∈ S) :
    (outSet T.edge S v).card + (inSet T.edge S v).card = S.card - 1 := by
  rw [← Finset.card_union_of_disjoint (tournament_disjoint_out_in T S v),
    tournament_out_union_in T S v, Finset.card_erase_of_mem hv]

omit [DecidableEq α] in
/-- Exact sum-of-out-degrees equals sum-of-in-degrees identity (double-counting every edge). -/
theorem tournament_sum_outdeg_eq_indeg (edge : α → α → Bool) (S : Finset α) :
    ∑ v ∈ S, (outSet edge S v).card = ∑ v ∈ S, (inSet edge S v).card := by
  simp only [outSet, inSet, Finset.card_filter]
  exact Finset.sum_comm

/-- **Tournament Edge Double-Counting Identity:**
`2 * ∑ v ∈ S, |out(v)| = |S| * (|S| - 1)`. -/
theorem tournament_double_count (T : Tournament α) (S : Finset α) :
    2 * ∑ v ∈ S, (outSet T.edge S v).card = S.card * (S.card - 1) := by
  have hsum :
      ∑ v ∈ S, ((outSet T.edge S v).card + (inSet T.edge S v).card) =
        ∑ _v ∈ S, (S.card - 1) := by
    refine Finset.sum_congr rfl fun v hv => tournament_out_add_in_card T S hv
  rw [Finset.sum_add_distrib, ← tournament_sum_outdeg_eq_indeg T.edge S,
    Finset.sum_const_nat (fun _ _ => rfl)] at hsum
  omega

/-- **Dominating Vertex Existence (Ko 1983 Tournament Averaging Lemma):**
Every nonempty finite tournament `S` has a vertex `v ∈ S` with `2 * |out(v)| ≥ |S| - 1`. -/
theorem tournament_exists_high_outdegree (T : Tournament α) {S : Finset α} (hne : S.Nonempty) :
    ∃ v ∈ S, S.card - 1 ≤ 2 * (outSet T.edge S v).card := by
  by_contra hno
  have hall : ∀ v ∈ S, 2 * (outSet T.edge S v).card < S.card - 1 := by
    intro v hv
    by_contra hge
    exact hno ⟨v, hv, Nat.le_of_not_lt hge⟩
  have hlt : ∑ v ∈ S, (2 * (outSet T.edge S v).card) < ∑ _v ∈ S, (S.card - 1) :=
    Finset.sum_lt_sum_of_nonempty hne hall
  rw [← Finset.mul_sum, tournament_double_count T S, Finset.sum_const_nat (fun _ _ => rfl)] at hlt
  exact Nat.lt_irrefl _ hlt

end TournamentCounting

/-! ## Section 2: Constructive Greedy Dominating-Set Extraction & `⌈log₂(N + 1)⌉` Bound -/

section GreedyDominatingSet

variable {α : Type} [DecidableEq α]

/-- Executable out-degree of `v` inside a vertex list `L`. -/
def listOutDeg (edge : α → α → Bool) (L : List α) (v : α) : ℕ :=
  (L.filter (fun u => edge v u)).length

/-- Scans `rest` to find a vertex maximizing `listOutDeg edge L`, starting from `best`. -/
def pickMaxOutDegAux (edge : α → α → Bool) (L : List α) (best : α) : List α → α
  | [] => best
  | x :: xs =>
    if listOutDeg edge L best < listOutDeg edge L x then
      pickMaxOutDegAux edge L x xs
    else
      pickMaxOutDegAux edge L best xs

omit [DecidableEq α] in
/-- `pickMaxOutDegAux` always returns an element of `L` provided `best ∈ L` and `rest ⊆ L`. -/
theorem pickMaxOutDegAux_mem (edge : α → α → Bool) (L : List α) :
    ∀ (best : α) (rest : List α), best ∈ L → (∀ y ∈ rest, y ∈ L) →
      pickMaxOutDegAux edge L best rest ∈ L
  | best, [], hbest, _ => hbest
  | best, x :: xs, hbest, hrest => by
    unfold pickMaxOutDegAux
    split
    · exact pickMaxOutDegAux_mem edge L x xs
        (hrest x (List.mem_cons_self ..)) (fun y hy => hrest y (List.mem_cons_of_mem x hy))
    · exact pickMaxOutDegAux_mem edge L best xs
        hbest (fun y hy => hrest y (List.mem_cons_of_mem x hy))

omit [DecidableEq α] in
/-- The vertex returned by `pickMaxOutDegAux` has out-degree at least `best` and every `y ∈ rest`. -/
theorem pickMaxOutDegAux_ge (edge : α → α → Bool) (L : List α) :
    ∀ (best : α) (rest : List α),
      listOutDeg edge L best ≤ listOutDeg edge L (pickMaxOutDegAux edge L best rest) ∧
      ∀ y ∈ rest, listOutDeg edge L y ≤ listOutDeg edge L (pickMaxOutDegAux edge L best rest)
  | best, [] => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | best, x :: xs => by
    unfold pickMaxOutDegAux
    split
    · next hlt =>
      have ih := pickMaxOutDegAux_ge edge L x xs
      refine ⟨Nat.le_trans (Nat.le_of_lt hlt) ih.1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyxs
      · exact ih.1
      · exact ih.2 y hyxs
    · next hge =>
      have ih := pickMaxOutDegAux_ge edge L best xs
      refine ⟨ih.1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyxs
      · exact Nat.le_trans (Nat.le_of_not_lt hge) ih.1
      · exact ih.2 y hyxs

/-- Vertices of `L` not dominated by `v` (neither equal to `v` nor an out-neighbor of `v`). -/
def remainingAfter (edge : α → α → Bool) (v : α) (L : List α) : List α :=
  L.filter (fun u => decide (u ≠ v) && !(edge v u))

/-- Filtering out `v ∈ L` and its out-neighbors strictly decreases list length. -/
theorem remainingAfter_length_lt (edge : α → α → Bool) {v : α} {L : List α} (hv : v ∈ L) :
    (remainingAfter edge v L).length < L.length := by
  unfold remainingAfter
  rw [List.length_filter_lt_length_iff_exists]
  exact ⟨v, hv, by simp⟩

/-- `remainingAfter` preserves `Nodup`. -/
theorem remainingAfter_nodup (edge : α → α → Bool) (v : α) {L : List α} (h : L.Nodup) :
    (remainingAfter edge v L).Nodup :=
  h.filter _

/-- Every element of `remainingAfter edge v L` belongs to `L`. -/
theorem mem_remainingAfter_imp (edge : α → α → Bool) {v u : α} {L : List α}
    (hu : u ∈ remainingAfter edge v L) : u ∈ L :=
  (List.mem_filter.mp hu).1

/-- Structurally recursive fuel-bounded greedy dominating-set extractor (`extractDomFuel`):
at each step picks a vertex `v ∈ L` maximizing out-degree, records `v`, and recurses on the
strictly shorter list `remainingAfter edge v L`. -/
def extractDomFuel (edge : α → α → Bool) : ℕ → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, a :: as =>
    let L := a :: as
    let v := pickMaxOutDegAux edge L a as
    v :: extractDomFuel edge fuel (remainingAfter edge v L)

/-- Fuel invariance: once `L.length ≤ fuel`, `extractDomFuel edge fuel L` is independent of
extra fuel and agrees with `extractDomFuel edge L.length L`. -/
theorem extractDomFuel_eq_of_le (edge : α → α → Bool) :
    ∀ (fuel₁ fuel₂ : ℕ) (L : List α), L.length ≤ fuel₁ → L.length ≤ fuel₂ →
      extractDomFuel edge fuel₁ L = extractDomFuel edge fuel₂ L
  | fuel₁, fuel₂, [], _, _ => by
    cases fuel₁ <;> cases fuel₂ <;> rfl
  | 0, _, a :: as, h1, _ => by simp at h1
  | _, 0, a :: as, _, h2 => by simp at h2
  | f₁ + 1, f₂ + 1, a :: as, h1, h2 => by
    unfold extractDomFuel
    dsimp only
    set L := a :: as
    set v := pickMaxOutDegAux edge L a as
    have hv : v ∈ L :=
      pickMaxOutDegAux_mem edge L a as (List.mem_cons_self ..)
        (fun _ hy => List.mem_cons_of_mem a hy)
    have hlt : (remainingAfter edge v L).length < L.length := remainingAfter_length_lt edge hv
    congr 1
    exact extractDomFuel_eq_of_le edge f₁ f₂ (remainingAfter edge v L) (by omega) (by omega)

/-- **Constructive Greedy Dominating-Set Extractor (`extractDom`):**
Structurally recursive over `L.length`, picking a maximum-out-degree vertex `v ∈ L` at each round
and discarding its closed out-neighborhood. Reduces directly in the Lean kernel (`decide`/`rfl`). -/
def extractDom (edge : α → α → Bool) (L : List α) : List α :=
  extractDomFuel edge L.length L

/-- Unfolding equation for `extractDom` on a nonempty list `a :: as`. -/
theorem extractDom_cons (edge : α → α → Bool) (a : α) (as : List α) :
    extractDom edge (a :: as) =
      let v := pickMaxOutDegAux edge (a :: as) a as
      v :: extractDom edge (remainingAfter edge v (a :: as)) := by
  unfold extractDom
  simp only [List.length_cons, extractDomFuel]
  set L := a :: as
  set v := pickMaxOutDegAux edge L a as
  have hv : v ∈ L :=
    pickMaxOutDegAux_mem edge L a as (List.mem_cons_self ..)
      (fun _ hy => List.mem_cons_of_mem a hy)
  have hlt : (remainingAfter edge v L).length < L.length := remainingAfter_length_lt edge hv
  have hle : (remainingAfter edge v L).length ≤ as.length := by
    have hlen : L.length = as.length + 1 := rfl
    omega
  congr 1
  exact extractDomFuel_eq_of_le edge as.length (remainingAfter edge v L).length
    (remainingAfter edge v L) hle (Nat.le_refl _)

/-- Every extracted dominator comes from the original vertex list `L`. -/
theorem extractDom_subset (edge : α → α → Bool) (L : List α) :
    ∀ d ∈ extractDom edge L, d ∈ L := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    cases L with
    | nil =>
      intro d hd; simp [extractDom, extractDomFuel] at hd
    | cons a as =>
      rw [extractDom_cons]
      intro d hd
      set L' := a :: as
      set v := pickMaxOutDegAux edge L' a as
      have hv : v ∈ L' :=
        pickMaxOutDegAux_mem edge L' a as (List.mem_cons_self ..)
          (fun _ hy => List.mem_cons_of_mem a hy)
      have hlt : (remainingAfter edge v L').length < n := by
        rw [← hn]; exact remainingAfter_length_lt edge hv
      rcases List.mem_cons.mp hd with rfl | hrem
      · exact hv
      · exact mem_remainingAfter_imp edge (ih _ hlt (remainingAfter edge v L') rfl d hrem)

/-- **Dominating Set Correctness (`extractDom_dominates`):**
Every vertex `x ∈ L` either lies in `extractDom edge L` or has an incoming edge from some
`d ∈ extractDom edge L`. -/
theorem extractDom_dominates (edge : α → α → Bool) (L : List α) :
    ∀ x ∈ L, x ∈ extractDom edge L ∨ ∃ d ∈ extractDom edge L, edge d x = true := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    cases L with
    | nil =>
      intro x hx; cases hx
    | cons a as =>
      rw [extractDom_cons]
      intro x hx
      set L' := a :: as
      set v := pickMaxOutDegAux edge L' a as
      have hv : v ∈ L' :=
        pickMaxOutDegAux_mem edge L' a as (List.mem_cons_self ..)
          (fun _ hy => List.mem_cons_of_mem a hy)
      by_cases hxv : x = v
      · exact Or.inl (by subst hxv; exact List.mem_cons_self ..)
      · cases hedge : edge v x with
        | true =>
          exact Or.inr ⟨v, List.mem_cons_self .., hedge⟩
        | false =>
          have hxrem : x ∈ remainingAfter edge v L' := by
            simp [remainingAfter, hx, hxv, hedge]
          have hlt : (remainingAfter edge v L').length < n := by
            rw [← hn]; exact remainingAfter_length_lt edge hv
          rcases ih _ hlt (remainingAfter edge v L') rfl x hxrem with hmem | ⟨d, hd, hdx⟩
          · exact Or.inl (List.mem_cons_of_mem v hmem)
          · exact Or.inr ⟨d, List.mem_cons_of_mem v hd, hdx⟩

/-- `extractDom` preserves `Nodup`. -/
theorem extractDom_nodup (edge : α → α → Bool) (L : List α) (hnd : L.Nodup) :
    (extractDom edge L).Nodup := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    cases L with
    | nil => simp [extractDom, extractDomFuel]
    | cons a as =>
      rw [extractDom_cons]
      set L' := a :: as
      set v := pickMaxOutDegAux edge L' a as
      have hv : v ∈ L' :=
        pickMaxOutDegAux_mem edge L' a as (List.mem_cons_self ..)
          (fun _ hy => List.mem_cons_of_mem a hy)
      have hlt : (remainingAfter edge v L').length < n := by
        rw [← hn]; exact remainingAfter_length_lt edge hv
      have hremNd : (remainingAfter edge v L').Nodup := remainingAfter_nodup edge v hnd
      rw [List.nodup_cons]
      refine ⟨fun hvIn => ?_, ih _ hlt (remainingAfter edge v L') hremNd rfl⟩
      have hvRem := extractDom_subset edge (remainingAfter edge v L') v hvIn
      simp [remainingAfter] at hvRem

/-- On a deduplicated list `L`, `listOutDeg` equals the `Finset` out-degree on `L.toFinset`. -/
theorem listOutDeg_eq_card_outSet (edge : α → α → Bool) {L : List α} (hnd : L.Nodup) (v : α) :
    listOutDeg edge L v = (outSet edge L.toFinset v).card := by
  unfold listOutDeg outSet
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext u
  simp

/-- Partition of a deduplicated list `L` around `v ∈ L` in a tournament:
`|(remainingAfter T.edge v L)| + 1 + listOutDeg T.edge L v = L.length`. -/
theorem tournament_remaining_add_outDeg (T : Tournament α) {L : List α} (hnd : L.Nodup) {v : α}
    (hv : v ∈ L) :
    (remainingAfter T.edge v L).length + 1 + listOutDeg T.edge L v = L.length := by
  have h1 : (remainingAfter T.edge v L).length =
      (L.toFinset.filter (fun u => u ≠ v ∧ T.edge v u = false)).card := by
    unfold remainingAfter
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext u
    simp
  have h2 : listOutDeg T.edge L v = (outSet T.edge L.toFinset v).card :=
    listOutDeg_eq_card_outSet T.edge hnd v
  have hdisj : Disjoint (L.toFinset.filter (fun u => u ≠ v ∧ T.edge v u = false))
      (outSet T.edge L.toFinset v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_filter, outSet] at hu1 hu2
    rw [hu1.2.2] at hu2
    cases hu2.2
  have hunion :
      L.toFinset.filter (fun u => u ≠ v ∧ T.edge v u = false) ∪ outSet T.edge L.toFinset v =
        L.toFinset.erase v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, outSet, Finset.mem_erase]
    constructor
    · rintro (⟨huL, hne, _⟩ | ⟨huL, hvu⟩)
      · exact ⟨hne, huL⟩
      · refine ⟨fun h => ?_, huL⟩
        subst h; rw [T.irrefl] at hvu; cases hvu
    · rintro ⟨hne, huL⟩
      cases hedge : T.edge v u
      · exact Or.inl ⟨huL, hne, rfl⟩
      · exact Or.inr ⟨huL, rfl⟩
  have hvS : v ∈ L.toFinset := List.mem_toFinset.mpr hv
  have hcard : (remainingAfter T.edge v L).length + listOutDeg T.edge L v = L.toFinset.card - 1 := by
    rw [h1, h2, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hvS]
  have hLcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
  have hpos : 1 ≤ L.length := List.length_pos_of_mem hv
  omega

/-- **Exact Halving Invariant:**
In any tournament `T` on a nonempty deduplicated list `a :: as`, picking the maximum-out-degree
vertex `v` shrinks the remaining undominated list `rem` so that `2 * rem.length + 1 ≤ (a :: as).length`. -/
theorem tournament_remainingAfter_halves (T : Tournament α) (a : α) (as : List α)
    (hnd : (a :: as).Nodup) :
    2 * (remainingAfter T.edge (pickMaxOutDegAux T.edge (a :: as) a as) (a :: as)).length + 1 ≤
      (a :: as).length := by
  set L := a :: as
  set v := pickMaxOutDegAux T.edge L a as
  have hv : v ∈ L :=
    pickMaxOutDegAux_mem T.edge L a as (List.mem_cons_self ..)
      (fun _ hy => List.mem_cons_of_mem a hy)
  have hne : L.toFinset.Nonempty := ⟨a, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
  obtain ⟨u, huS, huDeg⟩ := tournament_exists_high_outdegree T hne
  have huL : u ∈ L := List.mem_toFinset.mp huS
  have hmax := pickMaxOutDegAux_ge T.edge L a as
  have huLeV : listOutDeg T.edge L u ≤ listOutDeg T.edge L v := by
    rcases List.mem_cons.mp huL with rfl | huas
    · exact hmax.1
    · exact hmax.2 u huas
  have huEq : listOutDeg T.edge L u = (outSet T.edge L.toFinset u).card :=
    listOutDeg_eq_card_outSet T.edge hnd u
  have hLcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
  have hpart := tournament_remaining_add_outDeg T hnd hv
  omega

/-- Power-of-two dominating-set size bound: if `L.Nodup` and `L.length < 2 ^ k`, then
`(extractDom T.edge L).length ≤ k`. -/
theorem tournament_dominating_set_pow_bound (T : Tournament α) :
    ∀ (k : ℕ) (L : List α), L.Nodup → L.length < 2 ^ k → (extractDom T.edge L).length ≤ k
  | 0, L, _, hlt => by
    have hzero : L.length = 0 := by simpa using hlt
    cases L with
    | nil => simp [extractDom, extractDomFuel]
    | cons _ _ => simp at hzero
  | k + 1, L, hnd, hlt => by
    cases L with
    | nil => simp [extractDom, extractDomFuel]
    | cons a as =>
      rw [extractDom_cons]
      simp only [List.length_cons]
      have hhalf := tournament_remainingAfter_halves T a as hnd
      have hremLt :
          (remainingAfter T.edge (pickMaxOutDegAux T.edge (a :: as) a as) (a :: as)).length <
            2 ^ k := by
        rw [Nat.pow_succ] at hlt
        omega
      have hih :=
        tournament_dominating_set_pow_bound T k _
          (remainingAfter_nodup T.edge _ hnd) hremLt
      omega

/-- **Ko (1983) Logarithmic Dominating-Set Bound (`tournament_dominating_set_log_bound`):**
Every deduplicated vertex list `L` of size `N` in a tournament `T` has a constructively extracted
dominating set of size at most `⌈log₂(N + 1)⌉ = Nat.clog 2 (L.length + 1)`. -/
theorem tournament_dominating_set_log_bound (T : Tournament α) (L : List α) (hnd : L.Nodup) :
    (extractDom T.edge L).length ≤ Nat.clog 2 (L.length + 1) := by
  have hpow : L.length + 1 ≤ 2 ^ Nat.clog 2 (L.length + 1) :=
    Nat.le_pow_clog (by decide : 1 < 2) (L.length + 1)
  exact tournament_dominating_set_pow_bound T (Nat.clog 2 (L.length + 1)) L hnd (by omega)

end GreedyDominatingSet

/-! ## Section 3: P-Selective Sets, Concrete `P/poly` Advice & Flagship Theorem 1 -/

/-- Concrete Selman (1979) / Ko (1983) P-selector witness for a language `A : Word → Bool`. -/
structure PSelector (A : Word → Bool) where
  -- Pairwise selector function picking one of its two inputs.
  sel : Word → Word → Word
  -- `sel x y` always returns either `x` or `y`.
  choice : ∀ x y, sel x y = x ∨ sel x y = y
  -- If either input belongs to `A`, the selected word belongs to `A`.
  sound : ∀ x y, (A x = true ∨ A y = true) → A (sel x y) = true

/-- P-selectivity predicate (`IsPSelective A`). -/
def IsPSelective (A : Word → Bool) : Prop :=
  Nonempty (PSelector A)

/-- Canonical symmetrization of any P-selector using the total length-lexicographic order `wordLt`. -/
def PSelector.symSel {A : Word → Bool} (p : PSelector A) (x y : Word) : Word :=
  if wordLt x y then p.sel x y else p.sel y x

/-- `PSelector.symSel` is commutative on all pairs of binary words. -/
theorem PSelector.symSel_comm {A : Word → Bool} (p : PSelector A) (x y : Word) :
    p.symSel x y = p.symSel y x := by
  unfold PSelector.symSel
  by_cases hxy : x = y
  · subst hxy; rfl
  · rcases wordLt_total hxy with h1 | h2
    · simp [h1, wordLt_asym h1]
    · simp [h2, wordLt_asym h2]

/-- Symmetrized `PSelector` with a commutative selector function. -/
def PSelector.symmetrize {A : Word → Bool} (p : PSelector A) : PSelector A where
  sel := p.symSel
  choice x y := by
    unfold PSelector.symSel
    split
    · exact p.choice x y
    · exact (p.choice y x).symm
  sound x y h := by
    unfold PSelector.symSel
    split
    · exact p.sound x y h
    · exact p.sound y x h.symm

/-- Dual (loser) selector for the complement language `!A`: picks whichever of `{x, y}` was not
selected by `p.sel`. -/
def PSelector.dual {A : Word → Bool} (p : PSelector A) : PSelector (fun x => !A x) where
  sel x y := if p.sel x y = x then y else x
  choice x y := by
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  sound x y h := by
    split
    · next hsel =>
      cases hAy : A y with
      | false => rfl
      | true =>
        cases hAx : A x with
        | false =>
          have hmem : A (p.sel x y) = true := p.sound x y (Or.inr hAy)
          rw [hsel, hAx] at hmem
          cases hmem
        | true =>
          simp [hAx, hAy] at h
    · next hne =>
      have hsel : p.sel x y = y := (p.choice x y).resolve_left hne
      cases hAx : A x with
      | false => rfl
      | true =>
        cases hAy : A y with
        | false =>
          have hmem : A (p.sel x y) = true := p.sound x y (Or.inl hAx)
          rw [hsel, hAy] at hmem
          cases hmem
        | true =>
          simp [hAx, hAy] at h

/-- P-selectivity is closed under complement. -/
theorem isPSelective_compl {A : Word → Bool} : IsPSelective A → IsPSelective (fun x => !A x)
  | ⟨p⟩ => ⟨p.dual⟩

/-- The canonical tournament on `Word` induced by a P-selector `p`: `d` dominates `x` iff
`d ≠ x` and `p.symSel d x = x` (so whenever `d ∈ A`, the selector certifies `x ∈ A`). -/
def PSelector.toTournament {A : Word → Bool} (p : PSelector A) : Tournament Word where
  edge d x := decide (d ≠ x) && decide (p.symSel d x = x)
  irrefl x := by simp
  complete_or x y hne := by
    have hch := p.symmetrize.choice x y
    change p.symSel x y = x ∨ p.symSel x y = y at hch
    rcases hch with h | h
    · right
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Ne.symm hne, by rw [p.symSel_comm, h]⟩
    · left
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hne, h⟩
  asym x y h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hne, hsel⟩
    have hneq : p.symSel y x ≠ x := by
      rw [p.symSel_comm, hsel]
      exact Ne.symm hne
    simp [hneq]

/-- Complete enumeration of all `2^n` binary words of length `n`. -/
def allWords : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

/-- Exact membership characterization for `allWords n`. -/
theorem mem_allWords_iff : ∀ (n : ℕ) (w : Word), w ∈ allWords n ↔ w.length = n
  | 0, w => by
    cases w <;> simp [allWords]
  | n + 1, w => by
    cases w with
    | nil => simp [allWords]
    | cons b ws =>
      cases b <;> simp [allWords, mem_allWords_iff n ws]

/-- `allWords n` has exact length `2 ^ n`. -/
theorem allWords_length : ∀ n : ℕ, (allWords n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allWords, List.length_append, List.length_map, allWords_length n, Nat.pow_succ]
    omega

/-- `allWords n` contains no duplicates. -/
theorem allWords_nodup : ∀ n : ℕ, (allWords n).Nodup
  | 0 => by simp [allWords]
  | n + 1 => by
    unfold allWords
    rw [List.nodup_append]
    refine ⟨(allWords_nodup n).map (fun _ _ h => List.cons.inj h |>.2),
      (allWords_nodup n).map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro w₁ hw₁ w₂ hw₂
    simp only [List.mem_map] at hw₁ hw₂
    rcases hw₁ with ⟨_, _, rfl⟩
    rcases hw₂ with ⟨_, _, rfl⟩
    intro h
    cases h

/-- The length-`n` slice `A ∩ {0,1}^n` as a deduplicated list of binary words. -/
def sliceWords (A : Word → Bool) (n : ℕ) : List Word :=
  (allWords n).filter A

/-- Exact membership characterization of `sliceWords A n`. -/
theorem mem_sliceWords_iff (A : Word → Bool) (n : ℕ) (w : Word) :
    w ∈ sliceWords A n ↔ w.length = n ∧ A w = true := by
  simp [sliceWords, mem_allWords_iff]

/-- `sliceWords A n` is duplicate-free. -/
theorem sliceWords_nodup (A : Word → Bool) (n : ℕ) : (sliceWords A n).Nodup :=
  (allWords_nodup n).filter _

/-- `sliceWords A n` has at most `2 ^ n` elements. -/
theorem sliceWords_length_le (A : Word → Bool) (n : ℕ) : (sliceWords A n).length ≤ 2 ^ n := by
  calc
    (sliceWords A n).length ≤ (allWords n).length := List.length_filter_le _ _
    _ = 2 ^ n := allWords_length n

/-- Executable dominating-set advice evaluator for an arbitrary (possibly non-symmetric,
non-transitive) selector `sel`: accepts `x` iff `x ∈ D` or some `d ∈ D` lets `sel` pick `x`. -/
def evalDomAdvice (sel : Word → Word → Word) (D : List Word) (x : Word) : Bool :=
  D.any (fun d => decide (x = d) || decide (sel x d = x) || decide (sel d x = x))

/-- Simplified dominating-set advice evaluator for a symmetric selector `sel`: accepts `x` iff
`x ∈ D` or `∃ d ∈ D, sel x d = x`. -/
def evalDomAdviceSym (sel : Word → Word → Word) (D : List Word) (x : Word) : Bool :=
  D.any (fun d => decide (x = d) || decide (sel x d = x))

/-- On a symmetric selector, `evalDomAdviceSym` agrees identically with `evalDomAdvice`. -/
theorem evalDomAdviceSym_eq_evalDomAdvice {sel : Word → Word → Word}
    (hsym : ∀ u v, sel u v = sel v u) (D : List Word) (x : Word) :
    evalDomAdviceSym sel D x = evalDomAdvice sel D x := by
  unfold evalDomAdviceSym evalDomAdvice
  congr 1
  funext d
  rw [hsym d x]
  cases decide (x = d) <;> cases decide (sel x d = x) <;> rfl

/-- Ko (1983) tournament dominating-set advice list for `A ∩ {0,1}^n`. -/
def ko83AdviceSet {A : Word → Bool} (p : PSelector A) (n : ℕ) : List Word :=
  extractDom p.toTournament.edge (sliceWords A n)

/-- **Ko (1983) Tournament Advice Lemma (`ko83_tournament_advice_lemma`):**
For every P-selective set `A` (with arbitrary non-transitive selector `p`) and every length `n`,
`D_n := ko83AdviceSet p n` satisfies:
1. `D_n ⊆ A ∩ {0,1}^n`,
2. `|D_n| ≤ n + 1`,
3. Total advice bit-length `∑ d ∈ D_n, |d| ≤ n * (n + 1)`,
4. Exact decision equivalence `evalDomAdvice p.sel D_n x = A x` (and
   `evalDomAdviceSym p.symSel D_n x = A x`) for all `x ∈ {0,1}^n`. -/
theorem ko83_tournament_advice_lemma {A : Word → Bool} (p : PSelector A) (n : ℕ) :
    (∀ d ∈ ko83AdviceSet p n, d.length = n ∧ A d = true) ∧
    (ko83AdviceSet p n).length ≤ n + 1 ∧
    ((ko83AdviceSet p n).map List.length).sum ≤ n * (n + 1) ∧
    (∀ x : Word, x.length = n → evalDomAdvice p.sel (ko83AdviceSet p n) x = A x) ∧
    (∀ x : Word, x.length = n → evalDomAdviceSym p.symSel (ko83AdviceSet p n) x = A x) := by
  have hsub : ∀ d ∈ ko83AdviceSet p n, d.length = n ∧ A d = true := by
    intro d hd
    exact (mem_sliceWords_iff A n d).mp (extractDom_subset p.toTournament.edge (sliceWords A n) d hd)
  have hlen : (ko83AdviceSet p n).length ≤ n + 1 := by
    have hlt : (sliceWords A n).length < 2 ^ (n + 1) := by
      have h1 := sliceWords_length_le A n
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      rw [Nat.pow_succ]
      omega
    exact tournament_dominating_set_pow_bound p.toTournament (n + 1) (sliceWords A n)
      (sliceWords_nodup A n) hlt
  have hbits : ((ko83AdviceSet p n).map List.length).sum ≤ n * (n + 1) := by
    have hsum_eq : ∀ ws : List Word, (∀ w ∈ ws, w.length = n) →
        (ws.map List.length).sum = ws.length * n := by
      intro ws
      induction ws with
      | nil => intro _; simp
      | cons w ws ih =>
        intro hw
        simp only [List.map_cons, List.sum_cons, List.length_cons,
          hw w (List.mem_cons_self ..), ih (fun u hu => hw u (List.mem_cons_of_mem w hu))]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hsum_eq _ (fun d hd => (hsub d hd).1), Nat.mul_comm]
    exact Nat.mul_le_mul_left n hlen
  have hevalSym : ∀ x : Word, x.length = n →
      evalDomAdviceSym p.symSel (ko83AdviceSet p n) x = A x := by
    intro x hxlen
    apply Bool.eq_iff_iff.mpr
    simp only [evalDomAdviceSym, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨d, hd, hxd | hsel⟩
      · subst hxd; exact (hsub x hd).2
      · have hAd : A d = true := (hsub d hd).2
        have hmem : A (p.symSel x d) = true := p.symmetrize.sound x d (Or.inr hAd)
        rwa [hsel] at hmem
    · intro hAx
      have hxSlice : x ∈ sliceWords A n := (mem_sliceWords_iff A n x).mpr ⟨hxlen, hAx⟩
      rcases extractDom_dominates p.toTournament.edge (sliceWords A n) x hxSlice with
        hxD | ⟨d, hd, hedge⟩
      · exact ⟨x, hxD, Or.inl rfl⟩
      · simp only [PSelector.toTournament, Bool.and_eq_true, decide_eq_true_eq] at hedge
        exact ⟨d, hd, Or.inr (by rw [p.symSel_comm, hedge.2])⟩
  have heval : ∀ x : Word, x.length = n →
      evalDomAdvice p.sel (ko83AdviceSet p n) x = A x := by
    intro x hxlen
    apply Bool.eq_iff_iff.mpr
    simp only [evalDomAdvice, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨d, hd, (hxd | hsel) | hsel⟩
      · subst hxd; exact (hsub x hd).2
      · have hmem := p.sound x d (Or.inr (hsub d hd).2)
        rwa [hsel] at hmem
      · have hmem := p.sound d x (Or.inl (hsub d hd).2)
        rwa [hsel] at hmem
    · intro hAx
      have hs := (hevalSym x hxlen).trans hAx
      simp only [evalDomAdviceSym, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨d, hd, hxd | hsel⟩
      · exact ⟨d, hd, Or.inl (Or.inl hxd)⟩
      · unfold PSelector.symSel at hsel
        split at hsel
        · exact ⟨d, hd, Or.inl (Or.inr hsel)⟩
        · exact ⟨d, hd, Or.inr hsel⟩
  exact ⟨hsub, hlen, hbits, heval, hevalSym⟩

/-- Complementary dominating-set advice on `Aᶜ ∩ {0,1}^n` via `p.dual`: decides `A x` by checking
that `x` is NOT certified into `Aᶜ` by a dominating set of size `≤ n + 1` inside `Aᶜ ∩ {0,1}^n`. -/
theorem ko83_pSel_compl_advice {A : Word → Bool} (p : PSelector A) (n : ℕ) :
    ∃ Dc : List Word,
      (∀ d ∈ Dc, d.length = n ∧ A d = false) ∧
      Dc.length ≤ n + 1 ∧
      ∀ x : Word, x.length = n → (!evalDomAdvice p.dual.sel Dc x) = A x := by
  have h := ko83_tournament_advice_lemma p.dual n
  refine ⟨ko83AdviceSet p.dual n, ?_, h.2.1, ?_⟩
  · intro d hd
    have ⟨hlen, hnot⟩ := h.1 d hd
    exact ⟨hlen, by cases hAd : A d <;> simp_all⟩
  · intro x hxlen
    rw [h.2.2.2.1 x hxlen, Bool.not_not]

/-! ### Concrete Bitstring `P/poly` Advice Tables (`PolyAdviceWitness`) -/

/-- Packs a list of `n`-bit words into a flat bitstring advice payload:
for `n = 0`, encodes emptiness as `[]` and non-emptiness as `[true]`; for `n ≥ 1`, concatenates
the fixed-width `n`-bit words via `List.flatten`. -/
def packWordList (n : ℕ) (ws : List Word) : List Bool :=
  match n with
  | 0 => if ws.isEmpty then [] else [true]
  | _ + 1 => ws.flatten

/-- Unpacks a flat bitstring advice payload into `n`-bit chunks. -/
def unpackWordList (n : ℕ) : List Bool → List Word
  | [] => []
  | b :: bs =>
    match n with
    | 0 => if b then [[]] else []
    | m + 1 => ((b :: bs).take (m + 1)) :: unpackWordList (m + 1) ((b :: bs).drop (m + 1))
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- For `n = m + 1`, `unpackWordList (m + 1)` is a left inverse to `packWordList (m + 1)` on lists
of `(m + 1)`-bit words. -/
theorem unpackWordList_packWordList_succ (m : ℕ) :
    ∀ ws : List Word, (∀ w ∈ ws, w.length = m + 1) →
      unpackWordList (m + 1) (packWordList (m + 1) ws) = ws
  | [], _ => by simp [packWordList, unpackWordList]
  | w :: ws, hw => by
    have hwlen : w.length = m + 1 := hw w (List.mem_cons_self ..)
    cases w with
    | nil => simp at hwlen
    | cons b bs =>
      unfold packWordList
      simp only [List.flatten_cons, List.cons_append]
      rw [unpackWordList]
      have htake : (b :: (bs ++ ws.flatten)).take (m + 1) = b :: bs := by
        change ((b :: bs) ++ ws.flatten).take (m + 1) = b :: bs
        rw [← hwlen, List.take_left]
      have hdrop : (b :: (bs ++ ws.flatten)).drop (m + 1) = ws.flatten := by
        change ((b :: bs) ++ ws.flatten).drop (m + 1) = ws.flatten
        rw [← hwlen, List.drop_left]
      rw [htake, hdrop]
      congr 1
      exact unpackWordList_packWordList_succ m ws (fun u hu => hw u (List.mem_cons_of_mem _ hu))

/-- Membership preservation across `packWordList` and `unpackWordList` for every `n : ℕ`
(including `n = 0`). -/
theorem mem_unpackWordList_packWordList (n : ℕ) (ws : List Word) (hw : ∀ w ∈ ws, w.length = n)
    (d : Word) :
    d ∈ unpackWordList n (packWordList n ws) ↔ d ∈ ws := by
  cases n with
  | zero =>
    cases ws with
    | nil => simp [packWordList, unpackWordList]
    | cons w rest =>
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (hw w (List.mem_cons_self ..))
      simp only [packWordList, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [unpackWordList]
      simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro hd; exact Or.inl (hd.trans hw0.symm)
      · rintro (rfl | hrest)
        · exact hw0
        · exact List.eq_nil_of_length_eq_zero (hw d (List.mem_cons_of_mem w hrest))
  | succ m =>
    rw [unpackWordList_packWordList_succ m ws hw]

/-- Exact bit-length bound for `packWordList n ws`: at most `ws.length * n + 1` (and exactly
`ws.length * n` whenever `n ≥ 1`). -/
theorem packWordList_length_le (n : ℕ) (ws : List Word) (hw : ∀ w ∈ ws, w.length = n) :
    (packWordList n ws).length ≤ ws.length * n + (if n = 0 then 1 else 0) := by
  cases n with
  | zero =>
    simp only [packWordList, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
    split <;> simp
  | succ m =>
    have hflat : ∀ l : List Word, (∀ w ∈ l, w.length = m + 1) →
        l.flatten.length = l.length * (m + 1) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons w rest ih =>
        intro hl
        simp only [List.flatten_cons, List.length_append, List.length_cons,
          hl w (List.mem_cons_self ..), ih (fun u hu => hl u (List.mem_cons_of_mem w hu))]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    simp only [packWordList, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_zero, hflat ws hw, Nat.le_refl]

/-- Elementary polynomial-bound closure: `(n ^ d + c) * n + 1 ≤ n ^ (max (d + 1) 2 + 1) + (c * c + 3)`. -/
theorem poly_mul_n_bound (d c n : ℕ) :
    (n ^ d + c) * n + 1 ≤ n ^ (max (d + 1) 2 + 1) + (c * c + 3) := by
  have h1 : c * n ≤ n ^ 2 + c * c := by
    by_cases hnc : n ≤ c
    · exact Nat.le_trans (Nat.mul_le_mul_left c hnc) (Nat.le_add_left _ _)
    · have hcn : c ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge hnc)
      have hsq : c * n ≤ n * n := Nat.mul_le_mul_right n hcn
      rw [← Nat.pow_two] at hsq
      exact Nat.le_trans hsq (Nat.le_add_right _ _)
  have hpow : n ^ (d + 1) + n ^ 2 ≤ n ^ (max (d + 1) 2 + 1) + 2 := by
    set k := max (d + 1) 2
    rcases n with _ | _ | n'
    · have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have h2 : 0 ^ 2 = 0 := by decide
      have hd1 : 0 ^ (d + 1) = 0 := Nat.zero_pow (Nat.succ_pos d)
      simp [hd1, h2]
    · simp
    · set m := n' + 2
      have hm2 : 2 ≤ m := by omega
      have hle1 : m ^ (d + 1) ≤ m ^ k := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hle2 : m ^ 2 ≤ m ^ k := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hmul : 2 * m ^ k ≤ m ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (m ^ k) m]
        exact Nat.mul_le_mul_right (m ^ k) hm2
      omega
  have hexp : (n ^ d + c) * n = n ^ (d + 1) + c * n := by
    rw [Nat.add_mul, Nat.pow_succ]
  omega

/-- Concrete polynomial-size non-uniform advice witness (`P/poly` advice family):
a uniform Boolean evaluator `evalAdv` taking `(n, advice n, x)` where `|advice n| ≤ adviceBound(n)`
and `evalAdv n (advice n) x = A x` on every length-`n` input `x`. -/
structure PolyAdviceWitness (A : Word → Bool) where
  -- Uniform advice-taking evaluator `(length, adviceBits, inputWord) ↦ Bool`.
  evalAdv : ℕ → List Bool → Word → Bool
  -- Polynomial upper bound on advice bit-length.
  adviceBound : PolyBound
  -- Advice bitstring for each input length `n`.
  advice : ℕ → List Bool
  -- Advice length is bounded by `adviceBound.eval n`.
  advice_length_le : ∀ n, (advice n).length ≤ adviceBound.eval n
  -- Exact correctness on all inputs of length `n`.
  correct : ∀ n (x : Word), x.length = n → evalAdv n (advice n) x = A x

/-- Existence of a concrete polynomial-size bitstring advice family (`InConcretePPoly A`). -/
def InConcretePPoly (A : Word → Bool) : Prop :=
  Nonempty (PolyAdviceWitness A)

/-- **Flagship Theorem 1 (Ko 1983 `P-Sel ⊆ P/poly` via `O(n)` Tournament Dominating Set):**
Every P-selective language `A` (with arbitrary non-transitive selector `p`) admits a concrete
`PolyAdviceWitness A` whose advice string `packWordList n (ko83AdviceSet p n)` has bit-length at
most `n * (n + 1)` for `n ≥ 1` (at most `1` bit for `n = 0`, uniformly `≤ n ^ 3 + 1`), deciding
`A` exactly on every input length `n`. -/
def ko83_pSel_to_polyAdvice {A : Word → Bool} (p : PSelector A) : PolyAdviceWitness A where
  evalAdv n adv x := evalDomAdvice p.sel (unpackWordList n adv) x
  adviceBound := ⟨3, 1⟩
  advice n := packWordList n (ko83AdviceSet p n)
  advice_length_le n := by
    have h := ko83_tournament_advice_lemma p n
    have hpack := packWordList_length_le n (ko83AdviceSet p n) (fun d hd => (h.1 d hd).1)
    dsimp only [PolyBound.eval]
    cases n with
    | zero =>
      simp only [Nat.mul_zero, ↓reduceIte, Nat.zero_add] at hpack
      simpa using hpack
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_zero] at hpack
      have hmul : (ko83AdviceSet p (m + 1)).length * (m + 1) ≤ (m + 2) * (m + 1) :=
        Nat.mul_le_mul_right (m + 1) h.2.1
      have hcube : (m + 2) * (m + 1) ≤ (m + 1) ^ 3 + 1 := by
        cases m with
        | zero => decide
        | succ k =>
          set t := k + 2
          have hsq : t + 1 ≤ t * t := by
            have : 2 ≤ t := by omega
            nlinarith
          have h3 : (t + 1) * t ≤ t * t * t := Nat.mul_le_mul_right t hsq
          have hpow : t ^ 3 = t * t * t := by ring
          show (t + 1) * t ≤ t ^ 3 + 1
          omega
      omega
  correct n x hxlen := by
    have h := ko83_tournament_advice_lemma p n
    rw [← h.2.2.2.1 x hxlen]
    apply Bool.eq_iff_iff.mpr
    simp only [evalDomAdvice, List.any_eq_true,
      mem_unpackWordList_packWordList n (ko83AdviceSet p n) (fun d hd => (h.1 d hd).1)]

/-- **`P-Sel ⊆ P/poly` (`ko83_pSel_in_Ppoly`):** Every P-selective set has polynomial-size
non-uniform advice. -/
theorem ko83_pSel_in_Ppoly {A : Word → Bool} : IsPSelective A → InConcretePPoly A
  | ⟨p⟩ => ⟨ko83_pSel_to_polyAdvice p⟩

/-! ## Section 4: Total Preorders, Binary Search & Weakly P-Selective Sets -/

/-- A computable total preorder (`reflexive`, `transitive`, `total`) on binary words. -/
structure TotalPreorder where
  -- Preorder comparison `le x y = true` (`x ⪯ y`).
  le : Word → Word → Bool
  -- Reflexivity: `x ⪯ x`.
  refl : ∀ x, le x x = true
  -- Transitivity: `x ⪯ y ∧ y ⪯ z → x ⪯ z`.
  trans : ∀ {x y z}, le x y = true → le y z = true → le x z = true
  -- Totality: every two words are comparable.
  total : ∀ x y, le x y = true ∨ le y x = true

/-- A language `A` is a downward-closed initial segment of a total preorder `pre`. -/
def IsDownwardClosed (A : Word → Bool) (pre : TotalPreorder) : Prop :=
  ∀ x y, A y = true → pre.le x y = true → A x = true

/-- Every downward-closed initial segment of a total preorder is P-selective via the transitive
minimum selector `if pre.le x y then x else y`. -/
def downwardClosed_toPSelector {A : Word → Bool} {pre : TotalPreorder}
    (h : IsDownwardClosed A pre) : PSelector A where
  sel x y := if pre.le x y then x else y
  choice x y := by
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  sound x y hor := by
    split
    · next hxy =>
      rcases hor with hAx | hAy
      · exact hAx
      · exact h x y hAy hxy
    · next hnxy =>
      have hyx : pre.le y x = true :=
        (pre.total x y).resolve_left (fun hxy => hnxy hxy)
      rcases hor with hAx | hAy
      · exact h y x hAx hyx
      · exact hAy

/-- Picks a `pre`-maximal element from a nonempty list of words. -/
def pickPreMax (pre : TotalPreorder) : (best : Word) → List Word → Word
  | best, [] => best
  | best, x :: xs =>
    if pre.le best x then pickPreMax pre x xs else pickPreMax pre best xs

/-- `pickPreMax` returns a member of `best :: rest`. -/
theorem pickPreMax_mem (pre : TotalPreorder) :
    ∀ (best : Word) (rest : List Word), pickPreMax pre best rest ∈ best :: rest
  | best, [] => List.mem_cons_self ..
  | best, x :: xs => by
    unfold pickPreMax
    split
    · exact List.mem_cons_of_mem best (pickPreMax_mem pre x xs)
    · rcases List.mem_cons.mp (pickPreMax_mem pre best xs) with h | h
      · rw [h]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem x h)

/-- Every element of `best :: rest` lies `pre`-below `pickPreMax pre best rest`. -/
theorem pickPreMax_ge (pre : TotalPreorder) :
    ∀ (best : Word) (rest : List Word) (y : Word),
      y ∈ best :: rest → pre.le y (pickPreMax pre best rest) = true
  | best, [], y, hy => by
    simp only [List.mem_singleton] at hy
    subst hy; exact pre.refl _
  | best, x :: xs, y, hy => by
    unfold pickPreMax
    split
    · next hbx =>
      rcases List.mem_cons.mp hy with hyb | hy'
      · subst hyb; exact pre.trans hbx (pickPreMax_ge pre x xs x (List.mem_cons_self ..))
      · exact pickPreMax_ge pre x xs y hy'
    · next hnbx =>
      have hxb : pre.le x best = true := (pre.total best x).resolve_left hnbx
      rcases List.mem_cons.mp hy with hyb | hy'
      · subst hyb; exact pickPreMax_ge pre y xs y (List.mem_cons_self ..)
      · rcases List.mem_cons.mp hy' with hyx | hyxs
        · subst hyx; exact pre.trans hxb (pickPreMax_ge pre best xs best (List.mem_cons_self ..))
        · exact pickPreMax_ge pre best xs y (List.mem_cons_of_mem best hyxs)

/-- **Single-Element Boundary Advice for Downward-Closed Total Preorders:**
When `A` is downward-closed under a total preorder `pre`, each length slice `A ∩ {0,1}^n` is
decided by at most ONE boundary element (`|D_n| ≤ 1`). -/
theorem downwardClosed_single_advice {A : Word → Bool} {pre : TotalPreorder}
    (hdc : IsDownwardClosed A pre) (n : ℕ) :
    ∃ D : List Word,
      D.length ≤ 1 ∧
      (∀ d ∈ D, d.length = n ∧ A d = true) ∧
      ∀ x : Word, x.length = n → (A x = true ↔ ∃ d ∈ D, pre.le x d = true) := by
  cases hslice : sliceWords A n with
  | nil =>
    refine ⟨[], Nat.zero_le 1, (fun _ h => by cases h), fun x hxlen => ?_⟩
    constructor
    · intro hAx
      have hmem : x ∈ sliceWords A n := (mem_sliceWords_iff A n x).mpr ⟨hxlen, hAx⟩
      rw [hslice] at hmem
      cases hmem
    · rintro ⟨_, hd, _⟩; cases hd
  | cons a as =>
    set m := pickPreMax pre a as
    have hmSlice : m ∈ sliceWords A n := by
      rw [hslice]; exact pickPreMax_mem pre a as
    have hmProps : m.length = n ∧ A m = true := (mem_sliceWords_iff A n m).mp hmSlice
    refine ⟨[m], Nat.le_refl 1, fun d hd => by
      simp only [List.mem_singleton] at hd; subst hd; exact hmProps, fun x hxlen => ?_⟩
    simp only [List.mem_singleton, exists_eq_left]
    constructor
    · intro hAx
      have hxSlice : x ∈ a :: as := by
        rw [← hslice]; exact (mem_sliceWords_iff A n x).mpr ⟨hxlen, hAx⟩
      exact pickPreMax_ge pre a as x hxSlice
    · intro hxm
      exact hdc x m hmProps.2 hxm

/-! ### Binary-Search Cut Linearization on Sorted Preorders -/

/-- A list of words `xs` is sorted in non-decreasing `pre` order. -/
def IsPreSorted (pre : TotalPreorder) (xs : List Word) : Prop :=
  ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≤ j → pre.le xs[i] xs[j] = true

/-- Binary-search loop finding the boundary index `k ∈ [lo, hi]` of a monotone Boolean prefix
predicate `p : ℕ → Bool`, returning `(cutIndex, queriesUsed)`. -/
def binarySearchCutLoop (p : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if p mid then
      let r := binarySearchCutLoop p (mid + 1) hi
      (r.1, r.2 + 1)
    else
      let r := binarySearchCutLoop p lo mid
      (r.1, r.2 + 1)
  else
    (lo, 0)
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Correctness invariant of `binarySearchCutLoop`: if `p` is `true` below `lo` and `false` at
and above `hi` (monotone cut), then the returned cut index `k` lies in `[lo, hi]` and satisfies
`∀ i, i < k → p i = true` and `∀ i, k ≤ i → p i = false`. -/
theorem binarySearchCutLoop_spec (p : ℕ → Bool) (hmono : ∀ i j, i ≤ j → p j = true → p i = true) :
    ∀ (d lo hi : ℕ), hi - lo ≤ d → lo ≤ hi →
      (∀ i, i < lo → p i = true) →
      (∀ i, hi ≤ i → p i = false) →
      let res := binarySearchCutLoop p lo hi
      lo ≤ res.1 ∧ res.1 ≤ hi ∧
      (∀ i, i < res.1 → p i = true) ∧
      (∀ i, res.1 ≤ i → p i = false)
  | 0, lo, hi, hd, hle, hbelow, habove => by
    have heq : lo = hi := by omega
    subst heq
    rw [binarySearchCutLoop]
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨Nat.le_refl _, Nat.le_refl _, hbelow, habove⟩
  | d + 1, lo, hi, hd, hle, hbelow, habove => by
    rw [binarySearchCutLoop]
    split
    · next hlt =>
      dsimp only
      set mid := (lo + hi) / 2
      have hmidGe : lo ≤ mid := by omega
      have hmidLt : mid < hi := by omega
      cases hpm : p mid with
      | true =>
        simp only [↓reduceIte]
        have hbelow' : ∀ i, i < mid + 1 → p i = true := by
          intro i hi'
          exact hmono i mid (by omega) hpm
        have hih := binarySearchCutLoop_spec p hmono d (mid + 1) hi (by omega) (by omega)
          hbelow' habove
        exact ⟨by omega, hih.2.1, hih.2.2.1, hih.2.2.2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have habove' : ∀ i, mid ≤ i → p i = false := by
          intro i hi'
          cases hpi : p i with
          | false => rfl
          | true =>
            have hct := hmono mid i hi' hpi
            rw [hpm] at hct
            cases hct
        have hih := binarySearchCutLoop_spec p hmono d lo mid (by omega) (by omega)
          hbelow habove'
        exact ⟨hih.1, by omega, hih.2.2.1, hih.2.2.2⟩
    · next hnlt =>
      have heq : lo = hi := by omega
      subst heq
      exact ⟨Nat.le_refl _, Nat.le_refl _, hbelow, habove⟩

/-- Exact query-count power bound for `binarySearchCutLoop`: if `hi - lo < 2 ^ k`, the search
makes at most `k` queries. -/
theorem binarySearchCutLoop_queries_pow (p : ℕ → Bool) :
    ∀ (k lo hi : ℕ), hi - lo < 2 ^ k → (binarySearchCutLoop p lo hi).2 ≤ k
  | 0, lo, hi, hlt => by
    have hge : ¬ lo < hi := by
      have : hi - lo = 0 := by simpa using hlt
      omega
    rw [binarySearchCutLoop]
    simp [hge]
  | k + 1, lo, hi, hlt => by
    rw [binarySearchCutLoop]
    split
    · next hlo =>
      dsimp only
      set mid := (lo + hi) / 2
      have h1 : hi - (mid + 1) < 2 ^ k := by rw [Nat.pow_succ] at hlt; omega
      have h2 : mid - lo < 2 ^ k := by rw [Nat.pow_succ] at hlt; omega
      cases p mid
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.succ_le_succ (binarySearchCutLoop_queries_pow p k lo mid h2)
      · simp only [↓reduceIte]
        exact Nat.succ_le_succ (binarySearchCutLoop_queries_pow p k (mid + 1) hi h1)
    · exact Nat.zero_le _

/-- **Ko (1983) Preorder Binary-Search Linearization Lemma (`ko83_preorder_binary_search_advice`):**
On any `pre`-sorted finite list `xs` of length `N` and any downward-closed language `A`, binary
search locates the exact boundary index `k ≤ N` in at most `⌈log₂(N + 1)⌉` oracle queries such
that `∀ i < N, A xs[i] = true ↔ i < k`. -/
theorem ko83_preorder_binary_search_advice {A : Word → Bool} {pre : TotalPreorder}
    (hdc : IsDownwardClosed A pre) (xs : List Word) (hsort : IsPreSorted pre xs) :
    let p : ℕ → Bool := fun i => if h : i < xs.length then A xs[i] else false
    let res := binarySearchCutLoop p 0 xs.length
    res.1 ≤ xs.length ∧
    res.2 ≤ Nat.clog 2 (xs.length + 1) ∧
    ∀ i (hi : i < xs.length), A xs[i] = true ↔ i < res.1 := by
  intro p res
  have hmono : ∀ i j, i ≤ j → p j = true → p i = true := by
    intro i j hij hpj
    dsimp only [p] at hpj ⊢
    split at hpj
    · next hj =>
      have hi : i < xs.length := Nat.lt_of_le_of_lt hij hj
      simp only [hi, ↓reduceDIte]
      exact hdc xs[i] xs[j] hpj (hsort i j hi hj hij)
    · cases hpj
  have hspec := binarySearchCutLoop_spec p hmono xs.length 0 xs.length (by omega) (Nat.zero_le _)
    (fun i hi => by omega) (fun i hi => by simp [p, Nat.not_lt.mpr hi])
  have hpow : xs.length - 0 < 2 ^ Nat.clog 2 (xs.length + 1) := by
    have hle := Nat.le_pow_clog (by decide : 1 < 2) (xs.length + 1)
    omega
  have hq := binarySearchCutLoop_queries_pow p (Nat.clog 2 (xs.length + 1)) 0 xs.length hpow
  refine ⟨hspec.2.1, hq, fun i hi => ?_⟩
  constructor
  · intro hAi
    by_contra hge
    have hfalse := hspec.2.2.2 i (Nat.le_of_not_lt hge)
    simp [p, hi, hAi] at hfalse
  · intro hilt
    have htrue := hspec.2.2.1 i hilt
    simpa [p, hi] using htrue

/-! ### Bounded-Interval Total Preorders (`PreorderIntervalWitness`) -/

/-- Evaluates whether `x` lies inside any closed `pre`-interval `[lo, hi]` listed in `ivs`. -/
def evalIntervals (pre : TotalPreorder) (ivs : List (Word × Word)) (x : Word) : Bool :=
  ivs.any (fun p => pre.le p.1 x && pre.le x p.2)

/-- Concrete witness that `A ∩ {0,1}^n` is a union of at most `intervalBound(n)` closed intervals
under a total preorder `pre`. -/
structure PreorderIntervalWitness (A : Word → Bool) where
  -- Underlying total preorder.
  pre : TotalPreorder
  -- Polynomial bound on the number of intervals per length `n`.
  intervalBound : PolyBound
  -- Explicit list of closed intervals `(lo, hi)` at each length `n`.
  intervals : ℕ → List (Word × Word)
  -- Number of intervals at length `n` is bounded by `intervalBound.eval n`.
  intervals_length_le : ∀ n, (intervals n).length ≤ intervalBound.eval n
  -- All interval endpoints at length `n` have length `n`.
  endpoints_length : ∀ n p, p ∈ intervals n → p.1.length = n ∧ p.2.length = n
  -- Exact decision equivalence on length-`n` inputs.
  correct : ∀ n (x : Word), x.length = n → evalIntervals pre (intervals n) x = A x

/-- Flattens a list of pairs `(lo, hi)` into an alternating list `[lo₁, hi₁, lo₂, hi₂, ...]`. -/
def flattenPairs : List (Word × Word) → List Word
  | [] => []
  | (lo, hi) :: rest => lo :: hi :: flattenPairs rest

/-- Pairs adjacent elements of an unpacked list back into `(lo, hi)` intervals. -/
def pairUp : List Word → List (Word × Word)
  | [] => []
  | [_] => []
  | lo :: hi :: rest => (lo, hi) :: pairUp rest

/-- `pairUp (flattenPairs ivs) = ivs`. -/
theorem pairUp_flattenPairs : ∀ ivs : List (Word × Word), pairUp (flattenPairs ivs) = ivs
  | [] => rfl
  | (lo, hi) :: rest => by simp [flattenPairs, pairUp, pairUp_flattenPairs rest]

/-- `(flattenPairs ivs).length = 2 * ivs.length`. -/
theorem flattenPairs_length : ∀ ivs : List (Word × Word), (flattenPairs ivs).length = 2 * ivs.length
  | [] => rfl
  | (lo, hi) :: rest => by
    simp only [flattenPairs, List.length_cons, flattenPairs_length rest]
    omega

/-- Every word in `flattenPairs ivs` is an endpoint of some interval in `ivs`. -/
theorem mem_flattenPairs_length {n : ℕ} :
    ∀ {ivs : List (Word × Word)},
      (∀ p ∈ ivs, p.1.length = n ∧ p.2.length = n) →
      ∀ w ∈ flattenPairs ivs, w.length = n
  | [], _, _, h => by cases h
  | (lo, hi) :: rest, hp, w, hw => by
    simp only [flattenPairs, List.mem_cons] at hw
    have h0 := hp (lo, hi) (List.mem_cons_self ..)
    rcases hw with rfl | rfl | hrest
    · exact h0.1
    · exact h0.2
    · exact mem_flattenPairs_length (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) w hrest

/-- Every bounded-interval total-preorder language lies in `InConcretePPoly`. -/
def preorderIntervals_to_polyAdvice {A : Word → Bool} (w : PreorderIntervalWitness A) :
    PolyAdviceWitness A where
  evalAdv n adv x :=
    match n with
    | 0 => match adv with | true :: _ => true | _ => false
    | m + 1 => evalIntervals w.pre (pairUp (unpackWordList (m + 1) adv)) x
  adviceBound :=
    ⟨max (w.intervalBound.deg + 1) 2 + 2,
      2 * (w.intervalBound.const * w.intervalBound.const + 3) + 2⟩
  advice n :=
    match n with
    | 0 => [A []]
    | m + 1 => packWordList (m + 1) (flattenPairs (w.intervals (m + 1)))
  advice_length_le n := by
    cases n with
    | zero =>
      dsimp only [PolyBound.eval]
      simp only [List.length_singleton, Nat.zero_pow (Nat.succ_pos _), Nat.zero_add]
      omega
    | succ m =>
      dsimp only [PolyBound.eval]
      set k := m + 1
      have hlen : ∀ u ∈ flattenPairs (w.intervals k), u.length = k :=
        mem_flattenPairs_length (w.endpoints_length k)
      have hpack := packWordList_length_le k (flattenPairs (w.intervals k)) hlen
      have hk0 : k ≠ 0 := Nat.succ_ne_zero m
      simp only [hk0, ↓reduceIte, Nat.add_zero] at hpack
      rw [flattenPairs_length] at hpack
      have hiv := w.intervals_length_le k
      unfold PolyBound.eval at hiv
      have hmul : 2 * (w.intervals k).length * k ≤
          2 * ((k ^ w.intervalBound.deg + w.intervalBound.const) * k) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right k hiv)
      have hb := poly_mul_n_bound w.intervalBound.deg w.intervalBound.const k
      set E := max (w.intervalBound.deg + 1) 2 + 1
      have h2pow : 2 * k ^ E ≤ k ^ (E + 1) + 2 := by
        cases m with
        | zero => simp [k]
        | succ m' =>
          have hk2 : 2 ≤ k := by omega
          have hm : 2 * k ^ E ≤ k * k ^ E := Nat.mul_le_mul_right (k ^ E) hk2
          have hpow : k ^ (E + 1) = k * k ^ E := by
            rw [Nat.pow_succ, Nat.mul_comm]
          omega
      change (packWordList k (flattenPairs (w.intervals k))).length ≤
        k ^ (E + 1) + (2 * (w.intervalBound.const * w.intervalBound.const + 3) + 2)
      omega
  correct n x hxlen := by
    cases n with
    | zero =>
      have hx : x = [] := List.eq_nil_of_length_eq_zero hxlen
      subst hx
      cases A [] <;> rfl
    | succ m =>
      have hlen : ∀ u ∈ flattenPairs (w.intervals (m + 1)), u.length = m + 1 :=
        mem_flattenPairs_length (w.endpoints_length (m + 1))
      simp only [unpackWordList_packWordList_succ m _ hlen, pairUp_flattenPairs]
      exact w.correct (m + 1) x hxlen

/-- Bounded-interval total-preorder languages lie in `InConcretePPoly`. -/
theorem preorderIntervals_in_Ppoly {A : Word → Bool} (w : PreorderIntervalWitness A) :
    InConcretePPoly A :=
  ⟨preorderIntervals_to_polyAdvice w⟩

/-! ### Weakly P-Selective Sets (`WeakPSelector`, `IsWeakPSelective`) -/

/-- Concrete Ko (1983) weak P-selectivity witness: a sound partial certification relation
`cert x y` (`y ∈ A ∧ cert x y → x ∈ A`) admitting, at every input length `n`, a polynomial-size
witness set `D_n ⊆ A ∩ {0,1}^n` (`|D_n| ≤ domBound(n)`) certifying every member of
`A ∩ {0,1}^n`. -/
structure WeakPSelector (A : Word → Bool) where
  -- Partial certification relation: `cert x y = true` means `y ∈ A` certifies `x ∈ A`.
  cert : Word → Word → Bool
  -- Polynomial bound on the dominating witness-set size at each length `n`.
  domBound : PolyBound
  -- Soundness: a true member `y ∈ A` never falsely certifies `x ∉ A`.
  sound : ∀ x y, A y = true → cert x y = true → A x = true
  -- Existence of a polynomial-size certifying cover at every length `n`.
  exists_cover : ∀ n : ℕ, ∃ D : List Word,
    D.length ≤ domBound.eval n ∧
    (∀ d ∈ D, d.length = n ∧ A d = true) ∧
    ∀ x : Word, x.length = n → (A x = true ↔ x ∈ D ∨ ∃ d ∈ D, cert x d = true)

/-- Weak P-selectivity predicate (`IsWeakPSelective A`). -/
def IsWeakPSelective (A : Word → Bool) : Prop :=
  Nonempty (WeakPSelector A)

/-- **Hierarchy Inclusion (`IsPSelective A → IsWeakPSelective A`):**
Every P-selective set is weakly P-selective with certification relation
`cert x y := decide (f x y = x ∨ f y x = x)` and dominating-set bound `n + 1`
(via Flagship Theorem 1's tournament dominating set!). -/
def PSelector.toWeakPSelector {A : Word → Bool} (p : PSelector A) : WeakPSelector A where
  cert x y := decide (p.sel x y = x ∨ p.sel y x = x)
  domBound := ⟨1, 1⟩
  sound x y hAy hcert := by
    simp only [decide_eq_true_eq] at hcert
    rcases hcert with h1 | h2
    · have hm := p.sound x y (Or.inr hAy); rwa [h1] at hm
    · have hm := p.sound y x (Or.inl hAy); rwa [h2] at hm
  exists_cover n := by
    have h := ko83_tournament_advice_lemma p n
    refine ⟨ko83AdviceSet p n, by simpa [PolyBound.eval] using h.2.1, h.1, fun x hxlen => ?_⟩
    have hev := h.2.2.2.1 x hxlen
    rw [← hev]
    simp only [evalDomAdvice, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨d, hd, (rfl | h1) | h2⟩
      · exact Or.inl hd
      · exact Or.inr ⟨d, hd, Or.inl h1⟩
      · exact Or.inr ⟨d, hd, Or.inr h2⟩
    · rintro (hxD | ⟨d, hd, h1 | h2⟩)
      · exact ⟨x, hxD, Or.inl (Or.inl rfl)⟩
      · exact ⟨d, hd, Or.inl (Or.inr h1)⟩
      · exact ⟨d, hd, Or.inr h2⟩

/-- Every P-selective set is weakly P-selective. -/
theorem isPSelective_imp_isWeakPSelective {A : Word → Bool} :
    IsPSelective A → IsWeakPSelective A
  | ⟨p⟩ => ⟨p.toWeakPSelector⟩

/-- Every downward-closed total-preorder set is weakly P-selective with constant cover bound `1`. -/
def downwardClosed_toWeakPSelector {A : Word → Bool} {pre : TotalPreorder}
    (hdc : IsDownwardClosed A pre) : WeakPSelector A where
  cert x y := pre.le x y
  domBound := ⟨0, 1⟩
  sound x y hAy hle := hdc x y hAy hle
  exists_cover n := by
    obtain ⟨D, hlen, hsub, hcov⟩ := downwardClosed_single_advice hdc n
    refine ⟨D, by simpa [PolyBound.eval] using Nat.le_trans hlen (by omega), hsub, fun x hxlen => ?_⟩
    rw [hcov x hxlen]
    constructor
    · exact Or.inr
    · rintro (hxD | hex)
      · exact ⟨x, hxD, pre.refl x⟩
      · exact hex

/-- Downward-closed total-preorder sets are weakly P-selective. -/
theorem downwardClosed_imp_isWeakPSelective {A : Word → Bool} {pre : TotalPreorder}
    (hdc : IsDownwardClosed A pre) : IsWeakPSelective A :=
  ⟨downwardClosed_toWeakPSelector hdc⟩

/-- Concrete polynomial sparsity predicate: `|A ∩ {0,1}^n| ≤ bound(n)` for all `n`. -/
def IsSparse (A : Word → Bool) : Prop :=
  ∃ bound : PolyBound, ∀ n : ℕ, (sliceWords A n).length ≤ bound.eval n

/-- **Every Sparse Language is Weakly P-Selective:**
Taking the identity certification relation `cert x y := decide (x = y)` and `D_n := sliceWords A n`
witnesses `IsWeakPSelective A` for every polynomially sparse language `A`. -/
theorem sparse_isWeakPSelective {A : Word → Bool} (hs : IsSparse A) : IsWeakPSelective A := by
  rcases hs with ⟨bound, hbound⟩
  refine ⟨{
    cert := fun x y => decide (x = y)
    domBound := bound
    sound := fun x y hAy hxy => by
      simp only [decide_eq_true_eq] at hxy
      rwa [hxy]
    exists_cover := fun n =>
      ⟨sliceWords A n, hbound n, fun d hd => (mem_sliceWords_iff A n d).mp hd, fun x hxlen => by
        constructor
        · intro hAx; exact Or.inl ((mem_sliceWords_iff A n x).mpr ⟨hxlen, hAx⟩)
        · rintro (hxS | ⟨d, hd, hxd⟩)
          · exact ((mem_sliceWords_iff A n x).mp hxS).2
          · simp only [decide_eq_true_eq] at hxd
            subst hxd
            exact ((mem_sliceWords_iff A n x).mp hd).2⟩
  }⟩

/-- **Weakly P-Selective Sets Lie in `P/poly` (`weakPSelective_in_Ppoly`):**
Every weakly P-selective language admits a concrete `PolyAdviceWitness A` packing its
polynomial-size certifying cover `D_n` into a flat polynomial-length bitstring. -/
theorem weakPSelective_in_Ppoly {A : Word → Bool} (hw : IsWeakPSelective A) :
    InConcretePPoly A := by
  rcases hw with ⟨w⟩
  choose D hDlen hDsub hDcov using w.exists_cover
  refine ⟨{
    evalAdv := fun n adv x =>
      (unpackWordList n adv).any (fun d => decide (x = d) || w.cert x d)
    adviceBound := ⟨max (w.domBound.deg + 1) 2 + 1, w.domBound.const * w.domBound.const + 3⟩
    advice := fun n => packWordList n (D n)
    advice_length_le := fun n => by
      have hpack := packWordList_length_le n (D n) (fun d hd => (hDsub n d hd).1)
      have h1 : (D n).length * n + (if n = 0 then 1 else 0) ≤
          (n ^ w.domBound.deg + w.domBound.const) * n + 1 := by
        have hd := hDlen n
        unfold PolyBound.eval at hd
        have hmul := Nat.mul_le_mul_right n hd
        split <;> omega
      exact Nat.le_trans hpack (Nat.le_trans h1 (poly_mul_n_bound w.domBound.deg w.domBound.const n))
    correct := fun n x hxlen => by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        mem_unpackWordList_packWordList n (D n) (fun d hd => (hDsub n d hd).1)]
      rw [hDcov n x hxlen]
      constructor
      · rintro ⟨d, hd, rfl | hcert⟩
        · exact Or.inl hd
        · exact Or.inr ⟨d, hd, hcert⟩
      · rintro (hxD | ⟨d, hd, hcert⟩)
        · exact ⟨x, hxD, Or.inl rfl⟩
        · exact ⟨d, hd, Or.inr hcert⟩
  }⟩

end PNP.Ko83WeakPSelectiveAndAdviceCore
