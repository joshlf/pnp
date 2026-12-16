/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.DM02KnowledgeCompilationMapCore
import PNP.DCM20DDNNFRectangleCoverCore
import PNP.DeHaan18DNNFRectCoverCore

/-!
# Exponential `DNNF` Lower & Upper Bounds for Linear Orders (`DeHaan18`)

This module formalizes all main theorems, lemmas, propositions, and repaired proof steps of
Ronald de Haan, *"Expressing Linear Orders Requires Exponential-Size DNNFs"* (`arXiv:1807.06397v3`,
May 2019, `CC-BY`), strictly over general (non-deterministic) `DM02.IsDNNF` circuits with zero
black boxes:

1. **Repaired `Lemma 4` (Balanced 2-Coloring of `K_n` → Bicolored Vertices):**
   - For every `n ≥ 2` and every 2-coloring `ρ : Fin (numPairs n) → Bool` with at least `|E|/3`
     red edges and at least `|E|/3` green edges (`3 * |E_red| ≥ |E|` and `3 * |E_green| ≥ |E|`),
     at least `n / 100` vertices (`100 * |B| ≥ n`) have both red degree and green degree `≥ n / 100`
     (`lemma4_balanced_coloring_bicolored_vertices`).
   - Accompanied by explicit formal receipts documenting the manuscript's three arithmetic gaps in
     `Lemma 4`: literal `n/3` sparse-matching counterexample (`lemma4_erratum_n_div_3_sparse_matching`),
     exact Group-3 fraction `989/30000 < 1/30` and `n = 233` threshold plus Markov-at-mean refutation
     and `+29/1875` Markov-split slack (`lemma4_erratum_group3_fraction_and_markov`).
2. **Repaired `Lemma 5` (Disjoint Mixed Triangles & `6^k` Equal-Size Pattern Partition):**
   - Greedy packing extracts `⌊n / 300⌋` pairwise vertex-disjoint mixed triangles (repairing the
     manuscript's `n / 200` claim, whose `3 * (n / 200)` vertices exceed the `n / 100` budget:
     `lemma5_erratum_n_div_200_exceeds_budget`), and majority split extracts `k ≥ ⌊n / 600⌋` disjoint
     monotype mixed triangles.
   - An explicit `S_3^k` permutation-group action partitions `Equiv.Perm (Fin n)` into `6^k`
     equal-size fibers, and every balanced rectangle `r ⊆ Mod(lin_n)` omits at least one forbidden
     pattern per triangle, proving `6^k * modelCount r.eval ≤ 5^k * n!`
     (`six_pattern_partition_rect_bound`).
   - Using `(6/5)^4 = 1296/625 > 2`, yields `2^(n / 2400) * modelCount r.eval ≤ n!`,
     `2^(n / 5200) * modelCount r.eval ≤ n!`, and the floor-free `c = 1/5200` bound
     `2^n * (modelCount r.eval)^5200 ≤ (n!)^5200` for all `n ≥ 600`
     (`lemma5_balanced_rect_linRel_bound`).
3. **`Theorem 3` (Unconditional `2^{Ω(n)}` General `DM02.IsDNNF` Lower Bound):**
   - Combining `DeHaan18DNNFRectCoverCore.dnnf_balanced_rect_cover` (and
     `dnnf_balanced_rect_cover_of_size`) with `Lemma 5` proves that EVERY general non-deterministic
     `DM02.IsDNNF` `G` computing `linRel n` satisfies `2^(n / 2400) ≤ G.edgeSize`,
     `2^(n / 5200) ≤ G.edgeSize`, `2^(n / 4800) ≤ G.size`, `2^(n / 10400) ≤ G.size`, and for
     `n ≥ 600`, `2^n ≤ G.edgeSize^5200` and `2^n ≤ G.size^10400` (`deHaan18_dnnf_linRel_exp_lb`).
4. **`Proposition 6` (`≤ (n + 1) * 2^n` General `DM02.IsDNNF` Upper Bound):**
   - Constructive, computable dynamic-programming `IsDNNF` circuit `linRelDNNF n` expressing
     `linRel n` with exact size `(linRelDNNF n).size ≤ (n + 1) * 2^n` (`deHaan18_dnnf_linRel_ub`).
5. **`Definition 7` & `Proposition 8` (`lin-top_{n,k}` & `n^{O(k)}` `DM02.IsDNNF` Upper Bound):**
   - Resolves the `Def 7` vs. `Prop 8` variable-set orientation clash via ordered distinct pairs
     `ordPairIdx : {i ≠ j} ≃ Fin (n * (n - 1))` (with `linTop_orientation_clash_witness` proving
     that unordered pairs with `x_{j,i} := ¬x_{i,j}` make `¬x_{i,j} ∧ ¬x_{j,i}` unsatisfiable for
     `n - k ≥ 2`), proves equivalence with `Definition 7` (`linTop_iff_def7`), and constructs the
     `n^{O(k)}` `DM02.IsDNNF` circuit `linTopDNNF n k` (`deHaan18_dnnf_linTop_ub`).
-/

set_option autoImplicit false

namespace PNP.DeHaan18DNNFLinOrdersLB

open PNP.DM02KnowledgeCompilationMapCore
open PNP.DCM20DDNNFRectangleCoverCore
open PNP.DeHaan18DNNFRectCoverCore

/-- Pointwise congruence for `List.any`. -/
private theorem listAnyCongr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a (List.mem_cons_self ..),
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-! ## Section 1: Repaired `Lemma 4` (Balanced 2-Coloring of `K_n` & Manuscript Errata) -/

/-- Set of red (`true`) edges under a 2-coloring `ρ : Fin (numPairs n) → Bool` of `K_n`. -/
def redEdges {n : Nat} (ρ : Fin (numPairs n) → Bool) : Finset (Fin (numPairs n)) :=
  Finset.univ.filter fun e => ρ e = true

/-- Set of green (`false`) edges under a 2-coloring `ρ : Fin (numPairs n) → Bool` of `K_n`. -/
def greenEdges {n : Nat} (ρ : Fin (numPairs n) → Bool) : Finset (Fin (numPairs n)) :=
  Finset.univ.filter fun e => ρ e = false

/-- Red degree of vertex `v` under 2-coloring `ρ`. -/
def redDeg {n : Nat} (ρ : Fin (numPairs n) → Bool) (v : Fin n) : Nat :=
  (Finset.univ.filter fun w : Fin n =>
    if h : w ≠ v then ρ (edgeIdx v w h.symm) = true else False).card

/-- Green degree of vertex `v` under 2-coloring `ρ`. -/
def greenDeg {n : Nat} (ρ : Fin (numPairs n) → Bool) (v : Fin n) : Nat :=
  (Finset.univ.filter fun w : Fin n =>
    if h : w ≠ v then ρ (edgeIdx v w h.symm) = false else False).card

/-- Vertices of `K_n` having both red degree and green degree at least `n / 100` (encoded without
division as `n ≤ 100 * redDeg ρ v ∧ n ≤ 100 * greenDeg ρ v`). -/
def bicoloredVerts {n : Nat} (ρ : Fin (numPairs n) → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => n ≤ 100 * redDeg ρ v ∧ n ≤ 100 * greenDeg ρ v

/-- For every vertex `v`, `redDeg ρ v + greenDeg ρ v = n - 1`. -/
theorem redDeg_add_greenDeg {n : Nat} (ρ : Fin (numPairs n) → Bool) (v : Fin n) :
    redDeg ρ v + greenDeg ρ v = n - 1 := by
  unfold redDeg greenDeg
  rw [← Finset.card_union_of_disjoint]
  · have hun :
        (Finset.univ.filter fun w : Fin n =>
          if h : w ≠ v then ρ (edgeIdx v w h.symm) = true else False) ∪
        (Finset.univ.filter fun w : Fin n =>
          if h : w ≠ v then ρ (edgeIdx v w h.symm) = false else False) =
        Finset.univ.erase v := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      split_ifs with h
      · cases ρ (edgeIdx v w h.symm) <;> simp [h]
      · simp [h]
    rw [hun, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    split_ifs at h1 h2 with h
    rw [h1] at h2; cases h2

/-- Handshaking lemma for a color `b : Bool`: summing `b`-degrees across all vertices equals twice
the number of `b`-colored edges. -/
private theorem sum_colorDeg_eq_two_mul {n : Nat} (ρ : Fin (numPairs n) → Bool) (b : Bool) :
    ∑ v : Fin n, (Finset.univ.filter fun w : Fin n =>
      if h : w ≠ v then ρ (edgeIdx v w h.symm) = b else False).card =
    2 * (Finset.univ.filter fun e : Fin (numPairs n) => ρ e = b).card := by
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
    if h : p.1 ≠ p.2 then ρ (edgeIdx p.1 p.2 h) = b else False
  have hsumP : ∑ v : Fin n, (Finset.univ.filter fun w : Fin n =>
      if h : w ≠ v then ρ (edgeIdx v w h.symm) = b else False).card = P.card := by
    let emb (v : Fin n) : Fin n ↪ Fin n × Fin n :=
      ⟨fun w => (v, w), fun _ _ h => (Prod.mk.inj h).2⟩
    have hEq : P = Finset.univ.biUnion fun v : Fin n =>
        (Finset.univ.filter fun w : Fin n =>
          if h : w ≠ v then ρ (edgeIdx v w h.symm) = b else False).map (emb v) := by
      ext ⟨v, w⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, emb]
      constructor
      · intro hvw
        refine ⟨v, w, ?_, rfl⟩
        split_ifs at hvw with h1
        split_ifs with h2
        · exact hvw
        · exact absurd h1.symm h2
      · rintro ⟨v', w', hmem, hEq'⟩
        rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
        split_ifs at hmem with h1
        split_ifs with h2
        · exact hmem
        · exact absurd h1.symm h2
    rw [hEq, Finset.card_biUnion]
    · simp only [Finset.card_map]
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map, emb] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, hEq'⟩
      exact hne (Prod.mk.inj hEq').1.symm
  rw [hsumP]
  let P_lt := P.filter fun p => p.1.val < p.2.val
  let P_gt := P.filter fun p => p.2.val < p.1.val
  have hpart : P = P_lt ∪ P_gt := by
    ext ⟨v, w⟩
    simp only [P_lt, P_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hne : v ≠ w := by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        by_contra heq; simp [heq] at hp
      have hvn := Fin.val_ne_of_ne hne
      rcases Nat.lt_or_gt_of_ne hvn with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [P_lt, P_gt, Finset.mem_filter] at h1 h2
    omega
  have hcard_lt : P_lt.card = (Finset.univ.filter fun e : Fin (numPairs n) => ρ e = b).card := by
    refine Finset.card_bij
      (fun p hp =>
        have hlt : p.1.val < p.2.val := (Finset.mem_filter.1 hp).2
        pairIdx p.1 p.2 hlt)
      ?_ ?_ ?_
    · intro ⟨v, w⟩ hp
      simp only [P_lt, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨h1, hlt⟩
      have hne : v ≠ w := fun heq => by subst heq; exact Nat.lt_irrefl _ hlt
      rw [dite_eq_left_of_eq_true (eq_true hne)] at h1
      rwa [edgeIdx_of_lt hne hlt] at h1
    · intro ⟨v₁, w₁⟩ hp₁ ⟨v₂, w₂⟩ hp₂ hEq
      have hlt₁ : v₁.val < w₁.val := (Finset.mem_filter.1 hp₁).2
      have hlt₂ : v₂.val < w₂.val := (Finset.mem_filter.1 hp₂).2
      rcases pairIdx_inj hlt₁ hlt₂ hEq with ⟨rfl, rfl⟩
      rfl
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases hu : unpairIdx n e with ⟨⟨v, w⟩, hlt⟩
      have heEq : pairIdx v w hlt = e := by
        have hpu := pairIdx_unpairIdx n e; dsimp only at hpu; rw [hu] at hpu; exact hpu
      have hne : v ≠ w := fun heq => by subst heq; exact Nat.lt_irrefl _ hlt
      refine ⟨(v, w), ?_, heEq⟩
      simp only [P_lt, P, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hlt⟩
      rw [dite_eq_left_of_eq_true (eq_true hne), edgeIdx_of_lt hne hlt, heEq]; exact he
  have hcard_gt : P_gt.card = P_lt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨v, w⟩ hp
      simp only [P_gt, P_lt, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨h1, hgt⟩
      refine ⟨?_, hgt⟩
      split_ifs at h1 with hne
      split_ifs with hne'
      · rwa [edgeIdx_symm w v hne']
      · exact absurd hne.symm hne'
    · intro ⟨v₁, w₁⟩ _ ⟨v₂, w₂⟩ _ hEq
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; rfl
    · intro ⟨v, w⟩ hp
      simp only [P_lt, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(w, v), ?_, rfl⟩
      simp only [P_gt, P, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hp.2⟩
      have h1 := hp.1
      split_ifs at h1 with hne
      rw [dite_eq_left_of_eq_true (eq_true hne.symm), edgeIdx_symm w v hne.symm]
      exact h1
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard_gt, hcard_lt, two_mul]

/-- Handshaking identity for green edges: `∑ v, greenDeg ρ v = 2 * (greenEdges ρ).card`. -/
theorem sum_greenDeg_eq_two_mul {n : Nat} (ρ : Fin (numPairs n) → Bool) :
    ∑ v : Fin n, greenDeg ρ v = 2 * (greenEdges ρ).card :=
  sum_colorDeg_eq_two_mul ρ false

/-- Handshaking identity for red edges: `∑ v, redDeg ρ v = 2 * (redEdges ρ).card`. -/
theorem sum_redDeg_eq_two_mul {n : Nat} (ρ : Fin (numPairs n) → Bool) :
    ∑ v : Fin n, redDeg ρ v = 2 * (redEdges ρ).card :=
  sum_colorDeg_eq_two_mul ρ true

/-- Cut upper bound: for any vertex subset `A ⊆ Fin n` with complement `B = univ \ A`,
`2 * |E_green| ≤ 2 * (∑ v ∈ A, greenDeg ρ v) + |B| * (|B| - 1)`. -/
private theorem two_mul_greenEdges_le_cut {n : Nat} (ρ : Fin (numPairs n) → Bool)
    (A : Finset (Fin n)) :
    let B := Finset.univ \ A
    2 * (greenEdges ρ).card ≤ 2 * (∑ v ∈ A, greenDeg ρ v) + B.card * (B.card - 1) := by
  set B := Finset.univ \ A
  have hpartSum : ∑ v : Fin n, greenDeg ρ v =
      (∑ v ∈ A, greenDeg ρ v) + (∑ v ∈ B, greenDeg ρ v) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    have hun : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    rw [hun]
  let crossB (v : Fin n) : Finset (Fin n) :=
    A.filter fun w => if h : w ≠ v then ρ (edgeIdx v w h.symm) = false else False
  let innerB (v : Fin n) : Finset (Fin n) :=
    B.filter fun w => if h : w ≠ v then ρ (edgeIdx v w h.symm) = false else False
  have hdegSplit : ∀ v ∈ B, greenDeg ρ v = (crossB v).card + (innerB v).card := by
    intro v _
    unfold greenDeg
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w
      simp only [crossB, innerB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        B, Finset.mem_sdiff]
      by_cases hwA : w ∈ A <;> simp [hwA]
    · rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [crossB, innerB, Finset.mem_filter, B, Finset.mem_sdiff] at h1 h2
      exact h2.1.2 h1.1
  have hinnerLe : ∑ v ∈ B, (innerB v).card ≤ B.card * (B.card - 1) := by
    have hpt : ∀ v ∈ B, (innerB v).card ≤ B.card - 1 := by
      intro v hvB
      have hsub : innerB v ⊆ B.erase v := by
        intro w hw
        simp only [innerB, Finset.mem_filter] at hw
        refine Finset.mem_erase.2 ⟨?_, hw.1⟩
        intro hwv; subst hwv; simp at hw
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem hvB] at hc
    calc ∑ v ∈ B, (innerB v).card ≤ ∑ _v ∈ B, (B.card - 1) := Finset.sum_le_sum hpt
      _ = B.card * (B.card - 1) := by simp
  have hcrossLe : ∑ v ∈ B, (crossB v).card ≤ ∑ w ∈ A, greenDeg ρ w := by
    have hbij : ∑ v ∈ B, (crossB v).card =
        ∑ w ∈ A, (B.filter fun v =>
          if h : v ≠ w then ρ (edgeIdx w v h.symm) = false else False).card := by
      have hL : ∑ v ∈ B, (crossB v).card =
          ((B ×ˢ A).filter fun p =>
            if h : p.2 ≠ p.1 then ρ (edgeIdx p.1 p.2 h.symm) = false else False).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_filter]
      have hR : ∑ w ∈ A, (B.filter fun v =>
            if h : v ≠ w then ρ (edgeIdx w v h.symm) = false else False).card =
          ((A ×ˢ B).filter fun p =>
            if h : p.2 ≠ p.1 then ρ (edgeIdx p.1 p.2 h.symm) = false else False).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.card_filter]
      rw [hL, hR]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨v, w⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
        have h2 := hp.2
        split_ifs at h2 with hne
        rw [dite_eq_left_of_eq_true (eq_true hne.symm), edgeIdx_symm w v hne]
        exact h2
      · intro ⟨v₁, w₁⟩ _ ⟨v₂, w₂⟩ _ hEq
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; rfl
      · intro ⟨w, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        refine ⟨(v, w), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
        have h2 := hp.2
        split_ifs at h2 with hne
        rw [dite_eq_left_of_eq_true (eq_true hne.symm), edgeIdx_symm v w hne]
        exact h2
    rw [hbij]
    refine Finset.sum_le_sum fun w _ => Finset.card_le_card fun v hv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.2
  have hsumB : ∑ v ∈ B, greenDeg ρ v ≤ (∑ w ∈ A, greenDeg ρ w) + B.card * (B.card - 1) := by
    calc ∑ v ∈ B, greenDeg ρ v
        = ∑ v ∈ B, ((crossB v).card + (innerB v).card) := Finset.sum_congr rfl hdegSplit
      _ = (∑ v ∈ B, (crossB v).card) + (∑ v ∈ B, (innerB v).card) := Finset.sum_add_distrib
      _ ≤ (∑ w ∈ A, greenDeg ρ w) + B.card * (B.card - 1) := Nat.add_le_add hcrossLe hinnerLe
  rw [← sum_greenDeg_eq_two_mul ρ, hpartSum]
  omega

/-- Half-case of `Lemma 4`: when at most `n / 2` vertices have strictly more green edges than red
edges and at least `|E| / 3` edges are green, at least `n / 100` vertices are bicolored. -/
private theorem lemma4_half_case {n : Nat} (hn : 2 ≤ n) (ρ : Fin (numPairs n) → Bool)
    (hgreen : numPairs n ≤ 3 * (greenEdges ρ).card)
    (hsmallG : 2 * (Finset.univ.filter fun v : Fin n => redDeg ρ v < greenDeg ρ v).card ≤ n) :
    n ≤ 100 * (bicoloredVerts ρ).card := by
  by_contra hltB
  push Not at hltB
  let Vred : Finset (Fin n) := Finset.univ.filter fun v => greenDeg ρ v ≤ redDeg ρ v
  let Vgreen : Finset (Fin n) := Finset.univ.filter fun v => redDeg ρ v < greenDeg ρ v
  have hcomp : Finset.univ \ Vred = Vgreen := by
    ext v; simp only [Vred, Vgreen, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
    omega
  let Rbad : Finset (Fin n) := Vred.filter fun v => n ≤ 100 * greenDeg ρ v
  have hRbadSub : Rbad ⊆ bicoloredVerts ρ := by
    intro v hv
    simp only [Rbad, Vred, bicoloredVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hsum := redDeg_add_greenDeg ρ v
    exact ⟨by omega, hv.2⟩
  have hRbadCard : 100 * Rbad.card < n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 100 (Finset.card_le_card hRbadSub)) hltB
  have hsumUpper : 200 * (∑ v ∈ Vred, greenDeg ρ v) ≤ 3 * n * (n - 1) := by
    have hsplit : ∑ v ∈ Vred, greenDeg ρ v =
        (∑ v ∈ Rbad, greenDeg ρ v) + (∑ v ∈ Vred \ Rbad, greenDeg ρ v) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have h1 : 2 * (∑ v ∈ Rbad, greenDeg ρ v) ≤ Rbad.card * (n - 1) := by
      rw [Finset.mul_sum]
      calc ∑ v ∈ Rbad, 2 * greenDeg ρ v ≤ ∑ _v ∈ Rbad, (n - 1) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvR := (Finset.mem_filter.1 hv).1
            have hle : greenDeg ρ v ≤ redDeg ρ v := (Finset.mem_filter.1 hvR).2
            have hsum := redDeg_add_greenDeg ρ v
            omega
        _ = Rbad.card * (n - 1) := by simp
    have h2 : 100 * (∑ v ∈ Vred \ Rbad, greenDeg ρ v) ≤ n * (n - 1) := by
      rw [Finset.mul_sum]
      have hcardLe : (Vred \ Rbad).card ≤ n :=
        (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
      calc ∑ v ∈ Vred \ Rbad, 100 * greenDeg ρ v ≤ ∑ _v ∈ Vred \ Rbad, (n - 1) := by
            refine Finset.sum_le_sum fun v hv => ?_
            simp only [Finset.mem_sdiff, Rbad, Finset.mem_filter] at hv
            have hnot : ¬(n ≤ 100 * greenDeg ρ v) := fun h => hv.2 ⟨hv.1, h⟩
            omega
        _ = (Vred \ Rbad).card * (n - 1) := by simp
        _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hcardLe
    have h3 : 100 * (Rbad.card * (n - 1)) ≤ n * (n - 1) := by
      calc 100 * (Rbad.card * (n - 1)) = (100 * Rbad.card) * (n - 1) := by ring
        _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt hRbadCard)
    rw [hsplit]
    nlinarith
  have hcut := two_mul_greenEdges_le_cut ρ Vred
  dsimp only at hcut
  rw [hcomp] at hcut
  have htwoE : 6 * (greenEdges ρ).card ≥ n * (n - 1) := by
    have h2 := two_mul_numPairs n; omega
  have hBsq : 4 * (Vgreen.card * (Vgreen.card - 1)) ≤ n * (n - 1) := by
    cases hb : Vgreen.card with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one]
      have h2m : 2 * (m + 1) ≤ n := by change 2 * Vgreen.card ≤ n at hsmallG; omega
      have hmul : 4 * ((m + 1) * m) = (2 * (m + 1)) * (2 * m) := by ring
      rw [hmul]
      exact Nat.mul_le_mul h2m (by omega)
  have hsumLower : n * (n - 1) ≤ 24 * (∑ v ∈ Vred, greenDeg ρ v) := by
    nlinarith
  have hpos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith

/-- Flipping edge colors swaps `redEdges`/`greenEdges` and preserves `bicoloredVerts`. -/
private theorem bicoloredVerts_flip {n : Nat} (ρ : Fin (numPairs n) → Bool) :
    bicoloredVerts (fun e => !ρ e) = bicoloredVerts ρ := by
  have hrg : ∀ v, redDeg (fun e => !ρ e) v = greenDeg ρ v := fun v => by
    unfold redDeg greenDeg; congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp
  have hgr : ∀ v, greenDeg (fun e => !ρ e) v = redDeg ρ v := fun v => by
    unfold redDeg greenDeg; congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp
  ext v
  simp only [bicoloredVerts, Finset.mem_filter, Finset.mem_univ, true_and, hrg, hgr, and_comm]

/-- **Repaired `Lemma 4` (`DeHaan18`):** for EVERY `n ≥ 2` and every 2-coloring
`ρ : Fin (numPairs n) → Bool` of `K_n` with at least `|E| / 3` red edges and at least `|E| / 3`
green edges, at least `n / 100` vertices (`n ≤ 100 * (bicoloredVerts ρ).card`) have both red
degree and green degree at least `n / 100`. -/
theorem lemma4_balanced_coloring_bicolored_vertices {n : Nat} (hn : 2 ≤ n)
    (ρ : Fin (numPairs n) → Bool)
    (hred : numPairs n ≤ 3 * (redEdges ρ).card)
    (hgreen : numPairs n ≤ 3 * (greenEdges ρ).card) :
    n ≤ 100 * (bicoloredVerts ρ).card := by
  let Vg := Finset.univ.filter fun v : Fin n => redDeg ρ v < greenDeg ρ v
  by_cases hle : 2 * Vg.card ≤ n
  · exact lemma4_half_case hn ρ hgreen hle
  · let ρ' : Fin (numPairs n) → Bool := fun e => !ρ e
    have hgreen' : numPairs n ≤ 3 * (greenEdges ρ').card := by
      have hEq : greenEdges ρ' = redEdges ρ := by
        ext e; simp [greenEdges, redEdges, ρ']
      rwa [hEq]
    have hsmallG' : 2 * (Finset.univ.filter fun v : Fin n =>
        redDeg ρ' v < greenDeg ρ' v).card ≤ n := by
      have hrg : ∀ v, redDeg ρ' v = greenDeg ρ v := fun v => by
        unfold redDeg greenDeg; congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ρ']
        split_ifs <;> simp
      have hgr : ∀ v, greenDeg ρ' v = redDeg ρ v := fun v => by
        unfold redDeg greenDeg; congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ρ']
        split_ifs <;> simp
      have hdisj : Disjoint (Finset.univ.filter fun v : Fin n => redDeg ρ' v < greenDeg ρ' v) Vg := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        simp only [Vg, Finset.mem_filter, Finset.mem_univ, true_and, hrg, hgr] at h1 h2
        omega
      have hsum : (Finset.univ.filter fun v : Fin n => redDeg ρ' v < greenDeg ρ' v).card + Vg.card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
      omega
    have hres := lemma4_half_case hn ρ' hgreen' hsmallG'
    rwa [bicoloredVerts_flip ρ] at hres

/-- **Erratum Receipt (`Lemma 4`, literal `n/3` vs. `|E|/3`):** for every `n ≥ 101`, the matching
coloring `ρ_match` coloring `{2k, 2k+1}` green has `n / 2 ≥ n / 3` green edges and `≥ n / 3` red
edges, yet every vertex has `greenDeg ≤ 1 < n / 100`, so `bicoloredVerts ρ_match = ∅`. This
formally refutes the literal `n/3` statement and necessitates `|E|/3`. -/
theorem lemma4_erratum_n_div_3_sparse_matching {n : Nat} (hn : 101 ≤ n) :
    ∃ ρ : Fin (numPairs n) → Bool,
      n / 3 ≤ (greenEdges ρ).card ∧
      n / 3 ≤ (redEdges ρ).card ∧
      bicoloredVerts ρ = ∅ := by
  let ρ : Fin (numPairs n) → Bool := fun e =>
    let p := (unpairIdx n e).1
    !(decide (p.1.val % 2 = 0 ∧ p.2.val = p.1.val + 1))
  have hmatchG : n / 2 ≤ (greenEdges ρ).card := by
    let f : Fin (n / 2) → Fin (numPairs n) := fun k =>
      pairIdx ⟨2 * k.val, by have := k.isLt; omega⟩ ⟨2 * k.val + 1, by have := k.isLt; omega⟩
        (by dsimp; omega)
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ hEq
      have h1 := (pairIdx_inj (by dsimp; omega) (by dsimp; omega) hEq).1
      have hval : 2 * k₁.val = 2 * k₂.val := congrArg Fin.val h1
      exact Fin.ext (by omega)
    have hsub : Finset.univ.image f ⊆ greenEdges ρ := by
      intro e he
      rcases Finset.mem_image.1 he with ⟨k, _, rfl⟩
      simp only [greenEdges, Finset.mem_filter, Finset.mem_univ, true_and, ρ, f]
      rw [unpairIdx_pairIdx]
      simp [Nat.mul_mod_right]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hdegLe1 : ∀ v : Fin n, greenDeg ρ v ≤ 1 := by
    intro v
    unfold greenDeg
    let partner : Nat := if v.val % 2 = 0 then v.val + 1 else v.val - 1
    have hsub : (Finset.univ.filter fun w : Fin n =>
        if h : w ≠ v then ρ (edgeIdx v w h.symm) = false else False) ⊆
        Finset.univ.filter fun w : Fin n => w.val = partner := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      split_ifs at hw with hne
      · by_cases hlt : v.val < w.val
        · rw [edgeIdx_of_lt hne.symm hlt] at hw
          simp only [ρ, unpairIdx_pairIdx, Bool.not_eq_false', decide_eq_true_eq] at hw
          simp [partner, hw.1, hw.2]
        · have hgt : w.val < v.val := by have := Fin.val_ne_of_ne hne; omega
          rw [edgeIdx_of_gt hne.symm hgt] at hw
          simp only [ρ, unpairIdx_pairIdx, Bool.not_eq_false', decide_eq_true_eq] at hw
          have hvodd : v.val % 2 = 1 := by omega
          simp only [partner, show ¬(v.val % 2 = 0) by omega, ↓reduceIte]
          omega
    have hcard1 : (Finset.univ.filter fun w : Fin n => w.val = partner).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
    exact (Finset.card_le_card hsub).trans hcard1
  have hgreenLe : (greenEdges ρ).card ≤ n := by
    have hs := sum_greenDeg_eq_two_mul ρ
    have hle : ∑ v : Fin n, greenDeg ρ v ≤ ∑ _v : Fin n, 1 :=
      Finset.sum_le_sum fun v _ => hdegLe1 v
    rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin, mul_one] at hle
    omega
  have hredGe : n / 3 ≤ (redEdges ρ).card := by
    have htot : (redEdges ρ).card + (greenEdges ρ).card = numPairs n := by
      rw [← Finset.card_union_of_disjoint]
      · have hun : redEdges ρ ∪ greenEdges ρ = Finset.univ := by
          ext e; simp only [redEdges, greenEdges, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and]; cases ρ e <;> simp
        rw [hun, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [redEdges, greenEdges, Finset.mem_filter] at h1 h2
        rw [h1.2] at h2; cases h2.2
    have h2e := two_mul_numPairs n
    have h100 : 100 * n ≤ n * (n - 1) := by
      calc 100 * n = n * 100 := by ring
        _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
    have hbig : 2 * n ≤ numPairs n := by omega
    omega
  refine ⟨ρ, by omega, hredGe, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  simp only [bicoloredVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  have hd := hdegLe1 v
  omega

/-- **Erratum Receipt (`Lemma 4`, Group-3 fraction `989/30000 < 1/30`, Markov-at-mean refutation,
and `+29/1875` Markov-split slack):** formally verifies the exact rational coefficients behind the
three manuscript gaps in the proof of `Lemma 4`. -/
theorem lemma4_erratum_group3_fraction_and_markov :
    ((1 : ℚ) / 3 - 10696 / 40000 = 989 / 15000) ∧
    ((989 : ℚ) / 30000 < 1 / 30) ∧
    ((1 : ℚ) / 30 - 989 / 30000 = 11 / 30000) ∧
    ((989 : ℚ) / 30000 * 233 ^ 2 + (7 / 300 : ℚ) * 233 < (1 / 30 : ℚ) * 233 ^ 2) ∧
    (1 * 359 + 269 * 15 ≥ 270 * 16 ∧ 1 < 12) ∧
    ((989 : ℚ) / 30000 - ((1 : ℚ) / 100 + (3 / 4 : ℚ) * (1 / 100)) = 29 / 1875) := by
  norm_num

/-! ## Section 2: Repaired `Lemma 5` (Disjoint Mixed Triangles & `6^k` Pattern Partition) -/

/-- An ordered triple `(a, b, c)` of pairwise distinct vertices in `Fin n`. -/
structure TriVert (n : Nat) where
  -- First vertex of the triangle.
  a : Fin n
  -- Second vertex of the triangle.
  b : Fin n
  -- Third vertex of the triangle.
  c : Fin n
  -- Distinctness of `a` and `b`.
  hab : a ≠ b
  -- Distinctness of `b` and `c`.
  hbc : b ≠ c
  -- Distinctness of `a` and `c`.
  hac : a ≠ c

/-- The 3-element vertex set `{t.a, t.b, t.c}` of a triangle. -/
def TriVert.verts {n : Nat} (t : TriVert n) : Finset (Fin n) :=
  {t.a, t.b, t.c}

/-- Every `TriVert` has exactly `3` vertices. -/
theorem TriVert.verts_card {n : Nat} (t : TriVert n) : t.verts.card = 3 := by
  unfold TriVert.verts
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [t.hbc]
  · simp [t.hab, t.hac]

/-- Union of vertex sets across a list of triangles. -/
def triListVerts {n : Nat} (L : List (TriVert n)) : Finset (Fin n) :=
  L.foldr (fun t acc => t.verts ∪ acc) ∅

/-- `triListVerts L` has cardinality at most `3 * L.length`. -/
theorem triListVerts_card_le {n : Nat} (L : List (TriVert n)) :
    (triListVerts L).card ≤ 3 * L.length := by
  induction L with
  | nil => simp [triListVerts]
  | cons t rest ih =>
    change (t.verts ∪ triListVerts rest).card ≤ 3 * (rest.length + 1)
    have h1 := Finset.card_union_le t.verts (triListVerts rest)
    rw [t.verts_card] at h1
    omega

/-- Membership in `triListVerts L`. -/
theorem mem_triListVerts {n : Nat} {L : List (TriVert n)} {v : Fin n} :
    v ∈ triListVerts L ↔ ∃ t ∈ L, v ∈ t.verts := by
  induction L with
  | nil => simp [triListVerts]
  | cons t rest ih =>
    change v ∈ t.verts ∪ triListVerts rest ↔ ∃ t' ∈ t :: rest, v ∈ t'.verts
    rw [Finset.mem_union, ih]; simp

/-- **Greedy Disjoint Mixed-Triangle Packing (`⌊n / 300⌋`):** whenever `n ≤ 100 * (bicoloredVerts ρ).card`,
there exist `m = n / 300` pairwise vertex-disjoint triangles in `K_n`, each containing at least
one red edge (`{t.a, t.b}`) and at least one green edge (`{t.a, t.c}`). -/
theorem greedy_mixed_triangles {n : Nat} (ρ : Fin (numPairs n) → Bool)
    (hB : n ≤ 100 * (bicoloredVerts ρ).card) :
    ∀ m ≤ n / 300,
      ∃ L : List (TriVert n),
        L.length = m ∧
        (∀ i j : Fin L.length, i.val < j.val → Disjoint L[i].verts L[j].verts) ∧
        ∀ t ∈ L, ρ (edgeIdx t.a t.b t.hab) = true ∧ ρ (edgeIdx t.a t.c t.hac) = false := by
  intro m hm
  induction m with
  | zero =>
    exact ⟨[], rfl, fun i => Fin.elim0 i, fun _ h => by simp at h⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨L, hlen, hdisj, hmix⟩
    set U := triListVerts L
    have hUcard : U.card ≤ 3 * m := by rw [← hlen]; exact triListVerts_card_le L
    have h3mLt : 3 * m < n / 100 := by omega
    have hBge : n / 100 ≤ (bicoloredVerts ρ).card := by omega
    have hBdiff : (bicoloredVerts ρ \ U).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : (bicoloredVerts ρ).card - U.card ≤ (bicoloredVerts ρ \ U).card :=
        Finset.le_card_sdiff U (bicoloredVerts ρ)
      omega
    rcases hBdiff with ⟨u, huMem⟩
    rcases Finset.mem_sdiff.1 huMem with ⟨huB, huNotU⟩
    have huDegs := (Finset.mem_filter.1 huB).2
    let redN : Finset (Fin n) := Finset.univ.filter fun w : Fin n =>
      if h : w ≠ u then ρ (edgeIdx u w h.symm) = true else False
    let greenN : Finset (Fin n) := Finset.univ.filter fun w : Fin n =>
      if h : w ≠ u then ρ (edgeIdx u w h.symm) = false else False
    have hredCard : n / 100 ≤ redN.card := by change n / 100 ≤ redDeg ρ u; omega
    have hgreenCard : n / 100 ≤ greenN.card := by change n / 100 ≤ greenDeg ρ u; omega
    have hredDiff : (redN \ U).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : redN.card - U.card ≤ (redN \ U).card := Finset.le_card_sdiff U redN
      omega
    have hgreenDiff : (greenN \ U).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : greenN.card - U.card ≤ (greenN \ U).card := Finset.le_card_sdiff U greenN
      omega
    rcases hredDiff with ⟨v, hvMem⟩
    rcases Finset.mem_sdiff.1 hvMem with ⟨hvR, hvNotU⟩
    rcases hgreenDiff with ⟨w, hwMem⟩
    rcases Finset.mem_sdiff.1 hwMem with ⟨hwG, hwNotU⟩
    simp only [redN, Finset.mem_filter, Finset.mem_univ, true_and] at hvR
    simp only [greenN, Finset.mem_filter, Finset.mem_univ, true_and] at hwG
    have huv : u ≠ v := by
      intro hEq; subst hEq; simp at hvR
    have huw : u ≠ w := by
      intro hEq; subst hEq; simp at hwG
    have hredUV : ρ (edgeIdx u v huv) = true := by
      rw [dite_eq_left_of_eq_true (eq_true huv.symm)] at hvR; exact hvR
    have hgreenUW : ρ (edgeIdx u w huw) = false := by
      rw [dite_eq_left_of_eq_true (eq_true huw.symm)] at hwG; exact hwG
    have hvw : v ≠ w := by
      intro hEq; subst hEq; rw [hredUV] at hgreenUW; cases hgreenUW
    let tNew : TriVert n := ⟨u, v, w, huv, hvw, huw⟩
    have hnewDisj : ∀ t ∈ L, Disjoint tNew.verts t.verts := by
      intro t ht
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hzU : z ∈ U := mem_triListVerts.2 ⟨t, ht, hz2⟩
      simp only [tNew, TriVert.verts, Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with rfl | rfl | rfl
      · exact huNotU hzU
      · exact hvNotU hzU
      · exact hwNotU hzU
    refine ⟨tNew :: L, by simp [hlen], ?_, ?_⟩
    · rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij
      cases iv with
      | zero =>
        cases jv with
        | zero => simp at hij
        | succ q =>
          have hqLt : q < L.length := by simp only [List.length_cons] at hjv; omega
          exact hnewDisj (L[q]'hqLt) (List.getElem_mem hqLt)
      | succ p =>
        cases jv with
        | zero => simp at hij
        | succ q =>
          have hpLt : p < L.length := by simp only [List.length_cons] at hiv; omega
          have hqLt : q < L.length := by simp only [List.length_cons] at hjv; omega
          exact hdisj ⟨p, hpLt⟩ ⟨q, hqLt⟩ (by dsimp only at hij ⊢; omega)
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | htL
      · exact ⟨hredUV, hgreenUW⟩
      · exact hmix t htL

/-- **Erratum Receipt (`Lemma 5`, `n/200` exceeds `n/100` vertex budget):** packing `n / 200`
vertex-disjoint triangles requires `3 * (n / 200)` distinct vertices, which strictly exceeds the
`n / 100` bicolored-vertex supply (witnessed at `n = 600`: `3 * 3 = 9 > 6`), necessitating the
repaired `⌊n / 300⌋` packing bound. -/
theorem lemma5_erratum_n_div_200_exceeds_budget :
    3 * (600 / 200) > 600 / 100 ∧ 3 * (600 / 300) ≤ 600 / 100 ∧ 2 * 5 ^ 4 < 6 ^ 4 := by
  decide

/-- Majority split of `n / 300` disjoint mixed triangles into `k = n / 600` disjoint triangles
with identical color type (`{a, c}` in color `col` and `{a, b}, {b, c}` in `!col`). -/
theorem exists_monotype_disjoint_triangles {n : Nat} (ρ : Fin (numPairs n) → Bool)
    (hB : n ≤ 100 * (bicoloredVerts ρ).card) :
    ∃ (col : Bool) (ts : Fin (n / 600) → TriVert n),
      (∀ i j : Fin (n / 600), i ≠ j → Disjoint (ts i).verts (ts j).verts) ∧
      ∀ i : Fin (n / 600),
        ρ (edgeIdx (ts i).a (ts i).c (ts i).hac) = col ∧
        ρ (edgeIdx (ts i).a (ts i).b (ts i).hab) = !col ∧
        ρ (edgeIdx (ts i).b (ts i).c (ts i).hbc) = !col := by
  rcases greedy_mixed_triangles ρ hB (n / 300) (Nat.le_refl _) with ⟨L, hlen, hdisj, hmix⟩
  let L1 : List (TriVert n) :=
    (L.filter fun t => !(ρ (edgeIdx t.b t.c t.hbc))).map fun t =>
      ⟨t.a, t.c, t.b, t.hac, t.hbc.symm, t.hab⟩
  let L2 : List (TriVert n) :=
    (L.filter fun t => ρ (edgeIdx t.b t.c t.hbc)).map fun t =>
      ⟨t.a, t.b, t.c, t.hab, t.hbc, t.hac⟩
  have hsumLen : L1.length + L2.length = L.length := by
    simp only [L1, L2, List.length_map]
    have haux : ∀ (M : List (TriVert n)) (p : TriVert n → Bool),
        (M.filter fun x => !p x).length + (M.filter p).length = M.length := by
      intro M p
      induction M with
      | nil => simp
      | cons a rest ih =>
        cases hp : p a <;> simp [hp] <;> omega
    exact haux L fun t => ρ (edgeIdx t.b t.c t.hbc)
  have hpw : L.Pairwise (fun t₁ t₂ => Disjoint t₁.verts t₂.verts) :=
    List.pairwise_iff_getElem.2 fun i j hi hj hij => hdisj ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hdisjSub : ∀ (p : TriVert n → Bool) (i j : Fin (L.filter p).length), i.val < j.val →
      Disjoint (L.filter p)[i].verts (L.filter p)[j].verts := fun p i j hij =>
    List.pairwise_iff_getElem.1 (hpw.filter p) i.val j.val i.isLt j.isLt hij
  by_cases h1ge : n / 600 ≤ L1.length
  · refine ⟨true, fun i => L1[i.val]'(Nat.lt_of_lt_of_le i.isLt h1ge), ?_, ?_⟩
    · intro i j hij
      have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
      have hL1verts : ∀ (idx : Nat) (hidx : idx < L1.length),
          (L1[idx]'hidx).verts =
            ((L.filter fun t => !(ρ (edgeIdx t.b t.c t.hbc)))[idx]'(by simpa [L1] using hidx)).verts := by
        intro idx hidx; simp only [L1, List.getElem_map, TriVert.verts]
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hL1verts _ _, hL1verts _ _]
      rcases hlt_or with hlt | hgt
      · exact hdisjSub _ ⟨i.val, by simpa [L1] using Nat.lt_of_lt_of_le i.isLt h1ge⟩
          ⟨j.val, by simpa [L1] using Nat.lt_of_lt_of_le j.isLt h1ge⟩ hlt
      · exact (hdisjSub _ ⟨j.val, by simpa [L1] using Nat.lt_of_lt_of_le j.isLt h1ge⟩
          ⟨i.val, by simpa [L1] using Nat.lt_of_lt_of_le i.isLt h1ge⟩ hgt).symm
    · have hall1 : ∀ T ∈ L1, ρ (edgeIdx T.a T.c T.hac) = true ∧
          ρ (edgeIdx T.a T.b T.hab) = !true ∧ ρ (edgeIdx T.b T.c T.hbc) = !true := by
        intro T hT
        rcases List.mem_map.1 hT with ⟨t, htF, rfl⟩
        rcases List.mem_filter.1 htF with ⟨htL, htBC⟩
        have hm := hmix t htL
        exact ⟨hm.1, hm.2, by rw [edgeIdx_symm t.c t.b t.hbc.symm]; simpa using htBC⟩
      exact fun i => hall1 _ (List.getElem_mem _)
  · have h2ge : n / 600 ≤ L2.length := by omega
    refine ⟨false, fun i => L2[i.val]'(Nat.lt_of_lt_of_le i.isLt h2ge), ?_, ?_⟩
    · intro i j hij
      have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
      have hL2verts : ∀ (idx : Nat) (hidx : idx < L2.length),
          (L2[idx]'hidx).verts =
            ((L.filter fun t => ρ (edgeIdx t.b t.c t.hbc))[idx]'(by simpa [L2] using hidx)).verts := by
        intro idx hidx; simp only [L2, List.getElem_map, TriVert.verts]
      rw [hL2verts _ _, hL2verts _ _]
      rcases hlt_or with hlt | hgt
      · exact hdisjSub _ ⟨i.val, by simpa [L2] using Nat.lt_of_lt_of_le i.isLt h2ge⟩
          ⟨j.val, by simpa [L2] using Nat.lt_of_lt_of_le j.isLt h2ge⟩ hlt
      · exact (hdisjSub _ ⟨j.val, by simpa [L2] using Nat.lt_of_lt_of_le j.isLt h2ge⟩
          ⟨i.val, by simpa [L2] using Nat.lt_of_lt_of_le i.isLt h2ge⟩ hgt).symm
    · have hall2 : ∀ T ∈ L2, ρ (edgeIdx T.a T.c T.hac) = false ∧
          ρ (edgeIdx T.a T.b T.hab) = !false ∧ ρ (edgeIdx T.b T.c T.hbc) = !false := by
        intro T hT
        rcases List.mem_map.1 hT with ⟨t, htF, rfl⟩
        rcases List.mem_filter.1 htF with ⟨htL, htBC⟩
        have hm := hmix t htL
        exact ⟨hm.2, hm.1, htBC⟩
      exact fun i => hall2 _ (List.getElem_mem _)

/-- Embedding `Fin k × Fin 3 → Fin n` sending `(j, 0) ↦ (ts j).a`, `(j, 1) ↦ (ts j).b`,
`(j, 2) ↦ (ts j).c`. -/
def triEmb {n k : Nat} (ts : Fin k → TriVert n) : Fin k × Fin 3 → Fin n
  | (j, ⟨0, _⟩) => (ts j).a
  | (j, ⟨1, _⟩) => (ts j).b
  | (j, ⟨2, _⟩) => (ts j).c

/-- Every embedded vertex lies in `(ts j).verts`. -/
private theorem triEmb_mem_verts {n k : Nat} (ts : Fin k → TriVert n) (j : Fin k) (t : Fin 3) :
    triEmb ts (j, t) ∈ (ts j).verts := by
  rcases t with ⟨tv, htv⟩
  match tv with
  | 0 => simp [triEmb, TriVert.verts]
  | 1 => simp [triEmb, TriVert.verts]
  | 2 => simp [triEmb, TriVert.verts]

/-- `triEmb ts` is injective whenever the `k` triangles are pairwise vertex-disjoint. -/
theorem triEmb_injective {n k : Nat} {ts : Fin k → TriVert n}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (ts i).verts (ts j).verts) :
    Function.Injective (triEmb ts) := by
  rintro ⟨j₁, ⟨t₁, ht₁⟩⟩ ⟨j₂, ⟨t₂, ht₂⟩⟩ hEq
  have hj : j₁ = j₂ := by
    by_contra hne
    have h1 := triEmb_mem_verts ts j₁ ⟨t₁, ht₁⟩
    have h2 := triEmb_mem_verts ts j₂ ⟨t₂, ht₂⟩
    rw [hEq] at h1
    exact Finset.disjoint_left.1 (hdisj j₁ j₂ hne) h1 h2
  subst hj
  have ht : t₁ = t₂ := by
    match t₁, t₂ with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 => exact absurd hEq (ts j₁).hab
    | 0, 2 => exact absurd hEq (ts j₁).hac
    | 1, 0 => exact absurd hEq.symm (ts j₁).hab
    | 1, 2 => exact absurd hEq (ts j₁).hbc
    | 2, 0 => exact absurd hEq.symm (ts j₁).hac
    | 2, 1 => exact absurd hEq.symm (ts j₁).hbc
  subst ht; rfl

/-- Computable reverse lookup for `triEmb ts`. -/
private def lookupTri {n k : Nat} (ts : Fin k → TriVert n) (v : Fin n) : Option (Fin k × Fin 3) :=
  ((List.finRange k).flatMap fun j => (List.finRange 3).map fun t => (j, t)).find?
    fun p => decide (triEmb ts p = v)

/-- `lookupTri ts v = some p` implies `triEmb ts p = v`. -/
private theorem lookupTri_some {n k : Nat} (ts : Fin k → TriVert n) {v : Fin n}
    {p : Fin k × Fin 3} (h : lookupTri ts v = some p) : triEmb ts p = v := by
  have hp := List.find?_some h
  simpa using hp

/-- When `triEmb ts` is injective, `lookupTri ts (triEmb ts p) = some p`. -/
private theorem lookupTri_triEmb {n k : Nat} {ts : Fin k → TriVert n}
    (hinj : Function.Injective (triEmb ts)) (p : Fin k × Fin 3) :
    lookupTri ts (triEmb ts p) = some p := by
  cases h : lookupTri ts (triEmb ts p) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.1 h p
    have hpMem : p ∈ (List.finRange k).flatMap (fun j => (List.finRange 3).map fun t => (j, t)) := by
      rcases p with ⟨j, t⟩
      rw [List.mem_flatMap]
      exact ⟨j, List.mem_finRange j, List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩⟩
    exact absurd (by simp) (hnone hpMem)
  | some q =>
    have hEq := lookupTri_some ts h
    rw [hinj hEq]

/-- Lifts a `k`-tuple of triangle permutations `τ : Fin k → Equiv.Perm (Fin 3)` to an ambient
permutation in `Equiv.Perm (Fin n)` acting independently on each triangle and fixing all other
vertices. -/
def liftTriPerm {n k : Nat} {ts : Fin k → TriVert n}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (ts i).verts (ts j).verts)
    (τ : Fin k → Equiv.Perm (Fin 3)) : Equiv.Perm (Fin n) :=
  let hinj := triEmb_injective hdisj
  let applyF (ρ : Fin k → Equiv.Perm (Fin 3)) (v : Fin n) : Fin n :=
    match lookupTri ts v with
    | some (j, t) => triEmb ts (j, ρ j t)
    | none => v
  { toFun := applyF τ
    invFun := applyF (fun j => (τ j)⁻¹)
    left_inv := fun v => by
      dsimp only [applyF]
      cases hl : lookupTri ts v with
      | none => rw [hl]
      | some p =>
        rcases p with ⟨j, t⟩
        rw [lookupTri_triEmb hinj (j, τ j t)]
        simp [lookupTri_some ts hl]
    right_inv := fun v => by
      dsimp only [applyF]
      cases hl : lookupTri ts v with
      | none => rw [hl]
      | some p =>
        rcases p with ⟨j, t⟩
        rw [lookupTri_triEmb hinj (j, (τ j)⁻¹ t)]
        simp [lookupTri_some ts hl] }

/-- Action of `liftTriPerm` on embedded triangle vertices. -/
@[simp] theorem liftTriPerm_triEmb {n k : Nat} {ts : Fin k → TriVert n}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (ts i).verts (ts j).verts)
    (τ : Fin k → Equiv.Perm (Fin 3)) (j : Fin k) (t : Fin 3) :
    liftTriPerm hdisj τ (triEmb ts (j, t)) = triEmb ts (j, τ j t) := by
  change (match lookupTri ts (triEmb ts (j, t)) with
    | some (j', t') => triEmb ts (j', τ j' t')
    | none => triEmb ts (j, t)) = _
  rw [lookupTri_triEmb (triEmb_injective hdisj) (j, t)]

/-- Relative 3-element rank of `t : Fin 3` in the triangle `ts j` under permutation `σ`. -/
def triRank3 {n k : Nat} (ts : Fin k → TriVert n) (σ : Equiv.Perm (Fin n)) (j : Fin k)
    (t : Fin 3) : Nat :=
  (Finset.univ.filter fun t' : Fin 3 =>
    (σ (triEmb ts (j, t'))).val < (σ (triEmb ts (j, t))).val).card

/-- `triRank3` is always `< 3`. -/
private theorem triRank3_lt {n k : Nat} (ts : Fin k → TriVert n) (σ : Equiv.Perm (Fin n))
    (j : Fin k) (t : Fin 3) : triRank3 ts σ j t < 3 := by
  unfold triRank3
  have hsub : (Finset.univ.filter fun t' : Fin 3 =>
      (σ (triEmb ts (j, t'))).val < (σ (triEmb ts (j, t))).val) ⊆ Finset.univ.erase t := by
    intro t' ht'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ t'⟩
    intro hEq; subst hEq; omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Strict monotonicity of `triRank3` in `(σ (triEmb ts (j, t))).val`. -/
private theorem triRank3_lt_iff {n k : Nat} {ts : Fin k → TriVert n}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (ts i).verts (ts j).verts)
    (σ : Equiv.Perm (Fin n)) (j : Fin k) (t₁ t₂ : Fin 3) :
    triRank3 ts σ j t₁ < triRank3 ts σ j t₂ ↔
      (σ (triEmb ts (j, t₁))).val < (σ (triEmb ts (j, t₂))).val := by
  have hltImp : ∀ a b : Fin 3, (σ (triEmb ts (j, a))).val < (σ (triEmb ts (j, b))).val →
      triRank3 ts σ j a < triRank3 ts σ j b := by
    intro a b hab
    unfold triRank3
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun t' ht' => ?_, fun hEq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢; omega
    · have haMem : a ∈ Finset.univ.filter (fun t' : Fin 3 =>
          (σ (triEmb ts (j, t'))).val < (σ (triEmb ts (j, b))).val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hab
      rw [← hEq] at haMem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at haMem
      omega
  constructor
  · intro hlt
    by_contra hge
    have hle : (σ (triEmb ts (j, t₂))).val ≤ (σ (triEmb ts (j, t₁))).val := by omega
    by_cases hEq : t₁ = t₂
    · subst hEq; omega
    · have hne : (σ (triEmb ts (j, t₁))).val ≠ (σ (triEmb ts (j, t₂))).val := by
        intro hv
        have h1 := σ.injective (Fin.ext hv)
        have h2 := triEmb_injective hdisj h1
        exact hEq (Prod.mk.inj h2).2
      have hgt := hltImp t₂ t₁ (by omega)
      omega
  · exact hltImp t₁ t₂

/-- The induced relative order pattern `triPattern hdisj σ j : Equiv.Perm (Fin 3)` of `σ` on the
`j`-th triangle `ts j`. -/
noncomputable def triPattern {n k : Nat} {ts : Fin k → TriVert n}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (ts i).verts (ts j).verts)
    (σ : Equiv.Perm (Fin n)) (j : Fin k) : Equiv.Perm (Fin 3) :=
  let f : Fin 3 → Fin 3 := fun t => ⟨triRank3 ts σ j t, triRank3_lt ts σ j t⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ hEq
    by_contra hne
    have hval : triRank3 ts σ j t₁ = triRank3 ts σ j t₂ := congrArg Fin.val hEq
    have hneS : (σ (triEmb ts (j, t₁))).val ≠ (σ (triEmb ts (j, t₂))).val := by
      intro hv
      exact hne (Prod.mk.inj (triEmb_injective hdisj (σ.injective (Fin.ext hv)))).2
    rcases Nat.lt_or_gt_of_ne hneS with hlt | hgt
    · have := (triRank3_lt_iff hdisj σ j t₁ t₂).2 hlt; omega
    · have := (triRank3_lt_iff hdisj σ j t₂ t₁).2 hgt; omega
  Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)

/-- Strict order characterization of `triPattern`. -/
theorem triPattern_lt_iff {n k : Nat} {ts : Fin k → TriVert n}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (ts i).verts (ts j).verts)
    (σ : Equiv.Perm (Fin n)) (j : Fin k) (t₁ t₂ : Fin 3) :
    (triPattern hdisj σ j t₁).val < (triPattern hdisj σ j t₂).val ↔
      (σ (triEmb ts (j, t₁))).val < (σ (triEmb ts (j, t₂))).val :=
  triRank3_lt_iff hdisj σ j t₁ t₂

/-- Two permutations of `Fin 3` with identical strict-order relations are equal. -/
private theorem perm_fin3_eq_of_lt_iff {p q : Equiv.Perm (Fin 3)}
    (h : ∀ a b : Fin 3, (p a).val < (p b).val ↔ (q a).val < (q b).val) : p = q := by
  have hcard : ∀ r : Equiv.Perm (Fin 3), ∀ a : Fin 3,
      (Finset.univ.filter fun b : Fin 3 => (r b).val < (r a).val).card = (r a).val := by
    intro r a
    have h1 : (Finset.univ.filter fun b : Fin 3 => (r b).val < (r a).val).card =
        (Finset.univ.filter fun c : Fin 3 => c.val < (r a).val).card := by
      refine Finset.card_bij (fun b _ => r b) ?_ ?_ ?_
      · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb
      · intro b₁ _ b₂ _ heq; exact r.injective heq
      · intro c hc
        refine ⟨r.symm c, ?_, r.apply_symm_apply c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; simpa using hc
    rw [h1]
    have h2 : (Finset.univ.filter fun c : Fin 3 => c.val < (r a).val).card =
        (Finset.range (r a).val).card := by
      refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
      · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact Finset.mem_range.2 hc
      · intro c₁ _ c₂ _ heq; exact Fin.ext heq
      · intro m hm
        have hmLt := Finset.mem_range.1 hm
        exact ⟨⟨m, Nat.lt_trans hmLt (r a).isLt⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmLt, rfl⟩
    rw [h2, Finset.card_range]
  ext a
  have hfilt : (Finset.univ.filter fun b : Fin 3 => (p b).val < (p a).val) =
      (Finset.univ.filter fun b : Fin 3 => (q b).val < (q a).val) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h b a
  exact (hcard p a).symm.trans ((congrArg Finset.card hfilt).trans (hcard q a))

/-- **Equivariance of `triPattern`:** right-multiplying `σ` by `liftTriPerm hdisj τ` right-multiplies
each triangle's pattern by `τ j`. -/
theorem triPattern_mul_liftTriPerm {n k : Nat} {ts : Fin k → TriVert n}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (ts i).verts (ts j).verts)
    (σ : Equiv.Perm (Fin n)) (τ : Fin k → Equiv.Perm (Fin 3)) (j : Fin k) :
    triPattern hdisj (σ * liftTriPerm hdisj τ) j = triPattern hdisj σ j * τ j := by
  apply perm_fin3_eq_of_lt_iff
  intro a b
  rw [triPattern_lt_iff]
  simp only [Equiv.Perm.mul_apply, liftTriPerm_triEmb]
  rw [← triPattern_lt_iff hdisj σ j (τ j a) (τ j b)]

/-- Reversal permutation on `Fin 3` (`0 ↔ 2`, fixing `1`), encoding `c ≺ b ≺ a`. -/
def revPerm3 : Equiv.Perm (Fin 3) :=
  Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩

/-- **`6^k` Equal-Size Pattern Partition Bound (`Lemma 5` Core):**
given a combinatorial rectangle `r ⊆ Mod(lin_n)` and `k` pairwise vertex-disjoint triangles
`ts : Fin k → TriVert n` whose edge `{a, c}` lies in `r.X1` and edges `{a, b}, {b, c}` lie in
`r.X2`, we have the exact pure-`Nat` inequality `6^k * modelCount r.eval ≤ 5^k * n!`. -/
theorem six_pattern_partition_rect_bound {n k : Nat} {r : CombRect (numPairs n)}
    (hsub : ∀ x, r.eval x = true → linRel n x = true)
    {ts : Fin k → TriVert n}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (ts i).verts (ts j).verts)
    (hAC : ∀ j : Fin k, edgeIdx (ts j).a (ts j).c (ts j).hac ∈ r.X1)
    (hAB : ∀ j : Fin k, edgeIdx (ts j).a (ts j).b (ts j).hab ∈ r.X2)
    (hBC : ∀ j : Fin k, edgeIdx (ts j).b (ts j).c (ts j).hbc ∈ r.X2) :
    6 ^ k * modelCount r.eval ≤ 5 ^ k * Nat.factorial n := by
  by_cases hne : (modelSet r.eval).Nonempty
  · rcases hne with ⟨x₀, hx₀Mem⟩
    have hx₀ : r.eval x₀ = true := (Finset.mem_filter.1 hx₀Mem).2
    have hx₀1 : r.rho1 x₀ = true := by
      simp only [CombRect.eval, Bool.and_eq_true] at hx₀; exact hx₀.1
    let badPat : Fin k → Equiv.Perm (Fin 3) := fun j =>
      if evalOriented x₀ (ts j).a (ts j).c (ts j).hac then revPerm3 else 1
    have hnoBad : ∀ σ : Equiv.Perm (Fin n), r.eval (permToAssign σ) = true →
        ∀ j : Fin k, triPattern hdisj σ j ≠ badPat j := by
      intro σ hσ j hEq
      have hσ2 : r.rho2 (permToAssign σ) = true := by
        simp only [CombRect.eval, Bool.and_eq_true] at hσ; exact hσ.2
      let z : Fin (numPairs n) → Bool := fun e => if e ∈ r.X1 then x₀ e else permToAssign σ e
      have hz1 : r.rho1 z = true := by
        rw [← hx₀1]; exact r.dep1 z x₀ fun e he => by simp [z, he]
      have hz2 : r.rho2 z = true := by
        rw [← hσ2]
        refine r.dep2 z (permToAssign σ) fun e he => ?_
        have hnot1 : e ∉ r.X1 := Finset.disjoint_right.1 r.disj he
        simp [z, hnot1]
      have hzEval : r.eval z = true := by simp [CombRect.eval, hz1, hz2]
      have hzLin : linRel n z = true := hsub z hzEval
      have htrans := (linRel_eq_true_iff z).1 hzLin
      have hzAC : evalOriented z (ts j).a (ts j).c (ts j).hac =
          evalOriented x₀ (ts j).a (ts j).c (ts j).hac := by
        unfold evalOriented orientedVar evalLit
        have hmem := hAC j
        simp only [z, hmem, ↓reduceIte]
      have hzAB : evalOriented z (ts j).a (ts j).b (ts j).hab =
          evalOriented (permToAssign σ) (ts j).a (ts j).b (ts j).hab := by
        unfold evalOriented orientedVar evalLit
        have hnot1 : edgeIdx (ts j).a (ts j).b (ts j).hab ∉ r.X1 :=
          Finset.disjoint_right.1 r.disj (hAB j)
        simp only [z, hnot1, ↓reduceIte]
      have hzBC : evalOriented z (ts j).b (ts j).c (ts j).hbc =
          evalOriented (permToAssign σ) (ts j).b (ts j).c (ts j).hbc := by
        unfold evalOriented orientedVar evalLit
        have hnot1 : edgeIdx (ts j).b (ts j).c (ts j).hbc ∉ r.X1 :=
          Finset.disjoint_right.1 r.disj (hBC j)
        simp only [z, hnot1, ↓reduceIte]
      cases hx0ac : evalOriented x₀ (ts j).a (ts j).c (ts j).hac with
      | true =>
        have hpat : triPattern hdisj σ j = revPerm3 := by simpa [badPat, hx0ac] using hEq
        have hrev10 : (revPerm3 ⟨1, by omega⟩).val < (revPerm3 ⟨0, by omega⟩).val := by decide
        have hrev21 : (revPerm3 ⟨2, by omega⟩).val < (revPerm3 ⟨1, by omega⟩).val := by decide
        have hba : (σ (ts j).b).val < (σ (ts j).a).val := by
          have h1 := (triPattern_lt_iff hdisj σ j ⟨1, by omega⟩ ⟨0, by omega⟩).1
          rw [hpat] at h1; exact h1 hrev10
        have hcb : (σ (ts j).c).val < (σ (ts j).b).val := by
          have h1 := (triPattern_lt_iff hdisj σ j ⟨2, by omega⟩ ⟨1, by omega⟩).1
          rw [hpat] at h1; exact h1 hrev21
        have hzBA : evalOriented z (ts j).b (ts j).a (ts j).hab.symm = true := by
          rw [evalOriented_symm z (ts j).a (ts j).b (ts j).hab, hzAB, evalOriented_permToAssign]
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
        have hzCB : evalOriented z (ts j).c (ts j).b (ts j).hbc.symm = true := by
          rw [evalOriented_symm z (ts j).b (ts j).c (ts j).hbc, hzBC, evalOriented_permToAssign]
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
        have hzCA : evalOriented z (ts j).c (ts j).a (ts j).hac.symm = true :=
          htrans (ts j).c (ts j).b (ts j).a (ts j).hbc.symm (ts j).hab.symm (ts j).hac.symm hzCB hzBA
        rw [evalOriented_symm z (ts j).a (ts j).c (ts j).hac, hzAC, hx0ac] at hzCA; cases hzCA
      | false =>
        have hpat : triPattern hdisj σ j = 1 := by simpa [badPat, hx0ac] using hEq
        have hid01 : ((1 : Equiv.Perm (Fin 3)) ⟨0, by omega⟩).val <
            ((1 : Equiv.Perm (Fin 3)) ⟨1, by omega⟩).val := by decide
        have hid12 : ((1 : Equiv.Perm (Fin 3)) ⟨1, by omega⟩).val <
            ((1 : Equiv.Perm (Fin 3)) ⟨2, by omega⟩).val := by decide
        have hab' : (σ (ts j).a).val < (σ (ts j).b).val := by
          have h1 := (triPattern_lt_iff hdisj σ j ⟨0, by omega⟩ ⟨1, by omega⟩).1
          rw [hpat] at h1; exact h1 hid01
        have hbc' : (σ (ts j).b).val < (σ (ts j).c).val := by
          have h1 := (triPattern_lt_iff hdisj σ j ⟨1, by omega⟩ ⟨2, by omega⟩).1
          rw [hpat] at h1; exact h1 hid12
        have hzABT : evalOriented z (ts j).a (ts j).b (ts j).hab = true := by
          rw [hzAB, evalOriented_permToAssign]; simpa using hab'
        have hzBCT : evalOriented z (ts j).b (ts j).c (ts j).hbc = true := by
          rw [hzBC, evalOriented_permToAssign]; simpa using hbc'
        have hzACT : evalOriented z (ts j).a (ts j).c (ts j).hac = true :=
          htrans (ts j).a (ts j).b (ts j).c (ts j).hab (ts j).hbc (ts j).hac hzABT hzBCT
        rw [hzAC, hx0ac] at hzACT; cases hzACT
    let fiber (s : Fin k → Equiv.Perm (Fin 3)) : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun σ => triPattern hdisj σ = s
    let c := (fiber (fun _ => 1)).card
    have hfiberCard : ∀ s : Fin k → Equiv.Perm (Fin 3), (fiber s).card = c := by
      intro s
      let τ : Fin k → Equiv.Perm (Fin 3) := fun j => (s j)⁻¹
      refine Finset.card_bij (fun σ _ => σ * liftTriPerm hdisj τ) ?_ ?_ ?_
      · intro σ hσ
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext j
        rw [triPattern_mul_liftTriPerm, hσ]
        simp [τ]
      · intro σ₁ _ σ₂ _ hEq
        exact mul_right_cancel hEq
      · intro σ' hσ'
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
        refine ⟨σ' * liftTriPerm hdisj s, ?_, ?_⟩
        · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
          funext j
          rw [triPattern_mul_liftTriPerm, hσ']
          simp
        · ext v
          simp only [Equiv.Perm.mul_apply]
          apply congrArg (fun x => (σ' x).val)
          change (match lookupTri ts (liftTriPerm hdisj τ v) with
            | some (j, t) => triEmb ts (j, s j t)
            | none => liftTriPerm hdisj τ v) = v
          change (match lookupTri ts (match lookupTri ts v with
              | some (j, t) => triEmb ts (j, τ j t)
              | none => v) with
            | some (j, t) => triEmb ts (j, s j t)
            | none => match lookupTri ts v with
              | some (j, t) => triEmb ts (j, τ j t)
              | none => v) = v
          cases hl : lookupTri ts v with
          | none => simp [hl]
          | some p =>
            rcases p with ⟨j, t⟩
            rw [lookupTri_triEmb (triEmb_injective hdisj) (j, τ j t)]
            simp [τ, lookupTri_some ts hl]
    have hfact : Nat.factorial n = 6 ^ k * c := by
      have hcardAll : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
        rw [Fintype.card_perm, Fintype.card_fin]
      rw [← hcardAll, ← Finset.card_univ]
      have hpart : (Finset.univ : Finset (Equiv.Perm (Fin n))) =
          Finset.univ.biUnion fiber := by
        ext σ; simp only [fiber, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun _ => ⟨triPattern hdisj σ, rfl⟩, fun _ => trivial⟩
      rw [hpart, Finset.card_biUnion]
      · rw [Finset.sum_const_nat (fun s _ => hfiberCard s), Finset.card_univ, Fintype.card_pi]
        simp only [Fintype.card_perm, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
        have h6 : Nat.factorial 3 = 6 := rfl
        rw [h6]
      · intro s₁ _ s₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        simp only [fiber, Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    let Good : Finset (Fin k → Equiv.Perm (Fin 3)) :=
      Fintype.piFinset fun j => Finset.univ.erase (badPat j)
    have hGoodCard : Good.card = 5 ^ k := by
      simp only [Good, Fintype.card_piFinset, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      have h5 : Nat.factorial 3 - 1 = 5 := rfl
      simp [h5]
    have hrectLe : modelCount r.eval ≤ 5 ^ k * c := by
      let Rperms : Finset (Equiv.Perm (Fin n)) :=
        Finset.univ.filter fun σ => r.eval (permToAssign σ) = true
      have hmcEq : modelCount r.eval = Rperms.card := by
        unfold modelCount modelSet
        refine Finset.card_bij
          (fun x hx =>
            have hxLin : linRel n x = true := hsub x (Finset.mem_filter.1 hx).2
            Classical.choose ((linRel_iff_exists_perm x).1 hxLin))
          ?_ ?_ ?_
        · intro x hx
          have hxEval : r.eval x = true := (Finset.mem_filter.1 hx).2
          have hxLin : linRel n x = true := hsub x hxEval
          have hspec := Classical.choose_spec ((linRel_iff_exists_perm x).1 hxLin)
          simp only [Rperms, Finset.mem_filter, Finset.mem_univ, true_and, hspec, hxEval]
        · intro x₁ hx₁ x₂ hx₂ hEq
          have h1 := Classical.choose_spec ((linRel_iff_exists_perm x₁).1
            (hsub x₁ (Finset.mem_filter.1 hx₁).2))
          have h2 := Classical.choose_spec ((linRel_iff_exists_perm x₂).1
            (hsub x₂ (Finset.mem_filter.1 hx₂).2))
          rw [← h1, ← h2, hEq]
        · intro σ hσ
          have hσEval : r.eval (permToAssign σ) = true := (Finset.mem_filter.1 hσ).2
          refine ⟨permToAssign σ, by simp [hσEval], ?_⟩
          have hspec := Classical.choose_spec ((linRel_iff_exists_perm (permToAssign σ)).1
            (linRel_permToAssign σ))
          exact permToAssign_injective n hspec
      have hRsub : Rperms ⊆ Good.biUnion fiber := by
        intro σ hσ
        rw [Finset.mem_biUnion]
        refine ⟨triPattern hdisj σ, ?_, by simp [fiber]⟩
        simp only [Good, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        exact fun j => hnoBad σ (Finset.mem_filter.1 hσ).2 j
      rw [hmcEq]
      calc Rperms.card ≤ (Good.biUnion fiber).card := Finset.card_le_card hRsub
        _ = ∑ s ∈ Good, (fiber s).card := by
            refine Finset.card_biUnion fun s₁ _ s₂ _ hne => ?_
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro σ h1 h2
            simp only [fiber, Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
        _ = 5 ^ k * c := by simp [hfiberCard, hGoodCard]
    calc 6 ^ k * modelCount r.eval ≤ 6 ^ k * (5 ^ k * c) := Nat.mul_le_mul_left _ hrectLe
      _ = 5 ^ k * (6 ^ k * c) := by ring
      _ = 5 ^ k * Nat.factorial n := by rw [← hfact]
  · have hemp : modelSet r.eval = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    unfold modelCount
    rw [hemp, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

/-- Elementary base-2 power comparison: `2 ^ (k / 4) * 5 ^ k ≤ 6 ^ k` (from `2 * 5^4 = 1250 < 1296 = 6^4`). -/
private theorem two_pow_div4_mul_five_pow_le_six_pow (k : Nat) :
    2 ^ (k / 4) * 5 ^ k ≤ 6 ^ k := by
  have hbase : 2 * 5 ^ 4 ≤ 6 ^ 4 := by decide
  have h1 : (2 * 5 ^ 4) ^ (k / 4) ≤ (6 ^ 4) ^ (k / 4) := Nat.pow_le_pow_left hbase (k / 4)
  rw [mul_pow, ← pow_mul, ← pow_mul] at h1
  have hrem : 5 ^ (k % 4) ≤ 6 ^ (k % 4) := Nat.pow_le_pow_left (by decide) (k % 4)
  have hmul := Nat.mul_le_mul h1 hrem
  have hkEq : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
  calc 2 ^ (k / 4) * 5 ^ k
      = 2 ^ (k / 4) * 5 ^ (4 * (k / 4) + k % 4) := by rw [hkEq]
    _ = 2 ^ (k / 4) * 5 ^ (4 * (k / 4)) * 5 ^ (k % 4) := by rw [pow_add, mul_assoc]
    _ ≤ 6 ^ (4 * (k / 4)) * 6 ^ (k % 4) := hmul
    _ = 6 ^ (4 * (k / 4) + k % 4) := by rw [← pow_add]
    _ = 6 ^ k := by rw [hkEq]

/-- **Repaired `Lemma 5` (`DeHaan18`):** for every balanced combinatorial rectangle
`r : CombRect (numPairs n)` contained in `Mod(linRel n)`:
1. `6 ^ (n / 600) * modelCount r.eval ≤ 5 ^ (n / 600) * n!` (all `n`);
2. `2 ^ (n / 2400) * modelCount r.eval ≤ n!` and `2 ^ (n / 5200) * modelCount r.eval ≤ n!` (all `n`);
3. for all `n ≥ 600`, exact floor-free `c = 1/5200` bound
   `2 ^ n * (modelCount r.eval) ^ 5200 ≤ (n!) ^ 5200`. -/
theorem lemma5_balanced_rect_linRel_bound {n : Nat} {r : CombRect (numPairs n)}
    (hbal : r.IsBalanced) (hsub : ∀ x, r.eval x = true → linRel n x = true) :
    6 ^ (n / 600) * modelCount r.eval ≤ 5 ^ (n / 600) * Nat.factorial n ∧
    2 ^ (n / 2400) * modelCount r.eval ≤ Nat.factorial n ∧
    2 ^ (n / 5200) * modelCount r.eval ≤ Nat.factorial n ∧
    (600 ≤ n → 2 ^ n * (modelCount r.eval) ^ 5200 ≤ (Nat.factorial n) ^ 5200) := by
  have hmcLeFact : modelCount r.eval ≤ Nat.factorial n := by
    rw [← linRel_modelCount_eq_factorial n]
    exact Finset.card_le_card fun x hx => by
      simp only [modelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hsub x hx
  have hmain : 6 ^ (n / 600) * modelCount r.eval ≤ 5 ^ (n / 600) * Nat.factorial n := by
    by_cases hn2 : 2 ≤ n
    · let ρ : Fin (numPairs n) → Bool := fun e => decide (e ∈ r.X1)
      have hredEq : redEdges ρ = r.X1 := by
        ext e; simp [redEdges, ρ]
      have hgreenEq : greenEdges ρ = r.X2 := by
        ext e
        simp only [greenEdges, Finset.mem_filter, Finset.mem_univ, true_and, ρ,
          decide_eq_false_iff_not]
        constructor
        · intro hnot
          have hmem : e ∈ r.X1 ∪ r.X2 := by rw [r.union_eq]; exact Finset.mem_univ e
          rcases Finset.mem_union.1 hmem with h1 | h2
          · exact absurd h1 hnot
          · exact h2
        · intro h2; exact Finset.disjoint_right.1 r.disj h2
      have hredGe : numPairs n ≤ 3 * (redEdges ρ).card := by rw [hredEq]; exact hbal.1
      have hgreenGe : numPairs n ≤ 3 * (greenEdges ρ).card := by
        rw [hgreenEq]; exact (r.isBalanced_X2 hbal).1
      have hB := lemma4_balanced_coloring_bicolored_vertices hn2 ρ hredGe hgreenGe
      rcases exists_monotype_disjoint_triangles ρ hB with ⟨col, ts, hdisj, hcol⟩
      cases col with
      | true =>
        refine six_pattern_partition_rect_bound hsub hdisj ?_ ?_ ?_
        · intro j
          have h1 := (hcol j).1
          simpa [ρ] using h1
        · intro j
          have h1 := (hcol j).2.1
          have hnot : edgeIdx (ts j).a (ts j).b (ts j).hab ∉ r.X1 := by simpa [ρ] using h1
          have hm : edgeIdx (ts j).a (ts j).b (ts j).hab ∈ r.X1 ∪ r.X2 := by
            rw [r.union_eq]; exact Finset.mem_univ _
          exact (Finset.mem_union.1 hm).resolve_left hnot
        · intro j
          have h1 := (hcol j).2.2
          have hnot : edgeIdx (ts j).b (ts j).c (ts j).hbc ∉ r.X1 := by simpa [ρ] using h1
          have hm : edgeIdx (ts j).b (ts j).c (ts j).hbc ∈ r.X1 ∪ r.X2 := by
            rw [r.union_eq]; exact Finset.mem_univ _
          exact (Finset.mem_union.1 hm).resolve_left hnot
      | false =>
        have hsubSwap : ∀ x, (swapRect r).eval x = true → linRel n x = true := fun x hx =>
          hsub x (by simpa using hx)
        have hmcSwap : modelCount (swapRect r).eval = modelCount r.eval := by
          unfold modelCount modelSet; congr 1; ext x; simp
        rw [← hmcSwap]
        refine six_pattern_partition_rect_bound hsubSwap hdisj ?_ ?_ ?_
        · intro j
          have h1 := (hcol j).1
          have hnot : edgeIdx (ts j).a (ts j).c (ts j).hac ∉ r.X1 := by simpa [ρ] using h1
          have hm : edgeIdx (ts j).a (ts j).c (ts j).hac ∈ r.X1 ∪ r.X2 := by
            rw [r.union_eq]; exact Finset.mem_univ _
          exact (Finset.mem_union.1 hm).resolve_left hnot
        · intro j
          have h1 := (hcol j).2.1
          simpa [swapRect, ρ] using h1
        · intro j
          have h1 := (hcol j).2.2
          simpa [swapRect, ρ] using h1
    · have h0 : n / 600 = 0 := by omega
      rw [h0]; simp [hmcLeFact]
  have h2400 : 2 ^ (n / 2400) * modelCount r.eval ≤ Nat.factorial n := by
    have hdiv : n / 2400 = (n / 600) / 4 := by omega
    rw [hdiv]
    have h5pos : 0 < 5 ^ (n / 600) := Nat.pow_pos (by omega)
    have hstep : 5 ^ (n / 600) * (2 ^ ((n / 600) / 4) * modelCount r.eval) ≤
        5 ^ (n / 600) * Nat.factorial n := by
      calc 5 ^ (n / 600) * (2 ^ ((n / 600) / 4) * modelCount r.eval)
          = (2 ^ ((n / 600) / 4) * 5 ^ (n / 600)) * modelCount r.eval := by ring
        _ ≤ 6 ^ (n / 600) * modelCount r.eval :=
            Nat.mul_le_mul_right _ (two_pow_div4_mul_five_pow_le_six_pow (n / 600))
        _ ≤ 5 ^ (n / 600) * Nat.factorial n := hmain
    exact Nat.le_of_mul_le_mul_left hstep h5pos
  have h5200 : 2 ^ (n / 5200) * modelCount r.eval ≤ Nat.factorial n := by
    have hle : n / 5200 ≤ n / 2400 := by omega
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hle)) h2400
  have hfloorFree : 600 ≤ n → 2 ^ n * (modelCount r.eval) ^ 5200 ≤ (Nat.factorial n) ^ 5200 := by
    intro hn600
    set k := n / 600
    have hnk : n ≤ 1300 * k := by omega
    have hpowGen : ∀ E : Nat,
        6 ^ (k * E) * (modelCount r.eval) ^ E ≤ 5 ^ (k * E) * (Nat.factorial n) ^ E := by
      intro E
      have h1 := Nat.pow_le_pow_left hmain E
      rwa [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h1
    have hpow := hpowGen 5200
    have h2le : 2 ^ n * 5 ^ (k * 5200) ≤ 6 ^ (k * 5200) := by
      have hbase : 2 * 5 ^ 4 ≤ 6 ^ 4 := by decide
      have h1 : (2 * 5 ^ 4) ^ (1300 * k) ≤ (6 ^ 4) ^ (1300 * k) := Nat.pow_le_pow_left hbase _
      rw [mul_pow, ← pow_mul, ← pow_mul] at h1
      have hmulEq : 4 * (1300 * k) = k * 5200 := by ring
      rw [hmulEq] at h1
      exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hnk)) h1
    have h5pos : 0 < 5 ^ (k * 5200) := Nat.pow_pos (by omega)
    have hstep : 5 ^ (k * 5200) * (2 ^ n * (modelCount r.eval) ^ 5200) ≤
        5 ^ (k * 5200) * (Nat.factorial n) ^ 5200 := by
      calc 5 ^ (k * 5200) * (2 ^ n * (modelCount r.eval) ^ 5200)
          = (2 ^ n * 5 ^ (k * 5200)) * (modelCount r.eval) ^ 5200 := by
            rw [← mul_assoc, mul_comm (5 ^ (k * 5200)) (2 ^ n)]
        _ ≤ 6 ^ (k * 5200) * (modelCount r.eval) ^ 5200 := Nat.mul_le_mul_right _ h2le
        _ ≤ 5 ^ (k * 5200) * (Nat.factorial n) ^ 5200 := hpow
    exact Nat.le_of_mul_le_mul_left hstep h5pos
  exact ⟨hmain, h2400, h5200, hfloorFree⟩

/-! ## Section 3: `Theorem 3` — Unconditional `2^{Ω(n)}` General `DM02.IsDNNF` Lower Bound -/

/-- Union bound on model count for a (possibly overlapping) rectangle cover. -/
private theorem modelCount_le_sum_of_rectCover {n : Nat} {f : (Fin n → Bool) → Bool}
    {R : List (CombRect n)} (hcov : IsRectCover f R) :
    modelCount f ≤ (R.map fun r => modelCount r.eval).sum := by
  have haux : ∀ (L : List (CombRect n)),
      modelCount (fun x => L.any fun r => r.eval x) ≤ (L.map fun r => modelCount r.eval).sum := by
    intro L
    induction L with
    | nil =>
      unfold modelCount modelSet; simp
    | cons r rest ih =>
      unfold modelCount modelSet
      have hsub : (Finset.univ.filter fun x => ((r :: rest).any fun q => q.eval x) = true) ⊆
          (Finset.univ.filter fun x => r.eval x = true) ∪
          (Finset.univ.filter fun x => (rest.any fun q => q.eval x) = true) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_cons, Bool.or_eq_true,
          Finset.mem_union] at hx ⊢
        exact hx
      calc (Finset.univ.filter fun x => ((r :: rest).any fun q => q.eval x) = true).card
          ≤ ((Finset.univ.filter fun x => r.eval x = true) ∪
              (Finset.univ.filter fun x => (rest.any fun q => q.eval x) = true)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter fun x => r.eval x = true).card +
              (Finset.univ.filter fun x => (rest.any fun q => q.eval x) = true).card :=
            Finset.card_union_le _ _
        _ ≤ modelCount r.eval + (rest.map fun q => modelCount q.eval).sum :=
            Nat.add_le_add_left ih _
  have heq : modelCount f = modelCount (fun x => R.any fun r => r.eval x) := by
    unfold modelCount modelSet; congr 1; ext x; simp [hcov x]
  rw [heq]; exact haux R

/-- Helper: list-sum bounded by `L.length * B` when every element is `≤ B`. -/
private theorem list_sum_le_length_mul {α : Type*} (L : List α) (g : α → Nat) (B : Nat)
    (hB : ∀ a ∈ L, g a ≤ B) : (L.map g).sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hB hd (List.mem_cons_self ..)
    have h2 := ih fun a ha => hB a (List.mem_cons_of_mem _ ha)
    have hmul : (tl.length + 1) * B = tl.length * B + B := by ring
    omega

/-- Helper: `c * (L.map g).sum = (L.map fun a => c * g a).sum`. -/
private theorem mul_list_sum {α : Type*} (c : Nat) (L : List α) (g : α → Nat) :
    c * (L.map g).sum = (L.map fun a => c * g a).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [Nat.mul_add, ih]

/-- Balanced rectangle cover lower bound for `linRel n`: every balanced cover `R` of `linRel n`
satisfies `2^(n / 2400) ≤ R.length`, `2^(n / 5200) ≤ R.length`, and for `n ≥ 600`,
`2^n ≤ R.length ^ 5200`. -/
theorem linRel_balanced_cover_exp_lb {n : Nat} {R : List (CombRect (numPairs n))}
    (hcov : IsBalancedCover (linRel n) R) :
    2 ^ (n / 2400) ≤ R.length ∧
    2 ^ (n / 5200) ≤ R.length ∧
    (600 ≤ n → 2 ^ n ≤ R.length ^ 5200) := by
  have hsubR : ∀ r ∈ R, ∀ x, r.eval x = true → linRel n x = true := by
    intro r hr x hrx
    rw [hcov.1 x, List.any_eq_true]
    exact ⟨r, hr, hrx⟩
  have hsum := modelCount_le_sum_of_rectCover hcov.1
  rw [linRel_modelCount_eq_factorial n] at hsum
  have hfactPos : 0 < Nat.factorial n := Nat.factorial_pos n
  have h2400 : 2 ^ (n / 2400) ≤ R.length := by
    have h1 : 2 ^ (n / 2400) * Nat.factorial n ≤ R.length * Nat.factorial n := by
      calc 2 ^ (n / 2400) * Nat.factorial n
          ≤ 2 ^ (n / 2400) * (R.map fun r => modelCount r.eval).sum :=
            Nat.mul_le_mul_left _ hsum
        _ = (R.map fun r => 2 ^ (n / 2400) * modelCount r.eval).sum := mul_list_sum _ _ _
        _ ≤ R.length * Nat.factorial n := list_sum_le_length_mul R _ _ fun r hr =>
            (lemma5_balanced_rect_linRel_bound (hcov.2 r hr) (hsubR r hr)).2.1
    exact Nat.le_of_mul_le_mul_right h1 hfactPos
  have h5200 : 2 ^ (n / 5200) ≤ R.length :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h2400
  have hfloorFree : 600 ≤ n → 2 ^ n ≤ R.length ^ 5200 := by
    intro hn600
    have hRne : R ≠ [] := by
      intro hemp; subst hemp; simp at hsum; omega
    have hmaxEx : ∃ M : Nat, (∀ r ∈ R, modelCount r.eval ≤ M) ∧ ∃ r ∈ R, modelCount r.eval = M := by
      clear hcov hsubR hsum h2400 h5200
      induction R with
      | nil => exact absurd rfl hRne
      | cons hd tl ih =>
        cases tl with
        | nil => exact ⟨modelCount hd.eval, fun r hr => by simp at hr; subst hr; exact Nat.le_refl _,
            hd, by simp, rfl⟩
        | cons hd2 tl2 =>
          rcases ih (by simp) with ⟨M', hle', r', hr'Mem, hr'Eq⟩
          by_cases hcmp : modelCount hd.eval ≤ M'
          · refine ⟨M', fun r hr => ?_, r', List.mem_cons_of_mem _ hr'Mem, hr'Eq⟩
            rcases List.mem_cons.1 hr with rfl | hrt
            · exact hcmp
            · exact hle' r hrt
          · refine ⟨modelCount hd.eval, fun r hr => ?_, hd, List.mem_cons_self .., rfl⟩
            rcases List.mem_cons.1 hr with rfl | hrt
            · exact Nat.le_refl _
            · exact (hle' r hrt).trans (by omega)
    rcases hmaxEx with ⟨M, hMle, rMax, hrMaxMem, hrMaxEq⟩
    have hfactLe : Nat.factorial n ≤ R.length * M :=
      hsum.trans (list_sum_le_length_mul R (fun r => modelCount r.eval) M hMle)
    have hpowGen : ∀ E : Nat, (Nat.factorial n) ^ E ≤ R.length ^ E * M ^ E := fun E => by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hfactLe E
    have hpowLe := hpowGen 5200
    have hMbound : 2 ^ n * M ^ 5200 ≤ (Nat.factorial n) ^ 5200 := by
      rw [← hrMaxEq]
      exact (lemma5_balanced_rect_linRel_bound (hcov.2 rMax hrMaxMem)
        (hsubR rMax hrMaxMem)).2.2.2 hn600
    have hstep : 2 ^ n * (Nat.factorial n) ^ 5200 ≤ R.length ^ 5200 * (Nat.factorial n) ^ 5200 := by
      calc 2 ^ n * (Nat.factorial n) ^ 5200
          ≤ 2 ^ n * (R.length ^ 5200 * M ^ 5200) := Nat.mul_le_mul_left _ hpowLe
        _ = R.length ^ 5200 * (2 ^ n * M ^ 5200) := mul_left_comm _ _ _
        _ ≤ R.length ^ 5200 * (Nat.factorial n) ^ 5200 := Nat.mul_le_mul_left _ hMbound
    have hpowPos : ∀ (E a : Nat), 0 < a → 0 < a ^ E := fun E _ h => pow_pos h E
    exact Nat.le_of_mul_le_mul_right hstep (hpowPos 5200 _ hfactPos)
  exact ⟨h2400, h5200, hfloorFree⟩

/-- **`Theorem 3` (`DeHaan18`, Unconditional General `DM02.IsDNNF` Exponential Lower Bound):**
every general (non-deterministic, arbitrary-arity) `DM02.IsDNNF` circuit `G` expressing `linRel n`
satisfies:
- `2^(n / 2400) ≤ G.edgeSize` and `2^(n / 5200) ≤ G.edgeSize` (for ALL `n`);
- `2^(n / 4800) ≤ G.size` and `2^(n / 10400) ≤ G.size` (pure vertex count, ALL `n`);
- for all `n ≥ 600`, exact floor-free bounds `2^n ≤ G.edgeSize^5200` and `2^n ≤ G.size^10400`. -/
theorem deHaan18_dnnf_linRel_exp_lb {n : Nat} {G : NNF (numPairs n)} (hG : IsDNNF G)
    (hev : ∀ x : Fin (numPairs n) → Bool, evalNNF G x = linRel n x) :
    2 ^ (n / 2400) ≤ G.edgeSize ∧
    2 ^ (n / 5200) ≤ G.edgeSize ∧
    2 ^ (n / 4800) ≤ G.size ∧
    2 ^ (n / 10400) ≤ G.size ∧
    (600 ≤ n → 2 ^ n ≤ G.edgeSize ^ 5200 ∧ 2 ^ n ≤ G.size ^ 10400) := by
  have hGpos : 1 ≤ G.size := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hG.1.1)
  have hEdgePos : 1 ≤ G.edgeSize := le_trans hGpos (Nat.le_add_right _ _)
  by_cases hn3 : 3 ≤ n
  · have hnp : 2 ≤ numPairs n := by
      have h3 : numPairs 3 = 3 := by decide
      have hm := numPairs_mono hn3
      omega
    rcases dnnf_balanced_rect_cover hnp hG with ⟨R1, hcov1, _, hlen1⟩
    rcases dnnf_balanced_rect_cover_of_size hnp hG with ⟨R2, hcov2, hlen2⟩
    have hcov1' : IsBalancedCover (linRel n) R1 :=
      ⟨fun x => (hev x).symm.trans (hcov1.1 x), hcov1.2⟩
    have hcov2' : IsBalancedCover (linRel n) R2 :=
      ⟨fun x => (hev x).symm.trans (hcov2.1 x), hcov2.2⟩
    rcases linRel_balanced_cover_exp_lb hcov1' with ⟨he2400, he5200, heFF⟩
    rcases linRel_balanced_cover_exp_lb hcov2' with ⟨hs2400, _, hsFF⟩
    have hsz4800 : 2 ^ (n / 4800) ≤ G.size := by
      have hsq : (2 ^ (n / 4800)) ^ 2 ≤ G.size ^ 2 := by
        calc (2 ^ (n / 4800)) ^ 2 = 2 ^ (2 * (n / 4800)) := by rw [← pow_mul]; ring_nf
          _ ≤ 2 ^ (n / 2400) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ R2.length := hs2400
          _ ≤ G.size * G.size := hlen2
          _ = G.size ^ 2 := by ring
      by_contra hlt
      push Not at hlt
      have hstrict : G.size ^ 2 < (2 ^ (n / 4800)) ^ 2 := by
        rw [sq, sq]; exact Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
    have hsz10400 : 2 ^ (n / 10400) ≤ G.size :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hsz4800
    have hpowMono : ∀ (E a b : Nat), a ≤ b → a ^ E ≤ b ^ E :=
      fun E _ _ h => Nat.pow_le_pow_left h E
    have hsqPow : ∀ (E E2 a : Nat), 2 * E = E2 → (a * a) ^ E = a ^ E2 := fun E E2 a h => by
      subst h; rw [← sq, ← pow_mul]
    refine ⟨he2400.trans hlen1, he5200.trans hlen1, hsz4800, hsz10400, fun hn600 => ⟨?_, ?_⟩⟩
    · exact (heFF hn600).trans (hpowMono 5200 _ _ hlen1)
    · calc 2 ^ n ≤ R2.length ^ 5200 := hsFF hn600
        _ ≤ (G.size * G.size) ^ 5200 := hpowMono 5200 _ _ hlen2
        _ = G.size ^ 10400 := hsqPow 5200 10400 G.size (by decide)
  · have h1 : n / 2400 = 0 := by omega
    have h2 : n / 5200 = 0 := by omega
    have h3 : n / 4800 = 0 := by omega
    have h4 : n / 10400 = 0 := by omega
    refine ⟨by simp [h1, hEdgePos], by simp [h2, hEdgePos], by simp [h3, hGpos],
      by simp [h4, hGpos], fun hn600 => by omega⟩

/-! ## Section 4: `Proposition 6` (`≤ (n + 1) * 2^n` General `DM02.IsDNNF` Upper Bound) -/

/-- Table-level invariant for append-only construction of arbitrary-arity `DM02.IsDNNF` tables. -/
private structure DNNFTableInv {n : Nat} (nodes : List (NNFNode n)) : Prop where
  wf : ∀ (i : Nat) (nd : NNFNode n), nodes[i]? = some nd → ∀ c ∈ nd.children, c < i
  dec : ∀ (i : Nat) (ks : List Nat), nodes[i]? = some (.andNode ks) →
    ∀ p q : Fin ks.length, p.val < q.val → Disjoint (varsAt nodes ks[p]) (varsAt nodes ks[q])

/-- Appending one decomposable node preserves `DNNFTableInv`. -/
private theorem DNNFTableInv.push {n : Nat} {nodes : List (NNFNode n)}
    (h : DNNFTableInv nodes) (nd : NNFNode n)
    (hchild : ∀ c ∈ nd.children, c < nodes.length)
    (hdecNew : ∀ ks, nd = .andNode ks →
      ∀ p q : Fin ks.length, p.val < q.val → Disjoint (varsAt nodes ks[p]) (varsAt nodes ks[q])) :
    DNNFTableInv (nodes ++ [nd]) := by
  have hgetEnd : (nodes ++ [nd])[nodes.length]? = some nd := by simp
  have hlt_or_eq : ∀ {i} {m}, (nodes ++ [nd])[i]? = some m →
      (i < nodes.length ∧ nodes[i]? = some m) ∨ (i = nodes.length ∧ m = nd) := by
    intro i m hm
    by_cases hi : i < nodes.length
    · left; rw [List.getElem?_append_left hi] at hm; exact ⟨hi, hm⟩
    · have hieq : i = nodes.length := by
        by_contra hne
        rw [List.getElem?_eq_none (by simp; omega)] at hm; cases hm
      subst hieq; rw [hgetEnd, Option.some.injEq] at hm
      exact Or.inr ⟨rfl, hm.symm⟩
  refine ⟨?_, ?_⟩
  · intro i m hm c hc
    rcases hlt_or_eq hm with ⟨_, hm'⟩ | ⟨rfl, rfl⟩
    · exact h.wf i m hm' c hc
    · exact hchild c hc
  · intro i ks hm p q hpq
    rcases hlt_or_eq hm with ⟨hi, hm'⟩ | ⟨rfl, hndEq⟩
    · have hpLt := Nat.lt_trans (h.wf i (.andNode ks) hm' _ (List.getElem_mem p.isLt)) hi
      have hqLt := Nat.lt_trans (h.wf i (.andNode ks) hm' _ (List.getElem_mem q.isLt)) hi
      rw [varsAt_append_prefix nodes [nd] ks[p] hpLt, varsAt_append_prefix nodes [nd] ks[q] hqLt]
      exact h.dec i ks hm' p q hpq
    · have hpLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem p.isLt)
      have hqLt := hchild _ (by rw [← hndEq]; exact List.getElem_mem q.isLt)
      rw [varsAt_append_prefix nodes [nd] ks[p] hpLt, varsAt_append_prefix nodes [nd] ks[q] hqLt]
      exact hdecNew ks hndEq.symm p q hpq

/-- Computable `Nodup` enumeration of all subsets `S : Finset (Fin n)`. -/
def allSubsets : (n : Nat) → List (Finset (Fin n))
  | 0 => [∅]
  | n + 1 =>
    (allSubsets n).map (fun S => S.map Fin.castSuccEmb) ++
    (allSubsets n).map (fun S => insert (Fin.last n) (S.map Fin.castSuccEmb))

/-- Every `S : Finset (Fin n)` appears in `allSubsets n`. -/
theorem mem_allSubsets {n : Nat} (S : Finset (Fin n)) : S ∈ allSubsets n := by
  induction n with
  | zero =>
    have hE : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hE; simp [allSubsets]
  | succ m ih =>
    unfold allSubsets
    rw [List.mem_append, List.mem_map, List.mem_map]
    let S' : Finset (Fin m) := Finset.univ.filter fun i : Fin m => Fin.castSucc i ∈ S
    have hmapEq : S'.map Fin.castSuccEmb = S.erase (Fin.last m) := by
      ext x
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, Finset.mem_erase, S', Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Fin.castSucc_ne_last i, hi⟩
      · rintro ⟨hne, hx⟩
        refine ⟨⟨x.val, by have := x.isLt; have := Fin.val_ne_of_ne hne; dsimp [Fin.last] at this; omega⟩,
          ?_, ?_⟩
        · convert hx using 1
          exact Fin.ext rfl
        · ext; rfl
    by_cases hlast : Fin.last m ∈ S
    · right
      refine ⟨S', ih S', ?_⟩
      rw [hmapEq, Finset.insert_erase hlast]
    · left
      refine ⟨S', ih S', ?_⟩
      rw [hmapEq, Finset.erase_eq_of_notMem hlast]

/-- `allSubsets n` has no duplicate subsets. -/
theorem nodup_allSubsets (n : Nat) : (allSubsets n).Nodup := by
  induction n with
  | zero => simp [allSubsets]
  | succ m ih =>
    unfold allSubsets
    have hinjMap : Function.Injective (fun S : Finset (Fin m) => S.map Fin.castSuccEmb) := by
      intro S₁ S₂ hEq
      ext i
      have h := Finset.ext_iff.1 hEq (Fin.castSucc i)
      simpa using h
    have hnd1 : ((allSubsets m).map fun S => S.map Fin.castSuccEmb).Nodup := ih.map hinjMap
    have hinjIns : Function.Injective
        (fun S : Finset (Fin m) => insert (Fin.last m) (S.map Fin.castSuccEmb)) := by
      intro S₁ S₂ hEq
      apply hinjMap
      have hnot : ∀ S : Finset (Fin m), Fin.last m ∉ S.map Fin.castSuccEmb := by
        intro S hm; rcases Finset.mem_map.1 hm with ⟨i, _, hi⟩
        exact Fin.castSucc_ne_last i hi
      have h1 := congrArg (fun T => T.erase (Fin.last m)) hEq
      rwa [Finset.erase_insert (hnot S₁), Finset.erase_insert (hnot S₂)] at h1
    have hnd2 : ((allSubsets m).map fun S => insert (Fin.last m) (S.map Fin.castSuccEmb)).Nodup :=
      ih.map hinjIns
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2, fun A hA B hB hAB => ?_⟩
    subst hAB
    rcases List.mem_map.1 hA with ⟨S₁, _, rfl⟩
    rcases List.mem_map.1 hB with ⟨S₂, _, hEq⟩
    have hmem : Fin.last m ∈ S₁.map Fin.castSuccEmb := by rw [← hEq]; simp
    rcases Finset.mem_map.1 hmem with ⟨i, _, hi⟩
    exact Fin.castSucc_ne_last i hi

/-- Computable `Nodup` list of all `s`-element subsets of `Fin n`. -/
def subsetsOfCard (n s : Nat) : List (Finset (Fin n)) :=
  (allSubsets n).filter fun S => decide (S.card = s)

/-- Membership in `subsetsOfCard n s` is equivalent to `S.card = s`. -/
theorem mem_subsetsOfCard {n s : Nat} {S : Finset (Fin n)} :
    S ∈ subsetsOfCard n s ↔ S.card = s := by
  simp [subsetsOfCard, mem_allSubsets]

/-- `subsetsOfCard n s` has no duplicates. -/
theorem nodup_subsetsOfCard (n s : Nat) : (subsetsOfCard n s).Nodup :=
  (nodup_allSubsets n).filter _

/-- Exact length of `subsetsOfCard n s`: equals `Nat.choose n s`. -/
theorem length_subsetsOfCard (n s : Nat) : (subsetsOfCard n s).length = n.choose s := by
  have htoFin : (subsetsOfCard n s).toFinset =
      Finset.powersetCard s (Finset.univ : Finset (Fin n)) := by
    ext S
    simp only [List.mem_toFinset, mem_subsetsOfCard, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
  rw [← List.toFinset_card_of_nodup (nodup_subsetsOfCard n s), htoFin, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Generic level-by-level append-only DAG builder over a list of subsets. -/
def addSubsetLevel {M n : Nat}
    (stepOne : List (NNFNode M) → (Finset (Fin n) → Nat) → Finset (Fin n) →
      List (NNFNode M) × Nat)
    (nodes : List (NNFNode M)) (idxMap : Finset (Fin n) → Nat) :
    List (Finset (Fin n)) → List (NNFNode M) × (Finset (Fin n) → Nat)
  | [] => (nodes, idxMap)
  | S :: rest =>
    let p := stepOne nodes idxMap S
    addSubsetLevel stepOne p.1 (Function.update idxMap S p.2) rest

/-- Helper: `addSubsetLevel` leaves `idxMap S` unchanged when `S ∉ L'`. -/
private theorem addSubsetLevel_get_of_notMem {M n : Nat}
    (stepOne : List (NNFNode M) → (Finset (Fin n) → Nat) → Finset (Fin n) →
      List (NNFNode M) × Nat)
    (S : Finset (Fin n)) :
    ∀ (L' : List (Finset (Fin n))) (n0 : List (NNFNode M)) (m0 : Finset (Fin n) → Nat),
      S ∉ L' → (addSubsetLevel stepOne n0 m0 L').2 S = m0 S := by
  intro L'
  induction L' with
  | nil => intro _ _ _; rfl
  | cons T tl ihL =>
    intro n0 m0 hnot
    have hST : S ≠ T := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnotTl : S ∉ tl := fun h => hnot (List.mem_cons_of_mem _ h)
    change (addSubsetLevel stepOne _ (Function.update m0 T _) tl).2 S = m0 S
    rw [ihL _ _ hnotTl, Function.update_of_ne hST]

/-- Shared level invariant for `addSubsetLevel`: processes a `Nodup` list `ls` of `s`-element
subsets, preserving all `> s` entries of `idxMap`, recording valid entries for every `S ∈ ls`, and
appending at most `ls.length * stepCap` nodes (with exact equality when `exactCap` holds). -/
private theorem addSubsetLevel_spec {M n : Nat}
    (base : List (NNFNode M)) (s k stepCap : Nat)
    (spec : Finset (Fin n) → (Fin M → Bool) → Prop)
    (allow : Finset (Fin n) → Finset (Fin M))
    (stepOne : List (NNFNode M) → (Finset (Fin n) → Nat) → Finset (Fin n) →
      List (NNFNode M) × Nat)
    (ls : List (Finset (Fin n))) (hnd : ls.Nodup) (hcard : ∀ S ∈ ls, S.card = s)
    (hstepSpec : ∀ (nodes : List (NNFNode M)) (idxMap : Finset (Fin n) → Nat)
        (S : Finset (Fin n)), S.card = s →
      (∃ ext0, nodes = base ++ ext0) →
      DNNFTableInv nodes →
      (∀ T : Finset (Fin n), s < T.card → T.card ≤ k →
        idxMap T < nodes.length ∧
        (∀ x, evalAt nodes x (idxMap T) = true ↔ spec T x) ∧
        varsAt nodes (idxMap T) ⊆ allow T) →
      let p := stepOne nodes idxMap S
      (∃ ext, p.1 = nodes ++ ext ∧ ext.length ≤ stepCap) ∧
      DNNFTableInv p.1 ∧
      p.2 < p.1.length ∧
      (∀ x, evalAt p.1 x p.2 = true ↔ spec S x) ∧
      varsAt p.1 p.2 ⊆ allow S) :
    ∀ (nodes : List (NNFNode M)) (idxMap : Finset (Fin n) → Nat),
      (∃ ext0, nodes = base ++ ext0) →
      DNNFTableInv nodes →
      (∀ T : Finset (Fin n), s < T.card → T.card ≤ k →
        idxMap T < nodes.length ∧
        (∀ x, evalAt nodes x (idxMap T) = true ↔ spec T x) ∧
        varsAt nodes (idxMap T) ⊆ allow T) →
      let res := addSubsetLevel stepOne nodes idxMap ls
      (∃ ext, res.1 = nodes ++ ext ∧ ext.length ≤ ls.length * stepCap) ∧
      DNNFTableInv res.1 ∧
      (∀ T : Finset (Fin n), s < T.card → res.2 T = idxMap T) ∧
      (∀ S ∈ ls,
        res.2 S < res.1.length ∧
        (∀ x, evalAt res.1 x (res.2 S) = true ↔ spec S x) ∧
        varsAt res.1 (res.2 S) ⊆ allow S) := by
  induction ls with
  | nil =>
    intro nodes idxMap _ hinv _
    exact ⟨⟨[], by simp [addSubsetLevel], by simp⟩, hinv, fun _ _ => rfl, fun _ h => by simp at h⟩
  | cons S rest ih =>
    intro nodes idxMap hbase hinv hgt
    rcases List.nodup_cons.1 hnd with ⟨hSnotRest, hndRest⟩
    have hScard : S.card = s := hcard S (List.mem_cons_self ..)
    rcases hstepSpec nodes idxMap S hScard hbase hinv hgt with
      ⟨⟨ext1, hext1Eq, hext1Len⟩, hinv1, hidx1Lt, hev1, hvars1⟩
    set p := stepOne nodes idxMap S
    let idxMap1 := Function.update idxMap S p.2
    have hgt1 : ∀ T : Finset (Fin n), s < T.card → T.card ≤ k →
        idxMap1 T < p.1.length ∧
        (∀ x, evalAt p.1 x (idxMap1 T) = true ↔ spec T x) ∧
        varsAt p.1 (idxMap1 T) ⊆ allow T := by
      intro T hT1 hT2
      have hTS : T ≠ S := fun hEq => by subst hEq; omega
      dsimp only [idxMap1]
      rw [Function.update_of_ne hTS, hext1Eq]
      rcases hgt T hT1 hT2 with ⟨hlt, hev, hv⟩
      exact ⟨by rw [List.length_append]; omega,
        fun x => by rw [evalAt_append_prefix nodes ext1 x _ hlt]; exact hev x,
        by rw [varsAt_append_prefix nodes ext1 _ hlt]; exact hv⟩
    rcases hbase with ⟨ext0, hnodesEq⟩
    rcases ih hndRest (fun T hT => hcard T (List.mem_cons_of_mem _ hT)) p.1 idxMap1
        ⟨ext0 ++ ext1, by rw [hext1Eq, hnodesEq, List.append_assoc]⟩ hinv1 hgt1 with
      ⟨⟨ext2, hext2Eq, hext2Len⟩, hinv2, hpresGt, hresRest⟩
    refine ⟨⟨ext1 ++ ext2, ?_, ?_⟩, hinv2, ?_, ?_⟩
    · change (addSubsetLevel stepOne p.1 idxMap1 rest).1 = nodes ++ (ext1 ++ ext2)
      rw [hext2Eq, hext1Eq, List.append_assoc]
    · simp only [List.length_append, List.length_cons]
      have hmul : (rest.length + 1) * stepCap = rest.length * stepCap + stepCap := by ring
      omega
    · intro T hT
      have hTS : T ≠ S := fun hEq => by subst hEq; omega
      change (addSubsetLevel stepOne p.1 idxMap1 rest).2 T = idxMap T
      rw [hpresGt T hT]
      dsimp only [idxMap1]
      exact Function.update_of_ne hTS _ _
    · intro T hT
      rcases List.mem_cons.1 hT with rfl | hTrest
      · have hidxS : (addSubsetLevel stepOne p.1 idxMap1 rest).2 T = p.2 := by
          rw [addSubsetLevel_get_of_notMem stepOne T rest p.1 idxMap1 hSnotRest]; simp [idxMap1]
        change (addSubsetLevel stepOne p.1 idxMap1 rest).2 T <
            (addSubsetLevel stepOne p.1 idxMap1 rest).1.length ∧
          (∀ x, evalAt (addSubsetLevel stepOne p.1 idxMap1 rest).1 x
            ((addSubsetLevel stepOne p.1 idxMap1 rest).2 T) = true ↔ spec T x) ∧
          varsAt (addSubsetLevel stepOne p.1 idxMap1 rest).1
            ((addSubsetLevel stepOne p.1 idxMap1 rest).2 T) ⊆ allow T
        rw [hidxS, hext2Eq]
        exact ⟨by rw [List.length_append]; omega,
          fun x => by rw [evalAt_append_prefix p.1 ext2 x _ hidx1Lt]; exact hev1 x,
          by rw [varsAt_append_prefix p.1 ext2 _ hidx1Lt]; exact hvars1⟩
      · exact hresRest T hTrest

/-- Shared literal base table of `2 * M` nodes: index `2 * v` is `.lit v true` and `2 * v + 1` is
`.lit v false`. -/
def litBaseTable (M : Nat) : List (NNFNode M) :=
  (List.finRange M).flatMap fun v => [.lit v true, .lit v false]

/-- Exact length of `litBaseTable M` is `2 * M`. -/
theorem litBaseTable_length (M : Nat) : (litBaseTable M).length = 2 * M := by
  have haux : ∀ L : List (Fin M),
      (L.flatMap fun v => ([NNFNode.lit v true, NNFNode.lit v false])).length = 2 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih => simp [ih]; omega
  simpa [litBaseTable, List.length_finRange] using haux (List.finRange M)

/-- Lookup in `litBaseTable M` for positive literal `2 * v.val`. -/
theorem litBaseTable_getElem?_pos {M : Nat} (v : Fin M) :
    (litBaseTable M)[2 * v.val]? = some (.lit v true) := by
  have haux : ∀ (L : List (Fin M)) (i : Nat) (hi : i < L.length),
      (L.flatMap fun w => ([NNFNode.lit w true, NNFNode.lit w false]))[2 * i]? =
        some (.lit (L[i]'hi) true) := by
    intro L
    induction L with
    | nil => intro i hi; simp at hi
    | cons a t ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < t.length := by simp at hi; omega
        have hidx : 2 * (j + 1) = (2 * j) + 2 := by omega
        simpa [List.flatMap_cons, hidx] using ih j hj
  have h := haux (List.finRange M) v.val (by simp [v.isLt])
  simpa [litBaseTable] using h

/-- Lookup in `litBaseTable M` for negative literal `2 * v.val + 1`. -/
theorem litBaseTable_getElem?_neg {M : Nat} (v : Fin M) :
    (litBaseTable M)[2 * v.val + 1]? = some (.lit v false) := by
  have haux : ∀ (L : List (Fin M)) (i : Nat) (hi : i < L.length),
      (L.flatMap fun w => ([NNFNode.lit w true, NNFNode.lit w false]))[2 * i + 1]? =
        some (.lit (L[i]'hi) false) := by
    intro L
    induction L with
    | nil => intro i hi; simp at hi
    | cons a t ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < t.length := by simp at hi; omega
        have hidx : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
        simpa [List.flatMap_cons, hidx] using ih j hj
  have h := haux (List.finRange M) v.val (by simp [v.isLt])
  simpa [litBaseTable] using h

/-- Node index of a signed literal `l : Lit M` inside `litBaseTable M`. -/
def litIdx {M : Nat} (l : Lit M) : Nat :=
  if l.2 then 2 * l.1.val else 2 * l.1.val + 1

/-- `litIdx l < (litBaseTable M).length` and evaluates/has support matching `l`. -/
theorem litIdx_spec {M : Nat} (l : Lit M) :
    litIdx l < (litBaseTable M).length ∧
    (litBaseTable M)[litIdx l]? = some (.lit l.1 l.2) ∧
    (∀ x, evalAt (litBaseTable M) x (litIdx l) = evalLit l x) ∧
    varsAt (litBaseTable M) (litIdx l) = {l.1} := by
  rcases l with ⟨v, pos⟩
  cases pos with
  | true =>
    have hget := litBaseTable_getElem?_pos v
    have hlt : 2 * v.val < (litBaseTable M).length := by rw [litBaseTable_length]; omega
    exact ⟨by simpa [litIdx] using hlt, by simpa [litIdx] using hget,
      fun x => by simp only [litIdx, ↓reduceIte]; rw [evalAt_lit _ _ hget]; rfl,
      by simp only [litIdx, ↓reduceIte]; exact varsAt_lit _ hget⟩
  | false =>
    have hget := litBaseTable_getElem?_neg v
    have hlt : 2 * v.val + 1 < (litBaseTable M).length := by rw [litBaseTable_length]; omega
    exact ⟨by simpa [litIdx] using hlt, by simpa [litIdx] using hget,
      fun x => by simp only [litIdx, Bool.false_eq_true, ↓reduceIte]; rw [evalAt_lit _ _ hget]; rfl,
      by simp only [litIdx, Bool.false_eq_true, ↓reduceIte]; exact varsAt_lit _ hget⟩

/-- `litBaseTable M` satisfies `DNNFTableInv` (all vertices are literal leaves). -/
private theorem litBaseTable_inv (M : Nat) : DNNFTableInv (litBaseTable M) := by
  have hleaf : ∀ (i : Nat) (nd : NNFNode M), (litBaseTable M)[i]? = some nd →
      ∃ (v : Fin M) (pos : Bool), nd = NNFNode.lit v pos := by
    intro i nd hnd
    have hmem : nd ∈ litBaseTable M := List.mem_of_getElem? hnd
    unfold litBaseTable at hmem
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with ⟨v, rfl | rfl⟩
    · exact ⟨v, true, rfl⟩
    · exact ⟨v, false, rfl⟩
  refine ⟨fun i nd hnd c hc => ?_, fun i ks hnd => ?_⟩
  · rcases hleaf i nd hnd with ⟨v, pos, rfl⟩; simp [NNFNode.children] at hc
  · rcases hleaf i (.andNode ks) hnd with ⟨v, pos, hEq⟩; cases hEq

/-- Sub-problem predicate for `Proposition 6`: `x` is transitive on `Fin n \ S`. -/
def linOnComplement {n : Nat} (S : Finset (Fin n)) (x : Fin (numPairs n) → Bool) : Prop :=
  ∀ (a b c : Fin n), a ∉ S → b ∉ S → c ∉ S →
    ∀ (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
      evalOriented x a b hab = true → evalOriented x b c hbc = true →
        evalOriented x a c hac = true

/-- Every finite nonempty transitive tournament on `A = Fin n \ S` has a minimum element `i ∈ A`
such that `∀ j ∈ A, j ≠ i → i ≺_x j`. -/
private theorem exists_min_of_linOnComplement {n : Nat} {S : Finset (Fin n)}
    {x : Fin (numPairs n) → Bool} (hlin : linOnComplement S x)
    (hne : (Finset.univ \ S).Nonempty) :
    ∃ i : Fin n, i ∉ S ∧ ∀ (j : Fin n), j ∉ S → (hij : i ≠ j) →
      evalOriented x i j hij = true := by
  let A := Finset.univ \ S
  have haux : ∀ (T : Finset (Fin n)), T ⊆ A → T.Nonempty →
      ∃ i ∈ T, ∀ j ∈ T, (hij : i ≠ j) → evalOriented x i j hij = true := by
    intro T
    induction T using Finset.induction with
    | empty => intro _ hneT; exact absurd hneT (by simp)
    | @insert a T haNotT ih =>
      intro hsub _
      by_cases hTe : T.Nonempty
      · have hTsub : T ⊆ A := (Finset.subset_insert a T).trans hsub
        rcases ih hTsub hTe with ⟨m, hmT, hmMin⟩
        have ham : a ≠ m := fun hEq => haNotT (hEq ▸ hmT)
        cases hcmp : evalOriented x a m ham with
        | true =>
          refine ⟨a, Finset.mem_insert_self a T, fun j hj haj => ?_⟩
          rcases Finset.mem_insert.1 hj with rfl | hjT
          · exact absurd rfl haj
          · by_cases hjm : m = j
            · subst hjm; exact hcmp
            · have haA : a ∉ S := (Finset.mem_sdiff.1 (hsub (Finset.mem_insert_self a T))).2
              have hmA : m ∉ S := (Finset.mem_sdiff.1 (hTsub hmT)).2
              have hjA : j ∉ S := (Finset.mem_sdiff.1 (hTsub hjT)).2
              exact hlin a m j haA hmA hjA ham hjm haj hcmp (hmMin j hjT hjm)
        | false =>
          refine ⟨m, Finset.mem_insert_of_mem hmT, fun j hj hmj => ?_⟩
          rcases Finset.mem_insert.1 hj with rfl | hjT
          · rw [evalOriented_symm x j m ham, hcmp]; rfl
          · exact hmMin j hjT hmj
      · have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.1 hTe
        subst hTempty
        exact ⟨a, Finset.mem_insert_self a ∅, fun j hj haj => by simp at hj; exact absurd hj.symm haj⟩
  rcases haux A (Finset.Subset.refl _) hne with ⟨i, hiA, hiMin⟩
  exact ⟨i, (Finset.mem_sdiff.1 hiA).2, fun j hj hij =>
    hiMin j (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩) hij⟩

/-- Allowed variable set for node `C_S` in `Proposition 6`: edges with both endpoints outside `S`. -/
def linAllowedVars {n : Nat} (S : Finset (Fin n)) : Finset (Fin (numPairs n)) :=
  Finset.univ.filter fun e => (unpairIdx n e).1.1 ∉ S ∧ (unpairIdx n e).1.2 ∉ S

/-- Single branch conjunction node `C_{i, S}` for `Proposition 6`. -/
private def linBranchNode (n : Nat) (idxMap : Finset (Fin n) → Nat) (S : Finset (Fin n))
    (rem : List (Fin n)) (i : Fin n) : NNFNode (numPairs n) :=
  let lits : List Nat :=
    (rem.filter fun j => decide (j ≠ i)).map fun j =>
      if h : i ≠ j then litIdx (orientedVar i j h) else 0
  .andNode (lits ++ [idxMap (insert i S)])

/-- Appends one `C_{i, S}` branch node and records its index for `Proposition 6`. -/
private def linStepBranch (n : Nat) (idxMap : Finset (Fin n) → Nat) (S : Finset (Fin n))
    (rem : List (Fin n)) (st : List (NNFNode (numPairs n)) × List Nat) (i : Fin n) :
    List (NNFNode (numPairs n)) × List Nat :=
  (st.1 ++ [linBranchNode n idxMap S rem i], st.2 ++ [st.1.length])

/-- Adds the `C_{i, S}` (`i ∉ S`) nodes and the `C_S` node for a single subset `S ⊆ Fin n`. -/
def linStepOne (n : Nat) (nodes : List (NNFNode (numPairs n)))
    (idxMap : Finset (Fin n) → Nat) (S : Finset (Fin n)) :
    List (NNFNode (numPairs n)) × Nat :=
  let rem := (List.finRange n).filter fun i => decide (i ∉ S)
  if rem.isEmpty then
    (nodes ++ [.const true], nodes.length)
  else
    let p := rem.foldl (linStepBranch n idxMap S rem) (nodes, [])
    (p.1 ++ [.orNode p.2], p.1.length)

/-- Iterates `addSubsetLevel (linStepOne n)` from cardinality `n` down to `n - rem`. -/
def linBuildLevels (n : Nat) : Nat →
    List (NNFNode (numPairs n)) × (Finset (Fin n) → Nat)
  | 0 => addSubsetLevel (linStepOne n) (litBaseTable (numPairs n)) (fun _ => 0)
      (subsetsOfCard n n)
  | rem + 1 =>
    let st := linBuildLevels n rem
    addSubsetLevel (linStepOne n) st.1 st.2 (subsetsOfCard n (n - (rem + 1)))

/-- **`Proposition 6` (`DeHaan18`):** explicit, computable dynamic-programming `DM02.IsDNNF`
circuit expressing `linRel n` in size `≤ (n + 1) * 2^n`. -/
def linRelDNNF (n : Nat) : NNF (numPairs n) :=
  let st := linBuildLevels n n
  ⟨st.1, st.2 ∅⟩

/-- Helper: elementary exponential inequality `2 * (n - 1) ≤ 2 ^ n` for all `n`. -/
private theorem two_mul_pred_le_two_pow (n : Nat) : 2 * (n - 1) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk : 2 * k ≤ 2 ^ (k + 1) := ih
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      have hpos : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- Exact binomial weighted sum identity `2 * ∑_{t=0}^n (n - t) * C(n, t) = n * 2^n`. -/
private theorem two_mul_sum_sub_choose (n : Nat) :
    2 * ∑ t ∈ Finset.range (n + 1), (n - t) * n.choose t = n * 2 ^ n := by
  have hrefl : ∑ t ∈ Finset.range (n + 1), (n - t) * n.choose t =
      ∑ t ∈ Finset.range (n + 1), t * n.choose t := by
    rw [← Finset.sum_range_reflect (fun t => t * n.choose t) (n + 1)]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htle : t ≤ n := by have := Finset.mem_range.1 ht; omega
    have hsub : n + 1 - 1 - t = n - t := by omega
    rw [hsub, Nat.choose_symm htle]
  calc 2 * ∑ t ∈ Finset.range (n + 1), (n - t) * n.choose t
      = (∑ t ∈ Finset.range (n + 1), (n - t) * n.choose t) +
        (∑ t ∈ Finset.range (n + 1), t * n.choose t) := by rw [two_mul, ← hrefl]
    _ = ∑ t ∈ Finset.range (n + 1), ((n - t) * n.choose t + t * n.choose t) :=
        Finset.sum_add_distrib.symm
    _ = ∑ t ∈ Finset.range (n + 1), n * n.choose t := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htle : t ≤ n := by have := Finset.mem_range.1 ht; omega
        rw [← Nat.add_mul, Nat.sub_add_cancel htle]
    _ = n * ∑ t ∈ Finset.range (n + 1), n.choose t := (Finset.mul_sum ..).symm
    _ = n * 2 ^ n := by rw [Nat.sum_range_choose]

/-- Single-branch specification for `linBranchNode` in `Proposition 6`. -/
private theorem linBranchNode_spec {n : Nat} {acc : List (NNFNode (numPairs n))}
    {idxMap : Finset (Fin n) → Nat} {S : Finset (Fin n)} {rem : List (Fin n)} {i : Fin n}
    (hremMem : ∀ j : Fin n, j ∈ rem ↔ j ∉ S) (hremNd : rem.Nodup) (hiNotS : i ∉ S)
    (hinvA : DNNFTableInv acc)
    (hlitAcc : ∀ (j : Fin n) (hij : i ≠ j),
      litIdx (orientedVar i j hij) < acc.length ∧
      (∀ x, evalAt acc x (litIdx (orientedVar i j hij)) = evalOriented x i j hij) ∧
      varsAt acc (litIdx (orientedVar i j hij)) = {edgeIdx i j hij})
    (hsubAcc : idxMap (insert i S) < acc.length ∧
      (∀ x, evalAt acc x (idxMap (insert i S)) = true ↔ linOnComplement (insert i S) x) ∧
      varsAt acc (idxMap (insert i S)) ⊆ linAllowedVars (insert i S)) :
    let nd := linBranchNode n idxMap S rem i
    let acc1 := acc ++ [nd]
    DNNFTableInv acc1 ∧
    varsAt acc1 acc.length ⊆ linAllowedVars S ∧
    (∀ x, evalAt acc1 x acc.length = true ↔
      (∀ j : Fin n, j ∉ S → (hij : i ≠ j) → evalOriented x i j hij = true) ∧
      linOnComplement (insert i S) x) := by
  set filt := rem.filter fun j => decide (j ≠ i)
  have hfiltNd : filt.Nodup := hremNd.filter _
  let lits : List Nat := filt.map fun j => if h : i ≠ j then litIdx (orientedVar i j h) else 0
  let subIdx := idxMap (insert i S)
  let ks := lits ++ [subIdx]
  have hndEq : linBranchNode n idxMap S rem i = .andNode ks := rfl
  have hksLt : ∀ c ∈ ks, c < acc.length := by
    intro c hc; simp only [ks, List.mem_append, List.mem_singleton] at hc
    rcases hc with hcL | rfl
    · rcases List.mem_map.1 hcL with ⟨j, hj, rfl⟩
      have hji : j ≠ i := by simpa using (List.mem_filter.1 hj).2
      rw [dite_eq_left_of_eq_true (eq_true hji.symm)]; exact (hlitAcc j hji.symm).1
    · exact hsubAcc.1
  have hdecNew : ∀ l, linBranchNode n idxMap S rem i = .andNode l →
      ∀ p q : Fin l.length, p.val < q.val → Disjoint (varsAt acc l[p]) (varsAt acc l[q]) := by
    intro l hl p q hpq
    rw [hndEq] at hl; injection hl with hl'; subst hl'
    have hlitsLen : lits.length = filt.length := List.length_map ..
    have hksLen : ks.length = lits.length + 1 := by simp [ks]
    have hpLtL : p.val < lits.length := by omega
    have hpFilt : p.val < filt.length := by omega
    have hjpNe : filt[p.val]'hpFilt ≠ i := by simpa using (List.mem_filter.1 (List.getElem_mem hpFilt)).2
    have hpVars : varsAt acc ks[p] = {edgeIdx i (filt[p.val]'hpFilt) hjpNe.symm} := by
      have hpEq : ks[p] = lits[p.val]'hpLtL := List.getElem_append_left hpLtL
      have hpLit : lits[p.val]'hpLtL = litIdx (orientedVar i (filt[p.val]'hpFilt) hjpNe.symm) := by
        simp only [lits, List.getElem_map]; rw [dite_eq_left_of_eq_true (eq_true hjpNe.symm)]
      rw [hpEq, hpLit]; exact (hlitAcc _ hjpNe.symm).2.2
    rw [hpVars, Finset.disjoint_singleton_left]
    by_cases hqLtL : q.val < lits.length
    · have hqFilt : q.val < filt.length := by omega
      have hjqNe : filt[q.val]'hqFilt ≠ i := by simpa using (List.mem_filter.1 (List.getElem_mem hqFilt)).2
      have hqVars : varsAt acc ks[q] = {edgeIdx i (filt[q.val]'hqFilt) hjqNe.symm} := by
        have hqEq : ks[q] = lits[q.val]'hqLtL := List.getElem_append_left hqLtL
        have hqLit : lits[q.val]'hqLtL = litIdx (orientedVar i (filt[q.val]'hqFilt) hjqNe.symm) := by
          simp only [lits, List.getElem_map]; rw [dite_eq_left_of_eq_true (eq_true hjqNe.symm)]
        rw [hqEq, hqLit]; exact (hlitAcc _ hjqNe.symm).2.2
      rw [hqVars, Finset.mem_singleton]; intro hEdgeEq
      rw [edgeIdx_eq_iff] at hEdgeEq
      rcases hEdgeEq with ⟨_, hEqF⟩ | ⟨h1, _⟩
      · have := (List.Nodup.getElem_inj_iff hfiltNd).1 hEqF; omega
      · exact hjqNe h1.symm
    · have hqEq : ks[q] = subIdx := by simp [ks, show q.val = lits.length by omega]
      rw [hqEq]; intro hmemSub
      have hmemAllow := hsubAcc.2.2 hmemSub
      simp only [linAllowedVars, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, not_or] at hmemAllow
      by_cases hltij : i.val < (filt[p.val]'hpFilt).val
      · have h1 := hmemAllow.1.1; rw [edgeIdx_of_lt _ hltij, unpairIdx_pairIdx] at h1; exact h1 rfl
      · have hgtij : (filt[p.val]'hpFilt).val < i.val := by
          have := Fin.val_ne_of_ne hjpNe.symm; omega
        have h2 := hmemAllow.2.1; rw [edgeIdx_of_gt _ hgtij, unpairIdx_pairIdx] at h2; exact h2 rfl
  have hinv1 : DNNFTableInv (acc ++ [linBranchNode n idxMap S rem i]) :=
    hinvA.push _ (by rw [hndEq]; exact hksLt) hdecNew
  have hget1 : (acc ++ [linBranchNode n idxMap S rem i])[acc.length]? = some (.andNode ks) := by
    simp [hndEq]
  refine ⟨hinv1, ?_, ?_⟩
  · rw [varsAt_andNode hget1 hksLt]
    intro e he; rw [mem_unionFinsets] at he; rcases he with ⟨c, hcKs, hec⟩
    rw [varsAt_append_prefix acc _ c (hksLt c hcKs)] at hec
    simp only [ks, List.mem_append, List.mem_singleton] at hcKs
    rcases hcKs with hcL | rfl
    · rcases List.mem_map.1 hcL with ⟨j, hj, rfl⟩
      rcases List.mem_filter.1 hj with ⟨hjRem, hjNe⟩
      have hji : j ≠ i := by simpa using hjNe
      rw [dite_eq_left_of_eq_true (eq_true hji.symm), (hlitAcc j hji.symm).2.2,
        Finset.mem_singleton] at hec
      subst hec; simp only [linAllowedVars, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hltij : i.val < j.val
      · rw [edgeIdx_of_lt _ hltij, unpairIdx_pairIdx]; exact ⟨hiNotS, (hremMem j).1 hjRem⟩
      · have hgtij : j.val < i.val := by have := Fin.val_ne_of_ne hji; omega
        rw [edgeIdx_of_gt _ hgtij, unpairIdx_pairIdx]; exact ⟨(hremMem j).1 hjRem, hiNotS⟩
    · have hm := hsubAcc.2.2 hec
      simp only [linAllowedVars, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, not_or] at hm ⊢
      exact ⟨hm.1.2, hm.2.2⟩
  · intro x
    rw [evalAt_andNode hget1 hksLt, List.all_eq_true]
    constructor
    · intro hall
      refine ⟨fun j hjNotS hij => ?_, ?_⟩
      · have hcMem : litIdx (orientedVar i j hij) ∈ ks := by
          simp only [ks, List.mem_append]; left
          exact List.mem_map.2 ⟨j, List.mem_filter.2 ⟨(hremMem j).2 hjNotS, by simpa using hij.symm⟩,
            by rw [dite_eq_left_of_eq_true (eq_true hij)]⟩
        have h1 := hall _ hcMem
        rwa [evalAt_append_prefix acc _ x _ (hlitAcc j hij).1, (hlitAcc j hij).2.1 x] at h1
      · have h2 := hall subIdx (by simp [ks])
        rw [evalAt_append_prefix acc _ x _ hsubAcc.1] at h2; exact (hsubAcc.2.1 x).1 h2
    · rintro ⟨hmin, hsubLin⟩ c hcKs
      rw [evalAt_append_prefix acc _ x c (hksLt c hcKs)]
      simp only [ks, List.mem_append, List.mem_singleton] at hcKs
      rcases hcKs with hcL | rfl
      · rcases List.mem_map.1 hcL with ⟨j, hj, rfl⟩
        rcases List.mem_filter.1 hj with ⟨hjRem, hjNe⟩
        have hji : j ≠ i := by simpa using hjNe
        rw [dite_eq_left_of_eq_true (eq_true hji.symm), (hlitAcc j hji.symm).2.1 x]
        exact hmin j ((hremMem j).1 hjRem) hji.symm
      · exact (hsubAcc.2.1 x).2 hsubLin

/-- Fold invariant for `linStepBranch` across a list `ls` of vertices outside `S`. -/
private theorem linFold_spec {n : Nat} {nodes : List (NNFNode (numPairs n))}
    {idxMap : Finset (Fin n) → Nat} {S : Finset (Fin n)} {rem : List (Fin n)}
    (hremMem : ∀ j : Fin n, j ∈ rem ↔ j ∉ S) (hremNd : rem.Nodup)
    (hlitIn : ∀ l : Lit (numPairs n),
      litIdx l < nodes.length ∧ (∀ x, evalAt nodes x (litIdx l) = evalLit l x) ∧
      varsAt nodes (litIdx l) = {l.1})
    (hsucc : ∀ i : Fin n, i ∉ S →
      idxMap (insert i S) < nodes.length ∧
      (∀ x, evalAt nodes x (idxMap (insert i S)) = true ↔ linOnComplement (insert i S) x) ∧
      varsAt nodes (idxMap (insert i S)) ⊆ linAllowedVars (insert i S)) :
    ∀ (ls : List (Fin n)), (∀ i ∈ ls, i ∉ S) →
      ∀ (acc : List (NNFNode (numPairs n))) (bIdxs : List Nat),
        (∃ extA, acc = nodes ++ extA) → DNNFTableInv acc →
        (∀ c ∈ bIdxs, c < acc.length) → (∀ c ∈ bIdxs, varsAt acc c ⊆ linAllowedVars S) →
        let res := ls.foldl (linStepBranch n idxMap S rem) (acc, bIdxs)
        (∃ ext, res.1 = acc ++ ext ∧ ext.length = ls.length) ∧
        DNNFTableInv res.1 ∧
        (∀ c ∈ res.2, c < res.1.length) ∧
        (∀ c ∈ res.2, varsAt res.1 c ⊆ linAllowedVars S) ∧
        (∀ x, res.2.any (evalAt res.1 x) = true ↔
          bIdxs.any (evalAt acc x) = true ∨
          ∃ i ∈ ls,
            (∀ j : Fin n, j ∉ S → (hij : i ≠ j) → evalOriented x i j hij = true) ∧
            linOnComplement (insert i S) x) := by
  intro ls
  induction ls with
  | nil => intro _ acc bIdxs _ hinvA hbLt hbVars; exact ⟨⟨[], by simp, rfl⟩, hinvA, hbLt, hbVars, fun _ => by simp⟩
  | cons i rest ih =>
    intro hls acc bIdxs ⟨extA, haccEq⟩ hinvA hbLt hbVars
    have hiNotS : i ∉ S := hls i (List.mem_cons_self ..)
    have hsuccI := hsucc i hiNotS
    have hlitAcc : ∀ (j : Fin n) (hij : i ≠ j),
        litIdx (orientedVar i j hij) < acc.length ∧
        (∀ x, evalAt acc x (litIdx (orientedVar i j hij)) = evalOriented x i j hij) ∧
        varsAt acc (litIdx (orientedVar i j hij)) = {edgeIdx i j hij} := fun j hij => by
      rcases hlitIn (orientedVar i j hij) with ⟨hlt, hev, hvars⟩; rw [haccEq]
      exact ⟨by rw [List.length_append]; omega,
        fun x => by rw [evalAt_append_prefix nodes extA x _ hlt, hev x]; rfl,
        by rw [varsAt_append_prefix nodes extA _ hlt, hvars]; rfl⟩
    have hsubAcc : idxMap (insert i S) < acc.length ∧
        (∀ x, evalAt acc x (idxMap (insert i S)) = true ↔ linOnComplement (insert i S) x) ∧
        varsAt acc (idxMap (insert i S)) ⊆ linAllowedVars (insert i S) := by
      rw [haccEq]
      exact ⟨by rw [List.length_append]; omega,
        fun x => by rw [evalAt_append_prefix nodes extA x _ hsuccI.1]; exact hsuccI.2.1 x,
        by rw [varsAt_append_prefix nodes extA _ hsuccI.1]; exact hsuccI.2.2⟩
    rcases linBranchNode_spec hremMem hremNd hiNotS hinvA hlitAcc hsubAcc with ⟨hinv1, hvars1, heval1⟩
    set nd := linBranchNode n idxMap S rem i
    set acc1 := acc ++ [nd]
    have hb1Lt : ∀ c ∈ bIdxs ++ [acc.length], c < acc1.length := by
      intro c hc; simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hcB | rfl
      · have := hbLt c hcB; simp [acc1]; omega
      · simp [acc1]
    have hb1Vars : ∀ c ∈ bIdxs ++ [acc.length], varsAt acc1 c ⊆ linAllowedVars S := by
      intro c hc; simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hcB | rfl
      · rw [varsAt_append_prefix acc [nd] c (hbLt c hcB)]; exact hbVars c hcB
      · exact hvars1
    have hrec := ih (fun k hk => hls k (List.mem_cons_of_mem _ hk)) acc1 (bIdxs ++ [acc.length])
      ⟨extA ++ [nd], by rw [show acc1 = acc ++ [nd] from rfl, haccEq, List.append_assoc]⟩
      hinv1 hb1Lt hb1Vars
    rcases hrec with ⟨⟨extR, hextEq, hextLen⟩, hinvRes, hresLt, hresVars, hresEv⟩
    refine ⟨⟨nd :: extR, ?_, by simp [hextLen]⟩, hinvRes, hresLt, hresVars, ?_⟩
    · change (rest.foldl (linStepBranch n idxMap S rem) (acc1, bIdxs ++ [acc.length])).1 = _
      rw [hextEq]; simp [acc1]
    · intro x
      change ((rest.foldl (linStepBranch n idxMap S rem) (acc1, bIdxs ++ [acc.length])).2.any
        (evalAt (rest.foldl (linStepBranch n idxMap S rem) (acc1, bIdxs ++ [acc.length])).1 x) =
          true) ↔ _
      rw [hresEv x, List.any_append, Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false,
        heval1 x, listAnyCongr fun c hc => evalAt_append_prefix acc [nd] x c (hbLt c hc)]
      simp only [List.mem_cons, exists_eq_or_imp]; tauto

/-- Specification of one `linStepOne n` call given that `nodes` starts with `litBaseTable` and
`idxMap` already holds valid nodes for every strictly larger subset `insert i S`. -/
private theorem linStepOne_spec {n : Nat} {nodes : List (NNFNode (numPairs n))}
    {idxMap : Finset (Fin n) → Nat} {S : Finset (Fin n)}
    (hinv : DNNFTableInv nodes)
    (hbase : ∃ ext0, nodes = litBaseTable (numPairs n) ++ ext0)
    (hsucc : ∀ i : Fin n, i ∉ S →
      idxMap (insert i S) < nodes.length ∧
      (∀ x, evalAt nodes x (idxMap (insert i S)) = true ↔ linOnComplement (insert i S) x) ∧
      varsAt nodes (idxMap (insert i S)) ⊆ linAllowedVars (insert i S)) :
    let p := linStepOne n nodes idxMap S
    (∃ ext, p.1 = nodes ++ ext ∧ ext.length = 1 + (n - S.card)) ∧
    DNNFTableInv p.1 ∧
    p.2 < p.1.length ∧
    (∀ x, evalAt p.1 x p.2 = true ↔ linOnComplement S x) ∧
    varsAt p.1 p.2 ⊆ linAllowedVars S := by
  unfold linStepOne
  dsimp only
  set rem := (List.finRange n).filter fun i => decide (i ∉ S)
  have hremMem : ∀ i : Fin n, i ∈ rem ↔ i ∉ S := fun i => by simp [rem]
  have hremNodup : rem.Nodup := (List.nodup_finRange n).filter _
  have hremLen : rem.length = n - S.card := by
    have htf : rem.toFinset = Finset.univ \ S := by ext i; simp [rem]
    rw [← List.toFinset_card_of_nodup hremNodup, htf,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hlitIn : ∀ (l : Lit (numPairs n)),
      litIdx l < nodes.length ∧ (∀ x, evalAt nodes x (litIdx l) = evalLit l x) ∧
      varsAt nodes (litIdx l) = {l.1} := fun l => by
    rcases hbase with ⟨ext0, rfl⟩; rcases litIdx_spec l with ⟨hlt, _, hev, hvars⟩
    exact ⟨by rw [List.length_append]; omega,
      fun x => by rw [evalAt_append_prefix _ ext0 x _ hlt, hev x],
      by rw [varsAt_append_prefix _ ext0 _ hlt, hvars]⟩
  by_cases hemp : rem.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hremNil : rem = [] := List.isEmpty_iff.1 hemp
    have hcardEq : S.card = n := by
      have : n - S.card = 0 := by rw [← hremLen, hremNil]; rfl
      have hle : S.card ≤ n := (Finset.card_le_univ S).trans (by rw [Fintype.card_fin]); omega
    have hallS : ∀ a : Fin n, a ∈ S := fun a => by
      by_contra hnot; have hm := (hremMem a).2 hnot; rw [hremNil] at hm; simp at hm
    have hinv' : DNNFTableInv (nodes ++ [.const true]) :=
      hinv.push (.const true) (fun _ h => by simp [NNFNode.children] at h) (fun _ h => by cases h)
    have hget : (nodes ++ [.const true])[nodes.length]? = some (.const true) := by simp
    refine ⟨⟨[.const true], rfl, by simp [hcardEq]⟩, hinv', by simp, ?_, ?_⟩
    · intro x; rw [evalAt_const _ _ hget]
      exact ⟨fun _ a _ _ ha => absurd (hallS a) ha, fun _ => rfl⟩
    · rw [varsAt_const _ hget]; exact Finset.empty_subset _
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hfold := linFold_spec hremMem hremNodup hlitIn hsucc rem (fun i hi => (hremMem i).1 hi)
      nodes [] ⟨[], by simp⟩ hinv (fun _ h => by simp at h) (fun _ h => by simp at h)
    rcases hfold with ⟨⟨extF, hextFEq, hextFLen⟩, hinvF, hflt, hfVars, hfEv⟩
    set res := rem.foldl (linStepBranch n idxMap S rem) (nodes, [])
    have hinvFinal : DNNFTableInv (res.1 ++ [.orNode res.2]) :=
      hinvF.push (.orNode res.2) hflt (fun _ h => by cases h)
    have hgetFinal : (res.1 ++ [.orNode res.2])[res.1.length]? = some (.orNode res.2) := by simp
    refine ⟨⟨extF ++ [.orNode res.2], ?_, ?_⟩, hinvFinal, by simp, ?_, ?_⟩
    · rw [hextFEq, List.append_assoc]
    · simp only [List.length_append, hextFLen, List.length_singleton, hremLen]; omega
    · intro x
      rw [evalAt_orNode hgetFinal hflt]
      have hcongr : res.2.any (evalAt (res.1 ++ [.orNode res.2]) x) = res.2.any (evalAt res.1 x) :=
        listAnyCongr fun c hc => evalAt_append_prefix res.1 [.orNode res.2] x c (hflt c hc)
      rw [hcongr, hfEv x]
      simp only [List.any_nil, Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨i, hiRem, hmin, hsubLin⟩
        intro a b c ha hb hc hab hbc hac h1 h2
        by_cases hai : a = i
        · subst hai; exact hmin c hc hac
        · by_cases hbi : b = i
          · subst hbi
            have hia := hmin a ha hab.symm
            rw [evalOriented_symm x a b hab, h1] at hia; cases hia
          · by_cases hci : c = i
            · subst hci
              have hib := hmin b hb hbc.symm
              rw [evalOriented_symm x b c hbc, h2] at hib; cases hib
            · exact hsubLin a b c (by simp [ha, hai]) (by simp [hb, hbi]) (by simp [hc, hci])
                hab hbc hac h1 h2
      · intro hlin
        have hne : (Finset.univ \ S).Nonempty := by
          cases hrem : rem with
          | nil => rw [hrem] at hemp; simp at hemp
          | cons i _ =>
            exact ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ i, (hremMem i).1 (by simp [hrem])⟩⟩
        rcases exists_min_of_linOnComplement hlin hne with ⟨i, hiNotS, hmin⟩
        refine ⟨i, (hremMem i).2 hiNotS, hmin, fun a b c ha hb hc => ?_⟩
        simp only [Finset.mem_insert, not_or] at ha hb hc
        exact hlin a b c ha.2 hb.2 hc.2
    · rw [varsAt_orNode hgetFinal hflt]
      intro e he
      rw [mem_unionFinsets] at he
      rcases he with ⟨c, hc, hec⟩
      rw [varsAt_append_prefix res.1 [.orNode res.2] c (hflt c hc)] at hec
      exact hfVars c hc hec

/-- Level invariant for `linBuildLevels n rem` (`0 ≤ rem ≤ n`). -/
private theorem linBuildLevels_spec (n : Nat) :
    ∀ rem ≤ n,
      let st := linBuildLevels n rem
      (∃ ext0, st.1 = litBaseTable (numPairs n) ++ ext0) ∧
      DNNFTableInv st.1 ∧
      st.1.length ≤ 2 * numPairs n +
        ∑ t ∈ Finset.range (rem + 1), (n.choose (n - t)) * (1 + t) ∧
      ∀ S : Finset (Fin n), n - rem ≤ S.card →
        st.2 S < st.1.length ∧
        (∀ x, evalAt st.1 x (st.2 S) = true ↔ linOnComplement S x) ∧
        varsAt st.1 (st.2 S) ⊆ linAllowedVars S := by
  intro rem hrem
  induction rem with
  | zero =>
    have hstep := addSubsetLevel_spec (litBaseTable (numPairs n)) n n 1 linOnComplement
      linAllowedVars (linStepOne n) (subsetsOfCard n n) (nodup_subsetsOfCard n n)
      (fun S hS => mem_subsetsOfCard.1 hS)
      (fun nodes idxMap S hScard hbase hinv _ => by
        rcases linStepOne_spec hinv hbase (fun i hi => by
            have hle : (insert i S).card ≤ n := (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
            rw [Finset.card_insert_of_notMem hi, hScard] at hle; omega) with
          ⟨⟨ext, hEq, hlen⟩, h1, h2, h3, h4⟩
        exact ⟨⟨ext, hEq, by omega⟩, h1, h2, h3, h4⟩)
      (litBaseTable (numPairs n)) (fun _ => 0) ⟨[], by simp⟩ (litBaseTable_inv (numPairs n))
      (fun S hS _ => by have := (Finset.card_le_univ S).trans (by rw [Fintype.card_fin]); omega)
    rcases hstep with ⟨⟨ext, hextEq, hextLen⟩, hinv, _, hres⟩
    refine ⟨⟨ext, hextEq⟩, hinv, ?_, ?_⟩
    · change (addSubsetLevel _ _ _ _).1.length ≤ _
      rw [hextEq, List.length_append, litBaseTable_length]
      rw [length_subsetsOfCard] at hextLen
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, add_zero,
        mul_one] at hextLen ⊢
      omega
    · intro S hS
      have hle : S.card ≤ n := (Finset.card_le_univ S).trans (by rw [Fintype.card_fin])
      exact hres S (mem_subsetsOfCard.2 (by omega))
  | succ m ih =>
    rcases ih (by omega) with ⟨hbase, hinv, hlen, hprev⟩
    set st := linBuildLevels n m
    set s := n - (m + 1)
    have hstep := addSubsetLevel_spec (litBaseTable (numPairs n)) s n (1 + (m + 1)) linOnComplement
      linAllowedVars (linStepOne n) (subsetsOfCard n s) (nodup_subsetsOfCard n s)
      (fun S hS => mem_subsetsOfCard.1 hS)
      (fun nodes idxMap S hScard hbaseS hinvS hgtS => by
        rcases linStepOne_spec hinvS hbaseS (fun i hi => by
            have hcardI : (insert i S).card = s + 1 := by rw [Finset.card_insert_of_notMem hi, hScard]
            have hle : (insert i S).card ≤ n := (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
            exact hgtS (insert i S) (by omega) hle) with
          ⟨⟨ext, hEq, hlenE⟩, h1, h2, h3, h4⟩
        exact ⟨⟨ext, hEq, by omega⟩, h1, h2, h3, h4⟩)
      st.1 st.2 hbase hinv (fun T hT _ => hprev T (by omega))
    rcases hstep with ⟨⟨ext, hextEq, hextLen⟩, hinv', hpresGt, hresNew⟩
    rcases hbase with ⟨ext0, hst1Eq⟩
    refine ⟨⟨ext0 ++ ext, by change (addSubsetLevel _ _ _ _).1 = _; rw [hextEq, hst1Eq, List.append_assoc]⟩,
      hinv', ?_, ?_⟩
    · change (addSubsetLevel _ _ _ _).1.length ≤ _
      rw [hextEq, List.length_append, Finset.sum_range_succ]
      rw [length_subsetsOfCard] at hextLen
      dsimp only [s] at hextLen
      omega
    · intro S hS
      by_cases hEq : S.card = s
      · exact hresNew S (mem_subsetsOfCard.2 hEq)
      · have hgt : s < S.card := by omega
        have hpres := hpresGt S hgt
        have hp := hprev S (by omega)
        change (addSubsetLevel _ _ _ _).2 S < (addSubsetLevel _ _ _ _).1.length ∧
          (∀ x, evalAt (addSubsetLevel _ _ _ _).1 x ((addSubsetLevel _ _ _ _).2 S) = true ↔ _) ∧
          varsAt (addSubsetLevel _ _ _ _).1 ((addSubsetLevel _ _ _ _).2 S) ⊆ _
        rw [hpres, hextEq]
        exact ⟨by rw [List.length_append]; omega,
          fun x => by rw [evalAt_append_prefix st.1 ext x _ hp.1]; exact hp.2.1 x,
          by rw [varsAt_append_prefix st.1 ext _ hp.1]; exact hp.2.2⟩

/-- **`Proposition 6` (`DeHaan18`, Explicit `≤ (n + 1) * 2^n` `DM02.IsDNNF` Upper Bound):**
for every `n : Nat`, `linRelDNNF n` is a well-formed decomposable `DM02.IsDNNF` circuit computing
`linRel n` identically on all inputs, with vertex count `(linRelDNNF n).size ≤ (n + 1) * 2^n`. -/
theorem deHaan18_dnnf_linRel_ub (n : Nat) :
    IsDNNF (linRelDNNF n) ∧
    (∀ x : Fin (numPairs n) → Bool, evalNNF (linRelDNNF n) x = linRel n x) ∧
    (linRelDNNF n).size ≤ (n + 1) * 2 ^ n := by
  rcases linBuildLevels_spec n n (Nat.le_refl n) with ⟨_, hinv, hlen, hall⟩
  have h0 := hall ∅ (by simp)
  have hwf : WellFormed (linRelDNNF n) := ⟨h0.1, hinv.wf⟩
  have hdec : IsDecomposable (linRelDNNF n) := hinv.dec
  have hev : ∀ x, evalNNF (linRelDNNF n) x = linRel n x := by
    intro x
    apply Bool.eq_iff_iff.2
    rw [linRel_eq_true_iff]
    change evalAt (linBuildLevels n n).1 x ((linBuildLevels n n).2 ∅) = true ↔ _
    rw [h0.2.1 x]
    unfold linOnComplement
    simp
  have hsz : (linRelDNNF n).size ≤ (n + 1) * 2 ^ n := by
    change (linBuildLevels n n).1.length ≤ (n + 1) * 2 ^ n
    have hsum1 : ∑ t ∈ Finset.range (n + 1), n.choose (n - t) * (1 + t) =
        2 ^ n + ∑ t ∈ Finset.range (n + 1), (n - t) * n.choose t := by
      have hrew : ∑ t ∈ Finset.range (n + 1), n.choose (n - t) * (1 + t) =
          (∑ t ∈ Finset.range (n + 1), n.choose t) +
          (∑ t ∈ Finset.range (n + 1), t * n.choose t) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htle : t ≤ n := by have := Finset.mem_range.1 ht; omega
        rw [Nat.choose_symm htle]; ring
      have hrefl : ∑ t ∈ Finset.range (n + 1), (n - t) * n.choose t =
          ∑ t ∈ Finset.range (n + 1), t * n.choose t := by
        rw [← Finset.sum_range_reflect (fun t => t * n.choose t) (n + 1)]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htle : t ≤ n := by have := Finset.mem_range.1 ht; omega
        have hsub : n + 1 - 1 - t = n - t := by omega
        rw [hsub, Nat.choose_symm htle]
      rw [hrew, Nat.sum_range_choose, hrefl]
    have h2sum := two_mul_sum_sub_choose n
    have h2np := two_mul_numPairs n
    have h2pred := two_mul_pred_le_two_pow n
    have hmulPred : 2 * (n * (n - 1)) ≤ n * 2 ^ n := by
      calc 2 * (n * (n - 1)) = n * (2 * (n - 1)) := by ring
        _ ≤ n * 2 ^ n := Nat.mul_le_mul_left n h2pred
    have hlen' : (linBuildLevels n n).1.length ≤
        2 * numPairs n + (2 ^ n + ∑ t ∈ Finset.range (n + 1), (n - t) * n.choose t) := by
      rwa [hsum1] at hlen
    nlinarith
  exact ⟨⟨hwf, hdec⟩, hev, hsz⟩

/-! ## Section 5: `Definition 7` & `Proposition 8` (`lin-top_{n,k}` & `n^{O(k)}` `DNNF` UB) -/

/-- Number of ordered distinct pairs `n * (n - 1)` in an `n`-element set. -/
def numOrdPairs (n : Nat) : Nat :=
  n * (n - 1)

/-- Canonical index for an ordered distinct pair `(i, j)` (`i ≠ j`) in `Fin (numOrdPairs n)`. -/
def ordPairIdx {n : Nat} (i j : Fin n) (h : i ≠ j) : Fin (numOrdPairs n) :=
  ⟨i.val * (n - 1) + (if j.val < i.val then j.val else j.val - 1), by
    have hne : i.val ≠ j.val := Fin.val_ne_of_ne h
    have hn2 : 2 ≤ n := by omega
    have hoff : (if j.val < i.val then j.val else j.val - 1) < n - 1 := by
      split_ifs <;> omega
    have h1 : i.val * (n - 1) + (n - 1) ≤ n * (n - 1) := by
      have : (i.val + 1) * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ i.isLt
      linarith
    unfold numOrdPairs; omega⟩

/-- Computable inverse decoding `idx : Fin (numOrdPairs n)` back to an ordered pair `i ≠ j`. -/
def unordPairIdx (n : Nat) (idx : Fin (numOrdPairs n)) : {p : Fin n × Fin n // p.1 ≠ p.2} :=
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have h0 : numOrdPairs n = 0 := by
      unfold numOrdPairs
      cases n with
      | zero => rfl
      | succ m => cases m <;> simp at hlt ⊢
    exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq idx.isLt h0)
  have hmPos : 0 < n - 1 := by omega
  let q := idx.val / (n - 1)
  let r := idx.val % (n - 1)
  have hqLt : q < n := by
    have hlt := idx.isLt; unfold numOrdPairs at hlt
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hrLt : r < n - 1 := Nat.mod_lt _ hmPos
  let jv := if r < q then r else r + 1
  have hjLt : jv < n := by dsimp [jv]; split_ifs <;> omega
  ⟨(⟨q, hqLt⟩, ⟨jv, hjLt⟩), fun hEq => by
    have hv : q = jv := congrArg Fin.val hEq
    dsimp [jv] at hv; split_ifs at hv <;> omega⟩

/-- Left inverse: `unordPairIdx` recovers `(i, j)` from `ordPairIdx i j h`. -/
theorem unordPairIdx_ordPairIdx {n : Nat} (i j : Fin n) (h : i ≠ j) :
    (unordPairIdx n (ordPairIdx i j h)).1 = (i, j) := by
  have hne : i.val ≠ j.val := Fin.val_ne_of_ne h
  have hn2 : 2 ≤ n := by omega
  have hmPos : 0 < n - 1 := by omega
  set off := if j.val < i.val then j.val else j.val - 1
  have hoff : off < n - 1 := by dsimp [off]; split_ifs <;> omega
  have hdiv : (i.val * (n - 1) + off) / (n - 1) = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hmPos, Nat.div_eq_of_lt hoff, zero_add]
  have hmod : (i.val * (n - 1) + off) % (n - 1) = off := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]
  apply Prod.ext <;> apply Fin.ext
  · change (i.val * (n - 1) + off) / (n - 1) = i.val; exact hdiv
  · change (if (i.val * (n - 1) + off) % (n - 1) < (i.val * (n - 1) + off) / (n - 1) then
      (i.val * (n - 1) + off) % (n - 1) else (i.val * (n - 1) + off) % (n - 1) + 1) = j.val
    rw [hdiv, hmod]
    dsimp [off]; split_ifs <;> omega

/-- Injectivity of `ordPairIdx`. -/
theorem ordPairIdx_inj {n : Nat} {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂)
    (hEq : ordPairIdx i₁ j₁ h₁ = ordPairIdx i₂ j₂ h₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h := congrArg (fun k => (unordPairIdx n k).1) hEq
  rw [unordPairIdx_ordPairIdx i₁ j₁ h₁, unordPairIdx_ordPairIdx i₂ j₂ h₂] at h
  exact Prod.mk.inj h

/-- **Erratum Receipt (`Definition 7` vs. `Proposition 8` Orientation Clash):**
over the unordered-pair variable set `{x_{i,j} | i < j}` where `x_{j,i} := ¬x_{i,j}`, the
`Definition 7` / `Proposition 8` condition `x_{i,j} = 0 ∧ x_{j,i} = 0` for non-top candidates
`i, j ∉ K` (`i ≠ j`) is identically unsatisfiable whenever `n - k ≥ 2` (`∃ i ≠ j`), proving that
`lin-top_{n,k}` requires distinct ordered-pair variables `{x_{i,j} | i ≠ j}`. -/
theorem linTop_orientation_clash_witness {n : Nat} (i j : Fin n) (h : i ≠ j)
    (x : Fin (numPairs n) → Bool) :
    ¬(evalOriented x i j h = false ∧ evalOriented x j i h.symm = false) := by
  rintro ⟨h1, h2⟩
  rw [evalOriented_symm x i j h, h1] at h2
  cases h2

/-- Semantic specification of `lin-top_{n,k}` restricted to complement `Fin n \ S` with `r` top
positions remaining: there exists a `Nodup` list `seq` of `r` elements outside `S` such that on all
distinct `a, b ∉ S`, `x(a, b) = true` iff `a ∈ seq` and either `b ∉ seq` or `a` precedes `b` in
`seq`. -/
def linTopOnComp {n : Nat} (S : Finset (Fin n)) (r : Nat) (x : Fin (numOrdPairs n) → Bool) : Prop :=
  ∃ seq : List (Fin n),
    seq.length = r ∧
    seq.Nodup ∧
    (∀ v ∈ seq, v ∉ S) ∧
    ∀ (a b : Fin n), a ∉ S → b ∉ S → (hab : a ≠ b) →
      (x (ordPairIdx a b hab) = true ↔ a ∈ seq ∧ (b ∉ seq ∨ seq.idxOf a < seq.idxOf b))

/-- **`Definition 7` (`DeHaan18` — `lin-top_{n,k}`):** Boolean predicate over ordered distinct pairs
`Fin (numOrdPairs n)` capturing top-`k` linear orders (computable via `linTopDNNF` below, or
characterised directly by `linTopOnComp ∅ k`). -/
def linTopProp (n k : Nat) (x : Fin (numOrdPairs n) → Bool) : Prop :=
  linTopOnComp (∅ : Finset (Fin n)) k x

/-- **`Definition 7` Exact Equivalence:** `linTopProp n k x` holds iff there exist a `k`-element
subset `K ⊆ Fin n` and an irreflexive, transitive, total strict linear order `r` on `K` matching
all five cases of `Definition 7` on every ordered distinct pair `(i, j)`. -/
theorem linTop_iff_def7 (n k : Nat) (x : Fin (numOrdPairs n) → Bool) :
    linTopProp n k x ↔
      ∃ K : Finset (Fin n), K.card = k ∧
        ∃ r : Fin n → Fin n → Prop,
          (∀ a ∈ K, ¬r a a) ∧
          (∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, r a b → r b c → r a c) ∧
          (∀ a ∈ K, ∀ b ∈ K, a ≠ b → r a b ∨ r b a) ∧
          ∀ (i j : Fin n) (hij : i ≠ j),
            (x (ordPairIdx i j hij) = true ↔ (i ∈ K ∧ j ∈ K ∧ r i j) ∨ (i ∈ K ∧ j ∉ K)) := by
  constructor
  · rintro ⟨seq, hlen, hnd, _, hmatch⟩
    refine ⟨seq.toFinset, by rw [List.toFinset_card_of_nodup hnd, hlen],
      fun a b => seq.idxOf a < seq.idxOf b, fun a _ => Nat.lt_irrefl _,
      fun a _ b _ c _ => Nat.lt_trans, ?_, ?_⟩
    · intro a ha b hb hab
      have hne : seq.idxOf a ≠ seq.idxOf b := by
        intro hEq
        have ha' : a ∈ seq := List.mem_toFinset.1 ha
        have hb' : b ∈ seq := List.mem_toFinset.1 hb
        have h1 : seq[seq.idxOf a]'(List.idxOf_lt_length_of_mem ha') = a := List.getElem_idxOf _
        have h2 : seq[seq.idxOf b]'(List.idxOf_lt_length_of_mem hb') = b := List.getElem_idxOf _
        apply hab
        rw [← h1, ← h2]; congr 1
      omega
    · intro i j hij
      rw [hmatch i j (by simp) (by simp) hij]
      simp only [List.mem_toFinset]
      tauto
  · rintro ⟨K, hKcard, r, hirr, htrans, htot, hmatch⟩
    have hasym : ∀ a ∈ K, ∀ b ∈ K, r a b → ¬r b a :=
      fun a ha b hb hab hba => hirr a ha (htrans a ha b hb a ha hab hba)
    have hbuild : ∀ (T : Finset (Fin n)), T ⊆ K →
        ∃ seq : List (Fin n),
          seq.length = T.card ∧
          seq.Nodup ∧
          (∀ v, v ∈ seq ↔ v ∈ T) ∧
          ∀ a ∈ T, ∀ b ∈ T, seq.idxOf a < seq.idxOf b ↔ r a b := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
        intro hTK
        by_cases hTe : T.Nonempty
        · have hminEx : ∃ m ∈ T, ∀ b ∈ T, m ≠ b → r m b := by
            clear ih
            induction T using Finset.induction with
            | empty => exact absurd hTe (by simp)
            | @insert a S haS ihS =>
              by_cases hSe : S.Nonempty
              · rcases ihS ((Finset.subset_insert a S).trans hTK) hSe with ⟨m, hmS, hmMin⟩
                have haK : a ∈ K := hTK (Finset.mem_insert_self a S)
                have hmK : m ∈ K := hTK (Finset.mem_insert_of_mem hmS)
                have ham : a ≠ m := fun h => haS (h ▸ hmS)
                rcases htot a haK m hmK ham with hram | hrma
                · refine ⟨a, Finset.mem_insert_self a S, fun b hb hab => ?_⟩
                  rcases Finset.mem_insert.1 hb with rfl | hbS
                  · exact absurd rfl hab
                  · by_cases hmb : m = b
                    · subst hmb; exact hram
                    · exact htrans a haK m hmK b (hTK (Finset.mem_insert_of_mem hbS)) hram
                        (hmMin b hbS hmb)
                · refine ⟨m, Finset.mem_insert_of_mem hmS, fun b hb hmb => ?_⟩
                  rcases Finset.mem_insert.1 hb with rfl | hbS
                  · exact hrma
                  · exact hmMin b hbS hmb
              · have hSe' : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hSe
                subst hSe'
                exact ⟨a, Finset.mem_insert_self a ∅, fun b hb hab => by simp at hb; exact absurd hb.symm hab⟩
          rcases hminEx with ⟨m, hmT, hmMin⟩
          have hss : T.erase m ⊂ T := Finset.erase_ssubset hmT
          rcases ih (T.erase m) hss ((Finset.erase_subset m T).trans hTK) with
            ⟨tl, htlLen, htlNd, htlMem, htlOrd⟩
          have hmNotTl : m ∉ tl := fun h => (Finset.mem_erase.1 ((htlMem m).1 h)).1 rfl
          refine ⟨m :: tl, ?_, List.nodup_cons.2 ⟨hmNotTl, htlNd⟩, ?_, ?_⟩
          · rw [List.length_cons, htlLen, Finset.card_erase_of_mem hmT]
            have hpos : 0 < T.card := Finset.card_pos.2 hTe
            omega
          · intro v
            simp only [List.mem_cons, htlMem v, Finset.mem_erase]
            by_cases hvm : v = m
            · subst hvm; simp [hmT]
            · simp [hvm]
          · intro a ha b hb
            by_cases ham : a = m
            · subst ham
              by_cases hbm : b = a
              · subst hbm
                exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (hirr b (hTK hb))⟩
              · have hbTl : b ∈ tl := (htlMem b).2 (Finset.mem_erase.2 ⟨hbm, hb⟩)
                have hidxM : (a :: tl).idxOf a = 0 := List.idxOf_cons_self
                have hidxB : (a :: tl).idxOf b = tl.idxOf b + 1 := List.idxOf_cons_ne tl (Ne.symm hbm)
                rw [hidxM, hidxB]
                exact ⟨fun _ => hmMin b hb (Ne.symm hbm), fun _ => Nat.zero_lt_succ _⟩
            · by_cases hbm : b = m
              · subst hbm
                have hidxB : (b :: tl).idxOf b = 0 := List.idxOf_cons_self
                have hidxA : (b :: tl).idxOf a = tl.idxOf a + 1 := List.idxOf_cons_ne tl (Ne.symm ham)
                rw [hidxA, hidxB]
                exact ⟨fun h => by omega, fun hr => absurd hr (hasym b (hTK hb) a (hTK ha) (hmMin a ha (Ne.symm ham)))⟩
              · have hidxA : (m :: tl).idxOf a = tl.idxOf a + 1 := List.idxOf_cons_ne tl (Ne.symm ham)
                have hidxB : (m :: tl).idxOf b = tl.idxOf b + 1 := List.idxOf_cons_ne tl (Ne.symm hbm)
                rw [hidxA, hidxB, Nat.add_lt_add_iff_right]
                exact htlOrd a (Finset.mem_erase.2 ⟨ham, ha⟩) b (Finset.mem_erase.2 ⟨hbm, hb⟩)
        · have hTe' : T = ∅ := Finset.not_nonempty_iff_eq_empty.1 hTe
          subst hTe'
          exact ⟨[], rfl, List.nodup_nil, fun v => by simp, fun a ha => by simp at ha⟩
    rcases hbuild K (Finset.Subset.refl K) with ⟨seq, hlen, hnd, hmem, hord⟩
    refine ⟨seq, hlen.trans hKcard, hnd, fun _ _ => by simp, fun a b _ _ hab => ?_⟩
    rw [hmatch a b hab]
    by_cases ha : a ∈ K <;> by_cases hb : b ∈ K
    · simp only [ha, hb, hmem, true_and, not_true_eq_false, false_or, and_false, or_false]
      exact (hord a ha b hb).symm
    · simp [ha, hb, hmem]
    · simp [ha, hb, hmem]
    · simp [ha, hb, hmem]

/-- Allowed variable set for node `C_S` in `Proposition 8`: ordered distinct pairs with both
endpoints outside `S`. -/
def linTopAllowedVars {n : Nat} (S : Finset (Fin n)) : Finset (Fin (numOrdPairs n)) :=
  Finset.univ.filter fun e => (unordPairIdx n e).1.1 ∉ S ∧ (unordPairIdx n e).1.2 ∉ S

/-- Base-level (`|S| = k`) node builder for `Proposition 8`: conjunction of `¬x_{a,b}` over all
ordered distinct pairs `(a, b)` in `Fin n \ S`. -/
def linTopBaseStep (n : Nat) (nodes : List (NNFNode (numOrdPairs n)))
    (_idxMap : Finset (Fin n) → Nat) (S : Finset (Fin n)) :
    List (NNFNode (numOrdPairs n)) × Nat :=
  let rem := (List.finRange n).filter fun i => decide (i ∉ S)
  let negLits : List Nat :=
    rem.flatMap fun a =>
      (rem.filter fun b => decide (b ≠ a)).map fun b =>
        if h : a ≠ b then litIdx (ordPairIdx a b h, false) else 0
  (nodes ++ [.andNode negLits], nodes.length)

/-- Single branch conjunction node `C_{i, S}` for `Proposition 8`. -/
private def linTopBranchNode (n : Nat) (idxMap : Finset (Fin n) → Nat) (S : Finset (Fin n))
    (rem : List (Fin n)) (i : Fin n) : NNFNode (numOrdPairs n) :=
  let others := rem.filter fun j => decide (j ≠ i)
  let posLits : List Nat :=
    others.map fun j => if h : i ≠ j then litIdx (ordPairIdx i j h, true) else 0
  let negLits : List Nat :=
    others.map fun j => if h : j ≠ i then litIdx (ordPairIdx j i h, false) else 0
  .andNode (posLits ++ negLits ++ [idxMap (insert i S)])

/-- Appends one `C_{i, S}` branch node and records its index. -/
private def linTopStepBranch (n : Nat) (idxMap : Finset (Fin n) → Nat) (S : Finset (Fin n))
    (rem : List (Fin n)) (st : List (NNFNode (numOrdPairs n)) × List Nat) (i : Fin n) :
    List (NNFNode (numOrdPairs n)) × List Nat :=
  (st.1 ++ [linTopBranchNode n idxMap S rem i], st.2 ++ [st.1.length])

/-- Inductive-level (`|S| < k`) node builder for `Proposition 8`: creates `C_{i, S}` for each
`i ∉ S` and `C_S = ⋁_{i ∉ S} C_{i, S}`. -/
def linTopIndStep (n : Nat) (nodes : List (NNFNode (numOrdPairs n)))
    (idxMap : Finset (Fin n) → Nat) (S : Finset (Fin n)) :
    List (NNFNode (numOrdPairs n)) × Nat :=
  let rem := (List.finRange n).filter fun i => decide (i ∉ S)
  let p := rem.foldl (linTopStepBranch n idxMap S rem) (nodes, [])
  (p.1 ++ [.orNode p.2], p.1.length)

/-- Builds the `Proposition 8` `DNNF` table from level `k` down to `k - rem`. -/
def linTopBuildLevels (n k : Nat) : Nat →
    List (NNFNode (numOrdPairs n)) × (Finset (Fin n) → Nat)
  | 0 => addSubsetLevel (linTopBaseStep n) (litBaseTable (numOrdPairs n)) (fun _ => 0)
      (subsetsOfCard n k)
  | rem + 1 =>
    let st := linTopBuildLevels n k rem
    addSubsetLevel (linTopIndStep n) st.1 st.2 (subsetsOfCard n (k - (rem + 1)))

/-- **`Proposition 8` (`DeHaan18`):** explicit, computable `n^{O(k)}` `DM02.IsDNNF` circuit
expressing `lin-top_{n,k}` over ordered distinct pairs `Fin (numOrdPairs n)`. -/
def linTopDNNF (n k : Nat) : NNF (numOrdPairs n) :=
  let st := linTopBuildLevels n k k
  ⟨st.1, st.2 ∅⟩

/-- Computable Boolean function `linTop n k` defined via `linTopDNNF n k` (proved equivalent to
`Definition 7`'s `linTopProp n k` below). -/
def linTop (n k : Nat) (x : Fin (numOrdPairs n) → Bool) : Bool :=
  evalNNF (linTopDNNF n k) x

/-- Elementary binomial upper bound `n.choose s ≤ n ^ s` for all `n, s : Nat`. -/
theorem choose_le_pow_self (n s : Nat) : n.choose s ≤ n ^ s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | zero => simp
    | succ r => simp
  | succ m ih =>
    cases s with
    | zero => simp
    | succ r =>
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
      have h1 := ih r
      have h2 := ih (r + 1)
      have hmono : m ^ r ≤ (m + 1) ^ r := Nat.pow_le_pow_left (by omega) r
      have h1' : m.choose r ≤ (m + 1) ^ r := h1.trans hmono
      have hpow : (m + 1) ^ (r + 1) = (m + 1) ^ r * m + (m + 1) ^ r := by ring
      have h2' : m ^ (r + 1) ≤ (m + 1) ^ r * m := by
        calc m ^ (r + 1) = m ^ r * m := by ring
          _ ≤ (m + 1) ^ r * m := Nat.mul_le_mul_right m hmono
      omega

/-- Specification of `linTopBaseStep n` on a `k`-element subset `S`. -/
private theorem linTopBaseStep_spec {n : Nat} {nodes : List (NNFNode (numOrdPairs n))}
    {idxMap : Finset (Fin n) → Nat} {S : Finset (Fin n)}
    (hinv : DNNFTableInv nodes)
    (hbase : ∃ ext0, nodes = litBaseTable (numOrdPairs n) ++ ext0) :
    let p := linTopBaseStep n nodes idxMap S
    (∃ ext, p.1 = nodes ++ ext ∧ ext.length = 1) ∧
    DNNFTableInv p.1 ∧
    p.2 < p.1.length ∧
    (∀ x, evalAt p.1 x p.2 = true ↔ linTopOnComp S 0 x) ∧
    varsAt p.1 p.2 ⊆ linTopAllowedVars S := by
  let rem := (List.finRange n).filter fun i => decide (i ∉ S)
  have hremMem : ∀ i : Fin n, i ∈ rem ↔ i ∉ S := fun i => by simp [rem]
  have hremNd : rem.Nodup := (List.nodup_finRange n).filter _
  let pairs : List (Fin n × Fin n) :=
    rem.flatMap fun a => (rem.filter fun b => decide (b ≠ a)).map fun b => (a, b)
  have hpairsNd : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (hremNd.filter _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    exact hremNd.imp fun {a₁ a₂} hne p hp1 hp2 => by
      rcases List.mem_map.1 hp1 with ⟨_, _, rfl⟩
      rcases List.mem_map.1 hp2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have hpairsMem : ∀ a b : Fin n, (a, b) ∈ pairs ↔ a ∉ S ∧ b ∉ S ∧ a ≠ b := by
    intro a b
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, hremMem, decide_eq_true_eq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨a', ha', b', ⟨hb', hba⟩, rfl, rfl⟩; exact ⟨ha', hb', hba.symm⟩
    · rintro ⟨ha, hb, hab⟩; exact ⟨a, ha, b, ⟨hb, hab.symm⟩, rfl, rfl⟩
  let negLits : List Nat :=
    pairs.map fun ab => if h : ab.1 ≠ ab.2 then litIdx (ordPairIdx ab.1 ab.2 h, false) else 0
  have hnegEq : (rem.flatMap fun a =>
      (rem.filter fun b => decide (b ≠ a)).map fun b =>
        if h : a ≠ b then litIdx (ordPairIdx a b h, false) else 0) = negLits := by
    simp only [negLits, pairs, List.map_flatMap, List.map_map]; rfl
  have hlitIn : ∀ (l : Lit (numOrdPairs n)),
      litIdx l < nodes.length ∧
      (∀ x, evalAt nodes x (litIdx l) = evalLit l x) ∧
      varsAt nodes (litIdx l) = {l.1} := by
    intro l
    rcases hbase with ⟨ext0, rfl⟩
    rcases litIdx_spec l with ⟨hlt, _, hev, hvars⟩
    exact ⟨by rw [List.length_append]; omega,
      fun x => by rw [evalAt_append_prefix _ ext0 x _ hlt, hev x],
      by rw [varsAt_append_prefix _ ext0 _ hlt, hvars]⟩
  have hchild : ∀ c ∈ negLits, c < nodes.length := by
    intro c hc
    rcases List.mem_map.1 hc with ⟨⟨a, b⟩, hab, rfl⟩
    have hne := ((hpairsMem a b).1 hab).2.2
    dsimp only; rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact (hlitIn _).1
  have hdecNew : ∀ ks, (NNFNode.andNode negLits : NNFNode (numOrdPairs n)) = .andNode ks →
      ∀ p q : Fin ks.length, p.val < q.val → Disjoint (varsAt nodes ks[p]) (varsAt nodes ks[q]) := by
    intro ks hks p q hpq
    injection hks with hks'; subst hks'
    have hpP : p.val < pairs.length := by simpa [negLits] using p.isLt
    have hqP : q.val < pairs.length := by simpa [negLits] using q.isLt
    have hpNe : (pairs[p.val]'hpP).1 ≠ (pairs[p.val]'hpP).2 :=
      ((hpairsMem _ _).1 (List.getElem_mem hpP)).2.2
    have hqNe : (pairs[q.val]'hqP).1 ≠ (pairs[q.val]'hqP).2 :=
      ((hpairsMem _ _).1 (List.getElem_mem hqP)).2.2
    have hvp : varsAt nodes negLits[p] = {ordPairIdx _ _ hpNe} := by
      change varsAt nodes (negLits[p.val]'p.isLt) = _
      simp only [negLits, List.getElem_map]; rw [dite_eq_left_of_eq_true (eq_true hpNe)]
      exact (hlitIn _).2.2
    have hvq : varsAt nodes negLits[q] = {ordPairIdx _ _ hqNe} := by
      change varsAt nodes (negLits[q.val]'q.isLt) = _
      simp only [negLits, List.getElem_map]; rw [dite_eq_left_of_eq_true (eq_true hqNe)]
      exact (hlitIn _).2.2
    rw [hvp, hvq, Finset.disjoint_singleton]
    intro hEq
    rcases ordPairIdx_inj hpNe hqNe hEq with ⟨h1, h2⟩
    have hpairEq : pairs[p.val]'hpP = pairs[q.val]'hqP := Prod.ext h1 h2
    have := (List.Nodup.getElem_inj_iff hpairsNd).1 hpairEq
    omega
  have hinv' : DNNFTableInv (nodes ++ [.andNode negLits]) :=
    hinv.push (.andNode negLits) hchild hdecNew
  have hget : (nodes ++ [.andNode negLits])[nodes.length]? = some (.andNode negLits) := by simp
  unfold linTopBaseStep
  dsimp only
  rw [hnegEq]
  refine ⟨⟨[.andNode negLits], rfl, rfl⟩, hinv', by simp, ?_, ?_⟩
  · intro x
    rw [evalAt_andNode hget hchild, List.all_eq_true]
    constructor
    · intro hall
      refine ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h, fun a b ha hb hab => ?_⟩
      simp only [List.not_mem_nil, false_and, iff_false]
      have hcMem : litIdx (ordPairIdx a b hab, false) ∈ negLits :=
        List.mem_map.2 ⟨(a, b), (hpairsMem a b).2 ⟨ha, hb, hab⟩,
          by dsimp only; rw [dite_eq_left_of_eq_true (eq_true hab)]⟩
      have h1 := hall _ hcMem
      rw [evalAt_append_prefix nodes _ x _ (hlitIn _).1, (hlitIn _).2.1 x] at h1
      simpa [evalLit] using h1
    · rintro ⟨seq, hlen0, _, _, hmatch⟩ c hc
      have hseqNil : seq = [] := List.eq_nil_of_length_eq_zero hlen0
      subst hseqNil
      rcases List.mem_map.1 hc with ⟨⟨a, b⟩, hab, rfl⟩
      rcases (hpairsMem a b).1 hab with ⟨ha, hb, hne⟩
      dsimp only; rw [dite_eq_left_of_eq_true (eq_true hne)]
      rw [evalAt_append_prefix nodes _ x _ (hlitIn _).1, (hlitIn _).2.1 x]
      have hfalse : x (ordPairIdx a b hne) ≠ true := by
        intro ht; have := (hmatch a b ha hb hne).1 ht; simp at this
      have hbf : x (ordPairIdx a b hne) = false := Bool.eq_false_iff.2 hfalse
      simp [evalLit, hbf]
  · rw [varsAt_andNode hget hchild]
    intro e he
    rw [mem_unionFinsets] at he
    rcases he with ⟨c, hc, hec⟩
    rw [varsAt_append_prefix nodes _ c (hchild c hc)] at hec
    rcases List.mem_map.1 hc with ⟨⟨a, b⟩, hab, rfl⟩
    rcases (hpairsMem a b).1 hab with ⟨ha, hb, hne⟩
    dsimp only at hec; rw [dite_eq_left_of_eq_true (eq_true hne)] at hec
    rw [(hlitIn _).2.2, Finset.mem_singleton] at hec
    subst hec
    simp only [linTopAllowedVars, Finset.mem_filter, Finset.mem_univ, true_and,
      unordPairIdx_ordPairIdx]
    exact ⟨ha, hb⟩

/-- Single-branch specification for `linTopBranchNode`: appending `C_{i, S}` preserves
`DNNFTableInv`, restricts variables to `linTopAllowedVars S`, and enforces `i` dominating
`Fin n \ S` together with `linTopOnComp (insert i S) r`. -/
private theorem linTopBranchNode_spec {n r : Nat} {acc : List (NNFNode (numOrdPairs n))}
    {idxMap : Finset (Fin n) → Nat} {S : Finset (Fin n)} {rem : List (Fin n)} {i : Fin n}
    (hremMem : ∀ j : Fin n, j ∈ rem ↔ j ∉ S) (hremNd : rem.Nodup) (hiNotS : i ∉ S)
    (hinvA : DNNFTableInv acc)
    (hlitAcc : ∀ l : Lit (numOrdPairs n),
      litIdx l < acc.length ∧
      (∀ x, evalAt acc x (litIdx l) = evalLit l x) ∧
      varsAt acc (litIdx l) = {l.1})
    (hsubAcc : idxMap (insert i S) < acc.length ∧
      (∀ x, evalAt acc x (idxMap (insert i S)) = true ↔ linTopOnComp (insert i S) r x) ∧
      varsAt acc (idxMap (insert i S)) ⊆ linTopAllowedVars (insert i S)) :
    let nd := linTopBranchNode n idxMap S rem i
    let acc1 := acc ++ [nd]
    DNNFTableInv acc1 ∧
    varsAt acc1 acc.length ⊆ linTopAllowedVars S ∧
    (∀ x, evalAt acc1 x acc.length = true ↔
      (∀ j : Fin n, j ∉ S → (hij : i ≠ j) →
        x (ordPairIdx i j hij) = true ∧ x (ordPairIdx j i hij.symm) = false) ∧
      linTopOnComp (insert i S) r x) := by
  set others := rem.filter fun j => decide (j ≠ i)
  have hothNd : others.Nodup := hremNd.filter _
  let posLits : List Nat :=
    others.map fun j => if h : i ≠ j then litIdx (ordPairIdx i j h, true) else 0
  let negLits : List Nat :=
    others.map fun j => if h : j ≠ i then litIdx (ordPairIdx j i h, false) else 0
  let subIdx := idxMap (insert i S)
  let ks := posLits ++ negLits ++ [subIdx]
  have hndEq : linTopBranchNode n idxMap S rem i = .andNode ks := rfl
  have hksLt : ∀ c ∈ ks, c < acc.length := by
    intro c hc
    simp only [ks, List.mem_append, List.mem_singleton] at hc
    rcases hc with (hcP | hcN) | rfl
    · rcases List.mem_map.1 hcP with ⟨j, hj, rfl⟩
      have hji : j ≠ i := by simpa using (List.mem_filter.1 hj).2
      rw [dite_eq_left_of_eq_true (eq_true hji.symm)]; exact (hlitAcc _).1
    · rcases List.mem_map.1 hcN with ⟨j, hj, rfl⟩
      have hji : j ≠ i := by simpa using (List.mem_filter.1 hj).2
      rw [dite_eq_left_of_eq_true (eq_true hji)]; exact (hlitAcc _).1
    · exact hsubAcc.1
  have hdecNew : ∀ l, linTopBranchNode n idxMap S rem i = .andNode l →
      ∀ p q : Fin l.length, p.val < q.val → Disjoint (varsAt acc l[p]) (varsAt acc l[q]) := by
    intro l hl p q hpq
    rw [hndEq] at hl; injection hl with hl'; subst hl'
    change Disjoint (varsAt acc (ks[p.val]'p.isLt)) (varsAt acc (ks[q.val]'q.isLt))
    have hplen : posLits.length = others.length := List.length_map ..
    have hnlen : negLits.length = others.length := List.length_map ..
    have hksLen : ks.length = others.length + others.length + 1 := by
      simp [ks, hplen, hnlen, Nat.add_assoc]
    have hgetPos : ∀ (t : Nat) (ht : t < others.length),
        ∃ hne : i ≠ others[t]'ht,
          varsAt acc (ks[t]'(by omega)) = {ordPairIdx i (others[t]'ht) hne} := by
      intro t ht
      have hji : others[t]'ht ≠ i := by simpa using (List.mem_filter.1 (List.getElem_mem ht)).2
      have hEq : ks[t]'(by omega) = litIdx (ordPairIdx i (others[t]'ht) hji.symm, true) := by
        have ha : ks[t]'(by omega) = (posLits ++ negLits)[t]'(by simp [hplen, hnlen]; omega) :=
          List.getElem_append_left (by simp [hplen, hnlen]; omega)
        have hb : (posLits ++ negLits)[t]'(by simp [hplen, hnlen]; omega) =
            posLits[t]'(by omega) := List.getElem_append_left (by omega)
        rw [ha, hb]; simp only [posLits, List.getElem_map]
        rw [dite_eq_left_of_eq_true (eq_true hji.symm)]
      exact ⟨hji.symm, by rw [hEq]; exact (hlitAcc _).2.2⟩
    have hgetNeg : ∀ (t : Nat) (ht1 : others.length ≤ t) (ht2 : t < others.length + others.length),
        ∃ hne : others[t - others.length]'(by omega) ≠ i,
          varsAt acc (ks[t]'(by omega)) =
            {ordPairIdx (others[t - others.length]'(by omega)) i hne} := by
      intro t ht1 ht2
      have ht' : t - others.length < others.length := by omega
      have hji : others[t - others.length]'ht' ≠ i := by
        simpa using (List.mem_filter.1 (List.getElem_mem ht')).2
      have hEq : ks[t]'(by omega) =
          litIdx (ordPairIdx (others[t - others.length]'ht') i hji, false) := by
        have ha : ks[t]'(by omega) = (posLits ++ negLits)[t]'(by simp [hplen, hnlen]; omega) :=
          List.getElem_append_left (by simp [hplen, hnlen]; omega)
        have hb : (posLits ++ negLits)[t]'(by simp [hplen, hnlen]; omega) =
            negLits[t - posLits.length]'(by omega) := List.getElem_append_right (by omega)
        rw [ha, hb]; simp only [negLits, hplen, List.getElem_map]
        rw [dite_eq_left_of_eq_true (eq_true hji)]
      exact ⟨hji, by rw [hEq]; exact (hlitAcc _).2.2⟩
    have hgetSub : ∀ (t : Nat) (ht : t = others.length + others.length),
        ks[t]'(by omega) = subIdx := fun t ht => by simp [ks, ht, hplen, hnlen]
    by_cases hp1 : p.val < others.length
    · rcases hgetPos p.val hp1 with ⟨hnep, hvp⟩
      rw [hvp, Finset.disjoint_singleton_left]
      by_cases hq1 : q.val < others.length
      · rcases hgetPos q.val hq1 with ⟨hneq, hvq⟩
        rw [hvq, Finset.mem_singleton]; intro hEq
        have := (List.Nodup.getElem_inj_iff hothNd).1 (ordPairIdx_inj hnep hneq hEq).2; omega
      · by_cases hq2 : q.val < others.length + others.length
        · rcases hgetNeg q.val (by omega) hq2 with ⟨hneq, hvq⟩
          rw [hvq, Finset.mem_singleton]; intro hEq
          exact hneq (ordPairIdx_inj hnep hneq hEq).1.symm
        · rw [hgetSub q.val (by omega)]; intro hmem
          have hall := hsubAcc.2.2 hmem
          simp only [linTopAllowedVars, Finset.mem_filter, Finset.mem_univ, true_and,
            unordPairIdx_ordPairIdx, Finset.mem_insert, not_or] at hall
          exact hall.1.1 trivial
    · have hp2 : p.val < others.length + others.length := by omega
      rcases hgetNeg p.val (by omega) hp2 with ⟨hnep, hvp⟩
      rw [hvp, Finset.disjoint_singleton_left]
      by_cases hq2 : q.val < others.length + others.length
      · rcases hgetNeg q.val (by omega) hq2 with ⟨hneq, hvq⟩
        rw [hvq, Finset.mem_singleton]; intro hEq
        have := (List.Nodup.getElem_inj_iff hothNd).1 (ordPairIdx_inj hnep hneq hEq).1; omega
      · rw [hgetSub q.val (by omega)]; intro hmem
        have hall := hsubAcc.2.2 hmem
        simp only [linTopAllowedVars, Finset.mem_filter, Finset.mem_univ, true_and,
          unordPairIdx_ordPairIdx, Finset.mem_insert, not_or] at hall
        exact hall.2.1 trivial
  have hinv1 : DNNFTableInv (acc ++ [linTopBranchNode n idxMap S rem i]) :=
    hinvA.push _ (by rw [hndEq]; exact hksLt) hdecNew
  have hget1 : (acc ++ [linTopBranchNode n idxMap S rem i])[acc.length]? = some (.andNode ks) := by
    simp [hndEq]
  refine ⟨hinv1, ?_, ?_⟩
  · rw [varsAt_andNode hget1 hksLt]
    intro e he
    rw [mem_unionFinsets] at he
    rcases he with ⟨c, hcKs, hec⟩
    rw [varsAt_append_prefix acc _ c (hksLt c hcKs)] at hec
    simp only [ks, List.mem_append, List.mem_singleton] at hcKs
    rcases hcKs with (hcP | hcN) | rfl
    · rcases List.mem_map.1 hcP with ⟨j, hj, rfl⟩
      rcases List.mem_filter.1 hj with ⟨hjRem, hjNe⟩
      have hji : j ≠ i := by simpa using hjNe
      rw [dite_eq_left_of_eq_true (eq_true hji.symm), (hlitAcc _).2.2, Finset.mem_singleton] at hec
      subst hec
      simp only [linTopAllowedVars, Finset.mem_filter, Finset.mem_univ, true_and,
        unordPairIdx_ordPairIdx]
      exact ⟨hiNotS, (hremMem j).1 hjRem⟩
    · rcases List.mem_map.1 hcN with ⟨j, hj, rfl⟩
      rcases List.mem_filter.1 hj with ⟨hjRem, hjNe⟩
      have hji : j ≠ i := by simpa using hjNe
      rw [dite_eq_left_of_eq_true (eq_true hji), (hlitAcc _).2.2, Finset.mem_singleton] at hec
      subst hec
      simp only [linTopAllowedVars, Finset.mem_filter, Finset.mem_univ, true_and,
        unordPairIdx_ordPairIdx]
      exact ⟨(hremMem j).1 hjRem, hiNotS⟩
    · have hm := hsubAcc.2.2 hec
      simp only [linTopAllowedVars, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, not_or] at hm ⊢
      exact ⟨hm.1.2, hm.2.2⟩
  · intro x
    rw [evalAt_andNode hget1 hksLt, List.all_eq_true]
    constructor
    · intro hall
      refine ⟨fun j hjNotS hij => ⟨?_, ?_⟩, ?_⟩
      · have hcMem : litIdx (ordPairIdx i j hij, true) ∈ ks := by
          simp only [ks, List.mem_append]; left; left
          exact List.mem_map.2 ⟨j, List.mem_filter.2 ⟨(hremMem j).2 hjNotS, by simpa using hij.symm⟩,
            by rw [dite_eq_left_of_eq_true (eq_true hij)]⟩
        have h1 := hall _ hcMem
        rw [evalAt_append_prefix acc _ x _ (hlitAcc _).1, (hlitAcc _).2.1 x] at h1
        simpa [evalLit] using h1
      · have hcMem : litIdx (ordPairIdx j i hij.symm, false) ∈ ks := by
          simp only [ks, List.mem_append]; left; right
          exact List.mem_map.2 ⟨j, List.mem_filter.2 ⟨(hremMem j).2 hjNotS, by simpa using hij.symm⟩,
            by rw [dite_eq_left_of_eq_true (eq_true hij.symm)]⟩
        have h1 := hall _ hcMem
        rw [evalAt_append_prefix acc _ x _ (hlitAcc _).1, (hlitAcc _).2.1 x] at h1
        simpa [evalLit] using h1
      · have h2 := hall subIdx (by simp [ks])
        rw [evalAt_append_prefix acc _ x _ hsubAcc.1] at h2
        exact (hsubAcc.2.1 x).1 h2
    · rintro ⟨hdom, hsubLin⟩ c hcKs
      rw [evalAt_append_prefix acc _ x c (hksLt c hcKs)]
      simp only [ks, List.mem_append, List.mem_singleton] at hcKs
      rcases hcKs with (hcP | hcN) | rfl
      · rcases List.mem_map.1 hcP with ⟨j, hj, rfl⟩
        rcases List.mem_filter.1 hj with ⟨hjRem, hjNe⟩
        have hji : j ≠ i := by simpa using hjNe
        rw [dite_eq_left_of_eq_true (eq_true hji.symm), (hlitAcc _).2.1 x]
        simpa [evalLit] using (hdom j ((hremMem j).1 hjRem) hji.symm).1
      · rcases List.mem_map.1 hcN with ⟨j, hj, rfl⟩
        rcases List.mem_filter.1 hj with ⟨hjRem, hjNe⟩
        have hji : j ≠ i := by simpa using hjNe
        rw [dite_eq_left_of_eq_true (eq_true hji), (hlitAcc _).2.1 x]
        simpa [evalLit] using (hdom j ((hremMem j).1 hjRem) hji.symm).2
      · exact (hsubAcc.2.1 x).2 hsubLin

/-- Fold invariant for `linTopStepBranch` across a list `ls` of vertices outside `S`. -/
private theorem linTopFold_spec {n r : Nat} {nodes : List (NNFNode (numOrdPairs n))}
    {idxMap : Finset (Fin n) → Nat} {S : Finset (Fin n)} {rem : List (Fin n)}
    (hremMem : ∀ j : Fin n, j ∈ rem ↔ j ∉ S) (hremNd : rem.Nodup)
    (hlitIn : ∀ l : Lit (numOrdPairs n),
      litIdx l < nodes.length ∧
      (∀ x, evalAt nodes x (litIdx l) = evalLit l x) ∧
      varsAt nodes (litIdx l) = {l.1})
    (hsucc : ∀ i : Fin n, i ∉ S →
      idxMap (insert i S) < nodes.length ∧
      (∀ x, evalAt nodes x (idxMap (insert i S)) = true ↔ linTopOnComp (insert i S) r x) ∧
      varsAt nodes (idxMap (insert i S)) ⊆ linTopAllowedVars (insert i S)) :
    ∀ (ls : List (Fin n)), (∀ i ∈ ls, i ∉ S) →
      ∀ (acc : List (NNFNode (numOrdPairs n))) (bIdxs : List Nat),
        (∃ extA, acc = nodes ++ extA) →
        DNNFTableInv acc →
        (∀ c ∈ bIdxs, c < acc.length) →
        (∀ c ∈ bIdxs, varsAt acc c ⊆ linTopAllowedVars S) →
        let res := ls.foldl (linTopStepBranch n idxMap S rem) (acc, bIdxs)
        (∃ ext, res.1 = acc ++ ext ∧ ext.length = ls.length) ∧
        DNNFTableInv res.1 ∧
        (∀ c ∈ res.2, c < res.1.length) ∧
        (∀ c ∈ res.2, varsAt res.1 c ⊆ linTopAllowedVars S) ∧
        (∀ x, res.2.any (evalAt res.1 x) = true ↔
          bIdxs.any (evalAt acc x) = true ∨
          ∃ i ∈ ls,
            (∀ j : Fin n, j ∉ S → (hij : i ≠ j) →
              x (ordPairIdx i j hij) = true ∧ x (ordPairIdx j i hij.symm) = false) ∧
            linTopOnComp (insert i S) r x) := by
  intro ls
  induction ls with
  | nil =>
    intro _ acc bIdxs _ hinvA hbLt hbVars
    exact ⟨⟨[], by simp, rfl⟩, hinvA, hbLt, hbVars, fun x => by simp⟩
  | cons i rest ih =>
    intro hls acc bIdxs ⟨extA, haccEq⟩ hinvA hbLt hbVars
    have hiNotS : i ∉ S := hls i (List.mem_cons_self ..)
    have hsuccI := hsucc i hiNotS
    have hlitAcc : ∀ l : Lit (numOrdPairs n),
        litIdx l < acc.length ∧ (∀ x, evalAt acc x (litIdx l) = evalLit l x) ∧
        varsAt acc (litIdx l) = {l.1} := fun l => by
      rcases hlitIn l with ⟨hlt, hev, hvars⟩
      rw [haccEq]
      exact ⟨by rw [List.length_append]; omega,
        fun x => by rw [evalAt_append_prefix nodes extA x _ hlt, hev x],
        by rw [varsAt_append_prefix nodes extA _ hlt, hvars]⟩
    have hsubAcc : idxMap (insert i S) < acc.length ∧
        (∀ x, evalAt acc x (idxMap (insert i S)) = true ↔ linTopOnComp (insert i S) r x) ∧
        varsAt acc (idxMap (insert i S)) ⊆ linTopAllowedVars (insert i S) := by
      rw [haccEq]
      exact ⟨by rw [List.length_append]; omega,
        fun x => by rw [evalAt_append_prefix nodes extA x _ hsuccI.1]; exact hsuccI.2.1 x,
        by rw [varsAt_append_prefix nodes extA _ hsuccI.1]; exact hsuccI.2.2⟩
    have hbr := linTopBranchNode_spec hremMem hremNd hiNotS hinvA hlitAcc hsubAcc
    rcases hbr with ⟨hinv1, hvars1, heval1⟩
    set nd := linTopBranchNode n idxMap S rem i
    set acc1 := acc ++ [nd]
    have hb1Lt : ∀ c ∈ bIdxs ++ [acc.length], c < acc1.length := by
      intro c hc; simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hcB | rfl
      · have := hbLt c hcB; simp [acc1]; omega
      · simp [acc1]
    have hb1Vars : ∀ c ∈ bIdxs ++ [acc.length], varsAt acc1 c ⊆ linTopAllowedVars S := by
      intro c hc; simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hcB | rfl
      · rw [varsAt_append_prefix acc [nd] c (hbLt c hcB)]; exact hbVars c hcB
      · exact hvars1
    have hrec := ih (fun k hk => hls k (List.mem_cons_of_mem _ hk)) acc1 (bIdxs ++ [acc.length])
      ⟨extA ++ [nd], by rw [show acc1 = acc ++ [nd] from rfl, haccEq, List.append_assoc]⟩
      hinv1 hb1Lt hb1Vars
    rcases hrec with ⟨⟨extR, hextEq, hextLen⟩, hinvRes, hresLt, hresVars, hresEv⟩
    refine ⟨⟨nd :: extR, ?_, by simp [hextLen]⟩, hinvRes, hresLt, hresVars, ?_⟩
    · change (rest.foldl (linTopStepBranch n idxMap S rem) (acc1, bIdxs ++ [acc.length])).1 = _
      rw [hextEq]; simp [acc1]
    · intro x
      change ((rest.foldl (linTopStepBranch n idxMap S rem) (acc1, bIdxs ++ [acc.length])).2.any
        (evalAt (rest.foldl (linTopStepBranch n idxMap S rem) (acc1, bIdxs ++ [acc.length])).1 x) =
          true) ↔ _
      rw [hresEv x, List.any_append, Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false,
        heval1 x, listAnyCongr fun c hc => evalAt_append_prefix acc [nd] x c (hbLt c hc)]
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto

/-- Specification of `linTopIndStep n` on a subset `S` with `r + 1` top positions remaining. -/
private theorem linTopIndStep_spec {n r : Nat} {nodes : List (NNFNode (numOrdPairs n))}
    {idxMap : Finset (Fin n) → Nat} {S : Finset (Fin n)}
    (hinv : DNNFTableInv nodes)
    (hbase : ∃ ext0, nodes = litBaseTable (numOrdPairs n) ++ ext0)
    (hsucc : ∀ i : Fin n, i ∉ S →
      idxMap (insert i S) < nodes.length ∧
      (∀ x, evalAt nodes x (idxMap (insert i S)) = true ↔ linTopOnComp (insert i S) r x) ∧
      varsAt nodes (idxMap (insert i S)) ⊆ linTopAllowedVars (insert i S)) :
    let p := linTopIndStep n nodes idxMap S
    (∃ ext, p.1 = nodes ++ ext ∧ ext.length = 1 + (n - S.card)) ∧
    DNNFTableInv p.1 ∧
    p.2 < p.1.length ∧
    (∀ x, evalAt p.1 x p.2 = true ↔ linTopOnComp S (r + 1) x) ∧
    varsAt p.1 p.2 ⊆ linTopAllowedVars S := by
  let rem := (List.finRange n).filter fun i => decide (i ∉ S)
  have hremMem : ∀ i : Fin n, i ∈ rem ↔ i ∉ S := fun i => by simp [rem]
  have hremNd : rem.Nodup := (List.nodup_finRange n).filter _
  have hremLen : rem.length = n - S.card := by
    have htf : rem.toFinset = Finset.univ \ S := by ext i; simp [rem]
    rw [← List.toFinset_card_of_nodup hremNd, htf,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hlitIn : ∀ (l : Lit (numOrdPairs n)),
      litIdx l < nodes.length ∧
      (∀ x, evalAt nodes x (litIdx l) = evalLit l x) ∧
      varsAt nodes (litIdx l) = {l.1} := by
    intro l
    rcases hbase with ⟨ext0, rfl⟩
    rcases litIdx_spec l with ⟨hlt, _, hev, hvars⟩
    exact ⟨by rw [List.length_append]; omega,
      fun x => by rw [evalAt_append_prefix _ ext0 x _ hlt, hev x],
      by rw [varsAt_append_prefix _ ext0 _ hlt, hvars]⟩
  have hfold := linTopFold_spec hremMem hremNd hlitIn hsucc rem (fun i hi => (hremMem i).1 hi)
    nodes [] ⟨[], by simp⟩ hinv (fun _ h => by simp at h) (fun _ h => by simp at h)
  rcases hfold with ⟨⟨extF, hextFEq, hextFLen⟩, hinvF, hflt, hfVars, hfEv⟩
  unfold linTopIndStep
  dsimp only
  set res := rem.foldl (linTopStepBranch n idxMap S rem) (nodes, [])
  have hinvFinal : DNNFTableInv (res.1 ++ [.orNode res.2]) :=
    hinvF.push (.orNode res.2) hflt (fun _ h => by cases h)
  have hgetFinal : (res.1 ++ [.orNode res.2])[res.1.length]? = some (.orNode res.2) := by simp
  refine ⟨⟨extF ++ [.orNode res.2], ?_, ?_⟩, hinvFinal, by simp, ?_, ?_⟩
  · rw [hextFEq, List.append_assoc]
  · simp only [List.length_append, hextFLen, List.length_singleton, hremLen]; omega
  · intro x
    rw [evalAt_orNode hgetFinal hflt]
    have hcongr : res.2.any (evalAt (res.1 ++ [.orNode res.2]) x) = res.2.any (evalAt res.1 x) :=
      listAnyCongr fun c hc => evalAt_append_prefix res.1 [.orNode res.2] x c (hflt c hc)
    rw [hcongr, hfEv x]
    simp only [List.any_nil, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨i, hiRem, hdom, ⟨tl, htlLen, htlNd, htlNot, htlMatch⟩⟩
      have hiNotS : i ∉ S := (hremMem i).1 hiRem
      have hiNotTl : i ∉ tl := fun hh => htlNot i hh (Finset.mem_insert_self i S)
      refine ⟨i :: tl, by simp [htlLen], List.nodup_cons.2 ⟨hiNotTl, htlNd⟩, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hvTl
        · exact hiNotS
        · exact fun h => htlNot v hvTl (Finset.mem_insert_of_mem h)
      · intro a b ha hb hab
        by_cases hai : a = i
        · subst hai
          have h1 := (hdom b hb hab).1
          rw [h1]
          simp only [true_iff, List.mem_cons, true_or, true_and]
          by_cases hbTl : b ∈ tl
          · right
            rw [List.idxOf_cons_self, List.idxOf_cons_ne tl hab]
            exact Nat.zero_lt_succ _
          · left; simp [hbTl, hab.symm]
        · by_cases hbi : b = i
          · subst hbi
            have h1 := (hdom a ha hab.symm).2
            rw [h1]
            simp only [Bool.false_eq_true, false_iff, not_and, List.mem_cons]
            intro _ hcond
            rcases hcond with hnotB | hltIdx
            · exact hnotB (Or.inl trivial)
            · rw [List.idxOf_cons_self] at hltIdx; omega
          · have ha' : a ∉ insert i S := by simp [ha, hai]
            have hb' : b ∉ insert i S := by simp [hb, hbi]
            rw [htlMatch a b ha' hb' hab]
            have hidxA : (i :: tl).idxOf a = tl.idxOf a + 1 := List.idxOf_cons_ne tl (Ne.symm hai)
            have hidxB : (i :: tl).idxOf b = tl.idxOf b + 1 := List.idxOf_cons_ne tl (Ne.symm hbi)
            simp only [List.mem_cons, hai, hbi, false_or, hidxA, hidxB, Nat.add_lt_add_iff_right]
    · rintro ⟨seq, hlen, hnd, hnotS, hmatch⟩
      cases seq with
      | nil => simp at hlen
      | cons i tl =>
        rcases List.nodup_cons.1 hnd with ⟨hiNotTl, htlNd⟩
        have hiNotS : i ∉ S := hnotS i (List.mem_cons_self ..)
        refine ⟨i, (hremMem i).2 hiNotS, ?_, ⟨tl, by simpa using hlen, htlNd, ?_, ?_⟩⟩
        · intro j hjNotS hij
          constructor
          · rw [hmatch i j hiNotS hjNotS hij]
            refine ⟨List.mem_cons_self .., ?_⟩
            by_cases hjTl : j ∈ tl
            · right; rw [List.idxOf_cons_self, List.idxOf_cons_ne tl hij]; exact Nat.zero_lt_succ _
            · left; simp [hjTl, hij.symm]
          · apply Bool.eq_false_iff.2
            intro ht
            rcases (hmatch j i hjNotS hiNotS hij.symm).1 ht with ⟨_, hcond⟩
            rcases hcond with hnotI | hltIdx
            · exact hnotI (List.mem_cons_self ..)
            · rw [List.idxOf_cons_self] at hltIdx; omega
        · intro v hv
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun hEq => hiNotTl (hEq ▸ hv), hnotS v (List.mem_cons_of_mem _ hv)⟩
        · intro a b ha hb hab
          simp only [Finset.mem_insert, not_or] at ha hb
          rw [hmatch a b ha.2 hb.2 hab]
          have hidxA : (i :: tl).idxOf a = tl.idxOf a + 1 := List.idxOf_cons_ne tl (Ne.symm ha.1)
          have hidxB : (i :: tl).idxOf b = tl.idxOf b + 1 := List.idxOf_cons_ne tl (Ne.symm hb.1)
          simp only [List.mem_cons, ha.1, hb.1, false_or, hidxA, hidxB, Nat.add_lt_add_iff_right]
  · rw [varsAt_orNode hgetFinal hflt]
    intro e he
    rw [mem_unionFinsets] at he
    rcases he with ⟨c, hc, hec⟩
    rw [varsAt_append_prefix res.1 [.orNode res.2] c (hflt c hc)] at hec
    exact hfVars c hc hec

/-- Level invariant for `linTopBuildLevels n k rem` (`0 ≤ rem ≤ k`). -/
private theorem linTopBuildLevels_spec (n k : Nat) :
    ∀ rem ≤ k,
      let st := linTopBuildLevels n k rem
      (∃ ext0, st.1 = litBaseTable (numOrdPairs n) ++ ext0) ∧
      DNNFTableInv st.1 ∧
      st.1.length ≤ 2 * numOrdPairs n +
        (n + 1) * ∑ t ∈ Finset.range (rem + 1), n.choose (k - t) ∧
      ∀ S : Finset (Fin n), k - rem ≤ S.card → S.card ≤ k →
        st.2 S < st.1.length ∧
        (∀ x, evalAt st.1 x (st.2 S) = true ↔ linTopOnComp S (k - S.card) x) ∧
        varsAt st.1 (st.2 S) ⊆ linTopAllowedVars S := by
  intro rem hrem
  induction rem with
  | zero =>
    have hstep := addSubsetLevel_spec (litBaseTable (numOrdPairs n)) k k (n + 1)
      (fun S x => linTopOnComp S (k - S.card) x) linTopAllowedVars (linTopBaseStep n)
      (subsetsOfCard n k) (nodup_subsetsOfCard n k) (fun S hS => mem_subsetsOfCard.1 hS)
      (fun nodes idxMap S hScard hbase hinv _ => by
        rcases linTopBaseStep_spec hinv hbase with ⟨⟨ext, hEq, hlen⟩, h1, h2, h3, h4⟩
        have hsub : k - S.card = 0 := by omega
        exact ⟨⟨ext, hEq, by omega⟩, h1, h2, fun x => by rw [hsub]; exact h3 x, h4⟩)
      (litBaseTable (numOrdPairs n)) (fun _ => 0) ⟨[], by simp⟩
      (litBaseTable_inv (numOrdPairs n)) (fun _ h1 h2 => by omega)
    rcases hstep with ⟨⟨ext, hextEq, hextLen⟩, hinv, _, hres⟩
    refine ⟨⟨ext, hextEq⟩, hinv, ?_, ?_⟩
    · change (addSubsetLevel _ _ _ _).1.length ≤ _
      rw [hextEq, List.length_append, litBaseTable_length]
      rw [length_subsetsOfCard] at hextLen
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
      linarith
    · intro S hS1 hS2
      exact hres S (mem_subsetsOfCard.2 (by omega))
  | succ m ih =>
    rcases ih (by omega) with ⟨hbase, hinv, hlen, hprev⟩
    set st := linTopBuildLevels n k m
    set s := k - (m + 1)
    have hstep := addSubsetLevel_spec (litBaseTable (numOrdPairs n)) s k (n + 1)
      (fun S x => linTopOnComp S (k - S.card) x) linTopAllowedVars (linTopIndStep n)
      (subsetsOfCard n s) (nodup_subsetsOfCard n s) (fun S hS => mem_subsetsOfCard.1 hS)
      (fun nodes idxMap S hScard hbaseS hinvS hgtS => by
        have hsuccS : ∀ i : Fin n, i ∉ S →
            idxMap (insert i S) < nodes.length ∧
            (∀ x, evalAt nodes x (idxMap (insert i S)) = true ↔ linTopOnComp (insert i S) m x) ∧
            varsAt nodes (idxMap (insert i S)) ⊆ linTopAllowedVars (insert i S) := by
          intro i hi
          have hcardI : (insert i S).card = s + 1 := by rw [Finset.card_insert_of_notMem hi, hScard]
          have hremEq : k - (insert i S).card = m := by omega
          simpa [hremEq] using hgtS (insert i S) (by omega) (by omega)
        rcases linTopIndStep_spec hinvS hbaseS hsuccS with ⟨⟨ext, hEq, hlenE⟩, h1, h2, h3, h4⟩
        have hsub : k - S.card = m + 1 := by omega
        exact ⟨⟨ext, hEq, by omega⟩, h1, h2, fun x => by rw [hsub]; exact h3 x, h4⟩)
      st.1 st.2 hbase hinv (fun T hT1 hT2 => hprev T (by omega) hT2)
    rcases hstep with ⟨⟨ext, hextEq, hextLen⟩, hinv', hpresGt, hresNew⟩
    rcases hbase with ⟨ext0, hst1Eq⟩
    refine ⟨⟨ext0 ++ ext, by change (addSubsetLevel _ _ _ _).1 = _; rw [hextEq, hst1Eq, List.append_assoc]⟩,
      hinv', ?_, ?_⟩
    · change (addSubsetLevel _ _ _ _).1.length ≤ _
      rw [hextEq, List.length_append, Finset.sum_range_succ, mul_add]
      rw [length_subsetsOfCard] at hextLen
      dsimp only [s] at hextLen
      linarith
    · intro S hS1 hS2
      by_cases hEq : S.card = s
      · exact hresNew S (mem_subsetsOfCard.2 hEq)
      · have hgt : s < S.card := by omega
        have hpres := hpresGt S hgt
        have hp := hprev S (by omega) hS2
        change (addSubsetLevel _ _ _ _).2 S < (addSubsetLevel _ _ _ _).1.length ∧
          (∀ x, evalAt (addSubsetLevel _ _ _ _).1 x ((addSubsetLevel _ _ _ _).2 S) = true ↔ _) ∧
          varsAt (addSubsetLevel _ _ _ _).1 ((addSubsetLevel _ _ _ _).2 S) ⊆ _
        rw [hpres, hextEq]
        exact ⟨by rw [List.length_append]; omega,
          fun x => by rw [evalAt_append_prefix st.1 ext x _ hp.1]; exact hp.2.1 x,
          by rw [varsAt_append_prefix st.1 ext _ hp.1]; exact hp.2.2⟩

/-- **`Proposition 8` (`DeHaan18`, `n^{O(k)}` `DM02.IsDNNF` Upper Bound for `lin-top_{n,k}`):**
for all `n, k : Nat` with `k < n`, `linTopDNNF n k` is a well-formed decomposable `DM02.IsDNNF`
circuit whose evaluation `linTop n k x = true` is equivalent to `Definition 7`'s `linTopProp n k x`,
with size `(linTopDNNF n k).size ≤ 2 * n * (n - 1) + (n + 1) * ∑_{s=0}^k C(n, s)` and explicit
`n^{O(k)}` bound `(linTopDNNF n k).size ≤ 2 * n^2 + (n + 1) * (k + 1) * n^k`. -/
theorem deHaan18_dnnf_linTop_ub (n k : Nat) (hkn : k < n) :
    IsDNNF (linTopDNNF n k) ∧
    (∀ x : Fin (numOrdPairs n) → Bool, evalNNF (linTopDNNF n k) x = true ↔ linTopProp n k x) ∧
    (linTopDNNF n k).size ≤
      2 * numOrdPairs n + (n + 1) * ∑ s ∈ Finset.range (k + 1), n.choose s ∧
    (linTopDNNF n k).size ≤ 2 * n ^ 2 + (n + 1) * (k + 1) * n ^ k := by
  rcases linTopBuildLevels_spec n k k (Nat.le_refl k) with ⟨_, hinv, hlen, hall⟩
  have h0 := hall ∅ (by simp) (Nat.zero_le k)
  have hwf : WellFormed (linTopDNNF n k) := ⟨h0.1, hinv.wf⟩
  have hdec : IsDecomposable (linTopDNNF n k) := hinv.dec
  have hev : ∀ x, evalNNF (linTopDNNF n k) x = true ↔ linTopProp n k x := fun x => by
    change evalAt (linTopBuildLevels n k k).1 x ((linTopBuildLevels n k k).2 ∅) = true ↔ _
    simpa [linTopProp] using h0.2.1 x
  have hsumRefl : ∑ t ∈ Finset.range (k + 1), n.choose (k - t) =
      ∑ s ∈ Finset.range (k + 1), n.choose s := by
    rw [← Finset.sum_range_reflect (fun s => n.choose s) (k + 1)]
    refine Finset.sum_congr rfl fun t _ => rfl
  have hsz1 : (linTopDNNF n k).size ≤
      2 * numOrdPairs n + (n + 1) * ∑ s ∈ Finset.range (k + 1), n.choose s := by
    change (linTopBuildLevels n k k).1.length ≤ _
    rwa [hsumRefl] at hlen
  have hsumPow : ∑ s ∈ Finset.range (k + 1), n.choose s ≤ (k + 1) * n ^ k := by
    have hnPos : 1 ≤ n := by omega
    calc ∑ s ∈ Finset.range (k + 1), n.choose s
        ≤ ∑ s ∈ Finset.range (k + 1), n ^ k := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsle : s ≤ k := by have := Finset.mem_range.1 hs; omega
          exact (choose_le_pow_self n s).trans (Nat.pow_le_pow_right hnPos hsle)
      _ = (k + 1) * n ^ k := by simp
  have hordLe : numOrdPairs n ≤ n ^ 2 := by
    unfold numOrdPairs
    calc n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ = n ^ 2 := by ring
  have hsz2 : (linTopDNNF n k).size ≤ 2 * n ^ 2 + (n + 1) * (k + 1) * n ^ k := by
    calc (linTopDNNF n k).size
        ≤ 2 * numOrdPairs n + (n + 1) * ∑ s ∈ Finset.range (k + 1), n.choose s := hsz1
      _ ≤ 2 * n ^ 2 + (n + 1) * ((k + 1) * n ^ k) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hordLe) (Nat.mul_le_mul_left _ hsumPow)
      _ = 2 * n ^ 2 + (n + 1) * (k + 1) * n ^ k := by ring
  exact ⟨⟨hwf, hdec⟩, hev, hsz1, hsz2⟩

end PNP.DeHaan18DNNFLinOrdersLB
