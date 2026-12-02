/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IPZSparsificationCore
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Impagliazzo–Paturi–Zane Sparsification Lemma: Quantitative Bounds

This module proves the quantitative half of the Sparsification Lemma for the flower-branching
algorithm `PNP.IPZSparsificationCore.sparsify`:

> For every width `k` and every `d ≥ 1` (that is, `ε = 1 / d`) there are explicit thresholds,
> an explicit recursion budget, and an explicit constant `C(k, d)` such that for every `k`-CNF
> `φ` over `n` variables the algorithm outputs at most `2 ^ (n / d)` leaves (stated without
> rounding as `leaves ^ d ≤ 2 ^ n`), each a `k`-CNF over the same variables with at most
> `C(k, d) * n + 1` clauses, and an assignment satisfies `φ` iff it satisfies some leaf.

The statement is `ipz_sparsification_lemma`; everything is unconditional and kernel-checked.

## Proof outline

1. **A ledger along each branch (`Ledger`).** Along a root-to-node path we record the set `N`
   of *new* clauses inserted by the branching steps. Writing `θ` for the thresholds, the ledger
   asserts: the current formula is a subsumption-free `k`-CNF; every new clause still contains a
   current clause; new clauses have between `1` and `k - 1` literals; for every nonempty `D` and
   every width `j > |D|`, fewer than `2 θ (j - |D|)` current new width-`j` clauses contain `D`
   (`Ledger.occ`); and the number of new width-`j` clauses already deleted is at most
   `∑_{i < j} 2 θ (j - i) |N_i|` (`Ledger.elim`). Both branching steps preserve the ledger
   (`ledger_heartStep`, `ledger_petalStep`, via the common `ledger_insertStep`); this is where
   the selection order (least width, then largest heart) is used.
2. **Linear new-clause counts.** For thresholds `θ_j = M γ_j` with the explicit recursion
   `γ_1 = 2`, `γ_{j+1} = 2 M (j + 2) γ_j ^ 2`, every ledger satisfies `|N_j| ≤ γ_j n`
   (`slice_card_le`). Hence each path has at most `T = (∑_{j<k} γ_j) n` branching steps, and at
   most `R = k ⌊n / M⌋` petal steps, because a petal step inserts at least `θ_j` new width-`j`
   clauses (`card_le_tmax`, `rho_le_rmax`).
3. **Leaf count.** Leaves are counted by the positions of petal steps on their path, giving at
   most `∑_{r ≤ R} (T choose r)` leaves (`length_sparsifyAux_le`). The elementary estimate
   `∑_{r ≤ R} (T choose r) ≤ a ^ R 3 ^ s` for `T ≤ a s` (`binomTail_le_pow`) and the explicit
   choice `M = 2 ^ (4 d (2 ^ k + 1)(k + 1))` give `leaves ^ d ≤ 2 ^ n` (`binomTail_pow_le`).
4. **Linear clause count of every leaf.** With budget `T + 1` no branch runs out of budget, so
   every leaf has no admissible flower; counting literal occurrences then bounds the number of
   width-`j` clauses by `2 n θ_{j-1}` (`card_le_of_select_none`).
5. **Work bound.** The branching tree has `2 L - 1` nodes for `L` leaves, and every node formula
   has at most `|φ| + T` clauses of width at most `k` (`nodeFormulas_length`,
   `nodeFormulas_card_le`).

The constants are doubly exponential in `k`, as in the original IPZ analysis; no attempt is made
to optimize them.

## Literature References

- **Russell Impagliazzo, Ramamohan Paturi, and Francis Zane (2001):** *Which Problems Have Strongly
  Exponential Complexity?*, *Journal of Computer and System Sciences* 63(4):512–530,
  `doi:10.1006/jcss.2001.1774`.
- **Chris Calabro, Russell Impagliazzo, and Ramamohan Paturi (2006):** *A Duality between Clause
  Width and Clause Density for SAT*, *CCC 2006*, pp. 252–260.
-/

namespace PNP.IPZSparsificationLemmaBounds

open Finset PNP.IPZSparsificationCore

variable {n : ℕ}

/-! ## Section 1: Generic Insertion Steps and the Branch Ledger -/

/-- Insert the clauses `Ins` into `F` and delete every clause strictly containing one of them.
Both branching steps are of this form (`heartStep_eq_insertStep`, `petalStep_eq_insertStep`). -/
def insertStep (Ins F : CNF n) : CNF n := Ins ∪ F.filter (fun E => ∀ P ∈ Ins, ¬ P ⊂ E)

/-- Membership in an insertion step. -/
theorem mem_insertStep {Ins F : CNF n} {E : Clause n} :
    E ∈ insertStep Ins F ↔ E ∈ Ins ∨ (E ∈ F ∧ ∀ P ∈ Ins, ¬ P ⊂ E) := by
  simp only [insertStep, mem_union, mem_filter]

/-- The heart branch inserts the single clause `H`. -/
theorem heartStep_eq_insertStep (F : CNF n) (H : Clause n) : heartStep F H = insertStep {H} F := by
  ext E
  rw [mem_heartStep, mem_insertStep, mem_singleton]
  simp only [mem_singleton, forall_eq]

/-- The petal branch inserts the petals of the flower. -/
theorem petalStep_eq_insertStep (F : CNF n) (c : ℕ) (H : Clause n) :
    petalStep F c H = insertStep (petals F c H) F := rfl

/-- The width-`j` members of a family of clauses. -/
def slice (N : CNF n) (j : ℕ) : CNF n := N.filter (fun E => E.card = j)

/-- Membership in a slice. -/
theorem mem_slice {N : CNF n} {j : ℕ} {E : Clause n} : E ∈ slice N j ↔ E ∈ N ∧ E.card = j := by
  simp only [slice, mem_filter]

/-- Slices are monotone in the family. -/
theorem slice_mono {N N' : CNF n} (h : N ⊆ N') (j : ℕ) : slice N j ⊆ slice N' j :=
  filter_subset_filter _ h

/-- The number of current new width-`j` clauses that contain `D`. -/
def newCount (F N : CNF n) (j : ℕ) (D : Clause n) : ℕ :=
  ((F ∩ N).filter (fun E => E.card = j ∧ D ⊆ E)).card

/-- Current new clauses containing `D` form part of the `(j, D)`-flower of `F`. -/
theorem newCount_le_flowerCount (F N : CNF n) (j : ℕ) (D : Clause n) :
    newCount F N j D ≤ flowerCount F j D := by
  apply card_le_card
  intro E hE
  rw [mem_filter, mem_inter] at hE
  exact mem_flowerClauses.2 ⟨hE.1.1, hE.2⟩

/-- **Branch ledger.** The invariant maintained along every root-to-node path of the branching
tree, for the current formula `F`, the set `N` of new clauses inserted so far, and the size `s₀`
of the input formula. -/
structure Ledger (θ : ℕ → ℕ) (k s₀ : ℕ) (F N : CNF n) : Prop where
  -- The current formula is a `k`-CNF.
  kcnf : IsKCNF k F
  -- The current formula is subsumption-free.
  reduced : IsReduced F
  -- Every new clause still contains a current clause.
  dom : ∀ E ∈ N, ∃ D ∈ F, D ⊆ E
  -- New clauses have between `1` and `k - 1` literals.
  newSize : ∀ E ∈ N, 1 ≤ E.card ∧ E.card < k
  -- Occurrence bound for current new clauses.
  occ : ∀ D : Clause n, 1 ≤ D.card → ∀ j, D.card < j → newCount F N j D < 2 * θ (j - D.card)
  -- Elimination bound for deleted new clauses.
  elim : ∀ j, (slice N j \ F).card ≤ ∑ i ∈ range j, 2 * θ (j - i) * (slice N i).card
  -- The current formula has at most `s₀ + |N|` clauses.
  size : F.card ≤ s₀ + N.card

/-- The ledger holds at the root `reduce φ` with no new clauses. -/
theorem ledger_root {θ : ℕ → ℕ} (hθ : ∀ j, 1 ≤ θ j) {k : ℕ} {φ : CNF n} (hφ : IsKCNF k φ) :
    Ledger θ k φ.card (reduce φ) ∅ where
  kcnf := reduce_kcnf hφ
  reduced := reduce_isReduced φ
  dom := by simp
  newSize := by simp
  occ := by
    intro D _ j _
    have : newCount (reduce φ) ∅ j D = 0 := by simp [newCount]
    rw [this]
    have := hθ (j - D.card)
    omega
  elim := by intro j; simp [slice]
  size := by simpa using card_le_card (reduce_subset φ)

/-- **Ledger preservation for a generic insertion step.** Inserting a family `Ins` of width-`q`
clauses, each strictly inside a clause of `F`, preserves the ledger provided (a) every flower of
width `j < c` with a nonempty heart is below threshold, (b) `1 ≤ q < c ≤ k`, and (c) at most
`θ (q - |D|)` inserted clauses contain any nonempty `D` with `|D| < q`. Moreover `Ins` is disjoint
from the earlier new clauses. -/
theorem ledger_insertStep {θ : ℕ → ℕ} {k s₀ : ℕ} {F N : CNF n}
    (hL : Ledger θ k s₀ F N) (Ins : CNF n) (q c : ℕ) (hq : ∀ P ∈ Ins, P.card = q) (hq1 : 1 ≤ q)
    (hqc : q < c) (hck : c ≤ k) (hsub : ∀ P ∈ Ins, ∃ C ∈ F, P ⊂ C)
    (hadd : ∀ D : Clause n, 1 ≤ D.card → D.card < q →
      (Ins.filter (fun P => D ⊆ P)).card ≤ θ (q - D.card))
    (hmin : ∀ D : Clause n, 1 ≤ D.card → ∀ j, D.card < j → j < c →
      flowerCount F j D < θ (j - D.card)) :
    Ledger θ k s₀ (insertStep Ins F) (N ∪ Ins) ∧ Disjoint Ins N := by
  -- Inserted clauses are fresh: they are neither current nor earlier new clauses.
  have hfreshF : ∀ P ∈ Ins, P ∉ F := by
    intro P hP hPF
    obtain ⟨C, hCF, hPC⟩ := hsub P hP
    exact hL.reduced C hCF P hPF hPC
  have hdisj : Disjoint Ins N := by
    rw [Finset.disjoint_left]
    intro P hP hPN
    obtain ⟨D, hDF, hDP⟩ := hL.dom P hPN
    obtain ⟨C, hCF, hPC⟩ := hsub P hP
    exact hL.reduced C hCF D hDF (lt_of_le_of_lt hDP hPC)
  -- Deleted current clauses strictly contain an inserted clause.
  have hdel : ∀ E ∈ F, E ∉ insertStep Ins F → ∃ P ∈ Ins, P ⊂ E := by
    intro E hEF hE
    by_contra hno
    exact hE (mem_insertStep.2 (Or.inr ⟨hEF, fun P hP hlt => hno ⟨P, hP, hlt⟩⟩))
  -- New-slice cardinalities after the step.
  have hslice : ∀ i, (slice (N ∪ Ins) i).card = (slice N i).card + if i = q then Ins.card else 0 := by
    intro i
    have hsplit : slice (N ∪ Ins) i = slice N i ∪ slice Ins i := filter_union _ _ _
    have hdj : Disjoint (slice N i) (slice Ins i) := by
      unfold slice; exact disjoint_filter_filter hdisj.symm
    rw [hsplit, card_union_of_disjoint hdj]
    congr 1
    split_ifs with hiq
    · congr 1
      apply filter_true_of_mem
      intro P hP
      rw [hq P hP, hiq]
    · rw [card_eq_zero]
      apply filter_false_of_mem
      intro P hP
      rw [hq P hP]
      exact fun h => hiq h.symm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hdisj⟩
  · -- `k`-CNF
    intro E hE
    rcases mem_insertStep.1 hE with hEI | ⟨hEF, -⟩
    · rw [hq E hEI]; omega
    · exact hL.kcnf E hEF
  · -- subsumption-free
    intro C hC D hD hlt
    rcases mem_insertStep.1 hC with hCI | ⟨hCF, hCnot⟩ <;>
      rcases mem_insertStep.1 hD with hDI | ⟨hDF, -⟩
    · have := card_lt_card hlt
      rw [hq C hCI, hq D hDI] at this
      exact lt_irrefl _ this
    · obtain ⟨C₀, hC₀F, hCC₀⟩ := hsub C hCI
      exact hL.reduced C₀ hC₀F D hDF (hlt.trans hCC₀)
    · exact hCnot D hDI hlt
    · exact hL.reduced C hCF D hDF hlt
  · -- domination
    intro E hE
    rcases mem_union.1 hE with hEN | hEI
    · obtain ⟨D, hDF, hDE⟩ := hL.dom E hEN
      by_cases hDkeep : D ∈ insertStep Ins F
      · exact ⟨D, hDkeep, hDE⟩
      · obtain ⟨P, hP, hPD⟩ := hdel D hDF hDkeep
        exact ⟨P, mem_insertStep.2 (Or.inl hP), hPD.subset.trans hDE⟩
    · exact ⟨E, mem_insertStep.2 (Or.inl hEI), subset_refl E⟩
  · -- sizes of new clauses
    intro E hE
    rcases mem_union.1 hE with hEN | hEI
    · exact hL.newSize E hEN
    · rw [hq E hEI]; omega
  · -- occurrence bound
    intro D hD1 j hDj
    have hsubset : (insertStep Ins F ∩ (N ∪ Ins)).filter (fun E => E.card = j ∧ D ⊆ E) ⊆
        (F ∩ N).filter (fun E => E.card = j ∧ D ⊆ E) ∪ Ins.filter (fun E => E.card = j ∧ D ⊆ E) := by
      intro E hE
      rw [mem_filter, mem_inter] at hE
      obtain ⟨⟨hEF', hEN'⟩, hEP⟩ := hE
      rw [mem_union, mem_filter, mem_filter, mem_inter]
      rcases mem_insertStep.1 hEF' with hEI | ⟨hEF, -⟩
      · exact Or.inr ⟨hEI, hEP⟩
      · rcases mem_union.1 hEN' with hEN | hEI
        · exact Or.inl ⟨⟨hEF, hEN⟩, hEP⟩
        · exact absurd hEF (hfreshF E hEI)
    have hle := card_le_card hsubset
    have hcu := card_union_le ((F ∩ N).filter (fun E => E.card = j ∧ D ⊆ E))
      (Ins.filter (fun E => E.card = j ∧ D ⊆ E))
    unfold newCount
    by_cases hjc : c ≤ j
    · have hzero : (Ins.filter (fun E => E.card = j ∧ D ⊆ E)).card = 0 := by
        rw [card_eq_zero]
        apply filter_false_of_mem
        intro P hP h
        rw [hq P hP] at h
        omega
      have := hL.occ D hD1 j hDj
      unfold newCount at this
      omega
    · have hold : ((F ∩ N).filter (fun E => E.card = j ∧ D ⊆ E)).card < θ (j - D.card) :=
        lt_of_le_of_lt (newCount_le_flowerCount F N j D) (hmin D hD1 j hDj (by omega))
      have hnew : (Ins.filter (fun E => E.card = j ∧ D ⊆ E)).card ≤ θ (j - D.card) := by
        by_cases hjq : j = q
        · subst hjq
          refine le_trans (card_le_card ?_) (hadd D hD1 hDj)
          intro P hP
          rw [mem_filter] at hP ⊢
          exact ⟨hP.1, hP.2.2⟩
        · have : (Ins.filter (fun E => E.card = j ∧ D ⊆ E)).card = 0 := by
            rw [card_eq_zero]
            apply filter_false_of_mem
            intro P hP h
            rw [hq P hP] at h
            exact hjq h.1.symm
          omega
      omega
  · -- elimination bound
    intro j
    have hsubset : slice (N ∪ Ins) j \ insertStep Ins F ⊆
        (slice N j \ F) ∪ Ins.biUnion (fun P => (F ∩ N).filter (fun E => E.card = j ∧ P ⊆ E ∧ P ≠ E)) := by
      intro E hE
      rw [mem_sdiff, mem_slice] at hE
      obtain ⟨⟨hEN', hEj⟩, hEnot⟩ := hE
      have hEN : E ∈ N := by
        rcases mem_union.1 hEN' with h | h
        · exact h
        · exact absurd (mem_insertStep.2 (Or.inl h)) hEnot
      rw [mem_union]
      by_cases hEF : E ∈ F
      · right
        obtain ⟨P, hP, hPE⟩ := hdel E hEF hEnot
        rw [mem_biUnion]
        refine ⟨P, hP, ?_⟩
        rw [mem_filter, mem_inter]
        exact ⟨⟨hEF, hEN⟩, hEj, hPE.subset, ne_of_ssubset hPE⟩
      · left
        rw [mem_sdiff, mem_slice]
        exact ⟨⟨hEN, hEj⟩, hEF⟩
    have hbound : ∀ P ∈ Ins, ((F ∩ N).filter (fun E => E.card = j ∧ P ⊆ E ∧ P ≠ E)).card ≤
        if q < j then 2 * θ (j - q) else 0 := by
      intro P hP
      split_ifs with hqj
      · have h := hL.occ P (by rw [hq P hP]; exact hq1) j (by rw [hq P hP]; exact hqj)
        rw [hq P hP] at h
        refine le_trans (card_le_card ?_) h.le
        intro E hE
        rw [mem_filter] at hE ⊢
        exact ⟨hE.1, hE.2.1, hE.2.2.1⟩
      · rw [Nat.le_zero, card_eq_zero]
        apply filter_false_of_mem
        intro E _ h
        have hlt := card_lt_card (ssubset_of_subset_of_ne h.2.1 h.2.2)
        rw [hq P hP, h.1] at hlt
        exact hqj hlt
    have hstep1 := card_le_card hsubset
    have hstep2 := card_union_le (slice N j \ F)
      (Ins.biUnion (fun P => (F ∩ N).filter (fun E => E.card = j ∧ P ⊆ E ∧ P ≠ E)))
    have hstep3 := card_biUnion_le (s := Ins)
      (t := fun P => (F ∩ N).filter (fun E => E.card = j ∧ P ⊆ E ∧ P ≠ E))
    have hstep4 : ∑ P ∈ Ins, ((F ∩ N).filter (fun E => E.card = j ∧ P ⊆ E ∧ P ≠ E)).card ≤
        Ins.card * (if q < j then 2 * θ (j - q) else 0) := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum hbound
    have hrhs : ∑ i ∈ range j, 2 * θ (j - i) * (slice (N ∪ Ins) i).card =
        ∑ i ∈ range j, 2 * θ (j - i) * (slice N i).card +
          Ins.card * (if q < j then 2 * θ (j - q) else 0) := by
      simp_rw [hslice, mul_add, sum_add_distrib]
      congr 1
      simp_rw [mul_ite, mul_zero]
      rw [sum_ite_eq' (range j) q (fun i => 2 * θ (j - i) * Ins.card)]
      simp only [mem_range]
      split_ifs <;> ring
    have hold := hL.elim j
    omega
  · -- size bound
    have h1 : (insertStep Ins F).card ≤ Ins.card + F.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card (filter_subset _ _)) _)
    have h2 : (N ∪ Ins).card = N.card + Ins.card := card_union_of_disjoint hdisj.symm
    have h3 := hL.size
    omega

/-- Facts about the flower chosen by `select`: a flower clause strictly containing the heart. -/
theorem exists_flower_ssuperset {θ : ℕ → ℕ} {k : ℕ} {F : CNF n} {c : ℕ} {H : Clause n}
    (hsel : IsSelection θ k F c H) : ∃ C ∈ F, C.card = c ∧ H ⊂ C := by
  obtain ⟨C, hC⟩ := card_pos.1 hsel.adm.2.2.1
  obtain ⟨hCF, hCc, hHC⟩ := mem_flowerClauses.1 hC
  refine ⟨C, hCF, hCc, ssubset_of_subset_of_ne hHC ?_⟩
  intro hHeq
  have := hsel.adm.2.1
  rw [hHeq, hCc] at this
  exact lt_irrefl _ this

/-- Flowers of width smaller than the selected width are below threshold. -/
theorem flowerCount_lt_of_selection {θ : ℕ → ℕ} (hθ : ∀ j, 1 ≤ θ j) {k : ℕ} {F : CNF n} {c : ℕ}
    {H : Clause n} (hsel : IsSelection θ k F c H) :
    ∀ D : Clause n, 1 ≤ D.card → ∀ j, D.card < j → j < c → flowerCount F j D < θ (j - D.card) :=
  fun D hD1 j hDj hjc => flowerCount_lt_of_not_admissible hθ hD1 hDj (hsel.c_min j D hjc)

/-- **Ledger preservation for the heart branch.** -/
theorem ledger_heartStep {θ : ℕ → ℕ} (hθ : ∀ j, 1 ≤ θ j) {k s₀ : ℕ} {F N : CNF n} {c : ℕ}
    {H : Clause n} (hsel : IsSelection θ k F c H) (hL : Ledger θ k s₀ F N) :
    Ledger θ k s₀ (heartStep F H) (insert H N) ∧ H ∉ N := by
  obtain ⟨C₀, hC₀F, -, hHC₀⟩ := exists_flower_ssuperset hsel
  have h := ledger_insertStep hL {H} H.card c (fun P hP => by rw [mem_singleton.1 hP])
    hsel.adm.1 hsel.adm.2.1 hsel.le_k
    (fun P hP => ⟨C₀, hC₀F, by rw [mem_singleton.1 hP]; exact hHC₀⟩)
    (fun D _ _ => le_trans (card_le_card (filter_subset _ _)) (by rw [card_singleton]; exact hθ _))
    (flowerCount_lt_of_selection hθ hsel)
  rw [heartStep_eq_insertStep]
  have hins : insert H N = N ∪ {H} := by rw [union_comm]; rfl
  rw [hins]
  exact ⟨h.1, fun hHN => disjoint_singleton_left.1 h.2 hHN⟩

/-- **Ledger preservation for the petal branch.** This is where maximality of the selected heart
is used: a nonempty `D` inside a petal yields the strictly larger heart `H ∪ D`. -/
theorem ledger_petalStep {θ : ℕ → ℕ} (hθ : ∀ j, 1 ≤ θ j) {k s₀ : ℕ} {F N : CNF n} {c : ℕ}
    {H : Clause n} (hsel : IsSelection θ k F c H) (hL : Ledger θ k s₀ F N) :
    Ledger θ k s₀ (petalStep F c H) (N ∪ petals F c H) ∧ Disjoint (petals F c H) N := by
  have hH1 := hsel.adm.1
  have hHc := hsel.adm.2.1
  have hHne : H.Nonempty := card_pos.1 hH1
  rw [petalStep_eq_insertStep]
  refine ledger_insertStep hL (petals F c H) (c - H.card) c (fun P hP => card_of_mem_petals hP)
    (by omega) (by omega) hsel.le_k ?_ ?_ (flowerCount_lt_of_selection hθ hsel)
  · intro P hP
    obtain ⟨C, hC, rfl⟩ := mem_petals.1 hP
    exact ⟨C, flowerClauses_subset F c H hC, petal_ssubset hHne hC⟩
  · intro D hD1 hDq
    by_cases hex : ∃ P ∈ petals F c H, D ⊆ P
    · obtain ⟨P₀, hP₀, hDP₀⟩ := hex
      obtain ⟨C₀, -, rfl⟩ := mem_petals.1 hP₀
      have hDH : Disjoint D H := by
        rw [Finset.disjoint_left]
        intro l hlD hlH
        exact (mem_sdiff.1 (hDP₀ hlD)).2 hlH
      have hcardHD : (H ∪ D).card = H.card + D.card := by
        rw [card_union_of_disjoint hDH.symm]
      have hna : ¬ Admissible θ F c (H ∪ D) := by
        intro hadm
        have := hsel.h_max (H ∪ D) hadm
        omega
      have hlt := flowerCount_lt_of_not_admissible hθ (by omega) (by omega) hna
      rw [hcardHD] at hlt
      have heq : c - (H.card + D.card) = c - H.card - D.card := by omega
      rw [heq] at hlt
      refine le_trans ?_ hlt.le
      calc (petals F c H |>.filter (fun P => D ⊆ P)).card
          ≤ ((flowerClauses F c (H ∪ D)).image (fun C => C \ H)).card := by
            apply card_le_card
            intro P hP
            rw [mem_filter] at hP
            obtain ⟨C, hC, rfl⟩ := mem_petals.1 hP.1
            obtain ⟨hCF, hCc, hHC⟩ := mem_flowerClauses.1 hC
            refine mem_image.2 ⟨C, mem_flowerClauses.2 ⟨hCF, hCc, union_subset hHC ?_⟩, rfl⟩
            exact hP.2.trans sdiff_subset
        _ ≤ flowerCount F c (H ∪ D) := card_image_le
    · push Not at hex
      have : (petals F c H |>.filter (fun P => D ⊆ P)) = ∅ := by
        apply filter_false_of_mem
        intro P hP
        exact hex P hP
      rw [this, card_empty]
      exact Nat.zero_le _

/-! ## Section 2: Thresholds and Linear New-Clause Counts -/

/-- The growth sequence `γ` behind the IPZ thresholds: `γ_0 = 1`, `γ_1 = 2`, and
`γ_{j+1} = 2 M (j + 2) γ_j ^ 2` for `j ≥ 1`. -/
def gam (M : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | j + 2 => 2 * M * (j + 3) * gam M (j + 1) ^ 2

/-- The IPZ thresholds `θ_0 = 1` and `θ_j = M γ_j` for `j ≥ 1`. -/
def ipzTheta (M : ℕ) (j : ℕ) : ℕ := if j = 0 then 1 else M * gam M j

/-- An elementary positivity fact used for the growth sequence. -/
theorem one_le_two_mul_mul {M j : ℕ} (hM : 1 ≤ M) : 1 ≤ 2 * M * (j + 3) :=
  calc 1 = 1 * 1 * 1 := rfl
    _ ≤ 2 * M * (j + 3) := Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hM) (by omega)

/-- The growth sequence is positive. -/
theorem gam_pos {M : ℕ} (hM : 1 ≤ M) : ∀ j, 1 ≤ gam M j
  | 0 => le_refl 1
  | 1 => by show 1 ≤ 2; norm_num
  | j + 2 => by
    have := gam_pos hM (j + 1)
    simp only [gam]
    have h1 : 1 ≤ gam M (j + 1) ^ 2 := Nat.one_le_pow _ _ this
    have h2 : 1 ≤ 2 * M * (j + 3) := one_le_two_mul_mul hM
    calc 1 = 1 * 1 := rfl
      _ ≤ 2 * M * (j + 3) * gam M (j + 1) ^ 2 := Nat.mul_le_mul h2 h1

/-- From index `1` on, the growth sequence is at least `2`. -/
theorem two_le_gam {M : ℕ} (hM : 1 ≤ M) : ∀ j, 1 ≤ j → 2 ≤ gam M j
  | 0, h => absurd h (by decide)
  | 1, _ => le_refl 2
  | j + 2, _ => by
    have := gam_pos hM (j + 1)
    simp only [gam]
    have h1 : 1 ≤ gam M (j + 1) ^ 2 := Nat.one_le_pow _ _ this
    have h2 : 2 ≤ 2 * M * (j + 3) := by nlinarith
    calc 2 = 2 * 1 := rfl
      _ ≤ 2 * M * (j + 3) * gam M (j + 1) ^ 2 := Nat.mul_le_mul h2 h1

/-- One step of the growth sequence does not decrease it. -/
theorem gam_le_succ {M : ℕ} (hM : 1 ≤ M) : ∀ j, 1 ≤ j → gam M j ≤ gam M (j + 1)
  | 0, h => absurd h (by decide)
  | j + 1, _ => by
    have hg := gam_pos hM (j + 1)
    show gam M (j + 1) ≤ 2 * M * (j + 3) * gam M (j + 1) ^ 2
    have h2 : 1 ≤ 2 * M * (j + 3) := one_le_two_mul_mul hM
    calc gam M (j + 1) = 1 * gam M (j + 1) * 1 := by ring
      _ ≤ 2 * M * (j + 3) * gam M (j + 1) * gam M (j + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) hg
      _ = 2 * M * (j + 3) * gam M (j + 1) ^ 2 := by ring

/-- From index `1` on, the growth sequence is monotone. -/
theorem gam_mono {M : ℕ} (hM : 1 ≤ M) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : gam M i ≤ gam M j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ j hij ih => exact ih.trans (gam_le_succ hM j (hi.trans hij))

/-- The IPZ thresholds away from index `0`. -/
theorem ipzTheta_of_ne {M j : ℕ} (hj : j ≠ 0) : ipzTheta M j = M * gam M j := by
  simp [ipzTheta, hj]

/-- The IPZ thresholds are positive. -/
theorem ipzTheta_pos {M : ℕ} (hM : 1 ≤ M) (j : ℕ) : 1 ≤ ipzTheta M j := by
  unfold ipzTheta
  split_ifs
  · exact le_refl 1
  · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by have := gam_pos hM j; omega))

/-- New clauses have at least one literal, so there are no new empty clauses. -/
theorem slice_zero_eq_empty {θ : ℕ → ℕ} {k s₀ : ℕ} {F N : CNF n} (hL : Ledger θ k s₀ F N) :
    slice N 0 = ∅ := by
  apply filter_false_of_mem
  intro E hE h
  have := (hL.newSize E hE).1
  omega

/-- **Linear new-clause counts.** For the IPZ thresholds, every ledger has at most `γ_j n` new
clauses of width `j`. -/
theorem slice_card_le {M : ℕ} (hM : 1 ≤ M) {k s₀ : ℕ} {F N : CNF n}
    (hL : Ledger (ipzTheta M) k s₀ F N) : ∀ j, (slice N j).card ≤ gam M j * n := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hsplit := card_inter_add_card_sdiff (slice N j) F
  have helim := hL.elim j
  rcases Nat.lt_or_ge j 2 with hj | hj
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [slice_zero_eq_empty hL, card_empty]; exact Nat.zero_le _
    · have hinter : (slice N 1 ∩ F).card ≤ 2 * n * 1 := by
        apply card_le_of_card_eq_one
        intro C hC
        exact (mem_slice.1 (mem_inter.1 hC).1).2
      have hzero : ∑ i ∈ range 1, 2 * ipzTheta M (1 - i) * (slice N i).card = 0 := by
        simp [slice_zero_eq_empty hL]
      simp only [gam]
      omega
  · -- Width `j ≥ 2`.
    set g := gam M (j - 1) with hg
    have hg2 : 2 ≤ g := two_le_gam hM (j - 1) (by omega)
    have hθj : ipzTheta M (j - 1) = M * g := ipzTheta_of_ne (by omega)
    -- Current new width-`j` clauses: occurrence counting.
    have hinter : (slice N j ∩ F).card ≤ 2 * n * (2 * (M * g)) := by
      apply card_le_of_occurrence_bound
      · intro C hC
        have := (mem_slice.1 (mem_inter.1 hC).1).2
        exact card_pos.1 (by omega)
      · intro l
        have hocc := hL.occ {l} (by rw [card_singleton]) j (by rw [card_singleton]; omega)
        rw [card_singleton, hθj] at hocc
        refine le_trans (card_le_card ?_) hocc.le
        intro E hE
        rw [mem_filter, mem_inter, mem_slice] at hE
        rw [mem_filter, mem_inter]
        exact ⟨⟨hE.1.2, hE.1.1.1⟩, hE.1.1.2, singleton_subset_iff.2 hE.2⟩
    -- Deleted new width-`j` clauses: the elimination bound.
    have hterm : ∀ i ∈ range j, 2 * ipzTheta M (j - i) * (slice N i).card ≤ 2 * (M * g) * (g * n) := by
      intro i hi
      rw [mem_range] at hi
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · subst hi0
        rw [slice_zero_eq_empty hL, card_empty, mul_zero]
        exact Nat.zero_le _
      · have hθ : ipzTheta M (j - i) ≤ M * g := by
          rw [ipzTheta_of_ne (by omega)]
          exact Nat.mul_le_mul_left _ (gam_mono hM (by omega) (by omega))
        have hs : (slice N i).card ≤ g * n :=
          (ih i hi).trans (Nat.mul_le_mul_right _ (gam_mono hM hi0 (by omega)))
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hθ) hs
    have hsum := sum_le_sum hterm
    rw [sum_const, card_range, smul_eq_mul] at hsum
    -- Combine with the recursion for `γ_j`.
    have hgj : gam M j = 2 * M * (j + 1) * g ^ 2 := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      simp only [gam, hg]
      congr 1
    have key : 2 * n * (2 * (M * g)) + j * (2 * (M * g) * (g * n)) ≤ gam M j * n := by
      rw [hgj]
      have : 2 * n * (2 * (M * g)) ≤ 2 * (M * g) * (g * n) := by
        have : 2 * n * (2 * (M * g)) = 2 * (M * 2) * n * g := by ring
        rw [this]
        calc 2 * (M * 2) * n * g ≤ 2 * (M * g) * n * g :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
                (Nat.mul_le_mul_left _ hg2)))
          _ = 2 * (M * g) * (g * n) := by ring
      calc 2 * n * (2 * (M * g)) + j * (2 * (M * g) * (g * n))
          ≤ 2 * (M * g) * (g * n) + j * (2 * (M * g) * (g * n)) := Nat.add_le_add_right this _
        _ = 2 * M * (j + 1) * g ^ 2 * n := by ring
    omega

/-- Every new clause has width below `k`, so the new clauses are the union of the slices
`j < k`. -/
theorem card_eq_sum_slices {θ : ℕ → ℕ} {k s₀ : ℕ} {F N : CNF n} (hL : Ledger θ k s₀ F N) :
    N.card = ∑ j ∈ range k, (slice N j).card :=
  card_eq_sum_card_fiberwise (fun E hE => mem_range.2 (hL.newSize E hE).2)

/-- The step budget `T = (∑_{j<k} γ_j) n`. -/
def tmax (M k n : ℕ) : ℕ := (∑ j ∈ range k, gam M j) * n

/-- **Step bound.** Every ledger has at most `T` new clauses. -/
theorem card_le_tmax {M : ℕ} (hM : 1 ≤ M) {k s₀ : ℕ} {F N : CNF n}
    (hL : Ledger (ipzTheta M) k s₀ F N) : N.card ≤ tmax M k n := by
  rw [card_eq_sum_slices hL, tmax, sum_mul]
  exact sum_le_sum (fun j _ => slice_card_le hM hL j)

/-- The petal-step potential `ρ(N) = ∑_{j<k} ⌊|N_j| / θ_j⌋`. -/
def rho (θ : ℕ → ℕ) (k : ℕ) (N : CNF n) : ℕ := ∑ j ∈ range k, (slice N j).card / θ j

/-- The petal budget `R = k ⌊n / M⌋`. -/
def rmax (M k n : ℕ) : ℕ := k * (n / M)

/-- **Petal-step bound.** Every ledger has potential at most `R`. -/
theorem rho_le_rmax {M : ℕ} (hM : 1 ≤ M) {k s₀ : ℕ} {F N : CNF n}
    (hL : Ledger (ipzTheta M) k s₀ F N) : rho (ipzTheta M) k N ≤ rmax M k n := by
  unfold rho rmax
  rw [← card_range k, ← smul_eq_mul, ← sum_const, card_range]
  apply sum_le_sum
  intro j _
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [slice_zero_eq_empty hL, card_empty, Nat.zero_div]
    exact Nat.zero_le _
  · rw [ipzTheta_of_ne (by omega)]
    have hg := gam_pos hM j
    calc (slice N j).card / (M * gam M j) ≤ (gam M j * n) / (M * gam M j) :=
          Nat.div_le_div_right (slice_card_le hM hL j)
      _ = n / M := by
          rw [mul_comm M (gam M j)]
          exact Nat.mul_div_mul_left n M (by omega)

/-- The potential is monotone in the set of new clauses. -/
theorem rho_mono {θ : ℕ → ℕ} {k : ℕ} {N N' : CNF n} (h : N ⊆ N') : rho θ k N ≤ rho θ k N' :=
  sum_le_sum (fun j _ => Nat.div_le_div_right (card_le_card (slice_mono h j)))

/-! ## Section 3: Counting Leaves -/

/-- The binomial tail `∑_{r ≤ R} (T choose r)`. -/
def binomTail (T R : ℕ) : ℕ := ∑ r ∈ range (R + 1), T.choose r

/-- The binomial tail is at least `1`. -/
theorem one_le_binomTail (T R : ℕ) : 1 ≤ binomTail T R := by
  unfold binomTail
  rw [sum_range_succ']
  simp

/-- The binomial tail is monotone in both arguments. -/
theorem binomTail_mono {T T' R R' : ℕ} (hT : T ≤ T') (hR : R ≤ R') :
    binomTail T R ≤ binomTail T' R' := by
  unfold binomTail
  calc ∑ r ∈ range (R + 1), T.choose r ≤ ∑ r ∈ range (R + 1), T'.choose r :=
        sum_le_sum (fun r _ => Nat.choose_le_choose r hT)
    _ ≤ ∑ r ∈ range (R' + 1), T'.choose r :=
        sum_le_sum_of_subset (range_subset_range.2 (by omega))

/-- Pascal's rule for the binomial tail. -/
theorem binomTail_succ_succ (T R : ℕ) :
    binomTail (T + 1) (R + 1) = binomTail T (R + 1) + binomTail T R := by
  unfold binomTail
  rw [sum_range_succ' (fun r => (T + 1).choose r), sum_range_succ' (fun r => T.choose r)]
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, sum_add_distrib]
  ring

/-- **Leaf count along ledgers.** A node whose ledger has `|N|` new clauses and potential
`ρ(N)` has at most `binomTail (T - |N|) (R - ρ(N))` leaves below it. -/
theorem length_sparsifyAux_le {M : ℕ} (hM : 1 ≤ M) {k s₀ : ℕ} :
    ∀ (fuel : ℕ) (F N : CNF n), Ledger (ipzTheta M) k s₀ F N →
      (sparsifyAux (ipzTheta M) k fuel F).length ≤
        binomTail (tmax M k n - N.card) (rmax M k n - rho (ipzTheta M) k N) := by
  have hθ := ipzTheta_pos hM
  intro fuel
  induction fuel with
  | zero =>
    intro F N _
    rw [sparsifyAux_zero, List.length_singleton]
    exact one_le_binomTail _ _
  | succ fuel ih =>
    intro F N hL
    cases hsel : select (ipzTheta M) k F with
    | none =>
      rw [sparsifyAux_succ_none hsel, List.length_singleton]
      exact one_le_binomTail _ _
    | some p =>
      obtain ⟨c, H⟩ := p
      have hspec := select_some_spec hsel
      rw [sparsifyAux_succ_some hsel, List.length_append]
      obtain ⟨hL1, hHN⟩ := ledger_heartStep hθ hspec hL
      obtain ⟨hL2, hdisj⟩ := ledger_petalStep hθ hspec hL
      have hc1 : (insert H N).card = N.card + 1 := card_insert_of_notMem hHN
      have hc2 : (N ∪ petals F c H).card = N.card + (petals F c H).card :=
        card_union_of_disjoint hdisj.symm
      have hP1 : ipzTheta M (c - H.card) ≤ (petals F c H).card := by
        rw [card_petals]; exact hspec.adm.2.2.2
      have hPpos : 1 ≤ (petals F c H).card := (hθ _).trans hP1
      have hT1 := card_le_tmax hM hL1
      have hT2 := card_le_tmax hM hL2
      have hR1 : rho (ipzTheta M) k N ≤ rho (ipzTheta M) k (insert H N) :=
        rho_mono (subset_insert H N)
      -- A petal step raises the potential by at least one.
      have hR2 : rho (ipzTheta M) k N + 1 ≤ rho (ipzTheta M) k (N ∪ petals F c H) := by
        set q := c - H.card with hq
        have hqk : q ∈ range k := mem_range.2 (by
          have := hspec.adm.1; have := hspec.adm.2.1; have := hspec.le_k; omega)
        unfold rho
        rw [← sum_erase_add _ _ hqk, ← sum_erase_add _ _ hqk, add_assoc]
        apply Nat.add_le_add
        · exact sum_le_sum (fun j _ => Nat.div_le_div_right
            (card_le_card (slice_mono subset_union_left j)))
        · have hsl : (slice (N ∪ petals F c H) q).card = (slice N q).card + (petals F c H).card := by
            have hsplit : slice (N ∪ petals F c H) q = slice N q ∪ slice (petals F c H) q :=
              filter_union _ _ _
            have hall : slice (petals F c H) q = petals F c H := by
              apply filter_true_of_mem
              intro P hP
              exact card_of_mem_petals hP
            have hdj : Disjoint (slice N q) (petals F c H) :=
              disjoint_of_subset_left (filter_subset _ _) hdisj.symm
            rw [hsplit, hall, card_union_of_disjoint hdj]
          rw [hsl, ← Nat.add_div_right _ (hθ q)]
          exact Nat.div_le_div_right (by omega)
      have hRm2 := rho_le_rmax hM hL2
      have IH1 := ih _ _ hL1
      have IH2 := ih _ _ hL2
      obtain ⟨T', hT'⟩ : ∃ T', tmax M k n - N.card = T' + 1 := ⟨tmax M k n - N.card - 1, by omega⟩
      obtain ⟨R', hR'⟩ : ∃ R', rmax M k n - rho (ipzTheta M) k N = R' + 1 :=
        ⟨rmax M k n - rho (ipzTheta M) k N - 1, by omega⟩
      rw [hT', hR', binomTail_succ_succ]
      apply Nat.add_le_add
      · exact IH1.trans (binomTail_mono (by omega) (by omega))
      · exact IH2.trans (binomTail_mono (by omega) (by omega))

/-! ## Section 4: Elementary Estimates for the Binomial Tail -/

/-- `∑_{r ≤ R} (T choose r) · a ^ T ≤ a ^ R (a + 1) ^ T` for `a ≥ 1`. -/
theorem binomTail_mul_pow_le {a : ℕ} (ha : 1 ≤ a) (T R : ℕ) :
    binomTail T R * a ^ T ≤ a ^ R * (a + 1) ^ T := by
  unfold binomTail
  rw [sum_mul]
  have hexp : (a + 1) ^ T = ∑ r ∈ range (T + 1), T.choose r * a ^ (T - r) := by
    rw [add_comm, add_pow]
    refine sum_congr rfl (fun r _ => ?_)
    rw [one_pow, one_mul, mul_comm, Nat.cast_id]
  rw [hexp, mul_sum]
  calc ∑ r ∈ range (R + 1), T.choose r * a ^ T
      = ∑ r ∈ (range (R + 1)).filter (· ≤ T), T.choose r * a ^ T := by
        rw [sum_filter_of_ne]
        intro r _ hne
        by_contra hrT
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul] at hne
        exact hne rfl
    _ ≤ ∑ r ∈ (range (R + 1)).filter (· ≤ T), a ^ R * (T.choose r * a ^ (T - r)) := by
        apply sum_le_sum
        intro r hr
        rw [mem_filter, mem_range] at hr
        have : a ^ T ≤ a ^ R * a ^ (T - r) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right ha (by omega)
        calc T.choose r * a ^ T ≤ T.choose r * (a ^ R * a ^ (T - r)) := Nat.mul_le_mul_left _ this
          _ = a ^ R * (T.choose r * a ^ (T - r)) := by ring
    _ ≤ ∑ r ∈ range (T + 1), a ^ R * (T.choose r * a ^ (T - r)) := by
        apply sum_le_sum_of_subset
        intro r hr
        rw [mem_filter] at hr
        exact mem_range.2 (by omega)

/-- `(a + 1) ^ a ≤ 3 a ^ a` for `a ≥ 1`, from `(1 + 1 / a) ^ a ≤ e < 3`. -/
theorem succ_pow_self_le {a : ℕ} (ha : 1 ≤ a) : (a + 1) ^ a ≤ 3 * a ^ a := by
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : ((a : ℝ) + 1) ^ a = (a : ℝ) ^ a * (1 + 1 / (a : ℝ)) ^ a := by
    rw [← mul_pow]
    congr 1
    field_simp
  have h2 : (1 + 1 / (a : ℝ)) ^ a ≤ Real.exp 1 := by
    have hle : 1 + 1 / (a : ℝ) ≤ Real.exp (1 / (a : ℝ)) := by
      have := Real.add_one_le_exp (1 / (a : ℝ)); linarith
    calc (1 + 1 / (a : ℝ)) ^ a ≤ Real.exp (1 / (a : ℝ)) ^ a :=
          pow_le_pow_left₀ (by positivity) hle a
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h4 : ((a : ℝ) + 1) ^ a ≤ 3 * (a : ℝ) ^ a := by
    rw [h1]
    have hpow : (0 : ℝ) ≤ (a : ℝ) ^ a := by positivity
    nlinarith
  exact_mod_cast h4

/-- If `T ≤ a s` then `(a + 1) ^ T ≤ 3 ^ s a ^ T` (for `a ≥ 1`). -/
theorem succ_pow_le_of_le_mul {a T s : ℕ} (ha : 1 ≤ a) (hT : T ≤ a * s) :
    (a + 1) ^ T ≤ 3 ^ s * a ^ T := by
  have hpos : 0 < a ^ (a * s - T) := pow_pos (by omega) _
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc (a + 1) ^ T * a ^ (a * s - T) ≤ (a + 1) ^ T * (a + 1) ^ (a * s - T) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = ((a + 1) ^ a) ^ s := by rw [← pow_add, ← pow_mul]; congr 1; omega
    _ ≤ (3 * a ^ a) ^ s := Nat.pow_le_pow_left (succ_pow_self_le ha) s
    _ = 3 ^ s * a ^ T * a ^ (a * s - T) := by
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
        congr 2
        omega

/-- `∑_{r ≤ R} (T choose r) ≤ a ^ R 3 ^ s` whenever `T ≤ a s` and `a ≥ 1`. -/
theorem binomTail_le_pow {a T R s : ℕ} (ha : 1 ≤ a) (hT : T ≤ a * s) :
    binomTail T R ≤ a ^ R * 3 ^ s := by
  have hpos : 0 < a ^ T := pow_pos (by omega) _
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc binomTail T R * a ^ T ≤ a ^ R * (a + 1) ^ T := binomTail_mul_pow_le ha T R
    _ ≤ a ^ R * (3 ^ s * a ^ T) := Nat.mul_le_mul_left _ (succ_pow_le_of_le_mul ha hT)
    _ = a ^ R * 3 ^ s * a ^ T := by ring

/-! ## Section 5: Explicit Parameters -/

/-- `16 V ^ 2 ≤ 2 ^ (4 V)` for `V ≥ 1`. -/
theorem sixteen_sq_le_two_pow {V : ℕ} (hV : 1 ≤ V) : 16 * V ^ 2 ≤ 2 ^ (4 * V) := by
  induction V, hV using Nat.le_induction with
  | base => decide
  | succ V hV ih =>
    rw [show 4 * (V + 1) = 4 * V + 4 by ring, pow_add]
    nlinarith

/-- The auxiliary size parameter `V(k, d) = d (2 ^ k + 1) (k + 1)`. -/
def ipzV (k d : ℕ) : ℕ := d * (2 ^ k + 1) * (k + 1)

/-- The IPZ threshold scale `M(k, d) = 2 ^ (4 V(k, d))`. -/
def ipzM (k d : ℕ) : ℕ := 2 ^ (4 * ipzV k d)

/-- The scale `M(k, d)` is positive. -/
theorem one_le_ipzM (k d : ℕ) : 1 ≤ ipzM k d := Nat.one_le_two_pow

/-- The exponent `g(k, d) = (4 V + k + 1)(2 ^ k + 1)` with `2 M T / n ≤ 2 ^ g`. -/
def ipzG (k d : ℕ) : ℕ := (4 * ipzV k d + k + 1) * (2 ^ k + 1)

/-- Doubly exponential bound `γ_j ≤ Q ^ (2 ^ j - 1)` with `Q = 2 M (k + 1)`, for `j ≤ k`. -/
theorem gam_le_pow {M k : ℕ} (hM : 1 ≤ M) : ∀ j, j ≤ k → gam M j ≤ (2 * M * (k + 1)) ^ (2 ^ j - 1)
  | 0, _ => by simp [gam]
  | 1, _ => by
    simp only [gam, pow_one, Nat.add_one_sub_one]
    nlinarith
  | j + 2, hj => by
    have ih := gam_le_pow (k := k) hM (j + 1) (by omega)
    simp only [gam]
    have hx : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    have hexp : 2 ^ (j + 2) - 1 = 1 + 2 * (2 ^ (j + 1) - 1) := by
      rw [pow_succ]; omega
    rw [hexp, pow_add, pow_one]
    apply Nat.mul_le_mul
    · exact Nat.mul_le_mul_left _ (by omega)
    · rw [mul_comm 2 (2 ^ (j + 1) - 1), pow_mul]
      exact Nat.pow_le_pow_left ih 2

/-- **Parameter inequality (P1).** `2 M (∑_{j<k} γ_j) ≤ 2 ^ g` for `M = M(k, d)`. -/
theorem two_mul_sum_gam_le (k d : ℕ) :
    2 * ipzM k d * (∑ j ∈ range k, gam (ipzM k d) j) ≤ 2 ^ ipzG k d := by
  set M := ipzM k d with hMdef
  have hM := one_le_ipzM k d
  set Q := 2 * M * (k + 1) with hQ
  have hQ1 : 1 ≤ Q :=
    calc 1 = 1 * 1 * 1 := rfl
      _ ≤ 2 * M * (k + 1) := Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hM) (by omega)
  have hsum : ∑ j ∈ range k, gam M j ≤ k * Q ^ (2 ^ k) := by
    rw [← card_range k, ← smul_eq_mul, ← sum_const, card_range]
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    refine (gam_le_pow hM j hj.le).trans (Nat.pow_le_pow_right hQ1 ?_)
    have : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hj.le
    exact le_trans (Nat.sub_le _ _) this
  have hk2 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have hQle : Q ≤ 2 ^ (4 * ipzV k d + k + 1) := by
    rw [hQ, hMdef, ipzM]
    calc 2 * 2 ^ (4 * ipzV k d) * (k + 1) ≤ 2 * 2 ^ (4 * ipzV k d) * 2 ^ k :=
          Nat.mul_le_mul_left _ hk2
      _ = 2 ^ (4 * ipzV k d + k + 1) := by ring
  calc 2 * M * (∑ j ∈ range k, gam M j) ≤ 2 * M * (k * Q ^ (2 ^ k)) := Nat.mul_le_mul_left _ hsum
    _ = (2 * M * k) * Q ^ (2 ^ k) := by ring
    _ ≤ Q * Q ^ (2 ^ k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = Q ^ (2 ^ k + 1) := by ring
    _ ≤ (2 ^ (4 * ipzV k d + k + 1)) ^ (2 ^ k + 1) := Nat.pow_le_pow_left hQle _
    _ = 2 ^ ipzG k d := by rw [← pow_mul]; rfl

/-- **Parameter inequality (P2).** `d (g k + 2) ≤ M` for `M = M(k, d)` and `d ≥ 1`. -/
theorem d_mul_le_ipzM {k d : ℕ} (hd : 1 ≤ d) : d * (ipzG k d * k + 2) ≤ ipzM k d := by
  set V := ipzV k d with hV
  have hV1 : 1 ≤ V := by
    rw [hV, ipzV]
    calc 1 = 1 * 1 * 1 := rfl
      _ ≤ d * (2 ^ k + 1) * (k + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hd (Nat.le_add_left 1 _)) (by omega)
  have hk1 : k + 1 ≤ V := by
    rw [hV, ipzV]
    calc k + 1 = 1 * 1 * (k + 1) := by ring
      _ ≤ d * (2 ^ k + 1) * (k + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hd (Nat.le_add_left 1 _))
  have h2d : 2 * d ≤ V := by
    rw [hV, ipzV]
    have : 2 ≤ 2 ^ k + 1 := Nat.add_le_add_right Nat.one_le_two_pow 1
    calc 2 * d = d * 2 * 1 := by ring
      _ ≤ d * (2 ^ k + 1) * (k + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ this) (by omega)
  have hdk : d * (2 ^ k + 1) * k ≤ V := by
    rw [hV, ipzV]; exact Nat.mul_le_mul_left _ (by omega)
  have hexp : d * (ipzG k d * k + 2) = d * (2 ^ k + 1) * k * (4 * V + k + 1) + 2 * d := by
    rw [ipzG, ← hV]; ring
  rw [hexp, ipzM, ← hV]
  have h16 := sixteen_sq_le_two_pow hV1
  calc d * (2 ^ k + 1) * k * (4 * V + k + 1) + 2 * d ≤ V * (4 * V + V) + V :=
        Nat.add_le_add (Nat.mul_le_mul hdk (by omega)) h2d
    _ ≤ 16 * V ^ 2 := by nlinarith
    _ ≤ 2 ^ (4 * V) := h16

/-- **Leaf-count arithmetic.** `binomTail (T, R) ^ d ≤ 2 ^ n` for the IPZ budgets
`T = tmax`, `R = rmax` at scale `M(k, d)`. -/
theorem binomTail_pow_le {k d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    binomTail (tmax (ipzM k d) k n) (rmax (ipzM k d) k n) ^ d ≤ 2 ^ n := by
  set M := ipzM k d with hMdef
  have hM := one_le_ipzM k d
  set q := n / M with hq
  rcases Nat.eq_zero_or_pos q with hq0 | hq0
  · have : rmax M k n = 0 := by rw [rmax, ← hq, hq0, mul_zero]
    rw [this]
    unfold binomTail
    simp only [zero_add, range_one, sum_singleton, Nat.choose_zero_right, one_pow]
    exact Nat.one_le_two_pow
  · set G := ∑ j ∈ range k, gam M j with hG
    set a := 2 ^ ipzG k d with ha
    have ha1 : 1 ≤ a := Nat.one_le_two_pow
    have hnM : n < M * (q + 1) := by
      rw [hq]; exact Nat.lt_mul_div_succ n (by omega)
    have hT : tmax M k n ≤ a * q := by
      rw [tmax, ← hG]
      have hP1 := two_mul_sum_gam_le k d
      rw [← hMdef, ← hG] at hP1
      calc G * n ≤ G * (M * (q + 1)) := Nat.mul_le_mul_left _ hnM.le
        _ ≤ G * (M * (2 * q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = (2 * M * G) * q := by ring
        _ ≤ a * q := Nat.mul_le_mul_right _ hP1
    have hbt := binomTail_le_pow (R := rmax M k n) ha1 hT
    have hpow : a ^ rmax M k n * 3 ^ q ≤ 2 ^ ((ipzG k d * k + 2) * q) := by
      rw [rmax, ← hq, ha, ← pow_mul]
      have h3 : 3 ^ q ≤ 4 ^ q := Nat.pow_le_pow_left (by norm_num) q
      calc 2 ^ (ipzG k d * (k * q)) * 3 ^ q ≤ 2 ^ (ipzG k d * (k * q)) * 4 ^ q :=
            Nat.mul_le_mul_left _ h3
        _ = 2 ^ ((ipzG k d * k + 2) * q) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
            congr 1
            ring
    have hP2 := d_mul_le_ipzM (k := k) hd
    rw [← hMdef] at hP2
    have hqn : M * q ≤ n := by rw [hq]; exact Nat.mul_div_le n M
    calc binomTail (tmax M k n) (rmax M k n) ^ d ≤ (2 ^ ((ipzG k d * k + 2) * q)) ^ d :=
          Nat.pow_le_pow_left (hbt.trans hpow) d
      _ = 2 ^ (d * (ipzG k d * k + 2) * q) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (M * q) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hP2)
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hqn

/-! ## Section 6: Sparse Leaves and the Sparsification Lemma -/

/-- **Clause count of a sparsified formula.** A `k`-CNF with no admissible flower of width
`≤ k` (thresholds with `θ_0 ≥ 1`) has at most `1 + 2 n ∑_{j<k} θ_j` clauses. -/
theorem card_le_of_select_none {θ : ℕ → ℕ} (hθ : ∀ j, 1 ≤ θ j) {k : ℕ} {F : CNF n}
    (hF : IsKCNF k F) (h : select θ k F = none) :
    F.card ≤ (2 * ∑ j ∈ range k, θ j) * n + 1 := by
  have hna := select_none_spec h
  have hsplit : F.card = ∑ j ∈ range (k + 1), (slice F j).card :=
    card_eq_sum_card_fiberwise (fun C hC => mem_range.2 (Nat.lt_succ_of_le (hF C hC)))
  have hterm : ∀ j ∈ range (k + 1), (slice F j).card ≤
      if j = 0 then 1 else 2 * n * θ (j - 1) := by
    intro j hj
    rw [mem_range] at hj
    split_ifs with hj0
    · subst hj0
      rw [card_le_one]
      intro C hC D hD
      rw [card_eq_zero.1 (mem_slice.1 hC).2, card_eq_zero.1 (mem_slice.1 hD).2]
    · rcases Nat.lt_or_ge j 2 with hj2 | hj2
      · have hj1 : j = 1 := by omega
        subst hj1
        calc (slice F 1).card ≤ 2 * n * 1 := card_le_of_card_eq_one (fun C hC => (mem_slice.1 hC).2)
          _ ≤ 2 * n * θ (1 - 1) := Nat.mul_le_mul_left _ (hθ _)
      · apply card_le_of_occurrence_bound
        · intro C hC
          exact card_pos.1 (by rw [(mem_slice.1 hC).2]; omega)
        · intro l
          have hlt := flowerCount_lt_of_not_admissible hθ (by rw [card_singleton])
            (by rw [card_singleton]; omega) (hna j (by omega) {l})
          rw [card_singleton] at hlt
          refine le_trans (card_le_card ?_) hlt.le
          intro C hC
          rw [mem_filter, mem_slice] at hC
          exact mem_flowerClauses.2 ⟨hC.1.1, hC.1.2, singleton_subset_iff.2 hC.2⟩
  rw [hsplit]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_range_succ']
  simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ite_true]
  apply Nat.add_le_add_right
  refine le_of_eq ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl (fun j _ => by ring)

/-- **Budget sufficiency.** If the budget covers the remaining step allowance, every leaf below
a node with a ledger has no admissible flower. -/
theorem select_none_of_mem_sparsifyAux {M : ℕ} (hM : 1 ≤ M) {k s₀ : ℕ} :
    ∀ (fuel : ℕ) (F N : CNF n), Ledger (ipzTheta M) k s₀ F N → tmax M k n + 1 ≤ N.card + fuel →
      ∀ ψ ∈ sparsifyAux (ipzTheta M) k fuel F, select (ipzTheta M) k ψ = none ∧ IsKCNF k ψ := by
  have hθ := ipzTheta_pos hM
  intro fuel
  induction fuel with
  | zero =>
    intro F N hL hfuel
    have := card_le_tmax hM hL
    omega
  | succ fuel ih =>
    intro F N hL hfuel ψ hψ
    cases hsel : select (ipzTheta M) k F with
    | none =>
      rw [sparsifyAux_succ_none hsel, List.mem_singleton] at hψ
      subst hψ
      exact ⟨hsel, hL.kcnf⟩
    | some p =>
      obtain ⟨c, H⟩ := p
      have hspec := select_some_spec hsel
      rw [sparsifyAux_succ_some hsel, List.mem_append] at hψ
      obtain ⟨hL1, hHN⟩ := ledger_heartStep hθ hspec hL
      obtain ⟨hL2, hdisj⟩ := ledger_petalStep hθ hspec hL
      rcases hψ with hψ | hψ
      · refine ih _ _ hL1 ?_ ψ hψ
        rw [card_insert_of_notMem hHN]; omega
      · refine ih _ _ hL2 ?_ ψ hψ
        have hPpos : 1 ≤ (petals F c H).card := by
          rw [card_petals]; exact (hθ _).trans hspec.adm.2.2.2
        rw [card_union_of_disjoint hdisj.symm]; omega

/-- The IPZ thresholds for width `k` and `ε = 1 / d`. -/
def ipzThresholds (k d : ℕ) : ℕ → ℕ := ipzTheta (ipzM k d)

/-- The IPZ recursion budget `T + 1`. -/
def ipzFuel (k d n : ℕ) : ℕ := tmax (ipzM k d) k n + 1

/-- The IPZ clause-density constant `C(k, d) = 2 ∑_{j<k} θ_j`. -/
def ipzClauseConst (k d : ℕ) : ℕ := 2 * ∑ j ∈ range k, ipzThresholds k d j

/-- The IPZ sparsification algorithm with explicit parameters for width `k` and `ε = 1 / d`. -/
def ipzSparsify (k d : ℕ) (φ : CNF n) : List (CNF n) :=
  sparsify (ipzThresholds k d) k (ipzFuel k d n) φ

/-- **Leaf sparsity.** Every leaf of `ipzSparsify k d φ` for a `k`-CNF `φ` over `n` variables is a
`k`-CNF over the same variables with at most `C(k, d) * n + 1` clauses (for every `d`). -/
theorem ipz_sparsify_leaf (k d : ℕ) (φ : CNF n) (hφ : IsKCNF k φ) :
    ∀ ψ ∈ ipzSparsify k d φ, IsKCNF k ψ ∧ ψ.card ≤ ipzClauseConst k d * n + 1 := by
  have hM := one_le_ipzM k d
  have hθ := ipzTheta_pos hM
  have hL := ledger_root hθ hφ
  intro ψ hψ
  obtain ⟨hnone, hk⟩ := select_none_of_mem_sparsifyAux hM (ipzFuel k d n) (reduce φ) ∅ hL
    (by simp [ipzFuel]) ψ hψ
  exact ⟨hk, card_le_of_select_none hθ hk hnone⟩

/-- **Leaf count.** `ipzSparsify k d φ` has at most `2 ^ (n / d)` leaves for `d ≥ 1`, stated as
`leaves ^ d ≤ 2 ^ n`. -/
theorem ipz_sparsify_length (k d : ℕ) (hd : 1 ≤ d) (φ : CNF n) (hφ : IsKCNF k φ) :
    (ipzSparsify k d φ).length ^ d ≤ 2 ^ n := by
  have hM := one_le_ipzM k d
  have hθ := ipzTheta_pos hM
  have hL := ledger_root hθ hφ
  have hlen := length_sparsifyAux_le hM (ipzFuel k d n) (reduce φ) ∅ hL
  simp only [card_empty, Nat.sub_zero] at hlen
  have hrho : rho (ipzTheta (ipzM k d)) k (∅ : CNF n) = 0 := by simp [rho, slice]
  rw [hrho, Nat.sub_zero] at hlen
  exact (Nat.pow_le_pow_left hlen d).trans (binomTail_pow_le hd n)

/-- **The Impagliazzo–Paturi–Zane Sparsification Lemma.** For every width `k`, every `d ≥ 1`,
and every `k`-CNF `φ` over `n` variables, the explicit algorithm `ipzSparsify k d` returns a
list of leaves such that
1. there are at most `2 ^ (n / d)` leaves, stated as `leaves ^ d ≤ 2 ^ n`;
2. every leaf is a `k`-CNF over the same variables with at most `C(k, d) * n + 1` clauses;
3. an assignment satisfies `φ` iff it satisfies some leaf. -/
theorem ipz_sparsification_lemma (k d : ℕ) (hd : 1 ≤ d) (φ : CNF n) (hφ : IsKCNF k φ) :
    (ipzSparsify k d φ).length ^ d ≤ 2 ^ n ∧
    (∀ ψ ∈ ipzSparsify k d φ, IsKCNF k ψ ∧ ψ.card ≤ ipzClauseConst k d * n + 1) ∧
    (∀ σ : Assignment n, cnfHolds σ φ ↔ ∃ ψ ∈ ipzSparsify k d φ, cnfHolds σ ψ) :=
  ⟨ipz_sparsify_length k d hd φ hφ, ipz_sparsify_leaf k d φ hφ,
    fun σ => sparsify_holds_iff _ _ _ σ φ⟩

/-- **Satisfiability form.** `φ` is satisfiable iff some of the at most `2 ^ (n / d)` sparse
leaves is satisfiable. -/
theorem ipz_sparsify_sat_iff (k d : ℕ) (φ : CNF n) :
    Satisfiable φ ↔ ∃ ψ ∈ ipzSparsify k d φ, Satisfiable ψ :=
  sparsify_sat_iff _ _ _ φ

/-! ## Section 7: Work Bound for the Branching Tree -/

/-- The formulas at all nodes of the branching tree (in preorder). -/
def nodeFormulas (θ : ℕ → ℕ) (k : ℕ) : ℕ → CNF n → List (CNF n)
  | 0, F => [F]
  | fuel + 1, F =>
    match select θ k F with
    | none => [F]
    | some (c, H) => F :: (nodeFormulas θ k fuel (heartStep F H) ++
        nodeFormulas θ k fuel (petalStep F c H))

/-- A binary branching tree with `L` leaves has `2 L - 1` nodes. -/
theorem nodeFormulas_length (θ : ℕ → ℕ) (k : ℕ) :
    ∀ (fuel : ℕ) (F : CNF n),
      (nodeFormulas θ k fuel F).length + 1 = 2 * (sparsifyAux θ k fuel F).length := by
  intro fuel
  induction fuel with
  | zero => intro F; simp [nodeFormulas, sparsifyAux_zero]
  | succ fuel ih =>
    intro F
    cases hsel : select θ k F with
    | none => simp [nodeFormulas, hsel, sparsifyAux_succ_none hsel]
    | some p =>
      obtain ⟨c, H⟩ := p
      simp only [nodeFormulas, hsel, sparsifyAux_succ_some hsel, List.length_cons,
        List.length_append]
      have h1 := ih (heartStep F H)
      have h2 := ih (petalStep F c H)
      omega

/-- Every node formula below a node with a ledger is a `k`-CNF with at most `s₀ + T` clauses. -/
theorem nodeFormulas_card_le {M : ℕ} (hM : 1 ≤ M) {k s₀ : ℕ} :
    ∀ (fuel : ℕ) (F N : CNF n), Ledger (ipzTheta M) k s₀ F N →
      ∀ G ∈ nodeFormulas (ipzTheta M) k fuel F, IsKCNF k G ∧ G.card ≤ s₀ + tmax M k n := by
  have hθ := ipzTheta_pos hM
  intro fuel
  induction fuel with
  | zero =>
    intro F N hL G hG
    rw [nodeFormulas, List.mem_singleton] at hG
    subst hG
    exact ⟨hL.kcnf, hL.size.trans (Nat.add_le_add_left (card_le_tmax hM hL) _)⟩
  | succ fuel ih =>
    intro F N hL G hG
    have hroot : IsKCNF k F ∧ F.card ≤ s₀ + tmax M k n :=
      ⟨hL.kcnf, hL.size.trans (Nat.add_le_add_left (card_le_tmax hM hL) _)⟩
    cases hsel : select (ipzTheta M) k F with
    | none =>
      simp only [nodeFormulas, hsel, List.mem_singleton] at hG
      subst hG
      exact hroot
    | some p =>
      obtain ⟨c, H⟩ := p
      have hspec := select_some_spec hsel
      simp only [nodeFormulas, hsel, List.mem_cons, List.mem_append] at hG
      rcases hG with rfl | hG | hG
      · exact hroot
      · exact ih _ _ (ledger_heartStep hθ hspec hL).1 G hG
      · exact ih _ _ (ledger_petalStep hθ hspec hL).1 G hG

/-- **Work bound.** The branching tree of `ipzSparsify k d φ` has fewer than `2 · 2 ^ (n / d)`
nodes (precisely `2 L - 1` nodes for `L ≤ 2 ^ (n / d)` leaves), and every node formula is a
`k`-CNF with at most `|φ| + T` clauses, where `T = (∑_{j<k} γ_j) n` is linear in `n`. Each node
performs one call of `select` and one branching step, which are polynomial in the node size. -/
theorem ipz_work_bound (k d : ℕ) (φ : CNF n) (hφ : IsKCNF k φ) :
    (nodeFormulas (ipzThresholds k d) k (ipzFuel k d n) (reduce φ)).length + 1 =
      2 * (ipzSparsify k d φ).length ∧
    ∀ G ∈ nodeFormulas (ipzThresholds k d) k (ipzFuel k d n) (reduce φ),
      IsKCNF k G ∧ G.card ≤ φ.card + tmax (ipzM k d) k n := by
  have hM := one_le_ipzM k d
  exact ⟨nodeFormulas_length _ _ _ _,
    nodeFormulas_card_le hM _ _ ∅ (ledger_root (ipzTheta_pos hM) hφ)⟩

end PNP.IPZSparsificationLemmaBounds
