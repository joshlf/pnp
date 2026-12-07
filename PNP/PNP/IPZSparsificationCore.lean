/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Impagliazzo–Paturi–Zane Sparsification: Formulas, Flowers, and the Branching Algorithm

This module sets up the combinatorial objects behind the Sparsification Lemma of
Impagliazzo, Paturi, and Zane and defines the flower-branching sparsification algorithm.

## Contents

1. **Literals, clauses, and `k`-CNF formulas.** `Lit n` is a literal over the variables `Fin n`,
   `Clause n := Finset (Lit n)` and `CNF n := Finset (Clause n)`. Satisfaction is `clauseHolds` /
   `cnfHolds`, `Satisfiable` is the existence of a satisfying assignment, and `IsKCNF k F` bounds
   every clause width by `k`. Literals carry a computable linear order, so finite sets of clauses can
   be compared in colexicographic order and the algorithm below is a computable function.
2. **Subsumption reduction.** `reduce F` deletes every clause that strictly contains another
   clause of `F`; it preserves the set of satisfying assignments (`reduce_holds_iff`) and yields
   a subsumption-free formula (`reduce_isReduced`).
3. **Flowers and sunflowers.** A `(c, H)`-flower of `F` is the family `flowerClauses F c H` of
   width-`c` clauses of `F` containing the heart `H`. A sunflower (`IsSunflower`) additionally
   has pairwise intersections exactly `H`, hence pairwise disjoint petals
   (`IsSunflower.petals_disjoint`); every sunflower of width-`c` clauses of `F` lies inside the
   corresponding flower (`IsSunflower.card_le_flowerCount`). Given a threshold sequence
   `θ : ℕ → ℕ`, a flower is *admissible* (`Admissible θ F c H`) when `1 ≤ |H| < c` and it has at
   least `θ (c - |H|)` (and at least one) clauses.
4. **One branching step.** On an admissible flower the algorithm branches on whether the heart is
   satisfied: `heartStep F H` adds the heart `H` and deletes the clauses it subsumes, and
   `petalStep F c H` adds every petal `C \ H` of the flower and deletes the clauses the petals
   subsume. The exact identity `holds_iff_heart_or_petal` shows that an assignment satisfies `F`
   iff it satisfies one of the two branches.
5. **Flower selection and the algorithm.** `select θ k F` returns an admissible flower with the
   least clause width `c` and, for that width, a heart of greatest size (`select_some_spec`), or
   reports that no admissible flower of width `≤ k` exists (`select_none_spec`).
   `sparsify θ k fuel φ` runs the recursive branching (with an explicit recursion budget `fuel`)
   on `reduce φ` and returns the list of leaf formulas.
6. **Exact satisfiability preservation.** For every threshold sequence and every budget,
   `sparsify_holds_iff` shows that an assignment satisfies `φ` iff it satisfies some leaf, so
   `φ` is satisfiable iff some leaf is (`sparsify_sat_iff`); every leaf is again a `k`-CNF over the
   same `n` variables (`sparsify_kcnf`).

The quantitative half of the Sparsification Lemma (linear clause count of every leaf and the
`2 ^ (ε n)` leaf bound for suitable thresholds and budget) is proved in
`PNP.IPZSparsificationLemmaBounds`.

## Presentation note

The branching rule and the selection order (least clause width, then largest heart) follow the
presentation of the IPZ algorithm in Calabro–Impagliazzo–Paturi (2006); flowers there are families
of clauses sharing a heart, without a disjointness requirement on the petals. Sunflowers are
recorded here because they are the classical special case.

## Literature References

- **Russell Impagliazzo, Ramamohan Paturi, and Francis Zane (2001):** *Which Problems Have Strongly
  Exponential Complexity?*, *Journal of Computer and System Sciences* 63(4):512–530,
  `doi:10.1006/jcss.2001.1774` (preliminary version in *FOCS 1998*).
- **Chris Calabro, Russell Impagliazzo, and Ramamohan Paturi (2006):** *A Duality between Clause
  Width and Clause Density for SAT*, *Proceedings of the 21st IEEE Conference on Computational
  Complexity (CCC 2006)*, pp. 252–260.
- **Paul Erdős and Richard Rado (1960):** *Intersection theorems for systems of sets*,
  *Journal of the London Mathematical Society* s1-35(1):85–90.
-/

namespace PNP.IPZSparsificationCore

open Finset

/-! ## Section 1: Literals, Clauses, and CNF Formulas -/

/-- A literal over the variables `Fin n`: the variable `var` together with the Boolean value
`val` that makes the literal true (`val = true` is `x_var`, `val = false` is `¬x_var`). -/
structure Lit (n : ℕ) where
  -- The underlying variable.
  var : Fin n
  -- The value of `var` that satisfies the literal.
  val : Bool

namespace Lit

variable {n : ℕ}

/-- Lexicographic sort key of a literal, used to give literals a computable linear order. -/
def key (l : Lit n) : Lex (Fin n × Bool) := toLex (l.var, l.val)

/-- The sort key determines the literal. -/
theorem key_injective : Function.Injective (key (n := n)) := by
  rintro ⟨v, b⟩ ⟨w, c⟩ h
  have h' : (v, b) = (w, c) := toLex.injective h
  simp only [Prod.mk.injEq] at h'
  rw [h'.1, h'.2]

/-- Literals are linearly ordered by their lexicographic key (variable first, then value). -/
instance : LinearOrder (Lit n) := LinearOrder.lift' key key_injective

/-- Literals over `n` variables are in bijection with pairs `(variable, value)`. -/
def equivProd : Lit n ≃ Fin n × Bool where
  toFun l := (l.var, l.val)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- There are finitely many literals over `n` variables. -/
instance : Fintype (Lit n) := Fintype.ofEquiv _ equivProd.symm

/-- There are exactly `2 * n` literals over `n` variables. -/
theorem card_lit : Fintype.card (Lit n) = 2 * n := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.mul_comm]

end Lit

/-- A clause is a finite set of literals, read as their disjunction. -/
abbrev Clause (n : ℕ) := Finset (Lit n)

/-- A CNF formula is a finite set of clauses, read as their conjunction. -/
abbrev CNF (n : ℕ) := Finset (Clause n)

/-- A total truth assignment to the variables `Fin n`. -/
abbrev Assignment (n : ℕ) := Fin n → Bool

variable {n : ℕ}

/-- The clause `C` is satisfied by `σ` when some literal of `C` is made true by `σ`. -/
def clauseHolds (σ : Assignment n) (C : Clause n) : Prop := ∃ l ∈ C, σ l.var = l.val

/-- The formula `F` is satisfied by `σ` when every clause of `F` is satisfied by `σ`. -/
def cnfHolds (σ : Assignment n) (F : CNF n) : Prop := ∀ C ∈ F, clauseHolds σ C

/-- The formula `F` is satisfiable when some assignment satisfies it. -/
def Satisfiable (F : CNF n) : Prop := ∃ σ : Assignment n, cnfHolds σ F

/-- `F` is a `k`-CNF formula: every clause has at most `k` literals. -/
def IsKCNF (k : ℕ) (F : CNF n) : Prop := ∀ C ∈ F, C.card ≤ k

/-- `F` is subsumption-free: no clause of `F` strictly contains another clause of `F`. -/
def IsReduced (F : CNF n) : Prop := ∀ C ∈ F, ∀ D ∈ F, ¬ D ⊂ C

/-- Satisfaction of clauses is monotone under adding literals. -/
theorem clauseHolds_mono {σ : Assignment n} {C D : Clause n} (hCD : C ⊆ D)
    (hC : clauseHolds σ C) : clauseHolds σ D := by
  obtain ⟨l, hl, hσ⟩ := hC
  exact ⟨l, hCD hl, hσ⟩

/-- Satisfaction of formulas is antitone under adding clauses. -/
theorem cnfHolds_anti {σ : Assignment n} {F G : CNF n} (hFG : F ⊆ G) (hG : cnfHolds σ G) :
    cnfHolds σ F := fun C hC => hG C (hFG hC)

/-- Subsets of a `k`-CNF formula are `k`-CNF formulas. -/
theorem IsKCNF.mono {k : ℕ} {F G : CNF n} (hFG : F ⊆ G) (hG : IsKCNF k G) : IsKCNF k F :=
  fun C hC => hG C (hFG hC)

/-! ## Section 2: Subsumption Reduction -/

/-- Delete every clause of `F` that strictly contains another clause of `F`. -/
def reduce (F : CNF n) : CNF n := F.filter (fun C => ∀ D ∈ F, ¬ D ⊂ C)

/-- The reduction only deletes clauses. -/
theorem reduce_subset (F : CNF n) : reduce F ⊆ F := filter_subset _ _

/-- Every clause of `F` contains a clause that survives the reduction. -/
theorem exists_reduce_subset {F : CNF n} {C : Clause n} (hC : C ∈ F) :
    ∃ D ∈ reduce F, D ⊆ C := by
  obtain ⟨D, hD, hmin⟩ :=
    (F.filter (· ⊆ C)).exists_min_image Finset.card ⟨C, mem_filter.2 ⟨hC, subset_refl C⟩⟩
  rw [mem_filter] at hD
  refine ⟨D, mem_filter.2 ⟨hD.1, fun D' hD' hlt => ?_⟩, hD.2⟩
  have hle := hmin D' (mem_filter.2 ⟨hD', hlt.subset.trans hD.2⟩)
  exact absurd (card_lt_card hlt) (not_lt.2 hle)

/-- The reduction preserves the set of satisfying assignments. -/
theorem reduce_holds_iff (σ : Assignment n) (F : CNF n) : cnfHolds σ (reduce F) ↔ cnfHolds σ F := by
  constructor
  · intro h C hC
    obtain ⟨D, hD, hDC⟩ := exists_reduce_subset hC
    exact clauseHolds_mono hDC (h D hD)
  · exact cnfHolds_anti (reduce_subset F)

/-- The reduced formula is subsumption-free. -/
theorem reduce_isReduced (F : CNF n) : IsReduced (reduce F) := by
  intro C hC D hD hlt
  exact (mem_filter.1 hC).2 D (reduce_subset F hD) hlt

/-- The reduction preserves the `k`-CNF property. -/
theorem reduce_kcnf {k : ℕ} {F : CNF n} (hF : IsKCNF k F) : IsKCNF k (reduce F) :=
  hF.mono (reduce_subset F)

/-! ## Section 3: Flowers, Sunflowers, and Admissibility -/

/-- The `(c, H)`-flower of `F`: all clauses of `F` with exactly `c` literals containing `H`. -/
def flowerClauses (F : CNF n) (c : ℕ) (H : Clause n) : CNF n :=
  F.filter (fun C => C.card = c ∧ H ⊆ C)

/-- The number of clauses in the `(c, H)`-flower of `F`. -/
def flowerCount (F : CNF n) (c : ℕ) (H : Clause n) : ℕ := (flowerClauses F c H).card

/-- Membership in a flower. -/
theorem mem_flowerClauses {F : CNF n} {c : ℕ} {H C : Clause n} :
    C ∈ flowerClauses F c H ↔ C ∈ F ∧ C.card = c ∧ H ⊆ C := by
  simp only [flowerClauses, mem_filter]

/-- A flower is a subfamily of the formula. -/
theorem flowerClauses_subset (F : CNF n) (c : ℕ) (H : Clause n) : flowerClauses F c H ⊆ F :=
  filter_subset _ _

/-- A flower can only grow when the formula grows. -/
theorem flowerCount_mono {F G : CNF n} (hFG : F ⊆ G) (c : ℕ) (H : Clause n) :
    flowerCount F c H ≤ flowerCount G c H :=
  card_le_card (filter_subset_filter _ hFG)

/-- `S` is a sunflower with nonempty heart `H`: every member contains `H` and any two distinct
members intersect exactly in `H`. -/
def IsSunflower (S : CNF n) (H : Clause n) : Prop :=
  H.Nonempty ∧ (∀ C ∈ S, H ⊆ C) ∧ ∀ C ∈ S, ∀ D ∈ S, C ≠ D → C ∩ D = H

/-- The petals `C \ H` of distinct members of a sunflower are pairwise disjoint. -/
theorem IsSunflower.petals_disjoint {S : CNF n} {H : Clause n} (hS : IsSunflower S H)
    {C D : Clause n} (hC : C ∈ S) (hD : D ∈ S) (hCD : C ≠ D) : Disjoint (C \ H) (D \ H) := by
  rw [Finset.disjoint_left]
  intro l hlC hlD
  rw [mem_sdiff] at hlC hlD
  have hint := hS.2.2 C hC D hD hCD
  exact hlC.2 (hint ▸ mem_inter.2 ⟨hlC.1, hlD.1⟩)

/-- A sunflower of width-`c` clauses of `F` with heart `H` lies inside the `(c, H)`-flower. -/
theorem IsSunflower.card_le_flowerCount {F S : CNF n} {H : Clause n} {c : ℕ}
    (hS : IsSunflower S H) (hSF : S ⊆ F) (hc : ∀ C ∈ S, C.card = c) :
    S.card ≤ flowerCount F c H := by
  apply card_le_card
  intro C hC
  exact mem_flowerClauses.2 ⟨hSF hC, hc C hC, hS.2.1 C hC⟩

/-- The `(c, H)`-flower is *admissible* for the thresholds `θ` when the heart is nonempty and
smaller than `c`, and the flower is nonempty with at least `θ (c - |H|)` clauses. -/
def Admissible (θ : ℕ → ℕ) (F : CNF n) (c : ℕ) (H : Clause n) : Prop :=
  1 ≤ H.card ∧ H.card < c ∧ 0 < flowerCount F c H ∧ θ (c - H.card) ≤ flowerCount F c H

/-- Admissibility is decidable. -/
instance (θ : ℕ → ℕ) (F : CNF n) (c : ℕ) (H : Clause n) : Decidable (Admissible θ F c H) := by
  unfold Admissible; infer_instance

/-- A large enough sunflower of width-`c` clauses with a heart of size `< c` is admissible. -/
theorem IsSunflower.admissible {θ : ℕ → ℕ} {F S : CNF n} {H : Clause n} {c : ℕ}
    (hS : IsSunflower S H) (hSF : S ⊆ F) (hc : ∀ C ∈ S, C.card = c) (hHc : H.card < c)
    (hpos : 0 < S.card) (hθ : θ (c - H.card) ≤ S.card) : Admissible θ F c H := by
  have hle := hS.card_le_flowerCount hSF hc
  exact ⟨card_pos.2 hS.1, hHc, lt_of_lt_of_le hpos hle, hθ.trans hle⟩

/-- If a nonempty heart `H` with `|H| < c` is not admissible, its flower has fewer than
`θ (c - |H|)` clauses, provided all thresholds are positive. -/
theorem flowerCount_lt_of_not_admissible {θ : ℕ → ℕ} (hθ : ∀ j, 1 ≤ θ j) {F : CNF n} {c : ℕ}
    {H : Clause n} (h1 : 1 ≤ H.card) (hc : H.card < c) (hna : ¬ Admissible θ F c H) :
    flowerCount F c H < θ (c - H.card) := by
  by_contra hge
  rw [not_lt] at hge
  exact hna ⟨h1, hc, lt_of_lt_of_le (hθ _) hge, hge⟩

/-! ## Section 4: One Branching Step -/

/-- Heart branch: add the heart `H` and delete every clause strictly containing it. -/
def heartStep (F : CNF n) (H : Clause n) : CNF n := insert H (F.filter (fun E => ¬ H ⊂ E))

/-- The petals `C \ H` of the `(c, H)`-flower of `F`. -/
def petals (F : CNF n) (c : ℕ) (H : Clause n) : CNF n :=
  (flowerClauses F c H).image (fun C => C \ H)

/-- Petal branch: add all petals of the `(c, H)`-flower and delete every clause strictly
containing a petal (in particular every clause of the flower). -/
def petalStep (F : CNF n) (c : ℕ) (H : Clause n) : CNF n :=
  petals F c H ∪ F.filter (fun E => ∀ P ∈ petals F c H, ¬ P ⊂ E)

/-- Membership in the heart branch. -/
theorem mem_heartStep {F : CNF n} {H E : Clause n} :
    E ∈ heartStep F H ↔ E = H ∨ (E ∈ F ∧ ¬ H ⊂ E) := by
  simp only [heartStep, mem_insert, mem_filter]

/-- Membership in the set of petals. -/
theorem mem_petals {F : CNF n} {c : ℕ} {H P : Clause n} :
    P ∈ petals F c H ↔ ∃ C ∈ flowerClauses F c H, C \ H = P := by
  simp only [petals, mem_image]

/-- Membership in the petal branch. -/
theorem mem_petalStep {F : CNF n} {c : ℕ} {H E : Clause n} :
    E ∈ petalStep F c H ↔ E ∈ petals F c H ∨ (E ∈ F ∧ ∀ P ∈ petals F c H, ¬ P ⊂ E) := by
  simp only [petalStep, mem_union, mem_filter]

/-- A petal of a flower clause has exactly `c - |H|` literals. -/
theorem card_petal {F : CNF n} {c : ℕ} {H C : Clause n} (hC : C ∈ flowerClauses F c H) :
    (C \ H).card = c - H.card := by
  obtain ⟨-, hcard, hsub⟩ := mem_flowerClauses.1 hC
  rw [card_sdiff_of_subset hsub, hcard]

/-- Every petal has exactly `c - |H|` literals. -/
theorem card_of_mem_petals {F : CNF n} {c : ℕ} {H P : Clause n} (hP : P ∈ petals F c H) :
    P.card = c - H.card := by
  obtain ⟨C, hC, rfl⟩ := mem_petals.1 hP
  exact card_petal hC

/-- With a nonempty heart, a petal is a strict subset of its flower clause. -/
theorem petal_ssubset {F : CNF n} {c : ℕ} {H C : Clause n} (hH : H.Nonempty)
    (hC : C ∈ flowerClauses F c H) : C \ H ⊂ C := by
  obtain ⟨-, -, hsub⟩ := mem_flowerClauses.1 hC
  obtain ⟨l, hl⟩ := hH
  refine ssubset_of_subset_of_ne sdiff_subset ?_
  intro heq
  have hlC : l ∈ C := hsub hl
  rw [← heq, mem_sdiff] at hlC
  exact hlC.2 hl

/-- Distinct flower clauses have distinct petals, so the petals are as many as the clauses. -/
theorem card_petals (F : CNF n) (c : ℕ) (H : Clause n) :
    (petals F c H).card = flowerCount F c H := by
  unfold petals flowerCount
  apply card_image_of_injOn
  intro C hC D hD hCD
  have hHC := (mem_flowerClauses.1 (mem_coe.1 hC)).2.2
  have hHD := (mem_flowerClauses.1 (mem_coe.1 hD)).2.2
  simp only at hCD
  rw [← sdiff_union_of_subset hHC, ← sdiff_union_of_subset hHD, hCD]

/-- **Exact branching identity.** An assignment satisfies `F` iff it satisfies the heart branch
or the petal branch of any flower. No hypothesis on the flower is needed. -/
theorem holds_iff_heart_or_petal (σ : Assignment n) (F : CNF n) (c : ℕ) (H : Clause n) :
    cnfHolds σ F ↔ cnfHolds σ (heartStep F H) ∨ cnfHolds σ (petalStep F c H) := by
  constructor
  · intro hF
    by_cases hH : clauseHolds σ H
    · left
      intro E hE
      rcases mem_heartStep.1 hE with rfl | ⟨hEF, -⟩
      · exact hH
      · exact hF E hEF
    · right
      intro E hE
      rcases mem_petalStep.1 hE with hP | ⟨hEF, -⟩
      · obtain ⟨C, hC, rfl⟩ := mem_petals.1 hP
        obtain ⟨l, hl, hσ⟩ := hF C (flowerClauses_subset F c H hC)
        have hlH : l ∉ H := fun hlH => hH ⟨l, hlH, hσ⟩
        exact ⟨l, mem_sdiff.2 ⟨hl, hlH⟩, hσ⟩
      · exact hF E hEF
  · rintro (hheart | hpetal)
    · intro E hE
      by_cases hHE : H ⊂ E
      · exact clauseHolds_mono hHE.subset (hheart H (mem_heartStep.2 (Or.inl rfl)))
      · exact hheart E (mem_heartStep.2 (Or.inr ⟨hE, hHE⟩))
    · intro E hE
      by_cases hPE : ∃ P ∈ petals F c H, P ⊂ E
      · obtain ⟨P, hP, hPE⟩ := hPE
        exact clauseHolds_mono hPE.subset (hpetal P (mem_petalStep.2 (Or.inl hP)))
      · exact hpetal E (mem_petalStep.2 (Or.inr ⟨hE, fun P hP hlt => hPE ⟨P, hP, hlt⟩⟩))

/-- The heart branch of a `k`-CNF formula is a `k`-CNF formula when `|H| ≤ k`. -/
theorem heartStep_kcnf {k : ℕ} {F : CNF n} {H : Clause n} (hF : IsKCNF k F) (hH : H.card ≤ k) :
    IsKCNF k (heartStep F H) := by
  intro E hE
  rcases mem_heartStep.1 hE with rfl | ⟨hEF, -⟩
  · exact hH
  · exact hF E hEF

/-- The petal branch of a `k`-CNF formula is a `k`-CNF formula. -/
theorem petalStep_kcnf {k : ℕ} {F : CNF n} {c : ℕ} {H : Clause n} (hF : IsKCNF k F) :
    IsKCNF k (petalStep F c H) := by
  intro E hE
  rcases mem_petalStep.1 hE with hP | ⟨hEF, -⟩
  · obtain ⟨C, hC, rfl⟩ := mem_petals.1 hP
    exact (card_le_card sdiff_subset).trans (hF C (flowerClauses_subset F c H hC))
  · exact hF E hEF

/-! ## Section 5: Flower Selection and the Sparsification Algorithm -/

/-- All candidate hearts: subsets of clauses of `F`. -/
def cores (F : CNF n) : CNF n := F.biUnion (fun C => C.powerset)

/-- The hearts of admissible flowers of clause width `c`. -/
def admCores (θ : ℕ → ℕ) (F : CNF n) (c : ℕ) : CNF n := (cores F).filter (Admissible θ F c)

/-- The clause widths `c ≤ k` that carry an admissible flower. -/
def admSizes (θ : ℕ → ℕ) (k : ℕ) (F : CNF n) : Finset ℕ :=
  (range (k + 1)).filter (fun c => (admCores θ F c).Nonempty)

/-- Every admissible heart is a candidate heart. -/
theorem mem_admCores_of_admissible {θ : ℕ → ℕ} {F : CNF n} {c : ℕ} {H : Clause n}
    (h : Admissible θ F c H) : H ∈ admCores θ F c := by
  refine mem_filter.2 ⟨?_, h⟩
  obtain ⟨C, hC⟩ := card_pos.1 h.2.2.1
  obtain ⟨hCF, -, hHC⟩ := mem_flowerClauses.1 hC
  exact mem_biUnion.2 ⟨C, hCF, mem_powerset.2 hHC⟩

/-- Specification of a selected flower: it is admissible, its width is at most `k`, no admissible
flower has smaller width, and among admissible flowers of the same width its heart is largest. -/
structure IsSelection (θ : ℕ → ℕ) (k : ℕ) (F : CNF n) (c : ℕ) (H : Clause n) : Prop where
  -- The selected flower is admissible.
  adm : Admissible θ F c H
  -- The selected width is at most `k`.
  le_k : c ≤ k
  -- No admissible flower has smaller clause width.
  c_min : ∀ c' (H' : Clause n), c' < c → ¬ Admissible θ F c' H'
  -- The selected heart is largest among admissible flowers of width `c`.
  h_max : ∀ H' : Clause n, Admissible θ F c H' → H'.card ≤ H.card

/-- The members of `S` of largest size. -/
def largestHearts (S : CNF n) : CNF n := S.filter (fun H => ∀ H' ∈ S, H'.card ≤ H.card)

/-- A nonempty family has a member of largest size. -/
theorem largestHearts_nonempty {S : CNF n} (hS : S.Nonempty) : (largestHearts S).Nonempty := by
  obtain ⟨H, hH, hmax⟩ := S.exists_max_image Finset.card hS
  exact ⟨H, mem_filter.2 ⟨hH, hmax⟩⟩

/-- The colexicographically least member of a nonempty family of clauses. -/
def colexMin (S : CNF n) (hS : S.Nonempty) : Clause n :=
  ofColex ((S.image (toColex : Clause n → Colex (Clause n))).min' (hS.image _))

/-- The colexicographically least member of `S` belongs to `S`. -/
theorem colexMin_mem {S : CNF n} (hS : S.Nonempty) : colexMin S hS ∈ S := by
  obtain ⟨H, hH, hHeq⟩ := mem_image.1 (min'_mem _ (hS.image (toColex : Clause n → Colex (Clause n))))
  unfold colexMin
  rw [← hHeq, ofColex_toColex]
  exact hH

/-- Select an admissible flower of least clause width and, for that width, of largest heart
(ties broken by the colexicographic order on clauses); `none` if there is no admissible flower
of width at most `k`. -/
def select (θ : ℕ → ℕ) (k : ℕ) (F : CNF n) : Option (ℕ × Clause n) :=
  if hc : (admSizes θ k F).Nonempty then
    if hS : (largestHearts (admCores θ F ((admSizes θ k F).min' hc))).Nonempty then
      some ((admSizes θ k F).min' hc, colexMin _ hS)
    else none
  else none

/-- If `select` finds nothing, no flower of width `≤ k` is admissible. -/
theorem select_none_spec {θ : ℕ → ℕ} {k : ℕ} {F : CNF n} (h : select θ k F = none) :
    ∀ c ≤ k, ∀ H : Clause n, ¬ Admissible θ F c H := by
  intro c hck H hadm
  have hHc := mem_admCores_of_admissible hadm
  have hcS : c ∈ admSizes θ k F := mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hck), ⟨H, hHc⟩⟩
  unfold select at h
  split_ifs at h with hc hS
  · exact hS (largestHearts_nonempty (mem_filter.1 (min'_mem _ hc)).2)
  · exact hc ⟨c, hcS⟩

/-- A flower returned by `select` satisfies the selection specification `IsSelection`. -/
theorem select_some_spec {θ : ℕ → ℕ} {k : ℕ} {F : CNF n} {c : ℕ} {H : Clause n}
    (h : select θ k F = some (c, H)) : IsSelection θ k F c H := by
  unfold select at h
  split_ifs at h with hc hS
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hck : (admSizes θ k F).min' hc ≤ k :=
    Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 (min'_mem _ hc)).1)
  obtain ⟨hH₀c, hH₀max⟩ := mem_filter.1 (colexMin_mem hS)
  refine ⟨(mem_filter.1 hH₀c).2, hck, ?_, ?_⟩
  · intro c' H' hlt hadm'
    have hcS : c' ∈ admSizes θ k F :=
      mem_filter.2 ⟨mem_range.2 (by omega), ⟨H', mem_admCores_of_admissible hadm'⟩⟩
    exact absurd (min'_le _ _ hcS) (not_le.2 hlt)
  · intro H' hadm'
    exact hH₀max H' (mem_admCores_of_admissible hadm')

/-- The recursive flower-branching tree with recursion budget `fuel`: at a node with an
admissible flower selected by `select`, recurse on the heart branch and on the petal branch;
otherwise (or when the budget is exhausted) the node is a leaf. Returns the list of leaves. -/
def sparsifyAux (θ : ℕ → ℕ) (k : ℕ) : ℕ → CNF n → List (CNF n)
  | 0, F => [F]
  | fuel + 1, F =>
    match select θ k F with
    | none => [F]
    | some (c, H) => sparsifyAux θ k fuel (heartStep F H) ++ sparsifyAux θ k fuel (petalStep F c H)

/-- The IPZ sparsification algorithm: reduce `φ` by subsumption, then run the flower-branching
tree with thresholds `θ`, width bound `k`, and recursion budget `fuel`. -/
def sparsify (θ : ℕ → ℕ) (k fuel : ℕ) (φ : CNF n) : List (CNF n) :=
  sparsifyAux θ k fuel (reduce φ)

/-- Unfolding equation for an exhausted budget. -/
theorem sparsifyAux_zero (θ : ℕ → ℕ) (k : ℕ) (F : CNF n) : sparsifyAux θ k 0 F = [F] := rfl

/-- Unfolding equation for a leaf (no admissible flower selected). -/
theorem sparsifyAux_succ_none {θ : ℕ → ℕ} {k fuel : ℕ} {F : CNF n} (h : select θ k F = none) :
    sparsifyAux θ k (fuel + 1) F = [F] := by
  simp only [sparsifyAux, h]

/-- Unfolding equation for a branching node. -/
theorem sparsifyAux_succ_some {θ : ℕ → ℕ} {k fuel : ℕ} {F : CNF n} {c : ℕ} {H : Clause n}
    (h : select θ k F = some (c, H)) :
    sparsifyAux θ k (fuel + 1) F =
      sparsifyAux θ k fuel (heartStep F H) ++ sparsifyAux θ k fuel (petalStep F c H) := by
  simp only [sparsifyAux, h]

/-! ## Section 6: Exact Satisfiability Preservation and Width Preservation -/

/-- An assignment satisfies `F` iff it satisfies some leaf of the branching tree. -/
theorem sparsifyAux_holds_iff (θ : ℕ → ℕ) (k : ℕ) (σ : Assignment n) :
    ∀ (fuel : ℕ) (F : CNF n), cnfHolds σ F ↔ ∃ ψ ∈ sparsifyAux θ k fuel F, cnfHolds σ ψ := by
  intro fuel
  induction fuel with
  | zero => intro F; simp [sparsifyAux_zero]
  | succ fuel ih =>
    intro F
    cases hsel : select θ k F with
    | none => simp [sparsifyAux_succ_none hsel]
    | some p =>
      obtain ⟨c, H⟩ := p
      rw [sparsifyAux_succ_some hsel, holds_iff_heart_or_petal σ F c H, ih, ih]
      simp only [List.mem_append]
      constructor
      · rintro (⟨ψ, hψ, h⟩ | ⟨ψ, hψ, h⟩)
        · exact ⟨ψ, Or.inl hψ, h⟩
        · exact ⟨ψ, Or.inr hψ, h⟩
      · rintro ⟨ψ, hψ | hψ, h⟩
        · exact Or.inl ⟨ψ, hψ, h⟩
        · exact Or.inr ⟨ψ, hψ, h⟩

/-- **Exact solution-set preservation.** An assignment satisfies `φ` iff it satisfies some leaf
of `sparsify θ k fuel φ`, for every threshold sequence `θ` and budget `fuel`. -/
theorem sparsify_holds_iff (θ : ℕ → ℕ) (k fuel : ℕ) (σ : Assignment n) (φ : CNF n) :
    cnfHolds σ φ ↔ ∃ ψ ∈ sparsify θ k fuel φ, cnfHolds σ ψ := by
  rw [← reduce_holds_iff σ φ]
  exact sparsifyAux_holds_iff θ k σ fuel (reduce φ)

/-- **Satisfiability preservation (`sparsify_sat_iff`).** `φ` is satisfiable iff at least one
leaf of `sparsify θ k fuel φ` is satisfiable. -/
theorem sparsify_sat_iff (θ : ℕ → ℕ) (k fuel : ℕ) (φ : CNF n) :
    Satisfiable φ ↔ ∃ ψ ∈ sparsify θ k fuel φ, Satisfiable ψ := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨ψ, hψ, h⟩ := (sparsify_holds_iff θ k fuel σ φ).1 hσ
    exact ⟨ψ, hψ, σ, h⟩
  · rintro ⟨ψ, hψ, σ, h⟩
    exact ⟨σ, (sparsify_holds_iff θ k fuel σ φ).2 ⟨ψ, hψ, h⟩⟩

/-- Every leaf of the branching tree started at a `k`-CNF formula is a `k`-CNF formula. -/
theorem sparsifyAux_kcnf (θ : ℕ → ℕ) (k : ℕ) :
    ∀ (fuel : ℕ) (F : CNF n), IsKCNF k F → ∀ ψ ∈ sparsifyAux θ k fuel F, IsKCNF k ψ := by
  intro fuel
  induction fuel with
  | zero =>
    intro F hF ψ hψ
    rw [sparsifyAux_zero, List.mem_singleton] at hψ
    exact hψ ▸ hF
  | succ fuel ih =>
    intro F hF ψ hψ
    cases hsel : select θ k F with
    | none =>
      rw [sparsifyAux_succ_none hsel, List.mem_singleton] at hψ
      exact hψ ▸ hF
    | some p =>
      obtain ⟨c, H⟩ := p
      have hspec := select_some_spec hsel
      rw [sparsifyAux_succ_some hsel, List.mem_append] at hψ
      rcases hψ with hψ | hψ
      · exact ih _ (heartStep_kcnf hF (le_of_lt (lt_of_lt_of_le hspec.adm.2.1 hspec.le_k))) ψ hψ
      · exact ih _ (petalStep_kcnf hF) ψ hψ

/-- Every leaf of `sparsify θ k fuel φ` for a `k`-CNF `φ` is a `k`-CNF over the same variables. -/
theorem sparsify_kcnf (θ : ℕ → ℕ) (k fuel : ℕ) {φ : CNF n} (hφ : IsKCNF k φ) :
    ∀ ψ ∈ sparsify θ k fuel φ, IsKCNF k ψ :=
  sparsifyAux_kcnf θ k fuel (reduce φ) (reduce_kcnf hφ)

/-! ## Section 7: Counting Clauses through Literal Occurrences -/

/-- Double counting: a family of nonempty clauses has at most as many members as `2 n` times
any uniform bound on the number of members containing a fixed literal. -/
theorem card_le_of_occurrence_bound {G : CNF n} (hne : ∀ C ∈ G, C.Nonempty) {b : ℕ}
    (hb : ∀ l : Lit n, (G.filter (fun C => l ∈ C)).card ≤ b) : G.card ≤ 2 * n * b := by
  have h1 : G.card ≤ ∑ C ∈ G, C.card := by
    rw [card_eq_sum_ones]
    exact sum_le_sum (fun C hC => card_pos.2 (hne C hC))
  have h2 := sum_card_le (B := G) (n := b) hb
  rw [Lit.card_lit] at h2
  exact h1.trans h2

/-- A family of one-literal clauses over `n` variables has at most `2 n` members. -/
theorem card_le_of_card_eq_one {G : CNF n} (h1 : ∀ C ∈ G, C.card = 1) : G.card ≤ 2 * n * 1 := by
  apply card_le_of_occurrence_bound (fun C hC => card_pos.1 (by rw [h1 C hC]; exact Nat.one_pos))
  intro l
  rw [card_le_one]
  intro C hC D hD
  obtain ⟨hCG, hlC⟩ := mem_filter.1 hC
  obtain ⟨hDG, hlD⟩ := mem_filter.1 hD
  rw [eq_singleton_iff_unique_mem.2 ⟨hlC, fun x hx => card_le_one.1 (h1 C hCG).le x hx l hlC⟩,
    eq_singleton_iff_unique_mem.2 ⟨hlD, fun x hx => card_le_one.1 (h1 D hDG).le x hx l hlD⟩]

end PNP.IPZSparsificationCore
