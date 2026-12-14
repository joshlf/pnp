/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Shafiei12ApolarDetPerm

/-!
# Apolar Ideals of Generic Skew-Symmetric Pfaffians and Symmetric Hafnians

This module formalizes Section 4 of Masoumeh (Sepideh) Shafiei, *Apolarity for determinants and
permanents of generic matrices* (*Journal of Commutative Algebra* **7**(1):89–117, 2015,
arXiv:1212.0515).

## Main Contents

1. **Section 1 — Pfaffian and Hafnian Apolar Candidates (`W_Pf`, `W_Hf`), Multi-Edge Contractions,
   `Lemma 4.7`, `Lemma 4.8`, `Corollary 4.4`, and `Lemma 4.6`:**
   - Defines the degree-2 generator sets of types (a), (b), and (c) for the generic skew-symmetric
     Pfaffian `Pf_{2n}` and the generic symmetric Hafnian `Hf_{2n}`, and proves over arbitrary
     commutative rings that `idealWPf R n ≤ apolarIdeal (pfaffianPoly R n)` and
     `idealWHf R n ≤ apolarIdeal (hafnianPoly R n)`.
   - Proves exact multi-edge contraction formulas, establishing `Lemma 4.7`, repaired `Lemma 4.8`
     (`contractSpace F k (pfaffianPoly F n) = pfaffianMinorSpace F n (n - k)` and its Hafnian dual),
     and `Corollary 4.4` (`hilbertFunc = (2 * n).choose (2 * t)` and total quotient dimension
     `2 ^ (2 * n - 1)` for `n ≥ 1`).
2. **Section 2 — Repaired `Proposition 4.9`, `Corollary 4.10`, `Theorem 4.11`, `Theorem 4.14`,
   `Lemma 4.6`, and Section 4 Errata Witnesses:**
   - Proves `Proposition 4.9` over every `[Field F]` (including characteristic `2`) via 2-edge-swap
     induction on `(matchingEdgeSet σ \ matchingEdgeSet 1).card`.
   - Proves `Corollary 4.10`, `Theorem 4.11` (`apolarIdeal (pfaffianPoly F n) = idealWPf F n`),
     `Theorem 4.14` for both the zero-diagonal symmetric ring (`apolarIdeal (hafnianPoly F n) =
     idealWHf F n`) and the full symmetric matrix ring (`apolarIdeal (hafnianFullSymmPoly F n)`
     including degree-1 diagonal generators `X (i, i)`), and `Lemma 4.6` exact dimensions.
   - Provides explicit formal witnesses for the Section 4 errata: single-edge contraction without
     spurious terms, the difference-vs-sum sign relation on `pfaff4Gen₁`/`pfaff4Gen₂`, refutation of
     the colliding edge choice in the `n = 3` bridging step together with a constructive disjoint
     edge bridge for all `n ≥ 3`, and refutation of the false inequality `2^(2n-2) ≤ 2^(n-1)` for
     `n ≥ 2`.
-/

namespace PNP.Shafiei12ApolarPfaffHaf

open scoped BigOperators
open PNP.CaiChenLiCharNe2HessianCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.Shafiei12ApolarIdealCore
open PNP.Shafiei12ApolarDetPerm

private theorem ite_pos {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem ite_neg {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private theorem coeff_zero' {σ R : Type*} [CommSemiring R] (μ : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff μ = 0 := by simp

private theorem coeff_add' {σ R : Type*} [CommSemiring R]
    (p q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem coeff_sub' {σ R : Type*} [CommRing R]
    (p q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (p - q).coeff μ = p.coeff μ - q.coeff μ := by
  rw [sub_eq_add_neg, coeff_add', MvPolynomial.coeff_neg, ← sub_eq_add_neg]

/-! ## Section 1: Pfaffian & Hafnian Apolar Candidates (`W_Pf`, `W_Hf`), Contractions, `Lemma 4.7`,
`Lemma 4.8`, `Corollary 4.4`, and `Lemma 4.6` -/

/-- Helper constructor for a strictly upper-triangular edge `(a, b)` with `a < b`. -/
def edge4 {m : ℕ} (a b : Fin m) (h : a < b) : UpperIdx m := ⟨(a, b), h⟩

/-- First 4-vertex Pfaffian type-(c) generator `X(a,b)X(c,d) + X(a,c)X(b,d)` for `a < b < c < d`. -/
noncomputable def pfaff4Gen₁ (R : Type*) [CommRing R] {m : ℕ}
    {a b c d : Fin m} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    MvPolynomial (UpperIdx m) R :=
  MvPolynomial.X (edge4 a b hab) * MvPolynomial.X (edge4 c d hcd) +
  MvPolynomial.X (edge4 a c (lt_trans hab hbc)) * MvPolynomial.X (edge4 b d (lt_trans hbc hcd))

/-- Second 4-vertex Pfaffian type-(c) generator `X(a,b)X(c,d) - X(a,d)X(b,c)` for `a < b < c < d`. -/
noncomputable def pfaff4Gen₂ (R : Type*) [CommRing R] {m : ℕ}
    {a b c d : Fin m} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    MvPolynomial (UpperIdx m) R :=
  MvPolynomial.X (edge4 a b hab) * MvPolynomial.X (edge4 c d hcd) -
  MvPolynomial.X (edge4 a d (lt_trans hab (lt_trans hbc hcd))) * MvPolynomial.X (edge4 b c hbc)

/-- First 4-vertex Hafnian type-(c) generator `X(a,b)X(c,d) - X(a,c)X(b,d)` for `a < b < c < d`. -/
noncomputable def haf4Gen₁ (R : Type*) [CommRing R] {m : ℕ}
    {a b c d : Fin m} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    MvPolynomial (UpperIdx m) R :=
  MvPolynomial.X (edge4 a b hab) * MvPolynomial.X (edge4 c d hcd) -
  MvPolynomial.X (edge4 a c (lt_trans hab hbc)) * MvPolynomial.X (edge4 b d (lt_trans hbc hcd))

/-- Second 4-vertex Hafnian type-(c) generator `X(a,b)X(c,d) - X(a,d)X(b,c)` for `a < b < c < d`. -/
noncomputable def haf4Gen₂ (R : Type*) [CommRing R] {m : ℕ}
    {a b c d : Fin m} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    MvPolynomial (UpperIdx m) R :=
  MvPolynomial.X (edge4 a b hab) * MvPolynomial.X (edge4 c d hcd) -
  MvPolynomial.X (edge4 a d (lt_trans hab (lt_trans hbc hcd))) * MvPolynomial.X (edge4 b c hbc)

/-- **Difference-vs-Sum Sign Repair (`Lemma 4.6` Type-(c) Third Relation):**
The third 4-vertex Pfaffian relation `X(a,c)X(b,d) + X(a,d)X(b,c)` is the **difference**
`pfaff4Gen₁ - pfaff4Gen₂`, whereas the **sum** `pfaff4Gen₁ + pfaff4Gen₂` retains a `2 X(a,b)X(c,d)`
term whenever `(2 : R) ≠ 0`. -/
theorem pfaff4Gen_difference_eq (R : Type*) [CommRing R] {m : ℕ}
    {a b c d : Fin m} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    pfaff4Gen₁ R hab hbc hcd - pfaff4Gen₂ R hab hbc hcd =
      MvPolynomial.X (edge4 a c (lt_trans hab hbc)) * MvPolynomial.X (edge4 b d (lt_trans hbc hcd)) +
      MvPolynomial.X (edge4 a d (lt_trans hab (lt_trans hbc hcd))) * MvPolynomial.X (edge4 b c hbc) := by
  unfold pfaff4Gen₁ pfaff4Gen₂
  ring

/-- Type-(a) degree-2 generators: squares `X e * X e` of single edge variables. -/
def pfaffTypeAGenSet (R : Type*) [CommRing R] (n : ℕ) :
    Set (MvPolynomial (UpperIdx (2 * n)) R) :=
  { g | ∃ e : UpperIdx (2 * n), g = MvPolynomial.X e * MvPolynomial.X e }

/-- Type-(b) degree-2 generators: products `X e₁ * X e₂` of distinct vertex-sharing edges. -/
def pfaffTypeBGenSet (R : Type*) [CommRing R] (n : ℕ) :
    Set (MvPolynomial (UpperIdx (2 * n)) R) :=
  { g | ∃ e₁ e₂ : UpperIdx (2 * n), e₁ ≠ e₂ ∧ ¬ EdgeDisjoint e₁ e₂ ∧
      g = MvPolynomial.X e₁ * MvPolynomial.X e₂ }

/-- Combined degree-2 unacceptable edge-pair generators (`Type (a) ∪ Type (b)`):
all `X e₁ * X e₂` with `¬ EdgeDisjoint e₁ e₂`. -/
def pfaffUnaccGenSet (R : Type*) [CommRing R] (n : ℕ) :
    Set (MvPolynomial (UpperIdx (2 * n)) R) :=
  { g | ∃ e₁ e₂ : UpperIdx (2 * n), ¬ EdgeDisjoint e₁ e₂ ∧
      g = MvPolynomial.X e₁ * MvPolynomial.X e₂ }

/-- `pfaffUnaccGenSet` is the exact union of Type-(a) and Type-(b) generators. -/
theorem pfaffUnaccGenSet_eq_union (R : Type*) [CommRing R] (n : ℕ) :
    pfaffUnaccGenSet R n = pfaffTypeAGenSet R n ∪ pfaffTypeBGenSet R n := by
  ext g
  simp only [pfaffUnaccGenSet, pfaffTypeAGenSet, pfaffTypeBGenSet, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e₁, e₂, hnd, rfl⟩
    by_cases hEq : e₁ = e₂
    · subst hEq; exact Or.inl ⟨e₁, rfl⟩
    · exact Or.inr ⟨e₁, e₂, hEq, hnd, rfl⟩
  · rintro (⟨e, rfl⟩ | ⟨e₁, e₂, _, hnd, rfl⟩)
    · exact ⟨e, e, fun h => h.1 rfl, rfl⟩
    · exact ⟨e₁, e₂, hnd, rfl⟩

/-- Type-(c) 4-vertex Pfaffian generators for all `a < b < c < d` in `Fin (2 * n)`. -/
def pfaff4GenSet (R : Type*) [CommRing R] (n : ℕ) :
    Set (MvPolynomial (UpperIdx (2 * n)) R) :=
  { g | ∃ (a b c d : Fin (2 * n)) (hab : a < b) (hbc : b < c) (hcd : c < d),
      g = pfaff4Gen₁ R hab hbc hcd ∨ g = pfaff4Gen₂ R hab hbc hcd }

/-- Type-(c) 4-vertex Hafnian generators for all `a < b < c < d` in `Fin (2 * n)`. -/
def haf4GenSet (R : Type*) [CommRing R] (n : ℕ) :
    Set (MvPolynomial (UpperIdx (2 * n)) R) :=
  { g | ∃ (a b c d : Fin (2 * n)) (hab : a < b) (hbc : b < c) (hcd : c < d),
      g = haf4Gen₁ R hab hbc hcd ∨ g = haf4Gen₂ R hab hbc hcd }

/-- Ideal generated by degree-2 unacceptable edge pairs (`Type (a) ∪ Type (b)`). -/
noncomputable def idealPfaffUnacc (R : Type*) [CommRing R] (n : ℕ) :
    Ideal (MvPolynomial (UpperIdx (2 * n)) R) :=
  Ideal.span (pfaffUnaccGenSet R n)

/-- Ideal `(W_Pf)` generated in degree 2 by `pfaff4GenSet ∪ pfaffUnaccGenSet`. -/
noncomputable def idealWPf (R : Type*) [CommRing R] (n : ℕ) :
    Ideal (MvPolynomial (UpperIdx (2 * n)) R) :=
  Ideal.span (pfaff4GenSet R n ∪ pfaffUnaccGenSet R n)

/-- Ideal `(W_Hf)` generated in degree 2 by `haf4GenSet ∪ pfaffUnaccGenSet`. -/
noncomputable def idealWHf (R : Type*) [CommRing R] (n : ℕ) :
    Ideal (MvPolynomial (UpperIdx (2 * n)) R) :=
  Ideal.span (haf4GenSet R n ∪ pfaffUnaccGenSet R n)

/-- Degree-2 vector subspace `W_Pf` spanned by `pfaff4GenSet ∪ pfaffUnaccGenSet`. -/
noncomputable def spaceWPf (F : Type*) [Field F] (n : ℕ) :
    Submodule F (MvPolynomial (UpperIdx (2 * n)) F) :=
  Submodule.span F (pfaff4GenSet F n ∪ pfaffUnaccGenSet F n)

/-- Degree-2 vector subspace `W_Hf` spanned by `haf4GenSet ∪ pfaffUnaccGenSet`. -/
noncomputable def spaceWHf (F : Type*) [Field F] (n : ℕ) :
    Submodule F (MvPolynomial (UpperIdx (2 * n)) F) :=
  Submodule.span F (haf4GenSet F n ∪ pfaffUnaccGenSet F n)

/-- Predicate for acceptable (square-free, pairwise vertex-disjoint) edge monomials. -/
def IsPfaffAcceptableMono {m : ℕ} (μ : UpperIdx m →₀ ℕ) : Prop :=
  (∀ e : UpperIdx m, μ e ≤ 1) ∧
  ∀ e₁ ∈ μ.support, ∀ e₂ ∈ μ.support, e₁ ≠ e₂ → EdgeDisjoint e₁ e₂

/-- Helper: an edge-pair `single e₁ 1 + single e₂ 1` with `¬ EdgeDisjoint e₁ e₂` cannot be
extended to `matchingFinsupp σ`. -/
private theorem not_matchingFinsupp_of_not_edgeDisjoint {n : ℕ} {e₁ e₂ : UpperIdx (2 * n)}
    (hnd : ¬ EdgeDisjoint e₁ e₂) (γ : UpperIdx (2 * n) →₀ ℕ)
    (σ : Equiv.Perm (Fin (2 * n))) :
    matchingFinsupp σ ≠ Finsupp.single e₁ 1 + Finsupp.single e₂ 1 + γ := by
  intro hEq
  by_cases h12 : e₁ = e₂
  · subst h12
    have hle := matchingFinsupp_apply_le_one σ e₁
    rw [hEq, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega
  · have hm1 : e₁ ∈ matchingEdgeSet σ := by
      rw [← support_matchingFinsupp, hEq, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    have hm2 : e₂ ∈ matchingEdgeSet σ := by
      rw [← support_matchingFinsupp, hEq, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    rcases Finset.mem_image.mp hm1 with ⟨i, _, hi⟩
    rcases Finset.mem_image.mp hm2 with ⟨j, _, hj⟩
    have hij : i ≠ j := fun h => h12 (hi.symm.trans (h ▸ hj))
    exact hnd (hi ▸ hj ▸ matchingEdge_disjoint σ hij)

/-- Helper: 4-vertex re-pairing bijection on `canonicalMatchings n`.
Given `a < b < c < d` and a canonical matching `σ` containing edges `e₁ = (u₁, v₁)` and
`e₂ = (u₂, v₂)` partitioning `{a, b, c, d}`, swapping to another pair `(f₁, f₂)` partitioning
`{a, b, c, d}` via a left permutation `π` supported in `{a, b, c, d}` produces a unique canonical
matching `σ'` with `σ'.sign = π.sign * σ.sign` and
`matchingFinsupp σ' + (single e₁ 1 + single e₂ 1) = matchingFinsupp σ + (single f₁ 1 + single f₂ 1)`. -/
private theorem canonicalMatching_repair_four {n : ℕ}
    {a b c d : Fin (2 * n)} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {e₁ e₂ f₁ f₂ : UpperIdx (2 * n)}
    (π : Equiv.Perm (Fin (2 * n)))
    (hπ_e1 : π e₁.1.1 = f₁.1.1 ∧ π e₁.1.2 = f₁.1.2)
    (hπ_e2 : π e₂.1.1 = f₂.1.1 ∧ π e₂.1.2 = f₂.1.2)
    (hπ_out : ∀ v : Fin (2 * n), v ≠ e₁.1.1 → v ≠ e₁.1.2 → v ≠ e₂.1.1 → v ≠ e₂.1.2 → π v = v)
    (hdisj_e : EdgeDisjoint e₁ e₂)
    (hdisj_f : EdgeDisjoint f₁ f₂)
    {σ : Equiv.Perm (Fin (2 * n))} (hσ : σ ∈ canonicalMatchings n)
    (hm1 : e₁ ∈ matchingEdgeSet σ) (hm2 : e₂ ∈ matchingEdgeSet σ) :
    ∃ σ' ∈ canonicalMatchings n,
      Equiv.Perm.sign σ' = Equiv.Perm.sign π * Equiv.Perm.sign σ ∧
      matchingEdgeSet σ' =
        insert f₁ (insert f₂ (((matchingEdgeSet σ).erase e₁).erase e₂)) ∧
      matchingFinsupp σ' + (Finsupp.single e₁ 1 + Finsupp.single e₂ 1) =
        matchingFinsupp σ + (Finsupp.single f₁ 1 + Finsupp.single f₂ 1) := by
  classical
  have _ := hab
  have _ := hbc
  have _ := hcd
  have hσ_can := (Finset.mem_filter.mp hσ).2
  rcases Finset.mem_image.mp hm1 with ⟨i, _, hi⟩
  rcases Finset.mem_image.mp hm2 with ⟨j, _, hj⟩
  have he12 : e₁ ≠ e₂ := fun h => hdisj_e.1 (congrArg (fun e => e.1.1) h)
  have hij : i ≠ j := fun h => he12 (hi.symm.trans (h ▸ hj))
  have hi_eq : σ (evenFin i) = e₁.1.1 ∧ σ (oddFin i) = e₁.1.2 := by
    rw [matchingEdge_of_lt (hσ_can.1 i)] at hi
    exact ⟨congrArg (fun e : UpperIdx (2 * n) => e.1.1) hi,
      congrArg (fun e : UpperIdx (2 * n) => e.1.2) hi⟩
  have hj_eq : σ (evenFin j) = e₂.1.1 ∧ σ (oddFin j) = e₂.1.2 := by
    rw [matchingEdge_of_lt (hσ_can.1 j)] at hj
    exact ⟨congrArg (fun e : UpperIdx (2 * n) => e.1.1) hj,
      congrArg (fun e : UpperIdx (2 * n) => e.1.2) hj⟩
  let τ : Equiv.Perm (Fin (2 * n)) := π * σ
  have hτ_k : ∀ k : Fin n,
      (k = i → τ (evenFin k) = f₁.1.1 ∧ τ (oddFin k) = f₁.1.2) ∧
      (k = j → τ (evenFin k) = f₂.1.1 ∧ τ (oddFin k) = f₂.1.2) ∧
      (k ≠ i → k ≠ j → τ (evenFin k) = σ (evenFin k) ∧ τ (oddFin k) = σ (oddFin k)) := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      simp only [τ, Equiv.Perm.mul_apply, hi_eq.1, hi_eq.2, hπ_e1.1, hπ_e1.2, and_self]
    · rintro rfl
      simp only [τ, Equiv.Perm.mul_apply, hj_eq.1, hj_eq.2, hπ_e2.1, hπ_e2.2, and_self]
    · intro hki hkj
      have hdi := matchingEdge_disjoint σ hki
      have hdj := matchingEdge_disjoint σ hkj
      rw [matchingEdge_of_lt (hσ_can.1 k), hi] at hdi
      rw [matchingEdge_of_lt (hσ_can.1 k), hj] at hdj
      exact ⟨hπ_out _ hdi.1 hdi.2.1 hdj.1 hdj.2.1,
        hπ_out _ hdi.2.2.1 hdi.2.2.2 hdj.2.2.1 hdj.2.2.2⟩
  have hτ_lt : ∀ k : Fin n, τ (evenFin k) < τ (oddFin k) := by
    intro k
    by_cases hki : k = i
    · obtain ⟨h1, h2⟩ := (hτ_k k).1 hki; rw [h1, h2]; exact f₁.2
    · by_cases hkj : k = j
      · obtain ⟨h1, h2⟩ := (hτ_k k).2.1 hkj; rw [h1, h2]; exact f₂.2
      · obtain ⟨h1, h2⟩ := (hτ_k k).2.2 hki hkj; rw [h1, h2]; exact hσ_can.1 k
  have hτ_edge : ∀ k : Fin n,
      matchingEdge τ k = if k = i then f₁ else if k = j then f₂ else matchingEdge σ k := by
    intro k
    rw [matchingEdge_of_lt (hτ_lt k)]
    by_cases hki : k = i
    · rw [ite_pos hki]
      obtain ⟨h1, h2⟩ := (hτ_k k).1 hki
      exact Subtype.ext (Prod.ext h1 h2)
    · rw [ite_neg hki]
      by_cases hkj : k = j
      · rw [ite_pos hkj]
        obtain ⟨h1, h2⟩ := (hτ_k k).2.1 hkj
        exact Subtype.ext (Prod.ext h1 h2)
      · rw [ite_neg hkj, matchingEdge_of_lt (hσ_can.1 k)]
        obtain ⟨h1, h2⟩ := (hτ_k k).2.2 hki hkj
        exact Subtype.ext (Prod.ext h1 h2)
  have hset_eq : matchingEdgeSet τ =
      insert f₁ (insert f₂ (((matchingEdgeSet σ).erase e₁).erase e₂)) := by
    ext e
    simp only [matchingEdgeSet, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨k, rfl⟩
      rw [hτ_edge k]
      by_cases hki : k = i
      · rw [ite_pos hki]; exact Or.inl rfl
      · rw [ite_neg hki]
        by_cases hkj : k = j
        · rw [ite_pos hkj]; exact Or.inr (Or.inl rfl)
        · rw [ite_neg hkj]
          refine Or.inr (Or.inr ⟨?_, ?_, k, rfl⟩)
          · intro h; exact hkj (matchingEdge_injective σ (h.trans hj.symm))
          · intro h; exact hki (matchingEdge_injective σ (h.trans hi.symm))
    · rintro (rfl | rfl | ⟨hne2, hne1, k, rfl⟩)
      · exact ⟨i, by rw [hτ_edge i, ite_pos rfl]⟩
      · exact ⟨j, by rw [hτ_edge j, ite_neg hij.symm, ite_pos rfl]⟩
      · have hki : k ≠ i := fun h => hne1 (h ▸ hi)
        have hkj : k ≠ j := fun h => hne2 (h ▸ hj)
        exact ⟨k, by rw [hτ_edge k, ite_neg hki, ite_neg hkj]⟩
  have hcard : (matchingEdgeSet τ).card = n := by
    rw [matchingEdgeSet, Finset.card_image_of_injective _ (matchingEdge_injective τ),
      Finset.card_univ, Fintype.card_fin]
  have hdisj_set : ∀ x ∈ matchingEdgeSet τ, ∀ y ∈ matchingEdgeSet τ, x ≠ y → EdgeDisjoint x y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨k₂, _, rfl⟩
    exact matchingEdge_disjoint τ (fun h => hxy (h ▸ rfl))
  obtain ⟨σ', hσ'_can, hσ'_set⟩ := exists_canonicalMatching_of_disjoint_edges hcard hdisj_set
  have hσ'_sign : Equiv.Perm.sign σ' = Equiv.Perm.sign π * Equiv.Perm.sign σ := by
    have hEq := sign_eq_of_matchingEdgeSet_eq (Finset.mem_filter.mp hσ'_can).2.1 hτ_lt hσ'_set
    rw [hEq, map_mul]
  have hfs_eq : matchingFinsupp σ' = matchingFinsupp τ := by
    ext e
    have h1 := matchingFinsupp_apply_le_one σ' e
    have h2 := matchingFinsupp_apply_le_one τ e
    have hs : e ∈ (matchingFinsupp σ').support ↔ e ∈ (matchingFinsupp τ).support := by
      rw [support_matchingFinsupp, support_matchingFinsupp, hσ'_set]
    by_cases hmem : e ∈ (matchingFinsupp σ').support
    · have hmem2 := hs.mp hmem
      have hp1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      have hp2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem2)
      omega
    · have hmem2 := mt hs.mpr hmem
      rw [Finsupp.notMem_support_iff.mp hmem, Finsupp.notMem_support_iff.mp hmem2]
  have hsum_eq : matchingFinsupp τ + (Finsupp.single e₁ 1 + Finsupp.single e₂ 1) =
      matchingFinsupp σ + (Finsupp.single f₁ 1 + Finsupp.single f₂ 1) := by
    have hsplit : ∀ (g : Fin n → UpperIdx (2 * n) →₀ ℕ),
        ∑ k : Fin n, g k =
          g i + g j + ∑ k ∈ (Finset.univ.erase i).erase j, g k := by
      intro g
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hjmem, add_assoc]
    unfold matchingFinsupp
    rw [hsplit (fun k => Finsupp.single (matchingEdge τ k) 1),
      hsplit (fun k => Finsupp.single (matchingEdge σ k) 1)]
    have hti : matchingEdge τ i = f₁ := by rw [hτ_edge i, ite_pos rfl]
    have htj : matchingEdge τ j = f₂ := by rw [hτ_edge j, ite_neg hij.symm, ite_pos rfl]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, Finsupp.single (matchingEdge τ k) 1 =
        ∑ k ∈ (Finset.univ.erase i).erase j, Finsupp.single (matchingEdge σ k) 1 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      rw [hτ_edge k, ite_neg hki, ite_neg hkj]
    rw [hti, htj, hi, hj, hrest]
    abel
  have _ := hdisj_f
  exact ⟨σ', hσ'_can, hσ'_sign, hσ'_set.trans hset_eq, hfs_eq.symm ▸ hsum_eq⟩

/-- **Soundness of `idealPfaffUnacc`:** Every degree-2 unacceptable edge pair annihilates both
`pfaffianPoly R n` and `hafnianPoly R n` over any commutative ring `R`. -/
theorem idealPfaffUnacc_le_apolarIdeal (R : Type*) [CommRing R] (n : ℕ) :
    idealPfaffUnacc R n ≤ apolarIdeal (pfaffianPoly R n) ∧
    idealPfaffUnacc R n ≤ apolarIdeal (hafnianPoly R n) := by
  have hX : ∀ e₁ e₂ : UpperIdx (2 * n),
      (MvPolynomial.X e₁ * MvPolynomial.X e₂ : MvPolynomial (UpperIdx (2 * n)) R) =
        MvPolynomial.monomial (Finsupp.single e₁ 1 + Finsupp.single e₂ 1) 1 := fun e₁ e₂ => by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  constructor <;>
  · rw [idealPfaffUnacc, Ideal.span_le]
    rintro g ⟨e₁, e₂, hnd, rfl⟩
    rw [SetLike.mem_coe, mem_apolarIdeal]
    ext γ
    rw [hX, coeff_contract_monomial, one_mul, coeff_zero']
    first
    | exact coeff_pfaffianPoly_eq_zero_of_not_matching (fun σ _ =>
        not_matchingFinsupp_of_not_edgeDisjoint hnd γ σ)
    | exact coeff_hafnianPoly_eq_zero_of_not_matching (fun σ _ =>
        not_matchingFinsupp_of_not_edgeDisjoint hnd γ σ)

/-- Helper: contracting `pfaffianPoly` by `pfaff4Gen₁` and `pfaff4Gen₂` gives `0` over any `R`. -/
theorem pfaff4Gen_contract_pfaffianPoly (R : Type*) [CommRing R] {n : ℕ}
    {a b c d : Fin (2 * n)} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    contract (pfaff4Gen₁ R hab hbc hcd) (pfaffianPoly R n) = 0 ∧
    contract (pfaff4Gen₂ R hab hbc hcd) (pfaffianPoly R n) = 0 := by
  have hX : ∀ e₁ e₂ : UpperIdx (2 * n),
      (MvPolynomial.X e₁ * MvPolynomial.X e₂ : MvPolynomial (UpperIdx (2 * n)) R) =
        MvPolynomial.monomial (Finsupp.single e₁ 1 + Finsupp.single e₂ 1) 1 := fun e₁ e₂ => by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  let e1 := edge4 a b hab
  let e2 := edge4 c d hcd
  let f1 := edge4 a c (lt_trans hab hbc)
  let f2 := edge4 b d (lt_trans hbc hcd)
  let g1 := edge4 a d (lt_trans hab (lt_trans hbc hcd))
  let g2 := edge4 b c hbc
  have hde : EdgeDisjoint e1 e2 :=
    ⟨ne_of_lt (lt_trans hab hbc), ne_of_lt (lt_trans hab (lt_trans hbc hcd)),
      ne_of_lt hbc, ne_of_lt (lt_trans hbc hcd)⟩
  have hdf : EdgeDisjoint f1 f2 :=
    ⟨ne_of_lt hab, ne_of_lt (lt_trans hab (lt_trans hbc hcd)),
      ne_of_gt hbc, ne_of_lt hcd⟩
  have hdg : EdgeDisjoint g1 g2 :=
    ⟨ne_of_lt hab, ne_of_lt (lt_trans hab hbc),
      ne_of_gt (lt_trans hbc hcd), ne_of_gt hcd⟩
  have hmem_of : ∀ (u v : UpperIdx (2 * n)) (γ : UpperIdx (2 * n) →₀ ℕ)
      (σ : Equiv.Perm (Fin (2 * n))),
      matchingFinsupp σ = Finsupp.single u 1 + Finsupp.single v 1 + γ →
      u ∈ matchingEdgeSet σ ∧ v ∈ matchingEdgeSet σ := by
    intro u v γ σ hσ
    constructor
    · rw [← support_matchingFinsupp, hσ, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.add_apply, Finsupp.single_eq_same]; omega
    · rw [← support_matchingFinsupp, hσ, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.add_apply, Finsupp.single_eq_same]; omega
  constructor
  · ext γ
    rw [pfaff4Gen₁, contract_add_left, coeff_add', coeff_zero', hX, hX,
      coeff_contract_monomial, coeff_contract_monomial, one_mul, one_mul]
    let π := Equiv.swap b c
    have hπ_sign : Equiv.Perm.sign π = -1 := Equiv.Perm.sign_swap (ne_of_lt hbc)
    have hπ_a : π a = a := Equiv.swap_apply_of_ne_of_ne (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc))
    have hπ_d : π d = d := Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hbc hcd)) (ne_of_gt hcd)
    by_cases h1 : ∃ σ ∈ canonicalMatchings n,
        matchingFinsupp σ = Finsupp.single e1 1 + Finsupp.single e2 1 + γ
    · rcases h1 with ⟨σ, hσ, hσ_eq⟩
      obtain ⟨hm1, hm2⟩ := hmem_of e1 e2 γ σ hσ_eq
      obtain ⟨σ', hσ', hsign', _, hfs'⟩ := canonicalMatching_repair_four hab hbc hcd π
        ⟨hπ_a, Equiv.swap_apply_left b c⟩ ⟨Equiv.swap_apply_right b c, hπ_d⟩
        (fun v _ hvb hvc _ => Equiv.swap_apply_of_ne_of_ne hvb hvc) hde hdf hσ hm1 hm2
      have hσ'_eq : matchingFinsupp σ' = Finsupp.single f1 1 + Finsupp.single f2 1 + γ := by
        apply add_right_cancel (b := Finsupp.single e1 1 + Finsupp.single e2 1)
        calc matchingFinsupp σ' + (Finsupp.single e1 1 + Finsupp.single e2 1)
            = matchingFinsupp σ + (Finsupp.single f1 1 + Finsupp.single f2 1) := hfs'
          _ = (Finsupp.single e1 1 + Finsupp.single e2 1 + γ) +
                (Finsupp.single f1 1 + Finsupp.single f2 1) := by rw [hσ_eq]
          _ = (Finsupp.single f1 1 + Finsupp.single f2 1 + γ) +
                (Finsupp.single e1 1 + Finsupp.single e2 1) := by abel
      change (pfaffianPoly R n).coeff (Finsupp.single e1 1 + Finsupp.single e2 1 + γ) +
        (pfaffianPoly R n).coeff (Finsupp.single f1 1 + Finsupp.single f2 1 + γ) = 0
      rw [← hσ_eq, ← hσ'_eq, coeff_pfaffianPoly_matching hσ, coeff_pfaffianPoly_matching hσ',
        hsign', hπ_sign]
      simp
    · by_cases h2 : ∃ τ ∈ canonicalMatchings n,
          matchingFinsupp τ = Finsupp.single f1 1 + Finsupp.single f2 1 + γ
      · rcases h2 with ⟨τ, hτ, hτ_eq⟩
        obtain ⟨hm1, hm2⟩ := hmem_of f1 f2 γ τ hτ_eq
        obtain ⟨τ', hτ', _, _, hfs'⟩ := canonicalMatching_repair_four hab hbc hcd π
          ⟨hπ_a, Equiv.swap_apply_right b c⟩ ⟨Equiv.swap_apply_left b c, hπ_d⟩
          (fun v _ hvc hvb _ => Equiv.swap_apply_of_ne_of_ne hvb hvc) hdf hde hτ hm1 hm2
        have hτ'_eq : matchingFinsupp τ' = Finsupp.single e1 1 + Finsupp.single e2 1 + γ := by
          apply add_right_cancel (b := Finsupp.single f1 1 + Finsupp.single f2 1)
          calc matchingFinsupp τ' + (Finsupp.single f1 1 + Finsupp.single f2 1)
              = matchingFinsupp τ + (Finsupp.single e1 1 + Finsupp.single e2 1) := hfs'
            _ = (Finsupp.single f1 1 + Finsupp.single f2 1 + γ) +
                  (Finsupp.single e1 1 + Finsupp.single e2 1) := by rw [hτ_eq]
            _ = (Finsupp.single e1 1 + Finsupp.single e2 1 + γ) +
                  (Finsupp.single f1 1 + Finsupp.single f2 1) := by abel
        exact absurd ⟨τ', hτ', hτ'_eq⟩ h1
      · push Not at h1 h2
        rw [coeff_pfaffianPoly_eq_zero_of_not_matching h1,
          coeff_pfaffianPoly_eq_zero_of_not_matching h2, add_zero]
  · ext γ
    rw [pfaff4Gen₂, contract_sub_left, coeff_sub', coeff_zero', hX, hX,
      coeff_contract_monomial, coeff_contract_monomial, one_mul, one_mul]
    let π := Equiv.swap c d * Equiv.swap b c
    have hπ_sign : Equiv.Perm.sign π = 1 := by
      simp [π, Equiv.Perm.sign_swap (ne_of_lt hcd), Equiv.Perm.sign_swap (ne_of_lt hbc)]
    have hπ_a : π a = a := by
      simp [π, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc)),
        Equiv.swap_apply_of_ne_of_ne (ne_of_lt (lt_trans hab hbc))
          (ne_of_lt (lt_trans hab (lt_trans hbc hcd)))]
    have hπ_b : π b = d := by simp [π]
    have hπ_c : π c = b := by
      simp [π, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hbc) (ne_of_lt (lt_trans hbc hcd))]
    have hπ_d : π d = c := by
      simp [π, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hbc hcd)) (ne_of_gt hcd)]
    have hπ_out : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d → π v = v := fun v _ hvb hvc hvd => by
      simp [π, Equiv.swap_apply_of_ne_of_ne hvb hvc, Equiv.swap_apply_of_ne_of_ne hvc hvd]
    by_cases h1 : ∃ σ ∈ canonicalMatchings n,
        matchingFinsupp σ = Finsupp.single e1 1 + Finsupp.single e2 1 + γ
    · rcases h1 with ⟨σ, hσ, hσ_eq⟩
      obtain ⟨hm1, hm2⟩ := hmem_of e1 e2 γ σ hσ_eq
      obtain ⟨σ', hσ', hsign', _, hfs'⟩ := canonicalMatching_repair_four hab hbc hcd π
        ⟨hπ_a, hπ_b⟩ ⟨hπ_c, hπ_d⟩ hπ_out hde hdg hσ hm1 hm2
      have hσ'_eq : matchingFinsupp σ' = Finsupp.single g1 1 + Finsupp.single g2 1 + γ := by
        apply add_right_cancel (b := Finsupp.single e1 1 + Finsupp.single e2 1)
        calc matchingFinsupp σ' + (Finsupp.single e1 1 + Finsupp.single e2 1)
            = matchingFinsupp σ + (Finsupp.single g1 1 + Finsupp.single g2 1) := hfs'
          _ = (Finsupp.single e1 1 + Finsupp.single e2 1 + γ) +
                (Finsupp.single g1 1 + Finsupp.single g2 1) := by rw [hσ_eq]
          _ = (Finsupp.single g1 1 + Finsupp.single g2 1 + γ) +
                (Finsupp.single e1 1 + Finsupp.single e2 1) := by abel
      change (pfaffianPoly R n).coeff (Finsupp.single e1 1 + Finsupp.single e2 1 + γ) -
        (pfaffianPoly R n).coeff (Finsupp.single g1 1 + Finsupp.single g2 1 + γ) = 0
      rw [← hσ_eq, ← hσ'_eq, coeff_pfaffianPoly_matching hσ, coeff_pfaffianPoly_matching hσ',
        hsign', hπ_sign, one_mul, sub_self]
    · by_cases h2 : ∃ τ ∈ canonicalMatchings n,
          matchingFinsupp τ = Finsupp.single g1 1 + Finsupp.single g2 1 + γ
      · rcases h2 with ⟨τ, hτ, hτ_eq⟩
        obtain ⟨hm1, hm2⟩ := hmem_of g1 g2 γ τ hτ_eq
        have hinv_a : π⁻¹ a = a := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hπ_a.symm
        have hinv_d : π⁻¹ d = b := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hπ_b.symm
        have hinv_b : π⁻¹ b = c := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hπ_c.symm
        have hinv_c : π⁻¹ c = d := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hπ_d.symm
        have hinv_out : ∀ v, v ≠ a → v ≠ d → v ≠ b → v ≠ c → π⁻¹ v = v :=
          fun v hva hvd hvb hvc => by
            rw [Equiv.Perm.inv_eq_iff_eq]; exact (hπ_out v hva hvb hvc hvd).symm
        obtain ⟨τ', hτ', _, _, hfs'⟩ := canonicalMatching_repair_four hab hbc hcd π⁻¹
          ⟨hinv_a, hinv_d⟩ ⟨hinv_b, hinv_c⟩ hinv_out hdg hde hτ hm1 hm2
        have hτ'_eq : matchingFinsupp τ' = Finsupp.single e1 1 + Finsupp.single e2 1 + γ := by
          apply add_right_cancel (b := Finsupp.single g1 1 + Finsupp.single g2 1)
          calc matchingFinsupp τ' + (Finsupp.single g1 1 + Finsupp.single g2 1)
              = matchingFinsupp τ + (Finsupp.single e1 1 + Finsupp.single e2 1) := hfs'
            _ = (Finsupp.single g1 1 + Finsupp.single g2 1 + γ) +
                  (Finsupp.single e1 1 + Finsupp.single e2 1) := by rw [hτ_eq]
            _ = (Finsupp.single e1 1 + Finsupp.single e2 1 + γ) +
                  (Finsupp.single g1 1 + Finsupp.single g2 1) := by abel
        exact absurd ⟨τ', hτ', hτ'_eq⟩ h1
      · push Not at h1 h2
        rw [coeff_pfaffianPoly_eq_zero_of_not_matching h1,
          coeff_pfaffianPoly_eq_zero_of_not_matching h2, sub_self]

/-- Helper: contracting `hafnianPoly` by `haf4Gen₁` and `haf4Gen₂` gives `0` over any `R`. -/
theorem haf4Gen_contract_hafnianPoly (R : Type*) [CommRing R] {n : ℕ}
    {a b c d : Fin (2 * n)} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    contract (haf4Gen₁ R hab hbc hcd) (hafnianPoly R n) = 0 ∧
    contract (haf4Gen₂ R hab hbc hcd) (hafnianPoly R n) = 0 := by
  have hX : ∀ e₁ e₂ : UpperIdx (2 * n),
      (MvPolynomial.X e₁ * MvPolynomial.X e₂ : MvPolynomial (UpperIdx (2 * n)) R) =
        MvPolynomial.monomial (Finsupp.single e₁ 1 + Finsupp.single e₂ 1) 1 := fun e₁ e₂ => by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  let e1 := edge4 a b hab
  let e2 := edge4 c d hcd
  let f1 := edge4 a c (lt_trans hab hbc)
  let f2 := edge4 b d (lt_trans hbc hcd)
  let g1 := edge4 a d (lt_trans hab (lt_trans hbc hcd))
  let g2 := edge4 b c hbc
  have hde : EdgeDisjoint e1 e2 :=
    ⟨ne_of_lt (lt_trans hab hbc), ne_of_lt (lt_trans hab (lt_trans hbc hcd)),
      ne_of_lt hbc, ne_of_lt (lt_trans hbc hcd)⟩
  have hdf : EdgeDisjoint f1 f2 :=
    ⟨ne_of_lt hab, ne_of_lt (lt_trans hab (lt_trans hbc hcd)), ne_of_gt hbc, ne_of_lt hcd⟩
  have hdg : EdgeDisjoint g1 g2 :=
    ⟨ne_of_lt hab, ne_of_lt (lt_trans hab hbc), ne_of_gt (lt_trans hbc hcd), ne_of_gt hcd⟩
  have hmem_of : ∀ (u v : UpperIdx (2 * n)) (γ : UpperIdx (2 * n) →₀ ℕ)
      (σ : Equiv.Perm (Fin (2 * n))),
      matchingFinsupp σ = Finsupp.single u 1 + Finsupp.single v 1 + γ →
      u ∈ matchingEdgeSet σ ∧ v ∈ matchingEdgeSet σ := by
    intro u v γ σ hσ
    constructor
    · rw [← support_matchingFinsupp, hσ, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.add_apply, Finsupp.single_eq_same]; omega
    · rw [← support_matchingFinsupp, hσ, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.add_apply, Finsupp.single_eq_same]; omega
  constructor
  · ext γ
    rw [haf4Gen₁, contract_sub_left, coeff_sub', coeff_zero', hX, hX,
      coeff_contract_monomial, coeff_contract_monomial, one_mul, one_mul]
    let π := Equiv.swap b c
    have hπ_a : π a = a := Equiv.swap_apply_of_ne_of_ne (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc))
    have hπ_d : π d = d := Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hbc hcd)) (ne_of_gt hcd)
    by_cases h1 : ∃ σ ∈ canonicalMatchings n,
        matchingFinsupp σ = Finsupp.single e1 1 + Finsupp.single e2 1 + γ
    · rcases h1 with ⟨σ, hσ, hσ_eq⟩
      obtain ⟨hm1, hm2⟩ := hmem_of e1 e2 γ σ hσ_eq
      obtain ⟨σ', hσ', _, _, hfs'⟩ := canonicalMatching_repair_four hab hbc hcd π
        ⟨hπ_a, Equiv.swap_apply_left b c⟩ ⟨Equiv.swap_apply_right b c, hπ_d⟩
        (fun v _ hvb hvc _ => Equiv.swap_apply_of_ne_of_ne hvb hvc) hde hdf hσ hm1 hm2
      have hσ'_eq : matchingFinsupp σ' = Finsupp.single f1 1 + Finsupp.single f2 1 + γ := by
        apply add_right_cancel (b := Finsupp.single e1 1 + Finsupp.single e2 1)
        calc matchingFinsupp σ' + (Finsupp.single e1 1 + Finsupp.single e2 1)
            = matchingFinsupp σ + (Finsupp.single f1 1 + Finsupp.single f2 1) := hfs'
          _ = (Finsupp.single e1 1 + Finsupp.single e2 1 + γ) +
                (Finsupp.single f1 1 + Finsupp.single f2 1) := by rw [hσ_eq]
          _ = (Finsupp.single f1 1 + Finsupp.single f2 1 + γ) +
                (Finsupp.single e1 1 + Finsupp.single e2 1) := by abel
      change (hafnianPoly R n).coeff (Finsupp.single e1 1 + Finsupp.single e2 1 + γ) -
        (hafnianPoly R n).coeff (Finsupp.single f1 1 + Finsupp.single f2 1 + γ) = 0
      rw [← hσ_eq, ← hσ'_eq, coeff_hafnianPoly_matching hσ, coeff_hafnianPoly_matching hσ', sub_self]
    · by_cases h2 : ∃ τ ∈ canonicalMatchings n,
          matchingFinsupp τ = Finsupp.single f1 1 + Finsupp.single f2 1 + γ
      · rcases h2 with ⟨τ, hτ, hτ_eq⟩
        obtain ⟨hm1, hm2⟩ := hmem_of f1 f2 γ τ hτ_eq
        obtain ⟨τ', hτ', _, _, hfs'⟩ := canonicalMatching_repair_four hab hbc hcd π
          ⟨hπ_a, Equiv.swap_apply_right b c⟩ ⟨Equiv.swap_apply_left b c, hπ_d⟩
          (fun v _ hvc hvb _ => Equiv.swap_apply_of_ne_of_ne hvb hvc) hdf hde hτ hm1 hm2
        have hτ'_eq : matchingFinsupp τ' = Finsupp.single e1 1 + Finsupp.single e2 1 + γ := by
          apply add_right_cancel (b := Finsupp.single f1 1 + Finsupp.single f2 1)
          calc matchingFinsupp τ' + (Finsupp.single f1 1 + Finsupp.single f2 1)
              = matchingFinsupp τ + (Finsupp.single e1 1 + Finsupp.single e2 1) := hfs'
            _ = (Finsupp.single f1 1 + Finsupp.single f2 1 + γ) +
                  (Finsupp.single e1 1 + Finsupp.single e2 1) := by rw [hτ_eq]
            _ = (Finsupp.single e1 1 + Finsupp.single e2 1 + γ) +
                  (Finsupp.single f1 1 + Finsupp.single f2 1) := by abel
        exact absurd ⟨τ', hτ', hτ'_eq⟩ h1
      · push Not at h1 h2
        rw [coeff_hafnianPoly_eq_zero_of_not_matching h1,
          coeff_hafnianPoly_eq_zero_of_not_matching h2, sub_self]
  · ext γ
    rw [haf4Gen₂, contract_sub_left, coeff_sub', coeff_zero', hX, hX,
      coeff_contract_monomial, coeff_contract_monomial, one_mul, one_mul]
    let π := Equiv.swap c d * Equiv.swap b c
    have hπ_a : π a = a := by
      simp [π, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc)),
        Equiv.swap_apply_of_ne_of_ne (ne_of_lt (lt_trans hab hbc))
          (ne_of_lt (lt_trans hab (lt_trans hbc hcd)))]
    have hπ_b : π b = d := by simp [π]
    have hπ_c : π c = b := by
      simp [π, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hbc) (ne_of_lt (lt_trans hbc hcd))]
    have hπ_d : π d = c := by
      simp [π, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hbc hcd)) (ne_of_gt hcd)]
    have hπ_out : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d → π v = v := fun v _ hvb hvc hvd => by
      simp [π, Equiv.swap_apply_of_ne_of_ne hvb hvc, Equiv.swap_apply_of_ne_of_ne hvc hvd]
    by_cases h1 : ∃ σ ∈ canonicalMatchings n,
        matchingFinsupp σ = Finsupp.single e1 1 + Finsupp.single e2 1 + γ
    · rcases h1 with ⟨σ, hσ, hσ_eq⟩
      obtain ⟨hm1, hm2⟩ := hmem_of e1 e2 γ σ hσ_eq
      obtain ⟨σ', hσ', _, _, hfs'⟩ := canonicalMatching_repair_four hab hbc hcd π
        ⟨hπ_a, hπ_b⟩ ⟨hπ_c, hπ_d⟩ hπ_out hde hdg hσ hm1 hm2
      have hσ'_eq : matchingFinsupp σ' = Finsupp.single g1 1 + Finsupp.single g2 1 + γ := by
        apply add_right_cancel (b := Finsupp.single e1 1 + Finsupp.single e2 1)
        calc matchingFinsupp σ' + (Finsupp.single e1 1 + Finsupp.single e2 1)
            = matchingFinsupp σ + (Finsupp.single g1 1 + Finsupp.single g2 1) := hfs'
          _ = (Finsupp.single e1 1 + Finsupp.single e2 1 + γ) +
                (Finsupp.single g1 1 + Finsupp.single g2 1) := by rw [hσ_eq]
          _ = (Finsupp.single g1 1 + Finsupp.single g2 1 + γ) +
                (Finsupp.single e1 1 + Finsupp.single e2 1) := by abel
      change (hafnianPoly R n).coeff (Finsupp.single e1 1 + Finsupp.single e2 1 + γ) -
        (hafnianPoly R n).coeff (Finsupp.single g1 1 + Finsupp.single g2 1 + γ) = 0
      rw [← hσ_eq, ← hσ'_eq, coeff_hafnianPoly_matching hσ, coeff_hafnianPoly_matching hσ', sub_self]
    · by_cases h2 : ∃ τ ∈ canonicalMatchings n,
          matchingFinsupp τ = Finsupp.single g1 1 + Finsupp.single g2 1 + γ
      · rcases h2 with ⟨τ, hτ, hτ_eq⟩
        obtain ⟨hm1, hm2⟩ := hmem_of g1 g2 γ τ hτ_eq
        have hinv_a : π⁻¹ a = a := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hπ_a.symm
        have hinv_d : π⁻¹ d = b := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hπ_b.symm
        have hinv_b : π⁻¹ b = c := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hπ_c.symm
        have hinv_c : π⁻¹ c = d := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hπ_d.symm
        have hinv_out : ∀ v, v ≠ a → v ≠ d → v ≠ b → v ≠ c → π⁻¹ v = v :=
          fun v hva hvd hvb hvc => by
            rw [Equiv.Perm.inv_eq_iff_eq]; exact (hπ_out v hva hvb hvc hvd).symm
        obtain ⟨τ', hτ', _, _, hfs'⟩ := canonicalMatching_repair_four hab hbc hcd π⁻¹
          ⟨hinv_a, hinv_d⟩ ⟨hinv_b, hinv_c⟩ hinv_out hdg hde hτ hm1 hm2
        have hτ'_eq : matchingFinsupp τ' = Finsupp.single e1 1 + Finsupp.single e2 1 + γ := by
          apply add_right_cancel (b := Finsupp.single g1 1 + Finsupp.single g2 1)
          calc matchingFinsupp τ' + (Finsupp.single g1 1 + Finsupp.single g2 1)
              = matchingFinsupp τ + (Finsupp.single e1 1 + Finsupp.single e2 1) := hfs'
            _ = (Finsupp.single g1 1 + Finsupp.single g2 1 + γ) +
                  (Finsupp.single e1 1 + Finsupp.single e2 1) := by rw [hτ_eq]
            _ = (Finsupp.single e1 1 + Finsupp.single e2 1 + γ) +
                  (Finsupp.single g1 1 + Finsupp.single g2 1) := by abel
        exact absurd ⟨τ', hτ', hτ'_eq⟩ h1
      · push Not at h1 h2
        rw [coeff_hafnianPoly_eq_zero_of_not_matching h1,
          coeff_hafnianPoly_eq_zero_of_not_matching h2, sub_self]

/-- **Soundness of `idealWPf`:** `idealWPf R n ≤ apolarIdeal (pfaffianPoly R n)` over any `R`. -/
theorem idealWPf_le_apolarIdeal_pfaffianPoly (R : Type*) [CommRing R] (n : ℕ) :
    idealWPf R n ≤ apolarIdeal (pfaffianPoly R n) := by
  rw [idealWPf, Ideal.span_le]
  rintro g (⟨a, b, c, d, hab, hbc, hcd, rfl | rfl⟩ | hU)
  · exact mem_apolarIdeal.mpr (pfaff4Gen_contract_pfaffianPoly R hab hbc hcd).1
  · exact mem_apolarIdeal.mpr (pfaff4Gen_contract_pfaffianPoly R hab hbc hcd).2
  · exact (idealPfaffUnacc_le_apolarIdeal R n).1 (Ideal.subset_span hU)

/-- **Soundness of `idealWHf`:** `idealWHf R n ≤ apolarIdeal (hafnianPoly R n)` over any `R`. -/
theorem idealWHf_le_apolarIdeal_hafnianPoly (R : Type*) [CommRing R] (n : ℕ) :
    idealWHf R n ≤ apolarIdeal (hafnianPoly R n) := by
  rw [idealWHf, Ideal.span_le]
  rintro g (⟨a, b, c, d, hab, hbc, hcd, rfl | rfl⟩ | hU)
  · exact mem_apolarIdeal.mpr (haf4Gen_contract_hafnianPoly R hab hbc hcd).1
  · exact mem_apolarIdeal.mpr (haf4Gen_contract_hafnianPoly R hab hbc hcd).2
  · exact (idealPfaffUnacc_le_apolarIdeal R n).2 (Ideal.subset_span hU)

/-- Helper: every non-acceptable edge monomial `monomial μ c` lies in `idealPfaffUnacc R n`. -/
theorem monomial_mem_idealPfaffUnacc_of_not_acceptable (R : Type*) [CommRing R] {n : ℕ}
    {μ : UpperIdx (2 * n) →₀ ℕ} (hμ : ¬ IsPfaffAcceptableMono μ) (c : R) :
    MvPolynomial.monomial μ c ∈ idealPfaffUnacc R n := by
  classical
  have hcases : (∃ e : UpperIdx (2 * n), 2 ≤ μ e) ∨
      (∃ e₁ ∈ μ.support, ∃ e₂ ∈ μ.support, e₁ ≠ e₂ ∧ ¬ EdgeDisjoint e₁ e₂) := by
    by_contra h; push Not at h
    apply hμ
    exact ⟨fun e => by have := h.1 e; omega, fun e₁ h1 e₂ h2 hne => h.2 e₁ h1 e₂ h2 hne⟩
  rcases hcases with ⟨e, he⟩ | ⟨e₁, h1, e₂, h2, h12, hnd⟩
  · let ν := μ - Finsupp.single e 2
    have hadd : ν + (Finsupp.single e 1 + Finsupp.single e 1) = μ := by
      ext r; simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hr : r = e
      · subst hr; simp only [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hr]
    have hfac : MvPolynomial.monomial μ c =
        MvPolynomial.monomial ν c * (MvPolynomial.X e * MvPolynomial.X e) := by
      have hX : (MvPolynomial.X e * MvPolynomial.X e : MvPolynomial (UpperIdx (2 * n)) R) =
          MvPolynomial.monomial (Finsupp.single e 1 + Finsupp.single e 1) 1 := by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      rw [hX, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
    rw [hfac]
    exact (idealPfaffUnacc R n).mul_mem_left _ (Ideal.subset_span ⟨e, e, fun h => h.1 rfl, rfl⟩)
  · let ν := μ - (Finsupp.single e₁ 1 + Finsupp.single e₂ 1)
    have hp1 : 1 ≤ μ e₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h1)
    have hp2 : 1 ≤ μ e₂ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h2)
    have hadd : ν + (Finsupp.single e₁ 1 + Finsupp.single e₂ 1) = μ := by
      ext r; simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hr1 : r = e₁
      · subst hr1; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h12]; omega
      · by_cases hr2 : r = e₂
        · subst hr2; rw [Finsupp.single_eq_of_ne hr1, Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hr1, Finsupp.single_eq_of_ne hr2]; omega
    have hfac : MvPolynomial.monomial μ c =
        MvPolynomial.monomial ν c * (MvPolynomial.X e₁ * MvPolynomial.X e₂) := by
      have hX : (MvPolynomial.X e₁ * MvPolynomial.X e₂ : MvPolynomial (UpperIdx (2 * n)) R) =
          MvPolynomial.monomial (Finsupp.single e₁ 1 + Finsupp.single e₂ 1) 1 := by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      rw [hX, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
    rw [hfac]
    exact (idealPfaffUnacc R n).mul_mem_left _ (Ideal.subset_span ⟨e₁, e₂, hnd, rfl⟩)

/-- Helper: support and vertex cardinalities of an acceptable edge monomial `μ`. -/
theorem pfaffAcceptable_cards {m : ℕ} {μ : UpperIdx m →₀ ℕ} (hacc : IsPfaffAcceptableMono μ) :
    μ.support.card = μ.degree ∧ (edgeMonoVertices μ).card = 2 * μ.degree := by
  have hsupp : μ.support.card = μ.degree := by
    have hsum : ∑ e ∈ μ.support, μ e = ∑ _e ∈ μ.support, 1 := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hpos : 1 ≤ μ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
      have hle := hacc.1 e
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    exact hsum.symm
  have h1 : (μ.support.image fun e => e.1.1).card = μ.support.card :=
    Finset.card_image_of_injOn fun e₁ h1 e₂ h2 hEq => by
      by_contra hne; exact (hacc.2 e₁ h1 e₂ h2 hne).1 hEq
  have h2 : (μ.support.image fun e => e.1.2).card = μ.support.card :=
    Finset.card_image_of_injOn fun e₁ h1 e₂ h2 hEq => by
      by_contra hne; exact (hacc.2 e₁ h1 e₂ h2 hne).2.2.2 hEq
  have hdisj : Disjoint (μ.support.image fun e => e.1.1) (μ.support.image fun e => e.1.2) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨e₂, he₂, hEq⟩
    by_cases hne : e₁ = e₂
    · subst hne; exact ne_of_lt e₁.2 hEq.symm
    · exact (hacc.2 e₁ he₁ e₂ he₂ hne).2.1 hEq.symm
  refine ⟨hsupp, ?_⟩
  rw [edgeMonoVertices, Finset.card_union_of_disjoint hdisj, h1, h2, hsupp]
  omega

/-- Helper: lifting a permutation `τ` on `Fin (2 * t)` to the tail `[2 * k, 2 * n)` preserves sign. -/
private def liftTailPerm {n k t : ℕ} (hkt : k + t = n) (τ : Equiv.Perm (Fin (2 * t))) :
    Equiv.Perm (Fin (2 * n)) where
  toFun x := if hx : x.1 < 2 * k then x else ⟨2 * k + (τ ⟨x.1 - 2 * k, by omega⟩).1, by omega⟩
  invFun x := if hx : x.1 < 2 * k then x else ⟨2 * k + (τ.symm ⟨x.1 - 2 * k, by omega⟩).1, by omega⟩
  left_inv x := by
    by_cases hx : x.1 < 2 * k
    · simp [hx]
    · have hge : ¬ (2 * k + (τ ⟨x.1 - 2 * k, by omega⟩).1 < 2 * k) := by omega
      simp only [hx, ↓reduceDIte, hge]
      apply Fin.ext
      have hsub : (⟨2 * k + (τ ⟨x.1 - 2 * k, by omega⟩).1 - 2 * k, by omega⟩ : Fin (2 * t)) =
          τ ⟨x.1 - 2 * k, by omega⟩ := Fin.ext (by simp)
      simp only [hsub, Equiv.symm_apply_apply]
      omega
  right_inv x := by
    by_cases hx : x.1 < 2 * k
    · simp [hx]
    · have hge : ¬ (2 * k + (τ.symm ⟨x.1 - 2 * k, by omega⟩).1 < 2 * k) := by omega
      simp only [hx, ↓reduceDIte, hge]
      apply Fin.ext
      have hsub : (⟨2 * k + (τ.symm ⟨x.1 - 2 * k, by omega⟩).1 - 2 * k, by omega⟩ : Fin (2 * t)) =
          τ.symm ⟨x.1 - 2 * k, by omega⟩ := Fin.ext (by simp)
      simp only [hsub, Equiv.apply_symm_apply]
      omega

private theorem sign_liftTailPerm {n k t : ℕ} (hkt : k + t = n) (τ : Equiv.Perm (Fin (2 * t))) :
    Equiv.Perm.sign (liftTailPerm hkt τ) = Equiv.Perm.sign τ := by
  have hmul : ∀ σ₁ σ₂, liftTailPerm hkt (σ₁ * σ₂) = liftTailPerm hkt σ₁ * liftTailPerm hkt σ₂ := by
    intro σ₁ σ₂; ext x
    change (if hx : x.1 < 2 * k then x else ⟨2 * k + ((σ₁ * σ₂) ⟨x.1 - 2 * k, by omega⟩).1, by omega⟩).1 = _
    by_cases hx : x.1 < 2 * k
    · simp [liftTailPerm, hx]
    · have hge : ¬ (2 * k + (σ₂ ⟨x.1 - 2 * k, by omega⟩).1 < 2 * k) := by omega
      simp only [Equiv.Perm.mul_apply, liftTailPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte, hge]
      simp
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
      have h1 : liftTailPerm hkt 1 = 1 := by
        ext x; by_cases hx : x.1 < 2 * k <;> simp [liftTailPerm, hx]
        omega
      rw [h1, map_one, map_one]
  | swap_mul τ a b hab ih =>
      rw [hmul, map_mul, map_mul, ih]
      let a' : Fin (2 * n) := ⟨2 * k + a.1, by omega⟩
      let b' : Fin (2 * n) := ⟨2 * k + b.1, by omega⟩
      have hab' : a' ≠ b' := fun h => hab (Fin.ext (by
        have := congrArg Fin.val h; simp [a', b'] at this; omega))
      have hsw : liftTailPerm hkt (Equiv.swap a b) = Equiv.swap a' b' := by
        ext x
        by_cases hx : x.1 < 2 * k
        · have hxa : x ≠ a' := fun h => by have := congrArg Fin.val h; simp [a'] at this; omega
          have hxb : x ≠ b' := fun h => by have := congrArg Fin.val h; simp [b'] at this; omega
          simp [liftTailPerm, hx, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        · by_cases hxa : x = a'
          · subst hxa
            simp [liftTailPerm, hx, a', b']
          · by_cases hxb : x = b'
            · subst hxb
              simp [liftTailPerm, hx, a', b']
            · have ha1 : (⟨x.1 - 2 * k, by omega⟩ : Fin (2 * t)) ≠ a := fun h =>
                hxa (Fin.ext (by have := congrArg Fin.val h; simp [a'] at this ⊢; omega))
              have hb1 : (⟨x.1 - 2 * k, by omega⟩ : Fin (2 * t)) ≠ b := fun h =>
                hxb (Fin.ext (by have := congrArg Fin.val h; simp [b'] at this ⊢; omega))
              simp only [liftTailPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte,
                Equiv.swap_apply_of_ne_of_ne ha1 hb1, Equiv.swap_apply_of_ne_of_ne hxa hxb]
              omega
      rw [hsw, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hab']

/-- **Multi-Edge Acceptable Contraction Theorem (`Lemmas 4.7 & 4.8` Core):**
Contracting `pfaffianPoly R n` (resp. `hafnianPoly R n`) by an acceptable degree-`k` edge monomial
`μ` yields `ε • pfaffianMinor R hI` for some sign `ε : ℤˣ` (resp. `hafnianMinor R hI`), where
`I = (edgeMonoVertices μ)ᶜ` has cardinality `2 * (n - k)`. -/
theorem contract_monomial_acceptable_pfaff_haf (R : Type*) [CommRing R] {n k : ℕ}
    {μ : UpperIdx (2 * n) →₀ ℕ} (hacc : IsPfaffAcceptableMono μ) (hdeg : μ.degree = k) :
    ∃ (hI : (edgeMonoVertices μ)ᶜ.card = 2 * (n - k)) (ε : ℤˣ),
      contract (MvPolynomial.monomial μ 1) (pfaffianPoly R n) = (ε : R) • pfaffianMinor R hI ∧
      contract (MvPolynomial.monomial μ 1) (hafnianPoly R n) = hafnianMinor R hI := by
  classical
  obtain ⟨hsupp, hverts⟩ := pfaffAcceptable_cards hacc
  rw [hdeg] at hsupp hverts
  have hkn : k ≤ n := by
    have hle : (edgeMonoVertices μ).card ≤ 2 * n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (edgeMonoVertices μ)
    omega
  let I : Finset (Fin (2 * n)) := (edgeMonoVertices μ)ᶜ
  have hI : I.card = 2 * (n - k) := by
    rw [Finset.card_compl, Fintype.card_fin, hverts]; omega
  let t := n - k
  have hkt : k + t = n := by omega
  let ι : Fin (2 * t) ↪o Fin (2 * n) := I.orderEmbOfFin hI
  let emb : UpperIdx (2 * t) ↪ UpperIdx (2 * n) := embedUpperIdx ι
  let eSeq : Fin k ≃ μ.support := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsupp])).symm
  -- Base bijection `ext₁ : Equiv.Perm (Fin (2 * n))` placing `μ.support` in first `k` slots and `ι` in last `t` slots.
  let fBase : Fin (2 * n) → Fin (2 * n) := fun x =>
    if hx : x.1 < 2 * k then
      if x.1 % 2 = 0 then (eSeq ⟨x.1 / 2, by omega⟩).1.1.1
      else (eSeq ⟨x.1 / 2, by omega⟩).1.1.2
    else ι ⟨x.1 - 2 * k, by omega⟩
  have hfBase_inj : Function.Injective fBase := by
    intro x y hxy
    by_cases hx : x.1 < 2 * k <;> by_cases hy : y.1 < 2 * k
    · simp only [fBase, hx, hy, ↓reduceDIte] at hxy
      let ix : Fin k := ⟨x.1 / 2, by omega⟩
      let iy : Fin k := ⟨y.1 / 2, by omega⟩
      by_cases px : x.1 % 2 = 0 <;> by_cases py : y.1 % 2 = 0
      · simp only [px, py, ↓reduceIte] at hxy
        have heq : eSeq ix = eSeq iy := by
          by_contra hne
          exact (hacc.2 _ (eSeq ix).2 _ (eSeq iy).2 (fun h => hne (Subtype.ext h))).1 hxy
        have hi : ix = iy := eSeq.injective heq
        exact Fin.ext (by have := congrArg Fin.val hi; simp [ix, iy] at this; omega)
      · simp only [px, py, ↓reduceIte] at hxy
        exfalso
        by_cases hEq : ix = iy
        · change (eSeq ix).1.1.1 = (eSeq iy).1.1.2 at hxy
          rw [hEq] at hxy; exact ne_of_lt (eSeq iy).1.2 hxy
        · exact (hacc.2 _ (eSeq ix).2 _ (eSeq iy).2 (fun h => hEq (eSeq.injective (Subtype.ext h)))).2.1 hxy
      · simp only [px, py, ↓reduceIte] at hxy
        exfalso
        by_cases hEq : ix = iy
        · change (eSeq ix).1.1.2 = (eSeq iy).1.1.1 at hxy
          rw [hEq] at hxy; exact ne_of_lt (eSeq iy).1.2 hxy.symm
        · exact (hacc.2 _ (eSeq ix).2 _ (eSeq iy).2 (fun h => hEq (eSeq.injective (Subtype.ext h)))).2.2.1 hxy
      · simp only [px, py, ↓reduceIte] at hxy
        have heq : eSeq ix = eSeq iy := by
          by_contra hne
          exact (hacc.2 _ (eSeq ix).2 _ (eSeq iy).2 (fun h => hne (Subtype.ext h))).2.2.2 hxy
        have hi : ix = iy := eSeq.injective heq
        exact Fin.ext (by have := congrArg Fin.val hi; simp [ix, iy] at this; omega)
    · exfalso
      simp only [fBase, hx, hy, ↓reduceDIte] at hxy
      have hmemI : ι ⟨y.1 - 2 * k, by omega⟩ ∈ I := Finset.orderEmbOfFin_mem I hI _
      have hmemV : fBase x ∈ edgeMonoVertices μ := by
        simp only [fBase, hx, ↓reduceDIte, edgeMonoVertices, Finset.mem_union, Finset.mem_image]
        split_ifs
        · exact Or.inl ⟨(eSeq ⟨x.1 / 2, by omega⟩).1, (eSeq _).2, rfl⟩
        · exact Or.inr ⟨(eSeq ⟨x.1 / 2, by omega⟩).1, (eSeq _).2, rfl⟩
      simp only [fBase, hx, ↓reduceDIte] at hmemV
      rw [hxy] at hmemV
      exact (Finset.mem_compl.mp hmemI) hmemV
    · exfalso
      simp only [fBase, hx, hy, ↓reduceDIte] at hxy
      have hmemI : ι ⟨x.1 - 2 * k, by omega⟩ ∈ I := Finset.orderEmbOfFin_mem I hI _
      have hmemV : fBase y ∈ edgeMonoVertices μ := by
        simp only [fBase, hy, ↓reduceDIte, edgeMonoVertices, Finset.mem_union, Finset.mem_image]
        split_ifs
        · exact Or.inl ⟨(eSeq ⟨y.1 / 2, by omega⟩).1, (eSeq _).2, rfl⟩
        · exact Or.inr ⟨(eSeq ⟨y.1 / 2, by omega⟩).1, (eSeq _).2, rfl⟩
      simp only [fBase, hy, ↓reduceDIte] at hmemV
      rw [← hxy] at hmemV
      exact (Finset.mem_compl.mp hmemI) hmemV
    · simp only [fBase, hx, hy, ↓reduceDIte] at hxy
      have := ι.injective hxy
      exact Fin.ext (by have := congrArg Fin.val this; simp at this; omega)
  let ext₁ : Equiv.Perm (Fin (2 * n)) :=
    Equiv.ofBijective fBase (Finite.injective_iff_bijective.mp hfBase_inj)
  -- For any `τ ∈ canonicalMatchings t`, `extτ = ext₁ * liftTailPerm hkt τ` realizes
  -- `μ + mapDomain emb (matchingFinsupp τ)` with sign `ext₁.sign * τ.sign`.
  have hext_tau : ∀ τ ∈ canonicalMatchings t,
      ∃ σ ∈ canonicalMatchings n,
        Equiv.Perm.sign σ = Equiv.Perm.sign ext₁ * Equiv.Perm.sign τ ∧
        matchingFinsupp σ = μ + Finsupp.mapDomain emb (matchingFinsupp τ) := by
    intro τ hτ
    have hτ_can := (Finset.mem_filter.mp hτ).2
    let pτ : Equiv.Perm (Fin (2 * n)) := ext₁ * liftTailPerm hkt τ
    have hpτ_lt : ∀ i : Fin n, pτ (evenFin i) < pτ (oddFin i) := by
      intro i
      by_cases hi : i.1 < k
      · have he1 : (evenFin i).1 < 2 * k := by simp [evenFin]; omega
        have ho1 : (oddFin i).1 < 2 * k := by simp [oddFin]; omega
        have h1 : pτ (evenFin i) = (eSeq ⟨i.1, hi⟩).1.1.1 := by
          change fBase (liftTailPerm hkt τ (evenFin i)) = _
          simp only [liftTailPerm, Equiv.coe_fn_mk, he1, ↓reduceDIte, fBase]
          have hm : (evenFin i).1 % 2 = 0 := by simp [evenFin]
          have hd : (⟨(evenFin i).1 / 2, by omega⟩ : Fin k) = ⟨i.1, hi⟩ := Fin.ext (by simp [evenFin])
          simp [hm, hd]
        have h2 : pτ (oddFin i) = (eSeq ⟨i.1, hi⟩).1.1.2 := by
          change fBase (liftTailPerm hkt τ (oddFin i)) = _
          simp only [liftTailPerm, Equiv.coe_fn_mk, ho1, ↓reduceDIte, fBase]
          have hm : (oddFin i).1 % 2 ≠ 0 := by simp [oddFin]
          have hd : (⟨(oddFin i).1 / 2, by omega⟩ : Fin k) = ⟨i.1, hi⟩ :=
            Fin.ext (by simp [oddFin]; omega)
          simp [hm, hd]
        rw [h1, h2]; exact (eSeq ⟨i.1, hi⟩).1.2
      · let j : Fin t := ⟨i.1 - k, by omega⟩
        have he1 : ¬ (evenFin i).1 < 2 * k := by simp [evenFin]; omega
        have ho1 : ¬ (oddFin i).1 < 2 * k := by simp [oddFin]; omega
        have he_sub : (⟨(evenFin i).1 - 2 * k, by omega⟩ : Fin (2 * t)) = evenFin j :=
          Fin.ext (by simp [evenFin, j]; omega)
        have ho_sub : (⟨(oddFin i).1 - 2 * k, by omega⟩ : Fin (2 * t)) = oddFin j :=
          Fin.ext (by simp [oddFin, j]; omega)
        have h1 : pτ (evenFin i) = ι (τ (evenFin j)) := by
          change fBase (liftTailPerm hkt τ (evenFin i)) = _
          simp only [liftTailPerm, Equiv.coe_fn_mk, he1, ↓reduceDIte, fBase]
          simp only [he_sub]
          exact Fin.ext (by simp)
        have h2 : pτ (oddFin i) = ι (τ (oddFin j)) := by
          change fBase (liftTailPerm hkt τ (oddFin i)) = _
          simp only [liftTailPerm, Equiv.coe_fn_mk, ho1, ↓reduceDIte, fBase]
          simp only [ho_sub]
          exact Fin.ext (by simp)
        rw [h1, h2]; exact ι.strictMono (hτ_can.1 j)
    have hcard_pτ : (matchingEdgeSet pτ).card = n := by
      rw [matchingEdgeSet, Finset.card_image_of_injective _ (matchingEdge_injective pτ),
        Finset.card_univ, Fintype.card_fin]
    have hdisj_pτ : ∀ x ∈ matchingEdgeSet pτ, ∀ y ∈ matchingEdgeSet pτ, x ≠ y → EdgeDisjoint x y := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      exact matchingEdge_disjoint pτ (fun h => hxy (h ▸ rfl))
    obtain ⟨σ, hσ_can, hσ_set⟩ := exists_canonicalMatching_of_disjoint_edges hcard_pτ hdisj_pτ
    have hsign_σ : Equiv.Perm.sign σ = Equiv.Perm.sign ext₁ * Equiv.Perm.sign τ := by
      rw [sign_eq_of_matchingEdgeSet_eq (Finset.mem_filter.mp hσ_can).2.1 hpτ_lt hσ_set,
        map_mul, sign_liftTailPerm]
    have hset_pτ : matchingEdgeSet pτ = μ.support ∪ (matchingEdgeSet τ).image emb := by
      ext e
      simp only [matchingEdgeSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        rw [matchingEdge_of_lt (hpτ_lt i)]
        by_cases hi : i.1 < k
        · left
          have he1 : (evenFin i).1 < 2 * k := by simp [evenFin]; omega
          have ho1 : (oddFin i).1 < 2 * k := by simp [oddFin]; omega
          have hEq : (⟨(pτ (evenFin i), pτ (oddFin i)), hpτ_lt i⟩ : UpperIdx (2 * n)) =
              (eSeq ⟨i.1, hi⟩).1 := by
            apply Subtype.ext; apply Prod.ext
            · change fBase (liftTailPerm hkt τ (evenFin i)) = _
              simp only [liftTailPerm, Equiv.coe_fn_mk, he1, ↓reduceDIte, fBase]
              have hm : (evenFin i).1 % 2 = 0 := by simp [evenFin]
              have hd : (⟨(evenFin i).1 / 2, by omega⟩ : Fin k) = ⟨i.1, hi⟩ :=
                Fin.ext (by simp [evenFin])
              simp [hm, hd]
            · change fBase (liftTailPerm hkt τ (oddFin i)) = _
              simp only [liftTailPerm, Equiv.coe_fn_mk, ho1, ↓reduceDIte, fBase]
              have hm : (oddFin i).1 % 2 ≠ 0 := by simp [oddFin]
              have hd : (⟨(oddFin i).1 / 2, by omega⟩ : Fin k) = ⟨i.1, hi⟩ :=
                Fin.ext (by simp [oddFin]; omega)
              simp [hm, hd]
          rw [hEq]; exact (eSeq ⟨i.1, hi⟩).2
        · right
          let j : Fin t := ⟨i.1 - k, by omega⟩
          refine ⟨matchingEdge τ j, ⟨j, rfl⟩, ?_⟩
          rw [matchingEdge_of_lt (hτ_can.1 j)]
          apply Subtype.ext; apply Prod.ext
          · change ι (τ (evenFin j)) = fBase (liftTailPerm hkt τ (evenFin i))
            have he1 : ¬ (evenFin i).1 < 2 * k := by simp [evenFin]; omega
            have he_sub : (⟨(evenFin i).1 - 2 * k, by omega⟩ : Fin (2 * t)) = evenFin j :=
              Fin.ext (by simp [evenFin, j]; omega)
            simp only [liftTailPerm, Equiv.coe_fn_mk, he1, ↓reduceDIte, fBase]
            simp only [he_sub]
            exact Fin.ext (by simp)
          · change ι (τ (oddFin j)) = fBase (liftTailPerm hkt τ (oddFin i))
            have ho1 : ¬ (oddFin i).1 < 2 * k := by simp [oddFin]; omega
            have ho_sub : (⟨(oddFin i).1 - 2 * k, by omega⟩ : Fin (2 * t)) = oddFin j :=
              Fin.ext (by simp [oddFin, j]; omega)
            simp only [liftTailPerm, Equiv.coe_fn_mk, ho1, ↓reduceDIte, fBase]
            simp only [ho_sub]
            exact Fin.ext (by simp)
      · rintro (he | ⟨e', ⟨j, rfl⟩, rfl⟩)
        · let r : Fin k := eSeq.symm ⟨e, he⟩
          let i : Fin n := ⟨r.1, by omega⟩
          refine ⟨i, ?_⟩
          rw [matchingEdge_of_lt (hpτ_lt i)]
          have he1 : (evenFin i).1 < 2 * k := by simp [evenFin, i]
          have ho1 : (oddFin i).1 < 2 * k := by simp [oddFin, i]; omega
          have hr_eq : (eSeq r).1 = e := congrArg Subtype.val (eSeq.apply_symm_apply ⟨e, he⟩)
          apply Subtype.ext; apply Prod.ext
          · change fBase (liftTailPerm hkt τ (evenFin i)) = e.1.1
            simp only [liftTailPerm, Equiv.coe_fn_mk, he1, ↓reduceDIte, fBase]
            have hm : (evenFin i).1 % 2 = 0 := by simp [evenFin]
            have hd : (⟨(evenFin i).1 / 2, by omega⟩ : Fin k) = r := Fin.ext (by simp [evenFin, i])
            simp [hm, hd, hr_eq]
          · change fBase (liftTailPerm hkt τ (oddFin i)) = e.1.2
            simp only [liftTailPerm, Equiv.coe_fn_mk, ho1, ↓reduceDIte, fBase]
            have hm : (oddFin i).1 % 2 ≠ 0 := by simp [oddFin]
            have hd : (⟨(oddFin i).1 / 2, by omega⟩ : Fin k) = r :=
              Fin.ext (by simp [oddFin, i]; omega)
            simp [hm, hd, hr_eq]
        · let i : Fin n := ⟨k + j.1, by omega⟩
          refine ⟨i, ?_⟩
          rw [matchingEdge_of_lt (hpτ_lt i), matchingEdge_of_lt (hτ_can.1 j)]
          have he1 : ¬ (evenFin i).1 < 2 * k := by simp [evenFin, i]
          have ho1 : ¬ (oddFin i).1 < 2 * k := by simp [oddFin, i]; omega
          have he_sub : (⟨(evenFin i).1 - 2 * k, by omega⟩ : Fin (2 * t)) = evenFin j :=
            Fin.ext (by simp [evenFin, i]; omega)
          have ho_sub : (⟨(oddFin i).1 - 2 * k, by omega⟩ : Fin (2 * t)) = oddFin j :=
            Fin.ext (by simp [oddFin, i]; omega)
          apply Subtype.ext; apply Prod.ext
          · change fBase (liftTailPerm hkt τ (evenFin i)) = ι (τ (evenFin j))
            simp only [liftTailPerm, Equiv.coe_fn_mk, he1, ↓reduceDIte, fBase]
            simp only [he_sub]
            exact Fin.ext (by simp)
          · change fBase (liftTailPerm hkt τ (oddFin i)) = ι (τ (oddFin j))
            simp only [liftTailPerm, Equiv.coe_fn_mk, ho1, ↓reduceDIte, fBase]
            simp only [ho_sub]
            exact Fin.ext (by simp)
    have hdisj_supp : Disjoint μ.support ((matchingEdgeSet τ).image emb) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he2 with ⟨e', _, rfl⟩
      have hv1 : ι e'.1.1 ∈ I := Finset.orderEmbOfFin_mem I hI _
      have hv2 : ι e'.1.1 ∈ edgeMonoVertices μ :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨emb e', he1, rfl⟩)
      exact (Finset.mem_compl.mp hv1) hv2
    have hfs_σ : matchingFinsupp σ = μ + Finsupp.mapDomain emb (matchingFinsupp τ) := by
      ext e
      rw [Finsupp.add_apply]
      have hσ_le := matchingFinsupp_apply_le_one σ e
      have hμ_le := hacc.1 e
      have hmd_le : Finsupp.mapDomain emb (matchingFinsupp τ) e ≤ 1 := by
        by_cases hr : e ∈ Set.range emb
        · rcases hr with ⟨e', rfl⟩
          rw [Finsupp.mapDomain_apply_of_injective emb.injective]
          exact matchingFinsupp_apply_le_one τ e'
        · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]; omega
      have hsupp_md : (Finsupp.mapDomain emb (matchingFinsupp τ)).support =
          (matchingEdgeSet τ).image emb := by
        rw [support_mapDomain_of_injective emb.injective, support_matchingFinsupp]
      by_cases hm1 : e ∈ μ.support
      · have hm2 : e ∉ (Finsupp.mapDomain emb (matchingFinsupp τ)).support := by
          rw [hsupp_md]; exact Finset.disjoint_left.mp hdisj_supp hm1
        have hmσ : e ∈ (matchingFinsupp σ).support := by
          rw [support_matchingFinsupp, hσ_set, hset_pτ]; exact Finset.mem_union_left _ hm1
        have hp1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm1)
        have hpσ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmσ)
        rw [Finsupp.notMem_support_iff.mp hm2]; omega
      · by_cases hm2 : e ∈ (Finsupp.mapDomain emb (matchingFinsupp τ)).support
        · have hmσ : e ∈ (matchingFinsupp σ).support := by
            rw [support_matchingFinsupp, hσ_set, hset_pτ, ← hsupp_md]
            exact Finset.mem_union_right _ hm2
          have hp2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm2)
          have hpσ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmσ)
          rw [Finsupp.notMem_support_iff.mp hm1]; omega
        · have hmσ : e ∉ (matchingFinsupp σ).support := by
            rw [support_matchingFinsupp, hσ_set, hset_pτ, ← hsupp_md, Finset.mem_union]
            exact not_or.mpr ⟨hm1, hm2⟩
          rw [Finsupp.notMem_support_iff.mp hmσ, Finsupp.notMem_support_iff.mp hm1,
            Finsupp.notMem_support_iff.mp hm2]
          rfl
    exact ⟨σ, hσ_can, hsign_σ, hfs_σ⟩
  -- Conversely, if `μ + γ = matchingFinsupp σ`, then `γ` is `mapDomain emb (matchingFinsupp τ)`.
  have hpull : ∀ (γ : UpperIdx (2 * n) →₀ ℕ) (σ : Equiv.Perm (Fin (2 * n))),
      σ ∈ canonicalMatchings n → matchingFinsupp σ = μ + γ →
      ∃ τ ∈ canonicalMatchings t, γ = Finsupp.mapDomain emb (matchingFinsupp τ) := by
    intro γ σ _ hσ_eq
    have hsub : μ.support ⊆ matchingEdgeSet σ := by
      intro e he
      rw [← support_matchingFinsupp, hσ_eq, Finsupp.mem_support_iff, Finsupp.add_apply]
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he); omega
    have hγ_le : ∀ e, γ e ≤ 1 := fun e => by
      have hle := matchingFinsupp_apply_le_one σ e
      rw [hσ_eq, Finsupp.add_apply] at hle; omega
    have hγ_supp : γ.support = matchingEdgeSet σ \ μ.support := by
      ext e
      rw [Finset.mem_sdiff, Finsupp.mem_support_iff, ← support_matchingFinsupp,
        Finsupp.mem_support_iff, hσ_eq, Finsupp.add_apply]
      have h1 := matchingFinsupp_apply_le_one σ e
      rw [hσ_eq, Finsupp.add_apply] at h1
      by_cases he : e ∈ μ.support
      · have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
        have hγ0 : γ e = 0 := by omega
        simp [he, hγ0]
      · have hμ0 := Finsupp.notMem_support_iff.mp he
        simp [he, hμ0]
    have hγ_in_I : ∀ e ∈ γ.support, e.1.1 ∈ I ∧ e.1.2 ∈ I := by
      intro e he
      rw [hγ_supp, Finset.mem_sdiff] at he
      constructor <;>
      · rw [Finset.mem_compl]; intro hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · rcases Finset.mem_image.mp hv1 with ⟨e', he', hEq⟩
          have hne : e ≠ e' := fun h => he.2 (h ▸ he')
          rcases Finset.mem_image.mp he.1 with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp (hsub he') with ⟨j, _, rfl⟩
          have hdisj := matchingEdge_disjoint σ (fun h : i = j => hne (h ▸ rfl))
          first | exact hdisj.1 hEq.symm | exact hdisj.2.2.1 hEq.symm
        · rcases Finset.mem_image.mp hv2 with ⟨e', he', hEq⟩
          have hne : e ≠ e' := fun h => he.2 (h ▸ he')
          rcases Finset.mem_image.mp he.1 with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp (hsub he') with ⟨j, _, rfl⟩
          have hdisj := matchingEdge_disjoint σ (fun h : i = j => hne (h ▸ rfl))
          first | exact hdisj.2.1 hEq.symm | exact hdisj.2.2.2 hEq.symm
    have hγ_range : ∀ e ∈ γ.support, e ∈ Set.range emb := by
      intro e he
      obtain ⟨h1, h2⟩ := hγ_in_I e he
      rcases (by rw [Finset.range_orderEmbOfFin I hI]; exact h1 : e.1.1 ∈ Set.range ι) with ⟨u, hu⟩
      rcases (by rw [Finset.range_orderEmbOfFin I hI]; exact h2 : e.1.2 ∈ Set.range ι) with ⟨v, hv⟩
      have huv : u < v := by
        have hlt : ι u < ι v := by rw [hu, hv]; exact e.2
        exact ι.lt_iff_lt.mp hlt
      exact ⟨⟨(u, v), huv⟩, Subtype.ext (Prod.ext hu hv)⟩
    let M' : Finset (UpperIdx (2 * t)) := Finset.univ.filter (fun e' => emb e' ∈ γ.support)
    have hM'_img : M'.image emb = γ.support := by
      ext e; simp only [Finset.mem_image, M', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e', he', rfl⟩; exact he'
      · intro he; rcases hγ_range e he with ⟨e', rfl⟩; exact ⟨e', he, rfl⟩
    have hM'_card : M'.card = t := by
      have hcard_γ : γ.support.card = t := by
        rw [hγ_supp, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
          matchingEdgeSet, Finset.card_image_of_injective _ (matchingEdge_injective σ),
          Finset.card_univ, Fintype.card_fin, hsupp]
      have h1 := Finset.card_image_of_injective M' emb.injective
      rw [hM'_img, hcard_γ] at h1
      exact h1.symm
    have hM'_disj : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → EdgeDisjoint e₁ e₂ := by
      intro e₁ h1 e₂ h2 hne
      have hm1 : emb e₁ ∈ matchingEdgeSet σ :=
        (Finset.mem_sdiff.mp (hγ_supp ▸ (Finset.mem_filter.mp h1).2)).1
      have hm2 : emb e₂ ∈ matchingEdgeSet σ :=
        (Finset.mem_sdiff.mp (hγ_supp ▸ (Finset.mem_filter.mp h2).2)).1
      rcases Finset.mem_image.mp hm1 with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp hm2 with ⟨j, _, hj⟩
      have hij : i ≠ j := fun h => hne (emb.injective (hi.symm.trans (h ▸ hj)))
      have hd := matchingEdge_disjoint σ hij
      rw [hi, hj] at hd
      exact ⟨fun h => hd.1 (congrArg ι h), fun h => hd.2.1 (congrArg ι h),
        fun h => hd.2.2.1 (congrArg ι h), fun h => hd.2.2.2 (congrArg ι h)⟩
    obtain ⟨τ, hτ_can, hτ_set⟩ := exists_canonicalMatching_of_disjoint_edges hM'_card hM'_disj
    refine ⟨τ, hτ_can, ?_⟩
    ext e
    have hmd_supp : (Finsupp.mapDomain emb (matchingFinsupp τ)).support = γ.support := by
      rw [support_mapDomain_of_injective emb.injective, support_matchingFinsupp, hτ_set, hM'_img]
    have hmd_le : Finsupp.mapDomain emb (matchingFinsupp τ) e ≤ 1 := by
      by_cases hr : e ∈ Set.range emb
      · rcases hr with ⟨e', rfl⟩
        rw [Finsupp.mapDomain_apply_of_injective emb.injective]
        exact matchingFinsupp_apply_le_one τ e'
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]; omega
    by_cases he : e ∈ γ.support
    · have hm := hmd_supp.symm ▸ he
      have h1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
      have h2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
      have h3 := hγ_le e
      omega
    · have hm : e ∉ (Finsupp.mapDomain emb (matchingFinsupp τ)).support := hmd_supp.symm ▸ he
      rw [Finsupp.notMem_support_iff.mp he, Finsupp.notMem_support_iff.mp hm]
  refine ⟨hI, Equiv.Perm.sign ext₁, ?_, ?_⟩
  · ext γ
    rw [coeff_contract_monomial, one_mul, MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hdom : ∃ τ ∈ canonicalMatchings t, γ = Finsupp.mapDomain emb (matchingFinsupp τ)
    · rcases hdom with ⟨τ, hτ, rfl⟩
      obtain ⟨σ, hσ, hsign, hfs⟩ := hext_tau τ hτ
      rw [← hfs, coeff_pfaffianPoly_matching hσ, hsign, pfaffianMinor,
        MvPolynomial.coeff_rename_mapDomain _ emb.injective, coeff_pfaffianPoly_matching hτ]
      simp
    · push Not at hdom
      have hlhs : (pfaffianPoly R n).coeff (μ + γ) = 0 := by
        apply coeff_pfaffianPoly_eq_zero_of_not_matching
        intro σ hσ hEq
        obtain ⟨τ, hτ, hγ⟩ := hpull γ σ hσ hEq
        exact hdom τ hτ hγ
      have hrhs : (pfaffianMinor R hI).coeff γ = 0 := by
        by_cases hr : ∃ δ : UpperIdx (2 * t) →₀ ℕ, Finsupp.mapDomain emb δ = γ
        · rcases hr with ⟨δ, rfl⟩
          rw [pfaffianMinor, MvPolynomial.coeff_rename_mapDomain _ emb.injective]
          exact coeff_pfaffianPoly_eq_zero_of_not_matching fun τ hτ hEq =>
            hdom τ hτ (hEq ▸ rfl)
        · push Not at hr
          rw [pfaffianMinor]
          apply MvPolynomial.coeff_rename_eq_zero
          intro δ hδ; exact absurd hδ (hr δ)
      rw [hlhs, hrhs, mul_zero]
  · ext γ
    rw [coeff_contract_monomial, one_mul]
    by_cases hdom : ∃ τ ∈ canonicalMatchings t, γ = Finsupp.mapDomain emb (matchingFinsupp τ)
    · rcases hdom with ⟨τ, hτ, rfl⟩
      obtain ⟨σ, hσ, _, hfs⟩ := hext_tau τ hτ
      rw [← hfs, coeff_hafnianPoly_matching hσ, hafnianMinor,
        MvPolynomial.coeff_rename_mapDomain _ emb.injective, coeff_hafnianPoly_matching hτ]
    · push Not at hdom
      have hlhs : (hafnianPoly R n).coeff (μ + γ) = 0 := by
        apply coeff_hafnianPoly_eq_zero_of_not_matching
        intro σ hσ hEq
        obtain ⟨τ, hτ, hγ⟩ := hpull γ σ hσ hEq
        exact hdom τ hτ hγ
      have hrhs : (hafnianMinor R hI).coeff γ = 0 := by
        by_cases hr : ∃ δ : UpperIdx (2 * t) →₀ ℕ, Finsupp.mapDomain emb δ = γ
        · rcases hr with ⟨δ, rfl⟩
          rw [hafnianMinor, MvPolynomial.coeff_rename_mapDomain _ emb.injective]
          exact coeff_hafnianPoly_eq_zero_of_not_matching fun τ hτ hEq =>
            hdom τ hτ (hEq ▸ rfl)
        · push Not at hr
          rw [hafnianMinor]
          apply MvPolynomial.coeff_rename_eq_zero
          intro δ hδ; exact absurd hδ (hr δ)
      rw [hlhs, hrhs]

private theorem pfaffianMinor_congr {R : Type*} [CommRing R] {n t : ℕ}
    {I₁ I₂ : Finset (Fin (2 * n))} (h1 : I₁.card = 2 * t) (h2 : I₂.card = 2 * t) (h : I₁ = I₂) :
    pfaffianMinor R h1 = pfaffianMinor R h2 := by
  subst h; rfl

private theorem hafnianMinor_congr {R : Type*} [CommRing R] {n t : ℕ}
    {I₁ I₂ : Finset (Fin (2 * n))} (h1 : I₁.card = 2 * t) (h2 : I₂.card = 2 * t) (h : I₁ = I₂) :
    hafnianMinor R h1 = hafnianMinor R h2 := by
  subst h; rfl

/-- Helper: given any `I : Finset (Fin (2 * n))` with `I.card = 2 * (n - k)` (`k ≤ n`), there is
an acceptable degree-`k` edge monomial `μ` whose vertex set is `Iᶜ`. -/
private theorem exists_acceptable_mono_of_compl {n k : ℕ} (hk : k ≤ n)
    {I : Finset (Fin (2 * n))} (hI : I.card = 2 * (n - k)) :
    ∃ μ : UpperIdx (2 * n) →₀ ℕ,
      IsPfaffAcceptableMono μ ∧ μ.degree = k ∧ (edgeMonoVertices μ)ᶜ = I := by
  have hIc : Iᶜ.card = 2 * k := by rw [Finset.card_compl, Fintype.card_fin, hI]; omega
  let emb := embedUpperIdx (Iᶜ.orderEmbOfFin hIc)
  let μ := Finsupp.mapDomain emb (matchingFinsupp (1 : Equiv.Perm (Fin (2 * k))))
  have hacc : IsPfaffAcceptableMono μ := by
    constructor
    · intro e
      by_cases hr : e ∈ Set.range emb
      · rcases hr with ⟨e', rfl⟩
        rw [Finsupp.mapDomain_apply_of_injective emb.injective]
        exact matchingFinsupp_apply_le_one 1 e'
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]; omega
    · intro e₁ h1 e₂ h2 hne
      rw [support_mapDomain_of_injective emb.injective, support_matchingFinsupp,
        Finset.mem_image] at h1 h2
      rcases h1 with ⟨u₁, hu₁, rfl⟩; rcases h2 with ⟨u₂, hu₂, rfl⟩
      rcases Finset.mem_image.mp hu₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hne (h ▸ rfl)
      have hd := matchingEdge_disjoint (1 : Equiv.Perm (Fin (2 * k))) hij
      let ι := Iᶜ.orderEmbOfFin hIc
      exact ⟨fun h => hd.1 (ι.injective h), fun h => hd.2.1 (ι.injective h),
        fun h => hd.2.2.1 (ι.injective h), fun h => hd.2.2.2 (ι.injective h)⟩
  have hdeg : μ.degree = k := by
    simp only [μ, finsupp_degree_mapDomain, matchingFinsupp_degree]
  have hverts : edgeMonoVertices μ = Iᶜ := by
    have hcoeff : (hafnianMinor ℤ hIc).coeff μ = 1 := by
      simp only [μ, hafnianMinor]
      rw [MvPolynomial.coeff_rename_mapDomain _ emb.injective,
        coeff_hafnianPoly_matching (one_mem_canonicalMatchings k)]
    exact edgeMonoVertices_of_mem_hafnianMinor hIc
      (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))
  exact ⟨μ, hacc, hdeg, by rw [hverts, compl_compl]⟩

/-- **Repaired Lemma 4.8 (Pfaffian, `[SH12-E4]`):** For every `[Field F]` and `k ≤ n`,
`contractSpace F k (pfaffianPoly F n) = pfaffianMinorSpace F n (n - k)`. -/
theorem lem4_8_contractSpace_pfaffianPoly (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n) :
    contractSpace F k (pfaffianPoly F n) = pfaffianMinorSpace F n (n - k) := by
  classical
  apply le_antisymm
  · rintro _ ⟨⟨g, hg⟩, rfl⟩
    change contract g (pfaffianPoly F n) ∈ pfaffianMinorSpace F n (n - k)
    rw [MvPolynomial.mem_homogeneousSubmodule] at hg
    rw [MvPolynomial.as_sum g, contract_sum_left]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    have hdeg : μ.degree = k :=
      (weight_one_eq_degree μ).symm.trans (hg (MvPolynomial.mem_support_iff.mp hμ))
    rw [show MvPolynomial.monomial μ (g.coeff μ) = g.coeff μ • MvPolynomial.monomial μ (1 : F) by
      simp [MvPolynomial.smul_monomial], contract_smul_left]
    refine Submodule.smul_mem _ _ ?_
    by_cases hacc : IsPfaffAcceptableMono μ
    · obtain ⟨hI, ε, hpf, _⟩ := contract_monomial_acceptable_pfaff_haf F hacc hdeg
      rw [hpf]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(edgeMonoVertices μ)ᶜ, hI⟩, rfl⟩)
    · have h0 : contract (MvPolynomial.monomial μ (1 : F)) (pfaffianPoly F n) = 0 :=
        mem_apolarIdeal.mp ((idealPfaffUnacc_le_apolarIdeal F n).1
          (monomial_mem_idealPfaffUnacc_of_not_acceptable F hacc 1))
      rw [h0]; exact Submodule.zero_mem _
  · rw [pfaffianMinorSpace, Submodule.span_le]
    rintro _ ⟨⟨I, hI⟩, rfl⟩
    rw [SetLike.mem_coe, mem_contractSpace_iff]
    obtain ⟨μ, hacc, hdeg, hIeq⟩ := exists_acceptable_mono_of_compl hk hI
    obtain ⟨hI', ε, hpf, _⟩ := contract_monomial_acceptable_pfaff_haf F hacc hdeg
    refine ⟨(ε : F)⁻¹ • MvPolynomial.monomial μ 1, ?_, ?_⟩
    · rw [MvPolynomial.smul_eq_C_mul]
      have hmon : (MvPolynomial.monomial μ (1 : F)).IsHomogeneous k := by
        rw [← hdeg]; exact isHomogeneous_monomial_degree μ (1 : F)
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ ((ε : F)⁻¹)).mul hmon
    · have hεne : (ε : F) ≠ 0 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      rw [contract_smul_left, hpf, smul_smul, inv_mul_cancel₀ hεne, one_smul]
      exact pfaffianMinor_congr hI' hI hIeq

/-- **Repaired Lemma 4.8 (Hafnian Dual):** For every `[Field F]` and `k ≤ n`,
`contractSpace F k (hafnianPoly F n) = hafnianMinorSpace F n (n - k)`. -/
theorem lem4_8_contractSpace_hafnianPoly (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n) :
    contractSpace F k (hafnianPoly F n) = hafnianMinorSpace F n (n - k) := by
  classical
  apply le_antisymm
  · rintro _ ⟨⟨g, hg⟩, rfl⟩
    change contract g (hafnianPoly F n) ∈ hafnianMinorSpace F n (n - k)
    rw [MvPolynomial.mem_homogeneousSubmodule] at hg
    rw [MvPolynomial.as_sum g, contract_sum_left]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    have hdeg : μ.degree = k :=
      (weight_one_eq_degree μ).symm.trans (hg (MvPolynomial.mem_support_iff.mp hμ))
    rw [show MvPolynomial.monomial μ (g.coeff μ) = g.coeff μ • MvPolynomial.monomial μ (1 : F) by
      simp [MvPolynomial.smul_monomial], contract_smul_left]
    refine Submodule.smul_mem _ _ ?_
    by_cases hacc : IsPfaffAcceptableMono μ
    · obtain ⟨hI, _, _, hhf⟩ := contract_monomial_acceptable_pfaff_haf F hacc hdeg
      rw [hhf]
      exact Submodule.subset_span ⟨⟨(edgeMonoVertices μ)ᶜ, hI⟩, rfl⟩
    · have h0 : contract (MvPolynomial.monomial μ (1 : F)) (hafnianPoly F n) = 0 :=
        mem_apolarIdeal.mp ((idealPfaffUnacc_le_apolarIdeal F n).2
          (monomial_mem_idealPfaffUnacc_of_not_acceptable F hacc 1))
      rw [h0]; exact Submodule.zero_mem _
  · rw [hafnianMinorSpace, Submodule.span_le]
    rintro _ ⟨⟨I, hI⟩, rfl⟩
    rw [SetLike.mem_coe, mem_contractSpace_iff]
    obtain ⟨μ, hacc, hdeg, hIeq⟩ := exists_acceptable_mono_of_compl hk hI
    obtain ⟨hI', _, _, hhf⟩ := contract_monomial_acceptable_pfaff_haf F hacc hdeg
    refine ⟨MvPolynomial.monomial μ 1,
      by rw [← hdeg]; exact isHomogeneous_monomial_degree μ (1 : F), ?_⟩
    rw [hhf]
    exact hafnianMinor_congr hI' hI hIeq

/-- **Lemma 4.7 (Degree `n - 2` Contractions Produce `4`-Pfaffians / `4`-Hafnians):**
For `2 ≤ n`, contracting `pfaffianPoly F n` (resp. `hafnianPoly F n`) in degree `n - 2` generates
exactly `pfaffianMinorSpace F n 2` (resp. `hafnianMinorSpace F n 2`). -/
theorem lem4_7_contractSpace_n_sub_two (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    contractSpace F (n - 2) (pfaffianPoly F n) = pfaffianMinorSpace F n 2 ∧
    contractSpace F (n - 2) (hafnianPoly F n) = hafnianMinorSpace F n 2 := by
  have hsub : n - (n - 2) = 2 := by omega
  constructor
  · rw [lem4_8_contractSpace_pfaffianPoly F (Nat.sub_le n 2), hsub]
  · rw [lem4_8_contractSpace_hafnianPoly F (Nat.sub_le n 2), hsub]

/-- **Corollary 4.4 (Pfaffian Hilbert Function):** For every `[Field F]`, `n`, and `t`,
`hilbertFunc F (pfaffianPoly F n) t = (2 * n).choose (2 * t)`. -/
theorem hilbertFunc_pfaffianPoly (F : Type*) [Field F] (n t : ℕ) :
    hilbertFunc F (pfaffianPoly F n) t = (2 * n).choose (2 * t) := by
  rw [hilbertFunc_eq_finrank_contractSpace]
  by_cases ht : t ≤ n
  · rw [lem4_8_contractSpace_pfaffianPoly F ht, finrank_pfaffianMinorSpace,
      show 2 * (n - t) = 2 * n - 2 * t by omega, Nat.choose_symm (by omega)]
  · have hbot : contractSpace F t (pfaffianPoly F n) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨⟨g, hg⟩, rfl⟩
      rw [Submodule.mem_bot]
      exact contract_eq_zero_of_lt ((MvPolynomial.mem_homogeneousSubmodule t g).mp hg)
        (pfaffianPoly_isHomogeneous F n) (by omega)
    rw [hbot, finrank_bot, Nat.choose_eq_zero_of_lt (by omega)]

/-- **Corollary 4.4 (Hafnian Hilbert Function):** For every `[Field F]`, `n`, and `t`,
`hilbertFunc F (hafnianPoly F n) t = (2 * n).choose (2 * t)`. -/
theorem hilbertFunc_hafnianPoly (F : Type*) [Field F] (n t : ℕ) :
    hilbertFunc F (hafnianPoly F n) t = (2 * n).choose (2 * t) := by
  rw [hilbertFunc_eq_finrank_contractSpace]
  by_cases ht : t ≤ n
  · rw [lem4_8_contractSpace_hafnianPoly F ht, finrank_hafnianMinorSpace,
      show 2 * (n - t) = 2 * n - 2 * t by omega, Nat.choose_symm (by omega)]
  · have hbot : contractSpace F t (hafnianPoly F n) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨⟨g, hg⟩, rfl⟩
      rw [Submodule.mem_bot]
      exact contract_eq_zero_of_lt ((MvPolynomial.mem_homogeneousSubmodule t g).mp hg)
        (hafnianPoly_isHomogeneous F n) (by omega)
    rw [hbot, finrank_bot, Nat.choose_eq_zero_of_lt (by omega)]

/-- **Corollary 4.4 (Pfaffian Total Apolar Algebra Dimension):** For `1 ≤ n`,
`finrank (S / Ann(Pf_{2n})) = 2 ^ (2 * n - 1)` over every `[Field F]`. -/
theorem finrank_quotient_apolarIdeal_pfaffianPoly (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank F (MvPolynomial (UpperIdx (2 * n)) F ⧸ apolarIdeal (pfaffianPoly F n)) =
      2 ^ (2 * n - 1) := by
  rw [(finrank_quotient_apolarIdeal F (pfaffianPoly_isHomogeneous F n)).2]
  simp_rw [hilbertFunc_pfaffianPoly]
  exact sum_choose_even_eq_pow hn

/-- **Corollary 4.4 (Hafnian Total Apolar Algebra Dimension):** For `1 ≤ n`,
`finrank (S / Ann(Hf_{2n})) = 2 ^ (2 * n - 1)` over every `[Field F]`. -/
theorem finrank_quotient_apolarIdeal_hafnianPoly (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank F (MvPolynomial (UpperIdx (2 * n)) F ⧸ apolarIdeal (hafnianPoly F n)) =
      2 ^ (2 * n - 1) := by
  rw [(finrank_quotient_apolarIdeal F (hafnianPoly_isHomogeneous F n)).2]
  simp_rw [hilbertFunc_hafnianPoly]
  exact sum_choose_even_eq_pow hn

/-! ## Section 2: Repaired `Proposition 4.9`, `Corollary 4.10`, `Theorem 4.11`, `Theorem 4.14`,
`Lemma 4.6`, and Section 4 Errata Witnesses -/

/-- Helper: decompose a 4-element `Finset` into the union of two pairs. -/
private theorem finset_four_eq_union_pair {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = ({a, b} : Finset α) ∪ {c, d} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Helper: swap the middle elements across a union of two pairs. -/
private theorem finset_union_pair_swap {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b} : Finset α) ∪ {c, d} = ({a, c} : Finset α) ∪ {b, d} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Helper: every disjoint pair of edges covering `{a < b < c < d}` is one of the 3 canonical
matchings `{(a,b),(c,d)}`, `{(a,c),(b,d)}`, `{(a,d),(b,c)}`. -/
private theorem classify_four_matching {m : ℕ} {a b c d : Fin m}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (u₁ u₂ : UpperIdx m) (hdu : EdgeDisjoint u₁ u₂)
    (hcov : ({u₁.1.1, u₁.1.2, u₂.1.1, u₂.1.2} : Finset (Fin m)) = {a, b, c, d}) :
    (u₁ = edge4 a b hab ∧ u₂ = edge4 c d hcd) ∨
    (u₁ = edge4 c d hcd ∧ u₂ = edge4 a b hab) ∨
    (u₁ = edge4 a c (lt_trans hab hbc) ∧ u₂ = edge4 b d (lt_trans hbc hcd)) ∨
    (u₁ = edge4 b d (lt_trans hbc hcd) ∧ u₂ = edge4 a c (lt_trans hab hbc)) ∨
    (u₁ = edge4 a d (lt_trans hab (lt_trans hbc hcd)) ∧ u₂ = edge4 b c hbc) ∨
    (u₁ = edge4 b c hbc ∧ u₂ = edge4 a d (lt_trans hab (lt_trans hbc hcd))) := by
  have hmk : ∀ (x y : UpperIdx m), x.1.1 = y.1.1 → x.1.2 = y.1.2 → x = y :=
    fun _ _ h1 h2 => Subtype.ext (Prod.ext h1 h2)
  have hmem4 : ∀ v ∈ ({u₁.1.1, u₁.1.2, u₂.1.1, u₂.1.2} : Finset (Fin m)),
      v = a ∨ v = b ∨ v = c ∨ v = d := fun v hv => by
    rw [hcov] at hv; simpa only [Finset.mem_insert, Finset.mem_singleton] using hv
  have ha_le : ∀ v ∈ ({u₁.1.1, u₁.1.2, u₂.1.1, u₂.1.2} : Finset (Fin m)), a ≤ v := by
    intro v hv
    rcases hmem4 v hv with rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact le_of_lt hab
    · exact le_of_lt (lt_trans hab hbc)
    · exact le_of_lt (lt_trans hab (lt_trans hbc hcd))
  have hpair_eq : ∀ (w : UpperIdx m) (x y : Fin m), x < y →
      ({w.1.1, w.1.2} : Finset (Fin m)) = {x, y} → w.1.1 = x ∧ w.1.2 = y := by
    intro w x y hxy hw
    have h1 : w.1.1 ∈ ({x, y} : Finset (Fin m)) := by rw [← hw]; simp
    have h2 : w.1.2 ∈ ({x, y} : Finset (Fin m)) := by rw [← hw]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exfalso; exact ne_of_lt w.2 (h1.trans h2.symm)
    · exact ⟨h1, h2⟩
    · exfalso; have hlt := w.2; rw [h1, h2] at hlt; exact lt_asymm hlt hxy
    · exfalso; exact ne_of_lt w.2 (h1.trans h2.symm)
  have hcompl_pair : ∀ (w₁ w₂ : UpperIdx m) (x y z : Fin m),
      EdgeDisjoint w₁ w₂ →
      ({w₁.1.1, w₁.1.2, w₂.1.1, w₂.1.2} : Finset (Fin m)) = {a, b, c, d} →
      w₁.1.1 = a → w₁.1.2 = x →
      ({a, x, y, z} : Finset (Fin m)) = {a, b, c, d} →
      a ≠ x → a ≠ y → a ≠ z → x ≠ y → x ≠ z → y < z →
      w₂.1.1 = y ∧ w₂.1.2 = z := by
    intro w₁ w₂ x y z hdw hcv hw1a hw1x hperm hax hay haz hxy hxz hyz
    refine hpair_eq w₂ y z hyz ?_
    ext v
    have hveq : v ∈ ({w₁.1.1, w₁.1.2, w₂.1.1, w₂.1.2} : Finset (Fin m)) ↔
        v ∈ ({a, x, y, z} : Finset (Fin m)) := by rw [hcv, hperm]
    simp only [Finset.mem_insert, Finset.mem_singleton, hw1a, hw1x] at hveq ⊢
    have h2a : w₂.1.1 ≠ a ∧ w₂.1.2 ≠ a := ⟨(hw1a ▸ hdw.1).symm, (hw1a ▸ hdw.2.1).symm⟩
    have h2x : w₂.1.1 ≠ x ∧ w₂.1.2 ≠ x := ⟨(hw1x ▸ hdw.2.2.1).symm, (hw1x ▸ hdw.2.2.2).symm⟩
    have _ := hax
    constructor
    · rintro (rfl | rfl)
      · rcases hveq.mp (Or.inr (Or.inr (Or.inl rfl))) with h | h | h | h
        · exact absurd h h2a.1
        · exact absurd h h2x.1
        · exact Or.inl h
        · exact Or.inr h
      · rcases hveq.mp (Or.inr (Or.inr (Or.inr rfl))) with h | h | h | h
        · exact absurd h h2a.2
        · exact absurd h h2x.2
        · exact Or.inl h
        · exact Or.inr h
    · rintro (rfl | rfl)
      · rcases hveq.mpr (Or.inr (Or.inr (Or.inl rfl))) with h | h | h | h
        · exact absurd h.symm hay
        · exact absurd h.symm hxy
        · exact Or.inl h
        · exact Or.inr h
      · rcases hveq.mpr (Or.inr (Or.inr (Or.inr rfl))) with h | h | h | h
        · exact absurd h.symm haz
        · exact absurd h.symm hxz
        · exact Or.inl h
        · exact Or.inr h
  have hperm_acbd : ({a, c, b, d} : Finset (Fin m)) = {a, b, c, d} := by
    congr 1; exact Finset.insert_comm c b {d}
  have hperm_adbc : ({a, d, b, c} : Finset (Fin m)) = {a, b, c, d} := by
    congr 1; rw [Finset.insert_comm d b]; congr 1; exact Finset.pair_comm d c
  have ha_in : a ∈ ({u₁.1.1, u₁.1.2, u₂.1.1, u₂.1.2} : Finset (Fin m)) := by rw [hcov]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
  have hdu_symm : EdgeDisjoint u₂ u₁ :=
    ⟨hdu.1.symm, hdu.2.2.1.symm, hdu.2.1.symm, hdu.2.2.2.symm⟩
  have hcov_symm : ({u₂.1.1, u₂.1.2, u₁.1.1, u₁.1.2} : Finset (Fin m)) = {a, b, c, d} := by
    rw [← hcov, finset_four_eq_union_pair, finset_four_eq_union_pair, Finset.union_comm]
  rcases ha_in with ha1 | ha2 | ha3 | ha4
  · rcases hmem4 u₁.1.2 (by simp) with h1 | h1 | h1 | h1
    · exfalso; exact ne_of_lt u₁.2 (ha1.symm.trans h1.symm)
    · obtain ⟨h2a, h2b⟩ := hcompl_pair u₁ u₂ b c d hdu hcov ha1.symm h1 rfl
        (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc)) (ne_of_lt (lt_trans hab (lt_trans hbc hcd)))
        (ne_of_lt hbc) (ne_of_lt (lt_trans hbc hcd)) hcd
      exact Or.inl ⟨hmk _ _ ha1.symm h1, hmk _ _ h2a h2b⟩
    · obtain ⟨h2a, h2b⟩ := hcompl_pair u₁ u₂ c b d hdu hcov ha1.symm h1 hperm_acbd
        (ne_of_lt (lt_trans hab hbc)) (ne_of_lt hab) (ne_of_lt (lt_trans hab (lt_trans hbc hcd)))
        (ne_of_gt hbc) (ne_of_lt hcd) (lt_trans hbc hcd)
      exact Or.inr (Or.inr (Or.inl ⟨hmk _ _ ha1.symm h1, hmk _ _ h2a h2b⟩))
    · obtain ⟨h2a, h2b⟩ := hcompl_pair u₁ u₂ d b c hdu hcov ha1.symm h1 hperm_adbc
        (ne_of_lt (lt_trans hab (lt_trans hbc hcd))) (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc))
        (ne_of_gt (lt_trans hbc hcd)) (ne_of_gt hcd) hbc
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hmk _ _ ha1.symm h1, hmk _ _ h2a h2b⟩))))
  · exfalso; exact not_lt.mpr (ha_le u₁.1.1 (by simp)) (ha2 ▸ u₁.2)
  · rcases hmem4 u₂.1.2 (by simp) with h2 | h2 | h2 | h2
    · exfalso; exact ne_of_lt u₂.2 (ha3.symm.trans h2.symm)
    · obtain ⟨h1a, h1b⟩ := hcompl_pair u₂ u₁ b c d hdu_symm hcov_symm ha3.symm h2 rfl
        (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc)) (ne_of_lt (lt_trans hab (lt_trans hbc hcd)))
        (ne_of_lt hbc) (ne_of_lt (lt_trans hbc hcd)) hcd
      exact Or.inr (Or.inl ⟨hmk _ _ h1a h1b, hmk _ _ ha3.symm h2⟩)
    · obtain ⟨h1a, h1b⟩ := hcompl_pair u₂ u₁ c b d hdu_symm hcov_symm ha3.symm h2 hperm_acbd
        (ne_of_lt (lt_trans hab hbc)) (ne_of_lt hab) (ne_of_lt (lt_trans hab (lt_trans hbc hcd)))
        (ne_of_gt hbc) (ne_of_lt hcd) (lt_trans hbc hcd)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hmk _ _ h1a h1b, hmk _ _ ha3.symm h2⟩)))
    · obtain ⟨h1a, h1b⟩ := hcompl_pair u₂ u₁ d b c hdu_symm hcov_symm ha3.symm h2 hperm_adbc
        (ne_of_lt (lt_trans hab (lt_trans hbc hcd))) (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc))
        (ne_of_gt (lt_trans hbc hcd)) (ne_of_gt hcd) hbc
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hmk _ _ h1a h1b, hmk _ _ ha3.symm h2⟩))))
  · exfalso; exact not_lt.mpr (ha_le u₂.1.1 (by simp)) (ha4 ▸ u₂.2)

/-- Helper: given any 4-element vertex set `{a < b < c < d}` and two distinct perfect matchings
`{e₁, e₂}` and `{f₁, f₂}` of `{a, b, c, d}`, the binomial `X e₁ * X e₂ - ε • X f₁ * X f₂`
belongs to `idealWPf R n` where `ε` is the exact relative Pfaffian sign, and
`X e₁ * X e₂ - X f₁ * X f₂` belongs to `idealWHf R n`. -/
private theorem pair_step_mem_idealWPf_WHf (R : Type*) [CommRing R] {n : ℕ}
    {σ σ' : Equiv.Perm (Fin (2 * n))}
    (hσ : σ ∈ canonicalMatchings n) (hσ' : σ' ∈ canonicalMatchings n)
    {e₁ e₂ f₁ f₂ : UpperIdx (2 * n)}
    (he1 : e₁ ∈ matchingEdgeSet σ) (he2 : e₂ ∈ matchingEdgeSet σ) (hde : EdgeDisjoint e₁ e₂)
    (hdf : EdgeDisjoint f₁ f₂)
    (hverts : ({e₁.1.1, e₁.1.2, e₂.1.1, e₂.1.2} : Finset (Fin (2 * n))) =
      {f₁.1.1, f₁.1.2, f₂.1.1, f₂.1.2})
    (hset : matchingEdgeSet σ' = insert f₁ (insert f₂ (((matchingEdgeSet σ).erase e₁).erase e₂))) :
    matchingMono R σ - ((Equiv.Perm.sign σ * Equiv.Perm.sign σ' : ℤˣ) : R) • matchingMono R σ' ∈
        idealWPf R n ∧
    matchingMono R σ - matchingMono R σ' ∈ idealWHf R n := by
  classical
  let S : Finset (Fin (2 * n)) := {e₁.1.1, e₁.1.2, e₂.1.1, e₂.1.2}
  have hS_card : S.card = 4 := by
    have h1 : e₁.1.1 ∉ ({e₁.1.2, e₂.1.1, e₂.1.2} : Finset (Fin (2 * n))) := by
      simp [ne_of_lt e₁.2, hde.1, hde.2.1]
    have h2 : e₁.1.2 ∉ ({e₂.1.1, e₂.1.2} : Finset (Fin (2 * n))) := by
      simp [hde.2.2.1, hde.2.2.2]
    have h3 : e₂.1.1 ≠ e₂.1.2 := ne_of_lt e₂.2
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3]
  obtain ⟨a, b, c, d, hab, hbc, hcd, hS_eq⟩ :
      ∃ a b c d : Fin (2 * n), a < b ∧ b < c ∧ c < d ∧ S = {a, b, c, d} := by
    refine ⟨S.orderEmbOfFin hS_card 0, S.orderEmbOfFin hS_card 1,
      S.orderEmbOfFin hS_card 2, S.orderEmbOfFin hS_card 3,
      (S.orderEmbOfFin hS_card).strictMono (by decide),
      (S.orderEmbOfFin hS_card).strictMono (by decide),
      (S.orderEmbOfFin hS_card).strictMono (by decide), ?_⟩
    ext v
    constructor
    · intro hv
      have hr : v ∈ Set.range (S.orderEmbOfFin hS_card) := by
        rw [Finset.range_orderEmbOfFin]; exact hv
      rcases hr with ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem S hS_card _
  let p1 := edge4 a b hab
  let p2 := edge4 c d hcd
  let q1 := edge4 a c (lt_trans hab hbc)
  let q2 := edge4 b d (lt_trans hbc hcd)
  let r1 := edge4 a d (lt_trans hab (lt_trans hbc hcd))
  let r2 := edge4 b c hbc
  have hclass := classify_four_matching hab hbc hcd
  -- Express `matchingMono R σ` and `matchingMono R σ'` as `restMono * (X e₁ * X e₂)` and `restMono * (X f₁ * X f₂)`.
  let rest : Finset (UpperIdx (2 * n)) := ((matchingEdgeSet σ).erase e₁).erase e₂
  have hprod_eq : ∀ τ : Equiv.Perm (Fin (2 * n)),
      matchingMono R τ = ∏ e ∈ matchingEdgeSet τ, MvPolynomial.X e := fun τ => by
    rw [matchingMono, matchingEdgeSet, Finset.prod_image (fun _ _ _ _ h => matchingEdge_injective τ h)]
  have he12 : e₁ ≠ e₂ := fun h => hde.1 (congrArg (fun e => e.1.1) h)
  have hf12 : f₁ ≠ f₂ := fun h => hdf.1 (congrArg (fun e => e.1.1) h)
  have hσ_mono : matchingMono R σ = (∏ e ∈ rest, MvPolynomial.X e) * (MvPolynomial.X e₁ * MvPolynomial.X e₂) := by
    rw [hprod_eq σ]
    have hme2 : e₂ ∈ (matchingEdgeSet σ).erase e₁ := Finset.mem_erase.mpr ⟨he12.symm, he2⟩
    have h1 : ∏ e ∈ matchingEdgeSet σ, (MvPolynomial.X e : MvPolynomial (UpperIdx (2 * n)) R) =
        MvPolynomial.X e₁ * ∏ e ∈ (matchingEdgeSet σ).erase e₁, MvPolynomial.X e :=
      (Finset.mul_prod_erase _ _ he1).symm
    have h2 : ∏ e ∈ (matchingEdgeSet σ).erase e₁, (MvPolynomial.X e : MvPolynomial (UpperIdx (2 * n)) R) =
        MvPolynomial.X e₂ * ∏ e ∈ rest, MvPolynomial.X e :=
      (Finset.mul_prod_erase _ _ hme2).symm
    rw [h1, h2]; ring
  have hf_not_rest : f₁ ∉ rest ∧ f₂ ∉ rest := by
    have hnot_r : ∀ f : UpperIdx (2 * n), f.1.1 ∈ S → f ∉ rest := by
      intro f hfin hmem
      have hmemσ : f ∈ matchingEdgeSet σ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
      have hne2 : f ≠ e₂ := Finset.ne_of_mem_erase hmem
      have hne1 : f ≠ e₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmem)
      rcases Finset.mem_image.mp hmemσ with ⟨k, _, hk⟩
      rcases Finset.mem_image.mp he1 with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp he2 with ⟨j, _, hj⟩
      have hki : k ≠ i := fun h => hne1 (hk.symm.trans (h ▸ hi))
      have hkj : k ≠ j := fun h => hne2 (hk.symm.trans (h ▸ hj))
      have hdi := matchingEdge_disjoint σ hki
      have hdj := matchingEdge_disjoint σ hkj
      rw [hk, hi] at hdi; rw [hk, hj] at hdj
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hfin
      rcases hfin with h | h | h | h
      · exact hdi.1 h
      · exact hdi.2.1 h
      · exact hdj.1 h
      · exact hdj.2.1 h
    exact ⟨hnot_r f₁ (by dsimp only [S]; rw [hverts]; simp),
      hnot_r f₂ (by dsimp only [S]; rw [hverts]; simp)⟩
  have hσ'_mono : matchingMono R σ' = (∏ e ∈ rest, MvPolynomial.X e) * (MvPolynomial.X f₁ * MvPolynomial.X f₂) := by
    rw [hprod_eq σ', hset,
      Finset.prod_insert (fun h => (Finset.mem_insert.mp h).elim hf12 hf_not_rest.1),
      Finset.prod_insert hf_not_rest.2]
    ring
  -- All 3 unordered-pair binomials belong to `idealWPf` (with signs) and `idealWHf` (all minus).
  have hP_pq : MvPolynomial.X p1 * MvPolynomial.X p2 + MvPolynomial.X q1 * MvPolynomial.X q2 ∈ idealWPf R n :=
    Ideal.subset_span (Or.inl ⟨a, b, c, d, hab, hbc, hcd, Or.inl rfl⟩)
  have hP_pr : MvPolynomial.X p1 * MvPolynomial.X p2 - MvPolynomial.X r1 * MvPolynomial.X r2 ∈ idealWPf R n :=
    Ideal.subset_span (Or.inl ⟨a, b, c, d, hab, hbc, hcd, Or.inr rfl⟩)
  have hP_qr : MvPolynomial.X q1 * MvPolynomial.X q2 + MvPolynomial.X r1 * MvPolynomial.X r2 ∈ idealWPf R n := by
    rw [← pfaff4Gen_difference_eq R hab hbc hcd]
    exact (idealWPf R n).sub_mem hP_pq hP_pr
  have hH_pq : MvPolynomial.X p1 * MvPolynomial.X p2 - MvPolynomial.X q1 * MvPolynomial.X q2 ∈ idealWHf R n :=
    Ideal.subset_span (Or.inl ⟨a, b, c, d, hab, hbc, hcd, Or.inl rfl⟩)
  have hH_pr : MvPolynomial.X p1 * MvPolynomial.X p2 - MvPolynomial.X r1 * MvPolynomial.X r2 ∈ idealWHf R n :=
    Ideal.subset_span (Or.inl ⟨a, b, c, d, hab, hbc, hcd, Or.inr rfl⟩)
  have hH_qr : MvPolynomial.X q1 * MvPolynomial.X q2 - MvPolynomial.X r1 * MvPolynomial.X r2 ∈ idealWHf R n := by
    convert (idealWHf R n).sub_mem hH_pr hH_pq using 1; ring
  -- Also determine the exact sign relation `σ.sign * σ'.sign` for each pair via `canonicalMatching_repair_four`.
  have hsign_pq : ∀ (σ₁ σ₂ : Equiv.Perm (Fin (2 * n))),
      σ₁ ∈ canonicalMatchings n → σ₂ ∈ canonicalMatchings n →
      p1 ∈ matchingEdgeSet σ₁ → p2 ∈ matchingEdgeSet σ₁ →
      matchingEdgeSet σ₂ = insert q1 (insert q2 (((matchingEdgeSet σ₁).erase p1).erase p2)) →
      Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ = -1 := by
    intro σ₁ σ₂ h1 h2 hp1 hp2 hset2
    let π := Equiv.swap b c
    have hdp : EdgeDisjoint p1 p2 :=
      ⟨ne_of_lt (lt_trans hab hbc), ne_of_lt (lt_trans hab (lt_trans hbc hcd)),
        ne_of_lt hbc, ne_of_lt (lt_trans hbc hcd)⟩
    have hdq : EdgeDisjoint q1 q2 :=
      ⟨ne_of_lt hab, ne_of_lt (lt_trans hab (lt_trans hbc hcd)), ne_of_gt hbc, ne_of_lt hcd⟩
    have hπ_a : π a = a := Equiv.swap_apply_of_ne_of_ne (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc))
    have hπ_d : π d = d := Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hbc hcd)) (ne_of_gt hcd)
    obtain ⟨σ₂', h2', hsign', hset2', _⟩ := canonicalMatching_repair_four hab hbc hcd π
      ⟨hπ_a, Equiv.swap_apply_left b c⟩ ⟨Equiv.swap_apply_right b c, hπ_d⟩
      (fun v _ hvb hvc _ => Equiv.swap_apply_of_ne_of_ne hvb hvc) hdp hdq h1 hp1 hp2
    have hEq2 : σ₂ = σ₂' := matchingEdgeSet_injOn_canonicalMatchings h2 h2' (hset2.trans hset2'.symm)
    rw [hEq2, hsign', Equiv.Perm.sign_swap (ne_of_lt hbc)]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with hs | hs <;> simp [hs]
  have hsign_pr : ∀ (σ₁ σ₂ : Equiv.Perm (Fin (2 * n))),
      σ₁ ∈ canonicalMatchings n → σ₂ ∈ canonicalMatchings n →
      p1 ∈ matchingEdgeSet σ₁ → p2 ∈ matchingEdgeSet σ₁ →
      matchingEdgeSet σ₂ = insert r1 (insert r2 (((matchingEdgeSet σ₁).erase p1).erase p2)) →
      Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ = 1 := by
    intro σ₁ σ₂ h1 h2 hp1 hp2 hset2
    let π := Equiv.swap c d * Equiv.swap b c
    have hdp : EdgeDisjoint p1 p2 :=
      ⟨ne_of_lt (lt_trans hab hbc), ne_of_lt (lt_trans hab (lt_trans hbc hcd)),
        ne_of_lt hbc, ne_of_lt (lt_trans hbc hcd)⟩
    have hdr : EdgeDisjoint r1 r2 :=
      ⟨ne_of_lt hab, ne_of_lt (lt_trans hab hbc), ne_of_gt (lt_trans hbc hcd), ne_of_gt hcd⟩
    have hπ_a : π a = a := by
      simp [π, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc)),
        Equiv.swap_apply_of_ne_of_ne (ne_of_lt (lt_trans hab hbc))
          (ne_of_lt (lt_trans hab (lt_trans hbc hcd)))]
    have hπ_b : π b = d := by simp [π]
    have hπ_c : π c = b := by
      simp [π, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hbc) (ne_of_lt (lt_trans hbc hcd))]
    have hπ_d : π d = c := by
      simp [π, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hbc hcd)) (ne_of_gt hcd)]
    have hπ_out : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d → π v = v := fun v _ hvb hvc hvd => by
      simp [π, Equiv.swap_apply_of_ne_of_ne hvb hvc, Equiv.swap_apply_of_ne_of_ne hvc hvd]
    obtain ⟨σ₂', h2', hsign', hset2', _⟩ := canonicalMatching_repair_four hab hbc hcd π
      ⟨hπ_a, hπ_b⟩ ⟨hπ_c, hπ_d⟩ hπ_out hdp hdr h1 hp1 hp2
    have hEq2 : σ₂ = σ₂' := matchingEdgeSet_injOn_canonicalMatchings h2 h2' (hset2.trans hset2'.symm)
    rw [hEq2, hsign', map_mul, Equiv.Perm.sign_swap (ne_of_lt hcd),
      Equiv.Perm.sign_swap (ne_of_lt hbc)]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with hs | hs <;> simp [hs]
  have hsign_qr : ∀ (σ₁ σ₂ : Equiv.Perm (Fin (2 * n))),
      σ₁ ∈ canonicalMatchings n → σ₂ ∈ canonicalMatchings n →
      q1 ∈ matchingEdgeSet σ₁ → q2 ∈ matchingEdgeSet σ₁ →
      matchingEdgeSet σ₂ = insert r1 (insert r2 (((matchingEdgeSet σ₁).erase q1).erase q2)) →
      Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ = -1 := by
    intro σ₁ σ₂ h1 h2 hq1 hq2 hset2
    let π := Equiv.swap c d
    have hdq : EdgeDisjoint q1 q2 :=
      ⟨ne_of_lt hab, ne_of_lt (lt_trans hab (lt_trans hbc hcd)), ne_of_gt hbc, ne_of_lt hcd⟩
    have hdr : EdgeDisjoint r1 r2 :=
      ⟨ne_of_lt hab, ne_of_lt (lt_trans hab hbc), ne_of_gt (lt_trans hbc hcd), ne_of_gt hcd⟩
    have hπ_a : π a = a := Equiv.swap_apply_of_ne_of_ne (ne_of_lt (lt_trans hab hbc))
      (ne_of_lt (lt_trans hab (lt_trans hbc hcd)))
    have hπ_b : π b = b := Equiv.swap_apply_of_ne_of_ne (ne_of_lt hbc)
      (ne_of_lt (lt_trans hbc hcd))
    obtain ⟨σ₂', h2', hsign', hset2', _⟩ := canonicalMatching_repair_four hab hbc hcd π
      ⟨hπ_a, Equiv.swap_apply_left c d⟩ ⟨hπ_b, Equiv.swap_apply_right c d⟩
      (fun v _ hvc _ hvd => Equiv.swap_apply_of_ne_of_ne hvc hvd) hdq hdr h1 hq1 hq2
    have hEq2 : σ₂ = σ₂' := matchingEdgeSet_injOn_canonicalMatchings h2 h2' (hset2.trans hset2'.symm)
    rw [hEq2, hsign', Equiv.Perm.sign_swap (ne_of_lt hcd)]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with hs | hs <;> simp [hs]
  -- Normalize unordered edge pairs `{e₁, e₂}` and `{f₁, f₂}` into one of the 3 canonical matchings `P, Q, R`.
  have hnorm_set : ∀ (u₁ u₂ v₁ v₂ : UpperIdx (2 * n)),
      insert v₁ (insert v₂ (((matchingEdgeSet σ).erase u₁).erase u₂)) =
        insert v₂ (insert v₁ (((matchingEdgeSet σ).erase u₁).erase u₂)) :=
    fun _ _ v₁ v₂ => Finset.insert_comm v₁ v₂ _
  have hnorm_erase : ∀ (u₁ u₂ : UpperIdx (2 * n)),
      ((matchingEdgeSet σ).erase u₁).erase u₂ = ((matchingEdgeSet σ).erase u₂).erase u₁ :=
    fun u₁ u₂ => Finset.erase_right_comm
  -- Also observe `σ` and `σ'` have symmetric roles: `matchingEdgeSet σ = insert e₁ (insert e₂ rest)`
  have hset_rev : matchingEdgeSet σ =
      insert e₁ (insert e₂ (((matchingEdgeSet σ').erase f₁).erase f₂)) := by
    have hrest_eq : ((matchingEdgeSet σ').erase f₁).erase f₂ = rest := by
      rw [hset, Finset.erase_insert (fun h => (Finset.mem_insert.mp h).elim hf12 hf_not_rest.1),
        Finset.erase_insert hf_not_rest.2]
    rw [hrest_eq]
    ext e
    simp only [rest, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro h
      by_cases h1 : e = e₁
      · exact Or.inl h1
      · by_cases h2 : e = e₂
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h2, h1, h⟩)
    · rintro (rfl | rfl | ⟨_, _, h⟩)
      · exact he1
      · exact he2
      · exact h
  have hf1_mem : f₁ ∈ matchingEdgeSet σ' := by rw [hset]; exact Finset.mem_insert_self _ _
  have hf2_mem : f₂ ∈ matchingEdgeSet σ' := by
    rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have he_cl := hclass e₁ e₂ hde hS_eq
  have hf_cl := hclass f₁ f₂ hdf (hverts.symm.trans hS_eq)
  -- Helper to close each of the 9 canonical `(class e, class f)` combinations cleanly.
  have hclose_same : ∀ (u₁ u₂ : UpperIdx (2 * n)),
      (e₁ = u₁ ∧ e₂ = u₂ ∨ e₁ = u₂ ∧ e₂ = u₁) →
      (f₁ = u₁ ∧ f₂ = u₂ ∨ f₁ = u₂ ∧ f₂ = u₁) →
      matchingMono R σ - ((Equiv.Perm.sign σ * Equiv.Perm.sign σ' : ℤˣ) : R) • matchingMono R σ' ∈
          idealWPf R n ∧
      matchingMono R σ - matchingMono R σ' ∈ idealWHf R n := by
    intro u₁ u₂ heu hfu
    have hsets : matchingEdgeSet σ' = matchingEdgeSet σ := by
      rw [hset]
      have h1 : insert f₁ (insert f₂ (((matchingEdgeSet σ).erase e₁).erase e₂)) =
          insert e₁ (insert e₂ (((matchingEdgeSet σ).erase e₁).erase e₂)) := by
        rcases heu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hfu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.insert_comm _ _ _
        · exact Finset.insert_comm _ _ _
        · rfl
      rw [h1]
      have hme2 : e₂ ∈ (matchingEdgeSet σ).erase e₁ := Finset.mem_erase.mpr ⟨he12.symm, he2⟩
      rw [Finset.insert_erase hme2, Finset.insert_erase he1]
    have hEq : σ' = σ := matchingEdgeSet_injOn_canonicalMatchings hσ' hσ hsets
    rw [hEq]
    have hs1 : Equiv.Perm.sign σ * Equiv.Perm.sign σ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hs1]; simp
  have hclose_diff : ∀ (u₁ u₂ v₁ v₂ : UpperIdx (2 * n)) (ε : ℤˣ),
      (e₁ = u₁ ∧ e₂ = u₂ ∨ e₁ = u₂ ∧ e₂ = u₁) →
      (f₁ = v₁ ∧ f₂ = v₂ ∨ f₁ = v₂ ∧ f₂ = v₁) →
      Equiv.Perm.sign σ * Equiv.Perm.sign σ' = ε →
      MvPolynomial.X u₁ * MvPolynomial.X u₂ - (ε : R) • (MvPolynomial.X v₁ * MvPolynomial.X v₂) ∈
        idealWPf R n →
      MvPolynomial.X u₁ * MvPolynomial.X u₂ - MvPolynomial.X v₁ * MvPolynomial.X v₂ ∈
        idealWHf R n →
      matchingMono R σ - ((Equiv.Perm.sign σ * Equiv.Perm.sign σ' : ℤˣ) : R) • matchingMono R σ' ∈
          idealWPf R n ∧
      matchingMono R σ - matchingMono R σ' ∈ idealWHf R n := by
    intro u₁ u₂ v₁ v₂ ε heu hfv hsign hwp hwh
    have he_mul : (MvPolynomial.X e₁ * MvPolynomial.X e₂ : MvPolynomial (UpperIdx (2 * n)) R) =
        MvPolynomial.X u₁ * MvPolynomial.X u₂ := by
      rcases heu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact mul_comm _ _
    have hf_mul : (MvPolynomial.X f₁ * MvPolynomial.X f₂ : MvPolynomial (UpperIdx (2 * n)) R) =
        MvPolynomial.X v₁ * MvPolynomial.X v₂ := by
      rcases hfv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact mul_comm _ _
    rw [hσ_mono, hσ'_mono, he_mul, hf_mul, hsign]
    constructor
    · rw [← mul_smul_comm, ← mul_sub]; exact (idealWPf R n).mul_mem_left _ hwp
    · rw [← mul_sub]; exact (idealWHf R n).mul_mem_left _ hwh
  -- Collapse the 6-way disjunctions into 3 canonical classes (`P`, `Q`, `R`).
  have he3 : (e₁ = p1 ∧ e₂ = p2 ∨ e₁ = p2 ∧ e₂ = p1) ∨
      (e₁ = q1 ∧ e₂ = q2 ∨ e₁ = q2 ∧ e₂ = q1) ∨
      (e₁ = r1 ∧ e₂ = r2 ∨ e₁ = r2 ∧ e₂ = r1) := by
    rcases he_cl with h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hf3 : (f₁ = p1 ∧ f₂ = p2 ∨ f₁ = p2 ∧ f₂ = p1) ∨
      (f₁ = q1 ∧ f₂ = q2 ∨ f₁ = q2 ∧ f₂ = q1) ∨
      (f₁ = r1 ∧ f₂ = r2 ∨ f₁ = r2 ∧ f₂ = r1) := by
    rcases hf_cl with h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hrew_set : ∀ (u₁ u₂ v₁ v₂ : UpperIdx (2 * n)),
      (e₁ = u₁ ∧ e₂ = u₂ ∨ e₁ = u₂ ∧ e₂ = u₁) →
      (f₁ = v₁ ∧ f₂ = v₂ ∨ f₁ = v₂ ∧ f₂ = v₁) →
      (u₁ ∈ matchingEdgeSet σ ∧ u₂ ∈ matchingEdgeSet σ) ∧
      (v₁ ∈ matchingEdgeSet σ' ∧ v₂ ∈ matchingEdgeSet σ') ∧
      matchingEdgeSet σ' = insert v₁ (insert v₂ (((matchingEdgeSet σ).erase u₁).erase u₂)) ∧
      matchingEdgeSet σ = insert u₁ (insert u₂ (((matchingEdgeSet σ').erase v₁).erase v₂)) := by
    intro u₁ u₂ v₁ v₂ hu hv
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨he1, he2⟩, ⟨hf1_mem, hf2_mem⟩, hset, hset_rev⟩
    · exact ⟨⟨he1, he2⟩, ⟨hf2_mem, hf1_mem⟩, hset.trans (hnorm_set _ _ _ _),
        by rw [hset_rev, Finset.erase_right_comm]⟩
    · exact ⟨⟨he2, he1⟩, ⟨hf1_mem, hf2_mem⟩, by rw [hset, hnorm_erase],
        hset_rev.trans (Finset.insert_comm _ _ _)⟩
    · exact ⟨⟨he2, he1⟩, ⟨hf2_mem, hf1_mem⟩,
        by rw [hset, hnorm_erase, Finset.insert_comm],
        by rw [hset_rev, Finset.erase_right_comm, Finset.insert_comm]⟩
  rcases he3 with heP | heQ | heR <;> rcases hf3 with hfP | hfQ | hfR
  · exact hclose_same p1 p2 heP hfP
  · obtain ⟨⟨hp1, hp2⟩, _, hset', _⟩ := hrew_set p1 p2 q1 q2 heP hfQ
    exact hclose_diff p1 p2 q1 q2 (-1) heP hfQ (hsign_pq σ σ' hσ hσ' hp1 hp2 hset')
      (by simpa [sub_eq_add_neg] using hP_pq) hH_pq
  · obtain ⟨⟨hp1, hp2⟩, _, hset', _⟩ := hrew_set p1 p2 r1 r2 heP hfR
    exact hclose_diff p1 p2 r1 r2 1 heP hfR (hsign_pr σ σ' hσ hσ' hp1 hp2 hset')
      (by simpa using hP_pr) hH_pr
  · obtain ⟨_, ⟨hp1, hp2⟩, _, hset_r⟩ := hrew_set q1 q2 p1 p2 heQ hfP
    have hs : Equiv.Perm.sign σ * Equiv.Perm.sign σ' = -1 := by
      rw [mul_comm]; exact hsign_pq σ' σ hσ' hσ hp1 hp2 hset_r
    exact hclose_diff q1 q2 p1 p2 (-1) heQ hfP hs
      (by convert hP_pq using 1; simp [sub_eq_add_neg, add_comm])
      (by convert (idealWHf R n).neg_mem hH_pq using 1; ring)
  · exact hclose_same q1 q2 heQ hfQ
  · obtain ⟨⟨hq1, hq2⟩, _, hset', _⟩ := hrew_set q1 q2 r1 r2 heQ hfR
    exact hclose_diff q1 q2 r1 r2 (-1) heQ hfR (hsign_qr σ σ' hσ hσ' hq1 hq2 hset')
      (by simpa [sub_eq_add_neg] using hP_qr) hH_qr
  · obtain ⟨_, ⟨hp1, hp2⟩, _, hset_r⟩ := hrew_set r1 r2 p1 p2 heR hfP
    have hs : Equiv.Perm.sign σ * Equiv.Perm.sign σ' = 1 := by
      rw [mul_comm]; exact hsign_pr σ' σ hσ' hσ hp1 hp2 hset_r
    exact hclose_diff r1 r2 p1 p2 1 heR hfP hs
      (by convert (idealWPf R n).neg_mem hP_pr using 1; simp)
      (by convert (idealWHf R n).neg_mem hH_pr using 1; ring)
  · obtain ⟨_, ⟨hq1, hq2⟩, _, hset_r⟩ := hrew_set r1 r2 q1 q2 heR hfQ
    have hs : Equiv.Perm.sign σ * Equiv.Perm.sign σ' = -1 := by
      rw [mul_comm]; exact hsign_qr σ' σ hσ' hσ hq1 hq2 hset_r
    exact hclose_diff r1 r2 q1 q2 (-1) heR hfQ hs
      (by convert hP_qr using 1; simp [sub_eq_add_neg, add_comm])
      (by convert (idealWHf R n).neg_mem hH_qr using 1; ring)
  · exact hclose_same r1 r2 heR hfR

/-- Helper: replacing two disjoint edges `e₁, e₂ ∈ matchingEdgeSet σ` with two disjoint edges
`f₁, f₂` covering the same 4 vertices yields a canonical matching `σ' ∈ canonicalMatchings n`. -/
private theorem exists_swapped_matching {n : ℕ} {σ : Equiv.Perm (Fin (2 * n))}
    {e₁ e₂ f₁ f₂ : UpperIdx (2 * n)}
    (he1 : e₁ ∈ matchingEdgeSet σ) (he2 : e₂ ∈ matchingEdgeSet σ)
    (hde : EdgeDisjoint e₁ e₂) (hdf : EdgeDisjoint f₁ f₂)
    (hverts : ({e₁.1.1, e₁.1.2, e₂.1.1, e₂.1.2} : Finset (Fin (2 * n))) =
      {f₁.1.1, f₁.1.2, f₂.1.1, f₂.1.2}) :
    ∃ σ' ∈ canonicalMatchings n,
      matchingEdgeSet σ' =
        insert f₁ (insert f₂ (((matchingEdgeSet σ).erase e₁).erase e₂)) := by
  classical
  let rest := ((matchingEdgeSet σ).erase e₁).erase e₂
  let M' := insert f₁ (insert f₂ rest)
  have he12 : e₁ ≠ e₂ := fun h => hde.1 (congrArg (fun e => e.1.1) h)
  have hf12 : f₁ ≠ f₂ := fun h => hdf.1 (congrArg (fun e => e.1.1) h)
  rcases Finset.mem_image.mp he1 with ⟨iu, _, hiu⟩
  rcases Finset.mem_image.mp he2 with ⟨iv, _, hiv⟩
  have hdisj_f_rest : ∀ g ∈ rest, EdgeDisjoint f₁ g ∧ EdgeDisjoint f₂ g := by
    intro g hg
    have hgσ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)
    have hg2 : g ≠ e₂ := Finset.ne_of_mem_erase hg
    have hg1 : g ≠ e₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg)
    rcases Finset.mem_image.mp hgσ with ⟨r, _, rfl⟩
    have hri : r ≠ iu := fun h => hg1 (by rw [h, hiu])
    have hrj : r ≠ iv := fun h => hg2 (by rw [h, hiv])
    have hdi := matchingEdge_disjoint σ hri
    have hdj := matchingEdge_disjoint σ hrj
    rw [hiu] at hdi; rw [hiv] at hdj
    have hnot_in : ∀ z ∈ ({e₁.1.1, e₁.1.2, e₂.1.1, e₂.1.2} : Finset (Fin (2 * n))),
        z ≠ (matchingEdge σ r).1.1 ∧ z ≠ (matchingEdge σ r).1.2 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨hdi.1.symm, hdi.2.2.1.symm⟩
      · exact ⟨hdi.2.1.symm, hdi.2.2.2.symm⟩
      · exact ⟨hdj.1.symm, hdj.2.2.1.symm⟩
      · exact ⟨hdj.2.1.symm, hdj.2.2.2.symm⟩
    have h1 := hnot_in f₁.1.1 (by rw [hverts]; simp)
    have h2 := hnot_in f₁.1.2 (by rw [hverts]; simp)
    have h3 := hnot_in f₂.1.1 (by rw [hverts]; simp)
    have h4 := hnot_in f₂.1.2 (by rw [hverts]; simp)
    exact ⟨⟨h1.1, h1.2, h2.1, h2.2⟩, ⟨h3.1, h3.2, h4.1, h4.2⟩⟩
  have hf1_nr : f₁ ∉ rest := fun h => (hdisj_f_rest f₁ h).1.1 rfl
  have hf2_nr : f₂ ∉ rest := fun h => (hdisj_f_rest f₂ h).2.1 rfl
  have hM'_card : M'.card = n := by
    have hcardσ : (matchingEdgeSet σ).card = n := by
      rw [matchingEdgeSet, Finset.card_image_of_injective _ (matchingEdge_injective σ),
        Finset.card_univ, Fintype.card_fin]
    have hme2 : e₂ ∈ (matchingEdgeSet σ).erase e₁ := Finset.mem_erase.mpr ⟨he12.symm, he2⟩
    have hrest_card : rest.card = n - 2 := by
      dsimp only [rest]
      rw [Finset.card_erase_of_mem hme2, Finset.card_erase_of_mem he1, hcardσ]; omega
    have hge2 : 2 ≤ n := by
      have hsub : ({e₁, e₂} : Finset _) ⊆ matchingEdgeSet σ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_pair he12, hcardσ] at this; exact this
    dsimp only [M']
    rw [Finset.card_insert_of_notMem (by simp [hf12, hf1_nr]),
      Finset.card_insert_of_notMem hf2_nr, hrest_card]
    omega
  have hM'_disj : ∀ x ∈ M', ∀ y ∈ M', x ≠ y → EdgeDisjoint x y := by
    intro x hx y hy hxy
    simp only [M', Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · exact absurd rfl hxy
    · exact hdf
    · exact (hdisj_f_rest y hy).1
    · exact ⟨hdf.1.symm, hdf.2.2.1.symm, hdf.2.1.symm, hdf.2.2.2.symm⟩
    · exact absurd rfl hxy
    · exact (hdisj_f_rest y hy).2
    · have h := (hdisj_f_rest x hx).1
      exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
    · have h := (hdisj_f_rest x hx).2
      exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
    · have hxσ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hyσ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      rcases Finset.mem_image.mp hxσ with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hyσ with ⟨b, _, rfl⟩
      exact matchingEdge_disjoint σ (fun h : a = b => hxy (h ▸ rfl))
  exact exists_canonicalMatching_of_disjoint_edges hM'_card hM'_disj

/-- **2-Edge-Swap Induction (`Proposition 4.9` Core, arbitrary `[CommRing R]`):**
For every canonical matching `σ ∈ canonicalMatchings n`:
1. `matchingMono R σ - (σ.sign : R) • matchingMono R 1 ∈ idealWPf R n`, and
2. `matchingMono R σ - matchingMono R 1 ∈ idealWHf R n`. -/
theorem matchingMono_binomial_mem_idealWPf_WHf (R : Type*) [CommRing R] {n : ℕ}
    {σ : Equiv.Perm (Fin (2 * n))} (hσ : σ ∈ canonicalMatchings n) :
    matchingMono R σ - (Equiv.Perm.sign σ : R) • matchingMono R 1 ∈ idealWPf R n ∧
    matchingMono R σ - matchingMono R 1 ∈ idealWHf R n := by
  classical
  have hmain : ∀ d : ℕ, ∀ σ ∈ canonicalMatchings n,
      (matchingEdgeSet σ \ matchingEdgeSet (1 : Equiv.Perm (Fin (2 * n)))).card = d →
      matchingMono R σ - (Equiv.Perm.sign σ : R) • matchingMono R 1 ∈ idealWPf R n ∧
      matchingMono R σ - matchingMono R 1 ∈ idealWHf R n := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro σ hσ hd
        by_cases hd0 : d = 0
        · rw [hd0, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hd
          have hcard1 : (matchingEdgeSet (1 : Equiv.Perm (Fin (2 * n)))).card = n := by
            rw [matchingEdgeSet, Finset.card_image_of_injective _ (matchingEdge_injective 1),
              Finset.card_univ, Fintype.card_fin]
          have hcardσ : (matchingEdgeSet σ).card = n := by
            rw [matchingEdgeSet, Finset.card_image_of_injective _ (matchingEdge_injective σ),
              Finset.card_univ, Fintype.card_fin]
          have hsetEq := Finset.eq_of_subset_of_card_le hd (by rw [hcard1, hcardσ])
          have hσ1 : σ = 1 :=
            matchingEdgeSet_injOn_canonicalMatchings hσ (one_mem_canonicalMatchings n) hsetEq
          subst hσ1
          simp
        · -- Pick an edge `e_id = (2k, 2k+1)` of `1` missing from `matchingEdgeSet σ`.
          have hnot_sub : ¬ matchingEdgeSet (1 : Equiv.Perm (Fin (2 * n))) ⊆ matchingEdgeSet σ := by
            intro hsub
            have hcard1 : (matchingEdgeSet (1 : Equiv.Perm (Fin (2 * n)))).card = n := by
              rw [matchingEdgeSet, Finset.card_image_of_injective _ (matchingEdge_injective 1),
                Finset.card_univ, Fintype.card_fin]
            have hcardσ : (matchingEdgeSet σ).card = n := by
              rw [matchingEdgeSet, Finset.card_image_of_injective _ (matchingEdge_injective σ),
                Finset.card_univ, Fintype.card_fin]
            have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, hcardσ])
            rw [hEq, Finset.sdiff_self, Finset.card_empty] at hd
            exact hd0 hd.symm
          obtain ⟨e_id, he_id_mem, he_id_not⟩ := Finset.not_subset.mp hnot_sub
          rcases Finset.mem_image.mp he_id_mem with ⟨k, _, rfl⟩
          let u := evenFin k
          let v := oddFin k
          have huv : u < v := by simp [u, v, evenFin, oddFin]
          have heid_val : matchingEdge (1 : Equiv.Perm (Fin (2 * n))) k = ⟨(u, v), huv⟩ :=
            matchingEdge_of_lt (by simp [evenFin, oddFin])
          -- Locate the distinct edges `e₁, e₂ ∈ matchingEdgeSet σ` covering `u` and `v`.
          let xu := σ.symm u
          let xv := σ.symm v
          let iu : Fin n := ⟨xu.1 / 2, by omega⟩
          let iv : Fin n := ⟨xv.1 / 2, by omega⟩
          let e₁ := matchingEdge σ iu
          let e₂ := matchingEdge σ iv
          have hσ_can := (Finset.mem_filter.mp hσ).2
          have hu_in_e1 : u = e₁.1.1 ∨ u = e₁.1.2 := by
            have he1_eq : e₁ = ⟨(σ (evenFin iu), σ (oddFin iu)), hσ_can.1 iu⟩ :=
              matchingEdge_of_lt (hσ_can.1 iu)
            have h1 : e₁.1.1 = σ (evenFin iu) := congrArg (fun e : UpperIdx (2 * n) => e.1.1) he1_eq
            have h2 : e₁.1.2 = σ (oddFin iu) := congrArg (fun e : UpperIdx (2 * n) => e.1.2) he1_eq
            rw [h1, h2]
            by_cases hp : xu.1 % 2 = 0
            · left; have : evenFin iu = xu := Fin.ext (by simp [evenFin, iu]; omega)
              rw [this]; exact (σ.apply_symm_apply u).symm
            · right; have : oddFin iu = xu := Fin.ext (by simp [oddFin, iu]; omega)
              rw [this]; exact (σ.apply_symm_apply u).symm
          have hv_in_e2 : v = e₂.1.1 ∨ v = e₂.1.2 := by
            have he2_eq : e₂ = ⟨(σ (evenFin iv), σ (oddFin iv)), hσ_can.1 iv⟩ :=
              matchingEdge_of_lt (hσ_can.1 iv)
            have h1 : e₂.1.1 = σ (evenFin iv) := congrArg (fun e : UpperIdx (2 * n) => e.1.1) he2_eq
            have h2 : e₂.1.2 = σ (oddFin iv) := congrArg (fun e : UpperIdx (2 * n) => e.1.2) he2_eq
            rw [h1, h2]
            by_cases hp : xv.1 % 2 = 0
            · left; have : evenFin iv = xv := Fin.ext (by simp [evenFin, iv]; omega)
              rw [this]; exact (σ.apply_symm_apply v).symm
            · right; have : oddFin iv = xv := Fin.ext (by simp [oddFin, iv]; omega)
              rw [this]; exact (σ.apply_symm_apply v).symm
          have hiuv : iu ≠ iv := by
            intro hEq
            have he12 : e₁ = e₂ := by simp [e₁, e₂, hEq]
            rw [← he12] at hv_in_e2
            have he1_eq : e₁ = matchingEdge 1 k := by
              rw [heid_val]
              rcases hu_in_e1 with h1 | h1 <;> rcases hv_in_e2 with h2 | h2
              · exact absurd (h1.trans h2.symm) (ne_of_lt huv)
              · exact Subtype.ext (Prod.ext h1.symm h2.symm)
              · exfalso; have hlt := e₁.2; rw [← h1, ← h2] at hlt; exact lt_asymm hlt huv
              · exact absurd (h1.trans h2.symm) (ne_of_lt huv)
            exact he_id_not (he1_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ iu))
          have hde : EdgeDisjoint e₁ e₂ := matchingEdge_disjoint σ hiuv
          -- Extract the other endpoints `w₁` of `e₁` and `w₂` of `e₂`.
          let w₁ := if u = e₁.1.1 then e₁.1.2 else e₁.1.1
          let w₂ := if v = e₂.1.1 then e₂.1.2 else e₂.1.1
          have hw12 : w₁ ≠ w₂ := by
            dsimp only [w₁, w₂]
            split_ifs
            · exact hde.2.2.2
            · exact hde.2.2.1
            · exact hde.2.1
            · exact hde.1
          let f₁ := matchingEdge (1 : Equiv.Perm (Fin (2 * n))) k
          let f₂ := edgeOfPair w₁ w₂ hw12
          have hf1_eq : f₁.1.1 = u ∧ f₁.1.2 = v := by
            dsimp only [f₁]; rw [heid_val]; exact ⟨rfl, rfl⟩
          have hf2_pair : ({f₂.1.1, f₂.1.2} : Finset (Fin (2 * n))) = {w₁, w₂} := by
            unfold f₂ edgeOfPair; split_ifs
            · rfl
            · exact Finset.pair_comm _ _
          have he1_pair : ({e₁.1.1, e₁.1.2} : Finset (Fin (2 * n))) = {u, w₁} := by
            rcases hu_in_e1 with h1 | h1
            · simp [w₁, h1]
            · have hne : u ≠ e₁.1.1 := by rw [h1]; exact ne_of_gt e₁.2
              simp only [w₁, hne, ↓reduceIte, ← h1]; exact Finset.pair_comm _ _
          have he2_pair : ({e₂.1.1, e₂.1.2} : Finset (Fin (2 * n))) = {v, w₂} := by
            rcases hv_in_e2 with h2 | h2
            · simp [w₂, h2]
            · have hne : v ≠ e₂.1.1 := by rw [h2]; exact ne_of_gt e₂.2
              simp only [w₂, hne, ↓reduceIte, ← h2]; exact Finset.pair_comm _ _
          have hverts : ({e₁.1.1, e₁.1.2, e₂.1.1, e₂.1.2} : Finset (Fin (2 * n))) =
              {f₁.1.1, f₁.1.2, f₂.1.1, f₂.1.2} := by
            rw [finset_four_eq_union_pair, finset_four_eq_union_pair,
              he1_pair, he2_pair, hf1_eq.1, hf1_eq.2, hf2_pair, finset_union_pair_swap]
          have hdf : EdgeDisjoint f₁ f₂ := by
            have huw1 : u ≠ w₁ := by
              rcases hu_in_e1 with h1 | h1
              · simp [w₁, h1, ne_of_lt e₁.2]
              · have hne : u ≠ e₁.1.1 := by rw [h1]; exact ne_of_gt e₁.2
                simp [w₁, hne]
            have hvw2 : v ≠ w₂ := by
              rcases hv_in_e2 with h2 | h2
              · simp [w₂, h2, ne_of_lt e₂.2]
              · have hne : v ≠ e₂.1.1 := by rw [h2]; exact ne_of_gt e₂.2
                simp [w₂, hne]
            have huw2 : u ≠ w₂ := by
              have hmem1 : u ∈ ({e₁.1.1, e₁.1.2} : Finset (Fin (2 * n))) := by rw [he1_pair]; simp
              have hmem2 : w₂ ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin (2 * n))) := by rw [he2_pair]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
              rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2 <;> rw [h1, h2]
              · exact hde.1
              · exact hde.2.1
              · exact hde.2.2.1
              · exact hde.2.2.2
            have hvw1 : v ≠ w₁ := by
              have hmem1 : w₁ ∈ ({e₁.1.1, e₁.1.2} : Finset (Fin (2 * n))) := by rw [he1_pair]; simp
              have hmem2 : v ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin (2 * n))) := by rw [he2_pair]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
              rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2 <;> rw [h1, h2]
              · exact hde.1.symm
              · exact hde.2.1.symm
              · exact hde.2.2.1.symm
              · exact hde.2.2.2.symm
            rw [EdgeDisjoint, hf1_eq.1, hf1_eq.2]
            unfold f₂ edgeOfPair; split_ifs
            · exact ⟨huw1, huw2, hvw1, hvw2⟩
            · exact ⟨huw2, huw1, hvw2, hvw1⟩
          have he1_mem : e₁ ∈ matchingEdgeSet σ := Finset.mem_image_of_mem _ (Finset.mem_univ iu)
          have he2_mem : e₂ ∈ matchingEdgeSet σ := Finset.mem_image_of_mem _ (Finset.mem_univ iv)
          have he12 : e₁ ≠ e₂ := fun h => hde.1 (congrArg (fun e => e.1.1) h)
          obtain ⟨σ', hσ'_can, hσ'_set⟩ :=
            exists_swapped_matching he1_mem he2_mem hde hdf hverts
          -- Show `e₁, e₂ ∉ matchingEdgeSet 1`, so `|M' \ M₁| < |M \ M₁| = d`!
          have he1_not1 : e₁ ∉ matchingEdgeSet (1 : Equiv.Perm (Fin (2 * n))) := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨k', _, hk'⟩
            have hdisj1 : k' ≠ k := fun h => he_id_not (by rw [← h, hk']; exact he1_mem)
            have hd1 := matchingEdge_disjoint (1 : Equiv.Perm (Fin (2 * n))) hdisj1
            rw [hk', heid_val] at hd1
            rcases hu_in_e1 with h1 | h1
            · exact hd1.1 h1.symm
            · exact hd1.2.2.1 h1.symm
          have he2_not1 : e₂ ∉ matchingEdgeSet (1 : Equiv.Perm (Fin (2 * n))) := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨k', _, hk'⟩
            have hdisj1 : k' ≠ k := fun h => he_id_not (by rw [← h, hk']; exact he2_mem)
            have hd1 := matchingEdge_disjoint (1 : Equiv.Perm (Fin (2 * n))) hdisj1
            rw [hk', heid_val] at hd1
            rcases hv_in_e2 with h2 | h2
            · exact hd1.2.1 h2.symm
            · exact hd1.2.2.2 h2.symm
          let D := matchingEdgeSet σ \ matchingEdgeSet (1 : Equiv.Perm (Fin (2 * n)))
          let D' := matchingEdgeSet σ' \ matchingEdgeSet (1 : Equiv.Perm (Fin (2 * n)))
          have hD'_sub : D' ⊆ insert f₂ ((D.erase e₁).erase e₂) := by
            intro x hx
            rw [Finset.mem_sdiff, hσ'_set] at hx
            rcases hx with ⟨hxM, hx1⟩
            simp only [Finset.mem_insert] at hxM
            rcases hxM with rfl | rfl | hxrest
            · exact absurd he_id_mem hx1
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hxrest,
                Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxrest),
                  Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxrest),
                    hx1⟩⟩⟩)
          have hlt : D'.card < d := by
            have he1D : e₁ ∈ D := Finset.mem_sdiff.mpr ⟨he1_mem, he1_not1⟩
            have he2D : e₂ ∈ D.erase e₁ :=
              Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_sdiff.mpr ⟨he2_mem, he2_not1⟩⟩
            have h1 := Finset.card_le_card hD'_sub
            have h2 := Finset.card_insert_le f₂ ((D.erase e₁).erase e₂)
            have h3 : ((D.erase e₁).erase e₂).card = d - 2 := by
              rw [Finset.card_erase_of_mem he2D, Finset.card_erase_of_mem he1D, hd]; omega
            have hd2 : 2 ≤ d := by
              have hsub : ({e₁, e₂} : Finset _) ⊆ D := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact he1D
                · exact Finset.mem_sdiff.mpr ⟨he2_mem, he2_not1⟩
              have := Finset.card_le_card hsub
              rw [Finset.card_pair he12, hd] at this; exact this
            omega
          obtain ⟨hstep_pf, hstep_hf⟩ :=
            pair_step_mem_idealWPf_WHf R hσ hσ'_can he1_mem he2_mem hde hdf hverts hσ'_set
          obtain ⟨hih_pf, hih_hf⟩ := ih D'.card hlt σ' hσ'_can rfl
          constructor
          · have hcomb : matchingMono R σ - (Equiv.Perm.sign σ : R) • matchingMono R 1 =
                (matchingMono R σ - ((Equiv.Perm.sign σ * Equiv.Perm.sign σ' : ℤˣ) : R) •
                  matchingMono R σ') +
                ((Equiv.Perm.sign σ * Equiv.Perm.sign σ' : ℤˣ) : R) •
                  (matchingMono R σ' - (Equiv.Perm.sign σ' : R) • matchingMono R 1) := by
              rw [smul_sub, smul_smul]
              have hprod : ((Equiv.Perm.sign σ * Equiv.Perm.sign σ' : ℤˣ) : R) *
                  (Equiv.Perm.sign σ' : R) = (Equiv.Perm.sign σ : R) := by
                rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
                rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with h2 | h2 <;> simp [h1, h2]
              rw [hprod]; abel
            rw [hcomb]
            refine (idealWPf R n).add_mem hstep_pf ?_
            rw [MvPolynomial.smul_eq_C_mul]
            exact (idealWPf R n).mul_mem_left _ hih_pf
          · have hcomb : matchingMono R σ - matchingMono R 1 =
                (matchingMono R σ - matchingMono R σ') + (matchingMono R σ' - matchingMono R 1) := by
              abel
            rw [hcomb]
            exact (idealWHf R n).add_mem hstep_hf hih_hf
  exact hmain _ σ hσ rfl

/-- Helper: for homogeneous degree-`n` `h`, subtracting its canonical-matching part leaves an
element of `idealPfaffUnacc F n`. -/
private theorem sub_matching_part_mem_idealPfaffUnacc (F : Type*) [Field F] {n : ℕ}
    {h : MvPolynomial (UpperIdx (2 * n)) F} (hh : h.IsHomogeneous n) :
    h - (∑ σ ∈ canonicalMatchings n, h.coeff (matchingFinsupp σ) • matchingMono F σ) ∈
      idealPfaffUnacc F n := by
  classical
  let h_acc : MvPolynomial (UpperIdx (2 * n)) F :=
    ∑ σ ∈ canonicalMatchings n, h.coeff (matchingFinsupp σ) • matchingMono F σ
  have hsum_split : h - h_acc =
      ∑ μ ∈ h.support.filter (fun μ => ¬ IsPfaffAcceptableMono μ),
        MvPolynomial.monomial μ (h.coeff μ) := by
    ext μ
    rw [coeff_sub']
    have hrhs : (∑ ν ∈ h.support.filter (fun μ => ¬ IsPfaffAcceptableMono μ),
        MvPolynomial.monomial ν (h.coeff ν)).coeff μ =
        ∑ ν ∈ h.support.filter (fun μ => ¬ IsPfaffAcceptableMono μ),
          (MvPolynomial.monomial ν (h.coeff ν)).coeff μ := MvPolynomial.coeff_sum _ _ _
    rw [hrhs]
    by_cases hacc : IsPfaffAcceptableMono μ
    · have hnot : μ ∉ h.support.filter (fun μ => ¬ IsPfaffAcceptableMono μ) := by simp [hacc]
      rw [Finset.sum_eq_zero (fun ν hν => by
        rw [MvPolynomial.coeff_monomial, ite_neg (fun hEq : ν = μ => hnot (hEq ▸ hν))])]
      by_cases hmem : μ ∈ h.support
      · have hdeg : μ.degree = n :=
          (weight_one_eq_degree μ).symm.trans (hh (MvPolynomial.mem_support_iff.mp hmem))
        have hcard : μ.support.card = n := (pfaffAcceptable_cards hacc).1.trans hdeg
        obtain ⟨σ, hσ, hσ_set⟩ := exists_canonicalMatching_of_disjoint_edges hcard hacc.2
        have hμ_eq : matchingFinsupp σ = μ := by
          ext e
          have h1 := matchingFinsupp_apply_le_one σ e
          have h2 := hacc.1 e
          have hs : e ∈ (matchingFinsupp σ).support ↔ e ∈ μ.support := by
            rw [support_matchingFinsupp, hσ_set]
          by_cases he : e ∈ μ.support
          · have hm := hs.mpr he
            have p1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
            have p2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
            omega
          · have hm := mt hs.mp he
            rw [Finsupp.notMem_support_iff.mp hm, Finsupp.notMem_support_iff.mp he]
        rw [← hμ_eq]
        have hacc_c : h_acc.coeff (matchingFinsupp σ) = h.coeff (matchingFinsupp σ) := by
          simp only [h_acc, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
            matchingMono_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
          rw [Finset.sum_eq_single σ]
          · simp
          · intro τ hτ hne
            rw [ite_neg (fun hEq => hne (matchingFinsupp_injOn_canonicalMatchings hτ hσ hEq)),
              mul_zero]
          · intro habs; exact absurd hσ habs
        rw [hacc_c, sub_self]
      · have hz : h.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hmem
        have hacc_c : h_acc.coeff μ = 0 := by
          simp only [h_acc, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
            matchingMono_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
          refine Finset.sum_eq_zero fun σ _ => ?_
          by_cases hEq : matchingFinsupp σ = μ
          · subst hEq; rw [hz, zero_mul]
          · rw [ite_neg hEq, mul_zero]
        rw [hz, hacc_c, sub_self]
    · have hacc_c : h_acc.coeff μ = 0 := by
        simp only [h_acc, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
          matchingMono_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hne : matchingFinsupp σ ≠ μ := by
          intro hEq; subst hEq
          apply hacc
          refine ⟨matchingFinsupp_apply_le_one σ, fun e₁ h1 e₂ h2 h12 => ?_⟩
          rw [support_matchingFinsupp, matchingEdgeSet, Finset.mem_image] at h1 h2
          rcases h1 with ⟨i, _, rfl⟩; rcases h2 with ⟨j, _, rfl⟩
          exact matchingEdge_disjoint σ (fun h => h12 (h ▸ rfl))
        rw [ite_neg hne, mul_zero]
      rw [hacc_c, sub_zero]
      by_cases hmem : μ ∈ h.support
      · have hfilt : μ ∈ h.support.filter (fun μ => ¬ IsPfaffAcceptableMono μ) :=
          Finset.mem_filter.mpr ⟨hmem, hacc⟩
        rw [Finset.sum_eq_single μ]
        · simp
        · intro ν _ hne; rw [MvPolynomial.coeff_monomial, ite_neg hne]
        · intro habs; exact absurd hfilt habs
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        symm
        refine Finset.sum_eq_zero fun ν hν => ?_
        rw [MvPolynomial.coeff_monomial,
          ite_neg (fun hEq : ν = μ => hmem (hEq ▸ (Finset.mem_filter.mp hν).1))]
  rw [hsum_split]
  exact Ideal.sum_mem _ fun μ hμ =>
    monomial_mem_idealPfaffUnacc_of_not_acceptable F (Finset.mem_filter.mp hμ).2 _

/-- **Repaired Proposition 4.9 (Pfaffian, arbitrary `[Field F]`):**
A homogeneous degree-`n` polynomial `h` annihilates `pfaffianPoly F n` iff `h ∈ idealWPf F n`. -/
theorem prop4_9_pfaff (F : Type*) [Field F] {n : ℕ}
    {h : MvPolynomial (UpperIdx (2 * n)) F} (hh : h.IsHomogeneous n) :
    h ∈ apolarIdeal (pfaffianPoly F n) ↔ h ∈ idealWPf F n := by
  classical
  constructor
  · intro hann
    let h_acc : MvPolynomial (UpperIdx (2 * n)) F :=
      ∑ σ ∈ canonicalMatchings n, h.coeff (matchingFinsupp σ) • matchingMono F σ
    have h_diff_mem : h - h_acc ∈ idealWPf F n :=
      Ideal.span_mono Set.subset_union_right (sub_matching_part_mem_idealPfaffUnacc F hh)
    have hsum0 : ∑ σ ∈ canonicalMatchings n,
        h.coeff (matchingFinsupp σ) * (Equiv.Perm.sign σ : F) = 0 := by
      have hacc_ann : h_acc ∈ apolarIdeal (pfaffianPoly F n) := by
        rw [show h_acc = h - (h - h_acc) by abel]
        exact (apolarIdeal (pfaffianPoly F n)).sub_mem hann
          (idealWPf_le_apolarIdeal_pfaffianPoly F n h_diff_mem)
      have hc0 := congrArg (fun p : MvPolynomial (UpperIdx (2 * n)) F => p.coeff 0)
        (mem_apolarIdeal.mp hacc_ann)
      rw [coeff_zero', contract_sum_left, MvPolynomial.coeff_sum] at hc0
      rw [← hc0]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [contract_smul_left, MvPolynomial.coeff_smul, matchingMono_eq_monomial,
        coeff_contract_monomial, one_mul, add_zero, coeff_pfaffianPoly_matching hσ, smul_eq_mul]
    have hacc_eq : h_acc = ∑ σ ∈ canonicalMatchings n,
        h.coeff (matchingFinsupp σ) •
          (matchingMono F σ - (Equiv.Perm.sign σ : F) • matchingMono F 1) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, hsum0, zero_smul,
        sub_zero]
      rfl
    have hacc_mem : h_acc ∈ idealWPf F n := by
      rw [hacc_eq]
      refine Ideal.sum_mem _ fun σ hσ => ?_
      rw [MvPolynomial.smul_eq_C_mul]
      exact (idealWPf F n).mul_mem_left _ (matchingMono_binomial_mem_idealWPf_WHf F hσ).1
    rw [show h = (h - h_acc) + h_acc by abel]
    exact (idealWPf F n).add_mem h_diff_mem hacc_mem
  · exact fun hmem => idealWPf_le_apolarIdeal_pfaffianPoly F n hmem

/-- **Repaired Proposition 4.9 (Hafnian Dual, arbitrary `[Field F]`):**
A homogeneous degree-`n` polynomial `h` annihilates `hafnianPoly F n` iff `h ∈ idealWHf F n`. -/
theorem prop4_9_haf (F : Type*) [Field F] {n : ℕ}
    {h : MvPolynomial (UpperIdx (2 * n)) F} (hh : h.IsHomogeneous n) :
    h ∈ apolarIdeal (hafnianPoly F n) ↔ h ∈ idealWHf F n := by
  classical
  constructor
  · intro hann
    let h_acc : MvPolynomial (UpperIdx (2 * n)) F :=
      ∑ σ ∈ canonicalMatchings n, h.coeff (matchingFinsupp σ) • matchingMono F σ
    have h_diff_mem : h - h_acc ∈ idealWHf F n :=
      Ideal.span_mono Set.subset_union_right (sub_matching_part_mem_idealPfaffUnacc F hh)
    have hsum0 : ∑ σ ∈ canonicalMatchings n, h.coeff (matchingFinsupp σ) = 0 := by
      have hacc_ann : h_acc ∈ apolarIdeal (hafnianPoly F n) := by
        rw [show h_acc = h - (h - h_acc) by abel]
        exact (apolarIdeal (hafnianPoly F n)).sub_mem hann
          (idealWHf_le_apolarIdeal_hafnianPoly F n h_diff_mem)
      have hc0 := congrArg (fun p : MvPolynomial (UpperIdx (2 * n)) F => p.coeff 0)
        (mem_apolarIdeal.mp hacc_ann)
      rw [coeff_zero', contract_sum_left, MvPolynomial.coeff_sum] at hc0
      rw [← hc0]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [contract_smul_left, MvPolynomial.coeff_smul, matchingMono_eq_monomial,
        coeff_contract_monomial, one_mul, add_zero, coeff_hafnianPoly_matching hσ, smul_eq_mul,
        mul_one]
    have hacc_eq : h_acc = ∑ σ ∈ canonicalMatchings n,
        h.coeff (matchingFinsupp σ) • (matchingMono F σ - matchingMono F 1) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum0, zero_smul, sub_zero]
      rfl
    have hacc_mem : h_acc ∈ idealWHf F n := by
      rw [hacc_eq]
      refine Ideal.sum_mem _ fun σ hσ => ?_
      rw [MvPolynomial.smul_eq_C_mul]
      exact (idealWHf F n).mul_mem_left _ (matchingMono_binomial_mem_idealWPf_WHf F hσ).2
    rw [show h = (h - h_acc) + h_acc by abel]
    exact (idealWHf F n).add_mem h_diff_mem hacc_mem
  · exact fun hmem => idealWHf_le_apolarIdeal_hafnianPoly F n hmem

/-- Helper: order-preserving submatrix embedding maps `idealWPf R k` into `idealWPf R n` (and
`idealWHf R k` into `idealWHf R n`). -/
private theorem rename_mem_idealWPf_WHf (R : Type*) [CommRing R] {k n : ℕ}
    (ι : Fin (2 * k) ↪o Fin (2 * n)) :
    (∀ p ∈ idealWPf R k, MvPolynomial.rename (embedUpperIdx ι) p ∈ idealWPf R n) ∧
    (∀ p ∈ idealWHf R k, MvPolynomial.rename (embedUpperIdx ι) p ∈ idealWHf R n) := by
  let emb := embedUpperIdx ι
  have hU : ∀ e₁ e₂ : UpperIdx (2 * k), ¬ EdgeDisjoint e₁ e₂ →
      ¬ EdgeDisjoint (emb e₁) (emb e₂) := by
    intro e₁ e₂ hnd hde
    exact hnd ⟨fun h => hde.1 (congrArg ι h), fun h => hde.2.1 (congrArg ι h),
      fun h => hde.2.2.1 (congrArg ι h), fun h => hde.2.2.2 (congrArg ι h)⟩
  constructor
  · intro p hp
    have hle : Ideal.map (MvPolynomial.rename emb).toRingHom (idealWPf R k) ≤ idealWPf R n := by
      rw [idealWPf, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨g, (⟨a, b, c, d, hab, hbc, hcd, rfl | rfl⟩ | ⟨e₁, e₂, hnd, rfl⟩), rfl⟩
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pfaff4Gen₁, map_add, map_mul,
          MvPolynomial.rename_X]
        exact Ideal.subset_span (Or.inl ⟨ι a, ι b, ι c, ι d, ι.strictMono hab, ι.strictMono hbc,
          ι.strictMono hcd, Or.inl rfl⟩)
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pfaff4Gen₂, map_sub, map_mul,
          MvPolynomial.rename_X]
        exact Ideal.subset_span (Or.inl ⟨ι a, ι b, ι c, ι d, ι.strictMono hab, ι.strictMono hbc,
          ι.strictMono hcd, Or.inr rfl⟩)
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, MvPolynomial.rename_X]
        exact Ideal.subset_span (Or.inr ⟨emb e₁, emb e₂, hU e₁ e₂ hnd, rfl⟩)
    exact hle (Ideal.mem_map_of_mem _ hp)
  · intro p hp
    have hle : Ideal.map (MvPolynomial.rename emb).toRingHom (idealWHf R k) ≤ idealWHf R n := by
      rw [idealWHf, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨g, (⟨a, b, c, d, hab, hbc, hcd, rfl | rfl⟩ | ⟨e₁, e₂, hnd, rfl⟩), rfl⟩
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, haf4Gen₁, map_sub, map_mul,
          MvPolynomial.rename_X]
        exact Ideal.subset_span (Or.inl ⟨ι a, ι b, ι c, ι d, ι.strictMono hab, ι.strictMono hbc,
          ι.strictMono hcd, Or.inl rfl⟩)
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, haf4Gen₂, map_sub, map_mul,
          MvPolynomial.rename_X]
        exact Ideal.subset_span (Or.inl ⟨ι a, ι b, ι c, ι d, ι.strictMono hab, ι.strictMono hbc,
          ι.strictMono hcd, Or.inr rfl⟩)
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, MvPolynomial.rename_X]
        exact Ideal.subset_span (Or.inr ⟨emb e₁, emb e₂, hU e₁ e₂ hnd, rfl⟩)
    exact hle (Ideal.mem_map_of_mem _ hp)

/-- **Direct-Sum Vertex-Support Decomposition (`Corollary 4.10` / `[SH12-E3]` Repair):**
Every homogeneous degree-`k` polynomial `h` in `UpperIdx (2 * n)` decomposes canonically as
`h = h_unacc + ∑ I : EvenSubset n k, rename (embedUpperIdx (I.1.orderEmbOfFin I.2)) (h_sub I)`,
with `h_unacc ∈ idealPfaffUnacc F n`, `(h_sub I).IsHomogeneous k`, and pairwise contraction
orthogonality across distinct `2k`-vertex subsets `I ≠ J`. -/
theorem pfaff_support_decomp (F : Type*) [Field F] {n k : ℕ}
    {h : MvPolynomial (UpperIdx (2 * n)) F} (hh : h.IsHomogeneous k) :
    ∃ (h_unacc : MvPolynomial (UpperIdx (2 * n)) F)
      (h_sub : EvenSubset n k → MvPolynomial (UpperIdx (2 * k)) F),
      h_unacc ∈ idealPfaffUnacc F n ∧
      (∀ I : EvenSubset n k, (h_sub I).IsHomogeneous k) ∧
      h = h_unacc + ∑ I : EvenSubset n k,
        MvPolynomial.rename (embedUpperIdx (I.1.orderEmbOfFin I.2)) (h_sub I) ∧
      (∀ (I J : EvenSubset n k), I ≠ J →
        ∀ f : MvPolynomial (UpperIdx (2 * k)) F, f.IsHomogeneous k →
          (∀ μ ∈ f.support, edgeMonoVertices μ = Finset.univ) →
          contract (MvPolynomial.rename (embedUpperIdx (J.1.orderEmbOfFin J.2)) (h_sub J))
            (MvPolynomial.rename (embedUpperIdx (I.1.orderEmbOfFin I.2)) f) = 0) := by
  classical
  let embOf : EvenSubset n k → UpperIdx (2 * k) ↪ UpperIdx (2 * n) :=
    fun I => embedUpperIdx (I.1.orderEmbOfFin I.2)
  let h_unacc : MvPolynomial (UpperIdx (2 * n)) F :=
    ∑ μ ∈ h.support.filter (fun μ => ¬ IsPfaffAcceptableMono μ), MvPolynomial.monomial μ (h.coeff μ)
  let h_sub : EvenSubset n k → MvPolynomial (UpperIdx (2 * k)) F := fun I =>
    ∑ σ ∈ canonicalMatchings k,
      h.coeff (Finsupp.mapDomain (embOf I) (matchingFinsupp σ)) • matchingMono F σ
  have hunacc_mem : h_unacc ∈ idealPfaffUnacc F n :=
    Ideal.sum_mem _ fun μ hμ =>
      monomial_mem_idealPfaffUnacc_of_not_acceptable F (Finset.mem_filter.mp hμ).2 _
  have hsub_hom : ∀ I : EvenSubset n k, (h_sub I).IsHomogeneous k := fun I => by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, matchingMono_eq_monomial]
    have hmon : (MvPolynomial.monomial (matchingFinsupp σ) (1 : F)).IsHomogeneous k := by
      simpa using isHomogeneous_monomial_degree (matchingFinsupp σ) (1 : F)
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul hmon
  have hsub_acc : ∀ (I : EvenSubset n k) (σ : Equiv.Perm (Fin (2 * k))),
      IsPfaffAcceptableMono (Finsupp.mapDomain (embOf I) (matchingFinsupp σ)) := by
    intro I σ
    constructor
    · intro e
      by_cases hr : e ∈ Set.range (embOf I)
      · rcases hr with ⟨e', rfl⟩
        rw [Finsupp.mapDomain_apply_of_injective (embOf I).injective]
        exact matchingFinsupp_apply_le_one σ e'
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]; omega
    · intro e₁ h1 e₂ h2 hne
      rw [support_mapDomain_of_injective (embOf I).injective, support_matchingFinsupp,
        Finset.mem_image] at h1 h2
      rcases h1 with ⟨u₁, hu₁, rfl⟩; rcases h2 with ⟨u₂, hu₂, rfl⟩
      rcases Finset.mem_image.mp hu₁ with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨b, _, rfl⟩
      have hab : a ≠ b := fun h => hne (h ▸ rfl)
      have hd := matchingEdge_disjoint σ hab
      let ι := I.1.orderEmbOfFin I.2
      exact ⟨fun h => hd.1 (ι.injective h), fun h => hd.2.1 (ι.injective h),
        fun h => hd.2.2.1 (ι.injective h), fun h => hd.2.2.2 (ι.injective h)⟩
  have hsub_verts : ∀ (I : EvenSubset n k) (μ : UpperIdx (2 * n) →₀ ℕ),
      μ ∈ (MvPolynomial.rename (embOf I) (h_sub I)).support → edgeMonoVertices μ = I.1 := by
    intro I μ hμ
    rw [map_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hμ
    have hex : ∃ σ ∈ canonicalMatchings k,
        (MvPolynomial.rename (embOf I)
          (h.coeff (Finsupp.mapDomain (embOf I) (matchingFinsupp σ)) • matchingMono F σ)).coeff μ ≠
            0 := by
      by_contra hall; push Not at hall; exact hμ (Finset.sum_eq_zero hall)
    rcases hex with ⟨σ, hσ, hne⟩
    rw [map_smul, MvPolynomial.coeff_smul, matchingMono_eq_monomial, MvPolynomial.rename_monomial,
      MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with hEq
    · subst hEq
      have hcoeff : (hafnianMinor ℤ I.2).coeff (Finsupp.mapDomain (embOf I) (matchingFinsupp σ)) = 1 := by
        rw [hafnianMinor, MvPolynomial.coeff_rename_mapDomain _ (embOf I).injective,
          coeff_hafnianPoly_matching hσ]
      exact edgeMonoVertices_of_mem_hafnianMinor I.2
        (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))
    · simp at hne
  have hrecon : h = h_unacc + ∑ I : EvenSubset n k, MvPolynomial.rename (embOf I) (h_sub I) := by
    ext μ
    rw [coeff_add']
    by_cases hacc : IsPfaffAcceptableMono μ
    · have hunacc_c : h_unacc.coeff μ = 0 := by
        simp only [h_unacc, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun ν hν => ite_neg fun hEq : ν = μ => ?_
        exact (Finset.mem_filter.mp hν).2 (hEq ▸ hacc)
      rw [hunacc_c, zero_add, MvPolynomial.coeff_sum]
      by_cases hmem : μ ∈ h.support
      · have hdeg : μ.degree = k :=
          (weight_one_eq_degree μ).symm.trans (hh (MvPolynomial.mem_support_iff.mp hmem))
        obtain ⟨hsupp_c, hverts_c⟩ := pfaffAcceptable_cards hacc
        rw [hdeg] at hsupp_c hverts_c
        let I₀ : EvenSubset n k := ⟨edgeMonoVertices μ, hverts_c⟩
        let ι := I₀.1.orderEmbOfFin I₀.2
        have hμ_range : ∀ e ∈ μ.support, e ∈ Set.range (embOf I₀) := by
          intro e he
          have h1 : e.1.1 ∈ Set.range ι := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
          have h2 : e.1.2 ∈ Set.range ι := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
          rcases h1 with ⟨u, hu⟩; rcases h2 with ⟨v, hv⟩
          exact ⟨⟨(u, v), ι.lt_iff_lt.mp (by rw [hu, hv]; exact e.2)⟩, Subtype.ext (Prod.ext hu hv)⟩
        let M' : Finset (UpperIdx (2 * k)) := Finset.univ.filter (fun e' => embOf I₀ e' ∈ μ.support)
        have hM'_img : M'.image (embOf I₀) = μ.support := by
          ext e; simp only [Finset.mem_image, M', Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨e', he', rfl⟩; exact he'
          · intro he; rcases hμ_range e he with ⟨e', rfl⟩; exact ⟨e', he, rfl⟩
        have hM'_card : M'.card = k := by
          have h1 := Finset.card_image_of_injective M' (embOf I₀).injective
          rw [hM'_img, hsupp_c] at h1
          exact h1.symm
        have hM'_disj : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → EdgeDisjoint e₁ e₂ := by
          intro e₁ h1 e₂ h2 hne
          have hd := hacc.2 _ (Finset.mem_filter.mp h1).2 _ (Finset.mem_filter.mp h2).2
            (fun h => hne ((embOf I₀).injective h))
          exact ⟨fun h => hd.1 (congrArg ι h), fun h => hd.2.1 (congrArg ι h),
            fun h => hd.2.2.1 (congrArg ι h), fun h => hd.2.2.2 (congrArg ι h)⟩
        obtain ⟨σ₀, hσ₀, hσ₀_set⟩ := exists_canonicalMatching_of_disjoint_edges hM'_card hM'_disj
        have hμ_eq : Finsupp.mapDomain (embOf I₀) (matchingFinsupp σ₀) = μ := by
          ext e
          have hmd_supp : (Finsupp.mapDomain (embOf I₀) (matchingFinsupp σ₀)).support = μ.support := by
            rw [support_mapDomain_of_injective (embOf I₀).injective, support_matchingFinsupp,
              hσ₀_set, hM'_img]
          have hmd_le : Finsupp.mapDomain (embOf I₀) (matchingFinsupp σ₀) e ≤ 1 := by
            by_cases hr : e ∈ Set.range (embOf I₀)
            · rcases hr with ⟨e', rfl⟩
              rw [Finsupp.mapDomain_apply_of_injective (embOf I₀).injective]
              exact matchingFinsupp_apply_le_one σ₀ e'
            · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]; omega
          by_cases he : e ∈ μ.support
          · have hm := hmd_supp.symm ▸ he
            have p1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
            have p2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
            have h3 := hacc.1 e
            omega
          · have hm : e ∉ (Finsupp.mapDomain (embOf I₀) (matchingFinsupp σ₀)).support :=
              hmd_supp.symm ▸ he
            rw [Finsupp.notMem_support_iff.mp hm, Finsupp.notMem_support_iff.mp he]
        rw [Finset.sum_eq_single I₀]
        · rw [← hμ_eq, MvPolynomial.coeff_rename_mapDomain _ (embOf I₀).injective]
          simp only [h_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
            matchingMono_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
          rw [Finset.sum_eq_single σ₀]
          · simp
          · intro τ hτ hne
            rw [ite_neg (fun hEq => hne (matchingFinsupp_injOn_canonicalMatchings hτ hσ₀ hEq)),
              mul_zero]
          · intro habs; exact absurd hσ₀ habs
        · intro I _ hne
          by_contra hnz
          exact hne (Subtype.ext (hsub_verts I μ (MvPolynomial.mem_support_iff.mpr hnz)).symm)
        · intro habs; exact absurd (Finset.mem_univ I₀) habs
      · have hz : h.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hmem
        rw [hz]
        symm
        refine Finset.sum_eq_zero fun I _ => ?_
        rw [map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun σ _ => ?_
        rw [map_smul, MvPolynomial.coeff_smul, matchingMono_eq_monomial, MvPolynomial.rename_monomial,
          MvPolynomial.coeff_monomial, smul_eq_mul]
        by_cases hEq : Finsupp.mapDomain (embOf I) (matchingFinsupp σ) = μ
        · rw [hEq, hz, zero_mul]
        · rw [ite_neg hEq, mul_zero]
    · have hsum0 : (∑ I : EvenSubset n k, MvPolynomial.rename (embOf I) (h_sub I)).coeff μ = 0 := by
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun I _ => ?_
        rw [map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun σ _ => ?_
        rw [map_smul, MvPolynomial.coeff_smul, matchingMono_eq_monomial, MvPolynomial.rename_monomial,
          MvPolynomial.coeff_monomial, smul_eq_mul]
        rw [ite_neg (fun hEq : Finsupp.mapDomain (embOf I) (matchingFinsupp σ) = μ =>
          hacc (hEq ▸ hsub_acc I σ)), mul_zero]
      rw [hsum0, add_zero]
      by_cases hmem : μ ∈ h.support
      · have hfilt : μ ∈ h.support.filter (fun μ => ¬ IsPfaffAcceptableMono μ) :=
          Finset.mem_filter.mpr ⟨hmem, hacc⟩
        simp only [h_unacc, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single μ]
        · simp
        · intro ν _ hne; rw [ite_neg hne]
        · intro habs; exact absurd hfilt habs
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        symm
        simp only [h_unacc, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun ν hν =>
          ite_neg (fun hEq : ν = μ => hmem (hEq ▸ (Finset.mem_filter.mp hν).1))
  refine ⟨h_unacc, h_sub, hunacc_mem, hsub_hom, hrecon, ?_⟩
  intro I J hIJ f hf hf_verts
  ext γ
  rw [coeff_contract, coeff_zero']
  refine Finset.sum_eq_zero fun α hα => ?_
  have hα_deg : α.degree = k :=
    (weight_one_eq_degree α).symm.trans
      (isHomogeneous_rename (embOf J) (hsub_hom J) (MvPolynomial.mem_support_iff.mp hα))
  have hα_verts := hsub_verts J α hα
  have hf_zero : (MvPolynomial.rename (embOf I) f).coeff (α + γ) = 0 := by
    by_contra hnz
    have hαγ_deg : (α + γ).degree = k :=
      (weight_one_eq_degree (α + γ)).symm.trans (isHomogeneous_rename (embOf I) hf hnz)
    rw [finsupp_degree_add, hα_deg] at hαγ_deg
    have hγ0 : γ = 0 := by
      ext x; by_contra hx
      have hpos : 1 ≤ γ x := Nat.pos_of_ne_zero hx
      have hle := Finset.single_le_sum (f := fun y => γ y) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hx)
      change γ x ≤ γ.degree at hle
      omega
    rw [hγ0, add_zero] at hnz
    by_cases hdom : ∃ δ : UpperIdx (2 * k) →₀ ℕ, Finsupp.mapDomain (embOf I) δ = α
    · rcases hdom with ⟨δ, rfl⟩
      rw [MvPolynomial.coeff_rename_mapDomain _ (embOf I).injective] at hnz
      have hδ_v := hf_verts δ (MvPolynomial.mem_support_iff.mpr hnz)
      have hIv : edgeMonoVertices (Finsupp.mapDomain (embOf I) δ) = I.1 := by
        rw [edgeMonoVertices, support_mapDomain_of_injective (embOf I).injective,
          Finset.image_image, Finset.image_image]
        ext v
        simp only [Finset.mem_union, Finset.mem_image, Function.comp_apply, embOf, embedUpperIdx]
        constructor
        · rintro (⟨e, _, rfl⟩ | ⟨e, _, rfl⟩) <;> exact Finset.orderEmbOfFin_mem I.1 I.2 _
        · intro hv
          have hr : v ∈ Set.range (I.1.orderEmbOfFin I.2) := by
            rw [Finset.range_orderEmbOfFin]; exact hv
          rcases hr with ⟨x, rfl⟩
          have hx : x ∈ edgeMonoVertices δ := by rw [hδ_v]; exact Finset.mem_univ x
          rcases Finset.mem_union.mp hx with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨e, he, rfl⟩; exact Or.inl ⟨e, he, rfl⟩
          · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩; exact Or.inr ⟨e, he, rfl⟩
      exact hIJ (Subtype.ext (hIv.symm.trans hα_verts))
    · push Not at hdom
      apply hnz
      apply MvPolynomial.coeff_rename_eq_zero
      intro δ hδ; exact absurd hδ (hdom δ)
  rw [hf_zero, mul_zero]

/-- Helper: every monomial in `pfaffianPoly F k` or `hafnianPoly F k` covers all vertices `Fin (2 * k)`. -/
private theorem pfaff_haf_support_verts_univ (F : Type*) [Field F] {k : ℕ}
    {μ : UpperIdx (2 * k) →₀ ℕ} :
    (μ ∈ (pfaffianPoly F k).support → edgeMonoVertices μ = Finset.univ) ∧
    (μ ∈ (hafnianPoly F k).support → edgeMonoVertices μ = Finset.univ) := by
  have hof : ∀ σ ∈ canonicalMatchings k, edgeMonoVertices (matchingFinsupp σ) = Finset.univ := by
    intro σ hσ
    have hcard : (matchingFinsupp σ).support.card = k := by
      rw [support_matchingFinsupp, matchingEdgeSet,
        Finset.card_image_of_injective _ (matchingEdge_injective σ), Finset.card_univ,
        Fintype.card_fin]
    have hacc : IsPfaffAcceptableMono (matchingFinsupp σ) := by
      refine ⟨matchingFinsupp_apply_le_one σ, fun e₁ h1 e₂ h2 h12 => ?_⟩
      rw [support_matchingFinsupp, matchingEdgeSet, Finset.mem_image] at h1 h2
      rcases h1 with ⟨i, _, rfl⟩; rcases h2 with ⟨j, _, rfl⟩
      exact matchingEdge_disjoint σ (fun h => h12 (h ▸ rfl))
    have hvc : (edgeMonoVertices (matchingFinsupp σ)).card = 2 * k := by
      rw [(pfaffAcceptable_cards hacc).2, matchingFinsupp_degree]
    exact Finset.eq_univ_of_card _ (by rw [hvc, Fintype.card_fin])
  constructor
  · intro hμ
    by_cases hex : ∃ σ ∈ canonicalMatchings k, matchingFinsupp σ = μ
    · rcases hex with ⟨σ, hσ, rfl⟩; exact hof σ hσ
    · push Not at hex
      exact absurd (coeff_pfaffianPoly_eq_zero_of_not_matching hex) (MvPolynomial.mem_support_iff.mp hμ)
  · intro hμ
    by_cases hex : ∃ σ ∈ canonicalMatchings k, matchingFinsupp σ = μ
    · rcases hex with ⟨σ, hσ, rfl⟩; exact hof σ hσ
    · push Not at hex
      exact absurd (coeff_hafnianPoly_eq_zero_of_not_matching hex) (MvPolynomial.mem_support_iff.mp hμ)

/-- **Repaired Corollary 4.10 (Pfaffian, `[SH12-E3]`, arbitrary `[Field F]`):**
For every `k ≤ n` and homogeneous degree-`k` polynomial `h`,
`h ∈ apolarIdeal (pfaffianPoly F n) ↔ h ∈ idealWPf F n`. -/
theorem cor4_10_pfaff (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n)
    {h : MvPolynomial (UpperIdx (2 * n)) F} (hh : h.IsHomogeneous k) :
    h ∈ apolarIdeal (pfaffianPoly F n) ↔ h ∈ idealWPf F n := by
  constructor
  · intro hann
    obtain ⟨h_unacc, h_sub, hunacc, hsub_hom, hrecon, horth⟩ := pfaff_support_decomp F hh
    rw [hrecon]
    refine (idealWPf F n).add_mem (Ideal.span_mono Set.subset_union_right hunacc) ?_
    refine Ideal.sum_mem _ fun I _ => ?_
    let emb := embedUpperIdx (I.1.orderEmbOfFin I.2)
    have hmem_cs : pfaffianMinor F I.2 ∈ contractSpace F (n - k) (pfaffianPoly F n) := by
      rw [lem4_8_contractSpace_pfaffianPoly F (Nat.sub_le n k), Nat.sub_sub_self hk]
      exact Submodule.subset_span ⟨I, rfl⟩
    rcases mem_contractSpace_iff.mp hmem_cs with ⟨q0, _, hq0⟩
    have hh_minor : contract h (pfaffianMinor F I.2) = 0 := by
      rw [← hq0, ← contract_mul, mul_comm h q0, contract_mul, mem_apolarIdeal.mp hann,
        contract_zero_right]
    have hu_minor : contract h_unacc (pfaffianMinor F I.2) = 0 := by
      rw [← hq0, ← contract_mul, mul_comm h_unacc q0, contract_mul,
        mem_apolarIdeal.mp ((idealPfaffUnacc_le_apolarIdeal F n).1 hunacc), contract_zero_right]
    have hI_minor : contract (MvPolynomial.rename emb (h_sub I)) (pfaffianMinor F I.2) = 0 := by
      rw [hrecon, contract_add_left, hu_minor, zero_add, contract_sum_left] at hh_minor
      rw [Finset.sum_eq_single I] at hh_minor
      · exact hh_minor
      · intro J _ hJI
        exact horth I J hJI.symm (pfaffianPoly F k) (pfaffianPoly_isHomogeneous F k)
          (fun _ hμ => (pfaff_haf_support_verts_univ F).1 hμ)
      · intro habs; exact absurd (Finset.mem_univ I) habs
    have hsub_ann : h_sub I ∈ apolarIdeal (pfaffianPoly F k) := by
      rw [mem_apolarIdeal]
      have hren : MvPolynomial.rename emb (contract (h_sub I) (pfaffianPoly F k)) = 0 := by
        rw [← contract_rename_inj emb.injective]; exact hI_minor
      exact MvPolynomial.rename_injective emb emb.injective (hren.trans (map_zero _).symm)
    exact (rename_mem_idealWPf_WHf F (I.1.orderEmbOfFin I.2)).1 _
      ((prop4_9_pfaff F (hsub_hom I)).mp hsub_ann)
  · exact fun hmem => idealWPf_le_apolarIdeal_pfaffianPoly F n hmem

/-- **Repaired Corollary 4.10 (Hafnian Dual, `[SH12-E3]`, arbitrary `[Field F]`):**
For every `k ≤ n` and homogeneous degree-`k` polynomial `h`,
`h ∈ apolarIdeal (hafnianPoly F n) ↔ h ∈ idealWHf F n`. -/
theorem cor4_10_haf (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n)
    {h : MvPolynomial (UpperIdx (2 * n)) F} (hh : h.IsHomogeneous k) :
    h ∈ apolarIdeal (hafnianPoly F n) ↔ h ∈ idealWHf F n := by
  constructor
  · intro hann
    obtain ⟨h_unacc, h_sub, hunacc, hsub_hom, hrecon, horth⟩ := pfaff_support_decomp F hh
    rw [hrecon]
    refine (idealWHf F n).add_mem (Ideal.span_mono Set.subset_union_right hunacc) ?_
    refine Ideal.sum_mem _ fun I _ => ?_
    let emb := embedUpperIdx (I.1.orderEmbOfFin I.2)
    have hmem_cs : hafnianMinor F I.2 ∈ contractSpace F (n - k) (hafnianPoly F n) := by
      rw [lem4_8_contractSpace_hafnianPoly F (Nat.sub_le n k), Nat.sub_sub_self hk]
      exact Submodule.subset_span ⟨I, rfl⟩
    rcases mem_contractSpace_iff.mp hmem_cs with ⟨q0, _, hq0⟩
    have hh_minor : contract h (hafnianMinor F I.2) = 0 := by
      rw [← hq0, ← contract_mul, mul_comm h q0, contract_mul, mem_apolarIdeal.mp hann,
        contract_zero_right]
    have hu_minor : contract h_unacc (hafnianMinor F I.2) = 0 := by
      rw [← hq0, ← contract_mul, mul_comm h_unacc q0, contract_mul,
        mem_apolarIdeal.mp ((idealPfaffUnacc_le_apolarIdeal F n).2 hunacc), contract_zero_right]
    have hI_minor : contract (MvPolynomial.rename emb (h_sub I)) (hafnianMinor F I.2) = 0 := by
      rw [hrecon, contract_add_left, hu_minor, zero_add, contract_sum_left] at hh_minor
      rw [Finset.sum_eq_single I] at hh_minor
      · exact hh_minor
      · intro J _ hJI
        exact horth I J hJI.symm (hafnianPoly F k) (hafnianPoly_isHomogeneous F k)
          (fun _ hμ => (pfaff_haf_support_verts_univ F).2 hμ)
      · intro habs; exact absurd (Finset.mem_univ I) habs
    have hsub_ann : h_sub I ∈ apolarIdeal (hafnianPoly F k) := by
      rw [mem_apolarIdeal]
      have hren : MvPolynomial.rename emb (contract (h_sub I) (hafnianPoly F k)) = 0 := by
        rw [← contract_rename_inj emb.injective]; exact hI_minor
      exact MvPolynomial.rename_injective emb emb.injective (hren.trans (map_zero _).symm)
    exact (rename_mem_idealWPf_WHf F (I.1.orderEmbOfFin I.2)).2 _
      ((prop4_9_haf F (hsub_hom I)).mp hsub_ann)
  · exact fun hmem => idealWHf_le_apolarIdeal_hafnianPoly F n hmem

/-- High-degree saturation: every homogeneous polynomial of degree `> n` in `UpperIdx (2 * n)`
belongs to `idealPfaffUnacc R n`. -/
theorem mem_idealPfaffUnacc_of_isHomogeneous_gt (R : Type*) [CommRing R] {n k : ℕ} (hk : n < k)
    {h : MvPolynomial (UpperIdx (2 * n)) R} (hh : h.IsHomogeneous k) :
    h ∈ idealPfaffUnacc R n := by
  rw [MvPolynomial.as_sum h]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  have hdeg : μ.degree = k :=
    (weight_one_eq_degree μ).symm.trans (hh (MvPolynomial.mem_support_iff.mp hμ))
  have hnot : ¬ IsPfaffAcceptableMono μ := by
    intro hacc
    have hv := (pfaffAcceptable_cards hacc).2
    have hle : (edgeMonoVertices μ).card ≤ 2 * n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (edgeMonoVertices μ)
    omega
  exact monomial_mem_idealPfaffUnacc_of_not_acceptable R hnot _

/-- **Theorem 4.11 (Shafiei 2015, arbitrary `[Field F]`):**
The apolar ideal `Ann(Pf_{2n})` of the generic `2n × 2n` skew-symmetric Pfaffian equals `(W_Pf)`
and is generated in degree `2` over every `[Field F]` (including characteristic `2`). -/
theorem thm4_11_apolarIdeal_pfaffianPoly (F : Type*) [Field F] (n : ℕ) :
    apolarIdeal (pfaffianPoly F n) = idealWPf F n := by
  refine apolarIdeal_eq_of_homogeneous (pfaffianPoly_isHomogeneous F n) (idealWPf F n)
    (idealWPf_le_apolarIdeal_pfaffianPoly F n) fun k h hh hann => ?_
  by_cases hk : k ≤ n
  · exact (cor4_10_pfaff F hk hh).mp hann
  · exact Ideal.span_mono Set.subset_union_right
      (mem_idealPfaffUnacc_of_isHomogeneous_gt F (by omega) hh)

/-- **Theorem 4.14 (Zero-Diagonal Symmetric Hafnian, arbitrary `[Field F]`):**
The apolar ideal `Ann(Hf_{2n})` in the strictly upper-triangular ring equals `(W_Hf)` and is
generated in degree `2` over every `[Field F]`. -/
theorem thm4_14_apolarIdeal_hafnianPoly (F : Type*) [Field F] (n : ℕ) :
    apolarIdeal (hafnianPoly F n) = idealWHf F n := by
  refine apolarIdeal_eq_of_homogeneous (hafnianPoly_isHomogeneous F n) (idealWHf F n)
    (idealWHf_le_apolarIdeal_hafnianPoly F n) fun k h hh hann => ?_
  by_cases hk : k ≤ n
  · exact (cor4_10_haf F hk hh).mp hann
  · exact Ideal.span_mono Set.subset_union_right
      (mem_idealPfaffUnacc_of_isHomogeneous_gt F (by omega) hh)

/-- Degree-1 diagonal variable generator set `{ X(i, i) | i : Fin (2 * n) }` in the full symmetric
matrix variable ring `UpperLeIdx (2 * n)`. -/
def symmDiagGenSet (R : Type*) [CommRing R] (n : ℕ) :
    Set (MvPolynomial (UpperLeIdx (2 * n)) R) :=
  { g | ∃ i : Fin (2 * n), g = MvPolynomial.X ⟨(i, i), le_rfl⟩ }

/-- Ideal generated by the degree-1 diagonal variables `X(i, i)` in `UpperLeIdx (2 * n)`. -/
noncomputable def idealSymmDiag (R : Type*) [CommRing R] (n : ℕ) :
    Ideal (MvPolynomial (UpperLeIdx (2 * n)) R) :=
  Ideal.span (symmDiagGenSet R n)

/-- Full symmetric-matrix Hafnian apolar ideal `(X_{ii}) + (W_Hf)` in `UpperLeIdx (2 * n)`. -/
noncomputable def idealWHfFull (R : Type*) [CommRing R] (n : ℕ) :
    Ideal (MvPolynomial (UpperLeIdx (2 * n)) R) :=
  idealSymmDiag R n ⊔
    Ideal.map (MvPolynomial.rename (upperToLeEmb (2 * n))).toRingHom (idealWHf R n)

/-- Projection algebra homomorphism killing diagonal variables `X(i, i) ↦ 0` and preserving strictly
upper-triangular variables. -/
noncomputable def projUpperAlgHom (R : Type*) [CommRing R] (m : ℕ) :
    MvPolynomial (UpperLeIdx m) R →ₐ[R] MvPolynomial (UpperIdx m) R :=
  MvPolynomial.aeval fun e : UpperLeIdx m =>
    if h : e.1.1 < e.1.2 then MvPolynomial.X ⟨e.1, h⟩ else 0

/-- Helper: `projUpperAlgHom` is left-inverse to `MvPolynomial.rename (upperToLeEmb m)`. -/
private theorem projUpperAlgHom_rename (R : Type*) [CommRing R] (m : ℕ)
    (p : MvPolynomial (UpperIdx m) R) :
    projUpperAlgHom R m (MvPolynomial.rename (upperToLeEmb m) p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [projUpperAlgHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p e hp =>
      rw [map_mul, MvPolynomial.rename_X, map_mul, hp]
      have hXe : projUpperAlgHom R m (MvPolynomial.X (upperToLeEmb m e)) = MvPolynomial.X e := by
        rw [projUpperAlgHom, MvPolynomial.aeval_X]
        change (if h : e.1.1 < e.1.2 then MvPolynomial.X ⟨e.1, h⟩ else 0) = MvPolynomial.X e
        simp [e.2]
      rw [hXe]

/-- Helper: for every `g` in the full symmetric ring, `g - rename (projUpper g) ∈ idealSymmDiag`. -/
private theorem sub_rename_projUpper_mem_idealSymmDiag (R : Type*) [CommRing R] (n : ℕ)
    (g : MvPolynomial (UpperLeIdx (2 * n)) R) :
    g - MvPolynomial.rename (upperToLeEmb (2 * n)) (projUpperAlgHom R (2 * n) g) ∈
      idealSymmDiag R n := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [projUpperAlgHom]
  | add p q hp hq =>
      rw [map_add, map_add, show (p + q) - (MvPolynomial.rename (upperToLeEmb (2 * n))
        (projUpperAlgHom R (2 * n) p) + MvPolynomial.rename (upperToLeEmb (2 * n))
        (projUpperAlgHom R (2 * n) q)) =
        (p - MvPolynomial.rename (upperToLeEmb (2 * n)) (projUpperAlgHom R (2 * n) p)) +
        (q - MvPolynomial.rename (upperToLeEmb (2 * n)) (projUpperAlgHom R (2 * n) q)) by ring]
      exact (idealSymmDiag R n).add_mem hp hq
  | mul_X p e hp =>
      rw [map_mul, map_mul]
      by_cases hlt : e.1.1 < e.1.2
      · have hXe : MvPolynomial.rename (upperToLeEmb (2 * n))
            (projUpperAlgHom R (2 * n) (MvPolynomial.X e)) = MvPolynomial.X e := by
          simp only [projUpperAlgHom, MvPolynomial.aeval_X, hlt, ↓reduceDIte, MvPolynomial.rename_X,
            upperToLeEmb]
          rfl
        rw [hXe, ← sub_mul]
        exact (idealSymmDiag R n).mul_mem_right _ hp
      · have heq : e.1.1 = e.1.2 := le_antisymm e.2 (not_lt.mp hlt)
        have he_diag : e = ⟨(e.1.1, e.1.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl heq.symm)
        have hX0 : projUpperAlgHom R (2 * n) (MvPolynomial.X e) = 0 := by
          simp [projUpperAlgHom, hlt]
        rw [hX0, map_zero, mul_zero, sub_zero, he_diag]
        exact (idealSymmDiag R n).mul_mem_left _ (Ideal.subset_span ⟨e.1.1, rfl⟩)

/-- Helper: `projUpperAlgHom` preserves homogeneity of every degree `k`. -/
private theorem projUpperAlgHom_isHomogeneous (R : Type*) [CommRing R] (m k : ℕ)
    {g : MvPolynomial (UpperLeIdx m) R} (hg : g.IsHomogeneous k) :
    (projUpperAlgHom R m g).IsHomogeneous k := by
  classical
  rw [MvPolynomial.as_sum g, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  have hdeg : μ.degree = k :=
    (weight_one_eq_degree μ).symm.trans (hg (MvPolynomial.mem_support_iff.mp hμ))
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : projUpperAlgHom R m (MvPolynomial.C (g.coeff μ)) = MvPolynomial.C (g.coeff μ) := by
    simp [projUpperAlgHom]
  rw [hC]
  have hprod : (projUpperAlgHom R m (Finsupp.prod μ fun e a => MvPolynomial.X e ^ a)).IsHomogeneous
      μ.degree := by
    rw [Finsupp.prod, map_prod]
    have hsum : (∑ e ∈ μ.support, μ e) = μ.degree := rfl
    rw [← hsum]
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun e _ => ?_
    rw [map_pow]
    have hX : (projUpperAlgHom R m (MvPolynomial.X e)).IsHomogeneous 1 := by
      simp only [projUpperAlgHom, MvPolynomial.aeval_X]
      split_ifs
      · exact MvPolynomial.isHomogeneous_X R _
      · exact MvPolynomial.isHomogeneous_zero (UpperIdx m) R 1
    simpa using hX.pow (μ e)
  rw [← hdeg]
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ (g.coeff μ)).mul hprod

/-- **Theorem 4.14 (Full Symmetric Matrix Hafnian, `[SH12-E6]`):**
In the full symmetric matrix variable ring `UpperLeIdx (2 * n)` (including diagonal variables
`X(i, i)`), the apolar ideal `Ann(Hf_{2n})` equals `idealWHfFull F n = (X_{ii}) ⊔ map (W_Hf)`
over every `[Field F]`, with the same Hilbert function `(2 * n).choose (2 * t)` and quotient
dimension `2 ^ (2 * n - 1)` (`n ≥ 1`). -/
theorem thm4_14_apolarIdeal_hafnianFullSymmPoly (F : Type*) [Field F] (n : ℕ) :
    apolarIdeal (hafnianFullSymmPoly F n) = idealWHfFull F n ∧
    (∀ t : ℕ, hilbertFunc F (hafnianFullSymmPoly F n) t = (2 * n).choose (2 * t)) ∧
    (1 ≤ n →
      Module.finrank F (MvPolynomial (UpperLeIdx (2 * n)) F ⧸
        apolarIdeal (hafnianFullSymmPoly F n)) = 2 ^ (2 * n - 1)) := by
  let ι := MvPolynomial.rename (R := F) (upperToLeEmb (2 * n))
  have hdiag_le : idealSymmDiag F n ≤ apolarIdeal (hafnianFullSymmPoly F n) := by
    rw [idealSymmDiag, Ideal.span_le]
    rintro g ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_apolarIdeal, hafnianFullSymmPoly]
    ext γ
    rw [MvPolynomial.X, coeff_contract_monomial, one_mul, coeff_zero']
    apply MvPolynomial.coeff_rename_eq_zero
    intro δ hδ; exfalso
    have hpos : 0 < (Finsupp.mapDomain (upperToLeEmb (2 * n)) δ) ⟨(i, i), le_rfl⟩ := by
      rw [hδ, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    have hnr : (⟨(i, i), le_rfl⟩ : UpperLeIdx (2 * n)) ∉ Set.range (upperToLeEmb (2 * n)) := by
      rintro ⟨e, he⟩
      have hlt : (upperToLeEmb (2 * n) e).1.1 < (upperToLeEmb (2 * n) e).1.2 := e.2
      rw [he] at hlt
      exact lt_irrefl i hlt
    rw [Finsupp.mapDomain_of_notMem_range δ _ hnr] at hpos
    omega
  have hideal : apolarIdeal (hafnianFullSymmPoly F n) = idealWHfFull F n := by
    apply le_antisymm
    · intro g hg
      have hsub := sub_rename_projUpper_mem_idealSymmDiag F n g
      have hren_ann : ι (projUpperAlgHom F (2 * n) g) ∈ apolarIdeal (hafnianFullSymmPoly F n) := by
        rw [show ι (projUpperAlgHom F (2 * n) g) =
          g - (g - ι (projUpperAlgHom F (2 * n) g)) by abel]
        exact (apolarIdeal _).sub_mem hg (hdiag_le hsub)
      have hproj_ann : projUpperAlgHom F (2 * n) g ∈ apolarIdeal (hafnianPoly F n) := by
        rw [mem_apolarIdeal] at hren_ann ⊢
        rw [hafnianFullSymmPoly, contract_rename_inj (upperToLeEmb (2 * n)).injective] at hren_ann
        exact MvPolynomial.rename_injective _ (upperToLeEmb (2 * n)).injective
          (hren_ann.trans (map_zero _).symm)
      rw [thm4_14_apolarIdeal_hafnianPoly] at hproj_ann
      rw [show g = (g - ι (projUpperAlgHom F (2 * n) g)) + ι (projUpperAlgHom F (2 * n) g) by abel]
      exact (idealWHfFull F n).add_mem (Ideal.mem_sup_left hsub)
        (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hproj_ann))
    · refine sup_le hdiag_le ?_
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mem_apolarIdeal,
        hafnianFullSymmPoly, contract_rename_inj (upperToLeEmb (2 * n)).injective,
        mem_apolarIdeal.mp (idealWHf_le_apolarIdeal_hafnianPoly F n hp), map_zero]
  have hhf : ∀ t : ℕ, hilbertFunc F (hafnianFullSymmPoly F n) t = (2 * n).choose (2 * t) := by
    intro t
    rw [hilbertFunc_eq_finrank_contractSpace, ← hilbertFunc_hafnianPoly F n t,
      hilbertFunc_eq_finrank_contractSpace]
    have hcs : contractSpace F t (hafnianFullSymmPoly F n) =
        Submodule.map ι.toLinearMap (contractSpace F t (hafnianPoly F n)) := by
      apply le_antisymm
      · rintro _ ⟨⟨g, hg⟩, rfl⟩
        change contract g (hafnianFullSymmPoly F n) ∈ _
        have hsub := sub_rename_projUpper_mem_idealSymmDiag F n g
        have h1 : contract (g - ι (projUpperAlgHom F (2 * n) g)) (hafnianFullSymmPoly F n) = 0 :=
          mem_apolarIdeal.mp (hdiag_le hsub)
        have h2 : contract g (hafnianFullSymmPoly F n) =
            ι (contract (projUpperAlgHom F (2 * n) g) (hafnianPoly F n)) := by
          calc contract g (hafnianFullSymmPoly F n)
              = contract ((g - ι (projUpperAlgHom F (2 * n) g)) + ι (projUpperAlgHom F (2 * n) g))
                  (hafnianFullSymmPoly F n) := by congr 1; abel
            _ = contract (g - ι (projUpperAlgHom F (2 * n) g)) (hafnianFullSymmPoly F n) +
                  contract (ι (projUpperAlgHom F (2 * n) g)) (hafnianFullSymmPoly F n) :=
                contract_add_left _ _ _
            _ = ι (contract (projUpperAlgHom F (2 * n) g) (hafnianPoly F n)) := by
                rw [h1, zero_add, hafnianFullSymmPoly]
                exact contract_rename_inj (upperToLeEmb (2 * n)).injective _ _
        rw [h2]
        refine Submodule.mem_map_of_mem ?_
        rw [mem_contractSpace_iff]
        exact ⟨projUpperAlgHom F (2 * n) g,
          projUpperAlgHom_isHomogeneous F (2 * n) t ((MvPolynomial.mem_homogeneousSubmodule t g).mp hg),
          rfl⟩
      · rintro _ ⟨q, hq, rfl⟩
        rcases mem_contractSpace_iff.mp hq with ⟨p, hp, rfl⟩
        rw [mem_contractSpace_iff]
        refine ⟨ι p, isHomogeneous_rename _ hp, ?_⟩
        dsimp only [ι]
        rw [hafnianFullSymmPoly, contract_rename_inj (upperToLeEmb (2 * n)).injective]
        rfl
    rw [hcs]
    exact (Submodule.equivMapOfInjective ι.toLinearMap
      (MvPolynomial.rename_injective _ (upperToLeEmb (2 * n)).injective)
      (contractSpace F t (hafnianPoly F n))).finrank_eq.symm
  refine ⟨hideal, hhf, fun hn => ?_⟩
  rw [(finrank_quotient_apolarIdeal F (hafnianFullSymmPoly_isHomogeneous F n)).2]
  simp_rw [hhf]
  exact sum_choose_even_eq_pow hn

/-- **Lemma 4.6 (Degree-2 Annihilator Subspaces `W_Pf`, `W_Hf` & Exact Dimension):**
Over every `[Field F]`, `spaceWPf F n` equals the ambient image of `annHomog F 2 (pfaffianPoly F n)`
and `spaceWHf F n` equals the ambient image of `annHomog F 2 (hafnianPoly F n)`, each of exact
dimension `((2 * n).choose 2 + 1).choose 2 - (2 * n).choose 4`. -/
theorem lem4_6_spaceWPf_WHf_dim (F : Type*) [Field F] (n : ℕ) :
    spaceWPf F n = Submodule.map (MvPolynomial.homogeneousSubmodule (UpperIdx (2 * n)) F 2).subtype
      (annHomog F 2 (pfaffianPoly F n)) ∧
    spaceWHf F n = Submodule.map (MvPolynomial.homogeneousSubmodule (UpperIdx (2 * n)) F 2).subtype
      (annHomog F 2 (hafnianPoly F n)) ∧
    Module.finrank F (spaceWPf F n) + (2 * n).choose 4 = ((2 * n).choose 2 + 1).choose 2 ∧
    Module.finrank F (spaceWHf F n) + (2 * n).choose 4 = ((2 * n).choose 2 + 1).choose 2 := by
  have hXhom : ∀ e₁ e₂ : UpperIdx (2 * n),
      (MvPolynomial.X e₁ * MvPolynomial.X e₂ : MvPolynomial (UpperIdx (2 * n)) F).IsHomogeneous 2 :=
    fun e₁ e₂ => by simpa using (MvPolynomial.isHomogeneous_X F e₁).mul (MvPolynomial.isHomogeneous_X F e₂)
  have hSP : ∀ g ∈ pfaff4GenSet F n ∪ pfaffUnaccGenSet F n, g.IsHomogeneous 2 := by
    rintro g (⟨a, b, c, d, hab, hbc, hcd, rfl | rfl⟩ | ⟨e₁, e₂, _, rfl⟩)
    · exact (hXhom _ _).add (hXhom _ _)
    · exact (hXhom _ _).sub (hXhom _ _)
    · exact hXhom e₁ e₂
  have hSH : ∀ g ∈ haf4GenSet F n ∪ pfaffUnaccGenSet F n, g.IsHomogeneous 2 := by
    rintro g (⟨a, b, c, d, hab, hbc, hcd, rfl | rfl⟩ | ⟨e₁, e₂, _, rfl⟩)
    · exact (hXhom _ _).sub (hXhom _ _)
    · exact (hXhom _ _).sub (hXhom _ _)
    · exact hXhom e₁ e₂
  have hPf_eq : spaceWPf F n =
      Submodule.map (MvPolynomial.homogeneousSubmodule (UpperIdx (2 * n)) F 2).subtype
        (annHomog F 2 (pfaffianPoly F n)) := by
    apply le_antisymm
    · rw [spaceWPf, Submodule.span_le]
      intro g hg
      refine ⟨⟨g, (MvPolynomial.mem_homogeneousSubmodule 2 g).mpr (hSP g hg)⟩, ?_, rfl⟩
      exact mem_apolarIdeal.mp (idealWPf_le_apolarIdeal_pfaffianPoly F n (Ideal.subset_span hg))
    · rintro _ ⟨⟨h, hh_hom⟩, hh_ann, rfl⟩
      have hann : h ∈ apolarIdeal (pfaffianPoly F n) := mem_apolarIdeal.mpr hh_ann
      rw [thm4_11_apolarIdeal_pfaffianPoly] at hann
      exact mem_span_of_mem_ideal_span_homogeneous hSP
        ((MvPolynomial.mem_homogeneousSubmodule 2 h).mp hh_hom) hann
  have hHf_eq : spaceWHf F n =
      Submodule.map (MvPolynomial.homogeneousSubmodule (UpperIdx (2 * n)) F 2).subtype
        (annHomog F 2 (hafnianPoly F n)) := by
    apply le_antisymm
    · rw [spaceWHf, Submodule.span_le]
      intro g hg
      refine ⟨⟨g, (MvPolynomial.mem_homogeneousSubmodule 2 g).mpr (hSH g hg)⟩, ?_, rfl⟩
      exact mem_apolarIdeal.mp (idealWHf_le_apolarIdeal_hafnianPoly F n (Ideal.subset_span hg))
    · rintro _ ⟨⟨h, hh_hom⟩, hh_ann, rfl⟩
      have hann : h ∈ apolarIdeal (hafnianPoly F n) := mem_apolarIdeal.mpr hh_ann
      rw [thm4_14_apolarIdeal_hafnianPoly] at hann
      exact mem_span_of_mem_ideal_span_homogeneous hSH
        ((MvPolynomial.mem_homogeneousSubmodule 2 h).mp hh_hom) hann
  have hdimP := finrank_annHomog_add_hilbertFunc F (pfaffianPoly F n) 2
  rw [← Submodule.finrank_map_subtype_eq _ (annHomog F 2 (pfaffianPoly F n)),
    ← hPf_eq, hilbertFunc_pfaffianPoly, card_degreeMonomials_two, card_upperIdx] at hdimP
  have hdimH := finrank_annHomog_add_hilbertFunc F (hafnianPoly F n) 2
  rw [← Submodule.finrank_map_subtype_eq _ (annHomog F 2 (hafnianPoly F n)),
    ← hHf_eq, hilbertFunc_hafnianPoly, card_degreeMonomials_two, card_upperIdx] at hdimH
  exact ⟨hPf_eq, hHf_eq, hdimP, hdimH⟩

/-- **Erratum `[SH12-E4]` Exact Single-Edge Contraction Witness (No Spurious Summation Term):**
Contracting `pfaffianPoly R n` (`1 ≤ n`) by the single edge `X (0, 1)` equals the exact
`(2n - 2)`-Pfaffian minor on `Finset.univ \ {0, 1}` with sign `+1` and no spurious `∑_{i=3}^{2n}`
terms. -/
theorem erratum_E4_single_edge_contraction (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    let e01 : UpperIdx (2 * n) := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    let I : Finset (Fin (2 * n)) := Finset.univ \ {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hI : I.card = 2 * (n - 1) := by
      have hne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨1, by omega⟩ := by intro h; simp at h
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hne]; omega
    contract (MvPolynomial.X e01) (pfaffianPoly R n) = pfaffianMinor R hI := by
  classical
  intro e01 I hI
  let ι := I.orderEmbOfFin hI
  let emb := embedUpperIdx ι
  have hι_val : ∀ x : Fin (2 * (n - 1)), (ι x).1 = x.1 + 2 := by
    let fFun : Fin (2 * (n - 1)) → Fin (2 * n) := fun x => ⟨x.1 + 2, by omega⟩
    have hf_eq : fFun = ι :=
      Finset.orderEmbOfFin_unique (s := I) hI
        (fun x => by
          simp only [I, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or]
          exact ⟨fun h => by have := congrArg Fin.val h; simp only [fFun] at this; omega,
                 fun h => by have := congrArg Fin.val h; simp only [fFun] at this; omega⟩)
        (fun _ _ hab => Nat.add_lt_add_right hab 2)
    intro x
    have := congrArg Fin.val (congrFun hf_eq x)
    simpa [fFun] using this.symm
  -- Identity matching decomposition: `matchingFinsupp 1 = single e01 1 + mapDomain emb (matchingFinsupp 1)`
  have hone_fs : matchingFinsupp (1 : Equiv.Perm (Fin (2 * n))) =
      Finsupp.single e01 1 +
        Finsupp.mapDomain emb (matchingFinsupp (1 : Equiv.Perm (Fin (2 * (n - 1))))) := by
    have hset : matchingEdgeSet (1 : Equiv.Perm (Fin (2 * n))) =
        insert e01 ((matchingEdgeSet (1 : Equiv.Perm (Fin (2 * (n - 1))))).image emb) := by
      ext e
      simp only [matchingEdgeSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      have h1lt : ∀ m (j : Fin m), (1 : Equiv.Perm (Fin (2 * m))) (evenFin j) <
          (1 : Equiv.Perm (Fin (2 * m))) (oddFin j) := fun _ j => by simp [evenFin, oddFin]
      constructor
      · rintro ⟨i, rfl⟩
        rw [matchingEdge_of_lt (h1lt n i)]
        by_cases hi : i.1 = 0
        · left
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [evenFin, oddFin, hi, e01]
        · right
          let i' : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
          refine ⟨matchingEdge 1 i', ⟨i', rfl⟩, ?_⟩
          rw [matchingEdge_of_lt (h1lt (n - 1) i')]
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
          · change (ι (evenFin i')).1 = _; rw [hι_val]; simp [evenFin, i']; omega
          · change (ι (oddFin i')).1 = _; rw [hι_val]; simp [oddFin, i']; omega
      · rintro (rfl | ⟨e', ⟨i', rfl⟩, rfl⟩)
        · let z : Fin n := ⟨0, by omega⟩
          refine ⟨z, ?_⟩
          rw [matchingEdge_of_lt (h1lt n z)]
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [evenFin, oddFin, z, e01]
        · let i : Fin n := ⟨i'.1 + 1, by omega⟩
          refine ⟨i, ?_⟩
          rw [matchingEdge_of_lt (h1lt n i), matchingEdge_of_lt (h1lt (n - 1) i')]
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
          · change (evenFin i).1 = (ι (evenFin i')).1; rw [hι_val]; simp [evenFin, i]; omega
          · change (oddFin i).1 = (ι (oddFin i')).1; rw [hι_val]; simp [oddFin, i]; omega
    ext e
    rw [Finsupp.add_apply]
    have hle1 := matchingFinsupp_apply_le_one (1 : Equiv.Perm (Fin (2 * n))) e
    have hmd_supp : (Finsupp.mapDomain emb
        (matchingFinsupp (1 : Equiv.Perm (Fin (2 * (n - 1)))))).support =
        (matchingEdgeSet (1 : Equiv.Perm (Fin (2 * (n - 1))))).image emb := by
      rw [support_mapDomain_of_injective emb.injective, support_matchingFinsupp]
    have he01_not_md : e01 ∉ (matchingEdgeSet (1 : Equiv.Perm (Fin (2 * (n - 1))))).image emb := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨e', _, he'⟩
      have h0 : (ι e'.1.1).1 = 0 := congrArg (fun x : UpperIdx (2 * n) => x.1.1.1) he'
      rw [hι_val] at h0; omega
    by_cases h0 : e = e01
    · subst h0
      have hm1 : e01 ∈ (matchingFinsupp (1 : Equiv.Perm (Fin (2 * n)))).support := by
        rw [support_matchingFinsupp, hset]; exact Finset.mem_insert_self _ _
      have h0md : Finsupp.mapDomain emb (matchingFinsupp (1 : Equiv.Perm (Fin (2 * (n - 1))))) e01 = 0 :=
        Finsupp.notMem_support_iff.mp (hmd_supp ▸ he01_not_md)
      have hp := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm1)
      rw [Finsupp.single_eq_same, h0md]; omega
    · rw [Finsupp.single_eq_of_ne h0, zero_add]
      have hmd_le : Finsupp.mapDomain emb (matchingFinsupp (1 : Equiv.Perm (Fin (2 * (n - 1))))) e ≤ 1 := by
        by_cases hr : e ∈ Set.range emb
        · rcases hr with ⟨e', rfl⟩
          rw [Finsupp.mapDomain_apply_of_injective emb.injective]
          exact matchingFinsupp_apply_le_one 1 e'
        · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]; omega
      by_cases hm : e ∈ (Finsupp.mapDomain emb
          (matchingFinsupp (1 : Equiv.Perm (Fin (2 * (n - 1)))))).support
      · have hm1 : e ∈ (matchingFinsupp (1 : Equiv.Perm (Fin (2 * n)))).support := by
          rw [support_matchingFinsupp, hset, ← hmd_supp]; exact Finset.mem_insert_of_mem hm
        have p1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm1)
        have p2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
        omega
      · have hm1 : e ∉ (matchingFinsupp (1 : Equiv.Perm (Fin (2 * n)))).support := by
          rw [support_matchingFinsupp, hset, ← hmd_supp, Finset.mem_insert]
          exact not_or.mpr ⟨h0, hm⟩
        rw [Finsupp.notMem_support_iff.mp hm1, Finsupp.notMem_support_iff.mp hm]
  have hacc : IsPfaffAcceptableMono (Finsupp.single e01 (1 : ℕ)) := by
    refine ⟨fun e => ?_, fun e₁ h1 e₂ h2 h12 => ?_⟩
    · by_cases he : e = e01
      · subst he; rw [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne he]; omega
    · have h1' : e₁ = e01 := by
        by_contra hne; rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at h1; exact h1 rfl
      have h2' : e₂ = e01 := by
        by_contra hne; rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at h2; exact h2 rfl
      exact absurd (h1'.trans h2'.symm) h12
  have hdeg : (Finsupp.single e01 (1 : ℕ)).degree = 1 := finsupp_degree_single e01 1
  obtain ⟨hI', ε, hpf, _⟩ := contract_monomial_acceptable_pfaff_haf R hacc hdeg
  have hsupp_e01 : (Finsupp.single e01 (1 : ℕ)).support = {e01} := by
    ext e
    rw [Finsupp.mem_support_iff, Finset.mem_singleton]
    by_cases he : e = e01
    · subst he; simp
    · simp [he, Finsupp.single_eq_of_ne he]
  have hI_eq : (edgeMonoVertices (Finsupp.single e01 (1 : ℕ)))ᶜ = I := by
    ext v
    simp only [I, edgeMonoVertices, hsupp_e01, Finset.image_singleton, Finset.mem_compl,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, true_and, e01]
  have hpf' : contract (MvPolynomial.X e01) (pfaffianPoly R n) = (ε : R) • pfaffianMinor R hI := by
    rw [MvPolynomial.X, hpf, pfaffianMinor_congr hI' hI hI_eq]
  have hεR : (ε : R) = 1 := by
    let γ := Finsupp.mapDomain emb (matchingFinsupp (1 : Equiv.Perm (Fin (2 * (n - 1)))))
    have hc := congrArg (fun p : MvPolynomial (UpperIdx (2 * n)) R => p.coeff γ) hpf'
    rw [MvPolynomial.X, coeff_contract_monomial, one_mul, ← hone_fs,
      coeff_pfaffianPoly_matching (one_mem_canonicalMatchings n),
      map_one, Units.val_one, Int.cast_one,
      MvPolynomial.coeff_smul, smul_eq_mul, pfaffianMinor,
      MvPolynomial.coeff_rename_mapDomain _ emb.injective,
      coeff_pfaffianPoly_matching (one_mem_canonicalMatchings (n - 1)),
      map_one, Units.val_one, Int.cast_one, mul_one] at hc
    exact hc.symm
  rw [hpf', hεR, one_smul]

/-- **Erratum `[SH12-E4]` Colliding Edge-Choice Refutation (`n = 3`):**
For `M₁ = {(0,1), (2,3), (4,5)}` and `M₂ = {(0,4), (1,2), (3,5)}` on `Fin 6`, choosing
`e₁ = (0, 1) ∈ M₁` and `e₂ = (1, 2) ∈ M₂` collides at vertex `1` (`¬ EdgeDisjoint e₁ e₂`), whereas
`e₁ = (0, 1)` and `e₂ = (3, 5)` are vertex-disjoint and extend to the bridging matching
`{(0, 1), (2, 4), (3, 5)}`. -/
theorem erratum_E4_L1203_colliding_choice_refuted :
    let e01 : UpperIdx 6 := ⟨(0, 1), by decide⟩
    let e12 : UpperIdx 6 := ⟨(1, 2), by decide⟩
    let e35 : UpperIdx 6 := ⟨(3, 5), by decide⟩
    let e24 : UpperIdx 6 := ⟨(2, 4), by decide⟩
    ¬ EdgeDisjoint e01 e12 ∧ EdgeDisjoint e01 e35 ∧
      EdgeDisjoint e01 e24 ∧ EdgeDisjoint e35 e24 := by
  decide

/-- **Erratum `[SH12-E4]` Constructive Disjoint-Edge Bridge (`n ≥ 3`):**
For every `n ≥ 3` and any two canonical matchings `σ₁, σ₂ ∈ canonicalMatchings n`, there exist
vertex-disjoint edges `e₁ ∈ matchingEdgeSet σ₁` and `e₂ ∈ matchingEdgeSet σ₂`, together with a
bridging canonical matching `β ∈ canonicalMatchings n` containing both `e₁` and `e₂`. -/
theorem erratum_E4_constructive_disjoint_edge_bridge {n : ℕ} (hn : 3 ≤ n)
    {σ₁ σ₂ : Equiv.Perm (Fin (2 * n))}
    (_h1 : σ₁ ∈ canonicalMatchings n) (_h2 : σ₂ ∈ canonicalMatchings n) :
    ∃ (e₁ e₂ : UpperIdx (2 * n)) (β : Equiv.Perm (Fin (2 * n))),
      e₁ ∈ matchingEdgeSet σ₁ ∧ e₂ ∈ matchingEdgeSet σ₂ ∧ EdgeDisjoint e₁ e₂ ∧
      β ∈ canonicalMatchings n ∧ e₁ ∈ matchingEdgeSet β ∧ e₂ ∈ matchingEdgeSet β := by
  classical
  let e₁ : UpperIdx (2 * n) := matchingEdge σ₁ ⟨0, by omega⟩
  have he1 : e₁ ∈ matchingEdgeSet σ₁ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- At most 2 edges of `matchingEdgeSet σ₂` touch `{e₁.1.1, e₁.1.2}`: pick one of the remaining `≥ 1`.
  let hit : Finset (Fin n) := Finset.univ.filter fun j =>
    (matchingEdge σ₂ j).1.1 = e₁.1.1 ∨ (matchingEdge σ₂ j).1.2 = e₁.1.1 ∨
    (matchingEdge σ₂ j).1.1 = e₁.1.2 ∨ (matchingEdge σ₂ j).1.2 = e₁.1.2
  have hhit_le : hit.card ≤ 2 := by
    let hit1 := Finset.univ.filter fun j : Fin n =>
      (matchingEdge σ₂ j).1.1 = e₁.1.1 ∨ (matchingEdge σ₂ j).1.2 = e₁.1.1
    let hit2 := Finset.univ.filter fun j : Fin n =>
      (matchingEdge σ₂ j).1.1 = e₁.1.2 ∨ (matchingEdge σ₂ j).1.2 = e₁.1.2
    have hsub : hit ⊆ hit1 ∪ hit2 := by
      intro j hj; simp only [hit, hit1, hit2, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hj ⊢; tauto
    have hc1 : hit1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      by_contra hab
      have hd := matchingEdge_disjoint σ₂ hab
      simp only [hit1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases ha with h | h <;> rcases hb with h' | h'
      · exact hd.1 (h.trans h'.symm)
      · exact hd.2.1 (h.trans h'.symm)
      · exact hd.2.2.1 (h.trans h'.symm)
      · exact hd.2.2.2 (h.trans h'.symm)
    have hc2 : hit2.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      by_contra hab
      have hd := matchingEdge_disjoint σ₂ hab
      simp only [hit2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases ha with h | h <;> rcases hb with h' | h'
      · exact hd.1 (h.trans h'.symm)
      · exact hd.2.1 (h.trans h'.symm)
      · exact hd.2.2.1 (h.trans h'.symm)
      · exact hd.2.2.2 (h.trans h'.symm)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hne : (Finset.univ \ hit).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ hit := Finset.sdiff_eq_empty_iff_subset.mp he
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at this; omega
  obtain ⟨j₀, hj₀⟩ := hne
  let e₂ : UpperIdx (2 * n) := matchingEdge σ₂ j₀
  have he2 : e₂ ∈ matchingEdgeSet σ₂ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hdisj : EdgeDisjoint e₁ e₂ := by
    have hnot : j₀ ∉ hit := (Finset.mem_sdiff.mp hj₀).2
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    exact ⟨Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2.1, Ne.symm hnot.2.2.2⟩
  -- Complete `{e₁, e₂}` by pairing the remaining `2n - 4` vertices consecutively via `orderEmbOfFin`.
  let V4 : Finset (Fin (2 * n)) := {e₁.1.1, e₁.1.2, e₂.1.1, e₂.1.2}
  have hV4_card : V4.card = 4 := by
    have h1 : e₁.1.1 ∉ ({e₁.1.2, e₂.1.1, e₂.1.2} : Finset (Fin (2 * n))) := by
      simp [ne_of_lt e₁.2, hdisj.1, hdisj.2.1]
    have h2 : e₁.1.2 ∉ ({e₂.1.1, e₂.1.2} : Finset (Fin (2 * n))) := by
      simp [hdisj.2.2.1, hdisj.2.2.2]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_pair (ne_of_lt e₂.2)]
  let Rset : Finset (Fin (2 * n)) := V4ᶜ
  have hR_card : Rset.card = 2 * (n - 2) := by
    rw [Finset.card_compl, Fintype.card_fin, hV4_card]; omega
  let embR := embedUpperIdx (Rset.orderEmbOfFin hR_card)
  let M_rest := (matchingEdgeSet (1 : Equiv.Perm (Fin (2 * (n - 2))))).image embR
  let M : Finset (UpperIdx (2 * n)) := insert e₁ (insert e₂ M_rest)
  have he12 : e₁ ≠ e₂ := fun h => hdisj.1 (congrArg (fun e => e.1.1) h)
  have hdisj_rest : ∀ g ∈ M_rest, EdgeDisjoint e₁ g ∧ EdgeDisjoint e₂ g := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨u, _, rfl⟩
    have hm1 : (Rset.orderEmbOfFin hR_card u.1.1) ∉ V4 :=
      Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Rset hR_card _)
    have hm2 : (Rset.orderEmbOfFin hR_card u.1.2) ∉ V4 :=
      Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Rset hR_card _)
    simp only [V4, Finset.mem_insert, Finset.mem_singleton, not_or] at hm1 hm2
    exact ⟨⟨Ne.symm hm1.1, Ne.symm hm2.1, Ne.symm hm1.2.1, Ne.symm hm2.2.1⟩,
      ⟨Ne.symm hm1.2.2.1, Ne.symm hm2.2.2.1, Ne.symm hm1.2.2.2, Ne.symm hm2.2.2.2⟩⟩
  have hM_card : M.card = n := by
    have h1nr : e₁ ∉ M_rest := fun h => (hdisj_rest e₁ h).1.1 rfl
    have h2nr : e₂ ∉ M_rest := fun h => (hdisj_rest e₂ h).2.1 rfl
    have hrc : M_rest.card = n - 2 := by
      rw [Finset.card_image_of_injective _ embR.injective, matchingEdgeSet,
        Finset.card_image_of_injective _ (matchingEdge_injective 1), Finset.card_univ,
        Fintype.card_fin]
    rw [Finset.card_insert_of_notMem (by simp [he12, h1nr]), Finset.card_insert_of_notMem h2nr, hrc]
    omega
  have hM_disj : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → EdgeDisjoint x y := by
    intro x hx y hy hxy
    simp only [M, Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · exact absurd rfl hxy
    · exact hdisj
    · exact (hdisj_rest y hy).1
    · exact ⟨hdisj.1.symm, hdisj.2.2.1.symm, hdisj.2.1.symm, hdisj.2.2.2.symm⟩
    · exact absurd rfl hxy
    · exact (hdisj_rest y hy).2
    · have h := (hdisj_rest x hx).1
      exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
    · have h := (hdisj_rest x hx).2
      exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
    · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩
      have hd := matchingEdge_disjoint (1 : Equiv.Perm (Fin (2 * (n - 2))))
        (fun h : a = b => hxy (h ▸ rfl))
      let ι := Rset.orderEmbOfFin hR_card
      exact ⟨fun h => hd.1 (ι.injective h), fun h => hd.2.1 (ι.injective h),
        fun h => hd.2.2.1 (ι.injective h), fun h => hd.2.2.2 (ι.injective h)⟩
  obtain ⟨β, hβ_can, hβ_set⟩ := exists_canonicalMatching_of_disjoint_edges hM_card hM_disj
  refine ⟨e₁, e₂, β, he1, he2, hdisj, hβ_can, ?_, ?_⟩
  · rw [hβ_set]; exact Finset.mem_insert_self _ _
  · rw [hβ_set]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- **Refutation of the Printed Corollary 4.12 Inequality (`n ≥ 2`):**
The printed inequality `2 ^ (2 * n - 2) ≤ 2 ^ (n - 1)` fails for every `n ≥ 2` because
`n - 1 < 2 * n - 2`, confirming why Corollary 4.12 is excluded from this formalization. -/
theorem erratum_Cor4_12_false_bound_refuted {n : ℕ} (hn : 2 ≤ n) :
    ¬ (2 ^ (2 * n - 2) ≤ 2 ^ (n - 1)) := by
  intro hle
  have hlt : 2 ^ (n - 1) < 2 ^ (2 * n - 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

end PNP.Shafiei12ApolarPfaffHaf
