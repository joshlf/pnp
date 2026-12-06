/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.BrandenHuhLorentzianCore
import PNP.AHKChowRingAndBrandenIngletonCore

/-!
# Valuated Matroids, Tropical Plücker Relations, Dressians, & Polytropes

This module formalizes the foundational theory of **valuated matroids**, **tropical Grassmannians
and Dressians**, and **polytropes** following:

- Andreas W. M. Dress and Walter Wenzel (1992), *"Valuated matroids"*, *Advances in Mathematics*
  93(2):214–250 (`doi:10.1016/0001-8708(92)90028-J`),
- David Speyer and Bernd Sturmfels (2004), *"The tropical Grassmannian"*, *Advances in Geometry*
  4(3):389–411 (`doi:10.1515/ADVG.2004.023`),
- Michael Joswig and Katja Kulas (2010), *"Tropical and ordinary convexity combined"*, *Advances in
  Geometry* 10(2):333–352 (`doi:10.1515/advgeom.2010.012`).

## Main Results

1. **Valuated Matroids & Symmetric Exchange (`Section 1`):**
   - Defines `ValuatedMatroid n Γ` over any totally ordered abelian group `Γ` via the Dress–Wenzel
     symmetric exchange axiom, proves equivalence with the explicit maximum form
     `ω(X) + ω(Y) ≤ sup_{j ∈ Y \ X} (ω(X - i + j) + ω(Y - j + i))` (`symmExchange_iff_le_sup`),
     and proves that every valuated matroid's finite support is a `FinMatroid` (`toFinMatroid`).
   - Proves Brualdi's symmetric basis exchange theorem (`finMatroid_symm_exchange`) unconditionally
     for every `FinMatroid`, yielding the canonical trivial-valuation embedding
     `FinMatroid.toTrivialValuatedMatroid`, linear weight tilting (`ValuatedMatroid.tilt`), and
     valuated matroid duality (`ValuatedMatroid.dual`).
2. **Greedy Basis-Maximality & Matroid Subdivisions (`Section 2`):**
   - Proves Dress–Wenzel Theorem 3.1 (`locallyOptimal_iff_globallyOptimal` and
     `weighted_locallyOptimal_iff_globallyOptimal`): pairwise-exchange local optimality is
     equivalent to global maximality.
   - Proves that for every weight vector `p : Fin n → Γ`, the maximizer family `argmaxBases M p`
     is itself a `FinMatroid` (`argmaxBases_isFinMatroid`), establishing that every cell of the
     regular subdivision induced by a valuated matroid is a matroid polytope.
3. **Three-Term Tropical Plücker Relations & Local-to-Global Exchange (`Section 3`):**
   - Proves that every `ValuatedMatroid` satisfies all 3-term tropical Plücker relations
     (`ValuatedMatroid.satisfiesTropPlucker3`), establishes exact equivalence at rank `2`
     (`rank2_symmExchange_iff_tropPlucker3`), and proves Dress–Wenzel Theorem 5.2 on uniform
     support (`uniform_tropPlucker3_implies_symmExchange`): 3-term tropical Plücker relations imply
     the full symmetric exchange axiom at arbitrary rank `r`.
4. **Dressian vs. Tropical Grassmannian Separations (`Section 4`):**
   - Proves `fano_in_dressian` (`ω_{F_7} ∈ Dr(3, 7)`), `fano_not_matrix_representable_char_ne_two`,
     and `fano_not_in_tropGrassmannian_char_ne_two` (`Dr(3, 7) ⊋ Trop_K(Gr(3, 7))` over every
     valuated field `K` with `char K ≠ 2`), while honestly proving `fano_representable_over_zmod2`
     (`F_7` IS realizable over `GF(2)`).
   - Proves the characteristic-free separation `Dr(4, 8) ⊋ Trop_K(Gr(4, 8))` over **every**
     valuated field `K` of any characteristic (`vamos_in_dressian`,
     `vamos_not_in_tropGrassmannian_any_field`) via the Vámos matroid `V_8` and Ingleton's
     inequality.
5. **Polytropes (`Section 5`) & Choice-Free `decide` Witnesses (`Section 6`):**
   - Proves `potentialPolytope_isPolytrope`: weighted-digraph potential polytopes are
     simultaneously max-plus tropically convex and ordinarily convex (`Joswig–Kulas '10`).
   - Provides choice-free `decide` witnesses for a nontrivial (non-constant) rank-2 valuated
     matroid on `U_{2,4}`, a Plücker violation witness on `U_{2,4}`, the `GF(2)` representation of
     `F_7`, and uniform 3-subset independence of `V_8`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.DressWenzel92ValuatedMatroidCore

open scoped BigOperators
open PNP.BrandenHuhLorentzianCore
open PNP.AHKChowRingAndBrandenIngletonCore

/-! ## Section 1: Valuated Matroids, Symmetric Exchange, & Brualdi Embedding -/

section ValuatedMatroidCore

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Symmetric exchange axiom for a basis valuation `ω : Finset (Fin n) → WithBot Γ`:
for all finite-valued `X, Y` and `i ∈ X \ Y`, there exists `j ∈ Y \ X` such that
`ω(X) + ω(Y) ≤ ω(X - i + j) + ω(Y - j + i)`. -/
def SatisfiesSymmExchange {n : Nat} (ω : Finset (Fin n) → WithBot Γ) : Prop :=
  ∀ X Y : Finset (Fin n), ω X ≠ ⊥ → ω Y ≠ ⊥ → ∀ i ∈ X, i ∉ Y →
    ∃ j ∈ Y, j ∉ X ∧ ω X + ω Y ≤ ω (insert j (X.erase i)) + ω (insert i (Y.erase j))

/-- Maximum-form symmetric exchange axiom (`ω(X) + ω(Y) ≤ max_{j ∈ Y \ X} (ω(X-i+j) + ω(Y-j+i))`),
matching Dress–Wenzel (1992) equation `(VM)`. -/
def SatisfiesSymmExchangeMax {n : Nat} (ω : Finset (Fin n) → WithBot Γ) : Prop :=
  ∀ X Y : Finset (Fin n), ω X ≠ ⊥ → ω Y ≠ ⊥ → ∀ i ∈ X, i ∉ Y →
    ω X + ω Y ≤ (Y \ X).sup (fun j => ω (insert j (X.erase i)) + ω (insert i (Y.erase j)))

/-- Exact equivalence between existential symmetric exchange and `Finset.sup` maximum-form
symmetric exchange (`symmExchange_iff_le_sup`). -/
theorem symmExchange_iff_le_sup {n : Nat} (ω : Finset (Fin n) → WithBot Γ) :
    SatisfiesSymmExchange ω ↔ SatisfiesSymmExchangeMax ω := by
  constructor
  · intro h X Y hX hY i hiX hiY
    obtain ⟨j, hjY, hjX, hle⟩ := h X Y hX hY i hiX hiY
    have hj : j ∈ Y \ X := Finset.mem_sdiff.mpr ⟨hjY, hjX⟩
    exact hle.trans (Finset.le_sup (f := fun k =>
      ω (insert k (X.erase i)) + ω (insert i (Y.erase k))) hj)
  · intro h X Y hX hY i hiX hiY
    have hsup := h X Y hX hY i hiX hiY
    have hne : (Y \ X).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sup_empty] at hsup
      have hsum : ω X + ω Y ≠ ⊥ := by
        cases hx : ω X with
        | bot => exact (hX hx).elim
        | coe a =>
          cases hy : ω Y with
          | bot => exact (hY hy).elim
          | coe b => simp
      exact hsum (le_bot_iff.mp hsup)
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_mem_eq_sup (Y \ X) hne
      (fun k => ω (insert k (X.erase i)) + ω (insert i (Y.erase k)))
    have hj' := Finset.mem_sdiff.mp hj
    exact ⟨j, hj'.1, hj'.2, hjmax ▸ hsup⟩

/-- A **valuated matroid** (`Dress–Wenzel '92`) of rank `r` on `Fin n` with values in `WithBot Γ`:
a nonempty equicardinal valuation obeying the symmetric exchange axiom. -/
structure ValuatedMatroid (n : Nat) (Γ : Type*)
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] where
  -- Common cardinality `r` of all bases (finite-valued subsets).
  rank : Nat
  -- Basis valuation `ω : 2^{[n]} → Γ ∪ {-∞}`.
  val : Finset (Fin n) → WithBot Γ
  -- Nonemptiness of the effective support `{B | ω B ≠ ⊥}`.
  nonempty : ∃ B : Finset (Fin n), val B ≠ ⊥
  -- Equicardinality: every finite-valued subset has cardinality `rank`.
  homog : ∀ B : Finset (Fin n), val B ≠ ⊥ → B.card = rank
  -- Dress–Wenzel symmetric exchange axiom.
  exchange : SatisfiesSymmExchange val

/-- Finite support (basis family) of a valuated matroid `M`. -/
noncomputable def ValuatedMatroid.support {n : Nat} (M : ValuatedMatroid n Γ) :
    Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Finset (Fin n))).filter (fun B => M.val B ≠ ⊥)

/-- Membership characterization for `ValuatedMatroid.support`. -/
theorem ValuatedMatroid.mem_support {n : Nat} (M : ValuatedMatroid n Γ) (B : Finset (Fin n)) :
    B ∈ M.support ↔ M.val B ≠ ⊥ := by
  classical
  simp [ValuatedMatroid.support]

/-- Auxiliary lemma: if `a + b ≠ ⊥` in `WithBot Γ`, then both `a ≠ ⊥` and `b ≠ ⊥`. -/
theorem withBot_add_ne_bot_iff {a b : WithBot Γ} : a + b ≠ ⊥ ↔ a ≠ ⊥ ∧ b ≠ ⊥ := by
  cases a <;> cases b <;> simp

/-- Every `ValuatedMatroid` has an `M`-convex equicardinal support, hence induces a canonical
`FinMatroid n` (`ValuatedMatroid.toFinMatroid`). -/
noncomputable def ValuatedMatroid.toFinMatroid {n : Nat} (M : ValuatedMatroid n Γ) :
    FinMatroid n where
  rank := M.rank
  bases := M.support
  nonempty := by
    obtain ⟨B, hB⟩ := M.nonempty
    exact ⟨B, (M.mem_support B).mpr hB⟩
  homog := fun B hB => M.homog B ((M.mem_support B).mp hB)
  mconvex := by
    intro X hX Y hY i hiX hiY
    have hXv : M.val X ≠ ⊥ := (M.mem_support X).mp hX
    have hYv : M.val Y ≠ ⊥ := (M.mem_support Y).mp hY
    obtain ⟨j, hjY, hjX, hle⟩ := M.exchange X Y hXv hYv i hiX hiY
    have hne_lhs : M.val X + M.val Y ≠ ⊥ := withBot_add_ne_bot_iff.mpr ⟨hXv, hYv⟩
    have hne_rhs : M.val (insert j (X.erase i)) + M.val (insert i (Y.erase j)) ≠ ⊥ := by
      intro hbot
      rw [hbot] at hle
      exact hne_lhs (le_bot_iff.mp hle)
    have h1 := (withBot_add_ne_bot_iff.mp hne_rhs).1
    exact ⟨j, hjY, hjX, (M.mem_support _).mpr h1⟩

private theorem sdiff_card_eq_of_card_eq {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : A.card = B.card) : (A \ B).card = (B \ A).card := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  omega

private theorem insert_erase_sdiff_card {α : Type*} [DecidableEq α] {X Y : Finset α}
    {i j : α} (hiX : i ∈ X) (hiY : i ∉ Y) (hjY : j ∈ Y) (hjX : j ∉ X) :
    (insert j (X.erase i) \ Y).card + 1 = (X \ Y).card := by
  have hsub : insert j (X.erase i) \ Y = (X \ Y).erase i := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hxi, hxX⟩, hxY⟩
      · exact (hxY hjY).elim
      · exact ⟨hxi, hxX, hxY⟩
    · rintro ⟨hxi, hxX, hxY⟩
      exact ⟨Or.inr ⟨hxi, hxX⟩, hxY⟩
  rw [hsub]
  have hi : i ∈ X \ Y := Finset.mem_sdiff.mpr ⟨hiX, hiY⟩
  exact Finset.card_erase_add_one hi

private theorem sdiff_insert_erase_card {α : Type*} [DecidableEq α] {X Y : Finset α}
    {i j : α} (_hiX : i ∈ X) (hiY : i ∉ Y) (hjY : j ∈ Y) (hjX : j ∉ X) :
    (Y \ insert j (X.erase i)).card + 1 = (Y \ X).card := by
  have hsub : Y \ insert j (X.erase i) = (Y \ X).erase j := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hxY, hnx⟩
      push Not at hnx
      refine ⟨hnx.1, hxY, fun hxX => ?_⟩
      have hne : x ≠ i := fun h => hiY (h ▸ hxY)
      exact hnx.2 hne hxX
    · rintro ⟨hxj, hxY, hxX⟩
      refine ⟨hxY, ?_⟩
      rintro (rfl | ⟨_, hxX'⟩)
      · exact hxj rfl
      · exact hxX hxX'
  rw [hsub]
  have hj : j ∈ Y \ X := Finset.mem_sdiff.mpr ⟨hjY, hjX⟩
  exact Finset.card_erase_add_one hj

private theorem card_insert_erase_eq {α : Type*} [DecidableEq α] {X : Finset α}
    {i j : α} (hiX : i ∈ X) (hjX : j ∉ X) :
    (insert j (X.erase i)).card = X.card := by
  have hj : j ∉ X.erase i := fun h => hjX (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hj, Finset.card_erase_add_one hiX]

private theorem finMatroid_basis_of_indep_card {n : Nat} (M : FinMatroid n)
    {I : Finset (Fin n)} (hI : M.IsIndep I) (hcard : I.card = M.rank) : I ∈ M.bases := by
  obtain ⟨B, hB, hIB⟩ := hI
  have hBcard : B.card = M.rank := M.homog B hB
  have heq : I = B := Finset.eq_of_subset_of_card_le hIB (by omega)
  exact heq ▸ hB

/-- **Matroid Independent-Set Augmentation (`finMatroid_indep_augment`):**
In any `FinMatroid n`, if `I` and `J` are independent sets with `|I| < |J|`, there exists
`e ∈ J \ I` such that `insert e I` is independent. -/
theorem finMatroid_indep_augment {n : Nat} (M : FinMatroid n)
    {I J : Finset (Fin n)} (hI : M.IsIndep I) (hJ : M.IsIndep J) (hlt : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ M.IsIndep (insert e I) := by
  classical
  let P : Nat → Prop := fun k =>
    ∃ B₁ ∈ M.bases, ∃ B₂ ∈ M.bases, I ⊆ B₁ ∧ J ⊆ B₂ ∧ (B₂ \ B₁).card = k
  have hP_ex : ∃ k, P k := by
    obtain ⟨B₁, hB₁, hIB₁⟩ := hI
    obtain ⟨B₂, hB₂, hJB₂⟩ := hJ
    exact ⟨(B₂ \ B₁).card, B₁, hB₁, B₂, hB₂, hIB₁, hJB₂, rfl⟩
  let k₀ := Nat.find hP_ex
  obtain ⟨B₁, hB₁, B₂, hB₂, hIB₁, hJB₂, hk₀⟩ := Nat.find_spec hP_ex
  have hmin : ∀ B₁' ∈ M.bases, ∀ B₂' ∈ M.bases, I ⊆ B₁' → J ⊆ B₂' → k₀ ≤ (B₂' \ B₁').card :=
    fun B₁' hB₁' B₂' hB₂' h1 h2 => Nat.find_min' hP_ex ⟨B₁', hB₁', B₂', hB₂', h1, h2, rfl⟩
  -- First: if `∃ e ∈ (J ∩ B₁) \ I`, then `insert e I ⊆ B₁` is independent.
  by_cases hex : ∃ e ∈ J, e ∈ B₁ ∧ e ∉ I
  · obtain ⟨e, heJ, heB₁, heI⟩ := hex
    exact ⟨e, heJ, heI, B₁, hB₁, Finset.insert_subset_iff.mpr ⟨heB₁, hIB₁⟩⟩
  push Not at hex
  -- Thus `J ∩ B₁ ⊆ I ∩ B₂`? Wait: `J ⊆ B₂`, so `e ∈ J ∩ B₁ → e ∈ I` and `e ∈ B₂`.
  have hJB₁_sub_IB₂ : J ∩ B₁ ⊆ I ∩ B₂ := fun e he => by
    have ⟨heJ, heB₁⟩ := Finset.mem_inter.mp he
    exact Finset.mem_inter.mpr ⟨hex e heJ heB₁, hJB₂ heJ⟩
  -- Second: every `a ∈ B₂ \ B₁` must lie in `J`; otherwise exchange `B₂` toward `B₁`.
  have hB₂sdiff_sub_J : B₂ \ B₁ ⊆ J := by
    intro a ha
    by_contra haJ
    have ⟨haB₂, haB₁⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨b, hbB₁, hbB₂, hB₂'⟩ := M.mconvex B₂ hB₂ B₁ hB₁ a haB₂ haB₁
    have hJB₂' : J ⊆ insert b (B₂.erase a) := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => haJ (h ▸ hx), hJB₂ hx⟩)
    have hlt' : (insert b (B₂.erase a) \ B₁).card + 1 = (B₂ \ B₁).card :=
      insert_erase_sdiff_card haB₂ haB₁ hbB₁ hbB₂
    have hle := hmin B₁ hB₁ _ hB₂' hIB₁ hJB₂'
    omega
  -- Third: every `a ∈ B₁ \ B₂` must lie in `I`; otherwise exchange `B₁` toward `B₂`.
  have hB₁sdiff_sub_I : B₁ \ B₂ ⊆ I := by
    intro a ha
    by_contra haI
    have ⟨haB₁, haB₂⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨b, hbB₂, hbB₁, hB₁'⟩ := M.mconvex B₁ hB₁ B₂ hB₂ a haB₁ haB₂
    have hIB₁' : I ⊆ insert b (B₁.erase a) := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => haI (h ▸ hx), hIB₁ hx⟩)
    have hlt' : (B₂ \ insert b (B₁.erase a)).card + 1 = (B₂ \ B₁).card :=
      sdiff_insert_erase_card haB₁ haB₂ hbB₂ hbB₁
    have hle := hmin _ hB₁' B₂ hB₂ hIB₁' hJB₂
    omega
  -- Now compare cardinalities: `|J| = |J ∩ B₁| + |J \ B₁| ≤ |I ∩ B₂| + |B₂ \ B₁| = |I|`.
  have hJsdiff : J \ B₁ = B₂ \ B₁ := by
    ext x
    simp only [Finset.mem_sdiff]
    exact ⟨fun ⟨hxJ, hxB₁⟩ => ⟨hJB₂ hxJ, hxB₁⟩,
      fun ⟨hxB₂, hxB₁⟩ => ⟨hB₂sdiff_sub_J (Finset.mem_sdiff.mpr ⟨hxB₂, hxB₁⟩), hxB₁⟩⟩
  have hIsdiff : I \ B₂ = B₁ \ B₂ := by
    ext x
    simp only [Finset.mem_sdiff]
    exact ⟨fun ⟨hxI, hxB₂⟩ => ⟨hIB₁ hxI, hxB₂⟩,
      fun ⟨hxB₁, hxB₂⟩ => ⟨hB₁sdiff_sub_I (Finset.mem_sdiff.mpr ⟨hxB₁, hxB₂⟩), hxB₂⟩⟩
  have hcardB : B₁.card = B₂.card := by rw [M.homog B₁ hB₁, M.homog B₂ hB₂]
  have hsdiff_eq : (B₁ \ B₂).card = (B₂ \ B₁).card := sdiff_card_eq_of_card_eq hcardB
  have hJsplit := Finset.card_sdiff_add_card_inter J B₁
  have hIsplit := Finset.card_sdiff_add_card_inter I B₂
  have hle_inter : (J ∩ B₁).card ≤ (I ∩ B₂).card := Finset.card_le_card hJB₁_sub_IB₂
  rw [hJsdiff] at hJsplit
  rw [hIsdiff, hsdiff_eq] at hIsplit
  omega

/-- **Brualdi's Symmetric Basis Exchange Theorem (`finMatroid_symm_exchange`):**
Every `FinMatroid n` automatically satisfies symmetric basis exchange: for any bases `X, Y` and
`i ∈ X \ Y`, there exists `j ∈ Y \ X` such that both `insert j (X.erase i)` and
`insert i (Y.erase j)` are bases. -/
theorem finMatroid_symm_exchange {n : Nat} (M : FinMatroid n)
    {X Y : Finset (Fin n)} (hX : X ∈ M.bases) (hY : Y ∈ M.bases)
    {i : Fin n} (hiX : i ∈ X) (hiY : i ∉ Y) :
    ∃ j ∈ Y, j ∉ X ∧ insert j (X.erase i) ∈ M.bases ∧ insert i (Y.erase j) ∈ M.bases := by
  classical
  let S : Finset (Fin n) := Y.filter (fun j => insert i (Y.erase j) ∈ M.bases)
  -- Step 1: `insert i S` is dependent (otherwise maximize `|Z ∩ Y|` over bases `Z ⊇ insert i S`).
  have hdep : ¬ M.IsIndep (insert i S) := by
    intro hind
    let Q : Nat → Prop := fun k =>
      ∃ Z ∈ M.bases, insert i S ⊆ Z ∧ (Z \ Y).card = k
    have hQ : ∃ k, Q k := by
      obtain ⟨Z, hZ, hsub⟩ := hind
      exact ⟨(Z \ Y).card, Z, hZ, hsub, rfl⟩
    let k₀ := Nat.find hQ
    obtain ⟨Z, hZ, hsub, hk₀⟩ := Nat.find_spec hQ
    have hmin : ∀ Z' ∈ M.bases, insert i S ⊆ Z' → k₀ ≤ (Z' \ Y).card :=
      fun Z' hZ' hs => Nat.find_min' hQ ⟨Z', hZ', hs, rfl⟩
    have hiZ : i ∈ Z := hsub (Finset.mem_insert_self i S)
    have hcardZY : Z.card = Y.card := by rw [M.homog Z hZ, M.homog Y hY]
    have hsdiff_eq := sdiff_card_eq_of_card_eq hcardZY
    by_cases hother : ∃ k ∈ Z, k ∉ Y ∧ k ≠ i
    · obtain ⟨k, hkZ, hkY, hki⟩ := hother
      obtain ⟨ℓ, hℓY, hℓZ, hZ'⟩ := M.mconvex Z hZ Y hY k hkZ hkY
      have hsub' : insert i S ⊆ insert ℓ (Z.erase k) := by
        intro x hx
        have hxZ : x ∈ Z := hsub hx
        have hxk : x ≠ k := by
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact hki.symm
          · intro h
            exact hkY (h ▸ (Finset.mem_filter.mp hxS).1)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxk, hxZ⟩)
      have hlt' : (insert ℓ (Z.erase k) \ Y).card + 1 = (Z \ Y).card :=
        insert_erase_sdiff_card hkZ hkY hℓY hℓZ
      have hle := hmin _ hZ' hsub'
      omega
    · push Not at hother
      have hZsdiff : Z \ Y = {i} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun ⟨hxZ, hxY⟩ => hother x hxZ hxY, fun h => h ▸ ⟨hiZ, hiY⟩⟩
      have hYsdiff_card : (Y \ Z).card = 1 := by
        rw [← hsdiff_eq, hZsdiff, Finset.card_singleton]
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hYsdiff_card
      have hj_mem : j ∈ Y \ Z := hj_eq.symm ▸ Finset.mem_singleton_self j
      have ⟨hjY, hjZ⟩ := Finset.mem_sdiff.mp hj_mem
      have hZeq : Z = insert i (Y.erase j) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro hxZ
          by_cases hxi : x = i
          · exact Or.inl hxi
          · refine Or.inr ⟨fun hxj => hjZ (hxj ▸ hxZ), ?_⟩
            by_contra hxY
            exact hxi (hother x hxZ hxY)
        · rintro (rfl | ⟨hxj, hxY⟩)
          · exact hiZ
          · by_contra hxZ
            have hx_mem : x ∈ Y \ Z := Finset.mem_sdiff.mpr ⟨hxY, hxZ⟩
            rw [hj_eq, Finset.mem_singleton] at hx_mem
            exact hxj hx_mem
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hjY, hZeq ▸ hZ⟩
      exact hjZ (hsub (Finset.mem_insert_of_mem hjS))
  -- Step 2: Take a maximal independent subset `I` of `T ∪ S` containing `S`, where `T = X.erase i`.
  let T : Finset (Fin n) := X.erase i
  have hS_indep : M.IsIndep S := ⟨Y, hY, fun x hx => (Finset.mem_filter.mp hx).1⟩
  have hT_indep : M.IsIndep T := ⟨X, hX, Finset.erase_subset i X⟩
  have hT_card : T.card + 1 = M.rank := by
    rw [Finset.card_erase_add_one hiX, M.homog X hX]
  let cands : Finset (Finset (Fin n)) :=
    (T ∪ S).powerset.filter (fun I => S ⊆ I ∧ M.IsIndep I)
  have hS_mem : S ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.subset_union_right, Finset.Subset.refl _, hS_indep⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image cands Finset.card ⟨S, hS_mem⟩
  have hI_spec := Finset.mem_filter.mp hI_mem
  have hI_sub : I ⊆ T ∪ S := Finset.mem_powerset.mp hI_spec.1
  have hSI : S ⊆ I := hI_spec.2.1
  have hI_indep : M.IsIndep I := hI_spec.2.2
  have hI_le_rank : I.card ≤ M.rank := by
    obtain ⟨B, hB, hIB⟩ := hI_indep
    exact (Finset.card_le_card hIB).trans_eq (M.homog B hB)
  -- `|I|` must equal `M.rank` (otherwise `|I| < |X|` gives `e ∈ X \ I`, forcing `e = i`).
  have hI_card : I.card = M.rank := by
    by_contra hne
    have hlt : I.card < X.card := by rw [M.homog X hX]; omega
    obtain ⟨e, heX, heI, hIe_ind⟩ :=
      finMatroid_indep_augment M hI_indep ⟨X, hX, Finset.Subset.refl _⟩ hlt
    by_cases hei : e = i
    · rw [hei] at hIe_ind
      exact hdep (by
        obtain ⟨B, hB, hsubB⟩ := hIe_ind
        exact ⟨B, hB, Finset.insert_subset_iff.mpr
          ⟨hsubB (Finset.mem_insert_self i I), hSI.trans ((Finset.subset_insert i I).trans hsubB)⟩⟩)
    · have heT : e ∈ T := Finset.mem_erase.mpr ⟨hei, heX⟩
      have hIe_mem : insert e I ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_union_left S heT, hI_sub⟩),
          hSI.trans (Finset.subset_insert e I), hIe_ind⟩
      have hle := hI_max (insert e I) hIe_mem
      rw [Finset.card_insert_of_notMem heI] at hle
      omega
  -- Step 3: Augment `T` (`|T| = r - 1`) from `I` (`|I| = r`, `I ⊆ T ∪ S`).
  have hTI_lt : T.card < I.card := by omega
  obtain ⟨j, hjI, hjT, hTj_ind⟩ := finMatroid_indep_augment M hT_indep hI_indep hTI_lt
  have hjS : j ∈ S := by
    rcases Finset.mem_union.mp (hI_sub hjI) with h | h
    · exact (hjT h).elim
    · exact h
  have ⟨hjY, hjYbasis⟩ := Finset.mem_filter.mp hjS
  have hji : j ≠ i := fun h => hiY (h ▸ hjY)
  have hjX : j ∉ X := fun h => hjT (Finset.mem_erase.mpr ⟨hji, h⟩)
  have hTj_card : (insert j T).card = M.rank := by
    rw [Finset.card_insert_of_notMem hjT]; omega
  exact ⟨j, hjY, hjX, finMatroid_basis_of_indep_card M hTj_ind hTj_card, hjYbasis⟩

/-- Canonical embedding of any `FinMatroid n` as a trivial (`0` / `⊥`) `ValuatedMatroid n Γ`. -/
def trivialValuatedMatroid {n : Nat} (M : FinMatroid n) :
    ValuatedMatroid n Γ where
  rank := M.rank
  val B := if B ∈ M.bases then (0 : Γ) else ⊥
  nonempty := by
    obtain ⟨B, hB⟩ := M.nonempty
    exact ⟨B, by simp [hB]⟩
  homog := by
    intro B hB
    by_cases h : B ∈ M.bases
    · exact M.homog B h
    · simp [h] at hB
  exchange := by
    intro X Y hX hY i hiX hiY
    have hX' : X ∈ M.bases := by by_contra h; simp [h] at hX
    have hY' : Y ∈ M.bases := by by_contra h; simp [h] at hY
    obtain ⟨j, hjY, hjX, h1, h2⟩ := finMatroid_symm_exchange M hX' hY' hiX hiY
    exact ⟨j, hjY, hjX, by simp [hX', hY', h1, h2]⟩

/-- Round-trip identity: the support matroid of `trivialValuatedMatroid M` recovers `M.bases`. -/
theorem toFinMatroid_trivialValuatedMatroid_bases {n : Nat} (M : FinMatroid n) :
    (trivialValuatedMatroid (Γ := Γ) M).toFinMatroid.bases = M.bases := by
  ext B
  simp only [ValuatedMatroid.toFinMatroid, ValuatedMatroid.mem_support,
    trivialValuatedMatroid]
  by_cases h : B ∈ M.bases <;> simp [h]

private theorem sum_insert_erase_add {n : Nat} (p : Fin n → Γ) {X Y : Finset (Fin n)}
    {i j : Fin n} (hiX : i ∈ X) (hiY : i ∉ Y) (hjY : j ∈ Y) (hjX : j ∉ X) :
    (∑ k ∈ insert j (X.erase i), p k) + (∑ k ∈ insert i (Y.erase j), p k) =
      (∑ k ∈ X, p k) + (∑ k ∈ Y, p k) := by
  have hj_not : j ∉ X.erase i := fun h => hjX (Finset.mem_of_mem_erase h)
  have hi_not : i ∉ Y.erase j := fun h => hiY (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hj_not, Finset.sum_insert hi_not]
  have h1 := Finset.add_sum_erase X p hiX
  have h2 := Finset.add_sum_erase Y p hjY
  rw [← h1, ← h2]
  abel

/-- Linear weight tilting of a valuated matroid: `ω_p(B) = ω(B) + ∑_{i ∈ B} p i`.
Preserves rank, support, and the symmetric exchange axiom. -/
def ValuatedMatroid.tilt {n : Nat} (M : ValuatedMatroid n Γ) (p : Fin n → Γ) :
    ValuatedMatroid n Γ where
  rank := M.rank
  val B := M.val B + (∑ k ∈ B, p k : Γ)
  nonempty := by
    obtain ⟨B, hB⟩ := M.nonempty
    exact ⟨B, withBot_add_ne_bot_iff.mpr ⟨hB, WithBot.coe_ne_bot⟩⟩
  homog := fun B hB => M.homog B (withBot_add_ne_bot_iff.mp hB).1
  exchange := by
    intro X Y hX hY i hiX hiY
    have hXv := (withBot_add_ne_bot_iff.mp hX).1
    have hYv := (withBot_add_ne_bot_iff.mp hY).1
    obtain ⟨j, hjY, hjX, hle⟩ := M.exchange X Y hXv hYv i hiX hiY
    refine ⟨j, hjY, hjX, ?_⟩
    have hsum := sum_insert_erase_add p hiX hiY hjY hjX
    have hsum' : ((∑ k ∈ X, p k : Γ) : WithBot Γ) + ((∑ k ∈ Y, p k : Γ) : WithBot Γ) =
        ((∑ k ∈ insert j (X.erase i), p k : Γ) : WithBot Γ) +
          ((∑ k ∈ insert i (Y.erase j), p k : Γ) : WithBot Γ) := by
      rw [← WithBot.coe_add, ← WithBot.coe_add, hsum]
    calc
      M.val X + ↑(∑ k ∈ X, p k) + (M.val Y + ↑(∑ k ∈ Y, p k))
          = (M.val X + M.val Y) + (↑(∑ k ∈ X, p k) + ↑(∑ k ∈ Y, p k)) := by ac_rfl
      _ ≤ (M.val (insert j (X.erase i)) + M.val (insert i (Y.erase j))) +
            (↑(∑ k ∈ insert j (X.erase i), p k) + ↑(∑ k ∈ insert i (Y.erase j), p k)) := by
            rw [hsum']; exact add_le_add hle le_rfl
      _ = (M.val (insert j (X.erase i)) + ↑(∑ k ∈ insert j (X.erase i), p k)) +
            (M.val (insert i (Y.erase j)) + ↑(∑ k ∈ insert i (Y.erase j), p k)) := by ac_rfl

private theorem compl_insert_erase {n : Nat} {X : Finset (Fin n)} {i j : Fin n}
    (hiX : i ∈ X) (hjX : j ∉ X) :
    (insert j (X.erase i))ᶜ = insert i (Xᶜ.erase j) := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
  by_cases hxi : x = i
  · subst hxi
    have hxj : x ≠ j := fun h => hjX (h ▸ hiX)
    simp [hxj]
  · by_cases hxj : x = j
    · subst hxj
      simp [hxi]
    · simp [hxi, hxj]

/-- **Dual Valuated Matroid (`ValuatedMatroid.dual`):**
For `M` of rank `r` on `Fin n`, `M.dual` has rank `n - r` and valuation `ω^*(B) = ω(Bᶜ)`. -/
def ValuatedMatroid.dual {n : Nat} (M : ValuatedMatroid n Γ) :
    ValuatedMatroid n Γ where
  rank := n - M.rank
  val B := M.val Bᶜ
  nonempty := by
    obtain ⟨B, hB⟩ := M.nonempty
    exact ⟨Bᶜ, by simpa using hB⟩
  homog := by
    intro B hB
    have hc := M.homog Bᶜ hB
    have hsum : B.card + Bᶜ.card = n := by
      have := Finset.card_compl B
      have hle : B.card ≤ n := by simpa using Finset.card_le_univ B
      simp [Fintype.card_fin] at this
      omega
    omega
  exchange := by
    intro X Y hX hY i hiX hiY
    have hiYc : i ∈ Yᶜ := Finset.mem_compl.mpr hiY
    have hiXc : i ∉ Xᶜ := by simp [hiX]
    obtain ⟨j, hjXc, hjYc, hle⟩ := M.exchange Yᶜ Xᶜ hY hX i hiYc hiXc
    have hjY : j ∈ Y := by simpa using hjYc
    have hjX : j ∉ X := Finset.mem_compl.mp hjXc
    refine ⟨j, hjY, hjX, ?_⟩
    dsimp only
    rw [compl_insert_erase hiX hjX, compl_insert_erase hjY hiY]
    simpa [add_comm] using hle

/-! ## Section 2: Greedy Basis-Maximality & Regular Matroid Subdivisions -/

/-- Local optimality of a basis `B` in a valuated matroid `M`: no single pairwise swap
`B - i + j` strictly increases `M.val`. -/
def IsLocallyOptimal {n : Nat} (M : ValuatedMatroid n Γ) (B : Finset (Fin n)) : Prop :=
  M.val B ≠ ⊥ ∧ ∀ i ∈ B, ∀ j : Fin n, j ∉ B → M.val (insert j (B.erase i)) ≤ M.val B

/-- Global optimality of a basis `B` in a valuated matroid `M`: `M.val Y ≤ M.val B` for every
`Y : Finset (Fin n)`. -/
def IsGloballyOptimal {n : Nat} (M : ValuatedMatroid n Γ) (B : Finset (Fin n)) : Prop :=
  M.val B ≠ ⊥ ∧ ∀ Y : Finset (Fin n), M.val Y ≤ M.val B

private theorem withBot_le_of_add_le_add_left {a b c : WithBot Γ} (ha : a ≠ ⊥)
    (h : a + b ≤ a + c) : b ≤ c := by
  cases a with
  | bot => exact (ha rfl).elim
  | coe x =>
    cases b with
    | bot => exact bot_le
    | coe y =>
      cases c with
      | bot =>
        have : ((x + y : Γ) : WithBot Γ) ≤ ⊥ := by
          rw [← WithBot.coe_add] at h
          exact h
        exact (WithBot.coe_ne_bot (le_bot_iff.mp this)).elim
      | coe z =>
        have h' : x + y ≤ x + z := by
          rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
          exact h
        exact WithBot.coe_le_coe.mpr (le_of_add_le_add_left h')

/-- **Dress–Wenzel Greedy Optimality Theorem (`locallyOptimal_iff_globallyOptimal`, Thm 3.1):**
In any valuated matroid `M`, a basis `B` is locally optimal under single-element swaps if and
only if it is globally optimal over all bases. -/
theorem locallyOptimal_iff_globallyOptimal {n : Nat} (M : ValuatedMatroid n Γ)
    (B : Finset (Fin n)) :
    IsLocallyOptimal M B ↔ IsGloballyOptimal M B := by
  constructor
  · rintro ⟨hB, hloc⟩
    refine ⟨hB, fun Y => ?_⟩
    suffices h : ∀ k : Nat, ∀ Z : Finset (Fin n), (Z \ B).card = k → M.val Z ≤ M.val B from
      h (Y \ B).card Y rfl
    intro k
    induction k with
    | zero =>
      intro Z hZ0
      by_cases hZv : M.val Z = ⊥
      · rw [hZv]; exact bot_le
      · have hsub : Z ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hZ0)
        have hcard : Z.card = B.card := by rw [M.homog Z hZv, M.homog B hB]
        have heq : Z = B := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
        rw [heq]
    | succ k ih =>
      intro Z hZk
      by_cases hZv : M.val Z = ⊥
      · rw [hZv]; exact bot_le
      · have hcard : B.card = Z.card := by rw [M.homog B hB, M.homog Z hZv]
        have hBsdiff : (B \ Z).card = k + 1 := by
          rw [sdiff_card_eq_of_card_eq hcard, hZk]
        have hne : (B \ Z).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hi⟩ := hne
        have ⟨hiB, hiZ⟩ := Finset.mem_sdiff.mp hi
        obtain ⟨j, hjZ, hjB, hexch⟩ := M.exchange B Z hB hZv i hiB hiZ
        have hswap_le : M.val (insert j (B.erase i)) ≤ M.val B := hloc i hiB j hjB
        have hZ'_card : (insert i (Z.erase j) \ B).card = k := by
          have hstep := insert_erase_sdiff_card hjZ hjB hiB hiZ
          omega
        have hZ'_le : M.val (insert i (Z.erase j)) ≤ M.val B := ih _ hZ'_card
        have hcomb : M.val B + M.val Z ≤ M.val B + M.val B :=
          hexch.trans (add_le_add hswap_le hZ'_le)
        exact withBot_le_of_add_le_add_left hB hcomb
  · rintro ⟨hB, hglob⟩
    exact ⟨hB, fun i _ j _ => hglob (insert j (B.erase i))⟩

/-- **Weighted Greedy Equivalence (`weighted_locallyOptimal_iff_globallyOptimal`):**
For every linear weight vector `p : Fin n → Γ`, local optimality of `ω(B) + ∑_{i ∈ B} p i` under
single-element swaps is equivalent to global maximality over all subsets. -/
theorem weighted_locallyOptimal_iff_globallyOptimal {n : Nat} (M : ValuatedMatroid n Γ)
    (p : Fin n → Γ) (B : Finset (Fin n)) :
    IsLocallyOptimal (M.tilt p) B ↔ IsGloballyOptimal (M.tilt p) B :=
  locallyOptimal_iff_globallyOptimal (M.tilt p) B

/-- The maximizer family `argmaxBases M p` (the regular matroid subdivision face induced by
weight vector `p : Fin n → Γ`). -/
noncomputable def argmaxBases {n : Nat} (M : ValuatedMatroid n Γ) (p : Fin n → Γ) :
    Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Finset (Fin n))).filter (fun B => IsGloballyOptimal (M.tilt p) B)

/-- **Regular Matroid Subdivision Theorem (`argmaxBases_isFinMatroid`, Dress–Wenzel / Speyer):**
For every valuated matroid `M` and every weight vector `p : Fin n → Γ`, the maximizer family
`argmaxBases M p` is nonempty, equicardinal of rank `M.rank`, and satisfies `M`-convexity (in
fact symmetric basis exchange), hence forms a `FinMatroid n`. -/
noncomputable def argmaxBases_isFinMatroid {n : Nat} (M : ValuatedMatroid n Γ)
    (p : Fin n → Γ) : FinMatroid n where
  rank := M.rank
  bases := argmaxBases M p
  nonempty := by
    classical
    obtain ⟨B₀, hB₀⟩ := (M.tilt p).nonempty
    obtain ⟨B, _, hBmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
      (M.tilt p).val ⟨B₀, Finset.mem_univ B₀⟩
    have hBne : (M.tilt p).val B ≠ ⊥ := by
      intro hbot
      have hle := hBmax B₀ (Finset.mem_univ B₀)
      rw [hbot] at hle
      exact hB₀ (le_bot_iff.mp hle)
    refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ B, hBne, fun Y => hBmax Y (Finset.mem_univ Y)⟩⟩
  homog := by
    classical
    intro B hB
    exact (M.tilt p).homog B (Finset.mem_filter.mp hB).2.1
  mconvex := by
    classical
    intro X hX Y hY i hiX hiY
    have ⟨hXv, hXmax⟩ := (Finset.mem_filter.mp hX).2
    have ⟨hYv, hYmax⟩ := (Finset.mem_filter.mp hY).2
    have hXY : (M.tilt p).val X = (M.tilt p).val Y := le_antisymm (hYmax X) (hXmax Y)
    obtain ⟨j, hjY, hjX, hexch⟩ := (M.tilt p).exchange X Y hXv hYv i hiX hiY
    have hle1 : (M.tilt p).val (insert j (X.erase i)) ≤ (M.tilt p).val X := hXmax _
    have hle2 : (M.tilt p).val (insert i (Y.erase j)) ≤ (M.tilt p).val Y := hYmax _
    have heq1 : (M.tilt p).val (insert j (X.erase i)) = (M.tilt p).val X := by
      apply le_antisymm hle1
      have h1 : (M.tilt p).val Y + (M.tilt p).val X ≤
          (M.tilt p).val Y + (M.tilt p).val (insert j (X.erase i)) := by
        calc
          (M.tilt p).val Y + (M.tilt p).val X = (M.tilt p).val X + (M.tilt p).val Y := add_comm _ _
          _ ≤ (M.tilt p).val (insert j (X.erase i)) + (M.tilt p).val (insert i (Y.erase j)) := hexch
          _ ≤ (M.tilt p).val (insert j (X.erase i)) + (M.tilt p).val Y := add_le_add le_rfl hle2
          _ = (M.tilt p).val Y + (M.tilt p).val (insert j (X.erase i)) := add_comm _ _
      exact withBot_le_of_add_le_add_left hYv h1
    refine ⟨j, hjY, hjX, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rw [heq1]; exact hXv
    · intro Z; rw [heq1]; exact hXmax Z

/-! ## Section 3: Three-Term Tropical Plücker Relations & Local-to-Global Exchange -/

/-- Three-term tropical Plücker relation for a rank-`r` valuation `ω : Finset (Fin n) → WithBot Γ`:
for every `(r - 2)`-subset `S` and four pairwise distinct elements `a, b, c, d ∉ S`,
`ω(S ∪ {a, b}) + ω(S ∪ {c, d}) ≤ max(ω(S ∪ {a, c}) + ω(S ∪ {b, d}), ω(S ∪ {a, d}) + ω(S ∪ {b, c}))`.
Because `a, b, c, d` are universally quantified, this says the maximum of the three Plücker sums
is attained at least twice. -/
def SatisfiesTropPlucker3 {n : Nat} (r : Nat) (ω : Finset (Fin n) → WithBot Γ) : Prop :=
  ∀ S : Finset (Fin n), S.card + 2 = r →
    ∀ a b c d : Fin n,
      a ∉ S → b ∉ S → c ∉ S → d ∉ S →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ω (insert a (insert b S)) + ω (insert c (insert d S)) ≤
        max (ω (insert a (insert c S)) + ω (insert b (insert d S)))
            (ω (insert a (insert d S)) + ω (insert b (insert c S)))

/-- **Every Valuated Matroid Obeys All 3-Term Tropical Plücker Relations
(`ValuatedMatroid.satisfiesTropPlucker3`):**
Follows directly from symmetric exchange applied to `X = S ∪ {a, b}` and `Y = S ∪ {c, d}`. -/
theorem ValuatedMatroid.satisfiesTropPlucker3 {n : Nat} (M : ValuatedMatroid n Γ) :
    SatisfiesTropPlucker3 M.rank M.val := by
  intro S _ a b c d haS hbS hcS hdS hab hac had hbc hbd hcd
  let X : Finset (Fin n) := insert a (insert b S)
  let Y : Finset (Fin n) := insert c (insert d S)
  by_cases hX : M.val X = ⊥
  · simp [X, hX]
  by_cases hY : M.val Y = ⊥
  · simp [Y, hY]
  have haX : a ∈ X := Finset.mem_insert_self a _
  have haY : a ∉ Y := by simp [Y, hac, had, haS]
  obtain ⟨j, hjY, hjX, hle⟩ := M.exchange X Y hX hY a haX haY
  have hj_cases : j = c ∨ j = d := by
    rcases Finset.mem_insert.mp hjY with rfl | hj1
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp hj1 with rfl | hjS
      · exact Or.inr rfl
      · exact (hjX (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hjS))).elim
  have hXerase : X.erase a = insert b S := by
    ext x
    simp only [X, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hxa, rfl | rfl | hxS⟩
      · exact (hxa rfl).elim
      · exact Or.inl rfl
      · exact Or.inr hxS
    · rintro (rfl | hxS)
      · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨fun h => haS (h ▸ hxS), Or.inr (Or.inr hxS)⟩
  rcases hj_cases with hjc | hjd
  · subst hjc
    have hYerase : Y.erase j = insert d S := by
      ext x
      simp only [Y, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxj, rfl | rfl | hxS⟩
        · exact (hxj rfl).elim
        · exact Or.inl rfl
        · exact Or.inr hxS
      · rintro (rfl | hxS)
        · exact ⟨hcd.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨fun h => hcS (h ▸ hxS), Or.inr (Or.inr hxS)⟩
    have h1 : insert j (X.erase a) = insert b (insert j S) := by
      rw [hXerase, Finset.insert_comm]
    have h2 : insert a (Y.erase j) = insert a (insert d S) := by rw [hYerase]
    rw [h1, h2, add_comm (M.val (insert b (insert j S)))] at hle
    exact le_trans hle (le_max_right _ _)
  · subst hjd
    have hYerase : Y.erase j = insert c S := by
      ext x
      simp only [Y, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxj, rfl | rfl | hxS⟩
        · exact Or.inl rfl
        · exact (hxj rfl).elim
        · exact Or.inr hxS
      · rintro (rfl | hxS)
        · exact ⟨hcd, Or.inl rfl⟩
        · exact ⟨fun h => hdS (h ▸ hxS), Or.inr (Or.inr hxS)⟩
    have h1 : insert j (X.erase a) = insert b (insert j S) := by
      rw [hXerase, Finset.insert_comm]
    have h2 : insert a (Y.erase j) = insert a (insert c S) := by rw [hYerase]
    rw [h1, h2, add_comm (M.val (insert b (insert j S)))] at hle
    exact le_trans hle (le_max_left _ _)

/-- **Dress–Wenzel Local-to-Global Exchange on Uniform Support (`uniform_tropPlucker3_implies_symmExchange`,
Dress–Wenzel '92 Thm 5.2):**
If a rank-`r` valuation `ω` is finite on all `r`-element subsets of `Fin n` and satisfies all
3-term tropical Plücker relations `SatisfiesTropPlucker3 r ω`, then `ω` satisfies the full
symmetric exchange axiom `SatisfiesSymmExchange ω` at arbitrary rank `r`. -/
theorem uniform_tropPlucker3_implies_symmExchange {n r : Nat}
    {ω : Finset (Fin n) → WithBot Γ}
    (hhom : ∀ B : Finset (Fin n), ω B ≠ ⊥ → B.card = r)
    (hunif : ∀ B : Finset (Fin n), B.card = r → ω B ≠ ⊥)
    (hpl : SatisfiesTropPlucker3 r ω) :
    SatisfiesSymmExchange ω := by
  classical
  suffices hmain : ∀ k : Nat, ∀ X Y : Finset (Fin n),
      X.card = r → Y.card = r → (X \ Y).card = k →
      ∀ i ∈ X, i ∉ Y →
        ∃ j ∈ Y, j ∉ X ∧ ω X + ω Y ≤ ω (insert j (X.erase i)) + ω (insert i (Y.erase j)) by
    intro X Y hX hY i hiX hiY
    exact hmain (X \ Y).card X Y (hhom X hX) (hhom Y hY) rfl i hiX hiY
  intro k
  induction k with
  | zero =>
    intro X Y _ _ hk0 i hiX hiY
    have hi : i ∈ X \ Y := Finset.mem_sdiff.mpr ⟨hiX, hiY⟩
    rw [Finset.card_eq_zero.mp hk0] at hi
    exact (Finset.notMem_empty i hi).elim
  | succ k ih =>
    intro X Y hXr hYr hk i hiX hiY
    have hsdiff_eq : (X \ Y).card = (Y \ X).card := sdiff_card_eq_of_card_eq (hXr.trans hYr.symm)
    cases k with
    | zero =>
      have hXs : X \ Y = {i} := by
        have hsub : {i} ⊆ X \ Y := Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hiX, hiY⟩)
        exact (Finset.eq_of_subset_of_card_le hsub (by simp [hk])).symm
      have hYs_card : (Y \ X).card = 1 := by omega
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hYs_card
      have hj_mem : j ∈ Y \ X := hj_eq.symm ▸ Finset.mem_singleton_self j
      have ⟨hjY, hjX⟩ := Finset.mem_sdiff.mp hj_mem
      have h1 : insert j (X.erase i) = Y := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hxi, hxX⟩)
          · exact hjY
          · by_contra hxY
            have hx : x ∈ X \ Y := Finset.mem_sdiff.mpr ⟨hxX, hxY⟩
            rw [hXs, Finset.mem_singleton] at hx
            exact hxi hx
        · intro hxY
          by_cases hxj : x = j
          · exact Or.inl hxj
          · refine Or.inr ⟨fun hxi => hiY (hxi ▸ hxY), ?_⟩
            by_contra hxX
            have hx : x ∈ Y \ X := Finset.mem_sdiff.mpr ⟨hxY, hxX⟩
            rw [hj_eq, Finset.mem_singleton] at hx
            exact hxj hx
      have h2 : insert i (Y.erase j) = X := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hxj, hxY⟩)
          · exact hiX
          · by_contra hxX
            have hx : x ∈ Y \ X := Finset.mem_sdiff.mpr ⟨hxY, hxX⟩
            rw [hj_eq, Finset.mem_singleton] at hx
            exact hxj hx
        · intro hxX
          by_cases hxi : x = i
          · exact Or.inl hxi
          · refine Or.inr ⟨fun hxj => hjX (hxj ▸ hxX), ?_⟩
            by_contra hxY
            have hx : x ∈ X \ Y := Finset.mem_sdiff.mpr ⟨hxX, hxY⟩
            rw [hXs, Finset.mem_singleton] at hx
            exact hxi hx
      exact ⟨j, hjY, hjX, by rw [h1, h2, add_comm]⟩
    | succ m =>
      -- `|X \ Y| = m + 2 ≥ 2`: pick `a ∈ (X \ Y).erase i` and maximize `ω(X - a + c) + ω(Y - c + i)`.
      have hi_mem : i ∈ X \ Y := Finset.mem_sdiff.mpr ⟨hiX, hiY⟩
      have hne_a : ((X \ Y).erase i).Nonempty := by
        have hc : ((X \ Y).erase i).card = m + 1 := by
          have := Finset.card_erase_add_one hi_mem
          omega
        exact Finset.card_pos.mp (by omega)
      obtain ⟨a, ha_mem⟩ := hne_a
      have hai : a ≠ i := (Finset.mem_erase.mp ha_mem).1
      have ⟨haX, haY⟩ := Finset.mem_sdiff.mp (Finset.mem_erase.mp ha_mem).2
      have hne_YX : (Y \ X).Nonempty := Finset.card_pos.mp (by omega)
      let Φ : Fin n → WithBot Γ := fun c =>
        ω (insert c (X.erase a)) + ω (insert i (Y.erase c))
      obtain ⟨b, hb_mem, hb_max⟩ := Finset.exists_max_image (Y \ X) Φ hne_YX
      have ⟨hbY, hbX⟩ := Finset.mem_sdiff.mp hb_mem
      let X' : Finset (Fin n) := insert b (X.erase a)
      have hX'r : X'.card = r := by rw [card_insert_erase_eq haX hbX, hXr]
      have hiX' : i ∈ X' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hai.symm, hiX⟩)
      have hX'sdiff : (X' \ Y).card = m + 1 := by
        dsimp only [X']
        have hstep := insert_erase_sdiff_card haX haY hbY hbX
        omega
      obtain ⟨j, hjY, hjX', hih⟩ := ih X' Y hX'r hYr hX'sdiff i hiX' hiY
      have hjb : j ≠ b := fun h => hjX' (h ▸ Finset.mem_insert_self b _)
      have hja : j ≠ a := fun h => haY (h ▸ hjY)
      have hji : j ≠ i := fun h => hiY (h ▸ hjY)
      have hjX : j ∉ X := fun h => hjX' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hja, h⟩))
      have hbi : b ≠ i := fun h => hiY (h ▸ hbY)
      have hba : b ≠ a := fun h => haY (h ▸ hbY)
      -- Apply the 3-term Plücker relation on `S = (X.erase a).erase i` with `{i, a, b, j}`.
      let S : Finset (Fin n) := (X.erase a).erase i
      have hiXa : i ∈ X.erase a := Finset.mem_erase.mpr ⟨hai.symm, hiX⟩
      have hScard : S.card + 2 = r := by
        dsimp only [S]
        have h1 := Finset.card_erase_add_one hiXa
        have h2 := Finset.card_erase_add_one haX
        omega
      have hiS : i ∉ S := Finset.notMem_erase i _
      have haS : a ∉ S := fun h => Finset.notMem_erase a X (Finset.mem_of_mem_erase h)
      have hbS : b ∉ S := fun h => hbX (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hjS : j ∉ S := fun h => hjX (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hpl4 := hpl S hScard i a b j hiS haS hbS hjS hai.symm hbi.symm hji.symm
        hba.symm hja.symm hjb.symm
      -- Identify all six sets with single/double swaps from `X`.
      have hSia : insert i (insert a S) = X := by
        ext x; simp only [S, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, _, hxX⟩) <;> assumption
        · intro hxX
          by_cases h1 : x = i; · exact Or.inl h1
          by_cases h2 : x = a; · exact Or.inr (Or.inl h2)
          exact Or.inr (Or.inr ⟨h1, h2, hxX⟩)
      have hSbj : insert b (insert j S) = insert j (X'.erase i) := by
        ext x; simp only [S, X', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨hxi, hxa, hxX⟩)
          · exact Or.inr ⟨hbi, Or.inl rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxi, Or.inr ⟨hxa, hxX⟩⟩
        · rintro (rfl | ⟨hxi, rfl | ⟨hxa, hxX⟩⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hxi, hxa, hxX⟩)
      have hSib : insert i (insert b S) = X' := by
        ext x; simp only [S, X', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, hxa, hxX⟩)
          · exact Or.inr ⟨hai.symm, hiX⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxa, hxX⟩
        · rintro (rfl | ⟨hxa, hxX⟩)
          · exact Or.inr (Or.inl rfl)
          · by_cases h1 : x = i
            · exact Or.inl h1
            · exact Or.inr (Or.inr ⟨h1, hxa, hxX⟩)
      have hSaj : insert a (insert j S) = insert j (X.erase i) := by
        ext x; simp only [S, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨hxi, _, hxX⟩)
          · exact Or.inr ⟨hai, haX⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxi, hxX⟩
        · rintro (rfl | ⟨hxi, hxX⟩)
          · exact Or.inr (Or.inl rfl)
          · by_cases h1 : x = a
            · exact Or.inl h1
            · exact Or.inr (Or.inr ⟨hxi, h1, hxX⟩)
      have hSij : insert i (insert j S) = insert j (X.erase a) := by
        ext x; simp only [S, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, hxa, hxX⟩)
          · exact Or.inr ⟨hai.symm, hiX⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxa, hxX⟩
        · rintro (rfl | ⟨hxa, hxX⟩)
          · exact Or.inr (Or.inl rfl)
          · by_cases h1 : x = i
            · exact Or.inl h1
            · exact Or.inr (Or.inr ⟨h1, hxa, hxX⟩)
      have hSab : insert a (insert b S) = insert b (X.erase i) := by
        ext x; simp only [S, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨hxi, _, hxX⟩)
          · exact Or.inr ⟨hai, haX⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxi, hxX⟩
        · rintro (rfl | ⟨hxi, hxX⟩)
          · exact Or.inr (Or.inl rfl)
          · by_cases h1 : x = a
            · exact Or.inl h1
            · exact Or.inr (Or.inr ⟨hxi, h1, hxX⟩)
      rw [hSia, hSbj, hSib, hSaj, hSij, hSab] at hpl4
      have hX'ne : ω X' ≠ ⊥ := hunif X' hX'r
      rcases le_max_iff.mp hpl4 with hbr1 | hbr2
      · -- Branch 1: `ω X + ω(X'-i+j) ≤ ω X' + ω(X-i+j)` -> cancel `ω X'`.
        have hcomb : ω X' + (ω X + ω Y) ≤ ω X' + (ω (insert j (X.erase i)) + ω (insert i (Y.erase j))) := by
          calc
            ω X' + (ω X + ω Y) = ω X + (ω X' + ω Y) := by ac_rfl
            _ ≤ ω X + (ω (insert j (X'.erase i)) + ω (insert i (Y.erase j))) :=
                add_le_add le_rfl hih
            _ = (ω X + ω (insert j (X'.erase i))) + ω (insert i (Y.erase j)) := by ac_rfl
            _ ≤ (ω X' + ω (insert j (X.erase i))) + ω (insert i (Y.erase j)) :=
                add_le_add hbr1 le_rfl
            _ = ω X' + (ω (insert j (X.erase i)) + ω (insert i (Y.erase j))) := by ac_rfl
        exact ⟨j, hjY, hjX, withBot_le_of_add_le_add_left hX'ne hcomb⟩
      · -- Branch 2: `ω X + ω(X'-i+j) ≤ ω(X-a+j) + ω(X-i+b)` -> apply maximality of `b`.
        have hj_sdiff : j ∈ Y \ X := Finset.mem_sdiff.mpr ⟨hjY, hjX⟩
        have hΦ : ω (insert j (X.erase a)) + ω (insert i (Y.erase j)) ≤
            ω X' + ω (insert i (Y.erase b)) := hb_max j hj_sdiff
        have hcomb : ω X' + (ω X + ω Y) ≤ ω X' + (ω (insert b (X.erase i)) + ω (insert i (Y.erase b))) := by
          calc
            ω X' + (ω X + ω Y) = ω X + (ω X' + ω Y) := by ac_rfl
            _ ≤ ω X + (ω (insert j (X'.erase i)) + ω (insert i (Y.erase j))) :=
                add_le_add le_rfl hih
            _ = (ω X + ω (insert j (X'.erase i))) + ω (insert i (Y.erase j)) := by ac_rfl
            _ ≤ (ω (insert j (X.erase a)) + ω (insert b (X.erase i))) + ω (insert i (Y.erase j)) :=
                add_le_add hbr2 le_rfl
            _ = (ω (insert j (X.erase a)) + ω (insert i (Y.erase j))) + ω (insert b (X.erase i)) := by ac_rfl
            _ ≤ (ω X' + ω (insert i (Y.erase b))) + ω (insert b (X.erase i)) :=
                add_le_add hΦ le_rfl
            _ = ω X' + (ω (insert b (X.erase i)) + ω (insert i (Y.erase b))) := by ac_rfl
        exact ⟨b, hbY, hbX, withBot_le_of_add_le_add_left hX'ne hcomb⟩

/-- **Exact Rank-2 Equivalence (`rank2_symmExchange_iff_tropPlucker3`):**
For any rank-`2` valuation `ω : Finset (Fin n) → WithBot Γ`, symmetric exchange holds if and only
if all 3-term tropical Plücker relations hold (`Dr(2, n)`). -/
theorem rank2_symmExchange_iff_tropPlucker3 {n : Nat}
    (ω : Finset (Fin n) → WithBot Γ)
    (hhom : ∀ B : Finset (Fin n), ω B ≠ ⊥ → B.card = 2) :
    SatisfiesSymmExchange ω ↔ SatisfiesTropPlucker3 2 ω := by
  constructor
  · intro hexch S hS a b c d _ _ _ _ hab hac had hbc hbd hcd
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hSe
    let X : Finset (Fin n) := {a, b}
    let Y : Finset (Fin n) := {c, d}
    by_cases hX : ω X = ⊥
    · simp [X, hX]
    by_cases hY : ω Y = ⊥
    · simp [Y, hY]
    have haX : a ∈ X := by simp [X]
    have haY : a ∉ Y := by simp [Y, hac, had]
    obtain ⟨j, hjY, _, hle⟩ := hexch X Y hX hY a haX haY
    have hXerase : X.erase a = {b} := by
      ext x; simp only [X, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hxa, h⟩ => h.resolve_left hxa, fun h => ⟨h ▸ hab.symm, Or.inr h⟩⟩
    rcases Finset.mem_insert.mp hjY with hjc | hj1
    · subst hjc
      have hYerase : Y.erase j = {d} := by
        ext x; simp only [Y, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hxj, h⟩ => h.resolve_left hxj, fun h => ⟨h ▸ hcd.symm, Or.inr h⟩⟩
      have h1 : insert j (X.erase a) = ({b, j} : Finset (Fin n)) := by
        rw [hXerase, Finset.pair_comm]
      have h2 : insert a (Y.erase j) = ({a, d} : Finset (Fin n)) := by rw [hYerase]
      rw [h1, h2, add_comm (ω {b, j})] at hle
      exact hle.trans (le_max_right _ _)
    · have hj_eq : j = d := Finset.mem_singleton.mp hj1
      subst hj_eq
      have hYerase : Y.erase j = {c} := by
        ext x; simp only [Y, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hxj, h⟩ => h.resolve_right hxj, fun h => ⟨h ▸ hcd, Or.inl h⟩⟩
      have h1 : insert j (X.erase a) = ({b, j} : Finset (Fin n)) := by
        rw [hXerase, Finset.pair_comm]
      have h2 : insert a (Y.erase j) = ({a, c} : Finset (Fin n)) := by rw [hYerase]
      rw [h1, h2, add_comm (ω {b, j})] at hle
      exact hle.trans (le_max_left _ _)
  · intro hpl X Y hX hY i hiX hiY
    have hX2 : X.card = 2 := hhom X hX
    have hY2 : Y.card = 2 := hhom Y hY
    have hXerase_card : (X.erase i).card = 1 := by
      have := Finset.card_erase_add_one hiX; omega
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hXerase_card
    have hbX : b ∈ X := Finset.mem_of_mem_erase (hb_eq.symm ▸ Finset.mem_singleton_self b)
    have hbi : b ≠ i := (Finset.mem_erase.mp (hb_eq.symm ▸ Finset.mem_singleton_self b)).1
    have hXeq : X = {i, b} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hxX
        by_cases hxi : x = i
        · exact Or.inl hxi
        · exact Or.inr (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_erase.mpr ⟨hxi, hxX⟩))
      · rintro (rfl | rfl) <;> assumption
    by_cases hbY : b ∈ Y
    · have hYerase_card : (Y.erase b).card = 1 := by
        have := Finset.card_erase_add_one hbY; omega
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hYerase_card
      have hjY : j ∈ Y := Finset.mem_of_mem_erase (hj_eq.symm ▸ Finset.mem_singleton_self j)
      have hjb : j ≠ b := (Finset.mem_erase.mp (hj_eq.symm ▸ Finset.mem_singleton_self j)).1
      have hji : j ≠ i := fun h => hiY (h ▸ hjY)
      have hjX : j ∉ X := by rw [hXeq]; simp [hji, hjb]
      have hYeq : Y = {j, b} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hxY
          by_cases hxb : x = b
          · exact Or.inr hxb
          · exact Or.inl (Finset.mem_singleton.mp (hj_eq ▸ Finset.mem_erase.mpr ⟨hxb, hxY⟩))
        · rintro (rfl | rfl) <;> assumption
      refine ⟨j, hjY, hjX, ?_⟩
      have h1 : insert j (X.erase i) = Y := by rw [hb_eq, hYeq]
      have h2 : insert i (Y.erase j) = X := by
        have hYj : Y.erase j = {b} := by
          ext x; rw [hYeq]
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hxj, h⟩ => h.resolve_left hxj, fun h => ⟨h ▸ hjb.symm, Or.inr h⟩⟩
        rw [hYj, hXeq]
      rw [h1, h2, add_comm]
    · -- `X` and `Y` are disjoint 2-element sets: apply `hpl` with `S = ∅`.
      obtain ⟨c, hcY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
      have hYc_card : (Y.erase c).card = 1 := by
        have := Finset.card_erase_add_one hcY; omega
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hYc_card
      have hdY : d ∈ Y := Finset.mem_of_mem_erase (hd_eq.symm ▸ Finset.mem_singleton_self d)
      have hdc : d ≠ c := (Finset.mem_erase.mp (hd_eq.symm ▸ Finset.mem_singleton_self d)).1
      have hYeq : Y = {c, d} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hxY
          by_cases hxc : x = c
          · exact Or.inl hxc
          · exact Or.inr (Finset.mem_singleton.mp (hd_eq ▸ Finset.mem_erase.mpr ⟨hxc, hxY⟩))
        · rintro (rfl | rfl) <;> assumption
      have hic : i ≠ c := fun h => hiY (h ▸ hcY)
      have hid : i ≠ d := fun h => hiY (h ▸ hdY)
      have hbc : b ≠ c := fun h => hbY (h ▸ hcY)
      have hbd : b ≠ d := fun h => hbY (h ▸ hdY)
      have hcX : c ∉ X := by rw [hXeq]; simp [hic.symm, hbc.symm]
      have hdX : d ∉ X := by rw [hXeq]; simp [hid.symm, hbd.symm]
      have hpl0 := hpl ∅ rfl i b c d (Finset.notMem_empty _) (Finset.notMem_empty _)
        (Finset.notMem_empty _) (Finset.notMem_empty _) hbi.symm hic hid hbc hbd hdc.symm
      rcases le_max_iff.mp hpl0 with hbr1 | hbr2
      · refine ⟨d, hdY, hdX, ?_⟩
        have h1 : insert d (X.erase i) = ({b, d} : Finset (Fin n)) := by
          rw [hb_eq, Finset.pair_comm]
        have h2 : insert i (Y.erase d) = ({i, c} : Finset (Fin n)) := by
          have hYd : Y.erase d = {c} := by
            ext x; rw [hYeq]
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hxd, h⟩ => h.resolve_right hxd, fun h => ⟨h ▸ hdc.symm, Or.inl h⟩⟩
          rw [hYd]
        rw [h1, h2, add_comm (ω {b, d})]
        simpa [hXeq, hYeq] using hbr1
      · refine ⟨c, hcY, hcX, ?_⟩
        have h1 : insert c (X.erase i) = ({b, c} : Finset (Fin n)) := by
          rw [hb_eq, Finset.pair_comm]
        have h2 : insert i (Y.erase c) = ({i, d} : Finset (Fin n)) := by rw [hd_eq]
        rw [h1, h2, add_comm (ω {b, c})]
        simpa [hXeq, hYeq] using hbr2

end ValuatedMatroidCore

/-! ## Section 4: Dressian vs. Tropical Grassmannian Separations (`F_7` & `V_8`) -/

section DressianVsTropGrassmannian

/-- Membership in the **Dressian** `Dr(r, n)` over ordered abelian group `Γ`:
nonempty equicardinal rank-`r` valuation satisfying Dress–Wenzel symmetric exchange (hence also
all 3-term tropical Plücker relations). -/
def InDressian (r n : Nat) {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (ω : Finset (Fin n) → WithBot Γ) : Prop :=
  (∃ B : Finset (Fin n), ω B ≠ ⊥) ∧
  (∀ B : Finset (Fin n), ω B ≠ ⊥ → B.card = r) ∧
  SatisfiesSymmExchange ω

/-- A non-Archimedean max-plus valuation `val : K → WithBot Γ` on a field `K`:
vanishes (`⊥`) precisely at `0`, maps `1` to `0`, is multiplicative, and satisfies the
ultrametric inequality. -/
structure MaxValuation (K : Type*) [Field K] (Γ : Type*)
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] where
  -- Valuation map `K → Γ ∪ {-∞}`.
  toFun : K → WithBot Γ
  -- Zero maps to `-∞`.
  map_zero : toFun 0 = ⊥
  -- Nonzero elements have finite valuation.
  ne_bot_of_ne_zero : ∀ x : K, x ≠ 0 → toFun x ≠ ⊥
  -- Unit maps to `0`.
  map_one : toFun 1 = (0 : Γ)
  -- Multiplicativity: `val(x * y) = val(x) + val(y)`.
  map_mul : ∀ x y : K, toFun (x * y) = toFun x + toFun y
  -- Ultrametric inequality: `val(x + y) ≤ max(val(x), val(y))`.
  map_add_le : ∀ x y : K, toFun (x + y) ≤ max (toFun x) (toFun y)

/-- Explicit `3 × 3` determinant of three vectors in `Fin 3 → K` (for characteristic-sensitive
`F_7` analysis). -/
def det3 {K : Type*} [CommRing K] (u v w : Fin 3 → K) : K :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

/-- `det3 u v w` equals the matrix determinant of the `3 × 3` matrix with columns `u, v, w`. -/
theorem det3_eq_matrix_det {K : Type*} [CommRing K] (u v w : Fin 3 → K) :
    det3 u v w =
      Matrix.det (Matrix.of fun r : Fin 3 => ![u r, v r, w r]) := by
  rw [Matrix.det_fin_three]
  simp only [det3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Canonical `r`-minor of an `r × n` matrix `A : Matrix (Fin r) (Fin n) K` at an `r`-subset
`B : Finset (Fin n)` (using the strictly increasing enumeration `B.orderEmbOfFin`). -/
def minorAt {K : Type*} [CommRing K] {r n : Nat}
    (A : Matrix (Fin r) (Fin n) K) (B : Finset (Fin n)) : K :=
  if h : B.card = r then
    Matrix.det (A.submatrix id (B.orderEmbOfFin h))
  else 0

/-- Membership in the **Tropical Grassmannian** `Trop_{(K, v)}(Gr(r, n))`:
there exists an `r × n` matrix `A` over `K` whose Plücker `r × r` minors realize `ω` under the
valuation `v` (`∀ B, ω B = v.toFun (minorAt A B)`). -/
def InTropGrassmannian {K : Type*} [Field K] {Γ : Type*}
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : MaxValuation K Γ) (r n : Nat) (ω : Finset (Fin n) → WithBot Γ) : Prop :=
  ∃ A : Matrix (Fin r) (Fin n) K, ∀ B : Finset (Fin n), ω B = v.toFun (minorAt A B)

/-- The trivial valuation of the Fano matroid `F_7` lies in the Dressian `Dr(3, 7)` and satisfies
all 3-term tropical Plücker relations. -/
theorem fano_in_dressian {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] :
    InDressian 3 7 (trivialValuatedMatroid (Γ := Γ) fanoMatroid).val ∧
    SatisfiesTropPlucker3 3 (trivialValuatedMatroid (Γ := Γ) fanoMatroid).val := by
  let M := trivialValuatedMatroid (Γ := Γ) fanoMatroid
  exact ⟨⟨M.nonempty, M.homog, M.exchange⟩, M.satisfiesTropPlucker3⟩

private theorem det3_cramer_col {K : Type*} [CommRing K]
    (v0 v1 v3 x : Fin 3 → K) (k : Fin 3) :
    det3 v0 v1 v3 * x k =
      det3 x v1 v3 * v0 k + det3 v0 x v3 * v1 k + det3 v0 v1 x * v3 k := by
  match k with
  | 0 => simp only [det3]; ring
  | 1 => simp only [det3]; ring
  | 2 => simp only [det3]; ring

private theorem det3_scale_cube {K : Type*} [CommRing K]
    (D : K) (u v w : Fin 3 → K) :
    det3 (fun k => D * u k) (fun k => D * v k) (fun k => D * w k) = D ^ 3 * det3 u v w := by
  simp only [det3]
  ring

private theorem det3_lincomb {K : Type*} [CommRing K]
    (v0 v1 v3 : Fin 3 → K) (a1 b1 c1 a2 b2 c2 a3 b3 c3 : K) :
    det3 (fun k => a1 * v0 k + b1 * v1 k + c1 * v3 k)
         (fun k => a2 * v0 k + b2 * v1 k + c2 * v3 k)
         (fun k => a3 * v0 k + b3 * v1 k + c3 * v3 k) =
      (a1 * (b2 * c3 - c2 * b3) - b1 * (a2 * c3 - c2 * a3) + c1 * (a2 * b3 - b2 * a3)) *
        det3 v0 v1 v3 := by
  simp only [det3]
  ring

private theorem det3_swap12 {K : Type*} [CommRing K] (u v w : Fin 3 → K) :
    det3 v u w = -det3 u v w := by
  simp only [det3]; ring

private theorem det3_swap23 {K : Type*} [CommRing K] (u v w : Fin 3 → K) :
    det3 u w v = -det3 u v w := by
  simp only [det3]; ring

/-- **Unconditional Non-Representability of `F_7` in Characteristic `≠ 2`
(`fano_not_matrix_representable_char_ne_two`):**
Over **every** field `K` with `(2 : K) ≠ 0`, no seven vectors `v : Fin 7 → Fin 3 → K` satisfy
`det3 (v i) (v j) (v k) ≠ 0 ↔ {i, j, k} ∈ fanoBases` for all strictly ordered triples `i < j < k`. -/
theorem fano_not_matrix_representable_char_ne_two {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (v : Fin 7 → Fin 3 → K) :
    ¬ (∀ i j k : Fin 7, i < j → j < k →
        (det3 (v i) (v j) (v k) ≠ 0 ↔ ({i, j, k} : Finset (Fin 7)) ∈ fanoBases)) := by
  intro hrep
  have hmem : ∀ a b c : Fin 7, a < b → b < c → ({a, b, c} : Finset (Fin 7)) ∈ fanoBases →
      det3 (v a) (v b) (v c) ≠ 0 :=
    fun a b c hab hbc hm => (hrep a b c hab hbc).mpr hm
  have hnmem : ∀ a b c : Fin 7, a < b → b < c → ({a, b, c} : Finset (Fin 7)) ∉ fanoBases →
      det3 (v a) (v b) (v c) = 0 :=
    fun a b c hab hbc hm => by_contra fun hne => hm ((hrep a b c hab hbc).mp hne)
  -- Bases (nonzero determinants)
  have hD : det3 (v 0) (v 1) (v 3) ≠ 0 := hmem 0 1 3 (by decide) (by decide) (by decide)
  have hb2 : det3 (v 0) (v 2) (v 3) ≠ 0 := hmem 0 2 3 (by decide) (by decide) (by decide)
  have ha4_0 : det3 (v 1) (v 3) (v 4) ≠ 0 := hmem 1 3 4 (by decide) (by decide) (by decide)
  have hg5 : det3 (v 0) (v 1) (v 5) ≠ 0 := hmem 0 1 5 (by decide) (by decide) (by decide)
  have ha6_0 : det3 (v 1) (v 3) (v 6) ≠ 0 := hmem 1 3 6 (by decide) (by decide) (by decide)
  have hb6_0 : det3 (v 0) (v 3) (v 6) ≠ 0 := hmem 0 3 6 (by decide) (by decide) (by decide)
  have hg6 : det3 (v 0) (v 1) (v 6) ≠ 0 := hmem 0 1 6 (by decide) (by decide) (by decide)
  -- Non-bases (the 7 Fano lines: zero determinants)
  have hL012 : det3 (v 0) (v 1) (v 2) = 0 := hnmem 0 1 2 (by decide) (by decide) (by decide)
  have hL034 : det3 (v 0) (v 3) (v 4) = 0 := hnmem 0 3 4 (by decide) (by decide) (by decide)
  have hL056 : det3 (v 0) (v 5) (v 6) = 0 := hnmem 0 5 6 (by decide) (by decide) (by decide)
  have hL135 : det3 (v 1) (v 3) (v 5) = 0 := hnmem 1 3 5 (by decide) (by decide) (by decide)
  have hL146 : det3 (v 1) (v 4) (v 6) = 0 := hnmem 1 4 6 (by decide) (by decide) (by decide)
  have hL236 : det3 (v 2) (v 3) (v 6) = 0 := hnmem 2 3 6 (by decide) (by decide) (by decide)
  have hL245 : det3 (v 2) (v 4) (v 5) = 0 := hnmem 2 4 5 (by decide) (by decide) (by decide)
  -- Cramer coordinates relative to the basis `(v 0, v 1, v 3)`
  let D := det3 (v 0) (v 1) (v 3)
  let a2 := det3 (v 2) (v 1) (v 3)
  let b2 := det3 (v 0) (v 2) (v 3)
  let a4 := det3 (v 4) (v 1) (v 3)
  let g4 := det3 (v 0) (v 1) (v 4)
  let b5 := det3 (v 0) (v 5) (v 3)
  let g5 := det3 (v 0) (v 1) (v 5)
  let a6 := det3 (v 6) (v 1) (v 3)
  let b6 := det3 (v 0) (v 6) (v 3)
  let g6 := det3 (v 0) (v 1) (v 6)
  have hb4_zero : det3 (v 0) (v 4) (v 3) = 0 := by rw [det3_swap23, hL034, neg_zero]
  have ha5_zero : det3 (v 5) (v 1) (v 3) = 0 := by
    have : det3 (v 5) (v 1) (v 3) = det3 (v 1) (v 3) (v 5) := by simp only [det3]; ring
    rw [this, hL135]
  have hv0 : (fun k => D * v 0 k) = (fun k => D * v 0 k + 0 * v 1 k + 0 * v 3 k) := by
    funext k; ring
  have hv1 : (fun k => D * v 1 k) = (fun k => 0 * v 0 k + D * v 1 k + 0 * v 3 k) := by
    funext k; ring
  have hv3 : (fun k => D * v 3 k) = (fun k => 0 * v 0 k + 0 * v 1 k + D * v 3 k) := by
    funext k; ring
  have hv2 : (fun k => D * v 2 k) = (fun k => a2 * v 0 k + b2 * v 1 k + 0 * v 3 k) := by
    funext k; rw [det3_cramer_col, hL012]
  have hv4 : (fun k => D * v 4 k) = (fun k => a4 * v 0 k + 0 * v 1 k + g4 * v 3 k) := by
    funext k; rw [det3_cramer_col, hb4_zero]
  have hv5 : (fun k => D * v 5 k) = (fun k => 0 * v 0 k + b5 * v 1 k + g5 * v 3 k) := by
    funext k; rw [det3_cramer_col, ha5_zero]
  have hv6 : (fun k => D * v 6 k) = (fun k => a6 * v 0 k + b6 * v 1 k + g6 * v 3 k) := by
    funext k; exact det3_cramer_col (v 0) (v 1) (v 3) (v 6) k
  -- Four determinant equations from `{0,5,6}`, `{1,4,6}`, `{2,3,6}`, `{2,4,5}`:
  have hE1 : D ^ 2 * (b5 * g6 - g5 * b6) = 0 := by
    have h := det3_scale_cube D (v 0) (v 5) (v 6)
    rw [hL056, mul_zero, hv0, hv5, hv6, det3_lincomb] at h
    convert h using 1; ring
  have hE2 : D ^ 2 * (a4 * g6 - g4 * a6) = 0 := by
    have h := det3_scale_cube D (v 1) (v 4) (v 6)
    rw [hL146, mul_zero, hv1, hv4, hv6, det3_lincomb] at h
    have h' : -(D ^ 2 * (a4 * g6 - g4 * a6)) = 0 := by convert h using 1; ring
    exact neg_eq_zero.mp h'
  have hE3 : D ^ 2 * (a2 * b6 - b2 * a6) = 0 := by
    have h := det3_scale_cube D (v 2) (v 3) (v 6)
    rw [hL236, mul_zero, hv2, hv3, hv6, det3_lincomb] at h
    have h' : -(D ^ 2 * (a2 * b6 - b2 * a6)) = 0 := by convert h using 1; ring
    exact neg_eq_zero.mp h'
  have hE4 : D * (a2 * b5 * g4 + b2 * a4 * g5) = 0 := by
    have h := det3_scale_cube D (v 2) (v 4) (v 5)
    rw [hL245, mul_zero, hv2, hv4, hv5, det3_lincomb] at h
    have h' : -(D * (a2 * b5 * g4 + b2 * a4 * g5)) = 0 := by convert h using 1; ring
    exact neg_eq_zero.mp h'
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have h1 : b5 * g6 = g5 * b6 := sub_eq_zero.mp ((mul_eq_zero.mp hE1).resolve_left hD2)
  have h2_eq : a4 * g6 = g4 * a6 := sub_eq_zero.mp ((mul_eq_zero.mp hE2).resolve_left hD2)
  have h3 : a2 * b6 = b2 * a6 := sub_eq_zero.mp ((mul_eq_zero.mp hE3).resolve_left hD2)
  have h4 : a2 * b5 * g4 + b2 * a4 * g5 = 0 := (mul_eq_zero.mp hE4).resolve_left hD
  -- Combine: `2 * (b2 * a4 * g5 * a6 * b6 * g6) = 0`.
  have hprod : (2 : K) * (b2 * a4 * g5 * a6 * b6 * g6) = 0 := by
    calc
      (2 : K) * (b2 * a4 * g5 * a6 * b6 * g6)
          = (b2 * a6) * (g5 * b6) * (a4 * g6) + b2 * a4 * g5 * (a6 * b6 * g6) := by ring
      _ = (a2 * b6) * (b5 * g6) * (g4 * a6) + b2 * a4 * g5 * (a6 * b6 * g6) := by
          rw [← h3, ← h1, ← h2_eq]
      _ = (a2 * b5 * g4 + b2 * a4 * g5) * (a6 * b6 * g6) := by ring
      _ = 0 := by rw [h4, zero_mul]
  have ha4_ne : a4 ≠ 0 := by
    have : a4 = det3 (v 1) (v 3) (v 4) := by simp only [a4, det3]; ring
    rw [this]; exact ha4_0
  have ha6_ne : a6 ≠ 0 := by
    have : a6 = det3 (v 1) (v 3) (v 6) := by simp only [a6, det3]; ring
    rw [this]; exact ha6_0
  have hb6_ne : b6 ≠ 0 := by
    have : b6 = -det3 (v 0) (v 3) (v 6) := by simp only [b6, det3]; ring
    rw [this]; exact neg_ne_zero.mpr hb6_0
  have hnz : b2 * a4 * g5 * a6 * b6 * g6 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb2 ha4_ne) hg5) ha6_ne)
      hb6_ne) hg6
  exact h2 ((mul_eq_zero.mp hprod).resolve_right hnz)

private theorem minorAt_three_eq_det3 {K : Type*} [CommRing K] {n : Nat}
    (A : Matrix (Fin 3) (Fin n) K) {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    minorAt A ({i, j, k} : Finset (Fin n)) =
      det3 (fun r => A r i) (fun r => A r j) (fun r => A r k) := by
  have hik : i < k := hij.trans hjk
  have hcard : ({i, j, k} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [ne_of_lt hjk]
    · simp [ne_of_lt hij, ne_of_lt hik]
  unfold minorAt
  simp only [hcard, ↓reduceDIte]
  rw [det3_eq_matrix_det]
  have hemb : ∀ x : Fin 3, ({i, j, k} : Finset (Fin n)).orderEmbOfFin hcard x = ![i, j, k] x := by
    let f : Fin 3 ↪o Fin n :=
      OrderEmbedding.ofStrictMono ![i, j, k] (by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all)
    have hrange : Set.range f = (({i, j, k} : Finset (Fin n)) : Set (Fin n)) := by
      ext y
      simp only [Set.mem_range, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have huniq := Finset.orderEmbOfFin_unique' hcard (f := f) (fun x => by
      have : f x ∈ Set.range f := ⟨x, rfl⟩
      rw [hrange] at this
      exact this)
    intro x
    have := congrArg (fun e => e x) huniq
    exact this.symm
  congr 1
  ext r c
  simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, hemb c]
  fin_cases c <;> rfl

/-- **Strict Separation `Dr(3, 7) ⊋ Trop_K(Gr(3, 7))` in Characteristic `≠ 2`
(`fano_not_in_tropGrassmannian_char_ne_two`):**
For every valuated field `(K, v)` with `(2 : K) ≠ 0` (in particular characteristic `0`),
the trivial valuation of `F_7` belongs to `Dr(3, 7)` yet does **not** belong to
`Trop_{(K, v)}(Gr(3, 7))`. -/
theorem fano_not_in_tropGrassmannian_char_ne_two {K : Type*} [Field K] {Γ : Type*}
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : MaxValuation K Γ) (h2 : (2 : K) ≠ 0) :
    InDressian 3 7 (trivialValuatedMatroid (Γ := Γ) fanoMatroid).val ∧
    ¬ InTropGrassmannian v 3 7 (trivialValuatedMatroid (Γ := Γ) fanoMatroid).val := by
  refine ⟨fano_in_dressian.1, ?_⟩
  rintro ⟨A, hA⟩
  apply fano_not_matrix_representable_char_ne_two h2 (fun col r => A r col)
  intro i j k hij hjk
  have hEq := hA ({i, j, k} : Finset (Fin 7))
  rw [minorAt_three_eq_det3 A hij hjk] at hEq
  dsimp only [trivialValuatedMatroid, fanoMatroid] at hEq
  constructor
  · intro hne
    by_contra hm
    simp only [hm, ↓reduceIte] at hEq
    exact v.ne_bot_of_ne_zero _ hne hEq.symm
  · intro hm hzero
    simp only [hm, ↓reduceIte, hzero, v.map_zero] at hEq
    exact WithBot.coe_ne_bot hEq

/-- Explicit `3 × 7` representation matrix of the Fano matroid `F_7` over `GF(2) = ZMod 2`,
assigning to each `j : Fin 7` the nonzero binary vector `(j + 1)` in `PG(2, 2)`. -/
def fanoZMod2Col : Fin 7 → Fin 3 → ZMod 2
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![1, 1, 0]
  | 3 => ![0, 0, 1]
  | 4 => ![1, 0, 1]
  | 5 => ![0, 1, 1]
  | 6 => ![1, 1, 1]

/-- **Honest Characteristic-`2` Fence (`fano_representable_over_zmod2`):**
Over `ZMod 2`, `fanoZMod2Col` realizes the exact basis family `fanoBases` (`det3 ≠ 0` iff basis),
demonstrating that `F_7` separates `Dr(3, 7)` from `Trop_K(Gr(3, 7))` specifically when
`char K ≠ 2` (and is realizable over `GF(2)`). -/
theorem fano_representable_over_zmod2 :
    ∀ i j k : Fin 7, i < j → j < k →
      (det3 (fanoZMod2Col i) (fanoZMod2Col j) (fanoZMod2Col k) ≠ 0 ↔
        ({i, j, k} : Finset (Fin 7)) ∈ fanoBases) := by
  decide

/-- The trivial valuation of the Vámos matroid `V_8` lies in the Dressian `Dr(4, 8)` and
satisfies all 3-term tropical Plücker relations. -/
theorem vamos_in_dressian {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] :
    InDressian 4 8 (trivialValuatedMatroid (Γ := Γ) vamosMatroid).val ∧
    SatisfiesTropPlucker3 4 (trivialValuatedMatroid (Γ := Γ) vamosMatroid).val := by
  let M := trivialValuatedMatroid (Γ := Γ) vamosMatroid
  exact ⟨⟨M.nonempty, M.homog, M.exchange⟩, M.satisfiesTropPlucker3⟩

/-- Choice-free kernel check: every `3`-element subset of `Fin 8` is contained in some basis of
the Vámos matroid `V_8` (equivalently, `V_8` has no circuits of size `≤ 3`). -/
theorem vamos_every_triple_indep_decide :
    ∀ i j k : Fin 8, ∃ b ∈ vamosBasesList,
      listSetMem i b = true ∧ listSetMem j b = true ∧ listSetMem k b = true := by
  decide

private theorem vamos_every_le3_indep (S : Finset (Fin 8)) (hS : S.card ≤ 3) :
    vamosMatroid.IsIndep S := by
  have h1 : ∃ i j k : Fin 8, S ⊆ {i, j, k} := by
    have hlt : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases hlt with h0 | h1 | h2 | h3
    · rw [Finset.card_eq_zero.mp h0]; exact ⟨0, 0, 0, Finset.empty_subset _⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨a, a, a, by simp⟩
    · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
      exact ⟨a, b, b, by intro x hx; simp_all⟩
    · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp h3
      exact ⟨a, b, c, Finset.Subset.refl _⟩
  obtain ⟨i, j, k, hsub⟩ := h1
  obtain ⟨b, hb, hi, hj, hk⟩ := vamos_every_triple_indep_decide i j k
  refine ⟨b.toFinset, List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb, rfl⟩), ?_⟩
  intro x hx
  rcases Finset.mem_insert.mp (hsub hx) with rfl | hx1
  · exact (listSetMem_iff x b).mp hi
  · rcases Finset.mem_insert.mp hx1 with rfl | hx2
    · exact (listSetMem_iff x b).mp hj
    · rw [Finset.mem_singleton.mp hx2]
      exact (listSetMem_iff k b).mp hk

private theorem minorAt_ne_zero_iff_cols_linIndep {K : Type*} [Field K] {r n : Nat}
    (A : Matrix (Fin r) (Fin n) K) (B : Finset (Fin n)) (hB : B.card = r) :
    minorAt A B ≠ 0 ↔ LinearIndependent K (fun i : Fin r => fun row : Fin r =>
      A row (B.orderEmbOfFin hB i)) := by
  unfold minorAt
  simp only [hB, ↓reduceDIte]
  let M : Matrix (Fin r) (Fin r) K := A.submatrix id (B.orderEmbOfFin hB)
  constructor
  · intro hdet
    have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
    exact Matrix.linearIndependent_cols_of_isUnit hu
  · intro hli hdet
    have hinj : Function.Injective M.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hmv
      have hsum : ∑ j : Fin r, v j • (fun row : Fin r => M row j) = 0 := by
        ext row
        have hrow := congrFun hmv row
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hrow
      exact funext (Fintype.linearIndependent_iff.mp hli v hsum)
    have hsurj : Function.Surjective M.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
    let e : (Fin r → K) ≃ₗ[K] (Fin r → K) := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, hsurj⟩
    let N : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => e.symm (Pi.single j 1) i
    have hMN : M * N = 1 := by
      ext i j
      have happ : M.mulVec (e.symm (Pi.single j 1)) i = (Pi.single j (1 : K) : Fin r → K) i :=
        congrFun (e.apply_symm_apply (Pi.single j 1)) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, N, Matrix.one_apply, Pi.single_apply,
        eq_comm] using happ
    have hdet1 : (M * N).det = 1 := by rw [hMN, Matrix.det_one]
    rw [Matrix.det_mul, hdet, zero_mul] at hdet1
    exact zero_ne_one hdet1

private theorem vamos_rankOf_eq_card_of_le3 (S : Finset (Fin 8)) (hS : S.card ≤ 3) :
    vamosMatroid.rankOf S = S.card := by
  apply le_antisymm (vamosMatroid.rankOf_le_card S)
  obtain ⟨B, hB, hSB⟩ := vamos_every_le3_indep S hS
  unfold FinMatroid.rankOf
  have heq : (S ∩ B).card = S.card := by rw [Finset.inter_eq_left.mpr hSB]
  rw [← heq]
  exact Finset.le_sup (f := fun B => (S ∩ B).card) hB

private theorem vamos_rankOf_eq_four_iff (S : Finset (Fin 8)) :
    vamosMatroid.rankOf S = 4 ↔ ∃ B ∈ vamosMatroid.bases, B ⊆ S := by
  constructor
  · intro h4
    unfold FinMatroid.rankOf at h4
    obtain ⟨B, hB, hBmax⟩ := Finset.exists_mem_eq_sup vamosMatroid.bases vamosMatroid.nonempty
      (fun B => (S ∩ B).card)
    rw [h4] at hBmax
    have hBcard : B.card = 4 := vamosMatroid.homog B hB
    have hsub : S ∩ B ⊆ B := Finset.inter_subset_right
    have heq : S ∩ B = B := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨B, hB, heq ▸ Finset.inter_subset_left⟩
  · rintro ⟨B, hB, hBS⟩
    apply le_antisymm (vamosMatroid.rankOf_le_rank S)
    unfold FinMatroid.rankOf
    have hB4 : B.card = 4 := vamosMatroid.homog B hB
    have heq : (S ∩ B).card = 4 := by rw [Finset.inter_eq_right.mpr hBS, hB4]
    change 4 ≤ vamosMatroid.bases.sup fun B => (S ∩ B).card
    rw [← heq]
    exact Finset.le_sup (f := fun B => (S ∩ B).card) hB

/-- **Universal Characteristic-Free Separation `Dr(4, 8) ⊋ Trop_K(Gr(4, 8))`
(`vamos_not_in_tropGrassmannian_any_field`):**
Over **every** valuated field `(K, v)` of **any characteristic** (including characteristic `2`),
the trivial valuation of the Vámos matroid `V_8` belongs to `Dr(4, 8)` yet does **not** belong
to `Trop_{(K, v)}(Gr(4, 8))`. -/
theorem vamos_not_in_tropGrassmannian_any_field {K : Type*} [Field K] {Γ : Type*}
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : MaxValuation K Γ) :
    InDressian 4 8 (trivialValuatedMatroid (Γ := Γ) vamosMatroid).val ∧
    ¬ InTropGrassmannian v 4 8 (trivialValuatedMatroid (Γ := Γ) vamosMatroid).val := by
  classical
  refine ⟨vamos_in_dressian.1, ?_⟩
  rintro ⟨A, hA⟩
  let w : Fin 8 → (Fin 4 → K) := fun j row => A row j
  have hminor_iff : ∀ B : Finset (Fin 8), minorAt A B ≠ 0 ↔ B ∈ vamosMatroid.bases := by
    intro B
    have hEq := hA B
    dsimp only [trivialValuatedMatroid] at hEq
    constructor
    · intro hne
      by_contra hm
      simp only [hm, ↓reduceIte] at hEq
      exact v.ne_bot_of_ne_zero _ hne hEq.symm
    · intro hm hzero
      simp only [hm, ↓reduceIte, hzero, v.map_zero] at hEq
      exact WithBot.coe_ne_bot hEq
  -- Prove `w` linearly represents `vamosMatroid` in `Fin 4 → K`, contradicting `vamos_not_linear_representable`.
  apply vamos_not_linear_representable K (Fin 4 → K) w
  intro S
  have hbasis_li : ∀ B ∈ vamosMatroid.bases,
      LinearIndependent K (fun i : B => w i.val) := by
    intro B hB
    have hB4 : B.card = 4 := vamosMatroid.homog B hB
    have hli := (minorAt_ne_zero_iff_cols_linIndep A B hB4).mp ((hminor_iff B).mpr hB)
    let e : B ≃ Fin 4 :=
      (Equiv.ofBijective (fun i : Fin 4 => (⟨B.orderEmbOfFin hB4 i,
        Finset.orderEmbOfFin_mem B hB4 i⟩ : B))
        ⟨fun a b h => (B.orderEmbOfFin hB4).injective (congrArg Subtype.val h),
         fun ⟨x, hx⟩ => by
           have hmem : x ∈ Set.range (B.orderEmbOfFin hB4) := by
             rw [Finset.range_orderEmbOfFin]; exact hx
           obtain ⟨i, hi⟩ := hmem
           exact ⟨i, Subtype.ext hi⟩⟩).symm
    have hcomp : (fun i : B => w i.val) =
        (fun i : Fin 4 => fun row : Fin 4 => A row (B.orderEmbOfFin hB4 i)) ∘ e := by
      funext ⟨x, hx⟩
      have hspec : (B.orderEmbOfFin hB4 (e ⟨x, hx⟩)) = x := by
        have := e.symm_apply_apply ⟨x, hx⟩
        exact congrArg Subtype.val this
      simp [w, hspec]
    rw [hcomp]
    exact hli.comp e e.injective
  have hindep_finrank : ∀ I : Finset (Fin 8), vamosMatroid.IsIndep I →
      Module.finrank K ↥(Submodule.span K (w '' (I : Set (Fin 8)))) = I.card := by
    intro I ⟨B, hB, hIB⟩
    have hliB := hbasis_li B hB
    have hliI : LinearIndependent K (fun i : I => w i.val) :=
      hliB.comp (fun i : I => (⟨i.val, hIB i.2⟩ : B))
        (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
    have hrange : Set.range (fun i : I => w i.val) = w '' (I : Set (Fin 8)) := by
      ext y; simp
    rw [← hrange, finrank_span_eq_card hliI, Fintype.card_coe]
  by_cases hS3 : S.card ≤ 3
  · rw [vamos_rankOf_eq_card_of_le3 S hS3]
    exact hindep_finrank S (vamos_every_le3_indep S hS3)
  · -- `|S| ≥ 4`: either `S` contains a basis (rank 4) or every 4-subset has `det = 0` (rank 3).
    by_cases hexB : ∃ B ∈ vamosMatroid.bases, B ⊆ S
    · obtain ⟨B, hB, hBS⟩ := hexB
      have hr4 : vamosMatroid.rankOf S = 4 := (vamos_rankOf_eq_four_iff S).mpr ⟨B, hB, hBS⟩
      rw [hr4]
      apply le_antisymm
      · exact (Submodule.finrank_le _).trans_eq (by simp)
      · have hle : Submodule.span K (w '' (B : Set (Fin 8))) ≤
            Submodule.span K (w '' (S : Set (Fin 8))) :=
          Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hBS))
        have hB4 : B.card = 4 := vamosMatroid.homog B hB
        calc
          4 = B.card := hB4.symm
          _ = Module.finrank K ↥(Submodule.span K (w '' (B : Set (Fin 8)))) :=
              (hindep_finrank B ⟨B, hB, Finset.Subset.refl _⟩).symm
          _ ≤ Module.finrank K ↥(Submodule.span K (w '' (S : Set (Fin 8)))) :=
              Submodule.finrank_mono hle
    · -- No basis in `S`, while `|S| ≥ 4` gives a 3-subset `T ⊆ S`.
      obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S.card)
      have hr_ge3 : 3 ≤ vamosMatroid.rankOf S := by
        calc
          3 = T.card := hT3.symm
          _ = vamosMatroid.rankOf T := (vamos_rankOf_eq_card_of_le3 T (by omega)).symm
          _ ≤ vamosMatroid.rankOf S := vamosMatroid.rankOf_mono hTS
      have hr_le4 : vamosMatroid.rankOf S ≤ 4 := vamosMatroid.rankOf_le_rank S
      have hr_ne4 : vamosMatroid.rankOf S ≠ 4 := fun h4 =>
        hexB ((vamos_rankOf_eq_four_iff S).mp h4)
      have hr3 : vamosMatroid.rankOf S = 3 := by omega
      rw [hr3]
      apply le_antisymm
      · -- If `finrank ≥ 4`, there exist 4 linearly independent vectors in `w '' S`, forming a basis!
        by_contra hgt
        have h4 : Module.finrank K ↥(Submodule.span K (w '' (S : Set (Fin 8)))) = 4 := by
          have hle4 : Module.finrank K ↥(Submodule.span K (w '' (S : Set (Fin 8)))) ≤ 4 :=
            (Submodule.finrank_le _).trans_eq (by simp)
          omega
        have htop : Submodule.span K (w '' (S : Set (Fin 8))) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [h4, Module.finrank_pi, Fintype.card_fin])
        obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (w '' (S : Set (Fin 8)))
        have hb_fin : b.Finite := Set.Finite.subset (Set.Finite.image w (Finset.finite_toSet S)) hb_sub
        have hb_card : hb_fin.toFinset.card = 4 := by
          have : Fintype b := hb_fin.fintype
          have hfr : Module.finrank K ↥(Submodule.span K b) = 4 := by
            rw [hb_span, htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
          have hfr' := finrank_span_eq_card hb_li
          rw [Subtype.range_coe, hfr, ← Set.Finite.card_toFinset hb_fin] at hfr'
          exact hfr'.symm
        -- Pull back `hb_fin.toFinset` to a 4-subset `B ⊆ S` on which `w` is injective.
        have hchoose : ∀ y ∈ hb_fin.toFinset, ∃ x ∈ S, w x = y := fun y hy => by
          have hy' : y ∈ w '' (S : Set (Fin 8)) := hb_sub (hb_fin.mem_toFinset.mp hy)
          obtain ⟨x, hx, hxy⟩ := hy'
          exact ⟨x, Finset.mem_coe.mp hx, hxy⟩
        let g : Finset (Fin 8) := hb_fin.toFinset.attach.image fun y =>
          Classical.choose (hchoose y.1 y.2)
        have hg_sub : g ⊆ S := by
          intro x hx
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
          exact (Classical.choose_spec (hchoose y.1 y.2)).1
        have hg_card : g.card = 4 := by
          have hinj : Set.InjOn (fun y : hb_fin.toFinset => Classical.choose (hchoose y.1 y.2))
              (hb_fin.toFinset.attach : Set hb_fin.toFinset) := by
            intro y₁ _ y₂ _ heq
            dsimp only at heq
            have h1 := (Classical.choose_spec (hchoose y₁.1 y₁.2)).2
            have h2 := (Classical.choose_spec (hchoose y₂.1 y₂.2)).2
            exact Subtype.ext (by rw [← h1, heq, h2])
          rw [Finset.card_image_of_injOn hinj, Finset.card_attach, hb_card]
        -- `w` on `g` is linearly independent, so `minorAt A g ≠ 0`, hence `g ∈ vamosMatroid.bases`!
        have hli_g : LinearIndependent K (fun i : Fin 4 => fun row : Fin 4 =>
            A row (g.orderEmbOfFin hg_card i)) := by
          have hmap : ∀ i : Fin 4, w (g.orderEmbOfFin hg_card i) ∈ b := by
            intro i
            have hm : g.orderEmbOfFin hg_card i ∈ g := Finset.orderEmbOfFin_mem g hg_card i
            obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hm
            rw [← hy, (Classical.choose_spec (hchoose y.1 y.2)).2]
            exact hb_fin.mem_toFinset.mp y.2
          have hinj_w : Function.Injective (fun i : Fin 4 => (⟨w (g.orderEmbOfFin hg_card i),
              hmap i⟩ : b)) := by
            intro i₁ i₂ heq
            have h1 : g.orderEmbOfFin hg_card i₁ ∈ g := Finset.orderEmbOfFin_mem g hg_card i₁
            have h2 : g.orderEmbOfFin hg_card i₂ ∈ g := Finset.orderEmbOfFin_mem g hg_card i₂
            obtain ⟨y₁, _, hy₁⟩ := Finset.mem_image.mp h1
            obtain ⟨y₂, _, hy₂⟩ := Finset.mem_image.mp h2
            have hwy : y₁.1 = y₂.1 := by
              have hval : w (g.orderEmbOfFin hg_card i₁) = w (g.orderEmbOfFin hg_card i₂) :=
                congrArg Subtype.val heq
              rw [← hy₁, ← hy₂, (Classical.choose_spec (hchoose y₁.1 y₁.2)).2,
                (Classical.choose_spec (hchoose y₂.1 y₂.2)).2] at hval
              exact hval
            have hy_eq : y₁ = y₂ := Subtype.ext hwy
            have hg_eq : g.orderEmbOfFin hg_card i₁ = g.orderEmbOfFin hg_card i₂ := by
              rw [← hy₁, ← hy₂, hy_eq]
            exact (g.orderEmbOfFin hg_card).injective hg_eq
          exact hb_li.comp (fun i : Fin 4 => ⟨w (g.orderEmbOfFin hg_card i), hmap i⟩) hinj_w
        have hg_base : g ∈ vamosMatroid.bases :=
          (hminor_iff g).mp ((minorAt_ne_zero_iff_cols_linIndep A g hg_card).mpr hli_g)
        exact hexB ⟨g, hg_base, hg_sub⟩
      · have hle : Submodule.span K (w '' (T : Set (Fin 8))) ≤
            Submodule.span K (w '' (S : Set (Fin 8))) :=
          Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hTS))
        calc
          3 = T.card := hT3.symm
          _ = Module.finrank K ↥(Submodule.span K (w '' (T : Set (Fin 8)))) :=
              (hindep_finrank T (vamos_every_le3_indep T (by omega))).symm
          _ ≤ Module.finrank K ↥(Submodule.span K (w '' (S : Set (Fin 8)))) :=
              Submodule.finrank_mono hle

end DressianVsTropGrassmannian

/-! ## Section 5: Tropical & Ordinary Convexity Combined — Polytropes (`Joswig–Kulas '10`) -/

section Polytropes

/-- Max-plus tropical convexity for a set `P ⊆ ℚ^n`: closed under tropical affine combinations
`i ↦ max (x i + λ) (y i + μ)`. -/
def IsTropConvex {n : Nat} (P : Set (Fin n → ℚ)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ lam mu : ℚ, (fun i => max (x i + lam) (y i + mu)) ∈ P

/-- Ordinary rational convexity for a set `P ⊆ ℚ^n`: closed under `t • x + (1 - t) • y` for
`0 ≤ t ≤ 1`. -/
def IsOrdConvex {n : Nat} (P : Set (Fin n → ℚ)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ t : ℚ, 0 ≤ t → t ≤ 1 →
    (fun i => t * x i + (1 - t) * y i) ∈ P

/-- A **polytrope** (`Joswig–Kulas '10`): a subset of `ℚ^n` that is simultaneously max-plus
tropically convex and ordinarily convex. -/
def IsPolytrope {n : Nat} (P : Set (Fin n → ℚ)) : Prop :=
  IsTropConvex P ∧ IsOrdConvex P

/-- Potential polytope (alcoved polytope) associated with a difference-bound matrix
`d : Fin n → Fin n → ℚ`: `{x : Fin n → ℚ | ∀ i j, x i - x j ≤ d i j}`. -/
def potentialPolytope {n : Nat} (d : Fin n → Fin n → ℚ) : Set (Fin n → ℚ) :=
  {x | ∀ i j : Fin n, x i - x j ≤ d i j}

/-- **Joswig–Kulas Polytrope Characterization (`potentialPolytope_isPolytrope`):**
Every weighted-digraph potential polytope `{x | ∀ i j, x i - x j ≤ d i j}` is simultaneously
max-plus tropically convex and ordinarily convex (hence a polytrope). -/
theorem potentialPolytope_isPolytrope {n : Nat} (d : Fin n → Fin n → ℚ) :
    IsPolytrope (potentialPolytope d) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy lam mu i j
    have h1 : x i + lam - max (x j + lam) (y j + mu) ≤ d i j := by
      have hle : x j + lam ≤ max (x j + lam) (y j + mu) := le_max_left _ _
      have hxd := hx i j
      linarith
    have h2 : y i + mu - max (x j + lam) (y j + mu) ≤ d i j := by
      have hle : y j + mu ≤ max (x j + lam) (y j + mu) := le_max_right _ _
      have hyd := hy i j
      linarith
    rcases le_total (x i + lam) (y i + mu) with h | h
    · dsimp only; rw [max_eq_right h]; exact h2
    · dsimp only; rw [max_eq_left h]; exact h1
  · intro x hx y hy t ht0 ht1 i j
    have hxd := hx i j
    have hyd := hy i j
    have h1t : 0 ≤ 1 - t := by linarith
    have hmul1 : t * (x i - x j) ≤ t * d i j := mul_le_mul_of_nonneg_left hxd ht0
    have hmul2 : (1 - t) * (y i - y j) ≤ (1 - t) * d i j := mul_le_mul_of_nonneg_left hyd h1t
    linarith

end Polytropes

/-! ## Section 6: Choice-Free `decide` Witnesses -/

section ChoiceFreeWitnesses

/-- Bit-membership predicate for `4`-bit subset masks (`m : Fin 16`, element `i : Fin 4`). -/
def bitMem4 (i : Fin 4) (m : Fin 16) : Bool :=
  (m.val / 2 ^ i.val) % 2 == 1

/-- Computable `ℤ`-valued bitmask table for a nontrivial (non-constant) rank-`2` valuated matroid
on `U_{2, 4}` (`{0,1}↦3, {2,3}↦12, {0,2}↦5, {1,3}↦10, {0,3}↦9, {1,2}↦6`), returning `-1` outside
rank-`2` subsets; tropical Plücker sums are `(8, 8, 3)`, attaining the maximum `8` twice. -/
def u24NontrivMask (m : Fin 16) : Int :=
  match m.val with
  | 3 => 4
  | 12 => 4
  | 5 => 4
  | 10 => 4
  | 9 => 1
  | 6 => 2
  | _ => -1

/-- Computable bitmask table on `U_{2, 4}` with unique Plücker maximum `9 > max(6, 5)`:
`{0,1}↦5, {2,3}↦4, {0,2}↦3, {1,3}↦3, {0,3}↦2, {1,2}↦3`, returning `-1` outside rank-`2` subsets. -/
def u24BadMask (m : Fin 16) : Int :=
  match m.val with
  | 3 => 5
  | 12 => 4
  | 5 => 3
  | 10 => 3
  | 9 => 2
  | 6 => 3
  | _ => -1

/-- Strictly choice-free `decide` witness (`[propext]` only, zero `Classical.choice`) verifying
that `u24NontrivMask` is a genuine non-constant rank-`2` valuated matroid obeying symmetric
exchange across all pairs of bases in `Fin 16`, while `u24BadMask` violates the 3-term tropical
Plücker relation (`5 + 4 > max(3 + 3, 2 + 3)`). -/
theorem witness_u24_valmat_vs_violation_decide :
    (u24NontrivMask ⟨3, by decide⟩ ≠ u24NontrivMask ⟨9, by decide⟩) ∧
    (∀ X Y : Fin 16, 0 ≤ u24NontrivMask X → 0 ≤ u24NontrivMask Y →
      ∀ i : Fin 4, bitMem4 i X = true → bitMem4 i Y = false →
        ∃ j : Fin 4, bitMem4 j Y = true ∧ bitMem4 j X = false ∧
          0 ≤ u24NontrivMask ⟨(X.val - 2 ^ i.val + 2 ^ j.val) % 16, Nat.mod_lt _ (by decide)⟩ ∧
          0 ≤ u24NontrivMask ⟨(Y.val - 2 ^ j.val + 2 ^ i.val) % 16, Nat.mod_lt _ (by decide)⟩ ∧
          u24NontrivMask X + u24NontrivMask Y ≤
            u24NontrivMask ⟨(X.val - 2 ^ i.val + 2 ^ j.val) % 16, Nat.mod_lt _ (by decide)⟩ +
            u24NontrivMask ⟨(Y.val - 2 ^ j.val + 2 ^ i.val) % 16, Nat.mod_lt _ (by decide)⟩) ∧
    (¬ (u24BadMask ⟨3, by decide⟩ + u24BadMask ⟨12, by decide⟩ ≤
      max (u24BadMask ⟨5, by decide⟩ + u24BadMask ⟨10, by decide⟩)
          (u24BadMask ⟨9, by decide⟩ + u24BadMask ⟨6, by decide⟩))) := by
  decide

/-- Strictly choice-free `decide` witness (`[propext]` only, zero `Classical.choice`) bundling
the `U_{2,4}` nontrivial valuated matroid vs. Plücker violation separation together with `V_8`
uniform `3`-subset independence. -/
theorem witness_dress_wenzel_choice_free :
    (u24NontrivMask ⟨3, by decide⟩ ≠ u24NontrivMask ⟨9, by decide⟩) ∧
    (∀ X Y : Fin 16, 0 ≤ u24NontrivMask X → 0 ≤ u24NontrivMask Y →
      ∀ i : Fin 4, bitMem4 i X = true → bitMem4 i Y = false →
        ∃ j : Fin 4, bitMem4 j Y = true ∧ bitMem4 j X = false ∧
          0 ≤ u24NontrivMask ⟨(X.val - 2 ^ i.val + 2 ^ j.val) % 16, Nat.mod_lt _ (by decide)⟩ ∧
          0 ≤ u24NontrivMask ⟨(Y.val - 2 ^ j.val + 2 ^ i.val) % 16, Nat.mod_lt _ (by decide)⟩ ∧
          u24NontrivMask X + u24NontrivMask Y ≤
            u24NontrivMask ⟨(X.val - 2 ^ i.val + 2 ^ j.val) % 16, Nat.mod_lt _ (by decide)⟩ +
            u24NontrivMask ⟨(Y.val - 2 ^ j.val + 2 ^ i.val) % 16, Nat.mod_lt _ (by decide)⟩) ∧
    (¬ (u24BadMask ⟨3, by decide⟩ + u24BadMask ⟨12, by decide⟩ ≤
      max (u24BadMask ⟨5, by decide⟩ + u24BadMask ⟨10, by decide⟩)
          (u24BadMask ⟨9, by decide⟩ + u24BadMask ⟨6, by decide⟩))) ∧
    (∀ i j k : Fin 8, ∃ b ∈ vamosBasesList,
      listSetMem i b = true ∧ listSetMem j b = true ∧ listSetMem k b = true) :=
  ⟨witness_u24_valmat_vs_violation_decide.1,
   witness_u24_valmat_vs_violation_decide.2.1,
   witness_u24_valmat_vs_violation_decide.2.2,
   vamos_every_triple_indep_decide⟩

end ChoiceFreeWitnesses

end PNP.DressWenzel92ValuatedMatroidCore
