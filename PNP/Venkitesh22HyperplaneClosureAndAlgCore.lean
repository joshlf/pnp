/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.DY22ExactHyperplaneCoverCore
import PNP.Venkitesh22BooleanCubeClosureCore

/-!
# Combinatorial Closures, `Algorithm 1`, and Nontrivial/Proper Covers on `{0, 1}^n` (Venkitesh 2022)

This module formalizes the combinatorial closure operator `L̄_{n, d}`, linear-time `Algorithm 1`,
constructive hyperplane witnesses (`Lemma 4.1(b)`), and the main nontrivial/proper cover theorems
(`Theorems 1.4, 1.5, 1.7, 1.10`) for S. Venkitesh, *"Covering Symmetric Sets of the Boolean Cube by
Affine Hyperplanes"*, *The Electronic Journal of Combinatorics* **29**(2):P2.49 (2022)
(`https://doi.org/10.37236/10600`), `arXiv:2107.10385v2`.

## Main Components

1. **Combinatorial Operators `L_{[a, b], d}` and `L̄_{[a, b], d}` (`Section 1`):**
   - `lStepInterval`, `lBarInterval`, `lStep`, `lBar`, stabilization and fixed-point theorems,
     sorted-element formula `lStepInterval_eq_sorted_intervals`, `obs3_4_and_3_6_powersetCard_eq`
     (`Observations 3.4, 3.6`), `prop3_7_bar_recursion` (`Proposition 3.7`), and repaired total
     `alg1LBar` (`Algorithm 1` with explicit `d = 0` base guard), plus `lBar_subset_zStarClosure`.
2. **`(d, i)`-Admitting Sets & Constructive `Lemma 4.1(b)` (`Section 2`):**
   - `IsAdmittingPair`, `IsDAdmitting`, `minAdmitting`, `lemma3_8_admitting_iff` (`Lemma 3.8`),
     `prop1_8_lBar_char` (`Proposition 1.8`), `maxTruncContained`, pointwise hyperplane cover
     `swapPairHyperplanes` (`Lemma 4.1(b)` bypassing linear-algebraic dimension counting), and
     fixed-length witness vector `canonWitnessVec` (`(10)^i 1^{j-i} 0^{n-i-j}` of exact length `n`).
3. **Master Closure & Cover Theorems (`Section 3`):**
   - `theorem1_7_and_1_10_closures_eq` (`h-cl = h*-cl = Z-cl = Z*-cl = L̄`) and
     `theorem1_4_and_1_5_cube_covers` (`HC_n = PC_n = min {d : d-admitting}` and
     `PHC_n = PPC_n = |E| - max {i ≤ ⌊n/2⌋ : T_{n, i} ⊆ E}`).
-/

set_option autoImplicit false

namespace PNP.Venkitesh22HyperplaneClosureAndAlgCore

open scoped BigOperators
open Finset MvPolynomial PNP.DY22ExactHyperplaneCoverCore PNP.Venkitesh22BooleanCubeClosureCore

/-! ## Section 1: Operators `L_{[a, b], d}`, `L̄_{[a, b], d}`, `Obs 3.4/3.6`, & `Algorithm 1` -/

/-- One step of the combinatorial closure operator `L_{[a, b], d}` on `E ⊆ [a, b]`:
adjoins `[a, t_{s-d}]` and `[t_{d+1}, b]` whenever `|E| ≥ d + 1`, formulated uniformly via
upper/lower tail counts `(E.filter (k ≤ ·)).card ≥ d + 1` and `(E.filter (· ≤ k)).card ≥ d + 1`. -/
def lStepInterval (a b d : ℕ) (E : Finset ℕ) : Finset ℕ :=
  (Finset.Icc a b).filter fun k =>
    k ∈ E ∨ d + 1 ≤ (E.filter (k ≤ ·)).card ∨ d + 1 ≤ (E.filter (· ≤ k)).card

/-- Boolean-cube closure step `L_{n, d} := L_{[0, n], d}`. -/
def lStep (n d : ℕ) (E : Finset ℕ) : Finset ℕ :=
  lStepInterval 0 n d E

/-- Iterated combinatorial closure `L̄_{[a, b], d}(E) := (L_{[a, b], d})^{b - a + 1}(E)`. -/
def lBarInterval (a b d : ℕ) (E : Finset ℕ) : Finset ℕ :=
  (lStepInterval a b d)^[b - a + 1] E

/-- Boolean-cube iterated combinatorial closure `L̄_{n, d} := L̄_{[0, n], d}`. -/
def lBar (n d : ℕ) (E : Finset ℕ) : Finset ℕ :=
  lBarInterval 0 n d E

/-- Membership characterization for `lStepInterval`. -/
@[simp] theorem mem_lStepInterval {a b d : ℕ} {E : Finset ℕ} {k : ℕ} :
    k ∈ lStepInterval a b d E ↔
      a ≤ k ∧ k ≤ b ∧
      (k ∈ E ∨ d + 1 ≤ (E.filter (k ≤ ·)).card ∨ d + 1 ≤ (E.filter (· ≤ k)).card) := by
  simp [lStepInterval, Finset.mem_Icc, and_assoc]

/-- `lStepInterval a b d E ⊆ [a, b]`. -/
theorem lStepInterval_subset_Icc (a b d : ℕ) (E : Finset ℕ) :
    lStepInterval a b d E ⊆ Finset.Icc a b :=
  Finset.filter_subset _ _

/-- `lStep n d E ⊆ Finset.range (n + 1)`. -/
theorem lStep_subset_range (n d : ℕ) (E : Finset ℕ) :
    lStep n d E ⊆ Finset.range (n + 1) := by
  intro k hk
  have hI := lStepInterval_subset_Icc 0 n d E hk
  rw [Finset.mem_Icc] at hI
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hI.2)

/-- Inflationary property: `E ⊆ [a, b] → E ⊆ L_{[a, b], d}(E)`. -/
theorem subset_lStepInterval {a b d : ℕ} {E : Finset ℕ} (hE : E ⊆ Finset.Icc a b) :
    E ⊆ lStepInterval a b d E := by
  intro k hk
  have hI := Finset.mem_Icc.mp (hE hk)
  exact mem_lStepInterval.mpr ⟨hI.1, hI.2, Or.inl hk⟩

/-- Monotonicity of `lStepInterval a b d` in `E`. -/
theorem lStepInterval_mono {a b d : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B) :
    lStepInterval a b d A ⊆ lStepInterval a b d B := by
  intro k hk
  rw [mem_lStepInterval] at hk ⊢
  refine ⟨hk.1, hk.2.1, ?_⟩
  rcases hk.2.2 with hmem | hge | hle
  · exact Or.inl (hAB hmem)
  · right; left
    exact hge.trans (Finset.card_le_card (Finset.filter_subset_filter _ hAB))
  · right; right
    exact hle.trans (Finset.card_le_card (Finset.filter_subset_filter _ hAB))

/-- On `E ⊆ [a, b]` with `|E| ≤ d`, `L_{[a, b], d}(E) = E`. -/
theorem lStepInterval_eq_self_of_card_le {a b d : ℕ} {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc a b) (hcard : E.card ≤ d) : lStepInterval a b d E = E := by
  apply Finset.Subset.antisymm _ (subset_lStepInterval hE)
  intro k hk
  rw [mem_lStepInterval] at hk
  rcases hk.2.2 with hmem | hge | hle
  · exact hmem
  · have := (Finset.card_filter_le E (k ≤ ·)).trans hcard
    omega
  · have := (Finset.card_filter_le E (· ≤ k)).trans hcard
    omega

/-- `lStepInterval a b d ∅ = ∅`. -/
@[simp] theorem lStepInterval_empty (a b d : ℕ) : lStepInterval a b d ∅ = ∅ := by
  ext k
  simp [mem_lStepInterval]

/-- `lStepInterval a b 0 E = [a, b]` for any nonempty `E ⊆ [a, b]`. -/
theorem lStepInterval_zero_of_nonempty {a b : ℕ} {E : Finset ℕ}
    (_hE : E ⊆ Finset.Icc a b) (hne : E.Nonempty) : lStepInterval a b 0 E = Finset.Icc a b := by
  apply Finset.Subset.antisymm (lStepInterval_subset_Icc a b 0 E)
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [mem_lStepInterval]
  refine ⟨hk.1, hk.2, ?_⟩
  rcases hne with ⟨t, ht⟩
  by_cases hkt : k ≤ t
  · right; left
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hkt⟩⟩
  · right; right
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, by omega⟩⟩

/-- When `E ⊆ [a, b]` and `d ≥ b - a`, `L_{[a, b], d}(E) = E`. -/
theorem lStepInterval_eq_self_of_le_deg {a b d : ℕ} {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc a b) (hd : b - a ≤ d) : lStepInterval a b d E = E := by
  by_cases hfull : E = Finset.Icc a b
  · subst hfull
    exact Finset.Subset.antisymm (lStepInterval_subset_Icc a b d _)
      (subset_lStepInterval (Finset.Subset.refl _))
  · have hss : E ⊂ Finset.Icc a b := Finset.ssubset_iff_subset_ne.mpr ⟨hE, hfull⟩
    have hlt : E.card < (Finset.Icc a b).card := Finset.card_lt_card hss
    have hcard_Icc : (Finset.Icc a b).card ≤ b - a + 1 := by
      rw [Nat.card_Icc]
      omega
    exact lStepInterval_eq_self_of_card_le hE (by omega)

/-- Equivalence with sorted-enumeration intervals `[a, t_{s-d}] ∪ E ∪ [t_{d+1}, b]` when
`E ⊆ [a, b]` and `d + 1 ≤ E.card`. -/
theorem lStepInterval_eq_sorted_intervals {a b d : ℕ} {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc a b) (hcard : d + 1 ≤ E.card) :
    let e := E.orderEmbOfFin rfl
    lStepInterval a b d E =
      Finset.Icc a (e ⟨E.card - d - 1, by omega⟩) ∪ E ∪
        Finset.Icc (e ⟨d, by omega⟩) b := by
  intro e
  have hmem_e : ∀ y ∈ E, ∃ r : Fin E.card, e r = y := fun y hy => by
    have hy' : y ∈ Finset.image e Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact hy
    rcases Finset.mem_image.mp hy' with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  have hge_iff : ∀ k : ℕ, d + 1 ≤ (E.filter (k ≤ ·)).card ↔ k ≤ e ⟨E.card - d - 1, by omega⟩ := by
    intro k
    constructor
    · intro hk
      by_contra hgt
      have hlt : e ⟨E.card - d - 1, by omega⟩ < k := Nat.lt_of_not_ge hgt
      let hiSet : Finset (Fin E.card) :=
        Finset.univ.filter fun r : Fin E.card => E.card - d ≤ r.1
      have hsub : E.filter (k ≤ ·) ⊆ hiSet.image e := by
        intro y hy
        rw [Finset.mem_filter] at hy
        obtain ⟨r, rfl⟩ := hmem_e y hy.1
        refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        by_contra hle
        have hle' : r.1 ≤ E.card - d - 1 := by omega
        have hle_val : e r ≤ e ⟨E.card - d - 1, by omega⟩ :=
          e.monotone (by simpa [Fin.le_def] using hle')
        omega
      have hhi_card : hiSet.card = d := by
        have hbij : hiSet.card = (Finset.Ico (E.card - d) E.card).card := by
          refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_filter] at hr
            exact Finset.mem_Ico.mpr ⟨hr.2, r.2⟩
          · intro r1 _ r2 _ h; exact Fin.ext h
          · intro m hm
            rw [Finset.mem_Ico] at hm
            exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
        omega
      have hle_d : (E.filter (k ≤ ·)).card ≤ d :=
        (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans hhi_card.le)
      omega
    · intro hk
      let tailSet : Finset (Fin E.card) :=
        Finset.univ.filter fun r : Fin E.card => E.card - d - 1 ≤ r.1
      have hsub : tailSet.image e ⊆ E.filter (k ≤ ·) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
        rw [Finset.mem_filter] at hr ⊢
        refine ⟨Finset.orderEmbOfFin_mem E rfl r,
          hk.trans (e.monotone (by simpa [Fin.le_def] using hr.2))⟩
      have hcard_tail : tailSet.card = d + 1 := by
        have hbij : tailSet.card = (Finset.Ico (E.card - d - 1) E.card).card := by
          refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_filter] at hr
            exact Finset.mem_Ico.mpr ⟨hr.2, r.2⟩
          · intro r1 _ r2 _ h; exact Fin.ext h
          · intro m hm
            rw [Finset.mem_Ico] at hm
            exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
        omega
      rw [← hcard_tail, ← Finset.card_image_of_injective tailSet e.injective]
      exact Finset.card_le_card hsub
  have hle_iff : ∀ k : ℕ, d + 1 ≤ (E.filter (· ≤ k)).card ↔ e ⟨d, by omega⟩ ≤ k := by
    intro k
    constructor
    · intro hk
      by_contra hgt
      have hlt : k < e ⟨d, by omega⟩ := Nat.lt_of_not_ge hgt
      let loSet : Finset (Fin E.card) := Finset.univ.filter fun r : Fin E.card => r.1 < d
      have hsub : E.filter (· ≤ k) ⊆ loSet.image e := by
        intro y hy
        rw [Finset.mem_filter] at hy
        obtain ⟨r, rfl⟩ := hmem_e y hy.1
        refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        by_contra hge
        have hge' : d ≤ r.1 := by omega
        have hle_val : e ⟨d, by omega⟩ ≤ e r := e.monotone (by simpa [Fin.le_def] using hge')
        omega
      have hlo_card : loSet.card = d := by
        have hbij : loSet.card = (Finset.range d).card := by
          refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
          · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
          · intro r1 _ r2 _ h; exact Fin.ext h
          · intro m hm
            rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hle_d : (E.filter (· ≤ k)).card ≤ d :=
        (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans hlo_card.le)
      omega
    · intro hk
      let headSet : Finset (Fin E.card) := Finset.univ.filter fun r : Fin E.card => r.1 ≤ d
      have hsub : headSet.image e ⊆ E.filter (· ≤ k) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
        rw [Finset.mem_filter] at hr ⊢
        refine ⟨Finset.orderEmbOfFin_mem E rfl r,
          (e.monotone (by simpa [Fin.le_def] using hr.2)).trans hk⟩
      have hcard_head : headSet.card = d + 1 := by
        have hbij : headSet.card = (Finset.range (d + 1)).card := by
          refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_filter] at hr
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hr.2)
          · intro r1 _ r2 _ h; exact Fin.ext h
          · intro m hm
            rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hm⟩, rfl⟩
        rw [hbij, Finset.card_range]
      rw [← hcard_head, ← Finset.card_image_of_injective headSet e.injective]
      exact Finset.card_le_card hsub
  have he1_mem := Finset.mem_Icc.mp (hE (Finset.orderEmbOfFin_mem E rfl ⟨E.card - d - 1, by omega⟩))
  have he2_mem := Finset.mem_Icc.mp (hE (Finset.orderEmbOfFin_mem E rfl ⟨d, by omega⟩))
  ext k
  simp only [mem_lStepInterval, hge_iff, hle_iff, Finset.mem_union, Finset.mem_Icc]
  constructor
  · rintro ⟨ha, hb, hkE | hk1 | hk2⟩
    · left; right; exact hkE
    · left; left; exact ⟨ha, hk1⟩
    · right; exact ⟨hk2, hb⟩
  · rintro (⟨⟨ha, hk1⟩ | hkE⟩ | ⟨hk2, hb⟩)
    · exact ⟨ha, hk1.trans he1_mem.2, Or.inr (Or.inl hk1)⟩
    · have hkI := Finset.mem_Icc.mp (hE hkE)
      exact ⟨hkI.1, hkI.2, Or.inl hkE⟩
    · exact ⟨he2_mem.1.trans hk2, hb, Or.inr (Or.inr hk2)⟩

/-- **Observations 3.4 & 3.6:** for `E ⊆ [a, b]` with `|E| ≥ d + 1`,
`L_{[a, b], d}(E) = E ∪ ⋃_{A ⊆ E, |A| = d + 1} ([a, min A] ∪ A ∪ [max A, b])`. -/
theorem obs3_4_and_3_6_powersetCard_eq {a b d : ℕ} {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc a b) (_hcard : d + 1 ≤ E.card) :
    lStepInterval a b d E =
      E ∪ (E.powersetCard (d + 1)).biUnion fun A =>
        if hA : A.Nonempty then
          Finset.Icc a (A.min' hA) ∪ A ∪ Finset.Icc (A.max' hA) b
        else ∅ := by
  apply Finset.Subset.antisymm
  · intro k hk
    rw [mem_lStepInterval] at hk
    rcases hk with ⟨ha, hb, hkE | hkge | hkle⟩
    · exact Finset.mem_union_left _ hkE
    · obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hkge
      have hAE : A ⊆ E := hAsub.trans (Finset.filter_subset _ _)
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨A, Finset.mem_powersetCard.mpr ⟨hAE, hAcard⟩, ?_⟩)
      simp only [hAne, ↓reduceDIte, Finset.mem_union, Finset.mem_Icc]
      left; left
      refine ⟨ha, Finset.le_min' A hAne k fun x hx => (Finset.mem_filter.mp (hAsub hx)).2⟩
    · obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hkle
      have hAE : A ⊆ E := hAsub.trans (Finset.filter_subset _ _)
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨A, Finset.mem_powersetCard.mpr ⟨hAE, hAcard⟩, ?_⟩)
      simp only [hAne, ↓reduceDIte, Finset.mem_union, Finset.mem_Icc]
      right
      refine ⟨Finset.max'_le A hAne k fun x hx => (Finset.mem_filter.mp (hAsub hx)).2, hb⟩
  · intro k hk
    rcases Finset.mem_union.mp hk with hkE | hkU
    · exact subset_lStepInterval hE hkE
    · rcases Finset.mem_biUnion.mp hkU with ⟨A, hA, hkA⟩
      rw [Finset.mem_powersetCard] at hA
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      simp only [hAne, ↓reduceDIte, Finset.mem_union, Finset.mem_Icc] at hkA
      rcases hkA with (⟨ha, hmin⟩ | hkA') | ⟨hmax, hb⟩
      · have hmin_mem := Finset.mem_Icc.mp (hE (hA.1 (A.min'_mem hAne)))
        rw [mem_lStepInterval]
        refine ⟨ha, hmin.trans hmin_mem.2, Or.inr (Or.inl ?_)⟩
        have hsub : A ⊆ E.filter (k ≤ ·) := fun x hx =>
          Finset.mem_filter.mpr ⟨hA.1 hx, hmin.trans (Finset.min'_le A x hx)⟩
        exact hA.2 ▸ Finset.card_le_card hsub
      · exact subset_lStepInterval hE (hA.1 hkA')
      · have hmax_mem := Finset.mem_Icc.mp (hE (hA.1 (A.max'_mem hAne)))
        rw [mem_lStepInterval]
        refine ⟨hmax_mem.1.trans hmax, hb, Or.inr (Or.inr ?_)⟩
        have hsub : A ⊆ E.filter (· ≤ k) := fun x hx =>
          Finset.mem_filter.mpr ⟨hA.1 hx, (Finset.le_max' A x hx).trans hmax⟩
        exact hA.2 ▸ Finset.card_le_card hsub

/-- Iterating `lStepInterval` preserves `⊆ Icc a b` and grows monotonically. -/
theorem lStepInterval_iterate_subset {a b d : ℕ} {E : Finset ℕ} (hE : E ⊆ Finset.Icc a b) :
    ∀ m : ℕ, (lStepInterval a b d)^[m] E ⊆ Finset.Icc a b ∧
      (lStepInterval a b d)^[m] E ⊆ (lStepInterval a b d)^[m + 1] E := by
  intro m
  induction m with
  | zero =>
    exact ⟨hE, subset_lStepInterval hE⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hsub : lStepInterval a b d ((lStepInterval a b d)^[m] E) ⊆ Finset.Icc a b :=
      lStepInterval_subset_Icc a b d _
    refine ⟨hsub, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (lStepInterval a b d) m E]
    exact subset_lStepInterval (d := d) hsub

/-- Once `lStepInterval` stabilizes at step `m`, all further iterates equal step `m`. -/
theorem lStepInterval_iterate_eq_of_eq {a b d : ℕ} {E : Finset ℕ} {m : ℕ}
    (hfix : (lStepInterval a b d)^[m + 1] E = (lStepInterval a b d)^[m] E) :
    ∀ r : ℕ, (lStepInterval a b d)^[m + r] E = (lStepInterval a b d)^[m] E := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih,
      ← Function.iterate_succ_apply' (lStepInterval a b d) m E, hfix]

/-- `lBarInterval a b d E` is a fixed point of `lStepInterval a b d` for every `E ⊆ [a, b]`. -/
theorem lStepInterval_lBarInterval_eq {a b d : ℕ} {E : Finset ℕ} (hE : E ⊆ Finset.Icc a b) :
    lStepInterval a b d (lBarInterval a b d E) = lBarInterval a b d E := by
  by_cases hEmpty : E = ∅
  · subst hEmpty
    have h0 : ∀ m : ℕ, (lStepInterval a b d)^[m] ∅ = ∅ := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, lStepInterval_empty]
    simp [lBarInterval, h0]
  · have hne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hab : a ≤ b := by
      rcases hne with ⟨t, ht⟩
      have := Finset.mem_Icc.mp (hE ht)
      omega
    have hcard_Icc : (Finset.Icc a b).card = b - a + 1 := by
      rw [Nat.card_Icc]
      omega
    by_contra hne_fix
    have hstep_ne : ∀ m ≤ b - a + 1,
        (lStepInterval a b d)^[m + 1] E ≠ (lStepInterval a b d)^[m] E := by
      intro m hm heq
      have hstab := lStepInterval_iterate_eq_of_eq heq (b - a + 1 - m)
      have hm_eq : m + (b - a + 1 - m) = b - a + 1 := by omega
      rw [hm_eq] at hstab
      have hstab2 := lStepInterval_iterate_eq_of_eq heq (b - a + 1 - m + 1)
      have hm_eq2 : m + (b - a + 1 - m + 1) = (b - a + 1) + 1 := by omega
      rw [hm_eq2, Function.iterate_succ_apply'] at hstab2
      exact hne_fix (hstab2.trans hstab.symm)
    have hcard_grow : ∀ m ≤ b - a + 1,
        E.card + m ≤ ((lStepInterval a b d)^[m] E).card := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hle1 := ih (by omega)
        have hsub := (lStepInterval_iterate_subset (a := a) (b := b) (d := d) hE m).2
        have hne_m := hstep_ne m (by omega)
        have hss : (lStepInterval a b d)^[m] E ⊂ (lStepInterval a b d)^[m + 1] E :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_m.symm⟩
        have hlt := Finset.card_lt_card hss
        omega
    have hbig := hcard_grow (b - a + 1) le_rfl
    have hbound : ((lStepInterval a b d)^[b - a + 1] E).card ≤ b - a + 1 := by
      have hcard_le := Finset.card_le_card (lStepInterval_iterate_subset (d := d) hE (b - a + 1)).1
      omega
    have hpos : 1 ≤ E.card := Finset.card_pos.mpr hne
    omega

/-- `lBarInterval a b d E` equals the union of all iterates `(lStepInterval a b d)^[m] E`. -/
theorem mem_lBarInterval_iff_exists_iterate {a b d : ℕ} {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc a b) {k : ℕ} :
    k ∈ lBarInterval a b d E ↔ ∃ m : ℕ, k ∈ (lStepInterval a b d)^[m] E := by
  constructor
  · intro hk
    exact ⟨b - a + 1, hk⟩
  · rintro ⟨m, hm⟩
    by_cases hle : m ≤ b - a + 1
    · have hmono : ∀ r s : ℕ, r ≤ s →
          (lStepInterval a b d)^[r] E ⊆ (lStepInterval a b d)^[s] E := by
        intro r s hrs
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrs
        clear hrs
        induction t with
        | zero => simp
        | succ t ih =>
          rw [← Nat.add_assoc]
          exact ih.trans (lStepInterval_iterate_subset hE (r + t)).2
      exact hmono m (b - a + 1) hle hm
    · have hfix := lStepInterval_lBarInterval_eq (a := a) (b := b) (d := d) hE
      have hstab : (lStepInterval a b d)^[b - a + 1 + (m - (b - a + 1))] E =
          (lStepInterval a b d)^[b - a + 1] E :=
        lStepInterval_iterate_eq_of_eq (by simpa [lBarInterval, Function.iterate_succ_apply'] using hfix)
          (m - (b - a + 1))
      have hmeq : b - a + 1 + (m - (b - a + 1)) = m := by omega
      rw [hmeq] at hstab
      change k ∈ (lStepInterval a b d)^[b - a + 1] E
      rw [← hstab]
      exact hm

/-- `lBarInterval a b d E ⊆ [a, b]`. -/
theorem lBarInterval_subset_Icc {a b d : ℕ} {E : Finset ℕ} (hE : E ⊆ Finset.Icc a b) :
    lBarInterval a b d E ⊆ Finset.Icc a b :=
  (lStepInterval_iterate_subset hE (b - a + 1)).1

/-- `lBar n d E ⊆ Finset.range (n + 1)`. -/
theorem lBar_subset_range {n d : ℕ} {E : Finset ℕ} (hE : E ⊆ Finset.range (n + 1)) :
    lBar n d E ⊆ Finset.range (n + 1) := by
  have hI : E ⊆ Finset.Icc 0 n := fun k hk =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE hk))⟩
  intro k hk
  have hkI := Finset.mem_Icc.mp (lBarInterval_subset_Icc hI hk)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hkI.2)

/-- `E ⊆ lBarInterval a b d E` when `E ⊆ [a, b]`. -/
theorem subset_lBarInterval {a b d : ℕ} {E : Finset ℕ} (hE : E ⊆ Finset.Icc a b) :
    E ⊆ lBarInterval a b d E := fun _ hk =>
  (mem_lBarInterval_iff_exists_iterate hE).mpr ⟨0, hk⟩

/-- Monotonicity of `lBarInterval a b d` in `E`. -/
theorem lBarInterval_mono (a b d : ℕ) {A B : Finset ℕ} (hAB : A ⊆ B) :
    lBarInterval a b d A ⊆ lBarInterval a b d B := by
  have hit : ∀ m : ℕ, (lStepInterval a b d)^[m] A ⊆ (lStepInterval a b d)^[m] B := by
    intro m
    induction m with
    | zero => exact hAB
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact lStepInterval_mono ih
  exact hit (b - a + 1)

/-- Idempotence of `lBarInterval a b d`. -/
theorem lBarInterval_idem {a b d : ℕ} {E : Finset ℕ} (hE : E ⊆ Finset.Icc a b) :
    lBarInterval a b d (lBarInterval a b d E) = lBarInterval a b d E := by
  have hfix := lStepInterval_lBarInterval_eq (a := a) (b := b) (d := d) hE
  have hit : ∀ m : ℕ, (lStepInterval a b d)^[m] (lBarInterval a b d E) = lBarInterval a b d E := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
  exact hit (b - a + 1)

/-- **Proposition 3.7 (Linear-Time Recursive Characterization of `L̄_{[a, b], d}`):**
(a) `d = 0`: `L̄_{[a, b], 0}(∅) = ∅` and `L̄_{[a, b], 0}(E) = [a, b]` for nonempty `E ⊆ [a, b]`.
(b) `d ≥ b - a`: `L̄_{[a, b], d}(E) = E`.
(c) `b - a ≥ 2` and `1 ≤ d ≤ b - a`:
`L̄_{[a, b], d}(E) = E` if `|E| ≤ d`, and
`L̄_{[a, b], d}(E) = {a, b} ∪ L̄_{[a+1, b-1], d-1}(E \ {a, b})` if `|E| ≥ d + 1`. -/
theorem prop3_7_bar_recursion {a b d : ℕ} {E : Finset ℕ} (hE : E ⊆ Finset.Icc a b) :
    (d = 0 → (E = ∅ → lBarInterval a b 0 E = ∅) ∧
      (E.Nonempty → lBarInterval a b 0 E = Finset.Icc a b)) ∧
    (b - a ≤ d → lBarInterval a b d E = E) ∧
    (a + 2 ≤ b → 1 ≤ d → d ≤ b - a →
      (E.card ≤ d → lBarInterval a b d E = E) ∧
      (d + 1 ≤ E.card → lBarInterval a b d E =
        {a, b} ∪ lBarInterval (a + 1) (b - 1) (d - 1) (E \ {a, b}))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _
    constructor
    · intro h0
      subst h0
      apply Finset.Subset.antisymm _ (subset_lBarInterval (Finset.empty_subset _))
      intro k hk
      rcases (mem_lBarInterval_iff_exists_iterate (Finset.empty_subset _)).mp hk with ⟨m, hm⟩
      have hstep_empty : ∀ r : ℕ, (lStepInterval a b 0)^[r] ∅ = ∅ := fun r => by
        induction r with
        | zero => rfl
        | succ r' ih' => rw [Function.iterate_succ_apply', ih', lStepInterval_empty]
      rw [hstep_empty m] at hm
      exact hm
    · intro hne
      apply Finset.Subset.antisymm (lBarInterval_subset_Icc hE)
      have h1 : lStepInterval a b 0 E = Finset.Icc a b := lStepInterval_zero_of_nonempty hE hne
      intro k hk
      rw [mem_lBarInterval_iff_exists_iterate hE]
      exact ⟨1, by simpa [h1] using hk⟩
  · intro hd
    apply Finset.Subset.antisymm _ (subset_lBarInterval hE)
    intro k hk
    rcases (mem_lBarInterval_iff_exists_iterate hE).mp hk with ⟨m, hm⟩
    have hm_eq : (lStepInterval a b d)^[m] E = E := by
      clear hm
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, lStepInterval_eq_self_of_le_deg hE hd]
    rwa [hm_eq] at hm
  · intro hab hd1 hd2
    constructor
    · intro hcard
      apply Finset.Subset.antisymm _ (subset_lBarInterval hE)
      intro k hk
      rcases (mem_lBarInterval_iff_exists_iterate hE).mp hk with ⟨m, hm⟩
      have hm_eq : (lStepInterval a b d)^[m] E = E := by
        clear hm
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih, lStepInterval_eq_self_of_card_le hE hcard]
      rwa [hm_eq] at hm
    · intro hcard
      let E' : Finset ℕ := {a, b} ∪ E
      have hE'sub : E' ⊆ Finset.Icc a b := by
        intro k hk
        rcases Finset.mem_union.mp hk with hkab | hkE
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hkab
          rcases hkab with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · exact hE hkE
      have hE'_step : E' ⊆ lStepInterval a b d E := by
        intro k hk
        rcases Finset.mem_union.mp hk with hkab | hkE
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hkab
          rcases hkab with hka | hkb
          · rw [hka, mem_lStepInterval]
            refine ⟨le_rfl, by omega, Or.inr (Or.inl ?_)⟩
            have hfilt : E.filter (a ≤ ·) = E :=
              Finset.filter_true_of_mem fun t ht => (Finset.mem_Icc.mp (hE ht)).1
            rw [hfilt]
            exact hcard
          · rw [hkb, mem_lStepInterval]
            refine ⟨by omega, le_rfl, Or.inr (Or.inr ?_)⟩
            have hfilt : E.filter (· ≤ b) = E :=
              Finset.filter_true_of_mem fun t ht => (Finset.mem_Icc.mp (hE ht)).2
            rw [hfilt]
            exact hcard
        · exact subset_lStepInterval hE hkE
      have hbar_eq : lBarInterval a b d E = lBarInterval a b d E' := by
        apply Finset.Subset.antisymm (lBarInterval_mono a b d (Finset.subset_union_right))
        intro k hk
        rcases (mem_lBarInterval_iff_exists_iterate hE'sub).mp hk with ⟨m, hm⟩
        have hstep_sub : ∀ r : ℕ, (lStepInterval a b d)^[r] E' ⊆ lBarInterval a b d E := by
          intro r
          induction r with
          | zero => exact hE'_step.trans (by
              intro t ht
              rcases (mem_lBarInterval_iff_exists_iterate hE).mpr ⟨1, ht⟩ with h
              exact h)
          | succ r ih =>
            rw [Function.iterate_succ_apply']
            exact (lStepInterval_mono ih).trans (by
              rw [lStepInterval_lBarInterval_eq hE])
        exact hstep_sub m hm
      have hE'_eq : E' \ {a, b} = E \ {a, b} := by
        ext k
        simp only [E', Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hstep_rec : ∀ A : Finset ℕ, A ⊆ Finset.Icc (a + 1) (b - 1) →
          lStepInterval a b d ({a, b} ∪ A) = {a, b} ∪ lStepInterval (a + 1) (b - 1) (d - 1) A := by
        intro A hA
        ext k
        simp only [mem_lStepInterval, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        by_cases hka : k = a
        · rw [hka]; simp [show a ≤ b by omega]
        by_cases hkb : k = b
        · rw [hkb]; simp [show a ≤ b by omega]
        have hkA_iff : k ∈ ({a, b} ∪ A) ↔ k ∈ A := by
          simp [hka, hkb]
        have hsplit_ge : a < k → k < b →
            (({a, b} ∪ A).filter (k ≤ ·)).card = (A.filter (k ≤ ·)).card + 1 := fun hkgt hklt => by
          have hsplit : ({a, b} ∪ A).filter (k ≤ ·) = insert b (A.filter (k ≤ ·)) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(rfl | rfl) | htA, hkt⟩
              · omega
              · left; rfl
              · right; exact ⟨htA, hkt⟩
            · rintro (rfl | ⟨htA, hkt⟩)
              · exact ⟨Or.inl (Or.inr rfl), by omega⟩
              · exact ⟨Or.inr htA, hkt⟩
          have hb_not : b ∉ A.filter (k ≤ ·) := fun h => by
            have := Finset.mem_Icc.mp (hA (Finset.mem_filter.mp h).1)
            omega
          rw [hsplit, Finset.card_insert_of_notMem hb_not]
        have hsplit_le : a < k → k < b →
            (({a, b} ∪ A).filter (· ≤ k)).card = (A.filter (· ≤ k)).card + 1 := fun hkgt hklt => by
          have hsplit : ({a, b} ∪ A).filter (· ≤ k) = insert a (A.filter (· ≤ k)) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(rfl | rfl) | htA, htk⟩
              · left; rfl
              · omega
              · right; exact ⟨htA, htk⟩
            · rintro (rfl | ⟨htA, htk⟩)
              · exact ⟨Or.inl (Or.inl rfl), by omega⟩
              · exact ⟨Or.inr htA, htk⟩
          have ha_not : a ∉ A.filter (· ≤ k) := fun h => by
            have := Finset.mem_Icc.mp (hA (Finset.mem_filter.mp h).1)
            omega
          rw [hsplit, Finset.card_insert_of_notMem ha_not]
        constructor
        · rintro ⟨ha, hb, hmem | hge | hle⟩
          · rcases hmem with (hka' | hkb') | hkA
            · exact False.elim (hka hka')
            · exact False.elim (hkb hkb')
            · right; exact ⟨by omega, by omega, Or.inl hkA⟩
          · have hkgt : a < k := by omega
            have hklt : k < b := by omega
            rw [hsplit_ge hkgt hklt] at hge
            right
            exact ⟨by omega, by omega, Or.inr (Or.inl (by omega))⟩
          · have hkgt : a < k := by omega
            have hklt : k < b := by omega
            rw [hsplit_le hkgt hklt] at hle
            right
            exact ⟨by omega, by omega, Or.inr (Or.inr (by omega))⟩
        · rintro ((hka' | hkb') | ⟨ha1, hb1, hmem | hge | hle⟩)
          · exact False.elim (hka hka')
          · exact False.elim (hkb hkb')
          · exact ⟨by omega, by omega, Or.inl (Or.inr hmem)⟩
          · have hkgt : a < k := by omega
            have hklt : k < b := by omega
            refine ⟨by omega, by omega, Or.inr (Or.inl ?_)⟩
            rw [hsplit_ge hkgt hklt]
            omega
          · have hkgt : a < k := by omega
            have hklt : k < b := by omega
            refine ⟨by omega, by omega, Or.inr (Or.inr ?_)⟩
            rw [hsplit_le hkgt hklt]
            omega
      have hsub_inner : E \ {a, b} ⊆ Finset.Icc (a + 1) (b - 1) := by
        intro k hk
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hk
        have hkI := Finset.mem_Icc.mp (hE hk.1)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hit_eq : ∀ m : ℕ,
          (lStepInterval a b d)^[m] E' =
            {a, b} ∪ (lStepInterval (a + 1) (b - 1) (d - 1))^[m] (E \ {a, b}) := by
        intro m
        induction m with
        | zero =>
          simp only [Function.iterate_zero, id_eq]
          ext k
          simp only [E', Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          tauto
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
          exact hstep_rec _ (lStepInterval_iterate_subset hsub_inner m).1
      rw [hbar_eq]
      apply Finset.Subset.antisymm
      · intro k hk
        rcases (mem_lBarInterval_iff_exists_iterate hE'sub).mp hk with ⟨m, hm⟩
        rw [hit_eq m] at hm
        rcases Finset.mem_union.mp hm with hkab | hk_in
        · exact Finset.mem_union_left _ hkab
        · exact Finset.mem_union_right _
            ((mem_lBarInterval_iff_exists_iterate hsub_inner).mpr ⟨m, hk_in⟩)
      · intro k hk
        rcases Finset.mem_union.mp hk with hkab | hk_in
        · rw [mem_lBarInterval_iff_exists_iterate hE'sub]
          exact ⟨0, by simp only [Function.iterate_zero, id_eq, E']; exact Finset.mem_union_left _ hkab⟩
        · rcases (mem_lBarInterval_iff_exists_iterate hsub_inner).mp hk_in with ⟨m, hm⟩
          rw [mem_lBarInterval_iff_exists_iterate hE'sub]
          exact ⟨m, by rw [hit_eq m]; exact Finset.mem_union_right _ hm⟩

/-- **Repaired Total `Algorithm 1` (`L-bar`):** computable `O(n)`-step recursive computation of
`L̄_{[a, b], d}(E)` with explicit `d = 0` base guard preventing `0 - 1` underflow. -/
def alg1LBar (a b d : ℕ) (E : Finset ℕ) : Finset ℕ :=
  if h : a < b then
    if d = 0 then
      if E.Nonempty then Finset.Icc a b else ∅
    else if b = a + 1 then E
    else if b - a ≤ d ∨ E.card ≤ d then E
    else {a, b} ∪ alg1LBar (a + 1) (b - 1) (d - 1) (E \ {a, b})
  else E
termination_by b - a

/-- Exact correctness theorem for `Algorithm 1`: for all `a ≤ b`, `d ≤ b - a`, and `E ⊆ [a, b]`,
`alg1LBar a b d E = lBarInterval a b d E`. -/
theorem alg1LBar_eq_lBarInterval :
    ∀ (k a b d : ℕ) (E : Finset ℕ),
      b - a = k → a ≤ b → d ≤ b - a → E ⊆ Finset.Icc a b →
      alg1LBar a b d E = lBarInterval a b d E := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b d E hk hab hd hE
    unfold alg1LBar
    by_cases hlt : a < b
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      by_cases hd0 : d = 0
      · subst hd0
        simp only [↓reduceIte]
        by_cases hne : E.Nonempty
        · simp only [hne, ↓reduceIte]
          exact ((prop3_7_bar_recursion hE).1 rfl).2 hne |>.symm
        · simp only [hne, ↓reduceIte]
          have hE0 : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          exact ((prop3_7_bar_recursion hE).1 rfl).1 hE0 |>.symm
      · simp only [hd0, ↓reduceIte]
        by_cases hb1 : b = a + 1
        · simp only [hb1, ↓reduceIte]
          rw [hb1] at hE hd
          have hle : a + 1 - a ≤ d := by omega
          exact ((prop3_7_bar_recursion hE).2.1 hle).symm
        · simp only [hb1, ↓reduceIte]
          have hab2 : a + 2 ≤ b := by omega
          have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
          by_cases hbase : b - a ≤ d ∨ E.card ≤ d
          · simp only [hbase, ↓reduceIte]
            rcases hbase with hle | hcard
            · exact ((prop3_7_bar_recursion hE).2.1 hle).symm
            · exact (((prop3_7_bar_recursion hE).2.2 hab2 hd1 hd).1 hcard).symm
          · simp only [hbase, ↓reduceIte]
            push Not at hbase
            have hcard : d + 1 ≤ E.card := by omega
            have hsub_in : E \ {a, b} ⊆ Finset.Icc (a + 1) (b - 1) := by
              intro t ht
              rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ht
              have htI := Finset.mem_Icc.mp (hE ht.1)
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hrec := ih ((b - 1) - (a + 1)) (by omega) (a + 1) (b - 1) (d - 1) (E \ {a, b})
              rfl (by omega) (by omega) hsub_in
            rw [hrec]
            exact (((prop3_7_bar_recursion hE).2.2 hab2 hd1 hd).2 hcard).symm
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]
      have hba : b - a = 0 := by omega
      exact ((prop3_7_bar_recursion hE).2.1 (by omega)).symm

/-- Soundness inclusion `L̄_{n, d}(E) ⊆ Z*-cl_{n, d}(E)` over any `[Field F] [CharZero F]`. -/
theorem lBar_subset_zStarClosure {F : Type*} [Field F] [CharZero F] {n d : ℕ}
    {E : Finset ℕ} (hE : E ⊆ Finset.range (n + 1)) (_hd : d ≤ n) :
    lBar n d E ⊆ zStarClosure n F d E := by
  have hE_Icc : E ⊆ Finset.Icc 0 n := fun k hk =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE hk))⟩
  have hit : ∀ m : ℕ, (lStep n d)^[m] E ⊆ zStarClosure n F d E := by
    intro m
    induction m with
    | zero =>
      exact (prop2_2_closure_properties n F).2.1 d hE
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      let A := (lStep n d)^[m] E
      have hA_sub : A ⊆ Finset.range (n + 1) := fun k hk =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_zStarClosure.mp (ih hk)).1)
      have hA_Icc : A ⊆ Finset.Icc 0 n := fun k hk =>
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (Finset.mem_range.mp (hA_sub hk))⟩
      by_cases hcard : A.card ≤ d
      · change lStep n d A ⊆ zStarClosure n F d E
        unfold lStep
        rw [lStepInterval_eq_self_of_card_le hA_Icc hcard]
        exact ih
      · have hcard' : d + 1 ≤ A.card := by omega
        intro k hk
        change k ∈ lStepInterval 0 n d A at hk
        rw [obs3_4_and_3_6_powersetCard_eq hA_Icc hcard'] at hk
        rcases Finset.mem_union.mp hk with hkA | hkB
        · exact ih hkA
        · rcases Finset.mem_biUnion.mp hkB with ⟨B, hB, hkB'⟩
          rw [Finset.mem_powersetCard] at hB
          have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
          have hB_sub : B ⊆ Finset.range (n + 1) := hB.1.trans hA_sub
          have hBz : B ⊆ zStarClosure n F d E := hB.1.trans ih
          have hk_zB : k ∈ zStarClosure n F d B := by
            simp only [hBne, ↓reduceDIte, Finset.mem_union, Finset.mem_Icc] at hkB'
            rcases hkB' with (⟨_, hmin⟩ | hkB'') | ⟨hmax, hk_le⟩
            · have hmin_le : B.min' hBne ≤ n :=
                Nat.lt_succ_iff.mp (Finset.mem_range.mp (hB_sub (B.min'_mem hBne)))
              exact lemma3_3_closureBuilder hB_sub (by omega) k (hmin.trans hmin_le) (Or.inl hmin)
            · exact (prop2_2_closure_properties n F).2.1 d hB_sub hkB''
            · exact lemma3_3_closureBuilder hB_sub (by omega) k hk_le (Or.inr hmax)
          have hz_mono := (prop2_2_closure_properties n F).2.2.1 d hBz
          have hz_idem := (prop2_2_closure_properties n F).2.2.2.1 d E
          exact hz_idem ▸ hz_mono hk_zB
  exact hit (n - 0 + 1)

/-! ## Section 2: `(d, i)`-Admitting Sets & Constructive `Lemma 4.1(b)` (`[Venkitesh22-E4]`) -/

/-- `E ⊆ [0, n]` is `(d, i)`-admitting if `E ∪ T_{n, i} ≠ [0, n]` and `|E \ T_{n, i}| ≤ d - i`
(with `i ≤ d`). -/
def IsAdmittingPair (n d i : ℕ) (E : Finset ℕ) : Prop :=
  i ≤ d ∧ E ∪ symTrunc n i ≠ Finset.range (n + 1) ∧ (E \ symTrunc n i).card ≤ d - i

/-- `E` is `d`-admitting if `E` is `(d, i)`-admitting for some `i ≤ d`. -/
def IsDAdmitting (n d : ℕ) (E : Finset ℕ) : Prop :=
  ∃ i ≤ d, IsAdmittingPair n d i E

/-- Minimum `d` such that `E` is `d`-admitting (`min {d ∈ [0, n] : E is d-admitting}`). -/
noncomputable def minAdmitting (n : ℕ) (E : Finset ℕ) : ℕ :=
  sInf {d : ℕ | IsDAdmitting n d E}

/-- **Lemma 3.8:** for `E ⊆ [0, n]`, `d ≤ n`, and `i ≤ d`, `E` is `(d, i)`-admitting iff
`L_{n, d}(E)` is `(d, i)`-admitting. -/
theorem lemma3_8_admitting_iff {n d i : ℕ} {E : Finset ℕ}
    (hE : E ⊆ Finset.range (n + 1)) (_hd : d ≤ n) (hi : i ≤ d) :
    IsAdmittingPair n d i E ↔ IsAdmittingPair n d i (lStep n d E) := by
  have hE_Icc : E ⊆ Finset.Icc 0 n := fun k hk =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE hk))⟩
  have hE_sub : E ⊆ lStep n d E := subset_lStepInterval hE_Icc
  constructor
  · intro hadm
    rcases hadm with ⟨_, hne_union, hcard_diff⟩
    by_cases hcard : E.card ≤ d
    · unfold lStep
      rw [lStepInterval_eq_self_of_card_le hE_Icc hcard]
      exact ⟨hi, hne_union, hcard_diff⟩
    · have hcard' : d + 1 ≤ E.card := by omega
      have hi_half : 2 * i ≤ n := by
        by_contra hgt
        have hfull : symTrunc n i = Finset.range (n + 1) := symTrunc_eq_range_of_gt (by omega)
        rw [hfull] at hne_union
        exact hne_union (Finset.Subset.antisymm (Finset.union_subset hE (Finset.Subset.refl _))
          Finset.subset_union_right)
      have hcard_trunc : (symTrunc n i).card = 2 * i := card_symTrunc_of_le hi_half
      have hlo_bound : (E.filter (· ≤ n - i)).card ≤ d := by
        have hsub : E.filter (· ≤ n - i) ⊆ Finset.range i ∪ (E \ symTrunc n i) := by
          intro k hk
          rw [Finset.mem_filter] at hk
          by_cases hki : k < i
          · exact Finset.mem_union_left _ (Finset.mem_range.mpr hki)
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk.1, fun ht => ?_⟩)
            rw [mem_symTrunc_iff] at ht
            omega
        have hle := Finset.card_le_card hsub
        have hU := Finset.card_union_le (Finset.range i) (E \ symTrunc n i)
        rw [Finset.card_range] at hU
        omega
      have hhi_bound : (E.filter (i ≤ ·)).card ≤ d := by
        have hsub : E.filter (i ≤ ·) ⊆ Finset.Icc (n + 1 - i) n ∪ (E \ symTrunc n i) := by
          intro k hk
          rw [Finset.mem_filter] at hk
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE hk.1))
          by_cases hki : n < k + i
          · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, hkn⟩)
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk.1, fun ht => ?_⟩)
            rw [mem_symTrunc_iff] at ht
            omega
        have hle := Finset.card_le_card hsub
        have hU := Finset.card_union_le (Finset.Icc (n + 1 - i) n) (E \ symTrunc n i)
        rw [Nat.card_Icc] at hU
        omega
      let e := E.orderEmbOfFin rfl
      have hsorted := lStepInterval_eq_sorted_intervals hE_Icc hcard'
      have hleft_lt : e ⟨E.card - d - 1, by omega⟩ < i := by
        by_contra hge
        have hge' : i ≤ e ⟨E.card - d - 1, by omega⟩ := Nat.le_of_not_gt hge
        let tailSet : Finset (Fin E.card) :=
          Finset.univ.filter fun r : Fin E.card => E.card - d - 1 ≤ r.1
        have hsub : tailSet.image e ⊆ E.filter (i ≤ ·) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
          rw [Finset.mem_filter] at hr ⊢
          exact ⟨Finset.orderEmbOfFin_mem E rfl r,
            hge'.trans (e.monotone (by simpa [Fin.le_def] using hr.2))⟩
        have htail_card : tailSet.card = d + 1 := by
          have hbij : tailSet.card = (Finset.Ico (E.card - d - 1) E.card).card := by
            refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
            · intro r hr; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hr).2, r.2⟩
            · intro r1 _ r2 _ h; exact Fin.ext h
            · intro m hm
              rw [Finset.mem_Ico] at hm
              exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
          rw [hbij, Nat.card_Ico]
          omega
        have := (Finset.card_le_card hsub).trans hhi_bound
        rw [Finset.card_image_of_injective _ e.injective, htail_card] at this
        omega
      have hright_gt : n - i < e ⟨d, by omega⟩ := by
        by_contra hle
        have hle' : e ⟨d, by omega⟩ ≤ n - i := Nat.le_of_not_gt hle
        let headSet : Finset (Fin E.card) :=
          Finset.univ.filter fun r : Fin E.card => r.1 ≤ d
        have hsub : headSet.image e ⊆ E.filter (· ≤ n - i) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
          rw [Finset.mem_filter] at hr ⊢
          exact ⟨Finset.orderEmbOfFin_mem E rfl r,
            (e.monotone (by simpa [Fin.le_def] using hr.2)).trans hle'⟩
        have hhead_card : headSet.card = d + 1 := by
          have hbij : headSet.card = (Finset.range (d + 1)).card := by
            refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
            · intro r hr; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2)
            · intro r1 _ r2 _ h; exact Fin.ext h
            · intro m hm
              rw [Finset.mem_range] at hm
              exact ⟨⟨m, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hm⟩, rfl⟩
          rw [hbij, Finset.card_range]
        have := (Finset.card_le_card hsub).trans hlo_bound
        rw [Finset.card_image_of_injective _ e.injective, hhead_card] at this
        omega
      dsimp only at hsorted
      dsimp only [e] at hleft_lt hright_gt
      have hL_sub : lStep n d E ⊆ E ∪ symTrunc n i := by
        intro k hk
        change k ∈ lStepInterval 0 n d E at hk
        rw [hsorted] at hk
        simp only [Finset.mem_union, Finset.mem_Icc] at hk
        rcases hk with (⟨_, hk1⟩ | hkE) | ⟨hk2, hkn⟩
        · have hklt : k < i := hk1.trans_lt hleft_lt
          exact Finset.mem_union_right _ (mem_symTrunc_iff.mpr ⟨by omega, Or.inl hklt⟩)
        · exact Finset.mem_union_left _ hkE
        · have hkgt : n - i < k := hright_gt.trans_le hk2
          exact Finset.mem_union_right _ (mem_symTrunc_iff.mpr ⟨hkn, Or.inr (by omega)⟩)
      refine ⟨hi, ?_, ?_⟩
      · have heq_u : lStep n d E ∪ symTrunc n i = E ∪ symTrunc n i :=
          Finset.Subset.antisymm (Finset.union_subset hL_sub Finset.subset_union_right)
            (Finset.union_subset (hE_sub.trans Finset.subset_union_left) Finset.subset_union_right)
        rwa [heq_u]
      · have heq_d : lStep n d E \ symTrunc n i = E \ symTrunc n i := by
          apply Finset.Subset.antisymm _ (Finset.sdiff_subset_sdiff hE_sub (Finset.Subset.refl _))
          intro k hk
          rw [Finset.mem_sdiff] at hk ⊢
          rcases Finset.mem_union.mp (hL_sub hk.1) with hkE | hkT
          · exact ⟨hkE, hk.2⟩
          · exact False.elim (hk.2 hkT)
        rwa [heq_d]
  · rintro ⟨_, hne_union, hcard_diff⟩
    refine ⟨hi, ?_, ?_⟩
    · intro hfull
      exact hne_union (Finset.Subset.antisymm
        (Finset.union_subset (lStep_subset_range n d E) (symTrunc_subset_range n i))
        (hfull ▸ Finset.union_subset (hE_sub.trans Finset.subset_union_left)
          Finset.subset_union_right))
    · exact (Finset.card_le_card (Finset.sdiff_subset_sdiff hE_sub (Finset.Subset.refl _))).trans
        hcard_diff

/-- Iterated version of `Lemma 3.8`: `E` is `(d, i)`-admitting iff `L̄_{n, d}(E)` is `(d, i)`-admitting. -/
theorem lemma3_8_admitting_lBar_iff {n d i : ℕ} {E : Finset ℕ}
    (hE : E ⊆ Finset.range (n + 1)) (hd : d ≤ n) (hi : i ≤ d) :
    IsAdmittingPair n d i E ↔ IsAdmittingPair n d i (lBar n d E) := by
  have hit : ∀ m : ℕ, IsAdmittingPair n d i E ↔ IsAdmittingPair n d i ((lStep n d)^[m] E) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hsub : (lStep n d)^[m] E ⊆ Finset.range (n + 1) := by
        cases m with
        | zero => exact hE
        | succ m' => rw [Function.iterate_succ_apply']; exact lStep_subset_range n d _
      exact ih.trans (lemma3_8_admitting_iff hsub hd hi)
  exact hit (n - 0 + 1)

/-- Maximum `i ≤ ⌊n / 2⌋` such that `T_{n, i} ⊆ E`. -/
def maxTruncContained (n : ℕ) (E : Finset ℕ) : ℕ :=
  ((Finset.range (n / 2 + 1)).filter fun i => symTrunc n i ⊆ E).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩⟩

/-- `2 * maxTruncContained n E ≤ n` and `symTrunc n (maxTruncContained n E) ⊆ E`. -/
theorem symTrunc_maxTruncContained_subset (n : ℕ) (E : Finset ℕ) :
    2 * maxTruncContained n E ≤ n ∧ symTrunc n (maxTruncContained n E) ⊆ E := by
  dsimp only [maxTruncContained]
  have hmem := Finset.max'_mem ((Finset.range (n / 2 + 1)).filter fun i => symTrunc n i ⊆ E)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩⟩
  rw [Finset.mem_filter, Finset.mem_range] at hmem
  exact ⟨by omega, hmem.2⟩

/-- Maximality of `maxTruncContained n E` among all `i ≤ n / 2` (and all `i` when `E ⊂ [0, n]`). -/
theorem le_maxTruncContained {n i : ℕ} {E : Finset ℕ} (hi : 2 * i ≤ n)
    (hsub : symTrunc n i ⊆ E) : i ≤ maxTruncContained n E :=
  Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsub⟩)

/-- If `E ⊂ [0, n]` and `symTrunc n i ⊆ E`, then `2 * i ≤ n` and `i ≤ maxTruncContained n E`. -/
theorem le_maxTruncContained_of_ssubset {n i : ℕ} {E : Finset ℕ}
    (hE : E ⊂ Finset.range (n + 1)) (hsub : symTrunc n i ⊆ E) : i ≤ maxTruncContained n E := by
  have hi : 2 * i ≤ n := by
    by_contra hgt
    have hfull := symTrunc_eq_range_of_gt (n := n) (i := i) (by omega)
    rw [hfull] at hsub
    exact hE.not_subset hsub
  exact le_maxTruncContained hi hsub

/-- **Proposition 1.8:** for `E ⊆ [0, n]` and `d ≤ n`:
(a) `L̄_{n, d}(E) ≠ [0, n]` iff `E` is `d`-admitting,
(b) `L̄_{n, d}(E) = E` iff `T_{n, |E| - d} ⊆ E`. -/
theorem prop1_8_lBar_char {n d : ℕ} {E : Finset ℕ}
    (hE : E ⊆ Finset.range (n + 1)) (hd : d ≤ n) :
    (lBar n d E ≠ Finset.range (n + 1) ↔ IsDAdmitting n d E) ∧
    (lBar n d E = E ↔ symTrunc n (E.card - d) ⊆ E) := by
  have hE_Icc : E ⊆ Finset.Icc 0 n := fun k hk =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE hk))⟩
  have hL_Icc : lBar n d E ⊆ Finset.Icc 0 n := lBarInterval_subset_Icc hE_Icc
  have hL_range : lBar n d E ⊆ Finset.range (n + 1) := lBar_subset_range hE
  have hL_fixed : lStep n d (lBar n d E) = lBar n d E := lStepInterval_lBarInterval_eq hE_Icc
  have hE_sub_L : E ⊆ lBar n d E := subset_lBarInterval hE_Icc
  constructor
  · constructor
    · intro hne
      let L := lBar n d E
      let i0 := maxTruncContained n L
      have hi0_props := symTrunc_maxTruncContained_subset n L
      have hi0_half : 2 * i0 ≤ n := hi0_props.1
      have hi0_sub : symTrunc n i0 ⊆ L := hi0_props.2
      have hi0_le_d : i0 ≤ d := by
        by_contra hgt
        have hd1 : d + 1 ≤ i0 := by omega
        let A := Finset.range (d + 1)
        have hA_sub : A ⊆ L := fun k hk => by
          rw [Finset.mem_range] at hk
          exact hi0_sub (mem_symTrunc_iff.mpr ⟨by omega, Or.inl (by omega)⟩)
        have hA_Icc : A ⊆ Finset.Icc 0 n := fun k hk =>
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, by rw [Finset.mem_range] at hk; omega⟩
        have hL_full : lStep n d L = Finset.range (n + 1) := by
          apply Finset.Subset.antisymm (lStep_subset_range n d L)
          intro k hk
          rw [Finset.mem_range] at hk
          by_cases hkA : k ≤ d
          · exact subset_lStepInterval hL_Icc (hA_sub (Finset.mem_range.mpr (by omega)))
          · have hsub_f : A ⊆ L.filter (· ≤ k) := fun t ht =>
              Finset.mem_filter.mpr ⟨hA_sub ht, by rw [Finset.mem_range] at ht; omega⟩
            have hcard_f : d + 1 ≤ (L.filter (· ≤ k)).card := by
              have := Finset.card_le_card hsub_f
              simpa [A] using this
            change k ∈ lStepInterval 0 n d L
            exact mem_lStepInterval.mpr ⟨Nat.zero_le _, by omega, Or.inr (Or.inr hcard_f)⟩
        rw [hL_fixed] at hL_full
        exact hne hL_full
      have hor : i0 ∉ L ∨ n - i0 ∉ L := by
        by_contra hboth
        push Not at hboth
        by_cases heq : 2 * (i0 + 1) ≤ n
        · have hsub_next : symTrunc n (i0 + 1) ⊆ L := by
            intro k hk
            rw [mem_symTrunc_iff] at hk
            rcases hk.2 with h1 | h2
            · by_cases hki : k = i0
              · subst hki; exact hboth.1
              · exact hi0_sub (mem_symTrunc_iff.mpr ⟨hk.1, Or.inl (by omega)⟩)
            · by_cases hki : k = n - i0
              · subst hki; exact hboth.2
              · exact hi0_sub (mem_symTrunc_iff.mpr ⟨hk.1, Or.inr (by omega)⟩)
          have hle := le_maxTruncContained heq hsub_next
          omega
        · have hfull : symTrunc n (i0 + 1) = Finset.range (n + 1) := symTrunc_eq_range_of_gt (by omega)
          have hsub_full : Finset.range (n + 1) ⊆ L := by
            intro k hk
            rw [Finset.mem_range] at hk
            by_cases hmem : k ∈ symTrunc n i0
            · exact hi0_sub hmem
            · have hmid := (notMem_symTrunc_iff (by omega)).mp hmem
              have hcases : k = i0 ∨ k = n - i0 := by omega
              rcases hcases with rfl | rfl
              · exact hboth.1
              · exact hboth.2
          exact hne (Finset.Subset.antisymm hL_range hsub_full)
      have hmid_card : (E ∩ Finset.Icc i0 (n - i0)).card ≤ d - i0 := by
        by_contra hgt
        have hge : d - i0 + 1 ≤ (E ∩ Finset.Icc i0 (n - i0)).card := by omega
        rcases hor with hi0_not | hni0_not
        · let Eplus := Finset.Icc (n + 1 - i0) n ∪ (E ∩ Finset.Icc i0 (n - i0))
          have hdisj : Disjoint (Finset.Icc (n + 1 - i0) n) (E ∩ Finset.Icc i0 (n - i0)) := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            rw [Finset.mem_Icc] at hk1
            rw [Finset.mem_inter, Finset.mem_Icc] at hk2
            omega
          have hEplus_sub : Eplus ⊆ L := by
            intro k hk
            rcases Finset.mem_union.mp hk with hk1 | hk2
            · rw [Finset.mem_Icc] at hk1
              exact hi0_sub (mem_symTrunc_iff.mpr ⟨hk1.2, Or.inr (by omega)⟩)
            · exact hE_sub_L (Finset.mem_inter.mp hk2).1
          have hEplus_card : d + 1 ≤ Eplus.card := by
            dsimp only [Eplus]
            rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc]
            omega
          have hi0_mem : i0 ∈ lStep n d L := by
            change i0 ∈ lStepInterval 0 n d L
            rw [mem_lStepInterval]
            refine ⟨Nat.zero_le _, by omega, Or.inr (Or.inl ?_)⟩
            have hsub_f : Eplus ⊆ L.filter (i0 ≤ ·) := fun t ht => by
              refine Finset.mem_filter.mpr ⟨hEplus_sub ht, ?_⟩
              rcases Finset.mem_union.mp ht with ht1 | ht2
              · rw [Finset.mem_Icc] at ht1; omega
              · exact (Finset.mem_Icc.mp (Finset.mem_inter.mp ht2).2).1
            exact hEplus_card.trans (Finset.card_le_card hsub_f)
          rw [hL_fixed] at hi0_mem
          exact hi0_not hi0_mem
        · let Eminus := Finset.range i0 ∪ (E ∩ Finset.Icc i0 (n - i0))
          have hdisj : Disjoint (Finset.range i0) (E ∩ Finset.Icc i0 (n - i0)) := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            rw [Finset.mem_range] at hk1
            rw [Finset.mem_inter, Finset.mem_Icc] at hk2
            omega
          have hEminus_sub : Eminus ⊆ L := by
            intro k hk
            rcases Finset.mem_union.mp hk with hk1 | hk2
            · rw [Finset.mem_range] at hk1
              exact hi0_sub (mem_symTrunc_iff.mpr ⟨by omega, Or.inl hk1⟩)
            · exact hE_sub_L (Finset.mem_inter.mp hk2).1
          have hEminus_card : d + 1 ≤ Eminus.card := by
            dsimp only [Eminus]
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_range]
            omega
          have hni0_mem : n - i0 ∈ lStep n d L := by
            change n - i0 ∈ lStepInterval 0 n d L
            rw [mem_lStepInterval]
            refine ⟨Nat.zero_le _, by omega, Or.inr (Or.inr ?_)⟩
            have hsub_f : Eminus ⊆ L.filter (· ≤ n - i0) := fun t ht => by
              refine Finset.mem_filter.mpr ⟨hEminus_sub ht, ?_⟩
              rcases Finset.mem_union.mp ht with ht1 | ht2
              · rw [Finset.mem_range] at ht1; omega
              · exact (Finset.mem_Icc.mp (Finset.mem_inter.mp ht2).2).2
            exact hEminus_card.trans (Finset.card_le_card hsub_f)
          rw [hL_fixed] at hni0_mem
          exact hni0_not hni0_mem
      have hdiff_eq : E \ symTrunc n i0 = E ∩ Finset.Icc i0 (n - i0) := by
        ext k
        simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_Icc, mem_symTrunc_iff]
        constructor
        · rintro ⟨hkE, hnt⟩
          have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE hkE))
          exact ⟨hkE, by omega, by omega⟩
        · rintro ⟨hkE, h1, h2⟩
          exact ⟨hkE, fun ⟨_, hk⟩ => by omega⟩
      refine ⟨i0, hi0_le_d, hi0_le_d, ?_, by rw [hdiff_eq]; exact hmid_card⟩
      intro hfull
      have hLfull : L ∪ symTrunc n i0 = L :=
        Finset.union_eq_left.mpr hi0_sub
      have hfull' : Finset.range (n + 1) ⊆ L := by
        rw [← hLfull, ← hfull]
        exact Finset.union_subset (hE_sub_L.trans Finset.subset_union_left) Finset.subset_union_right
      exact hne (Finset.Subset.antisymm hL_range hfull')
    · rintro ⟨i, hi, hadm⟩
      have hadm_L := (lemma3_8_admitting_lBar_iff hE hd hi).mp hadm
      intro hfull
      rw [hfull] at hadm_L
      exact hadm_L.2.1 (Finset.Subset.antisymm
        (Finset.union_subset (Finset.Subset.refl _) (symTrunc_subset_range n i))
        Finset.subset_union_left)
  · constructor
    · intro hbar
      have hstep : lStep n d E = E := by
        calc lStep n d E = lStep n d (lBar n d E) := by rw [hbar]
          _ = lBar n d E := hL_fixed
          _ = E := hbar
      by_cases hcard : E.card ≤ d
      · have h0 : E.card - d = 0 := Nat.sub_eq_zero_of_le hcard
        rw [h0, symTrunc_zero]
        exact Finset.empty_subset E
      · have hcard' : d + 1 ≤ E.card := by omega
        let e := E.orderEmbOfFin rfl
        have hsorted := lStepInterval_eq_sorted_intervals hE_Icc hcard'
        change lStepInterval 0 n d E = E at hstep
        rw [hsorted] at hstep
        have hlo_sub : Finset.Icc 0 (e ⟨E.card - d - 1, by omega⟩) ⊆ E := by
          intro k hk
          rw [← hstep]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ hk)
        have hhi_sub : Finset.Icc (e ⟨d, by omega⟩) n ⊆ E := by
          intro k hk
          rw [← hstep]
          exact Finset.mem_union_right _ hk
        let loE := E.filter (· ≤ e ⟨E.card - d - 1, by omega⟩)
        have hlo_eq : loE = Finset.Icc 0 (e ⟨E.card - d - 1, by omega⟩) := by
          apply Finset.Subset.antisymm
          · intro k hk
            exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hk).2⟩
          · intro k hk
            exact Finset.mem_filter.mpr ⟨hlo_sub hk, (Finset.mem_Icc.mp hk).2⟩
        have hlo_card : loE.card = E.card - d := by
          have hbij : (Finset.range (E.card - d)).card = loE.card := by
            refine Finset.card_bij (fun m hm => e ⟨m, by rw [Finset.mem_range] at hm; omega⟩)
              ?_ ?_ ?_
            · intro m hm
              rw [Finset.mem_range] at hm
              exact Finset.mem_filter.mpr
                ⟨Finset.orderEmbOfFin_mem E rfl _,
                 e.monotone (by simp only [Fin.le_def]; omega)⟩
            · intro m1 _ m2 _ heq
              exact congrArg Fin.val (e.injective heq)
            · intro k hk
              have hkE := (Finset.mem_filter.mp hk).1
              have hkIm : k ∈ Finset.univ.image e := by
                rw [Finset.image_orderEmbOfFin_univ]
                exact hkE
              rcases Finset.mem_image.mp hkIm with ⟨r, _, rfl⟩
              have hr_le : r ≤ ⟨E.card - d - 1, by omega⟩ :=
                e.le_iff_le.mp (Finset.mem_filter.mp hk).2
              exact ⟨r.1, Finset.mem_range.mpr (by simp only [Fin.le_def] at hr_le; omega), rfl⟩
          rw [← hbij, Finset.card_range]
        have he_lo : e ⟨E.card - d - 1, by omega⟩ + 1 = E.card - d := by
          have hcard_icc : (Finset.Icc 0 (e ⟨E.card - d - 1, by omega⟩)).card =
              e ⟨E.card - d - 1, by omega⟩ + 1 := by
            rw [Nat.card_Icc]
            omega
          rw [← hlo_eq, hlo_card] at hcard_icc
          exact hcard_icc.symm
        let hiE := E.filter (e ⟨d, by omega⟩ ≤ ·)
        have hhi_eq : hiE = Finset.Icc (e ⟨d, by omega⟩) n := by
          apply Finset.Subset.antisymm
          · intro k hk
            exact Finset.mem_Icc.mpr
              ⟨(Finset.mem_filter.mp hk).2,
               Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE (Finset.mem_filter.mp hk).1))⟩
          · intro k hk
            exact Finset.mem_filter.mpr ⟨hhi_sub hk, (Finset.mem_Icc.mp hk).1⟩
        have hhi_card : hiE.card = E.card - d := by
          have hbij : (Finset.Ico d E.card).card = hiE.card := by
            refine Finset.card_bij (fun m hm => e ⟨m, (Finset.mem_Ico.mp hm).2⟩) ?_ ?_ ?_
            · intro m hm
              rw [Finset.mem_Ico] at hm
              exact Finset.mem_filter.mpr
                ⟨Finset.orderEmbOfFin_mem E rfl _,
                 e.monotone (by simp only [Fin.le_def]; exact hm.1)⟩
            · intro m1 _ m2 _ heq
              exact congrArg Fin.val (e.injective heq)
            · intro k hk
              have hkE := (Finset.mem_filter.mp hk).1
              have hkIm : k ∈ Finset.univ.image e := by
                rw [Finset.image_orderEmbOfFin_univ]
                exact hkE
              rcases Finset.mem_image.mp hkIm with ⟨r, _, rfl⟩
              have hr_ge : ⟨d, by omega⟩ ≤ r :=
                e.le_iff_le.mp (Finset.mem_filter.mp hk).2
              exact ⟨r.1, Finset.mem_Ico.mpr ⟨by simp only [Fin.le_def] at hr_ge; exact hr_ge, r.2⟩,
                rfl⟩
          rw [← hbij, Nat.card_Ico]
        have he_hi_le : e ⟨d, by omega⟩ ≤ n :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE (Finset.orderEmbOfFin_mem E rfl ⟨d, by omega⟩)))
        have he_hi : n + 1 - e ⟨d, by omega⟩ = E.card - d := by
          have hcard_icc : (Finset.Icc (e ⟨d, by omega⟩) n).card = n + 1 - e ⟨d, by omega⟩ := by
            rw [Nat.card_Icc]
          rw [← hhi_eq, hhi_card] at hcard_icc
          exact hcard_icc.symm
        intro k hk
        rw [mem_symTrunc_iff] at hk
        rcases hk.2 with h1 | h2
        · exact hlo_sub (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
        · exact hhi_sub (Finset.mem_Icc.mpr ⟨by omega, hk.1⟩)
    · intro hT
      by_cases hcard : E.card ≤ d
      · by_cases hd0 : d = 0
        · subst hd0
          have hE0 : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
          have hbar0 := ((prop3_7_bar_recursion hE_Icc).1 rfl).1 hE0
          exact hbar0.trans hE0.symm
        · by_cases hn2 : 2 ≤ n
          · exact ((prop3_7_bar_recursion hE_Icc).2.2 hn2 (Nat.pos_of_ne_zero hd0) hd).1 hcard
          · exact (prop3_7_bar_recursion hE_Icc).2.1 (by omega)
      · have hcard' : d + 1 ≤ E.card := by omega
        have hstep_eq : lStep n d E = E := by
          apply Finset.Subset.antisymm _ (subset_lStepInterval hE_Icc)
          intro k hk
          change k ∈ lStepInterval 0 n d E at hk
          rw [mem_lStepInterval] at hk
          rcases hk with ⟨_, hkn, hkE | hkge | hkle⟩
          · exact hkE
          · by_contra hk_not
            have hk_not_T : k ∉ symTrunc n (E.card - d) := fun ht => hk_not (hT ht)
            have hk_ge_T : E.card - d ≤ k := by
              rw [mem_symTrunc_iff] at hk_not_T
              omega
            have hTlo : Finset.range (E.card - d) ⊆ E := fun t ht =>
              hT (mem_symTrunc_iff.mpr ⟨by
                rw [Finset.mem_range] at ht
                have hEc : E.card ≤ n + 1 := by
                  simpa using Finset.card_le_card hE
                omega, Or.inl (Finset.mem_range.mp ht)⟩)
            have hdisj : Disjoint (Finset.range (E.card - d)) (E.filter (k ≤ ·)) := by
              rw [Finset.disjoint_left]
              intro t ht1 ht2
              rw [Finset.mem_range] at ht1
              rw [Finset.mem_filter] at ht2
              omega
            have hU_sub : Finset.range (E.card - d) ∪ E.filter (k ≤ ·) ⊆ E :=
              Finset.union_subset hTlo (Finset.filter_subset _ _)
            have hU_card := Finset.card_le_card hU_sub
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hU_card
            omega
          · by_contra hk_not
            have hk_not_T : k ∉ symTrunc n (E.card - d) := fun ht => hk_not (hT ht)
            have hk_le_T : k + (E.card - d) ≤ n := by
              rw [mem_symTrunc_iff] at hk_not_T
              omega
            have hThi : Finset.Icc (n + 1 - (E.card - d)) n ⊆ E := fun t ht => by
              rw [Finset.mem_Icc] at ht
              exact hT (mem_symTrunc_iff.mpr ⟨ht.2, Or.inr (by omega)⟩)
            have hdisj : Disjoint (Finset.Icc (n + 1 - (E.card - d)) n) (E.filter (· ≤ k)) := by
              rw [Finset.disjoint_left]
              intro t ht1 ht2
              rw [Finset.mem_Icc] at ht1
              rw [Finset.mem_filter] at ht2
              omega
            have hU_sub : Finset.Icc (n + 1 - (E.card - d)) n ∪ E.filter (· ≤ k) ⊆ E :=
              Finset.union_subset hThi (Finset.filter_subset _ _)
            have hU_card := Finset.card_le_card hU_sub
            rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc] at hU_card
            have hEc : E.card ≤ n + 1 := by
              simpa using Finset.card_le_card hE
            omega
        apply Finset.Subset.antisymm _ hE_sub_L
        intro k hk
        rcases (mem_lBarInterval_iff_exists_iterate hE_Icc).mp hk with ⟨m, hm⟩
        have hm_eq : (lStepInterval 0 n d)^[m] E = E := by
          clear hm
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply', ih]
            exact hstep_eq
        rwa [hm_eq] at hm

/-- Pointwise swap hyperplane `(X_{p t} - X_{q t})` over `R`. -/
def swapHyp (R : Type*) [CommRing R] {n i : ℕ} (p q : Fin i → Fin n) (t : Fin i) :
    AffineHyperplane R n where
  normal := fun r => if r = p t then 1 else if r = q t then -1 else 0
  offset := 0

/-- `swapHyp` has nonzero normal whenever `p t ≠ q t` and `[Nontrivial R]`. -/
theorem swapHyp_normal_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {n i : ℕ}
    {p q : Fin i → Fin n} {t : Fin i} (_hne : p t ≠ q t) :
    (swapHyp R p q t).normal ≠ 0 := by
  intro h
  have := congrFun h (p t)
  simp [swapHyp] at this

/-- Evaluates `(swapHyp R p q t).containsBool y` iff `y (p t) = y (q t)` (over `[Field F]`). -/
theorem swapHyp_containsBool_iff {F : Type*} [Field F] {n i : ℕ}
    {p q : Fin i → Fin n} (hpq : ∀ t, p t ≠ q t) (t : Fin i) (y : Fin n → Bool) :
    (swapHyp F p q t).containsBool y ↔ y (p t) = y (q t) := by
  unfold AffineHyperplane.containsBool AffineHyperplane.evalBool swapHyp
  have hne := hpq t
  have hsum : (∑ r : Fin n, if y r = true then
      (if r = p t then (1 : F) else if r = q t then -1 else 0) else 0) =
      (if y (p t) = true then (1 : F) else 0) - (if y (q t) = true then 1 else 0) := by
    have hpt : ∀ r : Fin n, (if y r = true then
        (if r = p t then (1 : F) else if r = q t then -1 else 0) else 0) =
        (if r = p t then (if y (p t) = true then 1 else 0) else 0) -
        (if r = q t then (if y (q t) = true then 1 else 0) else 0) := fun r => by
      by_cases hrp : r = p t
      · subst hrp; simp [hne]
      · by_cases hrq : r = q t
        · subst hrq; simp only [hne.symm, ↓reduceIte]; cases y (q t) <;> simp
        · simp [hrp, hrq]
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib]
    simp
  rw [hsum, sub_eq_zero]
  cases hp : y (p t) <;> cases hq : y (q t) <;> simp

/-- **Constructive Pointwise `Lemma 4.1(b)` (`swapPairHyperplanes`):**
for any `x : Fin n → Bool` with `i ≤ hammingWeight x ≤ n - i` (i.e. `hammingWeight x ∉ T_{n, i}`),
produces an explicit list `C` of `i` non-degenerate hyperplanes (`normal ≠ 0`) that covers
every point of `T_{n, i}` and misses `x`. -/
theorem swapPairHyperplanes {F : Type*} [Field F] {n i : ℕ} (x : Fin n → Bool)
    (hi1 : i ≤ hammingWeight x) (hi0 : i ≤ n - hammingWeight x) :
    ∃ C : List (AffineHyperplane F n), C.length = i ∧ (∀ H ∈ C, H.normal ≠ 0) ∧
      (∀ y : Fin n → Bool, hammingWeight y ∈ symTrunc n i → ∃ H ∈ C, H.containsBool y) ∧
      (¬ ∃ H ∈ C, H.containsBool x) := by
  classical
  have hsx : i ≤ (suppSet x).card := by simpa [card_suppSet] using hi1
  have hsc : i ≤ (suppSet x)ᶜ.card := by
    have := Finset.card_add_card_compl (suppSet x)
    rw [card_suppSet, Fintype.card_fin] at this
    omega
  obtain ⟨A, hAs, hAc⟩ := Finset.exists_subset_card_eq hsx
  obtain ⟨B, hBs, hBc⟩ := Finset.exists_subset_card_eq hsc
  let p : Fin i → Fin n := fun t => A.orderEmbOfFin hAc t
  let q : Fin i → Fin n := fun t => B.orderEmbOfFin hBc t
  have hp_mem : ∀ t : Fin i, p t ∈ suppSet x := fun t =>
    hAs (Finset.orderEmbOfFin_mem A hAc t)
  have hq_mem : ∀ t : Fin i, q t ∈ (suppSet x)ᶜ := fun t =>
    hBs (Finset.orderEmbOfFin_mem B hBc t)
  have hp_true : ∀ t : Fin i, x (p t) = true := fun t =>
    (Finset.mem_filter.mp (hp_mem t)).2
  have hq_false : ∀ t : Fin i, x (q t) = false := fun t => by
    have hnot := Finset.mem_compl.mp (hq_mem t)
    cases h : x (q t)
    · rfl
    · exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hpq_disj : ∀ t s : Fin i, p t ≠ q s := fun t s heq => by
    have ht := hp_true t
    have hs := hq_false s
    rw [heq, hs] at ht
    exact Bool.false_ne_true ht
  have hp_inj : Function.Injective p := (A.orderEmbOfFin hAc).injective
  have hq_inj : Function.Injective q := (B.orderEmbOfFin hBc).injective
  let C : List (AffineHyperplane F n) := List.ofFn (swapHyp F p q)
  refine ⟨C, by simp [C], fun H hH => ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).mp hH
    exact swapHyp_normal_ne_zero (hpq_disj t t)
  · by_contra hno
    have hneq : ∀ t : Fin i, y (p t) ≠ y (q t) := fun t heq =>
      hno ⟨swapHyp F p q t, (List.mem_ofFn' _ _).mpr ⟨t, rfl⟩,
        (swapHyp_containsBool_iff (fun s => hpq_disj s s) t y).mpr heq⟩
    let pickT : Fin i → Fin n := fun t => if y (p t) = true then p t else q t
    let pickF : Fin i → Fin n := fun t => if y (p t) = false then p t else q t
    have hpickT_true : ∀ t : Fin i, y (pickT t) = true := fun t => by
      dsimp only [pickT]
      by_cases hp : y (p t) = true
      · simp [hp]
      · have hnp := hneq t
        simp only [hp]
        cases hypt : y (p t) <;> cases hyqt : y (q t) <;> simp_all
    have hpickF_false : ∀ t : Fin i, y (pickF t) = false := fun t => by
      dsimp only [pickF]
      by_cases hp : y (p t) = false
      · simp [hp]
      · have hnp := hneq t
        simp only [hp]
        cases hypt : y (p t) <;> cases hyqt : y (q t) <;> simp_all
    have hpickT_inj : Function.Injective pickT := fun t₁ t₂ heq => by
      dsimp only [pickT] at heq
      split_ifs at heq with h1 h2
      · exact hp_inj heq
      · exact False.elim (hpq_disj t₁ t₂ heq)
      · exact False.elim (hpq_disj t₂ t₁ heq.symm)
      · exact hq_inj heq
    have hpickF_inj : Function.Injective pickF := fun t₁ t₂ heq => by
      dsimp only [pickF] at heq
      split_ifs at heq with h1 h2
      · exact hp_inj heq
      · exact False.elim (hpq_disj t₁ t₂ heq)
      · exact False.elim (hpq_disj t₂ t₁ heq.symm)
      · exact hq_inj heq
    have hw_ge : i ≤ hammingWeight y := by
      have hsub : Finset.univ.image pickT ⊆ suppSet y := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨t, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpickT_true t⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hpickT_inj, Finset.card_univ, Fintype.card_fin,
        card_suppSet] at hle
      exact hle
    have hwc_ge : i ≤ n - hammingWeight y := by
      have hsub : Finset.univ.image pickF ⊆ (suppSet y)ᶜ := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨t, _, rfl⟩
        exact Finset.mem_compl.mpr (Finset.mem_filter.not.mpr fun h => by
          have := h.2
          rw [hpickF_false t] at this
          exact Bool.false_ne_true this)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hpickF_inj, Finset.card_univ, Fintype.card_fin] at hle
      have hc := Finset.card_add_card_compl (suppSet y)
      rw [card_suppSet, Fintype.card_fin] at hc
      omega
    rw [mem_symTrunc_iff] at hy
    omega
  · rintro ⟨H, hH, hxH⟩
    obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).mp hH
    have heq := (swapHyp_containsBool_iff (fun s => hpq_disj s s) t x).mp hxH
    rw [hp_true t, hq_false t] at heq
    exact Bool.false_ne_true heq.symm

/-- Canonical alternating pair hyperplane `X_{2t} - X_{2t+1} = 0` (`t < i`, `2 * i ≤ n`). -/
def altPairHyp (F : Type*) [CommRing F] (n t : ℕ) : AffineHyperplane F n where
  normal := fun r => if r.1 = 2 * t then 1 else if r.1 = 2 * t + 1 then -1 else 0
  offset := 0

/-- `altPairHyp` has nonzero normal when `2 * t + 1 < n` and `[Nontrivial F]`. -/
theorem altPairHyp_normal_ne_zero {F : Type*} [CommRing F] [Nontrivial F] {n t : ℕ}
    (ht : 2 * t + 1 < n) : (altPairHyp F n t).normal ≠ 0 := by
  intro h
  have := congrFun h ⟨2 * t, by omega⟩
  simp [altPairHyp] at this

/-- `altPairHyp F n t` contains `y` iff `y (2t) = y (2t+1)` (`[Field F]`, `2t + 1 < n`). -/
theorem altPairHyp_containsBool_iff {F : Type*} [Field F] {n t : ℕ}
    (ht : 2 * t + 1 < n) (y : Fin n → Bool) :
    (altPairHyp F n t).containsBool y ↔ y ⟨2 * t, by omega⟩ = y ⟨2 * t + 1, ht⟩ := by
  unfold AffineHyperplane.containsBool AffineHyperplane.evalBool altPairHyp
  let p0 : Fin n := ⟨2 * t, by omega⟩
  let q0 : Fin n := ⟨2 * t + 1, ht⟩
  have hne : p0 ≠ q0 := by intro h; have := congrArg Fin.val h; dsimp [p0, q0] at this; omega
  have hsum : (∑ r : Fin n, if y r = true then
      (if r.1 = 2 * t then (1 : F) else if r.1 = 2 * t + 1 then -1 else 0) else 0) =
      (if y p0 = true then (1 : F) else 0) - (if y q0 = true then 1 else 0) := by
    have hpt : ∀ r : Fin n, (if y r = true then
        (if r.1 = 2 * t then (1 : F) else if r.1 = 2 * t + 1 then -1 else 0) else 0) =
        (if r = p0 then (if y p0 = true then 1 else 0) else 0) -
        (if r = q0 then (if y q0 = true then 1 else 0) else 0) := fun r => by
      by_cases hrp : r = p0
      · subst hrp; simp [p0, q0, hne]
      · by_cases hrq : r = q0
        · rw [hrq]
          have h2 : q0.1 = 2 * t + 1 := rfl
          simp only [h2, ↓reduceIte, hne.symm]
          cases y q0 <;> simp
        · have h1 : r.1 ≠ 2 * t := fun h => hrp (Fin.ext h)
          have h2 : r.1 ≠ 2 * t + 1 := fun h => hrq (Fin.ext h)
          simp [h1, h2, hrp, hrq]
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib]
    simp
  rw [hsum, sub_eq_zero]
  cases hp : y p0 <;> cases hq : y q0 <;> simp

/-- Repaired canonical witness vector `(10)^i 1^{j - i} 0^{n - i - j} ∈ {0, 1}^n` of exact length
`n` (`[Venkitesh22-E4]`), for `i ≤ j ≤ n - i`. -/
def canonWitnessVec (n i j : ℕ) : Fin n → Bool :=
  fun r => if r.1 < 2 * i then decide (r.1 % 2 = 0) else decide (r.1 < i + j)

/-- `canonWitnessVec n i j` has exact Hamming weight `j` whenever `i ≤ j` and `j + i ≤ n`. -/
theorem hammingWeight_canonWitnessVec {n i j : ℕ} (hi : i ≤ j) (hj : j + i ≤ n) :
    hammingWeight (canonWitnessVec n i j) = j := by
  unfold hammingWeight canonWitnessVec
  have heq_f : (Finset.univ.filter fun r : Fin n =>
      (if r.1 < 2 * i then decide (r.1 % 2 = 0) else decide (r.1 < i + j)) = true).card =
      ((Finset.range i).image (fun t => 2 * t) ∪ Finset.Ico (2 * i) (i + j)).card := by
    refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      by_cases hr2i : r.1 < 2 * i
      · simp only [hr2i, ↓reduceIte, decide_eq_true_eq] at hr
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r.1 / 2, ?_, by omega⟩)
        rw [Finset.mem_range]; omega
      · simp only [hr2i, ↓reduceIte, decide_eq_true_eq] at hr
        exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hr⟩)
    · intro r1 _ r2 _ h; exact Fin.ext h
    · intro m hm
      rcases Finset.mem_union.mp hm with hm1 | hm2
      · rcases Finset.mem_image.mp hm1 with ⟨t, ht, rfl⟩
        rw [Finset.mem_range] at ht
        refine ⟨⟨2 * t, by omega⟩, ?_, rfl⟩
        simp [show 2 * t < 2 * i by omega]
      · rw [Finset.mem_Ico] at hm2
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        have hnlt : ¬ m < 2 * i := by omega
        simp [hnlt, hm2.2]
  have hdisj : Disjoint ((Finset.range i).image (fun t => 2 * t)) (Finset.Ico (2 * i) (i + j)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_image.mp hm1 with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    rw [Finset.mem_Ico] at hm2
    omega
  rw [heq_f, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun a b h => by omega),
    Finset.card_range, Nat.card_Ico]
  omega

/-- Every `altPairHyp F n t` (`t < i`) misses `canonWitnessVec n i j`, while `altPairHyp` covers
`symTrunc n i`. -/
theorem altPairHyp_covers_symTrunc_misses_canon {F : Type*} [Field F] {n i : ℕ}
    (hi : 2 * i ≤ n) :
    let C := (List.range i).map (altPairHyp F n)
    C.length = i ∧ (∀ H ∈ C, H.normal ≠ 0) ∧
    (∀ y : Fin n → Bool, hammingWeight y ∈ symTrunc n i → ∃ H ∈ C, H.containsBool y) ∧
    ∀ j : ℕ, i ≤ j → j + i ≤ n → ¬ ∃ H ∈ C, H.containsBool (canonWitnessVec n i j) := by
  intro C
  refine ⟨by simp [C], fun H hH => ?_, fun y hy => ?_, fun j _ _ hcov => ?_⟩
  · rcases List.mem_map.mp hH with ⟨t, ht, rfl⟩
    rw [List.mem_range] at ht
    exact altPairHyp_normal_ne_zero (by omega)
  · by_contra hno
    have hneq : ∀ t : Fin i,
        y ⟨2 * t.1, by omega⟩ ≠ y ⟨2 * t.1 + 1, by omega⟩ := fun t heq =>
      hno ⟨altPairHyp F n t.1, List.mem_map.mpr ⟨t.1, List.mem_range.mpr t.2, rfl⟩,
        (altPairHyp_containsBool_iff (by omega) y).mpr heq⟩
    let pickT : Fin i → Fin n := fun t =>
      if y ⟨2 * t.1, by omega⟩ = true then ⟨2 * t.1, by omega⟩ else ⟨2 * t.1 + 1, by omega⟩
    let pickF : Fin i → Fin n := fun t =>
      if y ⟨2 * t.1, by omega⟩ = false then ⟨2 * t.1, by omega⟩ else ⟨2 * t.1 + 1, by omega⟩
    have hpickT_true : ∀ t : Fin i, y (pickT t) = true := fun t => by
      dsimp only [pickT]
      have hnt := hneq t
      split_ifs with h
      · exact h
      · cases h0 : y ⟨2 * t.1, by omega⟩ <;> cases h1 : y ⟨2 * t.1 + 1, by omega⟩ <;> simp_all
    have hpickF_false : ∀ t : Fin i, y (pickF t) = false := fun t => by
      dsimp only [pickF]
      have hnt := hneq t
      split_ifs with h
      · exact h
      · cases h0 : y ⟨2 * t.1, by omega⟩ <;> cases h1 : y ⟨2 * t.1 + 1, by omega⟩ <;> simp_all
    have hpickT_inj : Function.Injective pickT := fun t₁ t₂ heq => by
      dsimp only [pickT] at heq
      split_ifs at heq <;> have hv := congrArg Fin.val heq <;> dsimp only at hv <;> ext <;> omega
    have hpickF_inj : Function.Injective pickF := fun t₁ t₂ heq => by
      dsimp only [pickF] at heq
      split_ifs at heq <;> have hv := congrArg Fin.val heq <;> dsimp only at hv <;> ext <;> omega
    have hw_ge : i ≤ hammingWeight y := by
      have hsub : Finset.univ.image pickT ⊆ suppSet y := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨t, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpickT_true t⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hpickT_inj, Finset.card_univ, Fintype.card_fin,
        card_suppSet] at hle
      exact hle
    have hwc_ge : i ≤ n - hammingWeight y := by
      have hsub : Finset.univ.image pickF ⊆ (suppSet y)ᶜ := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨t, _, rfl⟩
        exact Finset.mem_compl.mpr (Finset.mem_filter.not.mpr fun h => by
          have := h.2; rw [hpickF_false t] at this; exact Bool.false_ne_true this)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hpickF_inj, Finset.card_univ, Fintype.card_fin] at hle
      have hc := Finset.card_add_card_compl (suppSet y)
      rw [card_suppSet, Fintype.card_fin] at hc
      omega
    rw [mem_symTrunc_iff] at hy
    omega
  · rcases hcov with ⟨H, hH, hxH⟩
    rcases List.mem_map.mp hH with ⟨t, ht, rfl⟩
    rw [List.mem_range] at ht
    have heq := (altPairHyp_containsBool_iff (by omega) (canonWitnessVec n i j)).mp hxH
    have h1 : canonWitnessVec n i j ⟨2 * t, by omega⟩ = true := by
      simp [canonWitnessVec, show 2 * t < 2 * i by omega]
    have h2 : canonWitnessVec n i j ⟨2 * t + 1, by omega⟩ = false := by
      simp [canonWitnessVec, show 2 * t + 1 < 2 * i by omega]
    rw [h1, h2] at heq
    exact Bool.false_ne_true heq.symm

/-- **Lemma 4.1(b):** for `d ≤ n` and `i : ℕ`:
- if `i ≤ d`, then `h-cl_{n, d}(T_{n, i}) = T_{n, i}` (and `h*-cl_{n, d}(T_{n, i}) = T_{n, i}`);
- if `d < i`, then `h-cl_{n, d}(T_{n, i}) = {0, 1}^n` (and `h*-cl_{n, d}(T_{n, i}) = [0, n]`). -/
theorem lemma4_1b_hClosure_symTrunc {F : Type*} [Field F] [CharZero F] {n d i : ℕ}
    (hd : d ≤ n) :
    (i ≤ d →
      hClosurePts n F d (cubeWeightSet n (symTrunc n i)) = cubeWeightSet n (symTrunc n i) ∧
      hStarClosure n F d (symTrunc n i) = symTrunc n i) ∧
    (d < i →
      hClosurePts n F d (cubeWeightSet n (symTrunc n i)) = Finset.univ ∧
      hStarClosure n F d (symTrunc n i) = Finset.range (n + 1)) := by
  constructor
  · intro hid
    have hpts : hClosurePts n F d (cubeWeightSet n (symTrunc n i)) =
        cubeWeightSet n (symTrunc n i) := by
      apply Finset.Subset.antisymm _ (subset_hClosurePts _)
      intro x hx
      rw [mem_cubeWeightSet]
      by_contra hxnot
      have hwx := hammingWeight_le x
      have hmid := (notMem_symTrunc_iff hwx).mp hxnot
      obtain ⟨C, hClen, _, hCcov, hxmiss⟩ :=
        swapPairHyperplanes (F := F) x hmid.1 (by omega)
      have hprod := hyperplaneProdPoly_of_hyperplaneCover C
      rcases hprod.1 with ⟨L, hL, hLprod, hLdeg⟩
      have hP : IsHyperplaneProdPoly n F d (C.map hyperplaneToPoly).prod :=
        ⟨L, hL, hLprod, hLdeg.trans (hClen.symm ▸ hid)⟩
      have hvan : ∀ y ∈ cubeWeightSet n (symTrunc n i),
          evalBoolPoly (C.map hyperplaneToPoly).prod y = 0 := fun y hy =>
        (hprod.2 y).mpr (hCcov y (mem_cubeWeightSet.mp hy))
      have hx0 := mem_hClosurePts.mp hx _ hP hvan
      exact hxmiss ((hprod.2 x).mp hx0)
    refine ⟨hpts, ?_⟩
    apply cubeWeightSet_inj ((prop2_2_closure_properties n F).2.2.2.2.2.1 d (symTrunc n i))
      (symTrunc_subset_range n i)
    rw [cubeWeightSet_hStarClosure_eq, hpts]
  · intro hdi
    have hT_full : symTrunc n i ⊆ Finset.range (n + 1) := symTrunc_subset_range n i
    have hrange_sub : Finset.range (n + 1) ⊆ hStarClosure n F d (symTrunc n i) := by
      by_cases hgt : n < 2 * i
      · rw [symTrunc_eq_range_of_gt hgt]
        exact (prop2_2_closure_properties n F).2.2.2.2.2.2.1 d (Finset.Subset.refl _)
      · have hle : 2 * i ≤ n := Nat.le_of_not_gt hgt
        let A : Finset ℕ := Finset.range (d + 1)
        have hA_sub : A ⊆ symTrunc n i := fun k hk => by
          rw [Finset.mem_range] at hk
          exact mem_symTrunc_iff.mpr ⟨by omega, Or.inl (by omega)⟩
        have hA_full : A ⊆ Finset.range (n + 1) := hA_sub.trans hT_full
        have hA_card : d + 1 ≤ A.card := by simp [A]
        have hneA : A.Nonempty := Finset.card_pos.mp (by omega)
        have hA_max : A.max' hneA ≤ d := by
          rw [Finset.max'_le_iff]
          intro t ht
          rw [Finset.mem_range] at ht
          omega
        intro j hj
        rw [Finset.mem_range] at hj
        by_cases hj_lt : j < i
        · have hj_mem : j ∈ symTrunc n i := mem_symTrunc_iff.mpr ⟨by omega, Or.inl hj_lt⟩
          exact (prop2_2_closure_properties n F).2.2.2.2.2.2.1 d hT_full hj_mem
        · have hj_ge : A.max' hneA ≤ j := by omega
          exact (prop2_2_closure_properties n F).2.2.2.2.2.2.2.1 d hA_sub
            (lemma4_1a_hClosureBuilder hA_full hA_card j (by omega) (Or.inr hj_ge))
    have hstar : hStarClosure n F d (symTrunc n i) = Finset.range (n + 1) :=
      Finset.Subset.antisymm ((prop2_2_closure_properties n F).2.2.2.2.2.1 d _) hrange_sub
    refine ⟨?_, hstar⟩
    rw [← cubeWeightSet_hStarClosure_eq, hstar, cubeWeightSet_eq_univ_iff]

/-! ## Section 3: Master Closure & Cover Theorems (`Thms 1.4, 1.5, 1.7, 1.10`) -/

/-- **Theorems 1.7 & 1.10 (Unified Boolean-Cube Closure Identity):**
for every `d ≤ n` and `E ⊆ [0, n]` over `[Field F] [CharZero F]`,
`h-cl_{n, d}(E) = h*-cl_{n, d}(E) = Z-cl_{n, d}(E) = Z*-cl_{n, d}(E) = L̄_{n, d}(E)`. -/
theorem theorem1_7_and_1_10_closures_eq {F : Type*} [Field F] [CharZero F] {n d : ℕ}
    {E : Finset ℕ} (hE : E ⊆ Finset.range (n + 1)) (hd : d ≤ n) :
    hClosurePts n F d (cubeWeightSet n E) = cubeWeightSet n (lBar n d E) ∧
    zClosurePts n F d (cubeWeightSet n E) = cubeWeightSet n (lBar n d E) ∧
    hStarClosure n F d E = lBar n d E ∧
    zStarClosure n F d E = lBar n d E := by
  have hE_Icc : E ⊆ Finset.Icc 0 n := fun k hk =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE hk))⟩
  have hL_sub : lBar n d E ⊆ Finset.range (n + 1) := lBar_subset_range hE
  have hL_sub_Z : lBar n d E ⊆ zStarClosure n F d E := lBar_subset_zStarClosure hE hd
  have hh_sub_L : hClosurePts n F d (cubeWeightSet n E) ⊆ cubeWeightSet n (lBar n d E) := by
    intro x hx
    rw [mem_cubeWeightSet]
    by_contra hxnot
    let L := lBar n d E
    have hL_ne : L ≠ Finset.range (n + 1) := fun hfull => by
      have hwx_mem : hammingWeight x ∈ L := by
        rw [hfull]
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le x))
      exact hxnot hwx_mem
    have hE_sub_L : E ⊆ L := subset_lBarInterval hE_Icc
    have hL_fixed : lStep n d L = L := lStepInterval_lBarInterval_eq hE_Icc
    by_cases hcard : E.card ≤ d
    · have hL_eq : L = E := by
        by_cases hd0 : d = 0
        · subst hd0
          have hE0 : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
          have hbar0 := ((prop3_7_bar_recursion hE_Icc).1 rfl).1 hE0
          exact hbar0.trans hE0.symm
        · by_cases hn2 : 2 ≤ n
          · exact ((prop3_7_bar_recursion hE_Icc).2.2 hn2 (Nat.pos_of_ne_zero hd0) hd).1 hcard
          · exact (prop3_7_bar_recursion hE_Icc).2.1 (by omega)
      change hammingWeight x ∉ L at hxnot
      rw [hL_eq] at hxnot
      rcases isHyperplaneProdPoly_sliceProdPoly F n E with ⟨Ls, hLs, hLs_prod, hLs_deg⟩
      have hP : IsHyperplaneProdPoly n F d (sliceProdPoly F n E) :=
        ⟨Ls, hLs, hLs_prod, hLs_deg.trans hcard⟩
      have hvan : ∀ y ∈ cubeWeightSet n E, evalBoolPoly (sliceProdPoly F n E) y = 0 := fun y hy =>
        (evalBoolPoly_sliceProdPoly_eq_zero_iff y).mpr (mem_cubeWeightSet.mp hy)
      have hx0 := mem_hClosurePts.mp hx _ hP hvan
      rw [evalBoolPoly_sliceProdPoly_eq_zero_iff] at hx0
      exact hxnot hx0
    · let i0 := maxTruncContained n L
      have hi0_props := symTrunc_maxTruncContained_subset n L
      have hi0_half : 2 * i0 ≤ n := hi0_props.1
      have hi0_sub : symTrunc n i0 ⊆ L := hi0_props.2
      have hi0_le_d : i0 ≤ d := by
        by_contra hgt
        have hd1 : d + 1 ≤ i0 := by omega
        let A := Finset.range (d + 1)
        have hA_sub : A ⊆ L := fun k hk => by
          rw [Finset.mem_range] at hk
          exact hi0_sub (mem_symTrunc_iff.mpr ⟨by omega, Or.inl (by omega)⟩)
        have hL_Icc : L ⊆ Finset.Icc 0 n := lBarInterval_subset_Icc hE_Icc
        have hL_full : lStep n d L = Finset.range (n + 1) := by
          apply Finset.Subset.antisymm (lStep_subset_range n d L)
          intro k hk
          rw [Finset.mem_range] at hk
          by_cases hkA : k ≤ d
          · exact subset_lStepInterval hL_Icc (hA_sub (Finset.mem_range.mpr (by omega)))
          · have hsub_f : A ⊆ L.filter (· ≤ k) := fun t ht =>
              Finset.mem_filter.mpr ⟨hA_sub ht, by rw [Finset.mem_range] at ht; omega⟩
            have hcard_f : d + 1 ≤ (L.filter (· ≤ k)).card := by
              have := Finset.card_le_card hsub_f
              simpa [A] using this
            change k ∈ lStepInterval 0 n d L
            exact mem_lStepInterval.mpr ⟨Nat.zero_le _, by omega, Or.inr (Or.inr hcard_f)⟩
        rw [hL_fixed] at hL_full
        exact hL_ne hL_full
      have hor : i0 ∉ L ∨ n - i0 ∉ L := by
        by_contra hboth
        push Not at hboth
        by_cases heq : 2 * (i0 + 1) ≤ n
        · have hsub_next : symTrunc n (i0 + 1) ⊆ L := by
            intro k hk
            rw [mem_symTrunc_iff] at hk
            rcases hk.2 with h1 | h2
            · by_cases hki : k = i0
              · subst hki; exact hboth.1
              · exact hi0_sub (mem_symTrunc_iff.mpr ⟨hk.1, Or.inl (by omega)⟩)
            · by_cases hki : k = n - i0
              · subst hki; exact hboth.2
              · exact hi0_sub (mem_symTrunc_iff.mpr ⟨hk.1, Or.inr (by omega)⟩)
          have hle := le_maxTruncContained heq hsub_next
          omega
        · have hsub_full : Finset.range (n + 1) ⊆ L := by
            intro k hk
            rw [Finset.mem_range] at hk
            by_cases hmem : k ∈ symTrunc n i0
            · exact hi0_sub hmem
            · have hmid := (notMem_symTrunc_iff (by omega)).mp hmem
              have hcases : k = i0 ∨ k = n - i0 := by omega
              rcases hcases with rfl | rfl
              · exact hboth.1
              · exact hboth.2
          exact hL_ne (Finset.Subset.antisymm hL_sub hsub_full)
      let E_mid := E ∩ Finset.Icc i0 (n - i0)
      have hmid_card : E_mid.card ≤ d - i0 := by
        by_contra hgt
        have hge : d - i0 + 1 ≤ E_mid.card := by omega
        rcases hor with hi0_not | hni0_not
        · let Eplus := Finset.Icc (n + 1 - i0) n ∪ E_mid
          have hdisj : Disjoint (Finset.Icc (n + 1 - i0) n) E_mid := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            rw [Finset.mem_Icc] at hk1
            rw [Finset.mem_inter, Finset.mem_Icc] at hk2
            omega
          have hEplus_sub : Eplus ⊆ L := by
            intro k hk
            rcases Finset.mem_union.mp hk with hk1 | hk2
            · rw [Finset.mem_Icc] at hk1
              exact hi0_sub (mem_symTrunc_iff.mpr ⟨hk1.2, Or.inr (by omega)⟩)
            · exact hE_sub_L (Finset.mem_inter.mp hk2).1
          have hEplus_card : d + 1 ≤ Eplus.card := by
            dsimp only [Eplus]
            rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc]
            omega
          have hi0_mem : i0 ∈ lStep n d L := by
            change i0 ∈ lStepInterval 0 n d L
            rw [mem_lStepInterval]
            refine ⟨Nat.zero_le _, by omega, Or.inr (Or.inl ?_)⟩
            have hsub_f : Eplus ⊆ L.filter (i0 ≤ ·) := fun t ht => by
              refine Finset.mem_filter.mpr ⟨hEplus_sub ht, ?_⟩
              rcases Finset.mem_union.mp ht with ht1 | ht2
              · rw [Finset.mem_Icc] at ht1; omega
              · exact (Finset.mem_Icc.mp (Finset.mem_inter.mp ht2).2).1
            exact hEplus_card.trans (Finset.card_le_card hsub_f)
          rw [hL_fixed] at hi0_mem
          exact hi0_not hi0_mem
        · let Eminus := Finset.range i0 ∪ E_mid
          have hdisj : Disjoint (Finset.range i0) E_mid := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            rw [Finset.mem_range] at hk1
            rw [Finset.mem_inter, Finset.mem_Icc] at hk2
            omega
          have hEminus_sub : Eminus ⊆ L := by
            intro k hk
            rcases Finset.mem_union.mp hk with hk1 | hk2
            · rw [Finset.mem_range] at hk1
              exact hi0_sub (mem_symTrunc_iff.mpr ⟨by omega, Or.inl hk1⟩)
            · exact hE_sub_L (Finset.mem_inter.mp hk2).1
          have hEminus_card : d + 1 ≤ Eminus.card := by
            dsimp only [Eminus]
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_range]
            omega
          have hni0_mem : n - i0 ∈ lStep n d L := by
            change n - i0 ∈ lStepInterval 0 n d L
            rw [mem_lStepInterval]
            refine ⟨Nat.zero_le _, by omega, Or.inr (Or.inr ?_)⟩
            have hsub_f : Eminus ⊆ L.filter (· ≤ n - i0) := fun t ht => by
              refine Finset.mem_filter.mpr ⟨hEminus_sub ht, ?_⟩
              rcases Finset.mem_union.mp ht with ht1 | ht2
              · rw [Finset.mem_range] at ht1; omega
              · exact (Finset.mem_Icc.mp (Finset.mem_inter.mp ht2).2).2
            exact hEminus_card.trans (Finset.card_le_card hsub_f)
          rw [hL_fixed] at hni0_mem
          exact hni0_not hni0_mem
      have hx_not_T : hammingWeight x ∉ symTrunc n i0 := fun h => hxnot (hi0_sub h)
      have hwx := hammingWeight_le x
      have hx_mid := (notMem_symTrunc_iff hwx).mp hx_not_T
      obtain ⟨C1, hC1len, _, hC1cov, hC1miss⟩ :=
        swapPairHyperplanes (F := F) x hx_mid.1 (by omega)
      let C := C1 ++ E_mid.toList.map (sliceHyperplane F n)
      have hClen : C.length ≤ d := by
        simp only [C, List.length_append, List.length_map, Finset.length_toList, hC1len]
        omega
      have hprod := hyperplaneProdPoly_of_hyperplaneCover C
      rcases hprod.1 with ⟨Lc, hLc, hLc_prod, hLc_deg⟩
      have hP : IsHyperplaneProdPoly n F d (C.map hyperplaneToPoly).prod :=
        ⟨Lc, hLc, hLc_prod, hLc_deg.trans hClen⟩
      have hvan : ∀ y ∈ cubeWeightSet n E,
          evalBoolPoly (C.map hyperplaneToPoly).prod y = 0 := fun y hy => by
        rw [hprod.2 y]
        have hyE := mem_cubeWeightSet.mp hy
        have hyn := hammingWeight_le y
        by_cases hyT : hammingWeight y ∈ symTrunc n i0
        · obtain ⟨H, hH, hyH⟩ := hC1cov y hyT
          exact ⟨H, List.mem_append_left _ hH, hyH⟩
        · have hy_mid_w := (notMem_symTrunc_iff hyn).mp hyT
          have hy_mid : hammingWeight y ∈ E_mid :=
            Finset.mem_inter.mpr ⟨hyE, Finset.mem_Icc.mpr ⟨hy_mid_w.1, by omega⟩⟩
          exact ⟨sliceHyperplane F n (hammingWeight y),
            List.mem_append_right _ (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hy_mid, rfl⟩),
            (sliceHyperplane_containsBool_iff y).mpr rfl⟩
      have hx0 := mem_hClosurePts.mp hx _ hP hvan
      rw [hprod.2 x] at hx0
      rcases hx0 with ⟨H, hH, hxH⟩
      rcases List.mem_append.mp hH with hH1 | hH2
      · exact hC1miss ⟨H, hH1, hxH⟩
      · rcases List.mem_map.mp hH2 with ⟨t, ht, rfl⟩
        rw [Finset.mem_toList, Finset.mem_inter] at ht
        rw [sliceHyperplane_containsBool_iff] at hxH
        exact hxnot (hE_sub_L (hxH ▸ ht.1))
  have hh_eq : hClosurePts n F d (cubeWeightSet n E) = cubeWeightSet n (lBar n d E) :=
    Finset.Subset.antisymm hh_sub_L
      ((cubeWeightSet_mono (hL_sub_Z.trans (zStarClosure_subset_hStarClosure E))).trans
        (cubeWeightSet_hStarClosure_subset E))
  have hz_eq : zClosurePts n F d (cubeWeightSet n E) = cubeWeightSet n (lBar n d E) :=
    Finset.Subset.antisymm ((zClosurePts_subset_hClosurePts _).trans hh_eq.le)
      ((cubeWeightSet_mono hL_sub_Z).trans (cubeWeightSet_zStarClosure_subset E))
  have hhStar : hStarClosure n F d E = lBar n d E :=
    cubeWeightSet_inj ((prop2_2_closure_properties n F).2.2.2.2.2.1 d E) hL_sub
      (by rw [cubeWeightSet_hStarClosure_eq, hh_eq])
  have hzStar : zStarClosure n F d E = lBar n d E :=
    cubeWeightSet_inj ((prop2_2_closure_properties n F).1 d E) hL_sub
      (by rw [cubeWeightSet_zStarClosure_eq, hz_eq])
  exact ⟨hh_eq, hz_eq, hhStar, hzStar⟩

/-- Constructive proper hyperplane cover of size `E.card - maxTruncContained n E` using
`altPairHyp` for `T_{n, i*}` and `sliceHyperplane` for `E \ T_{n, i*}`. -/
noncomputable def properHyperplaneCoverWitness (F : Type*) [CommRing F] (n : ℕ) (E : Finset ℕ) :
    List (AffineHyperplane F n) :=
  let iStar := maxTruncContained n E
  (List.range iStar).map (altPairHyp F n) ++
    (E \ symTrunc n iStar).toList.map (sliceHyperplane F n)

/-- Length and proper-cover certification for `properHyperplaneCoverWitness`. -/
theorem properHyperplaneCoverWitness_spec {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {E : Finset ℕ} (hE : E ⊂ Finset.range (n + 1)) :
    (properHyperplaneCoverWitness F n E).length = E.card - maxTruncContained n E ∧
    IsProperHyperplaneCover E (properHyperplaneCoverWitness F n E) := by
  let iStar := maxTruncContained n E
  have hi_props := symTrunc_maxTruncContained_subset n E
  have hi_half : 2 * iStar ≤ n := hi_props.1
  have hi_sub : symTrunc n iStar ⊆ E := hi_props.2
  have hi_card : (symTrunc n iStar).card = 2 * iStar := card_symTrunc_of_le hi_half
  have hdiff_card : (E \ symTrunc n iStar).card = E.card - 2 * iStar := by
    rw [Finset.card_sdiff_of_subset hi_sub, hi_card]
  have h2le : 2 * iStar ≤ E.card := hi_card ▸ Finset.card_le_card hi_sub
  have halt := altPairHyp_covers_symTrunc_misses_canon (F := F) hi_half
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold properHyperplaneCoverWitness
    dsimp only
    rw [List.length_append, List.length_map, List.length_map,
      List.length_range, Finset.length_toList]
    change iStar + (E \ symTrunc n iStar).card = E.card - iStar
    rw [hdiff_card]
    omega
  · intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · exact halt.2.1 H h1
    · rcases List.mem_map.mp h2 with ⟨t, ht, rfl⟩
      rw [Finset.mem_toList, Finset.mem_sdiff] at ht
      have hn1 : 1 ≤ n := by
        have ht_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE.subset ht.1))
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        have ht0 : t = 0 := by omega
        subst ht0
        have hfull : E = Finset.range 1 := by
          ext k; simp only [Finset.mem_range, Nat.lt_one_iff]
          exact ⟨fun hk => by have := Finset.mem_range.mp (hE.subset hk); omega, fun h => h ▸ ht.1⟩
        exact hE.ne hfull
      exact sliceHyperplane_normal_ne_zero hn1
  · intro y hy
    have hyE := mem_cubeWeightSet.mp hy
    by_cases hyT : hammingWeight y ∈ symTrunc n iStar
    · obtain ⟨H, hH, hyH⟩ := halt.2.2.1 y hyT
      exact ⟨H, List.mem_append_left _ hH, hyH⟩
    · have hy_diff : hammingWeight y ∈ E \ symTrunc n iStar := Finset.mem_sdiff.mpr ⟨hyE, hyT⟩
      exact ⟨sliceHyperplane F n (hammingWeight y),
        List.mem_append_right _ (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hy_diff, rfl⟩),
        (sliceHyperplane_containsBool_iff y).mpr rfl⟩
  · intro j hj hjE
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_not_T : j ∉ symTrunc n iStar := fun h => hjE (hi_sub h)
    have hj_mid := (notMem_symTrunc_iff hj_le).mp hj_not_T
    refine ⟨canonWitnessVec n iStar j,
      mem_weightLayer.mpr (hammingWeight_canonWitnessVec hj_mid.1 hj_mid.2), ?_⟩
    rintro ⟨H, hH, hxH⟩
    rcases List.mem_append.mp hH with h1 | h2
    · exact halt.2.2.2 j hj_mid.1 hj_mid.2 ⟨H, h1, hxH⟩
    · rcases List.mem_map.mp h2 with ⟨t, ht, rfl⟩
      rw [Finset.mem_toList, Finset.mem_sdiff] at ht
      rw [sliceHyperplane_containsBool_iff, hammingWeight_canonWitnessVec hj_mid.1 hj_mid.2] at hxH
      exact hjE (hxH ▸ ht.1)

/-- **Theorems 1.4 & 1.5 (Nontrivial & Proper Cover Equalities on `{0, 1}^n`):**
for every proper symmetric set `E ⊂ [0, n]` over `[Field F] [CharZero F]`:
(a) `HC_n(E) = PC_n(E) = min {d ∈ [0, n] : E is d-admitting}`,
(b) `PHC_n(E) = PPC_n(E) = |E| - max {i ∈ [0, ⌊n / 2⌋] : T_{n, i} ⊆ E}`. -/
theorem theorem1_4_and_1_5_cube_covers {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {E : Finset ℕ} (hE : E ⊂ Finset.range (n + 1)) :
    (hcNum n F E = pcNum n F E ∧ pcNum n F E = minAdmitting n E) ∧
    (phcNum n F E = ppcNum n F E ∧ ppcNum n F E = E.card - maxTruncContained n E) := by
  have hEsub : E ⊆ Finset.range (n + 1) := hE.subset
  have hEcard_le : E.card ≤ n := by
    have hlt := Finset.card_lt_card hE
    rw [Finset.card_range] at hlt
    omega
  have hadm_cap : IsDAdmitting n E.card E :=
    ⟨0, Nat.zero_le _, Nat.zero_le _, by simpa using hE.ne, by simp⟩
  have hlem16 := lemma1_6_polyCover_char (F := F) hE
  have hobs19 := obs1_9_hyperplane_closure_bounds (F := F) hE
  have hineq := cover_inequalities (F := F) hE
  have hpc_min : pcNum n F E = minAdmitting n E := by
    have hpc_le : pcNum n F E ≤ minAdmitting n E := by
      refine le_csInf ⟨E.card, hadm_cap⟩ ?_
      intro d hd
      by_cases hd_n : d ≤ n
      · rw [hlem16.1]
        refine Nat.sInf_le ?_
        change zStarClosure n F d E ≠ Finset.range (n + 1)
        rw [(theorem1_7_and_1_10_closures_eq (F := F) hEsub hd_n).2.2.2]
        exact ((prop1_8_lBar_char hEsub hd_n).1).mpr hd
      · have : pcNum n F E ≤ E.card := by
          obtain ⟨C0, hC0len, hC0⟩ := exists_sliceExactCover (F := F) hE
          have hC0p := (cover_implications hE).2.2.1 C0 hC0
          have hC0n := (cover_implications hE).2.2.2 C0 hC0p
          exact hineq.1.trans (Nat.sInf_le ⟨C0, hC0len.le, hC0n⟩)
        omega
    have hmin_le : minAdmitting n E ≤ pcNum n F E := by
      rw [hlem16.1]
      refine le_csInf ⟨E.card, by
        change zStarClosure n F E.card E ≠ Finset.range (n + 1)
        rw [(prop3_2_small_card_closure (F := F) hEsub le_rfl).2.1]
        exact hE.ne⟩ ?_
      intro d hd
      by_cases hd_n : d ≤ n
      · change zStarClosure n F d E ≠ Finset.range (n + 1) at hd
        rw [(theorem1_7_and_1_10_closures_eq (F := F) hEsub hd_n).2.2.2] at hd
        exact Nat.sInf_le (((prop1_8_lBar_char hEsub hd_n).1).mp hd)
      · exact Nat.sInf_le ⟨0, Nat.zero_le _, Nat.zero_le _, by simpa using hE.ne, by simp; omega⟩
    exact le_antisymm hpc_le hmin_le
  have hhc_eq : hcNum n F E = pcNum n F E := by
    apply le_antisymm _ hineq.1
    rw [hobs19.1, hlem16.1]
    refine le_csInf ⟨E.card, by
      change zStarClosure n F E.card E ≠ Finset.range (n + 1)
      rw [(prop3_2_small_card_closure (F := F) hEsub le_rfl).2.1]
      exact hE.ne⟩ ?_
    intro d hd
    by_cases hd_n : d ≤ n
    · refine Nat.sInf_le ?_
      change zStarClosure n F d E ≠ Finset.range (n + 1) at hd
      change hStarClosure n F d E ≠ Finset.range (n + 1)
      have hth := theorem1_7_and_1_10_closures_eq (F := F) hEsub hd_n
      rwa [hth.2.2.1, ← hth.2.2.2]
    · have hc_le_E : hcNum n F E ≤ E.card := by
        obtain ⟨C0, hC0len, hC0⟩ := exists_sliceExactCover (F := F) hE
        exact Nat.sInf_le ⟨C0, hC0len.le, (cover_implications hE).2.2.2 C0 ((cover_implications hE).2.2.1 C0 hC0)⟩
      have hinf_le : sInf {d : ℕ | hStarClosure n F d E ≠ Finset.range (n + 1)} ≤ E.card := by
        rw [← hobs19.1]; exact hc_le_E
      exact hinf_le.trans (by omega)
  have hppc_eq : ppcNum n F E = E.card - maxTruncContained n E := by
    let iStar := maxTruncContained n E
    have hi_props := symTrunc_maxTruncContained_subset n E
    have hi_card : (symTrunc n iStar).card = 2 * iStar := card_symTrunc_of_le hi_props.1
    have h2le : 2 * iStar ≤ E.card := hi_card ▸ Finset.card_le_card hi_props.2
    have hppc_le : ppcNum n F E ≤ E.card - iStar := by
      have hw := properHyperplaneCoverWitness_spec (F := F) hE
      exact hineq.2.2.2.1.trans (Nat.sInf_le ⟨_, hw.1.le, hw.2⟩)
    have hle_ppc : E.card - iStar ≤ ppcNum n F E := by
      rw [hlem16.2]
      refine le_csInf ⟨E.card, (prop3_2_small_card_closure hEsub le_rfl).2.1⟩ ?_
      intro d hd
      by_cases hd_n : d ≤ n
      · change zStarClosure n F d E = E at hd
        rw [(theorem1_7_and_1_10_closures_eq (F := F) hEsub hd_n).2.2.2] at hd
        have hT := ((prop1_8_lBar_char hEsub hd_n).2).mp hd
        have hle_i := le_maxTruncContained_of_ssubset hE hT
        omega
      · omega
    exact le_antisymm hppc_le hle_ppc
  have hphc_eq : phcNum n F E = ppcNum n F E := by
    apply le_antisymm _ hineq.2.2.2.1
    rw [hppc_eq]
    have hw := properHyperplaneCoverWitness_spec (F := F) hE
    exact Nat.sInf_le ⟨_, hw.1.le, hw.2⟩
  exact ⟨⟨hhc_eq, hpc_min⟩, ⟨hphc_eq, hppc_eq⟩⟩

end PNP.Venkitesh22HyperplaneClosureAndAlgCore
