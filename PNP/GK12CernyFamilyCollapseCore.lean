/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.GK12DigraphIntervalCore

/-!
# Černý Families, Unified `n ≥ 1` Interval Collapse, and Pure-`ℤ` Claim 3 Bounds

Combinatorial collapse bounds and exact integer inequalities supporting Theorem 3.2 of Mariusz
Grech and Andrzej Kisielewicz, *"The Černý conjecture for automata respecting intervals of a
directed graph"*, *Discrete Mathematics & Theoretical Computer Science (DMTCS)* 15(3):61–72, 2013
(`https://doi.org/10.46298/dmtcs.619`, `https://doi.org/10.48550/arXiv.1207.2556`):

1. **Černý families and Lemma 3.1 (`Section 1`):** formalizes `IsCernyFamily` and proves
   `lemma3_1_cerny_family_collapse` (`|w| ≤ |F|` with exact prefix/suffix indices `Y_i = C a₁⋯aᵢ`
   and `a_{i+1}⋯aₜ`).
2. **Unified `n ≥ 1` maximal-interval collapse (`Section 2`):** in every `scc-dense` sc-component
   `Cᵢ` of size `cᵢ ≥ 2`, every vertex `x ∈ Cᵢ` has a partner `y ∈ Cᵢ \ {x}` with `[x, y] = Cᵢ`,
   collapsing at least `cᵢ` distinct ordered pairs to the single set `Cᵢ` and yielding
   `|Fᵢ| ≤ (cᵢ - 1)²`. Summing over all `n ≥ 1` components gives the unified bound
   `|F| ≤ ∑ (cᵢ - 1)² ≤ (N - 2n + 1)² + (n - 1) ≤ (N - 1)² - (n - 1)²`, closing the published
   `n = 1` gap (where raw pair count `N(N - 1)` exceeds `(N - 1)²`) that otherwise breaks
   Corollary 4.1 on single-cycle / orientable automata.
3. **Pure-`ℤ` Claim 3 arithmetic bound (`Section 3`):** replaces real calculus on
   `f(k) = k(k - 1) + n²/(2k)` with exact integer AM-GM (`4kp(n - kp) ≤ n²`), discrete convexity
   (`Δ² P(k) = 24k - 8 > 0`), and the exact polynomial factorization
   `-P(k) = 4(k - 1)(n - 1 - k)(n - 1 + k) + (3n - 2)(n - 2)` using zero `Real` and zero `ℚ`.
-/

set_option autoImplicit false

namespace PNP.GK12CernyFamilyCollapseCore

open PNP.GK12DigraphIntervalCore
open PNP.GK12DigraphIntervalCore.DetAuto
open PNP.GK12DigraphIntervalCore.Digraph

/-! ## Section 1: Černý Families and Lemma 3.1 -/

section CernyFamilies

variable {Q α : Type*}

/-- A finite family `F` of state subsets is a **Černý family** for `C` in `A` if every nontrivial
image `Y = Cu` (`|Y| > 1`) that collapses under a word `w` (`|Yw| = 1`) is contained in some
`X ∈ F` that also collapses under `w` (Grech–Kisielewicz Section 3). -/
def IsCernyFamily [DecidableEq Q] (A : DetAuto Q α) (C : Finset Q)
    (F : Finset (Finset Q)) : Prop :=
  ∀ (u w : List α), 1 < (A.img C u).card → (A.img (A.img C u) w).card = 1 →
    ∃ X ∈ F, A.img C u ⊆ X ∧ (A.img X w).card = 1

/-- **Lemma 3.1 (Grech–Kisielewicz):** if `F` is a Černý family for a subset `C` (`|C| > 1`) of a
synchronizing automaton `A`, then there exists a word `w` of length at most `|F|` collapsing `C`
to a single state (`|Cw| = 1`). -/
theorem lemma3_1_cerny_family_collapse [DecidableEq Q] {A : DetAuto Q α}
    (hSync : A.IsSynchronizable) {C : Finset Q} (hC : 1 < C.card)
    {F : Finset (Finset Q)} (hF : IsCernyFamily A C F) :
    ∃ w : List α, w.length ≤ F.card ∧ (A.img C w).card = 1 := by
  classical
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hex : ∃ t : ℕ, ∃ v : List α, v.length = t ∧ (A.img C v).card = 1 := by
    obtain ⟨w₀, hw₀⟩ := hSync
    have hcol : A.Collapses (C : Set Q) w₀ := fun x _ y _ => hw₀ x y
    exact ⟨w₀.length, w₀, rfl, (A.collapses_iff_card_img_eq_one hCne w₀).mp hcol⟩
  let t := Nat.find hex
  obtain ⟨v, hvlen, hvcard⟩ := Nat.find_spec hex
  have hgt1 : ∀ i : Fin t, 1 < (A.img C (v.take i.val)).card := by
    intro i
    have hne : (A.img C (v.take i.val)).Nonempty := A.img_nonempty hCne _
    have hpos : 1 ≤ (A.img C (v.take i.val)).card := Finset.one_le_card.mpr hne
    by_contra hle
    have heq1 : (A.img C (v.take i.val)).card = 1 := by omega
    have hshort : (v.take i.val).length < t := by
      rw [List.length_take, hvlen]
      omega
    exact Nat.find_min hex hshort ⟨v.take i.val, rfl, heq1⟩
  have hchoice : ∀ i : Fin t, ∃ X ∈ F,
      A.img C (v.take i.val) ⊆ X ∧ (A.img X (v.drop i.val)).card = 1 := by
    intro i
    have hdrop : (A.img (A.img C (v.take i.val)) (v.drop i.val)).card = 1 := by
      rw [← A.img_append, List.take_append_drop]
      exact hvcard
    exact hF (v.take i.val) (v.drop i.val) (hgt1 i) hdrop
  choose Z hZF hsub hZcol using hchoice
  let f : Fin t → {X : Finset Q // X ∈ F} := fun i => ⟨Z i, hZF i⟩
  have hinj : Function.Injective f := by
    have hlt_contra : ∀ i j : Fin t, f i = f j → i.val < j.val → False := by
      intro i j hij hlt
      have hZeq : Z i = Z j := congrArg Subtype.val hij
      let v' := v.take i.val ++ v.drop j.val
      have hv'len : v'.length < t := by
        simp only [v', List.length_append, List.length_take, List.length_drop, hvlen]
        omega
      have hv'sub : A.img C v' ⊆ A.img (Z j) (v.drop j.val) := by
        dsimp only [v']
        rw [A.img_append, ← hZeq]
        exact A.img_mono (hsub i) (v.drop j.val)
      have hv'le1 : (A.img C v').card ≤ 1 :=
        (Finset.card_le_card hv'sub).trans (le_of_eq (hZcol j))
      have hv'pos : 1 ≤ (A.img C v').card := Finset.one_le_card.mpr (A.img_nonempty hCne v')
      exact Nat.find_min hex hv'len ⟨v', rfl, by omega⟩
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hlt_contra i j hij hlt
    · exact hlt_contra j i hij.symm hlt
  have hle : Fintype.card (Fin t) ≤ Fintype.card {X : Finset Q // X ∈ F} :=
    Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_coe] at hle
  exact ⟨v, hvlen.symm ▸ hle, hvcard⟩

end CernyFamilies

/-! ## Section 2: Maximal-Interval Collapse and Unified `n ≥ 1` Černý-Family Bound -/

section UnifiedIntervalCollapse

variable {Q : Type*}

/-- Finite-set version of the directed interval `[x, y]` in a finite digraph `D`. -/
noncomputable def intervalFinset [Fintype Q] (D : Digraph Q) (x y : Q) : Finset Q := by
  classical
  exact Finset.univ.filter (fun z => z ∈ D.interval x y)

/-- Membership in `intervalFinset D x y` matches membership in `D.interval x y`. -/
@[simp] theorem mem_intervalFinset [Fintype Q] (D : Digraph Q) (x y z : Q) :
    z ∈ intervalFinset D x y ↔ z ∈ D.interval x y := by
  classical
  simp [intervalFinset]

/-- The strongly connected component of `D` corresponding to quotient class `c : Q / ∼_sc`. -/
noncomputable def sccFinset [Fintype Q] (D : Digraph Q) (c : Quotient D.scSetoid) : Finset Q := by
  classical
  exact Finset.univ.filter (fun x => Quotient.mk D.scSetoid x = c)

/-- Membership characterization for `sccFinset`. -/
@[simp] theorem mem_sccFinset [Fintype Q] (D : Digraph Q) (c : Quotient D.scSetoid) (x : Q) :
    x ∈ sccFinset D c ↔ Quotient.mk D.scSetoid x = c := by
  classical
  simp [sccFinset]

/-- Every strongly connected component class is nonempty. -/
theorem sccFinset_nonempty [Fintype Q] (D : Digraph Q) (c : Quotient D.scSetoid) :
    (sccFinset D c).Nonempty := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep c
  exact ⟨x, (mem_sccFinset D c x).mpr hx⟩

/-- Two elements in the same `sccFinset` are strongly connected. -/
theorem scEquiv_of_mem_sccFinset [Fintype Q] {D : Digraph Q} {c : Quotient D.scSetoid}
    {x y : Q} (hx : x ∈ sccFinset D c) (hy : y ∈ sccFinset D c) : D.scEquiv x y := by
  rw [mem_sccFinset] at hx hy
  exact Quotient.exact (hx.trans hy.symm)

/-- Any directed interval between two elements of `sccFinset D c` stays inside `sccFinset D c`. -/
theorem intervalFinset_subset_sccFinset [Fintype Q] {D : Digraph Q} {c : Quotient D.scSetoid}
    {x y : Q} (hx : x ∈ sccFinset D c) (hy : y ∈ sccFinset D c) :
    intervalFinset D x y ⊆ sccFinset D c := by
  intro z hz
  rw [mem_intervalFinset] at hz
  rw [mem_sccFinset] at hx hy ⊢
  have hreach := reaches_of_mem_interval hz
  have hxy : D.scEquiv x y := Quotient.exact (hx.trans hy.symm)
  have hzx : D.scEquiv z x := ⟨D.reaches_trans hreach.2 hxy.2, hreach.1⟩
  exact (Quotient.sound hzx).trans hx

/-- Distinct sc-components are pairwise disjoint. -/
theorem disjoint_sccFinset [Fintype Q] (D : Digraph Q) {c₁ c₂ : Quotient D.scSetoid}
    (hne : c₁ ≠ c₂) : Disjoint (sccFinset D c₁) (sccFinset D c₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_sccFinset] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- The cardinalities of all sc-components sum to `|Q|`. -/
theorem sum_card_sccFinset [Fintype Q] (D : Digraph Q) [Fintype (Quotient D.scSetoid)] :
    ∑ c : Quotient D.scSetoid, (sccFinset D c).card = Fintype.card Q := by
  classical
  have hpart : (Finset.univ : Finset (Quotient D.scSetoid)).biUnion (sccFinset D) = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_sccFinset, iff_true]
    exact ⟨Quotient.mk D.scSetoid x, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Quotient D.scSetoid)))
      (sccFinset D) := fun _ _ _ _ hne => disjoint_sccFinset D hne
  have hcard := Finset.card_biUnion hdisj
  rw [hpart, Finset.card_univ] at hcard
  exact hcard.symm

/-- **Maximal-Interval Collapse Lemma (Unified `n ≥ 1` Repair):** in any `scc-dense` digraph `D`,
for every sc-component `C` of size `|C| ≥ 2` and every `x ∈ C`, there exists `y ∈ C \ {x}` such
that `[x, y] = C`. -/
theorem exists_full_interval_of_sccDense [Fintype Q] {D : Digraph Q} (hDense : D.IsSccDense)
    (c : Quotient D.scSetoid) (hcard : 2 ≤ (sccFinset D c).card)
    {x : Q} (hx : x ∈ sccFinset D c) :
    ∃ y ∈ sccFinset D c, y ≠ x ∧ intervalFinset D x y = sccFinset D c := by
  classical
  let T : Finset Q := (sccFinset D c).erase x
  have hTne : T.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image T (fun u => (intervalFinset D x u).card) hTne
  have hyC : y ∈ sccFinset D c := (Finset.mem_erase.mp hyT).2
  have hyne : y ≠ x := (Finset.mem_erase.mp hyT).1
  refine ⟨y, hyC, hyne, Finset.Subset.antisymm (intervalFinset_subset_sccFinset hx hyC) ?_⟩
  intro z hzC
  by_contra hzn
  have hz_not : z ∉ D.interval x y := fun h => hzn ((mem_intervalFinset D x y z).mpr h)
  have hxy : D.scEquiv x y := scEquiv_of_mem_sccFinset hx hyC
  have hxz : D.scEquiv x z := scEquiv_of_mem_sccFinset hx hzC
  have hzx : z ≠ x := fun h => hz_not (h ▸ (D.left_mem_interval_iff x y).mpr hxy.1)
  have hzT : z ∈ T := Finset.mem_erase.mpr ⟨hzx, hzC⟩
  have hsub : intervalFinset D x y ⊆ intervalFinset D x z := by
    intro w hw
    rw [mem_intervalFinset] at hw ⊢
    exact (interval_subset_enlarge_of_sccDense hDense hxy hxz hz_not).1 hw
  have hzin : z ∈ intervalFinset D x z :=
    (mem_intervalFinset D x z z).mpr ((D.right_mem_interval_iff x z).mpr hxz.1)
  have hssub : intervalFinset D x y ⊂ intervalFinset D x z :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hzn (heq ▸ hzin)⟩
  have hlt : (intervalFinset D x y).card < (intervalFinset D x z).card :=
    Finset.card_lt_card hssub
  exact absurd (hmax z hzT) (not_le_of_gt hlt)

/-- Family of all directed intervals `[x, y]` with distinct `x ≠ y` in sc-component `c`. -/
noncomputable def sccIntervalsOf [Fintype Q] [DecidableEq Q] (D : Digraph Q)
    (c : Quotient D.scSetoid) : Finset (Finset Q) :=
  (((sccFinset D c) ×ˢ (sccFinset D c)).filter (fun p => p.1 ≠ p.2)).image
    (fun p => intervalFinset D p.1 p.2)

/-- Union of all non-diagonal directed intervals inside sc-components of `D`. -/
noncomputable def sccIntervals [Fintype Q] [DecidableEq Q] (D : Digraph Q)
    [Fintype (Quotient D.scSetoid)] : Finset (Finset Q) :=
  (Finset.univ : Finset (Quotient D.scSetoid)).biUnion (sccIntervalsOf D)

/-- **Sharp Per-Component Interval Count (`|Fᵢ| ≤ (cᵢ - 1)²`):** because every `x ∈ Cᵢ` produces at
least one pair `(x, y)` with `[x, y] = Cᵢ`, at least `cᵢ` ordered off-diagonal pairs collapse to
the single set `Cᵢ`, reducing `cᵢ(cᵢ - 1)` by at least `cᵢ - 1` to `(cᵢ - 1)²`. -/
theorem card_sccIntervalsOf_le_pred_sq [Fintype Q] [DecidableEq Q] {D : Digraph Q}
    (hDense : D.IsSccDense) (c : Quotient D.scSetoid) (hcard : 2 ≤ (sccFinset D c).card) :
    (sccIntervalsOf D c).card ≤ ((sccFinset D c).card - 1) ^ 2 := by
  classical
  set C := sccFinset D c
  let P : Finset (Q × Q) := (C ×ˢ C).filter (fun p => p.1 ≠ p.2)
  let fullP : Finset (Q × Q) := P.filter (fun p => intervalFinset D p.1 p.2 = C)
  have hPcard : P.card = C.card * (C.card - 1) := by
    let diag : Finset (Q × Q) := C.image (fun x => (x, x))
    have hdiag_sub : diag ⊆ C ×ˢ C := by
      intro p hp
      simp only [diag, Finset.mem_image] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact Finset.mem_product.mpr ⟨hx, hx⟩
    have hdiag_card : diag.card = C.card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    have hPeq : P = (C ×ˢ C) \ diag := by
      ext ⟨a, b⟩
      simp only [P, diag, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hne⟩
        refine ⟨⟨ha, hb⟩, ?_⟩
        rintro ⟨x, _, rfl, rfl⟩
        exact hne rfl
      · rintro ⟨⟨ha, hb⟩, hnot⟩
        exact ⟨⟨ha, hb⟩, fun heq => hnot ⟨a, ha, rfl, heq⟩⟩
    have hsplit := Finset.card_sdiff_add_card_eq_card hdiag_sub
    rw [← hPeq, hdiag_card, Finset.card_product] at hsplit
    have hC1 : 1 ≤ C.card := by omega
    zify [hC1] at hsplit ⊢
    nlinarith
  have hfull_ge : C.card ≤ fullP.card := by
    have hpart : ∀ x ∈ C, ∃ y ∈ C, y ≠ x ∧ intervalFinset D x y = C :=
      fun x hx => exists_full_interval_of_sccDense hDense c hcard hx
    let partner : {x // x ∈ C} → {p // p ∈ fullP} := fun x =>
      let y := Classical.choose (hpart x.val x.property)
      have hy := Classical.choose_spec (hpart x.val x.property)
      ⟨(x.val, y), by
        simp only [fullP, P, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨x.property, hy.1⟩, Ne.symm hy.2.1⟩, hy.2.2⟩⟩
    have hinj : Function.Injective partner := by
      intro x₁ x₂ h
      exact Subtype.ext (congrArg (fun z => z.val.1) h)
    have hle := Fintype.card_le_of_injective partner hinj
    simpa only [Fintype.card_coe] using hle
  have hsub : sccIntervalsOf D c ⊆ insert C ((P \ fullP).image (fun p => intervalFinset D p.1 p.2)) := by
    intro X hX
    simp only [sccIntervalsOf, Finset.mem_image] at hX
    obtain ⟨p, hpP, rfl⟩ := hX
    by_cases hEq : intervalFinset D p.1 p.2 = C
    · rw [hEq]; exact Finset.mem_insert_self C _
    · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_)
      exact Finset.mem_sdiff.mpr ⟨hpP, by simp [fullP, hEq]⟩
  have hcard_le : (sccIntervalsOf D c).card ≤ 1 + (P \ fullP).card := by
    calc (sccIntervalsOf D c).card
        ≤ (insert C ((P \ fullP).image (fun p => intervalFinset D p.1 p.2))).card :=
          Finset.card_le_card hsub
      _ ≤ 1 + ((P \ fullP).image (fun p => intervalFinset D p.1 p.2)).card := by
          have := Finset.card_insert_le C ((P \ fullP).image (fun p => intervalFinset D p.1 p.2))
          omega
      _ ≤ 1 + (P \ fullP).card := by
          have := Finset.card_image_le (s := P \ fullP) (f := fun p => intervalFinset D p.1 p.2)
          omega
  have hfull_sub : fullP ⊆ P := Finset.filter_subset _ _
  have hsdiff : (P \ fullP).card + fullP.card = P.card := Finset.card_sdiff_add_card_eq_card hfull_sub
  zify [show 1 ≤ C.card by omega] at hPcard hfull_ge hcard_le hsdiff ⊢
  nlinarith

/-- Elementary sum-of-squares inequality for nonnegative integers: `∑ dᵢ² ≤ (∑ dᵢ)²`. -/
theorem sum_sq_le_sq_sum {ι : Type*} (S : Finset ι) (d : ι → ℕ) :
    ∑ i ∈ S, (d i) ^ 2 ≤ (∑ i ∈ S, d i) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hexp : (d a + ∑ x ∈ s, d x) ^ 2 =
        d a ^ 2 + 2 * d a * (∑ x ∈ s, d x) + (∑ x ∈ s, d x) ^ 2 := by ring
    omega

/-- Convexity maximization over `n ≥ 1` parts `cᵢ ≥ 2` summing to `N`:
`∑ (cᵢ - 1)² ≤ (N - 2n + 1)² + (n - 1)`. -/
theorem sum_pred_sq_le_extremal {ι : Type*} (S : Finset ι) {c : ι → ℕ}
    (hne : S.Nonempty) (hge2 : ∀ i ∈ S, 2 ≤ c i) :
    ∑ i ∈ S, (c i - 1) ^ 2 ≤ ((∑ i ∈ S, c i) - 2 * S.card + 1) ^ 2 + (S.card - 1) := by
  set n := S.card
  set N := ∑ i ∈ S, c i
  let d : ι → ℕ := fun i => c i - 2
  have h2n : 2 * n ≤ N := by
    have hsum := Finset.sum_le_sum (s := S) (f := fun _ => 2) (g := c) (fun i hi => hge2 i hi)
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hsum
    omega
  have hD : ∑ i ∈ S, d i = N - 2 * n := by
    have hadd : (∑ i ∈ S, d i) + 2 * n = N := by
      have hconst : ∑ _i ∈ S, 2 = 2 * n := by
        simp [n, Finset.sum_const, Nat.mul_comm]
      rw [← hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have := hge2 i hi
      dsimp only [d]
      omega
    omega
  have hLHS : ∑ i ∈ S, (c i - 1) ^ 2 = (∑ i ∈ S, (d i) ^ 2) + 2 * (∑ i ∈ S, d i) + n := by
    have hexp : ∀ i ∈ S, (c i - 1) ^ 2 = (d i) ^ 2 + 2 * d i + 1 := by
      intro i hi
      have := hge2 i hi
      have hEq : c i - 1 = d i + 1 := by dsimp only [d]; omega
      rw [hEq]
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
  have hsq : ∑ i ∈ S, (d i) ^ 2 ≤ (∑ i ∈ S, d i) ^ 2 := sum_sq_le_sq_sum S d
  have hn1 : 1 ≤ n := Finset.one_le_card.mpr hne
  rw [hLHS, hD] at *
  set D := N - 2 * n
  zify [hn1] at hsq ⊢
  nlinarith

/-- Exact algebraic identity unifying ALL `n ≥ 1` (including `n = 1`!):
`((N - 2n + 1)² + (n - 1)) + (4N - 5n)(n - 1) = (N - 1)² - (n - 1)²`. -/
theorem extremal_pred_sq_add_margin {n N : ℕ} (hn : 1 ≤ n) (hN : 2 * n ≤ N) :
    ((N - 2 * n + 1) ^ 2 + (n - 1)) + (4 * N - 5 * n) * (n - 1) = (N - 1) ^ 2 - (n - 1) ^ 2 := by
  have h5n : 5 * n ≤ 4 * N := by omega
  have hnN : n ≤ N := by omega
  have hsqle : (n - 1) ^ 2 ≤ (N - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  zify [hn, hN, h5n, show 1 ≤ N by omega, hsqle]
  ring

/-- Unified upper bound for ALL `n ≥ 1`, `N ≥ 2n`:
`(N - 2n + 1)² + (n - 1) ≤ (N - 1)² - (n - 1)²`. -/
theorem extremal_pred_sq_le_cerny_diff {n N : ℕ} (hn : 1 ≤ n) (hN : 2 * n ≤ N) :
    (N - 2 * n + 1) ^ 2 + (n - 1) ≤ (N - 1) ^ 2 - (n - 1) ^ 2 := by
  have h := extremal_pred_sq_add_margin hn hN
  omega

/-- **Unified `n ≥ 1` Cardinality Bound on `sccIntervals D`:** if `D` is `scc-dense` on a finite
nonempty vertex set of size `N` with `n ≥ 1` sc-components, each of size at least `2`, then
`|sccIntervals D| ≤ (N - 1)² - (n - 1)²` uniformly for all `n ≥ 1` (including `n = 1`). -/
theorem card_sccIntervals_le_unified [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {D : Digraph Q} [Fintype (Quotient D.scSetoid)]
    (hDense : D.IsSccDense)
    (hge2 : ∀ c : Quotient D.scSetoid, 2 ≤ (sccFinset D c).card) :
    (sccIntervals D).card ≤
      (Fintype.card Q - 1) ^ 2 - (Fintype.card (Quotient D.scSetoid) - 1) ^ 2 := by
  set n := Fintype.card (Quotient D.scSetoid)
  set N := Fintype.card Q
  have hne : (Finset.univ : Finset (Quotient D.scSetoid)).Nonempty := by
    obtain ⟨q⟩ := ‹Nonempty Q›
    exact ⟨Quotient.mk D.scSetoid q, Finset.mem_univ _⟩
  have hn1 : 1 ≤ n := Finset.one_le_card.mpr hne
  have hsum_card : ∑ c : Quotient D.scSetoid, (sccFinset D c).card = N := sum_card_sccFinset D
  have h2n : 2 * n ≤ N := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Quotient D.scSetoid)))
      (f := fun _ => 2) (g := fun c => (sccFinset D c).card) (fun c _ => hge2 c)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hsum
    omega
  calc (sccIntervals D).card
      ≤ ∑ c : Quotient D.scSetoid, (sccIntervalsOf D c).card := Finset.card_biUnion_le
    _ ≤ ∑ c : Quotient D.scSetoid, ((sccFinset D c).card - 1) ^ 2 :=
        Finset.sum_le_sum (fun c _ => card_sccIntervalsOf_le_pred_sq hDense c (hge2 c))
    _ ≤ (N - 2 * n + 1) ^ 2 + (n - 1) := by
        simpa [n, N, hsum_card] using
          sum_pred_sq_le_extremal (Finset.univ : Finset (Quotient D.scSetoid)) hne
            (fun c _ => hge2 c)
    _ ≤ (N - 1) ^ 2 - (n - 1) ^ 2 := extremal_pred_sq_le_cerny_diff hn1 h2n

/-- If `A` respects the intervals of an `scc-dense` digraph `D`, then `sccIntervals D` is a Černý
family for every sc-component `sccFinset D c`. -/
theorem sccIntervals_isCernyFamily {α : Type*} [Fintype Q] [DecidableEq Q]
    {A : DetAuto Q α} {D : Digraph Q} [Fintype (Quotient D.scSetoid)]
    (hDense : D.IsSccDense) (hResp : RespectsIntervals A D)
    (c : Quotient D.scSetoid) :
    IsCernyFamily A (sccFinset D c) (sccIntervals D) := by
  intro u w hgt1 hcol1
  set Y := A.img (sccFinset D c) u
  have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
  have hYcol : A.Collapses (Y : Set Q) w :=
    (A.collapses_iff_card_img_eq_one hYne w).mpr hcol1
  have hYscc : ∀ a ∈ Y, ∀ b ∈ Y, D.scEquiv a b := by
    intro a ha b hb
    simp only [Y, DetAuto.img, Finset.mem_image] at ha hb
    obtain ⟨qa, hqa, rfl⟩ := ha
    obtain ⟨qb, hqb, rfl⟩ := hb
    exact A.isCongruence_run (scCongruence_of_respectsIntervals hResp) u
      (scEquiv_of_mem_sccFinset hqa hqb)
  obtain ⟨x, hxY, y, hyY, hxy_ne, hYin, hIcol⟩ :=
    lemma2_4_collapsing_subset_in_interval hDense hResp hgt1 hYscc hYcol
  let c' : Quotient D.scSetoid := Quotient.mk D.scSetoid x
  have hsc_xy : D.scEquiv x y := hYscc x hxY y hyY
  have hx_c' : x ∈ sccFinset D c' := (mem_sccFinset D c' x).mpr rfl
  have hy_c' : y ∈ sccFinset D c' := (mem_sccFinset D c' y).mpr (Quotient.sound hsc_xy.symm)
  refine ⟨intervalFinset D x y, ?_, ?_, ?_⟩
  · simp only [sccIntervals, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨c', ?_⟩
    simp only [sccIntervalsOf, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    exact ⟨(x, y), ⟨⟨hx_c', hy_c'⟩, hxy_ne⟩, rfl⟩
  · intro z hz
    exact (mem_intervalFinset D x y z).mpr (hYin z hz)
  · have hIne : (intervalFinset D x y).Nonempty :=
      ⟨x, (mem_intervalFinset D x y x).mpr ((D.left_mem_interval_iff x y).mpr hsc_xy.1)⟩
    refine (A.collapses_iff_card_img_eq_one hIne w).mp ?_
    intro z₁ hz₁ z₂ hz₂
    exact hIcol z₁ ((mem_intervalFinset D x y z₁).mp hz₁) z₂ ((mem_intervalFinset D x y z₂).mp hz₂)

/-- **Boundary Witness for the `n = 1` Gap:** for every `N ≥ 2`, the raw ordered-pair count
`N(N - 1)` strictly exceeds `(N - 1)²`, confirming why collapsing full-component intervals
`[x, y] = Cᵢ` (which reduces `N(N - 1)` to `(N - 1)²`) is essential at `n = 1`. -/
theorem n1_pair_count_exceeds_cerny_bound {N : ℕ} (hN : 2 ≤ N) :
    (N - 1) ^ 2 < N * (N - 1) := by
  zify [show 1 ≤ N by omega]
  nlinarith

end UnifiedIntervalCollapse

/-! ## Section 3: Pure-`ℤ` Claim 3 Arithmetic Bound (`0` `Real`, `0` `ℚ`) -/

section PureIntClaim3

/-- Exact division-free identity for the Claim 3 step sum:
`2 * ∑_{s=1}^{p} (n - m + 1 - s) + p(p - 1) = 2p(n - m)` whenever `m + p ≤ n`. -/
theorem two_mul_sum_Icc_claim3 {p m n : ℕ} (hmp : m + p ≤ n) :
    2 * (∑ s ∈ Finset.Icc 1 p, (n - m + 1 - s)) + p * (p - 1) = 2 * p * (n - m) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hmp' : m + p ≤ n := by omega
    have hih := ih hmp'
    have hsplit : Finset.Icc 1 (p + 1) = insert (p + 1) (Finset.Icc 1 p) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : p + 1 ∉ Finset.Icc 1 p := by simp
    rw [hsplit, Finset.sum_insert hnot]
    set S := ∑ s ∈ Finset.Icc 1 p, (n - m + 1 - s)
    zify [show m ≤ n by omega, show p + 1 ≤ n - m + 1 by omega, show 1 ≤ p + 1 by omega] at hih ⊢
    cases p with
    | zero => simp at hih ⊢; linarith
    | succ q =>
      have hq1 : 1 ≤ q + 1 := by omega
      zify [hq1] at hih ⊢
      nlinarith

/-- Pure-`ℤ` AM-GM inequality: `4kp(n - kp) ≤ n²` for all integers `k, p, n`. -/
theorem claim3_amgm_int (k p n : ℤ) : 4 * k * p * (n - k * p) ≤ n ^ 2 := by
  have hsq : 0 ≤ (n - 2 * k * p) ^ 2 := sq_nonneg _
  nlinarith

/-- The cleared-denominator cubic polynomial `P_n(k) = 4k³ - 4k² - 4(n - 1)² k + n²` whose
negativity on `1 ≤ k ≤ n - 1` (`n ≥ 4`) replaces the real-calculus step in Claim 3. -/
def claim3Poly (n k : ℤ) : ℤ :=
  4 * k ^ 3 - 4 * k ^ 2 - 4 * (n - 1) ^ 2 * k + n ^ 2

/-- Discrete convexity of `claim3Poly`: its centered second finite difference equals `24k - 8`
(strictly positive for every `k ≥ 1`). -/
theorem claim3Poly_second_diff (n k : ℤ) :
    claim3Poly n (k + 1) - 2 * claim3Poly n k + claim3Poly n (k - 1) = 24 * k - 8 := by
  unfold claim3Poly
  ring

/-- Exact polynomial factorization of `-claim3Poly n k`:
`-P_n(k) = 4(k - 1)(n - 1 - k)(n - 1 + k) + (3n - 2)(n - 2)`. -/
theorem neg_claim3Poly_eq (n k : ℤ) :
    -claim3Poly n k = 4 * (k - 1) * (n - 1 - k) * (n - 1 + k) + (3 * n - 2) * (n - 2) := by
  unfold claim3Poly
  ring

/-- For all `n ≥ 4` and `1 ≤ k ≤ n - 1`, `claim3Poly n k < 0` in pure `ℤ`. -/
theorem claim3Poly_neg {n k : ℤ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    claim3Poly n k < 0 := by
  have hfac := neg_claim3Poly_eq n k
  have h1 : 0 ≤ 4 * (k - 1) * (n - 1 - k) * (n - 1 + k) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
  have h2 : 0 < (3 * n - 2) * (n - 2) := by nlinarith
  linarith

/-- **Claim 3 Pure-`ℤ` Arithmetic Bound (Natural Number Form):** for all `k, p, m, n, L : ℕ` with
`1 ≤ k`, `1 ≤ p`, `k * p ≤ m`, `m + p ≤ n`, `2 * k * p ≤ n`, and
`L ≤ (k - 1)² + (k - 1) + ∑_{s=1}^{p} (n - m + 1 - s)`, we have `L ≤ (n - 1)²`. -/
theorem claim3_word_length_bound_nat {k p m n L : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hkm : k * p ≤ m) (hmp : m + p ≤ n) (h2kp : 2 * k * p ≤ n)
    (hL : L ≤ (k - 1) ^ 2 + (k - 1) + ∑ s ∈ Finset.Icc 1 p, (n - m + 1 - s)) :
    L ≤ (n - 1) ^ 2 := by
  have hsum := two_mul_sum_Icc_claim3 hmp
  set S := ∑ s ∈ Finset.Icc 1 p, (n - m + 1 - s)
  have h2L : 2 * L ≤ 2 * (k * (k - 1)) + (2 * p * (n - m) - p * (p - 1)) := by
    have hk_id : (k - 1) ^ 2 + (k - 1) = k * (k - 1) := by
      zify [hk]; ring
    rw [hk_id] at hL
    omega
  by_cases hp1 : p = 1
  · subst hp1
    have hn2 : 2 ≤ n := by omega
    have h2L' : 2 * L ≤ 2 * (k * (k - 1)) + 2 * (n - m) := by simpa using h2L
    have hL_le : (L : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 2) + (n : ℤ) := by
      have hm_ge : k ≤ m := by simpa using hkm
      zify [hk, show m ≤ n by omega] at h2L' hm_ge ⊢
      nlinarith
    have hdiff : 4 * (((n : ℤ) - 1) ^ 2 - ((k : ℤ) * ((k : ℤ) - 2) + (n : ℤ))) =
        ((n : ℤ) - 2 * (k : ℤ)) * ((n : ℤ) + 2 * (k : ℤ) - 4) +
        (3 * (n : ℤ) - 2) * ((n : ℤ) - 2) := by ring
    have hnonneg : 0 ≤ ((n : ℤ) - 1) ^ 2 - ((k : ℤ) * ((k : ℤ) - 2) + (n : ℤ)) := by
      have hterm1 : 0 ≤ ((n : ℤ) - 2 * (k : ℤ)) * ((n : ℤ) + 2 * (k : ℤ) - 4) := by
        have h2k : 2 * k ≤ n := by simpa using h2kp
        zify at hk hn2 h2k
        nlinarith
      have hterm2 : 0 ≤ (3 * (n : ℤ) - 2) * ((n : ℤ) - 2) := by
        zify at hn2
        nlinarith
      linarith
    zify [show 1 ≤ n by omega]
    linarith
  · have hp2 : 2 ≤ p := by omega
    have hn4 : 4 ≤ n := by nlinarith
    have h4k_le : 4 * k ≤ n := by nlinarith
    have hkn : k ≤ n - 1 := by omega
    have hL_int : (L : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 1) + (p : ℤ) * ((n : ℤ) - (k : ℤ) * (p : ℤ)) := by
      have hpp : p * (p - 1) ≤ 2 * p * (n - m) := by omega
      zify [hk, hp, show m ≤ n by omega, hpp] at h2L hkm ⊢
      nlinarith
    have hamgm : 4 * (k : ℤ) * (p : ℤ) * ((n : ℤ) - (k : ℤ) * (p : ℤ)) ≤ (n : ℤ) ^ 2 :=
      claim3_amgm_int k p n
    have hpoly : claim3Poly (n : ℤ) (k : ℤ) < 0 :=
      claim3Poly_neg (by omega) (by omega) (by omega)
    have h4k_pos : (0 : ℤ) < 4 * (k : ℤ) := by omega
    have h4kL : 4 * (k : ℤ) * (L : ℤ) < 4 * (k : ℤ) * ((n : ℤ) - 1) ^ 2 := by
      unfold claim3Poly at hpoly
      nlinarith
    have hLz : (L : ℤ) ≤ ((n : ℤ) - 1) ^ 2 := by nlinarith
    zify [show 1 ≤ n by omega]
    exact hLz

/-- **Claim 1 Boundary Witness (`k = n` Overflow):** for every `n ≥ 2`, `(n - 1)² + (n - 1) >
(n - 1)²`, confirming why Claim 1 must take `u = []` rather than appending a length-`(k - 1)`
transfer word when `k = n` (every wc-component is already a single sc-component). -/
theorem claim1_k_eq_n_overflow_witness {n : ℕ} (hn : 2 ≤ n) :
    (n - 1) ^ 2 < (n - 1) ^ 2 + (n - 1) := by
  omega

end PureIntClaim3

end PNP.GK12CernyFamilyCollapseCore
