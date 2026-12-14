/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric-Group Index Bounds, Bochert's Theorem, and Small-Index `A_n` Classification

This module builds the self-contained permutation-group engine underlying Section 3 of
Kanstantsin Pashkovich, *"Tight Lower Bounds on the Sizes of Symmetric Extensions of Permutahedra
and Similar Results"*, *Mathematics of Operations Research* **39**(4):1330–1339 (2014),
`doi:10.1287/moor.2014.0659`, `arXiv:0912.3446`.

Rather than taking Yannakakis's subgroup-classification lemma (`Lemma 3` in the paper) as a black
box, we prove Pashkovich's `Lemma 4` directly for all `n ≥ 9` from elementary permutation-group
theory (with zero appeal to the classification of finite simple groups):

1. **One-Point Overlap Commutator & Jordan's 3-Cycle Theorem (`Section 1`):**
   - If `g, h ∈ S_α` satisfy `supp(g) ∩ supp(h) = {x}`, then `g * h * g⁻¹ * h⁻¹` equals the
     explicit 3-cycle `(x, g x, h x)` (`commutator_eq_swap_mul_swap_of_inter_support_eq_singleton`,
     `commutator_isThreeCycle_of_inter_support_eq_singleton`).
   - Jordan's theorem (`jordan_three_cycle_alternatingGroup_le`): any primitive subgroup of `S_α`
     containing a 3-cycle contains `A_α`.
2. **Bochert's 1889 Index Lower Bound (`Section 2`):**
   - For any primitive subgroup `G ≤ S_n` not containing `A_n`, `[S_n : G] ≥ ⌊(n + 1) / 2⌋!`
     (`bochert_index_lower_bound`), proved via pigeonhole on `⌊(n + 1) / 2⌋`-subsets, minimal
     support size, the 1-point overlap commutator, and Jordan's 3-cycle theorem.
   - For all `n ≥ 9`, `n * (n - 1) ≤ ⌊(n + 1) / 2⌋!` (`bochert_factorial_ge_mul_pred`).
3. **Imprimitive Wreath-Product & Intransitive Bounds (`Section 3`):**
   - Any transitive imprimitive subgroup `H ≤ A_n` (`n ≥ 8`) with blocks of size `b ≥ 2` and
     `a ≥ 2` translates satisfies `2 * |H| ≤ a! * (b!)^a` (`card_alternating_imprimitive_le`)
     and therefore `[A_n : H] ≥ C(n, 2)` (`imprimitive_alternating_index_ge_choose_two`).
   - Using simplicity of `A_{n-1}` (`n ≥ 6`), any subgroup `H ≤ Stab_{A_n}(v)` with
     `[A_n : H] < n * (n - 1)` must equal `Stab_{A_n}(v)`
     (`alternating_point_stabilizer_eq_of_index_lt`).
4. **Direct `Lemma 4` Classification for `n ≥ 9` (`Section 4`):**
   - Every subgroup `H ≤ A_n` (`n ≥ 9`) with `[A_n : H] < C(n, 2)` equals either `A_n` or a
     unique point stabilizer `Stab_{A_n}(v)` (`small_index_alternating_eq_top_or_stabilizer`).
   - Consequently every subgroup `U ≤ S_n` (`n ≥ 9`) with `[S_n : U] < C(n, 2)` contains
     `Stab_{A_n}(v)` for some `v ∈ Fin n`, uniquely determined unless `A_n ≤ U`
     (`pashkovich_lemma4_subgroup`, `pashkovich_lemma4_two_mul_lt`).
5. **Sharpness Counterexamples at `n = 7` and `n = 8` (`Section 5`, `[Pashkovich14-E5]`):**
   - Explicit algebraic realizations of `PSL(2, 7) ≅ GL(3, 𝔽₂) ≤ A_7` (order `168`, index
     `15 < 21 = C(7, 2)`, primitive) and `AGL(3, 2) = GL(3, 2) ⋉ 𝔽₂³ ≤ A_8` (order `1,344`,
     index `15 < 28 = C(8, 2)`, primitive), proving that the threshold `n ≥ 9` in `Lemma 4` is
     exact (`psl27_refutes_lemma4_at_7`, `agl32_refutes_lemma4_at_8`).
-/

set_option autoImplicit false

namespace PNP.Pashkovich14SymGroupAndBochertCore

open Equiv Equiv.Perm Subgroup MulAction
open scoped BigOperators Pointwise Matrix

/-! ## Section 1: One-Point Overlap Commutator and Jordan's 3-Cycle Theorem -/

section CommutatorAndJordan

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Double binomial identity for `C(n, 2)`.** Proves `2 * n.choose 2 = n * (n - 1)` for all
natural numbers `n`. -/
theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hdvd : 2 ∣ n * (n - 1) := ⟨r * (n - 1), by rw [hr]; ring⟩
    exact Nat.mul_div_cancel' hdvd
  · have hsub : n - 1 = 2 * r := by omega
    have hdvd : 2 ∣ n * (n - 1) := ⟨n * r, by rw [hsub]; ring⟩
    exact Nat.mul_div_cancel' hdvd

omit [Fintype α] [DecidableEq α] in
/-- **Permutation inverse right cancellation (`g (g⁻¹ x) = x`).** -/
theorem perm_apply_inv (g : Perm α) (x : α) : g (g⁻¹ x) = x := by simp

omit [Fintype α] [DecidableEq α] in
/-- **Permutation inverse left cancellation (`g⁻¹ (g x) = x`).** -/
theorem perm_inv_apply (g : Perm α) (x : α) : g⁻¹ (g x) = x := by simp

/-- **One-point overlap commutator formula.** If two permutations `g, h : Equiv.Perm α` have
supports intersecting in the singleton `{x}`, then their commutator `g * h * g⁻¹ * h⁻¹` equals
the 3-cycle `Equiv.swap x (h x) * Equiv.swap x (g x)` sending `x ↦ g x ↦ h x ↦ x`. -/
theorem commutator_eq_swap_mul_swap_of_inter_support_eq_singleton
    {g h : Perm α} {x : α} (hinter : g.support ∩ h.support = {x}) :
    g * h * g⁻¹ * h⁻¹ = Equiv.swap x (h x) * Equiv.swap x (g x) := by
  have hx_mem : x ∈ g.support ∩ h.support := by rw [hinter]; simp
  have hxg : x ∈ g.support := (Finset.mem_inter.mp hx_mem).1
  have hxh : x ∈ h.support := (Finset.mem_inter.mp hx_mem).2
  have hgx_ne : g x ≠ x := mem_support.mp hxg
  have hhx_ne : h x ≠ x := mem_support.mp hxh
  have hgx_supp : g x ∈ g.support := apply_mem_support.mpr hxg
  have hhx_supp : h x ∈ h.support := apply_mem_support.mpr hxh
  have h_not_h : ∀ y, y ∈ g.support → y ≠ x → y ∉ h.support := by
    intro y hy hne hyh
    have : y ∈ ({x} : Finset α) := by rw [← hinter]; exact Finset.mem_inter.mpr ⟨hy, hyh⟩
    exact hne (Finset.mem_singleton.mp this)
  have h_not_g : ∀ y, y ∈ h.support → y ≠ x → y ∉ g.support := by
    intro y hy hne hyg
    have : y ∈ ({x} : Finset α) := by rw [← hinter]; exact Finset.mem_inter.mpr ⟨hyg, hy⟩
    exact hne (Finset.mem_singleton.mp this)
  have hgx_ne_hx : g x ≠ h x := by
    intro heq
    exact h_not_h (g x) hgx_supp hgx_ne (heq ▸ hhx_supp)
  have hgx_not_h : g x ∉ h.support := h_not_h (g x) hgx_supp hgx_ne
  have hhx_not_g : h x ∉ g.support := h_not_g (h x) hhx_supp hhx_ne
  have hginvx_supp : g⁻¹ x ∈ g.support := by
    rwa [← support_inv, apply_mem_support, support_inv]
  have hginvx_ne : g⁻¹ x ≠ x := by
    intro heq; apply hgx_ne; calc g x = g (g⁻¹ x) := by rw [heq]
      _ = x := perm_apply_inv g x
  have hginvx_not_h : g⁻¹ x ∉ h.support := h_not_h (g⁻¹ x) hginvx_supp hginvx_ne
  have hhinvx_supp : h⁻¹ x ∈ h.support := by
    rwa [← support_inv, apply_mem_support, support_inv]
  have hhinvx_ne : h⁻¹ x ≠ x := by
    intro heq; apply hhx_ne; calc h x = h (h⁻¹ x) := by rw [heq]
      _ = x := perm_apply_inv h x
  have hhinvx_not_g : h⁻¹ x ∉ g.support := h_not_g (h⁻¹ x) hhinvx_supp hhinvx_ne
  ext y
  simp only [Perm.mul_apply]
  by_cases hyx : y = x
  · subst hyx
    have h1 : g⁻¹ (h⁻¹ y) = h⁻¹ y := by
      have : h⁻¹ y ∉ (g⁻¹).support := by rwa [support_inv]
      exact notMem_support.mp this
    rw [h1, perm_apply_inv, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hgx_ne hgx_ne_hx]
  · by_cases hygx : y = g x
    · subst hygx
      have h1 : h⁻¹ (g x) = g x := by
        have : g x ∉ (h⁻¹).support := by rwa [support_inv]
        exact notMem_support.mp this
      have h2 : g (h x) = h x := notMem_support.mp hhx_not_g
      rw [h1, perm_inv_apply, h2, Equiv.swap_apply_right, Equiv.swap_apply_left]
    · by_cases hyhx : y = h x
      · subst hyhx
        have h1 : h (g⁻¹ x) = g⁻¹ x := notMem_support.mp hginvx_not_h
        rw [perm_inv_apply, h1, perm_apply_inv,
          Equiv.swap_apply_of_ne_of_ne hhx_ne hgx_ne_hx.symm, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hyx hygx, Equiv.swap_apply_of_ne_of_ne hyx hyhx]
        by_cases hyh : y ∈ h.support
        · have hy_not_g : y ∉ g.support := h_not_g y hyh hyx
          have hhinvy_supp : h⁻¹ y ∈ h.support := by
            rwa [← support_inv, apply_mem_support, support_inv]
          have hhinvy_ne : h⁻¹ y ≠ x := by
            intro heq; apply hyhx; calc y = h (h⁻¹ y) := (perm_apply_inv h y).symm
              _ = h x := by rw [heq]
          have hhinvy_not_g : h⁻¹ y ∉ (g⁻¹).support := by
            rw [support_inv]; exact h_not_g (h⁻¹ y) hhinvy_supp hhinvy_ne
          rw [notMem_support.mp hhinvy_not_g, perm_apply_inv, notMem_support.mp hy_not_g]
        · have h1 : h⁻¹ y = y := notMem_support.mp (by rwa [support_inv])
          rw [h1]
          by_cases hyg : y ∈ g.support
          · have hginvy_supp : g⁻¹ y ∈ g.support := by
              rwa [← support_inv, apply_mem_support, support_inv]
            have hginvy_ne : g⁻¹ y ≠ x := by
              intro heq; apply hygx; calc y = g (g⁻¹ y) := (perm_apply_inv g y).symm
                _ = g x := by rw [heq]
            have hginvy_not_h : g⁻¹ y ∉ h.support := h_not_h (g⁻¹ y) hginvy_supp hginvy_ne
            rw [notMem_support.mp hginvy_not_h, perm_apply_inv]
          · have h2 : g⁻¹ y = y := notMem_support.mp (by rwa [support_inv])
            rw [h2, notMem_support.mp hyh, notMem_support.mp hyg]

/-- **One-point overlap commutator is a 3-cycle.** If `g.support ∩ h.support = {x}`, then
`g * h * g⁻¹ * h⁻¹` is a 3-cycle in `Equiv.Perm α`. -/
theorem commutator_isThreeCycle_of_inter_support_eq_singleton
    {g h : Perm α} {x : α} (hinter : g.support ∩ h.support = {x}) :
    (g * h * g⁻¹ * h⁻¹).IsThreeCycle := by
  have hx_mem : x ∈ g.support ∩ h.support := by rw [hinter]; simp
  have hxg : x ∈ g.support := (Finset.mem_inter.mp hx_mem).1
  have hxh : x ∈ h.support := (Finset.mem_inter.mp hx_mem).2
  have hgx_ne : x ≠ g x := (mem_support.mp hxg).symm
  have hhx_ne : x ≠ h x := (mem_support.mp hxh).symm
  have hgx_ne_hx : h x ≠ g x := by
    intro heq
    have hmem : g x ∈ g.support ∩ h.support :=
      Finset.mem_inter.mpr ⟨apply_mem_support.mpr hxg, heq ▸ apply_mem_support.mpr hxh⟩
    rw [hinter, Finset.mem_singleton] at hmem
    exact hgx_ne hmem.symm
  rw [commutator_eq_swap_mul_swap_of_inter_support_eq_singleton hinter]
  exact isThreeCycle_swap_mul_swap_same hhx_ne hgx_ne hgx_ne_hx

/-- **Jordan's 3-cycle theorem.** Every primitive subgroup of `Equiv.Perm α` containing a 3-cycle
contains the alternating group `alternatingGroup α`. -/
theorem jordan_three_cycle_alternatingGroup_le
    (G : Subgroup (Perm α)) (hprim : IsPreprimitive G α)
    {c : Perm α} (hc3 : c.IsThreeCycle) (hcG : c ∈ G) :
    alternatingGroup α ≤ G :=
  Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hc3 hcG

end CommutatorAndJordan

/-! ## Section 2: Bochert's 1889 Index Lower Bound (`0`-BB, `0`-CFSG) -/

section Bochert

/-- **No permutation has support of size `1`.** If `g x ≠ x`, then `g x ≠ x` also belongs to
`g.support`, forcing `g.support.card ≥ 2`. -/
theorem card_support_ne_one {α : Type*} [Fintype α] [DecidableEq α] (g : Perm α) :
    g.support.card ≠ 1 := by
  intro h1
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
  have hxg : x ∈ g.support := by rw [hx]; exact Finset.mem_singleton_self x
  have hgx : g x ∈ g.support := apply_mem_support.mpr hxg
  rw [hx, Finset.mem_singleton] at hgx
  exact (mem_support.mp hxg) hgx

/-- **Pigeonhole support-localization lemma.** If a subgroup `G ≤ S_α` has index strictly smaller
than `A.card !`, then `G` contains a nontrivial permutation supported inside `A`. -/
theorem exists_nontrivial_support_subset_of_index_lt_factorial
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : Subgroup (Perm α)) (A : Finset α) (hlt : G.index < A.card.factorial) :
    ∃ g ∈ G, g ≠ 1 ∧ g.support ⊆ A := by
  classical
  let _ : Fintype (Perm α ⧸ G) := Fintype.ofFinite (Perm α ⧸ G)
  let f : Perm {x : α // x ∈ A} → Perm α ⧸ G :=
    fun σ => QuotientGroup.mk (Perm.ofSubtype σ)
  have hcard : Fintype.card (Perm α ⧸ G) < Fintype.card (Perm {x : α // x ∈ A}) := by
    rw [Fintype.card_perm, Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    exact hlt
  obtain ⟨σ₁, σ₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hmem : (Perm.ofSubtype σ₁)⁻¹ * Perm.ofSubtype σ₂ ∈ G :=
    QuotientGroup.eq.mp heq
  refine ⟨(Perm.ofSubtype σ₁)⁻¹ * Perm.ofSubtype σ₂, hmem, ?_, ?_⟩
  · intro h1
    have hof : Perm.ofSubtype σ₁ = Perm.ofSubtype σ₂ := inv_mul_eq_one.mp h1
    exact hne (Perm.ofSubtype_injective hof)
  · intro x hx
    by_contra hxA
    have h1 : Perm.ofSubtype σ₁ x = x := Perm.ofSubtype_apply_of_not_mem σ₁ hxA
    have h1' : (Perm.ofSubtype σ₁)⁻¹ x = x := by
      have : Perm.ofSubtype σ₁ ((Perm.ofSubtype σ₁)⁻¹ x) = Perm.ofSubtype σ₁ x := by
        rw [perm_apply_inv, h1]
      exact (Perm.ofSubtype σ₁).injective this
    have h2 : Perm.ofSubtype σ₂ x = x := Perm.ofSubtype_apply_of_not_mem σ₂ hxA
    have hfix : ((Perm.ofSubtype σ₁)⁻¹ * Perm.ofSubtype σ₂) x = x := by
      simp [Perm.mul_apply, h2, h1']
    exact (mem_support.mp hx) hfix

/-- **Bochert's 1889 theorem (`[S_n : G] ≥ ⌊(n + 1) / 2⌋!`).** Every primitive subgroup
`G ≤ Equiv.Perm (Fin n)` not containing `alternatingGroup (Fin n)` has index at least
`((n + 1) / 2).factorial`. Proved completely elementarily via minimal localized supports,
the 1-point overlap commutator, and Jordan's 3-cycle theorem. -/
theorem bochert_index_lower_bound {n : ℕ} (G : Subgroup (Perm (Fin n)))
    (hprim : IsPreprimitive G (Fin n)) (hnoAlt : ¬ alternatingGroup (Fin n) ≤ G) :
    ((n + 1) / 2).factorial ≤ G.index := by
  classical
  by_contra hlt
  push Not at hlt
  let k : ℕ := (n + 1) / 2
  let P : ℕ → Prop := fun m => ∀ A : Finset (Fin n), A.card = m →
    ∃ g ∈ G, g ≠ 1 ∧ g.support ⊆ A
  have hPk : P k := fun A hA =>
    exists_nontrivial_support_subset_of_index_lt_factorial G A (hA.symm ▸ hlt)
  let m : ℕ := Nat.find ⟨k, hPk⟩
  have hm_spec : P m := Nat.find_spec ⟨k, hPk⟩
  have hm_le : m ≤ k := Nat.find_min' ⟨k, hPk⟩ hPk
  have hnotP0 : ¬ P 0 := by
    intro h0
    obtain ⟨g, _, hne, hsub⟩ := h0 ∅ Finset.card_empty
    exact hne (Perm.support_eq_empty_iff.mp (Finset.subset_empty.mp hsub))
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn0' : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn0'
    apply hnoAlt
    intro σ _
    have : σ = 1 := Subsingleton.elim σ 1
    rw [this]; exact G.one_mem
  have hnotP1 : ¬ P 1 := by
    intro h1
    let x0 : Fin n := ⟨0, hn_pos⟩
    obtain ⟨g, _, hne, hsub⟩ := h1 {x0} (Finset.card_singleton x0)
    have hle1 : g.support.card ≤ 1 := by
      calc g.support.card ≤ ({x0} : Finset (Fin n)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton x0
    have hpos : 0 < g.support.card :=
      Finset.card_pos.mpr (by rwa [Finset.nonempty_iff_ne_empty, ne_eq, Perm.support_eq_empty_iff])
    exact card_support_ne_one g (by omega)
  have hm_ge2 : 2 ≤ m := by
    by_contra hm2
    have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with h0 | h1
    · exact hnotP0 (h0 ▸ hm_spec)
    · exact hnotP1 (h1 ▸ hm_spec)
  have hnotPm1 : ¬ P (m - 1) := Nat.find_min ⟨k, hPk⟩ (by omega)
  simp only [P, not_forall, not_exists, not_and] at hnotPm1
  obtain ⟨B, hBcard, hBno⟩ := hnotPm1
  have hBcompl_ge : m ≤ Bᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, hBcard]
    have h2m : 2 * m ≤ n + 1 := by
      have : m ≤ (n + 1) / 2 := hm_le
      omega
    omega
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hBcompl_ge
  obtain ⟨h, hhG, hhne, hhsub⟩ := hm_spec C hCcard
  have hhsupp_ne : h.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Perm.support_eq_empty_iff]
    exact hhne
  obtain ⟨x, hx_h⟩ := hhsupp_ne
  have hx_notB : x ∉ B := by
    have : x ∈ Bᶜ := hCsub (hhsub hx_h)
    exact Finset.mem_compl.mp this
  have hA'card : (insert x B).card = m := by
    rw [Finset.card_insert_of_notMem hx_notB, hBcard]
    omega
  obtain ⟨g, hgG, hgne, hgsub⟩ := hm_spec (insert x B) hA'card
  have hx_g : x ∈ g.support := by
    by_contra hxn
    have hsubB : g.support ⊆ B := by
      intro y hy
      have hy' := hgsub hy
      rcases Finset.mem_insert.mp hy' with rfl | hyB
      · exact absurd hy hxn
      · exact hyB
    exact hBno g hgG hgne hsubB
  have hinter : g.support ∩ h.support = {x} := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hyg, hyh⟩
      have hy1 : y ∈ insert x B := hgsub hyg
      have hy2 : y ∉ B := Finset.mem_compl.mp (hCsub (hhsub hyh))
      rcases Finset.mem_insert.mp hy1 with rfl | hyB
      · rfl
      · exact absurd hyB hy2
    · rintro rfl
      exact ⟨hx_g, hx_h⟩
  have hc3 : (g * h * g⁻¹ * h⁻¹).IsThreeCycle :=
    commutator_isThreeCycle_of_inter_support_eq_singleton hinter
  have hcG : g * h * g⁻¹ * h⁻¹ ∈ G :=
    G.mul_mem (G.mul_mem (G.mul_mem hgG hhG) (G.inv_mem hgG)) (G.inv_mem hhG)
  exact hnoAlt (jordan_three_cycle_alternatingGroup_le G hprim hc3 hcG)

/-- **Bochert factorial beats `n(n - 1)` for `n ≥ 9`.** Proves `n * (n - 1) ≤ ⌊(n + 1) / 2⌋!`
for all `n ≥ 9` (`120 ≥ 72` at `n = 9`, `120 ≥ 90` at `n = 10`, and `4 k² ≤ k!` for `k ≥ 6`). -/
theorem bochert_factorial_ge_mul_pred {n : ℕ} (hn : 9 ≤ n) :
    n * (n - 1) ≤ ((n + 1) / 2).factorial := by
  have h4k2 : ∀ k : ℕ, 6 ≤ k → 4 * k * k ≤ k.factorial := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [Nat.factorial_succ]
      have hle : m + 1 ≤ m * m := by nlinarith
      have h1 : 4 * (m + 1) * (m + 1) ≤ (m + 1) * (4 * m * m) := by
        calc 4 * (m + 1) * (m + 1) = (m + 1) * (4 * (m + 1)) := by ring
          _ ≤ (m + 1) * (4 * (m * m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hle)
          _ = (m + 1) * (4 * m * m) := by ring
      exact le_trans h1 (Nat.mul_le_mul_left (m + 1) ih)
  by_cases h9 : n = 9
  · subst h9; decide
  · by_cases h10 : n = 10
    · subst h10; decide
    · have hn11 : 11 ≤ n := by omega
      set k := (n + 1) / 2
      have hk6 : 6 ≤ k := by omega
      have hn_le : n ≤ 2 * k := by omega
      have hnm1_le : n - 1 ≤ 2 * k := by omega
      have h1 : n * (n - 1) ≤ 4 * k * k := by
        calc n * (n - 1) ≤ (2 * k) * (2 * k) := Nat.mul_le_mul hn_le hnm1_le
          _ = 4 * k * k := by ring
      exact le_trans h1 (h4k2 k hk6)

end Bochert

/-! ## Section 3: Imprimitive Wreath-Product and Intransitive Bounds -/

section ImprimitiveAndIntransitive

/-- **Unimodality lower bound for binomial coefficients.** For `2 ≤ m` and `m + 2 ≤ n`,
`n.choose 2 ≤ n.choose m`. -/
theorem choose_two_le_choose_of_two_le {n m : ℕ} (hm : 2 ≤ m) (hmn : m + 2 ≤ n) :
    n.choose 2 ≤ n.choose m := by
  induction n generalizing m with
  | zero => omega
  | succ k ih =>
    by_cases hm2 : m = 2
    · subst hm2; exact le_rfl
    · by_cases hmk : m + 2 = k + 1
      · have hsym : (k + 1).choose m = (k + 1).choose 2 := by
          have : m = k + 1 - 2 := by omega
          rw [this, Nat.choose_symm (by omega)]
        rw [hsym]
      · have hm_eq : m = (m - 1) + 1 := by omega
        have hlhs : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
        have hrhs : (k + 1).choose m = k.choose (m - 1) + k.choose m := by
          conv_lhs => rw [hm_eq, Nat.choose_succ_succ]
          rw [show (m - 1).succ = m by omega]
        rw [hlhs, hrhs]
        have hstep1 : k.choose 2 ≤ k.choose m := ih hm (by omega)
        have hstep2 : k.choose 1 ≤ k.choose (m - 1) := by
          rw [Nat.choose_one_right]
          by_cases hr1 : m - 1 = 1
          · rw [hr1, Nat.choose_one_right]
          · by_cases hrk : m - 1 = k - 1
            · rw [hrk, Nat.choose_symm (by omega), Nat.choose_one_right]
            · have hrec := ih (m := m - 1) (by omega) (by omega)
              have hk_le_c2 : k ≤ k.choose 2 := by
                have h2c := two_mul_choose_two k
                have hk3 : 3 ≤ k := by omega
                have h2k : 2 * k ≤ k * (k - 1) := by
                  have : 2 ≤ k - 1 := by omega
                  calc 2 * k = k * 2 := by ring
                    _ ≤ k * (k - 1) := Nat.mul_le_mul_left k this
                omega
              exact le_trans hk_le_c2 hrec
        exact Nat.add_le_add hstep2 hstep1

/-- **Wreath-product arithmetic inequality.** For all `a ≥ 2`, `b ≥ 2` with `8 ≤ a * b`,
`a * b * (a * b - 1) * a! * (b!)^a ≤ 2 * (a * b)!`. -/
theorem wreath_index_arith_bound {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : 8 ≤ a * b) :
    a * b * (a * b - 1) * a.factorial * (b.factorial) ^ a ≤ 2 * (a * b).factorial := by
  by_cases ha2 : a = 2
  · subst ha2
    have hb4 : 4 ≤ b := by omega
    have hcore : ∀ m : ℕ, 4 ≤ m → 2 * m * (2 * m - 1) * (m.factorial) ^ 2 ≤ (2 * m).factorial := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          ring
        rw [hfac, Nat.factorial_succ, mul_pow]
        have hpoly : (k + 1) ^ 2 ≤ 2 * k * (2 * k - 1) := by
          have hk1 : 2 * k = (2 * k - 1) + 1 := by omega
          zify [show 1 ≤ 2 * k by omega]
          nlinarith
        have hcoeff : 2 * (k + 1) * (2 * (k + 1) - 1) = (2 * k + 2) * (2 * k + 1) := by
          have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          rw [this]; ring
        have hstep : 2 * (k + 1) * (2 * (k + 1) - 1) * (k + 1) ^ 2 * (k.factorial) ^ 2 ≤
            (2 * k + 2) * (2 * k + 1) * (2 * k * (2 * k - 1) * (k.factorial) ^ 2) := by
          rw [hcoeff]
          calc (2 * k + 2) * (2 * k + 1) * (k + 1) ^ 2 * (k.factorial) ^ 2
              = (2 * k + 2) * (2 * k + 1) * ((k + 1) ^ 2 * (k.factorial) ^ 2) := by ring
            _ ≤ (2 * k + 2) * (2 * k + 1) * (2 * k * (2 * k - 1) * (k.factorial) ^ 2) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpoly)
        calc 2 * (k + 1) * (2 * (k + 1) - 1) * ((k + 1) ^ 2 * (k.factorial) ^ 2)
            = 2 * (k + 1) * (2 * (k + 1) - 1) * (k + 1) ^ 2 * (k.factorial) ^ 2 := by ring
          _ ≤ (2 * k + 2) * (2 * k + 1) * (2 * k * (2 * k - 1) * (k.factorial) ^ 2) := hstep
          _ ≤ (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := Nat.mul_le_mul_left _ ih
    have h2 := hcore b hb4
    have hfac2 : (2 : ℕ).factorial = 2 := rfl
    rw [hfac2]
    linarith
  · have ha3 : 3 ≤ a := by omega
    have hcore_ge3 : ∀ a : ℕ, 3 ≤ a →
        a * b * (a * b - 1) * a.factorial * (b.factorial) ^ a ≤ 2 * (a * b).factorial := by
      intro a ha3'
      induction a, ha3' using Nat.le_induction with
      | base =>
        have hcore3 : ∀ m : ℕ, 2 ≤ m →
            9 * m * (3 * m - 1) * (m.factorial) ^ 3 ≤ (3 * m).factorial := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => decide
          | succ k hk ih =>
            have hfac : (3 * (k + 1)).factorial =
                (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial := by
              rw [show 3 * (k + 1) = (3 * k + 2) + 1 by omega,
                Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
              ring
            rw [hfac, Nat.factorial_succ, mul_pow]
            have hpoly : (k + 1) ^ 3 ≤ 3 * k * (3 * k - 1) * (3 * k + 1) := by
              have h1 : k + 1 ≤ 3 * k := by omega
              have h2 : k + 1 ≤ 3 * k - 1 := by omega
              have h3 : k + 1 ≤ 3 * k + 1 := by omega
              calc (k + 1) ^ 3 = (k + 1) * (k + 1) * (k + 1) := by ring
                _ ≤ (3 * k) * (3 * k - 1) * (3 * k + 1) :=
                    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
            have hstep : 9 * (k + 1) * (3 * (k + 1) - 1) * (k + 1) ^ 3 ≤
                (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (9 * k * (3 * k - 1)) := by
              have h3 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
              rw [h3]
              have hfac_eq : 9 * (k + 1) * (3 * k + 2) * (k + 1) ^ 3 =
                  3 * (3 * k + 3) * (3 * k + 2) * (k + 1) ^ 3 := by ring
              have hrhs_eq : (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (9 * k * (3 * k - 1)) =
                  3 * (3 * k + 3) * (3 * k + 2) * (3 * k * (3 * k - 1) * (3 * k + 1)) := by ring
              rw [hfac_eq, hrhs_eq]
              exact Nat.mul_le_mul_left _ hpoly
            calc 9 * (k + 1) * (3 * (k + 1) - 1) * ((k + 1) ^ 3 * (k.factorial) ^ 3)
                = (9 * (k + 1) * (3 * (k + 1) - 1) * (k + 1) ^ 3) * (k.factorial) ^ 3 := by ring
              _ ≤ ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (9 * k * (3 * k - 1))) *
                  (k.factorial) ^ 3 := Nat.mul_le_mul_right _ hstep
              _ = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
                  (9 * k * (3 * k - 1) * (k.factorial) ^ 3) := by ring
              _ ≤ (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial :=
                  Nat.mul_le_mul_left _ ih
        have h3 := hcore3 b hb
        have hfac3 : (3 : ℕ).factorial = 6 := rfl
        rw [hfac3]
        linarith
      | succ k hk ih =>
        have hchoose_fac : ((k + 1) * b).choose b * b.factorial * (k * b).factorial =
            ((k + 1) * b).factorial := by
          have hle : b ≤ (k + 1) * b := by nlinarith
          have hsub : (k + 1) * b - b = k * b := by
            have : (k + 1) * b = k * b + b := by ring
            omega
          have := Nat.choose_mul_factorial_mul_factorial hle
          rwa [hsub] at this
        have hc2 : ((k + 1) * b).choose 2 ≤ ((k + 1) * b).choose b :=
          choose_two_le_choose_of_two_le hb (by nlinarith)
        have hc2_eq : 2 * ((k + 1) * b).choose 2 = (k + 1) * b * ((k + 1) * b - 1) :=
          two_mul_choose_two ((k + 1) * b)
        have hkey : (k + 1) * ((k + 1) * b * ((k + 1) * b - 1)) ≤
            k * b * (k * b - 1) * ((k + 1) * b).choose b := by
          have h2c : (k + 1) * b * ((k + 1) * b - 1) ≤ 2 * ((k + 1) * b).choose b := by
            rw [← hc2_eq]; exact Nat.mul_le_mul_left 2 hc2
          have hmul : 2 * (k + 1) ≤ k * b * (k * b - 1) := by
            have hkb6 : 6 ≤ k * b := by nlinarith
            have hkb5 : 5 ≤ k * b - 1 := by omega
            have h2k : 2 * (k + 1) ≤ 3 * k := by omega
            have h3k : 3 * k ≤ k * b * 5 := by nlinarith
            exact le_trans h2k (le_trans h3k (Nat.mul_le_mul_left (k * b) hkb5))
          calc (k + 1) * ((k + 1) * b * ((k + 1) * b - 1))
              ≤ (k + 1) * (2 * ((k + 1) * b).choose b) := Nat.mul_le_mul_left _ h2c
            _ = (2 * (k + 1)) * ((k + 1) * b).choose b := by ring
            _ ≤ (k * b * (k * b - 1)) * ((k + 1) * b).choose b := Nat.mul_le_mul_right _ hmul
        rw [Nat.factorial_succ, pow_succ]
        calc (k + 1) * b * ((k + 1) * b - 1) * ((k + 1) * k.factorial) *
              (b.factorial ^ k * b.factorial)
            = ((k + 1) * ((k + 1) * b * ((k + 1) * b - 1))) *
              (k.factorial * b.factorial ^ k * b.factorial) := by ring
          _ ≤ (k * b * (k * b - 1) * ((k + 1) * b).choose b) *
              (k.factorial * b.factorial ^ k * b.factorial) := Nat.mul_le_mul_right _ hkey
          _ = (k * b * (k * b - 1) * k.factorial * b.factorial ^ k) *
              (((k + 1) * b).choose b * b.factorial) := by ring
          _ ≤ (2 * (k * b).factorial) * (((k + 1) * b).choose b * b.factorial) :=
              Nat.mul_le_mul_right _ ih
          _ = 2 * (((k + 1) * b).choose b * b.factorial * (k * b).factorial) := by ring
          _ = 2 * ((k + 1) * b).factorial := by rw [hchoose_fac]
    exact hcore_ge3 a ha3

/-- **Imprimitive alternating subgroup cardinality bound (`2 |H| ≤ a! (b!)^a`).**
If `H ≤ A_n` acts transitively on `Fin n` and preserves a nontrivial block `B` of size `b ≥ 2`
with `a ≥ 2` translates (`b * a = n`), then `H` embeds in the even half of the wreath product
`S_b ≀ S_a`, giving `2 * Nat.card H ≤ a! * (b!)^a`. -/
theorem card_alternating_imprimitive_le {n : ℕ} (H : Subgroup (alternatingGroup (Fin n)))
    [IsPretransitive H (Fin n)] {B : Set (Fin n)} (hB : IsBlock H B)
    (hB_nonempty : B.Nonempty) (hB_not_sub : ¬ B.Subsingleton) (hB_ne_univ : B ≠ Set.univ) :
    let b := B.ncard
    let a := (orbit H B).ncard
    2 ≤ b ∧ 2 ≤ a ∧ b * a = n ∧ 2 * Nat.card H ≤ a.factorial * (b.factorial) ^ a := by
  classical
  set b := B.ncard
  set a := (orbit H B).ncard
  have hba : b * a = n := by
    have := hB.ncard_block_mul_ncard_orbit_eq hB_nonempty
    simpa [b, a] using this
  have hb2 : 2 ≤ b := by
    rw [Set.not_subsingleton_iff] at hB_not_sub
    obtain ⟨x, hx, y, hy, hxy⟩ := hB_not_sub
    have hsub : ({x, y} : Set (Fin n)) ⊆ B := by
      intro z hz; rcases hz with rfl | rfl <;> assumption
    have hcard : ({x, y} : Set (Fin n)).ncard = 2 := Set.ncard_pair hxy
    have hle := Set.ncard_le_ncard hsub B.toFinite
    omega
  have ha2 : 2 ≤ a := by
    by_contra ha1
    have ha_cases : a = 0 ∨ a = 1 := by omega
    rcases ha_cases with ha0 | ha1'
    · have : (orbit H B).Nonempty := ⟨B, mem_orbit_self B⟩
      have hpos : 0 < a := (Set.ncard_pos (orbit H B).toFinite).mpr this
      omega
    · have hbn : b = n := by rw [ha1', mul_one] at hba; exact hba
      have huniv : B = Set.univ :=
        Set.eq_of_subset_of_ncard_le (Set.subset_univ B)
          (by rw [Set.ncard_univ]; simpa [b] using hbn.ge)
      exact hB_ne_univ huniv
  refine ⟨hb2, ha2, hba, ?_⟩
  -- Define the wreath subgroup `W ≤ Perm (Fin n)` preserving the partition `orbit H B`.
  let O : Set (Set (Fin n)) := orbit H B
  let W : Subgroup (Perm (Fin n)) :=
    { carrier := {σ : Perm (Fin n) | ∀ T ∈ O, σ • T ∈ O}
      mul_mem' := fun {σ τ} hσ hτ T hT => by
        rw [mul_smul]; exact hσ _ (hτ T hT)
      one_mem' := fun T hT => by simpa using hT
      inv_mem' := fun {σ} hσ T hT => by
        let fO : O → O := fun S => ⟨σ • S.val, hσ S.val S.prop⟩
        have hinj : Function.Injective fO := fun S₁ S₂ heq =>
          Subtype.ext ((MulAction.injective σ) (congrArg Subtype.val heq))
        have hsurj : Function.Surjective fO := Finite.surjective_of_injective hinj
        obtain ⟨S, hS⟩ := hsurj ⟨T, hT⟩
        have hS_eq : σ • S.val = T := congrArg Subtype.val hS
        have hinv : σ⁻¹ • T = S.val := by rw [← hS_eq, inv_smul_smul]
        rw [hinv]; exact S.prop }
  let G : Subgroup (Perm (Fin n)) := H.map (alternatingGroup (Fin n)).subtype
  have hG_le_W : G ≤ W := by
    intro σ hσ T hT
    rcases hσ with ⟨g, hgH, rfl⟩
    rcases hT with ⟨h, rfl⟩
    refine ⟨⟨g, hgH⟩ * h, ?_⟩
    change ((⟨g, hgH⟩ * h) : H) • B = (g : Perm (Fin n)) • (h • B)
    rw [mul_smul]
    rfl
  have hG_le_A : G ≤ alternatingGroup (Fin n) := by
    intro σ hσ
    rcases hσ with ⟨g, _, rfl⟩
    exact g.prop
  have hW_odd : ∃ τ ∈ W, Perm.sign τ = -1 := by
    rw [Set.not_subsingleton_iff] at hB_not_sub
    obtain ⟨x, hx, y, hy, hxy⟩ := hB_not_sub
    refine ⟨Equiv.swap x y, ?_, Perm.sign_swap hxy⟩
    intro T hT
    rcases hT with ⟨g, rfl⟩
    have hdisj : g • B = B ∨ Disjoint (g • B) B := hB.smul_eq_or_disjoint g
    have hswap_fix : ∀ S : Set (Fin n), (S = B ∨ Disjoint S B) → Equiv.swap x y • S = S := by
      intro S hS
      ext z
      simp only [Set.mem_smul_set, Perm.smul_def]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases hS with rfl | hdj
        · by_cases hwx : w = x
          · subst hwx; rwa [Equiv.swap_apply_left]
          · by_cases hwy : w = y
            · subst hwy; rwa [Equiv.swap_apply_right]
            · rwa [Equiv.swap_apply_of_ne_of_ne hwx hwy]
        · have hwx : w ≠ x := fun h => Set.disjoint_left.mp hdj hw (h ▸ hx)
          have hwy : w ≠ y := fun h => Set.disjoint_left.mp hdj hw (h ▸ hy)
          rwa [Equiv.swap_apply_of_ne_of_ne hwx hwy]
      · intro hz
        refine ⟨Equiv.swap x y z, ?_, Equiv.swap_apply_self x y z⟩
        rcases hS with rfl | hdj
        · by_cases hzx : z = x
          · subst hzx; rwa [Equiv.swap_apply_left]
          · by_cases hzy : z = y
            · subst hzy; rwa [Equiv.swap_apply_right]
            · rwa [Equiv.swap_apply_of_ne_of_ne hzx hzy]
        · have hzx : z ≠ x := fun h => Set.disjoint_left.mp hdj hz (h ▸ hx)
          have hzy : z ≠ y := fun h => Set.disjoint_left.mp hdj hz (h ▸ hy)
          rwa [Equiv.swap_apply_of_ne_of_ne hzx hzy]
    rw [hswap_fix (g • B) hdisj]
    exact ⟨g, rfl⟩
  have h2_WA : 2 * Nat.card (W ⊓ alternatingGroup (Fin n) : Subgroup (Perm (Fin n))) =
      Nat.card W := by
    let φ : W →* ℤˣ := Perm.sign.comp W.subtype
    have hsurj : Function.Surjective φ := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one φ⟩
      · obtain ⟨τ, hτW, hτs⟩ := hW_odd
        exact ⟨⟨τ, hτW⟩, hτs⟩
    have hker_card : Nat.card φ.ker =
        Nat.card (W ⊓ alternatingGroup (Fin n) : Subgroup (Perm (Fin n))) := by
      refine Nat.card_congr
        { toFun := fun x => ⟨x.val.val, ⟨x.val.prop, Perm.mem_alternatingGroup.mpr x.prop⟩⟩
          invFun := fun x => ⟨⟨x.val, x.prop.1⟩, Perm.mem_alternatingGroup.mp x.prop.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hidx : φ.ker.index = 2 := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj]
      simp [Nat.card_eq_fintype_card]
    have hlag := Subgroup.index_mul_card φ.ker
    rw [hidx, hker_card] at hlag
    exact hlag
  have hW_card : Nat.card W ≤ a.factorial * (b.factorial) ^ a := by
    have hO_card : Fintype.card O = a := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hT_card : ∀ T : O, Fintype.card T.val = b := by
      rintro ⟨T, ⟨g, rfl⟩⟩
      have hnc : (g • B).ncard = B.ncard := by
        rw [← Set.image_smul, Set.ncard_image_of_injective _ (MulAction.injective g)]
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hnc]
    let eT : ∀ T : O, T.val ≃ Fin b := fun T => Fintype.equivFinOfCardEq (hT_card T)
    let actO : W → Perm O := fun σ =>
      Equiv.ofBijective (fun T => ⟨σ.val • T.val, σ.prop T.val T.prop⟩)
        (Finite.injective_iff_bijective.mp fun T₁ T₂ heq =>
          Subtype.ext ((MulAction.injective σ.val) (congrArg Subtype.val heq)))
    let actLoc : W → O → Perm (Fin b) := fun σ T =>
      let e1 : T.val ≃ (actO σ T).val :=
        Equiv.ofBijective (fun x => ⟨σ.val x.val, Set.smul_mem_smul_set x.prop⟩)
          ⟨fun x y heq => Subtype.ext (σ.val.injective (congrArg Subtype.val heq)),
           fun ⟨y, hy⟩ => by
             rcases hy with ⟨x, hx, rfl⟩
             exact ⟨⟨x, hx⟩, rfl⟩⟩
      ((eT T).symm.trans e1).trans (eT (actO σ T))
    let enc : W → Perm O × (O → Perm (Fin b)) := fun σ => (actO σ, actLoc σ)
    have henc_inj : Function.Injective enc := by
      intro σ₁ σ₂ heq
      have hπ : actO σ₁ = actO σ₂ := congrArg Prod.fst heq
      have hloc : actLoc σ₁ = actLoc σ₂ := congrArg Prod.snd heq
      apply Subtype.ext
      refine Equiv.ext fun x => ?_
      obtain ⟨x0, hx0⟩ := hB_nonempty
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H x0 x
      let T : O := ⟨g • B, ⟨g, rfl⟩⟩
      have hxT : x ∈ T.val := by rw [← hg]; exact Set.smul_mem_smul_set hx0
      have hloc_app : actLoc σ₁ T (eT T ⟨x, hxT⟩) = actLoc σ₂ T (eT T ⟨x, hxT⟩) := by
        rw [hloc]
      have hloc_eval : ∀ (σ : W),
          actLoc σ T (eT T ⟨x, hxT⟩) =
            eT (actO σ T) ⟨σ.val x, Set.smul_mem_smul_set hxT⟩ := fun σ => by
        dsimp only [actLoc]
        rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
        rfl
      rw [hloc_eval σ₁, hloc_eval σ₂] at hloc_app
      have heq_t : actO σ₁ T = actO σ₂ T := congrArg (fun p : Perm O => p T) hπ
      have hval_eq : ∀ {S₁ S₂ : O} (hS : S₁ = S₂) (u₁ : S₁.val) (u₂ : S₂.val),
          eT S₁ u₁ = eT S₂ u₂ → u₁.val = u₂.val := by
        intro S₁ S₂ hS u₁ u₂ hu
        subst hS
        exact congrArg Subtype.val ((eT S₁).injective hu)
      exact hval_eq heq_t ⟨σ₁.val x, Set.smul_mem_smul_set hxT⟩
        ⟨σ₂.val x, Set.smul_mem_smul_set hxT⟩ hloc_app
    calc Nat.card W = Fintype.card W := Nat.card_eq_fintype_card
      _ ≤ Fintype.card (Perm O × (O → Perm (Fin b))) := Fintype.card_le_of_injective enc henc_inj
      _ = a.factorial * (b.factorial) ^ a := by
          rw [Fintype.card_prod, Fintype.card_perm, hO_card, Fintype.card_fun,
            Fintype.card_perm, Fintype.card_fin, hO_card]
  have hHG : Nat.card H = Nat.card G :=
    Nat.card_congr (Equiv.ofBijective
      (fun x : H => (⟨(x.val : Perm (Fin n)), ⟨x.val, x.prop, rfl⟩⟩ : G))
      ⟨fun x y h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)),
       fun ⟨σ, ⟨g, hgH, hσ⟩⟩ => ⟨⟨g, hgH⟩, Subtype.ext hσ⟩⟩)
  have hG_le_WA : G ≤ W ⊓ alternatingGroup (Fin n) := le_inf hG_le_W hG_le_A
  have hcard_le : Nat.card G ≤
      Nat.card (W ⊓ alternatingGroup (Fin n) : Subgroup (Perm (Fin n))) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (Subgroup.inclusion hG_le_WA)
      (Subgroup.inclusion_injective hG_le_WA)
  calc 2 * Nat.card H = 2 * Nat.card G := by rw [hHG]
    _ ≤ 2 * Nat.card (W ⊓ alternatingGroup (Fin n) : Subgroup (Perm (Fin n))) :=
        Nat.mul_le_mul_left 2 hcard_le
    _ = Nat.card W := h2_WA
    _ ≤ a.factorial * (b.factorial) ^ a := hW_card

/-- **Imprimitive alternating subgroups have index at least `C(n, 2)` (`n ≥ 8`).** -/
theorem imprimitive_alternating_index_ge_choose_two {n : ℕ} (hn : 8 ≤ n)
    (H : Subgroup (alternatingGroup (Fin n)))
    [IsPretransitive H (Fin n)] (hnotprim : ¬ IsPreprimitive H (Fin n)) :
    n.choose 2 ≤ H.index := by
  classical
  have hblk : ∃ B : Set (Fin n), IsBlock H B ∧ ¬ B.Subsingleton ∧ B ≠ Set.univ := by
    by_contra hno
    push Not at hno
    apply hnotprim
    refine ⟨fun {B} hB => ?_⟩
    by_cases hsub : B.Subsingleton
    · exact Or.inl hsub
    · exact Or.inr (hno B hB (Set.not_subsingleton_iff.mp hsub))
  obtain ⟨B, hB, hB_not_sub, hB_ne_univ⟩ := hblk
  have hB_ne : B.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hB_not_sub (h ▸ Set.subsingleton_empty)
  obtain ⟨hb2, ha2, hba, hcardH⟩ :=
    card_alternating_imprimitive_le H hB hB_ne hB_not_sub hB_ne_univ
  set b := B.ncard
  set a := (orbit H B).ncard
  have hwr : a * b * (a * b - 1) * a.factorial * (b.factorial) ^ a ≤ 2 * (a * b).factorial :=
    wreath_index_arith_bound ha2 hb2 (by rw [mul_comm, hba]; exact hn)
  rw [mul_comm a b, hba] at hwr
  have hA_card : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have hlag := Subgroup.index_mul_card (alternatingGroup (Fin n))
    rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin n),
      Fintype.card_fin] at hlag
    exact hlag
  have hH_lag : H.index * Nat.card H = Nat.card (alternatingGroup (Fin n)) :=
    Subgroup.index_mul_card H
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hc2_eq : 2 * n.choose 2 = n * (n - 1) := two_mul_choose_two n
  have hmul : 2 * n.choose 2 * (2 * Nat.card H) ≤ 2 * H.index * (2 * Nat.card H) := by
    calc 2 * n.choose 2 * (2 * Nat.card H)
        = n * (n - 1) * (2 * Nat.card H) := by rw [hc2_eq]
      _ ≤ n * (n - 1) * (a.factorial * b.factorial ^ a) := Nat.mul_le_mul_left _ hcardH
      _ = n * (n - 1) * a.factorial * b.factorial ^ a := by ring
      _ ≤ 2 * n.factorial := hwr
      _ = 2 * (2 * Nat.card (alternatingGroup (Fin n))) := by rw [hA_card]
      _ = 2 * (2 * (H.index * Nat.card H)) := by rw [hH_lag]
      _ = 2 * H.index * (2 * Nat.card H) := by ring
  have h2H_pos : 0 < 2 * Nat.card H := by omega
  have hle2 : 2 * n.choose 2 ≤ 2 * H.index := Nat.le_of_mul_le_mul_right hmul h2H_pos
  omega

/-- **Alternating group acts transitively on fixed-size subsets (`n ≥ 3`).**
For any `s, t : Finset (Fin n)` of equal cardinality, there exists `π ∈ A_n` with `π • s = t`. -/
theorem alternating_exists_smul_finset_eq {n : ℕ} (hn : 3 ≤ n)
    (s t : Finset (Fin n)) (hcard : s.card = t.card) :
    ∃ π : alternatingGroup (Fin n), π • (s : Set (Fin n)) = (t : Set (Fin n)) := by
  classical
  have hccard : sᶜ.card = tᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  let e1 : s ≃ t := Fintype.equivOfCardEq (by simp [hcard])
  let e2 : {x : Fin n // x ∉ s} ≃ {x : Fin n // x ∉ t} :=
    Fintype.equivOfCardEq (by
      have hs : Fintype.card {x : Fin n // x ∉ s} = sᶜ.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_compl]
      have ht : Fintype.card {x : Fin n // x ∉ t} = tᶜ.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_compl]
      rw [hs, ht, hccard])
  let σ : Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ s)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ t)))
  have hσs : σ • (s : Set (Fin n)) = (t : Set (Fin n)) := by
    ext y
    simp only [Set.mem_smul_set, Perm.smul_def, Finset.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hx]
    · intro hy
      refine ⟨(e1.symm ⟨y, hy⟩).val, (e1.symm ⟨y, hy⟩).prop, ?_⟩
      simp [σ, Equiv.sumCompl_symm_apply_of_pos (e1.symm ⟨y, hy⟩).prop]
  rcases Int.units_eq_one_or (Perm.sign σ) with hpos | hneg
  · exact ⟨⟨σ, Perm.mem_alternatingGroup.mpr hpos⟩, hσs⟩
  · have htwo : 2 ≤ s.card ∨ 2 ≤ sᶜ.card := by
      have := Finset.card_compl s
      rw [Fintype.card_fin] at this
      omega
    have hex_swap : ∃ a b : Fin n, a ≠ b ∧ ((a ∈ s ∧ b ∈ s) ∨ (a ∉ s ∧ b ∉ s)) := by
      rcases htwo with hs2 | hsc2
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
        exact ⟨a, b, hab, Or.inl ⟨ha, hb⟩⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < sᶜ.card)
        exact ⟨a, b, hab, Or.inr ⟨Finset.mem_compl.mp ha, Finset.mem_compl.mp hb⟩⟩
    obtain ⟨a, b, hab, hside⟩ := hex_swap
    let τ : Perm (Fin n) := σ * Equiv.swap a b
    have hτ_even : τ ∈ alternatingGroup (Fin n) := by
      rw [Perm.mem_alternatingGroup, map_mul, hneg, Perm.sign_swap hab]; decide
    have hswap_s : Equiv.swap a b • (s : Set (Fin n)) = (s : Set (Fin n)) := by
      ext z
      simp only [Set.mem_smul_set, Perm.smul_def, Finset.mem_coe]
      have himp : ∀ w, w ∈ s → Equiv.swap a b w ∈ s := by
        intro w hw
        rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · by_cases hwa : w = a
          · subst hwa; rwa [Equiv.swap_apply_left]
          · by_cases hwb : w = b
            · subst hwb; rwa [Equiv.swap_apply_right]
            · rwa [Equiv.swap_apply_of_ne_of_ne hwa hwb]
        · have hwa : w ≠ a := fun h => ha (h ▸ hw)
          have hwb : w ≠ b := fun h => hb (h ▸ hw)
          rwa [Equiv.swap_apply_of_ne_of_ne hwa hwb]
      exact ⟨fun ⟨w, hw, h⟩ => h ▸ himp w hw,
        fun hz => ⟨Equiv.swap a b z, himp z hz, Equiv.swap_apply_self a b z⟩⟩
    refine ⟨⟨τ, hτ_even⟩, ?_⟩
    change (σ * Equiv.swap a b) • (s : Set (Fin n)) = (t : Set (Fin n))
    rw [mul_smul, hswap_s, hσs]

/-- **Set-stabilizer index in `A_n` equals `C(n, |s|)` (`n ≥ 3`).** -/
theorem alternating_set_stabilizer_index_eq_choose {n : ℕ} (hn : 3 ≤ n) (s : Finset (Fin n)) :
    (MulAction.stabilizer (alternatingGroup (Fin n)) (s : Set (Fin n))).index = n.choose s.card := by
  classical
  rw [MulAction.index_stabilizer]
  let P : Finset (Set (Fin n)) :=
    (Finset.powersetCard s.card (Finset.univ : Finset (Fin n))).image (fun t : Finset (Fin n) => (t : Set (Fin n)))
  have horb : orbit (alternatingGroup (Fin n)) (s : Set (Fin n)) = (P : Set (Set (Fin n))) := by
    ext T
    simp only [P, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨⟨π, _⟩, rfl⟩
      refine ⟨s.image π, Finset.card_image_of_injective s π.injective, ?_⟩
      ext x
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_smul_set]
      exact Iff.rfl
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨π, hπ⟩ := alternating_exists_smul_finset_eq hn s t ht.symm
      exact ⟨π, hπ⟩
  rw [horb, Set.ncard_coe_finset]
  dsimp only [P]
  rw [Finset.card_image_of_injective _ Finset.coe_injective,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Alternating group acts transitively on `Fin n` (`n ≥ 3`).** -/
theorem alternating_isPretransitive {n : ℕ} (hn : 3 ≤ n) :
    IsPretransitive (alternatingGroup (Fin n)) (Fin n) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨π, hπ⟩ := alternating_exists_smul_finset_eq hn {x} {y} (by simp)
  refine ⟨π, ?_⟩
  have hx : π • x ∈ ({y} : Set (Fin n)) := by
    rw [← Finset.coe_singleton, ← hπ]
    exact Set.smul_mem_smul_set (by simp)
  exact Set.mem_singleton_iff.mp hx

/-- **Point-stabilizer index in `A_n` equals `n` (`n ≥ 3`).** -/
theorem alternating_point_stabilizer_index {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (MulAction.stabilizer (alternatingGroup (Fin n)) v).index = n := by
  have : IsPretransitive (alternatingGroup (Fin n)) (Fin n) := alternating_isPretransitive hn
  rw [MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Point stabilizer in `A_n` is isomorphic to `A_{n-1}` (via `{x : Fin n // x ≠ v}`).** -/
noncomputable def alternatingPointStabilizerEquiv {n : ℕ} (v : Fin n) :
    MulAction.stabilizer (alternatingGroup (Fin n)) v ≃*
      alternatingGroup {x : Fin n // x ≠ v} :=
  { toFun := fun ⟨⟨σ, hσ⟩, hfix⟩ =>
      have hfix' : σ v = v := hfix
      let τ : Perm {x : Fin n // x ≠ v} :=
        { toFun := fun x => ⟨σ x.val, fun heq => x.prop (σ.injective (heq.trans hfix'.symm))⟩
          invFun := fun x => ⟨σ⁻¹ x.val, fun heq => x.prop (by
            have : σ (σ⁻¹ x.val) = σ v := congrArg σ heq
            simpa [Equiv.apply_symm_apply, hfix'] using this)⟩
          left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply σ x.val)
          right_inv := fun x => Subtype.ext (Equiv.apply_symm_apply σ x.val) }
      have hof : Perm.ofSubtype τ = σ := by
        refine Equiv.ext fun x => ?_
        by_cases hxv : x = v
        · subst hxv
          rw [Perm.ofSubtype_apply_of_not_mem τ (by simp), hfix']
        · exact Perm.ofSubtype_apply_of_mem τ hxv
      have hτA : τ ∈ alternatingGroup {x : Fin n // x ≠ v} := by
        rw [Perm.mem_alternatingGroup]
        have h1 : Perm.sign (Perm.ofSubtype τ) = Perm.sign τ := Perm.sign_ofSubtype τ
        rw [hof] at h1
        exact h1.symm.trans (Perm.mem_alternatingGroup.mp hσ)
      ⟨τ, hτA⟩
    invFun := fun ⟨τ, hτ⟩ =>
      let σ : Perm (Fin n) := Perm.ofSubtype τ
      have hσA : σ ∈ alternatingGroup (Fin n) := by
        rw [Perm.mem_alternatingGroup, Perm.sign_ofSubtype]
        exact Perm.mem_alternatingGroup.mp hτ
      have hfix : (⟨σ, hσA⟩ : alternatingGroup (Fin n)) • v = v :=
        Perm.ofSubtype_apply_of_not_mem τ (by simp)
      ⟨⟨σ, hσA⟩, hfix⟩
    left_inv := fun ⟨⟨σ, hσ⟩, hfix⟩ => by
      have hfix' : σ v = v := hfix
      have hmem : ∀ (p : Perm {x : Fin n // x ≠ v}) (x : Fin n) (hx : x ≠ v),
          Perm.ofSubtype p x = (p ⟨x, hx⟩).val := fun p x hx => Perm.ofSubtype_apply_of_mem p hx
      have hnotmem : ∀ (p : Perm {x : Fin n // x ≠ v}),
          Perm.ofSubtype p v = v := fun p => Perm.ofSubtype_apply_of_not_mem p (by simp)
      apply Subtype.ext; apply Subtype.ext
      refine Equiv.ext fun x => ?_
      dsimp only
      by_cases hxv : x = v
      · subst hxv
        exact (hnotmem _).trans hfix'.symm
      · exact hmem _ x hxv
    right_inv := fun ⟨τ, hτ⟩ => by
      apply Subtype.ext
      refine Equiv.ext fun ⟨x, hx⟩ => ?_
      exact Subtype.ext (Perm.ofSubtype_apply_of_mem τ hx)
    map_mul' := fun ⟨⟨σ₁, _⟩, _⟩ ⟨⟨σ₂, _⟩, _⟩ => by
      apply Subtype.ext
      refine Equiv.ext fun ⟨x, hx⟩ => rfl }

/-- **Subgroup of a point stabilizer in `A_n` of index `< n(n - 1)` equals the stabilizer (`n ≥ 6`).**
Uses simplicity of `A_{n-1}`: a proper subgroup of index `r < n - 1` would embed `A_{n-1}` into
`S_r`, contradicting `(n - 1)!/2 > (n - 2)!`. -/
theorem alternating_point_stabilizer_eq_of_index_lt {n : ℕ} (hn : 6 ≤ n) (v : Fin n)
    (H : Subgroup (alternatingGroup (Fin n)))
    (hle : H ≤ MulAction.stabilizer (alternatingGroup (Fin n)) v)
    (hlt : H.index < n * (n - 1)) :
    H = MulAction.stabilizer (alternatingGroup (Fin n)) v := by
  classical
  set S := MulAction.stabilizer (alternatingGroup (Fin n)) v
  have hS_idx : S.index = n := alternating_point_stabilizer_index (by omega) v
  have hrel : H.relIndex S * n = H.index := by
    have hmul := Subgroup.relIndex_mul_index hle
    rwa [hS_idx] at hmul
  have hrel_lt : H.relIndex S < n - 1 := by nlinarith
  let K : Subgroup S := H.subgroupOf S
  have hK_idx : K.index < n - 1 := hrel_lt
  by_contra hne
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    apply hne
    apply le_antisymm hle
    intro g hg
    have : (⟨g, hg⟩ : S) ∈ K := htop ▸ Subgroup.mem_top _
    exact this
  have hcard_sub : Nat.card {x : Fin n // x ≠ v} = n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
  have hsimp_alt : IsSimpleGroup (alternatingGroup {x : Fin n // x ≠ v}) :=
    alternatingGroup.isSimpleGroup (by omega)
  have hsimp_S : IsSimpleGroup S := (alternatingPointStabilizerEquiv v).isSimpleGroup
  let φ : S →* Perm (S ⧸ K) := MulAction.toPermHom S (S ⧸ K)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    have hK_le : ∀ g : S, g ∈ K := by
      intro g
      have hg : φ g = 1 := by rw [← MonoidHom.mem_ker, htop]; trivial
      have h1 : g • (QuotientGroup.mk (1 : S) : S ⧸ K) = QuotientGroup.mk (1 : S) := by
        simpa [φ] using congrFun (congrArg Equiv.toFun hg) (QuotientGroup.mk (1 : S) : S ⧸ K)
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk (1 : S) at h1
      rw [mul_one] at h1
      have hinv := QuotientGroup.eq.mp h1
      simpa using K.inv_mem hinv
    exact hK_ne_top (eq_top_iff.mpr fun g _ => hK_le g)
  have hker_bot : φ.ker = ⊥ :=
    (hsimp_S.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  let _ : Fintype (S ⧸ K) := Fintype.ofFinite (S ⧸ K)
  have hS_le_perm : Nat.card S ≤ (K.index).factorial := by
    calc Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
      _ ≤ Fintype.card (Perm (S ⧸ K)) := Fintype.card_le_of_injective φ hinj
      _ = (Fintype.card (S ⧸ K)).factorial := Fintype.card_perm
      _ = (K.index).factorial := by rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  have hS_card : 2 * Nat.card S = (n - 1).factorial := by
    have h1 : Nat.card S = Nat.card (alternatingGroup {x : Fin n // x ≠ v}) :=
      Nat.card_congr (alternatingPointStabilizerEquiv v).toEquiv
    have : Nontrivial {x : Fin n // x ≠ v} :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard_sub]; omega)
    have hlag := Subgroup.index_mul_card (alternatingGroup {x : Fin n // x ≠ v})
    rw [alternatingGroup.index_eq_two, Nat.card_perm, hcard_sub] at hlag
    rw [h1, hlag]
  have hK_fac_le : (K.index).factorial ≤ (n - 2).factorial := Nat.factorial_le (by omega)
  have hfac_split : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    have : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ]
    rw [← this]
  have h2_le : (n - 1) * (n - 2).factorial ≤ 2 * (n - 2).factorial := by
    calc (n - 1) * (n - 2).factorial = (n - 1).factorial := hfac_split.symm
      _ = 2 * Nat.card S := hS_card.symm
      _ ≤ 2 * (K.index).factorial := Nat.mul_le_mul_left 2 hS_le_perm
      _ ≤ 2 * (n - 2).factorial := Nat.mul_le_mul_left 2 hK_fac_le
  have hpos : 0 < (n - 2).factorial := Nat.factorial_pos _
  have hle' : n - 1 ≤ 2 := Nat.le_of_mul_le_mul_right h2_le hpos
  omega

/-- **Point stabilizers in `A_n` determine the fixed point uniquely (`n ≥ 4`).** -/
theorem alternating_point_stabilizer_injective {n : ℕ} (hn : 4 ≤ n) {v w : Fin n}
    (heq : MulAction.stabilizer (alternatingGroup (Fin n)) v =
      MulAction.stabilizer (alternatingGroup (Fin n)) w) :
    v = w := by
  classical
  by_contra hvw
  have hcard : (({v, w} : Finset (Fin n))ᶜ).card ≥ 2 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hvw]
    omega
  obtain ⟨u, hu, z, hz, huz⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (({v, w} : Finset (Fin n))ᶜ).card)
  have huv : u ≠ v := fun h => (Finset.mem_compl.mp hu) (by simp [h])
  have huw : u ≠ w := fun h => (Finset.mem_compl.mp hu) (by simp [h])
  have hzv : z ≠ v := fun h => (Finset.mem_compl.mp hz) (by simp [h])
  have hzw : z ≠ w := fun h => (Finset.mem_compl.mp hz) (by simp [h])
  let c : Perm (Fin n) := Equiv.swap w u * Equiv.swap w z
  have hcA : c ∈ alternatingGroup (Fin n) :=
    (isThreeCycle_swap_mul_swap_same huw.symm hzw.symm huz).mem_alternatingGroup
  have hcv : (⟨c, hcA⟩ : alternatingGroup (Fin n)) ∈
      MulAction.stabilizer (alternatingGroup (Fin n)) v := by
    change c v = v
    simp [c, Equiv.swap_apply_of_ne_of_ne hvw huv.symm, Equiv.swap_apply_of_ne_of_ne hvw hzv.symm]
  rw [heq] at hcv
  have hcw : c w = w := hcv
  have hcw' : c w = z := by
    simp [c, Equiv.swap_apply_of_ne_of_ne hzw huz.symm]
  exact hzw (hcw'.symm.trans hcw)

end ImprimitiveAndIntransitive

/-! ## Section 4: Direct `n ≥ 9` Small-Index Classification of `A_n` & Pashkovich `Lemma 4` -/

section SmallIndexClassification

/-- **Direct small-index classification of `A_n` (`n ≥ 9`, zero external black boxes).**
Every subgroup `H ≤ alternatingGroup (Fin n)` with `H.index < n.choose 2` is either the whole
alternating group `⊤` or the point stabilizer of a unique element `v : Fin n`. -/
theorem small_index_alternating_eq_top_or_stabilizer {n : ℕ} (hn : 9 ≤ n)
    (H : Subgroup (alternatingGroup (Fin n))) (hlt : H.index < n.choose 2) :
    H = ⊤ ∨ ∃! v : Fin n, H = MulAction.stabilizer (alternatingGroup (Fin n)) v := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  by_cases htrans : IsPretransitive H (Fin n)
  · by_cases hprim : IsPreprimitive H (Fin n)
    · left
      let G : Subgroup (Perm (Fin n)) := H.map (alternatingGroup (Fin n)).subtype
      have hG_prim : IsPreprimitive G (Fin n) := by
        let φ : H →* G :=
          { toFun := fun g => ⟨(g.val : Perm (Fin n)), ⟨g.val, g.prop, rfl⟩⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
        let f : Fin n →ₑ[φ] Fin n := ⟨id, fun _ _ => rfl⟩
        exact IsPreprimitive.of_surjective (f := f) Function.surjective_id
      have hG_idx : G.index = 2 * H.index := by
        rw [Subgroup.index_map_subtype, alternatingGroup.index_eq_two, mul_comm]
      have hG_lt : G.index < ((n + 1) / 2).factorial := by
        have hc2 : 2 * n.choose 2 = n * (n - 1) := two_mul_choose_two n
        have hboch := bochert_factorial_ge_mul_pred hn
        omega
      have hAlt_le : alternatingGroup (Fin n) ≤ G := by
        by_contra hno
        have := bochert_index_lower_bound G hG_prim hno
        omega
      rw [eq_top_iff]
      intro g _
      have hgG : (g : Perm (Fin n)) ∈ G := hAlt_le g.prop
      rcases hgG with ⟨h, hhH, hh_eq⟩
      have : h = g := Subtype.ext hh_eq
      rwa [← this]
    · exfalso
      have hge := imprimitive_alternating_index_ge_choose_two (by omega) H hprim
      omega
  · right
    have hex_orb : ∃ x : Fin n, (orbit H x) ≠ Set.univ := by
      by_contra hall
      push Not at hall
      apply htrans
      exact ⟨fun x y => by
        have hy : y ∈ orbit H x := by rw [hall x]; trivial
        exact hy⟩
    obtain ⟨x, hx_ne_univ⟩ := hex_orb
    let O : Finset (Fin n) := (orbit H x).toFinset
    have hO_coe : (O : Set (Fin n)) = orbit H x := Set.coe_toFinset _
    have hO_pos : 1 ≤ O.card := by
      have : x ∈ O := by rw [Set.mem_toFinset]; exact mem_orbit_self x
      exact Finset.card_pos.mpr ⟨x, this⟩
    have hO_lt : O.card < n := by
      by_contra hge
      have hcard : O.card = Fintype.card (Fin n) :=
        le_antisymm (Finset.card_le_univ O) (by simpa using hge)
      have huniv : O = Finset.univ := Finset.eq_univ_of_card O hcard
      apply hx_ne_univ
      rw [← hO_coe, huniv, Finset.coe_univ]
    have hH_le_O : H ≤ MulAction.stabilizer (alternatingGroup (Fin n)) (O : Set (Fin n)) := by
      intro g hg
      rw [MulAction.mem_stabilizer_iff, hO_coe]
      ext y
      simp only [Set.mem_smul_set]
      constructor
      · rintro ⟨z, ⟨h, rfl⟩, rfl⟩
        refine ⟨⟨g, hg⟩ * h, ?_⟩
        change ((⟨g, hg⟩ * h) : H) • x = g • (h • x)
        rw [mul_smul]
        rfl
      · rintro ⟨h, rfl⟩
        refine ⟨(⟨g, hg⟩⁻¹ * h) • x, ⟨⟨g, hg⟩⁻¹ * h, rfl⟩, ?_⟩
        change g • ((g⁻¹ * h.val) • x) = h.val • x
        rw [smul_smul, mul_inv_cancel_left]
    have hchoose_le : n.choose O.card ≤ H.index := by
      have hdvd : (MulAction.stabilizer (alternatingGroup (Fin n)) (O : Set (Fin n))).index ∣
          H.index := Subgroup.index_dvd_of_le hH_le_O
      rw [alternating_set_stabilizer_index_eq_choose (by omega) O] at hdvd
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdvd
    have hO_one_or : O.card = 1 ∨ O.card = n - 1 := by
      by_contra hneither
      have hm2 : 2 ≤ O.card := by omega
      have hmn : O.card + 2 ≤ n := by omega
      have := choose_two_le_choose_of_two_le hm2 hmn
      omega
    have hex_fixed : ∃ v : Fin n, H ≤ MulAction.stabilizer (alternatingGroup (Fin n)) v := by
      rcases hO_one_or with h1 | hn1
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
        refine ⟨v, fun g hg => ?_⟩
        have hstab := hH_le_O hg
        rw [MulAction.mem_stabilizer_iff, hv, Finset.coe_singleton] at hstab
        have : g • v ∈ ({v} : Set (Fin n)) := by
          rw [← hstab]; exact Set.smul_mem_smul_set (Set.mem_singleton v)
        exact Set.mem_singleton_iff.mp this
      · have hcompl1 : Oᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hn1]; omega
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcompl1
        refine ⟨v, fun g hg => ?_⟩
        have hstab := hH_le_O hg
        rw [MulAction.mem_stabilizer_iff] at hstab
        have hgv_not_O : g • v ∉ (O : Set (Fin n)) := by
          intro hmem
          rw [← hstab, Set.mem_smul_set] at hmem
          obtain ⟨w, hwO, hgw⟩ := hmem
          have hvw : w = v := (MulAction.injective g) hgw
          have hv_in : v ∈ Oᶜ := by rw [hv]; exact Finset.mem_singleton_self v
          exact (Finset.mem_compl.mp hv_in) (hvw ▸ hwO)
        have hgv_in : g • v ∈ Oᶜ := Finset.mem_compl.mpr hgv_not_O
        rw [hv, Finset.mem_singleton] at hgv_in
        exact hgv_in
    obtain ⟨v, hv_le⟩ := hex_fixed
    have hlt_nn : H.index < n * (n - 1) := by
      have hc2 : n.choose 2 ≤ n * (n - 1) := by
        rw [Nat.choose_two_right]; exact Nat.div_le_self _ 2
      exact lt_of_lt_of_le hlt hc2
    have hHeq : H = MulAction.stabilizer (alternatingGroup (Fin n)) v :=
      alternating_point_stabilizer_eq_of_index_lt (by omega) v H hv_le hlt_nn
    refine ⟨v, hHeq, fun w hw => ?_⟩
    exact alternating_point_stabilizer_injective (by omega) (hw.symm.trans hHeq)

/-- **Index of a subgroup pullback along `Subgroup.subtype` is at most the original index.** -/
theorem index_comap_subtype_le {G : Type*} [Group G] [Finite G]
    (K U : Subgroup G) : (U.comap K.subtype).index ≤ U.index := by
  classical
  let _ : Fintype (K ⧸ U.comap K.subtype) := Fintype.ofFinite _
  let _ : Fintype (G ⧸ U) := Fintype.ofFinite _
  let f : K ⧸ U.comap K.subtype → G ⧸ U :=
    Quotient.lift (fun k : K => QuotientGroup.mk (k : G)) (by
      intro a b hab
      have hmem : a⁻¹ * b ∈ U.comap K.subtype := QuotientGroup.leftRel_apply.mp hab
      exact QuotientGroup.eq.mpr hmem)
  have hinj : Function.Injective f := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b h => ?_) hq
    have hmem : (a : G)⁻¹ * (b : G) ∈ U := QuotientGroup.eq.mp h
    exact QuotientGroup.eq.mpr hmem
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hinj

/-- **Pashkovich `Lemma 4` (subgroup form, `n ≥ 9`, zero black boxes).**
For every subgroup `U ≤ Equiv.Perm (Fin n)` (`n ≥ 9`) with `U.index < n.choose 2`, there exists
`v : Fin n` such that every even permutation fixing `v` belongs to `U`. Moreover, `v` is uniquely
determined unless `alternatingGroup (Fin n) ≤ U`. -/
theorem pashkovich_lemma4_subgroup {n : ℕ} (hn : 9 ≤ n)
    (U : Subgroup (Perm (Fin n))) (hlt : U.index < n.choose 2) :
    (∃ v : Fin n, ∀ π ∈ alternatingGroup (Fin n), π v = v → π ∈ U) ∧
      (¬ alternatingGroup (Fin n) ≤ U →
        ∃! v : Fin n, ∀ π ∈ alternatingGroup (Fin n), π v = v → π ∈ U) := by
  let H : Subgroup (alternatingGroup (Fin n)) := U.comap (alternatingGroup (Fin n)).subtype
  have hH_le_U : H.index ≤ U.index := index_comap_subtype_le (alternatingGroup (Fin n)) U
  have hH_lt : H.index < n.choose 2 := lt_of_le_of_lt hH_le_U hlt
  rcases small_index_alternating_eq_top_or_stabilizer hn H hH_lt with htop | ⟨v, hv, hv_uniq⟩
  · have hAlt : alternatingGroup (Fin n) ≤ U := by
      intro π hπ
      have : (⟨π, hπ⟩ : alternatingGroup (Fin n)) ∈ H := htop ▸ Subgroup.mem_top _
      exact this
    exact ⟨⟨⟨0, by omega⟩, fun π hπ _ => hAlt hπ⟩, fun hno => absurd hAlt hno⟩
  · have hv_mem : ∀ π ∈ alternatingGroup (Fin n), π v = v → π ∈ U := by
      intro π hπ hfix
      have : (⟨π, hπ⟩ : alternatingGroup (Fin n)) ∈ H := by
        rw [hv]; exact hfix
      exact this
    refine ⟨⟨v, hv_mem⟩, fun hno => ⟨v, hv_mem, fun w hw => ?_⟩⟩
    have hSw_le : MulAction.stabilizer (alternatingGroup (Fin n)) w ≤ H := fun ⟨π, hπ⟩ hfix =>
      hw π hπ hfix
    have hSw_idx : (MulAction.stabilizer (alternatingGroup (Fin n)) w).index = n :=
      alternating_point_stabilizer_index (by omega) w
    have hH_idx_eq : H.index = n := by rw [hv]; exact alternating_point_stabilizer_index (by omega) v
    have hH_eq_Sw : H = MulAction.stabilizer (alternatingGroup (Fin n)) w := by
      have hcard_le : Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) w) = Nat.card H := by
        have h1 := Subgroup.index_mul_card (MulAction.stabilizer (alternatingGroup (Fin n)) w)
        have h2 := Subgroup.index_mul_card H
        rw [hSw_idx] at h1
        rw [hH_idx_eq] at h2
        have hn_pos : 0 < n := by omega
        exact Nat.eq_of_mul_eq_mul_left hn_pos (h1.trans h2.symm)
      exact (Subgroup.eq_of_le_of_card_ge hSw_le hcard_le.ge).symm
    exact hv_uniq w hH_eq_Sw

/-- **Pashkovich `Lemma 4` (`2 * d < n * (n - 1)` form).** If `U.index ≤ d` and
`2 * d < n * (n - 1)` with `n ≥ 9`, then `U` contains the `A_n`-stabilizer of some `v : Fin n`,
uniquely determined unless `alternatingGroup (Fin n) ≤ U`. -/
theorem pashkovich_lemma4_two_mul_lt {n d : ℕ} (hn : 9 ≤ n) (hd : 2 * d < n * (n - 1))
    (U : Subgroup (Perm (Fin n))) (hU : U.index ≤ d) :
    (∃ v : Fin n, ∀ π ∈ alternatingGroup (Fin n), π v = v → π ∈ U) ∧
      (¬ alternatingGroup (Fin n) ≤ U →
        ∃! v : Fin n, ∀ π ∈ alternatingGroup (Fin n), π v = v → π ∈ U) := by
  have hlt : U.index < n.choose 2 := by
    have hc2 : 2 * n.choose 2 = n * (n - 1) := two_mul_choose_two n
    omega
  exact pashkovich_lemma4_subgroup hn U hlt

end SmallIndexClassification

/-! ## Section 5: Sharpness Counterexamples at `n = 7` and `n = 8` (`[Pashkovich14-E5]`) -/

section SharpnessWitnesses

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- **3-dimensional binary vector space `𝔽₂³`.** -/
abbrev Vec3 := Fin 3 → ZMod 2

/-- **Nonzero vectors of `𝔽₂³` (cardinality `7`, underlying `PSL(2, 7) ≅ GL(3, 2)`).** -/
abbrev NonzeroVec3 := {v : Vec3 // v ≠ 0}

/-- **Explicit bijection `Vec3 ≃ Fin 8` via binary expansion.** -/
def vec3EquivFin8 : Vec3 ≃ Fin 8 where
  toFun v := ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val, by
    have h0 := (v 0).val_lt; have h1 := (v 1).val_lt; have h2 := (v 2).val_lt; omega⟩
  invFun k i := match i with
    | ⟨0, _⟩ => ((k.val % 2 : ℕ) : ZMod 2)
    | ⟨1, _⟩ => (((k.val / 2) % 2 : ℕ) : ZMod 2)
    | ⟨2, _⟩ => ((k.val / 4 : ℕ) : ZMod 2)
  left_inv v := by
    ext i
    have h0 := (v 0).val_lt; have h1 := (v 1).val_lt; have h2 := (v 2).val_lt
    fin_cases i
    · change ((((v 0).val + 2 * (v 1).val + 4 * (v 2).val) % 2 : ℕ) : ZMod 2) = v 0
      have : ((v 0).val + 2 * (v 1).val + 4 * (v 2).val) % 2 = (v 0).val := by omega
      rw [this, ZMod.natCast_zmod_val]
    · change (((((v 0).val + 2 * (v 1).val + 4 * (v 2).val) / 2) % 2 : ℕ) : ZMod 2) = v 1
      have : (((v 0).val + 2 * (v 1).val + 4 * (v 2).val) / 2) % 2 = (v 1).val := by omega
      rw [this, ZMod.natCast_zmod_val]
    · change ((((v 0).val + 2 * (v 1).val + 4 * (v 2).val) / 4 : ℕ) : ZMod 2) = v 2
      have : ((v 0).val + 2 * (v 1).val + 4 * (v 2).val) / 4 = (v 2).val := by omega
      rw [this, ZMod.natCast_zmod_val]
  right_inv k := by
    ext
    have hk := k.isLt
    change ((((k.val % 2 : ℕ) : ZMod 2).val) + 2 * ((((k.val / 2) % 2 : ℕ) : ZMod 2).val) +
      4 * (((k.val / 4 : ℕ) : ZMod 2).val)) = k.val
    have h0 : ((k.val % 2 : ℕ) : ZMod 2).val = k.val % 2 := by
      rw [ZMod.val_natCast]; omega
    have h1 : (((k.val / 2) % 2 : ℕ) : ZMod 2).val = (k.val / 2) % 2 := by
      rw [ZMod.val_natCast]; omega
    have h2 : ((k.val / 4 : ℕ) : ZMod 2).val = k.val / 4 := by
      rw [ZMod.val_natCast]; omega
    rw [h0, h1, h2]; omega

/-- **Explicit bijection `NonzeroVec3 ≃ Fin 7`.** Maps `v ≠ 0` to `vec3EquivFin8 v - 1`. -/
def nonzeroVec3EquivFin7 : NonzeroVec3 ≃ Fin 7 where
  toFun v := ⟨(vec3EquivFin8 v.val).val - 1, by
    have hne : (vec3EquivFin8 v.val).val ≠ 0 := by
      intro h0
      apply v.prop
      apply vec3EquivFin8.injective
      apply Fin.ext
      simpa [vec3EquivFin8] using h0
    have hlt := (vec3EquivFin8 v.val).isLt
    omega⟩
  invFun k := ⟨vec3EquivFin8.symm ⟨k.val + 1, by omega⟩, by
    intro h0
    have := congrArg vec3EquivFin8 h0
    rw [Equiv.apply_symm_apply] at this
    have hval := congrArg Fin.val this
    simp [vec3EquivFin8] at hval⟩
  left_inv v := by
    apply Subtype.ext
    have hne : (vec3EquivFin8 v.val).val ≠ 0 := by
      intro h0; apply v.prop; apply vec3EquivFin8.injective; apply Fin.ext
      simpa [vec3EquivFin8] using h0
    have heq : (⟨(vec3EquivFin8 v.val).val - 1 + 1, by
        have := (vec3EquivFin8 v.val).isLt; omega⟩ : Fin 8) = vec3EquivFin8 v.val := by
      apply Fin.ext; dsimp; omega
    simp only [heq, Equiv.symm_apply_apply]
  right_inv k := by
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    omega

/-- **The general linear group `GL(3, 𝔽₂)` as the group of invertible `3 × 3` matrices over `ZMod 2`.** -/
abbrev GL3F2 := (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ

/-- **Characteristic-2 helper: every element of `ZMod 2` is `0` or `1`.** -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨val, hlt⟩
  interval_cases val
  · left; rfl
  · right; rfl

/-- **Characteristic-2 self-cancellation `a + a = 0` in `ZMod 2`.** -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- **Action of `GL(3, 𝔽₂)` on `Vec3` as a permutation group homomorphism.** -/
noncomputable def gl3ToPermVec3 : GL3F2 →* Perm Vec3 where
  toFun A :=
    { toFun := fun v => A.val *ᵥ v
      invFun := fun v => (A⁻¹).val *ᵥ v
      left_inv := fun v => by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        have h : (A⁻¹).val * A.val = 1 := by exact_mod_cast Units.inv_mul A
        rw [h, Matrix.one_mulVec]
      right_inv := fun v => by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        have h : A.val * (A⁻¹).val = 1 := by exact_mod_cast Units.mul_inv A
        rw [h, Matrix.one_mulVec] }
  map_one' := by ext v i; simp
  map_mul' A B := by ext v i; simp [Matrix.mulVec_mulVec]

/-- **Action of `GL(3, 𝔽₂)` on `NonzeroVec3` as a permutation group homomorphism.** -/
noncomputable def gl3ToPermNonzero : GL3F2 →* Perm NonzeroVec3 where
  toFun A :=
    { toFun := fun v => ⟨A.val *ᵥ v.val, fun h0 => v.prop (by
        have h := congrArg ((A⁻¹).val *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h
        have h1 : (A⁻¹).val * A.val = 1 := by exact_mod_cast Units.inv_mul A
        rwa [h1, Matrix.one_mulVec] at h)⟩
      invFun := fun v => ⟨(A⁻¹).val *ᵥ v.val, fun h0 => v.prop (by
        have h := congrArg (A.val *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h
        have h1 : A.val * (A⁻¹).val = 1 := by exact_mod_cast Units.mul_inv A
        rwa [h1, Matrix.one_mulVec] at h)⟩
      left_inv := fun v => Subtype.ext (by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        have h1 : (A⁻¹).val * A.val = 1 := by exact_mod_cast Units.inv_mul A
        rw [h1, Matrix.one_mulVec])
      right_inv := fun v => Subtype.ext (by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        have h1 : A.val * (A⁻¹).val = 1 := by exact_mod_cast Units.mul_inv A
        rw [h1, Matrix.one_mulVec]) }
  map_one' := by ext v i; simp
  map_mul' A B := by ext v i; simp [Matrix.mulVec_mulVec]

/-- **Faithfulness of `GL(3, 𝔽₂)` acting on `NonzeroVec3`.** -/
theorem gl3ToPermNonzero_injective : Function.Injective gl3ToPermNonzero := by
  intro A B heq
  apply Units.ext
  ext i j
  let ej : Vec3 := Pi.single j 1
  have hej : ej ≠ 0 := by
    intro h0
    have := congrFun h0 j
    simp [ej] at this
  have happ := congrArg (fun p : Perm NonzeroVec3 => (p ⟨ej, hej⟩).val i) heq
  simpa [gl3ToPermNonzero, ej, Matrix.mulVec_single] using happ

/-- **Transvection permutations on `Vec3` are even.** Adding coordinate `j` to coordinate `i`
(`i ≠ j`) fixes the 4 vectors with `v j = 0` and swaps 2 disjoint pairs with `v j = 1`. -/
theorem sign_transvection_vec3 (t : Matrix.TransvectionStruct (Fin 3) (ZMod 2)) :
    let u : GL3F2 := Matrix.nonsingInvUnit t.toMatrix (by simp)
    Perm.sign (gl3ToPermVec3 u) = 1 := by
  intro u
  rcases zmod2_eq_zero_or_one t.c with hc0 | hc1
  · have hu1 : u = 1 := by
      apply Units.ext
      change t.toMatrix = 1
      simp [Matrix.TransvectionStruct.toMatrix, hc0]
    rw [hu1, map_one, map_one]
  · have hk_ex : ∃ k : Fin 3, k ≠ t.i ∧ k ≠ t.j := by
      rcases t with ⟨i, j, hij, c⟩
      fin_cases i <;> fin_cases j <;> simp_all <;> decide
    obtain ⟨k, hki, hkj⟩ := hk_ex
    let v1 : Vec3 := Pi.single t.j 1
    let v2 : Vec3 := Pi.single t.j 1 + Pi.single t.i 1
    let v3 : Vec3 := Pi.single t.j 1 + Pi.single k 1
    let v4 : Vec3 := Pi.single t.j 1 + Pi.single k 1 + Pi.single t.i 1
    have hact : ∀ x : Vec3, (gl3ToPermVec3 u) x =
        fun r => if r = t.i then x t.i + x t.j else x r := by
      intro x
      ext r
      change (t.toMatrix *ᵥ x) r = _
      rw [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, hc1,
        Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
      by_cases hri : r = t.i
      · subst hri
        simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
      · simp [Matrix.mulVec, dotProduct, hri, Ne.symm hri]
    have hdisj : v1 ≠ v2 ∧ v3 ≠ v4 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
      · have := congrFun heq t.i; simp [v1, v2, t.hij] at this
      · have := congrFun heq t.i; simp [v3, v4, t.hij, hki.symm] at this
      · have := congrFun heq k; simp [v1, v3, hkj] at this
      · have := congrFun heq k; simp [v1, v4, hkj, hki] at this
      · have := congrFun heq k; simp [v2, v3, hkj, hki] at this
      · have := congrFun heq k; simp [v2, v4, hkj, hki] at this
    have hexh : ∀ r : Fin 3, r = t.i ∨ r = t.j ∨ r = k := by
      intro r
      rcases t with ⟨i, j, hij, c⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;>
        first | exact absurd rfl hij | simp_all
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hperm : gl3ToPermVec3 u = Equiv.swap v1 v2 * Equiv.swap v3 v4 := by
      ext x m
      rw [hact x]
      have hswap_eval :
          (Equiv.swap v1 v2 * Equiv.swap v3 v4) x =
            fun r => if r = t.i then x t.i + x t.j else x r := by
        rcases zmod2_eq_zero_or_one (x t.j) with hxj0 | hxj1
        · have hx_ne : x ≠ v1 ∧ x ≠ v2 ∧ x ≠ v3 ∧ x ≠ v4 := by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
              (have := congrFun heq t.j;
               simp [v1, v2, v3, v4, hxj0, t.hij.symm, hkj.symm] at this)
          rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx_ne.2.2.1 hx_ne.2.2.2,
            Equiv.swap_apply_of_ne_of_ne hx_ne.1 hx_ne.2.1]
          ext r; by_cases hri : r = t.i
          · subst hri; simp [hxj0]
          · simp [hri]
        · rcases zmod2_eq_zero_or_one (x k) with hxk0 | hxk1
          · rcases zmod2_eq_zero_or_one (x t.i) with hxi0 | hxi1
            · have hx1 : x = v1 := by
                ext r; rcases hexh r with rfl | rfl | rfl <;>
                  simp [v1, hxi0, hxj1, hxk0, t.hij, hkj]
              rw [hx1, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hdisj.2.2.1 hdisj.2.2.2.1,
                Equiv.swap_apply_left]
              ext r; rcases hexh r with rfl | rfl | rfl <;>
                simp [v1, v2, t.hij, t.hij.symm, hkj, hki]
            · have hx2 : x = v2 := by
                ext r; rcases hexh r with rfl | rfl | rfl <;>
                  simp [v2, hxi1, hxj1, hxk0, t.hij, t.hij.symm, hkj, hki]
              rw [hx2, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hdisj.2.2.2.2.1 hdisj.2.2.2.2.2,
                Equiv.swap_apply_right]
              ext r; rcases hexh r with rfl | rfl | rfl <;>
                simp [v1, v2, t.hij, t.hij.symm, hkj, hki, h11]
          · rcases zmod2_eq_zero_or_one (x t.i) with hxi0 | hxi1
            · have hx3 : x = v3 := by
                ext r; rcases hexh r with rfl | rfl | rfl <;>
                  simp [v3, hxi0, hxj1, hxk1, t.hij, hkj, hki]
              rw [hx3, Perm.mul_apply, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hdisj.2.2.2.1.symm hdisj.2.2.2.2.2.symm]
              ext r; rcases hexh r with rfl | rfl | rfl <;>
                simp [v3, v4, t.hij, t.hij.symm, hkj, hki]
            · have hx4 : x = v4 := by
                ext r; rcases hexh r with rfl | rfl | rfl <;>
                  simp [v4, hxi1, hxj1, hxk1, t.hij, t.hij.symm, hkj, hki]
              rw [hx4, Perm.mul_apply, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hdisj.2.2.1.symm hdisj.2.2.2.2.1.symm]
              ext r; rcases hexh r with rfl | rfl | rfl <;>
                simp [v3, v4, t.hij, t.hij.symm, hkj, hki, h11]
      rw [hswap_eval]
    rw [hperm, map_mul, Perm.sign_swap hdisj.1, Perm.sign_swap hdisj.2.1]
    decide

/-- **Every `A ∈ GL(3, 𝔽₂)` acts as an even permutation on `Vec3` (`sign = 1`).**
Proved cleanly via `Matrix.diagonal_transvection_induction_of_det_ne_zero`. -/
theorem gl3ToPermVec3_sign_eq_one (A : GL3F2) : Perm.sign (gl3ToPermVec3 A) = 1 := by
  have hdet : A.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit |>.ne_zero
  let P : Matrix (Fin 3) (Fin 3) (ZMod 2) → Prop := fun M =>
    ∀ (h : IsUnit M), Perm.sign (gl3ToPermVec3 h.unit) = 1
  have hP : P A.val := by
    apply Matrix.diagonal_transvection_induction_of_det_ne_zero P A.val hdet
    · intro D hD hu
      have hD1 : Matrix.diagonal D = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          have hDi : D i ≠ 0 := by
            intro h0; apply hD
            rw [Matrix.det_diagonal]
            exact Finset.prod_eq_zero (Finset.mem_univ i) h0
          rcases zmod2_eq_zero_or_one (D i) with h | h
          · exact absurd h hDi
          · simp [h]
        · simp [hij]
      have hu1 : hu.unit = 1 := Units.ext (by simpa using hD1)
      rw [hu1, map_one, map_one]
    · intro t hu
      have heq : hu.unit = Matrix.nonsingInvUnit t.toMatrix (by simp) := Units.ext rfl
      rw [heq]
      exact sign_transvection_vec3 t
    · intro M₁ M₂ h1 h2 hP1 hP2 hu
      have hu1 : IsUnit M₁ := (Matrix.isUnit_iff_isUnit_det M₁).mpr (isUnit_iff_ne_zero.mpr h1)
      have hu2 : IsUnit M₂ := (Matrix.isUnit_iff_isUnit_det M₂).mpr (isUnit_iff_ne_zero.mpr h2)
      have hmul : hu.unit = hu1.unit * hu2.unit := Units.ext rfl
      rw [hmul, map_mul, map_mul, hP1 hu1, hP2 hu2, mul_one]
  have hu : IsUnit A.val := A.isUnit
  have heq : A = hu.unit := Units.ext rfl
  rw [heq]
  exact hP hu

/-- **Every `A ∈ GL(3, 𝔽₂)` acts as an even permutation on `NonzeroVec3` (`sign = 1`).** -/
theorem gl3ToPermNonzero_sign_eq_one (A : GL3F2) : Perm.sign (gl3ToPermNonzero A) = 1 := by
  have hof : Perm.ofSubtype (gl3ToPermNonzero A) = gl3ToPermVec3 A := by
    refine Equiv.ext fun v => ?_
    by_cases hv : v = 0
    · subst hv
      rw [Perm.ofSubtype_apply_of_not_mem _ (by simp)]
      change (0 : Vec3) = A.val *ᵥ 0
      simp
    · exact Perm.ofSubtype_apply_of_mem (gl3ToPermNonzero A) hv
  rw [← Perm.sign_ofSubtype (gl3ToPermNonzero A), hof]
  exact gl3ToPermVec3_sign_eq_one A

/-- **Translation permutation `v ↦ v + b` on `𝔽₂³`.** -/
def translationPermVec3 (b : Vec3) : Perm Vec3 where
  toFun v := v + b
  invFun v := v + b
  left_inv v := by
    ext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
  right_inv v := by
    ext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]

/-- **Every translation on `𝔽₂³` has sign `1`.** -/
theorem translationPermVec3_sign_eq_one (b : Vec3) : Perm.sign (translationPermVec3 b) = 1 := by
  have hconj : Perm.sign (translationPermVec3 b) =
      Perm.sign (vec3EquivFin8.permCongr (translationPermVec3 b)) :=
    (Perm.sign_permCongr vec3EquivFin8 (translationPermVec3 b)).symm
  rw [hconj]
  have hb : b = vec3EquivFin8.symm (vec3EquivFin8 b) := (vec3EquivFin8.symm_apply_apply b).symm
  generalize hk : vec3EquivFin8 b = k
  rw [hk] at hb
  rw [hb]
  fin_cases k <;> decide

/-- **Order of `GL(3, 𝔽₂)` equals `168`.** Computed by verifying `7 * 6 * 4 = 168` linearly
independent row triples over `ZMod 2`. -/
theorem card_gl3f2 : Fintype.card GL3F2 = 168 := by
  classical
  have heq : Fintype.card GL3F2 =
      Fintype.card {M : Matrix (Fin 3) (Fin 3) (ZMod 2) // M.det ≠ 0} := by
    refine Fintype.card_congr
      { toFun := fun A => ⟨A.val, (Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit |>.ne_zero⟩
        invFun := fun M =>
          Matrix.nonsingInvUnit M.val (isUnit_iff_ne_zero.mpr M.prop)
        left_inv := fun A => Units.ext rfl
        right_inv := fun M => Subtype.ext rfl }
  rw [heq]
  have hadd_eq : ∀ u w : Vec3, u = w ↔ u + w = 0 := by
    intro u w
    constructor
    · rintro rfl; ext j; exact zmod2_add_self (u j)
    · intro h; ext j
      have hj : u j + w j = 0 := congrFun h j
      rcases zmod2_eq_zero_or_one (u j) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (w j) with h2 | h2 <;> simp_all
  let validTriples : Finset (Vec3 × Vec3 × Vec3) :=
    Finset.univ.filter fun t =>
      t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.1 ≠ t.1 ∧
      t.2.2 ≠ 0 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1 ∧ t.2.2 ≠ t.1 + t.2.1
  have hdet_iff : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 2),
      M.det ≠ 0 ↔ (M 0, M 1, M 2) ∈ validTriples := by
    intro M
    simp only [validTriples, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hdet
      have hlin : ∀ c0 c1 c2 : ZMod 2,
          c0 • M 0 + c1 • M 1 + c2 • M 2 = 0 → c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
        intro c0 c1 c2 hc
        let v : Fin 3 → ZMod 2 := ![c0, c1, c2]
        have hv : v ᵥ* M = 0 := by
          ext j
          have := congrFun hc j
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, v, add_assoc] using this
        have hv0 : v = 0 := by
          have h := congrArg (· ᵥ* M⁻¹) hv
          rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
            Matrix.vecMul_one, Matrix.zero_vecMul] at h
          exact h
        exact ⟨congrFun hv0 0, congrFun hv0 1, congrFun hv0 2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h0; have := hlin 1 0 0 (by simp [h0]); exact one_ne_zero this.1
      · intro h0; have := hlin 0 1 0 (by simp [h0]); exact one_ne_zero this.2.1
      · intro h0; have := hlin 1 1 0 (by simp [(hadd_eq _ _).mp h0.symm]); exact one_ne_zero this.1
      · intro h0; have := hlin 0 0 1 (by simp [h0]); exact one_ne_zero this.2.2
      · intro h0; have := hlin 1 0 1 (by simp [(hadd_eq _ _).mp h0.symm]); exact one_ne_zero this.1
      · intro h0; have := hlin 0 1 1 (by simp [(hadd_eq _ _).mp h0.symm]); exact one_ne_zero this.2.1
      · intro h0
        have := hlin 1 1 1 (by simp [(hadd_eq (M 0 + M 1) (M 2)).mp h0.symm])
        exact one_ne_zero this.1
    · rintro ⟨h0, h1, h10, h2, h20, h21, h201⟩
      have hlin : LinearIndependent (ZMod 2) (fun i : Fin 3 => M i) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hg' : g 0 • M 0 + g 1 • M 1 + g 2 • M 2 = 0 := by
          simpa [Fin.sum_univ_three, add_assoc] using hg
        rcases zmod2_eq_zero_or_one (g 0) with h0' | h0' <;>
          rcases zmod2_eq_zero_or_one (g 1) with h1' | h1' <;>
          rcases zmod2_eq_zero_or_one (g 2) with h2' | h2'
        · intro i; fin_cases i <;> assumption
        · simp [h0', h1', h2'] at hg'; exact absurd hg' h2
        · simp [h0', h1', h2'] at hg'; exact absurd hg' h1
        · simp [h0', h1', h2'] at hg'; exact absurd ((hadd_eq _ _).mpr hg').symm h21
        · simp [h0', h1', h2'] at hg'; exact absurd hg' h0
        · simp [h0', h1', h2'] at hg'; exact absurd ((hadd_eq _ _).mpr hg').symm h20
        · simp [h0', h1', h2'] at hg'; exact absurd ((hadd_eq _ _).mpr hg').symm h10
        · simp [h0', h1', h2'] at hg'; exact absurd ((hadd_eq (M 0 + M 1) (M 2)).mpr hg').symm h201
      have hu : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp hlin
      exact ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero
  have hbij : Fintype.card {M : Matrix (Fin 3) (Fin 3) (ZMod 2) // M.det ≠ 0} =
      validTriples.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun M => ⟨(M.val 0, M.val 1, M.val 2), (hdet_iff M.val).mp M.prop⟩
        invFun := fun t => ⟨Matrix.of ![t.val.1, t.val.2.1, t.val.2.2],
          (hdet_iff _).mpr t.prop⟩
        left_inv := fun M => Subtype.ext (by ext i j; fin_cases i <;> rfl)
        right_inv := fun t => Subtype.ext rfl }
  rw [hbij]
  have hVcard : (Finset.univ : Finset Vec3).card = 8 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have hcount : validTriples.card =
      ∑ v0 ∈ (Finset.univ : Finset Vec3).erase 0,
        ∑ v1 ∈ ((Finset.univ : Finset Vec3).erase 0).erase v0,
          ((((((Finset.univ : Finset Vec3).erase 0).erase v0).erase v1).erase (v0 + v1)).card) := by
    have hstep : validTriples =
        (((Finset.univ : Finset Vec3).erase 0).biUnion fun v0 =>
          (((Finset.univ : Finset Vec3).erase 0).erase v0).biUnion fun v1 =>
            (((((Finset.univ : Finset Vec3).erase 0).erase v0).erase v1).erase (v0 + v1)).image
              fun v2 => (v0, v1, v2)) := by
      ext ⟨v0, v1, v2⟩
      simp only [validTriples, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_erase, Finset.mem_image, Prod.mk.injEq, ne_eq]
      constructor
      · rintro ⟨h0, h1, h10, h2, h20, h21, h201⟩
        exact ⟨v0, ⟨h0, trivial⟩, v1, ⟨h10, h1, trivial⟩, v2, ⟨h201, h21, h20, h2, trivial⟩,
          rfl, rfl, rfl⟩
      · rintro ⟨_, ⟨h0, _⟩, _, ⟨h10, h1, _⟩, _, ⟨h201, h21, h20, h2, _⟩, rfl, rfl, rfl⟩
        exact ⟨h0, h1, h10, h2, h20, h21, h201⟩
    rw [hstep, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v0 _ => ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v1 _ => ?_
        exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩
        rcases hp2 with ⟨_, _, heq⟩
        exact hxy (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_biUnion, Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨_, _, _, _, rfl⟩
      rcases hp2 with ⟨_, _, _, _, heq⟩
      exact hxy (Prod.mk.inj heq).1.symm
  rw [hcount]
  have hinner : ∀ v0 ∈ (Finset.univ : Finset Vec3).erase 0,
      ∀ v1 ∈ ((Finset.univ : Finset Vec3).erase 0).erase v0,
        ((((((Finset.univ : Finset Vec3).erase 0).erase v0).erase v1).erase (v0 + v1)).card) = 4 := by
    intro v0 hv0 v1 hv1
    have h0ne : v0 ≠ 0 := (Finset.mem_erase.mp hv0).1
    have h10 : v1 ≠ v0 := (Finset.mem_erase.mp hv1).1
    have h1ne : v1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv1).2).1
    have hsum_ne0 : v0 + v1 ≠ 0 := fun h => h10 ((hadd_eq v0 v1).mpr h).symm
    have hsum_ne_v0 : v0 + v1 ≠ v0 := by intro h; apply h1ne; simpa using h
    have hsum_ne_v1 : v0 + v1 ≠ v1 := by intro h; apply h0ne; simpa using h
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
      Finset.card_erase_of_mem, hVcard]
    · exact Finset.mem_univ 0
    · exact Finset.mem_erase.mpr ⟨h0ne, Finset.mem_univ v0⟩
    · exact Finset.mem_erase.mpr ⟨h10, Finset.mem_erase.mpr ⟨h1ne, Finset.mem_univ v1⟩⟩
    · exact Finset.mem_erase.mpr ⟨hsum_ne_v1, Finset.mem_erase.mpr ⟨hsum_ne_v0,
        Finset.mem_erase.mpr ⟨hsum_ne0, Finset.mem_univ _⟩⟩⟩
  have hmid : ∀ v0 ∈ (Finset.univ : Finset Vec3).erase 0,
      ∑ v1 ∈ ((Finset.univ : Finset Vec3).erase 0).erase v0,
        ((((((Finset.univ : Finset Vec3).erase 0).erase v0).erase v1).erase (v0 + v1)).card) = 24 := by
    intro v0 hv0
    rw [Finset.sum_congr rfl (hinner v0 hv0), Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hv0, Finset.card_erase_of_mem (Finset.mem_univ 0), hVcard]
  rw [Finset.sum_congr rfl hmid, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ 0), hVcard]

/-- **2-transitivity of `GL(3, 𝔽₂)` on `NonzeroVec3`.** For any distinct nonzero `u₁, u₂` and
distinct nonzero `w₁, w₂` in `𝔽₂³`, there exists `A ∈ GL(3, 𝔽₂)` with `A u₁ = w₁` and `A u₂ = w₂`. -/
theorem gl3_exists_map_pair {u₁ u₂ w₁ w₂ : NonzeroVec3} (hu : u₁ ≠ u₂) (hw : w₁ ≠ w₂) :
    ∃ A : GL3F2, gl3ToPermNonzero A u₁ = w₁ ∧ gl3ToPermNonzero A u₂ = w₂ := by
  have hadd_eq : ∀ x y : Vec3, x + y = 0 → x = y := by
    intro x y h; ext j
    have hj : x j + y j = 0 := congrFun h j
    rcases zmod2_eq_zero_or_one (x j) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (y j) with h2 | h2 <;> simp_all
  have hlin_ext : ∀ a b : NonzeroVec3, a ≠ b →
      ∃ M : GL3F2, M.val *ᵥ (Pi.single 0 1) = a.val ∧ M.val *ᵥ (Pi.single 1 1) = b.val := by
    intro a b hab
    have ha0 : a.val ≠ 0 := a.prop
    have hb0 : b.val ≠ 0 := b.prop
    have hba : b.val ≠ a.val := fun h => hab (Subtype.ext h.symm)
    have hsub_card :
        ((((Finset.univ : Finset Vec3).erase 0).erase a.val).erase b.val).erase (a.val + b.val)
          |>.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hcard : (Finset.univ : Finset Vec3).card ≤ 4 := by
        have hsub : (Finset.univ : Finset Vec3) ⊆ {0, a.val, b.val, a.val + b.val} := by
          intro x _
          by_contra hx
          have hmem : x ∈ ((((Finset.univ : Finset Vec3).erase 0).erase a.val).erase b.val).erase
              (a.val + b.val) := by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            exact ⟨hx.2.2.2, hx.2.2.1, hx.2.1, hx.1⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty x hmem
        exact le_trans (Finset.card_le_card hsub) (by
          exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (Finset.card_insert_le _ _) (by simp))))))
      have h8 : (Finset.univ : Finset Vec3).card = 8 := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
        norm_num
      omega
    obtain ⟨c, hc⟩ := hsub_card
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
    obtain ⟨hc_sum, hc_b, hc_a, hc_0⟩ := hc
    let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := (Matrix.of ![a.val, b.val, c])ᵀ
    have hM_lin : LinearIndependent (ZMod 2) (fun j : Fin 3 => Mᵀ j) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : g 0 • a.val + g 1 • b.val + g 2 • c = 0 := by
        have h0 : Mᵀ 0 = a.val := by ext j; rfl
        have h1 : Mᵀ 1 = b.val := by ext j; rfl
        have h2 : Mᵀ 2 = c := by ext j; rfl
        rw [Fin.sum_univ_three, h0, h1, h2] at hg
        exact hg
      rcases zmod2_eq_zero_or_one (g 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (g 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (g 2) with h2 | h2
      · intro i; fin_cases i <;> assumption
      · simp [h0, h1, h2] at hg'; exact absurd hg' hc_0
      · simp [h0, h1, h2] at hg'; exact absurd hg' hb0
      · simp [h0, h1, h2] at hg'; exact absurd (hadd_eq _ _ hg').symm hc_b
      · simp [h0, h1, h2] at hg'; exact absurd hg' ha0
      · simp [h0, h1, h2] at hg'; exact absurd (hadd_eq _ _ hg').symm hc_a
      · simp [h0, h1, h2] at hg'; exact absurd (hadd_eq _ _ hg').symm hba
      · simp [h0, h1, h2] at hg'; exact absurd (hadd_eq (a.val + b.val) c hg').symm hc_sum
    have hM_unit : IsUnit M := by
      have hT : IsUnit Mᵀ := Matrix.linearIndependent_rows_iff_isUnit.mp hM_lin
      rw [Matrix.isUnit_iff_isUnit_det] at hT ⊢
      rwa [Matrix.det_transpose] at hT
    refine ⟨hM_unit.unit, ?_, ?_⟩
    · ext i; simp [M, Matrix.mulVec_single]
    · ext i; simp [M, Matrix.mulVec_single]
  obtain ⟨M₁, hM10, hM11⟩ := hlin_ext u₁ u₂ hu
  obtain ⟨M₂, hM20, hM21⟩ := hlin_ext w₁ w₂ hw
  refine ⟨M₂ * M₁⁻¹, ?_, ?_⟩
  · apply Subtype.ext
    change (M₂ * M₁⁻¹).val *ᵥ u₁.val = w₁.val
    have h1 : (M₁⁻¹).val * M₁.val = 1 := by exact_mod_cast Units.inv_mul M₁
    rw [Units.val_mul, ← hM10, Matrix.mulVec_mulVec, mul_assoc, h1, mul_one, hM20]
  · apply Subtype.ext
    change (M₂ * M₁⁻¹).val *ᵥ u₂.val = w₂.val
    have h1 : (M₁⁻¹).val * M₁.val = 1 := by exact_mod_cast Units.inv_mul M₁
    rw [Units.val_mul, ← hM11, Matrix.mulVec_mulVec, mul_assoc, h1, mul_one, hM21]

/-- **Sharpness subgroup homomorphism `PSL(2, 7) ≅ GL(3, 𝔽₂) →* alternatingGroup (Fin 7)`
(`[Pashkovich14-E5]`).** Realizes `GL(3, 𝔽₂)` on `Fin 7` via `nonzeroVec3EquivFin7`. -/
noncomputable def psl27Hom : GL3F2 →* alternatingGroup (Fin 7) where
  toFun A :=
    let σ : Perm (Fin 7) := nonzeroVec3EquivFin7.permCongr (gl3ToPermNonzero A)
    ⟨σ, by
      rw [Perm.mem_alternatingGroup]
      rw [Perm.sign_permCongr]
      exact gl3ToPermNonzero_sign_eq_one A⟩
  map_one' := by
    apply Subtype.ext; ext x; simp [map_one]
  map_mul' A B := by
    apply Subtype.ext; ext x; simp [map_mul]

/-- **The primitive index-`15` subgroup `PSL(2, 7) ≤ A_7`.** -/
noncomputable def psl27Subgroup : Subgroup (alternatingGroup (Fin 7)) :=
  psl27Hom.range

/-- **`psl27Hom` is injective.** -/
theorem psl27Hom_injective : Function.Injective psl27Hom := by
  intro A B heq
  apply gl3ToPermNonzero_injective
  refine Equiv.ext fun v => ?_
  have h := congrFun (congrArg (fun g : alternatingGroup (Fin 7) => (g.val : Fin 7 → Fin 7)) heq)
    (nonzeroVec3EquivFin7 v)
  simp only [psl27Hom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
    Equiv.symm_apply_apply] at h
  exact nonzeroVec3EquivFin7.injective h

/-- **`|PSL(2, 7)| = 168` and `[A_7 : PSL(2, 7)] = 15 < 21 = C(7, 2)`.** -/
theorem psl27Subgroup_card_and_index :
    Nat.card psl27Subgroup = 168 ∧ psl27Subgroup.index = 15 := by
  have hcard : Nat.card psl27Subgroup = 168 := by
    have h1 : Nat.card psl27Subgroup = Nat.card GL3F2 :=
      (Nat.card_congr (Equiv.ofBijective
        (fun A => (⟨psl27Hom A, ⟨A, rfl⟩⟩ : psl27Subgroup))
        ⟨fun A B h => psl27Hom_injective (congrArg Subtype.val h),
         fun ⟨_, ⟨A, hA⟩⟩ => ⟨A, Subtype.ext hA⟩⟩)).symm
    rw [h1, Nat.card_eq_fintype_card, card_gl3f2]
  have hA7 : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
    have hlag := Subgroup.index_mul_card (alternatingGroup (Fin 7))
    rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin 7),
      Fintype.card_fin] at hlag
    have : (7 : ℕ).factorial = 5040 := by decide
    omega
  have hlag := Subgroup.index_mul_card psl27Subgroup
  rw [hcard, hA7] at hlag
  exact ⟨hcard, by omega⟩

/-- **`PSL(2, 7)` acts primitively on `Fin 7`.** Follows directly from 2-transitivity. -/
theorem psl27Subgroup_isPreprimitive : IsPreprimitive psl27Subgroup (Fin 7) := by
  have htrans : IsPretransitive psl27Subgroup (Fin 7) := by
    refine ⟨fun x y => ?_⟩
    by_cases hxy : x = y
    · exact ⟨1, by simp [hxy]⟩
    · obtain ⟨A, hAx, _⟩ := gl3_exists_map_pair
        (u₁ := nonzeroVec3EquivFin7.symm x) (u₂ := nonzeroVec3EquivFin7.symm y)
        (w₁ := nonzeroVec3EquivFin7.symm y) (w₂ := nonzeroVec3EquivFin7.symm x)
        (fun h => hxy (nonzeroVec3EquivFin7.symm.injective h))
        (fun h => hxy (nonzeroVec3EquivFin7.symm.injective h).symm)
      refine ⟨⟨psl27Hom A, ⟨A, rfl⟩⟩, ?_⟩
      change nonzeroVec3EquivFin7 (gl3ToPermNonzero A (nonzeroVec3EquivFin7.symm x)) = y
      rw [hAx, Equiv.apply_symm_apply]
  refine ⟨fun {B} hB => ?_⟩
  by_cases hsub : B.Subsingleton
  · exact Or.inl hsub
  · right
    rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨x, hx, y, hy, hxy⟩ := hsub
    ext z
    simp only [Set.mem_univ, iff_true]
    by_cases hzx : z = x
    · exact hzx ▸ hx
    · obtain ⟨A, hAx, hAy⟩ := gl3_exists_map_pair
        (u₁ := nonzeroVec3EquivFin7.symm x) (u₂ := nonzeroVec3EquivFin7.symm y)
        (w₁ := nonzeroVec3EquivFin7.symm x) (w₂ := nonzeroVec3EquivFin7.symm z)
        (fun h => hxy (nonzeroVec3EquivFin7.symm.injective h))
        (fun h => hzx (nonzeroVec3EquivFin7.symm.injective h).symm)
      let g : psl27Subgroup := ⟨psl27Hom A, ⟨A, rfl⟩⟩
      have hgx : g • x = x := by
        change nonzeroVec3EquivFin7 (gl3ToPermNonzero A (nonzeroVec3EquivFin7.symm x)) = x
        rw [hAx, Equiv.apply_symm_apply]
      have hgy : g • y = z := by
        change nonzeroVec3EquivFin7 (gl3ToPermNonzero A (nonzeroVec3EquivFin7.symm y)) = z
        rw [hAy, Equiv.apply_symm_apply]
      have hmem_inter : x ∈ (g • B) ∩ B := ⟨hgx ▸ Set.smul_mem_smul_set hx, hx⟩
      have hnot_disj : ¬ Disjoint (g • B) B :=
        Set.not_disjoint_iff.mpr ⟨x, hmem_inter.1, hmem_inter.2⟩
      have heq : g • B = B := (hB.smul_eq_or_disjoint g).resolve_right hnot_disj
      rw [← heq, ← hgy]
      exact Set.smul_mem_smul_set hy

/-- **Sharpness at `n = 7` (`[Pashkovich14-E5]`):** `PSL(2, 7) ≤ A_7` is primitive of index
`15 < 21 = C(7, 2)`, equals neither `A_7` nor any point stabilizer, and contains no point
stabilizer of `A_7`. -/
theorem psl27_refutes_lemma4_at_7 :
    ∃ H : Subgroup (alternatingGroup (Fin 7)),
      IsPreprimitive H (Fin 7) ∧
      Nat.card H = 168 ∧
      H.index = 15 ∧
      H.index < Nat.choose 7 2 ∧
      H ≠ ⊤ ∧
      ∀ v : Fin 7, ¬ (MulAction.stabilizer (alternatingGroup (Fin 7)) v ≤ H) := by
  refine ⟨psl27Subgroup, psl27Subgroup_isPreprimitive, psl27Subgroup_card_and_index.1,
    psl27Subgroup_card_and_index.2, by rw [psl27Subgroup_card_and_index.2]; decide, ?_, ?_⟩
  · intro htop
    have := psl27Subgroup_card_and_index.2
    rw [htop, Subgroup.index_top] at this
    omega
  · intro v hle
    have hidx_dvd : psl27Subgroup.index ∣ (MulAction.stabilizer (alternatingGroup (Fin 7)) v).index :=
      Subgroup.index_dvd_of_le hle
    rw [psl27Subgroup_card_and_index.2, alternating_point_stabilizer_index (by omega) v] at hidx_dvd
    exact absurd (Nat.le_of_dvd (by omega) hidx_dvd) (by omega)

/-- **Affine general linear group `AGL(3, 2)` as pairs `(A, b) : GL(3, 𝔽₂) × Vec3` acting on
`Vec3` by `v ↦ A v + b`.** -/
noncomputable def agl32ToPermVec3 (A : GL3F2) (b : Vec3) : Perm Vec3 :=
  translationPermVec3 b * gl3ToPermVec3 A

/-- **Every element of `AGL(3, 2)` acts as an even permutation on `Vec3` (`sign = 1`).** -/
theorem agl32ToPermVec3_sign_eq_one (A : GL3F2) (b : Vec3) :
    Perm.sign (agl32ToPermVec3 A b) = 1 := by
  rw [agl32ToPermVec3, map_mul, translationPermVec3_sign_eq_one, gl3ToPermVec3_sign_eq_one, mul_one]

/-- **The primitive index-`15` subgroup `AGL(3, 2) ≤ A_8` (`[Pashkovich14-E5]`).** -/
noncomputable def agl32Subgroup : Subgroup (alternatingGroup (Fin 8)) where
  carrier := {π : alternatingGroup (Fin 8) |
    ∃ (A : GL3F2) (b : Vec3),
      π.val = vec3EquivFin8.permCongr (agl32ToPermVec3 A b)}
  one_mem' := ⟨1, 0, by
    ext x; simp [agl32ToPermVec3, translationPermVec3, map_one]⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨A₁, b₁, h₁⟩ ⟨A₂, b₂, h₂⟩
    refine ⟨A₁ * A₂, A₁.val *ᵥ b₂ + b₁, ?_⟩
    refine Equiv.ext fun x => ?_
    change π₁.val (π₂.val x) = _
    rw [h₁, h₂]
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, agl32ToPermVec3, Perm.mul_apply,
      translationPermVec3, Equiv.coe_fn_mk, gl3ToPermVec3, MonoidHom.coe_mk, OneHom.coe_mk,
      Units.val_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
  inv_mem' := by
    rintro π ⟨A, b, h⟩
    refine ⟨A⁻¹, (A⁻¹).val *ᵥ b, ?_⟩
    refine Equiv.ext fun x => ?_
    apply π.val.injective
    change π.val (π.val⁻¹ x) = _
    rw [perm_apply_inv, h]
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, agl32ToPermVec3, Perm.mul_apply,
      translationPermVec3, Equiv.coe_fn_mk, gl3ToPermVec3, MonoidHom.coe_mk, OneHom.coe_mk]
    have h2 : A.val *ᵥ ((A⁻¹).val *ᵥ vec3EquivFin8.symm x + (A⁻¹).val *ᵥ b) + b =
        vec3EquivFin8.symm x := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have h1 : A.val * (A⁻¹).val = 1 := by exact_mod_cast Units.mul_inv A
      rw [h1, Matrix.one_mulVec, Matrix.one_mulVec]
      ext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
    rw [h2, Equiv.apply_symm_apply]

/-- **`|AGL(3, 2)| = 1,344` and `[A_8 : AGL(3, 2)] = 15 < 28 = C(8, 2)`.** -/
theorem agl32Subgroup_card_and_index :
    Nat.card agl32Subgroup = 1344 ∧ agl32Subgroup.index = 15 := by
  let mkAgl : GL3F2 × Vec3 → agl32Subgroup := fun p =>
    let σ : Perm (Fin 8) := vec3EquivFin8.permCongr (agl32ToPermVec3 p.1 p.2)
    ⟨⟨σ, by
      rw [Perm.mem_alternatingGroup, Perm.sign_permCongr]
      exact agl32ToPermVec3_sign_eq_one p.1 p.2⟩, ⟨p.1, p.2, rfl⟩⟩
  have hbij : Function.Bijective mkAgl := by
    constructor
    · rintro ⟨A₁, b₁⟩ ⟨A₂, b₂⟩ heq
      have hfn : ∀ v : Vec3, A₁.val *ᵥ v + b₁ = A₂.val *ᵥ v + b₂ := by
        intro v
        have h := congrFun (congrArg (fun g : agl32Subgroup => (g.val.val : Fin 8 → Fin 8)) heq)
          (vec3EquivFin8 v)
        simp only [mkAgl, Equiv.permCongr_apply, Equiv.symm_apply_apply, agl32ToPermVec3,
          Perm.mul_apply, translationPermVec3, Equiv.coe_fn_mk, gl3ToPermVec3, MonoidHom.coe_mk,
          OneHom.coe_mk] at h
        exact vec3EquivFin8.injective h
      have hb : b₁ = b₂ := by
        have h0 := hfn 0
        simpa using h0
      subst hb
      have hA : A₁ = A₂ := by
        apply gl3ToPermNonzero_injective
        refine Equiv.ext fun v => Subtype.ext (add_right_cancel (hfn v.val))
      exact Prod.ext hA rfl
    · rintro ⟨⟨σ, hσ⟩, ⟨A, b, h⟩⟩
      exact ⟨(A, b), Subtype.ext (Subtype.ext h.symm)⟩
  have hcard : Nat.card agl32Subgroup = 1344 := by
    have h1 : Nat.card agl32Subgroup = Nat.card (GL3F2 × Vec3) :=
      (Nat.card_congr (Equiv.ofBijective mkAgl hbij)).symm
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_prod, card_gl3f2, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
    norm_num
  have hA8 : Nat.card (alternatingGroup (Fin 8)) = 20160 := by
    have hlag := Subgroup.index_mul_card (alternatingGroup (Fin 8))
    rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin 8),
      Fintype.card_fin] at hlag
    have h3 : (3 : ℕ).factorial = 6 := rfl
    have h4 : (4 : ℕ).factorial = 24 := by rw [Nat.factorial_succ, h3]
    have h5 : (5 : ℕ).factorial = 120 := by rw [Nat.factorial_succ, h4]
    have h6 : (6 : ℕ).factorial = 720 := by rw [Nat.factorial_succ, h5]
    have h7 : (7 : ℕ).factorial = 5040 := by rw [Nat.factorial_succ, h6]
    have h8 : (8 : ℕ).factorial = 40320 := by rw [Nat.factorial_succ, h7]
    omega
  have hlag := Subgroup.index_mul_card agl32Subgroup
  rw [hcard, hA8] at hlag
  exact ⟨hcard, Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 1344) (hlag.trans (by norm_num))⟩

/-- **`AGL(3, 2)` acts primitively on `Fin 8`.** Follows directly from 2-transitivity. -/
theorem agl32Subgroup_isPreprimitive : IsPreprimitive agl32Subgroup (Fin 8) := by
  have htrans : IsPretransitive agl32Subgroup (Fin 8) := by
    refine ⟨fun x y => ?_⟩
    let b : Vec3 := vec3EquivFin8.symm y + vec3EquivFin8.symm x
    let σ : Perm (Fin 8) := vec3EquivFin8.permCongr (agl32ToPermVec3 1 b)
    have hσA : σ ∈ alternatingGroup (Fin 8) := by
      rw [Perm.mem_alternatingGroup, Perm.sign_permCongr]
      exact agl32ToPermVec3_sign_eq_one 1 b
    refine ⟨⟨⟨σ, hσA⟩, ⟨1, b, rfl⟩⟩, ?_⟩
    change vec3EquivFin8 ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ vec3EquivFin8.symm x + b) = y
    have hsum : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ vec3EquivFin8.symm x + b =
        vec3EquivFin8.symm y := by
      rw [Matrix.one_mulVec]
      ext i; simp only [b, Pi.add_apply]
      calc vec3EquivFin8.symm x i + (vec3EquivFin8.symm y i + vec3EquivFin8.symm x i)
          = vec3EquivFin8.symm y i + (vec3EquivFin8.symm x i + vec3EquivFin8.symm x i) := by ring
        _ = vec3EquivFin8.symm y i := by rw [zmod2_add_self, add_zero]
    rw [hsum, Equiv.apply_symm_apply]
  refine ⟨fun {B} hB => ?_⟩
  by_cases hsub : B.Subsingleton
  · exact Or.inl hsub
  · right
    rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨x, hx, y, hy, hxy⟩ := hsub
    ext z
    simp only [Set.mem_univ, iff_true]
    by_cases hzx : z = x
    · exact hzx ▸ hx
    · let vx := vec3EquivFin8.symm x
      let vy := vec3EquivFin8.symm y
      let vz := vec3EquivFin8.symm z
      have hadd_eq : ∀ u w : Vec3, u + w = 0 → u = w := by
        intro u w h; ext i
        have hi : u i + w i = 0 := congrFun h i
        rcases zmod2_eq_zero_or_one (u i) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (w i) with h2 | h2 <;> simp_all
      have hdy : vy + vx ≠ 0 := fun h0 => hxy (vec3EquivFin8.symm.injective (hadd_eq _ _ h0).symm)
      have hdz : vz + vx ≠ 0 := fun h0 => hzx (vec3EquivFin8.symm.injective (hadd_eq _ _ h0))
      have hexA : ∃ A : GL3F2, A.val *ᵥ (vy + vx) = vz + vx := by
        have hne_ex : ∀ u : NonzeroVec3, ∃ u' : NonzeroVec3, u ≠ u' := by
          intro u
          have : 1 < Fintype.card NonzeroVec3 := by
            rw [Fintype.card_congr nonzeroVec3EquivFin7, Fintype.card_fin]; omega
          have : Nontrivial NonzeroVec3 := Fintype.one_lt_card_iff_nontrivial.mp this
          obtain ⟨u', hu'⟩ := exists_ne u
          exact ⟨u', hu'.symm⟩
        obtain ⟨u', hu'⟩ := hne_ex ⟨vy + vx, hdy⟩
        obtain ⟨w', hw'⟩ := hne_ex ⟨vz + vx, hdz⟩
        obtain ⟨A, hA, _⟩ := gl3_exists_map_pair hu' hw'
        exact ⟨A, congrArg Subtype.val hA⟩
      obtain ⟨A, hA⟩ := hexA
      let b : Vec3 := vx + A.val *ᵥ vx
      let σ : Perm (Fin 8) := vec3EquivFin8.permCongr (agl32ToPermVec3 A b)
      have hσA : σ ∈ alternatingGroup (Fin 8) := by
        rw [Perm.mem_alternatingGroup, Perm.sign_permCongr]
        exact agl32ToPermVec3_sign_eq_one A b
      let g : agl32Subgroup := ⟨⟨σ, hσA⟩, ⟨A, b, rfl⟩⟩
      have hadd2 : ∀ u w : Vec3, u + (w + u) = w := by
        intro u w; ext i; simp only [Pi.add_apply]
        calc u i + (w i + u i) = w i + (u i + u i) := by ring
          _ = w i := by rw [zmod2_add_self, add_zero]
      have hgx : g • x = x := by
        change vec3EquivFin8 (A.val *ᵥ vx + (vx + A.val *ᵥ vx)) = x
        rw [hadd2, Equiv.apply_symm_apply]
      have hgy : g • y = z := by
        change vec3EquivFin8 (A.val *ᵥ vy + (vx + A.val *ᵥ vx)) = z
        have hstep : A.val *ᵥ vy + (vx + A.val *ᵥ vx) = vz := by
          have h1 : A.val *ᵥ vy + (vx + A.val *ᵥ vx) = A.val *ᵥ (vy + vx) + vx := by
            rw [Matrix.mulVec_add]; ext i; simp only [Pi.add_apply]; ring
          rw [h1, hA]
          ext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
        rw [hstep, Equiv.apply_symm_apply]
      have hmem_inter : x ∈ (g • B) ∩ B := ⟨hgx ▸ Set.smul_mem_smul_set hx, hx⟩
      have hnot_disj : ¬ Disjoint (g • B) B :=
        Set.not_disjoint_iff.mpr ⟨x, hmem_inter.1, hmem_inter.2⟩
      have heq : g • B = B := (hB.smul_eq_or_disjoint g).resolve_right hnot_disj
      rw [← heq, ← hgy]
      exact Set.smul_mem_smul_set hy

/-- **Sharpness at `n = 8` (`[Pashkovich14-E5]`):** `AGL(3, 2) ≤ A_8` is primitive of index
`15 < 28 = C(8, 2)`, equals neither `A_8` nor any point stabilizer, and contains no point
stabilizer of `A_8`. -/
theorem agl32_refutes_lemma4_at_8 :
    ∃ H : Subgroup (alternatingGroup (Fin 8)),
      IsPreprimitive H (Fin 8) ∧
      Nat.card H = 1344 ∧
      H.index = 15 ∧
      H.index < Nat.choose 8 2 ∧
      H ≠ ⊤ ∧
      ∀ v : Fin 8, ¬ (MulAction.stabilizer (alternatingGroup (Fin 8)) v ≤ H) := by
  refine ⟨agl32Subgroup, agl32Subgroup_isPreprimitive, agl32Subgroup_card_and_index.1,
    agl32Subgroup_card_and_index.2, by rw [agl32Subgroup_card_and_index.2]; decide, ?_, ?_⟩
  · intro htop
    have := agl32Subgroup_card_and_index.2
    rw [htop, Subgroup.index_top] at this
    omega
  · intro v hle
    have hidx_dvd : agl32Subgroup.index ∣ (MulAction.stabilizer (alternatingGroup (Fin 8)) v).index :=
      Subgroup.index_dvd_of_le hle
    rw [agl32Subgroup_card_and_index.2, alternating_point_stabilizer_index (by omega) v] at hidx_dvd
    exact absurd (Nat.le_of_dvd (by omega) hidx_dvd) (by omega)

end SharpnessWitnesses

end PNP.Pashkovich14SymGroupAndBochertCore
