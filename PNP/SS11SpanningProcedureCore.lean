/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.SS11IdealMatchingCore

/-!
# Saxena–Seshadhri Spanning Procedure and the `O(k³ log d)` Rank Bound (`SS11SpanningProcedureCore`)

This module formalizes the core rank-expansion and spanning procedure of Nitin Saxena and
C. Seshadhri, *"An Almost Optimal Rank Bound for Depth-3 Identities"*, *SIAM Journal on Computing*,
Vol. 40, Issue 1, pp. 200–224 (2011), `doi:10.1137/090770679` (*CCC '09*,
`doi:10.1109/ccc.2009.20`), over an arbitrary field `𝔽`.

## Proof Architecture

1. **Exact Collinear Factor Cancellation (`removeOneMatch`, `coprimeParts`, `removeSharedAux`):**
   - For any pair of gates `(T_a, T_b)`, `coprimeParts` extracts maximal collinearly coprime
     factor lists `(A, B₀)` whose `multMod W` difference matches `(T_a, T_b)` identically for every
     subspace `W`.
   - For any nonempty gate subset `M` and subspace `W`, `removeSharedAux` cancels all common
     `W`-matched factors across `M` into a common linear product `G`, leaving residual factor lists
     with no shared `W`-class across all gates of `M`.
2. **Projective Equivalence Classes and Class-Halving (`classesOutside`,
   `ss11_class_halving_of_orthogonal_matching`):**
   - Each projective equivalence class `[v]_B` outside a subspace `B` is represented directly as
     the submodule `classOf B v := B ⊔ Submodule.span 𝔽 {v}`.
   - Whenever a subspace `W` is disjoint from `B` (`W ⊓ B = ⊥`) and two coprime factor lists
     `A, B₀` already share the same `B`-classes outside `B` and have equal `multMod W` outside
     `B ⊔ W`, every surviving `(B ⊔ W)`-class has at least two distinct preimages in
     `classesOutside B A`, forcing `2 * (classesOutside (B ⊔ W) A).card ≤ (classesOutside B A).card`.
   - The pair potential `pairPot` and global potential `totalPot` combine Type-1 class-halving
     rounds and Type-2 complete-capture rounds into a single strictly decreasing `Nat` potential
     bounded initially by `k * (k - 1) / 2 * (Nat.log 2 d + 2)`.
3. **Orthogonal Form-Ideal Extraction (`InnerState`, `inner_find_progress`):**
   - Starting from `W = ⊥` and `M = Finset.univ`, the inner loop repeatedly factors out the
     common `W`-matched product `G` across `M` and extends `W` by a surviving residual factor
     outside `B ⊔ W`, maintaining `W ⊓ B = ⊥` and `finrank W + M.card ≤ k`.
   - When every surviving residual factor lies in `B ⊔ W`, minimality of `C` (via the
     forward-inductive `Q`-factorization invariant and `evalModSpan_injective_on_subalgebra`)
     forbids all exact coprime factors of `M` from already lying in `B`, forcing a pair `(a, b)`
     in `M` whose `pairPot` strictly drops under `B ⊔ W` (with `finrank W ≤ k - 2`).
4. **Outer Spanning Procedure & Rank Bounds (`ss11_rank_bound_exact`, `ss11_rank_bound_cubic`,
   `ss11_rank_bound_k3_sharp`):**
   - Strong induction on `totalPot` yields `circuitRank C ≤ (k - 2) * (k * (k - 1) / 2) *
     (Nat.log 2 d + 2) ≤ k ^ 3 * (Nat.log 2 d + 1)` over every field `𝔽`.
   - A direct specialization for `k = 3` proves the exact sharp bound
     `circuitRank C ≤ Nat.log 2 d + 2`, matching the `𝔽₂` additive-polynomial lower bound to the
     exact additive constant.
-/

set_option autoImplicit false

namespace PNP.SS11

open scoped BigOperators
open MvPolynomial

variable {𝔽 : Type*} [Field 𝔽]

/-! ## Section 1: Exact Collinear Removal, Coprime Parts, and Shared-Factor Cancellation -/

section FactorCancellation

/-- `evalModSpan ⊥` is injective on `MvPolynomial (Fin n) 𝔽`. -/
theorem evalModSpan_bot_injective {n : Nat} :
    Function.Injective (evalModSpan (𝔽 := 𝔽) (⊥ : Submodule 𝔽 (Fin n → 𝔽))) := by
  apply linAlgHom_injective
  rw [← LinearMap.ker_eq_bot, ker_quotMap]

/-- Remove the first element of `L` matched to `v` modulo `W`, if any exists. -/
noncomputable def removeOneMatch {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (v : Fin n → 𝔽) : List (Fin n → 𝔽) → List (Fin n → 𝔽)
  | [] => []
  | u :: rest =>
    letI := Classical.dec (MatchMod W u v)
    if MatchMod W u v then rest else u :: removeOneMatch W v rest

/-- Every element of `removeOneMatch W v L` belonged to `L`. -/
theorem mem_of_mem_removeOneMatch {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (v : Fin n → 𝔽) {L : List (Fin n → 𝔽)} {x : Fin n → 𝔽}
    (hx : x ∈ removeOneMatch W v L) : x ∈ L := by
  induction L with
  | nil => simp [removeOneMatch] at hx
  | cons u rest ih =>
    unfold removeOneMatch at hx
    split_ifs at hx with h
    · exact List.mem_cons_of_mem u hx
    · rcases List.mem_cons.mp hx with rfl | hr
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem u (ih hr)

/-- `removeOneMatch` never increases list length. -/
theorem length_removeOneMatch_le {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (v : Fin n → 𝔽) (L : List (Fin n → 𝔽)) :
    (removeOneMatch W v L).length ≤ L.length := by
  induction L with
  | nil => simp [removeOneMatch]
  | cons u rest ih =>
    unfold removeOneMatch
    split_ifs with h
    · exact Nat.le_succ _
    · exact Nat.succ_le_succ ih

/-- If `L` contains a factor matched to `v` modulo `W`, then `removeOneMatch W v L` leaves a
permutation of `L` with one matched factor removed. -/
theorem exists_match_perm_removeOneMatch {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (v : Fin n → 𝔽) {L : List (Fin n → 𝔽)} (h : ∃ u ∈ L, MatchMod W u v) :
    ∃ u : Fin n → 𝔽, MatchMod W u v ∧ L.Perm (u :: removeOneMatch W v L) := by
  induction L with
  | nil =>
    rcases h with ⟨_, hmem, _⟩
    cases hmem
  | cons a rest ih =>
    unfold removeOneMatch
    by_cases ha : MatchMod W a v
    · simp only [ha, ↓reduceIte]
      exact ⟨a, ha, List.Perm.refl _⟩
    · simp only [ha, ↓reduceIte]
      have hrest : ∃ u ∈ rest, MatchMod W u v := by
        rcases h with ⟨u, hu, huv⟩
        rcases List.mem_cons.mp hu with rfl | hr
        · exact absurd huv ha
        · exact ⟨u, hr, huv⟩
      obtain ⟨u, huv, hperm⟩ := ih hrest
      exact ⟨u, huv, (hperm.cons a).trans (List.Perm.swap u a _)⟩

/-- If `L` has a factor matched to `v` modulo `W`, then `evalModSpan W` splits off `linForm v` up
to a nonzero scalar factor. -/
theorem evalModSpan_removeOneMatch {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (v : Fin n → 𝔽) {L : List (Fin n → 𝔽)} (h : ∃ u ∈ L, MatchMod W u v) :
    ∃ c : 𝔽, c ≠ 0 ∧
      evalModSpan W (L.map linForm).prod =
        MvPolynomial.C c * evalModSpan W (linForm v) *
          evalModSpan W ((removeOneMatch W v L).map linForm).prod := by
  obtain ⟨u, huv, hperm⟩ := exists_match_perm_removeOneMatch W v h
  obtain ⟨c, hc, hcu⟩ := (matchMod_iff_quotMap W u v).mp huv
  refine ⟨c, hc, ?_⟩
  have hprod : (L.map linForm).prod =
      linForm u * ((removeOneMatch W v L).map linForm).prod := by
    simpa using (hperm.map linForm).prod_eq
  rw [hprod, map_mul, evalModSpan_linForm, hcu, linForm_smul, evalModSpan_linForm]

/-- For any subspace `W' ≥ W`, if `u` is matched to `v` mod `W` and removed from `L`, then
`multMod W' (removeOneMatch W v L) x` decreases by `1` when `MatchMod W' v x` and stays unchanged
otherwise. -/
theorem multMod_removeOneMatch_of_exists {n : Nat} {W W' : Submodule 𝔽 (Fin n → 𝔽)}
    (hWW' : W ≤ W') {v : Fin n → 𝔽} {L : List (Fin n → 𝔽)} (h : ∃ u ∈ L, MatchMod W u v)
    (x : Fin n → 𝔽) :
    (MatchMod W' v x → multMod W' L x = multMod W' (removeOneMatch W v L) x + 1) ∧
    (¬ MatchMod W' v x → multMod W' L x = multMod W' (removeOneMatch W v L) x) := by
  obtain ⟨u, huv, hperm⟩ := exists_match_perm_removeOneMatch W v h
  rw [multMod_perm W' hperm]
  have huv' : MatchMod W' u v := matchMod_mono hWW' huv
  have hiff : MatchMod W' u x ↔ MatchMod W' v x :=
    ⟨fun h1 => matchMod_trans (matchMod_symm huv') h1, fun h2 => matchMod_trans huv' h2⟩
  constructor
  · intro hvx
    exact multMod_cons_of_match W' _ (hiff.mpr hvx)
  · intro hvx
    exact multMod_cons_of_not_match W' _ (mt hiff.mp hvx)

/-- Extract maximal collinearly coprime parts `(A, B₀)` from two lists of linear forms by removing
matching pairs modulo `⊥`. -/
noncomputable def coprimeParts {n : Nat} :
    List (Fin n → 𝔽) → List (Fin n → 𝔽) → List (Fin n → 𝔽) × List (Fin n → 𝔽)
  | [], L₂ => ([], L₂)
  | u :: rest, L₂ =>
    letI := Classical.dec (∃ w ∈ L₂, MatchMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) u w)
    if ∃ w ∈ L₂, MatchMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) u w then
      coprimeParts rest (removeOneMatch (⊥ : Submodule 𝔽 (Fin n → 𝔽)) u L₂)
    else
      let p := coprimeParts rest L₂
      (u :: p.1, p.2)

/-- Every element of `(coprimeParts L₁ L₂).1` comes from `L₁`, and every element of
`(coprimeParts L₁ L₂).2` comes from `L₂`. -/
theorem coprimeParts_mem {n : Nat} (L₁ L₂ : List (Fin n → 𝔽)) :
    (∀ u ∈ (coprimeParts L₁ L₂).1, u ∈ L₁) ∧ (∀ v ∈ (coprimeParts L₁ L₂).2, v ∈ L₂) := by
  induction L₁ generalizing L₂ with
  | nil => exact ⟨fun _ h => h, fun _ h => h⟩
  | cons u rest ih =>
    unfold coprimeParts
    split_ifs with h
    · obtain ⟨h1, h2⟩ := ih (removeOneMatch ⊥ u L₂)
      exact ⟨fun x hx => List.mem_cons_of_mem u (h1 x hx),
        fun y hy => mem_of_mem_removeOneMatch ⊥ u (h2 y hy)⟩
    · obtain ⟨h1, h2⟩ := ih L₂
      refine ⟨fun x hx => ?_, h2⟩
      rcases List.mem_cons.mp hx with rfl | hr
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem u (h1 x hr)

/-- `coprimeParts` does not increase the lengths of either factor list. -/
theorem coprimeParts_length_le {n : Nat} (L₁ L₂ : List (Fin n → 𝔽)) :
    (coprimeParts L₁ L₂).1.length ≤ L₁.length ∧ (coprimeParts L₁ L₂).2.length ≤ L₂.length := by
  induction L₁ generalizing L₂ with
  | nil => simp [coprimeParts]
  | cons u rest ih =>
    unfold coprimeParts
    split_ifs with h
    · obtain ⟨h1, h2⟩ := ih (removeOneMatch ⊥ u L₂)
      exact ⟨Nat.le_succ_of_le h1, h2.trans (length_removeOneMatch_le ⊥ u L₂)⟩
    · obtain ⟨h1, h2⟩ := ih L₂
      exact ⟨Nat.succ_le_succ h1, h2⟩

/-- The two factor lists returned by `coprimeParts` have no collinear pair (`MatchMod ⊥`). -/
theorem coprimeParts_disjoint {n : Nat} (L₁ L₂ : List (Fin n → 𝔽)) :
    ∀ u ∈ (coprimeParts L₁ L₂).1, ∀ v ∈ (coprimeParts L₁ L₂).2,
      ¬ MatchMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) u v := by
  induction L₁ generalizing L₂ with
  | nil => intro _ hu; cases hu
  | cons a rest ih =>
    unfold coprimeParts
    split_ifs with h
    · exact ih (removeOneMatch ⊥ a L₂)
    · intro u hu v hv
      rcases List.mem_cons.mp hu with rfl | hrest
      · intro hmatch
        exact h ⟨v, (coprimeParts_mem rest L₂).2 v hv, hmatch⟩
      · exact ih L₂ u hrest v hv

/-- For every subspace `W` and vector `x`, `coprimeParts` removes the exact same `multMod W` count
from both lists `L₁` and `L₂`. -/
theorem coprimeParts_multMod {n : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (L₁ L₂ : List (Fin n → 𝔽)) (x : Fin n → 𝔽) :
    multMod W (coprimeParts L₁ L₂).1 x ≤ multMod W L₁ x ∧
    multMod W (coprimeParts L₁ L₂).2 x ≤ multMod W L₂ x ∧
    multMod W L₁ x - multMod W (coprimeParts L₁ L₂).1 x =
      multMod W L₂ x - multMod W (coprimeParts L₁ L₂).2 x := by
  induction L₁ generalizing L₂ with
  | nil => simp [coprimeParts]
  | cons u rest ih =>
    unfold coprimeParts
    split_ifs with h
    · obtain ⟨h1, h2, hdiff⟩ := ih (removeOneMatch ⊥ u L₂)
      have hex : ∃ w ∈ L₂, MatchMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) w u := by
        rcases h with ⟨w, hw, huw⟩
        exact ⟨w, hw, matchMod_symm huw⟩
      have hrm := multMod_removeOneMatch_of_exists (bot_le : (⊥ : Submodule 𝔽 (Fin n → 𝔽)) ≤ W)
        hex x
      by_cases hux : MatchMod W u x
      · rw [multMod_cons_of_match W rest hux]
        have hrm' := hrm.1 hux
        omega
      · rw [multMod_cons_of_not_match W rest hux]
        have hrm' := hrm.2 hux
        omega
    · obtain ⟨h1, h2, hdiff⟩ := ih L₂
      dsimp only
      by_cases hux : MatchMod W u x
      · rw [multMod_cons_of_match W _ hux, multMod_cons_of_match W rest hux]
        omega
      · rw [multMod_cons_of_not_match W _ hux, multMod_cons_of_not_match W rest hux]
        exact ⟨h1, h2, hdiff⟩

/-- Exact `multMod ⊥` characterization of `coprimeParts`: the first component has positive
multiplicity at `x` iff `L₁` has strictly greater `⊥`-multiplicity at `x` than `L₂`. -/
theorem coprimeParts_multMod_bot_pos_fst {n : Nat} (L₁ L₂ : List (Fin n → 𝔽)) (x : Fin n → 𝔽)
    (hlt : multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) L₂ x <
      multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) L₁ x) :
    0 < multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) (coprimeParts L₁ L₂).1 x := by
  obtain ⟨h1, h2, hdiff⟩ := coprimeParts_multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) L₁ L₂ x
  omega

/-- Symmetric `multMod ⊥` characterization of `coprimeParts`: the second component has positive
multiplicity at `x` iff `L₂` has strictly greater `⊥`-multiplicity at `x` than `L₁`. -/
theorem coprimeParts_multMod_bot_pos_snd {n : Nat} (L₁ L₂ : List (Fin n → 𝔽)) (x : Fin n → 𝔽)
    (hlt : multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) L₁ x <
      multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) L₂ x) :
    0 < multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) (coprimeParts L₁ L₂).2 x := by
  obtain ⟨h1, h2, hdiff⟩ := coprimeParts_multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) L₁ L₂ x
  omega

/-- Iteratively cancel factors from `ref` that appear (up to `MatchMod W`) in every gate of `M`,
returning the reduced factor family `L'` and the cancelled common factor list `G`. -/
noncomputable def removeSharedAux {n k : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (M : Finset (Fin k)) :
    List (Fin n → 𝔽) → (Fin k → List (Fin n → 𝔽)) →
      (Fin k → List (Fin n → 𝔽)) × List (Fin n → 𝔽)
  | [], L => (L, [])
  | u :: rest, L =>
    letI := Classical.dec (∀ j ∈ M, ∃ w ∈ L j, MatchMod W w u)
    if ∀ j ∈ M, ∃ w ∈ L j, MatchMod W w u then
      let res := removeSharedAux W M rest (fun j => removeOneMatch W u (L j))
      (res.1, u :: res.2)
    else
      removeSharedAux W M rest L

/-- Structural invariants of `removeSharedAux`: subset preservation, `G`-factorization modulo `W`,
exact additive `multMod W'` balance across `M`, and elimination/exhaustion for every vector `x`. -/
theorem removeSharedAux_spec {n k : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    (M : Finset (Fin k)) (ref : List (Fin n → 𝔽)) (L : Fin k → List (Fin n → 𝔽)) :
    let res := removeSharedAux W M ref L
    (∀ j x, x ∈ res.1 j → x ∈ L j) ∧
    (∀ g ∈ res.2, g ∈ ref) ∧
    (∀ j ∈ M, ∃ c : 𝔽, c ≠ 0 ∧
      evalModSpan W ((L j).map linForm).prod =
        MvPolynomial.C c * evalModSpan W (res.2.map linForm).prod *
          evalModSpan W ((res.1 j).map linForm).prod) ∧
    (∀ (W' : Submodule 𝔽 (Fin n → 𝔽)), W ≤ W' → ∀ j ∈ M, ∀ x : Fin n → 𝔽,
      multMod W' (L j) x = multMod W' res.2 x + multMod W' (res.1 j) x) ∧
    (∀ x : Fin n → 𝔽, (∃ j ∈ M, multMod W (res.1 j) x = 0) ∨
      multMod W ref x ≤ multMod W res.2 x) := by
  induction ref generalizing L with
  | nil =>
    refine ⟨fun _ _ hx => hx, fun _ hg => hg, ?_, ?_, ?_⟩
    · intro j _
      exact ⟨1, one_ne_zero, by simp [removeSharedAux]⟩
    · intro W' _ j _ x
      simp [removeSharedAux]
    · intro x
      exact Or.inr (by simp [removeSharedAux])
  | cons u rest ih =>
    unfold removeSharedAux
    split_ifs with hall
    · have hih := ih (fun j => removeOneMatch W u (L j))
      rcases hih with ⟨hsub, hGmem, hfac, hmult, hexh⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j x hx
        exact mem_of_mem_removeOneMatch W u (hsub j x hx)
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hgr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem u (hGmem g hgr)
      · intro j hj
        obtain ⟨c₁, hc₁, h1⟩ := evalModSpan_removeOneMatch W u (hall j hj)
        obtain ⟨c₂, hc₂, h2⟩ := hfac j hj
        refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
        rw [h1, h2]
        simp only [List.map_cons, List.prod_cons, map_mul]
        ring
      · intro W' hWW' j hj x
        dsimp only
        have hrm := multMod_removeOneMatch_of_exists hWW' (hall j hj) x
        have heq := hmult W' hWW' j hj x
        by_cases hux : MatchMod W' u x
        · rw [multMod_cons_of_match W' _ hux, hrm.1 hux, heq]
          omega
        · rw [multMod_cons_of_not_match W' _ hux, hrm.2 hux, heq]
      · intro x
        rcases hexh x with hzero | hle
        · exact Or.inl hzero
        · right
          by_cases hux : MatchMod W u x
          · rw [multMod_cons_of_match W rest hux, multMod_cons_of_match W _ hux]
            omega
          · rw [multMod_cons_of_not_match W rest hux, multMod_cons_of_not_match W _ hux]
            exact hle
    · have hih := ih L
      rcases hih with ⟨hsub, hGmem, hfac, hmult, hexh⟩
      refine ⟨hsub, fun g hg => List.mem_cons_of_mem u (hGmem g hg), hfac, hmult, ?_⟩
      intro x
      by_cases hux : MatchMod W u x
      · left
        push Not at hall
        obtain ⟨j, hj, hno⟩ := hall
        refine ⟨j, hj, ?_⟩
        have hL0 : multMod W (L j) x = 0 := by
          by_contra hne
          obtain ⟨w, hw, hwx⟩ := (multMod_pos_iff W (L j) x).mp (Nat.pos_of_ne_zero hne)
          exact hno w hw (matchMod_trans hwx (matchMod_symm hux))
        have heq := hmult W (le_refl W) j hj x
        omega
      · rw [multMod_cons_of_not_match W rest hux]
        exact hexh x

/-- Cancelling shared factors across a nonempty subset `M` using `L j₀` (`j₀ ∈ M`) as the reference
list guarantees that NO vector `x` remains matched in every gate of `M`. -/
theorem removeShared_no_common_factor {n k : Nat} (W : Submodule 𝔽 (Fin n → 𝔽))
    {M : Finset (Fin k)} {j₀ : Fin k} (hj₀ : j₀ ∈ M) (L : Fin k → List (Fin n → 𝔽))
    (x : Fin n → 𝔽) :
    ∃ j ∈ M, multMod W ((removeSharedAux W M (L j₀) L).1 j) x = 0 := by
  have hspec := removeSharedAux_spec W M (L j₀) L
  rcases hspec.2.2.2.2 x with hzero | hle
  · exact hzero
  · have hbal := hspec.2.2.2.1 W (le_refl W) j₀ hj₀ x
    exact ⟨j₀, hj₀, by omega⟩

end FactorCancellation

/-! ## Section 2: Projective Equivalence Classes, Class-Halving, and Global Potential -/

section ProjectiveClasses

/-- The projective equivalence class of `v` modulo a subspace `B`, represented directly as the
subspace `B ⊔ Submodule.span 𝔽 {v}`. -/
noncomputable def classOf {n : Nat} (B : Submodule 𝔽 (Fin n → 𝔽)) (v : Fin n → 𝔽) :
    Submodule 𝔽 (Fin n → 𝔽) :=
  B ⊔ Submodule.span 𝔽 {v}

/-- The finite set of projective `B`-equivalence classes of factors of `L` lying outside `B`. -/
noncomputable def classesOutside {n : Nat} (B : Submodule 𝔽 (Fin n → 𝔽))
    (L : List (Fin n → 𝔽)) : Finset (Submodule 𝔽 (Fin n → 𝔽)) :=
  letI := Classical.decPred (fun v : Fin n → 𝔽 => v ∉ B)
  letI := Classical.decEq (Submodule 𝔽 (Fin n → 𝔽))
  ((L.filter (fun v => decide (v ∉ B))).map (classOf B)).toFinset

/-- Membership characterization of `classesOutside B L`. -/
theorem mem_classesOutside_iff {n : Nat} (B : Submodule 𝔽 (Fin n → 𝔽))
    (L : List (Fin n → 𝔽)) (P : Submodule 𝔽 (Fin n → 𝔽)) :
    P ∈ classesOutside B L ↔ ∃ v ∈ L, v ∉ B ∧ classOf B v = P := by
  classical
  unfold classesOutside
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨v, ⟨hvL, hvB⟩, rfl⟩
    exact ⟨v, hvL, hvB, rfl⟩
  · rintro ⟨v, hvL, hvB, rfl⟩
    exact ⟨v, ⟨hvL, hvB⟩, rfl⟩

/-- `classesOutside B L` is empty iff every factor in `L` already lies in `B`. -/
theorem classesOutside_eq_empty_iff {n : Nat} (B : Submodule 𝔽 (Fin n → 𝔽))
    (L : List (Fin n → 𝔽)) :
    classesOutside B L = ∅ ↔ ∀ v ∈ L, v ∈ B := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h v hv
    by_contra hvB
    exact h (classOf B v) ((mem_classesOutside_iff B L _).mpr ⟨v, hv, hvB, rfl⟩)
  · intro h P hP
    obtain ⟨v, hv, hvB, _⟩ := (mem_classesOutside_iff B L P).mp hP
    exact hvB (h v hv)

/-- The number of `B`-classes of `L` outside `B` is at most `L.length`. -/
theorem classesOutside_card_le {n : Nat} (B : Submodule 𝔽 (Fin n → 𝔽))
    (L : List (Fin n → 𝔽)) : (classesOutside B L).card ≤ L.length := by
  unfold classesOutside
  calc
    (List.toFinset (List.map (classOf B) _)).card
        ≤ (List.map (classOf B) _).length := List.toFinset_card_le _
    _ = (List.filter _ L).length := List.length_map _
    _ ≤ L.length := List.length_filter_le _ _

/-- Projecting a `B`-class into a larger subspace `B' ≥ B` yields the `B'`-class. -/
theorem sup_classOf_eq {n : Nat} {B B' : Submodule 𝔽 (Fin n → 𝔽)} (hBB' : B ≤ B')
    (v : Fin n → 𝔽) : B' ⊔ classOf B v = classOf B' v := by
  unfold classOf
  rw [← sup_assoc, sup_eq_left.mpr hBB']

/-- The cardinality of `classesOutside B L` is non-increasing as `B` grows. -/
theorem classesOutside_card_mono {n : Nat} {B B' : Submodule 𝔽 (Fin n → 𝔽)} (hBB' : B ≤ B')
    (L : List (Fin n → 𝔽)) :
    (classesOutside B' L).card ≤ (classesOutside B L).card := by
  classical
  refine Finset.card_le_card_of_surjOn (fun P => B' ⊔ P) ?_
  intro Q hQ
  obtain ⟨v, hvL, hvB', rfl⟩ := (mem_classesOutside_iff B' L Q).mp hQ
  have hvB : v ∉ B := fun h => hvB' (hBB' h)
  exact ⟨classOf B v, (mem_classesOutside_iff B L _).mpr ⟨v, hvL, hvB, rfl⟩,
    sup_classOf_eq hBB' v⟩

/-- Once `classesOutside B L₁ = classesOutside B L₂`, the equality persists for every larger
subspace `B' ≥ B`. -/
theorem classesOutside_eq_mono {n : Nat} {B B' : Submodule 𝔽 (Fin n → 𝔽)} (hBB' : B ≤ B')
    {L₁ L₂ : List (Fin n → 𝔽)} (heq : classesOutside B L₁ = classesOutside B L₂) :
    classesOutside B' L₁ = classesOutside B' L₂ := by
  ext Q
  constructor
  · intro hQ
    obtain ⟨v, hvL₁, hvB', rfl⟩ := (mem_classesOutside_iff B' L₁ Q).mp hQ
    have hvB : v ∉ B := fun h => hvB' (hBB' h)
    have hmem : classOf B v ∈ classesOutside B L₂ := by
      rw [← heq]
      exact (mem_classesOutside_iff B L₁ _).mpr ⟨v, hvL₁, hvB, rfl⟩
    obtain ⟨w, hwL₂, hwB, hcl⟩ := (mem_classesOutside_iff B L₂ _).mp hmem
    have hmatch : MatchMod B w v := (matchMod_iff_sup_span_eq B hwB).mpr hcl
    have hmatch' : MatchMod B' w v := matchMod_mono hBB' hmatch
    have hwB' : w ∉ B' := by
      intro hw'
      obtain ⟨c, hc, hwc⟩ := hmatch'
      have hcv : c • v = w - (w - c • v) := by abel
      have hcvB' : c • v ∈ B' := hcv ▸ B'.sub_mem hw' hwc
      have hv_eq : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      exact hvB' (hv_eq ▸ B'.smul_mem c⁻¹ hcvB')
    exact (mem_classesOutside_iff B' L₂ _).mpr
      ⟨w, hwL₂, hwB', (matchMod_iff_sup_span_eq B' hwB').mp hmatch'⟩
  · intro hQ
    obtain ⟨v, hvL₂, hvB', rfl⟩ := (mem_classesOutside_iff B' L₂ Q).mp hQ
    have hvB : v ∉ B := fun h => hvB' (hBB' h)
    have hmem : classOf B v ∈ classesOutside B L₁ := by
      rw [heq]
      exact (mem_classesOutside_iff B L₂ _).mpr ⟨v, hvL₂, hvB, rfl⟩
    obtain ⟨w, hwL₁, hwB, hcl⟩ := (mem_classesOutside_iff B L₁ _).mp hmem
    have hmatch : MatchMod B w v := (matchMod_iff_sup_span_eq B hwB).mpr hcl
    have hmatch' : MatchMod B' w v := matchMod_mono hBB' hmatch
    have hwB' : w ∉ B' := by
      intro hw'
      obtain ⟨c, hc, hwc⟩ := hmatch'
      have hcv : c • v = w - (w - c • v) := by abel
      have hcvB' : c • v ∈ B' := hcv ▸ B'.sub_mem hw' hwc
      have hv_eq : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      exact hvB' (hv_eq ▸ B'.smul_mem c⁻¹ hcvB')
    exact (mem_classesOutside_iff B' L₁ _).mpr
      ⟨w, hwL₁, hwB', (matchMod_iff_sup_span_eq B' hwB').mp hmatch'⟩

/-- **Saxena–Seshadhri Class-Halving Lemma:** Let `W` be a subspace disjoint from `B`
(`W ⊓ B = ⊥`) and `B' := B ⊔ W`. Suppose two collinearly coprime lists `A, B₀` satisfy
`multMod W A v = multMod W B₀ v` for every `v ∉ B'`. Then:
1. `classesOutside B' A = classesOutside B' B₀`;
2. If `classesOutside B A = classesOutside B B₀` already held before adding `W`, then every
   surviving class in `classesOutside B' A` merges at least two distinct classes from
   `classesOutside B A`, forcing `2 * (classesOutside B' A).card ≤ (classesOutside B A).card`. -/
theorem ss11_class_halving_of_orthogonal_matching {n : Nat}
    (B W : Submodule 𝔽 (Fin n → 𝔽)) (hWB : W ⊓ B = ⊥)
    {A B₀ : List (Fin n → 𝔽)}
    (hcop : ∀ u ∈ A, ∀ v ∈ B₀, ¬ MatchMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) u v)
    (hmult : ∀ v : Fin n → 𝔽, v ∉ B ⊔ W → multMod W A v = multMod W B₀ v) :
    classesOutside (B ⊔ W) A = classesOutside (B ⊔ W) B₀ ∧
    (classesOutside B A = classesOutside B B₀ →
      2 * (classesOutside (B ⊔ W) A).card ≤ (classesOutside B A).card) := by
  classical
  let B' := B ⊔ W
  have hBB' : B ≤ B' := le_sup_left
  have hWB' : W ≤ B' := le_sup_right
  have hmatch_step : ∀ u ∈ A, u ∉ B' →
      ∃ v ∈ B₀, v ∉ B' ∧ MatchMod W u v ∧ classOf B u ≠ classOf B v ∧
        classOf B' u = classOf B' v := by
    intro u huA huB'
    have hpos : 0 < multMod W B₀ u := by
      rw [← hmult u huB']
      exact (multMod_pos_iff W A u).mpr ⟨u, huA, matchMod_refl W u⟩
    obtain ⟨v, hvB₀, hvu⟩ := (multMod_pos_iff W B₀ u).mp hpos
    have huv : MatchMod W u v := matchMod_symm hvu
    obtain ⟨α, hα, huvW⟩ := huv
    have hvB' : v ∉ B' := by
      intro hv'
      have hu_eq : u = (u - α • v) + α • v := by abel
      exact huB' (hu_eq ▸ B'.add_mem (hWB' huvW) (B'.smul_mem α hv'))
    have hne_class : classOf B u ≠ classOf B v := by
      intro heq
      have huB : u ∉ B := fun h => huB' (hBB' h)
      obtain ⟨β, hβ, huvB⟩ := (matchMod_iff_sup_span_eq B huB).mpr heq
      by_cases hαβ : α = β
      · subst hαβ
        have hw0 : u - α • v = 0 := by
          have hmem : u - α • v ∈ W ⊓ B := ⟨huvW, huvB⟩
          rw [hWB] at hmem
          exact (Submodule.mem_bot 𝔽).mp hmem
        exact hcop u huA v hvB₀ ⟨α, hα, by rw [hw0]; exact Submodule.zero_mem ⊥⟩
      · have hsub : (β - α) • v = (u - α • v) - (u - β • v) := by
          rw [sub_smul]
          abel
        have hmem : (β - α) • v ∈ B' :=
          hsub ▸ B'.sub_mem (hWB' huvW) (hBB' huvB)
        have hne0 : β - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hαβ)
        have hv_eq : v = (β - α)⁻¹ • ((β - α) • v) := by
          rw [smul_smul, inv_mul_cancel₀ hne0, one_smul]
        exact hvB' (hv_eq ▸ B'.smul_mem (β - α)⁻¹ hmem)
    have heq' : classOf B' u = classOf B' v :=
      (matchMod_iff_sup_span_eq B' huB').mp (matchMod_mono hWB' ⟨α, hα, huvW⟩)
    exact ⟨v, hvB₀, hvB', ⟨α, hα, huvW⟩, hne_class, heq'⟩
  have heq_B' : classesOutside B' A = classesOutside B' B₀ := by
    ext Q
    constructor
    · intro hQ
      obtain ⟨u, huA, huB', rfl⟩ := (mem_classesOutside_iff B' A Q).mp hQ
      obtain ⟨v, hvB₀, hvB', _, _, heq'⟩ := hmatch_step u huA huB'
      exact (mem_classesOutside_iff B' B₀ _).mpr ⟨v, hvB₀, hvB', heq'.symm⟩
    · intro hQ
      obtain ⟨v, hvB₀, hvB', rfl⟩ := (mem_classesOutside_iff B' B₀ Q).mp hQ
      have hpos : 0 < multMod W A v := by
        rw [hmult v hvB']
        exact (multMod_pos_iff W B₀ v).mpr ⟨v, hvB₀, matchMod_refl W v⟩
      obtain ⟨u, huA, huv⟩ := (multMod_pos_iff W A v).mp hpos
      obtain ⟨α, hα, huvW⟩ := huv
      have huB' : u ∉ B' := by
        intro hu'
        have hv_eq : α • v = u - (u - α • v) := by abel
        have hmem : α • v ∈ B' := hv_eq ▸ B'.sub_mem hu' (hWB' huvW)
        have hv1 : v = α⁻¹ • (α • v) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
        exact hvB' (hv1 ▸ B'.smul_mem α⁻¹ hmem)
      have heq' : classOf B' u = classOf B' v :=
        (matchMod_iff_sup_span_eq B' huB').mp (matchMod_mono hWB' ⟨α, hα, huvW⟩)
      exact (mem_classesOutside_iff B' A _).mpr ⟨u, huA, huB', heq'⟩
  refine ⟨heq_B', fun hpre => ?_⟩
  let S := classesOutside B A
  let T := classesOutside B' A
  have hfiber : ∀ Q ∈ T, 2 ≤ (S.filter (fun P => B' ⊔ P = Q)).card := by
    intro Q hQ
    obtain ⟨u, huA, huB', rfl⟩ := (mem_classesOutside_iff B' A Q).mp hQ
    obtain ⟨v, hvB₀, hvB', _, hne_cl, heq'⟩ := hmatch_step u huA huB'
    have huB : u ∉ B := fun h => huB' (hBB' h)
    have hvB : v ∉ B := fun h => hvB' (hBB' h)
    have hP1 : classOf B u ∈ S.filter (fun P => B' ⊔ P = classOf B' u) := by
      rw [Finset.mem_filter]
      exact ⟨(mem_classesOutside_iff B A _).mpr ⟨u, huA, huB, rfl⟩, sup_classOf_eq hBB' u⟩
    have hP2 : classOf B v ∈ S.filter (fun P => B' ⊔ P = classOf B' u) := by
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · change classOf B v ∈ classesOutside B A
        rw [hpre]
        exact (mem_classesOutside_iff B B₀ _).mpr ⟨v, hvB₀, hvB, rfl⟩
      · rw [sup_classOf_eq hBB' v, heq']
    have hsub : ({classOf B u, classOf B v} : Finset (Submodule 𝔽 (Fin n → 𝔽))) ⊆
        S.filter (fun P => B' ⊔ P = classOf B' u) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hP1
      · exact hP2
    have hcard2 : ({classOf B u, classOf B v} : Finset (Submodule 𝔽 (Fin n → 𝔽))).card = 2 :=
      Finset.card_pair hne_cl
    calc
      2 = ({classOf B u, classOf B v} : Finset (Submodule 𝔽 (Fin n → 𝔽))).card := hcard2.symm
      _ ≤ (S.filter (fun P => B' ⊔ P = classOf B' u)).card := Finset.card_le_card hsub
  have hsum_le : ∑ Q ∈ T, (S.filter (fun P => B' ⊔ P = Q)).card ≤ S.card := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter (s := S) (t := T) (g := fun P => B' ⊔ P)
    rw [h1]
    exact Finset.card_filter_le S _
  have h2T : 2 * T.card ≤ ∑ Q ∈ T, (S.filter (fun P => B' ⊔ P = Q)).card := by
    calc
      2 * T.card = ∑ _Q ∈ T, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ Q ∈ T, (S.filter (fun P => B' ⊔ P = Q)).card :=
        Finset.sum_le_sum fun Q hQ => hfiber Q hQ
  exact h2T.trans hsum_le

/-- Potential of an ordered gate pair `(a, b)` at subspace `B` for a `ΣΠΣ(k, d)` circuit `C`:
- `0` once both coprime parts `(A, B₀)` are completely contained in `B`;
- `Nat.log 2 (classesOutside B A).card + 1` once `classesOutside B A = classesOutside B B₀ ≠ ∅`;
- `Nat.log 2 d + 2` before the pair is matched outside `B`. -/
noncomputable def pairPot {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (B : Submodule 𝔽 (Fin n → 𝔽)) (a b : Fin k) : Nat :=
  letI := Classical.decEq (Finset (Submodule 𝔽 (Fin n → 𝔽)))
  let p := coprimeParts (C a).factors (C b).factors
  if classesOutside B p.1 = ∅ ∧ classesOutside B p.2 = ∅ then 0
  else if classesOutside B p.1 = classesOutside B p.2 then
    Nat.log 2 (classesOutside B p.1).card + 1
  else
    Nat.log 2 d + 2

/-- Every pair potential is bounded above by `Nat.log 2 d + 2`. -/
theorem pairPot_le_max {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (B : Submodule 𝔽 (Fin n → 𝔽)) (a b : Fin k) :
    pairPot C B a b ≤ Nat.log 2 d + 2 := by
  dsimp only [pairPot]
  split_ifs with h1 h2
  · omega
  · have hcard : (classesOutside B (coprimeParts (C a).factors (C b).factors).1).card ≤ d :=
      (classesOutside_card_le B _).trans
        ((coprimeParts_length_le (C a).factors (C b).factors).1.trans (C a).factors_len_le)
    have hlog : Nat.log 2 (classesOutside B (coprimeParts (C a).factors (C b).factors).1).card ≤
        Nat.log 2 d := Nat.log_mono_right hcard
    omega
  · exact le_refl _

/-- `pairPot` vanishes once both coprime parts are contained in `B`. -/
theorem pairPot_eq_zero {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (B : Submodule 𝔽 (Fin n → 𝔽)) (a b : Fin k)
    (h1 : classesOutside B (coprimeParts (C a).factors (C b).factors).1 = ∅)
    (h2 : classesOutside B (coprimeParts (C a).factors (C b).factors).2 = ∅) :
    pairPot C B a b = 0 := by
  unfold pairPot
  simp [h1, h2]

/-- `pairPot` equals `Nat.log 2 card + 1` once both coprime parts are non-empty and share the same
`B`-classes outside `B`. -/
theorem pairPot_eq_log {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (B : Submodule 𝔽 (Fin n → 𝔽)) (a b : Fin k)
    (hne : ¬ (classesOutside B (coprimeParts (C a).factors (C b).factors).1 = ∅ ∧
      classesOutside B (coprimeParts (C a).factors (C b).factors).2 = ∅))
    (heq : classesOutside B (coprimeParts (C a).factors (C b).factors).1 =
      classesOutside B (coprimeParts (C a).factors (C b).factors).2) :
    pairPot C B a b =
      Nat.log 2 (classesOutside B (coprimeParts (C a).factors (C b).factors).1).card + 1 := by
  dsimp only [pairPot]
  simp only [hne, ↓reduceIte]
  split_ifs
  rfl

/-- `pairPot` equals `Nat.log 2 d + 2` before the coprime parts match outside `B`. -/
theorem pairPot_eq_max {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (B : Submodule 𝔽 (Fin n → 𝔽)) (a b : Fin k)
    (hne : ¬ (classesOutside B (coprimeParts (C a).factors (C b).factors).1 = ∅ ∧
      classesOutside B (coprimeParts (C a).factors (C b).factors).2 = ∅))
    (hneq : classesOutside B (coprimeParts (C a).factors (C b).factors).1 ≠
      classesOutside B (coprimeParts (C a).factors (C b).factors).2) :
    pairPot C B a b = Nat.log 2 d + 2 := by
  dsimp only [pairPot]
  simp only [hne, hneq, ↓reduceIte]

/-- Each pair potential is non-increasing as the subspace `B` grows. -/
theorem pairPot_mono {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    {B B' : Submodule 𝔽 (Fin n → 𝔽)} (hBB' : B ≤ B') (a b : Fin k) :
    pairPot C B' a b ≤ pairPot C B a b := by
  set p := coprimeParts (C a).factors (C b).factors with hp_def
  by_cases h1' : classesOutside B' p.1 = ∅ ∧ classesOutside B' p.2 = ∅
  · rw [pairPot_eq_zero C B' a b h1'.1 h1'.2]
    exact Nat.zero_le _
  · have hnot1 : ¬ (classesOutside B p.1 = ∅ ∧ classesOutside B p.2 = ∅) := by
      intro ⟨he1, he2⟩
      apply h1'
      exact ⟨(classesOutside_eq_empty_iff B' p.1).mpr
          (fun v hv => hBB' ((classesOutside_eq_empty_iff B p.1).mp he1 v hv)),
        (classesOutside_eq_empty_iff B' p.2).mpr
          (fun v hv => hBB' ((classesOutside_eq_empty_iff B p.2).mp he2 v hv))⟩
    by_cases h2' : classesOutside B' p.1 = classesOutside B' p.2
    · rw [pairPot_eq_log C B' a b h1' h2']
      by_cases h2 : classesOutside B p.1 = classesOutside B p.2
      · rw [pairPot_eq_log C B a b hnot1 h2]
        exact Nat.add_le_add_right (Nat.log_mono_right (classesOutside_card_mono hBB' p.1)) 1
      · rw [pairPot_eq_max C B a b hnot1 h2]
        have hcard : (classesOutside B' p.1).card ≤ d :=
          (classesOutside_card_le B' _).trans
            ((hp_def ▸ (coprimeParts_length_le (C a).factors (C b).factors).1).trans
              (C a).factors_len_le)
        have hlog := Nat.log_mono_right (b := 2) hcard
        rw [← hp_def]
        omega
    · have hnot2 : classesOutside B p.1 ≠ classesOutside B p.2 :=
        fun h2 => h2' (classesOutside_eq_mono hBB' h2)
      rw [pairPot_eq_max C B' a b h1' h2', pairPot_eq_max C B a b hnot1 hnot2]

/-- An orthogonal ideal matching for a pair `(a, b)` that still has at least one coprime factor
outside `B` strictly decreases `pairPot C B a b` upon passing to `B ⊔ W`. -/
theorem pairPot_strict_dec_of_orthogonal_matching {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    {B W : Submodule 𝔽 (Fin n → 𝔽)} (hWB : W ⊓ B = ⊥) {a b : Fin k}
    (hmult : ∀ v : Fin n → 𝔽, v ∉ B ⊔ W →
      multMod W (C a).factors v = multMod W (C b).factors v)
    (hnot_all : ¬ (∀ v ∈ (coprimeParts (C a).factors (C b).factors).1, v ∈ B) ∨
      ¬ (∀ v ∈ (coprimeParts (C a).factors (C b).factors).2, v ∈ B)) :
    pairPot C (B ⊔ W) a b < pairPot C B a b := by
  set p := coprimeParts (C a).factors (C b).factors with hp_def
  have hmult_p : ∀ v : Fin n → 𝔽, v ∉ B ⊔ W → multMod W p.1 v = multMod W p.2 v := by
    intro v hv
    have hm := hmult v hv
    obtain ⟨h1, h2, hdiff⟩ := coprimeParts_multMod W (C a).factors (C b).factors v
    rw [← hp_def] at h1 h2 hdiff
    omega
  have hhalve := ss11_class_halving_of_orthogonal_matching B W hWB
    (hp_def ▸ coprimeParts_disjoint (C a).factors (C b).factors) hmult_p
  have hB_nonempty : ¬ (classesOutside B p.1 = ∅ ∧ classesOutside B p.2 = ∅) := by
    intro ⟨he1, he2⟩
    rw [classesOutside_eq_empty_iff] at he1 he2
    rcases hnot_all with h | h
    · exact h he1
    · exact h he2
  by_cases hB'_empty : classesOutside (B ⊔ W) p.1 = ∅ ∧ classesOutside (B ⊔ W) p.2 = ∅
  · rw [pairPot_eq_zero C (B ⊔ W) a b hB'_empty.1 hB'_empty.2]
    by_cases hpre : classesOutside B p.1 = classesOutside B p.2
    · rw [pairPot_eq_log C B a b hB_nonempty hpre]
      omega
    · rw [pairPot_eq_max C B a b hB_nonempty hpre]
      omega
  · have hpos' : 0 < (classesOutside (B ⊔ W) p.1).card := by
      by_contra h0
      have he1 : classesOutside (B ⊔ W) p.1 = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
      have he2 : classesOutside (B ⊔ W) p.2 = ∅ := hhalve.1 ▸ he1
      exact hB'_empty ⟨he1, he2⟩
    rw [pairPot_eq_log C (B ⊔ W) a b hB'_empty hhalve.1]
    by_cases hpre : classesOutside B p.1 = classesOutside B p.2
    · rw [pairPot_eq_log C B a b hB_nonempty hpre]
      have h2le : 2 * (classesOutside (B ⊔ W) p.1).card ≤ (classesOutside B p.1).card :=
        hhalve.2 hpre
      have hlog_lt : Nat.log 2 (classesOutside (B ⊔ W) p.1).card + 1 ≤
          Nat.log 2 (classesOutside B p.1).card := by
        have h1 : Nat.log 2 (classesOutside (B ⊔ W) p.1).card + 1 =
            Nat.log 2 (2 * (classesOutside (B ⊔ W) p.1).card) := by
          rw [mul_comm, Nat.log_mul_base (by omega) (Nat.ne_of_gt hpos')]
        rw [h1]
        exact Nat.log_mono_right h2le
      rw [← hp_def]
      omega
    · rw [pairPot_eq_max C B a b hB_nonempty hpre]
      have hcard : (classesOutside (B ⊔ W) p.1).card ≤ d :=
        (classesOutside_card_le (B ⊔ W) _).trans
          ((hp_def ▸ (coprimeParts_length_le (C a).factors (C b).factors).1).trans
            (C a).factors_len_le)
      have hlog := Nat.log_mono_right (b := 2) hcard
      rw [← hp_def]
      omega

/-- The global potential `totalPot C B` sums `pairPot C B a b` over all ordered pairs `a < b`. -/
noncomputable def totalPot {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (B : Submodule 𝔽 (Fin n → 𝔽)) : Nat :=
  ∑ a : Fin k, ∑ b : Fin k, if a < b then pairPot C B a b else 0

/-- The number of strictly ordered pairs `(a, b)` in `Fin k × Fin k` with `a < b` equals
`k * (k - 1) / 2`. -/
theorem card_ordered_pairs (k : Nat) :
    (∑ a : Fin k, ∑ b : Fin k, if a < b then (1 : Nat) else 0) = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), if a < b then (1 : Nat) else 0) =
        (∑ a : Fin m, ∑ b : Fin m, if a < b then (1 : Nat) else 0) + m := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ b : Fin (m + 1), if Fin.last m < b then (1 : Nat) else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnot : ¬ Fin.last m < b := not_lt.mpr (Fin.le_last b)
        simp [hnot]
      rw [hlast, add_zero]
      have hinner : ∀ a : Fin m,
          (∑ b : Fin (m + 1), if a.castSucc < b then (1 : Nat) else 0) =
            (∑ b : Fin m, if a < b then (1 : Nat) else 0) + 1 := by
        intro a
        rw [Fin.sum_univ_castSucc]
        have hlt : a.castSucc < Fin.last m := Fin.castSucc_lt_last a
        simp only [hlt, ↓reduceIte, Fin.castSucc_lt_castSucc_iff]
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hsplit, ih]
    cases m with
    | zero => simp
    | succ r =>
      have hev : 2 ∣ (r + 1) * r := (Nat.even_mul_pred_self (r + 1)).two_dvd
      obtain ⟨q, hq⟩ := hev
      have hnum : (r + 2) * (r + 1) = 2 * (q + (r + 1)) := by
        calc
          (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
          _ = 2 * q + 2 * (r + 1) := by rw [hq]
          _ = 2 * (q + (r + 1)) := by ring
      simp only [Nat.add_sub_cancel]
      rw [hq, hnum]
      omega

/-- Initial upper bound on the global potential: `totalPot C B ≤ (k * (k - 1) / 2) * (Nat.log 2 d + 2)`. -/
theorem totalPot_le_init {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (B : Submodule 𝔽 (Fin n → 𝔽)) :
    totalPot C B ≤ (k * (k - 1) / 2) * (Nat.log 2 d + 2) := by
  unfold totalPot
  calc
    ∑ a : Fin k, ∑ b : Fin k, (if a < b then pairPot C B a b else 0)
        ≤ ∑ a : Fin k, ∑ b : Fin k, (if a < b then Nat.log 2 d + 2 else 0) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          split_ifs
          · exact pairPot_le_max C B a b
          · exact le_refl 0
    _ = (∑ a : Fin k, ∑ b : Fin k, if a < b then (1 : Nat) else 0) * (Nat.log 2 d + 2) := by
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
    _ = (k * (k - 1) / 2) * (Nat.log 2 d + 2) := by rw [card_ordered_pairs]

/-- If `B ≤ B'` and at least one strictly ordered pair `a₀ < b₀` has strictly smaller `pairPot`,
then `totalPot C B' < totalPot C B`. -/
theorem totalPot_lt_of_pair_lt {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    {B B' : Submodule 𝔽 (Fin n → 𝔽)} (hBB' : B ≤ B') {a₀ b₀ : Fin k}
    (hab : a₀ < b₀) (hlt : pairPot C B' a₀ b₀ < pairPot C B a₀ b₀) :
    totalPot C B' < totalPot C B := by
  unfold totalPot
  refine Finset.sum_lt_sum (fun a _ => ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
  · refine Finset.sum_le_sum fun b _ => ?_
    split_ifs
    · exact pairPot_mono C hBB' a b
    · exact le_refl 0
  · refine Finset.sum_lt_sum (fun b _ => ?_) ⟨b₀, Finset.mem_univ b₀, ?_⟩
    · split_ifs
      · exact pairPot_mono C hBB' a₀ b
      · exact le_refl 0
    · simp only [hab, ↓reduceIte]
      exact hlt

end ProjectiveClasses

/-! ## Section 3: Prime-Factor Division and Orthogonal Form-Ideal Extraction -/

section InnerLoop

/-- **Prime-Factor Cancellation Lemma:** In `MvPolynomial (Fin m) 𝔽`, if `G` is a list of nonzero
linear forms, `T̃` is a family of lists of nonzero linear forms over `M` with no common linear
divisor across `M`, and `(G.map linForm).prod ∣ Q * ((T̃ j).map linForm).prod` for every `j ∈ M`,
then `(G.map linForm).prod ∣ Q`. -/
theorem prod_linForm_dvd_of_coprime_family {m k : Nat} {M : Finset (Fin k)}
    (G : List (Fin m → 𝔽)) (hG : ∀ g ∈ G, g ≠ 0)
    (T0 : Fin k → List (Fin m → 𝔽))
    (hcop : ∀ v : Fin m → 𝔽, v ≠ 0 → ¬ ∀ j ∈ M, linForm v ∣ ((T0 j).map linForm).prod)
    (Q : MvPolynomial (Fin m) 𝔽)
    (hdvd : ∀ j ∈ M, (G.map linForm).prod ∣ Q * ((T0 j).map linForm).prod) :
    (G.map linForm).prod ∣ Q := by
  induction G generalizing Q with
  | nil => simp
  | cons g rest ih =>
    have hg : g ≠ 0 := hG g (List.mem_cons_self ..)
    have hprime : Prime (linForm g) := prime_linForm hg
    have hex_ndvd : ∃ j ∈ M, ¬ (linForm g ∣ ((T0 j).map linForm).prod) := by
      have h := hcop g hg
      push Not at h
      exact h
    obtain ⟨j₀, hj₀, hndvd⟩ := hex_ndvd
    have hg_dvd_prod : linForm g ∣ Q * ((T0 j₀).map linForm).prod := by
      have h1 := hdvd j₀ hj₀
      simp only [List.map_cons, List.prod_cons] at h1
      exact dvd_trans (dvd_mul_right _ _) h1
    have hg_dvd_Q : linForm g ∣ Q := by
      rcases hprime.dvd_or_dvd hg_dvd_prod with hQ | hT
      · exact hQ
      · exact absurd hT hndvd
    obtain ⟨Q', rfl⟩ := hg_dvd_Q
    have hdvd' : ∀ j ∈ M, (rest.map linForm).prod ∣ Q' * ((T0 j).map linForm).prod := by
      intro j hj
      obtain ⟨r, hr⟩ := hdvd j hj
      refine ⟨r, ?_⟩
      simp only [List.map_cons, List.prod_cons] at hr
      have hr' : linForm g * (Q' * ((T0 j).map linForm).prod) =
          linForm g * ((rest.map linForm).prod * r) := by
        calc
          linForm g * (Q' * ((T0 j).map linForm).prod)
              = linForm g * Q' * ((T0 j).map linForm).prod := by ring
          _ = linForm g * (rest.map linForm).prod * r := hr
          _ = linForm g * ((rest.map linForm).prod * r) := by ring
      exact mul_left_cancel₀ (linForm_ne_zero hg) hr'
    have hrest : (rest.map linForm).prod ∣ Q' :=
      ih (fun x hx => hG x (List.mem_cons_of_mem g hx)) Q' hdvd'
    obtain ⟨s, rfl⟩ := hrest
    exact ⟨s, by simp only [List.map_cons, List.prod_cons]; ring⟩

/-- Minimal nonempty zero subsum extraction: given a nonempty finite set `S` whose elements sum to
`0` in an additive commutative group, there exists a nonempty subset `M ⊆ S` with zero sum and no
nonempty proper subset summing to `0`. -/
theorem exists_minimal_zero_subset {α : Type*} {G : Type*} [AddCommGroup G]
    (S : Finset α) (f : α → G) (hSne : S.Nonempty) (hS0 : ∑ i ∈ S, f i = 0) :
    ∃ M ⊆ S, M.Nonempty ∧ ∑ i ∈ M, f i = 0 ∧
      ∀ N ⊂ M, N.Nonempty → ∑ i ∈ N, f i ≠ 0 := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ c ih =>
    by_cases hmin : ∀ N ⊂ S, N.Nonempty → ∑ i ∈ N, f i ≠ 0
    · exact ⟨S, Finset.Subset.refl S, hSne, hS0, hmin⟩
    · push Not at hmin
      obtain ⟨N, hNS, hNne, hN0⟩ := hmin
      have hNlt : N.card < c := hcard ▸ Finset.card_lt_card hNS
      obtain ⟨M, hMN, hMne, hM0, hMmin⟩ := ih N.card hNlt N hNne hN0 rfl
      exact ⟨M, hMN.trans hNS.le, hMne, hM0, hMmin⟩

/-- Forward-inductive state of the Saxena–Seshadhri inner orthogonal form-ideal extraction loop
for a simple minimal zero circuit `C` relative to a current subspace `B`. -/
structure InnerState {n k d : Nat} (C : SPSCircuit 𝔽 n k d) (B : Submodule 𝔽 (Fin n → 𝔽)) where
  -- Current orthogonal form-ideal subspace `W`.
  W : Submodule 𝔽 (Fin n → 𝔽)
  -- Orthogonality invariant: `W ⊓ B = ⊥`.
  hWB : W ⊓ B = ⊥
  -- Active surviving gate subset `M ⊆ Finset.univ`.
  M : Finset (Fin k)
  -- At least two gates survive in `M`.
  hM_card : 2 ≤ M.card
  -- Dimension budget: `finrank W + M.card ≤ k`.
  hdim : Module.finrank 𝔽 W + M.card ≤ k
  -- Nonzero scalar multipliers on reduced gates.
  α : Fin k → 𝔽
  -- Reduced factor lists on surviving gates.
  L : Fin k → List (Fin n → 𝔽)
  -- Cumulative list of common factors cancelled across steps `0..t`.
  R : List (Fin n → 𝔽)
  -- Every active gate has nonzero reduced scalar.
  hα : ∀ j ∈ M, α j ≠ 0
  -- Every factor in `L j` originally belonged to `(C j).factors`.
  hL_sub : ∀ j ∈ M, ∀ v ∈ L j, v ∈ (C j).factors
  -- No surviving factor in `L j` lies in `W`.
  hL_notW : ∀ j ∈ M, ∀ v ∈ L j, v ∉ W
  -- The reduced gates in `M` sum to zero modulo `linearIdeal W`.
  hsum_zero : ∑ j ∈ M, evalModSpan W (MvPolynomial.C (α j) * ((L j).map linForm).prod) = 0
  -- Exact additive `multMod W'` balance for every `W' ≥ W` and `j ∈ M`.
  hbal : ∀ (W' : Submodule 𝔽 (Fin n → 𝔽)), W ≤ W' → ∀ j ∈ M, ∀ x : Fin n → 𝔽,
    multMod W' (C j).factors x = multMod W' R x + multMod W' (L j) x
  -- Forward-inductive `Q`-factorization invariant: for every nonempty `M' ⊆ M` whose exact
  -- coprime parts `T0` lie entirely in `B`, the reduced gates mod `W` are a common nonzero
  -- multiple `Q` of `evalModSpan W (T0 j)`.
  hQ : ∀ (M' : Finset (Fin k)), M' ⊆ M → M'.Nonempty →
    ∀ (T0 : Fin k → List (Fin n → 𝔽)) (c0 : Fin k → 𝔽),
      (∀ j ∈ M', c0 j ≠ 0) →
      (∀ j ∈ M', ∀ v ∈ T0 j, v ∈ B ∧ v ≠ 0) →
      (∀ v : Fin n → 𝔽, v ≠ 0 → ¬ ∀ j ∈ M', linForm v ∣ ((T0 j).map linForm).prod) →
      (∃ H : List (Fin n → 𝔽), (∀ h ∈ H, h ≠ 0) ∧
        ∀ j ∈ M', evalGate (C j) =
          (H.map linForm).prod * (MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod)) →
      ∃ Q : MvPolynomial (Fin (n - Module.finrank 𝔽 W)) 𝔽, Q ≠ 0 ∧
        ∀ j ∈ M',
          evalModSpan W (MvPolynomial.C (α j) * ((L j).map linForm).prod) =
            Q * evalModSpan W (MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod)

/-- Initial inner-loop state at `W = ⊥`, `M = Finset.univ`, and `R = []`. -/
noncomputable def innerInit {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (hk : 2 ≤ k) (hzero : IsZero C) (hmin : IsMinimal C)
    (B : Submodule 𝔽 (Fin n → 𝔽)) : InnerState C B where
  W := ⊥
  hWB := by simp
  M := Finset.univ
  hM_card := by simpa using hk
  hdim := by simp
  α := fun j => (C j).coeff
  L := fun j => (C j).factors
  R := []
  hα := fun j _ => minimal_gate_coeff_ne_zero C hk hmin j
  hL_sub := fun _ _ _ hv => hv
  hL_notW := fun j _ v hv => by
    rw [Submodule.mem_bot]
    exact (C j).factors_ne_zero v hv
  hsum_zero := by
    have hz : evalModSpan (⊥ : Submodule 𝔽 (Fin n → 𝔽)) (evalPoly C) = 0 := by
      rw [hzero, map_zero]
    simpa [evalPoly, evalGate, map_sum] using hz
  hbal := fun _ _ _ _ _ => by simp
  hQ := by
    intro M' _ _ T0 c0 _ _ _ ⟨H, hHnz, hHeq⟩
    refine ⟨evalModSpan ⊥ (H.map linForm).prod, ?_, ?_⟩
    · intro h0
      rw [evalModSpan_prod_eq_zero_iff] at h0
      obtain ⟨h, hhH, hhbot⟩ := h0
      exact hHnz h hhH ((Submodule.mem_bot 𝔽).mp hhbot)
    · intro j hj
      have hj_eq := hHeq j hj
      rw [evalGate] at hj_eq
      rw [hj_eq, map_mul]

/-- A singleton span has `finrank` at most `1`. -/
theorem finrank_span_singleton_le_one {n : Nat} (v : Fin n → 𝔽) :
    Module.finrank 𝔽 (Submodule.span 𝔽 {v}) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv
    rw [Submodule.span_zero_singleton, finrank_bot]
    exact Nat.zero_le 1
  · exact (finrank_span_singleton hv).le

/-- Auxiliary lemma: adding a vector `w ∉ B ⊔ W` to `W` (when `W ⊓ B = ⊥`) preserves disjointness
from `B` and increases `finrank` by at most `1`. -/
theorem orthogonal_extend {n : Nat} {B W : Submodule 𝔽 (Fin n → 𝔽)}
    (hWB : W ⊓ B = ⊥) {w : Fin n → 𝔽} (hw : w ∉ B ⊔ W) :
    (W ⊔ Submodule.span 𝔽 {w}) ⊓ B = ⊥ ∧
    Module.finrank 𝔽 (W ⊔ Submodule.span 𝔽 {w} : Submodule 𝔽 (Fin n → 𝔽)) ≤
      Module.finrank 𝔽 W + 1 := by
  constructor
  · rw [Submodule.eq_bot_iff]
    intro x ⟨hx1, hxB⟩
    have hx1' : x ∈ W ⊔ Submodule.span 𝔽 {w} := hx1
    rw [Submodule.mem_sup] at hx1'
    obtain ⟨u, huW, y, hy, rfl⟩ := hx1'
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    by_cases hc : c = 0
    · simp only [hc, zero_smul, add_zero] at hxB ⊢
      have hmem : u ∈ W ⊓ B := ⟨huW, hxB⟩
      rw [hWB] at hmem
      exact (Submodule.mem_bot 𝔽).mp hmem
    · exfalso
      have hcw : c • w = (u + c • w) - u := by abel
      have hcwBW : c • w ∈ B ⊔ W :=
        hcw ▸ (B ⊔ W).sub_mem (Submodule.mem_sup_left hxB) (Submodule.mem_sup_right huW)
      have hw_eq : w = c⁻¹ • (c • w) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      exact hw (hw_eq ▸ (B ⊔ W).smul_mem c⁻¹ hcwBW)
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span 𝔽 {w})
    have h2 : Module.finrank 𝔽 (Submodule.span 𝔽 {w}) ≤ 1 := finrank_span_singleton_le_one w
    omega

/-- If a coprime family `T0` over `M'` has all its factors inside `B` and `W ⊓ B = ⊥`, then the
projected family `fun j => (T0 j).map (quotMap W)` remains coprime in
`MvPolynomial (Fin (n - finrank W)) 𝔽`. -/
private theorem projected_family_coprime_of_disjoint {n k : Nat}
    {W B : Submodule 𝔽 (Fin n → 𝔽)} (hWB : W ⊓ B = ⊥) {M' : Finset (Fin k)} (hM'ne : M'.Nonempty)
    (T0 : Fin k → List (Fin n → 𝔽))
    (hT0B : ∀ j ∈ M', ∀ v ∈ T0 j, v ∈ B ∧ v ≠ 0)
    (hcop : ∀ v : Fin n → 𝔽, v ≠ 0 → ¬ ∀ j ∈ M', linForm v ∣ ((T0 j).map linForm).prod) :
    ∀ u : Fin (n - Module.finrank 𝔽 W) → 𝔽, u ≠ 0 →
      ¬ ∀ j ∈ M', linForm u ∣ (((T0 j).map (quotMap W)).map linForm).prod := by
  intro u hu hall
  obtain ⟨j₀, hj₀⟩ := hM'ne
  have hd0 := hall j₀ hj₀
  rw [linForm_dvd_prod_iff hu] at hd0
  obtain ⟨qw₀, hqw₀, c₀, hc₀⟩ := hd0
  rw [List.mem_map] at hqw₀
  obtain ⟨v₀, hv₀, rfl⟩ := hqw₀
  have hv₀B := (hT0B j₀ hj₀ v₀ hv₀).1
  have hv₀nz := (hT0B j₀ hj₀ v₀ hv₀).2
  have hc₀nz : c₀ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc₀
    have hv₀W : v₀ ∈ W := (quotMap_eq_zero_iff W v₀).mp hc₀.symm
    have hmem : v₀ ∈ W ⊓ B := ⟨hv₀W, hv₀B⟩
    rw [hWB] at hmem
    exact hv₀nz ((Submodule.mem_bot 𝔽).mp hmem)
  apply hcop v₀ hv₀nz
  intro j hj
  rw [linForm_dvd_prod_iff hv₀nz]
  have hdj := hall j hj
  rw [linForm_dvd_prod_iff hu] at hdj
  obtain ⟨qw, hqw, cj, hcj⟩ := hdj
  rw [List.mem_map] at hqw
  obtain ⟨w, hw, rfl⟩ := hqw
  have hwB := (hT0B j hj w hw).1
  have hqeq : quotMap W ((cj * c₀⁻¹) • v₀ - w) = 0 := by
    rw [map_sub, map_smul, ← hc₀, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀nz, mul_one, hcj,
      sub_self]
  have hmemW : (cj * c₀⁻¹) • v₀ - w ∈ W := (quotMap_eq_zero_iff W _).mp hqeq
  have hmemB : (cj * c₀⁻¹) • v₀ - w ∈ B := B.sub_mem (B.smul_mem _ hv₀B) hwB
  have hzero : (cj * c₀⁻¹) • v₀ - w = 0 := by
    have hmem : (cj * c₀⁻¹) • v₀ - w ∈ W ⊓ B := ⟨hmemW, hmemB⟩
    rw [hWB] at hmem
    exact (Submodule.mem_bot 𝔽).mp hmem
  exact ⟨w, hw, cj * c₀⁻¹, sub_eq_zero.mp hzero⟩

/-- Helper lifting the `Q`-factorization invariant past cancelling a common factor list `G`
modulo `s.W`. -/
private theorem lift_Q_after_cancel {n k d : Nat} {C : SPSCircuit 𝔽 n k d}
    {B : Submodule 𝔽 (Fin n → 𝔽)} (s : InnerState C B)
    (G : List (Fin n → 𝔽)) (hG_notW : ∀ g ∈ G, g ∉ s.W)
    (hG_prod_ne : evalModSpan s.W (G.map linForm).prod ≠ 0)
    (L' : Fin k → List (Fin n → 𝔽)) (α' : Fin k → 𝔽)
    (hprod_factor : ∀ j ∈ s.M,
      evalModSpan s.W (MvPolynomial.C (s.α j) * ((s.L j).map linForm).prod) =
        evalModSpan s.W (G.map linForm).prod *
          evalModSpan s.W (MvPolynomial.C (α' j) * ((L' j).map linForm).prod))
    {M' : Finset (Fin k)} (hM's : M' ⊆ s.M) (hM'ne : M'.Nonempty)
    (T0 : Fin k → List (Fin n → 𝔽)) (c0 : Fin k → 𝔽)
    (hc0 : ∀ j ∈ M', c0 j ≠ 0)
    (hT0B : ∀ j ∈ M', ∀ v ∈ T0 j, v ∈ B ∧ v ≠ 0)
    (hcop : ∀ v : Fin n → 𝔽, v ≠ 0 → ¬ ∀ j ∈ M', linForm v ∣ ((T0 j).map linForm).prod)
    (hH : ∃ H : List (Fin n → 𝔽), (∀ h ∈ H, h ≠ 0) ∧
      ∀ j ∈ M', evalGate (C j) =
        (H.map linForm).prod * (MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod)) :
    ∃ Q' : MvPolynomial (Fin (n - Module.finrank 𝔽 s.W)) 𝔽, Q' ≠ 0 ∧
      ∀ j ∈ M',
        evalModSpan s.W (MvPolynomial.C (α' j) * ((L' j).map linForm).prod) =
          Q' * evalModSpan s.W (MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod) := by
  obtain ⟨Q, hQne, hQeq⟩ := s.hQ M' hM's hM'ne T0 c0 hc0 hT0B hcop hH
  have hG_dvd_Q : evalModSpan s.W (G.map linForm).prod ∣ Q := by
    rw [evalModSpan_prod_linForm]
    refine prod_linForm_dvd_of_coprime_family (G.map (quotMap s.W)) ?_
      (fun j => (T0 j).map (quotMap s.W))
      (projected_family_coprime_of_disjoint s.hWB hM'ne T0 hT0B hcop) Q ?_
    · intro qg hqg
      rw [List.mem_map] at hqg
      obtain ⟨g, hgG, rfl⟩ := hqg
      exact mt (quotMap_eq_zero_iff s.W g).mp (hG_notW g hgG)
    · intro j hj
      have h1 := hQeq j hj
      rw [hprod_factor j (hM's hj)] at h1
      have hGeq : evalModSpan s.W (G.map linForm).prod =
          ((G.map (quotMap s.W)).map linForm).prod := evalModSpan_prod_linForm s.W G
      have hTeq : evalModSpan s.W (MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod) =
          MvPolynomial.C (c0 j) * (((T0 j).map (quotMap s.W)).map linForm).prod := by
        rw [map_mul, evalModSpan_C, evalModSpan_prod_linForm]
      rw [hGeq, hTeq] at h1
      have hunit : IsUnit (MvPolynomial.C (c0 j) :
          MvPolynomial (Fin (n - Module.finrank 𝔽 s.W)) 𝔽) :=
        (isUnit_iff_ne_zero.mpr (hc0 j hj)).map MvPolynomial.C
      have hdvd_c : ((G.map (quotMap s.W)).map linForm).prod ∣
          MvPolynomial.C (c0 j) * (Q * (((T0 j).map (quotMap s.W)).map linForm).prod) := by
        refine ⟨evalModSpan s.W (MvPolynomial.C (α' j) * ((L' j).map linForm).prod), ?_⟩
        rw [← mul_left_comm, ← h1]
      exact hunit.dvd_mul_left.mp hdvd_c
  obtain ⟨Q', hQQ'⟩ := hG_dvd_Q
  have hQ'ne : Q' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQQ'
    exact hQne hQQ'
  refine ⟨Q', hQ'ne, fun j hj => ?_⟩
  have h1 := hQeq j hj
  rw [hprod_factor j (hM's hj), hQQ', mul_assoc] at h1
  exact mul_left_cancel₀ hG_prod_ne h1

/-- **Inner Loop Progress Theorem:** Given any `InnerState C B` for a simple minimal zero circuit
`C` (with `k ≥ 2`) and a subspace `B` that does not yet contain every linear factor of `C`, the
inner orthogonal form-ideal extraction loop terminates at a subspace `W` with `W ⊓ B = ⊥`,
`Module.finrank 𝔽 W ≤ k - 2`, and `totalPot C (B ⊔ W) < totalPot C B`. -/
theorem inner_find_progress {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (hk : 2 ≤ k) (hsimp : IsSimple C) (hmin : IsMinimal C)
    (B : Submodule 𝔽 (Fin n → 𝔽))
    (hnot_done : ¬ ∀ (i : Fin k) (v : Fin n → 𝔽), v ∈ (C i).factors → v ∈ B)
    (s : InnerState C B) :
    ∃ W : Submodule 𝔽 (Fin n → 𝔽),
      W ⊓ B = ⊥ ∧ Module.finrank 𝔽 W ≤ k - 2 ∧ totalPot C (B ⊔ W) < totalPot C B := by
  classical
  induction hm : s.M.card using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    have hMne' : s.M.Nonempty := Finset.card_pos.mp (by have := s.hM_card; omega)
    obtain ⟨j₀, hj₀⟩ := hMne'
    have hMne : s.M.Nonempty := ⟨j₀, hj₀⟩
    -- Factor out all common `s.W`-matched factors across `s.M`
    let res := removeSharedAux s.W s.M (s.L j₀) s.L
    let L' := res.1
    let G := res.2
    have hspec := removeSharedAux_spec s.W s.M (s.L j₀) s.L
    have hG_notW : ∀ g ∈ G, g ∉ s.W := fun g hg => s.hL_notW j₀ hj₀ g (hspec.2.1 g hg)
    have hG_prod_ne : evalModSpan s.W (G.map linForm).prod ≠ 0 := by
      intro h0
      rw [evalModSpan_prod_eq_zero_iff] at h0
      obtain ⟨g, hgG, hgW⟩ := h0
      exact hG_notW g hgG hgW
    have hfac_exists : ∀ j ∈ s.M, ∃ c : 𝔽, c ≠ 0 ∧
        evalModSpan s.W ((s.L j).map linForm).prod =
          MvPolynomial.C c * evalModSpan s.W (G.map linForm).prod *
            evalModSpan s.W ((L' j).map linForm).prod := hspec.2.2.1
    let cG : Fin k → 𝔽 := fun j =>
      if hj : j ∈ s.M then (hfac_exists j hj).choose else 1
    have hcG_ne : ∀ j ∈ s.M, cG j ≠ 0 := by
      intro j hj
      simp only [cG, hj, ↓reduceDIte]
      exact (hfac_exists j hj).choose_spec.1
    have hcG_eq : ∀ j ∈ s.M,
        evalModSpan s.W ((s.L j).map linForm).prod =
          MvPolynomial.C (cG j) * evalModSpan s.W (G.map linForm).prod *
            evalModSpan s.W ((L' j).map linForm).prod := by
      intro j hj
      simp only [cG, hj, ↓reduceDIte]
      exact (hfac_exists j hj).choose_spec.2
    let α' : Fin k → 𝔽 := fun j => s.α j * cG j
    have hα'_ne : ∀ j ∈ s.M, α' j ≠ 0 := fun j hj => mul_ne_zero (s.hα j hj) (hcG_ne j hj)
    have hprod_factor : ∀ j ∈ s.M,
        evalModSpan s.W (MvPolynomial.C (s.α j) * ((s.L j).map linForm).prod) =
          evalModSpan s.W (G.map linForm).prod *
            evalModSpan s.W (MvPolynomial.C (α' j) * ((L' j).map linForm).prod) := by
      intro j hj
      rw [map_mul, evalModSpan_C, map_mul, evalModSpan_C, hcG_eq j hj]
      simp only [α', map_mul]
      ring
    have hsum'_zero :
        ∑ j ∈ s.M, evalModSpan s.W (MvPolynomial.C (α' j) * ((L' j).map linForm).prod) = 0 := by
      have hmul : evalModSpan s.W (G.map linForm).prod *
          (∑ j ∈ s.M, evalModSpan s.W (MvPolynomial.C (α' j) * ((L' j).map linForm).prod)) = 0 := by
        rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun j hj => (hprod_factor j hj).symm]
        exact s.hsum_zero
      exact mul_left_cancel₀ hG_prod_ne (by simpa using hmul)
    -- Helper: lift `s.hQ` past cancelling `G` modulo `s.W`
    have hQ_after_G : ∀ (M' : Finset (Fin k)), M' ⊆ s.M → M'.Nonempty →
        ∀ (T0 : Fin k → List (Fin n → 𝔽)) (c0 : Fin k → 𝔽),
          (∀ j ∈ M', c0 j ≠ 0) →
          (∀ j ∈ M', ∀ v ∈ T0 j, v ∈ B ∧ v ≠ 0) →
          (∀ v : Fin n → 𝔽, v ≠ 0 → ¬ ∀ j ∈ M', linForm v ∣ ((T0 j).map linForm).prod) →
          (∃ H : List (Fin n → 𝔽), (∀ h ∈ H, h ≠ 0) ∧
            ∀ j ∈ M', evalGate (C j) =
              (H.map linForm).prod * (MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod)) →
          ∃ Q' : MvPolynomial (Fin (n - Module.finrank 𝔽 s.W)) 𝔽, Q' ≠ 0 ∧
            ∀ j ∈ M',
              evalModSpan s.W (MvPolynomial.C (α' j) * ((L' j).map linForm).prod) =
                Q' * evalModSpan s.W (MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod) :=
      fun _ hM's hM'ne T0 c0 hc0 hT0B hcop hH =>
        lift_Q_after_cancel s G hG_notW hG_prod_ne L' α' hprod_factor
          hM's hM'ne T0 c0 hc0 hT0B hcop hH
    -- Branch on whether any reduced gate `L' j` (`j ∈ s.M`) has a factor outside `B ⊔ s.W`
    by_cases hbranch : ∃ j ∈ s.M, ∃ w ∈ L' j, w ∉ B ⊔ s.W
    · -- Branch A: Extend `s.W` by `w ∉ B ⊔ s.W` and strictly shrink `s.M`
      obtain ⟨j_kill, hj_kill, w, hwL', hwBW⟩ := hbranch
      let W' := s.W ⊔ Submodule.span 𝔽 {w}
      have hWW' : s.W ≤ W' := le_sup_left
      obtain ⟨hW'B, hfinrank_le⟩ := orthogonal_extend s.hWB hwBW
      obtain ⟨π, hπ⟩ := evalModSpan_factors_through hWW'
      have hsum_W' :
          ∑ j ∈ s.M, evalModSpan W' (MvPolynomial.C (α' j) * ((L' j).map linForm).prod) = 0 := by
        have h1 : π (∑ j ∈ s.M, evalModSpan s.W (MvPolynomial.C (α' j) * ((L' j).map linForm).prod)) =
            0 := by rw [hsum'_zero, map_zero]
        rw [map_sum] at h1
        have hterm : ∀ j ∈ s.M,
            π (evalModSpan s.W (MvPolynomial.C (α' j) * ((L' j).map linForm).prod)) =
              evalModSpan W' (MvPolynomial.C (α' j) * ((L' j).map linForm).prod) :=
          fun j _ => AlgHom.congr_fun hπ _
        rwa [Finset.sum_congr rfl hterm] at h1
      let S' : Finset (Fin k) := s.M.filter (fun j =>
        evalModSpan W' (MvPolynomial.C (α' j) * ((L' j).map linForm).prod) ≠ 0)
      have hS'_sub : S' ⊆ s.M := Finset.filter_subset _ _
      have hj_kill_not_S' : j_kill ∉ S' := by
        simp only [S', Finset.mem_filter, not_and, Classical.not_not]
        intro _
        rw [map_mul, evalModSpan_C, (evalModSpan_prod_eq_zero_iff W' (L' j_kill)).mpr
          ⟨w, hwL', Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton w))⟩,
          mul_zero]
      have hS'_ne : S'.Nonempty := by
        obtain ⟨j_surv, hj_surv, hmult0⟩ := removeShared_no_common_factor s.W hj₀ s.L w
        refine ⟨j_surv, ?_⟩
        simp only [S', Finset.mem_filter]
        refine ⟨hj_surv, ?_⟩
        intro h0
        rw [map_mul, evalModSpan_C, mul_eq_zero, MvPolynomial.C_eq_zero,
          evalModSpan_prod_eq_zero_iff] at h0
        rcases h0 with hα0 | ⟨v, hvL', hvW'⟩
        · exact hα'_ne j_surv hj_surv hα0
        · have hv_notW : v ∉ s.W := s.hL_notW j_surv hj_surv v (hspec.1 j_surv v hvL')
          have hv_match : MatchMod s.W v w := by
            rw [Submodule.mem_sup] at hvW'
            obtain ⟨u, huW, y, hy, hvy⟩ := hvW'
            rw [Submodule.mem_span_singleton] at hy
            obtain ⟨c, rfl⟩ := hy
            refine ⟨c, ?_, ?_⟩
            · intro hc0
              rw [hc0, zero_smul, add_zero] at hvy
              exact hv_notW (hvy ▸ huW)
            · have : v - c • w = u := by rw [← hvy]; abel
              rwa [this]
          have hpos : 0 < multMod s.W (L' j_surv) w :=
            (multMod_pos_iff s.W (L' j_surv) w).mpr ⟨v, hvL', hv_match⟩
          dsimp only [L', res] at hpos
          omega
      have hsum_S' :
          ∑ j ∈ S', evalModSpan W' (MvPolynomial.C (α' j) * ((L' j).map linForm).prod) = 0 := by
        rw [← hsum_W']
        refine Finset.sum_subset hS'_sub fun j hjM hjS' => ?_
        simp only [S', Finset.mem_filter, hjM, true_and, Classical.not_not] at hjS'
        exact hjS'
      obtain ⟨M', hM'S', hM'ne, hM'0, _⟩ :=
        exists_minimal_zero_subset S'
          (fun j => evalModSpan W' (MvPolynomial.C (α' j) * ((L' j).map linForm).prod))
          hS'_ne hsum_S'
      have hM'_sub_M : M' ⊆ s.M := hM'S'.trans hS'_sub
      have hM'_card_lt : M'.card < s.M.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hM'_sub_M, ?_⟩)
        intro heq
        have : j_kill ∈ M' := heq ▸ hj_kill
        exact hj_kill_not_S' (hM'S' this)
      have hM'_card_ge2 : 2 ≤ M'.card := by
        by_contra hlt2
        have h1 : M'.card = 1 := by
          have hpos := Finset.card_pos.mpr hM'ne
          omega
        obtain ⟨j₁, rfl⟩ := Finset.card_eq_one.mp h1
        rw [Finset.sum_singleton] at hM'0
        have hj₁S' : j₁ ∈ S' := hM'S' (Finset.mem_singleton_self j₁)
        simp only [S', Finset.mem_filter] at hj₁S'
        exact hj₁S'.2 hM'0
      have hL'_notW' : ∀ j ∈ M', ∀ v ∈ L' j, v ∉ W' := by
        intro j hjM' v hvL' hvW'
        have hjS' : j ∈ S' := hM'S' hjM'
        simp only [S', Finset.mem_filter] at hjS'
        apply hjS'.2
        rw [map_mul, evalModSpan_C, (evalModSpan_prod_eq_zero_iff W' (L' j)).mpr ⟨v, hvL', hvW'⟩,
          mul_zero]
      let s' : InnerState C B :=
        { W := W'
          hWB := hW'B
          M := M'
          hM_card := hM'_card_ge2
          hdim := by
            have h1 := s.hdim
            have h2 := hM'_card_lt
            have h3 : Module.finrank 𝔽 W' ≤ Module.finrank 𝔽 s.W + 1 := hfinrank_le
            omega
          α := α'
          L := L'
          R := s.R ++ G
          hα := fun j hj => hα'_ne j (hM'_sub_M hj)
          hL_sub := fun j hj v hv => s.hL_sub j (hM'_sub_M hj) v (hspec.1 j v hv)
          hL_notW := hL'_notW'
          hsum_zero := hM'0
          hbal := fun W'' hW'W'' j hj x => by
            have hWW'' : s.W ≤ W'' := hWW'.trans hW'W''
            rw [s.hbal W'' hWW'' j (hM'_sub_M hj) x,
              hspec.2.2.2.1 W'' hWW'' j (hM'_sub_M hj) x, multMod_append, Nat.add_assoc]
          hQ := fun M'' hM''M' hM''ne T0 c0 hc0 hT0B hcop hH => by
            obtain ⟨Q', _, hQ'eq⟩ :=
              hQ_after_G M'' (Finset.Subset.trans hM''M' hM'_sub_M) hM''ne T0 c0 hc0 hT0B hcop hH
            refine ⟨π Q', ?_, fun j hj => ?_⟩
            · obtain ⟨j₁, hj₁⟩ := hM''ne
              intro hπ0
              have h1 := congrArg π (hQ'eq j₁ hj₁)
              have hcomp : π (evalModSpan s.W (MvPolynomial.C (α' j₁) * ((L' j₁).map linForm).prod)) =
                  evalModSpan W' (MvPolynomial.C (α' j₁) * ((L' j₁).map linForm).prod) :=
                AlgHom.congr_fun hπ _
              rw [hcomp] at h1
              conv_rhs at h1 => rw [map_mul, hπ0, zero_mul]
              have hj₁S' : j₁ ∈ S' := hM'S' (hM''M' hj₁)
              simp only [S', Finset.mem_filter] at hj₁S'
              exact hj₁S'.2 h1
            · have h1 := congrArg π (hQ'eq j hj)
              have hc1 : π (evalModSpan s.W (MvPolynomial.C (α' j) * ((L' j).map linForm).prod)) =
                  evalModSpan W' (MvPolynomial.C (α' j) * ((L' j).map linForm).prod) :=
                AlgHom.congr_fun hπ _
              have hc2 : π (evalModSpan s.W (MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod)) =
                  evalModSpan W' (MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod) :=
                AlgHom.congr_fun hπ _
              rw [hc1] at h1
              conv_rhs at h1 => rw [map_mul, hc2]
              exact h1 }
      exact ih s'.M.card (hm ▸ hM'_card_lt) s' rfl
    · -- Branch B: Every surviving factor in `L' j` (`j ∈ s.M`) lies in `B ⊔ s.W`
      push Not at hbranch
      have hmult_ab : ∀ a ∈ s.M, ∀ b ∈ s.M, ∀ v : Fin n → 𝔽, v ∉ B ⊔ s.W →
          multMod s.W (C a).factors v = multMod s.W (C b).factors v := by
        intro a ha b hb v hvBW
        have hzero_L' : ∀ j ∈ s.M, multMod s.W (L' j) v = 0 := by
          intro j hj
          by_contra hne
          obtain ⟨u, huL', huv⟩ := (multMod_pos_iff s.W (L' j) v).mp (Nat.pos_of_ne_zero hne)
          have huBW : u ∈ B ⊔ s.W := hbranch j hj u huL'
          obtain ⟨c, hc, huvW⟩ := huv
          have hcv : c • v = u - (u - c • v) := by abel
          have hcvBW : c • v ∈ B ⊔ s.W :=
            hcv ▸ (B ⊔ s.W).sub_mem huBW (Submodule.mem_sup_right huvW)
          have hv_eq : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          exact hvBW (hv_eq ▸ (B ⊔ s.W).smul_mem c⁻¹ hcvBW)
        rw [s.hbal s.W (le_refl s.W) a ha v, s.hbal s.W (le_refl s.W) b hb v,
          hspec.2.2.2.1 s.W (le_refl s.W) a ha v, hspec.2.2.2.1 s.W (le_refl s.W) b hb v,
          hzero_L' a ha, hzero_L' b hb]
      let exactRes := removeSharedAux (⊥ : Submodule 𝔽 (Fin n → 𝔽)) s.M
        (C j₀).factors (fun j => (C j).factors)
      let T0 := exactRes.1
      let H := exactRes.2
      have hexSpec := removeSharedAux_spec (⊥ : Submodule 𝔽 (Fin n → 𝔽)) s.M
        (C j₀).factors (fun j => (C j).factors)
      have hH_nz : ∀ h ∈ H, h ≠ 0 := fun h hh => (C j₀).factors_ne_zero h (hexSpec.2.1 h hh)
      have hT0_nz : ∀ j ∈ s.M, ∀ v ∈ T0 j, v ≠ 0 := fun j _ v hv =>
        (C j).factors_ne_zero v (hexSpec.1 j v hv)
      have hT0_cop : ∀ v : Fin n → 𝔽, v ≠ 0 →
          ¬ ∀ j ∈ s.M, linForm v ∣ ((T0 j).map linForm).prod := by
        intro v hv hall
        obtain ⟨j, hj, h0⟩ := removeShared_no_common_factor (⊥ : Submodule 𝔽 (Fin n → 𝔽))
          hj₀ (fun i => (C i).factors) v
        have hdj := hall j hj
        rw [linForm_dvd_prod_iff hv] at hdj
        obtain ⟨w, hw, c, hcw⟩ := hdj
        have hcnz : c ≠ 0 := by
          intro hcz
          rw [hcz, zero_smul] at hcw
          exact hT0_nz j hj w hw hcw.symm
        have hmw : MatchMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) w v :=
          ⟨c, hcnz, by rw [← hcw, sub_self]; exact Submodule.zero_mem ⊥⟩
        have hpos : 0 < multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) (T0 j) v :=
          (multMod_pos_iff ⊥ (T0 j) v).mpr ⟨w, hw, hmw⟩
        dsimp only [T0, exactRes] at hpos
        omega
      have hex_out : ∃ a ∈ s.M, ∃ v ∈ T0 a, v ∉ B := by
        by_contra hall_inB
        push Not at hall_inB
        by_cases hMuniv : s.M = Finset.univ
        · have hH_empty : H = [] := by
            cases hH : H with
            | nil => rfl
            | cons h₀ rest =>
              exfalso
              have hh₀ : h₀ ∈ H := hH ▸ List.mem_cons_self ..
              apply hsimp h₀ (hH_nz h₀ hh₀)
              intro i
              have hiM : i ∈ s.M := hMuniv ▸ Finset.mem_univ i
              obtain ⟨c, _, heq⟩ := hexSpec.2.2.1 i hiM
              have heq_poly : ((C i).factors.map linForm).prod =
                  MvPolynomial.C c * (H.map linForm).prod * ((T0 i).map linForm).prod := by
                apply evalModSpan_bot_injective
                simpa [map_mul, evalModSpan_C] using heq
              rw [evalGate, heq_poly, hH]
              simp only [List.map_cons, List.prod_cons]
              exact ⟨MvPolynomial.C (C i).coeff * MvPolynomial.C c *
                (rest.map linForm).prod * ((T0 i).map linForm).prod, by ring⟩
          apply hnot_done
          intro i v hv
          have hiM : i ∈ s.M := hMuniv ▸ Finset.mem_univ i
          have hbal0 : multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) (C i).factors v =
              multMod ⊥ H v + multMod ⊥ (T0 i) v :=
            hexSpec.2.2.2.1 ⊥ (le_refl ⊥) i hiM v
          rw [hH_empty, multMod_nil, zero_add] at hbal0
          have hpos : 0 < multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) (T0 i) v := by
            rw [← hbal0]
            exact (multMod_pos_iff ⊥ (C i).factors v).mpr ⟨v, hv, matchMod_refl ⊥ v⟩
          obtain ⟨w, hwT0, hwv⟩ := (multMod_pos_iff ⊥ (T0 i) v).mp hpos
          obtain ⟨c, hc, hwc⟩ := hwv
          have hwv_eq : w = c • v := sub_eq_zero.mp ((Submodule.mem_bot 𝔽).mp hwc)
          have hv_eq : v = c⁻¹ • w := by rw [hwv_eq, smul_smul, inv_mul_cancel₀ hc, one_smul]
          exact hv_eq ▸ B.smul_mem c⁻¹ (hall_inB i hiM w hwT0)
        · let c0 : Fin k → 𝔽 := fun j =>
            if hj : j ∈ s.M then (C j).coeff * (hexSpec.2.2.1 j hj).choose else 1
          have hc0_ne : ∀ j ∈ s.M, c0 j ≠ 0 := by
            intro j hj
            simp only [c0, hj, ↓reduceDIte]
            exact mul_ne_zero (minimal_gate_coeff_ne_zero C hk hmin j)
              (hexSpec.2.2.1 j hj).choose_spec.1
          have hH_fac : ∀ j ∈ s.M, evalGate (C j) =
              (H.map linForm).prod * (MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod) := by
            intro j hj
            have heq := (hexSpec.2.2.1 j hj).choose_spec.2
            have heq_poly : ((C j).factors.map linForm).prod =
                MvPolynomial.C (hexSpec.2.2.1 j hj).choose * (H.map linForm).prod *
                  ((T0 j).map linForm).prod := by
              apply evalModSpan_bot_injective
              simpa [map_mul, evalModSpan_C] using heq
            rw [evalGate, heq_poly]
            simp only [c0, hj, ↓reduceDIte, map_mul]
            ring
          obtain ⟨Q', hQ'ne, hQ'eq⟩ :=
            hQ_after_G s.M (Finset.Subset.refl _) hMne T0 c0 hc0_ne
              (fun j hj v hv => ⟨hall_inB j hj v hv, hT0_nz j hj v hv⟩)
              hT0_cop ⟨H, hH_nz, hH_fac⟩
          have hsum_T0_modW :
              evalModSpan s.W (∑ j ∈ s.M, MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod) = 0 := by
            have hmul : Q' * evalModSpan s.W
                (∑ j ∈ s.M, MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod) = 0 := by
              rw [map_sum, Finset.mul_sum]
              rw [Finset.sum_congr rfl fun j hj => (hQ'eq j hj).symm]
              exact hsum'_zero
            exact mul_left_cancel₀ hQ'ne (by simpa using hmul)
          have hsum_memB :
              (∑ j ∈ s.M, MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod) ∈
                subalgebraOfSubspace B := by
            refine Subalgebra.sum_mem _ fun j hj => ?_
            refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (c0 j)) ?_
            have hT0jB : ∀ v ∈ T0 j, v ∈ B := fun v hv => hall_inB j hj v hv
            generalize T0 j = L at hT0jB
            induction L with
            | nil => exact Subalgebra.one_mem _
            | cons v rest ihL =>
              simp only [List.map_cons, List.prod_cons]
              exact Subalgebra.mul_mem _
                (Algebra.subset_adjoin ⟨v, hT0jB v (List.mem_cons.mpr (Or.inl rfl)), rfl⟩)
                (ihL (fun w hw => hT0jB w (List.mem_cons_of_mem v hw)))
          have hsum_T0_zero :
              ∑ j ∈ s.M, MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod = 0 :=
            evalModSpan_injective_on_subalgebra s.W B s.hWB hsum_memB hsum_T0_modW
          have hsum_C_zero : ∑ j ∈ s.M, evalGate (C j) = 0 := by
            calc
              ∑ j ∈ s.M, evalGate (C j)
                  = ∑ j ∈ s.M, (H.map linForm).prod *
                      (MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod) :=
                    Finset.sum_congr rfl hH_fac
              _ = (H.map linForm).prod *
                    ∑ j ∈ s.M, MvPolynomial.C (c0 j) * ((T0 j).map linForm).prod :=
                    (Finset.mul_sum ..).symm
              _ = 0 := by rw [hsum_T0_zero, mul_zero]
          exact hmin s.M hMne hMuniv hsum_C_zero
      obtain ⟨a, haM, v, hvT0a, hv_notB⟩ := hex_out
      obtain ⟨b, hbM, hT0b0⟩ := removeShared_no_common_factor (⊥ : Submodule 𝔽 (Fin n → 𝔽))
        hj₀ (fun i => (C i).factors) v
      have hT0a_pos : 0 < multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) (T0 a) v :=
        (multMod_pos_iff ⊥ (T0 a) v).mpr ⟨v, hvT0a, matchMod_refl ⊥ v⟩
      have hlt_mult : multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) (C b).factors v <
          multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) (C a).factors v := by
        have hba : multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) (C a).factors v =
            multMod ⊥ H v + multMod ⊥ (T0 a) v := hexSpec.2.2.2.1 ⊥ (le_refl ⊥) a haM v
        have hbb : multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) (C b).factors v =
            multMod ⊥ H v + multMod ⊥ (T0 b) v := hexSpec.2.2.2.1 ⊥ (le_refl ⊥) b hbM v
        change multMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) (T0 b) v = 0 at hT0b0
        omega
      have hab_ne : a ≠ b := by
        intro heq
        subst heq
        omega
      have hW_dim : Module.finrank 𝔽 s.W ≤ k - 2 := by
        have := s.hdim
        have := s.hM_card
        omega
      refine ⟨s.W, s.hWB, hW_dim, ?_⟩
      rcases lt_or_gt_of_ne hab_ne with hab | hba
      · refine totalPot_lt_of_pair_lt C le_sup_left hab ?_
        refine pairPot_strict_dec_of_orthogonal_matching C s.hWB (hmult_ab a haM b hbM) (Or.inl ?_)
        intro hall
        have hpos := coprimeParts_multMod_bot_pos_fst (C a).factors (C b).factors v hlt_mult
        obtain ⟨u, hu, huv⟩ := (multMod_pos_iff ⊥ _ v).mp hpos
        obtain ⟨c, hc, huv0⟩ := huv
        have huB : u ∈ B := hall u hu
        have hu_eq : u = c • v := sub_eq_zero.mp ((Submodule.mem_bot 𝔽).mp huv0)
        have hv_eq : v = c⁻¹ • u := by rw [hu_eq, smul_smul, inv_mul_cancel₀ hc, one_smul]
        exact hv_notB (hv_eq ▸ B.smul_mem c⁻¹ huB)
      · refine totalPot_lt_of_pair_lt C le_sup_left hba ?_
        refine pairPot_strict_dec_of_orthogonal_matching C s.hWB (hmult_ab b hbM a haM) (Or.inr ?_)
        intro hall
        have hpos := coprimeParts_multMod_bot_pos_snd (C b).factors (C a).factors v hlt_mult
        obtain ⟨u, hu, huv⟩ := (multMod_pos_iff ⊥ _ v).mp hpos
        obtain ⟨c, hc, huv0⟩ := huv
        have huB : u ∈ B := hall u hu
        have hu_eq : u = c • v := sub_eq_zero.mp ((Submodule.mem_bot 𝔽).mp huv0)
        have hv_eq : v = c⁻¹ • u := by rw [hu_eq, smul_smul, inv_mul_cancel₀ hc, one_smul]
        exact hv_notB (hv_eq ▸ B.smul_mem c⁻¹ huB)

end InnerLoop

/-! ## Section 4: Outer Spanning Procedure and the `O(k³ log d)` & Sharp `k = 3` Rank Bounds -/

section OuterSpanning

/-- **Saxena–Seshadhri Outer Spanning Procedure:** Starting from any subspace `B`, iteratively
extending `B` by orthogonal form-ideals `W` (each of dimension at most `k - 2` and strictly
decreasing `totalPot C B`) produces a final subspace `B_final` containing every linear factor of
`C` with `finrank B_final ≤ finrank B + (k - 2) * totalPot C B`. -/
theorem ss11_spanning_exists_subspace {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (hk : 2 ≤ k) (hzero : IsZero C) (hsimp : IsSimple C) (hmin : IsMinimal C)
    (B : Submodule 𝔽 (Fin n → 𝔽)) :
    ∃ B_final : Submodule 𝔽 (Fin n → 𝔽),
      (∀ (i : Fin k) (v : Fin n → 𝔽), v ∈ (C i).factors → v ∈ B_final) ∧
      Module.finrank 𝔽 B_final ≤ Module.finrank 𝔽 B + (k - 2) * totalPot C B := by
  induction hp : totalPot C B using Nat.strong_induction_on generalizing B with
  | _ p ih =>
    by_cases hdone : ∀ (i : Fin k) (v : Fin n → 𝔽), v ∈ (C i).factors → v ∈ B
    · exact ⟨B, hdone, Nat.le_add_right _ _⟩
    · obtain ⟨W, _, hWdim, hpot_lt⟩ :=
        inner_find_progress C hk hsimp hmin B hdone (innerInit C hk hzero hmin B)
      obtain ⟨B_final, hfinal, hdim_final⟩ :=
        ih (totalPot C (B ⊔ W)) (hp ▸ hpot_lt) (B ⊔ W) rfl
      have hsup_dim : Module.finrank 𝔽 (B ⊔ W : Submodule 𝔽 (Fin n → 𝔽)) ≤
          Module.finrank 𝔽 B + Module.finrank 𝔽 W := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq B W
        omega
      refine ⟨B_final, hfinal, ?_⟩
      have h1 : totalPot C (B ⊔ W) + 1 ≤ p := hp ▸ hpot_lt
      calc
        Module.finrank 𝔽 B_final
            ≤ Module.finrank 𝔽 (B ⊔ W : Submodule 𝔽 (Fin n → 𝔽)) +
                (k - 2) * totalPot C (B ⊔ W) := hdim_final
        _ ≤ Module.finrank 𝔽 B + (k - 2) + (k - 2) * totalPot C (B ⊔ W) := by omega
        _ = Module.finrank 𝔽 B + (k - 2) * (totalPot C (B ⊔ W) + 1) := by ring
        _ ≤ Module.finrank 𝔽 B + (k - 2) * p :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (k - 2) h1) _

/-- **Exact Saxena–Seshadhri (2011) Rank Bound (Arbitrary Field `𝔽`):** Every simple minimal zero
`ΣΠΣ(k, d)` circuit (`k ≥ 2`) over ANY field `𝔽` has rank at most
`(k - 2) * (k * (k - 1) / 2) * (Nat.log 2 d + 2)`. -/
theorem ss11_rank_bound_exact {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (hk : 2 ≤ k) (hzero : IsZero C) (hsimp : IsSimple C) (hmin : IsMinimal C) :
    circuitRank C ≤ (k - 2) * (k * (k - 1) / 2) * (Nat.log 2 d + 2) := by
  obtain ⟨B_final, hfinal, hdim⟩ :=
    ss11_spanning_exists_subspace C hk hzero hsimp hmin (⊥ : Submodule 𝔽 (Fin n → 𝔽))
  have hbot : Module.finrank 𝔽 (⊥ : Submodule 𝔽 (Fin n → 𝔽)) = 0 := finrank_bot 𝔽 _
  rw [hbot, zero_add] at hdim
  calc
    circuitRank C ≤ Module.finrank 𝔽 B_final := circuitRank_le_of_factors_subset C B_final hfinal
    _ ≤ (k - 2) * totalPot C ⊥ := hdim
    _ ≤ (k - 2) * ((k * (k - 1) / 2) * (Nat.log 2 d + 2)) :=
      Nat.mul_le_mul_left (k - 2) (totalPot_le_init C ⊥)
    _ = (k - 2) * (k * (k - 1) / 2) * (Nat.log 2 d + 2) := by ring

/-- **Clean Cubic `O(k³ log d)` Saxena–Seshadhri (2011) Rank Bound (Arbitrary Field `𝔽`):**
For every field `𝔽`, `k ≥ 2`, and `d ≥ 1`, every simple minimal zero `ΣΠΣ(k, d)` circuit `C`
satisfies `circuitRank C ≤ k ^ 3 * (Nat.log 2 d + 1)`. -/
theorem ss11_rank_bound_cubic {n k d : Nat} (C : SPSCircuit 𝔽 n k d)
    (hk : 2 ≤ k) (hzero : IsZero C) (hsimp : IsSimple C) (hmin : IsMinimal C) :
    circuitRank C ≤ k ^ 3 * (Nat.log 2 d + 1) := by
  have hexact := ss11_rank_bound_exact C hk hzero hsimp hmin
  have hle : (k - 2) * (k * (k - 1) / 2) * (Nat.log 2 d + 2) ≤ k ^ 3 * (Nat.log 2 d + 1) := by
    have h1 : 2 * (k * (k - 1) / 2) ≤ k * (k - 1) := Nat.mul_div_le (k * (k - 1)) 2
    have h2 : (k - 2) * (k * (k - 1)) ≤ k ^ 3 := by
      have hk1 : k - 2 ≤ k := Nat.sub_le k 2
      have hk2 : k - 1 ≤ k := Nat.sub_le k 1
      calc
        (k - 2) * (k * (k - 1)) ≤ k * (k * k) :=
          Nat.mul_le_mul hk1 (Nat.mul_le_mul_left k hk2)
        _ = k ^ 3 := by ring
    have h3 : 2 * ((k - 2) * (k * (k - 1) / 2)) ≤ k ^ 3 := by
      calc
        2 * ((k - 2) * (k * (k - 1) / 2))
            = (k - 2) * (2 * (k * (k - 1) / 2)) := by ring
        _ ≤ (k - 2) * (k * (k - 1)) := Nat.mul_le_mul_left (k - 2) h1
        _ ≤ k ^ 3 := h2
    have hL : Nat.log 2 d + 2 ≤ 2 * (Nat.log 2 d + 1) := by omega
    calc
      (k - 2) * (k * (k - 1) / 2) * (Nat.log 2 d + 2)
          ≤ (k - 2) * (k * (k - 1) / 2) * (2 * (Nat.log 2 d + 1)) :=
            Nat.mul_le_mul_left _ hL
      _ = 2 * ((k - 2) * (k * (k - 1) / 2)) * (Nat.log 2 d + 1) := by ring
      _ ≤ k ^ 3 * (Nat.log 2 d + 1) := Nat.mul_le_mul_right _ h3
  exact hexact.trans hle

/-- **Two-Gate Residual Rank Lemma:** If two nonzero multiplication gates `T₁, T₂` have sum
`evalGate T₁ + evalGate T₂ ∈ subalgebraOfSubspace B` and `evalGate T₁ + evalGate T₂ ≠ 0`, then all
factors of `T₁` and `T₂` outside `B` lie in a single projective class modulo `B` (so adding at most
`1` vector to `B` spans all factors of both gates). -/
theorem two_gate_subalgebra_rank_le_one {n d : Nat} {T₁ T₂ : ProdGate 𝔽 n d}
    {B : Submodule 𝔽 (Fin n → 𝔽)}
    (hmem : evalGate T₁ + evalGate T₂ ∈ subalgebraOfSubspace B)
    (hne : evalGate T₁ + evalGate T₂ ≠ 0) :
    ∀ u ∈ T₁.factors, u ∉ B → ∀ v ∈ T₂.factors, v ∉ B → MatchMod B u v := by
  intro u hu huB v hv hvB
  by_contra hnot
  have hdisj : Submodule.span 𝔽 {u, v} ⊓ B = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxuv, hxB⟩
    have hxuv' : x ∈ Submodule.span 𝔽 {u, v} := hxuv
    rw [Submodule.mem_span_pair] at hxuv'
    obtain ⟨a, b, rfl⟩ := hxuv'
    by_cases ha : a = 0
    · simp only [ha, zero_smul, zero_add] at hxB ⊢
      by_cases hb : b = 0
      · simp [hb]
      · exfalso
        have hv_eq : v = b⁻¹ • (b • v) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        exact hvB (hv_eq ▸ B.smul_mem b⁻¹ hxB)
    · by_cases hb : b = 0
      · simp only [hb, zero_smul, add_zero] at hxB ⊢
        exfalso
        have hu_eq : u = a⁻¹ • (a • u) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        exact huB (hu_eq ▸ B.smul_mem a⁻¹ hxB)
      · exfalso
        apply hnot
        refine ⟨-(a⁻¹ * b), neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero ha) hb), ?_⟩
        have hcomb : u - (-(a⁻¹ * b)) • v = a⁻¹ • (a • u + b • v) := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, smul_smul, neg_smul, sub_neg_eq_add]
        exact hcomb ▸ B.smul_mem a⁻¹ hxB
  have hzero : evalModSpan (Submodule.span 𝔽 {u, v}) (evalGate T₁ + evalGate T₂) = 0 := by
    rw [map_add]
    have h1 : evalModSpan (Submodule.span 𝔽 {u, v}) (evalGate T₁) = 0 :=
      (evalModSpan_evalGate_eq_zero_iff _ T₁).mpr
        (Or.inr ⟨u, hu, Submodule.subset_span (Set.mem_insert u {v})⟩)
    have h2 : evalModSpan (Submodule.span 𝔽 {u, v}) (evalGate T₂) = 0 :=
      (evalModSpan_evalGate_eq_zero_iff _ T₂).mpr
        (Or.inr ⟨v, hv, Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩)
    rw [h1, h2, add_zero]
  exact hne (evalModSpan_injective_on_subalgebra (Submodule.span 𝔽 {u, v}) B hdisj hmem hzero)

/-- **Exact Sharp `k = 3` Rank Bound (`circuitRank C ≤ Nat.log 2 d + 2`):** Every simple minimal
zero `ΣΠΣ(3, d)` circuit over ANY field `𝔽` has rank at most `Nat.log 2 d + 2`, matching the `𝔽₂`
additive-polynomial lower bound to the exact additive constant `+2`. -/
theorem ss11_rank_bound_k3_sharp {n d : Nat} (C : SPSCircuit 𝔽 n 3 d)
    (hzero : IsZero C) (hsimp : IsSimple C) (hmin : IsMinimal C) :
    circuitRank C ≤ Nat.log 2 d + 2 := by
  classical
  have hk : 2 ≤ 3 := by omega
  have hc0 : (C 0).coeff ≠ 0 := minimal_gate_coeff_ne_zero C hk hmin 0
  have hc1 : (C 1).coeff ≠ 0 := minimal_gate_coeff_ne_zero C hk hmin 1
  have hc2 : (C 2).coeff ≠ 0 := minimal_gate_coeff_ne_zero C hk hmin 2
  -- If gate 0 has no factors, every gate has no factors and rank = 0
  cases h0 : (C 0).factors with
  | nil =>
    have hle : circuitRank C ≤ Module.finrank 𝔽 (⊥ : Submodule 𝔽 (Fin n → 𝔽)) := by
      refine circuitRank_le_of_factors_subset C ⊥ fun i v hv => ?_
      have hlen : (C i).factors.length = 0 := by
        rw [← minimal_zero_all_same_degree C hzero hmin 0 i, h0]
        rfl
      rw [List.length_eq_zero_iff.mp hlen] at hv
      cases hv
    rw [finrank_bot] at hle
    omega
  | cons ℓ₀ rest₀ =>
    -- Every factor `ℓ ∈ (C 0).factors` gives a complete ideal matching between `C 1` and `C 2`
    have hcop12 : ∀ u ∈ (C 1).factors, ∀ v ∈ (C 2).factors,
        ¬ MatchMod (⊥ : Submodule 𝔽 (Fin n → 𝔽)) u v := by
      intro u hu v hv ⟨c, hc, huv⟩
      have hu_eq : u = c • v := sub_eq_zero.mp ((Submodule.mem_bot 𝔽).mp huv)
      have hv_nz : v ≠ 0 := (C 2).factors_ne_zero v hv
      have hd1 : linForm v ∣ evalGate (C 1) :=
        (linForm_dvd_evalGate_iff hv_nz hc1).mpr ⟨u, hu, c, hc, hu_eq.symm⟩
      have hd2 : linForm v ∣ evalGate (C 2) :=
        (linForm_dvd_evalGate_iff hv_nz hc2).mpr ⟨v, hv, 1, one_ne_zero, one_smul 𝔽 v⟩
      have hd0 : linForm v ∣ evalGate (C 0) := by
        have hsum : evalGate (C 0) + evalGate (C 1) + evalGate (C 2) = 0 := by
          have hz := hzero
          rw [IsZero, evalPoly, Fin.sum_univ_three] at hz
          exact hz
        have h0eq : evalGate (C 0) = -(evalGate (C 1) + evalGate (C 2)) :=
          eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hsum)
        rw [h0eq]
        exact (dvd_add hd1 hd2).neg_right
      apply hsimp v hv_nz
      intro i
      fin_cases i
      · exact hd0
      · exact hd1
      · exact hd2
    have hmatch_mod_ℓ : ∀ ℓ ∈ (C 0).factors,
        IdealMatching (Submodule.span 𝔽 {ℓ}) (C 1).factors (C 2).factors := by
      intro ℓ hℓ
      have hℓnz : ℓ ≠ 0 := (C 0).factors_ne_zero ℓ hℓ
      have ha : evalModSpan (Submodule.span 𝔽 {ℓ}) (evalGate (C 1)) ≠ 0 := by
        intro h10
        rw [← linForm_dvd_iff_evalModSpan_eq_zero] at h10
        have hsum : evalGate (C 0) + evalGate (C 1) + evalGate (C 2) = 0 := by
          have hz := hzero
          rw [IsZero, evalPoly, Fin.sum_univ_three] at hz
          exact hz
        have hd0 : linForm ℓ ∣ evalGate (C 0) :=
          (linForm_dvd_evalGate_iff hℓnz hc0).mpr ⟨ℓ, hℓ, 1, one_ne_zero, one_smul 𝔽 ℓ⟩
        have hd2 : linForm ℓ ∣ evalGate (C 2) := by
          have h2eq : evalGate (C 2) = -(evalGate (C 0) + evalGate (C 1)) :=
            eq_neg_of_add_eq_zero_right hsum
          rw [h2eq]
          exact (dvd_add hd0 h10).neg_right
        apply hsimp ℓ hℓnz
        intro i
        fin_cases i
        · exact hd0
        · exact h10
        · exact hd2
      have hkill : ∀ i : Fin 3, i ≠ 1 → i ≠ 2 →
          evalModSpan (Submodule.span 𝔽 {ℓ}) (evalGate (C i)) = 0 := by
        intro i hi1 hi2
        have hi0 : i = 0 := by omega
        subst hi0
        exact (evalModSpan_evalGate_eq_zero_iff _ (C 0)).mpr
          (Or.inr ⟨ℓ, hℓ, Submodule.subset_span (Set.mem_singleton ℓ)⟩)
      exact (ss11_two_gate_matching_mod_ideal C hzero (Submodule.span 𝔽 {ℓ})
        (by decide : (1 : Fin 3) ≠ 2) hkill ha).2
    -- Start with `B₁ := span {ℓ₀}`: `classesOutside B₁ (C 1) = classesOutside B₁ (C 2)`
    let B₁ : Submodule 𝔽 (Fin n → 𝔽) := Submodule.span 𝔽 {ℓ₀}
    have hℓ₀_mem : ℓ₀ ∈ (C 0).factors := h0 ▸ List.mem_cons_self ..
    have heq₁ : classesOutside B₁ (C 1).factors = classesOutside B₁ (C 2).factors := by
      have hm := hmatch_mod_ℓ ℓ₀ hℓ₀_mem
      have hmult : ∀ v : Fin n → 𝔽, v ∉ B₁ →
          multMod B₁ (C 1).factors v = multMod B₁ (C 2).factors v :=
        fun v _ => multMod_eq_of_idealMatching hm v
      have hdisj : B₁ ⊓ (⊥ : Submodule 𝔽 (Fin n → 𝔽)) = ⊥ := by simp
      have hhalve := ss11_class_halving_of_orthogonal_matching ⊥ B₁ hdisj hcop12 (by simpa using hmult)
      simpa using hhalve.1
    -- Inductive halving loop
    have hloop : ∀ (B : Submodule 𝔽 (Fin n → 𝔽)),
        classesOutside B (C 1).factors = classesOutside B (C 2).factors →
        ∃ B_final : Submodule 𝔽 (Fin n → 𝔽),
          (∀ (i : Fin 3) (v : Fin n → 𝔽), v ∈ (C i).factors → v ∈ B_final) ∧
          Module.finrank 𝔽 B_final ≤
            Module.finrank 𝔽 B +
              (if (classesOutside B (C 1).factors).card = 0 then 0
               else Nat.log 2 (classesOutside B (C 1).factors).card + 1) := by
      intro B hBeq
      induction hc : (classesOutside B (C 1).factors).card using Nat.strong_induction_on
          generalizing B with
      | _ c ih =>
        by_cases hc0_card : (classesOutside B (C 1).factors).card = 0
        · have he1 : classesOutside B (C 1).factors = ∅ := Finset.card_eq_zero.mp hc0_card
          have he2 : classesOutside B (C 2).factors = ∅ := hBeq ▸ he1
          have h1B : ∀ v ∈ (C 1).factors, v ∈ B := (classesOutside_eq_empty_iff B _).mp he1
          have h2B : ∀ v ∈ (C 2).factors, v ∈ B := (classesOutside_eq_empty_iff B _).mp he2
          have h0B : ∀ v ∈ (C 0).factors, v ∈ B := by
            have hsum : evalGate (C 0) + evalGate (C 1) + evalGate (C 2) = 0 := by
              have hz := hzero
              rw [IsZero, evalPoly, Fin.sum_univ_three] at hz
              exact hz
            have h0eq : evalGate (C 0) = -(evalGate (C 1) + evalGate (C 2)) :=
              eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hsum)
            have hmem0 : evalGate (C 0) ∈ subalgebraOfSubspace B := by
              rw [h0eq]
              exact Subalgebra.neg_mem _ (Subalgebra.add_mem _
                (evalGate_mem_subalgebraOfSubspace h1B) (evalGate_mem_subalgebraOfSubspace h2B))
            exact factors_mem_of_evalGate_mem_subalgebra hc0 hmem0
          refine ⟨B, fun i v hv => ?_, by simp⟩
          fin_cases i
          · exact h0B v hv
          · exact h1B v hv
          · exact h2B v hv
        · by_cases h0_all : ∀ ℓ ∈ (C 0).factors, ℓ ∈ B
          · have hsum : evalGate (C 0) + evalGate (C 1) + evalGate (C 2) = 0 := by
              have hz := hzero
              rw [IsZero, evalPoly, Fin.sum_univ_three] at hz
              exact hz
            have h12eq : evalGate (C 1) + evalGate (C 2) = -evalGate (C 0) :=
              eq_neg_of_add_eq_zero_right (by rw [← add_assoc]; exact hsum)
            have hmem12 : evalGate (C 1) + evalGate (C 2) ∈ subalgebraOfSubspace B := by
              rw [h12eq]
              exact Subalgebra.neg_mem _ (evalGate_mem_subalgebraOfSubspace h0_all)
            have hne12 : evalGate (C 1) + evalGate (C 2) ≠ 0 := by
              rw [h12eq, neg_ne_zero]
              exact mt (evalGate_eq_zero_iff (C 0)).mp hc0
            have hne_set : (classesOutside B (C 1).factors).Nonempty :=
              Finset.card_pos.mp (Nat.pos_of_ne_zero hc0_card)
            obtain ⟨P₀, hP₀⟩ := hne_set
            obtain ⟨u₀, hu₀1, hu₀B, _⟩ := (mem_classesOutside_iff B (C 1).factors P₀).mp hP₀
            let B' : Submodule 𝔽 (Fin n → 𝔽) := B ⊔ Submodule.span 𝔽 {u₀}
            have h12_in : ∀ v ∈ (C 2).factors, v ∈ B' := by
              intro v hv2
              by_cases hvB : v ∈ B
              · exact Submodule.mem_sup_left hvB
              · have hm := two_gate_subalgebra_rank_le_one hmem12 hne12 u₀ hu₀1 hu₀B v hv2 hvB
                obtain ⟨α, hα, huvB⟩ := hm
                have hαv : α • v = u₀ - (u₀ - α • v) := by abel
                have hαv' : α • v ∈ B' :=
                  hαv ▸ B'.sub_mem
                    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton u₀)))
                    (Submodule.mem_sup_left huvB)
                have hv_eq : v = α⁻¹ • (α • v) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
                exact hv_eq ▸ B'.smul_mem α⁻¹ hαv'
            have he2' : classesOutside B' (C 2).factors = ∅ :=
              (classesOutside_eq_empty_iff B' _).mpr h12_in
            have he1' : classesOutside B' (C 1).factors = ∅ :=
              (classesOutside_eq_mono (le_sup_left : B ≤ B') hBeq).trans he2'
            have h1_in : ∀ v ∈ (C 1).factors, v ∈ B' := (classesOutside_eq_empty_iff B' _).mp he1'
            have hdim' : Module.finrank 𝔽 B' ≤ Module.finrank 𝔽 B + 1 := by
              have h1 := Submodule.finrank_sup_add_finrank_inf_eq B (Submodule.span 𝔽 {u₀})
              have h2 := finrank_span_singleton_le_one (𝔽 := 𝔽) u₀
              dsimp only [B']
              omega
            have hc_ne0 : c ≠ 0 := hc ▸ hc0_card
            refine ⟨B', fun i v hv => ?_, by simp only [hc_ne0, ↓reduceIte]; omega⟩
            fin_cases i
            · exact Submodule.mem_sup_left (h0_all v hv)
            · exact h1_in v hv
            · exact h12_in v hv
          · push Not at h0_all
            obtain ⟨ℓ, hℓ0, hℓB⟩ := h0_all
            let W : Submodule 𝔽 (Fin n → 𝔽) := Submodule.span 𝔽 {ℓ}
            have hWB : W ⊓ B = ⊥ := by
              have h := (orthogonal_extend (B := B) (W := ⊥) (by simp) (by simpa using hℓB)).1
              simpa [W] using h
            have hmℓ := hmatch_mod_ℓ ℓ hℓ0
            have hmult : ∀ v : Fin n → 𝔽, v ∉ B ⊔ W →
                multMod W (C 1).factors v = multMod W (C 2).factors v :=
              fun v _ => multMod_eq_of_idealMatching hmℓ v
            have hhalve := ss11_class_halving_of_orthogonal_matching B W hWB hcop12 hmult
            have h2le : 2 * (classesOutside (B ⊔ W) (C 1).factors).card ≤
                (classesOutside B (C 1).factors).card := hhalve.2 hBeq
            have hlt : (classesOutside (B ⊔ W) (C 1).factors).card < c := by omega
            obtain ⟨B_final, hfinal, hdim_final⟩ :=
              ih (classesOutside (B ⊔ W) (C 1).factors).card hlt (B ⊔ W) hhalve.1 rfl
            have hdim_BW : Module.finrank 𝔽 (B ⊔ W : Submodule 𝔽 (Fin n → 𝔽)) ≤
                Module.finrank 𝔽 B + 1 := by
              have h1 := Submodule.finrank_sup_add_finrank_inf_eq B W
              have h2 : Module.finrank 𝔽 W ≤ 1 := finrank_span_singleton_le_one (𝔽 := 𝔽) ℓ
              omega
            refine ⟨B_final, hfinal, ?_⟩
            have hc_ne0 : c ≠ 0 := hc ▸ hc0_card
            simp only [hc_ne0, ↓reduceIte]
            by_cases hc'_card : (classesOutside (B ⊔ W) (C 1).factors).card = 0
            · simp only [hc'_card, ↓reduceIte, add_zero] at hdim_final
              omega
            · simp only [hc'_card, ↓reduceIte] at hdim_final
              have hpos' : 0 < (classesOutside (B ⊔ W) (C 1).factors).card :=
                Nat.pos_of_ne_zero hc'_card
              have hlog_le : Nat.log 2 (classesOutside (B ⊔ W) (C 1).factors).card + 1 ≤
                  Nat.log 2 c := by
                rw [← hc]
                have h1 : Nat.log 2 (classesOutside (B ⊔ W) (C 1).factors).card + 1 =
                    Nat.log 2 (2 * (classesOutside (B ⊔ W) (C 1).factors).card) := by
                  rw [mul_comm, Nat.log_mul_base (by omega) (Nat.ne_of_gt hpos')]
                rw [h1]
                exact Nat.log_mono_right h2le
              omega
    obtain ⟨B_final, hfinal, hdim_final⟩ := hloop B₁ heq₁
    have hcard_le_d : (classesOutside B₁ (C 1).factors).card ≤ d :=
      (classesOutside_card_le B₁ _).trans (C 1).factors_len_le
    have hB₁_dim : Module.finrank 𝔽 B₁ ≤ 1 := finrank_span_singleton_le_one ℓ₀
    have hrank_le : circuitRank C ≤ Module.finrank 𝔽 B_final :=
      circuitRank_le_of_factors_subset C B_final hfinal
    split_ifs at hdim_final with hcard0
    · omega
    · have hlog := Nat.log_mono_right (b := 2) hcard_le_d
      omega

end OuterSpanning

end PNP.SS11
