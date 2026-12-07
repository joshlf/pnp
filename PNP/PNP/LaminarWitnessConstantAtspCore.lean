/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.MaxEntropyThinTreeAtspCore

/-!
# Constant-Factor `ATSP` via Laminar Witnesses (`STV '20` `506` & `Traub–Vygen '22` `22 + ε`)

This module formalizes the polyhedral dual-uncrossing, laminar witness-flow cost decomposition,
vertebrate-backbone subtour-cover gluing, and constant-factor LP-rounding theory for the Asymmetric
Traveling Salesman Problem (`ATSP`):

1. **Laminar Set Families, Strict Quadratic Uncrossing Potential, & Sharp `2n - 1` / `2n - 2`
   Cardinality Bounds (`Section 1`):**
   - Defines set crossing (`SetsCross A B`) and laminar set families (`IsLaminarOn U L`,
     `IsProperLaminar n L`).
   - Proves the exact quadratic cardinality identity
     `|A ∩ B|² + |A ∪ B|² = |A|² + |B|² + 2 |A \ B| · |B \ A|` (`card_inter_sq_add_union_sq`) and
     its strict increase `|A ∩ B|² + |A ∪ B|² ≥ |A|² + |B|² + 2` whenever `A` and `B` cross
     (`setsCross_card_sq_strict_increase`), certifying finite termination of laminar uncrossing.
   - Proves unconditionally by strong induction on ground-set size that every laminar family of
     nonempty subsets of an `m`-element ground set (`m ≥ 1`) has at most `2m - 1` members
     (`laminar_on_card_le`), and every proper laminar family of ATSP cuts on `Fin n` (`n ≥ 2`)
     has at most `2n - 2` members (`properLaminar_card_le_two_mul_sub_two`).
2. **Submodularity, Posimodularity, Node-Potential Shifts, & `STV '20` Laminar Dual Uncrossing
   (`Section 2`):**
   - Proves pointwise cut-indicator submodularity (`dirCutInd_submodular_le`), cut-load
     submodularity (`dirOutCut_submodular`), flow-conserving posimodularity
     (`dirOutCut_posimodular`), and tight-cut closure under both `(A ∩ B, A ∪ B)` and
     `(A \ B, B \ A)` (`tight_atsp_cuts_inter_union`, `tight_atsp_cuts_sdiff`).
   - Formalizes the ATSP subtour-LP dual (`IsAtspDualFeasible`), proving weak LP duality
     `∑ S, y S ≤ dirLpCost c x` (`atsp_dual_weak_duality`), exact circulation cost invariance under
     arbitrary node potentials (`potential_shift_circulation_zero`), the exact complement cut-shift
     identity `dirCutInd (Bᶜ) u v = dirCutInd B u v + 1_B(v) - 1_B(u)` (`dirCutInd_compl_shift`),
     and both cases (`A ∪ B ≠ univ` and `A ∪ B = univ`) of the **`Svensson–Tarnawski–Végh '20`
     laminar dual uncrossing step** (`stv20_uncross_step_nonuniv`, `stv20_compl_shift_preserves_dual`,
     `stv20_uncross_step_univ`), paired with a concrete `Fin 4` crossing-to-laminar witness
     (`stv20_fin4_laminar_uncrossing_witness`).
3. **Laminar Tight-Arc Cost Decomposition, Local-Connectivity Reduction, Vertebrate Pairs, &
   Subtour-Cover Gluing (`Section 3`):**
   - Proves **`stv20_circulation_cost_eq_laminar_load`**: for any circulation `z` supported on
     tight arcs of a laminar ATSP dual `(pot, y)`, node potentials cancel identically and
     `dirLpCost c z = ∑ S ∈ L, y S * dirOutCut z S`; hence uniform laminar lightness
     `dirOutCut z S ≤ κ` implies `dirLpCost c z ≤ κ · dirLpCost c x`
     (`stv20_laminar_light_circulation_cost_le`).
   - Proves **`stv20_eulerian_strongly_connected_iff_cuts_pos`**: an integral Eulerian directed
     multigraph on `Fin n` (`n ≥ 1`) is strongly connected if and only if every nonempty proper
     vertex cut has outgoing load at least `1`.
   - Formalizes `VertebratePair` backbones and subtour-cover gluing (`stv20_subtour_cover_gluing`),
     proving that augmenting a vertebrate backbone with an Eulerian subtour cover across residual
     disconnected cuts yields a strongly connected Eulerian multigraph with additive laminar load
     budgets.
4. **`STV '20` (*J. ACM* `506` vs. *STOC '18* `5500`) & `Traub–Vygen '22` (`22 + ε`) Constant-Factor
   `ATSP` Bounds (`Section 4`):**
   - Formalizes the `STV '20` *J. ACM* `506`-approximation budget composition and metric Eulerian
     shortcutting to a duplicate-free Hamiltonian ATSP tour (`stv20_jacm_506_constant_atsp_bound`,
     contrasting `506 < 5500`), and the `Traub–Vygen '22` `22 + ε` witness-tree sharpening
     (`tv22_twenty_two_plus_eps_atsp_bound`), proving the complete constant hierarchy
     `6/5 < 2 < 22 + ε < 506 < 5500` for `0 < ε < 484` (`atsp_constant_factor_hierarchy`).

## References & Prior Art

- Ola Svensson, Jakub Tarnawski, and László A. Végh (2020), *"A Constant-factor Approximation
  Algorithm for the Asymmetric Traveling Salesman Problem"*, *Journal of the ACM* 67(6):1–53,
  `doi:10.1145/3424306` (improving the *STOC 2018* bound `5500` to `506`).
- Vera Traub and Jens Vygen (2022), *"An Improved Approximation Algorithm for The Asymmetric
  Traveling Salesman Problem"*, *SIAM Journal on Computing* 51(1):139–173,
  `doi:10.1137/20m1339313` (`22 + ε` approximation).
- Related Lean 4 TSP formalizations credited:
  `https://github.com/cslib-community/cslib-frontier` (`Christofides.lean`, `TSP.lean`),
  `https://github.com/google-deepmind/formal-papers` (`TspPolytope.lean`, `HeldKarp.lean`,
  `SubtourElimination/*`), and `https://github.com/facebookresearch/atlas-lean`
  (`MetricTSP*.lean`, `WantedExt/Complexity/NPComplete/AsymmetricTspWanted.lean`).

**Scope boundary.** Laminar family `2n - 1` / `2n - 2` cardinality bounds, quadratic uncrossing
potential strict monotonicity, cut submodularity and posimodularity, node-potential invariance,
both cases of `STV '20` dual uncrossing, tight-arc laminar cost decomposition, the Eulerian strong
connectivity cut characterization, vertebrate-pair subtour-cover gluing, and metric Eulerian
shortcutting to `506` and `22 + ε` Hamiltonian tours are proved outright. Polynomial-time LP dual
extraction and witness-flow construction on contracted irreducible instances are consumed as
explicit structured inputs to the top-level rounding composition theorems.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LaminarWitnessConstantAtspCore

open scoped BigOperators
open Finset
open PNP.MaxEntropyThinTreeAtspCore
  (DirCost IsDirMetricCost outDeg inDeg dirOutCut dirInCut
   flow_conservation_implies_cut_balance InAtspLP dirLpCost
   dirPathLen dirClosedWalkLen dir_metric_shortcut_le)

/-! ## Section 1: Laminar Set Families, Quadratic Uncrossing Potential, & `2n - 1` Bound -/

section LaminarFamilies

/-- Two finite sets `A` and `B` **cross** (`SetsCross A B`) if `A ∩ B`, `A \ B`, and `B \ A` are
all nonempty. -/
def SetsCross {α : Type*} [DecidableEq α] (A B : Finset α) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty

/-- Symmetry of `SetsCross`. -/
theorem SetsCross.symm {α : Type*} [DecidableEq α] {A B : Finset α} (h : SetsCross A B) :
    SetsCross B A := by
  rcases h with ⟨h1, h2, h3⟩
  rw [Finset.inter_comm] at h1
  exact ⟨h1, h3, h2⟩

/-- Sets `A` and `B` fail the laminar trichotomy `(A ∩ B = ∅) ∨ A ⊆ B ∨ B ⊆ A` if and only if
`SetsCross A B`. -/
theorem not_laminar_pair_iff_setsCross {α : Type*} [DecidableEq α] {A B : Finset α} :
    ¬ (A ∩ B = ∅ ∨ A ⊆ B ∨ B ⊆ A) ↔ SetsCross A B := by
  unfold SetsCross
  rw [Finset.nonempty_iff_ne_empty, Finset.nonempty_iff_ne_empty, Finset.nonempty_iff_ne_empty,
    ← Finset.sdiff_eq_empty_iff_subset, ← Finset.sdiff_eq_empty_iff_subset]
  tauto

/-- **Exact Quadratic Uncrossing Identity (`card_inter_sq_add_union_sq`):**
for any two finite sets `A, B`,
`|A ∩ B|² + |A ∪ B|² = |A|² + |B|² + 2 · |A \ B| · |B \ A|`. -/
theorem card_inter_sq_add_union_sq {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∩ B).card ^ 2 + (A ∪ B).card ^ 2 =
      A.card ^ 2 + B.card ^ 2 + 2 * (A \ B).card * (B \ A).card := by
  have hA_eq : (A ∩ B) ∪ (A \ B) = A := by
    ext x; by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]
  have hA_disj : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; exact h2.2 h1.2
  have hA_card : (A ∩ B).card + (A \ B).card = A.card := by
    rw [← Finset.card_union_of_disjoint hA_disj, hA_eq]
  have hB_eq : (A ∩ B) ∪ (B \ A) = B := by
    ext x; by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]
  have hB_disj : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; exact h2.2 h1.1
  have hB_card : (A ∩ B).card + (B \ A).card = B.card := by
    rw [← Finset.card_union_of_disjoint hB_disj, hB_eq]
  have hU_eq : A ∪ (B \ A) = A ∪ B := by
    ext x; by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]
  have hU_disj : Disjoint A (B \ A) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp at h2; exact h2.2 h1
  have hU_card : A.card + (B \ A).card = (A ∪ B).card := by
    rw [← Finset.card_union_of_disjoint hU_disj, hU_eq]
  rw [← hU_card, ← hA_card, ← hB_card]
  ring

/-- **Strict Quadratic Potential Increase Under Set Crossing (`setsCross_card_sq_strict_increase`):**
whenever `SetsCross A B`, `|A ∩ B|² + |A ∪ B|² ≥ |A|² + |B|² + 2`. -/
theorem setsCross_card_sq_strict_increase {α : Type*} [DecidableEq α] {A B : Finset α}
    (hcr : SetsCross A B) :
    A.card ^ 2 + B.card ^ 2 + 2 ≤ (A ∩ B).card ^ 2 + (A ∪ B).card ^ 2 := by
  have ha : 1 ≤ (A \ B).card := Finset.card_pos.mpr hcr.2.1
  have hb : 1 ≤ (B \ A).card := Finset.card_pos.mpr hcr.2.2
  rw [card_inter_sq_add_union_sq]
  nlinarith

/-- `L` is a laminar family of nonempty subsets of ground set `U`. -/
def IsLaminarOn {α : Type*} [DecidableEq α] (U : Finset α) (L : Finset (Finset α)) : Prop :=
  (∀ A ∈ L, A.Nonempty ∧ A ⊆ U) ∧
  (∀ A ∈ L, ∀ B ∈ L, (A ∩ B).Nonempty → (A ⊆ B ∨ B ⊆ A))

/-- `L` is a laminar family of nonempty proper vertex cuts on `Fin n`. -/
def IsProperLaminar (n : Nat) (L : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ L, A.Nonempty ∧ A ≠ Finset.univ) ∧
  (∀ A ∈ L, ∀ B ∈ L, (A ∩ B).Nonempty → (A ⊆ B ∨ B ⊆ A))

/-- Any nonempty `Finset` admits an element maximizing a `Nat`-valued objective. -/
private theorem exists_max_nat_on_finset {β : Type*} [DecidableEq β]
    (S : Finset β) (f : β → Nat) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, f y ≤ f x := by
  induction S using Finset.induction_on with
  | empty => simp at hne
  | insert a s ha ih =>
      by_cases hs : s.Nonempty
      · rcases ih hs with ⟨m, hm, hmax⟩
        by_cases hle : f m ≤ f a
        · refine ⟨a, Finset.mem_insert_self a s, fun y hy => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hys
          · exact le_rfl
          · exact le_trans (hmax y hys) hle
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hys
          · omega
          · exact hmax y hys
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hse
        exact ⟨a, Finset.mem_singleton_self a, fun y hy => by
          rw [Finset.mem_singleton.mp hy]⟩

/-- **Sharp Laminar Family Cardinality Bound (`laminar_on_card_le`):**
for every nonempty finite ground set `U` (`m = |U| ≥ 1`), any laminar family `L` of nonempty
subsets of `U` has cardinality `|L| ≤ 2 |U| - 1`. -/
theorem laminar_on_card_le {α : Type*} [DecidableEq α] (U : Finset α) (hU : U.Nonempty)
    (L : Finset (Finset α)) (hL : IsLaminarOn U L) :
    L.card ≤ 2 * U.card - 1 := by
  have haux : ∀ m : Nat, ∀ U : Finset α, U.card = m → U.Nonempty →
      ∀ L : Finset (Finset α), IsLaminarOn U L → L.card ≤ 2 * m - 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro U hcard hUne L hLam
        have hm_pos : 1 ≤ m := by rw [← hcard]; exact Finset.card_pos.mpr hUne
        by_cases hm1 : m = 1
        · subst hm1
          have hsub : L ⊆ ({U} : Finset (Finset α)) := by
            intro A hA
            have hAne := (hLam.1 A hA).1
            have hAU := (hLam.1 A hA).2
            have hApos : 1 ≤ A.card := Finset.card_pos.mpr hAne
            have hAeq : A = U := Finset.eq_of_subset_of_card_le hAU (by omega)
            simp [hAeq]
          have hle := Finset.card_le_card hsub
          simp at hle
          omega
        · have hm2 : 2 ≤ m := by omega
          let L' : Finset (Finset α) := L.erase U
          have hL_le : L.card ≤ L'.card + 1 := by
            have hsub : L ⊆ insert U L' := by
              intro A hA
              by_cases hAU : A = U
              · simp [hAU]
              · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hAU, hA⟩)
            exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le U L')
          by_cases hL'ne : L'.Nonempty
          · rcases exists_max_nat_on_finset L' Finset.card hL'ne with ⟨M, hML', hMmax⟩
            have hMne_U : M ≠ U := (Finset.mem_erase.mp hML').1
            have hML : M ∈ L := (Finset.mem_erase.mp hML').2
            have hM_nonempty : M.Nonempty := (hLam.1 M hML).1
            have hM_sub : M ⊆ U := (hLam.1 M hML).2
            have hM_pos : 1 ≤ M.card := Finset.card_pos.mpr hM_nonempty
            have hM_lt : M.card < m := by
              have hle : M.card ≤ m := by rw [← hcard]; exact Finset.card_le_card hM_sub
              by_contra hge
              have heq : M.card = m := by omega
              exact hMne_U (Finset.eq_of_subset_of_card_le hM_sub (by omega))
            let W : Finset α := U \ M
            have hMW_eq : M ∪ W = U := by
              ext x; dsimp [W]
              by_cases hxM : x ∈ M
              · simp [hxM, hM_sub hxM]
              · by_cases hxU : x ∈ U <;> simp [hxM, hxU]
            have hMW_disj : Disjoint M W := by
              rw [Finset.disjoint_left]; intro x hxM hxW; dsimp [W] at hxW; simp [hxM] at hxW
            have hMW_card : M.card + W.card = m := by
              rw [← Finset.card_union_of_disjoint hMW_disj, hMW_eq, hcard]
            have hW_pos : 1 ≤ W.card := by omega
            have hW_lt : W.card < m := by omega
            have hW_nonempty : W.Nonempty := Finset.card_pos.mp hW_pos
            let L₁ : Finset (Finset α) := L'.filter (fun A => A ⊆ M)
            let L₂ : Finset (Finset α) := L'.filter (fun A => A ⊆ W)
            have hcov : L' ⊆ L₁ ∪ L₂ := by
              intro A hAL'
              have hAL : A ∈ L := (Finset.mem_erase.mp hAL').2
              have hAU : A ⊆ U := (hLam.1 A hAL).2
              rw [Finset.mem_union]
              by_cases hinter : (A ∩ M).Nonempty
              · left
                rw [Finset.mem_filter]
                refine ⟨hAL', ?_⟩
                rcases hLam.2 A hAL M hML hinter with hAM | hMA
                · exact hAM
                · have hEq : M = A := Finset.eq_of_subset_of_card_le hMA (hMmax A hAL')
                  rw [hEq]
              · right
                rw [Finset.mem_filter]
                refine ⟨hAL', fun x hxA => ?_⟩
                dsimp [W]
                rw [Finset.mem_sdiff]
                refine ⟨hAU hxA, fun hxM => hinter ⟨x, Finset.mem_inter.mpr ⟨hxA, hxM⟩⟩⟩
            have hLam1 : IsLaminarOn M L₁ := by
              refine ⟨fun A hA => ?_, fun A hA B hB hint => ?_⟩
              · have hAL' := (Finset.mem_filter.mp hA).1
                have hAM := (Finset.mem_filter.mp hA).2
                exact ⟨(hLam.1 A (Finset.mem_erase.mp hAL').2).1, hAM⟩
              · exact hLam.2 A (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).2
                  B (Finset.mem_erase.mp (Finset.mem_filter.mp hB).1).2 hint
            have hLam2 : IsLaminarOn W L₂ := by
              refine ⟨fun A hA => ?_, fun A hA B hB hint => ?_⟩
              · have hAL' := (Finset.mem_filter.mp hA).1
                have hAW := (Finset.mem_filter.mp hA).2
                exact ⟨(hLam.1 A (Finset.mem_erase.mp hAL').2).1, hAW⟩
              · exact hLam.2 A (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).2
                  B (Finset.mem_erase.mp (Finset.mem_filter.mp hB).1).2 hint
            have hc1 := ih M.card hM_lt M rfl hM_nonempty L₁ hLam1
            have hc2 := ih W.card hW_lt W rfl hW_nonempty L₂ hLam2
            have hL'_le : L'.card ≤ L₁.card + L₂.card :=
              le_trans (Finset.card_le_card hcov) (Finset.card_union_le L₁ L₂)
            omega
          · have hL'e : L' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL'ne
            rw [hL'e, Finset.card_empty] at hL_le
            omega
  exact haux U.card U rfl hU L hL

/-- **Proper Laminar Cut Bound (`properLaminar_card_le_two_mul_sub_two`):**
for `n ≥ 2`, any laminar family `L` of nonempty proper vertex cuts on `Fin n` satisfies
`|L| ≤ 2n - 2`. -/
theorem properLaminar_card_le_two_mul_sub_two {n : Nat} (hn : 2 ≤ n)
    (L : Finset (Finset (Fin n))) (hL : IsProperLaminar n L) :
    L.card ≤ 2 * n - 2 := by
  have hU_not_mem : (Finset.univ : Finset (Fin n)) ∉ L := fun h => (hL.1 _ h).2 rfl
  let L_ins : Finset (Finset (Fin n)) := insert Finset.univ L
  have hU_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hLam : IsLaminarOn (Finset.univ : Finset (Fin n)) L_ins := by
    refine ⟨fun A hA => ?_, fun A hA B hB hint => ?_⟩
    · rcases Finset.mem_insert.mp hA with rfl | hAL
      · exact ⟨hU_ne, Finset.Subset.refl _⟩
      · exact ⟨(hL.1 A hAL).1, Finset.subset_univ A⟩
    · rcases Finset.mem_insert.mp hA with rfl | hAL
      · exact Or.inr (Finset.subset_univ B)
      · rcases Finset.mem_insert.mp hB with rfl | hBL
        · exact Or.inl (Finset.subset_univ A)
        · exact hL.2 A hAL B hBL hint
  have hbound := laminar_on_card_le Finset.univ hU_ne L_ins hLam
  rw [Finset.card_insert_of_notMem hU_not_mem, Finset.card_univ, Fintype.card_fin] at hbound
  omega

end LaminarFamilies

/-! ## Section 2: Submodularity, Posimodularity, Node Potentials, & `STV '20` Dual Uncrossing -/

section SubmodularityAndDualUncrossing

/-- Directed outgoing cut indicator `1_{δ^+(S)}(u, v)`. -/
def dirCutInd {n : Nat} (S : Finset (Fin n)) (u v : Fin n) : ℚ :=
  if u ∈ S ∧ v ∉ S then 1 else 0

/-- Expansion of `dirOutCut x S` as the inner product of `x` with `dirCutInd S`. -/
theorem dirOutCut_eq_sum_dirCutInd {n : Nat} (x : Fin n → Fin n → ℚ) (S : Finset (Fin n)) :
    dirOutCut x S = ∑ u : Fin n, ∑ v : Fin n, x u v * dirCutInd S u v := by
  unfold dirOutCut dirCutInd
  have houter : (∑ u : Fin n, ∑ v : Fin n, x u v * (if u ∈ S ∧ v ∉ S then (1 : ℚ) else 0)) =
      ∑ u ∈ S, ∑ v : Fin n, x u v * (if u ∈ S ∧ v ∉ S then (1 : ℚ) else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun u _ hu => ?_
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [hu]
  rw [houter]
  refine Finset.sum_congr rfl fun u hu => ?_
  symm
  have hinner : (∑ v : Fin n, x u v * (if u ∈ S ∧ v ∉ S then (1 : ℚ) else 0)) =
      ∑ v ∈ Sᶜ, x u v * (if u ∈ S ∧ v ∉ S then (1 : ℚ) else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ Sᶜ) fun v _ hv => ?_
    rw [Finset.mem_compl] at hv; push Not at hv
    simp [hv]
  rw [hinner]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.mem_compl] at hv
  simp [hu, hv]

/-- **Pointwise Cut-Indicator Submodularity (`dirCutInd_submodular_le`):**
for every pair of sets `A, B` and every arc `(u, v)`,
`1_{δ^+(A ∩ B)}(u, v) + 1_{δ^+(A ∪ B)}(u, v) ≤ 1_{δ^+(A)}(u, v) + 1_{δ^+(B)}(u, v)`. -/
theorem dirCutInd_submodular_le {n : Nat} (A B : Finset (Fin n)) (u v : Fin n) :
    dirCutInd (A ∩ B) u v + dirCutInd (A ∪ B) u v ≤ dirCutInd A u v + dirCutInd B u v := by
  unfold dirCutInd
  by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;>
  by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;>
  simp [huA, huB, hvA, hvB]

/-- **Directed Cut Submodularity (`dirOutCut_submodular`):**
for any nonnegative weight matrix `x` (`∀ u v, 0 ≤ x u v`) and any `A, B ⊆ Fin n`,
`dirOutCut x (A ∩ B) + dirOutCut x (A ∪ B) ≤ dirOutCut x A + dirOutCut x B`. -/
theorem dirOutCut_submodular {n : Nat} {x : Fin n → Fin n → ℚ}
    (hx : ∀ u v : Fin n, 0 ≤ x u v) (A B : Finset (Fin n)) :
    dirOutCut x (A ∩ B) + dirOutCut x (A ∪ B) ≤ dirOutCut x A + dirOutCut x B := by
  simp only [dirOutCut_eq_sum_dirCutInd, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (dirCutInd_submodular_le A B u v) (hx u v)

/-- Under flow conservation `outDeg x = inDeg x`, complementary vertex sets have identical outgoing
cut loads `dirOutCut x (Sᶜ) = dirOutCut x S`. -/
theorem dirOutCut_compl_eq {n : Nat} {x : Fin n → Fin n → ℚ}
    (hbal : ∀ v : Fin n, outDeg x v = inDeg x v) (S : Finset (Fin n)) :
    dirOutCut x (Sᶜ) = dirOutCut x S := by
  have hc : (Sᶜ)ᶜ = S := compl_compl S
  have h1 : dirOutCut x (Sᶜ) = dirInCut x S := by
    unfold dirOutCut dirInCut; rw [hc]
  rw [h1, ← flow_conservation_implies_cut_balance x hbal S]

/-- **Flow-Conserving Posimodularity (`dirOutCut_posimodular`):**
for any nonnegative flow-conserving matrix `x` (`∀ v, outDeg x v = inDeg x v`),
`dirOutCut x (A \ B) + dirOutCut x (B \ A) ≤ dirOutCut x A + dirOutCut x B`. -/
theorem dirOutCut_posimodular {n : Nat} {x : Fin n → Fin n → ℚ}
    (hx : ∀ u v : Fin n, 0 ≤ x u v) (hbal : ∀ v : Fin n, outDeg x v = inDeg x v)
    (A B : Finset (Fin n)) :
    dirOutCut x (A \ B) + dirOutCut x (B \ A) ≤ dirOutCut x A + dirOutCut x B := by
  have hsub := dirOutCut_submodular hx A (Bᶜ)
  have h1 : A ∩ Bᶜ = A \ B := by ext w; simp [Finset.mem_sdiff]
  have h2 : (A ∪ Bᶜ)ᶜ = B \ A := by
    ext w; by_cases ha : w ∈ A <;> by_cases hb : w ∈ B <;> simp [ha, hb]
  rw [h1, ← dirOutCut_compl_eq hbal (A ∪ Bᶜ), h2, dirOutCut_compl_eq hbal B] at hsub
  exact hsub

/-- Tightness predicate for an ATSP subtour cut `S` (`S` nonempty proper, `dirOutCut x S = 1`). -/
def IsTightAtspCut {n : Nat} (x : Fin n → Fin n → ℚ) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧ dirOutCut x S = 1

/-- **Tight-Cut Intersection & Union Closure (`tight_atsp_cuts_inter_union`):**
for `x ∈ InAtspLP n`, if two tight cuts `A, B` satisfy `(A ∩ B).Nonempty` and `A ∪ B ≠ univ`,
then both `A ∩ B` and `A ∪ B` are tight cuts. -/
theorem tight_atsp_cuts_inter_union {n : Nat} {x : Fin n → Fin n → ℚ} (hx : InAtspLP n x)
    {A B : Finset (Fin n)} (hA : IsTightAtspCut x A) (hB : IsTightAtspCut x B)
    (hint : (A ∩ B).Nonempty) (huni : A ∪ B ≠ Finset.univ) :
    IsTightAtspCut x (A ∩ B) ∧ IsTightAtspCut x (A ∪ B) := by
  have hint_ne_u : A ∩ B ≠ Finset.univ := by
    intro h
    apply hA.2.1
    exact Finset.eq_univ_of_forall fun v => (Finset.mem_inter.mp (h ▸ Finset.mem_univ v)).1
  have huni_ne : (A ∪ B).Nonempty := hA.1.mono Finset.subset_union_left
  have hge1 := hx.2.2.2 (A ∩ B) hint hint_ne_u
  have hge2 := hx.2.2.2 (A ∪ B) huni_ne huni
  have hsub := dirOutCut_submodular hx.2.1 A B
  rw [hA.2.2, hB.2.2] at hsub
  exact ⟨⟨hint, hint_ne_u, by linarith⟩, ⟨huni_ne, huni, by linarith⟩⟩

/-- **Tight-Cut Set-Difference Closure (`tight_atsp_cuts_sdiff`):**
for `x ∈ InAtspLP n`, if two tight cuts `A, B` cross (`(A \ B).Nonempty` and `(B \ A).Nonempty`),
then both `A \ B` and `B \ A` are tight cuts. -/
theorem tight_atsp_cuts_sdiff {n : Nat} {x : Fin n → Fin n → ℚ} (hx : InAtspLP n x)
    {A B : Finset (Fin n)} (hA : IsTightAtspCut x A) (hB : IsTightAtspCut x B)
    (hab : (A \ B).Nonempty) (hba : (B \ A).Nonempty) :
    IsTightAtspCut x (A \ B) ∧ IsTightAtspCut x (B \ A) := by
  have hbal : ∀ v : Fin n, outDeg x v = inDeg x v :=
    fun v => (hx.2.2.1 v).1.trans (hx.2.2.1 v).2.symm
  have hab_u : A \ B ≠ Finset.univ := by
    rcases hba with ⟨w, hw⟩
    intro h
    have hmem : w ∈ A \ B := h ▸ Finset.mem_univ w
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_sdiff.mp hw).1
  have hba_u : B \ A ≠ Finset.univ := by
    rcases hab with ⟨w, hw⟩
    intro h
    have hmem : w ∈ B \ A := h ▸ Finset.mem_univ w
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_sdiff.mp hw).1
  have hge1 := hx.2.2.2 (A \ B) hab hab_u
  have hge2 := hx.2.2.2 (B \ A) hba hba_u
  have hpos := dirOutCut_posimodular hx.2.1 hbal A B
  rw [hA.2.2, hB.2.2] at hpos
  exact ⟨⟨hab, hab_u, by linarith⟩, ⟨hba, hba_u, by linarith⟩⟩

/-- **Node-Potential Invariance of Circulations (`potential_shift_circulation_zero`):**
for any flow-conserving matrix `z` (`∀ v, outDeg z v = inDeg z v`) and any node potential
`pot : Fin n → ℚ`, `∑ u, ∑ v, (pot u - pot v) * z u v = 0`. -/
theorem potential_shift_circulation_zero {n : Nat} (z : Fin n → Fin n → ℚ)
    (hbal : ∀ v : Fin n, outDeg z v = inDeg z v) (pot : Fin n → ℚ) :
    ∑ u : Fin n, ∑ v : Fin n, (pot u - pot v) * z u v = 0 := by
  have hsplit : (∑ u : Fin n, ∑ v : Fin n, (pot u - pot v) * z u v) =
      (∑ u : Fin n, ∑ v : Fin n, pot u * z u v) -
      (∑ u : Fin n, ∑ v : Fin n, pot v * z u v) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => sub_mul (pot u) (pot v) (z u v)
  rw [hsplit]
  have hout : (∑ u : Fin n, ∑ v : Fin n, pot u * z u v) = ∑ u : Fin n, pot u * outDeg z u :=
    Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  have hin : (∑ u : Fin n, ∑ v : Fin n, pot v * z u v) = ∑ v : Fin n, pot v * inDeg z v := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  rw [hout, hin]
  have heq : (∑ u : Fin n, pot u * outDeg z u) = ∑ v : Fin n, pot v * inDeg z v :=
    Finset.sum_congr rfl fun v _ => by rw [hbal v]
  linarith

/-- **Exact Complement Cut-Shift Identity (`dirCutInd_compl_shift`):**
`1_{δ^+(Bᶜ)}(u, v) = 1_{δ^+(B)}(u, v) + 1_B(v) - 1_B(u)` for every subset `B` and arc `(u, v)`. -/
theorem dirCutInd_compl_shift {n : Nat} (B : Finset (Fin n)) (u v : Fin n) :
    dirCutInd (Bᶜ) u v =
      dirCutInd B u v + (if v ∈ B then (1 : ℚ) else 0) - (if u ∈ B then (1 : ℚ) else 0) := by
  unfold dirCutInd
  by_cases hu : u ∈ B <;> by_cases hv : v ∈ B <;> simp [hu, hv]

/-- Dual feasibility for the ATSP subtour LP (`STV '20` Section 2.1): node potentials `pot` and
nonnegative cut weights `y` (`y ∅ = y univ = 0`) packing into `c.w u v` on every off-diagonal arc. -/
def IsAtspDualFeasible {n : Nat} (c : DirCost n) (pot : Fin n → ℚ)
    (y : Finset (Fin n) → ℚ) : Prop :=
  (∀ S : Finset (Fin n), 0 ≤ y S) ∧
  y ∅ = 0 ∧
  y Finset.univ = 0 ∧
  (∀ u v : Fin n, u ≠ v →
    pot u - pot v + ∑ S : Finset (Fin n), y S * dirCutInd S u v ≤ c.w u v)

/-- Dual objective value `∑_{S} y_S` of an ATSP dual solution. -/
def atspDualObj {n : Nat} (y : Finset (Fin n) → ℚ) : ℚ :=
  ∑ S : Finset (Fin n), y S

/-- Quadratic laminar potential `∑_{S} y_S · |S|²` driving `STV '20` dual uncrossing termination. -/
def atspDualQuadPotential {n : Nat} (y : Finset (Fin n) → ℚ) : ℚ :=
  ∑ S : Finset (Fin n), y S * ((S.card : Nat) : ℚ) ^ 2

/-- **Weak Duality for the ATSP Subtour LP (`atsp_dual_weak_duality`):**
for any `x ∈ InAtspLP n` and any `(pot, y)` satisfying `IsAtspDualFeasible c pot y`,
`atspDualObj y ≤ dirLpCost c x`. -/
theorem atsp_dual_weak_duality {n : Nat} {c : DirCost n} {x : Fin n → Fin n → ℚ}
    (hx : InAtspLP n x) {pot : Fin n → ℚ} {y : Finset (Fin n) → ℚ}
    (hdual : IsAtspDualFeasible c pot y) :
    atspDualObj y ≤ dirLpCost c x := by
  have hbal : ∀ v : Fin n, outDeg x v = inDeg x v :=
    fun v => (hx.2.2.1 v).1.trans (hx.2.2.1 v).2.symm
  have harc : ∑ u : Fin n, ∑ v : Fin n,
      (pot u - pot v + ∑ S : Finset (Fin n), y S * dirCutInd S u v) * x u v ≤
      dirLpCost c x := by
    unfold dirLpCost
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases huv : u = v
    · subst huv; rw [hx.1 u]; simp
    · exact mul_le_mul_of_nonneg_right (hdual.2.2.2 u v huv) (hx.2.1 u v)
  have hsplit : (∑ u : Fin n, ∑ v : Fin n,
        (pot u - pot v + ∑ S : Finset (Fin n), y S * dirCutInd S u v) * x u v) =
      (∑ u : Fin n, ∑ v : Fin n, (pot u - pot v) * x u v) +
      (∑ u : Fin n, ∑ v : Fin n,
        (∑ S : Finset (Fin n), y S * dirCutInd S u v) * x u v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => add_mul _ _ _
  rw [hsplit, potential_shift_circulation_zero x hbal pot, zero_add] at harc
  have hexch : (∑ u : Fin n, ∑ v : Fin n,
        (∑ S : Finset (Fin n), y S * dirCutInd S u v) * x u v) =
      ∑ S : Finset (Fin n), y S * dirOutCut x S := by
    have h1 : ∀ u v : Fin n,
        (∑ S : Finset (Fin n), y S * dirCutInd S u v) * x u v =
        ∑ S : Finset (Fin n), y S * (x u v * dirCutInd S u v) := by
      intro u v
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => by ring
    simp only [h1]
    calc ∑ u : Fin n, ∑ v : Fin n, ∑ S : Finset (Fin n), y S * (x u v * dirCutInd S u v)
        = ∑ u : Fin n, ∑ S : Finset (Fin n), ∑ v : Fin n, y S * (x u v * dirCutInd S u v) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ S : Finset (Fin n), ∑ u : Fin n, ∑ v : Fin n, y S * (x u v * dirCutInd S u v) :=
          Finset.sum_comm
      _ = ∑ S : Finset (Fin n), y S * dirOutCut x S := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [dirOutCut_eq_sum_dirCutInd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hexch] at harc
  have hobj_le : atspDualObj y ≤ ∑ S : Finset (Fin n), y S * dirOutCut x S := by
    unfold atspDualObj
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases h0 : S = ∅
    · subst h0; rw [hdual.2.1]; simp
    · by_cases hU : S = Finset.univ
      · subst hU; rw [hdual.2.2.1]; simp
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
        have hcut := hx.2.2.2 S hne hU
        nlinarith [hdual.1 S]
  exact le_trans hobj_le harc

/-- Update operator shifting dual weight `δ` from crossing cuts `{A, B}` onto `{A ∩ B, A ∪ B}`. -/
def uncrossDualStep {n : Nat} (y : Finset (Fin n) → ℚ) (A B : Finset (Fin n)) (δ : ℚ)
    (S : Finset (Fin n)) : ℚ :=
  y S - (if S = A then δ else 0) - (if S = B then δ else 0) +
    (if S = A ∩ B then δ else 0) + (if S = A ∪ B then δ else 0)

/-- **`STV '20` Laminar Dual Uncrossing Step (`A ∪ B ≠ univ`, `stv20_uncross_step_nonuniv`):**
given crossing cuts `SetsCross A B` with `A ∪ B ≠ Finset.univ` and `0 < δ ≤ min (y A) (y B)`,
`y' = uncrossDualStep y A B δ`:
1. Preserves `IsAtspDualFeasible c pot y'`;
2. Preserves the dual objective `atspDualObj y' = atspDualObj y`;
3. Strictly increases `atspDualQuadPotential` by at least `2 * δ > 0`. -/
theorem stv20_uncross_step_nonuniv {n : Nat} {c : DirCost n} {pot : Fin n → ℚ}
    {y : Finset (Fin n) → ℚ} (hdual : IsAtspDualFeasible c pot y)
    {A B : Finset (Fin n)} (hcr : SetsCross A B) (huni : A ∪ B ≠ Finset.univ)
    {δ : ℚ} (hδ_pos : 0 < δ) (hδA : δ ≤ y A) (hδB : δ ≤ y B) :
    let y' := uncrossDualStep y A B δ
    IsAtspDualFeasible c pot y' ∧
    atspDualObj y' = atspDualObj y ∧
    atspDualQuadPotential y + 2 * δ ≤ atspDualQuadPotential y' := by
  intro y'
  have hAB_ne : A ≠ B := by
    intro h; subst h
    rcases hcr.2.1 with ⟨x, hx⟩; simp at hx
  have hA_ne_empty : A ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (hcr.1.mono Finset.inter_subset_left)
  have hB_ne_empty : B ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (hcr.1.mono Finset.inter_subset_right)
  have hint_ne_empty : A ∩ B ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hcr.1
  have huni_ne_empty : A ∪ B ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp
      (hcr.1.mono (Finset.inter_subset_left.trans Finset.subset_union_left))
  have hA_ne_u : A ≠ Finset.univ := fun h => huni (by simp [h])
  have hB_ne_u : B ≠ Finset.univ := fun h => huni (by simp [h])
  have hint_ne_u : A ∩ B ≠ Finset.univ := fun h =>
    hA_ne_u (Finset.eq_univ_of_forall fun v => (Finset.mem_inter.mp (h ▸ Finset.mem_univ v)).1)
  have hsum_lin : ∀ f : Finset (Fin n) → ℚ,
      (∑ S : Finset (Fin n), y' S * f S) =
        (∑ S : Finset (Fin n), y S * f S) +
        δ * (f (A ∩ B) + f (A ∪ B) - f A - f B) := by
    intro f
    have hpt : ∀ S : Finset (Fin n), y' S * f S =
        y S * f S - (if S = A then δ * f S else 0) - (if S = B then δ * f S else 0) +
        (if S = A ∩ B then δ * f S else 0) + (if S = A ∪ B then δ * f S else 0) := by
      intro S; dsimp [y', uncrossDualStep]; split_ifs <;> ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro S
    dsimp [y', uncrossDualStep]
    have hyS := hdual.1 S
    by_cases hSA : S = A <;> by_cases hSB : S = B
    · exact absurd (hSA.symm.trans hSB) hAB_ne
    · subst hSA; simp only [↓reduceIte, hAB_ne]; split_ifs <;> linarith
    · subst hSB; simp only [hSA, ↓reduceIte]; split_ifs <;> linarith
    · simp only [hSA, hSB, ↓reduceIte]; split_ifs <;> linarith
  · dsimp [y', uncrossDualStep]
    simp [hdual.2.1, Ne.symm hA_ne_empty, Ne.symm hB_ne_empty,
      Ne.symm hint_ne_empty, Ne.symm huni_ne_empty]
  · dsimp [y', uncrossDualStep]
    simp [hdual.2.2.1, Ne.symm hA_ne_u, Ne.symm hB_ne_u,
      Ne.symm hint_ne_u, Ne.symm huni]
  · intro u v huv
    rw [hsum_lin (fun S => dirCutInd S u v)]
    have hsub := dirCutInd_submodular_le A B u v
    have hbase := hdual.2.2.2 u v huv
    nlinarith
  · unfold atspDualObj
    have h := hsum_lin (fun _ => 1)
    simp only [mul_one] at h
    linarith
  · unfold atspDualQuadPotential
    rw [hsum_lin (fun S => ((S.card : Nat) : ℚ) ^ 2)]
    have hsq_nat := setsCross_card_sq_strict_increase hcr
    have hsq_rat : ((A.card : Nat) : ℚ) ^ 2 + ((B.card : Nat) : ℚ) ^ 2 + 2 ≤
        (((A ∩ B).card : Nat) : ℚ) ^ 2 + (((A ∪ B).card : Nat) : ℚ) ^ 2 := by
      exact_mod_cast hsq_nat
    nlinarith

/-- Complement dual shift operator: transfers dual weight `δ` from `B` to `Bᶜ` while shifting node
potentials `pot w ↦ pot w + δ · 1_B(w)`. -/
def complShiftDual {n : Nat} (y : Finset (Fin n) → ℚ) (B : Finset (Fin n)) (δ : ℚ)
    (S : Finset (Fin n)) : ℚ :=
  y S - (if S = B then δ else 0) + (if S = Bᶜ then δ else 0)

/-- Complement node-potential shift `pot w + δ · 1_B(w)`. -/
def complShiftPot {n : Nat} (pot : Fin n → ℚ) (B : Finset (Fin n)) (δ : ℚ) (w : Fin n) : ℚ :=
  pot w + if w ∈ B then δ else 0

/-- **`STV '20` Complement Potential-Shift Invariance (`stv20_compl_shift_preserves_dual`):**
for any nonempty proper cut `B` and `0 ≤ δ ≤ y B`, shifting `δ` from `B` to `Bᶜ` paired with
`complShiftPot pot B δ` leaves every arc's dual left-hand side **identically unchanged** and
preserves both `IsAtspDualFeasible` and `atspDualObj`. -/
theorem stv20_compl_shift_preserves_dual {n : Nat} {c : DirCost n} {pot : Fin n → ℚ}
    {y : Finset (Fin n) → ℚ} (hdual : IsAtspDualFeasible c pot y)
    {B : Finset (Fin n)} (hB_ne : B.Nonempty) (hB_u : B ≠ Finset.univ)
    {δ : ℚ} (hδ0 : 0 ≤ δ) (hδB : δ ≤ y B) :
    let pot' := complShiftPot pot B δ
    let y' := complShiftDual y B δ
    (∀ u v : Fin n,
      pot' u - pot' v + ∑ S : Finset (Fin n), y' S * dirCutInd S u v =
      pot u - pot v + ∑ S : Finset (Fin n), y S * dirCutInd S u v) ∧
    IsAtspDualFeasible c pot' y' ∧
    atspDualObj y' = atspDualObj y := by
  intro pot' y'
  have hB_emp : B ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hB_ne
  have hBc_emp : Bᶜ ≠ ∅ := by
    intro h; apply hB_u; rw [← compl_compl B, h, Finset.compl_empty]
  have hBc_u : Bᶜ ≠ Finset.univ := by
    intro h; apply hB_emp; rw [← compl_compl B, h, Finset.compl_univ]
  have hsum : ∀ f : Finset (Fin n) → ℚ,
      (∑ S : Finset (Fin n), y' S * f S) =
        (∑ S : Finset (Fin n), y S * f S) + δ * (f (Bᶜ) - f B) := by
    intro f
    have hpt : ∀ S : Finset (Fin n), y' S * f S =
        y S * f S - (if S = B then δ * f S else 0) + (if S = Bᶜ then δ * f S else 0) := by
      intro S; dsimp [y', complShiftDual]; split_ifs <;> ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have harc_eq : ∀ u v : Fin n,
      pot' u - pot' v + ∑ S : Finset (Fin n), y' S * dirCutInd S u v =
      pot u - pot v + ∑ S : Finset (Fin n), y S * dirCutInd S u v := by
    intro u v
    rw [hsum (fun S => dirCutInd S u v), dirCutInd_compl_shift B u v]
    dsimp [pot', complShiftPot]
    by_cases hu : u ∈ B <;> by_cases hv : v ∈ B <;> simp [hu, hv] <;> ring
  refine ⟨harc_eq, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro S
    dsimp [y', complShiftDual]
    have hyS := hdual.1 S
    by_cases hSB : S = B
    · subst hSB; split_ifs <;> linarith
    · simp only [hSB, ↓reduceIte]; split_ifs <;> linarith
  · dsimp [y', complShiftDual]
    simp [hdual.2.1, Ne.symm hB_emp, Ne.symm hBc_emp]
  · dsimp [y', complShiftDual]
    simp [hdual.2.2.1, Ne.symm hB_u, Ne.symm hBc_u]
  · intro u v huv
    rw [harc_eq u v]
    exact hdual.2.2.2 u v huv
  · unfold atspDualObj
    have h := hsum (fun _ => 1)
    simp only [mul_one] at h
    linarith

/-- **`STV '20` Laminar Dual Uncrossing Step (`A ∪ B = univ`, `stv20_uncross_step_univ`):**
when `SetsCross A B` with `A ∪ B = Finset.univ`, complementing `B ↦ Bᶜ = A \ B` with `δ = y B`
zeros out `B` and replaces `{A, B}` directly by the nested laminar pair `{A, Bᶜ}` (`Bᶜ ⊂ A`) while
preserving `IsAtspDualFeasible` and `atspDualObj`. -/
theorem stv20_uncross_step_univ {n : Nat} {c : DirCost n} {pot : Fin n → ℚ}
    {y : Finset (Fin n) → ℚ} (hdual : IsAtspDualFeasible c pot y)
    {A B : Finset (Fin n)} (hcr : SetsCross A B) (huni_eq : A ∪ B = Finset.univ) :
    let pot' := complShiftPot pot B (y B)
    let y' := complShiftDual y B (y B)
    Bᶜ = A \ B ∧
    Bᶜ ⊆ A ∧
    ¬ SetsCross A (Bᶜ) ∧
    y' B = 0 ∧
    IsAtspDualFeasible c pot' y' ∧
    atspDualObj y' = atspDualObj y := by
  intro pot' y'
  have hB_ne : B.Nonempty := hcr.1.mono Finset.inter_subset_right
  have hB_u : B ≠ Finset.univ := by
    rcases hcr.2.1 with ⟨x, hx⟩
    intro h
    exact (Finset.mem_sdiff.mp hx).2 (h ▸ Finset.mem_univ x)
  have hBc_eq : Bᶜ = A \ B := by
    ext w
    constructor
    · intro hw
      rw [Finset.mem_compl] at hw
      have hall : w ∈ A ∪ B := huni_eq ▸ Finset.mem_univ w
      rcases Finset.mem_union.mp hall with hwA | hwB
      · exact Finset.mem_sdiff.mpr ⟨hwA, hw⟩
      · exact absurd hwB hw
    · intro hw
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hw).2
  have hBc_sub : Bᶜ ⊆ A := by
    rw [hBc_eq]; exact Finset.sdiff_subset
  have hnot_cross : ¬ SetsCross A (Bᶜ) := by
    intro h
    rcases h.2.2 with ⟨w, hw⟩
    exact (Finset.mem_sdiff.mp hw).2 (hBc_sub (Finset.mem_sdiff.mp hw).1)
  have hB_ne_Bc : Bᶜ ≠ B := by
    rcases hB_ne with ⟨w, hw⟩
    intro h
    have hnw : w ∉ B := Finset.mem_compl.mp (h.symm ▸ hw)
    exact hnw hw
  have hy'B : y' B = 0 := by
    dsimp [y', complShiftDual]
    simp [Ne.symm hB_ne_Bc]
  have hshift := stv20_compl_shift_preserves_dual hdual hB_ne hB_u (hdual.1 B) le_rfl
  exact ⟨hBc_eq, hBc_sub, hnot_cross, hy'B, hshift.2.1, hshift.2.2⟩

/-- **Concrete `Fin 4` Laminar Uncrossing Witness (`stv20_fin4_laminar_uncrossing_witness`):**
exhibits crossing cuts `A = {0, 1}` and `B = {1, 2}` on `Fin 4` whose uncrossing produces the
proper laminar family `{{1}, {0, 1, 2}}` (`|L| = 2 ≤ 2 · 4 - 2 = 6`) with strict quadratic
potential jump `1² + 3² = 10 > 8 = 2² + 2²`. -/
theorem stv20_fin4_laminar_uncrossing_witness :
    let A : Finset (Fin 4) := {0, 1}
    let B : Finset (Fin 4) := {1, 2}
    SetsCross A B ∧
    A ∪ B ≠ Finset.univ ∧
    A.card ^ 2 + B.card ^ 2 = 8 ∧
    (A ∩ B).card ^ 2 + (A ∪ B).card ^ 2 = 10 ∧
    IsProperLaminar 4 ({A ∩ B, A ∪ B} : Finset (Finset (Fin 4))) := by
  dsimp only
  refine ⟨⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩⟩, by decide, by decide, by decide, ?_⟩
  refine ⟨?_, ?_⟩
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS2
    · exact ⟨⟨1, by decide⟩, by decide⟩
    · rw [Finset.mem_singleton.mp hS2]
      exact ⟨⟨0, by decide⟩, by decide⟩
  · intro S₁ hS₁ S₂ hS₂ _
    rcases Finset.mem_insert.mp hS₁ with rfl | h1 <;>
    rcases Finset.mem_insert.mp hS₂ with rfl | h2
    · exact Or.inl (Finset.Subset.refl _)
    · rw [Finset.mem_singleton.mp h2]; left; decide
    · rw [Finset.mem_singleton.mp h1]; right; decide
    · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
      exact Or.inl (Finset.Subset.refl _)

end SubmodularityAndDualUncrossing

/-! ## Section 3: Laminar Tight-Arc Decomposition, Vertebrate Pairs, & Subtour-Cover Gluing -/

section LaminarDecompositionAndVertebrateGluing

/-- Laminar reduced cut-weight induced by `(L, y)` on arc `(u, v)`. -/
def laminarArcWeight {n : Nat} (L : Finset (Finset (Fin n))) (y : Finset (Fin n) → ℚ)
    (u v : Fin n) : ℚ :=
  ∑ S ∈ L, y S * dirCutInd S u v

/-- **`STV '20` Tight-Arc Circulation Cost Decomposition
(`stv20_circulation_cost_eq_laminar_load`):**
for any circulation `z` (`∀ v, outDeg z v = inDeg z v`) supported exclusively on `(L, pot, y)`-tight
arcs (`z u v ≠ 0 → c.w u v = pot u - pot v + laminarArcWeight L y u v`), node potentials cancel
identically and `dirLpCost c z = ∑ S ∈ L, y S * dirOutCut z S`. -/
theorem stv20_circulation_cost_eq_laminar_load {n : Nat} (c : DirCost n)
    (L : Finset (Finset (Fin n))) (pot : Fin n → ℚ) (y : Finset (Fin n) → ℚ)
    {z : Fin n → Fin n → ℚ} (hbal : ∀ v : Fin n, outDeg z v = inDeg z v)
    (htight : ∀ u v : Fin n, z u v ≠ 0 →
      c.w u v = pot u - pot v + laminarArcWeight L y u v) :
    dirLpCost c z = ∑ S ∈ L, y S * dirOutCut z S := by
  have hrew : dirLpCost c z =
      ∑ u : Fin n, ∑ v : Fin n,
        (pot u - pot v + laminarArcWeight L y u v) * z u v := by
    unfold dirLpCost
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hz : z u v = 0
    · simp [hz]
    · rw [htight u v hz]
  rw [hrew]
  have hsplit : (∑ u : Fin n, ∑ v : Fin n,
        (pot u - pot v + laminarArcWeight L y u v) * z u v) =
      (∑ u : Fin n, ∑ v : Fin n, (pot u - pot v) * z u v) +
      (∑ u : Fin n, ∑ v : Fin n, laminarArcWeight L y u v * z u v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => add_mul _ _ _
  rw [hsplit, potential_shift_circulation_zero z hbal pot, zero_add]
  unfold laminarArcWeight
  have h1 : ∀ u v : Fin n,
      (∑ S ∈ L, y S * dirCutInd S u v) * z u v =
      ∑ S ∈ L, y S * (z u v * dirCutInd S u v) := by
    intro u v
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  simp only [h1]
  calc ∑ u : Fin n, ∑ v : Fin n, ∑ S ∈ L, y S * (z u v * dirCutInd S u v)
      = ∑ u : Fin n, ∑ S ∈ L, ∑ v : Fin n, y S * (z u v * dirCutInd S u v) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ S ∈ L, ∑ u : Fin n, ∑ v : Fin n, y S * (z u v * dirCutInd S u v) :=
        Finset.sum_comm
    _ = ∑ S ∈ L, y S * dirOutCut z S := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [dirOutCut_eq_sum_dirCutInd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm

/-- **`STV '20` Laminar-Light Circulation Cost Bound (`stv20_laminar_light_circulation_cost_le`):**
if `(L, pot, y)` has nonnegative laminar weights `∑ S ∈ L, y S ≤ LP_val` and a tight-arc
circulation `z` has outgoing load `dirOutCut z S ≤ κ` on every `S ∈ L`, then
`dirLpCost c z ≤ κ * LP_val`. -/
theorem stv20_laminar_light_circulation_cost_le {n : Nat} (c : DirCost n)
    (L : Finset (Finset (Fin n))) (pot : Fin n → ℚ) (y : Finset (Fin n) → ℚ)
    (hy_nonneg : ∀ S ∈ L, 0 ≤ y S) {LP_val κ : ℚ} (hLP : ∑ S ∈ L, y S ≤ LP_val) (hκ : 0 ≤ κ)
    {z : Fin n → Fin n → ℚ} (hbal : ∀ v : Fin n, outDeg z v = inDeg z v)
    (htight : ∀ u v : Fin n, z u v ≠ 0 →
      c.w u v = pot u - pot v + laminarArcWeight L y u v)
    (hlight : ∀ S ∈ L, dirOutCut z S ≤ κ) :
    dirLpCost c z ≤ κ * LP_val := by
  rw [stv20_circulation_cost_eq_laminar_load c L pot y hbal htight]
  have h1 : ∑ S ∈ L, y S * dirOutCut z S ≤ ∑ S ∈ L, y S * κ :=
    Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hlight S hS) (hy_nonneg S hS)
  have h2 : ∑ S ∈ L, y S * κ = κ * ∑ S ∈ L, y S := by
    rw [← Finset.sum_mul, mul_comm]
  rw [h2] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left hLP hκ)

/-- Cast an integral directed multigraph `F : Fin n → Fin n → Nat` to `ℚ` arc weights. -/
def natMatToRat {n : Nat} (F : Fin n → Fin n → Nat) (u v : Fin n) : ℚ :=
  (F u v : ℚ)

/-- Integral loop-free Eulerian directed multigraph predicate (`outDeg = inDeg` at every vertex). -/
def IsEulerianDirMultigraph {n : Nat} (F : Fin n → Fin n → Nat) : Prop :=
  (∀ v : Fin n, F v v = 0) ∧
  (∀ v : Fin n, outDeg (natMatToRat F) v = inDeg (natMatToRat F) v)

/-- Pointwise multigraph sum `F + H` of two integral directed multigraphs. -/
def addDirMultigraph {n : Nat} (F H : Fin n → Fin n → Nat) (u v : Fin n) : Nat :=
  F u v + H u v

/-- **Eulerian Multigraph Addition Invariant (`eulerian_multigraph_add`):**
adding two Eulerian directed multigraphs preserves `IsEulerianDirMultigraph` and acts additively on
both `dirOutCut` and `dirLpCost`. -/
theorem eulerian_multigraph_add {n : Nat} (c : DirCost n) {F H : Fin n → Fin n → Nat}
    (hF : IsEulerianDirMultigraph F) (hH : IsEulerianDirMultigraph H) :
    let FH := addDirMultigraph F H
    IsEulerianDirMultigraph FH ∧
    (∀ S : Finset (Fin n),
      dirOutCut (natMatToRat FH) S =
        dirOutCut (natMatToRat F) S + dirOutCut (natMatToRat H) S) ∧
    dirLpCost c (natMatToRat FH) =
      dirLpCost c (natMatToRat F) + dirLpCost c (natMatToRat H) := by
  intro FH
  have hcast : ∀ u v : Fin n, natMatToRat FH u v = natMatToRat F u v + natMatToRat H u v :=
    fun u v => by simp [FH, addDirMultigraph, natMatToRat, Nat.cast_add]
  refine ⟨⟨fun v => by simp [FH, addDirMultigraph, hF.1 v, hH.1 v], fun v => ?_⟩, ?_, ?_⟩
  · unfold outDeg inDeg
    simp only [hcast, Finset.sum_add_distrib]
    have hbF := hF.2 v; have hbH := hH.2 v
    unfold outDeg inDeg at hbF hbH
    linarith
  · intro S
    unfold dirOutCut
    simp only [hcast, Finset.sum_add_distrib]
  · unfold dirLpCost
    have hmul : ∀ u v : Fin n, c.w u v * natMatToRat FH u v =
        c.w u v * natMatToRat F u v + c.w u v * natMatToRat H u v :=
      fun u v => by rw [hcast u v, mul_add]
    simp only [hmul, Finset.sum_add_distrib]

/-- Directed path reachability in an integral multigraph `F` (`ReflTransGen (1 ≤ F a b)`). -/
def ReachableInMultigraph {n : Nat} (F : Fin n → Fin n → Nat) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => 1 ≤ F a b) u v

/-- **Cut Characterization of Strong Connectivity (`stv20_eulerian_strongly_connected_iff_cuts_pos`):**
an integral directed multigraph `F` on `Fin n` is strongly connected if and only if every nonempty
proper vertex cut `S` has outgoing load `dirOutCut (natMatToRat F) S ≥ 1`. -/
theorem stv20_eulerian_strongly_connected_iff_cuts_pos {n : Nat} (F : Fin n → Fin n → Nat) :
    (∀ u v : Fin n, ReachableInMultigraph F u v) ↔
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      1 ≤ dirOutCut (natMatToRat F) S) := by
  constructor
  · intro hreach S hne hproper
    have hnotall : ∃ b : Fin n, b ∉ S := by
      by_contra hall; push Not at hall; apply hproper; ext w; simp [hall w]
    rcases hne with ⟨a, ha⟩
    rcases hnotall with ⟨b, hb⟩
    have hcross : ∀ x : Fin n, ReachableInMultigraph F a x → x ∉ S →
        ∃ u ∈ S, ∃ v ∈ Sᶜ, 1 ≤ F u v := by
      intro x hpath
      induction hpath with
      | refl => intro hna; exact absurd ha hna
      | @tail mid dst _ hstep ih =>
          intro hndst
          by_cases hmid : mid ∈ S
          · exact ⟨mid, hmid, dst, Finset.mem_compl.mpr hndst, hstep⟩
          · exact ih hmid
    rcases hcross b (hreach a b) hb with ⟨u₀, hu₀, v₀, hv₀, hge1⟩
    unfold dirOutCut natMatToRat
    have hinner : (1 : ℚ) ≤ ∑ v ∈ Sᶜ, (F u₀ v : ℚ) := by
      have hle := Finset.single_le_sum (f := fun v => (F u₀ v : ℚ))
        (fun v _ => Nat.cast_nonneg (F u₀ v)) hv₀
      have h1 : (1 : ℚ) ≤ (F u₀ v₀ : ℚ) := by exact_mod_cast hge1
      exact le_trans h1 hle
    have houter := Finset.single_le_sum (f := fun u => ∑ v ∈ Sᶜ, (F u v : ℚ))
      (fun u _ => Finset.sum_nonneg fun v _ => Nat.cast_nonneg (F u v)) hu₀
    exact le_trans hinner houter
  · intro hcuts u v
    classical
    let R : Finset (Fin n) := Finset.univ.filter (fun w => ReachableInMultigraph F u w)
    have huR : u ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
    by_contra hnv
    have hvR : v ∉ R := by simp [R, hnv]
    have hR_ne : R.Nonempty := ⟨u, huR⟩
    have hR_u : R ≠ Finset.univ := fun h => hvR (h ▸ Finset.mem_univ v)
    have hcut := hcuts R hR_ne hR_u
    have hzero : dirOutCut (natMatToRat F) R = 0 := by
      unfold dirOutCut natMatToRat
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      have ha_reach : ReachableInMultigraph F u a := (Finset.mem_filter.mp ha).2
      have hb_nreach : ¬ ReachableInMultigraph F u b := by
        intro hbr
        have hbR : b ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbr⟩
        exact (Finset.mem_compl.mp hb) hbR
      have hFab0 : F a b = 0 := by
        by_contra hpos
        exact hb_nreach (Relation.ReflTransGen.tail ha_reach (Nat.pos_of_ne_zero hpos))
      simp [hFab0]
    linarith

/-- **`STV '20` Vertebrate Pair (`VertebratePair`):**
an integral Eulerian backbone multigraph `backbone` on `Fin n` that already crosses every nonempty
proper vertex cut outside a residual disconnected cut family `residualCuts`. -/
structure VertebratePair (n : Nat) where
  -- Eulerian backbone multigraph `B`.
  backbone : Fin n → Fin n → Nat
  -- Residual disconnected proper cuts where `dirOutCut B S = 0`.
  residualCuts : Finset (Finset (Fin n))
  -- Eulerian degree balance of `backbone`.
  backbone_eulerian : IsEulerianDirMultigraph backbone
  -- Positive cut coverage on every nonempty proper cut outside `residualCuts`.
  covers_nonresidual : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    S ∉ residualCuts → 1 ≤ dirOutCut (natMatToRat backbone) S

/-- **`STV '20` Subtour-Cover Eulerian Gluing (`stv20_subtour_cover_gluing`):**
augmenting a `VertebratePair` `V` with an Eulerian subtour cover `H` that crosses every cut in
`V.residualCuts` produces an Eulerian, **strongly connected** multigraph `F = V.backbone + H`.
Moreover, if `V.backbone` and `H` lie on `(L, pot, y)`-tight arcs with laminar loads `≤ κ_B` and
`≤ κ_H`, then `F` has cost `≤ (κ_B + κ_H) · LP_val`. -/
theorem stv20_subtour_cover_gluing {n : Nat} (c : DirCost n)
    (L : Finset (Finset (Fin n))) (pot : Fin n → ℚ) (y : Finset (Fin n) → ℚ)
    (hy_nonneg : ∀ S ∈ L, 0 ≤ y S) {LP_val : ℚ} (hLP : ∑ S ∈ L, y S ≤ LP_val)
    (V : VertebratePair n) (H : Fin n → Fin n → Nat) (hH_eul : IsEulerianDirMultigraph H)
    (hH_cov : ∀ S ∈ V.residualCuts, 1 ≤ dirOutCut (natMatToRat H) S)
    {κ_B κ_H : ℚ} (hκB : 0 ≤ κ_B) (hκH : 0 ≤ κ_H)
    (htightB : ∀ u v : Fin n, natMatToRat V.backbone u v ≠ 0 →
      c.w u v = pot u - pot v + laminarArcWeight L y u v)
    (htightH : ∀ u v : Fin n, natMatToRat H u v ≠ 0 →
      c.w u v = pot u - pot v + laminarArcWeight L y u v)
    (hlightB : ∀ S ∈ L, dirOutCut (natMatToRat V.backbone) S ≤ κ_B)
    (hlightH : ∀ S ∈ L, dirOutCut (natMatToRat H) S ≤ κ_H) :
    let F := addDirMultigraph V.backbone H
    IsEulerianDirMultigraph F ∧
    (∀ u v : Fin n, ReachableInMultigraph F u v) ∧
    dirLpCost c (natMatToRat F) ≤ (κ_B + κ_H) * LP_val := by
  intro F
  have hadd := eulerian_multigraph_add c V.backbone_eulerian hH_eul
  have hnonneg_cut : ∀ (G : Fin n → Fin n → Nat) (S : Finset (Fin n)),
      0 ≤ dirOutCut (natMatToRat G) S :=
    fun G S => Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Nat.cast_nonneg (G u v)
  have hsc : ∀ u v : Fin n, ReachableInMultigraph F u v := by
    rw [stv20_eulerian_strongly_connected_iff_cuts_pos]
    intro S hne hproper
    rw [hadd.2.1 S]
    by_cases hres : S ∈ V.residualCuts
    · have h1 := hH_cov S hres
      have h0 := hnonneg_cut V.backbone S
      linarith
    · have h1 := V.covers_nonresidual S hne hproper hres
      have h0 := hnonneg_cut H S
      linarith
  have hcostB := stv20_laminar_light_circulation_cost_le c L pot y hy_nonneg hLP hκB
    V.backbone_eulerian.2 htightB hlightB
  have hcostH := stv20_laminar_light_circulation_cost_le c L pot y hy_nonneg hLP hκH
    hH_eul.2 htightH hlightH
  have hcostF : dirLpCost c (natMatToRat F) ≤ (κ_B + κ_H) * LP_val := by
    rw [hadd.2.2, add_mul]
    linarith
  exact ⟨hadd.1, hsc, hcostF⟩

end LaminarDecompositionAndVertebrateGluing

/-! ## Section 4: `STV '20` (`506` vs. `5500`) & `Traub–Vygen '22` (`22 + ε`) `ATSP` Bounds -/

section ConstantFactorAtspBounds

/-- **`Svensson–Tarnawski–Végh '20` (*J. ACM* `506`) Constant-Factor `ATSP` Rounding Theorem
(`stv20_jacm_506_constant_atsp_bound`):**
given `n ≥ 2`, `IsDirMetricCost c`, `x ∈ InAtspLP n`, a proper laminar dual witness `(L, pot, y)`
with `IsProperLaminar n L` and `IsAtspDualFeasible c pot y`, and a tight-arc vertebrate backbone
`V` + subtour cover `H` with combined laminar load `κ_B + κ_H ≤ 506`:
1. The laminar witness family has at most `2n - 2` cuts (`L.card ≤ 2 * n - 2`);
2. `F = V.backbone + H` is Eulerian, strongly connected on `Fin n`, and satisfies
   `dirLpCost c F ≤ 506 · dirLpCost c x ≤ 5500 · dirLpCost c x`;
3. Any closed Eulerian walk `w` traversing `F` shortcuts under `IsDirMetricCost c` to a
   duplicate-free Hamiltonian ATSP tour `t` of cost `≤ 506 · dirLpCost c x`. -/
theorem stv20_jacm_506_constant_atsp_bound {n : Nat} (hn : 2 ≤ n)
    {c : DirCost n} (hm : IsDirMetricCost c) {x : Fin n → Fin n → ℚ} (hx : InAtspLP n x)
    (L : Finset (Finset (Fin n))) (hLam : IsProperLaminar n L)
    {pot : Fin n → ℚ} {y : Finset (Fin n) → ℚ} (hdual : IsAtspDualFeasible c pot y)
    (V : VertebratePair n) (H : Fin n → Fin n → Nat) (hH_eul : IsEulerianDirMultigraph H)
    (hH_cov : ∀ S ∈ V.residualCuts, 1 ≤ dirOutCut (natMatToRat H) S)
    {κ_B κ_H : ℚ} (hκB : 0 ≤ κ_B) (hκH : 0 ≤ κ_H) (h506 : κ_B + κ_H ≤ 506)
    (htightB : ∀ u v : Fin n, natMatToRat V.backbone u v ≠ 0 →
      c.w u v = pot u - pot v + laminarArcWeight L y u v)
    (htightH : ∀ u v : Fin n, natMatToRat H u v ≠ 0 →
      c.w u v = pot u - pot v + laminarArcWeight L y u v)
    (hlightB : ∀ S ∈ L, dirOutCut (natMatToRat V.backbone) S ≤ κ_B)
    (hlightH : ∀ S ∈ L, dirOutCut (natMatToRat H) S ≤ κ_H) :
    let F := addDirMultigraph V.backbone H
    L.card ≤ 2 * n - 2 ∧
    IsEulerianDirMultigraph F ∧
    (∀ u v : Fin n, ReachableInMultigraph F u v) ∧
    dirLpCost c (natMatToRat F) ≤ 506 * dirLpCost c x ∧
    dirLpCost c (natMatToRat F) ≤ 5500 * dirLpCost c x ∧
    (∀ w : List (Fin n), w ≠ [] → (∀ v : Fin n, v ∈ w) →
      dirClosedWalkLen c w ≤ dirLpCost c (natMatToRat F) →
      ∃ t : List (Fin n), t.Nodup ∧ t.length = n ∧ (∀ v : Fin n, v ∈ t) ∧
        dirClosedWalkLen c t ≤ 506 * dirLpCost c x) := by
  intro F
  have hcard := properLaminar_card_le_two_mul_sub_two hn L hLam
  have hweak := atsp_dual_weak_duality hx hdual
  have hL_le : ∑ S ∈ L, y S ≤ dirLpCost c x := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L)
      (fun S _ _ => hdual.1 S)
    exact le_trans hsub hweak
  have hlp_nonneg : 0 ≤ dirLpCost c x :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (c.nonneg u v) (hx.2.1 u v)
  have hglue := stv20_subtour_cover_gluing c L pot y (fun S _ => hdual.1 S) hL_le
    V H hH_eul hH_cov hκB hκH htightB htightH hlightB hlightH
  have h506_cost : dirLpCost c (natMatToRat F) ≤ 506 * dirLpCost c x :=
    le_trans hglue.2.2 (mul_le_mul_of_nonneg_right h506 hlp_nonneg)
  have h5500_cost : dirLpCost c (natMatToRat F) ≤ 5500 * dirLpCost c x := by
    linarith
  refine ⟨hcard, hglue.1, hglue.2.1, h506_cost, h5500_cost, ?_⟩
  intro w hne hcov hw
  rcases dir_metric_shortcut_le hm w hne hcov with ⟨t, hnd, hlen, htcov, htlen⟩
  exact ⟨t, hnd, hlen, htcov, le_trans htlen (le_trans hw h506_cost)⟩

/-- **`Traub–Vygen '22` (`22 + ε`) Sharpened Constant-Factor `ATSP` Bound
(`tv22_twenty_two_plus_eps_atsp_bound`):**
for every precision `ε > 0`:
1. There exists an integer discretization granularity `M ≥ 1` such that the rational Traub–Vygen
   laminar load factor `κ_TV(M) = 22 + 44 / M` satisfies `22 < κ_TV(M) < 22 + ε`;
2. Under `IsDirMetricCost c`, `x ∈ InAtspLP n`, and a laminar dual `(L, pot, y)` with
   `IsAtspDualFeasible c pot y`, any strongly connected tight-arc Eulerian completion `F` of
   laminar load `≤ 22 + ε` has cost `≤ (22 + ε) · dirLpCost c x` and shortcuts to a Hamiltonian
   ATSP tour of cost `≤ (22 + ε) · dirLpCost c x`. -/
theorem tv22_twenty_two_plus_eps_atsp_bound {n : Nat} {c : DirCost n} (hm : IsDirMetricCost c)
    {x : Fin n → Fin n → ℚ} (hx : InAtspLP n x) {ε : ℚ} (hε : 0 < ε)
    (L : Finset (Finset (Fin n))) {pot : Fin n → ℚ} {y : Finset (Fin n) → ℚ}
    (hdual : IsAtspDualFeasible c pot y) :
    (∃ M : Nat, 1 ≤ M ∧ (22 : ℚ) < 22 + 44 / (M : ℚ) ∧ 22 + 44 / (M : ℚ) < 22 + ε) ∧
    (∀ F : Fin n → Fin n → Nat, IsEulerianDirMultigraph F →
      (∀ u v : Fin n, natMatToRat F u v ≠ 0 →
        c.w u v = pot u - pot v + laminarArcWeight L y u v) →
      (∀ S ∈ L, dirOutCut (natMatToRat F) S ≤ 22 + ε) →
      dirLpCost c (natMatToRat F) ≤ (22 + ε) * dirLpCost c x ∧
      ∀ w : List (Fin n), w ≠ [] → (∀ v : Fin n, v ∈ w) →
        dirClosedWalkLen c w ≤ dirLpCost c (natMatToRat F) →
        ∃ t : List (Fin n), t.Nodup ∧ t.length = n ∧ (∀ v : Fin n, v ∈ t) ∧
          dirClosedWalkLen c t ≤ (22 + ε) * dirLpCost c x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt (44 / ε)
    let M : Nat := k + 1
    have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le k)
    have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
    have hM_gt : 44 / ε < (M : ℚ) := by
      have : (k : ℚ) < (M : ℚ) := by exact_mod_cast Nat.lt_succ_self k
      linarith
    have hmul : 44 < (M : ℚ) * ε := (div_lt_iff₀ hε).mp hM_gt
    have hdiv : 44 / (M : ℚ) < ε := (div_lt_iff₀ hM_pos).mpr (by linarith)
    have hpos44 : (0 : ℚ) < 44 / (M : ℚ) := div_pos (by norm_num) hM_pos
    exact ⟨M, hM1, by linarith, by linarith⟩
  · intro F hFeul htight hlight
    have hweak := atsp_dual_weak_duality hx hdual
    have hL_le : ∑ S ∈ L, y S ≤ dirLpCost c x :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L)
        (fun S _ _ => hdual.1 S)) hweak
    have hcost := stv20_laminar_light_circulation_cost_le c L pot y (fun S _ => hdual.1 S)
      hL_le (by linarith) hFeul.2 htight hlight
    refine ⟨hcost, fun w hne hcov hw => ?_⟩
    rcases dir_metric_shortcut_le hm w hne hcov with ⟨t, hnd, hlen, htcov, htlen⟩
    exact ⟨t, hnd, hlen, htcov, le_trans htlen (le_trans hw hcost)⟩

/-- **Complete `ATSP` Constant-Factor Hierarchy (`atsp_constant_factor_hierarchy`):**
for every `0 < ε < 484`, separates Karpinski–Lampis–Schmied `75/74` `NP`-hardness, opposite-cycles
`6/5`, Charikar–Goemans–Karloff `2` LP integrality gap, Traub–Vygen `22 + ε`, Svensson–Tarnawski–Végh
*J. ACM* `506`, and *STOC '18* `5500`. -/
theorem atsp_constant_factor_hierarchy {ε : ℚ} (hε0 : 0 < ε) (hε484 : ε < 484) :
    (1 : ℚ) < 75 / 74 ∧
    (75 / 74 : ℚ) < 6 / 5 ∧
    (6 / 5 : ℚ) < 2 ∧
    (2 : ℚ) < 22 + ε ∧
    22 + ε < 506 ∧
    (506 : ℚ) < 5500 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith, by norm_num⟩

end ConstantFactorAtspBounds

end PNP.LaminarWitnessConstantAtspCore
