/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.SokolovHeavyWidthSelfReductionCore

/-!
# Sokolov (CCC 2022) Iterative Closure Game, Heavy-Width Lower Bound, and PRG Theorems 14–15

Formalizes the repaired iterative closure operator, the locally consistent assignment game
(`Lemma 25`), the `γ^3`-heavy width lower bound (`Theorem 26`), and the full exponential
`DAGRes` lower bounds (`Theorem 14` and `Theorem 15`) from Dmitry Sokolov, *"Pseudorandom
Generators, Resolution and Heavy Width"* (*CCC 2022*, LIPIcs Vol. 234, pp. 15:1–15:22,
`https://doi.org/10.4230/LIPIcs.CCC.2022.15`; ECCC Report TR21-076 Revision 1).

## Main Components

1. **Repaired Iterative Closure (`Section 1`, `[P2-SOK22-CLOSURE-INCL]`):**
   - Defines `IterReachFrom G s_lim ν L₀ U K` and its maximal reachable set `IterMaxFrom`, starting
     from `L₀` (`L₀ ⊆ K` unconditionally) and greedily absorbing nonempty `(U, s_lim, ν)`-contracting
     blocks disjoint from the current set.
   - Proves the strict boundary invariant (`bdry_sdiff_lt_of_ne`), exact `Lemma 7` bound
     `|IterMaxFrom| ≤ |U| / (c - ν)` with zero spurious `+ |L₀|` overhead, `Lemma 8` remaining
     expansion `IsSubBoundaryExpander G K (nbrSet G K) (r / 2) ν`, single-row neighbor absorption,
     and exact root equality `K = L_ρ` when `U = N(L_ρ)` on a `SelfReduction`.

2. **Dangerous Sets, Local Consistency Game, & `Theorem 26` (`Section 2`, `[SOK22-E3]`):**
   - Defines `dangerousSet` (`D_{F, ρ}`) and `IsLocallyConsistent` (`Definition 24`).
   - Proves `locallyConsistent_extend` (`Lemma 25`) for `γ < 1 / 8`, `(2^⌊2εΔ⌋ : ℚ) * γ^2 ≤ 1`,
     covering all three `Remark 13` cases via closure absorption and `Lemma 8`.
   - Proves `heavyWidth_lower_bound` (`Theorem 26`: `(ε^2 r / 16 : ℚ) < w` whenever
     `4 ≤ ε * r` or `1 ≤ ε^2 r / 16`) by backward DAG strong induction, using direct `J := {i}`
     contradiction (`[SOK22-E3]`) at axiom leaves without unsound `1`-heaviness claims.

3. **`Theorem 14`, `Theorem 15`, & Quantitative Errata (`Section 3`, `[SOK22-E4]`):**
   - Bridges real `γ_real := 2^{-ε Δ}` to rational `γ ∈ ((99/100) * γ_real, γ_real)` via
     `exists_rat_btwn`, proving `sokolov22_thm14_universal` (`exp(ε^5 r^2 2^{-6εΔ} / (4800 m))`
     for all `32 ≤ ε^3 r`) and `sokolov22_thm14_large_param` (`/ (1920 m)` when `640 ≤ ε^3 r`).
   - Instantiates `exists_expander_of_log_ineq` (`[P2-SOK22-LEM9-XI]`) with explicit constructive
     thresholds (`m = ⌊n^{2 - δ}⌋`, `Δ = ⌊(log₂ n)^{2 - δ}⌋`, `χ = ⌊n^{δ/10}⌋`, `ε = 2 / q`) to
     prove `sokolov22_thm15_asymptotic`: `exp(n^{δ/2}) ≤ π.size` for every `0 < δ < 1` and large
     `n`.

## References

- Dmitry Sokolov (2022), *"Pseudorandom Generators, Resolution and Heavy Width"*,
  *CCC 2022*, LIPIcs Vol. 234, pp. 15:1–15:22, `https://doi.org/10.4230/LIPIcs.CCC.2022.15`.
- Susanna F. de Rezende, Jakob Nordström, Kilian Risse, and Dmitry Sokolov (2020),
  *"Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas
  over Sparse Graphs"*, *CCC 2020*, LIPIcs Vol. 169, pp. 28:1–28:24,
  `https://doi.org/10.4230/LIPIcs.CCC.2020.28`.
- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2004),
  *"Pseudorandom generators in propositional proof complexity"*, SIAM J. Comput. 34(1):67–88,
  `https://doi.org/10.1137/S0097539701389944`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SokolovHeavyWidthClosureGameCore

open scoped BigOperators Classical
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Clause Lit CNF)
open PNP.DAGResolutionWidthSize (DAGResStep DAGResProof dagStepsValid)
open PNP.ABSRWGeneratorTautologyCore (BipartiteGenGraph nwRowEval InNWRange IsKImmunePred)
open PNP.RazborovPRGClosureOperatorCore (rowNbr mem_rowNbr card_rowNbr nbrSet mem_nbrSet
  nbrSet_mono rowNbr_subset_nbrSet bdry mem_bdry rowBdry mem_rowBdry)
open PNP.SokolovHeavyWidthFunctionalCore
open PNP.SokolovHeavyWidthSelfReductionCore

/-! ## Section 1: Repaired Iterative Closure (`[P2-SOK22-CLOSURE-INCL]`) -/

/-- Iterative step-by-step closure construction starting from base row set `L₀` (`[P2-SOK22-CLOSURE-INCL]`),
repeatedly absorbing nonempty `(U, s_lim, ν)`-contracting blocks disjoint from the accumulated set. -/
inductive IterReachFrom {m n d : Nat} (G : BipartiteGenGraph m n d)
    (s_lim : Nat) (ν : ℚ) (L₀ : Finset (Fin m)) (U : Finset (Fin n)) :
    Finset (Fin m) → Prop
  | base : IterReachFrom G s_lim ν L₀ U L₀
  | step {K B : Finset (Fin m)} :
      IterReachFrom G s_lim ν L₀ U K →
      Disjoint B K →
      B.Nonempty →
      B.card ≤ s_lim →
      ((bdry G B \ (U ∪ nbrSet G K)).card : ℚ) < ν * (B.card : ℚ) →
      IterReachFrom G s_lim ν L₀ U (K ∪ B)

/-- Every set reachable from `L₀` contains `L₀`. -/
theorem IterReachFrom.subset_base {m n d : Nat} {G : BipartiteGenGraph m n d}
    {s_lim : Nat} {ν : ℚ} {L₀ : Finset (Fin m)} {U : Finset (Fin n)}
    {K : Finset (Fin m)} (h : IterReachFrom G s_lim ν L₀ U K) : L₀ ⊆ K := by
  induction h with
  | base => exact subset_rfl
  | step _ _ _ _ _ ih => exact subset_trans ih Finset.subset_union_left

/-- Boundary invariant along `IterReachFrom` when `∂(L₀) ⊆ U`: non-base sets have strictly
smaller outside boundary than `ν * |K \ L₀|`. -/
theorem IterReachFrom.bdry_sdiff_lt_of_ne {m n d : Nat} {G : BipartiteGenGraph m n d}
    {s_lim : Nat} {ν : ℚ} {L₀ : Finset (Fin m)} {U : Finset (Fin n)}
    (hL0_bdry : bdry G L₀ ⊆ U) {K : Finset (Fin m)}
    (h : IterReachFrom G s_lim ν L₀ U K) :
    (K = L₀ → bdry G K \ U = ∅) ∧
      (K ≠ L₀ → ((bdry G K \ U).card : ℚ) < ν * ((K \ L₀).card : ℚ)) := by
  induction h with
  | base =>
      refine ⟨fun _ => Finset.sdiff_eq_empty_iff_subset.mpr hL0_bdry, fun hne => absurd rfl hne⟩
  | @step K B hK hdisj hB_ne _ hB_lt ih =>
      have hL0_K : L₀ ⊆ K := hK.subset_base
      have hB_L0 : Disjoint B L₀ := Finset.disjoint_of_subset_right hL0_K hdisj
      have hdiff_eq : (K ∪ B) \ L₀ = (K \ L₀) ∪ B := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxK | hxB, hxL⟩
          · exact Or.inl ⟨hxK, hxL⟩
          · exact Or.inr hxB
        · rintro (⟨hxK, hxL⟩ | hxB)
          · exact ⟨Or.inl hxK, hxL⟩
          · exact ⟨Or.inr hxB, fun h => Finset.disjoint_left.mp hB_L0 hxB h⟩
      have hdisj_KLB : Disjoint (K \ L₀) B := by
        rw [Finset.disjoint_left]
        intro x hxKB hxB
        exact Finset.disjoint_left.mp hdisj hxB (Finset.mem_sdiff.mp hxKB).1
      have hcard_diff : (((K ∪ B) \ L₀).card : ℚ) = ((K \ L₀).card : ℚ) + (B.card : ℚ) := by
        rw [hdiff_eq, Finset.card_union_of_disjoint hdisj_KLB]
        push_cast; rfl
      have hbdry_sub : bdry G (K ∪ B) \ U ⊆
          (bdry G K \ U) ∪ (bdry G B \ (U ∪ nbrSet G K)) :=
        bdry_union_sdiff_subset G K B U
      have hcard_le : ((bdry G (K ∪ B) \ U).card : ℚ) ≤
          ((bdry G K \ U).card : ℚ) + ((bdry G B \ (U ∪ nbrSet G K)).card : ℚ) := by
        exact_mod_cast le_trans (Finset.card_le_card hbdry_sub) (Finset.card_union_le _ _)
      have hne_KB : K ∪ B ≠ L₀ := by
        intro heq
        obtain ⟨b, hb⟩ := hB_ne
        have hbL : b ∈ L₀ := heq ▸ Finset.mem_union_right K hb
        exact Finset.disjoint_left.mp hB_L0 hb hbL
      refine ⟨fun h => absurd h hne_KB, fun _ => ?_⟩
      by_cases hKL : K = L₀
      · have hK0 : bdry G K \ U = ∅ := ih.1 hKL
        have hKL0 : K \ L₀ = ∅ := hKL ▸ Finset.sdiff_self L₀
        rw [hcard_diff, hKL0, Finset.card_empty, Nat.cast_zero, zero_add]
        rw [hK0, Finset.card_empty, Nat.cast_zero, zero_add] at hcard_le
        exact lt_of_le_of_lt hcard_le hB_lt
      · have hK_lt := ih.2 hKL
        rw [hcard_diff, mul_add]
        linarith

/-- Non-strict boundary bound `|∂(K) \ U| ≤ ν * |K \ L₀|` for all `IterReachFrom` sets
(`0 ≤ ν`). -/
theorem IterReachFrom.bdry_sdiff_le {m n d : Nat} {G : BipartiteGenGraph m n d}
    {s_lim : Nat} {ν : ℚ} (hν : 0 ≤ ν) {L₀ : Finset (Fin m)} {U : Finset (Fin n)}
    (hL0_bdry : bdry G L₀ ⊆ U) {K : Finset (Fin m)}
    (h : IterReachFrom G s_lim ν L₀ U K) :
    ((bdry G K \ U).card : ℚ) ≤ ν * ((K \ L₀).card : ℚ) := by
  by_cases hKL : K = L₀
  · have h0 := (h.bdry_sdiff_lt_of_ne hL0_bdry).1 hKL
    rw [h0, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hν (Nat.cast_nonneg _)
  · exact le_of_lt ((h.bdry_sdiff_lt_of_ne hL0_bdry).2 hKL)

/-- **`Lemma 7` for `IterReachFrom` (`IterReachFrom.card_le`):**
if `G` is an `(r, c)`-boundary expander, `0 ≤ ν < c`, `s_lim ≤ r / 2`, `L₀.card ≤ r / 2`,
`bdry G L₀ ⊆ U`, and `|U| ≤ (c - ν) * (r / 2)`, then every reachable `K` satisfies
`|K| ≤ |U| / (c - ν)` and `|K| ≤ r / 2` (with zero `+ |L₀|` slack). -/
theorem IterReachFrom.card_le {m n d r s_lim : Nat} {G : BipartiteGenGraph m n d}
    {c ν : ℚ} (hexp : IsSubBoundaryExpander G ∅ ∅ r c)
    (hν0 : 0 ≤ ν) (hcν : 0 < c - ν) (hs_lim : s_lim ≤ r / 2)
    {L₀ : Finset (Fin m)} {U : Finset (Fin n)}
    (hL0_le : L₀.card ≤ r / 2) (hL0_bdry : bdry G L₀ ⊆ U)
    (hU_cap : (U.card : ℚ) ≤ (c - ν) * ((r / 2 : Nat) : ℚ))
    {K : Finset (Fin m)} (h : IterReachFrom G s_lim ν L₀ U K) :
    (K.card : ℚ) ≤ (U.card : ℚ) / (c - ν) ∧ K.card ≤ r / 2 := by
  induction h with
  | base =>
      have hL0_r : L₀.card ≤ r := le_trans hL0_le (Nat.div_le_self r 2)
      have hexp0 := hexp L₀ (Finset.disjoint_empty_right _) hL0_r
      have hsdiff : remBdry G ∅ L₀ = bdry G L₀ := Finset.sdiff_empty
      rw [hsdiff] at hexp0
      have hbd_le : ((bdry G L₀).card : ℚ) ≤ (U.card : ℚ) :=
        by exact_mod_cast Finset.card_le_card hL0_bdry
      have hmul : (c - ν) * (L₀.card : ℚ) ≤ (U.card : ℚ) := by
        have h1 : (c - ν) * (L₀.card : ℚ) ≤ c * (L₀.card : ℚ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        linarith
      exact ⟨(le_div_iff₀ hcν).mpr (by linarith), hL0_le⟩
  | @step K B hK hdisj hB_ne hB_lim hB_lt ih =>
      have hKB_r : (K ∪ B).card ≤ r := by
        have h1 := Finset.card_union_le K B
        omega
      have hexpKB := hexp (K ∪ B) (Finset.disjoint_empty_right _) hKB_r
      have hsdiff : remBdry G ∅ (K ∪ B) = bdry G (K ∪ B) := Finset.sdiff_empty
      rw [hsdiff] at hexpKB
      have hKB_reach : IterReachFrom G s_lim ν L₀ U (K ∪ B) :=
        IterReachFrom.step hK hdisj hB_ne hB_lim hB_lt
      have hbdry_KB := hKB_reach.bdry_sdiff_le hν0 hL0_bdry
      have hsplit : (bdry G (K ∪ B)).card ≤ (bdry G (K ∪ B) \ U).card + U.card := by
        have hsub : bdry G (K ∪ B) ⊆ (bdry G (K ∪ B) \ U) ∪ U := fun v hv => by
          by_cases hvU : v ∈ U
          · exact Finset.mem_union_right _ hvU
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvU⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hsplit_q : ((bdry G (K ∪ B)).card : ℚ) ≤
          ((bdry G (K ∪ B) \ U).card : ℚ) + (U.card : ℚ) := by exact_mod_cast hsplit
      have hsdiff_le : (((K ∪ B) \ L₀).card : ℚ) ≤ ((K ∪ B).card : ℚ) := by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      have hν_le : ν * (((K ∪ B) \ L₀).card : ℚ) ≤ ν * ((K ∪ B).card : ℚ) :=
        mul_le_mul_of_nonneg_left hsdiff_le hν0
      have hmul : (c - ν) * ((K ∪ B).card : ℚ) ≤ (U.card : ℚ) := by linarith
      have hdiv : ((K ∪ B).card : ℚ) ≤ (U.card : ℚ) / (c - ν) :=
        (le_div_iff₀ hcν).mpr (by linarith)
      have hcap' : ((K ∪ B).card : ℚ) ≤ ((r / 2 : Nat) : ℚ) :=
        le_trans hdiv ((div_le_iff₀ hcν).mpr (by linarith))
      exact ⟨hdiv, Nat.cast_le.mp hcap'⟩

/-- Maximal iteratively reachable row set `IterMaxFrom G s_lim ν L₀ U` (`[P2-SOK22-CLOSURE-INCL]`),
chosen as a maximum-cardinality element among finite `IterReachFrom G s_lim ν L₀ U` sets. -/
noncomputable def IterMaxFrom {m n d : Nat} (G : BipartiteGenGraph m n d)
    (s_lim : Nat) (ν : ℚ) (L₀ : Finset (Fin m)) (U : Finset (Fin n)) : Finset (Fin m) :=
  ((Finset.univ : Finset (Finset (Fin m))).filter (IterReachFrom G s_lim ν L₀ U)).exists_max_image
    Finset.card ⟨L₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, IterReachFrom.base⟩⟩ |>.choose

/-- `IterMaxFrom` satisfies `IterReachFrom`. -/
theorem IterMaxFrom_reach {m n d : Nat} (G : BipartiteGenGraph m n d)
    (s_lim : Nat) (ν : ℚ) (L₀ : Finset (Fin m)) (U : Finset (Fin n)) :
    IterReachFrom G s_lim ν L₀ U (IterMaxFrom G s_lim ν L₀ U) :=
  ((Finset.univ.filter (IterReachFrom G s_lim ν L₀ U)).exists_max_image
    Finset.card ⟨L₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, IterReachFrom.base⟩⟩ |>.choose_spec.1 |>
      Finset.mem_filter.mp).2

/-- Maximality property of `IterMaxFrom`. -/
theorem IterMaxFrom_max {m n d : Nat} (G : BipartiteGenGraph m n d)
    (s_lim : Nat) (ν : ℚ) (L₀ : Finset (Fin m)) (U : Finset (Fin n))
    {K' : Finset (Fin m)} (hK' : IterReachFrom G s_lim ν L₀ U K') :
    K'.card ≤ (IterMaxFrom G s_lim ν L₀ U).card :=
  ((Finset.univ.filter (IterReachFrom G s_lim ν L₀ U)).exists_max_image
    Finset.card ⟨L₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, IterReachFrom.base⟩⟩ |>.choose_spec.2)
    K' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'⟩)

/-- Base inclusion: `L₀ ⊆ IterMaxFrom G s_lim ν L₀ U` unconditionally. -/
theorem IterMaxFrom_subset_base {m n d : Nat} (G : BipartiteGenGraph m n d)
    (s_lim : Nat) (ν : ℚ) (L₀ : Finset (Fin m)) (U : Finset (Fin n)) :
    L₀ ⊆ IterMaxFrom G s_lim ν L₀ U :=
  (IterMaxFrom_reach G s_lim ν L₀ U).subset_base

/-- **`Lemma 8` for `IterMaxFrom` (`IterMaxFrom_isSubBoundaryExpander`):**
when `U ⊆ nbrSet G K` (in particular `U = nbrSet G L₀`), removing `K ∪ nbrSet G K` leaves an
`(s_lim, Δ, ν)`-boundary expander. -/
theorem IterMaxFrom_isSubBoundaryExpander {m n d s_lim : Nat} (G : BipartiteGenGraph m n d)
    (ν : ℚ) (L₀ : Finset (Fin m)) (U : Finset (Fin n))
    (hU : U ⊆ nbrSet G (IterMaxFrom G s_lim ν L₀ U)) :
    IsSubBoundaryExpander G (IterMaxFrom G s_lim ν L₀ U)
      (nbrSet G (IterMaxFrom G s_lim ν L₀ U)) s_lim ν := by
  intro B hB_disj hB_lim
  by_contra hlt
  push Not at hlt
  have hB_ne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hB0; subst hB0
    have hrem : remBdry G (nbrSet G (IterMaxFrom G s_lim ν L₀ U)) ∅ = ∅ := by
      ext v; simp [remBdry, bdry]
    rw [hrem] at hlt
    simp at hlt
  have hU_eq : U ∪ nbrSet G (IterMaxFrom G s_lim ν L₀ U) =
      nbrSet G (IterMaxFrom G s_lim ν L₀ U) :=
    Finset.union_eq_right.mpr hU
  have hB_lt : ((bdry G B \ (U ∪ nbrSet G (IterMaxFrom G s_lim ν L₀ U))).card : ℚ) <
      ν * (B.card : ℚ) := by
    rw [hU_eq]
    exact hlt
  have hstep := IterReachFrom.step (IterMaxFrom_reach G s_lim ν L₀ U) hB_disj hB_ne hB_lim hB_lt
  have hmax := IterMaxFrom_max G s_lim ν L₀ U hstep
  rw [Finset.card_union_of_disjoint hB_disj.symm] at hmax
  have hB_pos := Finset.card_pos.mpr hB_ne
  omega

/-- Absorption lemma: if `1 ≤ s_lim`, `0 < ν`, `U ⊆ nbrSet G K`, and `rowNbr G v ⊆ nbrSet G K`,
then `v ∈ IterMaxFrom G s_lim ν L₀ U`. -/
theorem IterMaxFrom_mem_of_rowNbr_subset {m n d s_lim : Nat} (G : BipartiteGenGraph m n d)
    {ν : ℚ} (hν : 0 < ν) (hs : 1 ≤ s_lim) (L₀ : Finset (Fin m)) (U : Finset (Fin n))
    (hU : U ⊆ nbrSet G (IterMaxFrom G s_lim ν L₀ U))
    {v : Fin m} (hv : rowNbr G v ⊆ nbrSet G (IterMaxFrom G s_lim ν L₀ U)) :
    v ∈ IterMaxFrom G s_lim ν L₀ U := by
  by_contra hvK
  have hexp := IterMaxFrom_isSubBoundaryExpander G ν L₀ U hU
  have h1 := hexp {v} (Finset.disjoint_singleton_left.mpr hvK) (by simpa using hs)
  have h0 : remBdry G (nbrSet G (IterMaxFrom G s_lim ν L₀ U)) {v} = ∅ := by
    rw [remBdry, Finset.sdiff_eq_empty_iff_subset]
    intro u hu
    obtain ⟨w, hw, huw, _⟩ := (mem_bdry G {v} u).mp hu
    obtain rfl := Finset.mem_singleton.mp hw
    exact hv huw
  rw [h0, Finset.card_empty, Nat.cast_zero, Finset.card_singleton, Nat.cast_one, mul_one] at h1
  linarith

/-- Root exactness for a `SelfReduction`: starting iterative closure at `L_ρ` with `U = N(L_ρ)`
stops immediately at `L_ρ` (`IterMaxFrom = L_ρ`). -/
theorem IterMaxFrom_eq_self_of_subExpander {m n d r s_lim : Nat} (G : BipartiteGenGraph m n d)
    {c ν : ℚ} {L_ρ : Finset (Fin m)} (hexp : IsSubBoundaryExpander G L_ρ (nbrSet G L_ρ) r ν)
    (hs_lim : s_lim ≤ r / 2) (hL_le : L_ρ.card ≤ r / 2)
    (hroot : IsSubBoundaryExpander G ∅ ∅ r c) (hcν : 0 < c - ν) (hν0 : 0 ≤ ν)
    (hU_cap : ((nbrSet G L_ρ).card : ℚ) ≤ (c - ν) * ((r / 2 : Nat) : ℚ)) :
    IterMaxFrom G s_lim ν L_ρ (nbrSet G L_ρ) = L_ρ := by
  let K := IterMaxFrom G s_lim ν L_ρ (nbrSet G L_ρ)
  have hK_reach := IterMaxFrom_reach G s_lim ν L_ρ (nbrSet G L_ρ)
  have hL0_bdry : bdry G L_ρ ⊆ nbrSet G L_ρ := fun v hv => by
    obtain ⟨i, hi, hvi, _⟩ := (mem_bdry G L_ρ v).mp hv
    exact (mem_nbrSet G L_ρ v).mpr ⟨i, hi, hvi⟩
  by_contra hne
  have hK_lt := (hK_reach.bdry_sdiff_lt_of_ne hL0_bdry).2 hne
  have hK_card := (hK_reach.card_le hroot hν0 hcν hs_lim hL_le hL0_bdry hU_cap).2
  have hdiff_le_r : (K \ L_ρ).card ≤ r :=
    le_trans (Finset.card_le_card Finset.sdiff_subset) (le_trans hK_card (Nat.div_le_self r 2))
  have hdiff_disj : Disjoint (K \ L_ρ) L_ρ := Finset.sdiff_disjoint
  have hexp_diff := hexp (K \ L_ρ) hdiff_disj hdiff_le_r
  have hsub_bdry : remBdry G (nbrSet G L_ρ) (K \ L_ρ) ⊆ bdry G K \ nbrSet G L_ρ := by
    intro v hv
    obtain ⟨hvb, hvN⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨w, hw, hvw, huniq⟩ := (mem_bdry G (K \ L_ρ) v).mp hvb
    refine Finset.mem_sdiff.mpr ⟨(mem_bdry G K v).mpr ⟨w, (Finset.mem_sdiff.mp hw).1, hvw,
      fun w' hw' hvw' => ?_⟩, hvN⟩
    by_cases hw'L : w' ∈ L_ρ
    · exact False.elim (hvN ((mem_nbrSet G L_ρ v).mpr ⟨w', hw'L, hvw'⟩))
    · exact huniq w' (Finset.mem_sdiff.mpr ⟨hw', hw'L⟩) hvw'
  have hcard_bdry : ((remBdry G (nbrSet G L_ρ) (K \ L_ρ)).card : ℚ) ≤
      ((bdry G K \ nbrSet G L_ρ).card : ℚ) := by exact_mod_cast Finset.card_le_card hsub_bdry
  linarith

/-! ## Section 2: Dangerous Sets, Local Consistency (`Lemma 25`), & `Theorem 26` -/

/-- `(γ^3, (1 - 2ε)Δ)`-dangerous output bits `D_{F, ρ}` (`Definition 24`, `[P2-SOK22-CLOSURE-INCL]`)
defined via `IterMaxFrom` starting from `I_{γ^3} ∪ L_ρ`. -/
noncomputable def dangerousSet {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (r : Nat) (ε : ℚ)
    (sr : SelfReduction G f b r ε) {C : Clause (localVarCard G)} (F : FunctionalForm G C)
    (γ : ℚ) : Finset (Fin m) :=
  let L₀ := heavySet G f b sr.ρ F (γ ^ 3) ∪ sr.L_ρ
  IterMaxFrom G (r / 2) ((1 - 2 * ε) * d) L₀ (nbrSet G L₀)

/-- `I_{γ^3} ∪ L_ρ ⊆ D_{F, ρ}` unconditionally (`[P2-SOK22-CLOSURE-INCL]`). -/
theorem dangerousSet_subset_base {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (r : Nat) (ε : ℚ)
    (sr : SelfReduction G f b r ε) {C : Clause (localVarCard G)} (F : FunctionalForm G C)
    (γ : ℚ) :
    heavySet G f b sr.ρ F (γ ^ 3) ∪ sr.L_ρ ⊆ dangerousSet G f b r ε sr F γ :=
  IterMaxFrom_subset_base G (r / 2) ((1 - 2 * ε) * d) _ _

/-- `Lemma 7` size bound on `dangerousSet`: when `hw^{γ^3}(F) ≤ ε^2 r / 16` (`0 < ε < 1/3`,
`1 ≤ d`, `4 ≤ r`), `|D_{F, ρ}| ≤ ε r / 8` and `|D_{F, ρ}| ≤ r / 2`. -/
theorem dangerousSet_card_le {m n d r : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ε : ℚ)
    (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr4 : 4 ≤ r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (sr : SelfReduction G f b r ε) {C : Clause (localVarCard G)} (F : FunctionalForm G C)
    (γ : ℚ) (hw : (heavyWidth G f b sr.ρ F (γ ^ 3) : ℚ) ≤ ε ^ 2 * r / 16) :
    ((dangerousSet G f b r ε sr F γ).card : ℚ) ≤ ε * r / 8 ∧
      (dangerousSet G f b r ε sr F γ).card ≤ r / 2 := by
  let Iη := heavySet G f b sr.ρ F (γ ^ 3)
  let L₀ := Iη ∪ sr.L_ρ
  have hL0_q : (L₀.card : ℚ) ≤ ε ^ 2 * r / 8 := by
    have hu : (L₀.card : ℚ) ≤ (Iη.card : ℚ) + (sr.L_ρ.card : ℚ) := by
      exact_mod_cast Finset.card_union_le Iη sr.L_ρ
    have hhw : (Iη.card : ℚ) ≤ ε ^ 2 * r / 16 := hw
    linarith [sr.card_le]
  have hhalf : (r : ℚ) / 8 ≤ ((r / 2 : Nat) : ℚ) := by
    have h1 : r ≤ 4 * (r / 2) := by omega
    have hq : (r : ℚ) ≤ 4 * ((r / 2 : Nat) : ℚ) := by exact_mod_cast h1
    linarith
  have hL0_le : L₀.card ≤ r / 2 := by
    have hq : (L₀.card : ℚ) ≤ ((r / 2 : Nat) : ℚ) := by
      have hcoef : ε ^ 2 / 8 ≤ 1 / 8 := by nlinarith
      have hr_nn : (0 : ℚ) ≤ r := Nat.cast_nonneg r
      have h1 : (L₀.card : ℚ) ≤ (1 / 8) * r := by
        calc (L₀.card : ℚ) ≤ (ε ^ 2 / 8) * r := by linarith
          _ ≤ (1 / 8) * r := mul_le_mul_of_nonneg_right hcoef hr_nn
      linarith
    exact Nat.cast_le.mp hq
  have hU_le : ((nbrSet G L₀).card : ℚ) ≤ d * (ε ^ 2 * r / 8) := by
    have hnat : (nbrSet G L₀).card ≤ d * L₀.card := by
      calc (nbrSet G L₀).card ≤ ∑ i ∈ L₀, (rowNbr G i).card := Finset.card_biUnion_le
        _ = ∑ _i ∈ L₀, d := Finset.sum_congr rfl fun i _ => card_rowNbr G i
        _ = d * L₀.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hq : ((nbrSet G L₀).card : ℚ) ≤ (d : ℚ) * (L₀.card : ℚ) := by exact_mod_cast hnat
    exact le_trans hq (mul_le_mul_of_nonneg_left hL0_q (Nat.cast_nonneg d))
  have hcν_eq : (1 - ε) * (d : ℚ) - (1 - 2 * ε) * (d : ℚ) = ε * d := by ring
  have hed_pos : (0 : ℚ) < ε * d := mul_pos hε0 (by exact_mod_cast hd)
  have hU_cap : ((nbrSet G L₀).card : ℚ) ≤ ((1 - ε) * d - (1 - 2 * ε) * d) * ((r / 2 : Nat) : ℚ) := by
    rw [hcν_eq]
    have h2 : d * (ε ^ 2 * r / 8) ≤ ε * d * ((r / 2 : Nat) : ℚ) := by
      calc d * (ε ^ 2 * r / 8) = ε * d * (ε * r / 8) := by ring
        _ ≤ ε * d * (r / 8) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hed_pos)
            have hε1 : ε ≤ 1 := by linarith
            nlinarith [Nat.cast_nonneg (α := ℚ) r]
        _ ≤ ε * d * ((r / 2 : Nat) : ℚ) := mul_le_mul_of_nonneg_left hhalf (le_of_lt hed_pos)
    exact le_trans hU_le h2
  have hL0_bdry : bdry G L₀ ⊆ nbrSet G L₀ := fun v hv => by
    obtain ⟨i, hi, hvi, _⟩ := (mem_bdry G L₀ v).mp hv
    exact (mem_nbrSet G L₀ v).mpr ⟨i, hi, hvi⟩
  have hν0 : 0 ≤ (1 - 2 * ε) * (d : ℚ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg d)
  have hc_sub := (IterMaxFrom_reach G (r / 2) ((1 - 2 * ε) * d) L₀ (nbrSet G L₀)).card_le
    hexp hν0 (by rw [hcν_eq]; exact hed_pos) (le_refl (r / 2)) hL0_le hL0_bdry hU_cap
  refine ⟨?_, hc_sub.2⟩
  have hdiv : ((nbrSet G L₀).card : ℚ) / ((1 - ε) * d - (1 - 2 * ε) * d) ≤ ε * r / 8 := by
    rw [hcν_eq, div_le_iff₀ hed_pos]
    calc ((nbrSet G L₀).card : ℚ) ≤ d * (ε ^ 2 * r / 8) := hU_le
      _ = (ε * r / 8) * (ε * d) := by ring
  exact le_trans hc_sub.1 hdiv

/-- Remaining graph after deleting `D_{F, ρ} ∪ N(D_{F, ρ})` stays an
`(r / 2, Δ, (1 - 2ε)Δ)`-boundary expander (`Lemma 8`). -/
theorem dangerousSet_rem_exp {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (r : Nat) (ε : ℚ)
    (sr : SelfReduction G f b r ε) {C : Clause (localVarCard G)} (F : FunctionalForm G C)
    (γ : ℚ) :
    IsSubBoundaryExpander G (dangerousSet G f b r ε sr F γ)
      (nbrSet G (dangerousSet G f b r ε sr F γ)) (r / 2) ((1 - 2 * ε) * d) := by
  refine IterMaxFrom_isSubBoundaryExpander G ((1 - 2 * ε) * d) _ _ ?_
  exact nbrSet_mono G (dangerousSet_subset_base G f b r ε sr F γ)

/-- Root exactness: when `heavySet G f b sr.ρ F (γ ^ 3) = ∅` (e.g. at the final empty clause `[]`),
`dangerousSet` equals `sr.L_ρ`. -/
theorem dangerousSet_empty_heavySet_eq {m n d r : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ε : ℚ)
    (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr4 : 4 ≤ r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (sr : SelfReduction G f b r ε) {C : Clause (localVarCard G)} (F : FunctionalForm G C)
    (γ : ℚ) (hhem : heavySet G f b sr.ρ F (γ ^ 3) = ∅) :
    dangerousSet G f b r ε sr F γ = sr.L_ρ := by
  have hbase : heavySet G f b sr.ρ F (γ ^ 3) ∪ sr.L_ρ = sr.L_ρ := by
    rw [hhem, Finset.empty_union]
  dsimp only [dangerousSet]
  rw [hbase]
  have hr_half : (r : ℚ) / 8 ≤ ((r / 2 : Nat) : ℚ) := by
    have h1 : r ≤ 4 * (r / 2) := by omega
    have hq : (r : ℚ) ≤ 4 * ((r / 2 : Nat) : ℚ) := by exact_mod_cast h1
    linarith
  have hL_le : sr.L_ρ.card ≤ r / 2 := by
    have hq : (sr.L_ρ.card : ℚ) ≤ ((r / 2 : Nat) : ℚ) := by
      have hcoef : ε ^ 2 / 16 ≤ 1 / 8 := by nlinarith
      have hr_nn : (0 : ℚ) ≤ r := Nat.cast_nonneg r
      have h1 : (sr.L_ρ.card : ℚ) ≤ (1 / 8) * r := by
        calc (sr.L_ρ.card : ℚ) ≤ (ε ^ 2 / 16) * r := by linarith [sr.card_le]
          _ ≤ (1 / 8) * r := mul_le_mul_of_nonneg_right hcoef hr_nn
      linarith
    exact Nat.cast_le.mp hq
  have hU_le : ((nbrSet G sr.L_ρ).card : ℚ) ≤ d * (ε ^ 2 * r / 16) := by
    have hnat : (nbrSet G sr.L_ρ).card ≤ d * sr.L_ρ.card := by
      calc (nbrSet G sr.L_ρ).card ≤ ∑ i ∈ sr.L_ρ, (rowNbr G i).card := Finset.card_biUnion_le
        _ = ∑ _i ∈ sr.L_ρ, d := Finset.sum_congr rfl fun i _ => card_rowNbr G i
        _ = d * sr.L_ρ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hq : ((nbrSet G sr.L_ρ).card : ℚ) ≤ (d : ℚ) * (sr.L_ρ.card : ℚ) := by exact_mod_cast hnat
    exact le_trans hq (mul_le_mul_of_nonneg_left sr.card_le (Nat.cast_nonneg d))
  have hed_pos : (0 : ℚ) < ε * d := mul_pos hε0 (by exact_mod_cast hd)
  have hU_cap : ((nbrSet G sr.L_ρ).card : ℚ) ≤
      ((1 - ε) * d - (1 - 2 * ε) * d) * ((r / 2 : Nat) : ℚ) := by
    have hdiff : (1 - ε) * (d : ℚ) - (1 - 2 * ε) * (d : ℚ) = ε * d := by ring
    rw [hdiff]
    have h2 : d * (ε ^ 2 * r / 16) ≤ ε * d * ((r / 2 : Nat) : ℚ) := by
      calc d * (ε ^ 2 * r / 16) = ε * d * (ε * r / 16) := by ring
        _ ≤ ε * d * (r / 8) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hed_pos)
            have hε1 : ε ≤ 1 := by linarith
            nlinarith [Nat.cast_nonneg (α := ℚ) r]
        _ ≤ ε * d * ((r / 2 : Nat) : ℚ) := mul_le_mul_of_nonneg_left hr_half (le_of_lt hed_pos)
    exact le_trans hU_le h2
  have hsr_rem : IsSubBoundaryExpander G sr.L_ρ (nbrSet G sr.L_ρ) r ((1 - 2 * ε) * d) := by
    rw [← sr.supp_eq]; exact sr.rem_exp
  exact IterMaxFrom_eq_self_of_subExpander G hsr_rem (le_refl (r / 2)) hL_le hexp
    (by
      have hcν : (1 - ε) * (d : ℚ) - (1 - 2 * ε) * (d : ℚ) = ε * d := by ring
      rw [hcν]
      exact hed_pos)
    (mul_nonneg (by linarith) (Nat.cast_nonneg d)) hU_cap

/-- **Locally Consistent Partial Assignment (`Definition 24`, `IsLocallyConsistent`):**
`σ` extends `sr.ρ`, has exact support `N(D_{F, ρ})`, does not kill `C`, and satisfies all output
constraints in `D_{F, ρ}`. -/
structure IsLocallyConsistent {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (r : Nat) (ε : ℚ)
    (sr : SelfReduction G f b r ε) (C : Clause (localVarCard G)) (F : FunctionalForm G C)
    (γ : ℚ) (σ : PartialAssign n) : Prop where
  -- `σ` extends `sr.ρ`.
  extends_sr : σ.Extends sr.ρ
  -- Exact support `σ.supp = N_G(D_{F, ρ})`.
  supp_eq : σ.supp = nbrSet G (dangerousSet G f b r ε sr F γ)
  -- Clause `C` is not killed by `σ^y`.
  not_killed : clauseIsKilledBy G σ C = false
  -- All constraints in `D_{F, ρ}` hold on every completion of `σ`.
  sat_dangerous : ∀ i ∈ dangerousSet G f b r ε sr F γ, ∀ x : Assignment n,
    σ.Agrees x → nwRowEval G f x i = b i

/-- At the final empty clause `[]`, the self-reduction assignment `sr.ρ` itself is locally
consistent for any functional form `F : FunctionalForm G []`. -/
theorem locallyConsistent_nil {m n d r : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ε : ℚ)
    (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr4 : 4 ≤ r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (sr : SelfReduction G f b r ε) (F : FunctionalForm G []) (γ : ℚ) :
    IsLocallyConsistent G f b r ε sr [] F γ sr.ρ := by
  have hhem : heavySet G f b sr.ρ F (γ ^ 3) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    have h0 : heavyHitCount f b sr.ρ F i = 0 := by
      dsimp only [heavyHitCount]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z _ ⟨_, _, hbag⟩
      dsimp only [FunctionalForm.bagFn] at hbag
      rw [decide_eq_true_eq] at hbag
      obtain ⟨l, hl, _⟩ := hbag
      cases F.bag_sub_clause i l hl
    have hpos := hh.1
    omega
  have hD_eq := dangerousSet_empty_heavySet_eq G f b ε hε0 hε3 hd hr4 hexp sr F γ hhem
  refine {
    extends_sr := PartialAssign.extends_refl sr.ρ
    supp_eq := by rw [hD_eq, sr.supp_eq]
    not_killed := by simp [clauseIsKilledBy]
    sat_dangerous := fun i hi x hx => sr.sat i (hD_eq ▸ hi) x hx
  }

/-- **`Lemma 25` (`locallyConsistent_extend`, `[P2-SOK22-CLOSURE-INCL]`):**
given a locally consistent assignment `σ` for `(C, F)` (`|D_{F,ρ}| ≤ ε r / 8`, `γ < 1 / 8`,
`2^⌊2εΔ⌋ * γ^2 ≤ 1`) and any row set `J` of size `|J| ≤ ε r / 4`, there exists an extension
`κ ⊇ σ` whose domain contains `N(D_{F, ρ}) ∪ N(J)`, that still satisfies `C|_{κ^y} ̸≡ 1`, and
that forces every constraint in `J`. Handles all three `Remark 13` cases rigorously. -/
theorem locallyConsistent_extend {m n d r : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ε : ℚ)
    (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr4 : 4 ≤ r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    {γ : ℚ} (hγ0 : 0 < γ) (hγ8 : γ < 1 / 8)
    (hγ2 : (2 ^ Nat.floor (2 * ε * d) : ℚ) * γ ^ 2 ≤ 1)
    (sr : SelfReduction G f b r ε) {C : Clause (localVarCard G)} (F : FunctionalForm G C)
    {σ : PartialAssign n} (hσ : IsLocallyConsistent G f b r ε sr C F γ σ)
    (hD_card : ((dangerousSet G f b r ε sr F γ).card : ℚ) ≤ ε * r / 8)
    (J : Finset (Fin m)) (hJ_card : (J.card : ℚ) ≤ ε * r / 4) :
    ∃ κ : PartialAssign n,
      κ.Extends σ ∧
      nbrSet G (dangerousSet G f b r ε sr F γ) ∪ nbrSet G J ⊆ κ.supp ∧
      clauseIsKilledBy G κ C = false ∧
      ∀ j ∈ J, ∀ x : Assignment n, κ.Agrees x → nwRowEval G f x j = b j := by
  let D := dangerousSet G f b r ε sr F γ
  let L₀ := D ∪ J
  let U := nbrSet G L₀
  let I_cl := IterMaxFrom G (r / 2) ((1 - 2 * ε) * d) L₀ U
  have hL0_q : (L₀.card : ℚ) ≤ 3 * ε * r / 8 := by
    have hu : (L₀.card : ℚ) ≤ (D.card : ℚ) + (J.card : ℚ) := by
      exact_mod_cast Finset.card_union_le D J
    linarith
  have hhalf : 3 * (r : ℚ) / 8 ≤ ((r / 2 : Nat) : ℚ) := by
    have h1 : 3 * r ≤ 8 * (r / 2) := by omega
    have hq : 3 * (r : ℚ) ≤ 8 * ((r / 2 : Nat) : ℚ) := by exact_mod_cast h1
    linarith
  have hL0_le : L₀.card ≤ r / 2 := by
    have hq : (L₀.card : ℚ) ≤ ((r / 2 : Nat) : ℚ) := by
      have hcoef : 3 * ε ≤ 3 := by linarith
      have hr_nn : (0 : ℚ) ≤ r := Nat.cast_nonneg r
      have h1 : (L₀.card : ℚ) ≤ 3 * r / 8 := by
        calc (L₀.card : ℚ) ≤ (3 * ε / 8) * r := by linarith
          _ ≤ (3 / 8) * r := mul_le_mul_of_nonneg_right (by linarith) hr_nn
          _ = 3 * r / 8 := by ring
      linarith
    exact Nat.cast_le.mp hq
  have hU_le : (U.card : ℚ) ≤ d * (3 * ε * r / 8) := by
    have hnat : U.card ≤ d * L₀.card := by
      calc U.card ≤ ∑ i ∈ L₀, (rowNbr G i).card := Finset.card_biUnion_le
        _ = ∑ _i ∈ L₀, d := Finset.sum_congr rfl fun i _ => card_rowNbr G i
        _ = d * L₀.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hq : (U.card : ℚ) ≤ (d : ℚ) * (L₀.card : ℚ) := by exact_mod_cast hnat
    exact le_trans hq (mul_le_mul_of_nonneg_left hL0_q (Nat.cast_nonneg d))
  have hed_pos : (0 : ℚ) < ε * d := mul_pos hε0 (by exact_mod_cast hd)
  have hcν_eq : (1 - ε) * (d : ℚ) - (1 - 2 * ε) * (d : ℚ) = ε * d := by ring
  have hU_cap : (U.card : ℚ) ≤ ((1 - ε) * d - (1 - 2 * ε) * d) * ((r / 2 : Nat) : ℚ) := by
    rw [hcν_eq]
    calc (U.card : ℚ) ≤ d * (3 * ε * r / 8) := hU_le
      _ = ε * d * (3 * r / 8) := by ring
      _ ≤ ε * d * ((r / 2 : Nat) : ℚ) := mul_le_mul_of_nonneg_left hhalf (le_of_lt hed_pos)
  have hL0_bdry : bdry G L₀ ⊆ U := fun v hv => by
    obtain ⟨i, hi, hvi, _⟩ := (mem_bdry G L₀ v).mp hv
    exact (mem_nbrSet G L₀ v).mpr ⟨i, hi, hvi⟩
  have hν0 : 0 ≤ (1 - 2 * ε) * (d : ℚ) := mul_nonneg (by linarith) (Nat.cast_nonneg d)
  have hν_pos : 0 < (1 - 2 * ε) * (d : ℚ) :=
    mul_pos (by linarith) (by exact_mod_cast hd)
  have hIcl_reach := IterMaxFrom_reach G (r / 2) ((1 - 2 * ε) * d) L₀ U
  have hIcl_base : L₀ ⊆ I_cl := hIcl_reach.subset_base
  have hIcl_card : I_cl.card ≤ r / 2 :=
    (hIcl_reach.card_le hexp hν0 (by rw [hcν_eq]; exact hed_pos)
      (le_refl (r / 2)) hL0_le hL0_bdry hU_cap).2
  have hIcl_exp : IsSubBoundaryExpander G I_cl (nbrSet G I_cl) (r / 2) ((1 - 2 * ε) * d) :=
    IterMaxFrom_isSubBoundaryExpander G ((1 - 2 * ε) * d) L₀ U (nbrSet_mono G hIcl_base)
  let I := I_cl \ D
  have hI_disj : Disjoint I D := Finset.sdiff_disjoint
  have hI_card : I.card ≤ r / 2 := le_trans (Finset.card_le_card Finset.sdiff_subset) hIcl_card
  have hD_rem := dangerousSet_rem_exp G f b r ε sr F γ
  obtain ⟨ord, hord_nd, hord_mem, hord_pref⟩ := exists_peeling_order G D (nbrSet G D) hD_rem I hI_disj hI_card
  have hkd_23 : Nat.floor (2 * ε * d) ≤ Nat.floor (3 * ε * d) := by
    refine Nat.floor_mono ?_
    have hεd : 0 ≤ ε * (d : ℚ) := mul_nonneg (le_of_lt hε0) (Nat.cast_nonneg d)
    linarith
  have h2ed_lt_d : Nat.floor (2 * ε * d) < d := by
    have h1 : (Nat.floor (2 * ε * d) : ℚ) ≤ 2 * ε * d := Nat.floor_le (by positivity)
    have hd_pos : (0 : ℚ) < d := by exact_mod_cast hd
    have hlt : (Nat.floor (2 * ε * d) : ℚ) < (d : ℚ) := by nlinarith
    exact Nat.cast_lt.mp hlt
  have h3γ2_lt : 3 * (2 ^ Nat.floor (2 * ε * d) : ℚ) * γ ^ 3 < 1 := by
    have hpow_nn : (0 : ℚ) ≤ (2 ^ Nat.floor (2 * ε * d) : ℚ) * γ ^ 2 := by positivity
    calc 3 * (2 ^ Nat.floor (2 * ε * d) : ℚ) * γ ^ 3
        = (3 * γ) * ((2 ^ Nat.floor (2 * ε * d) : ℚ) * γ ^ 2) := by ring
      _ ≤ (3 * γ) * 1 := mul_le_mul_of_nonneg_left hγ2 (by positivity)
      _ = 3 * γ := mul_one _
      _ < 3 * (1 / 8) := by linarith
      _ < 1 := by norm_num
  have hbuild : ∀ k : Nat, k ≤ ord.length →
      ∃ κ : PartialAssign n,
        κ.Extends σ ∧
        κ.supp = nbrSet G D ∪ nbrSet G (ord.take k).toFinset ∧
        (∀ i ∈ D ∪ (ord.take k).toFinset, ∀ x : Assignment n, κ.Agrees x → nwRowEval G f x i = b i) ∧
        (∀ t : Nat, (ht : t < k) → (htl : t < ord.length) →
          F.bagFn (ord[t]'htl) (κ.apply (fun _ => false)) = false) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨σ, PartialAssign.extends_refl σ, ?_, ?_, fun _ ht => by cases ht⟩
        · dsimp only [D]; simp [hσ.supp_eq, nbrSet]
        · intro i hi x hx
          simp only [List.take_zero, List.toFinset_nil, Finset.union_empty] at hi
          exact hσ.sat_dangerous i hi x hx
    | succ k ih =>
        intro hk_le
        have hk : k < ord.length := hk_le
        obtain ⟨κ, hκ_σ, hκ_supp, hκ_sat, hκ_bags⟩ := ih (Nat.le_of_succ_le hk_le)
        let v := ord[k]'hk
        have hvI : v ∈ I := (hord_mem v).mp (List.getElem_mem hk)
        have hvD : v ∉ D := (Finset.mem_sdiff.mp hvI).2
        have hvIη : v ∉ heavySet G f b sr.ρ F (γ ^ 3) := fun h =>
          hvD (dangerousSet_subset_base G f b r ε sr F γ (Finset.mem_union_left _ h))
        have hvLρ : v ∉ sr.L_ρ := fun h =>
          hvD (dangerousSet_subset_base G f b r ε sr F γ (Finset.mem_union_right _ h))
        have hκ_sr : κ.Extends sr.ρ := PartialAssign.extends_trans hκ_σ hσ.extends_sr
        have hrb_sub : rowBdry G (ord.take (k + 1)).toFinset v \ nbrSet G D ⊆ rowNbr G v \ κ.supp := by
          intro u hu
          obtain ⟨hurb, huD⟩ := Finset.mem_sdiff.mp hu
          obtain ⟨huv, huniq⟩ := (mem_rowBdry G _ _ u).mp hurb
          refine Finset.mem_sdiff.mpr ⟨huv, fun huκ => ?_⟩
          rw [hκ_supp, Finset.mem_union] at huκ
          rcases huκ with h1 | h2
          · exact huD h1
          · obtain ⟨w, hw, huw⟩ := (mem_nbrSet G _ u).mp h2
            rw [List.mem_toFinset] at hw
            have hne : w ≠ v := by
              intro hweq
              subst hweq
              have hnd_take : (ord.take (k + 1)).Nodup := hord_nd.sublist (List.take_sublist _ _)
              rw [List.take_succ_eq_append_getElem hk] at hnd_take
              have hp := List.nodup_append.mp hnd_take
              exact hp.2.2 _ hw _ List.mem_cons_self rfl
            have hw_in : w ∈ (ord.take (k + 1)).toFinset := by
              rw [List.mem_toFinset]
              exact (List.take_sublist_take_left (Nat.le_succ k)).subset hw
            exact huniq w hw_in hne huw
        have hrb_ge : ((1 - 2 * ε) * d : ℚ) ≤ ((rowNbr G v \ κ.supp).card : ℚ) := by
          have h1 := hord_pref k hk
          have h2 : ((rowBdry G (ord.take (k + 1)).toFinset v \ nbrSet G D).card : ℚ) ≤
              ((rowNbr G v \ κ.supp).card : ℚ) := by
            exact_mod_cast Finset.card_le_card hrb_sub
          exact le_trans h1 h2
        have hvars_eq : varsOf G v = rowNbr G v := by
          ext u; simp [mem_varsOf, mem_rowNbr]
        have hpart : (rowNbr G v \ κ.supp).card + (κ.supp ∩ varsOf G v).card = d := by
          rw [hvars_eq, Finset.inter_comm]
          calc (rowNbr G v \ κ.supp).card + (rowNbr G v ∩ κ.supp).card
              = (rowNbr G v).card := Finset.card_sdiff_add_card_inter (rowNbr G v) κ.supp
            _ = d := card_rowNbr G v
        have hsz₂ : (κ.supp ∩ varsOf G v).card ≤ Nat.floor (2 * ε * d) := by
          apply Nat.le_floor
          have hpq : ((rowNbr G v \ κ.supp).card : ℚ) + ((κ.supp ∩ varsOf G v).card : ℚ) =
              (d : ℚ) := by exact_mod_cast hpart
          linarith
        have hsz₃ : (κ.supp ∩ varsOf G v).card ≤ Nat.floor (3 * ε * d) := le_trans hsz₂ hkd_23
        have hpre_ge : (1 / 4 : ℚ) * (2 ^ (d - Nat.floor (2 * ε * d)) : ℚ) ≤
            (preimageCount G f b κ v : ℚ) := by
          have h1 := hbal v (pullPartial G v κ) (by rw [pullPartial_size_eq]; exact hsz₃) (b v)
          have hpow : (2 ^ (d - Nat.floor (2 * ε * d)) : ℚ) ≤
              (2 ^ (d - (pullPartial G v κ).size) : ℚ) := by
            rw [pullPartial_size_eq]
            exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hsz₂ d)
          exact le_trans (mul_le_mul_of_nonneg_left hpow (by norm_num)) h1
        let pre := localPreimages G f b κ v
        let hits := pre.filter fun z => F.bagFn v (localToGlobal G v z) = true
        have hhits_sub : hits ⊆ Finset.univ.filter fun z : Fin d → Bool =>
            LocalAgrees G v sr.ρ z ∧ f v z = b v ∧ F.bagFn v (localToGlobal G v z) = true := by
          intro z hz
          obtain ⟨hz_pre, hz_bag⟩ := Finset.mem_filter.mp hz
          obtain ⟨hz_agr, hz_f⟩ := (Finset.mem_filter.mp hz_pre).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            localAgrees_of_extends G v hκ_sr hz_agr, hz_f, hz_bag⟩
        have hhits_le_sr : (hits.card : ℚ) ≤ (heavyHitCount f b sr.ρ F v : ℚ) := by
          exact_mod_cast Finset.card_le_card hhits_sub
        have hhits_lt_pre : hits.card < pre.card := by
          have hpre_pos_q : (0 : ℚ) < (pre.card : ℚ) := by
            rw [card_localPreimages]
            have h2k_pos : (0 : ℚ) < (1 / 4 : ℚ) * (2 ^ (d - Nat.floor (2 * ε * d)) : ℚ) := by
              positivity
            exact lt_of_lt_of_le h2k_pos hpre_ge
          by_cases hh0 : heavyHitCount f b sr.ρ F v = 0
          · have hhits0 : hits.card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast (hh0 ▸ hhits_le_sr))
            have hpre_pos_nat : 0 < pre.card := by exact_mod_cast hpre_pos_q
            omega
          · have hnot_heavy : ¬ IsHeavyBit G f b sr.ρ F (γ ^ 3) v := fun h =>
              hvIη (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hh_lt : (heavyHitCount f b sr.ρ F v : ℚ) <
                γ ^ 3 * (preimageCount G f b sr.ρ v : ℚ) := by
              by_contra hge
              push Not at hge
              exact hnot_heavy ⟨Nat.pos_of_ne_zero hh0, hge⟩
            have hpre_sr_le : (preimageCount G f b sr.ρ v : ℚ) ≤ (3 / 4 : ℚ) * (2 ^ d : ℚ) :=
              preimageCount_le_of_balanced G b (hbal v) sr.ρ
            have hpow_split : (2 ^ d : ℚ) =
                (2 ^ Nat.floor (2 * ε * d) : ℚ) * (2 ^ (d - Nat.floor (2 * ε * d)) : ℚ) := by
              exact_mod_cast (show 2 ^ d = 2 ^ Nat.floor (2 * ε * d) * 2 ^ (d - Nat.floor (2 * ε * d))
                by rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt h2ed_lt_d)])
            have hlt_q : (hits.card : ℚ) < (pre.card : ℚ) := by
              have hγ3_pos : 0 < γ ^ 3 := pow_pos hγ0 3
              have h1 : γ ^ 3 * (preimageCount G f b sr.ρ v : ℚ) ≤
                  γ ^ 3 * ((3 / 4 : ℚ) * (2 ^ d : ℚ)) :=
                mul_le_mul_of_nonneg_left hpre_sr_le (le_of_lt hγ3_pos)
              have h2 : γ ^ 3 * ((3 / 4 : ℚ) * (2 ^ d : ℚ)) =
                  (3 * (2 ^ Nat.floor (2 * ε * d) : ℚ) * γ ^ 3) *
                    ((1 / 4 : ℚ) * (2 ^ (d - Nat.floor (2 * ε * d)) : ℚ)) := by
                rw [hpow_split]; ring
              have h3 : (3 * (2 ^ Nat.floor (2 * ε * d) : ℚ) * γ ^ 3) *
                    ((1 / 4 : ℚ) * (2 ^ (d - Nat.floor (2 * ε * d)) : ℚ)) <
                  1 * ((1 / 4 : ℚ) * (2 ^ (d - Nat.floor (2 * ε * d)) : ℚ)) :=
                mul_lt_mul_of_pos_right h3γ2_lt (by positivity)
              rw [card_localPreimages]
              linarith
            exact Nat.cast_lt.mp hlt_q
        have hex_z : ∃ z ∈ pre, F.bagFn v (localToGlobal G v z) = false := by
          by_contra hnone
          push Not at hnone
          have hsub : pre ⊆ hits := fun z hz => Finset.mem_filter.mpr
            ⟨hz, Bool.eq_true_of_not_eq_false (hnone z hz)⟩
          have hle := Finset.card_le_card hsub
          omega
        obtain ⟨z, hz_pre, hz_bag⟩ := hex_z
        obtain ⟨hz_agr, hz_f⟩ := (Finset.mem_filter.mp hz_pre).2
        let κ' := extendWithLocal G v κ z
        have hκ'_κ : κ'.Extends κ := extendWithLocal_extends G v hz_agr
        have htake_succ : (ord.take (k + 1)).toFinset = insert v (ord.take k).toFinset := by
          ext w
          rw [List.mem_toFinset, List.take_succ_eq_append_getElem hk, List.mem_append,
            List.mem_singleton, Finset.mem_insert, List.mem_toFinset]
          exact or_comm
        refine ⟨κ', PartialAssign.extends_trans hκ'_κ hκ_σ, ?_, ?_, ?_⟩
        · rw [htake_succ]
          ext u
          simp only [κ', extendWithLocal, PartialAssign.mem_supp, Finset.mem_union,
            mem_nbrSet, Finset.mem_insert]
          by_cases hu : u ∈ varsOf G v
          · obtain ⟨p, hp⟩ := (mem_varsOf G v u).mp hu
            simp only [hu, Option.isSome_some, ↓reduceIte, true_iff]
            exact Or.inr ⟨v, Or.inl rfl, (mem_rowNbr G v u).mpr ⟨p, hp⟩⟩
          · simp only [hu, ↓reduceIte, ← PartialAssign.mem_supp, hκ_supp, Finset.mem_union,
              mem_nbrSet]
            constructor
            · rintro (h | ⟨i, hi, hui⟩)
              · exact Or.inl h
              · exact Or.inr ⟨i, Or.inr hi, hui⟩
            · rintro (h | ⟨i, rfl | hi, hui⟩)
              · exact Or.inl h
              · exact False.elim (hu ((mem_varsOf G v u).mpr ((mem_rowNbr G v u).mp hui)))
              · exact Or.inr ⟨i, hi, hui⟩
        · intro i hi x hx
          rw [htake_succ, Finset.union_insert, Finset.mem_insert] at hi
          rcases hi with rfl | hi_prev
          · have heq : (fun p => x (G.nbr v p)) = z := by
              funext p
              have hp_vars : G.nbr v p ∈ varsOf G v := (mem_varsOf G v _).mpr ⟨p, rfl⟩
              exact hx (G.nbr v p) (z p) (by
                simp [κ', extendWithLocal, hp_vars, localToGlobal_nbr])
            dsimp only [nwRowEval]; rw [heq]; exact hz_f
          · exact hκ_sat i hi_prev x (PartialAssign.agrees_of_extends hκ'_κ hx)
        · intro t ht htl
          by_cases htk : t = k
          · subst htk
            have hagr : ∀ u ∈ varsOf G v,
                κ'.apply (fun _ => false) u = localToGlobal G v z u := fun u hu => by
              simp [κ', PartialAssign.apply, extendWithLocal, hu]
            rw [F.bagFn_dependsOnlyOn v _ _ hagr]
            exact hz_bag
          · have ht_lt : t < k := by omega
            have hsub_t : varsOf G (ord[t]'htl) ⊆ κ.supp := by
              intro u hu
              rw [hκ_supp]
              refine Finset.mem_union_right _ ((mem_nbrSet G _ u).mpr ⟨ord[t]'htl, ?_,
                (mem_rowNbr G _ u).mpr ((mem_varsOf G _ u).mp hu)⟩)
              rw [List.mem_toFinset]
              let tk := ord.take k
              have hget_tk : tk[t]'(by
                  simp only [tk, List.length_take, lt_min_iff]; exact ⟨ht_lt, htl⟩) = ord[t]'htl :=
                List.getElem_take
              rw [← hget_tk]
              exact List.getElem_mem _
            have hagr : ∀ u ∈ varsOf G (ord[t]'htl),
                κ'.apply (fun _ => false) u = κ.apply (fun _ => false) u := fun u hu => by
              have hu_supp := hsub_t hu
              rw [PartialAssign.mem_supp] at hu_supp
              cases hku : κ u with
              | none => rw [hku] at hu_supp; cases hu_supp
              | some bit => simp [PartialAssign.apply, hku, hκ'_κ u bit hku]
            rw [F.bagFn_dependsOnlyOn (ord[t]'htl) _ _ hagr]
            exact hκ_bags t ht_lt htl
  obtain ⟨κ, hκ_σ, hκ_supp, hκ_sat, hκ_bags⟩ := hbuild ord.length (le_refl _)
  have htake_all : (ord.take ord.length).toFinset = I := by
    ext x
    rw [List.take_length, List.mem_toFinset, hord_mem]
  have hκ_supp_eq : κ.supp = nbrSet G I_cl := by
    rw [hκ_supp, htake_all]
    ext u
    simp only [Finset.mem_union, mem_nbrSet, I]
    constructor
    · rintro (⟨a, ha, hu⟩ | ⟨a, ha, hu⟩)
      · exact ⟨a, hIcl_base (Finset.mem_union_left _ ha), hu⟩
      · exact ⟨a, (Finset.mem_sdiff.mp ha).1, hu⟩
    · rintro ⟨a, ha, hu⟩
      by_cases haD : a ∈ D
      · exact Or.inl ⟨a, haD, hu⟩
      · exact Or.inr ⟨a, Finset.mem_sdiff.mpr ⟨ha, haD⟩, hu⟩
  refine ⟨κ, hκ_σ, ?_, ?_, ?_⟩
  · rw [hκ_supp_eq]
    refine Finset.union_subset (nbrSet_mono G (subset_trans Finset.subset_union_left hIcl_base))
      (nbrSet_mono G (subset_trans Finset.subset_union_right hIcl_base))
  · by_contra hkill
    have hkill_true : clauseIsKilledBy G κ C = true := Bool.eq_true_of_not_eq_false hkill
    obtain ⟨l, hlC, hall⟩ := (clauseIsKilledBy_eq_true_iff G κ C).mp hkill_true
    obtain ⟨v, hl_bag⟩ := F.clause_covered l hlC
    by_cases hfull : varsOf G v ⊆ κ.supp
    · have hv_nbr : rowNbr G v ⊆ nbrSet G I_cl := by
        intro u hu
        exact hκ_supp_eq ▸ hfull ((mem_varsOf G v u).mpr ((mem_rowNbr G v u).mp hu))
      have hv_in : v ∈ I_cl :=
        IterMaxFrom_mem_of_rowNbr_subset G hν_pos (by omega : 1 ≤ r / 2) L₀ U
          (nbrSet_mono G hIcl_base) hv_nbr
      by_cases hvD : v ∈ D
      · have hv_supp_σ : varsOf G v ⊆ σ.supp := by
          rw [hσ.supp_eq]
          exact rowNbr_subset_nbrSet G hvD
        have hkill_σ : clauseIsKilledBy G σ C = true := by
          refine (clauseIsKilledBy_eq_true_iff G σ C).mpr ⟨l, hlC, fun x => ?_⟩
          have hagr : ∀ u ∈ varsOf G v, σ.apply x u = κ.apply x u := fun u hu => by
            have hu_supp := hv_supp_σ hu
            rw [PartialAssign.mem_supp] at hu_supp
            cases hsu : σ u with
            | none => rw [hsu] at hu_supp; cases hu_supp
            | some bit => simp [PartialAssign.apply, hsu, hκ_σ u bit hsu]
          dsimp only [restrictFn]
          rw [F.bag_local v l hl_bag _ _ hagr]
          exact hall x
        rw [hσ.not_killed] at hkill_σ
        cases hkill_σ
      · have hvI : v ∈ I := Finset.mem_sdiff.mpr ⟨hv_in, hvD⟩
        obtain ⟨t, ht_lt, hget_t⟩ := List.mem_iff_getElem.mp ((hord_mem v).mpr hvI)
        have hbag0 := hκ_bags t ht_lt ht_lt
        rw [hget_t] at hbag0
        have hbag1 : F.bagFn v (κ.apply (fun _ => false)) = true := by
          dsimp only [FunctionalForm.bagFn]
          rw [decide_eq_true_eq]
          exact ⟨l, hl_bag, hall (fun _ => false)⟩
        rw [hbag0] at hbag1
        cases hbag1
    · by_cases hsmall : (κ.supp ∩ varsOf G v).card ≤ Nat.floor (2 * ε * d)
      · have hvD : v ∉ D := fun h => hfull (fun u hu => by
          rw [hκ_supp_eq]
          exact rowNbr_subset_nbrSet G (hIcl_base (Finset.mem_union_left _ h))
            ((mem_rowNbr G v u).mpr ((mem_varsOf G v u).mp hu)))
        have hvIη : v ∉ heavySet G f b sr.ρ F (γ ^ 3) := fun h =>
          hvD (dangerousSet_subset_base G f b r ε sr F γ (Finset.mem_union_left _ h))
        have hκ_sr : κ.Extends sr.ρ := PartialAssign.extends_trans hκ_σ hσ.extends_sr
        have hsz₃ : (κ.supp ∩ varsOf G v).card ≤ Nat.floor (3 * ε * d) := le_trans hsmall hkd_23
        have hpre_ge : (1 / 4 : ℚ) * (2 ^ (d - Nat.floor (2 * ε * d)) : ℚ) ≤
            (preimageCount G f b κ v : ℚ) := by
          have h1 := hbal v (pullPartial G v κ) (by rw [pullPartial_size_eq]; exact hsz₃) (b v)
          have hpow : (2 ^ (d - Nat.floor (2 * ε * d)) : ℚ) ≤
              (2 ^ (d - (pullPartial G v κ).size) : ℚ) := by
            rw [pullPartial_size_eq]
            exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hsmall d)
          exact le_trans (mul_le_mul_of_nonneg_left hpow (by norm_num)) h1
        have hpre_le_hit : preimageCount G f b κ v ≤ heavyHitCount f b sr.ρ F v := by
          refine Finset.card_le_card fun z hz => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          refine ⟨localAgrees_of_extends G v hκ_sr hz.1, hz.2, ?_⟩
          dsimp only [FunctionalForm.bagFn]
          rw [decide_eq_true_eq]
          refine ⟨l, hl_bag, ?_⟩
          have hagr := apply_localToGlobal_eq_on_varsOf G v hz.1
          rw [← F.bag_local v l hl_bag _ _ hagr]
          exact hall (localToGlobal G v z)
        have hhit_pos : 0 < heavyHitCount f b sr.ρ F v := by
          have h2k_pos : (0 : ℚ) < (1 / 4 : ℚ) * (2 ^ (d - Nat.floor (2 * ε * d)) : ℚ) := by
            positivity
          have h1 : (0 : ℚ) < (preimageCount G f b κ v : ℚ) := lt_of_lt_of_le h2k_pos hpre_ge
          have h2 : 0 < preimageCount G f b κ v := by exact_mod_cast h1
          omega
        have hpre_sr_le : (preimageCount G f b sr.ρ v : ℚ) ≤ (3 / 4 : ℚ) * (2 ^ d : ℚ) :=
          preimageCount_le_of_balanced G b (hbal v) sr.ρ
        have hpow_split : (2 ^ d : ℚ) =
            (2 ^ Nat.floor (2 * ε * d) : ℚ) * (2 ^ (d - Nat.floor (2 * ε * d)) : ℚ) := by
          exact_mod_cast (show 2 ^ d = 2 ^ Nat.floor (2 * ε * d) * 2 ^ (d - Nat.floor (2 * ε * d))
            by rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt h2ed_lt_d)])
        have hheavy : IsHeavyBit G f b sr.ρ F (γ ^ 3) v := by
          refine ⟨hhit_pos, ?_⟩
          have hγ3_pos : 0 < γ ^ 3 := pow_pos hγ0 3
          have h1 : γ ^ 3 * (preimageCount G f b sr.ρ v : ℚ) ≤
              γ ^ 3 * ((3 / 4 : ℚ) * (2 ^ d : ℚ)) :=
            mul_le_mul_of_nonneg_left hpre_sr_le (le_of_lt hγ3_pos)
          have h2 : γ ^ 3 * ((3 / 4 : ℚ) * (2 ^ d : ℚ)) =
              (3 * (2 ^ Nat.floor (2 * ε * d) : ℚ) * γ ^ 3) *
                ((1 / 4 : ℚ) * (2 ^ (d - Nat.floor (2 * ε * d)) : ℚ)) := by
            rw [hpow_split]; ring
          have h3 : (3 * (2 ^ Nat.floor (2 * ε * d) : ℚ) * γ ^ 3) *
                ((1 / 4 : ℚ) * (2 ^ (d - Nat.floor (2 * ε * d)) : ℚ)) ≤
              1 * ((1 / 4 : ℚ) * (2 ^ (d - Nat.floor (2 * ε * d)) : ℚ)) :=
            mul_le_mul_of_nonneg_right (le_of_lt h3γ2_lt) (by positivity)
          have hle_hit_q : (preimageCount G f b κ v : ℚ) ≤ (heavyHitCount f b sr.ρ F v : ℚ) := by
            exact_mod_cast hpre_le_hit
          linarith
        exact hvIη (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hheavy⟩)
      · have hbig : Nat.floor (2 * ε * d) + 1 ≤ (κ.supp ∩ varsOf G v).card := by omega
        have hvIcl : v ∉ I_cl := fun h => hfull fun u hu => by
          rw [hκ_supp_eq]
          exact rowNbr_subset_nbrSet G h ((mem_rowNbr G v u).mpr ((mem_varsOf G v u).mp hu))
        have h1 := hIcl_exp {v} (Finset.disjoint_singleton_left.mpr hvIcl) (by simpa using (by omega : 1 ≤ r / 2))
        have hvars_eq : varsOf G v = rowNbr G v := by ext u; simp [mem_varsOf, mem_rowNbr]
        have hrem_eq : remBdry G (nbrSet G I_cl) {v} = rowNbr G v \ κ.supp := by
          rw [hκ_supp_eq]
          ext u
          simp only [remBdry, Finset.mem_sdiff, mem_bdry, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨w, rfl, huw, _⟩, huN⟩; exact ⟨huw, huN⟩
          · rintro ⟨huv, huN⟩; exact ⟨⟨v, rfl, huv, fun _ rfl _ => rfl⟩, huN⟩
        have hpart : (rowNbr G v \ κ.supp).card + (κ.supp ∩ varsOf G v).card = d := by
          rw [hvars_eq, Finset.inter_comm]
          calc (rowNbr G v \ κ.supp).card + (rowNbr G v ∩ κ.supp).card
              = (rowNbr G v).card := Finset.card_sdiff_add_card_inter (rowNbr G v) κ.supp
            _ = d := card_rowNbr G v
        rw [hrem_eq, Finset.card_singleton, Nat.cast_one, mul_one] at h1
        have hfl := Nat.lt_floor_add_one (2 * ε * d)
        have hbig_q : (Nat.floor (2 * ε * d) : ℚ) + 1 ≤ ((κ.supp ∩ varsOf G v).card : ℚ) := by
          exact_mod_cast hbig
        have hpart_q : ((rowNbr G v \ κ.supp).card : ℚ) + ((κ.supp ∩ varsOf G v).card : ℚ) =
            (d : ℚ) := by exact_mod_cast hpart
        linarith
  · intro j hj x hx
    rw [htake_all] at hκ_sat
    by_cases hjD : j ∈ D
    · exact hκ_sat j (Finset.mem_union_left _ hjD) x hx
    · have hjI : j ∈ I := Finset.mem_sdiff.mpr ⟨hIcl_base (Finset.mem_union_right _ hj), hjD⟩
      exact hκ_sat j (Finset.mem_union_right _ hjI) x hx

private theorem dagStepsValid_getElem {n : Nat} {cnf : CNF n} {steps : List (DAGResStep n)}
    (hval : dagStepsValid cnf [] steps = true) (idx : Nat) (hidx : idx < steps.length) :
    (steps[idx]'hidx).isValid cnf ((steps.take idx).map DAGResStep.clause) = true := by
  suffices hgen : ∀ (prev : List (Clause n)) (rem : List (DAGResStep n)),
      dagStepsValid cnf prev rem = true →
      ∀ idx : Nat, (hidx : idx < rem.length) →
        (rem[idx]'hidx).isValid cnf (prev ++ (rem.take idx).map DAGResStep.clause) = true by
    simpa using hgen [] steps hval idx hidx
  intro prev rem
  induction rem generalizing prev with
  | nil => intro _ idx hidx; cases hidx
  | cons s ss ih =>
      intro hv idx hidx
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      cases idx with
      | zero => simpa using hv.1
      | succ k =>
          have hk : k < ss.length := Nat.succ_lt_succ_iff.mp hidx
          have h1 := ih (prev ++ [s.clause]) hv.2 k hk
          simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using h1

/-- **`Theorem 26` (`heavyWidth_lower_bound`, `[P2-SOK22-CLOSURE-INCL]`, `[SOK22-E3]`):**
under `(r, Δ, (1 - ε)Δ)`-boundary expansion (`0 < ε < 1/3`, `1 ≤ Δ`, `4 ≤ ε * r`),
`(1/4, ⌊3εΔ⌋)`-balanced predicates, `0 < γ < 1/8` with `2^⌊2εΔ⌋ * γ^2 ≤ 1`, and a
`SelfReduction sr`, **no** `DAGResProof (prgCNFRestricted G f b sr.L_ρ sr.ρ)` can have
`γ^3`-heavy width `w ≤ ε^2 r / 16` (`(ε^2 r / 16 : ℚ) < w` universally). -/
theorem heavyWidth_lower_bound {m n d r : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ε : ℚ)
    (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hεr : 4 ≤ ε * r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    {γ : ℚ} (hγ0 : 0 < γ) (hγ8 : γ < 1 / 8)
    (hγ2 : (2 ^ Nat.floor (2 * ε * d) : ℚ) * γ ^ 2 ≤ 1)
    (sr : SelfReduction G f b r ε)
    (π : DAGResProof (prgCNFRestricted G f b sr.L_ρ sr.ρ))
    (w : Nat) (hw_le : (w : ℚ) ≤ ε ^ 2 * r / 16)
    (hhw : HasProofHeavyWidth G f b sr.ρ π (γ ^ 3) w) : False := by
  have hr4 : 4 ≤ r := by
    have h1 : (4 : ℚ) ≤ ε * (r : ℚ) := hεr
    have hlt : (4 : ℚ) < (r : ℚ) := by nlinarith
    exact Nat.le_of_lt (Nat.cast_lt.mp hlt)
  let F_at (idx : Nat) (hidx : idx < π.steps.length) :
      FunctionalForm G (π.steps[idx]'hidx).clause :=
    Classical.choose (hhw (π.steps[idx]'hidx) (List.getElem_mem hidx))
  have hF_hw : ∀ idx (hidx : idx < π.steps.length),
      heavyWidth G f b sr.ρ (F_at idx hidx) (γ ^ 3) ≤ w :=
    fun idx hidx => Classical.choose_spec (hhw (π.steps[idx]'hidx) (List.getElem_mem hidx))
  have hD_card_at : ∀ idx (hidx : idx < π.steps.length),
      ((dangerousSet G f b r ε sr (F_at idx hidx) γ).card : ℚ) ≤ ε * r / 8 := fun idx hidx =>
    (dangerousSet_card_le G f b ε hε0 hε3 hd hr4 hexp sr (F_at idx hidx) γ
      (le_trans (by exact_mod_cast hF_hw idx hidx) hw_le)).1
  have hcontra : ∀ idx : Nat, (hidx : idx < π.steps.length) →
      ∀ σ : PartialAssign n, IsLocallyConsistent G f b r ε sr (π.steps[idx]'hidx).clause
        (F_at idx hidx) γ σ → False := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | h idx ih =>
        intro hidx σ hσ
        have hstep_val := dagStepsValid_getElem π.valid idx hidx
        let prev := (π.steps.take idx).map DAGResStep.clause
        have hprev_eq : ∀ {j : Nat} {c₀ : Clause (localVarCard G)},
            prev[j]? = some c₀ → ∃ hj : j < idx, (π.steps[j]'(lt_trans hj hidx)).clause = c₀ := by
          intro j c₀ hget
          have hj_len : j < prev.length := (List.getElem?_eq_some_iff.mp hget).1
          have hj : j < idx := by
            dsimp only [prev] at hj_len
            rw [List.length_map, List.length_take] at hj_len
            omega
          refine ⟨hj, ?_⟩
          have hval_j := (List.getElem?_eq_some_iff.mp hget).2
          dsimp only [prev] at hval_j
          simpa [List.getElem_map, List.getElem_take] using hval_j
        cases hs : π.steps[idx]'hidx with
        | axiomClause c =>
            have hc_mem : c ∈ prgCNFRestricted G f b sr.L_ρ sr.ρ := by
              have hv := hstep_val
              rw [hs] at hv
              exact of_decide_eq_true hv
            obtain ⟨i, hi_not, _, _, hc_loc, hc_ent⟩ :=
              (mem_prgCNFRestricted_iff G f b sr.L_ρ sr.ρ c).mp hc_mem
            have hc_eq : (π.steps[idx]'hidx).clause = c := by rw [hs]; rfl
            have hJ_card : (({i} : Finset (Fin m)).card : ℚ) ≤ ε * r / 4 := by
              rw [Finset.card_singleton, Nat.cast_one]
              linarith
            obtain ⟨κ, hκ_σ, hκ_supp, hκ_nk, hκ_sat⟩ :=
              locallyConsistent_extend G f b ε hε0 hε3 hd hr4 hexp hbal hγ0 hγ8 hγ2 sr
                (F_at idx hidx) hσ (hD_card_at idx hidx) {i} hJ_card
            rw [hc_eq] at hκ_nk
            have hi_supp : varsOf G i ⊆ κ.supp := fun u hu =>
              hκ_supp (Finset.mem_union_right _
                ((mem_nbrSet G {i} u).mpr ⟨i, Finset.mem_singleton_self i,
                  (mem_rowNbr G i u).mpr ((mem_varsOf G i u).mp hu)⟩))
            let x₀ := κ.apply (fun _ => false)
            have hx₀_sr : sr.ρ.Agrees x₀ :=
              PartialAssign.agrees_of_extends (PartialAssign.extends_trans hκ_σ hσ.extends_sr)
                (κ.apply_agrees _)
            have hx₀_row : nwRowEval G f x₀ i = b i :=
              hκ_sat i (Finset.mem_singleton_self i) x₀ (κ.apply_agrees _)
            have hev := hc_ent x₀ hx₀_sr hx₀_row
            rw [PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff] at hev
            obtain ⟨l, hl, hevl⟩ := hev
            have hkill : clauseIsKilledBy G κ c = true := by
              refine (clauseIsKilledBy_eq_true_iff G κ c).mpr ⟨l, hl, fun y => ?_⟩
              have hagr : ∀ u ∈ varsOf G i, κ.apply y u = x₀ u := fun u hu => by
                have hus := hi_supp hu
                rw [PartialAssign.mem_supp] at hus
                cases hku : κ u with
                | none => rw [hku] at hus; cases hus
                | some bit => simp [PartialAssign.apply, x₀, hku]
              dsimp only [restrictFn]
              rw [hc_loc l hl (κ.apply y) x₀ hagr]
              exact beq_iff_eq.mp ((lit_eval_normalAssign G x₀ l).symm.trans hevl)
            rw [hκ_nk] at hkill
            cases hkill
        | weaken j c =>
            have hv := hstep_val
            rw [hs] at hv
            dsimp only [DAGResStep.isValid] at hv
            rcases hget : prev[j]? with _ | c₀
            · rw [hget] at hv; cases hv
            · rw [hget] at hv
              have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl =>
                of_decide_eq_true (List.all_eq_true.mp hv l hl)
              obtain ⟨hj, hcj⟩ := hprev_eq hget
              have hj_len : j < π.steps.length := lt_trans hj hidx
              have hc_eq : (π.steps[idx]'hidx).clause = c := by rw [hs]; rfl
              let J := dangerousSet G f b r ε sr (F_at j hj_len) γ
              have hJ_card : (J.card : ℚ) ≤ ε * r / 4 := by
                have h1 := hD_card_at j hj_len
                have hεr_nn : 0 ≤ ε * (r : ℚ) := mul_nonneg (le_of_lt hε0) (Nat.cast_nonneg r)
                linarith
              obtain ⟨κ, hκ_σ, hκ_supp, hκ_nk, hκ_sat⟩ :=
                locallyConsistent_extend G f b ε hε0 hε3 hd hr4 hexp hbal hγ0 hγ8 hγ2 sr
                  (F_at idx hidx) hσ (hD_card_at idx hidx) J hJ_card
              rw [hc_eq] at hκ_nk
              let σ₀ : PartialAssign n := fun u => if u ∈ nbrSet G J then κ u else none
              have hκ_σ0 : κ.Extends σ₀ := fun u bit hu => by
                dsimp only [σ₀] at hu
                split_ifs at hu
                exact hu
              have hσ0_sr : σ₀.Extends sr.ρ := fun u bit hu => by
                have huJ : u ∈ nbrSet G J := by
                  have hus : u ∈ sr.ρ.supp := (sr.ρ.mem_supp u).mpr (by simp [hu])
                  rw [sr.supp_eq] at hus
                  exact nbrSet_mono G (subset_trans Finset.subset_union_right
                    (dangerousSet_subset_base G f b r ε sr (F_at j hj_len) γ)) hus
                have huκ := (PartialAssign.extends_trans hκ_σ hσ.extends_sr) u bit hu
                simp [σ₀, huJ, huκ]
              have hσ0_supp : σ₀.supp = nbrSet G J := by
                ext u
                simp only [σ₀, PartialAssign.mem_supp]
                by_cases hu : u ∈ nbrSet G J
                · simp only [hu, ↓reduceIte, iff_true]
                  exact (PartialAssign.mem_supp κ u).mp (hκ_supp (Finset.mem_union_right _ hu))
                · simp [hu]
              have hσ0_nk : clauseIsKilledBy G σ₀ (π.steps[j]'hj_len).clause = false := by
                by_contra hne
                obtain ⟨l, hl₀, hall⟩ :=
                  (clauseIsKilledBy_eq_true_iff G σ₀ (π.steps[j]'hj_len).clause).mp
                    (Bool.eq_true_of_not_eq_false hne)
                have hkc : clauseIsKilledBy G κ c = true := by
                  refine (clauseIsKilledBy_eq_true_iff G κ c).mpr
                    ⟨l, hsub l (hcj ▸ hl₀), fun y => ?_⟩
                  have hagr : ∀ u, κ.apply y u = σ₀.apply (κ.apply y) u := fun u => by
                    dsimp only [PartialAssign.apply]
                    cases hsu : σ₀ u with
                    | none => rfl
                    | some bit => rw [hκ_σ0 u bit hsu]; rfl
                  have hfn : κ.apply y = σ₀.apply (κ.apply y) := funext hagr
                  dsimp only [restrictFn]
                  rw [hfn]
                  exact hall (κ.apply y)
                rw [hκ_nk] at hkc
                cases hkc
              have hσ0_sat : ∀ i ∈ J, ∀ x : Assignment n, σ₀.Agrees x → nwRowEval G f x i = b i := by
                intro i hi x hx
                let xκ := κ.apply x
                have hxκ : κ.Agrees xκ := κ.apply_agrees x
                have heq : ∀ u ∈ rowNbr G i, xκ u = x u := fun u hu => by
                  have huN : u ∈ nbrSet G J := rowNbr_subset_nbrSet G hi hu
                  have huσ : u ∈ σ₀.supp := hσ0_supp ▸ huN
                  rw [PartialAssign.mem_supp] at huσ
                  cases hsu : σ₀ u with
                  | none => rw [hsu] at huσ; cases huσ
                  | some bit =>
                      have hxb := hx u bit hsu
                      have hkbit := hκ_σ0 u bit hsu
                      simp [xκ, PartialAssign.apply, hkbit, hxb]
                have hrow_eq : nwRowEval G f x i = nwRowEval G f xκ i := by
                  dsimp only [nwRowEval]
                  congr 1; funext p
                  exact (heq (G.nbr i p) ((mem_rowNbr G i _).mpr ⟨p, rfl⟩)).symm
                rw [hrow_eq]
                exact hκ_sat i hi xκ hxκ
              have hσ0_lc : IsLocallyConsistent G f b r ε sr (π.steps[j]'hj_len).clause
                  (F_at j hj_len) γ σ₀ :=
                {
                  extends_sr := hσ0_sr
                  supp_eq := hσ0_supp
                  not_killed := hσ0_nk
                  sat_dangerous := hσ0_sat
                }
              exact ih j hj hj_len σ₀ hσ0_lc
        | resolve v iL iR c =>
            have hv := hstep_val
            rw [hs] at hv
            dsimp only [DAGResStep.isValid] at hv
            rcases hL : prev[iL]? with _ | cL
            · rw [hL] at hv; cases hv
            · rcases hR : prev[iR]? with _ | cR
              · rw [hL, hR] at hv; cases hv
              · rw [hL, hR] at hv
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  Bool.or_eq_true] at hv
                obtain ⟨⟨⟨hvL, hvR⟩, hsubL⟩, hsubR⟩ := hv
                obtain ⟨hiL, hcL⟩ := hprev_eq hL
                obtain ⟨hiR, hcR⟩ := hprev_eq hR
                have hiL_len : iL < π.steps.length := lt_trans hiL hidx
                have hiR_len : iR < π.steps.length := lt_trans hiR hidx
                have hc_eq : (π.steps[idx]'hidx).clause = c := by rw [hs]; rfl
                let DL := dangerousSet G f b r ε sr (F_at iL hiL_len) γ
                let DR := dangerousSet G f b r ε sr (F_at iR hiR_len) γ
                let J := DL ∪ DR
                have hJ_card : (J.card : ℚ) ≤ ε * r / 4 := by
                  have hu : (J.card : ℚ) ≤ (DL.card : ℚ) + (DR.card : ℚ) := by
                    exact_mod_cast Finset.card_union_le DL DR
                  linarith [hD_card_at iL hiL_len, hD_card_at iR hiR_len]
                obtain ⟨κ, hκ_σ, hκ_supp, hκ_nk, hκ_sat⟩ :=
                  locallyConsistent_extend G f b ε hε0 hε3 hd hr4 hexp hbal hγ0 hγ8 hγ2 sr
                    (F_at idx hidx) hσ (hD_card_at idx hidx) J hJ_card
                rw [hc_eq] at hκ_nk
                let xκ := κ.apply (fun _ => false)
                have hmk_lc : ∀ {j} (hj_len : j < π.steps.length),
                    dangerousSet G f b r ε sr (F_at j hj_len) γ ⊆ J →
                    (∀ l ∈ (π.steps[j]'hj_len).clause,
                      (∀ y, restrictFn κ (varToFn G l.var) y = l.sign) → False) →
                    ∃ σ₀ : PartialAssign n,
                      IsLocallyConsistent G f b r ε sr (π.steps[j]'hj_len).clause
                        (F_at j hj_len) γ σ₀ := by
                  intro j hj_len hDJ hno_kill
                  let Dj := dangerousSet G f b r ε sr (F_at j hj_len) γ
                  let σ₀ : PartialAssign n := fun u => if u ∈ nbrSet G Dj then κ u else none
                  have hκ_σ0 : κ.Extends σ₀ := fun u bit hu => by
                    dsimp only [σ₀] at hu
                    split_ifs at hu
                    exact hu
                  have hσ0_sr : σ₀.Extends sr.ρ := fun u bit hu => by
                    have huD : u ∈ nbrSet G Dj := by
                      have hus : u ∈ sr.ρ.supp := (sr.ρ.mem_supp u).mpr (by simp [hu])
                      rw [sr.supp_eq] at hus
                      exact nbrSet_mono G (subset_trans Finset.subset_union_right
                        (dangerousSet_subset_base G f b r ε sr (F_at j hj_len) γ)) hus
                    have huκ := (PartialAssign.extends_trans hκ_σ hσ.extends_sr) u bit hu
                    simp [σ₀, huD, huκ]
                  have hσ0_supp : σ₀.supp = nbrSet G Dj := by
                    ext u
                    simp only [σ₀, PartialAssign.mem_supp]
                    by_cases hu : u ∈ nbrSet G Dj
                    · simp only [hu, ↓reduceIte, iff_true]
                      exact (PartialAssign.mem_supp κ u).mp
                        (hκ_supp (Finset.mem_union_right _ (nbrSet_mono G hDJ hu)))
                    · simp [hu]
                  have hσ0_nk : clauseIsKilledBy G σ₀ (π.steps[j]'hj_len).clause = false := by
                    by_contra hne
                    obtain ⟨l, hl₀, hall⟩ :=
                      (clauseIsKilledBy_eq_true_iff G σ₀ (π.steps[j]'hj_len).clause).mp
                        (Bool.eq_true_of_not_eq_false hne)
                    apply hno_kill l hl₀
                    intro y
                    have hfn : κ.apply y = σ₀.apply (κ.apply y) := funext fun u => by
                      dsimp only [PartialAssign.apply]
                      cases hsu : σ₀ u with
                      | none => rfl
                      | some bit => rw [hκ_σ0 u bit hsu]; rfl
                    dsimp only [restrictFn]
                    rw [hfn]
                    exact hall (κ.apply y)
                  have hσ0_sat : ∀ i ∈ Dj, ∀ x : Assignment n,
                      σ₀.Agrees x → nwRowEval G f x i = b i := by
                    intro i hi x hx
                    let x' := κ.apply x
                    have heq : ∀ u ∈ rowNbr G i, x' u = x u := fun u hu => by
                      have huN : u ∈ nbrSet G Dj := rowNbr_subset_nbrSet G hi hu
                      have huσ : u ∈ σ₀.supp := hσ0_supp ▸ huN
                      rw [PartialAssign.mem_supp] at huσ
                      cases hsu : σ₀ u with
                      | none => rw [hsu] at huσ; cases huσ
                      | some bit =>
                          have hxb := hx u bit hsu
                          have hkbit := hκ_σ0 u bit hsu
                          simp [x', PartialAssign.apply, hkbit, hxb]
                    have hrow_eq : nwRowEval G f x i = nwRowEval G f x' i := by
                      dsimp only [nwRowEval]; congr 1; funext p
                      exact (heq (G.nbr i p) ((mem_rowNbr G i _).mpr ⟨p, rfl⟩)).symm
                    rw [hrow_eq]
                    exact hκ_sat i (hDJ hi) x' (κ.apply_agrees x)
                  exact ⟨σ₀, {
                    extends_sr := hσ0_sr
                    supp_eq := hσ0_supp
                    not_killed := hσ0_nk
                    sat_dangerous := hσ0_sat
                  }⟩
                cases hvx : varToFn G v xκ with
                | true =>
                    obtain ⟨σR, hσR⟩ := hmk_lc hiR_len Finset.subset_union_right fun l hl hall => by
                      rcases hsubR l (hcR ▸ hl) with rfl | hinc
                      · have hbad := hall (fun _ => false)
                        dsimp only [restrictFn, xκ] at hbad
                        rw [hvx] at hbad; cases hbad
                      · have hkc := (clauseIsKilledBy_eq_true_iff G κ c).mpr ⟨l, hinc, hall⟩
                        rw [hκ_nk] at hkc; cases hkc
                    exact ih iR hiR hiR_len σR hσR
                | false =>
                    obtain ⟨σL, hσL⟩ := hmk_lc hiL_len Finset.subset_union_left fun l hl hall => by
                      rcases hsubL l (hcL ▸ hl) with rfl | hinc
                      · have hbad := hall (fun _ => false)
                        dsimp only [restrictFn, xκ] at hbad
                        rw [hvx] at hbad; cases hbad
                      · have hkc := (clauseIsKilledBy_eq_true_iff G κ c).mpr ⟨l, hinc, hall⟩
                        rw [hκ_nk] at hkc; cases hkc
                    exact ih iL hiL hiL_len σL hσL
  have hlast_idx : π.steps.length - 1 < π.steps.length := Nat.sub_lt (List.length_pos_iff.mpr π.nonempty)
    Nat.zero_lt_one
  have hlast_nil : (π.steps[π.steps.length - 1]'hlast_idx).clause = [] := by
    rw [← List.getLast_eq_getElem π.nonempty]
    exact π.last_nil
  have hσ_root : IsLocallyConsistent G f b r ε sr
      (π.steps[π.steps.length - 1]'hlast_idx).clause (F_at (π.steps.length - 1) hlast_idx)
      γ sr.ρ := by
    have hF_nil : ∀ (c : Clause (localVarCard G)), c = [] →
        ∀ (F : FunctionalForm G c), IsLocallyConsistent G f b r ε sr c F γ sr.ρ := by
      intro c hc F
      subst hc
      exact locallyConsistent_nil G f b ε hε0 hε3 hd hr4 hexp sr F γ
    exact hF_nil _ hlast_nil _
  exact hcontra (π.steps.length - 1) hlast_idx sr.ρ hσ_root

/-! ## Section 3: `Theorem 14`, `Theorem 15`, and Quantitative Errata (`[SOK22-E4]`) -/

private theorem choose_rat_gamma {ε : ℚ} {d : Nat} (hε0 : 0 < ε) (hεd : 3 ≤ ε * d) :
    ∃ γ : ℚ, 0 < γ ∧ γ < 1 / 8 ∧
      (2 ^ Nat.floor (3 * ε * d) : ℚ) * γ ^ 3 ≤ 1 ∧
      (2 ^ Nat.floor (2 * ε * d) : ℚ) * γ ^ 2 ≤ 1 ∧
      (99 / 100 : ℝ) * (2 : ℝ) ^ (-(ε : ℝ) * d) < (γ : ℝ) ∧
      (γ : ℝ) < (2 : ℝ) ^ (-(ε : ℝ) * d) := by
  let γr : ℝ := (2 : ℝ) ^ (-(ε : ℝ) * d)
  have hγr_pos : 0 < γr := Real.rpow_pos_of_pos (by norm_num) _
  have hlt : (99 / 100 : ℝ) * γr < γr := by linarith
  obtain ⟨γ, hlo, hhi⟩ := exists_rat_btwn hlt
  have hγ_pos : (0 : ℚ) < γ := by
    exact_mod_cast lt_trans (mul_pos (by norm_num) hγr_pos) hlo
  have hγr_le8 : γr ≤ (1 / 8 : ℝ) := by
    have hle : (-(ε : ℝ) * d) ≤ -(3 : ℝ) := by
      have hεd_r : (3 : ℝ) ≤ (ε : ℝ) * (d : ℝ) := by exact_mod_cast hεd
      linarith
    have hpow : γr ≤ (2 : ℝ) ^ (-(3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
    have heq8 : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
      rw [show (-(3 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      norm_num
    exact heq8 ▸ hpow
  have hγ8_r : ((γ : ℚ) : ℝ) < ((1 / 8 : ℚ) : ℝ) := by simpa using lt_of_lt_of_le hhi hγr_le8
  have hγ8 : γ < 1 / 8 := by exact_mod_cast hγ8_r
  have hpow_bound : ∀ c : Nat, (c : ℝ) ≤ (ε : ℝ) * d →
      (2 ^ Nat.floor ((c : ℚ) * ε * d) : ℚ) * γ ^ c ≤ 1 := by
    intro c hc
    have hfl_r : (Nat.floor ((c : ℚ) * ε * d) : ℝ) ≤ (c : ℝ) * ((ε : ℝ) * d) := by
      have h1 : ((Nat.floor ((c : ℚ) * ε * d) : ℚ) : ℝ) ≤ (((c : ℚ) * ε * d : ℚ) : ℝ) := by
        exact_mod_cast Nat.floor_le (by
          have : (0 : ℚ) ≤ ε := le_of_lt hε0
          positivity)
      simpa [mul_assoc] using h1
    have h2fl : (2 : ℝ) ^ Nat.floor ((c : ℚ) * ε * d) ≤ (2 : ℝ) ^ ((c : ℝ) * ((ε : ℝ) * d)) := by
      rw [← Real.rpow_natCast (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hfl_r
    have hγc : (γ : ℝ) ^ c ≤ γr ^ c :=
      pow_le_pow_left₀ (by exact_mod_cast le_of_lt hγ_pos) (le_of_lt hhi) c
    have hprod_id : (2 : ℝ) ^ ((c : ℝ) * ((ε : ℝ) * d)) * γr ^ c = 1 := by
      dsimp only [γr]
      rw [← Real.rpow_natCast γr, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp0 : (c : ℝ) * ((ε : ℝ) * d) + -(ε : ℝ) * d * (c : ℝ) = 0 := by ring
      rw [hexp0, Real.rpow_zero]
    have hreal : ((2 ^ Nat.floor ((c : ℚ) * ε * d) : ℚ) * γ ^ c : ℝ) ≤ 1 := by
      have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ Nat.floor ((c : ℚ) * ε * d) := by positivity
      have hγc_nn : (0 : ℝ) ≤ (γ : ℝ) ^ c := pow_nonneg (by exact_mod_cast le_of_lt hγ_pos) c
      calc ((2 ^ Nat.floor ((c : ℚ) * ε * d) : ℚ) * γ ^ c : ℝ)
          = (2 : ℝ) ^ Nat.floor ((c : ℚ) * ε * d) * (γ : ℝ) ^ c := by push_cast; rfl
        _ ≤ (2 : ℝ) ^ ((c : ℝ) * ((ε : ℝ) * d)) * γr ^ c :=
            mul_le_mul h2fl hγc hγc_nn (by positivity)
        _ = 1 := hprod_id
    exact_mod_cast hreal
  refine ⟨γ, hγ_pos, hγ8, ?_, ?_, hlo, hhi⟩
  · simpa using hpow_bound 3 (by
      have h3r : (3 : ℝ) ≤ (ε : ℝ) * d := by exact_mod_cast hεd
      simpa using h3r)
  · simpa using hpow_bound 2 (by
      have h3r : (3 : ℝ) ≤ (ε : ℝ) * d := by exact_mod_cast hεd
      norm_num; linarith)

private theorem floor_ge_five_sixths_of {x : ℚ} (hx : 16 / 3 ≤ x) :
    5 / 6 * x ≤ (Nat.floor x : ℚ) := by
  by_cases h6 : x < 6
  · have h5 : (5 : ℚ) ≤ (Nat.floor x : ℚ) := by
      exact_mod_cast Nat.le_floor (show ((5 : Nat) : ℚ) ≤ x by norm_num; linarith)
    linarith
  · have hge6 : 6 ≤ x := le_of_not_gt h6
    have hlt := Nat.lt_floor_add_one x
    linarith

private theorem floor_ge_half_of {x : ℚ} (hx : 1 ≤ x) :
    1 / 2 * x ≤ (Nat.floor x : ℚ) := by
  by_cases h2 : x < 2
  · have h1 : (1 : ℚ) ≤ (Nat.floor x : ℚ) := by exact_mod_cast Nat.le_floor hx
    linarith
  · have hge2 : 2 ≤ x := le_of_not_gt h2
    have hlt := Nat.lt_floor_add_one x
    linarith

private theorem sokolov22_thm14_param_core {m n d r : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (ε : ℚ) (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    (hεd : 3 ≤ ε * d) (hεr : 4 ≤ ε * r)
    {w : Nat} (hw_lt : (w : ℚ) ≤ ε ^ 2 * r / 16)
    {C : ℝ} (hC_le : C ≤ (Nat.floor (ε ^ 3 * r / 32) : ℝ) * (w : ℝ) *
      ((99 / 100 : ℝ) * (2 : ℝ) ^ (-(ε : ℝ) * d)) ^ 6 / (3 * m))
    (π : DAGResProof (prgCNF G f b)) :
    Real.exp C ≤ (π.size : ℝ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨γ, hγ0, hγ8, hγ3, hγ2, hlo, hhi⟩ := choose_rat_gamma hε0 hεd
  have hγ1 : γ ≤ 1 := by linarith
  have hγ6_le : ((99 / 100 : ℝ) * (2 : ℝ) ^ (-(ε : ℝ) * d)) ^ 6 ≤ (γ : ℝ) ^ 6 :=
    pow_le_pow_left₀ (by positivity) (le_of_lt hlo) 6
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have hunsat := PNP.DAGResolutionWidthSize.dagRes_sound π
    have hnot := (prgCNF_unsat_iff G f b).mp hunsat
    have hm_ne : m ≠ 0 := fun hm0 => by
      apply hnot
      refine ⟨fun _ => false, funext fun i => Fin.elim0 (hm0 ▸ i)⟩
    exact_mod_cast Nat.pos_of_ne_zero hm_ne
  have hnum_le : (Nat.floor (ε ^ 3 * r / 32) : ℝ) * (w : ℝ) *
        ((99 / 100 : ℝ) * (2 : ℝ) ^ (-(ε : ℝ) * d)) ^ 6 ≤
      (Nat.floor (ε ^ 3 * r / 32) : ℝ) * (w : ℝ) * (γ : ℝ) ^ 6 :=
    mul_le_mul_of_nonneg_left hγ6_le (by positivity)
  have hsize : (π.size : ℝ) <
      Real.exp ((Nat.floor (ε ^ 3 * r / 32) : ℝ) * (w : ℝ) * (γ : ℝ) ^ 6 / (3 * m)) :=
    lt_of_lt_of_le hlt (Real.exp_le_exp.mpr
      (le_trans hC_le (div_le_div_of_nonneg_right hnum_le (by positivity))))
  obtain ⟨sr, π', _, hhw⟩ :=
    selfReduction_low_heavyWidth_of_small_proof G f b ε hε0 hε3 hd hr hexp hbal γ hγ0 hγ1
      hγ3 w π hsize
  exact heavyWidth_lower_bound G f b ε hε0 hε3 hd hεr hexp hbal hγ0 hγ8 hγ2 sr π' w hw_lt hhw

/-- **`Theorem 14` (Universal Parameter Form, `sokolov22_thm14_universal`):**
for **every** `(r, Δ, (1 - ε)Δ)`-boundary expander `G` (`0 < ε < 1/3`, `1 ≤ Δ`, `3 ≤ εΔ`,
`32 ≤ ε^3 r`), `(1/4, ⌊3εΔ⌋)`-balanced predicates `f_i`, and `b ∉ range(NW_{G,f})`, every
`DAGRes` refutation `π` of `prgCNF G f b` has size
`exp(ε^5 r^2 2^{-6εΔ} / (4800 m)) ≤ π.size`. -/
theorem sokolov22_thm14_universal {m n d r : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (ε : ℚ) (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    (hεd : 3 ≤ ε * d) (hε3r : 32 ≤ ε ^ 3 * r)
    (π : DAGResProof (prgCNF G f b)) :
    Real.exp ((ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / (4800 * m)) ≤
      (π.size : ℝ) := by
  let w := Nat.floor (ε ^ 2 * r / 18)
  have hw_le : (w : ℚ) ≤ ε ^ 2 * r / 16 := by
    have h1 : (w : ℚ) ≤ ε ^ 2 * r / 18 := Nat.floor_le (by positivity)
    have hr_nn : (0 : ℚ) ≤ r := Nat.cast_nonneg r
    linarith [mul_nonneg (sq_nonneg ε) hr_nn]
  have hεr : 4 ≤ ε * r := by nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have hunsat := PNP.DAGResolutionWidthSize.dagRes_sound π
    have hnot := (prgCNF_unsat_iff G f b).mp hunsat
    have hm_ne : m ≠ 0 := fun hm0 => by
      apply hnot
      refine ⟨fun _ => false, funext fun i => Fin.elim0 (hm0 ▸ i)⟩
    exact_mod_cast Nat.pos_of_ne_zero hm_ne
  have hl_lb : (1 / 2 : ℝ) * ((ε : ℝ) ^ 3 * r / 32) ≤ (Nat.floor (ε ^ 3 * r / 32) : ℝ) := by
    have hflq := floor_ge_half_of (show (1 : ℚ) ≤ ε ^ 3 * r / 32 by linarith)
    have hflr : ((1 / 2 * (ε ^ 3 * (r : ℚ) / 32) : ℚ) : ℝ) ≤
        ((Nat.floor (ε ^ 3 * r / 32) : ℚ) : ℝ) := by exact_mod_cast hflq
    simpa using hflr
  have hw_lb : (5 / 6 : ℝ) * ((ε : ℝ) ^ 2 * r / 18) ≤ (w : ℝ) := by
    have hx : (16 / 3 : ℚ) ≤ ε ^ 2 * r / 18 := by nlinarith
    have hflr : ((5 / 6 * (ε ^ 2 * (r : ℚ) / 18) : ℚ) : ℝ) ≤ ((w : ℚ) : ℝ) := by
      exact_mod_cast floor_ge_five_sixths_of hx
    simpa using hflr
  have h2pow : ((2 : ℝ) ^ (-(ε : ℝ) * d)) ^ 6 = (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(ε : ℝ) * d)),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hconst : (1 / 4800 : ℝ) ≤ (5 / 20736 : ℝ) * ((99 / 100 : ℝ) ^ 6) := by norm_num
  have hC_le : (ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / (4800 * m) ≤
      (Nat.floor (ε ^ 3 * r / 32) : ℝ) * (w : ℝ) *
        ((99 / 100 : ℝ) * (2 : ℝ) ^ (-(ε : ℝ) * d)) ^ 6 / (3 * m) := by
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hε_nn : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast le_of_lt hε0
    have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) := by positivity
    have h1 : (Nat.floor (ε ^ 3 * r / 32) : ℝ) * (w : ℝ) *
          ((99 / 100 : ℝ) * (2 : ℝ) ^ (-(ε : ℝ) * d)) ^ 6 / (3 * m)
        ≥ ((1 / 2 : ℝ) * ((ε : ℝ) ^ 3 * r / 32)) * ((5 / 6 : ℝ) * ((ε : ℝ) ^ 2 * r / 18)) *
          ((99 / 100 : ℝ) ^ 6 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d)) / (3 * m) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [mul_pow, h2pow]
      refine mul_le_mul_of_nonneg_right (mul_le_mul hl_lb hw_lb (by positivity) (by positivity))
        (by positivity)
    have h2 : ((1 / 2 : ℝ) * ((ε : ℝ) ^ 3 * r / 32)) * ((5 / 6 : ℝ) * ((ε : ℝ) ^ 2 * r / 18)) *
          ((99 / 100 : ℝ) ^ 6 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d)) / (3 * m) =
        ((5 / 20736 : ℝ) * ((99 / 100 : ℝ) ^ 6)) *
          ((ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / m) := by ring
    have h3 : (ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / (4800 * m) =
        (1 / 4800 : ℝ) *
          ((ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / m) := by ring
    have hbase_nn : 0 ≤ (ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / m := by
      positivity
    linarith [mul_le_mul_of_nonneg_right hconst hbase_nn]
  exact sokolov22_thm14_param_core G f b ε hε0 hε3 hd hr hexp hbal hεd hεr hw_le hC_le π

/-- **`Theorem 14` (Large-Parameter Sharp Form, `sokolov22_thm14_large_param`):**
whenever `640 ≤ ε^3 r`, Sokolov's full `exp(ε^5 r^2 2^{-6εΔ} / (2000 m))` bound holds. -/
theorem sokolov22_thm14_large_param {m n d r : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (ε : ℚ) (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    (hεd : 3 ≤ ε * d) (hε3r : 640 ≤ ε ^ 3 * r)
    (π : DAGResProof (prgCNF G f b)) :
    Real.exp ((ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / (2000 * m)) ≤
      (π.size : ℝ) := by
  let w := Nat.floor (ε ^ 2 * r / 17)
  have hw_le : (w : ℚ) ≤ ε ^ 2 * r / 16 := by
    have h1 : (w : ℚ) ≤ ε ^ 2 * r / 17 := Nat.floor_le (by positivity)
    have hr_nn : (0 : ℚ) ≤ r := Nat.cast_nonneg r
    linarith [mul_nonneg (sq_nonneg ε) hr_nn]
  have hεr : 4 ≤ ε * r := by nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have hunsat := PNP.DAGResolutionWidthSize.dagRes_sound π
    have hnot := (prgCNF_unsat_iff G f b).mp hunsat
    have hm_ne : m ≠ 0 := fun hm0 => by
      apply hnot
      refine ⟨fun _ => false, funext fun i => Fin.elim0 (hm0 ▸ i)⟩
    exact_mod_cast Nat.pos_of_ne_zero hm_ne
  have hl_lb : (19 / 20 : ℝ) * ((ε : ℝ) ^ 3 * r / 32) ≤ (Nat.floor (ε ^ 3 * r / 32) : ℝ) := by
    have hfl : 19 / 20 * (ε ^ 3 * r / 32) ≤ (Nat.floor (ε ^ 3 * r / 32) : ℚ) := by
      have hx : 20 ≤ ε ^ 3 * r / 32 := by linarith
      have hlt := Nat.lt_floor_add_one (ε ^ 3 * r / 32)
      linarith
    have hflr : ((19 / 20 * (ε ^ 3 * (r : ℚ) / 32) : ℚ) : ℝ) ≤
        ((Nat.floor (ε ^ 3 * r / 32) : ℚ) : ℝ) := by exact_mod_cast hfl
    simpa using hflr
  have hw_lb : (100 / 101 : ℝ) * ((ε : ℝ) ^ 2 * r / 17) ≤ (w : ℝ) := by
    have hfl : 100 / 101 * (ε ^ 2 * r / 17) ≤ (w : ℚ) := by
      have hx : 101 ≤ ε ^ 2 * r / 17 := by nlinarith
      have hlt := Nat.lt_floor_add_one (ε ^ 2 * r / 17)
      linarith
    have hflr : ((100 / 101 * (ε ^ 2 * (r : ℚ) / 17) : ℚ) : ℝ) ≤ ((w : ℚ) : ℝ) := by
      exact_mod_cast hfl
    simpa using hflr
  have h2pow : ((2 : ℝ) ^ (-(ε : ℝ) * d)) ^ 6 = (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(ε : ℝ) * d)),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hconst : (1 / 2000 : ℝ) ≤ (19 / 20 : ℝ) * (100 / 101 : ℝ) * (1 / 1632 : ℝ) *
      ((99 / 100 : ℝ) ^ 6) := by norm_num
  have hC_le : (ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / (2000 * m) ≤
      (Nat.floor (ε ^ 3 * r / 32) : ℝ) * (w : ℝ) *
        ((99 / 100 : ℝ) * (2 : ℝ) ^ (-(ε : ℝ) * d)) ^ 6 / (3 * m) := by
    have h1 : (Nat.floor (ε ^ 3 * r / 32) : ℝ) * (w : ℝ) *
          ((99 / 100 : ℝ) * (2 : ℝ) ^ (-(ε : ℝ) * d)) ^ 6 / (3 * m)
        ≥ ((19 / 20 : ℝ) * ((ε : ℝ) ^ 3 * r / 32)) *
          ((100 / 101 : ℝ) * ((ε : ℝ) ^ 2 * r / 17)) *
          ((99 / 100 : ℝ) ^ 6 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d)) / (3 * m) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [mul_pow, h2pow]
      refine mul_le_mul_of_nonneg_right (mul_le_mul hl_lb hw_lb (by positivity) (by positivity))
        (by positivity)
    have h2 : ((19 / 20 : ℝ) * ((ε : ℝ) ^ 3 * r / 32)) *
          ((100 / 101 : ℝ) * ((ε : ℝ) ^ 2 * r / 17)) *
          ((99 / 100 : ℝ) ^ 6 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d)) / (3 * m) =
        ((19 / 20 : ℝ) * (100 / 101 : ℝ) * (1 / 1632 : ℝ) * ((99 / 100 : ℝ) ^ 6)) *
          ((ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / m) := by ring
    have h3 : (ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / (2000 * m) =
        (1 / 2000 : ℝ) *
          ((ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / m) := by ring
    have hbase_nn : 0 ≤ (ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / m := by
      positivity
    linarith [mul_le_mul_of_nonneg_right hconst hbase_nn]
  exact sokolov22_thm14_param_core G f b ε hε0 hε3 hd hr hexp hbal hεd hεr hw_le hC_le π

/-- **Concrete Arithmetic Witness for `[SOK22-E4]` (`errata_e4_thm14_eps4_vs_eps5`):**
combining `Theorem 23` (`ℓ = ⌊ε^3 r / 32⌋`) and `Theorem 26` (`w < ε^2 r / 16`) cannot exceed
`ε^5 r^2 / (1536 m)` (yielding `/ (1920 m)` with `w = ⌊ε^2 r / 20⌋`), whereas the `ε^4`
exponent `(ε^4 r^2 / 1920)` exceeds the proof's own `ε^5 r^2 / 1536` upper envelope whenever
`ε < 4/5`. -/
theorem errata_e4_thm14_eps4_vs_eps5 {ε : ℚ} (hε0 : 0 < ε) (hε : ε < 4 / 5) :
    ε ^ 5 / 1536 < ε ^ 4 / 1920 := by
  have hε4 : 0 < ε ^ 4 := pow_pos hε0 4
  nlinarith

private theorem log_le_inv_mul_rpow {x a : ℝ} (hx : 1 ≤ x) (ha : 0 < a) :
    Real.log x ≤ (1 / a) * x ^ a := by
  have hxa_pos : 0 < x ^ a := Real.rpow_pos_of_pos (by linarith) a
  have h1 := Real.log_le_sub_one_of_pos hxa_pos
  rw [Real.log_rpow (by linarith)] at h1
  have hmul := mul_le_mul_of_nonneg_left (show a * Real.log x ≤ x ^ a by linarith)
    (by positivity : (0 : ℝ) ≤ 1 / a)
  have hne : a ≠ 0 := ne_of_gt ha
  simpa [hne] using hmul

private theorem exists_n_for_rpow_ge {C e : ℝ} (he : 0 < e) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → C ≤ (n : ℝ) ^ e := by
  let M := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let N := Nat.ceil (Real.exp (Real.log M / e)) + 1
  refine ⟨N, fun n hn => ?_⟩
  have hN_le : Real.exp (Real.log M / e) ≤ (n : ℝ) := by
    have hc : Real.exp (Real.log M / e) ≤ (Nat.ceil (Real.exp (Real.log M / e)) : ℝ) :=
      Nat.le_ceil _
    have hqn : (Nat.ceil (Real.exp (Real.log M / e)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hn
    exact le_trans hc hqn
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN_le
  have hlog : Real.log M / e ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hN_le
    rwa [Real.log_exp] at h1
  have hlog_mul : Real.log M ≤ Real.log (n : ℝ) * e := (div_le_iff₀ he).mp hlog
  rw [mul_comm (Real.log (n : ℝ)) e, ← Real.log_rpow hn_pos] at hlog_mul
  have hexp := Real.exp_le_exp.mpr hlog_mul
  rw [Real.exp_log hM_pos, Real.exp_log (Real.rpow_pos_of_pos hn_pos e)] at hexp
  exact le_trans (le_max_left C 1) hexp

private theorem exists_n_for_log_ge (C : ℝ) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → C ≤ Real.log (n : ℝ) := by
  refine ⟨Nat.ceil (Real.exp C) + 1, fun n hn => ?_⟩
  have h1 : Real.exp C ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by
    exact_mod_cast le_trans (Nat.le_succ _) hn)
  have h2 := Real.log_le_log (Real.exp_pos C) h1
  rwa [Real.log_exp] at h2

/-- **`Theorem 15` (`sokolov22_thm15_asymptotic`, `[P2-SOK22-LEM9-XI]`):**
for every `0 < δ < 1`, there exists an explicit threshold `n₀` such that for all `n ≥ n₀` with
`m = ⌊n^{2 - δ}⌋`, `Δ = ⌊(log₂ n)^{2 - δ}⌋`, `χ = ⌊n^{δ / 10}⌋`, `r = n / (Δ * χ)`, and
`ε = 2 / ⌊δ ln n / 60⌋`, `exists_expander_of_log_ineq` furnishes an `(r, Δ, (1 - ε)Δ)`-boundary
expander `G : BipartiteGenGraph m n Δ` on which every `DAGRes` refutation of `PRG_{G, f, b}`
(for any `(1/4, ⌊3εΔ⌋)`-balanced `f` and `b ∉ range(NW_{G, f})`) has size `≥ exp(n^{δ / 2})`. -/
theorem sokolov22_thm15_asymptotic {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      let m := Nat.floor ((n : ℝ) ^ (2 - δ))
      let d := Nat.floor ((Real.log (n : ℝ) / Real.log 2) ^ (2 - δ))
      let χ := Nat.floor ((n : ℝ) ^ (δ / 10))
      let r := n / (d * χ)
      let q := Nat.floor (δ * Real.log (n : ℝ) / 60)
      let ε : ℚ := (2 : ℚ) / q
      ∃ G : BipartiteGenGraph m n d,
        IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d) ∧
        ∀ (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool),
          (∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d))) →
          ∀ π : DAGResProof (prgCNF G f b),
            Real.exp ((n : ℝ) ^ (δ / 2)) ≤ (π.size : ℝ) := by
  have h2δ_gt1 : 1 < 2 - δ := by linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2_pow_le1 : (Real.log 2) ^ (2 - δ) ≤ 1 :=
    Real.rpow_le_one (le_of_lt hlog2_pos) (le_of_lt hlog2_le1) (by linarith)
  have hlog2_1δ_pos : 0 < (Real.log 2) ^ (1 - δ) := Real.rpow_pos_of_pos hlog2_pos (1 - δ)
  have hlog2_2δ_pos : 0 < (Real.log 2) ^ (2 - δ) := Real.rpow_pos_of_pos hlog2_pos (2 - δ)
  let K_exp : ℝ := 14400 / (δ ^ 2 * (Real.log 2) ^ (1 - δ)) + 1
  have hK_exp_pos : 0 < K_exp := by positivity
  let L_thr1 : ℝ := (K_exp ^ (1 / δ))
  let L_thr2 : ℝ := ((max (6 : ℝ) (3 * δ * Real.log 2)) ^ (1 / (1 - δ)))
  let L_req : ℝ := max (max (600 / δ) (2 * Real.log 2)) (max L_thr1 L_thr2) + 1
  obtain ⟨N_log, hN_log⟩ := exists_n_for_log_ge L_req
  obtain ⟨N_χ, hN_χ⟩ := exists_n_for_rpow_ge (C := (2 : ℝ)) (e := δ / 20) (by positivity)
  let C_inv1 : ℝ := (120 / δ) ^ 5 / (4 * 4800 * (1 / Real.log 2) ^ 4)
  let a_log : ℝ := δ / 90
  have ha_pos : 0 < a_log := by positivity
  let B_poly : ℝ := (90 / δ) ^ 9 / C_inv1 + 1
  obtain ⟨N_sz, hN_sz⟩ := exists_n_for_rpow_ge (C := B_poly) (e := δ / 10) (by positivity)
  let a_log32 : ℝ := 9 / 100
  let C_32 : ℝ := 64 * (δ / 120) ^ 3 * (1 / Real.log 2) ^ 2 * (1 / a_log32) ^ 5
  let B_32 : ℝ := max (C_32 + 1) (2 * (1 / Real.log 2) ^ 2 * (1 / a_log32) ^ 2 + 1)
  obtain ⟨N_r32, hN_r32⟩ := exists_n_for_rpow_ge (C := B_32) (e := 9 / 20) (by positivity)
  let n₀ := max (max 12 N_log) (max N_χ (max N_sz N_r32))
  refine ⟨n₀, fun n hn => ?_⟩
  have hn12 : 12 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_log : N_log ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_χ : N_χ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_sz : N_sz ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn_r32 : N_r32 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn_r12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  let L := Real.log (n : ℝ)
  let u := L / Real.log 2
  have hL_ge : L_req ≤ L := hN_log n hn_log
  have hL_600 : 600 / δ ≤ L := by
    have h1 := le_max_left (600 / δ) (2 * Real.log 2)
    have h2 := le_max_left (max (600 / δ) (2 * Real.log 2)) (max L_thr1 L_thr2)
    linarith
  have hL_u2 : 2 * Real.log 2 ≤ L := by
    have h1 := le_max_right (600 / δ) (2 * Real.log 2)
    have h2 := le_max_left (max (600 / δ) (2 * Real.log 2)) (max L_thr1 L_thr2)
    linarith
  have hL_thr1 : L_thr1 ≤ L := by
    have h1 := le_max_left L_thr1 L_thr2
    have h2 := le_max_right (max (600 / δ) (2 * Real.log 2)) (max L_thr1 L_thr2)
    linarith
  have hL_thr2 : L_thr2 ≤ L := by
    have h1 := le_max_right L_thr1 L_thr2
    have h2 := le_max_right (max (600 / δ) (2 * Real.log 2)) (max L_thr1 L_thr2)
    linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_u2
  have hu_ge2 : 2 ≤ u := by
    dsimp only [u]; rw [le_div_iff₀ hlog2_pos]; exact hL_u2
  have hu_pos : 0 < u := by linarith
  let m := Nat.floor ((n : ℝ) ^ (2 - δ))
  let d := Nat.floor (u ^ (2 - δ))
  let χ := Nat.floor ((n : ℝ) ^ (δ / 10))
  let r := n / (d * χ)
  let q := Nat.floor (δ * L / 60)
  let ε : ℚ := (2 : ℚ) / q
  have h600 : 600 ≤ δ * L := by
    have h1 := (div_le_iff₀ hδ0).mp hL_600
    linarith [show δ * L = L * δ from mul_comm δ L]
  have hq_10 : 10 ≤ q := Nat.le_floor (by norm_num; linarith)
  have hq_pos_nat : 1 ≤ q := by omega
  have hq_lt_6 : 2 * 1 < q := by omega
  have hq_ub : (q : ℝ) ≤ δ * L / 60 := Nat.floor_le (by positivity)
  have hq_lb : δ * L / 120 ≤ (q : ℝ) := by
    have hlt := Nat.lt_floor_add_one (δ * L / 60)
    linarith
  have hd_rpow_ge2 : 2 ≤ u ^ (2 - δ) := by
    calc (2 : ℝ) ≤ u := hu_ge2
      _ = u ^ (1 : ℝ) := (Real.rpow_one u).symm
      _ ≤ u ^ (2 - δ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hd_ge1 : 1 ≤ d := Nat.le_floor (by norm_num; linarith [hd_rpow_ge2])
  have hd_lb : (1 / 2 : ℝ) * u ^ (2 - δ) ≤ (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one (u ^ (2 - δ))
    linarith
  have hd_ub : (d : ℝ) ≤ u ^ (2 - δ) := Nat.floor_le (by positivity)
  have hd_le_u2 : (d : ℝ) ≤ u ^ 2 := by
    refine le_trans hd_ub ?_
    have h2e : 2 - δ ≤ ((2 : Nat) : ℝ) := by norm_num; linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ u) h2e
    simpa [Real.rpow_natCast] using hpow
  have hm_ge1 : 1 ≤ m := by
    refine Nat.le_floor ?_
    show ((1 : Nat) : ℝ) ≤ (n : ℝ) ^ (2 - δ)
    norm_num
    calc (1 : ℝ) = (n : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (n : ℝ) ^ (2 - δ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hm_ub : (m : ℝ) ≤ (n : ℝ) ^ (2 - δ) := Nat.floor_le (by positivity)
  have hm_le_n2 : (m : ℝ) ≤ (n : ℝ) ^ 2 := by
    refine le_trans hm_ub ?_
    have h2e : 2 - δ ≤ ((2 : Nat) : ℝ) := by norm_num; linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le hn_ge1 h2e
    simpa [Real.rpow_natCast] using hpow
  have hnd_2 : (2 : ℝ) ≤ (n : ℝ) ^ (δ / 20) := hN_χ n hn_χ
  have hχ_ge2 : 2 ≤ χ := by
    refine Nat.le_floor ?_
    have hsplit : (n : ℝ) ^ (δ / 10) = (n : ℝ) ^ (δ / 20) * (n : ℝ) ^ (δ / 20) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    show ((2 : Nat) : ℝ) ≤ (n : ℝ) ^ (δ / 10)
    norm_num
    calc (2 : ℝ) ≤ 2 * 2 := by norm_num
      _ ≤ (n : ℝ) ^ (δ / 20) * (n : ℝ) ^ (δ / 20) := mul_le_mul hnd_2 hnd_2 (by norm_num) (by positivity)
      _ = (n : ℝ) ^ (δ / 10) := hsplit.symm
  have hχ_ge1 : 1 ≤ χ := by omega
  have hχ_ub : (χ : ℝ) ≤ (n : ℝ) ^ (δ / 10) := Nat.floor_le (by positivity)
  have hχ_lb_rpow : (n : ℝ) ^ (δ / 20) ≤ (χ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ (δ / 10))
    have hsplit : (n : ℝ) ^ (δ / 10) = (n : ℝ) ^ (δ / 20) * (n : ℝ) ^ (δ / 20) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hge4 : (4 : ℝ) ≤ (n : ℝ) ^ (δ / 10) := by
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ (n : ℝ) ^ (δ / 20) * (n : ℝ) ^ (δ / 20) := mul_le_mul hnd_2 hnd_2 (by norm_num) (by positivity)
        _ = (n : ℝ) ^ (δ / 10) := hsplit.symm
    have hhalf_χ : (1 / 2 : ℝ) * (n : ℝ) ^ (δ / 10) ≤ (χ : ℝ) := by linarith
    have h1 : (n : ℝ) ^ (δ / 20) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (δ / 10) := by
      calc (n : ℝ) ^ (δ / 20) = 1 * (n : ℝ) ^ (δ / 20) := by ring
        _ ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (δ / 20)) * (n : ℝ) ^ (δ / 20) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (1 / 2 : ℝ) * (n : ℝ) ^ (δ / 10) := by rw [hsplit]; ring
    linarith
  have hlogχ_lb : (δ / 20) * L ≤ Real.log (χ : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hχ_lb_rpow
    rw [Real.log_rpow hn_pos] at h1
    exact h1
  have hL_1δ_pow : max (6 : ℝ) (3 * δ * Real.log 2) ≤ L ^ (1 - δ) := by
    have hM := le_max_right (6 : ℝ) (3 * δ * Real.log 2)
    have hM_pos : 0 < max (6 : ℝ) (3 * δ * Real.log 2) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hpow := Real.rpow_le_rpow (by positivity) hL_thr2 h1δ_pos.le
    have heq : (L_thr2) ^ (1 - δ) = max (6 : ℝ) (3 * δ * Real.log 2) := by
      dsimp only [L_thr2]
      rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel (ne_of_gt h1δ_pos), Real.rpow_one]
    rwa [heq] at hpow
  have h3L_le_d : 3 * L ≤ (d : ℝ) := by
    have h6_le : (6 : ℝ) ≤ L ^ (1 - δ) := le_trans (le_max_left _ _) hL_1δ_pow
    have hsplit : u ^ (2 - δ) = u * u ^ (1 - δ) := by
      calc u ^ (2 - δ) = u ^ (1 + (1 - δ)) := by ring_nf
        _ = u ^ (1 : ℝ) * u ^ (1 - δ) := Real.rpow_add hu_pos 1 (1 - δ)
        _ = u * u ^ (1 - δ) := by rw [Real.rpow_one]
    have hu1_ge : L ^ (1 - δ) ≤ u ^ (1 - δ) := by
      dsimp only [u]
      rw [Real.div_rpow hL_pos.le hlog2_pos.le]
      exact le_div_self (by positivity) (Real.rpow_pos_of_pos hlog2_pos _)
        (Real.rpow_le_one hlog2_pos.le hlog2_le1.le h1δ_pos.le)
    have h6L : 6 * L ≤ u ^ (2 - δ) := by
      rw [hsplit]
      have hu_ge_L : L ≤ u := le_div_self hL_pos.le hlog2_pos hlog2_le1.le
      have h1 : 6 * L ≤ u * 6 := by linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h6_le hu1_ge) hu_pos.le)
    linarith
  have hlog_ineq : (q : ℝ) * Real.log ((12 * m : ℝ) * (3 : ℝ) ^ d) ≤
      (1 : ℝ) * (d : ℝ) * Real.log (χ : ℝ) := by
    have h12m_pos : (0 : ℝ) < 12 * (m : ℝ) := by positivity
    have h3d_pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
    have hlog_12m : Real.log (12 * (m : ℝ)) ≤ 3 * L := by
      have h1 : 12 * (m : ℝ) ≤ (n : ℝ) ^ 3 := by
        calc 12 * (m : ℝ) ≤ 12 * (n : ℝ) ^ 2 := by linarith
          _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hn_r12 (by positivity)
          _ = (n : ℝ) ^ 3 := by ring
      have h2 := Real.log_le_log h12m_pos h1
      rwa [Real.log_pow, Nat.cast_ofNat] at h2
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hlog_tot : Real.log ((12 * m : ℝ) * (3 : ℝ) ^ d) ≤ 3 * L + 2 * (d : ℝ) := by
      calc Real.log ((12 * m : ℝ) * (3 : ℝ) ^ d)
          = Real.log (12 * (m : ℝ)) + (d : ℝ) * Real.log 3 := by
              rw [Real.log_mul h12m_pos.ne' h3d_pos.ne', Real.log_pow]
        _ ≤ 3 * L + (d : ℝ) * 2 := add_le_add hlog_12m (mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg d))
        _ = 3 * L + 2 * (d : ℝ) := by ring
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    have h31 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hprod_ge1 : (1 : ℝ) ≤ (12 * (m : ℝ)) * (3 : ℝ) ^ d := by
      calc (1 : ℝ) ≤ (12 * 1) * 1 := by norm_num
        _ ≤ (12 * (m : ℝ)) * (3 : ℝ) ^ d := mul_le_mul (by linarith) h31 (by norm_num) (by positivity)
    have h1 : (q : ℝ) * Real.log ((12 * m : ℝ) * (3 : ℝ) ^ d) ≤
        (δ * L / 60) * (3 * L + 2 * (d : ℝ)) :=
      mul_le_mul hq_ub hlog_tot (Real.log_nonneg hprod_ge1) (by positivity)
    have h2 : (δ * L / 60) * (3 * L + 2 * (d : ℝ)) ≤ (δ / 20) * (d : ℝ) * L := by
      calc (δ * L / 60) * (3 * L + 2 * (d : ℝ))
          ≤ (δ * L / 60) * (3 * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith [h3L_le_d]) (by positivity)
        _ = (δ / 20) * (d : ℝ) * L := by ring
    have h3 : (δ / 20) * (d : ℝ) * L ≤ 1 * (d : ℝ) * Real.log (χ : ℝ) := by
      calc (δ / 20) * (d : ℝ) * L = (d : ℝ) * ((δ / 20) * L) := by ring
        _ ≤ (d : ℝ) * Real.log (χ : ℝ) := mul_le_mul_of_nonneg_left hlogχ_lb (Nat.cast_nonneg d)
        _ = 1 * (d : ℝ) * Real.log (χ : ℝ) := by ring
    exact le_trans h1 (le_trans h2 h3)
  have hlog9 : Real.log (n : ℝ) ≤ (1 / a_log32) * (n : ℝ) ^ a_log32 :=
    log_le_inv_mul_rpow hn_ge1 (by norm_num)
  have hu_bound : u ≤ (1 / Real.log 2) * (1 / a_log32) * (n : ℝ) ^ a_log32 := by
    dsimp only [u]
    calc L / Real.log 2 = (1 / Real.log 2) * L := by ring
      _ ≤ (1 / Real.log 2) * ((1 / a_log32) * (n : ℝ) ^ a_log32) :=
          mul_le_mul_of_nonneg_left hlog9 (by positivity)
      _ = (1 / Real.log 2) * (1 / a_log32) * (n : ℝ) ^ a_log32 := by ring
  have hdχ_le : (d : ℝ) * (χ : ℝ) ≤ (1 / Real.log 2) ^ 2 * (1 / a_log32) ^ 2 *
      (n : ℝ) ^ (δ / 10 + 2 * a_log32) := by
    have hu2_bound : u ^ 2 ≤ ((1 / Real.log 2) * (1 / a_log32) * (n : ℝ) ^ a_log32) ^ 2 :=
      pow_le_pow_left₀ hu_pos.le hu_bound 2
    have hd_prod : (d : ℝ) * (χ : ℝ) ≤ u ^ 2 * (n : ℝ) ^ (δ / 10) :=
      mul_le_mul hd_le_u2 hχ_ub (Nat.cast_nonneg χ) (by positivity)
    calc (d : ℝ) * (χ : ℝ)
        ≤ (((1 / Real.log 2) * (1 / a_log32) * (n : ℝ) ^ a_log32) ^ 2) * (n : ℝ) ^ (δ / 10) :=
          le_trans hd_prod (mul_le_mul_of_nonneg_right hu2_bound (by positivity))
      _ = (1 / Real.log 2) ^ 2 * (1 / a_log32) ^ 2 *
            ((n : ℝ) ^ (δ / 10) * ((n : ℝ) ^ a_log32 * (n : ℝ) ^ a_log32)) := by ring
      _ = (1 / Real.log 2) ^ 2 * (1 / a_log32) ^ 2 * (n : ℝ) ^ (δ / 10 + 2 * a_log32) := by
          congr 1
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1; ring
  have hBr32 : B_32 ≤ (n : ℝ) ^ (9 / 20 : ℝ) := hN_r32 n hn_r32
  have hdχ_half : 2 * ((d : ℝ) * (χ : ℝ)) ≤ (n : ℝ) := by
    have hpow : (n : ℝ) ^ (δ / 10 + 2 * a_log32 + 9 / 20) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp only [a_log32]; linarith)
    rw [Real.rpow_one] at hpow
    have h2B : 2 * ((1 / Real.log 2) ^ 2 * (1 / a_log32) ^ 2) ≤ (n : ℝ) ^ (9 / 20 : ℝ) := by
      have hle_B : 2 * ((1 / Real.log 2) ^ 2 * (1 / a_log32) ^ 2) ≤ B_32 :=
        le_trans (by linarith) (le_max_right _ _)
      exact le_trans hle_B hBr32
    calc 2 * ((d : ℝ) * (χ : ℝ))
        ≤ 2 * ((1 / Real.log 2) ^ 2 * (1 / a_log32) ^ 2 * (n : ℝ) ^ (δ / 10 + 2 * a_log32)) :=
          mul_le_mul_of_nonneg_left hdχ_le (by norm_num)
      _ = 2 * ((1 / Real.log 2) ^ 2 * (1 / a_log32) ^ 2) * (n : ℝ) ^ (δ / 10 + 2 * a_log32) := by ring
      _ ≤ (n : ℝ) ^ (9 / 20 : ℝ) * (n : ℝ) ^ (δ / 10 + 2 * a_log32) :=
          mul_le_mul_of_nonneg_right h2B (by positivity)
      _ = (n : ℝ) ^ (δ / 10 + 2 * a_log32 + 9 / 20) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (n : ℝ) := hpow
  have hdχ_half_nat : 2 * (d * χ) ≤ n := by
    have : ((2 * (d * χ) : Nat) : ℝ) ≤ (n : ℝ) := by push_cast; exact hdχ_half
    exact Nat.cast_le.mp this
  have hr_ge1 : 1 ≤ r := by
    dsimp only [r]
    exact Nat.div_pos (by omega) (Nat.mul_pos hd_ge1 hχ_ge1)
  have hr_lb : (n : ℝ) / (2 * (d : ℝ) * (χ : ℝ)) ≤ (r : ℝ) := by
    have hnat : n ≤ 2 * (d * χ) * r := by
      have hdiv := Nat.lt_div_mul_add (Nat.mul_pos hd_ge1 hχ_ge1) (a := n)
      have h2r : d * χ ≤ d * χ * r := Nat.le_mul_of_pos_right _ hr_ge1
      have hrem : n ≤ d * χ * r + d * χ := by
        have h1 := Nat.le_of_lt hdiv
        rw [Nat.mul_comm] at h1
        exact h1
      calc n ≤ d * χ * r + d * χ := hrem
        _ ≤ d * χ * r + d * χ * r := Nat.add_le_add_left h2r _
        _ = 2 * (d * χ) * r := by ring
    have hq : (n : ℝ) ≤ (2 * (d : ℝ) * (χ : ℝ)) * (r : ℝ) := by
      have hq' : ((n : Nat) : ℝ) ≤ ((2 * (d * χ) * r : Nat) : ℝ) := by exact_mod_cast hnat
      push_cast at hq'; linarith
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hr_rpow_lb : (n : ℝ) ^ (1 - δ / 10) / (2 * u ^ 2) ≤ (r : ℝ) := by
    have h1 : 2 * (d : ℝ) * (χ : ℝ) ≤ 2 * u ^ 2 * (n : ℝ) ^ (δ / 10) := by
      calc 2 * (d : ℝ) * (χ : ℝ) = 2 * ((d : ℝ) * (χ : ℝ)) := by ring
        _ ≤ 2 * (u ^ 2 * (n : ℝ) ^ (δ / 10)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hd_le_u2 hχ_ub (Nat.cast_nonneg χ) (by positivity))
              (by norm_num)
        _ = 2 * u ^ 2 * (n : ℝ) ^ (δ / 10) := by ring
    have h2 := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 2 * (d : ℝ) * (χ : ℝ)) h1
    have h3 : (n : ℝ) / (2 * u ^ 2 * (n : ℝ) ^ (δ / 10)) =
        (n : ℝ) ^ (1 - δ / 10) / (2 * u ^ 2) := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
      field_simp
    exact le_trans (h3 ▸ h2) hr_lb
  have hrn : r * d * χ ≤ n := by
    dsimp only [r]
    rw [Nat.mul_assoc]
    exact Nat.div_mul_le_self n (d * χ)
  obtain ⟨G, _, hexp_raw⟩ :=
    exists_expander_of_log_ineq (p := 1) hm_ge1 hd_ge1 hr_ge1 hχ_ge1 hq_pos_nat hq_lt_6 hrn
      (by simpa using hlog_ineq)
  have hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d) := by
    convert hexp_raw using 2
    dsimp only [ε]
    ring
  refine ⟨G, hexp, fun f b hbal π => ?_⟩
  have hε0 : (0 : ℚ) < ε := by dsimp only [ε]; positivity
  have hε3 : 3 * ε < 1 := by
    have h6q : (6 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 6 < q)
    have h3 : 3 * ε = 6 / (q : ℚ) := by dsimp only [ε]; ring
    rw [h3, div_lt_one (by exact_mod_cast hq_pos_nat)]
    exact h6q
  have hε_r_lb : (120 / (δ * L)) ≤ (ε : ℝ) := by
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
    have h1 : (ε : ℝ) = 2 / (q : ℝ) := by push_cast [ε]; rfl
    rw [h1, le_div_iff₀ hq_pos_r]
    have h2 : (120 / (δ * L)) * (q : ℝ) ≤ (120 / (δ * L)) * (δ * L / 60) :=
      mul_le_mul_of_nonneg_left hq_ub (by positivity)
    have h3 : (120 / (δ * L)) * (δ * L / 60) = 2 := by
      field_simp [hL_pos.ne', hδ0.ne']
      norm_num
    linarith
  have hε_r_ub : (ε : ℝ) ≤ 240 / (δ * L) := by
    have h1 : (ε : ℝ) = 2 / (q : ℝ) := by push_cast [ε]; rfl
    rw [h1]
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (by positivity : (0 : ℝ) < δ * L / 120) hq_lb
    have h3 : 2 / (δ * L / 120) = 240 / (δ * L) := by ring
    exact le_trans h2 (le_of_eq h3)
  have hεd : 3 ≤ ε * d := by
    have h3_le : (3 * δ * Real.log 2 : ℝ) ≤ L ^ (1 - δ) := le_trans (le_max_right _ _) hL_1δ_pow
    have hed_r : (3 : ℝ) ≤ (ε : ℝ) * (d : ℝ) := by
      have h1 : (ε : ℝ) * (d : ℝ) ≥ (120 / (δ * L)) * ((1 / 2 : ℝ) * u ^ (2 - δ)) :=
        mul_le_mul hε_r_lb hd_lb (by positivity) (by positivity)
      have hsplit : u ^ (2 - δ) = u * u ^ (1 - δ) := by
        calc u ^ (2 - δ) = u ^ (1 + (1 - δ)) := by ring_nf
          _ = u ^ (1 : ℝ) * u ^ (1 - δ) := Real.rpow_add hu_pos 1 (1 - δ)
          _ = u * u ^ (1 - δ) := by rw [Real.rpow_one]
      have hu1_ge : L ^ (1 - δ) ≤ u ^ (1 - δ) := by
        dsimp only [u]
        rw [Real.div_rpow hL_pos.le hlog2_pos.le]
        exact le_div_self (by positivity) (Real.rpow_pos_of_pos hlog2_pos _)
          (Real.rpow_le_one hlog2_pos.le hlog2_le1.le h1δ_pos.le)
      have h2 : (120 / (δ * L)) * ((1 / 2 : ℝ) * u ^ (2 - δ)) =
          (60 / (δ * Real.log 2)) * u ^ (1 - δ) := by
        rw [hsplit]
        dsimp only [u]
        field_simp [hL_pos.ne', hlog2_pos.ne', hδ0.ne']
        ring
      have h3 : (60 / (δ * Real.log 2)) * u ^ (1 - δ) ≥
          (60 / (δ * Real.log 2)) * (3 * δ * Real.log 2) :=
        mul_le_mul_of_nonneg_left (le_trans h3_le hu1_ge) (by positivity)
      have h4 : (60 / (δ * Real.log 2)) * (3 * δ * Real.log 2) = 180 := by
        field_simp [hlog2_pos.ne', hδ0.ne']
        norm_num
      linarith
    have hed_r' : ((3 : ℚ) : ℝ) ≤ ((ε * d : ℚ) : ℝ) := by simpa using hed_r
    exact_mod_cast hed_r'
  have hε3r : 32 ≤ ε ^ 3 * r := by
    have hL5_le : L ^ 3 * u ^ 2 ≤ (1 / Real.log 2) ^ 2 * (1 / a_log32) ^ 5 * (n : ℝ) ^ (5 * a_log32) := by
      have hL3 : L ^ 3 ≤ ((1 / a_log32) * (n : ℝ) ^ a_log32) ^ 3 :=
        pow_le_pow_left₀ hL_pos.le hlog9 3
      have hu2 : u ^ 2 ≤ ((1 / Real.log 2) * (1 / a_log32) * (n : ℝ) ^ a_log32) ^ 2 :=
        pow_le_pow_left₀ hu_pos.le hu_bound 2
      have hprod := mul_le_mul hL3 hu2 (by positivity) (by positivity)
      have hrp : ((n : ℝ) ^ a_log32) ^ 3 * ((n : ℝ) ^ a_log32) ^ 2 = (n : ℝ) ^ (5 * a_log32) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ a_log32), ← Real.rpow_natCast ((n : ℝ) ^ a_log32),
          ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
        congr 1; ring
      calc L ^ 3 * u ^ 2
          ≤ ((1 / a_log32) * (n : ℝ) ^ a_log32) ^ 3 *
              ((1 / Real.log 2) * (1 / a_log32) * (n : ℝ) ^ a_log32) ^ 2 := hprod
        _ = (1 / Real.log 2) ^ 2 * (1 / a_log32) ^ 5 *
              (((n : ℝ) ^ a_log32) ^ 3 * ((n : ℝ) ^ a_log32) ^ 2) := by ring
        _ = (1 / Real.log 2) ^ 2 * (1 / a_log32) ^ 5 * (n : ℝ) ^ (5 * a_log32) := by rw [hrp]
    have h64_le : 64 * (δ / 120) ^ 3 * (L ^ 3 * u ^ 2) ≤ (n : ℝ) ^ (1 - δ / 10) := by
      have hC_ge : C_32 ≤ (n : ℝ) ^ (9 / 20 : ℝ) := by
        have hle_B : C_32 ≤ B_32 := le_trans (by linarith) (le_max_left _ _)
        exact le_trans hle_B hBr32
      have hpow_le : (n : ℝ) ^ (9 / 20 + 5 * a_log32) ≤ (n : ℝ) ^ (1 - δ / 10) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp only [a_log32]; linarith)
      calc 64 * (δ / 120) ^ 3 * (L ^ 3 * u ^ 2)
          ≤ 64 * (δ / 120) ^ 3 * ((1 / Real.log 2) ^ 2 * (1 / a_log32) ^ 5 * (n : ℝ) ^ (5 * a_log32)) :=
            mul_le_mul_of_nonneg_left hL5_le (by positivity)
        _ = C_32 * (n : ℝ) ^ (5 * a_log32) := by dsimp only [C_32]; ring
        _ ≤ (n : ℝ) ^ (9 / 20 : ℝ) * (n : ℝ) ^ (5 * a_log32) :=
            mul_le_mul_of_nonneg_right hC_ge (by positivity)
        _ = (n : ℝ) ^ (9 / 20 + 5 * a_log32) := by rw [← Real.rpow_add hn_pos]
        _ ≤ (n : ℝ) ^ (1 - δ / 10) := hpow_le
    have h32_r : (32 : ℝ) ≤ (ε : ℝ) ^ 3 * (r : ℝ) := by
      have hε3_lb : (120 / (δ * L)) ^ 3 ≤ (ε : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hε_r_lb 3
      have hmul := mul_le_mul hε3_lb hr_rpow_lb (by positivity) (by positivity)
      have hden : 0 < (2 * u ^ 2) * (δ * L) ^ 3 := by positivity
      have h32_sub : 32 * (2 * u ^ 2) * (δ * L) ^ 3 ≤ 120 ^ 3 * (n : ℝ) ^ (1 - δ / 10) := by
        have h1 : 32 * (2 * u ^ 2) * (δ * L) ^ 3 =
            120 ^ 3 * (64 * (δ / 120) ^ 3 * (L ^ 3 * u ^ 2)) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left h64_le (by positivity)
      have h32_div : (32 : ℝ) ≤ (120 / (δ * L)) ^ 3 * ((n : ℝ) ^ (1 - δ / 10) / (2 * u ^ 2)) := by
        have hrew : (120 / (δ * L)) ^ 3 * ((n : ℝ) ^ (1 - δ / 10) / (2 * u ^ 2)) =
            (120 ^ 3 * (n : ℝ) ^ (1 - δ / 10)) / ((2 * u ^ 2) * (δ * L) ^ 3) := by ring
        rw [hrew, le_div_iff₀ hden]
        linarith
      exact le_trans h32_div hmul
    have h32_r' : ((32 : ℚ) : ℝ) ≤ ((ε ^ 3 * r : ℚ) : ℝ) := by simpa using h32_r
    exact_mod_cast h32_r'
  have h2pow_lb : (n : ℝ) ^ (-(δ / 10)) ≤ (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) := by
    have hK_le : K_exp ≤ L ^ δ := by
      have hpow := Real.rpow_le_rpow (by positivity) hL_thr1 hδ0.le
      have heq : L_thr1 ^ δ = K_exp := by
        dsimp only [L_thr1]
        rw [← Real.rpow_mul hK_exp_pos.le, one_div_mul_cancel (ne_of_gt hδ0), Real.rpow_one]
      rwa [heq] at hpow
    have h6_exp : 6 * (ε : ℝ) * (d : ℝ) * Real.log 2 ≤ (δ / 10) * L := by
      have hprod : 6 * (ε : ℝ) * (d : ℝ) * Real.log 2 ≤
          6 * (240 / (δ * L)) * u ^ (2 - δ) * Real.log 2 := by
        have hεd_ub : (ε : ℝ) * (d : ℝ) ≤ (240 / (δ * L)) * u ^ (2 - δ) :=
          mul_le_mul hε_r_ub hd_ub (Nat.cast_nonneg d) (by positivity)
        calc 6 * (ε : ℝ) * (d : ℝ) * Real.log 2
            = (6 * Real.log 2) * ((ε : ℝ) * (d : ℝ)) := by ring
          _ ≤ (6 * Real.log 2) * ((240 / (δ * L)) * u ^ (2 - δ)) :=
              mul_le_mul_of_nonneg_left hεd_ub (by positivity)
          _ = 6 * (240 / (δ * L)) * u ^ (2 - δ) * Real.log 2 := by ring
      have hrew : 6 * (240 / (δ * L)) * u ^ (2 - δ) * Real.log 2 =
          (1440 / (δ * (Real.log 2) ^ (1 - δ))) * L ^ (1 - δ) := by
        dsimp only [u]
        rw [Real.div_rpow hL_pos.le hlog2_pos.le]
        have hL_split : L ^ (2 - δ) = L * L ^ (1 - δ) := by
          calc L ^ (2 - δ) = L ^ (1 + (1 - δ)) := by ring_nf
            _ = L ^ (1 : ℝ) * L ^ (1 - δ) := Real.rpow_add hL_pos 1 (1 - δ)
            _ = L * L ^ (1 - δ) := by rw [Real.rpow_one]
        have h2_split : (Real.log 2) ^ (2 - δ) = Real.log 2 * (Real.log 2) ^ (1 - δ) := by
          calc (Real.log 2) ^ (2 - δ) = (Real.log 2) ^ (1 + (1 - δ)) := by ring_nf
            _ = (Real.log 2) ^ (1 : ℝ) * (Real.log 2) ^ (1 - δ) :=
                Real.rpow_add hlog2_pos 1 (1 - δ)
            _ = Real.log 2 * (Real.log 2) ^ (1 - δ) := by rw [Real.rpow_one]
        rw [hL_split, h2_split]
        field_simp [hL_pos.ne', hlog2_pos.ne', hlog2_1δ_pos.ne', hδ0.ne']
        ring
      have h1440_le : (1440 / (δ * (Real.log 2) ^ (1 - δ))) * L ^ (1 - δ) ≤ (δ / 10) * L := by
        have h1 : 14400 / (δ ^ 2 * (Real.log 2) ^ (1 - δ)) ≤ L ^ δ := by
          dsimp only [K_exp] at hK_le; linarith
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ δ / 10))
          (by positivity : 0 ≤ L ^ (1 - δ))
        have hL_id : L ^ δ * (δ / 10) * L ^ (1 - δ) = (δ / 10) * L := by
          have hsp : L ^ δ * L ^ (1 - δ) = L := by
            rw [← Real.rpow_add hL_pos]
            have : δ + (1 - δ) = 1 := by ring
            rw [this, Real.rpow_one]
          calc L ^ δ * (δ / 10) * L ^ (1 - δ) = (δ / 10) * (L ^ δ * L ^ (1 - δ)) := by ring
            _ = (δ / 10) * L := by rw [hsp]
        have hC_id : (14400 / (δ ^ 2 * (Real.log 2) ^ (1 - δ))) * (δ / 10) * L ^ (1 - δ) =
            (1440 / (δ * (Real.log 2) ^ (1 - δ))) * L ^ (1 - δ) := by
          field_simp [hδ0.ne', hlog2_1δ_pos.ne']
          ring
        linarith
      exact le_trans hprod (hrew ▸ h1440_le)
    rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    dsimp only [L] at h6_exp
    linarith
  have hexp_ge : (n : ℝ) ^ (δ / 2) ≤
      (ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / (4800 * m) := by
    have hlog_a : L ≤ (1 / a_log) * (n : ℝ) ^ a_log := log_le_inv_mul_rpow hn_ge1 ha_pos
    have hL9_le : L ^ 9 ≤ (90 / δ) ^ 9 * (n : ℝ) ^ (δ / 10) := by
      have h1 := pow_le_pow_left₀ hL_pos.le hlog_a 9
      have hinv : 1 / a_log = 90 / δ := by dsimp only [a_log]; ring
      have hrp : ((n : ℝ) ^ a_log) ^ 9 = (n : ℝ) ^ (δ / 10) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ a_log), ← Real.rpow_mul hn_pos.le]
        congr 1; dsimp only [a_log]; ring
      calc L ^ 9 ≤ ((1 / a_log) * (n : ℝ) ^ a_log) ^ 9 := h1
        _ = (90 / δ) ^ 9 * ((n : ℝ) ^ a_log) ^ 9 := by rw [mul_pow, hinv]
        _ = (90 / δ) ^ 9 * (n : ℝ) ^ (δ / 10) := by rw [hrp]
    have hB_le : (90 / δ) ^ 9 / C_inv1 ≤ (n : ℝ) ^ (δ / 10) := by
      have := hN_sz n hn_sz
      dsimp only [B_poly] at this
      linarith
    have hL9_C : L ^ 9 ≤ C_inv1 * (n : ℝ) ^ (δ / 5) := by
      have hC_pos : 0 < C_inv1 := by dsimp only [C_inv1]; positivity
      have h1 : (90 / δ) ^ 9 ≤ C_inv1 * (n : ℝ) ^ (δ / 10) := by
        rw [mul_comm]
        exact (div_le_iff₀ hC_pos).mp hB_le
      calc L ^ 9 ≤ (90 / δ) ^ 9 * (n : ℝ) ^ (δ / 10) := hL9_le
        _ ≤ (C_inv1 * (n : ℝ) ^ (δ / 10)) * (n : ℝ) ^ (δ / 10) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = C_inv1 * ((n : ℝ) ^ (δ / 10) * (n : ℝ) ^ (δ / 10)) := by ring
        _ = C_inv1 * (n : ℝ) ^ (δ / 5) := by
            congr 1; rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hε5 : (120 / (δ * L)) ^ 5 ≤ (ε : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hε_r_lb 5
    have hr2 : ((n : ℝ) ^ (1 - δ / 10) / (2 * u ^ 2)) ^ 2 ≤ (r : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hr_rpow_lb 2
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hm_ge1
    have hr2_rew : ((n : ℝ) ^ (1 - δ / 10) / (2 * u ^ 2)) ^ 2 =
        (n : ℝ) ^ (2 - δ / 5) / (4 * (1 / Real.log 2) ^ 4 * L ^ 4) := by
      have hn2 : ((n : ℝ) ^ (1 - δ / 10)) ^ 2 = (n : ℝ) ^ (2 - δ / 5) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - δ / 10)), ← Real.rpow_mul hn_pos.le]
        congr 1; ring
      dsimp only [u]
      rw [div_pow, hn2]
      field_simp [hlog2_pos.ne', hL_pos.ne']
      ring
    have hnum_lb : C_inv1 * (n : ℝ) ^ (7 * δ / 10) / L ^ 9 ≤
        (ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / (4800 * m) := by
      have h1 : (120 / (δ * L)) ^ 5 * ((n : ℝ) ^ (1 - δ / 10) / (2 * u ^ 2)) ^ 2 *
            (n : ℝ) ^ (-(δ / 10)) / (4800 * (n : ℝ) ^ (2 - δ)) ≤
          (ε : ℝ) ^ 5 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (-(6 : ℝ) * (ε : ℝ) * d) / (4800 * m) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        refine mul_le_mul (mul_le_mul (mul_le_mul hε5 hr2 (by positivity) (by positivity))
          h2pow_lb (by positivity) (by positivity)) ?_ (by positivity) (by positivity)
        have h4800_m : 1 / (4800 * (n : ℝ) ^ (2 - δ)) ≤ 1 / (4800 * (m : ℝ)) :=
          one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 4800 * (m : ℝ))
            (mul_le_mul_of_nonneg_left hm_ub (by norm_num))
        simpa [one_div] using h4800_m
      have h_exp_eq : ((n : ℝ) ^ (2 - δ / 5) * (n : ℝ) ^ (-(δ / 10))) / (n : ℝ) ^ (2 - δ) =
          (n : ℝ) ^ (7 * δ / 10) := by
        rw [← Real.rpow_add hn_pos, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
          ← Real.rpow_add hn_pos]
        congr 1; ring
      have hLHS_eq : (120 / (δ * L)) ^ 5 * ((n : ℝ) ^ (1 - δ / 10) / (2 * u ^ 2)) ^ 2 *
            (n : ℝ) ^ (-(δ / 10)) / (4800 * (n : ℝ) ^ (2 - δ)) =
          C_inv1 * (n : ℝ) ^ (7 * δ / 10) / L ^ 9 := by
        rw [hr2_rew]
        dsimp only [C_inv1]
        calc (120 / (δ * L)) ^ 5 *
              ((n : ℝ) ^ (2 - δ / 5) / (4 * (1 / Real.log 2) ^ 4 * L ^ 4)) *
              (n : ℝ) ^ (-(δ / 10)) / (4800 * (n : ℝ) ^ (2 - δ))
            = ((120 / δ) ^ 5 / (4 * 4800 * (1 / Real.log 2) ^ 4)) *
                (((n : ℝ) ^ (2 - δ / 5) * (n : ℝ) ^ (-(δ / 10))) / (n : ℝ) ^ (2 - δ)) / L ^ 9 := by
                  field_simp [hL_pos.ne', hlog2_pos.ne', hδ0.ne']
          _ = ((120 / δ) ^ 5 / (4 * 4800 * (1 / Real.log 2) ^ 4)) * (n : ℝ) ^ (7 * δ / 10) / L ^ 9 := by
                rw [h_exp_eq]
      rwa [hLHS_eq] at h1
    have hn_delta_le : (n : ℝ) ^ (δ / 2) ≤ C_inv1 * (n : ℝ) ^ (7 * δ / 10) / L ^ 9 := by
      rw [le_div_iff₀ (pow_pos hL_pos 9)]
      have h1 : (n : ℝ) ^ (δ / 2) * L ^ 9 ≤ (n : ℝ) ^ (δ / 2) * (C_inv1 * (n : ℝ) ^ (δ / 5)) :=
        mul_le_mul_of_nonneg_left hL9_C (by positivity)
      have h2 : (n : ℝ) ^ (δ / 2) * (C_inv1 * (n : ℝ) ^ (δ / 5)) = C_inv1 * (n : ℝ) ^ (7 * δ / 10) := by
        calc (n : ℝ) ^ (δ / 2) * (C_inv1 * (n : ℝ) ^ (δ / 5))
            = C_inv1 * ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 5)) := by ring
          _ = C_inv1 * (n : ℝ) ^ (δ / 2 + δ / 5) := by rw [← Real.rpow_add hn_pos]
          _ = C_inv1 * (n : ℝ) ^ (7 * δ / 10) := by congr 1; ring
      exact le_trans h1 (le_of_eq h2)
    exact le_trans hn_delta_le hnum_lb
  exact le_trans (Real.exp_le_exp.mpr hexp_ge)
    (sokolov22_thm14_universal G f b ε hε0 hε3 hd_ge1 hr_ge1 hexp hbal hεd hε3r π)

end PNP.SokolovHeavyWidthClosureGameCore
