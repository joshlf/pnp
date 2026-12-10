/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.SokolovHeavyWidthFunctionalCore
import PNP.ABSRWBoundaryExpansion
import PNP.RazborovPRGClosureOperatorCore

/-!
# Sokolov (CCC 2022) Self-Reductions, Expander Existence, and Size-to-Heavy-Width Reduction

Formalizes the random-restriction and boundary-expander machinery reducing short `DAGRes` proofs
of `PRG_{G,f,b}` to proofs of bounded `γ^3`-heavy width from Dmitry Sokolov, *"Pseudorandom
Generators, Resolution and Heavy Width"* (*CCC 2022*, LIPIcs Vol. 234, pp. 15:1–15:22,
`https://doi.org/10.4230/LIPIcs.CCC.2022.15`; ECCC Report TR21-076 Revision 1).

## Main Components

1. **Induced Subgraph Boundaries & Expansion (`Section 1`):**
   - Defines `remNbr`, `remNbrSet`, `remBdry`, and `IsSubBoundaryExpander G S_L S_R r c` for
     degree-at-most-`Δ` induced subgraphs `G \ (S_L ∪ S_R)`.
   - Proves boundary partitioning across `rowBdry`, boundary inclusion under unions, equivalence with
     `HasBoundaryExpansion`, and rational vertex-to-boundary expansion conversion.

2. **Pure-`Nat` Expander Existence (`Lemma 9`, de Rezende et al. 2020, `Section 2`):**
   - Proves `exists_vertex_and_boundary_expander_nat` in pure `Nat` arithmetic over
     `allTuples (subsetsOfLen Δ (finRange n)) m` under `(12 * m)^q * 3^{q * Δ} ≤ χ^{p * Δ}`
     and `r * Δ * χ ≤ n`.
   - Connects this to `exists_expander_of_log_ineq` via `Real.log`, supporting rational vertex
     deficit `ξ = p / q` (`2 * p < q`) large enough for `ξ ln χ ≥ 2` in the asymptotic
     `Theorem 15` instantiation.

3. **Peeling (`Proposition 5`), Bad-Set Bounding (`Lemma 27`), & Vertex Erasure (`Lemma 28`,
   `Section 3`):**
   - Proves `exists_peeling_order`, `satisfy_outside_of_subExpander`, `small_bad_bdry_card_le`,
     and `erase_vertex_subExpander` (yielding `(1 - 3/2 * ε) Δ` from `(1 - ε) Δ`, and
     `(1 - 3 * ε) Δ` from `(1 - 2 * ε) Δ`, uniformly for bounded-degree induced subgraphs).
   - Defines `SelfReduction G f b r ε` (`Definition 20`), requiring `G \ (L_ρ ∪ N(L_ρ))` to be
     an `(r, Δ, (1 - 2ε)Δ)`-boundary expander.

4. **`Algorithm 1`, `Proposition 29`, `Lemma 22`, & `Theorem 23` (`Section 4`):**
   - Formalizes `AlgState`, `algStep` (sampling an alive output bit `v ∉ O ∪ C`, picking a local
     preimage `z`, deleting a maximal `(1 - 2ε)Δ`-contracting block `B` disjoint from `O_{i+1}`,
     and peeling `B`), `Proposition 29` (`|C_i| ≤ ε^2 r / 32` and `(r, Δ, (1 - 2ε)Δ)`-expansion
     invariant), and `selfReduction_exists` (`Lemma 22`).
   - Proves `selfReduction_low_heavyWidth_of_small_proof` (`Theorem 23`) via finite `ℚ`-valued
     tree averaging and `Real.add_one_le_exp`.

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

namespace PNP.SokolovHeavyWidthSelfReductionCore

open scoped BigOperators Classical
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Clause CNF)
open PNP.DAGResolutionWidthSize (DAGResStep DAGResProof memBool)
open PNP.ABSRWGenerator (allTuples allTuples_length mem_allTuples_iff
  countMask_le count_tuples_restricted subsetsOfLen subsetsOfLen_length mem_subsetsOfLen_iff
  subsetsOfLen_nodup filter_subsets_in_J_le choose_mul_pow_le_choose choose_mul_self_pow_le)
open PNP.ABSRWGeneratorTautologyCore (BipartiteGenGraph HasBoundaryExpansion nwRowEval
  InNWRange IsKImmunePred)
open PNP.RazborovPRGClosureOperatorCore (rowNbr mem_rowNbr card_rowNbr nbrSet mem_nbrSet
  nbrSet_mono rowNbr_subset_nbrSet bdry mem_bdry rowBdry mem_rowBdry rowBdry_subset_bdry
  IsExpander isExpander_of_hasBoundaryExpansion peel_sat RowSat)
open PNP.SokolovHeavyWidthFunctionalCore

/-! ## Section 1: Induced Subgraph Boundaries and Expansion -/

/-- Remaining neighbors `rowNbr G i \ S_R` of output row `i` after removing seed set `S_R`. -/
def remNbr {m n d : Nat} (G : BipartiteGenGraph m n d) (S_R : Finset (Fin n))
    (i : Fin m) : Finset (Fin n) :=
  rowNbr G i \ S_R

/-- Remaining neighborhood `nbrSet G I \ S_R` of a row set `I` after removing seed set `S_R`. -/
def remNbrSet {m n d : Nat} (G : BipartiteGenGraph m n d) (S_R : Finset (Fin n))
    (I : Finset (Fin m)) : Finset (Fin n) :=
  nbrSet G I \ S_R

/-- Induced unique-neighbor boundary `bdry G I \ S_R` of `I` in `G \ (S_L ∪ S_R)`. -/
def remBdry {m n d : Nat} (G : BipartiteGenGraph m n d) (S_R : Finset (Fin n))
    (I : Finset (Fin m)) : Finset (Fin n) :=
  bdry G I \ S_R

/-- Exact membership characterization of `remBdry G S_R I`. -/
theorem mem_remBdry_iff {m n d : Nat} (G : BipartiteGenGraph m n d)
    (S_R : Finset (Fin n)) (I : Finset (Fin m)) (v : Fin n) :
    v ∈ remBdry G S_R I ↔
      ∃ i ∈ I, v ∈ remNbr G S_R i ∧ ∀ i' ∈ I, v ∈ remNbr G S_R i' → i' = i := by
  simp only [remBdry, Finset.mem_sdiff, mem_bdry, remNbr]
  constructor
  · rintro ⟨⟨i, hi, hvi, huniq⟩, hvR⟩
    exact ⟨i, hi, ⟨hvi, hvR⟩, fun i' hi' hvi' => huniq i' hi' hvi'.1⟩
  · rintro ⟨i, hi, ⟨hvi, hvR⟩, huniq⟩
    exact ⟨⟨i, hi, hvi, fun i' hi' hvi' => huniq i' hi' ⟨hvi', hvR⟩⟩, hvR⟩

/-- `remBdry G S_R I` is partitioned by the disjoint family `rowBdry G I i \ S_R` (`i ∈ I`). -/
theorem card_remBdry_eq_sum {m n d : Nat} (G : BipartiteGenGraph m n d)
    (S_R : Finset (Fin n)) (I : Finset (Fin m)) :
    (remBdry G S_R I).card = ∑ i ∈ I, (rowBdry G I i \ S_R).card := by
  have hpart : remBdry G S_R I = I.biUnion (fun i => rowBdry G I i \ S_R) := by
    ext v
    simp only [remBdry, Finset.mem_sdiff, mem_bdry, Finset.mem_biUnion, mem_rowBdry]
    constructor
    · rintro ⟨⟨i, hi, hvi, huniq⟩, hvR⟩
      exact ⟨i, hi, ⟨⟨hvi, fun i' hi' hne hvi' => hne (huniq i' hi' hvi')⟩, hvR⟩⟩
    · rintro ⟨i, hi, ⟨⟨hvi, huniq⟩, hvR⟩⟩
      refine ⟨⟨i, hi, hvi, fun i' hi' hvi' => ?_⟩, hvR⟩
      by_contra hne
      exact huniq i' hi' hne hvi'
  have hdisj : (I : Set (Fin m)).PairwiseDisjoint (fun i => rowBdry G I i \ S_R) := by
    intro i₁ hi₁ i₂ hi₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := ((mem_rowBdry G I i₁ v).mp (Finset.mem_sdiff.mp hv₁).1).1
    have h2 := ((mem_rowBdry G I i₂ v).mp (Finset.mem_sdiff.mp hv₂).1).2 i₁ hi₁ hne
    exact h2 h1
  rw [hpart, Finset.card_biUnion hdisj]

/-- Shrinking the excluded seed set `S_R` can only enlarge `remBdry`. -/
theorem remBdry_mono_right {m n d : Nat} (G : BipartiteGenGraph m n d)
    {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂) (I : Finset (Fin m)) :
    remBdry G S₂ I ⊆ remBdry G S₁ I := by
  intro v hv
  obtain ⟨hvb, hv2⟩ := Finset.mem_sdiff.mp hv
  exact Finset.mem_sdiff.mpr ⟨hvb, fun hv1 => hv2 (h hv1)⟩

/-- Boundary decomposition under taking a union `A ∪ B` of left vertex sets. -/
theorem bdry_union_sdiff_subset {m n d : Nat} (G : BipartiteGenGraph m n d)
    (A B : Finset (Fin m)) (J : Finset (Fin n)) :
    bdry G (A ∪ B) \ J ⊆ (bdry G A \ J) ∪ (bdry G B \ (J ∪ nbrSet G A)) := by
  intro v hv
  obtain ⟨hvb, hvJ⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨w, hw, hvw, huniq⟩ := (mem_bdry G (A ∪ B) v).mp hvb
  by_cases hwA : w ∈ A
  · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, hvJ⟩)
    exact (mem_bdry G A v).mpr
      ⟨w, hwA, hvw, fun w' hw' hvw' => huniq w' (Finset.mem_union_left B hw') hvw'⟩
  · have hwB : w ∈ B := (Finset.mem_union.mp hw).resolve_left hwA
    refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
    · exact (mem_bdry G B v).mpr
        ⟨w, hwB, hvw, fun w' hw' hvw' => huniq w' (Finset.mem_union_right A hw') hvw'⟩
    · intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hvJ h1
      · obtain ⟨a, ha, hva⟩ := (mem_nbrSet G A v).mp h2
        have heq := huniq a (Finset.mem_union_left B ha) hva
        exact hwA (heq ▸ ha)

/-- Induced `(r, Δ, c)`-boundary expansion of `G \ (S_L ∪ S_R)` with rational expansion
threshold `c : ℚ`. -/
def IsSubBoundaryExpander {m n d : Nat} (G : BipartiteGenGraph m n d)
    (S_L : Finset (Fin m)) (S_R : Finset (Fin n)) (r : Nat) (c : ℚ) : Prop :=
  ∀ I : Finset (Fin m), Disjoint I S_L → I.card ≤ r →
    c * (I.card : ℚ) ≤ ((remBdry G S_R I).card : ℚ)

/-- Monotonicity of `IsSubBoundaryExpander` in `r`, `c`, `S_L`, and `S_R`. -/
theorem IsSubBoundaryExpander.mono {m n d : Nat} {G : BipartiteGenGraph m n d}
    {S_L₁ S_L₂ : Finset (Fin m)} {S_R₁ S_R₂ : Finset (Fin n)} {r₁ r₂ : Nat} {c₁ c₂ : ℚ}
    (hL : S_L₁ ⊆ S_L₂) (hR : S_R₂ ⊆ S_R₁) (hr : r₂ ≤ r₁) (hc : c₂ ≤ c₁)
    (h : IsSubBoundaryExpander G S_L₁ S_R₁ r₁ c₁) :
    IsSubBoundaryExpander G S_L₂ S_R₂ r₂ c₂ := by
  intro I hI_disj hI_le
  have h1 := h I (Finset.disjoint_of_subset_right hL hI_disj) (le_trans hI_le hr)
  have h2 : c₂ * (I.card : ℚ) ≤ c₁ * (I.card : ℚ) :=
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
  have h3 : ((remBdry G S_R₁ I).card : ℚ) ≤ ((remBdry G S_R₂ I).card : ℚ) := by
    exact_mod_cast Finset.card_le_card (remBdry_mono_right G hR I)
  exact le_trans h2 (le_trans h1 h3)

/-- Any `HasBoundaryExpansion G r cNat` (`Nat`) induces `IsSubBoundaryExpander G ∅ ∅ r cNat`. -/
theorem isSubBoundaryExpander_of_hasBoundaryExpansion {m n d r cNat : Nat}
    {G : BipartiteGenGraph m n d} (h : HasBoundaryExpansion G r cNat) :
    IsSubBoundaryExpander G ∅ ∅ r (cNat : ℚ) := by
  have hexp := isExpander_of_hasBoundaryExpansion h
  intro I _ hI_le
  have hnat : cNat * I.card ≤ (bdry G I).card := hexp I hI_le
  have hsdiff : remBdry G ∅ I = bdry G I := Finset.sdiff_empty
  rw [hsdiff]
  exact_mod_cast hnat

/-- Double-counting edge inequality: `2 * |N(I)| ≤ |∂(I)| + d * |I|` for every `I`. -/
theorem two_mul_card_nbrSet_le {m n d : Nat} (G : BipartiteGenGraph m n d) (I : Finset (Fin m)) :
    2 * (nbrSet G I).card ≤ (bdry G I).card + d * I.card := by
  let deg (v : Fin n) : Nat := (I.filter fun i => v ∈ rowNbr G i).card
  have hsum_deg : ∑ v ∈ nbrSet G I, deg v = d * I.card := by
    have h1 : ∀ v ∈ nbrSet G I, deg v = ∑ i ∈ I, (if v ∈ rowNbr G i then 1 else 0) := by
      intro v _
      dsimp only [deg]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ i ∈ I, (∑ v ∈ nbrSet G I, (if v ∈ rowNbr G i then 1 else 0)) = d := by
      intro i hi
      have hsub : rowNbr G i ⊆ nbrSet G I := rowNbr_subset_nbrSet G hi
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        Finset.sum_const, smul_eq_mul, mul_one, card_rowNbr]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hbdry_sub : bdry G I ⊆ nbrSet G I := by
    intro v hv
    obtain ⟨i, hi, hvi, _⟩ := (mem_bdry G I v).mp hv
    exact (mem_nbrSet G I v).mpr ⟨i, hi, hvi⟩
  have hsplit : (nbrSet G I).card = (bdry G I).card + (nbrSet G I \ bdry G I).card := by
    have h := Finset.card_sdiff_add_card_eq_card hbdry_sub
    omega
  have hsum_split : ∑ v ∈ nbrSet G I, deg v =
      (∑ v ∈ bdry G I, deg v) + ∑ v ∈ nbrSet G I \ bdry G I, deg v := by
    rw [← Finset.sum_sdiff hbdry_sub, Nat.add_comm]
  have hdeg_one : ∀ v ∈ bdry G I, 1 ≤ deg v := by
    intro v hv
    obtain ⟨i, hi, hvi, _⟩ := (mem_bdry G I v).mp hv
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hvi⟩⟩
  have hdeg_two : ∀ v ∈ nbrSet G I \ bdry G I, 2 ≤ deg v := by
    intro v hv
    obtain ⟨hvN, hvB⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨i₁, hi₁, hvi₁⟩ := (mem_nbrSet G I v).mp hvN
    have hnot : ¬ ∀ i' ∈ I, v ∈ rowNbr G i' → i' = i₁ := fun hall =>
      hvB ((mem_bdry G I v).mpr ⟨i₁, hi₁, hvi₁, hall⟩)
    push Not at hnot
    obtain ⟨i₂, hi₂, hvi₂, hne⟩ := hnot
    have hsub : ({i₁, i₂} : Finset (Fin m)) ⊆ I.filter fun i => v ∈ rowNbr G i := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.mem_filter.mpr ⟨hi₁, hvi₁⟩
      · obtain rfl := Finset.mem_singleton.mp hx2
        exact Finset.mem_filter.mpr ⟨hi₂, hvi₂⟩
    have hc2 : ({i₁, i₂} : Finset (Fin m)).card = 2 := Finset.card_pair (Ne.symm hne)
    exact hc2 ▸ Finset.card_le_card hsub
  have hs1 : (bdry G I).card ≤ ∑ v ∈ bdry G I, deg v := by
    calc (bdry G I).card = ∑ _v ∈ bdry G I, 1 := by simp
      _ ≤ ∑ v ∈ bdry G I, deg v := Finset.sum_le_sum hdeg_one
  have hs2 : 2 * (nbrSet G I \ bdry G I).card ≤ ∑ v ∈ nbrSet G I \ bdry G I, deg v := by
    calc 2 * (nbrSet G I \ bdry G I).card
        = ∑ _v ∈ nbrSet G I \ bdry G I, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ nbrSet G I \ bdry G I, deg v := Finset.sum_le_sum hdeg_two
  omega

/-- Converts `(r, (1 - ξ) d)`-vertex expansion into `(r, d, (1 - 2ξ) d)`-boundary expansion
over `ℚ`. -/
theorem subBoundaryExpander_of_vertex_expansion {m n d r : Nat}
    (G : BipartiteGenGraph m n d) (ξ : ℚ)
    (hv : ∀ I : Finset (Fin m), I.card ≤ r → ((1 - ξ) * d : ℚ) * (I.card : ℚ) ≤
      ((nbrSet G I).card : ℚ)) :
    IsSubBoundaryExpander G ∅ ∅ r ((1 - 2 * ξ) * d) := by
  intro I _ hI
  have hvI := hv I hI
  have hdc : (2 : ℚ) * ((nbrSet G I).card : ℚ) ≤ ((bdry G I).card : ℚ) + (d : ℚ) * (I.card : ℚ) := by
    exact_mod_cast two_mul_card_nbrSet_le G I
  have hsdiff : remBdry G ∅ I = bdry G I := Finset.sdiff_empty
  rw [hsdiff]
  linarith

/-! ## Section 2: Pure-`Nat` Expander Existence (`Lemma 9`, `[P2-SOK22-LEM9-XI]`) -/

/-- Builds a regular `BipartiteGenGraph m n d` from `m` `d`-element sublists of `List.finRange n`. -/
def genGraphFromRows (m n d : Nat) (rows : List (List (Fin n))) (hlen : rows.length = m)
    (hrows : ∀ row ∈ rows, row.length = d ∧ row.Sublist (List.finRange n)) :
    BipartiteGenGraph m n d where
  nbr i p :=
    have hilt : i.val < rows.length := hlen ▸ i.isLt
    let row := rows[i.val]'hilt
    have hmem : row ∈ rows := List.getElem_mem hilt
    have hrlen : row.length = d := (hrows _ hmem).1
    row[p.val]'(hrlen ▸ p.isLt)
  nbr_inj i p₁ p₂ heq := by
    have hilt : i.val < rows.length := hlen ▸ i.isLt
    let row := rows[i.val]'hilt
    have hmem : row ∈ rows := List.getElem_mem hilt
    have hnd : row.Nodup :=
      (List.nodup_finRange n).sublist (hrows _ hmem).2
    have hrlen : row.length = d := (hrows _ hmem).1
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hp : (⟨p₁.val, hrlen ▸ p₁.isLt⟩ : Fin row.length) = ⟨p₂.val, hrlen ▸ p₂.isLt⟩ :=
      hinj heq
    have hveq : p₁.val = p₂.val := congrArg (Fin.val : Fin row.length → Nat) hp
    exact Fin.ext hveq

/-- Exact neighborhood characterization of `genGraphFromRows`. -/
theorem mem_rowNbr_genGraphFromRows {m n d : Nat} {rows : List (List (Fin n))}
    {hlen : rows.length = m}
    {hrows : ∀ row ∈ rows, row.length = d ∧ row.Sublist (List.finRange n)}
    (i : Fin m) (v : Fin n) :
    v ∈ rowNbr (genGraphFromRows m n d rows hlen hrows) i ↔
      v ∈ rows[i.val]'(hlen ▸ i.isLt) := by
  have hilt : i.val < rows.length := hlen ▸ i.isLt
  have hrlen : (rows[i.val]'hilt).length = d := (hrows _ (List.getElem_mem hilt)).1
  rw [mem_rowNbr]
  constructor
  · rintro ⟨p, hp⟩
    dsimp only [genGraphFromRows] at hp
    rw [← hp]
    exact List.getElem_mem _
  · intro hv
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hv
    exact ⟨⟨idx, hrlen ▸ hidx⟩, by dsimp only [genGraphFromRows]; exact hget⟩

private theorem memBool_iff_mem {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with h1 | h2
        · rw [of_decide_eq_true h1]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp h2)
      · intro h
        rcases List.mem_cons.mp h with rfl | h2
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr h2))

private theorem sum_const_le_s2 {α : Type} (l : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      omega

private theorem filter_or_len_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [List.filter_cons]
      cases p x <;> cases q x <;> simp <;> omega

private theorem filter_any_len_le {α β : Type} (l : List α) (ps : List β) (f : β → α → Bool) :
    (l.filter (fun x => ps.any (fun p => f p x))).length ≤
      (ps.map (fun p => (l.filter (f p)).length)).sum := by
  induction ps with
  | nil =>
      simp only [List.any_nil, List.map_nil, List.sum_nil]
      have h0 : ∀ (xs : List α), (xs.filter (fun _ => false)).length = 0 := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih => exact ih
      rw [h0 l]
  | cons p ps ih =>
      simp only [List.any_cons, List.map_cons, List.sum_cons]
      exact Nat.le_trans (filter_or_len_le l (f p) (fun x => ps.any (fun q => f q x)))
        (Nat.add_le_add_left ih _)

private theorem list_range_succ_cons_s2 (k : Nat) :
    List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      calc List.range (k + 1 + 1)
          = List.range (k + 1) ++ [k + 1] := List.range_succ
        _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ih]
        _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := rfl
        _ = 0 :: ((List.range k ++ [k]).map (· + 1)) := by rw [List.map_append]; rfl
        _ = 0 :: (List.range (k + 1)).map (· + 1) := by rw [← List.range_succ]

private theorem allPosOk_eq_all_I_s2 {α : Type} (p : α → Bool) {m : Nat} (I : List (Fin m))
    (rows : List α) (hlen : rows.length = m) :
    PNP.ABSRWGenerator.allPosOk p m (fun idx => memBool idx (I.map Fin.val)) rows =
      I.all (fun i => match rows[i.val]? with | some r => p r | none => false) := by
  suffices hgen : ∀ (k : Nat) (xs : List α) (S : List Nat),
      xs.length = k →
      PNP.ABSRWGenerator.allPosOk p k (fun idx => memBool idx S) xs =
        (List.range k).all (fun idx =>
          if memBool idx S = true then
            match xs[idx]? with | some r => p r | none => false
          else true) by
    rw [hgen m rows (I.map Fin.val) hlen]
    cases hL : (List.range m).all (fun idx =>
        if memBool idx (I.map Fin.val) = true then
          match rows[idx]? with | some r => p r | none => false
        else true) with
    | true =>
        symm
        rw [List.all_eq_true] at hL ⊢
        intro i hi
        have hmem : memBool i.val (I.map Fin.val) = true :=
          memBool_iff_mem.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩)
        have hri := hL i.val (List.mem_range.mpr i.isLt)
        rw [hmem] at hri; simpa using hri
    | false =>
        symm
        refine Bool.eq_false_iff.mpr fun hR => ?_
        have hT : (List.range m).all (fun idx =>
            if memBool idx (I.map Fin.val) = true then
              match rows[idx]? with | some r => p r | none => false
            else true) = true := by
          rw [List.all_eq_true]
          intro idx hidx
          cases hm : memBool idx (I.map Fin.val) with
          | false => rfl
          | true =>
              simp only [↓reduceIte]
              obtain ⟨i, hi, hival⟩ := List.mem_map.mp (memBool_iff_mem.mp hm)
              rw [← hival]
              exact List.all_eq_true.mp hR i hi
        rw [hT] at hL; cases hL
  intro k
  induction k with
  | zero => intro xs S _; simp [PNP.ABSRWGenerator.allPosOk]
  | succ k ih =>
      intro xs S hxs
      cases xs with
      | nil => cases hxs
      | cons x xs' =>
          have hxs' : xs'.length = k := Nat.succ.inj hxs
          let S' := S.filterMap (fun t => match t with | 0 => none | u + 1 => some u)
          have hshift : ∀ idx : Nat, memBool (idx + 1) S = memBool idx S' := by
            intro idx
            cases h1 : memBool (idx + 1) S with
            | true =>
                symm; apply memBool_iff_mem.mpr
                exact List.mem_filterMap.mpr ⟨idx + 1, memBool_iff_mem.mp h1, rfl⟩
            | false =>
                symm; refine Bool.eq_false_iff.mpr fun h2 => ?_
                obtain ⟨t, ht, hteq⟩ := List.mem_filterMap.mp (memBool_iff_mem.mp h2)
                cases t with
                | zero => cases hteq
                | succ u =>
                    have hu : u = idx := Option.some.inj hteq
                    subst hu
                    have := memBool_iff_mem.mpr ht
                    rw [h1] at this; cases this
          have hfn : (fun idx => memBool (idx + 1) S) = (fun idx => memBool idx S') :=
            funext hshift
          rw [PNP.ABSRWGenerator.allPosOk, hfn, ih xs' S' hxs', list_range_succ_cons_s2,
            List.all_cons, List.all_map]
          congr 1
          congr 1
          funext idx
          simp only [Function.comp, List.getElem?_cons_succ, hshift idx]

private theorem countMask_fin_nodup_s2 {m : Nat} (I : List (Fin m)) (hnd : I.Nodup) :
    PNP.ABSRWGenerator.countMask m (fun idx => memBool idx (I.map Fin.val)) = I.length := by
  suffices hgen : ∀ (k : Nat) (S : List Nat), S.Nodup → (∀ t ∈ S, t < k) →
      PNP.ABSRWGenerator.countMask k (fun idx => memBool idx S) = S.length by
    have hnd_map : (I.map Fin.val).Nodup := hnd.map fun a b hab => Fin.ext hab
    have hlt_map : ∀ t ∈ I.map Fin.val, t < m := fun t ht => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; exact i.isLt
    rw [hgen m (I.map Fin.val) hnd_map hlt_map, List.length_map]
  intro k
  induction k with
  | zero =>
      intro S _ hlt
      cases S with
      | nil => rfl
      | cons t _ => exact False.elim (Nat.not_lt_zero t (hlt t List.mem_cons_self))
  | succ k ih =>
      intro S hndS hltS
      let S' := S.filterMap (fun t => match t with | 0 => none | u + 1 => some u)
      have hshift : (fun idx => memBool (idx + 1) S) = (fun idx => memBool idx S') := by
        funext idx
        cases h1 : memBool (idx + 1) S with
        | true =>
            symm; exact memBool_iff_mem.mpr
              (List.mem_filterMap.mpr ⟨idx + 1, memBool_iff_mem.mp h1, rfl⟩)
        | false =>
            symm; refine Bool.eq_false_iff.mpr fun h2 => ?_
            obtain ⟨t, ht, hteq⟩ := List.mem_filterMap.mp (memBool_iff_mem.mp h2)
            cases t with
            | zero => cases hteq
            | succ u =>
                have hu : u = idx := Option.some.inj hteq
                subst hu
                have := memBool_iff_mem.mpr ht; rw [h1] at this; cases this
      have hndS' : S'.Nodup := by
        dsimp only [S']
        clear hshift hltS
        induction S with
        | nil => exact List.nodup_nil
        | cons x xs ihs =>
            obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hndS
            cases x with
            | zero => exact ihs hxs_nd
            | succ u =>
                dsimp only [List.filterMap]
                refine List.nodup_cons.mpr ⟨fun hm => ?_, ihs hxs_nd⟩
                obtain ⟨t, ht, hteq⟩ := List.mem_filterMap.mp hm
                cases t with
                | zero => cases hteq
                | succ v =>
                    have hv : v = u := Option.some.inj hteq
                    subst hv; exact hx_nin ht
      have hltS' : ∀ t ∈ S', t < k := by
        intro t ht
        obtain ⟨x, hx, hxeq⟩ := List.mem_filterMap.mp ht
        cases x with
        | zero => cases hxeq
        | succ u =>
            have hu : u = t := Option.some.inj hxeq
            subst hu
            have := hltS (u + 1) hx; omega
      have hlen_split : (if memBool 0 S = true then 1 else 0) + S'.length = S.length := by
        clear hshift hltS hndS' hltS'
        dsimp only [S']
        induction S with
        | nil => rfl
        | cons x xs ihs =>
            obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hndS
            have ih' := ihs hxs_nd
            cases x with
            | zero =>
                have h0in : memBool 0 (0 :: xs) = true := memBool_iff_mem.mpr List.mem_cons_self
                have h0nin : memBool 0 xs = false :=
                  Bool.eq_false_iff.mpr fun hm => hx_nin (memBool_iff_mem.mp hm)
                rw [h0nin] at ih'
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at ih'
                rw [h0in]
                dsimp only [List.filterMap]
                rw [List.length_cons, ih']
                simp only [↓reduceIte]
                omega
            | succ u =>
                have h0eq : memBool 0 ((u + 1) :: xs) = memBool 0 xs := by
                  dsimp only [memBool, List.any_cons]; simp
                rw [h0eq]
                dsimp only [List.filterMap]
                rw [List.length_cons, List.length_cons]
                omega
      rw [PNP.ABSRWGenerator.countMask, hshift, ih S' hndS' hltS', hlen_split]

/-- Boolean check whether `rows` fails `(1 - p/q) d` vertex expansion for some block size
`1 ≤ s ≤ r`. -/
def isBadGenRows (m n d r p q : Nat) (rows : List (List (Fin n))) : Bool :=
  (List.range r).any fun s0 =>
    let s := s0 + 1
    let jsz := ((q - p) * d * s - 1) / q
    (subsetsOfLen s (List.finRange m)).any fun I =>
      (subsetsOfLen jsz (List.finRange n)).any fun J =>
        I.all fun i => match rows[i.val]? with
          | some row => row.all fun v => memBool v J
          | none => false

private theorem nat_counting_step_bound {m n d r p q χ s Jsz : Nat}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hs : 1 ≤ s) (hsr : s ≤ r)
    (hχ : 1 ≤ χ) (hq : 1 ≤ q) (hpq : 2 * p < q)
    (hrn : r * d * χ ≤ n) (hJ_def : Jsz = ((q - p) * d * s - 1) / q)
    (hcond : (12 * m) ^ q * 3 ^ (q * d) ≤ χ ^ (p * d)) :
    2 ^ s * Nat.choose m s * Nat.choose n Jsz * (Nat.choose Jsz d) ^ s ≤
      (Nat.choose n d) ^ s := by
  by_cases hJd : Jsz < d
  · have hz : Nat.choose Jsz d = 0 := Nat.choose_eq_zero_of_lt hJd
    rw [hz, zero_pow (Nat.ne_of_gt hs), Nat.mul_zero]
    exact Nat.zero_le _
  · have hJ_ge_d : d ≤ Jsz := Nat.le_of_not_lt hJd
    have hJ_pos : 1 ≤ Jsz := le_trans hd hJ_ge_d
    have hJ_le_ds : Jsz ≤ d * s := by
      rw [hJ_def]
      refine Nat.div_le_of_le_mul ?_
      have hqp : q - p ≤ q := Nat.sub_le q p
      have hmul : (q - p) * d * s ≤ q * (d * s) := by
        calc (q - p) * d * s = (q - p) * (d * s) := by ring
          _ ≤ q * (d * s) := Nat.mul_le_mul_right _ hqp
      omega
    have hJ_chi_le_n : Jsz * χ ≤ n := by
      calc Jsz * χ ≤ (d * s) * χ := Nat.mul_le_mul_right _ hJ_le_ds
        _ = s * d * χ := by ring
        _ ≤ r * d * χ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsr)
        _ ≤ n := hrn
    have hJ_le_n : Jsz ≤ n := le_trans (Nat.le_mul_of_pos_right Jsz hχ) hJ_chi_le_n
    have hn_pos : 1 ≤ n := le_trans hJ_pos hJ_le_n
    have hexp_ge : p * d * s ≤ (d * s - Jsz) * q := by
      have hmul_div : Jsz * q ≤ (q - p) * d * s - 1 := by
        rw [hJ_def, Nat.mul_comm]
        exact Nat.mul_div_le _ q
      have hqp_pos : 1 ≤ (q - p) * d * s :=
        Nat.mul_pos (Nat.mul_pos (by omega) hd) hs
      have h1 : Jsz * q + p * d * s ≤ q * d * s - 1 := by
        have hqsub : (q - p) * d * s + p * d * s = q * d * s := by
          rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have h2 : (d * s - Jsz) * q = d * s * q - Jsz * q := Nat.sub_mul (d * s) Jsz q
      rw [h2]
      have h3 : d * s * q = q * d * s := by ring
      omega
    have hpow_cond : (6 * m) ^ (s * q) * 3 ^ (d * s * q) ≤ χ ^ (p * d * s) := by
      have h612 : (6 * m) ^ q * 3 ^ (q * d) ≤ (12 * m) ^ q * 3 ^ (q * d) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) q)
      have hs_pow := Nat.pow_le_pow_left (le_trans h612 hcond) s
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hs_pow
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hs_pow
    have hchi_pow : χ ^ (p * d * s) ≤ χ ^ ((d * s - Jsz) * q) :=
      Nat.pow_le_pow_right hχ hexp_ge
    have hJX_pow : (Jsz * χ) ^ ((d * s - Jsz) * q) ≤ n ^ ((d * s - Jsz) * q) :=
      Nat.pow_le_pow_left hJ_chi_le_n _
    have hchi_pos : 0 < χ ^ ((d * s - Jsz) * q) := Nat.pow_pos hχ
    have hcore : (6 * m) ^ (s * q) * 3 ^ (d * s * q) * Jsz ^ ((d * s - Jsz) * q) ≤
        n ^ ((d * s - Jsz) * q) := by
      have h1 : (6 * m) ^ (s * q) * 3 ^ (d * s * q) * Jsz ^ ((d * s - Jsz) * q) *
            χ ^ ((d * s - Jsz) * q) ≤
          n ^ ((d * s - Jsz) * q) * χ ^ ((d * s - Jsz) * q) := by
        calc (6 * m) ^ (s * q) * 3 ^ (d * s * q) * Jsz ^ ((d * s - Jsz) * q) *
                χ ^ ((d * s - Jsz) * q)
            = ((6 * m) ^ (s * q) * 3 ^ (d * s * q)) * (Jsz * χ) ^ ((d * s - Jsz) * q) := by
                rw [Nat.mul_pow]; ring
          _ ≤ χ ^ ((d * s - Jsz) * q) * n ^ ((d * s - Jsz) * q) :=
                Nat.mul_le_mul (le_trans hpow_cond hchi_pow) hJX_pow
          _ = n ^ ((d * s - Jsz) * q) * χ ^ ((d * s - Jsz) * q) := by ring
      exact Nat.le_of_mul_le_mul_right h1 hchi_pos
    have hsplit_n : n ^ (d * s * q) = n ^ (Jsz * q) * n ^ ((d * s - Jsz) * q) := by
      rw [← Nat.pow_add, ← Nat.add_mul, Nat.add_sub_of_le hJ_le_ds]
    have hsplit_J : Jsz ^ (d * s * q) = Jsz ^ (Jsz * q) * Jsz ^ ((d * s - Jsz) * q) := by
      rw [← Nat.pow_add, ← Nat.add_mul, Nat.add_sub_of_le hJ_le_ds]
    have h3_le : 3 ^ (Jsz * q) ≤ 3 ^ (d * s * q) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right q hJ_le_ds)
    have hs_ge1 : 1 ≤ s ^ (s * q) := Nat.one_le_pow _ s hs
    let F := s ^ (s * q) * Jsz ^ (Jsz * q) * n ^ (d * s * q)
    have hF_pos : 0 < F :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hs) (Nat.pow_pos hJ_pos)) (Nat.pow_pos hn_pos)
    have hc1 : (2 ^ s * Nat.choose m s * s ^ s) ^ q ≤ (6 * m) ^ (s * q) := by
      have hbase := Nat.mul_le_mul_left (2 ^ s) (choose_mul_self_pow_le m s)
      have hmul : 2 ^ s * Nat.choose m s * s ^ s ≤ (6 * m) ^ s := by
        calc 2 ^ s * Nat.choose m s * s ^ s = 2 ^ s * (Nat.choose m s * s ^ s) := by ring
          _ ≤ 2 ^ s * (3 * m) ^ s := hbase
          _ = (6 * m) ^ s := by rw [← Nat.mul_pow]; ring_nf
      calc (2 ^ s * Nat.choose m s * s ^ s) ^ q ≤ ((6 * m) ^ s) ^ q :=
            Nat.pow_le_pow_left hmul q
        _ = (6 * m) ^ (s * q) := (Nat.pow_mul (6 * m) s q).symm
    have hc2 : (Nat.choose n Jsz * Jsz ^ Jsz) ^ q ≤ (3 * n) ^ (Jsz * q) := by
      calc (Nat.choose n Jsz * Jsz ^ Jsz) ^ q ≤ ((3 * n) ^ Jsz) ^ q :=
            Nat.pow_le_pow_left (choose_mul_self_pow_le n Jsz) q
        _ = (3 * n) ^ (Jsz * q) := (Nat.pow_mul (3 * n) Jsz q).symm
    have hc3 : (Nat.choose Jsz d * n ^ d) ^ (s * q) ≤ Jsz ^ (d * s * q) * (Nat.choose n d) ^ (s * q) := by
      have hbase := choose_mul_pow_le_choose hJ_le_n d
      have hp := Nat.pow_le_pow_left hbase (s * q)
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hp
      rw [Nat.mul_pow, ← Nat.pow_mul]
      simpa only [Nat.mul_assoc] using hp
    have hpow_tot : (2 ^ s * Nat.choose m s * Nat.choose n Jsz * (Nat.choose Jsz d) ^ s) ^ q * F ≤
        ((Nat.choose n d) ^ s) ^ q * F := by
      have hL_eq : (2 ^ s * Nat.choose m s * Nat.choose n Jsz * (Nat.choose Jsz d) ^ s) ^ q * F =
          (2 ^ s * Nat.choose m s * s ^ s) ^ q * (Nat.choose n Jsz * Jsz ^ Jsz) ^ q *
            (Nat.choose Jsz d * n ^ d) ^ (s * q) := by
        dsimp only [F]
        rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
        simp only [← Nat.pow_mul]
        ring_nf
      have hmid_le : (6 * m) ^ (s * q) * (3 * n) ^ (Jsz * q) * Jsz ^ (d * s * q) ≤
          F := by
        have h3n : (3 * n) ^ (Jsz * q) = 3 ^ (Jsz * q) * n ^ (Jsz * q) := Nat.mul_pow 3 n (Jsz * q)
        dsimp only [F]
        rw [h3n, hsplit_n, hsplit_J]
        have hmul1 : (6 * m) ^ (s * q) * (3 ^ (Jsz * q) * n ^ (Jsz * q)) *
              (Jsz ^ (Jsz * q) * Jsz ^ ((d * s - Jsz) * q)) =
            ((6 * m) ^ (s * q) * 3 ^ (Jsz * q) * Jsz ^ ((d * s - Jsz) * q)) *
              (Jsz ^ (Jsz * q) * n ^ (Jsz * q)) := by ring
        rw [hmul1]
        have h2 : (6 * m) ^ (s * q) * 3 ^ (Jsz * q) * Jsz ^ ((d * s - Jsz) * q) ≤
            (6 * m) ^ (s * q) * 3 ^ (d * s * q) * Jsz ^ ((d * s - Jsz) * q) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3_le)
        have h3 := Nat.mul_le_mul_right (Jsz ^ (Jsz * q) * n ^ (Jsz * q)) (le_trans h2 hcore)
        have h4 : n ^ ((d * s - Jsz) * q) * (Jsz ^ (Jsz * q) * n ^ (Jsz * q)) =
            1 * Jsz ^ (Jsz * q) * (n ^ (Jsz * q) * n ^ ((d * s - Jsz) * q)) := by ring
        rw [h4] at h3
        exact le_trans h3 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs_ge1))
      calc (2 ^ s * Nat.choose m s * Nat.choose n Jsz * (Nat.choose Jsz d) ^ s) ^ q * F
          = (2 ^ s * Nat.choose m s * s ^ s) ^ q * (Nat.choose n Jsz * Jsz ^ Jsz) ^ q *
              (Nat.choose Jsz d * n ^ d) ^ (s * q) := hL_eq
        _ ≤ (6 * m) ^ (s * q) * (3 * n) ^ (Jsz * q) *
              (Jsz ^ (d * s * q) * (Nat.choose n d) ^ (s * q)) :=
              Nat.mul_le_mul (Nat.mul_le_mul hc1 hc2) hc3
        _ = ((6 * m) ^ (s * q) * (3 * n) ^ (Jsz * q) * Jsz ^ (d * s * q)) *
              (Nat.choose n d) ^ (s * q) := by ring
        _ ≤ F * (Nat.choose n d) ^ (s * q) := Nat.mul_le_mul_right _ hmid_le
        _ = ((Nat.choose n d) ^ s) ^ q * F := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hq_le := Nat.le_of_mul_le_mul_right hpow_tot hF_pos
    exact (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hq)).mp hq_le

/-- **Pure-`Nat` Expander Existence (`Lemma 9`, `[P2-SOK22-LEM9-XI]`):**
under `(12 * m)^q * 3^{q * d} ≤ χ^{p * d}` with `r * d * χ ≤ n` and `2 * p < q`, there exists a
`d`-regular bipartite generator graph `G : BipartiteGenGraph m n d` achieving vertex expansion
`(1 - p/q) * d` and boundary expansion `(1 - 2p/q) * d` up to size `r`. -/
theorem exists_vertex_and_boundary_expander_nat {m n d r p q χ : Nat}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hr : 1 ≤ r) (hχ : 1 ≤ χ) (hq : 1 ≤ q) (hpq : 2 * p < q)
    (hrn : r * d * χ ≤ n) (hcond : (12 * m) ^ q * 3 ^ (q * d) ≤ χ ^ (p * d)) :
    ∃ G : BipartiteGenGraph m n d,
      (∀ I : Finset (Fin m), I.card ≤ r →
        ((1 - (p : ℚ) / q) * d : ℚ) * (I.card : ℚ) ≤ ((nbrSet G I).card : ℚ)) ∧
      IsSubBoundaryExpander G ∅ ∅ r ((1 - 2 * ((p : ℚ) / q)) * d) := by
  let U := subsetsOfLen d (List.finRange n)
  let allG := allTuples U m
  have hdn : d ≤ n := by
    have h1 : 1 * d * 1 ≤ r * d * χ := Nat.mul_le_mul (Nat.mul_le_mul hr (le_refl d)) hχ
    omega
  have hU_len : U.length = Nat.choose n d := by
    dsimp only [U]; rw [subsetsOfLen_length, List.length_finRange]
  have hU_pos : 0 < U.length := by rw [hU_len]; exact Nat.choose_pos hdn
  have hall_len : allG.length = (Nat.choose n d) ^ m := by
    dsimp only [allG]; rw [allTuples_length, hU_len]
  have hbad_lt : (allG.filter (isBadGenRows m n d r p q)).length < allG.length := by
    let levelPred : Nat → List (List (Fin n)) → Bool := fun s0 rows =>
      let s := s0 + 1
      let jsz := ((q - p) * d * s - 1) / q
      (subsetsOfLen s (List.finRange m)).any fun I =>
        (subsetsOfLen jsz (List.finRange n)).any fun J =>
          I.all fun i => match rows[i.val]? with
            | some row => row.all fun v => memBool v J
            | none => false
    have h1 : (allG.filter (isBadGenRows m n d r p q)).length ≤
        ((List.range r).map fun s0 => (allG.filter (levelPred s0)).length).sum :=
      filter_any_len_le allG (List.range r) levelPred
    have hlevel : ∀ s0 ∈ List.range r,
        2 ^ (s0 + 1) * (allG.filter (levelPred s0)).length ≤ allG.length := by
      intro s0 hs0
      have hs0_lt : s0 < r := List.mem_range.mp hs0
      let s := s0 + 1
      let jsz := ((q - p) * d * s - 1) / q
      have hsr : s ≤ r := hs0_lt
      have hs_pos : 1 ≤ s := Nat.succ_pos s0
      by_cases hsm : s ≤ m
      · have hsub1 := filter_any_len_le allG (subsetsOfLen s (List.finRange m))
          (fun I rows => (subsetsOfLen jsz (List.finRange n)).any fun J =>
            I.all fun i => match rows[i.val]? with
              | some row => row.all fun v => memBool v J
              | none => false)
        have hperI : ∀ I ∈ subsetsOfLen s (List.finRange m),
            (allG.filter (fun rows =>
              (subsetsOfLen jsz (List.finRange n)).any fun J =>
                I.all fun i => match rows[i.val]? with
                  | some row => row.all fun v => memBool v J
                  | none => false)).length ≤
            Nat.choose n jsz * ((Nat.choose jsz d) ^ s * (Nat.choose n d) ^ (m - s)) := by
          intro I hI
          obtain ⟨hI_len, hI_sub⟩ := (mem_subsetsOfLen_iff s (List.finRange m) I).mp hI
          have hI_nd : I.Nodup := (List.nodup_finRange m).sublist hI_sub
          have hsub2 := filter_any_len_le allG (subsetsOfLen jsz (List.finRange n))
            (fun J rows => I.all fun i => match rows[i.val]? with
              | some row => row.all fun v => memBool v J
              | none => false)
          have hperJ : ∀ J ∈ subsetsOfLen jsz (List.finRange n),
              (allG.filter (fun rows => I.all fun i => match rows[i.val]? with
                | some row => row.all fun v => memBool v J
                | none => false)).length ≤
              (Nat.choose jsz d) ^ s * (Nat.choose n d) ^ (m - s) := by
            intro J hJ
            obtain ⟨hJ_len, hJ_sub⟩ := (mem_subsetsOfLen_iff jsz (List.finRange n) J).mp hJ
            let pJ : List (Fin n) → Bool := fun row => row.all fun v => memBool v J
            have hfeq : allG.filter (fun rows => I.all fun i => match rows[i.val]? with
                  | some row => pJ row | none => false) =
                allG.filter (PNP.ABSRWGenerator.allPosOk pJ m (fun idx => memBool idx (I.map Fin.val))) := by
              refine List.filter_congr fun rows hrows => ?_
              have hrl := ((mem_allTuples_iff U m rows).mp hrows).1
              rw [allPosOk_eq_all_I_s2 pJ I rows hrl]
              congr 1
              funext i
              cases rows[i.val]? <;> rfl
            rw [hfeq]
            have hcnt := count_tuples_restricted U pJ m (fun idx => memBool idx (I.map Fin.val))
            rw [countMask_fin_nodup_s2 I hI_nd, hI_len, hU_len] at hcnt
            rw [hcnt]
            have hfp := filter_subsets_in_J_le n d J hJ_sub
            rw [hJ_len] at hfp
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hfp s)
          have hsumJ := sum_const_le_s2 (subsetsOfLen jsz (List.finRange n)) _ _ hperJ
          rw [subsetsOfLen_length, List.length_finRange] at hsumJ
          exact Nat.le_trans hsub2 hsumJ
        have hsumI := sum_const_le_s2 (subsetsOfLen s (List.finRange m)) _ _ hperI
        rw [subsetsOfLen_length, List.length_finRange] at hsumI
        have hlev_le : (allG.filter (levelPred s0)).length ≤
            Nat.choose m s *
              (Nat.choose n jsz * ((Nat.choose jsz d) ^ s * (Nat.choose n d) ^ (m - s))) :=
          Nat.le_trans hsub1 hsumI
        have hstep := nat_counting_step_bound hm hd hs_pos hsr hχ hq hpq hrn rfl hcond
        have hpow_split : (Nat.choose n d) ^ s * (Nat.choose n d) ^ (m - s) =
            (Nat.choose n d) ^ m := by
          rw [← Nat.pow_add, Nat.add_sub_of_le hsm]
        rw [hall_len, ← hpow_split]
        calc 2 ^ s * (allG.filter (levelPred s0)).length
            ≤ 2 ^ s * (Nat.choose m s *
                (Nat.choose n jsz * ((Nat.choose jsz d) ^ s * (Nat.choose n d) ^ (m - s)))) :=
                Nat.mul_le_mul_left _ hlev_le
          _ = (2 ^ s * Nat.choose m s * Nat.choose n jsz * (Nat.choose jsz d) ^ s) *
                (Nat.choose n d) ^ (m - s) := by ring
          _ ≤ (Nat.choose n d) ^ s * (Nat.choose n d) ^ (m - s) :=
                Nat.mul_le_mul_right _ hstep
      · have hm_lt : m < s := Nat.lt_of_not_ge hsm
        have hz : Nat.choose m s = 0 := Nat.choose_eq_zero_of_lt hm_lt
        have hsub_empty : subsetsOfLen s (List.finRange m) = [] := by
          rw [← List.length_eq_zero_iff, subsetsOfLen_length, List.length_finRange, hz]
        have hpred0 : (allG.filter (levelPred s0)).length = 0 := by
          have : levelPred s0 = fun _ => false := by
            funext rows
            simp only [levelPred, s, hsub_empty, List.any_nil]
          rw [this]
          have hnil : ∀ (l : List (List (List (Fin n)))), (l.filter (fun _ => false)).length = 0 := by
            intro l; induction l with | nil => rfl | cons _ _ ihl => exact ihl
          exact hnil allG
        rw [hpred0, Nat.mul_zero]
        exact Nat.zero_le _
    have hmul_sum : 2 ^ r * (allG.filter (isBadGenRows m n d r p q)).length < 2 ^ r * allG.length := by
      have h2 := Nat.mul_le_mul_left (2 ^ r) h1
      have hsum_mul_left : ∀ (l : List Nat) (c : Nat) (f : Nat → Nat),
          c * (l.map f).sum = (l.map fun x => c * f x).sum := by
        intro l c f
        induction l with
        | nil => simp
        | cons x xs ih => simp [ih, Nat.mul_add]
      have hsum_map_le : ∀ (l : List Nat) (f g : Nat → Nat),
          (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
        intro l f g hfg
        induction l with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (hfg x List.mem_cons_self)
              (ih fun y hy => hfg y (List.mem_cons_of_mem x hy))
      have hsum_mul_right : ∀ (l : List Nat) (c : Nat) (f : Nat → Nat),
          (l.map fun x => f x * c).sum = (l.map f).sum * c := by
        intro l c f
        induction l with
        | nil => simp
        | cons x xs ih => simp [ih, Nat.add_mul]
      rw [hsum_mul_left] at h2
      have hterm : ∀ s0 ∈ List.range r,
          2 ^ r * (allG.filter (levelPred s0)).length ≤ 2 ^ (r - (s0 + 1)) * allG.length := by
        intro s0 hs0
        have hs0_lt : s0 < r := List.mem_range.mp hs0
        have hpow : 2 ^ r = 2 ^ (r - (s0 + 1)) * 2 ^ (s0 + 1) := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.succ_le_of_lt hs0_lt)]
        rw [hpow, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (hlevel s0 hs0)
      have h3 := hsum_map_le (List.range r) _ (fun s0 => 2 ^ (r - (s0 + 1)) * allG.length) hterm
      rw [hsum_mul_right] at h3
      have h4 := Nat.le_trans h2 h3
      have hall_pos : 0 < allG.length := by rw [hall_len]; exact Nat.pow_pos (Nat.choose_pos hdn)
      have hgeom : ((List.range r).map fun s0 => 2 ^ (r - (s0 + 1))).sum < 2 ^ r := by
        clear * -
        induction r with
        | zero => simp
        | succ r ih =>
            rw [list_range_succ_cons_s2, List.map_cons, List.sum_cons, List.map_map,
              Nat.add_sub_cancel]
            have hmap : (List.range r).map ((fun s0 => 2 ^ (r + 1 - (s0 + 1))) ∘ (· + 1)) =
                (List.range r).map (fun s0 => 2 ^ (r - (s0 + 1))) := by
              refine List.map_congr_left fun s0 _ => ?_
              simp only [Function.comp]
              congr 1; omega
            rw [hmap, Nat.pow_succ 2 r]
            omega
      exact Nat.lt_of_le_of_lt h4 (Nat.mul_lt_mul_of_pos_right hgeom hall_pos)
    exact Nat.lt_of_mul_lt_mul_left hmul_sum
  have hex : ∃ rows ∈ allG, isBadGenRows m n d r p q rows = false := by
    by_contra hnone
    have hall_true : ∀ rows ∈ allG, isBadGenRows m n d r p q rows = true := fun rows hr => by
      cases hb : isBadGenRows m n d r p q rows with
      | true => rfl
      | false => exact False.elim (hnone ⟨rows, hr, hb⟩)
    have hfeq : allG.filter (isBadGenRows m n d r p q) = allG :=
      List.filter_eq_self.mpr hall_true
    rw [hfeq] at hbad_lt
    exact Nat.lt_irrefl _ hbad_lt
  obtain ⟨rows, hrows_mem, hgood⟩ := hex
  obtain ⟨hlen_rows, hrows_U⟩ := (mem_allTuples_iff U m rows).mp hrows_mem
  have hrows_sub : ∀ row ∈ rows, row.length = d ∧ row.Sublist (List.finRange n) := fun row hr =>
    (mem_subsetsOfLen_iff d (List.finRange n) row).mp (hrows_U row hr)
  let G : BipartiteGenGraph m n d := genGraphFromRows m n d rows hlen_rows hrows_sub
  have hv : ∀ I : Finset (Fin m), I.card ≤ r →
      ((1 - (p : ℚ) / q) * d : ℚ) * (I.card : ℚ) ≤ ((nbrSet G I).card : ℚ) := by
    intro I hIr
    by_cases hI0 : I.card = 0
    · rw [hI0]; simp
    · have hI_pos : 1 ≤ I.card := Nat.pos_of_ne_zero hI0
      let s := I.card
      let jsz := ((q - p) * d * s - 1) / q
      have hjsz_le_ds : jsz ≤ d * s := by
        dsimp only [jsz]
        refine Nat.div_le_of_le_mul ?_
        have hqp : q - p ≤ q := Nat.sub_le q p
        have hmul : (q - p) * d * s ≤ q * (d * s) := by
          calc (q - p) * d * s = (q - p) * (d * s) := by ring
            _ ≤ q * (d * s) := Nat.mul_le_mul_right _ hqp
        omega
      have hjsz_le_n : jsz ≤ n := by
        calc jsz ≤ d * s := hjsz_le_ds
          _ ≤ s * d * χ := by
              calc d * s = s * d * 1 := by ring
                _ ≤ s * d * χ := Nat.mul_le_mul_left _ hχ
          _ ≤ r * d * χ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hIr)
          _ ≤ n := hrn
      by_contra hlt
      have hnat_lt : (nbrSet G I).card * q < (q - p) * d * s := by
        have hq_pos : (0 : ℚ) < q := by exact_mod_cast hq
        have hq1 : ((1 - (p : ℚ) / q) * d * (s : ℚ) : ℚ) =
            (((q : ℚ) - p) * d * s) / q := by field_simp
        rw [hq1] at hlt
        have hlt_rat : ((nbrSet G I).card : ℚ) < ((q : ℚ) - p) * d * s / q := lt_of_not_ge hlt
        have hlt2 : ((nbrSet G I).card : ℚ) * q < ((q : ℚ) - p) * d * s :=
          (lt_div_iff₀ hq_pos).mp hlt_rat
        have hlt3 : (((nbrSet G I).card * q : Nat) : ℚ) < (((q - p) * d * s : Nat) : ℚ) := by
          have hp_le_q : p ≤ q := by omega
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp_le_q]
          exact hlt2
        exact Nat.cast_lt.mp hlt3
      have hnb_le_jsz : (nbrSet G I).card ≤ jsz := by
        dsimp only [jsz]
        exact Nat.le_div_iff_mul_le hq |>.mpr (by omega)
      let Ic := (List.finRange m).filter (fun i => decide (i ∈ I))
      have hIc_mem : ∀ i : Fin m, i ∈ Ic ↔ i ∈ I := fun i => by simp [Ic]
      have hIc_nd : Ic.Nodup := (List.nodup_finRange m).filter _
      have hIc_len : Ic.length = s := by
        have h1 : Ic.length ≤ I.card := by
          rw [← List.toFinset_card_of_nodup hIc_nd]
          exact Finset.card_le_card fun i hi => (hIc_mem i).mp (List.mem_toFinset.mp hi)
        have h2 : I.card ≤ Ic.length := by
          rw [← List.toFinset_card_of_nodup hIc_nd]
          exact Finset.card_le_card fun i hi => List.mem_toFinset.mpr ((hIc_mem i).mpr hi)
        exact Nat.le_antisymm h1 h2
      have hIc_in : Ic ∈ subsetsOfLen s (List.finRange m) :=
        (mem_subsetsOfLen_iff s (List.finRange m) Ic).mpr ⟨hIc_len, List.filter_sublist⟩
      let nbList := (List.finRange n).filter (fun v => decide (v ∈ nbrSet G I))
      have hnbList_mem : ∀ v : Fin n, v ∈ nbList ↔ v ∈ nbrSet G I := fun v => by simp [nbList]
      have hnbList_nd : nbList.Nodup := (List.nodup_finRange n).filter _
      have hnbList_len : nbList.length = (nbrSet G I).card := by
        rw [← List.toFinset_card_of_nodup hnbList_nd]
        congr 1; ext v; simp [nbList]
      let comp := (List.finRange n).filter (fun v => decide (v ∉ nbrSet G I))
      have hcomp_nd : comp.Nodup := (List.nodup_finRange n).filter _
      have hcomp_len : comp.length = n - nbList.length := by
        have htot : ∀ (l : List (Fin n)) (p : Fin n → Bool),
            (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
          intro l p
          induction l with
          | nil => rfl
          | cons x xs ih =>
              rw [List.filter_cons, List.filter_cons]
              cases p x <;> simp <;> omega
        have hfn : (fun v : Fin n => decide (v ∉ nbrSet G I)) =
            (fun v : Fin n => !decide (v ∈ nbrSet G I)) :=
          funext fun v => by by_cases hv : v ∈ nbrSet G I <;> simp [hv]
        have hcomp_eq : comp = (List.finRange n).filter (fun v => !decide (v ∈ nbrSet G I)) := by
          dsimp only [comp]; rw [hfn]
        have ht := htot (List.finRange n) (fun v => decide (v ∈ nbrSet G I))
        rw [List.length_finRange] at ht
        rw [hcomp_eq]
        change ((List.finRange n).filter (fun v => !decide (v ∈ nbrSet G I))).length = n - nbList.length
        dsimp only [nbList] at ht ⊢
        omega
      let extra := comp.take (jsz - nbList.length)
      have hextra_len : extra.length = jsz - nbList.length := by
        dsimp only [extra]; rw [List.length_take, hcomp_len]; omega
      have hraw_nd : (nbList ++ extra).Nodup := by
        refine List.nodup_append.mpr ⟨hnbList_nd, hcomp_nd.sublist (List.take_sublist _ _),
          fun a ha b hb hab => ?_⟩
        subst hab
        have hbc := (List.take_sublist _ _).subset hb
        have hna : a ∉ nbrSet G I := of_decide_eq_true (List.mem_filter.mp hbc).2
        exact hna ((hnbList_mem a).mp ha)
      let J := (List.finRange n).filter (fun v => memBool v (nbList ++ extra))
      have hJ_mem : ∀ v : Fin n, v ∈ J ↔ v ∈ nbList ++ extra := fun v => by
        simp [J, memBool_iff_mem]
      have hJ_nd : J.Nodup := (List.nodup_finRange n).filter _
      have hJ_len : J.length = jsz := by
        have heq : J.length = (nbList ++ extra).length := by
          rw [← List.toFinset_card_of_nodup hJ_nd, ← List.toFinset_card_of_nodup hraw_nd]
          congr 1; ext v; simp [J, memBool_iff_mem]
        rw [heq, List.length_append, hextra_len]; omega
      have hJ_in : J ∈ subsetsOfLen jsz (List.finRange n) :=
        (mem_subsetsOfLen_iff jsz (List.finRange n) J).mpr ⟨hJ_len, List.filter_sublist⟩
      have hbad_true : isBadGenRows m n d r p q rows = true := by
        dsimp only [isBadGenRows]
        rw [List.any_eq_true]
        refine ⟨s - 1, List.mem_range.mpr (by omega), ?_⟩
        have hs_eq : s - 1 + 1 = s := by omega
        simp only [hs_eq]
        rw [List.any_eq_true]
        refine ⟨Ic, hIc_in, ?_⟩
        rw [List.any_eq_true]
        refine ⟨J, hJ_in, ?_⟩
        rw [List.all_eq_true]
        intro i hi
        have hiI : i ∈ I := (hIc_mem i).mp hi
        have hilt : i.val < rows.length := hlen_rows ▸ i.isLt
        rw [List.getElem?_eq_getElem hilt]
        rw [List.all_eq_true]
        intro v hv
        have hv_nbr : v ∈ nbrSet G I :=
          (mem_nbrSet G I v).mpr ⟨i, hiI, (mem_rowNbr_genGraphFromRows i v).mpr hv⟩
        exact memBool_iff_mem.mpr ((hJ_mem v).mpr (List.mem_append_left extra ((hnbList_mem v).mpr hv_nbr)))
      rw [hgood] at hbad_true
      cases hbad_true
  exact ⟨G, hv, subBoundaryExpander_of_vertex_expansion G ((p : ℚ) / q) hv⟩

/-- **Logarithmic Bridge for `Lemma 9` (`exists_expander_of_log_ineq`, `[P2-SOK22-LEM9-XI]`):**
translates `q * log (12 * m * 3^d) ≤ p * d * log χ` into the pure-`Nat` condition of
`exists_vertex_and_boundary_expander_nat`, supporting `ξ = p/q` large enough for `ξ ln χ ≥ 2`. -/
theorem exists_expander_of_log_ineq {m n d r p q χ : Nat}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hr : 1 ≤ r) (hχ : 1 ≤ χ) (hq : 1 ≤ q) (hpq : 2 * p < q)
    (hrn : r * d * χ ≤ n)
    (hlog : (q : ℝ) * Real.log ((12 * m : ℝ) * (3 : ℝ) ^ d) ≤
      (p : ℝ) * (d : ℝ) * Real.log (χ : ℝ)) :
    ∃ G : BipartiteGenGraph m n d,
      (∀ I : Finset (Fin m), I.card ≤ r →
        ((1 - (p : ℚ) / q) * d : ℚ) * (I.card : ℚ) ≤ ((nbrSet G I).card : ℚ)) ∧
      IsSubBoundaryExpander G ∅ ∅ r ((1 - 2 * ((p : ℚ) / q)) * d) := by
  have hm_pos : (0 : ℝ) < (12 * m : ℝ) := by positivity
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
  have hbase_pos : (0 : ℝ) < (12 * m : ℝ) * (3 : ℝ) ^ d := mul_pos hm_pos h3_pos
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  have hlog_pow : Real.log (((12 * m : ℝ) * (3 : ℝ) ^ d) ^ q) ≤ Real.log ((χ : ℝ) ^ (p * d)) := by
    rw [Real.log_pow, Real.log_pow, Nat.cast_mul]
    simpa [mul_assoc] using hlog
  have hexp_le : (((12 * m : ℝ) * (3 : ℝ) ^ d) ^ q) ≤ (χ : ℝ) ^ (p * d) :=
    (Real.log_le_log_iff (pow_pos hbase_pos q) (pow_pos hχ_pos (p * d))).mp hlog_pow
  have hnat_cond : (12 * m) ^ q * 3 ^ (q * d) ≤ χ ^ (p * d) := by
    have hreal : (((12 * m) ^ q * 3 ^ (q * d) : Nat) : ℝ) ≤ ((χ ^ (p * d) : Nat) : ℝ) := by
      push_cast
      rw [mul_pow, ← pow_mul, mul_comm d q] at hexp_le
      exact hexp_le
    exact Nat.cast_le.mp hreal
  exact exists_vertex_and_boundary_expander_nat hm hd hr hχ hq hpq hrn hnat_cond

/-! ## Section 3: Peeling (`Proposition 5`), Bad-Set Bounding (`Lemma 27`), & Erasure (`Lemma 28`) -/

/-- **`Proposition 5` (`exists_peeling_order`):**
For any induced `(r, Δ, c)`-boundary expander `G \ (S_L ∪ S_R)` (`0 ≤ c`) and any finite row set
`I` disjoint from `S_L` of size `≤ r`, there is a list ordering `ord` of `I` in which each prefix
gives at least `c` unique neighbors in `G \ S_R` for its last vertex. -/
theorem exists_peeling_order {m n d r : Nat} (G : BipartiteGenGraph m n d)
    (S_L : Finset (Fin m)) (S_R : Finset (Fin n)) {c : ℚ}
    (hexp : IsSubBoundaryExpander G S_L S_R r c)
    (I : Finset (Fin m)) (hdisj : Disjoint I S_L) (hI : I.card ≤ r) :
    ∃ ord : List (Fin m), ord.Nodup ∧ (∀ i, i ∈ ord ↔ i ∈ I) ∧
      ∀ k : Nat, (hk : k < ord.length) →
        c ≤ ((rowBdry G ((ord.take (k + 1)).toFinset) (ord[k]'hk) \ S_R).card : ℚ) := by
  induction hcard : I.card generalizing I with
  | zero =>
      refine ⟨[], List.nodup_nil, fun i => ?_, fun k hk => by cases hk⟩
      rw [Finset.card_eq_zero.mp hcard]
      simp
  | succ k ih =>
      have hne : I.Nonempty := Finset.card_pos.mp (by omega)
      have hsum : c * (I.card : ℚ) ≤ ∑ i ∈ I, ((rowBdry G I i \ S_R).card : ℚ) := by
        have h1 := hexp I hdisj hI
        have h2 := card_remBdry_eq_sum G S_R I
        have hq : ((remBdry G S_R I).card : ℚ) = ∑ i ∈ I, ((rowBdry G I i \ S_R).card : ℚ) := by
          exact_mod_cast h2
        linarith
      have hpick : ∃ i₀ ∈ I, c ≤ ((rowBdry G I i₀ \ S_R).card : ℚ) := by
        by_contra hall
        push Not at hall
        have hlt : ∑ i ∈ I, ((rowBdry G I i \ S_R).card : ℚ) < ∑ _i ∈ I, c :=
          Finset.sum_lt_sum_of_nonempty hne hall
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hlt
        linarith
      obtain ⟨i₀, hi₀, hc_i₀⟩ := hpick
      have hI'_card : (I.erase i₀).card = k := by
        rw [Finset.card_erase_of_mem hi₀, hcard]; omega
      obtain ⟨ord', hnd', hmem', hpref'⟩ := ih (I.erase i₀)
        (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj)
        (le_trans (Finset.card_erase_le) hI) hI'_card
      let ordNew := ord' ++ [i₀]
      refine ⟨ordNew, ?_, fun i => ?_, fun t ht => ?_⟩
      · refine List.nodup_append.mpr ⟨hnd', List.nodup_singleton _, fun a ha b hb hab => ?_⟩
        rw [List.mem_singleton] at hb
        subst hb
        exact (Finset.mem_erase.mp ((hmem' a).mp ha)).1 hab
      · dsimp only [ordNew]
        rw [List.mem_append, List.mem_singleton, hmem', Finset.mem_erase]
        constructor
        · rintro (⟨_, hiI⟩ | rfl) <;> assumption
        · intro hiI
          by_cases h : i = i₀
          · exact Or.inr h
          · exact Or.inl ⟨h, hiI⟩
      · have hlen_eq : ordNew.length = ord'.length + 1 := by simp [ordNew]
        have ht_bound : t < ord'.length + 1 := hlen_eq ▸ ht
        by_cases ht_last : t = ord'.length
        · subst ht_last
          have htake : ordNew.take (ord'.length + 1) = ordNew := by simp [ordNew]
          have htoFin : ordNew.toFinset = I := by
            ext x
            dsimp only [ordNew]
            rw [List.mem_toFinset, List.mem_append, List.mem_singleton, hmem', Finset.mem_erase]
            constructor
            · rintro (⟨_, hxI⟩ | rfl) <;> assumption
            · intro hxI
              by_cases h : x = i₀
              · exact Or.inr h
              · exact Or.inl ⟨h, hxI⟩
          have hget : ordNew[ord'.length]'ht = i₀ := by simp [ordNew]
          rw [htake, htoFin, hget]
          exact hc_i₀
        · have ht_lt : t < ord'.length := by omega
          have htake : ordNew.take (t + 1) = ord'.take (t + 1) := by
            dsimp only [ordNew]; exact List.take_append_of_le_length (by omega)
          have hget : ordNew[t]'ht = ord'[t]'ht_lt := by
            dsimp only [ordNew]; exact List.getElem_append_left ht_lt
          rw [htake, hget]
          exact hpref' t ht_lt

/-- **Bounded-Degree Peeling Repair (`satisfy_outside_of_subExpander`):**
in any `(r, d, (1 - 3ε) d)`-boundary expander `G \ (S_L ∪ S_R)` with `(1/4, ⌊3ε d⌋)`-balanced
predicates, any seed `x` can be updated outside `S_R` (inside `N(I') \ S_R`) to satisfy all rows
of `I'` (`Disjoint I' S_L`, `I'.card ≤ r`). -/
theorem satisfy_outside_of_subExpander {m n d r : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (S_L : Finset (Fin m)) (S_R : Finset (Fin n)) (ε : ℚ) (_hε : 0 < ε)
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    (hexp : IsSubBoundaryExpander G S_L S_R r ((1 - 3 * ε) * d))
    (I' : Finset (Fin m)) (hdisj : Disjoint I' S_L) (hI' : I'.card ≤ r)
    (x : Assignment n) :
    ∃ x' : Assignment n,
      (∀ v, x' v ≠ x v → v ∈ nbrSet G I' ∧ v ∉ S_R) ∧
      ∀ i ∈ I', nwRowEval G f x' i = b i := by
  let k := Nat.floor (3 * ε * d) + 1
  have himm : ∀ i : Fin m, IsKImmunePred (f i) k := fun i =>
    (hbal i).toKImmunePred (by norm_num)
  have hrob : ∀ I ⊆ I', I.Nonempty → ∃ i ∈ I, d < (rowBdry G I i \ S_R).card + k := by
    intro I hsub hne
    have hexpI := hexp I (Finset.disjoint_of_subset_left hsub hdisj)
      (le_trans (Finset.card_le_card hsub) hI')
    have hsum : (1 - 3 * ε) * d * (I.card : ℚ) ≤
        ∑ i ∈ I, ((rowBdry G I i \ S_R).card : ℚ) := by
      have h2 := card_remBdry_eq_sum G S_R I
      have hq : ((remBdry G S_R I).card : ℚ) = ∑ i ∈ I, ((rowBdry G I i \ S_R).card : ℚ) := by
        exact_mod_cast h2
      linarith
    have hpick : ∃ i ∈ I, (1 - 3 * ε) * d ≤ ((rowBdry G I i \ S_R).card : ℚ) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ i ∈ I, ((rowBdry G I i \ S_R).card : ℚ) < ∑ _i ∈ I, (1 - 3 * ε) * d :=
        Finset.sum_lt_sum_of_nonempty hne hall
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hlt
      linarith
    obtain ⟨i, hi, hci⟩ := hpick
    refine ⟨i, hi, ?_⟩
    have hfl : (3 * ε * d : ℚ) < ((Nat.floor (3 * ε * d) : ℚ) + 1) :=
      Nat.lt_floor_add_one (3 * ε * d)
    have hlt_q : (d : ℚ) < ((rowBdry G I i \ S_R).card : ℚ) + (k : ℚ) := by
      have hk_q : (k : ℚ) = (Nat.floor (3 * ε * d) : ℚ) + 1 := by
        dsimp only [k]; push_cast; rfl
      rw [hk_q]
      linarith
    exact_mod_cast hlt_q
  obtain ⟨x', hx'd, hx's⟩ := peel_sat G f b himm S_R I' hrob x
  exact ⟨x', hx'd, fun i hi => hx's i hi⟩

/-- **`Lemma 27` (`small_bad_bdry_card_le`):**
In an `(r, d, c)`-boundary expander `G \ (S_L ∪ S_R)`, any `X` (`Disjoint X S_L`, `|X| ≤ r`)
satisfying `|bdry G X \ (S_R ∪ J)| ≤ ν |X|` with `ν < c` obeys `(c - ν) * |X| ≤ |J|`. -/
theorem small_bad_bdry_card_le {m n d r : Nat} (G : BipartiteGenGraph m n d)
    (S_L : Finset (Fin m)) (S_R J : Finset (Fin n)) {c ν : ℚ}
    (hexp : IsSubBoundaryExpander G S_L S_R r c)
    (X : Finset (Fin m)) (hdisj : Disjoint X S_L) (hX : X.card ≤ r)
    (hbad : ((bdry G X \ (S_R ∪ J)).card : ℚ) ≤ ν * (X.card : ℚ)) :
    (c - ν) * (X.card : ℚ) ≤ (J.card : ℚ) := by
  have hexpX := hexp X hdisj hX
  have hsub : remBdry G S_R X ⊆ (bdry G X \ (S_R ∪ J)) ∪ J := by
    intro v hv
    obtain ⟨hvb, hvR⟩ := Finset.mem_sdiff.mp hv
    by_cases hvJ : v ∈ J
    · exact Finset.mem_union_right _ hvJ
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvb, fun h => by
        rcases Finset.mem_union.mp h with hr | hj
        · exact hvR hr
        · exact hvJ hj⟩)
  have hcard_le : (remBdry G S_R X).card ≤ (bdry G X \ (S_R ∪ J)).card + J.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcard_q : ((remBdry G S_R X).card : ℚ) ≤
      ((bdry G X \ (S_R ∪ J)).card : ℚ) + (J.card : ℚ) := by
    exact_mod_cast hcard_le
  linarith

/-- **`Lemma 28` (`erase_vertex_subExpander`):**
Deleting any output vertex `v ∉ S_L` together with its remaining neighbors from a
degree-at-most-`d` induced `(r, d, c)`-boundary expander (`1 ≤ r`) yields an
`(r - 1, d, c - (d - c) / 2)`-boundary expander. -/
theorem erase_vertex_subExpander {m n d r : Nat} (G : BipartiteGenGraph m n d)
    (S_L : Finset (Fin m)) (S_R : Finset (Fin n)) {c : ℚ}
    (hexp : IsSubBoundaryExpander G S_L S_R r c) (hr : 1 ≤ r)
    (v : Fin m) (hv : v ∉ S_L) :
    IsSubBoundaryExpander G (insert v S_L) (S_R ∪ rowNbr G v) (r - 1) (c - ((d : ℚ) - c) / 2) := by
  intro S hdisj hS_le
  by_cases hS0 : S.card = 0
  · rw [hS0]; simp
  · have hS_pos : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
    have hv_nin_S : v ∉ S := fun hmem =>
      Finset.disjoint_left.mp hdisj hmem (Finset.mem_insert_self v S_L)
    have hdisj_S_SL : Disjoint S S_L :=
      Finset.disjoint_of_subset_right (Finset.subset_insert v S_L) hdisj
    have hdisj_ins_SL : Disjoint (insert v S) S_L :=
      Finset.disjoint_insert_left.mpr ⟨hv, hdisj_S_SL⟩
    have hS_le_r : S.card ≤ r := le_trans hS_le (Nat.sub_le r 1)
    have hins_le_r : (insert v S).card ≤ r := by
      rw [Finset.card_insert_of_notMem hv_nin_S]; omega
    have h1 := hexp S hdisj_S_SL hS_le_r
    have h2 := hexp (insert v S) hdisj_ins_SL hins_le_r
    let R_v := remNbr G S_R v
    let H := remNbrSet G S_R S ∩ R_v
    have hsub1 : remBdry G S_R S ⊆ remBdry G (S_R ∪ rowNbr G v) S ∪ H := by
      intro u hu
      obtain ⟨hub, huR⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨i, hiS, hui, _⟩ := (mem_bdry G S u).mp hub
      by_cases hu_v : u ∈ rowNbr G v
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨(mem_nbrSet G S u).mpr ⟨i, hiS, hui⟩, huR⟩,
            Finset.mem_sdiff.mpr ⟨hu_v, huR⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hub, fun h => by
          rcases Finset.mem_union.mp h with hR | hrv
          · exact huR hR
          · exact hu_v hrv⟩)
    have hcard1 : (remBdry G S_R S).card ≤ (remBdry G (S_R ∪ rowNbr G v) S).card + H.card :=
      le_trans (Finset.card_le_card hsub1) (Finset.card_union_le _ _)
    have hsub2 : remBdry G S_R (insert v S) ⊆
        remBdry G (S_R ∪ rowNbr G v) S ∪ (R_v \ H) := by
      intro u hu
      obtain ⟨hub, huR⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨w, hw, huw, huniq⟩ := (mem_bdry G (insert v S) u).mp hub
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · have hu_nin_S : u ∉ nbrSet G S := by
          intro hmem
          obtain ⟨s, hsS, hus⟩ := (mem_nbrSet G S u).mp hmem
          have heq := huniq s (Finset.mem_insert_of_mem hsS) hus
          exact hv_nin_S (heq ▸ hsS)
        refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨huw, huR⟩, ?_⟩)
        intro huH
        have huN := (Finset.mem_sdiff.mp (Finset.mem_inter.mp huH).1).1
        exact hu_nin_S huN
      · have hu_nin_v : u ∉ rowNbr G v := fun huv =>
          hv_nin_S (huniq v (Finset.mem_insert_self v S) huv ▸ hwS)
        refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, fun h => by
          rcases Finset.mem_union.mp h with hR | hrv
          · exact huR hR
          · exact hu_nin_v hrv⟩)
        exact (mem_bdry G S u).mpr
          ⟨w, hwS, huw, fun w' hw' huw' => huniq w' (Finset.mem_insert_of_mem hw') huw'⟩
    have hcard_RH : (R_v \ H).card + H.card = R_v.card :=
      Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
    have hRv_le_d : R_v.card ≤ d := by
      calc R_v.card ≤ (rowNbr G v).card := Finset.card_le_card Finset.sdiff_subset
        _ = d := card_rowNbr G v
    have hcard2 : (remBdry G S_R (insert v S)).card + H.card ≤
        (remBdry G (S_R ∪ rowNbr G v) S).card + d := by
      have hu := le_trans (Finset.card_le_card hsub2) (Finset.card_union_le _ _)
      omega
    have hcard1_q : ((remBdry G S_R S).card : ℚ) ≤
        ((remBdry G (S_R ∪ rowNbr G v) S).card : ℚ) + (H.card : ℚ) := by exact_mod_cast hcard1
    have hcard2_q : ((remBdry G S_R (insert v S)).card : ℚ) + (H.card : ℚ) ≤
        ((remBdry G (S_R ∪ rowNbr G v) S).card : ℚ) + (d : ℚ) := by exact_mod_cast hcard2
    have hS_ins_q : ((insert v S).card : ℚ) = (S.card : ℚ) + 1 := by
      rw [Finset.card_insert_of_notMem hv_nin_S]; push_cast; rfl
    rw [hS_ins_q] at h2
    have havg : c * (S.card : ℚ) - ((d : ℚ) - c) / 2 ≤
        ((remBdry G (S_R ∪ rowNbr G v) S).card : ℚ) := by
      linarith
    have hS_ge1 : (1 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS_pos
    have hdc_nn : 0 ≤ ((d : ℚ) - c) / 2 := by
      have hc_le_d : c * (S.card : ℚ) ≤ (d : ℚ) * (S.card : ℚ) := by
        have hbdry_le_nbr : (remBdry G S_R S).card ≤ (nbrSet G S).card := by
          refine Finset.card_le_card fun u hu => ?_
          obtain ⟨i, hi, hui, _⟩ := (mem_bdry G S u).mp (Finset.mem_sdiff.mp hu).1
          exact (mem_nbrSet G S u).mpr ⟨i, hi, hui⟩
        have hnbr_le : (nbrSet G S).card ≤ d * S.card := by
          dsimp only [nbrSet]
          calc (S.biUnion (rowNbr G)).card ≤ ∑ i ∈ S, (rowNbr G i).card := Finset.card_biUnion_le
            _ = ∑ _i ∈ S, d := Finset.sum_congr rfl fun i _ => card_rowNbr G i
            _ = d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hbdry_q : ((remBdry G S_R S).card : ℚ) ≤ (d : ℚ) * (S.card : ℚ) := by
          exact_mod_cast le_trans hbdry_le_nbr hnbr_le
        linarith
      have hS_pos_q : (0 : ℚ) < (S.card : ℚ) := by positivity
      have hc_le_d' : c ≤ d := by nlinarith
      linarith
    have hmul : (((d : ℚ) - c) / 2) * 1 ≤ (((d : ℚ) - c) / 2) * (S.card : ℚ) :=
      mul_le_mul_of_nonneg_left hS_ge1 hdc_nn
    nlinarith

/-- Specialization of `Lemma 28` from `(1 - ε) * d` to `(1 - 3/2 * ε) * d`. -/
theorem erase_vertex_subExpander_eps {m n d r : Nat} (G : BipartiteGenGraph m n d)
    (S_L : Finset (Fin m)) (S_R : Finset (Fin n)) (ε : ℚ)
    (hexp : IsSubBoundaryExpander G S_L S_R r ((1 - ε) * d)) (hr : 1 ≤ r)
    (v : Fin m) (hv : v ∉ S_L) :
    IsSubBoundaryExpander G (insert v S_L) (S_R ∪ rowNbr G v) (r - 1) ((1 - 3 / 2 * ε) * d) := by
  have h := erase_vertex_subExpander G S_L S_R hexp hr v hv
  have heq : ((1 - ε) * (d : ℚ) - ((d : ℚ) - (1 - ε) * (d : ℚ)) / 2) = (1 - 3 / 2 * ε) * d := by
    ring
  rwa [heq] at h

/-- Specialization of `Lemma 28` in `Lemma 22` from `(1 - 2 * ε) * d` to `(1 - 3 * ε) * d`. -/
theorem erase_vertex_subExpander_two_eps {m n d r : Nat} (G : BipartiteGenGraph m n d)
    (S_L : Finset (Fin m)) (S_R : Finset (Fin n)) (ε : ℚ)
    (hexp : IsSubBoundaryExpander G S_L S_R r ((1 - 2 * ε) * d)) (hr : 1 ≤ r)
    (v : Fin m) (hv : v ∉ S_L) :
    IsSubBoundaryExpander G (insert v S_L) (S_R ∪ rowNbr G v) (r - 1) ((1 - 3 * ε) * d) := by
  have h := erase_vertex_subExpander G S_L S_R hexp hr v hv
  have heq : ((1 - 2 * ε) * (d : ℚ) - ((d : ℚ) - (1 - 2 * ε) * (d : ℚ)) / 2) =
      (1 - 3 * ε) * d := by
    ring
  rwa [heq] at h

/-- **`Definition 20` (`SelfReduction`, `[SOK22-E1]`):**
a partial assignment `ρ` with witness output set `L_ρ` such that `|L_ρ| ≤ ε^2 * r / 16`,
`supp(ρ) = N(L_ρ)`, `ρ` satisfies every constraint in `L_ρ`, and `G \ (L_ρ ∪ N(L_ρ))` remains
an `(r, Δ, (1 - 2ε)Δ)`-boundary expander. -/
structure SelfReduction {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (r : Nat) (ε : ℚ) where
  -- Witness set `L_ρ ⊆ Fin m` of satisfied output bits.
  L_ρ : Finset (Fin m)
  -- Partial assignment `ρ` on seed variables.
  ρ : PartialAssign n
  -- Size bound `|L_ρ| ≤ ε^2 * r / 16`.
  card_le : (L_ρ.card : ℚ) ≤ ε ^ 2 * r / 16
  -- Exact support `supp(ρ) = N_G(L_ρ)`.
  supp_eq : ρ.supp = nbrSet G L_ρ
  -- `ρ` forces `f_i(x|_{N(i)}) = b_i` for every `i ∈ L_ρ`.
  sat : ∀ i ∈ L_ρ, ∀ x : Assignment n, ρ.Agrees x → nwRowEval G f x i = b i
  -- Remaining graph `G \ (L_ρ ∪ N_G(L_ρ))` stays `(r, Δ, (1 - 2ε)Δ)`-boundary expanding.
  rem_exp : IsSubBoundaryExpander G L_ρ ρ.supp r ((1 - 2 * ε) * d)

/-- The empty partial assignment is a trivial `SelfReduction` when `G` is `(r, (1 - ε) d)`-expanding
(`0 ≤ ε`). -/
noncomputable def SelfReduction.empty {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (r : Nat) (ε : ℚ) (hε : 0 ≤ ε)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d)) :
    SelfReduction G f b r ε where
  L_ρ := ∅
  ρ := PartialAssign.empty n
  card_le := by simp; positivity
  supp_eq := by
    ext v; simp [PartialAssign.empty, nbrSet]
  sat := fun _ hi => by cases hi
  rem_exp := by
    have hsupp : (PartialAssign.empty n).supp = ∅ := by ext v; simp [PartialAssign.empty]
    rw [hsupp]
    refine hexp.mono subset_rfl subset_rfl (le_refl r) ?_
    have hsub : 1 - 2 * ε ≤ 1 - ε := by linarith
    exact mul_le_mul_of_nonneg_right hsub (Nat.cast_nonneg d)

/-! ## Section 4: `Algorithm 1`, `Proposition 29`, `Lemma 22`, and `Theorem 23` -/

/-- State maintained by `Algorithm 1` across `ℓ = ⌊ε^3 r / 32⌋` steps (`Proposition 29`
invariants). -/
structure AlgState {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (r : Nat) (ε : ℚ) where
  -- Chosen sampled vertices `O_i`.
  O_set : Finset (Fin m)
  -- Absorbed contracting closure blocks `C_i = ⋃ B_j`.
  C_set : Finset (Fin m)
  -- Current partial assignment `ρ_i`.
  ρ : PartialAssign n
  -- `O_i` and `C_i` are disjoint.
  disjoint_OC : Disjoint O_set C_set
  -- `supp(ρ_i) = N_G(O_i ∪ C_i)`.
  supp_eq : ρ.supp = nbrSet G (O_set ∪ C_set)
  -- `ρ_i` satisfies all rows in `O_i ∪ C_i`.
  sat : ∀ i ∈ O_set ∪ C_set, ∀ x : Assignment n, ρ.Agrees x → nwRowEval G f x i = b i
  -- Telescoping boundary invariant `|∂_G(C_i) \ N_G(O_i)| ≤ (1 - 2ε) d |C_i|`.
  C_bdry_inv : ((bdry G C_set \ nbrSet G O_set).card : ℚ) ≤ (1 - 2 * ε) * d * (C_set.card : ℚ)
  -- `|C_i| ≤ ε^2 * r / 32`.
  C_card_le : (C_set.card : ℚ) ≤ ε ^ 2 * r / 32
  -- Remaining graph `G_i` stays `(r, Δ, (1 - 2ε)Δ)`-boundary expanding.
  rem_exp : IsSubBoundaryExpander G (O_set ∪ C_set) (nbrSet G (O_set ∪ C_set)) r ((1 - 2 * ε) * d)

/-- Initial empty state of `Algorithm 1`. -/
noncomputable def AlgState.init {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (r : Nat) (ε : ℚ) (hε : 0 ≤ ε)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d)) :
    AlgState G f b r ε where
  O_set := ∅
  C_set := ∅
  ρ := PartialAssign.empty n
  disjoint_OC := Finset.disjoint_empty_left _
  supp_eq := by ext v; simp [PartialAssign.empty, nbrSet]
  sat := fun _ hi => by simp at hi
  C_bdry_inv := by simp
  C_card_le := by simp; positivity
  rem_exp := by
    simp only [Finset.empty_union]
    have hnbr : nbrSet G ∅ = ∅ := by ext v; simp [nbrSet]
    rw [hnbr]
    refine hexp.mono subset_rfl subset_rfl (le_refl r) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg d)

/-- Any `AlgState` with `|O_set| ≤ ε^3 r / 32` (`ε ≤ 1`) produces a `SelfReduction` (`|L_ρ| ≤
ε^2 r / 16`). -/
noncomputable def AlgState.toSelfReduction {m n d : Nat} {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool} {r : Nat} {ε : ℚ}
    (st : AlgState G f b r ε) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hO : (st.O_set.card : ℚ) ≤ ε ^ 3 * r / 32) :
    SelfReduction G f b r ε where
  L_ρ := st.O_set ∪ st.C_set
  ρ := st.ρ
  card_le := by
    have hcu : ((st.O_set ∪ st.C_set).card : ℚ) ≤ (st.O_set.card : ℚ) + (st.C_set.card : ℚ) := by
      exact_mod_cast Finset.card_union_le st.O_set st.C_set
    have hC := st.C_card_le
    have hε3_le : ε ^ 3 * r / 32 ≤ ε ^ 2 * r / 32 := by
      have hr_nn : (0 : ℚ) ≤ r := Nat.cast_nonneg r
      have hε2_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
      nlinarith
    linarith
  supp_eq := st.supp_eq
  sat := st.sat
  rem_exp := by rw [st.supp_eq]; exact st.rem_exp

/-- For every alive bit `i ∉ L_ρ` in an `(r, Δ, (1 - 2ε)Δ)`-self-reduction (`1 ≤ r`), `ρ` assigns
at most `⌊2εΔ⌋` (hence `≤ ⌊3εΔ⌋`) neighbors of `i`. -/
theorem alive_assigned_le_two_eps {m n d r : Nat} (G : BipartiteGenGraph m n d)
    (L_ρ : Finset (Fin m)) (ρ : PartialAssign n) (ε : ℚ) (_hε : 0 ≤ ε) (hr : 1 ≤ r)
    (hsupp : ρ.supp = nbrSet G L_ρ)
    (hexp : IsSubBoundaryExpander G L_ρ (nbrSet G L_ρ) r ((1 - 2 * ε) * d))
    {i : Fin m} (hi : i ∉ L_ρ) :
    (ρ.supp ∩ varsOf G i).card ≤ Nat.floor (2 * ε * d) := by
  have hdisj : Disjoint ({i} : Finset (Fin m)) L_ρ := Finset.disjoint_singleton_left.mpr hi
  have h1 := hexp {i} hdisj (by simpa using hr)
  have hbdry_i : remBdry G (nbrSet G L_ρ) {i} = rowNbr G i \ ρ.supp := by
    rw [hsupp]
    ext v
    simp only [remBdry, Finset.mem_sdiff, mem_bdry, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨w, rfl, hvw, _⟩, hvN⟩; exact ⟨hvw, hvN⟩
    · rintro ⟨hvi, hvN⟩; exact ⟨⟨i, rfl, hvi, fun _ rfl _ => rfl⟩, hvN⟩
  have hvars_eq : varsOf G i = rowNbr G i := by
    ext v; simp [mem_varsOf, mem_rowNbr]
  rw [hbdry_i, Finset.card_singleton, Nat.cast_one, mul_one] at h1
  have hpart : (rowNbr G i \ ρ.supp).card + (ρ.supp ∩ varsOf G i).card = d := by
    rw [hvars_eq, Finset.inter_comm]
    calc (rowNbr G i \ ρ.supp).card + (rowNbr G i ∩ ρ.supp).card
        = (rowNbr G i).card := Finset.card_sdiff_add_card_inter (rowNbr G i) ρ.supp
      _ = d := card_rowNbr G i
  have hle_q : ((ρ.supp ∩ varsOf G i).card : ℚ) ≤ 2 * ε * d := by
    have hpq : ((rowNbr G i \ ρ.supp).card : ℚ) + ((ρ.supp ∩ varsOf G i).card : ℚ) = (d : ℚ) := by
      exact_mod_cast hpart
    linarith
  exact Nat.le_floor hle_q

/-- Specialization of `alive_assigned_le_two_eps` giving `≤ ⌊3εΔ⌋` (and `≤ ⌊2εΔ⌋` for
`SelfReduction`). -/
theorem SelfReduction.alive_assigned_le {m n d r : Nat} {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool} {ε : ℚ}
    (sr : SelfReduction G f b r ε) (hε : 0 ≤ ε) (hr : 1 ≤ r)
    {i : Fin m} (hi : i ∉ sr.L_ρ) :
    (sr.ρ.supp ∩ varsOf G i).card ≤ Nat.floor (3 * ε * d) := by
  have h1 := alive_assigned_le_two_eps G sr.L_ρ sr.ρ ε hε hr sr.supp_eq
    (by rw [← sr.supp_eq]; exact sr.rem_exp) hi
  refine le_trans h1 (Nat.floor_mono ?_)
  have hd_nn : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  have hεd : 0 ≤ ε * d := mul_nonneg hε hd_nn
  linarith

/-- Finite Finset of local inputs `z : Fin d → Bool` agreeing with `ρ` on `N(v)` and satisfying
`f v z = b v`. -/
noncomputable def localPreimages {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (ρ : PartialAssign n) (v : Fin m) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun z : Fin d → Bool => LocalAgrees G v ρ z ∧ f v z = b v

/-- Exact cardinality equality `(localPreimages G f b ρ v).card = preimageCount G f b ρ v`. -/
theorem card_localPreimages {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (ρ : PartialAssign n) (v : Fin m) :
    (localPreimages G f b ρ v).card = preimageCount G f b ρ v := rfl

/-- Under `(1/4, ⌊3εΔ⌋)`-balance, every alive vertex `v ∉ L_ρ` in an `AlgState` has strictly
positive preimage count `(0 < (localPreimages ...).card)`. -/
theorem AlgState.preimages_nonempty {m n d r : Nat} {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool} {ε : ℚ}
    (st : AlgState G f b r ε) (hε : 0 ≤ ε) (hr : 1 ≤ r)
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    {v : Fin m} (hv : v ∉ st.O_set ∪ st.C_set) :
    (localPreimages G f b st.ρ v).Nonempty := by
  rw [← Finset.card_pos, card_localPreimages]
  have h2 := alive_assigned_le_two_eps G (st.O_set ∪ st.C_set) st.ρ ε hε hr st.supp_eq st.rem_exp hv
  have hεd : 0 ≤ ε * (d : ℚ) := mul_nonneg hε (Nat.cast_nonneg d)
  have h3 : (st.ρ.supp ∩ varsOf G v).card ≤ Nat.floor (3 * ε * d) :=
    le_trans h2 (Nat.floor_mono (by linarith))
  have hge := preimageCount_ge_of_balanced G b (hbal v) h3
  have hpos_q : (0 : ℚ) < (1 / 4 : ℚ) * (2 ^ (d - Nat.floor (3 * ε * d)) : ℚ) := by positivity
  have hc_pos : (0 : ℚ) < (preimageCount G f b st.ρ v : ℚ) := lt_of_lt_of_le hpos_q hge
  exact_mod_cast hc_pos

/-- Whenever `¬ InNWRange G f b`, no `AlgState` can satisfy all `m` output bits (`O ∪ C ≠ univ`). -/
theorem AlgState.avail_nonempty {m n d r : Nat} {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool} {ε : ℚ}
    (st : AlgState G f b r ε) (hnot : ¬ InNWRange G f b) :
    (Finset.univ \ (st.O_set ∪ st.C_set)).Nonempty := by
  by_contra hem
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
  apply hnot
  let x : Assignment n := st.ρ.apply (fun _ => false)
  exact ⟨x, funext fun i => st.sat i (hem (Finset.mem_univ i)) x (st.ρ.apply_agrees _)⟩

/-- **Deterministic Step of `Algorithm 1` (`algStep`, `Proposition 29`, `[SOK22-E2]`):**
given an `AlgState` with `|O_set| < ⌊ε^3 r / 32⌋`, an alive output bit `v ∉ O ∪ C`, and a local
witness `z ∈ localPreimages G f b st.ρ v`, advances one iteration: inserts `v` into `O`, picks
the maximal `(1 - 2ε) d`-contracting block `B` disjoint from `O_{i+1} ∪ C_i` (`[SOK22-E2]`), peels
`B` on the remaining `(r - 1, d, (1 - 3ε) d)`-expander (`Lemma 28`), and preserves all `Prop 29`
invariants. -/
noncomputable def algStep {m n d r : Nat} {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool} {ε : ℚ}
    (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hexpRoot : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    (st : AlgState G f b r ε) (hO_lt : st.O_set.card < Nat.floor (ε ^ 3 * r / 32))
    (v : Fin m) (hv : v ∉ st.O_set ∪ st.C_set)
    (z : Fin d → Bool) (hz : z ∈ localPreimages G f b st.ρ v) :
    { st' : AlgState G f b r ε //
      st'.ρ.Extends st.ρ ∧ st'.ρ.Extends (extendWithLocal G v st.ρ z) ∧
      st'.O_set = insert v st.O_set ∧ st'.O_set.card = st.O_set.card + 1 } := by
  have hvO : v ∉ st.O_set := fun h => hv (Finset.mem_union_left _ h)
  have hvC : v ∉ st.C_set := fun h => hv (Finset.mem_union_right _ h)
  let O_next := insert v st.O_set
  have hO_next_card : (O_next.card : ℚ) ≤ ε ^ 3 * r / 32 := by
    have hnat : O_next.card ≤ Nat.floor (ε ^ 3 * r / 32) := by
      rw [Finset.card_insert_of_notMem hvO]; exact hO_lt
    have hq : (O_next.card : ℚ) ≤ (Nat.floor (ε ^ 3 * r / 32) : ℚ) := by exact_mod_cast hnat
    exact le_trans hq (Nat.floor_le (by positivity))
  let L_mid := insert v (st.O_set ∪ st.C_set)
  have hL_mid_eq : L_mid = O_next ∪ st.C_set := by
    ext w; simp [L_mid, O_next, Finset.mem_insert, Finset.mem_union, or_left_comm, or_assoc]
  let ρ_mid := extendWithLocal G v st.ρ z
  have hz_mem := (Finset.mem_filter.mp hz).2
  have hz_agr : LocalAgrees G v st.ρ z := hz_mem.1
  have hz_sat : f v z = b v := hz_mem.2
  have hρ_mid_ext : ρ_mid.Extends st.ρ := extendWithLocal_extends G v hz_agr
  have hρ_mid_supp : ρ_mid.supp = nbrSet G L_mid := by
    ext u
    simp only [ρ_mid, extendWithLocal, PartialAssign.mem_supp, L_mid, nbrSet, Finset.mem_biUnion,
      Finset.mem_insert]
    by_cases hu : u ∈ varsOf G v
    · obtain ⟨p, hp⟩ := (mem_varsOf G v u).mp hu
      simp only [hu, ↓reduceIte, Option.isSome_some, true_iff]
      exact ⟨v, Or.inl rfl, (mem_rowNbr G v u).mpr ⟨p, hp⟩⟩
    · simp only [hu, ↓reduceIte, ← PartialAssign.mem_supp, st.supp_eq, mem_nbrSet]
      constructor
      · rintro ⟨i, hi, hui⟩
        exact ⟨i, Or.inr hi, hui⟩
      · rintro ⟨i, hi | hi, hui⟩
        · subst hi; exact False.elim (hu ((mem_varsOf G i u).mpr ((mem_rowNbr G i u).mp hui)))
        · exact ⟨i, hi, hui⟩
  let cands : Finset (Finset (Fin m)) := Finset.univ.filter fun B =>
    Disjoint B L_mid ∧ B.card ≤ r ∧
      ((bdry G B \ nbrSet G L_mid).card : ℚ) ≤ (1 - 2 * ε) * d * (B.card : ℚ)
  have h_empty_mem : ∅ ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.disjoint_empty_left _, Nat.zero_le _, by simp⟩
  have hcands_ne : cands.Nonempty := ⟨∅, h_empty_mem⟩
  let B := (cands.exists_max_image Finset.card hcands_ne).choose
  have hB_spec := (cands.exists_max_image Finset.card hcands_ne).choose_spec
  have hB_mem : B ∈ cands := hB_spec.1
  have hB_max : ∀ B' ∈ cands, B'.card ≤ B.card := hB_spec.2
  obtain ⟨hB_disj, hB_le_r, hB_bdry⟩ := (Finset.mem_filter.mp hB_mem).2
  have hB_disj_O : Disjoint B O_next :=
    Finset.disjoint_of_subset_right (hL_mid_eq ▸ Finset.subset_union_left) hB_disj
  have hB_disj_C : Disjoint B st.C_set :=
    Finset.disjoint_of_subset_right (hL_mid_eq ▸ Finset.subset_union_right) hB_disj
  have hB_card_bound : (B.card : ℚ) ≤ (ε + ε ^ 2) * r / 32 := by
    have hL_mid_card : (L_mid.card : ℚ) ≤ (ε ^ 2 + ε ^ 3) * r / 32 := by
      have hu : (L_mid.card : ℚ) ≤ (O_next.card : ℚ) + (st.C_set.card : ℚ) := by
        rw [hL_mid_eq]; exact_mod_cast Finset.card_union_le O_next st.C_set
      linarith [st.C_card_le]
    have hnbr_le : (nbrSet G L_mid).card ≤ d * L_mid.card := by
      calc (nbrSet G L_mid).card ≤ ∑ i ∈ L_mid, (rowNbr G i).card := Finset.card_biUnion_le
        _ = ∑ _i ∈ L_mid, d := Finset.sum_congr rfl fun i _ => card_rowNbr G i
        _ = d * L_mid.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hJ_q : ((nbrSet G L_mid).card : ℚ) ≤ d * ((ε ^ 2 + ε ^ 3) * r / 32) := by
      have hn : ((nbrSet G L_mid).card : ℚ) ≤ (d : ℚ) * (L_mid.card : ℚ) := by exact_mod_cast hnbr_le
      exact le_trans hn (mul_le_mul_of_nonneg_left hL_mid_card (Nat.cast_nonneg d))
    have hlem27 := small_bad_bdry_card_le G ∅ ∅ (nbrSet G L_mid) hexpRoot B
      (Finset.disjoint_empty_right _) hB_le_r (by simpa using hB_bdry)
    have hdiff : (1 - ε) * (d : ℚ) - (1 - 2 * ε) * (d : ℚ) = ε * d := by ring
    rw [hdiff] at hlem27
    have hed_pos : (0 : ℚ) < ε * d := mul_pos hε0 (by exact_mod_cast hd)
    have hmul : (ε * d) * (B.card : ℚ) ≤ (ε * d) * ((ε + ε ^ 2) * r / 32) := by
      calc (ε * d) * (B.card : ℚ) ≤ ((nbrSet G L_mid).card : ℚ) := hlem27
        _ ≤ d * ((ε ^ 2 + ε ^ 3) * r / 32) := hJ_q
        _ = (ε * d) * ((ε + ε ^ 2) * r / 32) := by ring
    exact le_of_mul_le_mul_left hmul hed_pos
  have hB_lt_r : B.card ≤ r - 1 := by
    have hrat : (B.card : ℚ) < (r : ℚ) := by
      have hr_pos : (0 : ℚ) < r := by exact_mod_cast hr
      have hcoef : (ε + ε ^ 2) / 32 < 1 := by nlinarith
      calc (B.card : ℚ) ≤ ((ε + ε ^ 2) / 32) * r := by linarith
        _ < 1 * r := mul_lt_mul_of_pos_right hcoef hr_pos
        _ = r := one_mul _
    have hnat : B.card < r := Nat.cast_lt.mp hrat
    omega
  have hexp_mid : IsSubBoundaryExpander G L_mid (nbrSet G L_mid) (r - 1) ((1 - 3 * ε) * d) := by
    have hnbr_eq : nbrSet G L_mid = nbrSet G (st.O_set ∪ st.C_set) ∪ rowNbr G v := by
      ext u; simp [L_mid, nbrSet, Finset.mem_insert, or_comm]
    rw [hnbr_eq]
    exact erase_vertex_subExpander_two_eps G (st.O_set ∪ st.C_set)
      (nbrSet G (st.O_set ∪ st.C_set)) ε st.rem_exp hr v hv
  let x_base := ρ_mid.apply (fun _ => false)
  have hx_ex := satisfy_outside_of_subExpander G f b L_mid (nbrSet G L_mid)
    ε hε0 hbal hexp_mid B hB_disj hB_lt_r x_base
  let x_next := Classical.choose hx_ex
  have hx_diff : ∀ v, x_next v ≠ x_base v → v ∈ nbrSet G B ∧ v ∉ nbrSet G L_mid :=
    (Classical.choose_spec hx_ex).1
  have hx_B : ∀ i ∈ B, nwRowEval G f x_next i = b i :=
    (Classical.choose_spec hx_ex).2
  let C_next := st.C_set ∪ B
  let L_next := O_next ∪ C_next
  let ρ_next : PartialAssign n := fun u =>
    if u ∈ nbrSet G L_next then some (x_next u) else none
  have hL_next_eq : L_next = L_mid ∪ B := by
    ext w
    simp [L_next, C_next, hL_mid_eq, Finset.mem_union, or_assoc]
  have hρ_next_ext_mid : ρ_next.Extends ρ_mid := by
    intro u bit hu
    have hu_supp : u ∈ ρ_mid.supp := (ρ_mid.mem_supp u).mpr (by simp [hu])
    have hu_mid : u ∈ nbrSet G L_mid := hρ_mid_supp ▸ hu_supp
    have hu_next : u ∈ nbrSet G L_next := by
      rw [hL_next_eq]
      exact nbrSet_mono G Finset.subset_union_left hu_mid
    have hx_eq : x_next u = x_base u := by
      by_contra hne
      exact (hx_diff u hne).2 hu_mid
    have hxb : x_base u = bit := by simp [x_base, PartialAssign.apply, hu]
    simp [ρ_next, hu_next, hx_eq, hxb]
  have hρ_next_ext : ρ_next.Extends st.ρ := PartialAssign.extends_trans hρ_next_ext_mid hρ_mid_ext
  have hρ_next_supp : ρ_next.supp = nbrSet G L_next := by
    ext u
    simp only [ρ_next, PartialAssign.mem_supp]
    by_cases hu : u ∈ nbrSet G L_next <;> simp [hu]
  have hsat_next : ∀ i ∈ L_next, ∀ x : Assignment n, ρ_next.Agrees x → nwRowEval G f x i = b i := by
    intro i hi x hx
    have hagr_mid : ρ_mid.Agrees x := PartialAssign.agrees_of_extends hρ_next_ext_mid hx
    rw [hL_next_eq, Finset.mem_union] at hi
    rcases hi with hi_mid | hi_B
    · rcases Finset.mem_insert.mp hi_mid with rfl | hi_st
      · have heq : (fun p => x (G.nbr i p)) = z := by
          funext p
          have hp_vars : G.nbr i p ∈ varsOf G i := (mem_varsOf G i _).mpr ⟨p, rfl⟩
          exact hagr_mid (G.nbr i p) (z p) (by
            simp [ρ_mid, extendWithLocal, hp_vars, localToGlobal_nbr])
        dsimp only [nwRowEval]; rw [heq]; exact hz_sat
      · exact st.sat i hi_st x (PartialAssign.agrees_of_extends hρ_next_ext hx)
    · have hsub_N : rowNbr G i ⊆ nbrSet G L_next :=
        rowNbr_subset_nbrSet G (Finset.mem_union_right _ (Finset.mem_union_right _ hi_B))
      have heq : (fun p => x (G.nbr i p)) = (fun p => x_next (G.nbr i p)) := by
        funext p
        have hp_mem : G.nbr i p ∈ nbrSet G L_next := hsub_N ((mem_rowNbr G i _).mpr ⟨p, rfl⟩)
        exact hx (G.nbr i p) (x_next (G.nbr i p)) (by simp [ρ_next, hp_mem])
      dsimp only [nwRowEval]; rw [heq]; exact hx_B i hi_B
  have hC_next_bdry_inv : ((bdry G C_next \ nbrSet G O_next).card : ℚ) ≤
      (1 - 2 * ε) * d * (C_next.card : ℚ) := by
    have hsub : bdry G (st.C_set ∪ B) \ nbrSet G O_next ⊆
        (bdry G st.C_set \ nbrSet G O_next) ∪ (bdry G B \ (nbrSet G O_next ∪ nbrSet G st.C_set)) :=
      bdry_union_sdiff_subset G st.C_set B (nbrSet G O_next)
    have hsub1 : bdry G st.C_set \ nbrSet G O_next ⊆ bdry G st.C_set \ nbrSet G st.O_set :=
      remBdry_mono_right G (nbrSet_mono G (Finset.subset_insert v st.O_set)) st.C_set
    have hsub2_eq : nbrSet G O_next ∪ nbrSet G st.C_set = nbrSet G L_mid := by
      rw [hL_mid_eq]
      ext u
      simp only [nbrSet, Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro (⟨a, ha, hu⟩ | ⟨a, ha, hu⟩)
        · exact ⟨a, Or.inl ha, hu⟩
        · exact ⟨a, Or.inr ha, hu⟩
      · rintro ⟨a, ha | ha, hu⟩
        · exact Or.inl ⟨a, ha, hu⟩
        · exact Or.inr ⟨a, ha, hu⟩
    rw [hsub2_eq] at hsub
    have hcard_le : (bdry G C_next \ nbrSet G O_next).card ≤
        (bdry G st.C_set \ nbrSet G st.O_set).card + (bdry G B \ nbrSet G L_mid).card :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add (Finset.card_le_card hsub1) (le_refl _)))
    have hcard_q : ((bdry G C_next \ nbrSet G O_next).card : ℚ) ≤
        ((bdry G st.C_set \ nbrSet G st.O_set).card : ℚ) +
          ((bdry G B \ nbrSet G L_mid).card : ℚ) := by exact_mod_cast hcard_le
    have hC_card_eq : (C_next.card : ℚ) = (st.C_set.card : ℚ) + (B.card : ℚ) := by
      dsimp only [C_next]
      rw [Finset.card_union_of_disjoint hB_disj_C.symm]
      push_cast; rfl
    rw [hC_card_eq]
    linarith [st.C_bdry_inv, hB_bdry]
  have hC_next_card_le : (C_next.card : ℚ) ≤ ε ^ 2 * r / 32 := by
    have hC_le_r : C_next.card ≤ r := by
      have hcu : (C_next.card : ℚ) ≤ (st.C_set.card : ℚ) + (B.card : ℚ) := by
        exact_mod_cast Finset.card_union_le st.C_set B
      have hrat : (C_next.card : ℚ) ≤ (r : ℚ) := by
        have h1 := st.C_card_le
        have hsum_q : (C_next.card : ℚ) ≤ (2 * ε ^ 2 + ε) * r / 32 := by linarith
        have hcoef : (2 * ε ^ 2 + ε) / 32 ≤ 1 := by nlinarith
        have hr_nn : (0 : ℚ) ≤ r := Nat.cast_nonneg r
        calc (C_next.card : ℚ) ≤ ((2 * ε ^ 2 + ε) / 32) * r := by linarith
          _ ≤ 1 * r := mul_le_mul_of_nonneg_right hcoef hr_nn
          _ = r := one_mul _
      exact Nat.cast_le.mp hrat
    have hexpC := hexpRoot C_next (Finset.disjoint_empty_right _) hC_le_r
    have hsdiff : remBdry G ∅ C_next = bdry G C_next := Finset.sdiff_empty
    rw [hsdiff] at hexpC
    have hsub_bdry : (bdry G C_next).card ≤
        (bdry G C_next \ nbrSet G O_next).card + (nbrSet G O_next).card := by
      have h1 : bdry G C_next ⊆ (bdry G C_next \ nbrSet G O_next) ∪ nbrSet G O_next := by
        intro u hu
        by_cases hm : u ∈ nbrSet G O_next
        · exact Finset.mem_union_right _ hm
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, hm⟩)
      exact le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
    have hnbrO_le : (nbrSet G O_next).card ≤ d * O_next.card := by
      calc (nbrSet G O_next).card ≤ ∑ i ∈ O_next, (rowNbr G i).card := Finset.card_biUnion_le
        _ = ∑ _i ∈ O_next, d := Finset.sum_congr rfl fun i _ => card_rowNbr G i
        _ = d * O_next.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hbdry_q : ((bdry G C_next).card : ℚ) ≤
        ((bdry G C_next \ nbrSet G O_next).card : ℚ) + (d : ℚ) * (O_next.card : ℚ) := by
      have hle : (bdry G C_next).card ≤ (bdry G C_next \ nbrSet G O_next).card + d * O_next.card :=
        le_trans hsub_bdry (Nat.add_le_add_left hnbrO_le _)
      exact_mod_cast hle
    have hed_pos : (0 : ℚ) < ε * d := mul_pos hε0 (by exact_mod_cast hd)
    have hmul : (ε * d) * (C_next.card : ℚ) ≤ (ε * d) * (ε ^ 2 * r / 32) := by
      calc (ε * d) * (C_next.card : ℚ) = (1 - ε) * d * (C_next.card : ℚ) -
            (1 - 2 * ε) * d * (C_next.card : ℚ) := by ring
        _ ≤ ((bdry G C_next).card : ℚ) - (1 - 2 * ε) * d * (C_next.card : ℚ) :=
            sub_le_sub_right hexpC _
        _ ≤ ((bdry G C_next \ nbrSet G O_next).card : ℚ) + d * (O_next.card : ℚ) -
            (1 - 2 * ε) * d * (C_next.card : ℚ) := sub_le_sub_right hbdry_q _
        _ ≤ (d : ℚ) * (O_next.card : ℚ) := by linarith [hC_next_bdry_inv]
        _ ≤ (d : ℚ) * (ε ^ 3 * r / 32) := mul_le_mul_of_nonneg_left hO_next_card (Nat.cast_nonneg d)
        _ = (ε * d) * (ε ^ 2 * r / 32) := by ring
    exact le_of_mul_le_mul_left hmul hed_pos
  have hrem_exp_next : IsSubBoundaryExpander G L_next (nbrSet G L_next) r ((1 - 2 * ε) * d) := by
    intro S hS_disj hS_le
    by_contra hlt
    push Not at hlt
    have hS_ne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hS0
      subst hS0
      have hrem0 : remBdry G (nbrSet G L_next) ∅ = ∅ := by
        ext v; simp [remBdry, bdry]
      rw [hrem0] at hlt
      simp at hlt
    have hL_next_card : (L_next.card : ℚ) ≤ (ε ^ 2 + ε ^ 3) * r / 32 := by
      have hu : (L_next.card : ℚ) ≤ (O_next.card : ℚ) + (C_next.card : ℚ) := by
        exact_mod_cast Finset.card_union_le O_next C_next
      linarith
    have hnbr_next_le : (nbrSet G L_next).card ≤ d * L_next.card := by
      calc (nbrSet G L_next).card ≤ ∑ i ∈ L_next, (rowNbr G i).card := Finset.card_biUnion_le
        _ = ∑ _i ∈ L_next, d := Finset.sum_congr rfl fun i _ => card_rowNbr G i
        _ = d * L_next.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hJ_q : ((nbrSet G L_next).card : ℚ) ≤ d * ((ε ^ 2 + ε ^ 3) * r / 32) := by
      have hn : ((nbrSet G L_next).card : ℚ) ≤ (d : ℚ) * (L_next.card : ℚ) := by
        exact_mod_cast hnbr_next_le
      exact le_trans hn (mul_le_mul_of_nonneg_left hL_next_card (Nat.cast_nonneg d))
    have hlem27 := small_bad_bdry_card_le G ∅ ∅ (nbrSet G L_next) hexpRoot S
      (Finset.disjoint_empty_right _) hS_le
      (by simpa only [remBdry, Finset.empty_union] using le_of_lt hlt)
    have hdiff : (1 - ε) * (d : ℚ) - (1 - 2 * ε) * (d : ℚ) = ε * d := by ring
    rw [hdiff] at hlem27
    have hed_pos : (0 : ℚ) < ε * d := mul_pos hε0 (by exact_mod_cast hd)
    have hS_bound : (S.card : ℚ) ≤ (ε + ε ^ 2) * r / 32 := by
      have hmul : (ε * d) * (S.card : ℚ) ≤ (ε * d) * ((ε + ε ^ 2) * r / 32) := by
        calc (ε * d) * (S.card : ℚ) ≤ ((nbrSet G L_next).card : ℚ) := hlem27
          _ ≤ d * ((ε ^ 2 + ε ^ 3) * r / 32) := hJ_q
          _ = (ε * d) * ((ε + ε ^ 2) * r / 32) := by ring
      exact le_of_mul_le_mul_left hmul hed_pos
    have hSB_le_r : (S ∪ B).card ≤ r := by
      have hcu : ((S ∪ B).card : ℚ) ≤ (S.card : ℚ) + (B.card : ℚ) := by
        exact_mod_cast Finset.card_union_le S B
      have hrat : ((S ∪ B).card : ℚ) ≤ (r : ℚ) := by
        have hcoef : (ε + ε ^ 2) / 16 ≤ 1 := by nlinarith
        have hr_nn : (0 : ℚ) ≤ r := Nat.cast_nonneg r
        calc ((S ∪ B).card : ℚ) ≤ ((ε + ε ^ 2) / 16) * r := by linarith
          _ ≤ 1 * r := mul_le_mul_of_nonneg_right hcoef hr_nn
          _ = r := one_mul _
      exact Nat.cast_le.mp hrat
    have hSB_disj : Disjoint (S ∪ B) L_mid := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_of_subset_right (hL_next_eq ▸ Finset.subset_union_left) hS_disj,
        hB_disj⟩
    have hS_disj_B : Disjoint S B :=
      Finset.disjoint_of_subset_right (hL_next_eq ▸ Finset.subset_union_right) hS_disj
    have hSB_bdry : ((bdry G (S ∪ B) \ nbrSet G L_mid).card : ℚ) ≤
        (1 - 2 * ε) * d * ((S ∪ B).card : ℚ) := by
      have hsub := bdry_union_sdiff_subset G B S (nbrSet G L_mid)
      have hB_comm : B ∪ S = S ∪ B := Finset.union_comm B S
      have hN_eq : nbrSet G L_mid ∪ nbrSet G B = nbrSet G L_next := by
        rw [hL_next_eq]
        ext u
        simp only [nbrSet, Finset.mem_biUnion, Finset.mem_union]
        constructor
        · rintro (⟨a, ha, hu⟩ | ⟨a, ha, hu⟩)
          · exact ⟨a, Or.inl ha, hu⟩
          · exact ⟨a, Or.inr ha, hu⟩
        · rintro ⟨a, ha | ha, hu⟩
          · exact Or.inl ⟨a, ha, hu⟩
          · exact Or.inr ⟨a, ha, hu⟩
      rw [hB_comm, hN_eq] at hsub
      have hle : (bdry G (S ∪ B) \ nbrSet G L_mid).card ≤
          (bdry G B \ nbrSet G L_mid).card + (bdry G S \ nbrSet G L_next).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hle_q : ((bdry G (S ∪ B) \ nbrSet G L_mid).card : ℚ) ≤
          ((bdry G B \ nbrSet G L_mid).card : ℚ) + ((bdry G S \ nbrSet G L_next).card : ℚ) := by
        exact_mod_cast hle
      have hcard_SB : ((S ∪ B).card : ℚ) = (S.card : ℚ) + (B.card : ℚ) := by
        rw [Finset.card_union_of_disjoint hS_disj_B]; push_cast; rfl
      rw [hcard_SB]
      have hS_bdry_lt : ((bdry G S \ nbrSet G L_next).card : ℚ) < (1 - 2 * ε) * d * (S.card : ℚ) :=
        hlt
      linarith
    have hSB_mem : S ∪ B ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hSB_disj, hSB_le_r, hSB_bdry⟩
    have hmax := hB_max (S ∪ B) hSB_mem
    have hS_pos := Finset.card_pos.mpr hS_ne
    rw [Finset.card_union_of_disjoint hS_disj_B] at hmax
    omega
  refine ⟨{
    O_set := O_next
    C_set := C_next
    ρ := ρ_next
    disjoint_OC := by
      rw [Finset.disjoint_union_right]
      exact ⟨Finset.disjoint_insert_left.mpr ⟨hvC, st.disjoint_OC⟩, hB_disj_O.symm⟩
    supp_eq := hρ_next_supp
    sat := hsat_next
    C_bdry_inv := hC_next_bdry_inv
    C_card_le := hC_next_card_le
    rem_exp := hrem_exp_next
  }, hρ_next_ext, hρ_next_ext_mid, rfl, Finset.card_insert_of_notMem hvO⟩

/-- **`Lemma 22` (`selfReduction_exists`):**
Every `(r, Δ, (1 - ε)Δ)`-boundary-expanding graph (`0 < ε < 1/3`, `1 ≤ r`, `1 ≤ Δ`) with
`(1/4, ⌊3εΔ⌋)`-balanced predicates and `b ∉ range(NW_{G,f})` admits a `SelfReduction G f b r ε`
produced deterministically by running `Algorithm 1`. -/
theorem selfReduction_exists {m n d r : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ε : ℚ)
    (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    (hnot : ¬ InNWRange G f b) :
    ∃ _sr : SelfReduction G f b r ε, True := by
  let l := Nat.floor (ε ^ 3 * r / 32)
  have hrun : ∀ t : Nat, t ≤ l →
      ∃ st : AlgState G f b r ε, st.O_set.card = t := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨AlgState.init G f b r ε (le_of_lt hε0) hexp, by simp [AlgState.init]⟩
    | succ t ih =>
        intro ht
        obtain ⟨st, hcard⟩ := ih (Nat.le_of_succ_le ht)
        have hlt : st.O_set.card < l := by omega
        obtain ⟨v, hv⟩ := st.avail_nonempty hnot
        have hv' : v ∉ st.O_set ∪ st.C_set := (Finset.mem_sdiff.mp hv).2
        obtain ⟨z, hz⟩ := st.preimages_nonempty (le_of_lt hε0) hr hbal hv'
        obtain ⟨st', _, _, _, hcard'⟩ :=
          algStep hε0 hε3 hd hr hexp hbal st hlt v hv' z hz
        exact ⟨st', by omega⟩
  obtain ⟨st_fin, hcard_fin⟩ := hrun l (le_refl l)
  have hO_le : (st_fin.O_set.card : ℚ) ≤ ε ^ 3 * r / 32 := by
    rw [hcard_fin]
    exact Nat.floor_le (by positivity)
  exact ⟨st_fin.toSelfReduction (le_of_lt hε0) (by linarith) hO_le, trivial⟩

/-- Universal conditional expectation of `g : AlgState → ℚ` along `k` steps of `Algorithm 1`. -/
noncomputable def algExpect {m n d r : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ε : ℚ)
    (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    (l : Nat) (hl : l ≤ Nat.floor (ε ^ 3 * r / 32)) (g : AlgState G f b r ε → ℚ) :
    Nat → AlgState G f b r ε → ℚ
  | 0, st => g st
  | k + 1, st =>
      if hO : st.O_set.card < l then
        let avail := Finset.univ \ (st.O_set ∪ st.C_set)
        if avail.Nonempty then
          (∑ v ∈ avail.attach,
            (∑ z ∈ (localPreimages G f b st.ρ v.1).attach,
              algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl g k
                (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1
                  (Finset.mem_sdiff.mp v.2).2 z.1 z.2).1) /
              ((localPreimages G f b st.ρ v.1).card : ℚ)) / (avail.card : ℚ)
        else g st
      else g st

private theorem finset_sum_div_rat {α : Type} (s : Finset α) (f : α → ℚ) (c : ℚ) :
    (∑ x ∈ s, f x) / c = ∑ x ∈ s, f x / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Linearity of `algExpect` under finite `Finset.sum`. -/
theorem algExpect_sum {m n d r : Nat} {ι : Type} (S : Finset ι)
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ε : ℚ)
    (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    (l : Nat) (hl : l ≤ Nat.floor (ε ^ 3 * r / 32))
    (g : ι → AlgState G f b r ε → ℚ) (k : Nat) (st : AlgState G f b r ε) :
    algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl (fun s => ∑ i ∈ S, g i s) k st =
      ∑ i ∈ S, algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl (g i) k st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
      dsimp only [algExpect]
      split_ifs with hO hne
      · simp_rw [ih]
        have hinner : ∀ v ∈ (Finset.univ \ (st.O_set ∪ st.C_set)).attach,
            (∑ z ∈ (localPreimages G f b st.ρ v.1).attach,
              ∑ i ∈ S, algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl (g i) k
                (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1
                  (Finset.mem_sdiff.mp v.2).2 z.1 z.2).1) /
              ((localPreimages G f b st.ρ v.1).card : ℚ) =
            ∑ i ∈ S, (∑ z ∈ (localPreimages G f b st.ρ v.1).attach,
              algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl (g i) k
                (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1
                  (Finset.mem_sdiff.mp v.2).2 z.1 z.2).1) /
              ((localPreimages G f b st.ρ v.1).card : ℚ) := by
          intro v _
          rw [Finset.sum_comm, finset_sum_div_rat]
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm, finset_sum_div_rat]
      · rfl
      · rfl

/-- If `algExpect` is strictly below `M` (`0 < k`), some reachable state `st'` (`st'.O_set.card ≤ l`)
satisfies `g st' < M` and `st'.O_set.card = min l (st.O_set.card + k)`. -/
theorem exists_state_of_algExpect_lt {m n d r : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ε : ℚ)
    (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    (hnot : ¬ InNWRange G f b) (l : Nat) (hl : l ≤ Nat.floor (ε ^ 3 * r / 32))
    (g : AlgState G f b r ε → ℚ)
    (M : ℚ) (k : Nat) (st : AlgState G f b r ε) (hst : st.O_set.card + k ≤ l)
    (hlt : algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl g k st < M) :
    ∃ st' : AlgState G f b r ε, st'.O_set.card = st.O_set.card + k ∧ g st' < M := by
  induction k generalizing st with
  | zero => exact ⟨st, rfl, hlt⟩
  | succ k ih =>
      have hO : st.O_set.card < l := by omega
      have hne : (Finset.univ \ (st.O_set ∪ st.C_set)).Nonempty := st.avail_nonempty hnot
      dsimp only [algExpect] at hlt
      simp only [hO, hne, ↓reduceDIte, ↓reduceIte] at hlt
      have hav_pos : (0 : ℚ) < ((Finset.univ \ (st.O_set ∪ st.C_set)).card : ℚ) :=
        by exact_mod_cast Finset.card_pos.mpr hne
      have hsum_lt : (∑ v ∈ (Finset.univ \ (st.O_set ∪ st.C_set)).attach,
          (∑ z ∈ (localPreimages G f b st.ρ v.1).attach,
            algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl g k
              (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1
                (Finset.mem_sdiff.mp v.2).2 z.1 z.2).1) /
            ((localPreimages G f b st.ρ v.1).card : ℚ)) <
          ∑ _v ∈ (Finset.univ \ (st.O_set ∪ st.C_set)).attach, M := by
        rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
        exact lt_of_lt_of_eq ((div_lt_iff₀ hav_pos).mp hlt) (mul_comm M _)
      have hv_ex : ∃ v ∈ (Finset.univ \ (st.O_set ∪ st.C_set)).attach,
          (∑ z ∈ (localPreimages G f b st.ρ v.1).attach,
            algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl g k
              (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1
                (Finset.mem_sdiff.mp v.2).2 z.1 z.2).1) /
            ((localPreimages G f b st.ρ v.1).card : ℚ) < M := by
        by_contra hall
        push Not at hall
        have hge := Finset.sum_le_sum hall
        linarith
      obtain ⟨v, _, hv_lt⟩ := hv_ex
      have hv_nin : v.1 ∉ st.O_set ∪ st.C_set := (Finset.mem_sdiff.mp v.2).2
      have hpre_ne : (localPreimages G f b st.ρ v.1).Nonempty :=
        st.preimages_nonempty (le_of_lt hε0) hr hbal hv_nin
      have hpre_pos : (0 : ℚ) < ((localPreimages G f b st.ρ v.1).card : ℚ) :=
        by exact_mod_cast Finset.card_pos.mpr hpre_ne
      have hz_sum_lt : (∑ z ∈ (localPreimages G f b st.ρ v.1).attach,
          algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl g k
            (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1 hv_nin z.1 z.2).1) <
          ∑ _z ∈ (localPreimages G f b st.ρ v.1).attach, M := by
        rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
        exact lt_of_lt_of_eq ((div_lt_iff₀ hpre_pos).mp hv_lt) (mul_comm M _)
      have hz_ex : ∃ z ∈ (localPreimages G f b st.ρ v.1).attach,
          algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl g k
            (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1 hv_nin z.1 z.2).1 < M := by
        by_contra hall
        push Not at hall
        have hge := Finset.sum_le_sum hall
        linarith
      obtain ⟨z, _, hz_lt⟩ := hz_ex
      let step := algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1 hv_nin z.1 z.2
      have hcard_step : step.1.O_set.card = st.O_set.card + 1 := step.2.2.2.2
      obtain ⟨st', hst', hg⟩ := ih step.1 (by omega) hz_lt
      exact ⟨st', by omega, hg⟩

/-- Reachability along valid steps of `Algorithm 1` preserves `Extends`. -/
private theorem algExpect_ext_zero {m n d r : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ε : ℚ)
    (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    (l : Nat) (hl : l ≤ Nat.floor (ε ^ 3 * r / 32))
    (g : AlgState G f b r ε → ℚ) (P : PartialAssign n → Prop)
    (hP_mono : ∀ {σ ρ : PartialAssign n}, σ.Extends ρ → P ρ → P σ)
    (hP_zero : ∀ st : AlgState G f b r ε, P st.ρ → g st = 0)
    (k : Nat) (st : AlgState G f b r ε) (hst : P st.ρ) :
    algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl g k st = 0 := by
  induction k generalizing st with
  | zero => exact hP_zero st hst
  | succ k ih =>
      dsimp only [algExpect]
      split_ifs with hO hne
      · have hzero : ∀ v ∈ (Finset.univ \ (st.O_set ∪ st.C_set)).attach,
            (∑ z ∈ (localPreimages G f b st.ρ v.1).attach,
              algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl g k
                (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1
                  (Finset.mem_sdiff.mp v.2).2 z.1 z.2).1) /
              ((localPreimages G f b st.ρ v.1).card : ℚ) = 0 := by
          intro v _
          have hin : ∀ z ∈ (localPreimages G f b st.ρ v.1).attach,
              algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl g k
                (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1
                  (Finset.mem_sdiff.mp v.2).2 z.1 z.2).1 = 0 := by
            intro z _
            let st' := algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1
              (Finset.mem_sdiff.mp v.2).2 z.1 z.2
            exact ih st'.1 (hP_mono st'.2.1 hst)
          rw [Finset.sum_eq_zero hin, zero_div]
        rw [Finset.sum_eq_zero hzero, zero_div]
      · exact hP_zero st hst
      · exact hP_zero st hst

/-- Leaf failure indicator for clause `C` and functional form `F`: `1` iff `C` survives `st.ρ`
and `heavyWidth G f b st.ρ F (γ ^ 3) > w`. -/
noncomputable def clauseLeafFail {m n d r : Nat} {G : BipartiteGenGraph m n d}
    {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool} {ε : ℚ}
    (C : Clause (localVarCard G)) (F : FunctionalForm G C) (w : Nat) (γ : ℚ)
    (st : AlgState G f b r ε) : ℚ :=
  if clauseIsKilledBy G st.ρ C = false ∧ w < heavyWidth G f b st.ρ F (γ ^ 3) then 1 else 0

/-- Heavy-width pullback across arbitrary `Extends` into an `AlgState`: if `C` is not killed at
`st_end` and `st_end.ρ.Extends ρ`, then `heavyWidth` at threshold `γ^3` after `st_end` is at most
`heavyWidth` at threshold `γ^6 / 3` before `ρ` (whenever `2^{⌊3εΔ⌋} * γ^3 ≤ 1`). -/
theorem heavyWidth_algState_le_pullback {m n d r : Nat}
    {G : BipartiteGenGraph m n d} {f : Fin m → (Fin d → Bool) → Bool} {b : Fin m → Bool}
    {ε : ℚ} (hε0 : 0 ≤ ε) (hr : 1 ≤ r)
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    (hkd : Nat.floor (3 * ε * d) ≤ d)
    {γ : ℚ} (hγ0 : 0 < γ) (hγ3_bound : (2 ^ Nat.floor (3 * ε * d) : ℚ) * γ ^ 3 ≤ 1)
    {ρ : PartialAssign n} (st_end : AlgState G f b r ε) (hExt : st_end.ρ.Extends ρ)
    {C : Clause (localVarCard G)} (F : FunctionalForm G C)
    (hk : clauseIsKilledBy G st_end.ρ C = false) :
    heavyWidth G f b st_end.ρ F (γ ^ 3) ≤ heavyWidth G f b ρ F (γ ^ 6 / 3) := by
  refine Finset.card_le_card fun i hi => ?_
  dsimp only [heavySet] at hi ⊢
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hh_end : IsHeavyBit G f b st_end.ρ F (γ ^ 3) i := hi.2
  have hi_alive : i ∉ st_end.O_set ∪ st_end.C_set := by
    intro hi_mem
    have hsub : varsOf G i ⊆ st_end.ρ.supp := by
      rw [st_end.supp_eq]
      intro v hv
      exact rowNbr_subset_nbrSet G hi_mem ((mem_rowNbr G i v).mpr ((mem_varsOf G i v).mp hv))
    have hz := heavyHitCount_eq_zero_of_varsOf_subset f b F hsub hk
    have hpos := hh_end.1
    omega
  have h2 := alive_assigned_le_two_eps G (st_end.O_set ∪ st_end.C_set) st_end.ρ ε hε0 hr
    st_end.supp_eq st_end.rem_exp hi_alive
  have hεd : 0 ≤ ε * (d : ℚ) := mul_nonneg hε0 (Nat.cast_nonneg d)
  have hsz₂ : (st_end.ρ.supp ∩ varsOf G i).card ≤ Nat.floor (3 * ε * d) :=
    le_trans h2 (Nat.floor_mono (by linarith))
  have hh₁_pos : 0 < heavyHitCount f b ρ F i :=
    lt_of_lt_of_le hh_end.1 (heavyHitCount_le_of_extends f b hExt F i)
  refine ⟨hh₁_pos, ?_⟩
  have hp2_pos_nat : 0 < preimageCount G f b st_end.ρ i :=
    lt_of_lt_of_le hh_end.1 (heavyHitCount_le_preimageCount f b st_end.ρ F i)
  have hp2_pos : (0 : ℚ) < (preimageCount G f b st_end.ρ i : ℚ) := by exact_mod_cast hp2_pos_nat
  have hratio := heavy_bit_ratio_le_under_extension G f b hExt F hkd (hbal i) hsz₂
  have h2_ge : γ ^ 3 * (preimageCount G f b st_end.ρ i : ℚ) ≤
      (heavyHitCount f b st_end.ρ F i : ℚ) := hh_end.2
  have hmul : γ ^ 3 * (preimageCount G f b st_end.ρ i : ℚ) * (preimageCount G f b ρ i : ℚ) ≤
      3 * (2 ^ Nat.floor (3 * ε * d) : ℚ) * (heavyHitCount f b ρ F i : ℚ) *
        (preimageCount G f b st_end.ρ i : ℚ) :=
    le_trans (mul_le_mul_of_nonneg_right h2_ge (Nat.cast_nonneg _)) hratio
  have hcancel : γ ^ 3 * (preimageCount G f b ρ i : ℚ) ≤
      3 * (2 ^ Nat.floor (3 * ε * d) : ℚ) * (heavyHitCount f b ρ F i : ℚ) := by
    nlinarith [hp2_pos]
  have hcoef : (γ ^ 6 / 3) * (3 * (2 ^ Nat.floor (3 * ε * d) : ℚ)) ≤ γ ^ 3 := by
    have hmul' : (γ ^ 6 / 3) * (3 * (2 ^ Nat.floor (3 * ε * d) : ℚ)) =
        γ ^ 3 * ((2 ^ Nat.floor (3 * ε * d) : ℚ) * γ ^ 3) := by ring
    rw [hmul']
    have hγ3_nn : 0 ≤ γ ^ 3 := pow_nonneg (le_of_lt hγ0) 3
    calc γ ^ 3 * ((2 ^ Nat.floor (3 * ε * d) : ℚ) * γ ^ 3) ≤ γ ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left hγ3_bound hγ3_nn
      _ = γ ^ 3 := mul_one _
  have hstep1 : (γ ^ 6 / 3) * (3 * (2 ^ Nat.floor (3 * ε * d) : ℚ)) *
        (preimageCount G f b ρ i : ℚ) ≤
      γ ^ 3 * (preimageCount G f b ρ i : ℚ) :=
    mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
  have h3pow_pos : (0 : ℚ) < 3 * (2 ^ Nat.floor (3 * ε * d) : ℚ) := by positivity
  nlinarith [h3pow_pos]

/-- Main exponential decay bound for `algExpect` on `clauseLeafFail`. -/
theorem algExpect_clauseLeafFail_le {m n d r : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ε : ℚ)
    (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    (hnot : ¬ InNWRange G f b) (l : Nat) (hl : l ≤ Nat.floor (ε ^ 3 * r / 32))
    (C : Clause (localVarCard G)) (F : FunctionalForm G C)
    {w : Nat} (hwm : w ≤ m) {γ : ℚ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγ3_bound : (2 ^ Nat.floor (3 * ε * d) : ℚ) * γ ^ 3 ≤ 1)
    (k : Nat) (st : AlgState G f b r ε) (hk_le : st.O_set.card + k ≤ l) :
    algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl (clauseLeafFail C F w γ) k st ≤
      (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k := by
  have hkd : Nat.floor (3 * ε * d) ≤ d := by
    have hle : (3 * ε * d : ℚ) ≤ d := by
      have hd_nn : (0 : ℚ) ≤ d := Nat.cast_nonneg d
      nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
  have hq_bounds : 0 ≤ (w : ℚ) * γ ^ 6 / (3 * m) ∧ (w : ℚ) * γ ^ 6 / (3 * m) ≤ 1 := by
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
      obtain ⟨v, _⟩ := st.avail_nonempty hnot
      subst hm0
      exact Fin.elim0 v
    have hγ6_le : γ ^ 6 ≤ 1 := pow_le_one₀ (le_of_lt hγ0) hγ1
    have hw_le : (w : ℚ) ≤ m := by exact_mod_cast hwm
    have h3m_pos : (0 : ℚ) < 3 * m := by positivity
    constructor
    · positivity
    · rw [div_le_one h3m_pos]
      calc (w : ℚ) * γ ^ 6 ≤ (m : ℚ) * 1 := mul_le_mul hw_le hγ6_le (pow_nonneg (le_of_lt hγ0) 6)
            (Nat.cast_nonneg _)
        _ ≤ 3 * m := by linarith
  have h1q_nn : 0 ≤ 1 - (w : ℚ) * γ ^ 6 / (3 * m) := by linarith [hq_bounds.2]
  induction k generalizing st with
  | zero =>
      dsimp only [algExpect, clauseLeafFail, pow_zero]
      split_ifs <;> norm_num
  | succ k ih =>
      by_cases hkill : clauseIsKilledBy G st.ρ C = true
      · have h0 := algExpect_ext_zero G f b ε hε0 hε3 hd hr hexp hbal l hl (clauseLeafFail C F w γ)
          (fun ρ => clauseIsKilledBy G ρ C = true)
          (fun {σ ρ} hExt hP => by
            by_contra hne
            have hf : clauseIsKilledBy G σ C = false := Bool.eq_false_iff.mpr hne
            have hrf := clauseIsKilledBy_eq_false_of_extends G hExt hf
            rw [hrf] at hP; cases hP)
          (fun st' hP => by simp [clauseLeafFail, hP]) (k + 1) st hkill
        rw [h0]
        exact pow_nonneg h1q_nn (k + 1)
      · have hkill_f : clauseIsKilledBy G st.ρ C = false := Bool.eq_false_iff.mpr hkill
        by_cases hhw : heavyWidth G f b st.ρ F (γ ^ 6 / 3) ≤ w
        · have h0_gen : ∀ m_rem : Nat, ∀ st' : AlgState G f b r ε, st'.ρ.Extends st.ρ →
              algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl (clauseLeafFail C F w γ) m_rem st' = 0 := by
            intro m_rem
            induction m_rem with
            | zero =>
                intro st' hExt
                dsimp only [algExpect, clauseLeafFail]
                by_cases hk' : clauseIsKilledBy G st'.ρ C = false
                · have hle := le_trans (heavyWidth_algState_le_pullback (le_of_lt hε0) hr hbal hkd
                    hγ0 hγ3_bound st' hExt F hk') hhw
                  have hnot_lt : ¬ (w < heavyWidth G f b st'.ρ F (γ ^ 3)) := by omega
                  simp [hk', hnot_lt]
                · simp [hk']
            | succ m_rem ihm =>
                intro st' hExt
                dsimp only [algExpect]
                split_ifs with hO' hne'
                · have hzero : ∀ v ∈ (Finset.univ \ (st'.O_set ∪ st'.C_set)).attach,
                      (∑ z ∈ (localPreimages G f b st'.ρ v.1).attach,
                        algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl (clauseLeafFail C F w γ) m_rem
                          (algStep hε0 hε3 hd hr hexp hbal st' (lt_of_lt_of_le hO' hl) v.1
                            (Finset.mem_sdiff.mp v.2).2 z.1 z.2).1) /
                        ((localPreimages G f b st'.ρ v.1).card : ℚ) = 0 := by
                    intro v _
                    have hin : ∀ z ∈ (localPreimages G f b st'.ρ v.1).attach,
                        algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl (clauseLeafFail C F w γ) m_rem
                          (algStep hε0 hε3 hd hr hexp hbal st' (lt_of_lt_of_le hO' hl) v.1
                            (Finset.mem_sdiff.mp v.2).2 z.1 z.2).1 = 0 := by
                      intro z _
                      let nx := algStep hε0 hε3 hd hr hexp hbal st' (lt_of_lt_of_le hO' hl) v.1
                        (Finset.mem_sdiff.mp v.2).2 z.1 z.2
                      exact ihm nx.1 (PartialAssign.extends_trans nx.2.1 hExt)
                    rw [Finset.sum_eq_zero hin, zero_div]
                  rw [Finset.sum_eq_zero hzero, zero_div]
                · dsimp only [clauseLeafFail]
                  by_cases hk' : clauseIsKilledBy G st'.ρ C = false
                  · have hle := le_trans (heavyWidth_algState_le_pullback (le_of_lt hε0) hr hbal hkd
                      hγ0 hγ3_bound st' hExt F hk') hhw
                    simp [hk', show ¬ (w < heavyWidth G f b st'.ρ F (γ ^ 3)) by omega]
                  · simp [hk']
                · dsimp only [clauseLeafFail]
                  by_cases hk' : clauseIsKilledBy G st'.ρ C = false
                  · have hle := le_trans (heavyWidth_algState_le_pullback (le_of_lt hε0) hr hbal hkd
                      hγ0 hγ3_bound st' hExt F hk') hhw
                    simp [hk', show ¬ (w < heavyWidth G f b st'.ρ F (γ ^ 3)) by omega]
                  · simp [hk']
          rw [h0_gen (k + 1) st (PartialAssign.extends_refl st.ρ)]
          exact pow_nonneg h1q_nn (k + 1)
        · have hw_lt : w < heavyWidth G f b st.ρ F (γ ^ 6 / 3) := Nat.lt_of_not_ge hhw
          have hO : st.O_set.card < l := by omega
          have hne : (Finset.univ \ (st.O_set ∪ st.C_set)).Nonempty := st.avail_nonempty hnot
          let avail := Finset.univ \ (st.O_set ∪ st.C_set)
          let H := heavySet G f b st.ρ F (γ ^ 6 / 3)
          have hH_sub : H ⊆ avail := by
            intro i hi
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ _, fun hiL => ?_⟩
            have hh_i := (Finset.mem_filter.mp hi).2
            have hsub : varsOf G i ⊆ st.ρ.supp := by
              rw [st.supp_eq]
              intro v hv
              exact rowNbr_subset_nbrSet G hiL ((mem_rowNbr G i v).mpr ((mem_varsOf G i v).mp hv))
            have hz := heavyHitCount_eq_zero_of_varsOf_subset f b F hsub hkill_f
            have hpos := hh_i.1
            omega
          have hper_nonheavy : ∀ v ∈ avail.attach,
              (∑ z ∈ (localPreimages G f b st.ρ v.1).attach,
                algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl (clauseLeafFail C F w γ) k
                  (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1
                    (Finset.mem_sdiff.mp v.2).2 z.1 z.2).1) /
                ((localPreimages G f b st.ρ v.1).card : ℚ) ≤
              (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k := by
            intro v _
            have hv_nin := (Finset.mem_sdiff.mp v.2).2
            have hpre_ne := st.preimages_nonempty (le_of_lt hε0) hr hbal hv_nin
            have hpre_pos : (0 : ℚ) < ((localPreimages G f b st.ρ v.1).card : ℚ) :=
              by exact_mod_cast Finset.card_pos.mpr hpre_ne
            rw [div_le_iff₀ hpre_pos]
            calc (∑ z ∈ (localPreimages G f b st.ρ v.1).attach,
                    algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl (clauseLeafFail C F w γ) k
                      (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1 hv_nin z.1 z.2).1)
                ≤ ∑ _z ∈ (localPreimages G f b st.ρ v.1).attach,
                    (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k := by
                    refine Finset.sum_le_sum fun z _ => ?_
                    let nx := algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1 hv_nin z.1 z.2
                    exact ih nx.1 (by have := nx.2.2.2.2; omega)
              _ = (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k *
                    ((localPreimages G f b st.ρ v.1).card : ℚ) := by
                    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_comm]
          have hper_heavy : ∀ v ∈ avail.attach, v.1 ∈ H →
              (∑ z ∈ (localPreimages G f b st.ρ v.1).attach,
                algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl (clauseLeafFail C F w γ) k
                  (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1
                    (Finset.mem_sdiff.mp v.2).2 z.1 z.2).1) /
                ((localPreimages G f b st.ρ v.1).card : ℚ) ≤
              (1 - γ ^ 6 / 3) * (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k := by
            intro v _ hvH
            have hv_nin := (Finset.mem_sdiff.mp v.2).2
            have hpre_ne := st.preimages_nonempty (le_of_lt hε0) hr hbal hv_nin
            have hpre_pos : (0 : ℚ) < ((localPreimages G f b st.ρ v.1).card : ℚ) :=
              by exact_mod_cast Finset.card_pos.mpr hpre_ne
            let hits := (localPreimages G f b st.ρ v.1).filter fun z =>
              F.bagFn v.1 (localToGlobal G v.1 z) = true
            have hhits_eq : hits.card = heavyHitCount f b st.ρ F v.1 := by
              dsimp only [hits, localPreimages, heavyHitCount]
              congr 1; ext z; simp [and_assoc]
            have hterm_le : ∀ z ∈ (localPreimages G f b st.ρ v.1).attach,
                algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl (clauseLeafFail C F w γ) k
                  (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1 hv_nin z.1 z.2).1 ≤
                if z.1 ∈ hits then 0 else (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k := by
              intro z _
              let nx := algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1 hv_nin z.1 z.2
              by_cases hzh : z.1 ∈ hits
              · simp only [hzh, ↓reduceIte]
                have hbag : F.bagFn v.1 (localToGlobal G v.1 z.1) = true :=
                  (Finset.mem_filter.mp hzh).2
                have hz_loc : LocalAgrees G v.1 st.ρ z.1 :=
                  (Finset.mem_filter.mp z.2).2.1
                have hkill_mid : clauseIsKilledBy G (extendWithLocal G v.1 st.ρ z.1) C = true :=
                  killing_step_heavy_clause G F hz_loc hbag
                have hkill_nx : clauseIsKilledBy G nx.1.ρ C = true := by
                  by_contra hne'
                  have hrf := clauseIsKilledBy_eq_false_of_extends G nx.2.2.1
                    (Bool.eq_false_iff.mpr hne')
                  rw [hrf] at hkill_mid; cases hkill_mid
                have h0 := algExpect_ext_zero G f b ε hε0 hε3 hd hr hexp hbal l hl
                  (clauseLeafFail C F w γ)
                  (fun ρ => clauseIsKilledBy G ρ C = true)
                  (fun {σ ρ} hExt hP => by
                    by_contra hne'
                    have hrf := clauseIsKilledBy_eq_false_of_extends G hExt
                      (Bool.eq_false_iff.mpr hne')
                    rw [hrf] at hP; cases hP)
                  (fun st' hP => by simp [clauseLeafFail, hP]) k nx.1 hkill_nx
                exact le_of_eq h0
              · simp only [hzh, ↓reduceIte]
                exact ih nx.1 (by have := nx.2.2.2.2; omega)
            have hsum_split : (∑ z ∈ (localPreimages G f b st.ρ v.1).attach,
                if z.1 ∈ hits then (0 : ℚ) else (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k) =
                ((preimageCount G f b st.ρ v.1 : ℚ) - (heavyHitCount f b st.ρ F v.1 : ℚ)) *
                  (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k := by
              have hle_pre : hits.card ≤ (localPreimages G f b st.ρ v.1).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
              have hnot_hits : ((localPreimages G f b st.ρ v.1).filter fun z => z ∉ hits).card =
                  preimageCount G f b st.ρ v.1 - heavyHitCount f b st.ρ F v.1 := by
                have hc := Finset.card_filter_add_card_filter_not
                  (s := localPreimages G f b st.ρ v.1) (p := fun z => z ∈ hits)
                have heq1 : (localPreimages G f b st.ρ v.1).filter (fun z => z ∈ hits) = hits := by
                  ext z; simp only [hits, Finset.mem_filter]; constructor <;> intro h
                  · exact h.2
                  · exact ⟨h.1, h⟩
                rw [heq1, hhits_eq, card_localPreimages] at hc
                omega
              have hsum_a := Finset.sum_attach (localPreimages G f b st.ρ v.1)
                (fun z => if z ∈ hits then (0 : ℚ) else (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k)
              rw [hsum_a, Finset.sum_ite, Finset.sum_const_zero, zero_add,
                Finset.sum_const, nsmul_eq_mul, hnot_hits]
              have hsub_q : ((preimageCount G f b st.ρ v.1 - heavyHitCount f b st.ρ F v.1 : Nat) : ℚ) =
                  (preimageCount G f b st.ρ v.1 : ℚ) - (heavyHitCount f b st.ρ F v.1 : ℚ) := by
                rw [Nat.cast_sub (by rw [← hhits_eq]; exact hle_pre)]
              rw [hsub_q]
            have hh_v := (Finset.mem_filter.mp hvH).2.2
            have hsum_le := Finset.sum_le_sum hterm_le
            rw [hsum_split] at hsum_le
            have hfrac : ((preimageCount G f b st.ρ v.1 : ℚ) - (heavyHitCount f b st.ρ F v.1 : ℚ)) ≤
                (1 - γ ^ 6 / 3) * (preimageCount G f b st.ρ v.1 : ℚ) := by linarith
            have hmul := mul_le_mul_of_nonneg_right hfrac (pow_nonneg h1q_nn k)
            rw [div_le_iff₀ hpre_pos]
            calc _ ≤ ((preimageCount G f b st.ρ v.1 : ℚ) - (heavyHitCount f b st.ρ F v.1 : ℚ)) *
                    (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k := hsum_le
              _ ≤ (1 - γ ^ 6 / 3) * (preimageCount G f b st.ρ v.1 : ℚ) *
                    (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k := hmul
              _ = (1 - γ ^ 6 / 3) * (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k *
                    ((localPreimages G f b st.ρ v.1).card : ℚ) := by
                    rw [card_localPreimages]; ring
          dsimp only [algExpect]
          simp only [hO, hne, ↓reduceDIte, ↓reduceIte]
          let gAvg : Fin m → ℚ := fun v =>
            (∑ z ∈ (localPreimages G f b st.ρ v).attach,
              if hv : v ∈ avail then
                algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl (clauseLeafFail C F w γ) k
                  (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v
                    (Finset.mem_sdiff.mp hv).2 z.1 z.2).1
              else 0) / ((localPreimages G f b st.ρ v).card : ℚ)
          have hsum_eq : (∑ v ∈ avail.attach,
              (∑ z ∈ (localPreimages G f b st.ρ v.1).attach,
                algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl (clauseLeafFail C F w γ) k
                  (algStep hε0 hε3 hd hr hexp hbal st (lt_of_lt_of_le hO hl) v.1
                    (Finset.mem_sdiff.mp v.2).2 z.1 z.2).1) /
                ((localPreimages G f b st.ρ v.1).card : ℚ)) =
              ∑ v ∈ avail, gAvg v := by
            rw [← Finset.sum_attach avail gAvg]
            refine Finset.sum_congr rfl fun v _ => ?_
            dsimp only [gAvg]
            congr 1
            refine Finset.sum_congr rfl fun z _ => ?_
            simp only [v.2, ↓reduceDIte]
          have hgAvg_H : ∀ v ∈ H, gAvg v ≤ (1 - γ ^ 6 / 3) * (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k := by
            intro v hvH
            have hvA := hH_sub hvH
            have h1 := hper_heavy ⟨v, hvA⟩ (Finset.mem_attach avail _) hvH
            simpa [gAvg, hvA] using h1
          have hgAvg_nH : ∀ v ∈ avail \ H, gAvg v ≤ (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k := by
            intro v hv_diff
            have hvA := (Finset.mem_sdiff.mp hv_diff).1
            have h1 := hper_nonheavy ⟨v, hvA⟩ (Finset.mem_attach avail _)
            simpa [gAvg, hvA] using h1
          have hsplit_av : ∑ v ∈ avail, gAvg v =
              (∑ v ∈ H, gAvg v) + ∑ v ∈ avail \ H, gAvg v := by
            rw [← Finset.sum_sdiff hH_sub, add_comm]
          have htot_le : ∑ v ∈ avail, gAvg v ≤
              ((avail.card : ℚ) - (H.card : ℚ) * (γ ^ 6 / 3)) *
                (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k := by
            rw [hsplit_av]
            have hs1 : ∑ v ∈ H, gAvg v ≤
                (H.card : ℚ) * ((1 - γ ^ 6 / 3) * (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k) := by
              calc ∑ v ∈ H, gAvg v
                  ≤ ∑ _v ∈ H, ((1 - γ ^ 6 / 3) * (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k) :=
                    Finset.sum_le_sum hgAvg_H
                _ = (H.card : ℚ) * ((1 - γ ^ 6 / 3) * (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
            have hs2 : ∑ v ∈ avail \ H, gAvg v ≤
                ((avail \ H).card : ℚ) * (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k := by
              calc ∑ v ∈ avail \ H, gAvg v
                  ≤ ∑ _v ∈ avail \ H, (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k :=
                    Finset.sum_le_sum hgAvg_nH
                _ = ((avail \ H).card : ℚ) * (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k := by
                    rw [Finset.sum_const, nsmul_eq_mul]
            have hdiff_c : ((avail \ H).card : ℚ) = (avail.card : ℚ) - (H.card : ℚ) := by
              rw [Finset.card_sdiff_of_subset hH_sub, Nat.cast_sub (Finset.card_le_card hH_sub)]
            rw [hdiff_c] at hs2
            linarith
          have hav_pos : (0 : ℚ) < (avail.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hne
          have hav_le_m : (avail.card : ℚ) ≤ (m : ℚ) := by
            have h1 : avail.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ avail
            rw [Finset.card_univ, Fintype.card_fin] at h1
            exact_mod_cast h1
          have hH_ge_w : (w : ℚ) ≤ (H.card : ℚ) := by exact_mod_cast le_of_lt hw_lt
          have hγ6_nn : 0 ≤ γ ^ 6 / 3 := by positivity
          have hcoef_le : ((avail.card : ℚ) - (H.card : ℚ) * (γ ^ 6 / 3)) / (avail.card : ℚ) ≤
              1 - (w : ℚ) * γ ^ 6 / (3 * m) := by
            have hm_pos : (0 : ℚ) < (m : ℚ) := lt_of_lt_of_le hav_pos hav_le_m
            have hdiv : (H.card : ℚ) * (γ ^ 6 / 3) / (avail.card : ℚ) ≥
                (w : ℚ) * (γ ^ 6 / 3) / m := by
              have h1 : (w : ℚ) * (γ ^ 6 / 3) ≤ (H.card : ℚ) * (γ ^ 6 / 3) :=
                mul_le_mul_of_nonneg_right hH_ge_w hγ6_nn
              have h2 : (H.card : ℚ) * (γ ^ 6 / 3) / m ≤
                  (H.card : ℚ) * (γ ^ 6 / 3) / (avail.card : ℚ) :=
                div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hγ6_nn) hav_pos hav_le_m
              have h3 : (w : ℚ) * (γ ^ 6 / 3) / m ≤ (H.card : ℚ) * (γ ^ 6 / 3) / m :=
                div_le_div_of_nonneg_right h1 (le_of_lt hm_pos)
              linarith
            have hsub_eq : ((avail.card : ℚ) - (H.card : ℚ) * (γ ^ 6 / 3)) / (avail.card : ℚ) =
                1 - (H.card : ℚ) * (γ ^ 6 / 3) / (avail.card : ℚ) := by
              field_simp
            have hwm_eq : (w : ℚ) * (γ ^ 6 / 3) / m = (w : ℚ) * γ ^ 6 / (3 * m) := by ring
            linarith
          rw [hsum_eq, div_le_iff₀ hav_pos]
          calc ∑ v ∈ avail, gAvg v
              ≤ ((avail.card : ℚ) - (H.card : ℚ) * (γ ^ 6 / 3)) *
                  (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k := htot_le
            _ = (((avail.card : ℚ) - (H.card : ℚ) * (γ ^ 6 / 3)) / (avail.card : ℚ)) *
                  (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k * (avail.card : ℚ) := by
                  field_simp
            _ ≤ (1 - (w : ℚ) * γ ^ 6 / (3 * m)) *
                  (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ k * (avail.card : ℚ) := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hcoef_le (pow_nonneg h1q_nn k)) (le_of_lt hav_pos)
            _ = (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ (k + 1) * (avail.card : ℚ) := by
                  rw [← pow_succ' _ k]

private theorem heavyWidth_canonical_congr {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (ρ : PartialAssign n)
    {c₁ c₂ : Clause (localVarCard G)} (hc : c₁ = c₂) (η : ℚ) :
    heavyWidth G f b ρ (FunctionalForm.canonical G c₁) η =
      heavyWidth G f b ρ (FunctionalForm.canonical G c₂) η := by
  subst hc; rfl

/-- **`Theorem 23` (`selfReduction_low_heavyWidth_of_small_proof`):**
If `G` is `(r, Δ, (1 - ε)Δ)`-boundary expanding (`0 < ε < 1/3`, `1 ≤ Δ`, `1 ≤ r`), `f` is
`(1/4, ⌊3εΔ⌋)`-balanced, `0 < γ ≤ 1` satisfies `2^{⌊3εΔ⌋} * γ^3 ≤ 1`, and `π` is a
`DAGResProof (prgCNF G f b)` of size `s < exp(⌊ε^3 r / 32⌋ * w * γ^6 / (3 m))`, then there exists
a `SelfReduction G f b r ε` and a restricted proof `π'` of size `≤ π.size` having `γ^3`-heavy
width at most `w`. -/
theorem selfReduction_low_heavyWidth_of_small_proof {m n d r : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (ε : ℚ) (hε0 : 0 < ε) (hε3 : 3 * ε < 1) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hexp : IsSubBoundaryExpander G ∅ ∅ r ((1 - ε) * d))
    (hbal : ∀ i : Fin m, IsBalancedPred (f i) (1 / 4 : ℚ) (Nat.floor (3 * ε * d)))
    (γ : ℚ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγ3_bound : (2 ^ Nat.floor (3 * ε * d) : ℚ) * γ ^ 3 ≤ 1)
    (w : Nat) (π : DAGResProof (prgCNF G f b))
    (hsize : (π.size : ℝ) <
      Real.exp ((Nat.floor (ε ^ 3 * r / 32) : ℝ) * (w : ℝ) * (γ : ℝ) ^ 6 / (3 * m))) :
    ∃ sr : SelfReduction G f b r ε,
      ∃ π' : DAGResProof (prgCNFRestricted G f b sr.L_ρ sr.ρ),
        π'.size ≤ π.size ∧ HasProofHeavyWidth G f b sr.ρ π' (γ ^ 3) w := by
  have hunsat : (prgCNF G f b).Unsatisfiable :=
    PNP.DAGResolutionWidthSize.dagRes_sound π
  have hnot : ¬ InNWRange G f b := (prgCNF_unsat_iff G f b).mp hunsat
  by_cases hwm : m ≤ w
  · obtain ⟨sr, _⟩ := selfReduction_exists G f b ε hε0 hε3 hd hr hexp hbal hnot
    have hsat' : ∀ i ∈ sr.L_ρ, varsOf G i ⊆ sr.ρ.supp ∧
        ∀ x : Assignment n, sr.ρ.Agrees x → nwRowEval G f x i = b i := fun i hi =>
      ⟨fun v hv => by
        rw [sr.supp_eq]
        exact rowNbr_subset_nbrSet G hi ((mem_rowNbr G i v).mpr ((mem_varsOf G i v).mp hv)),
        sr.sat i hi⟩
    obtain ⟨π', hπ'_sz, _⟩ := restrict_prgDAGResProof G f b sr.L_ρ sr.ρ hsat' π
    refine ⟨sr, π', hπ'_sz, fun s _ => ⟨FunctionalForm.canonical G s.clause, ?_⟩⟩
    calc heavyWidth G f b sr.ρ (FunctionalForm.canonical G s.clause) (γ ^ 3)
        ≤ m := by
          dsimp only [heavyWidth, heavySet]
          exact le_trans (Finset.card_filter_le _ _) (by simp)
      _ ≤ w := hwm
  · have hwm_lt : w < m := Nat.lt_of_not_ge hwm
    have hm_pos : 1 ≤ m := by omega
    let l := Nat.floor (ε ^ 3 * r / 32)
    let hl : l ≤ Nat.floor (ε ^ 3 * r / 32) := le_refl l
    let st₀ := AlgState.init G f b r ε (le_of_lt hε0) hexp
    let leafTotal (st : AlgState G f b r ε) : ℚ :=
      ∑ idx ∈ (Finset.range π.steps.length).attach,
        clauseLeafFail (π.steps[idx.1]'(Finset.mem_range.mp idx.2)).clause
          (FunctionalForm.canonical G _) w γ st
    have hexp_bound : algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl leafTotal l st₀ < 1 := by
      have hlin := algExpect_sum (Finset.range π.steps.length).attach G f b ε hε0 hε3 hd hr hexp
        hbal l hl (fun idx st =>
          clauseLeafFail (π.steps[idx.1]'(Finset.mem_range.mp idx.2)).clause
            (FunctionalForm.canonical G _) w γ st) l st₀
      dsimp only [leafTotal]
      rw [hlin]
      have hterm_le : ∀ idx ∈ (Finset.range π.steps.length).attach,
          algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl
            (clauseLeafFail (π.steps[idx.1]'(Finset.mem_range.mp idx.2)).clause
              (FunctionalForm.canonical G _) w γ) l st₀ ≤
            (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ l := by
        intro idx _
        exact algExpect_clauseLeafFail_le G f b ε hε0 hε3 hd hr hexp hbal hnot l hl _ _
          (le_of_lt hwm_lt) hγ0 hγ1 hγ3_bound l st₀ (by simp [st₀, AlgState.init])
      have hsum_q : ∑ idx ∈ (Finset.range π.steps.length).attach,
          algExpect G f b ε hε0 hε3 hd hr hexp hbal l hl
            (clauseLeafFail (π.steps[idx.1]'(Finset.mem_range.mp idx.2)).clause
              (FunctionalForm.canonical G _) w γ) l st₀ ≤
          (π.size : ℚ) * (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ l := by
        calc _ ≤ ∑ _idx ∈ (Finset.range π.steps.length).attach,
                (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ l := Finset.sum_le_sum hterm_le
          _ = (π.size : ℚ) * (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ l := by
              rw [Finset.sum_const, Finset.card_attach, Finset.card_range, nsmul_eq_mul]
              rfl
      have hreal_lt : ((π.size : ℚ) * (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ l : ℝ) < 1 := by
        let q : ℝ := (w : ℝ) * (γ : ℝ) ^ 6 / (3 * m)
        have h1q_le : (1 - q) ≤ Real.exp (-q) := by
          linarith [Real.add_one_le_exp (-q)]
        have hq_le1 : q ≤ 1 := by
          have hγ6_le : (γ : ℝ) ^ 6 ≤ 1 := by exact_mod_cast pow_le_one₀ (le_of_lt hγ0) hγ1
          have hw_le : (w : ℝ) ≤ m := by exact_mod_cast (le_of_lt hwm_lt)
          have h3m_pos : (0 : ℝ) < 3 * m := by positivity
          rw [div_le_one h3m_pos]
          calc (w : ℝ) * (γ : ℝ) ^ 6 ≤ (m : ℝ) * 1 :=
                mul_le_mul hw_le hγ6_le (pow_nonneg (by exact_mod_cast le_of_lt hγ0) 6)
                  (Nat.cast_nonneg _)
            _ ≤ 3 * m := by linarith
        have h1q_nn : 0 ≤ 1 - q := by linarith
        have hpow_le : (1 - q) ^ l ≤ (Real.exp (-q)) ^ l := pow_le_pow_left₀ h1q_nn h1q_le l
        rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg] at hpow_le
        have hexp_pos : 0 < Real.exp ((l : ℝ) * q) := Real.exp_pos _
        have hlq_eq : (l : ℝ) * q =
            (Nat.floor (ε ^ 3 * r / 32) : ℝ) * (w : ℝ) * (γ : ℝ) ^ 6 / (3 * m) := by
          dsimp only [l, q]; ring
        rw [hlq_eq] at hpow_le
        have hmul_lt : (π.size : ℝ) * (Real.exp ((Nat.floor (ε ^ 3 * r / 32) : ℝ) *
            (w : ℝ) * (γ : ℝ) ^ 6 / (3 * m)))⁻¹ < 1 := by
          rw [← div_eq_mul_inv, div_lt_one (by rw [← hlq_eq]; exact hexp_pos)]
          exact hsize
        have hpi_nn : (0 : ℝ) ≤ π.size := Nat.cast_nonneg _
        have hcmp : ((π.size : ℚ) * (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ l : ℝ) =
            (π.size : ℝ) * (1 - q) ^ l := by
          push_cast; dsimp only [q]
        rw [hcmp]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le hpi_nn) hmul_lt
      have hq_lt : (π.size : ℚ) * (1 - (w : ℚ) * γ ^ 6 / (3 * m)) ^ l < 1 := by exact_mod_cast hreal_lt
      exact lt_of_le_of_lt hsum_q hq_lt
    obtain ⟨st_fin, hcard_fin, hlt1⟩ := exists_state_of_algExpect_lt G f b ε hε0 hε3 hd hr hexp
      hbal hnot l hl leafTotal 1 l st₀ (by simp [st₀, AlgState.init]) hexp_bound
    have hO_eq_l : st_fin.O_set.card = l := by
      rw [hcard_fin]; simp [st₀, AlgState.init]
    have hO_le : (st_fin.O_set.card : ℚ) ≤ ε ^ 3 * r / 32 := by
      rw [hO_eq_l]
      exact Nat.floor_le (by positivity : (0 : ℚ) ≤ ε ^ 3 * r / 32)
    let sr := st_fin.toSelfReduction (le_of_lt hε0) (by linarith) hO_le
    have hsat' : ∀ i ∈ sr.L_ρ, varsOf G i ⊆ sr.ρ.supp ∧
        ∀ x : Assignment n, sr.ρ.Agrees x → nwRowEval G f x i = b i := fun i hi =>
      ⟨fun v hv => by
        rw [sr.supp_eq]
        exact rowNbr_subset_nbrSet G hi ((mem_rowNbr G i v).mpr ((mem_varsOf G i v).mp hv)),
        sr.sat i hi⟩
    obtain ⟨π', hπ'_sz, hπ'_steps⟩ := restrict_prgDAGResProof G f b sr.L_ρ sr.ρ hsat' π
    refine ⟨sr, π', hπ'_sz, fun s' hs' => ?_⟩
    obtain ⟨s, hs_mem, hkill_s, hs'_eq⟩ := hπ'_steps s' hs'
    obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hs_mem
    have hkill_idx : clauseIsKilledBy G st_fin.ρ (π.steps[idx]'hidx_lt).clause = false :=
      hget ▸ hkill_s
    let F_idx := FunctionalForm.canonical G (π.steps[idx]'hidx_lt).clause
    have hzero_term : clauseLeafFail (π.steps[idx]'hidx_lt).clause F_idx w γ st_fin = 0 := by
      have hnonneg : ∀ j ∈ (Finset.range π.steps.length).attach,
          0 ≤ clauseLeafFail (π.steps[j.1]'(Finset.mem_range.mp j.2)).clause
            (FunctionalForm.canonical G _) w γ st_fin := by
        intro j _; dsimp only [clauseLeafFail]; split_ifs <;> norm_num
      have hj_le : clauseLeafFail (π.steps[idx]'hidx_lt).clause F_idx w γ st_fin ≤
          leafTotal st_fin := by
        exact Finset.single_le_sum hnonneg (Finset.mem_attach _ ⟨idx, Finset.mem_range.mpr hidx_lt⟩)
      have hlt_j : clauseLeafFail (π.steps[idx]'hidx_lt).clause F_idx w γ st_fin < 1 :=
        lt_of_le_of_lt hj_le hlt1
      dsimp only [clauseLeafFail] at hlt_j ⊢
      split_ifs at hlt_j ⊢ with hc
      · exfalso; linarith
      · rfl
    have hw_le_idx : heavyWidth G f b sr.ρ F_idx (γ ^ 3) ≤ w := by
      dsimp only [clauseLeafFail] at hzero_term
      have hsr_rho : sr.ρ = st_fin.ρ := rfl
      rw [hsr_rho]
      by_contra hgt
      have hlt_w : w < heavyWidth G f b st_fin.ρ F_idx (γ ^ 3) := Nat.lt_of_not_ge hgt
      simp only [hkill_idx, hlt_w, and_self, ↓reduceIte] at hzero_term
      norm_num at hzero_term
    let F := FunctionalForm.canonical G s.clause
    have hw_le_s : heavyWidth G f b sr.ρ F (γ ^ 3) ≤ w := by
      rw [heavyWidth_canonical_congr G f b sr.ρ (congrArg DAGResStep.clause hget).symm (γ ^ 3)]
      exact hw_le_idx
    let F_sub := F.restrict sr.ρ
    let F' : FunctionalForm G s'.clause := {
      bag := fun i => F_sub.bag i
      bag_sub_clause := fun i l hl => by rw [hs'_eq]; exact F_sub.bag_sub_clause i l hl
      bag_local := F_sub.bag_local
      clause_covered := fun l hl => F_sub.clause_covered l (by rw [← hs'_eq]; exact hl)
    }
    have hhw_eq : heavyWidth G f b sr.ρ F' (γ ^ 3) = heavyWidth G f b sr.ρ F (γ ^ 3) := by
      have h1 : heavyWidth G f b sr.ρ F' (γ ^ 3) = heavyWidth G f b sr.ρ F_sub (γ ^ 3) := by
        dsimp only [heavyWidth, heavySet, IsHeavyBit, heavyHitCount, FunctionalForm.bagFn, F']
        rfl
      rw [h1]
      exact heavyWidth_restrict G f b sr.ρ F (γ ^ 3)
    exact ⟨F', by rw [hhw_eq]; exact hw_le_s⟩

end PNP.SokolovHeavyWidthSelfReductionCore
