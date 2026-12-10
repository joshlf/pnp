/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BBCMWQuantumQueryPolyCore
import PNP.AB23SpectralAdversaryAndPolyDegCore
import PNP.AB23TripartiteShiftFourierIsometryCore

/-!
# Exponential Separation Between Exact Polynomial Degree and Quantum Query Complexity (`AB '23`)

This module completes the zero-black-box proof of Sections 4.6–4.7, `Claim 13`, `Theorem 8`,
`Theorem 1`, and `Corollary 2` of Andris Ambainis and Aleksandrs Belovs, *"An Exponential Separation
Between Quantum Query Complexity and the Polynomial Degree"*, *38th Computational Complexity
Conference (CCC 2023)*, LIPIcs Vol. 264, Art. 24, pp. 24:1–24:13
(`https://doi.org/10.4230/LIPIcs.CCC.2023.24`; journal version *Computational Complexity* 34,
2025, `https://doi.org/10.1007/s00037-025-00277-4`).

## Main Results

1. **Weight Schedule `α(μ, S)` & `Claim 13` (`Section 1`):**
   - `ab23Alpha n μ S = (1 / n) · max(n^{1/3} - |S|, 0)` on `μ`-good subsets `S`.
   - `sum_sq_ab23Alpha_empty` & `sum_sq_ab23Alpha_le`: exact norm `‖α‖ = n^{1/3}` attained at `S = ∅`.
   - `sum_sq_partial_alpha_le_two`: explicit constant bound `∑_μ (∂_j α(μ, S))^2 ≤ 2` (`‖∂_j α‖ ≤ √2`)
     for every `n ≥ 1` (covering both perfect cubes and non-cube integers).
2. **Adversary Matrix `Γ = G(α)[[P, N]]`, Uniform Test-Vector Bound, & Rational Constants (`Section 2`):**
   - `advMat_delta_opNormQuad_le`: `opNormQuad (Δ_j ∘ Γ) ≤ 2 √2` for all `j : Fin (3 * n)`.
   - `advMat_uniform_inner_ge`: `u_Pᵀ Γ u_N ≥ (3 / 4 - 1 / √3) · n^{1/3}` and hence
     `opNormQuad Γ ≥ (3 / 4 - 1 / √3) · n^{1/3}`.
   - `ab23_rational_constant_gt`: exact rational-square verification showing
     `(1 - 2 √(2 / 9)) · (3 / 4 - 1 / √3) / (4 √2) > 1 / 600`.
3. **`Theorem 8`, `Theorem 1`, & `Corollary 2` (`Section 3`):**
   - `tripartiteShift_quantum_query_lb` (**Theorem 8**): for all `n ≥ 1`, `q ≥ 4 n^3`, and any
     right-hand sides `r`, every bounded-error (`ε = 1 / 3`) quantum query algorithm solving the
     tripartite shift problem requires strictly more than `n^{1/3} / 600` queries.
   - `ab23_thm1_alphabet_deg9_vs_quantum_n_cuberoot` (**Theorem 1**): for all `n ≥ 2` and
     `q ≥ n^12`, there exists a partial function over `(ZMod q)^{3n}` with exact indicator degree
     `≤ 9` and bounded-error quantum query complexity `> n^{1/3} / 600`.
   - `ab23_cor2_boolean_exponential_deg_vs_quantum_query_sep` & `ab23_cor2_unbounded_family`
     (**Corollary 2**): directly against `PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm` (for both
     `phaseOracle` and `xorOracle`), an explicit unbounded family of partial Boolean functions on
     `N = 3 n ℓ` bits (`ℓ = ⌈log₂(n^12)⌉`) satisfying
     `PartialExactDegLe f̃ (9 ℓ)` with `9 ℓ < 108 log₂ N`, while every `(1 / 3)`-error quantum query
     algorithm requires `T > (N / (36 log₂ N))^{1/3} / 600` queries (zero `log q` loss via the
     Boolean bit-mask sign-conjugation bound).
-/

set_option autoImplicit false

namespace PNP.AB23QuantumQueryVsExactDegreeTheorem

open scoped BigOperators
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore (bitVal QueryAlgorithm)
open PNP.AB23SpectralAdversaryAndPolyDegCore (PartialExactDegLe AlphabetExactDegLe
  decodeAssign decodeAssignEquiv bitsEquivZMod partialExactDegLe_decodeAssign
  opNormQuad opNormQuad_nonneg abs_bilin_le_opNormQuad abs_bilin_le_opNormQuad_of_unit
  opNormQuad_submatrix_le opNormQuad_equiv opNormQuad_congr deltaMask opNormQuad_delta_le_two_mul
  opNormQuad_boolBit_le_symbol AlphaQueryAlgorithm hls07_alpha_spectral_adversary_lb
  IsStandardOracle hls07_spectral_adversary_query_lb ComputesPartialBoundedError PartialStdQ2Le)
open PNP.AB23TripartiteShiftFourierIsometryCore (varA varB varC varA_injective varB_injective
  varC_injective TriRHS satCount thresholdSatFn IsGoodRHS exists_good_rhs_lt_four_mul_n
  thresholdSat_exactDeg_le_nine thresholdSat_bool_exactDeg_le_nine_mul
  shiftAdd shiftSub shiftSub_shiftAdd shiftAdd_shiftSub shiftAdd_eq_iff shiftAdd_eq_iff_right
  matchingTriple matchingVarEquiv tripleOfVar matchingVarEquiv_varA matchingVarEquiv_varB
  matchingVarEquiv_varC negFinset ptildeMuFinset posMuFinset posFinset tripartiteShiftFn
  posMuFinset_subset_ptildeMu tripartiteShiftFn_subpromise card_ptildeMu
  card_neg_ge_three_quarters card_pos_ge_three_quarters sliceSet IsGoodFor isGoodFor_empty
  isGoodFor_subset piSet pi0 psiMu sum_psiMu_eq_zero_of_ne_empty Ptilde goodCoeff matG matG_add
  partialAlpha opNormQuad_matG_le matG_delta_eq_partialAlpha)

/-! ## Section 1: Weight Schedule `α(μ, S)` and `Claim 13` -/

section Claim13

/-- Real cube root `n^{1/3}` for a natural number `n`. -/
noncomputable def cbrtNat (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((1 : ℝ) / 3)

/-- `cbrtNat n > 0` for `n ≥ 1`. -/
theorem cbrtNat_pos {n : ℕ} (hn : 1 ≤ n) : 0 < cbrtNat n := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact Real.rpow_pos_of_pos hn' _

/-- `cbrtNat n ^ 3 = n` for every natural number `n`. -/
theorem cbrtNat_cube (n : ℕ) : cbrtNat n ^ 3 = (n : ℝ) := by
  unfold cbrtNat
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

/-- Explicit weight schedule `α(μ, S) = (1 / n) · max(n^{1/3} - |S|, 0)` on `μ`-good subsets `S`
(`AB '23` Eq. 22). -/
noncomputable def ab23Alpha (n : ℕ) (μ : Fin n × Fin n) (S : Finset (Fin (3 * n))) : ℝ :=
  if IsGoodFor μ S then (1 / (n : ℝ)) * max (cbrtNat n - (S.card : ℝ)) 0 else 0

/-- At `S = ∅`, `∑_μ (goodCoeff (ab23Alpha n) μ ∅)^2 = n^{2/3}` (`‖α‖ = n^{1/3}` is attained). -/
theorem sum_sq_ab23Alpha_empty {n : ℕ} (hn : 1 ≤ n) :
    ∑ μ : Fin n × Fin n, goodCoeff (ab23Alpha n) μ ∅ ^ 2 = cbrtNat n ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ μ : Fin n × Fin n,
      goodCoeff (ab23Alpha n) μ ∅ ^ 2 = (cbrtNat n / (n : ℝ)) ^ 2 := fun μ => by
    unfold goodCoeff ab23Alpha
    have hg : IsGoodFor μ ∅ := isGoodFor_empty μ
    have hc_nn : 0 ≤ cbrtNat n := (cbrtNat_pos hn).le
    simp only [hg, ↓reduceIte, Finset.card_empty, Nat.cast_zero, sub_zero, max_eq_left hc_nn]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  field_simp [hn_pos.ne']

/-- For every `S ⊆ Fin (3 * n)`, `∑_μ (goodCoeff (ab23Alpha n) μ S)^2 ≤ n^{2/3}`. -/
theorem sum_sq_ab23Alpha_le {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (3 * n))) :
    ∑ μ : Fin n × Fin n, goodCoeff (ab23Alpha n) μ S ^ 2 ≤ cbrtNat n ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc_nn : 0 ≤ cbrtNat n := (cbrtNat_pos hn).le
  have hterm : ∀ μ : Fin n × Fin n,
      goodCoeff (ab23Alpha n) μ S ^ 2 ≤ (cbrtNat n / (n : ℝ)) ^ 2 := fun μ => by
    unfold goodCoeff ab23Alpha
    by_cases hg : IsGoodFor μ S
    · simp only [hg, ↓reduceIte]
      have h1 : 0 ≤ max (cbrtNat n - (S.card : ℝ)) 0 := le_max_right _ _
      have h2 : max (cbrtNat n - (S.card : ℝ)) 0 ≤ cbrtNat n :=
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) S.card]) hc_nn
      have h3 : (1 / (n : ℝ)) * max (cbrtNat n - (S.card : ℝ)) 0 ≤ cbrtNat n / (n : ℝ) := by
        rw [one_div, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : 0 ≤ (1 / (n : ℝ)) * max (cbrtNat n - (S.card : ℝ)) 0 :=
        mul_nonneg (by positivity) h1
      nlinarith
    · simp only [hg, ↓reduceIte, zero_pow two_ne_zero]
      exact sq_nonneg _
  calc ∑ μ : Fin n × Fin n, goodCoeff (ab23Alpha n) μ S ^ 2
      ≤ ∑ _μ : Fin n × Fin n, (cbrtNat n / (n : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun μ _ => hterm μ
    _ = ((n : ℝ) * (n : ℝ)) * (cbrtNat n / (n : ℝ)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
    _ = cbrtNat n ^ 2 := by field_simp [hn_pos.ne']

/-- Helper: decomposing any coordinate `v : Fin (3 * n)` into part `A`, `B`, or `C`. -/
private theorem exists_var_part {n : ℕ} (v : Fin (3 * n)) :
    (∃ a : Fin n, v = varA a) ∨ (∃ b : Fin n, v = varB b) ∨ (∃ c : Fin n, v = varC c) := by
  by_cases h1 : v.val < n
  · exact Or.inl ⟨⟨v.val, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : v.val < 2 * n
    · refine Or.inr (Or.inl ⟨⟨v.val - n, by omega⟩, Fin.ext ?_⟩)
      dsimp only [varB]; omega
    · refine Or.inr (Or.inr ⟨⟨v.val - 2 * n, by omega⟩, Fin.ext ?_⟩)
      dsimp only [varC]; omega

/-- For any two distinct coordinates `v ≠ j` in `Fin (3 * n)`, at most `n` shifted tripartite
matchings `μ : Fin n × Fin n` place `v` and `j` into the same triple. -/
theorem card_matchings_same_triple_le {n : ℕ} {v j : Fin (3 * n)} (hne : v ≠ j) :
    (Finset.univ.filter fun μ : Fin n × Fin n => tripleOfVar μ v = tripleOfVar μ j).card ≤ n := by
  have hsub_inj : ∀ (s a b : Fin n), shiftSub a s = shiftSub b s → a = b := fun s a b h => by
    have := congrArg (fun x => shiftAdd x s) h
    simpa [shiftAdd_shiftSub] using this
  have hcard_img : ∀ (g : Fin n → Fin n × Fin n),
      (Finset.univ.filter fun μ : Fin n × Fin n => tripleOfVar μ v = tripleOfVar μ j) ⊆
        Finset.univ.image g →
      (Finset.univ.filter fun μ : Fin n × Fin n => tripleOfVar μ v = tripleOfVar μ j).card ≤ n := by
    intro g hsub
    calc (Finset.univ.filter fun μ : Fin n × Fin n => tripleOfVar μ v = tripleOfVar μ j).card
        ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  rcases exists_var_part v with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ | ⟨c₁, rfl⟩ <;>
    rcases exists_var_part j with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩ | ⟨c₂, rfl⟩
  · -- A, A
    have h0 : (Finset.univ.filter fun μ : Fin n × Fin n =>
        tripleOfVar μ (varA a₁) = tripleOfVar μ (varA a₂)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro μ _ heq
      simp only [tripleOfVar, matchingVarEquiv_varA] at heq
      exact hne (congrArg varA heq)
    rw [h0, Finset.card_empty]; exact Nat.zero_le n
  · -- A, B
    refine hcard_img (fun t => (shiftSub b₂ a₁, t)) fun μ hμ => ?_
    have heq := (Finset.mem_filter.mp hμ).2
    simp only [tripleOfVar, matchingVarEquiv_varA, matchingVarEquiv_varB] at heq
    have hs : μ.1 = shiftSub b₂ a₁ := (shiftAdd_eq_iff_right a₁ μ.1 b₂).mp
      ((shiftAdd_eq_iff a₁ μ.1 b₂).mpr heq)
    exact Finset.mem_image.mpr ⟨μ.2, Finset.mem_univ _, Prod.ext hs.symm rfl⟩
  · -- A, C
    refine hcard_img (fun s => (s, shiftSub c₂ a₁)) fun μ hμ => ?_
    have heq := (Finset.mem_filter.mp hμ).2
    simp only [tripleOfVar, matchingVarEquiv_varA, matchingVarEquiv_varC] at heq
    have ht : μ.2 = shiftSub c₂ a₁ := (shiftAdd_eq_iff_right a₁ μ.2 c₂).mp
      ((shiftAdd_eq_iff a₁ μ.2 c₂).mpr heq)
    exact Finset.mem_image.mpr ⟨μ.1, Finset.mem_univ _, Prod.ext rfl ht.symm⟩
  · -- B, A
    refine hcard_img (fun t => (shiftSub b₁ a₂, t)) fun μ hμ => ?_
    have heq := (Finset.mem_filter.mp hμ).2
    simp only [tripleOfVar, matchingVarEquiv_varA, matchingVarEquiv_varB] at heq
    have hs : μ.1 = shiftSub b₁ a₂ := (shiftAdd_eq_iff_right a₂ μ.1 b₁).mp
      ((shiftAdd_eq_iff a₂ μ.1 b₁).mpr heq.symm)
    exact Finset.mem_image.mpr ⟨μ.2, Finset.mem_univ _, Prod.ext hs.symm rfl⟩
  · -- B, B
    have h0 : (Finset.univ.filter fun μ : Fin n × Fin n =>
        tripleOfVar μ (varB b₁) = tripleOfVar μ (varB b₂)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro μ _ heq
      simp only [tripleOfVar, matchingVarEquiv_varB] at heq
      exact hne (congrArg varB (hsub_inj μ.1 b₁ b₂ heq))
    rw [h0, Finset.card_empty]; exact Nat.zero_le n
  · -- B, C
    refine hcard_img (fun s => (s, shiftSub c₂ (shiftSub b₁ s))) fun μ hμ => ?_
    have heq := (Finset.mem_filter.mp hμ).2
    simp only [tripleOfVar, matchingVarEquiv_varB, matchingVarEquiv_varC] at heq
    have ht : μ.2 = shiftSub c₂ (shiftSub b₁ μ.1) := (shiftAdd_eq_iff_right _ μ.2 c₂).mp
      ((shiftAdd_eq_iff _ μ.2 c₂).mpr heq)
    exact Finset.mem_image.mpr ⟨μ.1, Finset.mem_univ _, Prod.ext rfl ht.symm⟩
  · -- C, A
    refine hcard_img (fun s => (s, shiftSub c₁ a₂)) fun μ hμ => ?_
    have heq := (Finset.mem_filter.mp hμ).2
    simp only [tripleOfVar, matchingVarEquiv_varA, matchingVarEquiv_varC] at heq
    have ht : μ.2 = shiftSub c₁ a₂ := (shiftAdd_eq_iff_right a₂ μ.2 c₁).mp
      ((shiftAdd_eq_iff a₂ μ.2 c₁).mpr heq.symm)
    exact Finset.mem_image.mpr ⟨μ.1, Finset.mem_univ _, Prod.ext rfl ht.symm⟩
  · -- C, B
    refine hcard_img (fun s => (s, shiftSub c₁ (shiftSub b₂ s))) fun μ hμ => ?_
    have heq := (Finset.mem_filter.mp hμ).2
    simp only [tripleOfVar, matchingVarEquiv_varB, matchingVarEquiv_varC] at heq
    have ht : μ.2 = shiftSub c₁ (shiftSub b₂ μ.1) := (shiftAdd_eq_iff_right _ μ.2 c₁).mp
      ((shiftAdd_eq_iff _ μ.2 c₁).mpr heq.symm)
    exact Finset.mem_image.mpr ⟨μ.1, Finset.mem_univ _, Prod.ext rfl ht.symm⟩
  · -- C, C
    have h0 : (Finset.univ.filter fun μ : Fin n × Fin n =>
        tripleOfVar μ (varC c₁) = tripleOfVar μ (varC c₂)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro μ _ heq
      simp only [tripleOfVar, matchingVarEquiv_varC] at heq
      exact hne (congrArg varC (hsub_inj μ.2 c₁ c₂ heq))
    rw [h0, Finset.card_empty]; exact Nat.zero_le n

/-- If `S` is `μ`-good but `insert j S` is not `μ`-good, then some `v ∈ S` lies in the same triple
of `μ` as `j`. -/
private theorem exists_mem_same_triple_of_not_good_insert {n : ℕ} {μ : Fin n × Fin n}
    {S : Finset (Fin (3 * n))} {j : Fin (3 * n)}
    (hS : IsGoodFor μ S) (hins : ¬ IsGoodFor μ (insert j S)) :
    ∃ v ∈ S, tripleOfVar μ v = tripleOfVar μ j := by
  have hex : ∃ i : Fin n, 1 < (sliceSet μ (insert j S) i).card := by
    by_contra hall
    push Not at hall
    exact hins hall
  obtain ⟨i, hi⟩ := hex
  have hi_eq : i = tripleOfVar μ j := by
    by_contra hne
    have hsame : sliceSet μ (insert j S) i = sliceSet μ S i := by
      ext k
      simp only [sliceSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro (hk | hk)
        · exfalso
          apply hne
          have := congrArg (fun x => (matchingVarEquiv μ x).1) hk
          simpa [tripleOfVar] using this
        · exact hk
      · exact Or.inr
    rw [hsame] at hi
    exact absurd (hS i) (not_le.mpr hi)
  subst hi_eq
  have hslice_sub : sliceSet μ (insert j S) (tripleOfVar μ j) ⊆
      insert (matchingVarEquiv μ j).2 (sliceSet μ S (tripleOfVar μ j)) := by
    intro k hk
    have hm := (Finset.mem_filter.mp hk).2
    rcases Finset.mem_insert.mp hm with heq | hmem
    · have hk2 : k = (matchingVarEquiv μ j).2 := by
        have := congrArg (fun x => (matchingVarEquiv μ x).2) heq
        simpa using this
      rw [hk2]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmem⟩)
  have hnonempty : (sliceSet μ S (tripleOfVar μ j)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hle := Finset.card_le_card hslice_sub
    rw [hempty] at hle
    have h1 : (insert (matchingVarEquiv μ j).2 (∅ : Finset (Fin 3))).card = 1 := by simp
    omega
  obtain ⟨k, hk⟩ := hnonempty
  refine ⟨(matchingVarEquiv μ).symm (tripleOfVar μ j, k), (Finset.mem_filter.mp hk).2, ?_⟩
  unfold tripleOfVar
  rw [Equiv.apply_symm_apply]

/-- **Claim 13 (`AB '23`, Cube and Non-Cube `n ≥ 1`):** for every `n ≥ 1`, every coordinate
`j : Fin (3 * n)`, and every subset `S ⊆ Fin (3 * n)`,
`∑_μ (goodCoeff (∂_j α) μ S)^2 ≤ 2` (`‖∂_j α‖ ≤ √2`). -/
theorem sum_sq_partial_alpha_le_two {n : ℕ} (hn : 1 ≤ n) (j : Fin (3 * n))
    (S : Finset (Fin (3 * n))) :
    ∑ μ : Fin n × Fin n, goodCoeff (partialAlpha (ab23Alpha n) j) μ S ^ 2 ≤ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc_nn : 0 ≤ cbrtNat n := (cbrtNat_pos hn).le
  by_cases hj : j ∈ S
  · have h0 : ∀ μ : Fin n × Fin n, goodCoeff (partialAlpha (ab23Alpha n) j) μ S ^ 2 = 0 := fun μ => by
      simp [goodCoeff, partialAlpha, hj]
    simp_rw [h0, Finset.sum_const_zero]
    norm_num
  · by_cases hbig : cbrtNat n ≤ (S.card : ℝ)
    · have h0 : ∀ μ : Fin n × Fin n, goodCoeff (partialAlpha (ab23Alpha n) j) μ S ^ 2 = 0 := fun μ => by
        have hS0 : goodCoeff (ab23Alpha n) μ S = 0 := by
          unfold goodCoeff ab23Alpha
          have hm : max (cbrtNat n - (S.card : ℝ)) 0 = 0 := max_eq_right (by linarith)
          split_ifs <;> simp [hm]
        have hins0 : goodCoeff (ab23Alpha n) μ (insert j S) = 0 := by
          unfold goodCoeff ab23Alpha
          have hcard : ((insert j S).card : ℝ) = (S.card : ℝ) + 1 := by
            rw [Finset.card_insert_of_notMem hj]; push_cast; rfl
          have hm : max (cbrtNat n - ((insert j S).card : ℝ)) 0 = 0 := max_eq_right (by linarith)
          split_ifs <;> simp [hm]
        unfold goodCoeff partialAlpha
        simp [hj, hS0, hins0]
      simp_rw [h0, Finset.sum_const_zero]
      norm_num
    · have hlt : (S.card : ℝ) < cbrtNat n := not_le.mp hbig
      let cat3 : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun μ => IsGoodFor μ S ∧ ¬ IsGoodFor μ (insert j S)
      have hcat3_card : cat3.card ≤ S.card * n := by
        have hsub : cat3 ⊆ S.biUnion (fun v =>
            Finset.univ.filter fun μ : Fin n × Fin n => tripleOfVar μ v = tripleOfVar μ j) := by
          intro μ hμ
          have ⟨hS, hins⟩ := (Finset.mem_filter.mp hμ).2
          obtain ⟨v, hv, htr⟩ := exists_mem_same_triple_of_not_good_insert hS hins
          exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ μ, htr⟩⟩
        calc cat3.card
            ≤ (S.biUnion (fun v =>
                Finset.univ.filter fun μ : Fin n × Fin n => tripleOfVar μ v = tripleOfVar μ j)).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ v ∈ S, (Finset.univ.filter fun μ : Fin n × Fin n =>
                tripleOfVar μ v = tripleOfVar μ j).card := Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ S, n := Finset.sum_le_sum fun v hv =>
                card_matchings_same_triple_le (fun heq => hj (heq ▸ hv))
          _ = S.card * n := by simp
      have hterm_cat3 : ∀ μ ∈ cat3,
          goodCoeff (partialAlpha (ab23Alpha n) j) μ S ^ 2 ≤ (cbrtNat n / (n : ℝ)) ^ 2 := by
        intro μ hμ
        have ⟨hS, hins⟩ := (Finset.mem_filter.mp hμ).2
        have hval : goodCoeff (partialAlpha (ab23Alpha n) j) μ S =
            (1 / (n : ℝ)) * (cbrtNat n - (S.card : ℝ)) := by
          unfold partialAlpha
          unfold goodCoeff
          simp only [hS, hj, hins, ↓reduceIte, sub_zero, ab23Alpha]
          rw [max_eq_left (by linarith)]
        rw [hval]
        have h1 : 0 ≤ (1 / (n : ℝ)) * (cbrtNat n - (S.card : ℝ)) :=
          mul_nonneg (by positivity) (by linarith)
        have h2 : (1 / (n : ℝ)) * (cbrtNat n - (S.card : ℝ)) ≤ cbrtNat n / (n : ℝ) := by
          rw [one_div, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) S.card])
            (by positivity)
        nlinarith
      have hterm_other : ∀ μ ∈ cat3ᶜ,
          goodCoeff (partialAlpha (ab23Alpha n) j) μ S ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by
        intro μ hμ
        have hnot3 : ¬ (IsGoodFor μ S ∧ ¬ IsGoodFor μ (insert j S)) := by
          have := Finset.mem_compl.mp hμ
          simpa [cat3] using this
        by_cases hS : IsGoodFor μ S
        · have hins : IsGoodFor μ (insert j S) := by
            by_contra h; exact hnot3 ⟨hS, h⟩
          have hcard : ((insert j S).card : ℝ) = (S.card : ℝ) + 1 := by
            rw [Finset.card_insert_of_notMem hj]; push_cast; rfl
          have hval : goodCoeff (partialAlpha (ab23Alpha n) j) μ S =
              (1 / (n : ℝ)) * (max (cbrtNat n - (S.card : ℝ)) 0 -
                max (cbrtNat n - ((S.card : ℝ) + 1)) 0) := by
            unfold partialAlpha
            unfold goodCoeff
            simp only [hS, hj, hins, ↓reduceIte, ab23Alpha, hcard]
            ring
          rw [hval]
          have hd0 : 0 ≤ max (cbrtNat n - (S.card : ℝ)) 0 -
              max (cbrtNat n - ((S.card : ℝ) + 1)) 0 := by
            have : max (cbrtNat n - ((S.card : ℝ) + 1)) 0 ≤ max (cbrtNat n - (S.card : ℝ)) 0 :=
              max_le_max_right 0 (by linarith)
            linarith
          have hd1 : max (cbrtNat n - (S.card : ℝ)) 0 -
              max (cbrtNat n - ((S.card : ℝ) + 1)) 0 ≤ 1 := by
            rw [max_eq_left (by linarith)]
            have : cbrtNat n - ((S.card : ℝ) + 1) ≤ max (cbrtNat n - ((S.card : ℝ) + 1)) 0 :=
              le_max_left _ _
            linarith
          have h1 : 0 ≤ (1 / (n : ℝ)) * (max (cbrtNat n - (S.card : ℝ)) 0 -
              max (cbrtNat n - ((S.card : ℝ) + 1)) 0) := mul_nonneg (by positivity) hd0
          have h2 : (1 / (n : ℝ)) * (max (cbrtNat n - (S.card : ℝ)) 0 -
              max (cbrtNat n - ((S.card : ℝ) + 1)) 0) ≤ 1 / (n : ℝ) := by
            calc (1 / (n : ℝ)) * _ ≤ (1 / (n : ℝ)) * 1 :=
                  mul_le_mul_of_nonneg_left hd1 (by positivity)
              _ = 1 / (n : ℝ) := mul_one _
          nlinarith
        · have h0 : goodCoeff (partialAlpha (ab23Alpha n) j) μ S = 0 := by
            simp [goodCoeff, hS]
          rw [h0, zero_pow two_ne_zero]
          exact sq_nonneg _
      have hsum_cat3 : ∑ μ ∈ cat3, goodCoeff (partialAlpha (ab23Alpha n) j) μ S ^ 2 ≤ 1 := by
        calc ∑ μ ∈ cat3, goodCoeff (partialAlpha (ab23Alpha n) j) μ S ^ 2
            ≤ ∑ _μ ∈ cat3, (cbrtNat n / (n : ℝ)) ^ 2 := Finset.sum_le_sum hterm_cat3
          _ = (cat3.card : ℝ) * (cbrtNat n / (n : ℝ)) ^ 2 := by simp
          _ ≤ ((S.card * n : ℕ) : ℝ) * (cbrtNat n / (n : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcat3_card) (sq_nonneg _)
          _ = (S.card : ℝ) * (n : ℝ) * (cbrtNat n / (n : ℝ)) ^ 2 := by push_cast; rfl
          _ ≤ cbrtNat n * (n : ℝ) * (cbrtNat n / (n : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlt.le hn_pos.le) (sq_nonneg _)
          _ = cbrtNat n ^ 3 / (n : ℝ) := by field_simp [hn_pos.ne']
          _ = 1 := by rw [cbrtNat_cube, div_self hn_pos.ne']
      have hsum_other : ∑ μ ∈ cat3ᶜ, goodCoeff (partialAlpha (ab23Alpha n) j) μ S ^ 2 ≤ 1 := by
        have hcard_le : (cat3ᶜ.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
          have : cat3ᶜ.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
          exact_mod_cast this
        calc ∑ μ ∈ cat3ᶜ, goodCoeff (partialAlpha (ab23Alpha n) j) μ S ^ 2
            ≤ ∑ _μ ∈ cat3ᶜ, (1 / (n : ℝ)) ^ 2 := Finset.sum_le_sum hterm_other
          _ = (cat3ᶜ.card : ℝ) * (1 / (n : ℝ)) ^ 2 := by simp
          _ ≤ ((n : ℝ) * (n : ℝ)) * (1 / (n : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
          _ = 1 := by field_simp [hn_pos.ne']
      rw [← Finset.sum_add_sum_compl cat3]
      linarith

end Claim13

/-! ## Section 2: Adversary Matrix `Γ = G(α)[[P, N]]`, Uniform Bound, & Rational Constants -/

section AdversaryBounds

/-- Canonical injective embedding of positive inputs `P` into the disjoint union `P̃ = ⨆_μ P̃^μ`. -/
noncomputable def posEmbed {n q : ℕ} [NeZero q] (r : TriRHS n q)
    (x : {x // x ∈ posFinset r}) : Ptilde r :=
  let μ := Classical.choose (Finset.mem_filter.mp x.2).2
  ⟨μ, ⟨x.1, posMuFinset_subset_ptildeMu r μ (Classical.choose_spec (Finset.mem_filter.mp x.2).2)⟩⟩

/-- `posEmbed r` is injective and preserves the underlying input coordinate `x.1`. -/
theorem posEmbed_val {n q : ℕ} [NeZero q] (r : TriRHS n q) (x : {x // x ∈ posFinset r}) :
    (posEmbed r x).2.1 = x.1 := rfl

/-- `posEmbed r` is injective. -/
theorem posEmbed_injective {n q : ℕ} [NeZero q] (r : TriRHS n q) :
    Function.Injective (posEmbed r) := fun x₁ x₂ h => by
  apply Subtype.ext
  exact congrArg (fun p : Ptilde r => p.2.1) h

/-- The Ambainis–Belovs adversary matrix `Γ = G(α)[[P, N]]` (`AB '23` §4.7). -/
noncomputable def advMat {n q : ℕ} [NeZero q] (r : TriRHS n q)
    (x : {x // x ∈ posFinset r}) (y : {y // y ∈ negFinset r}) : ℝ :=
  matG r (ab23Alpha n) (posEmbed r x) y.1

/-- Filtered adversary-matrix norm bound: for every coordinate `j : Fin (3 * n)`,
`opNormQuad (Δ_j ∘ Γ) ≤ 2 √2`. -/
theorem advMat_delta_opNormQuad_le {n q : ℕ} [NeZero q] (hn : 1 ≤ n) (r : TriRHS n q)
    (j : Fin (3 * n)) :
    opNormQuad (deltaMask (fun x : {x // x ∈ posFinset r} => x.1 j)
      (fun y : {y // y ∈ negFinset r} => y.1 j) (advMat r)) ≤ 2 * Real.sqrt 2 := by
  let Γj : {x // x ∈ posFinset r} → {y // y ∈ negFinset r} → ℝ :=
    fun x y => matG r (partialAlpha (ab23Alpha n) j) (posEmbed r x) y.1
  have hagree : ∀ (x : {x // x ∈ posFinset r}) (y : {y // y ∈ negFinset r}),
      x.1 j ≠ y.1 j → advMat r x y = Γj x y := fun x y hne =>
    matG_delta_eq_partialAlpha r (ab23Alpha n) j (posEmbed r x) y.1 hne
  have h1 := opNormQuad_delta_le_two_mul
    (fun x : {x // x ∈ posFinset r} => x.1 j) (fun y : {y // y ∈ negFinset r} => y.1 j)
    (advMat r) Γj hagree
  have h2 : opNormQuad Γj ≤ opNormQuad (matG r (partialAlpha (ab23Alpha n) j)) :=
    opNormQuad_submatrix_le (matG r (partialAlpha (ab23Alpha n) j))
      (posEmbed_injective r) Subtype.val_injective
  have h3 : opNormQuad (matG r (partialAlpha (ab23Alpha n) j)) ≤ Real.sqrt 2 := by
    refine opNormQuad_matG_le r (partialAlpha (ab23Alpha n) j) (Real.sqrt_nonneg 2) fun S => ?_
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact sum_sq_partial_alpha_le_two hn j S
  linarith

/-- Cardinality of `P̃ = ⨆_μ P̃^μ` equals `n^2 · q^{2n}`. -/
private theorem card_ptilde {n q : ℕ} [NeZero q] (r : TriRHS n q) :
    Fintype.card (Ptilde r) = n ^ 2 * q ^ (2 * n) := by
  rw [Fintype.card_sigma]
  have hterm : ∀ μ : Fin n × Fin n,
      Fintype.card {x : Fin (3 * n) → ZMod q // x ∈ ptildeMuFinset r μ} = q ^ (2 * n) := fun μ => by
    rw [Fintype.card_coe, card_ptildeMu]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- **Uniform Test-Vector Lower Bound (`AB '23` §4.7, Eqs. 24–26):**
for every `n ≥ 1`, `q ≥ 4 n^3`, and every `r : TriRHS n q`,
`(3 / 4 - 1 / √3) · n^{1/3} ≤ opNormQuad (advMat r)`. -/
theorem advMat_opNormQuad_ge {n q : ℕ} [NeZero q] (hn : 1 ≤ n) (hq : 4 * n ^ 3 ≤ q)
    (r : TriRHS n q) :
    (3 / 4 - 1 / Real.sqrt 3) * cbrtNat n ≤ opNormQuad (advMat r) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hc_pos : 0 < cbrtNat n := cbrtNat_pos hn
  have hP_card_ge := card_pos_ge_three_quarters hn hq r
  have hN_card_ge := card_neg_ge_three_quarters hn hq r
  have hP_pos_nat : 0 < (posFinset r).card := by
    have h1 : 0 < 3 * (n ^ 2 * q ^ (2 * n)) := by
      have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
      positivity
    omega
  have hN_pos_nat : 0 < (negFinset r).card := by
    have h1 : 0 < 3 * q ^ (3 * n) := by
      have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
      positivity
    omega
  have hP_pos : (0 : ℝ) < ((posFinset r).card : ℝ) := by exact_mod_cast hP_pos_nat
  have hN_pos : (0 : ℝ) < ((negFinset r).card : ℝ) := by exact_mod_cast hN_pos_nat
  let uP : {x // x ∈ posFinset r} → ℝ := fun _ => 1 / Real.sqrt ((posFinset r).card : ℝ)
  let uN : {y // y ∈ negFinset r} → ℝ := fun _ => 1 / Real.sqrt ((negFinset r).card : ℝ)
  have huP : ∑ x : {x // x ∈ posFinset r}, uP x ^ 2 = 1 := by
    dsimp only [uP]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, div_pow,
      one_pow, Real.sq_sqrt hP_pos.le]
    field_simp [hP_pos.ne']
  have huN : ∑ y : {y // y ∈ negFinset r}, uN y ^ 2 = 1 := by
    dsimp only [uN]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, div_pow,
      one_pow, Real.sq_sqrt hN_pos.le]
    field_simp [hN_pos.ne']
  -- Split `α = α' + α''` into the `S = ∅` component and the `S ≠ ∅` component.
  let α' : (Fin n × Fin n) → Finset (Fin (3 * n)) → ℝ :=
    fun μ S => if S = ∅ then ab23Alpha n μ ∅ else 0
  let α'' : (Fin n × Fin n) → Finset (Fin (3 * n)) → ℝ :=
    fun μ S => if S = ∅ then 0 else ab23Alpha n μ S
  have hα_split : ∀ (p : Ptilde r) (y : Fin (3 * n) → ZMod q),
      matG r (ab23Alpha n) p y = matG r α' p y + matG r α'' p y := fun p y => by
    rw [← matG_add]
    unfold matG goodCoeff α' α''
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S = ∅
    · subst hS; simp
    · simp [hS]
  have hbilin_split :
      (∑ x : {x // x ∈ posFinset r}, ∑ y : {y // y ∈ negFinset r}, uP x * advMat r x y * uN y) =
      (∑ x : {x // x ∈ posFinset r}, ∑ y : {y // y ∈ negFinset r},
        uP x * matG r α' (posEmbed r x) y.1 * uN y) +
      (∑ x : {x // x ∈ posFinset r}, ∑ y : {y // y ∈ negFinset r},
        uP x * matG r α'' (posEmbed r x) y.1 * uN y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold advMat
    rw [hα_split]
    ring
  -- Term 1: `uPᵀ G(α')[[P, N]] uN ≥ (3 / 4) · n^{1/3}`.
  have hterm1 : (3 / 4 : ℝ) * cbrtNat n ≤
      ∑ x : {x // x ∈ posFinset r}, ∑ y : {y // y ∈ negFinset r},
        uP x * matG r α' (posEmbed r x) y.1 * uN y := by
    have hent : ∀ (p : Ptilde r) (y : Fin (3 * n) → ZMod q),
        matG r α' p y = (cbrtNat n / (n : ℝ)) * (Real.sqrt (q : ℝ)) ^ n * (1 / (q : ℝ)) ^ (3 * n) := by
      intro p y
      unfold matG
      rw [Finset.sum_eq_single ∅]
      · unfold goodCoeff α' ab23Alpha psiMu piSet pi0
        have hg : IsGoodFor p.1 ∅ := isGoodFor_empty p.1
        simp only [hg, ↓reduceIte, Finset.card_empty, Nat.cast_zero, sub_zero,
          max_eq_left hc_pos.le, Finset.notMem_empty, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        ring
      · intro S _ hS; simp [goodCoeff, α', hS]
      · simp
    simp_rw [hent]
    dsimp only [uP, uN]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hsqP : ((posFinset r).card : ℝ) * (1 / Real.sqrt ((posFinset r).card : ℝ)) =
        Real.sqrt ((posFinset r).card : ℝ) := by
      have hne := (Real.sqrt_pos.mpr hP_pos).ne'
      rw [mul_one_div, div_eq_iff hne, Real.mul_self_sqrt hP_pos.le]
    have hsqN : ((negFinset r).card : ℝ) * (1 / Real.sqrt ((negFinset r).card : ℝ)) =
        Real.sqrt ((negFinset r).card : ℝ) := by
      have hne := (Real.sqrt_pos.mpr hN_pos).ne'
      rw [mul_one_div, div_eq_iff hne, Real.mul_self_sqrt hN_pos.le]
    have hval : ((posFinset r).card : ℝ) *
          (((negFinset r).card : ℝ) *
            (1 / Real.sqrt ((posFinset r).card : ℝ) *
              ((cbrtNat n / (n : ℝ)) * (Real.sqrt (q : ℝ)) ^ n * (1 / (q : ℝ)) ^ (3 * n)) *
              (1 / Real.sqrt ((negFinset r).card : ℝ)))) =
        (Real.sqrt ((posFinset r).card : ℝ) * Real.sqrt ((negFinset r).card : ℝ)) *
          ((cbrtNat n / (n : ℝ)) * (Real.sqrt (q : ℝ)) ^ n * (1 / (q : ℝ)) ^ (3 * n)) := by
      calc ((posFinset r).card : ℝ) *
              (((negFinset r).card : ℝ) *
                (1 / Real.sqrt ((posFinset r).card : ℝ) *
                  ((cbrtNat n / (n : ℝ)) * (Real.sqrt (q : ℝ)) ^ n * (1 / (q : ℝ)) ^ (3 * n)) *
                  (1 / Real.sqrt ((negFinset r).card : ℝ))))
          = (((posFinset r).card : ℝ) * (1 / Real.sqrt ((posFinset r).card : ℝ))) *
              (((negFinset r).card : ℝ) * (1 / Real.sqrt ((negFinset r).card : ℝ))) *
              ((cbrtNat n / (n : ℝ)) * (Real.sqrt (q : ℝ)) ^ n * (1 / (q : ℝ)) ^ (3 * n)) := by
            ring
        _ = _ := by rw [hsqP, hsqN]
    rw [hval]
    have hP_ge : (3 / 4 : ℝ) * ((n : ℝ) ^ 2 * (q : ℝ) ^ (2 * n)) ≤ ((posFinset r).card : ℝ) := by
      have hcast : (3 : ℝ) * ((n : ℝ) ^ 2 * (q : ℝ) ^ (2 * n)) ≤ 4 * ((posFinset r).card : ℝ) := by
        exact_mod_cast hP_card_ge
      linarith
    have hN_ge : (3 / 4 : ℝ) * (q : ℝ) ^ (3 * n) ≤ ((negFinset r).card : ℝ) := by
      have hcast : (3 : ℝ) * (q : ℝ) ^ (3 * n) ≤ 4 * ((negFinset r).card : ℝ) := by
        exact_mod_cast hN_card_ge
      linarith
    have hsqrt_prod_ge : (3 / 4 : ℝ) * (n : ℝ) * (Real.sqrt (q : ℝ)) ^ (5 * n) ≤
        Real.sqrt ((posFinset r).card : ℝ) * Real.sqrt ((negFinset r).card : ℝ) := by
      have h1 : Real.sqrt ((3 / 4 : ℝ) * ((n : ℝ) ^ 2 * (q : ℝ) ^ (2 * n))) ≤
          Real.sqrt ((posFinset r).card : ℝ) := Real.sqrt_le_sqrt hP_ge
      have h2 : Real.sqrt ((3 / 4 : ℝ) * (q : ℝ) ^ (3 * n)) ≤
          Real.sqrt ((negFinset r).card : ℝ) := Real.sqrt_le_sqrt hN_ge
      have hmul : Real.sqrt ((3 / 4 : ℝ) * ((n : ℝ) ^ 2 * (q : ℝ) ^ (2 * n))) *
            Real.sqrt ((3 / 4 : ℝ) * (q : ℝ) ^ (3 * n)) ≤
          Real.sqrt ((posFinset r).card : ℝ) * Real.sqrt ((negFinset r).card : ℝ) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hlhs_eq : Real.sqrt ((3 / 4 : ℝ) * ((n : ℝ) ^ 2 * (q : ℝ) ^ (2 * n))) *
            Real.sqrt ((3 / 4 : ℝ) * (q : ℝ) ^ (3 * n)) =
          (3 / 4 : ℝ) * (n : ℝ) * (Real.sqrt (q : ℝ)) ^ (5 * n) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hinner : (3 / 4 : ℝ) * ((n : ℝ) ^ 2 * (q : ℝ) ^ (2 * n)) *
              ((3 / 4 : ℝ) * (q : ℝ) ^ (3 * n)) =
            ((3 / 4 : ℝ) * (n : ℝ) * (Real.sqrt (q : ℝ)) ^ (5 * n)) ^ 2 := by
          have hsq : (Real.sqrt (q : ℝ) ^ (5 * n)) ^ 2 = (q : ℝ) ^ (5 * n) := by
            rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hq_pos.le]
          rw [mul_pow, mul_pow, hsq]
          have hpow : (q : ℝ) ^ (2 * n) * (q : ℝ) ^ (3 * n) = (q : ℝ) ^ (5 * n) := by
            rw [← pow_add]; congr 1; omega
          calc (3 / 4 : ℝ) * ((n : ℝ) ^ 2 * (q : ℝ) ^ (2 * n)) * ((3 / 4 : ℝ) * (q : ℝ) ^ (3 * n))
              = (3 / 4 : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((q : ℝ) ^ (2 * n) * (q : ℝ) ^ (3 * n)) := by ring
            _ = (3 / 4 : ℝ) ^ 2 * (n : ℝ) ^ 2 * (q : ℝ) ^ (5 * n) := by rw [hpow]
        rw [hinner, Real.sqrt_sq (by positivity)]
      linarith
    have hcoeff_nn : 0 ≤ (cbrtNat n / (n : ℝ)) * (Real.sqrt (q : ℝ)) ^ n * (1 / (q : ℝ)) ^ (3 * n) :=
      by positivity
    have hcancel : ((3 / 4 : ℝ) * (n : ℝ) * (Real.sqrt (q : ℝ)) ^ (5 * n)) *
          ((cbrtNat n / (n : ℝ)) * (Real.sqrt (q : ℝ)) ^ n * (1 / (q : ℝ)) ^ (3 * n)) =
        (3 / 4 : ℝ) * cbrtNat n := by
      have hpow6 : (Real.sqrt (q : ℝ)) ^ (5 * n) * (Real.sqrt (q : ℝ)) ^ n = (q : ℝ) ^ (3 * n) := by
        rw [← pow_add, show 5 * n + n = 2 * (3 * n) by omega, pow_mul, Real.sq_sqrt hq_pos.le]
      calc ((3 / 4 : ℝ) * (n : ℝ) * (Real.sqrt (q : ℝ)) ^ (5 * n)) *
              ((cbrtNat n / (n : ℝ)) * (Real.sqrt (q : ℝ)) ^ n * (1 / (q : ℝ)) ^ (3 * n))
          = (3 / 4 : ℝ) * ((n : ℝ) * (cbrtNat n / (n : ℝ))) *
              (((Real.sqrt (q : ℝ)) ^ (5 * n) * (Real.sqrt (q : ℝ)) ^ n) *
                (1 / (q : ℝ)) ^ (3 * n)) := by ring
        _ = (3 / 4 : ℝ) * cbrtNat n * ((q : ℝ) ^ (3 * n) * (1 / (q : ℝ)) ^ (3 * n)) := by
            rw [hpow6, mul_div_cancel₀ _ hn_pos.ne']
        _ = (3 / 4 : ℝ) * cbrtNat n := by
            rw [← mul_pow, mul_one_div_cancel hq_pos.ne', one_pow, mul_one]
    calc (3 / 4 : ℝ) * cbrtNat n
        = ((3 / 4 : ℝ) * (n : ℝ) * (Real.sqrt (q : ℝ)) ^ (5 * n)) *
            ((cbrtNat n / (n : ℝ)) * (Real.sqrt (q : ℝ)) ^ n * (1 / (q : ℝ)) ^ (3 * n)) :=
          hcancel.symm
      _ ≤ (Real.sqrt ((posFinset r).card : ℝ) * Real.sqrt ((negFinset r).card : ℝ)) *
            ((cbrtNat n / (n : ℝ)) * (Real.sqrt (q : ℝ)) ^ n * (1 / (q : ℝ)) ^ (3 * n)) :=
          mul_le_mul_of_nonneg_right hsqrt_prod_ge hcoeff_nn
  -- Term 2: `|uPᵀ G(α'')[[P, N]] uN| ≤ n^{1/3} / √3`.
  have hterm2 : |∑ x : {x // x ∈ posFinset r}, ∑ y : {y // y ∈ negFinset r},
        uP x * matG r α'' (posEmbed r x) y.1 * uN y| ≤ cbrtNat n / Real.sqrt 3 := by
    have hnorm_a'' : opNormQuad (matG r α'') ≤ cbrtNat n := by
      refine opNormQuad_matG_le r α'' hc_pos.le fun S => ?_
      by_cases hS : S = ∅
      · subst hS
        have h0 : ∀ μ : Fin n × Fin n, goodCoeff α'' μ ∅ ^ 2 = 0 := fun μ => by
          simp [goodCoeff, α'']
        simp_rw [h0, Finset.sum_const_zero]
        exact sq_nonneg _
      · have heq : ∀ μ : Fin n × Fin n, goodCoeff α'' μ S = goodCoeff (ab23Alpha n) μ S :=
          fun μ => by simp [goodCoeff, α'', hS]
        simp_rw [heq]
        exact sum_sq_ab23Alpha_le hn S
    have hcol_zero : ∀ y : Fin (3 * n) → ZMod q, ∑ p : Ptilde r, matG r α'' p y = 0 := by
      intro y
      rw [Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun μ _ => ?_
      unfold matG
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun S _ => ?_
      dsimp only
      rw [← Finset.mul_sum]
      by_cases hS : S = ∅
      · subst hS; simp [goodCoeff, α'']
      · by_cases hg : IsGoodFor μ S
        · rw [sum_psiMu_eq_zero_of_ne_empty r μ hg hS y, mul_zero]
        · simp [goodCoeff, hg]
    let posImg : Finset (Ptilde r) := Finset.univ.image (posEmbed r)
    have hposImg_card : posImg.card = (posFinset r).card := by
      rw [Finset.card_image_of_injective _ (posEmbed_injective r), Finset.card_univ, Fintype.card_coe]
    let vCompl : Ptilde r → ℝ :=
      fun p => if p ∈ posImg then 0 else 1 / Real.sqrt ((posFinset r).card : ℝ)
    let wN : (Fin (3 * n) → ZMod q) → ℝ :=
      fun y => if y ∈ negFinset r then 1 / Real.sqrt ((negFinset r).card : ℝ) else 0
    have hcompl_eq :
        (∑ x : {x // x ∈ posFinset r}, ∑ y : {y // y ∈ negFinset r},
          uP x * matG r α'' (posEmbed r x) y.1 * uN y) =
        -(∑ p : Ptilde r, ∑ y : Fin (3 * n) → ZMod q, vCompl p * matG r α'' p y * wN y) := by
      have htot : ∑ p : Ptilde r, ∑ y : Fin (3 * n) → ZMod q,
            (1 / Real.sqrt ((posFinset r).card : ℝ)) * matG r α'' p y * wN y = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hpull : ∑ p : Ptilde r,
              (1 / Real.sqrt ((posFinset r).card : ℝ)) * matG r α'' p y * wN y =
            (1 / Real.sqrt ((posFinset r).card : ℝ)) * wN y *
              ∑ p : Ptilde r, matG r α'' p y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        rw [hpull, hcol_zero y, mul_zero]
      have hsplit_p :
          (∑ p : Ptilde r, ∑ y : Fin (3 * n) → ZMod q,
              (1 / Real.sqrt ((posFinset r).card : ℝ)) * matG r α'' p y * wN y) =
          (∑ p ∈ posImg, ∑ y : Fin (3 * n) → ZMod q,
              (1 / Real.sqrt ((posFinset r).card : ℝ)) * matG r α'' p y * wN y) +
          (∑ p : Ptilde r, ∑ y : Fin (3 * n) → ZMod q, vCompl p * matG r α'' p y * wN y) := by
        rw [← Finset.sum_add_sum_compl posImg]
        congr 1
        rw [← Finset.sum_add_sum_compl posImg]
        have h0 : ∑ p ∈ posImg, ∑ y, vCompl p * matG r α'' p y * wN y = 0 :=
          Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun y _ => by simp [vCompl, hp]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun y _ => ?_
        have hp' : p ∉ posImg := Finset.mem_compl.mp hp
        simp [vCompl, hp']
      have himg_eq :
          (∑ p ∈ posImg, ∑ y : Fin (3 * n) → ZMod q,
              (1 / Real.sqrt ((posFinset r).card : ℝ)) * matG r α'' p y * wN y) =
          ∑ x : {x // x ∈ posFinset r}, ∑ y : {y // y ∈ negFinset r},
            uP x * matG r α'' (posEmbed r x) y.1 * uN y := by
        dsimp only [posImg]
        rw [Finset.sum_image (fun a _ b _ h => posEmbed_injective r h)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hNsum : ∑ y : Fin (3 * n) → ZMod q,
              (1 / Real.sqrt ((posFinset r).card : ℝ)) * matG r α'' (posEmbed r x) y * wN y =
            ∑ y ∈ negFinset r,
              (1 / Real.sqrt ((posFinset r).card : ℝ)) * matG r α'' (posEmbed r x) y *
                (1 / Real.sqrt ((negFinset r).card : ℝ)) := by
          rw [← Finset.sum_subset (Finset.subset_univ (negFinset r))]
          · refine Finset.sum_congr rfl fun y hy => by simp [wN, hy]
          · intro y _ hy; simp [wN, hy]
        rw [hNsum, ← Finset.sum_attach (negFinset r)]
        rfl
      linarith
    have hvCompl_sq : ∑ p : Ptilde r, vCompl p ^ 2 ≤ 1 / 3 := by
      rw [← Finset.sum_add_sum_compl posImg]
      have h0 : ∑ p ∈ posImg, vCompl p ^ 2 = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [vCompl, hp]
      have h1 : ∑ p ∈ posImgᶜ, vCompl p ^ 2 =
          (posImgᶜ.card : ℝ) / ((posFinset r).card : ℝ) := by
        have hpt : ∀ p ∈ posImgᶜ, vCompl p ^ 2 = 1 / ((posFinset r).card : ℝ) := fun p hp => by
          have hp' : p ∉ posImg := Finset.mem_compl.mp hp
          simp only [vCompl, hp', ↓reduceIte, div_pow, one_pow, Real.sq_sqrt hP_pos.le]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [h0, zero_add, h1]
      have hcompl_card : posImgᶜ.card + (posFinset r).card = n ^ 2 * q ^ (2 * n) := by
        have htot := Finset.card_add_card_compl posImg
        rw [hposImg_card, Fintype.card_congr (Equiv.refl _), card_ptilde] at htot
        omega
      have h3c : 3 * posImgᶜ.card ≤ (posFinset r).card := by omega
      have h3c_r : (3 : ℝ) * (posImgᶜ.card : ℝ) ≤ ((posFinset r).card : ℝ) := by exact_mod_cast h3c
      rw [div_le_div_iff₀ hP_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hwN_sq : ∑ y : Fin (3 * n) → ZMod q, wN y ^ 2 = 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ (negFinset r))]
      · have hpt : ∀ y ∈ negFinset r, wN y ^ 2 = 1 / ((negFinset r).card : ℝ) := fun y hy => by
          simp only [wN, hy, ↓reduceIte, div_pow, one_pow, Real.sq_sqrt hN_pos.le]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
        field_simp [hN_pos.ne']
      · intro y _ hy; simp [wN, hy]
    rw [hcompl_eq, abs_neg]
    calc |∑ p : Ptilde r, ∑ y : Fin (3 * n) → ZMod q, vCompl p * matG r α'' p y * wN y|
        ≤ opNormQuad (matG r α'') * Real.sqrt (∑ p : Ptilde r, vCompl p ^ 2) *
            Real.sqrt (∑ y : Fin (3 * n) → ZMod q, wN y ^ 2) :=
          abs_bilin_le_opNormQuad (matG r α'') vCompl wN
      _ ≤ cbrtNat n * Real.sqrt (1 / 3) * Real.sqrt 1 := by
          rw [hwN_sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hnorm_a'' (Real.sqrt_le_sqrt hvCompl_sq) (Real.sqrt_nonneg _) hc_pos.le)
            (Real.sqrt_nonneg _)
      _ = cbrtNat n / Real.sqrt 3 := by
          rw [Real.sqrt_one, mul_one, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
            mul_one_div]
  have hbilin_ge : (3 / 4 - 1 / Real.sqrt 3) * cbrtNat n ≤
      ∑ x : {x // x ∈ posFinset r}, ∑ y : {y // y ∈ negFinset r}, uP x * advMat r x y * uN y := by
    have h2' := (abs_le.mp hterm2).1
    have hdiv : cbrtNat n / Real.sqrt 3 = (1 / Real.sqrt 3) * cbrtNat n := by ring
    rw [hbilin_split]
    linarith
  have hle_norm := abs_bilin_le_opNormQuad_of_unit (advMat r) huP huN
  exact hbilin_ge.trans ((le_abs_self _).trans hle_norm)

/-- Exact rational-square constant verification (`[AB23-E8]`):
`(1 / 600) · (4 √2) < (1 - 2 √((1 / 3) · (1 - 1 / 3))) · (3 / 4 - 1 / √3)`. -/
theorem ab23_rational_constant_gt :
    (1 / 600 : ℝ) * (4 * Real.sqrt 2) <
      (1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3))) * (3 / 4 - 1 / Real.sqrt 3) := by
  have hsq2_lt : Real.sqrt 2 < 1415 / 1000 := by
    have h : (2 : ℝ) < (1415 / 1000) ^ 2 := by norm_num
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hsq3_gt : 100 / 58 < Real.sqrt 3 := by
    have h : (100 / 58 : ℝ) ^ 2 < 3 := by norm_num
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have h1 : 17 / 100 < 3 / 4 - 1 / Real.sqrt 3 := by
    have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hinv : 1 / Real.sqrt 3 < 58 / 100 := by
      rw [div_lt_iff₀ hsq3_pos]
      linarith
    linarith
  have h2 : 57 / 1000 < 1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3)) := by
    have h29 : (1 / 3 : ℝ) * (1 - 1 / 3) = 2 / 9 := by norm_num
    rw [h29]
    have hlt : 2 * Real.sqrt (2 / 9 : ℝ) < 943 / 1000 := by
      have hsq : (2 * Real.sqrt (2 / 9 : ℝ)) ^ 2 = 8 / 9 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hnum : (8 / 9 : ℝ) < (943 / 1000 : ℝ) ^ 2 := by norm_num
      nlinarith [Real.sqrt_nonneg (2 / 9 : ℝ)]
    linarith
  nlinarith

end AdversaryBounds

/-! ## Section 3: `Theorem 8`, `Theorem 1`, and `Corollary 2` -/

section MainTheorems

/-- **Theorem 8 (`AB '23`):** for every `n ≥ 1`, every `q ≥ 4 n^3`, every choice of right-hand
sides `r : TriRHS n q`, and every bounded-error (`ε = 1 / 3`) alphabet quantum query algorithm
solving `tripartiteShiftFn r`, the number of queries satisfies `n^{1/3} / 600 < T`. -/
theorem tripartiteShift_quantum_query_lb {n q : ℕ} [NeZero q] (hn : 1 ≤ n) (hq : 4 * n ^ 3 ≤ q)
    (r : TriRHS n q) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : AlphaQueryAlgorithm (3 * n) (ZMod q) ι) (acc : Finset ι)
    (hcomp : A.ComputesPartialBoundedError acc (1 / 3) (tripartiteShiftFn r)) :
    (n : ℝ) ^ ((1 : ℝ) / 3) / 600 < (A.T : ℝ) := by
  have hP : ∀ x : {x // x ∈ posFinset r}, 1 - (1 / 3 : ℝ) ≤ A.prob x.1 acc := by
    intro x
    have hneg : x.1 ∉ negFinset r := by
      intro hmem
      have h0 : satCount r x.1 = 0 := (Finset.mem_filter.mp hmem).2
      obtain ⟨μ, hμ⟩ := (Finset.mem_filter.mp x.2).2
      have hn' := PNP.AB23TripartiteShiftFourierIsometryCore.satCount_eq_n_of_mem_posMu hμ
      omega
    have hf : tripartiteShiftFn r x.1 = some true := by
      unfold tripartiteShiftFn
      simp [hneg, x.2]
    have h := hcomp x.1 true hf
    simp only [bitVal, ↓reduceIte] at h
    linarith [(abs_le.mp h).1]
  have hN : ∀ y : {y // y ∈ negFinset r}, A.prob y.1 acc ≤ 1 / 3 := by
    intro y
    have hf : tripartiteShiftFn r y.1 = some false := by
      unfold tripartiteShiftFn
      simp [y.2]
    have h := hcomp y.1 false hf
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte, sub_zero] at h
    exact (abs_le.mp h).2
  have hhls := hls07_alpha_spectral_adversary_lb A acc (posFinset r) (negFinset r) (advMat r)
    (ε := 1 / 3) (B := 2 * Real.sqrt 2) (by norm_num) (by norm_num) (by positivity)
    hP hN (fun j => advMat_delta_opNormQuad_le hn r j)
  have hnorm_ge := advMat_opNormQuad_ge hn hq r
  have hc_pos : 0 < cbrtNat n := cbrtNat_pos hn
  have heps_pos : 0 < 1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3)) := by
    have h29 : (1 / 3 : ℝ) * (1 - 1 / 3) = 2 / 9 := by norm_num
    rw [h29]
    have hsq : (2 * Real.sqrt (2 / 9 : ℝ)) ^ 2 = 8 / 9 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (2 / 9 : ℝ)]
  have hmul_lb :
      (1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3))) * ((3 / 4 - 1 / Real.sqrt 3) * cbrtNat n) ≤
        2 * (A.T : ℝ) * (2 * Real.sqrt 2) :=
    (mul_le_mul_of_nonneg_left hnorm_ge heps_pos.le).trans hhls
  have hconst := ab23_rational_constant_gt
  have hstrict : (1 / 600 : ℝ) * (4 * Real.sqrt 2) * cbrtNat n <
      (A.T : ℝ) * (4 * Real.sqrt 2) := by
    have h1 := mul_lt_mul_of_pos_right hconst hc_pos
    linarith
  have h4sq2_pos : (0 : ℝ) < 4 * Real.sqrt 2 := by positivity
  have hfin : cbrtNat n / 600 < (A.T : ℝ) := by
    have : (cbrtNat n / 600) * (4 * Real.sqrt 2) < (A.T : ℝ) * (4 * Real.sqrt 2) := by linarith
    exact lt_of_mul_lt_mul_right this h4sq2_pos.le
  exact hfin

/-- **Theorem 1 (`AB '23`, Alphabet Separation):** for every `n ≥ 2` and every `q ≥ n^12`,
there exists a partial function `f : (Fin (3 * n) → ZMod q) → Option Bool` (`thresholdSatFn r`)
such that:
1. Its exact indicator polynomial degree is at most `9` (`AlphabetExactDegLe f 9`);
2. Every `(1 / 3)`-error quantum query algorithm over alphabet `ZMod q` solving `f` makes strictly
   more than `n^{1/3} / 600` queries. -/
theorem ab23_thm1_alphabet_deg9_vs_quantum_n_cuberoot {n q : ℕ} (hn : 2 ≤ n) (hq : n ^ 12 ≤ q) :
    ∃ r : TriRHS n q,
      letI : NeZero q := ⟨by have : 1 ≤ n ^ 12 := Nat.one_le_pow 12 n (by omega); omega⟩
      AlphabetExactDegLe (thresholdSatFn r) 9 ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
        (A : AlphaQueryAlgorithm (3 * n) (ZMod q) ι) (acc : Finset ι),
        A.ComputesPartialBoundedError acc (1 / 3) (thresholdSatFn r) →
        (n : ℝ) ^ ((1 : ℝ) / 3) / 600 < (A.T : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have h4n3 : 4 * n ^ 3 ≤ q := by
    have h2 : 4 ≤ n ^ 9 := by
      have : 2 ^ 9 ≤ n ^ 9 := Nat.pow_le_pow_left hn 9
      omega
    calc 4 * n ^ 3 ≤ n ^ 9 * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) h2
      _ = n ^ 12 := by ring
      _ ≤ q := hq
  obtain ⟨r, hgood⟩ := exists_good_rhs_lt_four_mul_n hn1 hq
  refine ⟨r, ?_⟩
  have : NeZero q := ⟨by have : 1 ≤ n ^ 12 := Nat.one_le_pow 12 n hn1; omega⟩
  refine ⟨thresholdSat_exactDeg_le_nine hn1 hgood, fun ι _ _ A acc hcomp => ?_⟩
  exact tripartiteShift_quantum_query_lb hn1 h4n3 r A acc
    (fun x b h => hcomp x b (tripartiteShiftFn_subpromise hn1 r x b h))

/-- Boolean-encoded quantum query lower bound with **zero `log q` loss** (`[AB23-E3]`):
for every `n ≥ 1`, `ℓ ≥ 1` with `4 n^3 ≤ 2^ℓ`, any `r : TriRHS n (2^ℓ)`, and any standard
(`phaseOracle` or `xorOracle`) `PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm` solving the
binary-encoded tripartite shift function on `3 n ℓ` bits with error `≤ 1 / 3`,
`n^{1/3} / 600 < A.T`. -/
theorem encodedTripartiteShift_queryAlg_lb {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hq : 4 * n ^ 3 ≤ 2 ^ ℓ) (r : TriRHS n (2 ^ ℓ))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : QueryAlgorithm (3 * n * ℓ) ι) (hstd : IsStandardOracle A.oracle) (acc : Finset ι)
    (hcomp : ComputesPartialBoundedError A acc (1 / 3)
      (fun x : Assignment (3 * n * ℓ) => tripartiteShiftFn r (decodeAssign (bitsEquivZMod ℓ) x))) :
    (n : ℝ) ^ ((1 : ℝ) / 3) / 600 < (A.T : ℝ) := by
  have : NeZero (2 ^ ℓ) := ⟨by positivity⟩
  let dec : Assignment (3 * n * ℓ) ≃ (Fin (3 * n) → ZMod (2 ^ ℓ)) :=
    decodeAssignEquiv (bitsEquivZMod ℓ)
  let Pbool : Finset (Assignment (3 * n * ℓ)) :=
    Finset.univ.filter fun x => dec x ∈ posFinset r
  let Nbool : Finset (Assignment (3 * n * ℓ)) :=
    Finset.univ.filter fun y => dec y ∈ negFinset r
  let eP : {x // x ∈ Pbool} ≃ {x // x ∈ posFinset r} :=
    { toFun := fun x => ⟨dec x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x => ⟨dec.symm x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [x.2]⟩⟩
      left_inv := fun x => Subtype.ext (dec.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (dec.apply_symm_apply x.1) }
  let eN : {y // y ∈ Nbool} ≃ {y // y ∈ negFinset r} :=
    { toFun := fun y => ⟨dec y.1, (Finset.mem_filter.mp y.2).2⟩
      invFun := fun y => ⟨dec.symm y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [y.2]⟩⟩
      left_inv := fun y => Subtype.ext (dec.symm_apply_apply y.1)
      right_inv := fun y => Subtype.ext (dec.apply_symm_apply y.1) }
  let Γbool : {x // x ∈ Pbool} → {y // y ∈ Nbool} → ℝ :=
    fun x y => advMat r (eP x) (eN y)
  have hnorm_eq : opNormQuad Γbool = opNormQuad (advMat r) :=
    opNormQuad_equiv (advMat r) eP eN
  have hΔ_bool : ∀ k : Fin (3 * n * ℓ),
      opNormQuad (deltaMask (fun x : {x // x ∈ Pbool} => x.1 k)
        (fun y : {y // y ∈ Nbool} => y.1 k) Γbool) ≤ 2 * Real.sqrt 2 := by
    intro k
    have hℓ_pos : 0 < ℓ := hℓ
    let j : Fin (3 * n) := ⟨k.val / ℓ, Nat.div_lt_of_lt_mul (Nat.mul_comm (3 * n) ℓ ▸ k.isLt)⟩
    let rb : Fin ℓ := ⟨k.val % ℓ, Nat.mod_lt k.val hℓ_pos⟩
    let bitFn : ZMod (2 ^ ℓ) → Bool := fun a => (bitsEquivZMod ℓ).symm a rb
    have hbit_eq : ∀ x : Assignment (3 * n * ℓ), x k = bitFn (dec x j) := fun x => by
      change x k = (bitsEquivZMod ℓ).symm (decodeAssign (bitsEquivZMod ℓ) x j) rb
      dsimp only [decodeAssign]
      rw [Equiv.symm_apply_apply]
      congr 1
      apply Fin.ext
      dsimp only [PNP.AB23SpectralAdversaryAndPolyDegCore.bitPos, j, rb]
      exact (Nat.div_add_mod' k.val ℓ).symm
    have hmask_eq :
        deltaMask (fun x : {x // x ∈ Pbool} => x.1 k) (fun y : {y // y ∈ Nbool} => y.1 k) Γbool =
        deltaMask (fun x : {x // x ∈ Pbool} => bitFn ((eP x).1 j))
          (fun y : {y // y ∈ Nbool} => bitFn ((eN y).1 j)) Γbool := by
      funext x y
      unfold deltaMask
      simp only [hbit_eq x.1, hbit_eq y.1]
      rfl
    rw [hmask_eq]
    calc opNormQuad (deltaMask (fun x : {x // x ∈ Pbool} => bitFn ((eP x).1 j))
            (fun y : {y // y ∈ Nbool} => bitFn ((eN y).1 j)) Γbool)
        ≤ opNormQuad (deltaMask (fun x : {x // x ∈ Pbool} => (eP x).1 j)
            (fun y : {y // y ∈ Nbool} => (eN y).1 j) Γbool) :=
          opNormQuad_boolBit_le_symbol (fun x => (eP x).1 j) (fun y => (eN y).1 j) bitFn Γbool
      _ = opNormQuad (deltaMask (fun x : {x // x ∈ posFinset r} => x.1 j)
            (fun y : {y // y ∈ negFinset r} => y.1 j) (advMat r)) := by
          exact opNormQuad_equiv
            (deltaMask (fun x : {x // x ∈ posFinset r} => x.1 j)
              (fun y : {y // y ∈ negFinset r} => y.1 j) (advMat r)) eP eN
      _ ≤ 2 * Real.sqrt 2 := advMat_delta_opNormQuad_le hn r j
  have hP : ∀ x : {x // x ∈ Pbool}, 1 - (1 / 3 : ℝ) ≤ A.prob x.1 acc := by
    intro x
    have hxpos : dec x.1 ∈ posFinset r := (Finset.mem_filter.mp x.2).2
    have hneg : dec x.1 ∉ negFinset r := by
      intro hmem
      have h0 : satCount r (dec x.1) = 0 := (Finset.mem_filter.mp hmem).2
      obtain ⟨μ, hμ⟩ := (Finset.mem_filter.mp hxpos).2
      have hn' := PNP.AB23TripartiteShiftFourierIsometryCore.satCount_eq_n_of_mem_posMu hμ
      omega
    have hf : tripartiteShiftFn r (decodeAssign (bitsEquivZMod ℓ) x.1) = some true := by
      change tripartiteShiftFn r (dec x.1) = some true
      unfold tripartiteShiftFn
      simp [hneg, hxpos]
    have h := hcomp x.1 true hf
    simp only [bitVal, ↓reduceIte] at h
    linarith [(abs_le.mp h).1]
  have hN : ∀ y : {y // y ∈ Nbool}, A.prob y.1 acc ≤ 1 / 3 := by
    intro y
    have hyneg : dec y.1 ∈ negFinset r := (Finset.mem_filter.mp y.2).2
    have hf : tripartiteShiftFn r (decodeAssign (bitsEquivZMod ℓ) y.1) = some false := by
      change tripartiteShiftFn r (dec y.1) = some false
      unfold tripartiteShiftFn
      simp [hyneg]
    have h := hcomp y.1 false hf
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte, sub_zero] at h
    exact (abs_le.mp h).2
  have hhls := hls07_spectral_adversary_query_lb A hstd acc Pbool Nbool Γbool
    (ε := 1 / 3) (B := 2 * Real.sqrt 2) (by norm_num) (by norm_num) (by positivity)
    hP hN hΔ_bool
  rw [hnorm_eq] at hhls
  have hnorm_ge := advMat_opNormQuad_ge hn hq r
  have hc_pos : 0 < cbrtNat n := cbrtNat_pos hn
  have heps_pos : 0 < 1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3)) := by
    have h29 : (1 / 3 : ℝ) * (1 - 1 / 3) = 2 / 9 := by norm_num
    rw [h29]
    have hsq : (2 * Real.sqrt (2 / 9 : ℝ)) ^ 2 = 8 / 9 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (2 / 9 : ℝ)]
  have hmul_lb :
      (1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3))) * ((3 / 4 - 1 / Real.sqrt 3) * cbrtNat n) ≤
        2 * (A.T : ℝ) * (2 * Real.sqrt 2) :=
    (mul_le_mul_of_nonneg_left hnorm_ge heps_pos.le).trans hhls
  have hconst := ab23_rational_constant_gt
  have hstrict : (1 / 600 : ℝ) * (4 * Real.sqrt 2) * cbrtNat n <
      (A.T : ℝ) * (4 * Real.sqrt 2) := by
    have h1 := mul_lt_mul_of_pos_right hconst hc_pos
    linarith
  have h4sq2_pos : (0 : ℝ) < 4 * Real.sqrt 2 := by positivity
  have : (cbrtNat n / 600) * (4 * Real.sqrt 2) < (A.T : ℝ) * (4 * Real.sqrt 2) := by linarith
  exact lt_of_mul_lt_mul_right this h4sq2_pos.le

/-- **Corollary 2 (`AB '23`, Exponential Boolean Separation `deg = O(log N)` vs
`Q_{1/3} = Ω((N / log N)^{1/3})`):**
for every `n ≥ 2`, setting `ℓ = ⌈log₂(n^12)⌉` and `N = 3 n ℓ`, there exists a partial Boolean
function `f̃ : Assignment N → Option Bool` such that:
1. `12 ≤ ℓ`, `2^ℓ < N^12`, and `(9 * ℓ : ℝ) < 108 * Real.logb 2 N`;
2. **Exact polynomial degree `O(log N)`:** `PartialExactDegLe f̃ (9 * ℓ)`;
3. **Bounded-error quantum query complexity `Ω((N / log N)^{1/3})`** directly against
   `PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm` (for both `phaseOracle` and `xorOracle`):
   every `(1 / 3)`-error quantum query algorithm solving `f̃` satisfies both
   `n^{1/3} / 600 < A.T` and `(N / (36 · log₂ N))^{1/3} / 600 < A.T`. -/
theorem ab23_cor2_boolean_exponential_deg_vs_quantum_query_sep {n : ℕ} (hn : 2 ≤ n) :
    let ℓ := Nat.clog 2 (n ^ 12)
    let N := 3 * n * ℓ
    ∃ fBool : Assignment N → Option Bool,
      12 ≤ ℓ ∧
      2 ^ ℓ < N ^ 12 ∧
      ((9 * ℓ : ℕ) : ℝ) < 108 * Real.logb 2 (N : ℝ) ∧
      PartialExactDegLe fBool (9 * ℓ) ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
        (A : QueryAlgorithm N ι) (acc : Finset ι),
        IsStandardOracle A.oracle →
        ComputesPartialBoundedError A acc (1 / 3) fBool →
        (n : ℝ) ^ ((1 : ℝ) / 3) / 600 < (A.T : ℝ) ∧
        ((N : ℝ) / (36 * Real.logb 2 (N : ℝ))) ^ ((1 : ℝ) / 3) / 600 < (A.T : ℝ) := by
  intro ℓ N
  have hn1 : 1 ≤ n := by omega
  have hpow_ge : n ^ 12 ≤ 2 ^ ℓ := Nat.le_pow_clog (by decide : 1 < 2) (n ^ 12)
  have hℓ12 : 12 ≤ ℓ := by
    have h212 : 2 ^ 12 ≤ 2 ^ ℓ := le_trans (Nat.pow_le_pow_left hn 12) hpow_ge
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h212
  have hpow_lt : 2 ^ ℓ < 2 * n ^ 12 := by
    have hℓ_pos : 0 < ℓ := by omega
    have hlt_prev : 2 ^ (ℓ - 1) < n ^ 12 :=
      Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (x := n ^ 12)
        (by have : 2 ^ 12 ≤ n ^ 12 := Nat.pow_le_pow_left hn 12; omega)
    calc 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
          conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
      _ < 2 * n ^ 12 := Nat.mul_lt_mul_of_pos_left hlt_prev (by decide)
  have hN_ge : 36 * n ≤ N := by
    dsimp only [N]
    calc 36 * n = 3 * n * 12 := by ring
      _ ≤ 3 * n * ℓ := Nat.mul_le_mul_left (3 * n) hℓ12
  have h2ell_lt_N12 : 2 ^ ℓ < N ^ 12 := by
    have h2lt : 2 * n ^ 12 ≤ N ^ 12 := by
      have h36 : 2 ≤ 36 ^ 12 := by decide
      calc 2 * n ^ 12 ≤ 36 ^ 12 * n ^ 12 := Nat.mul_le_mul_right _ h36
        _ = (36 * n) ^ 12 := by rw [mul_pow]
        _ ≤ N ^ 12 := Nat.pow_le_pow_left hN_ge 12
    exact lt_of_lt_of_le hpow_lt h2lt
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 72 ≤ N := by omega
    exact_mod_cast (by omega : 0 < N)
  have hell_lt_log : (ℓ : ℝ) < 12 * Real.logb 2 (N : ℝ) := by
    have h1 : (2 : ℝ) ^ (ℓ : ℝ) < ((N : ℝ) ^ 12) := by
      rw [Real.rpow_natCast]
      exact_mod_cast h2ell_lt_N12
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
      Real.logb_pow] at hlog
    simpa using hlog
  have hdeg_lt : ((9 * ℓ : ℕ) : ℝ) < 108 * Real.logb 2 (N : ℝ) := by
    push_cast; linarith
  have h4n3 : 4 * n ^ 3 ≤ 2 ^ ℓ := by
    have h2 : 4 ≤ n ^ 9 := by
      have : 2 ^ 9 ≤ n ^ 9 := Nat.pow_le_pow_left hn 9
      omega
    calc 4 * n ^ 3 ≤ n ^ 9 * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) h2
      _ = n ^ 12 := by ring
      _ ≤ 2 ^ ℓ := hpow_ge
  obtain ⟨r, hgood⟩ := exists_good_rhs_lt_four_mul_n hn1 hpow_ge
  have : NeZero (2 ^ ℓ) := ⟨by positivity⟩
  let fBool : Assignment N → Option Bool :=
    fun x => thresholdSatFn r (decodeAssign (bitsEquivZMod ℓ) x)
  refine ⟨fBool, hℓ12, h2ell_lt_N12, hdeg_lt,
    thresholdSat_bool_exactDeg_le_nine_mul hn1 hgood, fun ι _ _ A acc hstd hcomp => ?_⟩
  have hlb_n : (n : ℝ) ^ ((1 : ℝ) / 3) / 600 < (A.T : ℝ) :=
    encodedTripartiteShift_queryAlg_lb hn1 (by omega) h4n3 r A hstd acc
      (fun x b h => hcomp x b (tripartiteShiftFn_subpromise hn1 r _ b h))
  refine ⟨hlb_n, ?_⟩
  have hlog_pos : 0 < Real.logb 2 (N : ℝ) := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    linarith
  have hfrac_le : (N : ℝ) / (36 * Real.logb 2 (N : ℝ)) ≤ (n : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hN_cast : (N : ℝ) = 3 * (n : ℝ) * (ℓ : ℝ) := by dsimp only [N]; push_cast; ring
    conv_lhs => rw [hN_cast]
    have hmul := mul_le_mul_of_nonneg_left hell_lt_log.le (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ))
    linarith
  have hrpow_le : ((N : ℝ) / (36 * Real.logb 2 (N : ℝ))) ^ ((1 : ℝ) / 3) ≤
      (n : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) hfrac_le (by norm_num)
  linarith

/-- Unbounded-size packaging of Corollary 2 directly in terms of `PartialExactDegLe` and
`PartialStdQ2Le` on `PNP.BBCMWQuantumQueryPolyCore.QueryAlgorithm`: for every threshold `M`, there
exist `N ≥ M`, a partial Boolean function `f̃ : Assignment N → Option Bool`, and degree `d` with
`PartialExactDegLe f̃ d`, `d < 108 · log₂ N`, and every `T` with `PartialStdQ2Le f̃ T` satisfying
`(N / (36 · log₂ N))^{1/3} / 600 < T`. -/
theorem ab23_cor2_unbounded_family (M : ℕ) :
    ∃ (N : ℕ) (fBool : Assignment N → Option Bool) (d : ℕ),
      M ≤ N ∧ 2 ≤ N ∧
      PartialExactDegLe fBool d ∧
      (d : ℝ) < 108 * Real.logb 2 (N : ℝ) ∧
      ∀ T : ℕ, PartialStdQ2Le fBool T →
        ((N : ℝ) / (36 * Real.logb 2 (N : ℝ))) ^ ((1 : ℝ) / 3) / 600 < (T : ℝ) := by
  let n : ℕ := max 2 M
  have hn : 2 ≤ n := le_max_left 2 M
  have hMn : M ≤ n := le_max_right 2 M
  obtain ⟨fBool, hℓ12, _, hdeg_lt, hdeg, hlb⟩ :=
    ab23_cor2_boolean_exponential_deg_vs_quantum_query_sep hn
  let ℓ := Nat.clog 2 (n ^ 12)
  let N := 3 * n * ℓ
  refine ⟨N, fBool, 9 * ℓ, ?_, ?_, hdeg, hdeg_lt, fun T hQ => ?_⟩
  · have : n ≤ N := by
      dsimp only [N]
      calc n = 1 * n * 1 := by ring
        _ ≤ 3 * n * ℓ := Nat.mul_le_mul (Nat.mul_le_mul_right n (by decide)) (by omega)
    exact hMn.trans this
  · dsimp only [N]; nlinarith
  · obtain ⟨m, A, acc, hAT, hstd, hcomp⟩ := hQ
    have hlt := (hlb (Fin m) A acc hstd hcomp).2
    have hAT_r : (A.T : ℝ) ≤ (T : ℝ) := by exact_mod_cast hAT
    linarith

end MainTheorems

end PNP.AB23QuantumQueryVsExactDegreeTheorem
