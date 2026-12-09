/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CELS18BaseCase

/-!
# `CELS '18` Case 1 Downward Induction, Partial Constant Restrictions, & Cases 0–1

This module formalizes the Case 1 downward induction (`CELS '18` §5.2.1, Claims 20–21 & Eq. 25),
partial constant restrictions (`applyConstRestr*`), exterior variable projection (`killOutside`),
and Cases 0 and 1 of `CELS '18` Theorem 16 for Suryajith Chillara, Christian Engels, Nutan Limaye,
and Srikanth Srinivasan, *"A Near-Optimal Depth-Hierarchy Theorem for Small-Depth Multilinear
Circuits"*, *Proc. 59th IEEE Symposium on Foundations of Computer Science (FOCS 2018)*,
`https://doi.org/10.1109/focs.2018.00092` (OA `arXiv:1804.02520`):

1. **Inductive Step — Case 1 Downward Induction (`Section 1`, Claims 20–21 & Eq. 25):**
   - `cels_case1_claim20`, `binomTail_chernoff_le`, `case1_step_ltp`, and `cels_case1_downward_ind`.
2. **Partial Constant Restrictions, Exterior Projection, and Cases 0 & 1 (`Section 2`):**
   - `applyConstRestrLin`, `applyConstRestrProd`, `applyConstRestrTree`, `killOutside`,
     `relrk_killOutside_eq`, `cels_thm16_case0`, and `cels_thm16_case1`.
-/

namespace PNP.CELS18Case1Downward

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.PartialDerivMatrixRankBounds
open PNP.ConstDepthMultilinearCircuitCore
open PNP.CELS18SeriesParallelMultilinearCore
open PNP.CELS18BaseCase

/-!
## Section 1. Inductive Step `Δ > 1`: Case 1 Downward Induction (Claims 20–21 & Eq. 25)
-/

/-- Remaining unrevealed half-segment variables `X̄_{j,γ} = X_{j,γ} \ ⋃_{i ∉ T} V_{i,j,γ}`
in `CELS '18` Case 1. -/
def case1XBar {t M₁ H : Nat} (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (T : Finset (Fin t)) (j : Fin M₁) (γ : Fin 2) : Finset (Fin H) :=
  Finset.univ \ (Finset.univ.filter fun u => ∃ i : Fin t, i ∉ T ∧ u ∈ V i j γ)

/-- Total remaining size `|X̄_j| = |X̄_{j,0}| + |X̄_{j,1}|` in segment `j`. -/
def case1XBarCard {t M₁ H : Nat} (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (T : Finset (Fin t)) (j : Fin M₁) : Nat :=
  (case1XBar V T j 0).card + (case1XBar V T j 1).card

/-- Total number of variables in `Vars(F'_I) ∩ X_j` for a subset `I ⊆ Fin t`. -/
def case1BlockCard {t M₁ H : Nat} (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (I : Finset (Fin t)) (j : Fin M₁) : Nat :=
  ∑ i ∈ I, ((V i j 0).card + (V i j 1).card)

/-- Removing `I` from `T` shrinks `case1XBar V T j γ` by exactly `⋃_{i ∈ I} V i j γ`. -/
theorem case1XBar_sdiff {t M₁ H : Nat} (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (_hdisj : ∀ {i₁ i₂ : Fin t}, i₁ ≠ i₂ → ∀ j γ, Disjoint (V i₁ j γ) (V i₂ j γ))
    {T I : Finset (Fin t)} (_hIT : I ⊆ T) (j : Fin M₁) (γ : Fin 2) :
    case1XBar V (T \ I) j γ = case1XBar V T j γ \ I.biUnion (fun i => V i j γ) := by
  ext u
  unfold case1XBar
  rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff]
  simp only [Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_biUnion, not_exists, not_and]
  constructor
  · intro h
    refine ⟨fun i hiT hu => h i (fun hm => hiT (Finset.mem_sdiff.mp hm).1) hu,
      fun i hiI hu => h i (fun hm => (Finset.mem_sdiff.mp hm).2 hiI) hu⟩
  · rintro ⟨h1, h2⟩ i hi hu
    by_cases hiI : i ∈ I
    · exact h2 i hiI hu
    · exact h1 i (fun hm => hi (Finset.mem_sdiff.mpr ⟨hm, hiI⟩)) hu

/-- Exact cardinality drop of `case1XBarCard` when removing `I ⊆ T`. -/
theorem case1XBarCard_sdiff {t M₁ H : Nat} (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (hdisj : ∀ {i₁ i₂ : Fin t}, i₁ ≠ i₂ → ∀ j γ, Disjoint (V i₁ j γ) (V i₂ j γ))
    {T I : Finset (Fin t)} (hIT : I ⊆ T) (j : Fin M₁) :
    case1XBarCard V (T \ I) j + case1BlockCard V I j = case1XBarCard V T j := by
  have hhalf : ∀ γ : Fin 2,
      (case1XBar V (T \ I) j γ).card + ∑ i ∈ I, (V i j γ).card = (case1XBar V T j γ).card := by
    intro γ
    rw [case1XBar_sdiff V hdisj hIT j γ]
    have hsub : I.biUnion (fun i => V i j γ) ⊆ case1XBar V T j γ := by
      intro u hu
      obtain ⟨i, hiI, hui⟩ := Finset.mem_biUnion.mp hu
      simp only [case1XBar, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
        not_exists, not_and]
      intro i' hi'T hui'
      have hne : i ≠ i' := fun h => hi'T (h ▸ hIT hiI)
      exact Finset.disjoint_left.mp (hdisj hne j γ) hui hui'
    have hcard_bi : (I.biUnion (fun i => V i j γ)).card = ∑ i ∈ I, (V i j γ).card :=
      Finset.card_biUnion fun i₁ _ i₂ _ hne => hdisj hne j γ
    rw [← hcard_bi, Finset.card_sdiff_add_card_eq_card hsub]
  unfold case1XBarCard case1BlockCard
  have hsum : ∑ i ∈ I, ((V i j 0).card + (V i j 1).card) =
      (∑ i ∈ I, (V i j 0).card) + (∑ i ∈ I, (V i j 1).card) := Finset.sum_add_distrib
  have h0 := hhalf 0; have h1 := hhalf 1
  omega

/-- `(a, b)`-goodness invariant for `CELS '18` Case 1 with explicit integer 8th-root scale `D`
(satisfying `D^8 ≤ M < (D+1)^8`, replacing the asymptotic `M^{0.5}` threshold so `X'_j` never
empties even at minimum density `ε = M^{-1/4}`). -/
def Case1ABGood {t M₁ H : Nat} (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (M k D : Nat) (ε : ℝ) (a b : Nat) (S : Finset (Fin M₁)) (T : Finset (Fin t)) : Prop :=
  (M₁ : ℝ) - (a : ℝ) * (31 * (M : ℝ) / (k : ℝ)) - (b : ℝ) * (2 * (D ^ 5 : ℝ)) ≤ (S.card : ℝ) ∧
  ∀ j ∈ S, ((2 * H - case1XBarCard V T j : Nat) : ℝ) ≤
    ((2 * H : Nat) : ℝ) * (2 * ε * (a : ℝ) / (k : ℝ) + (b : ℝ) / (D ^ 5 : ℝ))

private theorem cels_case1_claim20_small {t M M₁ H k : Nat} {ε : ℝ}
    (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (hk : 10 ^ 6 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {T : Finset (Fin t)} {S : Finset (Fin M₁)}
    (hS_ne : S.Nonempty)
    (hxbar_ge : ∀ j ∈ S, (93 / 100 : ℝ) * ((2 * H : Nat) : ℝ) ≤ (case1XBarCard V T j : ℝ))
    (hT_ge : ∀ j ∈ S, (93 / 100 : ℝ) * ε * ((2 * H : Nat) : ℝ) ≤ (case1BlockCard V T j : ℝ))
    (hex : ∀ i ∈ T, ∀ j ∈ S,
      (case1BlockCard V {i} j : ℝ) < (ε / (2 * (k : ℝ))) * ((2 * H : Nat) : ℝ)) :
    ∃ I ⊆ T,
      (∀ j ∈ S, (case1BlockCard V I j : ℝ) ≤ (1 / 3 : ℝ) * (case1XBarCard V T j : ℝ)) ∧
      ((S.filter fun j => (2 * ε / (k : ℝ)) * (case1XBarCard V T j : ℝ) <
          (case1BlockCard V I j : ℝ)).card : ℝ) ≤ (M : ℝ) / (k : ℝ) ∧
      ∃ j ∈ S, (ε / (2 * (k : ℝ))) * (case1XBarCard V T j : ℝ) ≤ (case1BlockCard V I j : ℝ) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let Cand : Finset (Finset (Fin t)) :=
    T.powerset.filter fun I =>
      ∃ j ∈ S, (ε / (2 * (k : ℝ))) * (case1XBarCard V T j : ℝ) ≤ (case1BlockCard V I j : ℝ)
  have hT_mem : T ∈ Cand := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_⟩
    obtain ⟨j₀, hj₀S⟩ := hS_ne
    refine ⟨j₀, hj₀S, ?_⟩
    have hxle : case1XBarCard V T j₀ ≤ 2 * H := by
      unfold case1XBarCard
      have h0 : (case1XBar V T j₀ 0).card ≤ H := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (case1XBar V T j₀ 0)
      have h1 : (case1XBar V T j₀ 1).card ≤ H := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (case1XBar V T j₀ 1)
      omega
    have hxle_r : (case1XBarCard V T j₀ : ℝ) ≤ ((2 * H : Nat) : ℝ) := Nat.cast_le.mpr hxle
    have hrate : ε / (2 * (k : ℝ)) ≤ (93 / 100 : ℝ) * ε := by
      rw [div_le_iff₀ (by positivity)]
      have : (10 ^ 6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hxle_r (show (0 : ℝ) ≤ ε / (2 * (k : ℝ)) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (2 * H))
    linarith [hT_ge j₀ hj₀S]
  obtain ⟨I, hICand, hImin⟩ := Finset.exists_min_image Cand Finset.card ⟨T, hT_mem⟩
  have hIT : I ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hICand).1
  have hIpropC := (Finset.mem_filter.mp hICand).2
  have hI_le : ∀ j ∈ S, (case1BlockCard V I j : ℝ) ≤ (2 * ε / (k : ℝ)) * (case1XBarCard V T j : ℝ) := by
    intro j hjS
    by_cases hI1 : I.card ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hI1 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]
        simp only [case1BlockCard, Finset.sum_empty, Nat.cast_zero]
        positivity
      · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1
        have hi₀T : i₀ ∈ T := hIT (Finset.mem_singleton_self i₀)
        have hlt := hex i₀ hi₀T j hjS
        have hxb := hxbar_ge j hjS
        have hmul := mul_le_mul_of_nonneg_left hxb (show (0 : ℝ) ≤ 2 * ε / (k : ℝ) by positivity)
        have hcoef : ε / (2 * (k : ℝ)) ≤ (2 * ε / (k : ℝ)) * (93 / 100 : ℝ) := by
          have : (0 : ℝ) ≤ ε / (k : ℝ) := by positivity
          linarith [show ε / (2 * (k : ℝ)) = (1 / 2 : ℝ) * (ε / (k : ℝ)) by ring,
            show (2 * ε / (k : ℝ)) * (93 / 100 : ℝ) = (93 / 50 : ℝ) * (ε / (k : ℝ)) by ring]
        have h2 := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (2 * H))
        linarith
    · have hIpos : 0 < I.card := by omega
      obtain ⟨i₁, hi₁I⟩ := Finset.card_pos.mp hIpos
      let I' := I.erase i₁
      have hI'lt : I'.card < I.card := Finset.card_erase_lt_of_mem hi₁I
      have h1lt : ({i₁} : Finset (Fin t)).card < I.card := by simp; omega
      have hnot1 : {i₁} ∉ Cand := fun hm => absurd (hImin {i₁} hm) (by omega)
      have hnot2 : I' ∉ Cand := fun hm => absurd (hImin I' hm) (by omega)
      have hbd1 : (case1BlockCard V {i₁} j : ℝ) <
          (ε / (2 * (k : ℝ))) * (case1XBarCard V T j : ℝ) := by
        by_contra hge; push Not at hge
        exact hnot1 (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (hIT hi₁I)), ⟨j, hjS, hge⟩⟩)
      have hbd2 : (case1BlockCard V I' j : ℝ) <
          (ε / (2 * (k : ℝ))) * (case1XBarCard V T j : ℝ) := by
        by_contra hge; push Not at hge
        exact hnot2 (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset i₁ I).trans hIT), ⟨j, hjS, hge⟩⟩)
      have hadd : case1BlockCard V I j = case1BlockCard V {i₁} j + case1BlockCard V I' j := by
        unfold case1BlockCard
        dsimp only [I']
        rw [Finset.sum_singleton, ← Finset.add_sum_erase I _ hi₁I]
      have hadd_r : (case1BlockCard V I j : ℝ) =
          (case1BlockCard V {i₁} j : ℝ) + (case1BlockCard V I' j : ℝ) := by exact_mod_cast hadd
      have hcoef : (ε / (2 * (k : ℝ))) + (ε / (2 * (k : ℝ))) ≤ 2 * ε / (k : ℝ) := by
        have : (0 : ℝ) ≤ ε / (k : ℝ) := by positivity
        linarith [show ε / (2 * (k : ℝ)) = (1 / 2 : ℝ) * (ε / (k : ℝ)) by ring,
          show 2 * ε / (k : ℝ) = 2 * (ε / (k : ℝ)) by ring]
      have hmul1 := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (case1XBarCard V T j))
      linarith
  refine ⟨I, hIT, ?_, ?_, hIpropC⟩
  · intro j hjS
    have h1 := hI_le j hjS
    have hcoef : 2 * ε / (k : ℝ) ≤ 1 / 3 := by
      rw [div_le_iff₀ hk_pos]
      have : (10 ^ 6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (case1XBarCard V T j))
    linarith
  · have hemp : S.filter (fun j => (2 * ε / (k : ℝ)) * (case1XBarCard V T j : ℝ) <
        (case1BlockCard V I j : ℝ)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨hjS, hgt⟩ := Finset.mem_filter.mp hj
      linarith [hI_le j hjS]
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Deterministic Block Selection (`CELS '18` Claim 20):**
on any `(a, b)`-good state `(S, T)` with `a < a₀ = k / 100` and
`b < b₀ = min (D^3 / 200) (⌊ε * D^5 / 20⌋)`, there exists `I ⊆ T` satisfying:
(a) `∀ j ∈ S, |V_I ∩ X̄_j| ≤ (1/3) |X̄_j|`,
(b) `|{j ∈ S | |V_I ∩ X̄_j| > (2ε/k) |X̄_j|}| ≤ M / k`, and
(c) `∃ j ∈ S, |V_I ∩ X̄_j| ≥ (ε/(2k)) |X̄_j|`. -/
theorem cels_case1_claim20 {t M₁ M k D H : Nat} {ε : ℝ}
    (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (hdisj : ∀ {i₁ i₂ : Fin t}, i₁ ≠ i₂ → ∀ j γ, Disjoint (V i₁ j γ) (V i₂ j γ))
    (hH : 1 ≤ H) (hk : 10 ^ 6 ≤ k) (hD_pos : 1 ≤ D) (hD8 : D ^ 8 ≤ M)
    (hM₁ : M ≤ 8 * M₁)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hdens : ∀ j : Fin M₁, ε * ((2 * H : Nat) : ℝ) ≤ (case1BlockCard V Finset.univ j : ℝ))
    (hshat : ∀ (i : Fin t) (j : Fin M₁),
      ((V i j 0).card + (V i j 1).card : ℝ) ≤ ((2 * H : Nat) : ℝ) / 4)
    (hlight : ∀ i : Fin t,
      ((Finset.univ.filter fun j : Fin M₁ =>
        (ε / (k : ℝ)) * ((2 * H : Nat) : ℝ) ≤ ((V i j 0).card + (V i j 1).card : ℝ)).card : ℝ) ≤
        (M : ℝ) / (k : ℝ))
    {a b : Nat} {S : Finset (Fin M₁)} {T : Finset (Fin t)}
    (hgood : Case1ABGood V M k D ε a b S T)
    (ha : (a : ℝ) < (k : ℝ) / 500)
    (hb1 : (b : ℝ) ≤ (D ^ 3 : ℝ) / 200)
    (hb2 : (b : ℝ) ≤ ε * (D ^ 5 : ℝ) / 20) :
    S.Nonempty ∧
    (∀ j ∈ S, (93 / 100 : ℝ) * ((2 * H : Nat) : ℝ) ≤ (case1XBarCard V T j : ℝ)) ∧
    ∃ I ⊆ T,
      (∀ j ∈ S, (case1BlockCard V I j : ℝ) ≤ (1 / 3 : ℝ) * (case1XBarCard V T j : ℝ)) ∧
      ((S.filter fun j => (2 * ε / (k : ℝ)) * (case1XBarCard V T j : ℝ) <
          (case1BlockCard V I j : ℝ)).card : ℝ) ≤ (M : ℝ) / (k : ℝ) ∧
      ∃ j ∈ S, (ε / (2 * (k : ℝ))) * (case1XBarCard V T j : ℝ) ≤ (case1BlockCard V I j : ℝ) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_r : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD_pos
  have hD5_pos : (0 : ℝ) < (D ^ 5 : ℝ) := by positivity
  have hM_ge_D8 : (D ^ 8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hD8
  have hM1_ge : (M : ℝ) / 8 ≤ (M₁ : ℝ) := by
    have hM1_r : (M : ℝ) ≤ 8 * (M₁ : ℝ) := by exact_mod_cast hM₁
    linarith
  have h2H_pos : (0 : ℝ) < ((2 * H : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_card : (M : ℝ) / 20 ≤ (S.card : ℝ) := by
    have h1 : (a : ℝ) * (31 * (M : ℝ) / (k : ℝ)) ≤ (31 / 500 : ℝ) * (M : ℝ) := by
      have : 31 * (M : ℝ) / (k : ℝ) ≥ 0 := by positivity
      have ha' : (a : ℝ) * (31 * (M : ℝ) / (k : ℝ)) ≤ ((k : ℝ) / 500) * (31 * (M : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_of_lt ha) this
      have hsimp : ((k : ℝ) / 500) * (31 * (M : ℝ) / (k : ℝ)) = (31 / 500 : ℝ) * (M : ℝ) := by
        field_simp [ne_of_gt hk_pos]
      linarith
    have h2 : (b : ℝ) * (2 * (D ^ 5 : ℝ)) ≤ (M : ℝ) / 100 := by
      have hmul : (b : ℝ) * (2 * (D ^ 5 : ℝ)) ≤ ((D ^ 3 : ℝ) / 200) * (2 * (D ^ 5 : ℝ)) :=
        mul_le_mul_of_nonneg_right hb1 (by positivity)
      have hsimp : ((D ^ 3 : ℝ) / 200) * (2 * (D ^ 5 : ℝ)) = (D ^ 8 : ℝ) / 100 := by ring
      linarith
    linarith [hgood.1]
  have hS_ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hSe
    rw [hSe, Finset.card_empty, Nat.cast_zero] at hS_card
    have hD8_pos : (1 : ℝ) ≤ (D ^ 8 : ℝ) := one_le_pow₀ hD_r
    linarith
  have hxbar_ge : ∀ j ∈ S, (93 / 100 : ℝ) * ((2 * H : Nat) : ℝ) ≤ (case1XBarCard V T j : ℝ) := by
    intro j hj
    have hloss := hgood.2 j hj
    have hxle : case1XBarCard V T j ≤ 2 * H := by
      unfold case1XBarCard
      have h0 : (case1XBar V T j 0).card ≤ H := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (case1XBar V T j 0)
      have h1 : (case1XBar V T j 1).card ≤ H := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (case1XBar V T j 1)
      omega
    have hsub_r : ((2 * H - case1XBarCard V T j : Nat) : ℝ) =
        ((2 * H : Nat) : ℝ) - (case1XBarCard V T j : ℝ) := Nat.cast_sub hxle
    rw [hsub_r] at hloss
    have ha_t : 2 * ε * (a : ℝ) / (k : ℝ) ≤ (1 / 50 : ℝ) * ε := by
      have hdiv : (a : ℝ) / (k : ℝ) ≤ 1 / 100 := (div_le_iff₀ hk_pos).mpr (by linarith)
      have := mul_le_mul_of_nonneg_left hdiv (by linarith : (0 : ℝ) ≤ 2 * ε)
      linarith [show 2 * ε * ((a : ℝ) / (k : ℝ)) = 2 * ε * (a : ℝ) / (k : ℝ) by ring]
    have hb_t : (b : ℝ) / (D ^ 5 : ℝ) ≤ (1 / 20 : ℝ) * ε := (div_le_iff₀ hD5_pos).mpr (by linarith)
    have htot_loss : 2 * ε * (a : ℝ) / (k : ℝ) + (b : ℝ) / (D ^ 5 : ℝ) ≤ (7 / 100 : ℝ) := by
      nlinarith
    nlinarith
  refine ⟨hS_ne, hxbar_ge, ?_⟩
  by_cases hex : ∃ i₀ ∈ T, ∃ j₀ ∈ S,
      (ε / (2 * (k : ℝ))) * ((2 * H : Nat) : ℝ) ≤ (case1BlockCard V {i₀} j₀ : ℝ)
  · obtain ⟨i₀, hi₀T, j₀, hj₀S, hbig⟩ := hex
    refine ⟨{i₀}, Finset.singleton_subset_iff.mpr hi₀T, ?_, ?_, j₀, hj₀S, ?_⟩
    · intro j hj
      have hsh := hshat i₀ j
      have hxb := hxbar_ge j hj
      simp only [case1BlockCard, Finset.sum_singleton]
      have hcast : (((V i₀ j 0).card + (V i₀ j 1).card : Nat) : ℝ) =
          ((V i₀ j 0).card : ℝ) + ((V i₀ j 1).card : ℝ) := by push_cast; rfl
      linarith
    · have hsub_f : (S.filter fun j => (2 * ε / (k : ℝ)) * (case1XBarCard V T j : ℝ) <
          (case1BlockCard V {i₀} j : ℝ)) ⊆
          Finset.univ.filter fun j : Fin M₁ =>
            (ε / (k : ℝ)) * ((2 * H : Nat) : ℝ) ≤ ((V i₀ j 0).card + (V i₀ j 1).card : ℝ) := by
        intro j hj
        obtain ⟨hjS, hgt⟩ := Finset.mem_filter.mp hj
        simp only [case1BlockCard, Finset.sum_singleton] at hgt
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hxb := hxbar_ge j hjS
        have hmul : (ε / (k : ℝ)) * ((2 * H : Nat) : ℝ) ≤
            (2 * ε / (k : ℝ)) * (case1XBarCard V T j : ℝ) := by
          have h1 : (ε / (k : ℝ)) ≤ (2 * ε / (k : ℝ)) * (93 / 100 : ℝ) := by
            have : (0 : ℝ) ≤ ε / (k : ℝ) := by positivity
            linarith [show (2 * ε / (k : ℝ)) * (93 / 100 : ℝ) = (93 / 50 : ℝ) * (ε / (k : ℝ)) by ring]
          have h2 : (2 * ε / (k : ℝ)) * ((93 / 100 : ℝ) * ((2 * H : Nat) : ℝ)) ≤
              (2 * ε / (k : ℝ)) * (case1XBarCard V T j : ℝ) :=
            mul_le_mul_of_nonneg_left hxb (by positivity)
          nlinarith
        have hcast : (((V i₀ j 0).card + (V i₀ j 1).card : Nat) : ℝ) =
            ((V i₀ j 0).card : ℝ) + ((V i₀ j 1).card : ℝ) := by push_cast; rfl
        linarith
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub_f)) (hlight i₀)
    · have hxle : case1XBarCard V T j₀ ≤ 2 * H := by
        unfold case1XBarCard
        have h0 : (case1XBar V T j₀ 0).card ≤ H := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (case1XBar V T j₀ 0)
        have h1 : (case1XBar V T j₀ 1).card ≤ H := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (case1XBar V T j₀ 1)
        omega
      have hxle_r : (case1XBarCard V T j₀ : ℝ) ≤ ((2 * H : Nat) : ℝ) := Nat.cast_le.mpr hxle
      have := mul_le_mul_of_nonneg_left hxle_r (show (0 : ℝ) ≤ ε / (2 * (k : ℝ)) by positivity)
      linarith
  · push Not at hex
    have hT_ge : ∀ j ∈ S, (93 / 100 : ℝ) * ε * ((2 * H : Nat) : ℝ) ≤ (case1BlockCard V T j : ℝ) := by
      intro j hjS
      have hdrop : case1BlockCard V Finset.univ j =
          case1BlockCard V T j + case1BlockCard V (Finset.univ \ T) j := by
        unfold case1BlockCard
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      have hdiff_card : case1BlockCard V (Finset.univ \ T) j = 2 * H - case1XBarCard V T j := by
        have hsd := case1XBarCard_sdiff V hdisj (Finset.subset_univ (Finset.univ \ T)) j
        have heq_t : (Finset.univ : Finset (Fin t)) \ (Finset.univ \ T) = T := by
          ext i; simp
        rw [heq_t] at hsd
        have huniv : case1XBarCard V Finset.univ j = 2 * H := by
          unfold case1XBarCard case1XBar
          simp [Fintype.card_fin]; omega
        rw [huniv] at hsd; omega
      have hloss := hgood.2 j hjS
      have hdens0 := hdens j
      have ha_t : 2 * ε * (a : ℝ) / (k : ℝ) ≤ (1 / 50 : ℝ) * ε := by
        have hdiv : (a : ℝ) / (k : ℝ) ≤ 1 / 100 := (div_le_iff₀ hk_pos).mpr (by linarith)
        have := mul_le_mul_of_nonneg_left hdiv (by linarith : (0 : ℝ) ≤ 2 * ε)
        linarith [show 2 * ε * ((a : ℝ) / (k : ℝ)) = 2 * ε * (a : ℝ) / (k : ℝ) by ring]
      have hb_t : (b : ℝ) / (D ^ 5 : ℝ) ≤ (1 / 20 : ℝ) * ε := (div_le_iff₀ hD5_pos).mpr (by linarith)
      have hdrop_r : (case1BlockCard V Finset.univ j : ℝ) =
          (case1BlockCard V T j : ℝ) + ((2 * H - case1XBarCard V T j : Nat) : ℝ) := by
        rw [← hdiff_card]; exact_mod_cast hdrop
      have hmul := mul_le_mul_of_nonneg_right
        (show 2 * ε * (a : ℝ) / (k : ℝ) + (b : ℝ) / (D ^ 5 : ℝ) ≤ (7 / 100 : ℝ) * ε by linarith)
        (Nat.cast_nonneg (2 * H))
      linarith
    exact cels_case1_claim20_small (M := M) V hk hε0 hε1 hS_ne hxbar_ge hT_ge hex

/-- Exact lower tail `Pr[Bin(n, p) < r]` defined recursively for downward induction. -/
def binomTail (p : ℝ) : Nat → Nat → ℝ
  | _, 0 => 0
  | 0, _ + 1 => 1
  | n + 1, r + 1 => p * binomTail p n r + (1 - p) * binomTail p n (r + 1)

/-- Lower-tail binomial probability `binomTail p n r` is nonnegative for `p ∈ [0, 1]`. -/
theorem binomTail_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n r, 0 ≤ binomTail p n r
  | _, 0 => by simp [binomTail]
  | 0, _ + 1 => zero_le_one
  | n + 1, r + 1 =>
      add_nonneg (mul_nonneg hp0 (binomTail_nonneg hp0 hp1 n r))
        (mul_nonneg (by linarith) (binomTail_nonneg hp0 hp1 n (r + 1)))

/-- `binomTail p n r` is monotone nondecreasing in the threshold `r`. -/
theorem binomTail_mono_r {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n r, binomTail p n r ≤ binomTail p n (r + 1)
  | n, 0 => by simpa [binomTail] using binomTail_nonneg hp0 hp1 n 1
  | 0, _ + 1 => le_refl 1
  | n + 1, r + 1 =>
      add_le_add (mul_le_mul_of_nonneg_left (binomTail_mono_r hp0 hp1 n r) hp0)
        (mul_le_mul_of_nonneg_left (binomTail_mono_r hp0 hp1 n (r + 1)) (by linarith))

private theorem binomTail_mgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n r, binomTail p n r ≤ Real.exp (r : ℝ) * (1 - p + p * Real.exp (-1)) ^ n
  | _, 0 => by
      simp only [binomTail]
      refine mul_nonneg (Real.exp_nonneg _) (pow_nonneg ?_ _)
      have : 0 ≤ p * Real.exp (-1) := mul_nonneg hp0 (Real.exp_nonneg _)
      linarith
  | 0, r + 1 => by
      simp only [binomTail, pow_zero, mul_one]
      exact Real.one_le_exp (Nat.cast_nonneg _)
  | n + 1, r + 1 => by
      simp only [binomTail, pow_succ]
      have h1 := binomTail_mgf_le hp0 hp1 n r
      have h2 := binomTail_mgf_le hp0 hp1 n (r + 1)
      have hexp_succ : Real.exp ((r + 1 : Nat) : ℝ) * Real.exp (-1) = Real.exp (r : ℝ) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hstep : p * binomTail p n r + (1 - p) * binomTail p n (r + 1) ≤
          p * (Real.exp (r : ℝ) * (1 - p + p * Real.exp (-1)) ^ n) +
          (1 - p) * (Real.exp ((r + 1 : Nat) : ℝ) * (1 - p + p * Real.exp (-1)) ^ n) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hp0) (mul_le_mul_of_nonneg_left h2 (by linarith))
      refine le_trans hstep (le_of_eq ?_)
      rw [← hexp_succ]; ring

/-- Elementary Chernoff lower tail for `binomTail`: if `(r : ℝ) ≤ (n : ℝ) * p / 5`, then
`binomTail p n r ≤ exp(-(2/5) * n * p)`. -/
theorem binomTail_chernoff_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n r : Nat}
    (hr : (r : ℝ) ≤ (n : ℝ) * p / 5) :
    binomTail p n r ≤ Real.exp (-(2 / 5 : ℝ) * (n : ℝ) * p) := by
  have he_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hs
    linarith
  have hem1 : Real.exp (-1) ≤ 2 / 5 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
    linarith
  have hbase : 1 - p + p * Real.exp (-1) ≤ Real.exp (-(3 / 5 : ℝ) * p) := by
    have h1 : 1 - p + p * Real.exp (-1) ≤ 1 + (-(3 / 5 : ℝ) * p) := by nlinarith
    exact le_trans h1 (by simpa [add_comm] using Real.add_one_le_exp (-(3 / 5 : ℝ) * p))
  have hbase_nn : 0 ≤ 1 - p + p * Real.exp (-1) := by
    have : 0 ≤ p * Real.exp (-1) := mul_nonneg hp0 (Real.exp_nonneg _)
    linarith
  calc
    binomTail p n r ≤ Real.exp (r : ℝ) * (1 - p + p * Real.exp (-1)) ^ n :=
      binomTail_mgf_le hp0 hp1 n r
    _ ≤ Real.exp (r : ℝ) * (Real.exp (-(3 / 5 : ℝ) * p)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn hbase n) (Real.exp_nonneg _)
    _ = Real.exp ((r : ℝ) + (n : ℝ) * (-(3 / 5 : ℝ) * p)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (-(2 / 5 : ℝ) * (n : ℝ) * p) :=
      Real.exp_le_exp.mpr (by linarith)

/-- Uniform probability distribution supported on a nonempty finite subset `s : Finset α`. -/
noncomputable def finsetUniform {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (hne : s.Nonempty) : FinProbSpace α where
  prob x := if x ∈ s then (s.card : ℝ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun x => x ∈ s)]
    have hf : Finset.univ.filter (fun x : α => x ∈ s) = s := by ext x; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    exact mul_inv_cancel₀ (ne_of_gt hpos)

/-- Point-mass lookup for the uniform distribution `finsetUniform s hne`. -/
@[simp] theorem finsetUniform_prob {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (hne : s.Nonempty) (x : α) :
    (finsetUniform s hne).prob x = if x ∈ s then (s.card : ℝ)⁻¹ else 0 := rfl

/-- Per-segment uniform product distribution on `X̄_j^0 × X̄_j^1` for `j ∈ S` (and point mass
at `(0, 0)` outside `S`), keeping the ambient sample type fixed as `Fin M₁ → Fin H × Fin H`. -/
noncomputable def case1CoordProb {t M₁ H : Nat} (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (hH : 0 < H) (T : Finset (Fin t)) (S : Finset (Fin M₁)) (j : Fin M₁) :
    FinProbSpace (Fin H × Fin H) :=
  if _ : j ∈ S then
    if hne : (case1XBar V T j 0).Nonempty ∧ (case1XBar V T j 1).Nonempty then
      finsetUniform (case1XBar V T j 0 ×ˢ case1XBar V T j 1) (hne.1.product hne.2)
    else finsetUniform ({(⟨0, hH⟩, ⟨0, hH⟩)} : Finset (Fin H × Fin H)) (Finset.singleton_nonempty _)
  else finsetUniform ({(⟨0, hH⟩, ⟨0, hH⟩)} : Finset (Fin H × Fin H)) (Finset.singleton_nonempty _)

/-- Joint product probability space over all `M₁` segments at state `(S, T)`. -/
noncomputable def case1Space {t M₁ H : Nat} (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (hH : 0 < H) (T : Finset (Fin t)) (S : Finset (Fin M₁)) :
    FinProbSpace (Fin M₁ → Fin H × Fin H) :=
  FinProbSpace.pi (case1CoordProb V hH T S)

/-- Parity of live variables in factor `i` given base parity `c i`, active segment set `S`,
and `E_3`-segment choices `ω : Fin M₁ → Fin H × Fin H`. -/
def case1FactorOdd {t M₁ H : Nat} (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (S : Finset (Fin M₁)) (c : Fin t → Bool) (i : Fin t) (ω : Fin M₁ → Fin H × Fin H) : Bool :=
  xor (c i) (decide
    (((S.filter fun j => (ω j).1 ∈ V i j 0).card +
      (S.filter fun j => (ω j).2 ∈ V i j 1).card) % 2 = 1))

/-- Number of factors `i ∈ T` with odd live-variable parity under `(S, c, ω)`. -/
def case1OddCount {t M₁ H : Nat} (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (S : Finset (Fin M₁)) (T : Finset (Fin t)) (c : Fin t → Bool)
    (ω : Fin M₁ → Fin H × Fin H) : Nat :=
  (T.filter fun i => case1FactorOdd V S c i ω = true).card

/-- Single-segment hit parity indicator for factor block `I`: whether `(ω j).1 ∈ A_0` XOR `(ω j).2 ∈ A_1`. -/
def case1SegHitParity {t M₁ H : Nat} (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (I : Finset (Fin t)) (S : Finset (Fin M₁)) (j : Fin M₁) (u : Fin H × Fin H) : Bool :=
  if j ∈ S then
    xor (decide (u.1 ∈ I.biUnion fun i => V i j 0)) (decide (u.2 ∈ I.biUnion fun i => V i j 1))
  else false

/-- Single-segment survival predicate: neither half of segment `j` hits any factor in `I`. -/
def case1SegSurv {t M₁ H : Nat} (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (I : Finset (Fin t)) (j : Fin M₁) (u : Fin H × Fin H) : Bool :=
  decide (u.1 ∉ I.biUnion (fun i => V i j 0) ∧ u.2 ∉ I.biUnion (fun i => V i j 1))

private lemma case1_xbar_half_ge {t M₁ H : Nat} (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    {T : Finset (Fin t)} {j : Fin M₁}
    (hxb : (93 / 100 : ℝ) * ((2 * H : Nat) : ℝ) ≤ (case1XBarCard V T j : ℝ)) (γ : Fin 2) :
    (86 / 100 : ℝ) * (H : ℝ) ≤ ((case1XBar V T j γ).card : ℝ) := by
  have hle0 : (case1XBar V T j 0).card ≤ H := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (case1XBar V T j 0)
  have hle1 : (case1XBar V T j 1).card ≤ H := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (case1XBar V T j 1)
  have hsum : (case1XBarCard V T j : ℝ) =
      ((case1XBar V T j 0).card : ℝ) + ((case1XBar V T j 1).card : ℝ) := by
    unfold case1XBarCard; push_cast; rfl
  have h2H : ((2 * H : Nat) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
  have h0r : ((case1XBar V T j 0).card : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hle0
  have h1r : ((case1XBar V T j 1).card : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hle1
  fin_cases γ
  · simp only [Fin.zero_eta]; linarith
  · simp only [Fin.mk_one]; linarith

private lemma finset_sum_pm1_subset {α : Type*} [DecidableEq α] {A X : Finset α} (hAX : A ⊆ X) :
    (∑ a ∈ X, if a ∈ A then (-1 : ℝ) else 1) = (X.card : ℝ) - 2 * (A.card : ℝ) := by
  rw [← Finset.sum_filter_add_sum_filter_not X (fun a => a ∈ A)]
  have hf1 : X.filter (fun a => a ∈ A) = A := by
    ext a; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hAX h, h⟩⟩
  have hf2 : (X.filter (fun a => a ∉ A)).card = X.card - A.card := by
    have hdis : Disjoint A (X.filter fun a => a ∉ A) :=
      Finset.disjoint_left.mpr fun a ha h2 => (Finset.mem_filter.mp h2).2 ha
    have hun : A ∪ X.filter (fun a => a ∉ A) = X := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]
      by_cases ha : a ∈ A
      · exact ⟨fun _ => hAX ha, fun _ => Or.inl ha⟩
      · simp [ha]
    have hc := Finset.card_union_of_disjoint hdis; rw [hun] at hc; omega
  rw [hf1]
  have h1 : ∑ a ∈ A, (if a ∈ A then (-1 : ℝ) else 1) = -(A.card : ℝ) := by
    trans ∑ _a ∈ A, (-1 : ℝ)
    · exact Finset.sum_congr rfl fun a ha => by simp [ha]
    · rw [Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ a ∈ X.filter (fun a => a ∉ A), (if a ∈ A then (-1 : ℝ) else 1) =
      ((X.card - A.card : Nat) : ℝ) := by
    trans ∑ _a ∈ X.filter (fun a => a ∉ A), (1 : ℝ)
    · exact Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2]
    · rw [Finset.sum_const, nsmul_eq_mul, hf2, mul_one]
  have hsub : ((X.card - A.card : Nat) : ℝ) = (X.card : ℝ) - (A.card : ℝ) :=
    Nat.cast_sub (Finset.card_le_card hAX)
  linarith

private lemma case1_seg_unbias_ge {t M₁ H : Nat}
    (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (hdisj : ∀ {i₁ i₂ : Fin t}, i₁ ≠ i₂ → ∀ j γ, Disjoint (V i₁ j γ) (V i₂ j γ))
    (hH : 0 < H) {T I : Finset (Fin t)} (hIT : I ⊆ T) {S : Finset (Fin M₁)} {j : Fin M₁}
    (hjS : j ∈ S)
    (hxb : (93 / 100 : ℝ) * ((2 * H : Nat) : ℝ) ≤ (case1XBarCard V T j : ℝ))
    (hblk : (case1BlockCard V I j : ℝ) ≤ (1 / 3 : ℝ) * (case1XBarCard V T j : ℝ)) :
    (1 / 8 : ℝ) * ((case1BlockCard V I j : ℝ) / (case1XBarCard V T j : ℝ)) ≤
      boolUnbias (case1CoordProb V hH T S j) (case1SegHitParity V I S j) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have h0_ge := case1_xbar_half_ge V hxb 0
  have h1_ge := case1_xbar_half_ge V hxb 1
  have h0_ne : (case1XBar V T j 0).Nonempty := Finset.card_pos.mp (by
    by_contra h; push Not at h
    have h0 : ((case1XBar V T j 0).card : ℝ) = 0 := by
      have : (case1XBar V T j 0).card = 0 := by omega
      exact_mod_cast this
    linarith)
  have h1_ne : (case1XBar V T j 1).Nonempty := Finset.card_pos.mp (by
    by_contra h; push Not at h
    have h1 : ((case1XBar V T j 1).card : ℝ) = 0 := by
      have : (case1XBar V T j 1).card = 0 := by omega
      exact_mod_cast this
    linarith)
  let A0 : Finset (Fin H) := I.biUnion fun i => V i j 0
  let A1 : Finset (Fin H) := I.biUnion fun i => V i j 1
  let X0 : Finset (Fin H) := case1XBar V T j 0
  let X1 : Finset (Fin H) := case1XBar V T j 1
  have hA0_sub : A0 ⊆ X0 := fun u hu => by
    obtain ⟨i, hiI, hui⟩ := Finset.mem_biUnion.mp hu
    simp only [X0, case1XBar, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
      not_exists, not_and]
    intro i' hi'T hui'
    have hne : i ≠ i' := fun h => hi'T (h ▸ hIT hiI)
    exact Finset.disjoint_left.mp (hdisj hne j 0) hui hui'
  have hA1_sub : A1 ⊆ X1 := fun u hu => by
    obtain ⟨i, hiI, hui⟩ := Finset.mem_biUnion.mp hu
    simp only [X1, case1XBar, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
      not_exists, not_and]
    intro i' hi'T hui'
    have hne : i ≠ i' := fun h => hi'T (h ▸ hIT hiI)
    exact Finset.disjoint_left.mp (hdisj hne j 1) hui hui'
  have hA0_card : A0.card = ∑ i ∈ I, (V i j 0).card :=
    Finset.card_biUnion fun i₁ _ i₂ _ hne => hdisj hne j 0
  have hA1_card : A1.card = ∑ i ∈ I, (V i j 1).card :=
    Finset.card_biUnion fun i₁ _ i₂ _ hne => hdisj hne j 1
  have hblk_eq : (case1BlockCard V I j : ℝ) = (A0.card : ℝ) + (A1.card : ℝ) := by
    have : case1BlockCard V I j = A0.card + A1.card := by
      unfold case1BlockCard; rw [hA0_card, hA1_card, Finset.sum_add_distrib]
    exact_mod_cast this
  set p0 : ℝ := (A0.card : ℝ) / (X0.card : ℝ)
  set p1 : ℝ := (A1.card : ℝ) / (X1.card : ℝ)
  have hX0_pos : (0 : ℝ) < (X0.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h0_ne)
  have hX1_pos : (0 : ℝ) < (X1.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h1_ne)
  have hp0_nn : 0 ≤ p0 := by positivity
  have hp1_nn : 0 ≤ p1 := by positivity
  -- Compute `Pr[W = false] - Pr[W = true] = (1 - 2 p0) * (1 - 2 p1)`.
  have hcoord : case1CoordProb V hH T S j =
      finsetUniform (X0 ×ˢ X1) (h0_ne.product h1_ne) := by
    unfold case1CoordProb; simp only [hjS, ↓reduceDIte, h0_ne, h1_ne, and_self]; rfl
  have hbias_eq : boolBias (case1CoordProb V hH T S j) (case1SegHitParity V I S j) =
      |1 - 2 * p0| * |1 - 2 * p1| := by
    rw [hcoord, ← abs_mul]
    unfold boolBias
    rw [← expect_neg_one_pow_bool]
    congr 1
    unfold FinProbSpace.expect finsetUniform
    simp only [Finset.card_product, Nat.cast_mul]
    have hsplit : ∑ u : Fin H × Fin H,
        (if u ∈ X0 ×ˢ X1 then ((X0.card : ℝ) * (X1.card : ℝ))⁻¹ else 0) *
          (if case1SegHitParity V I S j u then (-1 : ℝ) else 1) =
        ((X0.card : ℝ) * (X1.card : ℝ))⁻¹ *
          ((∑ a ∈ X0, if a ∈ A0 then (-1 : ℝ) else 1) *
           (∑ b ∈ X1, if b ∈ A1 then (-1 : ℝ) else 1)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      have hite : ∀ u : Fin H × Fin H,
          (if u ∈ X0 ×ˢ X1 then ((X0.card : ℝ) * (X1.card : ℝ))⁻¹ else 0) *
            (if case1SegHitParity V I S j u then (-1 : ℝ) else 1) =
          if u ∈ X0 ×ˢ X1 then ((X0.card : ℝ) * (X1.card : ℝ))⁻¹ *
            (if case1SegHitParity V I S j u then (-1 : ℝ) else 1) else 0 := by
        intro u; split_ifs <;> ring
      simp_rw [hite]
      rw [← Finset.sum_filter (s := Finset.univ) (p := fun u => u ∈ X0 ×ˢ X1)]
      have hfu : Finset.univ.filter (fun u : Fin H × Fin H => u ∈ X0 ×ˢ X1) = X0 ×ˢ X1 := by
        ext u; simp
      rw [hfu, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [case1SegHitParity, hjS, ↓reduceIte]
      by_cases ha : a ∈ A0 <;> by_cases hb : b ∈ A1 <;>
        simp [ha, hb, A0, A1]
    rw [hsplit, finset_sum_pm1_subset hA0_sub, finset_sum_pm1_subset hA1_sub]
    dsimp only [p0, p1]; field_simp [ne_of_gt hX0_pos, ne_of_gt hX1_pos]
  -- Bound `p0, p1 ≤ 4/5` from `|A0| + |A1| ≤ (1/3) * (|X0| + |X1|)` and `|Xγ| ≥ (43/100) * (|X0| + |X1|)`.
  have hxb_sum : (case1XBarCard V T j : ℝ) = (X0.card : ℝ) + (X1.card : ℝ) := by
    unfold case1XBarCard; push_cast; rfl
  have hXle2H : (case1XBarCard V T j : ℝ) ≤ 2 * (H : ℝ) := by
    have h0 : X0.card ≤ H := by simpa [Fintype.card_fin] using Finset.card_le_univ X0
    have h1 : X1.card ≤ H := by simpa [Fintype.card_fin] using Finset.card_le_univ X1
    have h0r : (X0.card : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr h0
    have h1r : (X1.card : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr h1
    linarith
  have hp0_le : p0 ≤ 4 / 5 := by
    rw [div_le_iff₀ hX0_pos]
    have hA0_le : (A0.card : ℝ) ≤ (1 / 3 : ℝ) * (case1XBarCard V T j : ℝ) := by
      have : (0 : ℝ) ≤ (A1.card : ℝ) := Nat.cast_nonneg _; linarith
    linarith
  have hp1_le : p1 ≤ 4 / 5 := by
    rw [div_le_iff₀ hX1_pos]
    have hA1_le : (A1.card : ℝ) ≤ (1 / 3 : ℝ) * (case1XBarCard V T j : ℝ) := by
      have : (0 : ℝ) ≤ (A0.card : ℝ) := Nat.cast_nonneg _; linarith
    linarith
  set q0 : ℝ := min p0 (1 - p0)
  set q1 : ℝ := min p1 (1 - p1)
  have hq0_ge : p0 / 4 ≤ q0 := le_min (by linarith) (by linarith)
  have hq1_ge : p1 / 4 ≤ q1 := le_min (by linarith) (by linarith)
  have hq0_le : q0 ≤ 1 / 2 := by
    dsimp only [q0]
    rcases le_total p0 (1 - p0) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hq1_le : q1 ≤ 1 / 2 := by
    dsimp only [q1]
    rcases le_total p1 (1 - p1) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hq0_nn : 0 ≤ q0 := le_min hp0_nn (by linarith)
  have hq1_nn : 0 ≤ q1 := le_min hp1_nn (by linarith)
  have habs0 : |1 - 2 * p0| = 1 - 2 * q0 := by
    dsimp only [q0]
    rcases le_total p0 (1 - p0) with h | h
    · rw [min_eq_left h, abs_of_nonneg (by linarith)]
    · rw [min_eq_right h, abs_of_nonpos (by linarith)]; ring
  have habs1 : |1 - 2 * p1| = 1 - 2 * q1 := by
    dsimp only [q1]
    rcases le_total p1 (1 - p1) with h | h
    · rw [min_eq_left h, abs_of_nonneg (by linarith)]
    · rw [min_eq_right h, abs_of_nonpos (by linarith)]; ring
  have hprod_le : |1 - 2 * p0| * |1 - 2 * p1| ≤ 1 - q0 - q1 := by
    rw [habs0, habs1]
    have h4 : 4 * q0 * q1 ≤ q0 + q1 := by nlinarith
    nlinarith
  have hunbias_eq : boolUnbias (case1CoordProb V hH T S j) (case1SegHitParity V I S j) =
      (1 - boolBias (case1CoordProb V hH T S j) (case1SegHitParity V I S j)) / 2 := by
    linarith [bias_add_two_unbias (case1CoordProb V hH T S j) (case1SegHitParity V I S j)]
  have hp_sum_ge : (case1BlockCard V I j : ℝ) / (case1XBarCard V T j : ℝ) ≤ p0 + p1 := by
    have hxb_pos : (0 : ℝ) < (case1XBarCard V T j : ℝ) := by linarith
    have h0 : (A0.card : ℝ) / (case1XBarCard V T j : ℝ) ≤ p0 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hX0_pos (by linarith)
    have h1 : (A1.card : ℝ) / (case1XBarCard V T j : ℝ) ≤ p1 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hX1_pos (by linarith)
    rw [hblk_eq, add_div]; linarith
  rw [hunbias_eq, hbias_eq]; linarith

private lemma case1_seg_not_surv_prob_le {t M₁ H : Nat}
    (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (hdisj : ∀ {i₁ i₂ : Fin t}, i₁ ≠ i₂ → ∀ j γ, Disjoint (V i₁ j γ) (V i₂ j γ))
    (hH : 0 < H) {T I : Finset (Fin t)} (_hIT : I ⊆ T) {S : Finset (Fin M₁)} {j : Fin M₁}
    (hjS : j ∈ S)
    (hxb : (93 / 100 : ℝ) * ((2 * H : Nat) : ℝ) ≤ (case1XBarCard V T j : ℝ)) :
    (case1CoordProb V hH T S j).probOfEvent (fun u => case1SegSurv V I j u = false) ≤
      (100 / 43 : ℝ) * ((case1BlockCard V I j : ℝ) / (case1XBarCard V T j : ℝ)) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have h0_ge := case1_xbar_half_ge V hxb 0
  have h1_ge := case1_xbar_half_ge V hxb 1
  have h0_ne : (case1XBar V T j 0).Nonempty := Finset.card_pos.mp (by
    by_contra h; push Not at h
    have : ((case1XBar V T j 0).card : ℝ) = 0 := by
      have h0 : (case1XBar V T j 0).card = 0 := by omega
      exact_mod_cast h0
    linarith)
  have h1_ne : (case1XBar V T j 1).Nonempty := Finset.card_pos.mp (by
    by_contra h; push Not at h
    have : ((case1XBar V T j 1).card : ℝ) = 0 := by
      have h1 : (case1XBar V T j 1).card = 0 := by omega
      exact_mod_cast h1
    linarith)
  let A0 : Finset (Fin H) := I.biUnion fun i => V i j 0
  let A1 : Finset (Fin H) := I.biUnion fun i => V i j 1
  let X0 : Finset (Fin H) := case1XBar V T j 0
  let X1 : Finset (Fin H) := case1XBar V T j 1
  have hA0_card : A0.card = ∑ i ∈ I, (V i j 0).card :=
    Finset.card_biUnion fun i₁ _ i₂ _ hne => hdisj hne j 0
  have hA1_card : A1.card = ∑ i ∈ I, (V i j 1).card :=
    Finset.card_biUnion fun i₁ _ i₂ _ hne => hdisj hne j 1
  have hblk_eq : (case1BlockCard V I j : ℝ) = (A0.card : ℝ) + (A1.card : ℝ) := by
    have : case1BlockCard V I j = A0.card + A1.card := by
      unfold case1BlockCard; rw [hA0_card, hA1_card, Finset.sum_add_distrib]
    exact_mod_cast this
  have hX0_pos : (0 : ℝ) < (X0.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h0_ne)
  have hX1_pos : (0 : ℝ) < (X1.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h1_ne)
  have hcoord : case1CoordProb V hH T S j =
      finsetUniform (X0 ×ˢ X1) (h0_ne.product h1_ne) := by
    unfold case1CoordProb; simp only [hjS, ↓reduceDIte, h0_ne, h1_ne, and_self]; rfl
  have hprob_le : (case1CoordProb V hH T S j).probOfEvent (fun u => case1SegSurv V I j u = false) ≤
      (A0.card : ℝ) / (X0.card : ℝ) + (A1.card : ℝ) / (X1.card : ℝ) := by
    rw [hcoord]; unfold FinProbSpace.probOfEvent finsetUniform
    have hsub : (Finset.univ.filter fun u : Fin H × Fin H => case1SegSurv V I j u = false) ∩
        (X0 ×ˢ X1) ⊆ (A0 ×ˢ X1) ∪ (X0 ×ˢ A1) := by
      intro u hu
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hu
      have hns := (Finset.mem_filter.mp h1).2
      obtain ⟨hu0, hu1⟩ := Finset.mem_product.mp h2
      simp only [case1SegSurv, decide_eq_false_iff_not, not_and_or, Classical.not_not] at hns
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
      rcases hns with ha0 | ha1
      · exact Or.inl ⟨ha0, hu1⟩
      · exact Or.inr ⟨hu0, ha1⟩
    have hsum_eq : ∑ u ∈ Finset.univ.filter (fun u => case1SegSurv V I j u = false),
        (if u ∈ X0 ×ˢ X1 then (((X0 ×ˢ X1).card : ℝ))⁻¹ else 0) =
        (((Finset.univ.filter (fun u => case1SegSurv V I j u = false)) ∩ (X0 ×ˢ X1)).card : ℝ) *
          (((X0 ×ˢ X1).card : ℝ))⁻¹ := by
      rw [← Finset.sum_filter (p := fun u => u ∈ X0 ×ˢ X1), Finset.sum_const, nsmul_eq_mul]
      have hfeq : (Finset.univ.filter fun u : Fin H × Fin H => case1SegSurv V I j u = false).filter
          (fun u => u ∈ X0 ×ˢ X1) =
          (Finset.univ.filter fun u => case1SegSurv V I j u = false) ∩ (X0 ×ˢ X1) := by
        ext u; simp [Finset.mem_inter]
      rw [hfeq]
    rw [hsum_eq]
    have hcard_le : ((Finset.univ.filter (fun u => case1SegSurv V I j u = false)) ∩
        (X0 ×ˢ X1)).card ≤ A0.card * X1.card + X0.card * A1.card :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (by simp [Finset.card_product]))
    have hcard_r : (((Finset.univ.filter (fun u => case1SegSurv V I j u = false)) ∩
        (X0 ×ˢ X1)).card : ℝ) ≤
        (A0.card : ℝ) * (X1.card : ℝ) + (X0.card : ℝ) * (A1.card : ℝ) := by exact_mod_cast hcard_le
    rw [Finset.card_product, Nat.cast_mul]
    have hmul := mul_le_mul_of_nonneg_right hcard_r (by positivity : (0 : ℝ) ≤ ((X0.card : ℝ) * (X1.card : ℝ))⁻¹)
    refine le_trans hmul (le_of_eq ?_)
    field_simp [ne_of_gt hX0_pos, ne_of_gt hX1_pos]
  have hxb_le : (case1XBarCard V T j : ℝ) ≤ 2 * (H : ℝ) := by
    have h0 : X0.card ≤ H := by simpa [Fintype.card_fin] using Finset.card_le_univ X0
    have h1 : X1.card ≤ H := by simpa [Fintype.card_fin] using Finset.card_le_univ X1
    have h0r : (X0.card : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr h0
    have h1r : (X1.card : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr h1
    unfold case1XBarCard; push_cast; linarith
  have hX0_lb : (43 / 100 : ℝ) * (case1XBarCard V T j : ℝ) ≤ (X0.card : ℝ) := by linarith
  have hX1_lb : (43 / 100 : ℝ) * (case1XBarCard V T j : ℝ) ≤ (X1.card : ℝ) := by linarith
  have hxb_pos : (0 : ℝ) < (case1XBarCard V T j : ℝ) := by
    have : (0 : ℝ) < (2 * H : Nat) := Nat.cast_pos.mpr (by omega); linarith
  have hd0 : (A0.card : ℝ) / (X0.card : ℝ) ≤
      (100 / 43 : ℝ) * ((A0.card : ℝ) / (case1XBarCard V T j : ℝ)) := by
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg A0.card) (by positivity) hX0_lb
    refine le_trans h1 (le_of_eq ?_); field_simp [ne_of_gt hxb_pos]
  have hd1 : (A1.card : ℝ) / (X1.card : ℝ) ≤
      (100 / 43 : ℝ) * ((A1.card : ℝ) / (case1XBarCard V T j : ℝ)) := by
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg A1.card) (by positivity) hX1_lb
    refine le_trans h1 (le_of_eq ?_); field_simp [ne_of_gt hxb_pos]
  rw [hblk_eq, add_div]; linarith

private lemma finset_sum_mod_two {α : Type} (s : Finset α) (f : α → Nat) :
    (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, f x % 2) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      omega

private theorem case1_oddCount_parity_I {t M₁ H : Nat}
    (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (hdisj : ∀ {i₁ i₂ : Fin t}, i₁ ≠ i₂ → ∀ j γ, Disjoint (V i₁ j γ) (V i₂ j γ))
    (S : Finset (Fin M₁)) (I : Finset (Fin t)) (c : Fin t → Bool)
    (ω : Fin M₁ → Fin H × Fin H) :
    decide (case1OddCount V S I c ω % 2 = 1) =
      xor (decide ((I.filter fun i => c i = true).card % 2 = 1))
        (decide ((Finset.univ.filter fun j => case1SegHitParity V I S j (ω j) = true).card % 2 = 1)) := by
  have h1 : case1OddCount V S I c ω % 2 =
      ((I.filter fun i => c i = true).card +
        ∑ i ∈ I, ((S.filter fun j => (ω j).1 ∈ V i j 0).card +
          (S.filter fun j => (ω j).2 ∈ V i j 1).card)) % 2 := by
    have hcard : case1OddCount V S I c ω =
        ∑ i ∈ I, if case1FactorOdd V S c i ω = true then 1 else 0 := by
      unfold case1OddCount; rw [Finset.sum_boole, Nat.cast_id]
    rw [hcard, finset_sum_mod_two]
    have hci : (I.filter fun i => c i = true).card = ∑ i ∈ I, if c i = true then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hci, ← Finset.sum_add_distrib]
    conv_rhs => rw [finset_sum_mod_two]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    unfold case1FactorOdd
    set m := (S.filter fun j => (ω j).1 ∈ V i j 0).card + (S.filter fun j => (ω j).2 ∈ V i j 1).card
    cases c i <;> rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      simp [hm, Nat.add_mod]
  have h2 : (∑ i ∈ I, ((S.filter fun j => (ω j).1 ∈ V i j 0).card +
        (S.filter fun j => (ω j).2 ∈ V i j 1).card)) % 2 =
      (Finset.univ.filter fun j => case1SegHitParity V I S j (ω j) = true).card % 2 := by
    have hf : (Finset.univ.filter fun j => case1SegHitParity V I S j (ω j) = true) =
        S.filter fun j => case1SegHitParity V I S j (ω j) = true := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j ∈ S <;> simp [case1SegHitParity, hj]
    rw [hf]
    have hlhs : ∑ i ∈ I, ((S.filter fun j => (ω j).1 ∈ V i j 0).card +
          (S.filter fun j => (ω j).2 ∈ V i j 1).card) =
        ∑ j ∈ S, ((∑ i ∈ I, if (ω j).1 ∈ V i j 0 then 1 else 0) +
          (∑ i ∈ I, if (ω j).2 ∈ V i j 1 then 1 else 0)) := by
      simp_rw [Finset.sum_add_distrib, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]; congr 1; rw [Finset.sum_comm]
    rw [hlhs, finset_sum_mod_two, Finset.card_eq_sum_ones, Finset.sum_filter, finset_sum_mod_two]
    congr 1; refine Finset.sum_congr rfl fun j hjS => ?_
    have hdisj_sum : ∀ (γ : Fin 2) (u : Fin H),
        (∑ i ∈ I, if u ∈ V i j γ then 1 else 0) =
          if u ∈ I.biUnion (fun i => V i j γ) then 1 else 0 := by
      intro γ u
      by_cases hu : u ∈ I.biUnion (fun i => V i j γ)
      · obtain ⟨i₀, hi₀I, hui₀⟩ := Finset.mem_biUnion.mp hu
        simp only [hu, ↓reduceIte]
        rw [Finset.sum_eq_single i₀]
        · simp [hui₀]
        · intro i _ hne
          have hnm : u ∉ V i j γ := fun hui => Finset.disjoint_left.mp (hdisj hne j γ) hui hui₀
          simp [hnm]
        · intro h; exact absurd hi₀I h
      · simp only [hu, ↓reduceIte]
        exact Finset.sum_eq_zero fun i hiI => by
          have hnm : u ∉ V i j γ := fun hui => hu (Finset.mem_biUnion.mpr ⟨i, hiI, hui⟩)
          simp [hnm]
    rw [hdisj_sum 0 (ω j).1, hdisj_sum 1 (ω j).2]
    simp only [case1SegHitParity, hjS, ↓reduceIte]
    by_cases h0 : (ω j).1 ∈ I.biUnion (fun i => V i j 0) <;>
      by_cases h1 : (ω j).2 ∈ I.biUnion (fun i => V i j 1) <;> simp [h0, h1]
  rw [h1, Nat.add_mod, h2, ← Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one (I.filter fun i => c i = true).card with hA | hA <;>
    rcases Nat.mod_two_eq_zero_or_one
      (Finset.univ.filter fun j => case1SegHitParity V I S j (ω j) = true).card with hB | hB <;>
    simp [hA, hB, Nat.add_mod]

/-- **Single-Step Conditioning Law (`CELS '18` Claim 21):**
given any block `I ⊆ T` and deterministic drop set `S_heavy ⊆ S`, conditioning `case1Space V hH T S`
on the surviving non-heavy segment set `S' = (S \ S_heavy).filter (surv I)` and the outside values
splits the `case1OddCount < r + 1` probability into `err + p_min * B₁ + (1 - p_min) * B₂`. -/
private theorem case1_step_ltp {t M₁ H : Nat}
    (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (hdisj : ∀ {i₁ i₂ : Fin t}, i₁ ≠ i₂ → ∀ j γ, Disjoint (V i₁ j γ) (V i₂ j γ))
    (hH : 0 < H) {T I : Finset (Fin t)} (hIT : I ⊆ T)
    {S S_heavy : Finset (Fin M₁)} (_hSh : S_heavy ⊆ S)
    (hxb : ∀ j ∈ S, (case1XBar V T j 0).Nonempty ∧ (case1XBar V T j 1).Nonempty)
    (hxb' : ∀ j ∈ S \ S_heavy, (case1XBar V (T \ I) j 0).Nonempty ∧ (case1XBar V (T \ I) j 1).Nonempty)
    (c : Fin t → Bool) (r : Nat)
    (badS : Finset (Fin M₁) → Prop) [DecidablePred badS]
    {p_min err B₁ B₂ : ℝ} (_hp_nn : 0 ≤ p_min) (hB1_nn : 0 ≤ B₁) (hB12 : B₁ ≤ B₂)
    (hpar : p_min ≤ (case1Space V hH T S).probOfEvent
      (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = true))
    (herr : (case1Space V hH T S).probOfEvent
      (fun ω => badS ((S \ S_heavy).filter fun j => case1SegSurv V I j (ω j) = true)) ≤ err)
    (hrec1 : ∀ S' ⊆ S \ S_heavy, ¬ badS S' → ∀ c' : Fin t → Bool,
      (case1Space V hH (T \ I) S').probOfEvent (fun ω' => case1OddCount V S' (T \ I) c' ω' < r) ≤ B₁)
    (hrec2 : ∀ S' ⊆ S \ S_heavy, ¬ badS S' → ∀ c' : Fin t → Bool,
      (case1Space V hH (T \ I) S').probOfEvent (fun ω' => case1OddCount V S' (T \ I) c' ω' < r + 1) ≤ B₂) :
    (case1Space V hH T S).probOfEvent (fun ω => case1OddCount V S T c ω < r + 1) ≤
      err + p_min * B₁ + (1 - p_min) * B₂ := by
  classical
  let z0 : Fin H × Fin H := (⟨0, hH⟩, ⟨0, hH⟩)
  let Skeep : Finset (Fin M₁) := S \ S_heavy
  let Snext : (Fin M₁ → Fin H × Fin H) → Finset (Fin M₁) :=
    fun ω => Skeep.filter fun j => case1SegSurv V I j (ω j) = true
  let mask : Finset (Fin M₁) → (Fin M₁ → Fin H × Fin H) → (Fin M₁ → Fin H × Fin H) :=
    fun S' ω j => if j ∈ S' then z0 else ω j
  let merge : Finset (Fin M₁) → (Fin M₁ → Fin H × Fin H) → (Fin M₁ → Fin H × Fin H) →
      (Fin M₁ → Fin H × Fin H) :=
    fun S' ω_out ω_in j => if j ∈ S' then ω_in j else ω_out j
  let key : (Fin M₁ → Fin H × Fin H) → Finset (Fin M₁) × (Fin M₁ → Fin H × Fin H) :=
    fun ω => (Snext ω, mask (Snext ω) ω)
  let blockOddOut : Finset (Fin M₁) → (Fin M₁ → Fin H × Fin H) → Bool := fun S' ω_out =>
    xor (decide ((I.filter fun i => c i = true).card % 2 = 1))
      (decide (((S \ S').filter fun j => case1SegHitParity V I S j (ω_out j) = true).card % 2 = 1))
  let cNext : Finset (Fin M₁) → (Fin M₁ → Fin H × Fin H) → Fin t → Bool := fun S' ω_out i =>
    xor (c i) (decide
      ((((S \ S').filter fun j => (ω_out j).1 ∈ V i j 0).card +
        ((S \ S').filter fun j => (ω_out j).2 ∈ V i j 1).card) % 2 = 1))
  -- Split event into `badS (Snext ω)` vs `¬ badS (Snext ω)`.
  have hsplit_bad :
      (case1Space V hH T S).probOfEvent (fun ω => case1OddCount V S T c ω < r + 1) ≤
        err + (case1Space V hH T S).probOfEvent
          (fun ω => case1OddCount V S T c ω < r + 1 ∧ ¬ badS (Snext ω)) := by
    have hun : (case1Space V hH T S).probOfEvent (fun ω => case1OddCount V S T c ω < r + 1) ≤
        (case1Space V hH T S).probOfEvent (fun ω => badS (Snext ω)) +
        (case1Space V hH T S).probOfEvent
          (fun ω => case1OddCount V S T c ω < r + 1 ∧ ¬ badS (Snext ω)) := by
      unfold FinProbSpace.probOfEvent
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun ω => badS (Snext ω))]
      refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_)
        (fun _ _ _ => (case1Space V hH T S).nonneg _)) (le_of_eq ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩
      · congr 1; ext ω; simp
    linarith
  -- Key factorization: for any fixed `k = (S', ω_out)` with `S' ⊆ Skeep` and `¬ badS S'`,
  -- the fiber sum over `key ω = k` of `prob ω * 1_{oddCount < r+1}` is bounded by
  -- `(fiber sum of prob ω) * (if blockOddOut S' ω_out then B₁ else B₂)`.
  have hfiber : ∀ (k : Finset (Fin M₁) × (Fin M₁ → Fin H × Fin H)),
      (∑ ω ∈ Finset.univ.filter (fun ω => key ω = k ∧ case1OddCount V S T c ω < r + 1 ∧ ¬ badS (Snext ω)),
          (case1Space V hH T S).prob ω) ≤
        (∑ ω ∈ Finset.univ.filter (fun ω => key ω = k), (case1Space V hH T S).prob ω) *
          (if blockOddOut k.1 k.2 then B₁ else B₂) := by
    intro ⟨S', ω_out⟩
    by_cases hvalid : S' ⊆ Skeep ∧ ¬ badS S' ∧ (∀ j ∈ S', ω_out j = z0) ∧
        (∀ j ∈ Skeep \ S', case1SegSurv V I j (ω_out j) = false)
    · obtain ⟨hS'sub, hnbad, hout_z0, hout_nsurv⟩ := hvalid
      have hS'S : S' ⊆ S := hS'sub.trans Finset.sdiff_subset
      -- Define the outer weight factor `w_out` independent of `ω_in`.
      let ratio : Fin M₁ → ℝ := fun j =>
        (((case1XBar V (T \ I) j 0 ×ˢ case1XBar V (T \ I) j 1).card : ℝ)) /
        (((case1XBar V T j 0 ×ˢ case1XBar V T j 1).card : ℝ))
      let wOut : ℝ :=
        (∏ j ∈ Finset.univ \ S', (case1CoordProb V hH T S j).prob (ω_out j)) *
        (∏ j ∈ S', ratio j)
      have hwOut_nn : 0 ≤ wOut :=
        mul_nonneg (Finset.prod_nonneg fun j _ => (case1CoordProb V hH T S j).nonneg _)
          (Finset.prod_nonneg fun j _ => by dsimp only [ratio]; positivity)
      -- Pointwise weight identity on the support of `case1Space V hH (T \ I) S'`.
      have hweight : ∀ ω_in : Fin M₁ → Fin H × Fin H,
          (case1Space V hH (T \ I) S').prob ω_in > 0 →
            key (merge S' ω_out ω_in) = (S', ω_out) ∧
            (case1Space V hH T S).prob (merge S' ω_out ω_in) =
              wOut * (case1Space V hH (T \ I) S').prob ω_in := by
        intro ω_in hpos
        have hcoord_pos : ∀ j : Fin M₁, 0 < (case1CoordProb V hH (T \ I) S' j).prob (ω_in j) := by
          intro j
          by_contra hle; push Not at hle
          have h0 : (case1CoordProb V hH (T \ I) S' j).prob (ω_in j) = 0 :=
            le_antisymm hle ((case1CoordProb V hH (T \ I) S' j).nonneg _)
          have hp0 : (case1Space V hH (T \ I) S').prob ω_in = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) h0
          linarith
        have hin_mem : ∀ j ∈ S', ω_in j ∈ case1XBar V (T \ I) j 0 ×ˢ case1XBar V (T \ I) j 1 := by
          intro j hj
          have hp := hcoord_pos j
          have hne := hxb' j (hS'sub hj)
          unfold case1CoordProb at hp
          simp only [hj, hne.1, hne.2, and_self, ↓reduceDIte, finsetUniform_prob] at hp
          by_contra hnm; simp only [hnm, ↓reduceIte] at hp; linarith
        have hout_eq : ∀ j ∉ S', ω_in j = z0 := by
          intro j hj
          have hp := hcoord_pos j
          unfold case1CoordProb at hp
          simp only [hj, ↓reduceDIte, finsetUniform_prob] at hp
          by_contra hne
          have hnm : ω_in j ∉ ({(⟨0, hH⟩, ⟨0, hH⟩)} : Finset (Fin H × Fin H)) := by simp [hne, z0]
          simp only [hnm, ↓reduceIte] at hp; linarith
        have hSnext_eq : Snext (merge S' ω_out ω_in) = S' := by
          ext j; simp only [Snext, Finset.mem_filter]
          constructor
          · rintro ⟨hjK, hsurv⟩
            by_contra hjS'
            have h1 : merge S' ω_out ω_in j = ω_out j := by simp [merge, hjS']
            rw [h1, hout_nsurv j (Finset.mem_sdiff.mpr ⟨hjK, hjS'⟩)] at hsurv
            exact Bool.false_ne_true hsurv
          · intro hjS'
            refine ⟨hS'sub hjS', ?_⟩
            have h1 : merge S' ω_out ω_in j = ω_in j := by simp [merge, hjS']
            rw [h1]
            obtain ⟨h0, h1'⟩ := Finset.mem_product.mp (hin_mem j hjS')
            rw [case1XBar_sdiff V hdisj hIT j 0] at h0
            rw [case1XBar_sdiff V hdisj hIT j 1] at h1'
            simp [case1SegSurv, (Finset.mem_sdiff.mp h0).2, (Finset.mem_sdiff.mp h1').2]
        have hmask_eq : mask S' (merge S' ω_out ω_in) = ω_out := by
          funext j; by_cases hj : j ∈ S' <;> simp [mask, merge, hj, hout_z0]
        refine ⟨by simp [key, hSnext_eq, hmask_eq], ?_⟩
        unfold case1Space FinProbSpace.pi
        simp only [wOut]
        rw [← Finset.prod_sdiff (Finset.subset_univ S'),
          ← Finset.prod_sdiff (Finset.subset_univ S')]
        have hprod_out : ∏ j ∈ Finset.univ \ S', (case1CoordProb V hH (T \ I) S' j).prob (ω_in j) = 1 :=
          Finset.prod_eq_one fun j hj => by
            have hnj : j ∉ S' := (Finset.mem_sdiff.mp hj).2
            unfold case1CoordProb; simp only [hnj, ↓reduceDIte, finsetUniform_prob]
            simp [hout_eq j hnj, z0]
        have hprod_out2 : ∏ j ∈ Finset.univ \ S',
            (case1CoordProb V hH T S j).prob (merge S' ω_out ω_in j) =
            ∏ j ∈ Finset.univ \ S', (case1CoordProb V hH T S j).prob (ω_out j) :=
          Finset.prod_congr rfl fun j hj => by simp [merge, (Finset.mem_sdiff.mp hj).2]
        have hprod_in : ∏ j ∈ S', (case1CoordProb V hH T S j).prob (merge S' ω_out ω_in j) =
            (∏ j ∈ S', ratio j) * ∏ j ∈ S', (case1CoordProb V hH (T \ I) S' j).prob (ω_in j) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hm1 : merge S' ω_out ω_in j = ω_in j := by simp [merge, hj]
          rw [hm1]
          have hmem' := hin_mem j hj
          have hmem : ω_in j ∈ case1XBar V T j 0 ×ˢ case1XBar V T j 1 := by
            obtain ⟨h0, h1'⟩ := Finset.mem_product.mp hmem'
            rw [case1XBar_sdiff V hdisj hIT j 0] at h0
            rw [case1XBar_sdiff V hdisj hIT j 1] at h1'
            exact Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp h0).1, (Finset.mem_sdiff.mp h1').1⟩
          have hne := hxb j (hS'S hj); have hne' := hxb' j (hS'sub hj)
          unfold case1CoordProb
          simp only [hS'S hj, hne.1, hne.2, hj, hne'.1, hne'.2, and_self, ↓reduceDIte,
            finsetUniform_prob, hmem, hmem', ↓reduceIte]
          have hpos' : (0 : ℝ) < ((case1XBar V (T \ I) j 0 ×ˢ case1XBar V (T \ I) j 1).card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr (hne'.1.product hne'.2))
          dsimp only [ratio]; field_simp [ne_of_gt hpos']
        rw [hprod_out, one_mul, hprod_out2, hprod_in]; ring
      -- Generalized fiber-sum identity: for ANY `P : (Fin M₁ → Fin H × Fin H) → Prop`,
      -- `∑_{key ω = (S', ω_out) ∧ P ω} prob ω = wOut * ∑_{P (merge S' ω_out ω_in)} prob' ω_in`.
      have hfiber_gen : ∀ (P : (Fin M₁ → Fin H × Fin H) → Prop) [DecidablePred P],
          (∑ ω ∈ Finset.univ.filter (fun ω => key ω = (S', ω_out) ∧ P ω),
              (case1Space V hH T S).prob ω) =
            wOut * (case1Space V hH (T \ I) S').probOfEvent (fun ω_in => P (merge S' ω_out ω_in)) := by
        intro P _
        unfold FinProbSpace.probOfEvent
        rw [Finset.mul_sum]
        let fDom := Finset.univ.filter fun ω_in : Fin M₁ → Fin H × Fin H =>
          ∀ j ∉ S', ω_in j = z0
        have hdom_sum : ∑ ω_in ∈ Finset.univ.filter (fun ω_in => P (merge S' ω_out ω_in)),
            wOut * (case1Space V hH (T \ I) S').prob ω_in =
            ∑ ω_in ∈ fDom.filter (fun ω_in => P (merge S' ω_out ω_in)),
              wOut * (case1Space V hH (T \ I) S').prob ω_in := by
          rw [← Finset.sum_filter_add_sum_filter_not _ (fun ω_in => ∀ j ∉ S', ω_in j = z0)]
          have h0 : ∑ ω_in ∈ (Finset.univ.filter (fun ω_in => P (merge S' ω_out ω_in))).filter
              (fun ω_in => ¬ ∀ j ∉ S', ω_in j = z0),
              wOut * (case1Space V hH (T \ I) S').prob ω_in = 0 :=
            Finset.sum_eq_zero fun ω_in hω => by
              have hne := (Finset.mem_filter.mp hω).2
              push Not at hne; obtain ⟨j, hj, hne'⟩ := hne
              have hp0 : (case1CoordProb V hH (T \ I) S' j).prob (ω_in j) = 0 := by
                unfold case1CoordProb; simp only [hj, ↓reduceDIte, finsetUniform_prob]
                have hnm : ω_in j ∉ ({(⟨0, hH⟩, ⟨0, hH⟩)} : Finset (Fin H × Fin H)) := by simp [hne', z0]
                simp [hnm]
              have hpi0 : (case1Space V hH (T \ I) S').prob ω_in = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ j) hp0
              rw [hpi0, mul_zero]
          rw [h0, add_zero]
          congr 1; ext ω_in; simp [fDom, and_comm]
        rw [hdom_sum]
        -- Pointwise on `fDom`: if `key (merge ...) = (S', ω_out)`, `prob (merge ...) = wOut * prob' ω_in`,
        -- and if `key (merge ...) ≠ (S', ω_out)`, `prob' ω_in = 0`!
        have hpt_eq : ∀ ω_in ∈ fDom,
            (if key (merge S' ω_out ω_in) = (S', ω_out) then
              (case1Space V hH T S).prob (merge S' ω_out ω_in) else 0) =
            wOut * (case1Space V hH (T \ I) S').prob ω_in := by
          intro ω_in hω
          have hout_in : ∀ j ∉ S', ω_in j = z0 := (Finset.mem_filter.mp hω).2
          by_cases hpos : 0 < (case1Space V hH (T \ I) S').prob ω_in
          · obtain ⟨hkeq, hweq⟩ := hweight ω_in hpos
            simp only [hkeq, ↓reduceIte, hweq]
          · have h0 : (case1Space V hH (T \ I) S').prob ω_in = 0 :=
              le_antisymm (not_lt.mp hpos) ((case1Space V hH (T \ I) S').nonneg _)
            rw [h0, mul_zero]
            split_ifs with hkeq
            · -- `key (merge ...) = (S', ω_out)` implies every `j ∈ S'` survives `I`, so since
              -- `prob' ω_in = 0` some `j ∈ S'` misses `X̄(T \ I, j)`, hence also misses `X̄(T, j)`!
              have hex0 : ∃ j : Fin M₁, (case1CoordProb V hH (T \ I) S' j).prob (ω_in j) = 0 := by
                by_contra hall; push Not at hall
                have hgt : 0 < (case1Space V hH (T \ I) S').prob ω_in := by
                  change 0 < ∏ j : Fin M₁, (case1CoordProb V hH (T \ I) S' j).prob (ω_in j)
                  exact Finset.prod_pos fun j _ =>
                    lt_of_le_of_ne ((case1CoordProb V hH (T \ I) S' j).nonneg _) (Ne.symm (hall j))
                linarith
              obtain ⟨j, hj0⟩ := hex0
              have hjS' : j ∈ S' := by
                by_contra hnj
                unfold case1CoordProb at hj0
                simp only [hnj, ↓reduceDIte, finsetUniform_prob] at hj0
                have hmem : ω_in j ∈ ({(⟨0, hH⟩, ⟨0, hH⟩)} : Finset (Fin H × Fin H)) := by
                  simp [hout_in j hnj, z0]
                simp only [hmem, ↓reduceIte] at hj0; norm_num at hj0
              have hnm' : ω_in j ∉ case1XBar V (T \ I) j 0 ×ˢ case1XBar V (T \ I) j 1 := by
                intro hmem
                have hne' := hxb' j (hS'sub hjS')
                unfold case1CoordProb at hj0
                simp only [hjS', hne'.1, hne'.2, and_self, ↓reduceDIte, finsetUniform_prob,
                  hmem, ↓reduceIte] at hj0
                have hc : (0 : ℝ) < ((case1XBar V (T \ I) j 0 ×ˢ case1XBar V (T \ I) j 1).card : ℝ) :=
                  Nat.cast_pos.mpr (Finset.card_pos.mpr (hne'.1.product hne'.2))
                exact absurd hj0 (ne_of_gt (inv_pos.mpr hc))
              have hSneq : Snext (merge S' ω_out ω_in) = S' := congrArg Prod.fst hkeq
              have hsurv : case1SegSurv V I j (ω_in j) = true := by
                have hm : j ∈ Snext (merge S' ω_out ω_in) := by rw [hSneq]; exact hjS'
                have hs := (Finset.mem_filter.mp hm).2
                simpa [merge, hjS'] using hs
              simp only [case1SegSurv, decide_eq_true_eq] at hsurv
              have hnm : ω_in j ∉ case1XBar V T j 0 ×ˢ case1XBar V T j 1 := by
                intro hmem; apply hnm'
                obtain ⟨h0m, h1m⟩ := Finset.mem_product.mp hmem
                refine Finset.mem_product.mpr ⟨?_, ?_⟩
                · rw [case1XBar_sdiff V hdisj hIT j 0]; exact Finset.mem_sdiff.mpr ⟨h0m, hsurv.1⟩
                · rw [case1XBar_sdiff V hdisj hIT j 1]; exact Finset.mem_sdiff.mpr ⟨h1m, hsurv.2⟩
              refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
              have hm1 : merge S' ω_out ω_in j = ω_in j := by simp [merge, hjS']
              rw [hm1]; unfold case1CoordProb
              have hnej := hxb j (hS'S hjS')
              simp only [hS'S hjS', hnej.1, hnej.2, and_self, ↓reduceDIte, finsetUniform_prob,
                hnm, ↓reduceIte]
            · rfl
        have hstep1 : ∑ ω_in ∈ fDom.filter (fun ω_in => P (merge S' ω_out ω_in)),
            wOut * (case1Space V hH (T \ I) S').prob ω_in =
            ∑ ω_in ∈ fDom.filter (fun ω_in => P (merge S' ω_out ω_in)),
              if key (merge S' ω_out ω_in) = (S', ω_out) then
                (case1Space V hH T S).prob (merge S' ω_out ω_in) else 0 :=
          Finset.sum_congr rfl fun ω_in hω => (hpt_eq ω_in (Finset.mem_filter.mp hω).1).symm
        rw [hstep1, ← Finset.sum_filter (p := fun ω_in => key (merge S' ω_out ω_in) = (S', ω_out))]
        symm
        refine Finset.sum_bij (fun ω_in _ => merge S' ω_out ω_in) ?_ ?_ ?_ ?_
        · intro ω_in hω
          obtain ⟨hω1, hkeq⟩ := Finset.mem_filter.mp hω
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkeq, (Finset.mem_filter.mp hω1).2⟩
        · intro ω₁ hω₁ ω₂ hω₂ heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hω₁).1).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hω₂).1).1).2
          funext j
          by_cases hj : j ∈ S'
          · have := congrFun heq j; simpa [merge, hj] using this
          · rw [h1 j hj, h2 j hj]
        · intro ω hω
          obtain ⟨hkeq, hP⟩ := (Finset.mem_filter.mp hω).2
          have hSneq : Snext ω = S' := congrArg Prod.fst hkeq
          have hmeq : mask (Snext ω) ω = ω_out := congrArg Prod.snd hkeq
          let ω_in : Fin M₁ → Fin H × Fin H := fun j => if j ∈ S' then ω j else z0
          have hmg : merge S' ω_out ω_in = ω := by
            funext j; by_cases hj : j ∈ S'
            · simp [merge, ω_in, hj]
            · simp only [merge, hj, ↓reduceIte]; rw [← hmeq]; simp [mask, hSneq, hj]
          refine ⟨ω_in, ?_, hmg⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun j hj => by simp [ω_in, hj]⟩, by rwa [hmg]⟩, by rwa [hmg]⟩
        · intro _ _; rfl
      -- Now instantiate `hfiber_gen` for `P := fun _ => True` and for the event.
      have htot := hfiber_gen (fun _ => True)
      simp only [and_true] at htot
      have hprob1 : (case1Space V hH (T \ I) S').probOfEvent (fun _ => True) = 1 := by
        unfold FinProbSpace.probOfEvent; simp [(case1Space V hH (T \ I) S').sum_one]
      rw [hprob1, mul_one] at htot
      have hev := hfiber_gen (fun ω => case1OddCount V S T c ω < r + 1 ∧ ¬ badS (Snext ω))
      have hev_eq : (Finset.univ.filter fun ω => key ω = (S', ω_out) ∧
          case1OddCount V S T c ω < r + 1 ∧ ¬ badS (Snext ω)) =
          (Finset.univ.filter fun ω => key ω = (S', ω_out) ∧
            (case1OddCount V S T c ω < r + 1 ∧ ¬ badS (Snext ω))) := rfl
      rw [hev_eq, hev, htot]
      refine mul_le_mul_of_nonneg_left ?_ hwOut_nn
      -- Relate `case1OddCount V S T c (merge S' ω_out ω_in)` to `case1OddCount V S' (T \ I) (cNext S' ω_out) ω_in`.
      have hmon : (case1Space V hH (T \ I) S').probOfEvent
          (fun ω_in => case1OddCount V S T c (merge S' ω_out ω_in) < r + 1 ∧
            ¬ badS (Snext (merge S' ω_out ω_in))) ≤
          if blockOddOut S' ω_out then
            (case1Space V hH (T \ I) S').probOfEvent
              (fun ω_in => case1OddCount V S' (T \ I) (cNext S' ω_out) ω_in < r)
          else
            (case1Space V hH (T \ I) S').probOfEvent
              (fun ω_in => case1OddCount V S' (T \ I) (cNext S' ω_out) ω_in < r + 1) := by
        -- Compare pointwise on positive-probability `ω_in`!
        unfold FinProbSpace.probOfEvent
        have hsub : ∀ ω_in : Fin M₁ → Fin H × Fin H,
            0 < (case1Space V hH (T \ I) S').prob ω_in →
            case1OddCount V S T c (merge S' ω_out ω_in) < r + 1 →
            (if blockOddOut S' ω_out then
              case1OddCount V S' (T \ I) (cNext S' ω_out) ω_in < r
            else case1OddCount V S' (T \ I) (cNext S' ω_out) ω_in < r + 1) := by
          intro ω_in hpos hlt
          have hkeq := (hweight ω_in hpos).1
          have hSneq : Snext (merge S' ω_out ω_in) = S' := congrArg Prod.fst hkeq
          -- Split `T = I ⊔ (T \ I)`.
          have hTsplit : case1OddCount V S T c (merge S' ω_out ω_in) =
              case1OddCount V S I c (merge S' ω_out ω_in) +
              case1OddCount V S (T \ I) c (merge S' ω_out ω_in) := by
            unfold case1OddCount
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
              disjoint_sdiff_self_right)]
            congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            by_cases hi : i ∈ I
            · exact ⟨fun h => Or.inl ⟨hi, h.2⟩, fun h => ⟨hIT hi, h.elim And.right And.right⟩⟩
            · simp [hi]
          -- On `i ∈ T \ I`, `case1FactorOdd V S c i (merge ...) = case1FactorOdd V S' (cNext ...) i ω_in`.
          have hrest_eq : case1OddCount V S (T \ I) c (merge S' ω_out ω_in) =
              case1OddCount V S' (T \ I) (cNext S' ω_out) ω_in := by
            unfold case1OddCount; congr 1; ext i
            simp only [Finset.mem_filter]; refine and_congr_right fun _ => ?_
            unfold case1FactorOdd cNext
            have hcard_split : ∀ (proj : Fin H × Fin H → Fin H) (γ : Fin 2),
                (S.filter fun j => proj (merge S' ω_out ω_in j) ∈ V i j γ).card =
                ((S \ S').filter fun j => proj (ω_out j) ∈ V i j γ).card +
                (S'.filter fun j => proj (ω_in j) ∈ V i j γ).card := by
              intro proj γ
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_sdiff_self_left)]
              congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
              by_cases hj : j ∈ S'
              · exact ⟨fun h => Or.inr ⟨hj, by simpa [merge, hj] using h.2⟩,
                  fun h => ⟨hS'S hj, by simpa [merge, hj] using h.elim (fun h1 => absurd hj h1.1.2) And.right⟩⟩
              · simp [merge, hj]
            rw [hcard_split Prod.fst 0, hcard_split Prod.snd 1]
            set A := ((S \ S').filter fun j => (ω_out j).1 ∈ V i j 0).card +
              ((S \ S').filter fun j => (ω_out j).2 ∈ V i j 1).card
            set B := (S'.filter fun j => (ω_in j).1 ∈ V i j 0).card +
              (S'.filter fun j => (ω_in j).2 ∈ V i j 1).card
            have hsum_eq : ((S \ S').filter fun j => (ω_out j).1 ∈ V i j 0).card +
                (S'.filter fun j => (ω_in j).1 ∈ V i j 0).card +
                (((S \ S').filter fun j => (ω_out j).2 ∈ V i j 1).card +
                  (S'.filter fun j => (ω_in j).2 ∈ V i j 1).card) = A + B := by omega
            rw [hsum_eq]
            cases c i <;> rcases Nat.mod_two_eq_zero_or_one A with hA | hA <;>
              rcases Nat.mod_two_eq_zero_or_one B with hB | hB <;>
              simp [Nat.add_mod, hA, hB]
          -- Parity of `case1OddCount V S I c (merge ...)` equals `blockOddOut S' ω_out`.
          have hparI : decide (case1OddCount V S I c (merge S' ω_out ω_in) % 2 = 1) =
              blockOddOut S' ω_out := by
            rw [case1_oddCount_parity_I V hdisj S I c (merge S' ω_out ω_in)]
            unfold blockOddOut
            have hfeq : (Finset.univ.filter fun j => case1SegHitParity V I S j (merge S' ω_out ω_in j) = true) =
                ((S \ S').filter fun j => case1SegHitParity V I S j (ω_out j) = true) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
              by_cases hjS : j ∈ S
              · by_cases hjS' : j ∈ S'
                · have hm : j ∈ Snext (merge S' ω_out ω_in) := by rw [hSneq]; exact hjS'
                  have hs := (Finset.mem_filter.mp hm).2
                  simp only [case1SegSurv, decide_eq_true_eq] at hs
                  simp [case1SegHitParity, hjS, hjS', hs.1, hs.2]
                · simp [hjS, hjS', merge]
              · simp [case1SegHitParity, hjS]
            rw [hfeq]
          rw [hTsplit, hrest_eq] at hlt
          cases hbo : blockOddOut S' ω_out with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
          | true =>
              simp only [↓reduceIte]; rw [hbo] at hparI
              have hmod1 : case1OddCount V S I c (merge S' ω_out ω_in) % 2 = 1 :=
                of_decide_eq_true hparI
              omega
        -- Lift `hsub` to sum inequality (elements with `prob = 0` contribute 0).
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun ω_in => 0 < (case1Space V hH (T \ I) S').prob ω_in)]
        have hz : ∑ ω_in ∈ (Finset.univ.filter fun ω_in =>
            case1OddCount V S T c (merge S' ω_out ω_in) < r + 1 ∧
            ¬ badS (Snext (merge S' ω_out ω_in))).filter
            (fun ω_in => ¬ 0 < (case1Space V hH (T \ I) S').prob ω_in),
            (case1Space V hH (T \ I) S').prob ω_in = 0 :=
          Finset.sum_eq_zero fun ω_in hω =>
            le_antisymm (not_lt.mp (Finset.mem_filter.mp hω).2) ((case1Space V hH (T \ I) S').nonneg _)
        rw [hz, add_zero]
        by_cases hbo : blockOddOut S' ω_out = true
        · simp only [hbo, ↓reduceIte]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω_in hω => ?_)
            (fun _ _ _ => (case1Space V hH (T \ I) S').nonneg _)
          obtain ⟨h1, hpos⟩ := Finset.mem_filter.mp hω
          have hlt := (Finset.mem_filter.mp h1).2.1
          have := hsub ω_in hpos hlt; simp only [hbo, ↓reduceIte] at this
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩
        · simp only [hbo]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω_in hω => ?_)
            (fun _ _ _ => (case1Space V hH (T \ I) S').nonneg _)
          obtain ⟨h1, hpos⟩ := Finset.mem_filter.mp hω
          have hlt := (Finset.mem_filter.mp h1).2.1
          have := hsub ω_in hpos hlt; simp only [hbo] at this
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩
      refine le_trans hmon ?_
      split_ifs
      · exact hrec1 S' hS'sub hnbad (cNext S' ω_out)
      · exact hrec2 S' hS'sub hnbad (cNext S' ω_out)
    · -- Invalid `(S', ω_out)` has empty event fiber (sum = 0 ≤ RHS).
      have hemp : Finset.univ.filter (fun ω => key ω = (S', ω_out) ∧
          case1OddCount V S T c ω < r + 1 ∧ ¬ badS (Snext ω)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ω hω
        obtain ⟨hk, _, hnb⟩ := (Finset.mem_filter.mp hω).2
        have h1 : Snext ω = S' := congrArg Prod.fst hk
        have h2 : mask (Snext ω) ω = ω_out := congrArg Prod.snd hk
        apply hvalid
        refine ⟨h1 ▸ Finset.filter_subset _ _, h1 ▸ hnb, ?_, ?_⟩
        · intro j hj; rw [← h2]; simp [mask, h1, hj]
        · intro j hj
          obtain ⟨hjK, hjS'⟩ := Finset.mem_sdiff.mp hj
          rw [← h2]; simp only [mask, h1, hjS', ↓reduceIte]
          by_contra hne
          have htrue : case1SegSurv V I j (ω j) = true := by
            cases hs : case1SegSurv V I j (ω j) with | true => rfl | false => exact absurd hs hne
          have : j ∈ Snext ω := Finset.mem_filter.mpr ⟨hjK, htrue⟩
          rw [h1] at this; exact hjS' this
      rw [hemp, Finset.sum_empty]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => (case1Space V hH T S).nonneg _)
        (by split_ifs <;> linarith)
  -- Sum `hfiber` over all `k` via `Finset.sum_fiberwise`.
  have hmain : (case1Space V hH T S).probOfEvent
      (fun ω => case1OddCount V S T c ω < r + 1 ∧ ¬ badS (Snext ω)) ≤
      (case1Space V hH T S).probOfEvent
        (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = true) * B₁ +
      (case1Space V hH T S).probOfEvent
        (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = false) * B₂ := by
    have hpar_key : ∀ ω : Fin M₁ → Fin H × Fin H,
        blockOddOut (key ω).1 (key ω).2 = decide (case1OddCount V S I c ω % 2 = 1) := by
      intro ω
      rw [case1_oddCount_parity_I V hdisj S I c ω]
      unfold blockOddOut
      have hfeq : (Finset.univ.filter fun j => case1SegHitParity V I S j (ω j) = true) =
          ((S \ (key ω).1).filter fun j => case1SegHitParity V I S j ((key ω).2 j) = true) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        by_cases hjS : j ∈ S
        · by_cases hjSn : j ∈ Snext ω
          · have hs := (Finset.mem_filter.mp hjSn).2
            simp only [case1SegSurv, decide_eq_true_eq] at hs
            simp [case1SegHitParity, hjS, hjSn, hs.1, hs.2, key]
          · simp [hjS, hjSn, key, mask]
        · simp [case1SegHitParity, hjS]
      rw [hfeq]
    let K : Finset (Finset (Fin M₁) × (Fin M₁ → Fin H × Fin H)) := Finset.univ.image key
    have hlhs : (case1Space V hH T S).probOfEvent
        (fun ω => case1OddCount V S T c ω < r + 1 ∧ ¬ badS (Snext ω)) =
        ∑ k ∈ K, ∑ ω ∈ Finset.univ.filter (fun ω => key ω = k ∧
          case1OddCount V S T c ω < r + 1 ∧ ¬ badS (Snext ω)),
          (case1Space V hH T S).prob ω := by
      unfold FinProbSpace.probOfEvent
      rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := K)
        (fun ω _ => Finset.mem_image_of_mem key (Finset.mem_univ ω))]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; ext ω; simp [and_comm]
    have hrhs : ∑ k ∈ K, (∑ ω ∈ Finset.univ.filter (fun ω => key ω = k),
          (case1Space V hH T S).prob ω) * (if blockOddOut k.1 k.2 then B₁ else B₂) =
        (case1Space V hH T S).probOfEvent
          (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = true) * B₁ +
        (case1Space V hH T S).probOfEvent
          (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = false) * B₂ := by
      have h1 : ∀ k ∈ K, (∑ ω ∈ Finset.univ.filter (fun ω => key ω = k),
            (case1Space V hH T S).prob ω) * (if blockOddOut k.1 k.2 then B₁ else B₂) =
          ∑ ω ∈ Finset.univ.filter (fun ω => key ω = k),
            (case1Space V hH T S).prob ω *
              (if decide (case1OddCount V S I c ω % 2 = 1) then B₁ else B₂) := by
        intro k _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω hω => ?_
        rw [← (Finset.mem_filter.mp hω).2, hpar_key ω]
      rw [Finset.sum_congr rfl h1,
        Finset.sum_fiberwise_of_maps_to (g := key) (t := K)
          (fun ω _ => Finset.mem_image_of_mem key (Finset.mem_univ ω))]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = true)]
      unfold FinProbSpace.probOfEvent
      congr 1
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]; simp
      · rw [Finset.sum_mul]
        have hf : Finset.univ.filter (fun ω => ¬ decide (case1OddCount V S I c ω % 2 = 1) = true) =
            Finset.univ.filter (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = false) := by
          ext ω; simp
        rw [hf]
        exact Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]; simp
    rw [hlhs, ← hrhs]
    exact Finset.sum_le_sum fun k _ => hfiber k
  have hsum1 : (case1Space V hH T S).probOfEvent
      (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = true) +
      (case1Space V hH T S).probOfEvent
        (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = false) = 1 := by
    have hc := (case1Space V hH T S).probOfEvent_add_compl
      (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = true)
    have hneg : (case1Space V hH T S).probOfEvent
        (fun ω => ¬ decide (case1OddCount V S I c ω % 2 = 1) = true) =
        (case1Space V hH T S).probOfEvent
          (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = false) := by
      unfold FinProbSpace.probOfEvent; congr 1; ext ω; simp
    linarith
  have hcomb : (case1Space V hH T S).probOfEvent
      (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = true) * B₁ +
      (case1Space V hH T S).probOfEvent
        (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = false) * B₂ ≤
      p_min * B₁ + (1 - p_min) * B₂ := by
    set pt := (case1Space V hH T S).probOfEvent
      (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = true)
    set pf := (case1Space V hH T S).probOfEvent
      (fun ω => decide (case1OddCount V S I c ω % 2 = 1) = false)
    have hpf : pf = 1 - pt := by linarith
    have hdiff : p_min * (B₂ - B₁) ≤ pt * (B₂ - B₁) :=
      mul_le_mul_of_nonneg_right hpar (sub_nonneg.mpr hB12)
    rw [hpf]; linarith
  linarith

private theorem case1_step_chernoff_ltp {t M₁ H D : Nat}
    (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (hdisj : ∀ {i₁ i₂ : Fin t}, i₁ ≠ i₂ → ∀ j γ, Disjoint (V i₁ j γ) (V i₂ j γ))
    (hH0 : 0 < H) {T I : Finset (Fin t)} (hIT : I ⊆ T)
    {S S_heavy : Finset (Fin M₁)} (hSh : S_heavy ⊆ S)
    (hxb_ne : ∀ j ∈ S, (case1XBar V T j 0).Nonempty ∧ (case1XBar V T j 1).Nonempty)
    (hxb' : ∀ j ∈ S \ S_heavy, (case1XBar V (T \ I) j 0).Nonempty ∧ (case1XBar V (T \ I) j 1).Nonempty)
    (c' : Fin t → Bool) (r'' : Nat) {remB p_min B₁ B₂ : ℝ}
    (hremB_pos : 0 < remB) (hp_nn : 0 ≤ p_min) (hB1_nn : 0 ≤ B₁) (hB12 : B₁ ≤ B₂)
    (hD5_rem : (D ^ 5 : ℝ) ≤ remB)
    (hpar_p : p_min ≤ (case1Space V hH0 T S).probOfEvent
      (fun ω => decide (case1OddCount V S I c' ω % 2 = 1) = true))
    (hmu : 2 * Real.exp 1 * ∑ j ∈ S \ S_heavy,
      (case1CoordProb V hH0 T S j).probOfEvent (fun u => case1SegSurv V I j u = false) ≤ remB)
    (hrec1 : ∀ S', S' ⊆ S \ S_heavy → (((S \ S_heavy) \ S').card : ℝ) < remB → ∀ c'' : Fin t → Bool,
      (case1Space V hH0 (T \ I) S').probOfEvent (fun ω' => case1OddCount V S' (T \ I) c'' ω' < r'') ≤ B₁)
    (hrec2 : ∀ S', S' ⊆ S \ S_heavy → (((S \ S_heavy) \ S').card : ℝ) < remB → ∀ c'' : Fin t → Bool,
      (case1Space V hH0 (T \ I) S').probOfEvent (fun ω' => case1OddCount V S' (T \ I) c'' ω' < r'' + 1) ≤ B₂) :
    (case1Space V hH0 T S).probOfEvent (fun ω => case1OddCount V S T c' ω < r'' + 1) ≤
      Real.exp (-(D ^ 5 : ℝ) / 2) + p_min * B₁ + (1 - p_min) * B₂ := by
  classical
  let badS : Finset (Fin M₁) → Prop := fun S' => remB ≤ (((S \ S_heavy) \ S').card : ℝ)
  refine case1_step_ltp V hdisj hH0 hIT hSh hxb_ne hxb' c' r'' badS hp_nn hB1_nn hB12
    hpar_p ?_ (fun S' hsub hnb c'' => hrec1 S' hsub (not_le.mp hnb) c'')
    (fun S' hsub hnb c'' => hrec2 S' hsub (not_le.mp hnb) c'')
  let W : Fin M₁ → (Fin H × Fin H) → Bool := fun j u =>
    if j ∈ S \ S_heavy then !(case1SegSurv V I j u) else false
  have hW_sum : ∑ j : Fin M₁, (case1CoordProb V hH0 T S j).probOfEvent (fun u => W j u = true) =
      ∑ j ∈ S \ S_heavy,
        (case1CoordProb V hH0 T S j).probOfEvent (fun u => case1SegSurv V I j u = false) := by
    rw [← Finset.sum_subset (Finset.subset_univ (S \ S_heavy))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      unfold FinProbSpace.probOfEvent; congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, hj, ↓reduceIte, Bool.not_eq_true']
    · intro j _ hnj; unfold FinProbSpace.probOfEvent
      simp only [W, hnj, ↓reduceIte, Bool.false_eq_true, Finset.filter_false, Finset.sum_empty]
  have hch := chernoff_large_upper_tail (case1CoordProb V hH0 T S) W hremB_pos (by rwa [hW_sum])
  have hev_le : (case1Space V hH0 T S).probOfEvent
      (fun ω => badS ((S \ S_heavy).filter fun j => case1SegSurv V I j (ω j) = true)) ≤
      (case1Space V hH0 T S).probOfEvent
        (fun ω => remB ≤ ∑ j : Fin M₁, if W j (ω j) then (1 : ℝ) else 0) := by
    refine (case1Space V hH0 T S).probOfEvent_mono fun ω hω => ?_
    have hcard_eq : ((((S \ S_heavy) \ ((S \ S_heavy).filter fun j =>
        case1SegSurv V I j (ω j) = true)).card : Nat) : ℝ) =
        ∑ j : Fin M₁, if W j (ω j) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter (s := Finset.univ) (p := fun j => W j (ω j) = true),
        Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext j
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
      by_cases hj : j ∈ S \ S_heavy
      · cases hs : case1SegSurv V I j (ω j) <;>
          simp only [W, hj, hs, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
            Finset.mem_univ, and_false, and_true, not_false_eq_true, not_true_eq_false]
      · simp only [W, hj, ↓reduceIte, Bool.false_eq_true, Finset.mem_univ, true_and, false_and]
    rwa [← hcard_eq]
  refine le_trans hev_le (le_trans hch (Real.exp_le_exp.mpr ?_))
  have h1 := mul_le_mul real_log_two_ge_half hD5_rem (by positivity) (by linarith [real_log_two_ge_half])
  linarith

private lemma case1_xbar_next_nonempty {t M₁ H : Nat}
    (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (hdisj : ∀ {i₁ i₂ : Fin t}, i₁ ≠ i₂ → ∀ j γ, Disjoint (V i₁ j γ) (V i₂ j γ))
    (hH0 : 0 < H) {T I : Finset (Fin t)} (hIT : I ⊆ T) {j : Fin M₁} {α : ℝ}
    (hxb : (93 / 100 : ℝ) * ((2 * H : Nat) : ℝ) ≤ (case1XBarCard V T j : ℝ))
    (hα : α ≤ 1 / 32)
    (hblk : (case1BlockCard V I j : ℝ) ≤ α * (case1XBarCard V T j : ℝ)) :
    (case1XBar V (T \ I) j 0).Nonempty ∧ (case1XBar V (T \ I) j 1).Nonempty := by
  have hsd_r : (case1XBarCard V (T \ I) j : ℝ) + (case1BlockCard V I j : ℝ) =
      (case1XBarCard V T j : ℝ) := by exact_mod_cast case1XBarCard_sdiff V hdisj hIT j
  have h1 := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (case1XBarCard V T j))
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH0
  have h0le : ((case1XBar V (T \ I) j 0).card : ℝ) ≤ (H : ℝ) :=
    Nat.cast_le.mpr (by simpa [Fintype.card_fin] using Finset.card_le_univ (case1XBar V (T \ I) j 0))
  have h1le : ((case1XBar V (T \ I) j 1).card : ℝ) ≤ (H : ℝ) :=
    Nat.cast_le.mpr (by simpa [Fintype.card_fin] using Finset.card_le_univ (case1XBar V (T \ I) j 1))
  have hsum : (case1XBarCard V (T \ I) j : ℝ) =
      ((case1XBar V (T \ I) j 0).card : ℝ) + ((case1XBar V (T \ I) j 1).card : ℝ) := by
    unfold case1XBarCard; push_cast; rfl
  have h2H : ((2 * H : Nat) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
  refine ⟨Finset.card_pos.mp ?_, Finset.card_pos.mp ?_⟩
  · by_contra h0; push Not at h0
    have : ((case1XBar V (T \ I) j 0).card : ℝ) = 0 := by
      have h0' : (case1XBar V (T \ I) j 0).card = 0 := by omega
      exact_mod_cast h0'
    linarith
  · by_contra h1; push Not at h1
    have : ((case1XBar V (T \ I) j 1).card : ℝ) = 0 := by
      have h1' : (case1XBar V (T \ I) j 1).card = 0 := by omega
      exact_mod_cast h1'
    linarith

private lemma case1_sdiff_card_partition {α : Type*} [DecidableEq α]
    {S S_heavy S' : Finset α} (hSh : S_heavy ⊆ S) (hS'sub : S' ⊆ S \ S_heavy) :
    S.card = S'.card + ((S \ S_heavy) \ S').card + S_heavy.card := by
  have hc1 : S.card = S_heavy.card + (S \ S_heavy).card := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hSh]
    exact Finset.card_union_of_disjoint disjoint_sdiff_self_right
  have hc2 : (S \ S_heavy).card = S'.card + ((S \ S_heavy) \ S').card := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hS'sub]
    exact Finset.card_union_of_disjoint disjoint_sdiff_self_right
  omega

private lemma cels_two_exp_one_le_six : 2 * Real.exp 1 ≤ 6 := by
  have hbd := Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : 0 < 3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.cast_one, div_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
    one_pow, one_mul, abs_one] at hbd
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac3] at hbd
  linarith [(abs_sub_le_iff.mp hbd).1]

private theorem case1_downward_type1 {t M₁ M k D H a b a₀ b₀ rem r'' : Nat} {ε : ℝ}
    (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (hdisj : ∀ {i₁ i₂ : Fin t}, i₁ ≠ i₂ → ∀ j γ, Disjoint (V i₁ j γ) (V i₂ j γ))
    (hH0 : 0 < H) (hk : 10 ^ 6 ≤ k) (hD_ge : 2 ≤ D) (hD8 : D ^ 8 ≤ M) (hM₁_le : M₁ ≤ M)
    (hD5_le : (D ^ 5 : ℝ) ≤ 30 * (M : ℝ) / (k : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {S : Finset (Fin M₁)} {T I : Finset (Fin t)} (hIT : I ⊆ T)
    (hgood : Case1ABGood V M k D ε a b S T)
    (hxbar_ge : ∀ j ∈ S, (93 / 100 : ℝ) * ((2 * H : Nat) : ℝ) ≤ (case1XBarCard V T j : ℝ))
    (hxb_ne : ∀ j ∈ S, (case1XBar V T j 0).Nonempty ∧ (case1XBar V T j 1).Nonempty)
    (hheavy1_card : ((S.filter fun j => (2 * ε / (k : ℝ)) * (case1XBarCard V T j : ℝ) <
      (case1BlockCard V I j : ℝ)).card : ℝ) ≤ (M : ℝ) / (k : ℝ))
    (ha_lt : a < a₀) (c' : Fin t → Bool)
    (hpar1 : (1 / 16 : ℝ) ≤ (case1Space V hH0 T S).probOfEvent
      (fun ω => decide (case1OddCount V S I c' ω % 2 = 1) = true))
    (ih1 : ∀ S' ⊆ S, Case1ABGood V M k D ε (a + 1) b S' (T \ I) → ∀ c'' : Fin t → Bool,
      (case1Space V hH0 (T \ I) S').probOfEvent (fun ω' => case1OddCount V S' (T \ I) c'' ω' < r'') ≤
        (rem : ℝ) * Real.exp (-(D ^ 5 : ℝ) / 2) + binomTail (1 / 16) (a₀ - (a + 1)) r'' +
        binomTail (ε / (32 * (k : ℝ))) (b₀ - b) r'')
    (ih2 : ∀ S' ⊆ S, Case1ABGood V M k D ε (a + 1) b S' (T \ I) → ∀ c'' : Fin t → Bool,
      (case1Space V hH0 (T \ I) S').probOfEvent (fun ω' => case1OddCount V S' (T \ I) c'' ω' < r'' + 1) ≤
        (rem : ℝ) * Real.exp (-(D ^ 5 : ℝ) / 2) + binomTail (1 / 16) (a₀ - (a + 1)) (r'' + 1) +
        binomTail (ε / (32 * (k : ℝ))) (b₀ - b) (r'' + 1)) :
    (case1Space V hH0 T S).probOfEvent (fun ω => case1OddCount V S T c' ω < r'' + 1) ≤
      ((rem + 1 : Nat) : ℝ) * Real.exp (-(D ^ 5 : ℝ) / 2) + binomTail (1 / 16) (a₀ - a) (r'' + 1) +
      binomTail (ε / (32 * (k : ℝ))) (b₀ - b) (r'' + 1) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_0 : (0 : ℝ) ≤ 1 / 16 := by norm_num
  have hp1_1 : (1 / 16 : ℝ) ≤ 1 := by norm_num
  have hp2_0 : (0 : ℝ) ≤ ε / (32 * (k : ℝ)) := by positivity
  have hp2_1 : ε / (32 * (k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (10 ^ 6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let S_heavy := S.filter fun j =>
    (2 * ε / (k : ℝ)) * (case1XBarCard V T j : ℝ) < (case1BlockCard V I j : ℝ)
  have hSh : S_heavy ⊆ S := Finset.filter_subset _ _
  have h2ek_le : 2 * ε / (k : ℝ) ≤ 1 / 32 := by
    rw [div_le_iff₀ hk_pos]
    have : (10 ^ 6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hxb' : ∀ j ∈ S \ S_heavy,
      (case1XBar V (T \ I) j 0).Nonempty ∧ (case1XBar V (T \ I) j 1).Nonempty := by
    intro j hj; obtain ⟨hjS, hjnh⟩ := Finset.mem_sdiff.mp hj
    have hle : (case1BlockCard V I j : ℝ) ≤ (2 * ε / (k : ℝ)) * (case1XBarCard V T j : ℝ) := by
      by_contra hgt; push Not at hgt; exact hjnh (Finset.mem_filter.mpr ⟨hjS, hgt⟩)
    exact case1_xbar_next_nonempty V hdisj hH0 hIT (hxbar_ge j hjS) h2ek_le hle
  have hM_pos : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (pow_pos (by omega : 0 < D) 8) hD8)
  have hmu : 2 * Real.exp 1 * ∑ j ∈ S \ S_heavy,
      (case1CoordProb V hH0 T S j).probOfEvent (fun u => case1SegSurv V I j u = false) ≤
      30 * (M : ℝ) / (k : ℝ) := by
    have hsum_le : ∑ j ∈ S \ S_heavy,
        (case1CoordProb V hH0 T S j).probOfEvent (fun u => case1SegSurv V I j u = false) ≤
        5 * (M : ℝ) / (k : ℝ) := by
      have hterm : ∀ j ∈ S \ S_heavy,
          (case1CoordProb V hH0 T S j).probOfEvent (fun u => case1SegSurv V I j u = false) ≤
          5 / (k : ℝ) := by
        intro j hj; obtain ⟨hjS, hjnh⟩ := Finset.mem_sdiff.mp hj
        have hle : (case1BlockCard V I j : ℝ) ≤ (2 * ε / (k : ℝ)) * (case1XBarCard V T j : ℝ) := by
          by_contra hgt; push Not at hgt; exact hjnh (Finset.mem_filter.mpr ⟨hjS, hgt⟩)
        have hxb_pos : (0 : ℝ) < (case1XBarCard V T j : ℝ) := by
          have : (0 : ℝ) < ((2 * H : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
          linarith [hxbar_ge j hjS]
        have hrat := (div_le_iff₀ hxb_pos).mpr hle
        have h1 := case1_seg_not_surv_prob_le V hdisj hH0 hIT hjS (hxbar_ge j hjS)
        have h2 : 2 * ε / (k : ℝ) ≤ 2 / (k : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hk_pos)
        have h3 : (100 / 43 : ℝ) * (2 / (k : ℝ)) ≤ 5 / (k : ℝ) := by
          rw [show (100 / 43 : ℝ) * (2 / (k : ℝ)) = (200 / 43 : ℝ) / (k : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
        linarith
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((S \ S_heavy).card : ℝ) ≤ (M : ℝ) := by
        have h1 : (S \ S_heavy).card ≤ M₁ := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (S \ S_heavy)
        exact_mod_cast le_trans h1 hM₁_le
      have hmul := mul_le_mul_of_nonneg_right hcard_le (by positivity : (0 : ℝ) ≤ 5 / (k : ℝ))
      linarith [show (M : ℝ) * (5 / (k : ℝ)) = 5 * (M : ℝ) / (k : ℝ) by ring]
    have hm1 := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 2 * Real.exp 1 by positivity)
    have hm2 := mul_le_mul_of_nonneg_right cels_two_exp_one_le_six
      (show (0 : ℝ) ≤ 5 * (M : ℝ) / (k : ℝ) by positivity)
    linarith [show (6 : ℝ) * (5 * (M : ℝ) / (k : ℝ)) = 30 * (M : ℝ) / (k : ℝ) by ring]
  have hgood_next : ∀ S', S' ⊆ S \ S_heavy → (((S \ S_heavy) \ S').card : ℝ) < 30 * (M : ℝ) / (k : ℝ) →
      Case1ABGood V M k D ε (a + 1) b S' (T \ I) := by
    intro S' hS'sub hcard_lt
    refine ⟨?_, ?_⟩
    · have hpart_r : (S.card : ℝ) = (S'.card : ℝ) + (((S \ S_heavy) \ S').card : ℝ) + (S_heavy.card : ℝ) := by
        exact_mod_cast case1_sdiff_card_partition hSh hS'sub
      have hsh_le : (S_heavy.card : ℝ) ≤ (M : ℝ) / (k : ℝ) := hheavy1_card
      have hgood1 := hgood.1
      rw [Nat.cast_add, Nat.cast_one]
      have hmul : ((a : ℝ) + 1) * (31 * (M : ℝ) / (k : ℝ)) =
          (a : ℝ) * (31 * (M : ℝ) / (k : ℝ)) + 31 * (M : ℝ) / (k : ℝ) := by ring
      have h31 : 31 * (M : ℝ) / (k : ℝ) = 30 * (M : ℝ) / (k : ℝ) + (M : ℝ) / (k : ℝ) := by ring
      linarith
    · intro j hjS'
      obtain ⟨hjS, hjnh⟩ := Finset.mem_sdiff.mp (hS'sub hjS')
      have hle : (case1BlockCard V I j : ℝ) ≤ (2 * ε / (k : ℝ)) * (case1XBarCard V T j : ℝ) := by
        by_contra hgt; push Not at hgt; exact hjnh (Finset.mem_filter.mpr ⟨hjS, hgt⟩)
      have hxle : case1XBarCard V T j ≤ 2 * H := by
        unfold case1XBarCard
        have h0 : (case1XBar V T j 0).card ≤ H := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (case1XBar V T j 0)
        have h1 : (case1XBar V T j 1).card ≤ H := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (case1XBar V T j 1)
        omega
      have hsd := case1XBarCard_sdiff V hdisj hIT j
      have hsub_r : ((2 * H - case1XBarCard V (T \ I) j : Nat) : ℝ) =
          ((2 * H - case1XBarCard V T j : Nat) : ℝ) + (case1BlockCard V I j : ℝ) := by
        exact_mod_cast (show 2 * H - case1XBarCard V (T \ I) j =
          (2 * H - case1XBarCard V T j) + case1BlockCard V I j by omega)
      have hblk_le2 : (case1BlockCard V I j : ℝ) ≤ ((2 * H : Nat) : ℝ) * (2 * ε / (k : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hxle : (case1XBarCard V T j : ℝ) ≤ ((2 * H : Nat) : ℝ))
          (show (0 : ℝ) ≤ 2 * ε / (k : ℝ) by positivity)
        linarith
      have hgood2 := hgood.2 j hjS
      rw [hsub_r, Nat.cast_add, Nat.cast_one]
      linarith [show ((2 * H : Nat) : ℝ) * (2 * ε * ((a : ℝ) + 1) / (k : ℝ) + (b : ℝ) / (D ^ 5 : ℝ)) =
        ((2 * H : Nat) : ℝ) * (2 * ε * (a : ℝ) / (k : ℝ) + (b : ℝ) / (D ^ 5 : ℝ)) +
        ((2 * H : Nat) : ℝ) * (2 * ε / (k : ℝ)) by ring]
  have hstep := case1_step_chernoff_ltp (D := D) V hdisj hH0 hIT hSh hxb_ne hxb' c' r''
    (by positivity) hp1_0
    (by linarith [mul_nonneg (Nat.cast_nonneg rem) (Real.exp_nonneg (-(D ^ 5 : ℝ) / 2)),
      binomTail_nonneg hp1_0 hp1_1 (a₀ - (a + 1)) r'',
      binomTail_nonneg hp2_0 hp2_1 (b₀ - b) r''])
    (by linarith [binomTail_mono_r hp1_0 hp1_1 (a₀ - (a + 1)) r'',
      binomTail_mono_r hp2_0 hp2_1 (b₀ - b) r''])
    hD5_le hpar1 hmu
    (fun S' hsub hlt c'' => ih1 S' (hsub.trans Finset.sdiff_subset) (hgood_next S' hsub hlt) c'')
    (fun S' hsub hlt c'' => ih2 S' (hsub.trans Finset.sdiff_subset) (hgood_next S' hsub hlt) c'')
  have ha_sub : a₀ - a = (a₀ - (a + 1)) + 1 := by omega
  rw [ha_sub]; simp only [binomTail, Nat.cast_add, Nat.cast_one]
  have hbm := mul_le_mul_of_nonneg_left (binomTail_mono_r hp2_0 hp2_1 (b₀ - b) r'') hp1_0
  linarith

private theorem case1_downward_type2 {t M₁ M k D H a b a₀ b₀ rem r'' : Nat} {ε : ℝ}
    (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (hdisj : ∀ {i₁ i₂ : Fin t}, i₁ ≠ i₂ → ∀ j γ, Disjoint (V i₁ j γ) (V i₂ j γ))
    (hH0 : 0 < H) (hk : 10 ^ 6 ≤ k) (hD_ge : 2 ≤ D) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {S : Finset (Fin M₁)} {T I : Finset (Fin t)} (hIT : I ⊆ T)
    (hgood : Case1ABGood V M k D ε a b S T)
    (hxbar_ge : ∀ j ∈ S, (93 / 100 : ℝ) * ((2 * H : Nat) : ℝ) ≤ (case1XBarCard V T j : ℝ))
    (hxb_ne : ∀ j ∈ S, (case1XBar V T j 0).Nonempty ∧ (case1XBar V T j 1).Nonempty)
    (hδ_lt : (∑ j ∈ S, (case1BlockCard V I j : ℝ) / (case1XBarCard V T j : ℝ)) < 1)
    (hb_lt : b < b₀) (c' : Fin t → Bool)
    (hpar2 : ε / (32 * (k : ℝ)) ≤ (case1Space V hH0 T S).probOfEvent
      (fun ω => decide (case1OddCount V S I c' ω % 2 = 1) = true))
    (ih1 : ∀ S' ⊆ S, Case1ABGood V M k D ε a (b + 1) S' (T \ I) → ∀ c'' : Fin t → Bool,
      (case1Space V hH0 (T \ I) S').probOfEvent (fun ω' => case1OddCount V S' (T \ I) c'' ω' < r'') ≤
        (rem : ℝ) * Real.exp (-(D ^ 5 : ℝ) / 2) + binomTail (1 / 16) (a₀ - a) r'' +
        binomTail (ε / (32 * (k : ℝ))) (b₀ - (b + 1)) r'')
    (ih2 : ∀ S' ⊆ S, Case1ABGood V M k D ε a (b + 1) S' (T \ I) → ∀ c'' : Fin t → Bool,
      (case1Space V hH0 (T \ I) S').probOfEvent (fun ω' => case1OddCount V S' (T \ I) c'' ω' < r'' + 1) ≤
        (rem : ℝ) * Real.exp (-(D ^ 5 : ℝ) / 2) + binomTail (1 / 16) (a₀ - a) (r'' + 1) +
        binomTail (ε / (32 * (k : ℝ))) (b₀ - (b + 1)) (r'' + 1)) :
    (case1Space V hH0 T S).probOfEvent (fun ω => case1OddCount V S T c' ω < r'' + 1) ≤
      ((rem + 1 : Nat) : ℝ) * Real.exp (-(D ^ 5 : ℝ) / 2) + binomTail (1 / 16) (a₀ - a) (r'' + 1) +
      binomTail (ε / (32 * (k : ℝ))) (b₀ - b) (r'' + 1) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_0 : (0 : ℝ) ≤ 1 / 16 := by norm_num
  have hp1_1 : (1 / 16 : ℝ) ≤ 1 := by norm_num
  have hp2_0 : (0 : ℝ) ≤ ε / (32 * (k : ℝ)) := by positivity
  have hp2_1 : ε / (32 * (k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (10 ^ 6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hD5_ge : (32 : ℝ) ≤ (D ^ 5 : ℝ) := by
    have : 2 ^ 5 ≤ D ^ 5 := Nat.pow_le_pow_left hD_ge 5
    have : (32 : Nat) ≤ D ^ 5 := by omega
    exact_mod_cast this
  have hD5_pos : (0 : ℝ) < (D ^ 5 : ℝ) := by linarith
  set δ : ℝ := ∑ j ∈ S, (case1BlockCard V I j : ℝ) / (case1XBarCard V T j : ℝ)
  let S_heavy := S.filter fun j =>
    (1 / (D ^ 5 : ℝ)) * (case1XBarCard V T j : ℝ) < (case1BlockCard V I j : ℝ)
  have hSh : S_heavy ⊆ S := Finset.filter_subset _ _
  have hSh_card : (S_heavy.card : ℝ) ≤ (D ^ 5 : ℝ) := by
    have hsum_sh : (S_heavy.card : ℝ) * (1 / (D ^ 5 : ℝ)) ≤ δ := by
      calc
        (S_heavy.card : ℝ) * (1 / (D ^ 5 : ℝ))
            = ∑ _j ∈ S_heavy, (1 / (D ^ 5 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S_heavy, (case1BlockCard V I j : ℝ) / (case1XBarCard V T j : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have ⟨hjS, hgt⟩ := Finset.mem_filter.mp hj
          have hxb_pos : (0 : ℝ) < (case1XBarCard V T j : ℝ) := by
            have : (0 : ℝ) < ((2 * H : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
            linarith [hxbar_ge j hjS]
          exact le_of_lt ((lt_div_iff₀ hxb_pos).mpr hgt)
        _ ≤ δ := Finset.sum_le_sum_of_subset_of_nonneg hSh fun j _ _ => by positivity
    have h1 := mul_le_mul_of_nonneg_right hsum_sh (le_of_lt hD5_pos)
    have h2 := mul_le_mul_of_nonneg_right (le_of_lt hδ_lt) (le_of_lt hD5_pos)
    have hsimp : (S_heavy.card : ℝ) * (1 / (D ^ 5 : ℝ)) * (D ^ 5 : ℝ) = (S_heavy.card : ℝ) := by
      field_simp [ne_of_gt hD5_pos]
    linarith
  have h1D5 : 1 / (D ^ 5 : ℝ) ≤ 1 / 32 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hD5_ge
  have hxb' : ∀ j ∈ S \ S_heavy,
      (case1XBar V (T \ I) j 0).Nonempty ∧ (case1XBar V (T \ I) j 1).Nonempty := by
    intro j hj; obtain ⟨hjS, hjnh⟩ := Finset.mem_sdiff.mp hj
    have hle : (case1BlockCard V I j : ℝ) ≤ (1 / (D ^ 5 : ℝ)) * (case1XBarCard V T j : ℝ) := by
      by_contra hgt; push Not at hgt; exact hjnh (Finset.mem_filter.mpr ⟨hjS, hgt⟩)
    exact case1_xbar_next_nonempty V hdisj hH0 hIT (hxbar_ge j hjS) h1D5 hle
  have hmu : 2 * Real.exp 1 * ∑ j ∈ S \ S_heavy,
      (case1CoordProb V hH0 T S j).probOfEvent (fun u => case1SegSurv V I j u = false) ≤
      (D ^ 5 : ℝ) := by
    have hsum_le : ∑ j ∈ S \ S_heavy,
        (case1CoordProb V hH0 T S j).probOfEvent (fun u => case1SegSurv V I j u = false) ≤
        (100 / 43 : ℝ) * δ := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun j hj =>
        case1_seg_not_surv_prob_le V hdisj hH0 hIT (Finset.mem_sdiff.mp hj).1
          (hxbar_ge j (Finset.mem_sdiff.mp hj).1)) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun j _ _ => by positivity
    have hδ_nn : 0 ≤ δ := Finset.sum_nonneg fun j _ => by positivity
    have hm1 := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 2 * Real.exp 1 by positivity)
    have hm2 := mul_le_mul_of_nonneg_right cels_two_exp_one_le_six
      (show (0 : ℝ) ≤ (100 / 43 : ℝ) * δ by positivity)
    linarith
  have hgood_next : ∀ S', S' ⊆ S \ S_heavy → (((S \ S_heavy) \ S').card : ℝ) < (D ^ 5 : ℝ) →
      Case1ABGood V M k D ε a (b + 1) S' (T \ I) := by
    intro S' hS'sub hcard_lt
    refine ⟨?_, ?_⟩
    · have hpart_r : (S.card : ℝ) = (S'.card : ℝ) + (((S \ S_heavy) \ S').card : ℝ) + (S_heavy.card : ℝ) := by
        exact_mod_cast case1_sdiff_card_partition hSh hS'sub
      have hgood1 := hgood.1
      rw [Nat.cast_add, Nat.cast_one]
      have hmul : ((b : ℝ) + 1) * (2 * (D ^ 5 : ℝ)) =
          (b : ℝ) * (2 * (D ^ 5 : ℝ)) + 2 * (D ^ 5 : ℝ) := by ring
      linarith
    · intro j hjS'
      obtain ⟨hjS, hjnh⟩ := Finset.mem_sdiff.mp (hS'sub hjS')
      have hle : (case1BlockCard V I j : ℝ) ≤ (1 / (D ^ 5 : ℝ)) * (case1XBarCard V T j : ℝ) := by
        by_contra hgt; push Not at hgt; exact hjnh (Finset.mem_filter.mpr ⟨hjS, hgt⟩)
      have hxle : case1XBarCard V T j ≤ 2 * H := by
        unfold case1XBarCard
        have h0 : (case1XBar V T j 0).card ≤ H := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (case1XBar V T j 0)
        have h1 : (case1XBar V T j 1).card ≤ H := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (case1XBar V T j 1)
        omega
      have hsd := case1XBarCard_sdiff V hdisj hIT j
      have hsub_r : ((2 * H - case1XBarCard V (T \ I) j : Nat) : ℝ) =
          ((2 * H - case1XBarCard V T j : Nat) : ℝ) + (case1BlockCard V I j : ℝ) := by
        exact_mod_cast (show 2 * H - case1XBarCard V (T \ I) j =
          (2 * H - case1XBarCard V T j) + case1BlockCard V I j by omega)
      have hblk_le2 : (case1BlockCard V I j : ℝ) ≤ ((2 * H : Nat) : ℝ) * (1 / (D ^ 5 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hxle : (case1XBarCard V T j : ℝ) ≤ ((2 * H : Nat) : ℝ))
          (by positivity : (0 : ℝ) ≤ 1 / (D ^ 5 : ℝ))
        linarith
      have hgood2 := hgood.2 j hjS
      rw [hsub_r, Nat.cast_add, Nat.cast_one]
      linarith [show ((2 * H : Nat) : ℝ) * (2 * ε * (a : ℝ) / (k : ℝ) + ((b : ℝ) + 1) / (D ^ 5 : ℝ)) =
        ((2 * H : Nat) : ℝ) * (2 * ε * (a : ℝ) / (k : ℝ) + (b : ℝ) / (D ^ 5 : ℝ)) +
        ((2 * H : Nat) : ℝ) * (1 / (D ^ 5 : ℝ)) by ring]
  have hstep := case1_step_chernoff_ltp (D := D) V hdisj hH0 hIT hSh hxb_ne hxb' c' r''
    hD5_pos hp2_0
    (by linarith [mul_nonneg (Nat.cast_nonneg rem) (Real.exp_nonneg (-(D ^ 5 : ℝ) / 2)),
      binomTail_nonneg hp1_0 hp1_1 (a₀ - a) r'',
      binomTail_nonneg hp2_0 hp2_1 (b₀ - (b + 1)) r''])
    (by linarith [binomTail_mono_r hp1_0 hp1_1 (a₀ - a) r'',
      binomTail_mono_r hp2_0 hp2_1 (b₀ - (b + 1)) r''])
    (le_refl _) hpar2 hmu
    (fun S' hsub hlt c'' => ih1 S' (hsub.trans Finset.sdiff_subset) (hgood_next S' hsub hlt) c'')
    (fun S' hsub hlt c'' => ih2 S' (hsub.trans Finset.sdiff_subset) (hgood_next S' hsub hlt) c'')
  have hb_sub : b₀ - b = (b₀ - (b + 1)) + 1 := by omega
  rw [hb_sub]; simp only [binomTail, Nat.cast_add, Nat.cast_one]
  have ham := mul_le_mul_of_nonneg_left (binomTail_mono_r hp1_0 hp1_1 (a₀ - a) r'') hp2_0
  linarith

/-- **Downward Induction for Case 1 (`CELS '18` Claim 21 & Eq. 25):**
for any disjoint factor-variable family `V` on `M₁ ≥ M/8` `E_3`-segments satisfying the Case 1
shattering and lightness conditions, the probability under the uniform product distribution
`case1Space V _ Finset.univ Finset.univ` that fewer than `r` factors have odd live-variable count is
bounded by `(a₀ + b₀) · exp(-D^5 / 2) + binomTail (1/16) a₀ r + binomTail (ε/(32k)) b₀ r`, where
`a₀ = k / 500` and `b₀ = D^3 / 200`. -/
theorem cels_case1_downward_ind {t M₁ M k D H : Nat} {ε : ℝ}
    (V : Fin t → Fin M₁ → Fin 2 → Finset (Fin H))
    (hdisj : ∀ {i₁ i₂ : Fin t}, i₁ ≠ i₂ → ∀ j γ, Disjoint (V i₁ j γ) (V i₂ j γ))
    (hH : 1 ≤ H) (hk : 10 ^ 6 ≤ k) (hD_ge : 2 ≤ D) (hD8 : D ^ 8 ≤ M)
    (hM₁ : M ≤ 8 * M₁) (hM₁_le : M₁ ≤ M)
    (hD5_le : (D ^ 5 : ℝ) ≤ 30 * (M : ℝ) / (k : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε_lb : 1 / (10 * (D ^ 2 : ℝ)) ≤ ε)
    (hdens : ∀ j : Fin M₁, ε * ((2 * H : Nat) : ℝ) ≤ (case1BlockCard V Finset.univ j : ℝ))
    (hshat : ∀ (i : Fin t) (j : Fin M₁),
      ((V i j 0).card + (V i j 1).card : ℝ) ≤ ((2 * H : Nat) : ℝ) / 4)
    (hlight : ∀ i : Fin t,
      ((Finset.univ.filter fun j : Fin M₁ =>
        (ε / (k : ℝ)) * ((2 * H : Nat) : ℝ) ≤ ((V i j 0).card + (V i j 1).card : ℝ)).card : ℝ) ≤
        (M : ℝ) / (k : ℝ))
    (c : Fin t → Bool) (r : Nat) :
    (case1Space V (by omega) Finset.univ Finset.univ).probOfEvent
        (fun ω => case1OddCount V Finset.univ Finset.univ c ω < r) ≤
      (((k / 500 + D ^ 3 / 200 : Nat) : ℝ)) * Real.exp (-(D ^ 5 : ℝ) / 2) +
      binomTail (1 / 16) (k / 500) r +
      binomTail (ε / (32 * (k : ℝ))) (D ^ 3 / 200) r := by
  classical
  have hH0 : 0 < H := by omega
  let a₀ : Nat := k / 500
  let b₀ : Nat := D ^ 3 / 200
  have hp1_0 : (0 : ℝ) ≤ 1 / 16 := by norm_num
  have hp1_1 : (1 / 16 : ℝ) ≤ 1 := by norm_num
  have hp2_0 : (0 : ℝ) ≤ ε / (32 * (k : ℝ)) := by positivity
  have hp2_1 : ε / (32 * (k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (10 ^ 6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  suffices hind : ∀ (rem : Nat) (a b : Nat) (S : Finset (Fin M₁)) (T : Finset (Fin t))
      (c' : Fin t → Bool) (r' : Nat),
      a ≤ a₀ → b ≤ b₀ → (a₀ - a) + (b₀ - b) = rem → Case1ABGood V M k D ε a b S T →
      (case1Space V hH0 T S).probOfEvent (fun ω => case1OddCount V S T c' ω < r') ≤
        (rem : ℝ) * Real.exp (-(D ^ 5 : ℝ) / 2) + binomTail (1 / 16) (a₀ - a) r' +
        binomTail (ε / (32 * (k : ℝ))) (b₀ - b) r' by
    have hgood0 : Case1ABGood V M k D ε 0 0 Finset.univ Finset.univ := by
      refine ⟨by simp [Fintype.card_fin], fun j _ => ?_⟩
      have huniv : case1XBarCard V Finset.univ j = 2 * H := by
        unfold case1XBarCard case1XBar; simp [Fintype.card_fin]; omega
      rw [huniv, Nat.sub_self, Nat.cast_zero]; simp
    simpa [a₀, b₀] using hind (a₀ + b₀) 0 0 Finset.univ Finset.univ c r
      (Nat.zero_le _) (Nat.zero_le _) (by omega) hgood0
  intro rem
  induction rem with
  | zero =>
      intro a b S T c' r' ha hb hrem _
      cases r' with
      | zero =>
          have hemp : (case1Space V hH0 T S).probOfEvent (fun ω => case1OddCount V S T c' ω < 0) = 0 := by
            unfold FinProbSpace.probOfEvent; simp
          rw [hemp]; simp [binomTail]
      | succ r'' =>
          have hae : a₀ - a = 0 := by omega
          rw [hae]; simp only [Nat.cast_zero, zero_mul, zero_add, binomTail]
          linarith [(case1Space V hH0 T S).probOfEvent_le_one (fun ω => case1OddCount V S T c' ω < r'' + 1),
            binomTail_nonneg hp2_0 hp2_1 (b₀ - b) (r'' + 1)]
  | succ rem ih =>
      intro a b S T c' r' ha hb hrem hgood
      cases r' with
      | zero =>
          have hemp : (case1Space V hH0 T S).probOfEvent (fun ω => case1OddCount V S T c' ω < 0) = 0 := by
            unfold FinProbSpace.probOfEvent; simp
          rw [hemp]; simp only [binomTail, add_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
      | succ r'' =>
          by_cases hdone : a = a₀ ∨ b = b₀
          · have hle1 := (case1Space V hH0 T S).probOfEvent_le_one (fun ω => case1OddCount V S T c' ω < r'' + 1)
            have hrem_nn : 0 ≤ ((rem + 1 : Nat) : ℝ) * Real.exp (-(D ^ 5 : ℝ) / 2) :=
              mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
            rcases hdone with rfl | rfl
            · rw [Nat.sub_self]; simp only [binomTail]
              linarith [binomTail_nonneg hp2_0 hp2_1 (b₀ - b) (r'' + 1)]
            · rw [Nat.sub_self]; simp only [binomTail]
              linarith [binomTail_nonneg hp1_0 hp1_1 (a₀ - a) (r'' + 1)]
          · push Not at hdone
            have ha_lt : a < a₀ := by omega
            have hb_lt : b < b₀ := by omega
            have ha_r : (a : ℝ) < (k : ℝ) / 500 := by
              have h1 : a * 500 < k := by dsimp only [a₀] at ha_lt; omega
              have h2 : (a : ℝ) * 500 < (k : ℝ) := by exact_mod_cast h1
              linarith
            have hb1_r : (b : ℝ) ≤ (D ^ 3 : ℝ) / 200 := by
              have h1 : b * 200 ≤ D ^ 3 := by dsimp only [b₀] at hb_lt; omega
              have h2 : (b : ℝ) * 200 ≤ (D ^ 3 : ℝ) := by exact_mod_cast h1
              linarith
            have hb2_r : (b : ℝ) ≤ ε * (D ^ 5 : ℝ) / 20 := by
              have hD2_pos : (0 : ℝ) < (D ^ 2 : ℝ) := by positivity
              have h2 := mul_le_mul_of_nonneg_right hε_lb (show (0 : ℝ) ≤ (D ^ 5 : ℝ) by positivity)
              have h3 : (1 / (10 * (D ^ 2 : ℝ))) * (D ^ 5 : ℝ) = (D ^ 3 : ℝ) / 10 := by
                field_simp [ne_of_gt hD2_pos]
              linarith
            obtain ⟨_, hxbar_ge, I, hIT, hblk_le, hheavy1_card, j₀, hj₀S, hbig⟩ :=
              cels_case1_claim20 V hdisj hH hk (by omega) hD8 hM₁ hε0 hε1 hdens hshat hlight
                hgood ha_r hb1_r hb2_r
            have hxb_ne : ∀ j ∈ S, (case1XBar V T j 0).Nonempty ∧ (case1XBar V T j 1).Nonempty := by
              intro j hj
              have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH0
              refine ⟨Finset.card_pos.mp ?_, Finset.card_pos.mp ?_⟩
              · by_contra h0; push Not at h0
                have hc : ((case1XBar V T j 0).card : ℝ) = 0 := by
                  have : (case1XBar V T j 0).card = 0 := by omega
                  exact_mod_cast this
                linarith [case1_xbar_half_ge V (hxbar_ge j hj) 0]
              · by_contra h1; push Not at h1
                have hc : ((case1XBar V T j 1).card : ℝ) = 0 := by
                  have : (case1XBar V T j 1).card = 0 := by omega
                  exact_mod_cast this
                linarith [case1_xbar_half_ge V (hxbar_ge j hj) 1]
            set δ : ℝ := ∑ j ∈ S, (case1BlockCard V I j : ℝ) / (case1XBarCard V T j : ℝ)
            have hpar_lb : min ((1 / 16 : ℝ) * δ) (1 / 10) ≤
                (case1Space V hH0 T S).probOfEvent
                  (fun ω => decide (case1OddCount V S I c' ω % 2 = 1) = true) := by
              let xorW : (Fin M₁ → Fin H × Fin H) → Bool := fun ω =>
                decide ((Finset.univ.filter fun j => case1SegHitParity V I S j (ω j) = true).card % 2 = 1)
              have hu := unbias_xor_indep_ge (case1CoordProb V hH0 T S) (case1SegHitParity V I S)
              have hsum_ge : (1 / 8 : ℝ) * δ ≤
                  ∑ j : Fin M₁, boolUnbias (case1CoordProb V hH0 T S j) (case1SegHitParity V I S j) := by
                rw [Finset.mul_sum]
                refine le_trans (Finset.sum_le_sum fun j hj =>
                  case1_seg_unbias_ge V hdisj hH0 hIT hj (hxbar_ge j hj) (hblk_le j hj)) ?_
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ =>
                  le_min ((case1CoordProb V hH0 T S j).probOfEvent_nonneg _)
                    ((case1CoordProb V hH0 T S j).probOfEvent_nonneg _)
              refine le_trans (le_trans (min_le_min_right _ (by linarith)) hu) ?_
              let cI : Bool := decide ((I.filter fun i => c' i = true).card % 2 = 1)
              have hpt : ∀ ω, decide (case1OddCount V S I c' ω % 2 = 1) = xor cI (xorW ω) :=
                fun ω => case1_oddCount_parity_I V hdisj S I c' ω
              cases hcI : cI with
              | false =>
                  exact le_trans (min_le_right _ _) ((case1Space V hH0 T S).probOfEvent_mono fun ω hω => by
                    change xorW ω = true at hω; rw [hpt ω, hcI, hω]; rfl)
              | true =>
                  exact le_trans (min_le_left _ _) ((case1Space V hH0 T S).probOfEvent_mono fun ω hω => by
                    change xorW ω = false at hω; rw [hpt ω, hcI, hω]; rfl)
            by_cases hType1 : 1 ≤ δ
            · exact case1_downward_type1 V hdisj hH0 hk hD_ge hD8 hM₁_le hD5_le hε0 hε1 hIT hgood
                hxbar_ge hxb_ne hheavy1_card ha_lt c' (le_trans (le_min (by linarith) (by norm_num)) hpar_lb)
                (fun S' _ hgn c'' => ih (a + 1) b S' (T \ I) c'' r'' (by omega) hb (by omega) hgn)
                (fun S' _ hgn c'' => ih (a + 1) b S' (T \ I) c'' (r'' + 1) (by omega) hb (by omega) hgn)
            · push Not at hType1
              have hδ_lb : ε / (2 * (k : ℝ)) ≤ δ := by
                have hxb_pos : (0 : ℝ) < (case1XBarCard V T j₀ : ℝ) := by
                  have : (0 : ℝ) < ((2 * H : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
                  linarith [hxbar_ge j₀ hj₀S]
                exact le_trans ((le_div_iff₀ hxb_pos).mpr hbig) (Finset.single_le_sum
                  (f := fun j => (case1BlockCard V I j : ℝ) / (case1XBarCard V T j : ℝ))
                  (fun j _ => by positivity) hj₀S)
              have hp2_le10 : ε / (32 * (k : ℝ)) ≤ 1 / 10 := by
                rw [div_le_iff₀ (by positivity)]
                have : (10 ^ 6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                linarith
              have hp2_le_d : ε / (32 * (k : ℝ)) ≤ (1 / 16 : ℝ) * δ := by
                linarith [show ε / (32 * (k : ℝ)) = (1 / 16 : ℝ) * (ε / (2 * (k : ℝ))) by ring]
              exact case1_downward_type2 V hdisj hH0 hk hD_ge hε0 hε1 hIT hgood hxbar_ge hxb_ne
                hType1 hb_lt c' (le_trans (le_min hp2_le_d hp2_le10) hpar_lb)
                (fun S' _ hgn c'' => ih a (b + 1) S' (T \ I) c'' r'' ha (by omega) (by omega) hgn)
                (fun S' _ hgn c'' => ih a (b + 1) S' (T \ I) c'' (r'' + 1) ha (by omega) (by omega) hgn)

/-!
## Section 2. Partial Constant Restrictions, Exterior Variable Projection, and Cases 0 & 1
-/

/-- Substitution map sending `v` to `C a` when `r v = some a` and leaving `X v` untouched when
`r v = none`. -/
noncomputable def constSubst {F : Type} [CommSemiring F] {n : Nat}
    (r : Fin n → Option F) (v : Fin n) : MvPolynomial (Fin n) F :=
  match r v with
  | some a => MvPolynomial.C a
  | none => MvPolynomial.X v

/-- Apply a partial constant restriction `r : Fin n → Option F` to a `RawLinForm F n` while
preserving its syntactic variable set `L.vars` verbatim. -/
def applyConstRestrLin {F : Type} [CommSemiring F] {n : Nat}
    (r : Fin n → Option F) (L : RawLinForm F n) : RawLinForm F n :=
  (L.1 + (L.2.1.map fun p => match r p.2 with | some a => p.1 * a | none => 0).sum,
   L.2.1.filter fun p => (r p.2).isNone,
   L.2.2)

/-- `applyConstRestrLin` preserves `vars` definitionally. -/
@[simp] theorem applyConstRestrLin_vars {F : Type} [CommSemiring F] {n : Nat}
    (r : Fin n → Option F) (L : RawLinForm F n) :
    (applyConstRestrLin r L).vars = L.vars := rfl

/-- `applyConstRestrLin` preserves `IsValid`. -/
theorem applyConstRestrLin_isValid {F : Type} [CommSemiring F] {n : Nat}
    (r : Fin n → Option F) {L : RawLinForm F n} (hL : L.IsValid) :
    (applyConstRestrLin r L).IsValid := by
  intro p hp
  exact hL p (List.mem_of_mem_filter hp)

/-- `applyConstRestrLin` commutes with `MvPolynomial.aeval (constSubst r)`. -/
theorem applyConstRestrLin_eval {F : Type} [CommSemiring F] {n : Nat}
    (r : Fin n → Option F) (L : RawLinForm F n) :
    (applyConstRestrLin r L).eval = MvPolynomial.aeval (constSubst r) L.eval := by
  unfold RawLinForm.eval applyConstRestrLin
  simp only [map_add, MvPolynomial.aeval_C, map_list_sum, List.map_map, MvPolynomial.algebraMap_eq]
  rw [add_assoc]
  congr 1
  induction L.2.1 with
  | nil => simp
  | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, Function.comp_apply, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, constSubst]
      cases hr : r p.2 with
      | none =>
          simp only [Option.isNone_none, ↓reduceIte, List.map_cons, List.sum_cons, map_zero,
            zero_add, ← ih]
          ring
      | some a =>
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, map_mul, add_assoc, ih]

/-- Apply a partial constant restriction `r : Fin n → Option F` to a `RawProdML F n d` tree while
preserving its syntactic variable sets, validity, and internal `Σ` fan-in bounds. -/
def applyConstRestrProd {F : Type} [CommSemiring F] {n : Nat} (r : Fin n → Option F) :
    ∀ {d : Nat}, RawProdML F n d → RawProdML F n d
  | 0, (c, fs) => (c, fs.map (applyConstRestrLin r))
  | _ + 1, (c, fs) => (c, fs.map fun p => (p.1.map (applyConstRestrProd r), p.2))

/-- `applyConstRestrProd` preserves `vars`. -/
@[simp] theorem applyConstRestrProd_vars {F : Type} [CommSemiring F] {n : Nat}
    (r : Fin n → Option F) :
    ∀ {d : Nat} (t : RawProdML F n d), RawProdML.vars (applyConstRestrProd r t) = RawProdML.vars t
  | 0, (_, fs) => by
      simp only [applyConstRestrProd, RawProdML.vars, List.foldr_map, applyConstRestrLin_vars]
  | _ + 1, (_, fs) => by
      simp only [applyConstRestrProd, RawProdML.vars, List.foldr_map]

/-- `applyConstRestrProd` preserves `IsValid`. -/
theorem applyConstRestrProd_isValid {F : Type} [CommSemiring F] {n : Nat}
    (r : Fin n → Option F) :
    ∀ {d : Nat} {t : RawProdML F n d}, RawProdML.IsValid t →
      RawProdML.IsValid (applyConstRestrProd r t)
  | 0, (_, fs), ht => by
      refine ⟨?_, fun L hL => ?_⟩
      · have hmap : (fs.map (applyConstRestrLin r)).map RawLinForm.vars = fs.map RawLinForm.vars := by
          rw [List.map_map]; rfl
        rw [hmap]; exact ht.1
      · obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
        exact ⟨applyConstRestrLin_isValid r (ht.2 L₀ hL₀).1, (ht.2 L₀ hL₀).2⟩
  | d + 1, (_, fs), ht => by
      refine ⟨?_, fun p hp => ?_⟩
      · have hmap : (fs.map fun p => (p.1.map (applyConstRestrProd r), p.2)).map Prod.snd =
            fs.map Prod.snd := by
          rw [List.map_map]; rfl
        rw [hmap]; exact ht.1
      · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
        refine ⟨(ht.2 p₀ hp₀).1, fun t' ht' => ?_⟩
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht'
        have hsub := (ht.2 p₀ hp₀).2 t₀ ht₀
        exact ⟨applyConstRestrProd_isValid r hsub.1, by rw [applyConstRestrProd_vars]; exact hsub.2⟩

/-- `applyConstRestrProd` preserves `InternalSumFanInLe B`. -/
theorem applyConstRestrProd_internalSumFanInLe {F : Type} [CommSemiring F] {n B : Nat}
    (r : Fin n → Option F) :
    ∀ {d : Nat} {t : RawProdML F n d}, RawProdML.InternalSumFanInLe B t →
      RawProdML.InternalSumFanInLe B (applyConstRestrProd r t)
  | 0, (_, _), _ => trivial
  | d + 1, (_, fs), ht => by
      intro p hp
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      refine ⟨by simpa using (ht p₀ hp₀).1, fun t' ht' => ?_⟩
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht'
      exact applyConstRestrProd_internalSumFanInLe r ((ht p₀ hp₀).2 t₀ ht₀)

/-- `applyConstRestrProd` commutes with `MvPolynomial.aeval (constSubst r)`. -/
theorem applyConstRestrProd_eval {F : Type} [CommSemiring F] {n : Nat} (r : Fin n → Option F) :
    ∀ {d : Nat} (t : RawProdML F n d),
      RawProdML.eval (applyConstRestrProd r t) = MvPolynomial.aeval (constSubst r) (RawProdML.eval t)
  | 0, (c, fs) => by
      simp only [applyConstRestrProd, RawProdML.eval, map_mul, MvPolynomial.aeval_C,
        map_list_prod, List.map_map]
      congr 1
      refine congrArg List.prod (List.map_congr_left fun L _ => applyConstRestrLin_eval r L)
  | d + 1, (c, fs) => by
      simp only [applyConstRestrProd, RawProdML.eval, map_mul, MvPolynomial.aeval_C,
        map_list_prod, List.map_map]
      congr 1
      refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
      simp only [Function.comp_apply, map_list_sum, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun t _ => applyConstRestrProd_eval r t)

/-- Apply a partial constant restriction `r` to a `SumMLTree F n d`. -/
def applyConstRestrTree {F : Type} [CommSemiring F] {n d : Nat}
    (r : Fin n → Option F) (Φ : SumMLTree F n d) : SumMLTree F n d where
  terms := Φ.terms.map (applyConstRestrProd r)
  valid := fun t ht => by
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact applyConstRestrProd_isValid r (Φ.valid t₀ ht₀)

/-- `applyConstRestrTree` preserves top-level term count. -/
@[simp] theorem applyConstRestrTree_length {F : Type} [CommSemiring F] {n d : Nat}
    (r : Fin n → Option F) (Φ : SumMLTree F n d) :
    (applyConstRestrTree r Φ).terms.length = Φ.terms.length := by
  simp [applyConstRestrTree]

/-- `applyConstRestrTree` preserves `InternalSumFanInLe B`. -/
theorem applyConstRestrTree_internalSumFanInLe {F : Type} [CommSemiring F] {n d B : Nat}
    (r : Fin n → Option F) {Φ : SumMLTree F n d} (hΦ : Φ.InternalSumFanInLe B) :
    (applyConstRestrTree r Φ).InternalSumFanInLe B := by
  intro t ht
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
  exact applyConstRestrProd_internalSumFanInLe r (hΦ t₀ ht₀)

/-- `applyConstRestrTree` commutes with `MvPolynomial.aeval (constSubst r)`. -/
theorem applyConstRestrTree_eval {F : Type} [CommSemiring F] {n d : Nat}
    (r : Fin n → Option F) (Φ : SumMLTree F n d) :
    (applyConstRestrTree r Φ).eval = MvPolynomial.aeval (constSubst r) Φ.eval := by
  unfold SumMLTree.eval applyConstRestrTree
  simp only [map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t _ => applyConstRestrProd_eval r t)

/-- Zero-projection algebra endomorphism killing all variables outside `U`. -/
noncomputable def killOutside {F : Type} [CommSemiring F] {n : Nat} (U : Finset (Fin n)) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
  MvPolynomial.aeval fun v => if v ∈ U then MvPolynomial.X v else 0

/-- Killing variables outside `Y ∪ Z` leaves `partMatrix Y Z P` identically unchanged. -/
theorem partMatrix_killOutside_eq {F : Type} [CommSemiring F] {n : Nat}
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F) :
    partMatrix Y Z (killOutside (Y ∪ Z) P) = partMatrix Y Z P := by
  classical
  ext S T
  simp only [partMatrix, Matrix.of_apply]
  have hS : S.1 ⊆ Y := Finset.mem_powerset.mp S.2
  have hT : T.1 ⊆ Z := Finset.mem_powerset.mp T.2
  have hsub : S.1 ∪ T.1 ⊆ Y ∪ Z := Finset.union_subset_union hS hT
  have hkill_mon : ∀ (μ : Fin n →₀ Nat) (a : F),
      (killOutside (Y ∪ Z) (MvPolynomial.monomial μ a)).coeff (subsetMono (S.1 ∪ T.1)) =
        (MvPolynomial.monomial μ a).coeff (subsetMono (S.1 ∪ T.1)) := by
    intro μ a
    unfold killOutside
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    by_cases hall : ∀ v ∈ μ.support, v ∈ Y ∪ Z
    · have hprod : (μ.prod fun v e => (if v ∈ Y ∪ Z then (MvPolynomial.X v : MvPolynomial (Fin n) F) else 0) ^ e) =
          μ.prod fun v e => (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ e :=
        Finsupp.prod_congr fun v hv => by simp [hall v hv]
      rw [hprod, ← MvPolynomial.monomial_eq]
    · push Not at hall
      obtain ⟨v₀, hv₀, hv₀n⟩ := hall
      have hne : μ ≠ subsetMono (S.1 ∪ T.1) := by
        intro heq
        have hpos : μ v₀ ≠ 0 := Finsupp.mem_support_iff.mp hv₀
        rw [heq] at hpos
        have hvU : v₀ ∈ S.1 ∪ T.1 := by
          by_contra hn
          apply hpos
          unfold subsetMono
          rw [Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun w hw => ?_
          rw [Finsupp.single_apply]
          have hne_w : w ≠ v₀ := fun h => hn (h ▸ hw)
          simp only [hne_w, ↓reduceIte]
        exact hv₀n (hsub hvU)
      have hzero : (μ.prod fun v e =>
          (if v ∈ Y ∪ Z then (MvPolynomial.X v : MvPolynomial (Fin n) F) else 0) ^ e) = 0 := by
        unfold Finsupp.prod
        refine Finset.prod_eq_zero hv₀ ?_
        simp only [hv₀n, ↓reduceIte]
        exact zero_pow (Finsupp.mem_support_iff.mp hv₀)
      rw [hzero, mul_zero, MvPolynomial.coeff_monomial]
      simp only [hne, ↓reduceIte]
      rfl
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum, MvPolynomial.coeff_sum]
  conv_rhs => rw [MvPolynomial.as_sum P, MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun μ _ => hkill_mon μ (P.coeff μ)

/-- Corollary: `relrk Y Z (killOutside (Y ∪ Z) P) = relrk Y Z P`. -/
theorem relrk_killOutside_eq {F : Type} [Field F] {n : Nat}
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F) :
    relrk Y Z (killOutside (Y ∪ Z) P) = relrk Y Z P := by
  unfold relrk
  rw [partMatrix_killOutside_eq]

/-- Elementary exponential conversion `1 / √(2^r) ≤ exp(-x)` whenever `4 * x ≤ r`. -/
theorem cels_inv_sqrt_two_pow_le_exp {r : Nat} {x : ℝ} (hr : 4 * x ≤ (r : ℝ)) :
    1 / Real.sqrt ((2 : ℝ) ^ r) ≤ Real.exp (-x) := by
  have hsq : (1 / Real.sqrt ((2 : ℝ) ^ r)) ^ 2 ≤ (Real.exp (-x)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), one_div, inv_two_pow_eq_exp,
      ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hlog2 := real_log_two_ge_half
    push_cast
    nlinarith
  nlinarith [div_nonneg zero_le_one (Real.sqrt_nonneg ((2 : ℝ) ^ r)), Real.exp_pos (-x)]

/-- Core eighth-root bounds for `D = ⌊M^{1/8}⌋`. -/
theorem cels_D_core (P : CELSParams) {M : Nat} {ε : ℝ}
    (hM : P.m ≤ 10 * M) (hε0 : 0 < ε) (hεM : 1 ≤ ε ^ 4 * (M : ℝ)) :
    let D := Nat.sqrt (Nat.sqrt (Nat.sqrt M))
    D ^ 8 ≤ M ∧ M < (D + 1) ^ 8 ∧ 500 * P.k ^ 2 ≤ D ∧
    1 / (10 * (D : ℝ) ^ 2) ≤ ε / 2 ∧
    ((D ^ 5 : Nat) : ℝ) ≤ 30 * (M : ℝ) / (P.k : ℝ) := by
  intro D
  set s₁ := Nat.sqrt M
  set s₂ := Nat.sqrt s₁
  have hs₁_le : s₁ ^ 2 ≤ M := by simpa [sq] using Nat.sqrt_le M
  have hs₂_le : s₂ ^ 2 ≤ s₁ := by simpa [sq] using Nat.sqrt_le s₁
  have hD_le : D ^ 2 ≤ s₂ := by simpa [sq] using Nat.sqrt_le s₂
  have hD8 : D ^ 8 ≤ M := by
    calc D ^ 8 = ((D ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ (s₂ ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hD_le 2) 2
      _ ≤ s₁ ^ 2 := Nat.pow_le_pow_left hs₂_le 2
      _ ≤ M := hs₁_le
  have hs₁_lt : M < (s₁ + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt M
  have hs₂_lt : s₁ < (s₂ + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt s₁
  have hD_lt : s₂ < (D + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt s₂
  have hM_lt : M < (D + 1) ^ 8 := by
    have h2 : s₁ + 1 ≤ ((D + 1) ^ 2) ^ 2 := Nat.le_trans hs₂_lt (Nat.pow_le_pow_left hD_lt 2)
    have h3 : M < (((D + 1) ^ 2) ^ 2) ^ 2 :=
      Nat.lt_of_lt_of_le hs₁_lt (Nat.pow_le_pow_left h2 2)
    simpa [show (((D + 1) ^ 2) ^ 2) ^ 2 = (D + 1) ^ 8 by ring] using h3
  have hk_ge := P.hk_ge
  have hD_ge : 500 * P.k ^ 2 ≤ D := by
    have hpow : (500 * P.k ^ 2) ^ 8 ≤ M := by
      have h10 : 10 * 500 ^ 8 ≤ P.k ^ 4 := by
        have hk4 : (10 ^ 6) ^ 4 ≤ P.k ^ 4 := Nat.pow_le_pow_left hk_ge 4
        omega
      have hmul : 10 * (500 * P.k ^ 2) ^ 8 ≤ P.k ^ 20 := by
        calc 10 * (500 * P.k ^ 2) ^ 8
            = (10 * 500 ^ 8) * P.k ^ 16 := by ring
          _ ≤ P.k ^ 4 * P.k ^ 16 := Nat.mul_le_mul_right _ h10
          _ = P.k ^ 20 := by ring
      have := le_trans hmul (le_trans P.hm_ge hM)
      omega
    by_contra hlt; push Not at hlt
    have := le_trans (Nat.pow_le_pow_left (show D + 1 ≤ 500 * P.k ^ 2 from hlt) 8) hpow
    omega
  have hD_pos_nat : 0 < D := by
    have : 1 ≤ P.k ^ 2 := one_le_pow₀ (by omega); omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos_nat
  have hε_lb : 1 / (10 * (D : ℝ) ^ 2) ≤ ε / 2 := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
    have hM_le_256 : (M : ℝ) ≤ 256 * (D : ℝ) ^ 8 := by
      have hlt_r : (M : ℝ) ≤ ((D + 1 : Nat) : ℝ) ^ 8 := by exact_mod_cast le_of_lt hM_lt
      have h2D : ((D + 1 : Nat) : ℝ) ≤ 2 * (D : ℝ) := by push_cast; linarith
      calc (M : ℝ) ≤ ((D + 1 : Nat) : ℝ) ^ 8 := hlt_r
        _ ≤ (2 * (D : ℝ)) ^ 8 := pow_le_pow_left₀ (by positivity) h2D 8
        _ = 256 * (D : ℝ) ^ 8 := by ring
    have h4 : (1 / (5 * (D : ℝ) ^ 2)) ^ 4 ≤ ε ^ 4 := by
      have h1 : (1 / (5 * (D : ℝ) ^ 2)) ^ 4 * (M : ℝ) ≤ 1 := by
        calc (1 / (5 * (D : ℝ) ^ 2)) ^ 4 * (M : ℝ)
            ≤ (1 / (5 * (D : ℝ) ^ 2)) ^ 4 * (256 * (D : ℝ) ^ 8) :=
              mul_le_mul_of_nonneg_left hM_le_256 (by positivity)
          _ = 256 / 625 := by field_simp [ne_of_gt hD_pos]; ring
          _ ≤ 1 := by norm_num
      have hM_pos : (0 : ℝ) < (M : ℝ) := by
        have hMp : 0 < M := lt_of_lt_of_le (pow_pos hD_pos_nat 8) hD8
        exact_mod_cast hMp
      nlinarith
    have hle5 : 1 / (5 * (D : ℝ) ^ 2) ≤ ε := by
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (le_of_lt hε0) (by norm_num : 4 ≠ 0)
      linarith
    linarith [show 1 / (10 * (D : ℝ) ^ 2) = (1 / (5 * (D : ℝ) ^ 2)) / 2 by ring]
  have hD5_le : ((D ^ 5 : Nat) : ℝ) ≤ 30 * (M : ℝ) / (P.k : ℝ) := by
    have hk_pos : (0 : ℝ) < (P.k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hk_pos]
    have hnat : D ^ 5 * P.k ≤ 30 * M := by
      have hk_le_D3 : P.k ≤ D ^ 3 := by
        have h1 : P.k ≤ D := by
          have : P.k ≤ P.k ^ 2 := Nat.le_self_pow (by omega) P.k; omega
        exact le_trans h1 (Nat.le_self_pow (by omega) D)
      calc D ^ 5 * P.k ≤ D ^ 5 * D ^ 3 := Nat.mul_le_mul_left _ hk_le_D3
        _ = D ^ 8 := by ring
        _ ≤ M := hD8
        _ ≤ 30 * M := by omega
    exact_mod_cast hnat
  exact ⟨hD8, hM_lt, hD_ge, hε_lb, hD5_le⟩

/-- Explicit arithmetic bundle for the Case 1 eighth-root scale `D = ⌊M^{1/8}⌋` and target odd
count `r = ⌈4 P.q⌉ + 1`. -/
private theorem cels_D_props (P : CELSParams) {M : Nat} {ε : ℝ}
    (hM : P.m ≤ 10 * M) (hε0 : 0 < ε) (hεM : 1 ≤ ε ^ 4 * (M : ℝ)) :
    let D := Nat.sqrt (Nat.sqrt (Nat.sqrt M))
    let r := Nat.ceil (4 * P.q) + 1
    D ^ 8 ≤ M ∧ M < (D + 1) ^ 8 ∧ 500 * P.k ^ 2 ≤ D ∧
    1 / (10 * (D : ℝ) ^ 2) ≤ ε / 2 ∧
    ((D ^ 5 : Nat) : ℝ) ≤ 30 * (M : ℝ) / (P.k : ℝ) ∧
    1 / Real.sqrt ((2 : ℝ) ^ r) < Real.exp (-P.q) ∧
    (r : ℝ) ≤ ((P.k / 500 : Nat) : ℝ) * (1 / 16 : ℝ) / 5 ∧
    (r : ℝ) ≤ ((D ^ 3 / 200 : Nat) : ℝ) * ((ε / 2) / (32 * (P.k : ℝ))) / 5 ∧
    ((P.k / 500 + D ^ 3 / 200 : Nat) : ℝ) * Real.exp (-((D : ℝ) ^ 5) / 2) ≤ Real.exp (-P.q) / 3 ∧
    Real.exp (-(2 / 5 : ℝ) * ((P.k / 500 : Nat) : ℝ) * (1 / 16 : ℝ)) ≤ Real.exp (-P.q) / 3 ∧
    Real.exp (-(2 / 5 : ℝ) * ((D ^ 3 / 200 : Nat) : ℝ) * ((ε / 2) / (32 * (P.k : ℝ)))) ≤
      Real.exp (-P.q) / 3 := by
  intro D r
  obtain ⟨hD8, hM_lt, hD_ge, hε_lb, hD5_le⟩ := cels_D_core P hM hε0 hεM
  have hk_ge := P.hk_ge
  have hD_big : 500 * 10 ^ 12 ≤ D := by
    have : (10 ^ 6) ^ 2 ≤ P.k ^ 2 := Nat.pow_le_pow_left hk_ge 2; omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_exp : 1 / Real.sqrt ((2 : ℝ) ^ r) < Real.exp (-P.q) := by
    have hsq : (1 / Real.sqrt ((2 : ℝ) ^ r)) ^ 2 < (Real.exp (-P.q)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity), one_div, inv_two_pow_eq_exp,
        ← Real.exp_nat_mul]
      apply Real.exp_lt_exp.mpr
      have hlog2 := real_log_two_ge_half
      have hr_gt : 4 * P.q < (r : ℝ) := by
        have := Nat.le_ceil (4 * P.q)
        simp only [r, Nat.cast_add, Nat.cast_one]; linarith
      push_cast; nlinarith
    nlinarith [div_nonneg zero_le_one (Real.sqrt_nonneg ((2 : ℝ) ^ r)), Real.exp_pos (-P.q)]
  have hr_le6q : (r : ℝ) ≤ 6 * P.q := by
    have hlt : ((Nat.ceil (4 * P.q) : Nat) : ℝ) < 4 * P.q + 1 := Nat.ceil_lt_add_one (by linarith [P.hq_ge])
    simp only [r, Nat.cast_add, Nat.cast_one]; linarith [P.hq_ge]
  have h240480q : 240480 * P.q ≤ (P.k : ℝ) := by
    have hpow10 : (240480 * P.q) ^ 10 ≤ (P.k : ℝ) ^ 10 := by
      have h9 : (240480 : ℝ) ^ 10 ≤ (P.k : ℝ) ^ 9 := by
        have hk9 : ((10 ^ 6 : ℝ)) ^ 9 ≤ (P.k : ℝ) ^ 9 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk_ge) 9
        have hnum : (240480 : ℝ) ^ 10 ≤ ((10 ^ 6 : ℝ)) ^ 9 := by norm_num
        linarith
      calc (240480 * P.q) ^ 10
          = (240480 : ℝ) ^ 10 * P.q ^ 10 := by ring
        _ ≤ (P.k : ℝ) ^ 9 * (P.k : ℝ) := mul_le_mul h9 P.hq_le (by positivity) (by positivity)
        _ = (P.k : ℝ) ^ 10 := by ring
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 10 ≠ 0)
    linarith
  have hk500_ge : (P.k : ℝ) / 501 ≤ ((P.k / 500 : Nat) : ℝ) := by
    have hreal : (P.k : ℝ) ≤ 501 * ((P.k / 500 : Nat) : ℝ) := by exact_mod_cast (show P.k ≤ 501 * (P.k / 500) by omega)
    linarith
  have hr_t1 : (r : ℝ) ≤ ((P.k / 500 : Nat) : ℝ) * (1 / 16 : ℝ) / 5 := by linarith
  have hD3_ge : ((D : ℝ) ^ 3) / 201 ≤ ((D ^ 3 / 200 : Nat) : ℝ) := by
    have hnat : D ^ 3 ≤ 201 * (D ^ 3 / 200) := by
      have h3 : 40000 ≤ D ^ 3 := le_trans (by omega) (Nat.le_self_pow (by omega) D)
      omega
    have hreal : ((D : ℝ) ^ 3) ≤ 201 * ((D ^ 3 / 200 : Nat) : ℝ) := by exact_mod_cast hnat
    linarith
  have ht2_rate : (P.k : ℝ) / 40080 ≤ ((D ^ 3 / 200 : Nat) : ℝ) * ((ε / 2) / (32 * (P.k : ℝ))) / 5 := by
    have hk_pos : (0 : ℝ) < (P.k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD_ge_r : 500 * (P.k : ℝ) ^ 2 ≤ (D : ℝ) := by exact_mod_cast hD_ge
    have hdiv : (1 / (10 * (D : ℝ) ^ 2)) / (32 * (P.k : ℝ)) ≤ (ε / 2) / (32 * (P.k : ℝ)) :=
      div_le_div_of_nonneg_right hε_lb (by positivity)
    have hstep1 := mul_le_mul hD3_ge hdiv (by positivity) (by positivity)
    have hsimp : ((D : ℝ) ^ 3 / 201) * ((1 / (10 * (D : ℝ) ^ 2)) / (32 * (P.k : ℝ))) / 5 =
        (D : ℝ) / (321600 * (P.k : ℝ)) := by
      field_simp [ne_of_gt hD_pos, ne_of_gt hk_pos]; ring
    have h2 : (P.k : ℝ) / 40080 ≤ (D : ℝ) / (321600 * (P.k : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have hr_t2 : (r : ℝ) ≤ ((D ^ 3 / 200 : Nat) : ℝ) * ((ε / 2) / (32 * (P.k : ℝ))) / 5 := by linarith
  have hlog3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have herr_le : ((P.k / 500 + D ^ 3 / 200 : Nat) : ℝ) * Real.exp (-((D : ℝ) ^ 5) / 2) ≤
      Real.exp (-P.q) / 3 := by
    have hsum_le : 3 * ((P.k / 500 + D ^ 3 / 200 : Nat) : ℝ) ≤ Real.exp ((D : ℝ) ^ 5 / 4) := by
      have hnat : 3 * (P.k / 500 + D ^ 3 / 200) * 4 ≤ D ^ 5 := by
        have hkD : P.k ≤ D := by
          have : P.k ≤ P.k ^ 2 := Nat.le_self_pow (by omega) P.k; omega
        have h1 : P.k / 500 ≤ D := by omega
        have h2 : D ^ 3 / 200 ≤ D ^ 3 := Nat.div_le_self _ _
        have h3 : D ≤ D ^ 3 := Nat.le_self_pow (by omega) D
        have h4 : 24 * D ^ 3 ≤ D ^ 5 := by
          calc 24 * D ^ 3 ≤ D ^ 2 * D ^ 3 := Nat.mul_le_mul_right _ (by nlinarith)
            _ = D ^ 5 := by ring
        omega
      have hreal : ((3 * (P.k / 500 + D ^ 3 / 200) * 4 : Nat) : ℝ) ≤ ((D ^ 5 : Nat) : ℝ) :=
        Nat.cast_le.mpr hnat
      have hreal2 : 3 * ((P.k / 500 + D ^ 3 / 200 : Nat) : ℝ) ≤ (D : ℝ) ^ 5 / 4 := by
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hreal; linarith
      linarith [Real.add_one_le_exp ((D : ℝ) ^ 5 / 4)]
    have hq_le_D5 : P.q ≤ (D : ℝ) ^ 5 / 4 := by
      have hq_le_k := P.hq_le_k
      have hkD : (P.k : ℝ) ≤ (D : ℝ) := by
        have : P.k ≤ P.k ^ 2 := Nat.le_self_pow (by omega) P.k
        exact_mod_cast (show P.k ≤ D by omega)
      have hD4 : 4 * (D : ℝ) ≤ (D : ℝ) ^ 5 := by
        have : (4 : ℝ) ≤ (D : ℝ) ^ 4 := by
          exact_mod_cast le_trans (show 4 ≤ D by omega) (Nat.le_self_pow (by omega) D)
        nlinarith
      linarith
    have h3mul : 3 * (((P.k / 500 + D ^ 3 / 200 : Nat) : ℝ) * Real.exp (-((D : ℝ) ^ 5) / 2)) ≤
        Real.exp (-P.q) := by
      calc 3 * (((P.k / 500 + D ^ 3 / 200 : Nat) : ℝ) * Real.exp (-((D : ℝ) ^ 5) / 2))
          = (3 * ((P.k / 500 + D ^ 3 / 200 : Nat) : ℝ)) * Real.exp (-((D : ℝ) ^ 5) / 2) := by ring
        _ ≤ Real.exp ((D : ℝ) ^ 5 / 4) * Real.exp (-((D : ℝ) ^ 5) / 2) :=
            mul_le_mul_of_nonneg_right hsum_le (Real.exp_nonneg _)
        _ = Real.exp (-((D : ℝ) ^ 5) / 4) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-P.q) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hbt1_le : Real.exp (-(2 / 5 : ℝ) * ((P.k / 500 : Nat) : ℝ) * (1 / 16 : ℝ)) ≤
      Real.exp (-P.q) / 3 := by
    have h3 : 3 * Real.exp (-(2 / 5 : ℝ) * ((P.k / 500 : Nat) : ℝ) * (1 / 16 : ℝ)) ≤
        Real.exp (-P.q) := by
      calc 3 * Real.exp (-(2 / 5 : ℝ) * ((P.k / 500 : Nat) : ℝ) * (1 / 16 : ℝ))
          ≤ Real.exp 2 * Real.exp (-(2 / 5 : ℝ) * ((P.k / 500 : Nat) : ℝ) * (1 / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_right hlog3 (Real.exp_nonneg _)
        _ = Real.exp (2 - (2 / 5 : ℝ) * ((P.k / 500 : Nat) : ℝ) * (1 / 16 : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-P.q) := Real.exp_le_exp.mpr (by linarith [P.hq_ge])
    linarith
  have hbt2_le : Real.exp (-(2 / 5 : ℝ) * ((D ^ 3 / 200 : Nat) : ℝ) * ((ε / 2) / (32 * (P.k : ℝ)))) ≤
      Real.exp (-P.q) / 3 := by
    have h3 : 3 * Real.exp (-(2 / 5 : ℝ) * ((D ^ 3 / 200 : Nat) : ℝ) * ((ε / 2) / (32 * (P.k : ℝ)))) ≤
        Real.exp (-P.q) := by
      calc 3 * Real.exp (-(2 / 5 : ℝ) * ((D ^ 3 / 200 : Nat) : ℝ) * ((ε / 2) / (32 * (P.k : ℝ))))
          ≤ Real.exp 2 * Real.exp (-(2 / 5 : ℝ) * ((D ^ 3 / 200 : Nat) : ℝ) * ((ε / 2) / (32 * (P.k : ℝ)))) :=
            mul_le_mul_of_nonneg_right hlog3 (Real.exp_nonneg _)
        _ = Real.exp (2 - (2 / 5 : ℝ) * ((D ^ 3 / 200 : Nat) : ℝ) * ((ε / 2) / (32 * (P.k : ℝ)))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-P.q) := Real.exp_le_exp.mpr (by linarith [P.hq_ge])
    linarith
  exact ⟨hD8, hM_lt, hD_ge, hε_lb, hD5_le, hr_exp, hr_t1, hr_t2, herr_le, hbt1_le, hbt2_le⟩

/-- Indicator for whether a single-segment sample took the `E_3` path-edge branch. -/
def segIsE3 {m d : Nat} : SegSample m d → Bool
  | .inr (.inr _) => true
  | _ => false

/-- Probability that a single segment takes branch `E_3` equals `1 / 3`. -/
theorem segProbSpace_isE3 {m : Nat} (hm : 1 ≤ m) (d : Nat) :
    (segProbSpace hm d).probOfEvent (fun s => segIsE3 s = true) = 1 / 3 := by
  unfold FinProbSpace.probOfEvent segProbSpace
  dsimp only
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ ω : CELSRestrSample m d, (if segIsE3 (.inl ω : SegSample m d) = true then
      segSampleProb m d (.inl ω) else 0) = 0 := by simp [segIsE3]
  have h2 : ∑ ω : CELSRestrSample m d, (if segIsE3 (.inr (.inl ω) : SegSample m d) = true then
      segSampleProb m d (.inr (.inl ω)) else 0) = 0 := by simp [segIsE3]
  have h3 : ∑ p : Fin (celsNumVars m d) × Fin (celsNumVars m d),
      (if segIsE3 (.inr (.inr p) : SegSample m d) = true then
        segSampleProb m d (.inr (.inr p)) else 0) = 1 / 3 := by
    simp only [segIsE3, ↓reduceIte, segSampleProb, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    have hpos : (celsNumVars m d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (celsNumVars_pos hm d))
    field_simp [hpos]; push_cast; ring
  rw [h1, h2, h3]; ring

/-- Overwrite the `J`-indexed coordinates of `ω_out` with `E_3` path-edge pairs `u`. -/
noncomputable def patchE3 {m d M : Nat} {J : Finset (Fin M)}
    (eJ : Fin J.card ≃ {j : Fin M // j ∈ J})
    (ω_out : Fin M → SegSample m d)
    (u : Fin J.card → Fin (celsNumVars m d) × Fin (celsNumVars m d)) :
    Fin M → SegSample m d :=
  fun j => if hj : j ∈ J then .inr (.inr (u (eJ.symm ⟨j, hj⟩))) else ω_out j

/-- Zero-division conditioning on the exact subset `J ⊆ J_good` of `E_3` segments (with `M ≤ 8 |J|`)
and all outside coordinates `ω_out`: reduces any `multiSegProbSpace` event to a uniform product
over `Fin J.card → Fin H × Fin H`. -/
private theorem multiSeg_cond_e3 {m d M : Nat} (hm : 1 ≤ m)
    (J_good : Finset (Fin M)) (Ev : (Fin M → SegSample m d) → Prop) [DecidablePred Ev]
    {B : ℝ} (hB : 0 ≤ B)
    (hcond : ∀ (J : Finset (Fin M)), J ⊆ J_good → M ≤ 8 * J.card →
      ∀ (ω_out : Fin M → SegSample m d),
        (∀ j ∈ J_good \ J, segIsE3 (ω_out j) = false) →
        let eJ : Fin J.card ≃ {j : Fin M // j ∈ J} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
        let H := celsNumVars m d
        let hH0 : 0 < H := celsNumVars_pos hm d
        let unifH : FinProbSpace (Fin J.card → Fin H × Fin H) :=
          FinProbSpace.pi fun _ =>
            finsetUniform ((Finset.univ : Finset (Fin H)) ×ˢ (Finset.univ : Finset (Fin H)))
              ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hH0⟩⟩).product
                (Finset.univ_nonempty_iff.mpr ⟨⟨0, hH0⟩⟩))
        unifH.probOfEvent (fun u => Ev (patchE3 eJ ω_out u)) ≤ B) :
    (multiSegProbSpace hm d M).probOfEvent
        (fun ω => M ≤ 8 * (J_good.filter fun j => segIsE3 (ω j) = true).card ∧ Ev ω) ≤ B := by
  classical
  let H := celsNumVars m d
  have hH0 : 0 < H := celsNumVars_pos hm d
  let Jof : (Fin M → SegSample m d) → Finset (Fin M) :=
    fun ω => J_good.filter fun j => segIsE3 (ω j) = true
  let GoodJs : Finset (Finset (Fin M)) := J_good.powerset.filter fun J => M ≤ 8 * J.card
  have hpart : (multiSegProbSpace hm d M).probOfEvent
      (fun ω => M ≤ 8 * (Jof ω).card ∧ Ev ω) =
      ∑ J ∈ GoodJs, (multiSegProbSpace hm d M).probOfEvent (fun ω => Jof ω = J ∧ Ev ω) := by
    unfold FinProbSpace.probOfEvent
    have hbi : (Finset.univ.filter fun ω => M ≤ 8 * (Jof ω).card ∧ Ev ω) =
        GoodJs.biUnion (fun J => Finset.univ.filter fun ω => Jof ω = J ∧ Ev ω) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, GoodJs,
        Finset.mem_powerset]
      constructor
      · intro ⟨h8, hEv⟩
        exact ⟨Jof ω, ⟨Finset.filter_subset _ _, h8⟩, rfl, hEv⟩
      · rintro ⟨J, ⟨_, h8⟩, rfl, hEv⟩
        exact ⟨h8, hEv⟩
    rw [hbi, Finset.sum_biUnion]
    intro J₁ _ J₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ω h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hslice : ∀ J ∈ GoodJs,
      (multiSegProbSpace hm d M).probOfEvent (fun ω => Jof ω = J ∧ Ev ω) ≤
      B * (multiSegProbSpace hm d M).probOfEvent (fun ω => Jof ω = J) := by
    intro J hJ
    obtain ⟨hJpow, hM8⟩ := Finset.mem_filter.mp hJ
    have hJsub : J ⊆ J_good := Finset.mem_powerset.mp hJpow
    let eJ : Fin J.card ≃ {j : Fin M // j ∈ J} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    let unifH : FinProbSpace (Fin J.card → Fin H × Fin H) :=
      FinProbSpace.pi fun _ =>
        finsetUniform ((Finset.univ : Finset (Fin H)) ×ˢ (Finset.univ : Finset (Fin H)))
          ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hH0⟩⟩).product
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hH0⟩⟩))
    let OutTy := ∀ j : {j : Fin M // j ∉ J}, SegSample m d
    let extOut : OutTy → (Fin M → SegSample m d) := fun o j =>
      if hj : j ∈ J then .inr (.inr (⟨0, hH0⟩, ⟨0, hH0⟩)) else o ⟨j, hj⟩
    let GoodOut : Finset OutTy := Finset.univ.filter fun o =>
      ∀ j : Fin M, (hj : j ∈ J_good \ J) → segIsE3 (o ⟨j, (Finset.mem_sdiff.mp hj).2⟩) = false
    let mkω : OutTy × (Fin J.card → Fin H × Fin H) → (Fin M → SegSample m d) :=
      fun p => patchE3 eJ (extOut p.1) p.2
    have hmk_inj : ∀ p₁ p₂ : OutTy × (Fin J.card → Fin H × Fin H), mkω p₁ = mkω p₂ → p₁ = p₂ := by
      intro ⟨o₁, u₁⟩ ⟨o₂, u₂⟩ heq
      apply Prod.ext
      · funext ⟨j, hj⟩
        have hval := congrFun heq j
        simp only [mkω, patchE3, extOut, hj, ↓reduceDIte] at hval
        exact hval
      · funext k
        have hval := congrFun heq (eJ k).1
        simp only [mkω, patchE3, (eJ k).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at hval
        exact Sum.inr.inj (Sum.inr.inj hval)
    have hprob_mk : ∀ o u,
        (multiSegProbSpace hm d M).prob (mkω (o, u)) =
          (∏ j : {j : Fin M // j ∉ J}, segSampleProb m d (o j)) *
          ((1 / 3 : ℝ) ^ J.card * unifH.prob u) := by
      intro o u
      change (∏ j : Fin M, segSampleProb m d (mkω (o, u) j)) = _
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin M => j ∈ J)]
      have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin M => j ∈ J), segSampleProb m d (mkω (o, u) j) =
          (1 / 3 : ℝ) ^ J.card * unifH.prob u := by
        have hfilt : Finset.univ.filter (fun j : Fin M => j ∈ J) = J := by ext j; simp
        rw [hfilt, ← Finset.prod_coe_sort J, ← eJ.prod_comp]
        have hpow : (1 / 3 : ℝ) ^ J.card = ∏ _k : Fin J.card, (1 / 3 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        change (∏ k : Fin J.card, segSampleProb m d (mkω (o, u) (eJ k).1)) =
          (1 / 3 : ℝ) ^ J.card * ∏ k : Fin J.card, _
        rw [hpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hval : mkω (o, u) (eJ k).1 = .inr (.inr (u k)) := by
          simp only [mkω, patchE3, (eJ k).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        rw [hval]
        simp only [segSampleProb, finsetUniform_prob, Finset.mem_product, Finset.mem_univ,
          and_self, ↓reduceIte, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Nat.cast_mul]
        ring
      have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin M => j ∉ J), segSampleProb m d (mkω (o, u) j) =
          ∏ j : {j : Fin M // j ∉ J}, segSampleProb m d (o j) := by
        rw [Finset.prod_subtype (Finset.univ.filter (fun j : Fin M => j ∉ J))
          (p := fun j : Fin M => j ∉ J) (fun j => by simp)]
        refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => ?_
        simp only [mkω, patchE3, extOut, hj, ↓reduceDIte]
      rw [h1, h2]; ring
    have himg_J : (Finset.univ.filter fun ω => Jof ω = J) =
        (GoodOut ×ˢ (Finset.univ : Finset (Fin J.card → Fin H × Fin H))).image mkω := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product,
        GoodOut]
      constructor
      · intro hJeq
        have hmem_e3 : ∀ j ∈ J, segIsE3 (ω j) = true := fun j hj => by
          rw [← hJeq] at hj; exact (Finset.mem_filter.mp hj).2
        have hget : ∀ j ∈ J, ∃ p : Fin H × Fin H, ω j = .inr (.inr p) := fun j hj => by
          have h := hmem_e3 j hj
          cases hωj : ω j with
          | inl _ => rw [hωj] at h; simp [segIsE3] at h
          | inr r =>
              cases r with
              | inl _ => rw [hωj] at h; simp [segIsE3] at h
              | inr p => exact ⟨p, rfl⟩
        let u : Fin J.card → Fin H × Fin H := fun k => Classical.choose (hget (eJ k).1 (eJ k).2)
        let o : OutTy := fun j => ω j.1
        refine ⟨(o, u), ?_, ?_⟩
        · refine ⟨fun j hj => ?_, trivial⟩
          have hjg := (Finset.mem_sdiff.mp hj).1
          have hjn := (Finset.mem_sdiff.mp hj).2
          by_contra hne
          have ht : segIsE3 (ω j) = true := by cases h : segIsE3 (ω j) <;> simp_all [o]
          exact hjn (hJeq ▸ Finset.mem_filter.mpr ⟨hjg, ht⟩)
        · funext j
          by_cases hj : j ∈ J
          · simp only [mkω, patchE3, hj, ↓reduceDIte, u]
            have hspec := Classical.choose_spec (hget (eJ (eJ.symm ⟨j, hj⟩)).1 (eJ (eJ.symm ⟨j, hj⟩)).2)
            simpa only [Equiv.apply_symm_apply] using hspec.symm
          · simp only [mkω, patchE3, extOut, hj, ↓reduceDIte, o]
      · rintro ⟨⟨o, u⟩, ho, rfl⟩
        ext j
        simp only [Jof, Finset.mem_filter]
        constructor
        · intro ⟨hjg, he3⟩
          by_contra hjn
          have hfalse := ho.1 j (Finset.mem_sdiff.mpr ⟨hjg, hjn⟩)
          simp only [mkω, patchE3, extOut, hjn, ↓reduceDIte] at he3
          rw [hfalse] at he3; cases he3
        · intro hj
          refine ⟨hJsub hj, ?_⟩
          simp only [mkω, patchE3, hj, ↓reduceDIte, segIsE3]
    have himg_Ev : (Finset.univ.filter fun ω => Jof ω = J ∧ Ev ω) =
        ((GoodOut ×ˢ (Finset.univ : Finset (Fin J.card → Fin H × Fin H))).filter
          fun p => Ev (mkω p)).image mkω := by
      ext ω
      rw [Finset.mem_filter]
      constructor
      · intro ⟨_, hJeq, hEv⟩
        have hmem : ω ∈ (GoodOut ×ˢ Finset.univ).image mkω := by
          rw [← himg_J]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJeq⟩
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hEv⟩, rfl⟩
      · intro hmem
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨hpG, hEv⟩ := Finset.mem_filter.mp hp
        have hJeq : Jof (mkω p) = J := by
          have hmemJ : mkω p ∈ (GoodOut ×ˢ (Finset.univ : Finset (Fin J.card → Fin H × Fin H))).image mkω :=
            Finset.mem_image.mpr ⟨p, hpG, rfl⟩
          rw [← himg_J] at hmemJ
          exact (Finset.mem_filter.mp hmemJ).2
        exact ⟨Finset.mem_univ _, hJeq, hEv⟩
    unfold FinProbSpace.probOfEvent
    rw [himg_Ev, himg_J,
      Finset.sum_image (fun p₁ _ p₂ _ h => hmk_inj p₁ p₂ h),
      Finset.sum_image (fun p₁ _ p₂ _ h => hmk_inj p₁ p₂ h),
      Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun o ho => ?_
    have ho_spec : ∀ j ∈ J_good \ J, segIsE3 (extOut o j) = false := by
      intro j hj
      have hjn := (Finset.mem_sdiff.mp hj).2
      simp only [extOut, hjn, ↓reduceDIte]
      exact (Finset.mem_filter.mp ho).2 j hj
    have hc := hcond J hJsub hM8 (extOut o) ho_spec
    have hW_nn : 0 ≤ (∏ j : {j : Fin M // j ∉ J}, segSampleProb m d (o j)) * (1 / 3 : ℝ) ^ J.card :=
      mul_nonneg (Finset.prod_nonneg fun j _ => segSampleProb_nonneg m d _) (by positivity)
    have hL : ∑ u : Fin J.card → Fin H × Fin H,
        (if Ev (mkω (o, u)) then (multiSegProbSpace hm d M).prob (mkω (o, u)) else 0) =
        ((∏ j : {j : Fin M // j ∉ J}, segSampleProb m d (o j)) * (1 / 3 : ℝ) ^ J.card) *
          unifH.probOfEvent (fun u => Ev (patchE3 eJ (extOut o) u)) := by
      unfold FinProbSpace.probOfEvent
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hprob_mk o u]
      by_cases hEv : Ev (patchE3 eJ (extOut o) u)
      · simp only [mkω, hEv, ↓reduceIte]; ring
      · simp only [mkω, hEv, ↓reduceIte, mul_zero]
    have hR : ∑ u : Fin J.card → Fin H × Fin H, (multiSegProbSpace hm d M).prob (mkω (o, u)) =
        (∏ j : {j : Fin M // j ∉ J}, segSampleProb m d (o j)) * (1 / 3 : ℝ) ^ J.card := by
      have h1 : ∀ u, (multiSegProbSpace hm d M).prob (mkω (o, u)) =
          ((∏ j : {j : Fin M // j ∉ J}, segSampleProb m d (o j)) * (1 / 3 : ℝ) ^ J.card) *
          unifH.prob u := fun u => by rw [hprob_mk o u]; ring
      simp_rw [h1, ← Finset.mul_sum, unifH.sum_one, mul_one]
    rw [hL, hR]
    calc _ ≤ ((∏ j : {j : Fin M // j ∉ J}, segSampleProb m d (o j)) * (1 / 3 : ℝ) ^ J.card) * B :=
          mul_le_mul_of_nonneg_left hc hW_nn
      _ = B * ((∏ j : {j : Fin M // j ∉ J}, segSampleProb m d (o j)) * (1 / 3 : ℝ) ^ J.card) := by ring
  rw [hpart]
  calc ∑ J ∈ GoodJs, (multiSegProbSpace hm d M).probOfEvent (fun ω => Jof ω = J ∧ Ev ω)
      ≤ ∑ J ∈ GoodJs, B * (multiSegProbSpace hm d M).probOfEvent (fun ω => Jof ω = J) :=
        Finset.sum_le_sum hslice
    _ = B * ∑ J ∈ GoodJs, (multiSegProbSpace hm d M).probOfEvent (fun ω => Jof ω = J) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ B * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        have hdisj_sum : ∑ J ∈ GoodJs, (multiSegProbSpace hm d M).probOfEvent (fun ω => Jof ω = J) =
            (multiSegProbSpace hm d M).probOfEvent (fun ω => Jof ω ∈ GoodJs) := by
          unfold FinProbSpace.probOfEvent
          have hbi : (Finset.univ.filter fun ω => Jof ω ∈ GoodJs) =
              GoodJs.biUnion (fun J => Finset.univ.filter fun ω => Jof ω = J) := by
            ext ω; simp
          rw [hbi, Finset.sum_biUnion]
          intro J₁ _ J₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro ω h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hdisj_sum]
        exact (multiSegProbSpace hm d M).probOfEvent_le_one _
    _ = B := mul_one B

/-- **Case 0 of `CELS '18` Theorem 16 (Missing Variables):**
if at least `M / 20` segments have at least `(ε / 2) · |X_j|` active variables outside `t.vars`,
then with probability `≥ 1 - exp(-P.q)` the restriction leaves at least `⌈4 P.q⌉` live variables
outside `t.vars`, forcing `relrk(t | ρ) ≤ exp(-P.q)`. -/
theorem cels_thm16_case0 {n d M : Nat} {F : Type} [Field F]
    (P : CELSParams) {ε : ℝ} (hM : P.m ≤ 10 * M) (hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    (hεM : 1 ≤ ε ^ 4 * (M : ℝ))
    (G : SegFamily P.m (d + 1) M n)
    (t : RawProdML F n (d + 1)) (ht : RawProdML.IsValid t)
    (hcase0 : (M : ℝ) / 20 ≤ ((Finset.univ.filter fun j : Fin M =>
      (ε / 2) * ((2 * celsNumVars P.m (d + 1) : Nat) : ℝ) ≤
        ((G.activeSet j \ RawProdML.vars t).card : ℝ)).card : ℝ)) :
    (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
      (fun ω => Real.exp (-P.q) ≤
        relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
          ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval t))) ≤
      Real.exp (-P.q) := by
  classical
  let H := celsNumVars P.m (d + 1)
  have hH0 : 0 < H := celsNumVars_pos P.hm_pos (d + 1)
  let M_miss : Finset (Fin M) := Finset.univ.filter fun j =>
    (ε / 2) * ((2 * H : Nat) : ℝ) ≤ ((G.activeSet j \ RawProdML.vars t).card : ℝ)
  let A_miss : Fin M → Fin 2 → Finset (Fin H) := fun j γ =>
    Finset.univ.filter fun x =>
      G.emb j (segHalfEmb P.m (d + 1) γ x) ∈ G.activeSet j \ RawProdML.vars t
  let W : Fin M → SegSample P.m (d + 1) → Bool := fun j s =>
    if j ∈ M_miss then
      match s with
      | .inr (.inr (x₁, x₂)) => decide (x₁ ∈ A_miss j 0 ∨ x₂ ∈ A_miss j 1)
      | _ => false
    else false
  have hW_prob : ∀ j ∈ M_miss,
      ε / 6 ≤ (segProbSpace P.hm_pos (d + 1)).probOfEvent (fun s => W j s = true) := by
    intro j hj
    have hcard_sum : (A_miss j 0).card + (A_miss j 1).card = (G.activeSet j \ RawProdML.vars t).card := by
      have hbi : G.activeSet j \ RawProdML.vars t =
          (A_miss j 0).image (fun x => G.emb j (segHalfEmb P.m (d + 1) 0 x)) ∪
          (A_miss j 1).image (fun x => G.emb j (segHalfEmb P.m (d + 1) 1 x)) := by
        ext v
        simp only [Finset.mem_union, Finset.mem_image, A_miss, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · intro hv
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hv).1
          obtain ⟨b, x, rfl⟩ := segHalfEmb_cover P.hm_pos (d + 1) u
          fin_cases b
          · left; exact ⟨x, hv, rfl⟩
          · right; exact ⟨x, hv, rfl⟩
        · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
      have hdisj_im : Disjoint
          ((A_miss j 0).image (fun x => G.emb j (segHalfEmb P.m (d + 1) 0 x)))
          ((A_miss j 1).image (fun x => G.emb j (segHalfEmb P.m (d + 1) 1 x))) := by
        rw [Finset.disjoint_left]
        intro v h0 h1
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp h0
        obtain ⟨x₁, _, heq⟩ := Finset.mem_image.mp h1
        have hu := (G.emb j).injective heq
        exact Finset.disjoint_left.mp (segHalfEmb_disjoint (m := P.m) (d := d + 1) (by decide : (0 : Fin 2) ≠ 1))
          (Finset.mem_image.mpr ⟨x₀, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, hu⟩)
      rw [hbi, Finset.card_union_of_disjoint hdisj_im,
        Finset.card_image_of_injective _ (fun _ _ h => (segHalfEmb P.m (d + 1) 0).injective ((G.emb j).injective h)),
        Finset.card_image_of_injective _ (fun _ _ h => (segHalfEmb P.m (d + 1) 1).injective ((G.emb j).injective h))]
    have hge : (ε / 2) * (H : ℝ) ≤ (max (A_miss j 0).card (A_miss j 1).card : ℝ) := by
      have hm := (Finset.mem_filter.mp hj).2
      have hsum_r : ((A_miss j 0).card : ℝ) + ((A_miss j 1).card : ℝ) =
          ((G.activeSet j \ RawProdML.vars t).card : ℝ) := by exact_mod_cast hcard_sum
      have h2H : ((2 * H : Nat) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
      rw [h2H] at hm
      rcases le_total (A_miss j 0).card (A_miss j 1).card with hle | hle
      · have hle_r : ((A_miss j 0).card : ℝ) ≤ ((A_miss j 1).card : ℝ) := by exact_mod_cast hle
        rw [max_eq_right hle_r]; linarith
      · have hle_r : ((A_miss j 1).card : ℝ) ≤ ((A_miss j 0).card : ℝ) := by exact_mod_cast hle
        rw [max_eq_left hle_r]; linarith
    let Pairs : Finset (Fin H × Fin H) := Finset.univ.filter fun p => p.1 ∈ A_miss j 0 ∨ p.2 ∈ A_miss j 1
    have hPairs_ge : max (A_miss j 0).card (A_miss j 1).card * H ≤ Pairs.card := by
      rcases le_total (A_miss j 0).card (A_miss j 1).card with hle | hle
      · rw [max_eq_right hle]
        have hsub : ((Finset.univ : Finset (Fin H)) ×ˢ A_miss j 1) ⊆ Pairs := fun p hp =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_product.mp hp).2⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at this
        exact this
      · rw [max_eq_left hle]
        have hsub : (A_miss j 0 ×ˢ (Finset.univ : Finset (Fin H))) ⊆ Pairs := fun p hp =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_product.mp hp).1⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at this
        exact this
    have hprob_eq : (segProbSpace P.hm_pos (d + 1)).probOfEvent (fun s => W j s = true) =
        (Pairs.card : ℝ) * ((1 / 3 : ℝ) / (H : ℝ) ^ 2) := by
      unfold FinProbSpace.probOfEvent segProbSpace; dsimp only
      rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∑ ω : CELSRestrSample P.m (d + 1),
          (if W j (.inl ω) = true then segSampleProb P.m (d + 1) (.inl ω) else 0) = 0 := by simp [W]
      have h2 : ∑ ω : CELSRestrSample P.m (d + 1),
          (if W j (.inr (.inl ω)) = true then segSampleProb P.m (d + 1) (.inr (.inl ω)) else 0) = 0 := by
        simp [W]
      rw [h1, h2, zero_add, zero_add]
      have h3 : ∑ p : Fin H × Fin H,
          (if W j (.inr (.inr p)) = true then segSampleProb P.m (d + 1) (.inr (.inr p)) else 0) =
          ∑ _p ∈ Pairs, ((1 / 3 : ℝ) / (H : ℝ) ^ 2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [W, hj, ↓reduceIte, decide_eq_true_eq, segSampleProb]; rfl
      rw [h3, Finset.sum_const, nsmul_eq_mul]
    rw [hprob_eq]
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH0
    have hPr : (max (A_miss j 0).card (A_miss j 1).card : ℝ) * (H : ℝ) ≤ (Pairs.card : ℝ) := by
      exact_mod_cast hPairs_ge
    calc ε / 6 = ((ε / 2) * (H : ℝ) * (H : ℝ)) * ((1 / 3 : ℝ) / (H : ℝ) ^ 2) := by
          field_simp [ne_of_gt hH_pos]; ring
      _ ≤ ((max (A_miss j 0).card (A_miss j 1).card : ℝ) * (H : ℝ)) * ((1 / 3 : ℝ) / (H : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hge (by positivity)) (by positivity)
      _ ≤ (Pairs.card : ℝ) * ((1 / 3 : ℝ) / (H : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hPr (by positivity)
  let μ : ℝ := ∑ j : Fin M, (segProbSpace P.hm_pos (d + 1)).probOfEvent (fun s => W j s = true)
  have hμ_ge : ε * (M : ℝ) / 120 ≤ μ := by
    calc ε * (M : ℝ) / 120 = (M : ℝ) / 20 * (ε / 6) := by ring
      _ ≤ (M_miss.card : ℝ) * (ε / 6) := mul_le_mul_of_nonneg_right hcase0 (by positivity)
      _ = ∑ _j ∈ M_miss, (ε / 6) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ M_miss, (segProbSpace P.hm_pos (d + 1)).probOfEvent (fun s => W j s = true) :=
          Finset.sum_le_sum hW_prob
      _ ≤ μ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M_miss) fun j _ _ =>
          (segProbSpace P.hm_pos (d + 1)).probOfEvent_nonneg _
  obtain ⟨hD8, _, hD_ge, _, _, _, _, _, _, _, _⟩ := cels_D_props P hM hε0 hεM
  have hεM_big : 1000 * P.q ≤ ε * (M : ℝ) / 120 := by
    have hD6 : ((Nat.sqrt (Nat.sqrt (Nat.sqrt M)) : ℝ) ^ 6) ≤ ε * (M : ℝ) := by
      have hD8_r : ((Nat.sqrt (Nat.sqrt (Nat.sqrt M)) : ℝ) ^ 8) ≤ (M : ℝ) := by exact_mod_cast hD8
      have h4 : (((Nat.sqrt (Nat.sqrt (Nat.sqrt M)) : ℝ) ^ 6) ^ 4) ≤ (ε * (M : ℝ)) ^ 4 := by
        calc (((Nat.sqrt (Nat.sqrt (Nat.sqrt M)) : ℝ) ^ 6) ^ 4)
            = ((Nat.sqrt (Nat.sqrt (Nat.sqrt M)) : ℝ) ^ 8) ^ 3 := by ring
          _ ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hD8_r 3
          _ = 1 * (M : ℝ) ^ 3 := (one_mul _).symm
          _ ≤ (ε ^ 4 * (M : ℝ)) * (M : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hεM (by positivity)
          _ = (ε * (M : ℝ)) ^ 4 := by ring
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 4 ≠ 0)
      linarith
    have hq_k := P.hq_le_k
    have hD_k : 500 * (P.k : ℝ) ^ 2 ≤ (Nat.sqrt (Nat.sqrt (Nat.sqrt M)) : ℝ) := by exact_mod_cast hD_ge
    have hk_ge_r : (10 ^ 6 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk_ge
    have hD_ge1 : (1 : ℝ) ≤ (Nat.sqrt (Nat.sqrt (Nat.sqrt M)) : ℝ) := by nlinarith
    have hD_le_D6 : (Nat.sqrt (Nat.sqrt (Nat.sqrt M)) : ℝ) ^ 2 ≤
        (Nat.sqrt (Nat.sqrt (Nat.sqrt M)) : ℝ) ^ 6 := by
      have := pow_le_pow_right₀ hD_ge1 (by norm_num : 2 ≤ 6)
      exact this
    nlinarith
  have hch := chernoff_lower_tail (fun _ : Fin M => segProbSpace P.hm_pos (d + 1)) W (ε := 1 / 2) (by norm_num)
  have hmono : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
      (fun ω => Real.exp (-P.q) ≤
        relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
          ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval t))) ≤
      (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
        (fun ω => (∑ j : Fin M, if W j (ω j) then (1 : ℝ) else 0) ≤ (1 - 1 / 2) * μ) := by
    refine (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_mono fun ω hω => ?_
    by_contra hgt; push Not at hgt
    let HitJ : Finset (Fin M) := Finset.univ.filter fun j => W j (ω j) = true
    have hHit_ge : 4 * P.q ≤ (HitJ.card : ℝ) := by
      have hcard : (HitJ.card : ℝ) = ∑ j : Fin M, if W j (ω j) then (1 : ℝ) else 0 := by
        simp [HitJ]
      linarith
    have hmiss_ge : HitJ.card ≤
        (G.liveY P.hm_pos ω \ RawProdML.vars t).card + (G.liveZ P.hm_pos ω \ RawProdML.vars t).card := by
      have hpick : ∀ j ∈ HitJ, ∃ v ∈ G.segSet j,
          v ∈ (G.liveY P.hm_pos ω \ RawProdML.vars t) ∪ (G.liveZ P.hm_pos ω \ RawProdML.vars t) := by
        intro j hj
        have hW := (Finset.mem_filter.mp hj).2
        by_cases hjM : j ∈ M_miss
        · simp only [W, hjM, ↓reduceIte] at hW
          cases hωj : ω j with
          | inl _ => rw [hωj] at hW; cases hW
          | inr r =>
              cases r with
              | inl _ => rw [hωj] at hW; cases hW
              | inr p =>
                  rw [hωj] at hW
                  rcases of_decide_eq_true hW with h0 | h1
                  · refine ⟨G.emb j (segHalfEmb P.m (d + 1) 0 p.1),
                      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, Finset.mem_union_left _ ?_⟩
                    have hmem := (Finset.mem_filter.mp h0).2
                    rw [Finset.mem_sdiff] at hmem ⊢
                    refine ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, hmem.2⟩
                    · simp only [VarRestr.ySet, Finset.mem_filter, Finset.mem_univ, true_and,
                        G.toVarRestr_emb, hωj, segSampleToRestr_halfEmb, ↓reduceIte]
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem.1⟩))
                  · refine ⟨G.emb j (segHalfEmb P.m (d + 1) 1 p.2),
                      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, Finset.mem_union_right _ ?_⟩
                    have hmem := (Finset.mem_filter.mp h1).2
                    rw [Finset.mem_sdiff] at hmem ⊢
                    refine ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, hmem.2⟩
                    · simp only [VarRestr.zSet, Finset.mem_filter, Finset.mem_univ, true_and,
                        G.toVarRestr_emb, hωj, segSampleToRestr_halfEmb]
                      norm_num
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem.1⟩))
        · simp only [W, hjM, ↓reduceIte] at hW; cases hW
      choose f hf_seg hf_mem using fun j : {j : Fin M // j ∈ HitJ} => hpick j.1 j.2
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ heq
        apply Subtype.ext
        by_contra hne
        exact Finset.disjoint_left.mp (G.disjoint_segs hne) (hf_seg j₁) (heq ▸ hf_seg j₂)
      have hcard_u : HitJ.card ≤
          ((G.liveY P.hm_pos ω \ RawProdML.vars t) ∪ (G.liveZ P.hm_pos ω \ RawProdML.vars t)).card := by
        have hsub : (Finset.univ : Finset {j : Fin M // j ∈ HitJ}).image f ⊆
            (G.liveY P.hm_pos ω \ RawProdML.vars t) ∪ (G.liveZ P.hm_pos ω \ RawProdML.vars t) := by
          intro v hv; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact hf_mem j
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe] at hc
        exact hc
      have hdisj_yz : Disjoint (G.liveY P.hm_pos ω \ RawProdML.vars t) (G.liveZ P.hm_pos ω \ RawProdML.vars t) :=
        (G.disjoint_liveYZ P.hm_pos ω).mono Finset.sdiff_subset Finset.sdiff_subset
      rwa [Finset.card_union_of_disjoint hdisj_yz] at hcard_u
    have hdep := (G.toVarRestr P.hm_pos ω).apply_dependsOnlyOn (RawProdML.eval_dependsOnlyOn t ht)
    have hrel := relrk_le_inter_of_dependsOnlyOn (Y := G.liveY P.hm_pos ω) (Z := G.liveZ P.hm_pos ω) hdep
    have hlt : relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
        ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval t)) < Real.exp (-P.q) := by
      have hle1 : relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
          ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval t)) ≤
          1 / Real.sqrt ((2 : ℝ) ^ ((G.liveY P.hm_pos ω \ RawProdML.vars t).card +
            (G.liveZ P.hm_pos ω \ RawProdML.vars t).card)) := by
        rw [hrel]
        exact div_le_div_of_nonneg_right (relrk_le_one _ _ _) (Real.sqrt_nonneg _)
      have hge5 : 4 * (2 * P.q) ≤ (((G.liveY P.hm_pos ω \ RawProdML.vars t).card +
          (G.liveZ P.hm_pos ω \ RawProdML.vars t).card : Nat) : ℝ) := by
        have : (HitJ.card : ℝ) ≤ (((G.liveY P.hm_pos ω \ RawProdML.vars t).card +
            (G.liveZ P.hm_pos ω \ RawProdML.vars t).card : Nat) : ℝ) := by exact_mod_cast hmiss_ge
        have hHit_ge2 : 8 * P.q ≤ (HitJ.card : ℝ) := by
          have hcard : (HitJ.card : ℝ) = ∑ j : Fin M, if W j (ω j) then (1 : ℝ) else 0 := by simp [HitJ]
          linarith
        linarith
      have hexp2 := cels_inv_sqrt_two_pow_le_exp hge5
      have hlt_exp : Real.exp (-(2 * P.q)) < Real.exp (-P.q) :=
        Real.exp_lt_exp.mpr (by linarith [P.hq_ge])
      linarith
    linarith
  refine le_trans hmono (le_trans hch (Real.exp_le_exp.mpr ?_))
  nlinarith [P.hq_ge]

private theorem toVarRestr_patchE3_outside {m d M n : Nat} (hm : 1 ≤ m)
    (G : SegFamily m d M n) {J : Finset (Fin M)}
    (eJ : Fin J.card ≃ {j : Fin M // j ∈ J})
    (ω_out : Fin M → SegSample m d)
    (u : Fin J.card → Fin (celsNumVars m d) × Fin (celsNumVars m d))
    {v : Fin n} (hv : v ∉ J.biUnion G.segSet) :
    G.toVarRestr hm (patchE3 eJ ω_out u) v = G.toVarRestr hm ω_out v := by
  unfold SegFamily.toVarRestr
  by_cases hex : ∃ j : Fin M, ∃ u₀ : Fin (2 * celsNumVars m d), G.emb j u₀ = v
  · simp only [hex, ↓reduceDIte]
    set j' := Classical.choose hex
    set u' := Classical.choose (Classical.choose_spec hex)
    have heq : G.emb j' u' = v := Classical.choose_spec (Classical.choose_spec hex)
    have hjn : Classical.choose hex ∉ J := fun hj' =>
      hv (Finset.mem_biUnion.mpr ⟨Classical.choose hex, hj', Finset.mem_image.mpr ⟨u', Finset.mem_univ _, heq⟩⟩)
    simp only [patchE3, hjn, ↓reduceDIte]
  · simp only [hex, ↓reduceDIte]

private theorem case1_liveY_card_split {m d M n : Nat} (hm : 1 ≤ m)
    (G : SegFamily m d M n) {J : Finset (Fin M)}
    (eJ : Fin J.card ≃ {j : Fin M // j ∈ J})
    (ω_out : Fin M → SegSample m d)
    (u : Fin J.card → Fin (celsNumVars m d) × Fin (celsNumVars m d))
    (Vset : Finset (Fin n)) :
    let ω := patchE3 eJ ω_out u
    let JUnion := J.biUnion G.segSet
    (G.liveY hm ω ∩ Vset).card =
      ((G.liveY hm ω_out ∩ Vset) \ JUnion).card +
      (Finset.univ.filter fun k : Fin J.card =>
        G.emb (eJ k).1 (segHalfEmb m d 0 (u k).1) ∈ G.activeSet (eJ k).1 ∩ Vset).card := by
  classical
  intro ω JUnion
  have h1 := (Finset.card_sdiff_add_card_inter (G.liveY hm ω ∩ Vset) JUnion).symm
  have hout : (G.liveY hm ω ∩ Vset) \ JUnion = (G.liveY hm ω_out ∩ Vset) \ JUnion := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_inter, SegFamily.liveY, VarRestr.ySet,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨⟨⟨hval, htv⟩, hv2⟩, hnj⟩ <;> refine ⟨⟨⟨?_, htv⟩, hv2⟩, hnj⟩
    · rwa [← toVarRestr_patchE3_outside hm G eJ ω_out u hnj]
    · rwa [toVarRestr_patchE3_outside hm G eJ ω_out u hnj]
  have hin : (G.liveY hm ω ∩ Vset) ∩ JUnion =
      (Finset.univ.filter fun k : Fin J.card =>
        G.emb (eJ k).1 (segHalfEmb m d 0 (u k).1) ∈ G.activeSet (eJ k).1 ∩ Vset).image
        (fun k => G.emb (eJ k).1 (segHalfEmb m d 0 (u k).1)) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, JUnion, Finset.mem_biUnion, SegFamily.liveY, VarRestr.ySet]
    constructor
    · rintro ⟨⟨⟨hy, htv⟩, hv2⟩, j, hj, hvseg⟩
      obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hvseg
      obtain ⟨b, x, rfl⟩ := segHalfEmb_cover hm d u₀
      let k := eJ.symm ⟨j, hj⟩
      have hjk : (eJ k).1 = j := congrArg Subtype.val (eJ.apply_symm_apply ⟨j, hj⟩)
      have hωj : ω j = .inr (.inr (u k)) := by simp only [ω, patchE3, hj, ↓reduceDIte, k]
      rw [G.toVarRestr_emb, hωj, segSampleToRestr_halfEmb] at hy
      fin_cases b
      · dsimp only at hy hv2 htv
        simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte] at hy
        have hx : x = (u k).1 := by
          by_contra hne; simp only [hne, ↓reduceIte] at hy; split_ifs at hy
        subst hx
        refine ⟨k, ⟨?_, by rwa [hjk]⟩, by rw [hjk]; rfl⟩
        rcases Finset.mem_union.mp htv with h1 | hz
        · rcases Finset.mem_union.mp h1 with ha | hyE
          · obtain ⟨j', _, hmem'⟩ := Finset.mem_biUnion.mp ha
            have hjj' : j' = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (G.disjoint_segs hne)
                (Finset.image_subset_image (Finset.subset_univ _) hmem')
                (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            subst hjj'; rw [hjk]; exact hmem'
          · exfalso; exact Finset.disjoint_left.mp (G.disjoint_yExt_segs j) hyE
              (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · exfalso; exact Finset.disjoint_left.mp (G.disjoint_zExt_segs j) hz
            (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · have hne10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.isValue, Fin.mk_one, hne10, ↓reduceIte] at hy
        split_ifs at hy
    · rintro ⟨k, ⟨hact, hv2⟩, rfl⟩
      refine ⟨⟨⟨?_, ?_⟩, hv2⟩, (eJ k).1, (eJ k).2,
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
      · rw [G.toVarRestr_emb]
        have hωk : ω (eJ k).1 = .inr (.inr (u k)) := by
          simp only [ω, patchE3, (eJ k).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        rw [hωk, segSampleToRestr_halfEmb]; simp
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨(eJ k).1, Finset.mem_univ _, hact⟩))
  have hinj : Function.Injective (fun k : Fin J.card => G.emb (eJ k).1 (segHalfEmb m d 0 (u k).1)) := by
    intro k₁ k₂ heq
    by_contra hne
    have hneJ : (eJ k₁).1 ≠ (eJ k₂).1 := fun h => hne (eJ.injective (Subtype.ext h))
    exact Finset.disjoint_left.mp (G.disjoint_segs hneJ)
      (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq.symm⟩)
  rw [h1, hout, hin, Finset.card_image_of_injective _ hinj]

private theorem case1_liveZ_card_split {m d M n : Nat} (hm : 1 ≤ m)
    (G : SegFamily m d M n) {J : Finset (Fin M)}
    (eJ : Fin J.card ≃ {j : Fin M // j ∈ J})
    (ω_out : Fin M → SegSample m d)
    (u : Fin J.card → Fin (celsNumVars m d) × Fin (celsNumVars m d))
    (Vset : Finset (Fin n)) :
    let ω := patchE3 eJ ω_out u
    let JUnion := J.biUnion G.segSet
    (G.liveZ hm ω ∩ Vset).card =
      ((G.liveZ hm ω_out ∩ Vset) \ JUnion).card +
      (Finset.univ.filter fun k : Fin J.card =>
        G.emb (eJ k).1 (segHalfEmb m d 1 (u k).2) ∈ G.activeSet (eJ k).1 ∩ Vset).card := by
  classical
  intro ω JUnion
  have h1 := (Finset.card_sdiff_add_card_inter (G.liveZ hm ω ∩ Vset) JUnion).symm
  have hout : (G.liveZ hm ω ∩ Vset) \ JUnion = (G.liveZ hm ω_out ∩ Vset) \ JUnion := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_inter, SegFamily.liveZ, VarRestr.zSet,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨⟨⟨hval, htv⟩, hv2⟩, hnj⟩ <;> refine ⟨⟨⟨?_, htv⟩, hv2⟩, hnj⟩
    · rwa [← toVarRestr_patchE3_outside hm G eJ ω_out u hnj]
    · rwa [toVarRestr_patchE3_outside hm G eJ ω_out u hnj]
  have hin : (G.liveZ hm ω ∩ Vset) ∩ JUnion =
      (Finset.univ.filter fun k : Fin J.card =>
        G.emb (eJ k).1 (segHalfEmb m d 1 (u k).2) ∈ G.activeSet (eJ k).1 ∩ Vset).image
        (fun k => G.emb (eJ k).1 (segHalfEmb m d 1 (u k).2)) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, JUnion, Finset.mem_biUnion, SegFamily.liveZ, VarRestr.zSet]
    constructor
    · rintro ⟨⟨⟨hz, htv⟩, hv2⟩, j, hj, hvseg⟩
      obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hvseg
      obtain ⟨b, x, rfl⟩ := segHalfEmb_cover hm d u₀
      let k := eJ.symm ⟨j, hj⟩
      have hjk : (eJ k).1 = j := congrArg Subtype.val (eJ.apply_symm_apply ⟨j, hj⟩)
      have hωj : ω j = .inr (.inr (u k)) := by simp only [ω, patchE3, hj, ↓reduceDIte, k]
      rw [G.toVarRestr_emb, hωj, segSampleToRestr_halfEmb] at hz
      fin_cases b
      · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte] at hz
        split_ifs at hz
      · dsimp only at hz hv2 htv
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.isValue, Fin.mk_one, hne10, ↓reduceIte] at hz
        have hx : x = (u k).2 := by
          by_contra hne; simp only [hne, ↓reduceIte] at hz; split_ifs at hz
        subst hx
        refine ⟨k, ⟨?_, by rwa [hjk]⟩, by rw [hjk]; rfl⟩
        rcases Finset.mem_union.mp htv with h1 | hzE
        · rcases Finset.mem_union.mp h1 with ha | hyE
          · obtain ⟨j', _, hmem'⟩ := Finset.mem_biUnion.mp ha
            have hjj' : j' = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (G.disjoint_segs hne)
                (Finset.image_subset_image (Finset.subset_univ _) hmem')
                (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            subst hjj'; rw [hjk]; exact hmem'
          · exfalso; exact Finset.disjoint_left.mp (G.disjoint_yExt_segs j) hyE
              (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · exfalso; exact Finset.disjoint_left.mp (G.disjoint_zExt_segs j) hzE
            (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · rintro ⟨k, ⟨hact, hv2⟩, rfl⟩
      refine ⟨⟨⟨?_, ?_⟩, hv2⟩, (eJ k).1, (eJ k).2,
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
      · rw [G.toVarRestr_emb]
        have hωk : ω (eJ k).1 = .inr (.inr (u k)) := by
          simp only [ω, patchE3, (eJ k).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        rw [hωk, segSampleToRestr_halfEmb]; simp only [hne10, ↓reduceIte]
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨(eJ k).1, Finset.mem_univ _, hact⟩))
  have hinj : Function.Injective (fun k : Fin J.card => G.emb (eJ k).1 (segHalfEmb m d 1 (u k).2)) := by
    intro k₁ k₂ heq
    by_contra hne
    have hneJ : (eJ k₁).1 ≠ (eJ k₂).1 := fun h => hne (eJ.injective (Subtype.ext h))
    exact Finset.disjoint_left.mp (G.disjoint_segs hneJ)
      (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq.symm⟩)
  rw [h1, hout, hin, Finset.card_image_of_injective _ hinj]

private theorem case1_relrk_odd_bound {n d : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (ρ : VarRestr n)
    (c : F) (fs : List (List (RawProdML F n d) × Finset (Fin n)))
    (ht : RawProdML.IsValid (d := d + 1) (c, fs))
    (OddSet : Finset (Fin fs.length))
    (hodd : ∀ i ∈ OddSet, ((Y ∩ (fs[i]).2).card + (Z ∩ (fs[i]).2).card) % 2 = 1) :
    relrk Y Z (ρ.apply (RawProdML.eval (d := d + 1) (c, fs))) ≤
      1 / Real.sqrt ((2 : ℝ) ^ OddSet.card) := by
  let ps : List (Finset (Fin n) × MvPolynomial (Fin n) F) :=
    fs.map fun p => (p.2, (p.1.map RawProdML.eval).sum)
  have hdep_ps : ∀ q ∈ ps, DependsOnlyOn q.2 q.1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hsum_dep : ∀ ls : List (RawProdML F n d),
        (∀ t ∈ ls, DependsOnlyOn (RawProdML.eval t) p.2) →
        DependsOnlyOn (ls.map RawProdML.eval).sum p.2 := by
      intro ls; induction ls with
      | nil => intro _; simpa using dependsOnlyOn_zero (R := F) p.2
      | cons a tl ih =>
          intro h; simp only [List.map_cons, List.sum_cons]
          exact dependsOnlyOn_add (h a List.mem_cons_self)
            (ih fun b hb => h b (List.mem_cons_of_mem a hb))
    exact hsum_dep p.1 fun t ht' =>
      dependsOnlyOn_mono ((ht.2 p hp).2 t ht').2 (RawProdML.eval_dependsOnlyOn t ((ht.2 p hp).2 t ht').1)
  have hdisj_ps : (ps.map Prod.fst).Pairwise Disjoint := by
    have : ps.map Prod.fst = fs.map Prod.snd := by rw [List.map_map]; rfl
    rw [this]; exact ht.1
  have hprod_le : relrk Y Z (ρ.apply (RawProdML.eval (d := d + 1) (c, fs))) ≤
      ∏ i : Fin fs.length,
        relrk (Y ∩ (fs[i]).2) (Z ∩ (fs[i]).2) (ρ.apply ((fs[i]).1.map RawProdML.eval).sum) := by
    have heq : ρ.apply (RawProdML.eval (d := d + 1) (c, fs)) =
        MvPolynomial.C c * ρ.apply (ps.map Prod.snd).prod := by
      simp only [RawProdML.eval, map_mul, VarRestr.apply, MvPolynomial.aeval_C, ps, List.map_map]
      rfl
    rw [heq]
    refine le_trans (relrk_C_mul_le _ _ _ _) ?_
    refine le_trans (relrk_blockProd_apply_le Y Z ρ ps hdisj_ps hdep_ps) ?_
    let U := (ps.map Prod.fst).foldr (· ∪ ·) ∅
    have hden1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ ((Y \ U).card + (Z \ U).card)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))
    refine le_trans (div_le_self (List.prod_nonneg fun x hx => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact relrk_nonneg _ _ _) hden1) ?_
    have hof : (ps.map fun q => relrk (Y ∩ q.1) (Z ∩ q.1) (ρ.apply q.2)).prod =
        ∏ i : Fin fs.length,
          relrk (Y ∩ (fs[i]).2) (Z ∩ (fs[i]).2) (ρ.apply ((fs[i]).1.map RawProdML.eval).sum) := by
      rw [← List.prod_ofFn]
      congr 1; dsimp only [ps]; rw [List.map_map]
      conv_lhs => rw [← List.ofFn_getElem (xs := fs)]
      rw [List.map_ofFn]; rfl
    exact le_of_eq hof
  refine le_trans hprod_le ?_
  calc ∏ i : Fin fs.length,
        relrk (Y ∩ (fs[i]).2) (Z ∩ (fs[i]).2) (ρ.apply ((fs[i]).1.map RawProdML.eval).sum)
      ≤ ∏ i : Fin fs.length, (if i ∈ OddSet then 1 / Real.sqrt 2 else (1 : ℝ)) := by
        refine prod_le_prod_nn Finset.univ _ _ (fun i _ => relrk_nonneg _ _ _) fun i _ => ?_
        by_cases hi : i ∈ OddSet
        · simp only [hi, ↓reduceIte]; exact relrk_odd_le_inv_sqrt_two _ _ _ (hodd i hi)
        · simp only [hi, ↓reduceIte]; exact relrk_le_one _ _ _
    _ = (1 / Real.sqrt 2) ^ OddSet.card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = 1 / Real.sqrt ((2 : ℝ) ^ OddSet.card) := by
        rw [div_pow, one_pow]
        congr 1
        have hsq : ((Real.sqrt 2) ^ OddSet.card) ^ 2 = (Real.sqrt ((2 : ℝ) ^ OddSet.card)) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            Real.sq_sqrt (by positivity)]
        nlinarith [pow_nonneg (Real.sqrt_nonneg (2 : ℝ)) OddSet.card,
          Real.sqrt_nonneg ((2 : ℝ) ^ OddSet.card)]

private theorem case1_e3_slice {n d M : Nat} {F : Type} [Field F]
    (P : CELSParams) {ε : ℝ} (hM : P.m ≤ 10 * M) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεM : 1 ≤ ε ^ 4 * (M : ℝ))
    (G : SegFamily P.m (d + 1) M n)
    (hdens : ∀ j : Fin M, ε * ((2 * celsNumVars P.m (d + 1) : Nat) : ℝ) ≤ ((G.activeLocal j).card : ℝ))
    (c : F) (fs : List (List (RawProdML F n d) × Finset (Fin n)))
    (ht : RawProdML.IsValid (d := d + 1) (c, fs))
    (J : Finset (Fin M)) (hM8 : M ≤ 8 * J.card)
    (hJ_cov : ∀ j ∈ J, ((G.activeSet j \ RawProdML.vars (d := d + 1) (c, fs)).card : ℝ) <
      (ε / 2) * ((2 * celsNumVars P.m (d + 1) : Nat) : ℝ))
    (hJ_shat : ∀ j ∈ J, ∀ p ∈ fs,
      ((G.activeSet j ∩ p.2).card : ℝ) ≤ ((2 * celsNumVars P.m (d + 1) : Nat) : ℝ) / 4)
    (hno3 : ∀ p ∈ fs,
      ((Finset.univ.filter fun j : Fin M =>
        ((ε / 2) / (P.k : ℝ)) * ((2 * celsNumVars P.m (d + 1) : Nat) : ℝ) ≤
          ((G.activeSet j ∩ p.2).card : ℝ)).card : ℝ) ≤ (M : ℝ) / (P.k : ℝ))
    (ω_out : Fin M → SegSample P.m (d + 1)) :
    let eJ : Fin J.card ≃ {j : Fin M // j ∈ J} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    let H := celsNumVars P.m (d + 1)
    let hH0 : 0 < H := celsNumVars_pos P.hm_pos (d + 1)
    let unifH : FinProbSpace (Fin J.card → Fin H × Fin H) :=
      FinProbSpace.pi fun _ =>
        finsetUniform ((Finset.univ : Finset (Fin H)) ×ˢ (Finset.univ : Finset (Fin H)))
          ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hH0⟩⟩).product
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hH0⟩⟩))
    unifH.probOfEvent (fun u =>
      Real.exp (-P.q) ≤ relrk (G.liveY P.hm_pos (patchE3 eJ ω_out u))
        (G.liveZ P.hm_pos (patchE3 eJ ω_out u))
        ((G.toVarRestr P.hm_pos (patchE3 eJ ω_out u)).apply (RawProdML.eval (d := d + 1) (c, fs)))) ≤
      Real.exp (-P.q) := by
  classical
  intro eJ H hH0 unifH
  let V : Fin fs.length → Fin J.card → Fin 2 → Finset (Fin H) := fun i k γ =>
    Finset.univ.filter fun x =>
      G.emb (eJ k).1 (segHalfEmb P.m (d + 1) γ x) ∈ G.activeSet (eJ k).1 ∩ (fs[i]).2
  have hV_disj : ∀ {i₁ i₂ : Fin fs.length}, i₁ ≠ i₂ → ∀ k γ, Disjoint (V i₁ k γ) (V i₂ k γ) := by
    intro i₁ i₂ hne k γ
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hv1 := (Finset.mem_inter.mp (Finset.mem_filter.mp hx1).2).2
    have hv2 := (Finset.mem_inter.mp (Finset.mem_filter.mp hx2).2).2
    have hpw := List.pairwise_iff_getElem.mp ht.1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hd := hpw i₁.val i₂.val (by simp) (by simp) hlt
      simp only [List.getElem_map] at hd; exact Finset.disjoint_left.mp hd hv1 hv2
    · have hd := hpw i₂.val i₁.val (by simp) (by simp) hgt
      simp only [List.getElem_map] at hd; exact Finset.disjoint_left.mp hd hv2 hv1
  have hV_card_eq : ∀ (i : Fin fs.length) (k : Fin J.card),
      (V i k 0).card + (V i k 1).card = (G.activeSet (eJ k).1 ∩ (fs[i]).2).card := by
    intro i k
    have hbi : G.activeSet (eJ k).1 ∩ (fs[i]).2 =
        (V i k 0).image (fun x => G.emb (eJ k).1 (segHalfEmb P.m (d + 1) 0 x)) ∪
        (V i k 1).image (fun x => G.emb (eJ k).1 (segHalfEmb P.m (d + 1) 1 x)) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_image, V, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
        obtain ⟨b, x, rfl⟩ := segHalfEmb_cover P.hm_pos (d + 1) u
        fin_cases b
        · left; exact ⟨x, hv, rfl⟩
        · right; exact ⟨x, hv, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
    have hdisj_im : Disjoint
        ((V i k 0).image (fun x => G.emb (eJ k).1 (segHalfEmb P.m (d + 1) 0 x)))
        ((V i k 1).image (fun x => G.emb (eJ k).1 (segHalfEmb P.m (d + 1) 1 x))) := by
      rw [Finset.disjoint_left]; intro v h0 h1
      obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp h0
      obtain ⟨x₁, _, heq⟩ := Finset.mem_image.mp h1
      exact Finset.disjoint_left.mp (segHalfEmb_disjoint (m := P.m) (d := d + 1) (by decide : (0 : Fin 2) ≠ 1))
        (Finset.mem_image.mpr ⟨x₀, Finset.mem_univ _, rfl⟩)
        (Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, (G.emb _).injective heq⟩)
    rw [hbi, Finset.card_union_of_disjoint hdisj_im,
      Finset.card_image_of_injective _ (fun _ _ h => (segHalfEmb P.m (d + 1) 0).injective ((G.emb _).injective h)),
      Finset.card_image_of_injective _ (fun _ _ h => (segHalfEmb P.m (d + 1) 1).injective ((G.emb _).injective h))]
  let D := Nat.sqrt (Nat.sqrt (Nat.sqrt M))
  let r := Nat.ceil (4 * P.q) + 1
  obtain ⟨hD8, _, hD_ge, hε_lb, hD5_le, hr_exp, hr_t1, hr_t2, herr_le, hbt1_le, hbt2_le⟩ :=
    cels_D_props P hM hε0 hεM
  have hV_dens : ∀ k : Fin J.card,
      (ε / 2) * ((2 * H : Nat) : ℝ) ≤ (case1BlockCard V Finset.univ k : ℝ) := by
    intro k
    have hmiss_lt := hJ_cov (eJ k).1 (eJ k).2
    have hblk_eq : case1BlockCard V Finset.univ k =
        (G.activeSet (eJ k).1 ∩ RawProdML.vars (d := d + 1) (c, fs)).card := by
      unfold case1BlockCard; simp_rw [hV_card_eq]
      have hbi : G.activeSet (eJ k).1 ∩ RawProdML.vars (d := d + 1) (c, fs) =
          Finset.univ.biUnion fun i : Fin fs.length => G.activeSet (eJ k).1 ∩ (fs[i]).2 := by
        ext v; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro ⟨ha, hv⟩
          have haux : ∀ (ls : List (List (RawProdML F n d) × Finset (Fin n))),
              v ∈ ls.foldr (fun p acc => p.2 ∪ acc) ∅ → ∃ p ∈ ls, v ∈ p.2 := by
            intro ls; induction ls with
            | nil => simp
            | cons p tl ih =>
                simp only [List.foldr_cons, Finset.mem_union, List.mem_cons]
                rintro (hp | htl)
                · exact ⟨p, Or.inl rfl, hp⟩
                · obtain ⟨q, hq, hvq⟩ := ih htl; exact ⟨q, Or.inr hq, hvq⟩
          obtain ⟨p, hp, hvp⟩ := haux fs hv
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
          exact ⟨⟨idx, hidx⟩, ha, hvp⟩
        · rintro ⟨i, ha, hvp⟩
          refine ⟨ha, ?_⟩
          have haux : ∀ (ls : List (List (RawProdML F n d) × Finset (Fin n))) (p : _),
              p ∈ ls → v ∈ p.2 → v ∈ ls.foldr (fun q acc => q.2 ∪ acc) ∅ := by
            intro ls; induction ls with
            | nil => intro _ hp; cases hp
            | cons q tl ih =>
                intro p hp hv; simp only [List.foldr_cons, Finset.mem_union]
                rcases List.mem_cons.mp hp with rfl | htl
                · exact Or.inl hv
                · exact Or.inr (ih p htl hv)
          exact haux fs fs[i] (List.getElem_mem _) hvp
      rw [hbi, Finset.card_biUnion]
      intro i₁ _ i₂ _ hne
      have hpw := List.pairwise_iff_getElem.mp ht.1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hd := hpw i₁.val i₂.val (by simp) (by simp) hlt
        simp only [List.getElem_map] at hd; exact hd.mono Finset.inter_subset_right Finset.inter_subset_right
      · have hd := hpw i₂.val i₁.val (by simp) (by simp) hgt
        simp only [List.getElem_map] at hd; exact (hd.mono Finset.inter_subset_right Finset.inter_subset_right).symm
    rw [hblk_eq]
    have hact_eq : (G.activeSet (eJ k).1).card = (G.activeLocal (eJ k).1).card :=
      Finset.card_image_of_injective _ (G.emb (eJ k).1).injective
    have hpart_r : ((G.activeSet (eJ k).1 ∩ RawProdML.vars (d := d + 1) (c, fs)).card : ℝ) +
        ((G.activeSet (eJ k).1 \ RawProdML.vars (d := d + 1) (c, fs)).card : ℝ) =
        ((G.activeLocal (eJ k).1).card : ℝ) := by
      rw [← hact_eq]
      exact_mod_cast Finset.card_inter_add_card_sdiff (G.activeSet (eJ k).1)
        (RawProdML.vars (d := d + 1) (c, fs))
    linarith [hdens (eJ k).1]
  have hV_shat : ∀ (i : Fin fs.length) (k : Fin J.card),
      ((V i k 0).card + (V i k 1).card : ℝ) ≤ ((2 * H : Nat) : ℝ) / 4 := by
    intro i k
    have hcard : ((V i k 0).card + (V i k 1).card : ℝ) =
        ((G.activeSet (eJ k).1 ∩ (fs[i]).2).card : ℝ) := by exact_mod_cast hV_card_eq i k
    rw [hcard]; exact hJ_shat (eJ k).1 (eJ k).2 fs[i] (List.getElem_mem _)
  have hV_light : ∀ i : Fin fs.length,
      ((Finset.univ.filter fun k : Fin J.card =>
        ((ε / 2) / (P.k : ℝ)) * ((2 * H : Nat) : ℝ) ≤
          ((V i k 0).card + (V i k 1).card : ℝ)).card : ℝ) ≤ (M : ℝ) / (P.k : ℝ) := by
    intro i
    let f : Fin J.card → Fin M := fun k => (eJ k).1
    have hf_inj : Function.Injective f := fun k₁ k₂ h => eJ.injective (Subtype.ext h)
    have hsub : (Finset.univ.filter fun k : Fin J.card =>
        ((ε / 2) / (P.k : ℝ)) * ((2 * H : Nat) : ℝ) ≤
          ((V i k 0).card + (V i k 1).card : ℝ)).image f ⊆
        Finset.univ.filter fun j : Fin M =>
          ((ε / 2) / (P.k : ℝ)) * ((2 * H : Nat) : ℝ) ≤
            ((G.activeSet j ∩ (fs[i]).2).card : ℝ) := by
      intro j hj; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hcard : ((V i k 0).card + (V i k 1).card : ℝ) =
          ((G.activeSet (eJ k).1 ∩ (fs[i]).2).card : ℝ) := by exact_mod_cast hV_card_eq i k
      rw [← hcard]; exact (Finset.mem_filter.mp hk).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj] at hle
    exact le_trans (Nat.cast_le.mpr hle) (hno3 fs[i] (List.getElem_mem _))
  let c₀ : Fin fs.length → Bool := fun i =>
    decide ((((G.liveY P.hm_pos ω_out ∩ (fs[i]).2) \ J.biUnion G.segSet).card +
      ((G.liveZ P.hm_pos ω_out ∩ (fs[i]).2) \ J.biUnion G.segSet).card) % 2 = 1)
  have hprob_eq_c1 : ∀ u, unifH.prob u = (case1Space V hH0 Finset.univ Finset.univ).prob u := by
    intro u; change (∏ k : Fin J.card, _) = (∏ k : Fin J.card, _)
    refine Finset.prod_congr rfl fun k _ => ?_
    have hx0 : case1XBar V Finset.univ k 0 = Finset.univ := by ext x; simp [case1XBar]
    have hx1 : case1XBar V Finset.univ k 1 = Finset.univ := by ext x; simp [case1XBar]
    have hne_u : (Finset.univ : Finset (Fin H)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hH0⟩⟩
    simp only [case1CoordProb, Finset.mem_univ, ↓reduceDIte, hx0, hx1, hne_u, and_self, finsetUniform_prob]
  have hEv_sub : ∀ u,
      Real.exp (-P.q) ≤ relrk (G.liveY P.hm_pos (patchE3 eJ ω_out u))
        (G.liveZ P.hm_pos (patchE3 eJ ω_out u))
        ((G.toVarRestr P.hm_pos (patchE3 eJ ω_out u)).apply (RawProdML.eval (d := d + 1) (c, fs))) →
      case1OddCount V Finset.univ Finset.univ c₀ u < r := by
    intro u hEv; by_contra hge; push Not at hge
    let ω := patchE3 eJ ω_out u
    let OddSet : Finset (Fin fs.length) := Finset.univ.filter fun i => case1FactorOdd V Finset.univ c₀ i u = true
    have hodd_i : ∀ i ∈ OddSet,
        ((G.liveY P.hm_pos ω ∩ (fs[i]).2).card + (G.liveZ P.hm_pos ω ∩ (fs[i]).2).card) % 2 = 1 := by
      intro i hi
      have hY := case1_liveY_card_split P.hm_pos G eJ ω_out u (fs[i]).2
      have hZ := case1_liveZ_card_split P.hm_pos G eJ ω_out u (fs[i]).2
      have hY_eq : (Finset.univ.filter fun k : Fin J.card => (u k).1 ∈ V i k 0) =
          Finset.univ.filter fun k : Fin J.card =>
            G.emb (eJ k).1 (segHalfEmb P.m (d + 1) 0 (u k).1) ∈ G.activeSet (eJ k).1 ∩ (fs[i]).2 := by ext k; simp [V]
      have hZ_eq : (Finset.univ.filter fun k : Fin J.card => (u k).2 ∈ V i k 1) =
          Finset.univ.filter fun k : Fin J.card =>
            G.emb (eJ k).1 (segHalfEmb P.m (d + 1) 1 (u k).2) ∈ G.activeSet (eJ k).1 ∩ (fs[i]).2 := by ext k; simp [V]
      rw [hY, hZ, ← hY_eq, ← hZ_eq]
      have hfact := (Finset.mem_filter.mp hi).2
      unfold case1FactorOdd at hfact; dsimp only [c₀] at hfact
      by_cases hc0 : (((G.liveY P.hm_pos ω_out ∩ (fs[i]).2) \ J.biUnion G.segSet).card +
          ((G.liveZ P.hm_pos ω_out ∩ (fs[i]).2) \ J.biUnion G.segSet).card) % 2 = 1
      · simp only [hc0, decide_true, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not] at hfact; omega
      · simp only [hc0, decide_false, Bool.false_xor, decide_eq_true_eq] at hfact; omega
    have hrel_le := case1_relrk_odd_bound (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
      (G.toVarRestr P.hm_pos ω) c fs ht OddSet hodd_i
    have hpow_le : 1 / Real.sqrt ((2 : ℝ) ^ OddSet.card) ≤ 1 / Real.sqrt ((2 : ℝ) ^ r) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hge))
    linarith
  have hpeq : unifH.probOfEvent (fun u =>
        Real.exp (-P.q) ≤ relrk (G.liveY P.hm_pos (patchE3 eJ ω_out u))
          (G.liveZ P.hm_pos (patchE3 eJ ω_out u))
          ((G.toVarRestr P.hm_pos (patchE3 eJ ω_out u)).apply (RawProdML.eval (d := d + 1) (c, fs)))) ≤
      (case1Space V hH0 Finset.univ Finset.univ).probOfEvent
        (fun u => case1OddCount V Finset.univ Finset.univ c₀ u < r) := by
    unfold FinProbSpace.probOfEvent; rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun u _ => ?_; rw [hprob_eq_c1 u]
    by_cases h1 : Real.exp (-P.q) ≤ relrk (G.liveY P.hm_pos (patchE3 eJ ω_out u))
        (G.liveZ P.hm_pos (patchE3 eJ ω_out u))
        ((G.toVarRestr P.hm_pos (patchE3 eJ ω_out u)).apply (RawProdML.eval (d := d + 1) (c, fs)))
    · simp only [h1, hEv_sub u h1, ↓reduceIte, le_refl]
    · simp only [h1, ↓reduceIte]; split_ifs
      · exact (case1Space V hH0 Finset.univ Finset.univ).nonneg u
      · exact le_refl 0
  have hJ_le_M : J.card ≤ M := by have := Finset.card_le_univ J; simpa [Fintype.card_fin] using this
  have hD2 : 2 ≤ D := by have : 1 ≤ P.k ^ 2 := one_le_pow₀ (by have := P.hk_ge; omega); omega
  have hdown := cels_case1_downward_ind V hV_disj (by omega) P.hk_ge hD2 hD8 hM8 hJ_le_M
    (by simpa [Nat.cast_pow] using hD5_le) (by linarith) (by linarith) hε_lb hV_dens hV_shat hV_light c₀ r
  have hbt1 := binomTail_chernoff_le (p := 1 / 16) (n := P.k / 500) (r := r) (by norm_num) (by norm_num) hr_t1
  have hbt2 := binomTail_chernoff_le (p := (ε / 2) / (32 * (P.k : ℝ))) (n := D ^ 3 / 200) (r := r)
    (by positivity)
    (by
      have hk_r : (10 ^ 6 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk_ge
      rw [div_le_one (by linarith)]; linarith)
    hr_t2
  linarith

/-- **Case 1 of `CELS '18` Theorem 16 (Shattered & Light Product Term):**
when Cases 0, 2, and 3 all fail for a product term `t = (c, fs)` at depth `d + 1`, conditioning on
the `E_3` segments inside `J_good` and invoking `cels_case1_downward_ind` proves
`Pr[relrk (liveY, liveZ) (t | ρ) ≥ exp(-P.q)] ≤ 2 * exp(-P.q)`. -/
theorem cels_thm16_case1 {n d M : Nat} {F : Type} [Field F]
    (P : CELSParams) {ε : ℝ} (hM : P.m ≤ 10 * M) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεM : 1 ≤ ε ^ 4 * (M : ℝ))
    (G : SegFamily P.m (d + 1) M n)
    (hdens : ∀ j : Fin M, ε * ((2 * celsNumVars P.m (d + 1) : Nat) : ℝ) ≤ ((G.activeLocal j).card : ℝ))
    (c : F) (fs : List (List (RawProdML F n d) × Finset (Fin n)))
    (ht : RawProdML.IsValid (d := d + 1) (c, fs))
    (hno0 : ((Finset.univ.filter fun j : Fin M =>
      (ε / 2) * ((2 * celsNumVars P.m (d + 1) : Nat) : ℝ) ≤
        ((G.activeSet j \ RawProdML.vars (d := d + 1) (c, fs)).card : ℝ)).card : ℝ) < (M : ℝ) / 20)
    (hno2 : ((Finset.univ.filter fun j : Fin M =>
      ∃ p ∈ fs, ((2 * celsNumVars P.m (d + 1) : Nat) : ℝ) / 4 <
        ((G.activeSet j ∩ p.2).card : ℝ)).card : ℝ) < (M : ℝ) / 4)
    (hno3 : ∀ p ∈ fs,
      ((Finset.univ.filter fun j : Fin M =>
        ((ε / 2) / (P.k : ℝ)) * ((2 * celsNumVars P.m (d + 1) : Nat) : ℝ) ≤
          ((G.activeSet j ∩ p.2).card : ℝ)).card : ℝ) ≤ (M : ℝ) / (P.k : ℝ)) :
    (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
      (fun ω => Real.exp (-P.q) ≤
        relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
          ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := d + 1) (c, fs)))) ≤
      2 * Real.exp (-P.q) := by
  classical
  let H := celsNumVars P.m (d + 1)
  let M_miss : Finset (Fin M) := Finset.univ.filter fun j =>
    (ε / 2) * ((2 * H : Nat) : ℝ) ≤ ((G.activeSet j \ RawProdML.vars (d := d + 1) (c, fs)).card : ℝ)
  let M_unshat : Finset (Fin M) := Finset.univ.filter fun j =>
    ∃ p ∈ fs, ((2 * H : Nat) : ℝ) / 4 < ((G.activeSet j ∩ p.2).card : ℝ)
  let J_good : Finset (Fin M) := Finset.univ \ (M_miss ∪ M_unshat)
  have hJg_card : (7 / 10 : ℝ) * (M : ℝ) ≤ (J_good.card : ℝ) := by
    have hu : (M_miss ∪ M_unshat).card ≤ M_miss.card + M_unshat.card := Finset.card_union_le _ _
    have hs : J_good.card + (M_miss ∪ M_unshat).card = M := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (M_miss ∪ M_unshat))
      simpa [J_good, Finset.card_univ, Fintype.card_fin] using this
    have hu_r : ((M_miss ∪ M_unshat).card : ℝ) ≤ (M_miss.card : ℝ) + (M_unshat.card : ℝ) := by exact_mod_cast hu
    have hs_r : (J_good.card : ℝ) + ((M_miss ∪ M_unshat).card : ℝ) = (M : ℝ) := by exact_mod_cast hs
    linarith
  let Ev : (Fin M → SegSample P.m (d + 1)) → Prop := fun ω =>
    Real.exp (-P.q) ≤ relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
      ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := d + 1) (c, fs)))
  let E_few : (Fin M → SegSample P.m (d + 1)) → Prop := fun ω =>
    (J_good.filter fun j => segIsE3 (ω j) = true).card * 8 < M
  have hsplit : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent Ev ≤
      (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent E_few +
      (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
        (fun ω => M ≤ 8 * (J_good.filter fun j => segIsE3 (ω j) = true).card ∧ Ev ω) := by
    have h1 := (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_or_le E_few
      (fun ω => M ≤ 8 * (J_good.filter fun j => segIsE3 (ω j) = true).card ∧ Ev ω)
    refine le_trans ((multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_mono fun ω hω => ?_) h1
    by_cases hlt : (J_good.filter fun j => segIsE3 (ω j) = true).card * 8 < M
    · exact Or.inl hlt
    · exact Or.inr ⟨by omega, hω⟩
  have hfew_le : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent E_few ≤ Real.exp (-P.q) := by
    let W3 : Fin M → SegSample P.m (d + 1) → Bool := fun j s => decide (j ∈ J_good) && segIsE3 s
    let μ : ℝ := ∑ j : Fin M, (segProbSpace P.hm_pos (d + 1)).probOfEvent (fun s => W3 j s = true)
    have hμ_eq : μ = (J_good.card : ℝ) / 3 := by
      have hterm : ∀ j : Fin M,
          (segProbSpace P.hm_pos (d + 1)).probOfEvent (fun s => W3 j s = true) =
            if j ∈ J_good then (1 / 3 : ℝ) else 0 := by
        intro j
        by_cases hj : j ∈ J_good
        · simp only [W3, hj, decide_true, Bool.true_and, ↓reduceIte]
          exact segProbSpace_isE3 P.hm_pos (d + 1)
        · simp only [W3, hj, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          unfold FinProbSpace.probOfEvent; simp
      simp_rw [μ, hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
    have hch := chernoff_lower_tail (fun _ : Fin M => segProbSpace P.hm_pos (d + 1)) W3 (ε := 1 / 4) (by norm_num)
    have hmono : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent E_few ≤
        (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
          (fun ω => (∑ j : Fin M, if W3 j (ω j) then (1 : ℝ) else 0) ≤ (1 - 1 / 4) * μ) := by
      refine (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_mono fun ω hω => ?_
      have hsum : (∑ j : Fin M, if W3 j (ω j) then (1 : ℝ) else 0) =
          ((J_good.filter fun j => segIsE3 (ω j) = true).card : ℝ) := by
        have hfilt : Finset.univ.filter (fun j : Fin M => W3 j (ω j) = true) =
            J_good.filter (fun j => segIsE3 (ω j) = true) := by ext j; simp [W3]
        rw [← hfilt]; simp
      have hlt_r : ((J_good.filter fun j => segIsE3 (ω j) = true).card : ℝ) * 8 < (M : ℝ) := by exact_mod_cast hω
      rw [hsum, hμ_eq]; linarith
    refine le_trans hmono (le_trans hch (Real.exp_le_exp.mpr ?_))
    have hM_huge : (1000 : ℝ) * P.q ≤ (M : ℝ) := by
      have hk_ge := P.hk_ge; have hq_k := P.hq_le_k
      have hnat : 10000 * P.k ≤ P.m :=
        le_trans (by nlinarith : 10000 * P.k ≤ P.k ^ 2)
          (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) P.hm_ge)
      have hreal : (10000 : ℝ) * (P.k : ℝ) ≤ 10 * (M : ℝ) := by exact_mod_cast le_trans hnat hM
      linarith
    change -((1 / 4 : ℝ) ^ 2 / 2) * μ ≤ -P.q
    rw [hμ_eq]; linarith
  have hmain_le : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
      (fun ω => M ≤ 8 * (J_good.filter fun j => segIsE3 (ω j) = true).card ∧ Ev ω) ≤
      Real.exp (-P.q) := by
    refine multiSeg_cond_e3 P.hm_pos J_good Ev (Real.exp_nonneg _) ?_
    intro J hJsub hM8 ω_out _
    exact case1_e3_slice P hM hε0 hε1 hεM G hdens c fs ht J hM8
      (fun j hj => by
        have hnm : j ∉ M_miss := fun hm => (Finset.mem_sdiff.mp (hJsub hj)).2 (Finset.mem_union_left _ hm)
        by_contra hge; push Not at hge; exact hnm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩))
      (fun j hj p hp => by
        have hnu : j ∉ M_unshat := fun hu => (Finset.mem_sdiff.mp (hJsub hj)).2 (Finset.mem_union_right _ hu)
        by_contra hgt; push Not at hgt; exact hnu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hgt⟩))
      hno3 ω_out
  linarith

end PNP.CELS18Case1Downward
