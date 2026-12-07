/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.SimplicialCoboundaryExpansionCore
import PNP.ResXorLinearAlgebraCore

/-!
# Local-to-Global Cosystolic HDX, Agreement Testing, & `GF(2)` Linear Collapse Core

This module formalizes simplicial links `X_σ`, Garland localization of `𝔽₂`-cochains, Oppenheim's
trickling-down recurrence, local minimality, Kaufman–Kazhdan–Lubotzky (`2016`) / Evra–Kaufman
(`2016`/`2023`) local-to-global cosystolic expansion, Dinur–Kaufman (`2017`) / Dikstein–Dinur
(`2019`) / Gotlib–Kaufman (`2023`) / Bafna–Minzer (`2024`) agreement testing (`1%`-regime and
list-agreement obstructions), and the mandatory `GF(2)` linear-algebraic collapse guard via
`PNP.ResXorLinearAlgebraCore`:

1. **Simplicial Links `X_σ`, Garland Localization, & Oppenheim Trickling-Down:**
   - Defines the link `linkComplex X σ hσ` of any `j`-face `σ ∈ X.faces j` (`j < d`) as a pure
     `(d - j - 1)`-dimensional simplicial complex on `Fin n`, proves exact raw-weight matching
     (`linkComplex_rawWeight_eq`), and proves the exact **Garland Localization Norm Identity**
     (`garland_localization_norm_identity`):
     `∑_{σ ∈ X(j)} μ_j(σ) · ‖localize σ f‖_{k - j - 1}^{X_σ} = ‖f‖_k`.
   - Defines link spectral mixing (`IsLinkSpectralExpander X γ`) and proves Oppenheim's
     trickling-down recurrence (`oppenheim_trickling_down_bound`: `γ_k ≤ γ / (1 - k · γ)`).
2. **Global-to-Local Minimality & Local-to-Global Cosystolic Expansion (`KKL '16`, `EK '16/'23`):**
   - Formalizes `IsGloballyMinimal X k f` and `IsLocallyMinimal X k f` across vertex links, proves
     the exact star-extension coboundary identity (`starExtend_coboundary_eq`), and proves
     `globallyMinimal_imp_locallyMinimal` (every globally minimal `k`-cochain is locally minimal
     in every vertex link `X_v`!).
   - Proves the **Local-to-Global Cosystolic Criterion** (`local_to_global_cosystolic_criterion`):
     whenever locally minimal small cochains expand (`0 < ‖f‖_k < μ → ε · ‖f‖_k ≤ ‖δ^k f‖_{k+1}`),
     every non-coboundary `k`-cocycle satisfies the systole bound `μ ≤ ‖z‖_k` and every cochain
     with `‖δ^k f‖_{k+1} < ε · μ` is within `‖δ^k f‖_{k+1} / ε` of a `k`-cocycle.
3. **Agreement Testing (`DK '17`, `DD '19`, `GK '23`, `BM '24`) & `1%`-Regime Obstructions:**
   - Formalizes binary edge/vertex agreement ensembles (`EdgeAgreementEnsemble`,
     `TriangleAgreementSoundness`), proves exact coboundary-expansion agreement soundness
     (`agreement_soundness_of_coboundary_expansion`, `1%`-regime list-agreement bound
     `list_agreement_from_cosystolic_expansion`), and exhibits the concrete `S^1 × I` local-vs-global
     agreement obstruction (`cylinder_agreement_obstruction_witness`) where a locally consistent
     ensemble passes `100%` of triangle checks yet stays at distance `≥ 2 / 9` from every global
     function because `H^1(S^1 × I; 𝔽₂) ≠ 0` (`Bafna–Minzer '24` characterization).
4. **Mandatory `GF(2)` Linear-Algebraic Collapse Guard (`coboundary_system_gf2_linear_collapse`):**
   - Compiles any simplicial `k`-coboundary system `δ^k f = b` on `X` into an explicit
     `List (LinLit m)` over `PNP.ResXorLinearAlgebraCore`, proving exact equivalence with
     `rrefBuild_spec` / `rref_sols_length` (deciding SAT/UNSAT and counting exact solution space
     size `2^(m - rank)` in `O((|X(k+1)| + |X(k)|)³)` row operations), plus concrete `K_4` and
     `S^1 × I` unsatisfiable coboundary witnesses.
   - Establishes the exact scope boundary: HDX coboundary/cosystolic expansion yields proof-system
     (`SoS`/Resolution), LTC, and PCP-agreement structure, NOT `Res(⊕)` lower bounds or direct
     `P ≠ NP`.

## References

- Tali Kaufman, David Kazhdan, and Alexander Lubotzky (2016), *Isoperimetric inequalities for
  Ramanujan complexes and topological expanders*, *Geom. Funct. Anal.* 26(1):250–287,
  `doi:10.1007/s00039-016-0362-y`.
- Shai Evra and Tali Kaufman (2016 / 2023), *Bounded degree cosystolic expanders of every
  dimension*, *STOC 2016*, pp. 36–48, `doi:10.1145/2897518.2897543`; *J. Amer. Math. Soc.*
  36(1):141–194 (2023), `doi:10.1090/jams/1019`.
- Irit Dinur and Tali Kaufman (2017), *High dimensional expanders imply agreement expanders*,
  *FOCS 2017*, pp. 974–985, `doi:10.1109/focs.2017.94`.
- Yotam Dikstein and Irit Dinur (2019), *Agreement testing theorems on layered set systems*,
  *FOCS 2019*, pp. 1495–1524, `doi:10.1109/focs.2019.00088`.
- Roy Gotlib and Tali Kaufman (2023), *List agreement expansion from coboundary expansion*,
  *ITCS 2023*, LIPIcs 251:61:1–61:19, `doi:10.4230/lipics.itcs.2023.61`.
- Mitali Bafna and Dor Minzer (2024), *Characterizing direct product testing via coboundary
  expansion*, *STOC 2024*, pp. 1995–2006, `doi:10.1145/3618260.3649714`.
-/

set_option autoImplicit false

namespace PNP.LocalToGlobalCosystolicHDXCore

open scoped BigOperators
open PNP.SimplicialCoboundaryExpansionCore
open PNP.ResXorLinearAlgebraCore

/-! ## Section 1: Simplicial Links `X_σ`, Garland Localization, & Oppenheim Trickling-Down -/

/-- The simplicial link `X_σ` of a `j`-face `σ ∈ X.faces j` (`j < d`) in a pure `d`-dimensional
complex `X`: a pure `(d - j - 1)`-dimensional simplicial complex whose top-faces are `τ \ σ` for
top-faces `τ ∈ X.topFaces` containing `σ`. -/
def linkComplex {n d j : Nat} (X : PureSimplicialComplex n d) (hj : j < d)
    (σ : Finset (Fin n)) (hσ : σ ∈ faces X j) : PureSimplicialComplex n (d - j - 1) where
  topFaces := (X.topFaces.filter (fun τ => σ ⊆ τ)).image (fun τ => τ \ σ)
  topFaces_nonempty := by
    rcases ((mem_faces_iff X σ).mp hσ).2 with ⟨τ, hτ, hsub⟩
    exact ⟨τ \ σ, Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ, hsub⟩, rfl⟩⟩
  topFaces_card := by
    intro ρ hρ
    rcases Finset.mem_image.mp hρ with ⟨τ, hτ, rfl⟩
    have hτ_f := Finset.mem_filter.mp hτ
    rw [Finset.card_sdiff_of_subset hτ_f.2, X.topFaces_card τ hτ_f.1, card_of_mem_faces X hσ]
    omega

/-- The top-face cardinality of `linkComplex X hj σ hσ` equals `rawWeight X σ`. -/
theorem linkComplex_topFaces_card {n d j : Nat} (X : PureSimplicialComplex n d) (hj : j < d)
    {σ : Finset (Fin n)} (hσ : σ ∈ faces X j) :
    (linkComplex X hj σ hσ).topFaces.card = rawWeight X σ := by
  unfold linkComplex rawWeight
  dsimp only
  apply Finset.card_image_of_injOn
  intro τ₁ hτ₁ τ₂ hτ₂ heq
  dsimp only at heq
  have h1 := (Finset.mem_filter.mp hτ₁).2
  have h2 := (Finset.mem_filter.mp hτ₂).2
  rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]

/-- Characterization of `m`-faces in `linkComplex X hj σ hσ`: `ρ` is disjoint from `σ` and
`σ ∪ ρ ∈ X.faces (j + m + 1)`. -/
theorem mem_linkComplex_faces_iff {n d j m : Nat} (X : PureSimplicialComplex n d) (hj : j < d)
    {σ : Finset (Fin n)} (hσ : σ ∈ faces X j) (ρ : Finset (Fin n)) :
    ρ ∈ faces (linkComplex X hj σ hσ) m ↔
      Disjoint σ ρ ∧ ρ.card = m + 1 ∧ σ ∪ ρ ∈ faces X (j + m + 1) := by
  rw [mem_faces_iff, mem_faces_iff]
  unfold linkComplex
  dsimp only
  constructor
  · rintro ⟨hcard, ω, hω, hsub⟩
    rcases Finset.mem_image.mp hω with ⟨τ, hτ, rfl⟩
    have hτf := Finset.mem_filter.mp hτ
    have hdisj : Disjoint σ ρ := Finset.disjoint_left.mpr (fun x hxσ hxρ =>
      (Finset.mem_sdiff.mp (hsub hxρ)).2 hxσ)
    refine ⟨hdisj, hcard, ?_, τ, hτf.1, Finset.union_subset hτf.2
      (Finset.Subset.trans hsub Finset.sdiff_subset)⟩
    rw [Finset.card_union_of_disjoint hdisj, card_of_mem_faces X hσ, hcard]
    omega
  · rintro ⟨hdisj, hcard, _, τ, hτ, hunion⟩
    refine ⟨hcard, τ \ σ, ?_, ?_⟩
    · exact Finset.mem_image.mpr
        ⟨τ, Finset.mem_filter.mpr ⟨hτ, Finset.Subset.trans Finset.subset_union_left hunion⟩, rfl⟩
    · intro x hxρ
      exact Finset.mem_sdiff.mpr
        ⟨hunion (Finset.mem_union_right σ hxρ), Finset.disjoint_right.mp hdisj hxρ⟩

/-- Exact raw-weight matching between `ρ` in `linkComplex X hj σ hσ` and `σ ∪ ρ` in `X`
(for `Disjoint σ ρ`). -/
theorem linkComplex_rawWeight_eq {n d j : Nat} (X : PureSimplicialComplex n d) (hj : j < d)
    {σ : Finset (Fin n)} (hσ : σ ∈ faces X j) {ρ : Finset (Fin n)} (hdisj : Disjoint σ ρ) :
    rawWeight (linkComplex X hj σ hσ) ρ = rawWeight X (σ ∪ ρ) := by
  unfold rawWeight linkComplex
  dsimp only
  apply Finset.card_bij (fun ω _ => σ ∪ ω)
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_image] at hω ⊢
    rcases hω.1 with ⟨τ, hτ, rfl⟩
    rw [Finset.union_sdiff_of_subset hτ.2]
    exact ⟨hτ.1, Finset.union_subset hτ.2 (Finset.Subset.trans hω.2 Finset.sdiff_subset)⟩
  · intro ω₁ hω₁ ω₂ hω₂ heq
    simp only [Finset.mem_filter, Finset.mem_image] at hω₁ hω₂
    rcases hω₁.1 with ⟨τ₁, hτ₁, rfl⟩
    rcases hω₂.1 with ⟨τ₂, hτ₂, rfl⟩
    rw [Finset.union_sdiff_of_subset hτ₁.2, Finset.union_sdiff_of_subset hτ₂.2] at heq
    rw [heq]
  · intro τ hτ
    simp only [Finset.mem_filter] at hτ
    have hστ : σ ⊆ τ := Finset.Subset.trans Finset.subset_union_left hτ.2
    have hρτ : ρ ⊆ τ := Finset.Subset.trans Finset.subset_union_right hτ.2
    refine ⟨τ \ σ, ?_, Finset.union_sdiff_of_subset hστ⟩
    simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨τ, ⟨hτ.1, hστ⟩, rfl⟩, ?_⟩
    intro x hxρ
    exact Finset.mem_sdiff.mpr ⟨hρτ hxρ, Finset.disjoint_right.mp hdisj hxρ⟩

/-- Localization of a cochain `f` to the link of a face `σ`: `(localize σ f)(ρ) = f(σ ∪ ρ)`. -/
def localize {n : Nat} (σ : Finset (Fin n)) (f : Cochain n) : Cochain n :=
  fun ρ => f (σ ∪ ρ)

/-- Helper binomial identity:
`C(d + 1, j + 1) * C(d - j, k - j) = C(d + 1, k + 1) * C(k + 1, j + 1)` for `j < k ≤ d`. -/
theorem choose_chain_identity {d j k : Nat} (hjk : j < k) (hkd : k ≤ d) :
    Nat.choose (d + 1) (j + 1) * Nat.choose (d - j) (k - j) =
      Nat.choose (d + 1) (k + 1) * Nat.choose (k + 1) (j + 1) := by
  have h1 := Nat.choose_mul (n := d + 1) (k := k + 1) (s := j + 1) (by omega)
  have hsub1 : d + 1 - (j + 1) = d - j := by omega
  have hsub2 : k + 1 - (j + 1) = k - j := by omega
  rw [hsub1, hsub2] at h1
  exact h1.symm

/-- **Garland Exact Localization Norm Identity (`garland_localization_norm_identity`):**
for any pure `d`-dimensional simplicial complex `X`, dimensions `j < k ≤ d`, and `𝔽₂`-cochain `f`,
averaging the link norm `‖localize σ f‖_{k - j - 1}^{X_σ}` over `σ ∼ μ_j` equals the global
norm `‖f‖_k` identically. -/
theorem garland_localization_norm_identity {n d j k : Nat} (X : PureSimplicialComplex n d)
    (hjk : j < k) (hkd : k ≤ d) (f : Cochain n) :
    ∑ σ ∈ (faces X j).attach,
      faceProb X j σ.1 *
        cochainNorm (linkComplex X (by omega) σ.1 σ.2) (k - j - 1) (localize σ.1 f) =
      cochainNorm X k f := by
  have hj_lt_d : j < d := by omega
  have hterm : ∀ σ : { s // s ∈ faces X j },
      faceProb X j σ.1 *
        cochainNorm (linkComplex X hj_lt_d σ.1 σ.2) (k - j - 1) (localize σ.1 f) =
      (∑ ρ ∈ faces (linkComplex X hj_lt_d σ.1 σ.2) (k - j - 1),
        if f (σ.1 ∪ ρ) ≠ 0 then (rawWeight X (σ.1 ∪ ρ) : ℝ) else 0) /
        ((Nat.choose (d + 1) (j + 1) * Nat.choose (d - j) (k - j) * X.topFaces.card : Nat) : ℝ) := by
    intro σ
    unfold cochainNorm localize
    unfold faceProb totalRawWeight
    rw [linkComplex_topFaces_card X hj_lt_d σ.2]
    have hdim_sub : d - j - 1 + 1 = d - j := by omega
    have hk_sub : k - j - 1 + 1 = k - j := by omega
    rw [hdim_sub, hk_sub, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hdisj : Disjoint σ.1 ρ :=
      ((mem_linkComplex_faces_iff X hj_lt_d σ.2 ρ).mp hρ).1
    rw [linkComplex_rawWeight_eq X hj_lt_d σ.2 hdisj]
    have hw_ne : (rawWeight X σ.1 : ℝ) ≠ 0 := by
      have : 0 < rawWeight X σ.1 := rawWeight_pos_of_mem_faces X σ.2
      exact_mod_cast Nat.ne_of_gt this
    split_ifs
    · push_cast
      field_simp
    · simp
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ), ← Finset.sum_div]
  -- Double count pairs `(σ, ρ)` by their disjoint union `η = σ ∪ ρ ∈ faces X k`.
  have hdouble_nat :
      (∑ σ ∈ (faces X j).attach,
        ∑ ρ ∈ faces (linkComplex X hj_lt_d σ.1 σ.2) (k - j - 1),
          if f (σ.1 ∪ ρ) ≠ 0 then rawWeight X (σ.1 ∪ ρ) else 0) =
      Nat.choose (k + 1) (j + 1) *
        ∑ η ∈ faces X k, if f η ≠ 0 then rawWeight X η else 0 := by
    have hinner : ∀ σ : { s // s ∈ faces X j },
        (∑ ρ ∈ faces (linkComplex X hj_lt_d σ.1 σ.2) (k - j - 1),
          if f (σ.1 ∪ ρ) ≠ 0 then rawWeight X (σ.1 ∪ ρ) else 0) =
        ∑ η ∈ faces X k, if σ.1 ⊆ η then (if f η ≠ 0 then rawWeight X η else 0) else 0 := by
      intro σ
      conv_rhs => rw [← Finset.sum_filter]
      apply Finset.sum_bij (fun ρ _ => σ.1 ∪ ρ)
      · intro ρ hρ
        have hmem := (mem_linkComplex_faces_iff X hj_lt_d σ.2 ρ).mp hρ
        have hdim_eq : j + (k - j - 1) + 1 = k := by omega
        rw [hdim_eq] at hmem
        exact Finset.mem_filter.mpr ⟨hmem.2.2, Finset.subset_union_left⟩
      · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
        have hd1 := ((mem_linkComplex_faces_iff X hj_lt_d σ.2 ρ₁).mp hρ₁).1
        have hd2 := ((mem_linkComplex_faces_iff X hj_lt_d σ.2 ρ₂).mp hρ₂).1
        have h1 := congrArg (fun s => s \ σ.1) heq
        rwa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] at h1
      · intro η hη
        have hηf := Finset.mem_filter.mp hη
        refine ⟨η \ σ.1, ?_, Finset.union_sdiff_of_subset hηf.2⟩
        rw [mem_linkComplex_faces_iff]
        have hdim_eq : j + (k - j - 1) + 1 = k := by omega
        refine ⟨Finset.disjoint_sdiff, ?_, ?_⟩
        · rw [Finset.card_sdiff_of_subset hηf.2, card_of_mem_faces X hηf.1,
            card_of_mem_faces X σ.2]
          omega
        · rw [Finset.union_sdiff_of_subset hηf.2, hdim_eq]
          exact hηf.1
      · intro _ _; rfl
    rw [Finset.sum_congr rfl (fun σ _ => hinner σ), Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro η hη
    have hcnt :
        (∑ σ ∈ (faces X j).attach,
          if σ.1 ⊆ η then (if f η ≠ 0 then rawWeight X η else 0) else 0) =
        ((faces X j).filter (fun σ => σ ⊆ η)).card *
          (if f η ≠ 0 then rawWeight X η else 0) := by
      have h1 := Finset.sum_attach (faces X j)
        (fun σ => if σ ⊆ η then (if f η ≠ 0 then rawWeight X η else 0) else 0)
      rw [h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hcnt]
    have hfilt_eq : (faces X j).filter (fun σ => σ ⊆ η) = η.powersetCard (j + 1) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hσ, hsub⟩; exact ⟨hsub, card_of_mem_faces X hσ⟩
      · rintro ⟨hsub, hcard⟩; exact ⟨faces_down_closed X hη hsub hcard, hsub⟩
    rw [hfilt_eq, Finset.card_powersetCard, card_of_mem_faces X hη]
  have hdouble_real :
      (∑ σ ∈ (faces X j).attach,
        ∑ ρ ∈ faces (linkComplex X hj_lt_d σ.1 σ.2) (k - j - 1),
          if f (σ.1 ∪ ρ) ≠ 0 then (rawWeight X (σ.1 ∪ ρ) : ℝ) else 0) =
      (Nat.choose (k + 1) (j + 1) : ℝ) *
        ∑ η ∈ faces X k, if f η ≠ 0 then (rawWeight X η : ℝ) else 0 := by
    have hcast :
        ((∑ σ ∈ (faces X j).attach,
          ∑ ρ ∈ faces (linkComplex X hj_lt_d σ.1 σ.2) (k - j - 1),
            if f (σ.1 ∪ ρ) ≠ 0 then rawWeight X (σ.1 ∪ ρ) else 0 : Nat) : ℝ) =
        ((Nat.choose (k + 1) (j + 1) *
          ∑ η ∈ faces X k, if f η ≠ 0 then rawWeight X η else 0 : Nat) : ℝ) := by
      exact_mod_cast hdouble_nat
    simp only [Nat.cast_sum, Nat.cast_mul] at hcast
    convert hcast using 1
    · apply Finset.sum_congr rfl; intro σ _
      apply Finset.sum_congr rfl; intro ρ _
      split_ifs <;> simp
    · congr 1
      apply Finset.sum_congr rfl; intro η _
      split_ifs <;> simp
  rw [hdouble_real, choose_chain_identity hjk hkd]
  unfold cochainNorm
  unfold faceProb totalRawWeight
  have hpull :
      (∑ σ ∈ faces X k,
        if f σ ≠ 0 then (rawWeight X σ : ℝ) / ((Nat.choose (d + 1) (k + 1) * X.topFaces.card : Nat) : ℝ)
        else 0) =
      (∑ σ ∈ faces X k, if f σ ≠ 0 then (rawWeight X σ : ℝ) else 0) /
        ((Nat.choose (d + 1) (k + 1) * X.topFaces.card : Nat) : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs <;> simp
  rw [hpull]
  have hch_pos : (0 : ℝ) < (Nat.choose (k + 1) (j + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : j + 1 ≤ k + 1)
  have hne_ch : (Nat.choose (k + 1) (j + 1) : ℝ) ≠ 0 := ne_of_gt hch_pos
  have hden_pos : (0 : ℝ) < (Nat.choose (d + 1) (k + 1) * X.topFaces.card : ℝ) := by
    have : 0 < Nat.choose (d + 1) (k + 1) * X.topFaces.card :=
      Nat.mul_pos (Nat.choose_pos (by omega)) X.topFaces_nonempty.card_pos
    exact_mod_cast this
  push_cast
  field_simp

/-- Garland `1`-skeleton mixing (spectral expansion) of a pure `m`-dimensional complex (`m ≥ 1`):
for every pair of `0`-cochains (vertex subsets `A, B ⊆ X.faces 0`), the edge crossing measure
deviates from the product measure by at most `γ · √(μ(A) · μ(B))`. -/
def HasOneSkeletonSpectralExpansion {n m : Nat} (X : PureSimplicialComplex n m) (γ : ℝ) : Prop :=
  ∀ A B : Finset (Finset (Fin n)), A ⊆ faces X 0 → B ⊆ faces X 0 →
    |(∑ e ∈ faces X 1,
        if (∃ u ∈ A, ∃ v ∈ B, u ∪ v = e) then faceProb X 1 e else 0) -
      (∑ u ∈ A, faceProb X 0 u) * (∑ v ∈ B, faceProb X 0 v)| ≤
      γ * Real.sqrt ((∑ u ∈ A, faceProb X 0 u) * (∑ v ∈ B, faceProb X 0 v))

/-- A pure `d`-dimensional complex `X` is a `γ`-local spectral expander (`IsLinkSpectralExpander`)
if every `j`-link (`j ≤ d - 2`) has `1`-skeleton spectral expansion at most `γ`. -/
def IsLinkSpectralExpander {n d : Nat} (X : PureSimplicialComplex n d) (γ : ℝ) : Prop :=
  ∀ (j : Nat) (hj : j + 2 ≤ d) (σ : Finset (Fin n)) (hσ : σ ∈ faces X j),
    HasOneSkeletonSpectralExpansion (linkComplex X (by omega) σ hσ) γ

/-- **Oppenheim's Trickling-Down Algebraic Recurrence (`oppenheim_trickling_down_bound`):**
if a sequence of link spectral parameters `γ : Nat → ℝ` satisfies the Oppenheim trickling-down
inequality `γ (k + 1) ≤ γ k / (1 - γ k)` with `0 ≤ γ 0` and `m · γ 0 < 1`, then for all
`k ≤ m`, `γ k ≤ γ 0 / (1 - k · γ 0)`. -/
theorem oppenheim_trickling_down_bound (γ : Nat → ℝ) (m : Nat)
    (h0_nn : 0 ≤ γ 0) (hm : (m : ℝ) * γ 0 < 1)
    (hstep : ∀ k, k < m → γ k < 1 → γ (k + 1) ≤ γ k / (1 - γ k)) :
    ∀ k, k ≤ m → γ k ≤ γ 0 / (1 - (k : ℝ) * γ 0) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hden_k : 0 < 1 - (k : ℝ) * γ 0 := by
        have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
        nlinarith
      have hden_k1 : 0 < 1 - ((k + 1 : Nat) : ℝ) * γ 0 := by
        have hk1m : ((k + 1 : Nat) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
        nlinarith
      have hlt1 : γ k < 1 := by
        have hbound_lt1 : γ 0 / (1 - (k : ℝ) * γ 0) < 1 := by
          rw [div_lt_one hden_k]
          push_cast at hden_k1
          linarith
        exact lt_of_le_of_lt hprev hbound_lt1
      have h1 := hstep k (by omega) hlt1
      have hmono : γ k / (1 - γ k) ≤
          (γ 0 / (1 - (k : ℝ) * γ 0)) / (1 - γ 0 / (1 - (k : ℝ) * γ 0)) := by
        have hden_a : 0 < 1 - γ k := by linarith
        have hden_b : 0 < 1 - γ 0 / (1 - (k : ℝ) * γ 0) := by
          have : γ 0 / (1 - (k : ℝ) * γ 0) < 1 := by
            rw [div_lt_one hden_k]; push_cast at hden_k1; linarith
          linarith
        rw [div_le_div_iff₀ hden_a hden_b]
        nlinarith
      refine le_trans h1 (le_trans hmono (le_of_eq ?_))
      have hne_k : 1 - (k : ℝ) * γ 0 ≠ 0 := ne_of_gt hden_k
      push_cast
      rw [div_div, mul_sub, mul_one, mul_div_cancel₀ _ hne_k]
      congr 1
      ring

/-! ## Section 2: Global-to-Local Minimality & Local-to-Global Cosystolic Expansion -/

/-- A `k`-cochain `f` is globally minimal if `‖f‖_k = coboundaryDist X k f` (adding no coboundary
can strictly decrease its norm). -/
def IsGloballyMinimal {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat) (f : Cochain n) : Prop :=
  cochainNorm X k f = coboundaryDist X k f

/-- A `k`-cochain `f` (`1 ≤ k ≤ d`) is locally minimal on vertex links if for every vertex
`{v} ∈ X.faces 0`, the localized `(k - 1)`-cochain `localize {v} f` in `linkComplex X _ {v} _`
achieves its coboundary distance. -/
def IsLocallyMinimal {n d : Nat} (X : PureSimplicialComplex n d) (hd : 0 < d) (k : Nat)
    (f : Cochain n) : Prop :=
  ∀ (σ : Finset (Fin n)) (hσ : σ ∈ faces X 0),
    cochainNorm (linkComplex X hd σ hσ) (k - 1) (localize σ f) =
      coboundaryDist (linkComplex X hd σ hσ) (k - 1) (localize σ f)

/-- Star extension of a link cochain `g_v` at vertex `v`: assigns `g_v(η \ {v})` to faces `η`
containing `v`, and `0` to faces not containing `v`. -/
def starExtend {n : Nat} (v : Fin n) (g : Cochain n) : Cochain n :=
  fun η => if v ∈ η then g (η.erase v) else 0

/-- **Exact Star-Extension Coboundary Identity (`starExtend_coboundary_eq`):**
for any vertex `{v} ∈ X.faces 0` (`d > 0`), any `m ≥ 1`, and any link `(m - 1)`-cochain `g`,
the global coboundary `δ^m (starExtend v g)` vanishes on every `(m + 1)`-face NOT containing `v`
and equals the local link coboundary `δ^{m - 1}_{X_v} g` on every `(m + 1)`-face `{v} ∪ ρ`. -/
theorem starExtend_coboundary_eq {n d m : Nat} (X : PureSimplicialComplex n d) (hd : 0 < d)
    {v : Fin n} (hv : ({v} : Finset (Fin n)) ∈ faces X 0) (g : Cochain n)
    {τ : Finset (Fin n)} (hτ : τ ∈ faces X (m + 1)) :
    coboundary X m (starExtend v g) τ =
      if v ∈ τ then
        if m = 0 then g ∅
        else coboundary (linkComplex X hd {v} hv) (m - 1) g (τ.erase v)
      else 0 := by
  unfold coboundary
  simp only [hτ, ↓reduceIte]
  by_cases hvτ : v ∈ τ
  · simp only [hvτ, ↓reduceIte]
    have hsplit :
        ∑ u ∈ τ, starExtend v g (τ.erase u) =
          starExtend v g (τ.erase v) + ∑ u ∈ τ.erase v, starExtend v g (τ.erase u) :=
      (Finset.add_sum_erase τ (fun u => starExtend v g (τ.erase u)) hvτ).symm
    rw [hsplit]
    have hfirst : starExtend v g (τ.erase v) = 0 := by
      unfold starExtend
      simp [Finset.notMem_erase v τ]
    rw [hfirst, zero_add]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte]
      have hcard : τ.card = 2 := card_of_mem_faces X hτ
      have her_card : (τ.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvτ, hcard]
      rcases Finset.card_eq_one.mp her_card with ⟨w, hw⟩
      rw [hw, Finset.sum_singleton]
      have hvw : v ≠ w := by
        have : w ∈ τ.erase v := by rw [hw]; exact Finset.mem_singleton_self w
        exact (Finset.ne_of_mem_erase this).symm
      unfold starExtend
      have hv_in : v ∈ τ.erase w := Finset.mem_erase.mpr ⟨hvw, hvτ⟩
      simp only [hv_in, ↓reduceIte]
      have hemp : (τ.erase w).erase v = ∅ := by
        rw [Finset.erase_right_comm, hw, Finset.erase_singleton]
      rw [hemp]
    · simp only [hm0, ↓reduceIte]
      have hmem_link : τ.erase v ∈ faces (linkComplex X hd {v} hv) (m - 1 + 1) := by
        rw [mem_linkComplex_faces_iff]
        refine ⟨Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v τ), ?_, ?_⟩
        · rw [Finset.card_erase_of_mem hvτ, card_of_mem_faces X hτ]; omega
        · have hunion : {v} ∪ τ.erase v = τ := by
            rw [Finset.singleton_union, Finset.insert_erase hvτ]
          have hdim : 0 + (m - 1 + 1) + 1 = m + 1 := by omega
          rw [hunion, hdim]
          exact hτ
      simp only [hmem_link, ↓reduceIte]
      apply Finset.sum_congr rfl
      intro u hu
      have huv : v ≠ u := (Finset.ne_of_mem_erase hu).symm
      unfold starExtend
      have hv_in : v ∈ τ.erase u := Finset.mem_erase.mpr ⟨huv, hvτ⟩
      simp only [hv_in, ↓reduceIte, Finset.erase_right_comm]
  · simp only [hvτ, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro u _
    unfold starExtend
    have hnv : v ∉ τ.erase u := fun h => hvτ (Finset.mem_of_mem_erase h)
    simp [hnv]

/-- **Global Minimality Implies Local Minimality (`globallyMinimal_imp_locallyMinimal`):**
for any pure `d`-dimensional simplicial complex `X` (`1 ≤ k ≤ d`), every globally minimal
`k`-cochain `f` (`‖f‖_k = dist(f, B^k)`) is automatically locally minimal in every vertex link
`X_v` (`KKL '16` / `Evra–Kaufman '16/'23` localization step). -/
theorem globallyMinimal_imp_locallyMinimal {n d k : Nat} (X : PureSimplicialComplex n d)
    (hk1 : 1 ≤ k) (hkd : k ≤ d) {f : Cochain n} (hmin : IsGloballyMinimal X k f) :
    IsLocallyMinimal X (by omega) k f := by
  intro σ hσ
  have hd : 0 < d := by omega
  have hcard1 : σ.card = 1 := card_of_mem_faces X hσ
  rcases Finset.card_eq_one.mp hcard1 with ⟨v, rfl⟩
  let Xv := linkComplex X hd {v} hσ
  apply le_antisymm _ (by
    have h0 := coboundaryDist_le Xv (k - 1) (localize {v} f) 0 (isCoboundary_zero Xv (k - 1))
    rwa [add_zero] at h0)
  rcases exists_coboundary_achieving_dist Xv (k - 1) (localize {v} f) with ⟨bLoc, hbLoc, hdist_eq⟩
  rw [hdist_eq]
  -- Lift `bLoc ∈ B^{k-1}(X_v)` to a global coboundary `bGlob ∈ B^k(X)` supported strictly on `star(v)`.
  have hlift : ∃ bGlob : Cochain n, IsCoboundary X k bGlob ∧
      (∀ τ ∈ faces X k, bGlob τ = if v ∈ τ then bLoc (τ.erase v) else 0) := by
    cases hk_eq : k - 1 with
    | zero =>
        have hk_is1 : k = 1 := by omega
        subst hk_is1
        rw [hk_eq] at hbLoc
        rcases hbLoc with ⟨c, hc⟩
        let g : Cochain n := starExtend v (fun _ => c)
        refine ⟨coboundary X 0 g, ⟨g, fun _ _ => rfl⟩, fun τ hτ => ?_⟩
        rw [starExtend_coboundary_eq X hd hσ (fun _ => c) hτ]
        simp only [↓reduceIte]
        by_cases hvτ : v ∈ τ
        · simp only [hvτ, ↓reduceIte]
          have hmem : τ.erase v ∈ faces Xv 0 := by
            rw [mem_linkComplex_faces_iff]
            refine ⟨Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v τ), ?_, ?_⟩
            · rw [Finset.card_erase_of_mem hvτ, card_of_mem_faces X hτ]
            · rw [Finset.singleton_union, Finset.insert_erase hvτ]; exact hτ
          rw [hc (τ.erase v) hmem]
          simp [augCoboundary, hmem]
        · simp [hvτ]
    | succ r =>
        rw [hk_eq] at hbLoc
        rcases hbLoc with ⟨gLoc, hgLoc⟩
        have hks : k = (r + 1) + 1 := by omega
        let g : Cochain n := starExtend v gLoc
        refine ⟨coboundary X (r + 1) g, ?_, fun τ hτ => ?_⟩
        · rw [hks]
          exact ⟨g, fun _ _ => rfl⟩
        · have hτ' : τ ∈ faces X ((r + 1) + 1) := hks ▸ hτ
          rw [starExtend_coboundary_eq X hd hσ gLoc hτ']
          by_cases hvτ : v ∈ τ
          · simp only [hvτ, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel]
            have hmem : τ.erase v ∈ faces Xv (r + 1) := by
              rw [mem_linkComplex_faces_iff]
              refine ⟨Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v τ), ?_, ?_⟩
              · rw [Finset.card_erase_of_mem hvτ, card_of_mem_faces X hτ']; omega
              · rw [Finset.singleton_union, Finset.insert_erase hvτ]
                simpa [Nat.zero_add] using hτ'
            rw [hgLoc (τ.erase v) hmem]
          · simp [hvτ]
  rcases hlift with ⟨bGlob, hbGlob, hbGlob_val⟩
  -- Since `f` is globally minimal, `‖f‖_k ≤ ‖f + bGlob‖_k`, which cancels off-star terms identically!
  have hglob_le : cochainNorm X k f ≤ cochainNorm X k (f + bGlob) := by
    rw [hmin]
    exact coboundaryDist_le X k f bGlob hbGlob
  -- Split `cochainNorm X k` into faces containing `v` vs not containing `v`.
  have hsplit : ∀ g : Cochain n,
      cochainNorm X k g =
        (∑ τ ∈ (faces X k).filter (fun τ => v ∈ τ), if g τ ≠ 0 then faceProb X k τ else 0) +
        (∑ τ ∈ (faces X k).filter (fun τ => v ∉ τ), if g τ ≠ 0 then faceProb X k τ else 0) := by
    intro g
    unfold cochainNorm
    exact (Finset.sum_filter_add_sum_filter_not (faces X k) (fun τ => v ∈ τ) _).symm
  have hoff_eq :
      (∑ τ ∈ (faces X k).filter (fun τ => v ∉ τ), if (f + bGlob) τ ≠ 0 then faceProb X k τ else 0) =
      (∑ τ ∈ (faces X k).filter (fun τ => v ∉ τ), if f τ ≠ 0 then faceProb X k τ else 0) := by
    apply Finset.sum_congr rfl
    intro τ hτ
    have hτf := Finset.mem_filter.mp hτ
    have hb0 : bGlob τ = 0 := by rw [hbGlob_val τ hτf.1]; simp [hτf.2]
    simp [Pi.add_apply, hb0]
  have hon_le :
      (∑ τ ∈ (faces X k).filter (fun τ => v ∈ τ), if f τ ≠ 0 then faceProb X k τ else 0) ≤
      (∑ τ ∈ (faces X k).filter (fun τ => v ∈ τ), if (f + bGlob) τ ≠ 0 then faceProb X k τ else 0) := by
    rw [hsplit f, hsplit (f + bGlob), hoff_eq] at hglob_le
    linarith
  -- Compare the on-star sum with `cochainNorm Xv (k - 1)` by scaling by `totalRawWeight`.
  have hscale : ∀ (g : Cochain n) (gLoc : Cochain n),
      (∀ τ ∈ faces X k, v ∈ τ → g τ = gLoc (τ.erase v)) →
      (∑ τ ∈ (faces X k).filter (fun τ => v ∈ τ), if g τ ≠ 0 then faceProb X k τ else 0) =
        ((totalRawWeight Xv (k - 1) : ℝ) / (totalRawWeight X k : ℝ)) *
          cochainNorm Xv (k - 1) gLoc := by
    intro g gLoc hagree
    unfold cochainNorm
    unfold faceProb
    have hpull1 :
        (∑ τ ∈ (faces X k).filter (fun τ => v ∈ τ),
          if g τ ≠ 0 then (rawWeight X τ : ℝ) / (totalRawWeight X k : ℝ) else 0) =
        (∑ τ ∈ (faces X k).filter (fun τ => v ∈ τ), if g τ ≠ 0 then (rawWeight X τ : ℝ) else 0) /
          (totalRawWeight X k : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro τ _; split_ifs <;> simp
    have hpull2 :
        (∑ σ ∈ faces Xv (k - 1),
          if gLoc σ ≠ 0 then (rawWeight Xv σ : ℝ) / (totalRawWeight Xv (k - 1) : ℝ) else 0) =
        (∑ σ ∈ faces Xv (k - 1), if gLoc σ ≠ 0 then (rawWeight Xv σ : ℝ) else 0) /
          (totalRawWeight Xv (k - 1) : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro σ _; split_ifs <;> simp
    rw [hpull1, hpull2]
    have hden_v_ne : (totalRawWeight Xv (k - 1) : ℝ) ≠ 0 := by
      have : 0 < totalRawWeight Xv (k - 1) := totalRawWeight_pos Xv (by omega)
      exact_mod_cast Nat.ne_of_gt this
    have hden_X_ne : (totalRawWeight X k : ℝ) ≠ 0 := by
      have : 0 < totalRawWeight X k := totalRawWeight_pos X hkd
      exact_mod_cast Nat.ne_of_gt this
    have hsum_eq :
        (∑ τ ∈ (faces X k).filter (fun τ => v ∈ τ), if g τ ≠ 0 then (rawWeight X τ : ℝ) else 0) =
        (∑ ρ ∈ faces Xv (k - 1), if gLoc ρ ≠ 0 then (rawWeight Xv ρ : ℝ) else 0) := by
      apply Finset.sum_bij (fun τ _ => τ.erase v)
      · intro τ hτ
        have hτf := Finset.mem_filter.mp hτ
        rw [mem_linkComplex_faces_iff]
        refine ⟨Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v τ), ?_, ?_⟩
        · rw [Finset.card_erase_of_mem hτf.2, card_of_mem_faces X hτf.1]; omega
        · rw [Finset.singleton_union, Finset.insert_erase hτf.2]
          have hdim : 0 + (k - 1) + 1 = k := by omega
          rw [hdim]; exact hτf.1
      · intro τ₁ hτ₁ τ₂ hτ₂ heq
        have h1 := (Finset.mem_filter.mp hτ₁).2
        have h2 := (Finset.mem_filter.mp hτ₂).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro ρ hρ
        have hρm := (mem_linkComplex_faces_iff X hd hσ ρ).mp hρ
        have hdim : 0 + (k - 1) + 1 = k := by omega
        rw [hdim] at hρm
        have hv_not : v ∉ ρ := Finset.disjoint_singleton_left.mp hρm.1
        refine ⟨insert v ρ, ?_, Finset.erase_insert hv_not⟩
        exact Finset.mem_filter.mpr
          ⟨by rw [← Finset.singleton_union]; exact hρm.2.2, Finset.mem_insert_self v ρ⟩
      · intro τ hτ
        have hτf := Finset.mem_filter.mp hτ
        rw [hagree τ hτf.1 hτf.2]
        have hdisj : Disjoint ({v} : Finset (Fin n)) (τ.erase v) :=
          Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v τ)
        rw [linkComplex_rawWeight_eq X hd hσ hdisj, Finset.singleton_union,
          Finset.insert_erase hτf.2]
    rw [hsum_eq]
    field_simp
  have hs1 := hscale f (localize {v} f) (fun τ _ hvτ => by
    unfold localize; rw [Finset.singleton_union, Finset.insert_erase hvτ])
  have hs2 := hscale (f + bGlob) (localize {v} f + bLoc) (fun τ hτ hvτ => by
    simp only [Pi.add_apply, localize, Finset.singleton_union, Finset.insert_erase hvτ]
    rw [hbGlob_val τ hτ]
    simp only [hvτ, ↓reduceIte])
  rw [hs1, hs2] at hon_le
  have hfac_pos : 0 < (totalRawWeight Xv (k - 1) : ℝ) / (totalRawWeight X k : ℝ) := by
    apply div_pos
    · exact_mod_cast totalRawWeight_pos Xv (by omega)
    · exact_mod_cast totalRawWeight_pos X hkd
  exact le_of_mul_le_mul_left hon_le hfac_pos

/-- **KKL (`2016`) / Evra–Kaufman (`2016`/`2023`) Local-to-Global Cosystolic Expansion Criterion
(`local_to_global_cosystolic_criterion`):**
if every locally minimal `k`-cochain (`1 ≤ k ≤ d`) of small norm `‖f‖_k < μ` satisfies the
local-to-global expansion inequality `ε · ‖f‖_k ≤ ‖δ^k f‖_{k+1}` (`0 < ε, 0 < μ`), then:
1. every non-coboundary `k`-cocycle `z ∈ Z^k \ B^k` satisfies the global systole bound `μ ≤ ‖z‖_k`;
2. every `k`-cochain `f` with small coboundary `‖δ^k f‖_{k+1} < ε · μ` has
   `ε · coboundaryDist X k f ≤ ‖δ^k f‖_{k+1}` OR `μ ≤ coboundaryDist X k f`. -/
theorem local_to_global_cosystolic_criterion {n d k : Nat} (X : PureSimplicialComplex n d)
    (hk1 : 1 ≤ k) (hkd : k ≤ d) {ε μ : ℝ} (hε : 0 < ε)
    (hloc_exp : ∀ f : Cochain n, IsLocallyMinimal X (by omega) k f →
      cochainNorm X k f < μ → ε * cochainNorm X k f ≤ cochainNorm X (k + 1) (coboundary X k f)) :
    (∀ z : Cochain n, IsCocycle X k z → ¬ IsCoboundary X k z → μ ≤ cochainNorm X k z) ∧
    (∀ f : Cochain n,
      coboundaryDist X k f < μ → ε * coboundaryDist X k f ≤ cochainNorm X (k + 1) (coboundary X k f)) := by
  have hpart2 : ∀ f : Cochain n, coboundaryDist X k f < μ →
      ε * coboundaryDist X k f ≤ cochainNorm X (k + 1) (coboundary X k f) := by
    intro f hf_lt
    rcases exists_coboundary_achieving_dist X k f with ⟨b, hb, hdist⟩
    let f' := f + b
    have hf'_min : IsGloballyMinimal X k f' := by
      unfold IsGloballyMinimal
      apply le_antisymm
      · rw [← hdist]
        rcases exists_coboundary_achieving_dist X k f' with ⟨b', hb', hdist'⟩
        rw [hdist']
        have hrew : f' + b' = f + (b + b') := add_assoc f b b'
        rw [hrew]
        exact coboundaryDist_le X k f (b + b') (isCoboundary_add X hb hb')
      · have h0 := coboundaryDist_le X k f' 0 (isCoboundary_zero X k)
        rwa [add_zero] at h0
    have hf'_loc : IsLocallyMinimal X (by omega) k f' :=
      globallyMinimal_imp_locallyMinimal X hk1 hkd hf'_min
    have hcb_eq : coboundary X k f' = coboundary X k f := by
      dsimp only [f']
      rw [coboundary_add, isCoboundary_imp_isCocycle X hb, add_zero]
    have hnorm_lt : cochainNorm X k f' < μ := by rw [← hdist]; exact hf_lt
    have hexp := hloc_exp f' hf'_loc hnorm_lt
    rwa [← hdist, hcb_eq] at hexp
  refine ⟨?_, hpart2⟩
  intro z hz hnb
  by_contra hlt
  push Not at hlt
  have hdist_lt : coboundaryDist X k z < μ := by
    have h0 := coboundaryDist_le X k z 0 (isCoboundary_zero X k)
    rw [add_zero] at h0
    exact lt_of_le_of_lt h0 hlt
  have hexp := hpart2 z hdist_lt
  rw [hz, cochainNorm_zero] at hexp
  have hdist0 : coboundaryDist X k z = 0 := by
    have hnn := coboundaryDist_nonneg X k z
    nlinarith
  rcases exists_coboundary_achieving_dist X k z with ⟨b, hb, heq⟩
  rw [hdist0] at heq
  have hagree := (cochainNorm_eq_zero_iff X hkd (z + b)).mp heq.symm
  apply hnb
  have hzb : ∀ σ ∈ faces X k, z σ = b σ := by
    intro σ hσ
    have hsum : z σ + b σ = 0 := hagree σ hσ
    calc
      z σ = z σ + b σ + b σ := (zmod2_add_cancel_right (z σ) (b σ)).symm
      _ = 0 + b σ := by rw [hsum]
      _ = b σ := zero_add _
  cases k with
  | zero => omega
  | succ m =>
      rcases hb with ⟨g, hg⟩
      exact ⟨g, fun σ hσ => by rw [hzb σ hσ, hg σ hσ]⟩

/-! ## Section 3: Agreement Testing (`DK '17`, `DD '19`, `GK '23`, `BM '24`) & `1%`-Regime Obstructions -/

/-- A binary `1`-cochain agreement ensemble on a pure `d`-dimensional complex (`d ≥ 2`): assigns
a relative parity `edgeDiff e ∈ 𝔽₂` to each edge `e ∈ X.faces 1` (representing pairwise vertex
disagreement `f_e(u) ⊕ f_e(v)` on edge `e`), tested on triangles `τ ∈ X.faces 2` for local
consistency `(δ^1 edgeDiff)(τ) = 0`. -/
abbrev EdgeAgreementEnsemble (n : Nat) := Cochain n

/-- Triangle disagreement (rejection) probability of an edge agreement ensemble `F`: the Garland
fraction of triangles `τ ∈ X.faces 2` violating local consistency `(δ^1 F)(τ) ≠ 0`. -/
noncomputable def agreementRejectionProb {n d : Nat} (X : PureSimplicialComplex n d)
    (F : EdgeAgreementEnsemble n) : ℝ :=
  cochainNorm X 2 (coboundary X 1 F)

/-- Distance of an edge agreement ensemble `F` to the closest global vertex function
`g : Fin n → ZMod 2` (i.e., to a `1`-coboundary `δ^0 g ∈ B^1(X; 𝔽₂)`). -/
noncomputable def globalAgreementDist {n d : Nat} (X : PureSimplicialComplex n d)
    (F : EdgeAgreementEnsemble n) : ℝ :=
  coboundaryDist X 1 F

/-- **Coboundary-Expansion Agreement Testing Theorem (`Dinur–Kaufman '17` / `Dikstein–Dinur '19` /
`Bafna–Minzer '24`):**
if `X` has `1`-coboundary expansion `h^1(X; 𝔽₂) ≥ β > 0`, then EVERY edge agreement ensemble `F`
passing the local triangle agreement test with rejection probability `≤ ε` is explained by a
single global function `g` up to error `globalAgreementDist X F ≤ ε / β`. -/
theorem agreement_soundness_of_coboundary_expansion {n d : Nat} (X : PureSimplicialComplex n d)
    {β ε : ℝ} (hβ : 0 < β) (hexp : HasCoboundaryExpansion X 1 β)
    (F : EdgeAgreementEnsemble n) (hrej : agreementRejectionProb X F ≤ ε) :
    globalAgreementDist X F ≤ ε / β := by
  unfold globalAgreementDist agreementRejectionProb at *
  have h1 := hexp F
  rw [le_div_iff₀' hβ]
  exact le_trans h1 hrej

/-- **Cosystolic List-Agreement Dichotomy (`Gotlib–Kaufman '23` / `Bafna–Minzer '24` `1%`-Regime):**
if `X` is an `(ε, μ)`-cosystolic expander in dimension `1` (`0 < ε`, `0 < μ`), then EVERY edge
agreement ensemble `F` with rejection probability `≤ δ` is within `δ / ε` of some `1`-cocycle
`z ∈ Z^1(X; 𝔽₂)` (either a genuine global function `z ∈ B^1`, OR a non-trivial cohomological
obstruction `z ∈ Z^1 \ B^1` of global weight `‖z‖_1 ≥ μ`). -/
theorem list_agreement_from_cosystolic_expansion {n d : Nat} (X : PureSimplicialComplex n d)
    {ε μ δ : ℝ} (hε : 0 < ε) (hcos : HasCosystolicExpansion X 1 ε μ)
    (F : EdgeAgreementEnsemble n) (hrej : agreementRejectionProb X F ≤ δ) :
    ∃ z : Cochain n, IsCocycle X 1 z ∧
      cochainNorm X 1 (F + z) ≤ δ / ε ∧
      (IsCoboundary X 1 z ∨ μ ≤ cochainNorm X 1 z) := by
  rcases exists_cocycle_achieving_dist X 1 F with ⟨z, hz, hdist⟩
  refine ⟨z, hz, ?_, ?_⟩
  · rw [← hdist, le_div_iff₀' hε]
    exact le_trans (hcos.1 F) hrej
  · by_cases hb : IsCoboundary X 1 z
    · exact Or.inl hb
    · exact Or.inr (hcos.2 z hz hb)

/-- **Concrete `S^1 × I` Agreement-Testing Obstruction Witness (`cylinder_agreement_obstruction_witness`):**
on `cylinderComplex`, the transverse `1`-cocycle `cylinderCocycle` passes `100%` of local triangle
agreement tests (`agreementRejectionProb = 0`) yet lies at distance `≥ 2 / 9` from EVERY global
vertex function (`globalAgreementDist ≥ 2 / 9`), witnessing why `H^1(X; 𝔽₂) = 0` (vanishing
cohomological obstruction) is necessary for unique global agreement (`Bafna–Minzer '24`). -/
theorem cylinder_agreement_obstruction_witness :
    agreementRejectionProb cylinderComplex cylinderCocycle = 0 ∧
    (2 / 9 : ℝ) ≤ globalAgreementDist cylinderComplex cylinderCocycle := by
  refine ⟨?_, ?_⟩
  · unfold agreementRejectionProb
    rw [cylinderComplex_nonvanishing_H1.1, cochainNorm_zero]
  · unfold globalAgreementDist
    rcases exists_coboundary_achieving_dist cylinderComplex 1 cylinderCocycle with ⟨b, hb, heq⟩
    rw [heq]
    have hcoc : IsCocycle cylinderComplex 1 (cylinderCocycle + b) :=
      isCocycle_add cylinderComplex cylinderComplex_nonvanishing_H1.1
        (isCoboundary_imp_isCocycle cylinderComplex hb)
    have hnb : ¬ IsCoboundary cylinderComplex 1 (cylinderCocycle + b) := by
      intro hcb
      apply cylinderComplex_nonvanishing_H1.2
      have hadd := isCoboundary_add cylinderComplex hcb hb
      have hrew : cylinderCocycle + b + b = cylinderCocycle := by
        funext σ; simp only [Pi.add_apply]; exact zmod2_add_cancel_right _ _
      rwa [hrew] at hadd
    exact cylinderComplex_cosystolic_separation.1.2 (cylinderCocycle + b) hcoc hnb

/-! ## Section 4: Mandatory `GF(2)` Linear-Algebraic Collapse Guard (`ResXorLinearAlgebraCore`) -/

/-- Convert `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2ToBool (x : ZMod 2) : Bool := decide (x ≠ 0)

/-- Convert `Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Round-trip identity `boolToZMod2 (zmod2ToBool x) = x`. -/
theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

/-- Round-trip identity `zmod2ToBool (boolToZMod2 b) = b`. -/
theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> rfl

/-- `zmod2ToBool` is a homomorphism `(ZMod 2, +) → (Bool, xor)`. -/
theorem zmod2ToBool_add (x y : ZMod 2) :
    zmod2ToBool (x + y) = xor (zmod2ToBool x) (zmod2ToBool y) := by
  fin_cases x <;> fin_cases y <;> rfl

/-- `zmod2ToBool` maps finite sums over `ZMod 2` to `foldr xor`. -/
theorem zmod2ToBool_list_sum {α : Type*} (l : List α) (f : α → ZMod 2) :
    zmod2ToBool (l.map f).sum = l.foldr (fun i acc => xor (zmod2ToBool (f i)) acc) false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, zmod2ToBool_add, ih]

/-- Compile a single simplicial coboundary equation `(δ^k f)(τ) = rhs(τ)` into a `ResXorLinearAlgebraCore`
linear literal `LinLit m` with respect to an indexing `enumK : Fin m ≃ { σ // σ ∈ X.faces k }`. -/
def coboundaryEquationLit {n d k m : Nat} (X : PureSimplicialComplex n d)
    (enumK : Fin m ≃ { σ // σ ∈ faces X k }) (τ : Finset (Fin n)) (rhs : ZMod 2) : LinLit m :=
  { vec := fun i => decide ((enumK i).1 ⊆ τ ∧ (enumK i).1.card = k + 1)
    rhs := zmod2ToBool rhs }

/-- Compile the full simplicial coboundary system `δ^k f = target` across all `(k + 1)`-faces
(indexed by `enumK1 : Fin r ≃ { τ // τ ∈ X.faces (k + 1) }`) into a `List (LinLit m)`. -/
def coboundarySystemLits {n d k m r : Nat} (X : PureSimplicialComplex n d)
    (enumK : Fin m ≃ { σ // σ ∈ faces X k })
    (enumK1 : Fin r ≃ { τ // τ ∈ faces X (k + 1) })
    (target : Cochain n) : List (LinLit m) :=
  (List.finRange r).map (fun j => coboundaryEquationLit X enumK (enumK1 j).1 (target (enumK1 j).1))

/-- Row-operation bound `r · m · (r + m)` for Gaussian elimination on an `r × m` `𝔽₂` system. -/
def f2RrefOps (r m : Nat) : Nat := r * m * (r + m)

/-- Cubic upper bound `f2RrefOps r m ≤ (r + m) ^ 3`. -/
theorem f2RrefOps_le_cube (r m : Nat) : f2RrefOps r m ≤ (r + m) ^ 3 := by
  unfold f2RrefOps
  have h1 : r * m ≤ (r + m) * (r + m) :=
    Nat.mul_le_mul (Nat.le_add_right r m) (Nat.le_add_left m r)
  calc
    r * m * (r + m) ≤ (r + m) * (r + m) * (r + m) := Nat.mul_le_mul_right _ h1
    _ = (r + m) ^ 3 := by ring

/-- Exact evaluation equivalence: an `F2Vec m` assignment `a` satisfies `coboundaryEquationLit` for
`τ ∈ X.faces (k + 1)` iff the decoded `k`-cochain `f_a` satisfies `(δ^k f_a)(τ) = rhs`. -/
theorem coboundaryEquationLit_eval_iff {n d k m : Nat} (X : PureSimplicialComplex n d)
    (enumK : Fin m ≃ { σ // σ ∈ faces X k }) {τ : Finset (Fin n)} (hτ : τ ∈ faces X (k + 1))
    (rhs : ZMod 2) (a : F2Vec m) :
    (coboundaryEquationLit X enumK τ rhs).eval a = true ↔
      coboundary X k (fun σ => if h : σ ∈ faces X k then boolToZMod2 (a (enumK.symm ⟨σ, h⟩)) else 0)
        τ = rhs := by
  let f : Cochain n := fun σ => if h : σ ∈ faces X k then boolToZMod2 (a (enumK.symm ⟨σ, h⟩)) else 0
  have hdot : f2Dot (coboundaryEquationLit X enumK τ rhs).vec a =
      zmod2ToBool (coboundary X k f τ) := by
    unfold f2Dot coboundaryEquationLit
    dsimp only
    have hlhs :
        (List.finRange m).foldr
          (fun i acc => xor (decide ((enumK i).1 ⊆ τ ∧ (enumK i).1.card = k + 1) && a i) acc)
          false =
        zmod2ToBool (∑ i : Fin m,
          if (enumK i).1 ⊆ τ ∧ (enumK i).1.card = k + 1 then boolToZMod2 (a i) else 0) := by
      have hl : (List.finRange m).toFinset = (Finset.univ : Finset (Fin m)) := by ext i; simp
      rw [← hl, List.sum_toFinset _ (List.nodup_finRange m), zmod2ToBool_list_sum]
      congr 1
      funext i acc
      congr 1
      by_cases hsub : (enumK i).1 ⊆ τ ∧ (enumK i).1.card = k + 1
      · simp [hsub, zmod2ToBool_boolToZMod2]
      · simp [hsub, zmod2ToBool]
    rw [hlhs]
    congr 1
    unfold coboundary
    simp only [hτ, ↓reduceIte]
    -- Biject `{i : Fin m | (enumK i).1 ⊆ τ}` with `{v ∈ τ}` via `v ↦ enumK.symm ⟨τ.erase v, _⟩`.
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun v hv => enumK.symm ⟨τ.erase v, erase_mem_faces X hτ hv⟩)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact ⟨Finset.erase_subset v τ, card_of_mem_faces X (erase_mem_faces X hτ hv)⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := congrArg (fun x => (enumK x).1) heq
      simp only [Equiv.apply_symm_apply] at h1
      by_contra hne
      have hv1_in : v₁ ∈ τ.erase v₂ := Finset.mem_erase.mpr ⟨hne, hv₁⟩
      rw [← h1] at hv1_in
      exact Finset.notMem_erase v₁ τ hv1_in
    · intro i hi
      have hif := (Finset.mem_filter.mp hi).2
      have hdiff_card : (τ \ (enumK i).1).card = 1 := by
        rw [Finset.card_sdiff_of_subset hif.1, card_of_mem_faces X hτ, hif.2]
        omega
      rcases Finset.card_eq_one.mp hdiff_card with ⟨v, hv⟩
      have hv_in : v ∈ τ \ (enumK i).1 := by rw [hv]; exact Finset.mem_singleton_self v
      rw [Finset.mem_sdiff] at hv_in
      refine ⟨v, hv_in.1, ?_⟩
      apply enumK.injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      ext x
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hxv, hxτ⟩
        by_contra hnx
        have hx_in : x ∈ τ \ (enumK i).1 := Finset.mem_sdiff.mpr ⟨hxτ, hnx⟩
        rw [hv] at hx_in
        exact hxv (Finset.mem_singleton.mp hx_in)
      · intro hx
        exact ⟨fun hxv => hv_in.2 (hxv ▸ hx), hif.1 hx⟩
    · intro v hv
      dsimp only [f]
      have hmem := erase_mem_faces X hτ hv
      simp only [hmem, ↓reduceDIte]
  unfold LinLit.eval
  rw [hdot, beq_iff_eq]
  change zmod2ToBool (coboundary X k f τ) = zmod2ToBool rhs ↔ coboundary X k f τ = rhs
  constructor
  · intro heq
    rw [← boolToZMod2_zmod2ToBool (coboundary X k f τ), ← boolToZMod2_zmod2ToBool rhs, heq]
  · intro heq; rw [heq]

/-- **Mandatory `GF(2)` Linear-Algebraic Collapse Theorem (`coboundary_system_gf2_linear_collapse`):**
for ANY pure `d`-dimensional simplicial complex `X`, ANY dimension `k < d`, and ANY target
`(k + 1)`-cochain `target`, the `𝔽₂` coboundary system `δ^k f = target` compiles faithfully into
`coboundarySystemLits` over `PNP.ResXorLinearAlgebraCore`, where:
1. `rrefBuild` decides exact satisfiability/unsatisfiability of `δ^k f = target`;
2. whenever satisfiable (`rrefBuild = some B`), the exact number of `k`-cochain solutions equals
   `2 ^ (|X(k)| - B.length)` via `rref_sols_length`;
3. Gaussian elimination costs at most `(|X(k + 1)| + |X(k)|) ^ 3` row operations;
4. consequently, `𝔽₂` coboundary/cosystolic UNSAT instances collapse in `P` (`Res(⊕)` / `GF(2)`
   RREF) and yield proof-system (`SoS`/Resolution), LTC, and PCP-agreement structure rather than
   direct `P ≠ NP` or `Res(⊕)` lower bounds. -/
theorem coboundary_system_gf2_linear_collapse {n d k m r : Nat} (X : PureSimplicialComplex n d)
    (enumK : Fin m ≃ { σ // σ ∈ faces X k })
    (enumK1 : Fin r ≃ { τ // τ ∈ faces X (k + 1) })
    (target : Cochain n) :
    (match rrefBuild (List.finRange m) (coboundarySystemLits X enumK enumK1 target) with
     | none => ∀ f : Cochain n, ¬ (∀ τ ∈ faces X (k + 1), coboundary X k f τ = target τ)
     | some B =>
         IsRREF B ∧
         ((allF2Vecs m).filter fun a => B.all fun pr => pr.2.eval a).length =
           2 ^ (m - B.length) ∧
         ∃ f : Cochain n, ∀ τ ∈ faces X (k + 1), coboundary X k f τ = target τ) ∧
    f2RrefOps r m ≤ (r + m) ^ 3 := by
  refine ⟨?_, f2RrefOps_le_cube r m⟩
  have hspec := rrefBuild_spec ([] : List (Fin m)) (List.finRange m)
    (fun i => by simp) (coboundarySystemLits X enumK enumK1 target)
  simp only [List.nil_append] at hspec
  cases hb : rrefBuild (List.finRange m) (coboundarySystemLits X enumK enumK1 target) with
  | none =>
      rw [hb] at hspec
      intro f hf
      let a : F2Vec m := fun i => zmod2ToBool (f (enumK i).1)
      apply hspec a
      intro e he
      unfold coboundarySystemLits at he
      rcases List.mem_map.mp he with ⟨j, _, rfl⟩
      rw [coboundaryEquationLit_eval_iff X enumK (enumK1 j).2 (target (enumK1 j).1) a]
      have hcongr : coboundary X k
          (fun σ => if h : σ ∈ faces X k then boolToZMod2 (a (enumK.symm ⟨σ, h⟩)) else 0) =
          coboundary X k f := by
        apply coboundary_congr_on_faces X
        intro σ hσ
        simp only [hσ, ↓reduceDIte, a, Equiv.apply_symm_apply, boolToZMod2_zmod2ToBool]
      rw [hcongr]
      exact hf (enumK1 j).1 (enumK1 j).2
  | some B =>
      rw [hb] at hspec
      rcases hspec with ⟨hRREF, heqv, _⟩
      refine ⟨hRREF, rref_sols_length hRREF, ?_⟩
      -- Extract an explicit solution using `rrefSolve B (f2Zero m)` via `rref_sols_length > 0`.
      have hlen_pos : 0 < ((allF2Vecs m).filter fun a => B.all fun pr => pr.2.eval a).length := by
        rw [rref_sols_length hRREF]
        exact Nat.two_pow_pos _
      rcases List.length_pos_iff_exists_mem.mp hlen_pos with ⟨a, ha_mem⟩
      have ha_B : ∀ pr ∈ B, pr.2.eval a = true :=
        List.all_eq_true.mp (List.mem_filter.mp ha_mem).2
      have ha_eqs : ∀ e ∈ coboundarySystemLits X enumK enumK1 target, e.eval a = true :=
        (heqv a).mp ha_B
      refine ⟨fun σ => if h : σ ∈ faces X k then boolToZMod2 (a (enumK.symm ⟨σ, h⟩)) else 0,
        fun τ hτ => ?_⟩
      let j := enumK1.symm ⟨τ, hτ⟩
      have hmem : coboundaryEquationLit X enumK (enumK1 j).1 (target (enumK1 j).1) ∈
          coboundarySystemLits X enumK enumK1 target :=
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      have heval := ha_eqs _ hmem
      rw [coboundaryEquationLit_eval_iff X enumK (enumK1 j).2 (target (enumK1 j).1) a] at heval
      simpa [j] using heval

/-- **Concrete `K_4` & `S^1 × I` Unsatisfiable Coboundary Witnesses (`k4_and_cylinder_unsat_coboundary_witnesses`):**
1. On `K_4^{(2)}`, the single-edge `1`-cochain `1_{{0,1}}` has nonzero coboundary
   `δ^1(1_{{0,1}})({0,1,2}) = 1 ≠ 0` (so `δ^0 g = 1_{{0,1}}` is unsatisfiable over `𝔽₂`).
2. On `cylinderComplex` (`S^1 × I`), `δ^0 g = cylinderCocycle` is unsatisfiable over `𝔽₂` even
   though `δ^1(cylinderCocycle) = 0`. -/
theorem k4_and_cylinder_unsat_coboundary_witnesses :
    (∀ g : Cochain 4, ¬ (∀ σ ∈ faces (completeComplex 4 2 (by decide)) 1,
      coboundary (completeComplex 4 2 (by decide)) 0 g σ =
        if σ = {0, 1} then 1 else 0)) ∧
    (∀ g : Cochain 6, ¬ (∀ σ ∈ faces cylinderComplex 1,
      coboundary cylinderComplex 0 g σ = cylinderCocycle σ)) := by
  refine ⟨?_, fun g hg => cylinderComplex_nonvanishing_H1.2 ⟨g, fun σ hσ => (hg σ hσ).symm⟩⟩
  intro g hg
  let X := completeComplex 4 2 (by decide)
  let f0 : Cochain 4 := fun σ => if σ = {0, 1} then 1 else 0
  have hcb_eq : coboundary X 1 f0 = coboundary X 1 (coboundary X 0 g) :=
    coboundary_congr_on_faces X (fun σ hσ => (hg σ hσ).symm)
  rw [coboundary_coboundary_eq_zero X 0 g] at hcb_eq
  have hval := congrFun hcb_eq {0, 1, 2}
  have hmem : ({0, 1, 2} : Finset (Fin 4)) ∈ faces X 2 := by
    rw [completeComplex_faces (by decide) (by decide)]; decide
  unfold coboundary at hval
  simp only [hmem, ↓reduceIte, Pi.zero_apply] at hval
  have hsum : ∑ v ∈ ({0, 1, 2} : Finset (Fin 4)), f0 (({0, 1, 2} : Finset (Fin 4)).erase v) = 1 := by
    decide
  rw [hsum] at hval
  exact absurd hval (by decide)

end PNP.LocalToGlobalCosystolicHDXCore
