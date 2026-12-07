/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore

/-!
# Bipartite Dispersers, Graph Invariants, and FGLSS / Zuckerman Clique-Gap Reduction

This module builds the foundational combinatorial and graph-theoretic layer for David Zuckerman's
paper *"Linear Degree Extractors and the Inapproximability of Max Clique and Chromatic Number"*
(*Theory of Computing* 3(6):103–128, 2007, `doi:10.4086/toc.2007.v003a006`; preliminary version in
*STOC 2006*, pp. 681–690, `doi:10.1145/1132516.1132612`).

## Main Contents

1. **Bipartite `(K, ε)`-Dispersers & Extractor Equivalence (`Section 1`):**
   - `disperserImage Γ S`: right neighborhood `{y : Fin M | ∃ x ∈ S, ∃ d : Fin D, Γ x d = y}` of
     a left vertex subset `S ⊆ Fin N` under a bipartite graph `Γ : Fin N → Fin D → Fin M`.
   - `IsDisperser Γ K ε`: every left subset `S` with `|S| ≥ K` satisfies
     `|disperserImage Γ S| ≥ (1 - ε) · M`.
   - Exact avoiding-set duality (`isDisperser_iff_avoiding`): `IsDisperser Γ K ε` holds iff every
     right subset `T` with `|T| > ε · M` is avoided by strictly fewer than `K` left vertices.
   - Exact equivalence with one-sided extractors (`isDisperser_iff_isOneSidedExtractor`) over
     `NisanZuckermanExtractorCore.Dist`, plus `extractor_isDisperser`: every `(k, ε)`-extractor is
     automatically a `(2 ^ k, ε)`-disperser.
2. **Simple Undirected Graph Invariants (`Section 2`):**
   - Proper colorings (`IsProperColoring`, `IsKColorable`) and exact finite chromatic number
     `chromaticNum G : ℕ` paired with Mathlib's `SimpleGraph.cliqueNum` (`ω(G)`) and
     `SimpleGraph.indepNum` (`α(G)`).
   - Fundamental inequalities: complement duality (`cliqueNum_compl_eq_indepNum`,
     `indepNum_compl_eq_cliqueNum`), `cliqueNum_le_chromaticNum` (`ω(G) ≤ χ(G)`),
     `card_le_indepNum_mul_chromaticNum` (`|V| ≤ α(G) · χ(G)`), trivial `1 ≤ ω, χ ≤ |V|` bounds,
     clique-cover duality (`chromaticNum_compl_le_of_cliqueCover`), and the Feige–Kilian
     probabilistic clique-covering lemma (`exists_cliqueCover_of_uniform_transcripts`).
3. **Zuckerman Disperser-Amplified FGLSS Clique & Chromatic Graphs (`Section 3`):**
   - General non-adaptive `PCPVerifier M A P` with explicit local-read consistency (`reads`).
   - `zuckermanFGLSSGraph V Γ` on `Fin N × (Fin D → Fin A)` and exact completeness/soundness
     clique-gap amplification (`zuck07_disperser_fglss_clique_gap`): YES ⇒ `ω(G) = N`, NO with
     soundness `s < 1 - ε` ⇒ `ω(G) < K`.
   - `zuckermanColoringGraph G₀ Γ` on `Fin N` and exact completeness/soundness chromatic-gap
     amplification (`zuck07_disperser_chromatic_graph_gap`): YES (`χ(G₀) ≤ C`) ⇒ `χ(H) ≤ C ^ D`,
     NO (`D · α(G₀) < (1 - ε) · M`) ⇒ `α(H) < K` and `N ≤ (K - 1) · χ(H)`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Zuck07DisperserAndFGLSSCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore

/-! ## Section 1: Bipartite `(K, ε)`-Dispersers & One-Sided Extractor Equivalence -/

section BipartiteDispersers

/-- Right neighborhood `Γ(S) ⊆ Fin M` of a left vertex subset `S ⊆ Fin N` under the bipartite
graph `Γ : Fin N → Fin D → Fin M`. -/
def disperserImage {N D M : ℕ} (Γ : Fin N → Fin D → Fin M) (S : Finset (Fin N)) :
    Finset (Fin M) :=
  S.biUnion fun x => Finset.univ.image (Γ x)

/-- Membership characterization for `disperserImage`. -/
theorem mem_disperserImage {N D M : ℕ} {Γ : Fin N → Fin D → Fin M} {S : Finset (Fin N)}
    {y : Fin M} :
    y ∈ disperserImage Γ S ↔ ∃ x ∈ S, ∃ d : Fin D, Γ x d = y := by
  simp [disperserImage]

/-- Monotonicity of `disperserImage` with respect to subset inclusion on the left. -/
theorem disperserImage_mono {N D M : ℕ} (Γ : Fin N → Fin D → Fin M) {S₁ S₂ : Finset (Fin N)}
    (hsub : S₁ ⊆ S₂) : disperserImage Γ S₁ ⊆ disperserImage Γ S₂ := by
  intro y hy
  rw [mem_disperserImage] at hy ⊢
  obtain ⟨x, hx, d, hxy⟩ := hy
  exact ⟨x, hsub hx, d, hxy⟩

/-- Left vertices avoiding a right subset `T ⊆ Fin M` across all `D` edges. -/
def avoidingSet {N D M : ℕ} (Γ : Fin N → Fin D → Fin M) (T : Finset (Fin M)) :
    Finset (Fin N) :=
  Finset.univ.filter fun x => ∀ d : Fin D, Γ x d ∉ T

/-- Membership characterization for `avoidingSet`. -/
theorem mem_avoidingSet {N D M : ℕ} {Γ : Fin N → Fin D → Fin M} {T : Finset (Fin M)}
    {x : Fin N} :
    x ∈ avoidingSet Γ T ↔ ∀ d : Fin D, Γ x d ∉ T := by
  simp [avoidingSet]

/-- The neighborhood of `avoidingSet Γ T` is disjoint from `T`. -/
theorem disperserImage_avoidingSet_disjoint {N D M : ℕ} (Γ : Fin N → Fin D → Fin M)
    (T : Finset (Fin M)) :
    Disjoint (disperserImage Γ (avoidingSet Γ T)) T := by
  rw [Finset.disjoint_left]
  intro y hy hyT
  rw [mem_disperserImage] at hy
  obtain ⟨x, hx, d, rfl⟩ := hy
  exact (mem_avoidingSet.mp hx) d hyT

/-- A bipartite graph `Γ : Fin N → Fin D → Fin M` is a `(K, ε)`-disperser if every left subset `S`
of cardinality at least `K` hits at least `(1 - ε) · M` right vertices. -/
def IsDisperser {N D M : ℕ} (Γ : Fin N → Fin D → Fin M) (K : ℕ) (ε : ℚ) : Prop :=
  ∀ S : Finset (Fin N), K ≤ S.card → (1 - ε) * (M : ℚ) ≤ ((disperserImage Γ S).card : ℚ)

/-- Monotonicity of `IsDisperser`: increasing `K` or `ε` weakens the disperser requirement. -/
theorem IsDisperser.mono {N D M : ℕ} {Γ : Fin N → Fin D → Fin M} {K₁ K₂ : ℕ} {ε₁ ε₂ : ℚ}
    (h : IsDisperser Γ K₁ ε₁) (hK : K₁ ≤ K₂) (hε : ε₁ ≤ ε₂) :
    IsDisperser Γ K₂ ε₂ := by
  intro S hS
  have hM : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
  have h1 := h S (le_trans hK hS)
  have h2 : (1 - ε₂) * (M : ℚ) ≤ (1 - ε₁) * (M : ℚ) :=
    mul_le_mul_of_nonneg_right (by linarith) hM
  exact le_trans h2 h1

/-- Exact avoiding-set characterization of a `(K, ε)`-disperser: `Γ` is a `(K, ε)`-disperser iff
every right subset `T ⊆ Fin M` of size strictly exceeding `ε · M` has strictly fewer than `K`
left vertices avoiding `T`. -/
theorem isDisperser_iff_avoiding {N D M : ℕ} (Γ : Fin N → Fin D → Fin M) (K : ℕ) (ε : ℚ) :
    IsDisperser Γ K ε ↔
      ∀ T : Finset (Fin M), ε * (M : ℚ) < (T.card : ℚ) → (avoidingSet Γ T).card < K := by
  constructor
  · intro hdisp T hT
    by_contra hge
    have hK : K ≤ (avoidingSet Γ T).card := Nat.le_of_not_lt hge
    have himg := hdisp (avoidingSet Γ T) hK
    have hdisj := disperserImage_avoidingSet_disjoint Γ T
    have hsum : (disperserImage Γ (avoidingSet Γ T)).card + T.card ≤ M := by
      have hu := Finset.card_union_of_disjoint hdisj
      have hle : (disperserImage Γ (avoidingSet Γ T) ∪ T).card ≤ Fintype.card (Fin M) :=
        Finset.card_le_univ _
      rw [Fintype.card_fin] at hle
      omega
    have hsumQ : ((disperserImage Γ (avoidingSet Γ T)).card : ℚ) + (T.card : ℚ) ≤ (M : ℚ) := by
      exact_mod_cast hsum
    linarith
  · intro havoid S hS
    set T : Finset (Fin M) := Finset.univ \ disperserImage Γ S
    have hsub : S ⊆ avoidingSet Γ T := by
      intro x hx
      rw [mem_avoidingSet]
      intro d hd
      have hmem : Γ x d ∈ disperserImage Γ S := mem_disperserImage.mpr ⟨x, hx, d, rfl⟩
      exact (Finset.mem_sdiff.mp hd).2 hmem
    have hcard_le : K ≤ (avoidingSet Γ T).card := le_trans hS (Finset.card_le_card hsub)
    have hT_le : (T.card : ℚ) ≤ ε * (M : ℚ) := by
      by_contra hgt
      push Not at hgt
      exact absurd hcard_le (not_le_of_gt (havoid T hgt))
    have hT_card : T.card + (disperserImage Γ S).card = M := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (disperserImage Γ S))
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hT_cardQ : (T.card : ℚ) + ((disperserImage Γ S).card : ℚ) = (M : ℚ) := by
      exact_mod_cast hT_card
    linarith

/-- Support of a finite rational distribution `P : Dist α`. -/
def distSupport {α : Type} [Fintype α] (P : Dist α) : Finset α :=
  Finset.univ.filter fun x => 0 < P.p x

/-- Membership characterization for `distSupport`. -/
theorem mem_distSupport {α : Type} [Fintype α] {P : Dist α} {x : α} :
    x ∈ distSupport P ↔ 0 < P.p x := by
  simp [distSupport]

/-- The sum of point masses of `P` over `distSupport P` equals `1`. -/
theorem sum_distSupport {α : Type} [Fintype α] (P : Dist α) :
    ∑ x ∈ distSupport P, P.p x = 1 := by
  have h1 : ∑ x ∈ distSupport P, P.p x = ∑ x : α, P.p x := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    rw [mem_distSupport] at hx
    exact le_antisymm (not_lt.mp hx) (P.nonneg x)
  rw [h1, P.sum_one]

/-- A distribution with maximum point mass at most `1 / K` has support cardinality at least `K`. -/
theorem card_distSupport_ge_of_hasMaxProb {α : Type} [Fintype α] (P : Dist α) {K : ℕ}
    (hK : 1 ≤ K) (hmax : HasMaxProb P (1 / (K : ℚ))) :
    K ≤ (distSupport P).card := by
  have hKpos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  have hle : (1 : ℚ) ≤ ((distSupport P).card : ℚ) * (1 / (K : ℚ)) := by
    calc (1 : ℚ) = ∑ x ∈ distSupport P, P.p x := (sum_distSupport P).symm
      _ ≤ ∑ _x ∈ distSupport P, (1 / (K : ℚ)) :=
          Finset.sum_le_sum fun x _ => hmax x
      _ = ((distSupport P).card : ℚ) * (1 / (K : ℚ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hK_leQ : (K : ℚ) ≤ ((distSupport P).card : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hKpos)
    have hsimp : ((distSupport P).card : ℚ) * (1 / (K : ℚ)) * (K : ℚ) =
        ((distSupport P).card : ℚ) := by field_simp
    linarith
  exact_mod_cast hK_leQ

/-- Uniform `ℚ`-valued distribution on a nonempty `Finset S`. -/
def unifOnFinset {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (hne : S.Nonempty) :
    Dist α where
  p x := if x ∈ S then (1 : ℚ) / (S.card : ℚ) else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    have hpos : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hne
    calc ∑ x : α, (if x ∈ S then (1 : ℚ) / (S.card : ℚ) else 0)
        = ∑ x ∈ S, (1 : ℚ) / (S.card : ℚ) := by
            rw [← Finset.sum_filter]
            congr 1; ext x; simp
      _ = (S.card : ℚ) * ((1 : ℚ) / (S.card : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by field_simp

/-- The support of `unifOnFinset S hne` is exactly `S`. -/
theorem distSupport_unifOnFinset {α : Type} [Fintype α] [DecidableEq α] (S : Finset α)
    (hne : S.Nonempty) :
    distSupport (unifOnFinset S hne) = S := by
  have hpos : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hne
  ext x
  simp only [mem_distSupport, unifOnFinset]
  by_cases hx : x ∈ S
  · simp [hx, hne]
  · simp [hx]

/-- `unifOnFinset S hne` has maximum point mass at most `1 / K` whenever `K ≤ S.card`. -/
theorem unifOnFinset_hasMaxProb {α : Type} [Fintype α] [DecidableEq α] (S : Finset α)
    (hne : S.Nonempty) {K : ℕ} (hK : 1 ≤ K) (hcard : K ≤ S.card) :
    HasMaxProb (unifOnFinset S hne) (1 / (K : ℚ)) := by
  intro x
  have hKpos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  have hKle : (K : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard
  simp only [unifOnFinset]
  split_ifs
  · exact one_div_le_one_div_of_le hKpos hKle
  · positivity

/-- Output distribution `Γ(X, U_D)` of applying bipartite map `Γ : Fin N → Fin D → Fin M` to a
source `X : Dist (Fin N)` and an independent uniform seed `U_D` on `Fin D`. -/
def extractorOutDist {N D M : ℕ} [NeZero D] (Γ : Fin N → Fin D → Fin M) (X : Dist (Fin N)) :
    Dist (Fin M) :=
  mapDist (fun p : Fin N × Fin D => Γ p.1 p.2) (prodDist X (unifDist (Fin D)))

/-- Point-mass formula for `extractorOutDist Γ X`. -/
theorem extractorOutDist_apply {N D M : ℕ} [NeZero D] (Γ : Fin N → Fin D → Fin M)
    (X : Dist (Fin N)) (y : Fin M) :
    (extractorOutDist Γ X).p y =
      ∑ p : Fin N × Fin D, if Γ p.1 p.2 = y then X.p p.1 * (1 / (D : ℚ)) else 0 := by
  unfold extractorOutDist mapDist prodDist unifDist
  simp [Fintype.card_fin]

/-- The support of `extractorOutDist Γ X` equals `disperserImage Γ (distSupport X)`. -/
theorem distSupport_extractorOutDist {N D M : ℕ} [NeZero D] (Γ : Fin N → Fin D → Fin M)
    (X : Dist (Fin N)) :
    distSupport (extractorOutDist Γ X) = disperserImage Γ (distSupport X) := by
  have hDpos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  ext y
  rw [mem_distSupport, mem_disperserImage, extractorOutDist_apply]
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hzero : (∑ p : Fin N × Fin D,
        if Γ p.1 p.2 = y then X.p p.1 * (1 / (D : ℚ)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      split_ifs with heq
      · by_cases hxp : 0 < X.p p.1
        · exact absurd heq (hno p.1 (mem_distSupport.mpr hxp) p.2)
        · have hx0 : X.p p.1 = 0 := le_antisymm (not_lt.mp hxp) (X.nonneg p.1)
          simp [hx0]
      · rfl
    linarith
  · rintro ⟨x, hx, d, hxy⟩
    have hterm : 0 < (if Γ x d = y then X.p x * (1 / (D : ℚ)) else 0) := by
      simp only [hxy, ↓reduceIte]
      exact mul_pos (mem_distSupport.mp hx) (one_div_pos.mpr hDpos)
    have hle : (if Γ x d = y then X.p x * (1 / (D : ℚ)) else 0) ≤
        ∑ p : Fin N × Fin D, if Γ p.1 p.2 = y then X.p p.1 * (1 / (D : ℚ)) else 0 := by
      refine Finset.single_le_sum
        (f := fun p : Fin N × Fin D => if Γ p.1 p.2 = y then X.p p.1 * (1 / (D : ℚ)) else 0)
        (fun p _ => ?_) (Finset.mem_univ (x, d))
      split_ifs
      · exact mul_nonneg (X.nonneg p.1) (by positivity)
      · exact le_rfl
    linarith

/-- One-sided extractor (support-coverage extractor): every source `X : Dist (Fin N)` with maximum
point mass `≤ 1 / K` produces an output distribution whose support covers at least `(1 - ε) · M`
elements of `Fin M`. -/
def IsOneSidedExtractor {N D M : ℕ} [NeZero D] (Γ : Fin N → Fin D → Fin M) (K : ℕ) (ε : ℚ) :
    Prop :=
  ∀ X : Dist (Fin N), HasMaxProb X (1 / (K : ℚ)) →
    (1 - ε) * (M : ℚ) ≤ ((distSupport (extractorOutDist Γ X)).card : ℚ)

/-- **Exact equivalence between bipartite `(K, ε)`-dispersers and one-sided extractors.** -/
theorem isDisperser_iff_isOneSidedExtractor {N D M : ℕ} [NeZero D]
    (Γ : Fin N → Fin D → Fin M) {K : ℕ} (hK : 1 ≤ K) (ε : ℚ) :
    IsDisperser Γ K ε ↔ IsOneSidedExtractor Γ K ε := by
  constructor
  · intro hdisp X hmax
    rw [distSupport_extractorOutDist]
    exact hdisp (distSupport X) (card_distSupport_ge_of_hasMaxProb X hK hmax)
  · intro hext S hS
    have hne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hS)
    have h := hext (unifOnFinset S hne) (unifOnFinset_hasMaxProb S hne hK hS)
    rwa [distSupport_extractorOutDist, distSupport_unifOnFinset] at h

/-- A seeded `(k, ε)`-extractor `Γ : Fin N → Fin D → Fin M` maps every source `X` with min-entropy
at least `k` (`HasMinEntropy X k`) to an output distribution within total-variation distance `ε` of
the uniform distribution on `Fin M`. -/
def IsExtractor {N D M : ℕ} [NeZero D] [NeZero M] (Γ : Fin N → Fin D → Fin M)
    (k : ℕ) (ε : ℚ) : Prop :=
  ∀ X : Dist (Fin N), HasMinEntropy X k →
    tvDist (extractorOutDist Γ X) (unifDist (Fin M)) ≤ ε

/-- **Every `(k, ε)`-extractor is automatically a `(2 ^ k, ε)`-disperser.** -/
theorem extractor_isDisperser {N D M : ℕ} [NeZero D] [NeZero M] {Γ : Fin N → Fin D → Fin M}
    {k : ℕ} {ε : ℚ} (hext : IsExtractor Γ k ε) :
    IsDisperser Γ (2 ^ k) ε := by
  intro S hS
  have hKpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hS)
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  let X := unifOnFinset S hne
  have hmin : HasMinEntropy X k := by
    have hm := unifOnFinset_hasMaxProb S hne hKpos hS
    simpa [HasMinEntropy, Nat.cast_pow] using hm
  have htv := hext X hmin
  let E : Fin M → Bool := fun y => decide (y ∉ disperserImage Γ S)
  have hprobOut : probEvent (extractorOutDist Γ X) E = 0 := by
    unfold probEvent
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hy
    · have hnotmem : y ∉ disperserImage Γ S := by simpa [E] using hy
      have hnotSupp : y ∉ distSupport (extractorOutDist Γ X) := by
        rwa [distSupport_extractorOutDist, distSupport_unifOnFinset]
      rw [mem_distSupport] at hnotSupp
      exact le_antisymm (not_lt.mp hnotSupp) ((extractorOutDist Γ X).nonneg y)
    · rfl
  have hprobUnif : probEvent (unifDist (Fin M)) E =
      ((M : ℚ) - ((disperserImage Γ S).card : ℚ)) / (M : ℚ) := by
    unfold probEvent unifDist
    have hfilt : (Finset.univ.filter fun y : Fin M => E y = true) =
        Finset.univ \ disperserImage Γ S := by
      ext y; simp [E]
    have hcard : (Finset.univ \ disperserImage Γ S).card + (disperserImage Γ S).card = M := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (disperserImage Γ S))
      rwa [Finset.card_univ, Fintype.card_fin] at h1
    calc ∑ y : Fin M, (if E y = true then ((Fintype.card (Fin M) : ℚ))⁻¹ else 0)
        = ∑ _y ∈ Finset.univ.filter (fun y : Fin M => E y = true), (1 : ℚ) / (M : ℚ) := by
            rw [← Finset.sum_filter, Fintype.card_fin]
            simp [one_div]
      _ = ((Finset.univ \ disperserImage Γ S).card : ℚ) * ((1 : ℚ) / (M : ℚ)) := by
            rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      _ = ((M : ℚ) - ((disperserImage Γ S).card : ℚ)) / (M : ℚ) := by
            have hcardQ : ((Finset.univ \ disperserImage Γ S).card : ℚ) =
                (M : ℚ) - ((disperserImage Γ S).card : ℚ) := by
              have hq : ((Finset.univ \ disperserImage Γ S).card : ℚ) +
                  ((disperserImage Γ S).card : ℚ) = (M : ℚ) := by exact_mod_cast hcard
              linarith
            rw [hcardQ]; ring
  have hadv := abs_probEvent_sub_le_tvDist (extractorOutDist Γ X) (unifDist (Fin M)) E
  rw [hprobOut, hprobUnif] at hadv
  have hle : ((M : ℚ) - ((disperserImage Γ S).card : ℚ)) / (M : ℚ) ≤ ε := by
    have h1 : -(((M : ℚ) - ((disperserImage Γ S).card : ℚ)) / (M : ℚ)) ≤
        |0 - ((M : ℚ) - ((disperserImage Γ S).card : ℚ)) / (M : ℚ)| := by
      rw [zero_sub, abs_neg]; exact neg_le_abs _
    have h2 : ((M : ℚ) - ((disperserImage Γ S).card : ℚ)) / (M : ℚ) ≤
        |0 - ((M : ℚ) - ((disperserImage Γ S).card : ℚ)) / (M : ℚ)| := by
      rw [zero_sub, abs_neg]; exact le_abs_self _
    linarith
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hMpos)
  have hcancel : ((M : ℚ) - ((disperserImage Γ S).card : ℚ)) / (M : ℚ) * (M : ℚ) =
      (M : ℚ) - ((disperserImage Γ S).card : ℚ) := by field_simp
  linarith

end BipartiteDispersers

/-! ## Section 2: Simple Undirected Graphs, `ω(G)`, `α(G)`, and `χ(G)` -/

section GraphInvariants

/-- A proper `k`-coloring of a simple undirected graph `G` assigns distinct colors to adjacent
vertices. -/
def IsProperColoring {V : Type*} (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ u v : V, G.Adj u v → c u ≠ c v

/-- `G` is `k`-colorable if it admits a proper `k`-coloring. -/
def IsKColorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, IsProperColoring G c

/-- Every finite graph `G` on `[Fintype V]` is `Fintype.card V`-colorable via any bijection to
`Fin (Fintype.card V)`. -/
theorem exists_isKColorable_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ k : ℕ, IsKColorable G k := by
  refine ⟨Fintype.card V, Fintype.equivFin V, fun u v huv heq => ?_⟩
  exact G.ne_of_adj huv ((Fintype.equivFin V).injective heq)

/-- Exact finite chromatic number `χ(G)` of a simple graph on a finite vertex type `V`. -/
noncomputable def chromaticNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_isKColorable_card G)

/-- `G` is `chromaticNum G`-colorable. -/
theorem chromaticNum_spec {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsKColorable G (chromaticNum G) := by
  classical
  exact Nat.find_spec (exists_isKColorable_card G)

/-- If `G` is `k`-colorable, then `chromaticNum G ≤ k`. -/
theorem chromaticNum_le_of_isKColorable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hc : IsKColorable G k) : chromaticNum G ≤ k := by
  classical
  exact Nat.find_min' (exists_isKColorable_card G) hc

/-- Every finite graph has `chromaticNum G ≤ Fintype.card V`. -/
theorem chromaticNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    chromaticNum G ≤ Fintype.card V := by
  refine chromaticNum_le_of_isKColorable ⟨Fintype.equivFin V, fun u v huv heq => ?_⟩
  exact G.ne_of_adj huv ((Fintype.equivFin V).injective heq)

/-- Every nonempty finite graph has `1 ≤ chromaticNum G`. -/
theorem one_le_chromaticNum {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ chromaticNum G := by
  by_contra hlt
  have h0 : chromaticNum G = 0 := by omega
  obtain ⟨c, _⟩ := chromaticNum_spec G
  rw [h0] at c
  exact Fin.elim0 (c (Classical.arbitrary V))

/-- Complement duality: cliques in `Gᶜ` are precisely independent sets in `G`. -/
theorem isClique_compl_iff_isIndepSet {V : Type*} (G : SimpleGraph V) (s : Set V) :
    Gᶜ.IsClique s ↔ G.IsIndepSet s := by
  simp only [SimpleGraph.isClique_iff, SimpleGraph.isIndepSet_iff, Set.Pairwise,
    SimpleGraph.compl_adj]
  constructor
  · intro h u hu v hv hne
    exact (h hu hv hne).2
  · intro h u hu v hv hne
    exact ⟨hne, h hu hv hne⟩

/-- Complement duality for `n`-cliques and `n`-independent sets. -/
theorem isNClique_compl_iff_isNIndepSet {V : Type*} (G : SimpleGraph V) (n : ℕ) (s : Finset V) :
    Gᶜ.IsNClique n s ↔ G.IsNIndepSet n s := by
  simp only [SimpleGraph.isNClique_iff, SimpleGraph.isNIndepSet_iff,
    isClique_compl_iff_isIndepSet]

/-- Complement duality: `ω(Gᶜ) = α(G)`. -/
theorem cliqueNum_compl_eq_indepNum {V : Type*} (G : SimpleGraph V) :
    Gᶜ.cliqueNum = G.indepNum := by
  unfold SimpleGraph.cliqueNum SimpleGraph.indepNum
  congr 1
  ext n
  simp [isNClique_compl_iff_isNIndepSet]

/-- Complement duality: `α(Gᶜ) = ω(G)`. -/
theorem indepNum_compl_eq_cliqueNum {V : Type*} (G : SimpleGraph V) :
    Gᶜ.indepNum = G.cliqueNum := by
  rw [← cliqueNum_compl_eq_indepNum, compl_compl]

/-- Every nonempty finite graph satisfies `1 ≤ ω(G) ≤ |V|`. -/
theorem cliqueNum_bounds {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.cliqueNum ∧ G.cliqueNum ≤ Fintype.card V := by
  constructor
  · exact Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  · simpa [Nat.card_eq_fintype_card] using G.cliqueNum_le_natCard

/-- Fundamental inequality `ω(G) ≤ χ(G)`: any proper coloring assigns distinct colors to all
vertices of a clique. -/
theorem cliqueNum_le_chromaticNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.cliqueNum ≤ chromaticNum G := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨c, hc⟩ := chromaticNum_spec G
  have hinj : Set.InjOn c (s : Set V) := by
    intro u hu v hv heq
    by_contra hne
    exact hc u v (hs.1 hu hv hne) heq
  have hcard : s.card ≤ Fintype.card (Fin (chromaticNum G)) := by
    have h1 := Finset.card_image_of_injOn hinj
    have h2 : (s.image c).card ≤ Fintype.card (Fin (chromaticNum G)) := Finset.card_le_univ _
    omega
  rw [Fintype.card_fin, hs.2] at hcard
  exact hcard

/-- Fundamental inequality `|V| ≤ α(G) · χ(G)`: each color class in a proper coloring is an
independent set of cardinality at most `α(G)`. -/
theorem card_le_indepNum_mul_chromaticNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.indepNum * chromaticNum G := by
  classical
  obtain ⟨c, hc⟩ := chromaticNum_spec G
  have hpart : Fintype.card V =
      ∑ col : Fin (chromaticNum G), (Finset.univ.filter fun v : V => c v = col).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := (Finset.univ : Finset V))
      (t := Finset.univ) (fun v _ => Finset.mem_univ (c v))
    simpa [Finset.card_univ] using h
  rw [hpart]
  calc ∑ col : Fin (chromaticNum G), (Finset.univ.filter fun v : V => c v = col).card
      ≤ ∑ _col : Fin (chromaticNum G), G.indepNum := by
          refine Finset.sum_le_sum fun col _ => ?_
          have hind : G.IsIndepSet ((Finset.univ.filter fun v : V => c v = col) : Set V) := by
            intro u hu v hv hne hadj
            have hu' : c u = col := (Finset.mem_filter.mp hu).2
            have hv' : c v = col := (Finset.mem_filter.mp hv).2
            exact hc u v hadj (hu'.trans hv'.symm)
          exact hind.card_le_indepNum
    _ = chromaticNum G * G.indepNum := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = G.indepNum * chromaticNum G := Nat.mul_comm _ _

/-- Clique-cover duality: if `V` is covered by `T` cliques `C : Fin T → Finset V` of `G`, then
the complement graph `Gᶜ` is `T`-colorable (`χ(Gᶜ) ≤ T`). -/
theorem chromaticNum_compl_le_of_cliqueCover {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T : ℕ} (C : Fin T → Finset V) (hclique : ∀ t : Fin T, G.IsClique (C t : Set V))
    (hcover : ∀ v : V, ∃ t : Fin T, v ∈ C t) :
    chromaticNum Gᶜ ≤ T := by
  classical
  refine chromaticNum_le_of_isKColorable ⟨fun v => Classical.choose (hcover v), ?_⟩
  intro u v huv heq
  set t := Classical.choose (hcover u)
  have hu : u ∈ C t := Classical.choose_spec (hcover u)
  have hv : v ∈ C t := by
    have hspec : v ∈ C (Classical.choose (hcover v)) := Classical.choose_spec (hcover v)
    have hteq : Classical.choose (hcover v) = t := heq.symm
    rwa [hteq] at hspec
  have hne : u ≠ v := huv.1
  exact huv.2 (hclique t hu hv hne)

/-- **Feige–Kilian probabilistic clique-covering lemma:** if a finite family `Ω` of cliques in `G`
covers every vertex `v : V` with fraction at least `p` (`q_num / q_den`), and
`|V| · (q_den - q_num)^T < q_den^T`, then there exist `T` cliques in `Ω` covering all of `V`,
hence `χ(Gᶜ) ≤ T`. -/
theorem exists_cliqueCover_of_uniform_transcripts {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] [Nonempty Ω] (G : SimpleGraph V) (C : Ω → Finset V)
    (hclique : ∀ ω : Ω, G.IsClique (C ω : Set V))
    {qNum qDen T : ℕ} (hqle : qNum ≤ qDen)
    (hcov : ∀ v : V, qNum * Fintype.card Ω ≤
      qDen * (Finset.univ.filter fun ω : Ω => v ∈ C ω).card)
    (hbound : Fintype.card V * (qDen - qNum) ^ T < qDen ^ T) :
    ∃ picks : Fin T → Ω, (∀ v : V, ∃ t : Fin T, v ∈ C (picks t)) ∧
      chromaticNum Gᶜ ≤ T := by
  classical
  let bad : Finset (Fin T → Ω) :=
    Finset.univ.filter fun picks => ∃ v : V, ∀ t : Fin T, v ∉ C (picks t)
  let badFor (v : V) : Finset (Fin T → Ω) :=
    Finset.univ.filter fun picks => ∀ t : Fin T, v ∉ C (picks t)
  have hbad_sub : bad ⊆ Finset.univ.biUnion badFor := by
    intro picks hpicks
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hpicks
    obtain ⟨v, hv⟩ := hpicks
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, by simp [badFor, hv]⟩
  have hbadFor_card : ∀ v : V,
      qDen ^ T * (badFor v).card ≤ (qDen - qNum) ^ T * (Fintype.card Ω) ^ T := by
    intro v
    let miss : Finset Ω := Finset.univ.filter fun ω : Ω => v ∉ C ω
    have hmiss_eq : (badFor v).card = miss.card ^ T := by
      have hbi : badFor v = Fintype.piFinset (fun _ : Fin T => miss) := by
        ext picks
        simp [badFor, miss, Fintype.mem_piFinset]
      rw [hbi, Fintype.card_piFinset]
      simp
    have hhit_miss : (Finset.univ.filter fun ω : Ω => v ∈ C ω).card + miss.card =
        Fintype.card Ω := by
      have hdisj : Disjoint (Finset.univ.filter fun ω : Ω => v ∈ C ω) miss := by
        rw [Finset.disjoint_left]
        intro ω h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : (Finset.univ.filter fun ω : Ω => v ∈ C ω) ∪ miss = Finset.univ := by
        ext ω
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, miss, iff_true]
        exact em (v ∈ C ω)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hmiss_le : qDen * miss.card ≤ (qDen - qNum) * Fintype.card Ω := by
      have h1 := hcov v
      have h2 : qDen * (Finset.univ.filter fun ω : Ω => v ∈ C ω).card + qDen * miss.card =
          qDen * Fintype.card Ω := by
        rw [← Nat.mul_add, hhit_miss]
      have h3 : (qDen - qNum) * Fintype.card Ω + qNum * Fintype.card Ω =
          qDen * Fintype.card Ω := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hqle]
      omega
    rw [hmiss_eq, ← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hmiss_le T
  have hbad_le : qDen ^ T * bad.card ≤
      Fintype.card V * (qDen - qNum) ^ T * (Fintype.card Ω) ^ T := by
    calc qDen ^ T * bad.card
        ≤ qDen ^ T * (Finset.univ.biUnion badFor).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hbad_sub)
      _ ≤ qDen ^ T * ∑ v : V, (badFor v).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ v : V, qDen ^ T * (badFor v).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _v : V, (qDen - qNum) ^ T * (Fintype.card Ω) ^ T :=
            Finset.sum_le_sum fun v _ => hbadFor_card v
      _ = Fintype.card V * ((qDen - qNum) ^ T * (Fintype.card Ω) ^ T) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = Fintype.card V * (qDen - qNum) ^ T * (Fintype.card Ω) ^ T := by ring
  have hΩpow_pos : 0 < (Fintype.card Ω) ^ T := Nat.pow_pos Fintype.card_pos
  have hbad_lt : qDen ^ T * bad.card < qDen ^ T * (Fintype.card Ω) ^ T :=
    lt_of_le_of_lt hbad_le (Nat.mul_lt_mul_of_pos_right hbound hΩpow_pos)
  have hbad_lt_univ : bad.card < Fintype.card (Fin T → Ω) := by
    have hlt : bad.card < (Fintype.card Ω) ^ T := Nat.lt_of_mul_lt_mul_left hbad_lt
    simpa [Fintype.card_pi, Finset.prod_const] using hlt
  have hdiff_pos : 0 < (Finset.univ \ bad).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
    rw [Finset.card_univ] at h1
    omega
  obtain ⟨picks, hpicks⟩ := Finset.card_pos.mp hdiff_pos
  have hnotbad : picks ∉ bad := (Finset.mem_sdiff.mp hpicks).2
  have hcover : ∀ v : V, ∃ t : Fin T, v ∈ C (picks t) := by
    intro v
    by_contra hno
    push Not at hno
    exact hnotbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hno⟩⟩)
  exact ⟨picks, hcover,
    chromaticNum_compl_le_of_cliqueCover G (fun t => C (picks t))
      (fun t => hclique (picks t)) hcover⟩

end GraphInvariants

/-! ## Section 3: PCP Verifiers & Zuckerman Disperser-to-Clique / Chromatic Graphs -/

section ZuckermanFGLSSGraph

/-- Non-adaptive `PCP` verifier over `M` random strings, `A` local transcript indices per random
string, and `P`-bit proofs. Each transcript `(r, a)` specifies a partial read map
`reads r a : Fin P → Option Bool` on proof positions together with an acceptance decision
`accept r a : Bool`. -/
structure PCPVerifier (M A P : ℕ) where
  -- Acceptance predicate for random string `r` and local transcript `a`.
  accept : Fin M → Fin A → Bool
  -- Partial proof-bit assignment read by local transcript `(r, a)`.
  reads : Fin M → Fin A → Fin P → Option Bool
  -- Transcript produced by a global proof `π : Fin P → Bool` on random string `r`.
  view : (Fin P → Bool) → Fin M → Fin A
  -- The transcript `view π r` only reads proof bits consistent with `π`.
  view_reads : ∀ (π : Fin P → Bool) (r : Fin M) (i : Fin P) (b : Bool),
    reads r (view π r) i = some b → π i = b
  -- Any proof `π` agreeing with an accepting transcript `(r, a)` on its queried bits is accepted
  -- on random string `r`.
  accept_of_agrees : ∀ (π : Fin P → Bool) (r : Fin M) (a : Fin A),
    accept r a = true →
    (∀ (i : Fin P) (b : Bool), reads r a i = some b → π i = b) →
    accept r (view π r) = true

/-- Two local transcripts `(r₁, a₁)` and `(r₂, a₂)` of a `PCPVerifier` are mutually consistent if
they never assign conflicting Boolean values to the same proof position `i : Fin P`. -/
def PCPVerifier.Consistent {M A P : ℕ} (V : PCPVerifier M A P)
    (r₁ : Fin M) (a₁ : Fin A) (r₂ : Fin M) (a₂ : Fin A) : Prop :=
  ∀ (i : Fin P) (b₁ b₂ : Bool),
    V.reads r₁ a₁ i = some b₁ → V.reads r₂ a₂ i = some b₂ → b₁ = b₂

/-- Symmetry of `PCPVerifier.Consistent`. -/
theorem PCPVerifier.Consistent.symm {M A P : ℕ} {V : PCPVerifier M A P}
    {r₁ r₂ : Fin M} {a₁ a₂ : Fin A} (h : V.Consistent r₁ a₁ r₂ a₂) :
    V.Consistent r₂ a₂ r₁ a₁ :=
  fun i b₁ b₂ h1 h2 => (h i b₂ b₁ h2 h1).symm

/-- Any two transcripts induced by the same global proof `π` are mutually consistent. -/
theorem PCPVerifier.consistent_view {M A P : ℕ} (V : PCPVerifier M A P)
    (π : Fin P → Bool) (r₁ r₂ : Fin M) :
    V.Consistent r₁ (V.view π r₁) r₂ (V.view π r₂) := by
  intro i b₁ b₂ h1 h2
  rw [← V.view_reads π r₁ i b₁ h1, ← V.view_reads π r₂ i b₂ h2]

/-- **Zuckerman Disperser-Amplified FGLSS Graph `G_Γ(V)`:**
Given a `PCPVerifier M A P` and a bipartite graph `Γ : Fin N → Fin D → Fin M`, vertices are pairs
`(x, τ) : Fin N × (Fin D → Fin A)` assigning a local transcript `τ d` to each neighbor `Γ x d` of
`x`. Two vertices `(x₁, τ₁)` and `(x₂, τ₂)` are adjacent iff `x₁ ≠ x₂`, all `D` transcripts of
both vertices are accepting, and every pair of local transcripts across the two vertices is
mutually consistent on shared proof positions. -/
def zuckermanFGLSSGraph {N D M A P : ℕ} (V : PCPVerifier M A P)
    (Γ : Fin N → Fin D → Fin M) : SimpleGraph (Fin N × (Fin D → Fin A)) where
  Adj u v :=
    u.1 ≠ v.1 ∧
    (∀ d : Fin D, V.accept (Γ u.1 d) (u.2 d) = true) ∧
    (∀ d : Fin D, V.accept (Γ v.1 d) (v.2 d) = true) ∧
    (∀ d₁ d₂ : Fin D, V.Consistent (Γ u.1 d₁) (u.2 d₁) (Γ u.1 d₂) (u.2 d₂)) ∧
    (∀ d₁ d₂ : Fin D, V.Consistent (Γ v.1 d₁) (v.2 d₁) (Γ v.1 d₂) (v.2 d₂)) ∧
    (∀ d₁ d₂ : Fin D, V.Consistent (Γ u.1 d₁) (u.2 d₁) (Γ v.1 d₂) (v.2 d₂))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hne, hu, hv, hcu, hcv, hcuv⟩
    exact ⟨hne.symm, hv, hu, hcv, hcu, fun d₁ d₂ => (hcuv d₂ d₁).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The cardinality of the vertex set of `zuckermanFGLSSGraph V Γ` is `N * A ^ D`. -/
theorem card_zuckermanFGLSSGraph_verts (N D A : ℕ) :
    Fintype.card (Fin N × (Fin D → Fin A)) = N * A ^ D := by
  simp [Fintype.card_prod, Fintype.card_pi, Finset.prod_const]

/-- **Completeness of `zuckermanFGLSSGraph`:** if `V` has a proof `π` accepted on all `M` random
strings, then `zuckermanFGLSSGraph V Γ` contains a clique of size `N` (hence `ω(G_Γ) ≥ N`). -/
theorem zuckermanFGLSSGraph_complete {N D M A P : ℕ} (V : PCPVerifier M A P)
    (Γ : Fin N → Fin D → Fin M)
    (hYes : ∃ π : Fin P → Bool, ∀ r : Fin M, V.accept r (V.view π r) = true) :
    N ≤ (zuckermanFGLSSGraph V Γ).cliqueNum := by
  obtain ⟨π, hπ⟩ := hYes
  let f : Fin N → Fin N × (Fin D → Fin A) := fun x => (x, fun d => V.view π (Γ x d))
  let C : Finset (Fin N × (Fin D → Fin A)) := Finset.univ.image f
  have hfinj : Function.Injective f := by
    intro x₁ x₂ h
    exact congrArg Prod.fst h
  have hCcard : C.card = N := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hCclique : (zuckermanFGLSSGraph V Γ).IsClique (C : Set (Fin N × (Fin D → Fin A))) := by
    intro u hu v hv hne
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hv
    have hxne : x₁ ≠ x₂ := fun h => hne (by subst h; rfl)
    exact ⟨hxne, fun d => hπ (Γ x₁ d), fun d => hπ (Γ x₂ d),
      fun d₁ d₂ => V.consistent_view π (Γ x₁ d₁) (Γ x₁ d₂),
      fun d₁ d₂ => V.consistent_view π (Γ x₂ d₁) (Γ x₂ d₂),
      fun d₁ d₂ => V.consistent_view π (Γ x₁ d₁) (Γ x₂ d₂)⟩
  have hle := hCclique.card_le_cliqueNum
  omega

/-- Upper bound `ω(G_Γ) ≤ N`: no two vertices sharing the same first coordinate `x : Fin N` are
adjacent in `zuckermanFGLSSGraph V Γ`. -/
theorem zuckermanFGLSSGraph_cliqueNum_le_left {N D M A P : ℕ} (V : PCPVerifier M A P)
    (Γ : Fin N → Fin D → Fin M) :
    (zuckermanFGLSSGraph V Γ).cliqueNum ≤ N := by
  obtain ⟨C, hCclique, hCcard⟩ := (zuckermanFGLSSGraph V Γ).exists_isNClique_cliqueNum
  have hinj : Set.InjOn Prod.fst (C : Set (Fin N × (Fin D → Fin A))) := by
    intro u hu v hv heq
    by_contra hne
    exact (hCclique hu hv hne).1 heq
  have hle : C.card ≤ Fintype.card (Fin N) := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  rw [hCcard, Fintype.card_fin] at hle
  exact hle

/-- **Soundness of `zuckermanFGLSSGraph`:** if `Γ` is a `(K, ε)`-disperser (`2 ≤ K`, `1 ≤ M`) and
every proof `π` passes at most `s · M` random strings with `s < 1 - ε`, then every clique in
`zuckermanFGLSSGraph V Γ` has size strictly less than `K` (`ω(G_Γ) < K`). -/
theorem zuckermanFGLSSGraph_sound {N D M A P : ℕ} (V : PCPVerifier M A P)
    (Γ : Fin N → Fin D → Fin M) {K : ℕ} {ε s : ℚ}
    (hK : 2 ≤ K) (hM : 1 ≤ M)
    (hdisp : IsDisperser Γ K ε) (hs_lt : s < 1 - ε)
    (hNo : ∀ π : Fin P → Bool,
      ((Finset.univ.filter fun r : Fin M => V.accept r (V.view π r) = true).card : ℚ) ≤
        s * (M : ℚ)) :
    (zuckermanFGLSSGraph V Γ).cliqueNum < K := by
  classical
  obtain ⟨C, hCclique, hCcard⟩ := (zuckermanFGLSSGraph V Γ).exists_isNClique_cliqueNum
  by_contra hge
  have hCK : K ≤ C.card := by omega
  have hC2 : 2 ≤ C.card := le_trans hK hCK
  -- Every vertex in `C` has a distinct partner in `C` because `|C| ≥ 2`.
  have hpartner : ∀ u ∈ C, ∃ v ∈ C, u ≠ v := by
    intro u hu
    have hgt : 1 < C.card := by omega
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne hgt u
    exact ⟨w, hw, hne.symm⟩
  -- Stitch all local views in `C` into a single global proof `π_C`.
  let πC : Fin P → Bool := fun i =>
    decide (∃ u ∈ C, ∃ d : Fin D, V.reads (Γ u.1 d) (u.2 d) i = some true)
  -- `πC` agrees with every transcript `(Γ u.1 d, u.2 d)` for `u ∈ C`.
  have hagree : ∀ u ∈ C, ∀ d : Fin D, ∀ i : Fin P, ∀ b : Bool,
      V.reads (Γ u.1 d) (u.2 d) i = some b → πC i = b := by
    intro u hu d i b hread
    cases b with
    | true =>
        simp only [πC, decide_eq_true_eq]
        exact ⟨u, hu, d, hread⟩
    | false =>
        simp only [πC, decide_eq_false_iff_not]
        rintro ⟨w, hw, d', hread'⟩
        by_cases huw : u = w
        · subst huw
          obtain ⟨v, hv, hne⟩ := hpartner u hu
          have hcons := (hCclique hu hv hne).2.2.2.1 d d'
          exact Bool.false_ne_true (hcons i false true hread hread')
        · have hcons := (hCclique hu hw huw).2.2.2.2.2 d d'
          exact Bool.false_ne_true (hcons i false true hread hread')
  -- Project `C` injectively to `S = C.image Prod.fst ⊆ Fin N`.
  let S : Finset (Fin N) := C.image Prod.fst
  have hinj : Set.InjOn Prod.fst (C : Set (Fin N × (Fin D → Fin A))) := by
    intro u hu v hv heq
    by_contra hne
    exact (hCclique hu hv hne).1 heq
  have hScard : S.card = C.card := Finset.card_image_of_injOn hinj
  have hSK : K ≤ S.card := by omega
  -- Every random string `r ∈ disperserImage Γ S` is accepted under `πC`.
  have hacc_sub : disperserImage Γ S ⊆
      Finset.univ.filter (fun r : Fin M => V.accept r (V.view πC r) = true) := by
    intro r hr
    rw [mem_disperserImage] at hr
    obtain ⟨x, hxS, d, rfl⟩ := hr
    obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨v, hvC, hne⟩ := hpartner u huC
    have huacc : V.accept (Γ u.1 d) (u.2 d) = true := (hCclique huC hvC hne).2.1 d
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, V.accept_of_agrees πC (Γ u.1 d) (u.2 d) huacc (hagree u huC d)⟩
  have hdisp_bound := hdisp S hSK
  have hcard_le : ((disperserImage Γ S).card : ℚ) ≤
      ((Finset.univ.filter fun r : Fin M => V.accept r (V.view πC r) = true).card : ℚ) := by
    exact_mod_cast Finset.card_le_card hacc_sub
  have hsound := hNo πC
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hstrict : s * (M : ℚ) < (1 - ε) * (M : ℚ) := mul_lt_mul_of_pos_right hs_lt hMpos
  linarith

/-- **Exact Completeness & Soundness Clique-Gap Amplification (`zuck07_disperser_fglss_clique_gap`):**
Bundled YES/NO dichotomy for `zuckermanFGLSSGraph V Γ`. -/
theorem zuck07_disperser_fglss_clique_gap {N D M A P : ℕ} (V : PCPVerifier M A P)
    (Γ : Fin N → Fin D → Fin M) {K : ℕ} {ε s : ℚ}
    (hK : 2 ≤ K) (hM : 1 ≤ M) (hdisp : IsDisperser Γ K ε) (hs_lt : s < 1 - ε) :
    ((∃ π : Fin P → Bool, ∀ r : Fin M, V.accept r (V.view π r) = true) →
      (zuckermanFGLSSGraph V Γ).cliqueNum = N) ∧
    ((∀ π : Fin P → Bool,
        ((Finset.univ.filter fun r : Fin M => V.accept r (V.view π r) = true).card : ℚ) ≤
          s * (M : ℚ)) →
      (zuckermanFGLSSGraph V Γ).cliqueNum < K) := by
  refine ⟨fun hYes => le_antisymm (zuckermanFGLSSGraph_cliqueNum_le_left V Γ)
      (zuckermanFGLSSGraph_complete V Γ hYes),
    fun hNo => zuckermanFGLSSGraph_sound V Γ hK hM hdisp hs_lt hNo⟩

/-- **Zuckerman Disperser-Amplified Chromatic Graph `H_Γ(G₀)`:**
Given a base graph `G₀ : SimpleGraph (Fin M)` and a bipartite graph `Γ : Fin N → Fin D → Fin M`,
vertices are `Fin N`, and two vertices `x₁, x₂ : Fin N` are adjacent iff there exists a seed
`d : Fin D` such that `G₀.Adj (Γ x₁ d) (Γ x₂ d)`. -/
def zuckermanColoringGraph {N D M : ℕ} (G₀ : SimpleGraph (Fin M))
    (Γ : Fin N → Fin D → Fin M) : SimpleGraph (Fin N) where
  Adj x₁ x₂ := ∃ d : Fin D, G₀.Adj (Γ x₁ d) (Γ x₂ d)
  symm := ⟨fun _ _ ⟨d, hd⟩ => ⟨d, hd.symm⟩⟩
  loopless := ⟨fun _ ⟨_, hd⟩ => G₀.loopless.irrefl _ hd⟩

/-- **Completeness of `zuckermanColoringGraph`:** if `χ(G₀) ≤ C`, then `χ(H_Γ(G₀)) ≤ C ^ D` via
the tuple coloring `x ↦ (d ↦ col (Γ x d))`. -/
theorem zuckermanColoringGraph_complete {N D M C : ℕ} (G₀ : SimpleGraph (Fin M))
    (Γ : Fin N → Fin D → Fin M) (hcol : chromaticNum G₀ ≤ C) :
    chromaticNum (zuckermanColoringGraph G₀ Γ) ≤ C ^ D := by
  obtain ⟨c, hc⟩ := chromaticNum_spec G₀
  let cLift : Fin M → Fin C := fun y => ⟨(c y).1, lt_of_lt_of_le (c y).2 hcol⟩
  have hcLift : IsProperColoring G₀ cLift := by
    intro u v huv heq
    apply hc u v huv
    exact Fin.ext (by simpa [cLift] using congrArg Fin.val heq)
  let eqv : (Fin D → Fin C) ≃ Fin (C ^ D) :=
    (Fintype.equivFin (Fin D → Fin C)).trans
      (finCongr (by simp [Fintype.card_pi, Finset.prod_const]))
  refine chromaticNum_le_of_isKColorable ⟨fun x => eqv (fun d => cLift (Γ x d)), ?_⟩
  intro x₁ x₂ ⟨d, hd⟩ heq
  have hfun : (fun d' : Fin D => cLift (Γ x₁ d')) = (fun d' : Fin D => cLift (Γ x₂ d')) :=
    eqv.injective heq
  exact hcLift (Γ x₁ d) (Γ x₂ d) hd (congrFun hfun d)

/-- **Soundness of `zuckermanColoringGraph`:** if `Γ` is a `(K, ε)`-disperser and
`D · α(G₀) < (1 - ε) · M`, then `α(H_Γ(G₀)) < K`, and hence `N ≤ (K - 1) · χ(H_Γ(G₀))`. -/
theorem zuckermanColoringGraph_sound {N D M K : ℕ} {ε : ℚ} (G₀ : SimpleGraph (Fin M))
    (Γ : Fin N → Fin D → Fin M) (hdisp : IsDisperser Γ K ε)
    (halpha : (D : ℚ) * (G₀.indepNum : ℚ) < (1 - ε) * (M : ℚ)) :
    (zuckermanColoringGraph G₀ Γ).indepNum < K ∧
      N ≤ (K - 1) * chromaticNum (zuckermanColoringGraph G₀ Γ) := by
  obtain ⟨S, hSind, hScard⟩ := (zuckermanColoringGraph G₀ Γ).exists_isNIndepSet_indepNum
  have hlt : (zuckermanColoringGraph G₀ Γ).indepNum < K := by
    by_contra hge
    have hSK : K ≤ S.card := by omega
    have hdisp_bound := hdisp S hSK
    have hslice : ∀ d : Fin D, (S.image fun x => Γ x d).card ≤ G₀.indepNum := by
      intro d
      have hind : G₀.IsIndepSet ((S.image fun x => Γ x d) : Set (Fin M)) := by
        intro u hu v hv hne hadj
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hv
        have hxne : x₁ ≠ x₂ := fun h => hne (by subst h; rfl)
        exact hSind hx₁ hx₂ hxne ⟨d, hadj⟩
      exact hind.card_le_indepNum
    have hsub : disperserImage Γ S ⊆ Finset.univ.biUnion (fun d : Fin D => S.image fun x => Γ x d) := by
      intro y hy
      rw [mem_disperserImage] at hy
      obtain ⟨x, hx, d, rfl⟩ := hy
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, Finset.mem_image_of_mem _ hx⟩
    have hcard_le : (disperserImage Γ S).card ≤ D * G₀.indepNum := by
      calc (disperserImage Γ S).card
          ≤ (Finset.univ.biUnion fun d : Fin D => S.image fun x => Γ x d).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ d : Fin D, (S.image fun x => Γ x d).card := Finset.card_biUnion_le
        _ ≤ ∑ _d : Fin D, G₀.indepNum := Finset.sum_le_sum fun d _ => hslice d
        _ = D * G₀.indepNum := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcard_leQ : ((disperserImage Γ S).card : ℚ) ≤ (D : ℚ) * (G₀.indepNum : ℚ) := by
      exact_mod_cast hcard_le
    linarith
  refine ⟨hlt, ?_⟩
  have hprod := card_le_indepNum_mul_chromaticNum (zuckermanColoringGraph G₀ Γ)
  rw [Fintype.card_fin] at hprod
  have hle : (zuckermanColoringGraph G₀ Γ).indepNum ≤ K - 1 := by omega
  exact le_trans hprod (Nat.mul_le_mul_right _ hle)

/-- **Exact Completeness & Soundness Chromatic-Gap Amplification
(`zuck07_disperser_chromatic_graph_gap`):** bundled YES/NO dichotomy for
`zuckermanColoringGraph G₀ Γ`. -/
theorem zuck07_disperser_chromatic_graph_gap {N D M K C : ℕ} {ε : ℚ}
    (G₀ : SimpleGraph (Fin M)) (Γ : Fin N → Fin D → Fin M)
    (hdisp : IsDisperser Γ K ε) :
    (chromaticNum G₀ ≤ C → chromaticNum (zuckermanColoringGraph G₀ Γ) ≤ C ^ D) ∧
    ((D : ℚ) * (G₀.indepNum : ℚ) < (1 - ε) * (M : ℚ) →
      (zuckermanColoringGraph G₀ Γ).indepNum < K ∧
        N ≤ (K - 1) * chromaticNum (zuckermanColoringGraph G₀ Γ)) :=
  ⟨fun hcol => zuckermanColoringGraph_complete G₀ Γ hcol,
   fun halpha => zuckermanColoringGraph_sound G₀ Γ hdisp halpha⟩

end ZuckermanFGLSSGraph

end PNP.Zuck07DisperserAndFGLSSCore

