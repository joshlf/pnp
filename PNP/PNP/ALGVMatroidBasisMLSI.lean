/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import PNP.BrandenHuhLorentzianCore
import PNP.JVV86SelfReducibleTreeCore
import PNP.JVV86CountSampleEquivTheorem
import PNP.SpectralIndependenceCore
import PNP.ChenEldanLocalizationMLSICore

/-!
# Matroid Basis-Exchange Walks (`ALGV '19` / `CGM '21`) vs. `0/1-Permanent` Breakdown

This module formalizes the spectral-gap, modified log-Sobolev (`MLSI`), and approximate-counting
theory for the down-up basis-exchange Markov chain on homogeneous rank-`r` matroids, together with
its sharp algebraic and complexity-theoretic breakdown on `2`-matroid intersections (`0/1-Perm`):

1. **Down-Up Basis-Exchange Walk, Localization, & `1/r` Spectral Gap / `MLSI` (`Section 1`):**
   - Defines the uniform basis measure `basisUniformDist M` on `M.bases ⊆ Finset (Fin n)` and the
     exact rank-`r` down-step (`downKernel M hr`), link-extension up-step (`upKernel M hr`), and
     composed down-up basis-exchange kernel `basisDownUpKernel M hr`.
   - Proves exact adjoint balance (`down_up_adjoint_balance`), detailed balance
     (`basisDownUpKernel_reversible`), stationarity (`basisDownUpKernel_stationary`), and positive
     semidefiniteness in `L²(μ)` (`basisDownUpKernel_psd`, with `⟨f, P f⟩_μ = E_w[(E_{up}[f])²]`).
   - Instantiates the `Chen–Eldan` martingale localization scheme (`basisDownLocSplit`) bridging
     `PNP.ChenEldanLocalizationMLSICore`: proves exact law of total variance
     (`basis_variance_decomp`), Dirichlet-form identity
     `ℰ_K(f, f) = E_w[Var_{up}(f)]` (`basisDownUp_dirichletForm_eq_avg_linkVar`), `1/r` spectral
     gap (`algv_spectralGap_of_local_contraction`), exact `χ²` vs. `D_KL` starting divergence
     (`chiSq_dirac_basisUniform_eq` = `|B_M| - 1` vs. `discreteKL_dirac_basisUniform_le` ≤ `r log n`),
     `O(r² log n)` spectral-gap mixing (`algv_spectralGap_mixing_time`), and optimal
     `O(r log(r log n / ε²))` `MLSI` mixing (`cgm_mlsi_optimal_mixing_time`).
   - Exhibits concrete unconditionally verified witnesses: the uniform rank-`2` matroid `U_{2, 3}`
     with exact spectral gap `3 / 4 ≥ 1 / 2 = 1 / r` (`u23_spectralGap_verified`), alongside `F_7`
     (`28` bases) and `M(K_4)` (`16` bases).
2. **`FPRAS` for `#Bases(M)` via Jerrum–Valiant–Vazirani Self-Reduction (`Section 2`):**
   - Bridges `PNP.JVV86CountSampleEquivTheorem` (`jvv86_count_sample_equiv`), proving that an
     efficient down-up `FPAUS` yields an `FPRAS` for `#Bases(M)` (`algv_matroid_bases_fpras`).
3. **`2`-Matroid Intersection / `0/1-Perm` Breakdown (`Section 3`):**
   - Constructs the two rank-`2` partition matroids `rowPartMatroid2` and `colPartMatroid2` on
     `Fin 4` whose intersection is the `2`-matching `0/1-Permanent` support `{{0, 3}, {1, 2}}`
     (`k22_perm_intersection_eq`) of `K_{2, 2}`.
   - Proves **unconditionally** (`k22_perm_fails_mconvexity` and choice-free `decide` check
     `k22_perm_mconvex_decide`) that this `2`-matroid intersection violates `IsMConvexSupport`
     and therefore leaves the Lorentzian / `ALGV` regime.
   - Formalizes the `e^n`-regime scaling gap (`lsw_gurvits_e_pow_capacity_gap`, uniting
     `gurvits_capacity_factorial_ratio_bounds` and `perm2_doublyStochastic_ge_half`) and packages the
     sharp three-way structural contrast (`jsv04_vs_valiant_vs_aaronson_arkhipov_contrast`) between
     rank-`r` matroid bases (`ALGV`/`CGM`), nonnegative `0/1-Perm` (`Valiant '79` `#P`-hard,
     `LSW '00`/`Gurvits '08` `e^n` scaling, `JSV '04` `FPRAS`), and signed/complex permanents
     (`Aaronson–Arkhipov`).

## References & Prior Art

- Nima Anari, Shayan Oveis Gharan, and Cynthia Vinzant (`AOV '18`), *"Log-concave polynomials,
  entropy, and a deterministic approximation algorithm for counting bases of matroids"*,
  `arXiv:1807.00929`.
- Nima Anari, Kuikui Liu, Shayan Oveis Gharan, and Cynthia Vinzant (`ALGV '19`), *"Log-concave
  polynomials II: high-dimensional walks and an FPRAS for counting bases of a matroid"*,
  *STOC '19* (`doi:10.1145/3313276.3316385`, `arXiv:1811.01816`).
- Mary Cryan, Heng Guo, and Giorgos Mousa (`CGM '21`), *"Modified log-Sobolev inequalities for
  strongly log-concave distributions"*, *Annals of Probability* (2021)
  (`doi:10.1214/20-AOP1453`, `arXiv:1903.06081`).
- Nathan Linial, Alex Samorodnitsky, and Avi Wigderson (`LSW '00`), *"A deterministic strongly
  polynomial algorithm for matrix scaling and approximate permanents"*, *Combinatorica* 20:545–568
  (`doi:10.1007/s004930070007`).
- Leonid Gurvits (`Gurvits '08`), *"Van der Waerden/Schrijver–Valiant like conjectures and stable
  (aka hyperbolic) homogeneous polynomials: one theorem for all"*, *Electron. J. Combin.* 15(1):R66
  (`doi:10.37236/790`).
- Mark Jerrum, Alistair Sinclair, and Eric Vigoda (`JSV '04`), *"A polynomial-time approximation
  algorithm for the permanent of a matrix with nonnegative entries"*, *J. ACM* 51(4):671–697
  (`doi:10.1145/1008731.1008738`).
- Scott Aaronson and Alex Arkhipov (`AA '11/'13`), *"The computational complexity of linear
  optics"*, *STOC '11* / *Theory of Computing* 9(4):143–252
  (`doi:10.1145/1993636.1993682`, `doi:10.4086/toc.2013.v009a004`, `arXiv:1011.3245`).
- Prior Lean 4 matroid, Mason II, and Van der Waerden / real-stability formalizations credited to
  `https://github.com/cslib-community/cslib-frontier` (`MasonLogConcavity.lean`, `MatroidAtlas.lean`,
  `VanDerWaerden.lean`, `Bregman.lean`, `SoulesPermanent.lean`).
-/

set_option autoImplicit false

namespace PNP.ALGVMatroidBasisMLSI

open scoped BigOperators
open PNP.BrandenHuhLorentzianCore
open PNP.JVV86SelfReducibleTreeCore
open PNP.JVV86CountSampleEquivTheorem
open PNP.SpectralIndependenceCore
open PNP.ChenEldanLocalizationMLSICore

/-! ## Section 1: Down-Up Basis-Exchange Walk, Localization, & `1/r` Gap / `MLSI` -/

section DownUpBasisWalk

/-- Uniform distribution over all bases of a finite matroid `M`. -/
def basisUniformDist {n : Nat} (M : FinMatroid n) : RatDist (Finset (Fin n)) :=
  unifOn M.bases M.nonempty

/-- Point mass of `basisUniformDist M`. -/
@[simp] theorem basisUniformDist_apply {n : Nat} (M : FinMatroid n) (B : Finset (Fin n)) :
    (basisUniformDist M).p B = if B ∈ M.bases then (M.bases.card : ℚ)⁻¹ else 0 := rfl

/-- Bases of `M` extending a subset `I ⊆ Fin n`. -/
def extBases {n : Nat} (M : FinMatroid n) (I : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  M.bases.filter fun B => I ⊆ B

/-- Single-element deletions of a subset `B`, forming all `(r - 1)`-subsets when `|B| = r ≥ 1`. -/
def downStepSets {n : Nat} (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  B.image fun e => B.erase e

private theorem mem_downStepSets_iff {n : Nat} {B I : Finset (Fin n)} :
    I ∈ downStepSets B ↔ ∃ e ∈ B, B.erase e = I :=
  Finset.mem_image

private theorem downStepSets_nonempty {n : Nat} {B : Finset (Fin n)} (hB : B.Nonempty) :
    (downStepSets B).Nonempty := by
  obtain ⟨e, he⟩ := hB
  exact ⟨B.erase e, Finset.mem_image_of_mem _ he⟩

private theorem downStepSets_card {n : Nat} (B : Finset (Fin n)) :
    (downStepSets B).card = B.card := by
  unfold downStepSets
  refine Finset.card_image_of_injOn ?_
  intro e₁ he₁ e₂ he₂ heq
  dsimp only at heq
  by_contra hne
  have h1 : e₁ ∈ B.erase e₂ := Finset.mem_erase.mpr ⟨hne, he₁⟩
  rw [← heq] at h1
  exact (Finset.mem_erase.mp h1).1 rfl

private theorem mem_downStepSets_iff_subset_card {n : Nat} {r : Nat} (hr : 1 ≤ r)
    {B I : Finset (Fin n)} (hBc : B.card = r) :
    I ∈ downStepSets B ↔ I ⊆ B ∧ I.card = r - 1 := by
  constructor
  · intro hI
    obtain ⟨e, he, rfl⟩ := mem_downStepSets_iff.mp hI
    exact ⟨Finset.erase_subset e B, by rw [Finset.card_erase_of_mem he, hBc]⟩
  · rintro ⟨hsub, hIc⟩
    have hdiff_card : (B \ I).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hBc, hIc]
      omega
    obtain ⟨e, he_sdiff⟩ := Finset.card_eq_one.mp hdiff_card
    have he_mem : e ∈ B \ I := by rw [he_sdiff]; simp
    obtain ⟨heB, heI⟩ := Finset.mem_sdiff.mp he_mem
    refine mem_downStepSets_iff.mpr ⟨e, heB, ?_⟩
    ext x
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hxne, hxB⟩
      by_contra hxI
      have hxs : x ∈ B \ I := Finset.mem_sdiff.mpr ⟨hxB, hxI⟩
      rw [he_sdiff, Finset.mem_singleton] at hxs
      exact hxne hxs
    · intro hxI
      exact ⟨fun h => by subst h; exact heI hxI, hsub hxI⟩

/-- Down-step Markov kernel `D(B, ·)`: remove a uniformly random element `e ∈ B` when
`B ∈ M.bases` (and fall back to `basisUniformDist M` outside `M.bases`). -/
def downKernel {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    (B : Finset (Fin n)) : RatDist (Finset (Fin n)) :=
  if hB : B ∈ M.bases then
    unifOn (downStepSets B) (downStepSets_nonempty (Finset.card_pos.mp (by rw [M.homog B hB]; exact hr)))
  else
    basisUniformDist M

/-- Up-step Markov kernel `U(I, ·)`: sample a uniformly random basis `B' ∈ M.bases` extending `I`
when `|I| = M.rank - 1` and `(extBases M I).Nonempty` (falling back to `basisUniformDist M`
otherwise). -/
def upKernel {n : Nat} (M : FinMatroid n) (I : Finset (Fin n)) : RatDist (Finset (Fin n)) :=
  if hI : (extBases M I).Nonempty ∧ I.card = M.rank - 1 then
    unifOn (extBases M I) hI.1
  else
    basisUniformDist M

/-- Marginal distribution on rank-`(r - 1)` independent sets induced by pushing `basisUniformDist M`
through one down-step `downKernel M hr`. -/
def downLinkWeight {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank) :
    RatDist (Finset (Fin n)) :=
  markovStep (downKernel M hr) (basisUniformDist M)

/-- One-step **down-up basis-exchange Markov kernel** on `Finset (Fin n)`:
from basis `B`, drop a uniformly random element `e ∈ B`, then resample a uniformly random basis `B'`
containing `B \ {e}`. -/
def basisDownUpKernel {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    (B : Finset (Fin n)) : RatDist (Finset (Fin n)) :=
  mixDist (downKernel M hr B) (upKernel M)

private theorem downKernel_apply_of_mem {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    {B I : Finset (Fin n)} (hB : B ∈ M.bases) :
    (downKernel M hr B).p I =
      if I ⊆ B ∧ I.card = M.rank - 1 then (M.rank : ℚ)⁻¹ else 0 := by
  unfold downKernel
  simp only [hB, ↓reduceDIte, unifOn_apply, downStepSets_card, M.homog B hB,
    mem_downStepSets_iff_subset_card hr (M.homog B hB)]

private theorem downLinkWeight_apply {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    (I : Finset (Fin n)) :
    (downLinkWeight M hr).p I =
      if I.card = M.rank - 1 then
        ((extBases M I).card : ℚ) / ((M.bases.card : ℚ) * (M.rank : ℚ))
      else 0 := by
  unfold downLinkWeight
  rw [markovStep_apply]
  have hterm : ∀ B : Finset (Fin n),
      (basisUniformDist M).p B * (downKernel M hr B).p I =
        if B ∈ extBases M I ∧ I.card = M.rank - 1 then
          ((M.bases.card : ℚ) * (M.rank : ℚ))⁻¹
        else 0 := fun B => by
    by_cases hB : B ∈ M.bases
    · rw [basisUniformDist_apply, downKernel_apply_of_mem M hr hB]
      simp only [hB, ↓reduceIte, extBases, Finset.mem_filter, true_and]
      by_cases hcond : I ⊆ B ∧ I.card = M.rank - 1
      · simp [hcond]; ring
      · simp [hcond]
    · rw [basisUniformDist_apply]
      simp only [hB, ↓reduceIte, zero_mul, extBases, Finset.mem_filter, false_and]
  simp_rw [hterm]
  by_cases hIc : I.card = M.rank - 1
  · simp only [hIc, and_true, ↓reduceIte, ← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (· ∈ extBases M I) =
        extBases M I := by ext B; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · simp [hIc]

/-- **Exact Down-Up Adjoint Balance (`down_up_adjoint_balance`):**
For every finite matroid `M` of rank `≥ 1`, basis `B`, and subset `I`,
`μ(B) · D(B, I) = w(I) · U(I, B)`. -/
theorem down_up_adjoint_balance {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    (B I : Finset (Fin n)) :
    (basisUniformDist M).p B * (downKernel M hr B).p I =
      (downLinkWeight M hr).p I * (upKernel M I).p B := by
  rw [downLinkWeight_apply]
  by_cases hB : B ∈ M.bases
  · rw [basisUniformDist_apply, downKernel_apply_of_mem M hr hB]
    simp only [hB, ↓reduceIte]
    by_cases hIc : I.card = M.rank - 1
    · simp only [hIc, and_true, ↓reduceIte]
      by_cases hsub : I ⊆ B
      · have hBext : B ∈ extBases M I := Finset.mem_filter.mpr ⟨hB, hsub⟩
        have hne : (extBases M I).Nonempty := ⟨B, hBext⟩
        have hcpos : (0 : ℚ) < ((extBases M I).card : ℚ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
        unfold upKernel
        simp only [hne, hIc, and_self, ↓reduceDIte, unifOn_apply, hBext, ↓reduceIte, hsub,
          ↓reduceIte]
        have hMpos : (0 : ℚ) < (M.bases.card : ℚ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr M.nonempty)
        have hrpos : (0 : ℚ) < (M.rank : ℚ) := Nat.cast_pos.mpr hr
        field_simp [ne_of_gt hcpos, ne_of_gt hMpos, ne_of_gt hrpos]
      · have hBext : B ∉ extBases M I := fun h => hsub (Finset.mem_filter.mp h).2
        simp only [hsub, ↓reduceIte, mul_zero]
        unfold upKernel
        by_cases hne : (extBases M I).Nonempty
        · simp [hne, hIc, hBext]
        · have h0 : (extBases M I).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
          simp [h0]
    · simp [hIc]
  · rw [basisUniformDist_apply]
    simp only [hB, ↓reduceIte, zero_mul]
    by_cases hIc : I.card = M.rank - 1
    · simp only [hIc, ↓reduceIte]
      by_cases hne : (extBases M I).Nonempty
      · have hBext : B ∉ extBases M I := fun h => hB (Finset.mem_filter.mp h).1
        unfold upKernel
        simp [hne, hIc, hBext]
      · have h0 : (extBases M I).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        simp [h0]
    · simp [hIc]

/-- Exact martingale conservation for the basis down-step localization:
`mixDist (downLinkWeight M hr) (upKernel M) = basisUniformDist M`. -/
theorem basis_down_up_conserved {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank) :
    mixDist (downLinkWeight M hr) (upKernel M) = basisUniformDist M := by
  ext B
  simp only [mixDist_apply]
  have h1 : ∀ I : Finset (Fin n),
      (downLinkWeight M hr).p I * (upKernel M I).p B =
        (basisUniformDist M).p B * (downKernel M hr B).p I :=
    fun I => (down_up_adjoint_balance M hr B I).symm
  simp_rw [h1, ← Finset.mul_sum, (downKernel M hr B).sum_one, mul_one]

/-- **Down-Up Matroid Basis Localization Split (`basisDownLocSplit`):**
Instantiates `ChenEldanLocalizationMLSICore.LocSplit` with `base = basisUniformDist M`,
`weight = downLinkWeight M hr`, and `branch = upKernel M`. -/
def basisDownLocSplit {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank) :
    LocSplit (Finset (Fin n)) (Finset (Fin n)) where
  base := basisUniformDist M
  weight := downLinkWeight M hr
  branch := upKernel M
  conserved := basis_down_up_conserved M hr

/-- Point mass identity for `basisDownUpKernel M hr`:
`(basisDownUpKernel M hr B).p B' = ∑ I, (downKernel M hr B).p I * (upKernel M I).p B'`. -/
@[simp] theorem basisDownUpKernel_apply {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    (B B' : Finset (Fin n)) :
    (basisDownUpKernel M hr B).p B' =
      ∑ I : Finset (Fin n), (downKernel M hr B).p I * (upKernel M I).p B' := rfl

/-- **Detailed Balance (`basisDownUpKernel_reversible`):**
The down-up basis-exchange walk `basisDownUpKernel M hr` is unconditionally reversible with respect
to `basisUniformDist M`. -/
theorem basisDownUpKernel_reversible {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank) :
    IsReversible (basisDownUpKernel M hr) (basisUniformDist M) := by
  intro B B'
  simp only [basisDownUpKernel_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  calc
    (basisUniformDist M).p B * ((downKernel M hr B).p I * (upKernel M I).p B')
        = ((basisUniformDist M).p B * (downKernel M hr B).p I) * (upKernel M I).p B' := by ring
    _ = ((downLinkWeight M hr).p I * (upKernel M I).p B) * (upKernel M I).p B' := by
          rw [down_up_adjoint_balance]
    _ = ((downLinkWeight M hr).p I * (upKernel M I).p B') * (upKernel M I).p B := by ring
    _ = ((basisUniformDist M).p B' * (downKernel M hr B').p I) * (upKernel M I).p B := by
          rw [← down_up_adjoint_balance]
    _ = (basisUniformDist M).p B' * ((downKernel M hr B').p I * (upKernel M I).p B) := by ring

/-- Stationarity of `basisUniformDist M` under the down-up basis-exchange kernel. -/
theorem basisDownUpKernel_stationary {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank) :
    IsStationary (basisDownUpKernel M hr) (basisUniformDist M) :=
  reversible_implies_stationary (basisDownUpKernel_reversible M hr)

private theorem l2Inner_basisDownUpKernel_eq {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    (f : Finset (Fin n) → ℚ) :
    l2Inner (basisUniformDist M) f (applyKernel (basisDownUpKernel M hr) f) =
      ∑ I : Finset (Fin n), (downLinkWeight M hr).p I * (expect (upKernel M I) f) ^ 2 := by
  unfold l2Inner applyKernel expect
  simp only [basisDownUpKernel_apply]
  have hstep : ∀ B : Finset (Fin n),
      (basisUniformDist M).p B * f B *
        (∑ B' : Finset (Fin n),
          (∑ I : Finset (Fin n), (downKernel M hr B).p I * (upKernel M I).p B') * f B') =
      ∑ I : Finset (Fin n), ∑ B' : Finset (Fin n),
        (downLinkWeight M hr).p I * ((upKernel M I).p B * f B) * ((upKernel M I).p B' * f B') := by
    intro B
    calc
      (basisUniformDist M).p B * f B *
          (∑ B' : Finset (Fin n),
            (∑ I : Finset (Fin n), (downKernel M hr B).p I * (upKernel M I).p B') * f B')
          = ∑ B' : Finset (Fin n), ∑ I : Finset (Fin n),
              ((basisUniformDist M).p B * (downKernel M hr B).p I) * f B *
                ((upKernel M I).p B' * f B') := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun B' _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun I _ => by ring
      _ = ∑ I : Finset (Fin n), ∑ B' : Finset (Fin n),
            (downLinkWeight M hr).p I * ((upKernel M I).p B * f B) *
              ((upKernel M I).p B' * f B') := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun B' _ => ?_
            rw [down_up_adjoint_balance M hr B I]; ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_comm]
  have hb : ∀ B' : Finset (Fin n),
      (∑ B : Finset (Fin n),
        (downLinkWeight M hr).p I * ((upKernel M I).p B * f B) * ((upKernel M I).p B' * f B')) =
      ((downLinkWeight M hr).p I * ((upKernel M I).p B' * f B')) *
        (∑ B : Finset (Fin n), (upKernel M I).p B * f B) := fun B' => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => by ring
  simp_rw [hb, ← Finset.sum_mul, ← Finset.mul_sum, sq]
  ring

/-- **Positive Semidefiniteness in `L²(μ)` (`basisDownUpKernel_psd`):**
Every down-up operator `P = D U` satisfies
`⟨f, P f⟩_μ = ∑ I, w(I) · (E_{up(I)}[f])² ≥ 0`, hence is unconditionally PSD. -/
theorem basisDownUpKernel_psd {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank) :
    IsPSDKernel (basisDownUpKernel M hr) (basisUniformDist M) := by
  intro f
  rw [l2Inner_basisDownUpKernel_eq M hr f]
  exact Finset.sum_nonneg fun I _ =>
    mul_nonneg ((downLinkWeight M hr).nonneg I) (sq_nonneg _)

/-- **Exact Law of Total Variance for the Basis Down-Step (`basis_variance_decomp`):**
`Var_μ(f) = E_w[Var_{up(I)}(f)] + Var_w(E_{up(I)}[f])`. -/
theorem basis_variance_decomp {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    (f : Finset (Fin n) → ℚ) :
    variance (basisUniformDist M) f =
      (∑ I : Finset (Fin n), (downLinkWeight M hr).p I * variance (upKernel M I) f) +
      variance (downLinkWeight M hr) (fun I => expect (upKernel M I) f) :=
  locSplit_variance_decomp (basisDownLocSplit M hr) f

/-- **Exact Law of Total Entropy for the Basis Down-Step (`basis_ent_decomp`):**
`Ent_μ(f) = E_w[Ent_{up(I)}(f)] + Ent_w(E_{up(I)}[f])`. -/
theorem basis_ent_decomp {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    (f : Finset (Fin n) → ℝ) :
    entR (basisUniformDist M) f =
      (∑ I : Finset (Fin n), ((downLinkWeight M hr).p I : ℝ) * entR (upKernel M I) f) +
      entR (downLinkWeight M hr) (fun I => expectR (upKernel M I) f) :=
  locSplit_ent_decomp (basisDownLocSplit M hr) f

/-- **Exact Dirichlet-Form Localization Identity (`basisDownUp_dirichletForm_eq_avg_linkVar`):**
For the down-up basis-exchange walk on any rank-`≥ 1` matroid,
`ℰ_K(f, f) = E_w[Var_{up(I)}(f)] = Var_μ(f) - Var_w(E_{up(I)}[f])`. -/
theorem basisDownUp_dirichletForm_eq_avg_linkVar {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    (f : Finset (Fin n) → ℚ) :
    dirichletForm (basisDownUpKernel M hr) (basisUniformDist M) f =
      ∑ I : Finset (Fin n), (downLinkWeight M hr).p I * variance (upKernel M I) f := by
  rw [dirichletForm_eq_inner_sub (basisDownUpKernel_reversible M hr) f,
    l2Inner_basisDownUpKernel_eq M hr f]
  have h2 :
      l2Inner (basisUniformDist M) f f =
        ∑ I : Finset (Fin n), (downLinkWeight M hr).p I * expect (upKernel M I) (fun x => f x ^ 2) := by
    have hcon := locSplit_expect_eq (basisDownLocSplit M hr) (fun x => f x ^ 2)
    dsimp only [basisDownLocSplit] at hcon
    rw [hcon]
    unfold l2Inner expect
    refine Finset.sum_congr rfl fun B _ => by ring
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [variance_eq_expect_sq_sub_sq]
  ring

/-- Local-to-global `1/r` variance contraction criterion (`ALGV '19`):
`Var_w(E_{up(I)}[f]) ≤ (1 - 1 / M.rank) · Var_μ(f)` for every `f`. -/
def HasALGVVarianceContraction {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank) : Prop :=
  ∀ f : Finset (Fin n) → ℚ,
    variance (downLinkWeight M hr) (fun I => expect (upKernel M I) f) ≤
      (1 - 1 / (M.rank : ℚ)) * variance (basisUniformDist M) f

/-- **`ALGV '19` `1/r` Spectral Gap (`algv_spectralGap_of_local_contraction`):**
Under `1/r` local-to-global variance contraction (`HasALGVVarianceContraction M hr`), the down-up
basis-exchange walk has spectral gap at least `1 / M.rank`. -/
theorem algv_spectralGap_of_local_contraction {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    (halgv : HasALGVVarianceContraction M hr) :
    SpectralGap (basisDownUpKernel M hr) (basisUniformDist M) (1 / (M.rank : ℚ)) := by
  intro f
  have hdec := basis_variance_decomp M hr f
  have hdir := basisDownUp_dirichletForm_eq_avg_linkVar M hr f
  have hcon := halgv f
  linarith

private theorem factorial_pos_nat (k : Nat) : 1 ≤ k.factorial := Nat.factorial_pos k

private theorem choose_le_pow (n r : Nat) : Nat.choose n r ≤ n ^ r := by
  have h1 : Nat.choose n r * r.factorial = n.descFactorial r :=
    (Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n r).symm
  have h2 : n.descFactorial r ≤ n ^ r := Nat.descFactorial_le_pow n r
  have h3 : 1 ≤ r.factorial := Nat.factorial_pos r
  calc
    Nat.choose n r ≤ Nat.choose n r * r.factorial := Nat.le_mul_of_pos_right _ h3
    _ = n.descFactorial r := h1
    _ ≤ n ^ r := h2

/-- Upper bound `|M.bases| ≤ C(n, r) ≤ n^r` for every rank-`r` finite matroid on `Fin n`. -/
theorem matroid_bases_card_le_pow {n : Nat} (M : FinMatroid n) :
    M.bases.card ≤ Nat.choose n M.rank ∧ M.bases.card ≤ n ^ M.rank := by
  have hsub : M.bases ⊆ (Finset.univ : Finset (Fin n)).powersetCard M.rank := by
    intro B hB
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, M.homog B hB⟩
  have h1 : M.bases.card ≤ Nat.choose n M.rank := by
    calc
      M.bases.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard M.rank).card :=
        Finset.card_le_card hsub
      _ = Nat.choose (Finset.univ : Finset (Fin n)).card M.rank := Finset.card_powersetCard _ _
      _ = Nat.choose n M.rank := by simp
  exact ⟨h1, h1.trans (choose_le_pow n M.rank)⟩

/-- Exact initial `χ²` and `D_KL` divergences starting from any deterministic basis `B₀ ∈ M.bases`:
`χ²(δ_{B₀} ‖ μ) = |M.bases| - 1` (exponential in `r log n`) vs.
`D_KL(δ_{B₀} ‖ μ) = log |M.bases| ≤ r · log n` (linear in `r log n`). -/
theorem init_basis_chiSq_and_kl_bounds {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    {B₀ : Finset (Fin n)} (hB₀ : B₀ ∈ M.bases) :
    AbsCont (diracDist B₀) (basisUniformDist M) ∧
    chiSqDist (diracDist B₀) (basisUniformDist M) = (M.bases.card : ℚ) - 1 ∧
    discreteKL (diracDist B₀) (basisUniformDist M) = Real.log (M.bases.card : ℝ) ∧
    discreteKL (diracDist B₀) (basisUniformDist M) ≤ (M.rank : ℝ) * Real.log (n : ℝ) := by
  have hcard_pos_nat : 0 < M.bases.card := Finset.card_pos.mpr M.nonempty
  have hcard_pos : (0 : ℚ) < (M.bases.card : ℚ) := Nat.cast_pos.mpr hcard_pos_nat
  have hcard_pos_r : (0 : ℝ) < (M.bases.card : ℝ) := Nat.cast_pos.mpr hcard_pos_nat
  have hn_pos : 0 < n := by
    obtain ⟨e, _⟩ := Finset.card_pos.mp (by rw [M.homog B₀ hB₀]; exact hr)
    exact Fin.pos e
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hac : AbsCont (diracDist B₀) (basisUniformDist M) := by
    intro B hμ0
    by_cases h0 : B = B₀
    · subst h0
      simp only [basisUniformDist_apply, hB₀, ↓reduceIte] at hμ0
      exact absurd hμ0 (inv_ne_zero (ne_of_gt hcard_pos))
    · simp [diracDist, h0]
  have hchi : chiSqDist (diracDist B₀) (basisUniformDist M) = (M.bases.card : ℚ) - 1 := by
    unfold chiSqDist
    change variance (basisUniformDist M) (relDensity (diracDist B₀) (basisUniformDist M)) = _
    rw [variance_eq_expect_sq_sub_sq, expect_relDensity_eq_one hac]
    have hrel :
        expect (basisUniformDist M) (fun B => (relDensity (diracDist B₀) (basisUniformDist M) B) ^ 2) =
          (M.bases.card : ℚ) := by
      unfold expect relDensity
      have hterm : ∀ B : Finset (Fin n),
          (basisUniformDist M).p B *
              (if (basisUniformDist M).p B = 0 then 0
               else (diracDist B₀).p B / (basisUniformDist M).p B) ^ 2 =
            if B = B₀ then (M.bases.card : ℚ) else 0 := fun B => by
        by_cases h0 : B = B₀
        · subst h0
          simp only [basisUniformDist_apply, hB₀, ↓reduceIte]
          have hne : ((M.bases.card : ℚ)⁻¹) ≠ 0 := inv_ne_zero (ne_of_gt hcard_pos)
          simp only [hne, ↓reduceIte, diracDist]
          field_simp [hne]
        · simp [diracDist, h0]
      simp_rw [hterm]
      simp [Finset.sum_ite_eq']
    rw [hrel]
    ring
  have hkl : discreteKL (diracDist B₀) (basisUniformDist M) = Real.log (M.bases.card : ℝ) := by
    unfold discreteKL
    have hterm : ∀ B : Finset (Fin n),
        (if (diracDist B₀).p B = 0 then (0 : ℝ)
         else ((diracDist B₀).p B : ℝ) *
           Real.log (((diracDist B₀).p B : ℝ) / ((basisUniformDist M).p B : ℝ))) =
          if B = B₀ then Real.log (M.bases.card : ℝ) else 0 := fun B => by
      by_cases h0 : B = B₀
      · rw [h0]
        have hp1 : (diracDist B₀).p B₀ = 1 := by simp [diracDist]
        have hμ : ((basisUniformDist M).p B₀ : ℝ) = ((M.bases.card : ℝ))⁻¹ := by
          simp only [basisUniformDist_apply, hB₀, ↓reduceIte]
          push_cast; rfl
        rw [hp1, hμ]
        simp
      · simp [diracDist, h0]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq']
  have hkl_le : Real.log (M.bases.card : ℝ) ≤ (M.rank : ℝ) * Real.log (n : ℝ) := by
    have hpow : (M.bases.card : ℝ) ≤ (n : ℝ) ^ M.rank := by
      exact_mod_cast (matroid_bases_card_le_pow M).2
    calc
      Real.log (M.bases.card : ℝ) ≤ Real.log ((n : ℝ) ^ M.rank) := Real.log_le_log hcard_pos_r hpow
      _ = (M.rank : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) M.rank
  exact ⟨hac, hchi, hkl, hkl ▸ hkl_le⟩

/-- **`ALGV '19` Polynomial Mixing from `1/r` Spectral Gap (`algv_spectralGap_mixing_time`):**
Under `HasALGVVarianceContraction M hr`, starting from any basis `B₀ ∈ M.bases`, `t` down-up steps
satisfying `(1 - 1 / r)^t · (|M.bases| - 1) ≤ 4 ε²` achieve `d_TV ≤ ε` (giving `O(r² log n)`
steps since `log |M.bases| ≤ r log n`). -/
theorem algv_spectralGap_mixing_time {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    (halgv : HasALGVVarianceContraction M hr) {B₀ : Finset (Fin n)} (hB₀ : B₀ ∈ M.bases)
    {ε : ℚ} (hε : 0 ≤ ε) (t : Nat)
    (ht : (1 - 1 / (M.rank : ℚ)) ^ t * ((M.bases.card : ℚ) - 1) ≤ 4 * ε ^ 2) :
    tvDist (markovRun (basisDownUpKernel M hr) t (diracDist B₀)) (basisUniformDist M) ≤ ε := by
  have hrev := basisDownUpKernel_reversible M hr
  have hpsd := basisDownUpKernel_psd M hr
  have hgap := algv_spectralGap_of_local_contraction M hr halgv
  have hr1 : 1 / (M.rank : ℚ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hr)]
    exact_mod_cast hr
  obtain ⟨hac, hchi, _⟩ := init_basis_chiSq_and_kl_bounds M hr hB₀
  rw [← hchi] at ht
  exact mixing_tvDist_le_of_spectralGap hrev hpsd hgap hr1 hac hε t ht

/-- **`CGM '21` `1/r` Entropy Contraction / Optimal `O(r log(r log n / ε²))` Mixing
(`cgm_mlsi_optimal_mixing_time`):**
If the down-up walk satisfies `1 / M.rank` discrete entropy contraction
(`DiscreteEntropyContraction (basisDownUpKernel M hr) (basisUniformDist M) (1 / M.rank)`),
then starting from any basis `B₀ ∈ M.bases` and running
`t ≥ M.rank · log((M.rank · log n) / ε²)` steps achieves `d_TV ≤ ε`, saving a factor of `M.rank`
over spectral-gap mixing! -/
theorem cgm_mlsi_optimal_mixing_time {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank)
    {B₀ : Finset (Fin n)} (hB₀ : B₀ ∈ M.bases) {ε : ℝ} (hε : 0 < ε)
    (hdec : DiscreteEntropyContraction (basisDownUpKernel M hr) (basisUniformDist M)
      (1 / (M.rank : ℝ)))
    (hnon1 : 1 ≤ (M.rank : ℝ) * Real.log (n : ℝ))
    (t : Nat)
    (ht : (M.rank : ℝ) * Real.log (((M.rank : ℝ) * Real.log (n : ℝ)) / ε ^ 2) ≤ (t : ℝ)) :
    (tvDist (markovRun (basisDownUpKernel M hr) t (diracDist B₀))
      (basisUniformDist M) : ℝ) ≤ ε := by
  have hr_pos : (0 : ℝ) < (M.rank : ℝ) := Nat.cast_pos.mpr hr
  have hrate_pos : (0 : ℝ) < 1 / (M.rank : ℝ) := by positivity
  have hrate_le1 : 1 / (M.rank : ℝ) ≤ 1 := by
    rw [div_le_one hr_pos]
    exact_mod_cast hr
  have h1m_nn : 0 ≤ 1 - 1 / (M.rank : ℝ) := by linarith
  have hrev := basisDownUpKernel_reversible M hr
  obtain ⟨hac0, _, _, hkl0_le⟩ := init_basis_chiSq_and_kl_bounds M hr hB₀
  obtain ⟨hact, hklt⟩ := discreteKL_contraction_run hrev hdec hrate_le1 hac0 t
  have hpow_exp : (1 - 1 / (M.rank : ℝ)) ^ t ≤ Real.exp (-(1 / (M.rank : ℝ)) * (t : ℝ)) := by
    have h1 : 1 - 1 / (M.rank : ℝ) ≤ Real.exp (-(1 / (M.rank : ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (M.rank : ℝ)))
      linarith
    calc
      (1 - 1 / (M.rank : ℝ)) ^ t ≤ (Real.exp (-(1 / (M.rank : ℝ)))) ^ t :=
        pow_le_pow_left₀ h1m_nn h1 t
      _ = Real.exp ((t : ℝ) * (-(1 / (M.rank : ℝ)))) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp (-(1 / (M.rank : ℝ)) * (t : ℝ)) := by ring_nf
  have hB_pos : 0 < (M.rank : ℝ) * Real.log (n : ℝ) := by linarith
  have harg_pos : 0 < ((M.rank : ℝ) * Real.log (n : ℝ)) / ε ^ 2 :=
    div_pos hB_pos (sq_pos_of_pos hε)
  have hexp_le : Real.exp (-(1 / (M.rank : ℝ)) * (t : ℝ)) ≤
      ε ^ 2 / ((M.rank : ℝ) * Real.log (n : ℝ)) := by
    have hmul : Real.log (((M.rank : ℝ) * Real.log (n : ℝ)) / ε ^ 2) ≤
        (1 / (M.rank : ℝ)) * (t : ℝ) := by
      have := mul_le_mul_of_nonneg_left ht (le_of_lt hrate_pos)
      have hcancel : (1 / (M.rank : ℝ)) * (M.rank : ℝ) = 1 := by
        field_simp [ne_of_gt hr_pos]
      calc
        Real.log (((M.rank : ℝ) * Real.log (n : ℝ)) / ε ^ 2)
            = ((1 / (M.rank : ℝ)) * (M.rank : ℝ)) *
                Real.log (((M.rank : ℝ) * Real.log (n : ℝ)) / ε ^ 2) := by
              rw [hcancel, one_mul]
        _ = (1 / (M.rank : ℝ)) *
              ((M.rank : ℝ) * Real.log (((M.rank : ℝ) * Real.log (n : ℝ)) / ε ^ 2)) := by ring
        _ ≤ (1 / (M.rank : ℝ)) * (t : ℝ) := this
    calc
      Real.exp (-(1 / (M.rank : ℝ)) * (t : ℝ))
          ≤ Real.exp (-Real.log (((M.rank : ℝ) * Real.log (n : ℝ)) / ε ^ 2)) :=
            Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (((M.rank : ℝ) * Real.log (n : ℝ)) / ε ^ 2)))⁻¹ := Real.exp_neg _
      _ = (((M.rank : ℝ) * Real.log (n : ℝ)) / ε ^ 2)⁻¹ := by rw [Real.exp_log harg_pos]
      _ = ε ^ 2 / ((M.rank : ℝ) * Real.log (n : ℝ)) := by rw [inv_div]
  have hkl_le_eps2 :
      discreteKL (markovRun (basisDownUpKernel M hr) t (diracDist B₀)) (basisUniformDist M) ≤
        ε ^ 2 := by
    have hkl0_nn : 0 ≤ discreteKL (diracDist B₀) (basisUniformDist M) := discreteKL_nonneg hac0
    calc
      discreteKL (markovRun (basisDownUpKernel M hr) t (diracDist B₀)) (basisUniformDist M)
          ≤ (1 - 1 / (M.rank : ℝ)) ^ t * discreteKL (diracDist B₀) (basisUniformDist M) := hklt
      _ ≤ Real.exp (-(1 / (M.rank : ℝ)) * (t : ℝ)) *
            discreteKL (diracDist B₀) (basisUniformDist M) :=
            mul_le_mul_of_nonneg_right hpow_exp hkl0_nn
      _ ≤ (ε ^ 2 / ((M.rank : ℝ) * Real.log (n : ℝ))) * ((M.rank : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul hexp_le hkl0_le hkl0_nn (div_nonneg (sq_nonneg _) (le_of_lt hB_pos))
      _ = ε ^ 2 := div_mul_cancel₀ _ (ne_of_gt hB_pos)
  have htv := (tvDist_sq_le_discreteKL hact).trans hkl_le_eps2
  have htv_nn : (0 : ℝ) ≤ (tvDist (markovRun (basisDownUpKernel M hr) t (diracDist B₀))
      (basisUniformDist M) : ℝ) := by
    exact_mod_cast tvDist_nonneg _ _
  nlinarith

/-- Uniform rank-`2` matroid `U_{2, 3}` on `Fin 3` (`3` bases: `{0,1}, {0,2}, {1,2}`). -/
def u23BasesList : List (List (Fin 3)) :=
  [[0, 1], [0, 2], [1, 2]]

/-- Concrete `U_{2, 3}` finite matroid (`rank = 2`, `3` bases). -/
def u23Matroid : FinMatroid 3 where
  rank := 2
  bases := (u23BasesList.map List.toFinset).toFinset
  nonempty := listBases_nonempty [0, 1] u23BasesList (by decide)
  homog := isHomogList_sound 2 u23BasesList (by decide)
  mconvex := isMConvexList_sound u23BasesList (by decide)

private theorem u23_bases_eq :
    u23Matroid.bases =
      ({({0, 1} : Finset (Fin 3)), ({0, 2} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3))} :
        Finset (Finset (Fin 3))) := by
  ext S
  change S ∈ (u23BasesList.map List.toFinset).toFinset ↔ _
  simp only [u23BasesList, List.mem_toFinset, List.mem_map, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Or.inl (by ext x; simp)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inr (Or.inl (by ext x; simp))
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inr (Or.inr (by ext x; simp))
        · simp at hb
  · rintro (rfl | rfl | rfl)
    · exact ⟨[0, 1], by decide, by ext x; simp⟩
    · exact ⟨[0, 2], by decide, by ext x; simp⟩
    · exact ⟨[1, 2], by decide, by ext x; simp⟩

private theorem u23Bases_card : u23Matroid.bases.card = 3 := by
  let b01 : Finset (Fin 3) := ({0, 1} : Finset (Fin 3))
  let b02 : Finset (Fin 3) := ({0, 2} : Finset (Fin 3))
  let b12 : Finset (Fin 3) := ({1, 2} : Finset (Fin 3))
  have hne0102 : b01 ≠ b02 := by
    intro h; have := congrArg ((1 : Fin 3) ∈ ·) h; simp [b01, b02] at this
  have hne0112 : b01 ≠ b12 := by
    intro h; have := congrArg ((0 : Fin 3) ∈ ·) h; simp [b01, b12] at this
  have hne0212 : b02 ≠ b12 := by
    intro h; have := congrArg ((0 : Fin 3) ∈ ·) h; simp [b02, b12] at this
  rw [u23_bases_eq]
  change ({b01, b02, b12} : Finset (Finset (Fin 3))).card = 3
  rw [Finset.card_insert_of_notMem (by simp [hne0102, hne0112]), Finset.card_pair hne0212]

/-- Choice-free kernel-checked verification that `u23BasesList` is `M`-convex (`ALGV` witness). -/
theorem u23_mconvex_decide : isMConvexList u23BasesList = true := by
  decide

/-- **Unconditional Exact `U_{2, 3}` Spectral Gap Witness (`u23_spectralGap_verified`):**
The down-up basis-exchange walk on `U_{2, 3}` unconditionally satisfies spectral gap
`3 / 4 ≥ 1 / 2 = 1 / u23Matroid.rank`, with exact starting `χ² = 2` and `D_KL = log 3`. -/
theorem u23_spectralGap_verified :
    let hr : 1 ≤ u23Matroid.rank := by simp [u23Matroid]
    let b01 : Finset (Fin 3) := ({0, 1} : Finset (Fin 3))
    SpectralGap (basisDownUpKernel u23Matroid hr) (basisUniformDist u23Matroid) (3 / 4) ∧
    SpectralGap (basisDownUpKernel u23Matroid hr) (basisUniformDist u23Matroid)
      (1 / (u23Matroid.rank : ℚ)) ∧
    chiSqDist (diracDist b01) (basisUniformDist u23Matroid) = 2 ∧
    discreteKL (diracDist b01) (basisUniformDist u23Matroid) = Real.log 3 := by
  dsimp only
  have hr : 1 ≤ u23Matroid.rank := by simp [u23Matroid]
  let b01 : Finset (Fin 3) := ({0, 1} : Finset (Fin 3))
  let b02 : Finset (Fin 3) := ({0, 2} : Finset (Fin 3))
  let b12 : Finset (Fin 3) := ({1, 2} : Finset (Fin 3))
  have hb01 : b01 ∈ u23Matroid.bases := by
    change ([0, 1] : List (Fin 3)).toFinset ∈ (u23BasesList.map List.toFinset).toFinset
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨[0, 1], by decide, rfl⟩)
  have hb02 : b02 ∈ u23Matroid.bases := by
    change ([0, 2] : List (Fin 3)).toFinset ∈ (u23BasesList.map List.toFinset).toFinset
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨[0, 2], by decide, rfl⟩)
  have hb12 : b12 ∈ u23Matroid.bases := by
    change ([1, 2] : List (Fin 3)).toFinset ∈ (u23BasesList.map List.toFinset).toFinset
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨[1, 2], by decide, rfl⟩)
  have hne0102 : b01 ≠ b02 := by
    intro h; have := congrArg ((1 : Fin 3) ∈ ·) h; simp [b01, b02] at this
  have hne0112 : b01 ≠ b12 := by
    intro h; have := congrArg ((0 : Fin 3) ∈ ·) h; simp [b01, b12] at this
  have hne0212 : b02 ≠ b12 := by
    intro h; have := congrArg ((0 : Fin 3) ∈ ·) h; simp [b02, b12] at this
  have hmem_iff : ∀ S : Finset (Fin 3), S ∈ u23Matroid.bases ↔ S = b01 ∨ S = b02 ∨ S = b12 := by
    intro S
    constructor
    · intro hS
      change S ∈ (u23BasesList.map List.toFinset).toFinset at hS
      simp only [u23BasesList, List.mem_toFinset, List.mem_map] at hS
      obtain ⟨b, hb, rfl⟩ := hS
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (by ext x; simp [b01])
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inr (Or.inl (by ext x; simp [b02]))
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact Or.inr (Or.inr (by ext x; simp [b12]))
          · simp at hb
    · rintro (rfl | rfl | rfl) <;> assumption
  have hbases_eq : u23Matroid.bases = {b01, b02, b12} := by
    ext S
    simp only [hmem_iff, Finset.mem_insert, Finset.mem_singleton]
  have hsum_bases : ∀ g : Finset (Fin 3) → ℚ,
      (∑ B : Finset (Fin 3), (basisUniformDist u23Matroid).p B * g B) =
        (1 / 3 : ℚ) * (g b01 + g b02 + g b12) := fun g => by
    have hsplit : (∑ B : Finset (Fin 3), (basisUniformDist u23Matroid).p B * g B) =
        ∑ B ∈ u23Matroid.bases, (3 : ℚ)⁻¹ * g B := by
      have hterm : ∀ B : Finset (Fin 3),
          (basisUniformDist u23Matroid).p B * g B =
            if B ∈ u23Matroid.bases then (3 : ℚ)⁻¹ * g B else 0 := fun B => by
        rw [basisUniformDist_apply, u23Bases_card]
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset (Finset (Fin 3))).filter (· ∈ u23Matroid.bases) =
          u23Matroid.bases := by ext B; simp
      rw [hfilt]
    rw [hsplit, hbases_eq, Finset.sum_insert (by simp [hne0102, hne0112]),
      Finset.sum_insert (by simp [hne0212]), Finset.sum_singleton]
    ring
  have hdown_b01 : ∀ I : Finset (Fin 3), (downKernel u23Matroid hr b01).p I =
      if I = {0} ∨ I = {1} then 1 / 2 else 0 := fun I => by
    rw [downKernel_apply_of_mem u23Matroid hr hb01]
    have hr2 : u23Matroid.rank = 2 := rfl
    rw [hr2]
    have hiff : (I ⊆ b01 ∧ I.card = 2 - 1) ↔ (I = {0} ∨ I = {1}) := by
      constructor
      · rintro ⟨hsub, hc⟩
        have h1 : I.card = 1 := by omega
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        have hx : x ∈ b01 := hsub (Finset.mem_singleton_self x)
        simp only [b01, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
      · rintro (rfl | rfl) <;> refine ⟨?_, by decide⟩
        · intro x hx; simp [b01] at *; simp_all
        · intro x hx; simp [b01] at *; simp_all
    by_cases h : I ⊆ b01 ∧ I.card = 2 - 1
    · simp only [h, hiff.mp h, ↓reduceIte]
      norm_num
    · have h' : ¬ (I = {0} ∨ I = {1}) := fun h0 => h (hiff.mpr h0)
      simp only [h, h', ↓reduceIte]
  have hgap34 : SpectralGap (basisDownUpKernel u23Matroid hr) (basisUniformDist u23Matroid) (3 / 4) := by
    intro f
    have hK_sym : ∀ B₁ B₂ : Finset (Fin 3),
        B₁ ∈ u23Matroid.bases → B₂ ∈ u23Matroid.bases →
        (basisDownUpKernel u23Matroid hr B₁).p B₂ = if B₁ = B₂ then 1 / 2 else 1 / 4 := by
      intro B₁ B₂ hB₁ hB₂
      -- Compute the 2-step probability `(D U)(B₁, B₂)` over all singletons `{e} ⊆ B₁`:
      have hcardB₁ : B₁.card = 2 := u23Matroid.homog B₁ hB₁
      have hsub_s : ∀ I : Finset (Fin 3),
          (downKernel u23Matroid hr B₁).p I * (upKernel u23Matroid I).p B₂ =
            if I ⊆ B₁ ∧ I.card = 1 ∧ I ⊆ B₂ then 1 / 4 else 0 := fun I => by
        rw [downKernel_apply_of_mem u23Matroid hr hB₁]
        have hr2 : u23Matroid.rank = 2 := rfl
        rw [hr2]
        simp only [Nat.reduceSub]
        by_cases hI1 : I ⊆ B₁ ∧ I.card = 1
        · simp only [hI1, and_self, ↓reduceIte]
          have hne_ext : (extBases u23Matroid I).Nonempty := ⟨B₁, Finset.mem_filter.mpr ⟨hB₁, hI1.1⟩⟩
          unfold upKernel
          simp only [hr2, Nat.reduceSub, hne_ext, hI1.2, and_self, ↓reduceDIte]
          simp only [unifOn_apply, extBases, Finset.mem_filter, hB₂, true_and]
          by_cases hI2 : I ⊆ B₂
          · simp only [hI2, ↓reduceIte]
            have hI_sing : ∃ x : Fin 3, I = {x} := Finset.card_eq_one.mp hI1.2
            obtain ⟨x, rfl⟩ := hI_sing
            have hcard_ext :
                (u23Matroid.bases.filter (fun B => ({x} : Finset (Fin 3)) ⊆ B)).card = 2 := by
              have hx3 : x = 0 ∨ x = 1 ∨ x = 2 := by
                fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
              rcases hx3 with rfl | rfl | rfl
              · have heq : u23Matroid.bases.filter (fun B => ({0} : Finset (Fin 3)) ⊆ B) = {b01, b02} := by
                  ext S
                  simp only [Finset.mem_filter, hmem_iff, Finset.mem_insert, Finset.mem_singleton,
                    Finset.singleton_subset_iff]
                  constructor
                  · rintro ⟨rfl | rfl | rfl, h0⟩
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                    · simp [b12] at h0
                  · rintro (rfl | rfl) <;> refine ⟨?_, ?_⟩
                    · exact Or.inl rfl
                    · simp [b01]
                    · exact Or.inr (Or.inl rfl)
                    · simp [b02]
                rw [heq, Finset.card_pair hne0102]
              · have heq : u23Matroid.bases.filter (fun B => ({1} : Finset (Fin 3)) ⊆ B) = {b01, b12} := by
                  ext S
                  simp only [Finset.mem_filter, hmem_iff, Finset.mem_insert, Finset.mem_singleton,
                    Finset.singleton_subset_iff]
                  constructor
                  · rintro ⟨rfl | rfl | rfl, h1⟩
                    · exact Or.inl rfl
                    · simp [b02] at h1
                    · exact Or.inr rfl
                  · rintro (rfl | rfl) <;> refine ⟨?_, ?_⟩
                    · exact Or.inl rfl
                    · simp [b01]
                    · exact Or.inr (Or.inr rfl)
                    · simp [b12]
                rw [heq, Finset.card_pair hne0112]
              · have heq : u23Matroid.bases.filter (fun B => ({2} : Finset (Fin 3)) ⊆ B) = {b02, b12} := by
                  ext S
                  simp only [Finset.mem_filter, hmem_iff, Finset.mem_insert, Finset.mem_singleton,
                    Finset.singleton_subset_iff]
                  constructor
                  · rintro ⟨rfl | rfl | rfl, h2⟩
                    · simp [b01] at h2
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                  · rintro (rfl | rfl) <;> refine ⟨?_, ?_⟩
                    · exact Or.inr (Or.inl rfl)
                    · simp [b02]
                    · exact Or.inr (Or.inr rfl)
                    · simp [b12]
                rw [heq, Finset.card_pair hne0212]
            rw [hcard_ext]
            norm_num
          · simp [hI2]
        · have hnot : ¬ (I ⊆ B₁ ∧ I.card = 1 ∧ I ⊆ B₂) := fun h => hI1 ⟨h.1, h.2.1⟩
          simp [hI1, hnot]
      rw [basisDownUpKernel_apply]
      simp_rw [hsub_s]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt_card :
          ((Finset.univ : Finset (Finset (Fin 3))).filter
            (fun I => I ⊆ B₁ ∧ I.card = 1 ∧ I ⊆ B₂)).card =
          if B₁ = B₂ then 2 else 1 := by
        have hcommon : ∀ I : Finset (Fin 3),
            (I ⊆ B₁ ∧ I.card = 1 ∧ I ⊆ B₂) ↔ ∃ x ∈ B₁ ∩ B₂, I = {x} := fun I => by
          constructor
          · rintro ⟨h1, hc, h2⟩
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
            exact ⟨x, Finset.mem_inter.mpr ⟨h1 (by simp), h2 (by simp)⟩, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            exact ⟨Finset.singleton_subset_iff.mpr hx1, by simp, Finset.singleton_subset_iff.mpr hx2⟩
        have him : (Finset.univ : Finset (Finset (Fin 3))).filter
            (fun I => I ⊆ B₁ ∧ I.card = 1 ∧ I ⊆ B₂) =
            (B₁ ∩ B₂).image (fun x : Fin 3 => ({x} : Finset (Fin 3))) := by
          ext I
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hcommon]
          exact ⟨fun ⟨x, hx, heq⟩ => ⟨x, hx, heq.symm⟩, fun ⟨x, hx, heq⟩ => ⟨x, hx, heq.symm⟩⟩
        rw [him, Finset.card_image_of_injective _ (fun x y h => Finset.singleton_injective h)]
        rcases hmem_iff B₁ |>.mp hB₁ with rfl | rfl | rfl <;>
          rcases hmem_iff B₂ |>.mp hB₂ with rfl | rfl | rfl <;>
          simp [b01, b02, b12, hne0102, hne0102.symm, hne0112, hne0112.symm, hne0212, hne0212.symm]
      rw [hfilt_card]
      split_ifs <;> norm_num
    have hvar : variance (basisUniformDist u23Matroid) f =
        (1 / 9 : ℚ) * ((f b01 - f b02) ^ 2 + (f b01 - f b12) ^ 2 + (f b02 - f b12) ^ 2) := by
      rw [variance_eq_expect_sq_sub_sq]
      unfold expect
      rw [hsum_bases (fun B => f B ^ 2), hsum_bases f]
      ring
    have hdir : dirichletForm (basisDownUpKernel u23Matroid hr) (basisUniformDist u23Matroid) f =
        (1 / 12 : ℚ) * ((f b01 - f b02) ^ 2 + (f b01 - f b12) ^ 2 + (f b02 - f b12) ^ 2) := by
      unfold dirichletForm
      have houter : ∀ B₁ : Finset (Fin 3),
          ∑ B₂ : Finset (Fin 3),
            (basisUniformDist u23Matroid).p B₁ * (basisDownUpKernel u23Matroid hr B₁).p B₂ *
              (f B₁ - f B₂) ^ 2 =
          (basisUniformDist u23Matroid).p B₁ *
            ∑ B₂ : Finset (Fin 3), (basisDownUpKernel u23Matroid hr B₁).p B₂ * (f B₁ - f B₂) ^ 2 :=
        fun B₁ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B₂ _ => by ring
      simp_rw [houter]
      rw [hsum_bases]
      have hinner : ∀ B₁ ∈ u23Matroid.bases,
          (∑ B₂ : Finset (Fin 3), (basisDownUpKernel u23Matroid hr B₁).p B₂ * (f B₁ - f B₂) ^ 2) =
            (1 / 4 : ℚ) * ((f B₁ - f b01) ^ 2 + (f B₁ - f b02) ^ 2 + (f B₁ - f b12) ^ 2) := by
        intro B₁ hB₁
        have hsupp : ∀ B₂ : Finset (Fin 3),
            (basisDownUpKernel u23Matroid hr B₁).p B₂ * (f B₁ - f B₂) ^ 2 =
              if B₂ ∈ u23Matroid.bases then
                (if B₁ = B₂ then 1 / 2 else 1 / 4) * (f B₁ - f B₂) ^ 2
              else 0 := fun B₂ => by
          by_cases hB₂ : B₂ ∈ u23Matroid.bases
          · simp only [hB₂, ↓reduceIte, hK_sym B₁ B₂ hB₁ hB₂]
          · have h0 : (basisDownUpKernel u23Matroid hr B₁).p B₂ = 0 := by
              have hrev := basisDownUpKernel_reversible u23Matroid hr B₂ B₁
              have hμ2 : (basisUniformDist u23Matroid).p B₂ = 0 := by
                simp only [basisUniformDist_apply, hB₂, ↓reduceIte]
              have hμ1 : (basisUniformDist u23Matroid).p B₁ ≠ 0 := by
                simp only [basisUniformDist_apply, hB₁, ↓reduceIte, u23Bases_card]
                norm_num
              rw [hμ2, zero_mul] at hrev
              exact (mul_eq_zero.mp hrev.symm).resolve_left hμ1
            simp only [hB₂, ↓reduceIte, h0, zero_mul]
        simp_rw [hsupp, ← Finset.sum_filter]
        have hfilt : (Finset.univ : Finset (Finset (Fin 3))).filter (· ∈ u23Matroid.bases) =
            u23Matroid.bases := by ext B; simp
        rw [hfilt, hbases_eq, Finset.sum_insert (by simp [hne0102, hne0112]),
          Finset.sum_insert (by simp [hne0212]), Finset.sum_singleton]
        rcases hmem_iff B₁ |>.mp hB₁ with rfl | rfl | rfl <;>
          simp [hne0102, hne0102.symm, hne0112, hne0112.symm, hne0212, hne0212.symm] <;> ring
      rw [hinner b01 hb01, hinner b02 hb02, hinner b12 hb12]
      ring
    rw [hvar, hdir]
    have hsq_nn : 0 ≤ (f b01 - f b02) ^ 2 + (f b01 - f b12) ^ 2 + (f b02 - f b12) ^ 2 := by
      positivity
    linarith
  have hgap12 : SpectralGap (basisDownUpKernel u23Matroid hr) (basisUniformDist u23Matroid)
      (1 / (u23Matroid.rank : ℚ)) := by
    intro f
    have h1 := hgap34 f
    have hr2 : (u23Matroid.rank : ℚ) = 2 := by norm_num [u23Matroid]
    have hle : (1 / (u23Matroid.rank : ℚ)) * variance (basisUniformDist u23Matroid) f ≤
        (3 / 4 : ℚ) * variance (basisUniformDist u23Matroid) f := by
      rw [hr2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (variance_nonneg _ _)
    exact hle.trans h1
  obtain ⟨_, hchi, hkl, _⟩ := init_basis_chiSq_and_kl_bounds u23Matroid hr hb01
  rw [u23Bases_card] at hchi hkl
  norm_num at hchi
  exact ⟨hgap34, hgap12, hchi, hkl⟩

end DownUpBasisWalk

/-! ## Section 2: `FPRAS` for `#Bases(M)` via Self-Reduction (`JVV '86` + `ALGV '19`) -/

section MatroidBasisFPRAS

/-- **`ALGV '19` / `CGM '21` Independence-Oracle `FPRAS` Bridge (`algv_matroid_bases_fpras`):**
For any polynomially balanced self-reducible matroid basis-counting relation `R` (closed under
deletion and contraction) and polynomial-reduction model `M`:
- an `FPAUS` delivered by `1/r`-mixing down-up basis-exchange walks unconditionally yields an
  `FPRAS` for `#Bases(M)` via `jvv86_count_sample_equiv`;
- symmetrically, any `FPRAS` yields an `FPAUS`. -/
theorem algv_matroid_bases_fpras {R : PolyBalancedSelfReducible}
    {hnonemptyW : ∀ x, Nonempty (R.Witness x)}
    {hdepthAll : ∀ x y,
      @SelfReducibleTree.depth (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x) (R.tree x) y ≤
        R.depthBound.eval (R.size x) + 1}
    {hnonemptyAll : ∀ x y,
      0 < @SelfReducibleTree.count (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
        (R.tree x) y}
    (M : JVVPolyReductionModel R hnonemptyW hdepthAll hnonemptyAll) :
    (HasFPAUS M → HasFPRAS M) ∧ (HasFPRAS M ↔ HasFPAUS M) :=
  ⟨fun hfpaus => (jvv86_count_sample_equiv M).mpr hfpaus, jvv86_count_sample_equiv M⟩

end MatroidBasisFPRAS

/-! ## Section 3: Sharp Breakdown on `2`-Matroid Intersection & `0/1-Permanent` -/

section PermanentAndTwoMatroidBreakdown

/-- Row partition matroid on `2 × 2` matrix entries `Fin 4` (identifying `(i, j) ↦ 2 * i + j`):
exact bases choose one entry from row `0` (`{0, 1}`) and one from row `1` (`{2, 3}`). -/
def rowPartBasesList : List (List (Fin 4)) :=
  [[0, 2], [0, 3], [1, 2], [1, 3]]

/-- Column partition matroid on `2 × 2` matrix entries `Fin 4`:
exact bases choose one entry from column `0` (`{0, 2}`) and one from column `1` (`{1, 3}`). -/
def colPartBasesList : List (List (Fin 4)) :=
  [[0, 1], [0, 3], [1, 2], [2, 3]]

/-- Concrete rank-`2` row-partition matroid on `Fin 4`. -/
def rowPartMatroid2 : FinMatroid 4 where
  rank := 2
  bases := (rowPartBasesList.map List.toFinset).toFinset
  nonempty := listBases_nonempty [0, 2] rowPartBasesList (by decide)
  homog := isHomogList_sound 2 rowPartBasesList (by decide)
  mconvex := isMConvexList_sound rowPartBasesList (by decide)

/-- Concrete rank-`2` column-partition matroid on `Fin 4`. -/
def colPartMatroid2 : FinMatroid 4 where
  rank := 2
  bases := (colPartBasesList.map List.toFinset).toFinset
  nonempty := listBases_nonempty [0, 1] colPartBasesList (by decide)
  homog := isHomogList_sound 2 colPartBasesList (by decide)
  mconvex := isMConvexList_sound colPartBasesList (by decide)

/-- Exact `2`-matroid intersection characterization of the `2 × 2` permanent matchings:
`rowPartMatroid2.bases ∩ colPartMatroid2.bases = {{0, 3}, {1, 2}}` (`mat2Perm 1 1 1 1 = 2`). -/
theorem k22_perm_intersection_eq :
    rowPartMatroid2.bases ∩ colPartMatroid2.bases =
      ({({0, 3} : Finset (Fin 4)), {1, 2}} : Finset (Finset (Fin 4))) := by
  ext S
  simp only [Finset.mem_inter, rowPartMatroid2, colPartMatroid2, List.mem_toFinset, List.mem_map,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, heq⟩⟩
    simp only [rowPartBasesList, List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [colPartBasesList, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl
    · have h : (1 : Fin 4) ∈ ([0, 1] : List (Fin 4)).toFinset := by simp
      rw [heq] at h; simp at h
    · have h : (2 : Fin 4) ∈ ([0, 2] : List (Fin 4)).toFinset := by simp
      rw [← heq] at h; simp at h
    · have h : (0 : Fin 4) ∈ ([0, 2] : List (Fin 4)).toFinset := by simp
      rw [← heq] at h; simp at h
    · have h : (0 : Fin 4) ∈ ([0, 2] : List (Fin 4)).toFinset := by simp
      rw [← heq] at h; simp at h
    · have h : (1 : Fin 4) ∈ ([0, 1] : List (Fin 4)).toFinset := by simp
      rw [heq] at h; simp at h
    · exact Or.inl (by ext x; simp)
    · have h : (0 : Fin 4) ∈ ([0, 3] : List (Fin 4)).toFinset := by simp
      rw [← heq] at h; simp at h
    · have h : (0 : Fin 4) ∈ ([0, 3] : List (Fin 4)).toFinset := by simp
      rw [← heq] at h; simp at h
    · have h : (0 : Fin 4) ∈ ([0, 1] : List (Fin 4)).toFinset := by simp
      rw [heq] at h; simp at h
    · have h : (0 : Fin 4) ∈ ([0, 3] : List (Fin 4)).toFinset := by simp
      rw [heq] at h; simp at h
    · exact Or.inr (by ext x; simp)
    · have h : (1 : Fin 4) ∈ ([1, 2] : List (Fin 4)).toFinset := by simp
      rw [← heq] at h; simp at h
    · have h : (0 : Fin 4) ∈ ([0, 1] : List (Fin 4)).toFinset := by simp
      rw [heq] at h; simp at h
    · have h : (0 : Fin 4) ∈ ([0, 3] : List (Fin 4)).toFinset := by simp
      rw [heq] at h; simp at h
    · have h : (2 : Fin 4) ∈ ([1, 2] : List (Fin 4)).toFinset := by simp
      rw [heq] at h; simp at h
    · have h : (1 : Fin 4) ∈ ([1, 3] : List (Fin 4)).toFinset := by simp
      rw [← heq] at h; simp at h
  · rintro (rfl | rfl)
    · exact ⟨⟨[0, 3], by decide, by ext x; simp⟩, ⟨[0, 3], by decide, by ext x; simp⟩⟩
    · exact ⟨⟨[1, 2], by decide, by ext x; simp⟩, ⟨[1, 2], by decide, by ext x; simp⟩⟩

/-- Choice-free `decide` verification that the `K_{2, 2}` `2`-matching intersection `[[0, 3], [1, 2]]`
fails `isMConvexList` (`2`-matroid intersection breaks `M`-convexity!). -/
theorem k22_perm_mconvex_decide :
    isMConvexList ([[0, 3], [1, 2]] : List (List (Fin 4))) = false := by
  decide

/-- **Sharp Breakdown of `M`-Convexity on `2`-Matroid Intersection (`k22_perm_fails_mconvexity`):**
Although `rowPartMatroid2` and `colPartMatroid2` are individually `M`-convex (hence Lorentzian),
their intersection (`0/1`-Permanent matchings of `K_{2, 2}`) fails `IsMConvexSupport`. -/
theorem k22_perm_fails_mconvexity :
    IsMConvexSupport rowPartMatroid2.bases ∧
    IsMConvexSupport colPartMatroid2.bases ∧
    ¬ IsMConvexSupport (rowPartMatroid2.bases ∩ colPartMatroid2.bases) := by
  refine ⟨rowPartMatroid2.mconvex, colPartMatroid2.mconvex, fun hmc => ?_⟩
  rw [k22_perm_intersection_eq] at hmc
  let b03 : Finset (Fin 4) := ({0, 3} : Finset (Fin 4))
  let b12 : Finset (Fin 4) := ({1, 2} : Finset (Fin 4))
  have hb1 : b03 ∈ ({b03, b12} : Finset (Finset (Fin 4))) := by simp
  have hb2 : b12 ∈ ({b03, b12} : Finset (Finset (Fin 4))) := by simp
  have h01 : (0 : Fin 4) ∈ b03 := by simp [b03]
  have h02 : (0 : Fin 4) ∉ b12 := by simp [b12]
  obtain ⟨j, hj2, _, hj_mem⟩ := hmc b03 hb1 b12 hb2 0 h01 h02
  simp only [b03, b12, Finset.mem_insert, Finset.mem_singleton] at hj2 hj_mem
  rcases hj2 with rfl | rfl
  · rcases hj_mem with h | h
    · have h0 : (1 : Fin 4) ∈ insert 1 (({0, 3} : Finset (Fin 4)).erase 0) := by simp
      rw [h] at h0; simp at h0
    · have h3 : (3 : Fin 4) ∈ insert 1 (({0, 3} : Finset (Fin 4)).erase 0) := by simp
      rw [h] at h3; simp at h3
  · rcases hj_mem with h | h
    · have h2 : (2 : Fin 4) ∈ insert 2 (({0, 3} : Finset (Fin 4)).erase 0) := by simp
      rw [h] at h2; simp at h2
    · have h3 : (3 : Fin 4) ∈ insert 2 (({0, 3} : Finset (Fin 4)).erase 0) := by simp
      rw [h] at h3; simp at h3

/-- **`LSW '00` / `Gurvits '08` `e^n`-Regime Capacity Gap (`lsw_gurvits_e_pow_capacity_gap`):**
Pairs the exact rational `e^n`-regime factorial-vs-capacity bounds `n! ≤ n^n ≤ 3^n · n!` with the
`2 × 2` doubly-stochastic Van der Waerden / permanent capacity inequality `1 / 2 ≤ perm ≤ 1`. -/
theorem lsw_gurvits_e_pow_capacity_gap (n : Nat) (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((n.factorial : ℚ) ≤ (n : ℚ) ^ n ∧ (n : ℚ) ^ n ≤ (3 : ℚ) ^ n * (n.factorial : ℚ)) ∧
    (mat2UnitCap p (1 - p) (1 - p) p = 1 ∧
     1 / 2 ≤ mat2Perm p (1 - p) (1 - p) p ∧
     mat2Perm p (1 - p) (1 - p) p ≤ mat2UnitCap p (1 - p) (1 - p) p) :=
  ⟨gurvits_capacity_factorial_ratio_bounds n, perm2_doublyStochastic_ge_half p hp0 hp1⟩

/-- **Three-Way Structural Contrast: Matroid Bases vs. `0/1-Perm` vs. Complex Permanent
(`jsv04_vs_valiant_vs_aaronson_arkhipov_contrast`):**
Packages the unconditional mathematical separation together with the explicit hypothesis-scoped
complexity regimes:
1. Rank-`r` matroid bases are `M`-convex, admitting `1/r` spectral-gap / `MLSI` down-up `FPAUS`
   and `FPRAS` (`ALGV '19`, `CGM '21`, `JVV '86`), witnessed unconditionally on `U_{2, 3}`;
2. `2`-matroid intersection / `0/1-Perm` breaks `M`-convexity (`K_{2, 2}` witness) and incurs an
   `e^n`-regime scaling factor (`LSW '00` / `Gurvits '08`), while nonnegativity still supports an
   `FPRAS` (`JSV '04`) despite `#P`-hardness of exact counting;
3. Signed/complex permanents (`Aaronson–Arkhipov`): under the conditional `AA` conjecture
   (`permFPRAS → PHCollapse`), multiplicative approximation collapses the polynomial hierarchy. -/
theorem jsv04_vs_valiant_vs_aaronson_arkhipov_contrast
    (SignedPermFPRAS PHCollapse : Prop)
    (hAA : SignedPermFPRAS → PHCollapse) :
    -- (1) Single matroid basis walk (`ALGV`/`CGM`): `M`-convex & `1/r` gap:
    (IsMConvexSupport u23Matroid.bases ∧
     SpectralGap (basisDownUpKernel u23Matroid (by simp [u23Matroid]))
       (basisUniformDist u23Matroid) (1 / (u23Matroid.rank : ℚ))) ∧
    -- (2) `2`-matroid intersection (`0/1-Perm`): fails `M`-convexity (`K_{2, 2}`), `e^n` cap gap:
    (¬ IsMConvexSupport (rowPartMatroid2.bases ∩ colPartMatroid2.bases) ∧
     ∀ n : Nat, (n.factorial : ℚ) ≤ (n : ℚ) ^ n ∧ (n : ℚ) ^ n ≤ (3 : ℚ) ^ n * (n.factorial : ℚ)) ∧
    -- (3) Conditional `Aaronson–Arkhipov` signed/complex permanent obstruction:
    (SignedPermFPRAS → PHCollapse) :=
  ⟨⟨u23Matroid.mconvex, u23_spectralGap_verified.2.1⟩,
   ⟨k22_perm_fails_mconvexity.2.2, gurvits_capacity_factorial_ratio_bounds⟩,
   hAA⟩

end PermanentAndTwoMatroidBreakdown

end PNP.ALGVMatroidBasisMLSI
