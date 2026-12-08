/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.SpectralSensitivityAdv1EquivCore
import PNP.BBCMWBlockSensitivityDegreeCore
import PNP.MarkovBoundedPolyHomogeneousCore

/-!
# Hadamard–Schur `γ₂`-Norm Bounds and Optimal Spectral Sensitivity vs. Approximate Degree

This module formalizes Sections 4.1 and 4.3 (`Lemmas 11–12`, `Lemmas 19–24`, `Theorem 10`, and
`Theorem 18`) of Scott Aaronson, Shalev Ben-David, Robin Kothari, Shravas Rao, and Avishay Tal,
*"Degree vs. Approximate Degree and Quantum Implications of Huang's Sensitivity Theorem"*,
*STOC 2021*, pp. 1330–1342, `doi:10.1145/3406325.3451047` (preprint `arXiv:2010.12629`),
incorporating the Schur product / factorization norm `γ₂` inequality of Walter
(*Linear Algebra Appl.* 79:209–213, 1986, `doi:10.1016/0024-3795(86)90300-9`), Ando, Horn, and
Johnson (*Linear Multilinear Algebra* 21(4):345–365, 1987, `doi:10.1080/03081088708817810`),
Linial, Mendelson, Schechtman, and Shraibman (*Combinatorica* 27(4):439–463, 2007,
`doi:10.1007/s00493-007-2160-5`), and Lee, Shraibman, and Špalek (*CCC 2008*,
`doi:10.1109/CCC.2008.25`).

## Main Results

1. **Exact Bridge Between Multilinear `{0, 1}` and Fourier `±1` Degree Conventions (`Section 1`):**
   - Proves `hasDegreeLe_iff_degLe`: `BunThalerDualCompositionCore.HasDegreeLe ℝ d p ↔
     BBCMWQuantumQueryPolyCore.DegLe ℝ p d`.
   - Defines ABKRT's bounded `[0, ε] / [1 - ε, 1]` approximate degree `boundedApproxDeg f ε`
     and signed `[-1, -1 + 2ε] / [1 - 2ε, 1]` approximate degree `SignedBoundedApproxDegLe`,
     connecting them cleanly with both `BunThalerDualCompositionCore.approxDeg` and
     `BBCMWQuantumQueryPolyCore.approxDeg` / `Q2Le`.
2. **Hadamard Conjugation & Commutator Reduction (`Lemmas 11–12, 19–20`, `Section 2`):**
   - Defines the normalized `2^n × 2^n` Walsh–Hadamard matrix `hadamardMat n` (`Hᵀ = H`, `H² = I`),
     hypercube adjacency `hypercubeAdj n = H (nI - 2X) H`, `hadamardDiag q = H diag(q) H`, and
     commutator `diffCommMat q = (diag(q) A_H - A_H diag(q)) / 2`.
   - Proves `abkrt21_lem11_hadamard_sensMatrix`, `abkrt21_lem12_hadamardDiag_band`
     (`(H diag(q) H)_{xy} = 0` for `|x ⊕ y| > d`), `abkrt21_lem19_spectralSens_le_Bq`
     (`λ(f) ≤ ‖B_q‖ / (1 - 2ε)`), and `abkrt21_lem20_hadamard_Bq_eq_schur`
     (`H B_q H = W ⊙ R~`).
3. **Schur Product Norm `γ₂`, Explicit `2d × (n + 1)` `Sᵀ T` Toeplitz Factorization, &
   Optimal `Theorem 18` (`Lemmas 22–24`, `Theorems 10, 18`, `Section 3`):**
   - Proves `matOpNorm_hadamardProd_le_gamma2Norm` (`‖A ⊙ B‖ ≤ γ₂(A) ‖B‖`), `Lemma 22`,
     `Lemma 23` (row/column duplication invariance of `γ₂`), and `Lemma 24`
     (`abkrt21_lem24_toeplitz_ST_factorization`: explicit `2d × (n + 1)` matrices `S, T` with
     `c(S) = c(T) = √d` and `(Sᵀ T)_{st} = s - t` for `|s - t| ≤ d`).
   - Deduces `abkrt21_thm18_optimal_lambda_le_approxDeg` (`λ(f) ≤ deg̃_ε(f) / (1 - 2ε)` for
     `ε ∈ [0, 1/2)`), the optimal `ε = 1/3` bound `λ(f) ≤ 3 deg̃(f)`, the `±1`-convention bound
     `λ(f) ≤ 2 deg̃_{1/3}^{±1}(f)`, and `abkrt21_thm10_lambda_le_deg` (`λ(f) ≤ deg(f)`).
-/

set_option autoImplicit false

namespace PNP.HadamardSchurGamma2ApproxDegCore

open scoped BigOperators Matrix
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.BunThalerDualCompositionCore (boolPM boolPM_true boolPM_false fourierChar fourierCoeff
  HasDegreeLe hasDegreeLe_fourierChar hasDegreeLe_zero hasDegreeLe_add hasDegreeLe_smul
  hasDegreeLe_mono)
open PNP.MarkovBoundedPolyHomogeneousCore (fourierCoeff_eq_zero_of_hasDegreeLe)
open PNP.BBCMWQuantumQueryPolyCore (bitVal mono DegLe degLe_const degLe_bit degLe_zero_fun
  ExactDegLe exactDeg exactDegLe_exactDeg exactDeg_le Q2Le)
open PNP.BBCMWBlockSensitivityDegreeCore (weight)
open PNP.SpectralSensitivityAdv1EquivCore (vecNormSq vecNorm vecNormSq_nonneg vecNorm_nonneg
  vecNorm_sq vecNormSq_eq_dotProduct dotProduct_sq_le_vecNormSq_mul matOpNorm matOpNorm_nonneg
  dotProduct_mulVec_le_matOpNorm abs_dotProduct_mulVec_le matOpNorm_le_of_bilinear
  matOpNorm_diagonal_le matOpNorm_conj_of_symm_invol flipBit flipBit_self flipBit_ne_coord
  flipBit_flipBit flipBit_injective_coord hammingDist hammingDist_comm hammingDist_self
  hammingDist_flipBit hammingDist_eq_one_iff sensMatrix sensMatrix_nonneg sensMatrix_mulVec_apply
  spectralSens spectralSens_nonneg spectralSens_bipartite_eigenvector hadamardProd)

/-! ## Section 1: Multilinear Degree Bridges & Bounded Approximate Degree -/

section DegreeConventions

/-- Exact equivalence between Fourier-basis degree (`HasDegreeLe ℝ d p`) and `{0, 1}`-monomial
degree (`DegLe ℝ p d`) on `{0, 1}^n`. -/
theorem hasDegreeLe_iff_degLe {n d : ℕ} (p : Assignment n → ℝ) :
    HasDegreeLe ℝ d p ↔ DegLe ℝ p d := by
  constructor
  · rintro ⟨c, hc⟩
    have hchar : ∀ S : Finset (Fin n), DegLe ℝ (fourierChar ℝ S) S.card := by
      intro S
      have hprod : DegLe ℝ (fun x => ∏ i ∈ S, boolPM ℝ (x i)) (∑ _i ∈ S, 1) := by
        refine DegLe.prod S fun i _ => ?_
        have h1 : DegLe ℝ (fun x => 2 * bitVal ℝ (x i) - 1) 1 :=
          ((degLe_bit i).const_mul 2).sub ((degLe_const 1).mono_deg (Nat.zero_le 1))
        exact h1.congr fun x => by cases x i <;> simp [boolPM, bitVal]; norm_num
      have hcard : (∑ _i ∈ S, (1 : ℕ)) = S.card := by simp
      rw [hcard] at hprod
      exact hprod.congr fun x => rfl
    have hsum : DegLe ℝ (fun x =>
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
          c S * fourierChar ℝ S x) d := by
      refine DegLe.sum _ fun S hS => ?_
      have hcard : S.card ≤ d := (Finset.mem_filter.mp hS).2
      exact ((hchar S).const_mul (c S)).mono_deg hcard
    exact hsum.congr hc
  · rintro ⟨c, hc, hrep⟩
    have hmono : ∀ S : Finset (Fin n), HasDegreeLe ℝ S.card (mono ℝ S) := by
      intro S
      have hprod : ∀ x : Assignment n,
          mono ℝ S x = ((1 / 2 : ℝ) ^ S.card) * ∑ T ∈ S.powerset, fourierChar ℝ T x := by
        intro x
        have hbit : ∀ i : Fin n, bitVal ℝ (x i) = (1 / 2 : ℝ) * (1 + boolPM ℝ (x i)) := fun i => by
          cases x i <;> simp [bitVal, boolPM]; norm_num
        simp only [mono, hbit, Finset.prod_mul_distrib, Finset.prod_const]
        congr 1
        rw [Finset.prod_one_add]
        rfl
      refine ⟨fun T => if T ⊆ S then (1 / 2 : ℝ) ^ S.card else 0, fun x => ?_⟩
      rw [hprod x, Finset.mul_sum]
      symm
      rw [← Finset.sum_subset (s₁ := S.powerset)
        (s₂ := Finset.univ.filter fun T : Finset (Fin n) => T.card ≤ S.card)]
      · refine Finset.sum_congr rfl fun T hT => ?_
        simp [Finset.mem_powerset.mp hT]
      · intro T hT
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ T, Finset.card_le_card (Finset.mem_powerset.mp hT)⟩
      · intro T _ hnot
        have hnsub : ¬ T ⊆ S := fun h => hnot (Finset.mem_powerset.mpr h)
        simp [hnsub]
    have hsum_fin : ∀ (U : Finset (Finset (Fin n))),
        (∀ S ∈ U, HasDegreeLe ℝ d (fun x => c S * mono ℝ S x)) →
        HasDegreeLe ℝ d (fun x => ∑ S ∈ U, c S * mono ℝ S x) := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
          intro _
          have h0 : (fun _ : Assignment n => (0 : ℝ)) = 0 := rfl
          simpa [h0] using hasDegreeLe_zero ℝ (n := n) d
      | insert a s ha ih =>
          intro hU
          have ha' := hU a (Finset.mem_insert_self a s)
          have hs' := ih fun S hS => hU S (Finset.mem_insert_of_mem hS)
          have hadd := hasDegreeLe_add ha' hs'
          obtain ⟨cf, hcf⟩ := hadd
          refine ⟨cf, fun x => ?_⟩
          dsimp only
          rw [Finset.sum_insert ha]
          exact hcf x
    have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
        HasDegreeLe ℝ d (fun x => c S * mono ℝ S x) := by
      intro S _
      by_cases hS : d < S.card
      · have h0 : c S = 0 := hc S hS
        have hfun : (fun x : Assignment n => c S * mono ℝ S x) = 0 := by
          funext x; simp [h0]
        rw [hfun]
        exact hasDegreeLe_zero ℝ d
      · have hle : S.card ≤ d := by omega
        exact hasDegreeLe_mono hle (hasDegreeLe_smul (c S) (hmono S))
    obtain ⟨cf, hcf⟩ := hsum_fin Finset.univ hterm
    exact ⟨cf, fun x => (hrep x).trans (hcf x)⟩

/-- Bounded `[0, ε]` / `[1 - ε, 1]` approximate degree predicate (`ABKRT` Section 2.3):
some real polynomial `p` of degree `≤ d` maps `f⁻¹(0)` into `[0, ε]` and `f⁻¹(1)` into
`[1 - ε, 1]`. -/
def BoundedApproxDegLe {n : ℕ} (f : Assignment n → Bool) (ε : ℝ) (d : ℕ) : Prop :=
  ∃ p : Assignment n → ℝ, DegLe ℝ p d ∧
    ∀ x : Assignment n,
      (f x = false → 0 ≤ p x ∧ p x ≤ ε) ∧
      (f x = true → 1 - ε ≤ p x ∧ p x ≤ 1)

/-- Signed bounded `[-1, -1 + 2ε]` / `[1 - 2ε, 1]` approximate degree predicate (`ABKRT`
Section 4.3). -/
def SignedBoundedApproxDegLe {n : ℕ} (f : Assignment n → Bool) (ε : ℝ) (d : ℕ) : Prop :=
  ∃ q : Assignment n → ℝ, HasDegreeLe ℝ d q ∧
    ∀ x : Assignment n,
      (f x = false → -1 ≤ q x ∧ q x ≤ -1 + 2 * ε) ∧
      (f x = true → 1 - 2 * ε ≤ q x ∧ q x ≤ 1)

/-- Exact equivalence between ABKRT's `[0, 1]`-bounded and `[-1, 1]`-bounded approximate degree
predicates via the affine transformation `q = 2p - 1`. -/
theorem boundedApproxDegLe_iff_signed {n : ℕ} (f : Assignment n → Bool) (ε : ℝ) (d : ℕ) :
    BoundedApproxDegLe f ε d ↔ SignedBoundedApproxDegLe f ε d := by
  constructor
  · rintro ⟨p, hp, hbp⟩
    let q : Assignment n → ℝ := fun x => 2 * p x - 1
    have hq_deg : HasDegreeLe ℝ d q :=
      (hasDegreeLe_iff_degLe q).mpr
        ((hp.const_mul 2).sub ((degLe_const 1).mono_deg (Nat.zero_le d)))
    refine ⟨q, hq_deg, fun x => ⟨fun hf => ?_, fun ht => ?_⟩⟩
    · obtain ⟨h0, h1⟩ := (hbp x).1 hf
      dsimp only [q]; constructor <;> linarith
    · obtain ⟨h0, h1⟩ := (hbp x).2 ht
      dsimp only [q]; constructor <;> linarith
  · rintro ⟨q, hq, hbq⟩
    let p : Assignment n → ℝ := fun x => (q x + 1) / 2
    have hp_deg : DegLe ℝ p d := by
      have hq' : DegLe ℝ q d := (hasDegreeLe_iff_degLe q).mp hq
      exact (((hq'.add ((degLe_const 1).mono_deg (Nat.zero_le d))).const_mul (1 / 2)).congr
        fun x => by dsimp only [p]; ring)
    refine ⟨p, hp_deg, fun x => ⟨fun hf => ?_, fun ht => ?_⟩⟩
    · obtain ⟨h0, h1⟩ := (hbq x).1 hf
      dsimp only [p]; constructor <;> linarith
    · obtain ⟨h0, h1⟩ := (hbq x).2 ht
      dsimp only [p]; constructor <;> linarith

/-- Every `n`-bit Boolean function satisfies `BoundedApproxDegLe f ε n` for any `ε ≥ 0`. -/
theorem boundedApproxDegLe_n {n : ℕ} (f : Assignment n → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    BoundedApproxDegLe f ε n := by
  refine ⟨fun x => bitVal ℝ (f x), PNP.BBCMWQuantumQueryPolyCore.exactDegLe_univ f, fun x => ?_⟩
  cases hx : f x <;> simp [bitVal, hx] <;> linarith

/-- ABKRT bounded approximate degree `deg̃_ε(f)`: the least degree `d` admitting a `[0, ε]` /
`[1 - ε, 1]` approximating polynomial. -/
noncomputable def boundedApproxDeg {n : ℕ} (f : Assignment n → Bool) (ε : ℝ) : ℕ :=
  sInf { d : ℕ | BoundedApproxDegLe f ε d }

/-- `boundedApproxDeg f ε` is attained whenever `ε ≥ 0`. -/
theorem boundedApproxDegLe_self {n : ℕ} (f : Assignment n → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    BoundedApproxDegLe f ε (boundedApproxDeg f ε) :=
  Nat.sInf_mem (s := { d : ℕ | BoundedApproxDegLe f ε d }) ⟨n, boundedApproxDegLe_n f hε⟩

/-- `boundedApproxDeg f ε ≤ d` from any witness of `BoundedApproxDegLe f ε d`. -/
theorem boundedApproxDeg_le {n d : ℕ} {f : Assignment n → Bool} {ε : ℝ}
    (h : BoundedApproxDegLe f ε d) : boundedApproxDeg f ε ≤ d :=
  Nat.sInf_le h

/-- At `ε = 0`, `BoundedApproxDegLe f 0 d` coincides with exact representation `ExactDegLe f d`. -/
theorem boundedApproxDegLe_zero_iff_exact {n d : ℕ} (f : Assignment n → Bool) :
    BoundedApproxDegLe f 0 d ↔ ExactDegLe f d := by
  constructor
  · rintro ⟨p, hp, hbp⟩
    refine hp.congr fun x => ?_
    cases hx : f x
    · obtain ⟨h0, h1⟩ := (hbp x).1 hx
      simp [bitVal]; linarith
    · obtain ⟨h0, h1⟩ := (hbp x).2 hx
      simp [bitVal]; linarith
  · intro h
    refine ⟨fun x => bitVal ℝ (f x), h, fun x => ?_⟩
    cases hx : f x <;> simp [bitVal, hx]

/-- At `ε = 0`, `boundedApproxDeg f 0 = exactDeg f`. -/
theorem boundedApproxDeg_zero_eq_exactDeg {n : ℕ} (f : Assignment n → Bool) :
    boundedApproxDeg f 0 = exactDeg f := by
  apply le_antisymm
  · exact boundedApproxDeg_le ((boundedApproxDegLe_zero_iff_exact f).mpr (exactDegLe_exactDeg f))
  · exact exactDeg_le ((boundedApproxDegLe_zero_iff_exact f).mp (boundedApproxDegLe_self f le_rfl))

/-- Rescaling a `BunThaler` `±1`-approximating polynomial of error `η ≥ 0` gives a signed
bounded approximant of error `η / (1 + η)`. -/
theorem signedBoundedApproxDegLe_of_bunThaler {n d : ℕ} {f : Assignment n → Bool} {η : ℝ}
    (hη0 : 0 ≤ η)
    (h : PNP.BunThalerDualCompositionCore.ApproxDegLe ℝ f η d) :
    SignedBoundedApproxDegLe f (η / (1 + η)) d := by
  obtain ⟨p, hp, hbp⟩ := h
  have hden : 0 < 1 + η := by linarith
  let q : Assignment n → ℝ := (1 / (1 + η)) • p
  refine ⟨q, hasDegreeLe_smul _ hp, fun x => ?_⟩
  have hx := abs_le.mp (hbp x)
  have hqx : q x = p x / (1 + η) := by simp [q, div_eq_inv_mul]
  constructor
  · intro hf
    rw [hf, boolPM_false] at hx
    rw [hqx]
    constructor
    · rw [le_div_iff₀ hden]; linarith
    · rw [div_le_iff₀ hden]
      have hcalc : (-1 + 2 * (η / (1 + η))) * (1 + η) = -1 + η := by
        field_simp [hden.ne']; ring
      linarith
  · intro ht
    rw [ht, boolPM_true] at hx
    rw [hqx]
    constructor
    · rw [le_div_iff₀ hden]
      have hcalc : (1 - 2 * (η / (1 + η))) * (1 + η) = 1 - η := by
        field_simp [hden.ne']; ring
      linarith
    · rw [div_le_iff₀ hden]; linarith

/-- Rescaling a `BBCMW` `{0, 1}`-approximating polynomial of error `η ≥ 0` gives a signed
bounded approximant of error `2 * η / (1 + 2 * η)`. -/
theorem signedBoundedApproxDegLe_of_bbcmw {n d : ℕ} {f : Assignment n → Bool} {η : ℝ}
    (hη0 : 0 ≤ η)
    (h : PNP.BBCMWQuantumQueryPolyCore.ApproxDegLe f η d) :
    SignedBoundedApproxDegLe f (2 * η / (1 + 2 * η)) d := by
  obtain ⟨p, hp, hbp⟩ := h
  have hbt : PNP.BunThalerDualCompositionCore.ApproxDegLe ℝ f (2 * η) d := by
    let r : Assignment n → ℝ := fun x => 2 * p x - 1
    refine ⟨r, (hasDegreeLe_iff_degLe r).mpr
      ((hp.const_mul 2).sub ((degLe_const 1).mono_deg (Nat.zero_le d))), fun x => ?_⟩
    have hx := abs_le.mp (hbp x)
    dsimp only [r]
    rw [abs_le]
    cases hfx : f x
    · rw [hfx, bitVal] at hx; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hx
      rw [boolPM_false]; constructor <;> linarith
    · rw [hfx, bitVal] at hx; simp only [↓reduceIte] at hx
      rw [boolPM_true]; constructor <;> linarith
  exact signedBoundedApproxDegLe_of_bunThaler (by linarith) hbt

/-- Bounded `[0, 1/3] / [2/3, 1]` approximate degree dominates unrestricted `BBCMW.approxDeg`. -/
theorem bbcmw_approxDeg_le_boundedApproxDeg {n : ℕ} (f : Assignment n → Bool) :
    PNP.BBCMWQuantumQueryPolyCore.approxDeg f ≤ boundedApproxDeg f (1 / 3) := by
  obtain ⟨p, hp, hbp⟩ := boundedApproxDegLe_self f (by norm_num : (0 : ℝ) ≤ 1 / 3)
  refine PNP.BBCMWQuantumQueryPolyCore.approxDeg_le ⟨p, hp, fun x => ?_⟩
  rw [abs_le]
  cases hfx : f x
  · obtain ⟨h0, h1⟩ := (hbp x).1 hfx
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte, sub_zero]
    constructor <;> linarith
  · obtain ⟨h0, h1⟩ := (hbp x).2 hfx
    simp only [bitVal, ↓reduceIte]
    constructor <;> linarith

/-- `BunThaler` `±1`-error-`1/3` approximate degree dominates bounded `[0, 1/3] / [2/3, 1]`
approximate degree (in fact achieving bounded error `1/4 ≤ 1/3`). -/
theorem boundedApproxDeg_le_bunThaler_approxDeg {n : ℕ} (f : Assignment n → Bool) :
    boundedApproxDeg f (1 / 3) ≤ PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) := by
  have hbt : PNP.BunThalerDualCompositionCore.ApproxDegLe ℝ f (1 / 3)
      (PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3)) :=
    Nat.sInf_mem (s := { d | PNP.BunThalerDualCompositionCore.ApproxDegLe ℝ f (1 / 3) d })
      ⟨n, PNP.BunThalerDualCompositionCore.approxDegLe_n f (by norm_num)⟩
  have hs := signedBoundedApproxDegLe_of_bunThaler (by norm_num : (0 : ℝ) ≤ 1 / 3) hbt
  obtain ⟨p, hp, hbp⟩ := (boundedApproxDegLe_iff_signed f _ _).mpr hs
  refine boundedApproxDeg_le ⟨p, hp, fun x => ⟨fun hf => ?_, fun ht => ?_⟩⟩
  · obtain ⟨h0, h1⟩ := (hbp x).1 hf
    exact ⟨h0, h1.trans (by norm_num)⟩
  · obtain ⟨h0, h1⟩ := (hbp x).2 ht
    exact ⟨(by norm_num : (1 - 1 / 3 : ℝ) ≤ 1 - (1 / 3) / (1 + 1 / 3)).trans h0, h1⟩

/-- Every `T`-query bounded-error quantum algorithm produces a `[0, 1]`-bounded `1/3`-approximating
polynomial of degree `≤ 2T`, because acceptance probabilities automatically lie in `[0, 1]`. -/
theorem boundedApproxDeg_le_two_mul_of_q2Le {n T : ℕ} {f : Assignment n → Bool}
    (h : Q2Le f T) : boundedApproxDeg f (1 / 3) ≤ 2 * T := by
  obtain ⟨m, A, acc, hT, hA⟩ := h
  refine (boundedApproxDeg_le (d := 2 * A.T) ?_).trans (by omega)
  refine ⟨fun x => A.prob x acc, A.prob_degLe acc, fun x => ?_⟩
  have hnn : 0 ≤ A.prob x acc := A.prob_nonneg x acc
  have hle1 : A.prob x acc ≤ 1 := A.prob_le_one x acc
  have hx := abs_le.mp (hA x)
  constructor
  · intro hf
    rw [hf, bitVal] at hx; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hx
    exact ⟨hnn, hx.2⟩
  · intro ht
    rw [ht, bitVal] at hx; simp only [↓reduceIte] at hx
    exact ⟨by linarith, hle1⟩

end DegreeConventions

/-! ## Section 2: Walsh–Hadamard Conjugation & Commutator Reduction (`Lemmas 11–12, 19–20`) -/

section HadamardCommutator

/-- Unnormalized Walsh–Hadamard sign `(-1)^{⟨x, y⟩} = ∏_i (-1)^{x_i ∧ y_i}`. -/
def hadamardSign {n : ℕ} (x y : Assignment n) : ℝ :=
  ∏ i : Fin n, if x i && y i then (-1 : ℝ) else 1

/-- Symmetry of `hadamardSign`. -/
theorem hadamardSign_comm {n : ℕ} (x y : Assignment n) :
    hadamardSign x y = hadamardSign y x := by
  unfold hadamardSign
  refine Finset.prod_congr rfl fun i _ => by rw [Bool.and_comm]

/-- Multiplicativity of `hadamardSign` under bitwise XOR (`xorAssign x y i = xor (x i) (y i)`). -/
theorem hadamardSign_mul_left {n : ℕ} (x y z : Assignment n) :
    hadamardSign x z * hadamardSign y z = hadamardSign (fun i => xor (x i) (y i)) z := by
  unfold hadamardSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hxi : x i <;> cases hyi : y i <;> cases hzi : z i <;> simp [hxi, hyi]

/-- Flipping coordinate `i` multiplies `hadamardSign x y` by `if y i then -1 else 1`. -/
theorem hadamardSign_flipBit {n : ℕ} (x y : Assignment n) (i : Fin n) :
    hadamardSign (flipBit x i) y = (if y i then (-1 : ℝ) else 1) * hadamardSign x y := by
  unfold hadamardSign
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => if x j && y j then (-1 : ℝ) else 1)
      (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, (if flipBit x i j && y j then (-1 : ℝ) else 1) =
      ∏ j ∈ Finset.univ.erase i, (if x j && y j then (-1 : ℝ) else 1) :=
    Finset.prod_congr rfl fun j hj => by rw [flipBit_ne_coord x (Finset.mem_erase.mp hj).1]
  rw [hrest, flipBit_self, ← mul_assoc]
  congr 1
  cases x i <;> cases y i <;> norm_num

/-- Orthogonality of `hadamardSign`: `∑ z, (-1)^{⟨x, z⟩} (-1)^{⟨z, y⟩} = if x = y then 2^n else 0`. -/
theorem sum_hadamardSign_mul {n : ℕ} (x y : Assignment n) :
    ∑ z : Assignment n, hadamardSign x z * hadamardSign z y =
      if x = y then (2 : ℝ) ^ n else 0 := by
  have hterm : ∀ z : Assignment n, hadamardSign x z * hadamardSign z y =
      ∏ i : Fin n, if xor (x i) (y i) && z i then (-1 : ℝ) else 1 := fun z => by
    rw [hadamardSign_comm z y, hadamardSign_mul_left]; rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    if xor (x i) (y i) && b then (-1 : ℝ) else 1)]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Bool.xor_self, Bool.false_and, Fintype.sum_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · rw [ite_eq_right hxy]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [Fintype.sum_bool]
    cases hx : x i₀ <;> cases hy : y i₀ <;> simp_all

/-- Normalized `2^n × 2^n` Walsh–Hadamard matrix `H_{xy} = 2^{-n/2} (-1)^{⟨x, y⟩}`. -/
noncomputable def hadamardMat (n : ℕ) : Matrix (Assignment n) (Assignment n) ℝ :=
  fun x y => (1 / Real.sqrt ((2 : ℝ) ^ n)) * hadamardSign x y

/-- `hadamardMat n` is symmetric. -/
theorem hadamardMat_symm (n : ℕ) : (hadamardMat n)ᵀ = hadamardMat n := by
  ext x y
  simp [hadamardMat, hadamardSign_comm]

/-- `hadamardMat n` is an orthogonal involution: `H * H = 1`. -/
theorem hadamardMat_mul_self (n : ℕ) : hadamardMat n * hadamardMat n = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsq : (1 / Real.sqrt ((2 : ℝ) ^ n)) * (1 / Real.sqrt ((2 : ℝ) ^ n)) = 1 / (2 : ℝ) ^ n := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  have hpull : ∑ z : Assignment n, hadamardMat n x z * hadamardMat n z y =
      (1 / (2 : ℝ) ^ n) * ∑ z : Assignment n, hadamardSign x z * hadamardSign z y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [hadamardMat]
    calc (1 / Real.sqrt ((2 : ℝ) ^ n)) * hadamardSign x z *
          ((1 / Real.sqrt ((2 : ℝ) ^ n)) * hadamardSign z y)
        = ((1 / Real.sqrt ((2 : ℝ) ^ n)) * (1 / Real.sqrt ((2 : ℝ) ^ n))) *
            (hadamardSign x z * hadamardSign z y) := by ring
      _ = (1 / (2 : ℝ) ^ n) * (hadamardSign x z * hadamardSign z y) := by rw [hsq]
  rw [hpull, sum_hadamardSign_mul]
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  by_cases hxy : x = y
  · simp only [hxy, ↓reduceIte]
    exact one_div_mul_cancel h2n
  · simp [hxy]

/-- Hypercube adjacency matrix `(A_H)_{xy} = 1` iff `|x ⊕ y| = 1`. -/
def hypercubeAdj (n : ℕ) : Matrix (Assignment n) (Assignment n) ℝ :=
  fun x y => if hammingDist x y = 1 then 1 else 0

/-- Diagonal Hamming-weight matrix `X_{xx} = |x|`. -/
def weightDiag (n : ℕ) : Matrix (Assignment n) (Assignment n) ℝ :=
  Matrix.diagonal fun x : Assignment n => (weight x : ℝ)

/-- Diagonalization of the hypercube adjacency matrix in the Walsh–Hadamard basis:
`H * A_H * H = n • 1 - 2 • X` (`ABKRT` Eq. 10). -/
theorem hadamard_hypercubeAdj_hadamard (n : ℕ) :
    hadamardMat n * hypercubeAdj n * hadamardMat n =
      (n : ℝ) • (1 : Matrix (Assignment n) (Assignment n) ℝ) - (2 : ℝ) • weightDiag n := by
  ext x y
  have hsq : (1 / Real.sqrt ((2 : ℝ) ^ n)) * (1 / Real.sqrt ((2 : ℝ) ^ n)) = 1 / (2 : ℝ) ^ n := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  have hAH_mul : ∀ z : Assignment n,
      (hypercubeAdj n * hadamardMat n) z y =
        (∑ i : Fin n, if y i then (-1 : ℝ) else 1) * hadamardMat n z y := by
    intro z
    rw [Matrix.mul_apply]
    have hsum_flip : ∑ w : Assignment n, hypercubeAdj n z w * hadamardMat n w y =
        ∑ i : Fin n, hadamardMat n (flipBit z i) y := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun i : Fin n => flipBit z i))
        (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun _ _ _ _ h => flipBit_injective_coord z h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hypercubeAdj, hammingDist_flipBit]
      · intro w _ hw
        have hnd : hammingDist z w ≠ 1 := by
          intro h1
          obtain ⟨i, rfl⟩ := hammingDist_eq_one_iff.mp h1
          exact hw (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        simp [hypercubeAdj, hnd]
    rw [hsum_flip, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [hadamardMat]
    rw [hadamardSign_flipBit]
    ring
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [hAH_mul]
  have hpull : ∑ z : Assignment n,
        hadamardMat n x z * ((∑ i : Fin n, if y i then (-1 : ℝ) else 1) * hadamardMat n z y) =
      (∑ i : Fin n, if y i then (-1 : ℝ) else 1) *
        ((1 / (2 : ℝ) ^ n) * ∑ z : Assignment n, hadamardSign x z * hadamardSign z y) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [hadamardMat]
    calc (1 / Real.sqrt ((2 : ℝ) ^ n)) * hadamardSign x z *
          ((∑ i : Fin n, if y i then (-1 : ℝ) else 1) *
            ((1 / Real.sqrt ((2 : ℝ) ^ n)) * hadamardSign z y))
        = (∑ i : Fin n, if y i then (-1 : ℝ) else 1) *
            (((1 / Real.sqrt ((2 : ℝ) ^ n)) * (1 / Real.sqrt ((2 : ℝ) ^ n))) *
              (hadamardSign x z * hadamardSign z y)) := by ring
      _ = (∑ i : Fin n, if y i then (-1 : ℝ) else 1) *
            ((1 / (2 : ℝ) ^ n) * (hadamardSign x z * hadamardSign z y)) := by rw [hsq]
  rw [hpull, sum_hadamardSign_mul]
  have hsum_y : (∑ i : Fin n, if y i then (-1 : ℝ) else 1) = (n : ℝ) - 2 * (weight y : ℝ) := by
    have hsplit : ∑ i : Fin n, (if y i then (-1 : ℝ) else 1) =
        ∑ i : Fin n, (1 - 2 * bitVal ℝ (y i)) :=
      Finset.sum_congr rfl fun i _ => by cases y i <;> simp [bitVal]; norm_num
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hwt' : ∑ i : Fin n, bitVal ℝ (y i) = (weight y : ℝ) := by
      unfold weight
      have : ∀ i : Fin n, bitVal ℝ (y i) = if y i = true then (1 : ℝ) else 0 := fun i => by
        cases y i <;> simp [bitVal]
      simp_rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hwt']
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, weightDiag,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, one_div_mul_cancel h2n, mul_one, hsum_y]
  · simp [hxy]

/-- Inverse form of hypercube diagonalization: `A_H = H * (n • 1 - 2 • X) * H`. -/
theorem hypercubeAdj_eq_hadamard (n : ℕ) :
    hypercubeAdj n =
      hadamardMat n *
        ((n : ℝ) • (1 : Matrix (Assignment n) (Assignment n) ℝ) - (2 : ℝ) • weightDiag n) *
        hadamardMat n := by
  rw [← hadamard_hypercubeAdj_hadamard n]
  calc hypercubeAdj n
      = 1 * hypercubeAdj n * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (hadamardMat n * hadamardMat n) * hypercubeAdj n * (hadamardMat n * hadamardMat n) := by
          rw [hadamardMat_mul_self]
    _ = hadamardMat n * (hadamardMat n * hypercubeAdj n * hadamardMat n) * hadamardMat n := by
          simp [Matrix.mul_assoc]

/-- Hadamard-conjugated diagonal matrix `R_q = H * diag(q) * H`. -/
noncomputable def hadamardDiag {n : ℕ} (q : Assignment n → ℝ) :
    Matrix (Assignment n) (Assignment n) ℝ :=
  hadamardMat n * Matrix.diagonal q * hadamardMat n

/-- `hadamardDiag q` is symmetric. -/
theorem hadamardDiag_symm {n : ℕ} (q : Assignment n → ℝ) : (hadamardDiag q)ᵀ = hadamardDiag q := by
  unfold hadamardDiag
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hadamardMat_symm, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- If `|q x| ≤ 1` for all `x`, then `matOpNorm (hadamardDiag q) ≤ 1`. -/
theorem matOpNorm_hadamardDiag_le_one {n : ℕ} {q : Assignment n → ℝ}
    (hq : ∀ x : Assignment n, |q x| ≤ 1) :
    matOpNorm (hadamardDiag q) ≤ 1 := by
  rw [hadamardDiag, matOpNorm_conj_of_symm_invol (hadamardMat_symm n) (hadamardMat_mul_self n)]
  exact matOpNorm_diagonal_le zero_le_one hq

/-- **ABKRT '21 Lemma 11 (`abkrt21_lem11_hadamard_sensMatrix`):**
For `g = boolPM ℝ ∘ f` and `R = H diag(g) H`, `2 • A_f = A_H - diag(g) A_H diag(g)` and
`H A_f H = R X R - X`. -/
theorem abkrt21_lem11_hadamard_sensMatrix {n : ℕ} (f : Assignment n → Bool) :
    let g : Assignment n → ℝ := fun x => boolPM ℝ (f x)
    let R := hadamardDiag g
    (2 : ℝ) • sensMatrix f =
      hypercubeAdj n - Matrix.diagonal g * hypercubeAdj n * Matrix.diagonal g ∧
    hadamardMat n * sensMatrix f * hadamardMat n = R * weightDiag n * R - weightDiag n := by
  intro g R
  have h2Af : (2 : ℝ) • sensMatrix f =
      hypercubeAdj n - Matrix.diagonal g * hypercubeAdj n * Matrix.diagonal g := by
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, sensMatrix, Matrix.sub_apply, hypercubeAdj,
      Matrix.diagonal_mul, Matrix.mul_diagonal, g]
    by_cases h1 : hammingDist x y = 1
    · simp only [h1, true_and, ↓reduceIte]
      cases hx : f x <;> cases hy : f y <;> simp [boolPM] <;> norm_num
    · simp [h1]
  refine ⟨h2Af, ?_⟩
  have hRsq : R * R = 1 := by
    have hg2 : Matrix.diagonal g * Matrix.diagonal g = 1 := by
      ext x y
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp [g]
      · simp [hxy]
    calc R * R
        = hadamardMat n * Matrix.diagonal g * (hadamardMat n * hadamardMat n) *
            Matrix.diagonal g * hadamardMat n := by simp [R, hadamardDiag, Matrix.mul_assoc]
      _ = hadamardMat n * (Matrix.diagonal g * Matrix.diagonal g) * hadamardMat n := by
            rw [hadamardMat_mul_self, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hg2, Matrix.mul_one, hadamardMat_mul_self]
  have hconj : (2 : ℝ) • (hadamardMat n * sensMatrix f * hadamardMat n) =
      (2 : ℝ) • (R * weightDiag n * R - weightDiag n) := by
    calc (2 : ℝ) • (hadamardMat n * sensMatrix f * hadamardMat n)
        = hadamardMat n * ((2 : ℝ) • sensMatrix f) * hadamardMat n := by
            simp
      _ = hadamardMat n * hypercubeAdj n * hadamardMat n -
            hadamardMat n * (Matrix.diagonal g * hypercubeAdj n * Matrix.diagonal g) *
              hadamardMat n := by
            rw [h2Af, Matrix.mul_sub, Matrix.sub_mul]
      _ = ((n : ℝ) • 1 - (2 : ℝ) • weightDiag n) -
            R * ((n : ℝ) • 1 - (2 : ℝ) • weightDiag n) * R := by
            rw [hadamard_hypercubeAdj_hadamard]
            congr 1
            rw [← hadamard_hypercubeAdj_hadamard n]
            calc hadamardMat n * (Matrix.diagonal g * hypercubeAdj n * Matrix.diagonal g) *
                  hadamardMat n
                = hadamardMat n * Matrix.diagonal g * (hadamardMat n * hadamardMat n) *
                    hypercubeAdj n * (hadamardMat n * hadamardMat n) * Matrix.diagonal g *
                    hadamardMat n := by
                    rw [hadamardMat_mul_self, Matrix.mul_one, Matrix.mul_one]
                    simp [Matrix.mul_assoc]
              _ = R * (hadamardMat n * hypercubeAdj n * hadamardMat n) * R := by
                    simp [R, hadamardDiag, Matrix.mul_assoc]
      _ = (2 : ℝ) • (R * weightDiag n * R - weightDiag n) := by
            ext x y
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.mul_one, hRsq, Matrix.sub_apply, Matrix.smul_apply,
              smul_eq_mul]
            ring
  ext x y
  have hxy := congrFun (congrFun hconj x) y
  simp only [Matrix.smul_apply, smul_eq_mul] at hxy
  linarith

/-- **ABKRT '21 Lemma 12 (`abkrt21_lem12_hadamardDiag_band`):**
For any real function `q : Assignment n → ℝ` of degree `≤ d`, `(H diag(q) H)_{xy} = 0` whenever
`hammingDist x y > d`. -/
theorem abkrt21_lem12_hadamardDiag_band {n d : ℕ} {q : Assignment n → ℝ}
    (hq : HasDegreeLe ℝ d q) {x y : Assignment n} (hdist : d < hammingDist x y) :
    hadamardDiag q x y = 0 := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => x i ≠ y i
  have hScard : S.card = hammingDist x y := rfl
  have hsq : (1 / Real.sqrt ((2 : ℝ) ^ n)) * (1 / Real.sqrt ((2 : ℝ) ^ n)) = 1 / (2 : ℝ) ^ n := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  have hentry : hadamardDiag q x y =
      ((-1 : ℝ) ^ S.card) * fourierCoeff ℝ q S := by
    rw [hadamardDiag, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    have hterm : ∀ z : Assignment n,
        hadamardMat n x z * q z * hadamardMat n z y =
          ((-1 : ℝ) ^ S.card) * (((2 : ℝ) ^ n)⁻¹ * (q z * fourierChar ℝ S z)) := by
      intro z
      dsimp only [hadamardMat]
      have hsign : hadamardSign x z * hadamardSign z y =
          (-1 : ℝ) ^ S.card * fourierChar ℝ S z := by
        rw [hadamardSign_comm z y, hadamardSign_mul_left]
        unfold hadamardSign fourierChar
        rw [← Finset.prod_subset (s₁ := S) (Finset.subset_univ _)]
        · rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : x i ≠ y i := (Finset.mem_filter.mp hi).2
          cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all [boolPM]
        · intro i _ hi
          have heq : x i = y i := by
            by_contra hne
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [heq]
      calc (1 / Real.sqrt ((2 : ℝ) ^ n)) * hadamardSign x z * q z *
            ((1 / Real.sqrt ((2 : ℝ) ^ n)) * hadamardSign z y)
          = ((1 / Real.sqrt ((2 : ℝ) ^ n)) * (1 / Real.sqrt ((2 : ℝ) ^ n))) *
              (q z * (hadamardSign x z * hadamardSign z y)) := by ring
        _ = (1 / (2 : ℝ) ^ n) * (q z * ((-1 : ℝ) ^ S.card * fourierChar ℝ S z)) := by
              rw [hsq, hsign]
        _ = (-1 : ℝ) ^ S.card * (((2 : ℝ) ^ n)⁻¹ * (q z * fourierChar ℝ S z)) := by
              rw [one_div]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rfl
  rw [hentry, fourierCoeff_eq_zero_of_hasDegreeLe hq (by omega : d < S.card), mul_zero]

/-- Commutator matrix `B_q = (diag(q) A_H - A_H diag(q)) / 2` (`ABKRT` Eq. 41). -/
noncomputable def diffCommMat {n : ℕ} (q : Assignment n → ℝ) :
    Matrix (Assignment n) (Assignment n) ℝ :=
  (1 / 2 : ℝ) • (Matrix.diagonal q * hypercubeAdj n - hypercubeAdj n * Matrix.diagonal q)

/-- Entrywise formula for `diffCommMat q` (`ABKRT` Eq. 41):
`(B_q)_{xy} = (q x - q y) / 2` if `|x ⊕ y| = 1`, else `0`. -/
theorem diffCommMat_apply {n : ℕ} (q : Assignment n → ℝ) (x y : Assignment n) :
    diffCommMat q x y = if hammingDist x y = 1 then (q x - q y) / 2 else 0 := by
  simp only [diffCommMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, hypercubeAdj, smul_eq_mul]
  split_ifs <;> ring

/-- **ABKRT '21 Lemma 19 (`abkrt21_lem19_spectralSens_le_Bq`):**
If `q` is a signed bounded `ε`-approximating polynomial for `f` (`ε ∈ [0, 1/2)`), then
`(1 - 2 * ε) * λ(f) ≤ ‖B_q‖` and `λ(f) ≤ ‖B_q‖ / (1 - 2 * ε)`. -/
theorem abkrt21_lem19_spectralSens_le_Bq {n : ℕ} {f : Assignment n → Bool} {ε : ℝ}
    (hε : ε < 1 / 2) {q : Assignment n → ℝ}
    (hq : ∀ x : Assignment n,
      (f x = false → -1 ≤ q x ∧ q x ≤ -1 + 2 * ε) ∧
      (f x = true → 1 - 2 * ε ≤ q x ∧ q x ≤ 1)) :
    (1 - 2 * ε) * spectralSens f ≤ matOpNorm (diffCommMat q) ∧
      spectralSens f ≤ matOpNorm (diffCommMat q) / (1 - 2 * ε) := by
  have h12_pos : 0 < 1 - 2 * ε := by linarith
  have hmain : (1 - 2 * ε) * spectralSens f ≤ matOpNorm (diffCommMat q) := by
    by_cases hpos : 0 < spectralSens f
    · obtain ⟨v, hv_nn, -, -, -, -, hv0_half, hv1_half, -, hdot10⟩ :=
        spectralSens_bipartite_eigenvector hpos
      let u₁ : Assignment n → ℝ := fun x => Real.sqrt 2 * (if f x = true then v x else 0)
      let u₀ : Assignment n → ℝ := fun y => Real.sqrt 2 * (if f y = false then v y else 0)
      have hu₁ : vecNormSq u₁ = 1 := by
        simp only [vecNormSq, u₁, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          ← Finset.mul_sum]
        have : ∑ x : Assignment n, (if f x = true then v x else 0) ^ 2 = 1 / 2 := hv1_half
        rw [this]; norm_num
      have hu₀ : vecNormSq u₀ = 1 := by
        simp only [vecNormSq, u₀, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          ← Finset.mul_sum]
        have : ∑ y : Assignment n, (if f y = false then v y else 0) ^ 2 = 1 / 2 := hv0_half
        rw [this]; norm_num
      have hge : (1 - 2 * ε) * spectralSens f ≤ u₁ ⬝ᵥ (diffCommMat q *ᵥ u₀) := by
        have hsens_eq : u₁ ⬝ᵥ (sensMatrix f *ᵥ u₀) = spectralSens f := by
          have h2 : u₁ ⬝ᵥ (sensMatrix f *ᵥ u₀) =
              2 * ((fun x => if f x = true then v x else 0) ⬝ᵥ
                (sensMatrix f *ᵥ fun y => if f y = false then v y else 0)) := by
            simp only [dotProduct, Matrix.mulVec, u₁, u₀, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 :=
              Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
            calc Real.sqrt 2 * (if f x = true then v x else 0) *
                  (sensMatrix f x y * (Real.sqrt 2 * (if f y = false then v y else 0)))
                = (Real.sqrt 2 * Real.sqrt 2) * ((if f x = true then v x else 0) *
                    (sensMatrix f x y * (if f y = false then v y else 0))) := by ring
              _ = 2 * ((if f x = true then v x else 0) *
                    (sensMatrix f x y * (if f y = false then v y else 0))) := by rw [hsq2]
          rw [h2, hdot10]; ring
        rw [← hsens_eq]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        have hu1_nn : 0 ≤ u₁ x := by
          dsimp only [u₁]; split_ifs
          · exact mul_nonneg (Real.sqrt_nonneg _) (hv_nn x)
          · simp
        have hu0_nn : 0 ≤ u₀ y := by
          dsimp only [u₀]; split_ifs
          · exact mul_nonneg (Real.sqrt_nonneg _) (hv_nn y)
          · simp
        by_cases hfx : f x = true
        · by_cases hfy : f y = false
          · have hentry : (1 - 2 * ε) * sensMatrix f x y ≤ diffCommMat q x y := by
              rw [diffCommMat_apply]
              by_cases h1 : hammingDist x y = 1
              · have hsf : sensMatrix f x y = 1 := by simp [sensMatrix, h1, hfx, hfy]
                rw [hsf, mul_one]
                simp only [h1, ↓reduceIte]
                have hqx := (hq x).2 hfx
                have hqy := (hq y).1 hfy
                linarith
              · simp [sensMatrix, h1]
            calc (1 - 2 * ε) * (u₁ x * (sensMatrix f x y * u₀ y))
                = u₁ x * (((1 - 2 * ε) * sensMatrix f x y) * u₀ y) := by ring
              _ ≤ u₁ x * (diffCommMat q x y * u₀ y) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hentry hu0_nn) hu1_nn
          · simp [u₀, hfy]
        · simp [u₁, hfx]
      exact hge.trans (dotProduct_mulVec_le_matOpNorm (diffCommMat q) hu₁ hu₀)
    · have h0 : spectralSens f = 0 := le_antisymm (not_lt.mp hpos) (spectralSens_nonneg f)
      rw [h0, mul_zero]
      exact matOpNorm_nonneg _
  exact ⟨hmain, (le_div_iff₀ h12_pos).mpr (by linarith)⟩

/-- Hamming-weight difference matrix `W_{xy} = |x| - |y|` (`ABKRT` Section 4.3). -/
def weightDiffMat (n : ℕ) : Matrix (Assignment n) (Assignment n) ℝ :=
  fun x y => (weight x : ℝ) - (weight y : ℝ)

/-- **ABKRT '21 Lemma 20 (`abkrt21_lem20_hadamard_Bq_eq_schur`):**
`H * B_q * H = W ⊙ R_q` and consequently `‖B_q‖ = ‖W ⊙ R_q‖` (`ABKRT` Eq. 43–44). -/
theorem abkrt21_lem20_hadamard_Bq_eq_schur {n : ℕ} (q : Assignment n → ℝ) :
    hadamardMat n * diffCommMat q * hadamardMat n =
      hadamardProd (weightDiffMat n) (hadamardDiag q) ∧
    matOpNorm (diffCommMat q) =
      matOpNorm (hadamardProd (weightDiffMat n) (hadamardDiag q)) := by
  have hconj : hadamardMat n * diffCommMat q * hadamardMat n =
      hadamardProd (weightDiffMat n) (hadamardDiag q) := by
    have hmid : hadamardMat n * diffCommMat q * hadamardMat n =
        weightDiag n * hadamardDiag q - hadamardDiag q * weightDiag n := by
      calc hadamardMat n * diffCommMat q * hadamardMat n
          = (1 / 2 : ℝ) •
              (hadamardMat n * (Matrix.diagonal q * hypercubeAdj n) * hadamardMat n -
               hadamardMat n * (hypercubeAdj n * Matrix.diagonal q) * hadamardMat n) := by
              simp [diffCommMat, Matrix.mul_sub, Matrix.sub_mul]
        _ = (1 / 2 : ℝ) •
              (hadamardDiag q * ((n : ℝ) • 1 - (2 : ℝ) • weightDiag n) -
               ((n : ℝ) • 1 - (2 : ℝ) • weightDiag n) * hadamardDiag q) := by
              congr 1; congr 1
              · rw [← hadamard_hypercubeAdj_hadamard n]
                calc hadamardMat n * (Matrix.diagonal q * hypercubeAdj n) * hadamardMat n
                    = hadamardMat n * Matrix.diagonal q * (hadamardMat n * hadamardMat n) *
                        hypercubeAdj n * hadamardMat n := by
                        rw [hadamardMat_mul_self, Matrix.mul_one]; simp [Matrix.mul_assoc]
                  _ = hadamardDiag q * (hadamardMat n * hypercubeAdj n * hadamardMat n) := by
                        simp [hadamardDiag, Matrix.mul_assoc]
              · rw [← hadamard_hypercubeAdj_hadamard n]
                calc hadamardMat n * (hypercubeAdj n * Matrix.diagonal q) * hadamardMat n
                    = hadamardMat n * hypercubeAdj n * (hadamardMat n * hadamardMat n) *
                        Matrix.diagonal q * hadamardMat n := by
                        rw [hadamardMat_mul_self, Matrix.mul_one]; simp [Matrix.mul_assoc]
                  _ = (hadamardMat n * hypercubeAdj n * hadamardMat n) * hadamardDiag q := by
                        simp [hadamardDiag, Matrix.mul_assoc]
        _ = weightDiag n * hadamardDiag q - hadamardDiag q * weightDiag n := by
              ext x y
              simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul,
                Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_eq_mul]
              ring
    rw [hmid]
    ext x y
    simp only [Matrix.sub_apply, weightDiag, Matrix.diagonal_mul, Matrix.mul_diagonal,
      hadamardProd, weightDiffMat]
    ring
  refine ⟨hconj, ?_⟩
  rw [← hconj]
  exact (matOpNorm_conj_of_symm_invol (hadamardMat_symm n) (hadamardMat_mul_self n) _).symm

end HadamardCommutator

/-! ## Section 3: Schur Product Norm `γ₂`, Explicit `2d × (n + 1)` Toeplitz Factorization, &
`Theorems 10 and 18` (`Lemmas 22–24`) -/

section Gamma2AndTheorem18

/-- Maximum column Euclidean `ℓ₂`-norm `c(X) = max_j ‖X_{·, j}‖₂` (`ABKRT` Definition 21). -/
noncomputable def colMaxNorm {r c : Type*} [Fintype r] [Fintype c] (X : Matrix r c ℝ) : ℝ :=
  sSup { t : ℝ | ∃ j : c, t = vecNorm (fun i : r => X i j) }

/-- The set of column norms of `X` is bounded above. -/
private theorem bddAbove_colMaxNorm_set {r c : Type*} [Fintype r] [Fintype c] (X : Matrix r c ℝ) :
    BddAbove { t : ℝ | ∃ j : c, t = vecNorm (fun i : r => X i j) } :=
  ⟨∑ j : c, vecNorm (fun i : r => X i j), fun _ ⟨j, hj⟩ =>
    hj ▸ Finset.single_le_sum (fun k _ => vecNorm_nonneg (fun i : r => X i k)) (Finset.mem_univ j)⟩

/-- `colMaxNorm X ≥ 0`. -/
theorem colMaxNorm_nonneg {r c : Type*} [Fintype r] [Fintype c] (X : Matrix r c ℝ) :
    0 ≤ colMaxNorm X := by
  by_cases hne : ({ t : ℝ | ∃ j : c, t = vecNorm (fun i : r => X i j) }).Nonempty
  · obtain ⟨_, j, rfl⟩ := hne
    exact (vecNorm_nonneg _).trans (le_csSup (bddAbove_colMaxNorm_set X) ⟨j, rfl⟩)
  · rw [colMaxNorm, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Every column Euclidean norm is at most `colMaxNorm X`. -/
theorem vecNorm_col_le_colMaxNorm {r c : Type*} [Fintype r] [Fintype c] (X : Matrix r c ℝ) (j : c) :
    vecNorm (fun i : r => X i j) ≤ colMaxNorm X :=
  le_csSup (bddAbove_colMaxNorm_set X) ⟨j, rfl⟩

/-- Squared column norm bound: `∑ i, (X i j)² ≤ (colMaxNorm X)²`. -/
theorem vecNormSq_col_le_colMaxNorm_sq {r c : Type*} [Fintype r] [Fintype c]
    (X : Matrix r c ℝ) (j : c) :
    vecNormSq (fun i : r => X i j) ≤ colMaxNorm X ^ 2 := by
  have h := vecNorm_col_le_colMaxNorm X j
  have hsq := mul_self_le_mul_self (vecNorm_nonneg _) h
  rw [← sq, ← sq, vecNorm_sq] at hsq
  exact hsq

/-- `colMaxNorm X ≤ M` when every column has Euclidean norm at most `M ≥ 0`. -/
theorem colMaxNorm_le_of_forall {r c : Type*} [Fintype r] [Fintype c] {X : Matrix r c ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ j : c, vecNorm (fun i : r => X i j) ≤ M) :
    colMaxNorm X ≤ M := by
  by_cases hne : ({ t : ℝ | ∃ j : c, t = vecNorm (fun i : r => X i j) }).Nonempty
  · exact csSup_le hne fun _ ⟨j, hj⟩ => hj ▸ h j
  · rw [colMaxNorm, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hM

/-- **Schur / Factorization Norm `γ₂(A)`** (`ABKRT` Definition 21; Linial–Mendelson–Schechtman–
Shraibman 2007): `γ₂(A) = inf_{Xᵀ Y = A} c(X) c(Y)`. -/
noncomputable def gamma2Norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  sInf { t : ℝ | ∃ (k : ℕ) (X : Matrix (Fin k) m ℝ) (Y : Matrix (Fin k) n ℝ),
    Xᵀ * Y = A ∧ t = colMaxNorm X * colMaxNorm Y }

/-- Every finite real matrix admits a trivial factorization `Xᵀ * Y = A`. -/
theorem exists_gamma2_factor {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ∃ (k : ℕ) (X : Matrix (Fin k) m ℝ) (Y : Matrix (Fin k) n ℝ), Xᵀ * Y = A := by
  classical
  let e : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let X : Matrix (Fin (Fintype.card m)) m ℝ := fun a i => if a = e i then 1 else 0
  let Y : Matrix (Fin (Fintype.card m)) n ℝ := fun a j => A (e.symm a) j
  refine ⟨Fintype.card m, X, Y, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  dsimp only [X, Y]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Equiv.symm_apply_apply]

/-- `gamma2Norm A ≤ colMaxNorm X * colMaxNorm Y` for any factorization `Xᵀ * Y = A`. -/
theorem gamma2Norm_le_of_factor {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {k : ℕ} (X : Matrix (Fin k) m ℝ) (Y : Matrix (Fin k) n ℝ) (hXY : Xᵀ * Y = A) :
    gamma2Norm A ≤ colMaxNorm X * colMaxNorm Y := by
  have hbdd : BddBelow { t : ℝ | ∃ (k' : ℕ) (X' : Matrix (Fin k') m ℝ)
      (Y' : Matrix (Fin k') n ℝ), X'ᵀ * Y' = A ∧ t = colMaxNorm X' * colMaxNorm Y' } :=
    ⟨0, fun _ ⟨_, X', Y', _, ht⟩ => ht ▸ mul_nonneg (colMaxNorm_nonneg X') (colMaxNorm_nonneg Y')⟩
  exact csInf_le hbdd ⟨k, X, Y, hXY, rfl⟩

/-- **Schur Product Norm Inequality (Factorized Form):** if `Xᵀ * Y = A`, then
`‖A ⊙ B‖ ≤ c(X) * c(Y) * ‖B‖` (Walter 1986; Ando–Horn–Johnson 1987; LSS 2008). -/
theorem matOpNorm_hadamardProd_le_colMaxNorm {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℝ} {k : ℕ} (X : Matrix (Fin k) m ℝ) (Y : Matrix (Fin k) n ℝ)
    (hXY : Xᵀ * Y = A) :
    matOpNorm (hadamardProd A B) ≤ colMaxNorm X * colMaxNorm Y * matOpNorm B := by
  refine matOpNorm_le_of_bilinear
    (mul_nonneg (mul_nonneg (colMaxNorm_nonneg X) (colMaxNorm_nonneg Y)) (matOpNorm_nonneg B))
    fun u v hu hv => ?_
  have hexpand : u ⬝ᵥ (hadamardProd A B *ᵥ v) =
      ∑ a : Fin k, (fun i => X a i * u i) ⬝ᵥ (B *ᵥ (fun j => Y a j * v j)) := by
    have hA : ∀ i j, A i j = ∑ a : Fin k, X a i * Y a j := fun i j => by
      rw [← hXY, Matrix.mul_apply]
      rfl
    simp only [dotProduct, Matrix.mulVec, hadamardProd, Finset.mul_sum]
    simp_rw [hA, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ j : n,
        ∑ i : m, ∑ a : Fin k, u i * (X a i * Y a j * B i j * v j) =
        ∑ a : Fin k, ∑ i : m, X a i * u i * (B i j * (Y a j * v j)) := by
      intro j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
    calc ∑ j : n, ∑ i : m, ∑ a : Fin k, u i * (X a i * Y a j * B i j * v j)
        = ∑ j : n, ∑ a : Fin k, ∑ i : m, X a i * u i * (B i j * (Y a j * v j)) :=
            Finset.sum_congr rfl fun j _ => hswap j
      _ = ∑ a : Fin k, ∑ j : n, ∑ i : m, X a i * u i * (B i j * (Y a j * v j)) :=
            Finset.sum_comm
      _ = ∑ a : Fin k, ∑ i : m, ∑ j : n, X a i * u i * (B i j * (Y a j * v j)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
  let sx : Fin k → ℝ := fun a => vecNorm (fun i => X a i * u i)
  let sy : Fin k → ℝ := fun a => vecNorm (fun j => Y a j * v j)
  have hsum_sx : vecNormSq sx ≤ colMaxNorm X ^ 2 := by
    simp only [vecNormSq, sx, vecNorm_sq, mul_pow]
    rw [Finset.sum_comm]
    calc ∑ i : m, ∑ a : Fin k, X a i ^ 2 * u i ^ 2
        = ∑ i : m, (∑ a : Fin k, X a i ^ 2) * u i ^ 2 :=
            Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ i : m, colMaxNorm X ^ 2 * u i ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (vecNormSq_col_le_colMaxNorm_sq X i) (sq_nonneg _)
      _ = colMaxNorm X ^ 2 * vecNormSq u := (Finset.mul_sum _ _ _).symm
      _ = colMaxNorm X ^ 2 := by rw [hu, mul_one]
  have hsum_sy : vecNormSq sy ≤ colMaxNorm Y ^ 2 := by
    simp only [vecNormSq, sy, vecNorm_sq, mul_pow]
    rw [Finset.sum_comm]
    calc ∑ j : n, ∑ a : Fin k, Y a j ^ 2 * v j ^ 2
        = ∑ j : n, (∑ a : Fin k, Y a j ^ 2) * v j ^ 2 :=
            Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ j : n, colMaxNorm Y ^ 2 * v j ^ 2 :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (vecNormSq_col_le_colMaxNorm_sq Y j) (sq_nonneg _)
      _ = colMaxNorm Y ^ 2 * vecNormSq v := (Finset.mul_sum _ _ _).symm
      _ = colMaxNorm Y ^ 2 := by rw [hv, mul_one]
  have hcs : sx ⬝ᵥ sy ≤ colMaxNorm X * colMaxNorm Y := by
    have h1 := dotProduct_sq_le_vecNormSq_mul sx sy
    have h2 : vecNormSq sx * vecNormSq sy ≤ (colMaxNorm X * colMaxNorm Y) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul hsum_sx hsum_sy (vecNormSq_nonneg sy) (sq_nonneg _)
    have hnn : 0 ≤ colMaxNorm X * colMaxNorm Y :=
      mul_nonneg (colMaxNorm_nonneg X) (colMaxNorm_nonneg Y)
    have hsq : (sx ⬝ᵥ sy) ^ 2 ≤ (colMaxNorm X * colMaxNorm Y) ^ 2 := h1.trans h2
    nlinarith
  rw [hexpand]
  calc ∑ a : Fin k, (fun i => X a i * u i) ⬝ᵥ (B *ᵥ (fun j => Y a j * v j))
      ≤ ∑ a : Fin k, matOpNorm B * sx a * sy a :=
          Finset.sum_le_sum fun a _ =>
            (le_abs_self _).trans (abs_dotProduct_mulVec_le B _ _)
    _ = matOpNorm B * (sx ⬝ᵥ sy) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ matOpNorm B * (colMaxNorm X * colMaxNorm Y) :=
          mul_le_mul_of_nonneg_left hcs (matOpNorm_nonneg B)
    _ = colMaxNorm X * colMaxNorm Y * matOpNorm B := by ring

/-- **Schur Product Norm Inequality (`‖A ⊙ B‖ ≤ γ₂(A) * ‖B‖`):** Walter (1986),
Ando–Horn–Johnson (1987), Lee–Shraibman–Špalek (2008). -/
theorem matOpNorm_hadamardProd_le_gamma2Norm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    matOpNorm (hadamardProd A B) ≤ gamma2Norm A * matOpNorm B := by
  by_cases hB0 : matOpNorm B = 0
  · obtain ⟨k, X, Y, hXY⟩ := exists_gamma2_factor A
    have h0 := matOpNorm_hadamardProd_le_colMaxNorm (B := B) X Y hXY
    rw [hB0, mul_zero] at h0 ⊢
    exact h0
  · have hBpos : 0 < matOpNorm B := lt_of_le_of_ne (matOpNorm_nonneg B) (Ne.symm hB0)
    rw [← div_le_iff₀ hBpos]
    obtain ⟨k₀, X₀, Y₀, hXY₀⟩ := exists_gamma2_factor A
    refine le_csInf ⟨colMaxNorm X₀ * colMaxNorm Y₀, k₀, X₀, Y₀, hXY₀, rfl⟩ ?_
    rintro t ⟨k, X, Y, hXY, rfl⟩
    rw [div_le_iff₀ hBpos]
    exact matOpNorm_hadamardProd_le_colMaxNorm X Y hXY

/-- Weight difference is controlled by Hamming distance: `||x| - |y|| ≤ |x ⊕ y|`. -/
theorem abs_weight_sub_le_hammingDist {n : ℕ} (x y : Assignment n) :
    |(weight x : ℤ) - (weight y : ℤ)| ≤ (hammingDist x y : ℤ) := by
  have h1 : ∀ u v : Assignment n, (weight u : ℤ) - (weight v : ℤ) ≤ (hammingDist u v : ℤ) := by
    intro u v
    let Su : Finset (Fin n) := Finset.univ.filter fun i => u i = true
    let Sv : Finset (Fin n) := Finset.univ.filter fun i => v i = true
    let D : Finset (Fin n) := Finset.univ.filter fun i => u i ≠ v i
    have hsub : Su ⊆ Sv ∪ D := by
      intro i hi
      have hui : u i = true := (Finset.mem_filter.mp hi).2
      by_cases hvi : v i = true
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩)
      · have hne : u i ≠ v i := by rw [hui]; exact Ne.symm hvi
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    have hcard : Su.card ≤ Sv.card + D.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le Sv D)
    have : weight u ≤ weight v + hammingDist u v := hcard
    omega
  rw [abs_le]
  constructor
  · have h := h1 y x
    rw [hammingDist_comm] at h
    omega
  · exact h1 x y

/-- **ABKRT '21 Lemma 22 (`abkrt21_lem22_Bq_le_gamma2`):**
If `q` has degree `≤ d`, `|q x| ≤ 1` for all `x`, and `V` agrees with `W_{xy} = |x| - |y|`
whenever `||x| - |y|| ≤ d`, then `‖B_q‖ ≤ γ₂(V)`. -/
theorem abkrt21_lem22_Bq_le_gamma2 {n d : ℕ} {q : Assignment n → ℝ}
    (hq_deg : HasDegreeLe ℝ d q) (hq_bnd : ∀ x : Assignment n, |q x| ≤ 1)
    {V : Matrix (Assignment n) (Assignment n) ℝ}
    (hV : ∀ x y : Assignment n,
      |(weight x : ℤ) - (weight y : ℤ)| ≤ (d : ℤ) → V x y = weightDiffMat n x y) :
    matOpNorm (diffCommMat q) ≤ gamma2Norm V := by
  have heq : hadamardProd (weightDiffMat n) (hadamardDiag q) =
      hadamardProd V (hadamardDiag q) := by
    ext x y
    dsimp only [hadamardProd]
    by_cases hd : hammingDist x y ≤ d
    · have hw : |(weight x : ℤ) - (weight y : ℤ)| ≤ (d : ℤ) :=
        (abs_weight_sub_le_hammingDist x y).trans (by exact_mod_cast hd)
      rw [hV x y hw]
    · have hgt : d < hammingDist x y := by omega
      rw [abkrt21_lem12_hadamardDiag_band hq_deg hgt, mul_zero, mul_zero]
  rw [(abkrt21_lem20_hadamard_Bq_eq_schur q).2, heq]
  have h1 := matOpNorm_hadamardProd_le_gamma2Norm V (hadamardDiag q)
  have h2 := matOpNorm_hadamardDiag_le_one hq_bnd
  have hg_nn : 0 ≤ gamma2Norm V := by
    obtain ⟨k₀, X₀, Y₀, hXY₀⟩ := exists_gamma2_factor V
    refine le_csInf ⟨colMaxNorm X₀ * colMaxNorm Y₀, k₀, X₀, Y₀, hXY₀, rfl⟩ ?_
    rintro t ⟨_, X, Y, _, rfl⟩
    exact mul_nonneg (colMaxNorm_nonneg X) (colMaxNorm_nonneg Y)
  calc matOpNorm (hadamardProd V (hadamardDiag q))
      ≤ gamma2Norm V * matOpNorm (hadamardDiag q) := h1
    _ ≤ gamma2Norm V * 1 := mul_le_mul_of_nonneg_left h2 hg_nn
    _ = gamma2Norm V := mul_one _

/-- Hamming weight of `x : Assignment n` viewed as an index in `Fin (n + 1)`. -/
def weightIndex {n : ℕ} (x : Assignment n) : Fin (n + 1) :=
  ⟨weight x, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩

/-- Duplicating rows and columns of an `(n + 1) × (n + 1)` matrix `M` by Hamming weight. -/
def weightLiftMat {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Assignment n) (Assignment n) ℝ :=
  fun x y => M (weightIndex x) (weightIndex y)

/-- **ABKRT '21 Lemma 23 (`abkrt21_lem23_duplication_gamma2`):**
Duplicating rows and columns by Hamming weight does not increase `γ₂`:
`γ₂(weightLiftMat M) ≤ γ₂(M)`, and if `M_{st} = s - t` on `|s - t| ≤ d`, then
`weightLiftMat M` satisfies the hypothesis of Lemma 22. -/
theorem abkrt21_lem23_duplication_gamma2 {n d : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : ∀ s t : Fin (n + 1), |(s.val : ℤ) - (t.val : ℤ)| ≤ (d : ℤ) →
      M s t = (s.val : ℝ) - (t.val : ℝ)) :
    (∀ x y : Assignment n,
      |(weight x : ℤ) - (weight y : ℤ)| ≤ (d : ℤ) →
      weightLiftMat M x y = weightDiffMat n x y) ∧
    gamma2Norm (weightLiftMat M) ≤ gamma2Norm M := by
  refine ⟨fun x y hxy => hM (weightIndex x) (weightIndex y) hxy, ?_⟩
  obtain ⟨k₀, X₀, Y₀, hXY₀⟩ := exists_gamma2_factor M
  refine le_csInf ⟨colMaxNorm X₀ * colMaxNorm Y₀, k₀, X₀, Y₀, hXY₀, rfl⟩ ?_
  rintro t ⟨k, X, Y, hXY, rfl⟩
  let X' : Matrix (Fin k) (Assignment n) ℝ := fun a x => X a (weightIndex x)
  let Y' : Matrix (Fin k) (Assignment n) ℝ := fun a y => Y a (weightIndex y)
  have hfac : X'ᵀ * Y' = weightLiftMat M := by
    ext x y
    rw [Matrix.mul_apply]
    have h := congrFun (congrFun hXY (weightIndex x)) (weightIndex y)
    rw [Matrix.mul_apply] at h
    simp only [Matrix.transpose_apply] at h ⊢
    exact h
  have hX' : colMaxNorm X' ≤ colMaxNorm X :=
    colMaxNorm_le_of_forall (colMaxNorm_nonneg X) fun x =>
      vecNorm_col_le_colMaxNorm X (weightIndex x)
  have hY' : colMaxNorm Y' ≤ colMaxNorm Y :=
    colMaxNorm_le_of_forall (colMaxNorm_nonneg Y) fun y =>
      vecNorm_col_le_colMaxNorm Y (weightIndex y)
  exact (gamma2Norm_le_of_factor X' Y' hfac).trans
    (mul_le_mul hX' hY' (colMaxNorm_nonneg Y') (colMaxNorm_nonneg X))

/-- Explicit `2d × (n + 1)` left factor `S` of ABKRT Lemma 24 (`arXiv:2010.12629`, p. 17):
writing `s + j = a + b(2d)` with `0 ≤ a < 2d`, `S_{js} = (-1)^b` if `a < d`, else `0`. -/
def toeplitzFactorS (d n : ℕ) : Matrix (Fin (2 * d)) (Fin (n + 1)) ℝ :=
  fun j s =>
    if (s.val + j.val) % (2 * d) < d then (-1 : ℝ) ^ ((s.val + j.val) / (2 * d)) else 0

/-- Explicit `2d × (n + 1)` right factor `T` of ABKRT Lemma 24 (`arXiv:2010.12629`, p. 17):
writing `s + j = a + b(2d)` with `0 ≤ a < 2d`, `T_{js} = -(-1)^b` if `a ≥ d`, else `0`. -/
def toeplitzFactorT (d n : ℕ) : Matrix (Fin (2 * d)) (Fin (n + 1)) ℝ :=
  fun j s =>
    if d ≤ (s.val + j.val) % (2 * d) then -((-1 : ℝ) ^ ((s.val + j.val) / (2 * d))) else 0

/-- Periodic triangle-wave Toeplitz matrix `M = Sᵀ T` of ABKRT Lemma 24. -/
def toeplitzBandMat (d n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (toeplitzFactorS d n)ᵀ * toeplitzFactorT d n

/-- Shift modulo `2d` on `Fin (2d)` is a bijection (`d ≥ 1`). -/
private def modShiftEquiv {d : ℕ} (hd : 0 < d) (s : ℕ) : Fin (2 * d) ≃ Fin (2 * d) where
  toFun j := ⟨(s + j.val) % (2 * d), Nat.mod_lt _ (by omega)⟩
  invFun a := ⟨(a.val + (2 * d - s % (2 * d))) % (2 * d), Nat.mod_lt _ (by omega)⟩
  left_inv j := by
    apply Fin.ext
    have hs : s % (2 * d) < 2 * d := Nat.mod_lt s (by omega)
    have hdiv : 2 * d * (s / (2 * d)) + s % (2 * d) = s := Nat.div_add_mod s (2 * d)
    have heq : (s + j.val) % (2 * d) + (2 * d - s % (2 * d)) ≡ j.val [MOD 2 * d] := by
      have h1 : (s + j.val) % (2 * d) ≡ s + j.val [MOD 2 * d] := Nat.mod_modEq _ _
      have h2 : s + j.val + (2 * d - s % (2 * d)) =
          (2 * d) * (s / (2 * d) + 1) + j.val := by rw [mul_add, mul_one]; omega
      calc (s + j.val) % (2 * d) + (2 * d - s % (2 * d))
          ≡ s + j.val + (2 * d - s % (2 * d)) [MOD 2 * d] := h1.add_right _
        _ = (2 * d) * (s / (2 * d) + 1) + j.val := h2
        _ ≡ j.val [MOD 2 * d] := by
            rw [Nat.ModEq, Nat.mul_add_mod]
    exact Eq.trans heq (Nat.mod_eq_of_lt j.isLt)
  right_inv a := by
    apply Fin.ext
    have hs : s % (2 * d) < 2 * d := Nat.mod_lt s (by omega)
    have hdiv : 2 * d * (s / (2 * d)) + s % (2 * d) = s := Nat.div_add_mod s (2 * d)
    have heq : s + (a.val + (2 * d - s % (2 * d))) % (2 * d) ≡ a.val [MOD 2 * d] := by
      have h1 : (a.val + (2 * d - s % (2 * d))) % (2 * d) ≡ a.val + (2 * d - s % (2 * d))
          [MOD 2 * d] := Nat.mod_modEq _ _
      have h2 : s + (a.val + (2 * d - s % (2 * d))) =
          (2 * d) * (s / (2 * d) + 1) + a.val := by rw [mul_add, mul_one]; omega
      calc s + (a.val + (2 * d - s % (2 * d))) % (2 * d)
          ≡ s + (a.val + (2 * d - s % (2 * d))) [MOD 2 * d] := h1.add_left s
        _ = (2 * d) * (s / (2 * d) + 1) + a.val := h2
        _ ≡ a.val [MOD 2 * d] := by
            rw [Nat.ModEq, Nat.mul_add_mod]
    exact Eq.trans heq (Nat.mod_eq_of_lt a.isLt)

/-- Underlying natural-number value of `modShiftEquiv`. -/
private theorem modShiftEquiv_val {d : ℕ} (hd : 0 < d) (s : ℕ) (j : Fin (2 * d)) :
    (modShiftEquiv hd s j).val = (s + j.val) % (2 * d) := rfl

/-- **ABKRT '21 Lemma 24 (`abkrt21_lem24_toeplitz_ST_factorization`):**
The explicit `2d × (n + 1)` real matrices `S = toeplitzFactorS d n` and `T = toeplitzFactorT d n`
satisfy `c(S) = √d`, `c(T) = √d`, `γ₂(Sᵀ T) ≤ d`, and `(Sᵀ T)_{st} = s - t` for every
`s, t ∈ {0, ..., n}` with `|s - t| ≤ d`. -/
theorem abkrt21_lem24_toeplitz_ST_factorization (d n : ℕ) :
    colMaxNorm (toeplitzFactorS d n) = Real.sqrt (d : ℝ) ∧
    colMaxNorm (toeplitzFactorT d n) = Real.sqrt (d : ℝ) ∧
    gamma2Norm (toeplitzBandMat d n) ≤ (d : ℝ) ∧
    ∀ s t : Fin (n + 1), |(s.val : ℤ) - (t.val : ℤ)| ≤ (d : ℤ) →
      toeplitzBandMat d n s t = (s.val : ℝ) - (t.val : ℝ) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hS0 : colMaxNorm (toeplitzFactorS 0 n) = 0 := by
      apply le_antisymm _ (colMaxNorm_nonneg _)
      refine colMaxNorm_le_of_forall le_rfl fun s => ?_
      simp [vecNorm, vecNormSq]
    have hT0 : colMaxNorm (toeplitzFactorT 0 n) = 0 := by
      apply le_antisymm _ (colMaxNorm_nonneg _)
      refine colMaxNorm_le_of_forall le_rfl fun s => ?_
      simp [vecNorm, vecNormSq]
    refine ⟨by simpa using hS0, by simpa using hT0, ?_, fun s t hst => ?_⟩
    · calc gamma2Norm (toeplitzBandMat 0 n)
          ≤ colMaxNorm (toeplitzFactorS 0 n) * colMaxNorm (toeplitzFactorT 0 n) :=
              gamma2Norm_le_of_factor _ _ rfl
        _ = ((0 : ℕ) : ℝ) := by rw [hS0, hT0, mul_zero, Nat.cast_zero]
    · have hst' := abs_le.mp hst
      have hval : s.val = t.val := by omega
      simp [toeplitzBandMat, Matrix.mul_apply, hval]
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    have hcolS : ∀ s : Fin (n + 1), vecNormSq (fun j => toeplitzFactorS d n j s) = (d : ℝ) := by
      intro s
      unfold vecNormSq
      have hterm : ∀ j : Fin (2 * d),
          toeplitzFactorS d n j s ^ 2 =
            if (modShiftEquiv hd s.val j).val < d then (1 : ℝ) else 0 := fun j => by
        rw [modShiftEquiv_val]
        dsimp only [toeplitzFactorS]
        split_ifs
        · rw [← pow_mul, mul_comm, pow_mul]; norm_num
        · norm_num
      simp_rw [hterm]
      rw [Equiv.sum_comp (modShiftEquiv hd s.val) (fun a : Fin (2 * d) => if a.val < d then (1 : ℝ) else 0)]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun a : Fin (2 * d) => a.val < d).card = d := by
        rw [Fin.card_filter_val_lt]
        exact min_eq_right (by omega)
      exact_mod_cast hcard
    have hcolT : ∀ s : Fin (n + 1), vecNormSq (fun j => toeplitzFactorT d n j s) = (d : ℝ) := by
      intro s
      unfold vecNormSq
      have hterm : ∀ j : Fin (2 * d),
          toeplitzFactorT d n j s ^ 2 =
            if d ≤ (modShiftEquiv hd s.val j).val then (1 : ℝ) else 0 := fun j => by
        rw [modShiftEquiv_val]
        dsimp only [toeplitzFactorT]
        split_ifs
        · rw [neg_sq, ← pow_mul, mul_comm, pow_mul]; norm_num
        · norm_num
      simp_rw [hterm]
      rw [Equiv.sum_comp (modShiftEquiv hd s.val) (fun a : Fin (2 * d) => if d ≤ a.val then (1 : ℝ) else 0)]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun a : Fin (2 * d) => d ≤ a.val).card = d := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * d)))) (fun a => a.val < d)
        rw [Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt,
          min_eq_right (by omega : d ≤ 2 * d)] at htot
        have hfilt : (Finset.univ.filter fun a : Fin (2 * d) => ¬ a.val < d) =
            (Finset.univ.filter fun a : Fin (2 * d) => d ≤ a.val) := by
          ext a; simp [not_lt]
        rw [hfilt] at htot
        omega
      exact_mod_cast hcard
    have hcS : colMaxNorm (toeplitzFactorS d n) = Real.sqrt (d : ℝ) := by
      apply le_antisymm
      · refine colMaxNorm_le_of_forall (Real.sqrt_nonneg _) fun s => ?_
        rw [vecNorm, hcolS s]
      · have h := vecNorm_col_le_colMaxNorm (toeplitzFactorS d n) ⟨0, Nat.zero_lt_succ n⟩
        rwa [vecNorm, hcolS] at h
    have hcT : colMaxNorm (toeplitzFactorT d n) = Real.sqrt (d : ℝ) := by
      apply le_antisymm
      · refine colMaxNorm_le_of_forall (Real.sqrt_nonneg _) fun s => ?_
        rw [vecNorm, hcolT s]
      · have h := vecNorm_col_le_colMaxNorm (toeplitzFactorT d n) ⟨0, Nat.zero_lt_succ n⟩
        rwa [vecNorm, hcolT] at h
    have hgamma : gamma2Norm (toeplitzBandMat d n) ≤ (d : ℝ) := by
      calc gamma2Norm (toeplitzBandMat d n)
          ≤ colMaxNorm (toeplitzFactorS d n) * colMaxNorm (toeplitzFactorT d n) :=
              gamma2Norm_le_of_factor _ _ rfl
        _ = Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) := by rw [hcS, hcT]
        _ = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
    refine ⟨hcS, hcT, hgamma, fun s t hst => ?_⟩
    rw [toeplitzBandMat, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    rcases lt_trichotomy s.val t.val with hlt | heq | hgt
    · -- Case `s < t` with `k = t - s ∈ [1, d]`: each nonzero term equals `-1`, count = `k`.
      let k : ℕ := t.val - s.val
      have hst' := abs_le.mp hst
      have hk_le : k ≤ d := by omega
      have hterm : ∀ j : Fin (2 * d),
          toeplitzFactorS d n j s * toeplitzFactorT d n j t =
            if d - k ≤ (modShiftEquiv hd s.val j).val ∧ (modShiftEquiv hd s.val j).val < d then
              (-1 : ℝ)
            else 0 := by
        intro j
        rw [modShiftEquiv_val]
        set a := (s.val + j.val) % (2 * d) with ha_def
        set b := (s.val + j.val) / (2 * d) with hb_def
        have hdiv_s : 2 * d * b + a = s.val + j.val := Nat.div_add_mod (s.val + j.val) (2 * d)
        dsimp only [toeplitzFactorS, toeplitzFactorT]
        rw [← ha_def, ← hb_def]
        by_cases ha : a < d
        · have ht_eq : t.val + j.val = 2 * d * b + (a + k) := by omega
          have hak_lt : a + k < 2 * d := by omega
          have hmod_t : (t.val + j.val) % (2 * d) = a + k := by
            rw [ht_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hak_lt]
          have hdiv_t : (t.val + j.val) / (2 * d) = b := by
            rw [ht_eq, Nat.mul_add_div (by omega : 0 < 2 * d), Nat.div_eq_of_lt hak_lt, add_zero]
          rw [hmod_t, hdiv_t]
          by_cases hdk : d - k ≤ a
          · have hda : d ≤ a + k := by omega
            simp only [ha, hda, hdk, and_self, ↓reduceIte]
            rw [mul_neg, ← pow_add, ← two_mul, pow_mul]
            norm_num
          · have hda : ¬ d ≤ a + k := by omega
            simp [ha, hda, hdk]
        · simp [ha]
      simp_rw [hterm]
      rw [Equiv.sum_comp (modShiftEquiv hd s.val)
        (fun a : Fin (2 * d) => if d - k ≤ a.val ∧ a.val < d then (-1 : ℝ) else 0)]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun a : Fin (2 * d) => d - k ≤ a.val ∧ a.val < d).card = k := by
        have hsplit : (Finset.univ.filter fun a : Fin (2 * d) => a.val < d) =
            (Finset.univ.filter fun a : Fin (2 * d) => a.val < d - k) ∪
            (Finset.univ.filter fun a : Fin (2 * d) => d - k ≤ a.val ∧ a.val < d) := by
          ext a; simp; omega
        have hdisj : Disjoint
            (Finset.univ.filter fun a : Fin (2 * d) => a.val < d - k)
            (Finset.univ.filter fun a : Fin (2 * d) => d - k ≤ a.val ∧ a.val < d) := by
          rw [Finset.disjoint_left]
          intro a h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hc := congrArg Finset.card hsplit
        rw [Finset.card_union_of_disjoint hdisj, Fin.card_filter_val_lt, Fin.card_filter_val_lt,
          min_eq_right (by omega : d ≤ 2 * d), min_eq_right (by omega : d - k ≤ 2 * d)] at hc
        omega
      rw [hcard]
      have hk_cast : (k : ℝ) = (t.val : ℝ) - (s.val : ℝ) := by
        have : s.val + k = t.val := by omega
        have h' : (s.val : ℝ) + (k : ℝ) = (t.val : ℝ) := by exact_mod_cast this
        linarith
      rw [hk_cast]; ring
    · -- Case `s = t`: disjoint remainder ranges `[0, d)` and `[d, 2d)` force every product to `0`.
      have hzero : ∀ j : Fin (2 * d), toeplitzFactorS d n j s * toeplitzFactorT d n j t = 0 := by
        intro j
        dsimp only [toeplitzFactorS, toeplitzFactorT]
        rw [heq]
        by_cases hlt' : (t.val + j.val) % (2 * d) < d
        · have hnd : ¬ d ≤ (t.val + j.val) % (2 * d) := by omega
          simp [hlt', hnd]
        · simp [hlt']
      rw [Finset.sum_eq_zero fun j _ => hzero j, heq, sub_self]
    · -- Case `t < s` with `k = s - t ∈ [1, d]`: each nonzero term equals `+1`, count = `k`.
      let k : ℕ := s.val - t.val
      have hst' := abs_le.mp hst
      have hk_le : k ≤ d := by omega
      have hterm : ∀ j : Fin (2 * d),
          toeplitzFactorS d n j s * toeplitzFactorT d n j t =
            if (modShiftEquiv hd s.val j).val < k then (1 : ℝ) else 0 := by
        intro j
        rw [modShiftEquiv_val]
        set a := (s.val + j.val) % (2 * d) with ha_def
        set b := (s.val + j.val) / (2 * d) with hb_def
        have hdiv_s : 2 * d * b + a = s.val + j.val := Nat.div_add_mod (s.val + j.val) (2 * d)
        dsimp only [toeplitzFactorS, toeplitzFactorT]
        rw [← ha_def, ← hb_def]
        by_cases ha : a < d
        · by_cases hak : a < k
          · have hb_ne : b ≠ 0 := by
              intro hb0
              rw [hb0, mul_zero, zero_add] at hdiv_s
              omega
            obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero hb_ne
            have h2db : 2 * d * b = 2 * d * (b - 1) + 2 * d := by
              rw [hb']; simp [Nat.mul_succ]
            have ht_eq : t.val + j.val = 2 * d * (b - 1) + (2 * d + a - k) := by omega
            have hrem_lt : 2 * d + a - k < 2 * d := by omega
            have hrem_ge : d ≤ 2 * d + a - k := by omega
            have hmod_t : (t.val + j.val) % (2 * d) = 2 * d + a - k := by
              rw [ht_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
            have hdiv_t : (t.val + j.val) / (2 * d) = b - 1 := by
              rw [ht_eq, Nat.mul_add_div (by omega : 0 < 2 * d), Nat.div_eq_of_lt hrem_lt, add_zero]
            rw [hmod_t, hdiv_t]
            simp only [ha, hrem_ge, hak, ↓reduceIte]
            have hodd : b + (b - 1) = 2 * (b - 1) + 1 := by rw [hb']; simp; ring
            rw [mul_neg, ← pow_add, hodd, pow_succ, pow_mul]
            norm_num
          · have ht_eq : t.val + j.val = 2 * d * b + (a - k) := by omega
            have hrem_lt2 : a - k < 2 * d := by omega
            have hmod_t : (t.val + j.val) % (2 * d) = a - k := by
              rw [ht_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt2]
            have hnd : ¬ d ≤ a - k := by omega
            rw [hmod_t]
            simp [ha, hnd, hak]
        · have hnak : ¬ a < k := by omega
          simp [ha, hnak]
      simp_rw [hterm]
      rw [Equiv.sum_comp (modShiftEquiv hd s.val)
        (fun a : Fin (2 * d) => if a.val < k then (1 : ℝ) else 0)]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun a : Fin (2 * d) => a.val < k).card = k := by
        rw [Fin.card_filter_val_lt]
        exact min_eq_right (by omega)
      rw [hcard]
      have : t.val + k = s.val := by omega
      have h' : (t.val : ℝ) + (k : ℝ) = (s.val : ℝ) := by exact_mod_cast this
      linarith

/-- **Core Optimal Bound from Signed Bounded Approximant:**
any degree-`d` signed bounded `ε`-approximating polynomial (`ε < 1/2`) yields
`λ(f) ≤ d / (1 - 2ε)`. -/
theorem spectralSens_le_of_signedBoundedApproxDegLe {n d : ℕ} {f : Assignment n → Bool} {ε : ℝ}
    (hε : ε < 1 / 2) (h : SignedBoundedApproxDegLe f ε d) :
    spectralSens f ≤ (d : ℝ) / (1 - 2 * ε) := by
  obtain ⟨q, hq_deg, hq_bnd⟩ := h
  have hq_abs : ∀ x : Assignment n, |q x| ≤ 1 := fun x => by
    rw [abs_le]
    cases hx : f x
    · obtain ⟨h0, h1⟩ := (hq_bnd x).1 hx; constructor <;> linarith
    · obtain ⟨h0, h1⟩ := (hq_bnd x).2 hx; constructor <;> linarith
  have h12_pos : 0 < 1 - 2 * ε := by linarith
  obtain ⟨-, hlem19⟩ := abkrt21_lem19_spectralSens_le_Bq hε hq_bnd
  obtain ⟨-, -, hgamma_M, hband_M⟩ := abkrt21_lem24_toeplitz_ST_factorization d n
  obtain ⟨hV_band, hgamma_V⟩ := abkrt21_lem23_duplication_gamma2 hband_M
  have hBq_le : matOpNorm (diffCommMat q) ≤ (d : ℝ) :=
    (abkrt21_lem22_Bq_le_gamma2 hq_deg hq_abs hV_band).trans (hgamma_V.trans hgamma_M)
  exact hlem19.trans (div_le_div_of_nonneg_right hBq_le h12_pos.le)

/-- **ABKRT '21 Theorem 18 (`abkrt21_thm18_optimal_lambda_le_approxDeg`):**
For every total Boolean function `f : Assignment n → Bool` and every `ε ∈ [0, 1/2)`,
`λ(f) ≤ deg̃_ε(f) / (1 - 2ε)` (optimal constant). -/
theorem abkrt21_thm18_optimal_lambda_le_approxDeg {n : ℕ} (f : Assignment n → Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    spectralSens f ≤ (boundedApproxDeg f ε : ℝ) / (1 - 2 * ε) := by
  have hs := (boundedApproxDegLe_iff_signed f ε (boundedApproxDeg f ε)).mp
    (boundedApproxDegLe_self f hε0)
  exact spectralSens_le_of_signedBoundedApproxDegLe hε1 hs

/-- **ABKRT '21 Theorem 18 at `ε = 1/3` (`abkrt21_thm18_one_third`):**
`λ(f) ≤ 3 · deg̃_{1/3}(f)` for every total Boolean function `f`. -/
theorem abkrt21_thm18_one_third {n : ℕ} (f : Assignment n → Bool) :
    spectralSens f ≤ 3 * (boundedApproxDeg f (1 / 3) : ℝ) := by
  have h := abkrt21_thm18_optimal_lambda_le_approxDeg f (ε := 1 / 3) (by norm_num) (by norm_num)
  have hden : (1 - 2 * (1 / 3 : ℝ)) = 1 / 3 := by norm_num
  rw [hden] at h
  linarith

/-- **`BunThaler` `±1`-Error Corollary of Theorem 18 (`abkrt21_thm18_bunThaler_one_third`):**
For `BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3)` (`|p - boolPM f| ≤ 1/3`), rescaling
by `3/4` achieves bounded error `1/4`, giving the sharp bound `λ(f) ≤ 2 · deg̃_{1/3}^{±1}(f)`
(and hence `λ(f) ≤ 3 · deg̃_{1/3}^{±1}(f)`). -/
theorem abkrt21_thm18_bunThaler_one_third {n : ℕ} (f : Assignment n → Bool) :
    spectralSens f ≤ 2 * (PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) : ℝ) ∧
    spectralSens f ≤ 3 * (PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) : ℝ) := by
  have hbt : PNP.BunThalerDualCompositionCore.ApproxDegLe ℝ f (1 / 3)
      (PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3)) :=
    Nat.sInf_mem (s := { d | PNP.BunThalerDualCompositionCore.ApproxDegLe ℝ f (1 / 3) d })
      ⟨n, PNP.BunThalerDualCompositionCore.approxDegLe_n f (by norm_num)⟩
  have hs := signedBoundedApproxDegLe_of_bunThaler (by norm_num : (0 : ℝ) ≤ 1 / 3) hbt
  have h1 := spectralSens_le_of_signedBoundedApproxDegLe (by norm_num) hs
  have h2 : spectralSens f ≤ 2 * (PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3) : ℝ) := by
    have hden : (1 - 2 * ((1 / 3 : ℝ) / (1 + 1 / 3))) = 1 / 2 := by norm_num
    rw [hden] at h1
    linarith
  exact ⟨h2, by linarith [Nat.cast_nonneg (α := ℝ) (PNP.BunThalerDualCompositionCore.approxDeg ℝ f (1 / 3))]⟩

/-- **`BBCMW` Unrestricted `{0, 1}`-Error Corollary of Theorem 18:**
For `BBCMWQuantumQueryPolyCore.approxDeg f` (`|p - bitVal f| ≤ 1/3`), rescaling `(6p - 3)/5`
achieves bounded error `2/5`, giving `λ(f) ≤ 5 · BBCMW.approxDeg f`. -/
theorem abkrt21_thm18_bbcmw_one_third {n : ℕ} (f : Assignment n → Bool) :
    spectralSens f ≤ 5 * (PNP.BBCMWQuantumQueryPolyCore.approxDeg f : ℝ) := by
  have hs := signedBoundedApproxDegLe_of_bbcmw (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (PNP.BBCMWQuantumQueryPolyCore.approxDegLe_approxDeg f)
  have h1 := spectralSens_le_of_signedBoundedApproxDegLe (by norm_num) hs
  have hden : (1 - 2 * (2 * (1 / 3 : ℝ) / (1 + 2 * (1 / 3)))) = 1 / 5 := by norm_num
  rw [hden] at h1
  linarith

/-- **ABKRT '21 Theorem 10 (`abkrt21_thm10_lambda_le_deg`):**
Setting `ε = 0` in Theorem 18 gives `λ(f) ≤ deg(f)` for every total Boolean function `f`. -/
theorem abkrt21_thm10_lambda_le_deg {n : ℕ} (f : Assignment n → Bool) :
    spectralSens f ≤ (exactDeg f : ℝ) := by
  have h := abkrt21_thm18_optimal_lambda_le_approxDeg f (ε := 0) le_rfl (by norm_num)
  rw [boundedApproxDeg_zero_eq_exactDeg] at h
  linarith

end Gamma2AndTheorem18

end PNP.HadamardSchurGamma2ApproxDegCore
