/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
import Mathlib.Tactic
import PNP.AlgebrizationBarrier
import PNP.AntiHadamardMatrixAndHastad94WeightLB
import PNP.BBvHFreeMatrixConcentrationCore
import PNP.FitzGeraldHornEntrywisePSDPowerTheorem
import PNP.GrandBarrierSynthesis
import PNP.KenneyLaubScaledPolarIterationCore
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.QDWHZolotarevPolarBoundsCore

/-!
# Gasca–Peña Neville Elimination Total Positivity & Wave 51 Synthesis (`[W51-A7]`, Module 4)

This module formalizes the classical Neville-elimination characterization of totally positive
matrices (`Gasca–Peña '92`, `doi:10.1016/0024-3795(92)90226-z`; `Gasca–Peña '94`,
`doi:10.1016/0024-3795(94)90183-x`), discharges the pre-2026 `TotallyPositiveInitialMinorsWanted`
initial-minor criterion (`#L55-L60`) while strictly excluding post-2025 Toeplitz corollaries and
deducting prior raw total-positivity/bidiagonal libraries, and synthesizes all four Wave 51 Tier-A7
modules with live `PNP` matrix-concentration, anti-Hadamard, and complexity-barrier bridges:

1. **Cauchy–Binet Formula & Totally Nonnegative Closure**: self-contained proof of the full
   Cauchy–Binet minor expansion `det((A * B)_{I, J}) = ∑_{K} det(A_{I, K}) det(B_{K, J})` over
   strictly increasing `K : Fin k → Fin n`, yielding `IsTotallyNonneg` closure under matrix
   multiplication and transposition.
2. **Lower-Triangular All-Ones & Neville Step Matrices**: exact interlacing determinant evaluation
   `det(T_{I, K}) ∈ {0, 1}` for `T_{r, c} = 1_{c ≤ r}`, proving total nonnegativity of every
   positive-scaled Neville elimination factor `L_step(p) = diag(p) · T · diag(p⁻¹)` and
   `U_step(q) = L_step(q)ᵀ` together with explicit bidiagonal inverses `B_L, B_U`.
3. **Gasca–Peña Initial-Minor Theorem (`Gasca–Peña '92/'94`, Theorem 4.1 / Corollary 4.3)**:
   proves `hasPositiveMinors_iff_initial_minors_pos` — a real `n × n` matrix `A` has all finite
   minors strictly positive (`HasPositiveMinors A`) if and only if all `n²` initial (contiguous
   border) minors with `i₀ = 0 ∨ j₀ = 0` are strictly positive — together with the Neville
   `L * D * U` totally nonnegative factorization with strictly positive diagonal pivots and
   minimal-test tightness witnessing that omitting a single initial minor breaks total positivity.
4. **Cross-Domain Bridges & Isolated Peano Capstone**:
   unites Modules 1–4 (`Kenney–Laub '91`, `Kovářík '70`, `Björck–Bowie '71`, `Higham '86/'08`,
   `Byers–Xu '08`, `Nakatsukasa–Bai–Gygi '10`, `Schur '11`, `Schoenberg '42`, `Horn '69`,
   `FitzGerald–Horn '77`, `Gasca–Peña '92/'94`) with live `PNP.BBvHFreeMatrixConcentrationCore`,
   `PNP.AntiHadamardMatrixAndHastad94WeightLB`, and all four live barrier theorems
   (`three_barriers_p_vs_np_synthesis`, `razborov_rudich_natural_proofs_barrier`,
   `vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
   `v0_vtc0_vnc1_unconditional_witnessing_contrast`), isolating
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final capstone.
-/

set_option autoImplicit false

namespace PNP.GascaPenaNevilleTotalPositivityTheorem

open scoped BigOperators Matrix
open PNP.KenneyLaubScaledPolarIterationCore
open PNP.QDWHZolotarevPolarBoundsCore
open PNP.FitzGeraldHornEntrywisePSDPowerTheorem

/-! ## Section 1: Total Positivity Predicate and Cauchy–Binet Formula -/

section CauchyBinet

/-- **Total Positivity (`HasPositiveMinors`):**
A real matrix `M` over linearly ordered row/column index sets has positive minors (is totally
positive) when every `k × k` submatrix selected by strictly increasing maps `r, c` has strictly
positive determinant. Matches `Matrix.HasPositiveMinors`. -/
def HasPositiveMinors {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (M : Matrix ι κ ℝ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → ι) (c : Fin k → κ),
    StrictMono r → StrictMono c → 0 < (M.submatrix r c).det

/-- **Initial-Minor Positivity (`InitialMinorsPos`):**
All contiguous border minors (`i₀ = 0` or `j₀ = 0`) of `A : Matrix (Fin n) (Fin n) ℝ` are
strictly positive. -/
def InitialMinorsPos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (k i₀ j₀ : ℕ) (hi : i₀ + k ≤ n) (hj : j₀ + k ≤ n), (i₀ = 0 ∨ j₀ = 0) →
    0 < (A.submatrix (fun r : Fin k => (⟨i₀ + r, by omega⟩ : Fin n))
      (fun c : Fin k => (⟨j₀ + c, by omega⟩ : Fin n))).det

/-- Every entry of a totally positive matrix is strictly positive (`1 × 1` minors). -/
theorem HasPositiveMinors.entry_pos {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {M : Matrix ι κ ℝ} (hM : HasPositiveMinors M) (i : ι) (j : κ) : 0 < M i j := by
  have h := hM 1 (fun _ => i) (fun _ => j) (fun a b hab => by omega) (fun a b hab => by omega)
  rwa [Matrix.det_unique] at h

/-- Every totally positive matrix is totally nonnegative. -/
theorem HasPositiveMinors.isTotallyNonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasPositiveMinors A) : A.IsTotallyNonneg :=
  fun k r c hr hc => (hA k r c hr hc).le

/-- The transpose of a totally nonnegative matrix is totally nonnegative. -/
theorem isTotallyNonneg_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) : Aᵀ.IsTotallyNonneg := by
  intro k r c hr hc
  have hsub : Aᵀ.submatrix r c = (A.submatrix c r)ᵀ := rfl
  rw [hsub, Matrix.det_transpose]
  exact hA hc hr

/-- Every injective function `f : Fin k → Fin n` factors uniquely as `K.1 ∘ τ` where
`K : {g : Fin k → Fin n // StrictMono g}` and `τ : Equiv.Perm (Fin k)`. -/
private lemma injective_factor_strictMono_perm {k n : ℕ} :
    let Φ : {g : Fin k → Fin n // StrictMono g} × Equiv.Perm (Fin k) → (Fin k → Fin n) :=
      fun p => p.1.1 ∘ p.2
    Function.Injective Φ ∧
    ∀ f : Fin k → Fin n, Function.Injective f → ∃ p, Φ p = f := by
  intro Φ
  constructor
  · rintro ⟨⟨g₁, hg₁⟩, τ₁⟩ ⟨⟨g₂, hg₂⟩, τ₂⟩ heq
    have hrange : Set.range g₁ = Set.range g₂ := by
      ext y
      simp only [Set.mem_range]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨τ₂ (τ₁.symm a), ?_⟩
        have h := congr_fun heq (τ₁.symm a)
        simpa [Φ] using h.symm
      · rintro ⟨a, rfl⟩
        refine ⟨τ₁ (τ₂.symm a), ?_⟩
        have h := congr_fun heq (τ₂.symm a)
        simpa [Φ] using h
    have hg : g₁ = g₂ := hg₁.eq_of_range_eq hg₂ hrange
    subst hg
    have hτ : τ₁ = τ₂ := Equiv.ext fun a => hg₁.injective (congr_fun heq a)
    subst hτ
    rfl
  · intro f hf
    let S : Finset (Fin n) := Finset.univ.image f
    have hcard : S.card = k := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    let e : Fin k ≃o S := S.orderIsoOfFin hcard
    let g : Fin k → Fin n := fun r => (e r).1
    have hg : StrictMono g := fun _ _ hab => e.strictMono hab
    let φ : Fin k → Fin k := fun r =>
      e.symm ⟨f r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have h1 : (⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩ : S) =
          ⟨f b, Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩ := e.symm.injective hab
      exact hf (congr_arg Subtype.val h1)
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)
    refine ⟨⟨⟨g, hg⟩, τ⟩, ?_⟩
    funext r
    dsimp only [Φ, g, τ, Equiv.ofBijective_apply, φ, Function.comp_apply]
    have h := e.apply_symm_apply ⟨f r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
    exact congr_arg Subtype.val h

/-- **Cauchy–Binet Determinant Formula:**
For any `A, B : Matrix (Fin n) (Fin n) ℝ` and index maps `I, J : Fin k → Fin n`,
`det((A * B)_{I, J}) = ∑_{K : StrictMono (Fin k → Fin n)} det(A_{I, K}) * det(B_{K, J})`. -/
theorem cauchy_binet_submatrix {n k : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (I J : Fin k → Fin n) :
    ((A * B).submatrix I J).det =
      ∑ K : {g : Fin k → Fin n // StrictMono g},
        (A.submatrix I K.1).det * (B.submatrix K.1 J).det := by
  classical
  -- Step 1: expand `det((A * B)_{I, J})` over all functions `f : Fin k → Fin n`.
  have hstep1 : ((A * B).submatrix I J).det =
      ∑ f : Fin k → Fin n, (A.submatrix I f).det * ∏ r : Fin k, B (f r) (J r) := by
    rw [Matrix.det_apply]
    have hexp : ∀ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ∏ r : Fin k, ((A * B).submatrix I J) (σ r) r =
        ∑ f : Fin k → Fin n,
          (Equiv.Perm.sign σ • ∏ r : Fin k, A (I (σ r)) (f r)) *
            ∏ r : Fin k, B (f r) (J r) := by
      intro σ
      have hprod : ∏ r : Fin k, ((A * B).submatrix I J) (σ r) r =
          ∑ f : Fin k → Fin n, ∏ r : Fin k, (A (I (σ r)) (f r) * B (f r) (J r)) := by
        simp only [Matrix.submatrix_apply, Matrix.mul_apply]
        simpa using (Fintype.prod_sum (fun r m => A (I (σ r)) m * B m (J r)))
      rw [hprod, Finset.smul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, smul_mul_assoc]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_mul, Matrix.det_apply]
    rfl
  rw [hstep1]
  -- Step 2: drop non-injective `f` (whose column submatrix has a repeated column, so `det = 0`).
  let Φ : {g : Fin k → Fin n // StrictMono g} × Equiv.Perm (Fin k) → (Fin k → Fin n) :=
    fun p => p.1.1 ∘ p.2
  have ⟨hΦ_inj, hΦ_surj⟩ := injective_factor_strictMono_perm (k := k) (n := n)
  have hrestrict : ∑ f : Fin k → Fin n, (A.submatrix I f).det * ∏ r : Fin k, B (f r) (J r) =
      ∑ f ∈ Finset.univ.image Φ, (A.submatrix I f).det * ∏ r : Fin k, B (f r) (J r) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf_not => ?_
    have hnot_inj : ¬ Function.Injective f := by
      intro hinj
      obtain ⟨p, hp⟩ := hΦ_surj f hinj
      exact hf_not (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨r₁, r₂, hfeq, hrne⟩ := hnot_inj
    have hdet0 : (A.submatrix I f).det = 0 :=
      Matrix.det_zero_of_column_eq hrne (fun i => by simp [Matrix.submatrix_apply, hfeq])
    rw [hdet0, zero_mul]
  rw [hrestrict, Finset.sum_image (fun p₁ _ p₂ _ h => hΦ_inj h), Fintype.sum_prod_type]
  -- Step 3: for each `K`, sum over `τ : Equiv.Perm (Fin k)` to recover `det(B_{K, J})`.
  refine Finset.sum_congr rfl fun K _ => ?_
  have hperm : ∀ τ : Equiv.Perm (Fin k),
      (A.submatrix I (K.1 ∘ τ)).det = Equiv.Perm.sign τ • (A.submatrix I K.1).det := by
    intro τ
    have hsub : A.submatrix I (K.1 ∘ τ) = (A.submatrix I K.1).submatrix id τ := rfl
    rw [hsub, Matrix.det_permute', Units.smul_def, zsmul_eq_mul]
  have hinner : ∑ τ : Equiv.Perm (Fin k),
      (A.submatrix I (Φ (K, τ))).det * ∏ r : Fin k, B (Φ (K, τ) r) (J r) =
      (A.submatrix I K.1).det *
        ∑ τ : Equiv.Perm (Fin k), Equiv.Perm.sign τ • ∏ r : Fin k, B (K.1 (τ r)) (J r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp only [Φ, Function.comp_apply]
    rw [hperm τ, smul_mul_assoc, mul_smul_comm]
  rw [hinner]
  congr 1
  rw [Matrix.det_apply]
  rfl

/-- **Closure of Total Nonnegativity Under Matrix Multiplication (`Cauchy–Binet`):**
The product of two totally nonnegative matrices is totally nonnegative. -/
theorem isTotallyNonneg_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) (hB : B.IsTotallyNonneg) : (A * B).IsTotallyNonneg := by
  intro k I J hI hJ
  rw [cauchy_binet_submatrix]
  exact Finset.sum_nonneg fun K _ => mul_nonneg (hA hI K.2) (hB K.2 hJ)

end CauchyBinet

/-! ## Section 2: Lower-Triangular All-Ones Matrix and Neville Step Factors -/

section NevilleStepFactors

/-- The lower-triangular all-ones matrix `T_{r, c} = 1` if `c ≤ r` else `0`. -/
def lowerOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun r c => if c ≤ r then 1 else 0

/-- Interlacing predicate for strictly increasing `I, K : Fin k → Fin n`:
`K_0 ≤ I_0 < K_1 ≤ I_1 < ... < K_{k-1} ≤ I_{k-1}`. -/
def Interlaces {k n : ℕ} (I K : Fin k → Fin n) : Prop :=
  (∀ r : Fin k, K r ≤ I r) ∧
  (∀ (r : Fin k) (hr : r.val + 1 < k), I r < K ⟨r.val + 1, hr⟩)

/-- **Exact Interlacing Minor Evaluation of `lowerOnes n`:**
For all strictly increasing `I, K : Fin k → Fin n`:
- If `Interlaces I K`, then `det((lowerOnes n)_{I, K}) = 1`;
- If `¬ Interlaces I K`, then `det((lowerOnes n)_{I, K}) = 0`. -/
theorem lowerOnes_submatrix_det {n k : ℕ} (I K : Fin k → Fin n)
    (hI : StrictMono I) (hK : StrictMono K) :
    (Interlaces I K → ((lowerOnes n).submatrix I K).det = 1) ∧
    (¬ Interlaces I K → ((lowerOnes n).submatrix I K).det = 0) := by
  induction k with
  | zero =>
    refine ⟨fun _ => by simp, fun hnot => ?_⟩
    exfalso
    exact hnot ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
  | succ m ih =>
    by_cases h0 : I 0 < K 0
    · have hnot : ¬ Interlaces I K := fun h => not_le_of_gt h0 (h.1 0)
      refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
      apply Matrix.det_eq_zero_of_row_eq_zero 0
      intro j
      have hlt : I 0 < K j := lt_of_lt_of_le h0 (hK.monotone (Fin.zero_le j))
      simp [lowerOnes, Matrix.submatrix_apply, not_le.mpr hlt]
    · push Not at h0
      cases m with
      | zero =>
        have hinter : Interlaces I K :=
          ⟨fun r => by fin_cases r; exact h0, fun r hr => by have := r.isLt; omega⟩
        refine ⟨fun _ => ?_, fun h => absurd hinter h⟩
        rw [Matrix.det_succ_row_zero]
        simp [lowerOnes, Matrix.submatrix_apply, h0]
      | succ m' =>
        by_cases h1 : K 1 ≤ I 0
        · have hnot : ¬ Interlaces I K := fun h => by
            have hlt := h.2 0 (by simp)
            have heq : (⟨(0 : Fin (m' + 2)).val + 1, by simp⟩ : Fin (m' + 2)) = 1 := by
              ext; simp [Nat.mod_eq_of_lt (show 1 < m' + 2 by omega)]
            rw [heq] at hlt
            exact not_le_of_gt hlt h1
          refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
          have h01 : (0 : Fin (m' + 2)) ≠ 1 := by
            intro h
            have hval := congr_arg Fin.val h
            simp [Nat.mod_eq_of_lt (show 1 < m' + 2 by omega)] at hval
          apply Matrix.det_zero_of_column_eq (i := (0 : Fin (m' + 2))) (j := (1 : Fin (m' + 2))) h01
          intro r
          have hr0 : K 0 ≤ I r := le_trans h0 (hI.monotone (Fin.zero_le r))
          have hr1 : K 1 ≤ I r := le_trans h1 (hI.monotone (Fin.zero_le r))
          simp [lowerOnes, Matrix.submatrix_apply, hr0, hr1]
        · push Not at h1
          have hexpand : ((lowerOnes n).submatrix I K).det =
              ((lowerOnes n).submatrix (I ∘ Fin.succ) (K ∘ Fin.succ)).det := by
            rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
            have hrow0_0 : ((lowerOnes n).submatrix I K) 0 0 = 1 := by
              simp [lowerOnes, Matrix.submatrix_apply, h0]
            have hrow0_succ : ∀ j : Fin (m' + 1),
                ((lowerOnes n).submatrix I K) 0 j.succ = 0 := by
              intro j
              have hlt : I 0 < K j.succ :=
                lt_of_lt_of_le h1 (hK.monotone (show (1 : Fin (m' + 2)) ≤ j.succ from
                  Fin.succ_le_succ_iff.mpr (Fin.zero_le j)))
              simp [lowerOnes, Matrix.submatrix_apply, not_le.mpr hlt]
            have hrest : ∑ j : Fin (m' + 1),
                (-1 : ℝ) ^ (j.succ : ℕ) * ((lowerOnes n).submatrix I K) 0 j.succ *
                  (((lowerOnes n).submatrix I K).submatrix Fin.succ j.succ.succAbove).det = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [hrow0_succ j]; ring
            rw [hrest, add_zero, hrow0_0]
            simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
            rfl
          have hiff : Interlaces (I ∘ Fin.succ) (K ∘ Fin.succ) ↔ Interlaces I K := by
            constructor
            · rintro ⟨ha, hb⟩
              refine ⟨fun r => Fin.cases h0 ha r, fun r => ?_⟩
              refine Fin.cases ?_ (fun r' => ?_) r
              · intro _
                have heq : (⟨(0 : Fin (m' + 2)).val + 1, by simp⟩ : Fin (m' + 2)) = 1 := by
                  ext; simp [Nat.mod_eq_of_lt (show 1 < m' + 2 by omega)]
                convert h1
              · intro hr
                exact hb r' (by simp only [Fin.val_succ] at hr; omega)
            · rintro ⟨ha, hb⟩
              exact ⟨fun r => ha r.succ, fun r hr =>
                hb r.succ (by simp only [Fin.val_succ]; omega)⟩
          have hrec := ih (I ∘ Fin.succ) (K ∘ Fin.succ)
            (hI.comp Fin.strictMono_succ) (hK.comp Fin.strictMono_succ)
          rw [hexpand]
          exact ⟨fun h => hrec.1 (hiff.mpr h), fun h => hrec.2 (fun h' => h (hiff.mp h'))⟩

/-- `lowerOnes n` is totally nonnegative. -/
theorem lowerOnes_isTotallyNonneg (n : ℕ) : (lowerOnes n).IsTotallyNonneg := by
  intro k I K hI hK
  have h := lowerOnes_submatrix_det I K hI hK
  by_cases hinter : Interlaces I K
  · rw [h.1 hinter]; norm_num
  · rw [h.2 hinter]

/-- Positive-scaled lower Neville step matrix `L_step(p) = diag(p) * lowerOnes n * diag(p⁻¹)`. -/
noncomputable def lowerNevilleStep {n : ℕ} (p : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal p * lowerOnes n * Matrix.diagonal (fun i => (p i)⁻¹)

/-- Explicit bidiagonal inverse `B_L(p)` of `lowerNevilleStep p`:
`1` on the diagonal, `-p(r) / p(r - 1)` on the first subdiagonal, and `0` elsewhere. -/
noncomputable def lowerNevilleInv {n : ℕ} (p : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun r c =>
    if r = c then 1
    else if c.val + 1 = r.val then -(p r / p c)
    else 0

/-- Exact entry formula `(lowerNevilleStep p) r c = if c ≤ r then p r / p c else 0`. -/
theorem lowerNevilleStep_apply {n : ℕ} (p : Fin n → ℝ) (r c : Fin n) :
    lowerNevilleStep p r c = if c ≤ r then p r / p c else 0 := by
  unfold lowerNevilleStep
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold lowerOnes
  by_cases hcr : c ≤ r
  · simp [hcr, div_eq_mul_inv]
  · simp [hcr]

/-- Row-`0` application of `lowerNevilleInv p`: `(lowerNevilleInv p * A) 0 c = A 0 c`. -/
theorem lowerNevilleInv_mul_apply_zero {n : ℕ} (p : Fin (n + 1) → ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : Fin (n + 1)) :
    (lowerNevilleInv p * A) 0 c = A 0 c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [lowerNevilleInv]
  · intro k _ hk
    have hne : (0 : Fin (n + 1)) ≠ k := Ne.symm hk
    simp [lowerNevilleInv, hne]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- Row-`i.succ` application of `lowerNevilleInv p`:
`(lowerNevilleInv p * A) i.succ c = A i.succ c - (p i.succ / p i.castSucc) * A i.castSucc c`. -/
theorem lowerNevilleInv_mul_apply_succ {n : ℕ} (p : Fin (n + 1) → ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin n) (c : Fin (n + 1)) :
    (lowerNevilleInv p * A) i.succ c =
      A i.succ c - (p i.succ / p i.castSucc) * A i.castSucc c := by
  rw [Matrix.mul_apply]
  have hne_pair : i.castSucc ≠ i.succ := fun h => by
    have := congr_arg Fin.val h; simp at this
  have hsum : ∑ k : Fin (n + 1), lowerNevilleInv p i.succ k * A k c =
      lowerNevilleInv p i.succ i.succ * A i.succ c +
      lowerNevilleInv p i.succ i.castSucc * A i.castSucc c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ)]
    congr 1
    have hmem : i.castSucc ∈ Finset.univ.erase i.succ :=
      Finset.mem_erase.mpr ⟨hne_pair, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hzero : ∑ k ∈ (Finset.univ.erase i.succ).erase i.castSucc,
        lowerNevilleInv p i.succ k * A k c = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have h1 : k ≠ i.castSucc := (Finset.mem_erase.mp hk).1
        have h2 : k ≠ i.succ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have h3 : i.succ ≠ k := Ne.symm h2
        have hno : k.val ≠ i.val := fun heq => h1 (Fin.ext (by simpa using heq))
        simp [lowerNevilleInv, h3, hno]
    rw [hzero, add_zero]
  rw [hsum]
  have hdiag : lowerNevilleInv p i.succ i.succ = 1 := by simp [lowerNevilleInv]
  have hsub : lowerNevilleInv p i.succ i.castSucc = -(p i.succ / p i.castSucc) := by
    have hne : i.succ ≠ i.castSucc := Ne.symm hne_pair
    simp [lowerNevilleInv, hne]
  rw [hdiag, hsub]
  ring

/-- Column-`0` application of `(lowerNevilleInv q)ᵀ`: `(A * (lowerNevilleInv q)ᵀ) r 0 = A r 0`. -/
theorem mul_lowerNevilleInv_transpose_apply_zero {n : ℕ} (q : Fin (n + 1) → ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin (n + 1)) :
    (A * (lowerNevilleInv q)ᵀ) r 0 = A r 0 := by
  have htr : (A * (lowerNevilleInv q)ᵀ) r 0 = (lowerNevilleInv q * Aᵀ) 0 r := by
    have h := congr_fun (congr_fun (Matrix.transpose_mul (lowerNevilleInv q) Aᵀ) r) 0
    simpa [Matrix.transpose_transpose] using h.symm
  rw [htr, lowerNevilleInv_mul_apply_zero]
  rfl

/-- Column-`j.succ` application of `(lowerNevilleInv q)ᵀ`:
`(A * (lowerNevilleInv q)ᵀ) r j.succ = A r j.succ - (q j.succ / q j.castSucc) * A r j.castSucc`. -/
theorem mul_lowerNevilleInv_transpose_apply_succ {n : ℕ} (q : Fin (n + 1) → ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin (n + 1)) (j : Fin n) :
    (A * (lowerNevilleInv q)ᵀ) r j.succ =
      A r j.succ - (q j.succ / q j.castSucc) * A r j.castSucc := by
  have htr : (A * (lowerNevilleInv q)ᵀ) r j.succ = (lowerNevilleInv q * Aᵀ) j.succ r := by
    have h := congr_fun (congr_fun (Matrix.transpose_mul (lowerNevilleInv q) Aᵀ) r) j.succ
    simpa [Matrix.transpose_transpose] using h.symm
  rw [htr, lowerNevilleInv_mul_apply_succ]
  rfl

/-- `lowerNevilleInv p * lowerNevilleStep p = 1` and `lowerNevilleStep p * lowerNevilleInv p = 1`
for any strictly positive vector `p : Fin (n + 1) → ℝ`. -/
theorem lowerNevilleInv_mul_step {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : ∀ i, 0 < p i) :
    lowerNevilleInv p * lowerNevilleStep p = 1 ∧
    lowerNevilleStep p * lowerNevilleInv p = 1 := by
  have hleft : lowerNevilleInv p * lowerNevilleStep p = 1 := by
    ext r c
    refine Fin.cases ?_ (fun i => ?_) r
    · rw [lowerNevilleInv_mul_apply_zero, lowerNevilleStep_apply]
      refine Fin.cases ?_ (fun j => ?_) c
      · simp [(hp 0).ne']
      · have hnot : ¬ j.succ ≤ (0 : Fin (n + 1)) := not_le.mpr (Fin.succ_pos j)
        simp [hnot, (Fin.succ_ne_zero j).symm]
    · rw [lowerNevilleInv_mul_apply_succ, lowerNevilleStep_apply, lowerNevilleStep_apply]
      by_cases hrc : i.succ = c
      · subst hrc
        have hnot : ¬ i.succ ≤ i.castSucc := not_le.mpr (Fin.castSucc_lt_succ (i := i))
        simp [hnot, (hp i.succ).ne']
      · simp only [Matrix.one_apply, hrc, ↓reduceIte]
        by_cases hcr : c ≤ i.succ
        · have hcp : c ≤ i.castSucc := by
            have h1 : c.val ≤ i.succ.val := hcr
            have h2 : c.val ≠ i.succ.val := fun h => hrc (Fin.ext h.symm)
            change c.val ≤ i.castSucc.val
            simp only [Fin.val_succ] at h1 h2; simp only [Fin.val_castSucc]; omega
          simp only [hcr, hcp, ↓reduceIte]
          field_simp [(hp i.castSucc).ne', (hp c).ne']
          ring
        · have hnotp : ¬ c ≤ i.castSucc := fun h =>
            hcr (le_trans h (le_of_lt (Fin.castSucc_lt_succ (i := i))))
          simp [hcr, hnotp]
  exact ⟨hleft, mul_eq_one_comm.mp hleft⟩

/-- **Exact Minor Formula for `lowerNevilleStep p`:**
For strictly positive `p` and strictly increasing `I, K : Fin k → Fin n`:
1. `lowerNevilleStep p` is totally nonnegative (`IsTotallyNonneg`);
2. `det((lowerNevilleStep p)_{I, I}) = 1`;
3. For `k = m + 1`, `n = d + 1`, and `K = Fin.cases 0 (I ∘ Fin.succ)`,
   `StrictMono K` and `det((lowerNevilleStep p)_{I, K}) = p (I 0) / p 0`. -/
theorem lowerNevilleStep_minors {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i : Fin n, 0 < p i) :
    (lowerNevilleStep p).IsTotallyNonneg ∧
    (∀ {k : ℕ} (I : Fin k → Fin n), StrictMono I →
      ((lowerNevilleStep p).submatrix I I).det = 1) ∧
    (∀ {m d : ℕ} (heq : n = d + 1) (I : Fin (m + 1) → Fin (d + 1)), StrictMono I →
      let p' : Fin (d + 1) → ℝ := fun i => p (i.cast heq.symm)
      let K : Fin (m + 1) → Fin (d + 1) := Fin.cases 0 (fun r => I r.succ)
      StrictMono K ∧ ((lowerNevilleStep p').submatrix I K).det = p' (I 0) / p' 0) := by
  have hdet_formula : ∀ {N k : ℕ} (q : Fin N → ℝ) (I K : Fin k → Fin N),
      ((lowerNevilleStep q).submatrix I K).det =
        (∏ r : Fin k, q (I r)) * ((lowerOnes N).submatrix I K).det *
          (∏ r : Fin k, (q (K r))⁻¹) := by
    intro N k q I K
    have hsub : (lowerNevilleStep q).submatrix I K =
        Matrix.diagonal (q ∘ I) * (lowerOnes N).submatrix I K *
          Matrix.diagonal (fun r => (q (K r))⁻¹) := by
      ext r c
      simp only [Matrix.submatrix_apply, lowerNevilleStep_apply, Matrix.mul_diagonal,
        Matrix.diagonal_mul, lowerOnes, Function.comp_apply]
      split_ifs <;> ring
    rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    rfl
  have htn : (lowerNevilleStep p).IsTotallyNonneg := by
    intro k I K hI hK
    rw [hdet_formula p I K]
    have h1 : 0 ≤ ∏ r : Fin k, p (I r) := Finset.prod_nonneg fun r _ => (hp (I r)).le
    have h2 : 0 ≤ ((lowerOnes n).submatrix I K).det := lowerOnes_isTotallyNonneg n hI hK
    have h3 : 0 ≤ ∏ r : Fin k, (p (K r))⁻¹ := Finset.prod_nonneg fun r _ => inv_nonneg.mpr (hp _).le
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hdiag1 : ∀ {k : ℕ} (I : Fin k → Fin n), StrictMono I →
      ((lowerNevilleStep p).submatrix I I).det = 1 := by
    intro k I hI
    have hinter : Interlaces I I :=
      ⟨fun _ => le_rfl, fun r hr => hI (by show r.val < r.val + 1; omega)⟩
    rw [hdet_formula p I I, (lowerOnes_submatrix_det I I hI hI).1 hinter, mul_one,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun r _ => mul_inv_cancel₀ (hp (I r)).ne'
  refine ⟨htn, hdiag1, fun {m d} heq I hI => ?_⟩
  intro p' K
  have hp' : ∀ i : Fin (d + 1), 0 < p' i := fun i => hp (i.cast heq.symm)
  have hK_mono : StrictMono K := by
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
    · exact absurd hab (lt_irrefl _)
    · dsimp only [K]; simp only [Fin.cases_zero, Fin.cases_succ]
      exact lt_of_le_of_lt (Fin.zero_le (I 0)) (hI (Fin.succ_pos b'))
    · exact absurd hab (not_lt_of_ge (Fin.zero_le _))
    · dsimp only [K]; simp only [Fin.cases_succ]
      exact hI (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mp hab))
  have hinter : Interlaces I K := by
    constructor
    · intro r
      refine Fin.cases ?_ (fun r' => ?_) r
      · dsimp only [K]; simp only [Fin.cases_zero]; exact Fin.zero_le (I 0)
      · dsimp only [K]; simp only [Fin.cases_succ]; exact le_rfl
    · intro r hr
      have hsucc : (⟨r.val + 1, hr⟩ : Fin (m + 1)) = (⟨r.val, by omega⟩ : Fin m).succ := by
        ext; rfl
      rw [hsucc]
      dsimp only [K]; simp only [Fin.cases_succ]
      exact hI (by show r.val < r.val + 1; omega)
  refine ⟨hK_mono, ?_⟩
  rw [hdet_formula p' I K, (lowerOnes_submatrix_det I K hI hK_mono).1 hinter, mul_one,
    ← Finset.prod_mul_distrib, Fin.prod_univ_succ]
  have hrest : ∏ r : Fin m, p' (I r.succ) * (p' (K r.succ))⁻¹ = 1 :=
    Finset.prod_eq_one fun r _ => by
      dsimp only [K]; simp only [Fin.cases_succ]
      exact mul_inv_cancel₀ (hp' (I r.succ)).ne'
  rw [hrest, mul_one]
  dsimp only [K]; simp only [Fin.cases_zero, div_eq_mul_inv]

/-- Bidiagonal matrix `lowerNevilleInv p` is lower triangular with `1`s on the diagonal, so its
determinant is `1`. -/
theorem lowerNevilleInv_det {n : ℕ} (p : Fin n → ℝ) : (lowerNevilleInv p).det = 1 := by
  have htri : (lowerNevilleInv p).IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := hij
    have hne : i ≠ j := ne_of_lt hlt
    have hno : ¬ j.val + 1 = i.val := by
      have : i.val < j.val := hlt; omega
    simp [lowerNevilleInv, hne, hno]
  rw [Matrix.det_of_isLowerTriangular (lowerNevilleInv p) htri]
  exact Finset.prod_eq_one fun i _ => by simp [lowerNevilleInv]

end NevilleStepFactors

/-! ## Section 3: Gasca–Peña (1992/1994) Initial-Minor Characterization Theorem -/

section GascaPenaTheorem

/-- Block-diagonal embedding `blockDiag0 d B` placing `d` at `(0, 0)` and `B` in `[1..n, 1..n]`. -/
def blockDiag0 {n : ℕ} (d : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Fin.cases (Fin.cases d (fun _ => 0)) (fun i => Fin.cases 0 (fun j => B i j))

/-- Helper: predecessor of a nonzero `Fin (n + 1)`. -/
private def finPredOfNeZero {n : ℕ} (x : Fin (n + 1)) (hx : x ≠ 0) : Fin n :=
  ⟨x.val - 1, by
    have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx (Fin.ext h)
    have hlt := x.isLt
    omega⟩

private lemma finPredOfNeZero_succ {n : ℕ} (x : Fin (n + 1)) (hx : x ≠ 0) :
    (finPredOfNeZero x hx).succ = x := by
  have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx (Fin.ext h)
  ext; simp [finPredOfNeZero]; omega

/-- Minors of `blockDiag0 d B` when `B` is totally nonnegative and `0 ≤ d`. -/
theorem blockDiag0_isTotallyNonneg {n : ℕ} {d : ℝ} (hd : 0 ≤ d) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsTotallyNonneg) : (blockDiag0 d B).IsTotallyNonneg := by
  intro k I J hI hJ
  cases k with
  | zero => simp
  | succ m =>
    by_cases hI0 : I 0 = 0
    · by_cases hJ0 : J 0 = 0
      · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have h00 : ((blockDiag0 d B).submatrix I J) 0 0 = d := by
          simp [Matrix.submatrix_apply, hI0, hJ0, blockDiag0]
        have h0s : ∀ j : Fin m, ((blockDiag0 d B).submatrix I J) 0 j.succ = 0 := by
          intro j
          have hjne : J j.succ ≠ 0 := by
            intro h; exact absurd (hJ (Fin.succ_pos j)) (by rw [hJ0, h]; exact lt_irrefl _)
          rw [Matrix.submatrix_apply, hI0, ← finPredOfNeZero_succ (J j.succ) hjne]
          simp [blockDiag0]
        have hrest : ∑ j : Fin m,
            (-1 : ℝ) ^ (j.succ : ℕ) * ((blockDiag0 d B).submatrix I J) 0 j.succ *
              (((blockDiag0 d B).submatrix I J).submatrix Fin.succ j.succ.succAbove).det = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [h0s j]; ring
        rw [hrest, add_zero, h00]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
        have hIne : ∀ r : Fin m, I r.succ ≠ 0 := fun r h =>
          absurd (hI (Fin.succ_pos r)) (by rw [hI0, h]; exact lt_irrefl _)
        have hJne : ∀ c : Fin m, J c.succ ≠ 0 := fun c h =>
          absurd (hJ (Fin.succ_pos c)) (by rw [hJ0, h]; exact lt_irrefl _)
        let I' : Fin m → Fin n := fun r => finPredOfNeZero (I r.succ) (hIne r)
        let J' : Fin m → Fin n := fun c => finPredOfNeZero (J c.succ) (hJne c)
        have hI'_mono : StrictMono I' := fun a b hab =>
          Fin.succ_lt_succ_iff.mp (by
            rw [finPredOfNeZero_succ, finPredOfNeZero_succ]
            exact hI (Fin.succ_lt_succ_iff.mpr hab))
        have hJ'_mono : StrictMono J' := fun a b hab =>
          Fin.succ_lt_succ_iff.mp (by
            rw [finPredOfNeZero_succ, finPredOfNeZero_succ]
            exact hJ (Fin.succ_lt_succ_iff.mpr hab))
        have hsub : ((blockDiag0 d B).submatrix I J).submatrix Fin.succ Fin.succ =
            B.submatrix I' J' := by
          ext r c
          simp only [Matrix.submatrix_apply]
          rw [← finPredOfNeZero_succ (I r.succ) (hIne r),
              ← finPredOfNeZero_succ (J c.succ) (hJne c)]
          simp [blockDiag0, I', J']
        rw [hsub]
        exact mul_nonneg hd (hB hI'_mono hJ'_mono)
      · have hzero : ((blockDiag0 d B).submatrix I J).det = 0 := by
          apply Matrix.det_eq_zero_of_row_eq_zero 0
          intro c
          have hcne : J c ≠ 0 := by
            intro h
            have hle : J 0 ≤ J c := hJ.monotone (Fin.zero_le c)
            rw [h] at hle
            exact hJ0 (le_antisymm hle (Fin.zero_le _))
          rw [Matrix.submatrix_apply, hI0, ← finPredOfNeZero_succ (J c) hcne]
          simp [blockDiag0]
        rw [hzero]
    · by_cases hJ0 : J 0 = 0
      · have hzero : ((blockDiag0 d B).submatrix I J).det = 0 := by
          apply Matrix.det_eq_zero_of_column_eq_zero 0
          intro r
          have hrne : I r ≠ 0 := by
            intro h
            have hle : I 0 ≤ I r := hI.monotone (Fin.zero_le r)
            rw [h] at hle
            exact hI0 (le_antisymm hle (Fin.zero_le _))
          rw [Matrix.submatrix_apply, hJ0, ← finPredOfNeZero_succ (I r) hrne]
          simp [blockDiag0]
        rw [hzero]
      · have hIne : ∀ r : Fin (m + 1), I r ≠ 0 := fun r h => by
          have hle : I 0 ≤ I r := hI.monotone (Fin.zero_le r)
          rw [h] at hle
          exact hI0 (le_antisymm hle (Fin.zero_le _))
        have hJne : ∀ c : Fin (m + 1), J c ≠ 0 := fun c h => by
          have hle : J 0 ≤ J c := hJ.monotone (Fin.zero_le c)
          rw [h] at hle
          exact hJ0 (le_antisymm hle (Fin.zero_le _))
        let I' : Fin (m + 1) → Fin n := fun r => finPredOfNeZero (I r) (hIne r)
        let J' : Fin (m + 1) → Fin n := fun c => finPredOfNeZero (J c) (hJne c)
        have hI'_mono : StrictMono I' := fun a b hab =>
          Fin.succ_lt_succ_iff.mp (by rw [finPredOfNeZero_succ, finPredOfNeZero_succ]; exact hI hab)
        have hJ'_mono : StrictMono J' := fun a b hab =>
          Fin.succ_lt_succ_iff.mp (by rw [finPredOfNeZero_succ, finPredOfNeZero_succ]; exact hJ hab)
        have hsub : (blockDiag0 d B).submatrix I J = B.submatrix I' J' := by
          ext r c
          simp only [Matrix.submatrix_apply]
          rw [← finPredOfNeZero_succ (I r) (hIne r), ← finPredOfNeZero_succ (J c) (hJne c)]
          simp [blockDiag0, I', J']
        rw [hsub]
        exact hB hI'_mono hJ'_mono

/-- Strict positivity of `blockDiag0 d B` minors when `I 0 = 0 ↔ J 0 = 0`, `0 < d`, and `B` is TP. -/
theorem blockDiag0_minor_pos {n m : ℕ} {d : ℝ} (hd : 0 < d) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : HasPositiveMinors B) (I J : Fin (m + 1) → Fin (n + 1))
    (hI : StrictMono I) (hJ : StrictMono J) (hiff : I 0 = 0 ↔ J 0 = 0) :
    0 < ((blockDiag0 d B).submatrix I J).det := by
  by_cases hI0 : I 0 = 0
  · have hJ0 : J 0 = 0 := hiff.mp hI0
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h00 : ((blockDiag0 d B).submatrix I J) 0 0 = d := by
      simp [Matrix.submatrix_apply, hI0, hJ0, blockDiag0]
    have h0s : ∀ j : Fin m, ((blockDiag0 d B).submatrix I J) 0 j.succ = 0 := by
      intro j
      have hjne : J j.succ ≠ 0 := fun h =>
        absurd (hJ (Fin.succ_pos j)) (by rw [hJ0, h]; exact lt_irrefl _)
      rw [Matrix.submatrix_apply, hI0, ← finPredOfNeZero_succ (J j.succ) hjne]
      simp [blockDiag0]
    have hrest : ∑ j : Fin m,
        (-1 : ℝ) ^ (j.succ : ℕ) * ((blockDiag0 d B).submatrix I J) 0 j.succ *
          (((blockDiag0 d B).submatrix I J).submatrix Fin.succ j.succ.succAbove).det = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [h0s j]; ring
    rw [hrest, add_zero, h00]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    have hIne : ∀ r : Fin m, I r.succ ≠ 0 := fun r h =>
      absurd (hI (Fin.succ_pos r)) (by rw [hI0, h]; exact lt_irrefl _)
    have hJne : ∀ c : Fin m, J c.succ ≠ 0 := fun c h =>
      absurd (hJ (Fin.succ_pos c)) (by rw [hJ0, h]; exact lt_irrefl _)
    let I' : Fin m → Fin n := fun r => finPredOfNeZero (I r.succ) (hIne r)
    let J' : Fin m → Fin n := fun c => finPredOfNeZero (J c.succ) (hJne c)
    have hI'_mono : StrictMono I' := fun a b hab =>
      Fin.succ_lt_succ_iff.mp (by
        rw [finPredOfNeZero_succ, finPredOfNeZero_succ]
        exact hI (Fin.succ_lt_succ_iff.mpr hab))
    have hJ'_mono : StrictMono J' := fun a b hab =>
      Fin.succ_lt_succ_iff.mp (by
        rw [finPredOfNeZero_succ, finPredOfNeZero_succ]
        exact hJ (Fin.succ_lt_succ_iff.mpr hab))
    have hsub : ((blockDiag0 d B).submatrix I J).submatrix Fin.succ Fin.succ =
        B.submatrix I' J' := by
      ext r c
      simp only [Matrix.submatrix_apply]
      rw [← finPredOfNeZero_succ (I r.succ) (hIne r),
          ← finPredOfNeZero_succ (J c.succ) (hJne c)]
      simp [blockDiag0, I', J']
    rw [hsub]
    exact mul_pos hd (hB m I' J' hI'_mono hJ'_mono)
  · have hJ0 : J 0 ≠ 0 := fun h => hI0 (hiff.mpr h)
    have hIne : ∀ r : Fin (m + 1), I r ≠ 0 := fun r h => by
      have hle : I 0 ≤ I r := hI.monotone (Fin.zero_le r)
      rw [h] at hle
      exact hI0 (le_antisymm hle (Fin.zero_le _))
    have hJne : ∀ c : Fin (m + 1), J c ≠ 0 := fun c h => by
      have hle : J 0 ≤ J c := hJ.monotone (Fin.zero_le c)
      rw [h] at hle
      exact hJ0 (le_antisymm hle (Fin.zero_le _))
    let I' : Fin (m + 1) → Fin n := fun r => finPredOfNeZero (I r) (hIne r)
    let J' : Fin (m + 1) → Fin n := fun c => finPredOfNeZero (J c) (hJne c)
    have hI'_mono : StrictMono I' := fun a b hab =>
      Fin.succ_lt_succ_iff.mp (by rw [finPredOfNeZero_succ, finPredOfNeZero_succ]; exact hI hab)
    have hJ'_mono : StrictMono J' := fun a b hab =>
      Fin.succ_lt_succ_iff.mp (by rw [finPredOfNeZero_succ, finPredOfNeZero_succ]; exact hJ hab)
    have hsub : (blockDiag0 d B).submatrix I J = B.submatrix I' J' := by
      ext r c
      simp only [Matrix.submatrix_apply]
      rw [← finPredOfNeZero_succ (I r) (hIne r), ← finPredOfNeZero_succ (J c) (hJne c)]
      simp [blockDiag0, I', J']
    rw [hsub]
    exact hB (m + 1) I' J' hI'_mono hJ'_mono

/-- **One-Step Neville Elimination Reduction (`Gasca–Peña '92/'94`):**
Given `A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` with `InitialMinorsPos A`, let
`p i := A i 0`, `q j := A 0 j`, `A₂ := lowerNevilleInv p * A * (lowerNevilleInv q)ᵀ`, and
`B := A₂.submatrix Fin.succ Fin.succ`. Then:
1. `0 < p i` and `0 < q j` for all `i, j`;
2. `A = lowerNevilleStep p * blockDiag0 (A 0 0) B * (lowerNevilleStep q)ᵀ`;
3. `InitialMinorsPos B`. -/
theorem neville_one_step_reduction {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hinit : InitialMinorsPos A) :
    let p : Fin (n + 1) → ℝ := fun i => A i 0
    let q : Fin (n + 1) → ℝ := fun j => A 0 j
    let A₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      lowerNevilleInv p * A * (lowerNevilleInv q)ᵀ
    let B : Matrix (Fin n) (Fin n) ℝ := A₂.submatrix Fin.succ Fin.succ
    (∀ i, 0 < p i) ∧ (∀ j, 0 < q j) ∧
    A = lowerNevilleStep p * blockDiag0 (A 0 0) B * (lowerNevilleStep q)ᵀ ∧
    InitialMinorsPos B := by
  intro p q A₂ B
  have hp : ∀ i : Fin (n + 1), 0 < p i := fun i => by
    have h := hinit 1 i.val 0 (by omega) (by omega) (Or.inr rfl)
    rw [Matrix.det_unique] at h
    simpa [p, Matrix.submatrix_apply] using h
  have hq : ∀ j : Fin (n + 1), 0 < q j := fun j => by
    have h := hinit 1 0 j.val (by omega) (by omega) (Or.inl rfl)
    rw [Matrix.det_unique] at h
    simpa [q, Matrix.submatrix_apply] using h
  have hA1_col0_succ : ∀ i : Fin n, (lowerNevilleInv p * A) i.succ 0 = 0 := by
    intro i
    rw [lowerNevilleInv_mul_apply_succ]
    dsimp only [p]
    have hpos := hp i.castSucc
    dsimp only [p] at hpos
    field_simp [hpos.ne']
    ring
  have hA2_eq : A₂ = blockDiag0 (A 0 0) B := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · dsimp only [A₂, blockDiag0]
        rw [mul_lowerNevilleInv_transpose_apply_zero, lowerNevilleInv_mul_apply_zero]
        simp
      · dsimp only [A₂, blockDiag0]
        rw [mul_lowerNevilleInv_transpose_apply_succ, lowerNevilleInv_mul_apply_zero,
          lowerNevilleInv_mul_apply_zero]
        simp only [Fin.cases_zero, Fin.cases_succ]
        dsimp only [q]
        have hpos := hq j'.castSucc
        dsimp only [q] at hpos
        field_simp [hpos.ne']
        ring
    · refine Fin.cases ?_ (fun j' => ?_) j
      · dsimp only [A₂, blockDiag0]
        rw [mul_lowerNevilleInv_transpose_apply_zero, hA1_col0_succ i']
        simp
      · simp [B, blockDiag0]
  have hrecon : A = lowerNevilleStep p * blockDiag0 (A 0 0) B * (lowerNevilleStep q)ᵀ := by
    rw [← hA2_eq]
    have hL := (lowerNevilleInv_mul_step hp).2
    have hU : (lowerNevilleInv q)ᵀ * (lowerNevilleStep q)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, (lowerNevilleInv_mul_step hq).2, Matrix.transpose_one]
    dsimp only [A₂]
    calc A = 1 * A * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (lowerNevilleStep p * lowerNevilleInv p) * A *
            ((lowerNevilleInv q)ᵀ * (lowerNevilleStep q)ᵀ) := by rw [hL, hU]
      _ = lowerNevilleStep p * (lowerNevilleInv p * A * (lowerNevilleInv q)ᵀ) *
            (lowerNevilleStep q)ᵀ := by simp [Matrix.mul_assoc]
  -- Prove `InitialMinorsPos B` via the two `(m + 2) × (m + 2)` initial-minor identities.
  have hB_init : InitialMinorsPos B := by
    intro k i₀ j₀ hi hj hborder
    cases k with
    | zero => simp
    | succ m =>
      rcases hborder with rfl | rfl
      · -- Case `i₀ = 0`: rows `0..m`, cols `j₀..j₀+m` of `B` come from rows `0..m+1`, cols `j₀..j₀+m+1` of `A`.
        let rA : Fin (m + 2) → Fin (n + 1) := fun r => ⟨r.val, by omega⟩
        let cA : Fin (m + 2) → Fin (n + 1) := fun c => ⟨j₀ + c.val, by omega⟩
        have hM_pos : 0 < (A.submatrix rA cA).det := by
          have h := hinit (m + 2) 0 j₀ (by omega) (by omega) (Or.inl rfl)
          convert h using 3
          ext r; simp [rA]
        let pSub : Fin (m + 2) → ℝ := fun r => p (rA r)
        let qSub : Fin (m + 2) → ℝ := fun c => q (cA c)
        let N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
          lowerNevilleInv pSub * A.submatrix rA cA * (lowerNevilleInv qSub)ᵀ
        have hN_det : N.det = (A.submatrix rA cA).det := by
          dsimp only [N]
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
            lowerNevilleInv_det, lowerNevilleInv_det, one_mul, mul_one]
        have hN_row0 : N 0 0 = q (cA 0) ∧ ∀ c : Fin (m + 1), N 0 c.succ = 0 := by
          constructor
          · dsimp only [N]
            rw [mul_lowerNevilleInv_transpose_apply_zero, lowerNevilleInv_mul_apply_zero]
            simp [rA, cA, q]
          · intro c
            dsimp only [N]
            rw [mul_lowerNevilleInv_transpose_apply_succ, lowerNevilleInv_mul_apply_zero,
              lowerNevilleInv_mul_apply_zero]
            have hr0 : rA 0 = 0 := by ext; rfl
            simp only [Matrix.submatrix_apply, hr0]
            dsimp only [qSub, q]
            have hpos := hq (cA c.castSucc)
            dsimp only [q] at hpos
            field_simp [hpos.ne']
            ring
        have hN_sub : N.submatrix Fin.succ Fin.succ =
            B.submatrix (fun r : Fin (m + 1) => (⟨0 + r.val, by omega⟩ : Fin n))
              (fun c : Fin (m + 1) => (⟨j₀ + c.val, by omega⟩ : Fin n)) := by
          ext r c
          simp only [Matrix.submatrix_apply, N, B, A₂]
          rw [mul_lowerNevilleInv_transpose_apply_succ, mul_lowerNevilleInv_transpose_apply_succ]
          have hL_match : ∀ c' : Fin (m + 2),
              (lowerNevilleInv pSub * A.submatrix rA cA) r.succ c' =
              (lowerNevilleInv p * A) (⟨0 + r.val, by omega⟩ : Fin n).succ (cA c') := by
            intro c'
            rw [lowerNevilleInv_mul_apply_succ, lowerNevilleInv_mul_apply_succ]
            have hr1 : rA r.succ = (⟨0 + r.val, by omega⟩ : Fin n).succ := by ext; simp [rA]
            have hr0 : rA r.castSucc = (⟨0 + r.val, by omega⟩ : Fin n).castSucc := by ext; simp [rA]
            simp only [Matrix.submatrix_apply, pSub, hr1, hr0]
          rw [hL_match c.succ, hL_match c.castSucc]
          have hc1 : cA c.succ = (⟨j₀ + c.val, by omega⟩ : Fin n).succ := by
            ext; simp [cA]; omega
          have hc0 : cA c.castSucc = (⟨j₀ + c.val, by omega⟩ : Fin n).castSucc := by
            ext; simp [cA]
          simp only [qSub, hc1, hc0]
        have hdet_eq : (A.submatrix rA cA).det =
            q (cA 0) * (B.submatrix (fun r : Fin (m + 1) => (⟨0 + r.val, by omega⟩ : Fin n))
              (fun c : Fin (m + 1) => (⟨j₀ + c.val, by omega⟩ : Fin n))).det := by
          rw [← hN_det, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
          have hrest : ∑ j : Fin (m + 1),
              (-1 : ℝ) ^ (j.succ : ℕ) * N 0 j.succ *
                (N.submatrix Fin.succ j.succ.succAbove).det = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [hN_row0.2 j]; ring
          rw [hrest, add_zero, hN_row0.1]
          simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hN_sub]
        have hq0 : 0 < q (cA 0) := hq (cA 0)
        nlinarith
      · -- Case `j₀ = 0`: rows `i₀..i₀+m`, cols `0..m` of `B` come from rows `i₀..i₀+m+1`, cols `0..m+1` of `A`.
        let rA : Fin (m + 2) → Fin (n + 1) := fun r => ⟨i₀ + r.val, by omega⟩
        let cA : Fin (m + 2) → Fin (n + 1) := fun c => ⟨c.val, by omega⟩
        have hM_pos : 0 < (A.submatrix rA cA).det := by
          have h := hinit (m + 2) i₀ 0 (by omega) (by omega) (Or.inr rfl)
          convert h using 3
          ext c; simp [cA]
        let pSub : Fin (m + 2) → ℝ := fun r => p (rA r)
        let qSub : Fin (m + 2) → ℝ := fun c => q (cA c)
        let N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
          lowerNevilleInv pSub * A.submatrix rA cA * (lowerNevilleInv qSub)ᵀ
        have hN_det : N.det = (A.submatrix rA cA).det := by
          dsimp only [N]
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
            lowerNevilleInv_det, lowerNevilleInv_det, one_mul, mul_one]
        have hN_col0 : N 0 0 = p (rA 0) ∧ ∀ r : Fin (m + 1), N r.succ 0 = 0 := by
          constructor
          · dsimp only [N]
            rw [mul_lowerNevilleInv_transpose_apply_zero, lowerNevilleInv_mul_apply_zero]
            simp [rA, cA, p]
          · intro r
            dsimp only [N]
            rw [mul_lowerNevilleInv_transpose_apply_zero, lowerNevilleInv_mul_apply_succ]
            have hc0 : cA 0 = 0 := by ext; rfl
            simp only [Matrix.submatrix_apply, pSub, hc0]
            dsimp only [p]
            have hpos := hp (rA r.castSucc)
            dsimp only [p] at hpos
            field_simp [hpos.ne']
            ring
        have hN_sub : N.submatrix Fin.succ Fin.succ =
            B.submatrix (fun r : Fin (m + 1) => (⟨i₀ + r.val, by omega⟩ : Fin n))
              (fun c : Fin (m + 1) => (⟨0 + c.val, by omega⟩ : Fin n)) := by
          ext r c
          simp only [Matrix.submatrix_apply, N, B, A₂]
          rw [mul_lowerNevilleInv_transpose_apply_succ, mul_lowerNevilleInv_transpose_apply_succ]
          have hL_match : ∀ c' : Fin (m + 2),
              (lowerNevilleInv pSub * A.submatrix rA cA) r.succ c' =
              (lowerNevilleInv p * A) (⟨i₀ + r.val, by omega⟩ : Fin n).succ (cA c') := by
            intro c'
            rw [lowerNevilleInv_mul_apply_succ, lowerNevilleInv_mul_apply_succ]
            have hr1 : rA r.succ = (⟨i₀ + r.val, by omega⟩ : Fin n).succ := by
              ext; simp [rA]; omega
            have hr0 : rA r.castSucc = (⟨i₀ + r.val, by omega⟩ : Fin n).castSucc := by
              ext; simp [rA]
            simp only [Matrix.submatrix_apply, pSub, hr1, hr0]
          rw [hL_match c.succ, hL_match c.castSucc]
          have hc1 : cA c.succ = (⟨0 + c.val, by omega⟩ : Fin n).succ := by ext; simp [cA]
          have hc0 : cA c.castSucc = (⟨0 + c.val, by omega⟩ : Fin n).castSucc := by ext; simp [cA]
          simp only [qSub, hc1, hc0]
        have hdet_eq : (A.submatrix rA cA).det =
            p (rA 0) * (B.submatrix (fun r : Fin (m + 1) => (⟨i₀ + r.val, by omega⟩ : Fin n))
              (fun c : Fin (m + 1) => (⟨0 + c.val, by omega⟩ : Fin n))).det := by
          rw [← hN_det, ← Matrix.det_transpose N, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
          have hrest : ∑ j : Fin (m + 1),
              (-1 : ℝ) ^ (j.succ : ℕ) * Nᵀ 0 j.succ *
                (Nᵀ.submatrix Fin.succ j.succ.succAbove).det = 0 :=
            Finset.sum_eq_zero fun j _ => by
              simp only [Matrix.transpose_apply, hN_col0.2 j]; ring
          rw [hrest, add_zero]
          simp only [Matrix.transpose_apply, hN_col0.1, Fin.val_zero, pow_zero, one_mul,
            Fin.succAbove_zero]
          have htr_sub : Nᵀ.submatrix Fin.succ Fin.succ = (N.submatrix Fin.succ Fin.succ)ᵀ := rfl
          rw [htr_sub, Matrix.det_transpose, hN_sub]
        have hp0 : 0 < p (rA 0) := hp (rA 0)
        nlinarith
  exact ⟨hp, hq, hrecon, hB_init⟩

/-- **Strict Total Positivity Lifting Lemma:**
If `p, q : Fin (n + 1) → ℝ` are strictly positive, `d > 0`, and `B : Matrix (Fin n) (Fin n) ℝ`
is totally positive (`HasPositiveMinors B`), then
`A := lowerNevilleStep p * blockDiag0 d B * (lowerNevilleStep q)ᵀ` is strictly totally positive
(`HasPositiveMinors A`). -/
theorem hasPositiveMinors_of_neville_lift {n : ℕ} {p q : Fin (n + 1) → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) {d : ℝ} (hd : 0 < d)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : HasPositiveMinors B) :
    HasPositiveMinors (lowerNevilleStep p * blockDiag0 d B * (lowerNevilleStep q)ᵀ) := by
  let L := lowerNevilleStep p
  let M := blockDiag0 d B
  let U := (lowerNevilleStep q)ᵀ
  have ⟨hL_tn, hL_diag, hL_shift⟩ := lowerNevilleStep_minors hp
  have ⟨hUq_tn, hUq_diag, hUq_shift⟩ := lowerNevilleStep_minors hq
  have hU_tn : U.IsTotallyNonneg := isTotallyNonneg_transpose hUq_tn
  have hM_tn : M.IsTotallyNonneg := blockDiag0_isTotallyNonneg hd.le hB.isTotallyNonneg
  intro k I J hI hJ
  cases k with
  | zero => simp
  | succ m =>
    have hcb2 : ((L * M * U).submatrix I J).det =
        ∑ K' : {g : Fin (m + 1) → Fin (n + 1) // StrictMono g},
          (∑ K : {g : Fin (m + 1) → Fin (n + 1) // StrictMono g},
            (L.submatrix I K.1).det * (M.submatrix K.1 K'.1).det) *
          (U.submatrix K'.1 J).det := by
      rw [cauchy_binet_submatrix (L * M) U I J]
      refine Finset.sum_congr rfl fun K' _ => ?_
      rw [cauchy_binet_submatrix L M I K'.1]
    rw [hcb2]
    have hall_nn : ∀ K' : {g : Fin (m + 1) → Fin (n + 1) // StrictMono g},
        0 ≤ (∑ K : {g : Fin (m + 1) → Fin (n + 1) // StrictMono g},
              (L.submatrix I K.1).det * (M.submatrix K.1 K'.1).det) *
            (U.submatrix K'.1 J).det := fun K' =>
      mul_nonneg (Finset.sum_nonneg fun K _ => mul_nonneg (hL_tn hI K.2) (hM_tn K.2 K'.2))
        (hU_tn K'.2 hJ)
    have hpick : ∀ (K K' : {g : Fin (m + 1) → Fin (n + 1) // StrictMono g}),
        0 < (L.submatrix I K.1).det →
        0 < (M.submatrix K.1 K'.1).det →
        0 < (U.submatrix K'.1 J).det →
        0 < ∑ K₂ : {g : Fin (m + 1) → Fin (n + 1) // StrictMono g},
          (∑ K₁ : {g : Fin (m + 1) → Fin (n + 1) // StrictMono g},
            (L.submatrix I K₁.1).det * (M.submatrix K₁.1 K₂.1).det) *
          (U.submatrix K₂.1 J).det := by
      intro K K' h1 h2 h3
      have hinner : (L.submatrix I K.1).det * (M.submatrix K.1 K'.1).det ≤
          ∑ K₁ : {g : Fin (m + 1) → Fin (n + 1) // StrictMono g},
            (L.submatrix I K₁.1).det * (M.submatrix K₁.1 K'.1).det :=
        Finset.single_le_sum (fun K₁ _ => mul_nonneg (hL_tn hI K₁.2) (hM_tn K₁.2 K'.2))
          (Finset.mem_univ K)
      have hterm_pos : 0 < (∑ K₁ : {g : Fin (m + 1) → Fin (n + 1) // StrictMono g},
            (L.submatrix I K₁.1).det * (M.submatrix K₁.1 K'.1).det) *
          (U.submatrix K'.1 J).det :=
        mul_pos (lt_of_lt_of_le (mul_pos h1 h2) hinner) h3
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun K₂ _ => hall_nn K₂) (Finset.mem_univ K'))
    have hU_diag : ∀ (K : Fin (m + 1) → Fin (n + 1)), StrictMono K →
        (U.submatrix K K).det = 1 := fun K hK => by
      have htr : U.submatrix K K = ((lowerNevilleStep q).submatrix K K)ᵀ := rfl
      rw [htr, Matrix.det_transpose, hUq_diag K hK]
    by_cases hI0 : I 0 = 0
    · by_cases hJ0 : J 0 = 0
      · exact hpick ⟨I, hI⟩ ⟨J, hJ⟩ (by rw [hL_diag I hI]; norm_num)
          (blockDiag0_minor_pos hd hB I J hI hJ ⟨fun _ => hJ0, fun _ => hI0⟩)
          (by rw [hU_diag J hJ]; norm_num)
      · let K'fn : Fin (m + 1) → Fin (n + 1) := Fin.cases 0 (fun r => J r.succ)
        have ⟨hK'_mono, hU_shift_det⟩ := hUq_shift rfl J hJ
        have hU_det : (U.submatrix K'fn J).det = q (J 0) / q 0 := by
          have htr : U.submatrix K'fn J = ((lowerNevilleStep q).submatrix J K'fn)ᵀ := rfl
          rw [htr, Matrix.det_transpose]
          exact hU_shift_det
        exact hpick ⟨I, hI⟩ ⟨K'fn, hK'_mono⟩ (by rw [hL_diag I hI]; norm_num)
          (blockDiag0_minor_pos hd hB I K'fn hI hK'_mono ⟨fun _ => rfl, fun _ => hI0⟩)
          (by rw [hU_det]; exact div_pos (hq (J 0)) (hq 0))
    · by_cases hJ0 : J 0 = 0
      · let Kfn : Fin (m + 1) → Fin (n + 1) := Fin.cases 0 (fun r => I r.succ)
        have ⟨hK_mono, hL_shift_det⟩ := hL_shift rfl I hI
        have hL_det : (L.submatrix I Kfn).det = p (I 0) / p 0 := hL_shift_det
        exact hpick ⟨Kfn, hK_mono⟩ ⟨J, hJ⟩
          (by rw [hL_det]; exact div_pos (hp (I 0)) (hp 0))
          (blockDiag0_minor_pos hd hB Kfn J hK_mono hJ ⟨fun _ => hJ0, fun _ => rfl⟩)
          (by rw [hU_diag J hJ]; norm_num)
      · exact hpick ⟨I, hI⟩ ⟨J, hJ⟩ (by rw [hL_diag I hI]; norm_num)
          (blockDiag0_minor_pos hd hB I J hI hJ ⟨fun h => absurd h hI0, fun h => absurd h hJ0⟩)
          (by rw [hU_diag J hJ]; norm_num)

/-- **Discharged `WantedExt/LinearAlgebra/TotallyPositiveInitialMinorsWanted.lean#L55-L60`
(`Gasca–Peña '92`, `doi:10.1016/0024-3795(92)90226-z`, Theorem 4.1;
`Gasca–Peña '94`, `doi:10.1016/0024-3795(94)90183-x`, Corollary 4.3):**
A real `n × n` matrix `A` is totally positive (`HasPositiveMinors A`) if and only if all its
initial minors (contiguous blocks with `i₀ = 0 ∨ j₀ = 0`) are strictly positive. -/
theorem hasPositiveMinors_iff_initial_minors_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    HasPositiveMinors A ↔
      ∀ (k i₀ j₀ : ℕ) (hi : i₀ + k ≤ n) (hj : j₀ + k ≤ n), (i₀ = 0 ∨ j₀ = 0) →
        0 < (A.submatrix (fun r : Fin k => (⟨i₀ + r, by omega⟩ : Fin n))
          (fun c : Fin k => (⟨j₀ + c, by omega⟩ : Fin n))).det := by
  constructor
  · intro htp k i₀ j₀ hi hj _
    exact htp k (fun r => ⟨i₀ + r, by omega⟩) (fun c => ⟨j₀ + c, by omega⟩)
      (fun a b hab => by show i₀ + a.val < i₀ + b.val; have : a.val < b.val := hab; omega)
      (fun a b hab => by show j₀ + a.val < j₀ + b.val; have : a.val < b.val := hab; omega)
  · intro hinit
    induction n with
    | zero =>
      intro k r _ _ _
      cases k with
      | zero => simp
      | succ m => exact Fin.elim0 (r 0)
    | succ d ih =>
      obtain ⟨hp, hq, hrecon, hB_init⟩ := neville_one_step_reduction hinit
      have hB_tp : HasPositiveMinors _ := ih _ hB_init
      rw [hrecon]
      exact hasPositiveMinors_of_neville_lift hp hq (hp 0) hB_tp

/-- **Gasca–Peña Neville `L * D * U` Totally Nonnegative Factorization (`Gasca–Peña '94`):**
Every totally positive matrix `A : Matrix (Fin n) (Fin n) ℝ` factors as `A = L * diagonal d * U`
with `L` unit-lower-triangular totally nonnegative, `U` unit-upper-triangular totally nonnegative,
and `d` strictly positive diagonal pivots (`∀ i, 0 < d i`). -/
theorem neville_tp_ldu_factorization {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasPositiveMinors A) :
    ∃ (L U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      L.IsTotallyNonneg ∧ U.IsTotallyNonneg ∧
      (∀ i : Fin n, 0 < d i) ∧
      (∀ i j : Fin n, i < j → L i j = 0) ∧ (∀ i : Fin n, L i i = 1) ∧
      (∀ i j : Fin n, j < i → U i j = 0) ∧ (∀ i : Fin n, U i i = 1) ∧
      A = L * Matrix.diagonal d * U := by
  induction n with
  | zero =>
    refine ⟨1, 1, fun i => Fin.elim0 i, Matrix.IsTotallyNonneg.one, Matrix.IsTotallyNonneg.one,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    ext i; exact Fin.elim0 i
  | succ m ih =>
    have hinit : InitialMinorsPos A := (hasPositiveMinors_iff_initial_minors_pos A).mp hA
    obtain ⟨hp, hq, hrecon, hB_init⟩ := neville_one_step_reduction hinit
    have hB_tp : HasPositiveMinors _ := (hasPositiveMinors_iff_initial_minors_pos _).mpr hB_init
    obtain ⟨L₀, U₀, d₀, hL₀_tn, hU₀_tn, hd₀, hL₀_tri, hL₀_diag, hU₀_tri, hU₀_diag, hB_eq⟩ := ih hB_tp
    let Lstep := lowerNevilleStep (fun i => A i 0)
    let Ustep := (lowerNevilleStep (fun j => A 0 j))ᵀ
    let L_emb := blockDiag0 1 L₀
    let U_emb := blockDiag0 1 U₀
    let d : Fin (m + 1) → ℝ := Fin.cases (A 0 0) d₀
    let L := Lstep * L_emb
    let U := U_emb * Ustep
    have hL_emb_tn : L_emb.IsTotallyNonneg := blockDiag0_isTotallyNonneg zero_le_one hL₀_tn
    have hU_emb_tn : U_emb.IsTotallyNonneg := blockDiag0_isTotallyNonneg zero_le_one hU₀_tn
    have hblock_mul : blockDiag0 (A 0 0) (L₀ * Matrix.diagonal d₀ * U₀) =
        L_emb * Matrix.diagonal d * U_emb := by
      ext i j
      rw [Matrix.mul_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [blockDiag0, L_emb, U_emb, d, Matrix.mul_diagonal, Fin.cases_zero,
          Fin.sum_univ_succ, Fin.cases_succ, zero_mul, mul_zero, Finset.sum_const_zero,
          add_zero, one_mul, mul_one]
      · simp only [blockDiag0, L_emb, U_emb, d, Matrix.mul_diagonal, Fin.cases_zero,
          Fin.cases_succ, Fin.sum_univ_succ, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      · simp only [blockDiag0, L_emb, U_emb, d, Matrix.mul_diagonal, Fin.cases_zero,
          Fin.cases_succ, Fin.sum_univ_succ, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      · simp only [blockDiag0, L_emb, U_emb, d, Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_succ,
          mul_zero, zero_mul, zero_add, Matrix.mul_apply, Matrix.diagonal_apply, Fin.succ_inj]
    have hLstep_tri : ∀ i j : Fin (m + 1), i < j → Lstep i j = 0 := fun i j hij => by
      dsimp only [Lstep]; rw [lowerNevilleStep_apply]; simp [not_le.mpr hij]
    have hLstep_diag : ∀ i : Fin (m + 1), Lstep i i = 1 := fun i => by
      dsimp only [Lstep]; rw [lowerNevilleStep_apply]; simp [(hp i).ne']
    have hLemb_tri : ∀ i j : Fin (m + 1), i < j → L_emb i j = 0 := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
      · exact absurd hij (lt_irrefl _)
      · simp [L_emb, blockDiag0]
      · exact absurd hij (not_lt_of_ge (Fin.zero_le _))
      · simp [L_emb, blockDiag0, hL₀_tri i' j' (Fin.succ_lt_succ_iff.mp hij)]
    have hLemb_diag : ∀ i : Fin (m + 1), L_emb i i = 1 := fun i =>
      Fin.cases (by simp [L_emb, blockDiag0]) (fun i' => by simp [L_emb, blockDiag0, hL₀_diag i']) i
    have hUstep_tri : ∀ i j : Fin (m + 1), j < i → Ustep i j = 0 := fun i j hji => by
      dsimp only [Ustep]; simp only [Matrix.transpose_apply]; rw [lowerNevilleStep_apply]
      simp [not_le.mpr hji]
    have hUstep_diag : ∀ i : Fin (m + 1), Ustep i i = 1 := fun i => by
      dsimp only [Ustep]; simp only [Matrix.transpose_apply]; rw [lowerNevilleStep_apply]
      simp [(hq i).ne']
    have hUemb_tri : ∀ i j : Fin (m + 1), j < i → U_emb i j = 0 := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hji
      · exact absurd hji (lt_irrefl _)
      · exact absurd hji (not_lt_of_ge (Fin.zero_le _))
      · simp [U_emb, blockDiag0]
      · simp [U_emb, blockDiag0, hU₀_tri i' j' (Fin.succ_lt_succ_iff.mp hji)]
    have hUemb_diag : ∀ i : Fin (m + 1), U_emb i i = 1 := fun i =>
      Fin.cases (by simp [U_emb, blockDiag0]) (fun i' => by simp [U_emb, blockDiag0, hU₀_diag i']) i
    refine ⟨L, U, d, isTotallyNonneg_mul (lowerNevilleStep_minors hp).1 hL_emb_tn,
      isTotallyNonneg_mul hU_emb_tn (isTotallyNonneg_transpose (lowerNevilleStep_minors hq).1),
      fun i => Fin.cases (hp 0) hd₀ i, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only [L]; rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i < k
      · rw [hLstep_tri i k hik, zero_mul]
      · have hkj : k < j := lt_of_le_of_lt (not_lt.mp hik) hij
        rw [hLemb_tri k j hkj, mul_zero]
    · intro i
      dsimp only [L]; rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hLstep_diag i, hLemb_diag i, one_mul]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hLemb_tri k i hlt, mul_zero]
        · rw [hLstep_tri i k hgt, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro i j hji
      dsimp only [U]; rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k < i
      · rw [hUemb_tri i k hki, zero_mul]
      · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
        rw [hUstep_tri k j hjk, mul_zero]
    · intro i
      dsimp only [U]; rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hUemb_diag i, hUstep_diag i, one_mul]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hUemb_tri i k hlt, zero_mul]
        · rw [hUstep_tri k i hgt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [hrecon, hB_eq, hblock_mul]
      dsimp only [L, U, Lstep, Ustep]
      simp [Matrix.mul_assoc]

/-- **Minimal-Test Tightness Witness (`Gasca–Peña '92`):**
The `3 × 3` matrix `A = ![![1, 1, 1], ![1, 2, 3], ![1, 3, 5]]` has EVERY proper (`k ≤ 2`) initial
minor strictly positive (all `8` proper initial minors are `> 0`), yet its single remaining `3 × 3`
initial minor is `det A = 0`, so `¬ HasPositiveMinors A`. Thus none of the `n²` initial minors can
be dropped in general. -/
theorem gascaPena_initial_minor_tightness_dim3 :
    let A : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 1, 1], ![1, 2, 3], ![1, 3, 5]]
    (∀ (k i₀ j₀ : ℕ) (hi : i₀ + k ≤ 3) (hj : j₀ + k ≤ 3),
      k < 3 → (i₀ = 0 ∨ j₀ = 0) →
      0 < (A.submatrix (fun r : Fin k => (⟨i₀ + r, by omega⟩ : Fin 3))
        (fun c : Fin k => (⟨j₀ + c, by omega⟩ : Fin 3))).det) ∧
    A.det = 0 ∧ ¬ HasPositiveMinors A := by
  intro A
  have hdet0 : A.det = 0 := by
    rw [Matrix.det_fin_three]; norm_num [A]
  refine ⟨fun k i₀ j₀ hi hj hk3 hborder => ?_, hdet0, fun htp => ?_⟩
  · match k with
    | 0 => simp
    | 1 =>
      rw [Matrix.det_unique]
      have hi3 : i₀ < 3 := by omega
      have hj3 : j₀ < 3 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;>
        (dsimp only [A, Matrix.submatrix]; norm_num)
    | 2 =>
      rw [Matrix.det_fin_two]
      have hi2 : i₀ ≤ 1 := by omega
      have hj2 : j₀ ≤ 1 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;>
        (dsimp only [A, Matrix.submatrix]; norm_num)
  · have hpos := htp 3 id id strictMono_id strictMono_id
    simp [Matrix.submatrix_id_id, hdet0] at hpos

end GascaPenaTheorem

/-! ## Section 4: Cross-Domain Bridges and Isolated Peano Grand Capstone -/

section CrossDomainBridges

/-- **Live `PNP` Matrix-Concentration & Anti-Hadamard Bridge (`[W51-C7]`):**
Unites the Wave 51 Tier-A7 results directly with:
1. `PNP.BBvHFreeMatrixConcentrationCore` (`diagonalModel_cov`, `wignerModel_cov`,
   `wignerModel_variance`), contrasting linear random-matrix models (`v(X)² / σ(X)² = 2 / (d + 1)`)
   with FitzGerald–Horn's sharp nonlinear entrywise PSD threshold `α ≥ n - 2`;
2. `PNP.AntiHadamardMatrixAndHastad94WeightLB` (`antiHadamard_inverse_duality`), contrasting
   anti-Hadamard ill-conditioning (`σ_min(A) ≤ 1 / M`, handled in `≤ 6` iterations by QDWH) with
   Gasca–Peña positive-pivot totally positive Neville elimination. -/
theorem polar_qdwh_fh_neville_matrix_bridge :
    (∀ d : ℕ, 0 < d →
      (PNP.BBvHFreeMatrixConcentrationCore.diagonalModel d).HasCovBound 1 ∧
      (PNP.BBvHFreeMatrixConcentrationCore.wignerModel d).HasCovBound 4 ∧
      (PNP.BBvHFreeMatrixConcentrationCore.wignerModel d).varianceMatrix =
        ((2 * d + 2 : ℕ) : ℚ) • 1) ∧
    (∀ {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ), A * B = 1 →
      ∀ (x j : Fin m) (M : ℝ), 0 ≤ M → M ≤ |B x j| →
      M ≤ PNP.AntiHadamardMatrixAndHastad94WeightLB.matInfNorm B ∧
      ∃ u : Fin m → ℝ, A.mulVec u = Pi.single j 1 ∧
        PNP.AntiHadamardMatrixAndHastad94WeightLB.vecNormSq (A.mulVec u) = 1 ∧
        M ^ 2 ≤ PNP.AntiHadamardMatrixAndHastad94WeightLB.vecNormSq u) :=
  ⟨fun _ hd =>
    ⟨(PNP.BBvHFreeMatrixConcentrationCore.diagonalModel_cov hd).1,
     (PNP.BBvHFreeMatrixConcentrationCore.wignerModel_cov hd).1,
     PNP.BBvHFreeMatrixConcentrationCore.wignerModel_variance⟩,
   fun A B hAB x j M hM hB =>
    PNP.AntiHadamardMatrixAndHastad94WeightLB.antiHadamard_inverse_duality A B hAB x j M hM hB⟩

/-- **Four-Barrier Peano-Free Complexity Bridge:**
Directly invokes all four live complexity-barrier declarations without any Peano consistency
assumption:
1. `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
2. `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
3. `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`;
4. `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem polar_qdwh_fh_neville_four_barriers_bridge :
    -- (1) Algebrization & three-barriers synthesis:
    (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
    -- (2) Razborov–Rudich Natural Proofs barrier:
    (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (3) Krajíček–Pich `VTC⁰` KPT unprovability:
    (∀ {cVar xVar wVar : Nat} (_hcx : cVar ≠ xVar) (_hcw : cVar ≠ wVar) (_hxw : xVar ≠ wVar)
      {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm}
      (_hc_n : nTerm.hasStrVar cVar = false) (_hc_s : sTerm.hasStrVar cVar = false)
      (_hx_n : nTerm.hasStrVar xVar = false) (_hx_s : sTerm.hasStrVar xVar = false)
      (_hw_n : nTerm.hasStrVar wVar = false) (_hw_s : sTerm.hasStrVar wVar = false)
      (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
      (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form)
      (_hfc : fBit.hasStrVar cVar = false) (_hfw : fBit.hasStrVar wVar = false)
      (ρ : Nat → Nat → Nat) (s : Nat → Nat)
      (_hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
      (_hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
      (_hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
      (_hs_pos : ∀ n, 1 ≤ s n)
      (_hf_eval : ∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
        PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
          (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x)
      (_hRes : PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s),
      IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
        [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
        [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
          (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
        [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
    -- (4) Unconditional `V⁰` vs `VTC⁰` vs `VNC¹` witnessing contrast:
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.2,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun {_ _ _} hcx hcw hxw {_ _} hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hsp hf
     hRes =>
     PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
       hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hsp hf hRes,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩

/-- **Unconditional Peano-Free Grand Synthesis (`[W51-A7]`):**
Combines all four Wave 51 Tier-A7 modules (Kenney–Laub / Kovářík / Björck–Bowie / Higham polar
iterations, Byers–Xu / Nakatsukasa–Bai–Gygi QDWH 6-step bounds & QR equivalence, Schur /
Schoenberg / Horn / FitzGerald–Horn `α ≥ n - 2` entrywise PSD power threshold, and Gasca–Peña
Neville total positivity discharging `TotallyPositiveInitialMinorsWanted#L55-L60`) together with
the live `PNP` matrix-concentration, anti-Hadamard, and four-barrier bridges. -/
theorem polar_qdwh_fh_neville_peano_free_synthesis :
    -- (1) Module 1: Kenney–Laub semigroup law + Fan–Hoffman polar optimality:
    ((∀ {r s : ℕ}, 1 ≤ r → 1 ≤ s → ∀ {x : ℝ}, 0 < x → klPade r (klPade s x) = klPade (r * s) x) ∧
      (∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, IsUnit A →
        polarU A * polarH A = A ∧ (polarU A)ᵀ * polarU A = 1 ∧ (polarH A).PosDef)) ∧
    -- (2) Module 2: QDWH 6-step convergence for `κ ≤ 10¹⁶` + QR equivalence:
    ((∀ {L₀ : ℝ}, (1 : ℝ) / 10 ^ 16 ≤ L₀ → L₀ ≤ 1 →
        1 - (1 : ℝ) / 10 ^ 16 < qdwhLowerStep^[6] L₀ ∧ qdwhLowerStep^[6] L₀ ≤ 1) ∧
      (∀ {n : ℕ} {a : ℝ}, 3 ≤ a → ∀ (X Q₁ Q₂ R : Matrix (Fin n) (Fin n) ℝ),
        Q₁ * R = Real.sqrt (dwhC a) • X → Q₂ * R = 1 → Q₁ᵀ * Q₁ + Q₂ᵀ * Q₂ = 1 →
        qdwhQRMat a X Q₁ Q₂ = dwhMat a X)) ∧
    -- (3) Module 3: FitzGerald–Horn complete threshold & Schoenberg dimension-free theorem:
    ((∀ (n : ℕ) {α : ℝ}, 0 ≤ α →
        (PreservesPSD n α ↔ (∃ m : ℕ, α = (m : ℝ)) ∨ (n : ℝ) - 2 ≤ α)) ∧
      (∀ {α : ℝ}, 0 ≤ α → ((∀ n : ℕ, PreservesPSD n α) ↔ ∃ m : ℕ, α = (m : ℝ)))) ∧
    -- (4) Module 4: Discharged Gasca–Peña initial-minor criterion + live bridges:
    ((∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
        HasPositiveMinors A ↔
          ∀ (k i₀ j₀ : ℕ) (hi : i₀ + k ≤ n) (hj : j₀ + k ≤ n), (i₀ = 0 ∨ j₀ = 0) →
            0 < (A.submatrix (fun r : Fin k => (⟨i₀ + r, by omega⟩ : Fin n))
              (fun c : Fin k => (⟨j₀ + c, by omega⟩ : Fin n))).det) ∧
      (∀ d : ℕ, 0 < d →
        (PNP.BBvHFreeMatrixConcentrationCore.wignerModel d).HasCovBound 4) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) :=
  ⟨⟨fun {_ _} hr hs {_} hx => klPade_comp hr hs hx,
    fun hA => polar_decomposition_exists hA⟩,
   ⟨fun hlo hhi =>
      let h := qdwh_six_step_double_precision_convergence hlo hhi
      ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
    fun ha X Q₁ Q₂ R h1 h2 h3 => qdwh_qr_eq_dwhMat ha X Q₁ Q₂ R h1 h2 h3⟩,
   ⟨fun n {_} hα => fitzGeraldHorn_complete_threshold n hα,
    fun {_} hα => schoenberg_all_dim_power_preserver hα⟩,
   ⟨fun A => hasPositiveMinors_iff_initial_minors_pos A,
    fun d hd => (polar_qdwh_fh_neville_matrix_bridge.1 d hd).2.1,
    polar_qdwh_fh_neville_four_barriers_bridge.1⟩⟩

end CrossDomainBridges

/-! ## Section 5: Isolated Peano Grand Capstone (`[FFL.Entailment.Consistent Peano]`) -/

section PeanoCapstone

/-- **Isolated Peano-Conditional Grand Capstone (`polar_qdwh_fh_neville_peano_capstone`):**
Unites the entire Peano-free Wave 51 Tier-A7 synthesis (`polar_qdwh_fh_neville_peano_free_synthesis`)
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` strictly inside an explicit
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` guard. -/
theorem polar_qdwh_fh_neville_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) FitzGerald–Horn complete sharp threshold:
    (∀ (n : ℕ) {α : ℝ}, 0 ≤ α →
      (PreservesPSD n α ↔ (∃ m : ℕ, α = (m : ℝ)) ∨ (n : ℝ) - 2 ≤ α)) ∧
    -- (2) Gasca–Peña initial-minor characterization:
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
      HasPositiveMinors A ↔
        ∀ (k i₀ j₀ : ℕ) (hi : i₀ + k ≤ n) (hj : j₀ + k ≤ n), (i₀ = 0 ∨ j₀ = 0) →
          0 < (A.submatrix (fun r : Fin k => (⟨i₀ + r, by omega⟩ : Fin n))
            (fun c : Fin k => (⟨j₀ + c, by omega⟩ : Fin n))).det) ∧
    -- (3) Peano-conditional relativization independence from `GrandBarrierSynthesis`:
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) :=
  ⟨polar_qdwh_fh_neville_peano_free_synthesis.2.2.1.1,
   polar_qdwh_fh_neville_peano_free_synthesis.2.2.2.1,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩

end PeanoCapstone

end PNP.GascaPenaNevilleTotalPositivityTheorem
