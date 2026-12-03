/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OS07FourierConcentrationDTCore
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# O'Donnell–Servedio (2007) Uniform-Distribution Learning Theorems & Sharpness Witnesses

This module proves the uniform-distribution learning theorems, sample-complexity bounds, and
exact sharpness witnesses accompanying Ryan O'Donnell and Rocco A. Servedio, *"Learning Monotone
Decision Trees in Polynomial Time"*, *SIAM Journal on Computing* 37(3):827–844 (2007),
`doi:10.1137/060669309` (preliminary *CCC 2006*, pp. 213–225, `doi:10.1109/ccc.2006.25`).

## Main Results

1. **Finite-Sample Uniform-Distribution Fourier Estimation:**
   - Exact finite product-space expectation `sampleExpect` (`sampleExpect_prod`), unbiasedness
     (`sampleExpect_empFourier`), exact second-moment error `sampleExpect_empFourier_sq_err`
     (`(1 - f̂(S)²) / M ≤ 1 / M`), Chebyshev failure bound (`chebyshev_empFourier`), and
     simultaneous `η`-accurate estimation of all `n` coordinate influences of a monotone function
     using `M ≥ n / (η² δ)` uniform random examples (`simultaneous_deg1_estimation`).
2. **Algorithm A — Low-Degree Uniform-Distribution Fourier Learner:**
   - Exact PAC guarantee `empHyp_pac_bound` combining Parseval tail bias and empirical variance.
   - `os07_low_degree_fourier_learner`: using `I(T) ≤ √(log₂ s)`, degree cutoff
     `d = max 1 ⌈2 √(log₂ s) / ε⌉`, and `|degLeSet n d| ≤ (n + 1)^d`, uniform random examples of
     size `M ≥ 2 |degLeSet n d| / (ε δ)` learn any monotone size-`s` decision tree to error `≤ ε`
     with probability `≥ 1 - δ` (also proved for the `√s` cutoff in
     `os07_low_degree_fourier_learner_sqrt_size`).
3. **Algorithm B — Top-Down OSSS-Guided Monotone Decision-Tree Learner:**
   - Split-tree conditional variance `SplitTree.condVar` and majority leaf predictor `majEval`,
     proving `disagreeProb f (H.majEval f) ≤ H.condVar f / 2`.
   - Exact per-round variance decay `expandRound_condVar_le` from OSSS + monotone variance drop
     and exact reciprocal convergence `reciprocal_variance_decay`, yielding
     `os07_top_down_monotone_dt_learner`: `r ≥ (log₂ s / α)² / (2 ε)` full-level rounds with
     `α`-approximate maximum-influence splits drive classification error below `ε`.
   - Heavy-influence variable sparsity `os07_heavy_influence_vars_card`: at most `√(log₂ s) / τ`
     variables have influence `≥ τ`.
4. **Sharpness Witnesses & Non-Monotone Contrast:**
   - **Tight `Θ(√(log₂ s))` witness (`MAJ_{2k+1}`):** `os07_majOdd_tight_sharpness` proves that
     for every `k : ℕ`, the canonical depth-`(2k+1)` decision tree `T` for `majOdd k` has
     `leafSize = 2^(2k+1)` (`log₂ s = 2k + 1`) and satisfies
     `√(log₂ s / 2) ≤ I(MAJ_{2k+1}) ≤ √(log₂ s)`.
   - **Iterated 3-Majority (`MAJ_3^{∘h}`):** `iterMaj3_totalInf` proves `I(MAJ_3^{∘h}) = (3/2)^h`
     and `iterMaj3Tree_leafSize` establishes the exact doubly-exponential leaf-count recurrence
     `s_h = 2 a_h` with `a_0 = 1`, `a_{h+1} = 2 a_h^3 + a_h^2` (`s_1 = 6`, `s_2 = 126`), showing
     unbounded total influence while obeying `I ≤ √(log₂ s_h)`.
   - **Non-monotone contrast (`PARITY_n`):** `parityFn_totalInf` proves `I(PARITY_n) = n = log₂ s`,
     demonstrating that monotonicity is essential to improve `log₂ s` to `√(log₂ s)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace PNP.OS07MonotoneDT

open Finset

/-! ## Section 1: Exact Finite-Sample Uniform-Distribution Fourier Estimation -/

/-- A uniform sample of `M` Boolean inputs from `{0, 1}^n`. -/
abbrev Sample (n M : ℕ) := Fin M → BoolInput n

/-- Uniform expectation over the finite sample space `Sample n M` of size `(2^n)^M`. -/
noncomputable def sampleExpect {n M : ℕ} (Φ : Sample n M → ℝ) : ℝ :=
  (∑ xs : Sample n M, Φ xs) / ((2 : ℝ) ^ n) ^ M

/-- Uniform probability of an event `P` over `Sample n M`. -/
noncomputable def sampleProb {n M : ℕ} (P : Sample n M → Prop) [DecidablePred P] : ℝ :=
  sampleExpect (fun xs => if P xs then (1 : ℝ) else 0)

/-- Empirical Fourier estimate of `f̂(S)` from `M` samples `xs : Sample n M`. -/
noncomputable def empFourier {n M : ℕ} (f : BoolInput n → Bool)
    (S : Finset (Fin n)) (xs : Sample n M) : ℝ :=
  (∑ m : Fin M, sgnFn f (xs m) * chi S (xs m)) / (M : ℝ)

/-- Cardinality of `Sample n M` is `(2^n)^M`. -/
theorem card_sample (n M : ℕ) : Fintype.card (Sample n M) = (2 ^ n) ^ M := by
  simp [Sample]

/-- Expectation of a constant on `Sample n M` equals the constant. -/
@[simp] theorem sampleExpect_const {n M : ℕ} (c : ℝ) :
    sampleExpect (fun _ : Sample n M => c) = c := by
  unfold sampleExpect
  rw [Finset.sum_const, Finset.card_univ, card_sample, nsmul_eq_mul]
  push_cast
  have hpos : ((2 : ℝ) ^ n) ^ M ≠ 0 := by positivity
  field_simp [hpos]

/-- Additivity of `sampleExpect`. -/
theorem sampleExpect_add {n M : ℕ} (Φ Ψ : Sample n M → ℝ) :
    sampleExpect (fun xs => Φ xs + Ψ xs) = sampleExpect Φ + sampleExpect Ψ := by
  unfold sampleExpect
  rw [Finset.sum_add_distrib, add_div]

/-- Linearity of `sampleExpect` under scalar multiplication. -/
theorem sampleExpect_const_mul {n M : ℕ} (c : ℝ) (Φ : Sample n M → ℝ) :
    sampleExpect (fun xs => c * Φ xs) = c * sampleExpect Φ := by
  unfold sampleExpect
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Commutativity of `sampleExpect` with finite sums. -/
theorem sampleExpect_finset_sum {n M : ℕ} {ι : Type*} (s : Finset ι)
    (Φ : ι → Sample n M → ℝ) :
    sampleExpect (fun xs => ∑ k ∈ s, Φ k xs) = ∑ k ∈ s, sampleExpect (Φ k) := by
  unfold sampleExpect
  rw [Finset.sum_comm, Finset.sum_div]

/-- Monotonicity of `sampleExpect`. -/
theorem sampleExpect_mono {n M : ℕ} {Φ Ψ : Sample n M → ℝ} (h : ∀ xs, Φ xs ≤ Ψ xs) :
    sampleExpect Φ ≤ sampleExpect Ψ := by
  unfold sampleExpect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun xs _ => h xs) (by positivity)

/-- Product factorization of `sampleExpect` for independent sample coordinates. -/
theorem sampleExpect_prod {n M : ℕ} (F : Fin M → BoolInput n → ℝ) :
    sampleExpect (fun xs : Sample n M => ∏ m : Fin M, F m (xs m)) =
      ∏ m : Fin M, unifExpect (F m) := by
  unfold sampleExpect unifExpect
  rw [← Fintype.prod_sum, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Single-sample marginal expectation: `𝔼_{xs}[g(xs m)] = 𝔼_x[g(x)]`. -/
theorem sampleExpect_single {n M : ℕ} (m : Fin M) (g : BoolInput n → ℝ) :
    sampleExpect (fun xs : Sample n M => g (xs m)) = unifExpect g := by
  let F : Fin M → BoolInput n → ℝ := fun k x => if k = m then g x else 1
  have hprod : (fun xs : Sample n M => g (xs m)) = fun xs => ∏ k : Fin M, F k (xs k) := by
    funext xs
    symm
    rw [Finset.prod_eq_single m]
    · simp [F]
    · intro k _ hkm; simp [F, hkm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [hprod, sampleExpect_prod]
  rw [Finset.prod_eq_single m]
  · simp [F]
  · intro k _ hkm
    have hF : F k = fun _ => (1 : ℝ) := by funext x; simp [F, hkm]
    rw [hF, unifExpect_const]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- Independence of distinct sample coordinates `m₁ ≠ m₂`:
`𝔼_{xs}[g(xs m₁) * h(xs m₂)] = 𝔼[g] * 𝔼[h]`. -/
theorem sampleExpect_pair_ne {n M : ℕ} {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂)
    (g h : BoolInput n → ℝ) :
    sampleExpect (fun xs : Sample n M => g (xs m₁) * h (xs m₂)) =
      unifExpect g * unifExpect h := by
  let F : Fin M → BoolInput n → ℝ := fun k x => if k = m₁ then g x else if k = m₂ then h x else 1
  have hprod :
      (fun xs : Sample n M => g (xs m₁) * h (xs m₂)) = fun xs => ∏ k : Fin M, F k (xs k) := by
    funext xs
    symm
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m₁)]
    have hm₂ : m₂ ∈ (Finset.univ : Finset (Fin M)).erase m₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₂⟩
    rw [← Finset.mul_prod_erase _ _ hm₂]
    have hrest : ∏ k ∈ (Finset.univ.erase m₁).erase m₂, F k (xs k) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hk₂ : k ≠ m₂ := (Finset.mem_erase.mp hk).1
      have hk₁ : k ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [F, hk₁, hk₂]
    rw [hrest, mul_one]
    simp [F, hne.symm]
  rw [hprod, sampleExpect_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m₁)]
  have hm₂ : m₂ ∈ (Finset.univ : Finset (Fin M)).erase m₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₂⟩
  rw [← Finset.mul_prod_erase _ _ hm₂]
  have hrest : ∏ k ∈ (Finset.univ.erase m₁).erase m₂, unifExpect (F k) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hk₂ : k ≠ m₂ := (Finset.mem_erase.mp hk).1
    have hk₁ : k ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hF : F k = fun _ => (1 : ℝ) := by funext x; simp [F, hk₁, hk₂]
    rw [hF, unifExpect_const]
  rw [hrest, mul_one]
  have hF₁ : F m₁ = g := by funext x; simp [F]
  have hF₂ : F m₂ = h := by funext x; simp [F, hne.symm]
  rw [hF₁, hF₂]

/-- Markov's inequality on `Sample n M` (weak threshold `t ≤ Φ xs`). -/
theorem sampleProb_markov {n M : ℕ} {Φ : Sample n M → ℝ} (hΦ : ∀ xs, 0 ≤ Φ xs)
    {t : ℝ} (ht : 0 < t) [DecidablePred (fun xs => t ≤ Φ xs)] :
    sampleProb (fun xs => t ≤ Φ xs) ≤ sampleExpect Φ / t := by
  rw [le_div_iff₀ ht]
  unfold sampleProb
  rw [mul_comm, ← sampleExpect_const_mul]
  refine sampleExpect_mono fun xs => ?_
  by_cases h : t ≤ Φ xs
  · simp [h]
  · simp only [h, ↓reduceIte, mul_zero]; exact hΦ xs

/-- Markov's inequality on `Sample n M` (strict threshold `t < Φ xs`). -/
theorem sampleProb_markov_lt {n M : ℕ} {Φ : Sample n M → ℝ} (hΦ : ∀ xs, 0 ≤ Φ xs)
    {t : ℝ} (ht : 0 < t) [DecidablePred (fun xs => t < Φ xs)] :
    sampleProb (fun xs => t < Φ xs) ≤ sampleExpect Φ / t := by
  rw [le_div_iff₀ ht]
  unfold sampleProb
  rw [mul_comm, ← sampleExpect_const_mul]
  refine sampleExpect_mono fun xs => ?_
  by_cases h : t < Φ xs
  · simp only [h, ↓reduceIte, mul_one]; exact h.le
  · simp only [h, ↓reduceIte, mul_zero]; exact hΦ xs

/-- Complement probability identity on `Sample n M`: `Pr[¬ P] = 1 - Pr[P]`. -/
theorem sampleProb_not {n M : ℕ} (P : Sample n M → Prop) [DecidablePred P] :
    sampleProb (fun xs => ¬ P xs) = 1 - sampleProb P := by
  unfold sampleProb
  have hadd :
      sampleExpect (fun xs => if ¬ P xs then (1 : ℝ) else 0) +
        sampleExpect (fun xs => if P xs then (1 : ℝ) else 0) = 1 := by
    rw [← sampleExpect_add]
    have h1 : (fun xs : Sample n M =>
        (if ¬ P xs then (1 : ℝ) else 0) + (if P xs then (1 : ℝ) else 0)) = fun _ => 1 := by
      funext xs; by_cases h : P xs <;> simp [h]
    rw [h1, sampleExpect_const]
  linarith

/-- Event monotonicity for `sampleProb`: if `∀ xs, P xs → Q xs`, then `Pr[P] ≤ Pr[Q]`. -/
theorem sampleProb_mono {n M : ℕ} {P Q : Sample n M → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ xs, P xs → Q xs) :
    sampleProb P ≤ sampleProb Q := by
  unfold sampleProb
  refine sampleExpect_mono fun xs => ?_
  by_cases hP : P xs
  · have hQ : Q xs := hPQ xs hP
    simp [hP, hQ]
  · simp only [hP, ↓reduceIte]
    split_ifs <;> norm_num

/-- Event extensionality for `sampleProb`: if `∀ xs, P xs ↔ Q xs`, then `Pr[P] = Pr[Q]`. -/
theorem sampleProb_congr {n M : ℕ} {P Q : Sample n M → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ xs, P xs ↔ Q xs) :
    sampleProb P = sampleProb Q :=
  le_antisymm (sampleProb_mono fun xs h => (hPQ xs).mp h)
    (sampleProb_mono fun xs h => (hPQ xs).mpr h)

/-- Finite union bound on `Sample n M`. -/
theorem sampleProb_union_le {n M : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → Sample n M → Prop) [∀ k, DecidablePred (P k)]
    [DecidablePred (fun xs => ∃ k ∈ s, P k xs)] :
    sampleProb (fun xs => ∃ k ∈ s, P k xs) ≤ ∑ k ∈ s, sampleProb (P k) := by
  unfold sampleProb
  rw [← sampleExpect_finset_sum]
  refine sampleExpect_mono fun xs => ?_
  by_cases hex : ∃ k ∈ s, P k xs
  · simp only [hex, ↓reduceIte]
    obtain ⟨k₀, hk₀, hP₀⟩ := hex
    have hle : (if P k₀ xs then (1 : ℝ) else 0) ≤
        ∑ k ∈ s, (if P k xs then (1 : ℝ) else 0) :=
      Finset.single_le_sum (f := fun k => if P k xs then (1 : ℝ) else 0)
        (fun k _ => by split_ifs <;> norm_num) hk₀
    simpa [hP₀] using hle
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num

/-- Unbiasedness of empirical Fourier estimation: `𝔼[empFourier f S] = f̂(S)`. -/
theorem sampleExpect_empFourier {n M : ℕ} (hM : 0 < M) (f : BoolInput n → Bool)
    (S : Finset (Fin n)) :
    sampleExpect (empFourier f S : Sample n M → ℝ) = fourierCoeff (sgnFn f) S := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hfn : (empFourier f S : Sample n M → ℝ) =
      fun xs => (1 / (M : ℝ)) * ∑ m : Fin M, sgnFn f (xs m) * chi S (xs m) := by
    funext xs; unfold empFourier; ring
  rw [hfn, sampleExpect_const_mul, sampleExpect_finset_sum]
  have hterm : ∀ m : Fin M,
      sampleExpect (fun xs : Sample n M => sgnFn f (xs m) * chi S (xs m)) =
        fourierCoeff (sgnFn f) S := fun m =>
    sampleExpect_single m (fun x => sgnFn f x * chi S x)
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM_ne]

/-- Exact mean-squared error of empirical Fourier estimation:
`𝔼[(empFourier f S - f̂(S))²] = (1 - f̂(S)²) / M`. -/
theorem sampleExpect_empFourier_sq_err {n M : ℕ} (hM : 0 < M) (f : BoolInput n → Bool)
    (S : Finset (Fin n)) :
    sampleExpect (fun xs : Sample n M => (empFourier f S xs - fourierCoeff (sgnFn f) S) ^ 2) =
      (1 - (fourierCoeff (sgnFn f) S) ^ 2) / (M : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  let z : BoolInput n → ℝ := fun x => sgnFn f x * chi S x - fourierCoeff (sgnFn f) S
  have hz_mean : unifExpect z = 0 := by
    dsimp only [z]
    rw [unifExpect_sub, unifExpect_const]
    change fourierCoeff (sgnFn f) S - fourierCoeff (sgnFn f) S = 0
    ring
  have hz_sq : unifExpect (fun x => z x * z x) = 1 - (fourierCoeff (sgnFn f) S) ^ 2 := by
    have hexp : (fun x => z x * z x) =
        fun x => (1 : ℝ) - 2 * fourierCoeff (sgnFn f) S * (sgnFn f x * chi S x) +
          (fourierCoeff (sgnFn f) S) ^ 2 := by
      funext x
      dsimp only [z]
      have hsq : (sgnFn f x * chi S x) ^ 2 = 1 := by
        rw [mul_pow, sgnFn_sq, one_mul]
        have hchi : chi S x * chi S x = 1 := by
          rw [chi_mul_chi, symmDiff_self, Finset.bot_eq_empty, chi_empty]
        rw [sq, hchi]
      nlinarith
    rw [hexp, unifExpect_add, unifExpect_sub, unifExpect_const, unifExpect_const_mul,
      unifExpect_const]
    change 1 - 2 * fourierCoeff (sgnFn f) S * fourierCoeff (sgnFn f) S +
      (fourierCoeff (sgnFn f) S) ^ 2 = 1 - (fourierCoeff (sgnFn f) S) ^ 2
    ring
  have hdiff : ∀ xs : Sample n M,
      (empFourier f S xs - fourierCoeff (sgnFn f) S) ^ 2 =
        (1 / (M : ℝ) ^ 2) * ∑ m₁ : Fin M, ∑ m₂ : Fin M, z (xs m₁) * z (xs m₂) := by
    intro xs
    have hnum : empFourier f S xs - fourierCoeff (sgnFn f) S =
        (∑ m : Fin M, z (xs m)) / (M : ℝ) := by
      unfold empFourier
      dsimp only [z]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div]
      congr 1
      field_simp [hM_ne]
    rw [hnum, div_pow, sq, Finset.sum_mul_sum]
    ring
  have hfn :
      (fun xs : Sample n M => (empFourier f S xs - fourierCoeff (sgnFn f) S) ^ 2) =
        fun xs => (1 / (M : ℝ) ^ 2) * ∑ m₁ : Fin M, ∑ m₂ : Fin M, z (xs m₁) * z (xs m₂) :=
    funext hdiff
  rw [hfn, sampleExpect_const_mul, sampleExpect_finset_sum]
  have hinner : ∀ m₁ : Fin M,
      sampleExpect (fun xs : Sample n M => ∑ m₂ : Fin M, z (xs m₁) * z (xs m₂)) =
        1 - (fourierCoeff (sgnFn f) S) ^ 2 := by
    intro m₁
    rw [sampleExpect_finset_sum]
    rw [Finset.sum_eq_single m₁]
    · rw [sampleExpect_single m₁ (fun x => z x * z x), hz_sq]
    · intro m₂ _ hne
      rw [sampleExpect_pair_ne hne.symm z z, hz_mean, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ m₁) hm
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM_ne]

/-- Upper bound `𝔼[(empFourier f S - f̂(S))²] ≤ 1 / M`. -/
theorem sampleExpect_empFourier_sq_err_le {n M : ℕ} (hM : 0 < M) (f : BoolInput n → Bool)
    (S : Finset (Fin n)) :
    sampleExpect (fun xs : Sample n M => (empFourier f S xs - fourierCoeff (sgnFn f) S) ^ 2) ≤
      1 / (M : ℝ) := by
  rw [sampleExpect_empFourier_sq_err hM f S]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (fourierCoeff (sgnFn f) S)]) hM_pos.le

/-- Chebyshev failure bound for estimating a single Fourier coefficient within `η`:
`Pr[|empFourier f S - f̂(S)| ≥ η] ≤ 1 / (M · η²)`. -/
theorem chebyshev_empFourier {n M : ℕ} (hM : 0 < M) (f : BoolInput n → Bool)
    (S : Finset (Fin n)) {η : ℝ} (hη : 0 < η)
    [DecidablePred (fun xs : Sample n M => η ≤ |empFourier f S xs - fourierCoeff (sgnFn f) S|)] :
    sampleProb (fun xs : Sample n M => η ≤ |empFourier f S xs - fourierCoeff (sgnFn f) S|) ≤
      1 / ((M : ℝ) * η ^ 2) := by
  classical
  have heq :
      sampleProb (fun xs : Sample n M => η ≤ |empFourier f S xs - fourierCoeff (sgnFn f) S|) =
        sampleExpect (fun xs : Sample n M =>
          if η ^ 2 ≤ (empFourier f S xs - fourierCoeff (sgnFn f) S) ^ 2 then (1 : ℝ) else 0) := by
    unfold sampleProb
    congr 1; funext xs
    have hiff : η ≤ |empFourier f S xs - fourierCoeff (sgnFn f) S| ↔
        η ^ 2 ≤ (empFourier f S xs - fourierCoeff (sgnFn f) S) ^ 2 := by
      rw [← sq_abs (empFourier f S xs - fourierCoeff (sgnFn f) S)]
      constructor
      · intro h; nlinarith [abs_nonneg (empFourier f S xs - fourierCoeff (sgnFn f) S)]
      · intro h; nlinarith [abs_nonneg (empFourier f S xs - fourierCoeff (sgnFn f) S)]
    by_cases h : η ≤ |empFourier f S xs - fourierCoeff (sgnFn f) S|
    · simp only [h, hiff.mp h, ↓reduceIte]
    · simp only [h, mt hiff.mpr h, ↓reduceIte]
  rw [heq]
  have hmark := sampleProb_markov
    (Φ := fun xs : Sample n M => (empFourier f S xs - fourierCoeff (sgnFn f) S) ^ 2)
    (fun _ => sq_nonneg _) (sq_pos_of_pos hη)
  unfold sampleProb at hmark
  calc _ ≤ sampleExpect (fun xs : Sample n M =>
            (empFourier f S xs - fourierCoeff (sgnFn f) S) ^ 2) / η ^ 2 := hmark
    _ ≤ (1 / (M : ℝ)) / η ^ 2 :=
        div_le_div_of_nonneg_right (sampleExpect_empFourier_sq_err_le hM f S) (sq_nonneg η)
    _ = 1 / ((M : ℝ) * η ^ 2) := by rw [div_div]

/-- **Simultaneous Monotone Coordinate-Influence Estimation:**
For any monotone `f`, `η > 0`, `δ > 0`, and `M ≥ n / (η² δ)` (`M > 0`), with probability at least
`1 - δ` over `xs : Sample n M`, every coordinate `i : Fin n` satisfies
`|empFourier f {i} xs - coordInf f i| < η`. -/
theorem simultaneous_deg1_estimation {n M : ℕ} (hM : 0 < M) {f : BoolInput n → Bool}
    (hmono : IsMonotone f) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hM_ge : (n : ℝ) / (η ^ 2 * δ) ≤ (M : ℝ)) :
    1 - δ ≤ sampleProb (fun xs : Sample n M =>
      ∀ i : Fin n, |empFourier f {i} xs - coordInf f i| < η) := by
  classical
  have hbad_iff : ∀ xs : Sample n M,
      (¬ ∀ i : Fin n, |empFourier f {i} xs - coordInf f i| < η) ↔
        (∃ i ∈ (Finset.univ : Finset (Fin n)), η ≤ |empFourier f {i} xs - coordInf f i|) := by
    intro xs; simp [not_lt]
  have hcompl := sampleProb_not (fun xs : Sample n M =>
    ∀ i : Fin n, |empFourier f {i} xs - coordInf f i| < η)
  have hbad_eq :
      sampleProb (fun xs : Sample n M =>
        ¬ ∀ i : Fin n, |empFourier f {i} xs - coordInf f i| < η) =
        sampleProb (fun xs : Sample n M =>
          ∃ i ∈ (Finset.univ : Finset (Fin n)), η ≤ |empFourier f {i} xs - coordInf f i|) :=
    sampleProb_congr hbad_iff
  have hunion := sampleProb_union_le (Finset.univ : Finset (Fin n))
    (fun i (xs : Sample n M) => η ≤ |empFourier f {i} xs - coordInf f i|)
  have hbound :
      ∑ i : Fin n, sampleProb (fun xs : Sample n M => η ≤ |empFourier f {i} xs - coordInf f i|) ≤
        δ := by
    calc ∑ i : Fin n, sampleProb (fun xs : Sample n M =>
            η ≤ |empFourier f {i} xs - coordInf f i|)
        ≤ ∑ _i : Fin n, (1 / ((M : ℝ) * η ^ 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hci := coordInf_eq_fourier_singleton_of_monotone hmono i
          simpa only [hci] using chebyshev_empFourier hM f {i} hη
      _ = (n : ℝ) / ((M : ℝ) * η ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ δ := by
          have hpos : (0 : ℝ) < (M : ℝ) * η ^ 2 := mul_pos (by exact_mod_cast hM) (sq_pos_of_pos hη)
          rw [div_le_iff₀ hpos]
          have hden : 0 < η ^ 2 * δ := mul_pos (sq_pos_of_pos hη) hδ
          have hmul : (n : ℝ) ≤ (M : ℝ) * (η ^ 2 * δ) := by rwa [div_le_iff₀ hden] at hM_ge
          linarith
  linarith

/-! ## Section 2: Algorithm A — Low-Degree Uniform-Distribution Fourier Learner -/

/-- Empirical Fourier hypothesis supported on coefficient family `𝒞`. -/
noncomputable def empHyp {n M : ℕ} (f : BoolInput n → Bool)
    (𝒞 : Finset (Finset (Fin n))) (xs : Sample n M) (x : BoolInput n) : ℝ :=
  ∑ S ∈ 𝒞, empFourier f S xs * chi S x

/-- Expected `L₂²` error of `empHyp f 𝒞 xs` is bounded by the Fourier tail outside `𝒞` plus
`|𝒞| / M`. -/
theorem empHyp_expected_l2_err {n M : ℕ} (hM : 0 < M) (f : BoolInput n → Bool)
    (𝒞 : Finset (Finset (Fin n))) :
    sampleExpect (fun xs : Sample n M =>
      unifExpect (fun x => (sgnFn f x - empHyp f 𝒞 xs x) ^ 2)) ≤
      (∑ S ∈ Finset.univ \ 𝒞, (fourierCoeff (sgnFn f) S) ^ 2) + (𝒞.card : ℝ) / (M : ℝ) := by
  have hdecomp : ∀ xs : Sample n M,
      unifExpect (fun x => (sgnFn f x - empHyp f 𝒞 xs x) ^ 2) =
        (∑ S ∈ Finset.univ \ 𝒞, (fourierCoeff (sgnFn f) S) ^ 2) +
          ∑ S ∈ 𝒞, (empFourier f S xs - fourierCoeff (sgnFn f) S) ^ 2 := by
    intro xs
    unfold empHyp
    rw [fourier_approx_l2_err]
    congr 1
    refine Finset.sum_congr rfl fun S _ => by ring
  simp_rw [hdecomp]
  rw [sampleExpect_add, sampleExpect_const, sampleExpect_finset_sum]
  refine add_le_add (le_refl _) ?_
  calc ∑ S ∈ 𝒞, sampleExpect (fun xs : Sample n M =>
          (empFourier f S xs - fourierCoeff (sgnFn f) S) ^ 2)
      ≤ ∑ _S ∈ 𝒞, (1 / (M : ℝ)) :=
        Finset.sum_le_sum fun S _ => sampleExpect_empFourier_sq_err_le hM f S
    _ = (𝒞.card : ℝ) / (M : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Generic Empirical Fourier PAC Bound:**
For any Boolean function `f`, coefficient family `𝒞`, `ε > 0`, `δ > 0`, and sample size
`M ≥ 2 |𝒞| / (ε δ)` (`M > 0`), with probability at least `1 - δ` over `xs : Sample n M`,
the empirical hypothesis `empHyp f 𝒞 xs` has `L₂²` error (and sign disagreement) at most
`tail(f, 𝒞) + ε / 2`. -/
theorem empHyp_pac_bound {n M : ℕ} (hM : 0 < M) (f : BoolInput n → Bool)
    (𝒞 : Finset (Finset (Fin n))) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hM_ge : 2 * (𝒞.card : ℝ) / (ε * δ) ≤ (M : ℝ)) :
    1 - δ ≤ sampleProb (fun xs : Sample n M =>
      unifExpect (fun x => (sgnFn f x - empHyp f 𝒞 xs x) ^ 2) ≤
        (∑ S ∈ Finset.univ \ 𝒞, (fourierCoeff (sgnFn f) S) ^ 2) + ε / 2 ∧
      disagreeProb f (signHyp (empHyp f 𝒞 xs)) ≤
        (∑ S ∈ Finset.univ \ 𝒞, (fourierCoeff (sgnFn f) S) ^ 2) + ε / 2) := by
  classical
  let V : Sample n M → ℝ := fun xs =>
    ∑ S ∈ 𝒞, (empFourier f S xs - fourierCoeff (sgnFn f) S) ^ 2
  have hV_nn : ∀ xs, 0 ≤ V xs := fun xs => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV_exp : sampleExpect V ≤ (𝒞.card : ℝ) / (M : ℝ) := by
    dsimp only [V]
    rw [sampleExpect_finset_sum]
    calc ∑ S ∈ 𝒞, sampleExpect (fun xs : Sample n M =>
            (empFourier f S xs - fourierCoeff (sgnFn f) S) ^ 2)
        ≤ ∑ _S ∈ 𝒞, (1 / (M : ℝ)) :=
          Finset.sum_le_sum fun S _ => sampleExpect_empFourier_sq_err_le hM f S
      _ = (𝒞.card : ℝ) / (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbad : sampleProb (fun xs => ε / 2 < V xs) ≤ δ := by
    have hmark := sampleProb_markov_lt hV_nn (half_pos hε)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    calc sampleProb (fun xs => ε / 2 < V xs)
        ≤ sampleExpect V / (ε / 2) := hmark
      _ ≤ ((𝒞.card : ℝ) / (M : ℝ)) / (ε / 2) :=
          div_le_div_of_nonneg_right hV_exp (half_pos hε).le
      _ = 2 * (𝒞.card : ℝ) / ((M : ℝ) * ε) := by field_simp [hM_pos.ne', hε.ne']
      _ ≤ δ := by
          rw [div_le_iff₀ (mul_pos hM_pos hε)]
          have hmul : 2 * (𝒞.card : ℝ) ≤ (M : ℝ) * (ε * δ) := by
            rwa [div_le_iff₀ (mul_pos hε hδ)] at hM_ge
          linarith
  have hgood_prob : 1 - δ ≤ sampleProb (fun xs => ¬ (ε / 2 < V xs)) := by
    rw [sampleProb_not]; linarith
  refine le_trans hgood_prob (sampleProb_mono fun xs hok => ?_)
  have hVle : V xs ≤ ε / 2 := le_of_not_gt hok
  have hl2 :
      unifExpect (fun x => (sgnFn f x - empHyp f 𝒞 xs x) ^ 2) ≤
        (∑ S ∈ Finset.univ \ 𝒞, (fourierCoeff (sgnFn f) S) ^ 2) + ε / 2 := by
    unfold empHyp
    rw [fourier_approx_l2_err]
    have hsym : ∑ S ∈ 𝒞, (fourierCoeff (sgnFn f) S - empFourier f S xs) ^ 2 = V xs := by
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hsym]; linarith
  exact ⟨hl2, le_trans (disagreeProb_signHyp_le_l2_sq _ _) hl2⟩

/-- Cardinality bound on low-degree subsets: `|degLeSet n d| ≤ (n + 1) ^ d`. -/
theorem degLeSet_card_le (n d : ℕ) : (degLeSet n d).card ≤ (n + 1) ^ d := by
  induction d with
  | zero =>
    have h0 : degLeSet n 0 = {∅} := by
      ext S; simp [degLeSet]
    rw [h0]; simp
  | succ d ih =>
    have hsub : degLeSet n (d + 1) ⊆
        degLeSet n d ∪ (Finset.univ : Finset (Fin n)).biUnion
          (fun i => (degLeSet n d).image (insert i)) := by
      intro S hS
      simp only [degLeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      by_cases hle : S.card ≤ d
      · exact Finset.mem_union_left _ (by simp [degLeSet, hle])
      · have hpos : 0 < S.card := by omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
        refine Finset.mem_image.mpr ⟨S.erase i, ?_, Finset.insert_erase hi⟩
        simp only [degLeSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcard := Finset.card_erase_of_mem hi
        omega
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (degLeSet n d)
      ((Finset.univ : Finset (Fin n)).biUnion (fun i => (degLeSet n d).image (insert i)))
    have hc3 :
        ((Finset.univ : Finset (Fin n)).biUnion (fun i => (degLeSet n d).image (insert i))).card ≤
          n * (degLeSet n d).card := by
      calc _ ≤ ∑ i : Fin n, ((degLeSet n d).image (insert i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin n, (degLeSet n d).card :=
            Finset.sum_le_sum fun i _ => Finset.card_image_le
        _ = n * (degLeSet n d).card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc (degLeSet n (d + 1)).card
        ≤ (degLeSet n d).card + n * (degLeSet n d).card := by omega
      _ = (degLeSet n d).card * (n + 1) := by ring
      _ ≤ (n + 1) ^ d * (n + 1) := Nat.mul_le_mul_right (n + 1) ih
      _ = (n + 1) ^ (d + 1) := by rw [Nat.pow_succ]

/-- **Algorithm A (OS07 Uniform-Distribution Low-Degree Fourier Learner, `√(log₂ s)` Cutoff):**
For any monotone decision tree `T : DecTree n`, `ε > 0`, `δ > 0`, setting
`d = max 1 ⌈2 √(log₂ s) / ε⌉`, any uniform sample of size `M ≥ 2 |degLeSet n d| / (ε δ)`
(where `|degLeSet n d| ≤ (n + 1)^d`) produces a sign-Fourier hypothesis with uniform classification
error at most `ε` with probability at least `1 - δ`. -/
theorem os07_low_degree_fourier_learner {n M : ℕ} (hM : 0 < M) (T : DecTree n)
    (hmono : IsMonotone T.eval) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hM_ge :
      2 * ((degLeSet n (max 1 (Nat.ceil (2 * Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) / ε)))).card
        : ℝ) / (ε * δ) ≤ (M : ℝ)) :
    let d := max 1 (Nat.ceil (2 * Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) / ε))
    (degLeSet n d).card ≤ (n + 1) ^ d ∧
    1 - δ ≤ sampleProb (fun xs : Sample n M =>
      disagreeProb T.eval (signHyp (empHyp T.eval (degLeSet n d) xs)) ≤ ε) := by
  classical
  intro d
  refine ⟨degLeSet_card_le n d, ?_⟩
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hd_ge : Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) / (ε / 2) ≤ (d : ℝ) := by
    have h1 : 2 * Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) / ε ≤
        (Nat.ceil (2 * Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) / ε) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_max_right 1 _
    have heq : Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) / (ε / 2) =
        2 * Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) / ε := by ring
    linarith
  have htail :
      ∑ S ∈ Finset.univ \ degLeSet n d, (fourierCoeff (sgnFn T.eval) S) ^ 2 ≤ ε / 2 := by
    have happrox := (os07_monotone_dt_low_degree_approx_log2 T hmono (half_pos hε) hd_pos hd_ge).1
    rwa [fourierTrunc_l2_err] at happrox
  have hpac := empHyp_pac_bound hM T.eval (degLeSet n d) hε hδ hM_ge
  refine le_trans hpac (sampleProb_mono fun xs h => by linarith [h.2])

/-- **Algorithm A Variant (`√s` Cutoff):**
Using the `I(T) ≤ √s` bound directly with `d = max 1 ⌈2 √s / ε⌉` yields the corresponding
`O((n + 1)^d / (ε δ))` uniform-distribution PAC learner. -/
theorem os07_low_degree_fourier_learner_sqrt_size {n M : ℕ} (hM : 0 < M) (T : DecTree n)
    (hmono : IsMonotone T.eval) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hM_ge :
      2 * ((degLeSet n (max 1 (Nat.ceil (2 * Real.sqrt (T.leafSize : ℝ) / ε)))).card : ℝ) /
        (ε * δ) ≤ (M : ℝ)) :
    let d := max 1 (Nat.ceil (2 * Real.sqrt (T.leafSize : ℝ) / ε))
    (degLeSet n d).card ≤ (n + 1) ^ d ∧
    1 - δ ≤ sampleProb (fun xs : Sample n M =>
      disagreeProb T.eval (signHyp (empHyp T.eval (degLeSet n d) xs)) ≤ ε) := by
  classical
  intro d
  refine ⟨degLeSet_card_le n d, ?_⟩
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hd_ge : Real.sqrt (T.leafSize : ℝ) / (ε / 2) ≤ (d : ℝ) := by
    have h1 : 2 * Real.sqrt (T.leafSize : ℝ) / ε ≤
        (Nat.ceil (2 * Real.sqrt (T.leafSize : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * Real.sqrt (T.leafSize : ℝ) / ε) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_max_right 1 _
    have heq : Real.sqrt (T.leafSize : ℝ) / (ε / 2) = 2 * Real.sqrt (T.leafSize : ℝ) / ε := by
      ring
    linarith
  have htail :
      ∑ S ∈ Finset.univ \ degLeSet n d, (fourierCoeff (sgnFn T.eval) S) ^ 2 ≤ ε / 2 := by
    have happrox :=
      (os07_monotone_dt_low_degree_approx_sqrt_size T hmono (half_pos hε) hd_pos hd_ge).1
    rwa [fourierTrunc_l2_err] at happrox
  have hpac := empHyp_pac_bound hM T.eval (degLeSet n d) hε hδ hM_ge
  refine le_trans hpac (sampleProb_mono fun xs h => by linarith [h.2])

/-! ## Section 3: Algorithm B — Top-Down OSSS-Guided Monotone Decision-Tree Learner -/

/-- Unlabeled decision-tree skeleton used by the top-down splitting learner. -/
inductive SplitTree (n : ℕ) : Type
  -- A leaf waiting to be labeled by majority or split further.
  | leaf : SplitTree n
  -- An internal split on coordinate `i` with `false`-branch `t0` and `true`-branch `t1`.
  | node (i : Fin n) (t0 t1 : SplitTree n) : SplitTree n
  deriving DecidableEq, Repr

/-- Number of leaves of a `SplitTree`. -/
def SplitTree.leafCount {n : ℕ} : SplitTree n → ℕ
  | .leaf => 1
  | .node _ t0 t1 => t0.leafCount + t1.leafCount

/-- Predicate stating that coordinate `i` does not appear anywhere in `SplitTree`. -/
def SplitTree.NotQueries {n : ℕ} (i : Fin n) : SplitTree n → Prop
  | .leaf => True
  | .node j t0 t1 => j ≠ i ∧ t0.NotQueries i ∧ t1.NotQueries i

/-- Predicate stating that no coordinate is split twice along any root-to-leaf path. -/
def SplitTree.NoRepeat {n : ℕ} : SplitTree n → Prop
  | .leaf => True
  | .node i t0 t1 => t0.NotQueries i ∧ t1.NotQueries i ∧ t0.NoRepeat ∧ t1.NoRepeat

/-- Convert a `SplitTree` into a majority-labeled `DecTree` for target function `f`. -/
noncomputable def SplitTree.toDecTree {n : ℕ} : SplitTree n → (BoolInput n → Bool) → DecTree n
  | .leaf, f => .leaf (decide (1 / 2 ≤ acceptProb f))
  | .node i t0 t1, f =>
    .branch i (t0.toDecTree (restrictFn f i false)) (t1.toDecTree (restrictFn f i true))

/-- Leaf-averaged conditional Boolean variance `∑_ℓ 2^{-d(ℓ)} Var(f|_ℓ)` of `f` on `H`. -/
noncomputable def SplitTree.condVar {n : ℕ} : SplitTree n → (BoolInput n → Bool) → ℝ
  | .leaf, f => variance (sgnFn f)
  | .node i t0 t1, f =>
    (t0.condVar (restrictFn f i false) + t1.condVar (restrictFn f i true)) / 2

/-- One full-level top-down expansion round: splits every non-constant leaf (`0 < Var(f|_ℓ)`) on
the coordinate selected by `choose`, leaving already-constant leaves untouched. -/
noncomputable def SplitTree.expandRound {n : ℕ} (choose : (BoolInput n → Bool) → Fin n) :
    SplitTree n → (BoolInput n → Bool) → SplitTree n
  | .leaf, f => if 0 < variance (sgnFn f) then .node (choose f) .leaf .leaf else .leaf
  | .node i t0 t1, f =>
    .node i (t0.expandRound choose (restrictFn f i false))
      (t1.expandRound choose (restrictFn f i true))

/-- Run `r` rounds of top-down expansion starting from a single leaf. -/
noncomputable def SplitTree.runRounds {n : ℕ} (choose : (BoolInput n → Bool) → Fin n)
    (f : BoolInput n → Bool) : ℕ → SplitTree n
  | 0 => .leaf
  | r + 1 => (SplitTree.runRounds choose f r).expandRound choose f

/-- `toDecTree` preserves `NotQueries i`. -/
theorem SplitTree.toDecTree_notQueries {n : ℕ} {i : Fin n} :
    ∀ {H : SplitTree n}, H.NotQueries i → ∀ f, (H.toDecTree f).NotQueries i
  | .leaf, _, _ => trivial
  | .node _ t0 t1, ⟨hji, h0, h1⟩, _ =>
      ⟨hji, t0.toDecTree_notQueries h0 _, t1.toDecTree_notQueries h1 _⟩

/-- `toDecTree` preserves leaf count (`(H.toDecTree f).leafSize = H.leafCount`). -/
theorem SplitTree.toDecTree_leafSize {n : ℕ} :
    ∀ (H : SplitTree n) (f : BoolInput n → Bool), (H.toDecTree f).leafSize = H.leafCount
  | .leaf, _ => rfl
  | .node _ t0 t1, f => by
      simp only [SplitTree.toDecTree, DecTree.leafSize, SplitTree.leafCount]
      rw [t0.toDecTree_leafSize, t1.toDecTree_leafSize]

/-- Conditional variance is always nonnegative. -/
theorem SplitTree.condVar_nonneg {n : ℕ} :
    ∀ (H : SplitTree n) (f : BoolInput n → Bool), 0 ≤ H.condVar f
  | .leaf, f => variance_nonneg _
  | .node i t0 t1, f => by
      simp only [SplitTree.condVar]
      have h0 := t0.condVar_nonneg (restrictFn f i false)
      have h1 := t1.condVar_nonneg (restrictFn f i true)
      linarith

/-- One expansion round at most doubles the leaf count. -/
theorem SplitTree.expandRound_leafCount_le {n : ℕ} (choose : (BoolInput n → Bool) → Fin n) :
    ∀ (H : SplitTree n) (f : BoolInput n → Bool),
      (H.expandRound choose f).leafCount ≤ 2 * H.leafCount
  | .leaf, f => by
      simp only [SplitTree.expandRound, SplitTree.leafCount]
      split_ifs <;> simp [SplitTree.leafCount]
  | .node i t0 t1, f => by
      simp only [SplitTree.expandRound, SplitTree.leafCount]
      have h0 := t0.expandRound_leafCount_le choose (restrictFn f i false)
      have h1 := t1.expandRound_leafCount_le choose (restrictFn f i true)
      omega

/-- After `r` rounds, `SplitTree.runRounds` has at most `2 ^ r` leaves. -/
theorem SplitTree.runRounds_leafCount_le {n : ℕ} (choose : (BoolInput n → Bool) → Fin n)
    (f : BoolInput n → Bool) (r : ℕ) :
    (SplitTree.runRounds choose f r).leafCount ≤ 2 ^ r := by
  induction r with
  | zero => exact Nat.le_refl 1
  | succ r ih =>
    simp only [SplitTree.runRounds]
    calc ((SplitTree.runRounds choose f r).expandRound choose f).leafCount
        ≤ 2 * (SplitTree.runRounds choose f r).leafCount :=
          SplitTree.expandRound_leafCount_le choose _ _
      _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Majority-labeled `NoRepeat` split tree has classification error at most half its conditional
variance: `Pr_x[f(x) ≠ (H.toDecTree f).eval x] ≤ H.condVar f / 2`. -/
theorem SplitTree.disagreeProb_toDecTree_le_half_condVar {n : ℕ} :
    ∀ {H : SplitTree n}, H.NoRepeat → ∀ f : BoolInput n → Bool,
      disagreeProb f (H.toDecTree f).eval ≤ H.condVar f / 2
  | .leaf, _, f => by
      simp only [SplitTree.condVar, variance_sgnFn_eq]
      set p := acceptProb f
      have hp0 : 0 ≤ p := acceptProb_nonneg f
      have hp1 : p ≤ 1 := acceptProb_le_one f
      by_cases hhalf : 1 / 2 ≤ p
      · have herr : disagreeProb f (SplitTree.leaf.toDecTree f).eval = 1 - p := by
          unfold disagreeProb SplitTree.toDecTree DecTree.eval
          have hfn :
              (fun x : BoolInput n => if f x ≠ decide (1 / 2 ≤ acceptProb f) then (1 : ℝ) else 0) =
                fun x => (1 : ℝ) - (if f x then (1 : ℝ) else 0) := by
            funext x
            have hdec : decide (1 / 2 ≤ acceptProb f) = true := decide_eq_true hhalf
            rw [hdec]
            cases f x <;> norm_num
          rw [hfn, unifExpect_sub, unifExpect_const]; rfl
        rw [herr]; nlinarith
      · have herr : disagreeProb f (SplitTree.leaf.toDecTree f).eval = p := by
          unfold disagreeProb SplitTree.toDecTree DecTree.eval
          have hfn :
              (fun x : BoolInput n => if f x ≠ decide (1 / 2 ≤ acceptProb f) then (1 : ℝ) else 0) =
                fun x => if f x then (1 : ℝ) else 0 := by
            funext x
            have hdec : decide (1 / 2 ≤ acceptProb f) = false := decide_eq_false hhalf
            rw [hdec]
            cases f x <;> norm_num
          rw [hfn]; rfl
        rw [herr]; nlinarith
  | .node i t0 t1, ⟨h0, h1, hr0, hr1⟩, f => by
      simp only [SplitTree.condVar]
      have hcond :
          disagreeProb f ((SplitTree.node i t0 t1).toDecTree f).eval =
            (disagreeProb (restrictFn f i false) (t0.toDecTree (restrictFn f i false)).eval +
             disagreeProb (restrictFn f i true) (t1.toDecTree (restrictFn f i true)).eval) / 2 := by
        unfold disagreeProb
        rw [unifExpect_cond _ i]
        congr 1; congr 1
        · congr 1; funext x
          have hn0 := t0.toDecTree_notQueries h0 (restrictFn f i false)
          simp only [SplitTree.toDecTree, DecTree.eval, setBit_self, Bool.false_eq_true, ↓reduceIte,
            DecTree.eval_setBit_of_notQueries hn0, restrictFn]
          rfl
        · congr 1; funext x
          have hn1 := t1.toDecTree_notQueries h1 (restrictFn f i true)
          simp only [SplitTree.toDecTree, DecTree.eval, setBit_self, ↓reduceIte,
            DecTree.eval_setBit_of_notQueries hn1, restrictFn]
          rfl
      rw [hcond]
      have ih0 := SplitTree.disagreeProb_toDecTree_le_half_condVar hr0 (restrictFn f i false)
      have ih1 := SplitTree.disagreeProb_toDecTree_le_half_condVar hr1 (restrictFn f i true)
      linarith

/-- If `choose` always selects a coordinate with positive influence whenever `0 < Var(g)`, then
`expandRound` preserves `NotQueries k` for any coordinate `k` on which `f` does not depend. -/
theorem SplitTree.expandRound_notQueries {n : ℕ} {choose : (BoolInput n → Bool) → Fin n}
    (hpos : ∀ g : BoolInput n → Bool, 0 < variance (sgnFn g) → 0 < coordInf g (choose g))
    {k : Fin n} :
    ∀ {H : SplitTree n} {f : BoolInput n → Bool},
      H.NotQueries k → (∀ x, f (flipBit x k) = f x) →
        (H.expandRound choose f).NotQueries k
  | .leaf, f, _, hind => by
      simp only [SplitTree.expandRound]
      split_ifs with hv
      · refine ⟨?_, trivial, trivial⟩
        intro heq
        have hzero : coordInf f (choose f) = 0 := by
          rw [heq]; exact coordInf_eq_zero_of_indep hind
        linarith [hpos f hv]
      · trivial
  | .node i t0 t1, f, ⟨hik, h0, h1⟩, hind => by
      simp only [SplitTree.expandRound, SplitTree.NotQueries]
      refine ⟨hik, ?_, ?_⟩
      · exact SplitTree.expandRound_notQueries hpos h0 fun x => by
          dsimp only [restrictFn]
          rw [setBit_flipBit_comm x hik false, hind]
      · exact SplitTree.expandRound_notQueries hpos h1 fun x => by
          dsimp only [restrictFn]
          rw [setBit_flipBit_comm x hik true, hind]

/-- If `choose` always selects a positive-influence coordinate on non-constant subfunctions,
then `expandRound` preserves `NoRepeat`. -/
theorem SplitTree.expandRound_noRepeat {n : ℕ} {choose : (BoolInput n → Bool) → Fin n}
    (hpos : ∀ g : BoolInput n → Bool, 0 < variance (sgnFn g) → 0 < coordInf g (choose g)) :
    ∀ {H : SplitTree n} {f : BoolInput n → Bool}, H.NoRepeat → (H.expandRound choose f).NoRepeat
  | .leaf, f, _ => by
      simp only [SplitTree.expandRound]
      split_ifs <;> simp [SplitTree.NoRepeat, SplitTree.NotQueries]
  | .node i t0 t1, f, ⟨h0, h1, hr0, hr1⟩ => by
      simp only [SplitTree.expandRound, SplitTree.NoRepeat]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact SplitTree.expandRound_notQueries hpos h0 fun x => by simp [restrictFn]
      · exact SplitTree.expandRound_notQueries hpos h1 fun x => by simp [restrictFn]
      · exact SplitTree.expandRound_noRepeat hpos hr0
      · exact SplitTree.expandRound_noRepeat hpos hr1

/-- Every round of `SplitTree.runRounds` maintains `NoRepeat` under positive-influence selection. -/
theorem SplitTree.runRounds_noRepeat {n : ℕ} {choose : (BoolInput n → Bool) → Fin n}
    (hpos : ∀ g : BoolInput n → Bool, 0 < variance (sgnFn g) → 0 < coordInf g (choose g))
    (f : BoolInput n → Bool) (r : ℕ) :
    (SplitTree.runRounds choose f r).NoRepeat := by
  induction r with
  | zero => trivial
  | succ r ih => exact SplitTree.expandRound_noRepeat hpos ih

/-- **Single-Round Conditional Variance Decay for Monotone Decision Trees:**
If `T` is a monotone decision tree of leaf size at most `s`, and `choose` selects on every
monotone subfunction computable by a size-`≤ s` tree a coordinate with
`Inf_{choose g}(g) ≥ γ * Var(sgnFn g)`, then one round of `expandRound` reduces `condVar` by at
least `γ² · (condVar)²`. -/
theorem SplitTree.expandRound_condVar_le {n : ℕ} {s : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {choose : (BoolInput n → Bool) → Fin n}
    (hchoose : ∀ T' : DecTree n, IsMonotone T'.eval → T'.leafSize ≤ s →
      γ * variance (sgnFn T'.eval) ≤ coordInf T'.eval (choose T'.eval)) :
    ∀ (H : SplitTree n) (T : DecTree n), IsMonotone T.eval → T.leafSize ≤ s →
      (H.expandRound choose T.eval).condVar T.eval ≤
        H.condVar T.eval - γ ^ 2 * (H.condVar T.eval) ^ 2
  | .leaf, T, hmono, hsz => by
      simp only [SplitTree.expandRound, SplitTree.condVar]
      split_ifs with hv
      · simp only [SplitTree.condVar]
        have hdrop := monotone_split_variance_drop hmono (choose T.eval)
        have hinf := hchoose T hmono hsz
        have hsq : γ ^ 2 * (variance (sgnFn T.eval)) ^ 2 ≤ (coordInf T.eval (choose T.eval)) ^ 2 := by
          have hnn : 0 ≤ γ * variance (sgnFn T.eval) := mul_nonneg hγ (variance_nonneg _)
          nlinarith [coordInf_nonneg T.eval (choose T.eval)]
        linarith
      · simp only [SplitTree.condVar]
        have hzero : variance (sgnFn T.eval) = 0 := le_antisymm (le_of_not_gt hv) (variance_nonneg _)
        rw [hzero]; norm_num
  | .node i t0 t1, T, hmono, hsz => by
      let T0 := T.restrictTree i false
      let T1 := T.restrictTree i true
      have he0 : T0.eval = restrictFn T.eval i false := funext (T.restrictTree_eval i false)
      have he1 : T1.eval = restrictFn T.eval i true := funext (T.restrictTree_eval i true)
      have hm0 : IsMonotone T0.eval := by rw [he0]; exact isMonotone_restrictFn hmono i false
      have hm1 : IsMonotone T1.eval := by rw [he1]; exact isMonotone_restrictFn hmono i true
      have hs0 : T0.leafSize ≤ s := le_trans (T.restrictTree_leafSize_le i false) hsz
      have hs1 : T1.leafSize ≤ s := le_trans (T.restrictTree_leafSize_le i true) hsz
      have ih0 := SplitTree.expandRound_condVar_le hγ hchoose t0 T0 hm0 hs0
      have ih1 := SplitTree.expandRound_condVar_le hγ hchoose t1 T1 hm1 hs1
      rw [he0] at ih0
      rw [he1] at ih1
      simp only [SplitTree.expandRound, SplitTree.condVar]
      set v0 := t0.condVar (restrictFn T.eval i false)
      set v1 := t1.condVar (restrictFn T.eval i true)
      have hconv : ((v0 + v1) / 2) ^ 2 ≤ (v0 ^ 2 + v1 ^ 2) / 2 := by
        nlinarith [sq_nonneg (v0 - v1)]
      have hγsq : 0 ≤ γ ^ 2 := sq_nonneg γ
      nlinarith

/-- **Exact Reciprocal Variance Decay Recurrence:**
If `Φ 0 ≤ 1`, `∀ r, 0 ≤ Φ r`, and `∀ r, Φ (r + 1) ≤ Φ r - Φ r ^ 2 / C` with `0 < C`, then
`Φ r ≤ C / (C + r)` for every `r : ℕ`. -/
theorem reciprocal_variance_decay {Φ : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (h0 : Φ 0 ≤ 1) (hnn : ∀ r, 0 ≤ Φ r)
    (hstep : ∀ r, Φ (r + 1) ≤ Φ r - (Φ r) ^ 2 / C) :
    ∀ r : ℕ, Φ r ≤ C / (C + (r : ℝ)) := by
  intro r
  induction r with
  | zero =>
    simp only [Nat.cast_zero, add_zero, div_self hC.ne']
    exact h0
  | succ r ih =>
    have hden0 : 0 < C + (r : ℝ) := by positivity
    have hden1 : 0 < C + ((r + 1 : ℕ) : ℝ) := by positivity
    by_cases hpos : 0 < Φ (r + 1)
    · have hle : Φ (r + 1) ≤ Φ r := by
        have hsq : 0 ≤ (Φ r) ^ 2 / C := div_nonneg (sq_nonneg _) hC.le
        linarith [hstep r]
      have hpos_r : 0 < Φ r := lt_of_lt_of_le hpos hle
      have hrec0 : (C + (r : ℝ)) / C ≤ 1 / Φ r := by
        rw [div_le_div_iff₀ hC hpos_r, one_mul]
        have := (le_div_iff₀ hden0).mp ih
        linarith
      have hdiff : 1 / Φ (r + 1) - 1 / Φ r ≥ 1 / C := by
        have hsub : Φ r - Φ (r + 1) ≥ (Φ r) ^ 2 / C := by linarith [hstep r]
        have hmul : (Φ r - Φ (r + 1)) * C ≥ (Φ r) ^ 2 := by
          have := (div_le_iff₀ hC).mp hsub
          linarith
        have hprod : Φ r * Φ (r + 1) ≤ (Φ r) ^ 2 := by nlinarith
        have hfrac : 1 / Φ (r + 1) - 1 / Φ r = (Φ r - Φ (r + 1)) / (Φ (r + 1) * Φ r) := by
          field_simp [hpos.ne', hpos_r.ne']
        rw [ge_iff_le, hfrac, div_le_div_iff₀ hC (mul_pos hpos hpos_r)]
        nlinarith
      have hrec1 : (C + ((r + 1 : ℕ) : ℝ)) / C ≤ 1 / Φ (r + 1) := by
        push_cast
        have heq : (C + ((r : ℝ) + 1)) / C = (C + (r : ℝ)) / C + 1 / C := by ring
        linarith
      rw [le_div_iff₀ hden1]
      have hmul1 : (C + ((r + 1 : ℕ) : ℝ)) * Φ (r + 1) ≤ C := by
        have := (div_le_div_iff₀ hC hpos).mp hrec1
        linarith
      linarith
    · have hzero : Φ (r + 1) = 0 := le_antisymm (le_of_not_gt hpos) (hnn (r + 1))
      rw [hzero]
      exact div_nonneg hC.le hden1.le

/-- **Algorithm B (OS07 Top-Down OSSS-Guided Monotone DT Learner):**
Given any monotone decision tree `T` on `n > 0` variables of size `s ≥ 2`, and any splitting oracle
`choose` returning an `α`-approximate high-influence variable (`0 < α`, achievable with `α = 1`
via exact max influence by `os07_monotone_exists_large_deg1_fourier`), running `r` full-level
rounds produces a `NoRepeat` decision tree with at most `2 ^ r` leaves and classification error
at most `C / (2 * (C + r))` where `C = (log₂ s / α)²` — hence error `≤ ε` whenever
`r ≥ C / (2 ε)`. -/
theorem os07_top_down_monotone_dt_learner {n : ℕ} (T : DecTree n) (hmono : IsMonotone T.eval)
    (hs : 2 ≤ T.leafSize) {α : ℝ} (hα : 0 < α)
    (choose : (BoolInput n → Bool) → Fin n)
    (hchoose : ∀ T' : DecTree n, IsMonotone T'.eval → T'.leafSize ≤ T.leafSize →
      α * (variance (sgnFn T'.eval) / Real.logb 2 (T.leafSize : ℝ)) ≤
        coordInf T'.eval (choose T'.eval))
    (hpos : ∀ g : BoolInput n → Bool, 0 < variance (sgnFn g) → 0 < coordInf g (choose g))
    (r : ℕ) :
    let H := SplitTree.runRounds choose T.eval r
    let C := (Real.logb 2 (T.leafSize : ℝ) / α) ^ 2
    (H.toDecTree T.eval).leafSize ≤ 2 ^ r ∧
    disagreeProb T.eval (H.toDecTree T.eval).eval ≤ C / (2 * (C + (r : ℝ))) := by
  intro H C
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (T.leafSize : ℝ) := by
    have h2 : (2 : ℝ) ≤ (T.leafSize : ℝ) := by exact_mod_cast hs
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) h2
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  have hlog_pos : 0 < Real.logb 2 (T.leafSize : ℝ) := by linarith
  have hC_pos : 0 < C := sq_pos_of_pos (div_pos hlog_pos hα)
  have hγ_pos : 0 < α / Real.logb 2 (T.leafSize : ℝ) := div_pos hα hlog_pos
  have hleaf : (H.toDecTree T.eval).leafSize ≤ 2 ^ r := by
    rw [SplitTree.toDecTree_leafSize]
    exact SplitTree.runRounds_leafCount_le choose T.eval r
  have hΦ0 : (SplitTree.runRounds choose T.eval 0).condVar T.eval ≤ 1 := by
    simp only [SplitTree.runRounds, SplitTree.condVar, variance_sgnFn_eq]
    nlinarith [sq_nonneg (2 * acceptProb T.eval - 1)]
  have hΦstep : ∀ k : ℕ,
      (SplitTree.runRounds choose T.eval (k + 1)).condVar T.eval ≤
        (SplitTree.runRounds choose T.eval k).condVar T.eval -
          ((SplitTree.runRounds choose T.eval k).condVar T.eval) ^ 2 / C := by
    intro k
    have h1 := SplitTree.expandRound_condVar_le (s := T.leafSize) (γ := α / Real.logb 2 (T.leafSize : ℝ))
      hγ_pos.le (fun T' hm' hs' => by
        have h := hchoose T' hm' hs'
        have heq : α / Real.logb 2 (T.leafSize : ℝ) * variance (sgnFn T'.eval) =
            α * (variance (sgnFn T'.eval) / Real.logb 2 (T.leafSize : ℝ)) := by ring
        rwa [heq])
      (SplitTree.runRounds choose T.eval k) T hmono (le_refl _)
    have hinv : (α / Real.logb 2 (T.leafSize : ℝ)) ^ 2 = 1 / C := by
      dsimp only [C]; field_simp [hα.ne', hlog_pos.ne']
    have hrew : (α / Real.logb 2 (T.leafSize : ℝ)) ^ 2 *
        ((SplitTree.runRounds choose T.eval k).condVar T.eval) ^ 2 =
        ((SplitTree.runRounds choose T.eval k).condVar T.eval) ^ 2 / C := by
      rw [hinv]; ring
    simpa only [SplitTree.runRounds, hrew] using h1
  have hvar := reciprocal_variance_decay hC_pos hΦ0
    (fun k => SplitTree.condVar_nonneg _ _) hΦstep r
  have herr := SplitTree.disagreeProb_toDecTree_le_half_condVar
    (SplitTree.runRounds_noRepeat hpos T.eval r) T.eval
  refine ⟨hleaf, ?_⟩
  have hvarH : H.condVar T.eval ≤ C / (C + (r : ℝ)) := hvar
  have hdiv : H.condVar T.eval / 2 ≤ C / (2 * (C + (r : ℝ))) := by
    have heq : C / (C + (r : ℝ)) / 2 = C / (2 * (C + (r : ℝ))) := by
      rw [div_div, mul_comm (C + (r : ℝ)) 2]
    linarith
  exact le_trans herr hdiv

/-- **Heavy-Influence Variable Sparsity (`|{i : Inf_i(T) ≥ τ}| ≤ √(log₂ s) / τ`):**
For any monotone decision tree `T` of leaf size `s` and `τ > 0`, at most `√(log₂ s) / τ`
coordinates can have influence at least `τ`. -/
theorem os07_heavy_influence_vars_card {n : ℕ} (T : DecTree n) (hmono : IsMonotone T.eval)
    {τ : ℝ} (hτ : 0 < τ) :
    (((Finset.univ : Finset (Fin n)).filter (fun i => τ ≤ coordInf T.eval i)).card : ℝ) ≤
      Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) / τ := by
  rw [le_div_iff₀ hτ]
  calc (((Finset.univ : Finset (Fin n)).filter (fun i => τ ≤ coordInf T.eval i)).card : ℝ) * τ
      = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => τ ≤ coordInf T.eval i), τ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => τ ≤ coordInf T.eval i), coordInf T.eval i :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin n, coordInf T.eval i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
          coordInf_nonneg _ i
    _ = totalInf T.eval := rfl
    _ ≤ Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) :=
        os07_monotone_dt_influence_le_sqrt_log2_size T hmono

/-! ## Section 4: Sharpness Witnesses (`MAJ_{2k+1}`, `MAJ_3^{∘h}`) & Non-Monotone Contrast -/

/-- Lift a decision tree on `n` variables to `n + 1` variables by shifting all indices `i ↦ i.succ`. -/
def DecTree.liftSucc {n : ℕ} : DecTree n → DecTree (n + 1)
  | .leaf b => .leaf b
  | .branch i t0 t1 => .branch i.succ t0.liftSucc t1.liftSucc

/-- Evaluation of `liftSucc T` drops coordinate `0`. -/
theorem DecTree.liftSucc_eval {n : ℕ} :
    ∀ (T : DecTree n) (x : BoolInput (n + 1)), T.liftSucc.eval x = T.eval (fun i => x i.succ)
  | .leaf _, _ => rfl
  | .branch i t0 t1, x => by
      simp only [DecTree.liftSucc, DecTree.eval]
      by_cases h : x i.succ = true
      · simp only [h, ↓reduceIte]; exact t1.liftSucc_eval x
      · simp only [h]; exact t0.liftSucc_eval x

/-- `liftSucc` preserves leaf count. -/
theorem DecTree.liftSucc_leafSize {n : ℕ} : ∀ T : DecTree n, T.liftSucc.leafSize = T.leafSize
  | .leaf _ => rfl
  | .branch _ t0 t1 => by
      simp only [DecTree.liftSucc, DecTree.leafSize, t0.liftSucc_leafSize, t1.liftSucc_leafSize]

/-- `liftSucc` preserves worst-case depth. -/
theorem DecTree.liftSucc_depth {n : ℕ} : ∀ T : DecTree n, T.liftSucc.depth = T.depth
  | .leaf _ => rfl
  | .branch _ t0 t1 => by
      simp only [DecTree.liftSucc, DecTree.depth, t0.liftSucc_depth, t1.liftSucc_depth]

/-- Canonical complete binary decision tree of depth `n` and `2 ^ n` leaves computing any `f`. -/
def fullTree : ∀ (n : ℕ), (BoolInput n → Bool) → DecTree n
  | 0, f => .leaf (f Fin.elim0)
  | n + 1, f =>
    .branch 0
      (fullTree n (fun y => f (Fin.cons false y))).liftSucc
      (fullTree n (fun y => f (Fin.cons true y))).liftSucc

/-- `fullTree n f` computes `f` exactly. -/
theorem fullTree_eval : ∀ (n : ℕ) (f : BoolInput n → Bool) (x : BoolInput n),
    (fullTree n f).eval x = f x
  | 0, f, x => by
      simp only [fullTree, DecTree.eval]
      congr 1; funext i; exact Fin.elim0 i
  | n + 1, f, x => by
      simp only [fullTree, DecTree.eval]
      cases hx0 : x 0
      · simp only [Bool.false_eq_true, ↓reduceIte, DecTree.liftSucc_eval, fullTree_eval]
        congr 1; funext i
        refine Fin.cases ?_ (fun j => rfl) i
        simp [hx0]
      · simp only [↓reduceIte, DecTree.liftSucc_eval, fullTree_eval]
        congr 1; funext i
        refine Fin.cases ?_ (fun j => rfl) i
        simp [hx0]

/-- `fullTree n f` has exactly `2 ^ n` leaves. -/
theorem fullTree_leafSize : ∀ (n : ℕ) (f : BoolInput n → Bool), (fullTree n f).leafSize = 2 ^ n
  | 0, _ => rfl
  | n + 1, f => by
      simp only [fullTree, DecTree.leafSize, DecTree.liftSucc_leafSize, fullTree_leafSize,
        Nat.pow_succ, Nat.mul_two]

/-- `fullTree n f` has worst-case depth `n`. -/
theorem fullTree_depth : ∀ (n : ℕ) (f : BoolInput n → Bool), (fullTree n f).depth = n
  | 0, _ => rfl
  | n + 1, f => by
      simp only [fullTree, DecTree.depth, DecTree.liftSucc_depth, fullTree_depth, max_self]

/-- Odd majority function `MAJ_{2k+1}` on `2 * k + 1` Boolean variables. -/
def majOdd (k : ℕ) (x : BoolInput (2 * k + 1)) : Bool :=
  decide (k < ((Finset.univ : Finset (Fin (2 * k + 1))).filter (fun i => x i = true)).card)

/-- `MAJ_{2k+1}` is monotone. -/
theorem majOdd_isMonotone (k : ℕ) : IsMonotone (majOdd k) := by
  intro x y hxy
  unfold majOdd
  have hsub :
      (Finset.univ : Finset (Fin (2 * k + 1))).filter (fun i => x i = true) ⊆
        (Finset.univ : Finset (Fin (2 * k + 1))).filter (fun i => y i = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hle := hxy i
    rw [hi] at hle
    cases hyi : y i
    · rw [hyi] at hle; exact absurd hle (by decide)
    · rfl
  have hcard := Finset.card_le_card hsub
  by_cases hx : k < ((Finset.univ : Finset (Fin (2 * k + 1))).filter (fun i => x i = true)).card
  · have hy : k < ((Finset.univ : Finset (Fin (2 * k + 1))).filter (fun i => y i = true)).card :=
      lt_of_lt_of_le hx hcard
    simp [hx, hy]
  · simp [hx]

/-- Exact pivot characterization for `MAJ_{2k+1}`: coordinate `i` is pivotal at `x` iff exactly `k`
of the remaining `2 k` coordinates are `true`. -/
theorem majOdd_pivot_iff (k : ℕ) (x : BoolInput (2 * k + 1)) (i : Fin (2 * k + 1)) :
    majOdd k x ≠ majOdd k (flipBit x i) ↔
      ((Finset.univ.erase i).filter (fun j => x j = true)).card = k := by
  let rest := (Finset.univ.erase i).filter (fun j => x j = true)
  have hrest_flip :
      (Finset.univ.erase i).filter (fun j => flipBit x i j = true) = rest := by
    ext j
    simp only [rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hji, h⟩; exact ⟨hji, by rwa [flipBit_ne x hji] at h⟩
    · rintro ⟨hji, h⟩; exact ⟨hji, by rwa [flipBit_ne x hji]⟩
  have hcard_split : ∀ y : BoolInput (2 * k + 1),
      (Finset.univ.filter (fun j => y j = true)).card =
        ((Finset.univ.erase i).filter (fun j => y j = true)).card + (if y i = true then 1 else 0) := by
    intro y
    by_cases hy : y i = true
    · have hmem : i ∈ Finset.univ.filter (fun j => y j = true) := by simp [hy]
      have her : (Finset.univ.filter (fun j => y j = true)).erase i =
          (Finset.univ.erase i).filter (fun j => y j = true) := by
        ext j; simp [and_comm]
      rw [← Finset.card_erase_add_one hmem, her]
      simp only [hy, ↓reduceIte]
    · have heq : Finset.univ.filter (fun j => y j = true) =
          (Finset.univ.erase i).filter (fun j => y j = true) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro hj; exact ⟨fun hji => hy (hji ▸ hj), hj⟩
        · exact fun h => h.2
      rw [heq]
      simp [hy]
  have hx_card := hcard_split x
  have hfx_card := hcard_split (flipBit x i)
  rw [hrest_flip, flipBit_self] at hfx_card
  unfold majOdd
  rw [hx_card, hfx_card]
  cases hxi : x i
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false]
    change decide (k < rest.card) ≠ decide (k < rest.card + 1) ↔ rest.card = k
    constructor
    · intro hne
      by_cases hlt : k < rest.card
      · have hlt1 : k < rest.card + 1 := by omega
        simp [hlt, hlt1] at hne
      · by_cases hlt1 : k < rest.card + 1
        · omega
        · simp [hlt, hlt1] at hne
    · intro heq
      rw [heq]; simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero]
    change decide (k < rest.card + 1) ≠ decide (k < rest.card) ↔ rest.card = k
    constructor
    · intro hne
      by_cases hlt : k < rest.card
      · have hlt1 : k < rest.card + 1 := by omega
        simp [hlt, hlt1] at hne
      · by_cases hlt1 : k < rest.card + 1
        · omega
        · simp [hlt, hlt1] at hne
    · intro heq
      rw [heq]; simp

/-- Exact coordinate influence of `MAJ_{2k+1}`: `Inf_i(MAJ_{2k+1}) = C(2k, k) / 2^(2k)`. -/
theorem majOdd_coordInf (k : ℕ) (i : Fin (2 * k + 1)) :
    coordInf (majOdd k) i = (Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  unfold coordInf unifExpect
  have hsum_eq :
      ∑ x : BoolInput (2 * k + 1), (if majOdd k x ≠ majOdd k (flipBit x i) then (1 : ℝ) else 0) =
        (((Finset.univ : Finset (BoolInput (2 * k + 1))).filter
          (fun x => ((Finset.univ.erase i).filter (fun j => x j = true)).card = k)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext x
    simp [majOdd_pivot_iff]
  rw [hsum_eq]
  let A := (Finset.univ : Finset (BoolInput (2 * k + 1))).filter
    (fun x => ((Finset.univ.erase i).filter (fun j => x j = true)).card = k)
  let B := (Finset.univ : Finset Bool) ×ˢ (Finset.univ.erase i).powersetCard k
  have hcardA : A.card = B.card := by
    refine Finset.card_bij
      (fun x _ => (x i, (Finset.univ.erase i).filter (fun j => x j = true)))
      (fun x hx => ?_) (fun x₁ _ x₂ _ h => ?_) (fun p hp => ?_)
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [B, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      exact ⟨Finset.filter_subset _ _, hx⟩
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨hi_eq, hrest_eq⟩
      funext j
      by_cases hji : j = i
      · subst hji; exact hi_eq
      · have hiff : j ∈ (Finset.univ.erase i).filter (fun j => x₁ j = true) ↔
            j ∈ (Finset.univ.erase i).filter (fun j => x₂ j = true) := by
          rw [hrest_eq]
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ] at hiff
        cases hx1 : x₁ j <;> cases hx2 : x₂ j <;> simp_all
    · simp only [B, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp
      rcases hp with ⟨hsub, hcard⟩
      let x : BoolInput (2 * k + 1) := fun j => if j = i then p.1 else decide (j ∈ p.2)
      refine ⟨x, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have hfilt : (Finset.univ.erase i).filter (fun j => x j = true) = p.2 := by
          ext j
          simp only [x, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨hji, h⟩; simp [hji] at h; exact h
          · intro hj
            have hji : j ≠ i := (Finset.mem_erase.mp (hsub hj)).1
            exact ⟨hji, by simp [hji, hj]⟩
        rw [hfilt, hcard]
      · refine Prod.ext (by simp [x]) ?_
        ext j
        simp only [x, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨hji, h⟩; simp [hji] at h; exact h
        · intro hj
          have hji : j ≠ i := (Finset.mem_erase.mp (hsub hj)).1
          exact ⟨hji, by simp [hji, hj]⟩
  have hcardB : B.card = 2 * Nat.choose (2 * k) k := by
    simp only [B, Finset.card_product, Finset.card_univ, Fintype.card_bool,
      Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Fintype.card_fin]
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub]
  have hcard_fin : A.card = 2 * Nat.choose (2 * k) k := by rw [hcardA, hcardB]
  rw [hcard_fin]
  push_cast
  rw [pow_succ]
  have hpos : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  field_simp [hpos]

/-- Exact total influence of `MAJ_{2k+1}`: `I(MAJ_{2k+1}) = (2k + 1) * C(2k, k) / 2^(2k)`. -/
theorem majOdd_totalInf (k : ℕ) :
    totalInf (majOdd k) = ((2 * k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  unfold totalInf
  simp_rw [majOdd_coordInf]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Absorption identity: `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`. -/
theorem choose_absorption (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      simp only [Nat.choose_succ_succ] at h1 h2 ⊢
      nlinarith

/-- Central binomial recurrence: `(k + 1) * C(2k + 2, k + 1) = 2 * (2k + 1) * C(2k, k)`. -/
theorem central_binom_succ (k : ℕ) :
    (k + 1) * Nat.choose (2 * k + 2) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have hpas : Nat.choose (2 * k + 2) (k + 1) =
      Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) :=
    Nat.choose_succ_succ (2 * k + 1) k
  have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
    have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at h
    exact h.symm
  have hmul : (k + 1) * Nat.choose (2 * k + 1) (k + 1) = (2 * k + 1) * Nat.choose (2 * k) k :=
    choose_absorption (2 * k) k
  nlinarith

/-- Elementary central binomial lower bound: `1 / (4 k + 1) ≤ (C(2k, k) / 4^k)²`. -/
theorem central_binom_sq_lower (k : ℕ) :
    1 / ((4 * k + 1 : ℕ) : ℝ) ≤ ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hrec_nat := central_binom_succ k
    have hrec : ((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
        2 * ((2 * k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) := by
      have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2]
      exact_mod_cast hrec_nat
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have hstep :
        (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1) =
          ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) := by
      push_cast at hrec
      rw [pow_succ]
      have hden : (2 * (k : ℝ) + 2) ≠ 0 := by linarith
      field_simp [h4_pos.ne', hden]
      nlinarith
    rw [hstep, mul_pow]
    have h4k1_pos : (0 : ℝ) < (4 * (k : ℝ) + 1) := by positivity
    have h4k5_pos : (0 : ℝ) < (4 * (k : ℝ) + 5) := by positivity
    have h2k2_pos : (0 : ℝ) < (2 * (k : ℝ) + 2) := by positivity
    have hratio :
        1 / (4 * (k : ℝ) + 5) ≤ ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 *
          (1 / (4 * (k : ℝ) + 1)) := by
      rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ h4k5_pos
        (mul_pos (sq_pos_of_pos h2k2_pos) h4k1_pos)]
      nlinarith
    have hih : 1 / (4 * (k : ℝ) + 1) ≤ ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2 := by
      simpa using ih
    have hsq_nn : 0 ≤ ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 := sq_nonneg _
    have hgoal :
        1 / (4 * (k : ℝ) + 5) ≤
          ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 *
            ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2 :=
      le_trans hratio (mul_le_mul_of_nonneg_left hih hsq_nn)
    have hcast : ((4 * (k + 1) + 1 : ℕ) : ℝ) = 4 * (k : ℝ) + 5 := by push_cast; ring
    rwa [hcast]

/-- **Tight `Θ(√(log₂ s))` Sharpness Witness (`MAJ_{2k+1}`):**
For every `k : ℕ`, the canonical decision tree `T = fullTree (2 * k + 1) (majOdd k)` computes a
monotone Boolean function, has `leafSize T = 2 ^ (2 * k + 1)` (`log₂ s = 2 k + 1`), and satisfies
`√(log₂ s / 2) ≤ I(T) ≤ √(log₂ s)` — matching O'Donnell–Servedio's `I(T) ≤ √(log₂ s)` bound up to
a factor of `√2` for every `k`. -/
theorem os07_majOdd_tight_sharpness (k : ℕ) :
    let T := fullTree (2 * k + 1) (majOdd k)
    IsMonotone T.eval ∧
    T.leafSize = 2 ^ (2 * k + 1) ∧
    Real.logb 2 (T.leafSize : ℝ) = ((2 * k + 1 : ℕ) : ℝ) ∧
    Real.sqrt (Real.logb 2 (T.leafSize : ℝ) / 2) ≤ totalInf T.eval ∧
    totalInf T.eval ≤ Real.sqrt (Real.logb 2 (T.leafSize : ℝ)) := by
  intro T
  have heval : T.eval = majOdd k := funext (fullTree_eval (2 * k + 1) (majOdd k))
  have hmono : IsMonotone T.eval := by rw [heval]; exact majOdd_isMonotone k
  have hsz : T.leafSize = 2 ^ (2 * k + 1) := fullTree_leafSize (2 * k + 1) (majOdd k)
  have hlog : Real.logb 2 (T.leafSize : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by
    rw [hsz, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hlower : Real.sqrt (Real.logb 2 (T.leafSize : ℝ) / 2) ≤ totalInf T.eval := by
    rw [hlog, heval, majOdd_totalInf]
    have h4pow : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
      rw [pow_mul]; norm_num
    rw [h4pow]
    have hcb := central_binom_sq_lower k
    have hsq_ge : ((2 * k + 1 : ℕ) : ℝ) / 2 ≤
        (((2 * k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2 := by
      have hrew :
          (((2 * k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2 =
            ((2 * k + 1 : ℕ) : ℝ) ^ 2 * ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2 := by
        ring
      rw [hrew]
      have h1 : ((2 * k + 1 : ℕ) : ℝ) ^ 2 * (1 / ((4 * k + 1 : ℕ) : ℝ)) ≤
          ((2 * k + 1 : ℕ) : ℝ) ^ 2 * ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_left hcb (sq_nonneg _)
      have h2 : ((2 * k + 1 : ℕ) : ℝ) / 2 ≤
          ((2 * k + 1 : ℕ) : ℝ) ^ 2 * (1 / ((4 * k + 1 : ℕ) : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
        push_cast
        nlinarith
      exact le_trans h2 h1
    have hrhs_nn : 0 ≤ ((2 * k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k := by
      positivity
    rw [Real.sqrt_le_iff]
    exact ⟨hrhs_nn, hsq_ge⟩
  exact ⟨hmono, hsz, hlog, hlower, os07_monotone_dt_influence_le_sqrt_log2_size T hmono⟩

/-- 3-input majority gate `MAJ₃(a, b, c)`. -/
def maj3 (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

/-- Equivalence between `Fin (3 ^ h) × Fin 3` and `Fin (3 ^ (h + 1))`. -/
def tripleIndexEquiv (h : ℕ) : Fin (3 ^ h) × Fin 3 ≃ Fin (3 ^ (h + 1)) :=
  finProdFinEquiv.trans (finCongr (Nat.pow_succ 3 h).symm)

/-- Extract block `r ∈ {0, 1, 2}` of length `3 ^ h` from an input of length `3 ^ (h + 1)`. -/
def blockSlice {h : ℕ} (x : BoolInput (3 ^ (h + 1))) (r : Fin 3) : BoolInput (3 ^ h) :=
  fun j => x (tripleIndexEquiv h (j, r))

/-- Iterated 3-majority function `MAJ₃^{∘ h}` on `3 ^ h` variables. -/
def iterMaj3 : ∀ h : ℕ, BoolInput (3 ^ h) → Bool
  | 0, x => x 0
  | h + 1, x => maj3 (iterMaj3 h (blockSlice x 0)) (iterMaj3 h (blockSlice x 1))
      (iterMaj3 h (blockSlice x 2))

/-- Replace every `false`-leaf of `t` with `f0` and every `true`-leaf with `f1`. -/
def DecTree.bindLeaf {n : ℕ} : DecTree n → DecTree n → DecTree n → DecTree n
  | .leaf false, f0, _ => f0
  | .leaf true, _, f1 => f1
  | .branch i t0 t1, f0, f1 => .branch i (t0.bindLeaf f0 f1) (t1.bindLeaf f0 f1)

/-- Relabel variable indices of a decision tree along `e : Fin n → Fin m`. -/
def DecTree.mapVars {n m : ℕ} (e : Fin n → Fin m) : DecTree n → DecTree m
  | .leaf b => .leaf b
  | .branch i t0 t1 => .branch (e i) (t0.mapVars e) (t1.mapVars e)

/-- Number of `false`-leaves of a decision tree. -/
def DecTree.falseLeaves {n : ℕ} : DecTree n → ℕ
  | .leaf false => 1
  | .leaf true => 0
  | .branch _ t0 t1 => t0.falseLeaves + t1.falseLeaves

/-- Number of `true`-leaves of a decision tree. -/
def DecTree.trueLeaves {n : ℕ} : DecTree n → ℕ
  | .leaf false => 0
  | .leaf true => 1
  | .branch _ t0 t1 => t0.trueLeaves + t1.trueLeaves

/-- Total leaf size equals `falseLeaves + trueLeaves`. -/
theorem DecTree.leafSize_eq_false_add_true {n : ℕ} :
    ∀ T : DecTree n, T.leafSize = T.falseLeaves + T.trueLeaves
  | .leaf false => rfl
  | .leaf true => rfl
  | .branch _ t0 t1 => by
      simp only [DecTree.leafSize, DecTree.falseLeaves, DecTree.trueLeaves,
        t0.leafSize_eq_false_add_true, t1.leafSize_eq_false_add_true]
      omega

/-- Evaluation of `bindLeaf`. -/
theorem DecTree.bindLeaf_eval {n : ℕ} :
    ∀ (t f0 f1 : DecTree n) (x : BoolInput n),
      (t.bindLeaf f0 f1).eval x = if t.eval x then f1.eval x else f0.eval x
  | .leaf false, _, _, _ => rfl
  | .leaf true, _, _, _ => rfl
  | .branch i t0 t1, f0, f1, x => by
      simp only [DecTree.bindLeaf, DecTree.eval]
      by_cases h : x i = true
      · simp only [h, ↓reduceIte]; exact t1.bindLeaf_eval f0 f1 x
      · simp only [h]; exact t0.bindLeaf_eval f0 f1 x

/-- Exact `false`-leaf count of `bindLeaf`. -/
theorem DecTree.bindLeaf_falseLeaves {n : ℕ} :
    ∀ (t f0 f1 : DecTree n),
      (t.bindLeaf f0 f1).falseLeaves =
        t.falseLeaves * f0.falseLeaves + t.trueLeaves * f1.falseLeaves
  | .leaf false, _, _ => by simp [DecTree.bindLeaf, DecTree.falseLeaves, DecTree.trueLeaves]
  | .leaf true, _, _ => by simp [DecTree.bindLeaf, DecTree.falseLeaves, DecTree.trueLeaves]
  | .branch _ t0 t1, f0, f1 => by
      simp only [DecTree.bindLeaf, DecTree.falseLeaves, DecTree.trueLeaves,
        t0.bindLeaf_falseLeaves, t1.bindLeaf_falseLeaves]
      ring

/-- Exact `true`-leaf count of `bindLeaf`. -/
theorem DecTree.bindLeaf_trueLeaves {n : ℕ} :
    ∀ (t f0 f1 : DecTree n),
      (t.bindLeaf f0 f1).trueLeaves =
        t.falseLeaves * f0.trueLeaves + t.trueLeaves * f1.trueLeaves
  | .leaf false, _, _ => by simp [DecTree.bindLeaf, DecTree.falseLeaves, DecTree.trueLeaves]
  | .leaf true, _, _ => by simp [DecTree.bindLeaf, DecTree.falseLeaves, DecTree.trueLeaves]
  | .branch _ t0 t1, f0, f1 => by
      simp only [DecTree.bindLeaf, DecTree.falseLeaves, DecTree.trueLeaves,
        t0.bindLeaf_trueLeaves, t1.bindLeaf_trueLeaves]
      ring

/-- Evaluation of `mapVars`. -/
theorem DecTree.mapVars_eval {n m : ℕ} (e : Fin n → Fin m) :
    ∀ (t : DecTree n) (x : BoolInput m), (t.mapVars e).eval x = t.eval (fun j => x (e j))
  | .leaf _, _ => rfl
  | .branch i t0 t1, x => by
      simp only [DecTree.mapVars, DecTree.eval]
      by_cases h : x (e i) = true
      · simp only [h, ↓reduceIte]; exact t1.mapVars_eval e x
      · simp only [h]; exact t0.mapVars_eval e x

/-- `mapVars` preserves `falseLeaves`. -/
theorem DecTree.mapVars_falseLeaves {n m : ℕ} (e : Fin n → Fin m) :
    ∀ t : DecTree n, (t.mapVars e).falseLeaves = t.falseLeaves
  | .leaf false => rfl
  | .leaf true => rfl
  | .branch _ t0 t1 => by
      simp only [DecTree.mapVars, DecTree.falseLeaves, t0.mapVars_falseLeaves, t1.mapVars_falseLeaves]

/-- `mapVars` preserves `trueLeaves`. -/
theorem DecTree.mapVars_trueLeaves {n m : ℕ} (e : Fin n → Fin m) :
    ∀ t : DecTree n, (t.mapVars e).trueLeaves = t.trueLeaves
  | .leaf false => rfl
  | .leaf true => rfl
  | .branch _ t0 t1 => by
      simp only [DecTree.mapVars, DecTree.trueLeaves, t0.mapVars_trueLeaves, t1.mapVars_trueLeaves]

/-- Canonical decision tree computing `iterMaj3 h` (`MAJ₃^{∘ h}`). -/
def iterMaj3Tree : ∀ h : ℕ, DecTree (3 ^ h)
  | 0 => .branch 0 (.leaf false) (.leaf true)
  | h + 1 =>
    let T0 := (iterMaj3Tree h).mapVars (fun j => tripleIndexEquiv h (j, (0 : Fin 3)))
    let T1 := (iterMaj3Tree h).mapVars (fun j => tripleIndexEquiv h (j, (1 : Fin 3)))
    let T2 := (iterMaj3Tree h).mapVars (fun j => tripleIndexEquiv h (j, (2 : Fin 3)))
    T0.bindLeaf (T1.bindLeaf (.leaf false) T2) (T1.bindLeaf T2 (.leaf true))

/-- Half-leaf-count recurrence for `iterMaj3Tree h`: `a_0 = 1`, `a_{h+1} = 2 a_h^3 + a_h^2`. -/
def iterMaj3HalfLeaves : ℕ → ℕ
  | 0 => 1
  | h + 1 => 2 * (iterMaj3HalfLeaves h) ^ 3 + (iterMaj3HalfLeaves h) ^ 2

/-- `iterMaj3Tree h` computes `iterMaj3 h` exactly. -/
theorem iterMaj3Tree_eval : ∀ (h : ℕ) (x : BoolInput (3 ^ h)),
    (iterMaj3Tree h).eval x = iterMaj3 h x
  | 0, x => by
      simp only [iterMaj3Tree, DecTree.eval, iterMaj3]
      cases x 0 <;> rfl
  | h + 1, x => by
      dsimp only [iterMaj3Tree, iterMaj3]
      rw [DecTree.bindLeaf_eval, DecTree.bindLeaf_eval, DecTree.bindLeaf_eval,
        DecTree.mapVars_eval, DecTree.mapVars_eval, DecTree.mapVars_eval,
        DecTree.eval, DecTree.eval,
        iterMaj3Tree_eval h, iterMaj3Tree_eval h, iterMaj3Tree_eval h]
      change (if iterMaj3 h (blockSlice x 0) = true then
          if iterMaj3 h (blockSlice x 1) = true then true else iterMaj3 h (blockSlice x 2)
        else if iterMaj3 h (blockSlice x 1) = true then iterMaj3 h (blockSlice x 2) else false) =
        maj3 (iterMaj3 h (blockSlice x 0)) (iterMaj3 h (blockSlice x 1))
          (iterMaj3 h (blockSlice x 2))
      cases iterMaj3 h (blockSlice x 0) <;>
        cases iterMaj3 h (blockSlice x 1) <;>
        cases iterMaj3 h (blockSlice x 2) <;>
        rfl

/-- Exact `false`-leaf and `true`-leaf counts of `iterMaj3Tree h`. -/
theorem iterMaj3Tree_leaves (h : ℕ) :
    (iterMaj3Tree h).falseLeaves = iterMaj3HalfLeaves h ∧
    (iterMaj3Tree h).trueLeaves = iterMaj3HalfLeaves h := by
  induction h with
  | zero => exact ⟨rfl, rfl⟩
  | succ h ih =>
    rcases ih with ⟨hf, ht⟩
    dsimp only [iterMaj3Tree, iterMaj3HalfLeaves]
    rw [DecTree.bindLeaf_falseLeaves, DecTree.bindLeaf_falseLeaves, DecTree.bindLeaf_falseLeaves,
      DecTree.bindLeaf_trueLeaves, DecTree.bindLeaf_trueLeaves, DecTree.bindLeaf_trueLeaves,
      DecTree.mapVars_falseLeaves, DecTree.mapVars_falseLeaves, DecTree.mapVars_falseLeaves,
      DecTree.mapVars_trueLeaves, DecTree.mapVars_trueLeaves, DecTree.mapVars_trueLeaves,
      DecTree.falseLeaves, DecTree.falseLeaves, DecTree.trueLeaves, DecTree.trueLeaves, hf, ht]
    constructor <;> ring

/-- Exact leaf count of `iterMaj3Tree h`: `leafSize = 2 * iterMaj3HalfLeaves h` (`6` at `h = 1`,
`126` at `h = 2`). -/
theorem iterMaj3Tree_leafSize (h : ℕ) :
    (iterMaj3Tree h).leafSize = 2 * iterMaj3HalfLeaves h := by
  rw [DecTree.leafSize_eq_false_add_true, (iterMaj3Tree_leaves h).1, (iterMaj3Tree_leaves h).2]
  ring

/-- `iterMaj3 h` is monotone for every `h : ℕ`. -/
theorem iterMaj3_isMonotone : ∀ h : ℕ, IsMonotone (iterMaj3 h)
  | 0 => fun _ _ hxy => hxy 0
  | h + 1 => by
      intro x y hxy
      have ih := iterMaj3_isMonotone h
      have h0 : iterMaj3 h (blockSlice x 0) ≤ iterMaj3 h (blockSlice y 0) :=
        ih _ _ fun j => hxy (tripleIndexEquiv h (j, 0))
      have h1 : iterMaj3 h (blockSlice x 1) ≤ iterMaj3 h (blockSlice y 1) :=
        ih _ _ fun j => hxy (tripleIndexEquiv h (j, 1))
      have h2 : iterMaj3 h (blockSlice x 2) ≤ iterMaj3 h (blockSlice y 2) :=
        ih _ _ fun j => hxy (tripleIndexEquiv h (j, 2))
      simp only [iterMaj3]
      rcases Bool.eq_false_or_eq_true (iterMaj3 h (blockSlice x 0)) with ha | ha <;>
        rcases Bool.eq_false_or_eq_true (iterMaj3 h (blockSlice y 0)) with ha' | ha' <;>
        rcases Bool.eq_false_or_eq_true (iterMaj3 h (blockSlice x 1)) with hb | hb <;>
        rcases Bool.eq_false_or_eq_true (iterMaj3 h (blockSlice y 1)) with hb' | hb' <;>
        rcases Bool.eq_false_or_eq_true (iterMaj3 h (blockSlice x 2)) with hc | hc <;>
        rcases Bool.eq_false_or_eq_true (iterMaj3 h (blockSlice y 2)) with hc' | hc' <;>
        simp_all [maj3]

/-- Equivalence splitting `BoolInput (3 ^ (h + 1))` into three independent `BoolInput (3 ^ h)`
blocks. -/
def tripleBlockEquiv (h : ℕ) :
    BoolInput (3 ^ (h + 1)) ≃ BoolInput (3 ^ h) × BoolInput (3 ^ h) × BoolInput (3 ^ h) where
  toFun x := (blockSlice x 0, blockSlice x 1, blockSlice x 2)
  invFun t k :=
    match ((tripleIndexEquiv h).symm k).2 with
    | ⟨0, _⟩ => t.1 ((tripleIndexEquiv h).symm k).1
    | ⟨1, _⟩ => t.2.1 ((tripleIndexEquiv h).symm k).1
    | ⟨2, _⟩ => t.2.2 ((tripleIndexEquiv h).symm k).1
  left_inv x := by
    funext k
    dsimp only [blockSlice]
    rcases hpair : (tripleIndexEquiv h).symm k with ⟨j, r⟩
    have hk : tripleIndexEquiv h (j, r) = k := by
      have := (tripleIndexEquiv h).apply_symm_apply k
      rwa [hpair] at this
    fin_cases r <;> simpa [hpair] using congrArg x hk
  right_inv t := by
    rcases t with ⟨a, b, c⟩
    ext j <;> simp [blockSlice]

/-- Factorization of uniform expectation across three independent `3 ^ h`-bit blocks. -/
theorem unifExpect_tripleBlock (h : ℕ) (g0 g1 g2 : BoolInput (3 ^ h) → ℝ) :
    unifExpect (fun x : BoolInput (3 ^ (h + 1)) =>
      g0 (blockSlice x 0) * g1 (blockSlice x 1) * g2 (blockSlice x 2)) =
      unifExpect g0 * unifExpect g1 * unifExpect g2 := by
  unfold unifExpect
  have hsum :
      ∑ x : BoolInput (3 ^ (h + 1)), g0 (blockSlice x 0) * g1 (blockSlice x 1) * g2 (blockSlice x 2) =
        (∑ a : BoolInput (3 ^ h), g0 a) * (∑ b : BoolInput (3 ^ h), g1 b) *
          (∑ c : BoolInput (3 ^ h), g2 c) := by
    rw [Fintype.sum_equiv (tripleBlockEquiv h)
      (fun x => g0 (blockSlice x 0) * g1 (blockSlice x 1) * g2 (blockSlice x 2))
      (fun t => g0 t.1 * g1 t.2.1 * g2 t.2.2) (fun _ => rfl)]
    simp_rw [Fintype.sum_prod_type]
    symm
    rw [Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [hsum]
  have hpow : (2 : ℝ) ^ (3 ^ (h + 1)) = (2 : ℝ) ^ (3 ^ h) * (2 : ℝ) ^ (3 ^ h) * (2 : ℝ) ^ (3 ^ h) := by
    rw [Nat.pow_succ, pow_mul]
    ring
  rw [hpow]
  have hpos : (2 : ℝ) ^ (3 ^ h) ≠ 0 := by positivity
  field_simp [hpos]

/-- `iterMaj3 h` is balanced (`acceptProb = 1 / 2`) for every `h : ℕ`. -/
theorem iterMaj3_acceptProb : ∀ h : ℕ, acceptProb (iterMaj3 h) = 1 / 2
  | 0 => by
      unfold acceptProb unifExpect
      let e0 : BoolInput (3 ^ 0) ≃ Bool :=
        { toFun := fun x => x 0
          invFun := fun b _ => b
          left_inv := fun x => funext fun i => by
            have hi : i = 0 := Fin.ext (by omega)
            rw [hi]
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e0
        (fun x => if iterMaj3 0 x = true then (1 : ℝ) else 0)
        (fun b : Bool => if b then (1 : ℝ) else 0) (fun _ => rfl)]
      norm_num
  | h + 1 => by
      have ih := iterMaj3_acceptProb h
      unfold acceptProb
      let ind : BoolInput (3 ^ h) → ℝ := fun z => if iterMaj3 h z then 1 else 0
      have hind_exp : unifExpect ind = 1 / 2 := ih
      have hpoly : ∀ x : BoolInput (3 ^ (h + 1)),
          (if iterMaj3 (h + 1) x then (1 : ℝ) else 0) =
            ind (blockSlice x 0) * ind (blockSlice x 1) * (1 : ℝ) +
            ind (blockSlice x 0) * (1 : ℝ) * ind (blockSlice x 2) +
            (1 : ℝ) * ind (blockSlice x 1) * ind (blockSlice x 2) -
            2 * (ind (blockSlice x 0) * ind (blockSlice x 1) * ind (blockSlice x 2)) := by
        intro x
        simp only [iterMaj3, ind]
        rcases Bool.eq_false_or_eq_true (iterMaj3 h (blockSlice x 0)) with ha | ha <;>
          rcases Bool.eq_false_or_eq_true (iterMaj3 h (blockSlice x 1)) with hb | hb <;>
          rcases Bool.eq_false_or_eq_true (iterMaj3 h (blockSlice x 2)) with hc | hc <;>
          simp [ha, hb, hc, maj3]
        norm_num
      have hfn :
          (fun x : BoolInput (3 ^ (h + 1)) => if iterMaj3 (h + 1) x then (1 : ℝ) else 0) =
            fun x =>
              ind (blockSlice x 0) * ind (blockSlice x 1) * (1 : ℝ) +
              ind (blockSlice x 0) * (1 : ℝ) * ind (blockSlice x 2) +
              (1 : ℝ) * ind (blockSlice x 1) * ind (blockSlice x 2) -
              2 * (ind (blockSlice x 0) * ind (blockSlice x 1) * ind (blockSlice x 2)) :=
        funext hpoly
      rw [hfn, unifExpect_sub, unifExpect_add, unifExpect_add, unifExpect_const_mul]
      have h01 := unifExpect_tripleBlock h ind ind (fun _ => 1)
      have h02 := unifExpect_tripleBlock h ind (fun _ => 1) ind
      have h12 := unifExpect_tripleBlock h (fun _ => 1) ind ind
      have h012 := unifExpect_tripleBlock h ind ind ind
      rw [h01, h02, h12, h012, unifExpect_const, hind_exp]
      ring

/-- Exact total influence of iterated 3-majority: `I(MAJ₃^{∘ h}) = (3 / 2) ^ h`. -/
theorem iterMaj3_totalInf : ∀ h : ℕ, totalInf (iterMaj3 h) = (3 / 2 : ℝ) ^ h
  | 0 => by
      unfold totalInf
      rw [Finset.sum_eq_single (0 : Fin (3 ^ 0))]
      · unfold coordInf unifExpect
        have h1 : (fun x : BoolInput (3 ^ 0) =>
            if iterMaj3 0 x ≠ iterMaj3 0 (flipBit x 0) then (1 : ℝ) else 0) = fun _ => 1 := by
          funext x; simp [iterMaj3]
        rw [h1]
        change unifExpect (fun _ : BoolInput (3 ^ 0) => (1 : ℝ)) = (3 / 2 : ℝ) ^ 0
        rw [unifExpect_const]; norm_num
      · intro i _ hi; exfalso; exact hi (Fin.ext (by omega))
      · intro h0; exact absurd (Finset.mem_univ 0) h0
  | h + 1 => by
      have ih := iterMaj3_totalInf h
      have hbal := iterMaj3_acceptProb h
      let ind : BoolInput (3 ^ h) → ℝ := fun z => if iterMaj3 h z then 1 else 0
      have hind_exp : unifExpect ind = 1 / 2 := hbal
      have hcoord : ∀ (j : Fin (3 ^ h)) (r : Fin 3),
          coordInf (iterMaj3 (h + 1)) (tripleIndexEquiv h (j, r)) =
            (1 / 2 : ℝ) * coordInf (iterMaj3 h) j := by
        intro j r
        let piv : BoolInput (3 ^ h) → ℝ :=
          fun z => if iterMaj3 h z ≠ iterMaj3 h (flipBit z j) then 1 else 0
        have hpiv_exp : unifExpect piv = coordInf (iterMaj3 h) j := rfl
        have hflip_same : ∀ x : BoolInput (3 ^ (h + 1)),
            blockSlice (flipBit x (tripleIndexEquiv h (j, r))) r = flipBit (blockSlice x r) j := by
          intro x; funext l
          by_cases hlj : l = j
          · subst hlj
            simp only [blockSlice, flipBit_self]
          · have hne : tripleIndexEquiv h (l, r) ≠ tripleIndexEquiv h (j, r) :=
              fun he => hlj (Prod.mk.inj ((tripleIndexEquiv h).injective he)).1
            simp only [blockSlice, flipBit_ne x hne, flipBit_ne _ hlj]
        have hflip_other : ∀ (x : BoolInput (3 ^ (h + 1))) (r' : Fin 3), r' ≠ r →
            blockSlice (flipBit x (tripleIndexEquiv h (j, r))) r' = blockSlice x r' := by
          intro x r' hr'; funext l
          have hne : tripleIndexEquiv h (l, r') ≠ tripleIndexEquiv h (j, r) :=
            fun he => hr' (Prod.mk.inj ((tripleIndexEquiv h).injective he)).2
          simp only [blockSlice, flipBit_ne x hne]
        have hmaj_piv : ∀ a a' b c : Bool,
            (if maj3 a b c ≠ maj3 a' b c then (1 : ℝ) else 0) =
              (if a ≠ a' then (1 : ℝ) else 0) *
                ((if b then (1 : ℝ) else 0) + (if c then (1 : ℝ) else 0) -
                  2 * (if b then (1 : ℝ) else 0) * (if c then (1 : ℝ) else 0)) := by
          intro a a' b c
          cases a <;> cases a' <;> cases b <;> cases c <;> norm_num [maj3]
        unfold coordInf
        fin_cases r
        · change unifExpect (fun x : BoolInput (3 ^ (h + 1)) =>
            if iterMaj3 (h + 1) x ≠ iterMaj3 (h + 1) (flipBit x (tripleIndexEquiv h (j, 0)))
            then (1 : ℝ) else 0) = (1 / 2 : ℝ) * coordInf (iterMaj3 h) j
          have hfn :
              (fun x : BoolInput (3 ^ (h + 1)) =>
                if iterMaj3 (h + 1) x ≠ iterMaj3 (h + 1) (flipBit x (tripleIndexEquiv h (j, 0)))
                then (1 : ℝ) else 0) =
              fun x =>
                piv (blockSlice x 0) * ind (blockSlice x 1) * (1 : ℝ) +
                piv (blockSlice x 0) * (1 : ℝ) * ind (blockSlice x 2) -
                2 * (piv (blockSlice x 0) * ind (blockSlice x 1) * ind (blockSlice x 2)) := by
            funext x
            have hs0 : blockSlice (flipBit x (tripleIndexEquiv h (j, (0 : Fin 3)))) 0 =
                flipBit (blockSlice x 0) j := hflip_same x
            have hs1 : blockSlice (flipBit x (tripleIndexEquiv h (j, (0 : Fin 3)))) 1 =
                blockSlice x 1 := hflip_other x 1 (by decide)
            have hs2 : blockSlice (flipBit x (tripleIndexEquiv h (j, (0 : Fin 3)))) 2 =
                blockSlice x 2 := hflip_other x 2 (by decide)
            simp only [iterMaj3, hs0, hs1, hs2]
            rw [hmaj_piv]
            dsimp only [piv, ind]; ring
          rw [hfn, unifExpect_sub, unifExpect_add, unifExpect_const_mul]
          rw [unifExpect_tripleBlock h piv ind (fun _ => 1),
            unifExpect_tripleBlock h piv (fun _ => 1) ind,
            unifExpect_tripleBlock h piv ind ind, unifExpect_const, hpiv_exp, hind_exp]
          ring
        · change unifExpect (fun x : BoolInput (3 ^ (h + 1)) =>
            if iterMaj3 (h + 1) x ≠ iterMaj3 (h + 1) (flipBit x (tripleIndexEquiv h (j, 1)))
            then (1 : ℝ) else 0) = (1 / 2 : ℝ) * coordInf (iterMaj3 h) j
          have hfn :
              (fun x : BoolInput (3 ^ (h + 1)) =>
                if iterMaj3 (h + 1) x ≠ iterMaj3 (h + 1) (flipBit x (tripleIndexEquiv h (j, 1)))
                then (1 : ℝ) else 0) =
              fun x =>
                ind (blockSlice x 0) * piv (blockSlice x 1) * (1 : ℝ) +
                (1 : ℝ) * piv (blockSlice x 1) * ind (blockSlice x 2) -
                2 * (ind (blockSlice x 0) * piv (blockSlice x 1) * ind (blockSlice x 2)) := by
            funext x
            have hs0 : blockSlice (flipBit x (tripleIndexEquiv h (j, (1 : Fin 3)))) 0 =
                blockSlice x 0 := hflip_other x 0 (by decide)
            have hs1 : blockSlice (flipBit x (tripleIndexEquiv h (j, (1 : Fin 3)))) 1 =
                flipBit (blockSlice x 1) j := hflip_same x
            have hs2 : blockSlice (flipBit x (tripleIndexEquiv h (j, (1 : Fin 3)))) 2 =
                blockSlice x 2 := hflip_other x 2 (by decide)
            have hsym : ∀ a b c : Bool, maj3 a b c = maj3 b a c := by
              intro a b c; cases a <;> cases b <;> cases c <;> rfl
            simp only [iterMaj3, hs0, hs1, hs2]
            have hsw :
                (if maj3 (iterMaj3 h (blockSlice x 0)) (iterMaj3 h (blockSlice x 1))
                    (iterMaj3 h (blockSlice x 2)) ≠
                  maj3 (iterMaj3 h (blockSlice x 0)) (iterMaj3 h (flipBit (blockSlice x 1) j))
                    (iterMaj3 h (blockSlice x 2))
                then (1 : ℝ) else 0) =
                (if maj3 (iterMaj3 h (blockSlice x 1)) (iterMaj3 h (blockSlice x 0))
                    (iterMaj3 h (blockSlice x 2)) ≠
                  maj3 (iterMaj3 h (flipBit (blockSlice x 1) j)) (iterMaj3 h (blockSlice x 0))
                    (iterMaj3 h (blockSlice x 2))
                then (1 : ℝ) else 0) := by
              simp only [hsym]
            rw [hsw, hmaj_piv]
            dsimp only [piv, ind]; ring
          rw [hfn, unifExpect_sub, unifExpect_add, unifExpect_const_mul]
          rw [unifExpect_tripleBlock h ind piv (fun _ => 1),
            unifExpect_tripleBlock h (fun _ => 1) piv ind,
            unifExpect_tripleBlock h ind piv ind, unifExpect_const, hpiv_exp, hind_exp]
          ring
        · change unifExpect (fun x : BoolInput (3 ^ (h + 1)) =>
            if iterMaj3 (h + 1) x ≠ iterMaj3 (h + 1) (flipBit x (tripleIndexEquiv h (j, 2)))
            then (1 : ℝ) else 0) = (1 / 2 : ℝ) * coordInf (iterMaj3 h) j
          have hfn :
              (fun x : BoolInput (3 ^ (h + 1)) =>
                if iterMaj3 (h + 1) x ≠ iterMaj3 (h + 1) (flipBit x (tripleIndexEquiv h (j, 2)))
                then (1 : ℝ) else 0) =
              fun x =>
                ind (blockSlice x 0) * (1 : ℝ) * piv (blockSlice x 2) +
                (1 : ℝ) * ind (blockSlice x 1) * piv (blockSlice x 2) -
                2 * (ind (blockSlice x 0) * ind (blockSlice x 1) * piv (blockSlice x 2)) := by
            funext x
            have hs0 : blockSlice (flipBit x (tripleIndexEquiv h (j, (2 : Fin 3)))) 0 =
                blockSlice x 0 := hflip_other x 0 (by decide)
            have hs1 : blockSlice (flipBit x (tripleIndexEquiv h (j, (2 : Fin 3)))) 1 =
                blockSlice x 1 := hflip_other x 1 (by decide)
            have hs2 : blockSlice (flipBit x (tripleIndexEquiv h (j, (2 : Fin 3)))) 2 =
                flipBit (blockSlice x 2) j := hflip_same x
            have hsym : ∀ a b c : Bool, maj3 a b c = maj3 c a b := by
              intro a b c; cases a <;> cases b <;> cases c <;> rfl
            simp only [iterMaj3, hs0, hs1, hs2]
            have hsw :
                (if maj3 (iterMaj3 h (blockSlice x 0)) (iterMaj3 h (blockSlice x 1))
                    (iterMaj3 h (blockSlice x 2)) ≠
                  maj3 (iterMaj3 h (blockSlice x 0)) (iterMaj3 h (blockSlice x 1))
                    (iterMaj3 h (flipBit (blockSlice x 2) j))
                then (1 : ℝ) else 0) =
                (if maj3 (iterMaj3 h (blockSlice x 2)) (iterMaj3 h (blockSlice x 0))
                    (iterMaj3 h (blockSlice x 1)) ≠
                  maj3 (iterMaj3 h (flipBit (blockSlice x 2) j)) (iterMaj3 h (blockSlice x 0))
                    (iterMaj3 h (blockSlice x 1))
                then (1 : ℝ) else 0) := by
              simp only [hsym]
            rw [hsw, hmaj_piv]
            dsimp only [piv, ind]; ring
          rw [hfn, unifExpect_sub, unifExpect_add, unifExpect_const_mul]
          rw [unifExpect_tripleBlock h ind (fun _ => 1) piv,
            unifExpect_tripleBlock h (fun _ => 1) ind piv,
            unifExpect_tripleBlock h ind ind piv, unifExpect_const, hpiv_exp, hind_exp]
          ring
      unfold totalInf
      rw [Fintype.sum_equiv (tripleIndexEquiv h).symm
        (fun k => coordInf (iterMaj3 (h + 1)) k)
        (fun p : Fin (3 ^ h) × Fin 3 => coordInf (iterMaj3 (h + 1)) (tripleIndexEquiv h p))
        (fun k => by simp)]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ j : Fin (3 ^ h),
          ∑ r : Fin 3, coordInf (iterMaj3 (h + 1)) (tripleIndexEquiv h (j, r)) =
            (3 / 2 : ℝ) * coordInf (iterMaj3 h) j := by
        intro j
        simp_rw [hcoord j]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      simp_rw [hinner, ← Finset.mul_sum]
      change (3 / 2 : ℝ) * totalInf (iterMaj3 h) = (3 / 2 : ℝ) ^ (h + 1)
      rw [ih, pow_succ, mul_comm]

/-- Non-monotone parity function `PARITY_n(x) = (∑_i x_i) mod 2`. -/
def parityFn (n : ℕ) (x : BoolInput n) : Bool :=
  decide (((Finset.univ : Finset (Fin n)).filter (fun i => x i = true)).card % 2 = 1)

/-- Every coordinate of `PARITY_n` has influence `1`. -/
theorem parityFn_coordInf (n : ℕ) (i : Fin n) : coordInf (parityFn n) i = 1 := by
  unfold coordInf
  have h1 : (fun x : BoolInput n => if parityFn n x ≠ parityFn n (flipBit x i) then (1 : ℝ) else 0) =
      fun _ => 1 := by
    funext x
    have hrest :
        (Finset.univ.erase i).filter (fun j => flipBit x i j = true) =
          (Finset.univ.erase i).filter (fun j => x j = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hji, h⟩; exact ⟨hji, by rwa [flipBit_ne x hji] at h⟩
      · rintro ⟨hji, h⟩; exact ⟨hji, by rwa [flipBit_ne x hji]⟩
    have hsplit : ∀ y : BoolInput n,
        (Finset.univ.filter (fun j => y j = true)).card =
          ((Finset.univ.erase i).filter (fun j => y j = true)).card + (if y i = true then 1 else 0) := by
      intro y
      by_cases hy : y i = true
      · have hmem : i ∈ Finset.univ.filter (fun j => y j = true) := by simp [hy]
        have her : (Finset.univ.filter (fun j => y j = true)).erase i =
            (Finset.univ.erase i).filter (fun j => y j = true) := by
          ext j; simp [and_comm]
        rw [← Finset.card_erase_add_one hmem, her]
        simp only [hy, ↓reduceIte]
      · have heq : Finset.univ.filter (fun j => y j = true) =
            (Finset.univ.erase i).filter (fun j => y j = true) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · intro hj; exact ⟨fun hji => hy (hji ▸ hj), hj⟩
          · exact fun h => h.2
        rw [heq]
        simp [hy]
    have hne : parityFn n x ≠ parityFn n (flipBit x i) := by
      unfold parityFn
      rw [hsplit x, hsplit (flipBit x i), hrest, flipBit_self]
      cases x i
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false]
        intro heq
        have hiff := congrArg (· = true) heq
        simp only [decide_eq_true_eq] at hiff
        set c := ((Finset.univ.erase i).filter (fun j => x j = true)).card
        have h1 := hiff.mp; have h2 := hiff.mpr; omega
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero]
        intro heq
        have hiff := congrArg (· = true) heq
        simp only [decide_eq_true_eq] at hiff
        set c := ((Finset.univ.erase i).filter (fun j => x j = true)).card
        have h1 := hiff.mp; have h2 := hiff.mpr; omega
    simp [hne]
  rw [h1, unifExpect_const]

/-- **Non-Monotone Contrast (`PARITY_n`):**
`PARITY_n` is computed by a `2 ^ n`-leaf decision tree with `I(PARITY_n) = n = log₂ s`, proving
that monotonicity is strictly necessary for O'Donnell–Servedio's `I(T) ≤ √(log₂ s)` improvement. -/
theorem parityFn_totalInf (n : ℕ) :
    let T := fullTree n (parityFn n)
    T.leafSize = 2 ^ n ∧
    totalInf T.eval = (n : ℝ) ∧
    totalInf T.eval = Real.logb 2 (T.leafSize : ℝ) := by
  intro T
  have heval : T.eval = parityFn n := funext (fullTree_eval n (parityFn n))
  have hsz : T.leafSize = 2 ^ n := fullTree_leafSize n (parityFn n)
  have hinf : totalInf T.eval = (n : ℝ) := by
    rw [heval]
    unfold totalInf
    simp_rw [parityFn_coordInf]
    simp
  have hlog : Real.logb 2 (T.leafSize : ℝ) = (n : ℝ) := by
    rw [hsz, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  exact ⟨hsz, hinf, by rw [hinf, hlog]⟩

end PNP.OS07MonotoneDT
