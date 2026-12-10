/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.NisanZuckermanExtractorCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor

/-!
# Hoza–Lv (2025) `k`-Wise Probably Uniform PRG Core (`[MNT93]`, `[NN93]`, `[SSS95]`)

Core finite-probability (`ℚ`-valued), hashing, small-bias, moment-bound, and pseudorandom
partition infrastructure for William M. Hoza and Zelin Lv, *Fooling Near-Maximal Decision Trees*,
APPROX/RANDOM 2025 (`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.35`), ECCC Report
`TR25-003` Rev #1 (`https://eccc.weizmann.ac.il/report/2025/003/`):

1. **Rational Distribution Calculus, Parseval, & Independent Products (`Section 1`):**
   - `IsKWiseEpsBiased`, `prodSeqDist` (`ℚ`-valued independent finite product distributions with
     `expect_prodSeqDist_prod`), Boolean `parseval_eq`, rational Cauchy–Schwarz (`sq_sum_mul_le`),
     and Bernoulli inequalities.
2. **Inline `[MNT93]` Pairwise Uniform Hashing & Sampling (`Theorem 2.3` / `Rev #1 Theorem 2.4`,
   `Section 2`):**
   - Explicit `mntHash` over `GF(2^m)` (`m = max 1 (max q ℓ)`) using `2 * m` seed bits,
     proved pairwise uniform via field affine bijection (`mntHash_isPairwiseUniform`), plus the
     Chebyshev pairwise-uniformity sampling lemma (`pairwiseUniform_sampling_lemma`).
3. **Inline `[NN93]` `k`-Wise `γ`-Biased Generators & Junta/Conjunction Fooling (`Theorem 2.4`,
   `Lemma 2.5` / `Rev #1 Theorem 2.6`, `Lemma 2.7`, `Section 3`):**
   - Explicit Vandermonde `(1, α_i, ..., α_i^{k-1})` over `GF(2^m)` (`m = max 1 (Nat.clog 2 n)`,
     eliminating collision-degree issues) composed with `aghpBitGen` (`nnBitGen_isKWiseEpsBiased`),
     plus Fourier Parseval + Cauchy–Schwarz junta fooling (`kWiseEpsBiased_expect_sub_sq_le`,
     `kWiseEpsBiased_tvDist_sq_le`) and conjunction fooling (`kWiseEpsBiased_fools_conjunction`).
4. **Three-Way Characterization of `k`-Wise Probable Uniformity (`Proposition 3.1`, `Section 4`):**
   - `IsKWiseProbablyUniform` and the full 3-way equivalence (`prop3_1_equiv`) between `k`-junta
     lower expectation, marginal point-mass lower bound `(1 - ε) * 2^{-k}`, and mixture
     decomposition `(1 - ε) * U_k + ε * E`.
5. **Inline `[SSS95]` Moment Bound via `2`-Associated Stirling Numbers (`Theorem 4.3`,
   `Corollary 4.4`, `Section 5`):**
   - `assoc2Stirling` (`S_{≥2}(t, b)` counting partitions into blocks of size `≥ 2`), inline bound
     `S_{≥2}(t, b) ≤ ((7/10) t)^{t - b}` for `t ≥ 2`, `∑_{b=1}^{t/2} S_{≥2}(t, b) * t^{b - t} ≤ 1`,
     exact combinatorial proof of `[SSS95]` Theorem 4(III) (`theorem4_3_sss95_moment_bound`), and
     the near-`t`-wise independent tail bound (`corollary4_4_near_t_wise_tail`).
6. **Balanced Partition Generator & Generator Family (`Lemma 4.5`, `Lemma 4.1`, `Section 6`):**
   - Explicit `(k, k_0, δ)`-balanced partition generator (`lemma4_5_balancedPartitionGen`) with
     even positive `t` and `(r k / t)^{t / 2}` tail control, plus the repaired `k_0`-wise
     two-sided generator family (`lemma4_1_genFamily`, `Rev #1` / `APPROX/RANDOM '25 Lemma 19`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HL25ProbablyUniformPRGCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.GMRTV12PseudorandomRestrictCore

/-! ## Section 1: Rational Distribution Calculus, Independent Products, & Parseval -/

section DistAndParseval

/-- A distribution `D` on `{0, 1}^n` is **`k`-wise `γ`-biased** if every nonempty parity character
of weight at most `k` has expectation of magnitude at most `γ`. -/
def IsKWiseEpsBiased {n : Nat} (D : Dist (Fin n → Bool)) (k : Nat) (γ : ℚ) : Prop :=
  ∀ S : Finset (Fin n), S ≠ ∅ → S.card ≤ k → |expect D (chi S)| ≤ γ

/-- Every `γ`-biased distribution is `k`-wise `γ`-biased for any `k`. -/
theorem isEpsBiased_to_kWise {n : Nat} {D : Dist (Fin n → Bool)} {k : Nat} {γ : ℚ}
    (h : IsEpsBiased D γ) : IsKWiseEpsBiased D k γ :=
  fun S hne _ => h S hne

/-- `n`-wise `γ`-bias on `Fin n → Bool` is equivalent to `IsEpsBiased`. -/
theorem isKWiseEpsBiased_n_iff {n : Nat} {D : Dist (Fin n → Bool)} {γ : ℚ} :
    IsKWiseEpsBiased D n γ ↔ IsEpsBiased D γ := by
  constructor
  · intro h S hne
    exact h S hne (by simpa using Finset.card_le_univ S)
  · exact isEpsBiased_to_kWise

/-- Monotonicity of `IsKWiseEpsBiased` in `k` and `γ`. -/
theorem IsKWiseEpsBiased.mono {n : Nat} {D : Dist (Fin n → Bool)} {k₁ k₂ : Nat} {γ₁ γ₂ : ℚ}
    (h : IsKWiseEpsBiased D k₁ γ₁) (hk : k₂ ≤ k₁) (hγ : γ₁ ≤ γ₂) :
    IsKWiseEpsBiased D k₂ γ₂ :=
  fun S hne hcard => le_trans (h S hne (le_trans hcard hk)) hγ

/-- Expectation of a constant function is that constant. -/
theorem expect_const_rat {α : Type} [Fintype α] (D : Dist α) (c : ℚ) :
    expect D (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, D.sum_one, one_mul]

/-- Linearity of `expect` under addition. -/
theorem expect_add_rat {α : Type} [Fintype α] (D : Dist α) (f g : α → ℚ) :
    expect D (fun x => f x + g x) = expect D f + expect D g := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Linearity of `expect` under subtraction. -/
theorem expect_sub_rat {α : Type} [Fintype α] (D : Dist α) (f g : α → ℚ) :
    expect D (fun x => f x - g x) = expect D f - expect D g := by
  unfold expect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Linearity of `expect` under scalar multiplication. -/
theorem expect_smul_rat {α : Type} [Fintype α] (D : Dist α) (c : ℚ) (f : α → ℚ) :
    expect D (fun x => c * f x) = c * expect D f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Monotonicity of `expect` under pointwise inequality. -/
theorem expect_le_expect_rat {α : Type} [Fintype α] (D : Dist α) {f g : α → ℚ}
    (h : ∀ x, f x ≤ g x) : expect D f ≤ expect D g := by
  unfold expect
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (D.nonneg x)

/-- Nonnegativity of `expect` for nonnegative functions. -/
theorem expect_nonneg_rat {α : Type} [Fintype α] (D : Dist α) {f : α → ℚ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ expect D f := by
  unfold expect
  exact Finset.sum_nonneg fun x _ => mul_nonneg (D.nonneg x) (h x)

/-- Triangle inequality for `expect`: `|expect D f| ≤ expect D (fun x => |f x|)`. -/
theorem abs_expect_le_rat {α : Type} [Fintype α] (D : Dist α) (f : α → ℚ) :
    |expect D f| ≤ expect D (fun x => |f x|) := by
  unfold expect
  calc |∑ x : α, D.p x * f x|
      ≤ ∑ x : α, |D.p x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, D.p x * |f x| := Finset.sum_congr rfl fun x _ => by
        rw [abs_mul, abs_of_nonneg (D.nonneg x)]

/-- `probEvent D (fun x => decide (P x))` equals `expect` of the indicator. -/
theorem probEvent_decide_eq_expect {α : Type} [Fintype α] (D : Dist α) (P : α → Prop)
    [DecidablePred P] :
    probEvent D (fun x => decide (P x)) = expect D (fun x => if P x then 1 else 0) := by
  rw [probEvent_eq_expect_ite]
  congr 1; funext x; by_cases hx : P x <;> simp [hx]

/-- Union bound for two Boolean events under `D : Dist α`. -/
theorem probEvent_or_le {α : Type} [Fintype α] (D : Dist α) (E₁ E₂ : α → Bool) :
    probEvent D (fun x => E₁ x || E₂ x) ≤ probEvent D E₁ + probEvent D E₂ := by
  unfold probEvent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h1 : E₁ x = true <;> by_cases h2 : E₂ x = true <;> simp [h1, h2, D.nonneg x]

/-- Finite union bound over a `Finset ι` of Boolean events under `D : Dist α`. -/
theorem probEvent_any_le {α ι : Type} [Fintype α] (D : Dist α) (S : Finset ι)
    (E : ι → α → Bool) :
    probEvent D (fun x => S.attach.toList.any (fun i => E i.1 x)) ≤
      ∑ i ∈ S, probEvent D (E i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp [probEvent]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hsub : ∀ x : α,
          ((insert a s).attach.toList.any (fun i => E i.1 x) = true) →
          (E a x || s.attach.toList.any (fun i => E i.1 x)) = true := by
        intro x hx
        rw [List.any_eq_true] at hx
        obtain ⟨⟨i, hi⟩, _, hEi⟩ := hx
        rcases Finset.mem_insert.mp hi with rfl | his
        · simp [hEi]
        · have hany : s.attach.toList.any (fun j => E j.1 x) = true :=
            List.any_eq_true.mpr ⟨⟨i, his⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), hEi⟩
          simp [hany]
      exact le_trans (probEvent_mono D hsub)
        (le_trans (probEvent_or_le D _ _) (add_le_add le_rfl ih))

/-- Point-mass distribution on `Fin 0 → α`. -/
private def seqZeroDist (α : Type) [Fintype α] : Dist (Fin 0 → α) where
  p _ := 1
  nonneg _ := zero_le_one
  sum_one := by
    let e : (Fin 0 → α) ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => Fin.elim0
        left_inv := fun f => funext fun i => Fin.elim0 i
        right_inv := fun i => Fin.ext (by omega) }
    rw [Fintype.sum_equiv e (fun _ => (1 : ℚ)) (fun _ => (1 : ℚ)) (fun _ => rfl)]
    simp

/-- Independent finite product distribution `∏_{i < r} Ds i` over `Fin r → α`. -/
def prodSeqDist (α : Type) [Fintype α] :
    (r : Nat) → (Fin r → Dist α) → Dist (Fin r → α)
  | 0, _ => seqZeroDist α
  | r + 1, Ds =>
      { p := fun f => (Ds 0).p (f 0) * (prodSeqDist α r (fun i => Ds i.succ)).p (fun i => f i.succ)
        nonneg := fun f => mul_nonneg ((Ds 0).nonneg _)
          ((prodSeqDist α r (fun i => Ds i.succ)).nonneg _)
        sum_one := by
          let e : (Fin (r + 1) → α) ≃ α × (Fin r → α) :=
            { toFun := fun f => (f 0, fun i => f i.succ)
              invFun := fun p => Fin.cases p.1 p.2
              left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [Fintype.sum_equiv e
            (fun ω => (Ds 0).p (ω 0) *
              (prodSeqDist α r (fun i => Ds i.succ)).p (fun i => ω i.succ))
            (fun p => (Ds 0).p p.1 * (prodSeqDist α r (fun i => Ds i.succ)).p p.2)
            (fun _ => rfl)]
          rw [Fintype.sum_prod_type]
          calc ∑ a : α, ∑ g : Fin r → α,
                (Ds 0).p a * (prodSeqDist α r (fun i => Ds i.succ)).p g
              = ∑ a : α, (Ds 0).p a *
                  ∑ g : Fin r → α, (prodSeqDist α r (fun i => Ds i.succ)).p g := by
                refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
            _ = ∑ a : α, (Ds 0).p a := by
                refine Finset.sum_congr rfl fun a _ => by
                  rw [(prodSeqDist α r (fun i => Ds i.succ)).sum_one, mul_one]
            _ = 1 := (Ds 0).sum_one }

/-- Coordinate-product expectation factorization under `prodSeqDist`. -/
theorem expect_prodSeqDist_prod {α : Type} [Fintype α] :
    ∀ (r : Nat) (Ds : Fin r → Dist α) (g : Fin r → α → ℚ),
      expect (prodSeqDist α r Ds) (fun f => ∏ i : Fin r, g i (f i)) =
        ∏ i : Fin r, expect (Ds i) (g i)
  | 0, _, _ => by
      let e : (Fin 0 → α) ≃ Fin 1 :=
        { toFun := fun _ => 0
          invFun := fun _ => Fin.elim0
          left_inv := fun f => funext fun i => Fin.elim0 i
          right_inv := fun i => Fin.ext (by omega) }
      unfold expect prodSeqDist seqZeroDist
      dsimp only
      rw [Fintype.sum_equiv e (fun _ => (1 : ℚ) * ∏ i : Fin 0, _) (fun _ => (1 : ℚ))
        (fun _ => by simp)]
      simp
  | r + 1, Ds, g => by
      let e : (Fin (r + 1) → α) ≃ α × (Fin r → α) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      unfold expect
      rw [Fintype.sum_equiv e
        (fun ω => (prodSeqDist α (r + 1) Ds).p ω * ∏ i : Fin (r + 1), g i (ω i))
        (fun p => (Ds 0).p p.1 * (prodSeqDist α r (fun i => Ds i.succ)).p p.2 *
          (g 0 p.1 * ∏ i : Fin r, g i.succ (p.2 i)))
        (fun f => by
          dsimp only [e, prodSeqDist]
          rw [Fin.prod_univ_succ]
          rfl)]
      rw [Fintype.sum_prod_type]
      have ih := expect_prodSeqDist_prod r (fun i => Ds i.succ) (fun i => g i.succ)
      unfold expect at ih
      calc ∑ a : α, ∑ h : Fin r → α,
            (Ds 0).p a * (prodSeqDist α r (fun i => Ds i.succ)).p h *
              (g 0 a * ∏ i : Fin r, g i.succ (h i))
          = ∑ a : α, ((Ds 0).p a * g 0 a) *
              (∑ h : Fin r → α,
                (prodSeqDist α r (fun i => Ds i.succ)).p h * ∏ i : Fin r, g i.succ (h i)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => by ring
        _ = (∑ a : α, (Ds 0).p a * g 0 a) * ∏ i : Fin r, expect (Ds i.succ) (g i.succ) := by
            rw [ih, ← Finset.sum_mul]; rfl
        _ = ∏ i : Fin (r + 1), expect (Ds i) (g i) := by
            rw [Fin.prod_univ_succ]; rfl

/-- `prodSeqDist α r (fun _ => unifDist α)` equals `unifDist (Fin r → α)`. -/
theorem prodSeqDist_unif {α : Type} [Fintype α] [Nonempty α] :
    ∀ r : Nat, prodSeqDist α r (fun _ => unifDist α) = unifDist (Fin r → α)
  | 0 => by
      ext f
      simp [prodSeqDist, seqZeroDist, unifDist, Fintype.card_pi]
  | r + 1 => by
      ext f
      dsimp only [prodSeqDist]
      rw [prodSeqDist_unif r]
      simp only [unifDist_apply, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, pow_succ, Nat.cast_mul, mul_inv]
      ring

/-- Exact Boolean Parseval identity over `ℚ`:
`𝔼_U[f(x)^2] = ∑_{S ⊆ [n]} f̂(S)^2`. -/
theorem parseval_eq {n : Nat} (f : (Fin n → Bool) → ℚ) :
    expect (unifDist (Fin n → Bool)) (fun x => f x ^ 2) =
      ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 := by
  have h1 : expect (unifDist (Fin n → Bool)) (fun x => f x ^ 2) =
      expect (unifDist (Fin n → Bool))
        (fun x => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          (fourierCoeff f S * fourierCoeff f T) * (chi S x * chi T x)) := by
    congr 1; funext x
    rw [sq, fourier_inversion f x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [h1]
  unfold expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : (∑ S : Finset (Fin n), ∑ x : Fin n → Bool,
      ∑ T : Finset (Fin n),
        (unifDist (Fin n → Bool)).p x * ((fourierCoeff f S * fourierCoeff f T) *
          (chi S x * chi T x))) =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (fourierCoeff f S * fourierCoeff f T) *
          expect (unifDist (Fin n → Bool)) (fun x => chi S x * chi T x) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hswap]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hterm : ∀ T : Finset (Fin n),
      (fourierCoeff f S * fourierCoeff f T) *
          expect (unifDist (Fin n → Bool)) (fun x => chi S x * chi T x) =
        if T = S then fourierCoeff f S ^ 2 else 0 := by
    intro T
    rw [expect_unif_chi_mul]
    by_cases hST : S = T
    · subst hST; simp [sq]
    · have hTS : T ≠ S := Ne.symm hST
      simp [hST, hTS]
  simp_rw [hterm]
  simp [Finset.sum_ite_eq']

/-- Cauchy–Schwarz inequality for finite sums over `ℚ`. -/
theorem sq_sum_mul_le {ι : Type} (s : Finset ι) (u v : ι → ℚ) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 =
      2 * ((∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) - (∑ i ∈ s, u i * v i) ^ 2) := by
    have hexp : ∀ i j : ι,
        (u i * v j - u j * v i) ^ 2 =
          u i ^ 2 * v j ^ 2 + u j ^ 2 * v i ^ 2 - 2 * (u i * v i) * (u j * v j) := fun i j => by
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i ∈ s, ∑ j ∈ s, u i ^ 2 * v j ^ 2) =
        (∑ i ∈ s, u i ^ 2) * (∑ j ∈ s, v j ^ 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : (∑ i ∈ s, ∑ j ∈ s, u j ^ 2 * v i ^ 2) =
        (∑ i ∈ s, u i ^ 2) * (∑ j ∈ s, v j ^ 2) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h3 : (∑ i ∈ s, ∑ j ∈ s, 2 * (u i * v i) * (u j * v j)) =
        2 * (∑ i ∈ s, u i * v i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, h3]; ring
  linarith

/-- Bernoulli's inequality in `ℚ`: for `0 ≤ x ≤ 1` and `r : Nat`, `1 - r * x ≤ (1 - x) ^ r`. -/
theorem bernoulli_one_sub_le {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ r : Nat, 1 - (r : ℚ) * x ≤ (1 - x) ^ r
  | 0 => by simp
  | r + 1 => by
      have ih := bernoulli_one_sub_le hx0 hx1 r
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have hmul : (1 - (r : ℚ) * x) * (1 - x) ≤ (1 - x) ^ (r + 1) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih h1x
      have hrx : 0 ≤ (r : ℚ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg r) (sq_nonneg x)
      push_cast
      linarith

/-- Corollary of Bernoulli's inequality: for `0 ≤ ε ≤ 1` and `1 ≤ r`,
`1 - ε ≤ (1 - ε / r) ^ r`. -/
theorem one_sub_div_pow_ge {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {r : Nat} (hr : 1 ≤ r) :
    1 - ε ≤ (1 - ε / r) ^ r := by
  have hrpos : (0 : ℚ) < r := by exact_mod_cast hr
  have hx0 : 0 ≤ ε / r := div_nonneg hε0 (le_of_lt hrpos)
  have hx1 : ε / r ≤ 1 := div_le_one_of_le₀ (le_trans hε1 (by exact_mod_cast hr)) (le_of_lt hrpos)
  have h := bernoulli_one_sub_le hx0 hx1 r
  have hrne : (r : ℚ) ≠ 0 := ne_of_gt hrpos
  rwa [mul_div_cancel₀ _ hrne] at h

end DistAndParseval

/-! ## Section 2: Inline `[MNT93]` Pairwise Uniform Hashing & Sampling (`Thm 2.3`, `Rev #1 Lem 2.5`) -/

section PairwiseUniformHash

/-- A family `eval : S → α → β` with seed distribution `H : Dist S` is **pairwise uniform** if
each individual output `eval s x` is uniform on `β` and every pair `(eval s x₁, eval s x₂)`
with `x₁ ≠ x₂` is uniformly distributed on `β × β`. -/
def IsPairwiseUniformFamily {S α β : Type} [Fintype S] [Fintype α] [Fintype β]
    [DecidableEq β] [Nonempty β] (H : Dist S) (eval : S → α → β) : Prop :=
  (∀ x : α, mapDist (fun s => eval s x) H = unifDist β) ∧
  (∀ x₁ x₂ : α, x₁ ≠ x₂ → mapDist (fun s => (eval s x₁, eval s x₂)) H = unifDist (β × β))

/-- Seed length `2 * max 1 (max q ℓ)` for the `[MNT93]` affine hash family over `GF(2^m)`. -/
def mntHashSeedLen (q ℓ : Nat) : Nat :=
  2 * max 1 (max q ℓ)

/-- Seed length bound `mntHashSeedLen q ℓ ≤ 2 * (q + ℓ + 1)`. -/
theorem mntHashSeedLen_le (q ℓ : Nat) : mntHashSeedLen q ℓ ≤ 2 * (q + ℓ + 1) := by
  unfold mntHashSeedLen
  omega

-- Embed `Fin q → Bool` into `Fin m → Bool` (`q ≤ m`) by zero-padding.
private def padBits (q m : Nat) (x : Fin q → Bool) : Fin m → Bool :=
  fun j => if h : j.1 < q then x ⟨j.1, h⟩ else false

private theorem padBits_injective (q m : Nat) (hqm : q ≤ m) :
    Function.Injective (padBits q m) := by
  intro x₁ x₂ heq
  funext i
  have hi := congrFun heq ⟨i.1, lt_of_lt_of_le i.isLt hqm⟩
  simpa [padBits, i.isLt] using hi

-- Project `Fin m → Bool` onto `Fin ℓ → Bool` (`ℓ ≤ m`) by taking the first `ℓ` bits.
private def truncBits (m ℓ : Nat) (hℓm : ℓ ≤ m) (y : Fin m → Bool) : Fin ℓ → Bool :=
  fun j => y ⟨j.1, lt_of_lt_of_le j.isLt hℓm⟩

-- Fiber cardinality of `truncBits m ℓ hℓm` is `2 ^ (m - ℓ)` for every target string.
private theorem truncBits_fiber_card (m ℓ : Nat) (hℓm : ℓ ≤ m) (z : Fin ℓ → Bool) :
    (Finset.univ.filter (fun y : Fin m → Bool => truncBits m ℓ hℓm y = z)).card = 2 ^ (m - ℓ) := by
  let e : (Fin (m - ℓ) → Bool) ≃ { y : Fin m → Bool // truncBits m ℓ hℓm y = z } :=
    { toFun := fun w =>
        ⟨fun i => if h : i.1 < ℓ then z ⟨i.1, h⟩ else w ⟨i.1 - ℓ, by omega⟩, by
          funext j; simp [truncBits, j.isLt]⟩
      invFun := fun y j => y.1 ⟨ℓ + j.1, by omega⟩
      left_inv := fun w => by
        funext j
        have hnot : ¬ (ℓ + j.1 < ℓ) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      right_inv := fun ⟨y, hy⟩ => by
        ext i
        by_cases h : i.1 < ℓ
        · simp only [h, ↓reduceDIte]
          have hi := congrFun hy ⟨i.1, h⟩
          simpa [truncBits] using hi.symm
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  rw [← Fintype.card_subtype]
  calc Fintype.card { y : Fin m → Bool // truncBits m ℓ hℓm y = z }
      = Fintype.card (Fin (m - ℓ) → Bool) := (Fintype.card_congr e).symm
    _ = 2 ^ (m - ℓ) := by simp [Fintype.card_pi]

-- Split `Fin (2 * d) → Bool` into `(Fin d → Bool) × (Fin d → Bool)`.
private def splitDoubleBitsMNT (d : Nat) :
    (Fin (2 * d) → Bool) ≃ (Fin d → Bool) × (Fin d → Bool) where
  toFun s := (fun j => s ⟨j.1, by omega⟩, fun j => s ⟨d + j.1, by omega⟩)
  invFun p i := if h : i.1 < d then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - d, by omega⟩
  left_inv s := by
    funext i
    by_cases h : i.1 < d
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, v⟩; ext j
    · simp [j.isLt]
    · have hnot : ¬ (d + j.1 < d) := by omega
      simp only [hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega

/-- Explicit `[MNT93]` affine hash family `mntHash q ℓ : (Fin (2 * m) → Bool) → (Fin q → Bool) →
(Fin ℓ → Bool)`, where `m = max 1 (max q ℓ)`. Maps seed `(a, b) ∈ GF(2^m)^2` to
`x ↦ trunc_ℓ(a * pad_m(x) + b)`. -/
noncomputable def mntHash (q ℓ : Nat) (seed : Fin (mntHashSeedLen q ℓ) → Bool)
    (x : Fin q → Bool) : Fin ℓ → Bool :=
  let m := max 1 (max q ℓ)
  let hm : 0 < m := by omega
  let hℓm : ℓ ≤ m := by omega
  let ab := splitDoubleBitsMNT m seed
  let a : GaloisField 2 m := bitsToGF2Equiv m hm ab.1
  let b : GaloisField 2 m := bitsToGF2Equiv m hm ab.2
  let ax : GaloisField 2 m := bitsToGF2Equiv m hm (padBits q m x)
  truncBits m ℓ hℓm ((bitsToGF2Equiv m hm).symm (a * ax + b))

/-- **`[MNT93]` Pairwise Uniformity Theorem (`Theorem 2.3` / `Rev #1 Theorem 2.4`):**
For every `q, ℓ : Nat`, `mntHash q ℓ` over a uniform `mntHashSeedLen q ℓ`-bit seed is a
pairwise uniform family of hash functions `(Fin q → Bool) → (Fin ℓ → Bool)`. -/
theorem mntHash_isPairwiseUniform (q ℓ : Nat) :
    IsPairwiseUniformFamily (unifDist (Fin (mntHashSeedLen q ℓ) → Bool)) (mntHash q ℓ) := by
  let m := max 1 (max q ℓ)
  have hm : 0 < m := by omega
  have hqm : q ≤ m := by omega
  have hℓm : ℓ ≤ m := by omega
  let eSeed : (Fin (mntHashSeedLen q ℓ) → Bool) ≃ (GaloisField 2 m × GaloisField 2 m) :=
    (splitDoubleBitsMNT m).trans (Equiv.prodCongr (bitsToGF2Equiv m hm) (bitsToGF2Equiv m hm))
  let post : GaloisField 2 m → (Fin ℓ → Bool) :=
    fun z => truncBits m ℓ hℓm ((bitsToGF2Equiv m hm).symm z)
  have hpost_reg : ∀ w : Fin ℓ → Bool,
      (Finset.univ.filter (fun z : GaloisField 2 m => post z = w)).card = 2 ^ (m - ℓ) := by
    intro w
    have hbij : (Finset.univ.filter (fun z : GaloisField 2 m => post z = w)).card =
        (Finset.univ.filter (fun y : Fin m → Bool => truncBits m ℓ hℓm y = w)).card := by
      refine Finset.card_bij (fun z _ => (bitsToGF2Equiv m hm).symm z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hz
      · intro z₁ _ z₂ _ heq; exact (bitsToGF2Equiv m hm).symm.injective heq
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨bitsToGF2Equiv m hm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [post] using hy
        · simp
    rw [hbij, truncBits_fiber_card m ℓ hℓm w]
  constructor
  · intro x
    let ax := bitsToGF2Equiv m hm (padBits q m x)
    let eval1 : GaloisField 2 m × GaloisField 2 m → GaloisField 2 m := fun p => p.1 * ax + p.2
    have hcomp : mapDist (fun s => mntHash q ℓ s x)
          (unifDist (Fin (mntHashSeedLen q ℓ) → Bool)) =
        mapDist post (mapDist eval1 (mapDist eSeed
          (unifDist (Fin (mntHashSeedLen q ℓ) → Bool)))) := by
      rw [mapDist_comp, mapDist_comp]; rfl
    rw [hcomp, mapDist_unif_of_bijective eSeed eSeed.bijective]
    have heval1 : mapDist eval1 (unifDist (GaloisField 2 m × GaloisField 2 m)) =
        unifDist (GaloisField 2 m) := by
      refine mapDist_unif_of_regular eval1 (Fintype.card (GaloisField 2 m)) fun y => ?_
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval1] at hp₁ hp₂
        ext1
        · exact heq
        · have h1 := hp₁; rw [heq] at h1; exact add_left_cancel (h1.trans hp₂.symm)
      · intro a _
        refine ⟨(a, y - a * ax), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        dsimp only [eval1]; ring
    rw [heval1]
    exact mapDist_unif_of_regular post (2 ^ (m - ℓ)) hpost_reg
  · intro x₁ x₂ hne
    let ax₁ := bitsToGF2Equiv m hm (padBits q m x₁)
    let ax₂ := bitsToGF2Equiv m hm (padBits q m x₂)
    have hane : ax₁ ≠ ax₂ := fun heq =>
      hne (padBits_injective q m hqm ((bitsToGF2Equiv m hm).injective heq))
    let affBij : (GaloisField 2 m × GaloisField 2 m) → (GaloisField 2 m × GaloisField 2 m) :=
      fun p => (p.1 * ax₁ + p.2, p.1 * ax₂ + p.2)
    have hbij : Function.Bijective affBij := by
      let inv : (GaloisField 2 m × GaloisField 2 m) → (GaloisField 2 m × GaloisField 2 m) :=
        fun q => let a := (q.1 - q.2) * (ax₁ - ax₂)⁻¹; (a, q.1 - a * ax₁)
      have hne0 : ax₁ - ax₂ ≠ 0 := sub_ne_zero.mpr hane
      refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun p => ?_, fun q => ?_⟩
      · have ha : ((p.1 * ax₁ + p.2) - (p.1 * ax₂ + p.2)) * (ax₁ - ax₂)⁻¹ = p.1 := by
          calc ((p.1 * ax₁ + p.2) - (p.1 * ax₂ + p.2)) * (ax₁ - ax₂)⁻¹
              = (p.1 * (ax₁ - ax₂)) * (ax₁ - ax₂)⁻¹ := by ring
            _ = p.1 := by rw [mul_assoc, mul_inv_cancel₀ hne0, mul_one]
        ext1
        · exact ha
        · dsimp only [inv]; rw [ha]; ring
      · dsimp only [affBij, inv]
        ext1
        · ring
        · have hsub : ((q.1 - q.2) * (ax₁ - ax₂)⁻¹) * (ax₂ - ax₁) = -(q.1 - q.2) := by
            calc ((q.1 - q.2) * (ax₁ - ax₂)⁻¹) * (ax₂ - ax₁)
                = -(q.1 - q.2) * ((ax₁ - ax₂) * (ax₁ - ax₂)⁻¹) := by ring
              _ = -(q.1 - q.2) := by rw [mul_inv_cancel₀ hne0, mul_one]
          calc ((q.1 - q.2) * (ax₁ - ax₂)⁻¹) * ax₂ +
                (q.1 - ((q.1 - q.2) * (ax₁ - ax₂)⁻¹) * ax₁)
              = q.1 + ((q.1 - q.2) * (ax₁ - ax₂)⁻¹) * (ax₂ - ax₁) := by ring
            _ = q.1 + -(q.1 - q.2) := by rw [hsub]
            _ = q.2 := by ring
    let post2 : GaloisField 2 m × GaloisField 2 m → (Fin ℓ → Bool) × (Fin ℓ → Bool) :=
      fun z => (post z.1, post z.2)
    have hcomp : mapDist (fun s => (mntHash q ℓ s x₁, mntHash q ℓ s x₂))
          (unifDist (Fin (mntHashSeedLen q ℓ) → Bool)) =
        mapDist post2 (mapDist affBij (mapDist eSeed
          (unifDist (Fin (mntHashSeedLen q ℓ) → Bool)))) := by
      rw [mapDist_comp, mapDist_comp]; rfl
    rw [hcomp, mapDist_unif_of_bijective eSeed eSeed.bijective,
      mapDist_unif_of_bijective affBij hbij]
    refine mapDist_unif_of_regular post2 (2 ^ (m - ℓ) * 2 ^ (m - ℓ)) fun w => ?_
    have hset : (Finset.univ.filter fun z : GaloisField 2 m × GaloisField 2 m => post2 z = w) =
        (Finset.univ.filter fun z₁ => post z₁ = w.1) ×ˢ
        (Finset.univ.filter fun z₂ => post z₂ = w.2) := by
      ext z; simp [post2, Prod.ext_iff]
    rw [hset, Finset.card_product, hpost_reg w.1, hpost_reg w.2]

/-- **Pairwise Uniformity Sampling Lemma (`Rev #1 Lemma 2.5`):**
Let `(H, eval)` be a pairwise uniform family of hash functions `(Fin q → Bool) → (Fin ℓ → Bool)`
and `f : (Fin ℓ → Bool) → ℚ` be `{0, 1}`-valued with `μ = 𝔼_U[f] > 0`. Then for `ε > 0`,
`Pr_{h ∼ H}[|𝔼_x[f(h(x))] - μ| ≥ ε * μ] ≤ 1 / (2^q * ε^2 * μ)`. -/
theorem pairwiseUniform_sampling_lemma {S : Type} [Fintype S] {q ℓ : Nat}
    {H : Dist S} {eval : S → (Fin q → Bool) → (Fin ℓ → Bool)}
    (hPU : IsPairwiseUniformFamily H eval)
    (f : (Fin ℓ → Bool) → ℚ) (hf01 : ∀ y, f y = 0 ∨ f y = 1)
    {ε : ℚ} (hε : 0 < ε) (hμ : 0 < expect (unifDist (Fin ℓ → Bool)) f) :
    probEvent H (fun s => decide (ε * expect (unifDist (Fin ℓ → Bool)) f ≤
        |expect (unifDist (Fin q → Bool)) (fun x => f (eval s x)) -
          expect (unifDist (Fin ℓ → Bool)) f|)) ≤
      1 / ((2 : ℚ) ^ q * ε ^ 2 * expect (unifDist (Fin ℓ → Bool)) f) := by
  let μ := expect (unifDist (Fin ℓ → Bool)) f
  let Z : (Fin q → Bool) → S → ℚ := fun x s => f (eval s x)
  have hZmean : ∀ x : Fin q → Bool, expect H (Z x) = μ := fun x => by
    have h1 : expect H (Z x) = expect (mapDist (fun s => eval s x) H) f :=
      (expect_mapDist (fun s => eval s x) H f).symm
    rw [h1, hPU.1 x]
  have hZsq : ∀ x : Fin q → Bool, expect H (fun s => Z x s ^ 2) = μ := fun x => by
    have heq : (fun s => Z x s ^ 2) = Z x := by
      funext s
      rcases hf01 (eval s x) with h0 | h1
      · simp [Z, h0]
      · simp [Z, h1]
    rw [heq, hZmean x]
  have hZpair : ∀ x₁ x₂ : Fin q → Bool, x₁ ≠ x₂ →
      expect H (fun s => Z x₁ s * Z x₂ s) = μ ^ 2 := fun x₁ x₂ hne => by
    have h1 : expect H (fun s => Z x₁ s * Z x₂ s) =
        expect (mapDist (fun s => (eval s x₁, eval s x₂)) H) (fun p => f p.1 * f p.2) :=
      (expect_mapDist (fun s => (eval s x₁, eval s x₂)) H (fun p => f p.1 * f p.2)).symm
    rw [h1, hPU.2 x₁ x₂ hne, ← prodDist_unif]
    unfold expect prodDist
    rw [Fintype.sum_prod_type]
    calc ∑ y₁ : Fin ℓ → Bool, ∑ y₂ : Fin ℓ → Bool,
          (unifDist (Fin ℓ → Bool)).p y₁ * (unifDist (Fin ℓ → Bool)).p y₂ * (f y₁ * f y₂)
        = (∑ y₁ : Fin ℓ → Bool, (unifDist (Fin ℓ → Bool)).p y₁ * f y₁) *
          (∑ y₂ : Fin ℓ → Bool, (unifDist (Fin ℓ → Bool)).p y₂ * f y₂) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => by ring
      _ = μ ^ 2 := by rw [sq]; rfl
  have hcov : ∀ x₁ x₂ : Fin q → Bool,
      expect H (fun s => (Z x₁ s - μ) * (Z x₂ s - μ)) = if x₁ = x₂ then μ * (1 - μ) else 0 := by
    intro x₁ x₂
    have hexp : (fun s => (Z x₁ s - μ) * (Z x₂ s - μ)) =
        fun s => Z x₁ s * Z x₂ s + (-(μ * Z x₁ s) + (-(μ * Z x₂ s) + μ ^ 2)) := by
      funext s; ring
    rw [hexp, expect_add_rat, expect_add_rat, expect_add_rat]
    have hs1 : expect H (fun s => -(μ * Z x₁ s)) = -μ ^ 2 := by
      have := expect_smul_rat H (-μ) (Z x₁)
      simpa [neg_mul, hZmean x₁, sq] using this
    have hs2 : expect H (fun s => -(μ * Z x₂ s)) = -μ ^ 2 := by
      have := expect_smul_rat H (-μ) (Z x₂)
      simpa [neg_mul, hZmean x₂, sq] using this
    rw [hs1, hs2, expect_const_rat]
    by_cases heq : x₁ = x₂
    · subst heq
      simp only [↓reduceIte]
      have hsq : expect H (fun s => Z x₁ s * Z x₁ s) = μ := by
        simpa [sq] using hZsq x₁
      rw [hsq]; ring
    · simp only [heq, ↓reduceIte, hZpair x₁ x₂ heq]; ring
  have hμ1 : μ ≤ 1 := by
    have hle : ∀ y, f y ≤ 1 := fun y => by
      rcases hf01 y with h0 | h1
      · norm_num [h0]
      · norm_num [h1]
    calc μ ≤ expect (unifDist (Fin ℓ → Bool)) (fun _ => 1) := expect_le_expect_rat _ hle
      _ = 1 := expect_const_rat _ 1
  have hcard : (Fintype.card (Fin q → Bool) : ℚ) = (2 : ℚ) ^ q := by
    simp [Fintype.card_pi]
  have hvar : expect H (fun s => (expect (unifDist (Fin q → Bool)) (fun x => Z x s) - μ) ^ 2) ≤
      μ / (2 : ℚ) ^ q := by
    have hdiff : ∀ s, expect (unifDist (Fin q → Bool)) (fun x => Z x s) - μ =
        ((2 : ℚ) ^ q)⁻¹ * ∑ x : Fin q → Bool, (Z x s - μ) := by
      intro s
      unfold expect
      simp_rw [unifDist_apply, hcard]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hcard, mul_sub]
      have hne2 : (2 : ℚ) ^ q ≠ 0 := by positivity
      rw [← mul_assoc, inv_mul_cancel₀ hne2, one_mul]
    have hsq_eq : (fun s => (expect (unifDist (Fin q → Bool)) (fun x => Z x s) - μ) ^ 2) =
        fun s => (((2 : ℚ) ^ q)⁻¹) ^ 2 *
          ∑ x₁ : Fin q → Bool, ∑ x₂ : Fin q → Bool, (Z x₁ s - μ) * (Z x₂ s - μ) := by
      funext s
      rw [hdiff s, mul_pow]
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.mul_sum _ _ _
    rw [hsq_eq, expect_smul_rat]
    have hex_sum : expect H (fun s => ∑ x₁ : Fin q → Bool, ∑ x₂ : Fin q → Bool,
        (Z x₁ s - μ) * (Z x₂ s - μ)) = (2 : ℚ) ^ q * (μ * (1 - μ)) := by
      calc expect H (fun s => ∑ x₁ : Fin q → Bool, ∑ x₂ : Fin q → Bool,
            (Z x₁ s - μ) * (Z x₂ s - μ))
          = ∑ s : S, ∑ x₁ : Fin q → Bool, H.p s * ∑ x₂ : Fin q → Bool,
              (Z x₁ s - μ) * (Z x₂ s - μ) := by
            unfold expect
            refine Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
        _ = ∑ x₁ : Fin q → Bool, ∑ s : S, ∑ x₂ : Fin q → Bool,
              H.p s * ((Z x₁ s - μ) * (Z x₂ s - μ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun s _ =>
              Finset.mul_sum _ _ _
        _ = ∑ x₁ : Fin q → Bool, ∑ x₂ : Fin q → Bool,
              expect H (fun s => (Z x₁ s - μ) * (Z x₂ s - μ)) := by
            refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
        _ = ∑ x₁ : Fin q → Bool, ∑ x₂ : Fin q → Bool,
              (if x₁ = x₂ then μ * (1 - μ) else 0) := by
            refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => hcov x₁ x₂
        _ = (2 : ℚ) ^ q * (μ * (1 - μ)) := by
            simp [Finset.sum_ite_eq, hcard]
    rw [hex_sum]
    have hle1 : μ * (1 - μ) ≤ μ := by nlinarith [hμ, hμ1]
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ q := by positivity
    calc (((2 : ℚ) ^ q)⁻¹) ^ 2 * ((2 : ℚ) ^ q * (μ * (1 - μ)))
        = (μ * (1 - μ)) / (2 : ℚ) ^ q := by
          have hne2 : (2 : ℚ) ^ q ≠ 0 := ne_of_gt hpos2
          field_simp [hne2]
      _ ≤ μ / (2 : ℚ) ^ q := div_le_div_of_nonneg_right hle1 (le_of_lt hpos2)
  let c : ℚ := (ε * μ) ^ 2
  have hcpos : 0 < c := by positivity
  have hmono : probEvent H (fun s => decide (ε * μ ≤ |expect (unifDist (Fin q → Bool))
        (fun x => f (eval s x)) - μ|)) ≤
      probEvent H (fun s => decide (c ≤
        (expect (unifDist (Fin q → Bool)) (fun x => Z x s) - μ) ^ 2)) := by
    refine probEvent_mono H fun s hs => ?_
    rw [decide_eq_true_eq] at hs ⊢
    dsimp only [c]
    have hsq_le : (ε * μ) ^ 2 ≤ |expect (unifDist (Fin q → Bool)) (fun x => Z x s) - μ| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs 2
    rwa [sq_abs] at hsq_le
  have hmk := markov_probEvent H
    (fun s => (expect (unifDist (Fin q → Bool)) (fun x => Z x s) - μ) ^ 2)
    (fun _ => sq_nonneg _) (c := c)
  have hdiv : probEvent H (fun s => decide (c ≤
      (expect (unifDist (Fin q → Bool)) (fun x => Z x s) - μ) ^ 2)) ≤ (μ / (2 : ℚ) ^ q) / c :=
    (le_div_iff₀' hcpos).mpr (le_trans hmk hvar)
  refine le_trans hmono (le_trans hdiv (le_of_eq ?_))
  have hne2 : (2 : ℚ) ^ q ≠ 0 := by positivity
  have hneε : ε ≠ 0 := ne_of_gt hε
  have hneμ : μ ≠ 0 := ne_of_gt hμ
  dsimp only [c, μ]
  field_simp [hne2, hneε, hneμ]

end PairwiseUniformHash

/-! ## Section 3: Inline `[NN93]` `k`-Wise `γ`-Biased Generators & Junta/Conjunction Fooling -/

section SmallBiasVandermonde

/-- Field extension degree `m = max 1 (Nat.clog 2 n)` for `[NN93]` Vandermonde coordinates
over `GF(2^m)`. Always satisfies `0 < m` and `n ≤ 2 ^ m`. -/
def nnFieldDeg (n : Nat) : Nat :=
  max 1 (Nat.clog 2 n)

private theorem nnFieldDeg_pos (n : Nat) : 0 < nnFieldDeg n := by
  unfold nnFieldDeg; omega

private theorem le_two_pow_nnFieldDeg (n : Nat) : n ≤ 2 ^ nnFieldDeg n := by
  unfold nnFieldDeg
  exact le_trans (Nat.le_pow_clog (by decide : 1 < 2) n)
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right _ _))

-- Split `Fin (k * d) → Bool` into `Fin k → Fin d → Bool`.
private def splitMulBits (k d : Nat) : (Fin (k * d) → Bool) ≃ (Fin k → Fin d → Bool) where
  toFun s r j := s ⟨r.1 * d + j.1, by
    have h1 : r.1 * d + j.1 < r.1 * d + d := Nat.add_lt_add_left j.isLt _
    have h2 : r.1 * d + d = (r.1 + 1) * d := by ring
    have h3 : (r.1 + 1) * d ≤ k * d := Nat.mul_le_mul_right d r.isLt
    omega⟩
  invFun f i :=
    if hd0 : d = 0 then
      False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt (by rw [hd0, Nat.mul_zero])))
    else
      have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hlt : i.1 < d * k := Nat.mul_comm k d ▸ i.isLt
      f ⟨i.1 / d, Nat.div_lt_of_lt_mul hlt⟩ ⟨i.1 % d, Nat.mod_lt i.1 hdpos⟩
  left_inv s := by
    funext i
    by_cases hd0 : d = 0
    · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt (by rw [hd0, Nat.mul_zero])))
    · simp only [hd0, ↓reduceDIte]
      congr 1; ext; dsimp
      have hdm := Nat.div_add_mod i.1 d
      rw [Nat.mul_comm] at hdm; exact hdm
  right_inv f := by
    funext r j
    have hd0 : d ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
    simp only [hd0, ↓reduceDIte]
    have hdiv : (r.1 * d + j.1) / d = r.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hd0),
        Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (r.1 * d + j.1) % d = j.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    congr 1 <;> ext <;> [exact hdiv; exact hmod]

/-- Vandermonde row `(1, α_i, ..., α_i^{k-1})` over `GF(2^m)` (`m = nnFieldDeg n`) encoded as a
`(k * m)`-bit Boolean vector (`Fin (k * nnFieldDeg n) → Bool`). -/
noncomputable def nnVandermondeRow (n k : Nat) (i : Fin n) : Fin (k * nnFieldDeg n) → Bool :=
  let m := nnFieldDeg n
  let hm := nnFieldDeg_pos n
  let pts : Fin (2 ^ m) ≃ GaloisField 2 m :=
    (Fintype.equivFinOfCardEq (card_galoisField_two hm)).symm
  let α : GaloisField 2 m := pts ⟨i.1, lt_of_lt_of_le i.isLt (le_two_pow_nnFieldDeg n)⟩
  (splitMulBits k m).symm (fun j => (bitsToGF2Equiv m hm).symm (α ^ j.1))

/-- Bitwise inner product mod 2 of two Boolean vectors. -/
def xorDotBits {N : Nat} (v y : Fin N → Bool) : Bool :=
  (List.finRange N).foldl (fun acc r => xor acc (v r && y r)) false

private theorem foldl_xor_boolSign {ι : Type} (xs : List ι) (init : Bool) (g : ι → Bool) :
    boolSign (xs.foldl (fun acc r => xor acc (g r)) init) =
      boolSign init * (xs.map (fun r => boolSign (g r))).prod := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, boolSign_xor]
      ring

private theorem xorDotBits_boolSign {N : Nat} (v y : Fin N → Bool) :
    boolSign (xorDotBits v y) = chi (Finset.univ.filter fun r : Fin N => v r = true) y := by
  unfold xorDotBits
  rw [foldl_xor_boolSign]
  simp only [boolSign, Bool.false_eq_true, ↓reduceIte, one_mul]
  have hprod : ((List.finRange N).map fun r =>
      if (v r && y r) = true then (-1 : ℚ) else 1).prod =
      ∏ r : Fin N, (if v r = true then boolSign (y r) else 1) := by
    have hgen : ∀ (l : List (Fin N)), l.Nodup →
        (l.map fun r => if (v r && y r) = true then (-1 : ℚ) else 1).prod =
        ∏ r ∈ l.toFinset, (if v r = true then boolSign (y r) else 1) := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a l ih =>
          obtain ⟨hanin, hlnd⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
          rw [Finset.prod_insert (by simp [hanin]), ih hlnd]
          congr 1
          cases v a <;> cases y a <;> simp [boolSign]
    rw [hgen _ (List.nodup_finRange N)]
    congr 1; ext r; simp [List.mem_finRange]
  rw [hprod]
  unfold chi
  rw [← Finset.prod_filter]

-- Adding two `ZMod 2` vectors in `GF(2^m)` coordinatewise corresponds to `xor` on bits.
private theorem bitsToGF2Equiv_xor {m : Nat} (hm : 0 < m) (u v : Fin m → Bool) :
    bitsToGF2Equiv m hm (fun j => xor (u j) (v j)) =
      bitsToGF2Equiv m hm u + bitsToGF2Equiv m hm v := by
  apply (gf2CoordEquiv m hm).injective
  rw [map_add]
  have hcoord : ∀ w : Fin m → Bool,
      gf2CoordEquiv m hm (bitsToGF2Equiv m hm w) =
        fun j => if w j then (1 : ZMod 2) else 0 := by
    intro w
    dsimp only [bitsToGF2Equiv, Equiv.trans_apply]
    change (gf2CoordEquiv m hm).toEquiv ((gf2CoordEquiv m hm).toEquiv.symm _) = _
    rw [(gf2CoordEquiv m hm).toEquiv.apply_symm_apply]
    rfl
  rw [hcoord, hcoord, hcoord]
  ext j
  simp only [Pi.add_apply]
  cases u j <;> cases v j <;> decide

private theorem bitsToGF2Equiv_false {m : Nat} (hm : 0 < m) :
    bitsToGF2Equiv m hm (fun _ => false) = 0 := by
  apply (gf2CoordEquiv m hm).injective
  rw [map_zero]
  dsimp only [bitsToGF2Equiv, Equiv.trans_apply]
  change (gf2CoordEquiv m hm).toEquiv ((gf2CoordEquiv m hm).toEquiv.symm _) = _
  rw [(gf2CoordEquiv m hm).toEquiv.apply_symm_apply]
  ext j
  rfl

/-- Linear independence of `[NN93]` Vandermonde rows over `GF(2)`: for any nonempty
`S : Finset (Fin n)` with `S.card ≤ k`, the coordinatewise XOR sum of `nnVandermondeRow n k i`
over `i ∈ S` is nonzero (`∃ r, ... = true`). -/
theorem nnVandermonde_xor_ne_zero {n k : Nat} {S : Finset (Fin n)} (hne : S ≠ ∅)
    (hcard : S.card ≤ k) :
    (Finset.univ.filter fun r : Fin (k * nnFieldDeg n) =>
      S.toList.foldl (fun acc i => xor acc (nnVandermondeRow n k i r)) false = true) ≠
      ∅ := by
  let m := nnFieldDeg n
  have hm := nnFieldDeg_pos n
  let pts : Fin (2 ^ m) ≃ GaloisField 2 m :=
    (Fintype.equivFinOfCardEq (card_galoisField_two hm)).symm
  let xorRow : Fin (k * m) → Bool := fun r =>
    S.toList.foldl (fun acc i => xor acc (nnVandermondeRow n k i r)) false
  by_contra h0
  have hzero : ∀ r : Fin (k * m), xorRow r = false := by
    intro r
    by_contra htr
    have hmem : r ∈ Finset.univ.filter fun r : Fin (k * m) => xorRow r = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, Bool.eq_true_of_not_eq_false htr⟩
    rw [h0] at hmem; exact Finset.notMem_empty r hmem
  have hsum_gf2 : ∀ j : Fin k,
      ∑ i ∈ S, (pts ⟨i.1, lt_of_lt_of_le i.isLt (le_two_pow_nnFieldDeg n)⟩) ^ j.1 = 0 := by
    intro j
    have hrow_j : ∀ b : Fin m,
        S.toList.foldl (fun acc i => xor acc
          ((bitsToGF2Equiv m hm).symm
            ((pts ⟨i.1, lt_of_lt_of_le i.isLt (le_two_pow_nnFieldDeg n)⟩) ^ j.1) b)) false =
          false := by
      intro b
      let r : Fin (k * m) := ⟨j.1 * m + b.1, by
        have h1 : j.1 * m + b.1 < j.1 * m + m := Nat.add_lt_add_left b.isLt _
        have h2 : j.1 * m + m = (j.1 + 1) * m := by ring
        have h3 : (j.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m j.isLt
        omega⟩
      have hr := hzero r
      have hmatch : ∀ i : Fin n, nnVandermondeRow n k i r =
          (bitsToGF2Equiv m hm).symm
            ((pts ⟨i.1, lt_of_lt_of_le i.isLt (le_two_pow_nnFieldDeg n)⟩) ^ j.1) b := by
        intro i
        dsimp only [nnVandermondeRow, m, r]
        have hsp := (splitMulBits k m).right_inv (fun j' => (bitsToGF2Equiv m hm).symm
          ((pts ⟨i.1, lt_of_lt_of_le i.isLt (le_two_pow_nnFieldDeg n)⟩) ^ j'.1))
        exact congrFun (congrFun hsp j) b
      have hfold : ∀ (l : List (Fin n)) (init : Bool),
          l.foldl (fun acc i => xor acc (nnVandermondeRow n k i r)) init =
          l.foldl (fun acc i => xor acc ((bitsToGF2Equiv m hm).symm
            ((pts ⟨i.1, lt_of_lt_of_le i.isLt (le_two_pow_nnFieldDeg n)⟩) ^ j.1) b)) init := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a l ih =>
            intro init
            simp only [List.foldl_cons, hmatch a]
            exact ih _
      rwa [← hfold S.toList false]
    have hgf_zero : bitsToGF2Equiv m hm (fun b =>
        S.toList.foldl (fun acc i => xor acc ((bitsToGF2Equiv m hm).symm
          ((pts ⟨i.1, lt_of_lt_of_le i.isLt (le_two_pow_nnFieldDeg n)⟩) ^ j.1) b)) false) = 0 := by
      rw [show (fun b => S.toList.foldl _ false) = (fun _ => false) from funext hrow_j]
      exact bitsToGF2Equiv_false hm
    have hgf_sum : ∀ (l : List (Fin n)) (init : Fin m → Bool),
        bitsToGF2Equiv m hm (fun b => l.foldl (fun acc i => xor acc ((bitsToGF2Equiv m hm).symm
          ((pts ⟨i.1, lt_of_lt_of_le i.isLt (le_two_pow_nnFieldDeg n)⟩) ^ j.1) b)) (init b)) =
        bitsToGF2Equiv m hm init +
          (l.map fun i => (pts ⟨i.1, lt_of_lt_of_le i.isLt (le_two_pow_nnFieldDeg n)⟩) ^ j.1).sum := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a l ih =>
          intro init
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [ih (fun b => xor (init b) ((bitsToGF2Equiv m hm).symm
            ((pts ⟨a.1, lt_of_lt_of_le a.isLt (le_two_pow_nnFieldDeg n)⟩) ^ j.1) b))]
          rw [bitsToGF2Equiv_xor hm, Equiv.apply_symm_apply]
          ring
    have hsum_list := hgf_sum S.toList (fun _ => false)
    rw [bitsToGF2Equiv_false hm, zero_add] at hsum_list
    have hfinset_eq : (S.toList.map fun i =>
        (pts ⟨i.1, lt_of_lt_of_le i.isLt (le_two_pow_nnFieldDeg n)⟩) ^ j.1).sum =
        ∑ i ∈ S, (pts ⟨i.1, lt_of_lt_of_le i.isLt (le_two_pow_nnFieldDeg n)⟩) ^ j.1 := by
      have hnd : S.toList.Nodup := Finset.nodup_toList S
      rw [← List.sum_toFinset _ hnd]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp [Finset.mem_toList]
    rw [← hfinset_eq, ← hsum_list]
    exact hgf_zero
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let u : Fin S.card → GaloisField 2 m := fun r =>
    pts ⟨(eS r).1.1, lt_of_lt_of_le (eS r).1.isLt (le_two_pow_nnFieldDeg n)⟩
  have hu : Function.Injective u := fun r₁ r₂ heq => by
    have h1 := pts.injective heq
    have h2 : (eS r₁).1.1 = (eS r₂).1.1 := congrArg (Fin.val : Fin (2 ^ m) → Nat) h1
    exact eS.injective (Subtype.ext (Fin.ext h2))
  let r₀ : Fin S.card := eS.symm ⟨i₀, hi₀⟩
  let v : Fin S.card → GaloisField 2 m := fun r => if r = r₀ then 1 else 0
  obtain ⟨a, ha⟩ := polyEvalGF2_surjective_on_tuples hcard u hu v
  have htot : (∑ j : Fin k, a j * ∑ i ∈ S,
      (pts ⟨i.1, lt_of_lt_of_le i.isLt (le_two_pow_nnFieldDeg n)⟩) ^ j.1) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hsum_gf2 j, mul_zero]
  have hswap : (∑ j : Fin k, a j * ∑ i ∈ S,
      (pts ⟨i.1, lt_of_lt_of_le i.isLt (le_two_pow_nnFieldDeg n)⟩) ^ j.1) =
      ∑ r : Fin S.card, polyEvalGF2 a (u r) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_bij (fun r _ => (eS r).1) ?_ ?_ ?_ ?_
    · intro r _; exact (eS r).2
    · intro r₁ _ r₂ _ heq; exact eS.injective (Subtype.ext heq)
    · intro i hi; exact ⟨eS.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩
    · intro r _
      unfold polyEvalGF2 u
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  rw [hswap] at htot
  have hval : (∑ r : Fin S.card, polyEvalGF2 a (u r)) = 1 := by
    have hcon : (∑ r : Fin S.card, polyEvalGF2 a (u r)) = ∑ r : Fin S.card, v r :=
      Finset.sum_congr rfl fun r _ => ha r
    rw [hcon]
    simp [v]
  rw [hval] at htot
  exact one_ne_zero htot

/-- Parameter `d` for `aghpBitGen` inside `nnBitGen`: `max 1 (Nat.clog 2 ⌈k * m / γ⌉)`. -/
def nnBiasLogParam (n k : Nat) (γ : ℚ) : Nat :=
  max 1 (Nat.clog 2 (Nat.ceil (((k * nnFieldDeg n : Nat) : ℚ) / γ)))

/-- Seed length `2 * nnBiasLogParam n k γ` for the `[NN93]` `k`-wise `γ`-biased generator. -/
def nnSeedLen (n k : Nat) (γ : ℚ) : Nat :=
  2 * nnBiasLogParam n k γ

private theorem nnBiasLogParam_pos (n k : Nat) (γ : ℚ) : 0 < nnBiasLogParam n k γ := by
  unfold nnBiasLogParam
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Explicit `[NN93]` `k`-wise `γ`-biased generator `nnBitGen n k γ : (Fin s → Bool) → (Fin n → Bool)`
composing Vandermonde coordinates over `GF(2^{⌈log_2 n⌉})` with `aghpBitGen`. -/
noncomputable def nnBitGen (n k : Nat) (γ : ℚ) (seed : Fin (nnSeedLen n k γ) → Bool) :
    Fin n → Bool :=
  let m := nnFieldDeg n
  let d := nnBiasLogParam n k γ
  let hd := nnBiasLogParam_pos n k γ
  let y := aghpBitGen d (k * m) hd seed
  fun i => xorDotBits (nnVandermondeRow n k i) y

/-- **`[NN93]` Explicit `k`-Wise `γ`-Biased Generator Theorem (`Theorem 2.4` / `Rev #1 Theorem 2.6`):**
For every `n, k : Nat` and `γ > 0`, `nnBitGen n k γ` produces a `k`-wise `γ`-biased distribution
over `{0, 1}^n`. -/
theorem nnBitGen_isKWiseEpsBiased (n k : Nat) {γ : ℚ} (hγ : 0 < γ) :
    IsKWiseEpsBiased (mapDist (nnBitGen n k γ) (unifDist (Fin (nnSeedLen n k γ) → Bool))) k γ := by
  intro S hne hcard
  let m := nnFieldDeg n
  let d := nnBiasLogParam n k γ
  have hd := nnBiasLogParam_pos n k γ
  let T : Finset (Fin (k * m)) := Finset.univ.filter fun r : Fin (k * m) =>
    S.toList.foldl (fun acc i => xor acc (nnVandermondeRow n k i r)) false = true
  have hTne : T ≠ ∅ := nnVandermonde_xor_ne_zero hne hcard
  have hchi : ∀ y : Fin (k * m) → Bool,
      chi S (fun i => xorDotBits (nnVandermondeRow n k i) y) = chi T y := by
    intro y
    have hprod : chi S (fun i => xorDotBits (nnVandermondeRow n k i) y) =
        ∏ i ∈ S, chi (Finset.univ.filter fun r : Fin (k * m) =>
          nnVandermondeRow n k i r = true) y := by
      unfold chi
      refine Finset.prod_congr rfl fun i _ => xorDotBits_boolSign _ _
    have hsign_mul : ∀ i : Fin n,
        chi (Finset.univ.filter fun r : Fin (k * m) => nnVandermondeRow n k i r = true) y =
        ∏ r : Fin (k * m), if nnVandermondeRow n k i r = true then boolSign (y r) else 1 := by
      intro i; unfold chi; rw [Finset.prod_filter]
    have hswap : (∏ i ∈ S, chi (Finset.univ.filter fun r : Fin (k * m) =>
          nnVandermondeRow n k i r = true) y) =
        ∏ r : Fin (k * m), ∏ i ∈ S,
          if nnVandermondeRow n k i r = true then boolSign (y r) else 1 := by
      simp_rw [hsign_mul]
      exact Finset.prod_comm
    rw [hprod, hswap]
    have hT_eq : chi T y = ∏ r : Fin (k * m),
        if S.toList.foldl (fun acc i => xor acc (nnVandermondeRow n k i r)) false = true
        then boolSign (y r) else 1 := by
      unfold chi; dsimp only [T]; rw [Finset.prod_filter]
    rw [hT_eq]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hnd : S.toList.Nodup := Finset.nodup_toList S
    have hlist : (∏ i ∈ S, if nnVandermondeRow n k i r = true then boolSign (y r) else 1) =
        (S.toList.map fun i => if nnVandermondeRow n k i r = true then boolSign (y r) else 1).prod := by
      rw [← List.prod_toFinset _ hnd]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext i; simp [Finset.mem_toList]
    rw [hlist]
    cases hyr : y r
    · simp [boolSign]
    · have hfl := foldl_xor_boolSign S.toList false (fun i => nnVandermondeRow n k i r)
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, one_mul] at hfl ⊢
      simpa using hfl.symm
  have hexp_eq : expect (mapDist (nnBitGen n k γ) (unifDist (Fin (nnSeedLen n k γ) → Bool))) (chi S) =
      expect (mapDist (aghpBitGen d (k * m) hd) (unifDist (Fin (2 * d) → Bool))) (chi T) := by
    rw [expect_mapDist, expect_mapDist]
    congr 1; funext seed; exact hchi _
  rw [hexp_eq]
  have hag := aghpBitGen_isEpsBiased d (k * m) hd T hTne
  refine le_trans hag ?_
  have hpow : (((k * m : Nat) : ℚ) / γ) ≤ (2 : ℚ) ^ d := by
    have hc1 : (((k * m : Nat) : ℚ) / γ) ≤
        (Nat.ceil (((k * m : Nat) : ℚ) / γ) : ℚ) := Nat.le_ceil _
    have hc2 : (Nat.ceil (((k * m : Nat) : ℚ) / γ) : ℚ) ≤ (2 : ℚ) ^ d := by
      have hnat : Nat.ceil (((k * m : Nat) : ℚ) / γ) ≤ 2 ^ d := by
        dsimp only [d, nnBiasLogParam]
        exact le_trans (Nat.le_pow_clog (by decide : 1 < 2) _)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right _ _))
      exact_mod_cast hnat
    exact le_trans hc1 hc2
  have hpos2 : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
  rw [div_le_iff₀ hpos2]
  have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt hγ)
  rw [mul_div_cancel₀ _ (ne_of_gt hγ), mul_comm] at hmul
  simpa [m, Nat.mul_comm] using hmul

/-- Explicit seed length bound `nnSeedLen n k γ ≤ 2 * Nat.clog 2 ⌈k / γ⌉ + 2 * Nat.clog 2 m + 2`,
establishing `O(log(k / γ) + log log n)` seed length. -/
theorem nnSeedLen_le (n k : Nat) {γ : ℚ} (_hγ : 0 < γ) :
    nnSeedLen n k γ ≤
      2 * Nat.clog 2 (Nat.ceil ((k : ℚ) / γ)) + 2 * Nat.clog 2 (nnFieldDeg n) + 2 := by
  unfold nnSeedLen nnBiasLogParam
  let c₁ := Nat.ceil ((k : ℚ) / γ)
  let c₂ := nnFieldDeg n
  have hceil : Nat.ceil (((k * nnFieldDeg n : Nat) : ℚ) / γ) ≤ c₁ * c₂ := by
    apply Nat.ceil_le.mpr
    have hmul : ((k : ℚ) / γ) ≤ (c₁ : ℚ) := Nat.le_ceil _
    have hle : (((k * nnFieldDeg n : Nat) : ℚ) / γ) = ((k : ℚ) / γ) * (c₂ : ℚ) := by
      push_cast; ring
    rw [hle]
    exact_mod_cast mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg c₂)
  have hclog_mul : Nat.clog 2 (c₁ * c₂) ≤ Nat.clog 2 c₁ + Nat.clog 2 c₂ := by
    apply Nat.clog_le_iff_le_pow (by decide : 1 < 2) |>.mpr
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) c₁)
      (Nat.le_pow_clog (by decide : 1 < 2) c₂)
  have hclog_mono : Nat.clog 2 (Nat.ceil (((k * nnFieldDeg n : Nat) : ℚ) / γ)) ≤
      Nat.clog 2 c₁ + Nat.clog 2 c₂ :=
    le_trans (Nat.clog_mono_right 2 hceil) hclog_mul
  dsimp only [c₁, c₂] at hclog_mono
  omega

/-- **Fourier Parseval Fooling Bound (`Lemma 2.5` / `Rev #1 Lemma 2.7`, Part 1):**
If `X` is `k`-wise `γ`-biased (`0 ≤ γ`) and `f` depends only on `A` (`|A| ≤ k`), then
`(𝔼_X[f] - 𝔼_U[f])^2 ≤ γ^2 * 2^{|A|} * 𝔼_U[f^2]`. -/
theorem kWiseEpsBiased_expect_sub_sq_le {n k : Nat} {X : Dist (Fin n → Bool)} {γ : ℚ}
    (hX : IsKWiseEpsBiased X k γ) (_hγ : 0 ≤ γ) {A : Finset (Fin n)} (hA : A.card ≤ k)
    {f : (Fin n → Bool) → ℚ} (hf : DependsOnlyOn A f) :
    (expect X f - expect (unifDist (Fin n → Bool)) f) ^ 2 ≤
      γ ^ 2 * (2 : ℚ) ^ A.card * expect (unifDist (Fin n → Bool)) (fun x => f x ^ 2) := by
  have hexp : expect X f = ∑ S ∈ A.powerset, fourierCoeff f S * expect X (chi S) := by
    have hfull : expect X f = ∑ S : Finset (Fin n), fourierCoeff f S * expect X (chi S) := by
      unfold expect
      calc ∑ x : Fin n → Bool, X.p x * f x
          = ∑ x : Fin n → Bool, X.p x * ∑ S : Finset (Fin n), fourierCoeff f S * chi S x :=
            Finset.sum_congr rfl fun x _ => by rw [fourier_inversion f x]
        _ = ∑ S : Finset (Fin n), fourierCoeff f S * ∑ x : Fin n → Bool, X.p x * chi S x := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hfull]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
    rw [Finset.mem_powerset] at hnot
    rw [fourierCoeff_eq_zero_of_not_subset hf hnot, zero_mul]
  have hempty : (∅ : Finset (Fin n)) ∈ A.powerset := Finset.mem_powerset.mpr (Finset.empty_subset A)
  have hdiff : expect X f - expect (unifDist (Fin n → Bool)) f =
      ∑ S ∈ A.powerset.erase ∅, fourierCoeff f S * expect X (chi S) := by
    rw [hexp, ← Finset.add_sum_erase _ _ hempty, fourierCoeff_empty]
    have h0 : expect X (chi (∅ : Finset (Fin n))) = 1 := by
      unfold expect; simp [chi_empty, X.sum_one]
    rw [h0, mul_one, add_sub_cancel_left]
  have habs : |expect X f - expect (unifDist (Fin n → Bool)) f| ≤
      γ * ∑ S ∈ A.powerset.erase ∅, |fourierCoeff f S| := by
    rw [hdiff]
    calc |∑ S ∈ A.powerset.erase ∅, fourierCoeff f S * expect X (chi S)|
        ≤ ∑ S ∈ A.powerset.erase ∅, |fourierCoeff f S * expect X (chi S)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S ∈ A.powerset.erase ∅, |fourierCoeff f S| * |expect X (chi S)| :=
          Finset.sum_congr rfl fun S _ => abs_mul _ _
      _ ≤ ∑ S ∈ A.powerset.erase ∅, |fourierCoeff f S| * γ := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
          have hsub : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
          have hScard : S.card ≤ k := le_trans (Finset.card_le_card hsub) hA
          exact mul_le_mul_of_nonneg_left (hX S hne hScard) (abs_nonneg _)
      _ = γ * ∑ S ∈ A.powerset.erase ∅, |fourierCoeff f S| := by
          rw [← Finset.sum_mul, mul_comm]
  have hcs : (∑ S ∈ A.powerset.erase ∅, |fourierCoeff f S|) ^ 2 ≤
      (2 : ℚ) ^ A.card * expect (unifDist (Fin n → Bool)) (fun x => f x ^ 2) := by
    have h1 := sq_sum_mul_le (A.powerset.erase ∅) (fun S => |fourierCoeff f S|) (fun _ => (1 : ℚ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, nsmul_eq_mul] at h1
    have hcard_le : ((A.powerset.erase ∅).card : ℚ) ≤ (2 : ℚ) ^ A.card := by
      have hnat : (A.powerset.erase ∅).card ≤ 2 ^ A.card :=
        le_trans (Finset.card_erase_le) (by rw [Finset.card_powerset])
      exact_mod_cast hnat
    have hpars : (∑ S ∈ A.powerset.erase ∅, fourierCoeff f S ^ 2) ≤
        expect (unifDist (Fin n → Bool)) (fun x => f x ^ 2) := by
      rw [parseval_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    calc (∑ S ∈ A.powerset.erase ∅, |fourierCoeff f S|) ^ 2
        ≤ (∑ S ∈ A.powerset.erase ∅, fourierCoeff f S ^ 2) * ((A.powerset.erase ∅).card : ℚ) := h1
      _ ≤ expect (unifDist (Fin n → Bool)) (fun x => f x ^ 2) * (2 : ℚ) ^ A.card :=
          mul_le_mul hpars hcard_le (Nat.cast_nonneg _) (expect_nonneg_rat _ fun _ => sq_nonneg _)
      _ = (2 : ℚ) ^ A.card * expect (unifDist (Fin n → Bool)) (fun x => f x ^ 2) := mul_comm _ _
  calc (expect X f - expect (unifDist (Fin n → Bool)) f) ^ 2
      = |expect X f - expect (unifDist (Fin n → Bool)) f| ^ 2 := (sq_abs _).symm
    _ ≤ (γ * ∑ S ∈ A.powerset.erase ∅, |fourierCoeff f S|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = γ ^ 2 * (∑ S ∈ A.powerset.erase ∅, |fourierCoeff f S|) ^ 2 := by ring
    _ ≤ γ ^ 2 * ((2 : ℚ) ^ A.card * expect (unifDist (Fin n → Bool)) (fun x => f x ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg γ)
    _ = γ ^ 2 * (2 : ℚ) ^ A.card * expect (unifDist (Fin n → Bool)) (fun x => f x ^ 2) := by ring

/-- **Small-Bias Implies Almost `k`-Wise Uniformity (`Lemma 2.5` / `Rev #1 Lemma 2.7`):**
If `X` is `k`-wise `γ`-biased (`0 ≤ γ`), then for every `S : Finset (Fin n)` with `|S| ≤ k`,
`(2 * TV(X_S, U_S)) ^ 2 ≤ γ ^ 2 * 2 ^ k`. -/
theorem kWiseEpsBiased_tvDist_sq_le {n k : Nat} {X : Dist (Fin n → Bool)} {γ : ℚ}
    (hX : IsKWiseEpsBiased X k γ) (hγ : 0 ≤ γ) {S : Finset (Fin n)} (hS : S.card ≤ k) :
    (2 * tvDist (mapDist (fun x : Fin n → Bool => fun i : S => x i.1) X)
      (unifDist (S → Bool))) ^ 2 ≤ γ ^ 2 * (2 : ℚ) ^ k := by
  let proj : (Fin n → Bool) → (S → Bool) := fun x i => x i.1
  let P := mapDist proj X
  let Q := unifDist (S → Bool)
  let sgn : (S → Bool) → ℚ := fun u => if P.p u ≥ Q.p u then 1 else -1
  let f : (Fin n → Bool) → ℚ := fun x => sgn (proj x)
  have hf_dep : DependsOnlyOn S f := fun x y hxy => by
    dsimp only [f, proj]
    congr 1; funext i; exact hxy i.1 i.2
  have hf_sq : ∀ x, f x ^ 2 = 1 := fun x => by
    dsimp only [f, sgn]; split_ifs <;> norm_num
  have hQproj : mapDist proj (unifDist (Fin n → Bool)) = Q := by
    let extend : (S → Bool) × ((Finset.univ \ S : Finset (Fin n)) → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun p i => if h : i ∈ S then p.1 ⟨i, h⟩
          else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
        invFun := fun x => (proj x, fun j => x j.1)
        left_inv := fun ⟨u, v⟩ => by
          ext i
          · simp [proj, i.2]
          · have hnot : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
            simp [hnot]
        right_inv := fun x => by
          funext i; by_cases h : i ∈ S <;> simp [proj, h] }
    refine mapDist_unif_of_regular proj
      (Fintype.card ((Finset.univ \ S : Finset (Fin n)) → Bool)) fun u => ?_
    refine Finset.card_bij (fun x _ => (extend.symm x).2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      apply extend.symm.injective
      ext1
      · change proj x₁ = proj x₂; rw [hx₁, hx₂]
      · exact heq
    · intro v _
      refine ⟨extend (u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · funext i; simp [proj, extend, i.2]
      · dsimp only [extend]
        funext j
        have hnot : j.1 ∉ S := (Finset.mem_sdiff.mp j.2).2
        simp [hnot]
  have hdiff : expect X f - expect (unifDist (Fin n → Bool)) f =
      2 * tvDist P Q := by
    rw [← expect_mapDist proj X sgn, ← expect_mapDist proj (unifDist (Fin n → Bool)) sgn, hQproj]
    change expect P sgn - expect Q sgn = 2 * tvDist P Q
    unfold expect tvDist l1Dist
    rw [← mul_assoc]
    norm_num
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [sgn]
    by_cases hle : Q.p u ≤ P.p u
    · simp only [hle, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    · have hlt : P.p u < Q.p u := lt_of_not_ge hle
      simp only [hle, ↓reduceIte, abs_of_neg (sub_neg.mpr hlt)]
      ring
  have hbd := kWiseEpsBiased_expect_sub_sq_le hX hγ hS hf_dep
  have hex_sq : expect (unifDist (Fin n → Bool)) (fun x => f x ^ 2) = 1 := by
    simp_rw [hf_sq]
    exact expect_const_rat _ 1
  rw [hdiff, hex_sq, mul_one] at hbd
  have hpow : (2 : ℚ) ^ S.card ≤ (2 : ℚ) ^ k := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hS
  exact le_trans hbd (mul_le_mul_of_nonneg_left hpow (sq_nonneg γ))

/-- Rational `{0, 1}`-valued indicator that a conjunctive term `c : ROClause n` evaluates to
`true` (`∀ l ∈ c.lits, l.eval x = true`). -/
def termInd {n : Nat} (c : ROClause n) (x : Fin n → Bool) : ℚ :=
  if c.evalTerm x then 1 else 0

/-- `termInd c` agrees with `c.flipLits.falseInd`. -/
theorem termInd_eq_flipLits_falseInd {n : Nat} (c : ROClause n) (x : Fin n → Bool) :
    termInd c x = c.flipLits.falseInd x := by
  unfold termInd ROClause.falseInd
  have h : (!c.evalTerm x) = c.flipLits.eval x := by
    unfold ROClause.evalTerm ROClause.eval ROClause.flipLits
    dsimp only
    have hl : ∀ ls : List (Literal n),
        (!ls.all (Literal.eval x)) = (ls.map Literal.flip).any (Literal.eval x) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons l ls ih =>
          simp only [List.all_cons, List.map_cons, List.any_cons, Bool.not_and, ih]
          congr 1
          unfold Literal.eval Literal.flip
          cases l.neg <;> cases x l.var <;> rfl
    exact hl c.lits
  cases hev : c.evalTerm x
  · have hf : c.flipLits.eval x = true := by rw [← h, hev]; rfl
    simp [hf]
  · have ht : c.flipLits.eval x = false := by rw [← h, hev]; rfl
    simp [ht]

/-- **Conjunction Fooling Bound (`Lemma 2.5` / `Rev #1 Lemma 2.7`, Part 2):**
Every `k`-wise `γ`-biased distribution (`0 ≤ γ`) fools every conjunction `c : ROClause n` of
at most `k` literals with error at most `γ`. -/
theorem kWiseEpsBiased_fools_conjunction {n k : Nat} {X : Dist (Fin n → Bool)} {γ : ℚ}
    (hX : IsKWiseEpsBiased X k γ) (hγ : 0 ≤ γ) (c : ROClause n) (hc : c.width ≤ k) :
    |expect X (termInd c) - expect (unifDist (Fin n → Bool)) (termInd c)| ≤ γ := by
  have hfun : termInd c = c.flipLits.falseInd := funext (termInd_eq_flipLits_falseInd c)
  rw [hfun]
  let g := c.flipLits.falseInd
  have hdep : DependsOnlyOn c.flipLits.vars g := c.flipLits.falseInd_dependsOnlyOn
  have hexp : expect X g = ∑ S ∈ c.flipLits.vars.powerset, fourierCoeff g S * expect X (chi S) := by
    have hfull : expect X g = ∑ S : Finset (Fin n), fourierCoeff g S * expect X (chi S) := by
      unfold expect
      calc ∑ x : Fin n → Bool, X.p x * g x
          = ∑ x : Fin n → Bool, X.p x * ∑ S : Finset (Fin n), fourierCoeff g S * chi S x :=
            Finset.sum_congr rfl fun x _ => by rw [fourier_inversion g x]
        _ = ∑ S : Finset (Fin n), fourierCoeff g S * ∑ x : Fin n → Bool, X.p x * chi S x := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hfull]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
    rw [Finset.mem_powerset] at hnot
    rw [fourierCoeff_eq_zero_of_not_subset hdep hnot, zero_mul]
  have hempty : (∅ : Finset (Fin n)) ∈ c.flipLits.vars.powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hdiff : expect X g - expect (unifDist (Fin n → Bool)) g =
      ∑ S ∈ c.flipLits.vars.powerset.erase ∅, fourierCoeff g S * expect X (chi S) := by
    rw [hexp, ← Finset.add_sum_erase _ _ hempty, fourierCoeff_empty]
    have h0 : expect X (chi (∅ : Finset (Fin n))) = 1 := by
      unfold expect; simp [chi_empty, X.sum_one]
    rw [h0, mul_one, add_sub_cancel_left]
  rw [hdiff]
  have hcard_le : c.flipLits.vars.card ≤ k := by
    rw [ROClause.card_vars]
    simpa [ROClause.width, ROClause.flipLits] using hc
  calc |∑ S ∈ c.flipLits.vars.powerset.erase ∅, fourierCoeff g S * expect X (chi S)|
      ≤ ∑ S ∈ c.flipLits.vars.powerset.erase ∅, |fourierCoeff g S * expect X (chi S)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S ∈ c.flipLits.vars.powerset.erase ∅, |fourierCoeff g S| * |expect X (chi S)| :=
        Finset.sum_congr rfl fun S _ => abs_mul _ _
    _ ≤ ∑ S ∈ c.flipLits.vars.powerset.erase ∅, |fourierCoeff g S| * γ := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
        have hsub : S ⊆ c.flipLits.vars := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
        have hScard : S.card ≤ k := le_trans (Finset.card_le_card hsub) hcard_le
        exact mul_le_mul_of_nonneg_left (hX S hne hScard) (abs_nonneg _)
    _ = γ * ∑ S ∈ c.flipLits.vars.powerset.erase ∅, |fourierCoeff g S| := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ γ * fourierL1 g := by
        refine mul_le_mul_of_nonneg_left ?_ hγ
        unfold fourierL1
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
    _ = γ := by rw [roClause_falseInd_fourierL1, mul_one]

/-- Exact uniform expectation of `termInd c` is `2 ^ (-c.width)`. -/
theorem expect_unif_termInd {n : Nat} (c : ROClause n) :
    expect (unifDist (Fin n → Bool)) (termInd c) = (1 : ℚ) / (2 : ℚ) ^ c.width := by
  have hfun : termInd c = c.flipLits.falseInd := funext (termInd_eq_flipLits_falseInd c)
  rw [hfun, roClause_falseInd_expect_unif]
  simp [ROClause.width, ROClause.flipLits]

end SmallBiasVandermonde

/-! ## Section 4: Three-Way Equivalence of `k`-Wise Probable Uniformity (`Proposition 3.1`) -/

section ProbableUniformity

/-- **Condition 1 (`Definition 1.2` / `Proposition 3.1(1)`):**
`X` is **`k`-wise `ε`-probably uniform** if for every `{0, 1}`-valued `k`-junta `f`,
`𝔼[f(X)] ≥ (1 - ε) · 𝔼[f]`. -/
def IsKWiseProbablyUniform {n : Nat} (X : Dist (Fin n → Bool)) (k : Nat) (ε : ℚ) : Prop :=
  ∀ (S : Finset (Fin n)), S.card ≤ k →
    ∀ (f : (Fin n → Bool) → ℚ), DependsOnlyOn S f → (∀ x, f x = 0 ∨ f x = 1) →
      (1 - ε) * expect (unifDist (Fin n → Bool)) f ≤ expect X f

/-- **Condition 2 (`Proposition 3.1(2)`):**
For every size-`k` subset `S ⊆ Fin n` and every `z : S → Bool`,
`Pr[X_S = z] ≥ (1 - ε) · 2^{-k}`. -/
def IsKWiseProbablyUniformMarginals {n : Nat} (X : Dist (Fin n → Bool)) (k : Nat) (ε : ℚ) :
    Prop :=
  ∀ (S : Finset (Fin n)), S.card = k → ∀ (z : S → Bool),
    (1 - ε) / (2 : ℚ) ^ k ≤
      (mapDist (fun x : Fin n → Bool => fun i : S => x i.1) X).p z

/-- **Condition 3 (`Proposition 3.1(3)`):**
For every size-`k` subset `S ⊆ Fin n`, there exists an error distribution `E` on `S → Bool`
such that `X_S = (1 - ε) · U_k + ε · E`. -/
def IsKWiseProbablyUniformMixture {n : Nat} (X : Dist (Fin n → Bool)) (k : Nat) (ε : ℚ) :
    Prop :=
  ∀ (S : Finset (Fin n)), S.card = k →
    ∃ E : Dist (S → Bool), ∀ z : S → Bool,
      (mapDist (fun x : Fin n → Bool => fun i : S => x i.1) X).p z =
        (1 - ε) * (unifDist (S → Bool)).p z + ε * E.p z

/-- **`Proposition 3.1` (Equivalence of Three Definitions of `k`-Wise Probable Uniformity):**
For `k ≤ n` and `ε ∈ [0, 1]`, Conditions (1), (2), and (3) are pairwise equivalent. -/
theorem prop3_1_equiv {n k : Nat} (X : Dist (Fin n → Bool)) (hk : k ≤ n)
    {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (IsKWiseProbablyUniform X k ε ↔ IsKWiseProbablyUniformMarginals X k ε) ∧
    (IsKWiseProbablyUniformMarginals X k ε ↔ IsKWiseProbablyUniformMixture X k ε) := by
  let proj := fun (S : Finset (Fin n)) (x : Fin n → Bool) (i : S) => x i.1
  have hQproj : ∀ S : Finset (Fin n),
      mapDist (proj S) (unifDist (Fin n → Bool)) = unifDist (S → Bool) := by
    intro S
    let extend : (S → Bool) × ((Finset.univ \ S : Finset (Fin n)) → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun p i => if h : i ∈ S then p.1 ⟨i, h⟩
          else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
        invFun := fun x => (proj S x, fun j => x j.1)
        left_inv := fun ⟨u, v⟩ => by
          ext i
          · simp [proj, i.2]
          · have hnot : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
            simp [hnot]
        right_inv := fun x => by
          funext i; by_cases h : i ∈ S <;> simp [proj, h] }
    refine mapDist_unif_of_regular (proj S)
      (Fintype.card ((Finset.univ \ S : Finset (Fin n)) → Bool)) fun u => ?_
    refine Finset.card_bij (fun x _ => (extend.symm x).2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      apply extend.symm.injective
      ext1
      · change proj S x₁ = proj S x₂; rw [hx₁, hx₂]
      · exact heq
    · intro v _
      refine ⟨extend (u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · funext i; simp [proj, extend, i.2]
      · dsimp only [extend]
        funext j
        have hnot : j.1 ∉ S := (Finset.mem_sdiff.mp j.2).2
        simp [hnot]
  have h12 : IsKWiseProbablyUniform X k ε → IsKWiseProbablyUniformMarginals X k ε := by
    intro h1 S hScard z
    let f : (Fin n → Bool) → ℚ := fun x => if proj S x = z then 1 else 0
    have hf_dep : DependsOnlyOn S f := fun x y hxy => by
      have hp : proj S x = proj S y := funext fun i => hxy i.1 i.2
      simp [f, hp]
    have hf01 : ∀ x, f x = 0 ∨ f x = 1 := fun x => by
      dsimp only [f]; split_ifs <;> simp
    have hX := h1 S (le_of_eq hScard) f hf_dep hf01
    have hEX : expect X f = (mapDist (proj S) X).p z := by
      rw [← expect_mapDist (proj S) X (fun u => if u = z then 1 else 0)]
      unfold expect
      simp [Finset.sum_ite_eq']
    have hEU : expect (unifDist (Fin n → Bool)) f = (1 : ℚ) / (2 : ℚ) ^ k := by
      rw [← expect_mapDist (proj S) (unifDist (Fin n → Bool)) (fun u => if u = z then 1 else 0),
        hQproj S]
      unfold expect
      simp [Finset.sum_ite_eq', unifDist_apply, Fintype.card_pi, hScard, one_div]
    rw [hEX, hEU] at hX
    rwa [mul_one_div] at hX
  have h23 : IsKWiseProbablyUniformMarginals X k ε → IsKWiseProbablyUniformMixture X k ε := by
    intro h2 S hScard
    have hcardU : (unifDist (S → Bool)).p = fun _ => (1 : ℚ) / (2 : ℚ) ^ k := by
      funext _; simp [unifDist_apply, Fintype.card_pi, hScard, one_div]
    by_cases hε0' : ε = 0
    · refine ⟨unifDist (S → Bool), fun z => ?_⟩
      subst hε0'
      have hge : ∀ u : S → Bool, (1 : ℚ) / (2 : ℚ) ^ k ≤ (mapDist (proj S) X).p u := by
        intro u; simpa using h2 S hScard u
      have hsum_eq : ∑ u : S → Bool, ((mapDist (proj S) X).p u - (1 : ℚ) / (2 : ℚ) ^ k) = 0 := by
        rw [Finset.sum_sub_distrib, (mapDist (proj S) X).sum_one]
        have hsum_u : ∑ _u : S → Bool, (1 : ℚ) / (2 : ℚ) ^ k = 1 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_pi, hScard]
        rw [hsum_u, sub_self]
      have hzero : ∀ u ∈ (Finset.univ : Finset (S → Bool)),
          (mapDist (proj S) X).p u - (1 : ℚ) / (2 : ℚ) ^ k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ => sub_nonneg.mpr (hge u)).mp hsum_eq
      have hz := sub_eq_zero.mp (hzero z (Finset.mem_univ z))
      rw [hz, hcardU]; simp
    · have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε0')
      let E : Dist (S → Bool) :=
        { p := fun z => ((mapDist (proj S) X).p z - (1 - ε) / (2 : ℚ) ^ k) / ε
          nonneg := fun z => div_nonneg (sub_nonneg.mpr (h2 S hScard z)) hε0
          sum_one := by
            rw [← Finset.sum_div, Finset.sum_sub_distrib, (mapDist (proj S) X).sum_one]
            have hsum_c : ∑ _z : S → Bool, (1 - ε) / (2 : ℚ) ^ k = 1 - ε := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_pi, hScard]
              have hne : (2 : ℚ) ^ k ≠ 0 := by positivity
              field_simp [hne]
            rw [hsum_c]
            have : 1 - (1 - ε) = ε := by ring
            rw [this, div_self (ne_of_gt hεpos)] }
      refine ⟨E, fun z => ?_⟩
      rw [hcardU]
      dsimp only [E]
      have hne : ε ≠ 0 := ne_of_gt hεpos
      field_simp [hne]
      ring
  have h31 : IsKWiseProbablyUniformMixture X k ε → IsKWiseProbablyUniform X k ε := by
    intro h3 S' hS' f hf_dep hf01
    have hk_univ : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hk
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_superset_card_eq hS' hk_univ
    have hf_depS : DependsOnlyOn S f := fun x y hxy =>
      hf_dep x y fun i hi => hxy i (hSsub hi)
    let fS : (S → Bool) → ℚ := fun u => f (fun i => if h : i ∈ S then u ⟨i, h⟩ else false)
    have hfac : ∀ x : Fin n → Bool, f x = fS (proj S x) := fun x =>
      hf_depS x _ fun i hi => by simp [proj, hi]
    have hfS_nn : ∀ u : S → Bool, 0 ≤ fS u := fun u => by
      rcases hf01 (fun i => if h : i ∈ S then u ⟨i, h⟩ else false) with h0 | h1
      · simp [fS, h0]
      · simp [fS, h1]
    obtain ⟨E, hE⟩ := h3 S hScard
    have hEX : expect X f = expect (mapDist (proj S) X) fS := by
      rw [expect_mapDist]
      exact Finset.sum_congr rfl fun x _ => by rw [hfac x]
    have hEU : expect (unifDist (Fin n → Bool)) f = expect (unifDist (S → Bool)) fS := by
      rw [← hQproj S, expect_mapDist]
      exact Finset.sum_congr rfl fun x _ => by rw [hfac x]
    have hmix : expect (mapDist (proj S) X) fS =
        (1 - ε) * expect (unifDist (S → Bool)) fS + ε * expect E fS := by
      unfold expect
      calc ∑ u : S → Bool, (mapDist (proj S) X).p u * fS u
          = ∑ u : S → Bool, ((1 - ε) * (unifDist (S → Bool)).p u + ε * E.p u) * fS u :=
            Finset.sum_congr rfl fun u _ => by rw [hE u]
        _ = ∑ u : S → Bool, ((1 - ε) * ((unifDist (S → Bool)).p u * fS u) +
              ε * (E.p u * fS u)) :=
            Finset.sum_congr rfl fun u _ => by ring
        _ = (1 - ε) * ∑ u : S → Bool, (unifDist (S → Bool)).p u * fS u +
              ε * ∑ u : S → Bool, E.p u * fS u := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hEX, hEU, hmix]
    have hεE : 0 ≤ ε * expect E fS := mul_nonneg hε0 (expect_nonneg_rat E hfS_nn)
    linarith
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 h3)⟩⟩

/-- Convenient characterization via `k`-literal conjunctions: if every conjunction of `k`
distinct literals has probability at least `(1 - ε) / 2 ^ k` under `X`, then `X` is `k`-wise
`ε`-probably uniform (assuming `k ≤ n`, `0 ≤ ε ≤ 1`). -/
theorem isKWiseProbablyUniform_of_conjunctions {n k : Nat} (X : Dist (Fin n → Bool))
    (hk : k ≤ n) {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hconj : ∀ (S : Finset (Fin n)), S.card = k → ∀ (b : S → Bool),
      (1 - ε) / (2 : ℚ) ^ k ≤
        expect X (fun x => if (∀ i : S, x i.1 = b i) then 1 else 0)) :
    IsKWiseProbablyUniform X k ε := by
  refine ((prop3_1_equiv X hk hε0 hε1).1).mpr fun S hScard z => ?_
  have h := hconj S hScard z
  have hmap : (mapDist (fun x : Fin n → Bool => fun i : S => x i.1) X).p z =
      expect X (fun x => if (∀ i : S, x i.1 = z i) then 1 else 0) := by
    have hfun : (fun x : Fin n → Bool => if (fun i : S => x i.1) = z then (1 : ℚ) else 0) =
        fun x => if (∀ i : S, x i.1 = z i) then 1 else 0 := by
      funext x; congr 1; exact propext funext_iff
    rw [← hfun]
    rw [← expect_mapDist (fun x : Fin n → Bool => fun i : S => x i.1) X
      (fun u => if u = z then 1 else 0)]
    unfold expect
    simp [Finset.sum_ite_eq']
  rwa [hmap]

end ProbableUniformity

/-! ## Section 5: Inline `[SSS95]` Moment Bound & Near-`t`-Wise Tail (`Theorem 4.3`, `Corollary 4.4`) -/

section SSS95MomentAndTail

/-- Bernoulli distribution `bernDist p hp0 hp1` on `Bool` assigning probability `p` to `true`
and `1 - p` to `false`. -/
def bernDist (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Dist Bool where
  p b := if b then p else 1 - p
  nonneg b := by cases b <;> simp <;> linarith
  sum_one := by simp [Fintype.sum_bool]

/-- Indicator expectation under `bernDist p` is `p`. -/
theorem expect_bernDist_ind (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expect (bernDist p hp0 hp1) (fun b => if b then 1 else 0) = p := by
  unfold expect bernDist
  simp [Fintype.sum_bool]

/-- **`2`-Associated Stirling Numbers of the Second Kind (`S_{≥2}(n, b)`):**
Counts partitions of an `n`-element set into `b` nonempty blocks each of size at least `2`.
Recurrence: `S_{≥2}(n + 2, b + 1) = (b + 1) * S_{≥2}(n + 1, b + 1) + (n + 1) * S_{≥2}(n, b)`. -/
def assoc2Stirling : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | 1, _ + 1 => 0
  | n + 2, b + 1 => (b + 1) * assoc2Stirling (n + 1) (b + 1) + (n + 1) * assoc2Stirling n b

/-- `S_{≥2}(n, b) = 0` whenever `n < 2 * b`. -/
theorem assoc2Stirling_eq_zero_of_two_mul_gt : ∀ n b : Nat, n < 2 * b → assoc2Stirling n b = 0
  | 0, 0, h => by omega
  | 0, b + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | 1, b + 1, _ => rfl
  | n + 2, b + 1, h => by
      have ih1 := assoc2Stirling_eq_zero_of_two_mul_gt (n + 1) (b + 1) (by omega)
      have ih2 := assoc2Stirling_eq_zero_of_two_mul_gt n b (by omega)
      simp only [assoc2Stirling, ih1, ih2, mul_zero, add_zero]

private theorem pow_add_one_ge_linear {x : ℚ} (hx : 0 ≤ x) :
    ∀ m : Nat, 1 + (m : ℚ) * x ≤ (1 + x) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := pow_add_one_ge_linear hx m
      have hmx : 0 ≤ (m : ℚ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x)
      have hmul : (1 + (m : ℚ) * x) * (1 + x) ≤ (1 + x) ^ (m + 1) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
      push_cast; linarith

private theorem pow_add_one_ge_quad {x : ℚ} (hx : 0 ≤ x) :
    ∀ m : Nat, 2 ≤ m →
      1 + (m : ℚ) * x + ((m : ℚ) * ((m : ℚ) - 1) / 2) * x ^ 2 ≤ (1 + x) ^ m
  | 0, hm | 1, hm => by omega
  | 2, _ => by push_cast; ring_nf; linarith
  | m + 3, _ => by
      have ih := pow_add_one_ge_quad hx (m + 2) (by omega)
      have hmul : (1 + ((m + 2 : Nat) : ℚ) * x +
          (((m + 2 : Nat) : ℚ) * (((m + 2 : Nat) : ℚ) - 1) / 2) * x ^ 2) * (1 + x) ≤
          (1 + x) ^ (m + 3) := by
        rw [pow_succ _ (m + 2)]; exact mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℚ) ≤ 1 + x)
      have hm1 : (0 : ℚ) ≤ ((m + 2 : Nat) : ℚ) - 1 := by push_cast; linarith
      have hx3 : 0 ≤ (((m + 2 : Nat) : ℚ) * (((m + 2 : Nat) : ℚ) - 1) / 2) * x ^ 3 := by positivity
      have hid : 1 + ((m + 3 : Nat) : ℚ) * x +
          (((m + 3 : Nat) : ℚ) * (((m + 3 : Nat) : ℚ) - 1) / 2) * x ^ 2 +
          (((m + 2 : Nat) : ℚ) * (((m + 2 : Nat) : ℚ) - 1) / 2) * x ^ 3 =
          (1 + ((m + 2 : Nat) : ℚ) * x +
            (((m + 2 : Nat) : ℚ) * (((m + 2 : Nat) : ℚ) - 1) / 2) * x ^ 2) * (1 + x) := by
        push_cast; ring
      linarith

private theorem pow_add_one_ge_cubic {x : ℚ} (hx : 0 ≤ x) :
    ∀ m : Nat, 3 ≤ m →
      1 + (m : ℚ) * x + ((m : ℚ) * ((m : ℚ) - 1) / 2) * x ^ 2 +
        ((m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6) * x ^ 3 ≤ (1 + x) ^ m
  | 0, hm | 1, hm | 2, hm => by omega
  | 3, _ => by push_cast; ring_nf; linarith
  | m + 4, _ => by
      have ih := pow_add_one_ge_cubic hx (m + 3) (by omega)
      have hmul : (1 + ((m + 3 : Nat) : ℚ) * x +
          (((m + 3 : Nat) : ℚ) * (((m + 3 : Nat) : ℚ) - 1) / 2) * x ^ 2 +
          (((m + 3 : Nat) : ℚ) * (((m + 3 : Nat) : ℚ) - 1) * (((m + 3 : Nat) : ℚ) - 2) / 6) *
            x ^ 3) * (1 + x) ≤ (1 + x) ^ (m + 4) := by
        rw [pow_succ _ (m + 3)]; exact mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℚ) ≤ 1 + x)
      have hm1 : (0 : ℚ) ≤ ((m + 3 : Nat) : ℚ) - 1 := by push_cast; linarith
      have hm2 : (0 : ℚ) ≤ ((m + 3 : Nat) : ℚ) - 2 := by push_cast; linarith
      have hx4 : 0 ≤ (((m + 3 : Nat) : ℚ) * (((m + 3 : Nat) : ℚ) - 1) *
          (((m + 3 : Nat) : ℚ) - 2) / 6) * x ^ 4 := by positivity
      have hid : 1 + ((m + 4 : Nat) : ℚ) * x +
          (((m + 4 : Nat) : ℚ) * (((m + 4 : Nat) : ℚ) - 1) / 2) * x ^ 2 +
          (((m + 4 : Nat) : ℚ) * (((m + 4 : Nat) : ℚ) - 1) * (((m + 4 : Nat) : ℚ) - 2) / 6) *
            x ^ 3 + (((m + 3 : Nat) : ℚ) * (((m + 3 : Nat) : ℚ) - 1) *
            (((m + 3 : Nat) : ℚ) - 2) / 6) * x ^ 4 =
          (1 + ((m + 3 : Nat) : ℚ) * x +
            (((m + 3 : Nat) : ℚ) * (((m + 3 : Nat) : ℚ) - 1) / 2) * x ^ 2 +
            (((m + 3 : Nat) : ℚ) * (((m + 3 : Nat) : ℚ) - 1) * (((m + 3 : Nat) : ℚ) - 2) / 6) *
              x ^ 3) * (1 + x) := by push_cast; ring
      linarith

private def checkAssoc2Small : Bool :=
  (List.range 10).all fun n => (List.range 10).all fun b =>
    decide (n < 2 ∨ assoc2Stirling n b * 10 ^ (n - b) ≤ (7 * n) ^ (n - b))

private theorem checkAssoc2Small_true : checkAssoc2Small = true := by decide

/-- Inline `[SSS95]` bound on `2`-associated Stirling numbers:
for all `n ≥ 2` and `b : Nat`, `S_{≥2}(n, b) ≤ ((7/10) * n) ^ (n - b)` over `ℚ`. -/
theorem assoc2Stirling_le_seven_tenths_pow (n b : Nat) (hn : 2 ≤ n) :
    (assoc2Stirling n b : ℚ) ≤ ((7 : ℚ) / 10 * (n : ℚ)) ^ (n - b) := by
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    by_cases hb0 : b = 0
    · subst hb0; have h0 : assoc2Stirling n 0 = 0 := by cases n with | zero => omega | succ k => rfl
      rw [h0]; norm_num
    by_cases hgt : n < 2 * b
    · rw [assoc2Stirling_eq_zero_of_two_mul_gt n b hgt]; norm_num
    have h2b : 2 * b ≤ n := Nat.le_of_not_lt hgt
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
    by_cases hn9 : n < 10
    · have hb9 : b < 10 := by omega
      have hchk := checkAssoc2Small_true
      unfold checkAssoc2Small at hchk; rw [List.all_eq_true] at hchk
      have hstep := hchk n (List.mem_range.mpr hn9)
      rw [List.all_eq_true] at hstep
      have hdec := decide_eq_true_eq.mp (hstep b (List.mem_range.mpr hb9))
      rcases hdec with hlt2 | hnat
      · omega
      · have hq : ((assoc2Stirling n b : ℚ) * (10 : ℚ) ^ (n - b)) ≤ ((7 : ℚ) * (n : ℚ)) ^ (n - b) := by
          exact_mod_cast hnat
        rw [show ((7 : ℚ) / 10 * (n : ℚ)) ^ (n - b) =
            ((7 : ℚ) * (n : ℚ)) ^ (n - b) / (10 : ℚ) ^ (n - b) by rw [← div_pow]; ring_nf]
        exact (le_div_iff₀ (by positivity : (0 : ℚ) < (10 : ℚ) ^ (n - b))).mpr hq
    · have hn10 : 10 ≤ n := Nat.le_of_not_lt hn9
      obtain ⟨n'', rfl⟩ : ∃ n'', n = n'' + 2 := ⟨n - 2, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [show assoc2Stirling (n'' + 2) (b' + 1) =
          (b' + 1) * assoc2Stirling (n'' + 1) (b' + 1) + (n'' + 1) * assoc2Stirling n'' b' from rfl]
      push_cast
      let m := n'' - b'
      have hm_eq1 : (n'' + 1) - (b' + 1) = m := by dsimp only [m]; omega
      have ih1 : (assoc2Stirling (n'' + 1) (b' + 1) : ℚ) ≤
          ((7 : ℚ) / 10 * ((n'' + 1 : Nat) : ℚ)) ^ m := by
        simpa [hm_eq1] using ih (n'' + 1) (by omega) (b' + 1) (by omega)
      have ih2 : (assoc2Stirling n'' b' : ℚ) ≤ ((7 : ℚ) / 10 * (n'' : ℚ)) ^ m :=
        ih n'' (by omega) b' (by omega)
      have hmain : (((b' + 1 : Nat) : ℚ) * (assoc2Stirling (n'' + 1) (b' + 1) : ℚ) +
          ((n'' + 1 : Nat) : ℚ) * (assoc2Stirling n'' b' : ℚ)) ≤
          ((7 : ℚ) / 10 * ((n'' + 2 : Nat) : ℚ)) ^ (m + 1) := by
        by_cases hsub : n'' + 1 < 2 * (b' + 1)
        · rw [assoc2Stirling_eq_zero_of_two_mul_gt (n'' + 1) (b' + 1) hsub, Nat.cast_zero, mul_zero,
            zero_add]
          have h2m : 2 * m = n'' := by omega
          have hm1 : 1 ≤ m := by omega
          have hn''pos : (0 : ℚ) < (n'' : ℚ) := by exact_mod_cast (by omega : 0 < n'')
          have hratio2 : (2 : ℚ) ≤ (((n'' + 2 : Nat) : ℚ) / (n'' : ℚ)) ^ m := by
            have heq_r : ((n'' + 2 : Nat) : ℚ) / (n'' : ℚ) = 1 + 2 / (n'' : ℚ) := by
              push_cast; field_simp [ne_of_gt hn''pos]
            have hm_q : (m : ℚ) * (2 / (n'' : ℚ)) = 1 := by
              have h2mq : (2 : ℚ) * (m : ℚ) = (n'' : ℚ) := by exact_mod_cast h2m
              field_simp [ne_of_gt hn''pos]; linarith
            rw [heq_r]; linarith [pow_add_one_ge_linear (by positivity : (0 : ℚ) ≤ 2 / n'') m, hm_q]
          have hpow_n : (n'' : ℚ) ^ m * 2 ≤ ((n'' + 2 : Nat) : ℚ) ^ m := by
            have := mul_le_mul_of_nonneg_left hratio2 (pow_nonneg (le_of_lt hn''pos) m)
            rwa [← mul_pow, mul_div_cancel₀ _ (ne_of_gt hn''pos)] at this
          have h10 : 10 * ((n'' + 1 : Nat) : ℚ) ≤ 7 * ((n'' + 2 : Nat) : ℚ) * 2 := by
            push_cast; linarith
          refine le_trans (mul_le_mul_of_nonneg_left ih2 (by positivity)) ?_
          rw [mul_pow, pow_succ]
          have h710 : (0 : ℚ) ≤ ((7 : ℚ) / 10) ^ m := by positivity
          calc ((n'' + 1 : Nat) : ℚ) * (((7 : ℚ) / 10) ^ m * (n'' : ℚ) ^ m)
              = ((7 : ℚ) / 10) ^ m * (((n'' + 1 : Nat) : ℚ) * (n'' : ℚ) ^ m) := by ring
            _ ≤ ((7 : ℚ) / 10) ^ m *
                (((7 : ℚ) / 10 * ((n'' + 2 : Nat) : ℚ)) * ((n'' + 2 : Nat) : ℚ) ^ m) := by
                refine mul_le_mul_of_nonneg_left ?_ h710
                calc ((n'' + 1 : Nat) : ℚ) * (n'' : ℚ) ^ m
                    ≤ (7 / 10 * ((n'' + 2 : Nat) : ℚ) * 2) * (n'' : ℚ) ^ m :=
                      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                  _ = ((7 : ℚ) / 10 * ((n'' + 2 : Nat) : ℚ)) * ((n'' : ℚ) ^ m * 2) := by ring
                  _ ≤ ((7 : ℚ) / 10 * ((n'' + 2 : Nat) : ℚ)) * ((n'' + 2 : Nat) : ℚ) ^ m :=
                      mul_le_mul_of_nonneg_left hpow_n (by positivity)
            _ = ((7 : ℚ) / 10 * ((n'' + 2 : Nat) : ℚ)) ^ m *
                ((7 : ℚ) / 10 * ((n'' + 2 : Nat) : ℚ)) := by rw [mul_pow]; ring
        · have h2ble : 2 * (b' + 1) ≤ n'' + 1 := Nat.le_of_not_lt hsub
          have hm_ge : n'' + 1 ≤ 2 * m := by omega
          have hm3 : 3 ≤ m := by omega
          have hmq : ((n'' + 1 : Nat) : ℚ) / 2 ≤ (m : ℚ) := by
            have hq : ((n'' + 1 : Nat) : ℚ) ≤ 2 * (m : ℚ) := by exact_mod_cast hm_ge
            linarith
          have hb_q : ((b' + 1 : Nat) : ℚ) ≤ ((n'' + 1 : Nat) : ℚ) / 2 := by
            have hq : 2 * ((b' + 1 : Nat) : ℚ) ≤ ((n'' + 1 : Nat) : ℚ) := by exact_mod_cast h2ble
            linarith
          have hn''pos : (0 : ℚ) < (n'' : ℚ) := by exact_mod_cast (by omega : 0 < n'')
          have hn'pos : (0 : ℚ) < ((n'' + 1 : Nat) : ℚ) := by positivity
          have hx1 : (0 : ℚ) ≤ 1 / ((n'' + 1 : Nat) : ℚ) := by positivity
          have hq1 := pow_add_one_ge_quad hx1 m (by omega)
          have hr1_lower : (13 * ((n'' + 2 : Nat) : ℚ) - 15) / (8 * ((n'' + 1 : Nat) : ℚ)) ≤
              (((n'' + 2 : Nat) : ℚ) / ((n'' + 1 : Nat) : ℚ)) ^ m := by
            rw [show ((n'' + 2 : Nat) : ℚ) / ((n'' + 1 : Nat) : ℚ) = 1 + 1 / ((n'' + 1 : Nat) : ℚ)
              from by push_cast; field_simp [ne_of_gt hn'pos]; ring]
            have hlin1 : ((n'' + 1 : Nat) : ℚ) / 2 * (1 / ((n'' + 1 : Nat) : ℚ)) ≤
                (m : ℚ) * (1 / ((n'' + 1 : Nat) : ℚ)) := mul_le_mul_of_nonneg_right hmq hx1
            have hn_ge2 : (2 : ℚ) ≤ ((n'' + 1 : Nat) : ℚ) := by exact_mod_cast (by omega : 2 ≤ n'' + 1)
            have hlin2 : (((n'' + 1 : Nat) : ℚ) / 2 * (((n'' + 1 : Nat) : ℚ) / 2 - 1) / 2) *
                (1 / ((n'' + 1 : Nat) : ℚ)) ^ 2 ≤
                ((m : ℚ) * ((m : ℚ) - 1) / 2) * (1 / ((n'' + 1 : Nat) : ℚ)) ^ 2 :=
              mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
            have halg : (13 * ((n'' + 2 : Nat) : ℚ) - 15) / (8 * ((n'' + 1 : Nat) : ℚ)) =
                1 + ((n'' + 1 : Nat) : ℚ) / 2 * (1 / ((n'' + 1 : Nat) : ℚ)) +
                (((n'' + 1 : Nat) : ℚ) / 2 * (((n'' + 1 : Nat) : ℚ) / 2 - 1) / 2) *
                  (1 / ((n'' + 1 : Nat) : ℚ)) ^ 2 := by
              push_cast; field_simp [ne_of_gt hn'pos]; ring
            linarith
          have hterm1 : ((b' + 1 : Nat) : ℚ) * (assoc2Stirling (n'' + 1) (b' + 1) : ℚ) ≤
              (9 : ℚ) / 20 * ((7 : ℚ) / 10 * ((n'' + 2 : Nat) : ℚ)) ^ (m + 1) := by
            have hpow1 : (13 * ((n'' + 2 : Nat) : ℚ) - 15) / (8 * ((n'' + 1 : Nat) : ℚ)) *
                ((n'' + 1 : Nat) : ℚ) ^ m ≤ ((n'' + 2 : Nat) : ℚ) ^ m := by
              have := mul_le_mul_of_nonneg_right hr1_lower (pow_nonneg (le_of_lt hn'pos) m)
              rwa [div_pow, div_mul_cancel₀ _ (pow_ne_zero m (ne_of_gt hn'pos))] at this
            have hpoly1 : 800 * ((n'' + 1 : Nat) : ℚ) ^ 2 ≤
                63 * ((n'' + 2 : Nat) : ℚ) * (13 * ((n'' + 2 : Nat) : ℚ) - 15) := by
              have hdiff : 63 * ((n'' + 2 : Nat) : ℚ) * (13 * ((n'' + 2 : Nat) : ℚ) - 15) -
                  800 * ((n'' + 1 : Nat) : ℚ) ^ 2 = 19 * (n'' : ℚ) ^ 2 + 731 * (n'' : ℚ) + 586 := by
                push_cast; ring
              linarith [show (0 : ℚ) ≤ 19 * (n'' : ℚ) ^ 2 + 731 * (n'' : ℚ) + 586 by positivity]
            have hcoef1 : ((b' + 1 : Nat) : ℚ) ≤ 9 / 20 * (7 / 10 * ((n'' + 2 : Nat) : ℚ)) *
                ((13 * ((n'' + 2 : Nat) : ℚ) - 15) / (8 * ((n'' + 1 : Nat) : ℚ))) := by
              rw [show 9 / 20 * (7 / 10 * ((n'' + 2 : Nat) : ℚ)) *
                    ((13 * ((n'' + 2 : Nat) : ℚ) - 15) / (8 * ((n'' + 1 : Nat) : ℚ))) =
                  63 * ((n'' + 2 : Nat) : ℚ) * (13 * ((n'' + 2 : Nat) : ℚ) - 15) /
                    (1600 * ((n'' + 1 : Nat) : ℚ)) by ring,
                le_div_iff₀ (by positivity : (0 : ℚ) < 1600 * ((n'' + 1 : Nat) : ℚ))]
              nlinarith [hb_q, hpoly1]
            refine le_trans (mul_le_mul_of_nonneg_left ih1 (by positivity)) ?_
            rw [mul_pow, pow_succ]
            have h710 : (0 : ℚ) ≤ ((7 : ℚ) / 10) ^ m := by positivity
            have hnum_nn : 0 ≤ 13 * ((n'' + 2 : Nat) : ℚ) - 15 := by push_cast; linarith
            calc ((b' + 1 : Nat) : ℚ) * (((7 : ℚ) / 10) ^ m * ((n'' + 1 : Nat) : ℚ) ^ m)
                = ((7 : ℚ) / 10) ^ m * (((b' + 1 : Nat) : ℚ) * ((n'' + 1 : Nat) : ℚ) ^ m) := by ring
              _ ≤ ((7 : ℚ) / 10) ^ m * ((9 / 20 * (7 / 10 * ((n'' + 2 : Nat) : ℚ)) *
                    ((13 * ((n'' + 2 : Nat) : ℚ) - 15) / (8 * ((n'' + 1 : Nat) : ℚ)))) *
                    ((n'' + 1 : Nat) : ℚ) ^ m) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef1 (by positivity)) h710
              _ = ((7 : ℚ) / 10) ^ m * (9 / 20 * (7 / 10 * ((n'' + 2 : Nat) : ℚ))) *
                    (((13 * ((n'' + 2 : Nat) : ℚ) - 15) / (8 * ((n'' + 1 : Nat) : ℚ))) *
                      ((n'' + 1 : Nat) : ℚ) ^ m) := by ring
              _ ≤ ((7 : ℚ) / 10) ^ m * (9 / 20 * (7 / 10 * ((n'' + 2 : Nat) : ℚ))) *
                    ((n'' + 2 : Nat) : ℚ) ^ m := mul_le_mul_of_nonneg_left hpow1 (by positivity)
              _ = 9 / 20 * (((7 : ℚ) / 10 * ((n'' + 2 : Nat) : ℚ)) ^ m *
                    ((7 : ℚ) / 10 * ((n'' + 2 : Nat) : ℚ))) := by rw [mul_pow]; ring
          have hx2 : (0 : ℚ) ≤ 2 / (n'' : ℚ) := by positivity
          have hq2 := pow_add_one_ge_cubic hx2 m hm3
          let num2 : ℚ := 6 * (n'' : ℚ) ^ 3 + 6 * ((n'' + 1 : Nat) : ℚ) * (n'' : ℚ) ^ 2 +
            3 * ((n'' + 1 : Nat) : ℚ) * ((n'' - 1 : Nat) : ℚ) * (n'' : ℚ) +
            ((n'' + 1 : Nat) : ℚ) * ((n'' - 1 : Nat) : ℚ) * ((n'' - 3 : Nat) : ℚ)
          have hn''8 : 8 ≤ n'' := by omega
          have hm1_eq : ((n'' - 1 : Nat) : ℚ) = (n'' : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n'')]; norm_num
          have hm3_eq : ((n'' - 3 : Nat) : ℚ) = (n'' : ℚ) - 3 := by
            rw [Nat.cast_sub (by omega : 3 ≤ n'')]; norm_num
          have hr2_lower : num2 / (6 * (n'' : ℚ) ^ 3) ≤
              (((n'' + 2 : Nat) : ℚ) / (n'' : ℚ)) ^ m := by
            rw [show ((n'' + 2 : Nat) : ℚ) / (n'' : ℚ) = 1 + 2 / (n'' : ℚ) from by
              push_cast; field_simp [ne_of_gt hn''pos]]
            have hmq' : ((n'' : ℚ) + 1) / 2 ≤ (m : ℚ) := by push_cast at hmq; exact hmq
            have hc1 : ((n'' + 1 : Nat) : ℚ) / 2 * (2 / (n'' : ℚ)) ≤
                (m : ℚ) * (2 / (n'' : ℚ)) := mul_le_mul_of_nonneg_right hmq hx2
            have hn_m1 : (((n'' - 1 : Nat) : ℚ) / 2) ≤ (m : ℚ) - 1 := by rw [hm1_eq]; linarith
            have hn_m3 : (((n'' - 3 : Nat) : ℚ) / 2) ≤ (m : ℚ) - 2 := by rw [hm3_eq]; linarith
            have hm1_nn : (0 : ℚ) ≤ (m : ℚ) - 1 := by
              have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 1 ≤ m)
              linarith
            have hc2 : (((n'' + 1 : Nat) : ℚ) / 2 * (((n'' - 1 : Nat) : ℚ) / 2) / 2) *
                (2 / (n'' : ℚ)) ^ 2 ≤ ((m : ℚ) * ((m : ℚ) - 1) / 2) * (2 / (n'' : ℚ)) ^ 2 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
                (mul_le_mul hmq hn_m1 (by positivity) (by positivity)) (by norm_num)) (sq_nonneg _)
            have hc3 : (((n'' + 1 : Nat) : ℚ) / 2 * (((n'' - 1 : Nat) : ℚ) / 2) *
                (((n'' - 3 : Nat) : ℚ) / 2) / 6) * (2 / (n'' : ℚ)) ^ 3 ≤
                ((m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6) * (2 / (n'' : ℚ)) ^ 3 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
                (mul_le_mul (mul_le_mul hmq hn_m1 (by positivity) (Nat.cast_nonneg _)) hn_m3
                  (by positivity) (mul_nonneg (Nat.cast_nonneg _) hm1_nn)) (by norm_num)) (by positivity)
            have halg : num2 / (6 * (n'' : ℚ) ^ 3) =
                1 + ((n'' + 1 : Nat) : ℚ) / 2 * (2 / (n'' : ℚ)) +
                (((n'' + 1 : Nat) : ℚ) / 2 * (((n'' - 1 : Nat) : ℚ) / 2) / 2) *
                  (2 / (n'' : ℚ)) ^ 2 + (((n'' + 1 : Nat) : ℚ) / 2 *
                  (((n'' - 1 : Nat) : ℚ) / 2) * (((n'' - 3 : Nat) : ℚ) / 2) / 6) *
                  (2 / (n'' : ℚ)) ^ 3 := by
              dsimp only [num2]; field_simp [ne_of_gt hn''pos]; ring
            linarith
          have hterm2 : ((n'' + 1 : Nat) : ℚ) * (assoc2Stirling n'' b' : ℚ) ≤
              (11 : ℚ) / 20 * ((7 : ℚ) / 10 * ((n'' + 2 : Nat) : ℚ)) ^ (m + 1) := by
            have hpow2 : num2 / (6 * (n'' : ℚ) ^ 3) * (n'' : ℚ) ^ m ≤ ((n'' + 2 : Nat) : ℚ) ^ m := by
              have := mul_le_mul_of_nonneg_right hr2_lower (pow_nonneg (le_of_lt hn''pos) m)
              rwa [div_pow, div_mul_cancel₀ _ (pow_ne_zero m (ne_of_gt hn''pos))] at this
            have hpoly2 : 1200 * ((n'' + 1 : Nat) : ℚ) * (n'' : ℚ) ^ 3 ≤
                77 * ((n'' + 2 : Nat) : ℚ) * num2 := by
              let u : ℚ := (n'' : ℚ) - 8
              have hu : 0 ≤ u := sub_nonneg.mpr (by exact_mod_cast hn''8)
              have hid : 77 * ((n'' + 2 : Nat) : ℚ) * num2 -
                  1200 * ((n'' + 1 : Nat) : ℚ) * (n'' : ℚ) ^ 3 =
                  903750 + 354655 * u + 48322 * u ^ 2 + 2519 * u ^ 3 + 32 * u ^ 4 := by
                dsimp only [num2, u]; rw [hm1_eq, hm3_eq]; push_cast; ring
              linarith [show (0 : ℚ) ≤ 903750 + 354655 * u + 48322 * u ^ 2 +
                2519 * u ^ 3 + 32 * u ^ 4 by positivity]
            have hcoef2 : ((n'' + 1 : Nat) : ℚ) ≤ 11 / 20 * (7 / 10 * ((n'' + 2 : Nat) : ℚ)) *
                (num2 / (6 * (n'' : ℚ) ^ 3)) := by
              rw [show 11 / 20 * (7 / 10 * ((n'' + 2 : Nat) : ℚ)) * (num2 / (6 * (n'' : ℚ) ^ 3)) =
                  77 * ((n'' + 2 : Nat) : ℚ) * num2 / (1200 * (n'' : ℚ) ^ 3) by ring,
                le_div_iff₀ (by positivity : (0 : ℚ) < 1200 * (n'' : ℚ) ^ 3)]
              linarith
            refine le_trans (mul_le_mul_of_nonneg_left ih2 (by positivity)) ?_
            rw [mul_pow, pow_succ]
            have h710 : (0 : ℚ) ≤ ((7 : ℚ) / 10) ^ m := by positivity
            have hnum2_nn : (0 : ℚ) ≤ num2 := by dsimp only [num2]; positivity
            calc ((n'' + 1 : Nat) : ℚ) * (((7 : ℚ) / 10) ^ m * (n'' : ℚ) ^ m)
                = ((7 : ℚ) / 10) ^ m * (((n'' + 1 : Nat) : ℚ) * (n'' : ℚ) ^ m) := by ring
              _ ≤ ((7 : ℚ) / 10) ^ m *
                  ((11 / 20 * (7 / 10 * ((n'' + 2 : Nat) : ℚ)) * (num2 / (6 * (n'' : ℚ) ^ 3))) *
                    (n'' : ℚ) ^ m) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef2 (by positivity)) h710
              _ = ((7 : ℚ) / 10) ^ m * (11 / 20 * (7 / 10 * ((n'' + 2 : Nat) : ℚ))) *
                    (num2 / (6 * (n'' : ℚ) ^ 3) * (n'' : ℚ) ^ m) := by ring
              _ ≤ ((7 : ℚ) / 10) ^ m * (11 / 20 * (7 / 10 * ((n'' + 2 : Nat) : ℚ))) *
                    ((n'' + 2 : Nat) : ℚ) ^ m := mul_le_mul_of_nonneg_left hpow2 (by positivity)
              _ = 11 / 20 * (((7 : ℚ) / 10 * ((n'' + 2 : Nat) : ℚ)) ^ m *
                    ((7 : ℚ) / 10 * ((n'' + 2 : Nat) : ℚ))) := by rw [mul_pow]; ring
          linarith
      rw [show (n'' + 1) - b' = m + 1 by dsimp only [m]; omega]
      push_cast at hmain ⊢; exact hmain

private theorem geom_seven_tenths_tele : ∀ h : Nat, 1 ≤ h →
    ∑ b ∈ Finset.Icc 1 h,
      (((7 : ℚ) / 10) ^ (h + h - b) - ((7 : ℚ) / 10) ^ (h + h - (b - 1))) =
      ((7 : ℚ) / 10) ^ h - ((7 : ℚ) / 10) ^ (h + h)
  | 0, hh => by omega
  | 1, _ => by norm_num
  | k + 2, _ => by
      have ih := geom_seven_tenths_tele (k + 1) (by omega)
      have hsplit : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hsh : ∀ j ∈ Finset.Icc 1 (k + 1),
          ((7 : ℚ) / 10) ^ (k + 2 + (k + 2) - j) - ((7 : ℚ) / 10) ^ (k + 2 + (k + 2) - (j - 1)) =
          ((7 : ℚ) / 10) ^ 2 *
            (((7 : ℚ) / 10) ^ (k + 1 + (k + 1) - j) - ((7 : ℚ) / 10) ^ (k + 1 + (k + 1) - (j - 1))) := by
        intro j hj
        have hj1 := (Finset.mem_Icc.mp hj).1; have hjk := (Finset.mem_Icc.mp hj).2
        rw [show k + 2 + (k + 2) - j = 2 + (k + 1 + (k + 1) - j) by omega,
          show k + 2 + (k + 2) - (j - 1) = 2 + (k + 1 + (k + 1) - (j - 1)) by omega, pow_add, pow_add]
        ring
      rw [Finset.sum_congr rfl hsh, ← Finset.mul_sum, ih,
        show k + 2 + (k + 2) - (k + 2) = k + 2 by omega,
        show k + 2 + (k + 2) - (k + 2 - 1) = k + 3 by omega]
      have hc1 : ((7 : ℚ) / 10) ^ 2 * ((7 : ℚ) / 10) ^ (k + 1) = ((7 : ℚ) / 10) ^ (k + 3) := by
        rw [← pow_add]; congr 1; omega
      have hc2 : ((7 : ℚ) / 10) ^ 2 * ((7 : ℚ) / 10) ^ (k + 1 + (k + 1)) =
          ((7 : ℚ) / 10) ^ (k + 2 + (k + 2)) := by rw [← pow_add]; congr 1; omega
      linarith [hc1, hc2]

/-- Weighted sum bound for `2`-associated Stirling numbers:
for every positive even `t` (`2 ≤ t`), `∑_{b=1}^{t/2} S_{≥2}(t, b) / t^{t - b} ≤ 1`. -/
theorem sum_assoc2Stirling_weighted_le_one {t : Nat} (ht2 : 2 ≤ t) (ht_even : Even t) :
    ∑ b ∈ Finset.Icc 1 (t / 2), (assoc2Stirling t b : ℚ) / (t : ℚ) ^ (t - b) ≤ 1 := by
  have htpos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (by omega : 0 < t)
  have h1 : ∑ b ∈ Finset.Icc 1 (t / 2), (assoc2Stirling t b : ℚ) / (t : ℚ) ^ (t - b) ≤
      ∑ b ∈ Finset.Icc 1 (t / 2), ((7 : ℚ) / 10) ^ (t - b) := by
    refine Finset.sum_le_sum fun b _ => ?_
    have hst := assoc2Stirling_le_seven_tenths_pow t b ht2
    rw [mul_pow] at hst
    exact (div_le_iff₀ (by positivity : (0 : ℚ) < (t : ℚ) ^ (t - b))).mpr hst
  refine le_trans h1 ?_
  obtain ⟨h, rfl⟩ := ht_even
  rw [show (h + h) / 2 = h by omega]
  by_cases hh4 : h < 4
  · interval_cases h <;> norm_num [Finset.sum_Icc_succ_top]
  · have htele : (3 : ℚ) / 10 * ∑ b ∈ Finset.Icc 1 h, ((7 : ℚ) / 10) ^ (h + h - b) =
        ((7 : ℚ) / 10) ^ h - ((7 : ℚ) / 10) ^ (h + h) := by
      have hterm : ∀ b ∈ Finset.Icc 1 h, (3 : ℚ) / 10 * ((7 : ℚ) / 10) ^ (h + h - b) =
          ((7 : ℚ) / 10) ^ (h + h - b) - ((7 : ℚ) / 10) ^ (h + h - (b - 1)) := fun b hb => by
        have hb1 := (Finset.mem_Icc.mp hb).1; have hbh := (Finset.mem_Icc.mp hb).2
        rw [show h + h - (b - 1) = (h + h - b) + 1 by omega, pow_succ]; ring
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
      exact geom_seven_tenths_tele h (by omega)
    have hpow4 : ((7 : ℚ) / 10) ^ h ≤ ((7 : ℚ) / 10) ^ 4 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_of_not_lt hh4)
    have hnn : (0 : ℚ) ≤ ((7 : ℚ) / 10) ^ (h + h) := by positivity
    have hlt : ((7 : ℚ) / 10) ^ h - ((7 : ℚ) / 10) ^ (h + h) ≤ (3 : ℚ) / 10 := by
      have : ((7 : ℚ) / 10) ^ 4 = 2401 / 10000 := by norm_num
      linarith
    linarith

/-- Predicate stating that `P` partitions `Fin n` into `b` nonempty blocks each of size at least `2`. -/
def IsBlockGe2Partition (n b : Nat) (P : Finset (Finset (Fin n))) : Prop :=
  P.card = b ∧ (∀ B ∈ P, 2 ≤ B.card) ∧
    (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧ P.biUnion id = Finset.univ

/-- Finset of all partitions of `Fin n` into `b` blocks of size at least `2`. -/
noncomputable def blockGe2Parts (n b : Nat) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact Finset.univ.filter (IsBlockGe2Partition n b)

private def shrinkBlock (n : Nat) (B : Finset (Fin (n + 2))) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j : Fin (n + 1) => j.castSucc ∈ B

private theorem shrinkBlock_image (n : Nat) (B : Finset (Fin (n + 2))) :
    (shrinkBlock n B).image Fin.castSucc = B.erase (Fin.last (n + 1)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_erase, shrinkBlock, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(Fin.castSucc_lt_last j).ne, hj⟩
  · rintro ⟨hne, hxB⟩
    have hlt : x.1 < n + 1 := by
      have hle : x.1 ≤ n + 1 := Nat.lt_succ_iff.mp x.isLt
      have hnv : x.1 ≠ n + 1 := fun hv => hne (Fin.ext hv)
      omega
    exact ⟨⟨x.1, hlt⟩, by simpa using hxB, rfl⟩

private def dropJBlock (n : Nat) (j₀ : Fin (n + 1)) (B : Finset (Fin (n + 2))) :
    Finset (Fin n) :=
  Finset.univ.filter fun r : Fin n => (j₀.succAbove r).castSucc ∈ B

private theorem dropJBlock_image (n : Nat) (j₀ : Fin (n + 1)) (B : Finset (Fin (n + 2)))
    (hj : j₀.castSucc ∉ B) (hl : Fin.last (n + 1) ∉ B) :
    (dropJBlock n j₀ B).image (fun r : Fin n => (j₀.succAbove r).castSucc) = B := by
  ext x
  simp only [Finset.mem_image, dropJBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact hr
  · intro hxB
    have hne_l : x ≠ Fin.last (n + 1) := fun h => hl (h ▸ hxB)
    have hlt : x.1 < n + 1 := by
      have hle : x.1 ≤ n + 1 := Nat.lt_succ_iff.mp x.isLt
      have hnv : x.1 ≠ n + 1 := fun hv => hne_l (Fin.ext hv)
      omega
    let y : Fin (n + 1) := ⟨x.1, hlt⟩
    have hy_eq : y.castSucc = x := Fin.ext rfl
    have hy_ne : y ≠ j₀ := fun h => hj (by rw [← h, hy_eq]; exact hxB)
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hy_ne
    exact ⟨r, by rw [hr, hy_eq]; exact hxB, by rw [hr, hy_eq]⟩

private noncomputable def lastBlock (n : Nat) (P : Finset (Finset (Fin (n + 2)))) :
    Finset (Fin (n + 2)) :=
  by
    classical
    exact if h : Fin.last (n + 1) ∈ P.biUnion id then
      Classical.choose (Finset.mem_biUnion.mp h)
    else ∅

private theorem lastBlock_spec {n b : Nat} {P : Finset (Finset (Fin (n + 2)))}
    (hP : IsBlockGe2Partition (n + 2) (b + 1) P) :
    lastBlock n P ∈ P ∧ Fin.last (n + 1) ∈ lastBlock n P ∧
      ∀ B ∈ P, Fin.last (n + 1) ∈ B → B = lastBlock n P := by
  have hmem : Fin.last (n + 1) ∈ P.biUnion id := by rw [hP.2.2.2]; exact Finset.mem_univ _
  have hdef : lastBlock n P = Classical.choose (Finset.mem_biUnion.mp hmem) := by
    unfold lastBlock
    split_ifs
    rfl
  have hs := Classical.choose_spec (Finset.mem_biUnion.mp hmem)
  rw [← hdef] at hs
  refine ⟨hs.1, hs.2, fun B hB hlast => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hP.2.2.1 hB hs.1 hne) hlast hs.2

private noncomputable def pairMate (n : Nat) (B₀ : Finset (Fin (n + 2))) : Fin (n + 1) :=
  by
    classical
    exact if h : ∃ x : Fin (n + 1), B₀.erase (Fin.last (n + 1)) = {x.castSucc} then
      Classical.choose h
    else 0

private theorem pairMate_spec {n : Nat} {B₀ : Finset (Fin (n + 2))}
    (h2 : B₀.card = 2) (hlast : Fin.last (n + 1) ∈ B₀) :
    B₀ = {(pairMate n B₀).castSucc, Fin.last (n + 1)} := by
  let last := Fin.last (n + 1)
  have he1 : (B₀.erase last).card = 1 := by rw [Finset.card_erase_of_mem hlast, h2]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp he1
  have hy_ne : y ≠ last := (Finset.mem_erase.mp (by rw [hy]; simp)).1
  have hlt : y.1 < n + 1 := by
    have hle : y.1 ≤ n + 1 := Nat.lt_succ_iff.mp y.isLt
    have hnv : y.1 ≠ n + 1 := fun hv => hy_ne (Fin.ext hv)
    omega
  have hex : ∃ x : Fin (n + 1), B₀.erase last = {x.castSucc} :=
    ⟨⟨y.1, hlt⟩, by simpa [Fin.castSucc] using hy⟩
  have hdef : pairMate n B₀ = Classical.choose hex := by
    unfold pairMate
    split_ifs with h
    · rfl
    · exact absurd hex h
  have hspec := Classical.choose_spec hex
  rw [← hdef] at hspec
  calc B₀ = insert last (B₀.erase last) := (Finset.insert_erase hlast).symm
    _ = insert last {(pairMate n B₀).castSucc} := by rw [hspec]
    _ = {(pairMate n B₀).castSucc, last} := by ext x; simp [or_comm]

private noncomputable def encPartRaw (n : Nat) (P : Finset (Finset (Fin (n + 2)))) :
    (Finset (Finset (Fin (n + 1))) × Finset (Fin (n + 1))) ⊕
      (Fin (n + 1) × Finset (Finset (Fin n))) :=
  let B₀ := lastBlock n P
  if 3 ≤ B₀.card then
    Sum.inl (P.image (shrinkBlock n), shrinkBlock n B₀)
  else
    let j₀ := pairMate n B₀
    Sum.inr (j₀, (P.erase B₀).image (dropJBlock n j₀))

private def decPartRaw (n : Nat) :
    (Finset (Finset (Fin (n + 1))) × Finset (Fin (n + 1))) ⊕
      (Fin (n + 1) × Finset (Finset (Fin n))) →
      Finset (Finset (Fin (n + 2)))
  | Sum.inl (P', B₀') =>
      insert (insert (Fin.last (n + 1)) (B₀'.image Fin.castSucc))
        ((P'.erase B₀').image (Finset.image Fin.castSucc))
  | Sum.inr (j₀, Q') =>
      insert ({j₀.castSucc, Fin.last (n + 1)} : Finset (Fin (n + 2)))
        (Q'.image (Finset.image fun r : Fin n => (j₀.succAbove r).castSucc))

private theorem encPartRaw_left_inv {n b : Nat} {P : Finset (Finset (Fin (n + 2)))}
    (hP : IsBlockGe2Partition (n + 2) (b + 1) P) :
    decPartRaw n (encPartRaw n P) = P := by
  classical
  let last := Fin.last (n + 1)
  obtain ⟨hB₀_mem, hB₀_last, huniq⟩ := lastBlock_spec hP
  dsimp only [encPartRaw]
  by_cases hcard3 : 3 ≤ (lastBlock n P).card
  · simp only [hcard3, ↓reduceIte]
    unfold decPartRaw
    have hB₀_eq : insert last ((shrinkBlock n (lastBlock n P)).image Fin.castSucc) =
        lastBlock n P := by
      rw [shrinkBlock_image, Finset.insert_erase hB₀_last]
    ext B
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    rw [hB₀_eq]
    constructor
    · rintro (rfl | ⟨B', ⟨hne', B₁, hB₁, rfl⟩, rfl⟩)
      · exact hB₀_mem
      · have hlast1 : last ∉ B₁ := fun hl => hne' (by rw [huniq B₁ hB₁ hl])
        rwa [shrinkBlock_image, Finset.erase_eq_of_notMem hlast1]
    · intro hBP
      by_cases hBB₀ : B = lastBlock n P
      · exact Or.inl hBB₀
      · have hlastB : last ∉ B := fun hl => hBB₀ (huniq B hBP hl)
        refine Or.inr ⟨shrinkBlock n B, ⟨?_, ⟨B, hBP, rfl⟩⟩, ?_⟩
        · intro hsh
          have hdisj := hP.2.2.1 hBP hB₀_mem hBB₀
          have hc2 : 2 ≤ B.card := hP.2.1 B hBP
          have hne_s : (shrinkBlock n B).Nonempty := by
            have hc_img : ((shrinkBlock n B).image Fin.castSucc).card = (shrinkBlock n B).card :=
              Finset.card_image_of_injective _ (Fin.castSucc_injective (n + 1))
            rw [← Finset.card_pos, ← hc_img, shrinkBlock_image, Finset.erase_eq_of_notMem hlastB]
            omega
          obtain ⟨j, hj⟩ := hne_s
          have hj0 : j ∈ shrinkBlock n (lastBlock n P) := hsh ▸ hj
          simp only [shrinkBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj0
          exact Finset.disjoint_left.mp hdisj hj hj0
        · rw [shrinkBlock_image, Finset.erase_eq_of_notMem hlastB]
  · simp only [hcard3, ↓reduceIte]
    unfold decPartRaw
    have hB₀_2 : (lastBlock n P).card = 2 := by have := hP.2.1 (lastBlock n P) hB₀_mem; omega
    let j₀ := pairMate n (lastBlock n P)
    have hB₀_eq : lastBlock n P = {j₀.castSucc, last} := pairMate_spec hB₀_2 hB₀_last
    have hdrop_eq : ∀ B ∈ P.erase (lastBlock n P),
        (dropJBlock n j₀ B).image (fun r => (j₀.succAbove r).castSucc) = B := fun B hB => by
      have hdisj := hP.2.2.1 (Finset.mem_erase.mp hB).2 hB₀_mem (Finset.mem_erase.mp hB).1
      exact dropJBlock_image n j₀ B
        (fun h => Finset.disjoint_left.mp hdisj h (by change j₀.castSucc ∈ lastBlock n P; rw [hB₀_eq]; simp))
        (fun h => Finset.disjoint_left.mp hdisj h hB₀_last)
    ext B
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    rw [← hB₀_eq]
    constructor
    · rintro (rfl | ⟨C, ⟨B₁, hB₁, rfl⟩, rfl⟩)
      · exact hB₀_mem
      · rw [hdrop_eq B₁ (Finset.mem_erase.mpr hB₁)]; exact hB₁.2
    · intro hBP
      by_cases hBB₀ : B = lastBlock n P
      · exact Or.inl hBB₀
      · exact Or.inr ⟨dropJBlock n j₀ B, ⟨B, ⟨hBB₀, hBP⟩, rfl⟩,
          hdrop_eq B (Finset.mem_erase.mpr ⟨hBB₀, hBP⟩)⟩

private theorem blockGe2Parts_empty_of_lt {n b : Nat} (hlt : n < 2 * b) :
    blockGe2Parts n b = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  have hpart := (Finset.mem_filter.mp hP).2
  have hle : 2 * b ≤ n := by
    calc 2 * b = ∑ _B ∈ P, 2 := by rw [Finset.sum_const, hpart.1, smul_eq_mul, mul_comm]
      _ ≤ ∑ B ∈ P, B.card := Finset.sum_le_sum fun B hB => hpart.2.1 B hB
      _ = (P.biUnion id).card := (Finset.card_biUnion fun B₁ h1 B₂ h2 h => hpart.2.2.1 h1 h2 h).symm
      _ = n := by rw [hpart.2.2.2, Finset.card_univ, Fintype.card_fin]
  omega

/-- Combinatorial upper bound `(blockGe2Parts n b).card ≤ assoc2Stirling n b` proved by
explicit injection splitting on the block containing the last element. -/
theorem card_blockGe2Parts_le : ∀ n b : Nat, (blockGe2Parts n b).card ≤ assoc2Stirling n b
  | 0, 0 => by
      classical
      have hsub : blockGe2Parts 0 0 ⊆ ({∅} : Finset (Finset (Finset (Fin 0)))) := fun P hP => by
        simp only [blockGe2Parts, Finset.mem_filter, Finset.mem_univ, true_and, IsBlockGe2Partition] at hP
        rw [Finset.mem_singleton, Finset.card_eq_zero.mp hP.1]
      exact le_trans (Finset.card_le_card hsub) (by decide)
  | 0, b + 1 => by simp [blockGe2Parts_empty_of_lt (n := 0) (b := b + 1) (by omega)]
  | 1, b + 1 => by simp [blockGe2Parts_empty_of_lt (n := 1) (b := b + 1) (by omega)]
  | n + 1, 0 => by
      classical
      have hempty : blockGe2Parts (n + 1) 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro P hP
        have hpart := (Finset.mem_filter.mp hP).2
        have huni := hpart.2.2.2
        rw [Finset.card_eq_zero.mp hpart.1, Finset.biUnion_empty] at huni
        have h0 : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ _
        rw [← huni] at h0; exact Finset.notMem_empty _ h0
      simp [hempty, assoc2Stirling]
  | n + 2, b + 1 => by
      classical
      have ih1 := card_blockGe2Parts_le (n + 1) (b + 1)
      have ih2 := card_blockGe2Parts_le n b
      let L : Type :=
        Σ P' : blockGe2Parts (n + 1) (b + 1), { B' : Finset (Fin (n + 1)) // B' ∈ P'.1 }
      let R : Type := Fin (n + 1) × blockGe2Parts n b
      let last : Fin (n + 2) := Fin.last (n + 1)
      let henc_mem : ∀ P : blockGe2Parts (n + 2) (b + 1), L ⊕ R := fun P =>
        have hP := (Finset.mem_filter.mp P.2).2
        have hB₀ := lastBlock_spec hP
        if hcard3 : 3 ≤ (lastBlock n P.1).card then
          have hshrink_eq : ∀ B ∈ P.1, (shrinkBlock n B).image Fin.castSucc =
              if B = lastBlock n P.1 then B.erase last else B := fun B hB => by
            rw [shrinkBlock_image]
            split_ifs with hBB₀
            · rfl
            · exact Finset.erase_eq_of_notMem fun hl => hBB₀ (hB₀.2.2 B hB hl)
          have hshrink_inj : Set.InjOn (shrinkBlock n) P.1 := fun B₁ hB₁ B₂ hB₂ heq => by
            by_contra hne
            have hdisj := hP.2.2.1 hB₁ hB₂ hne
            have hne_s : (shrinkBlock n B₁).Nonempty := by
              have hc : 2 ≤ (shrinkBlock n B₁).card := by
                have hc_img : ((shrinkBlock n B₁).image Fin.castSucc).card =
                    (shrinkBlock n B₁).card :=
                  Finset.card_image_of_injective _ (Fin.castSucc_injective (n + 1))
                rw [← hc_img, hshrink_eq B₁ hB₁]
                split_ifs with hBB₀
                · have h3 : 3 ≤ B₁.card := hBB₀ ▸ hcard3
                  rw [Finset.card_erase_of_mem (hBB₀ ▸ hB₀.2.1)]; omega
                · exact hP.2.1 B₁ hB₁
              exact Finset.card_pos.mp (by omega)
            obtain ⟨j, hj⟩ := hne_s
            have hj2 : j ∈ shrinkBlock n B₂ := heq ▸ hj
            simp only [shrinkBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj2
            exact Finset.disjoint_left.mp hdisj hj hj2
          have hP'_mem : P.1.image (shrinkBlock n) ∈ blockGe2Parts (n + 1) (b + 1) := by
            rw [blockGe2Parts, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
            · rw [Finset.card_image_of_injOn hshrink_inj, hP.1]
            · intro B' hB'
              obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hB'
              have hc_img : ((shrinkBlock n B).image Fin.castSucc).card =
                  (shrinkBlock n B).card :=
                Finset.card_image_of_injective _ (Fin.castSucc_injective (n + 1))
              rw [← hc_img, hshrink_eq B hBP]
              split_ifs with hBB₀
              · have h3 : 3 ≤ B.card := hBB₀ ▸ hcard3
                rw [Finset.card_erase_of_mem (hBB₀ ▸ hB₀.2.1)]; omega
              · exact hP.2.1 B hBP
            · intro B₁' hB₁' B₂' hB₂' hne'
              obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hB₁'
              obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hB₂'
              have hdisj := hP.2.2.1 hB₁ hB₂ fun h => hne' (by rw [h])
              dsimp only [Function.onFun, id_def]
              rw [Finset.disjoint_left]
              intro j hj1 hj2
              simp only [shrinkBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
              exact Finset.disjoint_left.mp hdisj hj1 hj2
            · ext j
              simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, iff_true]
              have hmem : j.castSucc ∈ P.1.biUnion id := by
                rw [hP.2.2.2]; exact Finset.mem_univ _
              obtain ⟨B, hBP, hjB⟩ := Finset.mem_biUnion.mp hmem
              exact ⟨shrinkBlock n B, ⟨B, hBP, rfl⟩, by simpa [shrinkBlock] using hjB⟩
          Sum.inl ⟨⟨P.1.image (shrinkBlock n), hP'_mem⟩,
            ⟨shrinkBlock n (lastBlock n P.1), Finset.mem_image_of_mem _ hB₀.1⟩⟩
        else
          have hB₀_2 : (lastBlock n P.1).card = 2 := by
            have := hP.2.1 (lastBlock n P.1) hB₀.1; omega
          let j₀ := pairMate n (lastBlock n P.1)
          have hB₀_eq : lastBlock n P.1 = {j₀.castSucc, last} := pairMate_spec hB₀_2 hB₀.2.1
          let emb : Fin n → Fin (n + 2) := fun r => (j₀.succAbove r).castSucc
          have hemb_inj : Function.Injective emb :=
            (Fin.castSucc_injective (n + 1)).comp j₀.succAbove_right_injective
          have hdrop_eq : ∀ B ∈ P.1.erase (lastBlock n P.1),
              (dropJBlock n j₀ B).image emb = B := fun B hB => by
            have hdisj := hP.2.2.1 (Finset.mem_erase.mp hB).2 hB₀.1 (Finset.mem_erase.mp hB).1
            exact dropJBlock_image n j₀ B
              (fun h => Finset.disjoint_left.mp hdisj h
                (by change j₀.castSucc ∈ lastBlock n P.1; rw [hB₀_eq]; simp))
              (fun h => Finset.disjoint_left.mp hdisj h hB₀.2.1)
          have hdrop_inj : Set.InjOn (dropJBlock n j₀) (P.1.erase (lastBlock n P.1)) :=
              fun B₁ hB₁ B₂ hB₂ heq => by
            have h1 := congrArg (Finset.image emb) heq
            rwa [hdrop_eq B₁ hB₁, hdrop_eq B₂ hB₂] at h1
          have hQ'_mem : (P.1.erase (lastBlock n P.1)).image (dropJBlock n j₀) ∈
              blockGe2Parts n b := by
            rw [blockGe2Parts, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
            · rw [Finset.card_image_of_injOn hdrop_inj, Finset.card_erase_of_mem hB₀.1,
                hP.1]; omega
            · intro C hC
              obtain ⟨B, hBP, rfl⟩ := Finset.mem_image.mp hC
              have hc : (dropJBlock n j₀ B).card = ((dropJBlock n j₀ B).image emb).card :=
                (Finset.card_image_of_injective _ hemb_inj).symm
              rw [hc, hdrop_eq B hBP]
              exact hP.2.1 B (Finset.mem_erase.mp hBP).2
            · intro C₁ hC₁ C₂ hC₂ hneC
              obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hC₁
              obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hC₂
              have hdisj := hP.2.2.1 (Finset.mem_erase.mp hB₁).2
                (Finset.mem_erase.mp hB₂).2 fun h => hneC (by rw [h])
              dsimp only [Function.onFun, id_def]
              rw [Finset.disjoint_left]
              intro r hr1 hr2
              simp only [dropJBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
              exact Finset.disjoint_left.mp hdisj hr1 hr2
            · ext r
              simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, iff_true]
              have hmem : emb r ∈ P.1.biUnion id := by rw [hP.2.2.2]; exact Finset.mem_univ _
              obtain ⟨B, hBP, hrB⟩ := Finset.mem_biUnion.mp hmem
              dsimp only [id_def] at hrB
              have hne : B ≠ lastBlock n P.1 := fun h => by
                subst h; rw [hB₀_eq, Finset.mem_insert, Finset.mem_singleton] at hrB
                rcases hrB with heq | heq
                · exact Fin.succAbove_ne j₀ r ((Fin.castSucc_injective (n + 1)) heq)
                · exact (Fin.castSucc_lt_last (j₀.succAbove r)).ne heq
              exact ⟨dropJBlock n j₀ B, ⟨B, Finset.mem_erase.mpr ⟨hne, hBP⟩, rfl⟩,
                by simpa [dropJBlock] using hrB⟩
          Sum.inr ⟨j₀, ⟨(P.1.erase (lastBlock n P.1)).image (dropJBlock n j₀), hQ'_mem⟩⟩
      let strip : L ⊕ R →
          (Finset (Finset (Fin (n + 1))) × Finset (Fin (n + 1))) ⊕
            (Fin (n + 1) × Finset (Finset (Fin n)))
        | Sum.inl ⟨P', B₀'⟩ => Sum.inl (P'.1, B₀'.1)
        | Sum.inr ⟨j₀, Q'⟩ => Sum.inr (j₀, Q'.1)
      have hstrip_eq : ∀ P : blockGe2Parts (n + 2) (b + 1), strip (henc_mem P) = encPartRaw n P.1 := by
        intro P
        dsimp only [henc_mem, encPartRaw, strip]
        split_ifs <;> rfl
      have henc_inj : Function.Injective henc_mem := fun P₁ P₂ heq => by
        have hraw := congrArg (decPartRaw n ∘ strip) heq
        dsimp only [Function.comp_def] at hraw
        rw [hstrip_eq P₁, hstrip_eq P₂,
          encPartRaw_left_inv (Finset.mem_filter.mp P₁.2).2,
          encPartRaw_left_inv (Finset.mem_filter.mp P₂.2).2] at hraw
        exact Subtype.ext hraw
      have hcard_le : (blockGe2Parts (n + 2) (b + 1)).card ≤ Fintype.card (L ⊕ R) := by
        rw [← Fintype.card_coe (blockGe2Parts (n + 2) (b + 1))]
        exact Fintype.card_le_of_injective henc_mem henc_inj
      have hL : Fintype.card L = (b + 1) * (blockGe2Parts (n + 1) (b + 1)).card := by
        dsimp only [L]
        rw [Fintype.card_sigma]
        have hconst : ∀ P' : blockGe2Parts (n + 1) (b + 1),
            Fintype.card { B' : Finset (Fin (n + 1)) // B' ∈ P'.1 } = b + 1 := fun P' => by
          rw [Fintype.card_coe]
          exact (Finset.mem_filter.mp P'.2).2.1
        rw [Finset.sum_congr rfl fun P' _ => hconst P', Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, smul_eq_mul, mul_comm]
      have hR : Fintype.card R = (n + 1) * (blockGe2Parts n b).card := by
        dsimp only [R]
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      rw [Fintype.card_sum, hL, hR] at hcard_le
      calc (blockGe2Parts (n + 2) (b + 1)).card
          ≤ (b + 1) * (blockGe2Parts (n + 1) (b + 1)).card +
              (n + 1) * (blockGe2Parts n b).card := hcard_le
        _ ≤ (b + 1) * assoc2Stirling (n + 1) (b + 1) + (n + 1) * assoc2Stirling n b :=
            Nat.add_le_add (Nat.mul_le_mul_left _ ih1) (Nat.mul_le_mul_left _ ih2)
        _ = assoc2Stirling (n + 2) (b + 1) := rfl

private theorem sum_pow_fin {k : Nat} (g : Fin k → ℚ) :
    ∀ t : Nat, (∑ i : Fin k, g i) ^ t = ∑ f : Fin t → Fin k, ∏ j : Fin t, g (f j)
  | 0 => by
      let e : (Fin 0 → Fin k) ≃ Fin 1 :=
        { toFun := fun _ => 0
          invFun := fun _ => Fin.elim0
          left_inv := fun f => funext fun i => Fin.elim0 i
          right_inv := fun i => Fin.ext (by omega) }
      rw [pow_zero, Fintype.sum_equiv e (fun f => ∏ j : Fin 0, g (f j)) (fun _ => (1 : ℚ))
        (fun _ => by simp)]
      simp
  | t + 1 => by
      have ih := sum_pow_fin g t
      rw [pow_succ, ih, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      let e : ((Fin t → Fin k) × Fin k) ≃ (Fin (t + 1) → Fin k) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (Fin.init f, f (Fin.last t))
          left_inv := fun ⟨f, a⟩ => by ext <;> simp
          right_inv := fun f => Fin.snoc_init_self f }
      have hprod : (∑ x : Fin t → Fin k, ∑ i : Fin k, (∏ j : Fin t, g (x j)) * g i) =
          ∑ p : (Fin t → Fin k) × Fin k, (∏ j : Fin t, g (p.1 j)) * g p.2 :=
        (Fintype.sum_prod_type (fun p : (Fin t → Fin k) × Fin k =>
          (∏ j : Fin t, g (p.1 j)) * g p.2)).symm
      rw [hprod]
      rw [Fintype.sum_equiv e
        (fun p => (∏ j : Fin t, g (p.1 j)) * g p.2)
        (fun f => ∏ j : Fin (t + 1), g (f j))
        (fun p => by dsimp only [e]; rw [Fin.prod_univ_castSucc]; simp)]

private theorem expect_prod_of_indep_bernoulli_aux {α : Type} [Fintype α] {k : Nat}
    (D : Dist α) (X : Fin k → α → ℚ)
    (h01 : ∀ i x, X i x = 0 ∨ X i x = 1)
    (hIndep : ∀ S : Finset (Fin k),
      expect D (fun x => ∏ i ∈ S, X i x) = ∏ i ∈ S, expect D (X i))
    (g : Fin k → ℚ → ℚ) :
    ∀ (S T : Finset (Fin k)), Disjoint S T →
      expect D (fun x => (∏ j ∈ T, X j x) * ∏ i ∈ S, g i (X i x)) =
        (∏ j ∈ T, expect D (X j)) * ∏ i ∈ S, expect D (fun x => g i (X i x)) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro T _
      simp [hIndep T]
  | insert a s ha ih =>
      intro T hdisj
      have has : Disjoint s T := Disjoint.mono_left (Finset.subset_insert a s) hdisj
      have haT : a ∉ T := (Finset.disjoint_insert_left.mp hdisj).1
      have ha_lin : ∀ x, g a (X a x) = g a 0 + (g a 1 - g a 0) * X a x := fun x => by
        rcases h01 a x with h0 | h1
        · simp [h0]
        · simp [h1]
      have hexp_a : expect D (fun x => g a (X a x)) =
          g a 0 + (g a 1 - g a 0) * expect D (X a) := by
        have : (fun x => g a (X a x)) = fun x => g a 0 + (g a 1 - g a 0) * X a x :=
          funext ha_lin
        rw [this, expect_add_rat, expect_const_rat, expect_smul_rat]
      have hdecomp : (fun x => (∏ j ∈ T, X j x) * ∏ i ∈ insert a s, g i (X i x)) =
          fun x => g a 0 * ((∏ j ∈ T, X j x) * ∏ i ∈ s, g i (X i x)) +
            (g a 1 - g a 0) * ((∏ j ∈ insert a T, X j x) * ∏ i ∈ s, g i (X i x)) := by
        funext x
        rw [Finset.prod_insert ha, Finset.prod_insert haT, ha_lin x]
        ring
      rw [hdecomp, expect_add_rat, expect_smul_rat, expect_smul_rat,
        ih T has, ih (insert a T) (Finset.disjoint_insert_right.mpr ⟨ha, has⟩),
        Finset.prod_insert haT, Finset.prod_insert ha, hexp_a]
      ring

private theorem expect_prod_of_indep_bernoulli {α : Type} [Fintype α] {k : Nat}
    (D : Dist α) (X : Fin k → α → ℚ)
    (h01 : ∀ i x, X i x = 0 ∨ X i x = 1)
    (hIndep : ∀ S : Finset (Fin k),
      expect D (fun x => ∏ i ∈ S, X i x) = ∏ i ∈ S, expect D (X i))
    (g : Fin k → ℚ → ℚ) (S : Finset (Fin k)) :
    expect D (fun x => ∏ i ∈ S, g i (X i x)) = ∏ i ∈ S, expect D (fun x => g i (X i x)) := by
  have h := expect_prod_of_indep_bernoulli_aux D X h01 hIndep g S ∅ (Finset.disjoint_empty_right S)
  simpa using h

/-- **`[SSS95]` Theorem 4(III) Moment Bound (`Theorem 4.3`):**
For independent `{0, 1}`-valued random variables `X_1, ..., X_k` with `μ = ∑_i 𝔼[X_i]` and
every positive even integer `t`, `𝔼[(∑_i X_i - μ)^t] ≤ max(t^t, (t · μ)^{t/2})`. -/
theorem theorem4_3_sss95_moment_bound {α : Type} [Fintype α] {k : Nat} (D : Dist α)
    (X : Fin k → α → ℚ) (h01 : ∀ i x, X i x = 0 ∨ X i x = 1)
    (hIndep : ∀ S : Finset (Fin k),
      expect D (fun x => ∏ i ∈ S, X i x) = ∏ i ∈ S, expect D (X i))
    {t : Nat} (ht_pos : 0 < t) (ht_even : Even t) :
    expect D (fun x => (∑ i : Fin k, X i x - ∑ i : Fin k, expect D (X i)) ^ t) ≤
      max ((t : ℚ) ^ t) (((t : ℚ) * ∑ i : Fin k, expect D (X i)) ^ (t / 2)) := by
  classical
  have ht2 : 2 ≤ t := by obtain ⟨h, rfl⟩ := ht_even; omega
  let μvec : Fin k → ℚ := fun i => expect D (X i)
  let μ : ℚ := ∑ i : Fin k, μvec i
  have hμvec_nonneg : ∀ i, 0 ≤ μvec i := fun i =>
    expect_nonneg_rat D fun x => by cases h01 i x with | inl h => simp [h] | inr h => simp [h]
  have hμvec_le1 : ∀ i, μvec i ≤ 1 := fun i =>
    calc μvec i ≤ expect D (fun _ => (1 : ℚ)) :=
          expect_le_expect_rat D fun x => by cases h01 i x with | inl h => simp [h] | inr h => simp [h]
      _ = 1 := expect_const_rat D 1
  have hμ_nonneg : 0 ≤ μ := Finset.sum_nonneg fun i _ => hμvec_nonneg i
  let Y : Fin k → α → ℚ := fun i x => X i x - μvec i
  have hcenter : ∀ x, (∑ i : Fin k, X i x - μ) ^ t =
      ∑ f : Fin t → Fin k, ∏ j : Fin t, Y (f j) x := fun x => by
    have hsub : ∑ i : Fin k, X i x - μ = ∑ i : Fin k, Y i x := by
      dsimp only [μ, Y, μvec]; rw [← Finset.sum_sub_distrib]
    rw [hsub, sum_pow_fin]
  have hexp_expand : expect D (fun x => (∑ i : Fin k, X i x - μ) ^ t) =
      ∑ f : Fin t → Fin k, expect D (fun x => ∏ j : Fin t, Y (f j) x) := by
    simp_rw [hcenter]
    unfold expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have hfiber_prod : ∀ (f : Fin t → Fin k) (x : α),
      (∏ j : Fin t, Y (f j) x) =
        ∏ i ∈ Finset.univ.image f,
          (X i x - μvec i) ^ (Finset.univ.filter fun j : Fin t => f j = i).card := by
    intro f x
    rw [← Finset.prod_fiberwise_of_maps_to
      (fun j _ => Finset.mem_image_of_mem f (Finset.mem_univ j))
      (fun j => Y (f j) x)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hcon : ∀ j ∈ Finset.univ.filter (fun j : Fin t => f j = i),
        Y (f j) x = X i x - μvec i := fun j hj => by
      have hfj : f j = i := (Finset.mem_filter.mp hj).2
      dsimp only [Y]; rw [hfj]
    rw [Finset.prod_congr rfl hcon, Finset.prod_const]
  have hterm_exp : ∀ f : Fin t → Fin k,
      expect D (fun x => ∏ j : Fin t, Y (f j) x) =
        ∏ i ∈ Finset.univ.image f,
          expect D (fun x =>
            (X i x - μvec i) ^ (Finset.univ.filter fun j : Fin t => f j = i).card) := by
    intro f
    simp_rw [hfiber_prod f]
    exact expect_prod_of_indep_bernoulli D X h01 hIndep
      (fun i v => (v - μvec i) ^ (Finset.univ.filter fun j : Fin t => f j = i).card)
      (Finset.univ.image f)
  have hsingle_var : ∀ (i : Fin k) (m : Nat), 2 ≤ m →
      |expect D (fun x => (X i x - μvec i) ^ m)| ≤ μvec i := by
    intro i m hm2
    have hpt : ∀ x, |(X i x - μvec i) ^ m| ≤ (X i x - μvec i) ^ 2 := fun x => by
      have hle1 : |X i x - μvec i| ≤ 1 := by
        rcases h01 i x with h0 | h1
        · rw [h0, zero_sub, abs_neg, abs_of_nonneg (hμvec_nonneg i)]; exact hμvec_le1 i
        · rw [h1, abs_of_nonneg (sub_nonneg.mpr (hμvec_le1 i))]; linarith [hμvec_nonneg i]
      rw [abs_pow, ← sq_abs]
      exact pow_le_pow_of_le_one (abs_nonneg _) hle1 hm2
    have hvar : expect D (fun x => (X i x - μvec i) ^ 2) = μvec i * (1 - μvec i) := by
      have hid : (fun x => (X i x - μvec i) ^ 2) =
          fun x => X i x + ((-(2 * μvec i)) * X i x + μvec i ^ 2) := by
        funext x
        have hx2 : X i x ^ 2 = X i x := by
          rcases h01 i x with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
        calc (X i x - μvec i) ^ 2 = X i x ^ 2 - 2 * μvec i * X i x + μvec i ^ 2 := by ring
          _ = X i x + ((-(2 * μvec i)) * X i x + μvec i ^ 2) := by rw [hx2]; ring
      rw [hid, expect_add_rat, expect_add_rat, expect_smul_rat, expect_const_rat]
      change μvec i + ((-(2 * μvec i)) * μvec i + μvec i ^ 2) = μvec i * (1 - μvec i)
      ring
    have hmu1 : μvec i * (1 - μvec i) ≤ μvec i := by nlinarith [hμvec_nonneg i, hμvec_le1 i]
    refine le_trans (abs_expect_le_rat D _) ?_
    exact le_trans (expect_le_expect_rat D hpt) (hvar ▸ hmu1)
  let Surv : Finset (Fin t → Fin k) := Finset.univ.filter fun f =>
    ∀ i ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun j : Fin t => f j = i).card
  have hvanish : ∀ f : Fin t → Fin k, f ∉ Surv →
      expect D (fun x => ∏ j : Fin t, Y (f j) x) = 0 := by
    intro f hf
    rw [hterm_exp f]
    simp only [Surv, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hf
    obtain ⟨i, hi_img, hi_lt⟩ := hf
    obtain ⟨j₀, _, hfj₀⟩ := Finset.mem_image.mp hi_img
    have hge1 : 1 ≤ (Finset.univ.filter fun j : Fin t => f j = i).card :=
      Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj₀⟩⟩
    have hcard1 : (Finset.univ.filter fun j : Fin t => f j = i).card = 1 := by omega
    refine Finset.prod_eq_zero hi_img ?_
    rw [hcard1]
    simp_rw [pow_one]
    rw [expect_sub_rat D (X i) (fun _ => μvec i), expect_const_rat]
    exact sub_self (expect D (X i))
  have hsum_surv : expect D (fun x => (∑ i : Fin k, X i x - μ) ^ t) ≤
      ∑ f ∈ Surv, ∏ i ∈ Finset.univ.image f, μvec i := by
    rw [hexp_expand, ← Finset.sum_subset (Finset.subset_univ Surv) (fun f _ hf => hvanish f hf)]
    refine Finset.sum_le_sum fun f hf => ?_
    rw [hterm_exp f]
    have hmult : ∀ i ∈ Finset.univ.image f,
        2 ≤ (Finset.univ.filter fun j : Fin t => f j = i).card :=
      (Finset.mem_filter.mp hf).2
    calc ∏ i ∈ Finset.univ.image f,
          expect D (fun x =>
            (X i x - μvec i) ^ (Finset.univ.filter fun j : Fin t => f j = i).card)
        ≤ |∏ i ∈ Finset.univ.image f,
            expect D (fun x =>
              (X i x - μvec i) ^ (Finset.univ.filter fun j : Fin t => f j = i).card)| :=
          le_abs_self _
      _ = ∏ i ∈ Finset.univ.image f,
            |expect D (fun x =>
              (X i x - μvec i) ^ (Finset.univ.filter fun j : Fin t => f j = i).card)| :=
          Finset.abs_prod _ _
      _ ≤ ∏ i ∈ Finset.univ.image f, μvec i :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
            (fun i hi => hsingle_var i _ (hmult i hi))
  let fiberPart (f : Fin t → Fin k) : Finset (Finset (Fin t)) :=
    (Finset.univ.image f).image fun i => Finset.univ.filter fun j : Fin t => f j = i
  have hfiber_mem : ∀ f ∈ Surv,
      (⟨(fiberPart f).card, fiberPart f⟩ : Σ _ : Nat, Finset (Finset (Fin t))) ∈
        Finset.sigma (Finset.Icc 1 (t / 2)) (fun b => blockGe2Parts t b) := by
    intro f hf
    have hmult := (Finset.mem_filter.mp hf).2
    let im := Finset.univ.image f
    have him_ne : im.Nonempty := ⟨f ⟨0, ht_pos⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
    have hfib_inj : Set.InjOn (fun i => Finset.univ.filter fun j : Fin t => f j = i) im := by
      intro i₁ hi₁ i₂ hi₂ heq
      obtain ⟨j₁, _, hfj₁⟩ := Finset.mem_image.mp hi₁
      have hj₁_mem : j₁ ∈ Finset.univ.filter fun j : Fin t => f j = i₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj₁⟩
      dsimp only at heq
      rw [heq] at hj₁_mem
      exact hfj₁.symm.trans (Finset.mem_filter.mp hj₁_mem).2
    have hpart : IsBlockGe2Partition t (fiberPart f).card (fiberPart f) := by
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro B hB
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
        exact hmult i hi
      · intro B₁ hB₁ B₂ hB₂ hne
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hB₁
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hB₂
        have hi_ne : i₁ ≠ i₂ := fun h => hne (by rw [h])
        dsimp only [Function.onFun, id_def]
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact hi_ne ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2)
      · ext j
        simp only [fiberPart, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, id_def, iff_true]
        exact ⟨Finset.univ.filter fun j' => f j' = f j,
          ⟨f j, ⟨j, rfl⟩, rfl⟩, by simp⟩
    have hsum_card : ∑ B ∈ fiberPart f, B.card = t := by
      calc ∑ B ∈ fiberPart f, B.card
          = (Finset.biUnion (fiberPart f) id).card :=
            (Finset.card_biUnion fun B₁ hB₁ B₂ hB₂ hne => hpart.2.2.1 hB₁ hB₂ hne).symm
        _ = (Finset.univ : Finset (Fin t)).card := by rw [hpart.2.2.2]
        _ = t := Fintype.card_fin t
    have h2b_le : 2 * (fiberPart f).card ≤ t := by
      calc 2 * (fiberPart f).card
          = ∑ _B ∈ fiberPart f, 2 := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ B ∈ fiberPart f, B.card := Finset.sum_le_sum fun B hB => hpart.2.1 B hB
        _ = t := hsum_card
    have hb1 : 1 ≤ (fiberPart f).card := by
      dsimp only [fiberPart]
      rw [Finset.card_image_of_injOn hfib_inj]
      exact Finset.card_pos.mpr him_ne
    have hble : (fiberPart f).card ≤ t / 2 := by omega
    rw [Finset.mem_sigma, Finset.mem_Icc]
    refine ⟨⟨hb1, hble⟩, ?_⟩
    rw [blockGe2Parts, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hpart⟩
  have hgroup : ∑ f ∈ Surv, ∏ i ∈ Finset.univ.image f, μvec i =
      ∑ p ∈ Finset.sigma (Finset.Icc 1 (t / 2)) (fun b => blockGe2Parts t b),
        ∑ f ∈ Surv with (⟨(fiberPart f).card, fiberPart f⟩ :
            Σ _ : Nat, Finset (Finset (Fin t))) = p,
          ∏ i ∈ Finset.univ.image f, μvec i := by
    refine (Finset.sum_fiberwise_of_maps_to
      (fun f hf => hfiber_mem f hf)
      (fun f => ∏ i ∈ Finset.univ.image f, μvec i)).symm
  have hper_part : ∀ p ∈ Finset.sigma (Finset.Icc 1 (t / 2)) (fun b => blockGe2Parts t b),
      (∑ f ∈ Surv with (⟨(fiberPart f).card, fiberPart f⟩ :
          Σ _ : Nat, Finset (Finset (Fin t))) = p,
        ∏ i ∈ Finset.univ.image f, μvec i) ≤ μ ^ p.1 := by
    intro ⟨b, P⟩ hp
    have hP : IsBlockGe2Partition t b P := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    have hB_pos : ∀ B ∈ P, B.Nonempty := fun B hB => by
      have hc2 := hP.2.1 B hB
      exact Finset.card_pos.mp (by omega)
    let Sub := Surv.filter fun f =>
      (⟨(fiberPart f).card, fiberPart f⟩ : Σ _ : Nat, Finset (Finset (Fin t))) = ⟨b, P⟩
    let valOf (f : Fin t → Fin k) (B : P) : Fin k :=
      f (Classical.choose (hB_pos B.1 B.2))
    have hval_const : ∀ f ∈ Sub, ∀ (B : P) (j : Fin t), j ∈ B.1 → f j = valOf f B := by
      intro f hf B j hj
      have hfp : fiberPart f = P := by
        have := congrArg Sigma.snd (Finset.mem_filter.mp hf).2
        simpa using this
      have hBP : B.1 ∈ fiberPart f := hfp ▸ B.2
      obtain ⟨i, _, hiB⟩ := Finset.mem_image.mp hBP
      have hj₀_mem := Classical.choose_spec (hB_pos B.1 B.2)
      have hj_f : f j = i :=
        (Finset.mem_filter.mp (Eq.mp (congrArg (j ∈ ·) hiB.symm) hj)).2
      have hj₀_f : f (Classical.choose (hB_pos B.1 B.2)) = i :=
        (Finset.mem_filter.mp (Eq.mp (congrArg (_ ∈ ·) hiB.symm) hj₀_mem)).2
      exact hj_f.trans hj₀_f.symm
    have hinj_sub : Set.InjOn valOf Sub := by
      intro f₁ hf₁ f₂ hf₂ heq
      funext j
      have hj_uni : j ∈ P.biUnion id := by rw [hP.2.2.2]; exact Finset.mem_univ _
      obtain ⟨B, hBP, hjB⟩ := Finset.mem_biUnion.mp hj_uni
      rw [hval_const f₁ hf₁ ⟨B, hBP⟩ j hjB, hval_const f₂ hf₂ ⟨B, hBP⟩ j hjB]
      exact congrFun heq ⟨B, hBP⟩
    have hprod_eq : ∀ f ∈ Sub,
        (∏ i ∈ Finset.univ.image f, μvec i) = ∏ B : P, μvec (valOf f B) := by
      intro f hf
      have hfp : fiberPart f = P := by
        have := congrArg Sigma.snd (Finset.mem_filter.mp hf).2
        simpa using this
      have hval_inj : Function.Injective (valOf f) := fun ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ heq => by
        have hj₁ := Classical.choose_spec (hB_pos B₁ hB₁)
        have hj₂ := Classical.choose_spec (hB_pos B₂ hB₂)
        have hB₁_fp : B₁ ∈ fiberPart f := hfp ▸ hB₁
        have hB₂_fp : B₂ ∈ fiberPart f := hfp ▸ hB₂
        obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp hB₁_fp
        obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hB₂_fp
        have hf₁ := (Finset.mem_filter.mp (Eq.mp (congrArg (_ ∈ ·) hi₁.symm) hj₁)).2
        have hf₂ := (Finset.mem_filter.mp (Eq.mp (congrArg (_ ∈ ·) hi₂.symm) hj₂)).2
        have hi_eq : i₁ = i₂ := hf₁.symm.trans (heq.trans hf₂)
        exact Subtype.ext (hi₁.symm.trans (by rw [hi_eq]; exact hi₂))
      refine (Finset.prod_bij (fun (B : P) _ => valOf f B) ?_ ?_ ?_ ?_).symm
      · intro B _
        exact Finset.mem_image_of_mem f (Finset.mem_univ _)
      · intro B₁ _ B₂ _ heq; exact hval_inj heq
      · intro i hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        have hj_uni : j ∈ P.biUnion id := by rw [hP.2.2.2]; exact Finset.mem_univ _
        obtain ⟨B, hBP, hjB⟩ := Finset.mem_biUnion.mp hj_uni
        exact ⟨⟨B, hBP⟩, Finset.mem_univ _, (hval_const f hf ⟨B, hBP⟩ j hjB).symm⟩
      · intro _ _; rfl
    calc ∑ f ∈ Sub, ∏ i ∈ Finset.univ.image f, μvec i
        = ∑ f ∈ Sub, ∏ B : P, μvec (valOf f B) := Finset.sum_congr rfl hprod_eq
      _ = ∑ φ ∈ Sub.image valOf, ∏ B : P, μvec (φ B) := by
          rw [Finset.sum_image (fun f₁ hf₁ f₂ hf₂ heq => hinj_sub hf₁ hf₂ heq)]
      _ ≤ ∑ φ : P → Fin k, ∏ B : P, μvec (φ B) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => hμvec_nonneg _)
      _ = ∏ _B : P, ∑ i : Fin k, μvec i := (Fintype.prod_sum (fun (_ : P) (i : Fin k) => μvec i)).symm
      _ = μ ^ b := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hP.1]; rfl
  have hcomb : ∑ f ∈ Surv, ∏ i ∈ Finset.univ.image f, μvec i ≤
      ∑ b ∈ Finset.Icc 1 (t / 2), (assoc2Stirling t b : ℚ) * μ ^ b := by
    rw [hgroup, Finset.sum_sigma]
    refine Finset.sum_le_sum fun b hb => ?_
    have hP_le : ∑ P ∈ blockGe2Parts t b,
        (∑ f ∈ Surv with (⟨(fiberPart f).card, fiberPart f⟩ :
            Σ _ : Nat, Finset (Finset (Fin t))) = ⟨b, P⟩,
          ∏ i ∈ Finset.univ.image f, μvec i) ≤
        ∑ _P ∈ blockGe2Parts t b, μ ^ b :=
      Finset.sum_le_sum fun P hP => hper_part ⟨b, P⟩ (Finset.mem_sigma.mpr ⟨hb, hP⟩)
    refine le_trans hP_le ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_blockGe2Parts_le t b)
      (pow_nonneg hμ_nonneg b)
  refine le_trans hsum_surv (le_trans hcomb ?_)
  let M := max ((t : ℚ) ^ t) (((t : ℚ) * μ) ^ (t / 2))
  have hM_nonneg : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hterm_M : ∀ b ∈ Finset.Icc 1 (t / 2), μ ^ b ≤ M * ((1 : ℚ) / (t : ℚ) ^ (t - b)) := fun b hb => by
    have hb_le : b ≤ t / 2 := (Finset.mem_Icc.mp hb).2
    have hpow_pos : (0 : ℚ) < (t : ℚ) ^ (t - b) := by
      have : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht_pos
      positivity
    rw [mul_one_div, le_div_iff₀ hpow_pos]
    by_cases htμ : (t : ℚ) ≤ μ
    · have hhalf_exp : t = t / 2 + t / 2 := by obtain ⟨h, rfl⟩ := ht_even; omega
      have hpow1 : (t : ℚ) ^ (t / 2 - b) ≤ μ ^ (t / 2 - b) :=
        pow_le_pow_left₀ (by exact_mod_cast le_of_lt ht_pos) htμ _
      have hpow2 : μ ^ b * (t : ℚ) ^ (t - b) ≤ ((t : ℚ) * μ) ^ (t / 2) := by
        calc μ ^ b * (t : ℚ) ^ (t - b)
            = (t : ℚ) ^ (t / 2) * (μ ^ b * (t : ℚ) ^ (t / 2 - b)) := by
              rw [show t - b = t / 2 + (t / 2 - b) by omega, pow_add]; ring
          _ ≤ (t : ℚ) ^ (t / 2) * (μ ^ b * μ ^ (t / 2 - b)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow1 (pow_nonneg hμ_nonneg _)) (by positivity)
          _ = ((t : ℚ) * μ) ^ (t / 2) := by
              rw [← pow_add, show b + (t / 2 - b) = t / 2 by omega, mul_pow]
      exact le_trans hpow2 (le_max_right _ _)
    · have hpow1 : μ ^ b ≤ (t : ℚ) ^ b := pow_le_pow_left₀ hμ_nonneg (le_of_not_ge htμ) b
      have hpow2 : μ ^ b * (t : ℚ) ^ (t - b) ≤ (t : ℚ) ^ t := by
        calc μ ^ b * (t : ℚ) ^ (t - b)
            ≤ (t : ℚ) ^ b * (t : ℚ) ^ (t - b) := mul_le_mul_of_nonneg_right hpow1 (by positivity)
          _ = (t : ℚ) ^ t := by rw [← pow_add, Nat.add_sub_of_le (le_trans hb_le (Nat.div_le_self _ _))]
      exact le_trans hpow2 (le_max_left _ _)
  calc ∑ b ∈ Finset.Icc 1 (t / 2), (assoc2Stirling t b : ℚ) * μ ^ b
      ≤ ∑ b ∈ Finset.Icc 1 (t / 2), (assoc2Stirling t b : ℚ) * (M * ((1 : ℚ) / (t : ℚ) ^ (t - b))) :=
        Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hterm_M b hb) (Nat.cast_nonneg _)
    _ = M * ∑ b ∈ Finset.Icc 1 (t / 2), (assoc2Stirling t b : ℚ) / (t : ℚ) ^ (t - b) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left (sum_assoc2Stirling_weighted_le_one ht2 ht_even) hM_nonneg
    _ = M := mul_one M

/-- **`[SSS95]` Near-`t`-Wise Independent Tail Bound (`Corollary 4.4`):**
For `{0, 1}`-valued `X_1, ..., X_k` and `μ_i ∈ [0, 1]` with `μ = ∑_i μ_i`, positive even `t`,
and near-`t`-wise independence error `γ` on all subsets of size `≤ t`,
`Pr[|∑_i X_i - μ| ≥ Δ] ≤ (t / Δ)^t + (t · μ)^{t/2} / Δ^t + γ · (2k / Δ)^t`. -/
theorem corollary4_4_near_t_wise_tail {α : Type} [Fintype α] {k : Nat} (D : Dist α)
    (X : Fin k → α → ℚ) (h01 : ∀ i x, X i x = 0 ∨ X i x = 1)
    (μvec : Fin k → ℚ) (hμ0 : ∀ i, 0 ≤ μvec i) (hμ1 : ∀ i, μvec i ≤ 1)
    {t : Nat} (ht_pos : 0 < t) (ht_even : Even t) {γ : ℚ} (_hγ : 0 ≤ γ)
    (hnear : ∀ S : Finset (Fin k), S.card ≤ t →
      |expect D (fun x => ∏ i ∈ S, X i x) - ∏ i ∈ S, μvec i| ≤ γ)
    {Δ : ℚ} (hΔ : 0 < Δ) :
    probEvent D (fun x => decide (Δ ≤ |∑ i : Fin k, X i x - ∑ i : Fin k, μvec i|)) ≤
      (t : ℚ) ^ t / Δ ^ t +
        ((t : ℚ) * ∑ i : Fin k, μvec i) ^ (t / 2) / Δ ^ t +
        γ * (2 * (k : ℚ)) ^ t / Δ ^ t := by
  classical
  let μ : ℚ := ∑ i : Fin k, μvec i
  have hμ_nonneg : 0 ≤ μ := Finset.sum_nonneg fun i _ => hμ0 i
  have hμ_le_k : μ ≤ (k : ℚ) := by
    calc μ ≤ ∑ _i : Fin k, (1 : ℚ) := Finset.sum_le_sum fun i _ => hμ1 i
      _ = (k : ℚ) := by simp
  let D' : Dist (Fin k → Bool) := prodSeqDist Bool k (fun i => bernDist (μvec i) (hμ0 i) (hμ1 i))
  let X' : Fin k → (Fin k → Bool) → ℚ := fun i y => if y i then 1 else 0
  have hX'01 : ∀ i y, X' i y = 0 ∨ X' i y = 1 := fun i y => by
    dsimp only [X']; cases y i <;> simp
  have hX'mean : ∀ i, expect D' (X' i) = μvec i := fun i => by
    have heq : (fun y : Fin k → Bool => X' i y) =
        fun y => ∏ j : Fin k, if j = i then (if y j then 1 else 0) else 1 := by
      funext y; simp [X']
    change expect D' (fun y => X' i y) = μvec i
    rw [heq]
    dsimp only [D']
    refine (expect_prodSeqDist_prod k _
      (fun (j : Fin k) (b : Bool) => if j = i then (if b then 1 else 0) else 1)).trans ?_
    have hsingle : ∀ j : Fin k,
        expect (bernDist (μvec j) (hμ0 j) (hμ1 j))
          (fun b => if j = i then (if b then 1 else 0) else 1) =
          if j = i then μvec i else 1 := fun j => by
      by_cases hj : j = i
      · subst hj; simp [expect_bernDist_ind]
      · simp [hj, expect_const_rat]
    simp_rw [hsingle]; simp [Finset.prod_ite_eq']
  have hX'indep : ∀ S : Finset (Fin k),
      expect D' (fun y => ∏ i ∈ S, X' i y) = ∏ i ∈ S, expect D' (X' i) := by
    intro S
    have heq : (fun y : Fin k → Bool => ∏ i ∈ S, X' i y) =
        fun y => ∏ j : Fin k, if j ∈ S then (if y j then 1 else 0) else 1 := by
      funext y
      simp [X', Finset.prod_ite_mem]
    rw [heq]
    dsimp only [D']
    refine (expect_prodSeqDist_prod k _
      (fun (j : Fin k) (b : Bool) => if j ∈ S then (if b then 1 else 0) else 1)).trans ?_
    have hterm : ∀ j : Fin k,
        expect (bernDist (μvec j) (hμ0 j) (hμ1 j))
          (fun b => if j ∈ S then (if b then 1 else 0) else 1) =
          if j ∈ S then expect D' (X' j) else 1 := fun j => by
      by_cases hj : j ∈ S
      · simp [hj, expect_bernDist_ind, hX'mean j]
      · simp [hj, expect_const_rat]
    simp_rw [hterm, Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  have hmom' := theorem4_3_sss95_moment_bound D' X' hX'01 hX'indep ht_pos ht_even
  have hsum_mean' : ∑ i : Fin k, expect D' (X' i) = μ := by
    simp_rw [hX'mean]; rfl
  rw [hsum_mean'] at hmom'
  have hbin : ∀ (S : ℚ), (S - μ) ^ t =
      ∑ i ∈ Finset.range (t + 1), (Nat.choose t i : ℚ) * S ^ i * (-μ) ^ (t - i) := by
    intro S
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcollapse : ∀ (α' : Type) (Z : Fin k → α' → ℚ), (∀ i z, Z i z = 0 ∨ Z i z = 1) →
      ∀ (r : Nat) (j : Fin r → Fin k) (z : α'),
        (∏ u : Fin r, Z (j u) z) = ∏ s ∈ Finset.univ.image j, Z s z := by
    intro α' Z hZ01 r j z
    rw [← Finset.prod_fiberwise_of_maps_to
      (fun u _ => Finset.mem_image_of_mem j (Finset.mem_univ u))
      (fun u => Z (j u) z)]
    refine Finset.prod_congr rfl fun s hs => ?_
    have hcon : ∀ u ∈ Finset.univ.filter (fun u : Fin r => j u = s), Z (j u) z = Z s z :=
      fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.prod_congr rfl hcon, Finset.prod_const]
    obtain ⟨u₀, _, hju₀⟩ := Finset.mem_image.mp hs
    have hpos : 0 < (Finset.univ.filter fun u : Fin r => j u = s).card :=
      Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hju₀⟩⟩
    rcases hZ01 s z with h0 | h1
    · rw [h0, zero_pow (Nat.ne_of_gt hpos)]
    · rw [h1, one_pow]
  have hexp_bin : ∀ (α' : Type) [Fintype α'] (E : Dist α') (Z : Fin k → α' → ℚ),
      (∀ i z, Z i z = 0 ∨ Z i z = 1) →
      expect E (fun z => (∑ i : Fin k, Z i z - μ) ^ t) =
        ∑ r ∈ Finset.range (t + 1), (Nat.choose t r : ℚ) * (-μ) ^ (t - r) *
          ∑ j : Fin r → Fin k, expect E (fun z => ∏ s ∈ Finset.univ.image j, Z s z) := by
    intro α' _ E Z hZ01
    have hpt : ∀ z : α', (∑ i : Fin k, Z i z - μ) ^ t =
        ∑ r ∈ Finset.range (t + 1), (Nat.choose t r : ℚ) * (-μ) ^ (t - r) *
          ∑ j : Fin r → Fin k, ∏ s ∈ Finset.univ.image j, Z s z := fun z => by
      rw [hbin]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sum_pow_fin]
      simp_rw [hcollapse α' Z hZ01 r]
      ring
    simp_rw [hpt]
    unfold expect
    have hmul_r : (∑ z : α', E.p z * ∑ r ∈ Finset.range (t + 1),
          (Nat.choose t r : ℚ) * (-μ) ^ (t - r) *
            ∑ j : Fin r → Fin k, ∏ s ∈ Finset.univ.image j, Z s z) =
        ∑ r ∈ Finset.range (t + 1), ∑ z : α', E.p z *
          ((Nat.choose t r : ℚ) * (-μ) ^ (t - r) *
            ∑ j : Fin r → Fin k, ∏ s ∈ Finset.univ.image j, Z s z) := by
      calc ∑ z : α', E.p z * ∑ r ∈ Finset.range (t + 1),
            (Nat.choose t r : ℚ) * (-μ) ^ (t - r) *
              ∑ j : Fin r → Fin k, ∏ s ∈ Finset.univ.image j, Z s z
          = ∑ z : α', ∑ r ∈ Finset.range (t + 1), E.p z *
              ((Nat.choose t r : ℚ) * (-μ) ^ (t - r) *
                ∑ j : Fin r → Fin k, ∏ s ∈ Finset.univ.image j, Z s z) :=
            Finset.sum_congr rfl fun z _ => Finset.mul_sum _ _ _
        _ = _ := Finset.sum_comm
    rw [hmul_r]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpull : (∑ z : α', E.p z * ((Nat.choose t r : ℚ) * (-μ) ^ (t - r) *
          ∑ j : Fin r → Fin k, ∏ s ∈ Finset.univ.image j, Z s z)) =
        ∑ z : α', ∑ j : Fin r → Fin k,
          (Nat.choose t r : ℚ) * (-μ) ^ (t - r) *
            (E.p z * ∏ s ∈ Finset.univ.image j, Z s z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hdiff_mom : |expect D (fun x => (∑ i : Fin k, X i x - μ) ^ t) -
      expect D' (fun y => (∑ i : Fin k, X' i y - μ) ^ t)| ≤ γ * (μ + (k : ℚ)) ^ t := by
    rw [hexp_bin α D X h01, hexp_bin (Fin k → Bool) D' X' hX'01, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ Finset.range (t + 1),
          ((Nat.choose t r : ℚ) * (-μ) ^ (t - r) *
            ∑ j : Fin r → Fin k, expect D (fun x => ∏ s ∈ Finset.univ.image j, X s x) -
           (Nat.choose t r : ℚ) * (-μ) ^ (t - r) *
            ∑ j : Fin r → Fin k, expect D' (fun y => ∏ s ∈ Finset.univ.image j, X' s y))|
        ≤ ∑ r ∈ Finset.range (t + 1),
          |(Nat.choose t r : ℚ) * (-μ) ^ (t - r) *
            ∑ j : Fin r → Fin k,
              (expect D (fun x => ∏ s ∈ Finset.univ.image j, X s x) -
               expect D' (fun y => ∏ s ∈ Finset.univ.image j, X' s y))| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r _ => ?_)
          rw [← mul_sub, ← Finset.sum_sub_distrib]
      _ ≤ ∑ r ∈ Finset.range (t + 1),
          (Nat.choose t r : ℚ) * μ ^ (t - r) * ((k : ℚ) ^ r * γ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrt : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg,
            abs_of_nonneg hμ_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsum_j : |∑ j : Fin r → Fin k,
              (expect D (fun x => ∏ s ∈ Finset.univ.image j, X s x) -
               expect D' (fun y => ∏ s ∈ Finset.univ.image j, X' s y))| ≤
              ∑ j : Fin r → Fin k, γ := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
            have him_le : (Finset.univ.image j).card ≤ t :=
              le_trans Finset.card_image_le (by simp [hrt])
            have hD' : expect D' (fun y => ∏ s ∈ Finset.univ.image j, X' s y) =
                ∏ s ∈ Finset.univ.image j, μvec s := by
              rw [hX'indep]; refine Finset.prod_congr rfl fun s _ => hX'mean s
            rw [hD']
            exact hnear (Finset.univ.image j) him_le
          simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul] using hsum_j
      _ = γ * ∑ r ∈ Finset.range (t + 1), (Nat.choose t r : ℚ) * (k : ℚ) ^ r * μ ^ (t - r) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = γ * (μ + (k : ℚ)) ^ t := by
          rw [add_comm μ, add_pow]; congr 1; refine Finset.sum_congr rfl fun r _ => by ring
  have hmom : expect D (fun x => (∑ i : Fin k, X i x - μ) ^ t) ≤
      ((t : ℚ) ^ t + ((t : ℚ) * μ) ^ (t / 2)) + γ * (2 * (k : ℚ)) ^ t := by
    have h1 : expect D (fun x => (∑ i : Fin k, X i x - μ) ^ t) ≤
        expect D' (fun y => (∑ i : Fin k, X' i y - μ) ^ t) + γ * (μ + (k : ℚ)) ^ t := by
      linarith [(abs_sub_le_iff.mp hdiff_mom).1]
    have h2 : expect D' (fun y => (∑ i : Fin k, X' i y - μ) ^ t) ≤ (t : ℚ) ^ t + ((t : ℚ) * μ) ^ (t / 2) :=
      le_trans hmom' (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
    have h3 : (μ + (k : ℚ)) ^ t ≤ (2 * (k : ℚ)) ^ t := pow_le_pow_left₀ (by positivity) (by linarith) t
    linarith [mul_le_mul_of_nonneg_left h3 _hγ]
  have hΔt : 0 < Δ ^ t := pow_pos hΔ t
  have hmono : probEvent D (fun x => decide (Δ ≤ |∑ i : Fin k, X i x - μ|)) ≤
      probEvent D (fun x => decide (Δ ^ t ≤ (∑ i : Fin k, X i x - μ) ^ t)) := by
    refine probEvent_mono D fun x hx => ?_
    rw [decide_eq_true_eq] at hx ⊢
    obtain ⟨h, rfl⟩ := ht_even
    have hsq_even : |∑ i : Fin k, X i x - μ| ^ (h + h) = (∑ i : Fin k, X i x - μ) ^ (h + h) := by
      rw [show h + h = 2 * h by omega, pow_mul, pow_mul, sq_abs]
    exact hsq_even ▸ pow_le_pow_left₀ (le_of_lt hΔ) hx (h + h)
  have hnn : ∀ x, 0 ≤ (∑ i : Fin k, X i x - μ) ^ t := fun x => by
    obtain ⟨h, rfl⟩ := ht_even; rw [show h + h = 2 * h by omega, pow_mul]; exact pow_nonneg (sq_nonneg _) h
  have hmk := le_trans hmono ((le_div_iff₀' hΔt).mpr (markov_probEvent D _ hnn (c := Δ ^ t)))
  have hdiv : expect D (fun x => (∑ i : Fin k, X i x - μ) ^ t) / Δ ^ t ≤
      (t : ℚ) ^ t / Δ ^ t + ((t : ℚ) * μ) ^ (t / 2) / Δ ^ t + γ * (2 * (k : ℚ)) ^ t / Δ ^ t := by
    rw [div_le_iff₀ hΔt]
    have hexp_d : ((t : ℚ) ^ t / Δ ^ t + ((t : ℚ) * μ) ^ (t / 2) / Δ ^ t +
        γ * (2 * (k : ℚ)) ^ t / Δ ^ t) * Δ ^ t = (t : ℚ) ^ t + ((t : ℚ) * μ) ^ (t / 2) +
        γ * (2 * (k : ℚ)) ^ t := by field_simp [ne_of_gt hΔt]
    rw [hexp_d]; exact hmom
  exact le_trans hmk hdiv

end SSS95MomentAndTail

/-! ## Section 6: Balanced Partition Generator & Generator Family (`Lemma 4.5`, `Lemma 4.1`) -/

section BalancedPartitionAndFamily

-- Complement event probability `Pr[!E] = 1 - Pr[E]` over `Dist α`.
private theorem probEvent_not_eq {α : Type} [Fintype α] (D : Dist α) (E : α → Bool) :
    probEvent D (fun x => !E x) = 1 - probEvent D E := by
  unfold probEvent; rw [← D.sum_one, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => by cases h : E x <;> simp [h]

-- Event holding everywhere has probability `1`.
private theorem probEvent_true_eq {α : Type} [Fintype α] (D : Dist α) (E : α → Bool)
    (h : ∀ x, E x = true) : probEvent D E = 1 := by
  unfold probEvent; simp [h, D.sum_one]

-- Lower bound `1 / 2^|A| ≤ E_U[f]` for any `{0, 1}`-valued nonzero `A`-junta `f`.
private theorem expect_unif_pos_junta_ge {n : Nat} {A : Finset (Fin n)} {f : (Fin n → Bool) → ℚ}
    (hf_dep : DependsOnlyOn A f) (hf01 : ∀ x, f x = 0 ∨ f x = 1)
    (hpos : 0 < expect (unifDist (Fin n → Bool)) f) :
    (1 : ℚ) / (2 : ℚ) ^ A.card ≤ expect (unifDist (Fin n → Bool)) f := by
  have hex : ∃ x₀ : Fin n → Bool, f x₀ = 1 := by
    by_contra hnone; push Not at hnone
    have hzero : ∀ x, f x = 0 := fun x => (hf01 x).resolve_right (hnone x)
    have he0 : expect (unifDist (Fin n → Bool)) f = 0 := by
      unfold expect; exact Finset.sum_eq_zero fun x _ => by rw [hzero x, mul_zero]
    exact lt_irrefl (0 : ℚ) (he0 ▸ hpos)
  obtain ⟨x₀, hx₀⟩ := hex
  let S_eq : Finset (Fin n → Bool) := Finset.univ.filter fun y => ∀ i ∈ A, y i = x₀ i
  have hf_one : ∀ y ∈ S_eq, f y = 1 := fun y hy => by
    rw [hf_dep y x₀ (Finset.mem_filter.mp hy).2, hx₀]
  let inj : ((Finset.univ \ A : Finset (Fin n)) → Bool) → (Fin n → Bool) := fun w i =>
    if h : i ∈ A then x₀ i else w ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
  have hinj : Function.Injective inj := fun w₁ w₂ heq => by
    funext ⟨i, hi⟩
    have hnot : i ∉ A := (Finset.mem_sdiff.mp hi).2
    simpa [inj, hnot] using congrFun heq i
  have hmem : ∀ w, inj w ∈ S_eq := fun w =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [inj, hi]⟩
  have hcard_ge : 2 ^ (n - A.card) ≤ S_eq.card := by
    have hle := Fintype.card_le_of_injective (fun w => (⟨inj w, hmem w⟩ : S_eq))
      (fun w₁ w₂ h => hinj (congrArg Subtype.val h))
    rw [Fintype.card_coe, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hle
    simpa using hle
  have hsum_le : ∑ y ∈ S_eq, (unifDist (Fin n → Bool)).p y * f y ≤
      expect (unifDist (Fin n → Bool)) f :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
      mul_nonneg ((unifDist _).nonneg y) (by cases hf01 y with | inl h => simp [h] | inr h => simp [h])
  have hsum_eq : ∑ y ∈ S_eq, (unifDist (Fin n → Bool)).p y * f y =
      (S_eq.card : ℚ) / (2 : ℚ) ^ n := by
    calc ∑ y ∈ S_eq, (unifDist (Fin n → Bool)).p y * f y
        = ∑ _y ∈ S_eq, (1 : ℚ) / (2 : ℚ) ^ n := Finset.sum_congr rfl fun y hy => by
          rw [hf_one y hy, mul_one, unifDist_apply, Fintype.card_pi]; simp [one_div]
      _ = (S_eq.card : ℚ) / (2 : ℚ) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hAn : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hpow : (2 : ℚ) ^ n = (2 : ℚ) ^ (n - A.card) * (2 : ℚ) ^ A.card := by
    rw [← pow_add, Nat.sub_add_cancel hAn]
  have hdiv_eq : (2 : ℚ) ^ (n - A.card) / (2 : ℚ) ^ n = (1 : ℚ) / (2 : ℚ) ^ A.card := by
    rw [hpow]; field_simp [(by positivity : (2 : ℚ) ^ (n - A.card) ≠ 0), (by positivity : (2 : ℚ) ^ A.card ≠ 0)]
  calc (1 : ℚ) / (2 : ℚ) ^ A.card = (2 : ℚ) ^ (n - A.card) / (2 : ℚ) ^ n := hdiv_eq.symm
    _ ≤ (S_eq.card : ℚ) / (2 : ℚ) ^ n := div_le_div_of_nonneg_right (by exact_mod_cast hcard_ge) (by positivity)
    _ = ∑ y ∈ S_eq, (unifDist (Fin n → Bool)).p y * f y := hsum_eq.symm
    _ ≤ expect (unifDist (Fin n → Bool)) f := hsum_le

/-- Explicit bijection `(Fin b → Bool) ≃ Fin (2 ^ b)` indexing `r = 2 ^ b` buckets by `b` bits. -/
def bitsToFinPow2 : (b : Nat) → (Fin b → Bool) ≃ Fin (2 ^ b)
  | 0 =>
      { toFun := fun _ => 0, invFun := fun _ => Fin.elim0
        left_inv := fun f => funext fun i => Fin.elim0 i, right_inv := fun j => Fin.ext (by omega) }
  | b + 1 =>
      let eHead : (Fin (b + 1) → Bool) ≃ Bool × (Fin b → Bool) :=
        { toFun := fun f => (f 0, fun i => f i.succ), invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl, right_inv := fun ⟨_, _⟩ => rfl }
      let ePair : Bool × Fin (2 ^ b) ≃ Fin (2 ^ (b + 1)) :=
        { toFun := fun ⟨c, y⟩ => ⟨y.1 + if c then 2 ^ b else 0, by rw [pow_succ']; cases c <;> simp <;> omega⟩
          invFun := fun z => (decide (2 ^ b ≤ z.1), ⟨z.1 % 2 ^ b, Nat.mod_lt _ (by positivity)⟩)
          left_inv := fun ⟨c, y⟩ => by
            have hy : y.1 < 2 ^ b := y.isLt
            cases c
            · exact Prod.ext (decide_eq_false (Nat.not_le_of_lt hy)) (Fin.ext (by simp [Nat.mod_eq_of_lt hy]))
            · refine Prod.ext (decide_eq_true (Nat.le_add_left _ _)) (Fin.ext ?_)
              simp [Nat.add_mod_right, Nat.mod_eq_of_lt hy]
          right_inv := fun z => Fin.ext (by
            have hz : z.1 < 2 * 2 ^ b := by simpa [pow_succ'] using z.isLt
            by_cases hle : 2 ^ b ≤ z.1
            · have hsub : z.1 = 2 ^ b + (z.1 - 2 ^ b) := by omega
              have hmod : z.1 % 2 ^ b = z.1 - 2 ^ b := by
                conv_lhs => rw [hsub]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              simp [hle, hmod]
            · have hmod : z.1 % 2 ^ b = z.1 := Nat.mod_eq_of_lt (Nat.lt_of_not_ge hle)
              simp [hle, hmod]) }
      eHead.trans ((Equiv.prodCongr (Equiv.refl Bool) (bitsToFinPow2 b)).trans ePair)

/-- **`Definition 4.2` (`[MZ13]` Balanced Partition Generator):**
`G : (Fin a → Bool) → (Fin n → Fin r)` is **`(k, k₀, δ)`-balanced** if for every `S` of size at
most `k`, every bucket receives at most `k₀` elements of `S` with probability at least `1 - δ`. -/
def IsBalancedPartitionGen (a n r k k₀ : Nat) (δ : ℚ)
    (G : (Fin a → Bool) → (Fin n → Fin r)) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ k →
    1 - δ ≤ probEvent (unifDist (Fin a → Bool)) fun x =>
      decide (∀ j : Fin r, (S.filter fun i => G x i = j).card ≤ k₀)

/-- Half the even moment parameter `h = t / 2` used in `Lemma 4.5`, ensuring `2^t ≥ 3 r / δ`. -/
def balancedPartitionExponent (b : Nat) (δ : ℚ) : Nat :=
  max 1 ((Nat.clog 2 (Nat.ceil (3 * ((2 ^ b : Nat) : ℚ) / δ)) + 1) / 2)

/-- Bucket deviation threshold `Δ = max(2t, ⌈√(4tk / r)⌉)` in `Lemma 4.5`. -/
def balancedPartitionDelta (k b : Nat) (δ : ℚ) : Nat :=
  let t := 2 * balancedPartitionExponent b δ; let r := 2 ^ b
  max (2 * t) (Nat.sqrt ((4 * t * k + r - 1) / r) + 1)

/-- Small-bias parameter `γ = (δ / (3r)) * (t / (rk))^{t/2}` (capped at `δ / (3r)` when
`rk < t`) for `Lemma 4.5`. -/
def balancedPartitionBias (k b : Nat) (δ : ℚ) : ℚ :=
  let h := balancedPartitionExponent b δ; let t := 2 * h; let r := 2 ^ b
  if t ≤ r * k then (δ / (3 * (r : ℚ))) * ((t : ℚ) / ((r : ℚ) * (k : ℚ))) ^ h
  else δ / (3 * (r : ℚ))

/-- Bucket capacity `k₀` achieved by `balancedPartitionGen` (`k` for `r = 1`, `⌊k/r⌋ + Δ` for
`r = 2^{b'+1}`). -/
def balancedPartitionGenK0 (k : Nat) : Nat → ℚ → Nat
  | 0, _ => k
  | b' + 1, δ => k / 2 ^ (b' + 1) + balancedPartitionDelta k (b' + 1) δ

/-- Seed length `a` of `balancedPartitionGen` (`0` for `r = 1`, `nnSeedLen` for `r = 2^{b'+1}`). -/
def balancedPartitionGenSeedLen (n k : Nat) : Nat → ℚ → Nat
  | 0, _ => 0
  | b' + 1, δ =>
      nnSeedLen (n * (b' + 1)) (2 * balancedPartitionExponent (b' + 1) δ * (b' + 1))
        (balancedPartitionBias k (b' + 1) δ)

/-- Explicit balanced partition generator (`Lemma 4.5`) mapping a seed of length `a` to
`Fin n → Fin (2 ^ b)`. -/
noncomputable def balancedPartitionGen (n k : Nat) :
    (b : Nat) → (δ : ℚ) → (Fin (balancedPartitionGenSeedLen n k b δ) → Bool) →
      (Fin n → Fin (2 ^ b))
  | 0, _, _, _ => 0
  | b' + 1, δ, seed, i =>
      let b := b' + 1
      let y := nnBitGen (n * b) (2 * balancedPartitionExponent b δ * b) (balancedPartitionBias k b δ) seed
      bitsToFinPow2 b fun q => y ⟨i.1 * b + q.1, lt_of_lt_of_le (Nat.add_lt_add_left q.isLt _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right b i.isLt)⟩

private theorem balancedPartitionBias_pos (k b : Nat) {δ : ℚ} (hδ : 0 < δ) :
    0 < balancedPartitionBias k b δ := by
  unfold balancedPartitionBias
  have hrpos : (0 : ℚ) < ((2 ^ b : Nat) : ℚ) := by positivity
  by_cases hle : 2 * balancedPartitionExponent b δ ≤ 2 ^ b * k
  · simp only [hle, ↓reduceIte]
    have htpos : 0 < 2 * balancedPartitionExponent b δ := by unfold balancedPartitionExponent; omega
    have hkpos : (0 : ℚ) < (k : ℚ) := by
      exact_mod_cast Nat.pos_of_mul_pos_left (lt_of_lt_of_le htpos hle)
    positivity
  · simp only [hle, ↓reduceIte]; positivity

/-- **`Lemma 4.5` (Balanced Partition Generator Correctness):**
For `2 ^ b ≤ k ≤ n` and `δ ∈ (0, 1]`, `balancedPartitionGen n k b δ` is a
`(k, balancedPartitionGenK0 k b δ, δ)`-balanced partition generator. -/
theorem lemma4_5_balancedPartitionGen {n k b : Nat} (hbk : 2 ^ b ≤ k) (hkn : k ≤ n)
    {δ : ℚ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) :
    IsBalancedPartitionGen (balancedPartitionGenSeedLen n k b δ) n (2 ^ b) k
      (balancedPartitionGenK0 k b δ) δ (balancedPartitionGen n k b δ) := by
  cases b with
  | zero =>
      intro S hSk
      have h1 := probEvent_true_eq (unifDist (Fin (balancedPartitionGenSeedLen n k 0 δ) → Bool))
        (fun x => decide (∀ j : Fin (2 ^ 0),
          (S.filter fun i => balancedPartitionGen n k 0 δ x i = j).card ≤
            balancedPartitionGenK0 k 0 δ))
        fun x => decide_eq_true fun j => le_trans (Finset.card_filter_le _ _) hSk
      linarith
  | succ b' =>
      classical
      let b := b' + 1; let r := 2 ^ b; let h := balancedPartitionExponent b δ; let t := 2 * h
      let Δn := balancedPartitionDelta k b δ; let γ := balancedPartitionBias k b δ
      let G := balancedPartitionGen n k b δ
      let D := unifDist (Fin (balancedPartitionGenSeedLen n k b δ) → Bool)
      have hh1 : 1 ≤ h := by unfold h balancedPartitionExponent; exact le_max_left _ _
      have ht_pos : 0 < t := by dsimp only [t]; omega
      have ht_even : Even t := ⟨h, by dsimp only [t]; omega⟩
      have hγ_pos : 0 < γ := balancedPartitionBias_pos k b hδ0
      have hr_pos : 0 < r := by positivity
      have hrq_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr_pos
      have hk_pos : 0 < k := lt_of_lt_of_le hr_pos hbk
      have hΔ_ge_2t : 2 * t ≤ Δn := by dsimp only [Δn, balancedPartitionDelta]; exact le_max_left _ _
      have hΔ_sq_ge : 4 * (t : ℚ) * (k : ℚ) ≤ (r : ℚ) * (Δn : ℚ) ^ 2 := by
        let q := (4 * t * k + r - 1) / r
        have hdm : r * q + (4 * t * k + r - 1) % r = 4 * t * k + r - 1 := Nat.div_add_mod _ _
        have hmod : (4 * t * k + r - 1) % r < r := Nat.mod_lt _ hr_pos
        have hrq : 4 * t * k ≤ r * q := by omega
        have hsq : q < (Nat.sqrt q + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt q
        have hle_sqrt : Nat.sqrt q + 1 ≤ Δn := by
          dsimp only [Δn, balancedPartitionDelta, q]; exact le_max_right _ _
        exact_mod_cast le_trans hrq (Nat.mul_le_mul_left r (le_trans (le_of_lt hsq)
          (Nat.pow_le_pow_left hle_sqrt 2)))
      have hpow2t_le : (1 : ℚ) / (2 : ℚ) ^ t ≤ δ / (3 * (r : ℚ)) := by
        let c := Nat.clog 2 (Nat.ceil (3 * ((2 ^ b : Nat) : ℚ) / δ))
        have h21 : c ≤ 2 * ((c + 1) / 2) := by omega
        have hct : c ≤ t := le_trans h21 (Nat.mul_le_mul_left 2 (by
          dsimp only [h, balancedPartitionExponent, c]; exact le_max_right _ _))
        have hc_nat : Nat.ceil (3 * (r : ℚ) / δ) ≤ 2 ^ c :=
          Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (3 * ((2 ^ b : Nat) : ℚ) / δ))
        have hc_ge : 3 * (r : ℚ) / δ ≤ (2 : ℚ) ^ t := calc
          3 * (r : ℚ) / δ ≤ (Nat.ceil (3 * (r : ℚ) / δ) : ℚ) := Nat.le_ceil _
          _ ≤ (2 : ℚ) ^ c := by exact_mod_cast hc_nat
          _ ≤ (2 : ℚ) ^ t := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hct
        rw [div_le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ t) (by positivity)]
        rw [div_le_iff₀ hδ0] at hc_ge; linarith
      have hbucket : ∀ (S' : Finset (Fin n)) (_hS' : S'.card = k) (j : Fin r),
          probEvent D (fun seed => decide (balancedPartitionGenK0 k b δ + 1 ≤
              (S'.filter fun i => G seed i = j).card)) ≤ δ / (3 * (r : ℚ)) +
            δ / (3 * (r : ℚ)) + δ / (3 * (r : ℚ)) := by
        intro S' hS' j
        let eS : Fin k ≃ S' := (Fintype.equivFinOfCardEq (by simp [hS'])).symm
        let X : Fin k → (Fin (balancedPartitionGenSeedLen n k b δ) → Bool) → ℚ :=
          fun u seed => if G seed (eS u).1 = j then 1 else 0
        have hX01 : ∀ u seed, X u seed = 0 ∨ X u seed = 1 := fun u seed => by
          dsimp only [X]; split_ifs <;> simp
        let μvec : Fin k → ℚ := fun _ => (1 : ℚ) / (r : ℚ)
        have hSB := nnBitGen_isKWiseEpsBiased (n * b) (t * b) hγ_pos
        have hnear : ∀ T : Finset (Fin k), T.card ≤ t →
            |expect D (fun seed => ∏ u ∈ T, X u seed) - ∏ u ∈ T, μvec u| ≤ γ := by
          intro T hTt
          let coordIdx (i : Fin n) (q : Fin b) : Fin (n * b) :=
            ⟨i.1 * b + q.1, lt_of_lt_of_le (Nat.add_lt_add_left q.isLt _)
              (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right b i.isLt)⟩
          have hcoord_inj : ∀ i₁ q₁ i₂ q₂, coordIdx i₁ q₁ = coordIdx i₂ q₂ →
              i₁ = i₂ ∧ q₁ = q₂ := fun i₁ q₁ i₂ q₂ heq => by
            have hv : i₁.1 * b + q₁.1 = i₂.1 * b + q₂.1 := congrArg Fin.val heq
            have hd1 : (i₁.1 * b + q₁.1) / b = i₁.1 := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < b),
                Nat.div_eq_of_lt q₁.isLt, Nat.zero_add]
            have hd2 : (i₂.1 * b + q₂.1) / b = i₂.1 := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < b),
                Nat.div_eq_of_lt q₂.isLt, Nat.zero_add]
            have hi : i₁ = i₂ := Fin.ext (by rw [← hd1, ← hd2, hv])
            subst hi; exact ⟨rfl, Fin.ext (by omega)⟩
          let Tcoords : Finset (Fin n) := T.image fun u => (eS u).1
          let U : Finset (Fin (n * b)) := Tcoords.biUnion fun i => Finset.univ.image (coordIdx i)
          let target := (bitsToFinPow2 b).symm j
          let cT : ROClause (n * b) :=
            { lits := U.toList.map fun v =>
                { var := v, neg := !(target ⟨v.1 % b, Nat.mod_lt _ (by omega : 0 < b)⟩) }
              vars_nodup := by rw [List.map_map]; simpa [Function.comp_def] using Finset.nodup_toList U }
          have hTcoords_card : Tcoords.card = T.card :=
            Finset.card_image_of_injective T fun u₁ u₂ h => eS.injective (Subtype.ext h)
          have hU_card : U.card = T.card * b := by
            dsimp only [U]; rw [Finset.card_biUnion]
            · simp_rw [Finset.card_image_of_injective _ (fun q₁ q₂ h => (hcoord_inj _ q₁ _ q₂ h).2)]
              simp [hTcoords_card]
            · intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro v hv1 hv2; obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hv1
              obtain ⟨q₂, _, heq⟩ := Finset.mem_image.mp hv2; exact hne (hcoord_inj i₁ q₁ i₂ q₂ heq.symm).1
          have hcT_width : cT.width ≤ t * b := by
            dsimp only [cT, ROClause.width]; rw [List.length_map, Finset.length_toList, hU_card]
            exact Nat.mul_le_mul_right b hTt
          have hprod_eq : ∀ seed, (∏ u ∈ T, X u seed) =
              termInd cT (nnBitGen (n * b) (t * b) γ seed) := fun seed => by
            let y := nnBitGen (n * b) (t * b) γ seed
            have hmod_idx : ∀ i q, (coordIdx i q).1 % b = q.1 := fun i q => by
              dsimp only [coordIdx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.isLt]
            have hbit_iff : ∀ u, G seed (eS u).1 = j ↔
                ∀ q : Fin b, y (coordIdx (eS u).1 q) = target q := fun u => by
              dsimp only [G, balancedPartitionGen, target]
              rw [← (Equiv.eq_symm_apply (bitsToFinPow2 b)), funext_iff]
            have hev_iff : cT.evalTerm y = true ↔ ∀ u ∈ T, G seed (eS u).1 = j := by
              rw [ROClause.evalTerm, List.all_eq_true]; constructor
              · intro hall u hu; rw [hbit_iff u]; intro q
                have hvU : coordIdx (eS u).1 q ∈ U := Finset.mem_biUnion.mpr ⟨(eS u).1,
                  Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩
                have hl := hall _ (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hvU, rfl⟩)
                rw [Literal.eval_eq_true_iff] at hl; simpa [Bool.not_not, hmod_idx] using hl
              · intro hG l hl
                obtain ⟨v, hvL, rfl⟩ := List.mem_map.mp hl
                obtain ⟨i, hiT, hvi⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp hvL)
                obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hvi
                obtain ⟨u, huT, rfl⟩ := Finset.mem_image.mp hiT
                rw [Literal.eval_eq_true_iff]; simpa [Bool.not_not, hmod_idx] using (hbit_iff u).mp (hG u huT) q
            by_cases hT : ∀ u ∈ T, G seed (eS u).1 = j
            · have hc1 : cT.evalTerm (nnBitGen (n * b) (t * b) γ seed) = true := hev_iff.mpr hT
              have hp1 : (∏ u ∈ T, X u seed) = 1 :=
                Finset.prod_eq_one fun u hu => by simp [X, hT u hu]
              simp [termInd, hc1, hp1]
            · have hc0 : cT.evalTerm (nnBitGen (n * b) (t * b) γ seed) = false := by
                cases he : cT.evalTerm (nnBitGen (n * b) (t * b) γ seed) <;>
                  [rfl; exact absurd (hev_iff.mp he) hT]
              push Not at hT; obtain ⟨u, huT, hu_ne⟩ := hT
              have hp0 : (∏ u ∈ T, X u seed) = 0 :=
                Finset.prod_eq_zero huT (by simp [X, hu_ne])
              simp [termInd, hc0, hp0]
          have hexp_nn : expect D (fun seed => ∏ u ∈ T, X u seed) =
              expect (mapDist (nnBitGen (n * b) (t * b) γ)
                (unifDist (Fin (nnSeedLen (n * b) (t * b) γ) → Bool))) (termInd cT) := by
            change expect (unifDist (Fin (nnSeedLen (n * b) (t * b) γ) → Bool))
              (fun seed => ∏ u ∈ T, X u seed) = _
            rw [expect_mapDist]; congr 1; funext seed; exact hprod_eq seed
          have hexp_unif : ∏ u ∈ T, μvec u =
              expect (unifDist (Fin (n * b) → Bool)) (termInd cT) := by
            rw [expect_unif_termInd]
            have hcw : cT.width = T.card * b := by
              dsimp only [cT, ROClause.width]; rw [List.length_map, Finset.length_toList, hU_card]
            rw [hcw, Finset.prod_const]; dsimp only [μvec, r]
            rw [one_div_pow, one_div, one_div, inv_inj, pow_mul]; push_cast; ring
          rw [hexp_nn, hexp_unif]
          exact kWiseEpsBiased_fools_conjunction hSB (le_of_lt hγ_pos) cT hcT_width
        have htail := corollary4_4_near_t_wise_tail D X hX01 μvec (fun _ => by positivity)
          (fun _ => div_le_one_of_le₀ (by exact_mod_cast hr_pos) hrq_pos.le)
          ht_pos ht_even (le_of_lt hγ_pos) hnear (Δ := (Δn : ℚ)) (by exact_mod_cast (by omega : 0 < Δn))
        have hcard_le_sum : probEvent D (fun seed => decide (balancedPartitionGenK0 k b δ + 1 ≤
              (S'.filter fun i => G seed i = j).card)) ≤
            probEvent D (fun seed => decide ((Δn : ℚ) ≤
              |∑ u : Fin k, X u seed - ∑ u : Fin k, μvec u|)) := by
          refine probEvent_mono D fun seed hseed => ?_
          rw [decide_eq_true_eq] at hseed ⊢
          have hcnt : ∑ u : Fin k, X u seed = ((S'.filter fun i => G seed i = j).card : ℚ) := by
            have hbi : (S'.filter fun i => G seed i = j).card =
                (Finset.univ.filter fun u : Fin k => G seed (eS u).1 = j).card := by
              refine Finset.card_bij (fun i _ => eS.symm ⟨i, (Finset.mem_filter.mp ‹_›).1⟩)
                (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; simpa using hi.2)
                (fun _ _ _ _ heq => congrArg Subtype.val (eS.symm.injective heq))
                (fun u hu => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  exact ⟨(eS u).1, Finset.mem_filter.mpr ⟨(eS u).2, hu⟩, by simp⟩)
            rw [hbi]; simp only [X, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsum_μ : ∑ u : Fin k, μvec u = (k : ℚ) / (r : ℚ) := by simp [μvec, div_eq_mul_inv]
          have hdiv_lt : (k : ℚ) / (r : ℚ) < ((k / r : Nat) : ℚ) + 1 := by
            rw [div_lt_iff₀ hrq_pos]
            have hdm := Nat.div_add_mod k r; have hltm := Nat.mod_lt k hr_pos
            exact_mod_cast (by rw [add_mul, one_mul, mul_comm (k / r) r]; omega : k < (k / r + 1) * r)
          have hle_cnt : ((k / r + Δn + 1 : Nat) : ℚ) ≤ ∑ u : Fin k, X u seed := by
            rw [hcnt]; exact_mod_cast (show k / r + Δn + 1 ≤ (S'.filter fun i => G seed i = j).card from hseed)
          have hle_diff : (Δn : ℚ) ≤ ∑ u : Fin k, X u seed - ∑ u : Fin k, μvec u := by
            rw [hsum_μ]; push_cast at hle_cnt; linarith
          exact le_trans hle_diff (le_abs_self _)
        have hΔpos_q : (0 : ℚ) < (Δn : ℚ) := by exact_mod_cast (by omega : 0 < Δn)
        have hterm1 : (t : ℚ) ^ t / (Δn : ℚ) ^ t ≤ δ / (3 * (r : ℚ)) := by
          have hd : (t : ℚ) / (Δn : ℚ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hΔpos_q (by norm_num : (0 : ℚ) < 2)]
            exact_mod_cast (by omega : t * 2 ≤ 1 * Δn)
          calc (t : ℚ) ^ t / (Δn : ℚ) ^ t = ((t : ℚ) / (Δn : ℚ)) ^ t := (div_pow _ _ _).symm
            _ ≤ (1 / 2 : ℚ) ^ t := pow_le_pow_left₀ (by positivity) hd t
            _ = (1 : ℚ) / (2 : ℚ) ^ t := one_div_pow _ _
            _ ≤ δ / (3 * (r : ℚ)) := hpow2t_le
        have hterm2 : ((t : ℚ) * ∑ u : Fin k, μvec u) ^ (t / 2) / (Δn : ℚ) ^ t ≤ δ / (3 * (r : ℚ)) := by
          have hsum_μ : ∑ u : Fin k, μvec u = (k : ℚ) / (r : ℚ) := by simp [μvec, div_eq_mul_inv]
          have hbase : (t : ℚ) * ((k : ℚ) / (r : ℚ)) / (Δn : ℚ) ^ 2 ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity : (0 : ℚ) < (Δn : ℚ) ^ 2), mul_div_assoc', div_le_iff₀ hrq_pos]; linarith
          rw [hsum_μ, show t / 2 = h by dsimp only [t]; omega,
            show (Δn : ℚ) ^ t = ((Δn : ℚ) ^ 2) ^ h by dsimp only [t]; rw [pow_mul]]
          calc ((t : ℚ) * ((k : ℚ) / (r : ℚ))) ^ h / ((Δn : ℚ) ^ 2) ^ h
              = ((t : ℚ) * ((k : ℚ) / (r : ℚ)) / (Δn : ℚ) ^ 2) ^ h := (div_pow _ _ _).symm
            _ ≤ (1 / 4 : ℚ) ^ h := pow_le_pow_left₀ (by positivity) hbase h
            _ = (1 : ℚ) / (2 : ℚ) ^ t := by
                rw [show (1 / 4 : ℚ) ^ h = (1 / 2 : ℚ) ^ (2 * h) by rw [pow_mul]; norm_num, one_div_pow]
            _ ≤ δ / (3 * (r : ℚ)) := hpow2t_le
        have hterm3 : γ * (2 * (k : ℚ)) ^ t / (Δn : ℚ) ^ t ≤ δ / (3 * (r : ℚ)) := by
          by_cases htrk : t ≤ r * k
          · have hγ_eq : γ = (δ / (3 * (r : ℚ))) * ((t : ℚ) / ((r : ℚ) * (k : ℚ))) ^ h := by
              have htrk' : 2 * balancedPartitionExponent b δ ≤ 2 ^ b * k := htrk
              dsimp only [γ, balancedPartitionBias]; simp only [htrk', ↓reduceIte]
              dsimp only [r, h, t]
            have hbase : (2 * (k : ℚ) / (Δn : ℚ)) ^ 2 ≤ ((r : ℚ) * (k : ℚ)) / (t : ℚ) := by
              rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hΔpos_q) (by exact_mod_cast ht_pos)]
              have := mul_le_mul_of_nonneg_right hΔ_sq_ge (by positivity : (0 : ℚ) ≤ (k : ℚ)); linarith
            have hpow_rk : (2 * (k : ℚ) / (Δn : ℚ)) ^ t ≤ (((r : ℚ) * (k : ℚ)) / (t : ℚ)) ^ h := by
              rw [show t = 2 * h by rfl, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hbase h
            rw [mul_div_assoc, ← div_pow]
            calc γ * (2 * (k : ℚ) / (Δn : ℚ)) ^ t
                ≤ γ * (((r : ℚ) * (k : ℚ)) / (t : ℚ)) ^ h :=
                  mul_le_mul_of_nonneg_left hpow_rk (le_of_lt hγ_pos)
              _ = δ / (3 * (r : ℚ)) * (((t : ℚ) / ((r : ℚ) * (k : ℚ)) *
                    (((r : ℚ) * (k : ℚ)) / (t : ℚ))) ^ h) := by rw [hγ_eq, mul_assoc, ← mul_pow]
              _ = δ / (3 * (r : ℚ)) := by
                  rw [div_mul_div_cancel₀ (by positivity : (r : ℚ) * (k : ℚ) ≠ 0),
                    div_self (by exact_mod_cast Nat.ne_of_gt ht_pos), one_pow, mul_one]
          · have hγ_eq : γ = δ / (3 * (r : ℚ)) := by
              have hntrk' : ¬ (2 * balancedPartitionExponent b δ ≤ 2 ^ b * k) := htrk
              dsimp only [γ, balancedPartitionBias]; simp only [hntrk', ↓reduceIte]
              dsimp only [r]
            have hk_lt_t : k < t := by have := Nat.le_mul_of_pos_left k hr_pos; omega
            have hdiv_le1 : 2 * (k : ℚ) / (Δn : ℚ) ≤ 1 := by
              rw [div_le_one hΔpos_q]; exact_mod_cast le_trans (by omega : 2 * k ≤ 2 * t) hΔ_ge_2t
            rw [mul_div_assoc, ← div_pow, hγ_eq]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hdiv_le1)
        linarith [hcard_le_sum, htail, hterm1, hterm2, hterm3]
      intro S hSk
      obtain ⟨S', hSS', hS'card⟩ := Finset.exists_superset_card_eq hSk (by simpa using hkn)
      have hbad_le : probEvent D (fun seed =>
            !(decide (∀ j : Fin r, (S.filter fun i => G seed i = j).card ≤
              balancedPartitionGenK0 k b δ))) ≤
          ∑ j : Fin r, probEvent D (fun seed => decide (balancedPartitionGenK0 k b δ + 1 ≤
              (S'.filter fun i => G seed i = j).card)) := by
        refine le_trans (probEvent_mono D ?_) (probEvent_any_le D Finset.univ _)
        intro seed hnot
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_forall, not_le] at hnot
        obtain ⟨j, hj⟩ := hnot
        rw [List.any_eq_true]
        refine ⟨⟨j, Finset.mem_univ j⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), ?_⟩
        rw [decide_eq_true_eq]
        change balancedPartitionGenK0 k b δ + 1 ≤ (S'.filter fun i => G seed i = j).card
        have hsub : (S.filter fun i => G seed i = j).card ≤ (S'.filter fun i => G seed i = j).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hSS')
        omega
      have hsum_le : ∑ j : Fin r, probEvent D (fun seed =>
            decide (balancedPartitionGenK0 k b δ + 1 ≤
              (S'.filter fun i => G seed i = j).card)) ≤ δ := by
        calc ∑ j : Fin r, probEvent D (fun seed => decide (balancedPartitionGenK0 k b δ + 1 ≤
                (S'.filter fun i => G seed i = j).card))
            ≤ ∑ _j : Fin r, (δ / (3 * (r : ℚ)) + δ / (3 * (r : ℚ)) + δ / (3 * (r : ℚ))) :=
              Finset.sum_le_sum fun j _ => hbucket S' hS'card j
          _ = (r : ℚ) * (δ / (3 * (r : ℚ)) + δ / (3 * (r : ℚ)) + δ / (3 * (r : ℚ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = δ := by field_simp [ne_of_gt hrq_pos]; ring
      have hcomp := probEvent_not_eq D (fun seed =>
        decide (∀ j : Fin r, (S.filter fun i => G seed i = j).card ≤
          balancedPartitionGenK0 k b δ))
      linarith

/-- Capacity bound `k₀ ≤ k / 2^b + 2t + √((4tk + 2^b - 1) / 2^b) + 1` for `Lemma 4.5`. -/
theorem balancedPartitionGenK0_le {k b : Nat} (hbk : 2 ^ b ≤ k) (δ : ℚ) :
    let t := 2 * balancedPartitionExponent b δ; let r := 2 ^ b
    balancedPartitionGenK0 k b δ ≤ k / r + 2 * t + Nat.sqrt ((4 * t * k + r - 1) / r) + 1 := by
  cases b with
  | zero => simp only [balancedPartitionGenK0, pow_zero, Nat.div_one]; omega
  | succ b' => dsimp only [balancedPartitionGenK0, balancedPartitionDelta]; omega

/-- Seed length `a` bound for `Lemma 4.5` (`balancedPartitionGenSeedLen n k b δ`). -/
theorem balancedPartitionGenSeedLen_le (n k b : Nat) {δ : ℚ} (hδ : 0 < δ) :
    let t := 2 * balancedPartitionExponent b δ; let γ := balancedPartitionBias k b δ
    balancedPartitionGenSeedLen n k b δ ≤
      2 * Nat.clog 2 (Nat.ceil ((t * b : ℚ) / γ)) + 2 * Nat.clog 2 (nnFieldDeg (n * b)) + 2 := by
  cases b with
  | zero => simp [balancedPartitionGenSeedLen]
  | succ b' =>
      dsimp only [balancedPartitionGenSeedLen]
      simpa [Nat.cast_mul] using nnSeedLen_le (n * (b' + 1))
        (2 * balancedPartitionExponent (b' + 1) δ * (b' + 1)) (balancedPartitionBias_pos k (b' + 1) hδ)

/-- Small-bias parameter `γ = (ζ / 3) / 2 ^ k₀` used in `Lemma 4.1`. -/
def genFamilySBGamma (k₀ : Nat) (ζ : ℚ) : ℚ := (ζ / 3) / (2 : ℚ) ^ k₀

/-- Seed length `ℓ` of the underlying `k₀`-wise `γ`-biased generator in `Lemma 4.1`. -/
def genFamilySBSeedLen (n k₀ : Nat) (ζ : ℚ) : Nat := nnSeedLen n k₀ (genFamilySBGamma k₀ ζ)

/-- PRG seed length `q = k₀ + ⌈log₂⌈18 / ζ³⌉⌉` of each generator in `genFamily` (`Lemma 4.1`). -/
def genFamilyQ (k₀ : Nat) (ζ : ℚ) : Nat := k₀ + Nat.clog 2 (Nat.ceil (18 / ζ ^ 3))

/-- Sampling seed length for choosing `h ∼ H` in `genFamily` (`Lemma 4.1`). -/
def genFamilyIndexSeedLen (n k₀ : Nat) (ζ : ℚ) : Nat :=
  mntHashSeedLen (genFamilyQ k₀ ζ) (genFamilySBSeedLen n k₀ ζ)

/-- **`Lemma 4.1` Explicit Generator Family:**
`genFamily n k₀ ζ hSeed x = nnBitGen n k₀ γ (mntHash q ℓ hSeed x)` using `k₀`-wise `γ`-bias. -/
noncomputable def genFamily (n k₀ : Nat) (ζ : ℚ)
    (hSeed : Fin (genFamilyIndexSeedLen n k₀ ζ) → Bool)
    (x : Fin (genFamilyQ k₀ ζ) → Bool) : Fin n → Bool :=
  nnBitGen n k₀ (genFamilySBGamma k₀ ζ)
    (mntHash (genFamilyQ k₀ ζ) (genFamilySBSeedLen n k₀ ζ) hSeed x)

/-- Seed length upper bounds for `genFamily` (`Lemma 4.1(1)-(2)`):
`q = k₀ + ⌈log₂⌈18 / ζ³⌉⌉` and sampling seed length `O(k₀ + log(1/ζ) + log log n)`. -/
theorem genFamily_seedLen_bounds (n k₀ : Nat) {ζ : ℚ} (hζ : 0 < ζ) :
    genFamilySBSeedLen n k₀ ζ ≤
        2 * k₀ + 2 * Nat.clog 2 (Nat.ceil (3 * (k₀ : ℚ) / ζ)) + 2 * Nat.clog 2 (nnFieldDeg n) + 2 ∧
    genFamilyIndexSeedLen n k₀ ζ ≤
        2 * (genFamilyQ k₀ ζ + genFamilySBSeedLen n k₀ ζ + 1) := by
  have hγ_pos : 0 < genFamilySBGamma k₀ ζ := by unfold genFamilySBGamma; positivity
  have hsb := nnSeedLen_le n k₀ hγ_pos
  have hceil : Nat.ceil ((k₀ : ℚ) / genFamilySBGamma k₀ ζ) ≤
      Nat.ceil (3 * (k₀ : ℚ) / ζ) * 2 ^ k₀ := by
    apply Nat.ceil_le.mpr
    have hdiv : (k₀ : ℚ) / genFamilySBGamma k₀ ζ = (3 * (k₀ : ℚ) / ζ) * (2 : ℚ) ^ k₀ := by
      unfold genFamilySBGamma; field_simp [(by positivity : (2 : ℚ) ^ k₀ ≠ 0), ne_of_gt hζ]
    rw [hdiv]; push_cast; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  have hclog : Nat.clog 2 (Nat.ceil ((k₀ : ℚ) / genFamilySBGamma k₀ ζ)) ≤
      Nat.clog 2 (Nat.ceil (3 * (k₀ : ℚ) / ζ)) + k₀ := by
    refine le_trans (Nat.clog_mono_right 2 hceil) ?_
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  exact ⟨by unfold genFamilySBSeedLen; omega, by unfold genFamilyIndexSeedLen; exact mntHashSeedLen_le _ _⟩

/-- **`Lemma 4.1` (`APPROX/RANDOM '25 Lemma 19`, Two-Sided):**
For any `n, k₀ : Nat`, `ζ ∈ (0, 1]`, and any `{0, 1}`-valued `k₀`-junta `f` with `μ = 𝔼_U[f]`,
with probability at least `1 - ζ` over `hSeed`, `genFamily n k₀ ζ hSeed` fools `f` with
multiplicative error `ζ · μ` (two-sided). -/
theorem lemma4_1_genFamily (n k₀ : Nat) {ζ : ℚ} (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    {A : Finset (Fin n)} (hAk : A.card ≤ k₀)
    {f : (Fin n → Bool) → ℚ} (hf_dep : DependsOnlyOn A f) (hf01 : ∀ y, f y = 0 ∨ f y = 1) :
    let H := unifDist (Fin (genFamilyIndexSeedLen n k₀ ζ) → Bool)
    let q := genFamilyQ k₀ ζ; let μ := expect (unifDist (Fin n → Bool)) f
    1 - ζ ≤ probEvent H fun hSeed =>
      decide (|expect (unifDist (Fin q → Bool)) (fun x => f (genFamily n k₀ ζ hSeed x)) - μ| ≤
        ζ * μ) := by
  intro H q μ
  by_cases hμ0 : μ = 0
  · have hzero : ∀ y : Fin n → Bool, f y = 0 := fun y => by
      by_contra hne
      have h1 : f y = 1 := (hf01 y).resolve_left hne
      have hpos_p : (0 : ℚ) < (unifDist (Fin n → Bool)).p y := by rw [unifDist_apply]; positivity
      have hle : (unifDist (Fin n → Bool)).p y * f y ≤ μ :=
        Finset.single_le_sum (fun z _ => mul_nonneg ((unifDist _).nonneg z)
          (by cases hf01 z with | inl h => simp [h] | inr h => simp [h])) (Finset.mem_univ y)
      rw [h1, mul_one] at hle; linarith
    have h1 := probEvent_true_eq H (fun hSeed => decide (|expect (unifDist (Fin q → Bool))
        (fun x => f (genFamily n k₀ ζ hSeed x)) - μ| ≤ ζ * μ)) fun hSeed => by
      have h0 : expect (unifDist (Fin q → Bool)) (fun x => f (genFamily n k₀ ζ hSeed x)) = 0 := by
        unfold expect; refine Finset.sum_eq_zero fun x _ => by dsimp only; rw [hzero _, mul_zero]
      rw [h0, hμ0]; simp
    linarith
  · have hμ_nonneg : 0 ≤ μ := expect_nonneg_rat _ fun y => by
      cases hf01 y with | inl h => simp [h] | inr h => simp [h]
    have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ0)
    have hpow2 : (2 : ℚ) ^ A.card ≤ (2 : ℚ) ^ k₀ := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hAk
    have hμ_ge : (1 : ℚ) / (2 : ℚ) ^ k₀ ≤ μ :=
      le_trans (one_div_le_one_div_of_le (by positivity) hpow2) (expect_unif_pos_junta_ge hf_dep hf01 hμ_pos)
    let γ := genFamilySBGamma k₀ ζ; let ℓ := genFamilySBSeedLen n k₀ ζ; let Gsb := nnBitGen n k₀ γ
    let f' : (Fin ℓ → Bool) → ℚ := fun y => f (Gsb y)
    let μ' := expect (unifDist (Fin ℓ → Bool)) f'
    have hγ_pos : 0 < γ := by dsimp only [γ, genFamilySBGamma]; positivity
    have hbd := kWiseEpsBiased_expect_sub_sq_le (nnBitGen_isKWiseEpsBiased n k₀ hγ_pos)
      (le_of_lt hγ_pos) hAk hf_dep
    have hexp_f' : expect (mapDist Gsb (unifDist (Fin ℓ → Bool))) f = μ' := expect_mapDist Gsb _ f
    have hsq_f : expect (unifDist (Fin n → Bool)) (fun y => f y ^ 2) = μ := by
      have heq : (fun y => f y ^ 2) = f := funext fun y => by
        cases hf01 y with | inl h => simp [h] | inr h => simp [h]
      rw [heq]
    change (expect (mapDist Gsb (unifDist (Fin ℓ → Bool))) f - expect (unifDist (Fin n → Bool)) f) ^ 2 ≤
      γ ^ 2 * (2 : ℚ) ^ A.card * expect (unifDist (Fin n → Bool)) (fun x => f x ^ 2) at hbd
    rw [hexp_f', hsq_f] at hbd
    have hdiff_sq : (μ' - μ) ^ 2 ≤ ((ζ / 3) * μ) ^ 2 := by
      have h2 : γ ^ 2 * (2 : ℚ) ^ k₀ = (ζ / 3) ^ 2 / (2 : ℚ) ^ k₀ := by
        dsimp only [γ, genFamilySBGamma]; field_simp [(by positivity : (2 : ℚ) ^ k₀ ≠ 0)]
      calc (μ' - μ) ^ 2 ≤ γ ^ 2 * (2 : ℚ) ^ A.card * μ := hbd
        _ ≤ γ ^ 2 * (2 : ℚ) ^ k₀ * μ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow2 (sq_nonneg γ)) hμ_nonneg
        _ = (ζ / 3) ^ 2 * μ * ((1 : ℚ) / (2 : ℚ) ^ k₀) := by rw [h2]; ring
        _ ≤ (ζ / 3) ^ 2 * μ * μ := mul_le_mul_of_nonneg_left hμ_ge (mul_nonneg (sq_nonneg _) hμ_nonneg)
        _ = ((ζ / 3) * μ) ^ 2 := by ring
    have hdiff_abs : |μ' - μ| ≤ (ζ / 3) * μ := by
      have hsq_abs : |μ' - μ| ^ 2 ≤ ((ζ / 3) * μ) ^ 2 := by simpa [sq_abs] using hdiff_sq
      nlinarith [abs_nonneg (μ' - μ), mul_nonneg (by positivity : 0 ≤ ζ / 3) hμ_nonneg]
    have hμ'_ge : (1 / (2 : ℚ)) * (1 / (2 : ℚ) ^ k₀) ≤ μ' := by
      have h1 : μ - (ζ / 3) * μ ≤ μ' := by linarith [(abs_sub_le_iff.mp hdiff_abs).2]
      have h2 : (2 / 3 : ℚ) * μ ≤ μ - (ζ / 3) * μ := by nlinarith [hζ1, hμ_nonneg]
      have h3 : (1 / 2 : ℚ) * (1 / (2 : ℚ) ^ k₀) ≤ (2 / 3 : ℚ) * (1 / (2 : ℚ) ^ k₀) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      nlinarith [hμ_ge]
    have hμ'_pos : 0 < μ' := lt_of_lt_of_le (by positivity) hμ'_ge
    have hsamp := pairwiseUniform_sampling_lemma (mntHash_isPairwiseUniform q ℓ) f'
      (fun y => hf01 (Gsb y)) (by positivity : 0 < ζ / 3) hμ'_pos
    have hprob_le : 1 / ((2 : ℚ) ^ q * (ζ / 3) ^ 2 * μ') ≤ ζ := by
      have h2q : 18 / ζ ^ 3 ≤ (2 : ℚ) ^ (q - k₀) := by
        have hqk : q - k₀ = Nat.clog 2 (Nat.ceil (18 / ζ ^ 3)) := by dsimp only [q, genFamilyQ]; omega
        exact le_trans (Nat.le_ceil _) (by rw [hqk]; exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _)
      have hden9 : 9 / ζ ≤ (2 : ℚ) ^ q * ζ ^ 2 * μ' := by
        have h1 : (1 / 2 : ℚ) * (2 : ℚ) ^ (q - k₀) ≤ (2 : ℚ) ^ q * μ' := by
          calc (1 / 2 : ℚ) * (2 : ℚ) ^ (q - k₀)
              = (2 : ℚ) ^ q * ((1 / 2 : ℚ) * (1 / (2 : ℚ) ^ k₀)) := by
                conv_rhs => rw [show q = (q - k₀) + k₀ by dsimp only [q, genFamilyQ]; omega, pow_add]
                field_simp [(by positivity : (2 : ℚ) ^ k₀ ≠ 0)]
            _ ≤ (2 : ℚ) ^ q * μ' := mul_le_mul_of_nonneg_left hμ'_ge (by positivity)
        calc 9 / ζ = ((1 / 2 : ℚ) * (18 / ζ ^ 3)) * ζ ^ 2 := by field_simp [ne_of_gt hζ0]; ring
          _ ≤ ((1 / 2 : ℚ) * (2 : ℚ) ^ (q - k₀)) * ζ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2q (by norm_num)) (sq_nonneg ζ)
          _ ≤ (2 : ℚ) ^ q * ζ ^ 2 * μ' := by
              nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ζ)]
      rw [show 1 / ((2 : ℚ) ^ q * (ζ / 3) ^ 2 * μ') = 9 / ((2 : ℚ) ^ q * ζ ^ 2 * μ') by ring,
        div_le_iff₀ (by positivity)]
      calc (9 : ℚ) = ζ * (9 / ζ) := by field_simp [ne_of_gt hζ0]
        _ ≤ ζ * ((2 : ℚ) ^ q * ζ ^ 2 * μ') := mul_le_mul_of_nonneg_left hden9 (le_of_lt hζ0)
    have hbad_mono : probEvent H (fun hSeed => decide (ζ * μ <
          |expect (unifDist (Fin q → Bool)) (fun x => f (genFamily n k₀ ζ hSeed x)) - μ|)) ≤
        probEvent H (fun hSeed => decide ((ζ / 3) * μ' ≤
          |expect (unifDist (Fin q → Bool)) (fun x => f' (mntHash q ℓ hSeed x)) - μ'|)) := by
      refine probEvent_mono H fun hSeed hstrict => ?_
      rw [decide_eq_true_eq] at hstrict ⊢; by_contra hlt; rw [not_le] at hlt
      have hμ'_le : μ' ≤ (1 + ζ / 3) * μ := by linarith [(abs_sub_le_iff.mp hdiff_abs).1]
      have htri : |expect (unifDist (Fin q → Bool)) (fun x => f (genFamily n k₀ ζ hSeed x)) - μ| ≤
          |expect (unifDist (Fin q → Bool)) (fun x => f' (mntHash q ℓ hSeed x)) - μ'| + |μ' - μ| := by
        change |expect (unifDist (Fin q → Bool)) (fun x => f' (mntHash q ℓ hSeed x)) - μ| ≤ _
        simpa [sub_add_sub_cancel] using abs_add_le
          (expect (unifDist (Fin q → Bool)) (fun x => f' (mntHash q ℓ hSeed x)) - μ') (μ' - μ)
      have h43 : (ζ / 3) * μ' ≤ (ζ / 3) * ((4 / 3 : ℚ) * μ) :=
        mul_le_mul_of_nonneg_left (by nlinarith [hμ'_le, hζ1, hμ_nonneg]) (by positivity)
      have h79 : (ζ / 3) * ((4 / 3 : ℚ) * μ) + (ζ / 3) * μ ≤ ζ * μ := by
        nlinarith [mul_nonneg (le_of_lt hζ0) hμ_nonneg]
      linarith
    have hcomp := probEvent_not_eq H (fun hSeed => decide
      (|expect (unifDist (Fin q → Bool)) (fun x => f (genFamily n k₀ ζ hSeed x)) - μ| ≤ ζ * μ))
    have hnot_eq : (fun hSeed => !(decide
        (|expect (unifDist (Fin q → Bool)) (fun x => f (genFamily n k₀ ζ hSeed x)) - μ| ≤ ζ * μ))) =
        fun hSeed => decide (ζ * μ <
          |expect (unifDist (Fin q → Bool)) (fun x => f (genFamily n k₀ ζ hSeed x)) - μ|) := by
      funext hSeed
      by_cases h : |expect (unifDist (Fin q → Bool))
          (fun x => f (genFamily n k₀ ζ hSeed x)) - μ| ≤ ζ * μ
      · simp [h, not_lt_of_ge h]
      · simp [h, lt_of_not_ge h]
    rw [hnot_eq] at hcomp
    change probEvent (unifDist (Fin (genFamilyIndexSeedLen n k₀ ζ) → Bool))
        (fun s => decide ((ζ / 3) * μ' ≤
          |expect (unifDist (Fin q → Bool)) (fun x => f' (mntHash q ℓ s x)) - μ'|)) ≤
      1 / ((2 : ℚ) ^ q * (ζ / 3) ^ 2 * μ') at hsamp
    linarith

end BalancedPartitionAndFamily

end PNP.HL25ProbablyUniformPRGCore

