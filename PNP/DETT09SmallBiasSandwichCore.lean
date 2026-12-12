/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.HL25ProbablyUniformPRGCore
import PNP.RZ21FarkasAmortizedDualityTheorem

/-!
# Fourier-`L₁` Sandwiching, LP Duality Converse, & Computable Cyclotomic AGHP Generator (`DETT09`)

Core rational Fourier-`L₁` sandwiching, separated linear-programming duality converse, and
computable small-bias generator infrastructure for Anindya De, Omid Etesami, Luca Trevisan, and
Madhur Tulsiani, *"Improved Pseudorandom Generators for Depth 2 Circuits"*, *ECCC TR09-141*
(`https://eccc.weizmann.ac.il/report/2009/141/`) / *RANDOM 2010*, LNCS 6302, pp. 504–517
(`doi:10.1007/978-3-642-15369-3_38`):

1. **Fourier-`L₁` Algebra & Sandwiching (`Proposition 2.6`, `Section 1`):**
   - General submultiplicativity `fourierL1_mul_le`, subtraction/sum/squaring bounds, and exact
     one-sided and two-sided sandwich fooling (`dett09_prop2_6_sandwich_fooling`,
     `dett09_prop2_6_unified_sandwich_fooling`) directly atop
     `GMRTV12PseudorandomRestrictCore.epsBiased_expect_sub_le`.
2. **Repaired Separated LP-Duality Converse (`Proposition 2.7`, `[DETT09-E5]`, `Section 2`):**
   - Invokes `RZ21FarkasAmortizedDualityTheorem.strong_lp_duality_rat` directly on the exact
     `ε`-biased distribution primal LP to prove the exact separated one-sided equivalence
     `dett09_prop2_6_2_7_sandwich_iff` (`δ_l + ε * L₁^{≠∅}(f_l) ≤ ε'` and
     `δ_u + ε * L₁^{≠∅}(f_u) ≤ ε'`) and the `2 * ε'` unified bound.
   - Proves the `[DETT09-E5]` `AND_2` refutation at `ε = 1/3, ε' = 1/4`
     (`dett09_e5_and2_shared_sandwich_refutation`): independent optimal duals `f_l ≡ 0` and
     `f_u = AND_2` satisfy both separated bounds at `1/4`, yet their naive shared max yields
     `1/4 + (1/3) * (3/4) = 1/2 > 1/4`.
3. **100% Computable Cyclotomic AGHP Powering PRG (`Proposition 2.3`, `Section 3`):**
   - Proves `2` is a primitive root modulo `3 ^ (r + 1)` for every `r : Nat`
     (`two_primitive_root_mod_three_pow`) and deduces that the cyclotomic trinomial
     `Φ_{3^{r+1}}(x) = x ^ (2 * 3 ^ r) + x ^ (3 ^ r) + 1` is irreducible over `ZMod 2` for all `r`
     (`cyclotomicPhi_irreducible`).
   - Implements a 100% computable `𝔽_2[x] / (Φ_{3^{r+1}}(x))` arithmetic engine (`CycElem`,
     `cycAdd`, `cycMulX`, `cycMul`, `cycPow`, `cycDot`) and `cyclotomicAGHPGen r n` with seed
     length `4 * 3 ^ r ≤ max 4 (6 * d)`, proved exact bias `≤ (n - 1) / 2 ^ (2 * 3 ^ r)`
     (`cyclotomicAGHPGen_isEpsBiased`), explicit polynomial bit-operation accounting
     (`cyclotomicAGHPBitOps_le`), and kernel-checked `r = 1` (`𝔽_{64}`) witnesses.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DETT09SmallBiasSandwichCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.GMRTV12PseudorandomRestrictCore
open PNP.HL25ProbablyUniformPRGCore
open PNP.RZ21FarkasAmortizedDualityTheorem

/-- Unambiguous alias for rational finite probability distributions. -/
abbrev QDist (α : Type) [Fintype α] := PNP.NisanZuckermanExtractorCore.Dist α

/-! ## Section 1: Fourier-`L₁` Algebra and Sandwiching (`Proposition 2.6`) -/

section FourierAlgebraAndSandwich

/-- Involution property of `symmDiff` on `Finset`. -/
private theorem symmDiff_cancel_right {α : Type} [DecidableEq α] (S T : Finset α) :
    symmDiff (symmDiff S T) T = S := by
  ext i
  simp only [Finset.mem_symmDiff]
  tauto

/-- Exact Fourier convolution identity:
`(f · g)^(S) = ∑_{T ⊆ Fin n} f̂(T) * ĝ(S ∆ T)`. -/
theorem fourierCoeff_mul {n : Nat} (f g : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x * g x) S =
      ∑ T : Finset (Fin n), fourierCoeff f T * fourierCoeff g (symmDiff S T) := by
  have h1 : ∀ x : Fin n → Bool,
      f x * g x * chi S x =
        ∑ T : Finset (Fin n), ∑ U : Finset (Fin n),
          (fourierCoeff f T * fourierCoeff g U) * (chi T x * chi U x * chi S x) := by
    intro x
    conv_lhs => rw [fourier_inversion f x, fourier_inversion g x]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ => by ring
  conv_lhs => unfold fourierCoeff
  have hexp :
      expect (unifDist (Fin n → Bool)) (fun x => f x * g x * chi S x) =
        ∑ T : Finset (Fin n), ∑ U : Finset (Fin n),
          (fourierCoeff f T * fourierCoeff g U) *
            expect (unifDist (Fin n → Bool)) (fun x => chi T x * chi U x * chi S x) := by
    unfold expect
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hexp]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hterm : ∀ U : Finset (Fin n),
      (fourierCoeff f T * fourierCoeff g U) *
          expect (unifDist (Fin n → Bool)) (fun x => chi T x * chi U x * chi S x) =
        if U = symmDiff S T then fourierCoeff f T * fourierCoeff g (symmDiff S T) else 0 := by
    intro U
    have hchi : (fun x : Fin n → Bool => chi T x * chi U x * chi S x) =
        fun x => chi U x * chi (symmDiff S T) x := by
      funext x
      rw [← chi_mul_chi S T x]
      ring
    rw [hchi, expect_unif_chi_mul]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hterm]
  simp [Finset.sum_ite_eq]

/-- General submultiplicativity of Fourier `L₁` norm:
`fourierL1 (f * g) ≤ fourierL1 f * fourierL1 g` for arbitrary `f, g : (Fin n → Bool) → ℚ`. -/
theorem fourierL1_mul_le {n : Nat} (f g : (Fin n → Bool) → ℚ) :
    fourierL1 (fun x => f x * g x) ≤ fourierL1 f * fourierL1 g := by
  unfold fourierL1
  calc
    ∑ S : Finset (Fin n), |fourierCoeff (fun x => f x * g x) S|
        = ∑ S : Finset (Fin n),
            |∑ T : Finset (Fin n), fourierCoeff f T * fourierCoeff g (symmDiff S T)| := by
          refine Finset.sum_congr rfl fun S _ => by rw [fourierCoeff_mul]
    _ ≤ ∑ S : Finset (Fin n),
          ∑ T : Finset (Fin n), |fourierCoeff f T * fourierCoeff g (symmDiff S T)| :=
          Finset.sum_le_sum fun S _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ T : Finset (Fin n),
          |fourierCoeff f T| * ∑ S : Finset (Fin n), |fourierCoeff g (symmDiff S T)| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => abs_mul _ _
    _ = ∑ T : Finset (Fin n), |fourierCoeff f T| * ∑ U : Finset (Fin n), |fourierCoeff g U| := by
          refine Finset.sum_congr rfl fun T _ => congrArg (|fourierCoeff f T| * ·) ?_
          refine Finset.sum_bij (fun S _ => symmDiff S T)
            (fun _ _ => Finset.mem_univ _)
            (fun S₁ _ S₂ _ h => by
              have h' := congrArg (fun X => symmDiff X T) h
              simpa [symmDiff_cancel_right] using h')
            (fun U _ => ⟨symmDiff U T, Finset.mem_univ _, symmDiff_cancel_right U T⟩)
            (fun _ _ => rfl)
    _ = (∑ T : Finset (Fin n), |fourierCoeff f T|) *
          (∑ U : Finset (Fin n), |fourierCoeff g U|) := by
          rw [← Finset.sum_mul]

/-- Negation invariance of `fourierCoeff`. -/
theorem fourierCoeff_neg {n : Nat} (f : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => -f x) S = -fourierCoeff f S := by
  have h : (fun x : Fin n → Bool => -f x) = fun x => (-1 : ℚ) * f x := by funext x; ring
  rw [h, fourierCoeff_smul]; ring

/-- Subtraction linearity of `fourierCoeff`. -/
theorem fourierCoeff_sub {n : Nat} (f g : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x - g x) S = fourierCoeff f S - fourierCoeff g S := by
  have h : (fun x : Fin n → Bool => f x - g x) = fun x => f x + -g x := by funext x; ring
  rw [h, fourierCoeff_add, fourierCoeff_neg]; ring

/-- Negation invariance of `fourierL1`. -/
theorem fourierL1_neg {n : Nat} (f : (Fin n → Bool) → ℚ) :
    fourierL1 (fun x => -f x) = fourierL1 f := by
  unfold fourierL1
  exact Finset.sum_congr rfl fun S _ => by rw [fourierCoeff_neg, abs_neg]

/-- Negation invariance of `fourierL1NonEmpty`. -/
theorem fourierL1NonEmpty_neg {n : Nat} (f : (Fin n → Bool) → ℚ) :
    fourierL1NonEmpty (fun x => -f x) = fourierL1NonEmpty f := by
  unfold fourierL1NonEmpty
  exact Finset.sum_congr rfl fun S _ => by rw [fourierCoeff_neg, abs_neg]

/-- Triangle inequality for `fourierL1` under subtraction. -/
theorem fourierL1_sub_le {n : Nat} (f g : (Fin n → Bool) → ℚ) :
    fourierL1 (fun x => f x - g x) ≤ fourierL1 f + fourierL1 g := by
  have h : (fun x : Fin n → Bool => f x - g x) = fun x => f x + -g x := by funext x; ring
  rw [h]
  exact (fourierL1_add_le f (fun x => -g x)).trans (by rw [fourierL1_neg])

/-- Squaring bound `fourierL1 (f^2) ≤ (fourierL1 f)^2`. -/
theorem fourierL1_sq_le {n : Nat} (f : (Fin n → Bool) → ℚ) :
    fourierL1 (fun x => f x ^ 2) ≤ fourierL1 f ^ 2 := by
  have h : (fun x : Fin n → Bool => f x ^ 2) = fun x => f x * f x := by funext x; ring
  rw [h, sq]
  exact fourierL1_mul_le f f

/-- Finite sum triangle inequality for `fourierL1`. -/
theorem fourierL1_finset_sum_le {n : Nat} {ι : Type} (s : Finset ι)
    (F : ι → (Fin n → Bool) → ℚ) :
    fourierL1 (fun x => ∑ i ∈ s, F i x) ≤ ∑ i ∈ s, fourierL1 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact le_of_eq (by rw [fourierL1_const]; simp)
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (fourierL1_add_le (F a) (fun x => ∑ i ∈ s, F i x)).trans (add_le_add le_rfl ih)

/-- Fourier coefficient of a parity character `chi T` is `1` at `S = T` and `0` otherwise. -/
theorem fourierCoeff_chi {n : Nat} (T S : Finset (Fin n)) :
    fourierCoeff (chi T) S = if T = S then 1 else 0 :=
  expect_unif_chi_mul T S

/-- Fourier coefficient of a linear combination of parity characters recovers `α S`. -/
theorem fourierCoeff_sum_chi {n : Nat} (α : Finset (Fin n) → ℚ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => ∑ T : Finset (Fin n), α T * chi T x) S = α S := by
  unfold fourierCoeff expect
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ T : Finset (Fin n),
      (∑ x : Fin n → Bool, (unifDist (Fin n → Bool)).p x * (α T * chi T x * chi S x)) =
        if T = S then α S else 0 := by
    intro T
    have hlin :
        (∑ x : Fin n → Bool, (unifDist (Fin n → Bool)).p x * (α T * chi T x * chi S x)) =
          α T * expect (unifDist (Fin n → Bool)) (fun x => chi T x * chi S x) := by
      unfold expect; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hlin, expect_unif_chi_mul]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hterm]
  simp [Finset.sum_ite_eq]

/-- `fourierL1 (chi S) = 1`. -/
theorem fourierL1_chi {n : Nat} (S : Finset (Fin n)) :
    fourierL1 (chi S) = 1 := by
  unfold fourierL1
  have h : ∀ T : Finset (Fin n), |fourierCoeff (chi S) T| = if T = S then 1 else 0 := by
    intro T
    rw [fourierCoeff_chi]
    by_cases hTS : S = T
    · subst hTS; simp
    · simp [hTS, Ne.symm hTS]
  simp_rw [h]
  simp [Finset.sum_ite_eq']

/-- Rational fooling predicate: `D` fools `f : (Fin n → Bool) → ℚ` within error `δ`. -/
def Fools {n : Nat} (D : QDist (Fin n → Bool)) (f : (Fin n → Bool) → ℚ) (δ : ℚ) : Prop :=
  |expect D f - expect (unifDist (Fin n → Bool)) f| ≤ δ

/-- **DETT09 Proposition 2.6 (Separated One-Sided Fourier-`L₁` Sandwich Fooling):**
If `f_l ≤ f ≤ f_u` pointwise and `D` is `ε`-biased, then `𝔼_U[f] - 𝔼_D[f]` is bounded by
`𝔼_U[f - f_l] + ε * L₁^{≠∅}(f_l)` and `𝔼_D[f] - 𝔼_U[f]` is bounded by
`𝔼_U[f_u - f] + ε * L₁^{≠∅}(f_u)`. -/
theorem dett09_prop2_6_sandwich_fooling {n : Nat} {D : QDist (Fin n → Bool)} {ε : ℚ}
    (hD : IsEpsBiased D ε) {f f_l f_u : (Fin n → Bool) → ℚ}
    (hlo : ∀ x, f_l x ≤ f x) (hhi : ∀ x, f x ≤ f_u x) :
    expect (unifDist (Fin n → Bool)) f - expect D f ≤
      expect (unifDist (Fin n → Bool)) (fun x => f x - f_l x) + ε * fourierL1NonEmpty f_l ∧
    expect D f - expect (unifDist (Fin n → Bool)) f ≤
      expect (unifDist (Fin n → Bool)) (fun x => f_u x - f x) + ε * fourierL1NonEmpty f_u := by
  have hfl := abs_le.mp (epsBiased_expect_sub_le hD f_l)
  have hfu := abs_le.mp (epsBiased_expect_sub_le hD f_u)
  have hDlo : expect D f_l ≤ expect D f := expect_le_expect_rat D hlo
  have hDhi : expect D f ≤ expect D f_u := expect_le_expect_rat D hhi
  have hsub_l := expect_sub_rat (unifDist (Fin n → Bool)) f f_l
  have hsub_u := expect_sub_rat (unifDist (Fin n → Bool)) f_u f
  constructor <;> linarith

/-- **DETT09 Proposition 2.6 (Two-Sided Unified Corollary):**
If `f_l ≤ f ≤ f_u` with `𝔼_U[f - f_l] ≤ δ`, `𝔼_U[f_u - f] ≤ δ`, and
`fourierL1 f_l ≤ L`, `fourierL1 f_u ≤ L`, then every `ε`-biased distribution (`0 ≤ ε`) fools `f`
within `δ + ε * L`. -/
theorem dett09_prop2_6_unified_sandwich_fooling {n : Nat} {D : QDist (Fin n → Bool)}
    {ε δ L : ℚ} (hD : IsEpsBiased D ε) (hε : 0 ≤ ε)
    {f f_l f_u : (Fin n → Bool) → ℚ}
    (hlo : ∀ x, f_l x ≤ f x) (hhi : ∀ x, f x ≤ f_u x)
    (hδl : expect (unifDist (Fin n → Bool)) (fun x => f x - f_l x) ≤ δ)
    (hδu : expect (unifDist (Fin n → Bool)) (fun x => f_u x - f x) ≤ δ)
    (hLl : fourierL1 f_l ≤ L) (hLu : fourierL1 f_u ≤ L) :
    Fools D f (δ + ε * L) := by
  obtain ⟨h1, h2⟩ := dett09_prop2_6_sandwich_fooling hD hlo hhi
  have hl1 : ε * fourierL1NonEmpty f_l ≤ ε * L :=
    mul_le_mul_of_nonneg_left ((fourierL1NonEmpty_le_fourierL1 f_l).trans hLl) hε
  have hl2 : ε * fourierL1NonEmpty f_u ≤ ε * L :=
    mul_le_mul_of_nonneg_left ((fourierL1NonEmpty_le_fourierL1 f_u).trans hLu) hε
  unfold Fools; rw [abs_le]; constructor <;> linarith

end FourierAlgebraAndSandwich

/-! ## Section 2: Repaired Separated LP-Duality Converse (`Proposition 2.7`, `[DETT09-E5]`) -/

section LPDualityConverse

/-- Equivalence splitting `Fin (2 + 2 * N)` into two normalization rows plus positive/negative
parity-bias rows indexed by `Fin N`. -/
private def lpRowEquiv (N : Nat) : Fin (2 + 2 * N) ≃ (Fin 2 ⊕ (Fin N ⊕ Fin N)) where
  toFun i :=
    if h0 : i.1 < 2 then Sum.inl ⟨i.1, h0⟩
    else if h1 : i.1 < 2 + N then Sum.inr (Sum.inl ⟨i.1 - 2, by omega⟩)
    else Sum.inr (Sum.inr ⟨i.1 - 2 - N, by omega⟩)
  invFun s :=
    match s with
    | Sum.inl ⟨0, _⟩ => ⟨0, by omega⟩
    | Sum.inl ⟨1, _⟩ => ⟨1, by omega⟩
    | Sum.inr (Sum.inl k) => ⟨2 + k.1, by omega⟩
    | Sum.inr (Sum.inr k) => ⟨2 + N + k.1, by omega⟩
  left_inv i := by
    by_cases h0 : i.1 < 2
    · simp only [h0, ↓reduceDIte]
      have hi : i.1 = 0 ∨ i.1 = 1 := by omega
      rcases hi with h | h <;> ext <;> simp [h]
    · by_cases h1 : i.1 < 2 + N
      · simp only [h0, h1, ↓reduceDIte]; ext; dsimp; omega
      · simp only [h0, h1, ↓reduceDIte]; ext; dsimp; omega
  right_inv s := by
    rcases s with ⟨a, ha⟩ | (k | k)
    · have ha' : a = 0 ∨ a = 1 := by omega
      rcases ha' with rfl | rfl <;> simp
    · have h1 : ¬ (2 + k.1 < 2) := by omega
      have h2 : 2 + k.1 < 2 + N := by omega
      simp only [h1, h2, ↓reduceDIte]; congr 2; ext; dsimp; omega
    · have h1 : ¬ (2 + N + k.1 < 2) := by omega
      have h2 : ¬ (2 + N + k.1 < 2 + N) := by omega
      simp only [h1, h2, ↓reduceDIte]; congr 2; ext; dsimp; omega

private theorem abs_sub_le_add_of_nonneg {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ a + b :=
  abs_le.mpr ⟨by linarith, by linarith⟩

/-- Upper-side LP duality lemma over `ℚ`: if `0 ≤ ε` and every `ε`-biased distribution `D` on
`Fin n → Bool` satisfies `𝔼_D[f] ≤ M`, then there exists an upper approximator `f_u ≥ f` with
`𝔼_U[f_u] + ε * fourierL1NonEmpty f_u ≤ M`. -/
theorem exists_upper_sandwich_of_epsBiased_ub {n : Nat} (f : (Fin n → Bool) → ℚ)
    {ε M : ℚ} (hε : 0 ≤ ε)
    (hub : ∀ D : QDist (Fin n → Bool), IsEpsBiased D ε → expect D f ≤ M) :
    ∃ f_u : (Fin n → Bool) → ℚ,
      (∀ x, f x ≤ f_u x) ∧
      expect (unifDist (Fin n → Bool)) f_u + ε * fourierL1NonEmpty f_u ≤ M := by
  classical
  let N : Nat := Fintype.card (Fin n → Bool)
  let eX : Fin N ≃ (Fin n → Bool) := (Fintype.equivFin (Fin n → Bool)).symm
  have hcardS : Fintype.card (Finset (Fin n)) = N := by
    simp [N, Fintype.card_pi, Fintype.card_bool]
  let eS : Fin N ≃ Finset (Fin n) := (Fintype.equivFinOfCardEq hcardS).symm
  let eR := lpRowEquiv N
  let A : Fin (2 + 2 * N) → Fin N → ℚ := fun i j =>
    match eR i with
    | Sum.inl ⟨0, _⟩ => 1
    | Sum.inl ⟨1, _⟩ => -1
    | Sum.inr (Sum.inl k) => if eS k = ∅ then 0 else chi (eS k) (eX j)
    | Sum.inr (Sum.inr k) => if eS k = ∅ then 0 else -chi (eS k) (eX j)
  let b : Fin (2 + 2 * N) → ℚ := fun i =>
    match eR i with
    | Sum.inl ⟨0, _⟩ => 1
    | Sum.inl ⟨1, _⟩ => -1
    | Sum.inr (Sum.inl k) => if eS k = ∅ then 0 else ε
    | Sum.inr (Sum.inr k) => if eS k = ∅ then 0 else ε
  let c : Fin N → ℚ := fun j => f (eX j)
  -- Primal feasibility witnessed by `unifDist`.
  have hp : ∃ x₀ : Fin N → ℚ, IsPrimalFeasible A b x₀ := by
    let x₀ : Fin N → ℚ := fun j => (unifDist (Fin n → Bool)).p (eX j)
    have hsum1 : ∑ j : Fin N, x₀ j = 1 := by
      have h := Fintype.sum_equiv eX x₀ (unifDist (Fin n → Bool)).p (fun _ => rfl)
      rw [h, (unifDist (Fin n → Bool)).sum_one]
    refine ⟨x₀, fun j => (unifDist (Fin n → Bool)).nonneg (eX j), fun i => ?_⟩
    dsimp only [A, b]
    cases hri : eR i with
    | inl r =>
        fin_cases r
        · simp [hsum1]
        · simp [Finset.sum_neg_distrib, hsum1]
    | inr s =>
        cases s with
        | inl k =>
            by_cases hk : eS k = ∅
            · simp [hk]
            · simp only [hk, ↓reduceIte]
              have hsum : ∑ j : Fin N, chi (eS k) (eX j) * x₀ j =
                  expect (unifDist (Fin n → Bool)) (chi (eS k)) := by
                unfold expect
                exact Fintype.sum_equiv eX _ _ (fun j => mul_comm _ _)
              rw [hsum, expect_unif_chi]; simp [hk, hε]
        | inr k =>
            by_cases hk : eS k = ∅
            · simp [hk]
            · simp only [hk, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
              have hsum : ∑ j : Fin N, chi (eS k) (eX j) * x₀ j =
                  expect (unifDist (Fin n → Bool)) (chi (eS k)) := by
                unfold expect
                exact Fintype.sum_equiv eX _ _ (fun j => mul_comm _ _)
              rw [hsum, expect_unif_chi]; simp [hk, hε]
  -- Dual feasibility witnessed by putting `∑_j |c j|` on row `0`.
  have hd : ∃ y₀ : Fin (2 + 2 * N) → ℚ, IsDualFeasible A c y₀ := by
    let B : ℚ := ∑ j : Fin N, |c j|
    let r0 : Fin (2 + 2 * N) := eR.symm (Sum.inl 0)
    let y₀ : Fin (2 + 2 * N) → ℚ := fun i => if i = r0 then B else 0
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨y₀, fun i => by dsimp only [y₀]; split_ifs; exact hB_nn; exact le_rfl, fun j => ?_⟩
    have hsum : ∑ i : Fin (2 + 2 * N), A i j * y₀ i = B := by
      rw [Finset.sum_eq_single r0]
      · simp [A, y₀, r0]
      · intro i _ hne; simp [y₀, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    exact (le_abs_self (c j)).trans
      (Finset.single_le_sum (fun k _ => abs_nonneg (c k)) (Finset.mem_univ j))
  obtain ⟨x, y, hx, hy, heq⟩ := strong_lp_duality_rat A b c hp hd
  -- Reconstruct the `ε`-biased distribution `D` from optimal primal `x`.
  have hx_sum : ∑ j : Fin N, x j = 1 := by
    have h0 := hx.2 (eR.symm (Sum.inl 0))
    have h1 := hx.2 (eR.symm (Sum.inl 1))
    simp only [A, b, Equiv.apply_symm_apply, one_mul, neg_mul, Finset.sum_neg_distrib] at h0 h1
    linarith
  let D : QDist (Fin n → Bool) :=
    { p := fun z => x (eX.symm z)
      nonneg := fun z => hx.1 (eX.symm z)
      sum_one := by
        rw [Fintype.sum_equiv eX.symm (fun z => x (eX.symm z)) x (fun _ => rfl), hx_sum] }
  have hD_bias : IsEpsBiased D ε := by
    intro S hS
    let k : Fin N := eS.symm S
    have hpos := hx.2 (eR.symm (Sum.inr (Sum.inl k)))
    have hneg := hx.2 (eR.symm (Sum.inr (Sum.inr k)))
    simp only [A, b, Equiv.apply_symm_apply, k, hS, ↓reduceIte, neg_mul,
      Finset.sum_neg_distrib] at hpos hneg
    have hexpD : expect D (chi S) = ∑ j : Fin N, chi S (eX j) * x j := by
      unfold expect
      exact (Fintype.sum_equiv eX (fun j => chi S (eX j) * x j)
        (fun z => D.p z * chi S z) (fun j => by simp [D, mul_comm])).symm
    rw [hexpD, abs_le]; constructor <;> linarith
  have hprimal_ub : lpDot c x ≤ M := by
    have hdot : lpDot c x = expect D f :=
      Fintype.sum_equiv eX (fun j => c j * x j) (fun z => D.p z * f z)
        (fun j => by simp [c, D, mul_comm])
    rw [hdot]; exact hub D hD_bias
  have hsplit : ∀ g : Fin (2 + 2 * N) → ℚ,
      ∑ i : Fin (2 + 2 * N), g i =
        g (eR.symm (Sum.inl 0)) + g (eR.symm (Sum.inl 1)) +
          ∑ k : Fin N, (g (eR.symm (Sum.inr (Sum.inl k))) + g (eR.symm (Sum.inr (Sum.inr k)))) := by
    intro g
    rw [Fintype.sum_equiv eR g (fun s => g (eR.symm s)) (fun i => by simp)]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two, Finset.sum_add_distrib]
  -- Decode dual vector `y` into Fourier coefficients `α` of `f_u`.
  let y0 : ℚ := y (eR.symm (Sum.inl 0))
  let y1 : ℚ := y (eR.symm (Sum.inl 1))
  let yp (k : Fin N) : ℚ := y (eR.symm (Sum.inr (Sum.inl k)))
  let yn (k : Fin N) : ℚ := y (eR.symm (Sum.inr (Sum.inr k)))
  let α : Finset (Fin n) → ℚ := fun S =>
    if S = ∅ then y0 - y1 else yp (eS.symm S) - yn (eS.symm S)
  let f_u : (Fin n → Bool) → ℚ := fun z => ∑ S : Finset (Fin n), α S * chi S z
  have hge : ∀ z : Fin n → Bool, f z ≤ f_u z := by
    intro z
    have hdual := hy.2 (eX.symm z)
    rw [hsplit (fun i => A i (eX.symm z) * y i)] at hdual
    have h01 : A (eR.symm (Sum.inl 0)) (eX.symm z) * y0 +
        A (eR.symm (Sum.inl 1)) (eX.symm z) * y1 = (y0 - y1) * chi ∅ z := by
      simp [A, chi_empty]; ring
    have hrest :
        ∑ k : Fin N, (A (eR.symm (Sum.inr (Sum.inl k))) (eX.symm z) * yp k +
            A (eR.symm (Sum.inr (Sum.inr k))) (eX.symm z) * yn k) =
          ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), α S * chi S z := by
      have hrew : ∀ k : Fin N,
          A (eR.symm (Sum.inr (Sum.inl k))) (eX.symm z) * yp k +
            A (eR.symm (Sum.inr (Sum.inr k))) (eX.symm z) * yn k =
            if eS k = ∅ then 0 else α (eS k) * chi (eS k) z := by
        intro k
        simp only [A, Equiv.apply_symm_apply]
        by_cases hk : eS k = ∅
        · simp [hk]
        · simp only [hk, ↓reduceIte, α, Equiv.symm_apply_apply]; ring
      simp_rw [hrew]
      rw [Fintype.sum_equiv eS _ (fun S => if S = ∅ then 0 else α S * chi S z) (fun _ => rfl)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun S hS => by simp [(Finset.mem_erase.mp hS).1]
    have hfu_eq : f_u z = (y0 - y1) * chi ∅ z +
        ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), α S * chi S z := by
      unfold f_u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
      simp [α]
    have hcj : c (eX.symm z) = f z := by simp [c]
    rw [hcj] at hdual
    change f z ≤ A (eR.symm (Sum.inl 0)) (eX.symm z) * y0 +
        A (eR.symm (Sum.inl 1)) (eX.symm z) * y1 +
        ∑ k : Fin N, (A (eR.symm (Sum.inr (Sum.inl k))) (eX.symm z) * yp k +
            A (eR.symm (Sum.inr (Sum.inr k))) (eX.symm z) * yn k) at hdual
    rw [h01, hrest, ← hfu_eq] at hdual
    exact hdual
  have hEfu : expect (unifDist (Fin n → Bool)) f_u = y0 - y1 := by
    rw [← fourierCoeff_empty, fourierCoeff_sum_chi]; simp [α]
  have hL1fu : ε * fourierL1NonEmpty f_u ≤
      ∑ k : Fin N, (b (eR.symm (Sum.inr (Sum.inl k))) * yp k +
          b (eR.symm (Sum.inr (Sum.inr k))) * yn k) := by
    have hrew : ∀ k : Fin N,
        b (eR.symm (Sum.inr (Sum.inl k))) * yp k + b (eR.symm (Sum.inr (Sum.inr k))) * yn k =
          if eS k = ∅ then 0 else ε * (yp k + yn k) := by
      intro k; simp only [b, Equiv.apply_symm_apply]
      by_cases hk : eS k = ∅ <;> simp [hk]; ring
    simp_rw [hrew]
    rw [Fintype.sum_equiv eS _
      (fun S => if S = ∅ then 0 else ε * (yp (eS.symm S) + yn (eS.symm S))) (fun k => by simp)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    simp only [↓reduceIte, zero_add]
    unfold fourierL1NonEmpty
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    have hfc : fourierCoeff f_u S = yp (eS.symm S) - yn (eS.symm S) := by
      dsimp only [f_u]
      rw [fourierCoeff_sum_chi]
      simp only [α, hSne, ↓reduceIte]
    rw [hfc, ite_eq_right hSne]
    exact mul_le_mul_of_nonneg_left
      (abs_sub_le_add_of_nonneg
        (hy.1 (eR.symm (Sum.inr (Sum.inl (eS.symm S)))))
        (hy.1 (eR.symm (Sum.inr (Sum.inr (eS.symm S)))))) hε
  have hby : lpDot b y = (y0 - y1) +
      ∑ k : Fin N, (b (eR.symm (Sum.inr (Sum.inl k))) * yp k +
          b (eR.symm (Sum.inr (Sum.inr k))) * yn k) := by
    unfold lpDot
    rw [hsplit (fun i => b i * y i)]
    have h01 : b (eR.symm (Sum.inl 0)) * y0 + b (eR.symm (Sum.inl 1)) * y1 = y0 - y1 := by
      simp [b]; ring
    change b (eR.symm (Sum.inl 0)) * y0 + b (eR.symm (Sum.inl 1)) * y1 + _ = _
    rw [h01]
  have hfinal : expect (unifDist (Fin n → Bool)) f_u + ε * fourierL1NonEmpty f_u ≤ lpDot b y := by
    rw [hEfu, hby]
    exact add_le_add le_rfl hL1fu
  exact ⟨f_u, hge, hfinal.trans (heq ▸ hprimal_ub)⟩

/-- **DETT09 Repaired Proposition 2.7 (`[DETT09-E5]` Exact Separated LP-Duality Converse):**
If every `ε`-biased distribution (`0 ≤ ε`) fools `f` within `ε'`, then there exist rational
sandwiching functions `f_l ≤ f ≤ f_u` satisfying BOTH separated bounds
`𝔼_U[f - f_l] + ε * L₁^{≠∅}(f_l) ≤ ε'` and `𝔼_U[f_u - f] + ε * L₁^{≠∅}(f_u) ≤ ε'`. -/
theorem dett09_prop2_7_separated_lp_converse {n : Nat} (f : (Fin n → Bool) → ℚ)
    {ε ε' : ℚ} (hε : 0 ≤ ε)
    (hfool : ∀ D : QDist (Fin n → Bool), IsEpsBiased D ε → Fools D f ε') :
    ∃ f_l f_u : (Fin n → Bool) → ℚ,
      (∀ x, f_l x ≤ f x ∧ f x ≤ f_u x) ∧
      expect (unifDist (Fin n → Bool)) (fun x => f x - f_l x) + ε * fourierL1NonEmpty f_l ≤ ε' ∧
      expect (unifDist (Fin n → Bool)) (fun x => f_u x - f x) + ε * fourierL1NonEmpty f_u ≤ ε' := by
  have hub_u : ∀ D : QDist (Fin n → Bool), IsEpsBiased D ε →
      expect D f ≤ expect (unifDist (Fin n → Bool)) f + ε' := fun D hD => by
    linarith [(abs_le.mp (hfool D hD)).2]
  obtain ⟨f_u, hfu_ge, hfu_bd⟩ := exists_upper_sandwich_of_epsBiased_ub f hε hub_u
  have hub_l : ∀ D : QDist (Fin n → Bool), IsEpsBiased D ε →
      expect D (fun x => -f x) ≤ -expect (unifDist (Fin n → Bool)) f + ε' := fun D hD => by
    have h := (abs_le.mp (hfool D hD)).1
    have hneg : expect D (fun x => -f x) = -expect D f := by
      unfold expect; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  obtain ⟨h_neg, hneg_ge, hneg_bd⟩ :=
    exists_upper_sandwich_of_epsBiased_ub (fun x => -f x) hε hub_l
  let f_l : (Fin n → Bool) → ℚ := fun x => -h_neg x
  have hEl : expect (unifDist (Fin n → Bool)) f_l = -expect (unifDist (Fin n → Bool)) h_neg := by
    unfold expect f_l; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hL1l := fourierL1NonEmpty_neg h_neg
  have hsub_l := expect_sub_rat (unifDist (Fin n → Bool)) f f_l
  have hsub_u := expect_sub_rat (unifDist (Fin n → Bool)) f_u f
  refine ⟨f_l, f_u, fun x => ⟨by dsimp [f_l]; linarith [hneg_ge x], hfu_ge x⟩, ?_, ?_⟩
  · rw [hL1l]; linarith
  · linarith

/-- **Exact Bidirectional Equivalence (`Propositions 2.6 & 2.7`):**
A function `f : (Fin n → Bool) → ℚ` is fooled within `ε'` by every `ε`-biased distribution iff
it admits separated Fourier-`L₁` sandwiching approximators `(f_l, f_u)` with
`δ_l + ε * L₁^{≠∅}(f_l) ≤ ε'` and `δ_u + ε * L₁^{≠∅}(f_u) ≤ ε'`. -/
theorem dett09_prop2_6_2_7_sandwich_iff {n : Nat} (f : (Fin n → Bool) → ℚ)
    {ε ε' : ℚ} (hε : 0 ≤ ε) :
    (∀ D : QDist (Fin n → Bool), IsEpsBiased D ε → Fools D f ε') ↔
      ∃ f_l f_u : (Fin n → Bool) → ℚ,
        (∀ x, f_l x ≤ f x ∧ f x ≤ f_u x) ∧
        expect (unifDist (Fin n → Bool)) (fun x => f x - f_l x) +
          ε * fourierL1NonEmpty f_l ≤ ε' ∧
        expect (unifDist (Fin n → Bool)) (fun x => f_u x - f x) +
          ε * fourierL1NonEmpty f_u ≤ ε' := by
  constructor
  · exact dett09_prop2_7_separated_lp_converse f hε
  · rintro ⟨f_l, f_u, hsand, hl, hu⟩ D hD
    obtain ⟨h1, h2⟩ := dett09_prop2_6_sandwich_fooling hD (fun x => (hsand x).1)
      (fun x => (hsand x).2)
    unfold Fools; rw [abs_le]; constructor <;> linarith

/-- Unified shared-bound corollary of `Proposition 2.7` with exact factor `2`:
taking `δ = max δ_l δ_u` and `L = max L_l L_u` yields `δ + ε * L ≤ 2 * ε'`. -/
theorem dett09_prop2_7_unified_two_eps_cor {n : Nat} (f : (Fin n → Bool) → ℚ)
    {ε ε' : ℚ} (hε : 0 ≤ ε)
    (hfool : ∀ D : QDist (Fin n → Bool), IsEpsBiased D ε → Fools D f ε') :
    ∃ f_l f_u : (Fin n → Bool) → ℚ,
      (∀ x, f_l x ≤ f x ∧ f x ≤ f_u x) ∧
      max (expect (unifDist (Fin n → Bool)) (fun x => f x - f_l x))
          (expect (unifDist (Fin n → Bool)) (fun x => f_u x - f x)) +
        ε * max (fourierL1NonEmpty f_l) (fourierL1NonEmpty f_u) ≤ 2 * ε' := by
  obtain ⟨f_l, f_u, hsand, hl, hu⟩ := dett09_prop2_7_separated_lp_converse f hε hfool
  refine ⟨f_l, f_u, hsand, ?_⟩
  have hdl_nn : 0 ≤ expect (unifDist (Fin n → Bool)) (fun x => f x - f_l x) :=
    expect_nonneg_rat _ fun x => sub_nonneg.mpr (hsand x).1
  have hdu_nn : 0 ≤ expect (unifDist (Fin n → Bool)) (fun x => f_u x - f x) :=
    expect_nonneg_rat _ fun x => sub_nonneg.mpr (hsand x).2
  have hLl_nn : 0 ≤ fourierL1NonEmpty f_l := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hLu_nn : 0 ≤ fourierL1NonEmpty f_u := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hm1 : max (expect (unifDist (Fin n → Bool)) (fun x => f x - f_l x))
      (expect (unifDist (Fin n → Bool)) (fun x => f_u x - f x)) ≤
      expect (unifDist (Fin n → Bool)) (fun x => f x - f_l x) +
      expect (unifDist (Fin n → Bool)) (fun x => f_u x - f x) :=
    max_le (by linarith) (by linarith)
  have hm2 := mul_le_mul_of_nonneg_left
    (max_le (by linarith) (by linarith) :
      max (fourierL1NonEmpty f_l) (fourierL1NonEmpty f_u) ≤
        fourierL1NonEmpty f_l + fourierL1NonEmpty f_u) hε
  linarith

/-- Two-bit conjunction `AND_2` as a rational `{0, 1}`-valued function on `Fin 2 → Bool`. -/
def and2Q (x : Fin 2 → Bool) : ℚ :=
  if x 0 && x 1 then 1 else 0

/-- Exact 4-term Fourier expansion of `and2Q`:
`AND_2(x) = 1/4 - (1/4) χ_{0}(x) - (1/4) χ_{1}(x) + (1/4) χ_{0, 1}(x)`. -/
theorem and2Q_eq_fourier_sum (x : Fin 2 → Bool) :
    and2Q x = ∑ S : Finset (Fin 2),
      (if S = ∅ then (1 : ℚ) / 4
       else if S = {0} then -(1 : ℚ) / 4
       else if S = {1} then -(1 : ℚ) / 4
       else (1 : ℚ) / 4) * chi S x := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [huniv]
  have h1 : (∅ : Finset (Fin 2)) ∉ ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  have h2 : ({0} : Finset (Fin 2)) ∉ ({{1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  have h3 : ({1} : Finset (Fin 2)) ∉ ({{0, 1}} : Finset (Finset (Fin 2))) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  simp only [show ({0} : Finset (Fin 2)) ≠ ∅ by decide,
    show ({1} : Finset (Fin 2)) ≠ ∅ by decide, show ({0, 1} : Finset (Fin 2)) ≠ ∅ by decide,
    show ({1} : Finset (Fin 2)) ≠ {0} by decide, show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide,
    show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide, ↓reduceIte]
  have hchi01 : chi ({0, 1} : Finset (Fin 2)) x = boolSign (x 0) * boolSign (x 1) := by
    unfold chi; simp [Finset.prod_pair]
  have hchi0 : chi ({0} : Finset (Fin 2)) x = boolSign (x 0) := by unfold chi; simp
  have hchi1 : chi ({1} : Finset (Fin 2)) x = boolSign (x 1) := by unfold chi; simp
  rw [chi_empty, hchi0, hchi1, hchi01]
  unfold and2Q boolSign
  cases x 0 <;> cases x 1 <;> norm_num

/-- Exact Fourier `L₁^{≠∅}` norm and uniform expectation of `and2Q`:
`𝔼_U[AND_2] = 1/4` and `fourierL1NonEmpty and2Q = 3/4`. -/
theorem and2Q_expect_and_l1 :
    expect (unifDist (Fin 2 → Bool)) and2Q = (1 : ℚ) / 4 ∧
    fourierL1NonEmpty and2Q = (3 : ℚ) / 4 := by
  let α : Finset (Fin 2) → ℚ := fun S =>
    if S = ∅ then (1 : ℚ) / 4
    else if S = {0} then -(1 : ℚ) / 4
    else if S = {1} then -(1 : ℚ) / 4
    else (1 : ℚ) / 4
  have hfun : and2Q = fun x => ∑ S : Finset (Fin 2), α S * chi S x := funext and2Q_eq_fourier_sum
  have hcoeff : ∀ S : Finset (Fin 2), fourierCoeff and2Q S = α S := fun S => by
    rw [hfun]; exact fourierCoeff_sum_chi α S
  have hexp : expect (unifDist (Fin 2 → Bool)) and2Q = (1 : ℚ) / 4 := by
    rw [← fourierCoeff_empty, hcoeff]; simp [α]
  have hl1 : fourierL1NonEmpty and2Q = (3 : ℚ) / 4 := by
    unfold fourierL1NonEmpty
    simp_rw [hcoeff]
    have herase : (Finset.univ.erase (∅ : Finset (Fin 2))) = {{0}, {1}, {0, 1}} := by decide
    rw [herase]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      show ({0} : Finset (Fin 2)) ≠ {1} by decide, show ({0} : Finset (Fin 2)) ≠ {0, 1} by decide,
      show ({1} : Finset (Fin 2)) ≠ {0, 1} by decide, or_self, not_false_eq_true, α,
      show ({0} : Finset (Fin 2)) ≠ ∅ by decide, show ({1} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ ∅ by decide, show ({1} : Finset (Fin 2)) ≠ {0} by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide, show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide,
      ↓reduceIte]
    norm_num
  exact ⟨hexp, hl1⟩

/-- **`[DETT09-E5]` Counterexample Witness (`AND_2` at `ε = 1/3, ε' = 1/4`):**
Every `(1/3)`-biased distribution on `{0, 1}^2` fools `AND_2` within `1/4`; the independent
optimal LP duals `f_l ≡ 0` (`δ_l = 1/4, L_l = 0`) and `f_u = AND_2` (`δ_u = 0, L_u = 3/4`)
each achieve exact `1/4 ≤ ε'`, yet taking their shared max produces
`max δ_l δ_u + (1/3) * max L_l L_u = 1/2 > 1/4`. -/
theorem dett09_e5_and2_shared_sandwich_refutation :
    (∀ D : QDist (Fin 2 → Bool), IsEpsBiased D ((1 : ℚ) / 3) → Fools D and2Q ((1 : ℚ) / 4)) ∧
    let f_l : (Fin 2 → Bool) → ℚ := fun _ => 0
    let f_u : (Fin 2 → Bool) → ℚ := and2Q
    let δ_l := expect (unifDist (Fin 2 → Bool)) (fun x => and2Q x - f_l x)
    let δ_u := expect (unifDist (Fin 2 → Bool)) (fun x => f_u x - and2Q x)
    let L_l := fourierL1NonEmpty f_l
    let L_u := fourierL1NonEmpty f_u
    (∀ x, f_l x ≤ and2Q x ∧ and2Q x ≤ f_u x) ∧
    δ_l + ((1 : ℚ) / 3) * L_l = (1 : ℚ) / 4 ∧
    δ_u + ((1 : ℚ) / 3) * L_u = (1 : ℚ) / 4 ∧
    max δ_l δ_u + ((1 : ℚ) / 3) * max L_l L_u = (1 : ℚ) / 2 ∧
    (1 : ℚ) / 4 < max δ_l δ_u + ((1 : ℚ) / 3) * max L_l L_u := by
  obtain ⟨hE, hL1⟩ := and2Q_expect_and_l1
  have hfl_l1 : fourierL1NonEmpty (fun _ : Fin 2 → Bool => (0 : ℚ)) = 0 := by
    have hle := fourierL1NonEmpty_le_fourierL1 (fun _ : Fin 2 → Bool => (0 : ℚ))
    rw [fourierL1_const, abs_zero] at hle
    exact le_antisymm hle (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hdl : expect (unifDist (Fin 2 → Bool)) (fun x => and2Q x - 0) = (1 : ℚ) / 4 := by
    simpa using hE
  have hdu : expect (unifDist (Fin 2 → Bool)) (fun x => and2Q x - and2Q x) = 0 := by
    simp [expect]
  have hsand : ∀ x : Fin 2 → Bool, (0 : ℚ) ≤ and2Q x ∧ and2Q x ≤ and2Q x := fun x =>
    ⟨by unfold and2Q; split_ifs <;> norm_num, le_rfl⟩
  have hfool : ∀ D : QDist (Fin 2 → Bool), IsEpsBiased D ((1 : ℚ) / 3) →
      Fools D and2Q ((1 : ℚ) / 4) := fun D hD => by
    obtain ⟨h1, h2⟩ := dett09_prop2_6_sandwich_fooling hD (fun x => (hsand x).1)
      (fun x => (hsand x).2)
    rw [hdl, hfl_l1] at h1
    rw [hdu, hL1] at h2
    unfold Fools; rw [abs_le]; constructor <;> linarith
  refine ⟨hfool, hsand, ?_, ?_, ?_, ?_⟩
  · rw [hdl, hfl_l1]; norm_num
  · rw [hdu, hL1]; norm_num
  · rw [hdl, hdu, hfl_l1, hL1]; norm_num
  · rw [hdl, hdu, hfl_l1, hL1]; norm_num

end LPDualityConverse

/-! ## Section 3: Computable Cyclotomic AGHP Powering PRG (`Proposition 2.3`) -/

section ComputableCyclotomicAGHP

/-- Exact lifting lemma: for every `r : Nat`, `2 ^ (2 * 3 ^ r) = 1 + 3 ^ (r + 1) * q` for some
`q : Nat` not divisible by `3`. -/
theorem two_pow_two_mul_three_pow (r : Nat) :
    ∃ q : Nat, 2 ^ (2 * 3 ^ r) = 1 + 3 ^ (r + 1) * q ∧ ¬ (3 ∣ q) := by
  induction r with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ r ih =>
      obtain ⟨q, hq, hnd⟩ := ih
      have hpow : 2 ^ (2 * 3 ^ (r + 1)) = (2 ^ (2 * 3 ^ r)) ^ 3 := by
        rw [← pow_mul]; congr 1; ring
      let q' : Nat := q + 3 ^ (r + 1) * q ^ 2 + 3 ^ (2 * r + 1) * q ^ 3
      refine ⟨q', ?_, ?_⟩
      · rw [hpow, hq]
        have h3a : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := by ring
        have h3b : (3 ^ (r + 1)) ^ 2 = 3 ^ (r + 1) * 3 ^ (r + 1) := by ring
        have h3c : (3 ^ (r + 1)) ^ 3 = 3 ^ (r + 2) * 3 ^ (2 * r + 1) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        dsimp only [q']
        calc (1 + 3 ^ (r + 1) * q) ^ 3
            = 1 + 3 * (3 ^ (r + 1)) * q + 3 * (3 ^ (r + 1)) ^ 2 * q ^ 2 +
                (3 ^ (r + 1)) ^ 3 * q ^ 3 := by ring
          _ = 1 + 3 ^ (r + 2) * (q + 3 ^ (r + 1) * q ^ 2 + 3 ^ (2 * r + 1) * q ^ 3) := by
                rw [h3a, h3b, h3c]; ring
      · intro hdiv
        have h3sum : 3 ∣ 3 ^ (r + 1) * q ^ 2 + 3 ^ (2 * r + 1) * q ^ 3 :=
          dvd_add (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)
            (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)
        have hq' : q' = q + (3 ^ (r + 1) * q ^ 2 + 3 ^ (2 * r + 1) * q ^ 3) := by
          dsimp only [q']; omega
        rw [hq'] at hdiv
        exact hnd ((Nat.dvd_add_left h3sum).mp hdiv)

private theorem two_pow_odd_mod_three_aux (m : Nat) : 2 ^ (2 * m + 1) % 3 = 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hpow : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]; ring
      rw [hpow, Nat.mul_mod, ih]

private theorem three_pow_mod_two (r : Nat) : 3 ^ r % 2 = 1 := by
  induction r with
  | zero => decide
  | succ s ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem dvd_three_pow_pred_of_lt :
    ∀ {r m : Nat}, m ∣ 3 ^ r → m < 3 ^ r → 1 ≤ r ∧ m ∣ 3 ^ (r - 1)
  | 0, m, hdvd, hlt => by
      have hm : m = 0 := by omega
      subst hm; have : (3 : Nat) ^ 0 = 0 := zero_dvd_iff.mp hdvd; omega
  | r + 1, m, hdvd, hlt => by
      refine ⟨by omega, ?_⟩
      simp only [Nat.add_sub_cancel]
      rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdvd with ⟨j, _, rfl⟩
      have hjlt : j < r + 1 := by
        by_contra hge
        have := Nat.pow_le_pow_right (by decide : 0 < 3) (show r + 1 ≤ j by omega)
        omega
      exact Nat.pow_dvd_pow 3 (by omega)

/-- **Primitive Root Theorem (`2 mod 3 ^ (r + 1)`):**
For every `r d : Nat`, if `3 ^ (r + 1) ∣ 2 ^ d - 1`, then `2 * 3 ^ r ∣ d`. -/
theorem two_primitive_root_mod_three_pow (r : Nat) {d : Nat}
    (hdiv : 3 ^ (r + 1) ∣ 2 ^ d - 1) : 2 * 3 ^ r ∣ d := by
  have hge1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hmod : 2 ^ d ≡ 1 [MOD 3 ^ (r + 1)] := by
    obtain ⟨c, hc⟩ := hdiv
    have heq : 2 ^ d = 1 + 3 ^ (r + 1) * c := by omega
    rw [Nat.ModEq, heq, Nat.add_mul_mod_self_left]
  obtain ⟨q0, hq0, _⟩ := two_pow_two_mul_three_pow r
  have hmod_tot : 2 ^ (2 * 3 ^ r) ≡ 1 [MOD 3 ^ (r + 1)] := by
    rw [Nat.ModEq, hq0, Nat.add_mul_mod_self_left]
  let g : Nat := Nat.gcd d (2 * 3 ^ r)
  have hg_dvd_tot : g ∣ 2 * 3 ^ r := Nat.gcd_dvd_right d (2 * 3 ^ r)
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d (2 * 3 ^ r)
  have hmod_g : 2 ^ g ≡ 1 [MOD 3 ^ (r + 1)] := by
    let M : Nat := 3 ^ (r + 1)
    let u : (ZMod M)ˣ := ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right (r + 1) (by decide))
    have hu_pow : ∀ k : Nat, (u ^ k : (ZMod M)ˣ) = 1 ↔ 2 ^ k ≡ 1 [MOD M] := fun k => by
      constructor
      · intro h
        have hval : ((u ^ k : (ZMod M)ˣ) : ZMod M) = (1 : ZMod M) := congrArg Units.val h
        have hcoe : ((u ^ k : (ZMod M)ˣ) : ZMod M) = ((2 ^ k : Nat) : ZMod M) := by
          simp [u, ZMod.coe_unitOfCoprime]
        rw [hcoe] at hval
        exact (ZMod.natCast_eq_natCast_iff (2 ^ k) 1 M).mp (by simpa using hval)
      · intro h; ext
        have hcoe : ((u ^ k : (ZMod M)ˣ) : ZMod M) = ((2 ^ k : Nat) : ZMod M) := by
          simp [u, ZMod.coe_unitOfCoprime]
        rw [hcoe, Units.val_one]
        simpa using (ZMod.natCast_eq_natCast_iff (2 ^ k) 1 M).mpr h
    have hord_g : orderOf u ∣ g :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ((hu_pow d).mpr hmod))
        (orderOf_dvd_of_pow_eq_one ((hu_pow (2 * 3 ^ r)).mpr hmod_tot))
    exact (hu_pow g).mp (orderOf_dvd_iff_pow_eq_one.mp hord_g)
  have hg_eq : g = 2 * 3 ^ r := by
    by_contra hne
    have hlt : g < 2 * 3 ^ r := lt_of_le_of_ne (Nat.le_of_dvd (by positivity) hg_dvd_tot) hne
    by_cases h2 : 2 ∣ g
    · obtain ⟨m, hgm⟩ := h2
      have hm_dvd : m ∣ 3 ^ r := by
        obtain ⟨c, hc⟩ := hg_dvd_tot
        rw [hgm] at hc
        exact ⟨c, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith)⟩
      obtain ⟨hr1, hm_pred⟩ := dvd_three_pow_pred_of_lt hm_dvd (by omega)
      have hg_dvd_pred : g ∣ 2 * 3 ^ (r - 1) := by rw [hgm]; exact Nat.mul_dvd_mul_left 2 hm_pred
      obtain ⟨c, hc⟩ := hg_dvd_pred
      have hmod_pred : 2 ^ (2 * 3 ^ (r - 1)) ≡ 1 [MOD 3 ^ (r + 1)] := by
        rw [hc, pow_mul]; simpa using hmod_g.pow c
      obtain ⟨qp, hqp, hndp⟩ := two_pow_two_mul_three_pow (r - 1)
      rw [show r - 1 + 1 = r by omega] at hqp
      rw [hqp] at hmod_pred
      have hmod0 : 3 ^ r * qp ≡ 0 [MOD 3 ^ (r + 1)] :=
        Nat.ModEq.add_left_cancel' 1 (by simpa using hmod_pred)
      have hdiv3r : 3 * 3 ^ r ∣ 3 ^ r * qp := by
        have hrem : (3 ^ r * qp) % (3 ^ (r + 1)) = 0 := by simpa [Nat.ModEq] using hmod0
        rw [show 3 ^ (r + 1) = 3 * 3 ^ r by ring] at hrem
        exact Nat.dvd_of_mod_eq_zero hrem
      obtain ⟨k, hk⟩ := hdiv3r
      have h3qp : 3 ∣ qp :=
        ⟨k, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ r) (by linarith)⟩
      exact hndp h3qp
    · have hcop2 : Nat.Coprime g 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
      obtain ⟨c, hc⟩ := hcop2.dvd_of_dvd_mul_left hg_dvd_tot
      have hmod_3r : 2 ^ (3 ^ r) ≡ 1 [MOD 3 ^ (r + 1)] := by
        rw [hc, pow_mul]; simpa using hmod_g.pow c
      have hmod3 : 2 ^ (3 ^ r) ≡ 1 [MOD 3] := hmod_3r.of_dvd (dvd_pow_self 3 (by omega))
      have hodd := three_pow_mod_two r
      have h2m : 2 ^ (3 ^ r) % 3 = 2 := by
        have h3eq : 3 ^ r = 2 * (3 ^ r / 2) + 1 := by omega
        rw [h3eq]; exact two_pow_odd_mod_three_aux (3 ^ r / 2)
      rw [Nat.ModEq] at hmod3; omega
  rw [← hg_eq]; exact hg_dvd_d

/-- The `3 ^ (r + 1)`-th cyclotomic polynomial `Φ_{3^{r+1}}(x) = x ^ (2 * 3 ^ r) + x ^ (3 ^ r) + 1`
over `ZMod 2`. -/
noncomputable def cyclotomicPhi (r : Nat) : Polynomial (ZMod 2) :=
  Polynomial.X ^ (2 * 3 ^ r) + Polynomial.X ^ (3 ^ r) + 1

/-- `cyclotomicPhi r` is monic of exact degree `2 * 3 ^ r`. -/
theorem cyclotomicPhi_monic_and_deg (r : Nat) :
    (cyclotomicPhi r).Monic ∧ (cyclotomicPhi r).natDegree = 2 * 3 ^ r := by
  have hm_pos : 0 < 3 ^ r := by positivity
  have hdeg_tail :
      (Polynomial.X ^ (3 ^ r) + (1 : Polynomial (ZMod 2))).natDegree < 2 * 3 ^ r := by
    calc (Polynomial.X ^ (3 ^ r) + (1 : Polynomial (ZMod 2))).natDegree
        ≤ max (Polynomial.X ^ (3 ^ r) : Polynomial (ZMod 2)).natDegree
            (1 : Polynomial (ZMod 2)).natDegree := Polynomial.natDegree_add_le _ _
      _ = max (3 ^ r) 0 := by simp
      _ < 2 * 3 ^ r := by omega
  have hrew : cyclotomicPhi r =
      Polynomial.X ^ (2 * 3 ^ r) + (Polynomial.X ^ (3 ^ r) + 1) := by
    unfold cyclotomicPhi; ring
  have hdegX : (Polynomial.X ^ (2 * 3 ^ r) : Polynomial (ZMod 2)).natDegree = 2 * 3 ^ r :=
    Polynomial.natDegree_X_pow _
  have hdeg_lt : (Polynomial.X ^ (3 ^ r) + (1 : Polynomial (ZMod 2))).degree <
      (Polynomial.X ^ (2 * 3 ^ r) : Polynomial (ZMod 2)).degree :=
    Polynomial.degree_lt_degree (by rw [hdegX]; exact hdeg_tail)
  rw [hrew]
  refine ⟨(Polynomial.monic_X_pow (2 * 3 ^ r)).add_of_left hdeg_lt, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hdegX]; exact hdeg_tail), hdegX]

private theorem exists_irred_factor_of_deg_pos :
    ∀ (d : Nat) (p : Polynomial (ZMod 2)),
      p.natDegree = d → 1 ≤ d → ∃ q : Polynomial (ZMod 2), Irreducible q ∧ q ∣ p := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro p hdeg hd1
      have hp0 : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
      have hnu : ¬ IsUnit p := fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
      by_cases hirr : Irreducible p
      · exact ⟨p, hirr, dvd_refl p⟩
      · have hred : ∃ a b : Polynomial (ZMod 2), p = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
          by_contra hall
          apply hirr
          refine ⟨hnu, fun a b hab => ?_⟩
          by_contra hnot
          have hna : ¬ IsUnit a := fun h => hnot (Or.inl h)
          have hnb : ¬ IsUnit b := fun h => hnot (Or.inr h)
          exact hall ⟨a, b, hab, hna, hnb⟩
        obtain ⟨a, b, hab, hna, hnb⟩ := hred
        have ha0 : a ≠ 0 := fun h0 => hp0 (by rw [hab, h0, zero_mul])
        have hb0 : b ≠ 0 := fun h0 => hp0 (by rw [hab, h0, mul_zero])
        have hda : 1 ≤ a.natDegree := by
          by_contra h0
          have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : a.natDegree = 0)
          have hc0 : a.coeff 0 ≠ 0 := fun h => ha0 (by rw [hC, h, map_zero])
          exact hna (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
        have hdb : 1 ≤ b.natDegree := by
          by_contra h0
          have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : b.natDegree = 0)
          have hc0 : b.coeff 0 ≠ 0 := fun h => hb0 (by rw [hC, h, map_zero])
          exact hnb (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
        have hsum : a.natDegree + b.natDegree = d := by
          rw [← hdeg, hab, Polynomial.natDegree_mul ha0 hb0]
        obtain ⟨q, hqirr, hqdvd⟩ := ih a.natDegree (by omega) a rfl hda
        exact ⟨q, hqirr, dvd_trans hqdvd ⟨b, hab⟩⟩

/-- **Irreducibility of the Cyclotomic Trinomial `Φ_{3^{r+1}}(x)` over `𝔽_2`:**
For every `r : Nat`, `cyclotomicPhi r = X ^ (2 * 3 ^ r) + X ^ (3 ^ r) + 1` is irreducible in
`Polynomial (ZMod 2)`. -/
theorem cyclotomicPhi_irreducible (r : Nat) : Irreducible (cyclotomicPhi r) := by
  obtain ⟨hmon, hdeg⟩ := cyclotomicPhi_monic_and_deg r
  have hne0 : cyclotomicPhi r ≠ 0 := hmon.ne_zero
  have hdeg_ge2 : 2 ≤ (cyclotomicPhi r).natDegree := by
    rw [hdeg]; have : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide); omega
  have hfac_deg : ∀ q : Polynomial (ZMod 2), Irreducible q → q ∣ cyclotomicPhi r →
      2 * 3 ^ r ≤ q.natDegree := by
    intro q hqirr hqdvd
    have hq0 : q ≠ 0 := hqirr.ne_zero
    have hqdeg_pos : 1 ≤ q.natDegree := by
      by_contra h0
      have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : q.natDegree = 0)
      have hc0 : q.coeff 0 ≠ 0 := fun h => hq0 (by rw [hC, h, map_zero])
      exact hqirr.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
    have : Fact (Irreducible q) := ⟨hqirr⟩
    let K := AdjoinRoot q
    let α : K := AdjoinRoot.root q
    have hphi_zero : α ^ (2 * 3 ^ r) + α ^ (3 ^ r) + 1 = 0 := by
      have heval : Polynomial.aeval α (cyclotomicPhi r) = 0 := by
        obtain ⟨c, hc⟩ := hqdvd
        rw [hc, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
      simpa [cyclotomicPhi] using heval
    have htwoK : (1 : K) + 1 = 0 := by
      simpa using congrArg (algebraMap (ZMod 2) K) (by decide : (1 : ZMod 2) + 1 = 0)
    have hpow3r1 : α ^ (3 ^ (r + 1)) = 1 := by
      have h1 : (α ^ (3 ^ r) + 1) * (α ^ (2 * 3 ^ r) + α ^ (3 ^ r) + 1) = 0 := by
        rw [hphi_zero, mul_zero]
      have h3a : α ^ (3 ^ (r + 1)) = α ^ (3 ^ r) * α ^ (2 * 3 ^ r) := by
        rw [← pow_add]; congr 1; rw [pow_succ]; ring
      have h3b : α ^ (3 ^ r) * α ^ (3 ^ r) = α ^ (2 * 3 ^ r) := by
        rw [← pow_add]; congr 1; ring
      have h2 : α ^ (3 ^ (r + 1)) + 1 =
          (α ^ (3 ^ r) + 1) * (α ^ (2 * 3 ^ r) + α ^ (3 ^ r) + 1) -
            ((1 : K) + 1) * (α ^ (2 * 3 ^ r) + α ^ (3 ^ r)) := by
        rw [h3a]; linear_combination -h3b
      rw [h1, htwoK, zero_mul, sub_zero] at h2
      have h3 : α ^ (3 ^ (r + 1)) = α ^ (3 ^ (r + 1)) + ((1 : K) + 1) := by rw [htwoK, add_zero]
      rw [h3]; linear_combination h2
    have hpow3r_ne : α ^ (3 ^ r) ≠ 1 := by
      intro h1
      have hsq : α ^ (2 * 3 ^ r) = 1 := by
        rw [show 2 * 3 ^ r = 3 ^ r + 3 ^ r by ring, pow_add, h1, mul_one]
      rw [hsq, h1, htwoK, zero_add] at hphi_zero
      exact one_ne_zero hphi_zero
    have hα0 : α ≠ 0 := fun h0 =>
      one_ne_zero (by rw [← hpow3r1, h0, zero_pow (by positivity)])
    let u : Kˣ := Units.mk0 α hα0
    have hu_pow : u ^ (3 ^ (r + 1)) = 1 := by ext; simpa [u] using hpow3r1
    have hu_ne : u ^ (3 ^ r) ≠ 1 := fun h => hpow3r_ne (by simpa [u] using congrArg Units.val h)
    have hord_dvd : orderOf u ∣ 3 ^ (r + 1) := orderOf_dvd_of_pow_eq_one hu_pow
    have hord_eq : orderOf u = 3 ^ (r + 1) := by
      by_contra hne
      have hlt : orderOf u < 3 ^ (r + 1) :=
        lt_of_le_of_ne (Nat.le_of_dvd (by positivity) hord_dvd) hne
      have hdvd_pred : orderOf u ∣ 3 ^ r := by
        simpa using (dvd_three_pow_pred_of_lt hord_dvd hlt).2
      exact hu_ne (orderOf_dvd_iff_pow_eq_one.mp hdvd_pred)
    let pb := AdjoinRoot.powerBasis hq0
    have hpb_dim : pb.dim = q.natDegree := AdjoinRoot.powerBasis_dim hq0
    have : Fintype K := Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.toEquiv.symm
    have hcardK : Fintype.card K = 2 ^ q.natDegree := by
      rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_pi, ZMod.card 2,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpb_dim]
    have hlag : u ^ (2 ^ q.natDegree - 1) = 1 := by
      rw [← hcardK, ← Fintype.card_units]; exact pow_card_eq_one
    have hdiv : 3 ^ (r + 1) ∣ 2 ^ q.natDegree - 1 := by
      rw [← hord_eq]; exact orderOf_dvd_of_pow_eq_one hlag
    exact Nat.le_of_dvd (by omega) (two_primitive_root_mod_three_pow r hdiv)
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  by_contra hboth
  have hna : ¬ IsUnit a := fun h => hboth (Or.inl h)
  have hnb : ¬ IsUnit b := fun h => hboth (Or.inr h)
  have ha0 : a ≠ 0 := fun h0 => hne0 (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 => hne0 (by rw [hab, h0, mul_zero])
  have hda : 1 ≤ a.natDegree := by
    by_contra h0
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : a.natDegree = 0)
    have hc0 : a.coeff 0 ≠ 0 := fun h => ha0 (by rw [hC, h, map_zero])
    exact hna (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  have hdb : 1 ≤ b.natDegree := by
    by_contra h0
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : b.natDegree = 0)
    have hc0 : b.coeff 0 ≠ 0 := fun h => hb0 (by rw [hC, h, map_zero])
    exact hnb (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  have hsum : a.natDegree + b.natDegree = 2 * 3 ^ r := by
    rw [← hdeg, hab, Polynomial.natDegree_mul ha0 hb0]
  obtain ⟨q, hqirr, hqdvd⟩ := exists_irred_factor_of_deg_pos a.natDegree a rfl hda
  have hq_le : q.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd hqdvd ha0
  have hq_ge : 2 * 3 ^ r ≤ q.natDegree := hfac_deg q hqirr (dvd_trans hqdvd ⟨b, hab⟩)
  omega

/-- Fact instance providing `Field (AdjoinRoot (cyclotomicPhi r))`. -/
instance instFactIrredCyclotomicPhi (r : Nat) : Fact (Irreducible (cyclotomicPhi r)) :=
  ⟨cyclotomicPhi_irreducible r⟩

/-- Computable bit-vector representation of elements of `𝔽_2[x] / (Φ_{3^{r+1}}(x))`. -/
abbrev CycElem (r : Nat) := Fin (2 * 3 ^ r) → Bool

/-- Additive identity `0` in `CycElem r`. -/
def cycZero (r : Nat) : CycElem r := fun _ => false

/-- Multiplicative identity `1` in `CycElem r`. -/
def cycOne (r : Nat) : CycElem r := fun i => decide (i.1 = 0)

/-- Computable addition (coordinatewise XOR) in `CycElem r`. -/
def cycAdd {r : Nat} (a b : CycElem r) : CycElem r :=
  fun i => xor (a i) (b i)

/-- Computable multiplication by `x` modulo `x ^ (2 * 3 ^ r) + x ^ (3 ^ r) + 1`. -/
def cycMulX {r : Nat} (a : CycElem r) : CycElem r :=
  let top : Bool := a ⟨2 * 3 ^ r - 1, by have := Nat.pow_pos (a := 3) (n := r) (by decide); omega⟩
  fun i =>
    if h0 : i.1 = 0 then top
    else if hm : i.1 = 3 ^ r then
      xor (a ⟨3 ^ r - 1, by have := Nat.pow_pos (a := 3) (n := r) (by decide); omega⟩) top
    else a ⟨i.1 - 1, by omega⟩

/-- Horner multiplication loop computing `(∑_{j=0}^{t-1} b_{k - t + j} x^j) * a` modulo `Φ`. -/
def cycMulHorner {r : Nat} (a b : CycElem r) : Nat → CycElem r
  | 0 => cycZero r
  | t + 1 =>
      let prev := cycMulX (cycMulHorner a b t)
      let idx := 2 * 3 ^ r - 1 - t
      if h : idx < 2 * 3 ^ r then
        if b ⟨idx, h⟩ then cycAdd prev a else prev
      else prev

/-- Computable field multiplication in `𝔽_2[x] / (Φ_{3^{r+1}}(x))`. -/
def cycMul {r : Nat} (a b : CycElem r) : CycElem r :=
  cycMulHorner a b (2 * 3 ^ r)

/-- Computable exponentiation `a ^ e` in `CycElem r`. -/
def cycPow {r : Nat} (a : CycElem r) : Nat → CycElem r
  | 0 => cycOne r
  | e + 1 => cycMul (cycPow a e) a

/-- Computable `𝔽_2` inner product `⟨a, b⟩₂ : Bool` on `CycElem r`. -/
def cycDot {r : Nat} (a b : CycElem r) : Bool :=
  (List.finRange (2 * 3 ^ r)).foldl (fun acc i => xor acc (a i && b i)) false

/-- **100% Computable Cyclotomic AGHP `ε`-Biased Generator (`cyclotomicAGHPGen`):**
Takes a `4 * 3 ^ r`-bit seed `(x, y) ∈ (CycElem r)²` and outputs `i ↦ ⟨x^i, y⟩₂` over
`𝔽_2[x] / (x ^ (2 * 3 ^ r) + x ^ (3 ^ r) + 1)`. -/
def cyclotomicAGHPGen (r n : Nat) (seed : Fin (4 * 3 ^ r) → Bool) : Fin n → Bool :=
  let x : CycElem r := fun j => seed ⟨j.1, by omega⟩
  let y : CycElem r := fun j => seed ⟨2 * 3 ^ r + j.1, by omega⟩
  fun i => cycDot (cycPow x i.1) y

/-- Embed a computable `CycElem r` into the finite field `AdjoinRoot (cyclotomicPhi r)`. -/
noncomputable def cycToField {r : Nat} (a : CycElem r) : AdjoinRoot (cyclotomicPhi r) :=
  ∑ i : Fin (2 * 3 ^ r),
    (if a i then (1 : AdjoinRoot (cyclotomicPhi r)) else 0) *
      (AdjoinRoot.root (cyclotomicPhi r)) ^ i.1

private theorem adjoinRoot_char_two_self (r : Nat) (z : AdjoinRoot (cyclotomicPhi r)) :
    z + z = 0 := by
  have htwo : (1 : AdjoinRoot (cyclotomicPhi r)) + 1 = 0 := by
    simpa using congrArg (algebraMap (ZMod 2) (AdjoinRoot (cyclotomicPhi r)))
      (by decide : (1 : ZMod 2) + 1 = 0)
  calc z + z = ((1 : AdjoinRoot (cyclotomicPhi r)) + 1) * z := by ring
    _ = 0 := by rw [htwo, zero_mul]

/-- `cycToField (cycZero r) = 0`. -/
theorem cycToField_zero (r : Nat) : cycToField (cycZero r) = 0 := by
  unfold cycToField cycZero; simp

/-- `cycToField (cycOne r) = 1`. -/
theorem cycToField_one (r : Nat) : cycToField (cycOne r) = 1 := by
  unfold cycToField cycOne
  have hpos : 0 < 2 * 3 ^ r := by positivity
  rw [Finset.sum_eq_single (⟨0, hpos⟩ : Fin (2 * 3 ^ r))]
  · simp
  · intro i _ hne; simp [show i.1 ≠ 0 from fun h => hne (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `cycToField` preserves addition (`cycAdd`). -/
theorem cycToField_add {r : Nat} (a b : CycElem r) :
    cycToField (cycAdd a b) = cycToField a + cycToField b := by
  unfold cycToField cycAdd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases a i <;> cases b i <;> simp [adjoinRoot_char_two_self]

/-- `cycToField (cycMulX a) = AdjoinRoot.root (cyclotomicPhi r) * cycToField a`. -/
theorem cycToField_mulX {r : Nat} (a : CycElem r) :
    cycToField (cycMulX a) = AdjoinRoot.root (cyclotomicPhi r) * cycToField a := by
  let K := AdjoinRoot (cyclotomicPhi r)
  let α : K := AdjoinRoot.root (cyclotomicPhi r)
  have hm_pos : 0 < 3 ^ r := Nat.pow_pos (by decide)
  have hk_pos : 0 < 2 * 3 ^ r := by omega
  have hα_rel : α ^ (2 * 3 ^ r) = α ^ (3 ^ r) + 1 := by
    have h0 : α ^ (2 * 3 ^ r) + α ^ (3 ^ r) + 1 = 0 := by
      have he : Polynomial.aeval α
          (Polynomial.X ^ (2 * 3 ^ r) + Polynomial.X ^ (3 ^ r) + (1 : Polynomial (ZMod 2))) = 0 := by
        change Polynomial.aeval α (cyclotomicPhi r) = 0
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      simpa using he
    have h1 : α ^ (2 * 3 ^ r) = α ^ (2 * 3 ^ r) + (α ^ (3 ^ r) + 1) + (α ^ (3 ^ r) + 1) := by
      rw [add_assoc, adjoinRoot_char_two_self, add_zero]
    rw [h1]; linear_combination h0
  let lastIdx : Fin (2 * 3 ^ r) := ⟨2 * 3 ^ r - 1, by omega⟩
  let zeroIdx : Fin (2 * 3 ^ r) := ⟨0, hk_pos⟩
  let midIdx : Fin (2 * 3 ^ r) := ⟨3 ^ r, by omega⟩
  let topK : K := if a lastIdx then 1 else 0
  have hRHS : α * cycToField a =
      (∑ i ∈ Finset.univ.erase lastIdx,
        (if a i then (1 : K) else 0) * α ^ (i.1 + 1)) +
      topK * α ^ (3 ^ r) + topK := by
    unfold cycToField
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
    have htop_term : α * ((if a lastIdx then (1 : K) else 0) * α ^ lastIdx.1) =
        topK * α ^ (3 ^ r) + topK := by
      have hpow : α * α ^ lastIdx.1 = α ^ (2 * 3 ^ r) := by
        dsimp [lastIdx]; rw [← pow_succ', Nat.sub_add_cancel hk_pos]
      calc α * (topK * α ^ lastIdx.1) = topK * (α * α ^ lastIdx.1) := by ring
        _ = topK * α ^ (2 * 3 ^ r) := by rw [hpow]
        _ = topK * (α ^ (3 ^ r) + 1) := by rw [hα_rel]
        _ = topK * α ^ (3 ^ r) + topK := by ring
    have hrest :
        ∑ i ∈ Finset.univ.erase lastIdx, α * ((if a i then (1 : K) else 0) * α ^ i.1) =
        ∑ i ∈ Finset.univ.erase lastIdx, (if a i then (1 : K) else 0) * α ^ (i.1 + 1) :=
      Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring
    rw [htop_term, hrest]; ring
  have hshift :
      (∑ i ∈ Finset.univ.erase lastIdx, (if a i then (1 : K) else 0) * α ^ (i.1 + 1)) =
      ∑ j ∈ Finset.univ.erase zeroIdx,
        (if a ⟨j.1 - 1, by omega⟩ then (1 : K) else 0) * α ^ j.1 := by
    refine Finset.sum_bij
      (fun i hi => ⟨i.1 + 1, by
        have hne : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
        have : i.1 ≠ 2 * 3 ^ r - 1 := fun h => hne (Fin.ext h)
        omega⟩) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_erase.mpr ⟨fun h => by
        have hv : i.1 + 1 = 0 := congrArg Fin.val h; omega, Finset.mem_univ _⟩
    · intro i₁ _ i₂ _ h; ext; have hv := congrArg Fin.val h; dsimp at hv; omega
    · intro j hj
      have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
        have hv : j.1 - 1 = 2 * 3 ^ r - 1 := congrArg Fin.val h; omega, Finset.mem_univ _⟩, ?_⟩
      ext; dsimp; omega
    · intro i _; simp
  rw [hRHS, hshift]
  unfold cycToField
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroIdx)]
  have hm_mem : midIdx ∈ Finset.univ.erase zeroIdx :=
    Finset.mem_erase.mpr ⟨fun h => by
      have hv : 3 ^ r = 0 := congrArg Fin.val h; omega, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hm_mem]
  conv_rhs => rw [← Finset.add_sum_erase _ _ hm_mem]
  have h0_eq : (if cycMulX a zeroIdx then (1 : K) else 0) * α ^ zeroIdx.1 = topK := by
    simp [cycMulX, zeroIdx, topK, lastIdx]
  have hm_eq : (if cycMulX a midIdx then (1 : K) else 0) * α ^ midIdx.1 =
      (if a ⟨midIdx.1 - 1, by omega⟩ then (1 : K) else 0) * α ^ midIdx.1 + topK * α ^ (3 ^ r) := by
    have hm0' : 3 ^ r ≠ 0 := by omega
    have hx : cycMulX a midIdx = xor (a ⟨3 ^ r - 1, by omega⟩) (a lastIdx) := by
      dsimp only [cycMulX, midIdx, lastIdx]; simp only [hm0', ↓reduceDIte]
    rw [hx]
    dsimp only [midIdx, topK]
    cases a ⟨3 ^ r - 1, by omega⟩ <;> cases a lastIdx <;> simp [adjoinRoot_char_two_self]
    exact (adjoinRoot_char_two_self r (α ^ 3 ^ r)).symm
  have hother :
      ∑ j ∈ (Finset.univ.erase zeroIdx).erase midIdx,
        (if cycMulX a j then (1 : K) else 0) * α ^ j.1 =
      ∑ j ∈ (Finset.univ.erase zeroIdx).erase midIdx,
        (if a ⟨j.1 - 1, by omega⟩ then (1 : K) else 0) * α ^ j.1 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j.1 ≠ 3 ^ r := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
    have hmulj : cycMulX a j = a ⟨j.1 - 1, by omega⟩ := by
      dsimp only [cycMulX]; simp only [hj0, hjm, ↓reduceDIte]
    rw [hmulj]
  rw [h0_eq, hm_eq, hother]
  dsimp only [midIdx]; ring

/-- `cycToField` preserves multiplication (`cycMul`). -/
theorem cycToField_mul {r : Nat} (a b : CycElem r) :
    cycToField (cycMul a b) = cycToField a * cycToField b := by
  let K := AdjoinRoot (cyclotomicPhi r)
  let α : K := AdjoinRoot.root (cyclotomicPhi r)
  have hinv : ∀ (t : Nat) (_ht : t ≤ 2 * 3 ^ r),
      cycToField (cycMulHorner a b t) =
        cycToField a * ∑ j : Fin t,
          (if b ⟨2 * 3 ^ r - t + j.1, by omega⟩ then (1 : K) else 0) * α ^ j.1 := by
    intro t
    induction t with
    | zero => intro _; simp [cycMulHorner, cycToField_zero]
    | succ t ih =>
        intro ht
        have hlt : 2 * 3 ^ r - 1 - t < 2 * 3 ^ r := by omega
        have hstep : cycToField (cycMulHorner a b (t + 1)) =
            α * cycToField (cycMulHorner a b t) +
              (if b ⟨2 * 3 ^ r - 1 - t, hlt⟩ then (1 : K) else 0) * cycToField a := by
          conv_lhs => unfold cycMulHorner
          simp only [hlt, ↓reduceDIte]
          cases hb : b ⟨2 * 3 ^ r - 1 - t, hlt⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
            exact cycToField_mulX _
          · simp only [↓reduceIte, one_mul, cycToField_add, cycToField_mulX, α]
        rw [hstep, ih (by omega), Fin.sum_univ_succ]
        have h0 : (⟨2 * 3 ^ r - (t + 1) + 0, by omega⟩ : Fin (2 * 3 ^ r)) =
            ⟨2 * 3 ^ r - 1 - t, hlt⟩ := by ext; dsimp; omega
        have hsucc : ∀ j : Fin t,
            (⟨2 * 3 ^ r - (t + 1) + (j.1 + 1), by omega⟩ : Fin (2 * 3 ^ r)) =
              ⟨2 * 3 ^ r - t + j.1, by omega⟩ := fun j => by ext; dsimp; omega
        simp only [Fin.val_zero, pow_zero, mul_one, h0, Fin.val_succ, hsucc]
        rw [mul_add, ← mul_assoc, mul_comm α (cycToField a), mul_assoc, Finset.mul_sum,
          Finset.mul_sum, Finset.mul_sum, add_comm]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
  unfold cycMul
  rw [hinv (2 * 3 ^ r) le_rfl]
  congr 1
  unfold cycToField
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (⟨2 * 3 ^ r - 2 * 3 ^ r + j.1, by omega⟩ : Fin (2 * 3 ^ r)) = j := by ext; dsimp; omega
  rw [hj]

/-- `cycToField` preserves exponentiation (`cycPow`). -/
theorem cycToField_pow {r : Nat} (a : CycElem r) (e : Nat) :
    cycToField (cycPow a e) = (cycToField a) ^ e := by
  induction e with
  | zero => simp [cycPow, cycToField_one]
  | succ e ih => rw [cycPow, cycToField_mul, ih, pow_succ]

/-- `cycToField` is bijective, establishing `CycElem r ≃ AdjoinRoot (cyclotomicPhi r)`. -/
theorem cycToField_bijective (r : Nat) :
    Function.Bijective (@cycToField r) := by
  let hirr := cyclotomicPhi_irreducible r
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hdim : pb.dim = 2 * 3 ^ r := by
    rw [AdjoinRoot.powerBasis_dim hirr.ne_zero]; exact (cyclotomicPhi_monic_and_deg r).2
  have hcoeff : ∀ (c : CycElem r) (i : Fin pb.dim),
      pb.basis.repr (cycToField c) i = if c ⟨i.1, by omega⟩ then (1 : ZMod 2) else 0 := by
    intro c i
    unfold cycToField
    rw [map_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ j : Fin (2 * 3 ^ r),
        pb.basis.repr ((if c j then (1 : AdjoinRoot (cyclotomicPhi r)) else 0) *
            (AdjoinRoot.root (cyclotomicPhi r)) ^ j.1) i =
          if j.1 = i.1 then (if c j then (1 : ZMod 2) else 0) else 0 := by
      intro j
      let j' : Fin pb.dim := ⟨j.1, by omega⟩
      have hbj : pb.basis j' = (AdjoinRoot.root (cyclotomicPhi r)) ^ j.1 := by
        rw [pb.basis_eq_pow]; rfl
      have hsmul : (if c j then (1 : AdjoinRoot (cyclotomicPhi r)) else 0) *
          (AdjoinRoot.root (cyclotomicPhi r)) ^ j.1 =
          (if c j then (1 : ZMod 2) else 0) • pb.basis j' := by
        rw [hbj]; cases c j <;> simp
      rw [hsmul, map_smul, pb.basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      by_cases hji : j' = i
      · have heqv : j.1 = i.1 := congrArg Fin.val hji
        simp [hji, heqv]
      · have hnev : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
        simp [hji, hnev]
    simp_rw [hterm]
    rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin (2 * 3 ^ r))]
    · simp
    · intro j _ hne; simp [show j.1 ≠ i.1 from fun h => hne (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · funext j
    have h1 := hcoeff a ⟨j.1, by omega⟩
    have h2 := hcoeff b ⟨j.1, by omega⟩
    rw [hab] at h1
    have heq : (if a j then (1 : ZMod 2) else 0) = (if b j then (1 : ZMod 2) else 0) :=
      h1.symm.trans h2
    cases ha : a j <;> cases hb : b j <;> simp_all
  · let a : CycElem r := fun j => decide (pb.basis.repr y ⟨j.1, by omega⟩ = 1)
    refine ⟨a, pb.basis.repr.injective ?_⟩
    ext i
    rw [hcoeff a i]
    dsimp only [a]
    have hi_eq : (⟨i.1, by omega⟩ : Fin pb.dim) = i := Fin.ext rfl
    simp only [hi_eq]
    have hz : pb.basis.repr y i = 0 ∨ pb.basis.repr y i = 1 := by
      generalize pb.basis.repr y i = z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hz with hz | hz <;> simp [hz]

private theorem boolSign_foldl_xor {α : Type} (l : List α) (f : α → Bool) (init : Bool) :
    boolSign (l.foldl (fun acc x => xor acc (f x)) init) =
      boolSign init * (l.map (fun x => boolSign (f x))).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, boolSign_xor]; ring

/-- Additivity of `cycDot` in its first argument (`cycDot (cycAdd a₁ a₂) b = xor ...`). -/
theorem cycDot_add_left {r : Nat} (a₁ a₂ b : CycElem r) :
    cycDot (cycAdd a₁ a₂) b = xor (cycDot a₁ b) (cycDot a₂ b) := by
  have hsign : boolSign (cycDot (cycAdd a₁ a₂) b) =
      boolSign (xor (cycDot a₁ b) (cycDot a₂ b)) := by
    rw [boolSign_xor]
    unfold cycDot cycAdd
    rw [boolSign_foldl_xor, boolSign_foldl_xor, boolSign_foldl_xor]
    simp only [boolSign, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hprod : ∀ l : List (Fin (2 * 3 ^ r)),
        (l.map (fun i => boolSign ((xor (a₁ i) (a₂ i)) && b i))).prod =
          (l.map (fun i => boolSign (a₁ i && b i))).prod *
            (l.map (fun i => boolSign (a₂ i && b i))).prod := by
      intro l
      induction l with
      | nil => simp
      | cons i is ih =>
          simp only [List.map_cons, List.prod_cons, ih]
          have hbit : boolSign ((xor (a₁ i) (a₂ i)) && b i) =
              boolSign (a₁ i && b i) * boolSign (a₂ i && b i) := by
            cases a₁ i <;> cases a₂ i <;> cases b i <;> norm_num [boolSign]
          rw [hbit]; ring
    exact hprod _
  cases h1 : cycDot (cycAdd a₁ a₂) b <;> cases h2 : xor (cycDot a₁ b) (cycDot a₂ b)
  · rfl
  · rw [h1, h2] at hsign; norm_num [boolSign] at hsign
  · rw [h1, h2] at hsign; norm_num [boolSign] at hsign
  · rfl

/-- `cycDot (cycZero r) b = false`. -/
@[simp] theorem cycDot_zero_left {r : Nat} (b : CycElem r) :
    cycDot (cycZero r) b = false := by
  have hsign : boolSign (cycDot (cycZero r) b) = 1 := by
    unfold cycDot cycZero
    rw [boolSign_foldl_xor]
    have h1 : ((List.finRange (2 * 3 ^ r)).map (fun i => boolSign (false && b i))).prod = 1 :=
      List.prod_eq_one fun q hq => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq; rfl
    rw [h1]; norm_num [boolSign]
  cases h : cycDot (cycZero r) b
  · rfl
  · rw [h] at hsign; norm_num [boolSign] at hsign

/-- Product of `f` over a duplicate-free list equals `∏ x ∈ l.toFinset, f x`. -/
private theorem list_map_prod_eq_finset_prod {α β : Type} [DecidableEq α] [CommMonoid β]
    (l : List α) (hnd : l.Nodup) (f : α → β) :
    (l.map f).prod = ∏ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a as ih =>
      obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      have ha' : a ∉ as.toFinset := by simpa using ha
      simp only [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert ha', ih hnd']

/-- Sum of `f` over a duplicate-free list equals `∑ x ∈ l.toFinset, f x`. -/
private theorem list_map_sum_eq_finset_sum {α β : Type} [DecidableEq α] [AddCommMonoid β]
    (l : List α) (hnd : l.Nodup) (f : α → β) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a as ih =>
      obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      have ha' : a ∉ as.toFinset := by simpa using ha
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha', ih hnd']

/-- Nondegeneracy of `cycDot`: for any nonzero `a : CycElem r`,
`∑ b : CycElem r, boolSign (cycDot a b) = 0`. -/
theorem sum_boolSign_cycDot_eq_zero {r : Nat} {a : CycElem r} (ha : a ≠ cycZero r) :
    (∑ b : CycElem r, boolSign (cycDot a b)) = 0 := by
  have hex : ∃ j₀ : Fin (2 * 3 ^ r), a j₀ = true := by
    by_contra h; push Not at h
    exact ha (funext fun j => Bool.eq_false_iff.mpr (h j))
  obtain ⟨j₀, hj₀⟩ := hex
  let flip : CycElem r ≃ CycElem r :=
    { toFun := fun b => Function.update b j₀ (!b j₀)
      invFun := fun b => Function.update b j₀ (!b j₀)
      left_inv := fun b => by funext j; by_cases h : j = j₀; subst h; simp; simp [h]
      right_inv := fun b => by funext j; by_cases h : j = j₀; subst h; simp; simp [h] }
  have hflip : ∀ b : CycElem r, boolSign (cycDot a (flip b)) = -boolSign (cycDot a b) := by
    intro b
    unfold cycDot
    rw [boolSign_foldl_xor, boolSign_foldl_xor]
    have h1 : boolSign false = 1 := rfl
    rw [h1, one_mul, one_mul]
    have htofin : (List.finRange (2 * 3 ^ r)).toFinset = Finset.univ := by ext i; simp
    rw [list_map_prod_eq_finset_prod _ (List.nodup_finRange _),
      list_map_prod_eq_finset_prod _ (List.nodup_finRange _), htofin,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
    have hrest :
        ∏ j ∈ Finset.univ.erase j₀, boolSign (a j && flip b j) =
          ∏ j ∈ Finset.univ.erase j₀, boolSign (a j && b j) :=
      Finset.prod_congr rfl fun j hj => by simp [flip, (Finset.mem_erase.mp hj).1]
    have hhead : boolSign (a j₀ && flip b j₀) = -boolSign (a j₀ && b j₀) := by
      simp only [flip, Function.update_self, hj₀, Bool.true_and]
      cases hbj : b j₀ <;> norm_num [hbj, boolSign]
    rw [hrest, hhead]; ring
  have hneg : ∑ b : CycElem r, boolSign (cycDot a b) =
      -(∑ b : CycElem r, boolSign (cycDot a b)) := by
    calc ∑ b : CycElem r, boolSign (cycDot a b)
        = ∑ b : CycElem r, boolSign (cycDot a (flip b)) :=
            (Equiv.sum_comp flip (fun b => boolSign (cycDot a b))).symm
      _ = ∑ b : CycElem r, -boolSign (cycDot a b) := Finset.sum_congr rfl fun b _ => hflip b
      _ = -(∑ b : CycElem r, boolSign (cycDot a b)) := by rw [Finset.sum_neg_distrib]
  linarith

/-- Finite sum of `CycElem r` elements by `cycAdd`. -/
def cycSum {ι : Type} {r : Nat} (l : List ι) (f : ι → CycElem r) : CycElem r :=
  l.foldr (fun i acc => cycAdd (f i) acc) (cycZero r)

/-- `cycToField` distributes over `cycSum`. -/
theorem cycToField_cycSum {ι : Type} {r : Nat} (l : List ι) (f : ι → CycElem r) :
    cycToField (cycSum l f) = (l.map (fun i => cycToField (f i))).sum := by
  induction l with
  | nil => simp [cycSum, cycToField_zero]
  | cons a as ih =>
      change cycToField (cycAdd (f a) (cycSum as f)) = _
      rw [cycToField_add, ih, List.map_cons, List.sum_cons]

/-- Product of `boolSign (cycDot (f i) y)` over `l` equals `boolSign (cycDot (cycSum l f) y)`. -/
theorem list_prod_boolSign_cycDot {ι : Type} {r : Nat} (l : List ι)
    (f : ι → CycElem r) (y : CycElem r) :
    (l.map (fun i => boolSign (cycDot (f i) y))).prod = boolSign (cycDot (cycSum l f) y) := by
  induction l with
  | nil => simp [cycSum, boolSign]
  | cons a as ih =>
      simp only [List.map_cons, List.prod_cons]
      change boolSign (cycDot (f a) y) * _ = boolSign (cycDot (cycAdd (f a) (cycSum as f)) y)
      rw [cycDot_add_left, boolSign_xor, ih]

/-- **Exact Bias Theorem for Computable Cyclotomic AGHP (`DETT09 Proposition 2.3`):**
For every `r n : Nat`, the computable generator `cyclotomicAGHPGen r n` with seed length
`4 * 3 ^ r` produces an `((n - 1 : Nat) : ℚ) / 2 ^ (2 * 3 ^ r)`-biased distribution on
`Fin n → Bool`. -/
theorem cyclotomicAGHPGen_isEpsBiased (r n : Nat) :
    IsEpsBiased
      (mapDist (cyclotomicAGHPGen r n) (unifDist (Fin (4 * 3 ^ r) → Bool)))
      (((n - 1 : Nat) : ℚ) / (2 : ℚ) ^ (2 * 3 ^ r)) := by
  intro S hS
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; exact hS (Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i)
  let eSeed : (Fin (4 * 3 ^ r) → Bool) ≃ CycElem r × CycElem r :=
    { toFun := fun s => (fun j => s ⟨j.1, by omega⟩, fun j => s ⟨2 * 3 ^ r + j.1, by omega⟩)
      invFun := fun p i =>
        if h : i.1 < 2 * 3 ^ r then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - 2 * 3 ^ r, by omega⟩
      left_inv := fun s => by
        funext i; by_cases h : i.1 < 2 * 3 ^ r
        · simp [h]
        · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
      right_inv := fun ⟨u, v⟩ => by
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · simp [j.isLt]
        · have hnot : ¬ (2 * 3 ^ r + j.1 < 2 * 3 ^ r) := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega }
  let genPair : CycElem r × CycElem r → (Fin n → Bool) :=
    fun p i => cycDot (cycPow p.1 i.1) p.2
  have hcomp : mapDist (cyclotomicAGHPGen r n) (unifDist (Fin (4 * 3 ^ r) → Bool)) =
      mapDist genPair (unifDist (CycElem r × CycElem r)) := by
    have h1 : mapDist (cyclotomicAGHPGen r n) (unifDist (Fin (4 * 3 ^ r) → Bool)) =
        mapDist genPair (mapDist eSeed (unifDist (Fin (4 * 3 ^ r) → Bool))) := by
      rw [mapDist_comp]; rfl
    rw [h1, mapDist_unif_of_bijective eSeed eSeed.bijective]
  rw [hcomp, expect_mapDist]
  have hcard : (Fintype.card (CycElem r × CycElem r) : ℚ) = ((2 : ℚ) ^ (2 * 3 ^ r)) ^ 2 := by
    rw [Fintype.card_prod]
    have hc : Fintype.card (CycElem r) = 2 ^ (2 * 3 ^ r) := by
      simp [CycElem, Fintype.card_pi, Fintype.card_bool]
    rw [hc]; push_cast; ring
  unfold expect unifDist
  rw [← Finset.mul_sum, hcard, Fintype.sum_prod_type]
  let L : List (Fin n) := S.toList
  have hL_nd : L.Nodup := Finset.nodup_toList S
  have hL_fin : L.toFinset = S := by ext i; simp [L]
  have hchi : ∀ x y : CycElem r,
      chi S (genPair (x, y)) = boolSign (cycDot (cycSum L (fun i => cycPow x i.1)) y) := fun x y => by
    unfold chi genPair
    rw [← list_prod_boolSign_cycDot, list_map_prod_eq_finset_prod L hL_nd, hL_fin]
  simp_rw [hchi]
  let K := AdjoinRoot (cyclotomicPhi r)
  let P : Polynomial K := ∑ i ∈ S, Polynomial.X ^ i.1
  have hP_eval : ∀ x : CycElem r,
      P.eval (cycToField x) = cycToField (cycSum L (fun i => cycPow x i.1)) := fun x => by
    rw [cycToField_cycSum, list_map_sum_eq_finset_sum L hL_nd, hL_fin]
    have hsum : ∑ i ∈ S, cycToField (cycPow x i.1) = ∑ i ∈ S, (cycToField x) ^ i.1 :=
      Finset.sum_congr rfl fun i _ => cycToField_pow x i.1
    rw [hsum]; simp [P, Polynomial.eval_finsetSum]
  have hneS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  let m : Fin n := S.max' hneS
  have hm_mem : m ∈ S := Finset.max'_mem S hneS
  have hP_coeff : P.coeff m.1 = 1 := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    have hite : ∀ i ∈ S, (if m.1 = i.1 then (1 : K) else 0) = if i = m then 1 else 0 := fun i _ => by
      by_cases h : i = m
      · subst h; simp
      · simp [h, show m.1 ≠ i.1 from fun he => h (Fin.ext he.symm)]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' S m]; simp [hm_mem]
  have hP_ne : P ≠ 0 := fun h0 =>
    one_ne_zero (by rw [h0, Polynomial.coeff_zero] at hP_coeff; exact hP_coeff.symm)
  have hP_deg : P.natDegree ≤ n - 1 := by
    have hle : P.natDegree ≤ m.1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
      refine Finset.sum_eq_zero fun i hi => ?_
      have him : i.1 ≤ m.1 := Finset.le_max' S i hi
      simp [show j ≠ i.1 by omega]
    exact le_trans hle (by omega)
  have hinner : ∀ x : CycElem r,
      (∑ y : CycElem r, boolSign (cycDot (cycSum L (fun i => cycPow x i.1)) y)) =
        if P.eval (cycToField x) = 0 then (2 : ℚ) ^ (2 * 3 ^ r) else 0 := fun x => by
    rw [hP_eval x]
    have hiff : cycToField (cycSum L (fun i => cycPow x i.1)) = 0 ↔
        cycSum L (fun i => cycPow x i.1) = cycZero r := by
      rw [← cycToField_zero r]; exact (cycToField_bijective r).1.eq_iff
    by_cases hz : cycToField (cycSum L (fun i => cycPow x i.1)) = 0
    · have hc0 := hiff.mp hz
      rw [ite_eq_left hz, hc0]
      simp only [cycDot_zero_left]
      have h1 : boolSign false = 1 := rfl
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1, mul_one]
      have hc : Fintype.card (CycElem r) = 2 ^ (2 * 3 ^ r) := by
        simp [CycElem, Fintype.card_pi, Fintype.card_bool]
      rw [hc]; norm_cast
    · rw [ite_eq_right hz]
      exact sum_boolSign_cycDot_eq_zero (fun h => hz (hiff.mpr h))
  simp_rw [hinner]
  let rootSet := Finset.univ.filter (fun x : CycElem r => P.eval (cycToField x) = 0)
  have hroot_card : rootSet.card ≤ n - 1 := by
    have hinj : Set.InjOn (@cycToField r) (rootSet : Set (CycElem r)) :=
      fun _ _ _ _ h => (cycToField_bijective r).1 h
    have hsub : rootSet.image (@cycToField r) ⊆ P.roots.toFinset := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      exact (Finset.mem_filter.mp hx).2
    calc rootSet.card = (rootSet.image (@cycToField r)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ n - 1 := hP_deg
  have hsum_val :
      (∑ x : CycElem r, if P.eval (cycToField x) = 0 then (2 : ℚ) ^ (2 * 3 ^ r) else 0) =
        (rootSet.card : ℚ) * (2 : ℚ) ^ (2 * 3 ^ r) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_val, abs_of_nonneg (by positivity), ← one_div]
  have hrcQ : (rootSet.card : ℚ) ≤ ((n - 1 : Nat) : ℚ) := by exact_mod_cast hroot_card
  have hpos2 : (0 : ℚ) < (2 : ℚ) ^ (2 * 3 ^ r) := by positivity
  have hne2 : ((2 : ℚ) ^ (2 * 3 ^ r)) ≠ 0 := ne_of_gt hpos2
  calc
    1 / ((2 : ℚ) ^ (2 * 3 ^ r)) ^ 2 * ((rootSet.card : ℚ) * (2 : ℚ) ^ (2 * 3 ^ r))
        = (rootSet.card : ℚ) / (2 : ℚ) ^ (2 * 3 ^ r) := by field_simp [hne2]
    _ ≤ ((n - 1 : Nat) : ℚ) / (2 : ℚ) ^ (2 * 3 ^ r) :=
        div_le_div_of_nonneg_right hrcQ (le_of_lt hpos2)

/-- Smallest cyclotomic rank `r` with `d ≤ 2 * 3 ^ r`, computed via bounded recursion. -/
def cyclotomicRankAux (d : Nat) : Nat → Nat → Nat
  | 0, r => r
  | fuel + 1, r => if d ≤ 2 * 3 ^ r then r else cyclotomicRankAux d fuel (r + 1)

/-- Computable cyclotomic rank selector returning the smallest `r : Nat` with `d ≤ 2 * 3 ^ r`. -/
def cyclotomicRank (d : Nat) : Nat :=
  cyclotomicRankAux d d 0

private theorem le_two_mul_three_pow (r : Nat) : r ≤ 2 * 3 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
      have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
      rw [pow_succ]; omega

private theorem cyclotomicRankAux_spec (d : Nat) :
    ∀ (fuel r : Nat), d ≤ 2 * 3 ^ (r + fuel) →
      (∀ s < r, 2 * 3 ^ s < d) →
      d ≤ 2 * 3 ^ (cyclotomicRankAux d fuel r) ∧
      (cyclotomicRankAux d fuel r = 0 ∨ 2 * 3 ^ (cyclotomicRankAux d fuel r - 1) < d)
  | 0, r, hle, hmin => by
      dsimp only [cyclotomicRankAux]
      refine ⟨by simpa using hle, ?_⟩
      by_cases hr : r = 0
      · exact Or.inl hr
      · exact Or.inr (hmin (r - 1) (by omega))
  | fuel + 1, r, hle, hmin => by
      dsimp only [cyclotomicRankAux]
      by_cases hd : d ≤ 2 * 3 ^ r
      · rw [ite_eq_left hd]
        refine ⟨hd, ?_⟩
        by_cases hr : r = 0
        · exact Or.inl hr
        · exact Or.inr (hmin (r - 1) (by omega))
      · rw [ite_eq_right hd]
        have hlt : 2 * 3 ^ r < d := by omega
        apply cyclotomicRankAux_spec d fuel (r + 1)
          (by rwa [show r + 1 + fuel = r + (fuel + 1) by omega])
        intro s hs
        by_cases hsr : s = r
        · subst hsr; exact hlt
        · exact hmin s (by omega)

/-- **Cyclotomic Rank Bounds (`d ≤ 2 * 3 ^ r` and seed length `4 * 3 ^ r ≤ max 4 (6 * d)`):**
Selecting `r = cyclotomicRank d` satisfies `d ≤ 2 * 3 ^ r` and overshoots by at most a factor
of `3`, yielding seed length `4 * 3 ^ r ≤ 6 * d` for every `d ≥ 1`. -/
theorem cyclotomicRank_bounds (d : Nat) :
    d ≤ 2 * 3 ^ (cyclotomicRank d) ∧
    2 * 3 ^ (cyclotomicRank d) ≤ max 2 (3 * d) ∧
    4 * 3 ^ (cyclotomicRank d) ≤ max 4 (6 * d) := by
  unfold cyclotomicRank
  have htop : d ≤ 2 * 3 ^ (0 + d) := by simpa using le_two_mul_three_pow d
  obtain ⟨hge, hmin⟩ := cyclotomicRankAux_spec d d 0 htop (fun _ hs => by omega)
  set r := cyclotomicRankAux d d 0
  refine ⟨hge, ?_, ?_⟩
  · rcases hmin with h0 | hlt
    · rw [h0]; simp
    · have hpos : 1 ≤ r := by
        by_contra hc; have h0 : r = 0 := by omega
        rw [h0] at hlt hge; simp at hlt hge; omega
      have hpow : 2 * 3 ^ r = 3 * (2 * 3 ^ (r - 1)) := by
        have hr : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr, pow_succ]
        ring
      rw [hpow]
      exact le_trans (by omega : 3 * (2 * 3 ^ (r - 1)) ≤ 3 * d) (le_max_right _ _)
  · rcases hmin with h0 | hlt
    · rw [h0]; simp
    · have hpos : 1 ≤ r := by
        by_contra hc; have h0 : r = 0 := by omega
        rw [h0] at hlt hge; simp at hlt hge; omega
      have hpow : 4 * 3 ^ r = 6 * (2 * 3 ^ (r - 1)) := by
        have hr : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr, pow_succ]
        ring
      rw [hpow]
      exact le_trans (by omega : 6 * (2 * 3 ^ (r - 1)) ≤ 6 * d) (le_max_right _ _)

/-- **Explicit Parameterized Computable `ε`-Biased Generator (`cyclotomicAGHP_for_degree`):**
Given `n : Nat` and target degree `d : Nat`, sets `r = cyclotomicRank d`, achieving exact bias
`≤ (n - 1) / 2 ^ d` with computable seed length `4 * 3 ^ r ≤ max 4 (6 * d)`. -/
theorem cyclotomicAGHP_for_degree (n d : Nat) :
    let r := cyclotomicRank d
    4 * 3 ^ r ≤ max 4 (6 * d) ∧
    IsEpsBiased
      (mapDist (cyclotomicAGHPGen r n) (unifDist (Fin (4 * 3 ^ r) → Bool)))
      (((n - 1 : Nat) : ℚ) / (2 : ℚ) ^ d) := by
  intro r
  obtain ⟨hge, _, hseed⟩ := cyclotomicRank_bounds d
  refine ⟨hseed, (cyclotomicAGHPGen_isEpsBiased r n).mono ?_⟩
  have hpow : (2 : ℚ) ^ d ≤ (2 : ℚ) ^ (2 * 3 ^ r) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hge
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow

/-- Polynomial bit-operation count for generating `n` bits via iterative powering
`x^0, x^1, ..., x^{n-1}` over `𝔽_2[x] / (Φ_{3^{r+1}}(x))` (degree `k = 2 * 3 ^ r`):
`n * (k * (k + 1) + 2 * k)`. -/
def cyclotomicAGHPBitOps (r n : Nat) : Nat :=
  let k := 2 * 3 ^ r
  n * (k * (k + 1) + 2 * k)

/-- Explicit polynomial bound on `cyclotomicAGHPBitOps`: for `r = cyclotomicRank d` (`1 ≤ d`),
total bit operations are at most `18 * n * d ^ 2`. -/
theorem cyclotomicAGHPBitOps_le (n d : Nat) (hd : 1 ≤ d) :
    cyclotomicAGHPBitOps (cyclotomicRank d) n ≤ 18 * n * d ^ 2 := by
  unfold cyclotomicAGHPBitOps
  obtain ⟨_, hk_le, _⟩ := cyclotomicRank_bounds d
  have hk3 : 2 * 3 ^ (cyclotomicRank d) ≤ 3 * d := by
    have : max 2 (3 * d) = 3 * d := max_eq_right (by omega)
    omega
  set k := 2 * 3 ^ (cyclotomicRank d)
  have hstep : k * (k + 1) + 2 * k ≤ 18 * d ^ 2 := by
    have h1 : k * k ≤ (3 * d) * (3 * d) := Nat.mul_le_mul hk3 hk3
    have h2 : 3 * k ≤ 9 * d := by omega
    have h3 : 9 * d ≤ 9 * d ^ 2 := by nlinarith
    nlinarith
  calc n * (k * (k + 1) + 2 * k) ≤ n * (18 * d ^ 2) := Nat.mul_le_mul_left n hstep
    _ = 18 * n * d ^ 2 := by ring

/-- Concrete kernel-checked `decide` witness for `r = 1` (`𝔽_{64} = 𝔽_2[x]/(x^6 + x^3 + 1)`):
verifies `x^6 = x^3 + 1`, `x^9 = 1`, `x^3 ≠ 1`, exact `cyclotomicAGHPGen 1 8` output bits,
and `cyclotomicRank 6 = 1`. -/
theorem cyclotomic_r1_concrete_witness :
    let x : CycElem 1 := fun i => decide (i.1 = 1)
    let x3 : CycElem 1 := fun i => decide (i.1 = 3)
    let x3p1 : CycElem 1 := fun i => decide (i.1 = 0 ∨ i.1 = 3)
    cycPow x 6 = x3p1 ∧
    cycPow x 9 = cycOne 1 ∧
    cycPow x 3 = x3 ∧
    cycPow x 3 ≠ cycOne 1 ∧
    cyclotomicAGHPGen 1 8 (fun j => decide (j.1 = 1 ∨ j.1 = 6)) 0 = true ∧
    cyclotomicAGHPGen 1 8 (fun j => decide (j.1 = 1 ∨ j.1 = 6)) 6 = true ∧
    cyclotomicRank 6 = 1 := by
  decide

end ComputableCyclotomicAGHP

end PNP.DETT09SmallBiasSandwichCore
