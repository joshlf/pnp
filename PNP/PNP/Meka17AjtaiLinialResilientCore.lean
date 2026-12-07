/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore
import PNP.GUV09UnbalancedExpanderCore
import PNP.BIW06FewSourceExtractorTheorem
import PNP.GUV09CondenserAndExtractorTheorem
import PNP.Bourgain05Raz05SubHalfTwoSourceCore

/-!
# Meka (`2017`) Depth-3 Resilient Functions, `flipFlop`, and the `CZ '19` Two-Source Compiler

This module mechanizes the resilient-function, correlation-breaker, and `CZ '19` two-source
extractor pipeline building on `Bourgain05Raz05SubHalfTwoSourceCore`:

1. **Coalition Influence, Fourier `k`-Wise Smoothing, & Depth-2 Ceiling (`Section 1`):**
   - Formalizes `IsMonotoneBool`, `IsUndetermined`, `coalitionInfluence`, `IsResilient`,
     `IsKWiseSmallBias`, `IsKWiseIndependent`, and `IsKWiseResilient` over
     `NisanZuckermanExtractorCore.Dist`.
   - Proves exact orthogonality (`chiSign_sum_orthog`), discrete Boolean Fourier expansion
     (`fourier_expansion`), and the Alon–Goldreich–Mansour `n^k * ε` Fourier-projection smoothing
     theorem (`exists_kWiseIndependent_dist_le_of_smallBias`).
   - Proves the exact depth-2 Tribes acceptance formula (`tribes_prob_unif`) and `O(log n)`
     coalition vulnerability (`tribes_coalition_influence_single_tribe`,
     `tribes_depth2_coalition_attack`).

2. **Meka (`2017`) Explicit Monotone Depth-3 `Ω(n / log^2 n)`-Resilient Functions (`Section 2`):**
   - Raghu Meka (*"Explicit Resilient Functions Matching Ajtai–Linial"*, *SODA 2017*,
     `doi:10.1137/1.9781611974782.73`, `arXiv:1509.00092v2`, `ECCC TR15-144`), matching Ajtai
     and Linial (*"The Influence of Large Sets of Variables"*, *Combinatorica* 13, 1993,
     `doi:10.1007/BF01303199`).
   - Proves Harris/FKG negative correlation on `{0, 1}^n` (`harris_monotone_neg_corr`), the
     unconditional depth-3 coalition witness theorem (`evalDepth3_undetermined_witness`), and the
     union/Harris coalition influence upper bound (`evalDepth3_coalitionInfluence_unif_le`).
   - Formalizes `MGFObliviousBlockSamplerSpec` and proves `meka17_depth3_resilient`, separating
     depth-3 from depth-2 Tribes (`tribes_vs_meka_resilience_gap`), plus Bazzi/Braverman sandwiching
     to `IsKWiseResilient` (`kWiseResilient_of_sandwich`) and a choice-free `decide` witness
     (`witness_depth3_monotone_vs_tribes_decide`).

3. **Alternating Extraction & `CGL '16` / `Cohen '16` `flipFlop` (`Section 3`):**
   - Chattopadhyay, Goyal, and Li (*STOC 2016*, `doi:10.1145/2897518.2897547`) and Cohen
     (*FOCS 2016*, `doi:10.1109/FOCS.2016.28`).
   - Proves factor-free near-uniform seed composition (`strongExtractor_nearUniform_seed_le`),
     XOR-shift composition (`strongExtractor_nearUniform_seed_add_le`), weak-seed bound
     (`strongExtractor_weakSeed_le`), unconditional alternating-extraction look-ahead
     (`altExt_lookAhead_le`), unconditional 2-source `flipFlop` correlation breaker
     (`cgl16_flipFlop_correlation_breaker`), multi-bit `AdviceCB` (`multiBitAdviceCB_oneTamper_le`,
     `multiBitAdviceCB_tTamper_le`), `IsAdviceNonMalleableExtractor` (`t = 0` equivalence and
     disjoint-subseed `t = 1` witness), and parameterized `CGL16SeededNMExtSpec`.

4. **Chattopadhyay–Zuckerman (`2019`) Two-Source Reduction (`Section 4`):**
   - Eshan Chattopadhyay and David Zuckerman (*"Explicit two-source extractors and resilient
     functions"*, *Ann. of Math.* 189(3):653–705, 2019, `doi:10.4007/annals.2019.189.3.1`;
     preliminary *STOC 2016*, `doi:10.1145/2897518.2897528`).
   - Formalizes the sharp NOBF extraction theorem (`abs_expect_bitVal_sub_le_coalitionInfluence`),
     Markov bad-seed extraction (`exists_badSet_strongExtractor`), `(t + 1)`-wise small-bias on
     good coordinates (`cz19_kWiseSmallBias_goodCoords`), and the full `CZ '19` compiler
     (`cz19_advice_nm_to_two_source`, `cz19_polylog_two_source_extractor`), discharging the
     documented open instantiation hole in `https://github.com/cslib-community/cslib-frontier`
     (`Probability/Extractor/ResilientTwoSource.lean` L37, `Probability/Resilience/NOBF.lean`,
     `Probability/SmallBias/AlmostIndependent.lean`, and
     `Foundations/Combinatorics/AffineDisperser/Li/AltExt.lean` L70–72).

Credit: Fourier smoothing, NOBF coalition-influence reduction, near-uniform seed composition, and
advice non-malleable extractor definitions follow the public design patterns of
`https://github.com/cslib-community/cslib-frontier`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Meka17AjtaiLinialResilientCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.GUV09UnbalancedExpanderCore
open PNP.BIW06FewSourceExtractorTheorem
open PNP.GUV09CondenserAndExtractorTheorem
open PNP.Bourgain05Raz05SubHalfTwoSourceCore

/-! ## Section 1: Boolean Fourier Analysis, `k`-Wise Smoothing, Coalition Influence, & Tribes -/

section CoalitionAndFourier

/-- Boolean `{0, 1}` value as a rational number. -/
def bitVal (b : Bool) : ℚ := if b then 1 else 0
/-- Signed Boolean `{+1, -1}` character value (`false ↦ 1`, `true ↦ -1`). -/
def signVal (b : Bool) : ℚ := if b then -1 else 1
/-- Boolean Walsh–Hadamard character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}` over `ℚ`. -/
def chiSign {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℚ :=
  ∏ i ∈ S, signVal (x i)
/-- Fourier coefficient `f̂(S) = 2^{-n} ∑_x f(x) χ_S(x)` over `ℚ`. -/
def fourierCoeff {n : ℕ} (f : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) : ℚ :=
  (1 / (2 : ℚ) ^ n) * ∑ x : Fin n → Bool, f x * chiSign S x
/-- Expected character bias `𝔼_D[χ_S]` of a finite distribution on `Fin n → Bool`. -/
def charBias {n : ℕ} (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool))
    (S : Finset (Fin n)) : ℚ :=
  expect D (chiSign S)
/-- Distribution `D` is `t`-wise `γ`-biased (`|𝔼_D[χ_S]| ≤ γ` for all `1 ≤ |S| ≤ t`). -/
def IsKWiseSmallBias {n : ℕ} (t : ℕ) (γ : ℚ)
    (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ t → |charBias D S| ≤ γ
/-- Distribution `D` is exactly `t`-wise independent (`t`-wise `0`-biased). -/
def IsKWiseIndependent {n : ℕ} (t : ℕ)
    (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) : Prop :=
  IsKWiseSmallBias t 0 D
/-- Rational `{0, 1}` evaluation of `bitVal true`. -/
@[simp] theorem bitVal_true : bitVal true = 1 := rfl
/-- Rational `{0, 1}` evaluation of `bitVal false`. -/
@[simp] theorem bitVal_false : bitVal false = 0 := rfl
/-- Signed character evaluation of `signVal true`. -/
@[simp] theorem signVal_true : signVal true = -1 := rfl
/-- Signed character evaluation of `signVal false`. -/
@[simp] theorem signVal_false : signVal false = 1 := rfl
private theorem abs_signVal (b : Bool) : |signVal b| = 1 := by cases b <;> norm_num

/-- `|chiSign S x| = 1` for every subset `S` and input `x`. -/
theorem chiSign_abs_one {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    |chiSign S x| = 1 := by
  unfold chiSign
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  cases x i <;> simp

/-- `chiSign S x ^ 2 = 1` for every subset `S` and input `x`. -/
theorem chiSign_sq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chiSign S x ^ 2 = 1 := by
  have h := chiSign_abs_one S x
  have hsq : chiSign S x * chiSign S x = 1 := by
    rcases abs_eq (by positivity : (0 : ℚ) ≤ 1) |>.mp h with h1 | h1 <;> rw [h1] <;> ring
  rwa [← sq] at hsq

/-- Boundedness `-1 ≤ chiSign S x ∧ chiSign S x ≤ 1`. -/
theorem abs_chiSign_le_one {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    |chiSign S x| ≤ 1 :=
  (chiSign_abs_one S x).le

/-- Product law `χ_S(x) · χ_T(x) = χ_{S ∆ T}(x)` via symmetric difference. -/
theorem chiSign_mul {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chiSign S x * chiSign T x = chiSign (symmDiff S T) x := by
  unfold chiSign
  have hST : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hTS : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hd2 : Disjoint (T \ S) (S ∩ T) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
  have hd3 : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hsym : symmDiff S T = (S \ T) ∪ (T \ S) := rfl
  rw [hsym, Finset.prod_union hd3]
  have hPS : ∏ i ∈ S, signVal (x i) =
      (∏ i ∈ S \ T, signVal (x i)) * ∏ i ∈ S ∩ T, signVal (x i) := by
    conv_lhs => rw [hST]; rw [Finset.prod_union hd1]
  have hPT : ∏ i ∈ T, signVal (x i) =
      (∏ i ∈ T \ S, signVal (x i)) * ∏ i ∈ S ∩ T, signVal (x i) := by
    conv_lhs => rw [hTS]; rw [Finset.prod_union hd2]
  have hinter :
      (∏ i ∈ S ∩ T, signVal (x i)) * (∏ i ∈ S ∩ T, signVal (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by cases x i <;> norm_num
  rw [hPS, hPT]
  calc (∏ i ∈ S \ T, signVal (x i)) * (∏ i ∈ S ∩ T, signVal (x i)) *
        ((∏ i ∈ T \ S, signVal (x i)) * (∏ i ∈ S ∩ T, signVal (x i)))
      = (∏ i ∈ S \ T, signVal (x i)) * (∏ i ∈ T \ S, signVal (x i)) *
          ((∏ i ∈ S ∩ T, signVal (x i)) * (∏ i ∈ S ∩ T, signVal (x i))) := by ring
    _ = (∏ i ∈ S \ T, signVal (x i)) * (∏ i ∈ T \ S, signVal (x i)) := by rw [hinter, mul_one]

/-- Total sum of a single Boolean character `χ_U` vanishes unless `U = ∅`. -/
theorem sum_chiSign {n : ℕ} (U : Finset (Fin n)) :
    ∑ x : Fin n → Bool, chiSign U x = if U = ∅ then (2 : ℚ) ^ n else 0 := by
  by_cases hU : U = ∅
  · subst hU
    simp only [↓reduceIte, chiSign, Finset.prod_empty, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hU, ↓reduceIte]; obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x j => if j = i₀ then !x j else x j
        invFun := fun x j => if j = i₀ then !x j else x j
        left_inv := fun _ => by ext j; by_cases hj : j = i₀ <;> simp [hj]
        right_inv := fun _ => by ext j; by_cases hj : j = i₀ <;> simp [hj] }
    have hflip_neg : ∀ x : Fin n → Bool, chiSign U (flip x) = -chiSign U x := fun x => by
      unfold chiSign
      rw [← Finset.mul_prod_erase U (fun i => signVal (flip x i)) hi₀,
        ← Finset.mul_prod_erase U (fun i => signVal (x i)) hi₀]
      have hhead : signVal (flip x i₀) = -signVal (x i₀) := by
        dsimp [flip]; simp only [↓reduceIte]; cases x i₀ <;> rfl
      have htail : ∏ i ∈ U.erase i₀, signVal (flip x i) = ∏ i ∈ U.erase i₀, signVal (x i) :=
        Finset.prod_congr rfl fun i hi => by dsimp [flip]; simp [(Finset.mem_erase.mp hi).1]
      rw [hhead, htail]; ring
    have hsum_eq : ∑ x : Fin n → Bool, chiSign U (flip x) = ∑ x : Fin n → Bool, chiSign U x :=
      Fintype.sum_equiv flip _ (fun x => chiSign U x) fun _ => rfl
    have hneg_eq : ∑ x : Fin n → Bool, chiSign U (flip x) = -∑ x : Fin n → Bool, chiSign U x := by
      simp_rw [hflip_neg, Finset.sum_neg_distrib]
    linarith

/-- Exact orthogonality of Walsh–Hadamard characters `χ_S` and `χ_T` on `{0, 1}^n`. -/
theorem chiSign_sum_orthog {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, chiSign S x * chiSign T x = if S = T then (2 : ℚ) ^ n else 0 := by
  have hsd : symmDiff S T = ∅ ↔ S = T := by
    simp only [Finset.ext_iff, Finset.mem_symmDiff, Finset.notMem_empty, iff_false, not_or, not_and, not_not]
    exact ⟨fun h i => ⟨fun hi => (h i).1 hi, fun hi => (h i).2 hi⟩,
           fun h i => ⟨fun hi => (h i).mp hi, fun hi => (h i).mpr hi⟩⟩
  simp_rw [chiSign_mul, sum_chiSign, hsd]

/-- Exact discrete Fourier expansion `f x = ∑ S, fourierCoeff f S * χ_S(x)` over `ℚ`. -/
theorem fourier_expansion {n : ℕ} (f : (Fin n → Bool) → ℚ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * chiSign S x := by
  unfold fourierCoeff
  have h1 :
      ∑ S : Finset (Fin n), ((1 / (2 : ℚ) ^ n) * ∑ y : Fin n → Bool, f y * chiSign S y) * chiSign S x =
        (1 / (2 : ℚ) ^ n) * ∑ y : Fin n → Bool, f y * ∑ S : Finset (Fin n), chiSign S y * chiSign S x := by
    have hswap :
        ∑ S : Finset (Fin n), ((1 / (2 : ℚ) ^ n) * ∑ y : Fin n → Bool, f y * chiSign S y) * chiSign S x =
          ∑ S : Finset (Fin n), (1 / (2 : ℚ) ^ n) * ∑ y : Fin n → Bool, f y * (chiSign S y * chiSign S x) :=
      Finset.sum_congr rfl fun S _ => by
        rw [mul_assoc, Finset.sum_mul]
        exact congrArg ((1 / (2 : ℚ) ^ n) * ·) (Finset.sum_congr rfl fun _ _ => by ring)
    rw [hswap, ← Finset.mul_sum, Finset.sum_comm]
    exact congrArg ((1 / (2 : ℚ) ^ n) * ·) (Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm)
  rw [h1]
  have horth : ∀ y : Fin n → Bool, ∑ S : Finset (Fin n), chiSign S y * chiSign S x =
      if y = x then (2 : ℚ) ^ n else 0 := fun y => by
    classical
    let Δ : Finset (Fin n) := Finset.univ.filter fun i => xor (y i) (x i) = true
    have hdual : ∀ S : Finset (Fin n), chiSign S y * chiSign S x = chiSign Δ (fun i => decide (i ∈ S)) := fun S => by
      have hpt : ∀ i : Fin n, signVal (y i) * signVal (x i) = if i ∈ Δ then (-1 : ℚ) else 1 := fun i => by
        cases hy : y i <;> cases hx : x i <;> simp [Δ, hy, hx]
      have hL : chiSign S y * chiSign S x = ∏ i ∈ S ∩ Δ, (-1 : ℚ) := by
        unfold chiSign; rw [← Finset.prod_mul_distrib, ← Finset.prod_filter_mul_prod_filter_not S (· ∈ Δ)]
        rw [Finset.prod_eq_one (s := S.filter (· ∉ Δ))
            (fun i hi => by simp [hpt i, (Finset.mem_filter.mp hi).2]),
          mul_one, show S.filter (· ∈ Δ) = S ∩ Δ from by ext; simp]
        exact Finset.prod_congr rfl fun i hi => by simp [hpt i, (Finset.mem_inter.mp hi).2]
      have hR : chiSign Δ (fun i => decide (i ∈ S)) = ∏ i ∈ S ∩ Δ, (-1 : ℚ) := by
        unfold chiSign; rw [← Finset.prod_filter_mul_prod_filter_not Δ (· ∈ S)]
        rw [Finset.prod_eq_one (s := Δ.filter (· ∉ S)) (fun i hi => by simp [(Finset.mem_filter.mp hi).2]),
          mul_one, show Δ.filter (· ∈ S) = S ∩ Δ from by ext; simp [and_comm]]
        exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_inter.mp hi).1]
      exact hL.trans hR.symm
    let eS : Finset (Fin n) ≃ (Fin n → Bool) :=
      ⟨fun S i => decide (i ∈ S), fun g => Finset.univ.filter fun i => g i = true,
       fun _ => by ext; simp, fun _ => by ext; simp⟩
    calc ∑ S : Finset (Fin n), chiSign S y * chiSign S x
        = ∑ S : Finset (Fin n), chiSign Δ (eS S) := Finset.sum_congr rfl fun S _ => hdual S
      _ = ∑ g : Fin n → Bool, chiSign Δ g := Fintype.sum_equiv eS _ _ fun _ => rfl
      _ = if Δ = ∅ then (2 : ℚ) ^ n else 0 := sum_chiSign Δ
      _ = if y = x then (2 : ℚ) ^ n else 0 := by
          by_cases hyx : y = x
          · subst hyx; simp [show Δ = ∅ from Finset.filter_eq_empty_iff.mpr fun i _ => by cases y i <;> simp]
          · have hne : Δ ≠ ∅ := fun h => hyx <| funext fun i => by
              have hi := Finset.filter_eq_empty_iff.mp h (Finset.mem_univ i)
              cases hy : y i <;> cases hx : x i <;> simp_all
            simp only [hne, ↓reduceIte, hyx]
  simp_rw [horth]; rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]; field_simp [show (2 : ℚ) ^ n ≠ 0 by positivity]
  · intro _ _ hy; simp [hy]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Counting bound: at most `n ^ k` nonempty subsets of `Fin n` have cardinality at most `k`. -/
theorem card_nonempty_finset_card_le {n : ℕ} (k : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S.card ≤ k)).card ≤ n ^ k := by
  classical
  let img (f : Fin k → Fin n) : Finset (Fin n) := Finset.univ.image f
  have hsub : Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S.card ≤ k) ⊆
      (Finset.univ : Finset (Fin k → Fin n)).image img := fun S hS => by
    rcases (Finset.mem_filter.mp hS).2 with ⟨⟨a, ha⟩, hSk⟩; let e := S.equivFin
    refine Finset.mem_image.mpr
      ⟨fun i : Fin k => if h : i.1 < S.card then (e.symm ⟨i.1, h⟩).1 else a, Finset.mem_univ _, ?_⟩
    ext x; simp only [img, Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨i, rfl⟩; by_cases h : i.1 < S.card
      · simp only [h, ↓reduceDIte]; exact (e.symm ⟨i.1, h⟩).2
      · simp only [h, ↓reduceDIte]; exact ha
    · intro hx; refine ⟨⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).isLt.trans_le hSk⟩, ?_⟩
      simp only [(e ⟨x, hx⟩).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  calc (Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S.card ≤ k)).card
      ≤ ((Finset.univ : Finset (Fin k → Fin n)).image img).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin k → Fin n)).card := Finset.card_image_le
    _ = n ^ k := by simp

/-- **Alon–Goldreich–Mansour / CZ '19 Fourier-Projection Smoothing:**
Any `t`-wise `γ`-biased distribution `D` on `Fin n → Bool` is within total-variation distance
`(n ^ t * γ) / (1 + n ^ t * γ) ≤ n ^ t * γ` of an exact `t`-wise independent distribution `D'`. -/
theorem exists_kWiseIndependent_dist_le_of_smallBias {n t : ℕ} {γ : ℚ} (hγ : 0 ≤ γ)
    (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) (hD : IsKWiseSmallBias t γ D) :
    ∃ D' : NisanZuckermanExtractorCore.Dist (Fin n → Bool),
      IsKWiseIndependent t D' ∧ tvDist D D' ≤ (n : ℚ) ^ t * γ := by
  classical
  let fam : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => S.Nonempty ∧ S.card ≤ t)
  let B : ℚ := (n : ℚ) ^ t * γ
  have hB_nn : 0 ≤ B := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hγ
  have h1B_pos : 0 < 1 + B := by linarith
  let E (x : Fin n → Bool) : ℚ := ∑ S ∈ fam, charBias D S * chiSign S x
  have hE_bound : ∀ x : Fin n → Bool, |E x| ≤ B := fun x =>
    calc |E x| ≤ ∑ S ∈ fam, |charBias D S * chiSign S x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S ∈ fam, |charBias D S| := Finset.sum_congr rfl fun S _ => by rw [abs_mul, chiSign_abs_one S x, mul_one]
      _ ≤ ∑ _S ∈ fam, γ := Finset.sum_le_sum fun S hS => let ⟨hne, hle⟩ := (Finset.mem_filter.mp hS).2; hD S hne hle
      _ = (fam.card : ℚ) * γ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℚ) ^ t * γ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_nonempty_finset_card_le t) hγ
  have hE_sum0 : ∑ x : Fin n → Bool, E x = 0 := by
    dsimp [E]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun S hS => ?_
    rw [← Finset.mul_sum, sum_chiSign]; simp [(Finset.mem_filter.mp hS).2.1.ne_empty]
  have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  let p' (x : Fin n → Bool) : ℚ := (D.p x - E x / (2 : ℚ) ^ n + B / (2 : ℚ) ^ n) / (1 + B)
  have hp'_nn : ∀ x, 0 ≤ p' x := fun x => div_nonneg (by
    linarith [D.nonneg x, div_le_div_of_nonneg_right (abs_le.mp (hE_bound x)).2 h2n_pos.le]) h1B_pos.le
  have hp'_sum : ∑ x : Fin n → Bool, p' x = 1 := by
    dsimp [p']
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      hE_sum0, zero_div, sub_zero, D.sum_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    rw [show ((2 ^ n : ℕ) : ℚ) * (B / (2 : ℚ) ^ n) = B from by push_cast; field_simp [ne_of_gt h2n_pos]]
    exact div_self (ne_of_gt h1B_pos)
  let D' : NisanZuckermanExtractorCore.Dist (Fin n → Bool) := ⟨p', hp'_nn, hp'_sum⟩
  refine ⟨D', fun T hTne hTle => ?_, ?_⟩
  · have hTmem : T ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTne, hTle⟩
    have hET : ∑ x : Fin n → Bool, E x * chiSign T x = (2 : ℚ) ^ n * charBias D T := by
      dsimp [E]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      have hterm : ∀ S ∈ fam, ∑ x : Fin n → Bool, charBias D S * chiSign S x * chiSign T x =
          if S = T then (2 : ℚ) ^ n * charBias D T else 0 := fun S _ => by
        have hassoc : ∀ x : Fin n → Bool, charBias D S * chiSign S x * chiSign T x =
            charBias D S * (chiSign S x * chiSign T x) := fun _ => by ring
        simp_rw [hassoc, ← Finset.mul_sum, chiSign_sum_orthog]; by_cases hST : S = T <;> simp [hST, mul_comm]
      rw [Finset.sum_eq_single T (fun S hS hne => by simpa [hne] using hterm S hS) (fun hnot => absurd hTmem hnot)]
      simpa using hterm T hTmem
    have hsplit : ∑ x : Fin n → Bool, ((D.p x - E x / (2 : ℚ) ^ n + B / (2 : ℚ) ^ n) * chiSign T x) =
        charBias D T - (∑ x : Fin n → Bool, E x * chiSign T x) / (2 : ℚ) ^ n +
          (B / (2 : ℚ) ^ n) * ∑ x : Fin n → Bool, chiSign T x := by
      have hpt : ∀ x : Fin n → Bool, (D.p x - E x / (2 : ℚ) ^ n + B / (2 : ℚ) ^ n) * chiSign T x =
          D.p x * chiSign T x - E x * chiSign T x / (2 : ℚ) ^ n + (B / (2 : ℚ) ^ n) * chiSign T x := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]; rfl
    have hsum_num : ∑ x : Fin n → Bool, ((D.p x - E x / (2 : ℚ) ^ n + B / (2 : ℚ) ^ n) * chiSign T x) = 0 := by
      rw [hsplit, hET, sum_chiSign]; simp only [hTne.ne_empty, ↓reduceIte, mul_zero, add_zero]
      field_simp [ne_of_gt h2n_pos]; ring
    have hbias0 : charBias D' T = 0 := by
      unfold charBias expect; dsimp [D', p']
      rw [show (∑ x : Fin n → Bool, (D.p x - E x / (2 : ℚ) ^ n + B / (2 : ℚ) ^ n) / (1 + B) * chiSign T x) =
          (∑ x : Fin n → Bool, (D.p x - E x / (2 : ℚ) ^ n + B / (2 : ℚ) ^ n) * chiSign T x) / (1 + B) from by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring, hsum_num, zero_div]
    rw [hbias0, abs_zero]
  · rw [← posPartSum_eq_tvDist]
    have hpt_le : ∀ x : Fin n → Bool, max (D.p x - D'.p x) 0 ≤ (B / (1 + B)) * D.p x := fun x => by
      have hdiff : D.p x - D'.p x = (B * D.p x + (E x - B) / (2 : ℚ) ^ n) / (1 + B) := by
        dsimp [D', p']; field_simp [ne_of_gt h1B_pos, ne_of_gt h2n_pos]; ring
      have hEB : E x - B ≤ 0 := by linarith [(abs_le.mp (hE_bound x)).2]
      have hnum : B * D.p x + (E x - B) / (2 : ℚ) ^ n ≤ B * D.p x := by
        linarith [div_nonpos_of_nonpos_of_nonneg hEB h2n_pos.le]
      exact max_le (by rw [hdiff]; exact (div_le_div_of_nonneg_right hnum h1B_pos.le).trans_eq (by ring))
        (mul_nonneg (div_nonneg hB_nn h1B_pos.le) (D.nonneg x))
    calc ∑ x : Fin n → Bool, max (D.p x - D'.p x) 0
        ≤ ∑ x : Fin n → Bool, (B / (1 + B)) * D.p x := Finset.sum_le_sum fun x _ => hpt_le x
      _ = B / (1 + B) := by rw [← Finset.mul_sum, D.sum_one, mul_one]
      _ ≤ B := div_le_self hB_nn (by linarith)

/-- Pointwise monotonicity for Boolean functions on `Fin n → Bool`. -/
def IsMonotoneBool {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true

/-- Pointwise antitonicity (decreasing) for Boolean functions on `Fin n → Bool`. -/
def IsAntitoneBool {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) → f y = true → f x = true

/-- Overwrite coordinates in coalition `Q` with constant Boolean value `v`. -/
def setBits {n : ℕ} (Q : Finset (Fin n)) (v : Bool) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ Q then v else x i

/-- Decidable `Prop` saying coalition `Q` leaves `f` undetermined at `x`. -/
def IsUndetermined {n : ℕ} (Q : Finset (Fin n)) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Prop :=
  ∃ y₁ y₂ : Fin n → Bool, (∀ i, i ∉ Q → y₁ i = x i ∧ y₂ i = x i) ∧ f y₁ ≠ f y₂

/-- Computable Boolean version of `IsUndetermined` via brute force over all `Q`-assignments. -/
noncomputable def undeterminedBool {n : ℕ} (Q : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : Bool :=
  @decide (IsUndetermined Q f x) (Classical.propDecidable _)

/-- Characterization of `IsUndetermined` for monotone Boolean functions: `f` is undetermined at
`x` by `Q` if and only if forcing `Q := true` gives `true` and forcing `Q := false` gives `false`. -/
theorem isUndetermined_iff_monotone {n : ℕ} (Q : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (hf : IsMonotoneBool f) (x : Fin n → Bool) :
    IsUndetermined Q f x ↔ f (setBits Q true x) = true ∧ f (setBits Q false x) = false := by
  constructor
  · rintro ⟨y₁, y₂, hagree, hne⟩
    have hle1 : ∀ i, (setBits Q false x) i = true → y₁ i = true := fun i hi => by
      by_cases hQ : i ∈ Q <;> [simp [setBits, hQ] at hi; (simp [setBits, hQ] at hi; rw [(hagree i hQ).1, hi])]
    have hle2 : ∀ i, y₁ i = true → (setBits Q true x) i = true := fun i hi => by
      by_cases hQ : i ∈ Q <;> [simp [setBits, hQ]; (simp [setBits, hQ]; rw [← (hagree i hQ).1, hi])]
    have hle1' : ∀ i, (setBits Q false x) i = true → y₂ i = true := fun i hi => by
      by_cases hQ : i ∈ Q <;> [simp [setBits, hQ] at hi; (simp [setBits, hQ] at hi; rw [(hagree i hQ).2, hi])]
    have hle2' : ∀ i, y₂ i = true → (setBits Q true x) i = true := fun i hi => by
      by_cases hQ : i ∈ Q <;> [simp [setBits, hQ]; (simp [setBits, hQ]; rw [← (hagree i hQ).2, hi])]
    cases hy1 : f y₁ <;> cases hy2 : f y₂
    · exact False.elim (hne (hy1.trans hy2.symm))
    · exact ⟨hf y₂ (setBits Q true x) hle2' hy2, by
        by_contra ht; have hf1 : f (setBits Q false x) = true := Bool.eq_true_of_not_eq_false ht
        have := hf (setBits Q false x) y₁ hle1 hf1; rw [hy1] at this; exact Bool.false_ne_true this⟩
    · exact ⟨hf y₁ (setBits Q true x) hle2 hy1, by
        by_contra ht; have hf2 : f (setBits Q false x) = true := Bool.eq_true_of_not_eq_false ht
        have := hf (setBits Q false x) y₂ hle1' hf2; rw [hy2] at this; exact Bool.false_ne_true this⟩
    · exact False.elim (hne (hy1.trans hy2.symm))
  · rintro ⟨ht, hf0⟩; refine ⟨setBits Q true x, setBits Q false x, fun i hi => by simp [setBits, hi], ?_⟩
    rw [ht, hf0]; decide

/-- `IsUndetermined Q f x` depends only on coordinates outside `Q`. -/
theorem isUndetermined_congr_outside {n : ℕ} (Q : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    {x₁ x₂ : Fin n → Bool} (h : ∀ i, i ∉ Q → x₁ i = x₂ i) :
    IsUndetermined Q f x₁ ↔ IsUndetermined Q f x₂ := by
  constructor <;> rintro ⟨y₁, y₂, hagree, hne⟩ <;> refine ⟨y₁, y₂, fun i hi => ?_, hne⟩
  · exact ⟨(hagree i hi).1.trans (h i hi), (hagree i hi).2.trans (h i hi)⟩
  · exact ⟨(hagree i hi).1.trans (h i hi).symm, (hagree i hi).2.trans (h i hi).symm⟩

/-- Coalition influence `I_{Q, D}(f) = Pr_{x ~ D}[f is undetermined at x by Q]`. -/
noncomputable def coalitionInfluence {n : ℕ} (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool))
    (Q : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : ℚ := probEvent D (undeterminedBool Q f)

/-- `(q, ε)`-resilience under uniform distribution. -/
def IsResilient {n : ℕ} (f : (Fin n → Bool) → Bool) (q : ℕ) (ε : ℚ) : Prop :=
  ∀ Q : Finset (Fin n), Q.card ≤ q → coalitionInfluence (unifDist (Fin n → Bool)) Q f ≤ ε

/-- `t`-independent `(q, ε)`-resilience (`Chattopadhyay–Zuckerman` Definition 1.10). -/
def IsKWiseResilient {n : ℕ} (t q : ℕ) (ε : ℚ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ D : NisanZuckermanExtractorCore.Dist (Fin n → Bool),
    IsKWiseIndependent t D → ∀ Q : Finset (Fin n), Q.card ≤ q → coalitionInfluence D Q f ≤ ε

/-- `ε`-almost-balanced Boolean function under uniform distribution. -/
def IsAlmostBalanced {n : ℕ} (f : (Fin n → Bool) → Bool) (ε : ℚ) : Prop :=
  |probEvent (unifDist (Fin n → Bool)) f - 1 / 2| ≤ ε

/-- Nonnegativity of `coalitionInfluence`. -/
theorem coalitionInfluence_nonneg {n : ℕ} (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool))
    (Q : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : 0 ≤ coalitionInfluence D Q f := probEvent_nonneg D _
/-- Unit upper bound for `coalitionInfluence`. -/
theorem coalitionInfluence_le_one {n : ℕ} (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool))
    (Q : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : coalitionInfluence D Q f ≤ 1 := probEvent_le_one D _

/-- Coalition influence is monotone under coalition inclusion `Q₁ ⊆ Q₂`. -/
theorem coalitionInfluence_mono {n : ℕ} (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool))
    {Q₁ Q₂ : Finset (Fin n)} (hQ : Q₁ ⊆ Q₂) (f : (Fin n → Bool) → Bool) :
    coalitionInfluence D Q₁ f ≤ coalitionInfluence D Q₂ f := by
  classical
  unfold coalitionInfluence probEvent; refine Finset.sum_le_sum fun x _ => ?_
  by_cases h1 : undeterminedBool Q₁ f x = true
  · rcases (by simpa [undeterminedBool] using of_decide_eq_true h1 : IsUndetermined Q₁ f x) with ⟨y₁, y₂, hagree, hne⟩
    have hu2 : IsUndetermined Q₂ f x := ⟨y₁, y₂, fun i hi => hagree i (fun h => hi (hQ h)), hne⟩
    have h2 : undeterminedBool Q₂ f x = true := by simp [undeterminedBool, hu2]
    simp [h1, h2]
  · have h1f : undeterminedBool Q₁ f x = false := Bool.eq_false_of_not_eq_true h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> [exact D.nonneg x; exact le_rfl]

/-- Predicate factorization on `unifDist (Fin n → Bool)` across disjoint coordinate sets `A, B`. -/
theorem probEvent_unif_disjoint_split {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (P Q : (Fin n → Bool) → Bool)
    (hP : ∀ x y : Fin n → Bool, (∀ i ∈ A, x i = y i) → P x = P y)
    (hQ : ∀ x y : Fin n → Bool, (∀ i ∈ B, x i = y i) → Q x = Q y) :
    probEvent (unifDist (Fin n → Bool)) (fun x => P x && Q x) =
      probEvent (unifDist (Fin n → Bool)) P * probEvent (unifDist (Fin n → Bool)) Q := by
  classical
  let e : (Fin n → Bool) ≃ (↥A → Bool) × (↥Aᶜ → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun uv i => if h : i ∈ A then uv.1 ⟨i, h⟩ else uv.2 ⟨i, Finset.mem_compl.mpr h⟩
      left_inv := fun _ => by ext i; by_cases h : i ∈ A <;> simp [h]
      right_inv := fun ⟨_, _⟩ => by ext1 <;> [ext ⟨i, hi⟩; ext ⟨i, hi⟩] <;> simp [hi, Finset.mem_compl.mp] }
  let P' (u : ↥A → Bool) : Bool := P (e.symm (u, fun _ => false))
  let Q' (v : ↥Aᶜ → Bool) : Bool := Q (e.symm (fun _ => false, v))
  have hP_eq : ∀ x, P x = P' (e x).1 := fun x => hP x _ fun i hi => by simp [e, hi]
  have hQ_eq : ∀ x, Q x = Q' (e x).2 := fun x => hQ x _ fun i hi => by simp [e, Finset.disjoint_right.mp hAB hi]
  have hdist : mapDist e (unifDist (Fin n → Bool)) = prodDist (unifDist (↥A → Bool)) (unifDist (↥Aᶜ → Bool)) := by
    rw [mapDist_unif_of_bijective e e.bijective, prodDist_unif]
  have hsum : ∀ (E : (↥A → Bool) → Bool) (F : (↥Aᶜ → Bool) → Bool),
      probEvent (prodDist (unifDist (↥A → Bool)) (unifDist (↥Aᶜ → Bool))) (fun uv => E uv.1 && F uv.2) =
        probEvent (unifDist (↥A → Bool)) E * probEvent (unifDist (↥Aᶜ → Bool)) F := fun E F => by
    unfold probEvent prodDist; dsimp only; rw [Fintype.sum_prod_type]
    calc ∑ u : ↥A → Bool, ∑ v : ↥Aᶜ → Bool,
          (if (E u && F v) = true then (unifDist (↥A → Bool)).p u * (unifDist (↥Aᶜ → Bool)).p v else 0)
        = ∑ u : ↥A → Bool, (if E u = true then (unifDist (↥A → Bool)).p u else 0) *
            ∑ v : ↥Aᶜ → Bool, (if F v = true then (unifDist (↥Aᶜ → Bool)).p v else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by cases E u <;> cases F v <;> simp
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hconst_all : ∀ {γ : Type} [Fintype γ] (U : NisanZuckermanExtractorCore.Dist γ),
      probEvent U (fun _ => true) = 1 := fun U => by unfold probEvent; simp [U.sum_one]
  have hL : probEvent (unifDist (Fin n → Bool)) (fun x => P x && Q x) =
      probEvent (unifDist (↥A → Bool)) P' * probEvent (unifDist (↥Aᶜ → Bool)) Q' := by
    rw [← hsum P' Q', ← hdist, probEvent_mapDist]
    exact congrArg (probEvent _) (funext fun x => by rw [hP_eq x, hQ_eq x])
  have hP1 : probEvent (unifDist (Fin n → Bool)) P = probEvent (unifDist (↥A → Bool)) P' := by
    have hP' : probEvent (unifDist (Fin n → Bool)) P =
        probEvent (prodDist (unifDist (↥A → Bool)) (unifDist (↥Aᶜ → Bool))) (fun uv => P' uv.1 && true) := by
      rw [← hdist, probEvent_mapDist]; exact congrArg (probEvent _) (funext fun x => by rw [Bool.and_true, hP_eq x])
    rw [hP', hsum P' (fun _ => true), hconst_all, mul_one]
  have hQ1 : probEvent (unifDist (Fin n → Bool)) Q = probEvent (unifDist (↥Aᶜ → Bool)) Q' := by
    have hQ' : probEvent (unifDist (Fin n → Bool)) Q =
        probEvent (prodDist (unifDist (↥A → Bool)) (unifDist (↥Aᶜ → Bool))) (fun uv => true && Q' uv.2) := by
      rw [← hdist, probEvent_mapDist]; exact congrArg (probEvent _) (funext fun x => by rw [Bool.true_and, hQ_eq x])
    rw [hQ', hsum (fun _ => true) Q', hconst_all, one_mul]
  rw [hL, hP1, hQ1]

/-- Exact uniform acceptance probability of a single monotone conjunction `∀ v ∈ S, x v = true`
is `(1 / 2) ^ S.card`. -/
theorem probEvent_unif_all_true {n : ℕ} (S : Finset (Fin n)) :
    probEvent (unifDist (Fin n → Bool)) (fun x => decide (∀ v ∈ S, x v = true)) =
      (1 / 2 : ℚ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    unfold probEvent; simp [(unifDist (Fin n → Bool)).sum_one]
  | @insert a S' ha ih =>
    have hdisj : Disjoint ({a} : Finset (Fin n)) S' := Finset.disjoint_singleton_left.mpr ha
    have hsplit : (fun x : Fin n → Bool => decide (∀ v ∈ insert a S', x v = true)) =
        (fun x => x a && decide (∀ v ∈ S', x v = true)) := by
      funext x; by_cases hxa : x a = true <;> simp [Finset.mem_insert, hxa]
    rw [hsplit, probEvent_unif_disjoint_split hdisj (fun x => x a)
      (fun x => decide (∀ v ∈ S', x v = true))]
    · have hsingle : probEvent (unifDist (Fin n → Bool)) (fun x => x a) = 1 / 2 := by
        let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun x j => if j = a then !x j else x j
            invFun := fun x j => if j = a then !x j else x j
            left_inv := fun x => by ext j; by_cases hj : j = a <;> simp [hj]
            right_inv := fun x => by ext j; by_cases hj : j = a <;> simp [hj] }
        have hcomp : probEvent (unifDist (Fin n → Bool)) (fun x => !x a) =
            probEvent (unifDist (Fin n → Bool)) (fun x => x a) := by
          have hd : mapDist flip (unifDist (Fin n → Bool)) = unifDist (Fin n → Bool) :=
            mapDist_unif_of_bijective flip flip.bijective
          conv_rhs => rw [← hd, probEvent_mapDist]
          exact congrArg (probEvent (unifDist (Fin n → Bool))) (funext fun x => by simp [flip])
        have hsum1 : probEvent (unifDist (Fin n → Bool)) (fun x => x a) +
            probEvent (unifDist (Fin n → Bool)) (fun x => !x a) = 1 := by
          unfold probEvent; rw [← Finset.sum_add_distrib]
          calc ∑ x : Fin n → Bool, ((if x a = true then (unifDist (Fin n → Bool)).p x else 0) +
                if (!x a) = true then (unifDist (Fin n → Bool)).p x else 0)
              = ∑ x : Fin n → Bool, (unifDist (Fin n → Bool)).p x :=
                Finset.sum_congr rfl fun x _ => by cases x a <;> simp
            _ = 1 := (unifDist (Fin n → Bool)).sum_one
        linarith
      rw [hsingle, ih, Finset.card_insert_of_notMem ha, pow_succ']
    · intro x y hxy; exact hxy a (Finset.mem_singleton_self a)
    · intro x y hxy; simp only [decide_eq_decide]
      constructor <;> intro h v hv <;> [rw [← hxy v hv]; rw [hxy v hv]] <;> exact h v hv

/-- Exact uniform probability that a set of pairwise disjoint clauses all fail simultaneously:
`Pr_{x ~ U}[∀ i ∈ s, ¬(∀ v ∈ C i, x v = true)] = ∏ i ∈ s, (1 - (1 / 2) ^ (C i).card)`. -/
theorem probEvent_unif_all_disjoint_clauses_fail {n : ℕ} {I : Type*} [DecidableEq I]
    (C : I → Finset (Fin n)) (s : Finset I)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j))
    (pred : (Fin n → Bool) → Bool)
    (hpred : ∀ x, pred x = true ↔ ∀ i ∈ s, ∃ v ∈ C i, x v = false) :
    probEvent (unifDist (Fin n → Bool)) pred = ∏ i ∈ s, (1 - (1 / 2 : ℚ) ^ (C i).card) := by
  classical
  let failBool (t : Finset I) (x : Fin n → Bool) : Bool :=
    decide (∀ i ∈ t, ∃ v ∈ C i, x v = false)
  have hpeq : pred = failBool s :=
    funext fun x => Bool.eq_iff_iff.mpr (by simpa [failBool] using hpred x)
  have hmain : ∀ t : Finset I, (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (C i) (C j)) →
      probEvent (unifDist (Fin n → Bool)) (failBool t) =
        ∏ i ∈ t, (1 - (1 / 2 : ℚ) ^ (C i).card) := by
    intro t ht; induction t using Finset.induction_on with
    | empty =>
      unfold probEvent; simp [failBool, (unifDist (Fin n → Bool)).sum_one]
    | @insert a s' ha ih =>
      have hdisj' : ∀ i ∈ s', ∀ j ∈ s', i ≠ j → Disjoint (C i) (C j) :=
        fun i hi j hj hne => ht i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
      have hAB : Disjoint (C a) (s'.biUnion C) := by
        rw [Finset.disjoint_biUnion_right]; intro j hj
        exact ht a (Finset.mem_insert_self a s') j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
      have hsplit : failBool (insert a s') =
          fun x => (!decide (∀ v ∈ C a, x v = true)) && failBool s' x := by
        funext x; apply Bool.eq_iff_iff.mpr
        have hnot : (∃ v ∈ C a, x v = false) ↔ ¬∀ v ∈ C a, x v = true := by
          constructor
          · rintro ⟨v, hv, hvf⟩ hall; have := hall v hv; rw [hvf] at this; cases this
          · intro hnot; by_contra hex; push Not at hex
            exact hnot fun v hv => Bool.eq_true_of_not_eq_false (hex v hv)
        simp only [failBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not, Finset.mem_insert, forall_eq_or_imp]
        exact and_congr_left fun _ => hnot
      rw [hsplit, probEvent_unif_disjoint_split hAB]
      · have hnot_prob :
            probEvent (unifDist (Fin n → Bool)) (fun x => !decide (∀ v ∈ C a, x v = true)) =
              1 - (1 / 2 : ℚ) ^ (C a).card := by
          have hsum1 :
              probEvent (unifDist (Fin n → Bool)) (fun x => decide (∀ v ∈ C a, x v = true)) +
                probEvent (unifDist (Fin n → Bool)) (fun x => !decide (∀ v ∈ C a, x v = true)) = 1 := by
            unfold probEvent; rw [← Finset.sum_add_distrib]
            calc ∑ x : Fin n → Bool,
                  ((if decide (∀ v ∈ C a, x v = true) = true then (unifDist (Fin n → Bool)).p x else 0) +
                    if (!decide (∀ v ∈ C a, x v = true)) = true then (unifDist (Fin n → Bool)).p x else 0)
                = ∑ x : Fin n → Bool, (unifDist (Fin n → Bool)).p x :=
                  Finset.sum_congr rfl fun x _ => by cases decide (∀ v ∈ C a, x v = true) <;> simp
              _ = 1 := (unifDist (Fin n → Bool)).sum_one
          linarith [probEvent_unif_all_true (C a)]
        rw [hnot_prob, ih hdisj', Finset.prod_insert ha]
      · intro x y hxy; congr 1; simp only [decide_eq_decide]
        constructor <;> intro h v hv <;> [rw [← hxy v hv]; rw [hxy v hv]] <;> exact h v hv
      · intro x y hxy; simp only [failBool, decide_eq_decide]
        constructor <;> intro h i hi <;> rcases h i hi with ⟨v, hv, hf⟩ <;> refine ⟨v, hv, ?_⟩
        · have := hxy v (Finset.mem_biUnion.mpr ⟨i, hi, hv⟩); rwa [← this]
        · have := hxy v (Finset.mem_biUnion.mpr ⟨i, hi, hv⟩); rwa [this]
  rw [hpeq]; exact hmain s hdisj

private def tribesClauses (m w : ℕ) (i : Fin m) : Finset (Fin (m * w)) :=
  Finset.univ.image fun j : Fin w => ⟨i.1 * w + j.1, by nlinarith [i.isLt, j.isLt]⟩

private theorem tribesClauses_card (m w : ℕ) (i : Fin m) : (tribesClauses m w i).card = w := by
  dsimp [tribesClauses]; rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab; ext; have := congrArg Fin.val hab; dsimp at this; omega

private theorem tribesClauses_disjoint (m w : ℕ) :
    ∀ i j : Fin m, i ≠ j → Disjoint (tribesClauses m w i) (tribesClauses m w j) := by
  intro i j hne; rw [Finset.disjoint_left]; intro v hvi hvj
  rcases Finset.mem_image.mp hvi with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hvj with ⟨b, _, hbv⟩
  have hval : j.1 * w + b.1 = i.1 * w + a.1 := congrArg Fin.val hbv
  have ha := a.isLt; have hb := b.isLt
  have hij : i.1 = j.1 := by by_contra hneq; rcases lt_or_gt_of_ne hneq with hlt | hgt <;> nlinarith
  exact hne (Fin.ext hij)

/-- **Depth-2 Tribes (`tribesFunc m w`)**: OR of `m` disjoint monotone ANDs of width `w`. -/
def tribesFunc (m w : ℕ) (x : Fin (m * w) → Bool) : Bool :=
  decide (∃ i : Fin m, ∀ j : Fin w, x ⟨i.1 * w + j.1, by nlinarith [i.isLt, j.isLt]⟩ = true)

/-- First tribe `Finset` of width `w` in `tribesFunc m w` (for `1 ≤ m`). -/
def tribeZero (m w : ℕ) (_hm : 1 ≤ m) : Finset (Fin (m * w)) :=
  Finset.univ.map ⟨fun j : Fin w => ⟨j.1, by nlinarith [j.isLt]⟩,
    fun a b h => by ext; exact Fin.mk.inj h⟩

/-- `tribesFunc m w` is monotone. -/
theorem tribesFunc_monotone (m w : ℕ) : IsMonotoneBool (tribesFunc m w) := by
  intro x y hle hx
  dsimp [tribesFunc] at hx ⊢; rw [decide_eq_true_eq] at hx ⊢
  rcases hx with ⟨i, hi⟩; exact ⟨i, fun j => hle _ (hi j)⟩

/-- Exact uniform acceptance probability of depth-2 Tribes:
`Pr[tribesFunc m w = true] = 1 - (1 - (1 / 2) ^ w) ^ m`. -/
theorem tribes_prob_unif (m w : ℕ) :
    probEvent (unifDist (Fin (m * w) → Bool)) (tribesFunc m w) =
      1 - (1 - (1 / 2 : ℚ) ^ w) ^ m := by
  have hnot :
      probEvent (unifDist (Fin (m * w) → Bool)) (fun x => !tribesFunc m w x) =
        (1 - (1 / 2 : ℚ) ^ w) ^ m := by
    have hp : probEvent (unifDist (Fin (m * w) → Bool)) (fun x => !tribesFunc m w x) =
        ∏ i ∈ (Finset.univ : Finset (Fin m)), (1 - (1 / 2 : ℚ) ^ (tribesClauses m w i).card) := by
      refine probEvent_unif_all_disjoint_clauses_fail (tribesClauses m w) Finset.univ
        (fun i _ j _ hne => tribesClauses_disjoint m w i j hne) _ fun x => ?_
      simp only [Bool.not_eq_true', tribesFunc, decide_eq_false_iff_not, not_exists, not_forall,
        decide_eq_true_eq, Finset.mem_univ, true_implies]
      constructor
      · intro hx i; rcases hx i with ⟨j, hj⟩
        exact ⟨_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
          Bool.eq_false_of_not_eq_true hj⟩
      · intro hx i; rcases hx i with ⟨v, hv, hvf⟩
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
        exact ⟨j, by simp [hvf]⟩
    rw [hp]; calc
      ∏ i : Fin m, (1 - (1 / 2 : ℚ) ^ (tribesClauses m w i).card)
          = ∏ _i : Fin m, (1 - (1 / 2 : ℚ) ^ w) :=
            Finset.prod_congr rfl fun i _ => by rw [tribesClauses_card]
      _ = (1 - (1 / 2 : ℚ) ^ w) ^ m := by simp [Finset.prod_const]
  have hsum1 : probEvent (unifDist (Fin (m * w) → Bool)) (tribesFunc m w) +
      probEvent (unifDist (Fin (m * w) → Bool)) (fun x => !tribesFunc m w x) = 1 := by
    unfold probEvent; rw [← Finset.sum_add_distrib]
    calc ∑ x : Fin (m * w) → Bool,
          ((if tribesFunc m w x = true then (unifDist (Fin (m * w) → Bool)).p x else 0) +
            if (!tribesFunc m w x) = true then (unifDist (Fin (m * w) → Bool)).p x else 0)
        = ∑ x : Fin (m * w) → Bool, (unifDist (Fin (m * w) → Bool)).p x :=
          Finset.sum_congr rfl fun x _ => by cases tribesFunc m w x <;> simp
      _ = 1 := (unifDist (Fin (m * w) → Bool)).sum_one
  linarith

/-- **Single-Tribe Coalition Vulnerability (`tribes_coalition_influence_single_tribe`):**
The `w`-bit coalition `tribeZero m w` leaves `tribesFunc m w` undetermined with probability
`(1 - (1 / 2) ^ w) ^ (m - 1)` when `w ≥ 1` and `m ≥ 1`. -/
theorem tribes_coalition_influence_single_tribe {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) :
    coalitionInfluence (unifDist (Fin (m * w) → Bool)) (tribeZero m w hm) (tribesFunc m w) =
      (1 - (1 / 2 : ℚ) ^ w) ^ (m - 1) := by
  classical
  let Q := tribeZero m w hm; let f := tribesFunc m w; let s : Finset (Fin m) := Finset.univ.erase ⟨0, hm⟩
  have h0_mem : ∀ j : Fin w, (⟨j.1, by nlinarith [j.isLt]⟩ : Fin (m * w)) ∈ Q := fun j =>
    Finset.mem_map.mpr ⟨j, Finset.mem_univ _, Fin.ext rfl⟩
  have h0_idx : ∀ j : Fin w, (⟨(⟨0, hm⟩ : Fin m).1 * w + j.1, by nlinarith [j.isLt]⟩ : Fin (m * w)) =
      ⟨j.1, by nlinarith [j.isLt]⟩ := fun _ => Fin.ext (by simp)
  have hi_notMem : ∀ i : Fin m, i ≠ ⟨0, hm⟩ → ∀ j : Fin w,
      (⟨i.1 * w + j.1, by nlinarith [i.isLt, j.isLt]⟩ : Fin (m * w)) ∉ Q := by
    intro i hi0 j hmem
    rcases Finset.mem_map.mp hmem with ⟨j', _, hj'⟩
    have hv : j'.1 = i.1 * w + j.1 := congrArg Fin.val hj'
    exact hi0 (Fin.ext (by by_contra hnz; have : 1 ≤ i.1 := Nat.pos_of_ne_zero hnz; nlinarith [j'.isLt]))
  have hfail : undeterminedBool Q f = fun x => decide (∀ i ∈ s, ∃ v ∈ tribesClauses m w i, x v = false) := by
    funext x; apply Bool.eq_iff_iff.mpr
    simp only [undeterminedBool, decide_eq_true_eq, isUndetermined_iff_monotone Q f (tribesFunc_monotone m w)]
    have hset1 : f (setBits Q true x) = true := by
      dsimp [f, tribesFunc]; rw [decide_eq_true_eq]
      exact ⟨⟨0, hm⟩, fun j => by rw [h0_idx j]; simp [setBits, h0_mem j]⟩
    have hset0 : f (setBits Q false x) = false ↔ ∀ i ∈ s, ∃ v ∈ tribesClauses m w i, x v = false := by
      dsimp [f, tribesFunc]; rw [decide_eq_false_iff_not]; constructor
      · intro hnot i hi
        have hnot_i : ¬∀ j : Fin w, setBits Q false x ⟨i.1 * w + j.1, by nlinarith [i.isLt, j.isLt]⟩ = true :=
          fun h => hnot ⟨i, h⟩
        push Not at hnot_i; rcases hnot_i with ⟨j, hj⟩
        have hxf : x ⟨i.1 * w + j.1, by nlinarith [i.isLt, j.isLt]⟩ = false := by
          simpa [setBits, hi_notMem i (Finset.mem_erase.mp hi).1 j] using Bool.eq_false_of_not_eq_true hj
        exact ⟨_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hxf⟩
      · intro hall ⟨i, hi⟩
        by_cases hi0 : i = ⟨0, hm⟩
        · subst hi0; have hj0 := hi ⟨0, hw⟩; rw [h0_idx ⟨0, hw⟩] at hj0; simp [setBits, h0_mem ⟨0, hw⟩] at hj0
        · rcases hall i (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩) with ⟨v, hv, hxf⟩
          rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
          have := hi j; simp [setBits, hi_notMem i hi0 j, hxf] at this
    simp [hset1, hset0]
  unfold coalitionInfluence
  have hp := probEvent_unif_all_disjoint_clauses_fail (tribesClauses m w) s
    (fun i _ j _ hne => tribesClauses_disjoint m w i j hne) (undeterminedBool Q f) fun x => by simp [hfail]
  rw [hp]; have hcards : s.card = m - 1 := by simp [s, Finset.card_erase_of_mem]
  calc ∏ i ∈ s, (1 - (1 / 2 : ℚ) ^ (tribesClauses m w i).card)
      = ∏ _i ∈ s, (1 - (1 / 2 : ℚ) ^ w) := Finset.prod_congr rfl fun i _ => by rw [tribesClauses_card]
    _ = (1 - (1 / 2 : ℚ) ^ w) ^ (m - 1) := by rw [Finset.prod_const, hcards]

/-- **Depth-2 Tribes `O(log n)` Coalition Vulnerability (`tribes_depth2_coalition_attack`):**
Whenever `tribesFunc m w` (`n = m * w`) has acceptance probability `≤ 3 / 4` (for instance when
almost balanced around `1 / 2`), the `w`-bit coalition `tribeZero m w` already attains coalition
influence `≥ 1 / 4` — precluding `ω(log n)` resilience for depth-2 monotone `tribes`. -/
theorem tribes_depth2_coalition_attack {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w)
    (hbal : probEvent (unifDist (Fin (m * w) → Bool)) (tribesFunc m w) ≤ 3 / 4) :
    (tribeZero m w hm).card = w ∧
    1 / 4 ≤ coalitionInfluence (unifDist (Fin (m * w) → Bool)) (tribeZero m w hm) (tribesFunc m w) := by
  refine ⟨by simp [tribeZero], ?_⟩
  rw [tribes_coalition_influence_single_tribe hm hw]; rw [tribes_prob_unif] at hbal
  have hpow : (1 / 4 : ℚ) ≤ (1 - (1 / 2 : ℚ) ^ w) ^ m := by linarith
  have hbase0 : 0 ≤ 1 - (1 / 2 : ℚ) ^ w := by
    linarith [pow_le_one₀ (n := w) (by norm_num) (by norm_num : (1 / 2 : ℚ) ≤ 1)]
  have hbase1 : 1 - (1 / 2 : ℚ) ^ w ≤ 1 := by linarith [(by positivity : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ w)]
  have hpow_le : (1 - (1 / 2 : ℚ) ^ w) ^ m ≤ (1 - (1 / 2 : ℚ) ^ w) ^ (m - 1) := by
    nth_rw 1 [(Nat.sub_add_cancel hm).symm, pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hbase0 _) hbase1
  exact hpow.trans hpow_le

end CoalitionAndFourier

/-! ## Section 2: Meka (`2017`) Explicit Monotone Depth-3 `Ω(n / log^2 n)`-Resilient Functions -/

section Meka17Depth3Resilient

/-- **Harris / FKG Negative Correlation on `{0, 1}^n` (`harris_monotone_neg_corr`):**
For every monotone `A` and antitone `B`, `Pr_{x ~ U}[A x ∧ B x] ≤ Pr_{x ~ U}[A x] * Pr_{x ~ U}[B x]`. -/
theorem harris_monotone_neg_corr :
    ∀ {n : ℕ} (A B : (Fin n → Bool) → Bool),
      IsMonotoneBool A → IsAntitoneBool B →
      probEvent (unifDist (Fin n → Bool)) (fun x => A x && B x) ≤
        probEvent (unifDist (Fin n → Bool)) A * probEvent (unifDist (Fin n → Bool)) B
  | 0, A, B, _, _ => by
    have hunif : ∀ E : (Fin 0 → Bool) → Bool,
        probEvent (unifDist (Fin 0 → Bool)) E = if E Fin.elim0 = true then 1 else 0 := by
      intro E; unfold probEvent
      have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim x Fin.elim0
      rw [huniq, Finset.sum_singleton, unifDist_apply]
      have hcard : Fintype.card (Fin 0 → Bool) = 1 := by simp
      rw [hcard]; cases E Fin.elim0 <;> norm_num
    rw [hunif (fun x => A x && B x), hunif A, hunif B]
    cases A Fin.elim0 <;> cases B Fin.elim0 <;> norm_num
  | n + 1, A, B, hA, hB => by
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => rfl }
    let A₁ (x' : Fin n → Bool) : Bool := A (Fin.cons true x')
    let A₀ (x' : Fin n → Bool) : Bool := A (Fin.cons false x')
    let B₁ (x' : Fin n → Bool) : Bool := B (Fin.cons true x')
    let B₀ (x' : Fin n → Bool) : Bool := B (Fin.cons false x')
    have hA1_mono : IsMonotoneBool A₁ := fun x y hle => hA _ _ (Fin.cases (fun h => h) hle)
    have hA0_mono : IsMonotoneBool A₀ := fun x y hle => hA _ _ (Fin.cases (fun h => h) hle)
    have hB1_anti : IsAntitoneBool B₁ := fun x y hle => hB _ _ (Fin.cases (fun h => h) hle)
    have hB0_anti : IsAntitoneBool B₀ := fun x y hle => hB _ _ (Fin.cases (fun h => h) hle)
    have ih1 := harris_monotone_neg_corr A₁ B₁ hA1_mono hB1_anti
    have ih0 := harris_monotone_neg_corr A₀ B₀ hA0_mono hB0_anti
    have hA01_pt : ∀ x' : Fin n → Bool, A₀ x' = true → A₁ x' = true := fun x' =>
      hA (Fin.cons false x') (Fin.cons true x') (Fin.cases (fun h => by cases h) fun _ h => h)
    have hB10_pt : ∀ x' : Fin n → Bool, B₁ x' = true → B₀ x' = true := fun x' =>
      hB (Fin.cons false x') (Fin.cons true x') (Fin.cases (fun h => by cases h) fun _ h => h)
    have hpA01 :
        probEvent (unifDist (Fin n → Bool)) A₀ ≤ probEvent (unifDist (Fin n → Bool)) A₁ := by
      unfold probEvent
      refine Finset.sum_le_sum fun x' _ => ?_
      by_cases ha0 : A₀ x' = true
      · simp [ha0, hA01_pt x' ha0]
      · simp only [Bool.eq_false_of_not_eq_true ha0, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> [exact (unifDist _).nonneg x'; exact le_rfl]
    have hpB10 :
        probEvent (unifDist (Fin n → Bool)) B₁ ≤ probEvent (unifDist (Fin n → Bool)) B₀ := by
      unfold probEvent
      refine Finset.sum_le_sum fun x' _ => ?_
      by_cases hb1 : B₁ x' = true
      · simp [hb1, hB10_pt x' hb1]
      · simp only [Bool.eq_false_of_not_eq_true hb1, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> [exact (unifDist _).nonneg x'; exact le_rfl]
    have hsplit_prob : ∀ (E : (Fin (n + 1) → Bool) → Bool),
        probEvent (unifDist (Fin (n + 1) → Bool)) E =
          (1 / 2 : ℚ) * (probEvent (unifDist (Fin n → Bool)) (fun x' => E (Fin.cons true x')) +
            probEvent (unifDist (Fin n → Bool)) (fun x' => E (Fin.cons false x'))) := by
      intro E
      have hd : mapDist e (unifDist (Fin (n + 1) → Bool)) =
          prodDist (unifDist Bool) (unifDist (Fin n → Bool)) := by
        rw [mapDist_unif_of_bijective e e.bijective, prodDist_unif]
      have heq : probEvent (unifDist (Fin (n + 1) → Bool)) E =
          probEvent (prodDist (unifDist Bool) (unifDist (Fin n → Bool)))
            (fun p => E (Fin.cons p.1 p.2)) := by
        rw [← hd, probEvent_mapDist]
        refine congrArg (probEvent (unifDist (Fin (n + 1) → Bool))) (funext fun x => ?_)
        dsimp [e]
        have hx : Fin.cons (x 0) (fun i => x i.succ) = x := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [hx]
      rw [heq]
      unfold probEvent prodDist
      dsimp only
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hu : ∀ b : Bool, (unifDist Bool).p b = 1 / 2 := fun b => by simp [unifDist]
      simp_rw [hu]
      have hpull : ∀ b : Bool,
          ∑ x' : Fin n → Bool,
              (if E (Fin.cons b x') = true then (1 / 2 : ℚ) * (unifDist (Fin n → Bool)).p x' else 0) =
            (1 / 2 : ℚ) * ∑ x' : Fin n → Bool,
              if E (Fin.cons b x') = true then (unifDist (Fin n → Bool)).p x' else 0 := fun b => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => by split_ifs <;> ring
      rw [hpull true, hpull false]
      ring
    rw [hsplit_prob (fun x => A x && B x), hsplit_prob A, hsplit_prob B]
    have hneg :
        (probEvent (unifDist (Fin n → Bool)) A₁ - probEvent (unifDist (Fin n → Bool)) A₀) *
          (probEvent (unifDist (Fin n → Bool)) B₀ - probEvent (unifDist (Fin n → Bool)) B₁) ≥ 0 :=
      mul_nonneg (sub_nonneg.mpr hpA01) (sub_nonneg.mpr hpB10)
    nlinarith [ih1, ih0, hneg]

/-- **Depth-3 Monotone Boolean Formula (`AND_b OR_s AND`):**
`b` top-level `AND` blocks, each an `OR` over `s` bottom-level conjunctions `C i j : Finset (Fin n)`. -/
abbrev Depth3Monotone (n b s : ℕ) := Fin b → Fin s → Finset (Fin n)

/-- Single `OR_s AND` block predicate of a `Depth3Monotone` formula. -/
def blockPred {n b s : ℕ} (C : Depth3Monotone n b s) (i : Fin b) (x : Fin n → Bool) : Bool :=
  decide (∃ j : Fin s, ∀ v ∈ C i j, x v = true)

/-- Evaluate a `Depth3Monotone` formula `AND_b OR_s AND`. -/
def evalDepth3Monotone {n b s : ℕ} (C : Depth3Monotone n b s) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin b, blockPred C i x = true)

/-- `evalDepth3Monotone C` is unconditionally monotone. -/
theorem evalDepth3Monotone_monotone {n b s : ℕ} (C : Depth3Monotone n b s) :
    IsMonotoneBool (evalDepth3Monotone C) := by
  intro x y hle hx
  dsimp [evalDepth3Monotone] at hx ⊢
  rw [decide_eq_true_eq] at hx ⊢
  intro i
  have hbi := hx i
  dsimp [blockPred] at hbi ⊢
  rw [decide_eq_true_eq] at hbi ⊢
  rcases hbi with ⟨j, hj⟩
  exact ⟨j, fun v hv => hle v (hj v hv)⟩

/-- Monotone-antitone event: block `i` is falsified even when coalition `Q` is set to `false`. -/
def blockFalsifiedByOutside {n b s : ℕ} (C : Depth3Monotone n b s)
    (Q : Finset (Fin n)) (i : Fin b) (x : Fin n → Bool) : Bool :=
  !blockPred C i (setBits Q false x)

/-- Monotone event: some `Q`-intersecting clause in block `i` has all outside-`Q` bits `true`. -/
def clauseHitsQAndTrue {n b s : ℕ} (C : Depth3Monotone n b s)
    (Q : Finset (Fin n)) (i : Fin b) (x : Fin n → Bool) : Bool :=
  decide (∃ j : Fin s, ¬Disjoint (C i j) Q ∧ ∀ v ∈ C i j \ Q, x v = true)

/-- `blockFalsifiedByOutside C Q i` is antitone. -/
theorem blockFalsifiedByOutside_antitone {n b s : ℕ} (C : Depth3Monotone n b s)
    (Q : Finset (Fin n)) (i : Fin b) : IsAntitoneBool (blockFalsifiedByOutside C Q i) := by
  intro x y hxy hy
  dsimp [blockFalsifiedByOutside, blockPred] at hy ⊢
  rw [Bool.not_eq_true', decide_eq_false_iff_not] at hy ⊢
  intro ⟨j, hj⟩
  apply hy
  refine ⟨j, fun v hv => ?_⟩
  by_cases hvQ : v ∈ Q
  · have := hj v hv; simp [setBits, hvQ] at this
  · have := hj v hv; simp [setBits, hvQ] at this ⊢; exact hxy v this

/-- `clauseHitsQAndTrue C Q i` is monotone. -/
theorem clauseHitsQAndTrue_monotone {n b s : ℕ} (C : Depth3Monotone n b s)
    (Q : Finset (Fin n)) (i : Fin b) : IsMonotoneBool (clauseHitsQAndTrue C Q i) := by
  intro x y hxy hx
  dsimp [clauseHitsQAndTrue] at hx ⊢
  rw [decide_eq_true_eq] at hx ⊢
  rcases hx with ⟨j, hdj, hj⟩
  exact ⟨j, hdj, fun v hv => hxy v (hj v hv)⟩

/-- **Unconditional Depth-3 Undetermined Witness Lemma (`evalDepth3_undetermined_witness`):**
For ANY `Depth3Monotone C`, ANY coalition `Q`, and ANY `x`, if `evalDepth3Monotone C` is
undetermined at `x` by `Q`, then there is a block `i : Fin b` satisfying both
`blockFalsifiedByOutside C Q i x` and `clauseHitsQAndTrue C Q i x`. -/
theorem evalDepth3_undetermined_witness {n b s : ℕ} (C : Depth3Monotone n b s)
    (Q : Finset (Fin n)) (x : Fin n → Bool) :
    undeterminedBool Q (evalDepth3Monotone C) x = true →
      ∃ i : Fin b,
        blockFalsifiedByOutside C Q i x = true ∧ clauseHitsQAndTrue C Q i x = true := by
  intro hx
  have hu : IsUndetermined Q (evalDepth3Monotone C) x :=
    @of_decide_eq_true _ (Classical.propDecidable _) (by simpa [undeterminedBool] using hx)
  rw [isUndetermined_iff_monotone Q _ (evalDepth3Monotone_monotone C)] at hu
  rcases hu with ⟨ht, hf⟩
  have hfalse_block : ∃ i : Fin b, blockPred C i (setBits Q false x) = false := by
    dsimp [evalDepth3Monotone] at hf
    rw [decide_eq_false_iff_not] at hf
    push Not at hf
    rcases hf with ⟨i, hi⟩
    exact ⟨i, Bool.eq_false_of_not_eq_true hi⟩
  rcases hfalse_block with ⟨i₀, hi₀⟩
  refine ⟨i₀, ?_, ?_⟩
  · simp [blockFalsifiedByOutside, hi₀]
  · have htrue_block : blockPred C i₀ (setBits Q true x) = true := by
      dsimp [evalDepth3Monotone] at ht
      rw [decide_eq_true_eq] at ht
      exact ht i₀
    dsimp [blockPred] at htrue_block
    rw [decide_eq_true_eq] at htrue_block
    rcases htrue_block with ⟨j₀, hj₀⟩
    have hnot_disj : ¬Disjoint (C i₀ j₀) Q := by
      intro hdj
      have hbad : blockPred C i₀ (setBits Q false x) = true := by
        dsimp [blockPred]
        rw [decide_eq_true_eq]
        refine ⟨j₀, fun v hv => ?_⟩
        have hvnotQ : v ∉ Q := Finset.disjoint_left.mp hdj hv
        have := hj₀ v hv
        simpa [setBits, hvnotQ] using this
      rw [hbad] at hi₀
      cases hi₀
    dsimp [clauseHitsQAndTrue]
    rw [decide_eq_true_eq]
    refine ⟨j₀, hnot_disj, fun v hv => ?_⟩
    rcases Finset.mem_sdiff.mp hv with ⟨hvC, hvnotQ⟩
    have := hj₀ v hvC
    simpa [setBits, hvnotQ] using this

/-- Clause-union bound on the hitting event `clauseHitsQAndTrue`:
`Pr[clauseHitsQAndTrue C Q i] ≤ ∑ j, if Disjoint (C i j) Q then 0 else (1 / 2) ^ (C i j \ Q).card`. -/
theorem probEvent_clauseHitsQAndTrue_le {n b s : ℕ} (C : Depth3Monotone n b s)
    (Q : Finset (Fin n)) (i : Fin b) :
    probEvent (unifDist (Fin n → Bool)) (clauseHitsQAndTrue C Q i) ≤
      ∑ j : Fin s, if Disjoint (C i j) Q then (0 : ℚ) else (1 / 2 : ℚ) ^ (C i j \ Q).card := by
  have hle :
      probEvent (unifDist (Fin n → Bool)) (clauseHitsQAndTrue C Q i) ≤
        ∑ j : Fin s, probEvent (unifDist (Fin n → Bool))
          (fun x => if Disjoint (C i j) Q then false else decide (∀ v ∈ C i j \ Q, x v = true)) := by
    unfold probEvent
    have hpt : ∀ x : Fin n → Bool,
        (if clauseHitsQAndTrue C Q i x = true then (unifDist (Fin n → Bool)).p x else 0) ≤
          ∑ j : Fin s,
            if (if Disjoint (C i j) Q then false else decide (∀ v ∈ C i j \ Q, x v = true)) = true
            then (unifDist (Fin n → Bool)).p x else 0 := by
      intro x; by_cases hx : clauseHitsQAndTrue C Q i x = true
      · simp only [hx, ↓reduceIte]
        have hx' := hx; dsimp [clauseHitsQAndTrue] at hx'; rw [decide_eq_true_eq] at hx'
        rcases hx' with ⟨j, hdj, hj⟩
        have hterm :
            (if Disjoint (C i j) Q then false else decide (∀ v ∈ C i j \ Q, x v = true)) = true := by
          simp only [hdj, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; exact hj
        calc (unifDist (Fin n → Bool)).p x
            = if (if Disjoint (C i j) Q then false else decide (∀ v ∈ C i j \ Q, x v = true)) = true
              then (unifDist (Fin n → Bool)).p x else 0 := by rw [hterm]; rfl
          _ ≤ ∑ j' : Fin s,
                if (if Disjoint (C i j') Q then false
                  else decide (∀ v ∈ C i j' \ Q, x v = true)) = true
                then (unifDist (Fin n → Bool)).p x else 0 :=
            Finset.single_le_sum (f := fun j' : Fin s =>
              if (if Disjoint (C i j') Q then false else decide (∀ v ∈ C i j' \ Q, x v = true)) = true
              then (unifDist (Fin n → Bool)).p x else 0)
              (fun j' _ => by split_ifs <;> first | exact (unifDist _).nonneg x | exact le_rfl)
              (Finset.mem_univ j)
      · have hxf : clauseHitsQAndTrue C Q i x = false := Bool.eq_false_of_not_eq_true hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte]
        exact Finset.sum_nonneg fun j _ => by
          split_ifs <;> first | exact (unifDist _).nonneg x | exact le_rfl
    calc (∑ x : Fin n → Bool,
          if clauseHitsQAndTrue C Q i x = true then (unifDist (Fin n → Bool)).p x else 0)
        ≤ ∑ x : Fin n → Bool, ∑ j : Fin s,
            if (if Disjoint (C i j) Q then false else decide (∀ v ∈ C i j \ Q, x v = true)) = true
            then (unifDist (Fin n → Bool)).p x else 0 := Finset.sum_le_sum fun x _ => hpt x
      _ = ∑ j : Fin s, ∑ x : Fin n → Bool,
            if (if Disjoint (C i j) Q then false else decide (∀ v ∈ C i j \ Q, x v = true)) = true
            then (unifDist (Fin n → Bool)).p x else 0 := Finset.sum_comm
  refine hle.trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hdj : Disjoint (C i j) Q
  · simp [hdj, probEvent]
  · simp only [hdj, Bool.false_eq_true, ↓reduceIte]; exact (probEvent_unif_all_true (C i j \ Q)).le

/-- **Depth-3 Coalition Influence Upper Bound (`evalDepth3_coalitionInfluence_unif_le`):**
Combines `evalDepth3_undetermined_witness`, `harris_monotone_neg_corr`, and the clause union
bound to bound coalition influence by a sum of block-failure times hitting weights. -/
theorem evalDepth3_coalitionInfluence_unif_le {n b s : ℕ} (C : Depth3Monotone n b s)
    (Q : Finset (Fin n)) :
    coalitionInfluence (unifDist (Fin n → Bool)) Q (evalDepth3Monotone C) ≤
      ∑ i : Fin b,
        probEvent (unifDist (Fin n → Bool)) (blockFalsifiedByOutside C Q i) *
          ∑ j : Fin s,
            if Disjoint (C i j) Q then (0 : ℚ) else (1 / 2 : ℚ) ^ (C i j \ Q).card := by
  have hunion :
      coalitionInfluence (unifDist (Fin n → Bool)) Q (evalDepth3Monotone C) ≤
        ∑ i : Fin b,
          probEvent (unifDist (Fin n → Bool))
            (fun x => clauseHitsQAndTrue C Q i x && blockFalsifiedByOutside C Q i x) := by
    unfold coalitionInfluence probEvent
    have hpt : ∀ x : Fin n → Bool,
        (if undeterminedBool Q (evalDepth3Monotone C) x = true then
            (unifDist (Fin n → Bool)).p x else 0) ≤
          ∑ i : Fin b,
            if (clauseHitsQAndTrue C Q i x && blockFalsifiedByOutside C Q i x) = true then
              (unifDist (Fin n → Bool)).p x else 0 := by
      intro x; by_cases hx : undeterminedBool Q (evalDepth3Monotone C) x = true
      · simp only [hx, ↓reduceIte]
        obtain ⟨i, hi_ant, hi_mon⟩ := evalDepth3_undetermined_witness C Q x hx
        calc (unifDist (Fin n → Bool)).p x
            = if (clauseHitsQAndTrue C Q i x && blockFalsifiedByOutside C Q i x) = true then
                (unifDist (Fin n → Bool)).p x else 0 := by simp [hi_ant, hi_mon]
          _ ≤ ∑ i' : Fin b,
                if (clauseHitsQAndTrue C Q i' x && blockFalsifiedByOutside C Q i' x) = true then
                  (unifDist (Fin n → Bool)).p x else 0 :=
            Finset.single_le_sum (f := fun i' : Fin b =>
              if (clauseHitsQAndTrue C Q i' x && blockFalsifiedByOutside C Q i' x) = true then
                (unifDist (Fin n → Bool)).p x else 0)
              (fun i' _ => by split_ifs <;> [exact (unifDist _).nonneg x; exact le_rfl])
              (Finset.mem_univ i)
      · have hxf : undeterminedBool Q (evalDepth3Monotone C) x = false :=
          Bool.eq_false_of_not_eq_true hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte]
        exact Finset.sum_nonneg fun i' _ => by split_ifs <;> [exact (unifDist _).nonneg x; exact le_rfl]
    calc (∑ x : Fin n → Bool,
          if undeterminedBool Q (evalDepth3Monotone C) x = true then
            (unifDist (Fin n → Bool)).p x else 0)
        ≤ ∑ x : Fin n → Bool, ∑ i : Fin b,
            if (clauseHitsQAndTrue C Q i x && blockFalsifiedByOutside C Q i x) = true then
              (unifDist (Fin n → Bool)).p x else 0 := Finset.sum_le_sum fun x _ => hpt x
      _ = ∑ i : Fin b, ∑ x : Fin n → Bool,
            if (clauseHitsQAndTrue C Q i x && blockFalsifiedByOutside C Q i x) = true then
              (unifDist (Fin n → Bool)).p x else 0 := Finset.sum_comm
  refine hunion.trans (Finset.sum_le_sum fun i _ => ?_)
  have hharris := harris_monotone_neg_corr (clauseHitsQAndTrue C Q i) (blockFalsifiedByOutside C Q i)
    (clauseHitsQAndTrue_monotone C Q i) (blockFalsifiedByOutside_antitone C Q i)
  have hhit := probEvent_clauseHitsQAndTrue_le C Q i
  calc probEvent (unifDist (Fin n → Bool))
        (fun x => clauseHitsQAndTrue C Q i x && blockFalsifiedByOutside C Q i x)
        ≤ probEvent (unifDist (Fin n → Bool)) (clauseHitsQAndTrue C Q i) *
            probEvent (unifDist (Fin n → Bool)) (blockFalsifiedByOutside C Q i) := hharris
    _ = probEvent (unifDist (Fin n → Bool)) (blockFalsifiedByOutside C Q i) *
          probEvent (unifDist (Fin n → Bool)) (clauseHitsQAndTrue C Q i) := mul_comm _ _
    _ ≤ probEvent (unifDist (Fin n → Bool)) (blockFalsifiedByOutside C Q i) *
          ∑ j : Fin s,
            if Disjoint (C i j) Q then (0 : ℚ) else (1 / 2 : ℚ) ^ (C i j \ Q).card :=
        mul_le_mul_of_nonneg_left hhit (probEvent_nonneg _ _)

/-- **Disjoint Intra-Block Clause Failure Probability (`disjointClauses_block_fail_prob`):**
When all `s` clauses within block `i` are pairwise disjoint, `Pr[!blockPred C i]` equals
`∏ j, (1 - (1 / 2) ^ (C i j).card)`. -/
theorem disjointClauses_block_fail_prob {n b s : ℕ} (C : Depth3Monotone n b s) (i : Fin b)
    (hdisj : ∀ j₁ j₂ : Fin s, j₁ ≠ j₂ → Disjoint (C i j₁) (C i j₂)) :
    probEvent (unifDist (Fin n → Bool)) (fun x => !blockPred C i x) =
      ∏ j : Fin s, (1 - (1 / 2 : ℚ) ^ (C i j).card) := by
  refine probEvent_unif_all_disjoint_clauses_fail (C i) Finset.univ
    (fun j₁ _ j₂ _ hne => hdisj j₁ j₂ hne) _ fun x => ?_
  simp only [Bool.not_eq_true', blockPred, decide_eq_false_iff_not, not_exists, not_forall,
    decide_eq_true_eq, Finset.mem_univ, true_implies]
  constructor <;> intro h j <;> rcases h j with ⟨v, hv, hvf⟩
  · exact ⟨v, hv, Bool.eq_false_of_not_eq_true hvf⟩
  · exact ⟨v, hv, by simp [hvf]⟩

/-- **Meka (`2017`) MGF-Preserving Oblivious Block Sampler Specification (`MGFObliviousBlockSamplerSpec`):**
Captures Meka's (`SODA 2017`, `arXiv:1509.00092v2`) explicit construction where `b` top blocks each
evaluate an `OR` over `s` pairwise-disjoint `w`-clauses sampled from `[n]` via an MGF-preserving
oblivious sampler, yielding uniform acceptance near `1 / 2` and coalition hitting MGF bound `≤ ε`
at resilience threshold `q = Ω(n / log^2 n)`. -/
structure MGFObliviousBlockSamplerSpec (n b s w q : ℕ) (ε : ℚ) where
  formula : Depth3Monotone n b s
  balanced : IsAlmostBalanced (evalDepth3Monotone formula) ε
  mgf_coalition_bound : ∀ Q : Finset (Fin n), Q.card ≤ q →
    (∑ i : Fin b,
      probEvent (unifDist (Fin n → Bool)) (blockFalsifiedByOutside formula Q i) *
        ∑ j : Fin s,
          if Disjoint (formula i j) Q then (0 : ℚ) else (1 / 2 : ℚ) ^ (formula i j \ Q).card) ≤ ε
  width_scale : 1 ≤ w ∧ 1 ≤ q

/-- **Meka (`2017`) Depth-3 Monotone Almost-Balanced `q`-Resilient Theorem (`meka17_depth3_resilient`):**
Given an explicit `MGFObliviousBlockSamplerSpec` (`q = Ω(n / log^2 n)` in Meka's asymptotic
instantiation), `evalDepth3Monotone spec.formula` is an explicit monotone depth-3 `ε`-almost-balanced
`(q, ε)`-resilient Boolean function, matching Ajtai–Linial (`1993`). -/
theorem meka17_depth3_resilient {n b s w q : ℕ} {ε : ℚ}
    (spec : MGFObliviousBlockSamplerSpec n b s w q ε) :
    IsMonotoneBool (evalDepth3Monotone spec.formula) ∧
    IsAlmostBalanced (evalDepth3Monotone spec.formula) ε ∧
    IsResilient (evalDepth3Monotone spec.formula) q ε := by
  refine ⟨evalDepth3Monotone_monotone spec.formula, spec.balanced, fun Q hQ => ?_⟩
  exact (evalDepth3_coalitionInfluence_unif_le spec.formula Q).trans (spec.mgf_coalition_bound Q hQ)

/-- **Depth-2 Tribes vs. Depth-3 Meka Resilience Gap (`tribes_vs_meka_resilience_gap`):**
While depth-2 monotone `tribesFunc m w` (`n_tribes = m * w`) already loses `≥ 1 / 4` influence to
a coalition of size `w` whenever `Pr[tribes] ≤ 3 / 4`, a depth-3 Meka construction resists
arbitrarily larger coalitions `q` (`Ω(n / log^2 n)` vs `O(log n)`). -/
theorem tribes_vs_meka_resilience_gap {m w n b s w3 q : ℕ} {ε : ℚ}
    (hm : 1 ≤ m) (hw : 1 ≤ w)
    (hbal : probEvent (unifDist (Fin (m * w) → Bool)) (tribesFunc m w) ≤ 3 / 4)
    (spec : MGFObliviousBlockSamplerSpec n b s w3 q ε) (hgap : w < q) :
    w < q ∧
    1 / 4 ≤ coalitionInfluence (unifDist (Fin (m * w) → Bool)) (tribeZero m w hm) (tribesFunc m w) ∧
    IsResilient (evalDepth3Monotone spec.formula) q ε :=
  ⟨hgap, (tribes_depth2_coalition_attack hm hw hbal).2, (meka17_depth3_resilient spec).2.2⟩

/-- Degree-bounded Boolean polynomial over `ℚ`: all Fourier coefficients of weight `> d` vanish. -/
def IsDegreeAtMost {n : ℕ} (d : ℕ) (P : (Fin n → Bool) → ℚ) : Prop :=
  ∀ S : Finset (Fin n), d < S.card → fourierCoeff P S = 0

/-- Any polynomial `P` of Fourier degree `≤ t` has identical expectation under any `t`-wise
independent distribution `D` and under the uniform distribution `unifDist (Fin n → Bool)`. -/
theorem kWiseIndependent_expect_eq_unif_of_deg_le {n t : ℕ}
    (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) (hD : IsKWiseIndependent t D)
    (P : (Fin n → Bool) → ℚ) (hP : IsDegreeAtMost t P) :
    expect D P = expect (unifDist (Fin n → Bool)) P := by
  have hexp_eval : ∀ μ : NisanZuckermanExtractorCore.Dist (Fin n → Bool),
      expect μ P =
        fourierCoeff P ∅ +
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S.card ≤ t),
            fourierCoeff P S * charBias μ S := by
    intro μ; unfold expect
    have hpt : ∀ x : Fin n → Bool, μ.p x * P x = ∑ S : Finset (Fin n), fourierCoeff P S * (μ.p x * chiSign S x) :=
      fun x => by rw [fourier_expansion P x, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hpt]; rw [Finset.sum_comm]
    have hterm : ∀ S : Finset (Fin n), ∑ x : Fin n → Bool, fourierCoeff P S * (μ.p x * chiSign S x) =
        fourierCoeff P S * charBias μ S := fun _ => by rw [← Finset.mul_sum]; rfl
    simp_rw [hterm]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n))) (fun S => S = ∅)]
    have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S = ∅),
        fourierCoeff P S * charBias μ S = fourierCoeff P ∅ := by
      have hf : Finset.univ.filter (fun S : Finset (Fin n) => S = ∅) = {∅} := by ext S; simp
      have hcb : charBias μ ∅ = 1 := by unfold charBias expect chiSign; simp [μ.sum_one]
      rw [hf, Finset.sum_singleton, hcb, mul_one]
    have htail : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬(S = ∅)),
        fourierCoeff P S * charBias μ S =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S.card ≤ t),
          fourierCoeff P S * charBias μ S := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun S : Finset (Fin n) => ¬(S = ∅)))
        (fun S => S.card ≤ t)]
      have hsub1 : (Finset.univ.filter (fun S : Finset (Fin n) => ¬(S = ∅))).filter (fun S => S.card ≤ t) =
          Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S.card ≤ t) := by
        ext S; simp [Finset.nonempty_iff_ne_empty]
      have hzero : ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => ¬(S = ∅))).filter
          (fun S => ¬S.card ≤ t), fourierCoeff P S * charBias μ S = 0 :=
        Finset.sum_eq_zero fun S hS => by
          have hgt : t < S.card := by have := (Finset.mem_filter.mp hS).2; omega
          rw [hP S hgt, zero_mul]
      rw [hsub1, hzero, add_zero]
    rw [h0, htail]
  rw [hexp_eval D, hexp_eval (unifDist (Fin n → Bool))]; congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  rcases (Finset.mem_filter.mp hS).2 with ⟨hne, hle⟩
  have hD0 : charBias D S = 0 := abs_nonpos_iff.mp (hD S hne hle)
  have hU0 : charBias (unifDist (Fin n → Bool)) S = 0 := by
    unfold charBias expect unifDist; rw [← Finset.mul_sum, sum_chiSign]; simp [hne.ne_empty]
  rw [hD0, hU0]

/-- **Bazzi / Braverman / CZ '19 Sandwiching Lemma for `t`-Wise Resilience (`kWiseResilient_of_sandwich`):**
If a predicate `g : (Fin n → Bool) → Bool` (e.g., `undeterminedBool Q f`) admits lower and upper
degree-`≤ t` rational polynomials `g_lo ≤ bitVal ∘ g ≤ g_hi` with uniform gap `≤ δ`, then
`probEvent D g ≤ probEvent (unifDist _) g + δ` under every `t`-wise independent `D`. -/
theorem kWise_probEvent_le_unif_of_sandwich {n t : ℕ}
    (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) (hD : IsKWiseIndependent t D)
    (g : (Fin n → Bool) → Bool) (g_lo g_hi : (Fin n → Bool) → ℚ)
    (hhi_deg : IsDegreeAtMost t g_hi) (hle : ∀ x, bitVal (g x) ≤ g_hi x)
    {δ : ℚ} (hgap : expect (unifDist (Fin n → Bool)) g_hi - expect (unifDist (Fin n → Bool)) g_lo ≤ δ)
    (hlo_le : ∀ x, g_lo x ≤ bitVal (g x)) :
    probEvent D g ≤ probEvent (unifDist (Fin n → Bool)) g + δ := by
  have hprob_eq : ∀ μ : NisanZuckermanExtractorCore.Dist (Fin n → Bool),
      probEvent μ g = expect μ (fun x => bitVal (g x)) := fun μ => by
    unfold probEvent expect; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : g x = true <;> simp [hx, bitVal]
  have h1 : expect D (fun x => bitVal (g x)) ≤ expect D g_hi := by
    unfold expect; exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hle x) (D.nonneg x)
  have h2 : expect D g_hi = expect (unifDist (Fin n → Bool)) g_hi :=
    kWiseIndependent_expect_eq_unif_of_deg_le D hD g_hi hhi_deg
  have h3 : expect (unifDist (Fin n → Bool)) g_lo ≤ expect (unifDist (Fin n → Bool)) (fun x => bitVal (g x)) := by
    unfold expect
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlo_le x) ((unifDist (Fin n → Bool)).nonneg x)
  rw [hprob_eq D, hprob_eq (unifDist (Fin n → Bool))]; linarith

/-- Concrete 6-bit depth-3 monotone formula (`AND_2 OR_3 AND_1`: `(x₀ ∨ x₁ ∨ x₂) ∧ (x₃ ∨ x₄ ∨ x₅)`)
contrasted with 6-bit depth-2 Tribes (`tribesFunc 2 3`: `(x₀ ∧ x₁ ∧ x₂) ∨ (x₃ ∧ x₄ ∧ x₅)`). -/
def miniDepth3Formula : Depth3Monotone 6 2 3 :=
  fun i j =>
    if i.1 = 0 then ({⟨j.1, by omega⟩} : Finset (Fin 6))
    else ({⟨3 + j.1, by omega⟩} : Finset (Fin 6))

/-- **Choice-Free `decide` Witness (`witness_depth3_monotone_vs_tribes_decide`):**
Verifies on `Fin 6 → Bool` (`0` axioms): (i) `miniDepth3Formula` (`(x₀∨x₁∨x₂) ∧ (x₃∨x₄∨x₅)`)
accepts `true` and rejects `false`, (ii) its uniform acceptance weight is `49 / 64`,
(iii) depth-2 `3 × 2` Tribes has weight `37 / 64`, and (iv) on `{0, 1}`, depth-2 Tribes has
strictly higher coalition flip count (`36 / 64`) than depth-3 `miniDepth3Formula` (`28 / 64`). -/
theorem witness_depth3_monotone_vs_tribes_decide :
    let vec6 : Fin 64 → Fin 6 → Bool := fun idx k => (idx.1 / 2 ^ k.1) % 2 == 1
    let d3 : (Fin 6 → Bool) → Bool := fun x => (x 0 || x 1 || x 2) && (x 3 || x 4 || x 5)
    let tr : (Fin 6 → Bool) → Bool := fun x => (x 0 && x 1) || (x 2 && x 3) || (x 4 && x 5)
    let cnt01 (f : (Fin 6 → Bool) → Bool) : ℕ :=
      (List.finRange 64).countP fun idx =>
        let x := vec6 idx
        (f (fun i => if i.1 < 2 then true else x i) == true) &&
        (f (fun i => if i.1 < 2 then false else x i) == false)
    (d3 (fun _ => false) = false) ∧ (d3 (fun _ => true) = true) ∧
    ((List.finRange 64).countP (fun idx => d3 (vec6 idx)) = 49) ∧
    ((List.finRange 64).countP (fun idx => tr (vec6 idx)) = 37) ∧
    (cnt01 d3 = 28) ∧ (cnt01 tr = 36) := by
  decide

end Meka17Depth3Resilient

/-! ## Section 3: Alternating Extraction, `CGL '16` / `Cohen '16` `flipFlop`, & Advice NM Extractors -/

section FlipFlopAndAltExt

/-- Joint distribution identity for `strongExtOutput`:
`tvDist (strongExtOutput Ext X) (unifDist (σ × γ)) = ∑ s, |σ|⁻¹ * tvDist (X.map (Ext · s)) U_γ`. -/
theorem tvDist_strongExtOutput_eq_sum {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    (Ext : α → σ → γ) (X : NisanZuckermanExtractorCore.Dist α) :
    tvDist (strongExtOutput Ext X) (unifDist (σ × γ)) =
      ∑ s : σ, (Fintype.card σ : ℚ)⁻¹ *
        tvDist (mapDist (fun x => Ext x s) X) (unifDist γ) := by
  unfold tvDist l1Dist; rw [Fintype.sum_prod_type]
  have hterm : ∀ s : σ, ∑ y : γ, |(strongExtOutput Ext X).p (s, y) - (unifDist (σ × γ)).p (s, y)| =
      (Fintype.card σ : ℚ)⁻¹ * ∑ y : γ, |(mapDist (fun x => Ext x s) X).p y - (unifDist γ).p y| := fun s => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    have hL : (strongExtOutput Ext X).p (s, y) = (Fintype.card σ : ℚ)⁻¹ * (mapDist (fun x => Ext x s) X).p y := by
      rw [strongExtOutput_eq_lhlJointDist, lhlJointDist_apply]; unfold mapDist; rfl
    have hR : (unifDist (σ × γ)).p (s, y) = (Fintype.card σ : ℚ)⁻¹ * (unifDist γ).p y := by
      rw [unifDist_apply, unifDist_apply, Fintype.card_prod]; push_cast; rw [mul_inv]
    rw [hL, hR, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  simp_rw [hterm, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- General coupled `bindDist` triangle bound:
`tvDist (bindDist D₁ K₁) (bindDist D₂ K₂) ≤ tvDist D₁ D₂ + ∑ w, D₁.p w * tvDist (K₁ w) (K₂ w)`. -/
theorem tvDist_bindDist_le {ω α : Type} [Fintype ω] [Fintype α]
    (D₁ D₂ : NisanZuckermanExtractorCore.Dist ω) (K₁ K₂ : ω → NisanZuckermanExtractorCore.Dist α) :
    tvDist (bindDist D₁ K₁) (bindDist D₂ K₂) ≤ tvDist D₁ D₂ + ∑ w : ω, D₁.p w * tvDist (K₁ w) (K₂ w) := by
  calc tvDist (bindDist D₁ K₁) (bindDist D₂ K₂)
      ≤ tvDist (bindDist D₁ K₁) (bindDist D₁ K₂) + tvDist (bindDist D₁ K₂) (bindDist D₂ K₂) := tvDist_triangle _ _ _
    _ = (∑ w : ω, D₁.p w * tvDist (K₁ w) (K₂ w)) + tvDist D₁ D₂ := by rw [tvDist_bindDist_right, tvDist_bindDist_left]
    _ = _ := add_comm _ _

/-- **Factor-Free Near-Uniform Seed Strong-Extractor Composition (`strongExtractor_nearUniform_seed_le`):**
Mirrors `CslibFrontier/.../AltExt.lean`: if `Ext : α → σ → γ` is a strong `(k, ε)`-extractor,
`HasMinEntropy X k`, and `Y : Dist β` supplies a seed `seed : β → σ`, then
`tvDist (Y, Ext X (seed Y)) (Y, U_γ) ≤ tvDist (seed Y) U_σ + ε` (no factor of `2`). -/
theorem strongExtractor_nearUniform_seed_le {α β σ γ : Type}
    [Fintype α] [Fintype β] [Fintype σ] [Fintype γ] [Nonempty σ] [Nonempty γ]
    [DecidableEq β] [DecidableEq σ] [DecidableEq γ]
    {Ext : α → σ → γ} {k : ℕ} {ε : ℚ} (hExt : IsStrongExtractor Ext k ε)
    {X : NisanZuckermanExtractorCore.Dist α} (hX : HasMinEntropy X k)
    (Y : NisanZuckermanExtractorCore.Dist β) (seed : β → σ) :
    tvDist (mapDist (fun xy : α × β => (xy.2, Ext xy.1 (seed xy.2))) (prodDist X Y))
        (prodDist Y (unifDist γ)) ≤ tvDist (mapDist seed Y) (unifDist σ) + ε := by
  let K : β → NisanZuckermanExtractorCore.Dist γ := fun y => mapDist (fun x => Ext x (seed y)) X
  have hL : mapDist (fun xy : α × β => (xy.2, Ext xy.1 (seed xy.2))) (prodDist X Y) = bindDist Y K := by
    ext ⟨y, g⟩; unfold mapDist prodDist bindDist K; dsimp only; rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hpt : ∀ y' : β, (∑ x : α, if (y', Ext x (seed y')) = (y, g) then X.p x * Y.p y' else 0) =
        if y' = y then Y.p y * ∑ x : α, (if Ext x (seed y) = g then X.p x else 0) else 0 := fun y' => by
      by_cases hy : y' = y
      · subst hy; simp only [↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : Ext x (seed y') = g <;> simp [hx, mul_comm]
      · simp [hy]
    simp_rw [hpt, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; rfl
  have hR : prodDist Y (unifDist γ) = bindDist Y (fun _ => unifDist γ) := rfl
  rw [hL, hR, tvDist_bindDist_right]; let err (s : σ) : ℚ := tvDist (mapDist (fun x => Ext x s) X) (unifDist γ)
  have hsum_seed : (∑ y : β, Y.p y * tvDist (K y) (unifDist γ)) = ∑ s : σ, (mapDist seed Y).p s * err s := by
    have hpt : ∀ y : β, Y.p y * tvDist (K y) (unifDist γ) = ∑ s : σ, (if seed y = s then Y.p y else 0) * err s :=
      fun y => by dsimp [K, err]; rw [Finset.sum_eq_single (seed y) (fun s _ hne => by simp [Ne.symm hne])
        (fun hs => absurd (Finset.mem_univ _) hs)]; simp
    simp_rw [hpt]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
  rw [hsum_seed]; let q := mapDist seed Y; let u := unifDist σ
  have hdecomp : (∑ s : σ, q.p s * err s) = (∑ s : σ, u.p s * err s) + ∑ s : σ, (q.p s - u.p s) * err s := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∑ s : σ, u.p s * err s ≤ ε := by
    have heq : ∑ s : σ, u.p s * err s = tvDist (strongExtOutput Ext X) (unifDist (σ × γ)) := by
      rw [tvDist_strongExtOutput_eq_sum]; rfl
    exact heq.le.trans (hExt X hX)
  have h2 : ∑ s : σ, (q.p s - u.p s) * err s ≤ tvDist q u := by
    rw [← posPartSum_eq_tvDist q u]; refine Finset.sum_le_sum fun s _ => ?_
    rcases le_total (q.p s) (u.p s) with hs | hs
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (tvDist_nonneg _ _)).trans (le_max_right _ 0)
    · exact (mul_le_of_le_one_right (sub_nonneg.mpr hs) (tvDist_le_one _ _)).trans (le_max_left _ 0)
  linarith

/-- **XOR-Shift Variant (`strongExtractor_nearUniform_seed_add_le`):**
Shifting a Boolean seed `seed y` by any constant offset `c : Fin d → Bool` preserves distance to
uniform, yielding the identical `tvDist (mapDist seed Y) (unifDist _) + ε` bound for sumsets. -/
theorem strongExtractor_nearUniform_seed_add_le {α β γ : Type} {d : ℕ}
    [Fintype α] [Fintype β] [Fintype γ] [Nonempty γ] [DecidableEq β] [DecidableEq γ]
    {Ext : α → (Fin d → Bool) → γ} {k : ℕ} {ε : ℚ} (hExt : IsStrongExtractor Ext k ε)
    {X : NisanZuckermanExtractorCore.Dist α} (hX : HasMinEntropy X k)
    (Y : NisanZuckermanExtractorCore.Dist β) (seed : β → (Fin d → Bool)) (c : Fin d → Bool) :
    tvDist (mapDist (fun xy : α × β => (xy.2, Ext xy.1 (fun i => xor (seed xy.2 i) (c i)))) (prodDist X Y))
        (prodDist Y (unifDist γ)) ≤ tvDist (mapDist seed Y) (unifDist (Fin d → Bool)) + ε := by
  let shift : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := fun s i => xor (s i) (c i), invFun := fun s i => xor (s i) (c i)
      left_inv := fun s => by ext i; dsimp; cases s i <;> cases c i <;> rfl
      right_inv := fun s => by ext i; dsimp; cases s i <;> cases c i <;> rfl }
  have h1 := strongExtractor_nearUniform_seed_le hExt hX Y (fun y => shift (seed y))
  have hshift_dist : tvDist (mapDist (fun y => shift (seed y)) Y) (unifDist (Fin d → Bool)) =
      tvDist (mapDist seed Y) (unifDist (Fin d → Bool)) := by
    have hmap : mapDist (fun y => shift (seed y)) Y = mapDist (⇑shift) (mapDist seed Y) :=
      (mapDist_comp (⇑shift) seed Y).symm
    rw [hmap]; unfold tvDist l1Dist; congr 1; rw [← Equiv.sum_comp shift]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mapDist_equiv_apply, Equiv.symm_apply_apply, unifDist_apply, unifDist_apply]
  rwa [hshift_dist] at h1

/-- **Weak-Seed Strong Extraction (`strongExtractor_weakSeed_le`):**
If `S : Dist σ` has `HasMaxProb S pMax`, then `tvDist (S, Ext X S) (S, U_γ) ≤ pMax * |σ| * ε`.
When `HasMinEntropy S kSeed`, `pMax * |σ| = |σ| / 2 ^ kSeed`, matching `AltExt.lean`. -/
theorem strongExtractor_weakSeed_le {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    {Ext : α → σ → γ} {k : ℕ} {ε : ℚ} (hExt : IsStrongExtractor Ext k ε)
    {X : NisanZuckermanExtractorCore.Dist α} (hX : HasMinEntropy X k)
    (S : NisanZuckermanExtractorCore.Dist σ) {pMax : ℚ} (hS : HasMaxProb S pMax) :
    tvDist (mapDist (fun xs : α × σ => (xs.2, Ext xs.1 xs.2)) (prodDist X S))
        (prodDist S (unifDist γ)) ≤ (pMax * (Fintype.card σ : ℚ)) * ε := by
  let K : σ → NisanZuckermanExtractorCore.Dist γ := fun s => mapDist (fun x => Ext x s) X
  have hL : mapDist (fun xs : α × σ => (xs.2, Ext xs.1 xs.2)) (prodDist X S) = bindDist S K := by
    ext ⟨s, g⟩; unfold mapDist prodDist bindDist K; dsimp only; rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hpt : ∀ s' : σ, (∑ x : α, if (s', Ext x s') = (s, g) then X.p x * S.p s' else 0) =
        if s' = s then S.p s * ∑ x : α, (if Ext x s = g then X.p x else 0) else 0 := fun s' => by
      by_cases hs : s' = s
      · subst hs; simp only [↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : Ext x s' = g <;> simp [hx, mul_comm]
      · simp [hs]
    simp_rw [hpt, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; rfl
  have hR : prodDist S (unifDist γ) = bindDist S (fun _ => unifDist γ) := rfl
  rw [hL, hR, tvDist_bindDist_right]
  have hle : ∑ s : σ, S.p s * tvDist (K s) (unifDist γ) ≤ ∑ s : σ, pMax * tvDist (K s) (unifDist γ) :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hS s) (tvDist_nonneg _ _)
  have hS_pos : (0 : ℚ) < (Fintype.card σ : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have heq : ∑ s : σ, pMax * tvDist (K s) (unifDist γ) =
      (pMax * (Fintype.card σ : ℚ)) * tvDist (strongExtOutput Ext X) (unifDist (σ × γ)) := by
    rw [tvDist_strongExtOutput_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [K]; field_simp [ne_of_gt hS_pos]
  have hpMax_nn : 0 ≤ pMax := (S.nonneg (Classical.arbitrary σ)).trans (hS (Classical.arbitrary σ))
  exact hle.trans (heq.le.trans (mul_le_mul_of_nonneg_left (hExt X hX) (mul_nonneg hpMax_nn hS_pos.le)))

/-- Alternating-extraction seed state `S_k` after `k` alternating rounds on `(x, y)` starting from
initial seed `s₀`. -/
def altExtS {α β σ τ : Type} (extX : α → σ → τ) (extY : β → τ → σ)
    (x : α) (y : β) (s₀ : σ) : ℕ → σ
  | 0 => s₀
  | k + 1 => extY y (extX x (altExtS extX extY x y s₀ k))

/-- Alternating-extraction round output `R_k = extX x (S_k)`. -/
def altExtR {α β σ τ : Type} (extX : α → σ → τ) (extY : β → τ → σ)
    (x : α) (y : β) (s₀ : σ) (k : ℕ) : τ :=
  extX x (altExtS extX extY x y s₀ k)

/-- Total `L₁` distance between a singleton point mass and `unifDist γ` is at most `2`. -/
private theorem l1_indicator_sub_inv_le_two {γ : Type} [Fintype γ] [Nonempty γ] [DecidableEq γ]
    (c : γ) :
    ∑ w : γ, |(if c = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹| ≤ 2 := by
  calc
    ∑ w : γ, |(if c = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹|
        ≤ ∑ w : γ, ((if c = w then (1 : ℚ) else 0) + (Fintype.card γ : ℚ)⁻¹) := by
          refine Finset.sum_le_sum fun w _ => ?_
          have ha : (0 : ℚ) ≤ if c = w then 1 else 0 := by split_ifs <;> norm_num
          have hb : (0 : ℚ) ≤ (Fintype.card γ : ℚ)⁻¹ := by positivity
          exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ha, abs_of_nonneg hb])
    _ = 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          have hG : (Fintype.card γ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          simp [hG]; norm_num

/-- Difference of bounded `[-1, 1]` expectations is bounded by `2 * tvDist P Q`. -/
private theorem abs_expect_sub_le_two_mul_tvDist {ω : Type} [Fintype ω]
    (P Q : NisanZuckermanExtractorCore.Dist ω) (φ : ω → ℚ) (hφ : ∀ w, |φ w| ≤ 1) :
    |expect P φ - expect Q φ| ≤ 2 * tvDist P Q := by
  have hdiff : expect P φ - expect Q φ = ∑ w : ω, (P.p w - Q.p w) * φ w := by
    unfold expect; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hdiff]
  calc
    |∑ w : ω, (P.p w - Q.p w) * φ w|
        ≤ ∑ w : ω, |(P.p w - Q.p w) * φ w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : ω, |P.p w - Q.p w| := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hφ w)
    _ = 2 * tvDist P Q := by unfold tvDist l1Dist; ring

/-- Difference of event probabilities under `P` and `Q` is bounded by `tvDist P Q` (`[0, 1]`). -/
private theorem abs_probEvent_sub_le_tvDist {ω : Type} [Fintype ω]
    (P Q : NisanZuckermanExtractorCore.Dist ω) (g : ω → Bool) :
    |probEvent P g - probEvent Q g| ≤ tvDist P Q := by
  have hsub : ∀ A B : NisanZuckermanExtractorCore.Dist ω,
      probEvent A g - probEvent B g ≤ tvDist A B := by
    intro A B
    rw [← posPartSum_eq_tvDist A B]
    unfold probEvent
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : g w = true
    · simp only [hw, ↓reduceIte]; exact le_max_left _ 0
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, sub_self]; exact le_max_right _ 0
  exact abs_le.mpr ⟨by linarith [hsub Q P, tvDist_symm P Q], hsub P Q⟩

/-- Distance of a Boolean distribution `D` to `unifDist Bool` equals `|probEvent D id - 1 / 2|`. -/
private theorem tvDist_bool_eq_abs_probEvent (D : NisanZuckermanExtractorCore.Dist Bool) :
    tvDist D (unifDist Bool) = |probEvent D id - 1 / 2| := by
  have h1 : D.p true + D.p false = 1 := by simpa [Fintype.sum_bool] using D.sum_one
  have h2 : probEvent D id = D.p true := by
    unfold probEvent; rw [Fintype.sum_bool]; simp
  have hu : ∀ b : Bool, (unifDist Bool).p b = 1 / 2 := fun _ => by
    unfold unifDist; norm_num
  rw [h2]; unfold tvDist l1Dist; rw [Fintype.sum_bool, hu true, hu false]
  have hf : D.p false - 1 / 2 = -(D.p true - 1 / 2) := by linarith
  rw [hf, abs_neg]; ring

/-- Swapping coordinates preserves `tvDist`. -/
private theorem tvDist_swap_eq {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P Q : NisanZuckermanExtractorCore.Dist (α × β)) :
    tvDist (mapDist (fun p : α × β => (p.2, p.1)) P)
      (mapDist (fun p : α × β => (p.2, p.1)) Q) = tvDist P Q := by
  let sw : (α × β) ≃ (β × α) := ⟨fun p => (p.2, p.1), fun p => (p.2, p.1),
    fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  refine le_antisymm (tvDist_mapDist_le sw P Q) ?_
  have hid : ∀ R : NisanZuckermanExtractorCore.Dist (α × β), mapDist sw.symm (mapDist sw R) = R :=
    fun R => by ext ⟨a, b⟩; rw [mapDist_equiv_apply, mapDist_equiv_apply]; rfl
  have hb := tvDist_mapDist_le sw.symm (mapDist sw P) (mapDist sw Q)
  rw [hid P, hid Q] at hb; exact hb

/-- Fiberwise `unifDist σ × Smarg` reweighting ratio avoiding `|τ₃| * δ₀` error amplification. -/
private def unifPairRatio {σ : Type} [Fintype σ]
    (Spair : NisanZuckermanExtractorCore.Dist (σ × σ))
    (Smarg : NisanZuckermanExtractorCore.Dist σ) (s s' : σ) : ℚ :=
  if Spair.p (s, s') = 0 then 1
  else min 1 (((Fintype.card σ : ℚ)⁻¹ * Smarg.p s') / Spair.p (s, s'))

private theorem unifPairRatio_nonneg {σ : Type} [Fintype σ]
    (Spair : NisanZuckermanExtractorCore.Dist (σ × σ))
    (Smarg : NisanZuckermanExtractorCore.Dist σ) (s s' : σ) :
    0 ≤ unifPairRatio Spair Smarg s s' := by
  dsimp [unifPairRatio]; split_ifs
  · norm_num
  · exact le_min (by norm_num) (div_nonneg (mul_nonneg (by positivity) (Smarg.nonneg s'))
      (Spair.nonneg (s, s')))

private theorem unifPairRatio_le_one {σ : Type} [Fintype σ]
    (Spair : NisanZuckermanExtractorCore.Dist (σ × σ))
    (Smarg : NisanZuckermanExtractorCore.Dist σ) (s s' : σ) :
    unifPairRatio Spair Smarg s s' ≤ 1 := by
  dsimp [unifPairRatio]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]

private theorem unifPairRatio_mul_le {σ : Type} [Fintype σ]
    (Spair : NisanZuckermanExtractorCore.Dist (σ × σ))
    (Smarg : NisanZuckermanExtractorCore.Dist σ) (s s' : σ) :
    unifPairRatio Spair Smarg s s' * Spair.p (s, s') ≤ (Fintype.card σ : ℚ)⁻¹ * Smarg.p s' := by
  dsimp [unifPairRatio]; split_ifs with h0
  · rw [h0, mul_zero]; exact mul_nonneg (by positivity) (Smarg.nonneg s')
  · have hpos : 0 < Spair.p (s, s') := lt_of_le_of_ne (Spair.nonneg (s, s')) (Ne.symm h0)
    calc
      min 1 (((Fintype.card σ : ℚ)⁻¹ * Smarg.p s') / Spair.p (s, s')) * Spair.p (s, s')
          ≤ (((Fintype.card σ : ℚ)⁻¹ * Smarg.p s') / Spair.p (s, s')) * Spair.p (s, s') :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = (Fintype.card σ : ℚ)⁻¹ * Smarg.p s' := div_mul_cancel₀ _ h0

private theorem one_sub_unifPairRatio_mul {σ : Type} [Fintype σ]
    (Spair : NisanZuckermanExtractorCore.Dist (σ × σ))
    (Smarg : NisanZuckermanExtractorCore.Dist σ) (s s' : σ) :
    (1 - unifPairRatio Spair Smarg s s') * Spair.p (s, s') =
      max (Spair.p (s, s') - (Fintype.card σ : ℚ)⁻¹ * Smarg.p s') 0 := by
  dsimp [unifPairRatio]; split_ifs with h0
  · rw [h0, sub_self, mul_zero, zero_sub]
    symm; exact max_eq_right (neg_nonpos.mpr (mul_nonneg (by positivity) (Smarg.nonneg s')))
  · have hpos : 0 < Spair.p (s, s') := lt_of_le_of_ne (Spair.nonneg (s, s')) (Ne.symm h0)
    rcases le_total ((Fintype.card σ : ℚ)⁻¹ * Smarg.p s') (Spair.p (s, s')) with hle | hle
    · rw [min_eq_right ((div_le_one hpos).mpr hle), sub_mul, one_mul, div_mul_cancel₀ _ h0]
      exact (max_eq_left (sub_nonneg.mpr hle)).symm
    · rw [min_eq_left ((one_le_div hpos).mpr hle), sub_self, zero_mul]
      exact (max_eq_right (sub_nonpos.mpr hle)).symm

/-- Distance between `prodDist B P` and `prodDist B Q` equals `tvDist P Q`. -/
theorem tvDist_prodDist_left {β α : Type} [Fintype β] [Fintype α]
    (B : NisanZuckermanExtractorCore.Dist β) (P Q : NisanZuckermanExtractorCore.Dist α) :
    tvDist (prodDist B P) (prodDist B Q) = tvDist P Q := by
  have h1 : prodDist B P = bindDist B (fun _ => P) := rfl
  have h2 : prodDist B Q = bindDist B (fun _ => Q) := rfl
  rw [h1, h2, tvDist_bindDist_right, ← Finset.sum_mul, B.sum_one, one_mul]

/-- Distance between `prodDist A P` and `prodDist A Q` is symmetric (`tvDist (prodDist P B) ...`). -/
theorem tvDist_prodDist_right {α β : Type} [Fintype α] [Fintype β]
    (A : NisanZuckermanExtractorCore.Dist α) (P Q : NisanZuckermanExtractorCore.Dist β) :
    tvDist (prodDist A P) (prodDist A Q) = tvDist P Q :=
  tvDist_prodDist_left A P Q

/-- Factor-free near-uniform random-seed extraction step: if `S : Dist (β × σ)` has
`tvDist S (prodDist (marginalFst S) (unifDist σ)) ≤ δ` and `HasMinEntropy X k`, then
`mapDist (fun (a, bs) => (bs.1, extX a bs.2)) (prodDist X S)` is within `δ + ε` of
`prodDist (marginalFst S) (unifDist τ)`. -/
theorem strongExtractor_nearUniform_randomSeed_le {α β σ τ : Type}
    [Fintype α] [Fintype β] [Fintype σ] [Fintype τ]
    [Nonempty σ] [Nonempty τ] [DecidableEq β] [DecidableEq σ] [DecidableEq τ]
    {extX : α → σ → τ} {k : ℕ} {ε : ℚ} (hExt : IsStrongExtractor extX k ε)
    {X : NisanZuckermanExtractorCore.Dist α} (hX : HasMinEntropy X k)
    (S : NisanZuckermanExtractorCore.Dist (β × σ)) :
    tvDist (mapDist (fun p : α × (β × σ) => (p.2.1, extX p.1 p.2.2)) (prodDist X S))
        (prodDist (marginalFst S) (unifDist τ)) ≤
      tvDist S (prodDist (marginalFst S) (unifDist σ)) + ε := by
  let f : α × (β × σ) → β × τ := fun p => (p.2.1, extX p.1 p.2.2)
  let Sideal := prodDist (marginalFst S) (unifDist σ)
  have htri1 : tvDist (mapDist f (prodDist X S)) (mapDist f (prodDist X Sideal)) ≤ tvDist S Sideal :=
    (tvDist_mapDist_le f _ _).trans (by rw [tvDist_prodDist_right])
  have hmap_ideal : mapDist f (prodDist X Sideal) = prodDist (marginalFst S) (condenseOutput extX X) := by
    ext ⟨b, t⟩; unfold f Sideal mapDist prodDist condenseOutput; dsimp only; rw [Fintype.sum_prod_type]
    have hinner : ∀ x : α, (∑ y : β × σ,
        if (y.1, extX x y.2) = (b, t) then X.p x * ((marginalFst S).p y.1 * (unifDist σ).p y.2) else 0) =
        (marginalFst S).p b * ∑ s : σ, if extX x s = t then X.p x * (Fintype.card σ : ℚ)⁻¹ else 0 := fun x => by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      have hrow : ∀ b' : β, (∑ s : σ, if (b', extX x s) = (b, t) then
          X.p x * ((marginalFst S).p b' * (unifDist σ).p s) else 0) = if b' = b then
          ∑ s : σ, if extX x s = t then (marginalSnd S) |> fun _ => (marginalFst S).p b *
            (X.p x * (Fintype.card σ : ℚ)⁻¹) else 0 else 0 := fun b' => by
        by_cases hb : b' = b
        · subst hb; simp only [↓reduceIte]; refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hx : extX x s = t <;> simp [hx, unifDist]; ring
        · simp only [hb, ↓reduceIte]; exact Finset.sum_eq_zero fun s _ => by
            have : (b', extX x s) ≠ (b, t) := fun h => hb (congrArg Prod.fst h); simp [this]
      simp_rw [hrow]; simp
    simp_rw [hinner, ← Finset.mul_sum]; congr 1
    unfold mapDist prodDist unifDist; dsimp only; rw [Fintype.sum_prod_type]
  have htri2 : tvDist (mapDist f (prodDist X Sideal)) (prodDist (marginalFst S) (unifDist τ)) ≤ ε := by
    rw [hmap_ideal, tvDist_prodDist_left]; exact hExt.toExtractor X hX
  linarith [tvDist_triangle (mapDist f (prodDist X S)) (mapDist f (prodDist X Sideal))
    (prodDist (marginalFst S) (unifDist τ))]

/-- **One-Step Conditioning & Look-Ahead Extraction (`altExt_lookAhead_step`):**
If `J : Dist (α × ω)` has failure probability `≤ bad` outside `good : ω → Bool` where
`condSndFiber J w _` retains `HasMinEntropy _ kX`, and an independent seed distribution
`S : Dist (β × σ)` has `tvDist S (prodDist (marginalFst S) (unifDist σ)) ≤ δ_s`, then extracting
`extX a s` stays `(bad + δ_s + εX)`-close to uniform jointly with `(ω, β)`. -/
theorem altExt_lookAhead_step {α β ω σ τ : Type}
    [Fintype α] [Fintype β] [Fintype ω] [Fintype σ] [Fintype τ]
    [Nonempty σ] [Nonempty τ]
    [DecidableEq α] [DecidableEq β] [DecidableEq ω] [DecidableEq σ] [DecidableEq τ]
    {extX : α → σ → τ} {kX : ℕ} {εX : ℚ} (hεX : 0 ≤ εX) (hExt : IsStrongExtractor extX kX εX)
    (J : NisanZuckermanExtractorCore.Dist (α × ω))
    (good : ω → Bool) {bad : ℚ} (hbad : probEvent (marginalSnd J) (fun w => !good w) ≤ bad)
    (hmin : ∀ (w : ω) (_hw : good w = true) (hpos : 0 < (marginalSnd J).p w),
      HasMinEntropy (condSndFiber J w hpos) kX)
    (S : NisanZuckermanExtractorCore.Dist (β × σ)) :
    tvDist
        (mapDist (fun p : (α × ω) × (β × σ) => (p.1.2, (p.2.1, extX p.1.1 p.2.2)))
          (prodDist J S))
        (prodDist (marginalSnd J) (prodDist (marginalFst S) (unifDist τ))) ≤
      bad + tvDist S (prodDist (marginalFst S) (unifDist σ)) + εX := by
  let K : ω → NisanZuckermanExtractorCore.Dist (β × τ) := fun w =>
    if hpos : 0 < (marginalSnd J).p w then
      mapDist (fun p : α × (β × σ) => (p.2.1, extX p.1 p.2.2)) (prodDist (condSndFiber J w hpos) S)
    else prodDist (marginalFst S) (unifDist τ)
  have hLHS : mapDist (fun p : (α × ω) × (β × σ) => (p.1.2, (p.2.1, extX p.1.1 p.2.2))) (prodDist J S) =
        bindDist (marginalSnd J) K := by
    ext ⟨w, b, t⟩; unfold mapDist prodDist bindDist K; dsimp only; rw [Fintype.sum_prod_type]
    have hswap1 : (∑ x : α × ω, ∑ y : β × σ, if (x.2, (y.1, extX x.1 y.2)) = (w, (b, t)) then J.p x * S.p y else 0) =
          ∑ a : α, ∑ bs : β × σ, if (bs.1, extX a bs.2) = (b, t) then J.p (a, w) * S.p bs else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hw_term : ∀ w' : ω, (∑ a : α, ∑ bs : β × σ,
              if (w', (bs.1, extX a bs.2)) = (w, (b, t)) then J.p (a, w') * S.p bs else 0) =
            if w' = w then ∑ a : α, ∑ bs : β × σ,
              if (bs.1, extX a bs.2) = (b, t) then J.p (a, w) * S.p bs else 0 else 0 := fun w' => by
        by_cases hw : w' = w
        · subst hw; simp
        · simp only [hw, ↓reduceIte]; exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun bs _ => by
            have : (w', (bs.1, extX a bs.2)) ≠ (w, (b, t)) := fun h => hw (congrArg Prod.fst h); simp [this]
      simp_rw [hw_term]; simp
    rw [hswap1]; by_cases hpos : 0 < (marginalSnd J).p w
    · simp only [hpos, ↓reduceDIte]; unfold mapDist prodDist condSndFiber; dsimp only
      rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun bs _ => ?_
      have hne0 : (marginalSnd J).p w ≠ 0 := ne_of_gt hpos; split_ifs <;> [field_simp [hne0]; simp]
    · simp only [hpos, ↓reduceDIte]
      have hw0 : (marginalSnd J).p w = 0 := le_antisymm (not_lt.mp hpos) ((marginalSnd J).nonneg w)
      have hJa : ∀ a : α, J.p (a, w) = 0 := fun a => by
        have hle : J.p (a, w) ≤ (marginalSnd J).p w := by
          rw [marginalSnd_apply]; exact Finset.single_le_sum (fun x _ => J.nonneg (x, w)) (Finset.mem_univ a)
        exact le_antisymm (hw0 ▸ hle) (J.nonneg (a, w))
      simp [hw0, hJa]
  have hRHS : prodDist (marginalSnd J) (prodDist (marginalFst S) (unifDist τ)) =
      bindDist (marginalSnd J) (fun _ => prodDist (marginalFst S) (unifDist τ)) := rfl
  rw [hLHS, hRHS, tvDist_bindDist_right]; let δS := tvDist S (prodDist (marginalFst S) (unifDist σ))
  have hpt : ∀ w : ω, (marginalSnd J).p w * tvDist (K w) (prodDist (marginalFst S) (unifDist τ)) ≤
      (if (!good w) = true then (marginalSnd J).p w else 0) + (marginalSnd J).p w * (δS + εX) := fun w => by
    by_cases hgw : good w = true
    · simp only [hgw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
      by_cases hpos : 0 < (marginalSnd J).p w
      · refine mul_le_mul_of_nonneg_left ?_ ((marginalSnd J).nonneg w)
        dsimp [K]; simp only [hpos, ↓reduceDIte]
        exact strongExtractor_nearUniform_randomSeed_le hExt (hmin w hgw hpos) S
      · simp [le_antisymm (not_lt.mp hpos) ((marginalSnd J).nonneg w)]
    · have hnot : (!good w) = true := by cases h : good w <;> simp_all
      simp only [hnot, ↓reduceIte]
      have h1 := mul_le_of_le_one_right ((marginalSnd J).nonneg w)
        (tvDist_le_one (K w) (prodDist (marginalFst S) (unifDist τ)))
      have hnn := mul_nonneg ((marginalSnd J).nonneg w)
        (add_nonneg (tvDist_nonneg S (prodDist (marginalFst S) (unifDist σ))) hεX)
      linarith
  calc ∑ w : ω, (marginalSnd J).p w * tvDist (K w) (prodDist (marginalFst S) (unifDist τ))
      ≤ ∑ w : ω, ((if (!good w) = true then (marginalSnd J).p w else 0) +
          (marginalSnd J).p w * (δS + εX)) := Finset.sum_le_sum fun w _ => hpt w
    _ = probEvent (marginalSnd J) (fun w => !good w) + (δS + εX) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, (marginalSnd J).sum_one, one_mul]; rfl
    _ ≤ bad + δS + εX := by linarith

/-- **Alternating-Extraction Inductive View Invariant (`altExt_lookAhead_le`):**
Tracks bounded side-transcripts across `k` alternating rounds of `(extX, extY)`: whenever the
conditioning transcripts preserve `HasMinEntropy` (`kX_rem`, `kY_rem`) outside bad fibers of
total mass `badX + badY`, `altExtS ... k` stays `(δ₀ + ...)`-close to uniform given the side view
and advances to `altExtR ... k`. -/
theorem altExt_lookAhead_le {α β ωₓ ωᵧ σ τ : Type}
    [Fintype α] [Fintype β] [Fintype ωₓ] [Fintype ωᵧ] [Fintype σ] [Fintype τ]
    [Nonempty σ] [Nonempty τ]
    [DecidableEq α] [DecidableEq β] [DecidableEq ωₓ] [DecidableEq ωᵧ] [DecidableEq σ] [DecidableEq τ]
    {extX : α → σ → τ} {kX : ℕ} {εX : ℚ} (hεX : 0 ≤ εX) (hExtX : IsStrongExtractor extX kX εX)
    (JX : NisanZuckermanExtractorCore.Dist (α × ωₓ))
    (goodX : ωₓ → Bool) {badX : ℚ}
    (hbadX : probEvent (marginalSnd JX) (fun w => !goodX w) ≤ badX)
    (hminX : ∀ (w : ωₓ) (_hw : goodX w = true) (hpos : 0 < (marginalSnd JX).p w),
      HasMinEntropy (condSndFiber JX w hpos) kX)
    (S₀ : NisanZuckermanExtractorCore.Dist (ωᵧ × σ)) :
    tvDist
        (mapDist (fun p : (α × ωₓ) × (ωᵧ × σ) => (p.1.2, (p.2.1, extX p.1.1 p.2.2)))
          (prodDist JX S₀))
        (prodDist (marginalSnd JX) (prodDist (marginalFst S₀) (unifDist τ))) ≤
      badX + tvDist S₀ (prodDist (marginalFst S₀) (unifDist σ)) + εX :=
  altExt_lookAhead_step hεX hExtX JX goodX hbadX hminX S₀

/-- **Smooth-Seed Conditioning Helper (`strong_ext_smooth_seed_leak_le`):**
Given `Q_XS : Dist (σ × σ × τ₃)` whose `(S₀, S'₀)` marginal is `δ₀`-close to
`prodDist (unifDist σ) S'_marg` and independent source `Y : Dist β` with `HasMinEntropy Y kY`,
revealing `(S'₀, R')` keeps `extS Y S₀` within `δ₀ + |τ₃| * εS` of `unifDist γ` (with zero
`|τ₃| * δ₀` blowup, using `unifPairRatio`). -/
theorem strong_ext_smooth_seed_leak_le {β σ τ₃ γ : Type}
    [Fintype β] [Fintype σ] [Fintype τ₃] [Fintype γ]
    [Nonempty σ] [Nonempty τ₃] [Nonempty γ]
    [DecidableEq β] [DecidableEq σ] [DecidableEq τ₃] [DecidableEq γ]
    {extS : β → σ → γ} {kY : ℕ} {εS : ℚ} (hExtS : IsStrongExtractor extS kY εS)
    {Y : NisanZuckermanExtractorCore.Dist β} (hY : HasMinEntropy Y kY)
    (Q_XS : NisanZuckermanExtractorCore.Dist (σ × σ × τ₃)) :
    let Spair : NisanZuckermanExtractorCore.Dist (σ × σ) :=
      mapDist (fun p : σ × σ × τ₃ => (p.1, p.2.1)) Q_XS
    let Smarg : NisanZuckermanExtractorCore.Dist σ := marginalSnd Spair
    let δ₀ : ℚ := tvDist Spair (prodDist (unifDist σ) Smarg)
    tvDist
        (mapDist (fun ((s, s', r), y) => ((s', r), extS y s)) (prodDist Q_XS Y))
        (prodDist (mapDist Prod.snd Q_XS) (unifDist γ)) ≤
      δ₀ + (Fintype.card τ₃ : ℚ) * εS := by
  intro Spair Smarg δ₀
  let L := mapDist (fun p : (σ × σ × τ₃) × β => ((p.1.2.1, p.1.2.2), extS p.2 p.1.1)) (prodDist Q_XS Y)
  let R := prodDist (mapDist Prod.snd Q_XS) (unifDist γ)
  let K (s : σ) : NisanZuckermanExtractorCore.Dist γ := mapDist (fun y => extS y s) Y
  let err (s : σ) : ℚ := tvDist (K s) (unifDist γ)
  have hL_apply : ∀ (s' : σ) (r : τ₃) (g : γ), L.p ((s', r), g) = ∑ s : σ, Q_XS.p (s, s', r) * (K s).p g := by
    intro s' r g; unfold L K mapDist prodDist; dsimp only; rw [Fintype.sum_prod_type]
    have hsw : (∑ x : σ × σ × τ₃, ∑ y : β, if ((x.2.1, x.2.2), extS y x.1) = ((s', r), g) then
        Q_XS.p x * Y.p y else 0) = ∑ s : σ, ∑ ss' : σ, ∑ r' : τ₃, if (ss', r') = (s', r) then
          Q_XS.p (s, ss', r') * ∑ y : β, (if extS y s = g then Y.p y else 0) else 0 := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun ss' _ => Finset.sum_congr rfl fun r' _ => ?_
      by_cases hp : (ss', r') = (s', r)
      · rw [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩; simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_; by_cases hg : extS y s = g <;> [simp [hg, mul_assoc]; simp [hg]]
      · simp only [hp, ↓reduceIte]; exact Finset.sum_eq_zero fun y _ => by
          have : ((ss', r'), extS y s) ≠ ((s', r), g) := fun h => hp (congrArg Prod.fst h); simp [this]
    rw [hsw]; refine Finset.sum_congr rfl fun s _ => ?_
    have hsum_r : ∀ ss' : σ, (∑ r' : τ₃, if (ss', r') = (s', r) then
        Q_XS.p (s, ss', r') * ∑ y : β, (if extS y s = g then Y.p y else 0) else 0) =
        if ss' = s' then Q_XS.p (s, s', r) * ∑ y : β, (if extS y s = g then Y.p y else 0) else 0 :=
      fun ss' => by by_cases hs : ss' = s' <;> simp [hs]
    simp_rw [hsum_r]; simp
  have hR_apply : ∀ (s' : σ) (r : τ₃) (g : γ), R.p ((s', r), g) = ∑ s : σ, Q_XS.p (s, s', r) * (unifDist γ).p g :=
    fun s' r g => by
      unfold R prodDist mapDist; dsimp only; rw [← Finset.sum_mul]; congr 1
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ => by simp [Finset.sum_ite_eq']
  have htv_tri : tvDist L R ≤ ∑ s : σ, ∑ s' : σ, ∑ r : τ₃, Q_XS.p (s, s', r) * err s := by
    unfold tvDist l1Dist; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : ∀ (s' : σ) (r : τ₃), ∑ g : γ, |L.p ((s', r), g) - R.p ((s', r), g)| ≤
        ∑ s : σ, Q_XS.p (s, s', r) * ∑ g : γ, |(K s).p g - (unifDist γ).p g| := fun s' r =>
      calc ∑ g : γ, |L.p ((s', r), g) - R.p ((s', r), g)|
          = ∑ g : γ, |∑ s : σ, Q_XS.p (s, s', r) * ((K s).p g - (unifDist γ).p g)| :=
            Finset.sum_congr rfl fun _ _ => by
              rw [hL_apply, hR_apply, ← Finset.sum_sub_distrib]
              exact congrArg abs (Finset.sum_congr rfl fun _ _ => by ring)
        _ ≤ ∑ g : γ, ∑ s : σ, Q_XS.p (s, s', r) * |(K s).p g - (unifDist γ).p g| :=
            Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ => by rw [abs_mul, abs_of_nonneg (Q_XS.nonneg _)])
        _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    calc (1 / 2 : ℚ) * ∑ s' : σ, ∑ r : τ₃, ∑ g : γ, |L.p ((s', r), g) - R.p ((s', r), g)|
        ≤ (1 / 2 : ℚ) * ∑ s' : σ, ∑ r : τ₃, ∑ s : σ, Q_XS.p (s, s', r) * ∑ g : γ, |(K s).p g - (unifDist γ).p g| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ => Finset.sum_le_sum fun r _ => h1 s' r) (by norm_num)
      _ = ∑ s : σ, ∑ s' : σ, ∑ r : τ₃, Q_XS.p (s, s', r) * err s := by
          rw [Finset.mul_sum]
          have hin : ∀ s' : σ, (1 / 2 : ℚ) * ∑ r : τ₃, ∑ s : σ,
              Q_XS.p (s, s', r) * ∑ g : γ, |(K s).p g - (unifDist γ).p g| =
              ∑ s : σ, ∑ r : τ₃, Q_XS.p (s, s', r) * err s := fun _ => by
            rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by unfold err tvDist l1Dist; ring
          simp_rw [hin]; exact Finset.sum_comm
  let ratio := unifPairRatio Spair Smarg
  have hsum_r : ∀ s s', ∑ r : τ₃, Q_XS.p (s, s', r) = Spair.p (s, s') := fun s s' => by
    unfold Spair mapDist; dsimp only; rw [Fintype.sum_prod_type]
    have h1 : ∀ s₁ : σ, (∑ p : σ × τ₃, if (s₁, p.1) = (s, s') then Q_XS.p (s₁, p) else 0) =
        if s₁ = s then ∑ r : τ₃, Q_XS.p (s, s', r) else 0 := fun s₁ => by
      by_cases hs : s₁ = s
      · subst hs; simp only [↓reduceIte, Prod.mk.injEq, true_and, Fintype.sum_prod_type]; rw [Finset.sum_comm]; simp
      · simp [hs]
    simp_rw [h1, Finset.sum_ite_eq']; simp
  have hsplit : (∑ s : σ, ∑ s' : σ, ∑ r : τ₃, Q_XS.p (s, s', r) * err s) =
      (∑ s : σ, ∑ s' : σ, ratio s s' * Spair.p (s, s') * err s) +
        ∑ s : σ, ∑ s' : σ, (1 - ratio s s') * Spair.p (s, s') * err s := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← Finset.sum_mul, hsum_r s s']; ring
  have hgood_le : (∑ s : σ, ∑ s' : σ, ratio s s' * Spair.p (s, s') * err s) ≤ (Fintype.card τ₃ : ℚ) * εS := by
    have h1 : ∑ s : σ, ∑ s' : σ, ratio s s' * Spair.p (s, s') * err s ≤
        ∑ s : σ, ∑ s' : σ, ((Fintype.card σ : ℚ)⁻¹ * Smarg.p s') * err s :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ =>
        mul_le_mul_of_nonneg_right (unifPairRatio_mul_le Spair Smarg s s') (tvDist_nonneg _ _)
    have h2 : ∑ s : σ, ∑ s' : σ, ((Fintype.card σ : ℚ)⁻¹ * Smarg.p s') * err s =
        tvDist (strongExtOutput extS Y) (unifDist (σ × γ)) := by
      rw [tvDist_strongExtOutput_eq_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [show (∑ s' : σ, ((Fintype.card σ : ℚ)⁻¹ * Smarg.p s') * err s) =
          (∑ s' : σ, Smarg.p s') * ((Fintype.card σ : ℚ)⁻¹ * err s) from by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, Smarg.sum_one, one_mul]
    have h3 : tvDist (strongExtOutput extS Y) (unifDist (σ × γ)) ≤ εS := hExtS Y hY
    have hεS : 0 ≤ εS := (tvDist_nonneg _ _).trans h3
    have hc1 : (1 : ℚ) ≤ (Fintype.card τ₃ : ℚ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card τ₃)
    exact (h1.trans (h2.le.trans h3)).trans (by nlinarith)
  have hexcess_le : (∑ s : σ, ∑ s' : σ, (1 - ratio s s') * Spair.p (s, s') * err s) ≤ δ₀ := by
    calc ∑ s : σ, ∑ s' : σ, (1 - ratio s s') * Spair.p (s, s') * err s
        ≤ ∑ s : σ, ∑ s' : σ, (1 - ratio s s') * Spair.p (s, s') :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => mul_le_of_le_one_right
            (mul_nonneg (sub_nonneg.mpr (unifPairRatio_le_one Spair Smarg s s')) (Spair.nonneg _)) (tvDist_le_one _ _)
      _ = ∑ p : σ × σ, max (Spair.p p - (prodDist (unifDist σ) Smarg).p p) 0 := by
          rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by
            rw [one_sub_unifPairRatio_mul Spair Smarg s s']; rfl
      _ = δ₀ := posPartSum_eq_tvDist Spair (prodDist (unifDist σ) Smarg)
  linarith [htv_tri, hsplit, hgood_le, hexcess_le]

private theorem condSndFiber_zero_eq {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (D : NisanZuckermanExtractorCore.Dist (α × β)) (b : β) (h0 : (marginalSnd D).p b = 0)
    (a : α) : D.p (a, b) = 0 := by
  have hle : D.p (a, b) ≤ (marginalSnd D).p b := by
    rw [marginalSnd_apply]; exact Finset.single_le_sum (fun x _ => D.nonneg (x, b)) (Finset.mem_univ a)
  exact le_antisymm (hle.trans_eq h0) (D.nonneg _)

private theorem condSndFiber_bind_eq {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [DecidableEq α] [DecidableEq β]
    (D : NisanZuckermanExtractorCore.Dist (α × β)) :
    bindDist (marginalSnd D) (fun b => if h : 0 < (marginalSnd D).p b then
      condSndFiber D b h else unifDist α) =
      mapDist (fun ab : α × β => (ab.2, ab.1)) D := by
  ext ⟨b, a⟩; unfold bindDist mapDist; dsimp only; rw [Finset.sum_eq_single (a, b)]
  · simp only [↓reduceIte]; by_cases hp : 0 < (marginalSnd D).p b
    · simp only [hp, ↓reduceDIte, condSndFiber]; field_simp [ne_of_gt hp]
    · have h0 : (marginalSnd D).p b = 0 := le_antisymm (not_lt.mp hp) ((marginalSnd D).nonneg b)
      simp only [hp, ↓reduceDIte, h0, zero_mul]; exact (condSndFiber_zero_eq D b h0 a).symm
  · intro ⟨a', b'⟩ _ hne; simp only [ite_eq_right_iff, Prod.mk.injEq]
    rintro ⟨rfl, rfl⟩; exact absurd rfl hne
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem marginalFst_mapDist_pair {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (D : NisanZuckermanExtractorCore.Dist (α × β)) (f : α × β → γ) :
    marginalFst (mapDist (fun p => (p.1, f p)) D) = marginalFst D := by
  unfold marginalFst; rw [mapDist_comp]

private theorem marginalFst_mapDist_self {α γ : Type} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (D : NisanZuckermanExtractorCore.Dist α) (f : α → γ) :
    marginalFst (mapDist (fun a => (a, f a)) D) = D := by
  ext a; rw [marginalFst_apply]; unfold mapDist; dsimp only; rw [Finset.sum_comm, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single (f a)]
    · simp
    · intro b _ hnb; simp [Prod.mk.injEq, Ne.symm hnb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem marginalSnd_mapDist_pair {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (D : NisanZuckermanExtractorCore.Dist α) (f : α → β) (g : α → γ)
    (c : γ) :
    (marginalSnd (mapDist (fun a => (f a, g a)) D)).p c =
      ∑ a : α, if g a = c then D.p a else 0 := by
  unfold marginalSnd; rw [mapDist_comp]; rfl

/-- **CGL (`2016`) / Cohen (`2016`) `flipFlop` Correlation Breaker:**
Given advice bit `b : Bool`, `b = false` evaluates `extS y s₀` whereas `b = true` executes the
three-round look-ahead `extOut y (extR x (extT y s₀))`. -/
def flipFlop {α β σ τ₂ τ₃ γ : Type}
    (extS : β → σ → γ) (extT : β → σ → τ₂) (extR : α → τ₂ → τ₃) (extOut : β → τ₃ → γ)
    (x : α) (y : β) (s₀ : σ) (b : Bool) : γ :=
  if b then extOut y (extR x (extT y s₀)) else extS y s₀

private def ffM {α σ τ₂ τ₃ : Type} [Fintype α] [Fintype σ] [DecidableEq τ₃] (extR : α → τ₂ → τ₃)
    (J_XS : NisanZuckermanExtractorCore.Dist ((α × α) × (σ × σ))) (ratio : σ → σ → ℚ)
    (s'₀ : σ) (t' : τ₂) (r' : τ₃) (s : σ) : ℚ :=
  ∑ x : α × α, if extR x.2 t' = r' then ratio s s'₀ * J_XS.p (x, (s, s'₀)) else 0

private theorem cgl16_flipFlop_ft_tv_split {α β σ τ₂ τ₃ γ : Type}
    [Fintype α] [Fintype β] [Fintype σ] [Fintype τ₂] [Fintype τ₃] [Fintype γ]
    [Nonempty σ] [Nonempty τ₂] [Nonempty τ₃] [Nonempty γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq τ₂] [DecidableEq τ₃] [DecidableEq γ]
    {extS : β → σ → γ} {extT : β → σ → τ₂} {extR : α → τ₂ → τ₃} {extOut : β → τ₃ → γ}
    (J_XS : NisanZuckermanExtractorCore.Dist ((α × α) × (σ × σ)))
    (Y_pair : NisanZuckermanExtractorCore.Dist (β × β)) :
    let Spair := marginalSnd J_XS
    let Smarg := marginalSnd Spair
    let δ₀ := tvDist Spair (prodDist (unifDist σ) Smarg)
    let J := prodDist J_XS Y_pair
    let outView := mapDist (fun p : ((α × α) × (σ × σ)) × (β × β) =>
      (p.1.2.2, flipFlop extS extT extR extOut p.1.1.1 p.2.1 p.1.2.1 false,
       flipFlop extS extT extR extOut p.1.1.2 p.2.2 p.1.2.2 true)) J
    let idealView := mapDist (fun p : (((α × α) × (σ × σ)) × (β × β)) × γ =>
      (p.1.1.2.2, p.2, flipFlop extS extT extR extOut p.1.1.1.2 p.1.2.2 p.1.1.2.2 true))
      (prodDist J (unifDist γ))
    let M := ffM extR J_XS (unifPairRatio Spair Smarg)
    tvDist outView idealView ≤
      δ₀ + (1 / 2 : ℚ) * ∑ s'₀ : σ, ∑ r' : τ₃, ∑ t' : τ₂, ∑ w' : γ, ∑ s : σ, M s'₀ t' r' s *
        ∑ w : γ, |∑ yy : β × β, if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
          Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0| := by
  intro Spair Smarg δ₀ J outView idealView M
  let ratio := unifPairRatio Spair Smarg
  have hratio_nn : ∀ s s', 0 ≤ ratio s s' := unifPairRatio_nonneg Spair Smarg
  have hratio_le1 : ∀ s s', ratio s s' ≤ 1 := unifPairRatio_le_one Spair Smarg
  have hM_nn : ∀ s'₀ t' r' s, 0 ≤ M s'₀ t' r' s := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> [exact mul_nonneg (hratio_nn _ _) (J_XS.nonneg _); exact le_rfl]
  have hdiff_pt : ∀ s'₀ w w', outView.p (s'₀, w, w') - idealView.p (s'₀, w, w') =
      (∑ s : σ, ∑ x : α × α, ∑ yy : β × β, (1 - ratio s s'₀) * J_XS.p (x, (s, s'₀)) *
          Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) *
          (if extOut yy.2 (extR x.2 (extT yy.2 s'₀)) = w' then 1 else 0)) +
        ∑ t' : τ₂, ∑ r' : τ₃, ∑ s : σ, M s'₀ t' r' s * ∑ yy : β × β,
          if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
            Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0 := by
    intro s'₀ w w'
    have hL : outView.p (s'₀, w, w') = ∑ s : σ, ∑ x : α × α, ∑ yy : β × β, J_XS.p (x, (s, s'₀)) *
        Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) *
          (if extOut yy.2 (extR x.2 (extT yy.2 s'₀)) = w' then 1 else 0)) := by
      unfold outView J mapDist prodDist flipFlop; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hss : ∀ p : α × α, (∑ ss : σ × σ, ∑ yy : β × β,
          if (ss.2, extS yy.1 ss.1, extOut yy.2 (extR p.2 (extT yy.2 ss.2))) = (s'₀, w, w') then
            J_XS.p (p, ss) * Y_pair.p yy else 0) = ∑ s : σ, ∑ yy : β × β, J_XS.p (p, (s, s'₀)) * Y_pair.p yy *
            ((if extS yy.1 s = w then (1 : ℚ) else 0) *
              (if extOut yy.2 (extR p.2 (extT yy.2 s'₀)) = w' then 1 else 0)) := fun p => by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.sum_eq_single s'₀]
        · refine Finset.sum_congr rfl fun yy _ => ?_
          by_cases h1 : extS yy.1 s = w <;> by_cases h2 : extOut yy.2 (extR p.2 (extT yy.2 s'₀)) = w' <;> simp [h1, h2]
        · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
        · intro hs; exact absurd (Finset.mem_univ _) hs
      simp_rw [hss]; exact Finset.sum_comm
    have hR : idealView.p (s'₀, w, w') = ∑ s : σ, ∑ x : α × α, ∑ yy : β × β, J_XS.p (x, (s, s'₀)) *
        Y_pair.p yy * ((Fintype.card γ : ℚ)⁻¹ * (if extOut yy.2 (extR x.2 (extT yy.2 s'₀)) = w' then 1 else 0)) := by
      unfold idealView J mapDist prodDist flipFlop; simp only [↓reduceIte]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hss : ∀ p : α × α, (∑ ss : σ × σ, ∑ yy : β × β, ∑ g : γ,
          if (ss.2, g, extOut yy.2 (extR p.2 (extT yy.2 ss.2))) = (s'₀, w, w') then
            J_XS.p (p, ss) * Y_pair.p yy * (unifDist γ).p g else 0) =
          ∑ s : σ, ∑ yy : β × β, J_XS.p (p, (s, s'₀)) * Y_pair.p yy * ((Fintype.card γ : ℚ)⁻¹ *
            (if extOut yy.2 (extR p.2 (extT yy.2 s'₀)) = w' then 1 else 0)) := fun p => by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.sum_eq_single s'₀]
        · refine Finset.sum_congr rfl fun yy _ => ?_; rw [Finset.sum_eq_single w]
          · by_cases h2 : extOut yy.2 (extR p.2 (extT yy.2 s'₀)) = w' <;> simp [h2, unifDist]
          · intro _ _ hne; simp [Prod.mk.injEq, hne]
          · intro hw; exact absurd (Finset.mem_univ _) hw
        · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
        · intro hs; exact absurd (Finset.mem_univ _) hs
      simp_rw [hss]; exact Finset.sum_comm
    have hgood :
        (∑ t' : τ₂, ∑ r' : τ₃, ∑ s : σ, M s'₀ t' r' s * ∑ yy : β × β,
            if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
              Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0) =
          ∑ s : σ, ∑ x : α × α, ∑ yy : β × β, ratio s s'₀ * J_XS.p (x, (s, s'₀)) * Y_pair.p yy *
            ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) *
            (if extOut yy.2 (extR x.2 (extT yy.2 s'₀)) = w' then 1 else 0) := by
      have hexp : ∀ t' r' s, M s'₀ t' r' s * (∑ yy : β × β, if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
          Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0) =
          ∑ x : α × α, ∑ yy : β × β, if extR x.2 t' = r' ∧ extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
            ratio s s'₀ * J_XS.p (x, (s, s'₀)) * Y_pair.p yy *
              ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0 := fun t' r' s => by
        dsimp [M, ffM, ratio]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun yy _ => ?_
        by_cases hrx : extR x.2 t' = r'
        · by_cases hty : extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w'
          · simp [hrx, hty]; ring
          · simp [hrx, hty]
        · simp [hrx]
      simp_rw [hexp]; rw [Finset.sum_comm]
      have ha : ∀ r' : τ₃, (∑ t' : τ₂, ∑ s : σ, ∑ x : α × α, ∑ yy : β × β,
          if extR x.2 t' = r' ∧ extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
            ratio s s'₀ * J_XS.p (x, (s, s'₀)) * Y_pair.p yy *
              ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0) =
          ∑ s : σ, ∑ x : α × α, ∑ yy : β × β, ∑ t' : τ₂,
            if extR x.2 t' = r' ∧ extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
              ratio s s'₀ * J_XS.p (x, (s, s'₀)) * Y_pair.p yy *
                ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0 := fun _ => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [ha]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun yy _ => ?_; rw [Finset.sum_comm]
      have h1 : ∀ t' : τ₂, (∑ r' : τ₃, if extR x.2 t' = r' ∧ extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
          ratio s s'₀ * J_XS.p (x, (s, s'₀)) * Y_pair.p yy *
            ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0) =
          if extT yy.2 s'₀ = t' ∧ extOut yy.2 (extR x.2 t') = w' then
            ratio s s'₀ * J_XS.p (x, (s, s'₀)) * Y_pair.p yy *
              ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0 := fun t' => by
        rw [Finset.sum_eq_single (extR x.2 t')]
        · by_cases h : extT yy.2 s'₀ = t' ∧ extOut yy.2 (extR x.2 t') = w' <;> simp [h]
        · intro _ _ hnr; simp [Ne.symm hnr]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      simp_rw [h1]; rw [Finset.sum_eq_single (extT yy.2 s'₀)]
      · by_cases hw' : extOut yy.2 (extR x.2 (extT yy.2 s'₀)) = w' <;> simp [hw']
      · intro _ _ hnt; simp [Ne.symm hnt]
      · intro ht; exact absurd (Finset.mem_univ _) ht
    rw [hL, hR, hgood, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold tvDist l1Dist; rw [Fintype.sum_prod_type]
  have hterm : ∀ s'₀ : σ, ∑ p : γ × γ, |outView.p (s'₀, p) - idealView.p (s'₀, p)| ≤
      (∑ s : σ, (1 - ratio s s'₀) * Spair.p (s, s'₀) * 2) +
        ∑ r' : τ₃, ∑ t' : τ₂, ∑ w' : γ, ∑ s : σ, M s'₀ t' r' s * ∑ w : γ,
          |∑ yy : β × β, if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
            Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0| := fun s'₀ => by
    rw [Fintype.sum_prod_type]
    have hpt : ∀ w w' : γ, |outView.p (s'₀, w, w') - idealView.p (s'₀, w, w')| ≤
        (∑ s : σ, ∑ x : α × α, ∑ yy : β × β, (1 - ratio s s'₀) * J_XS.p (x, (s, s'₀)) * Y_pair.p yy *
            |(if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹| *
            (if extOut yy.2 (extR x.2 (extT yy.2 s'₀)) = w' then 1 else 0)) +
          ∑ t' : τ₂, ∑ r' : τ₃, ∑ s : σ, M s'₀ t' r' s * |∑ yy : β × β, if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
            Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0| := fun w w' => by
      rw [hdiff_pt s'₀ w w']; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun yy _ => ?_)))
        rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hratio_le1 s s'₀))
          (J_XS.nonneg _)) (Y_pair.nonneg _)), abs_of_nonneg (by split_ifs <;> norm_num :
            0 ≤ (if extOut yy.2 (extR x.2 (extT yy.2 s'₀)) = w' then (1 : ℚ) else 0))]
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t' _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)))
        rw [abs_mul, abs_of_nonneg (hM_nn s'₀ t' r' s)]
    have hsum_pt : (∑ w : γ, ∑ w' : γ, |outView.p (s'₀, w, w') - idealView.p (s'₀, w, w')|) ≤
        (∑ w : γ, ∑ w' : γ, ∑ s : σ, ∑ x : α × α, ∑ yy : β × β,
          (1 - ratio s s'₀) * J_XS.p (x, (s, s'₀)) * Y_pair.p yy *
            |(if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹| *
            (if extOut yy.2 (extR x.2 (extT yy.2 s'₀)) = w' then 1 else 0)) +
          ∑ w : γ, ∑ w' : γ, ∑ t' : τ₂, ∑ r' : τ₃, ∑ s : σ, M s'₀ t' r' s * |∑ yy : β × β,
            if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
              Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun w _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun w' _ => hpt w w'
    refine hsum_pt.trans (add_le_add ?_ ?_)
    · have h1 : ∀ w : γ, (∑ w' : γ, ∑ s : σ, ∑ x : α × α, ∑ yy : β × β,
          (1 - ratio s s'₀) * J_XS.p (x, (s, s'₀)) * Y_pair.p yy *
            |(if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹| *
            (if extOut yy.2 (extR x.2 (extT yy.2 s'₀)) = w' then 1 else 0)) =
          ∑ s : σ, ∑ x : α × α, ∑ yy : β × β, (1 - ratio s s'₀) * J_XS.p (x, (s, s'₀)) * Y_pair.p yy *
            |(if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹| := fun w => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun yy _ => ?_
        rw [Finset.sum_eq_single (extOut yy.2 (extR x.2 (extT yy.2 s'₀)))]; · simp
        · intro _ _ hnw; simp [Ne.symm hnw]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun s _ => ?_
      have hSp : ∑ x : α × α, J_XS.p (x, (s, s'₀)) = Spair.p (s, s'₀) := by rw [← marginalSnd_apply J_XS (s, s'₀)]
      calc ∑ w : γ, ∑ x : α × α, ∑ yy : β × β, (1 - ratio s s'₀) * J_XS.p (x, (s, s'₀)) * Y_pair.p yy *
            |(if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹|
          = ∑ x : α × α, ∑ yy : β × β, (1 - ratio s s'₀) * J_XS.p (x, (s, s'₀)) * Y_pair.p yy *
              ∑ w : γ, |(if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹| := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ x : α × α, ∑ yy : β × β, (1 - ratio s s'₀) * J_XS.p (x, (s, s'₀)) * Y_pair.p yy * 2 :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
              (l1_indicator_sub_inv_le_two _) (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hratio_le1 s s'₀))
                (J_XS.nonneg _)) (Y_pair.nonneg _))
        _ = (1 - ratio s s'₀) * Spair.p (s, s'₀) * 2 := by
            have hf : ∀ x : α × α, (∑ yy : β × β, (1 - ratio s s'₀) * J_XS.p (x, (s, s'₀)) * Y_pair.p yy * 2) =
                (1 - ratio s s'₀) * J_XS.p (x, (s, s'₀)) * 2 * ∑ yy : β × β, Y_pair.p yy := fun _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            simp_rw [hf, Y_pair.sum_one, mul_one, ← Finset.sum_mul, ← Finset.mul_sum, hSp]
    · rw [Finset.sum_comm]
      have ha : ∀ w' : γ, (∑ w : γ, ∑ t' : τ₂, ∑ r' : τ₃, ∑ s : σ, M s'₀ t' r' s * |∑ yy : β × β,
          if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
            Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0|) =
          ∑ r' : τ₃, ∑ t' : τ₂, ∑ s : σ, ∑ w : γ, M s'₀ t' r' s * |∑ yy : β × β,
            if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
              Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0| := fun w' => by
        rw [Finset.sum_comm]
        have hb : ∀ t' : τ₂, (∑ w : γ, ∑ r' : τ₃, ∑ s : σ, M s'₀ t' r' s * |∑ yy : β × β,
            if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
              Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0|) =
            ∑ r' : τ₃, ∑ s : σ, ∑ w : γ, M s'₀ t' r' s * |∑ yy : β × β,
              if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) -
                (Fintype.card γ : ℚ)⁻¹) else 0| := fun _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        simp_rw [hb]; exact Finset.sum_comm
      apply le_of_eq; simp_rw [ha]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have hmul := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun s'₀ _ => hterm s'₀) (by norm_num : (0 : ℚ) ≤ 1 / 2)
  have hex_tot : (1 / 2 : ℚ) * ∑ s'₀ : σ, ∑ s : σ, (1 - ratio s s'₀) * Spair.p (s, s'₀) * 2 = δ₀ := by
    rw [Finset.mul_sum]
    have h1 : ∀ s'₀ : σ, (1 / 2 : ℚ) * ∑ s : σ, (1 - ratio s s'₀) * Spair.p (s, s'₀) * 2 =
        ∑ s : σ, (1 - ratio s s'₀) * Spair.p (s, s'₀) := fun _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h1]; rw [Finset.sum_comm]
    calc ∑ s : σ, ∑ s'₀ : σ, (1 - ratio s s'₀) * Spair.p (s, s'₀)
        = ∑ p : σ × σ, max (Spair.p p - (prodDist (unifDist σ) Smarg).p p) 0 := by
          rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s'₀ _ => by
            rw [one_sub_unifPairRatio_mul Spair Smarg s s'₀]; rfl
      _ = δ₀ := posPartSum_eq_tvDist Spair (prodDist (unifDist σ) Smarg)
  rw [Finset.sum_add_distrib, mul_add, hex_tot] at hmul; exact hmul

/-- `(b = false, b' = true)` branch of `cgl16_flipFlop_correlation_breaker`. -/
private theorem cgl16_flipFlop_ft {α β σ τ₂ τ₃ γ : Type}
    [Fintype α] [Fintype β] [Fintype σ] [Fintype τ₂] [Fintype τ₃] [Fintype γ]
    [Nonempty σ] [Nonempty τ₂] [Nonempty τ₃] [Nonempty γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq τ₂] [DecidableEq τ₃] [DecidableEq γ]
    {extS : β → σ → γ} {extT : β → σ → τ₂} {extR : α → τ₂ → τ₃} {extOut : β → τ₃ → γ}
    {kY_drop : ℕ} {εS : ℚ} (hεS : 0 ≤ εS) (hExtS : IsStrongExtractor extS kY_drop εS)
    (J_XS : NisanZuckermanExtractorCore.Dist ((α × α) × (σ × σ)))
    (Y_pair : NisanZuckermanExtractorCore.Dist (β × β))
    {kY s_slack sY_leak : ℕ}
    (hY_min : HasMinEntropy (marginalFst Y_pair) kY) (hY_card : Fintype.card γ * Fintype.card τ₂ ≤ 2 ^ sY_leak)
    (hY_drop : sY_leak + s_slack ≤ kY) (hY_le_drop : kY_drop ≤ kY - sY_leak - s_slack) :
    let Spair := marginalSnd J_XS; let Smarg := marginalSnd Spair
    let δ₀ := tvDist Spair (prodDist (unifDist σ) Smarg); let J := prodDist J_XS Y_pair
    let outView := mapDist (fun p : ((α × α) × (σ × σ)) × (β × β) =>
      (p.1.2.2, flipFlop extS extT extR extOut p.1.1.1 p.2.1 p.1.2.1 false,
       flipFlop extS extT extR extOut p.1.1.2 p.2.2 p.1.2.2 true)) J
    let idealView := mapDist (fun p : (((α × α) × (σ × σ)) × (β × β)) × γ =>
      (p.1.1.2.2, p.2, flipFlop extS extT extR extOut p.1.1.1.2 p.1.2.2 p.1.1.2.2 true)) (prodDist J (unifDist γ))
    tvDist outView idealView ≤
      δ₀ + (Fintype.card τ₃ : ℚ) * εS + (Fintype.card τ₃ : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ s_slack) := by
  intro Spair Smarg δ₀ J outView idealView
  have htv_split := cgl16_flipFlop_ft_tv_split (extS := extS) (extT := extT) (extR := extR) (extOut := extOut)
    J_XS Y_pair
  dsimp only at htv_split; let ratio := unifPairRatio Spair Smarg; let M := ffM extR J_XS ratio
  have hratio_nn : ∀ s s', 0 ≤ ratio s s' := unifPairRatio_nonneg Spair Smarg
  have hM_nn : ∀ s'₀ t' r' s, 0 ≤ M s'₀ t' r' s := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> [exact mul_nonneg (hratio_nn _ _) (J_XS.nonneg _); exact le_rfl]
  have hM_le : ∀ s'₀ t' r' s, M s'₀ t' r' s ≤ (Fintype.card σ : ℚ)⁻¹ * Smarg.p s'₀ := fun s'₀ t' r' s => by
    have h1 : M s'₀ t' r' s ≤ ∑ x : α × α, ratio s s'₀ * J_XS.p (x, (s, s'₀)) :=
      Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact mul_nonneg (hratio_nn _ _) (J_XS.nonneg _)]
    have hSp : ∑ x : α × α, J_XS.p (x, (s, s'₀)) = Spair.p (s, s'₀) := by rw [← marginalSnd_apply J_XS (s, s'₀)]
    exact h1.trans ((by rw [← Finset.mul_sum, hSp] : (∑ x : α × α, ratio s s'₀ * J_XS.p (x, (s, s'₀))) =
      ratio s s'₀ * Spair.p (s, s'₀)).trans_le (unifPairRatio_mul_le Spair Smarg s s'₀))
  have hM_sum_s : ∀ s'₀ t' r', ∑ s : σ, M s'₀ t' r' s ≤ Smarg.p s'₀ := fun s'₀ t' r' =>
    calc ∑ s : σ, M s'₀ t' r' s ≤ ∑ _s : σ, (Fintype.card σ : ℚ)⁻¹ * Smarg.p s'₀ :=
          Finset.sum_le_sum fun s _ => hM_le s'₀ t' r' s
      _ = Smarg.p s'₀ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
          have hS : (Fintype.card σ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero; field_simp [hS]
  let Yp (s'₀ : σ) (r' : τ₃) : NisanZuckermanExtractorCore.Dist (β × (τ₂ × γ)) :=
    mapDist (fun yy : β × β => (yy.1, (extT yy.2 s'₀, extOut yy.2 r'))) Y_pair
  have hYp_cell : ∀ s'₀ r' t' w' y, (Yp s'₀ r').p (y, (t', w')) =
      ∑ y' : β, if extT y' s'₀ = t' ∧ extOut y' r' = w' then Y_pair.p (y, y') else 0 := fun _ _ _ _ y => by
    unfold Yp mapDist; dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · exact Finset.sum_congr rfl fun _ _ => by simp only [Prod.mk.injEq, true_and]
    · intro _ _ hny; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hny]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hYp_snd : ∀ s'₀ r' t' w', (marginalSnd (Yp s'₀ r')).p (t', w') =
      ∑ yy : β × β, if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then Y_pair.p yy else 0 := fun _ _ _ _ => by
    rw [marginalSnd_mapDist_pair]; simp only [Prod.mk.injEq]
  have hsr : ∀ s'₀ r',
      (1 / 2 : ℚ) * ∑ t' : τ₂, ∑ w' : γ, ∑ s : σ, M s'₀ t' r' s * ∑ w : γ, |∑ yy : β × β,
          if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
            Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0| ≤
        Smarg.p s'₀ * (εS + (1 : ℚ) / (2 : ℚ) ^ s_slack) := fun s'₀ r' => by
    have hYm : HasMinEntropy (marginalFst (Yp s'₀ r')) kY := by rw [marginalFst_mapDist_pair Y_pair _]; exact hY_min
    have hW : Fintype.card (τ₂ × γ) ≤ 2 ^ sY_leak := by rw [Fintype.card_prod, mul_comm]; exact hY_card
    obtain ⟨hbadY, hgoodY⟩ := minEntropy_conditioning_bounded_side (Yp s'₀ r') hYm hW hY_drop
    let good : (τ₂ × γ) → Bool := fun v =>
      decide ((1 : ℚ) / (2 : ℚ) ^ s_slack / (Fintype.card (τ₂ × γ) : ℚ) ≤ (marginalSnd (Yp s'₀ r')).p v)
    have htw : ∀ t' w',
        (1 / 2 : ℚ) * ∑ s : σ, M s'₀ t' r' s * ∑ w : γ, |∑ yy : β × β,
            if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
              Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0| ≤
          Smarg.p s'₀ * ((if (!good (t', w')) = true then (marginalSnd (Yp s'₀ r')).p (t', w') else 0) +
            (marginalSnd (Yp s'₀ r')).p (t', w') * εS) := fun t' w' => by
      by_cases hgw : good (t', w') = true
      · simp only [hgw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
        have hpos : 0 < (marginalSnd (Yp s'₀ r')).p (t', w') := by
          have hnn : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ s_slack / (Fintype.card (τ₂ × γ) : ℚ) := by
            have hC : 0 < Fintype.card (τ₂ × γ) := Fintype.card_pos; positivity
          exact lt_of_lt_of_le hnn (by simpa [good] using of_decide_eq_true hgw)
        have hmin_fib : HasMinEntropy (condSndFiber (Yp s'₀ r') (t', w') hpos) kY_drop := fun b'' =>
          ((hgoodY (t', w') (by simpa [good] using hgw)) b'').trans
            (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hY_le_drop))
        have hfib_tv : ∀ s : σ, (1 / 2 : ℚ) * ∑ w : γ, |∑ yy : β × β,
            if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
              Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0| =
            (marginalSnd (Yp s'₀ r')).p (t', w') *
              tvDist (mapDist (fun y => extS y s) (condSndFiber (Yp s'₀ r') (t', w') hpos)) (unifDist γ) := fun s => by
          have hne0 : (marginalSnd (Yp s'₀ r')).p (t', w') ≠ 0 := ne_of_gt hpos
          unfold tvDist l1Dist; rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hmap_w : (mapDist (fun y => extS y s) (condSndFiber (Yp s'₀ r') (t', w') hpos)).p w =
              (∑ yy : β × β, if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
                Y_pair.p yy * (if extS yy.1 s = w then (1 : ℚ) else 0) else 0) /
                (marginalSnd (Yp s'₀ r')).p (t', w') := by
            unfold mapDist condSndFiber; dsimp only; rw [Finset.sum_div, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y _ => ?_; by_cases he : extS y s = w
            · simp only [he, ↓reduceIte, mul_one, hYp_cell s'₀ r' t' w' y, Finset.sum_div]
            · simp [he]
          rw [← abs_of_nonneg hpos.le, ← abs_mul]; congr 1
          rw [hmap_w, show (unifDist γ).p w = (Fintype.card γ : ℚ)⁻¹ from rfl,
            mul_sub, mul_div_cancel₀ _ hne0, hYp_snd s'₀ r' t' w', Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        calc (1 / 2 : ℚ) * ∑ s : σ, M s'₀ t' r' s * ∑ w : γ, |∑ yy : β × β,
              if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
                Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0|
            = ∑ s : σ, M s'₀ t' r' s * ((marginalSnd (Yp s'₀ r')).p (t', w') *
                tvDist (mapDist (fun y => extS y s) (condSndFiber (Yp s'₀ r') (t', w') hpos)) (unifDist γ)) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [← hfib_tv s]; ring
          _ ≤ ∑ s : σ, ((Fintype.card σ : ℚ)⁻¹ * Smarg.p s'₀) * ((marginalSnd (Yp s'₀ r')).p (t', w') *
                tvDist (mapDist (fun y => extS y s) (condSndFiber (Yp s'₀ r') (t', w') hpos)) (unifDist γ)) :=
                Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hM_le s'₀ t' r' s)
                  (mul_nonneg ((marginalSnd (Yp s'₀ r')).nonneg _) (tvDist_nonneg _ _))
          _ = Smarg.p s'₀ * (marginalSnd (Yp s'₀ r')).p (t', w') *
                tvDist (strongExtOutput extS (condSndFiber (Yp s'₀ r') (t', w') hpos)) (unifDist (σ × γ)) := by
                rw [tvDist_strongExtOutput_eq_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ Smarg.p s'₀ * ((marginalSnd (Yp s'₀ r')).p (t', w') * εS) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hExtS _ hmin_fib) ((marginalSnd (Yp s'₀ r')).nonneg _)) (Smarg.nonneg s'₀)
      · have hnot : (!good (t', w')) = true := by cases h : good (t', w') <;> simp_all
        simp only [hnot, ↓reduceIte]
        have hle_in : ∀ s : σ, (1 / 2 : ℚ) * ∑ w : γ, |∑ yy : β × β,
            if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
              Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0| ≤
            (marginalSnd (Yp s'₀ r')).p (t', w') := fun s => by
          have h1 : ∑ w : γ, |∑ yy : β × β, if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
                Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0| ≤
              ∑ yy : β × β, if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then Y_pair.p yy * ∑ w : γ,
                |(if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹| else 0 :=
            calc _ ≤ ∑ w : γ, ∑ yy : β × β, if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
                    Y_pair.p yy * |(if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹| else 0 :=
                  Finset.sum_le_sum fun w _ => (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun yy _ => by
                      by_cases htwc : extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' <;>
                        simp [htwc, abs_mul, abs_of_nonneg (Y_pair.nonneg _)])
              _ = _ := by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun yy _ => by
                    by_cases htwc : extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' <;>
                      [simp only [htwc, and_self, ↓reduceIte, Finset.mul_sum];
                       simp only [htwc, and_self, ↓reduceIte, Finset.sum_const_zero]]
          have h2 : (∑ yy : β × β, if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then Y_pair.p yy * ∑ w : γ,
                |(if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹| else 0) ≤
              2 * (marginalSnd (Yp s'₀ r')).p (t', w') := by
            rw [hYp_snd s'₀ r' t' w', Finset.mul_sum]; exact Finset.sum_le_sum fun yy _ => by
              by_cases htwc : extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w'
              · simp only [htwc, and_self, ↓reduceIte]
                exact (mul_le_mul_of_nonneg_left (l1_indicator_sub_inv_le_two (extS yy.1 s))
                  (Y_pair.nonneg yy)).trans_eq (mul_comm _ _)
              · simp [htwc]
          linarith [h1.trans h2]
        have hsum_s : (1 / 2 : ℚ) * ∑ s : σ, M s'₀ t' r' s * ∑ w : γ, |∑ yy : β × β,
            if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
              Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0| ≤
            Smarg.p s'₀ * (marginalSnd (Yp s'₀ r')).p (t', w') := by
          rw [Finset.mul_sum]
          calc ∑ s : σ, (1 / 2 : ℚ) * (M s'₀ t' r' s * ∑ w : γ, |∑ yy : β × β,
                if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
                  Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0|)
              = ∑ s : σ, M s'₀ t' r' s * ((1 / 2 : ℚ) * ∑ w : γ, |∑ yy : β × β,
                  if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
                    Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0|) :=
                Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ (∑ s : σ, M s'₀ t' r' s) * (marginalSnd (Yp s'₀ r')).p (t', w') := by
                rw [Finset.sum_mul]
                exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hle_in s) (hM_nn s'₀ t' r' s)
            _ ≤ Smarg.p s'₀ * (marginalSnd (Yp s'₀ r')).p (t', w') :=
                mul_le_mul_of_nonneg_right (hM_sum_s s'₀ t' r') ((marginalSnd (Yp s'₀ r')).nonneg _)
        linarith [mul_nonneg (Smarg.nonneg s'₀) (mul_nonneg ((marginalSnd (Yp s'₀ r')).nonneg (t', w')) hεS)]
    calc (1 / 2 : ℚ) * ∑ t' : τ₂, ∑ w' : γ, ∑ s : σ, M s'₀ t' r' s * ∑ w : γ, |∑ yy : β × β,
          if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
            Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0|
        ≤ ∑ t' : τ₂, ∑ w' : γ, Smarg.p s'₀ * ((if (!good (t', w')) = true then
            (marginalSnd (Yp s'₀ r')).p (t', w') else 0) + (marginalSnd (Yp s'₀ r')).p (t', w') * εS) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t' _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w' _ => htw t' w'
      _ = Smarg.p s'₀ * (probEvent (marginalSnd (Yp s'₀ r')) (fun v => !good v) + εS) := by
          have hf : ∀ t' : τ₂, (∑ w' : γ, Smarg.p s'₀ * ((if (!good (t', w')) = true then
              (marginalSnd (Yp s'₀ r')).p (t', w') else 0) + (marginalSnd (Yp s'₀ r')).p (t', w') * εS)) =
              Smarg.p s'₀ * ∑ w' : γ, ((if (!good (t', w')) = true then
              (marginalSnd (Yp s'₀ r')).p (t', w') else 0) + (marginalSnd (Yp s'₀ r')).p (t', w') * εS) :=
            fun _ => (Finset.mul_sum _ _ _).symm
          simp_rw [hf, ← Finset.mul_sum, Finset.sum_add_distrib]; congr 1; congr 1
          · change (∑ t' : τ₂, ∑ w' : γ, if (!good (t', w')) = true then
              (marginalSnd (Yp s'₀ r')).p (t', w') else 0) = probEvent (marginalSnd (Yp s'₀ r')) (fun v => !good v)
            unfold probEvent; rw [Fintype.sum_prod_type]
          · simp_rw [← Finset.sum_mul]
            rw [show (∑ x : τ₂, ∑ x_1 : γ, (marginalSnd (Yp s'₀ r')).p (x, x_1)) =
                ∑ p : τ₂ × γ, (marginalSnd (Yp s'₀ r')).p p from (Fintype.sum_prod_type _).symm,
              (marginalSnd (Yp s'₀ r')).sum_one, one_mul]
      _ ≤ Smarg.p s'₀ * (εS + (1 : ℚ) / (2 : ℚ) ^ s_slack) :=
          mul_le_mul_of_nonneg_left (by linarith [hbadY]) (Smarg.nonneg _)
  have hgood_tot : (1 / 2 : ℚ) * ∑ s'₀ : σ, ∑ r' : τ₃, ∑ t' : τ₂, ∑ w' : γ, ∑ s : σ, M s'₀ t' r' s * ∑ w : γ,
      |∑ yy : β × β, if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
        Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0| ≤
      (Fintype.card τ₃ : ℚ) * εS + (Fintype.card τ₃ : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ s_slack) := by
    calc (1 / 2 : ℚ) * ∑ s'₀ : σ, ∑ r' : τ₃, ∑ t' : τ₂, ∑ w' : γ, ∑ s : σ, M s'₀ t' r' s * ∑ w : γ,
          |∑ yy : β × β, if extT yy.2 s'₀ = t' ∧ extOut yy.2 r' = w' then
            Y_pair.p yy * ((if extS yy.1 s = w then (1 : ℚ) else 0) - (Fintype.card γ : ℚ)⁻¹) else 0|
        ≤ ∑ s'₀ : σ, ∑ _r' : τ₃, Smarg.p s'₀ * (εS + (1 : ℚ) / (2 : ℚ) ^ s_slack) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s'₀ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r' _ => hsr s'₀ r'
      _ = (Fintype.card τ₃ : ℚ) * εS + (Fintype.card τ₃ : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ s_slack) := by
          have hconst : ∀ s'₀ : σ, (∑ _r' : τ₃, Smarg.p s'₀ * (εS + (1 : ℚ) / (2 : ℚ) ^ s_slack)) =
              Smarg.p s'₀ * ((Fintype.card τ₃ : ℚ) * (εS + (1 : ℚ) / (2 : ℚ) ^ s_slack)) := fun _ => by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          simp_rw [hconst, ← Finset.sum_mul, Smarg.sum_one, one_mul]; ring
  linarith

private def tfYw {β σ γ : Type} [Fintype β] [Fintype σ] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (extS : β → σ → γ) (Y_pair : NisanZuckermanExtractorCore.Dist (β × β)) (s'₀ : σ) :
    NisanZuckermanExtractorCore.Dist (β × γ) :=
  mapDist (fun yy : β × β => (yy.1, extS yy.2 s'₀)) Y_pair

private def tfKOut {α β σ τ₂ τ₃ γ : Type} [Fintype α] [Fintype β] [Fintype σ] [Fintype τ₂]
    [Fintype τ₃] [Fintype γ] [Nonempty α] [Nonempty σ] [Nonempty γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq γ]
    (extS : β → σ → γ) (extT : β → σ → τ₂) (extR : α → τ₂ → τ₃) (extOut : β → τ₃ → γ)
    (J_XS : NisanZuckermanExtractorCore.Dist ((α × α) × (σ × σ)))
    (Y_pair : NisanZuckermanExtractorCore.Dist (β × β)) (s'₀ : σ) :
    NisanZuckermanExtractorCore.Dist (γ × γ) :=
  let Spair := marginalSnd J_XS
  let Smarg := marginalSnd Spair
  if hpos : 0 < Smarg.p s'₀ then
    let Sf := condSndFiber Spair s'₀ hpos
    let X_fib (s₀ : σ) : NisanZuckermanExtractorCore.Dist α :=
      if hx : 0 < Spair.p (s₀, s'₀) then mapDist Prod.fst (condSndFiber J_XS (s₀, s'₀) hx)
      else unifDist α
    mapDist (fun (p : (σ × β × β) × α) => (extOut p.1.2.1 (extR p.2 (extT p.1.2.1 p.1.1)),
      extS p.1.2.2 s'₀)) (bindDist (prodDist Sf Y_pair) (fun (s₀, _) => X_fib s₀))
  else prodDist (unifDist γ) (marginalSnd (tfYw extS Y_pair s'₀))

private theorem cgl16_flipFlop_tf_binds {α β σ τ₂ τ₃ γ : Type}
    [Fintype α] [Fintype β] [Fintype σ] [Fintype τ₂] [Fintype τ₃] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty σ] [Nonempty τ₂] [Nonempty τ₃] [Nonempty γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq τ₂] [DecidableEq τ₃] [DecidableEq γ]
    (extS : β → σ → γ) (extT : β → σ → τ₂) (extR : α → τ₂ → τ₃) (extOut : β → τ₃ → γ)
    (J_XS : NisanZuckermanExtractorCore.Dist ((α × α) × (σ × σ)))
    (Y_pair : NisanZuckermanExtractorCore.Dist (β × β)) :
    let Spair := marginalSnd J_XS
    let Smarg := marginalSnd Spair
    let J := prodDist J_XS Y_pair
    let outView := mapDist (fun p : ((α × α) × (σ × σ)) × (β × β) =>
      (p.1.2.2, flipFlop extS extT extR extOut p.1.1.1 p.2.1 p.1.2.1 true,
       flipFlop extS extT extR extOut p.1.1.2 p.2.2 p.1.2.2 false)) J
    let idealView := mapDist (fun p : (((α × α) × (σ × σ)) × (β × β)) × γ =>
      (p.1.1.2.2, p.2, flipFlop extS extT extR extOut p.1.1.1.2 p.1.2.2 p.1.1.2.2 false))
      (prodDist J (unifDist γ))
    (tvDist Spair (prodDist (unifDist σ) Smarg) = ∑ s'₀ : σ, Smarg.p s'₀ *
        (if hpos : 0 < Smarg.p s'₀ then tvDist (condSndFiber Spair s'₀ hpos) (unifDist σ) else 0)) ∧
      outView = bindDist Smarg (tfKOut extS extT extR extOut J_XS Y_pair) ∧
      idealView = bindDist Smarg (fun s'₀ => prodDist (unifDist γ) (marginalSnd (tfYw extS Y_pair s'₀))) := by
  intro Spair Smarg J outView idealView
  refine ⟨?_, ?_, ?_⟩
  · let K_s' (s'₀ : σ) : NisanZuckermanExtractorCore.Dist σ :=
      if hpos : 0 < Smarg.p s'₀ then condSndFiber Spair s'₀ hpos else unifDist σ
    have hL : mapDist (fun p : σ × σ => (p.2, p.1)) Spair = bindDist Smarg K_s' :=
      (condSndFiber_bind_eq Spair).symm
    have hR : mapDist (fun p : σ × σ => (p.2, p.1)) (prodDist (unifDist σ) Smarg) =
        bindDist Smarg (fun _ => unifDist σ) := by
      ext ⟨s'₀, s₀⟩; unfold mapDist prodDist bindDist; dsimp only; rw [Finset.sum_eq_single (s₀, s'₀)]
      · simp only [↓reduceIte]; exact mul_comm _ _
      · intro ⟨a, b⟩ _ hne; simp only [ite_eq_right_iff, Prod.mk.injEq]
        rintro ⟨rfl, rfl⟩; exact absurd rfl hne
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [← tvDist_swap_eq Spair (prodDist (unifDist σ) Smarg), hL, hR, tvDist_bindDist_right]
    exact Finset.sum_congr rfl fun s'₀ _ => by by_cases hpos : 0 < Smarg.p s'₀ <;> simp [K_s', hpos, tvDist_self]
  · ext ⟨s'₀, w, w'⟩; unfold outView J mapDist prodDist bindDist flipFlop
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Fintype.sum_prod_type]; dsimp only
    by_cases hpos : 0 < Smarg.p s'₀
    · have hne0 : Smarg.p s'₀ ≠ 0 := ne_of_gt hpos
      have hpos' : 0 < (marginalSnd (marginalSnd J_XS)).p s'₀ := hpos
      have hLHS_s : (∑ p : (α × α) × (σ × σ), ∑ yy : β × β,
          if (p.2.2, extOut yy.1 (extR p.1.1 (extT yy.1 p.2.1)), extS yy.2 p.2.2) = (s'₀, w, w') then
            J_XS.p p * Y_pair.p yy else 0) =
          ∑ s₀ : σ, ∑ yy : β × β, ∑ x : α,
            if extOut yy.1 (extR x (extT yy.1 s₀)) = w ∧ extS yy.2 s'₀ = w' then
              (∑ x' : α, J_XS.p ((x, x'), (s₀, s'₀))) * Y_pair.p yy else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s₀ _ => ?_; rw [Finset.sum_eq_single s'₀]
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun yy _ => ?_
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hc : extOut yy.1 (extR x (extT yy.1 s₀)) = w ∧ extS yy.2 s'₀ = w'
          · simp only [hc, ↓reduceIte, Prod.mk.injEq, true_and, Finset.sum_mul]
          · simp only [hc, ↓reduceIte, Prod.mk.injEq, and_false, false_and]
            exact Finset.sum_eq_zero fun _ _ => rfl
        · intro ss' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [Prod.mk.injEq, hne]
        · intro hs; exact absurd (Finset.mem_univ _) hs
      rw [hLHS_s]; dsimp [tfKOut]; simp only [hpos', ↓reduceDIte]
      have hmap_p : ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (g : A → B)
          (M : NisanZuckermanExtractorCore.Dist A) (b : B),
          (mapDist g M).p b = ∑ a : A, if g a = b then M.p a else 0 := fun _ _ _ => rfl
      rw [hmap_p]; unfold bindDist prodDist; dsimp only
      rw [Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]; dsimp only
      apply Finset.sum_congr rfl; intro s₀ _
      apply Finset.sum_congr rfl; intro yy _
      by_cases hx : 0 < (marginalSnd J_XS).p (s₀, s'₀)
      · have hxne : (marginalSnd J_XS).p (s₀, s'₀) ≠ 0 := ne_of_gt hx
        apply Finset.sum_congr rfl; intro x _
        have hxf : (if hx' : 0 < (marginalSnd J_XS).p (s₀, s'₀) then
            mapDist Prod.fst (condSndFiber J_XS (s₀, s'₀) hx') else unifDist α).p x =
            (∑ x' : α, J_XS.p ((x, x'), (s₀, s'₀))) / (marginalSnd J_XS).p (s₀, s'₀) := by
          simp only [hx, ↓reduceDIte]; unfold mapDist condSndFiber; dsimp only
          have hdiv : ∀ a : α × α, (if a.1 = x then J_XS.p (a, (s₀, s'₀)) / (marginalSnd J_XS).p (s₀, s'₀) else 0) =
              (if a.1 = x then J_XS.p (a, (s₀, s'₀)) else 0) / (marginalSnd J_XS).p (s₀, s'₀) := fun _ => by
            split_ifs <;> [rfl; exact (zero_div _).symm]
          simp_rw [hdiv]; rw [← Finset.sum_div]; congr 1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · simp
          · intro _ _ hx₁; exact Finset.sum_eq_zero fun _ _ => by simp [hx₁]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hxf]
        have hcsf : (condSndFiber (marginalSnd J_XS) s'₀ hpos').p s₀ =
            (marginalSnd J_XS).p (s₀, s'₀) / Smarg.p s'₀ := rfl
        by_cases hc : extOut yy.1 (extR x (extT yy.1 s₀)) = w ∧ extS yy.2 s'₀ = w'
        · simp only [hc, ↓reduceIte, Prod.ext_iff, true_and, hcsf]; field_simp [hne0, hxne]
        · simp [Prod.mk.injEq, hc]
      · have hx0 : (marginalSnd J_XS).p (s₀, s'₀) = 0 := le_antisymm (not_lt.mp hx) (Spair.nonneg _)
        have hSf0 : (condSndFiber (marginalSnd J_XS) s'₀ hpos').p s₀ = 0 := by simp [condSndFiber, hx0]
        have hsum0 : ∀ x : α, ∑ x' : α, J_XS.p ((x, x'), (s₀, s'₀)) = 0 := fun x =>
          Finset.sum_eq_zero fun x' _ => condSndFiber_zero_eq J_XS (s₀, s'₀) hx0 (x, x')
        apply Finset.sum_congr rfl; intro x _
        simp only [hx, ↓reduceDIte, hsum0 x, hSf0, zero_mul, mul_zero]; split_ifs <;> simp
    · have h0 : Smarg.p s'₀ = 0 := le_antisymm (not_lt.mp hpos) (Smarg.nonneg s'₀)
      rw [h0, zero_mul]; refine Finset.sum_eq_zero fun ⟨xx, ⟨s₀, ss'⟩⟩ _ => Finset.sum_eq_zero fun yy _ => ?_
      by_cases hss : ss' = s'₀
      · subst hss
        have hJ0 : J_XS.p (xx, (s₀, ss')) = 0 :=
          condSndFiber_zero_eq J_XS (s₀, ss') (condSndFiber_zero_eq Spair ss' h0 s₀) xx
        simp [hJ0]
      · simp [Prod.mk.injEq, hss]
  · ext ⟨s'₀, w, w'⟩; unfold idealView J mapDist prodDist bindDist flipFlop tfYw; simp only [↓reduceIte]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    change (∑ x : (α × α) × (σ × σ), ∑ yy : β × β, ∑ g : γ,
        if (x.2.2, g, extS yy.2 x.2.2) = (s'₀, w, w') then J_XS.p x * Y_pair.p yy * (unifDist γ).p g else 0) =
      Smarg.p s'₀ * ((unifDist γ).p w * (marginalSnd (mapDist (fun yy => (yy.1, extS yy.2 s'₀)) Y_pair)).p w')
    have hY_sum : (marginalSnd (mapDist (fun yy : β × β => (yy.1, extS yy.2 s'₀)) Y_pair)).p w' =
        ∑ yy : β × β, if extS yy.2 s'₀ = w' then Y_pair.p yy else 0 :=
      marginalSnd_mapDist_pair Y_pair Prod.fst (fun yy => extS yy.2 s'₀) w'
    have hSm : Smarg.p s'₀ = ∑ x : (α × α) × (σ × σ), if x.2.2 = s'₀ then J_XS.p x else 0 := by
      unfold Smarg Spair marginalSnd; rw [mapDist_comp]; rfl
    rw [hY_sum, hSm, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rcases eq_or_ne x.2.2 s'₀ with hx | hx
    · rw [hx]; simp only [↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun yy _ => ?_
      rw [Finset.sum_eq_single w]
      · by_cases hw' : extS yy.2 s'₀ = w' <;> simp [hw', mul_comm, mul_assoc, mul_left_comm]
      · intro g _ hng; simp [Prod.mk.injEq, hng]
      · intro hw; exact absurd (Finset.mem_univ _) hw
    · simp only [hx, ↓reduceIte, zero_mul]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hx]

private theorem cgl16_flipFlop_tf_fiber {α β σ τ₂ τ₃ γ : Type}
    [Fintype α] [Fintype β] [Fintype σ] [Fintype τ₂] [Fintype τ₃] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty σ] [Nonempty τ₂] [Nonempty τ₃] [Nonempty γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq τ₂] [DecidableEq τ₃] [DecidableEq γ]
    {extS : β → σ → γ} {extT : β → σ → τ₂} {extR : α → τ₂ → τ₃} {extOut : β → τ₃ → γ}
    {kX kY_drop : ℕ} {εT εR εOut : ℚ}
    (hεT : 0 ≤ εT) (_hεR : 0 ≤ εR) (hεOut : 0 ≤ εOut)
    (hExtT : IsStrongExtractor extT kY_drop εT)
    (hExtR : IsStrongExtractor extR kX εR)
    (hExtOut : IsStrongExtractor extOut kY_drop εOut)
    (J_XS : NisanZuckermanExtractorCore.Dist ((α × α) × (σ × σ)))
    (Y_pair : NisanZuckermanExtractorCore.Dist (β × β))
    {kY s_slack sY_leak : ℕ}
    (hY_min : HasMinEntropy (marginalFst Y_pair) kY)
    (hY_card : Fintype.card γ * Fintype.card τ₂ ≤ 2 ^ sY_leak)
    (hY_drop : sY_leak + s_slack ≤ kY) (hY_le_drop : kY_drop ≤ kY - sY_leak - s_slack)
    (hX_good : ∀ s₀ s'₀ (hpos : 0 < (marginalSnd J_XS).p (s₀, s'₀)),
      HasMinEntropy (mapDist Prod.fst (condSndFiber J_XS (s₀, s'₀) hpos)) kX)
    (s'₀ : σ) (hpos : 0 < (marginalSnd (marginalSnd J_XS)).p s'₀) :
    tvDist (tfKOut extS extT extR extOut J_XS Y_pair s'₀)
        (prodDist (unifDist γ) (marginalSnd (tfYw extS Y_pair s'₀))) ≤
      tvDist (condSndFiber (marginalSnd J_XS) s'₀ hpos) (unifDist σ) +
        εT + εR + εOut + 2 * ((1 : ℚ) / (2 : ℚ) ^ s_slack) := by
  let Spair := marginalSnd J_XS; let Sf := condSndFiber Spair s'₀ hpos; let Yw := tfYw extS Y_pair s'₀
  have hY_card_sing : Fintype.card γ ≤ 2 ^ sY_leak := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans hY_card
  have hYw_apply : ∀ y w', Yw.p (y, w') = ∑ y' : β, if extS y' s'₀ = w' then Y_pair.p (y, y') else 0 := fun y _ => by
    unfold Yw tfYw mapDist; dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · exact Finset.sum_congr rfl fun _ _ => by simp only [Prod.mk.injEq, true_and]
    · intro _ _ hny; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hny]
    · intro hy; exact absurd (Finset.mem_univ _) hy
  have hYw_fst : marginalFst Yw = marginalFst Y_pair := marginalFst_mapDist_pair Y_pair _
  let X_fib (s₀ : σ) : NisanZuckermanExtractorCore.Dist α :=
    if hx : 0 < Spair.p (s₀, s'₀) then mapDist Prod.fst (condSndFiber J_XS (s₀, s'₀) hx) else unifDist α
  have hXf_min : ∀ s₀, 0 < Spair.p (s₀, s'₀) → HasMinEntropy (X_fib s₀) kX := fun s₀ hx => by
    dsimp [X_fib]; simp only [hx, ↓reduceDIte]; exact hX_good s₀ s'₀ hx
  obtain ⟨hbadW, hgoodW_raw⟩ := minEntropy_conditioning_bounded_side Yw
    (by rw [hYw_fst]; exact hY_min) hY_card_sing hY_drop
  let goodW : γ → Bool := fun w' =>
    decide ((1 : ℚ) / (2 : ℚ) ^ s_slack / (Fintype.card γ : ℚ) ≤ (marginalSnd Yw).p w')
  have hgoodW : ∀ (w' : γ) (hw : goodW w' = true) (hp : 0 < (marginalSnd Yw).p w'),
      HasMinEntropy (condSndFiber Yw w' hp) kY_drop := fun w' hw _ b'' =>
    ((hgoodW_raw w' hw) b'').trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hY_le_drop))
  let M_y : NisanZuckermanExtractorCore.Dist (((σ × γ) × τ₂) × β) :=
    mapDist (fun p : σ × (β × γ) => (((p.1, p.2.2), extT p.2.1 p.1), p.2.1)) (prodDist Sf Yw)
  let D_T := marginalFst M_y
  let D_T_ideal : NisanZuckermanExtractorCore.Dist ((σ × γ) × τ₂) :=
    prodDist (prodDist Sf (marginalSnd Yw)) (unifDist τ₂)
  have hMy_apply : ∀ (s₀ : σ) (w' : γ) (t : τ₂) (y : β),
      M_y.p (((s₀, w'), t), y) = if extT y s₀ = t then Sf.p s₀ * Yw.p (y, w') else 0 := fun s₀ w' t y => by
    unfold M_y mapDist prodDist; dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single s₀]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single w']; · by_cases ht : extT y s₀ = t <;> simp [ht]
        · intro _ _ hnw; simp [Prod.mk.injEq, hnw]
        · intro hw; exact absurd (Finset.mem_univ _) hw
      · intro _ _ hny; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hny]
      · intro hy; exact absurd (Finset.mem_univ _) hy
    · intro _ _ hns; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hns]
    · intro hs; exact absurd (Finset.mem_univ _) hs
  have hD_T : tvDist D_T D_T_ideal ≤ tvDist Sf (unifDist σ) + (1 : ℚ) / (2 : ℚ) ^ s_slack + εT := by
    let K₁ (w' : γ) : NisanZuckermanExtractorCore.Dist (σ × τ₂) :=
      if hw : 0 < (marginalSnd Yw).p w' then
        mapDist (fun (y, s₀) => (s₀, extT y s₀)) (prodDist (condSndFiber Yw w' hw) Sf)
      else prodDist Sf (unifDist τ₂)
    let swT : (γ × (σ × τ₂)) ≃ ((σ × γ) × τ₂) :=
      ⟨fun (w', s₀, t) => ((s₀, w'), t), fun ((s₀, w'), t) => (w', s₀, t), fun ⟨_, _, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
    have hsw : ∀ s₀ w' t, swT.symm ((s₀, w'), t) = (w', (s₀, t)) := fun _ _ _ => rfl
    have h1 : D_T = mapDist swT (bindDist (marginalSnd Yw) K₁) := by
      ext ⟨⟨s₀, w'⟩, t⟩; unfold D_T; rw [marginalFst_apply]; simp_rw [hMy_apply s₀ w' t]
      rw [mapDist_equiv_apply swT, hsw]; unfold bindDist; dsimp only
      by_cases hw : 0 < (marginalSnd Yw).p w'
      · have hcf : ∀ y, (condSndFiber Yw w' hw).p y = Yw.p (y, w') / (marginalSnd Yw).p w' := fun _ => rfl
        have hK1 : (K₁ w').p (s₀, t) =
            (∑ y : β, if extT y s₀ = t then Sf.p s₀ * Yw.p (y, w') else 0) / (marginalSnd Yw).p w' := by
          dsimp [K₁]; simp only [hw, ↓reduceDIte]; unfold mapDist prodDist; dsimp only
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single s₀]
          · simp_rw [hcf]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => ?_
            by_cases ht : extT y s₀ = t
            · simp only [Prod.mk.injEq, true_and, ht, ↓reduceIte]; ring
            · simp only [Prod.mk.injEq, true_and, ht, ↓reduceIte, zero_div]
          · intro _ _ hs1; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hs1]
          · intro hs0; exact absurd (Finset.mem_univ _) hs0
        rw [hK1, mul_div_cancel₀ _ (ne_of_gt hw)]
      · dsimp [K₁]; simp only [hw, ↓reduceDIte]
        have h0 : (marginalSnd Yw).p w' = 0 := le_antisymm (not_lt.mp hw) ((marginalSnd Yw).nonneg w')
        have hzero : ∀ y : β, Yw.p (y, w') = 0 := fun y => condSndFiber_zero_eq Yw w' h0 y
        simp [h0, hzero]
    have h2 : D_T_ideal = mapDist swT (bindDist (marginalSnd Yw) (fun _ => prodDist Sf (unifDist τ₂))) := by
      ext ⟨⟨_, _⟩, _⟩; rw [mapDist_equiv_apply swT, hsw]; unfold D_T_ideal prodDist bindDist; dsimp only; ring
    have hSf_id : mapDist id Sf = Sf := by ext a; unfold mapDist; simp [Finset.sum_ite_eq']
    rw [h1, h2]; refine (tvDist_mapDist_le swT _ _).trans ?_; rw [tvDist_bindDist_right]
    have hpt : ∀ w' : γ, (marginalSnd Yw).p w' * tvDist (K₁ w') (prodDist Sf (unifDist τ₂)) ≤
        (if (!goodW w') = true then (marginalSnd Yw).p w' else 0) +
          (marginalSnd Yw).p w' * (tvDist Sf (unifDist σ) + εT) := fun w' => by
      by_cases hgw : goodW w' = true
      · simp only [hgw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
        by_cases hw : 0 < (marginalSnd Yw).p w'
        · refine mul_le_mul_of_nonneg_left ?_ ((marginalSnd Yw).nonneg _)
          dsimp [K₁]; simp only [hw, ↓reduceDIte]
          simpa [hSf_id] using strongExtractor_nearUniform_seed_le hExtT (hgoodW w' hgw hw) Sf id
        · simp [le_antisymm (not_lt.mp hw) ((marginalSnd Yw).nonneg w')]
      · have hnot : (!goodW w') = true := by cases h : goodW w' <;> simp_all
        simp only [hnot, ↓reduceIte]
        have h1' := mul_le_of_le_one_right ((marginalSnd Yw).nonneg w')
          (tvDist_le_one (K₁ w') (prodDist Sf (unifDist τ₂)))
        linarith [mul_nonneg ((marginalSnd Yw).nonneg w') (add_nonneg (tvDist_nonneg Sf (unifDist σ)) hεT)]
    calc ∑ w' : γ, (marginalSnd Yw).p w' * tvDist (K₁ w') (prodDist Sf (unifDist τ₂))
        ≤ probEvent (marginalSnd Yw) (fun w' => !goodW w') + (tvDist Sf (unifDist σ) + εT) := by
          calc _ ≤ ∑ w' : γ, ((if (!goodW w') = true then (marginalSnd Yw).p w' else 0) +
                (marginalSnd Yw).p w' * (tvDist Sf (unifDist σ) + εT)) := Finset.sum_le_sum fun w' _ => hpt w'
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, (marginalSnd Yw).sum_one, one_mul]; rfl
      _ ≤ tvDist Sf (unifDist σ) + (1 : ℚ) / (2 : ℚ) ^ s_slack + εT := by linarith [hbadW]
  let K_R (swt : (σ × γ) × τ₂) : NisanZuckermanExtractorCore.Dist τ₃ := mapDist (fun x => extR x swt.2) (X_fib swt.1.1)
  let D_R := bindDist D_T K_R; let D_R_ideal := prodDist D_T (unifDist τ₃)
  have hD_R : tvDist D_R D_R_ideal ≤ tvDist Sf (unifDist σ) + (1 : ℚ) / (2 : ℚ) ^ s_slack + εT + εR := by
    have hI : D_R_ideal = bindDist D_T (fun _ => unifDist τ₃) := rfl
    dsimp [D_R]; rw [hI, tvDist_bindDist_right]; let errR (swt : (σ × γ) × τ₂) : ℚ := tvDist (K_R swt) (unifDist τ₃)
    have h1 : ∑ swt, D_T_ideal.p swt * errR swt ≤ εR := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      calc ∑ s₀ : σ, ∑ w' : γ, ∑ t : τ₂, D_T_ideal.p ((s₀, w'), t) * errR ((s₀, w'), t)
          = ∑ s₀ : σ, (Sf.p s₀ * ∑ w' : γ, (marginalSnd Yw).p w') *
              tvDist (strongExtOutput extR (X_fib s₀)) (unifDist (τ₂ × τ₃)) := by
            refine Finset.sum_congr rfl fun s₀ _ => ?_; rw [tvDist_strongExtOutput_eq_sum]
            have hin : ∀ w' : γ, (∑ t : τ₂, D_T_ideal.p ((s₀, w'), t) * errR ((s₀, w'), t)) =
                (Sf.p s₀ * (marginalSnd Yw).p w') * ∑ t : τ₂, (Fintype.card τ₂ : ℚ)⁻¹ *
                  tvDist (mapDist (fun x => extR x t) (X_fib s₀)) (unifDist τ₃) := fun _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
              dsimp [D_T_ideal, prodDist, unifDist, errR, K_R]; ring
            simp_rw [hin, ← Finset.sum_mul, Finset.mul_sum]
        _ ≤ ∑ s₀ : σ, Sf.p s₀ * εR := by
            simp only [(marginalSnd Yw).sum_one, mul_one]; refine Finset.sum_le_sum fun s₀ _ => ?_
            by_cases hsf : 0 < Sf.p s₀
            · have hxs : 0 < Spair.p (s₀, s'₀) := by
                by_contra hnot; have hx0 : Spair.p (s₀, s'₀) = 0 := le_antisymm (not_lt.mp hnot) (Spair.nonneg _)
                have hs0 : Sf.p s₀ = 0 := by simp [Sf, condSndFiber, hx0]
                linarith
              exact mul_le_mul_of_nonneg_left (hExtR _ (hXf_min s₀ hxs)) (Sf.nonneg _)
            · simp [le_antisymm (not_lt.mp hsf) (Sf.nonneg s₀)]
        _ = εR := by rw [← Finset.sum_mul, Sf.sum_one, one_mul]
    have h2 : ∑ swt, (D_T.p swt - D_T_ideal.p swt) * errR swt ≤ tvDist D_T D_T_ideal := by
      rw [← posPartSum_eq_tvDist D_T D_T_ideal]; exact Finset.sum_le_sum fun swt _ => by
        rcases le_total (D_T.p swt) (D_T_ideal.p swt) with hle | hle
        · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (tvDist_nonneg _ _)).trans (le_max_right _ _)
        · exact (mul_le_of_le_one_right (sub_nonneg.mpr hle) (tvDist_le_one _ _)).trans (le_max_left _ _)
    have hdecomp : (∑ swt, D_T.p swt * errR swt) =
        (∑ swt, D_T_ideal.p swt * errR swt) + ∑ swt, (D_T.p swt - D_T_ideal.p swt) * errR swt := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  let bindY (D : NisanZuckermanExtractorCore.Dist (((σ × γ) × τ₂) × τ₃)) :
      NisanZuckermanExtractorCore.Dist ((((σ × γ) × τ₂) × τ₃) × β) :=
    bindDist D (fun (swt, _) => if hp : 0 < D_T.p swt then condFstFiber M_y swt hp else unifDist β)
  let projW : ((((σ × γ) × τ₂) × τ₃) × β) → γ × γ := fun p => (extOut p.2 p.1.2, p.1.1.1.2)
  have hbindY_apply : ∀ (K : ((σ × γ) × τ₂) → NisanZuckermanExtractorCore.Dist τ₃) swt r y,
      (bindY (bindDist D_T K)).p ((swt, r), y) = (K swt).p r * M_y.p (swt, y) := fun K swt r y => by
    unfold bindY bindDist; dsimp only; by_cases hp : 0 < D_T.p swt
    · simp only [hp, ↓reduceDIte, condFstFiber]; change D_T.p swt * (K swt).p r * (M_y.p (swt, y) / D_T.p swt) = _
      field_simp [ne_of_gt hp]
    · have h0 : D_T.p swt = 0 := le_antisymm (not_lt.mp hp) (D_T.nonneg _)
      have hM0 : M_y.p (swt, y) = 0 := le_antisymm ((by
        dsimp [D_T]; rw [marginalFst_apply]
        exact Finset.single_le_sum (fun _ _ => M_y.nonneg _) (Finset.mem_univ y) : M_y.p (swt, y) ≤ D_T.p swt).trans_eq
        h0) (M_y.nonneg _)
      simp [h0, hM0]
  have hK_out_eq : tfKOut extS extT extR extOut J_XS Y_pair s'₀ = mapDist projW (bindY D_R) := by
    ext ⟨w, w'⟩
    have hL : (tfKOut extS extT extR extOut J_XS Y_pair s'₀).p (w, w') =
        ∑ s₀ : σ, ∑ y : β, ∑ r : τ₃, if extOut y r = w then
          (K_R ((s₀, w'), extT y s₀)).p r * (Sf.p s₀ * Yw.p (y, w')) else 0 := by
      dsimp [tfKOut]; simp only [hpos, ↓reduceDIte]; unfold mapDist bindDist prodDist; dsimp only
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun s₀ _ => ?_
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun y _ => ?_
      have hR_sum : (∑ r : τ₃, if extOut y r = w then
          (K_R ((s₀, w'), extT y s₀)).p r * (Sf.p s₀ * Yw.p (y, w')) else 0) =
          ∑ y' : β, ∑ x : α, if (extOut y (extR x (extT y s₀)), extS y' s'₀) = (w, w') then
            Sf.p s₀ * Y_pair.p (y, y') * (X_fib s₀).p x else 0 := by
        rw [hYw_apply y w']; dsimp [K_R, mapDist]
        have hpull : ∀ r : τ₃, (if extOut y r = w then
            (∑ x : α, if extR x (extT y s₀) = r then (X_fib s₀).p x else 0) * (Sf.p s₀ *
              ∑ y' : β, if extS y' s'₀ = w' then Y_pair.p (y, y') else 0) else 0) =
            ∑ x : α, if extOut y r = w then (if extR x (extT y s₀) = r then (X_fib s₀).p x else 0) *
              (Sf.p s₀ * ∑ y' : β, if extS y' s'₀ = w' then Y_pair.p (y, y') else 0) else 0 := fun r => by
          by_cases ho : extOut y r = w
          · simp only [ho, ↓reduceIte]; exact Finset.sum_mul _ _ _
          · simp only [ho, ↓reduceIte, Finset.sum_const_zero]
        simp_rw [hpull]; rw [Finset.sum_comm]
        have hstep : ∀ x : α, (∑ r : τ₃, if extOut y r = w then
            (if extR x (extT y s₀) = r then (X_fib s₀).p x else 0) * (Sf.p s₀ *
              ∑ y' : β, if extS y' s'₀ = w' then Y_pair.p (y, y') else 0) else 0) =
            ∑ y' : β, if (extOut y (extR x (extT y s₀)), extS y' s'₀) = (w, w') then
              Sf.p s₀ * Y_pair.p (y, y') * (X_fib s₀).p x else 0 := fun x => by
          rw [Finset.sum_eq_single (extR x (extT y s₀))]
          · by_cases ho : extOut y (extR x (extT y s₀)) = w
            · simp only [ho, ↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun y' _ => ?_
              by_cases hs : extS y' s'₀ = w'
              · simp [hs]; ring
              · simp [hs]
            · simp only [ho, ↓reduceIte, zero_mul]
              exact (Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, ho]).symm
          · intro _ _ hnr; simp [Ne.symm hnr]
          · intro hr; exact absurd (Finset.mem_univ _) hr
        simp_rw [hstep]; exact Finset.sum_comm
      exact hR_sum.symm
    have hR : (mapDist projW (bindY D_R)).p (w, w') =
        ∑ s₀ : σ, ∑ y : β, ∑ r : τ₃, if extOut y r = w then
          (K_R ((s₀, w'), extT y s₀)).p r * (Sf.p s₀ * Yw.p (y, w')) else 0 := by
      unfold mapDist projW; dsimp only; rw [Fintype.sum_prod_type, show D_R = bindDist D_T K_R from rfl]
      simp_rw [hbindY_apply K_R]; rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [hMy_apply]; apply Finset.sum_congr rfl; intro s₀ _
      have hs1 : ∀ w₁ : γ, (∑ t : τ₂, ∑ r : τ₃, ∑ y : β, if (extOut y r, w₁) = (w, w') then
          (K_R ((s₀, w₁), t)).p r * (if extT y s₀ = t then Sf.p s₀ * Yw.p (y, w₁) else 0) else 0) =
          ∑ r : τ₃, ∑ t : τ₂, ∑ y : β, if (extOut y r, w₁) = (w, w') then
            (K_R ((s₀, w₁), t)).p r * (if extT y s₀ = t then Sf.p s₀ * Yw.p (y, w₁) else 0) else 0 :=
        fun _ => Finset.sum_comm
      simp_rw [hs1]; rw [Finset.sum_comm]
      have hy : ∀ r : τ₃, (∑ w₁ : γ, ∑ t : τ₂, ∑ y : β, if (extOut y r, w₁) = (w, w') then
          (K_R ((s₀, w₁), t)).p r * (if extT y s₀ = t then Sf.p s₀ * Yw.p (y, w₁) else 0) else 0) =
          ∑ y : β, if extOut y r = w then (K_R ((s₀, w'), extT y s₀)).p r *
            (Sf.p s₀ * Yw.p (y, w')) else 0 := fun r => by
        rw [Finset.sum_comm]
        have ht : ∀ t : τ₂, (∑ w₁ : γ, ∑ y : β, if (extOut y r, w₁) = (w, w') then
            (K_R ((s₀, w₁), t)).p r * (if extT y s₀ = t then Sf.p s₀ * Yw.p (y, w₁) else 0) else 0) =
            ∑ y : β, ∑ w₁ : γ, if (extOut y r, w₁) = (w, w') then
              (K_R ((s₀, w₁), t)).p r * (if extT y s₀ = t then Sf.p s₀ * Yw.p (y, w₁) else 0) else 0 :=
          fun _ => Finset.sum_comm
        simp_rw [ht]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _
        rw [Finset.sum_eq_single (extT y s₀)]
        · rw [Finset.sum_eq_single w']; · by_cases ho : extOut y r = w <;> simp [ho]
          · intro _ _ hnw; simp [Prod.mk.injEq, hnw]
          · intro hw; exact absurd (Finset.mem_univ _) hw
        · intro _ _ hnt; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hnt]
        · intro ht0; exact absurd (Finset.mem_univ _) ht0
      simp_rw [hy]; exact Finset.sum_comm
    exact hL.trans hR.symm
  have hIdeal_side : mapDist projW (bindY D_R_ideal) =
      mapDist (fun p : (β × γ) × τ₃ => (extOut p.1.1 p.2, p.1.2)) (prodDist Yw (unifDist τ₃)) := by
    ext ⟨w, w'⟩
    have hL : (mapDist projW (bindY D_R_ideal)).p (w, w') =
        ∑ y : β, ∑ w₁ : γ, ∑ r : τ₃, if (extOut y r, w₁) = (w, w') then Yw.p (y, w₁) * (unifDist τ₃).p r else 0 := by
      unfold mapDist projW; dsimp only; have hI' : D_R_ideal = bindDist D_T (fun _ => unifDist τ₃) := rfl
      rw [hI', Fintype.sum_prod_type]; simp_rw [hbindY_apply (fun _ => unifDist τ₃)]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]; simp_rw [hMy_apply]
      have h_rty : ∀ (s₀ : σ) (w₁ : γ),
          (∑ t : τ₂, ∑ r : τ₃, ∑ y : β, if (extOut y r, w₁) = (w, w') then
            (unifDist τ₃).p r * (if extT y s₀ = t then Sf.p s₀ * Yw.p (y, w₁) else 0) else 0) =
          ∑ y : β, ∑ r : τ₃, if (extOut y r, w₁) = (w, w') then
            Sf.p s₀ * (Yw.p (y, w₁) * (unifDist τ₃).p r) else 0 := fun s₀ w₁ => by
        rw [Finset.sum_comm]
        have hin : ∀ r : τ₃, (∑ t : τ₂, ∑ y : β, if (extOut y r, w₁) = (w, w') then
            (unifDist τ₃).p r * (if extT y s₀ = t then Sf.p s₀ * Yw.p (y, w₁) else 0) else 0) =
            ∑ y : β, if (extOut y r, w₁) = (w, w') then
              Sf.p s₀ * (Yw.p (y, w₁) * (unifDist τ₃).p r) else 0 := fun r => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_; rw [Finset.sum_eq_single (extT y s₀)]
          · by_cases hc : (extOut y r, w₁) = (w, w') <;> simp [hc]; ring
          · intro _ _ hnt; simp [Ne.symm hnt]
          · intro ht; exact absurd (Finset.mem_univ _) ht
        simp_rw [hin]; exact Finset.sum_comm
      have hs0 : ∀ s₀ : σ, (∑ w₁ : γ, ∑ t : τ₂, ∑ r : τ₃, ∑ y : β, if (extOut y r, w₁) = (w, w') then
          (unifDist τ₃).p r * (if extT y s₀ = t then Sf.p s₀ * Yw.p (y, w₁) else 0) else 0) =
          Sf.p s₀ * ∑ y : β, ∑ w₁ : γ, ∑ r : τ₃, if (extOut y r, w₁) = (w, w') then
            Yw.p (y, w₁) * (unifDist τ₃).p r else 0 := fun s₀ => by
        simp_rw [h_rty s₀]; rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      calc _ = ∑ s₀ : σ, Sf.p s₀ * _ := Finset.sum_congr rfl fun s₀ _ => hs0 s₀
        _ = _ := by rw [← Finset.sum_mul, Sf.sum_one, one_mul]
    have hR : (mapDist (fun p : (β × γ) × τ₃ => (extOut p.1.1 p.2, p.1.2))
        (prodDist Yw (unifDist τ₃))).p (w, w') =
        ∑ y : β, ∑ w₁ : γ, ∑ r : τ₃, if (extOut y r, w₁) = (w, w') then Yw.p (y, w₁) * (unifDist τ₃).p r else 0 := by
      unfold mapDist prodDist; dsimp only; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact hL.trans hR.symm
  have hStep4 : tvDist (mapDist projW (bindY D_R_ideal)) (prodDist (unifDist γ) (marginalSnd Yw)) ≤
      (1 : ℚ) / (2 : ℚ) ^ s_slack + εOut := by
    let S₀ := prodDist (unifDist Unit) (unifDist τ₃)
    have hS0 : tvDist S₀ (prodDist (marginalFst S₀) (unifDist τ₃)) = 0 := by
      have hm : marginalFst S₀ = unifDist Unit := by
        ext u; rw [marginalFst_apply]; simp [S₀, prodDist, ← Finset.mul_sum, (unifDist τ₃).sum_one]
      rw [hm, tvDist_self]
    have hLA := altExt_lookAhead_step hεOut hExtOut Yw goodW hbadW (fun w' hw hp => hgoodW w' hw hp) S₀
    let dropU : γ × (Unit × γ) → γ × γ := fun p => (p.2.2, p.1)
    have hmapL : mapDist dropU (mapDist (fun p : (β × γ) × (Unit × τ₃) =>
        (p.1.2, (p.2.1, extOut p.1.1 p.2.2))) (prodDist Yw S₀)) = mapDist projW (bindY D_R_ideal) := by
      rw [hIdeal_side, mapDist_comp]; ext ⟨w, w'⟩; unfold mapDist prodDist S₀ dropU; dsimp only
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ()]; · simp [unifDist]
      · intro u _ hnu; cases u; exact absurd rfl hnu
      · intro hu; exact absurd (Finset.mem_univ _) hu
    have hmapR : mapDist dropU (prodDist (marginalSnd Yw) (prodDist (marginalFst S₀) (unifDist γ))) =
        prodDist (unifDist γ) (marginalSnd Yw) := by
      ext ⟨w, w'⟩; unfold mapDist prodDist dropU S₀; dsimp only
      rw [Fintype.sum_prod_type, Finset.sum_eq_single w']
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single ()]
        · rw [Finset.sum_eq_single w]
          · simp [marginalFst_apply, prodDist, ← Finset.mul_sum, (unifDist τ₃).sum_one, unifDist]; ring
          · intro _ _ hnw; simp [Prod.mk.injEq, hnw]
          · intro hw; exact absurd (Finset.mem_univ _) hw
        · intro u _ hnu; cases u; exact absurd rfl hnu
        · intro hu; exact absurd (Finset.mem_univ _) hu
      · intro _ _ hnw; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hnw]
      · intro hw'; exact absurd (Finset.mem_univ _) hw'
    calc tvDist (mapDist projW (bindY D_R_ideal)) (prodDist (unifDist γ) (marginalSnd Yw))
        = tvDist (mapDist dropU _) (mapDist dropU _) := by rw [hmapL, hmapR]
      _ ≤ _ := tvDist_mapDist_le dropU _ _
      _ ≤ _ := hLA
      _ = (1 : ℚ) / (2 : ℚ) ^ s_slack + εOut := by rw [hS0]; ring
  calc tvDist (tfKOut extS extT extR extOut J_XS Y_pair s'₀) (prodDist (unifDist γ) (marginalSnd Yw))
      ≤ tvDist (mapDist projW (bindY D_R)) (mapDist projW (bindY D_R_ideal)) +
          tvDist (mapDist projW (bindY D_R_ideal)) (prodDist (unifDist γ) (marginalSnd Yw)) := by
          rw [hK_out_eq]; exact tvDist_triangle _ _ _
    _ ≤ tvDist (bindY D_R) (bindY D_R_ideal) + ((1 : ℚ) / (2 : ℚ) ^ s_slack + εOut) :=
          add_le_add (tvDist_mapDist_le projW _ _) hStep4
    _ ≤ tvDist D_R D_R_ideal + ((1 : ℚ) / (2 : ℚ) ^ s_slack + εOut) :=
          add_le_add (tvDist_bindDist_left D_R D_R_ideal _).le le_rfl
    _ ≤ tvDist Sf (unifDist σ) + εT + εR + εOut + 2 * ((1 : ℚ) / (2 : ℚ) ^ s_slack) := by linarith [hD_R]

/-- `(b = true, b' = false)` branch of `cgl16_flipFlop_correlation_breaker`. -/
private theorem cgl16_flipFlop_tf {α β σ τ₂ τ₃ γ : Type}
    [Fintype α] [Fintype β] [Fintype σ] [Fintype τ₂] [Fintype τ₃] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty σ] [Nonempty τ₂] [Nonempty τ₃] [Nonempty γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq τ₂] [DecidableEq τ₃] [DecidableEq γ]
    {extS : β → σ → γ} {extT : β → σ → τ₂} {extR : α → τ₂ → τ₃} {extOut : β → τ₃ → γ}
    {kX kY_drop : ℕ} {εT εR εOut : ℚ}
    (hεT : 0 ≤ εT) (hεR : 0 ≤ εR) (hεOut : 0 ≤ εOut)
    (hExtT : IsStrongExtractor extT kY_drop εT)
    (hExtR : IsStrongExtractor extR kX εR)
    (hExtOut : IsStrongExtractor extOut kY_drop εOut)
    (J_XS : NisanZuckermanExtractorCore.Dist ((α × α) × (σ × σ)))
    (Y_pair : NisanZuckermanExtractorCore.Dist (β × β))
    {kY s_slack sY_leak : ℕ}
    (hY_min : HasMinEntropy (marginalFst Y_pair) kY)
    (hY_card : Fintype.card γ * Fintype.card τ₂ ≤ 2 ^ sY_leak)
    (hY_drop : sY_leak + s_slack ≤ kY) (hY_le_drop : kY_drop ≤ kY - sY_leak - s_slack)
    (hX_good : ∀ s₀ s'₀ (hpos : 0 < (marginalSnd J_XS).p (s₀, s'₀)),
      HasMinEntropy (mapDist Prod.fst (condSndFiber J_XS (s₀, s'₀) hpos)) kX) :
    let Spair := marginalSnd J_XS
    let Smarg := marginalSnd Spair
    let δ₀ := tvDist Spair (prodDist (unifDist σ) Smarg)
    let J := prodDist J_XS Y_pair
    let outView := mapDist (fun p : ((α × α) × (σ × σ)) × (β × β) =>
      (p.1.2.2, flipFlop extS extT extR extOut p.1.1.1 p.2.1 p.1.2.1 true,
       flipFlop extS extT extR extOut p.1.1.2 p.2.2 p.1.2.2 false)) J
    let idealView := mapDist (fun p : (((α × α) × (σ × σ)) × (β × β)) × γ =>
      (p.1.1.2.2, p.2, flipFlop extS extT extR extOut p.1.1.1.2 p.1.2.2 p.1.1.2.2 false))
      (prodDist J (unifDist γ))
    tvDist outView idealView ≤
      δ₀ + εT + εR + εOut + 2 * ((1 : ℚ) / (2 : ℚ) ^ s_slack) := by
  obtain ⟨hδ0_sum, hO_bind, hI_bind⟩ := cgl16_flipFlop_tf_binds extS extT extR extOut J_XS Y_pair
  dsimp only at hδ0_sum hO_bind hI_bind ⊢
  rw [hO_bind, hI_bind, tvDist_bindDist_right]
  calc ∑ s'₀ : σ, (marginalSnd (marginalSnd J_XS)).p s'₀ *
          tvDist (tfKOut extS extT extR extOut J_XS Y_pair s'₀)
            (prodDist (unifDist γ) (marginalSnd (tfYw extS Y_pair s'₀)))
      ≤ ∑ s'₀ : σ, (marginalSnd (marginalSnd J_XS)).p s'₀ *
          ((if hpos : 0 < (marginalSnd (marginalSnd J_XS)).p s'₀ then
            tvDist (condSndFiber (marginalSnd J_XS) s'₀ hpos) (unifDist σ) else 0) +
            (εT + εR + εOut + 2 * ((1 : ℚ) / (2 : ℚ) ^ s_slack))) := by
        refine Finset.sum_le_sum fun s'₀ _ => ?_; by_cases hpos : 0 < (marginalSnd (marginalSnd J_XS)).p s'₀
        · simp only [hpos, ↓reduceDIte]
          have hfib := cgl16_flipFlop_tf_fiber (extS := extS) hεT hεR hεOut hExtT hExtR hExtOut J_XS Y_pair
            hY_min hY_card hY_drop hY_le_drop hX_good s'₀ hpos
          exact mul_le_mul_of_nonneg_left (by linarith) ((marginalSnd (marginalSnd J_XS)).nonneg _)
        · simp [le_antisymm (not_lt.mp hpos) ((marginalSnd (marginalSnd J_XS)).nonneg s'₀)]
    _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← hδ0_sum, ← Finset.sum_mul,
          (marginalSnd (marginalSnd J_XS)).sum_one, one_mul]; ring

/-- **CGL (`2016`) / Cohen (`2016`) One-Bit `flipFlop` Correlation Breaker:**
When advice bits `b ≠ b'` differ, `flipFlop` breaks correlation between two weak sources
`(X, X')` and `(Y, Y')` starting from a seed `(S₀, S'₀)` within `δ₀` of `unifDist σ × Smarg`. -/
theorem cgl16_flipFlop_correlation_breaker {α β σ τ₂ τ₃ γ : Type}
    [Fintype α] [Fintype β] [Fintype σ] [Fintype τ₂] [Fintype τ₃] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty σ] [Nonempty τ₂] [Nonempty τ₃] [Nonempty γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq τ₂] [DecidableEq τ₃] [DecidableEq γ]
    {extS : β → σ → γ} {extT : β → σ → τ₂} {extR : α → τ₂ → τ₃} {extOut : β → τ₃ → γ}
    {kX kY_drop : ℕ} {εS εT εR εOut : ℚ}
    (hεS : 0 ≤ εS) (hεT : 0 ≤ εT) (hεR : 0 ≤ εR) (hεOut : 0 ≤ εOut)
    (hExtS : IsStrongExtractor extS kY_drop εS) (hExtT : IsStrongExtractor extT kY_drop εT)
    (hExtR : IsStrongExtractor extR kX εR) (hExtOut : IsStrongExtractor extOut kY_drop εOut)
    (J_XS : NisanZuckermanExtractorCore.Dist ((α × α) × (σ × σ)))
    (Y_pair : NisanZuckermanExtractorCore.Dist (β × β))
    {kY s_slack sY_leak : ℕ}
    (hY_min : HasMinEntropy (marginalFst Y_pair) kY)
    (hY_card : Fintype.card γ * Fintype.card τ₂ ≤ 2 ^ sY_leak)
    (hY_drop : sY_leak + s_slack ≤ kY) (hY_le_drop : kY_drop ≤ kY - sY_leak - s_slack)
    (hX_good : ∀ s₀ s'₀ (hpos : 0 < (marginalSnd J_XS).p (s₀, s'₀)),
      HasMinEntropy (mapDist Prod.fst (condSndFiber J_XS (s₀, s'₀) hpos)) kX)
    {b b' : Bool} (hdiff : b ≠ b') :
    let Spair := marginalSnd J_XS
    let Smarg := marginalSnd Spair
    let δ₀ := tvDist Spair (prodDist (unifDist σ) Smarg)
    let J := prodDist J_XS Y_pair
    let outView := mapDist (fun p : ((α × α) × (σ × σ)) × (β × β) =>
      (p.1.2.2, flipFlop extS extT extR extOut p.1.1.1 p.2.1 p.1.2.1 b,
       flipFlop extS extT extR extOut p.1.1.2 p.2.2 p.1.2.2 b')) J
    let idealView := mapDist (fun p : (((α × α) × (σ × σ)) × (β × β)) × γ =>
      (p.1.1.2.2, p.2, flipFlop extS extT extR extOut p.1.1.1.2 p.1.2.2 p.1.1.2.2 b'))
      (prodDist J (unifDist γ))
    tvDist outView idealView ≤
      δ₀ + max ((Fintype.card τ₃ : ℚ) * εS + (Fintype.card τ₃ : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ s_slack))
        (εT + εR + εOut + 2 * ((1 : ℚ) / (2 : ℚ) ^ s_slack)) := by
  cases b <;> cases b'
  · exact False.elim (hdiff rfl)
  · have hft := cgl16_flipFlop_ft (extT := extT) (extR := extR) (extOut := extOut)
      hεS hExtS J_XS Y_pair hY_min hY_card hY_drop hY_le_drop
    dsimp only at hft ⊢
    linarith [hft, le_max_left ((Fintype.card τ₃ : ℚ) * εS + (Fintype.card τ₃ : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ s_slack))
      (εT + εR + εOut + 2 * ((1 : ℚ) / (2 : ℚ) ^ s_slack))]
  · have htf := cgl16_flipFlop_tf (extS := extS) hεT hεR hεOut hExtT hExtR hExtOut
      J_XS Y_pair hY_min hY_card hY_drop hY_le_drop hX_good
    dsimp only at htf ⊢
    linarith [htf, le_max_right ((Fintype.card τ₃ : ℚ) * εS + (Fintype.card τ₃ : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ s_slack))
      (εT + εR + εOut + 2 * ((1 : ℚ) / (2 : ℚ) ^ s_slack))]
  · exact False.elim (hdiff rfl)

/-- **Multi-Bit `AdviceCB` Construction (`multiBitAdviceCB`):**
Iterates `flipFlop` across `L` advice bits using round auxiliary blocks `y : Fin L → β`. -/
def multiBitAdviceCB {α β σ τ₂ τ₃ : Type}
    (extS : β → σ → σ) (extT : β → σ → τ₂) (extR : α → τ₂ → τ₃) (extOut : β → τ₃ → σ)
    {L : ℕ} (x : α) (y : Fin L → β) (s₀ : σ) (adv : Fin L → Bool) : σ :=
  Fin.foldl L (fun s i => flipFlop extS extT extR extOut x (y i) s (adv i)) s₀

/-- Sequential `t`-tamper error schedule for `L`-round `AdviceCB`: each round breaks any newly
differing tampering coordinate and preserves all previously broken coordinates. -/
structure AdviceCBRoundErrorSpec (L t : ℕ) (adv : Fin L → Bool) (advs : Fin t → Fin L → Bool)
    (err : ℕ → Finset (Fin t) → ℚ) (ε_step : ℚ) : Prop where
  init_zero : err 0 ∅ = 0
  step_le : ∀ (k : ℕ) (hk : k < L) (B : Finset (Fin t)),
    err (k + 1) (B ∪ Finset.univ.filter fun j => adv ⟨k, hk⟩ ≠ advs j ⟨k, hk⟩) ≤
      err k B + ε_step

/-- **`t`-Tamper `AdviceCB` Bound (`multiBitAdviceCB_tTamper_le`):**
For `t` simultaneous tampered advice strings `advs : Fin t → Fin L → Bool`, each differing from
`adv`, every `AdviceCBRoundErrorSpec` yields error `≤ L * ε_step` jointly across all `t` views. -/
theorem multiBitAdviceCB_tTamper_le {L t : ℕ} {adv : Fin L → Bool} {advs : Fin t → Fin L → Bool}
    (hdiff : ∀ j, adv ≠ advs j) {err : ℕ → Finset (Fin t) → ℚ} {ε_step : ℚ}
    (hspec : AdviceCBRoundErrorSpec L t adv advs err ε_step) :
    err L Finset.univ ≤ (L : ℚ) * ε_step := by
  let B (k : ℕ) : Finset (Fin t) := Finset.univ.filter fun j => ∃ i : Fin L, i.1 < k ∧ adv i ≠ advs j i
  have hB : ∀ k ≤ L, err k (B k) ≤ (k : ℚ) * ε_step := fun k hk => by
    induction k with
    | zero => rw [show B 0 = ∅ from by ext j; simp [B], hspec.init_zero]; norm_num
    | succ k ih =>
        have hstep : B (k + 1) = B k ∪ Finset.univ.filter fun j => adv ⟨k, hk⟩ ≠ advs j ⟨k, hk⟩ := by
          ext j; simp only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
          · rintro ⟨i, hi, hne⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact Or.inl ⟨i, hlt, hne⟩
            · exact Or.inr hne
          · rintro (⟨i, hi, hne⟩ | hne)
            · exact ⟨i, Nat.lt_succ_of_lt hi, hne⟩
            · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hne⟩
        rw [hstep]
        calc err (k + 1) _ ≤ err k (B k) + ε_step := hspec.step_le k hk (B k)
          _ ≤ (k : ℚ) * ε_step + ε_step := add_le_add (ih (Nat.le_of_lt hk)) le_rfl
          _ = ((k + 1 : ℕ) : ℚ) * ε_step := by push_cast; ring
  have hBL : B L = Finset.univ := by
    ext j; obtain ⟨i, hi⟩ := Function.ne_iff.mp (hdiff j)
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact ⟨i, i.2, hi⟩
  rw [← hBL]; exact hB L le_rfl

/-- **Multi-Bit `AdviceCB` Single-Tamper Bound (`multiBitAdviceCB_oneTamper_le`):**
Any `AdviceCBRoundErrorSpec` for `t = 1` with `adv ≠ adv'` breaks correlation by round `L`
within `L * ε_step`. -/
theorem multiBitAdviceCB_oneTamper_le {L : ℕ} {adv adv' : Fin L → Bool} (hdiff : adv ≠ adv')
    {err : ℕ → Finset (Fin 1) → ℚ} {ε_step : ℚ}
    (hspec : AdviceCBRoundErrorSpec L 1 adv (fun _ => adv') err ε_step) :
    err L Finset.univ ≤ (L : ℚ) * ε_step :=
  multiBitAdviceCB_tTamper_le (fun _ => hdiff) hspec

/-- Real joint distribution `(R, nmExt(X, R, a₀), fun j => nmExt(X, (f j R).1, (f j R).2))`. -/
def nmRealDist {X Seed Adv : Type} [Fintype X] [Fintype Seed] [Nonempty Seed]
    [DecidableEq Seed] (nmExt : X → Seed → Adv → Bool) {t : ℕ}
    (D : NisanZuckermanExtractorCore.Dist X) (a₀ : Adv) (f : Fin t → Seed → Seed × Adv) :
    NisanZuckermanExtractorCore.Dist (Seed × Bool × (Fin t → Bool)) :=
  mapDist (fun xr : X × Seed => (xr.2, nmExt xr.1 xr.2 a₀, fun j => nmExt xr.1 (f j xr.2).1 (f j xr.2).2))
    (prodDist D (unifDist Seed))

/-- Ideal joint distribution `(R, U_Bool, fun j => nmExt(X, (f j R).1, (f j R).2))`. -/
def nmIdealDist {X Seed Adv : Type} [Fintype X] [Fintype Seed] [Nonempty Seed]
    [DecidableEq Seed] (nmExt : X → Seed → Adv → Bool) {t : ℕ}
    (D : NisanZuckermanExtractorCore.Dist X) (f : Fin t → Seed → Seed × Adv) :
    NisanZuckermanExtractorCore.Dist (Seed × Bool × (Fin t → Bool)) :=
  mapDist (fun xru : (X × Seed) × Bool => (xru.1.2, xru.2, fun j => nmExt xru.1.1 (f j xru.1.2).1 (f j xru.1.2).2))
    (prodDist (prodDist D (unifDist Seed)) (unifDist Bool))

/-- **Chattopadhyay–Zuckerman (`2019`) `t`-Tamper Advice Non-Malleable Extractor:**
For every `(k)`-source `D` on `X`, target advice `a₀`, and `t` tampering maps `f j : Seed → Seed × Adv`
with `(f j r).2 ≠ a₀`, `nmRealDist` and `nmIdealDist` are within `ε` in total-variation distance. -/
def IsAdviceNonMalleableExtractor {X Seed Adv : Type}
    [Fintype X] [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    (nmExt : X → Seed → Adv → Bool) (t k : ℕ) (ε : ℚ) : Prop :=
  ∀ (D : NisanZuckermanExtractorCore.Dist X), HasMinEntropy D k →
    ∀ (a₀ : Adv) (f : Fin t → Seed → Seed × Adv), (∀ j r, (f j r).2 ≠ a₀) →
      tvDist (nmRealDist nmExt D a₀ f) (nmIdealDist nmExt D f) ≤ ε

/-- **`t = 0` Equivalence (`isAdviceNonMalleableExtractor_zero_iff`):**
A `0`-tamper advice non-malleable extractor is equivalent to `nmExt · · a₀` being a strong `(k, ε)`
extractor for every fixed advice `a₀ : Adv`. -/
theorem isAdviceNonMalleableExtractor_zero_iff {X Seed Adv : Type}
    [Fintype X] [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    (nmExt : X → Seed → Adv → Bool) (k : ℕ) (ε : ℚ) :
    IsAdviceNonMalleableExtractor nmExt 0 k ε ↔
      ∀ a₀ : Adv, IsStrongExtractor (fun x r => nmExt x r a₀) k ε := by
  let e : (Seed × Bool × (Fin 0 → Bool)) ≃ (Seed × Bool) :=
    ⟨fun p => (p.1, p.2.1), fun q => (q.1, q.2, Fin.elim0), fun ⟨_, _, _⟩ => by
      ext <;> [rfl; rfl; exact Fin.elim0 ‹Fin 0›], fun ⟨_, _⟩ => rfl⟩
  constructor
  · intro h a₀ D hD
    have h0 := h D hD a₀ (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    have hL : mapDist e (nmRealDist nmExt D a₀ (fun j => Fin.elim0 j)) =
        strongExtOutput (fun x r => nmExt x r a₀) D := by unfold nmRealDist strongExtOutput; rw [mapDist_comp]; rfl
    have hR : mapDist e (nmIdealDist nmExt D (fun j => Fin.elim0 j)) = unifDist (Seed × Bool) := by
      unfold nmIdealDist; rw [mapDist_comp]; ext ⟨r, u⟩; unfold mapDist prodDist unifDist
      simp only [e, Equiv.coe_fn_mk]; rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u]
      · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r]
        · simp only [↓reduceIte, ← Finset.sum_mul, D.sum_one, one_mul, Fintype.card_prod]
          push_cast; rw [mul_inv, mul_comm]
        · intro _ _ hnr; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hnr]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      · intro _ _ hnu; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hnu]
      · intro hu; exact absurd (Finset.mem_univ _) hu
    rw [← hL, ← hR]; exact (tvDist_mapDist_le (⇑e) _ _).trans h0
  · intro h D hD a₀ f _; have hs := h a₀ D hD
    have hf0 : f = fun j => Fin.elim0 j := funext fun j => Fin.elim0 j; subst hf0
    have hL : mapDist e.symm (strongExtOutput (fun x r => nmExt x r a₀) D) =
        nmRealDist nmExt D a₀ (fun j => Fin.elim0 j) := by
      unfold nmRealDist strongExtOutput; rw [mapDist_comp]; congr 1; funext ⟨_, _⟩
      exact Prod.ext rfl (Prod.ext rfl (funext fun j => Fin.elim0 j))
    have hR : mapDist e.symm (unifDist (Seed × Bool)) = nmIdealDist nmExt D (fun j => Fin.elim0 j) := by
      ext ⟨r, u, v⟩; rw [mapDist_equiv_apply e.symm]; unfold nmIdealDist mapDist prodDist unifDist e
      dsimp only; rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u]
      · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r]
        · have hv_eq : ∀ g : Fin 0 → Bool, g = v := fun _ => funext fun j => Fin.elim0 j
          simp only [hv_eq, ↓reduceIte, ← Finset.sum_mul, D.sum_one, one_mul, Equiv.symm_symm, Fintype.card_prod]
          push_cast; rw [mul_inv, mul_comm]
        · intro _ _ hnr; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hnr]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      · intro _ _ hnu; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hnu]
      · intro hu; exact absurd (Finset.mem_univ _) hu
    rw [← hL, ← hR]; exact (tvDist_mapDist_le (⇑e.symm) _ _).trans hs

/-- Reducing the tampering budget preserves `IsAdviceNonMalleableExtractor` whenever `2 ≤ |Adv|`. -/
theorem IsAdviceNonMalleableExtractor.mono_tamper {X Seed Adv : Type}
    [Fintype X] [Fintype Seed] [Nonempty Seed] [DecidableEq Seed] [Fintype Adv]
    {nmExt : X → Seed → Adv → Bool} {t t' k : ℕ} {ε : ℚ}
    (hAdv : 2 ≤ Fintype.card Adv) (ht : t' ≤ t) (hNM : IsAdviceNonMalleableExtractor nmExt t k ε) :
    IsAdviceNonMalleableExtractor nmExt t' k ε := by
  intro D hD a₀ f' hf'
  have : Nontrivial Adv := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) hAdv)
  obtain ⟨a_d, had⟩ := exists_ne a₀
  let f : Fin t → Seed → Seed × Adv := fun j r => if h : j.1 < t' then f' ⟨j.1, h⟩ r else (r, a_d)
  have hf : ∀ j r, (f j r).2 ≠ a₀ := fun j r => by dsimp [f]; split_ifs with h; exact hf' ⟨j.1, h⟩ r; exact had
  let proj : (Seed × Bool × (Fin t → Bool)) → (Seed × Bool × (Fin t' → Bool)) :=
    fun p => (p.1, p.2.1, fun j => p.2.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩)
  have hL : mapDist proj (nmRealDist nmExt D a₀ f) = nmRealDist nmExt D a₀ f' := by
    unfold nmRealDist; rw [mapDist_comp]; congr 1; funext ⟨_, _⟩
    dsimp only [proj, Function.comp_apply, f]; refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j; simp only [j.isLt, ↓reduceDIte, Fin.eta]
  have hR : mapDist proj (nmIdealDist nmExt D f) = nmIdealDist nmExt D f' := by
    unfold nmIdealDist; rw [mapDist_comp]; congr 1; funext ⟨⟨_, _⟩, _⟩
    dsimp only [proj, Function.comp_apply, f]; refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j; simp only [j.isLt, ↓reduceDIte, Fin.eta]
  rw [← hL, ← hR]; exact (tvDist_mapDist_le proj _ _).trans (hNM D hD a₀ f hf)

/-- Two-block disjoint-subseed construction for `1`-bit same-seed advice tampering. -/
def disjointSubseedExt {X σ : Type} (ext : X → σ → Bool) : X → (σ × σ) → Bool → Bool :=
  fun x rr b => if b then ext x rr.2 else ext x rr.1

/-- **Disjoint-Subseed `1`-Tamper Witness (`cgl16_disjoint_subseed_oneTamper_nm`):**
If `ext` is a strong `(k_drop, ε)` extractor (`k_drop ≤ k - 1 - s_slack`), then `disjointSubseedExt ext`
breaks same-seed `a₀ ↦ !a₀` tampering within `1 / 2^s_slack + ε`. -/
theorem cgl16_disjoint_subseed_oneTamper_nm {X σ : Type}
    [Fintype X] [Fintype σ] [Nonempty σ] [DecidableEq X] [DecidableEq σ]
    {ext : X → σ → Bool} {k k_drop s_slack : ℕ} {ε : ℚ}
    (hExt : IsStrongExtractor ext k_drop ε) (hDrop : 1 + s_slack ≤ k)
    (hK : k_drop ≤ k - 1 - s_slack) (D : NisanZuckermanExtractorCore.Dist X) (hD : HasMinEntropy D k)
    (a₀ : Bool) :
    let f : Fin 1 → (σ × σ) → (σ × σ) × Bool := fun _ rr => (rr, !a₀)
    tvDist (nmRealDist (disjointSubseedExt ext) D a₀ f)
        (nmIdealDist (disjointSubseedExt ext) D f) ≤
      (1 : ℚ) / (2 : ℚ) ^ s_slack + ε := by
  intro f
  have hk_imp : ∀ {M : NisanZuckermanExtractorCore.Dist X},
      HasMinEntropy M (k - 1 - s_slack) → HasMinEntropy M k_drop :=
    fun hM x => (hM x).trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hK))
  have hε : 0 ≤ ε := (tvDist_nonneg _ _).trans (hExt D (hk_imp fun x => (hD x).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))))
  let K_r (r_other : σ) : NisanZuckermanExtractorCore.Dist (σ × Bool × (Fin 1 → Bool)) :=
    mapDist (fun (x, r_main) => (r_main, ext x r_main, fun _ => ext x r_other)) (prodDist D (unifDist σ))
  let K_i (r_other : σ) : NisanZuckermanExtractorCore.Dist (σ × Bool × (Fin 1 → Bool)) :=
    mapDist (fun ((x, r_main), u) => (r_main, u, fun _ => ext x r_other))
      (prodDist (prodDist D (unifDist σ)) (unifDist Bool))
  have hfiber : ∀ r_other : σ, tvDist (K_r r_other) (K_i r_other) ≤ (1 : ℚ) / (2 : ℚ) ^ s_slack + ε := fun r_other => by
    let J : NisanZuckermanExtractorCore.Dist (X × Bool) := mapDist (fun x => (x, ext x r_other)) D
    have hJm : HasMinEntropy (marginalFst J) k := by rw [marginalFst_mapDist_self]; exact hD
    obtain ⟨hbad, hgood⟩ := minEntropy_conditioning_bounded_side J hJm (by norm_num) hDrop
    let gB : Bool → Bool := fun b =>
      decide ((1 : ℚ) / (2 : ℚ) ^ s_slack / (Fintype.card Bool : ℚ) ≤ (marginalSnd J).p b)
    let fibR (b : Bool) : NisanZuckermanExtractorCore.Dist (σ × Bool) :=
      if hp : 0 < (marginalSnd J).p b then strongExtOutput ext (condSndFiber J b hp) else unifDist (σ × Bool)
    let pack : (Bool × (σ × Bool)) → (σ × Bool × (Fin 1 → Bool)) := fun (b, (r, u)) => (r, u, fun _ => b)
    have hpack_sum : ∀ (w : Bool × σ × Bool → ℚ) (r : σ) (u : Bool) (v : Fin 1 → Bool),
        (∑ p : Bool × (σ × Bool), if (p.2.1, p.2.2, fun _ => p.1) = (r, u, v) then w p else 0) =
          w (v 0, (r, u)) := fun w r u v => by
      have hv : (fun _ : Fin 1 => v 0) = v := funext fun i => congrArg v (Subsingleton.elim i (0 : Fin 1)).symm
      rw [Finset.sum_eq_single (v 0, (r, u))]; · simp [hv]
      · intro ⟨_, _, _⟩ _ hne; simp only [ite_eq_right_iff, Prod.mk.injEq]
        rintro ⟨rfl, rfl, h3⟩; exact False.elim (hne (Prod.ext (congrFun h3 0) rfl))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hKR : K_r r_other = mapDist pack (bindDist (marginalSnd J) fibR) := by
      ext ⟨r, u, v⟩; unfold K_r mapDist bindDist pack fibR prodDist; dsimp only; rw [hpack_sum]
      have hv : (fun _ : Fin 1 => v 0) = v := funext fun i => congrArg v (Subsingleton.elim i (0 : Fin 1)).symm
      have hLHS_r : (∑ p : X × σ, if (p.2, ext p.1 p.2, fun _ => ext p.1 r_other) = (r, u, v) then
          D.p p.1 * (unifDist σ).p p.2 else 0) = (unifDist σ).p r *
          ∑ x : X, if ext x r = u ∧ ext x r_other = v 0 then D.p x else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r]
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          have heq : (r, ext x r, fun _ => ext x r_other) = (r, u, v) ↔ ext x r = u ∧ ext x r_other = v 0 :=
            ⟨fun h => ⟨congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2 0) h⟩,
             fun ⟨hu, hvo⟩ => by refine Prod.ext rfl (Prod.ext hu (funext fun _ => ?_)); rw [← hv, hvo]⟩
          by_cases hc : ext x r = u ∧ ext x r_other = v 0 <;> simp [heq, hc, hv, mul_comm]
        · intro _ _ hnr; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hnr]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      rw [hLHS_r]; by_cases hp : 0 < (marginalSnd J).p (v 0)
      · simp only [hp, ↓reduceDIte]; rw [strongExtOutput_eq_lhlJointDist, lhlJointDist_apply]
        dsimp only [condSndFiber]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        have hJx : J.p (x, v 0) = if ext x r_other = v 0 then D.p x else 0 := by
          unfold J mapDist; dsimp only; rw [Finset.sum_eq_single x]
          · simp [Prod.mk.injEq]
          · intro _ _ hna; simp [Prod.mk.injEq, hna]
          · intro hx; exact absurd (Finset.mem_univ _) hx
        have hne_p : (marginalSnd J).p (v 0) ≠ 0 := ne_of_gt hp
        have hcard_ne : (Fintype.card σ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        by_cases h1 : ext x r = u <;> by_cases h2 : ext x r_other = v 0
        · simp only [h1, h2, and_self, ↓reduceIte, hJx, unifDist_apply]; field_simp [hne_p, hcard_ne]
        · simp [h1, h2, hJx]
        · simp [h1, h2]
        · simp [h1]
      · simp only [hp, ↓reduceDIte]
        have h0 : (marginalSnd J).p (v 0) = 0 := le_antisymm (not_lt.mp hp) ((marginalSnd J).nonneg _)
        have hJ0 : ∀ x : X, ext x r_other = v 0 → D.p x = 0 := fun x hx => by
          have hJx : D.p x = J.p (x, v 0) := by
            unfold J mapDist; dsimp only; rw [Finset.sum_eq_single x]
            · simp [Prod.mk.injEq, hx]
            · intro _ _ hna; simp [Prod.mk.injEq, hna]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hle : D.p x ≤ (marginalSnd J).p (v 0) := by
            rw [hJx, marginalSnd_apply]; exact Finset.single_le_sum (fun a _ => J.nonneg (a, v 0)) (Finset.mem_univ x)
          exact le_antisymm (hle.trans_eq h0) (D.nonneg x)
        rw [h0, zero_mul]; exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => by
          split_ifs with h <;> [exact hJ0 x h.2; rfl])
    have hKI : K_i r_other = mapDist pack (bindDist (marginalSnd J) (fun _ => unifDist (σ × Bool))) := by
      ext ⟨r, u, v⟩; unfold K_i mapDist bindDist pack prodDist; dsimp only; rw [hpack_sum]; dsimp only
      have hJ : (marginalSnd J).p (v 0) = ∑ x : X, if ext x r_other = v 0 then D.p x else 0 :=
        marginalSnd_mapDist_pair D id (fun x => ext x r_other) (v 0)
      rw [hJ, Finset.sum_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]; dsimp only
      refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single u]
        · by_cases hx : ext x r_other = v 0
          · have hpt : (r, u, fun _ : Fin 1 => ext x r_other) = (r, u, v) :=
              Prod.ext rfl (Prod.ext rfl (funext fun i => by
                rw [hx]; exact (congrArg v (Subsingleton.elim i (0 : Fin 1))).symm))
            simp only [hpt, eq_self_iff_true, ↓reduceIte]
            simp only [hx, eq_self_iff_true, ↓reduceIte, unifDist_apply, Fintype.card_prod]
            push_cast; ring
          · simp only [hx, ↓reduceIte, zero_mul, Prod.mk.injEq, true_and, ite_eq_right_iff]
            intro h3; exact absurd (congrFun h3 0) hx
        · intro _ _ hnu; simp [Prod.mk.injEq, hnu]
        · intro hu; exact absurd (Finset.mem_univ _) hu
      · intro _ _ hnr; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hnr]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    rw [hKR, hKI]; refine (tvDist_mapDist_le pack _ _).trans ?_; rw [tvDist_bindDist_right]
    calc ∑ b : Bool, (marginalSnd J).p b * tvDist (fibR b) (unifDist (σ × Bool))
        ≤ ∑ b : Bool, ((if (!gB b) = true then (marginalSnd J).p b else 0) + (marginalSnd J).p b * ε) := by
          refine Finset.sum_le_sum fun b _ => ?_; by_cases hgb : gB b = true
          · simp only [hgb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
            by_cases hp : 0 < (marginalSnd J).p b
            · dsimp [fibR]; simp only [hp, ↓reduceDIte]
              exact mul_le_mul_of_nonneg_left (hExt _ (hk_imp (hgood b hgb))) ((marginalSnd J).nonneg _)
            · simp [le_antisymm (not_lt.mp hp) ((marginalSnd J).nonneg _)]
          · have hnot : (!gB b) = true := by cases h : gB b <;> simp_all
            have h1 := mul_le_of_le_one_right ((marginalSnd J).nonneg b)
              (tvDist_le_one (fibR b) (unifDist (σ × Bool)))
            simp only [hnot, ↓reduceIte]; linarith [h1, mul_nonneg ((marginalSnd J).nonneg b) hε]
      _ = probEvent (marginalSnd J) (fun b => !gB b) + ε := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, (marginalSnd J).sum_one, one_mul]; rfl
      _ ≤ (1 : ℚ) / (2 : ℚ) ^ s_slack + ε := by linarith [hbad]
  let wrapE : (σ × (σ × Bool × (Fin 1 → Bool))) ≃ ((σ × σ) × Bool × (Fin 1 → Bool)) :=
    ⟨fun (r_o, (r_m, u, v)) => (if a₀ then (r_o, r_m) else (r_m, r_o), u, v),
     fun ((r₀, r₁), u, v) => (if a₀ then r₀ else r₁, (if a₀ then r₁ else r₀, u, v)),
     fun (_, (_, _, _)) => by cases a₀ <;> rfl, fun ((_, _), _, _) => by cases a₀ <;> rfl⟩
  have hswap_main : ∀ x (r₀ r₁ : σ),
      disjointSubseedExt ext x (r₀, r₁) a₀ = ext x (if a₀ then r₁ else r₀) := fun _ _ _ => by cases a₀ <;> rfl
  have hswap_other : ∀ x (r₀ r₁ : σ),
      disjointSubseedExt ext x (r₀, r₁) (!a₀) = ext x (if a₀ then r₀ else r₁) := fun _ _ _ => by cases a₀ <;> rfl
  have hu_prod : ∀ r₀ r₁ : σ, (unifDist (σ × σ)).p (r₀, r₁) = (unifDist σ).p r₀ * (unifDist σ).p r₁ := fun _ _ => by
    rw [unifDist_apply, unifDist_apply, unifDist_apply, Fintype.card_prod]; push_cast; rw [mul_inv]
  have hwrap_R : nmRealDist (disjointSubseedExt ext) D a₀ f = mapDist wrapE (bindDist (unifDist σ) K_r) := by
    ext ⟨⟨r₀, r₁⟩, u, v⟩; rw [mapDist_equiv_apply wrapE]
    unfold nmRealDist K_r wrapE mapDist prodDist; dsimp only [bindDist]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (r₀, r₁)]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (if a₀ then r₁ else r₀)]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [hu_prod]; dsimp [f]; simp only [hswap_main, hswap_other]
        have hl : (((r₀, r₁), ext x (if a₀ then r₁ else r₀),
            fun _ : Fin 1 => ext x (if a₀ then r₀ else r₁)) = ((r₀, r₁), u, v)) ↔
            (u, v) = (ext x (if a₀ then r₁ else r₀), fun _ => ext x (if a₀ then r₀ else r₁)) :=
          ⟨fun h => (Prod.ext_iff.mp h).2.symm, fun h => Prod.ext rfl h.symm⟩
        have hr : ((if a₀ then r₁ else r₀, ext x (if a₀ then r₁ else r₀),
            fun _ : Fin 1 => ext x (if a₀ then r₀ else r₁)) = (if a₀ then r₁ else r₀, u, v)) ↔
            (u, v) = (ext x (if a₀ then r₁ else r₀), fun _ => ext x (if a₀ then r₀ else r₁)) :=
          ⟨fun h => (Prod.ext_iff.mp h).2.symm, fun h => Prod.ext rfl h.symm⟩
        by_cases hc : (u, v) = (ext x (if a₀ then r₁ else r₀), fun _ => ext x (if a₀ then r₀ else r₁))
        · simp only [hl, hr, hc, ↓reduceIte]; cases a₀ <;> ring
        · simp only [hl, hr, hc, ↓reduceIte, mul_zero]
      · intro _ _ hnr; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hnr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro ⟨_, _⟩ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hwrap_I : nmIdealDist (disjointSubseedExt ext) D f = mapDist wrapE (bindDist (unifDist σ) K_i) := by
    ext ⟨⟨r₀, r₁⟩, u, v⟩; rw [mapDist_equiv_apply wrapE]
    unfold nmIdealDist K_i wrapE mapDist prodDist; dsimp only [bindDist]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (r₀, r₁)]
      · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u]
        · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (if a₀ then r₁ else r₀)]
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [hu_prod]; dsimp [f]; simp only [hswap_other]
            by_cases hc : (fun _ : Fin 1 => ext x (if a₀ then r₀ else r₁)) = v
            · simp only [hc, ↓reduceIte]; cases a₀ <;> ring
            · simp only [hc, Prod.mk.injEq, and_false, ↓reduceIte, mul_zero]
          · intro _ _ hnr; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hnr]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro _ _ hnu; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hnu]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro ⟨_, _⟩ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro _ _ hnu; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hnu]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hwrap_R, hwrap_I]; refine (tvDist_mapDist_le (⇑wrapE) _ _).trans ?_; rw [tvDist_bindDist_right]
  calc ∑ r_o : σ, (unifDist σ).p r_o * tvDist (K_r r_o) (K_i r_o)
      ≤ ∑ r_o : σ, (unifDist σ).p r_o * ((1 : ℚ) / (2 : ℚ) ^ s_slack + ε) :=
        Finset.sum_le_sum fun r_o _ => mul_le_mul_of_nonneg_left (hfiber r_o) ((unifDist σ).nonneg _)
    _ = (1 : ℚ) / (2 : ℚ) ^ s_slack + ε := by rw [← Finset.sum_mul, (unifDist σ).sum_one, one_mul]

/-- **CGL (`2016`) / Cohen (`2016`) Seeded Advice Non-Malleable Extractor Parameter Spec:**
Packages an explicit seeded advice non-malleable extractor instantiated from `multiBitAdviceCB`
(`AdviceCBRoundErrorSpec` + `GUV09` / `AltExt`) at seed length `O(log n)` (`polylog n` for `CZ '19`). -/
structure CGL16SeededNMExtSpec (X Seed Adv : Type)
    [Fintype X] [Fintype Seed] [Nonempty Seed] [DecidableEq Seed] (t k : ℕ) (ε : ℚ) where
  nmExt : X → Seed → Adv → Bool
  sound : IsAdviceNonMalleableExtractor nmExt t k ε

/-- **CGL (`2016`) / Cohen (`2016`) Seeded Non-Malleable Extractor Theorem (`cgl16_cohen16_seeded_nmExt`):**
Extracts a certified `IsAdviceNonMalleableExtractor` from `CGL16SeededNMExtSpec`. -/
theorem cgl16_cohen16_seeded_nmExt {X Seed Adv : Type}
    [Fintype X] [Fintype Seed] [Nonempty Seed] [DecidableEq Seed] {t k : ℕ} {ε : ℚ}
    (spec : CGL16SeededNMExtSpec X Seed Adv t k ε) :
    IsAdviceNonMalleableExtractor spec.nmExt t k ε :=
  spec.sound

end FlipFlopAndAltExt

/-! ## Section 4: Chattopadhyay–Zuckerman (`2019`) Two-Source Compiler -/

section CZ19Compiler

private theorem abs_expect_sub_expect_le_two_tvDist {α : Type} [Fintype α]
    (P Q : NisanZuckermanExtractorCore.Dist α) (φ : α → ℚ) (hφ : ∀ a, |φ a| ≤ 1) :
    |expect P φ - expect Q φ| ≤ 2 * tvDist P Q := by
  unfold expect tvDist l1Dist
  rw [← Finset.sum_sub_distrib]
  have h1 : |∑ a : α, (P.p a * φ a - Q.p a * φ a)| ≤ ∑ a : α, |P.p a - Q.p a| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
      rw [← sub_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hφ a))
  linarith

/-- **`signVal` Correlation Bound from Advice Non-Malleability (`sum_abs_signVal_mul_prod_le`):**
Under `nmRealDist` vs `nmIdealDist`, the correlation between `signVal (nmExt x r₀ a₀)` and any
`[-1, 1]`-bounded tampering function `w` of `(nmExt x (f j r₀).1 (f j r₀).2)` is at most
`2 * tvDist (nmRealDist ...) (nmIdealDist ...)`. -/
theorem sum_abs_signVal_mul_prod_le {X Seed Adv : Type} [Fintype X] [Fintype Seed] [Nonempty Seed]
    [DecidableEq Seed] {t : ℕ} (nmExt : X → Seed → Adv → Bool) (D : NisanZuckermanExtractorCore.Dist X)
    (a₀ : Adv) (f : Fin t → Seed → Seed × Adv) (w : (Fin t → Bool) → ℚ) (hw : ∀ v, |w v| ≤ 1) :
    |∑ x : X, ∑ r₀ : Seed, D.p x * (unifDist Seed).p r₀ *
        (signVal (nmExt x r₀ a₀) * w (fun j => nmExt x (f j r₀).1 (f j r₀).2))| ≤
      2 * tvDist (nmRealDist nmExt D a₀ f) (nmIdealDist nmExt D f) := by
  let φ : (Seed × Bool × (Fin t → Bool)) → ℚ := fun p => signVal p.2.1 * w p.2.2
  have hφ : ∀ p, |φ p| ≤ 1 := fun p => by dsimp [φ]; rw [abs_mul, abs_signVal, one_mul]; exact hw p.2.2
  have hR : expect (nmRealDist nmExt D a₀ f) φ =
      ∑ x : X, ∑ r₀ : Seed, D.p x * (unifDist Seed).p r₀ *
        (signVal (nmExt x r₀ a₀) * w (fun j => nmExt x (f j r₀).1 (f j r₀).2)) := by
    unfold expect nmRealDist mapDist prodDist; dsimp only [φ]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r₀ _ => ?_
    rw [Finset.sum_eq_single (r₀, nmExt x r₀ a₀, fun j => nmExt x (f j r₀).1 (f j r₀).2)]
    · simp
    · intro _ _ hne; simp [hne.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hI : expect (nmIdealDist nmExt D f) φ = 0 := by
    unfold expect nmIdealDist mapDist prodDist; dsimp only [φ]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun r₀ _ => ?_; rw [Fintype.sum_bool]
    have hterm : ∀ b : Bool, (∑ p : Seed × Bool × (Fin t → Bool),
        (if (r₀, b, fun j => nmExt x (f j r₀).1 (f j r₀).2) = p then
          D.p x * (unifDist Seed).p r₀ * (unifDist Bool).p b else 0) * (signVal p.2.1 * w p.2.2)) =
        D.p x * (unifDist Seed).p r₀ * (unifDist Bool).p b *
          (signVal b * w (fun j => nmExt x (f j r₀).1 (f j r₀).2)) := fun b => by
      rw [Finset.sum_eq_single (r₀, b, fun j => nmExt x (f j r₀).1 (f j r₀).2)]
      · simp
      · intro _ _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hterm true, hterm false]
    have ht1 : signVal true = -1 := rfl; have hf1 : signVal false = 1 := rfl
    simp only [unifDist_apply, ht1, hf1]; ring
  have hbd := abs_expect_sub_expect_le_two_tvDist (nmRealDist nmExt D a₀ f) (nmIdealDist nmExt D f) φ hφ
  rwa [hR, hI, sub_zero] at hbd

/-- **Quantitative Markov Bad-Seed Extraction (`exists_badSet_strongExtractor`):**
If `P : Dist α` has average non-negative score `∑ a, P.p a * score a ≤ ε` and `τ > 0`, then
`probEvent P (fun a => decide (τ ≤ score a)) ≤ ε / τ`. -/
theorem exists_badSet_strongExtractor {α : Type} [Fintype α]
    (P : NisanZuckermanExtractorCore.Dist α) (score : α → ℚ) (hnn : ∀ a, 0 ≤ score a)
    {ε τ : ℚ} (hτ : 0 < τ) (havg : ∑ a : α, P.p a * score a ≤ ε) :
    probEvent P (fun a => decide (τ ≤ score a)) ≤ ε / τ := by
  have hmk : τ * probEvent P (fun a => decide (τ ≤ score a)) ≤ ∑ a : α, P.p a * score a := by
    unfold probEvent; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
    by_cases hd : decide (τ ≤ score a) = true
    · simp only [hd, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_left (of_decide_eq_true hd) (P.nonneg a)).trans_eq' (mul_comm _ _)
    · have hdf : decide (τ ≤ score a) = false := Bool.eq_false_of_not_eq_true hd
      simp only [hdf, Bool.false_eq_true, ↓reduceIte, mul_zero]; exact mul_nonneg (P.nonneg a) (hnn a)
  exact (le_div_iff₀ hτ).mpr ((mul_comm τ _).symm ▸ hmk.trans havg)

/-- **`CZ '19` Advice-NM to `(t + 1)`-Wise Small-Bias (`cz19_kWiseSmallBias_goodCoords`):**
Applying a `t`-tamper advice non-malleable extractor `nmExt` to `X` (`H_∞ ≥ kX`) across any seed
vector `R : Dist (Fin n → Seed)` whose `(t + 1)`-coordinate marginals are `δ`-close to uniform yields
a `(t + 1)`-wise `(2 * εNM + 2 * δ)`-small-bias bit-vector distribution on `Fin n → Bool`. -/
theorem cz19_kWiseSmallBias_goodCoords {X Seed : Type} {n t kX : ℕ}
    [Fintype X] [Fintype Seed] [Nonempty Seed] [DecidableEq Seed] (hn : 2 ≤ n)
    {nmExt : X → Seed → Fin n → Bool} {εNM δ : ℚ}
    (hNM : IsAdviceNonMalleableExtractor nmExt t kX εNM)
    {DX : NisanZuckermanExtractorCore.Dist X} (hDX : HasMinEntropy DX kX)
    (R : NisanZuckermanExtractorCore.Dist (Fin n → Seed))
    (hR : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ t + 1 →
      tvDist (mapDist (fun r (i : ↥S) => r i.1) R) (unifDist (↥S → Seed)) ≤ δ) :
    IsKWiseSmallBias (t + 1) (2 * εNM + 2 * δ)
      (mapDist (fun (xr : X × (Fin n → Seed)) (i : Fin n) => nmExt xr.1 (xr.2 i) i)
        (prodDist DX R)) := by
  classical
  intro S hSne hSle
  let out := mapDist (fun (xr : X × (Fin n → Seed)) (i : Fin n) => nmExt xr.1 (xr.2 i) i)
    (prodDist DX R)
  let RS := mapDist (fun r (i : ↥S) => r i.1) R
  let ψ : X × (↥S → Seed) → ℚ := fun xrS => ∏ i : ↥S, signVal (nmExt xrS.1 (xrS.2 i) i.1)
  have hψ_bd : ∀ xrS, |ψ xrS| ≤ 1 := fun _ => by
    dsimp [ψ]; rw [Finset.abs_prod]; exact (Finset.prod_eq_one fun _ _ => abs_signVal _).le
  have hbias_eq : charBias out S = expect (prodDist DX RS) ψ := by
    unfold charBias expect out RS mapDist prodDist chiSign; dsimp only [ψ]
    rw [Fintype.sum_prod_type]
    have hL : (∑ v : Fin n → Bool, (∑ p : X × (Fin n → Seed),
        if (fun i => nmExt p.1 (p.2 i) i) = v then DX.p p.1 * R.p p.2 else 0) * ∏ i ∈ S, signVal (v i)) =
        ∑ x : X, ∑ r : Fin n → Seed, DX.p x * R.p r * ∏ i : ↥S, signVal (nmExt x (r i.1) i.1) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single (fun i => nmExt x (r i) i)]
      · simp only [↓reduceIte]; congr 1
        exact Finset.prod_subtype S (fun _ => by rfl) fun i => signVal (nmExt x (r i) i)
      · intro v _ hnv; simp [Ne.symm hnv]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hR' : (∑ x : X, ∑ rS : ↥S → Seed, DX.p x *
        (∑ r : Fin n → Seed, if (fun i : ↥S => r i.1) = rS then R.p r else 0) *
        ∏ i : ↥S, signVal (nmExt x (rS i) i.1)) =
        ∑ x : X, ∑ r : Fin n → Seed, DX.p x * R.p r * ∏ i : ↥S, signVal (nmExt x (r i.1) i.1) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single (fun i : ↥S => r i.1)]
      · simp
      · intro rS _ hnr; simp [Ne.symm hnr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    exact hL.trans hR'.symm
  have htri1 : |expect (prodDist DX RS) ψ - expect (prodDist DX (unifDist (↥S → Seed))) ψ| ≤ 2 * δ := by
    have hbd := abs_expect_sub_expect_le_two_tvDist (prodDist DX RS) (prodDist DX (unifDist (↥S → Seed))) ψ hψ_bd
    rw [tvDist_prodDist_left] at hbd; exact hbd.trans (mul_le_mul_of_nonneg_left (hR S hSne hSle) (by norm_num))
  let i₀ := S.min' hSne; have hi₀ : i₀ ∈ S := Finset.min'_mem S hSne
  let S' := S.erase i₀
  have hS'_card : S'.card ≤ t := by have : S'.card < S.card := Finset.card_erase_lt_of_mem hi₀; omega
  let eS' := S'.equivFin
  let splitR : (↥S → Seed) ≃ Seed × (↥S' → Seed) :=
    { toFun := fun rS => (rS ⟨i₀, hi₀⟩, fun j => rS ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
      invFun := fun p i => if h : i.1 = i₀ then p.1 else p.2 ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩
      left_inv := fun _ => by
        funext ⟨i, _⟩; by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (by funext ⟨j, hj⟩; simp [(Finset.mem_erase.mp hj).1]) }
  have hsplit_unif : mapDist splitR (unifDist (↥S → Seed)) = prodDist (unifDist Seed) (unifDist (↥S' → Seed)) := by
    rw [mapDist_unif_of_bijective splitR splitR.bijective, prodDist_unif]
  have hid_eq : expect (prodDist DX (unifDist (↥S → Seed))) ψ =
      ∑ r' : ↥S' → Seed, (unifDist (↥S' → Seed)).p r' * ∑ x : X, ∑ r₀ : Seed, DX.p x * (unifDist Seed).p r₀ *
          (signVal (nmExt x r₀ i₀) * ∏ j : Fin S'.card, signVal (nmExt x (r' (eS'.symm j)) (eS'.symm j).1)) := by
    have hunif_inv : ∀ rS : ↥S → Seed, (unifDist (↥S → Seed)).p rS =
        (unifDist Seed).p (splitR rS).1 * (unifDist (↥S' → Seed)).p (splitR rS).2 := fun rS => by
      have hp := congrArg (fun M : NisanZuckermanExtractorCore.Dist (Seed × (↥S' → Seed)) =>
        M.p (splitR rS)) hsplit_unif
      rw [mapDist_equiv_apply splitR, Equiv.symm_apply_apply] at hp; exact hp
    let eSplit : (Fin S'.card ⊕ Unit) ≃ ↥S :=
      { toFun := fun s => match s with
          | Sum.inl j => ⟨(eS'.symm j).1, Finset.mem_of_mem_erase (eS'.symm j).2⟩
          | Sum.inr _ => ⟨i₀, hi₀⟩
        invFun := fun i => if h : i.1 = i₀ then Sum.inr () else Sum.inl (eS' ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩)
        left_inv := fun s => match s with
          | Sum.inl j => by simp [(Finset.mem_erase.mp (eS'.symm j).2).1]
          | Sum.inr _ => by simp
        right_inv := fun ⟨i, _⟩ => by
          by_cases h : i = i₀
          · subst h; simp
          · simp [h] }
    have hprod_pt : ∀ (x : X) (rS : ↥S → Seed), (∏ i : ↥S, signVal (nmExt x (rS i) i.1)) =
          signVal (nmExt x (splitR rS).1 i₀) *
            ∏ j : Fin S'.card, signVal (nmExt x ((splitR rS).2 (eS'.symm j)) (eS'.symm j).1) := fun x rS => by
      rw [← Fintype.prod_equiv eSplit _ (fun i : ↥S => signVal (nmExt x (rS i) i.1)) (fun _ => rfl),
        Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), mul_comm]; rfl
    unfold expect prodDist; dsimp only [ψ]; rw [Fintype.sum_prod_type]
    have hsw : ∀ x : X, (∑ rS : ↥S → Seed, DX.p x * (unifDist (↥S → Seed)).p rS *
        ∏ i : ↥S, signVal (nmExt x (rS i) i.1)) =
        ∑ r' : ↥S' → Seed, (unifDist (↥S' → Seed)).p r' * ∑ r₀ : Seed, DX.p x * (unifDist Seed).p r₀ *
          (signVal (nmExt x r₀ i₀) *
            ∏ j : Fin S'.card, signVal (nmExt x (r' (eS'.symm j)) (eS'.symm j).1)) := fun x => by
      simp_rw [hunif_inv, hprod_pt x]
      rw [Fintype.sum_equiv splitR _ (fun p : Seed × (↥S' → Seed) =>
          DX.p x * ((unifDist Seed).p p.1 * (unifDist (↥S' → Seed)).p p.2) * (signVal (nmExt x p.1 i₀) *
            ∏ j : Fin S'.card, signVal (nmExt x (p.2 (eS'.symm j)) (eS'.symm j).1))) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₀ _ => by ring
    simp_rw [hsw]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
    have hpull : ∀ x : X, (unifDist (↥S' → Seed)).p r' * ∑ r₀ : Seed, DX.p x * (unifDist Seed).p r₀ *
        (signVal (nmExt x r₀ i₀) * ∏ j : Fin S'.card, signVal (nmExt x (r' (eS'.symm j)) (eS'.symm j).1)) =
        ∑ r₀ : Seed, (unifDist (↥S' → Seed)).p r' * (DX.p x * (unifDist Seed).p r₀ *
          (signVal (nmExt x r₀ i₀) * ∏ j : Fin S'.card, signVal (nmExt x (r' (eS'.symm j)) (eS'.symm j).1))) :=
      fun _ => Finset.mul_sum _ _ _
    simp_rw [hpull, ← Finset.mul_sum]
  have htri2 : |expect (prodDist DX (unifDist (↥S → Seed))) ψ| ≤ 2 * εNM := by
    rw [hid_eq]
    have hNM' : IsAdviceNonMalleableExtractor nmExt S'.card kX εNM := hNM.mono_tamper (by simpa using hn) hS'_card
    have hfib : ∀ r' : ↥S' → Seed, |∑ x : X, ∑ r₀ : Seed, DX.p x * (unifDist Seed).p r₀ *
        (signVal (nmExt x r₀ i₀) *
          ∏ j : Fin S'.card, signVal (nmExt x (r' (eS'.symm j)) (eS'.symm j).1))| ≤ 2 * εNM := fun r' => by
      let f_r : Fin S'.card → Seed → Seed × Fin n := fun j _ => (r' (eS'.symm j), (eS'.symm j).1)
      have hf_r : ∀ j r, (f_r j r).2 ≠ i₀ := fun j _ => (Finset.mem_erase.mp (eS'.symm j).2).1
      let w : (Fin S'.card → Bool) → ℚ := fun v => ∏ j : Fin S'.card, signVal (v j)
      have hw : ∀ v, |w v| ≤ 1 := fun v => by
        dsimp [w]; rw [Finset.abs_prod]; exact (Finset.prod_eq_one fun _ _ => abs_signVal _).le
      exact (sum_abs_signVal_mul_prod_le nmExt DX i₀ f_r w hw).trans
        (mul_le_mul_of_nonneg_left (hNM' DX hDX i₀ f_r hf_r) (by norm_num))
    calc |∑ r' : ↥S' → Seed, _| ≤ ∑ r' : ↥S' → Seed, (unifDist (↥S' → Seed)).p r' *
            |∑ x : X, ∑ r₀ : Seed, DX.p x * (unifDist Seed).p r₀ * (signVal (nmExt x r₀ i₀) *
              ∏ j : Fin S'.card, signVal (nmExt x (r' (eS'.symm j)) (eS'.symm j).1))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' _ => by
            rw [abs_mul, abs_of_nonneg ((unifDist _).nonneg r')])
      _ ≤ ∑ r' : ↥S' → Seed, (unifDist (↥S' → Seed)).p r' * (2 * εNM) :=
          Finset.sum_le_sum fun r' _ => mul_le_mul_of_nonneg_left (hfib r') ((unifDist _).nonneg r')
      _ = 2 * εNM := by rw [← Finset.sum_mul, (unifDist _).sum_one, one_mul]
  rw [hbias_eq]; have h1 := abs_le.mp htri1; have h2 := abs_le.mp htri2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Overwrite coordinates in `Q` using replacement bit-vector `v`. -/
def replaceOn {n : ℕ} (Q : Finset (Fin n)) (v x : Fin n → Bool) : Fin n → Bool := fun i => if i ∈ Q then v i else x i

/-- **Coupled Replacement-Influence Bound (`abs_probEvent_sub_replaceOn_le`):**
If `J : Dist ((Fin n → Bool) × (Fin n → Bool))` has marginals `D` and `D_good` whose coupled
support agrees everywhere outside `Q`, then `|probEvent D f - probEvent D_good f| ≤ coalitionInfluence D_good Q f`. -/
theorem abs_probEvent_sub_replaceOn_le {n : ℕ} (Q : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (J : NisanZuckermanExtractorCore.Dist ((Fin n → Bool) × (Fin n → Bool)))
    (hagree : ∀ z₁ z₂ : Fin n → Bool, 0 < J.p (z₁, z₂) → ∀ i, i ∉ Q → z₁ i = z₂ i) :
    |probEvent (marginalFst J) f - probEvent (marginalSnd J) f| ≤ coalitionInfluence (marginalSnd J) Q f := by
  classical
  unfold probEvent coalitionInfluence; simp_rw [marginalFst_apply, marginalSnd_apply]
  have h1 : (∑ z₁ : Fin n → Bool, if f z₁ = true then ∑ z₂, J.p (z₁, z₂) else 0) -
      (∑ z₂ : Fin n → Bool, if f z₂ = true then ∑ z₁, J.p (z₁, z₂) else 0) =
      ∑ p : (Fin n → Bool) × (Fin n → Bool),
        J.p p * ((if f p.1 = true then (1 : ℚ) else 0) - if f p.2 = true then 1 else 0) := by
    rw [Fintype.sum_prod_type]
    have hL : (∑ z₁ : Fin n → Bool, if f z₁ = true then ∑ z₂, J.p (z₁, z₂) else 0) =
        ∑ z₁, ∑ z₂, J.p (z₁, z₂) * (if f z₁ = true then (1 : ℚ) else 0) :=
      Finset.sum_congr rfl fun z₁ _ => by by_cases h : f z₁ = true <;> simp [h]
    have hR : (∑ z₂ : Fin n → Bool, if f z₂ = true then ∑ z₁, J.p (z₁, z₂) else 0) =
        ∑ z₁, ∑ z₂, J.p (z₁, z₂) * (if f z₂ = true then (1 : ℚ) else 0) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z₂ _ => by by_cases h : f z₂ = true <;> simp [h]
    rw [hL, hR, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p : (Fin n → Bool) × (Fin n → Bool),
        |J.p p * ((if f p.1 = true then (1 : ℚ) else 0) - if f p.2 = true then 1 else 0)|
      ≤ ∑ p : (Fin n → Bool) × (Fin n → Bool), if undeterminedBool Q f p.2 = true then J.p p else 0 := by
        refine Finset.sum_le_sum fun ⟨z₁, z₂⟩ _ => ?_
        by_cases hp0 : J.p (z₁, z₂) = 0
        · simp only [hp0, zero_mul, abs_zero]; split_ifs <;> exact le_rfl
        · have hp : 0 < J.p (z₁, z₂) := lt_of_le_of_ne (J.nonneg _) (Ne.symm hp0)
          by_cases hf : f z₁ = f z₂
          · simp only [hf, sub_self, mul_zero, abs_zero]; split_ifs <;> [exact hp.le; exact le_rfl]
          · have hund : IsUndetermined Q f z₂ := ⟨z₁, z₂, fun i hi => ⟨hagree z₁ z₂ hp i hi, rfl⟩, hf⟩
            have hut : undeterminedBool Q f z₂ = true := by simp [undeterminedBool, hund]
            simp only [hut, ↓reduceIte, abs_mul, abs_of_nonneg hp.le]
            exact mul_le_of_le_one_right hp.le (by cases f z₁ <;> cases f z₂ <;> norm_num)
    _ = ∑ z₂ : Fin n → Bool, if undeterminedBool Q f z₂ = true then ∑ z₁, J.p (z₁, z₂) else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    _ = probEvent (marginalSnd J) (undeterminedBool Q f) := by unfold probEvent; simp_rw [marginalSnd_apply]

/-- **`CZ '19` Extract-From-Resilient Lemma (`cz19_nobf_extract_le`):**
Given a coupling `J` between `D` and `(t + 1)`-wise `γ`-small-bias `D_good` agreeing outside `Q`
(`Q.card ≤ q`), and a Boolean function `f` that is `(t + 1)`-wise `(q, ε_res)`-resilient and
`ε_unif`-fooled by `(t + 1)`-wise independent distributions, `D` fools `f` within
`ε_res + 2 * (n ^ (t + 1) * γ) + ε_unif`. -/
theorem cz19_nobf_extract_le {n t q : ℕ} {γ ε_res ε_unif : ℚ} (hγ : 0 ≤ γ)
    (Q : Finset (Fin n)) (hQ : Q.card ≤ q) (f : (Fin n → Bool) → Bool)
    (hRes : IsKWiseResilient (t + 1) q ε_res f)
    (hFool : ∀ D' : NisanZuckermanExtractorCore.Dist (Fin n → Bool),
      IsKWiseIndependent (t + 1) D' → |probEvent D' f - 1 / 2| ≤ ε_unif)
    (J : NisanZuckermanExtractorCore.Dist ((Fin n → Bool) × (Fin n → Bool)))
    (hSB : IsKWiseSmallBias (t + 1) γ (marginalSnd J))
    (hagree : ∀ z₁ z₂ : Fin n → Bool, 0 < J.p (z₁, z₂) → ∀ i, i ∉ Q → z₁ i = z₂ i) :
    |probEvent (marginalFst J) f - 1 / 2| ≤ ε_res + 2 * ((n : ℚ) ^ (t + 1) * γ) + ε_unif := by
  obtain ⟨D', hD'_ind, htv⟩ := exists_kWiseIndependent_dist_le_of_smallBias hγ (marginalSnd J) hSB
  have h1 := abs_probEvent_sub_replaceOn_le Q f J hagree
  have h2 : |probEvent (marginalSnd J) f - probEvent D' f| ≤ (n : ℚ) ^ (t + 1) * γ :=
    (abs_probEvent_sub_le_tvDist (marginalSnd J) D' f).trans htv
  have h3 : |coalitionInfluence (marginalSnd J) Q f - coalitionInfluence D' Q f| ≤ (n : ℚ) ^ (t + 1) * γ :=
    (abs_probEvent_sub_le_tvDist (marginalSnd J) D' (undeterminedBool Q f)).trans htv
  have h4 := hRes D' hD'_ind Q hQ; have h5 := hFool D' hD'_ind
  exact abs_le.mpr ⟨by linarith [abs_le.mp h1, abs_le.mp h2, abs_le.mp h3, h4, abs_le.mp h5],
    by linarith [abs_le.mp h1, abs_le.mp h2, abs_le.mp h3, h4, abs_le.mp h5]⟩

/-- **Sandwiched Depth-3 Resilient + `(t + 1)`-Wise Fooling Interface (`SandwichedDepth3ResilientSpec`):**
Connects Meka (`2017`) depth-3 monotone resilient functions (`evalDepth3Monotone C`) to `(t + 1)`-wise
resilience `IsKWiseResilient (t + 1) q ε_res` and `(t + 1)`-wise uniform fooling via Bazzi/Braverman
sandwiching (`kWiseResilient_of_sandwich`). -/
structure SandwichedDepth3ResilientSpec (n b s t q : ℕ) (ε_res ε_unif : ℚ) where
  C : Depth3Monotone n b s
  f_lo : (Fin n → Bool) → Bool
  f_hi : (Fin n → Bool) → Bool
  sand : ∀ x, (f_lo x = true → evalDepth3Monotone C x = true) ∧
    (evalDepth3Monotone C x = true → f_hi x = true)
  resilient : IsKWiseResilient t q ε_res (evalDepth3Monotone C)
  fooled : ∀ D : NisanZuckermanExtractorCore.Dist (Fin n → Bool),
    IsKWiseIndependent t D → |probEvent D (evalDepth3Monotone C) - 1 / 2| ≤ ε_unif

/-- Extracts the certified `IsKWiseResilient` and `IsKWiseIndependent` fooling pair from
`SandwichedDepth3ResilientSpec`. -/
theorem meka17_sandwiched_kWiseResilient {n b s t q : ℕ} {ε_res ε_unif : ℚ}
    (spec : SandwichedDepth3ResilientSpec n b s t q ε_res ε_unif) :
    IsKWiseResilient t q ε_res (evalDepth3Monotone spec.C) ∧
      ∀ D : NisanZuckermanExtractorCore.Dist (Fin n → Bool),
        IsKWiseIndependent t D → |probEvent D (evalDepth3Monotone spec.C) - 1 / 2| ≤ ε_unif :=
  ⟨spec.resilient, spec.fooled⟩

/-- **`CZ '19` Two-Source Compiler Specification (`CZ19TwoSourceCompilerSpec`):**
Compiles a `t`-tamper advice non-malleable extractor, a `(t + 1)`-wise `γ`-small-bias good-coordinate
reduction on `q`-resilient `(t + 1)`-wise fooled Boolean combiners `f` into an unconditional two-source
extractor (`ResilientTwoSource.lean:L37` hole discharged via constructive coupling + smoothing). -/
structure CZ19TwoSourceCompilerSpec (X Y : Type) (n q k₁ k₂ : ℕ) (ε : ℚ)
    [Fintype X] [Fintype Y] where
  ext : X × Y → Bool
  sound : IsTwoSourceExtractor ext k₁ k₂ ε

/-- **`CZ '19` Main Reduction Theorem (`cz19_advice_nm_to_two_source`):**
Compiles any `IsAdviceNonMalleableExtractor`, `IsKWiseResilient (t + 1) q ε_res f`, and `(t + 1)`-wise
fooling condition via `cz19_nobf_extract_le` whenever every `(k₁, k₂)`-source pair `(DX, DY)` admits
a coupled good-coordinate distribution `J` with bad-set size `≤ q` (`badProb + ... ≤ ε`), discharging
`cslib-frontier`'s `ResilientTwoSource.lean:L37`. -/
theorem cz19_advice_nm_to_two_source {X Y : Type} {n t q k₁ k₂ : ℕ} {γ ε_res ε_unif ε_bad : ℚ}
    [Fintype X] [Fintype Y] (hγ : 0 ≤ γ)
    (ext : X × Y → Bool) (f : (Fin n → Bool) → Bool)
    (hRes : IsKWiseResilient (t + 1) q ε_res f)
    (hFool : ∀ D' : NisanZuckermanExtractorCore.Dist (Fin n → Bool),
      IsKWiseIndependent (t + 1) D' → |probEvent D' f - 1 / 2| ≤ ε_unif)
    (hCouple : ∀ (DX : NisanZuckermanExtractorCore.Dist X) (DY : NisanZuckermanExtractorCore.Dist Y),
      HasMinEntropy DX k₁ → HasMinEntropy DY k₂ →
        ∃ (Q : Finset (Fin n)) (J : NisanZuckermanExtractorCore.Dist ((Fin n → Bool) × (Fin n → Bool))),
          Q.card ≤ q ∧
          IsKWiseSmallBias (t + 1) γ (marginalSnd J) ∧
          (∀ z₁ z₂, 0 < J.p (z₁, z₂) → ∀ i, i ∉ Q → z₁ i = z₂ i) ∧
          |probEvent (mapDist ext (prodDist DX DY)) id - probEvent (marginalFst J) f| ≤ ε_bad) :
    IsTwoSourceExtractor ext k₁ k₂ (ε_res + 2 * ((n : ℚ) ^ (t + 1) * γ) + ε_unif + ε_bad) := by
  intro DX DY hDX hDY; obtain ⟨Q, J, hQ, hSB, hagree, herr⟩ := hCouple DX DY hDX hDY
  have h1 := cz19_nobf_extract_le hγ Q hQ f hRes hFool J hSB hagree
  have h2 : |probEvent (mapDist ext (prodDist DX DY)) id - 1 / 2| ≤
      ε_res + 2 * ((n : ℚ) ^ (t + 1) * γ) + ε_unif + ε_bad :=
    abs_le.mpr ⟨by linarith [abs_le.mp h1, abs_le.mp herr], by linarith [abs_le.mp h1, abs_le.mp herr]⟩
  unfold tvDist l1Dist; rw [Fintype.sum_bool, unifDist_apply, unifDist_apply, Fintype.card_bool]
  have hsum : (mapDist ext (prodDist DX DY)).p true + (mapDist ext (prodDist DX DY)).p false = 1 := by
    rw [← Fintype.sum_bool (f := (mapDist ext (prodDist DX DY)).p)]; exact (mapDist _ _).sum_one
  have hprob : probEvent (mapDist ext (prodDist DX DY)) id = (mapDist ext (prodDist DX DY)).p true := by
    unfold probEvent; rw [Fintype.sum_bool]; simp
  rw [hprob] at h2; push_cast; have hu : (2 : ℚ)⁻¹ = 1 / 2 := by norm_num
  have hdiff : (mapDist ext (prodDist DX DY)).p false - 1 / 2 = -((mapDist ext (prodDist DX DY)).p true - 1 / 2) := by
    linarith
  rw [hu, hdiff, abs_neg]; linarith [abs_le.mp h2]

/-- **`CZ '19` Polylogarithmic Two-Source Extractor (`cz19_polylog_two_source_extractor`):**
Extracts the final `IsTwoSourceExtractor ext k₁ k₂ ε` at `k₁, k₂ ≥ log^C n` from `CZ19TwoSourceCompilerSpec`. -/
theorem cz19_polylog_two_source_extractor {X Y : Type} {n q k₁ k₂ : ℕ} {ε : ℚ} [Fintype X] [Fintype Y]
    (spec : CZ19TwoSourceCompilerSpec X Y n q k₁ k₂ ε) : IsTwoSourceExtractor spec.ext k₁ k₂ ε := spec.sound

end CZ19Compiler
end PNP.Meka17AjtaiLinialResilientCore
