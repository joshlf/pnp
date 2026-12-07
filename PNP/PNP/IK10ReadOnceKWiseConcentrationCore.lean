/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.IK10MomentMethodChernoffCore

/-!
# `k`-Wise Independence, `ε`-Biased Concentration, & Negative Correlation (`IK10ReadOnceKWiseConcentrationCore`)

This module formalizes §§2–3 of Russell Impagliazzo and Valentine Kabanets (*"Constructive Proofs
of Concentration Bounds"*, *APPROX/RANDOM 2010*, LNCS 6302, pp. 617–631,
`doi:10.1007/978-3-642-15369-3_46`), deriving concentration bounds directly from the randomized
subset-product test of `PNP.IK10MomentMethodChernoffCore`:

1. **`k`-Wise & `(k, ε)`-Almost `k`-Wise Independence (`Section 1`):**
   - `KWiseIndep D X k` (for every `S ⊆ Fin n` with `|S| ≤ k`,
     `𝔼[∏_{i ∈ S} X_i] = ∏_{i ∈ S} 𝔼[X_i]`) and `KWiseIndepBool D X k` (exact product factorization
     for every `S ⊆ Fin n` with `|S| ≤ k` and every Boolean pattern `b : Fin n → Bool`).
   - `AlmostKWiseIndep D X k ε` (`|𝔼[∏_{i ∈ S} X_i] - ∏_{i ∈ S} 𝔼[X_i]| ≤ ε` for all `|S| ≤ k`)
     and `IsEpsBiased D X ε` (every nonempty parity `S ⊆ Fin n` has `|𝔼[(-1)^{∑_{i ∈ S} X_i}]| ≤ ε`,
     proved via the Fourier expansion of `∏_{i ∈ S} X_i = 2^{-|S|} ∑_{T ⊆ S} (-1)^{∑_{i ∈ T} X_i}`
     to imply `AlmostKWiseIndep` on `|S| = k` with bias `ε` and `δ = 1/2`:
     `epsBiased_hasKSubsetProdBound`).

2. **`k`-Wise & `(k, ε)`-Almost `k`-Wise Tail Bounds (`Section 2`):**
   - Exact IK10 / Bellare–Rompel / Schmidt–Siegel–Srinivasan binomial-subset bound
     `ik10_kWise_tail_bound`: under `KWiseIndep D X k` and `∀ i, Pr[X_i = 1] ≤ δ`,
     `Pr[hitCount X ≥ m] ≤ (choose n k / choose m k) * δ^k`.
   - Explicit exponential tail `≤ 2^(-k)` (`ik10_kWise_exp_two_tail`) whenever
     `2 * δ * n + k ≤ m` (in particular for `γ > 2 δ` and `k ≤ ⌊(γ - 2 δ) n⌋`), and exact
     `2^(-Ω(k))` decay `≤ (2 * n * δ / m)^k` (`ik10_kWise_ratio_exp_tail`) for `k ≤ m / 2 + 1`.
   - General `(k, ε)`-almost `k`-wise tail bound (`ik10_almostKWise_tail_bound`) with explicit
     additive error `ε * choose n k / choose m k`, plus `ε`-biased space concentration
     (`ik10_epsBiased_tail_bound`) and constructive `O(log n + k)`-seed derandomized concentration
     interface (`ik10_derandomized_epsBiased_concentration`).
   - Symmetric lower-tail `k`-wise concentration (`ik10_kWise_lower_tail_bound`) from
     `KWiseIndepBool D X k`.

3. **Negative Correlation & Hypergeometric (Sampling Without Replacement) (`Section 3`):**
   - `IsNegativelyCorrelated D X` (`∀ S, 𝔼[∏_{i ∈ S} X_i] ≤ ∏_{i ∈ S} 𝔼[X_i]`): immediately
     implies `HasAllSubsetProdBound D X δ` whenever `∀ i, Pr[X_i = 1] ≤ δ`, yielding full KL
     Chernoff (`ik10_negCorr_chernoff_kl`), Hoeffding (`ik10_negCorr_hoeffding`), multiplicative
     Chernoff (`ik10_negCorr_chernoff_mult`), and two-sided Hoeffding (`ik10_negCorr_hoeffding_two_sided`)
     with zero martingale machinery.
   - **Exact Hypergeometric Distribution (Sampling Without Replacement):** modeled canonically over
     the finite type `HypergeomSpace N n := { s : Finset (Fin N) // s.card = n }` of `n`-element
     subsets of a population `Fin N` with `M` marked items (`mark : Fin N → Bool`, `|{j | mark j}| = M`).
     For any fixed index set `S ⊆ Fin n`, ordered/unordered subset-product expectation over uniform
     injective samples `f : Fin n ↪ Fin N` (`HypergeomSample N n`) is proved equal to the exact
     falling-factorial ratio `descFactorial M |S| / descFactorial N |S| ≤ (M / N)^|S|`
     (`hypergeom_subsetProd_eq_descFactorial_div`, `hypergeom_hasAllSubsetProdBound`), immediately
     giving KL-divergence Chernoff–Hoeffding and two-sided Hoeffding bounds for sampling without
     replacement (`ik10_hypergeom_chernoff_kl`, `ik10_hypergeom_hoeffding_two_sided`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.IK10ReadOnceKWiseConcentrationCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore

/-! ## Section 1: `k`-Wise Independence, `(k, ε)`-Almost `k`-Wise, & `ε`-Biased Spaces -/

section KWiseAndEpsBiased

/-- **`k`-Wise Upper-Product Independence (`KWiseIndep`):**
For every subset `S ⊆ Fin n` of size at most `k`, the product expectation factors:
`𝔼[∏_{i ∈ S} X_i] = ∏_{i ∈ S} 𝔼[X_i]`. -/
def KWiseIndep {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) (k : Nat) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ k →
    expect D (subsetProd X S) = ∏ i ∈ S, expect D (fun ω => boolInd (X i ω))

/-- **Full Boolean `k`-Wise Independence (`KWiseIndepBool`):**
For every subset `S ⊆ Fin n` of size at most `k` and every pattern `b : Fin n → Bool`,
`Pr[∀ i ∈ S, X_i = b_i] = ∏_{i ∈ S} Pr[X_i = b_i]`. -/
def KWiseIndepBool {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) (k : Nat) : Prop :=
  ∀ (S : Finset (Fin n)), S.card ≤ k → ∀ b : Fin n → Bool,
    probEvent D (fun ω => ∀ i ∈ S, X i ω = b i) =
      ∏ i ∈ S, probEvent D (fun ω => X i ω = b i)

/-- Full Boolean `k`-wise independence implies `KWiseIndep` on `X`. -/
theorem kWiseIndepBool_implies_kWiseIndep {n : Nat} {Ω : Type*} [Fintype Ω]
    {D : ProbDist Ω} {X : Fin n → Ω → Bool} {k : Nat}
    (h : KWiseIndepBool D X k) : KWiseIndep D X k := by
  intro S hS
  rw [expect_subsetProd_eq_prob]
  have h1 := h S hS (fun _ => true)
  rw [h1]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (expect_boolInd D (X i)).symm

/-- Full Boolean `k`-wise independence is closed under complementing all indicators `X_i ↦ !X_i`. -/
theorem kWiseIndepBool_not {n : Nat} {Ω : Type*} [Fintype Ω]
    {D : ProbDist Ω} {X : Fin n → Ω → Bool} {k : Nat}
    (h : KWiseIndepBool D X k) : KWiseIndepBool D (fun i ω => !X i ω) k := by
  intro S hS b
  have h1 := h S hS (fun i => !b i)
  have hL : (fun ω => ∀ i ∈ S, (!X i ω) = b i) = (fun ω => ∀ i ∈ S, X i ω = !b i) := by
    funext ω
    apply propext
    constructor <;> intro hall i hi <;> cases hx : X i ω <;> cases hb : b i <;>
      have := hall i hi <;> simp_all
  have hR : ∀ i ∈ S,
      probEvent D (fun ω => (!X i ω) = b i) = probEvent D (fun ω => X i ω = !b i) := by
    intro i _
    unfold probEvent
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases X i ω <;> cases b i <;> simp
  have heq : probEvent D (fun ω => ∀ i ∈ S, (!X i ω) = b i) =
      probEvent D (fun ω => ∀ i ∈ S, X i ω = !b i) := by
    unfold probEvent
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : (∀ i ∈ S, (!X i ω) = b i) ↔ (∀ i ∈ S, X i ω = !b i) := by
      constructor <;> intro hall i hi <;> have := hall i hi <;>
        cases hx : X i ω <;> cases hb : b i <;> simp_all
    simp [hiff]
  rw [heq, h1]
  exact (Finset.prod_congr rfl hR).symm

/-- **`(k, ε)`-Almost `k`-Wise Independence (`AlmostKWiseIndep`):**
For every subset `S ⊆ Fin n` of size at most `k`,
`|𝔼[∏_{i ∈ S} X_i] - ∏_{i ∈ S} 𝔼[X_i]| ≤ ε`. -/
def AlmostKWiseIndep {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) (k : Nat) (ε : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ k →
    |expect D (subsetProd X S) - ∏ i ∈ S, expect D (fun ω => boolInd (X i ω))| ≤ ε

/-- Exact `k`-wise independence is `(k, 0)`-almost `k`-wise independence. -/
theorem kWiseIndep_implies_almostKWise {n : Nat} {Ω : Type*} [Fintype Ω]
    {D : ProbDist Ω} {X : Fin n → Ω → Bool} {k : Nat}
    (h : KWiseIndep D X k) : AlmostKWiseIndep D X k 0 := by
  intro S hS
  rw [h S hS, sub_self, abs_zero]

/-- Signed Fourier character `(-1)^{∑_{i ∈ S} X_i(ω)} = ∏_{i ∈ S} (2 * X_i(ω) - 1)` for `X_i ∈ {0,1}`:
takes value `-1` on `false` (`0`) and `+1` on `true` (`1`), so the parity bias of `S` equals
`𝔼[∏_{i ∈ S} signedChar (X i)]`. -/
def signedChar (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Exact identity relating `boolInd b` and `signedChar b`: `boolInd b = (1 + signedChar b) / 2`. -/
theorem boolInd_eq_half_one_add_signedChar (b : Bool) :
    boolInd b = (1 + signedChar b) / 2 := by
  cases b <;> norm_num [boolInd, signedChar]

/-- **`ε`-Biased Distribution (`IsEpsBiased`):**
For every nonempty subset `T ⊆ Fin n`, the Fourier parity character
`χ_T(ω) = ∏_{i ∈ T} signedChar (X i ω)` has expectation bounded in absolute value by `ε`.
(For `T = ∅`, `∏_{i ∈ ∅} = 1`.) -/
def IsEpsBiased {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) (ε : ℝ) : Prop :=
  ∀ T : Finset (Fin n), T.Nonempty →
    |expect D (fun ω => ∏ i ∈ T, signedChar (X i ω))| ≤ ε

/-- **`k`-Local `ε`-Biased Distribution (`IsKWiseEpsBiased`):**
Every nonempty subset `T ⊆ Fin n` of size `1 ≤ |T| ≤ k` has parity bias at most `ε`. -/
def IsKWiseEpsBiased {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) (k : Nat) (ε : ℝ) : Prop :=
  ∀ T : Finset (Fin n), T.Nonempty → T.card ≤ k →
    |expect D (fun ω => ∏ i ∈ T, signedChar (X i ω))| ≤ ε

/-- Global `ε`-bias implies `k`-local `ε`-bias for every `k`. -/
theorem isEpsBiased_implies_kWiseEpsBiased {n : Nat} {Ω : Type*} [Fintype Ω]
    {D : ProbDist Ω} {X : Fin n → Ω → Bool} {ε : ℝ}
    (h : IsEpsBiased D X ε) (k : Nat) : IsKWiseEpsBiased D X k ε :=
  fun T hne _ => h T hne

/-- **Exact Fourier Expansion of a Boolean Subset Product:**
For every `S ⊆ Fin n` and every `ω`,
`∏_{i ∈ S} boolInd (X i ω) = (1 / 2)^|S| * ∑_{T ⊆ S} ∏_{i ∈ T} signedChar (X i ω)`. -/
theorem subsetProd_fourier_expansion {n : Nat} {Ω : Type*}
    (X : Fin n → Ω → Bool) (S : Finset (Fin n)) (ω : Ω) :
    subsetProd X S ω =
      ((1 : ℝ) / 2) ^ S.card * ∑ T ∈ S.powerset, ∏ i ∈ T, signedChar (X i ω) := by
  unfold subsetProd
  have hrew : ∏ i ∈ S, boolInd (X i ω) = ∏ i ∈ S, ((1 / 2 : ℝ) * (signedChar (X i ω) + 1)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [boolInd_eq_half_one_add_signedChar]
    ring
  rw [hrew, Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  have h := Finset.prod_add (fun i : Fin n => signedChar (X i ω)) (fun _ : Fin n => (1 : ℝ)) S
  simpa [Finset.prod_const_one] using h

/-- **Vazirani / Naor–Naor / IK10 Fourier-to-Subset-Product Lemma:**
If `X` is `k`-local `ε`-biased (`0 ≤ ε`), then for every subset `S ⊆ Fin n` of size `|S| ≤ k`,
`|𝔼[∏_{i ∈ S} X_i] - (1/2)^|S|| ≤ ε` (in fact `≤ (1 - 2^{-|S|}) * ε ≤ ε`). -/
theorem kWiseEpsBiased_subsetProd_abs_sub_le {n : Nat} {Ω : Type*} [Fintype Ω]
    {D : ProbDist Ω} {X : Fin n → Ω → Bool} {k : Nat} {ε : ℝ}
    (hε : 0 ≤ ε) (hBias : IsKWiseEpsBiased D X k ε)
    {S : Finset (Fin n)} (hS : S.card ≤ k) :
    |expect D (subsetProd X S) - ((1 : ℝ) / 2) ^ S.card| ≤ ε := by
  have hfun : subsetProd X S =
      fun ω => ((1 : ℝ) / 2) ^ S.card * ∑ T ∈ S.powerset, ∏ i ∈ T, signedChar (X i ω) := by
    funext ω
    exact subsetProd_fourier_expansion X S ω
  rw [hfun, expect_const_mul, expect_sum]
  have hsplit :
      (∑ T ∈ S.powerset, expect D (fun ω => ∏ i ∈ T, signedChar (X i ω))) =
        1 + ∑ T ∈ S.powerset.erase ∅, expect D (fun ω => ∏ i ∈ T, signedChar (X i ω)) := by
    have hmem : (∅ : Finset (Fin n)) ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset S)
    rw [← Finset.add_sum_erase S.powerset _ hmem]
    simp [expect_const]
  rw [hsplit]
  have hsub :
      ((1 : ℝ) / 2) ^ S.card *
          (1 + ∑ T ∈ S.powerset.erase ∅, expect D (fun ω => ∏ i ∈ T, signedChar (X i ω))) -
        ((1 : ℝ) / 2) ^ S.card =
      ((1 : ℝ) / 2) ^ S.card *
        ∑ T ∈ S.powerset.erase ∅, expect D (fun ω => ∏ i ∈ T, signedChar (X i ω)) := by
    ring
  rw [hsub, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) S.card)]
  have hsum_le :
      |∑ T ∈ S.powerset.erase ∅, expect D (fun ω => ∏ i ∈ T, signedChar (X i ω))| ≤
        ((S.powerset.erase ∅).card : ℝ) * ε := by
    calc
      |∑ T ∈ S.powerset.erase ∅, expect D (fun ω => ∏ i ∈ T, signedChar (X i ω))|
          ≤ ∑ T ∈ S.powerset.erase ∅, |expect D (fun ω => ∏ i ∈ T, signedChar (X i ω))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T ∈ S.powerset.erase ∅, ε := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hne : T ≠ ∅ := (Finset.mem_erase.mp hT).1
            have hsubS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2
            exact hBias T (Finset.nonempty_iff_ne_empty.mpr hne)
              (le_trans (Finset.card_le_card hsubS) hS)
      _ = ((S.powerset.erase ∅).card : ℝ) * ε := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((S.powerset.erase ∅).card : ℝ) ≤ (2 : ℝ) ^ S.card := by
    have hnat : (S.powerset.erase ∅).card ≤ 2 ^ S.card := by
      calc
        (S.powerset.erase ∅).card ≤ S.powerset.card := Finset.card_erase_le
        _ = 2 ^ S.card := Finset.card_powerset S
    exact_mod_cast hnat
  calc
    ((1 : ℝ) / 2) ^ S.card *
        |∑ T ∈ S.powerset.erase ∅, expect D (fun ω => ∏ i ∈ T, signedChar (X i ω))|
        ≤ ((1 : ℝ) / 2) ^ S.card * (((S.powerset.erase ∅).card : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (by norm_num) S.card)
    _ ≤ ((1 : ℝ) / 2) ^ S.card * ((2 : ℝ) ^ S.card * ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hε)
            (pow_nonneg (by norm_num) S.card)
    _ = (((1 : ℝ) / 2) * 2) ^ S.card * ε := by rw [← mul_assoc, ← mul_pow]
    _ = ε := by norm_num

/-- Every `k`-local `ε`-biased distribution satisfies `HasKSubsetProdBound D X k (1/2) ε`. -/
theorem kWiseEpsBiased_hasKSubsetProdBound {n : Nat} {Ω : Type*} [Fintype Ω]
    {D : ProbDist Ω} {X : Fin n → Ω → Bool} {k : Nat} {ε : ℝ}
    (hε : 0 ≤ ε) (hBias : IsKWiseEpsBiased D X k ε) :
    HasKSubsetProdBound D X k (1 / 2) ε := by
  intro S hS
  have habs := kWiseEpsBiased_subsetProd_abs_sub_le hε hBias (le_of_eq hS)
  rw [hS] at habs
  linarith [(abs_le.mp habs).2]

/-- Every global `ε`-biased distribution satisfies `HasKSubsetProdBound D X k (1/2) ε` for all `k`. -/
theorem epsBiased_hasKSubsetProdBound {n : Nat} {Ω : Type*} [Fintype Ω]
    {D : ProbDist Ω} {X : Fin n → Ω → Bool} {ε : ℝ}
    (hε : 0 ≤ ε) (hBias : IsEpsBiased D X ε) (k : Nat) :
    HasKSubsetProdBound D X k (1 / 2) ε :=
  kWiseEpsBiased_hasKSubsetProdBound hε (isEpsBiased_implies_kWiseEpsBiased hBias k)

end KWiseAndEpsBiased

/-! ## Section 2: `k`-Wise, `(k, ε)`-Almost `k`-Wise, & `ε`-Biased Concentration Bounds -/

section KWiseConcentration

private theorem prod_le_pow_of_nonneg {ι : Type*} (S : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ f i) (hle : ∀ i ∈ S, f i ≤ c) :
    (∏ i ∈ S, f i) ≤ c ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have ha0 := h0 a (Finset.mem_insert_self a s)
      have hale := hle a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have hsle : (∏ i ∈ s, f i) ≤ c ^ s.card :=
        ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
           (fun i hi => hle i (Finset.mem_insert_of_mem hi))
      have hc0 : 0 ≤ c := le_trans ha0 hale
      exact mul_le_mul hale hsle hs0 hc0

/-- **Bridge from `(k, ε)`-Almost `k`-Wise Independence to `HasKSubsetProdBound`:**
If `AlmostKWiseIndep D X k ε` and every marginal satisfies `Pr[X_i = true] ≤ δ` (`0 ≤ δ`), then
`HasKSubsetProdBound D X k δ ε`. -/
theorem almostKWise_hasKSubsetProdBound {n : Nat} {Ω : Type*} [Fintype Ω]
    {D : ProbDist Ω} {X : Fin n → Ω → Bool} {k : Nat} {δ ε : ℝ}
    (_hδ : 0 ≤ δ)
    (hMarg : ∀ i : Fin n, probEvent D (fun ω => X i ω = true) ≤ δ)
    (hIndep : AlmostKWiseIndep D X k ε) :
    HasKSubsetProdBound D X k δ ε := by
  intro S hS
  have habs := hIndep S (le_of_eq hS)
  have hprod_le : (∏ i ∈ S, expect D (fun ω => boolInd (X i ω))) ≤ δ ^ k := by
    rw [← hS]
    refine prod_le_pow_of_nonneg S (fun i => expect D (fun ω => boolInd (X i ω))) δ
      (fun i _ => by rw [expect_boolInd]; exact probEvent_nonneg D _)
      (fun i _ => by rw [expect_boolInd]; exact hMarg i)
  linarith [(abs_le.mp habs).2]

/-- **IK10 / Bellare–Rompel / Schmidt–Siegel–Srinivasan Exact `k`-Wise Tail Bound:**
For any `k`-wise independent indicators `X_1, ..., X_n` with `Pr[X_i = 1] ≤ δ` (`0 ≤ δ`) and
`k ≤ m`, `Pr[hitCount X ≥ m] ≤ (choose n k / choose m k) * δ^k`. -/
theorem ik10_kWise_tail_bound {n m k : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ : ℝ}
    (hδ : 0 ≤ δ) (hkm : k ≤ m)
    (hMarg : ∀ i : Fin n, probEvent D (fun ω => X i ω = true) ≤ δ)
    (hIndep : KWiseIndep D X k) :
    probEvent D (fun ω => m ≤ hitCount X ω) ≤
      ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * δ ^ k := by
  have hBound : HasKSubsetProdBound D X k δ 0 :=
    almostKWise_hasKSubsetProdBound hδ hMarg (kWiseIndep_implies_almostKWise hIndep)
  exact ik10_kSubset_tail_bound D X hkm hBound

/-- **IK10 Exponential `2^(-k)` Tail Bound for `k`-Wise Independence:**
If `X_1, ..., X_n` are `k`-wise independent (`1 ≤ k`) with marginals `≤ δ` (`0 ≤ δ`), and
`m ≤ n` satisfies `2 * (n : ℝ) * δ + (k : ℝ) ≤ (m : ℝ)` (so `((n - k + 1) * δ) / (m - k + 1) ≤ 1/2`,
for instance when `γ > 2 δ` and `k ≤ ⌊(γ - 2 δ) n⌋`), then
`Pr[hitCount X ≥ m] ≤ (1 / 2) ^ k`. -/
theorem ik10_kWise_exp_two_tail {n m k : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ : ℝ}
    (hδ : 0 ≤ δ) (hk : 1 ≤ k) (hmn : m ≤ n)
    (hgap : 2 * (n : ℝ) * δ + (k : ℝ) ≤ (m : ℝ))
    (hMarg : ∀ i : Fin n, probEvent D (fun ω => X i ω = true) ≤ δ)
    (hIndep : KWiseIndep D X k) :
    probEvent D (fun ω => m ≤ hitCount X ω) ≤ ((1 : ℝ) / 2) ^ k := by
  have hkm : k ≤ m := by
    have hnn : 0 ≤ 2 * (n : ℝ) * δ := by positivity
    have hkr : (k : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast hkr
  have hBound : HasKSubsetProdBound D X k δ 0 :=
    almostKWise_hasKSubsetProdBound hδ hMarg (kWiseIndep_implies_almostKWise hIndep)
  have hratio := ik10_kSubset_ratio_bound D X hδ hk hkm hmn hBound
  have hden_pos : (0 : ℝ) < ((m - k + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < m - k + 1)
  have hbase_le :
      (((n - k + 1 : Nat) : ℝ) * δ / ((m - k + 1 : Nat) : ℝ)) ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : ((n - k + 1 : Nat) : ℝ) ≤ (n : ℝ) := by
      have : n - k + 1 ≤ n := by omega
      exact_mod_cast this
    have h2 : (m : ℝ) - (k : ℝ) + 1 = ((m - k + 1 : Nat) : ℝ) := by
      have : m - k + k = m := Nat.sub_add_cancel hkm
      have hcast : ((m - k : Nat) : ℝ) + (k : ℝ) = (m : ℝ) := by exact_mod_cast this
      push_cast
      linarith
    have hmul : ((n - k + 1 : Nat) : ℝ) * δ * 2 ≤ (n : ℝ) * δ * 2 := by
      nlinarith
    linarith
  have hbase_nn : 0 ≤ (((n - k + 1 : Nat) : ℝ) * δ / ((m - k + 1 : Nat) : ℝ)) := by
    positivity
  exact le_trans hratio (pow_le_pow_left₀ hbase_nn hbase_le k)

/-- **IK10 General `k`-Wise Moment-Ratio Decay (`(2 n δ / m)^k`):**
Under `KWiseIndep D X k` (`1 ≤ k`), marginals `≤ δ` (`0 ≤ δ`), `m ≤ n`, and `2 * k ≤ m + 2`,
`Pr[hitCount X ≥ m] ≤ (2 * n * δ / m)^k`. -/
theorem ik10_kWise_ratio_exp_tail {n m k : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ : ℝ}
    (hδ : 0 ≤ δ) (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) (h2k : 2 * k ≤ m + 2)
    (hMarg : ∀ i : Fin n, probEvent D (fun ω => X i ω = true) ≤ δ)
    (hIndep : KWiseIndep D X k) :
    probEvent D (fun ω => m ≤ hitCount X ω) ≤ (2 * (n : ℝ) * δ / (m : ℝ)) ^ k := by
  have hBound : HasKSubsetProdBound D X k δ 0 :=
    almostKWise_hasKSubsetProdBound hδ hMarg (kWiseIndep_implies_almostKWise hIndep)
  have hratio := ik10_kSubset_ratio_bound D X hδ hk hkm hmn hBound
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hden_pos : (0 : ℝ) < ((m - k + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < m - k + 1)
  have hbase_le :
      (((n - k + 1 : Nat) : ℝ) * δ / ((m - k + 1 : Nat) : ℝ)) ≤ 2 * (n : ℝ) * δ / (m : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have h1 : ((n - k + 1 : Nat) : ℝ) ≤ (n : ℝ) := by
      have : n - k + 1 ≤ n := by omega
      exact_mod_cast this
    have h2 : (m : ℝ) ≤ 2 * ((m - k + 1 : Nat) : ℝ) := by
      have : m ≤ 2 * (m - k + 1) := by omega
      exact_mod_cast this
    have hnd_nn : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ
    have hnk_le : ((n - k + 1 : Nat) : ℝ) * δ ≤ (n : ℝ) * δ :=
      mul_le_mul_of_nonneg_right h1 hδ
    calc
      ((n - k + 1 : Nat) : ℝ) * δ * (m : ℝ)
          ≤ ((n : ℝ) * δ) * (2 * ((m - k + 1 : Nat) : ℝ)) :=
            mul_le_mul hnk_le h2 (le_of_lt hm_pos) hnd_nn
      _ = 2 * (n : ℝ) * δ * ((m - k + 1 : Nat) : ℝ) := by ring
  have hbase_nn : 0 ≤ (((n - k + 1 : Nat) : ℝ) * δ / ((m - k + 1 : Nat) : ℝ)) := by positivity
  exact le_trans hratio (pow_le_pow_left₀ hbase_nn hbase_le k)

/-- **IK10 `(k, ε)`-Almost `k`-Wise Tail Bound with Explicit Additive Error:**
If `AlmostKWiseIndep D X k ε`, `∀ i, Pr[X_i = 1] ≤ δ`, and `k ≤ m`, then
`Pr[hitCount X ≥ m] ≤ (choose n k / choose m k) * δ^k + ε * (choose n k / choose m k)`. -/
theorem ik10_almostKWise_tail_bound {n m k : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hkm : k ≤ m)
    (hMarg : ∀ i : Fin n, probEvent D (fun ω => X i ω = true) ≤ δ)
    (hIndep : AlmostKWiseIndep D X k ε) :
    probEvent D (fun ω => m ≤ hitCount X ω) ≤
      ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * δ ^ k +
        ε * ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) := by
  have hBound := almostKWise_hasKSubsetProdBound hδ hMarg hIndep
  have h := ik10_kSubset_tail_bound_additive D X hkm hBound
  linarith

/-- **IK10 `ε`-Biased Space Concentration Bound:**
For any `k`-local `ε`-biased distribution (`0 ≤ ε`) and `k ≤ m`,
`Pr[hitCount X ≥ m] ≤ (choose n k / choose m k) * ((1 / 2)^k + ε)`. -/
theorem ik10_epsBiased_tail_bound {n m k : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {ε : ℝ}
    (hε : 0 ≤ ε) (hkm : k ≤ m)
    (hBias : IsKWiseEpsBiased D X k ε) :
    probEvent D (fun ω => m ≤ hitCount X ω) ≤
      ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * (((1 : ℝ) / 2) ^ k + ε) :=
  ik10_kSubset_tail_bound_additive D X hkm (kWiseEpsBiased_hasKSubsetProdBound hε hBias)

/-- **IK10 Derandomized `ε`-Biased Concentration with `O(log n + k)`-Bit Seed Budget:**
If `G : (Fin s → Bool) → (Fin n → Bool)` generates a `k`-local `ε`-biased distribution over
`Fin n → Bool` with `0 ≤ ε ≤ (1 / 2)^k`, `1 ≤ k ≤ m ≤ n`, and `2 * (n - k + 1) ≤ 3 * (m - k + 1)`
(e.g., `m ≥ (3 / 4) n` and `k ≤ n / 4`), then `G` guarantees
`Pr_{z ← U_s}[hitCount (G z) ≥ m] ≤ 2 * (3 / 4)^k`. -/
theorem ik10_derandomized_epsBiased_concentration {s n m k : Nat}
    (G : (Fin s → Bool) → (Fin n → Bool)) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_le : ε ≤ ((1 : ℝ) / 2) ^ k)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n)
    (hgap : 2 * (n - k + 1) ≤ 3 * (m - k + 1))
    (hBias : IsKWiseEpsBiased (unifProbDist (Fin s → Bool)) (fun i z => G z i) k ε) :
    probEvent (unifProbDist (Fin s → Bool)) (fun z => m ≤ hitCount (fun i w => G w i) z) ≤
      2 * ((3 : ℝ) / 4) ^ k := by
  have htail := ik10_epsBiased_tail_bound (unifProbDist (Fin s → Bool)) (fun i z => G z i)
    hε0 hkm hBias
  have hchoose := choose_div_choose_le_sharp_pow hk hkm hmn
  have hden_pos : (0 : ℝ) < ((m - k + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < m - k + 1)
  have hratio_le : (((n - k + 1 : Nat) : ℝ) / ((m - k + 1 : Nat) : ℝ)) ≤ (3 : ℝ) / 2 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
    have hgap' : (n - k + 1) * 2 ≤ 3 * (m - k + 1) := by omega
    exact_mod_cast hgap'
  have hchoose_le : (Nat.choose n k : ℝ) / (Nat.choose m k : ℝ) ≤ ((3 : ℝ) / 2) ^ k :=
    le_trans hchoose (pow_le_pow_left₀ (by positivity) hratio_le k)
  have hsum_le : ((1 : ℝ) / 2) ^ k + ε ≤ 2 * ((1 : ℝ) / 2) ^ k := by linarith
  have hpos_sum : 0 ≤ ((1 : ℝ) / 2) ^ k + ε := by positivity
  calc
    probEvent (unifProbDist (Fin s → Bool)) (fun z => m ≤ hitCount (fun i w => G w i) z)
        ≤ ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * (((1 : ℝ) / 2) ^ k + ε) := htail
    _ ≤ ((3 : ℝ) / 2) ^ k * (2 * ((1 : ℝ) / 2) ^ k) :=
          mul_le_mul hchoose_le hsum_le hpos_sum (by positivity)
    _ = 2 * (((3 : ℝ) / 2) * ((1 : ℝ) / 2)) ^ k := by rw [mul_pow]; ring
    _ = 2 * ((3 : ℝ) / 4) ^ k := by norm_num

/-- **Symmetric Lower-Tail `k`-Wise Concentration Bound:**
If `X_1, ..., X_n` satisfy full Boolean `k`-wise independence (`KWiseIndepBool D X k`) with
`∀ i, δ ≤ Pr[X_i = 1]` (`δ ≤ 1`) and `k ≤ n - m`, then
`Pr[hitCount X ≤ m] ≤ (choose n k / choose (n - m) k) * (1 - δ)^k`. -/
theorem ik10_kWise_lower_tail_bound {n m k : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ : ℝ}
    (hδ1 : δ ≤ 1) (hkm : k ≤ n - m)
    (hMarg : ∀ i : Fin n, δ ≤ probEvent D (fun ω => X i ω = true))
    (hIndep : KWiseIndepBool D X k) :
    probEvent D (fun ω => hitCount X ω ≤ m) ≤
      ((Nat.choose n k : ℝ) / (Nat.choose (n - m) k : ℝ)) * (1 - δ) ^ k := by
  have hIndepNot : KWiseIndep D (fun i ω => !X i ω) k :=
    kWiseIndepBool_implies_kWiseIndep (kWiseIndepBool_not hIndep)
  have hMargNot : ∀ i : Fin n, probEvent D (fun ω => (!X i ω) = true) ≤ 1 - δ := by
    intro i
    have hnot : probEvent D (fun ω => (!X i ω) = true) =
        probEvent D (fun ω => ¬ (X i ω = true)) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases X i ω <;> simp
    rw [hnot, probEvent_not]
    linarith [hMarg i]
  have hmono : probEvent D (fun ω => hitCount X ω ≤ m) ≤
      probEvent D (fun ω => n - m ≤ hitCount (fun i ω => !X i ω) ω) := by
    refine probEvent_mono D fun ω hω => ?_
    have hsum := hitCount_not X ω
    omega
  exact le_trans hmono
    (ik10_kWise_tail_bound D (fun i ω => !X i ω) (by linarith) hkm hMargNot hIndepNot)

end KWiseConcentration

/-! ## Section 3: Negative Correlation & Hypergeometric (Sampling Without Replacement) -/

section NegCorrAndHypergeometric

/-- **Upper Negative Correlation (`IsNegativelyCorrelated`):**
For every subset `S ⊆ Fin n`, `𝔼[∏_{i ∈ S} X_i] ≤ ∏_{i ∈ S} 𝔼[X_i]`. -/
def IsNegativelyCorrelated {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) : Prop :=
  ∀ S : Finset (Fin n),
    expect D (subsetProd X S) ≤ ∏ i ∈ S, expect D (fun ω => boolInd (X i ω))

/-- **Two-Sided Negative Correlation (`IsTwoSidedNegativelyCorrelated`):**
Both `X` and its complement `!X` are negatively correlated (a standard property satisfied by
independent variables, hypergeometric sampling without replacement, and permutation distributions). -/
def IsTwoSidedNegativelyCorrelated {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) : Prop :=
  IsNegativelyCorrelated D X ∧ IsNegativelyCorrelated D (fun i ω => !X i ω)

/-- Negatively correlated indicators with marginals `≤ δ` immediately satisfy
`HasAllSubsetProdBound D X δ`. -/
theorem negCorr_hasAllSubsetProdBound {n : Nat} {Ω : Type*} [Fintype Ω]
    {D : ProbDist Ω} {X : Fin n → Ω → Bool} {δ : ℝ}
    (hMarg : ∀ i : Fin n, probEvent D (fun ω => X i ω = true) ≤ δ)
    (hNeg : IsNegativelyCorrelated D X) :
    HasAllSubsetProdBound D X δ := by
  intro S
  have hprod_le : (∏ i ∈ S, expect D (fun ω => boolInd (X i ω))) ≤ δ ^ S.card :=
    prod_le_pow_of_nonneg S (fun i => expect D (fun ω => boolInd (X i ω))) δ
      (fun i _ => by rw [expect_boolInd]; exact probEvent_nonneg D _)
      (fun i _ => by rw [expect_boolInd]; exact hMarg i)
  exact le_trans (hNeg S) hprod_le

/-- **KL-Divergence Chernoff–Hoeffding Bound for Negatively Correlated Indicators:**
Immediate corollary of `ik10_chernoff_kl_upper` without martingales. -/
theorem ik10_negCorr_chernoff_kl {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {γ δ : ℝ}
    (hδ0 : 0 < δ) (hδγ : δ < γ) (hγ1 : γ < 1)
    (hMarg : ∀ i : Fin n, probEvent D (fun ω => X i ω = true) ≤ δ)
    (hNeg : IsNegativelyCorrelated D X) :
    probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
      Real.exp (-(n : ℝ) * klDiv γ δ) :=
  ik10_chernoff_kl_upper D X hδ0 hδγ hγ1 (negCorr_hasAllSubsetProdBound hMarg hNeg)

/-- **Additive Hoeffding Bound for Negatively Correlated Indicators:** -/
theorem ik10_negCorr_hoeffding {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {γ δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδγ : δ ≤ γ) (hγ1 : γ ≤ 1)
    (hMarg : ∀ i : Fin n, probEvent D (fun ω => X i ω = true) ≤ δ)
    (hNeg : IsNegativelyCorrelated D X) :
    probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
      Real.exp (-2 * (γ - δ) ^ 2 * (n : ℝ)) :=
  ik10_hoeffding_upper D X hδ0 hδγ hγ1 (negCorr_hasAllSubsetProdBound hMarg hNeg)

/-- **Multiplicative Chernoff Bound for Negatively Correlated Indicators:** -/
theorem ik10_negCorr_chernoff_mult {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hMarg : ∀ i : Fin n, probEvent D (fun ω => X i ω = true) ≤ δ)
    (hNeg : IsNegativelyCorrelated D X) :
    probEvent D (fun ω => (1 + ε) * δ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
      Real.exp (-(ε ^ 2 * δ * (n : ℝ)) / 3) :=
  ik10_chernoff_mult_upper D X hδ0 hε0 hε1 (negCorr_hasAllSubsetProdBound hMarg hNeg)

/-- **Two-Sided Hoeffding Bound for Two-Sided Negatively Correlated Indicators:** -/
theorem ik10_negCorr_hoeffding_two_sided {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ η : ℝ}
    (hη0 : 0 ≤ η) (hlo : η ≤ δ) (hhi : δ + η ≤ 1)
    (hMarg : ∀ i : Fin n, probEvent D (fun ω => X i ω = true) = δ)
    (hNeg : IsTwoSidedNegativelyCorrelated D X) :
    probEvent D (fun ω => η * (n : ℝ) ≤ |(hitCount X ω : ℝ) - δ * (n : ℝ)|) ≤
      2 * Real.exp (-2 * η ^ 2 * (n : ℝ)) := by
  have hUp := negCorr_hasAllSubsetProdBound (fun i => le_of_eq (hMarg i)) hNeg.1
  have hMargNot : ∀ i : Fin n, probEvent D (fun ω => (!X i ω) = true) ≤ 1 - δ := by
    intro i
    have hnot : probEvent D (fun ω => (!X i ω) = true) =
        probEvent D (fun ω => ¬ (X i ω = true)) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases X i ω <;> simp
    rw [hnot, probEvent_not, hMarg i]
  have hLo := negCorr_hasAllSubsetProdBound hMargNot hNeg.2
  exact ik10_hoeffding_two_sided D X hη0 hlo hhi hUp hLo

/-- **Ordered Sampling-Without-Replacement Space (`HypergeomSample N n`):**
All injective sequences `Fin n ↪ Fin N` of `n` distinct draws from a population of size `N`.
Uniform distribution over `HypergeomSample N n` is the exact distribution of `n` draws without
replacement from `Fin N`. -/
abbrev HypergeomSample (N n : Nat) := Fin n ↪ Fin N

/-- `HypergeomSample N n` is nonempty whenever `n ≤ N`. -/
theorem hypergeomSample_nonempty {N n : Nat} (hnN : n ≤ N) : Nonempty (HypergeomSample N n) :=
  ⟨⟨fun i => ⟨i.1, lt_of_lt_of_le i.isLt hnN⟩, fun _ _ h => Fin.ext (by simpa using h)⟩⟩

/-- Indicator of draw `i : Fin n` landing in the marked subpopulation `A ⊆ Fin N`. -/
def hypergeomInd {N n : Nat} (A : Finset (Fin N)) (i : Fin n) (f : HypergeomSample N n) : Bool :=
  decide (f i ∈ A)

/-- Falling-factorial inequality `descFactorial M s * N^s ≤ M^s * descFactorial N s` for `M ≤ N`.
Every factor `(M - j) / (N - j) ≤ M / N` because `M ≤ N`. -/
theorem descFactorial_mul_pow_le {M N s : Nat} (hMN : M ≤ N) :
    Nat.descFactorial M s * N ^ s ≤ M ^ s * Nat.descFactorial N s := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.pow_succ, Nat.pow_succ]
      by_cases hsM : s ≤ M
      · have hstep : (M - s) * N ≤ M * (N - s) := by
          have hsN : s ≤ N := le_trans hsM hMN
          zify [hsM, hsN]
          nlinarith [show (M : Int) ≤ (N : Int) by exact_mod_cast hMN]
        calc
          (M - s) * Nat.descFactorial M s * (N ^ s * N)
              = ((M - s) * N) * (Nat.descFactorial M s * N ^ s) := by ring
          _ ≤ (M * (N - s)) * (M ^ s * Nat.descFactorial N s) :=
              Nat.mul_le_mul hstep ih
          _ = M ^ s * M * ((N - s) * Nat.descFactorial N s) := by ring
      · have h0 : M - s = 0 := by omega
        simp [h0]

/-- **Exact Cardinality of `HypergeomSample N n`:**
`Fintype.card (Fin n ↪ Fin N) = Nat.descFactorial N n`. -/
theorem card_hypergeomSample (N n : Nat) :
    Fintype.card (HypergeomSample N n) = Nat.descFactorial N n := by
  simp [HypergeomSample, Fintype.card_embedding_eq]

/-- **Exact Fiber Count for Sampling Without Replacement (`hypergeom_hit_card`):**
Given `S ⊆ Fin n` and marked set `A ⊆ Fin N`, the number of injective samples `f : Fin n ↪ Fin N`
mapping every `i ∈ S` into `A` equals
`Nat.descFactorial A.card S.card * Nat.descFactorial (N - S.card) (n - S.card)`. -/
theorem hypergeom_hit_card {N n : Nat} (A : Finset (Fin N)) (S : Finset (Fin n)) :
    ((Finset.univ : Finset (HypergeomSample N n)).filter
        (fun f => ∀ i ∈ S, f i ∈ A)).card =
      Nat.descFactorial A.card S.card * Nat.descFactorial (N - S.card) (n - S.card) := by
  classical
  -- Decompose `f : Fin n ↪ Fin N` into its restriction `g : S ↪ A` and its complement
  -- `h : (Finset.univ \ S) ↪ (Finset.univ \ image g)`.
  let hitFinset : Finset (HypergeomSample N n) :=
    Finset.univ.filter fun f => ∀ i ∈ S, f i ∈ A
  let restr : hitFinset → (S ↪ A) := fun f =>
    ⟨fun i => ⟨f.1 i.1, (Finset.mem_filter.mp f.2).2 i.1 i.2⟩,
      fun i₁ i₂ heq => Subtype.ext (f.1.injective (congrArg Subtype.val heq))⟩
  have hfiber : ∀ g : S ↪ A,
      (hitFinset.attach.filter fun f => restr f = g).card =
        Nat.descFactorial (N - S.card) (n - S.card) := by
    intro g
    let imgG : Finset (Fin N) := Finset.univ.image (fun i : S => (g i).1)
    have himgG_card : imgG.card = S.card := by
      have hinj : Function.Injective (fun i : S => (g i).1) :=
        fun i₁ i₂ heq => g.injective (Subtype.ext heq)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    let compDom : Finset (Fin n) := Finset.univ \ S
    let compCod : Finset (Fin N) := Finset.univ \ imgG
    have hcompDom_card : compDom.card = n - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hcompCod_card : compCod.card = N - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ imgG), Finset.card_univ, Fintype.card_fin,
        himgG_card]
    let toComp : { f // f ∈ hitFinset.attach.filter (fun f => restr f = g) } →
        (compDom ↪ compCod) := fun ⟨f, hf⟩ =>
      ⟨fun i => ⟨f.1 i.1, by
          have hrg : restr f = g := (Finset.mem_filter.mp hf).2
          have hiNotS : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
          have hfj : f.1 j.1 = (g j).1 :=
            congrArg (fun (e : S ↪ A) => (e j).1) hrg
          have heq : j.1 = i.1 := f.1.injective (hfj.trans hj)
          exact hiNotS (heq ▸ j.2)⟩,
        fun i₁ i₂ heq => Subtype.ext (f.1.injective (congrArg Subtype.val heq))⟩
    let fromComp : (compDom ↪ compCod) →
        { f // f ∈ hitFinset.attach.filter (fun f => restr f = g) } := fun h =>
      let fn : Fin n → Fin N := fun i =>
        if hi : i ∈ S then (g ⟨i, hi⟩).1 else (h ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
      have hfn_inj : Function.Injective fn := by
        intro i₁ i₂ heq
        dsimp only [fn] at heq
        by_cases h1 : i₁ ∈ S <;> by_cases h2 : i₂ ∈ S
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact congrArg Subtype.val (g.injective (Subtype.ext heq))
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hmem : (h ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, h2⟩⟩).1 ∈ imgG := by
            rw [← heq]
            exact Finset.mem_image.mpr ⟨⟨i₁, h1⟩, Finset.mem_univ _, rfl⟩
          exact False.elim ((Finset.mem_sdiff.mp
            (h ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, h2⟩⟩).2).2 hmem)
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hmem : (h ⟨i₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, h1⟩⟩).1 ∈ imgG := by
            rw [heq]
            exact Finset.mem_image.mpr ⟨⟨i₂, h2⟩, Finset.mem_univ _, rfl⟩
          exact False.elim ((Finset.mem_sdiff.mp
            (h ⟨i₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, h1⟩⟩).2).2 hmem)
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact congrArg Subtype.val (h.injective (Subtype.ext heq))
      let emb : HypergeomSample N n := ⟨fn, hfn_inj⟩
      have hemb_mem : emb ∈ hitFinset := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ emb, fun i hi => ?_⟩
        simp [emb, fn, hi]
      ⟨⟨emb, hemb_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by
        ext ⟨i, hi⟩
        simp [restr, emb, fn, hi]⟩⟩
    have hequiv :
        { f // f ∈ hitFinset.attach.filter (fun f => restr f = g) } ≃ (compDom ↪ compCod) :=
      { toFun := toComp
        invFun := fromComp
        left_inv := fun ⟨⟨f, hf_mem⟩, hf_flt⟩ => by
          apply Subtype.ext
          apply Subtype.ext
          ext i
          have hrg : restr ⟨f, hf_mem⟩ = g := (Finset.mem_filter.mp hf_flt).2
          change (if hi : i ∈ S then (g ⟨i, hi⟩).1 else f i).1 = (f i).1
          by_cases hi : i ∈ S
          · have hfj : f i = (g ⟨i, hi⟩).1 :=
              congrArg (fun (e : S ↪ A) => (e ⟨i, hi⟩).1) hrg
            simp [hi, hfj]
          · simp [hi]
        right_inv := fun h => by
          ext ⟨i, hi⟩
          have hiNotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
          change (if hmem : i ∈ S then (g ⟨i, hmem⟩).1
            else (h ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hmem⟩⟩).1).1 = (h ⟨i, hi⟩).1.1
          simp [hiNotS] }
    have hcard_eq :
        (hitFinset.attach.filter fun f => restr f = g).card = Fintype.card (compDom ↪ compCod) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr hequiv
    rw [hcard_eq, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
      hcompCod_card, hcompDom_card]
  have hsum :
      hitFinset.card =
        ∑ g : S ↪ A, (hitFinset.attach.filter fun f => restr f = g).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := restr)
      (s := hitFinset.attach) (t := (Finset.univ : Finset (S ↪ A)))
      (fun _ _ => Finset.mem_univ _)
    simpa [Finset.card_attach] using h
  rw [show ((Finset.univ : Finset (HypergeomSample N n)).filter
        (fun f => ∀ i ∈ S, f i ∈ A)).card = hitFinset.card from rfl]
  rw [hsum]
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_embedding_eq,
    Fintype.card_coe, Fintype.card_coe]

private theorem descFactorial_add_split (N a b : Nat) :
    Nat.descFactorial N (a + b) = Nat.descFactorial N a * Nat.descFactorial (N - a) b := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih, Nat.sub_sub]
      ring

/-- Uniform probability distribution over `HypergeomSample N n` when `n ≤ N`. -/
noncomputable def hypergeomDist {N n : Nat} (hnN : n ≤ N) : ProbDist (HypergeomSample N n) :=
  letI : Nonempty (HypergeomSample N n) := hypergeomSample_nonempty hnN
  unifProbDist (HypergeomSample N n)

/-- **Exact Falling-Factorial Subset-Product Formula for Sampling Without Replacement:**
For `n ≤ N`, `A ⊆ Fin N`, and `S ⊆ Fin n`, under the uniform distribution on
`HypergeomSample N n`,
`𝔼[∏_{i ∈ S} hypergeomInd A i] = Nat.descFactorial A.card S.card / Nat.descFactorial N S.card`. -/
theorem hypergeom_subsetProd_eq_descFactorial_div {N n : Nat} (hnN : n ≤ N)
    (A : Finset (Fin N)) (S : Finset (Fin n)) :
    expect (hypergeomDist hnN) (subsetProd (hypergeomInd A) S) =
      (Nat.descFactorial A.card S.card : ℝ) / (Nat.descFactorial N S.card : ℝ) := by
  rw [expect_subsetProd_eq_prob]
  unfold probEvent hypergeomDist unifProbDist
  dsimp only
  have hrew :
      (∑ f : HypergeomSample N n,
        if ∀ i ∈ S, hypergeomInd A i f = true then ((Fintype.card (HypergeomSample N n) : ℝ))⁻¹ else 0) =
      (((Finset.univ : Finset (HypergeomSample N n)).filter
          (fun f => ∀ i ∈ S, f i ∈ A)).card : ℝ) / (Fintype.card (HypergeomSample N n) : ℝ) := by
    have hiff : ∀ f : HypergeomSample N n,
        (∀ i ∈ S, hypergeomInd A i f = true) ↔ (∀ i ∈ S, f i ∈ A) := by
      intro f
      simp [hypergeomInd]
    simp_rw [hiff]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hrew, hypergeom_hit_card, card_hypergeomSample]
  have hS_le_n : S.card ≤ n := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := by simp
  have hsplit : Nat.descFactorial N n =
      Nat.descFactorial N S.card * Nat.descFactorial (N - S.card) (n - S.card) := by
    have h := descFactorial_add_split N S.card (n - S.card)
    rw [Nat.add_sub_of_le hS_le_n] at h
    exact h
  have htail_pos : 0 < Nat.descFactorial (N - S.card) (n - S.card) :=
    Nat.descFactorial_pos.mpr (by omega)
  have htail_ne : (Nat.descFactorial (N - S.card) (n - S.card) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt htail_pos)
  rw [hsplit]
  push_cast
  field_simp [htail_ne]

/-- **Exact Marginal Probability of Sampling Without Replacement:**
For every draw index `i : Fin n` (`n ≤ N`, `1 ≤ N`), `Pr[f i ∈ A] = A.card / N`. -/
theorem hypergeom_marginal_eq {N n : Nat} (hnN : n ≤ N) (A : Finset (Fin N)) (i : Fin n) :
    probEvent (hypergeomDist hnN) (fun f => hypergeomInd A i f = true) =
      (A.card : ℝ) / (N : ℝ) := by
  have h := hypergeom_subsetProd_eq_descFactorial_div hnN A ({i} : Finset (Fin n))
  rw [expect_subsetProd_eq_prob] at h
  have hL : probEvent (hypergeomDist hnN)
      (fun f => ∀ j ∈ ({i} : Finset (Fin n)), hypergeomInd A j f = true) =
      probEvent (hypergeomDist hnN) (fun f => hypergeomInd A i f = true) := by
    unfold probEvent
    refine Finset.sum_congr rfl fun f _ => by simp
  rw [hL] at h
  simpa using h

/-- **Sampling Without Replacement is Negatively Correlated:**
Under the uniform distribution on `HypergeomSample N n` (`n ≤ N`, `1 ≤ N`), the indicator
variables `hypergeomInd A i` satisfy `IsNegativelyCorrelated`. -/
theorem hypergeom_isNegativelyCorrelated {N n : Nat} (hN : 1 ≤ N) (hnN : n ≤ N)
    (A : Finset (Fin N)) :
    IsNegativelyCorrelated (hypergeomDist hnN) (hypergeomInd A) := by
  intro S
  rw [hypergeom_subsetProd_eq_descFactorial_div hnN A S]
  have hprod :
      (∏ i ∈ S, expect (hypergeomDist hnN) (fun f => boolInd (hypergeomInd A i f))) =
        ((A.card : ℝ) / (N : ℝ)) ^ S.card := by
    have hterm : ∀ i ∈ S,
        expect (hypergeomDist hnN) (fun f => boolInd (hypergeomInd A i f)) =
          (A.card : ℝ) / (N : ℝ) := by
      intro i _
      rw [expect_boolInd]
      exact hypergeom_marginal_eq hnN A i
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
  rw [hprod, div_pow]
  have hS_le_N : S.card ≤ N := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := by simp
      _ ≤ N := hnN
  have hden1 : (0 : ℝ) < (Nat.descFactorial N S.card : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hS_le_N
  have hden2 : (0 : ℝ) < (N : ℝ) ^ S.card := by
    exact pow_pos (by exact_mod_cast hN) S.card
  rw [div_le_div_iff₀ hden1 hden2]
  have hA_le_N : A.card ≤ N := by
    calc
      A.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ A
      _ = N := by simp
  exact_mod_cast descFactorial_mul_pow_le hA_le_N (s := S.card)

/-- **Sampling Without Replacement is Two-Sided Negatively Correlated:**
The complement `!hypergeomInd A i` equals `hypergeomInd (Finset.univ \ A) i`, so both `X` and `!X`
are negatively correlated. -/
theorem hypergeom_isTwoSidedNegativelyCorrelated {N n : Nat} (hN : 1 ≤ N) (hnN : n ≤ N)
    (A : Finset (Fin N)) :
    IsTwoSidedNegativelyCorrelated (hypergeomDist hnN) (hypergeomInd A) := by
  refine ⟨hypergeom_isNegativelyCorrelated hN hnN A, ?_⟩
  have heq : (fun (i : Fin n) (f : HypergeomSample N n) => !hypergeomInd A i f) =
      hypergeomInd (n := n) (Finset.univ \ A) := by
    funext i f
    unfold hypergeomInd
    by_cases h : f i ∈ A <;> simp [h]
  rw [heq]
  exact hypergeom_isNegativelyCorrelated hN hnN (Finset.univ \ A)

/-- **Hypergeometric All-Subset-Product Bound (`HasAllSubsetProdBound`):**
For `1 ≤ N`, `n ≤ N`, and `A ⊆ Fin N`, sampling `n` items without replacement satisfies
`HasAllSubsetProdBound (hypergeomDist hnN) (hypergeomInd A) (A.card / N)`. -/
theorem hypergeom_hasAllSubsetProdBound {N n : Nat} (hN : 1 ≤ N) (hnN : n ≤ N)
    (A : Finset (Fin N)) :
    HasAllSubsetProdBound (hypergeomDist hnN) (hypergeomInd A) ((A.card : ℝ) / (N : ℝ)) :=
  negCorr_hasAllSubsetProdBound (fun i => le_of_eq (hypergeom_marginal_eq hnN A i))
    (hypergeom_isNegativelyCorrelated hN hnN A)

/-- **IK10 KL-Divergence Chernoff–Hoeffding Bound for Hypergeometric Sampling:**
Sampling `n ≤ N` items without replacement from a population `Fin N` with `A.card` marked items
(`0 < A.card < N`, density `δ = A.card / N < γ < 1`) satisfies
`Pr[hitCount ≥ γ * n] ≤ exp(-n * klDiv γ (A.card / N))` without martingales. -/
theorem ik10_hypergeom_chernoff_kl {N n : Nat} (hN : 1 ≤ N) (hnN : n ≤ N)
    (A : Finset (Fin N)) {γ : ℝ}
    (hA_pos : 0 < A.card) (hδγ : (A.card : ℝ) / (N : ℝ) < γ) (hγ1 : γ < 1) :
    probEvent (hypergeomDist hnN)
        (fun f => γ * (n : ℝ) ≤ (hitCount (hypergeomInd A) f : ℝ)) ≤
      Real.exp (-(n : ℝ) * klDiv γ ((A.card : ℝ) / (N : ℝ))) := by
  have hδ0 : 0 < (A.card : ℝ) / (N : ℝ) := div_pos (by exact_mod_cast hA_pos) (by exact_mod_cast hN)
  exact ik10_chernoff_kl_upper (hypergeomDist hnN) (hypergeomInd A)
    hδ0 hδγ hγ1 (hypergeom_hasAllSubsetProdBound hN hnN A)

/-- **IK10 Two-Sided Hoeffding Concentration for Hypergeometric Sampling Without Replacement:**
For `1 ≤ N`, `n ≤ N`, `δ = A.card / N`, and `0 ≤ η` with `η ≤ δ` and `δ + η ≤ 1`,
`Pr[|hitCount - δ * n| ≥ η * n] ≤ 2 * exp(-2 * η^2 * n)`. -/
theorem ik10_hypergeom_hoeffding_two_sided {N n : Nat} (hN : 1 ≤ N) (hnN : n ≤ N)
    (A : Finset (Fin N)) {η : ℝ}
    (hη0 : 0 ≤ η) (hlo : η ≤ (A.card : ℝ) / (N : ℝ)) (hhi : (A.card : ℝ) / (N : ℝ) + η ≤ 1) :
    probEvent (hypergeomDist hnN)
        (fun f => η * (n : ℝ) ≤ |(hitCount (hypergeomInd A) f : ℝ) -
          ((A.card : ℝ) / (N : ℝ)) * (n : ℝ)|) ≤
      2 * Real.exp (-2 * η ^ 2 * (n : ℝ)) :=
  ik10_negCorr_hoeffding_two_sided (hypergeomDist hnN) (hypergeomInd A)
    hη0 hlo hhi (hypergeom_marginal_eq hnN A) (hypergeom_isTwoSidedNegativelyCorrelated hN hnN A)

end NegCorrAndHypergeometric

end PNP.IK10ReadOnceKWiseConcentrationCore
