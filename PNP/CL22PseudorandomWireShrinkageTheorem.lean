/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GR20ComparatorCircuitLowerBoundsCore
import PNP.GR20NechiporukLowerBoundsAndModelsCore
import PNP.Hastad98FormulaShrinkCore

/-!
# Cavalar–Lu (2022) High-Probability Pseudorandom Wire Shrinkage (`Lemma 15` & `Appendix B`)

This module formalizes the complete high-probability pseudorandom wire-shrinkage theorem of
Bruno P. Cavalar and Zhenjian Lu, *Algorithms and Lower Bounds for Comparator Circuits from
Shrinkage* (ITCS 2022, LIPIcs vol. 215, pp. 34:1–34:22,
`https://doi.org/10.4230/LIPIcs.ITCS.2022.34`; Algorithmica 85 (2023), pp. 2441–2465,
`https://doi.org/10.1007/s00453-022-01091-y`), covering `Lemma 15` and `Appendix B` (`Lemmas 21–24`)
with zero black-box probabilistic or generator assumptions:

1. **`K`-Wise Independent Concentration (`Lemmas 21–22`) & `[CL22-E6]` Counterexamples:**
   - `IsKWiseIndepBernoulli`: finite uniform sample spaces with `K`-wise independent `p`-regular
     Boolean indicators.
   - `cl22_lemma21_kwise_weighted_tail`: direct moment-expansion induction proving
     `E[X^K] ≤ (K * (m + μ))^K` and hence `Pr[X ≥ 2 * K * (m + μ)] ≤ 1 / 2^K`.
   - `cl22_lemma22_kwise_binom_tail`: binomial moment bound proving
     `Pr[∑ X_i ≥ h] ≤ (n * p)^h / h!` whenever `h ≤ K`.
   - `cl22_e6_k_lt_h_counterexample` and `cl22_e6_pairwise_indep_violates_lemma22`: witness both
     that `c = 1, ℓ = 4` violates `k ≥ h` (`k = 2 < 3 = h`) and that pairwise-independent affine
     lines over `𝔽₅²` on `n = 3` variables strictly violate `Lemma 22` at `h = 3 > 2`
     (`1 / 25 > 9 / 250`), justifying our independence repair `K_ind = max k h`.
2. **Literal-Wire Complexity `minLitWires`, Repaired `Lemma 23`, & `[CL22-E5]` Counterexample:**
   - `litWireCount`, `minLitWires`, `minLitWires_const`, and `minLitWires_restrict_le`.
   - `cl22_e5_xor2_minLitWires_eq_four`: proves `minLitWires (x₀ ⊕ x₁) = 4` via comparator-gate
     monotonicity (`CompGate.evalList_monotone`), refuting `CL '22` Appendix B's zero-wire
     multiplicative bound `2 ^ (|H| + 1) * 0 = 0 < 4`.
   - `cl22_lemma23_repaired`: inductive `combineSeqComp` proof of
     `minLitWires f ≤ 2 ^ H.card * (max_h minLitWires (f|_h) + H.card)`.
3. **Explicit Polynomial-Hash `K`-Wise Independent Selection & Repaired `Lemma 15` / `Lemma 24`:**
   - `polyHashSelection`: constructive `K`-wise independent `(t / q)`-regular selection generator
     over `𝔽_q` (`seed : Fin K → ZMod q`) proved exact via degree-`< K` polynomial root counting
     (`polyHashSelection_kwise_indep`), eliminating the external `[6, Lemma 18]` dependency.
   - `cl22_lemma15_24_pseudorandom_wire_shrinkage`, `cl22_lemma15_24_averaged_over_beta`, and
     `cl22_lemma15_explicit_polyHash_instantiation`: full high-probability wire-shrinkage theorem
     with both `[CL22-E5]` (additive `+ h`) and `[CL22-E6]` (`K_ind = max k h`) repaired.
-/

set_option autoImplicit false

namespace PNP.CL22PseudorandomWireShrinkageTheorem

open Polynomial
open PNP.GR20ComparatorCircuitLowerBoundsCore
open PNP.GR20NechiporukLowerBoundsAndModelsCore
open PNP.Hastad98FormulaShrinkCore

/-! ## Section 1: `K`-Wise Independent Tail Bounds (`Lemmas 21–22`) & `[CL22-E6]` -/

/-- A finite uniform sample space `Ω` with `n` Boolean indicator variables `X : Ω → Fin n → Bool`
is `K`-wise independent and `p`-regular if `Ω` is nonempty, `0 ≤ p ≤ 1`, and for every subset
`A ⊆ Fin n` with `A.card ≤ K`, the fraction of samples with `∀ i ∈ A, X ω i = true` equals
`p ^ A.card`. -/
def IsKWiseIndepBernoulli {Ω : Type*} [Fintype Ω] {n : Nat} (K : Nat) (p : ℝ)
    (X : Ω → Fin n → Bool) : Prop :=
  0 < Fintype.card Ω ∧
  0 ≤ p ∧ p ≤ 1 ∧
  ∀ A : Finset (Fin n), A.card ≤ K →
    ((Finset.univ.filter fun ω : Ω => ∀ i ∈ A, X ω i = true).card : ℝ) /
      (Fintype.card Ω : ℝ) = p ^ A.card

/-- Real `0 / 1` indicator of a Boolean value (`true ↦ 1`, `false ↦ 0`). -/
def indReal (b : Bool) : ℝ := if b then 1 else 0

/-- Product of `indReal` over a `Finset A` equals `1` iff every `i ∈ A` is `true`, else `0`. -/
private theorem prod_indReal_eq {n : Nat} (v : Fin n → Bool) (A : Finset (Fin n)) :
    ∏ i ∈ A, indReal (v i) = if ∀ i ∈ A, v i = true then 1 else 0 := by
  by_cases h : ∀ i ∈ A, v i = true
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun i hi => ?_
    simp [indReal, h i hi]
  · rw [ite_eq_right h]
    push Not at h
    rcases h with ⟨i0, hi0, hne⟩
    have hf : v i0 = false := by cases hv : v i0 <;> simp_all
    refine Finset.prod_eq_zero hi0 ?_
    simp [indReal, hf]

/-- For a `Fin r → Fin n` tuple `f`, the product `∏ t : Fin r, indReal (v (f t))` collapses by
idempotence to `∏ i ∈ Finset.univ.image f, indReal (v i)`. -/
private theorem prod_indReal_tuple_eq {n r : Nat} (v : Fin n → Bool) (f : Fin r → Fin n) :
    (∏ t : Fin r, indReal (v (f t))) =
      if ∀ i ∈ (Finset.univ.image f), v i = true then 1 else 0 := by
  by_cases h : ∀ i ∈ (Finset.univ.image f), v i = true
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun t _ => ?_
    have ht := h (f t) (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
    simp [indReal, ht]
  · rw [ite_eq_right h]
    push Not at h
    rcases h with ⟨i0, hi0, hne⟩
    rcases Finset.mem_image.mp hi0 with ⟨t0, _, rfl⟩
    have hf : v (f t0) = false := by cases hv : v (f t0) <;> simp_all
    refine Finset.prod_eq_zero (Finset.mem_univ t0) ?_
    simp [indReal, hf]

/-- Pure combinatorial moment recurrence underlying `Lemma 21`:
`M(r) = ∑_{f : Fin r → Fin n} (∏ t, a (f t)) * p ^ (Finset.univ.image f).card` satisfies
`M(r) ≤ (K * (m + μ)) ^ r` for every `r ≤ K` (`1 ≤ K`). -/
private theorem weighted_tuple_moment_le {n K : Nat} (hK : 1 ≤ K) {p m : ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ m) (a : Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ham : ∀ i, a i ≤ m) :
    ∀ r : Nat, r ≤ K →
      (∑ f : Fin r → Fin n, (∏ t : Fin r, a (f t)) * p ^ (Finset.univ.image f).card) ≤
        ((K : ℝ) * (m + p * ∑ i : Fin n, a i)) ^ r := by
  let μ : ℝ := p * ∑ i : Fin n, a i
  have hμ0 : 0 ≤ μ := mul_nonneg hp (Finset.sum_nonneg fun i _ => ha0 i)
  intro r
  induction r with
  | zero =>
    intro _
    simp
  | succ r ih =>
    intro hr
    have hrK : r ≤ K := by omega
    -- Split `Fin (r + 1) → Fin n` into `(Fin r → Fin n) × Fin n` via `Fin.snoc`.
    let e : ((Fin r → Fin n) × Fin n) ≃ (Fin (r + 1) → Fin n) :=
      { toFun := fun q => Fin.snoc q.1 q.2
        invFun := fun f => (Fin.init f, f (Fin.last r))
        left_inv := fun ⟨g, x⟩ => Prod.ext (by funext t; simp [Fin.init]) (by simp)
        right_inv := fun f => Fin.snoc_init_self f }
    have hsplit :
        (∑ f : Fin (r + 1) → Fin n, (∏ t : Fin (r + 1), a (f t)) * p ^ (Finset.univ.image f).card) =
        ∑ g : Fin r → Fin n, (∏ t : Fin r, a (g t)) *
          ∑ x : Fin n, a x * p ^ (insert x (Finset.univ.image g)).card := by
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hprod : (∏ t : Fin (r + 1), a (e (g, x) t)) = (∏ t : Fin r, a (g t)) * a x := by
        rw [Fin.prod_univ_castSucc]
        have h1 : ∀ t : Fin r, e (g, x) t.castSucc = g t := fun t => by simp [e]
        have h2 : e (g, x) (Fin.last r) = x := by simp [e]
        simp_rw [h1, h2]
      have himg : (Finset.univ.image (e (g, x))) = insert x (Finset.univ.image g) := by
        ext u
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨t, rfl⟩
          refine Fin.lastCases ?_ (fun t' => ?_) t
          · left; simp [e]
          · right; exact ⟨t', by simp [e]⟩
        · rintro (rfl | ⟨t', rfl⟩)
          · exact ⟨Fin.last r, by simp [e]⟩
          · exact ⟨t'.castSucc, by simp [e]⟩
      rw [hprod, himg]; ring
    rw [hsplit]
    have hinner : ∀ g : Fin r → Fin n,
        (∑ x : Fin n, a x * p ^ (insert x (Finset.univ.image g)).card) ≤
          ((r : ℝ) * m + μ) * p ^ (Finset.univ.image g).card := by
      intro g
      let A := Finset.univ.image g
      have hA_card : A.card ≤ r := by
        calc A.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
          _ = r := by simp
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ A)]
      have hfiltA : Finset.univ.filter (fun x => x ∈ A) = A := by ext x; simp
      rw [hfiltA]
      have hin : (∑ x ∈ A, a x * p ^ (insert x A).card) ≤ (r : ℝ) * m * p ^ A.card := by
        have h1 : ∀ x ∈ A, a x * p ^ (insert x A).card = a x * p ^ A.card := fun x hx => by
          rw [Finset.insert_eq_of_mem hx]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
        have hsumA : ∑ x ∈ A, a x ≤ (r : ℝ) * m := by
          calc ∑ x ∈ A, a x ≤ ∑ _x ∈ A, m := Finset.sum_le_sum fun x _ => ham x
            _ = (A.card : ℝ) * m := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (r : ℝ) * m := mul_le_mul_of_nonneg_right (by exact_mod_cast hA_card) hm
        exact mul_le_mul_of_nonneg_right hsumA (pow_nonneg hp _)
      have hout : (∑ x ∈ Finset.univ.filter (fun x => x ∉ A), a x * p ^ (insert x A).card) ≤
          μ * p ^ A.card := by
        have h1 : ∀ x ∈ Finset.univ.filter (fun x => x ∉ A),
            a x * p ^ (insert x A).card = (p * a x) * p ^ A.card := by
          intro x hx
          have hnot : x ∉ A := (Finset.mem_filter.mp hx).2
          rw [Finset.card_insert_of_notMem hnot, pow_succ]; ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
        have hsumO : ∑ x ∈ Finset.univ.filter (fun x => x ∉ A), p * a x ≤ μ := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hp
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun x _ _ => ha0 x
        exact mul_le_mul_of_nonneg_right hsumO (pow_nonneg hp _)
      linarith
    have hstep :
        (∑ g : Fin r → Fin n, (∏ t : Fin r, a (g t)) *
            ∑ x : Fin n, a x * p ^ (insert x (Finset.univ.image g)).card) ≤
        ((r : ℝ) * m + μ) *
          (∑ g : Fin r → Fin n, (∏ t : Fin r, a (g t)) * p ^ (Finset.univ.image g).card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ => ?_
      have hprod0 : 0 ≤ ∏ t : Fin r, a (g t) := Finset.prod_nonneg fun t _ => ha0 (g t)
      calc (∏ t : Fin r, a (g t)) * ∑ x : Fin n, a x * p ^ (insert x (Finset.univ.image g)).card
          ≤ (∏ t : Fin r, a (g t)) * (((r : ℝ) * m + μ) * p ^ (Finset.univ.image g).card) :=
            mul_le_mul_of_nonneg_left (hinner g) hprod0
        _ = ((r : ℝ) * m + μ) * ((∏ t : Fin r, a (g t)) * p ^ (Finset.univ.image g).card) := by
            ring
    have hfac : (r : ℝ) * m + μ ≤ (K : ℝ) * (m + μ) := by
      have hr_le : (r : ℝ) ≤ (K : ℝ) := by exact_mod_cast hrK
      have h1_le : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      nlinarith
    have hM0 : 0 ≤ ∑ g : Fin r → Fin n, (∏ t : Fin r, a (g t)) * p ^ (Finset.univ.image g).card :=
      Finset.sum_nonneg fun g _ =>
        mul_nonneg (Finset.prod_nonneg fun t _ => ha0 (g t)) (pow_nonneg hp _)
    have hbase0 : 0 ≤ (K : ℝ) * (m + μ) := mul_nonneg (Nat.cast_nonneg K) (add_nonneg hm hμ0)
    calc (∑ g : Fin r → Fin n, (∏ t : Fin r, a (g t)) *
            ∑ x : Fin n, a x * p ^ (insert x (Finset.univ.image g)).card)
        ≤ ((r : ℝ) * m + μ) *
            (∑ g : Fin r → Fin n, (∏ t : Fin r, a (g t)) * p ^ (Finset.univ.image g).card) := hstep
      _ ≤ ((K : ℝ) * (m + μ)) *
            (∑ g : Fin r → Fin n, (∏ t : Fin r, a (g t)) * p ^ (Finset.univ.image g).card) :=
          mul_le_mul_of_nonneg_right hfac hM0
      _ ≤ ((K : ℝ) * (m + μ)) * ((K : ℝ) * (m + μ)) ^ r :=
          mul_le_mul_of_nonneg_left (ih hrK) hbase0
      _ = ((K : ℝ) * (m + μ)) ^ (r + 1) := by rw [pow_succ']

/-- **Lemma 21 (`CL '22` Appendix B — `K`-Wise Independent Weighted Chernoff-Hoeffding Bound):**
for `K`-wise independent `p`-regular indicators `X_1, ..., X_n` (`1 ≤ K`), nonnegative weights
`0 ≤ a_i ≤ m`, weighted sum `S(ω) = ∑ a_i · 1_{X_i(ω)}`, and `μ = p · ∑ a_i` with `0 < m + μ`:
`Pr[S(ω) ≥ 2 * K * (m + μ)] ≤ 1 / 2 ^ K`. -/
theorem cl22_lemma21_kwise_weighted_tail {Ω : Type*} [Fintype Ω] {n K : Nat}
    (hK : 1 ≤ K) {p m : ℝ} {X : Ω → Fin n → Bool}
    (hX : IsKWiseIndepBernoulli K p X) (a : Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ham : ∀ i, a i ≤ m) (hpos : 0 < m + p * ∑ i : Fin n, a i) :
    let μ : ℝ := p * ∑ i : Fin n, a i
    let S : Ω → ℝ := fun ω => ∑ i : Fin n, a i * indReal (X ω i)
    ((Finset.univ.filter fun ω : Ω => 2 * (K : ℝ) * (m + μ) ≤ S ω).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤ 1 / (2 : ℝ) ^ K := by
  intro μ S
  rcases hX with ⟨hΩpos, hp0, _, hki⟩
  have hΩreal : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hΩpos
  have hm0 : 0 ≤ m := by
    by_cases hn : 0 < n
    · exact le_trans (ha0 ⟨0, hn⟩) (ham ⟨0, hn⟩)
    · have hsum0 : ∑ i : Fin n, a i = 0 := by
        have hempty : (Finset.univ : Finset (Fin n)) = ∅ := by
          ext i; exact absurd i.2 (by omega)
        rw [hempty, Finset.sum_empty]
      rw [hsum0, mul_zero, add_zero] at hpos
      exact le_of_lt hpos
  -- Express `E[S^K]` as the exact tuple sum `M(K)`.
  have hmoment_eq : (∑ ω : Ω, (S ω) ^ K) / (Fintype.card Ω : ℝ) =
      ∑ f : Fin K → Fin n, (∏ t : Fin K, a (f t)) * p ^ (Finset.univ.image f).card := by
    have hexp : ∀ ω : Ω, (S ω) ^ K =
        ∑ f : Fin K → Fin n, (∏ t : Fin K, a (f t)) * (∏ t : Fin K, indReal (X ω (f t))) := by
      intro ω
      dsimp only [S]
      rw [Finset.sum_pow']
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    have hprod_ind : ∀ ω : Ω, (∏ t : Fin K, indReal (X ω (f t))) =
        if ∀ i ∈ Finset.univ.image f, X ω i = true then 1 else 0 :=
      fun ω => prod_indReal_tuple_eq (X ω) f
    simp_rw [hprod_ind]
    have hsum_card : (∑ ω : Ω, (if ∀ i ∈ Finset.univ.image f, X ω i = true then (1 : ℝ) else 0)) =
        ((Finset.univ.filter fun ω : Ω => ∀ i ∈ Finset.univ.image f, X ω i = true).card : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_card]
    have hcard_le : (Finset.univ.image f).card ≤ K := by
      calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
        _ = K := by simp
    exact hki (Finset.univ.image f) hcard_le
  have hmoment_le : (∑ ω : Ω, (S ω) ^ K) / (Fintype.card Ω : ℝ) ≤ ((K : ℝ) * (m + μ)) ^ K := by
    rw [hmoment_eq]
    exact weighted_tuple_moment_le hK hp0 hm0 a ha0 ham K le_rfl
  -- Apply `K`-th-moment Markov inequality.
  let T : ℝ := 2 * (K : ℝ) * (m + μ)
  have hT_pos : 0 < T := by
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    dsimp only [T]; positivity
  have hS0 : ∀ ω : Ω, 0 ≤ S ω := fun ω =>
    Finset.sum_nonneg fun i _ => mul_nonneg (ha0 i) (by dsimp [indReal]; split_ifs <;> norm_num)
  let bad := Finset.univ.filter fun ω : Ω => T ≤ S ω
  have hmarkov : (bad.card : ℝ) * T ^ K ≤ ∑ ω : Ω, (S ω) ^ K := by
    calc (bad.card : ℝ) * T ^ K
        = ∑ _ω ∈ bad, T ^ K := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ bad, (S ω) ^ K := Finset.sum_le_sum fun ω hω =>
          pow_le_pow_left₀ (le_of_lt hT_pos) (Finset.mem_filter.mp hω).2 K
      _ ≤ ∑ ω : Ω, (S ω) ^ K :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun ω _ _ => pow_nonneg (hS0 ω) K
  have hTpow_pos : (0 : ℝ) < T ^ K := pow_pos hT_pos K
  have hratio : (bad.card : ℝ) / (Fintype.card Ω : ℝ) ≤
      (((K : ℝ) * (m + μ)) ^ K) / T ^ K := by
    rw [div_le_div_iff₀ hΩreal hTpow_pos]
    have hmul : ∑ ω : Ω, (S ω) ^ K ≤ ((K : ℝ) * (m + μ)) ^ K * (Fintype.card Ω : ℝ) :=
      (div_le_iff₀ hΩreal).mp hmoment_le
    nlinarith [hmarkov, hmul]
  have hsimp : (((K : ℝ) * (m + μ)) ^ K) / T ^ K = 1 / (2 : ℝ) ^ K := by
    have hTeq : T ^ K = (2 : ℝ) ^ K * ((K : ℝ) * (m + μ)) ^ K := by
      dsimp only [T]; rw [← mul_pow]; congr 1; ring
    have hKpos : (0 : ℝ) < ((K : ℝ) * (m + μ)) ^ K := by
      have hKr : (0 : ℝ) < K := by exact_mod_cast hK
      positivity
    rw [hTeq]
    field_simp
  exact le_trans hratio (le_of_eq hsimp)

/-- Exact factorial-binomial inequality: `(Nat.choose n h : ℝ) * (Nat.factorial h : ℝ) ≤ (n : ℝ) ^ h`. -/
private theorem choose_mul_factorial_le_pow :
    ∀ (h n : Nat), Nat.choose n h * Nat.factorial h ≤ n ^ h
  | 0, _ => by simp
  | h + 1, 0 => by simp
  | h + 1, n + 1 => by
    have ih := choose_mul_factorial_le_pow h n
    have hrec : (h + 1) * Nat.choose (n + 1) (h + 1) = (n + 1) * Nat.choose n h := by
      rw [Nat.mul_comm (h + 1), ← Nat.add_one_mul_choose_eq n h]
    calc Nat.choose (n + 1) (h + 1) * Nat.factorial (h + 1)
        = ((h + 1) * Nat.choose (n + 1) (h + 1)) * Nat.factorial h := by
          rw [Nat.factorial_succ]; ring
      _ = (n + 1) * (Nat.choose n h * Nat.factorial h) := by rw [hrec]; ring
      _ ≤ (n + 1) * n ^ h := Nat.mul_le_mul_left (n + 1) ih
      _ ≤ (n + 1) * (n + 1) ^ h :=
          Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_left (Nat.le_succ n) h)
      _ = (n + 1) ^ (h + 1) := by rw [pow_succ']

/-- **Lemma 22 (`CL '22` Appendix B — `K`-Wise Independent Binomial Moment Tail Bound):**
for `K`-wise independent `p`-regular indicators `X_1, ..., X_n` and `h ≤ K`, letting
`S(ω) = #{i : Fin n | X ω i = true}`:
`Pr[S(ω) ≥ h] ≤ (Nat.choose n h : ℝ) * p ^ h ≤ ((n : ℝ) * p) ^ h / (Nat.factorial h : ℝ)`. -/
theorem cl22_lemma22_kwise_binom_tail {Ω : Type*} [Fintype Ω] {n K h : Nat}
    (hhK : h ≤ K) {p : ℝ} {X : Ω → Fin n → Bool}
    (hX : IsKWiseIndepBernoulli K p X) :
    let S : Ω → Nat := fun ω => (Finset.univ.filter fun i : Fin n => X ω i = true).card
    ((Finset.univ.filter fun ω : Ω => h ≤ S ω).card : ℝ) / (Fintype.card Ω : ℝ) ≤
      ((n : ℝ) * p) ^ h / (Nat.factorial h : ℝ) := by
  intro S
  rcases hX with ⟨hΩpos, hp0, _, hki⟩
  have hΩreal : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hΩpos
  -- Double-count `∑ ω, choose (S ω) h = ∑ A ∈ powersetCard h univ, #{ω | ∀ i ∈ A, X ω i = true}`.
  have hdouble : (∑ ω : Ω, (Nat.choose (S ω) h : ℝ)) =
      ∑ A ∈ Finset.powersetCard h (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter fun ω : Ω => ∀ i ∈ A, X ω i = true).card : ℝ) := by
    have hnat : ∀ ω : Ω, Nat.choose (S ω) h =
        (Finset.powersetCard h (Finset.univ : Finset (Fin n)) |>.filter
          fun A => ∀ i ∈ A, X ω i = true).card := by
      intro ω
      dsimp only [S]
      rw [← Finset.card_powersetCard]
      congr 1
      ext A
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨hcard, fun i hi => (Finset.mem_filter.mp (hsub hi)).2⟩
      · rintro ⟨hcard, hall⟩
        exact ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩, hcard⟩
    simp_rw [hnat, Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  -- Every `ω` with `h ≤ S ω` contributes `1 ≤ choose (S ω) h`.
  have hmarkov : ((Finset.univ.filter fun ω : Ω => h ≤ S ω).card : ℝ) ≤
      ∑ ω : Ω, (Nat.choose (S ω) h : ℝ) := by
    calc ((Finset.univ.filter fun ω : Ω => h ≤ S ω).card : ℝ)
        = ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => h ≤ S ω), (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Ω => h ≤ S ω), (Nat.choose (S ω) h : ℝ) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hge : h ≤ S ω := (Finset.mem_filter.mp hω).2
          have hpos : 1 ≤ Nat.choose (S ω) h := Nat.choose_pos hge
          exact_mod_cast hpos
      _ ≤ ∑ ω : Ω, (Nat.choose (S ω) h : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Nat.cast_nonneg _
  have hexact : (∑ ω : Ω, (Nat.choose (S ω) h : ℝ)) / (Fintype.card Ω : ℝ) =
      (Nat.choose n h : ℝ) * p ^ h := by
    rw [hdouble, Finset.sum_div]
    have hterm : ∀ A ∈ Finset.powersetCard h (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter fun ω : Ω => ∀ i ∈ A, X ω i = true).card : ℝ) /
          (Fintype.card Ω : ℝ) = p ^ h := by
      intro A hA
      have hcard : A.card = h := (Finset.mem_powersetCard.mp hA).2
      rw [hki A (by omega), hcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hstep1 : ((Finset.univ.filter fun ω : Ω => h ≤ S ω).card : ℝ) / (Fintype.card Ω : ℝ) ≤
      (Nat.choose n h : ℝ) * p ^ h := by
    rw [← hexact]
    exact div_le_div_of_nonneg_right hmarkov (le_of_lt hΩreal)
  have hfac_pos : (0 : ℝ) < (Nat.factorial h : ℝ) := by exact_mod_cast Nat.factorial_pos h
  have hstep2 : (Nat.choose n h : ℝ) * p ^ h ≤ ((n : ℝ) * p) ^ h / (Nat.factorial h : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_pow]
    have hnat : ((Nat.choose n h * Nat.factorial h : Nat) : ℝ) ≤ ((n ^ h : Nat) : ℝ) := by
      exact_mod_cast choose_mul_factorial_le_pow h n
    push_cast at hnat
    have hp_pow : 0 ≤ p ^ h := pow_nonneg hp0 h
    calc (Nat.choose n h : ℝ) * p ^ h * (Nat.factorial h : ℝ)
        = ((Nat.choose n h : ℝ) * (Nat.factorial h : ℝ)) * p ^ h := by ring
      _ ≤ (n : ℝ) ^ h * p ^ h := mul_le_mul_of_nonneg_right hnat hp_pow
  exact le_trans hstep1 hstep2

/-- **`[CL22-E6]` Witness (Part 1 — Parameter Gap):**
at `c = 1` and `ℓ = 4` (`log₂ ℓ = 2`), `k = c * log₂ ℓ = 2` while `α = √(1 / 2)` forces
`h = ⌈(3 / 2) * (1 / α)⌉ ≥ 3 > 2 = k` (verified by exact rational square `(3 / √2)² = 9 / 2 > 4`). -/
theorem cl22_e6_k_lt_h_counterexample :
    let c : Nat := 1
    let log2L : Nat := 2
    let k : Nat := c * log2L
    -- `h ≥ 3 > k = 2` because `(3/2 * √2)^2 = 9/2 > 2^2 = 4`.
    9 > 2 * k ^ 2 ∧ ∃ h : Nat, k < h ∧ h = 3 := by
  exact ⟨by decide, ⟨3, by decide, rfl⟩⟩

/-- **`[CL22-E6]` Witness (Part 2 — Pairwise Independence Fails `Lemma 22` at `h = 3 > 2`):**
on `Ω = ZMod 5 × ZMod 5` and `n = 3`, the affine hash family `X (a, b) i := (a * i + b = 0)` is
exact `2`-wise independent and `(1 / 5)`-regular, yet at `h = 3 > 2` it satisfies
`Pr[∑ X_i ≥ 3] = 1 / 25 > 9 / 250 = (3 * (1 / 5))^3 / 3!`, strictly violating `Lemma 22`! -/
theorem cl22_e6_pairwise_indep_violates_lemma22 :
    let X : (ZMod 5 × ZMod 5) → Fin 3 → Bool :=
      fun ab i => decide (ab.1 * (i.1 : ZMod 5) + ab.2 = 0)
    IsKWiseIndepBernoulli 2 (1 / 5 : ℝ) X ∧
    ((3 : ℝ) * (1 / 5 : ℝ)) ^ 3 / (Nat.factorial 3 : ℝ) <
      ((Finset.univ.filter fun ab : ZMod 5 × ZMod 5 =>
          3 ≤ (Finset.univ.filter fun i : Fin 3 => X ab i = true).card).card : ℝ) /
        (Fintype.card (ZMod 5 × ZMod 5) : ℝ) := by
  intro X
  have hcardΩ : Fintype.card (ZMod 5 × ZMod 5) = 25 := by decide
  constructor
  · refine ⟨by rw [hcardΩ]; decide, by norm_num, by norm_num, ?_⟩
    intro A hA
    rw [hcardΩ]
    -- Exhaustively decide all subsets `A : Finset (Fin 3)` with `A.card ≤ 2`!
    have hcount : ∀ B : Finset (Fin 3), B.card ≤ 2 →
        (Finset.univ.filter fun ab : ZMod 5 × ZMod 5 => ∀ i ∈ B, X ab i = true).card =
          5 ^ (2 - B.card) := by
      decide
    rw [hcount A hA]
    have hcases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0]; norm_num
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  · have hhit : (Finset.univ.filter fun ab : ZMod 5 × ZMod 5 =>
        3 ≤ (Finset.univ.filter fun i : Fin 3 => X ab i = true).card).card = 1 := by
      decide
    rw [hhit, hcardΩ]
    norm_num [Nat.factorial]

/-! ## Section 2: `minLitWires`, `[CL22-E5]` `x₀ ⊕ x₁` Witness, & Repaired `Lemma 23` -/

/-- Number of wires in `C` initialized to a literal of variable `i` (`.pos i` or `.neg i`). -/
def varWireCount {n w : Nat} (C : SeqCompCircuit n w) (i : Fin n) : Nat :=
  (Finset.univ.filter fun v : Fin w => C.inits v = .pos i ∨ C.inits v = .neg i).card

/-- Total number of non-constant (literal) wires in comparator circuit `C`. -/
def litWireCount {n w : Nat} (C : SeqCompCircuit n w) : Nat :=
  (Finset.univ.filter fun v : Fin w => !(C.inits v).isConst).card

/-- Exact decomposition `litWireCount C = ∑ i : Fin n, varWireCount C i`. -/
theorem litWireCount_eq_sum_varWireCount {n w : Nat} (C : SeqCompCircuit n w) :
    litWireCount C = ∑ i : Fin n, varWireCount C i := by
  dsimp only [litWireCount, varWireCount]
  rw [Finset.card_filter]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases hl : C.inits v with
  | const _ =>
    simp [WireLabel.isConst]
  | pos i0 =>
    simp only [WireLabel.isConst, Bool.not_false, ↓reduceIte]
    rw [Finset.sum_eq_single i0]
    · simp
    · intro j _ hji
      have hne : ¬ (WireLabel.pos i0 = WireLabel.pos j ∨ WireLabel.pos i0 = WireLabel.neg j) := by
        rintro (h | h)
        · exact hji (WireLabel.pos.inj h).symm
        · cases h
      rw [ite_eq_right hne]
    · intro h; exact absurd (Finset.mem_univ i0) h
  | neg i0 =>
    simp only [WireLabel.isConst, Bool.not_false, ↓reduceIte]
    rw [Finset.sum_eq_single i0]
    · simp
    · intro j _ hji
      have hne : ¬ (WireLabel.neg i0 = WireLabel.pos j ∨ WireLabel.neg i0 = WireLabel.neg j) := by
        rintro (h | h)
        · cases h
        · exact hji (WireLabel.neg.inj h).symm
      rw [ite_eq_right hne]
    · intro h; exact absurd (Finset.mem_univ i0) h

/-- Every Boolean function `f : (Fin n → Bool) → Bool` is computed by some `SeqCompCircuit n w`. -/
theorem exists_seqCompCircuit_computing {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ (w : Nat) (C : SeqCompCircuit n w), ∀ x : Fin n → Bool, C.eval x = f x := by
  -- Build a DNF `DMFormula n` for `f` and compile via `dmFormulaToCompCircuit`.
  let termOf : (Fin n → Bool) → DMFormula n := fun a =>
    (List.finRange n).foldl (fun acc i => DMFormula.and acc (.lit i (a i))) (.const true)
  have hterm_eval : ∀ (a x : Fin n → Bool), (termOf a).eval x = decide (x = a) := by
    intro a x
    have hgen : ∀ (l : List (Fin n)) (init : DMFormula n),
        (l.foldl (fun acc i => DMFormula.and acc (.lit i (a i))) init).eval x =
          (init.eval x && decide (∀ i ∈ l, x i = a i)) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons hd tl ih =>
        intro init
        simp only [List.foldl_cons, ih, DMFormula.eval]
        have hlit : (if a hd = true then x hd else !x hd) = decide (x hd = a hd) := by
          cases a hd <;> cases x hd <;> decide
        rw [hlit, Bool.and_assoc]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp
    dsimp only [termOf]
    rw [hgen, DMFormula.eval, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.mem_finRange, forall_const]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  let dnf : DMFormula n :=
    (Finset.univ.filter fun a : Fin n → Bool => f a = true).toList.foldl
      (fun acc a => DMFormula.or acc (termOf a)) (.const false)
  have hdnf_eval : ∀ x : Fin n → Bool, dnf.eval x = f x := by
    intro x
    have hgen : ∀ (l : List (Fin n → Bool)) (init : DMFormula n),
        (l.foldl (fun acc a => DMFormula.or acc (termOf a)) init).eval x =
          (init.eval x || decide (x ∈ l)) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons hd tl ih =>
        intro init
        simp only [List.foldl_cons, ih, DMFormula.eval, hterm_eval, Bool.or_assoc]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp
    dsimp only [dnf]
    rw [hgen, DMFormula.eval, Bool.false_or]
    apply Bool.eq_iff_iff.mpr
    simp
  exact ⟨dmTotalLeaves dnf, dmFormulaToCompCircuit dnf,
    fun x => ((dmFormulaToCompCircuit_spec dnf).2 x).trans (hdnf_eval x)⟩

/-- Minimum number of non-constant (literal) wires `ℓ(f)` in any comparator circuit computing `f`. -/
noncomputable def minLitWires {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  sInf { l : Nat | ∃ (w : Nat) (C : SeqCompCircuit n w), litWireCount C = l ∧ ∀ x, C.eval x = f x }

/-- Any comparator circuit `C` computing `f` upper-bounds `minLitWires f ≤ litWireCount C`. -/
theorem minLitWires_le_of_circuit {n w : Nat} {f : (Fin n → Bool) → Bool}
    (C : SeqCompCircuit n w) (hC : ∀ x, C.eval x = f x) :
    minLitWires f ≤ litWireCount C :=
  Nat.sInf_le ⟨w, C, rfl, hC⟩

/-- Realization of `minLitWires f`: there exists an optimal circuit achieving `litWireCount = minLitWires f`. -/
theorem exists_minLitWires_circuit {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ (w : Nat) (C : SeqCompCircuit n w), litWireCount C = minLitWires f ∧ ∀ x, C.eval x = f x := by
  obtain ⟨w0, C0, hC0⟩ := exists_seqCompCircuit_computing f
  exact Nat.sInf_mem (s := { l : Nat | ∃ (w : Nat) (C : SeqCompCircuit n w),
    litWireCount C = l ∧ ∀ x, C.eval x = f x }) ⟨litWireCount C0, w0, C0, rfl, hC0⟩

/-- Constant Boolean functions have `minLitWires (fun _ => b) = 0`. -/
theorem minLitWires_const {n : Nat} (b : Bool) :
    minLitWires (fun _ : Fin n → Bool => b) = 0 := by
  let C : SeqCompCircuit n 1 :=
    { inits := fun _ => .const b, gates := [], outWire := ⟨0, Nat.zero_lt_one⟩ }
  have h0 : litWireCount C = 0 := by
    simp [litWireCount, C, WireLabel.isConst]
  exact Nat.eq_zero_of_le_zero (h0 ▸ minLitWires_le_of_circuit C (fun _ => rfl))

/-- `litWireCount` of `combineSeqComp isOr C₁ C₂` is exactly `litWireCount C₁ + litWireCount C₂`. -/
theorem litWireCount_combineSeqComp {n w₁ w₂ : Nat} (isOr : Bool)
    (C₁ : SeqCompCircuit n w₁) (C₂ : SeqCompCircuit n w₂) :
    litWireCount (combineSeqComp isOr C₁ C₂) = litWireCount C₁ + litWireCount C₂ := by
  dsimp only [litWireCount]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [combineSeqComp, i.2]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hnot : ¬ (w₁ + j.1 < w₁) := by omega
    simp [combineSeqComp, hnot]

/-- Single-literal `1`-wire comparator circuit for `pos i` or `neg i`. -/
private def singleLitCircuit {n : Nat} (i : Fin n) (pos : Bool) : SeqCompCircuit n 1 where
  inits _ := if pos then .pos i else .neg i
  gates := []
  outWire := ⟨0, Nat.zero_lt_one⟩

/-- Exact wire count (`1`) and semantics of `singleLitCircuit`. -/
private theorem singleLitCircuit_spec {n : Nat} (i : Fin n) (pos : Bool) :
    litWireCount (singleLitCircuit i pos) = 1 ∧
    ∀ x : Fin n → Bool, (singleLitCircuit i pos).eval x = if pos then x i else !x i := by
  constructor
  · dsimp only [litWireCount, singleLitCircuit]
    cases pos <;> simp [WireLabel.isConst]
  · intro x; cases pos <;> rfl

/-- **`[CL22-E5]` Counterexample (`x₀ ⊕ x₁`):**
`xor2` satisfies `minLitWires xor2 = 4`, whereas every full restriction `xor2|_h` on `H = {0, 1}`
is constant with `minLitWires = 0`, strictly refuting `CL '22` Appendix B L1609's zero-wire
multiplicative formula `2 ^ (|H| + 1) * max_h minLitWires (xor2|_h) = 0 < 4`. -/
def xor2 (x : Fin 2 → Bool) : Bool := Bool.xor (x 0) (x 1)

/-- Kernel-checked `[CL22-E5]` witness: `minLitWires xor2 = 4`, every restriction to `H = Finset.univ`
has `minLitWires = 0`, and `2 ^ (2 + 1) * 0 < minLitWires xor2`. -/
theorem cl22_e5_xor2_minLitWires_eq_four :
    minLitWires xor2 = 4 ∧
    (∀ h : Fin 2 → Bool, minLitWires (fun _ : Fin 2 → Bool => xor2 h) = 0) ∧
    2 ^ (2 + 1) * 0 < minLitWires xor2 := by
  have hle : minLitWires xor2 ≤ 4 := by
    let C := parityCompCircuit 2 (by decide)
    have hlit : litWireCount C ≤ 4 := by
      calc litWireCount C ≤ (Finset.univ : Finset (Fin (2 * 2))).card := Finset.card_filter_le _ _
        _ = 4 := by simp
    have heval : ∀ x : Fin 2 → Bool, C.eval x = xor2 x := fun x => by
      rw [parityCompCircuit_eval 2 (by decide) x]
      dsimp only [GR20NechiporukLowerBoundsAndModelsCore.parityFn, xor2]
      change List.foldl (fun acc i => Bool.xor acc (x i)) false [0, 1] = Bool.xor (x 0) (x 1)
      simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor]
    exact le_trans (minLitWires_le_of_circuit C heval) hlit
  have hge : 4 ≤ minLitWires xor2 := by
    obtain ⟨w, C, hCw, hCeval⟩ := exists_minLitWires_circuit xor2
    rw [← hCw]
    -- Every variable `i : Fin 2` must have BOTH a `.pos i` wire and a `.neg i` wire in `C`!
    have hboth : ∀ i : Fin 2,
        (∃ v : Fin w, C.inits v = .pos i) ∧ (∃ v : Fin w, C.inits v = .neg i) := by
      intro i
      let j : Fin 2 := ⟨1 - i.1, by omega⟩
      have hij : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
      constructor
      · -- Suppose no `.pos i` wire exists: flipping `x i` from `true` to `false` only increases `initVec`.
        by_contra hnopos
        push Not at hnopos
        let x1 : Fin 2 → Bool := fun k => decide (k = i)
        let x0 : Fin 2 → Bool := fun _ => false
        have hmono : ∀ v : Fin w, C.initVec x1 v ≤ C.initVec x0 v := by
          intro v
          dsimp only [SeqCompCircuit.initVec]
          cases hl : C.inits v with
          | const b => exact le_rfl
          | pos k =>
            have hki : k ≠ i := fun h => hnopos v (h ▸ hl)
            have : x1 k = false := by simp [x1, hki]
            simp [WireLabel.eval, this, x0]
          | neg k =>
            by_cases hki : k = i
            · subst hki; simp [WireLabel.eval, x1, x0]
            · simp [WireLabel.eval, x1, x0, hki]
        have hev := CompGate.evalList_monotone C.gates hmono C.outWire
        have h1 : C.eval x1 = true := by
          rw [hCeval]; fin_cases i <;> decide
        have h0 : C.eval x0 = false := by
          rw [hCeval]; decide
        change C.eval x1 ≤ C.eval x0 at hev
        rw [h1, h0] at hev
        exact absurd hev (by decide)
      · -- Suppose no `.neg i` wire exists: flipping `x i` from `false` to `true` only increases `initVec`.
        by_contra hnoneg
        push Not at hnoneg
        let x0 : Fin 2 → Bool := fun k => decide (k = j)
        let x1 : Fin 2 → Bool := fun _ => true
        have hmono : ∀ v : Fin w, C.initVec x0 v ≤ C.initVec x1 v := by
          intro v
          dsimp only [SeqCompCircuit.initVec]
          cases hl : C.inits v with
          | const b => exact le_rfl
          | pos k =>
            by_cases hkj : k = j
            · subst hkj; simp [WireLabel.eval, x0, x1]
            · simp [WireLabel.eval, x0, x1, hkj]
          | neg k =>
            have hki : k ≠ i := fun h => hnoneg v (h ▸ hl)
            have hkj : k = j := by fin_cases i <;> fin_cases k <;> simp_all [j]
            subst hkj
            simp [WireLabel.eval, x0, x1]
        have hev := CompGate.evalList_monotone C.gates hmono C.outWire
        have h0 : C.eval x0 = true := by
          rw [hCeval]; fin_cases i <;> (dsimp only [x0, xor2, j]; rfl)
        have h1 : C.eval x1 = false := by
          rw [hCeval]; decide
        change C.eval x0 ≤ C.eval x1 at hev
        rw [h0, h1] at hev
        exact absurd hev (by decide)
    obtain ⟨⟨vp0, hvp0⟩, ⟨vn0, hvn0⟩⟩ := hboth 0
    obtain ⟨⟨vp1, hvp1⟩, ⟨vn1, hvn1⟩⟩ := hboth 1
    let S4 : Finset (Fin w) := {vp0, vn0, vp1, vn1}
    have h4sub : S4 ⊆ Finset.univ.filter fun v : Fin w => !(C.inits v).isConst := by
      intro v hv
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with rfl | rfl | rfl | rfl <;> simp [hvp0, hvn0, hvp1, hvn1, WireLabel.isConst]
    have h4card : S4.card = 4 := by
      have hne1 : vp0 ≠ vn0 := fun h => by rw [h, hvn0] at hvp0; cases hvp0
      have hne2 : vp0 ≠ vp1 := fun h => by
        rw [h, hvp1] at hvp0; exact absurd (WireLabel.pos.inj hvp0) (by decide)
      have hne3 : vp0 ≠ vn1 := fun h => by rw [h, hvn1] at hvp0; cases hvp0
      have hne4 : vn0 ≠ vp1 := fun h => by rw [h, hvp1] at hvn0; cases hvn0
      have hne5 : vn0 ≠ vn1 := fun h => by
        rw [h, hvn1] at hvn0; exact absurd (WireLabel.neg.inj hvn0) (by decide)
      have hne6 : vp1 ≠ vn1 := fun h => by rw [h, hvn1] at hvp1; cases hvp1
      simp [S4, hne1, hne2, hne3, hne4, hne5, hne6]
    calc 4 = S4.card := h4card.symm
      _ ≤ litWireCount C := Finset.card_le_card h4sub
  have heq : minLitWires xor2 = 4 := le_antisymm hle hge
  exact ⟨heq, fun h => minLitWires_const (xor2 h), by omega⟩

/-- Restricting a Boolean function `f` by fixing all variables in `H` to `h : Fin n → Bool`. -/
def fixSet {n : Nat} (H : Finset (Fin n)) (h : Fin n → Bool) (f : (Fin n → Bool) → Bool) :
    (Fin n → Bool) → Bool :=
  fun x => f (fun i => if i ∈ H then h i else x i)

/-- **Repaired Lemma 23 (`CL '22` Appendix B, incorporating `[CL22-E5]`):**
for every `f : (Fin n → Bool) → Bool`, subset `H ⊆ Fin n`, and upper bound `M` satisfying
`∀ h : Fin n → Bool, minLitWires (fixSet H h f) ≤ M`,
`minLitWires f ≤ 2 ^ H.card * (M + H.card)`. -/
theorem cl22_lemma23_repaired {n : Nat} (H : Finset (Fin n)) :
    ∀ (f : (Fin n → Bool) → Bool) (M : Nat),
      (∀ h : Fin n → Bool, minLitWires (fixSet H h f) ≤ M) →
      minLitWires f ≤ 2 ^ H.card * (M + H.card) := by
  refine Finset.induction_on H ?_ ?_
  · intro f M hM
    have h0 := hM (fun _ => false)
    have hEq : fixSet ∅ (fun _ => false) f = f := by funext x; simp [fixSet]
    rw [hEq] at h0
    simpa using h0
  · intro v H' hv ih f M hM
    -- Split `f` on variable `v`: `f(x) = (x_v ∧ f_1(x)) ∨ (¬x_v ∧ f_0(x))`.
    let f1 : (Fin n → Bool) → Bool := fun x => f (fun i => if i = v then true else x i)
    let f0 : (Fin n → Bool) → Bool := fun x => f (fun i => if i = v then false else x i)
    have hf1_bound : minLitWires f1 ≤ 2 ^ H'.card * (M + H'.card) := by
      refine ih f1 M fun h => ?_
      have hEq : fixSet H' h f1 = fixSet (insert v H') (fun i => if i = v then true else h i) f := by
        funext x; dsimp only [fixSet, f1]
        congr 1; funext i
        by_cases hi : i = v
        · subst hi; simp
        · by_cases hi' : i ∈ H' <;> simp [hi, hi']
      rw [hEq]; exact hM _
    have hf0_bound : minLitWires f0 ≤ 2 ^ H'.card * (M + H'.card) := by
      refine ih f0 M fun h => ?_
      have hEq : fixSet H' h f0 = fixSet (insert v H') (fun i => if i = v then false else h i) f := by
        funext x; dsimp only [fixSet, f0]
        congr 1; funext i
        by_cases hi : i = v
        · subst hi; simp
        · by_cases hi' : i ∈ H' <;> simp [hi, hi']
      rw [hEq]; exact hM _
    obtain ⟨w1, C1, hC1w, hC1e⟩ := exists_minLitWires_circuit f1
    obtain ⟨w0, C0, hC0w, hC0e⟩ := exists_minLitWires_circuit f0
    let C := combineSeqComp true
      (combineSeqComp false (singleLitCircuit v true) C1)
      (combineSeqComp false (singleLitCircuit v false) C0)
    have hCe : ∀ x : Fin n → Bool, C.eval x = f x := by
      intro x
      dsimp only [C]
      rw [combineSeqComp_eval true, combineSeqComp_eval false, combineSeqComp_eval false,
        (singleLitCircuit_spec v true).2 x, (singleLitCircuit_spec v false).2 x, hC1e x, hC0e x]
      simp only [↓reduceIte, Bool.false_eq_true]
      cases hxv : x v
      · simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or, f0]
        congr 1; funext i
        by_cases hi : i = v
        · subst hi; simp [hxv]
        · simp [hi]
      · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false, f1]
        congr 1; funext i
        by_cases hi : i = v
        · subst hi; simp [hxv]
        · simp [hi]
    have hClit : litWireCount C = minLitWires f1 + minLitWires f0 + 2 := by
      dsimp only [C]
      rw [litWireCount_combineSeqComp, litWireCount_combineSeqComp, litWireCount_combineSeqComp,
        (singleLitCircuit_spec v true).1, (singleLitCircuit_spec v false).1, hC1w, hC0w]
      omega
    have h2pow : 2 ≤ 2 ^ (H'.card + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (H'.card + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    rw [Finset.card_insert_of_notMem hv]
    calc minLitWires f ≤ litWireCount C := minLitWires_le_of_circuit C hCe
      _ = minLitWires f1 + minLitWires f0 + 2 := hClit
      _ ≤ 2 ^ H'.card * (M + H'.card) + 2 ^ H'.card * (M + H'.card) + 2 ^ (H'.card + 1) := by
          omega
      _ = 2 ^ (H'.card + 1) * (M + (H'.card + 1)) := by
          rw [Nat.pow_succ]; ring

/-- Restriction of assignment `x` by selection `σ` (`true` = alive, `false` = fixed to `β`). -/
def restrictBy {n : Nat} (σ β x : Fin n → Bool) : Fin n → Bool :=
  fun i => if σ i then x i else β i

/-- **Wire Shrinkage Under Deterministic Restriction:**
for any comparator circuit `C` computing `f`, selection `σ`, and filler `β`, the restricted function
`x ↦ f (restrictBy σ β x)` has `minLitWires` at most `∑ i, if σ i then varWireCount C i else 0`. -/
theorem minLitWires_restrictBy_le {n w : Nat} {f : (Fin n → Bool) → Bool}
    (C : SeqCompCircuit n w) (hC : ∀ x, C.eval x = f x) (σ β : Fin n → Bool) :
    minLitWires (fun x => f (restrictBy σ β x)) ≤
      ∑ i : Fin n, if σ i then varWireCount C i else 0 := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => σ i = true
  let Cr := C.restrict S β
  have hCreval : ∀ x : Fin n → Bool, Cr.eval x = f (restrictBy σ β x) := by
    intro x
    dsimp only [Cr]
    rw [C.eval_restrict S β x, hC]
    congr 1; funext i
    dsimp only [restrictInput, restrictBy, S]
    by_cases h : σ i = true <;> simp [h]
  have hCrlit : litWireCount Cr = ∑ i : Fin n, if σ i then varWireCount C i else 0 := by
    dsimp only [litWireCount, varWireCount, Cr, SeqCompCircuit.restrict]
    rw [Finset.card_filter]
    have hrhs : (∑ i : Fin n, if σ i = true then
          (Finset.univ.filter fun v : Fin w => C.inits v = .pos i ∨ C.inits v = .neg i).card
        else 0) =
        ∑ v : Fin w, ∑ i : Fin n,
          if σ i = true ∧ (C.inits v = .pos i ∨ C.inits v = .neg i) then 1 else 0 := by
      have h1 : ∀ i : Fin n, (if σ i = true then
            (Finset.univ.filter fun v : Fin w => C.inits v = .pos i ∨ C.inits v = .neg i).card
          else 0) =
          ∑ v : Fin w, if σ i = true ∧ (C.inits v = .pos i ∨ C.inits v = .neg i) then 1 else 0 := by
        intro i
        by_cases hi : σ i = true
        · rw [ite_eq_left hi, Finset.card_filter]
          refine Finset.sum_congr rfl fun v _ => by simp [hi]
        · rw [ite_eq_right hi]
          symm
          refine Finset.sum_eq_zero fun v _ => by simp [hi]
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hrhs]
    have hpt : ∀ lbl : WireLabel n,
        (if (!(WireLabel.restrict S β lbl).isConst) = true then 1 else 0) =
        ∑ i : Fin n, if σ i = true ∧ (lbl = .pos i ∨ lbl = .neg i) then 1 else 0 := by
      intro lbl
      cases lbl with
      | const b => simp [WireLabel.restrict, WireLabel.isConst]
      | pos i0 =>
        by_cases hi0 : σ i0 = true
        · have hmem : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩
          simp only [WireLabel.restrict, hmem, ↓reduceIte, WireLabel.isConst, Bool.not_false]
          rw [Finset.sum_eq_single i0]
          · simp [hi0]
          · intro j _ hji
            have hne : ¬ (σ j = true ∧ (WireLabel.pos i0 = WireLabel.pos j ∨
                WireLabel.pos i0 = WireLabel.neg j)) := by
              rintro ⟨_, h | h⟩
              · exact hji (WireLabel.pos.inj h).symm
              · cases h
            rw [ite_eq_right hne]
          · intro h; exact absurd (Finset.mem_univ i0) h
        · have hnot : i0 ∉ S := fun hm => hi0 (Finset.mem_filter.mp hm).2
          simp only [WireLabel.restrict, hnot, ↓reduceIte, WireLabel.isConst, Bool.not_true,
            Bool.false_eq_true]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : ¬ (σ j = true ∧ (WireLabel.pos i0 = WireLabel.pos j ∨
              WireLabel.pos i0 = WireLabel.neg j)) := by
            rintro ⟨hj, h | h⟩
            · rw [← WireLabel.pos.inj h] at hj; exact hi0 hj
            · cases h
          rw [ite_eq_right hne]
      | neg i0 =>
        by_cases hi0 : σ i0 = true
        · have hmem : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩
          simp only [WireLabel.restrict, hmem, ↓reduceIte, WireLabel.isConst, Bool.not_false]
          rw [Finset.sum_eq_single i0]
          · simp [hi0]
          · intro j _ hji
            have hne : ¬ (σ j = true ∧ (WireLabel.neg i0 = WireLabel.pos j ∨
                WireLabel.neg i0 = WireLabel.neg j)) := by
              rintro ⟨_, h | h⟩
              · cases h
              · exact hji (WireLabel.neg.inj h).symm
            rw [ite_eq_right hne]
          · intro h; exact absurd (Finset.mem_univ i0) h
        · have hnot : i0 ∉ S := fun hm => hi0 (Finset.mem_filter.mp hm).2
          simp only [WireLabel.restrict, hnot, ↓reduceIte, WireLabel.isConst, Bool.not_true,
            Bool.false_eq_true]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : ¬ (σ j = true ∧ (WireLabel.neg i0 = WireLabel.pos j ∨
              WireLabel.neg i0 = WireLabel.neg j)) := by
            rintro ⟨hj, h | h⟩
            · cases h
            · rw [← WireLabel.neg.inj h] at hj; exact hi0 hj
          rw [ite_eq_right hne]
    exact Finset.sum_congr rfl fun v _ => hpt (C.inits v)
  exact hCrlit ▸ minLitWires_le_of_circuit Cr hCreval

/-! ## Section 3: Explicit Polynomial-Hash `K`-Wise Generator & Repaired `Lemma 15` / `Lemma 24` -/

/-- Evaluates the degree-`< K` polynomial over `ZMod q` encoded by `seed : Fin K → ZMod q` at field
point `(j : ZMod q)`. -/
def polyHashEval (q K n : Nat) (seed : Fin K → ZMod q) (j : Fin n) : ZMod q :=
  ∑ r : Fin K, seed r * ((j.1 : ZMod q) ^ r.1)

/-- Explicit `K`-wise independent `(t / q)`-regular pseudorandom selection generator over `𝔽_q`:
variable `j : Fin n` is kept alive (`true`) iff `(polyHashEval q K n seed j).val < t`. -/
def polyHashSelection (q K n t : Nat) (seed : Fin K → ZMod q) (j : Fin n) : Bool :=
  decide ((polyHashEval q K n seed j).val < t)

/-- Seed bit-length of `polyHashSelection q K n t`: `K * Nat.clog 2 q` bits (`polylog(ℓ)` when
`K, log q = polylog(ℓ)`). -/
def polyHashSeedBits (q K : Nat) : Nat := K * Nat.clog 2 q

/-- **Exact `K`-Wise Independence & `(t / q)`-Regularity of `polyHashSelection`:**
for every prime `q`, `1 ≤ K ≤ q`, `n ≤ q`, and `t ≤ q`, `polyHashSelection q K n t` is exact
`K`-wise independent and `(t / q)`-regular over the uniform seed space `Fin K → ZMod q`. -/
theorem polyHashSelection_kwise_indep {q K n t : Nat} [hq : Fact q.Prime]
    (hK : 1 ≤ K) (hKq : K ≤ q) (hnq : n ≤ q) (htq : t ≤ q) :
    IsKWiseIndepBernoulli K ((t : ℝ) / (q : ℝ)) (polyHashSelection q K n t) := by
  have hqpos : 0 < q := hq.out.pos
  have hqreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  refine ⟨by simp; exact Nat.pow_pos hqpos,
    div_nonneg (Nat.cast_nonneg t) (le_of_lt hqreal),
    (div_le_one hqreal).mpr (by exact_mod_cast htq), ?_⟩
  intro A hAK
  -- Embed `A ⊆ Fin n` injectively into `ZMod q` via `j ↦ (j.1 : ZMod q)`.
  let emb : Fin n → ZMod q := fun j => (j.1 : ZMod q)
  have hemb_inj : Function.Injective emb := by
    intro j₁ j₂ hEq
    have hval := congrArg ZMod.val hEq
    dsimp only [emb] at hval
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le j₁.2 hnq),
      Nat.mod_eq_of_lt (lt_of_lt_of_le j₂.2 hnq)] at hval
    exact Fin.ext hval
  let imgA : Finset (ZMod q) := A.image emb
  have himgA_card : imgA.card = A.card := Finset.card_image_of_injective A hemb_inj
  -- Extend `imgA` to a `K`-element subset `B ⊆ ZMod q`.
  have hrest_card : K - imgA.card ≤ (Finset.univ \ imgA).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrest_card
  let B : Finset (ZMod q) := imgA ∪ R
  have hdisj : Disjoint imgA R :=
    Finset.disjoint_of_subset_right hRsub Finset.disjoint_sdiff
  have hBcard : B.card = K := by
    rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega
  -- Multi-point evaluation `evalB : (Fin K → ZMod q) → (B → ZMod q)` is injective (hence bijective!).
  let evalB : (Fin K → ZMod q) → (B → ZMod q) :=
    fun s x => ∑ r : Fin K, s r * x.1 ^ r.1
  have hevalB_inj : Function.Injective evalB := by
    intro s₁ s₂ hEq
    let P : Polynomial (ZMod q) := ∑ r : Fin K, C (s₁ r - s₂ r) * X ^ r.1
    have hPdeg : P.natDegree < K := by
      have hle : P.natDegree ≤ K - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro d hd
        dsimp only [P]
        rw [finsetSum_coeff]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : d ≠ r.1 := by omega
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne, mul_zero]
      omega
    have hProot : ∀ x ∈ B, P.IsRoot x := by
      intro x hx
      dsimp only [Polynomial.IsRoot, P]
      rw [eval_finsetSum]
      have hval := congrFun hEq ⟨x, hx⟩
      dsimp only [evalB] at hval
      have hsub : (∑ r : Fin K, eval x (C (s₁ r - s₂ r) * X ^ r.1)) =
          (∑ r : Fin K, s₁ r * x ^ r.1) - (∑ r : Fin K, s₂ r * x ^ r.1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [eval_mul, eval_C, eval_pow, eval_X]
        ring
      rw [hsub, hval, sub_self]
    have hPzero : P = 0 := by
      by_contra hPne
      have hsub_roots : B.val ≤ P.roots := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x ∈ B
        · rw [Multiset.count_eq_one_of_mem (Finset.nodup B) hx]
          exact Nat.one_le_iff_ne_zero.mpr
            (Multiset.count_ne_zero.mpr ((mem_roots hPne).mpr (hProot x hx)))
        · rw [Multiset.count_eq_zero_of_notMem hx]; exact Nat.zero_le _
      have hcard_le : K ≤ P.natDegree := by
        calc K = B.card := hBcard.symm
          _ ≤ P.roots.card := Multiset.card_le_card hsub_roots
          _ ≤ P.natDegree := card_roots' P
      omega
    funext r
    have hc := congrArg (fun p : Polynomial (ZMod q) => p.coeff r.1) hPzero
    dsimp only [P] at hc
    rw [finsetSum_coeff, coeff_zero, Finset.sum_eq_single r] at hc
    · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one] at hc
      exact sub_eq_zero.mp hc
    · intro r' _ hne
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Fin.val_ne_of_ne (Ne.symm hne)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hevalB_bij : Function.Bijective evalB := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hevalB_inj, ?_⟩
    simp [hBcard]
  let eB : (Fin K → ZMod q) ≃ (B → ZMod q) := Equiv.ofBijective evalB hevalB_bij
  -- Count `{g : B → ZMod q | ∀ x ∈ imgA, g x < t}` = `t ^ A.card * q ^ (K - A.card)`.
  let target : Finset (B → ZMod q) :=
    Finset.univ.filter fun g : B → ZMod q => ∀ x : B, x.1 ∈ imgA → (g x).val < t
  have hcard_bij : (Finset.univ.filter fun s : Fin K → ZMod q =>
        ∀ i ∈ A, polyHashSelection q K n t s i = true).card = target.card := by
    refine Finset.card_bij (fun s _ => eB s) ?_ (fun _ _ _ _ h => eB.injective h) ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, target] at hs ⊢
      intro ⟨x, hxB⟩ hxA
      rcases Finset.mem_image.mp hxA with ⟨i, hiA, rfl⟩
      have hi := hs i hiA
      dsimp only [polyHashSelection] at hi
      rw [decide_eq_true_eq] at hi
      exact hi
    · intro g hg
      refine ⟨eB.symm g, ?_, eB.apply_symm_apply g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, target] at hg ⊢
      intro i hiA
      dsimp only [polyHashSelection]
      rw [decide_eq_true_eq]
      have hxA : emb i ∈ imgA := Finset.mem_image.mpr ⟨i, hiA, rfl⟩
      have hxB : emb i ∈ B := Finset.mem_union_left R hxA
      have hge := hg ⟨emb i, hxB⟩ hxA
      have heval_eq : evalB (eB.symm g) ⟨emb i, hxB⟩ = g ⟨emb i, hxB⟩ :=
        congrFun (eB.apply_symm_apply g) ⟨emb i, hxB⟩
      change (evalB (eB.symm g) ⟨emb i, hxB⟩).val < t
      rw [heval_eq]
      exact hge
  -- Compute `target.card = ∏ x : B, (if x.1 ∈ imgA then t else q) = t ^ A.card * q ^ (K - A.card)`.
  have htarget_card : target.card = t ^ A.card * q ^ (K - A.card) := by
    let allowed : B → Finset (ZMod q) := fun x =>
      if x.1 ∈ imgA then Finset.univ.filter fun y : ZMod q => y.val < t else Finset.univ
    have htarget_eq : target = Fintype.piFinset allowed := by
      ext g
      simp only [target, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        allowed]
      constructor
      · intro hg x
        by_cases hx : x.1 ∈ imgA
        · simp [hx, hg x hx]
        · simp [hx]
      · intro hg x hx
        have hgx := hg x
        simp only [hx, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hgx
        exact hgx
    have hlt_card : (Finset.univ.filter fun y : ZMod q => y.val < t).card = t := by
      have hbij : (Finset.univ.filter fun y : ZMod q => y.val < t).card = (Finset.range t).card := by
        refine Finset.card_bij (fun y _ => y.val) ?_ (fun a _ b _ h => ZMod.val_injective q h) ?_
        · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hy ⊢
          exact hy
        · intro m hm
          have hmt : m < t := Finset.mem_range.mp hm
          refine ⟨(m : ZMod q), ?_, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact hmt
      rw [hbij, Finset.card_range]
    rw [htarget_eq, Fintype.card_piFinset]
    have hprod_split : (∏ x : B, (allowed x).card) =
        (∏ x ∈ Finset.univ.filter (fun x : B => x.1 ∈ imgA), t) *
        (∏ x ∈ Finset.univ.filter (fun x : B => x.1 ∉ imgA), q) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : B => x.1 ∈ imgA)]
      congr 1
      · refine Finset.prod_congr rfl fun x hx => ?_
        have hxA : x.1 ∈ imgA := (Finset.mem_filter.mp hx).2
        simp [allowed, hxA, hlt_card]
      · refine Finset.prod_congr rfl fun x hx => ?_
        have hxA : x.1 ∉ imgA := (Finset.mem_filter.mp hx).2
        simp [allowed, hxA, ZMod.card]
    have hcard_in : (Finset.univ.filter fun x : B => x.1 ∈ imgA).card = A.card := by
      rw [← himgA_card]
      refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro y hy; exact ⟨⟨y, Finset.mem_union_left R hy⟩, by simp [hy], rfl⟩
    have hcard_out : (Finset.univ.filter fun x : B => x.1 ∉ imgA).card = K - A.card := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset B))
        (p := fun x : B => x.1 ∈ imgA)
      have htot : (Finset.univ : Finset B).card = K := by simp [hBcard]
      omega
    rw [hprod_split, Finset.prod_const, Finset.prod_const, hcard_in, hcard_out]
  rw [hcard_bij, htarget_card]
  have hcard_dom : Fintype.card (Fin K → ZMod q) = q ^ K := by
    simp [ZMod.card]
  rw [hcard_dom]
  push_cast
  have hpow_q : (q : ℝ) ^ K = (q : ℝ) ^ A.card * (q : ℝ) ^ (K - A.card) := by
    rw [← pow_add]; congr 1; omega
  have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ (K - A.card) := pow_pos hqreal _
  have hqA_pos : (0 : ℝ) < (q : ℝ) ^ A.card := pow_pos hqreal _
  rw [hpow_q, div_pow]
  field_simp

open Classical in
/-- **Repaired Lemma 15 / Lemma 24 (`CL '22` §5 & Appendix B, per-`β` version, incorporating
`[CL22-E5]` and `[CL22-E6]`):**
for any Boolean function `f : (Fin n → Bool) → Bool` with `ℓ = minLitWires f ≥ 2`, real parameters
`p ∈ (0, 1]`, `α ∈ (0, 1)`, `c > 0`, integers `k ≥ 1`, `h ≥ 1`, `K_ind = max k h`, and ANY
`K_ind`-wise independent `p`-regular selection `σ : Ω → Fin n → Bool` with
`(ℓ : ℝ) ^ c ≤ (2 : ℝ) ^ k` and `p ^ (α * (h : ℝ)) ≤ (ℓ : ℝ) ^ (-c)`:
for EVERY fixed filler `β : Fin n → Bool`, the failure probability satisfies
`Pr_{ω ∼ Ω}[minLitWires (f|_{(σ ω, β)}) > 2 ^ h * (4 * k * p ^ (1 - α) * ℓ + h)] ≤ 2 * ℓ ^ (-c)`. -/
theorem cl22_lemma15_24_pseudorandom_wire_shrinkage {Ω : Type*} [Fintype Ω] {n k h : Nat}
    (hk : 1 ≤ k) {p α c : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hα0 : 0 < α)
    {σ : Ω → Fin n → Bool}
    (hσ : IsKWiseIndepBernoulli (max k h) p σ)
    (f : (Fin n → Bool) → Bool)
    (hℓ2 : 2 ≤ minLitWires f)
    (hk_cond : ((minLitWires f : ℝ) ^ c) ≤ (2 : ℝ) ^ k)
    (hh_cond : p ^ (α * (h : ℝ)) ≤ (minLitWires f : ℝ) ^ (-c))
    (β : Fin n → Bool) :
    let ℓ := minLitWires f
    ((Finset.univ.filter fun ω : Ω =>
        (2 : ℝ) ^ h * (4 * (k : ℝ) * p ^ (1 - α) * (ℓ : ℝ) + (h : ℝ)) <
          (minLitWires (fun x => f (restrictBy (σ ω) β x)) : ℝ)).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤ 2 * (ℓ : ℝ) ^ (-c) := by
  intro ℓ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hΩpos : 0 < Fintype.card Ω := hσ.1
  have hΩreal : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hΩpos
  obtain ⟨w, C, hCw, hCe⟩ := exists_minLitWires_circuit f
  -- Partition `Fin n` into heavy variables `H` (`varWireCount C i ≥ p^(1-α) * ℓ`) and light `L`.
  let thresh : ℝ := p ^ (1 - α) * (ℓ : ℝ)
  have hthresh_pos : 0 < thresh := mul_pos (Real.rpow_pos_of_pos hp0 _) hℓpos
  let H : Finset (Fin n) := Finset.univ.filter fun i : Fin n => thresh ≤ (varWireCount C i : ℝ)
  let L : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ¬ (thresh ≤ (varWireCount C i : ℝ))
  -- Heavy count bound: `(H.card : ℝ) * p ≤ p ^ α`.
  have hHp_le : (H.card : ℝ) * p ≤ p ^ α := by
    have hHsum : (H.card : ℝ) * thresh ≤ (ℓ : ℝ) := by
      calc (H.card : ℝ) * thresh
          = ∑ _i ∈ H, thresh := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ H, (varWireCount C i : ℝ) :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin n, (varWireCount C i : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Nat.cast_nonneg _
        _ = (ℓ : ℝ) := by
            rw [← Nat.cast_sum, ← litWireCount_eq_sum_varWireCount C, hCw]
    have hH_le_inv : (H.card : ℝ) * p ^ (1 - α) ≤ 1 := by
      have hrew : (H.card : ℝ) * thresh = ((H.card : ℝ) * p ^ (1 - α)) * (ℓ : ℝ) := by
        dsimp only [thresh]; ring
      rw [hrew] at hHsum
      nlinarith
    have hp_split : p = p ^ (1 - α) * p ^ α := by
      rw [← Real.rpow_add hp0]; ring_nf; exact (Real.rpow_one p).symm
    calc (H.card : ℝ) * p = ((H.card : ℝ) * p ^ (1 - α)) * p ^ α := by
          conv_lhs => rw [hp_split]
          ring
      _ ≤ 1 * p ^ α := mul_le_mul_of_nonneg_right hH_le_inv (le_of_lt (Real.rpow_pos_of_pos hp0 _))
      _ = p ^ α := one_mul _
  -- Define bad events `E₁` (too many surviving heavy variables) and `E₂` (too many surviving light wires).
  let H_alive : Ω → Finset (Fin n) := fun ω => H.filter fun i => σ ω i = true
  let X_light : Ω → ℝ := fun ω =>
    ∑ i : Fin n, (if i ∈ L then (varWireCount C i : ℝ) else 0) * indReal (σ ω i)
  let E1 : Finset Ω := Finset.univ.filter fun ω : Ω => h ≤ (H_alive ω).card
  let E2 : Finset Ω := Finset.univ.filter fun ω : Ω => 4 * (k : ℝ) * thresh ≤ X_light ω
  -- Deterministic coupling via Repaired `Lemma 23`: `ω ∉ E1 ∪ E2` implies wire shrinkage!
  let bad : Finset Ω := Finset.univ.filter fun ω : Ω =>
    (2 : ℝ) ^ h * (4 * (k : ℝ) * thresh + (h : ℝ)) <
      (minLitWires (fun x => f (restrictBy (σ ω) β x)) : ℝ)
  have hbad_sub : bad ⊆ E1 ∪ E2 := by
    intro ω hω
    by_contra hnot
    have hnot1 : ω ∉ E1 := fun h1 => hnot (Finset.mem_union_left E2 h1)
    have hnot2 : ω ∉ E2 := fun h2 => hnot (Finset.mem_union_right E1 h2)
    have hH_lt : (H_alive ω).card < h := by
      have : ¬ (h ≤ (H_alive ω).card) := fun hge => hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hge⟩)
      omega
    have hX_lt : X_light ω < 4 * (k : ℝ) * thresh := by
      by_contra hge
      exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, le_of_not_gt hge⟩)
    -- For every fixing `hv` of `H_alive ω`, the restricted function has `minLitWires ≤ ∑_{i ∈ L, σ ω i} w_i`.
    let Mnat : Nat := ∑ i : Fin n, if (σ ω i && decide (i ∈ L)) then varWireCount C i else 0
    have hMnat_eq : (Mnat : ℝ) = X_light ω := by
      dsimp only [Mnat, X_light]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hsi : σ ω i <;> by_cases hiL : i ∈ L <;> simp [indReal, hiL]
    have hfix_bound : ∀ hv : Fin n → Bool,
        minLitWires (fixSet (H_alive ω) hv (fun x => f (restrictBy (σ ω) β x))) ≤ Mnat := by
      intro hv
      let σ' : Fin n → Bool := fun i => σ ω i && decide (i ∈ L)
      let β' : Fin n → Bool := fun i => if i ∈ H_alive ω then hv i else β i
      have hfn_eq : fixSet (H_alive ω) hv (fun x => f (restrictBy (σ ω) β x)) =
          fun x => f (restrictBy σ' β' x) := by
        funext x
        dsimp only [fixSet]
        congr 1; funext i
        dsimp only [restrictBy, σ', β']
        by_cases hsi : σ ω i = true
        · by_cases hiH : i ∈ H
          · have hiHal : i ∈ H_alive ω := Finset.mem_filter.mpr ⟨hiH, hsi⟩
            have hnotL : i ∉ L := by
              intro hL; exact (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hiH).2
            simp only [hsi, hiHal, decide_eq_false hnotL, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte]
          · have hnotHal : i ∉ H_alive ω := fun hm => hiH (Finset.mem_filter.mp hm).1
            have hiL : i ∈ L := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun ht =>
                hiH (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩)⟩
            simp only [hsi, hnotHal, decide_eq_true hiL, Bool.and_true, ↓reduceIte]
        · have hnotHal : i ∉ H_alive ω := fun hm => hsi (Finset.mem_filter.mp hm).2
          have hsif : σ ω i = false := by cases h : σ ω i <;> simp_all
          simp only [hsif, Bool.false_and, Bool.false_eq_true, hnotHal, ↓reduceIte]
      rw [hfn_eq]
      exact minLitWires_restrictBy_le C hCe σ' β'
    have hL23 := cl22_lemma23_repaired (H_alive ω) (fun x => f (restrictBy (σ ω) β x)) Mnat hfix_bound
    have hL23_real : (minLitWires (fun x => f (restrictBy (σ ω) β x)) : ℝ) ≤
        (2 : ℝ) ^ h * (4 * (k : ℝ) * thresh + (h : ℝ)) := by
      have hcast : (minLitWires (fun x => f (restrictBy (σ ω) β x)) : ℝ) ≤
          (2 : ℝ) ^ (H_alive ω).card * ((Mnat : ℝ) + ((H_alive ω).card : ℝ)) := by
        exact_mod_cast hL23
      rw [hMnat_eq] at hcast
      have hpow_le : (2 : ℝ) ^ (H_alive ω).card ≤ (2 : ℝ) ^ h :=
        pow_le_pow_right₀ (by norm_num) (le_of_lt hH_lt)
      have hsum_le : X_light ω + ((H_alive ω).card : ℝ) ≤ 4 * (k : ℝ) * thresh + (h : ℝ) := by
        have hHr : ((H_alive ω).card : ℝ) ≤ (h : ℝ) := by exact_mod_cast (le_of_lt hH_lt)
        linarith
      have hXnn : 0 ≤ X_light ω + ((H_alive ω).card : ℝ) := by
        rw [← hMnat_eq]; positivity
      exact le_trans hcast (mul_le_mul hpow_le hsum_le hXnn (by positivity))
    have hgt := (Finset.mem_filter.mp hω).2
    linarith
  -- Step 1: Bound `Pr[E1] ≤ ℓ^(-c)` via `Lemma 22` applied to the restriction of `σ` to `H`.
  have hE1_le : (E1.card : ℝ) / (Fintype.card Ω : ℝ) ≤ (ℓ : ℝ) ^ (-c) := by
    let eH : Fin H.card ≃ H := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
    let σH : Ω → Fin H.card → Bool := fun ω j => σ ω (eH j).1
    have hσH : IsKWiseIndepBernoulli (max k h) p σH := by
      refine ⟨hσ.1, hσ.2.1, hσ.2.2.1, ?_⟩
      intro A hAK
      let A' : Finset (Fin n) := A.image fun j => (eH j).1
      have hinj : Function.Injective (fun j : Fin H.card => (eH j).1) :=
        Subtype.val_injective.comp eH.injective
      have hA'card : A'.card = A.card := Finset.card_image_of_injective A hinj
      have hfilt : (Finset.univ.filter fun ω : Ω => ∀ j ∈ A, σH ω j = true) =
          (Finset.univ.filter fun ω : Ω => ∀ i ∈ A', σ ω i = true) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A', Finset.mem_image, σH]
        constructor
        · rintro h1 _ ⟨j, hj, rfl⟩; exact h1 j hj
        · intro h1 j hj; exact h1 _ ⟨j, hj, rfl⟩
      rw [hfilt, ← hA'card]
      exact hσ.2.2.2 A' (by omega)
    have hE1_eq : E1 = Finset.univ.filter fun ω : Ω =>
        h ≤ (Finset.univ.filter fun j : Fin H.card => σH ω j = true).card := by
      ext ω
      simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard_eq : (H_alive ω).card =
          (Finset.univ.filter fun j : Fin H.card => σH ω j = true).card := by
        refine Finset.card_bij (fun i hi => eH.symm ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, σH]
          have hsi := (Finset.mem_filter.mp hi).2
          have heq : (eH (eH.symm ⟨i, (Finset.mem_filter.mp hi).1⟩)).1 = i :=
            congrArg Subtype.val (eH.apply_symm_apply _)
          rw [heq]; exact hsi
        · intro i₁ hi₁ i₂ hi₂ hEq
          have hsub := eH.symm.injective hEq
          exact congrArg Subtype.val hsub
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, σH] at hj
          refine ⟨(eH j).1, Finset.mem_filter.mpr ⟨(eH j).2, hj⟩, ?_⟩
          have : (⟨(eH j).1, (eH j).2⟩ : H) = eH j := rfl
          rw [this, eH.symm_apply_apply]
      rw [hcard_eq]
    rw [hE1_eq]
    have hL22 := cl22_lemma22_kwise_binom_tail (le_max_right k h) hσH
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial h : ℝ) := by exact_mod_cast Nat.factorial_pos h
    have hnum0 : 0 ≤ ((H.card : ℝ) * p) ^ h := pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hp0)) h
    have hdiv_le : ((H.card : ℝ) * p) ^ h / (Nat.factorial h : ℝ) ≤ ((H.card : ℝ) * p) ^ h :=
      div_le_self hnum0 hfac1
    have hpow_α : ((H.card : ℝ) * p) ^ h ≤ p ^ (α * (h : ℝ)) := by
      calc ((H.card : ℝ) * p) ^ h
          ≤ (p ^ α) ^ h := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hp0)) hHp_le h
        _ = (p ^ α) ^ (h : ℝ) := (Real.rpow_natCast _ h).symm
        _ = p ^ (α * (h : ℝ)) := (Real.rpow_mul (le_of_lt hp0) α (h : ℝ)).symm
    exact le_trans hL22 (le_trans hdiv_le (le_trans hpow_α hh_cond))
  -- Step 2: Bound `Pr[E2] ≤ ℓ^(-c)` via `Lemma 21` applied to light-variable weights.
  have hE2_le : (E2.card : ℝ) / (Fintype.card Ω : ℝ) ≤ (ℓ : ℝ) ^ (-c) := by
    let aL : Fin n → ℝ := fun i => if i ∈ L then (varWireCount C i : ℝ) else 0
    have ha0 : ∀ i, 0 ≤ aL i := fun i => by dsimp only [aL]; split_ifs <;> positivity
    have ham : ∀ i, aL i ≤ thresh := fun i => by
      dsimp only [aL]
      by_cases hiL : i ∈ L
      · rw [ite_eq_left hiL]
        have hlt := (Finset.mem_filter.mp hiL).2
        linarith
      · rw [ite_eq_right hiL]; exact le_of_lt hthresh_pos
    have hμ_le : p * ∑ i : Fin n, aL i ≤ thresh := by
      have hsum_le : ∑ i : Fin n, aL i ≤ (ℓ : ℝ) := by
        calc ∑ i : Fin n, aL i
            ≤ ∑ i : Fin n, (varWireCount C i : ℝ) := Finset.sum_le_sum fun i _ => by
              dsimp only [aL]; split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
          _ = (ℓ : ℝ) := by rw [← Nat.cast_sum, ← litWireCount_eq_sum_varWireCount C, hCw]
      have hp_le_pow : p ≤ p ^ (1 - α) := by
        calc p = p ^ (1 : ℝ) := (Real.rpow_one p).symm
          _ ≤ p ^ (1 - α) := Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (by linarith)
      calc p * ∑ i : Fin n, aL i
          ≤ p * (ℓ : ℝ) := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hp0)
        _ ≤ p ^ (1 - α) * (ℓ : ℝ) := mul_le_mul_of_nonneg_right hp_le_pow (le_of_lt hℓpos)
    have hσk : IsKWiseIndepBernoulli k p σ :=
      ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun A hA => hσ.2.2.2 A (le_trans hA (le_max_left k h))⟩
    have hpos_mμ : 0 < thresh + p * ∑ i : Fin n, aL i :=
      add_pos_of_pos_of_nonneg hthresh_pos (mul_nonneg (le_of_lt hp0) (Finset.sum_nonneg fun i _ => ha0 i))
    have hL21 := cl22_lemma21_kwise_weighted_tail hk hσk aL ha0 ham hpos_mμ
    have hE2_sub : E2 ⊆ Finset.univ.filter fun ω : Ω =>
        2 * (k : ℝ) * (thresh + p * ∑ i : Fin n, aL i) ≤ ∑ i : Fin n, aL i * indReal (σ ω i) := by
      intro ω hω
      simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hcmp : 2 * (k : ℝ) * (thresh + p * ∑ i : Fin n, aL i) ≤ 4 * (k : ℝ) * thresh := by
        nlinarith
      exact le_trans hcmp hω
    have h2k_le : 1 / (2 : ℝ) ^ k ≤ (ℓ : ℝ) ^ (-c) := by
      rw [Real.rpow_neg (le_of_lt hℓpos), one_div]
      exact (inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos hℓpos c)).mpr hk_cond
    have hcard_le : (E2.card : ℝ) / (Fintype.card Ω : ℝ) ≤
        ((Finset.univ.filter fun ω : Ω =>
            2 * (k : ℝ) * (thresh + p * ∑ i : Fin n, aL i) ≤
              ∑ i : Fin n, aL i * indReal (σ ω i)).card : ℝ) / (Fintype.card Ω : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hE2_sub) (le_of_lt hΩreal)
    exact le_trans hcard_le (le_trans hL21 h2k_le)
  -- Union bound: `Pr[bad] ≤ Pr[E1] + Pr[E2] ≤ 2 * ℓ^(-c)`.
  have hunion : (bad.card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) := by
    have hnat : bad.card ≤ E1.card + E2.card :=
      le_trans (Finset.card_le_card hbad_sub) (Finset.card_union_le E1 E2)
    exact_mod_cast hnat
  have hbad_eq : bad = Finset.univ.filter (fun ω : Ω =>
      (2 : ℝ) ^ h * (4 * (k : ℝ) * p ^ (1 - α) * (ℓ : ℝ) + (h : ℝ)) <
        (minLitWires (fun x => f (restrictBy (σ ω) β x)) : ℝ)) := by
    ext ω
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, thresh]
    rw [mul_assoc (4 * (k : ℝ))]
  rw [← hbad_eq]
  calc (bad.card : ℝ) / (Fintype.card Ω : ℝ)
      ≤ ((E1.card : ℝ) + (E2.card : ℝ)) / (Fintype.card Ω : ℝ) :=
        div_le_div_of_nonneg_right hunion (le_of_lt hΩreal)
    _ = (E1.card : ℝ) / (Fintype.card Ω : ℝ) + (E2.card : ℝ) / (Fintype.card Ω : ℝ) :=
        add_div _ _ _
    _ ≤ (ℓ : ℝ) ^ (-c) + (ℓ : ℝ) ^ (-c) := add_le_add hE1_le hE2_le
    _ = 2 * (ℓ : ℝ) ^ (-c) := by ring

/-- **Joint `(σ, β)` Pseudorandom Wire Shrinkage (`CL '22` `Lemma 15` / `Lemma 24`):**
averages `cl22_lemma15_24_pseudorandom_wire_shrinkage` over all random fillers `β ∈ {0, 1}^n`,
giving the exact joint-distribution bound over `Ω × (Fin n → Bool)`. -/
theorem cl22_lemma15_24_averaged_over_beta {Ω : Type*} [Fintype Ω] {n k h : Nat}
    (hk : 1 ≤ k) {p α c : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hα0 : 0 < α)
    {σ : Ω → Fin n → Bool}
    (hσ : IsKWiseIndepBernoulli (max k h) p σ)
    (f : (Fin n → Bool) → Bool)
    (hℓ2 : 2 ≤ minLitWires f)
    (hk_cond : ((minLitWires f : ℝ) ^ c) ≤ (2 : ℝ) ^ k)
    (hh_cond : p ^ (α * (h : ℝ)) ≤ (minLitWires f : ℝ) ^ (-c)) :
    let ℓ := minLitWires f
    ((Finset.univ.filter fun pωβ : Ω × (Fin n → Bool) =>
        (2 : ℝ) ^ h * (4 * (k : ℝ) * p ^ (1 - α) * (ℓ : ℝ) + (h : ℝ)) <
          (minLitWires (fun x => f (restrictBy (σ pωβ.1) pωβ.2 x)) : ℝ)).card : ℝ) /
      (Fintype.card (Ω × (Fin n → Bool)) : ℝ) ≤ 2 * (ℓ : ℝ) ^ (-c) := by
  intro ℓ
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hσ.1
  have hBpos : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; positivity
  have hsplit :
      ((Finset.univ.filter fun pωβ : Ω × (Fin n → Bool) =>
          (2 : ℝ) ^ h * (4 * (k : ℝ) * p ^ (1 - α) * (ℓ : ℝ) + (h : ℝ)) <
            (minLitWires (fun x => f (restrictBy (σ pωβ.1) pωβ.2 x)) : ℝ)).card : ℝ) =
      ∑ β : Fin n → Bool,
        ((Finset.univ.filter fun ω : Ω =>
          (2 : ℝ) ^ h * (4 * (k : ℝ) * p ^ (1 - α) * (ℓ : ℝ) + (h : ℝ)) <
            (minLitWires (fun x => f (restrictBy (σ ω) β x)) : ℝ)).card : ℝ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right, Nat.cast_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.card_filter]
  rw [hsplit, Fintype.card_prod, Nat.cast_mul, Finset.sum_div]
  have hterm : ∀ β : Fin n → Bool,
      ((Finset.univ.filter fun ω : Ω =>
          (2 : ℝ) ^ h * (4 * (k : ℝ) * p ^ (1 - α) * (ℓ : ℝ) + (h : ℝ)) <
            (minLitWires (fun x => f (restrictBy (σ ω) β x)) : ℝ)).card : ℝ) /
        ((Fintype.card Ω : ℝ) * (Fintype.card (Fin n → Bool) : ℝ)) ≤
      (2 * (ℓ : ℝ) ^ (-c)) / (Fintype.card (Fin n → Bool) : ℝ) := by
    intro β
    rw [← div_div]
    exact div_le_div_of_nonneg_right
      (cl22_lemma15_24_pseudorandom_wire_shrinkage hk hp0 hp1 hα0 hσ f hℓ2 hk_cond hh_cond β)
      (le_of_lt hBpos)
  calc ∑ β : Fin n → Bool,
        ((Finset.univ.filter fun ω : Ω =>
            (2 : ℝ) ^ h * (4 * (k : ℝ) * p ^ (1 - α) * (ℓ : ℝ) + (h : ℝ)) <
              (minLitWires (fun x => f (restrictBy (σ ω) β x)) : ℝ)).card : ℝ) /
          ((Fintype.card Ω : ℝ) * (Fintype.card (Fin n → Bool) : ℝ))
      ≤ ∑ _β : Fin n → Bool, (2 * (ℓ : ℝ) ^ (-c)) / (Fintype.card (Fin n → Bool) : ℝ) :=
        Finset.sum_le_sum fun β _ => hterm β
    _ = (Fintype.card (Fin n → Bool) : ℝ) *
          ((2 * (ℓ : ℝ) ^ (-c)) / (Fintype.card (Fin n → Bool) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 2 * (ℓ : ℝ) ^ (-c) := mul_div_cancel₀ _ (ne_of_gt hBpos)

/-- **Zero-Black-Box Instantiation of `Lemma 15` with `polyHashSelection`:**
instantiates `cl22_lemma15_24_averaged_over_beta` with the explicit polynomial-hash generator
`polyHashSelection q (max k h) n t` (seed length `polyHashSeedBits q (max k h) = max k h * clog 2 q`),
eliminating the paper's external `[6, Lemma 18]` dependency completely. -/
theorem cl22_lemma15_explicit_polyHash_instantiation {q n k h t : Nat} [hq : Fact q.Prime]
    (hk : 1 ≤ k) (hKq : max k h ≤ q) (hnq : n ≤ q) (ht0 : 1 ≤ t) (htq : t ≤ q)
    {α c : ℝ} (hα0 : 0 < α)
    (f : (Fin n → Bool) → Bool) (hℓ2 : 2 ≤ minLitWires f)
    (hk_cond : ((minLitWires f : ℝ) ^ c) ≤ (2 : ℝ) ^ k)
    (hh_cond : ((t : ℝ) / (q : ℝ)) ^ (α * (h : ℝ)) ≤ (minLitWires f : ℝ) ^ (-c)) :
    let K := max k h
    let p : ℝ := (t : ℝ) / (q : ℝ)
    let ℓ := minLitWires f
    IsKWiseIndepBernoulli K p (polyHashSelection q K n t) ∧
    polyHashSeedBits q K = K * Nat.clog 2 q ∧
    ((Finset.univ.filter fun pωβ : (Fin K → ZMod q) × (Fin n → Bool) =>
        (2 : ℝ) ^ h * (4 * (k : ℝ) * p ^ (1 - α) * (ℓ : ℝ) + (h : ℝ)) <
          (minLitWires (fun x => f (restrictBy (polyHashSelection q K n t pωβ.1) pωβ.2 x)) : ℝ)).card : ℝ) /
      (Fintype.card ((Fin K → ZMod q) × (Fin n → Bool)) : ℝ) ≤ 2 * (ℓ : ℝ) ^ (-c) := by
  intro K p ℓ
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.out.pos
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht0
  have hp0 : 0 < p := div_pos htpos hqpos
  have hp1 : p ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast htq)
  have hK1 : 1 ≤ K := le_trans hk (le_max_left k h)
  have hσ := polyHashSelection_kwise_indep (n := n) (t := t) hK1 hKq hnq htq
  exact ⟨hσ, rfl,
    cl22_lemma15_24_averaged_over_beta hk hp0 hp1 hα0 hσ f hℓ2 hk_cond hh_cond⟩

end PNP.CL22PseudorandomWireShrinkageTheorem
