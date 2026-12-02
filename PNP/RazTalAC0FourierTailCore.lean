/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ForrelationQuantumQueryCore
import PNP.PRSTExpanderSwitchingLemmaCore

/-!
# Boolean Fourier `L_{1, 2}` Tail Bounds for `AC⁰` and Raz–Tal Stopped-Walk Pseudorandomness

This module establishes the Fourier-analytic and switching-lemma engine of the Raz–Tal
(*STOC 2019* / *J. ACM* 2022) separation of `BQP` from `PH`, completely unconditionally:

1. **Exact Boolean Fourier Analysis on `α → Bool`:**
   Defines parity characters `fourierChar`, Fourier coefficients `fourierCoeff`, and level-`k`
   `L₁` Fourier weight `fourierL1Level`. Proves exact character orthogonality (`fourierChar_orthog`),
   Fourier inversion (`fourier_inversion`), Parseval's identity (`parseval_identity`), and the
   Cauchy–Schwarz level bound `L_{1, k}(f) ≤ (√|α|)^k` (`fourierL1Level_le_sqrt_pow`) for every
   `[-1, 1]`-valued function `f`.
2. **Multilinear Extension & Raz–Tal Random-Restriction Shift Identity (Lemma 4.2):**
   Defines `multilinearExt f w = ∑_x roundPMF w x * f x` and proves both exact Fourier expansion
   (`multilinearExt_eq_fourier`) and the random-restriction shift decomposition
   (`multilinearExt_shift_eq_expect_restrict`): for any `w, y : α → ℝ`,
   `multilinearExt f (w + y) = ∑_ρ shiftRestrictPMF w ρ * multilinearExt (restrictFn f ρ) (2 • y)`.
3. **Raz–Tal `t`-Step Stopped-Walk Pseudorandomness (`raztal_stopped_walk_fooling`):**
   Combines the shift identity with `ForrelationQuantumQueryCore`'s stopped-walk increment bounds
   (`stepZ_expect_zero`, `stepZ_cov_bound`, `stepZ_linf_bound`) and Parseval Cauchy–Schwarz on
   levels `k ≥ 3` to prove that any `[-1, 1]`-valued function `f` whose partial restrictions all
   satisfy `L_{1, 2}(f|_ρ) ≤ L₂` has distinguishing bias at most
   `8 · ε(n) · L₂ / √(2^n) + 1 / (8 √(2^n))` between `forrPMF n` and uniform.
4. **Decision Trees, Exact `L_{1, k}` Bound, and DNF Conversion:**
   Defines binary decision trees `DecisionTree m`, proves the exact inductive level-`k` bound
   `L_{1, k}(T) ≤ C(depth(T), k)` (`decisionTree_fourierL1Level_le`), and converts decision trees
   to width-bounded DNFs (`dtToDNF`, `dtToNegDNF`) compatible with `PRSTExpanderSwitchingLemmaCore`.
5. **Unbounded Fan-In `AC⁰` Formulas, Multi-Round Switching, and `L_{1, 2}` Tail Bounds:**
   Defines unbounded fan-in formulas `AC0Formula m` (and unrolling of general `AC⁰` DAGs `AC0DAG`),
   builds explicit canonical decision trees (`buildCDT`) from `PRSTExpanderSwitchingLemmaCore`,
   proves multi-round Håstad switching by exact `(U₁, U₂, a)` triple double-counting
   (`ac0_multi_round_switching`), and applies Jensen's inequality over `RSpace m ℓ` to derive the
   unconditional `AC⁰` level-2 Fourier bound (`ac0_fourier_l1_level2_bound`):
   `L_{1, 2}(C) ≤ 4 · (32 r)^{2 d} · (r² + 1)` with `r = max (max w 1) (log₂(d · S · m² + 1) + 1)`.
6. **`AC⁰` Fooling & Concrete Forrelation Promise Counterexamples:**
   Unites the `L_{1, 2}` bound, stopped-walk pseudorandomness, reverse Markov on `forrPMF`, and
   uniform Chebyshev on `Φ²` to prove `raztal_ac0_fooling_forrelation` and
   `exists_forrelation_promise_counterexample`.

## References

- Ran Raz and Avishay Tal (2022), *Oracle Separation of `BQP` and `PH`*, J. ACM 69(4):1–21
  (`doi:10.1145/3530258`); preliminary version in STOC 2019, pp. 13–23
  (`doi:10.1145/3313276.3316315`).
- Avishay Tal (2017), *Tight Bounds on the Fourier Spectrum of `AC⁰`*, CCC 2017, 15:1–15:31
  (`doi:10.4230/LIPIcs.CCC.2017.15`).
- Johan Håstad (1986), *Almost Optimal Lower Bounds for Small Depth Circuits*, STOC 1986,
  pp. 6–20 (`doi:10.1145/12130.12132`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RazTalAC0FourierTailCore

open scoped BigOperators
open PNP.ForrelationQuantumQueryCore
open PNP.PRSTExpanderSwitchingLemmaCore (SLit STerm SDNF evalTerm evalDNF IsWidthDNF
  firstLive freeVars updates stagePairs queryCount walkValue walkValue_correct
  RSpace restrictOf card_RSpace restrictOf_eq_none multiBadSet prst_multi_switching_lemma)
open PNP.ExpanderRestrictionAndTseitinCore (EdgeRestriction completeWith freeEdges
  freeEdges_nodup)
open PNP.FiniteSearch (Assignment)

/-! ## Section 1: Exact Boolean Fourier Analysis on `α → Bool` -/

/-- Boolean Fourier parity character `χ_S(x) = ∏_{a ∈ S} (-1)^{x_a}` on `α → Bool`. -/
def fourierChar {α : Type} (S : Finset α) (x : α → Bool) : ℝ :=
  ∏ a ∈ S, boolSign (x a)

/-- `fourierChar ∅ x = 1`. -/
@[simp] theorem fourierChar_empty {α : Type} (x : α → Bool) : fourierChar (∅ : Finset α) x = 1 := by
  simp [fourierChar]

/-- `fourierChar S x ^ 2 = 1`. -/
@[simp] theorem fourierChar_sq {α : Type} (S : Finset α) (x : α → Bool) :
    fourierChar S x ^ 2 = 1 := by
  unfold fourierChar
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun a _ => boolSign_sq (x a)

/-- `|fourierChar S x| = 1`. -/
@[simp] theorem abs_fourierChar {α : Type} (S : Finset α) (x : α → Bool) :
    |fourierChar S x| = 1 := by
  unfold fourierChar
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun a _ => abs_boolSign (x a)

/-- Product of two Fourier characters equals the character of their symmetric difference. -/
theorem fourierChar_mul {α : Type} [DecidableEq α] (S T : Finset α) (x : α → Bool) :
    fourierChar S x * fourierChar T x = fourierChar (symmDiff S T) x := by
  have hdisj1 : Disjoint (S \ T) (S ∩ T) :=
    Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hdisj2 : Disjoint (T \ S) (S ∩ T) :=
    Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hdisj3 : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have hprodS : ∏ a ∈ S, boolSign (x a) =
      (∏ a ∈ S \ T, boolSign (x a)) * ∏ a ∈ S ∩ T, boolSign (x a) := by
    conv_lhs => rw [hS]
    exact Finset.prod_union hdisj1
  have hprodT : ∏ a ∈ T, boolSign (x a) =
      (∏ a ∈ T \ S, boolSign (x a)) * ∏ a ∈ S ∩ T, boolSign (x a) := by
    conv_lhs => rw [hT]
    exact Finset.prod_union hdisj2
  unfold fourierChar
  rw [hprodS, hprodT, hsd, Finset.prod_union hdisj3]
  have hinter : (∏ a ∈ S ∩ T, boolSign (x a)) * (∏ a ∈ S ∩ T, boolSign (x a)) = 1 := by
    rw [← sq]; exact fourierChar_sq (S ∩ T) x
  calc
    ((∏ a ∈ S \ T, boolSign (x a)) * ∏ a ∈ S ∩ T, boolSign (x a)) *
        ((∏ a ∈ T \ S, boolSign (x a)) * ∏ a ∈ S ∩ T, boolSign (x a))
        = ((∏ a ∈ S \ T, boolSign (x a)) * ∏ a ∈ T \ S, boolSign (x a)) *
          ((∏ a ∈ S ∩ T, boolSign (x a)) * ∏ a ∈ S ∩ T, boolSign (x a)) := by ring
    _ = (∏ a ∈ S \ T, boolSign (x a)) * ∏ a ∈ T \ S, boolSign (x a) := by rw [hinter, mul_one]

/-- Expectation of a single Fourier character vanishes unless `S = ∅`. -/
theorem uniformExpect_fourierChar {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) :
    uniformExpect (fun x : α → Bool => fourierChar S x) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp [uniformExpect_const]
  · rw [ite_eq_right hS]
    obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hsum : ∑ x : α → Bool, fourierChar S x = 0 := by
      have hrew : ∀ x : α → Bool,
          fourierChar S x = ∏ a : α, (if a ∈ S then boolSign (x a) else 1) := by
        intro x; unfold fourierChar
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun (a : α) (b : Bool) => if a ∈ S then boolSign b else 1)]
      apply Finset.prod_eq_zero (Finset.mem_univ a₀)
      simp [ha₀, boolSign]
    simp [uniformExpect, hsum]

/-- Exact orthogonality of Boolean Fourier characters: `𝔼[χ_S χ_T] = δ_{S, T}`. -/
theorem fourierChar_orthog {α : Type} [Fintype α] [DecidableEq α] (S T : Finset α) :
    uniformExpect (fun x : α → Bool => fourierChar S x * fourierChar T x) =
      if S = T then 1 else 0 := by
  simp_rw [fourierChar_mul]
  rw [uniformExpect_fourierChar]
  have hiff : symmDiff S T = ∅ ↔ S = T := symmDiff_eq_bot
  simp only [hiff]

/-- Exact Fourier coefficient `f̂(S) = 𝔼_x[f(x) χ_S(x)]` of `f : (α → Bool) → ℝ`. -/
noncomputable def fourierCoeff {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → ℝ)
    (S : Finset α) : ℝ :=
  uniformExpect (fun x : α → Bool => f x * fourierChar S x)

/-- `f̂(∅) = 𝔼[f]`. -/
@[simp] theorem fourierCoeff_empty {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → ℝ) :
    fourierCoeff f ∅ = uniformExpect f := by
  simp [fourierCoeff]

/-- Bound `|f̂(S)| ≤ 1` whenever `∀ x, |f x| ≤ 1`. -/
theorem abs_fourierCoeff_le_one {α : Type} [Fintype α] [DecidableEq α] {f : (α → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (S : Finset α) : |fourierCoeff f S| ≤ 1 := by
  unfold fourierCoeff
  calc
    |uniformExpect (fun x => f x * fourierChar S x)|
        ≤ uniformExpect (fun x => |f x * fourierChar S x|) := abs_uniformExpect_le _
    _ ≤ uniformExpect (fun _ : α → Bool => (1 : ℝ)) := by
          apply uniformExpect_mono; intro x
          rw [abs_mul, abs_fourierChar, mul_one]; exact hf x
    _ = 1 := uniformExpect_const 1

/-- Dual character orthogonality: `∑_S χ_S(x) χ_S(y) = 2^{|α|} · δ_{x, y}`. -/
theorem sum_fourierChar_mul {α : Type} [Fintype α] [DecidableEq α] (x y : α → Bool) :
    ∑ S : Finset α, fourierChar S x * fourierChar S y =
      if x = y then (Fintype.card (α → Bool) : ℝ) else 0 := by
  have hterm : ∀ S : Finset α,
      fourierChar S x * fourierChar S y = ∏ a ∈ S, (boolSign (x a) * boolSign (y a)) := by
    intro S; unfold fourierChar; rw [Finset.prod_mul_distrib]
  simp_rw [hterm]
  have hprod :
      ∑ S : Finset α, ∏ a ∈ S, (boolSign (x a) * boolSign (y a)) =
        ∏ a : α, (1 + boolSign (x a) * boolSign (y a)) := by
    have hcomm : ∏ a : α, (1 + boolSign (x a) * boolSign (y a)) =
        ∏ a : α, (boolSign (x a) * boolSign (y a) + 1) :=
      Finset.prod_congr rfl fun a _ => add_comm _ _
    rw [hcomm, Finset.prod_add (fun a => boolSign (x a) * boolSign (y a)) (fun _ : α => (1 : ℝ))
      (Finset.univ : Finset α)]
    have hpow : (Finset.univ : Finset α).powerset = Finset.univ := by ext S; simp
    rw [hpow]
    apply Finset.sum_congr rfl; intro S _
    simp
  rw [hprod]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl]
    have h2 : ∀ a : α, (1 : ℝ) + boolSign (x a) * boolSign (x a) = 2 := by
      intro a; rw [boolSign_mul_self]; norm_num
    simp_rw [h2, Finset.prod_const, Finset.card_univ]
    simp [Fintype.card_fun]
  · rw [ite_eq_right hxy]
    have hex : ∃ a : α, x a ≠ y a := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨a₀, ha₀⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ a₀)
    cases hx : x a₀ <;> cases hy : y a₀
    · exact absurd (hx.trans hy.symm) ha₀
    · norm_num [boolSign]
    · norm_num [boolSign]
    · exact absurd (hx.trans hy.symm) ha₀

/-- **Exact Boolean Fourier Inversion Formula:**
`f(x) = ∑_S f̂(S) χ_S(x)` for every function `f : (α → Bool) → ℝ`. -/
theorem fourier_inversion {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → ℝ)
    (x : α → Bool) :
    ∑ S : Finset α, fourierCoeff f S * fourierChar S x = f x := by
  unfold fourierCoeff uniformExpect
  have hrew : ∀ S : Finset α,
      ((Fintype.card (α → Bool) : ℝ)⁻¹ * ∑ y : α → Bool, f y * fourierChar S y) *
        fourierChar S x =
      (Fintype.card (α → Bool) : ℝ)⁻¹ *
        ∑ y : α → Bool, f y * (fourierChar S y * fourierChar S x) := by
    intro S; rw [mul_assoc, Finset.sum_mul]; congr 1; apply Finset.sum_congr rfl; intro y _; ring
  simp_rw [hrew, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ y : α → Bool,
      ∑ S : Finset α, f y * (fourierChar S y * fourierChar S x) =
        if y = x then f y * (Fintype.card (α → Bool) : ℝ) else 0 := by
    intro y; rw [← Finset.mul_sum, sum_fourierChar_mul]; split_ifs <;> ring
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ x (fun y => f y * (Fintype.card (α → Bool) : ℝ)),
    ite_eq_left (Finset.mem_univ x)]
  have hpos : (Fintype.card (α → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hpos]

/-- **Parseval's Identity:** `∑_S f̂(S)² = 𝔼_x[f(x)²]`. -/
theorem parseval_identity {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → ℝ) :
    ∑ S : Finset α, fourierCoeff f S ^ 2 = uniformExpect (fun x : α → Bool => f x ^ 2) := by
  have h1 : ∀ x : α → Bool, f x ^ 2 =
      ∑ S : Finset α, ∑ T : Finset α,
        (fourierCoeff f S * fourierCoeff f T) * (fourierChar S x * fourierChar T x) := by
    intro x
    rw [sq, ← fourier_inversion f x]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro S _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro T _; ring
  simp_rw [h1]
  have hswap :
      uniformExpect (fun x : α → Bool =>
        ∑ S : Finset α, ∑ T : Finset α,
          (fourierCoeff f S * fourierCoeff f T) * (fourierChar S x * fourierChar T x)) =
      ∑ S : Finset α, ∑ T : Finset α,
        (fourierCoeff f S * fourierCoeff f T) *
          uniformExpect (fun x : α → Bool => fourierChar S x * fourierChar T x) := by
    unfold uniformExpect
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S _
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro T _
    rw [← Finset.mul_sum]; ring
  rw [hswap]
  simp_rw [fourierChar_orthog]
  symm
  apply Finset.sum_congr rfl; intro S _
  simp [sq]

/-- Level-`k` Fourier `L₁` norm `L_{1, k}(f) = ∑_{|S| = k} |f̂(S)|`. -/
noncomputable def fourierL1Level {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → ℝ)
    (k : Nat) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => S.card = k), |fourierCoeff f S|

/-- `fourierL1Level f k` is always nonnegative. -/
theorem fourierL1Level_nonneg {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → ℝ)
    (k : Nat) : 0 ≤ fourierL1Level f k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Elementary Cauchy–Schwarz inequality on a finite set: `(∑_{i ∈ s} a_i)² ≤ |s| · ∑_{i ∈ s} a_i²`. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
        2 * (s.card : ℝ) * (∑ i ∈ s, a i ^ 2) - 2 * (∑ i ∈ s, a i) ^ 2 := by
    have hterm : ∀ i j : ι, (a i - a j) ^ 2 = a i ^ 2 + a j ^ 2 - 2 * (a i * a j) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, sq (∑ i ∈ s, a i)]
    ring
  linarith

/-- Elementary binomial bound `m.choose k ≤ m ^ k`. -/
theorem nat_choose_le_pow (m : Nat) : ∀ k : Nat, m.choose k ≤ m ^ k
  | 0 => by simp
  | k + 1 => by
      by_cases hkm : k + 1 ≤ m
      · have h1 := Nat.choose_succ_right_eq m k
        have h2 := nat_choose_le_pow m k
        have h3 : m.choose (k + 1) ≤ m.choose (k + 1) * (k + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        calc
          m.choose (k + 1) ≤ m.choose (k + 1) * (k + 1) := h3
          _ = m.choose k * (m - k) := h1
          _ ≤ m.choose k * m := Nat.mul_le_mul_left _ (Nat.sub_le m k)
          _ ≤ m ^ k * m := Nat.mul_le_mul_right _ h2
          _ = m ^ (k + 1) := (pow_succ m k).symm
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

/-- Parseval + Cauchy–Schwarz level-`k` bound: for any `[-1, 1]`-valued `f`,
`L_{1, k}(f) ≤ (√|α|)^k`. -/
theorem fourierL1Level_le_sqrt_pow {α : Type} [Fintype α] [DecidableEq α]
    {f : (α → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) (k : Nat) :
    fourierL1Level f k ≤ (Real.sqrt (Fintype.card α : ℝ)) ^ k := by
  let L : Finset (Finset α) := (Finset.univ : Finset (Finset α)).filter (fun S => S.card = k)
  have hLcard : L.card = (Fintype.card α).choose k := by
    have heq : L = (Finset.univ : Finset α).powersetCard k := by
      ext S; simp [L, Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ]
  have hsum_sq : ∑ S ∈ L, |fourierCoeff f S| ^ 2 ≤ 1 := by
    calc
      ∑ S ∈ L, |fourierCoeff f S| ^ 2 = ∑ S ∈ L, fourierCoeff f S ^ 2 := by
            simp_rw [sq_abs]
      _ ≤ ∑ S : Finset α, fourierCoeff f S ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun S => sq_nonneg _
      _ = uniformExpect (fun x => f x ^ 2) := parseval_identity f
      _ ≤ uniformExpect (fun _ : α → Bool => (1 : ℝ)) := by
            apply uniformExpect_mono; intro x
            have h1 := abs_le.mp (hf x); nlinarith
      _ = 1 := uniformExpect_const 1
  have hsq : fourierL1Level f k ^ 2 ≤ ((Real.sqrt (Fintype.card α : ℝ)) ^ k) ^ 2 := by
    calc
      fourierL1Level f k ^ 2
          ≤ (L.card : ℝ) * ∑ S ∈ L, |fourierCoeff f S| ^ 2 :=
            sq_sum_le_card_mul_sum_sq L (fun S => |fourierCoeff f S|)
      _ ≤ (L.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)
      _ = ((Fintype.card α).choose k : ℝ) := by rw [mul_one, hLcard]
      _ ≤ ((Fintype.card α : ℝ)) ^ k := by exact_mod_cast nat_choose_le_pow (Fintype.card α) k
      _ = ((Real.sqrt (Fintype.card α : ℝ)) ^ k) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hnn : 0 ≤ (Real.sqrt (Fintype.card α : ℝ)) ^ k := by positivity
  nlinarith [fourierL1Level_nonneg f k]

/-- Trivial level-2 bound `L_{1, 2}(f) ≤ |α|²` for any `[-1, 1]`-valued `f`. -/
theorem fourierL1Level_two_le_sq {α : Type} [Fintype α] [DecidableEq α]
    {f : (α → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    fourierL1Level f 2 ≤ (Fintype.card α : ℝ) ^ 2 := by
  let L : Finset (Finset α) := (Finset.univ : Finset (Finset α)).filter (fun S => S.card = 2)
  have hLcard : L.card = (Fintype.card α).choose 2 := by
    have heq : L = (Finset.univ : Finset α).powersetCard 2 := by
      ext S; simp [L, Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ]
  calc
    fourierL1Level f 2 ≤ ∑ _S ∈ L, (1 : ℝ) :=
          Finset.sum_le_sum fun S _ => abs_fourierCoeff_le_one hf S
    _ = ((Fintype.card α).choose 2 : ℝ) := by simp [hLcard]
    _ ≤ (Fintype.card α : ℝ) ^ 2 := by exact_mod_cast nat_choose_le_pow (Fintype.card α) 2

/-- Level-`k` Fourier `L₁` norm is invariant under coordinate re-indexing by an equivalence `e`. -/
theorem fourierL1Level_comp_equiv {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (f : (β → Bool) → ℝ) (k : Nat) :
    fourierL1Level (fun x : α → Bool => f (fun b => x (e.symm b))) k = fourierL1Level f k := by
  let eSet : Finset α ≃ Finset β := Equiv.finsetCongr e
  let eFun : (α → Bool) ≃ (β → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have hcoeff : ∀ S : Finset α,
      fourierCoeff (fun x : α → Bool => f (fun b => x (e.symm b))) S =
        fourierCoeff f (eSet S) := by
    intro S
    unfold fourierCoeff uniformExpect
    have hcard : Fintype.card (α → Bool) = Fintype.card (β → Bool) := Fintype.card_congr eFun
    rw [hcard]
    congr 1
    rw [← Equiv.sum_comp eFun.symm]
    apply Finset.sum_congr rfl; intro y _
    have hfun : (fun b : β => (eFun.symm y) (e.symm b)) = y := by
      funext b; simp [eFun]
    dsimp only
    rw [hfun]
    congr 1
    unfold fourierChar
    have heq : eSet S = S.map e.toEmbedding := rfl
    rw [heq, Finset.prod_map]
    apply Finset.prod_congr rfl; intro a _
    simp [eFun]
  unfold fourierL1Level
  refine Finset.sum_bij (fun S _ => eSet S) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    change (S.map e.toEmbedding).card = k
    rw [Finset.card_map]; exact hS
  · intro S₁ _ S₂ _ h; exact eSet.injective h
  · intro T hT
    refine ⟨eSet.symm T, ?_, eSet.apply_symm_apply T⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    change (T.map e.symm.toEmbedding).card = k
    rw [Finset.card_map]; exact hT
  · intro S _; rw [hcoeff S]

/-! ## Section 2: Multilinear Extension & Raz–Tal Random-Restriction Shift Identity -/

/-- Multilinear extension `f̃(w) = ∑_x roundPMF w x * f x` of `f : (α → Bool) → ℝ`. -/
noncomputable def multilinearExt {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → ℝ)
    (w : α → ℝ) : ℝ :=
  ∑ x : α → Bool, roundPMF w x * f x

/-- Exact Fourier expansion of `multilinearExt`:
`multilinearExt f w = ∑_S f̂(S) ∏_{a ∈ S} w_a`. -/
theorem multilinearExt_eq_fourier {α : Type} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → ℝ) (w : α → ℝ) :
    multilinearExt f w = ∑ S : Finset α, fourierCoeff f S * ∏ a ∈ S, w a := by
  unfold multilinearExt
  have h1 : ∀ x : α → Bool,
      roundPMF w x * f x =
        ∑ S : Finset α, fourierCoeff f S * (roundPMF w x * fourierChar S x) := by
    intro x
    conv_lhs => rw [← fourier_inversion f x]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S _; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  rw [← Finset.mul_sum]
  congr 1
  exact roundPMF_expect_prod w S

/-- At `w = 0`, `multilinearExt f 0 = uniformExpect f`. -/
theorem multilinearExt_zero {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → ℝ) :
    multilinearExt f (fun _ => 0) = uniformExpect f := by
  rw [multilinearExt_eq_fourier, Finset.sum_eq_single (∅ : Finset α)]
  · simp
  · intro S _ hne
    obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    rw [Finset.prod_eq_zero ha₀ rfl, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Partial restriction completion `completeAssign ρ y a = (ρ a).getD (y a)`. -/
def completeAssign {α : Type} (ρ : α → Option Bool) (y : α → Bool) : α → Bool :=
  fun a => (ρ a).getD (y a)

/-- Restricted real-valued function `f|_ρ(y) = f (completeAssign ρ y)`. -/
def restrictFn {α : Type} (f : (α → Bool) → ℝ) (ρ : α → Option Bool) (y : α → Bool) : ℝ :=
  f (completeAssign ρ y)

/-- Single-coordinate weight for `shiftRestrictPMF` at center value `w : ℝ`. -/
noncomputable def shiftCoordWeight (w : ℝ) : Option Bool → ℝ
  | none => (1 / 2 : ℝ)
  | some false => 1 / 4 + w / 2
  | some true => 1 / 4 - w / 2

/-- Single-coordinate character factor under restriction `o : Option Bool` evaluated at `2 * y`. -/
def shiftCharFactor (y : ℝ) : Option Bool → ℝ
  | none => 2 * y
  | some b => boolSign b

/-- Random-restriction PMF for the Raz–Tal shift identity at center `w ∈ [-1/2, 1/2]^α`:
each coordinate independently stays free (`none`) with probability `1/2`, is fixed to `false`
(`+1`) with probability `1/4 + w_a / 2`, or is fixed to `true` (`-1`) with probability
`1/4 - w_a / 2`. -/
noncomputable def shiftRestrictPMF {α : Type} [Fintype α] (w : α → ℝ) (ρ : α → Option Bool) : ℝ :=
  ∏ a : α, shiftCoordWeight (w a) (ρ a)

/-- `shiftRestrictPMF w ρ ≥ 0` whenever `∀ a, |w a| ≤ 1 / 2`. -/
theorem shiftRestrictPMF_nonneg {α : Type} [Fintype α] {w : α → ℝ}
    (hw : ∀ a, |w a| ≤ 1 / 2) (ρ : α → Option Bool) :
    0 ≤ shiftRestrictPMF w ρ := by
  apply Finset.prod_nonneg; intro a _
  have h := abs_le.mp (hw a)
  cases ρ a with
  | none => norm_num [shiftCoordWeight]
  | some b => cases b <;> (simp only [shiftCoordWeight]; linarith)

/-- `shiftRestrictPMF w` sums to `1` over all `ρ : α → Option Bool`. -/
theorem shiftRestrictPMF_sum_eq_one {α : Type} [Fintype α] [DecidableEq α] (w : α → ℝ) :
    ∑ ρ : α → Option Bool, shiftRestrictPMF w ρ = 1 := by
  unfold shiftRestrictPMF
  rw [← Fintype.prod_sum (fun (a : α) (o : Option Bool) => shiftCoordWeight (w a) o)]
  apply Finset.prod_eq_one; intro a _
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [shiftCoordWeight]; ring

/-- Rounding expectation of a restricted Fourier character `χ_S|_ρ` at `2 • y`. -/
private theorem multilinearExt_restrict_char {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (ρ : α → Option Bool) (y : α → ℝ) :
    multilinearExt (restrictFn (fourierChar S) ρ) (fun a => 2 * y a) =
      ∏ a ∈ S, shiftCharFactor (y a) (ρ a) := by
  unfold multilinearExt restrictFn fourierChar completeAssign
  have hterm : ∀ z : α → Bool,
      roundPMF (fun a => 2 * y a) z * ∏ a ∈ S, boolSign ((ρ a).getD (z a)) =
        ∏ a : α, ((1 + boolSign (z a) * (2 * y a)) / 2 *
          (if a ∈ S then boolSign ((ρ a).getD (z a)) else 1)) := by
    intro z; unfold roundPMF
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (a : α) (b : Bool) =>
    (1 + boolSign b * (2 * y a)) / 2 * (if a ∈ S then boolSign ((ρ a).getD b) else 1))]
  have hinner : ∀ a : α,
      ∑ b : Bool, (1 + boolSign b * (2 * y a)) / 2 *
          (if a ∈ S then boolSign ((ρ a).getD b) else 1) =
        if a ∈ S then shiftCharFactor (y a) (ρ a) else 1 := by
    intro a
    by_cases ha : a ∈ S
    · cases hρ : ρ a with
      | none => simp [ha, hρ, shiftCharFactor, boolSign]; ring
      | some c => cases c <;> (simp [ha, hρ, shiftCharFactor, boolSign]; ring)
    · simp [ha, boolSign]; ring
  simp_rw [hinner, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Raz–Tal Random-Restriction Shift Identity (Lemma 4.2):**
For EVERY `f : (α → Bool) → ℝ` and EVERY `w, y : α → ℝ`,
`multilinearExt f (w + y) = ∑_ρ shiftRestrictPMF w ρ * multilinearExt (restrictFn f ρ) (2 • y)`. -/
theorem multilinearExt_shift_eq_expect_restrict {α : Type} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → ℝ) (w y : α → ℝ) :
    multilinearExt f (fun a => w a + y a) =
      ∑ ρ : α → Option Bool,
        shiftRestrictPMF w ρ * multilinearExt (restrictFn f ρ) (fun a => 2 * y a) := by
  -- Expand both sides in the Fourier basis of `f`.
  have hchar : ∀ S : Finset α,
      ∑ ρ : α → Option Bool,
        shiftRestrictPMF w ρ * multilinearExt (restrictFn (fourierChar S) ρ) (fun a => 2 * y a) =
      ∏ a ∈ S, (w a + y a) := by
    intro S
    simp_rw [multilinearExt_restrict_char]
    have hcomb : ∀ ρ : α → Option Bool,
        shiftRestrictPMF w ρ * (∏ a ∈ S, shiftCharFactor (y a) (ρ a)) =
        ∏ a : α, (shiftCoordWeight (w a) (ρ a) *
          (if a ∈ S then shiftCharFactor (y a) (ρ a) else 1)) := by
      intro ρ; unfold shiftRestrictPMF
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hcomb]
    rw [← Fintype.prod_sum (fun (a : α) (o : Option Bool) =>
      shiftCoordWeight (w a) o * (if a ∈ S then shiftCharFactor (y a) o else 1))]
    have hinner : ∀ a : α,
        ∑ o : Option Bool,
          shiftCoordWeight (w a) o * (if a ∈ S then shiftCharFactor (y a) o else 1) =
        if a ∈ S then w a + y a else 1 := by
      intro a
      rw [Fintype.sum_option, Fintype.sum_bool]
      by_cases ha : a ∈ S
      · simp [ha, shiftCoordWeight, shiftCharFactor, boolSign]; ring
      · simp [ha, shiftCoordWeight]; ring
    simp_rw [hinner, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hlin : ∀ ρ : α → Option Bool,
      multilinearExt (restrictFn f ρ) (fun a => 2 * y a) =
        ∑ S : Finset α, fourierCoeff f S *
          multilinearExt (restrictFn (fourierChar S) ρ) (fun a => 2 * y a) := by
    intro ρ
    unfold multilinearExt restrictFn
    have h1 : ∀ z : α → Bool,
        roundPMF (fun a => 2 * y a) z * f (completeAssign ρ z) =
          ∑ S : Finset α, fourierCoeff f S *
            (roundPMF (fun a => 2 * y a) z * fourierChar S (completeAssign ρ z)) := by
      intro z
      conv_lhs => rw [← fourier_inversion f (completeAssign ρ z)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro S _; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S _
    rw [← Finset.mul_sum]
  rw [multilinearExt_eq_fourier]
  simp_rw [hlin, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  rw [← hchar S, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro ρ _; ring

/-! ## Section 3: Raz–Tal `t`-Step Stopped-Walk Pseudorandomness Theorem -/

/-- Geometric tail bound: for `0 ≤ u ≤ 1 / 2` and any `M : Nat`,
`∑_{k ∈ range M, 3 ≤ k} u ^ k ≤ 2 * u ^ 3`. -/
theorem geom_tail_ge_three {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) (M : Nat) :
    ∑ k ∈ (Finset.range M).filter (fun k => 3 ≤ k), u ^ k ≤ 2 * u ^ 3 := by
  have hgeom : ∀ K : Nat, ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j ≤ 2 := by
    intro K
    induction K with
    | zero => norm_num
    | succ K ih =>
        have hid : (1 - (1 / 2 : ℝ)) * ∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ j =
            1 - (1 / 2 : ℝ) ^ (K + 1) := by
          have := mul_geom_sum (1 / 2 : ℝ) (K + 1)
          linarith
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
        linarith
  have hmap :
      ∑ k ∈ (Finset.range M).filter (fun k => 3 ≤ k), u ^ k =
        ∑ j ∈ ((Finset.range M).filter (fun k => 3 ≤ k)).image (fun k => k - 3), u ^ (j + 3) := by
    symm
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl; intro k hk
      have hk3 : 3 ≤ k := (Finset.mem_filter.mp hk).2
      rw [Nat.sub_add_cancel hk3]
    · intro a ha b hb hab
      dsimp only at hab
      have ha3 : 3 ≤ a := (Finset.mem_filter.mp ha).2
      have hb3 : 3 ≤ b := (Finset.mem_filter.mp hb).2
      omega
  rw [hmap]
  have himg_sub :
      ((Finset.range M).filter (fun k => 3 ≤ k)).image (fun k => k - 3) ⊆ Finset.range M := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have hkM : k < M := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    exact Finset.mem_range.mpr (by omega)
  calc
    ∑ j ∈ ((Finset.range M).filter (fun k => 3 ≤ k)).image (fun k => k - 3), u ^ (j + 3)
        ≤ ∑ j ∈ Finset.range M, u ^ (j + 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
    _ = u ^ 3 * ∑ j ∈ Finset.range M, u ^ j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [pow_add]; ring
    _ ≤ u ^ 3 * ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hu0 hu1 j) (by positivity)
    _ ≤ u ^ 3 * 2 := mul_le_mul_of_nonneg_left (hgeom M) (by positivity)
    _ = 2 * u ^ 3 := by ring

/-- **Single-Step Raz–Tal Fourier Bound:**
For `n ≥ 2` and any `g : (ForrCoord n → Bool) → ℝ` with `∀ x, |g x| ≤ 1` and
`L_{1, 2}(g) ≤ L₂`, one increment `2 • stepZ n x` perturbs `multilinearExt g` from `0` by at most
`8 * L₂ * δ(n)² / √(2^n) + 1 / (8 * t(n) * √(2^n))`. -/
theorem one_step_fourier_bound {n : Nat} (hn : 2 ≤ n) {g : (ForrCoord n → Bool) → ℝ}
    (hg : ∀ x, |g x| ≤ 1) {L2 : ℝ} (hL2 : fourierL1Level g 2 ≤ L2) :
    |uniformExpect (fun x : BitVecN n → Bool =>
        multilinearExt g (fun p => 2 * stepZ n x p) - multilinearExt g (fun _ => 0))| ≤
      8 * L2 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) +
        1 / (8 * (rtSteps n : ℝ) * Real.sqrt (2 ^ n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hNpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 ^ n : ℝ) := Real.sqrt_pos.mpr hNpos
  have hdpos : 0 < rtDelta n := rtDelta_pos hn1
  have hMpos : 0 < rtM n := rtM_pos hn1
  -- Expand `multilinearExt g (2 • stepZ n x) - multilinearExt g 0` by Fourier level `k`.
  have hexpand : ∀ x : BitVecN n → Bool,
      multilinearExt g (fun p => 2 * stepZ n x p) - multilinearExt g (fun _ => 0) =
        ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card ≠ 0),
          fourierCoeff g S * ∏ p ∈ S, (2 * stepZ n x p) := by
    intro x
    rw [multilinearExt_eq_fourier, multilinearExt_zero, ← fourierCoeff_empty]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset (ForrCoord n)))
      (fun S => fourierCoeff g S * ∏ p ∈ S, (2 * stepZ n x p)) (Finset.mem_univ ∅)
    have herase : (Finset.univ : Finset (Finset (ForrCoord n))).erase ∅ =
        (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card ≠ 0) := by
      ext S; simp [Finset.card_eq_zero]
    rw [herase] at hsplit
    simp only [Finset.prod_empty, mul_one] at hsplit
    linarith
  simp_rw [hexpand]
  -- Swap `uniformExpect` with `∑_S` and partition nonempty `S` into `|S| = 1`, `|S| = 2`, `|S| ≥ 3`.
  have hswap :
      uniformExpect (fun x : BitVecN n → Bool =>
        ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card ≠ 0),
          fourierCoeff g S * ∏ p ∈ S, (2 * stepZ n x p)) =
      ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card ≠ 0),
        fourierCoeff g S * uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p)) := by
    unfold uniformExpect
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S _
    rw [← Finset.mul_sum]; ring
  rw [hswap]
  -- Level 1 vanishes because `𝔼[stepZ n _ p] = 0`.
  have hlev1 : ∀ S : Finset (ForrCoord n), S.card = 1 →
      uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p)) = 0 := by
    intro S hS
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hS
    simp only [Finset.prod_singleton]
    rw [uniformExpect_mul_const, stepZ_expect_zero hn1, mul_zero]
  -- Level 2 bounded by `4 * (2 * δ² / √N) = 8 * δ² / √N`.
  have hlev2 : ∀ S : Finset (ForrCoord n), S.card = 2 →
      |uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p))| ≤
        8 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) := by
    intro S hS
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hS
    have hprod : ∀ x : BitVecN n → Bool,
        ∏ a ∈ ({p, q} : Finset (ForrCoord n)), (2 * stepZ n x a) =
          4 * (stepZ n x p * stepZ n x q) := by
      intro x; rw [Finset.prod_pair hpq]; ring
    simp_rw [hprod]
    rw [uniformExpect_mul_const, abs_mul, abs_of_nonneg (by norm_num)]
    have hcov := stepZ_cov_bound hn hpq
    calc
      4 * |uniformExpect (fun x : BitVecN n → Bool => stepZ n x p * stepZ n x q)|
          ≤ 4 * (2 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ)) :=
            mul_le_mul_of_nonneg_left hcov (by norm_num)
      _ = 8 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) := by ring
  -- Group by cardinality `k ∈ range (2 * 2^n + 1)`.
  have hgroup :
      ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card ≠ 0),
          fourierCoeff g S *
            uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p)) =
        ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card = 2),
          fourierCoeff g S *
            uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p)) +
        ∑ k ∈ (Finset.range (2 * 2 ^ n + 1)).filter (fun k => 3 ≤ k),
          ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card = k),
            fourierCoeff g S *
              uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p)) := by
    have hpart :
        ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card ≠ 0),
            fourierCoeff g S *
              uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p)) =
        ∑ k ∈ (Finset.range (2 * 2 ^ n + 1)).filter (fun k => k ≠ 0),
          ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card = k),
            fourierCoeff g S *
              uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)]
      · apply Finset.sum_congr rfl; intro k hk
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext S
        have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hk0, h⟩⟩
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hS⟩
        have hle : S.card ≤ 2 * 2 ^ n := by
          rw [← card_forrCoord n]; exact Finset.card_le_univ S
        omega
    rw [hpart]
    have hsplit_k :
        (Finset.range (2 * 2 ^ n + 1)).filter (fun k => k ≠ 0) =
          insert 1 (insert 2 ((Finset.range (2 * 2 ^ n + 1)).filter (fun k => 3 ≤ k))) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      have hge2 : 2 ≤ 2 * 2 ^ n := by
        have := Nat.one_le_pow n 2 (by omega); omega
      omega
    rw [hsplit_k, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hk1_zero :
        ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card = 1),
          fourierCoeff g S *
            uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p)) = 0 := by
      apply Finset.sum_eq_zero; intro S hS
      rw [hlev1 S (Finset.mem_filter.mp hS).2, mul_zero]
    rw [hk1_zero, zero_add]
  rw [hgroup]
  -- Bound level-2 sum.
  have hbound2 :
      |∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card = 2),
          fourierCoeff g S *
            uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p))| ≤
        8 * L2 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) := by
    calc
      |∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card = 2),
          fourierCoeff g S *
            uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p))|
          ≤ ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card = 2),
              |fourierCoeff g S *
                uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card = 2),
              |fourierCoeff g S| * (8 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ)) := by
            apply Finset.sum_le_sum; intro S hS
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hlev2 S (Finset.mem_filter.mp hS).2) (abs_nonneg _)
      _ = fourierL1Level g 2 * (8 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ)) := by
            rw [← Finset.sum_mul]; rfl
      _ ≤ L2 * (8 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ)) :=
            mul_le_mul_of_nonneg_right hL2 (by positivity)
      _ = 8 * L2 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) := by ring
  -- Bound levels `k ≥ 3` via Parseval Cauchy–Schwarz and geometric series.
  let u : ℝ := 2 * rtM n * rtDelta n * Real.sqrt (Fintype.card (ForrCoord n) : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hu_sq : u ^ 2 = (4 * (n : ℝ) * (2 ^ n : ℝ) ^ 3)⁻¹ := by
    dsimp only [u]
    rw [mul_pow, mul_pow, mul_pow, rtM_sq,
      Real.sq_sqrt (Nat.cast_nonneg _), card_forrCoord]
    have hd2 : rtDelta n ^ 2 = rtEps n / (rtSteps n : ℝ) := by
      unfold rtDelta
      exact Real.sq_sqrt (div_nonneg (rtEps_pos hn1).le (Nat.cast_nonneg _))
    rw [hd2]
    unfold rtEps rtSteps
    push_cast
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0, hNpos.ne']
    ring
  have hu_le_half : u ≤ 1 / 2 := by
    have hsq : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [hu_sq]
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      have hN1' : (1 : ℝ) ≤ (2 ^ n : ℝ) := by
        exact_mod_cast Nat.one_le_pow n 2 (by omega)
      have hN3 : (1 : ℝ) ≤ (2 ^ n : ℝ) ^ 3 := one_le_pow₀ hN1'
      rw [show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by nlinarith)
    nlinarith
  have h2u3 : 2 * u ^ 3 ≤ 1 / (8 * (rtSteps n : ℝ) * Real.sqrt (2 ^ n : ℝ)) := by
    have hsq : (2 * u ^ 3) ^ 2 ≤ (1 / (8 * (rtSteps n : ℝ) * Real.sqrt (2 ^ n : ℝ))) ^ 2 := by
      have hlhs : (2 * u ^ 3) ^ 2 = 4 * ((4 * (n : ℝ) * (2 ^ n : ℝ) ^ 3) ^ 3)⁻¹ := by
        calc
          (2 * u ^ 3) ^ 2 = 4 * (u ^ 2) ^ 3 := by ring
          _ = 4 * ((4 * (n : ℝ) * (2 ^ n : ℝ) ^ 3)⁻¹) ^ 3 := by rw [hu_sq]
          _ = 4 * ((4 * (n : ℝ) * (2 ^ n : ℝ) ^ 3) ^ 3)⁻¹ := by rw [inv_pow]
      have hrhs : (1 / (8 * (rtSteps n : ℝ) * Real.sqrt (2 ^ n : ℝ))) ^ 2 =
          (64 * ((2 ^ n : ℝ) ^ 4) ^ 2 * (2 ^ n : ℝ))⁻¹ := by
        unfold rtSteps
        push_cast
        rw [one_div, inv_pow, mul_pow, mul_pow, Real.sq_sqrt hNpos.le]
        norm_num
      rw [hlhs, hrhs, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have hprod : (64 * ((2 ^ n : ℝ) ^ 4) ^ 2 * (2 ^ n : ℝ))⁻¹ *
          (4 * (n : ℝ) * (2 ^ n : ℝ) ^ 3) ^ 3 = (n : ℝ) ^ 3 := by
        field_simp [hNpos.ne']
        ring
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      have hn2sq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
      linarith
    have hrhs_nn : 0 ≤ 1 / (8 * (rtSteps n : ℝ) * Real.sqrt (2 ^ n : ℝ)) := by positivity
    nlinarith
  have hbound3 :
      |∑ k ∈ (Finset.range (2 * 2 ^ n + 1)).filter (fun k => 3 ≤ k),
          ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card = k),
            fourierCoeff g S *
              uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p))| ≤
        1 / (8 * (rtSteps n : ℝ) * Real.sqrt (2 ^ n : ℝ)) := by
    calc
      |∑ k ∈ (Finset.range (2 * 2 ^ n + 1)).filter (fun k => 3 ≤ k),
          ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card = k),
            fourierCoeff g S *
              uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p))|
          ≤ ∑ k ∈ (Finset.range (2 * 2 ^ n + 1)).filter (fun k => 3 ≤ k),
              |∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card = k),
                fourierCoeff g S *
                  uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ (Finset.range (2 * 2 ^ n + 1)).filter (fun k => 3 ≤ k), u ^ k := by
            apply Finset.sum_le_sum; intro k _
            have hlev_k :
                |∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card = k),
                  fourierCoeff g S *
                    uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p))| ≤
                  fourierL1Level g k * (2 * rtM n * rtDelta n) ^ k := by
              calc
                |∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card = k),
                    fourierCoeff g S *
                      uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p))|
                    ≤ ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter
                          (fun S => S.card = k),
                        |fourierCoeff g S *
                          uniformExpect (fun x : BitVecN n → Bool =>
                            ∏ p ∈ S, (2 * stepZ n x p))| :=
                      Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter
                          (fun S => S.card = k),
                        |fourierCoeff g S| * (2 * rtM n * rtDelta n) ^ k := by
                      apply Finset.sum_le_sum; intro S hS
                      rw [abs_mul]
                      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                      have hS_card : S.card = k := (Finset.mem_filter.mp hS).2
                      calc
                        |uniformExpect (fun x : BitVecN n → Bool =>
                            ∏ p ∈ S, (2 * stepZ n x p))|
                            ≤ uniformExpect (fun x : BitVecN n → Bool =>
                                |∏ p ∈ S, (2 * stepZ n x p)|) := abs_uniformExpect_le _
                        _ ≤ uniformExpect (fun _ : BitVecN n → Bool =>
                                (2 * rtM n * rtDelta n) ^ k) := by
                              apply uniformExpect_mono; intro x
                              rw [Finset.abs_prod]
                              calc
                                ∏ p ∈ S, |2 * stepZ n x p|
                                    ≤ ∏ _p ∈ S, (2 * rtM n * rtDelta n) := by
                                      apply Finset.prod_le_prod₀
                                      · intro p _; exact abs_nonneg _
                                      · intro p _
                                        rw [abs_mul, abs_of_nonneg (by norm_num)]
                                        linarith [stepZ_linf_bound hn1 x p]
                                _ = (2 * rtM n * rtDelta n) ^ k := by
                                      rw [Finset.prod_const, hS_card]
                        _ = (2 * rtM n * rtDelta n) ^ k := uniformExpect_const _
                _ = fourierL1Level g k * (2 * rtM n * rtDelta n) ^ k := by
                      rw [← Finset.sum_mul]; rfl
            calc
              |∑ S ∈ (Finset.univ : Finset (Finset (ForrCoord n))).filter (fun S => S.card = k),
                  fourierCoeff g S *
                    uniformExpect (fun x : BitVecN n → Bool => ∏ p ∈ S, (2 * stepZ n x p))|
                  ≤ fourierL1Level g k * (2 * rtM n * rtDelta n) ^ k := hlev_k
              _ ≤ (Real.sqrt (Fintype.card (ForrCoord n) : ℝ)) ^ k *
                    (2 * rtM n * rtDelta n) ^ k :=
                  mul_le_mul_of_nonneg_right (fourierL1Level_le_sqrt_pow hg k) (by positivity)
              _ = u ^ k := by dsimp only [u]; rw [← mul_pow]; ring_nf
      _ ≤ 2 * u ^ 3 := geom_tail_ge_three hu0 hu_le_half _
      _ ≤ 1 / (8 * (rtSteps n : ℝ) * Real.sqrt (2 ^ n : ℝ)) := h2u3
  exact (abs_add_le _ _).trans (add_le_add hbound2 hbound3)

/-- **Raz–Tal `t`-Step Stopped-Walk Pseudorandomness Theorem:**
For every `n ≥ 2`, every `[-1, 1]`-valued function `f : (ForrCoord n → Bool) → ℝ`, and every
uniform level-2 Fourier bound `L₂` holding across all partial restrictions `f|_ρ`:
`|𝔼_{forrPMF n}[f] - 𝔼_U[f]| ≤ 8 · ε(n) · L₂ / √(2^n) + 1 / (8 √(2^n))`. -/
theorem raztal_stopped_walk_fooling {n : Nat} (hn : 2 ≤ n)
    {f : (ForrCoord n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {L2 : ℝ} (hL2 : ∀ ρ : ForrCoord n → Option Bool, fourierL1Level (restrictFn f ρ) 2 ≤ L2) :
    |(∑ fg : ForrCoord n → Bool, forrPMF n fg * f fg) - uniformExpect f| ≤
      8 * rtEps n * L2 / Real.sqrt (2 ^ n : ℝ) + 1 / (8 * Real.sqrt (2 ^ n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hL2_nn : 0 ≤ L2 := (fourierL1Level_nonneg _ 2).trans (hL2 (fun _ => none))
  -- Rewrite `∑ fg, forrPMF n fg * f fg` as `𝔼_ω[multilinearExt f (W_t ω)]`.
  have hforr_eq :
      ∑ fg : ForrCoord n → Bool, forrPMF n fg * f fg =
        uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
          multilinearExt f (stoppedWalk n ωs (rtSteps n))) := by
    unfold forrPMF uniformExpect multilinearExt
    have h1 : ∀ fg : ForrCoord n → Bool,
        ((Fintype.card (Fin (rtSteps n) → (BitVecN n → Bool)) : ℝ)⁻¹ *
          ∑ ωs : Fin (rtSteps n) → (BitVecN n → Bool),
            roundPMF (stoppedWalk n ωs (rtSteps n)) fg) * f fg =
        (Fintype.card (Fin (rtSteps n) → (BitVecN n → Bool)) : ℝ)⁻¹ *
          ∑ ωs : Fin (rtSteps n) → (BitVecN n → Bool),
            roundPMF (stoppedWalk n ωs (rtSteps n)) fg * f fg := by
      intro fg; rw [mul_assoc, Finset.sum_mul]
    simp_rw [h1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  -- Single-step bound on `|𝔼_ω[f̃(W_{m+1}) - f̃(W_m)]|`.
  let stepBound : ℝ :=
    8 * L2 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ) +
      1 / (8 * (rtSteps n : ℝ) * Real.sqrt (2 ^ n : ℝ))
  have hstep : ∀ m : Nat, m < rtSteps n →
      |uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
          multilinearExt f (stoppedWalk n ωs (m + 1))) -
       uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
          multilinearExt f (stoppedWalk n ωs m))| ≤ stepBound := by
    intro m hm
    rw [← uniformExpect_sub]
    let j₀ : Fin (rtSteps n) := ⟨m, hm⟩
    -- Decompose `Fin (rtSteps n) → Ω` into coordinate `j₀` and all other coordinates `rest`.
    let e : (Fin (rtSteps n) → (BitVecN n → Bool)) ≃
        ((BitVecN n → Bool) × ({j : Fin (rtSteps n) // j ≠ j₀} → (BitVecN n → Bool))) :=
      { toFun := fun ωs => (ωs j₀, fun j => ωs j.1)
        invFun := fun p j => if h : j = j₀ then p.1 else p.2 ⟨j, h⟩
        left_inv := fun ωs => by funext j; dsimp only; split_ifs with h; exact h ▸ rfl; rfl
        right_inv := fun p => Prod.ext (by simp) (by funext j; simp [j.2]) }
    have hcard : (Fintype.card (Fin (rtSteps n) → (BitVecN n → Bool)) : ℝ) =
        (Fintype.card (BitVecN n → Bool) : ℝ) *
          (Fintype.card ({j : Fin (rtSteps n) // j ≠ j₀} → (BitVecN n → Bool)) : ℝ) := by
      exact_mod_cast (Fintype.card_congr e).trans (Fintype.card_prod _ _)
    let x₀ : BitVecN n → Bool := fun _ => false
    have hW_indep : ∀ (a : BitVecN n → Bool)
        (rest : {j : Fin (rtSteps n) // j ≠ j₀} → (BitVecN n → Bool)),
        stoppedWalk n (e.symm (a, rest)) m = stoppedWalk n (e.symm (x₀, rest)) m := by
      intro a rest
      apply stoppedWalk_congr_lt
      intro j hj
      have hjne : j ≠ j₀ := fun h => by rw [h] at hj; exact Nat.lt_irrefl m hj
      simp [e, hjne]
    -- For each fixed `rest`, average over `a = ωs j₀`: bounded by `stepBound`.
    have hinner_bd : ∀ rest : {j : Fin (rtSteps n) // j ≠ j₀} → (BitVecN n → Bool),
        |uniformExpect (fun a : BitVecN n → Bool =>
            multilinearExt f (stoppedWalk n (e.symm (a, rest)) (m + 1)) -
              multilinearExt f (stoppedWalk n (e.symm (a, rest)) m))| ≤ stepBound := by
      intro rest
      let w : ForrCoord n → ℝ := stoppedWalk n (e.symm (x₀, rest)) m
      by_cases hal : ∀ p : ForrCoord n, |w p| ≤ 1 / 2
      · have hstep_eq : ∀ a : BitVecN n → Bool,
            stoppedWalk n (e.symm (a, rest)) (m + 1) = fun p => w p + stepZ n a p := by
          intro a
          have hw_eq : stoppedWalk n (e.symm (a, rest)) m = w := hW_indep a rest
          have hv : e.symm (a, rest) j₀ = a := by simp [e]
          simp only [stoppedWalk, hm, ↓reduceDIte, hw_eq]
          rw [ite_eq_left hal, hv]
        have hdiff_eq : ∀ a : BitVecN n → Bool,
            multilinearExt f (stoppedWalk n (e.symm (a, rest)) (m + 1)) -
              multilinearExt f (stoppedWalk n (e.symm (a, rest)) m) =
            ∑ ρ : ForrCoord n → Option Bool, shiftRestrictPMF w ρ *
              (multilinearExt (restrictFn f ρ) (fun p => 2 * stepZ n a p) -
                multilinearExt (restrictFn f ρ) (fun _ => 0)) := by
          intro a
          rw [hstep_eq a, hW_indep a rest]
          have h1 := multilinearExt_shift_eq_expect_restrict f w (stepZ n a)
          have h0 := multilinearExt_shift_eq_expect_restrict f w (fun _ => 0)
          have hw0 : (fun p : ForrCoord n => w p + (0 : ℝ)) = w := by funext p; ring
          have h20 : (fun p : ForrCoord n => (2 : ℝ) * 0) = fun _ => 0 := by funext p; ring
          rw [hw0, h20] at h0
          rw [h1, h0, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro ρ _; ring
        simp_rw [hdiff_eq]
        have hswap_ρ :
            uniformExpect (fun a : BitVecN n → Bool =>
              ∑ ρ : ForrCoord n → Option Bool, shiftRestrictPMF w ρ *
                (multilinearExt (restrictFn f ρ) (fun p => 2 * stepZ n a p) -
                  multilinearExt (restrictFn f ρ) (fun _ => 0))) =
            ∑ ρ : ForrCoord n → Option Bool, shiftRestrictPMF w ρ *
              uniformExpect (fun a : BitVecN n → Bool =>
                multilinearExt (restrictFn f ρ) (fun p => 2 * stepZ n a p) -
                  multilinearExt (restrictFn f ρ) (fun _ => 0)) := by
          unfold uniformExpect
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ρ _
          rw [← Finset.mul_sum]; ring
        rw [hswap_ρ]
        calc
          |∑ ρ : ForrCoord n → Option Bool, shiftRestrictPMF w ρ *
              uniformExpect (fun a : BitVecN n → Bool =>
                multilinearExt (restrictFn f ρ) (fun p => 2 * stepZ n a p) -
                  multilinearExt (restrictFn f ρ) (fun _ => 0))|
              ≤ ∑ ρ : ForrCoord n → Option Bool,
                  |shiftRestrictPMF w ρ *
                    uniformExpect (fun a : BitVecN n → Bool =>
                      multilinearExt (restrictFn f ρ) (fun p => 2 * stepZ n a p) -
                        multilinearExt (restrictFn f ρ) (fun _ => 0))| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ ρ : ForrCoord n → Option Bool, shiftRestrictPMF w ρ * stepBound := by
                apply Finset.sum_le_sum; intro ρ _
                rw [abs_mul, abs_of_nonneg (shiftRestrictPMF_nonneg hal ρ)]
                exact mul_le_mul_of_nonneg_left
                  (one_step_fourier_bound hn (fun y => hf (completeAssign ρ y)) (hL2 ρ))
                  (shiftRestrictPMF_nonneg hal ρ)
          _ = stepBound := by rw [← Finset.sum_mul, shiftRestrictPMF_sum_eq_one, one_mul]
      · -- Frozen walk: `W_{m+1} = W_m`, so difference is identically `0`.
        have hzero : ∀ a : BitVecN n → Bool,
            multilinearExt f (stoppedWalk n (e.symm (a, rest)) (m + 1)) -
              multilinearExt f (stoppedWalk n (e.symm (a, rest)) m) = 0 := by
          intro a
          have hw_eq : stoppedWalk n (e.symm (a, rest)) m = w := hW_indep a rest
          have hfr : stoppedWalk n (e.symm (a, rest)) (m + 1) = w := by
            simp only [stoppedWalk, hm, ↓reduceDIte, hw_eq]
            exact ite_eq_right hal
          rw [hfr, hw_eq, sub_self]
        simp_rw [hzero, uniformExpect_const, abs_zero]
        dsimp only [stepBound]; positivity
    -- Average `hinner_bd` over `rest`.
    have havg :
        uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
          multilinearExt f (stoppedWalk n ωs (m + 1)) -
            multilinearExt f (stoppedWalk n ωs m)) =
        uniformExpect (fun rest : {j : Fin (rtSteps n) // j ≠ j₀} → (BitVecN n → Bool) =>
          uniformExpect (fun a : BitVecN n → Bool =>
            multilinearExt f (stoppedWalk n (e.symm (a, rest)) (m + 1)) -
              multilinearExt f (stoppedWalk n (e.symm (a, rest)) m))) := by
      unfold uniformExpect
      rw [hcard, mul_inv, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
      simp_rw [← Finset.mul_sum]; ring
    rw [havg]
    calc
      |uniformExpect (fun rest : {j : Fin (rtSteps n) // j ≠ j₀} → (BitVecN n → Bool) =>
          uniformExpect (fun a : BitVecN n → Bool =>
            multilinearExt f (stoppedWalk n (e.symm (a, rest)) (m + 1)) -
              multilinearExt f (stoppedWalk n (e.symm (a, rest)) m)))|
          ≤ uniformExpect (fun rest : {j : Fin (rtSteps n) // j ≠ j₀} → (BitVecN n → Bool) =>
              |uniformExpect (fun a : BitVecN n → Bool =>
                multilinearExt f (stoppedWalk n (e.symm (a, rest)) (m + 1)) -
                  multilinearExt f (stoppedWalk n (e.symm (a, rest)) m))|) :=
            abs_uniformExpect_le _
      _ ≤ uniformExpect (fun _ => stepBound) := uniformExpect_mono hinner_bd
      _ = stepBound := uniformExpect_const _
  -- Telescope over `k = 0 .. rtSteps n`.
  have htele : ∀ k : Nat, k ≤ rtSteps n →
      |uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
          multilinearExt f (stoppedWalk n ωs k)) - uniformExpect f| ≤
        (k : ℝ) * stepBound := by
    intro k
    induction k with
    | zero =>
        intro _
        have h0 : uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
            multilinearExt f (stoppedWalk n ωs 0)) = uniformExpect f := by
          have : (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
              multilinearExt f (stoppedWalk n ωs 0)) = fun _ => uniformExpect f := by
            funext ωs; exact multilinearExt_zero f
          rw [this, uniformExpect_const]
        simp [h0]
    | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hst := hstep k hk
        have htri :
            |uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
                multilinearExt f (stoppedWalk n ωs (k + 1))) - uniformExpect f| ≤
            |uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
                multilinearExt f (stoppedWalk n ωs (k + 1))) -
             uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
                multilinearExt f (stoppedWalk n ωs k))| +
            |uniformExpect (fun ωs : Fin (rtSteps n) → (BitVecN n → Bool) =>
                multilinearExt f (stoppedWalk n ωs k)) - uniformExpect f| := by
          have := abs_add_le
            (uniformExpect (fun ωs => multilinearExt f (stoppedWalk n ωs (k + 1))) -
             uniformExpect (fun ωs => multilinearExt f (stoppedWalk n ωs k)))
            (uniformExpect (fun ωs => multilinearExt f (stoppedWalk n ωs k)) - uniformExpect f)
          simpa only [sub_add_sub_cancel] using this
        push_cast; linarith
  rw [hforr_eq]
  have hfinal := htele (rtSteps n) (Nat.le_refl _)
  have hsteps_ne : (rtSteps n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := rtSteps_pos n; omega)
  have hsimp : (rtSteps n : ℝ) * stepBound =
      8 * rtEps n * L2 / Real.sqrt (2 ^ n : ℝ) + 1 / (8 * Real.sqrt (2 ^ n : ℝ)) := by
    dsimp only [stepBound]
    rw [mul_add]
    congr 1
    · have h1 : (rtSteps n : ℝ) * (8 * L2 * rtDelta n ^ 2 / Real.sqrt (2 ^ n : ℝ)) =
          8 * ((rtSteps n : ℝ) * rtDelta n ^ 2) * L2 / Real.sqrt (2 ^ n : ℝ) := by ring
      rw [h1, rtSteps_mul_rtDelta_sq hn1]
    · field_simp [hsteps_ne]
  rwa [hsimp] at hfinal

/-! ## Section 4: Decision Trees, Exact `L_{1, k}` Bound, and DNF Conversion -/

/-- Binary decision tree over `m` Boolean variables (`lo` = `false` branch, `hi` = `true` branch). -/
inductive DecisionTree (m : Nat) : Type
  | leaf (b : Bool) : DecisionTree m
  | branch (v : Fin m) (lo hi : DecisionTree m) : DecisionTree m
  deriving DecidableEq

/-- Evaluate a `DecisionTree m` on assignment `x : Fin m → Bool`. -/
def DecisionTree.eval {m : Nat} : DecisionTree m → (Fin m → Bool) → Bool
  | .leaf b, _ => b
  | .branch v lo hi, x => if x v then hi.eval x else lo.eval x

/-- Depth (maximum root-to-leaf query count) of a `DecisionTree m`. -/
def DecisionTree.depth {m : Nat} : DecisionTree m → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- Negate all leaf values of a `DecisionTree m`. -/
def DecisionTree.neg {m : Nat} : DecisionTree m → DecisionTree m
  | .leaf b => .leaf (!b)
  | .branch v lo hi => .branch v lo.neg hi.neg

/-- `DecisionTree.neg` negates the evaluated Boolean output. -/
theorem DecisionTree.eval_neg {m : Nat} : ∀ (t : DecisionTree m) (x : Fin m → Bool),
    t.neg.eval x = !(t.eval x)
  | .leaf _, _ => rfl
  | .branch v lo hi, x => by
      simp only [DecisionTree.neg, DecisionTree.eval]
      cases x v <;> simp [DecisionTree.eval_neg]

/-- `DecisionTree.neg` preserves depth. -/
theorem DecisionTree.depth_neg {m : Nat} : ∀ t : DecisionTree m, t.neg.depth = t.depth
  | .leaf _ => rfl
  | .branch _ lo hi => by simp [DecisionTree.neg, DecisionTree.depth, depth_neg lo, depth_neg hi]

/-- Restrict a `DecisionTree m` by a partial restriction `ρ : Fin m → Option Bool`,
collapsing queries to fixed variables without increasing depth. -/
def DecisionTree.restrict {m : Nat} (ρ : Fin m → Option Bool) : DecisionTree m → DecisionTree m
  | .leaf b => .leaf b
  | .branch v lo hi =>
      match ρ v with
      | none => .branch v (lo.restrict ρ) (hi.restrict ρ)
      | some false => lo.restrict ρ
      | some true => hi.restrict ρ

/-- Restriction semantics for `DecisionTree.restrict`. -/
theorem DecisionTree.eval_restrict {m : Nat} (ρ : Fin m → Option Bool) (y : Fin m → Bool) :
    ∀ t : DecisionTree m, (t.restrict ρ).eval y = t.eval (completeAssign ρ y)
  | .leaf _ => rfl
  | .branch v lo hi => by
      cases hρ : ρ v with
      | none =>
          simp only [DecisionTree.restrict, hρ, DecisionTree.eval, completeAssign, Option.getD_none]
          cases h : y v <;> simp [h, eval_restrict ρ y]
      | some b =>
          cases b <;>
            simp [DecisionTree.restrict, hρ, DecisionTree.eval, completeAssign, eval_restrict ρ y]

/-- `DecisionTree.restrict` never increases depth. -/
theorem DecisionTree.depth_restrict_le {m : Nat} (ρ : Fin m → Option Bool) :
    ∀ t : DecisionTree m, (t.restrict ρ).depth ≤ t.depth
  | .leaf _ => Nat.le_refl 0
  | .branch v lo hi => by
      simp only [DecisionTree.restrict, DecisionTree.depth]
      cases ρ v with
      | none =>
          simp only [DecisionTree.depth]
          have h1 := depth_restrict_le ρ lo
          have h2 := depth_restrict_le ρ hi
          omega
      | some b =>
          cases b
          · exact (depth_restrict_le ρ lo).trans (by omega)
          · exact (depth_restrict_le ρ hi).trans (by omega)

/-- Map variable indices of a `DecisionTree ℓ` along `f : Fin ℓ → Fin m`. -/
def DecisionTree.mapVars {ℓ m : Nat} (f : Fin ℓ → Fin m) : DecisionTree ℓ → DecisionTree m
  | .leaf b => .leaf b
  | .branch v lo hi => .branch (f v) (lo.mapVars f) (hi.mapVars f)

/-- Evaluation of `DecisionTree.mapVars`. -/
theorem DecisionTree.eval_mapVars {ℓ m : Nat} (f : Fin ℓ → Fin m) (x : Fin m → Bool) :
    ∀ t : DecisionTree ℓ, (t.mapVars f).eval x = t.eval (fun i => x (f i))
  | .leaf _ => rfl
  | .branch v lo hi => by
      simp only [DecisionTree.mapVars, DecisionTree.eval]
      split_ifs <;> exact eval_mapVars f x _

/-- `DecisionTree.mapVars` preserves depth. -/
theorem DecisionTree.depth_mapVars {ℓ m : Nat} (f : Fin ℓ → Fin m) :
    ∀ t : DecisionTree ℓ, (t.mapVars f).depth = t.depth
  | .leaf _ => rfl
  | .branch _ lo hi => by
      simp [DecisionTree.mapVars, DecisionTree.depth, depth_mapVars f lo, depth_mapVars f hi]

/-- Real `{0, 1}` indicator of a Boolean value. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

/-- `|boolToReal b| ≤ 1`. -/
theorem abs_boolToReal_le_one (b : Bool) : |boolToReal b| ≤ 1 := by
  cases b <;> norm_num [boolToReal]

/-- A function `g : (Fin m → Bool) → ℝ` that ignores coordinate `v` has `ĝ(S) = 0` whenever
`v ∈ S`. -/
theorem fourierCoeff_eq_zero_of_indep {m : Nat} {g : (Fin m → Bool) → ℝ} {v : Fin m}
    (hind : ∀ x : Fin m → Bool, g (Function.update x v (!x v)) = g x)
    {S : Finset (Fin m)} (hv : v ∈ S) : fourierCoeff g S = 0 := by
  let flipV : Equiv.Perm (Fin m → Bool) :=
    { toFun := fun x => Function.update x v (!x v)
      invFun := fun x => Function.update x v (!x v)
      left_inv := fun x => by
        funext i; by_cases h : i = v
        · subst h; simp
        · simp [h]
      right_inv := fun x => by
        funext i; by_cases h : i = v
        · subst h; simp
        · simp [h] }
  have hchar_neg : ∀ x : Fin m → Bool, fourierChar S (flipV x) = -fourierChar S x := by
    intro x
    unfold fourierChar
    rw [← Finset.mul_prod_erase S _ hv, ← Finset.mul_prod_erase S _ hv]
    have hrest :
        ∏ a ∈ S.erase v, boolSign (flipV x a) = ∏ a ∈ S.erase v, boolSign (x a) :=
      Finset.prod_congr rfl fun a ha => by simp [flipV, Finset.ne_of_mem_erase ha]
    rw [hrest]
    have hvx : flipV x v = !x v := by simp [flipV]
    rw [hvx, boolSign_not]; ring
  have hsum : ∑ x : Fin m → Bool, g x * fourierChar S x =
      -(∑ x : Fin m → Bool, g x * fourierChar S x) := by
    calc
      ∑ x : Fin m → Bool, g x * fourierChar S x
          = ∑ x : Fin m → Bool, g (flipV x) * fourierChar S (flipV x) :=
            (Equiv.sum_comp flipV _).symm
      _ = ∑ x : Fin m → Bool, -(g x * fourierChar S x) := by
            congr 1; funext x
            change g (Function.update x v (!x v)) * fourierChar S (flipV x) = _
            rw [hind x, hchar_neg x]; ring
      _ = -(∑ x : Fin m → Bool, g x * fourierChar S x) :=
            Finset.sum_neg_distrib (f := fun x => g x * fourierChar S x)
  have h0 : ∑ x : Fin m → Bool, g x * fourierChar S x = 0 := by linarith
  simp [fourierCoeff, uniformExpect, h0]

/-- **Exact Decision-Tree Level-`k` Fourier `L₁` Bound:**
Every `DecisionTree m` of depth `d` satisfies `L_{1, k}(boolToReal ∘ t.eval) ≤ C(d, k)`. -/
theorem decisionTree_fourierL1Level_le {m : Nat} :
    ∀ (d : Nat) (t : DecisionTree m), t.depth ≤ d → ∀ k : Nat,
      fourierL1Level (fun x => boolToReal (t.eval x)) k ≤ (d.choose k : ℝ)
  | 0, .leaf b, _, k => by
      simp only [DecisionTree.eval]
      cases k with
      | zero =>
          unfold fourierL1Level
          have h0 : (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = 0) = {∅} := by
            ext S; simp [Finset.card_eq_zero]
          rw [h0, Finset.sum_singleton, fourierCoeff_empty, uniformExpect_const]
          simpa using abs_boolToReal_le_one b
      | succ k =>
          unfold fourierL1Level
          have h0 : ∀ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k + 1),
              |fourierCoeff (fun _ : Fin m → Bool => boolToReal b) S| = 0 := by
            intro S hS
            have hne : S ≠ ∅ := by
              intro he; subst he; simp at hS
            have hc : fourierCoeff (fun _ : Fin m → Bool => boolToReal b) S = 0 := by
              unfold fourierCoeff
              rw [uniformExpect_mul_const, uniformExpect_fourierChar, ite_eq_right hne, mul_zero]
            simp [hc]
          rw [Finset.sum_eq_zero h0]; simp
  | 0, .branch _ _ _, hle, _ => by simp [DecisionTree.depth] at hle
  | d + 1, .leaf b, _, k => by
      have h0 := decisionTree_fourierL1Level_le (m := m) 0 (.leaf b) (Nat.le_refl 0) k
      have hmono : (0 : Nat).choose k ≤ (d + 1).choose k := Nat.choose_le_choose k (Nat.zero_le _)
      exact h0.trans (by exact_mod_cast hmono)
  | d + 1, .branch v lo hi, hle, k => by
      simp only [DecisionTree.depth] at hle
      let ρ0 : Fin m → Option Bool := fun i => if i = v then some false else none
      let ρ1 : Fin m → Option Bool := fun i => if i = v then some true else none
      let t0 : DecisionTree m := lo.restrict ρ0
      let t1 : DecisionTree m := hi.restrict ρ1
      have ht0_d : t0.depth ≤ d := (DecisionTree.depth_restrict_le ρ0 lo).trans (by omega)
      have ht1_d : t1.depth ≤ d := (DecisionTree.depth_restrict_le ρ1 hi).trans (by omega)
      let f : (Fin m → Bool) → ℝ := fun x => boolToReal ((DecisionTree.branch v lo hi).eval x)
      let g0 : (Fin m → Bool) → ℝ := fun x => boolToReal (t0.eval x)
      let g1 : (Fin m → Bool) → ℝ := fun x => boolToReal (t1.eval x)
      have hg0_ind : ∀ x : Fin m → Bool, g0 (Function.update x v (!x v)) = g0 x := by
        intro x; simp only [g0, t0, DecisionTree.eval_restrict]
        congr 2; funext i; by_cases h : i = v
        · subst h; simp [completeAssign, ρ0]
        · simp [completeAssign, ρ0, h]
      have hg1_ind : ∀ x : Fin m → Bool, g1 (Function.update x v (!x v)) = g1 x := by
        intro x; simp only [g1, t1, DecisionTree.eval_restrict]
        congr 2; funext i; by_cases h : i = v
        · subst h; simp [completeAssign, ρ1]
        · simp [completeAssign, ρ1, h]
      -- Algebraic branch decomposition `f(x) = ((1 + sgn(x_v)) g0(x) + (1 - sgn(x_v)) g1(x)) / 2`.
      have hdecomp : ∀ x : Fin m → Bool,
          f x = (1 / 2) * (g0 x + g1 x) + (1 / 2) * (boolSign (x v) * (g0 x - g1 x)) := by
        intro x
        have heq0 : g0 x = boolToReal (lo.eval (Function.update x v false)) := by
          simp only [g0, t0, DecisionTree.eval_restrict]
          congr 2; funext i; by_cases h : i = v
          · subst h; simp [completeAssign, ρ0]
          · simp [completeAssign, ρ0, h]
        have heq1 : g1 x = boolToReal (hi.eval (Function.update x v true)) := by
          simp only [g1, t1, DecisionTree.eval_restrict]
          congr 2; funext i; by_cases h : i = v
          · subst h; simp [completeAssign, ρ1]
          · simp [completeAssign, ρ1, h]
        cases hxv : x v
        · have hu : Function.update x v false = x := by
            funext i; by_cases h : i = v; subst h; simp [hxv]; simp [h]
          rw [heq0, hu]
          simp only [f, DecisionTree.eval, hxv, Bool.false_eq_true, ↓reduceIte, boolSign]; ring
        · have hu : Function.update x v true = x := by
            funext i; by_cases h : i = v; subst h; simp [hxv]; simp [h]
          rw [heq1, hu]
          simp only [f, DecisionTree.eval, hxv, ↓reduceIte, boolSign]; ring
      -- Exact Fourier coefficient formula for `f` in terms of `g0` and `g1`.
      have hcoeff_notmem : ∀ S : Finset (Fin m), v ∉ S →
          fourierCoeff f S = (1 / 2) * (fourierCoeff g0 S + fourierCoeff g1 S) := by
        intro S hv
        have hrew : ∀ x : Fin m → Bool,
            f x * fourierChar S x =
              (1 / 2) * (g0 x * fourierChar S x + g1 x * fourierChar S x) +
              (1 / 2) * (g0 x * fourierChar (insert v S) x - g1 x * fourierChar (insert v S) x) := by
          intro x
          have hins : fourierChar (insert v S) x = boolSign (x v) * fourierChar S x := by
            unfold fourierChar; exact Finset.prod_insert hv
          rw [hdecomp x, hins]; ring
        unfold fourierCoeff
        simp_rw [hrew]
        rw [uniformExpect_add, uniformExpect_mul_const, uniformExpect_mul_const,
          uniformExpect_add, uniformExpect_sub]
        have h00 := fourierCoeff_eq_zero_of_indep hg0_ind (Finset.mem_insert_self v S)
        have h10 := fourierCoeff_eq_zero_of_indep hg1_ind (Finset.mem_insert_self v S)
        unfold fourierCoeff at h00 h10
        rw [h00, h10]; ring
      have hcoeff_mem : ∀ S : Finset (Fin m), v ∈ S →
          fourierCoeff f S =
            (1 / 2) * (fourierCoeff g0 (S.erase v) - fourierCoeff g1 (S.erase v)) := by
        intro S hv
        have hchar : ∀ x : Fin m → Bool,
            boolSign (x v) * fourierChar S x = fourierChar (S.erase v) x := by
          intro x; unfold fourierChar
          rw [← Finset.mul_prod_erase S _ hv, ← mul_assoc, boolSign_mul_self, one_mul]
        have hrew : ∀ x : Fin m → Bool,
            f x * fourierChar S x =
              (1 / 2) * (g0 x * fourierChar S x + g1 x * fourierChar S x) +
              (1 / 2) * (g0 x * fourierChar (S.erase v) x - g1 x * fourierChar (S.erase v) x) := by
          intro x; rw [hdecomp x, ← hchar x]; ring
        unfold fourierCoeff
        simp_rw [hrew]
        rw [uniformExpect_add, uniformExpect_mul_const, uniformExpect_mul_const,
          uniformExpect_add, uniformExpect_sub]
        have h00 := fourierCoeff_eq_zero_of_indep hg0_ind hv
        have h10 := fourierCoeff_eq_zero_of_indep hg1_ind hv
        unfold fourierCoeff at h00 h10
        rw [h00, h10]; ring
      -- Split level `k` into `v ∉ S` and `v ∈ S`.
      let L : Finset (Finset (Fin m)) :=
        (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k)
      have hsplit := (Finset.sum_filter_add_sum_filter_not L (fun S => v ∈ S)
        (fun S => |fourierCoeff f S|)).symm
      have hnotmem_le :
          ∑ S ∈ L.filter (fun S => ¬ v ∈ S), |fourierCoeff f S| ≤ (d.choose k : ℝ) := by
        calc
          ∑ S ∈ L.filter (fun S => ¬ v ∈ S), |fourierCoeff f S|
              ≤ ∑ S ∈ L.filter (fun S => ¬ v ∈ S),
                  ((1 / 2) * |fourierCoeff g0 S| + (1 / 2) * |fourierCoeff g1 S|) := by
                apply Finset.sum_le_sum; intro S hS
                rw [hcoeff_notmem S (Finset.mem_filter.mp hS).2, abs_mul,
                  abs_of_nonneg (by norm_num)]
                linarith [abs_add_le (fourierCoeff g0 S) (fourierCoeff g1 S)]
          _ ≤ ∑ S ∈ L, ((1 / 2) * |fourierCoeff g0 S| + (1 / 2) * |fourierCoeff g1 S|) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => by positivity
          _ = (1 / 2) * fourierL1Level g0 k + (1 / 2) * fourierL1Level g1 k := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
          _ ≤ (1 / 2) * (d.choose k : ℝ) + (1 / 2) * (d.choose k : ℝ) :=
                add_le_add
                  (mul_le_mul_of_nonneg_left
                    (decisionTree_fourierL1Level_le d t0 ht0_d k) (by norm_num))
                  (mul_le_mul_of_nonneg_left
                    (decisionTree_fourierL1Level_le d t1 ht1_d k) (by norm_num))
          _ = (d.choose k : ℝ) := by ring
      cases k with
      | zero =>
          have hempty : L.filter (fun S => v ∈ S) = ∅ := by
            ext S; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro hcard hv; rw [Finset.card_eq_zero.mp hcard] at hv; exact Finset.notMem_empty _ hv
          have htot : fourierL1Level f 0 =
              ∑ S ∈ L.filter (fun S => ¬ v ∈ S), |fourierCoeff f S| := by
            change ∑ S ∈ L, |fourierCoeff f S| = _
            rw [hsplit, hempty, Finset.sum_empty, zero_add]
          rw [htot]
          simpa using hnotmem_le
      | succ k =>
          let Lk : Finset (Finset (Fin m)) :=
            (Finset.univ : Finset (Finset (Fin m))).filter (fun T => T.card = k)
          have hmem_le :
              ∑ S ∈ L.filter (fun S => v ∈ S), |fourierCoeff f S| ≤ (d.choose k : ℝ) := by
            have hbij :
                ∑ S ∈ L.filter (fun S => v ∈ S),
                    ((1 / 2) * |fourierCoeff g0 (S.erase v)| +
                     (1 / 2) * |fourierCoeff g1 (S.erase v)|) =
                  ∑ T ∈ Lk.filter (fun T => ¬ v ∈ T),
                    ((1 / 2) * |fourierCoeff g0 T| + (1 / 2) * |fourierCoeff g1 T|) := by
              refine Finset.sum_bij (fun S _ => S.erase v) ?_ ?_ ?_ ?_
              · intro S hS
                obtain ⟨hSL, hv⟩ := Finset.mem_filter.mp hS
                have hcard : S.card = k + 1 := (Finset.mem_filter.mp hSL).2
                simp only [Lk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                  ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true]
                rw [Finset.card_erase_of_mem hv, hcard]; omega
              · intro S₁ hS₁ S₂ hS₂ heq
                have hv1 := (Finset.mem_filter.mp hS₁).2
                have hv2 := (Finset.mem_filter.mp hS₂).2
                rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
              · intro T hT
                obtain ⟨hTL, hnv⟩ := Finset.mem_filter.mp hT
                have hcard : T.card = k := (Finset.mem_filter.mp hTL).2
                refine ⟨insert v T, ?_, Finset.erase_insert hnv⟩
                simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert_self,
                  and_true]
                rw [Finset.card_insert_of_notMem hnv, hcard]
              · intro _ _; rfl
            calc
              ∑ S ∈ L.filter (fun S => v ∈ S), |fourierCoeff f S|
                  ≤ ∑ S ∈ L.filter (fun S => v ∈ S),
                      ((1 / 2) * |fourierCoeff g0 (S.erase v)| +
                       (1 / 2) * |fourierCoeff g1 (S.erase v)|) := by
                    apply Finset.sum_le_sum; intro S hS
                    rw [hcoeff_mem S (Finset.mem_filter.mp hS).2, abs_mul,
                      abs_of_nonneg (by norm_num)]
                    linarith [abs_sub (fourierCoeff g0 (S.erase v)) (fourierCoeff g1 (S.erase v))]
              _ = ∑ T ∈ Lk.filter (fun T => ¬ v ∈ T),
                      ((1 / 2) * |fourierCoeff g0 T| + (1 / 2) * |fourierCoeff g1 T|) := hbij
              _ ≤ ∑ T ∈ Lk,
                      ((1 / 2) * |fourierCoeff g0 T| + (1 / 2) * |fourierCoeff g1 T|) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      fun _ _ _ => by positivity
              _ = (1 / 2) * fourierL1Level g0 k + (1 / 2) * fourierL1Level g1 k := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
              _ ≤ (1 / 2) * (d.choose k : ℝ) + (1 / 2) * (d.choose k : ℝ) :=
                    add_le_add
                      (mul_le_mul_of_nonneg_left
                        (decisionTree_fourierL1Level_le d t0 ht0_d k) (by norm_num))
                      (mul_le_mul_of_nonneg_left
                        (decisionTree_fourierL1Level_le d t1 ht1_d k) (by norm_num))
              _ = (d.choose k : ℝ) := by ring
          have htot : fourierL1Level f (k + 1) =
              ∑ S ∈ L.filter (fun S => v ∈ S), |fourierCoeff f S| +
              ∑ S ∈ L.filter (fun S => ¬ v ∈ S), |fourierCoeff f S| := hsplit
          rw [htot, Nat.choose_succ_succ, Nat.cast_add]
          linarith

/-- Convert a `DecisionTree m` (pruned along already-fixed variables) to a width-`t.depth`
variable-disjoint `SDNF m`. -/
def dtToDNFAux {m : Nat} (ρ : Fin m → Option Bool) : DecisionTree m → SDNF m
  | .leaf false => []
  | .leaf true => [[]]
  | .branch v lo hi =>
      match ρ v with
      | some false => dtToDNFAux ρ lo
      | some true => dtToDNFAux ρ hi
      | none =>
          let ρ0 := fun i => if i = v then some false else ρ i
          let ρ1 := fun i => if i = v then some true else ρ i
          (dtToDNFAux ρ0 lo).map ((v, false) :: ·) ++ (dtToDNFAux ρ1 hi).map ((v, true) :: ·)

/-- Convert any `DecisionTree m` to an equivalent variable-disjoint `SDNF m`. -/
def dtToDNF {m : Nat} (t : DecisionTree m) : SDNF m :=
  dtToDNFAux (fun _ => none) t

/-- Membership-aware congruence for `List.any`. -/
private theorem list_any_congr_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp [h x List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)]

/-- Membership-aware congruence for `List.all`. -/
private theorem list_all_congr_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp [h x List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)]

/-- Auxiliary invariant for `dtToDNFAux`: width, variable-disjointness, and disjointness from
already-fixed variables in `ρ`. -/
private theorem dtToDNFAux_spec {m : Nat} :
    ∀ (t : DecisionTree m) (ρ : Fin m → Option Bool),
      (∀ T ∈ dtToDNFAux ρ t, T.length ≤ t.depth ∧ (T.map Prod.fst).Nodup ∧
        ∀ x ∈ T.map Prod.fst, ρ x = none) ∧
      (∀ a : Assignment m, evalDNF a (dtToDNFAux ρ t) = t.eval (completeAssign ρ a))
  | .leaf false, ρ => by
      refine ⟨fun T hT => (by cases hT), fun a => by simp [dtToDNFAux, evalDNF, DecisionTree.eval]⟩
  | .leaf true, ρ => by
      refine ⟨fun T hT => ?_, fun a => by simp [dtToDNFAux, evalDNF, evalTerm, DecisionTree.eval]⟩
      have rfl_T := List.mem_singleton.mp hT
      subst rfl_T; simp [DecisionTree.depth]
  | .branch v lo hi, ρ => by
      cases hρ : ρ v with
      | some b =>
          cases b
          · obtain ⟨hspec, heval⟩ := dtToDNFAux_spec lo ρ
            refine ⟨fun T hT => ?_, fun a => ?_⟩
            · simp only [dtToDNFAux, hρ] at hT
              obtain ⟨hl, hnd, hfree⟩ := hspec T hT
              exact ⟨hl.trans (by simp [DecisionTree.depth]; omega), hnd, hfree⟩
            · simp only [dtToDNFAux, hρ, DecisionTree.eval, completeAssign]
              exact heval a
          · obtain ⟨hspec, heval⟩ := dtToDNFAux_spec hi ρ
            refine ⟨fun T hT => ?_, fun a => ?_⟩
            · simp only [dtToDNFAux, hρ] at hT
              obtain ⟨hl, hnd, hfree⟩ := hspec T hT
              exact ⟨hl.trans (by simp [DecisionTree.depth]; omega), hnd, hfree⟩
            · simp only [dtToDNFAux, hρ, DecisionTree.eval, completeAssign]
              exact heval a
      | none =>
          let ρ0 : Fin m → Option Bool := fun i => if i = v then some false else ρ i
          let ρ1 : Fin m → Option Bool := fun i => if i = v then some true else ρ i
          obtain ⟨hspec0, heval0⟩ := dtToDNFAux_spec lo ρ0
          obtain ⟨hspec1, heval1⟩ := dtToDNFAux_spec hi ρ1
          constructor
          · intro T hT
            simp only [dtToDNFAux, hρ, List.mem_append, List.mem_map] at hT
            rcases hT with ⟨T', hT', rfl⟩ | ⟨T', hT', rfl⟩
            · obtain ⟨hl, hnd, hfree⟩ := hspec0 T' hT'
              have hv_not : v ∉ T'.map Prod.fst := fun hm => by
                have := hfree v hm; simp [ρ0] at this
              refine ⟨by simp [DecisionTree.depth]; omega,
                by simp [List.nodup_cons, hv_not, hnd], fun x hx => ?_⟩
              simp only [List.map_cons, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact hρ
              · have hne : x ≠ v := fun heq => hv_not (heq ▸ hx')
                have hfx := hfree x hx'
                simpa [ρ0, hne] using hfx
            · obtain ⟨hl, hnd, hfree⟩ := hspec1 T' hT'
              have hv_not : v ∉ T'.map Prod.fst := fun hm => by
                have := hfree v hm; simp [ρ1] at this
              refine ⟨by simp [DecisionTree.depth]; omega,
                by simp [List.nodup_cons, hv_not, hnd], fun x hx => ?_⟩
              simp only [List.map_cons, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact hρ
              · have hne : x ≠ v := fun heq => hv_not (heq ▸ hx')
                have hfx := hfree x hx'
                simpa [ρ1, hne] using hfx
          · intro a
            have hcompl0 : a v = false → completeAssign ρ0 a = completeAssign ρ a := by
              intro hav; funext i; by_cases h : i = v
              · subst h; simp [completeAssign, ρ0, hρ, hav]
              · simp [completeAssign, ρ0, h]
            have hcompl1 : a v = true → completeAssign ρ1 a = completeAssign ρ a := by
              intro hav; funext i; by_cases h : i = v
              · subst h; simp [completeAssign, ρ1, hρ, hav]
              · simp [completeAssign, ρ1, h]
            simp only [dtToDNFAux, hρ, evalDNF, List.any_append, List.any_map,
              DecisionTree.eval, completeAssign, Option.getD_none]
            cases hav : a v
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hleft :
                  (dtToDNFAux ρ0 lo).any (fun T => evalTerm a ((v, false) :: T)) =
                    evalDNF a (dtToDNFAux ρ0 lo) := by
                unfold evalDNF; apply list_any_congr_mem; intro T _
                simp [evalTerm, hav]
              have hright :
                  (dtToDNFAux ρ1 hi).any (fun T => evalTerm a ((v, true) :: T)) = false := by
                rw [List.any_eq_false]; intro T _; simp [evalTerm, hav]
              change ((dtToDNFAux ρ0 lo).any (fun T => evalTerm a ((v, false) :: T)) ||
                (dtToDNFAux ρ1 hi).any (fun T => evalTerm a ((v, true) :: T))) = _
              rw [hleft, hright, Bool.or_false, heval0 a, hcompl0 hav]
            · simp only [↓reduceIte]
              have hleft :
                  (dtToDNFAux ρ0 lo).any (fun T => evalTerm a ((v, false) :: T)) = false := by
                rw [List.any_eq_false]; intro T _; simp [evalTerm, hav]
              have hright :
                  (dtToDNFAux ρ1 hi).any (fun T => evalTerm a ((v, true) :: T)) =
                    evalDNF a (dtToDNFAux ρ1 hi) := by
                unfold evalDNF; apply list_any_congr_mem; intro T _
                simp [evalTerm, hav]
              change ((dtToDNFAux ρ0 lo).any (fun T => evalTerm a ((v, false) :: T)) ||
                (dtToDNFAux ρ1 hi).any (fun T => evalTerm a ((v, true) :: T))) = _
              rw [hleft, hright, Bool.false_or, heval1 a, hcompl1 hav]

/-- `dtToDNF t` is a width-`t.depth` variable-disjoint DNF. -/
theorem dtToDNF_isWidth {m : Nat} (t : DecisionTree m) : IsWidthDNF t.depth (dtToDNF t) :=
  fun T hT => let h := (dtToDNFAux_spec t (fun _ => none)).1 T hT; ⟨h.1, h.2.1⟩

/-- `dtToDNF t` agrees with `t.eval` on every total assignment. -/
theorem evalDNF_dtToDNF {m : Nat} (t : DecisionTree m) (a : Assignment m) :
    evalDNF a (dtToDNF t) = t.eval a := by
  have h := (dtToDNFAux_spec t (fun _ => none)).2 a
  have hc : completeAssign (fun _ : Fin m => (none : Option Bool)) a = a := by
    funext i; rfl
  rwa [hc] at h

/-! ## Section 5: `AC0Formula`, Multi-Round Håstad Switching, and `AC⁰` `L_{1, 2}` Bound -/

/-- Unbounded fan-in `AC⁰` formula over `m` Boolean variables whose leaves are bounded-depth
decision trees. -/
inductive AC0Formula (m : Nat) : Type
  | dt (t : DecisionTree m) : AC0Formula m
  | or (cs : List (AC0Formula m)) : AC0Formula m
  | and (cs : List (AC0Formula m)) : AC0Formula m

/-- Evaluate an `AC0Formula m` on assignment `x : Fin m → Bool`. -/
def AC0Formula.eval {m : Nat} : AC0Formula m → (Fin m → Bool) → Bool
  | .dt t, x => t.eval x
  | .or cs, x => cs.attach.any fun ⟨c, _⟩ => c.eval x
  | .and cs, x => cs.attach.all fun ⟨c, _⟩ => c.eval x

/-- Evaluation equational lemma for `.dt`. -/
@[simp] theorem AC0Formula.eval_dt {m : Nat} (t : DecisionTree m) (x : Fin m → Bool) :
    (AC0Formula.dt t).eval x = t.eval x := by rw [AC0Formula.eval]

/-- Evaluation equational lemma for `.or`. -/
@[simp] theorem AC0Formula.eval_or {m : Nat} (cs : List (AC0Formula m)) (x : Fin m → Bool) :
    (AC0Formula.or cs).eval x = cs.any fun c => c.eval x := by
  rw [AC0Formula.eval]; simp [List.any_eq_true]

/-- Evaluation equational lemma for `.and`. -/
@[simp] theorem AC0Formula.eval_and {m : Nat} (cs : List (AC0Formula m)) (x : Fin m → Bool) :
    (AC0Formula.and cs).eval x = cs.all fun c => c.eval x := by
  rw [AC0Formula.eval]; simp [List.all_eq_true]

/-- Depth of an `AC0Formula m` (`dt` has depth `0`; each `or`/`and` adds `1`). -/
def AC0Formula.depth {m : Nat} : AC0Formula m → Nat
  | .dt _ => 0
  | .or cs => 1 + (cs.map AC0Formula.depth).foldr max 0
  | .and cs => 1 + (cs.map AC0Formula.depth).foldr max 0

/-- Depth of `.dt` is `0`. -/
@[simp] theorem AC0Formula.depth_dt {m : Nat} (t : DecisionTree m) : (AC0Formula.dt t).depth = 0 := by
  rw [AC0Formula.depth]

/-- Maximum decision-tree depth appearing at any leaf of an `AC0Formula m`. -/
def AC0Formula.bottomWidth {m : Nat} : AC0Formula m → Nat
  | .dt t => t.depth
  | .or cs => (cs.map AC0Formula.bottomWidth).foldr max 0
  | .and cs => (cs.map AC0Formula.bottomWidth).foldr max 0

/-- Bottom width of `.dt` is `t.depth`. -/
@[simp] theorem AC0Formula.bottomWidth_dt {m : Nat} (t : DecisionTree m) :
    (AC0Formula.dt t).bottomWidth = t.depth := by rw [AC0Formula.bottomWidth]

/-- Number of internal `or`/`and` gates in an `AC0Formula m`. -/
def AC0Formula.gateCount {m : Nat} : AC0Formula m → Nat
  | .dt _ => 0
  | .or cs => 1 + (cs.map AC0Formula.gateCount).sum
  | .and cs => 1 + (cs.map AC0Formula.gateCount).sum

/-- Gate count of `.dt` is `0`. -/
@[simp] theorem AC0Formula.gateCount_dt {m : Nat} (t : DecisionTree m) :
    (AC0Formula.dt t).gateCount = 0 := by rw [AC0Formula.gateCount]

/-- Helper bound: every element of a `List Nat` is at most its `foldr max 0`. -/
theorem le_foldr_max {xs : List Nat} {a : Nat} (ha : a ∈ xs) : a ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact (ih hmem).trans (Nat.le_max_right _ _)

/-- Helper bound: `foldr max 0 ≤ b` iff every element is `≤ b`. -/
theorem foldr_max_le {xs : List Nat} {b : Nat} (h : ∀ a ∈ xs, a ≤ b) : xs.foldr max 0 ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le b
  | cons x xs ih =>
      simp only [List.foldr_cons]
      exact Nat.max_le.mpr
        ⟨h x List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

/-- Helper bound: list sum is monotone under pointwise `≤`. -/
theorem list_sum_le_sum {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Restrict an `AC0Formula m` by a partial restriction `ρ : Fin m → Option Bool`. -/
def AC0Formula.restrict {m : Nat} (ρ : Fin m → Option Bool) : AC0Formula m → AC0Formula m
  | .dt t => .dt (t.restrict ρ)
  | .or cs => .or (cs.map (AC0Formula.restrict ρ))
  | .and cs => .and (cs.map (AC0Formula.restrict ρ))

/-- Evaluation of `AC0Formula.restrict`. -/
theorem AC0Formula.eval_restrict {m : Nat} (ρ : Fin m → Option Bool) (y : Fin m → Bool) :
    ∀ C : AC0Formula m, (C.restrict ρ).eval y = C.eval (completeAssign ρ y)
  | .dt t => by simp [AC0Formula.restrict, DecisionTree.eval_restrict]
  | .or cs => by
      simp only [AC0Formula.restrict, AC0Formula.eval_or, List.any_map]
      apply list_any_congr_mem; intro c _; exact eval_restrict ρ y c
  | .and cs => by
      simp only [AC0Formula.restrict, AC0Formula.eval_and, List.all_map]
      apply list_all_congr_mem; intro c _; exact eval_restrict ρ y c

/-- `AC0Formula.restrict` preserves `depth`. -/
theorem AC0Formula.depth_restrict {m : Nat} (ρ : Fin m → Option Bool) :
    ∀ C : AC0Formula m, (C.restrict ρ).depth = C.depth
  | .dt _ => by simp [AC0Formula.restrict]
  | .or cs => by
      simp only [AC0Formula.restrict, AC0Formula.depth, List.map_map]
      congr 2; apply List.map_congr_left; intro c _; exact depth_restrict ρ c
  | .and cs => by
      simp only [AC0Formula.restrict, AC0Formula.depth, List.map_map]
      congr 2; apply List.map_congr_left; intro c _; exact depth_restrict ρ c

/-- `AC0Formula.restrict` never increases `bottomWidth`. -/
theorem AC0Formula.bottomWidth_restrict_le {m : Nat} (ρ : Fin m → Option Bool) :
    ∀ C : AC0Formula m, (C.restrict ρ).bottomWidth ≤ C.bottomWidth
  | .dt t => by simp [AC0Formula.restrict, DecisionTree.depth_restrict_le]
  | .or cs => by
      simp only [AC0Formula.restrict, AC0Formula.bottomWidth, List.map_map]
      apply foldr_max_le; intro a ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      exact (bottomWidth_restrict_le ρ c).trans (le_foldr_max (List.mem_map_of_mem hc))
  | .and cs => by
      simp only [AC0Formula.restrict, AC0Formula.bottomWidth, List.map_map]
      apply foldr_max_le; intro a ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      exact (bottomWidth_restrict_le ρ c).trans (le_foldr_max (List.mem_map_of_mem hc))

/-- `AC0Formula.restrict` preserves `gateCount`. -/
theorem AC0Formula.gateCount_restrict {m : Nat} (ρ : Fin m → Option Bool) :
    ∀ C : AC0Formula m, (C.restrict ρ).gateCount = C.gateCount
  | .dt _ => by simp [AC0Formula.restrict]
  | .or cs => by
      simp only [AC0Formula.restrict, AC0Formula.gateCount, List.map_map]
      congr 2; apply List.map_congr_left; intro c _; exact gateCount_restrict ρ c
  | .and cs => by
      simp only [AC0Formula.restrict, AC0Formula.gateCount, List.map_map]
      congr 2; apply List.map_congr_left; intro c _; exact gateCount_restrict ρ c

/-- Helper: branch sequentially over a list of variables `vs`, continuing with `k` on the updated
restriction. -/
def branchVars {m : Nat} (k : EdgeRestriction m → DecisionTree m) :
    List (Fin m) → EdgeRestriction m → DecisionTree m
  | [], ρ => k ρ
  | v :: vs, ρ =>
      .branch v
        (branchVars k vs (updates ρ [(v, false)]))
        (branchVars k vs (updates ρ [(v, true)]))

/-- Evaluation of `branchVars`: updates `ρ` with `stagePairs y vs` and evaluates `k`. -/
theorem branchVars_eval {m : Nat} (k : EdgeRestriction m → DecisionTree m) (y : Assignment m) :
    ∀ (vs : List (Fin m)) (ρ : EdgeRestriction m),
      (branchVars k vs ρ).eval y = (k (updates ρ (stagePairs y vs))).eval y
  | [], ρ => rfl
  | v :: vs, ρ => by
      have hupd : updates ρ (stagePairs y (v :: vs)) =
          updates (updates ρ [(v, y v)]) (stagePairs y vs) := by
        funext x
        simp only [PNP.PRSTExpanderSwitchingLemmaCore.updates_stagePairs, List.mem_cons, updates]
        by_cases hx : x = v
        · subst hx
          by_cases hm : x ∈ vs
          · simp [hm]
          · simp [hm]
        · simp [hx]
      simp only [branchVars, DecisionTree.eval]
      cases hyv : y v
      · simp only [Bool.false_eq_true, ↓reduceIte, branchVars_eval k y vs]
        rw [← hyv, ← hupd]
      · simp only [↓reduceIte, branchVars_eval k y vs]
        rw [← hyv, ← hupd]

/-- Depth bound for `branchVars` over a duplicate-free list `vs`. -/
theorem branchVars_depth_le {m : Nat} (k : EdgeRestriction m → DecisionTree m) (s : Nat) :
    ∀ (vs : List (Fin m)) (ρ : EdgeRestriction m),
      vs.Nodup →
      (∀ y : Assignment m, (k (updates ρ (stagePairs y vs))).depth ≤ s) →
      (branchVars k vs ρ).depth ≤ vs.length + s
  | [], ρ, _, h => by
      have h0 := h (fun _ => false)
      simp only [stagePairs, List.map_nil, updates] at h0
      simpa [branchVars] using h0
  | v :: vs, ρ, hnd, h => by
      obtain ⟨hv, hnd_vs⟩ := List.nodup_cons.mp hnd
      have hsub : ∀ b : Bool,
          ∀ y : Assignment m,
            (k (updates (updates ρ [(v, b)]) (stagePairs y vs))).depth ≤ s := by
        intro b y
        let y' : Assignment m := Function.update y v b
        have heq : updates (updates ρ [(v, b)]) (stagePairs y vs) =
            updates ρ (stagePairs y' (v :: vs)) := by
          funext x
          simp only [PNP.PRSTExpanderSwitchingLemmaCore.updates_stagePairs, List.mem_cons, updates]
          by_cases hx : x = v
          · subst hx; simp [hv, y']
          · by_cases hm : x ∈ vs
            · simp [hx, hm, y']
            · simp [hx, hm]
        rw [heq]; exact h y'
      have hlo := branchVars_depth_le k s vs (updates ρ [(v, false)]) hnd_vs (hsub false)
      have hhi := branchVars_depth_le k s vs (updates ρ [(v, true)]) hnd_vs (hsub true)
      simp only [branchVars, DecisionTree.depth, List.length_cons]
      omega

/-- Variables queried by `branchVars` stay within a set `U` whenever `vs ⊆ U` and `k` queries only
variables in `U`. -/
def dtVarsIn {m : Nat} (U : Finset (Fin m)) : DecisionTree m → Prop
  | .leaf _ => True
  | .branch v lo hi => v ∈ U ∧ dtVarsIn U lo ∧ dtVarsIn U hi

/-- `DecisionTree.neg` preserves `dtVarsIn`. -/
theorem dtVarsIn_neg {m : Nat} (U : Finset (Fin m)) :
    ∀ t : DecisionTree m, dtVarsIn U t → dtVarsIn U t.neg
  | .leaf _, _ => trivial
  | .branch _ lo hi, ⟨hv, hlo, hhi⟩ => ⟨hv, dtVarsIn_neg U lo hlo, dtVarsIn_neg U hi hhi⟩

/-- `DecisionTree.restrict (restrictOf (U, a))` only queries variables in `U`. -/
theorem dtVarsIn_restrictOf {m : Nat} (U : Finset (Fin m)) (a : Assignment m) :
    ∀ t : DecisionTree m, dtVarsIn U (t.restrict (restrictOf (U, a)))
  | .leaf _ => trivial
  | .branch v lo hi => by
      simp only [DecisionTree.restrict]
      cases hρ : restrictOf (U, a) v with
      | none =>
          exact ⟨(restrictOf_eq_none (U, a) v).mp hρ,
            dtVarsIn_restrictOf U a lo, dtVarsIn_restrictOf U a hi⟩
      | some b =>
          cases b
          · exact dtVarsIn_restrictOf U a lo
          · exact dtVarsIn_restrictOf U a hi

/-- `branchVars` preserves `dtVarsIn U`. -/
theorem dtVarsIn_branchVars {m : Nat} (U : Finset (Fin m))
    (k : EdgeRestriction m → DecisionTree m) :
    ∀ (vs : List (Fin m)) (ρ : EdgeRestriction m),
      (∀ v ∈ vs, v ∈ U) →
      (∀ ρ', (∀ x, ρ' x = none → x ∈ U) → dtVarsIn U (k ρ')) →
      (∀ x, ρ x = none → x ∈ U) →
      dtVarsIn U (branchVars k vs ρ)
  | [], ρ, _, hk, hρ => hk ρ hρ
  | v :: vs, ρ, hvs, hk, hρ => by
      have hvU : v ∈ U := hvs v List.mem_cons_self
      have hvs' : ∀ w ∈ vs, w ∈ U := fun w hw => hvs w (List.mem_cons_of_mem _ hw)
      have hupd : ∀ b : Bool, ∀ x, updates ρ [(v, b)] x = none → x ∈ U := by
        intro b x hx
        simp only [updates] at hx
        by_cases hxv : x = v
        · rw [ite_eq_left hxv] at hx; cases hx
        · rw [ite_eq_right hxv] at hx; exact hρ x hx
      exact ⟨hvU,
        dtVarsIn_branchVars U k vs _ hvs' hk (hupd false),
        dtVarsIn_branchVars U k vs _ hvs' hk (hupd true)⟩

/-- Canonical decision tree built directly from `PRSTExpanderSwitchingLemmaCore`'s `firstLive` and
`freeVars`. -/
def buildCDT {m : Nat} (F : SDNF m) : Nat → EdgeRestriction m → DecisionTree m
  | 0, _ => .leaf false
  | k + 1, ρ =>
      match firstLive F ρ with
      | none => .leaf false
      | some T =>
          if freeVars ρ T = [] then .leaf true
          else branchVars (buildCDT F k) (freeVars ρ T) ρ

/-- `buildCDT` evaluates identically to `PRSTExpanderSwitchingLemmaCore.walkValue`. -/
theorem buildCDT_eval {m : Nat} (F : SDNF m) (y : Assignment m) :
    ∀ (k : Nat) (ρ : EdgeRestriction m), (buildCDT F k ρ).eval y = walkValue F y k ρ
  | 0, _ => rfl
  | k + 1, ρ => by
      simp only [buildCDT, walkValue]
      cases firstLive F ρ with
      | none => rfl
      | some T =>
          by_cases hnil : freeVars ρ T = []
          · simp [hnil, DecisionTree.eval]
          · simp only [hnil, ↓reduceIte]
            rw [branchVars_eval, buildCDT_eval F y k]

/-- `queryCount` depends only on `y`'s values at variables free in `ρ`. -/
theorem queryCount_congr_free {m : Nat} (F : SDNF m) :
    ∀ (k : Nat) (ρ : EdgeRestriction m) (y₁ y₂ : Assignment m),
      (∀ x : Fin m, ρ x = none → y₁ x = y₂ x) →
      queryCount F y₁ k ρ = queryCount F y₂ k ρ
  | 0, _, _, _, _ => rfl
  | k + 1, ρ, y₁, y₂, h => by
      simp only [queryCount]
      cases firstLive F ρ with
      | none => rfl
      | some T =>
          dsimp only
          congr 1
          have hsp : stagePairs y₁ (freeVars ρ T) = stagePairs y₂ (freeVars ρ T) := by
            unfold stagePairs
            apply List.map_congr_left; intro x hx
            have hfree : ρ x = none := (PNP.PRSTExpanderSwitchingLemmaCore.mem_freeVars.mp hx).2
            rw [h x hfree]
          rw [hsp]
          apply queryCount_congr_free F k
          intro x hx
          rw [PNP.PRSTExpanderSwitchingLemmaCore.updates_stagePairs] at hx
          split_ifs at hx with hm
          exact h x hx

/-- Depth bound for `buildCDT`: if every walk under `ρ` makes at most `s` queries, then
`buildCDT F k ρ` has depth at most `s`. -/
theorem buildCDT_depth_le {m : Nat} (F : SDNF m) (w : Nat) (hF : IsWidthDNF w F) :
    ∀ (k s : Nat) (ρ : EdgeRestriction m),
      (∀ y : Assignment m, queryCount F y k ρ ≤ s) →
      (buildCDT F k ρ).depth ≤ s
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, s, ρ, hq => by
      simp only [buildCDT]
      cases hfl : firstLive F ρ with
      | none => exact Nat.zero_le _
      | some T =>
          by_cases hnil : freeVars ρ T = []
          · simp [hnil, DecisionTree.depth]
          · simp only [hnil, ↓reduceIte]
            have hTmem := (PNP.PRSTExpanderSwitchingLemmaCore.firstLive_spec hfl).1
            have hnd : (freeVars ρ T).Nodup :=
              PNP.PRSTExpanderSwitchingLemmaCore.freeVars_nodup ρ (hF T hTmem).2
            have hlen_le : (freeVars ρ T).length ≤ s := by
              have h0 := hq (fun _ => false)
              simp only [queryCount, hfl] at h0
              omega
            have hsub : ∀ y : Assignment m,
                (buildCDT F k (updates ρ (stagePairs y (freeVars ρ T)))).depth ≤
                  s - (freeVars ρ T).length := by
              intro y
              apply buildCDT_depth_le F w hF k (s - (freeVars ρ T).length)
              intro z
              let yz : Assignment m := fun x => if x ∈ freeVars ρ T then y x else z x
              have hsp : stagePairs yz (freeVars ρ T) = stagePairs y (freeVars ρ T) := by
                unfold stagePairs
                apply List.map_congr_left; intro x hx; simp [yz, hx]
              have hcongr :
                  queryCount F z k (updates ρ (stagePairs y (freeVars ρ T))) =
                    queryCount F yz k (updates ρ (stagePairs yz (freeVars ρ T))) := by
                rw [hsp]
                apply queryCount_congr_free
                intro x hx
                rw [PNP.PRSTExpanderSwitchingLemmaCore.updates_stagePairs] at hx
                split_ifs at hx with hm
                simp [yz, hm]
              rw [hcongr]
              have hqyz := hq yz
              simp only [queryCount, hfl] at hqyz
              omega
            have hbd := branchVars_depth_le (buildCDT F k) (s - (freeVars ρ T).length)
              (freeVars ρ T) ρ hnd hsub
            omega

/-- Every variable queried by `buildCDT F k ρ` is free in `ρ`. -/
theorem dtVarsIn_buildCDT {m : Nat} (U : Finset (Fin m)) (F : SDNF m) :
    ∀ (k : Nat) (ρ : EdgeRestriction m),
      (∀ x, ρ x = none → x ∈ U) → dtVarsIn U (buildCDT F k ρ)
  | 0, _, _ => trivial
  | k + 1, ρ, hρ => by
      simp only [buildCDT]
      cases firstLive F ρ with
      | none => trivial
      | some T =>
          by_cases hnil : freeVars ρ T = []
          · simp [hnil, dtVarsIn]
          · simp only [hnil, ↓reduceIte]
            apply dtVarsIn_branchVars U (buildCDT F k) (freeVars ρ T) ρ
            · intro v hv
              exact hρ v (PNP.PRSTExpanderSwitchingLemmaCore.mem_freeVars.mp hv).2
            · intro ρ' hρ'; exact dtVarsIn_buildCDT U F k ρ' hρ'
            · exact hρ

/-- Extract the width-`C.bottomWidth` DNF representing a depth-1 `AC0Formula` (for `and`, this is
the DNF of its negation by De Morgan's law). -/
def depth1DNF {m : Nat} : AC0Formula m → SDNF m
  | .dt _ => []
  | .or cs => cs.flatMap fun c => match c with | .dt t => dtToDNF t | _ => []
  | .and cs => cs.flatMap fun c => match c with | .dt t => dtToDNF t.neg | _ => []

/-- Collect the DNFs of all depth-1 subformulas of an `AC0Formula m`. -/
def collectDepth1DNFs {m : Nat} : AC0Formula m → List (SDNF m)
  | .dt _ => []
  | C@(.or cs) => if C.depth = 1 then [depth1DNF C] else cs.flatMap collectDepth1DNFs
  | C@(.and cs) => if C.depth = 1 then [depth1DNF C] else cs.flatMap collectDepth1DNFs

/-- Collapse every depth-1 subformula of `C` to a decision tree under `ρ` via `buildCDT`. -/
def collapseDepth1 {m : Nat} (ρ : EdgeRestriction m) : AC0Formula m → AC0Formula m
  | .dt t => .dt (t.restrict ρ)
  | C@(.or cs) =>
      if C.depth = 1 then .dt (buildCDT (depth1DNF C) (m + 1) ρ)
      else .or (cs.map (collapseDepth1 ρ))
  | C@(.and cs) =>
      if C.depth = 1 then .dt (buildCDT (depth1DNF C) (m + 1) ρ).neg
      else .and (cs.map (collapseDepth1 ρ))

/-- Any formula of depth `0` is a `.dt` leaf. -/
theorem ac0_depth_zero_eq_dt {m : Nat} : ∀ C : AC0Formula m, C.depth = 0 →
    ∃ t : DecisionTree m, C = .dt t
  | .dt t, _ => ⟨t, rfl⟩
  | .or _, h => by simp [AC0Formula.depth] at h
  | .and _, h => by simp [AC0Formula.depth] at h

/-- Width and correctness of `depth1DNF` on a depth-1 formula. -/
private theorem depth1DNF_spec {m : Nat} :
    ∀ C : AC0Formula m, C.depth = 1 →
      IsWidthDNF C.bottomWidth (depth1DNF C) ∧
      (∀ a : Assignment m,
        match C with
        | .or _ => evalDNF a (depth1DNF C) = C.eval a
        | .and _ => evalDNF a (depth1DNF C) = !(C.eval a)
        | .dt _ => True)
  | .dt _, h => by simp [AC0Formula.depth] at h
  | .or cs, h => by
      have hchild0 : ∀ c ∈ cs, c.depth = 0 := by
        intro c hc
        simp only [AC0Formula.depth] at h
        have hle := le_foldr_max (List.mem_map_of_mem (f := AC0Formula.depth) hc)
        omega
      constructor
      · intro T hT
        simp only [depth1DNF, List.mem_flatMap] at hT
        obtain ⟨c, hc, hTc⟩ := hT
        obtain ⟨t, rfl⟩ := ac0_depth_zero_eq_dt c (hchild0 c hc)
        obtain ⟨hl, hnd⟩ := dtToDNF_isWidth t T hTc
        have hbw : t.depth ≤ (AC0Formula.or cs).bottomWidth := by
          rw [AC0Formula.bottomWidth, ← AC0Formula.bottomWidth_dt t]
          exact le_foldr_max (List.mem_map_of_mem (f := AC0Formula.bottomWidth) hc)
        exact ⟨hl.trans hbw, hnd⟩
      · intro a
        simp only [depth1DNF, evalDNF, AC0Formula.eval_or, List.any_flatMap]
        apply list_any_congr_mem; intro c hc
        obtain ⟨t, rfl⟩ := ac0_depth_zero_eq_dt c (hchild0 c hc)
        simp only [AC0Formula.eval_dt]
        exact evalDNF_dtToDNF t a
  | .and cs, h => by
      have hchild0 : ∀ c ∈ cs, c.depth = 0 := by
        intro c hc
        simp only [AC0Formula.depth] at h
        have hle := le_foldr_max (List.mem_map_of_mem (f := AC0Formula.depth) hc)
        omega
      constructor
      · intro T hT
        simp only [depth1DNF, List.mem_flatMap] at hT
        obtain ⟨c, hc, hTc⟩ := hT
        obtain ⟨t, rfl⟩ := ac0_depth_zero_eq_dt c (hchild0 c hc)
        obtain ⟨hl, hnd⟩ := dtToDNF_isWidth t.neg T hTc
        rw [DecisionTree.depth_neg] at hl
        have hbw : t.depth ≤ (AC0Formula.and cs).bottomWidth := by
          rw [AC0Formula.bottomWidth, ← AC0Formula.bottomWidth_dt t]
          exact le_foldr_max (List.mem_map_of_mem (f := AC0Formula.bottomWidth) hc)
        exact ⟨hl.trans hbw, hnd⟩
      · intro a
        simp only [depth1DNF, evalDNF, AC0Formula.eval_and, List.any_flatMap]
        have hcongr : (cs.any fun c =>
            (match c with | .dt t => dtToDNF t.neg | _ => []).any (evalTerm a)) =
            cs.any fun c => !(c.eval a) := by
          apply list_any_congr_mem; intro c hc
          obtain ⟨t, rfl⟩ := ac0_depth_zero_eq_dt c (hchild0 c hc)
          simp only [AC0Formula.eval_dt]
          exact (evalDNF_dtToDNF t.neg a).trans (DecisionTree.eval_neg t a)
        rw [hcongr]
        have hdemorgan : ∀ (l : List (AC0Formula m)),
            (l.any fun c => !(c.eval a)) = !(l.all fun c => c.eval a) := by
          intro l
          induction l with
          | nil => rfl
          | cons c l ih => simp [ih]
        exact hdemorgan cs

/-- `(collectDepth1DNFs C).length ≤ C.gateCount`, and every collected DNF has width
`≤ C.bottomWidth`. -/
theorem collectDepth1DNFs_spec {m : Nat} :
    ∀ C : AC0Formula m,
      (collectDepth1DNFs C).length ≤ C.gateCount ∧
      (∀ F ∈ collectDepth1DNFs C, IsWidthDNF C.bottomWidth F)
  | .dt _ => by
      simp only [collectDepth1DNFs, AC0Formula.gateCount_dt, List.length_nil]
      exact ⟨Nat.le_refl 0, fun _ h => by cases h⟩
  | .or cs => by
      simp only [collectDepth1DNFs, AC0Formula.gateCount]
      by_cases hd : (AC0Formula.or cs).depth = 1
      · rw [ite_eq_left hd]
        refine ⟨by simp, fun F hF => ?_⟩
        rw [List.mem_singleton.mp hF]
        exact (depth1DNF_spec (.or cs) hd).1
      · rw [ite_eq_right hd]
        constructor
        · rw [List.length_flatMap]
          exact (list_sum_le_sum fun c _ => (collectDepth1DNFs_spec c).1).trans (by omega)
        · intro F hF
          obtain ⟨c, hc, hFc⟩ := List.mem_flatMap.mp hF
          have hFbw := (collectDepth1DNFs_spec c).2 F hFc
          have hbw : c.bottomWidth ≤ (AC0Formula.or cs).bottomWidth := by
            rw [AC0Formula.bottomWidth]
            exact le_foldr_max (List.mem_map_of_mem (f := AC0Formula.bottomWidth) hc)
          exact fun T hT => let h := hFbw T hT; ⟨h.1.trans hbw, h.2⟩
  | .and cs => by
      simp only [collectDepth1DNFs, AC0Formula.gateCount]
      by_cases hd : (AC0Formula.and cs).depth = 1
      · rw [ite_eq_left hd]
        refine ⟨by simp, fun F hF => ?_⟩
        rw [List.mem_singleton.mp hF]
        exact (depth1DNF_spec (.and cs) hd).1
      · rw [ite_eq_right hd]
        constructor
        · rw [List.length_flatMap]
          exact (list_sum_le_sum fun c _ => (collectDepth1DNFs_spec c).1).trans (by omega)
        · intro F hF
          obtain ⟨c, hc, hFc⟩ := List.mem_flatMap.mp hF
          have hFbw := (collectDepth1DNFs_spec c).2 F hFc
          have hbw : c.bottomWidth ≤ (AC0Formula.and cs).bottomWidth := by
            rw [AC0Formula.bottomWidth]
            exact le_foldr_max (List.mem_map_of_mem (f := AC0Formula.bottomWidth) hc)
          exact fun T hT => let h := hFbw T hT; ⟨h.1.trans hbw, h.2⟩

/-- Variables queried anywhere inside an `AC0Formula m` stay within `U`. -/
def ac0VarsIn {m : Nat} (U : Finset (Fin m)) : AC0Formula m → Prop
  | .dt t => dtVarsIn U t
  | .or cs => ∀ c ∈ cs, ac0VarsIn U c
  | .and cs => ∀ c ∈ cs, ac0VarsIn U c

/-- Structural and semantic specification of one switching round `collapseDepth1 (restrictOf p) C`
when `p` is good for `collectDepth1DNFs C` at depth `r`. -/
theorem collapseDepth1_spec {m : Nat} (p : Finset (Fin m) × Assignment m) (r : Nat) :
    ∀ C : AC0Formula m,
      (∀ F ∈ collectDepth1DNFs C, ∀ y : Assignment m,
        queryCount F y (m + 1) (restrictOf p) ≤ r) →
      (collapseDepth1 (restrictOf p) C).depth ≤ C.depth - 1 ∧
      (collapseDepth1 (restrictOf p) C).bottomWidth ≤ max C.bottomWidth r ∧
      (collapseDepth1 (restrictOf p) C).gateCount ≤ C.gateCount ∧
      ac0VarsIn p.1 (collapseDepth1 (restrictOf p) C) ∧
      (∀ y : Assignment m,
        (collapseDepth1 (restrictOf p) C).eval y = C.eval (completeWith (restrictOf p) y))
  | .dt t, _ => by
      simp only [collapseDepth1, AC0Formula.depth_dt, AC0Formula.bottomWidth_dt,
        AC0Formula.gateCount_dt, ac0VarsIn, AC0Formula.eval_dt]
      refine ⟨Nat.le_refl 0, (DecisionTree.depth_restrict_le _ t).trans (Nat.le_max_left _ _),
        Nat.le_refl 0, dtVarsIn_restrictOf p.1 p.2 t, fun y => ?_⟩
      exact DecisionTree.eval_restrict (restrictOf p) y t
  | .or cs, hgood => by
      have hfree_lt : (freeEdges (restrictOf p)).length < m + 1 := by
        have hlen := PNP.PRSTExpanderSwitchingLemmaCore.freeEdges_restrictOf_length p
        have hcard : p.1.card ≤ m := by
          have := Finset.card_le_univ p.1; simpa using this
        omega
      by_cases hd : (AC0Formula.or cs).depth = 1
      · simp only [collapseDepth1, hd, ↓reduceIte, AC0Formula.depth_dt, AC0Formula.bottomWidth_dt,
          AC0Formula.gateCount_dt, ac0VarsIn, AC0Formula.eval_dt]
        have hF_in : depth1DNF (.or cs) ∈ collectDepth1DNFs (.or cs) := by
          simp [collectDepth1DNFs, hd]
        have hspec := depth1DNF_spec (.or cs) hd
        have hdep : (buildCDT (depth1DNF (.or cs)) (m + 1) (restrictOf p)).depth ≤ r :=
          buildCDT_depth_le _ _ hspec.1 (m + 1) r _ (hgood _ hF_in)
        refine ⟨Nat.zero_le _, hdep.trans (Nat.le_max_right _ _), Nat.zero_le _,
          dtVarsIn_buildCDT p.1 _ (m + 1) (restrictOf p)
            (fun x hx => (restrictOf_eq_none p x).mp hx), fun y => ?_⟩
        rw [buildCDT_eval, walkValue_correct _ _ _ _ hfree_lt, hspec.2]
      · simp only [collapseDepth1, hd, ↓reduceIte]
        have hchild : ∀ c ∈ cs,
            (collapseDepth1 (restrictOf p) c).depth ≤ c.depth - 1 ∧
            (collapseDepth1 (restrictOf p) c).bottomWidth ≤ max c.bottomWidth r ∧
            (collapseDepth1 (restrictOf p) c).gateCount ≤ c.gateCount ∧
            ac0VarsIn p.1 (collapseDepth1 (restrictOf p) c) ∧
            (∀ y : Assignment m,
              (collapseDepth1 (restrictOf p) c).eval y = c.eval (completeWith (restrictOf p) y)) := by
          intro c hc
          apply collapseDepth1_spec p r c
          intro F hF y
          apply hgood F _ y
          simp only [collectDepth1DNFs, hd, ↓reduceIte, List.mem_flatMap]
          exact ⟨c, hc, hF⟩
        have hd_ge2 : 2 ≤ (AC0Formula.or cs).depth := by
          simp only [AC0Formula.depth] at hd ⊢; omega
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [AC0Formula.depth, List.map_map]
          have hfold : (cs.map (AC0Formula.depth ∘ collapseDepth1 (restrictOf p))).foldr max 0 ≤
              (cs.map AC0Formula.depth).foldr max 0 - 1 := by
            apply foldr_max_le; intro a ha
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
            dsimp only [Function.comp_apply]
            have hc1 := (hchild c hc).1
            have hc2 := le_foldr_max (List.mem_map_of_mem (f := AC0Formula.depth) hc)
            omega
          have hpos : 1 ≤ (cs.map AC0Formula.depth).foldr max 0 := by
            simp only [AC0Formula.depth] at hd_ge2; omega
          omega
        · simp only [AC0Formula.bottomWidth, List.map_map]
          apply foldr_max_le; intro a ha
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
          dsimp only [Function.comp_apply]
          have h1 := (hchild c hc).2.1
          have h2 := le_foldr_max (List.mem_map_of_mem (f := AC0Formula.bottomWidth) hc)
          exact h1.trans (Nat.max_le.mpr ⟨h2.trans (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)
        · simp only [AC0Formula.gateCount, List.map_map]
          exact Nat.add_le_add_left (list_sum_le_sum fun c hc => (hchild c hc).2.2.1) 1
        · rw [ac0VarsIn]; intro c' hc'
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          exact (hchild c hc).2.2.2.1
        · intro y
          simp only [AC0Formula.eval_or, List.any_map]
          apply list_any_congr_mem; intro c hc; exact (hchild c hc).2.2.2.2 y
  | .and cs, hgood => by
      have hfree_lt : (freeEdges (restrictOf p)).length < m + 1 := by
        have hlen := PNP.PRSTExpanderSwitchingLemmaCore.freeEdges_restrictOf_length p
        have hcard : p.1.card ≤ m := by
          have := Finset.card_le_univ p.1; simpa using this
        omega
      by_cases hd : (AC0Formula.and cs).depth = 1
      · simp only [collapseDepth1, hd, ↓reduceIte, AC0Formula.depth_dt, AC0Formula.bottomWidth_dt,
          AC0Formula.gateCount_dt, ac0VarsIn, AC0Formula.eval_dt]
        have hF_in : depth1DNF (.and cs) ∈ collectDepth1DNFs (.and cs) := by
          simp [collectDepth1DNFs, hd]
        have hspec := depth1DNF_spec (.and cs) hd
        have hdep : (buildCDT (depth1DNF (.and cs)) (m + 1) (restrictOf p)).depth ≤ r :=
          buildCDT_depth_le _ _ hspec.1 (m + 1) r _ (hgood _ hF_in)
        have hdep_neg :
            (buildCDT (depth1DNF (.and cs)) (m + 1) (restrictOf p)).neg.depth ≤
              max (AC0Formula.and cs).bottomWidth r := by
          rw [DecisionTree.depth_neg]; exact hdep.trans (Nat.le_max_right _ _)
        refine ⟨Nat.zero_le _, hdep_neg, Nat.zero_le _,
          dtVarsIn_neg p.1 _ (dtVarsIn_buildCDT p.1 _ (m + 1) (restrictOf p)
            (fun x hx => (restrictOf_eq_none p x).mp hx)), fun y => ?_⟩
        rw [DecisionTree.eval_neg, buildCDT_eval, walkValue_correct _ _ _ _ hfree_lt, hspec.2,
          Bool.not_not]
      · simp only [collapseDepth1, hd, ↓reduceIte]
        have hchild : ∀ c ∈ cs,
            (collapseDepth1 (restrictOf p) c).depth ≤ c.depth - 1 ∧
            (collapseDepth1 (restrictOf p) c).bottomWidth ≤ max c.bottomWidth r ∧
            (collapseDepth1 (restrictOf p) c).gateCount ≤ c.gateCount ∧
            ac0VarsIn p.1 (collapseDepth1 (restrictOf p) c) ∧
            (∀ y : Assignment m,
              (collapseDepth1 (restrictOf p) c).eval y = c.eval (completeWith (restrictOf p) y)) := by
          intro c hc
          apply collapseDepth1_spec p r c
          intro F hF y
          apply hgood F _ y
          simp only [collectDepth1DNFs, hd, ↓reduceIte, List.mem_flatMap]
          exact ⟨c, hc, hF⟩
        have hd_ge2 : 2 ≤ (AC0Formula.and cs).depth := by
          simp only [AC0Formula.depth] at hd ⊢; omega
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [AC0Formula.depth, List.map_map]
          have hfold : (cs.map (AC0Formula.depth ∘ collapseDepth1 (restrictOf p))).foldr max 0 ≤
              (cs.map AC0Formula.depth).foldr max 0 - 1 := by
            apply foldr_max_le; intro a ha
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
            dsimp only [Function.comp_apply]
            have hc1 := (hchild c hc).1
            have hc2 := le_foldr_max (List.mem_map_of_mem (f := AC0Formula.depth) hc)
            omega
          have hpos : 1 ≤ (cs.map AC0Formula.depth).foldr max 0 := by
            simp only [AC0Formula.depth] at hd_ge2; omega
          omega
        · simp only [AC0Formula.bottomWidth, List.map_map]
          apply foldr_max_le; intro a ha
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
          dsimp only [Function.comp_apply]
          have h1 := (hchild c hc).2.1
          have h2 := le_foldr_max (List.mem_map_of_mem (f := AC0Formula.bottomWidth) hc)
          exact h1.trans (Nat.max_le.mpr ⟨h2.trans (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)
        · simp only [AC0Formula.gateCount, List.map_map]
          exact Nat.add_le_add_left (list_sum_le_sum fun c hc => (hchild c hc).2.2.1) 1
        · rw [ac0VarsIn]; intro c' hc'
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
          exact (hchild c hc).2.2.2.1
        · intro y
          simp only [AC0Formula.eval_and, List.all_map]
          apply list_all_congr_mem; intro c hc; exact (hchild c hc).2.2.2.2 y

/-- Pull a `DecisionTree m` whose variables lie in `U` (`|U| = m₁`) back to `DecisionTree m₁` via
a left-inverse map `inv : Fin m → Fin m₁` for `emb : Fin m₁ ↪ Fin m`. -/
def DecisionTree.pullback {m m₁ : Nat} (inv : Fin m → Fin m₁) : DecisionTree m → DecisionTree m₁
  | .leaf b => .leaf b
  | .branch v lo hi => .branch (inv v) (lo.pullback inv) (hi.pullback inv)

/-- Evaluation of `DecisionTree.pullback` when `dtVarsIn U t` and `emb (inv v) = v` on `U`. -/
theorem DecisionTree.eval_pullback {m m₁ : Nat} {U : Finset (Fin m)} (emb : Fin m₁ → Fin m)
    (inv : Fin m → Fin m₁) (hinv : ∀ v ∈ U, emb (inv v) = v) (y : Assignment m) :
    ∀ t : DecisionTree m, dtVarsIn U t →
      (t.pullback inv).eval (fun i => y (emb i)) = t.eval y
  | .leaf _, _ => rfl
  | .branch v lo hi, ⟨hv, hlo, hhi⟩ => by
      simp only [DecisionTree.pullback, DecisionTree.eval, hinv v hv]
      cases y v <;> simp [eval_pullback emb inv hinv y _ hlo, eval_pullback emb inv hinv y _ hhi]

/-- `DecisionTree.pullback` preserves depth. -/
theorem DecisionTree.depth_pullback {m m₁ : Nat} (inv : Fin m → Fin m₁) :
    ∀ t : DecisionTree m, (t.pullback inv).depth = t.depth
  | .leaf _ => rfl
  | .branch _ lo hi => by
      simp [DecisionTree.pullback, DecisionTree.depth, depth_pullback inv lo, depth_pullback inv hi]

/-- Pull an `AC0Formula m` back to `AC0Formula m₁` along `inv : Fin m → Fin m₁`. -/
def AC0Formula.pullback {m m₁ : Nat} (inv : Fin m → Fin m₁) : AC0Formula m → AC0Formula m₁
  | .dt t => .dt (t.pullback inv)
  | .or cs => .or (cs.map (AC0Formula.pullback inv))
  | .and cs => .and (cs.map (AC0Formula.pullback inv))

/-- Structural and semantic properties of `AC0Formula.pullback`. -/
theorem AC0Formula.pullback_spec {m m₁ : Nat} {U : Finset (Fin m)} (emb : Fin m₁ → Fin m)
    (inv : Fin m → Fin m₁) (hinv : ∀ v ∈ U, emb (inv v) = v) :
    ∀ C : AC0Formula m, ac0VarsIn U C →
      (C.pullback inv).depth = C.depth ∧
      (C.pullback inv).bottomWidth = C.bottomWidth ∧
      (C.pullback inv).gateCount = C.gateCount ∧
      (∀ y : Assignment m, (C.pullback inv).eval (fun i => y (emb i)) = C.eval y)
  | .dt t, ht => by
      simp only [AC0Formula.pullback, AC0Formula.depth_dt, AC0Formula.bottomWidth_dt,
        AC0Formula.gateCount_dt, AC0Formula.eval_dt]
      rw [ac0VarsIn] at ht
      exact ⟨trivial, DecisionTree.depth_pullback inv t, trivial,
        fun y => DecisionTree.eval_pullback emb inv hinv y t ht⟩
  | .or cs, hcs => by
      rw [ac0VarsIn] at hcs
      have ih : ∀ c ∈ cs,
          (c.pullback inv).depth = c.depth ∧
          (c.pullback inv).bottomWidth = c.bottomWidth ∧
          (c.pullback inv).gateCount = c.gateCount ∧
          (∀ y : Assignment m, (c.pullback inv).eval (fun i => y (emb i)) = c.eval y) :=
        fun c hc => pullback_spec emb inv hinv c (hcs c hc)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [AC0Formula.pullback, AC0Formula.depth, List.map_map]
        congr 2; apply List.map_congr_left; intro c hc; exact (ih c hc).1
      · simp only [AC0Formula.pullback, AC0Formula.bottomWidth, List.map_map]
        congr 1; apply List.map_congr_left; intro c hc; exact (ih c hc).2.1
      · simp only [AC0Formula.pullback, AC0Formula.gateCount, List.map_map]
        congr 2; apply List.map_congr_left; intro c hc; exact (ih c hc).2.2.1
      · intro y; simp only [AC0Formula.pullback, AC0Formula.eval_or, List.any_map]
        apply list_any_congr_mem; intro c hc; exact (ih c hc).2.2.2 y
  | .and cs, hcs => by
      rw [ac0VarsIn] at hcs
      have ih : ∀ c ∈ cs,
          (c.pullback inv).depth = c.depth ∧
          (c.pullback inv).bottomWidth = c.bottomWidth ∧
          (c.pullback inv).gateCount = c.gateCount ∧
          (∀ y : Assignment m, (c.pullback inv).eval (fun i => y (emb i)) = c.eval y) :=
        fun c hc => pullback_spec emb inv hinv c (hcs c hc)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [AC0Formula.pullback, AC0Formula.depth, List.map_map]
        congr 2; apply List.map_congr_left; intro c hc; exact (ih c hc).1
      · simp only [AC0Formula.pullback, AC0Formula.bottomWidth, List.map_map]
        congr 1; apply List.map_congr_left; intro c hc; exact (ih c hc).2.1
      · simp only [AC0Formula.pullback, AC0Formula.gateCount, List.map_map]
        congr 2; apply List.map_congr_left; intro c hc; exact (ih c hc).2.2.1
      · intro y; simp only [AC0Formula.pullback, AC0Formula.eval_and, List.all_map]
        apply list_all_congr_mem; intro c hc; exact (ih c hc).2.2.2 y

open scoped Classical in
/-- Bad restrictions in `RSpace m ℓ` where `C|_{restrictOf p}` is NOT computed by any
`DecisionTree m` of depth at most `r`. -/
noncomputable def ac0BadSet {m : Nat} (C : AC0Formula m) (r ℓ : Nat) :
    Finset (Finset (Fin m) × Assignment m) :=
  (RSpace m ℓ).filter fun p =>
    ¬ ∃ t : DecisionTree m, t.depth ≤ r ∧ ∀ y : Assignment m,
      t.eval y = C.eval (completeWith (restrictOf p) y)

open scoped Classical in
/-- Membership characterization of `ac0BadSet`. -/
theorem mem_ac0BadSet {m : Nat} {C : AC0Formula m} {r ℓ : Nat}
    {p : Finset (Fin m) × Assignment m} :
    p ∈ ac0BadSet C r ℓ ↔
      p ∈ RSpace m ℓ ∧ ¬ ∃ t : DecisionTree m, t.depth ≤ r ∧
        ∀ y : Assignment m, t.eval y = C.eval (completeWith (restrictOf p) y) := by
  simp [ac0BadSet]

/-- Number of supersets `U₁ ∈ powersetCard m₁ univ` containing a fixed `U₂` of size `ℓ`
equals `(m - ℓ).choose (m₁ - ℓ)`. -/
private theorem card_supersets_powersetCard {m m₁ ℓ : Nat} (hℓm₁ : ℓ ≤ m₁) (_hm₁m : m₁ ≤ m)
    {U₂ : Finset (Fin m)} (hU₂ : U₂.card = ℓ) :
    ((Finset.univ : Finset (Fin m)).powersetCard m₁ |>.filter (fun U₁ => U₂ ⊆ U₁)).card =
      (m - ℓ).choose (m₁ - ℓ) := by
  have hbij :
      ((Finset.univ : Finset (Fin m)).powersetCard m₁ |>.filter (fun U₁ => U₂ ⊆ U₁)).card =
        ((Finset.univ \ U₂).powersetCard (m₁ - ℓ)).card := by
    refine Finset.card_bij (fun U₁ _ => U₁ \ U₂) ?_ ?_ ?_
    · intro U₁ hU₁
      obtain ⟨hU1p, hsub⟩ := Finset.mem_filter.mp hU₁
      have hcard1 : U₁.card = m₁ := (Finset.mem_powersetCard.mp hU1p).2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ U₁) (Finset.Subset.refl U₂), ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard1, hU₂]
    · intro A hA B hB heq
      have hsubA : U₂ ⊆ A := (Finset.mem_filter.mp hA).2
      have hsubB : U₂ ⊆ B := (Finset.mem_filter.mp hB).2
      rw [← Finset.sdiff_union_of_subset hsubA, ← Finset.sdiff_union_of_subset hsubB, heq]
    · intro V hV
      obtain ⟨hVsub, hVcard⟩ := Finset.mem_powersetCard.mp hV
      have hdisj : Disjoint V U₂ :=
        Finset.disjoint_left.mpr fun x hxV hxU2 => (Finset.mem_sdiff.mp (hVsub hxV)).2 hxU2
      refine ⟨V ∪ U₂, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hVcard, hU₂]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, hU₂]

/-- **Multi-Round Håstad Switching Lemma for Arbitrary Depth-`d` `AC⁰` Formulas:**
For every `AC0Formula m` with `C.depth ≤ d`, `C.bottomWidth ≤ r`, `1 ≤ r`, and `(32 * r) ^ d ≤ m`,
setting `ℓ := m / (32 * r) ^ d`:
`(ac0BadSet C r ℓ).card * 2 ^ r ≤ d * C.gateCount * (RSpace m ℓ).card`. -/
theorem ac0_multi_round_switching :
    ∀ (d m r : Nat) (C : AC0Formula m),
      1 ≤ r → C.depth ≤ d → C.bottomWidth ≤ r → (32 * r) ^ d ≤ m →
      (ac0BadSet C r (m / (32 * r) ^ d)).card * 2 ^ r ≤
        d * C.gateCount * (RSpace m (m / (32 * r) ^ d)).card
  | 0, m, r, C, _, hdep, hbw, _ => by
      obtain ⟨t, rfl⟩ := ac0_depth_zero_eq_dt C (Nat.le_zero.mp hdep)
      simp only [AC0Formula.bottomWidth_dt] at hbw
      have hempty : ac0BadSet (.dt t) r (m / (32 * r) ^ 0) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem; intro p hp
        have hnot := (mem_ac0BadSet.mp hp).2
        apply hnot
        refine ⟨t.restrict (restrictOf p), (DecisionTree.depth_restrict_le _ t).trans hbw,
          fun y => ?_⟩
        simp only [AC0Formula.eval_dt]
        exact DecisionTree.eval_restrict (restrictOf p) y t
      rw [hempty]; simp
  | d + 1, m, r, C, hr, hdep, hbw, hm => by
      classical
      let B : Nat := 32 * r
      let m₁ : Nat := m / B
      let ℓ : Nat := m / B ^ (d + 1)
      have hBpos : 1 ≤ B := by omega
      have hℓ_eq : ℓ = m₁ / B ^ d := by
        dsimp only [ℓ, m₁]; rw [pow_succ', Nat.div_div_eq_div_mul]
      have hm₁_ge : B ^ d ≤ m₁ := by
        dsimp only [m₁]
        have : B * B ^ d ≤ m := by rw [← pow_succ']; exact hm
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact this)
      have hm₁_le : m₁ ≤ m := Nat.div_le_self m B
      have hℓ_le_m₁ : ℓ ≤ m₁ := by rw [hℓ_eq]; exact Nat.div_le_self m₁ (B ^ d)
      have hℓ_le_m : ℓ ≤ m := hℓ_le_m₁.trans hm₁_le
      -- Round 1 switching via `PRSTExpanderSwitchingLemmaCore.prst_multi_switching_lemma`.
      let Fs : List (SDNF m) := collectDepth1DNFs C
      have hFs_spec := collectDepth1DNFs_spec C
      have hFs_width : ∀ F ∈ Fs, IsWidthDNF r F := fun F hF T hT =>
        let h := hFs_spec.2 F hF T hT; ⟨h.1.trans hbw, h.2⟩
      have hsw1 := prst_multi_switching_lemma Fs r r m₁ hr hFs_width hm₁_le
      have hratio : 2 * (8 * r * m₁) ≤ m - m₁ + 1 := by
        have hmul : 32 * r * m₁ ≤ m := Nat.mul_div_le m B
        have h16 : 2 * (8 * r * m₁) + m₁ ≤ 32 * r * m₁ := by nlinarith
        omega
      have hpow_le : 2 ^ r * (8 * r * m₁) ^ r ≤ (m - m₁ + 1) ^ r := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hratio r
      have hbad1_bound : (multiBadSet Fs r m₁).card * 2 ^ r ≤ C.gateCount * (RSpace m m₁).card := by
        have h1 : (multiBadSet Fs r m₁).card * (2 ^ r * (8 * r * m₁) ^ r) ≤
            (multiBadSet Fs r m₁).card * (m - m₁ + 1) ^ r := Nat.mul_le_mul_left _ hpow_le
        have h2 : (multiBadSet Fs r m₁).card * (2 ^ r * (8 * r * m₁) ^ r) ≤
            C.gateCount * (RSpace m m₁).card * (8 * r * m₁) ^ r := by
          calc
            (multiBadSet Fs r m₁).card * (2 ^ r * (8 * r * m₁) ^ r)
                ≤ Fs.length * ((RSpace m m₁).card * (8 * r * m₁) ^ r) := h1.trans hsw1
            _ ≤ C.gateCount * ((RSpace m m₁).card * (8 * r * m₁) ^ r) :=
                Nat.mul_le_mul_right _ hFs_spec.1
            _ = C.gateCount * (RSpace m m₁).card * (8 * r * m₁) ^ r := by ring
        by_cases hm₁0 : m₁ = 0
        · -- Impossible since `1 ≤ B^d ≤ m₁`.
          have : 1 ≤ B ^ d := Nat.one_le_pow d B hBpos
          omega
        · have h8 : 0 < 8 * r * m₁ := Nat.mul_pos (Nat.mul_pos (by omega) hr) (by omega)
          have hpos : 0 < (8 * r * m₁) ^ r := Nat.pow_pos h8
          have h2' : ((multiBadSet Fs r m₁).card * 2 ^ r) * (8 * r * m₁) ^ r ≤
              (C.gateCount * (RSpace m m₁).card) * (8 * r * m₁) ^ r := by
            simpa [mul_assoc] using h2
          exact Nat.le_of_mul_le_mul_right h2' hpos
      -- Double-count triples `(U₁, U₂, a)` with `|U₁| = m₁`, `|U₂| = ℓ`, `U₂ ⊆ U₁`, `(U₂, a) ∈ ac0BadSet`.
      let triples : Finset (Finset (Fin m) × Finset (Fin m) × Assignment m) :=
        ((Finset.univ : Finset (Fin m)).powersetCard m₁ ×ˢ ac0BadSet C r ℓ).filter
          fun t => t.2.1 ⊆ t.1
      -- Lower bound on `triples.card`: every `(U₂, a) ∈ ac0BadSet C r ℓ` has `(m - ℓ).choose (m₁ - ℓ)`
      -- supersets `U₁`.
      have htriples_lower :
          (ac0BadSet C r ℓ).card * (m - ℓ).choose (m₁ - ℓ) = triples.card := by
        have hfib :
            triples.card = ∑ p ∈ ac0BadSet C r ℓ,
              ((Finset.univ : Finset (Fin m)).powersetCard m₁ |>.filter
                (fun U₁ => p.1 ⊆ U₁)).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
            (g := fun t => t.2) (t := ac0BadSet C r ℓ)]
          · apply Finset.sum_congr rfl; intro p hp
            rw [Finset.card_eq_sum_ones]
            refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro t ht
              obtain ⟨htT, rfl⟩ := Finset.mem_filter.mp ht
              obtain ⟨htP, hsub⟩ := Finset.mem_filter.mp htT
              exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp htP).1, hsub⟩
            · intro t₁ ht₁ t₂ ht₂ heq
              have h21 := (Finset.mem_filter.mp ht₁).2
              have h22 := (Finset.mem_filter.mp ht₂).2
              exact Prod.ext heq (h21.trans h22.symm)
            · intro U₁ hU₁
              obtain ⟨hU1p, hsub⟩ := Finset.mem_filter.mp hU₁
              exact ⟨(U₁, p), Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hU1p, hp⟩, hsub⟩, rfl⟩, rfl⟩
          · intro t ht
            exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
        rw [hfib]
        have hconst : ∀ p ∈ ac0BadSet C r ℓ,
            ((Finset.univ : Finset (Fin m)).powersetCard m₁ |>.filter (fun U₁ => p.1 ⊆ U₁)).card =
              (m - ℓ).choose (m₁ - ℓ) := by
          intro p hp
          have hpR : p ∈ RSpace m ℓ := (Finset.mem_filter.mp hp).1
          have hcard : p.1.card = ℓ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpR).1).2
          exact card_supersets_powersetCard hℓ_le_m₁ hm₁_le hcard
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      -- Split `triples` into Round-1-bad triples (`(U₁, a) ∈ multiBadSet Fs r m₁`) and
      -- Round-1-good triples.
      let badT1 := triples.filter fun t => (t.1, t.2.2) ∈ multiBadSet Fs r m₁
      let badT2 := triples.filter fun t => (t.1, t.2.2) ∉ multiBadSet Fs r m₁
      have htriples_split : triples.card = badT1.card + badT2.card := by
        have h1 := Finset.sum_filter_add_sum_filter_not triples
          (fun t => (t.1, t.2.2) ∈ multiBadSet Fs r m₁) (fun _ => (1 : Nat))
        simpa [badT1, badT2] using h1.symm
      -- Upper bound on `badT1.card`: each `(U₁, a) ∈ multiBadSet Fs r m₁` has `m₁.choose ℓ` subsets `U₂`.
      have hbadT1_le : badT1.card ≤ (multiBadSet Fs r m₁).card * m₁.choose ℓ := by
        have hfib :
            badT1.card ≤ ∑ p₁ ∈ multiBadSet Fs r m₁, (p₁.1.powersetCard ℓ).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
            (g := fun t => (t.1, t.2.2)) (t := multiBadSet Fs r m₁)]
          · apply Finset.sum_le_sum; intro p₁ _
            rw [← Finset.card_eq_sum_ones]
            refine Finset.card_le_card_of_injOn (fun t => t.2.1) ?_ ?_
            · intro t ht
              have ht' : t ∈ badT1.filter (fun t => (t.1, t.2.2) = p₁) := ht
              obtain ⟨htB1, hp1⟩ := Finset.mem_filter.mp ht'
              obtain ⟨htT, _⟩ := Finset.mem_filter.mp htB1
              obtain ⟨htP, hsub⟩ := Finset.mem_filter.mp htT
              have hp2R : t.2 ∈ RSpace m ℓ :=
                (Finset.mem_filter.mp (Finset.mem_product.mp htP).2).1
              have hcard2 : t.2.1.card = ℓ :=
                (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp2R).1).2
              have hU1eq : t.1 = p₁.1 := congrArg Prod.fst hp1
              exact Finset.mem_powersetCard.mpr ⟨hU1eq ▸ hsub, hcard2⟩
            · intro t₁ ht₁ t₂ ht₂ heq
              have hp1 := (Finset.mem_filter.mp ht₁).2
              have hp2 := (Finset.mem_filter.mp ht₂).2
              have h1 : t₁.1 = t₂.1 := (congrArg Prod.fst hp1).trans (congrArg Prod.fst hp2).symm
              have h3 : t₁.2.2 = t₂.2.2 :=
                (congrArg Prod.snd hp1).trans (congrArg Prod.snd hp2).symm
              exact Prod.ext h1 (Prod.ext heq h3)
          · intro t ht; exact (Finset.mem_filter.mp ht).2
        have hconst : ∀ p₁ ∈ multiBadSet Fs r m₁, (p₁.1.powersetCard ℓ).card = m₁.choose ℓ := by
          intro p₁ hp₁
          have hp1R : p₁ ∈ RSpace m m₁ := (Finset.mem_filter.mp hp₁).1
          have hc1 : p₁.1.card = m₁ :=
            (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp1R).1).2
          rw [Finset.card_powersetCard, hc1]
        exact hfib.trans (by rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul])
      -- Upper bound on `badT2.card * 2 ^ r` via the Induction Hypothesis on `d`!
      -- Group `badT2` by `(U₁, a_out)` where `a_out` fixes `a` outside `U₁` (`fun x => if x ∈ U₁ then false else a x`).
      let maskOut : Finset (Fin m) → Assignment m → Assignment m :=
        fun U₁ a x => if x ∈ U₁ then false else a x
      have hrestrict_mask : ∀ (U₁ : Finset (Fin m)) (a : Assignment m),
          restrictOf (U₁, maskOut U₁ a) = restrictOf (U₁, a) := by
        intro U₁ a; funext x; unfold restrictOf maskOut
        by_cases hx : x ∈ U₁ <;> simp [hx]
      let goodOut : Finset (Finset (Fin m) × Assignment m) :=
        ((Finset.univ : Finset (Fin m)).powersetCard m₁ ×ˢ (Finset.univ : Finset (Assignment m))).filter
          fun q => (∀ x ∈ q.1, q.2 x = false) ∧ q ∉ multiBadSet Fs r m₁
      have hgoodOut_card : goodOut.card ≤ m.choose m₁ * 2 ^ (m - m₁) := by
        have hsub : goodOut ⊆ ((Finset.univ : Finset (Fin m)).powersetCard m₁ ×ˢ
            (Finset.univ : Finset (Assignment m))).filter (fun q => ∀ x ∈ q.1, q.2 x = false) := by
          intro q hq
          obtain ⟨hqP, hqM, _⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨hqP, hqM⟩
        calc
          goodOut.card ≤ (((Finset.univ : Finset (Fin m)).powersetCard m₁ ×ˢ
              (Finset.univ : Finset (Assignment m))).filter
                (fun q => ∀ x ∈ q.1, q.2 x = false)).card := Finset.card_le_card hsub
          _ = ∑ U₁ ∈ (Finset.univ : Finset (Fin m)).powersetCard m₁,
                ((Finset.univ : Finset (Assignment m)).filter
                  (fun a => ∀ x ∈ U₁, a x = false)).card := by
                rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
                  (g := Prod.fst) (t := (Finset.univ : Finset (Fin m)).powersetCard m₁)]
                · apply Finset.sum_congr rfl; intro U₁ hU₁
                  rw [Finset.card_eq_sum_ones]
                  refine Finset.sum_bij (fun q _ => q.2) ?_ ?_ ?_ (fun _ _ => rfl)
                  · intro q hq
                    obtain ⟨hqF, rfl⟩ := Finset.mem_filter.mp hq
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hqF).2⟩
                  · intro q₁ hq₁ q₂ hq₂ heq
                    exact Prod.ext ((Finset.mem_filter.mp hq₁).2.trans
                      (Finset.mem_filter.mp hq₂).2.symm) heq
                  · intro a ha
                    exact ⟨(U₁, a), Finset.mem_filter.mpr
                      ⟨Finset.mem_filter.mpr
                        ⟨Finset.mem_product.mpr ⟨hU₁, Finset.mem_univ _⟩,
                          (Finset.mem_filter.mp ha).2⟩, rfl⟩, rfl⟩
                · intro q hq; exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
          _ = m.choose m₁ * 2 ^ (m - m₁) := by
                have hperU : ∀ U₁ ∈ (Finset.univ : Finset (Fin m)).powersetCard m₁,
                    ((Finset.univ : Finset (Assignment m)).filter
                      (fun a => ∀ x ∈ U₁, a x = false)).card = 2 ^ (m - m₁) := by
                  intro U₁ hU₁
                  have hcard1 : U₁.card = m₁ := (Finset.mem_powersetCard.mp hU₁).2
                  let e : {a : Assignment m // ∀ x ∈ U₁, a x = false} ≃
                      ({x : Fin m // x ∉ U₁} → Bool) :=
                    { toFun := fun a x => a.1 x.1
                      invFun := fun f => ⟨fun x => if hx : x ∈ U₁ then false else f ⟨x, hx⟩,
                        fun x hx => by simp [hx]⟩
                      left_inv := fun a => by
                        ext x; dsimp only; split_ifs with hx
                        · exact (a.2 x hx).symm
                        · rfl
                      right_inv := fun f => by
                        funext ⟨x, hx⟩; dsimp only; simp [hx] }
                  have h1 : ((Finset.univ : Finset (Assignment m)).filter
                      (fun a => ∀ x ∈ U₁, a x = false)).card =
                      Fintype.card {a : Assignment m // ∀ x ∈ U₁, a x = false} := by
                    rw [Fintype.card_subtype]
                  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
                  congr 1
                  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard1]
                rw [Finset.sum_congr rfl hperU, Finset.sum_const, Finset.card_powersetCard,
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      -- For each `q = (U₁, a_out) ∈ goodOut`, apply the IH to the collapsed depth-`≤ d` formula
      -- on `Fin m₁`.
      have hbadT2_per_q : ∀ q ∈ goodOut,
          (badT2.filter (fun t => (t.1, maskOut t.1 t.2.2) = q)).card * 2 ^ r ≤
            d * C.gateCount * (RSpace m₁ ℓ).card := by
        intro q hq
        obtain ⟨hqP, hqMask, hqGood⟩ := Finset.mem_filter.mp hq
        have hqU1 : q.1.card = m₁ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hqP).1).2
        have hgood_q : ∀ F ∈ Fs, ∀ y : Assignment m, queryCount F y (m + 1) (restrictOf q) ≤ r := by
          intro F hF y
          by_contra hlt
          have hge : r ≤ queryCount F y (m + 1) (restrictOf q) := by omega
          apply hqGood
          rw [multiBadSet, Finset.mem_filter]
          exact ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hqP).1, Finset.mem_univ _⟩,
            F, hF, y, hge⟩
        -- Build order embedding `emb : Fin m₁ ↪ Fin m` onto `q.1`, and left-inverse `inv`.
        let emb : Fin m₁ ↪o Fin m := q.1.orderEmbOfFin hqU1
        have hm₁_pos : 0 < m₁ := by
          have : 1 ≤ B ^ d := Nat.one_le_pow d B hBpos; omega
        let inv : Fin m → Fin m₁ := fun x =>
          if h : ∃ i : Fin m₁, emb i = x then Classical.choose h else ⟨0, hm₁_pos⟩
        have hinv_eq : ∀ v ∈ q.1, emb (inv v) = v := by
          intro v hv
          have hex : ∃ i : Fin m₁, emb i = v := by
            have hmem : v ∈ Set.range emb := by
              rw [Finset.range_orderEmbOfFin]; exact hv
            exact hmem
          dsimp only [inv]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
        have hinv_emb : ∀ i : Fin m₁, inv (emb i) = i := by
          intro i
          have hmem : emb i ∈ q.1 := Finset.orderEmbOfFin_mem q.1 hqU1 i
          exact emb.injective (hinv_eq (emb i) hmem)
        -- Collapsed depth-`≤ d` formula `C₁` on `Fin m₁`.
        let C_col : AC0Formula m := collapseDepth1 (restrictOf q) C
        have hcol := collapseDepth1_spec q r C hgood_q
        let C₁ : AC0Formula m₁ := C_col.pullback inv
        have hpb := AC0Formula.pullback_spec (fun i => emb i) inv hinv_eq C_col hcol.2.2.2.1
        have hC1_dep : C₁.depth ≤ d := by
          have h1 : C₁.depth = C_col.depth := hpb.1
          have h2 : C_col.depth ≤ C.depth - 1 := hcol.1
          omega
        have hC1_bw : C₁.bottomWidth ≤ r := by
          rw [hpb.2.1]; exact hcol.2.1.trans (Nat.max_le.mpr ⟨hbw, Nat.le_refl r⟩)
        have hC1_gc : C₁.gateCount ≤ C.gateCount := by rw [hpb.2.2.1]; exact hcol.2.2.1
        -- Inject fiber `badT2.filter (...)` into `ac0BadSet C₁ r ℓ`!
        let mapToSub : (Finset (Fin m) × Finset (Fin m) × Assignment m) →
            (Finset (Fin m₁) × Assignment m₁) :=
          fun t => (t.2.1.image inv, fun i => t.2.2 (emb i))
        have hcard_le :
            (badT2.filter (fun t => (t.1, maskOut t.1 t.2.2) = q)).card ≤
              (ac0BadSet C₁ r ℓ).card := by
          refine Finset.card_le_card_of_injOn mapToSub ?_ ?_
          · intro t ht
            have ht' : t ∈ badT2.filter (fun t => (t.1, maskOut t.1 t.2.2) = q) := ht
            obtain ⟨htB2, hqeq⟩ := Finset.mem_filter.mp ht'
            obtain ⟨htT, _⟩ := Finset.mem_filter.mp htB2
            obtain ⟨htP, hsub⟩ := Finset.mem_filter.mp htT
            have htU1 : t.1 = q.1 := congrArg Prod.fst hqeq
            have htMask : maskOut t.1 t.2.2 = q.2 := congrArg Prod.snd hqeq
            have hsubq : t.2.1 ⊆ q.1 := htU1 ▸ hsub
            have hp2Bad : t.2 ∈ ac0BadSet C r ℓ := (Finset.mem_product.mp htP).2
            obtain ⟨hp2R, hp2NotDT⟩ := Finset.mem_filter.mp hp2Bad
            have hU2card : t.2.1.card = ℓ :=
              (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp2R).1).2
            -- `mapToSub t ∈ RSpace m₁ ℓ`.
            have hcardImg : (t.2.1.image inv).card = ℓ := by
              rw [Finset.card_image_of_injOn, hU2card]
              intro x hx y hy hxy
              rw [← hinv_eq x (hsubq hx), ← hinv_eq y (hsubq hy), hxy]
            rw [Finset.mem_coe, ac0BadSet, Finset.mem_filter]
            refine ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, hcardImg⟩, Finset.mem_univ _⟩, ?_⟩
            -- If `C₁|_{mapToSub t}` had a depth-`≤ r` DT `dt₁`, lifting `dt₁` via `emb` would
            -- compute `C|_{t.2}`, contradicting `hp2NotDT`!
            rintro ⟨dt₁, hdt₁_d, hdt₁_ev⟩
            apply hp2NotDT
            refine ⟨dt₁.mapVars (fun i => emb i), by rw [DecisionTree.depth_mapVars]; exact hdt₁_d,
              fun y => ?_⟩
            rw [DecisionTree.eval_mapVars, hdt₁_ev]
            have hcomp : completeWith (restrictOf q)
                (completeWith (restrictOf (t.2.1, t.2.2)) y) =
                completeWith (restrictOf t.2) y := by
              funext x
              simp only [completeWith, restrictOf]
              by_cases hx1 : x ∈ q.1
              · simp [hx1]
              · have hx2 : x ∉ t.2.1 := fun hm => hx1 (hsubq hm)
                have hmx : q.2 x = t.2.2 x := by
                  rw [← htMask]; unfold maskOut; rw [htU1, ite_eq_right hx1]
                simp [hx1, hx2, hmx]
            have hinner_eq :
                completeWith (restrictOf (mapToSub t)) (fun j => y (emb j)) =
                (fun i : Fin m₁ => completeWith (restrictOf t.2) y (emb i)) := by
              funext i
              simp only [completeWith, restrictOf, mapToSub]
              have hmem_iff : i ∈ t.2.1.image inv ↔ emb i ∈ t.2.1 := by
                constructor
                · intro hm
                  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
                  rwa [hinv_eq v (hsubq hv)]
                · intro hm
                  exact Finset.mem_image.mpr ⟨emb i, hm, hinv_emb i⟩
              by_cases hi : i ∈ t.2.1.image inv
              · have hi' : emb i ∈ t.2.1 := hmem_iff.mp hi
                simp [hi, hi']
              · have hi' : emb i ∉ t.2.1 := mt hmem_iff.mpr hi
                simp [hi, hi']
            rw [hinner_eq, hpb.2.2.2, hcol.2.2.2.2, hcomp]
          · -- Injectivity of `mapToSub` on the fiber fixing `(t.1, maskOut t.1 t.2.2) = q`.
            intro t₁ ht₁ t₂ ht₂ heq
            have hq1 := (Finset.mem_filter.mp ht₁).2
            have hq2 := (Finset.mem_filter.mp ht₂).2
            have hU1_1 : t₁.1 = q.1 := congrArg Prod.fst hq1
            have hU1_2 : t₂.1 = q.1 := congrArg Prod.fst hq2
            have hM1 : maskOut t₁.1 t₁.2.2 = q.2 := congrArg Prod.snd hq1
            have hM2 : maskOut t₂.1 t₂.2.2 = q.2 := congrArg Prod.snd hq2
            have hsub1 : t₁.2.1 ⊆ q.1 := hU1_1 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp
              (Finset.mem_filter.mp ht₁).1).1).2
            have hsub2 : t₂.2.1 ⊆ q.1 := hU1_2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp
              (Finset.mem_filter.mp ht₂).1).1).2
            have himg_eq : t₁.2.1.image inv = t₂.2.1.image inv := congrArg Prod.fst heq
            have ha_in_eq : (fun i => t₁.2.2 (emb i)) = (fun i => t₂.2.2 (emb i)) :=
              congrArg Prod.snd heq
            have hU2_eq : t₁.2.1 = t₂.2.1 := by
              ext x; constructor <;> intro hx
              · have : inv x ∈ t₂.2.1.image inv := himg_eq ▸ Finset.mem_image_of_mem inv hx
                obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
                have hxy : y = x := by
                  rw [← hinv_eq y (hsub2 hy), hyx, hinv_eq x (hsub1 hx)]
                exact hxy ▸ hy
              · have : inv x ∈ t₁.2.1.image inv := himg_eq.symm ▸ Finset.mem_image_of_mem inv hx
                obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
                have hxy : y = x := by
                  rw [← hinv_eq y (hsub1 hy), hyx, hinv_eq x (hsub2 hx)]
                exact hxy ▸ hy
            have ha_eq : t₁.2.2 = t₂.2.2 := by
              funext x
              by_cases hx : x ∈ q.1
              · have h1 := congrFun ha_in_eq (inv x)
                rwa [hinv_eq x hx] at h1
              · have h1 : q.2 x = t₁.2.2 x := by
                  rw [← hM1]; unfold maskOut; rw [hU1_1, ite_eq_right hx]
                have h2 : q.2 x = t₂.2.2 x := by
                  rw [← hM2]; unfold maskOut; rw [hU1_2, ite_eq_right hx]
                exact h1.symm.trans h2
            exact Prod.ext (hU1_1.trans hU1_2.symm) (Prod.ext hU2_eq ha_eq)
        have hih := ac0_multi_round_switching d m₁ r C₁ hr hC1_dep hC1_bw hm₁_ge
        rw [← hℓ_eq] at hih
        calc
          (badT2.filter (fun t => (t.1, maskOut t.1 t.2.2) = q)).card * 2 ^ r
              ≤ (ac0BadSet C₁ r ℓ).card * 2 ^ r := Nat.mul_le_mul_right _ hcard_le
          _ ≤ d * C₁.gateCount * (RSpace m₁ ℓ).card := hih
          _ ≤ d * C.gateCount * (RSpace m₁ ℓ).card :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hC1_gc)
      -- Sum `hbadT2_per_q` over `q ∈ goodOut`.
      have hbadT2_le :
          badT2.card * 2 ^ r ≤ d * C.gateCount * (m.choose m₁ * m₁.choose ℓ * 2 ^ m) := by
        have hfib :
            badT2.card = ∑ q ∈ goodOut,
              (badT2.filter (fun t => (t.1, maskOut t.1 t.2.2) = q)).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
            (g := fun t => (t.1, maskOut t.1 t.2.2)) (t := goodOut)]
          · apply Finset.sum_congr rfl; intro q _; rw [Finset.card_eq_sum_ones]
          · intro t ht
            obtain ⟨htT, hnotB1⟩ := Finset.mem_filter.mp ht
            obtain ⟨htP, _⟩ := Finset.mem_filter.mp htT
            have hU1p := (Finset.mem_product.mp htP).1
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_product.mpr ⟨hU1p, Finset.mem_univ _⟩,
              fun x hx => by simp [maskOut, hx], fun hmem => hnotB1 ?_⟩
            rw [multiBadSet, Finset.mem_filter] at hmem ⊢
            refine ⟨Finset.mem_product.mpr ⟨hU1p, Finset.mem_univ _⟩, ?_⟩
            simpa only [hrestrict_mask] using hmem.2
        rw [hfib, Finset.sum_mul]
        calc
          ∑ q ∈ goodOut, (badT2.filter (fun t => (t.1, maskOut t.1 t.2.2) = q)).card * 2 ^ r
              ≤ ∑ _q ∈ goodOut, (d * C.gateCount * (RSpace m₁ ℓ).card) :=
                Finset.sum_le_sum fun q hq => hbadT2_per_q q hq
          _ = goodOut.card * (d * C.gateCount * (RSpace m₁ ℓ).card) := by
                rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (m.choose m₁ * 2 ^ (m - m₁)) * (d * C.gateCount * (m₁.choose ℓ * 2 ^ m₁)) := by
                rw [card_RSpace]
                exact Nat.mul_le_mul_right _ hgoodOut_card
          _ = d * C.gateCount * (m.choose m₁ * m₁.choose ℓ * (2 ^ (m - m₁) * 2 ^ m₁)) := by ring
          _ = d * C.gateCount * (m.choose m₁ * m₁.choose ℓ * 2 ^ m) := by
                rw [← pow_add, Nat.sub_add_cancel hm₁_le]
      -- Combine Round 1 + Round 2 and cancel `(m - ℓ).choose (m₁ - ℓ) > 0`!
      have hchoose_eq : m.choose m₁ * m₁.choose ℓ = m.choose ℓ * (m - ℓ).choose (m₁ - ℓ) :=
        Nat.choose_mul hℓ_le_m₁
      have hcomb :
          ((ac0BadSet C r ℓ).card * 2 ^ r) * (m - ℓ).choose (m₁ - ℓ) ≤
            ((d + 1) * C.gateCount * (RSpace m ℓ).card) * (m - ℓ).choose (m₁ - ℓ) := by
        calc
          ((ac0BadSet C r ℓ).card * 2 ^ r) * (m - ℓ).choose (m₁ - ℓ)
              = ((ac0BadSet C r ℓ).card * (m - ℓ).choose (m₁ - ℓ)) * 2 ^ r := by ring
          _ = (badT1.card + badT2.card) * 2 ^ r := by rw [htriples_lower, htriples_split]
          _ = badT1.card * 2 ^ r + badT2.card * 2 ^ r := by ring
          _ ≤ ((multiBadSet Fs r m₁).card * m₁.choose ℓ) * 2 ^ r +
                d * C.gateCount * (m.choose m₁ * m₁.choose ℓ * 2 ^ m) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ hbadT1_le) hbadT2_le
          _ = ((multiBadSet Fs r m₁).card * 2 ^ r) * m₁.choose ℓ +
                d * C.gateCount * (m.choose m₁ * m₁.choose ℓ * 2 ^ m) := by ring
          _ ≤ (C.gateCount * (RSpace m m₁).card) * m₁.choose ℓ +
                d * C.gateCount * (m.choose m₁ * m₁.choose ℓ * 2 ^ m) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hbad1_bound) _
          _ = (d + 1) * C.gateCount * (m.choose m₁ * m₁.choose ℓ * 2 ^ m) := by
              rw [card_RSpace]; ring
          _ = ((d + 1) * C.gateCount * (RSpace m ℓ).card) * (m - ℓ).choose (m₁ - ℓ) := by
              rw [card_RSpace, hchoose_eq]; ring
      have hpos_ch : 0 < (m - ℓ).choose (m₁ - ℓ) :=
        Nat.choose_pos (Nat.sub_le_sub_right hm₁_le ℓ)
      exact Nat.le_of_mul_le_mul_right hcomb hpos_ch

/-- Exact expectation of a restricted Fourier coefficient under averaging over fixed coordinates:
for any `U : Finset (Fin m)` and `S ⊆ U`,
`𝔼_a[fourierCoeff (restrictFn f (restrictOf (U, a))) S] = fourierCoeff f S`. -/
theorem restrict_fourierCoeff_expect_eq {m : Nat} (f : (Fin m → Bool) → ℝ)
    (U S : Finset (Fin m)) (hSU : S ⊆ U) :
    uniformExpect (fun a : Fin m → Bool => fourierCoeff (restrictFn f (restrictOf (U, a))) S) =
      fourierCoeff f S := by
  unfold fourierCoeff uniformExpect restrictFn completeAssign restrictOf
  have hswap :
      (Fintype.card (Fin m → Bool) : ℝ)⁻¹ *
        ∑ a : Fin m → Bool, (Fintype.card (Fin m → Bool) : ℝ)⁻¹ *
          ∑ y : Fin m → Bool, f (fun x => (if x ∈ U then none else some (a x)).getD (y x)) *
            fourierChar S y =
      ((Fintype.card (Fin m → Bool) : ℝ)⁻¹ * (Fintype.card (Fin m → Bool) : ℝ)⁻¹) *
        ∑ p : (Fin m → Bool) × (Fin m → Bool),
          f (fun x => if x ∈ U then p.2 x else p.1 x) * fourierChar S p.2 := by
    rw [Fintype.sum_prod_type, ← Finset.mul_sum, mul_assoc]
    congr 2; apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro y _
    congr 2; funext x; by_cases hx : x ∈ U <;> simp [hx]
  rw [hswap]
  -- Bijection `(a, y) ↦ (merge U a y, merge U y a)` preserves `Fin m → Bool × Fin m → Bool`.
  let swapU : Equiv.Perm ((Fin m → Bool) × (Fin m → Bool)) :=
    { toFun := fun p => (fun x => if x ∈ U then p.2 x else p.1 x,
        fun x => if x ∈ U then p.1 x else p.2 x)
      invFun := fun p => (fun x => if x ∈ U then p.2 x else p.1 x,
        fun x => if x ∈ U then p.1 x else p.2 x)
      left_inv := fun p => by
        ext x <;> (dsimp only; split_ifs <;> rfl)
      right_inv := fun p => by
        ext x <;> (dsimp only; split_ifs <;> rfl) }
  have hbij :
      ∑ p : (Fin m → Bool) × (Fin m → Bool),
          f (fun x => if x ∈ U then p.2 x else p.1 x) * fourierChar S p.2 =
      ∑ p : (Fin m → Bool) × (Fin m → Bool), f p.1 * fourierChar S p.1 := by
    rw [← Equiv.sum_comp swapU]
    apply Finset.sum_congr rfl; intro p _
    have h1 : (fun x => if x ∈ U then (swapU p).2 x else (swapU p).1 x) = p.1 := by
      funext x; by_cases hx : x ∈ U <;> simp [swapU, hx]
    have h2 : fourierChar S (swapU p).2 = fourierChar S p.1 := by
      unfold fourierChar; apply Finset.prod_congr rfl; intro x hx
      have hxU : x ∈ U := hSU hx
      simp [swapU, hxU]
    rw [h1, h2]
  rw [hbij, Fintype.sum_prod_type]
  have hconst : ∀ z : Fin m → Bool,
      ∑ _w : Fin m → Bool, f z * fourierChar S z =
        (Fintype.card (Fin m → Bool) : ℝ) * (f z * fourierChar S z) := by
    intro z; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hconst, ← Finset.mul_sum]
  have hcard_ne : (Fintype.card (Fin m → Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard_ne]

/-- **Jensen Random-Restriction Lower Bound on Level-2 `L₁` Weight:**
For `2 ≤ ℓ ≤ m`,
`(ℓ * (ℓ - 1) / (m * (m - 1))) * L_{1, 2}(f) ≤ 𝔼_{p ∈ RSpace m ℓ}[L_{1, 2}(f|_{restrictOf p})]`. -/
theorem fourierL1Level2_le_expect_restrict {m ℓ : Nat} (hℓ2 : 2 ≤ ℓ) (hℓm : ℓ ≤ m)
    (f : (Fin m → Bool) → ℝ) :
    (((ℓ * (ℓ - 1) : Nat) : ℝ) / ((m * (m - 1) : Nat) : ℝ)) * fourierL1Level f 2 ≤
      ((RSpace m ℓ).card : ℝ)⁻¹ *
        ∑ p ∈ RSpace m ℓ, fourierL1Level (restrictFn f (restrictOf p)) 2 := by
  have hcoeff_sum : ∀ S : Finset (Fin m), S.card = 2 →
      (((m - 2).choose (ℓ - 2) : ℝ) * (2 ^ m : ℝ)) * |fourierCoeff f S| ≤
        ∑ p ∈ RSpace m ℓ, |fourierCoeff (restrictFn f (restrictOf p)) S| := by
    intro S hS
    have hsub : (RSpace m ℓ).filter (fun p => S ⊆ p.1) ⊆ RSpace m ℓ := Finset.filter_subset _ _
    have hge_filt :
        ∑ p ∈ (RSpace m ℓ).filter (fun p => S ⊆ p.1),
            |fourierCoeff (restrictFn f (restrictOf p)) S| ≤
          ∑ p ∈ RSpace m ℓ, |fourierCoeff (restrictFn f (restrictOf p)) S| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    have hprod_filt :
        (RSpace m ℓ).filter (fun p => S ⊆ p.1) =
          ((Finset.univ : Finset (Fin m)).powersetCard ℓ |>.filter (fun U => S ⊆ U)) ×ˢ
            (Finset.univ : Finset (Assignment m)) := by
      ext p; simp [RSpace, Finset.mem_filter, Finset.mem_product, and_assoc]
    have hperU : ∀ U : Finset (Fin m), S ⊆ U →
        (2 ^ m : ℝ) * |fourierCoeff f S| ≤
          ∑ a : Assignment m, |fourierCoeff (restrictFn f (restrictOf (U, a))) S| := by
      intro U hSU
      have hexp := restrict_fourierCoeff_expect_eq f U S hSU
      have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 ^ m : ℝ) := by
        simp [Fintype.card_fun]
      have htri := abs_uniformExpect_le
        (fun a : Fin m → Bool => fourierCoeff (restrictFn f (restrictOf (U, a))) S)
      rw [hexp] at htri
      unfold uniformExpect at htri
      rw [hcard] at htri
      have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      exact (le_inv_mul_iff₀ hpos).mp htri
    have hcard_sup := card_supersets_powersetCard hℓ2 hℓm hS
    calc
      (((m - 2).choose (ℓ - 2) : ℝ) * (2 ^ m : ℝ)) * |fourierCoeff f S|
          = ∑ _U ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ |>.filter (fun U => S ⊆ U),
              (2 ^ m : ℝ) * |fourierCoeff f S| := by
            rw [Finset.sum_const, hcard_sup, nsmul_eq_mul]; ring
      _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ |>.filter (fun U => S ⊆ U),
              ∑ a : Assignment m, |fourierCoeff (restrictFn f (restrictOf (U, a))) S| :=
            Finset.sum_le_sum fun U hU => hperU U (Finset.mem_filter.mp hU).2
      _ = ∑ p ∈ (RSpace m ℓ).filter (fun p => S ⊆ p.1),
              |fourierCoeff (restrictFn f (restrictOf p)) S| := by
            rw [hprod_filt, Finset.sum_product]
      _ ≤ ∑ p ∈ RSpace m ℓ, |fourierCoeff (restrictFn f (restrictOf p)) S| := hge_filt
  -- Sum `hcoeff_sum` over all `S` with `S.card = 2`.
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (Fin m))).filter
    (fun S => S.card = 2)) fun S hS => hcoeff_sum S (Finset.mem_filter.mp hS).2
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum
  have hchoose2 : m.choose ℓ * (ℓ * (ℓ - 1)) = (m - 2).choose (ℓ - 2) * (m * (m - 1)) := by
    have h1 : m.choose ℓ * ℓ.choose 2 = m.choose 2 * (m - 2).choose (ℓ - 2) :=
      Nat.choose_mul hℓ2
    have htwo : ∀ k : Nat, k.choose 2 * 2 = k * (k - 1) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          cases k with
          | zero => rfl
          | succ k =>
              rw [Nat.choose_succ_succ, Nat.add_mul, ih, Nat.choose_one_right]
              simp only [Nat.add_sub_cancel]
              ring
    have hℓc2 : ℓ.choose 2 * 2 = ℓ * (ℓ - 1) := htwo ℓ
    have hmc2 : m.choose 2 * 2 = m * (m - 1) := htwo m
    calc
      m.choose ℓ * (ℓ * (ℓ - 1)) = m.choose ℓ * (ℓ.choose 2 * 2) := by rw [hℓc2]
      _ = (m.choose ℓ * ℓ.choose 2) * 2 := by ring
      _ = (m.choose 2 * (m - 2).choose (ℓ - 2)) * 2 := by rw [h1]
      _ = (m - 2).choose (ℓ - 2) * (m.choose 2 * 2) := by ring
      _ = (m - 2).choose (ℓ - 2) * (m * (m - 1)) := by rw [hmc2]
  have hm_pos : (0 : ℝ) < ((m * (m - 1) : Nat) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hR_pos : (0 : ℝ) < ((RSpace m ℓ).card : ℝ) := by
    rw [card_RSpace]; exact_mod_cast Nat.mul_pos (Nat.choose_pos hℓm) (Nat.pow_pos (by omega))
  have hratio_eq :
      ((m - 2).choose (ℓ - 2) : ℝ) * (2 ^ m : ℝ) / ((RSpace m ℓ).card : ℝ) =
        ((ℓ * (ℓ - 1) : Nat) : ℝ) / ((m * (m - 1) : Nat) : ℝ) := by
    rw [card_RSpace, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hchR : (m.choose ℓ : ℝ) * ((ℓ * (ℓ - 1) : Nat) : ℝ) =
        ((m - 2).choose (ℓ - 2) : ℝ) * ((m * (m - 1) : Nat) : ℝ) := by
      exact_mod_cast hchoose2
    have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hchpos : (0 : ℝ) < (m.choose ℓ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hℓm)
    have hden_ne : (m.choose ℓ : ℝ) * (2 ^ m : ℝ) ≠ 0 := (mul_pos hchpos h2pos).ne'
    rw [div_eq_div_iff hden_ne hm_pos.ne']
    nlinarith
  rw [← hratio_eq, div_mul_eq_mul_div, div_le_iff₀ hR_pos]
  have hrhs_eq :
      ((RSpace m ℓ).card : ℝ)⁻¹ *
        (∑ p ∈ RSpace m ℓ, fourierL1Level (restrictFn f (restrictOf p)) 2) *
        ((RSpace m ℓ).card : ℝ) =
      ∑ p ∈ RSpace m ℓ, fourierL1Level (restrictFn f (restrictOf p)) 2 := by
    field_simp [hR_pos.ne']
  rw [hrhs_eq]
  exact hsum

/-- Switching-depth parameter `r(d, w, S, m) = max (max w 1) (log₂(d * S * m² + 1) + 1)`. -/
def switchingDepthParam (d w S m : Nat) : Nat :=
  max (max w 1) (Nat.log 2 (d * S * m ^ 2 + 1) + 1)

/-- Explicit polynomial-in-`r` level-2 Fourier upper bound `4 * (32 * r)^(2 * d) * (r² + 1)`. -/
def ac0L1Level2Bound (d w S m : Nat) : ℝ :=
  let r := switchingDepthParam d w S m
  4 * ((32 * r : ℝ) ^ (2 * d)) * ((r : ℝ) ^ 2 + 1)

/-- **Unconditional `AC⁰` Level-2 Fourier `L₁` Bound (`ac0_fourier_l1_level2_bound`):**
Every `AC0Formula m` with `C.depth ≤ d`, `C.bottomWidth ≤ w`, `C.gateCount ≤ S`, and
`4 * (32 * r) ^ d ≤ m` (where `r = switchingDepthParam d w S m`) satisfies:
`L_{1, 2}(boolToReal ∘ C.eval) ≤ 4 * (32 * r)^(2 * d) * (r² + 1)`. -/
theorem ac0_fourier_l1_level2_bound {m d w S : Nat} (C : AC0Formula m)
    (hd : C.depth ≤ d) (hw : C.bottomWidth ≤ w) (hS : C.gateCount ≤ S)
    (hm : 4 * (32 * switchingDepthParam d w S m) ^ d ≤ m) :
    fourierL1Level (fun x => boolToReal (C.eval x)) 2 ≤ ac0L1Level2Bound d w S m := by
  let r := switchingDepthParam d w S m
  have hr1 : 1 ≤ r := (Nat.le_max_right w 1).trans (Nat.le_max_left _ _)
  have hrw : w ≤ r := (Nat.le_max_left w 1).trans (Nat.le_max_left _ _)
  have hlog : d * S * m ^ 2 < 2 ^ r := by
    have hle : Nat.log 2 (d * S * m ^ 2 + 1) + 1 ≤ r := Nat.le_max_right _ _
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (d * S * m ^ 2 + 1)
    exact (Nat.lt_of_succ_le (Nat.le_refl _)).trans (hlt.trans_le (Nat.pow_le_pow_right (by omega) hle))
  let B : Nat := 32 * r
  let ℓ : Nat := m / B ^ d
  have hBd_pos : 1 ≤ B ^ d := Nat.one_le_pow d B (by omega)
  have hℓ_ge4 : 4 ≤ ℓ := (Nat.le_div_iff_mul_le hBd_pos).mpr hm
  have hℓ2 : 2 ≤ ℓ := by omega
  have hℓm : ℓ ≤ m := Nat.div_le_self m (B ^ d)
  have hm_ge : B ^ d ≤ m := (Nat.le_mul_of_pos_left _ (by omega : 0 < 4)).trans hm
  have hsw := ac0_multi_round_switching d m r C hr1 hd (hw.trans hrw) hm_ge
  let f : (Fin m → Bool) → ℝ := fun x => boolToReal (C.eval x)
  have hjensen := fourierL1Level2_le_expect_restrict hℓ2 hℓm f
  -- Split `∑ p ∈ RSpace m ℓ` into good (`p ∉ ac0BadSet C r ℓ`) and bad (`p ∈ ac0BadSet C r ℓ`).
  have hR_pos : (0 : ℝ) < ((RSpace m ℓ).card : ℝ) := by
    rw [card_RSpace]; exact_mod_cast Nat.mul_pos (Nat.choose_pos hℓm) (Nat.pow_pos (by omega))
  have hexp_le :
      ((RSpace m ℓ).card : ℝ)⁻¹ *
        ∑ p ∈ RSpace m ℓ, fourierL1Level (restrictFn f (restrictOf p)) 2 ≤
        (r : ℝ) ^ 2 + 1 := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (RSpace m ℓ)
      (fun p => p ∈ ac0BadSet C r ℓ)
      (fun p => fourierL1Level (restrictFn f (restrictOf p)) 2)).symm
    have hgood_term : ∀ p ∈ (RSpace m ℓ).filter (fun p => ¬ p ∈ ac0BadSet C r ℓ),
        fourierL1Level (restrictFn f (restrictOf p)) 2 ≤ (r : ℝ) ^ 2 := by
      intro p hp
      obtain ⟨hpR, hnotbad⟩ := Finset.mem_filter.mp hp
      have hex : ∃ t : DecisionTree m, t.depth ≤ r ∧ ∀ y : Assignment m,
          t.eval y = C.eval (completeWith (restrictOf p) y) := by
        by_contra hno
        exact hnotbad (mem_ac0BadSet.mpr ⟨hpR, hno⟩)
      obtain ⟨t, ht_d, ht_ev⟩ := hex
      have hfn : restrictFn f (restrictOf p) = fun y => boolToReal (t.eval y) := by
        funext y; unfold restrictFn f; rw [ht_ev y]; rfl
      rw [hfn]
      calc
        fourierL1Level (fun y => boolToReal (t.eval y)) 2
            ≤ (r.choose 2 : ℝ) := decisionTree_fourierL1Level_le r t ht_d 2
        _ ≤ (r : ℝ) ^ 2 := by exact_mod_cast nat_choose_le_pow r 2
    have hbad_term : ∀ p ∈ (RSpace m ℓ).filter (fun p => p ∈ ac0BadSet C r ℓ),
        fourierL1Level (restrictFn f (restrictOf p)) 2 ≤ (m : ℝ) ^ 2 := by
      intro p _
      have := fourierL1Level_two_le_sq (α := Fin m)
        (f := restrictFn f (restrictOf p)) (fun y => abs_boolToReal_le_one _)
      simpa using this
    have hbad_eq : (RSpace m ℓ).filter (fun p => p ∈ ac0BadSet C r ℓ) = ac0BadSet C r ℓ := by
      ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hp; exact (mem_ac0BadSet.mp hp).1
    have hbad_sum : ((ac0BadSet C r ℓ).card : ℝ) * (m : ℝ) ^ 2 ≤ ((RSpace m ℓ).card : ℝ) := by
      have hnat : (ac0BadSet C r ℓ).card * m ^ 2 * 2 ^ r ≤ (RSpace m ℓ).card * 2 ^ r := by
        calc
          (ac0BadSet C r ℓ).card * m ^ 2 * 2 ^ r
              = ((ac0BadSet C r ℓ).card * 2 ^ r) * m ^ 2 := by ring
          _ ≤ (d * C.gateCount * (RSpace m ℓ).card) * m ^ 2 := Nat.mul_le_mul_right _ hsw
          _ ≤ (d * S * (RSpace m ℓ).card) * m ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hS))
          _ = (RSpace m ℓ).card * (d * S * m ^ 2) := by ring
          _ ≤ (RSpace m ℓ).card * 2 ^ r := Nat.mul_le_mul_left _ (Nat.le_of_lt hlog)
      exact_mod_cast Nat.le_of_mul_le_mul_right hnat (Nat.pow_pos (by omega : 0 < 2))
    have htot_sum :
        ∑ p ∈ RSpace m ℓ, fourierL1Level (restrictFn f (restrictOf p)) 2 ≤
          ((RSpace m ℓ).card : ℝ) * ((r : ℝ) ^ 2 + 1) := by
      rw [hpart]
      have h1 : ∑ p ∈ (RSpace m ℓ).filter (fun p => p ∈ ac0BadSet C r ℓ),
            fourierL1Level (restrictFn f (restrictOf p)) 2 ≤ ((RSpace m ℓ).card : ℝ) := by
        calc
          ∑ p ∈ (RSpace m ℓ).filter (fun p => p ∈ ac0BadSet C r ℓ),
              fourierL1Level (restrictFn f (restrictOf p)) 2
              ≤ ∑ _p ∈ (RSpace m ℓ).filter (fun p => p ∈ ac0BadSet C r ℓ), (m : ℝ) ^ 2 :=
                Finset.sum_le_sum hbad_term
          _ = (((RSpace m ℓ).filter (fun p => p ∈ ac0BadSet C r ℓ)).card : ℝ) * (m : ℝ) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((ac0BadSet C r ℓ).card : ℝ) * (m : ℝ) ^ 2 := by rw [hbad_eq]
          _ ≤ ((RSpace m ℓ).card : ℝ) := hbad_sum
      have h2 : ∑ p ∈ (RSpace m ℓ).filter (fun p => ¬ p ∈ ac0BadSet C r ℓ),
            fourierL1Level (restrictFn f (restrictOf p)) 2 ≤
            ((RSpace m ℓ).card : ℝ) * (r : ℝ) ^ 2 := by
        calc
          ∑ p ∈ (RSpace m ℓ).filter (fun p => ¬ p ∈ ac0BadSet C r ℓ),
              fourierL1Level (restrictFn f (restrictOf p)) 2
              ≤ ∑ _p ∈ (RSpace m ℓ).filter (fun p => ¬ p ∈ ac0BadSet C r ℓ), (r : ℝ) ^ 2 :=
                Finset.sum_le_sum hgood_term
          _ = (((RSpace m ℓ).filter (fun p => ¬ p ∈ ac0BadSet C r ℓ)).card : ℝ) * (r : ℝ) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((RSpace m ℓ).card : ℝ) * (r : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (sq_nonneg _)
      linarith
    calc
      ((RSpace m ℓ).card : ℝ)⁻¹ *
          ∑ p ∈ RSpace m ℓ, fourierL1Level (restrictFn f (restrictOf p)) 2
          ≤ ((RSpace m ℓ).card : ℝ)⁻¹ * (((RSpace m ℓ).card : ℝ) * ((r : ℝ) ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left htot_sum (inv_nonneg.mpr hR_pos.le)
      _ = (r : ℝ) ^ 2 + 1 := by field_simp [hR_pos.ne']
  -- Compare `m * (m - 1) / (ℓ * (ℓ - 1)) ≤ 4 * B^(2 * d)`.
  have hscale : ((m * (m - 1) : Nat) : ℝ) ≤
      4 * ((B : ℝ) ^ (2 * d)) * ((ℓ * (ℓ - 1) : Nat) : ℝ) := by
    have h1 : m ≤ (ℓ + 1) * B ^ d := by
      dsimp only [ℓ]
      have := Nat.lt_mul_div_succ m hBd_pos
      rw [mul_comm] at this; exact Nat.le_of_lt this
    have h2 : (ℓ + 1) * (ℓ + 1) ≤ 4 * (ℓ * (ℓ - 1)) := by
      have hsub : ℓ = (ℓ - 1) + 1 := by omega
      have hge3 : 3 ≤ ℓ - 1 := by omega
      -- Write `k = ℓ - 1 ≥ 3`: `(k + 2)^2 = k^2 + 4k + 4 ≤ 4k^2 + 4k = 4(k + 1)k` since `4 ≤ 3k^2`!
      set k := ℓ - 1
      have h3 : 4 ≤ 3 * k * k := by nlinarith
      nlinarith
    have hnat' : m * (m - 1) ≤ 4 * (B ^ d) ^ 2 * (ℓ * (ℓ - 1)) := by
      calc
        m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
        _ ≤ ((ℓ + 1) * B ^ d) * ((ℓ + 1) * B ^ d) := Nat.mul_le_mul h1 h1
        _ = (B ^ d) ^ 2 * ((ℓ + 1) * (ℓ + 1)) := by ring
        _ ≤ (B ^ d) ^ 2 * (4 * (ℓ * (ℓ - 1))) := Nat.mul_le_mul_left _ h2
        _ = 4 * (B ^ d) ^ 2 * (ℓ * (ℓ - 1)) := by ring
    have hreal : ((m * (m - 1) : Nat) : ℝ) ≤
        ((4 * (B ^ d) ^ 2 * (ℓ * (ℓ - 1)) : Nat) : ℝ) := Nat.cast_le.mpr hnat'
    rw [show 2 * d = d * 2 by ring, pow_mul]
    push_cast at hreal ⊢
    linarith
  have hℓpos : (0 : ℝ) < ((ℓ * (ℓ - 1) : Nat) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hmpos : (0 : ℝ) < ((m * (m - 1) : Nat) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hcomb : (((ℓ * (ℓ - 1) : Nat) : ℝ) / ((m * (m - 1) : Nat) : ℝ)) * fourierL1Level f 2 ≤
      (r : ℝ) ^ 2 + 1 := hjensen.trans hexp_le
  have hmul : ((ℓ * (ℓ - 1) : Nat) : ℝ) * fourierL1Level f 2 ≤
      ((m * (m - 1) : Nat) : ℝ) * ((r : ℝ) ^ 2 + 1) := by
    rwa [div_mul_eq_mul_div, div_le_iff₀ hmpos, mul_comm ((r : ℝ) ^ 2 + 1)] at hcomb
  have hfin : ((ℓ * (ℓ - 1) : Nat) : ℝ) * fourierL1Level f 2 ≤
      ((ℓ * (ℓ - 1) : Nat) : ℝ) * (4 * ((B : ℝ) ^ (2 * d)) * ((r : ℝ) ^ 2 + 1)) := by
    calc
      ((ℓ * (ℓ - 1) : Nat) : ℝ) * fourierL1Level f 2
          ≤ ((m * (m - 1) : Nat) : ℝ) * ((r : ℝ) ^ 2 + 1) := hmul
      _ ≤ (4 * ((B : ℝ) ^ (2 * d)) * ((ℓ * (ℓ - 1) : Nat) : ℝ)) * ((r : ℝ) ^ 2 + 1) :=
          mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = ((ℓ * (ℓ - 1) : Nat) : ℝ) * (4 * ((B : ℝ) ^ (2 * d)) * ((r : ℝ) ^ 2 + 1)) := by ring
  have hfinal := le_of_mul_le_mul_left hfin hℓpos
  simpa [ac0L1Level2Bound, B, r, f] using hfinal

/-! ## Section 6: `AC⁰` Fooling, Promise Counterexample, and `AC⁰` DAG Unrolling -/

/-- Pull an `AC0Formula (2 * 2^n)` onto `ForrCoord n → Bool` via `forrCoordEquiv n`. -/
noncomputable def evalAC0OnForr {n : Nat} (C : AC0Formula (2 * 2 ^ n))
    (fg : ForrCoord n → Bool) : Bool :=
  C.eval (fun i => fg ((forrCoordEquiv n).symm i))

/-- **Raz–Tal Unconditional `AC⁰` Forrelation Pseudorandomness Theorem:**
Every `AC0Formula (2 * 2^n)` of depth `≤ d`, bottom width `≤ w`, and `gateCount ≤ S`
(with `n ≥ 2` and `4 * (32 * r)^d ≤ 2 * 2^n`) distinguishes `forrPMF n` from uniform by at most
`8 * ε(n) * ac0L1Level2Bound d w S (2 * 2^n) / √(2^n) + 1 / (8 √(2^n))`. -/
theorem raztal_ac0_fooling_forrelation {n d w S : Nat} (hn : 2 ≤ n)
    (C : AC0Formula (2 * 2 ^ n)) (hd : C.depth ≤ d) (hw : C.bottomWidth ≤ w)
    (hS : C.gateCount ≤ S)
    (hm : 4 * (32 * switchingDepthParam d w S (2 * 2 ^ n)) ^ d ≤ 2 * 2 ^ n) :
    |(∑ fg : ForrCoord n → Bool, forrPMF n fg * boolToReal (evalAC0OnForr C fg)) -
        uniformExpect (fun fg : ForrCoord n → Bool => boolToReal (evalAC0OnForr C fg))| ≤
      8 * rtEps n * ac0L1Level2Bound d w S (2 * 2 ^ n) / Real.sqrt (2 ^ n : ℝ) +
        1 / (8 * Real.sqrt (2 ^ n : ℝ)) := by
  apply raztal_stopped_walk_fooling hn (fun _ => abs_boolToReal_le_one _)
  intro ρ
  let e := forrCoordEquiv n
  let ρ' : Fin (2 * 2 ^ n) → Option Bool := fun i => ρ (e.symm i)
  have hfn : restrictFn (fun fg => boolToReal (evalAC0OnForr C fg)) ρ =
      fun y : ForrCoord n → Bool => boolToReal ((C.restrict ρ').eval (fun i => y (e.symm i))) := by
    funext y
    unfold restrictFn evalAC0OnForr
    rw [AC0Formula.eval_restrict]
    rfl
  rw [hfn, fourierL1Level_comp_equiv e (fun x => boolToReal ((C.restrict ρ').eval x)) 2]
  exact ac0_fourier_l1_level2_bound (C.restrict ρ')
    (by rw [AC0Formula.depth_restrict]; exact hd)
    ((AC0Formula.bottomWidth_restrict_le ρ' C).trans hw)
    (by rw [AC0Formula.gateCount_restrict]; exact hS)
    hm

/-- **Concrete Forrelation Promise Counterexample Against Any `AC⁰` Formula:**
Whenever `8 * ε(n) * L₂ / √(2^n) + 1 / (8 √(2^n)) + 256 / (2^n * ε(n)²) < ε(n) / 8`,
there exists a concrete Boolean slice `fg : ForrCoord n → Bool` such that EITHER:
- `fg` is a **promise-YES** instance (`Φ(fg) ≥ ε(n) / 8`) rejected by `C`, OR
- `fg` is a **promise-NO** instance (`|Φ(fg)| ≤ ε(n) / 16`) accepted by `C`. -/
theorem exists_forrelation_promise_counterexample {n d w S : Nat} (hn : 2 ≤ n)
    (C : AC0Formula (2 * 2 ^ n)) (hd : C.depth ≤ d) (hw : C.bottomWidth ≤ w)
    (hS : C.gateCount ≤ S)
    (hm : 4 * (32 * switchingDepthParam d w S (2 * 2 ^ n)) ^ d ≤ 2 * 2 ^ n)
    (hmargin :
      8 * rtEps n * ac0L1Level2Bound d w S (2 * 2 ^ n) / Real.sqrt (2 ^ n : ℝ) +
        1 / (8 * Real.sqrt (2 ^ n : ℝ)) + 256 / ((2 ^ n : ℝ) * rtEps n ^ 2) <
      rtEps n / 8) :
    ∃ fg : ForrCoord n → Bool,
      (rtEps n / 8 ≤ forrelationSlice n fg ∧ evalAC0OnForr C fg = false) ∨
      (|forrelationSlice n fg| ≤ rtEps n / 16 ∧ evalAC0OnForr C fg = true) := by
  have hn1 : 1 ≤ n := by omega
  have heps_pos : 0 < rtEps n := rtEps_pos hn1
  by_contra hno
  push Not at hno
  -- `hno` says: `C` accepts every promise-YES instance and rejects every promise-NO instance.
  -- (1) Reverse Markov on `forrPMF n`: `𝔼_{forrPMF}[C] ≥ ε / 8`.
  have hpt_yes : ∀ fg : ForrCoord n → Bool,
      forrelationSlice n fg ≤ rtEps n / 8 + boolToReal (evalAC0OnForr C fg) := by
    intro fg
    by_cases hΦ : rtEps n / 8 ≤ forrelationSlice n fg
    · have hC : evalAC0OnForr C fg = true := by
        cases hcv : evalAC0OnForr C fg
        · exact absurd hcv ((hno fg).1 hΦ)
        · rfl
      rw [hC]; unfold boolToReal; simp only [↓reduceIte]
      have hle1 := (abs_le.mp (abs_forrelationSlice_le_one n fg)).2
      linarith
    · have hnn : 0 ≤ boolToReal (evalAC0OnForr C fg) := by
        cases evalAC0OnForr C fg <;> norm_num [boolToReal]
      linarith
  have hforr_ge :
      rtEps n / 8 ≤ ∑ fg : ForrCoord n → Bool, forrPMF n fg * boolToReal (evalAC0OnForr C fg) := by
    have h1 : ∑ fg : ForrCoord n → Bool, forrPMF n fg * forrelationSlice n fg ≤
        ∑ fg : ForrCoord n → Bool,
          forrPMF n fg * (rtEps n / 8 + boolToReal (evalAC0OnForr C fg)) :=
      Finset.sum_le_sum fun fg _ => mul_le_mul_of_nonneg_left (hpt_yes fg) (forrPMF_nonneg hn1 fg)
    have h2 : ∑ fg : ForrCoord n → Bool,
          forrPMF n fg * (rtEps n / 8 + boolToReal (evalAC0OnForr C fg)) =
        rtEps n / 8 + ∑ fg : ForrCoord n → Bool, forrPMF n fg * boolToReal (evalAC0OnForr C fg) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, forrPMF_sum_eq_one, one_mul]
    linarith [forrPMF_expect_forrelation_ge hn]
  -- (2) Chebyshev on uniform `U`: `𝔼_U[C] ≤ 256 / (2^n * ε²)`.
  have hpt_no : ∀ fg : ForrCoord n → Bool,
      boolToReal (evalAC0OnForr C fg) ≤ (16 / rtEps n) ^ 2 * forrelationSlice n fg ^ 2 := by
    intro fg
    by_cases hΦ : |forrelationSlice n fg| ≤ rtEps n / 16
    · have hC : evalAC0OnForr C fg = false := by
        cases hcv : evalAC0OnForr C fg
        · rfl
        · exact absurd hcv ((hno fg).2 hΦ)
      rw [hC]; unfold boolToReal; simp only [Bool.false_eq_true, ↓reduceIte]; positivity
    · push Not at hΦ
      have hle1 : boolToReal (evalAC0OnForr C fg) ≤ 1 := by
        cases evalAC0OnForr C fg <;> norm_num [boolToReal]
      have hgt1 : 1 ≤ (16 / rtEps n) * |forrelationSlice n fg| := by
        have hmul : rtEps n / 16 * (16 / rtEps n) = 1 := by field_simp [heps_pos.ne']
        have hpos : 0 ≤ 16 / rtEps n := by positivity
        nlinarith
      have hsq : 1 ≤ ((16 / rtEps n) * |forrelationSlice n fg|) ^ 2 := by nlinarith
      rw [mul_pow, sq_abs] at hsq
      linarith
  have hunif_le :
      uniformExpect (fun fg : ForrCoord n → Bool => boolToReal (evalAC0OnForr C fg)) ≤
        256 / ((2 ^ n : ℝ) * rtEps n ^ 2) := by
    calc
      uniformExpect (fun fg : ForrCoord n → Bool => boolToReal (evalAC0OnForr C fg))
          ≤ uniformExpect (fun fg : ForrCoord n → Bool =>
              (16 / rtEps n) ^ 2 * forrelationSlice n fg ^ 2) := uniformExpect_mono hpt_no
      _ = (16 / rtEps n) ^ 2 * uniformExpect (fun fg => forrelationSlice n fg ^ 2) :=
            uniformExpect_mul_const _ _
      _ = (16 / rtEps n) ^ 2 * (2 ^ n : ℝ)⁻¹ := by rw [uniform_expect_forrelation_sq]
      _ = 256 / ((2 ^ n : ℝ) * rtEps n ^ 2) := by
            have hN0 : (2 ^ n : ℝ) ≠ 0 := by positivity
            field_simp [hN0, heps_pos.ne']; ring
  -- (3) Contradiction with `raztal_ac0_fooling_forrelation`.
  have hfool := (abs_le.mp (raztal_ac0_fooling_forrelation hn C hd hw hS hm)).2
  linarith

/-- Gate kind for a general layered unbounded fan-in `AC⁰` DAG circuit. -/
inductive AC0DAGGate (m : Nat) : Type
  | dt (t : DecisionTree m) : AC0DAGGate m
  | or (inputs : List Nat) : AC0DAGGate m
  | and (inputs : List Nat) : AC0DAGGate m

/-- General unbounded fan-in `AC⁰` DAG circuit over `m` inputs (topologically ordered gate list). -/
structure AC0DAG (m : Nat) : Type where
  -- Topologically ordered list of gates (each gate `g` at index `i` reads only indices `< i`).
  gates : List (AC0DAGGate m)
  -- Output gate index.
  output : Nat

/-- Unroll gate `idx` of an `AC0DAG m` up to depth budget `d` into an `AC0Formula m`. -/
def AC0DAG.unroll {m : Nat} (G : AC0DAG m) : Nat → Nat → AC0Formula m
  | 0, idx =>
      match G.gates[idx]? with
      | some (.dt t) => .dt t
      | _ => .dt (.leaf false)
  | d + 1, idx =>
      match G.gates[idx]? with
      | some (.dt t) => .dt t
      | some (.or ins) => .or (ins.map (G.unroll d))
      | some (.and ins) => .and (ins.map (G.unroll d))
      | none => .dt (.leaf false)

/-- Depth of `AC0DAG.unroll G d idx` is at most `d`. -/
theorem AC0DAG.depth_unroll_le {m : Nat} (G : AC0DAG m) :
    ∀ (d idx : Nat), (G.unroll d idx).depth ≤ d
  | 0, idx => by
      simp only [AC0DAG.unroll]; cases G.gates[idx]? with
      | none => simp
      | some g => cases g <;> simp
  | d + 1, idx => by
      simp only [AC0DAG.unroll]; cases G.gates[idx]? with
      | none => simp
      | some g =>
          cases g with
          | dt _ => simp
          | or ins =>
              simp only [AC0Formula.depth, List.map_map]
              have hle : (ins.map (AC0Formula.depth ∘ G.unroll d)).foldr max 0 ≤ d := by
                apply foldr_max_le; intro a ha
                obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
                exact depth_unroll_le G d i
              omega
          | and ins =>
              simp only [AC0Formula.depth, List.map_map]
              have hle : (ins.map (AC0Formula.depth ∘ G.unroll d)).foldr max 0 ≤ d := by
                apply foldr_max_le; intro a ha
                obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
                exact depth_unroll_le G d i
              omega

/-- Gate count of `AC0DAG.unroll G d idx` is at most `(F + 1) ^ d` whenever every gate has
fan-in at most `F`. -/
theorem AC0DAG.gateCount_unroll_le {m : Nat} (G : AC0DAG m) (F : Nat)
    (hfan : ∀ g ∈ G.gates, match g with
      | .dt _ => True
      | .or ins => ins.length ≤ F
      | .and ins => ins.length ≤ F) :
    ∀ (d idx : Nat), (G.unroll d idx).gateCount ≤ (F + 1) ^ d
  | 0, idx => by
      simp only [AC0DAG.unroll]; cases G.gates[idx]? with
      | none => simp
      | some g => cases g <;> simp
  | d + 1, idx => by
      simp only [AC0DAG.unroll]
      cases hg : G.gates[idx]? with
      | none => simp
      | some g =>
          have hmem : g ∈ G.gates := List.mem_of_getElem? hg
          have hfg := hfan g hmem
          cases g with
          | dt _ => simp
          | or ins =>
              simp only [AC0Formula.gateCount, List.map_map]
              have hsum : (ins.map (AC0Formula.gateCount ∘ G.unroll d)).sum ≤
                  ins.length * (F + 1) ^ d := by
                have h1 := list_sum_le_sum (xs := ins)
                  (f := AC0Formula.gateCount ∘ G.unroll d) (g := fun _ => (F + 1) ^ d)
                  (fun i _ => gateCount_unroll_le G F hfan d i)
                simpa [List.sum_replicate] using h1
              have hle : 1 + ins.length * (F + 1) ^ d ≤ (F + 1) ^ (d + 1) := by
                rw [pow_succ']
                have hpos : 1 ≤ (F + 1) ^ d := Nat.one_le_pow d (F + 1) (by omega)
                have hmul : ins.length * (F + 1) ^ d ≤ F * (F + 1) ^ d :=
                  Nat.mul_le_mul_right _ hfg
                have : (F + 1) * (F + 1) ^ d = F * (F + 1) ^ d + (F + 1) ^ d := by ring
                omega
              omega
          | and ins =>
              simp only [AC0Formula.gateCount, List.map_map]
              have hsum : (ins.map (AC0Formula.gateCount ∘ G.unroll d)).sum ≤
                  ins.length * (F + 1) ^ d := by
                have h1 := list_sum_le_sum (xs := ins)
                  (f := AC0Formula.gateCount ∘ G.unroll d) (g := fun _ => (F + 1) ^ d)
                  (fun i _ => gateCount_unroll_le G F hfan d i)
                simpa [List.sum_replicate] using h1
              have hle : 1 + ins.length * (F + 1) ^ d ≤ (F + 1) ^ (d + 1) := by
                rw [pow_succ']
                have hpos : 1 ≤ (F + 1) ^ d := Nat.one_le_pow d (F + 1) (by omega)
                have hmul : ins.length * (F + 1) ^ d ≤ F * (F + 1) ^ d :=
                  Nat.mul_le_mul_right _ hfg
                have : (F + 1) * (F + 1) ^ d = F * (F + 1) ^ d + (F + 1) ^ d := by ring
                omega
              omega

end PNP.RazTalAC0FourierTailCore

