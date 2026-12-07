/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExpanderSoSLowerBounds
import PNP.ResXorLinearAlgebraCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random CSP `SoS` Degree Tradeoffs (`KMOW '17`), `t`-Wise Independence Complexity `t^*(P)`, & `𝔽₂` Separation

This module formalizes the `t`-wise independence complexity `t^*(P)` of Boolean `k`-ary predicates
`P ⊆ {0, 1}^k` (equivalently `{±1}^k`), the Kothari–Mori–O'Donnell–Witmer (`STOC '17`)
Sum-of-Squares (`SoS`) degree-vs-density tradeoff, the matching spectral and subexponential
refutation frontiers of Allen–O'Donnell–Witmer (`FOCS '15`), Raghavendra–Rao–Schramm (`STOC '17`),
and Guruswami–Kothari–Manohar (`SIAM J. Comput. '24`), and two mandatory soundness guardrails:

1. **`t`-Wise Independence Complexity `t^*(P)` & Boolean Fourier Inversion:**
   - Defines Boolean predicates `BoolPred k`, probability distributions `ProbDist k`, Fourier
     characters `chiS S x = ∏_{i ∈ S} (-1)^{x_i}`, `t`-wise independence `IsTWiseIndep t μ`,
     predicate support `SupportsTWiseIndep P t`, and the exact complexity parameter `HasTStar P t`.
   - Proves Fourier character orthogonality (`chiS_orthog`), exact Boolean Fourier inversion
     (`fourier_inversion_probDist`), uniqueness of `k`-wise independence (`kWiseIndep_eq_uniform`),
     and exact `t^*(P)` characterizations:
     - `parityPred_hasTStar`: `t^*(k-XOR) = k - 1` for all `k ≥ 2` (in particular, `t^*(3-XOR) = 2`
       and `t^*(4-XOR) = 3`);
     - `orPred3_hasTStar_two`: `t^*(3-SAT) = 2`;
     - `twoXorPred_hasTStar_one`: **`t^*(2-XOR) = 1`** (the mandatory `t^* = 1` boundary case).

2. **Mandatory `t^*(P) ≥ 2` Guard & Degree-`2` `SoS` Refutation of `2-XOR` (`t^* = 1`):**
   - Defines `kmowSoSDegreeBound n Δ t (ht : 2 ≤ t) c := c * n / (Δ^{2/(t - 1)} * log Δ)` with
     an explicit type-level proof requirement `2 ≤ t`.
   - Proves `kmow_exponent_denom_zero_at_one`: at `t^* = 1`, the exponent denominator `t^* - 1`
     vanishes (`(1 : ℝ) - 1 = 0`), illustrating why `t^*(P) ≥ 2` is mathematically mandatory.
   - Proves `twoXor_triangle_degree2_sos_refutation`: an exact degree-`2` Sum-of-Squares algebraic
     refutation over `ℝ` of the frustrated `3`-variable `2-XOR` triangle (`x₀ x₁ = 1`,
     `x₁ x₂ = 1`, `x₂ x₀ = -1` on `{±1}³`), confirming that `t^* = 1` predicates do not exhibit
     high-degree `SoS` lower bounds.

3. **`KMOW '17` Degree-vs-Density Tradeoff & `AOW '15` / `RRS '17` / `GKM '24` Refutation Frontier:**
   - Proves monotonicity in `t` (`kmowSoSDegreeBound_mono_t`) and antitonicity in clause density
     `Δ = m / n` (`kmowSoSDegreeBound_anti_delta`).
   - Proves exact threshold cancellation at the spectral refutation threshold
     `Δ = n^{(t^* - 1)/2}` (`kmow_spectral_threshold_exact`, matching `AOW '15` and `RRS '17`) and
     exact subexponential interpolation at `Δ = n^{((t^* - 1)/2)(1 - δ)}` yielding degree
     `Θ(n^δ / log Δ)` (`kmow_rrs_gkm_subexp_interpolation`, matching `RRS '17` and smoothed
     refutation in `GKM '24`).

4. **Mandatory `𝔽₂` Linear-Predicate Separation (`SoS` Lower Bounds ≠ `P ≠ NP`):**
   - Wraps `PNP.ResXorLinearAlgebraCore.rrefBuild` and `rrefSolve` into a verified deterministic
     `𝔽₂` Gaussian-elimination solver `f2LinearSolve` (`f2LinearSolve_spec`).
   - Proves `f2_linear_csp_sos_vs_rref_separation`: even though `3-XOR` satisfies `t^* = 2 ≥ 2`
     and `PNP.ExpanderSoSLowerBounds.expander_sos_exp_monomial_size_lb` forces `Ω(n)` `SoS` degree
     and `2^{Ω(n)}` `SoS` size on unsatisfiable `𝔽₂` linear systems, Gaussian elimination solves
     every finite `𝔽₂` linear system in polynomial time (`O(m n²)`). Thus `SoS` degree and size
     lower bounds are proof-system / SDP-relaxation lower bounds and do **not** imply `P ≠ NP` or
     transfer to `Res(⊕)` / Extended Frege.

5. **Kernel `decide` Witnesses:**
   - Verifies exact integer-scaled Fourier moments for `2-XOR` (`t^* = 1`), `3-XOR` (`t^* = 2`),
     `3-SAT` (`t^* = 2`), and `4-XOR` (`t^* = 3`), together with executable `f2LinearSolve`
     witnesses on both unsatisfiable and satisfiable `3-XOR` systems.

## Peer-Reviewed References

- Pravesh K. Kothari, Ryuhei Mori, Ryan O'Donnell, and David Witmer (2017), *Sum of squares
  lower bounds for refuting any CSP*, *STOC* 2017, 132–145 (`doi:10.1145/3055399.3055485`).
- Sarah R. Allen, Ryan O'Donnell, and David Witmer (2015), *How to Refute a Random CSP*,
  *FOCS* 2015, 689–708 (`doi:10.1109/FOCS.2015.48`).
- Prasad Raghavendra, Satish Rao, and Tselil Schramm (2017), *Strongly refuting random CSPs
  below the spectral threshold*, *STOC* 2017, 121–131 (`doi:10.1145/3055399.3055417`).
- Venkatesan Guruswami, Pravesh K. Kothari, and Peter Manohar (2024), *Algorithms and
  Certificates for Boolean CSP Refutation: Smoothed Is No Harder than Random*, *SIAM Journal on
  Computing* 53(4):971–1014 (`doi:10.1137/22M1537771`).
-/

set_option autoImplicit false

namespace PNP.KMOW17RandomCSPSoSDegreeCore

open Finset
open PNP.ResXorLinearAlgebraCore
open PNP.ExpanderSoSLowerBounds
open PNP.ExtendedFregeTFNPWitnessing (f2MatVec)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.SumOfSquaresCoreAndDuality (SoSProof)

/-! ## Section 1: Boolean Predicates, Fourier Characters, & `t`-Wise Independence `t^*(P)` -/

/-- A `k`-ary Boolean predicate `P : {0, 1}^k → Bool`. -/
abbrev BoolPred (k : Nat) := (Fin k → Bool) → Bool

/-- Sign encoding `(-1)^b` of a Boolean bit in `ℝ`. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- Boolean Fourier character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}` on `{0, 1}^k`. -/
def chiS {k : Nat} (S : Finset (Fin k)) (x : Fin k → Bool) : ℝ :=
  ∏ i ∈ S, bitSign (x i)

/-- A probability distribution on `{0, 1}^k`. -/
structure ProbDist (k : Nat) where
  -- Probability mass function `μ(x)`.
  prob : (Fin k → Bool) → ℝ
  -- Nonnegativity of all probabilities.
  nonneg : ∀ x : Fin k → Bool, 0 ≤ prob x
  -- Total mass equals `1`.
  sum_eq_one : (∑ x : Fin k → Bool, prob x) = 1

/-- `SupportedOn μ P` asserts that every assignment with strictly positive probability satisfies
the predicate `P`. -/
def SupportedOn {k : Nat} (μ : ProbDist k) (P : BoolPred k) : Prop :=
  ∀ x : Fin k → Bool, 0 < μ.prob x → P x = true

/-- `IsTWiseIndep t μ` asserts that every nonempty subset `S` of size at most `t` has vanishing
Fourier moment `𝔼_{x ~ μ}[χ_S(x)] = 0`. -/
def IsTWiseIndep {k : Nat} (t : Nat) (μ : ProbDist k) : Prop :=
  ∀ S : Finset (Fin k), 1 ≤ S.card → S.card ≤ t →
    (∑ x : Fin k → Bool, μ.prob x * chiS S x) = 0

/-- `SupportsTWiseIndep P t` asserts that `P` supports a `t`-wise independent distribution. -/
def SupportsTWiseIndep {k : Nat} (P : BoolPred k) (t : Nat) : Prop :=
  ∃ μ : ProbDist k, SupportedOn μ P ∧ IsTWiseIndep t μ

/-- Exact `t`-wise independence complexity `t^*(P) = t`: `P` supports a `t`-wise independent
distribution, and supports no `(t + 1)`-wise independent distribution. -/
def HasTStar {k : Nat} (P : BoolPred k) (t : Nat) : Prop :=
  SupportsTWiseIndep P t ∧ ¬ SupportsTWiseIndep P (t + 1)

/-- `IsTWiseIndep` is downward closed in `t`. -/
theorem isTWiseIndep_mono {k t₁ t₂ : Nat} {μ : ProbDist k}
    (ht : t₁ ≤ t₂) (h : IsTWiseIndep t₂ μ) : IsTWiseIndep t₁ μ :=
  fun S h1 h2 => h S h1 (le_trans h2 ht)

/-- `SupportsTWiseIndep` is downward closed in `t`. -/
theorem supportsTWiseIndep_mono {k t₁ t₂ : Nat} {P : BoolPred k}
    (ht : t₁ ≤ t₂) (h : SupportsTWiseIndep P t₂) : SupportsTWiseIndep P t₁ := by
  rcases h with ⟨μ, hsupp, hind⟩
  exact ⟨μ, hsupp, isTWiseIndep_mono ht hind⟩

/-- `HasTStar P t` determines `t^*(P)` uniquely. -/
theorem hasTStar_unique {k t₁ t₂ : Nat} {P : BoolPred k}
    (h1 : HasTStar P t₁) (h2 : HasTStar P t₂) : t₁ = t₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h1.2 (supportsTWiseIndep_mono (Nat.succ_le_of_lt hlt) h2.1)
  · exact h2.2 (supportsTWiseIndep_mono (Nat.succ_le_of_lt hgt) h1.1)

/-- Sign of a negated bit is the negation of its sign. -/
theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> simp [bitSign]

/-- Square of `bitSign b` is `1`. -/
theorem bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> simp [bitSign]

/-- `chiS ∅ x = 1`. -/
theorem chiS_empty {k : Nat} (x : Fin k → Bool) : chiS (∅ : Finset (Fin k)) x = 1 := by
  simp [chiS]

/-- Product of two Fourier characters equals the character of their symmetric difference. -/
theorem chiS_mul {k : Nat} (S T : Finset (Fin k)) (x : Fin k → Bool) :
    chiS S x * chiS T x = chiS (symmDiff S T) x := by
  have h1 : ∀ U : Finset (Fin k),
      chiS U x = ∏ i : Fin k, if i ∈ U then bitSign (x i) else 1 := by
    intro U
    unfold chiS
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1
    ext i
    simp
  rw [h1 S, h1 T, h1 (symmDiff S T), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [Finset.mem_symmDiff, hS, hT, bitSign_mul_self]

/-- Single-coordinate bit-flip involution on `{0, 1}^k`. -/
def flipBit {k : Nat} (i₀ : Fin k) (x : Fin k → Bool) : Fin k → Bool :=
  fun i => if i = i₀ then !x i else x i

/-- `flipBit i₀` is an involution. -/
theorem flipBit_involutive {k : Nat} (i₀ : Fin k) :
    Function.Involutive (flipBit i₀) := by
  intro x
  funext i
  unfold flipBit
  split_ifs <;> simp

/-- Flipping coordinate `i₀ ∈ S` negates `chiS S x`. -/
theorem chiS_flipBit_mem {k : Nat} {S : Finset (Fin k)} {i₀ : Fin k}
    (hi₀ : i₀ ∈ S) (x : Fin k → Bool) :
    chiS S (flipBit i₀ x) = -chiS S x := by
  unfold chiS
  rw [← Finset.mul_prod_erase S _ hi₀, ← Finset.mul_prod_erase S _ hi₀]
  have hhead : bitSign (flipBit i₀ x i₀) = -bitSign (x i₀) := by
    simp [flipBit, bitSign_not]
  have htail : ∏ i ∈ S.erase i₀, bitSign (flipBit i₀ x i) =
      ∏ i ∈ S.erase i₀, bitSign (x i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    simp [flipBit, hne]
  rw [hhead, htail]
  ring

/-- Every nonempty character sums to `0` over `{0, 1}^k`. -/
theorem sum_chiS_eq_zero {k : Nat} {S : Finset (Fin k)} (hS : S.Nonempty) :
    (∑ x : Fin k → Bool, chiS S x) = 0 := by
  rcases hS with ⟨i₀, hi₀⟩
  let e : (Fin k → Bool) ≃ (Fin k → Bool) := (flipBit_involutive i₀).toPerm
  have hreidx : (∑ x : Fin k → Bool, chiS S x) = ∑ x : Fin k → Bool, chiS S (flipBit i₀ x) := by
    symm
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hneg : (∑ x : Fin k → Bool, chiS S (flipBit i₀ x)) = -∑ x : Fin k → Bool, chiS S x := by
    simp_rw [chiS_flipBit_mem hi₀, Finset.sum_neg_distrib]
  linarith

/-- Orthogonality of Boolean Fourier characters:
`∑_x χ_S(x) χ_T(x) = 2^k` if `S = T` and `0` otherwise. -/
theorem chiS_orthog {k : Nat} (S T : Finset (Fin k)) :
    (∑ x : Fin k → Bool, chiS S x * chiS T x) = if S = T then (2 : ℝ) ^ k else 0 := by
  simp_rw [chiS_mul]
  by_cases hST : S = T
  · subst hST
    simp only [symmDiff_self, Finset.bot_eq_empty, ↓reduceIte, chiS_empty, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hST, ↓reduceIte]
    have hne : (symmDiff S T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hST (symmDiff_eq_bot.mp hemp)
    exact sum_chiS_eq_zero hne

/-- **Boolean Fourier Inversion for Probability Distributions:**
`(2 : ℝ)^k * μ(y) = ∑_S (∑_x μ(x) χ_S(x)) χ_S(y)`. -/
theorem fourier_inversion_probDist {k : Nat} (μ : ProbDist k) (y : Fin k → Bool) :
    (2 : ℝ) ^ k * μ.prob y =
      ∑ S : Finset (Fin k), (∑ x : Fin k → Bool, μ.prob x * chiS S x) * chiS S y := by
  have hswap :
      (∑ S : Finset (Fin k), (∑ x : Fin k → Bool, μ.prob x * chiS S x) * chiS S y) =
      ∑ x : Fin k → Bool, μ.prob x * ∑ S : Finset (Fin k), chiS S x * chiS S y := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hswap]
  have hinner : ∀ x : Fin k → Bool,
      (∑ S : Finset (Fin k), chiS S x * chiS S y) = if x = y then (2 : ℝ) ^ k else 0 := by
    intro x
    have hchar : ∀ S : Finset (Fin k),
        chiS S x * chiS S y = ∏ i ∈ S, bitSign (xor (x i) (y i)) := by
      intro S
      unfold chiS
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases x i <;> cases y i <;> simp [bitSign]
    simp_rw [hchar]
    have hprod : (∑ S : Finset (Fin k), ∏ i ∈ S, bitSign (xor (x i) (y i))) =
        ∏ i : Fin k, (1 + bitSign (xor (x i) (y i))) := by
      rw [Finset.prod_one_add, Finset.powerset_univ]
    rw [hprod]
    by_cases hxy : x = y
    · subst hxy
      norm_num [bitSign]
    · simp only [hxy, ↓reduceIte]
      have hdiff : ∃ i : Fin k, x i ≠ y i := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      rcases hdiff with ⟨i₀, hi₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      cases hx : x i₀ <;> cases hy : y i₀
      · exact absurd (hx.trans hy.symm) hi₀
      · simp [bitSign]
      · simp [bitSign]
      · exact absurd (hx.trans hy.symm) hi₀
  simp_rw [hinner]
  rw [Finset.sum_eq_single y]
  · simp [mul_comm]
  · intro x _ hxy; simp [hxy]
  · intro h; exact absurd (Finset.mem_univ y) h

/-- **Uniqueness of `k`-Wise Independence:**
The uniform distribution `2⁻ᵏ` is the **only** `k`-wise independent distribution on `{0, 1}^k`. -/
theorem kWiseIndep_eq_uniform {k : Nat} {μ : ProbDist k} (h : IsTWiseIndep k μ)
    (y : Fin k → Bool) : μ.prob y = 1 / (2 : ℝ) ^ k := by
  have hinv := fourier_inversion_probDist μ y
  have hsum : (∑ S : Finset (Fin k), (∑ x : Fin k → Bool, μ.prob x * chiS S x) * chiS S y) = 1 := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin k))]
    · simp [chiS_empty, μ.sum_eq_one]
    · intro S _ hSne
      have hcard1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      have hcardk : S.card ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      rw [h S hcard1 hcardk, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum] at hinv
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [eq_div_iff h2pos.ne']
  linarith

/-- A predicate `P` supports a `k`-wise independent distribution if and only if `P` accepts
every assignment in `{0, 1}^k`. -/
theorem supportsTWiseIndep_full_iff_all_true {k : Nat} (P : BoolPred k) :
    SupportsTWiseIndep P k ↔ ∀ x : Fin k → Bool, P x = true := by
  constructor
  · intro h x
    rcases h with ⟨μ, hsupp, hind⟩
    have hpos : 0 < μ.prob x := by
      rw [kWiseIndep_eq_uniform hind x]
      positivity
    exact hsupp x hpos
  · intro hall
    let μ : ProbDist k :=
      { prob := fun _ => 1 / (2 : ℝ) ^ k
        nonneg := fun _ => by positivity
        sum_eq_one := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          field_simp [h2pos.ne'] }
    refine ⟨μ, fun x _ => hall x, fun S h1 _ => ?_⟩
    have hne : S.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
    simp only [μ, ← Finset.mul_sum, sum_chiS_eq_zero hne, mul_zero]

/-! ## Section 2: Exact `t^*(P)` for `k`-XOR, `3-SAT`, & the Mandatory `t^* = 1` Counterexample -/

/-- Even-parity `k`-XOR predicate (`P(x) = true` iff an even number of coordinates equal `true`). -/
def parityPred (k : Nat) : BoolPred k :=
  fun x => decide ((Finset.univ.filter fun i : Fin k => x i = true).card % 2 = 0)

/-- Full character `χ_{univ}(x)` equals `+1` on even-parity inputs and `-1` on odd-parity inputs. -/
theorem chiS_univ_eq_parity {k : Nat} (x : Fin k → Bool) :
    chiS (Finset.univ : Finset (Fin k)) x = if parityPred k x = true then 1 else -1 := by
  unfold chiS parityPred
  have hprod : (∏ i : Fin k, bitSign (x i)) =
      (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin k => x i = true).card := by
    have hterm : ∀ i : Fin k, bitSign (x i) = if x i = true then (-1 : ℝ) else 1 := by
      intro i; cases x i <;> simp [bitSign]
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [hprod]
  by_cases heven : (Finset.univ.filter fun i : Fin k => x i = true).card % 2 = 0
  · simp only [heven, decide_true, ↓reduceIte]
    exact Even.neg_one_pow (Nat.even_iff.mpr heven)
  · simp only [heven, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hodd : (Finset.univ.filter fun i : Fin k => x i = true).card % 2 = 1 := by omega
    exact Odd.neg_one_pow (Nat.odd_iff.mpr hodd)

/-- Two-coordinate bit-flip involution preserving parity. -/
def flipTwo {k : Nat} (i₀ j₀ : Fin k) (x : Fin k → Bool) : Fin k → Bool :=
  flipBit j₀ (flipBit i₀ x)

/-- Flipping a single coordinate flips `parityPred k`. -/
theorem parityPred_flipBit {k : Nat} (i₀ : Fin k) (x : Fin k → Bool) :
    parityPred k (flipBit i₀ x) = !parityPred k x := by
  have hchi := chiS_flipBit_mem (Finset.mem_univ i₀) x
  rw [chiS_univ_eq_parity, chiS_univ_eq_parity] at hchi
  cases h1 : parityPred k (flipBit i₀ x) <;> cases h2 : parityPred k x <;>
    simp [h1, h2] at hchi ⊢ <;> norm_num at hchi

/-- Flipping two distinct coordinates preserves `parityPred k`. -/
theorem parityPred_flipTwo {k : Nat} (i₀ j₀ : Fin k) (x : Fin k → Bool) :
    parityPred k (flipTwo i₀ j₀ x) = parityPred k x := by
  unfold flipTwo
  rw [parityPred_flipBit, parityPred_flipBit, Bool.not_not]

/-- `flipTwo i₀ j₀` is an involution whenever `i₀ ≠ j₀`. -/
theorem flipTwo_involutive {k : Nat} {i₀ j₀ : Fin k} (hne : i₀ ≠ j₀) :
    Function.Involutive (flipTwo i₀ j₀) := by
  intro x
  funext i
  unfold flipTwo flipBit
  by_cases hi : i = i₀ <;> by_cases hj : i = j₀
  · exact absurd (hi.symm.trans hj) hne
  · simp [hi, hne]
  · simp [hj, hne.symm]
  · simp [hi, hj]

/-- Flipping `i₀ ∈ S` and `j₀ ∉ S` negates `chiS S x`. -/
theorem chiS_flipTwo {k : Nat} {S : Finset (Fin k)} {i₀ j₀ : Fin k}
    (hi₀ : i₀ ∈ S) (hj₀ : j₀ ∉ S) (x : Fin k → Bool) :
    chiS S (flipTwo i₀ j₀ x) = -chiS S x := by
  have hkeep : ∀ y : Fin k → Bool, chiS S (flipBit j₀ y) = chiS S y := by
    intro y
    unfold chiS
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j₀ := fun heq => hj₀ (heq ▸ hi)
    simp [flipBit, hij]
  unfold flipTwo
  rw [hkeep, chiS_flipBit_mem hi₀]

/-- For `k ≥ 1`, exactly half (`2^(k-1)`) of `{0, 1}^k` have even parity. -/
theorem card_parityPred_eq {k : Nat} (hk : 1 ≤ k) :
    (Finset.univ.filter fun x : Fin k → Bool => parityPred k x = true).card = 2 ^ (k - 1) := by
  let i₀ : Fin k := ⟨0, hk⟩
  let A := Finset.univ.filter fun x : Fin k → Bool => parityPred k x = true
  let B := Finset.univ.filter fun x : Fin k → Bool => parityPred k x = false
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hA hB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    rw [hA] at hB
    exact Bool.noConfusion hB
  have hunion : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases parityPred k x <;> simp
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun x _ => flipBit i₀ x) ?_ ?_ ?_
    · intro x hx
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [parityPred_flipBit, hx]; rfl
    · intro x₁ _ x₂ _ heq
      have := congrArg (flipBit i₀) heq
      rwa [flipBit_involutive i₀, flipBit_involutive i₀] at this
    · intro y hy
      refine ⟨flipBit i₀ y, ?_, flipBit_involutive i₀ y⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [parityPred_flipBit, hy]; rfl
  have htot : A.card + B.card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  change A.card = 2 ^ (k - 1)
  omega

/-- Uniform distribution on even-parity (or odd-parity when `wantEven = false`) vectors in
`{0, 1}^k` for `k ≥ 1`. -/
noncomputable def parityDist (k : Nat) (hk : 1 ≤ k) (wantEven : Bool) : ProbDist k where
  prob := fun x => if parityPred k x = wantEven then 1 / (2 : ℝ) ^ (k - 1) else 0
  nonneg := fun x => by split_ifs <;> positivity
  sum_eq_one := by
    have hcard : (Finset.univ.filter fun x : Fin k → Bool => parityPred k x = wantEven).card =
        2 ^ (k - 1) := by
      cases wantEven
      · let i₀ : Fin k := ⟨0, hk⟩
        have h1 := card_parityPred_eq hk
        have hbij : (Finset.univ.filter fun x : Fin k → Bool => parityPred k x = false).card =
            (Finset.univ.filter fun x : Fin k → Bool => parityPred k x = true).card := by
          refine Finset.card_bij (fun x _ => flipBit i₀ x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [parityPred_flipBit, hx]; rfl
          · intro x₁ _ x₂ _ heq
            have := congrArg (flipBit i₀) heq
            rwa [flipBit_involutive i₀, flipBit_involutive i₀] at this
          · intro y hy
            refine ⟨flipBit i₀ y, ?_, flipBit_involutive i₀ y⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            rw [parityPred_flipBit, hy]; rfl
        rw [hbij, h1]
      · exact card_parityPred_eq hk
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    push_cast
    field_simp [h2pos.ne']

/-- For every `k ≥ 2`, `parityDist k hk wantEven` is `(k - 1)`-wise independent. -/
theorem parityDist_isTWiseIndep {k : Nat} (hk : 2 ≤ k) (wantEven : Bool) :
    IsTWiseIndep (k - 1) (parityDist k (by omega) wantEven) := by
  intro S h1 hle
  have hi_ex : S.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
  have hj_ex : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hfull : S = Finset.univ := by
      ext i
      have : i ∉ Sᶜ := by simp [hemp]
      simpa using this
    rw [hfull, Finset.card_univ, Fintype.card_fin] at hle
    omega
  rcases hi_ex with ⟨i₀, hi₀⟩
  rcases hj_ex with ⟨j₀, hj₀⟩
  have hj₀_not : j₀ ∉ S := Finset.mem_compl.mp hj₀
  have hne : i₀ ≠ j₀ := fun heq => hj₀_not (heq ▸ hi₀)
  let e : (Fin k → Bool) ≃ (Fin k → Bool) := (flipTwo_involutive hne).toPerm
  have hreidx :
      (∑ x : Fin k → Bool, (parityDist k (by omega) wantEven).prob x * chiS S x) =
      ∑ x : Fin k → Bool, (parityDist k (by omega) wantEven).prob (flipTwo i₀ j₀ x) *
        chiS S (flipTwo i₀ j₀ x) := by
    symm
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hneg :
      (∑ x : Fin k → Bool, (parityDist k (by omega) wantEven).prob (flipTwo i₀ j₀ x) *
        chiS S (flipTwo i₀ j₀ x)) =
      -∑ x : Fin k → Bool, (parityDist k (by omega) wantEven).prob x * chiS S x := by
    have hterm : ∀ x : Fin k → Bool,
        (parityDist k (by omega) wantEven).prob (flipTwo i₀ j₀ x) * chiS S (flipTwo i₀ j₀ x) =
        -((parityDist k (by omega) wantEven).prob x * chiS S x) := by
      intro x
      simp only [parityDist, parityPred_flipTwo, chiS_flipTwo hi₀ hj₀_not]
      ring
    simp_rw [hterm, Finset.sum_neg_distrib]
  linarith

/-- **Exact `t^*(k-XOR) = k - 1` Characterization:**
For every `k ≥ 2`, the `k`-XOR predicate `parityPred k` has exact `t`-wise independence
complexity `t^*(parityPred k) = k - 1`. -/
theorem parityPred_hasTStar {k : Nat} (hk : 2 ≤ k) :
    HasTStar (parityPred k) (k - 1) := by
  refine ⟨?_, ?_⟩
  · refine ⟨parityDist k (by omega) true, ?_, parityDist_isTWiseIndep hk true⟩
    intro x hx
    simp only [parityDist] at hx
    split_ifs at hx with h
    · exact h
    · linarith
  · intro hfull
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq] at hfull
    have hall := (supportsTWiseIndep_full_iff_all_true (parityPred k)).mp hfull
    let x1 : Fin k → Bool := fun i => decide (i.val = 0)
    have hcard1 : (Finset.univ.filter fun i : Fin k => x1 i = true).card = 1 := by
      have hset : (Finset.univ.filter fun i : Fin k => x1 i = true) = {⟨0, by omega⟩} := by
        ext i
        simp only [x1, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_singleton, Fin.ext_iff]
      rw [hset, Finset.card_singleton]
    have hfalse : parityPred k x1 = false := by
      simp [parityPred, hcard1]
    have htrue := hall x1
    rw [hfalse] at htrue
    exact Bool.noConfusion htrue

/-- **Mandatory `t^* = 1` Counterexample Predicate (`2-XOR`):**
The `2`-XOR predicate `parityPred 2` satisfies `t^*(2-XOR) = 1`. -/
theorem twoXorPred_hasTStar_one : HasTStar (parityPred 2) 1 :=
  parityPred_hasTStar (k := 2) (by decide)

/-- `3-XOR` satisfies `t^*(3-XOR) = 2 ≥ 2`. -/
theorem threeXorPred_hasTStar_two : HasTStar (parityPred 3) 2 :=
  parityPred_hasTStar (k := 3) (by decide)

/-- The `3-SAT` clause predicate `x₀ ∨ x₁ ∨ x₂`. -/
def orPred3 : BoolPred 3 := fun x => x 0 || x 1 || x 2

/-- **`3-SAT` Satisfies `t^*(3-SAT) = 2 ≥ 2`:**
The uniform distribution on odd-parity `3`-bit vectors `{001, 010, 100, 111}` is supported on
`orPred3` and is `2`-wise independent, whereas `000` falsifies `orPred3`, ruling out `3`-wise
independence. -/
theorem orPred3_hasTStar_two : HasTStar orPred3 2 := by
  refine ⟨?_, ?_⟩
  · refine ⟨parityDist 3 (by decide) false, ?_, parityDist_isTWiseIndep (k := 3) (by decide) false⟩
    intro x hx
    simp only [parityDist] at hx
    split_ifs at hx with hodd
    · by_contra hnot
      have h0 : x 0 = false ∧ x 1 = false ∧ x 2 = false := by
        cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
          simp [orPred3, hx0, hx1, hx2] at hnot ⊢
      have hzero : x = fun _ => false := by
        funext i; fin_cases i <;> simp [h0]
      subst hzero
      have heven : parityPred 3 (fun _ => false) = true := by decide
      rw [heven] at hodd
      exact Bool.noConfusion hodd
    · linarith
  · intro h3
    have hall := (supportsTWiseIndep_full_iff_all_true orPred3).mp h3
    have h0 := hall (fun _ => false)
    have hf : orPred3 (fun _ => false) = false := by decide
    rw [hf] at h0
    exact Bool.noConfusion h0

/-! ## Section 3: `KMOW '17` Tradeoff (`t^*(P) ≥ 2` Guard), `t^* = 1` Blowup, & `AOW`/`RRS`/`GKM` -/

/-- **Mandatory `t^* = 1` Exponent Blowup Guard:**
At `t^* = 1`, the denominator `(t^* : ℝ) - 1` of the `KMOW '17` density exponent `2 / (t^* - 1)`
equals `0`, explaining why `t^*(P) ≥ 2` is strictly required for the `KMOW '17` degree-vs-density
tradeoff. -/
theorem kmow_exponent_denom_zero_at_one : ((1 : Nat) : ℝ) - 1 = 0 := by
  norm_num

/-- **Exact Degree-`2` `SoS` Refutation of Frustrated `2-XOR` (`t^* = 1`):**
On `{±1}³` (`x₀² = x₁² = x₂² = 1`), the frustrated `2-XOR` triangle (`x₀ x₁ = 1`, `x₁ x₂ = 1`,
`x₂ x₀ = -1`) admits an explicit degree-`2` Sum-of-Squares refutation over `ℝ`:
`4 x₀² + (x₀ - 2 x₁ + x₂)² + (x₁ - 2 x₂ - x₀)² + (x₂ + x₁)² =`
`6(1 - x₀ x₁) + 6(1 - x₁ x₂) + 6(1 + x₂ x₀) + 6(x₀² - 1) + 6(x₁² - 1) + 6(x₂² - 1)`.
Thus no degree-`2` pseudo-expectation can satisfy the system, confirming why `t^* = 1` predicates
break the high-degree `KMOW '17` lower bound. -/
theorem twoXor_triangle_degree2_sos_refutation (x₀ x₁ x₂ : ℝ) :
    4 * x₀ ^ 2 + (x₀ - 2 * x₁ + x₂) ^ 2 + (x₁ - 2 * x₂ - x₀) ^ 2 + (x₂ + x₁) ^ 2 =
      6 * (1 - x₀ * x₁) + 6 * (1 - x₁ * x₂) + 6 * (1 + x₂ * x₀) +
      6 * (x₀ ^ 2 - 1) + 6 * (x₁ ^ 2 - 1) + 6 * (x₂ ^ 2 - 1) := by
  ring

/-- Immediate contradiction from `twoXor_triangle_degree2_sos_refutation` on any Boolean `{±1}³`
assignment: no assignment can simultaneously satisfy `x₀ x₁ = 1`, `x₁ x₂ = 1`, and `x₂ x₀ = -1`. -/
theorem twoXor_triangle_unsat (x₀ x₁ x₂ : ℝ)
    (hb0 : x₀ ^ 2 = 1) (hb1 : x₁ ^ 2 = 1) (hb2 : x₂ ^ 2 = 1)
    (hc01 : x₀ * x₁ = 1) (hc12 : x₁ * x₂ = 1) (hc20 : x₂ * x₀ = -1) : False := by
  have hid := twoXor_triangle_degree2_sos_refutation x₀ x₁ x₂
  rw [hb0, hb1, hb2, hc01, hc12, hc20] at hid
  nlinarith [sq_nonneg (x₀ - 2 * x₁ + x₂), sq_nonneg (x₁ - 2 * x₂ - x₀), sq_nonneg (x₂ + x₁)]

/-- **`KMOW '17` (`STOC '17`, `doi:10.1145/3055399.3055485`) `SoS` Degree-vs-Density Tradeoff:**
`d(n, Δ, t^*) = c · n / (Δ^{2 / (t^* - 1)} · log Δ)`, with the mandatory `2 ≤ t` guard enforced
directly in the type signature. -/
noncomputable def kmowSoSDegreeBound (n Δ : ℝ) (t : Nat) (_ht : 2 ≤ t) (c : ℝ) : ℝ :=
  c * n / (Δ ^ ((2 : ℝ) / ((t : ℝ) - 1)) * Real.log Δ)

/-- Positivity of `kmowSoSDegreeBound` for `n > 0`, `Δ > 1`, `c > 0`, and `t ≥ 2`. -/
theorem kmowSoSDegreeBound_pos {n Δ c : ℝ} {t : Nat} (ht : 2 ≤ t)
    (hn : 0 < n) (hΔ : 1 < Δ) (hc : 0 < c) :
    0 < kmowSoSDegreeBound n Δ t ht c := by
  unfold kmowSoSDegreeBound
  have hlog : 0 < Real.log Δ := Real.log_pos hΔ
  have hΔpos : 0 < Δ := by linarith
  have hpow : 0 < Δ ^ ((2 : ℝ) / ((t : ℝ) - 1)) := Real.rpow_pos_of_pos hΔpos _
  positivity

/-- Monotonicity in `t^*`: higher `t`-wise independence complexity (`2 ≤ t₁ ≤ t₂`) strictly
strengthens (increases) the `KMOW '17` `SoS` degree lower bound for all `Δ > 1`. -/
theorem kmowSoSDegreeBound_mono_t {n Δ c : ℝ} {t₁ t₂ : Nat}
    (ht₁ : 2 ≤ t₁) (ht₂ : 2 ≤ t₂) (hle : t₁ ≤ t₂)
    (hn : 0 < n) (hΔ : 1 < Δ) (hc : 0 < c) :
    kmowSoSDegreeBound n Δ t₁ ht₁ c ≤ kmowSoSDegreeBound n Δ t₂ ht₂ c := by
  unfold kmowSoSDegreeBound
  have hlog : 0 < Real.log Δ := Real.log_pos hΔ
  have hΔpos : 0 < Δ := by linarith
  have ht1_sub : (0 : ℝ) < (t₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
    linarith
  have ht2_ge : (t₁ : ℝ) - 1 ≤ (t₂ : ℝ) - 1 := by
    have : (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast hle
    linarith
  have hexp : (2 : ℝ) / ((t₂ : ℝ) - 1) ≤ (2 : ℝ) / ((t₁ : ℝ) - 1) :=
    div_le_div_of_nonneg_left (by norm_num) ht1_sub ht2_ge
  have hpow : Δ ^ ((2 : ℝ) / ((t₂ : ℝ) - 1)) ≤ Δ ^ ((2 : ℝ) / ((t₁ : ℝ) - 1)) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hΔ) hexp
  have hden2_pos : 0 < Δ ^ ((2 : ℝ) / ((t₂ : ℝ) - 1)) * Real.log Δ :=
    mul_pos (Real.rpow_pos_of_pos hΔpos _) hlog
  have hden_le : Δ ^ ((2 : ℝ) / ((t₂ : ℝ) - 1)) * Real.log Δ ≤
      Δ ^ ((2 : ℝ) / ((t₁ : ℝ) - 1)) * Real.log Δ :=
    mul_le_mul_of_nonneg_right hpow (le_of_lt hlog)
  exact div_le_div_of_nonneg_left (by positivity) hden2_pos hden_le

/-- Antitonicity in clause density `Δ = m / n`: increasing density `1 < Δ₁ ≤ Δ₂` decreases the
`KMOW '17` `SoS` degree bound. -/
theorem kmowSoSDegreeBound_anti_delta {n Δ₁ Δ₂ c : ℝ} {t : Nat} (ht : 2 ≤ t)
    (hn : 0 < n) (hΔ₁ : 1 < Δ₁) (hΔ : Δ₁ ≤ Δ₂) (hc : 0 < c) :
    kmowSoSDegreeBound n Δ₂ t ht c ≤ kmowSoSDegreeBound n Δ₁ t ht c := by
  unfold kmowSoSDegreeBound
  have hΔ₁_pos : 0 < Δ₁ := by linarith
  have hlog1 : 0 < Real.log Δ₁ := Real.log_pos hΔ₁
  have hlog_le : Real.log Δ₁ ≤ Real.log Δ₂ := Real.log_le_log hΔ₁_pos hΔ
  have hexp_nn : 0 ≤ (2 : ℝ) / ((t : ℝ) - 1) := by
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    positivity
  have hpow_le : Δ₁ ^ ((2 : ℝ) / ((t : ℝ) - 1)) ≤ Δ₂ ^ ((2 : ℝ) / ((t : ℝ) - 1)) :=
    Real.rpow_le_rpow (le_of_lt hΔ₁_pos) hΔ hexp_nn
  have hden1_pos : 0 < Δ₁ ^ ((2 : ℝ) / ((t : ℝ) - 1)) * Real.log Δ₁ :=
    mul_pos (Real.rpow_pos_of_pos hΔ₁_pos _) hlog1
  have hden_le : Δ₁ ^ ((2 : ℝ) / ((t : ℝ) - 1)) * Real.log Δ₁ ≤
      Δ₂ ^ ((2 : ℝ) / ((t : ℝ) - 1)) * Real.log Δ₂ :=
    mul_le_mul hpow_le hlog_le (le_of_lt hlog1) (le_of_lt (Real.rpow_pos_of_pos (by linarith) _))
  exact div_le_div_of_nonneg_left (by positivity) hden1_pos hden_le

/-- **Exact Spectral Refutation Threshold (`AOW '15` / `RRS '17` vs. `KMOW '17`):**
At the spectral threshold density `Δ = n^{(t^* - 1) / 2}` (i.e., `m = n^{(t^* + 1) / 2}` clauses,
with `t^* ≥ 2`), the denominator factor `Δ^{2 / (t^* - 1)}` equals `n` identically, so
`kmowSoSDegreeBound n Δ t ht c = c / Real.log Δ`. -/
theorem kmow_spectral_threshold_exact {n c : ℝ} {t : Nat} (ht : 2 ≤ t) (hn : 1 < n) :
    let Δ := n ^ (((t : ℝ) - 1) / 2)
    Δ ^ ((2 : ℝ) / ((t : ℝ) - 1)) = n ∧
      kmowSoSDegreeBound n Δ t ht c = c / Real.log Δ := by
  intro Δ
  have hn_pos : 0 < n := by linarith
  have ht_ne : (t : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hpow : Δ ^ ((2 : ℝ) / ((t : ℝ) - 1)) = n := by
    dsimp only [Δ]
    rw [← Real.rpow_mul (le_of_lt hn_pos)]
    have hmul : (((t : ℝ) - 1) / 2) * ((2 : ℝ) / ((t : ℝ) - 1)) = 1 := by
      field_simp [ht_ne]
    rw [hmul, Real.rpow_one]
  refine ⟨hpow, ?_⟩
  unfold kmowSoSDegreeBound
  rw [hpow]
  have hΔ_gt1 : 1 < Δ := by
    dsimp only [Δ]
    have hexp : (0 : ℝ) < ((t : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    exact Real.one_lt_rpow hn hexp
  have hlog_ne : Real.log Δ ≠ 0 := (Real.log_pos hΔ_gt1).ne'
  field_simp [hn_pos.ne', hlog_ne]

/-- **Subexponential Interpolation (`RRS '17` & `GKM '24` Smoothed-CSP Matching Frontier):**
For `δ ∈ (0, 1)` and `t^* ≥ 2`, at intermediate clause density `Δ = n^{((t^* - 1)/2)(1 - δ)}`,
`n / Δ^{2 / (t^* - 1)} = n^δ`, matching the `RRS '17` (`doi:10.1145/3055399.3055417`) and
`GKM '24` (`doi:10.1137/22M1537771`) degree-`Θ̃(n^δ)` / time-`2^{O(n^δ)}` refutation frontier. -/
theorem kmow_rrs_gkm_subexp_interpolation {n δ c : ℝ} {t : Nat} (ht : 2 ≤ t)
    (hn : 1 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let Δ := n ^ ((((t : ℝ) - 1) / 2) * (1 - δ))
    Δ ^ ((2 : ℝ) / ((t : ℝ) - 1)) = n ^ (1 - δ) ∧
      kmowSoSDegreeBound n Δ t ht c = c * n ^ δ / Real.log Δ := by
  intro Δ
  have hn_pos : 0 < n := by linarith
  have ht_ne : (t : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hpow : Δ ^ ((2 : ℝ) / ((t : ℝ) - 1)) = n ^ (1 - δ) := by
    dsimp only [Δ]
    rw [← Real.rpow_mul (le_of_lt hn_pos)]
    have hmul : ((((t : ℝ) - 1) / 2) * (1 - δ)) * ((2 : ℝ) / ((t : ℝ) - 1)) = 1 - δ := by
      field_simp [ht_ne]
    rw [hmul]
  refine ⟨hpow, ?_⟩
  unfold kmowSoSDegreeBound
  rw [hpow]
  have hΔ_gt1 : 1 < Δ := by
    dsimp only [Δ]
    have hexp : (0 : ℝ) < (((t : ℝ) - 1) / 2) * (1 - δ) := by
      have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      nlinarith
    exact Real.one_lt_rpow hn hexp
  have hlog_ne : Real.log Δ ≠ 0 := (Real.log_pos hΔ_gt1).ne'
  have hsplit : n = n ^ δ * n ^ (1 - δ) := by
    rw [← Real.rpow_add hn_pos]
    have : δ + (1 - δ) = 1 := by ring
    rw [this, Real.rpow_one]
  have hpow_pos : (0 : ℝ) < n ^ (1 - δ) := Real.rpow_pos_of_pos hn_pos _
  calc
    c * n / (n ^ (1 - δ) * Real.log Δ)
        = c * (n ^ δ * n ^ (1 - δ)) / (n ^ (1 - δ) * Real.log Δ) := by rw [← hsplit]
    _ = c * n ^ δ / Real.log Δ := by field_simp [hpow_pos.ne', hlog_ne]

/-- **Structured `KMOW '17` / `AOW '15` / `RRS '17` / `GKM '24` Random-CSP `SoS` Envelope:**
Packages a predicate `P : BoolPred k` with verified `HasTStar P t` and mandatory `2 ≤ t`,
pairing the `KMOW '17` degree lower bound `c_lb · n / (Δ^{2/(t-1)} log Δ)` against the
`RRS '17` / `GKM '24` refutation degree upper bound `c_ub · n / (Δ^{2/(t-1)} log Δ)`. -/
structure KMOWTradeoffEnvelope (k t : Nat) (P : BoolPred k) where
  -- Mandatory `t^*(P) ≥ 2` guard.
  ht : 2 ≤ t
  -- Exact `t`-wise independence complexity of `P`.
  htStar : HasTStar P t
  -- Lower-bound constant `c_lb > 0`.
  c_lb : ℝ
  -- Positivity of `c_lb`.
  c_lb_pos : 0 < c_lb
  -- Upper-bound constant `c_ub ≥ c_lb`.
  c_ub : ℝ
  -- Ordering `c_lb ≤ c_ub`.
  c_le : c_lb ≤ c_ub
  -- Instance-family `SoS` refutation degree function `deg(n, Δ)`.
  sosDeg : ℝ → ℝ → ℝ
  -- Lower bound (`KMOW '17`) for all `n > 1`, `Δ > 1`.
  lb : ∀ n Δ : ℝ, 1 < n → 1 < Δ → kmowSoSDegreeBound n Δ t ht c_lb ≤ sosDeg n Δ
  -- Upper bound (`AOW '15` / `RRS '17` / `GKM '24`) for all `n > 1`, `Δ > 1`.
  ub : ∀ n Δ : ℝ, 1 < n → 1 < Δ → sosDeg n Δ ≤ kmowSoSDegreeBound n Δ t ht c_ub

/-- Every `KMOWTradeoffEnvelope` pins the subexponential `SoS` degree tightly between
`c_lb · n^δ / log Δ` and `c_ub · n^δ / log Δ` at density `Δ = n^{((t-1)/2)(1-δ)}`. -/
theorem kmow_envelope_subexp_sandwich {k t : Nat} {P : BoolPred k}
    (E : KMOWTradeoffEnvelope k t P) {n δ : ℝ} (hn : 1 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let Δ := n ^ ((((t : ℝ) - 1) / 2) * (1 - δ))
    E.c_lb * n ^ δ / Real.log Δ ≤ E.sosDeg n Δ ∧
      E.sosDeg n Δ ≤ E.c_ub * n ^ δ / Real.log Δ := by
  intro Δ
  have hΔ : 1 < Δ := by
    dsimp only [Δ]
    have hexp : (0 : ℝ) < (((t : ℝ) - 1) / 2) * (1 - δ) := by
      have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast E.ht
      nlinarith
    exact Real.one_lt_rpow hn hexp
  have hlb := E.lb n Δ hn hΔ
  have hub := E.ub n Δ hn hΔ
  have hsub_lb := (kmow_rrs_gkm_subexp_interpolation E.ht hn hδ0 hδ1 (c := E.c_lb)).2
  have hsub_ub := (kmow_rrs_gkm_subexp_interpolation E.ht hn hδ0 hδ1 (c := E.c_ub)).2
  rw [hsub_lb] at hlb
  rw [hsub_ub] at hub
  exact ⟨hlb, hub⟩

/-! ## Section 4: Mandatory `𝔽₂` Linear-Predicate Separation (`Gaussian Elimination` vs. `SoS`) -/

/-- Deterministic `𝔽₂` Gaussian-elimination solver built directly on
`PNP.ResXorLinearAlgebraCore.rrefBuild` and `rrefSolve`: returns `none` iff the linear system
`eqs` is unsatisfiable over `𝔽₂^n`, and `some a` with an explicit satisfying assignment otherwise. -/
def f2LinearSolve {n : Nat} (eqs : List (LinLit n)) : Option (F2Vec n) :=
  match rrefBuild (List.finRange n) eqs with
  | none => none
  | some B => some (rrefSolve B (f2Zero n))

/-- Full soundness and completeness of `f2LinearSolve`: returns `none` iff `eqs` has no `𝔽₂^n`
solution, and `some a` satisfying every equation in `eqs` otherwise. -/
theorem f2LinearSolve_spec {n : Nat} (eqs : List (LinLit n)) :
    match f2LinearSolve eqs with
    | none => ∀ a : F2Vec n, ¬ (∀ e ∈ eqs, e.eval a = true)
    | some a => ∀ e ∈ eqs, e.eval a = true := by
  have hfull : ∀ i : Fin n, i ∈ ([] : List (Fin n)) ++ List.finRange n := by
    intro i
    simp [List.mem_finRange]
  have hspec := rrefBuild_spec ([] : List (Fin n)) (List.finRange n) hfull eqs
  simp only [List.nil_append] at hspec
  unfold f2LinearSolve
  cases hbuild : rrefBuild (List.finRange n) eqs with
  | none =>
      rw [hbuild] at hspec
      exact hspec
  | some B =>
      rw [hbuild] at hspec
      rcases hspec with ⟨hRREF, hiff, _⟩
      exact (hiff (rrefSolve B (f2Zero n))).mp (rrefSolve_sat hRREF (f2Zero n))

/-- **Mandatory `𝔽₂` Linear-Predicate Separation (`SoS` Lower Bounds Do NOT Imply `P ≠ NP`):**
Combines three live verified theorems:
1. `3-XOR` (`parityPred 3`) has `t^*(3-XOR) = 2 ≥ 2` (satisfying the `KMOW '17` hypothesis);
2. Unsatisfiable `𝔽₂` linear-system CNFs on `explicitExpanderMat n` force exponential `2^{Ω(n)}`
   `SoSProof` monomial size and total proof size (`ExpanderSoSLowerBounds`);
3. Yet `f2LinearSolve` solves EVERY finite `𝔽₂` linear system soundly and completely via
   polynomial-time Gaussian elimination (`ResXorLinearAlgebraCore`).
Hence `SoS` degree and size lower bounds are proof-system / SDP-relaxation lower bounds and do not
imply `P ≠ NP` or transfer to `Res(⊕)` / Extended Frege. -/
theorem f2_linear_csp_sos_vs_rref_separation :
    HasTStar (parityPred 3) 2 ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
    (∀ (n : Nat) (eqs : List (LinLit n)),
      match f2LinearSolve eqs with
      | none => ∀ a : F2Vec n, ¬ (∀ e ∈ eqs, e.eval a = true)
      | some a => ∀ e ∈ eqs, e.eval a = true) :=
  ⟨threeXorPred_hasTStar_two,
   expander_sos_exp_monomial_size_lb,
   fun _ eqs => f2LinearSolve_spec eqs⟩

/-! ## Section 5: Kernel `decide` Witnesses -/

/-- Exact integer Fourier character `χ_S(x) ∈ {-1, +1}` for executable `decide` checks. -/
def chiSInt {k : Nat} (S : Finset (Fin k)) (x : Fin k → Bool) : Int :=
  ∏ i ∈ S, if x i then (-1 : Int) else 1

/-- Unnormalized integer Fourier moment of `parityPred k` (even parity when `wantEven = true`,
odd parity when `wantEven = false`) at character `S`. -/
def parityMomentInt (k : Nat) (wantEven : Bool) (S : Finset (Fin k)) : Int :=
  ∑ x : Fin k → Bool, if parityPred k x = wantEven then chiSInt S x else 0

/-- Concrete unsatisfiable `3-XOR` linear system on `𝔽₂³`:
`x₀ ⊕ x₁ = 0`, `x₁ ⊕ x₂ = 0`, `x₀ ⊕ x₂ = 1`. -/
def unsat3XorEqs : List (LinLit 3) :=
  [ { vec := fun i => decide (i.val = 0 ∨ i.val = 1), rhs := false },
    { vec := fun i => decide (i.val = 1 ∨ i.val = 2), rhs := false },
    { vec := fun i => decide (i.val = 0 ∨ i.val = 2), rhs := true } ]

/-- Concrete satisfiable `3-XOR` linear system on `𝔽₂³`:
`x₀ ⊕ x₁ ⊕ x₂ = 1`, `x₀ ⊕ x₁ = 0`. -/
def sat3XorEqs : List (LinLit 3) :=
  [ { vec := fun _ => true, rhs := true },
    { vec := fun i => decide (i.val = 0 ∨ i.val = 1), rhs := false } ]

/-- **Kernel `decide` Witness Bundle for `t^*(P)` & `𝔽₂` RREF:**
Verifies directly by pure kernel `decide`:
1. `2-XOR` (`t^* = 1`): all weight-`1` moments vanish, while the full weight-`2` moment equals `2 ≠ 0`;
2. `3-XOR` (`t^* = 2`): all weight-`1` and weight-`2` moments vanish, while weight-`3` equals `4 ≠ 0`;
3. `3-SAT` (`t^* = 2`): odd-parity support lies inside `orPred3`, with vanishing weight-`1, 2`
   moments and `orPred3 (0, 0, 0) = false`;
4. `4-XOR` (`t^* = 3`): all weight-`1, 2, 3` moments vanish, while weight-`4` equals `8 ≠ 0`;
5. `f2LinearSolve unsat3XorEqs = none` and `f2LinearSolve sat3XorEqs` produces an explicit
   satisfying assignment. -/
theorem kmow_tstar_and_rref_witnesses_decide :
    -- 1. `2-XOR` (`t^* = 1`)
    ((∀ S : Finset (Fin 2), 1 ≤ S.card → S.card ≤ 1 → parityMomentInt 2 true S = 0) ∧
      parityMomentInt 2 true Finset.univ = 2) ∧
    -- 2. `3-XOR` (`t^* = 2`)
    ((∀ S : Finset (Fin 3), 1 ≤ S.card → S.card ≤ 2 → parityMomentInt 3 true S = 0) ∧
      parityMomentInt 3 true Finset.univ = 4) ∧
    -- 3. `3-SAT` (`t^* = 2`)
    ((∀ x : Fin 3 → Bool, parityPred 3 x = false → orPred3 x = true) ∧
      (∀ S : Finset (Fin 3), 1 ≤ S.card → S.card ≤ 2 → parityMomentInt 3 false S = 0) ∧
      orPred3 (fun _ => false) = false) ∧
    -- 4. `4-XOR` (`t^* = 3`)
    ((∀ S : Finset (Fin 4), 1 ≤ S.card → S.card ≤ 3 → parityMomentInt 4 true S = 0) ∧
      parityMomentInt 4 true Finset.univ = 8) ∧
    -- 5. `𝔽₂` Gaussian elimination (`rrefBuild`) witnesses
    (f2LinearSolve unsat3XorEqs = none ∧
      (f2LinearSolve sat3XorEqs).isSome = true) := by
  decide

/-- **Strictly Choice-Free `𝔽₂` RREF & `2-XOR` vs. `3-SAT` Witness (`f2_rref_and_or3_choice_free_decide`):**
Purely computational witness using zero `Classical.choice`: `f2LinearSolve` refutes `unsat3XorEqs`
and solves `sat3XorEqs`, while `orPred3` rejects `(0, 0, 0)` and accepts `(1, 0, 0)`. -/
theorem f2_rref_and_or3_choice_free_decide :
    f2LinearSolve unsat3XorEqs = none ∧
    (f2LinearSolve sat3XorEqs).isSome = true ∧
    orPred3 (fun _ => false) = false ∧
    orPred3 (fun i => decide (i.val = 0)) = true := by
  decide

end PNP.KMOW17RandomCSPSoSDegreeCore
