/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFPS15NestedPolyhedraFactorCore
import PNP.CCK10AugmentedIndexInfoCostCore
import PNP.RW92DisjointnessToMatchingRedCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Error Razborov Rectangle Corruption & Nonnegative Rank of Shifted `UDISJ` (`BFPS15`, §3)

This module formalizes Section 3 of Gábor Braun, Samuel Fiorini, Sebastian Pokutta, and David
Steurer, *"Approximation Limits of Linear Programs (Beyond Hierarchies)"*, *FOCS '12*, pp. 480–489
(`https://doi.org/10.1109/focs.2012.10`), *Mathematics of Operations Research* 40(3):756–772, 2015
(`https://doi.org/10.1287/moor.2014.0694`), `arXiv:1204.0957v3`
(`https://doi.org/10.48550/arXiv.1204.0957`):

1. **Stirling-Free Binomial, Entropy, & Pinsker Foundations (`Section 1`):**
   - Proves the exact Stirling-free central binomial lower bound `4 ^ ℓ ≤ (2 * ℓ + 1) * C(2ℓ, ℓ)`
     (`four_pow_le_mul_central_binom`), giving `log₂ C(2ℓ, ℓ) ≥ 2ℓ - log₂(2ℓ + 1)`.
   - Proves `Real.log 2 < 7 / 10` and `64 * Real.log 2 < 45` (`bfps15_e3_sixtyfour_ln2_lt_45`),
     witnessed by the exact integer bound `1024 * 720 ^ 7 < 1957 ^ 7`.
   - Derives `1 - H₂(p) ≥ (1 - 2p)² / (2 ln 2)` (`one_sub_binaryEntropy_ge_sq_div_two_ln2`) in one
     step from `PNP.CCK10AugmentedIndexInfoCostCore.l1Dist_sq_le_two_ln2_mul_kl2`.
   - Derives unconditional coordinate Shannon subadditivity `H₂(X) ≤ ∑_k H₂(X_k)` on
     `Fin m → Bool` from `CCK10.entropy2_chain_rule_bits` and `Dinur23.condEntropy2_le_entropy2`.
2. **Uniform Partition `T = (T₁, T₂, {i})`, `Row_{0,1}`, `Col_{0,1}`, & Steps 1–2 (`Section 2`):**
   - Formalizes `Aset ℓ` (disjoint `ℓ`-subsets of `[4ℓ - 1]`), `Bset ℓ` (uniquely intersecting
     `ℓ`-subsets), `partFinset ℓ` (`|T₁| = |T₂| = 2ℓ - 1`, `i ∉ T₁ ∪ T₂`), `Row0`, `Row1`, `Col0`,
     `Col1`, and the row/column involution `swapPart`.
   - Proves exact double-counting identities Eqs. (6), (7), (8)–(9), (10), and the elementary
     rectangle-difference estimate Eq. (11).
3. **Steps 3–4, Repaired `Lemma 4` (`[BFPS15-E3]`, `[BFPS15-P2-E3b]`), & Rectangles (`Section 3`):**
   - Repairs Eq. (15)'s published `- O(log ℓ)` sign typo to the explicit constant-free bound
     `(1 - ε) E[X | A] - E[X | B] ≤ 2 * (2ℓ + 1) * M * 2 ^ (-ε² ℓ / (16 ln 2))` for ALL
     `ℓ ≥ 1`, `0 < ε < 1`, and nonnegative product functions `X(a, b) = f(a) g(b)` bounded by `M`
     on `A ∪ B`, including the explicit `[BFPS15-P2-E3b]` `δ ≤ 0` trivial branch guard.
   - Specializes to binary rectangles, directly generalizing
     `PNP.RW92DisjointnessToMatchingRedCore.razborov_disj_linear` to arbitrary high error `ε`.
4. **Zero-Padding & `Theorem 5` (Nonnegative Rank of `ρ`-Extensions of `UDISJ`, `Section 4`):**
   - Zero-pads arbitrary `n ≥ 3` to `n' = 4 * ((n + 1) / 4) - 1 ≤ n` via `hasNonnegRank_submatrix`.
   - Proves the explicit non-asymptotic lower bound `r ≥ (1 / (4ρ(2ℓ + 1))) * 2 ^ (ℓ / (45ρ²))`
     (`bfps15_theorem5_explicit`) with explicit `[BFPS15-P2-E3b]` guard, both asymptotic regimes
     `Theorem 5(i)` (`2 ^ Ω(n)` for constant `ρ`) and `Theorem 5(ii)` (`2 ^ Ω(n ^ (1 - 2β))` for
     `ρ = O(n ^ β)`, `β < 1/2`), and concrete non-vacuity theorems (`r ≥ 146` at `ρ = 1, ℓ = 900`;
     `r ≥ 19` at `ρ = 2, ℓ = 3600`).
-/

set_option autoImplicit false

namespace PNP.BFPS15HighErrorRazborovUDISJCore

open scoped BigOperators
open PNP.ConicalJuntaAndNonnegRankCore (HasNonnegRank nonnegRank hasNonnegRank_submatrix)
open PNP.BFPS15NestedPolyhedraFactorCore (boolToReal boolDot udisjSqMat)
open PNP.IK10MomentMethodChernoffCore (ProbDist mapProbDist)
open PNP.Dinur23HellingerAndMissingElementCore (entropy2 condEntropy2 fstMarginal
  condEntropy2_le_entropy2)
open PNP.BassilySmithShuffleSeparationCore (realKL)
open PNP.Fortnow87EntropyCollisionBoundCore (binaryEntropy)
open PNP.CCK10AugmentedIndexInfoCostCore (l1Dist l1Dist_sq_le_two_ln2_mul_kl2
  bitPrefixJoint entropy2_chain_rule_bits)

/-! ## Section 1: Stirling-Free Binomial, `ln 2`, Pinsker, & Subadditivity Foundations -/

section AnalyticAndEntropyFoundations

/-- **Stirling-Free Central Binomial Lower Bound (`four_pow_le_mul_central_binom`):**
For every `ℓ : Nat`, `4 ^ ℓ ≤ (2 * ℓ + 1) * Nat.choose (2 * ℓ) ℓ`. -/
theorem four_pow_le_mul_central_binom (ℓ : Nat) :
    4 ^ ℓ ≤ (2 * ℓ + 1) * Nat.choose (2 * ℓ) ℓ := by
  have hpow : 4 ^ ℓ = 2 ^ (2 * ℓ) := by rw [pow_mul]; norm_num
  rw [hpow, ← Nat.sum_range_choose (2 * ℓ)]
  calc ∑ k ∈ Finset.range (2 * ℓ + 1), Nat.choose (2 * ℓ) k
      ≤ ∑ _k ∈ Finset.range (2 * ℓ + 1), Nat.choose (2 * ℓ) ℓ := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hmid := Nat.choose_le_middle k (2 * ℓ)
        simpa [Nat.mul_div_right _ (by decide : 0 < 2)] using hmid
    _ = (2 * ℓ + 1) * Nat.choose (2 * ℓ) ℓ := by simp

/-- Logarithmic form of the Stirling-free central binomial lower bound:
`2 * ℓ - log₂(2 * ℓ + 1) ≤ log₂ C(2 * ℓ, ℓ)`. -/
theorem logb2_central_binom_ge (ℓ : Nat) :
    (2 : ℝ) * ℓ - Real.logb 2 (2 * ℓ + 1 : ℝ) ≤ Real.logb 2 (Nat.choose (2 * ℓ) ℓ : ℝ) := by
  have hpos_ch : (0 : ℝ) < (Nat.choose (2 * ℓ) ℓ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpos_m : (0 : ℝ) < (2 * ℓ + 1 : ℝ) := by positivity
  have hle : ((4 ^ ℓ : Nat) : ℝ) ≤ ((2 * ℓ + 1 : Nat) : ℝ) * (Nat.choose (2 * ℓ) ℓ : ℝ) := by
    exact_mod_cast four_pow_le_mul_central_binom ℓ
  have hpow4 : ((4 ^ ℓ : Nat) : ℝ) = (2 : ℝ) ^ (2 * ℓ) := by
    push_cast; rw [pow_mul]; norm_num
  rw [hpow4] at hle
  have hlog : Real.logb 2 ((2 : ℝ) ^ (2 * ℓ)) ≤
      Real.logb 2 (((2 * ℓ + 1 : Nat) : ℝ) * (Nat.choose (2 * ℓ) ℓ : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Real.logb_mul (by positivity) hpos_ch.ne'] at hlog
  push_cast at hlog
  linarith

/-- Exact integer witness `1024 * 720 ^ 7 < 1957 ^ 7` certifying `ln 2 < 7 / 10` (`[BFPS15-E3]`). -/
theorem bfps15_e3_integer_ln2_witness : 1024 * 720 ^ 7 < 1957 ^ 7 := by decide

/-- **`[BFPS15-E3]` Rational `ln 2` Upper Bounds:** `Real.log 2 < 7 / 10` and `64 * Real.log 2 < 45`. -/
theorem bfps15_e3_sixtyfour_ln2_lt_45 :
    Real.log 2 < 7 / 10 ∧ 64 * Real.log 2 < 45 := by
  have h := Real.log_two_lt_d9
  exact ⟨by linarith, by linarith⟩

/-- Exponential-beats-polynomial elementary bound: for every `x ≥ 0` and `p : Nat`,
`(Real.log 2 * x) ^ p / p! ≤ 2 ^ x`. -/
theorem pow_div_factorial_le_two_rpow {x : ℝ} (hx : 0 ≤ x) (p : Nat) :
    (Real.log 2 * x) ^ p / (p.factorial : ℝ) ≤ (2 : ℝ) ^ x := by
  have hln2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have harg : 0 ≤ Real.log 2 * x := mul_nonneg hln2 hx
  have hsum := Real.sum_le_exp_of_nonneg harg (p + 1)
  have hterm : (Real.log 2 * x) ^ p / (p.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (p + 1), (Real.log 2 * x) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (Real.log 2 * x) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self p))
  have hrpow : (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hrpow]
  exact le_trans hterm hsum

/-- Finite Cauchy–Schwarz inequality on `Fin m`: `(∑ k, a k)² ≤ m * ∑ k, (a k)²`. -/
theorem sq_sum_le_card_mul_sum_sq {m : Nat} (a : Fin m → ℝ) :
    (∑ k : Fin m, a k) ^ 2 ≤ (m : ℝ) * ∑ k : Fin m, (a k) ^ 2 := by
  have hnn : 0 ≤ ∑ j : Fin m, ∑ k : Fin m, (a j - a k) ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hexp : ∑ j : Fin m, ∑ k : Fin m, (a j - a k) ^ 2 =
      2 * ((m : ℝ) * ∑ k : Fin m, (a k) ^ 2 - (∑ k : Fin m, a k) ^ 2) := by
    have hpt : ∀ j k : Fin m, (a j - a k) ^ 2 = a j ^ 2 + a k ^ 2 - 2 * (a j * a k) :=
      fun _ _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

/-- **One-Line Binary Pinsker Inequality via `CCK10.l1Dist_sq_le_two_ln2_mul_kl2`:**
For every `p ∈ [0, 1]`, `(1 - 2 * p)² ≤ (2 * Real.log 2) * (1 - binaryEntropy p)`. -/
theorem one_sub_binaryEntropy_ge_sq_div_two_ln2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - 2 * p) ^ 2 ≤ (2 * Real.log 2) * (1 - binaryEntropy p) := by
  let P : ProbDist Bool :=
    { p := fun b => if b then p else 1 - p
      nonneg := fun b => by cases b <;> simp <;> linarith
      sum_one := by rw [Fintype.sum_bool]; simp }
  let Q : ProbDist Bool :=
    { p := fun _ => 1 / 2
      nonneg := fun _ => by norm_num
      sum_one := by rw [Fintype.sum_bool]; norm_num }
  have hpinsk := l1Dist_sq_le_two_ln2_mul_kl2 P Q (fun _ _ => by norm_num)
  have hl1 : l1Dist P Q = |1 - 2 * p| := by
    unfold l1Dist
    rw [Fintype.sum_bool]
    simp only [P, Q, ↓reduceIte, Bool.false_eq_true]
    have h1 : |p - 1 / 2| = |1 - 2 * p| / 2 := by
      rw [show p - 1 / 2 = -(1 - 2 * p) / 2 by ring, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : |1 - p - 1 / 2| = |1 - 2 * p| / 2 := by
      rw [show 1 - p - 1 / 2 = (1 - 2 * p) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h1, h2]; ring
  have hkl : realKL P Q / Real.log 2 = 1 - binaryEntropy p := by
    unfold realKL binaryEntropy
    rw [Fintype.sum_bool, add_div]
    simp only [P, Q, ↓reduceIte, Bool.false_eq_true]
    have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hterm : ∀ x : ℝ, 0 ≤ x →
        (if 0 < x then x * Real.log (x / (1 / 2)) else 0) / Real.log 2 =
          x + (if 0 < x then x * Real.logb 2 x else 0) := fun x hx => by
      rcases hx.eq_or_lt with rfl | hpos
      · simp
      · simp only [hpos, ↓reduceIte]
        rw [show x / (1 / 2) = x * 2 by ring,
          Real.log_mul hpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
        unfold Real.logb
        field_simp [hln2]
        ring
    have ht1 := hterm p hp0
    have ht2 := hterm (1 - p) (by linarith)
    rw [ht1, ht2]
    have hneg : ∀ x : ℝ, (if 0 < x then -x * Real.logb 2 x else 0) =
        -(if 0 < x then x * Real.logb 2 x else 0) := fun x => by
      by_cases hx : 0 < x <;> simp [hx]
    rw [hneg p, hneg (1 - p)]
    ring
  rw [hl1, sq_abs, hkl] at hpinsk
  exact hpinsk

/-- **Unconditional Coordinate Subadditivity of `entropy2` on `Fin m → Bool`:**
`H₂(X) ≤ ∑_{k : Fin m} binaryEntropy (Pr_P[X_k = true])`, proved directly from
`CCK10.entropy2_chain_rule_bits` and `Dinur23.condEntropy2_le_entropy2` (zero CMI defects). -/
theorem entropy2_bits_le_sum_binaryEntropy {m : Nat} (P : ProbDist (Fin m → Bool)) :
    entropy2 P ≤
      ∑ k : Fin m, binaryEntropy (∑ x : Fin m → Bool, if x k = true then P.p x else 0) := by
  rw [entropy2_chain_rule_bits P]
  refine Finset.sum_le_sum fun k _ => ?_
  calc condEntropy2 (bitPrefixJoint P k)
      ≤ entropy2 (fstMarginal (bitPrefixJoint P k)) := condEntropy2_le_entropy2 _
    _ = binaryEntropy (∑ x : Fin m → Bool, if x k = true then P.p x else 0) := by
        let q : ℝ := ∑ x : Fin m → Bool, if x k = true then P.p x else 0
        have htrue : (fstMarginal (bitPrefixJoint P k)).p true = q := by
          unfold fstMarginal bitPrefixJoint mapProbDist
          dsimp only
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (fun i : Fin k.1 => x ⟨i.1, lt_trans i.2 k.isLt⟩)]
          · by_cases hx : x k = true <;> simp [hx]
          · intro u _ hne
            have hpair : (x k, fun i : Fin k.1 => x ⟨i.1, lt_trans i.2 k.isLt⟩) ≠ (true, u) :=
              fun heq => hne (congrArg Prod.snd heq).symm
            simp [hpair]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hfalse : (fstMarginal (bitPrefixJoint P k)).p false = 1 - q := by
          have hs := (fstMarginal (bitPrefixJoint P k)).sum_one
          rw [Fintype.sum_bool, htrue] at hs
          linarith
        unfold entropy2 binaryEntropy
        rw [Fintype.sum_bool, htrue, hfalse]
        have hfmt : ∀ r : ℝ, 0 ≤ r →
            -(r * Real.logb 2 r) = if 0 < r then -r * Real.logb 2 r else 0 := fun r hr => by
          rcases hr.eq_or_lt with rfl | hpos
          · simp
          · simp [hpos]
        have hq0 : 0 ≤ q := by rw [← htrue]; exact (fstMarginal _).nonneg true
        have hq1 : 0 ≤ 1 - q := by rw [← hfalse]; exact (fstMarginal _).nonneg false
        rw [hfmt q hq0, hfmt (1 - q) hq1]

/-- **Entropy Lower Bound from Pointwise Flatness (`entropy2_ge_of_pointwise_le`):**
If `P.p ω ≤ B` for every `ω` with `0 < P.p ω` (where `0 < B`), then `-log₂ B ≤ entropy2 P`. -/
theorem entropy2_ge_of_pointwise_le {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) {B : ℝ}
    (_hB : 0 < B) (hflat : ∀ ω : Ω, 0 < P.p ω → P.p ω ≤ B) :
    -Real.logb 2 B ≤ entropy2 P := by
  unfold entropy2
  calc -Real.logb 2 B = ∑ ω : Ω, P.p ω * (-Real.logb 2 B) := by
        rw [← Finset.sum_mul, P.sum_one, one_mul]
    _ ≤ ∑ ω : Ω, -(P.p ω * Real.logb 2 (P.p ω)) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rcases (P.nonneg ω).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · have hlog : Real.logb 2 (P.p ω) ≤ Real.logb 2 B :=
            Real.logb_le_logb_of_le (by norm_num) hpos (hflat ω hpos)
          nlinarith

end AnalyticAndEntropyFoundations

/-! ## Section 2: Uniform Partition `T = (T₁, T₂, {i})`, `Row_{0,1}`, `Col_{0,1}`, & Steps 1–2 -/

section PartitionAndDoubleCounting

/-- Ground-set size `n(ℓ) = 4 * ℓ - 1` (`n ≡ 3 (mod 4)`). -/
abbrev nOf (ℓ : Nat) : Nat := 4 * ℓ - 1

/-- Finite average `avgOn S h = (∑ x ∈ S, h x) / |S|` on a finite set `S`. -/
noncomputable def avgOn {α : Type*} (S : Finset α) (h : α → ℝ) : ℝ :=
  (∑ x ∈ S, h x) / (S.card : ℝ)

/-- Disjoint `ℓ`-subset pairs `A = {(a, b) | |a| = |b| = ℓ, a ∩ b = ∅}` over `Fin (4ℓ - 1)`. -/
def Aset (ℓ : Nat) : Finset (Finset (Fin (nOf ℓ)) × Finset (Fin (nOf ℓ))) :=
  Finset.univ.filter fun p => p.1.card = ℓ ∧ p.2.card = ℓ ∧ Disjoint p.1 p.2

/-- Uniquely intersecting `ℓ`-subset pairs `B = {(a, b) | |a| = |b| = ℓ, |a ∩ b| = 1}`. -/
def Bset (ℓ : Nat) : Finset (Finset (Fin (nOf ℓ)) × Finset (Fin (nOf ℓ))) :=
  Finset.univ.filter fun p => p.1.card = ℓ ∧ p.2.card = ℓ ∧ (p.1 ∩ p.2).card = 1

/-- Set of `(2ℓ - 1)`-subsets `T₂ ⊆ [4ℓ - 1]`. -/
def T2Set (ℓ : Nat) : Finset (Finset (Fin (nOf ℓ))) :=
  Finset.univ.powersetCard (2 * ℓ - 1)

/-- Partition space `Part(ℓ)` represented by pairs `(T₂, i)` with `|T₂| = 2ℓ - 1` and `i ∉ T₂`
(implicitly fixing `T₁ = T₂ᶜ.erase i`). -/
def partFinset (ℓ : Nat) : Finset (Finset (Fin (nOf ℓ)) × Fin (nOf ℓ)) :=
  Finset.univ.filter fun T => T.1.card = 2 * ℓ - 1 ∧ T.2 ∉ T.1

/-- First block `T₁ := T₂ᶜ.erase i` of a partition `T = (T₂, i)`. -/
def t1Of {ℓ : Nat} (T2 : Finset (Fin (nOf ℓ))) (i : Fin (nOf ℓ)) : Finset (Fin (nOf ℓ)) :=
  T2ᶜ.erase i

/-- `Row₀` domain: `ℓ`-subsets of `T₁ = T₂ᶜ.erase i` (`i ∉ a ⊆ T₁ ∪ {i}`). -/
def row0Set (ℓ : Nat) (T2 : Finset (Fin (nOf ℓ))) (i : Fin (nOf ℓ)) :
    Finset (Finset (Fin (nOf ℓ))) :=
  (t1Of T2 i).powersetCard ℓ

/-- `Row₁` domain: `ℓ`-subsets `a ⊆ T₂ᶜ = T₁ ∪ {i}` containing `i`. -/
def row1Set (ℓ : Nat) (T2 : Finset (Fin (nOf ℓ))) (i : Fin (nOf ℓ)) :
    Finset (Finset (Fin (nOf ℓ))) :=
  (T2ᶜ.powersetCard ℓ).filter fun a => i ∈ a

/-- `Col₀` domain: `ℓ`-subsets of `T₂` (depends strictly on `T₂`, independent of `i`). -/
def col0Set (ℓ : Nat) (T2 : Finset (Fin (nOf ℓ))) : Finset (Finset (Fin (nOf ℓ))) :=
  T2.powersetCard ℓ

/-- `Col₁` domain: `ℓ`-subsets `b ⊆ T₂ ∪ {i}` containing `i`. -/
def col1Set (ℓ : Nat) (T2 : Finset (Fin (nOf ℓ))) (i : Fin (nOf ℓ)) :
    Finset (Finset (Fin (nOf ℓ))) :=
  ((insert i T2).powersetCard ℓ).filter fun b => i ∈ b

/-- `Row₀(T) = E[f(a) | T, i ∉ a]`. -/
noncomputable def Row0 {ℓ : Nat} (f : Finset (Fin (nOf ℓ)) → ℝ)
    (T2 : Finset (Fin (nOf ℓ))) (i : Fin (nOf ℓ)) : ℝ :=
  avgOn (row0Set ℓ T2 i) f

/-- `Row₁(T) = E[f(a) | T, i ∈ a]`. -/
noncomputable def Row1 {ℓ : Nat} (f : Finset (Fin (nOf ℓ)) → ℝ)
    (T2 : Finset (Fin (nOf ℓ))) (i : Fin (nOf ℓ)) : ℝ :=
  avgOn (row1Set ℓ T2 i) f

/-- `Col₀(T) = E[g(b) | T, i ∉ b]` (depends only on `T₂`). -/
noncomputable def Col0 {ℓ : Nat} (g : Finset (Fin (nOf ℓ)) → ℝ)
    (T2 : Finset (Fin (nOf ℓ))) : ℝ :=
  avgOn (col0Set ℓ T2) g

/-- `Col₁(T) = E[g(b) | T, i ∈ b]`. -/
noncomputable def Col1 {ℓ : Nat} (g : Finset (Fin (nOf ℓ)) → ℝ)
    (T2 : Finset (Fin (nOf ℓ))) (i : Fin (nOf ℓ)) : ℝ :=
  avgOn (col1Set ℓ T2 i) g

/-- Row average `E[f(a) | T₂]` over all `ℓ`-subsets of `[n] \ T₂`. -/
noncomputable def avgRow {ℓ : Nat} (f : Finset (Fin (nOf ℓ)) → ℝ)
    (T2 : Finset (Fin (nOf ℓ))) : ℝ :=
  avgOn (T2ᶜ.powersetCard ℓ) f

/-- Row/column partition involution `swapPart (T₂, i) = (T₁, i) = (T₂ᶜ.erase i, i)`. -/
def swapPart {ℓ : Nat} (T : Finset (Fin (nOf ℓ)) × Fin (nOf ℓ)) :
    Finset (Fin (nOf ℓ)) × Fin (nOf ℓ) :=
  (t1Of T.1 T.2, T.2)

-- Basic cardinality helpers for `T2`, `T2ᶜ`, `t1Of`, `row0Set`, `row1Set`, `col0Set`, `col1Set`.
private theorem card_compl_of_T2 {ℓ : Nat} (hℓ : 1 ≤ ℓ) {T2 : Finset (Fin (nOf ℓ))}
    (hT2 : T2.card = 2 * ℓ - 1) : T2ᶜ.card = 2 * ℓ := by
  rw [Finset.card_compl, Fintype.card_fin, hT2]
  dsimp only [nOf]; omega

private theorem card_t1Of {ℓ : Nat} (hℓ : 1 ≤ ℓ) {T2 : Finset (Fin (nOf ℓ))}
    {i : Fin (nOf ℓ)} (hT2 : T2.card = 2 * ℓ - 1) (hi : i ∉ T2) :
    (t1Of T2 i).card = 2 * ℓ - 1 := by
  unfold t1Of
  rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hi), card_compl_of_T2 hℓ hT2]

private theorem choose_two_mul_sub_one_symm {ℓ : Nat} (hℓ : 1 ≤ ℓ) :
    Nat.choose (2 * ℓ - 1) (ℓ - 1) = Nat.choose (2 * ℓ - 1) ℓ := by
  have hsub : (2 * ℓ - 1) - ℓ = ℓ - 1 := by omega
  rw [← hsub]
  exact Nat.choose_symm (by omega)

private theorem two_mul_choose_eq_central {ℓ : Nat} (hℓ : 1 ≤ ℓ) :
    2 * Nat.choose (2 * ℓ - 1) ℓ = Nat.choose (2 * ℓ) ℓ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  have hpas := Nat.choose_succ_succ (2 * k + 1) k
  simp only [Nat.succ_eq_add_one] at hpas ⊢
  rw [h2, h1, hpas]
  have hsym := choose_two_mul_sub_one_symm (ℓ := k + 1) (by omega)
  simp only [Nat.add_sub_cancel, h2] at hsym
  omega

private theorem card_powersetCard_filter_mem {α : Type*} [DecidableEq α]
    (S : Finset α) {i : α} (hi : i ∈ S) {k : Nat} (hk : 1 ≤ k) :
    ((S.powersetCard k).filter fun a => i ∈ a).card = Nat.choose (S.card - 1) (k - 1) := by
  rw [← Finset.card_erase_of_mem hi, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun a _ => a.erase i) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_powersetCard] at ha
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.erase_subset_erase i ha.1.1, by rw [Finset.card_erase_of_mem ha.2, ha.1.2]⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_filter] at ha₁ ha₂
    rw [← Finset.insert_erase ha₁.2, ← Finset.insert_erase ha₂.2, heq]
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    have hi_ns : i ∉ s := fun h => (Finset.notMem_erase i S) (hs.1 h)
    refine ⟨insert i s, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hi (hs.1.trans (Finset.erase_subset i S)),
       by rw [Finset.card_insert_of_notMem hi_ns, hs.2]; omega⟩, Finset.mem_insert_self i s⟩,
      Finset.erase_insert hi_ns⟩

private theorem card_row0Set {ℓ : Nat} (hℓ : 1 ≤ ℓ) {T2 : Finset (Fin (nOf ℓ))}
    {i : Fin (nOf ℓ)} (hT2 : T2.card = 2 * ℓ - 1) (hi : i ∉ T2) :
    (row0Set ℓ T2 i).card = Nat.choose (2 * ℓ - 1) ℓ := by
  rw [row0Set, Finset.card_powersetCard, card_t1Of hℓ hT2 hi]

private theorem card_row1Set {ℓ : Nat} (hℓ : 1 ≤ ℓ) {T2 : Finset (Fin (nOf ℓ))}
    {i : Fin (nOf ℓ)} (hT2 : T2.card = 2 * ℓ - 1) (hi : i ∉ T2) :
    (row1Set ℓ T2 i).card = Nat.choose (2 * ℓ - 1) ℓ := by
  rw [row1Set, card_powersetCard_filter_mem T2ᶜ (Finset.mem_compl.mpr hi) hℓ,
    card_compl_of_T2 hℓ hT2, choose_two_mul_sub_one_symm hℓ]

private theorem card_col0Set {ℓ : Nat} {T2 : Finset (Fin (nOf ℓ))}
    (hT2 : T2.card = 2 * ℓ - 1) :
    (col0Set ℓ T2).card = Nat.choose (2 * ℓ - 1) ℓ := by
  rw [col0Set, Finset.card_powersetCard, hT2]

private theorem card_col1Set {ℓ : Nat} (hℓ : 1 ≤ ℓ) {T2 : Finset (Fin (nOf ℓ))}
    {i : Fin (nOf ℓ)} (hT2 : T2.card = 2 * ℓ - 1) (hi : i ∉ T2) :
    (col1Set ℓ T2 i).card = Nat.choose (2 * ℓ - 1) ℓ := by
  rw [col1Set, card_powersetCard_filter_mem (insert i T2) (Finset.mem_insert_self i T2) hℓ,
    Finset.card_insert_of_notMem hi, Nat.add_sub_cancel, hT2, choose_two_mul_sub_one_symm hℓ]

/-- `BFPS15` Eq. (6): `(Row₀(T) + Row₁(T)) / 2 = E[f(a) | T₂]` for every partition `T = (T₂, i)`. -/
theorem bfps15_eq6_row_sum {ℓ : Nat} (hℓ : 1 ≤ ℓ) (f : Finset (Fin (nOf ℓ)) → ℝ)
    {T2 : Finset (Fin (nOf ℓ))} {i : Fin (nOf ℓ)}
    (hT2 : T2.card = 2 * ℓ - 1) (hi : i ∉ T2) :
    (Row0 f T2 i + Row1 f T2 i) / 2 = avgRow f T2 := by
  unfold Row0 Row1 avgRow avgOn
  rw [card_row0Set hℓ hT2 hi, card_row1Set hℓ hT2 hi, Finset.card_powersetCard,
    card_compl_of_T2 hℓ hT2]
  have hsplit : (∑ a ∈ row0Set ℓ T2 i, f a) + (∑ a ∈ row1Set ℓ T2 i, f a) =
      ∑ a ∈ T2ᶜ.powersetCard ℓ, f a := by
    have hr0 : row0Set ℓ T2 i = (T2ᶜ.powersetCard ℓ).filter fun a => ¬ i ∈ a := by
      ext a
      simp only [row0Set, t1Of, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.subset_erase]
      tauto
    rw [hr0, row1Set, add_comm]
    exact Finset.sum_filter_add_sum_filter_not (T2ᶜ.powersetCard ℓ) (fun a => i ∈ a) f
  have h2ch : (Nat.choose (2 * ℓ) ℓ : ℝ) = 2 * (Nat.choose (2 * ℓ - 1) ℓ : ℝ) := by
    exact_mod_cast (two_mul_choose_eq_central hℓ).symm
  have hch_ne : (Nat.choose (2 * ℓ - 1) ℓ : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  rw [← add_div, hsplit, h2ch]
  field_simp [hch_ne]

/-- `BFPS15` Eqs. (8)–(9): averaging `Row₁(T₂, i)` or `Row₀(T₂, i)` over `i ∈ T₂ᶜ` recovers
`E[f(a) | T₂]`. -/
theorem bfps15_eq8_9_row_avg {ℓ : Nat} (hℓ : 1 ≤ ℓ) (f : Finset (Fin (nOf ℓ)) → ℝ)
    {T2 : Finset (Fin (nOf ℓ))} (hT2 : T2.card = 2 * ℓ - 1) :
    avgOn T2ᶜ (fun i => Row1 f T2 i) = avgRow f T2 ∧
    avgOn T2ᶜ (fun i => Row0 f T2 i) = avgRow f T2 := by
  have hcardU : T2ᶜ.card = 2 * ℓ := card_compl_of_T2 hℓ hT2
  have hch_pos : (0 : ℝ) < (Nat.choose (2 * ℓ - 1) ℓ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2ch : (Nat.choose (2 * ℓ) ℓ : ℝ) = 2 * (Nat.choose (2 * ℓ - 1) ℓ : ℝ) := by
    exact_mod_cast (two_mul_choose_eq_central hℓ).symm
  have hR1 : avgOn T2ᶜ (fun i => Row1 f T2 i) = avgRow f T2 := by
    unfold avgOn Row1 avgRow
    dsimp only
    have hsum1 : (∑ i ∈ T2ᶜ, (∑ a ∈ row1Set ℓ T2 i, f a) / ((row1Set ℓ T2 i).card : ℝ)) =
        (∑ i ∈ T2ᶜ, ∑ a ∈ row1Set ℓ T2 i, f a) / (Nat.choose (2 * ℓ - 1) ℓ : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [card_row1Set hℓ hT2 (Finset.mem_compl.mp hi)]
    have hdbl : (∑ i ∈ T2ᶜ, ∑ a ∈ row1Set ℓ T2 i, f a) =
        (ℓ : ℝ) * ∑ a ∈ T2ᶜ.powersetCard ℓ, f a := by
      simp only [row1Set, Finset.sum_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_powersetCard] at ha
      have hsub : T2ᶜ.filter (fun i => i ∈ a) = a := by
        ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨ha.1 h, h⟩⟩
      rw [← Finset.sum_filter, hsub, Finset.sum_const, ha.2, nsmul_eq_mul]
    unfold avgOn
    rw [hsum1, hdbl, hcardU, Finset.card_powersetCard, hcardU, h2ch]
    push_cast
    field_simp [hch_pos.ne', hℓ_pos.ne']
  have hR0 : avgOn T2ᶜ (fun i => Row0 f T2 i) = avgRow f T2 := by
    have hsum : avgOn T2ᶜ (fun i => Row0 f T2 i) + avgOn T2ᶜ (fun i => Row1 f T2 i) =
        2 * avgRow f T2 := by
      unfold avgOn
      rw [← add_div, ← Finset.sum_add_distrib]
      have hpt : ∀ i ∈ T2ᶜ, Row0 f T2 i + Row1 f T2 i = 2 * avgRow f T2 := fun i hi => by
        linarith [bfps15_eq6_row_sum hℓ f hT2 (Finset.mem_compl.mp hi)]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
      have hU_ne : (T2ᶜ.card : ℝ) ≠ 0 := by rw [hcardU]; positivity
      field_simp [hU_ne]
    linarith
  exact ⟨hR1, hR0⟩

/-- `swapPart` is an involution on `partFinset ℓ` swapping `(Row₀, Row₁)` with `(Col₀, Col₁)`. -/
theorem swapPart_involution {ℓ : Nat} (hℓ : 1 ≤ ℓ) {T : Finset (Fin (nOf ℓ)) × Fin (nOf ℓ)}
    (hT : T ∈ partFinset ℓ) :
    swapPart T ∈ partFinset ℓ ∧ swapPart (swapPart T) = T ∧
    row0Set ℓ (swapPart T).1 (swapPart T).2 = col0Set ℓ T.1 ∧
    row1Set ℓ (swapPart T).1 (swapPart T).2 = col1Set ℓ T.1 T.2 ∧
    col0Set ℓ (swapPart T).1 = row0Set ℓ T.1 T.2 ∧
    col1Set ℓ (swapPart T).1 (swapPart T).2 = row1Set ℓ T.1 T.2 := by
  rw [partFinset, Finset.mem_filter] at hT
  obtain ⟨_, hcard, hi⟩ := hT
  have hcompl_t1 : (t1Of T.1 T.2)ᶜ = insert T.2 T.1 := by
    ext x
    simp only [t1Of, Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
    tauto
  have ht1_swap : t1Of (t1Of T.1 T.2) T.2 = T.1 := by
    unfold t1Of
    rw [show (T.1ᶜ.erase T.2)ᶜ = insert T.2 T.1 from hcompl_t1, Finset.erase_insert hi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [partFinset, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, card_t1Of hℓ hcard hi, Finset.notMem_erase T.2 T.1ᶜ⟩
  · exact Prod.ext ht1_swap rfl
  · simp [swapPart, row0Set, col0Set, ht1_swap]
  · simp [swapPart, row1Set, col1Set, hcompl_t1]
  · rfl
  · have hins : insert T.2 (t1Of T.1 T.2) = T.1ᶜ :=
      Finset.insert_erase (Finset.mem_compl.mpr hi)
    simp [swapPart, col1Set, row1Set, hins]

-- Generic uniform-fiber double-counting average identity.
private theorem avgOn_eq_avgOn_of_uniform_fiber {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (R : α → β → Prop) [DecidableRel R]
    (c₁ c₂ : Nat) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hI : I.Nonempty)
    (hrow : ∀ x ∈ I, (J.filter fun y => R x y).card = c₁)
    (hcol : ∀ y ∈ J, (I.filter fun x => R x y).card = c₂)
    (h : β → ℝ) :
    avgOn I (fun x => avgOn (J.filter fun y => R x y) h) = avgOn J h := by
  have hsum_eq : ∀ g : β → ℝ,
      (∑ x ∈ I, ∑ y ∈ J.filter (fun y => R x y), g y) = (c₂ : ℝ) * ∑ y ∈ J, g y := by
    intro g
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.sum_filter, Finset.sum_const, hcol y hy, nsmul_eq_mul]
  have hcnt : (I.card : ℝ) * (c₁ : ℝ) = (c₂ : ℝ) * (J.card : ℝ) := by
    have h1 := hsum_eq (fun _ => (1 : ℝ))
    have hL : (∑ x ∈ I, ∑ _y ∈ J.filter (fun y => R x y), (1 : ℝ)) = (I.card : ℝ) * (c₁ : ℝ) := by
      have hpt : ∀ x ∈ I, (∑ _y ∈ J.filter (fun y => R x y), (1 : ℝ)) = (c₁ : ℝ) := fun x hx => by
        rw [Finset.sum_const, hrow x hx, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    rw [hL, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hc₁_pos : (0 : ℝ) < (c₁ : ℝ) := Nat.cast_pos.mpr hc₁
  have hc₂_pos : (0 : ℝ) < (c₂ : ℝ) := Nat.cast_pos.mpr hc₂
  have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by nlinarith
  unfold avgOn
  have hL : (∑ x ∈ I, (∑ y ∈ J.filter (fun y => R x y), h y) /
      ((J.filter (fun y => R x y)).card : ℝ)) =
      (∑ x ∈ I, ∑ y ∈ J.filter (fun y => R x y), h y) / (c₁ : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x hx => by rw [hrow x hx]
  rw [hL, hsum_eq h, div_div, mul_comm (c₁ : ℝ), hcnt]
  field_simp [hc₂_pos.ne', hJ_pos.ne']

-- Helper: `partFinset ℓ` is nonempty for `ℓ ≥ 1`.
private theorem partFinset_nonempty {ℓ : Nat} (hℓ : 1 ≤ ℓ) : (partFinset ℓ).Nonempty := by
  have hle : 2 * ℓ - 1 ≤ (Finset.univ : Finset (Fin (nOf ℓ))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; dsimp only [nOf]; omega
  obtain ⟨T2, _, hT2⟩ := Finset.exists_subset_card_eq hle
  have hU_pos : 0 < T2ᶜ.card := by rw [card_compl_of_T2 hℓ hT2]; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hU_pos
  exact ⟨(T2, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT2, Finset.mem_compl.mp hi⟩⟩

/-- **`BFPS15` Eq. (7):** `E[f(a) g(b) | B] = E_T[Row₁(T) * Col₁(T)]`. -/
theorem bfps15_eq7_expect_B {ℓ : Nat} (hℓ : 1 ≤ ℓ) (f g : Finset (Fin (nOf ℓ)) → ℝ) :
    avgOn (Bset ℓ) (fun p => f p.1 * g p.2) =
      avgOn (partFinset ℓ) (fun T => Row1 f T.1 T.2 * Col1 g T.1 T.2) := by
  let R : (Finset (Fin (nOf ℓ)) × Fin (nOf ℓ)) →
      (Finset (Fin (nOf ℓ)) × Finset (Fin (nOf ℓ))) → Prop :=
    fun T p => p.1 ∈ row1Set ℓ T.1 T.2 ∧ p.2 ∈ col1Set ℓ T.1 T.2
  have hfib_row : ∀ T ∈ partFinset ℓ,
      (Bset ℓ).filter (fun p => R T p) = row1Set ℓ T.1 T.2 ×ˢ col1Set ℓ T.1 T.2 := by
    intro T hT
    rw [partFinset, Finset.mem_filter] at hT
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Bset, R, row1Set, col1Set,
      Finset.mem_powersetCard, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ha, hb⟩; exact ⟨ha, hb⟩
    · rintro ⟨⟨⟨ha_sub, ha_c⟩, hi_a⟩, ⟨⟨hb_sub, hb_c⟩, hi_b⟩⟩
      refine ⟨⟨ha_c, hb_c, ?_⟩, ⟨⟨ha_sub, ha_c⟩, hi_a⟩, ⟨⟨hb_sub, hb_c⟩, hi_b⟩⟩
      have hinter : a ∩ b = {T.2} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxa, hxb⟩
          have hx1 := Finset.mem_compl.mp (ha_sub hxa)
          have hx2 := Finset.mem_insert.mp (hb_sub hxb)
          rcases hx2 with rfl | hxT2
          · rfl
          · exact absurd hxT2 hx1
        · rintro rfl; exact ⟨hi_a, hi_b⟩
      rw [hinter, Finset.card_singleton]
  have hrow_card : ∀ T ∈ partFinset ℓ,
      ((Bset ℓ).filter fun p => R T p).card = Nat.choose (2 * ℓ - 1) ℓ * Nat.choose (2 * ℓ - 1) ℓ := by
    intro T hT
    rw [hfib_row T hT, Finset.card_product]
    rw [partFinset, Finset.mem_filter] at hT
    rw [card_row1Set hℓ hT.2.1 hT.2.2, card_col1Set hℓ hT.2.1 hT.2.2]
  have hcol_card : ∀ p ∈ Bset ℓ,
      ((partFinset ℓ).filter fun T => R T p).card = Nat.choose (2 * ℓ) ℓ := by
    intro ⟨a, b⟩ hp
    rw [Bset, Finset.mem_filter] at hp
    obtain ⟨_, ha_c, hb_c, hinter_c⟩ := hp
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hinter_c
    have hi₀_a : i₀ ∈ a := (Finset.mem_inter.mp (hi₀_eq.symm ▸ Finset.mem_singleton_self i₀)).1
    have hi₀_b : i₀ ∈ b := (Finset.mem_inter.mp (hi₀_eq.symm ▸ Finset.mem_singleton_self i₀)).2
    have hcomp_card : (a ∪ b)ᶜ.card = 2 * ℓ := by
      have hunion : (a ∪ b).card = 2 * ℓ - 1 := by
        have h := Finset.card_union_add_card_inter a b
        rw [ha_c, hb_c, hinter_c] at h; omega
      rw [Finset.card_compl, Fintype.card_fin, hunion]; dsimp only [nOf]; omega
    rw [← hcomp_card, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun T _ => T.1 \ b) ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter, partFinset, Finset.mem_filter] at hT
      obtain ⟨⟨_, hT2c, hiT2⟩, ha1, hb1⟩ := hT
      rw [row1Set, Finset.mem_filter, Finset.mem_powersetCard] at ha1
      rw [col1Set, Finset.mem_filter, Finset.mem_powersetCard] at hb1
      have hTeq : T.2 = i₀ := by
        have hmem : T.2 ∈ a ∩ b := Finset.mem_inter.mpr ⟨ha1.2, hb1.2⟩
        rw [hi₀_eq, Finset.mem_singleton] at hmem; exact hmem
      subst hTeq
      have hbe_sub : b.erase T.2 ⊆ T.1 := fun x hx => by
        have hx1 := Finset.mem_insert.mp (hb1.1.1 (Finset.mem_erase.mp hx).2)
        exact hx1.resolve_left (Finset.mem_erase.mp hx).1
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [Finset.mem_sdiff] at hx
        rw [Finset.mem_compl, Finset.mem_union]
        rintro (hxa | hxb)
        · exact (Finset.mem_compl.mp (ha1.1.1 hxa)) hx.1
        · exact hx.2 hxb
      · have hinter2 : T.1 ∩ b = b.erase T.2 := by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨hxT, hxb⟩; exact ⟨fun h => hiT2 (h ▸ hxT), hxb⟩
          · rintro ⟨hne, hxb⟩; exact ⟨hbe_sub (Finset.mem_erase.mpr ⟨hne, hxb⟩), hxb⟩
        have hsdiff := Finset.card_sdiff_add_card_inter T.1 b
        rw [hinter2, Finset.card_erase_of_mem hi₀_b, hT2c, hb_c] at hsdiff
        omega
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_filter, partFinset, Finset.mem_filter] at hT₁ hT₂
      have h1i : T₁.2 = i₀ := Finset.mem_singleton.mp (hi₀_eq ▸ Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hT₁.2.1).2, (Finset.mem_filter.mp hT₁.2.2).2⟩)
      have h2i : T₂.2 = i₀ := Finset.mem_singleton.mp (hi₀_eq ▸ Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hT₂.2.1).2, (Finset.mem_filter.mp hT₂.2.2).2⟩)
      have h1eq : T₁.1 = (T₁.1 \ b) ∪ b.erase i₀ := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
        have hbsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₁.2.2).1).1
        constructor
        · intro hx
          by_cases hxb : x ∈ b
          · right; exact ⟨fun h => hT₁.1.2.2 (h1i.symm ▸ h ▸ hx), hxb⟩
          · left; exact ⟨hx, hxb⟩
        · rintro (⟨hx, _⟩ | ⟨hne, hxb⟩)
          · exact hx
          · exact (Finset.mem_insert.mp (hbsub hxb)).resolve_left (h1i.symm ▸ hne)
      have h2eq : T₂.1 = (T₂.1 \ b) ∪ b.erase i₀ := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
        have hbsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₂.2.2).1).1
        constructor
        · intro hx
          by_cases hxb : x ∈ b
          · right; exact ⟨fun h => hT₂.1.2.2 (h2i.symm ▸ h ▸ hx), hxb⟩
          · left; exact ⟨hx, hxb⟩
        · rintro (⟨hx, _⟩ | ⟨hne, hxb⟩)
          · exact hx
          · exact (Finset.mem_insert.mp (hbsub hxb)).resolve_left (h2i.symm ▸ hne)
      exact Prod.ext (by rw [h1eq, h2eq, heq]) (h1i.trans h2i.symm)
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      let T2 := S ∪ b.erase i₀
      have hdisj : Disjoint S (b.erase i₀) := Finset.disjoint_left.mpr fun x hxS hxb =>
        (Finset.mem_compl.mp (hS.1 hxS)) (Finset.mem_union_right a (Finset.mem_erase.mp hxb).2)
      have hT2c : T2.card = 2 * ℓ - 1 := by
        rw [Finset.card_union_of_disjoint hdisj, hS.2, Finset.card_erase_of_mem hi₀_b, hb_c]; omega
      have hi₀_nT2 : i₀ ∉ T2 := by
        simp only [T2, Finset.mem_union, Finset.notMem_erase, or_false]
        intro h; exact (Finset.mem_compl.mp (hS.1 h)) (Finset.mem_union_left b hi₀_a)
      refine ⟨(T2, i₀), ?_, ?_⟩
      · rw [Finset.mem_filter, partFinset, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, hT2c, hi₀_nT2⟩, ?_, ?_⟩
        · rw [row1Set, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨fun x hxa => Finset.mem_compl.mpr ?_, ha_c⟩, hi₀_a⟩
          simp only [T2, Finset.mem_union, Finset.mem_erase]
          rintro (hxS | ⟨hne, hxb⟩)
          · exact (Finset.mem_compl.mp (hS.1 hxS)) (Finset.mem_union_left b hxa)
          · have hmem : x ∈ a ∩ b := Finset.mem_inter.mpr ⟨hxa, hxb⟩
            rw [hi₀_eq, Finset.mem_singleton] at hmem; exact hne hmem
        · rw [col1Set, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨fun x hxb => ?_, hb_c⟩, hi₀_b⟩
          by_cases hxi : x = i₀
          · exact hxi ▸ Finset.mem_insert_self i₀ T2
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right S (Finset.mem_erase.mpr ⟨hxi, hxb⟩))
      · ext x
        simp only [T2, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro ⟨hxS | ⟨_, hxb⟩, hnxb⟩
          · exact hxS
          · exact absurd hxb hnxb
        · intro hxS
          exact ⟨Or.inl hxS, fun hxb => (Finset.mem_compl.mp (hS.1 hxS)) (Finset.mem_union_right a hxb)⟩
  have hmain := avgOn_eq_avgOn_of_uniform_fiber (partFinset ℓ) (Bset ℓ) R
    (Nat.choose (2 * ℓ - 1) ℓ * Nat.choose (2 * ℓ - 1) ℓ) (Nat.choose (2 * ℓ) ℓ)
    (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
    (Nat.choose_pos (by omega)) (partFinset_nonempty hℓ) hrow_card hcol_card
    (fun p => f p.1 * g p.2)
  rw [← hmain]
  unfold avgOn
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  dsimp only
  rw [hfib_row T hT]
  unfold Row1 Col1 avgOn
  rw [Finset.sum_product, Finset.card_product, Nat.cast_mul]
  have hmul : (∑ x ∈ row1Set ℓ T.1 T.2, ∑ y ∈ col1Set ℓ T.1 T.2, f x * g y) =
      (∑ x ∈ row1Set ℓ T.1 T.2, f x) * (∑ y ∈ col1Set ℓ T.1 T.2, g y) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [hmul, mul_div_mul_comm]

/-- **`BFPS15` Eq. (10):** `E[f(a) g(b) | A] = E_T[Row₀(T) * Col₀(T)]`. -/
theorem bfps15_eq10_expect_A {ℓ : Nat} (hℓ : 1 ≤ ℓ) (f g : Finset (Fin (nOf ℓ)) → ℝ) :
    avgOn (Aset ℓ) (fun p => f p.1 * g p.2) =
      avgOn (partFinset ℓ) (fun T => Row0 f T.1 T.2 * Col0 g T.1) := by
  let R : (Finset (Fin (nOf ℓ)) × Fin (nOf ℓ)) →
      (Finset (Fin (nOf ℓ)) × Finset (Fin (nOf ℓ))) → Prop :=
    fun T p => p.1 ∈ row0Set ℓ T.1 T.2 ∧ p.2 ∈ col0Set ℓ T.1
  have hfib_row : ∀ T ∈ partFinset ℓ,
      (Aset ℓ).filter (fun p => R T p) = row0Set ℓ T.1 T.2 ×ˢ col0Set ℓ T.1 := by
    intro T hT
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Aset, R, row0Set, col0Set, t1Of,
      Finset.mem_powersetCard, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ha, hb⟩; exact ⟨ha, hb⟩
    · rintro ⟨⟨ha_sub, ha_c⟩, ⟨hb_sub, hb_c⟩⟩
      refine ⟨⟨ha_c, hb_c, Finset.disjoint_left.mpr fun x hxa hxb => ?_⟩,
        ⟨ha_sub, ha_c⟩, ⟨hb_sub, hb_c⟩⟩
      exact (Finset.mem_compl.mp (Finset.mem_erase.mp (ha_sub hxa)).2) (hb_sub hxb)
  have hrow_card : ∀ T ∈ partFinset ℓ,
      ((Aset ℓ).filter fun p => R T p).card = Nat.choose (2 * ℓ - 1) ℓ * Nat.choose (2 * ℓ - 1) ℓ := by
    intro T hT
    rw [hfib_row T hT, Finset.card_product]
    rw [partFinset, Finset.mem_filter] at hT
    rw [card_row0Set hℓ hT.2.1 hT.2.2, card_col0Set hT.2.1]
  have hcol_card : ∀ p ∈ Aset ℓ,
      ((partFinset ℓ).filter fun T => R T p).card =
        (2 * ℓ - 1) * Nat.choose (2 * ℓ - 2) (ℓ - 1) := by
    intro ⟨a, b⟩ hp
    rw [Aset, Finset.mem_filter] at hp
    obtain ⟨_, ha_c, hb_c, hdisj_ab⟩ := hp
    have hcomp_card : (a ∪ b)ᶜ.card = 2 * ℓ - 1 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj_ab, ha_c, hb_c]
      dsimp only [nOf]; omega
    let dom := (a ∪ b)ᶜ.sigma fun i => ((a ∪ b)ᶜ.erase i).powersetCard (ℓ - 1)
    have hdom_card : dom.card = (2 * ℓ - 1) * Nat.choose (2 * ℓ - 2) (ℓ - 1) := by
      rw [Finset.card_sigma]
      have hpt : ∀ i ∈ (a ∪ b)ᶜ, (((a ∪ b)ᶜ.erase i).powersetCard (ℓ - 1)).card =
          Nat.choose (2 * ℓ - 2) (ℓ - 1) := fun i hi => by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem hi, hcomp_card]
        congr 1
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, hcomp_card, smul_eq_mul]
    rw [← hdom_card]
    refine Finset.card_bij (fun T _ => ⟨T.2, T.1 \ b⟩) ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter, partFinset, Finset.mem_filter] at hT
      obtain ⟨⟨_, hT2c, hiT2⟩, ha0, hb0⟩ := hT
      rw [row0Set, t1Of, Finset.mem_powersetCard] at ha0
      rw [col0Set, Finset.mem_powersetCard] at hb0
      have hi_comp : T.2 ∈ (a ∪ b)ᶜ := by
        rw [Finset.mem_compl, Finset.mem_union]
        rintro (hia | hib)
        · exact (Finset.mem_erase.mp (ha0.1 hia)).1 rfl
        · exact hiT2 (hb0.1 hib)
      rw [Finset.mem_sigma, Finset.mem_powersetCard]
      refine ⟨hi_comp, fun x hx => ?_, ?_⟩
      · rw [Finset.mem_sdiff] at hx
        refine Finset.mem_erase.mpr ⟨fun h => hiT2 (by dsimp only at h; rw [← h]; exact hx.1),
          Finset.mem_compl.mpr fun h => ?_⟩
        rcases Finset.mem_union.mp h with hxa | hxb
        · exact (Finset.mem_compl.mp (Finset.mem_erase.mp (ha0.1 hxa)).2) hx.1
        · exact hx.2 hxb
      · dsimp only
        have hsdiff : (T.1 \ b).card + b.card = T.1.card := by
          convert Finset.card_sdiff_add_card_eq_card hb0.1
        rw [hT2c, hb_c] at hsdiff; omega
    · intro T₁ hT₁ T₂ hT₂ heq
      have hi_eq : T₁.2 = T₂.2 := congrArg Sigma.fst heq
      have hs_eq : T₁.1 \ b = T₂.1 \ b := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      rw [Finset.mem_filter] at hT₁ hT₂
      have hb1 : b ⊆ T₁.1 := (Finset.mem_powersetCard.mp hT₁.2.2).1
      have hb2 : b ⊆ T₂.1 := (Finset.mem_powersetCard.mp hT₂.2.2).1
      exact Prod.ext (by rw [← Finset.sdiff_union_of_subset hb1, ← Finset.sdiff_union_of_subset hb2, hs_eq]) hi_eq
    · intro ⟨i, S⟩ hS
      rw [Finset.mem_sigma, Finset.mem_powersetCard] at hS
      obtain ⟨hi_comp, hSsub, hSc⟩ := hS
      have hdisj_Sb : Disjoint S b := Finset.disjoint_left.mpr fun x hxS hxb =>
        (Finset.mem_compl.mp (Finset.mem_erase.mp (hSsub hxS)).2) (Finset.mem_union_right a hxb)
      let T2 := S ∪ b
      have hT2c : T2.card = 2 * ℓ - 1 := by
        rw [Finset.card_union_of_disjoint hdisj_Sb, hSc, hb_c]; omega
      have hi_nT2 : i ∉ T2 := by
        simp only [T2, Finset.mem_union]
        rintro (hiS | hib)
        · exact (Finset.mem_erase.mp (hSsub hiS)).1 rfl
        · exact (Finset.mem_compl.mp hi_comp) (Finset.mem_union_right a hib)
      refine ⟨(T2, i), ?_, ?_⟩
      · rw [Finset.mem_filter, partFinset, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, hT2c, hi_nT2⟩, ?_, ?_⟩
        · rw [row0Set, t1Of, Finset.mem_powersetCard]
          refine ⟨fun x hxa => Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_compl.mp hi_comp)
              (Finset.mem_union_left b (by dsimp only at h; rw [← h]; exact hxa)),
             Finset.mem_compl.mpr ?_⟩, ha_c⟩
          simp only [T2, Finset.mem_union]
          rintro (hxS | hxb)
          · exact (Finset.mem_compl.mp (Finset.mem_erase.mp (hSsub hxS)).2) (Finset.mem_union_left b hxa)
          · exact Finset.disjoint_left.mp hdisj_ab hxa hxb
        · rw [col0Set, Finset.mem_powersetCard]
          exact ⟨Finset.subset_union_right, hb_c⟩
      · refine Sigma.ext rfl (heq_of_eq ?_)
        exact Finset.union_sdiff_cancel_right hdisj_Sb
  have hmain := avgOn_eq_avgOn_of_uniform_fiber (partFinset ℓ) (Aset ℓ) R
    (Nat.choose (2 * ℓ - 1) ℓ * Nat.choose (2 * ℓ - 1) ℓ)
    ((2 * ℓ - 1) * Nat.choose (2 * ℓ - 2) (ℓ - 1))
    (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
    (Nat.mul_pos (by omega) (Nat.choose_pos (by omega)))
    (partFinset_nonempty hℓ) hrow_card hcol_card (fun p => f p.1 * g p.2)
  rw [← hmain]
  unfold avgOn
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  dsimp only
  rw [hfib_row T hT]
  unfold Row0 Col0 avgOn
  rw [Finset.sum_product, Finset.card_product, Nat.cast_mul]
  have hmul : (∑ x ∈ row0Set ℓ T.1 T.2, ∑ y ∈ col0Set ℓ T.1, f x * g y) =
      (∑ x ∈ row0Set ℓ T.1 T.2, f x) * (∑ y ∈ col0Set ℓ T.1, g y) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [hmul, mul_div_mul_comm]

/-- **`BFPS15` Eq. (11) (Step 2 Rectangle Difference Estimate):**
For any nonnegative reals `r₀, r₁, c₀, c₁ ≥ 0`, `r₀ c₀ - r₁ c₁ ≤ r₀ |c₀ - c₁| + |r₀ - r₁| c₀`. -/
theorem bfps15_eq11_rect_diff {r₀ r₁ c₀ c₁ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) :
    r₀ * c₀ - r₁ * c₁ ≤ r₀ * |c₀ - c₁| + |r₀ - r₁| * c₀ := by
  rcases le_total r₀ r₁ with hr | hr <;> rcases le_total c₀ c₁ with hc | hc
  · have h1 : r₀ * c₀ ≤ r₁ * c₁ := mul_le_mul hr hc hc₀ hr₁
    have h2 : 0 ≤ r₀ * |c₀ - c₁| + |r₀ - r₁| * c₀ := by positivity
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hc)]
    have h1 : 0 ≤ |r₀ - r₁| * c₀ := by positivity
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    have h1 : 0 ≤ r₀ * |c₀ - c₁| := by positivity
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hr), abs_of_nonneg (sub_nonneg.mpr hc)]
    nlinarith

end PartitionAndDoubleCounting

/-! ## Section 3: Steps 3–4 & Repaired High-Error Razborov `Lemma 4` (`[BFPS15-E3, P2-E3b]`) -/

section Lemma4HighErrorRazborov

-- Helper: fiber sum over `partFinset ℓ` splits as `∑ T2 ∈ T2Set ℓ, ∑ i ∈ T2ᶜ, ...`.
private theorem sum_partFinset_eq_fiber {ℓ : Nat}
    (h : Finset (Fin (nOf ℓ)) × Fin (nOf ℓ) → ℝ) :
    (∑ T ∈ partFinset ℓ, h T) = ∑ T2 ∈ T2Set ℓ, ∑ i ∈ T2ᶜ, h (T2, i) := by
  have hsig : (∑ T2 ∈ T2Set ℓ, ∑ i ∈ T2ᶜ, h (T2, i)) =
      ∑ p ∈ (T2Set ℓ).sigma (fun T2 => T2ᶜ), h (p.1, p.2) :=
    Finset.sum_sigma' (T2Set ℓ) (fun T2 => T2ᶜ) (fun T2 i => h (T2, i))
  rw [hsig]
  refine Finset.sum_bij (fun T _ => ⟨T.1, T.2⟩) ?_ ?_ ?_ ?_
  · intro T hT
    rw [partFinset, Finset.mem_filter] at hT
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT.2.1⟩,
      Finset.mem_compl.mpr hT.2.2⟩
  · intro T₁ _ T₂ _ heq
    exact Prod.ext (congrArg Sigma.fst heq) (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  · intro ⟨T2, i⟩ hmem
    rw [Finset.mem_sigma, T2Set, Finset.mem_powersetCard, Finset.mem_compl] at hmem
    exact ⟨(T2, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1.2, hmem.2⟩, rfl⟩
  · intro _ _; rfl

-- Helper: `rowBig` predicate for fixed `T2` and parameter `δ`.
private def rowBigPred {ℓ : Nat} (f : Finset (Fin (nOf ℓ)) → ℝ) (δ : ℝ)
    (T2 : Finset (Fin (nOf ℓ))) : Prop :=
  ∃ Mf : ℝ, (∀ a ∈ T2ᶜ.powersetCard ℓ, f a ≤ Mf) ∧
    (2 : ℝ) ^ (-δ * (ℓ : ℝ) - 1) * Mf < avgRow f T2

-- Helper: Step 3 local bound on a single `row-big` block `T2`.
private theorem step3_local_rowBig {ℓ : Nat} (hℓ : 1 ≤ ℓ)
    {f : Finset (Fin (nOf ℓ)) → ℝ} (hf : ∀ a, 0 ≤ f a)
    {ε : ℝ} (hε0 : 0 < ε) {T2 : Finset (Fin (nOf ℓ))} (hT2 : T2.card = 2 * ℓ - 1)
    (hbig : rowBigPred f (ε ^ 2 / (16 * Real.log 2) -
      Real.logb 2 (2 * (2 * (ℓ : ℝ) + 1)) / (ℓ : ℝ)) T2) :
    (∑ i ∈ T2ᶜ, |Row0 f T2 i - Row1 f T2 i|) ≤ (ε / 2) * (∑ i ∈ T2ᶜ, Row0 f T2 i) := by
  let Cℓ : ℝ := Real.logb 2 (2 * (2 * (ℓ : ℝ) + 1))
  let δ : ℝ := ε ^ 2 / (16 * Real.log 2) - Cℓ / (ℓ : ℝ)
  rcases hbig with ⟨Mf, hMf_ub, hMf_lt⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcardU : T2ᶜ.card = 2 * ℓ := card_compl_of_T2 hℓ hT2
  have hch_pos : (0 : ℝ) < (Nat.choose (2 * ℓ) ℓ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hMf_nn : 0 ≤ Mf := by
    have hne : (T2ᶜ.powersetCard ℓ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, hcardU]; exact Nat.choose_pos (by omega)
    obtain ⟨a₀, ha₀⟩ := hne
    exact le_trans (hf a₀) (hMf_ub a₀ ha₀)
  have havg_pos : 0 < avgRow f T2 :=
    lt_of_le_of_lt (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hMf_nn) hMf_lt
  have hsumf_pos : 0 < ∑ a ∈ T2ᶜ.powersetCard ℓ, f a := by
    unfold avgRow avgOn at havg_pos
    rw [Finset.card_powersetCard, hcardU] at havg_pos
    exact (div_pos_iff_of_pos_right hch_pos).mp havg_pos
  -- Build equivalence `eU : Fin (2 * ℓ) ≃ {u // u ∈ T2ᶜ}` and distribution `Ps` on `Fin (2ℓ) → Bool`.
  let eU : Fin (2 * ℓ) ≃ {u : Fin (nOf ℓ) // u ∈ T2ᶜ} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcardU)).symm
  let setOfVec : (Fin (2 * ℓ) → Bool) → Finset (Fin (nOf ℓ)) := fun x =>
    (Finset.univ.filter fun k : Fin (2 * ℓ) => x k = true).map
      ⟨fun k => (eU k).1, fun k₁ k₂ heq => eU.injective (Subtype.ext heq)⟩
  have hset_sub : ∀ x, setOfVec x ⊆ T2ᶜ := fun x u hu => by
    rw [Finset.mem_map] at hu; rcases hu with ⟨k, _, rfl⟩; exact (eU k).2
  have hset_bij : ∀ a ∈ T2ᶜ.powersetCard ℓ,
      ∃! x : Fin (2 * ℓ) → Bool, setOfVec x = a := by
    intro a ha
    rw [Finset.mem_powersetCard] at ha
    let x₀ : Fin (2 * ℓ) → Bool := fun k => decide ((eU k).1 ∈ a)
    refine ⟨x₀, ?_, fun x hx => ?_⟩
    · ext u; simp only [setOfVec, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        x₀, decide_eq_true_eq]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hua
        refine ⟨eU.symm ⟨u, ha.1 hua⟩, ?_, ?_⟩
        · rw [eU.apply_symm_apply]; exact hua
        · exact congrArg Subtype.val (eU.apply_symm_apply ⟨u, ha.1 hua⟩)
    · funext k
      have hmem : (eU k).1 ∈ setOfVec x ↔ x k = true := by
        simp only [setOfVec, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k', hk', heq⟩
          have : k' = k := eU.injective (Subtype.ext heq)
          exact this ▸ hk'
        · intro hk; exact ⟨k, hk, rfl⟩
      rw [hx] at hmem
      dsimp only [x₀]
      by_cases hka : (eU k).1 ∈ a
      · simp only [hka, decide_true]; exact hmem.mp hka
      · simp only [hka, decide_false]
        cases hxk : x k
        · rfl
        · exact absurd (hmem.mpr hxk) hka
  let Ssum : ℝ := ∑ a ∈ T2ᶜ.powersetCard ℓ, f a
  let Ps : ProbDist (Fin (2 * ℓ) → Bool) :=
    { p := fun x => if (setOfVec x).card = ℓ then f (setOfVec x) / Ssum else 0
      nonneg := fun x => by split_ifs; exact div_nonneg (hf _) hsumf_pos.le; exact le_rfl
      sum_one := by
        rw [← Finset.sum_filter]
        have hsum_eq : (∑ x ∈ Finset.univ.filter (fun x : Fin (2 * ℓ) → Bool => (setOfVec x).card = ℓ),
            f (setOfVec x) / Ssum) = ∑ a ∈ T2ᶜ.powersetCard ℓ, f a / Ssum := by
          refine Finset.sum_bij (fun x _ => setOfVec x) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro x hx
            exact Finset.mem_powersetCard.mpr ⟨hset_sub x, (Finset.mem_filter.mp hx).2⟩
          · intro x₁ hx₁ x₂ hx₂ heq
            have hmem : setOfVec x₁ ∈ T2ᶜ.powersetCard ℓ :=
              Finset.mem_powersetCard.mpr ⟨hset_sub x₁, (Finset.mem_filter.mp hx₁).2⟩
            obtain ⟨_, _, huniq⟩ := hset_bij _ hmem
            exact (huniq x₁ rfl).trans (huniq x₂ heq.symm).symm
          · intro a ha
            obtain ⟨x, hx, _⟩ := hset_bij a ha
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hx.symm ▸ (Finset.mem_powersetCard.mp ha).2⟩, hx⟩
        rw [hsum_eq, ← Finset.sum_div, div_self hsumf_pos.ne'] }
  -- Flatness lower bound on `entropy2 Ps`.
  have hB_pos : 0 < (2 : ℝ) ^ (δ * (ℓ : ℝ) + 1) / (Nat.choose (2 * ℓ) ℓ : ℝ) := by positivity
  have hflat : ∀ x, 0 < Ps.p x →
      Ps.p x ≤ (2 : ℝ) ^ (δ * (ℓ : ℝ) + 1) / (Nat.choose (2 * ℓ) ℓ : ℝ) := by
    intro x hx
    dsimp only [Ps] at hx ⊢
    split_ifs with hcard
    · have ha_mem : setOfVec x ∈ T2ᶜ.powersetCard ℓ :=
        Finset.mem_powersetCard.mpr ⟨hset_sub x, hcard⟩
      have hMf_pos : 0 < Mf := by
        have hfx_pos : 0 < f (setOfVec x) := (div_pos_iff_of_pos_right hsumf_pos).mp (by simpa [hcard] using hx)
        exact lt_of_lt_of_le hfx_pos (hMf_ub _ ha_mem)
      have hS_eq : Ssum = (Nat.choose (2 * ℓ) ℓ : ℝ) * avgRow f T2 := by
        dsimp only [Ssum]
        unfold avgRow avgOn
        rw [Finset.card_powersetCard, hcardU]
        field_simp [hch_pos.ne']
      rw [hS_eq]
      have hpow_inv : (2 : ℝ) ^ (δ * (ℓ : ℝ) + 1) * (2 : ℝ) ^ (-δ * (ℓ : ℝ) - 1) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have : δ * (ℓ : ℝ) + 1 + (-δ * (ℓ : ℝ) - 1) = 0 := by ring
        rw [this, Real.rpow_zero]
      rw [div_le_div_iff₀ (mul_pos hch_pos havg_pos) hch_pos]
      have hpow_nn : 0 ≤ (2 : ℝ) ^ (δ * (ℓ : ℝ) + 1) := Real.rpow_nonneg (by norm_num) _
      calc f (setOfVec x) * (Nat.choose (2 * ℓ) ℓ : ℝ)
          ≤ Mf * (Nat.choose (2 * ℓ) ℓ : ℝ) := mul_le_mul_of_nonneg_right (hMf_ub _ ha_mem) hch_pos.le
        _ = (2 : ℝ) ^ (δ * (ℓ : ℝ) + 1) * ((2 : ℝ) ^ (-δ * (ℓ : ℝ) - 1) * Mf) *
              (Nat.choose (2 * ℓ) ℓ : ℝ) := by rw [← mul_assoc, hpow_inv, one_mul]
        _ ≤ (2 : ℝ) ^ (δ * (ℓ : ℝ) + 1) * (avgRow f T2) * (Nat.choose (2 * ℓ) ℓ : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMf_lt.le hpow_nn) hch_pos.le
        _ = (2 : ℝ) ^ (δ * (ℓ : ℝ) + 1) * ((Nat.choose (2 * ℓ) ℓ : ℝ) * avgRow f T2) := by ring
    · simp [hcard] at hx
  have hent_lb : (2 : ℝ) * (ℓ : ℝ) - (δ * (ℓ : ℝ) + Cℓ) ≤ entropy2 Ps := by
    have h1 := entropy2_ge_of_pointwise_le Ps hB_pos hflat
    have hlogB : Real.logb 2 ((2 : ℝ) ^ (δ * (ℓ : ℝ) + 1) / (Nat.choose (2 * ℓ) ℓ : ℝ)) =
        (δ * (ℓ : ℝ) + 1) - Real.logb 2 (Nat.choose (2 * ℓ) ℓ : ℝ) := by
      rw [Real.logb_div (Real.rpow_pos_of_pos (by norm_num) _).ne' hch_pos.ne',
        Real.logb_rpow (by norm_num) (by norm_num)]
    have hCℓ_eq : Cℓ = 1 + Real.logb 2 (2 * (ℓ : ℝ) + 1) := by
      dsimp only [Cℓ]
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
    have hcb := logb2_central_binom_ge ℓ
    linarith
  -- Identify coordinate marginals `λ_k = Row1 / (2 * avgRow)`.
  let lam : Fin (2 * ℓ) → ℝ := fun k => ∑ x : Fin (2 * ℓ) → Bool, if x k = true then Ps.p x else 0
  have hlam_eq : ∀ k : Fin (2 * ℓ), lam k = Row1 f T2 (eU k).1 / (2 * avgRow f T2) := by
    intro k
    dsimp only [lam, Ps]
    have hsum_filt : (∑ x : Fin (2 * ℓ) → Bool,
        if x k = true then (if (setOfVec x).card = ℓ then f (setOfVec x) / Ssum else 0) else 0) =
        ∑ a ∈ row1Set ℓ T2 (eU k).1, f a / Ssum := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun x : Fin (2 * ℓ) → Bool => x k = true) =
          Finset.univ.filter (fun x : Fin (2 * ℓ) → Bool => x k = true) := rfl
      have hrew : (∑ x ∈ Finset.univ.filter (fun x : Fin (2 * ℓ) → Bool => x k = true),
          if (setOfVec x).card = ℓ then f (setOfVec x) / Ssum else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * ℓ) → Bool => x k = true ∧ (setOfVec x).card = ℓ),
            f (setOfVec x) / Ssum := by
        rw [← Finset.sum_filter, Finset.filter_filter]
      rw [hrew]
      refine Finset.sum_bij (fun x _ => setOfVec x) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [row1Set, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨hset_sub x, hx.2.2⟩, ?_⟩
        simp only [setOfVec, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨k, hx.2.1, rfl⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_filter] at hx₁ hx₂
        have hmem : setOfVec x₁ ∈ T2ᶜ.powersetCard ℓ :=
          Finset.mem_powersetCard.mpr ⟨hset_sub x₁, hx₁.2.2⟩
        obtain ⟨_, _, huniq⟩ := hset_bij _ hmem
        exact (huniq x₁ rfl).trans (huniq x₂ heq.symm).symm
      · intro a ha
        rw [row1Set, Finset.mem_filter] at ha
        obtain ⟨x, hx, _⟩ := hset_bij a ha.1
        have hxk : x k = true := by
          have hmem := ha.2
          rw [← hx] at hmem
          simp only [setOfVec, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨k', hk', heq⟩
          exact (eU.injective (Subtype.ext heq)) ▸ hk'
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk,
          hx.symm ▸ (Finset.mem_powersetCard.mp ha.1).2⟩, hx⟩
    rw [hsum_filt, ← Finset.sum_div]
    unfold Row1 avgRow avgOn
    rw [card_row1Set hℓ hT2 (Finset.mem_compl.mp (eU k).2), Finset.card_powersetCard, hcardU]
    have h2ch : (Nat.choose (2 * ℓ) ℓ : ℝ) = 2 * (Nat.choose (2 * ℓ - 1) ℓ : ℝ) := by
      exact_mod_cast (two_mul_choose_eq_central hℓ).symm
    have hch1_ne : (Nat.choose (2 * ℓ - 1) ℓ : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
    dsimp only [Ssum]
    rw [h2ch]
    field_simp [hch1_ne, hsumf_pos.ne']
  have hlam_bounds : ∀ k : Fin (2 * ℓ), 0 ≤ lam k ∧ lam k ≤ 1 := fun k => by
    constructor
    · exact Finset.sum_nonneg fun x _ => by split_ifs; exact Ps.nonneg x; exact le_rfl
    · calc lam k ≤ ∑ x : Fin (2 * ℓ) → Bool, Ps.p x :=
            Finset.sum_le_sum fun x _ => by split_ifs; exact le_rfl; exact Ps.nonneg x
        _ = 1 := Ps.sum_one
  -- Apply coordinate subadditivity + `CCK10` binary Pinsker + Cauchy–Schwarz.
  have hent_ub : entropy2 Ps ≤ ∑ k : Fin (2 * ℓ), binaryEntropy (lam k) :=
    entropy2_bits_le_sum_binaryEntropy Ps
  have hsum_one_sub : ∑ k : Fin (2 * ℓ), (1 - binaryEntropy (lam k)) ≤ δ * (ℓ : ℝ) + Cℓ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    linarith
  have hsq_sum : (∑ k : Fin (2 * ℓ), |1 - 2 * lam k|) ^ 2 ≤
      (2 * (ℓ : ℝ)) * (2 * Real.log 2) * (δ * (ℓ : ℝ) + Cℓ) := by
    have hcs := sq_sum_le_card_mul_sum_sq (fun k : Fin (2 * ℓ) => |1 - 2 * lam k|)
    have hpinsk_sum : (∑ k : Fin (2 * ℓ), |1 - 2 * lam k| ^ 2) ≤
        (2 * Real.log 2) * (δ * (ℓ : ℝ) + Cℓ) := by
      calc ∑ k : Fin (2 * ℓ), |1 - 2 * lam k| ^ 2
          = ∑ k : Fin (2 * ℓ), (1 - 2 * lam k) ^ 2 := by
            exact Finset.sum_congr rfl fun k _ => sq_abs _
        _ ≤ ∑ k : Fin (2 * ℓ), (2 * Real.log 2) * (1 - binaryEntropy (lam k)) :=
            Finset.sum_le_sum fun k _ =>
              one_sub_binaryEntropy_ge_sq_div_two_ln2 (hlam_bounds k).1 (hlam_bounds k).2
        _ = (2 * Real.log 2) * ∑ k : Fin (2 * ℓ), (1 - binaryEntropy (lam k)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * Real.log 2) * (δ * (ℓ : ℝ) + Cℓ) :=
            mul_le_mul_of_nonneg_left hsum_one_sub (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hpinsk_sum (by positivity : (0 : ℝ) ≤ (2 * ℓ : Nat))
    push_cast at hcs hmul ⊢
    linarith
  have hδ_id : (2 * (ℓ : ℝ)) * (2 * Real.log 2) * (δ * (ℓ : ℝ) + Cℓ) =
      ((ε / 2) * (ℓ : ℝ)) ^ 2 := by
    dsimp only [δ]
    field_simp [hℓ_pos.ne', hln2_pos.ne']
    ring
  rw [hδ_id] at hsq_sum
  have hsum_abs_le : (∑ k : Fin (2 * ℓ), |1 - 2 * lam k|) ≤ (ε / 2) * (ℓ : ℝ) := by
    nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => abs_nonneg (1 - 2 * lam k),
      mul_nonneg (by linarith : 0 ≤ ε / 2) hℓ_pos.le]
  -- Translate back to `|Row0 - Row1| = 2 * avgRow * |1 - 2 * lam|` and sum over `T2ᶜ`.
  have hrew_lhs : (∑ i ∈ T2ᶜ, |Row0 f T2 i - Row1 f T2 i|) =
      2 * avgRow f T2 * ∑ k : Fin (2 * ℓ), |1 - 2 * lam k| := by
    rw [Finset.mul_sum]
    have hbij : (∑ i ∈ T2ᶜ, |Row0 f T2 i - Row1 f T2 i|) =
        ∑ k : Fin (2 * ℓ), |Row0 f T2 (eU k).1 - Row1 f T2 (eU k).1| := by
      symm
      refine Finset.sum_bij (fun k _ => (eU k).1) (fun k _ => (eU k).2)
        (fun k₁ _ k₂ _ heq => eU.injective (Subtype.ext heq))
        (fun i hi => ⟨eU.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    rw [hbij]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h6 := bfps15_eq6_row_sum hℓ f hT2 (Finset.mem_compl.mp (eU k).2)
    have hlk := hlam_eq k
    have hdiff : Row0 f T2 (eU k).1 - Row1 f T2 (eU k).1 = 2 * avgRow f T2 * (1 - 2 * lam k) := by
      rw [hlk]; field_simp [havg_pos.ne']; linarith
    rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < 2 * avgRow f T2)]
  have hrew_rhs : (∑ i ∈ T2ᶜ, Row0 f T2 i) = 2 * (ℓ : ℝ) * avgRow f T2 := by
    have h9 := (bfps15_eq8_9_row_avg hℓ f hT2).2
    unfold avgOn at h9
    rw [hcardU] at h9
    push_cast at h9
    have h2ℓ_ne : (2 : ℝ) * (ℓ : ℝ) ≠ 0 := by positivity
    field_simp [h2ℓ_ne] at h9 ⊢
    linarith
  rw [hrew_lhs, hrew_rhs]
  nlinarith

/-- **`[BFPS15-P2-E3b]` Trivial `δ ≤ 0` Branch Guard for `Lemma 4`:**
When `ε² / (16 ln 2) ≤ log₂(2(2ℓ + 1)) / ℓ`, the error factor `2(2ℓ + 1) * 2 ^ (-ε² ℓ / (16 ln 2))`
is at least `1`, discharging `Lemma 4` directly without division or entropy invocation. -/
theorem bfps15_lemma4_delta_nonpos_guard {ℓ : Nat} (hℓ : 1 ≤ ℓ)
    {f g : Finset (Fin (nOf ℓ)) → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b)
    {M ε : ℝ} (hM : ∀ p ∈ Aset ℓ ∪ Bset ℓ, f p.1 * g p.2 ≤ M)
    (hε0 : 0 < ε) (_hε1 : ε < 1)
    (hδ : ε ^ 2 / (16 * Real.log 2) ≤ Real.logb 2 (2 * (2 * (ℓ : ℝ) + 1)) / (ℓ : ℝ)) :
    (1 - ε) * avgOn (Aset ℓ) (fun p => f p.1 * g p.2) -
      avgOn (Bset ℓ) (fun p => f p.1 * g p.2) ≤
      2 * (2 * (ℓ : ℝ) + 1) * M * (2 : ℝ) ^ (-(ε ^ 2 * (ℓ : ℝ)) / (16 * Real.log 2)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfactor_ge1 : (1 : ℝ) ≤
      2 * (2 * (ℓ : ℝ) + 1) * (2 : ℝ) ^ (-(ε ^ 2 * (ℓ : ℝ)) / (16 * Real.log 2)) := by
    have hexp_le : ε ^ 2 * (ℓ : ℝ) / (16 * Real.log 2) ≤ Real.logb 2 (2 * (2 * (ℓ : ℝ) + 1)) := by
      have h1 := mul_le_mul_of_nonneg_right hδ hℓ_pos.le
      rw [div_mul_cancel₀ _ hℓ_pos.ne'] at h1
      have hrew : ε ^ 2 / (16 * Real.log 2) * (ℓ : ℝ) = ε ^ 2 * (ℓ : ℝ) / (16 * Real.log 2) := by ring
      linarith
    have hpow : (2 : ℝ) ^ (ε ^ 2 * (ℓ : ℝ) / (16 * Real.log 2)) ≤ 2 * (2 * (ℓ : ℝ) + 1) := by
      have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
      rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h2
    have hpos_p : 0 < (2 : ℝ) ^ (ε ^ 2 * (ℓ : ℝ) / (16 * Real.log 2)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hinv : (2 : ℝ) ^ (-(ε ^ 2 * (ℓ : ℝ)) / (16 * Real.log 2)) =
        ((2 : ℝ) ^ (ε ^ 2 * (ℓ : ℝ) / (16 * Real.log 2)))⁻¹ := by
      rw [neg_div, Real.rpow_neg (by norm_num)]
    rw [hinv]
    have hmul := mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hpos_p.le)
    rwa [mul_inv_cancel₀ hpos_p.ne'] at hmul
  have hA_le_M : avgOn (Aset ℓ) (fun p => f p.1 * g p.2) ≤ M := by
    unfold avgOn
    by_cases hA0 : (Aset ℓ).card = 0
    · simp only [hA0, Nat.cast_zero, div_zero]
      have hT := partFinset_nonempty hℓ
      obtain ⟨T, hT⟩ := hT
      rw [partFinset, Finset.mem_filter] at hT
      have hr0 : (row0Set ℓ T.1 T.2).Nonempty := by
        rw [← Finset.card_pos, card_row0Set hℓ hT.2.1 hT.2.2]; exact Nat.choose_pos (by omega)
      have hc0 : (col0Set ℓ T.1).Nonempty := by
        rw [← Finset.card_pos, card_col0Set hT.2.1]; exact Nat.choose_pos (by omega)
      obtain ⟨a, ha⟩ := hr0; obtain ⟨b, hb⟩ := hc0
      have hab : (a, b) ∈ Aset ℓ := by
        rw [row0Set, t1Of, Finset.mem_powersetCard] at ha
        rw [col0Set, Finset.mem_powersetCard] at hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2, hb.2,
          Finset.disjoint_left.mpr fun x hxa hxb =>
            (Finset.mem_compl.mp (Finset.mem_erase.mp (ha.1 hxa)).2) (hb.1 hxb)⟩
      exact le_trans (mul_nonneg (hf a) (hg b)) (hM (a, b) (Finset.mem_union_left _ hab))
    · have hAp : (0 : ℝ) < ((Aset ℓ).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
      rw [div_le_iff₀ hAp]
      calc ∑ p ∈ Aset ℓ, f p.1 * g p.2
          ≤ ∑ _p ∈ Aset ℓ, M := Finset.sum_le_sum fun p hp => hM p (Finset.mem_union_left _ hp)
        _ = M * ((Aset ℓ).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hA_nn : 0 ≤ avgOn (Aset ℓ) (fun p => f p.1 * g p.2) :=
    div_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)) (Nat.cast_nonneg _)
  have hB_nn : 0 ≤ avgOn (Bset ℓ) (fun p => f p.1 * g p.2) :=
    div_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)) (Nat.cast_nonneg _)
  have hM_nn : 0 ≤ M := le_trans hA_nn hA_le_M
  have h1 : M ≤ 2 * (2 * (ℓ : ℝ) + 1) * M * (2 : ℝ) ^ (-(ε ^ 2 * (ℓ : ℝ)) / (16 * Real.log 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hfactor_ge1 hM_nn
    linarith
  nlinarith

/-- **`BFPS15` Lemma 4 (Repaired High-Error Razborov Corruption Lemma, `[BFPS15-E3, P2-E3b]`):**
For every `ℓ ≥ 1`, `0 < ε < 1`, nonnegative `f, g : Finset (Fin (4ℓ - 1)) → ℝ` with
`f(a) g(b) ≤ M` on `A ∪ B`,
`(1 - ε) E[X | A] - E[X | B] ≤ 2 (2ℓ + 1) M · 2 ^ (-ε² ℓ / (16 ln 2))`.
Repairs Eq. (15)'s published `- O(log ℓ)` sign typo with zero Stirling black boxes. -/
theorem bfps15_lemma4_high_error_razborov {ℓ : Nat} (hℓ : 1 ≤ ℓ)
    {f g : Finset (Fin (nOf ℓ)) → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b)
    {M ε : ℝ} (hM : ∀ p ∈ Aset ℓ ∪ Bset ℓ, f p.1 * g p.2 ≤ M)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) * avgOn (Aset ℓ) (fun p => f p.1 * g p.2) -
      avgOn (Bset ℓ) (fun p => f p.1 * g p.2) ≤
      2 * (2 * (ℓ : ℝ) + 1) * M * (2 : ℝ) ^ (-(ε ^ 2 * (ℓ : ℝ)) / (16 * Real.log 2)) := by
  let Cℓ : ℝ := Real.logb 2 (2 * (2 * (ℓ : ℝ) + 1))
  let δ : ℝ := ε ^ 2 / (16 * Real.log 2) - Cℓ / (ℓ : ℝ)
  -- Explicit `[BFPS15-P2-E3b]` trivial branch guard when `δ ≤ 0`.
  by_cases hδ : δ ≤ 0
  · exact bfps15_lemma4_delta_nonpos_guard hℓ hf hg hM hε0 hε1 (by dsimp only [δ] at hδ; linarith)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpart_pos : (0 : ℝ) < ((partFinset ℓ).card : ℝ) :=
    Nat.cast_pos.mpr (partFinset_nonempty hℓ).card_pos
  have hR0_nn : ∀ T2 i, 0 ≤ Row0 f T2 i := fun T2 i =>
    div_nonneg (Finset.sum_nonneg fun a _ => hf a) (Nat.cast_nonneg _)
  have hR1_nn : ∀ T2 i, 0 ≤ Row1 f T2 i := fun T2 i =>
    div_nonneg (Finset.sum_nonneg fun a _ => hf a) (Nat.cast_nonneg _)
  have hC0_nn : ∀ T2, 0 ≤ Col0 g T2 := fun T2 =>
    div_nonneg (Finset.sum_nonneg fun b _ => hg b) (Nat.cast_nonneg _)
  have hC1_nn : ∀ T2 i, 0 ≤ Col1 g T2 i := fun T2 i =>
    div_nonneg (Finset.sum_nonneg fun b _ => hg b) (Nat.cast_nonneg _)
  classical
  let isRBig : Finset (Fin (nOf ℓ)) × Fin (nOf ℓ) → Prop := fun T => rowBigPred f δ T.1
  let isCBig : Finset (Fin (nOf ℓ)) × Fin (nOf ℓ) → Prop := fun T => rowBigPred g δ (t1Of T.1 T.2)
  -- Eq. (14): `row-big` term bounded by `(ε / 2) * E[Row0 * Col0]`.
  have heq14 : (∑ T ∈ partFinset ℓ,
      if isRBig T then |Row0 f T.1 T.2 - Row1 f T.1 T.2| * Col0 g T.1 else 0) ≤
      (ε / 2) * ∑ T ∈ partFinset ℓ, Row0 f T.1 T.2 * Col0 g T.1 := by
    rw [sum_partFinset_eq_fiber, sum_partFinset_eq_fiber, Finset.mul_sum]
    refine Finset.sum_le_sum fun T2 hT2 => ?_
    have hT2c : T2.card = 2 * ℓ - 1 := (Finset.mem_powersetCard.mp hT2).2
    by_cases hb : rowBigPred f δ T2
    · simp only [isRBig, hb, ↓reduceIte, ← Finset.sum_mul]
      have hloc := step3_local_rowBig hℓ hf hε0 hT2c hb
      have hmul := mul_le_mul_of_nonneg_right hloc (hC0_nn T2)
      linarith
    · simp only [isRBig, hb, ↓reduceIte, Finset.sum_const_zero]
      exact mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => mul_nonneg (hR0_nn T2 i) (hC0_nn T2))
  -- Eq. (13): `column-big` term via `swapPart` symmetry.
  have heq13 : (∑ T ∈ partFinset ℓ,
      if isCBig T then Row0 f T.1 T.2 * |Col0 g T.1 - Col1 g T.1 T.2| else 0) ≤
      (ε / 2) * ∑ T ∈ partFinset ℓ, Row0 f T.1 T.2 * Col0 g T.1 := by
    have hsym : (∑ T ∈ partFinset ℓ,
        if isCBig T then Row0 f T.1 T.2 * |Col0 g T.1 - Col1 g T.1 T.2| else 0) =
        ∑ T ∈ partFinset ℓ,
          if rowBigPred g δ T.1 then |Row0 g T.1 T.2 - Row1 g T.1 T.2| * Col0 f T.1 else 0 := by
      refine Finset.sum_bij (fun T _ => swapPart T) (fun T hT => (swapPart_involution hℓ hT).1)
        (fun T₁ hT₁ T₂ hT₂ heq => by
          have h1 := (swapPart_involution hℓ hT₁).2.1
          have h2 := (swapPart_involution hℓ hT₂).2.1
          rw [← h1, ← h2, heq])
        (fun T hT => ⟨swapPart T, (swapPart_involution hℓ hT).1, (swapPart_involution hℓ hT).2.1⟩) ?_
      intro T hT
      have hs := swapPart_involution hℓ hT
      dsimp only [isCBig, swapPart, Row0, Row1, Col0, Col1] at hs ⊢
      rw [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, mul_comm]
      rfl
    have hsym_rhs : (∑ T ∈ partFinset ℓ, Row0 g T.1 T.2 * Col0 f T.1) =
        ∑ T ∈ partFinset ℓ, Row0 f T.1 T.2 * Col0 g T.1 := by
      refine Finset.sum_bij (fun T _ => swapPart T) (fun T hT => (swapPart_involution hℓ hT).1)
        (fun T₁ hT₁ T₂ hT₂ heq => by
          rw [← (swapPart_involution hℓ hT₁).2.1, ← (swapPart_involution hℓ hT₂).2.1, heq])
        (fun T hT => ⟨swapPart T, (swapPart_involution hℓ hT).1, (swapPart_involution hℓ hT).2.1⟩) ?_
      intro T hT
      have hs := swapPart_involution hℓ hT
      dsimp only [Row0, Col0]
      rw [hs.2.2.1, hs.2.2.2.2.1, mul_comm]
    rw [hsym, ← hsym_rhs, sum_partFinset_eq_fiber, sum_partFinset_eq_fiber, Finset.mul_sum]
    refine Finset.sum_le_sum fun T2 hT2 => ?_
    have hT2c : T2.card = 2 * ℓ - 1 := (Finset.mem_powersetCard.mp hT2).2
    by_cases hb : rowBigPred g δ T2
    · simp only [hb, ↓reduceIte, ← Finset.sum_mul]
      have hloc := step3_local_rowBig hℓ hg hε0 hT2c hb
      have hCf_nn : 0 ≤ Col0 f T2 :=
        div_nonneg (Finset.sum_nonneg fun b _ => hf b) (Nat.cast_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hloc hCf_nn
      linarith
    · simp only [hb, ↓reduceIte, Finset.sum_const_zero]
      exact mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (div_nonneg (Finset.sum_nonneg fun a _ => hg a) (Nat.cast_nonneg _))
          (div_nonneg (Finset.sum_nonneg fun b _ => hf b) (Nat.cast_nonneg _)))
  -- Step 4 (`[BFPS15-E3]` & `[BFPS15-E4]`): pointwise bound on `small(T) = ¬ (isRBig T ∧ isCBig T)`.
  have hpow_eq : (2 : ℝ) ^ (-δ * (ℓ : ℝ)) =
      2 * (2 * (ℓ : ℝ) + 1) * (2 : ℝ) ^ (-(ε ^ 2 * (ℓ : ℝ)) / (16 * Real.log 2)) := by
    have hexp : -δ * (ℓ : ℝ) = Cℓ + (-(ε ^ 2 * (ℓ : ℝ)) / (16 * Real.log 2)) := by
      dsimp only [δ]; field_simp [hℓ_pos.ne']; ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    dsimp only [Cℓ]
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have hsmall_pt : ∀ T ∈ partFinset ℓ, ¬ (isRBig T ∧ isCBig T) →
      Row0 f T.1 T.2 * Col0 g T.1 ≤ (2 : ℝ) ^ (-δ * (ℓ : ℝ)) * M := by
    intro T hT hsmall
    rw [partFinset, Finset.mem_filter] at hT
    obtain ⟨_, hT2c, hiT2⟩ := hT
    have hnot : ¬ isRBig T ∨ ¬ isCBig T := not_and_or.mp hsmall
    have hbound_side : ∀ (f' g' : Finset (Fin (nOf ℓ)) → ℝ)
        (hf' : ∀ a, 0 ≤ f' a) (hg' : ∀ b, 0 ≤ g' b)
        (T2' : Finset (Fin (nOf ℓ))) (i' : Fin (nOf ℓ))
        (hT2c' : T2'.card = 2 * ℓ - 1) (hi' : i' ∉ T2')
        (hM' : ∀ a ∈ T2'ᶜ.powersetCard ℓ, ∀ b ∈ T2'.powersetCard ℓ, f' a * g' b ≤ M)
        (hnb : ¬ rowBigPred f' δ T2'),
        Row0 f' T2' i' * Col0 g' T2' ≤ (2 : ℝ) ^ (-δ * (ℓ : ℝ)) * M := by
      intro f' g' hf' hg' T2' i' hT2c' hi' hM' hnb
      have hU_ne : (T2'ᶜ.powersetCard ℓ).Nonempty := by
        rw [← Finset.card_pos, Finset.card_powersetCard, card_compl_of_T2 hℓ hT2c']
        exact Nat.choose_pos (by omega)
      have hT2_ne : (T2'.powersetCard ℓ).Nonempty := by
        rw [← Finset.card_pos, Finset.card_powersetCard, hT2c']
        exact Nat.choose_pos (by omega)
      obtain ⟨aStar, haStar, hfaStar⟩ := Finset.exists_max_image _ f' hU_ne
      obtain ⟨bStar, hbStar, hgbStar⟩ := Finset.exists_max_image _ g' hT2_ne
      have havg_le : avgRow f' T2' ≤ (2 : ℝ) ^ (-δ * (ℓ : ℝ) - 1) * f' aStar := by
        by_contra hgt
        exact hnb ⟨f' aStar, hfaStar, lt_of_not_ge hgt⟩
      have hR0_le : Row0 f' T2' i' ≤ 2 * avgRow f' T2' := by
        have h6 := bfps15_eq6_row_sum hℓ f' hT2c' hi'
        have h1_nn : 0 ≤ Row1 f' T2' i' :=
          div_nonneg (Finset.sum_nonneg fun a _ => hf' a) (Nat.cast_nonneg _)
        linarith
      have hC0_le : Col0 g' T2' ≤ g' bStar := by
        unfold Col0 avgOn
        have hcp : (0 : ℝ) < ((col0Set ℓ T2').card : ℝ) :=
          Nat.cast_pos.mpr (by rw [card_col0Set hT2c']; exact Nat.choose_pos (by omega))
        rw [div_le_iff₀ hcp]
        calc ∑ b ∈ col0Set ℓ T2', g' b ≤ ∑ _b ∈ col0Set ℓ T2', g' bStar :=
              Finset.sum_le_sum fun b hb => hgbStar b hb
          _ = g' bStar * ((col0Set ℓ T2').card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h2pow : 2 * (2 : ℝ) ^ (-δ * (ℓ : ℝ) - 1) = (2 : ℝ) ^ (-δ * (ℓ : ℝ)) := by
        calc 2 * (2 : ℝ) ^ (-δ * (ℓ : ℝ) - 1)
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-δ * (ℓ : ℝ) - 1) := by norm_num
          _ = (2 : ℝ) ^ (1 + (-δ * (ℓ : ℝ) - 1)) := (Real.rpow_add (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ (-δ * (ℓ : ℝ)) := by congr 1; ring
      have hR0_bound : Row0 f' T2' i' ≤ (2 : ℝ) ^ (-δ * (ℓ : ℝ)) * f' aStar := by
        have h1 : 2 * avgRow f' T2' ≤ 2 * ((2 : ℝ) ^ (-δ * (ℓ : ℝ) - 1) * f' aStar) := by linarith
        rw [← mul_assoc, h2pow] at h1
        exact le_trans hR0_le h1
      calc Row0 f' T2' i' * Col0 g' T2'
          ≤ ((2 : ℝ) ^ (-δ * (ℓ : ℝ)) * f' aStar) * g' bStar :=
            mul_le_mul hR0_bound hC0_le
              (div_nonneg (Finset.sum_nonneg fun b _ => hg' b) (Nat.cast_nonneg _))
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hf' aStar))
        _ = (2 : ℝ) ^ (-δ * (ℓ : ℝ)) * (f' aStar * g' bStar) := by ring
        _ ≤ (2 : ℝ) ^ (-δ * (ℓ : ℝ)) * M :=
            mul_le_mul_of_nonneg_left (hM' aStar haStar bStar hbStar)
              (Real.rpow_nonneg (by norm_num) _)
    rcases hnot with hnr | hnc
    · exact hbound_side f g hf hg T.1 T.2 hT2c hiT2 (fun a ha b hb => by
        rw [Finset.mem_powersetCard] at ha hb
        have hab : (a, b) ∈ Aset ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2, hb.2,
          Finset.disjoint_left.mpr fun x hxa hxb => (Finset.mem_compl.mp (ha.1 hxa)) (hb.1 hxb)⟩
        exact hM (a, b) (Finset.mem_union_left _ hab)) hnr
    · have hs := swapPart_involution hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT2c, hiT2⟩)
      have hT' := hs.1
      rw [partFinset, Finset.mem_filter] at hT'
      have hstep := hbound_side g f hg hf (swapPart T).1 (swapPart T).2 hT'.2.1 hT'.2.2
        (fun b hb a ha => by
          rw [Finset.mem_powersetCard] at ha hb
          have hab : (a, b) ∈ Aset ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2, hb.2,
            Finset.disjoint_left.mpr fun x hxa hxb => (Finset.mem_compl.mp (hb.1 hxb)) (ha.1 hxa)⟩
          rw [mul_comm]
          exact hM (a, b) (Finset.mem_union_left _ hab)) hnc
      have heq_prod : Row0 g (swapPart T).1 (swapPart T).2 * Col0 f (swapPart T).1 =
          Row0 f T.1 T.2 * Col0 g T.1 := by
        unfold Row0 Col0; rw [hs.2.2.1, hs.2.2.2.2.1, mul_comm]
      rwa [heq_prod] at hstep
  -- Combine Step 1, Step 2, Eq. (13), Eq. (14), and Step 4.
  rw [bfps15_eq10_expect_A hℓ f g, bfps15_eq7_expect_B hℓ f g]
  unfold avgOn
  have hsum_diff : (∑ T ∈ partFinset ℓ, Row0 f T.1 T.2 * Col0 g T.1) -
      (∑ T ∈ partFinset ℓ, Row1 f T.1 T.2 * Col1 g T.1 T.2) ≤
      ε * (∑ T ∈ partFinset ℓ, Row0 f T.1 T.2 * Col0 g T.1) +
      ((partFinset ℓ).card : ℝ) * ((2 : ℝ) ^ (-δ * (ℓ : ℝ)) * M) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ T ∈ partFinset ℓ,
        Row0 f T.1 T.2 * Col0 g T.1 - Row1 f T.1 T.2 * Col1 g T.1 T.2 ≤
        (if isCBig T then Row0 f T.1 T.2 * |Col0 g T.1 - Col1 g T.1 T.2| else 0) +
        (if isRBig T then |Row0 f T.1 T.2 - Row1 f T.1 T.2| * Col0 g T.1 else 0) +
        (if ¬ (isRBig T ∧ isCBig T) then Row0 f T.1 T.2 * Col0 g T.1 else 0) := by
      intro T _
      by_cases hboth : isRBig T ∧ isCBig T
      · rcases hboth with ⟨hR, hC⟩
        simp only [hR, hC, and_self, not_true_eq_false, ↓reduceIte, add_zero]
        exact bfps15_eq11_rect_diff (hR0_nn T.1 T.2) (hR1_nn T.1 T.2) (hC0_nn T.1) (hC1_nn T.1 T.2)
      · simp only [hboth, not_false_eq_true, ↓reduceIte]
        have h1 : 0 ≤ if isCBig T then Row0 f T.1 T.2 * |Col0 g T.1 - Col1 g T.1 T.2| else 0 := by
          split_ifs; exact mul_nonneg (hR0_nn _ _) (abs_nonneg _); exact le_rfl
        have h2 : 0 ≤ if isRBig T then |Row0 f T.1 T.2 - Row1 f T.1 T.2| * Col0 g T.1 else 0 := by
          split_ifs; exact mul_nonneg (abs_nonneg _) (hC0_nn _); exact le_rfl
        have h3 : 0 ≤ Row1 f T.1 T.2 * Col1 g T.1 T.2 := mul_nonneg (hR1_nn _ _) (hC1_nn _ _)
        linarith
    have hsmall_sum : (∑ T ∈ partFinset ℓ,
        if ¬ (isRBig T ∧ isCBig T) then Row0 f T.1 T.2 * Col0 g T.1 else 0) ≤
        ((partFinset ℓ).card : ℝ) * ((2 : ℝ) ^ (-δ * (ℓ : ℝ)) * M) := by
      have hM_nn : 0 ≤ M := by
        obtain ⟨T, hT⟩ := partFinset_nonempty hℓ
        rw [partFinset, Finset.mem_filter] at hT
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [card_row0Set hℓ hT.2.1 hT.2.2]; exact Nat.choose_pos (by omega))
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [card_col0Set hT.2.1]; exact Nat.choose_pos (by omega))
        rw [row0Set, t1Of, Finset.mem_powersetCard] at ha
        rw [col0Set, Finset.mem_powersetCard] at hb
        have hab : (a, b) ∈ Aset ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2, hb.2,
          Finset.disjoint_left.mpr fun x hxa hxb =>
            (Finset.mem_compl.mp (Finset.mem_erase.mp (ha.1 hxa)).2) (hb.1 hxb)⟩
        exact le_trans (mul_nonneg (hf a) (hg b)) (hM (a, b) (Finset.mem_union_left _ hab))
      calc ∑ T ∈ partFinset ℓ, (if ¬ (isRBig T ∧ isCBig T) then Row0 f T.1 T.2 * Col0 g T.1 else 0)
          ≤ ∑ _T ∈ partFinset ℓ, (2 : ℝ) ^ (-δ * (ℓ : ℝ)) * M := by
            refine Finset.sum_le_sum fun T hT => ?_
            by_cases hs : ¬ (isRBig T ∧ isCBig T)
            · simp only [hs]; exact hsmall_pt T hT hs
            · simp only [hs, ↓reduceIte]
              exact mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hM_nn
        _ = ((partFinset ℓ).card : ℝ) * ((2 : ℝ) ^ (-δ * (ℓ : ℝ)) * M) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ T ∈ partFinset ℓ, (Row0 f T.1 T.2 * Col0 g T.1 - Row1 f T.1 T.2 * Col1 g T.1 T.2)
        ≤ ∑ T ∈ partFinset ℓ,
            ((if isCBig T then Row0 f T.1 T.2 * |Col0 g T.1 - Col1 g T.1 T.2| else 0) +
             (if isRBig T then |Row0 f T.1 T.2 - Row1 f T.1 T.2| * Col0 g T.1 else 0) +
             (if ¬ (isRBig T ∧ isCBig T) then Row0 f T.1 T.2 * Col0 g T.1 else 0)) :=
          Finset.sum_le_sum hpt
      _ = (∑ T ∈ partFinset ℓ, if isCBig T then Row0 f T.1 T.2 * |Col0 g T.1 - Col1 g T.1 T.2| else 0) +
          (∑ T ∈ partFinset ℓ, if isRBig T then |Row0 f T.1 T.2 - Row1 f T.1 T.2| * Col0 g T.1 else 0) +
          (∑ T ∈ partFinset ℓ, if ¬ (isRBig T ∧ isCBig T) then Row0 f T.1 T.2 * Col0 g T.1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ ε * (∑ T ∈ partFinset ℓ, Row0 f T.1 T.2 * Col0 g T.1) +
          ((partFinset ℓ).card : ℝ) * ((2 : ℝ) ^ (-δ * (ℓ : ℝ)) * M) := by linarith
  have hdiv := div_le_div_of_nonneg_right hsum_diff hpart_pos.le
  rw [sub_div, add_div, mul_div_assoc, mul_div_cancel_left₀ _ hpart_pos.ne', hpow_eq] at hdiv
  linarith

/-- **High-Error Binary Rectangle Corruption Specialization of `Lemma 4`:**
For any combinatorial rectangle `R = R_A × R_B`,
`(1 - ε) Pr[R | A] - Pr[R | B] ≤ 2 (2ℓ + 1) · 2 ^ (-ε² ℓ / (16 ln 2))`,
generalizing `RW92.razborov_disj_linear` to arbitrary high error `0 < ε < 1`. -/
theorem bfps15_lemma4_rectangle_corruption {ℓ : Nat} (hℓ : 1 ≤ ℓ)
    (RA RB : Finset (Fin (nOf ℓ)) → Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) * avgOn (Aset ℓ) (fun p => boolToReal (RA p.1) * boolToReal (RB p.2)) -
      avgOn (Bset ℓ) (fun p => boolToReal (RA p.1) * boolToReal (RB p.2)) ≤
      2 * (2 * (ℓ : ℝ) + 1) * (2 : ℝ) ^ (-(ε ^ 2 * (ℓ : ℝ)) / (16 * Real.log 2)) := by
  have h := bfps15_lemma4_high_error_razborov hℓ
    (f := fun a => boolToReal (RA a)) (g := fun b => boolToReal (RB b))
    (fun a => by unfold boolToReal; cases RA a <;> norm_num)
    (fun b => by unfold boolToReal; cases RB b <;> norm_num)
    (M := 1) (fun p _ => by unfold boolToReal; cases RA p.1 <;> cases RB p.2 <;> norm_num) hε0 hε1
  simpa using h

end Lemma4HighErrorRazborov

/-! ## Section 4: Zero-Padding & `Theorem 5` (Nonnegative Rank of Shifted `UDISJ`) -/

section Theorem5UDISJShifts

/-- A `ρ`-extension of the `n`-bit unique disjointness matrix (`BFPS15` §3.2):
an entrywise-nonnegative `2^n × 2^n` matrix `M` satisfying `M(a, b) = ρ` whenever `aᵀ b = 0`
and `M(a, b) = ρ - 1` whenever `aᵀ b = 1`. -/
structure IsRhoExtensionUDISJ (n : Nat) (ρ : ℝ)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) : Prop where
  -- Entrywise nonnegativity of `M`.
  nonneg : ∀ a b, 0 ≤ M a b
  -- Value `ρ` on disjoint pairs (`aᵀ b = 0`).
  on_disj : ∀ a b, boolDot a b = 0 → M a b = ρ
  -- Value `ρ - 1` on uniquely intersecting pairs (`aᵀ b = 1`).
  on_uniq : ∀ a b, boolDot a b = 1 → M a b = ρ - 1

/-- `udisjSqMat n` (`M_{a,b} = (1 - aᵀ b)²`) is a `1`-extension of `UDISJ_n`. -/
theorem udisjSqMat_is_one_extension (n : Nat) : IsRhoExtensionUDISJ n 1 (udisjSqMat n) where
  nonneg a b := sq_nonneg _
  on_disj a b h := by simp [udisjSqMat, h]
  on_uniq a b h := by simp [udisjSqMat, h]

/-- Zero-padded indicator vector `padSubset : Finset (Fin n') → (Fin n → Bool)` for `n' ≤ n`. -/
def padSubset {n' n : Nat} (_hle : n' ≤ n) (s : Finset (Fin n')) : Fin n → Bool :=
  fun i => if hi : i.val < n' then decide (⟨i.val, hi⟩ ∈ s) else false

/-- `padSubset` preserves intersection cardinality: `boolDot (padSubset a) (padSubset b) = |a ∩ b|`. -/
theorem boolDot_padSubset {n' n : Nat} (hle : n' ≤ n) (a b : Finset (Fin n')) :
    boolDot (padSubset hle a) (padSubset hle b) = ((a ∩ b).card : ℝ) := by
  unfold boolDot
  let term : Nat → ℝ := fun k =>
    if hk : k < n' then
      boolToReal (decide (⟨k, hk⟩ ∈ a)) * boolToReal (decide (⟨k, hk⟩ ∈ b))
    else 0
  have hL : (∑ i : Fin n, boolToReal (padSubset hle a i) * boolToReal (padSubset hle b i)) =
      ∑ k ∈ Finset.range n, term k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [padSubset, term]
    split_ifs <;> simp [boolToReal]
  have hR : (∑ k ∈ Finset.range n', term k) = ((a ∩ b).card : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hpt : ∀ i : Fin n', term i.val = if i ∈ a ∩ b then (1 : ℝ) else 0 := fun i => by
      dsimp only [term]
      simp only [i.isLt, ↓reduceDIte, Finset.mem_inter, boolToReal]
      by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [ha, hb]
    simp_rw [hpt, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hL, ← hR]
  symm
  exact Finset.sum_subset (Finset.range_mono hle) fun k _ hnot => by
    simp [term, Finset.mem_range.not.mp hnot]

/-- **`BFPS15` Theorem 5 (Explicit Non-Asymptotic Lower Bound, `[BFPS15-E3, P2-E3b]`):**
For ALL `n ≥ 3`, ALL `ρ ≥ 1`, ANY `ρ`-extension `M` of `UDISJ_n`, and ANY nonnegative
factorization `HasNonnegRank M r`, letting `ℓ := (n + 1) / 4 ≥ 1`,
`(1 / (4 * ρ * (2 * ℓ + 1))) * 2 ^ (ℓ / (45 * ρ²)) ≤ r`. -/
theorem bfps15_theorem5_explicit {n r : Nat} (hn : 3 ≤ n) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℝ} (hM : IsRhoExtensionUDISJ n ρ M)
    (hrk : HasNonnegRank M r) :
    (1 / (4 * ρ * (2 * (((n + 1) / 4 : Nat) : ℝ) + 1))) *
      (2 : ℝ) ^ ((((n + 1) / 4 : Nat) : ℝ) / (45 * ρ ^ 2)) ≤ (r : ℝ) := by
  let ℓ : Nat := (n + 1) / 4
  have hℓ : 1 ≤ ℓ := by dsimp only [ℓ]; omega
  have hle : nOf ℓ ≤ n := by dsimp only [nOf, ℓ]; omega
  have hsub := hasNonnegRank_submatrix hrk (padSubset hle) (padSubset hle)
  obtain ⟨u, v, hu, hv, hMeq⟩ := hsub
  have hρ_pos : 0 < ρ := by linarith
  have hA_ne : (Aset ℓ).Nonempty := by
    obtain ⟨T, hT⟩ := partFinset_nonempty hℓ
    rw [partFinset, Finset.mem_filter] at hT
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [card_row0Set hℓ hT.2.1 hT.2.2]; exact Nat.choose_pos (by omega))
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [card_col0Set hT.2.1]; exact Nat.choose_pos (by omega))
    rw [row0Set, t1Of, Finset.mem_powersetCard] at ha
    rw [col0Set, Finset.mem_powersetCard] at hb
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2, hb.2,
      Finset.disjoint_left.mpr fun x hxa hxb =>
        (Finset.mem_compl.mp (Finset.mem_erase.mp (ha.1 hxa)).2) (hb.1 hxb)⟩⟩
  have hB_ne : (Bset ℓ).Nonempty := by
    obtain ⟨T, hT⟩ := partFinset_nonempty hℓ
    rw [partFinset, Finset.mem_filter] at hT
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [card_row1Set hℓ hT.2.1 hT.2.2]; exact Nat.choose_pos (by omega))
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [card_col1Set hℓ hT.2.1 hT.2.2]; exact Nat.choose_pos (by omega))
    rw [row1Set, Finset.mem_filter, Finset.mem_powersetCard] at ha
    rw [col1Set, Finset.mem_filter, Finset.mem_powersetCard] at hb
    have hinter : a ∩ b = {T.2} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxa, hxb⟩
        exact (Finset.mem_insert.mp (hb.1.1 hxb)).resolve_right (Finset.mem_compl.mp (ha.1.1 hxa))
      · rintro rfl; exact ⟨ha.2, hb.2⟩
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1.2, hb.1.2, by rw [hinter]; simp⟩⟩
  -- `[BFPS15-P2-E3b]` guard: first certify `r ≥ 1` since `M` is strictly positive on `Aset ℓ`.
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    obtain ⟨⟨a, b⟩, hab⟩ := hA_ne
    have hdisj : Disjoint a b := (Finset.mem_filter.mp hab).2.2.2
    have hdot0 : boolDot (padSubset hle a) (padSubset hle b) = 0 := by
      rw [boolDot_padSubset, Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp
    have hval := congrFun (congrFun hMeq a) b
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Finset.univ_eq_empty, Finset.sum_empty] at hval
    rw [hM.on_disj _ _ hdot0] at hval
    linarith
  let ε : ℝ := 1 / (2 * ρ)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    dsimp only [ε]; rw [div_lt_one (by linarith)]; linarith
  -- Evaluate `M` on `Aset ℓ` (`ρ`) and `Bset ℓ` (`ρ - 1`).
  have hMA : ∀ p ∈ Aset ℓ, M (padSubset hle p.1) (padSubset hle p.2) = ρ := fun p hp => by
    have hdisj := (Finset.mem_filter.mp hp).2.2.2
    exact hM.on_disj _ _ (by rw [boolDot_padSubset, Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp)
  have hMB : ∀ p ∈ Bset ℓ, M (padSubset hle p.1) (padSubset hle p.2) = ρ - 1 := fun p hp => by
    have hinter := (Finset.mem_filter.mp hp).2.2.2
    exact hM.on_uniq _ _ (by rw [boolDot_padSubset, hinter]; simp)
  -- Apply `Lemma 4` to each rank-1 term `X_t(a, b) = u t a * v t b ≤ ρ` on `A ∪ B`.
  have hterm_le : ∀ t : Fin r,
      (1 - ε) * avgOn (Aset ℓ) (fun p => u t p.1 * v t p.2) -
        avgOn (Bset ℓ) (fun p => u t p.1 * v t p.2) ≤
      2 * (2 * (ℓ : ℝ) + 1) * ρ * (2 : ℝ) ^ (-(ε ^ 2 * (ℓ : ℝ)) / (16 * Real.log 2)) := by
    intro t
    refine bfps15_lemma4_high_error_razborov hℓ (hu t) (hv t) (M := ρ) (fun p hp => ?_) hε0 hε1
    have hpt : u t p.1 * v t p.2 ≤ M (padSubset hle p.1) (padSubset hle p.2) := by
      have hsum := congrFun (congrFun hMeq p.1) p.2
      simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.vecMulVec_apply] at hsum
      rw [hsum]
      exact Finset.single_le_sum (fun s _ => mul_nonneg (hu s p.1) (hv s p.2)) (Finset.mem_univ t)
    rcases Finset.mem_union.mp hp with hpA | hpB
    · linarith [hMA p hpA]
    · linarith [hMB p hpB]
  -- Sum over `t : Fin r`: LHS = `(1 - 1/(2ρ)) * ρ - (ρ - 1) = 1 / 2`.
  have hsum_A : (∑ t : Fin r, avgOn (Aset ℓ) (fun p => u t p.1 * v t p.2)) = ρ := by
    unfold avgOn
    rw [← Finset.sum_div, Finset.sum_comm]
    have hpt : ∀ p ∈ Aset ℓ, (∑ t : Fin r, u t p.1 * v t p.2) = ρ := fun p hp => by
      have hsum := congrFun (congrFun hMeq p.1) p.2
      simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.vecMulVec_apply] at hsum
      rw [← hsum, hMA p hp]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have hAp : ((Aset ℓ).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA_ne.card_pos).ne'
    field_simp [hAp]
  have hsum_B : (∑ t : Fin r, avgOn (Bset ℓ) (fun p => u t p.1 * v t p.2)) = ρ - 1 := by
    unfold avgOn
    rw [← Finset.sum_div, Finset.sum_comm]
    have hpt : ∀ p ∈ Bset ℓ, (∑ t : Fin r, u t p.1 * v t p.2) = ρ - 1 := fun p hp => by
      have hsum := congrFun (congrFun hMeq p.1) p.2
      simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.vecMulVec_apply] at hsum
      rw [← hsum, hMB p hp]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have hBp : ((Bset ℓ).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB_ne.card_pos).ne'
    field_simp [hBp]
  have htotal : (1 / 2 : ℝ) ≤ (r : ℝ) *
      (2 * (2 * (ℓ : ℝ) + 1) * ρ * (2 : ℝ) ^ (-(ε ^ 2 * (ℓ : ℝ)) / (16 * Real.log 2))) := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm_le t
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_A, hsum_B, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul] at hsum
    have hlhs : (1 - ε) * ρ - (ρ - 1) = 1 / 2 := by
      dsimp only [ε]; field_simp [hρ_pos.ne']; ring
    linarith
  -- Replace `64 ln 2 < 45` (`[BFPS15-E3]`).
  have hexp_eq : -(ε ^ 2 * (ℓ : ℝ)) / (16 * Real.log 2) = -((ℓ : ℝ) / (64 * Real.log 2 * ρ ^ 2)) := by
    dsimp only [ε]
    have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hρ_pos.ne', hln2]
    ring
  have hexp_le : (ℓ : ℝ) / (45 * ρ ^ 2) ≤ (ℓ : ℝ) / (64 * Real.log 2 * ρ ^ 2) := by
    have h64 := bfps15_e3_sixtyfour_ln2_lt_45.2
    have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_le_div_of_nonneg_left hℓ_nn (by positivity) (by nlinarith [sq_pos_of_pos hρ_pos])
  have hpow_le : (2 : ℝ) ^ (-(ε ^ 2 * (ℓ : ℝ)) / (16 * Real.log 2)) ≤
      (2 : ℝ) ^ (-((ℓ : ℝ) / (45 * ρ ^ 2))) := by
    rw [hexp_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have htotal' : (1 / 2 : ℝ) ≤ (r : ℝ) *
      (2 * (2 * (ℓ : ℝ) + 1) * ρ * (2 : ℝ) ^ (-((ℓ : ℝ) / (45 * ρ ^ 2)))) := by
    have h1 := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ (r : ℝ) * (2 * (2 * (ℓ : ℝ) + 1) * ρ))
    linarith
  have hpos_den : 0 < 4 * ρ * (2 * (ℓ : ℝ) + 1) := by positivity
  have hpos_pow : 0 < (2 : ℝ) ^ ((ℓ : ℝ) / (45 * ρ ^ 2)) := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.rpow_neg (by norm_num)] at htotal'
  have hmul := mul_le_mul_of_nonneg_right htotal' hpos_pow.le
  have hcancel : (r : ℝ) * (2 * (2 * (ℓ : ℝ) + 1) * ρ * ((2 : ℝ) ^ ((ℓ : ℝ) / (45 * ρ ^ 2)))⁻¹) *
      (2 : ℝ) ^ ((ℓ : ℝ) / (45 * ρ ^ 2)) = (r : ℝ) * (2 * (2 * (ℓ : ℝ) + 1) * ρ) := by
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hpos_pow.ne', mul_one]
  rw [hcancel] at hmul
  rw [one_div, inv_mul_le_iff₀ hpos_den]
  linarith

/-- **`BFPS15` Theorem 5(i) (Constant Shift `ρ ≥ 1`, Explicit `2 ^ Ω(n)`):**
For every fixed `ρ ≥ 1`, there exists an explicit threshold `N₀` such that for all `n ≥ N₀` and
every `ρ`-extension `M` of `UDISJ_n`, `HasNonnegRank M r → 2 ^ (n / (400 * ρ²)) ≤ r`. -/
theorem bfps15_theorem5_part_i {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ N₀ : Nat, ∀ {n r : Nat}, N₀ ≤ n →
      ∀ {M : Matrix (Fin n → Bool) (Fin n → Bool) ℝ}, IsRhoExtensionUDISJ n ρ M →
        HasNonnegRank M r → (2 : ℝ) ^ ((n : ℝ) / (400 * ρ ^ 2)) ≤ (r : ℝ) := by
  have hρ_pos : 0 < ρ := by linarith
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := Real.log 2 / (90 * ρ ^ 2)
  have hc_pos : 0 < c := by positivity
  let L0 : Nat := Nat.ceil (24 * ρ / c ^ 2) + 20
  refine ⟨4 * L0, fun {n r} hn {M} hM hrk => ?_⟩
  have hn3 : 3 ≤ n := by omega
  have hexp := bfps15_theorem5_explicit hn3 hρ hM hrk
  let ℓ : Nat := (n + 1) / 4
  have hℓ_ge : L0 ≤ ℓ := by dsimp only [ℓ]; omega
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
    have : 20 ≤ ℓ := by omega
    exact_mod_cast (by omega : 0 < ℓ)
  -- Split `ℓ / (45 ρ²) = ℓ / (90 ρ²) + ℓ / (90 ρ²)`.
  have hsplit : (ℓ : ℝ) / (45 * ρ ^ 2) = (ℓ : ℝ) / (90 * ρ ^ 2) + (ℓ : ℝ) / (90 * ρ ^ 2) := by ring
  have hpoly_le : 4 * ρ * (2 * (ℓ : ℝ) + 1) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / (90 * ρ ^ 2)) := by
    have hp2 := pow_div_factorial_le_two_rpow (x := (ℓ : ℝ) / (90 * ρ ^ 2)) (by positivity) 2
    have harg : Real.log 2 * ((ℓ : ℝ) / (90 * ρ ^ 2)) = c * (ℓ : ℝ) := by dsimp only [c]; ring
    rw [harg] at hp2
    have hℓ_big : 24 * ρ / c ^ 2 ≤ (ℓ : ℝ) := by
      have h1 : (Nat.ceil (24 * ρ / c ^ 2) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ ℓ)
      exact le_trans (Nat.le_ceil _) h1
    have hmul : 24 * ρ ≤ c ^ 2 * (ℓ : ℝ) := by
      linarith [(div_le_iff₀ (sq_pos_of_pos hc_pos)).mp hℓ_big]
    have h2ℓ1 : 2 * (ℓ : ℝ) + 1 ≤ 3 * (ℓ : ℝ) := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
      linarith
    have hfac : ((2 : Nat).factorial : ℝ) = 2 := by norm_num
    rw [hfac] at hp2
    have hstep : 4 * ρ * (2 * (ℓ : ℝ) + 1) ≤ (c * (ℓ : ℝ)) ^ 2 / 2 := by
      have h1 : 4 * ρ * (2 * (ℓ : ℝ) + 1) ≤ 12 * ρ * (ℓ : ℝ) := by nlinarith
      have h2 : 12 * ρ * (ℓ : ℝ) ≤ (c ^ 2 * (ℓ : ℝ)) * (ℓ : ℝ) / 2 := by nlinarith
      have h3 : (c ^ 2 * (ℓ : ℝ)) * (ℓ : ℝ) / 2 = (c * (ℓ : ℝ)) ^ 2 / 2 := by ring
      linarith
    exact le_trans hstep hp2
  have hℓ_vs_n : (n : ℝ) / (400 * ρ ^ 2) ≤ (ℓ : ℝ) / (90 * ρ ^ 2) := by
    have hn_le : 9 * (n : ℝ) ≤ 40 * (ℓ : ℝ) := by
      have hnat : 9 * n ≤ 40 * ℓ := by dsimp only [ℓ]; omega
      exact_mod_cast hnat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hρ_pos]
  have h1 : (2 : ℝ) ^ ((n : ℝ) / (400 * ρ ^ 2)) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / (90 * ρ ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hℓ_vs_n
  have h2 : (2 : ℝ) ^ ((ℓ : ℝ) / (90 * ρ ^ 2)) ≤
      (1 / (4 * ρ * (2 * (ℓ : ℝ) + 1))) * (2 : ℝ) ^ ((ℓ : ℝ) / (45 * ρ ^ 2)) := by
    rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2), one_div,
      inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hpoly_le (Real.rpow_nonneg (by norm_num) _)
  exact le_trans h1 (le_trans h2 hexp)

/-- **`BFPS15` Theorem 5(ii) (Polynomial Shift `ρ ≤ C n ^ β`, `0 ≤ β < 1/2`, `2 ^ Ω(n^{1 - 2β})`):**
For any `C ≥ 1` and `0 ≤ β < 1 / 2`, there exists an explicit threshold `N₀` such that for all
`n ≥ N₀`, every `ρ` with `1 ≤ ρ ≤ C * n ^ β`, and every `ρ`-extension `M` of `UDISJ_n`,
`HasNonnegRank M r → 2 ^ ((n ^ (1 - 2 * β)) / (400 * C²)) ≤ r`. -/
theorem bfps15_theorem5_part_ii {C β : ℝ} (hC : 1 ≤ C) (_hβ0 : 0 ≤ β) (hβ : β < 1 / 2) :
    ∃ N₀ : Nat, ∀ {n r : Nat} {ρ : ℝ}, N₀ ≤ n → 1 ≤ ρ → ρ ≤ C * (n : ℝ) ^ β →
      ∀ {M : Matrix (Fin n → Bool) (Fin n → Bool) ℝ}, IsRhoExtensionUDISJ n ρ M →
        HasNonnegRank M r →
        (2 : ℝ) ^ ((n : ℝ) ^ (1 - 2 * β) / (400 * C ^ 2)) ≤ (r : ℝ) := by
  have hgap : 0 < 1 - 2 * β := by linarith
  have hC_pos : 0 < C := by linarith
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let p : Nat := Nat.ceil (3 / (1 - 2 * β))
  have hp_ge : 3 ≤ (p : ℝ) * (1 - 2 * β) := by
    have h1 : 3 / (1 - 2 * β) ≤ (p : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hgap).mp h1
  let c : ℝ := Real.log 2 / (400 * C ^ 2)
  have hc_pos : 0 < c := by positivity
  let coef : ℝ := c ^ p / (p.factorial : ℝ)
  have hcoef_pos : 0 < coef := by positivity
  let N₀ : Nat := max 40 (Nat.ceil (4 * C / coef) + 1)
  refine ⟨N₀, fun {n r ρ} hn hρ1 hρC {M} hM hrk => ?_⟩
  have hn40 : 40 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hexp := bfps15_theorem5_explicit (by omega) hρ1 hM hrk
  let ℓ : Nat := (n + 1) / 4
  have hℓ_le_n : (2 * (ℓ : ℝ) + 1) ≤ (n : ℝ) := by
    have hnat : 2 * ℓ + 1 ≤ n := by dsimp only [ℓ]; omega
    exact_mod_cast hnat
  have hρ_le_Cn : ρ ≤ C * (n : ℝ) := by
    have hnb : (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    rw [Real.rpow_one] at hnb
    exact le_trans hρC (mul_le_mul_of_nonneg_left hnb hC_pos.le)
  have hρ2_le : ρ ^ 2 ≤ C ^ 2 * (n : ℝ) ^ (2 * β) := by
    have hsq : ρ ^ 2 ≤ (C * (n : ℝ) ^ β) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hρC 2
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ β) 2, ← Real.rpow_mul hn_pos.le] at hsq
    have h2β : β * (2 : Nat) = 2 * β := by push_cast; ring
    rwa [h2β] at hsq
  have hbase_le : (n : ℝ) ^ (1 - 2 * β) / (400 * C ^ 2) ≤ (ℓ : ℝ) / (90 * ρ ^ 2) := by
    have h940 : 9 * (n : ℝ) ≤ 40 * (ℓ : ℝ) := by
      have hnat : 9 * n ≤ 40 * ℓ := by dsimp only [ℓ]; omega
      exact_mod_cast hnat
    have hpow_split : (n : ℝ) ^ (1 - 2 * β) * (n : ℝ) ^ (2 * β) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; simp
    have h1 : (n : ℝ) ^ (1 - 2 * β) / (400 * C ^ 2) =
        (n : ℝ) / (400 * (C ^ 2 * (n : ℝ) ^ (2 * β))) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc (n : ℝ) ^ (1 - 2 * β) * (400 * (C ^ 2 * (n : ℝ) ^ (2 * β)))
          = 400 * C ^ 2 * ((n : ℝ) ^ (1 - 2 * β) * (n : ℝ) ^ (2 * β)) := by ring
        _ = (n : ℝ) * (400 * C ^ 2) := by rw [hpow_split]; ring
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hstep1 : (n : ℝ) * (90 * ρ ^ 2) ≤ (n : ℝ) * (90 * (C ^ 2 * (n : ℝ) ^ (2 * β))) := by
      nlinarith [hρ2_le]
    nlinarith [h940, Real.rpow_pos_of_pos hn_pos (2 * β), sq_pos_of_pos hC_pos]
  have hpoly_le : 4 * ρ * (2 * (ℓ : ℝ) + 1) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / (90 * ρ ^ 2)) := by
    have hp := pow_div_factorial_le_two_rpow
      (x := (n : ℝ) ^ (1 - 2 * β) / (400 * C ^ 2)) (by positivity) p
    have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hbase_le
    have hpow_p : ((n : ℝ) ^ (1 - 2 * β)) ^ p = (n : ℝ) ^ ((p : ℝ) * (1 - 2 * β)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    have hn3_le : (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ ((p : ℝ) * (1 - 2 * β)) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 hp_ge
    have harg : (Real.log 2 * ((n : ℝ) ^ (1 - 2 * β) / (400 * C ^ 2))) ^ p / (p.factorial : ℝ) =
        coef * (n : ℝ) ^ ((p : ℝ) * (1 - 2 * β)) := by
      rw [show Real.log 2 * ((n : ℝ) ^ (1 - 2 * β) / (400 * C ^ 2)) = c * (n : ℝ) ^ (1 - 2 * β) by
        dsimp only [c]; ring, mul_pow, hpow_p]
      dsimp only [coef]; ring
    rw [harg] at hp
    have h4Cn : 4 * C / coef ≤ (n : ℝ) := by
      have h1 : Nat.ceil (4 * C / coef) ≤ n := by
        have := le_trans (le_max_right 40 _) hn; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hcoef_n : 4 * C ≤ coef * (n : ℝ) := by
      linarith [(div_le_iff₀ hcoef_pos).mp h4Cn]
    have hn3_eq : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) * (n : ℝ) ^ 2 := by
      rw [show (3 : ℝ) = (3 : Nat) by norm_num, Real.rpow_natCast]; ring
    have h4ρl : 4 * ρ * (2 * (ℓ : ℝ) + 1) ≤ 4 * C * (n : ℝ) ^ 2 := by
      have h1 : 4 * ρ * (2 * (ℓ : ℝ) + 1) ≤ 4 * (C * (n : ℝ)) * (n : ℝ) := by
        nlinarith [hρ_le_Cn, hℓ_le_n]
      linarith
    have hcomb : 4 * C * (n : ℝ) ^ 2 ≤ coef * (n : ℝ) ^ ((p : ℝ) * (1 - 2 * β)) := by
      calc 4 * C * (n : ℝ) ^ 2 ≤ coef * (n : ℝ) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef_n (sq_nonneg _)
        _ = coef * (n : ℝ) ^ (3 : ℝ) := by rw [hn3_eq]; ring
        _ ≤ coef * (n : ℝ) ^ ((p : ℝ) * (1 - 2 * β)) :=
            mul_le_mul_of_nonneg_left hn3_le hcoef_pos.le
    exact le_trans h4ρl (le_trans hcomb (le_trans hp hmono))
  have hsplit : (ℓ : ℝ) / (45 * ρ ^ 2) = (ℓ : ℝ) / (90 * ρ ^ 2) + (ℓ : ℝ) / (90 * ρ ^ 2) := by ring
  have h1 : (2 : ℝ) ^ ((n : ℝ) ^ (1 - 2 * β) / (400 * C ^ 2)) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / (90 * ρ ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hbase_le
  have h2 : (2 : ℝ) ^ ((ℓ : ℝ) / (90 * ρ ^ 2)) ≤
      (1 / (4 * ρ * (2 * (ℓ : ℝ) + 1))) * (2 : ℝ) ^ ((ℓ : ℝ) / (45 * ρ ^ 2)) := by
    rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2), one_div,
      inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hpoly_le (Real.rpow_nonneg (by norm_num) _)
  exact le_trans h1 (le_trans h2 hexp)

/-- Concrete non-vacuity of `Theorem 5` at `ρ = 1, ℓ = 900` (`n = 3599`): `r ≥ 146`. -/
theorem bfps15_theorem5_nonvacuous_rho1_l900 {r : Nat}
    {M : Matrix (Fin 3599 → Bool) (Fin 3599 → Bool) ℝ}
    (hM : IsRhoExtensionUDISJ 3599 1 M) (hrk : HasNonnegRank M r) : 146 ≤ r := by
  have h := bfps15_theorem5_explicit (n := 3599) (ρ := 1) (by decide) le_rfl hM hrk
  have hnum : (145 : ℝ) < (1 / (4 * (1 : ℝ) * (2 * (((3599 + 1) / 4 : Nat) : ℝ) + 1))) *
      (2 : ℝ) ^ ((((3599 + 1) / 4 : Nat) : ℝ) / (45 * (1 : ℝ) ^ 2)) := by
    norm_num
  have hlt : (145 : ℝ) < (r : ℝ) := lt_of_lt_of_le hnum h
  have hnat : 145 < r := by exact_mod_cast hlt
  omega

/-- Concrete non-vacuity of `Theorem 5` at `ρ = 2, ℓ = 3600` (`n = 14399`): `r ≥ 19`. -/
theorem bfps15_theorem5_nonvacuous_rho2_l3600 {r : Nat}
    {M : Matrix (Fin 14399 → Bool) (Fin 14399 → Bool) ℝ}
    (hM : IsRhoExtensionUDISJ 14399 2 M) (hrk : HasNonnegRank M r) : 19 ≤ r := by
  have h := bfps15_theorem5_explicit (n := 14399) (ρ := 2) (by decide) (by norm_num) hM hrk
  have hnum : (18 : ℝ) < (1 / (4 * (2 : ℝ) * (2 * (((14399 + 1) / 4 : Nat) : ℝ) + 1))) *
      (2 : ℝ) ^ ((((14399 + 1) / 4 : Nat) : ℝ) / (45 * (2 : ℝ) ^ 2)) := by
    norm_num
  have hlt : (18 : ℝ) < (r : ℝ) := lt_of_lt_of_le hnum h
  have hnat : 18 < r := by exact_mod_cast hlt
  omega

end Theorem5UDISJShifts

end PNP.BFPS15HighErrorRazborovUDISJCore
