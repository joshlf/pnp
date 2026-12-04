/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DFKO07BoundedFourierTailCore
import PNP.DFKO07LowDegreeJuntaApproxCore
import PNP.DFKO07FourierTailJuntaTheorem
import PNP.GKKRWHypercontractivityKKLCore
import PNP.RazTalAC0FourierTailCore
import PNP.XORCommFourierSparsityCore
import PNP.NonnegativeJuntasGLMWZAtlas
import PNP.AC0ParityLowerBound

/-!
# Bounded Fourier Tails, Junta Structure, & Cross-Complexity Atlas (DFKO 2007)

This atlas integrates the complete mechanization of Dinur, Friedgut, Kindler, and O'Donnell,
*On the Fourier tails of bounded functions over the discrete cube*, Israel J. Math.
160(1):389–412 (2007), `doi:10.1007/s11856-007-0068-9` (preliminary version: *STOC 2006*),
with five neighboring Fourier, junta, and circuit-complexity pillars in this repository.

## Cross-Module Bridges

1. **Bonami–Beckner Hypercontractivity & KKL Level-`k` Bound (`PNP.GKKRWHypercontractivityKKLCore`):**
   Bridges `GKKRWHypercontractivityKKLCore.fourierCount` and `levelWeight` for indicator sets
   `1_A` to `DFKO07BoundedFourierTailCore.fourierHat` (`levelWeight A k = 4^n ∑_{|s| = k} f̂(s)²`),
   and combines the KKL level-`k` Fourier energy bound (`kkl_level_k_bound`) with DFKO07
   junta approximation on `[-1, 1]`-bounded indicators (`gkkrw_kkl_vs_dfko07_indicator_bridge`).
2. **`AC⁰` `L₁` Fourier Tails vs. Bounded `L₂` Fourier Tails (`PNP.RazTalAC0FourierTailCore`):**
   Proves exact correspondence between `RazTalAC0FourierTailCore.fourierChar`/`fourierCoeff`
   (indexed by `Finset (Fin n)`) and `chi`/`fourierHat` (indexed by `Fin n → Bool`), derives the
   level-`k` `L₂`-vs-`L₁` inequality `∑_{|s| = k} f̂(s)² ≤ (fourierL1Level f k)²`, and pairs the
   Raz–Tal `AC⁰` level-2 `L₁` bound (`ac0_fourier_l1_level2_bound`) with the DFKO07 bounded `L₂`
   tail-to-junta theorem (`raztal_ac0_l1_vs_dfko07_l2_bridge`).
3. **Fourier Sparsity & XOR Communication Rank (`PNP.XORCommFourierSparsityCore`):**
   Proves exact identity between `XORCommFourierSparsityCore.walshCharF ℝ`/`fourierCoeff ℝ` and
   `chi`/`fourierHat`, shows every `J`-junta has Fourier sparsity at most `2^|J|`, and combines
   `xorMatrix_rank_eq_fourierSparsity` with DFKO07 to deduce that every bounded `f` with
   `W^{>k}[f] < dfkoMainThreshold k δ` is `δ`-close in `L²` to a bounded junta whose real XOR
   communication matrix has dimension-free rank `≤ 2^{dfkoMainJuntaSize k δ}`
   (`dfko07_tail_implies_low_xor_rank_approx`).
4. **Conical/Nonnegative Juntas vs. Bounded Fourier Juntas (`PNP.NonnegativeJuntasGLMWZAtlas`):**
   Contrasts GLMWZ nonnegative-rank-to-conical-junta lifting and LP extension-complexity bounds
   (`glmwz_nonneg_juntas_headline`) with DFKO07 `L²` bounded-range and Boolean junta approximation
   (`nonnegative_juntas_vs_dfko07_fourier_juntas_bridge`).
5. **`PARITY ∉ AC⁰` & Maximal Degree-`n` Tail Contrast (`PNP.AC0ParityLowerBound`):**
   Proves exact pointwise identity `parityFn n x = sgn (AC0ParityLowerBound.parityVec x)` and
   unites `AC0ParityLowerBound.parity_not_in_AC0` with `fourierTail_parityFn_lt`
   (`W^{>k}[PARITY_n] = 1` for all `k < n`) and `l2DistSq_parityFn_junta_ge`
   (`ac0_parity_vs_dfko07_full_tail_bridge`).

## Honest Scope, Exact Constants, & Prior-Art Credit

- **Exact proved bounds vs. sharpest paper exponents:**
  - *Exact degree-`k` Boolean juntas (`ε = 0`):* `dfko07_exact_degree_k_boolean_is_junta` proves
    `|J| ≤ k · 2^{k - 1}` via Boolean-cube Schwartz–Zippel (`nisan_szegedy_relevant_vars_le`),
    matching Nisan–Szegedy (1994) up to the leading factor; later `O(2^k)` constant-factor
    refinements (Chiarelli–Hatami–Saks / Wellens) are out of scope.
  - *Degree-`1` bounded Fourier tails:* `dfko07_deg1_far_from_juntas_exp_tail` proves an explicit
    exponential tail lower bound `W^{>1}[f] ≥ 72^{-(⌈256 / δ⌉ + 2)}` and polynomial junta size
    `O(1 / δ⁴)` (via `dfkoJuntaSize 1 (δ / 2)`), matching the `exp(-Θ(1 / δ))` scaling of clipped
    Gaussians up to the constant in the exponent.
  - *General degree-`k` bounded Fourier tails (`k ≥ 1`):* `dfko07_bounded_tail_implies_junta_approx`
    and `dfko07_far_from_juntas_tail_lower_bound` prove completely dimension-free, strictly
    positive thresholds `dfkoMainThreshold k δ > 0` and junta sizes `dfkoMainJuntaSize k δ`
    independent of the ambient dimension `n`, together with the all-`ε` scaled bound
    `dfko07_bounded_all_tail_junta_approx`. Because the inductive decoupling proof iterates
    hypercontractive Paley–Zygmund and Markov bounds across `k - 1` steps, the recursive constants
    in `dfkoMeanZeroParams` are tower-type in `k` rather than the sharper `O(ε)`-closeness and
    `exp(-O(k² log k))` threshold of Dinur–Friedgut–Kindler–O'Donnell (2007) or Bourgain's
    `O(k^{-1/2 - δ})` noise-sensitivity refinement; those sharper paper exponents are outside the
    scope of this formalization.
- **Prior-art credit:**
  This development builds on Mathlib's finite-sum, `L^p`, and algebra libraries and acknowledges
  existing Lean 4 formalizations of Boolean-function junta theorems in `cslib-frontier` (including
  `FriedgutJunta` and KKL-style influence results). The specific contribution of this four-module
  development is the Dinur–Friedgut–Kindler–O'Donnell (2007) bounded-range (`|f| ≤ 1`)
  real-valued Fourier-tail-to-junta theorem (which applies to arbitrary `[-1, 1]`-valued
  functions rather than only `{±1}`-valued Boolean functions), the normalized linear-sum
  unboundedness necessity counterexample (`dfko07_boundedness_necessary`), the exact Nisan–Szegedy
  and balanced Tribes tail witnesses, and the five cross-module bridges packaged below.
-/

set_option autoImplicit false

namespace PNP.BoundedFourierTailsDFKO07Atlas

open Finset
open PNP.GKKRWHypercontractivityKKLCore
open PNP.DFKO07BoundedFourierTailCore
open PNP.DFKO07LowDegreeJuntaApproxCore
open PNP.DFKO07FourierTailJuntaTheorem

/-! ## Section 1: Bridge to `PNP.GKKRWHypercontractivityKKLCore` (KKL level-`k` bound) -/

/-- Exact bridge between `GKKRWHypercontractivityKKLCore.fourierCount` and `fourierHat` of the
indicator function `1_A`. -/
theorem gkkrw_fourierCount_eq_two_pow_mul_fourierHat {n : ℕ} (A : Finset (Fin n → Bool))
    (s : Fin n → Bool) :
    fourierCount A s = (2 : ℝ) ^ n * fourierHat (fun x => if x ∈ A then (1 : ℝ) else 0) s := by
  unfold fourierCount fourierHat unifExpect
  have hsum : ∑ x : Fin n → Bool, (if x ∈ A then (1 : ℝ) else 0) * chi s x =
      ∑ x ∈ A, chi s x := by
    simp [ite_mul, Finset.sum_ite_mem]
  rw [hsum]
  have hpos : (2 : ℝ) ^ n ≠ 0 := ne_of_gt (two_pow_pos n)
  field_simp

/-- Exact bridge between `GKKRWHypercontractivityKKLCore.levelWeight A k` and the level-`k`
normalized Fourier weight `∑_{|s| = k} (1_A)̂(s)²`. -/
theorem gkkrw_levelWeight_eq_four_pow_mul_level_sq {n : ℕ} (A : Finset (Fin n → Bool)) (k : ℕ) :
    levelWeight A k =
      (4 : ℝ) ^ n *
        ∑ s : Fin n → Bool,
          if wt s = k then fourierHat (fun x => if x ∈ A then (1 : ℝ) else 0) s ^ 2 else 0 := by
  unfold levelWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  split_ifs
  · rw [gkkrw_fourierCount_eq_two_pow_mul_fourierHat, mul_pow]
    have h4 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [h4]
  · ring

/-- **KKL Level-`k` vs. DFKO07 Indicator Bridge:**
every subset `A ⊆ {0,1}^n` has `[-1, 1]`-bounded indicator `1_A`, so:
1. If `|A| ≥ 2^{n - C}` and `1 ≤ k`, KKL (`kkl_level_k_bound`) bounds the normalized level-`k`
   Fourier weight `∑_{|s| = k} (1_A)̂(s)² ≤ (|A| / 2^n)² · (2 (2 C / k + 1))^k`.
2. If `W^{>k}[1_A] < dfkoMainThreshold k δ`, DFKO07 produces a bounded `J`-junta with
   `|J| ≤ dfkoMainJuntaSize k δ` strictly `δ`-close in `L²` to `1_A`. -/
theorem gkkrw_kkl_vs_dfko07_indicator_bridge {n k C : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (A : Finset (Fin n → Bool)) :
    let indA : (Fin n → Bool) → ℝ := fun x => if x ∈ A then 1 else 0
    (((2 : ℝ) ^ n ≤ (2 : ℝ) ^ C * A.card) →
      ∑ s : Fin n → Bool, (if wt s = k then fourierHat indA s ^ 2 else 0) ≤
        ((A.card : ℝ) / (2 : ℝ) ^ n) ^ 2 * (2 * (2 * (C : ℝ) / k + 1)) ^ k) ∧
    (fourierTail k indA < dfkoMainThreshold k δ →
      ∃ J : Finset (Fin n),
        J.card ≤ dfkoMainJuntaSize k δ ∧
        IsJunta J (condExpect J indA) ∧
        l2DistSq indA (condExpect J indA) < δ) := by
  let indA : (Fin n → Bool) → ℝ := fun x => if x ∈ A then 1 else 0
  have hind_bdd : ∀ x, |indA x| ≤ 1 := fun x => by
    simp only [indA]; split_ifs <;> norm_num
  constructor
  · intro hdens
    have hkkl := kkl_level_k_bound A k C hk hdens
    rw [gkkrw_levelWeight_eq_four_pow_mul_level_sq A k] at hkkl
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have h4sq : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [div_pow, h4sq]
    have hdiv := (le_div_iff₀' h4pos).mpr hkkl
    have hrhs : (A.card : ℝ) ^ 2 * (2 * (2 * (C : ℝ) / k + 1)) ^ k / (4 : ℝ) ^ n =
        (A.card : ℝ) ^ 2 / (4 : ℝ) ^ n * (2 * (2 * (C : ℝ) / k + 1)) ^ k := by ring
    linarith
  · intro htail
    obtain ⟨J, hcard, hjunta, _, _, hdist⟩ :=
      dfko07_bounded_tail_implies_junta_approx hk hδ hind_bdd htail
    exact ⟨J, hcard, hjunta, hdist⟩

/-! ## Section 2: Bridge to `PNP.RazTalAC0FourierTailCore` (`AC⁰` `L₁` vs. bounded `L₂` tails) -/

/-- Exact character bridge: `RazTalAC0FourierTailCore.fourierChar S x = chi (fun i => decide (i ∈ S)) x`. -/
theorem raztal_fourierChar_eq_chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    PNP.RazTalAC0FourierTailCore.fourierChar S x = chi (fun i => decide (i ∈ S)) x := by
  unfold PNP.RazTalAC0FourierTailCore.fourierChar chi
  have hrew : ∏ i : Fin n, sgn (decide (i ∈ S) && x i) =
      ∏ i : Fin n, if i ∈ S then PNP.ForrelationQuantumQueryCore.boolSign (x i) else 1 := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ S
    · cases x i <;> simp [hi, sgn, PNP.ForrelationQuantumQueryCore.boolSign]
    · simp [hi, sgn]
  rw [hrew, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Exact Fourier coefficient bridge between `RazTalAC0FourierTailCore.fourierCoeff` and
`DFKO07BoundedFourierTailCore.fourierHat`. -/
theorem raztal_fourierCoeff_eq_fourierHat {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    PNP.RazTalAC0FourierTailCore.fourierCoeff f S =
      fourierHat f (fun i => decide (i ∈ S)) := by
  unfold PNP.RazTalAC0FourierTailCore.fourierCoeff PNP.ForrelationQuantumQueryCore.uniformExpect
    fourierHat unifExpect
  simp_rw [raztal_fourierChar_eq_chi]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [inv_mul_eq_div]

/-- Exact level-`k` `L₂`-vs-`L₁` bridge: the level-`k` Fourier `L₂` weight is bounded above by the
square of `RazTalAC0FourierTailCore.fourierL1Level f k`. -/
theorem level_l2_le_sq_raztal_fourierL1Level {n : ℕ} (f : (Fin n → Bool) → ℝ) (k : ℕ) :
    (∑ s : Fin n → Bool, if wt s = k then fourierHat f s ^ 2 else 0) ≤
      PNP.RazTalAC0FourierTailCore.fourierL1Level f k ^ 2 := by
  -- Bijection between `s : Fin n → Bool` and `S : Finset (Fin n)` via `s ↦ {i | s i = true}`.
  let toSet : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun s => Finset.univ.filter (fun i => s i = true)
      invFun := fun S => fun i => decide (i ∈ S)
      left_inv := fun s => by funext i; cases h : s i <;> simp [h]
      right_inv := fun S => by ext i; simp }
  have hwt_card : ∀ s : Fin n → Bool, wt s = (toSet s).card := by
    intro s
    unfold wt
    simp [toSet, Finset.sum_boole]
  have hhat_eq : ∀ S : Finset (Fin n),
      fourierHat f (toSet.symm S) = PNP.RazTalAC0FourierTailCore.fourierCoeff f S := by
    intro S
    exact (raztal_fourierCoeff_eq_fourierHat f S).symm
  have hsum_eq : (∑ s : Fin n → Bool, if wt s = k then fourierHat f s ^ 2 else 0) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
        |PNP.RazTalAC0FourierTailCore.fourierCoeff f S| ^ 2 := by
    rw [← Equiv.sum_comp toSet.symm]
    have hrew : ∀ S : Finset (Fin n),
        (if wt (toSet.symm S) = k then fourierHat f (toSet.symm S) ^ 2 else 0) =
          if S.card = k then |PNP.RazTalAC0FourierTailCore.fourierCoeff f S| ^ 2 else 0 := by
      intro S
      rw [hwt_card, Equiv.apply_symm_apply, hhat_eq, sq_abs]
    simp_rw [hrew]
    rw [← Finset.sum_filter]
  rw [hsum_eq]
  unfold PNP.RazTalAC0FourierTailCore.fourierL1Level
  -- Elementary inequality: `∑ a_i^2 ≤ (∑ a_i)^2` for nonnegative `a_i`.
  have hsq_le : ∀ (u : Finset (Finset (Fin n))) (a : Finset (Fin n) → ℝ),
      (∀ x ∈ u, 0 ≤ a x) →
      ∑ x ∈ u, a x ^ 2 ≤ (∑ x ∈ u, a x) ^ 2 := by
    intro u a ha
    classical
    induction u using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
      have hs0 : 0 ≤ ∑ y ∈ s, a y :=
        Finset.sum_nonneg (fun y hy => ha y (Finset.mem_insert_of_mem hy))
      have hih := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy))
      nlinarith
  exact hsq_le _ (fun S => |PNP.RazTalAC0FourierTailCore.fourierCoeff f S|)
    (fun _ _ => abs_nonneg _)

/-- **Raz–Tal `AC⁰` `L₁` vs. DFKO07 Bounded `L₂` Fourier-Tail Bridge:**
for every `AC⁰` formula `C : AC0Formula m` with real evaluation `f(x) = boolToReal (C.eval x)`:
1. Under the Raz–Tal switching condition, `C` satisfies the `AC⁰` level-2 `L₁` bound
   `fourierL1Level f 2 ≤ ac0L1Level2Bound d w S m`, hence also
   `∑_{|s| = 2} f̂(s)² ≤ (ac0L1Level2Bound d w S m)²`.
2. Because `|f x| ≤ 1` everywhere, DFKO07 applies directly to `f`: if `W^{>k}[f]` is below
   `dfkoMainThreshold k δ`, then `f` is `δ`-close in `L²` to a `dfkoMainJuntaSize k δ`-junta. -/
theorem raztal_ac0_l1_vs_dfko07_l2_bridge {m d w S k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (C : PNP.RazTalAC0FourierTailCore.AC0Formula m) :
    let f : (Fin m → Bool) → ℝ := fun x => PNP.RazTalAC0FourierTailCore.boolToReal (C.eval x)
    ((C.depth ≤ d → C.bottomWidth ≤ w → C.gateCount ≤ S →
        4 * (32 * PNP.RazTalAC0FourierTailCore.switchingDepthParam d w S m) ^ d ≤ m →
        PNP.RazTalAC0FourierTailCore.fourierL1Level f 2 ≤
          PNP.RazTalAC0FourierTailCore.ac0L1Level2Bound d w S m ∧
        (∑ s : Fin m → Bool, if wt s = 2 then fourierHat f s ^ 2 else 0) ≤
          PNP.RazTalAC0FourierTailCore.ac0L1Level2Bound d w S m ^ 2)) ∧
    (fourierTail k f < dfkoMainThreshold k δ →
      ∃ J : Finset (Fin m),
        J.card ≤ dfkoMainJuntaSize k δ ∧
        IsJunta J (condExpect J f) ∧
        l2DistSq f (condExpect J f) < δ) := by
  let f : (Fin m → Bool) → ℝ := fun x => PNP.RazTalAC0FourierTailCore.boolToReal (C.eval x)
  have hf_bdd : ∀ x, |f x| ≤ 1 := fun x =>
    PNP.RazTalAC0FourierTailCore.abs_boolToReal_le_one (C.eval x)
  constructor
  · intro hd hw hS hm
    have hl1 := PNP.RazTalAC0FourierTailCore.ac0_fourier_l1_level2_bound C hd hw hS hm
    refine ⟨hl1, ?_⟩
    have hl2 := level_l2_le_sq_raztal_fourierL1Level f 2
    have hnonneg := PNP.RazTalAC0FourierTailCore.fourierL1Level_nonneg f 2
    exact hl2.trans (pow_le_pow_left₀ hnonneg hl1 2)
  · intro htail
    obtain ⟨J, hcard, hjunta, _, _, hdist⟩ :=
      dfko07_bounded_tail_implies_junta_approx hk hδ hf_bdd htail
    exact ⟨J, hcard, hjunta, hdist⟩

/-! ## Section 3: Bridge to `PNP.XORCommFourierSparsityCore` (spectral rank = Fourier sparsity) -/

/-- Exact character bridge: `XORCommFourierSparsityCore.walshCharF ℝ S x = chi S x`. -/
theorem xorcomm_walshChar_eq_chi {n : ℕ} (S x : Fin n → Bool) :
    PNP.XORCommFourierSparsityCore.walshCharF ℝ S x = chi S x := by
  have hgen : ∀ u : Finset (Fin n),
      PNP.XORCommFourierSparsityCore.walshSignF ℝ
        (decide ((∑ i ∈ u, PNP.XORCommFourierSparsityCore.vecZMod S i *
          PNP.XORCommFourierSparsityCore.vecZMod x i) = 1)) =
      ∏ i ∈ u, sgn (S i && x i) := by
    intro u
    classical
    induction u using Finset.induction_on with
    | empty =>
      simp [PNP.XORCommFourierSparsityCore.walshSignF]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
      have hadd : ∀ u₁ u₂ : ZMod 2,
          decide (u₁ + u₂ = 1) = xor (decide (u₁ = 1)) (decide (u₂ = 1)) := by
        intro u₁ u₂; fin_cases u₁ <;> fin_cases u₂ <;> decide
      rw [hadd, PNP.XORCommFourierSparsityCore.walshSignF_xor]
      congr 1
      cases hSa : S a <;> cases hxa : x a <;>
        simp [hSa, hxa, PNP.XORCommFourierSparsityCore.vecZMod,
          PNP.XORCommFourierSparsityCore.walshSignF, sgn]
  unfold PNP.XORCommFourierSparsityCore.walshCharF PNP.XORCommFourierSparsityCore.f2Dot
    dotProduct chi
  exact hgen Finset.univ

/-- Exact Fourier coefficient bridge: `XORCommFourierSparsityCore.fourierCoeff ℝ g S = fourierHat g S`. -/
theorem xorcomm_fourierCoeff_eq_fourierHat {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Fin n → Bool) :
    PNP.XORCommFourierSparsityCore.fourierCoeff ℝ g S = fourierHat g S := by
  unfold PNP.XORCommFourierSparsityCore.fourierCoeff fourierHat unifExpect
  simp_rw [xorcomm_walshChar_eq_chi]
  rw [inv_mul_eq_div]

/-- Every `J`-junta has Fourier sparsity at most `2^|J|`. -/
theorem junta_fourierSparsity_le_two_pow {n : ℕ} {J : Finset (Fin n)} {g : (Fin n → Bool) → ℝ}
    (hg : IsJunta J g) :
    PNP.XORCommFourierSparsityCore.fourierSparsity ℝ g ≤ 2 ^ J.card := by
  classical
  have hsupp := (isJunta_iff_fourierHat_supported J g).mp hg
  let e := subsetSplitEquiv J
  let restrictJ : (Fin n → Bool) → (Fin J.card → Bool) := fun s a => s (e (Sum.inl a))
  have hinj : Set.InjOn restrictJ
      (PNP.XORCommFourierSparsityCore.fourierSupport ℝ g : Set (Fin n → Bool)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 : fourierHat g s₁ ≠ 0 := by
      rw [← xorcomm_fourierCoeff_eq_fourierHat]
      exact (Finset.mem_filter.mp hs₁).2
    have h2 : fourierHat g s₂ ≠ 0 := by
      rw [← xorcomm_fourierCoeff_eq_fourierHat]
      exact (Finset.mem_filter.mp hs₂).2
    have hsub1 : ∀ i, s₁ i = true → i ∈ J := by
      by_contra hnot; exact h1 (hsupp s₁ hnot)
    have hsub2 : ∀ i, s₂ i = true → i ∈ J := by
      by_contra hnot; exact h2 (hsupp s₂ hnot)
    funext i
    cases hs : e.symm i with
    | inl a =>
      have hi : e (Sum.inl a) = i := by simpa [hs] using e.apply_symm_apply i
      have h := congrFun heq a
      simpa [restrictJ, hi] using h
    | inr b =>
      have hi : e (Sum.inr b) = i := by simpa [hs] using e.apply_symm_apply i
      have hnotJ : i ∉ J := hi ▸ subsetSplitEquiv_inr_not_mem J b
      have hf1 : s₁ i = false := by
        cases h : s₁ i; rfl; exact False.elim (hnotJ (hsub1 i h))
      have hf2 : s₂ i = false := by
        cases h : s₂ i; rfl; exact False.elim (hnotJ (hsub2 i h))
      rw [hf1, hf2]
  have hcard_le : (PNP.XORCommFourierSparsityCore.fourierSupport ℝ g).card ≤
      ((PNP.XORCommFourierSparsityCore.fourierSupport ℝ g).image restrictJ).card :=
    le_of_eq (Finset.card_image_of_injOn hinj).symm
  have himg_le : ((PNP.XORCommFourierSparsityCore.fourierSupport ℝ g).image restrictJ).card ≤
      (Finset.univ : Finset (Fin J.card → Bool)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  have huniv : (Finset.univ : Finset (Fin J.card → Bool)).card = 2 ^ J.card := by simp
  exact hcard_le.trans (himg_le.trans (le_of_eq huniv))

/-- **DFKO07 Tail-to-Low-XOR-Rank Approximation Bridge:**
every bounded `f : {0,1}^n → [-1, 1]` with `W^{>k}[f] < dfkoMainThreshold k δ` is strictly
`δ`-close in `L²` to a bounded `J`-junta `g_J` whose real XOR communication matrix has
dimension-free rank `rank(M_{g_J ∘ ⊕}) ≤ 2^{dfkoMainJuntaSize k δ}`. -/
theorem dfko07_tail_implies_low_xor_rank_approx {n k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (htail : fourierTail k f < dfkoMainThreshold k δ) :
    ∃ J : Finset (Fin n),
      J.card ≤ dfkoMainJuntaSize k δ ∧
      IsJunta J (condExpect J f) ∧
      l2DistSq f (condExpect J f) < δ ∧
      (PNP.XORCommFourierSparsityCore.xorMatrix (condExpect J f)).rank ≤
        2 ^ dfkoMainJuntaSize k δ := by
  obtain ⟨J, hcard, hjunta, _, _, hdist⟩ :=
    dfko07_bounded_tail_implies_junta_approx hk hδ hf htail
  have hrank : (PNP.XORCommFourierSparsityCore.xorMatrix (condExpect J f)).rank =
      PNP.XORCommFourierSparsityCore.fourierSparsity ℝ (condExpect J f) :=
    PNP.XORCommFourierSparsityCore.xorMatrix_rank_eq_fourierSparsity (F := ℝ) (by norm_num) _
  have hsp : PNP.XORCommFourierSparsityCore.fourierSparsity ℝ (condExpect J f) ≤ 2 ^ J.card :=
    junta_fourierSparsity_le_two_pow hjunta
  have hpow : 2 ^ J.card ≤ 2 ^ dfkoMainJuntaSize k δ :=
    Nat.pow_le_pow_right (by norm_num) hcard
  exact ⟨J, hcard, hjunta, hdist, by omega⟩

/-! ## Section 4: Bridge to `PNP.NonnegativeJuntasGLMWZAtlas` (conical vs. Fourier juntas) -/

/-- **Conical/Nonnegative Juntas (GLMWZ) vs. Bounded Fourier Juntas (DFKO07) Contrast Bridge:**
unites the GLMWZ nonnegative-rank-to-conical-junta lifting headline with DFKO07's bounded-range
and Boolean Fourier-tail junta theorems. -/
theorem nonnegative_juntas_vs_dfko07_fourier_juntas_bridge :
    (∀ (N M r : Nat) (f : PNP.FiniteSearch.Assignment N → Bool),
      1 ≤ N → 256 * N ≤ M →
      PNP.ConicalJuntaAndNonnegRankCore.HasNonnegRank
        (PNP.ConicalJuntaAndNonnegRankCore.commMatrix ℝ
          (PNP.DeterministicQueryLiftingCore.liftedFn f (M ^ 5))) r →
      ∃ d : Nat,
        PNP.ConicalJuntaAndNonnegRankCore.HasZeroOnZerosApproxConicalDeg f (1 / 3 : ℝ) d ∧
        d * Nat.log 2 M ≤ Nat.log 2 (r + 1) + 8) ∧
    (∀ {n k : ℕ} (_hk : 1 ≤ k) {δ : ℝ} (_hδ : 0 < δ) {f : (Fin n → Bool) → ℝ},
      (∀ x, |f x| ≤ 1) →
      fourierTail k f < dfkoMainThreshold k δ →
      ∃ J : Finset (Fin n),
        J.card ≤ dfkoMainJuntaSize k δ ∧
        IsJunta J (condExpect J f) ∧
        l2DistSq f (condExpect J f) < δ) ∧
    (∀ {n k : ℕ} {f : (Fin n → Bool) → ℝ},
      (∀ x, f x = 1 ∨ f x = -1) →
      fourierTail k f = 0 →
      ∃ J : Finset (Fin n), J.card ≤ k * 2 ^ (k - 1) ∧ IsJunta J f) := by
  refine ⟨PNP.NonnegativeJuntasGLMWZAtlas.glmwz_nonneg_juntas_headline.1, ?_, ?_⟩
  · intro n k hk δ hδ f hf htail
    obtain ⟨J, hcard, hjunta, _, _, hdist⟩ :=
      dfko07_bounded_tail_implies_junta_approx hk hδ hf htail
    exact ⟨J, hcard, hjunta, hdist⟩
  · intro n k f hbool htail
    exact dfko07_exact_degree_k_boolean_is_junta hbool htail

/-! ## Section 5: Bridge to `PNP.AC0ParityLowerBound` (`PARITY ∉ AC⁰` & full degree-`n` tail) -/

/-- Sign homomorphism for Boolean `xor`: `sgn (xor a b) = sgn a * sgn b`. -/
theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

/-- Exact sign bridge: `parityFn n x = sgn (AC0ParityLowerBound.parityVec x)` for every `x`. -/
theorem parityFn_eq_sgn_parityVec :
    ∀ (n : ℕ) (x : Fin n → Bool),
      parityFn n x = sgn (PNP.AC0ParityLowerBound.parityVec x) := by
  intro n
  induction n with
  | zero =>
    intro x
    simp [parityFn, chi, PNP.AC0ParityLowerBound.parityVec, PNP.AC0ParityLowerBound.parityWord]
  | succ n ih =>
    intro x
    unfold parityFn chi
    rw [Fin.prod_univ_succ]
    simp only [Bool.true_and]
    unfold PNP.AC0ParityLowerBound.parityVec
    rw [List.ofFn_succ, PNP.AC0ParityLowerBound.parityWord_cons, sgn_xor]
    congr 1
    exact ih (fun i => x i.succ)

/-- **`PARITY ∉ AC⁰` & Maximal DFKO07 Fourier-Tail Bridge:**
unites the exact sign correspondence `parityFn n x = sgn (parityVec x)` with:
1. `AC0ParityLowerBound.parity_not_in_AC0` (no polynomial-size constant-depth `AC⁰` circuit family
   computes `parityWord`), and
2. maximal degree-`> k` Fourier tail (`W^{>k}[PARITY_n] = 1` for all `k < n`) and maximal
   `< n`-junta `L²` distance (`1 ≤ ‖PARITY_n - g‖₂²`). -/
theorem ac0_parity_vs_dfko07_full_tail_bridge :
    (∀ (n : ℕ) (x : Fin n → Bool), parityFn n x = sgn (PNP.AC0ParityLowerBound.parityVec x)) ∧
    (∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) →
      (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          (C n).eval x = PNP.AC0ParityLowerBound.parityWord x)) ∧
    (∀ {n k : ℕ}, k < n → fourierTail k (parityFn n) = 1) ∧
    (∀ {n : ℕ} {J : Finset (Fin n)}, J.card < n →
      ∀ g : (Fin n → Bool) → ℝ, IsJunta J g → 1 ≤ l2DistSq (parityFn n) g) :=
  ⟨parityFn_eq_sgn_parityVec,
   PNP.AC0ParityLowerBound.parity_not_in_AC0,
   fun hk => fourierTail_parityFn_lt hk,
   fun hJ _ hg => l2DistSq_parityFn_junta_ge hJ hg⟩

/-! ## Section 6: Grand DFKO07 Atlas Package -/

/-- Complete **Bounded Fourier Tails & Junta Structure Grand Atlas (DFKO 2007)** bundling
flagship bounded/Boolean theorems, necessity/sharpness witnesses, and all five cross-module
bridges. -/
structure BoundedFourierTailsDFKO07AtlasPackage : Prop where
  boundedTailToJunta :
    ∀ {n k : ℕ}, 1 ≤ k → ∀ {δ : ℝ}, 0 < δ → ∀ {f : (Fin n → Bool) → ℝ},
      (∀ x, |f x| ≤ 1) →
      fourierTail k f < dfkoMainThreshold k δ →
      ∃ J : Finset (Fin n),
        J.card ≤ dfkoMainJuntaSize k δ ∧
        IsJunta J (condExpect J f) ∧
        (∀ x, |condExpect J f x| ≤ 1) ∧
        fourierTail k (condExpect J f) ≤ fourierTail k f ∧
        l2DistSq f (condExpect J f) < δ
  farFromJuntasTailLB :
    ∀ {n k : ℕ}, 1 ≤ k → ∀ {δ : ℝ}, 0 < δ → ∀ {f : (Fin n → Bool) → ℝ},
      (∀ x, |f x| ≤ 1) →
      (∀ J : Finset (Fin n), J.card ≤ dfkoMainJuntaSize k δ →
        ∀ g : (Fin n → Bool) → ℝ, IsJunta J g → δ ≤ l2DistSq f g) →
      dfkoMainThreshold k δ ≤ fourierTail k f
  deg1ExpTailLB :
    ∀ {n : ℕ} {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {f : (Fin n → Bool) → ℝ},
      (∀ x, |f x| ≤ 1) →
      (∀ J : Finset (Fin n), J.card ≤ dfkoMainJuntaSize 1 δ →
        ∀ g : (Fin n → Bool) → ℝ, IsJunta J g → δ ≤ l2DistSq f g) →
      (1 / 72 : ℝ) ^ (Nat.ceil (256 / δ) + 2) ≤ fourierTail 1 f
  booleanTailToBooleanJunta :
    ∀ {n k : ℕ}, 1 ≤ k → ∀ {δ : ℝ}, 0 < δ → ∀ {f : (Fin n → Bool) → ℝ},
      (∀ x, f x = 1 ∨ f x = -1) →
      fourierTail k f < dfkoMainThreshold k δ →
      ∃ (J : Finset (Fin n)) (h : (Fin n → Bool) → ℝ),
        J.card ≤ dfkoMainJuntaSize k δ ∧
        IsJunta J h ∧
        (∀ x, h x = 1 ∨ h x = -1) ∧
        prob (fun x => h x ≠ f x) < δ ∧
        l2DistSq f h < 4 * δ
  exactDegKBooleanJunta :
    ∀ {n k : ℕ} {f : (Fin n → Bool) → ℝ},
      (∀ x, f x = 1 ∨ f x = -1) →
      fourierTail k f = 0 →
      ∃ J : Finset (Fin n), J.card ≤ k * 2 ^ (k - 1) ∧ IsJunta J f
  boundednessNecessary :
    ∀ (J_max : ℕ) {δ : ℝ}, δ < 1 →
      ∃ (n : ℕ) (f : (Fin n → Bool) → ℝ),
        l2NormSq f = 1 ∧
        fourierTail 1 f = 0 ∧
        ∀ J : Finset (Fin n), J.card ≤ J_max →
          ∀ g : (Fin n → Bool) → ℝ, IsJunta J g → δ ≤ l2DistSq f g
  lowInfTribesWitness :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {η : ℝ}, 0 < η →
      ∃ w : ℕ, 1 ≤ w ∧
        (∀ i : Fin (2 ^ w * w), coordInf i (tribesFn (2 ^ w) w) < η) ∧
        dfkoMainThreshold k (1 / 12) ≤ fourierTail k (tribesFn (2 ^ w) w)
  xorLowRankBridge :
    ∀ {n k : ℕ}, 1 ≤ k → ∀ {δ : ℝ}, 0 < δ → ∀ {f : (Fin n → Bool) → ℝ},
      (∀ x, |f x| ≤ 1) →
      fourierTail k f < dfkoMainThreshold k δ →
      ∃ J : Finset (Fin n),
        J.card ≤ dfkoMainJuntaSize k δ ∧
        IsJunta J (condExpect J f) ∧
        l2DistSq f (condExpect J f) < δ ∧
        (PNP.XORCommFourierSparsityCore.xorMatrix (condExpect J f)).rank ≤
          2 ^ dfkoMainJuntaSize k δ
  glmwzAtlas : PNP.NonnegativeJuntasGLMWZAtlas.NonnegativeJuntasGLMWZGrandAtlasPackage
  ac0ParityNotInAC0 :
    ∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) →
      (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          (C n).eval x = PNP.AC0ParityLowerBound.parityWord x)

/-- **Master DFKO07 Bounded Fourier Tails Grand Atlas (`bounded_fourier_tails_dfko07_grand_atlas`):**
witnesses `BoundedFourierTailsDFKO07AtlasPackage` over standard Lean axioms only. -/
theorem bounded_fourier_tails_dfko07_grand_atlas : BoundedFourierTailsDFKO07AtlasPackage where
  boundedTailToJunta := @dfko07_bounded_tail_implies_junta_approx
  farFromJuntasTailLB := @dfko07_far_from_juntas_tail_lower_bound
  deg1ExpTailLB := @dfko07_deg1_far_from_juntas_exp_tail
  booleanTailToBooleanJunta := by
    intro _ _ hk _ hδ _ hbool htail
    obtain ⟨J, h, hcard, hj, hb, _, _, hham, hl2⟩ :=
      dfko07_boolean_tail_to_boolean_junta hk hδ hbool htail
    exact ⟨J, h, hcard, hj, hb, hham, hl2⟩
  exactDegKBooleanJunta := @dfko07_exact_degree_k_boolean_is_junta
  boundednessNecessary := @dfko07_boundedness_necessary
  lowInfTribesWitness := @dfko07_low_inf_tribes_tail_witness
  xorLowRankBridge := @dfko07_tail_implies_low_xor_rank_approx
  glmwzAtlas := PNP.NonnegativeJuntasGLMWZAtlas.nonnegative_juntas_glmwz16_grand_atlas
  ac0ParityNotInAC0 := PNP.AC0ParityLowerBound.parity_not_in_AC0

end PNP.BoundedFourierTailsDFKO07Atlas
