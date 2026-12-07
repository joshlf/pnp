/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Raz99OrthogonalProjectionMeasureCore
import PNP.DeterministicQueryLiftingCore
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Interactive Classical Lower Bounds and the Quantum–Classical Separation for Raz's Problem

This module proves classical lower bounds against arbitrary multi-round interactive protocols for
Raz's promise problem (Ran Raz, *Exponential Separation of Quantum and Classical Communication
Complexity*, STOC 1999, `doi:10.1145/301250.301343`) and pairs them with the
`2 ⌈log₂ d⌉`-qubit quantum protocol of `PNP.Raz99SubspacePromiseQuantumCore`.

## Protocol model

Deterministic protocols are the binary protocol trees `DetCommProtocol X Y Bool` of
`PNP.DeterministicQueryLiftingCore`, where Alice and Bob alternate arbitrarily and the cost is the
depth. A public-coin randomized protocol (`PublicCoinProtocol`) is a finite probability
distribution over such trees. Output `false` stands for Raz's answer `0` (`U x ∈ M₀`) and output
`true` for Raz's answer `1` (`U x ∈ M₁`).

## Results

1. **Rectangle induction (`diag_accept_le`).** If a protocol never answers `false` on a
   `true`-instance, then the set of diagonal pairs `(a_i, b_i)` on which it answers `false`
   splits into at most `leafCount` pieces, each free of "bad" cross pairs `(a_i, b_j)`.
2. **One-sided Yao averaging (`oneSided_lb`).** A public-coin protocol of cost `c` that never
   answers `false` on `true`-instances and answers `false` with probability `≥ 1 - ε` on each of
   `N` diagonal `false`-instances satisfies `(1 - ε) N ≤ 2^c K`, where `K` bounds bad-pair-free
   sets.
3. **The exponential separation (`raz99_interactive_quantum_vs_classical_sep`).** On the balanced
   sign-vector subfamily of Raz's problem in dimension `d = 8p` (`p` prime), Raz's quantum
   protocol uses `2 ⌈log₂ 8p⌉` qubits and never errs, while every interactive public-coin
   classical protocol with one-sided error `≤ 1/2` (never answering `M₀` on an `M₁`-instance)
   needs `3 · 432^p ≤ 4 (4p + 1) · 256^p · 2^c`; for `p ≥ 64` this forces `c ≥ p / 2 = d / 16`.
   The same bound holds for deterministic and zero-error protocols.
4. **The opposite one-sided error is cheap (`agreeCoinProtocol_twoSided`).** On the same subfamily,
   comparing `k` shared random coordinates costs `2k` bits, never errs on `M₀`-instances, and errs
   with probability `2^{-k}` on `M₁`-instances. Hence the discrete subfamily separates quantum
   from classical communication only for the error side used in item 3; Raz's two-sided theorem
   needs his continuous hard distribution.
5. **Two-sided corruption engine (`corruption_yao_lb`).** For arbitrary measures `μ₀, μ₁` on
   `false`- and `true`-instances satisfying the rectangle corruption inequality
   `μ₀(A × B) ≤ α μ₁(A × B) + β`, every public-coin protocol of cost `c` and two-sided error `ε`
   satisfies `μ₀(total) - (1 + α) ε (μ₀ + μ₁)(total) ≤ 2^c β`
   (`raz99_two_sided_lb_of_corruption` specializes it to Raz instances). This is the
   distributional framework in which Raz's analytic estimate on `S^{d-1} × O(d)` yields his
   `Ω(d^{1/4} / log d)` lower bound; that analytic estimate itself is not formalized here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.Raz99QuantumVsClassicalCommSep

open Finset
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.Raz99SubspacePromiseQuantumCore
open PNP.Raz99OrthogonalProjectionMeasureCore

/-! ## Section 1: Public-coin randomized protocols -/

/-- A public-coin randomized protocol: a finite coin space `R` carrying probability weights `w`,
and for each coin outcome a deterministic interactive protocol tree. -/
structure PublicCoinProtocol (X Y : Type) where
  -- The coin space.
  R : Type
  -- The coin space is finite.
  [fin : Fintype R]
  -- Probability weights of the coin outcomes.
  w : R → ℝ
  -- Weights are nonnegative.
  w_nonneg : ∀ r, 0 ≤ w r
  -- Weights sum to one.
  w_sum : ∑ r, w r = 1
  -- The deterministic protocol run on each coin outcome.
  prot : R → DetCommProtocol X Y Bool

attribute [instance] PublicCoinProtocol.fin

namespace PublicCoinProtocol

variable {X Y : Type}

/-- Every deterministic protocol run by the randomized protocol has cost at most `c`. -/
def CostLe (P : PublicCoinProtocol X Y) (c : ℕ) : Prop :=
  ∀ r, (P.prot r).ccCost ≤ c

/-- Probability that the randomized protocol outputs `o` on `(x, y)`. -/
noncomputable def prob (P : PublicCoinProtocol X Y) (x : X) (y : Y) (o : Bool) : ℝ :=
  ∑ r, if (P.prot r).eval x y = o then P.w r else 0

/-- Output probabilities are nonnegative. -/
theorem prob_nonneg (P : PublicCoinProtocol X Y) (x : X) (y : Y) (o : Bool) :
    0 ≤ P.prob x y o :=
  Finset.sum_nonneg fun r _ => by split_ifs <;> simp [P.w_nonneg r]

/-- The two output probabilities sum to one. -/
theorem prob_add (P : PublicCoinProtocol X Y) (x : X) (y : Y) :
    P.prob x y false + P.prob x y true = 1 := by
  unfold prob
  rw [← Finset.sum_add_distrib, ← P.w_sum]
  apply Finset.sum_congr rfl
  intro r _
  cases (P.prot r).eval x y <;> simp

/-- One-sided error `ε` on the `M₀` side: the protocol never answers `false` (`M₀`) on a
`true`-instance, and answers `false` with probability at least `1 - ε` on every
`false`-instance. -/
def OneSidedM0 (P : PublicCoinProtocol X Y) (Pr : X → Y → Bool → Prop) (ε : ℝ) : Prop :=
  (∀ r x y, Pr x y true → (P.prot r).eval x y = true) ∧
    ∀ x y, Pr x y false → 1 - ε ≤ P.prob x y false

/-- Two-sided error `ε`: on every promised `(x, y, b)` the wrong answer has probability at most
`ε`. -/
def TwoSided (P : PublicCoinProtocol X Y) (Pr : X → Y → Bool → Prop) (ε : ℝ) : Prop :=
  ∀ x y b, Pr x y b → P.prob x y (!b) ≤ ε

/-- A deterministic protocol, viewed as a randomized protocol with a single coin outcome. -/
def ofDet (π : DetCommProtocol X Y Bool) : PublicCoinProtocol X Y where
  R := Unit
  w _ := 1
  w_nonneg _ := zero_le_one
  w_sum := by simp
  prot _ := π

/-- The output probability of a deterministic protocol is `1` on its output. -/
theorem ofDet_prob (π : DetCommProtocol X Y Bool) (x : X) (y : Y) (o : Bool) :
    (ofDet π).prob x y o = if π.eval x y = o then 1 else 0 := by
  show ∑ _r : Unit, (if π.eval x y = o then (1 : ℝ) else 0) = _
  simp

end PublicCoinProtocol

/-! ## Section 2: The rectangle induction -/

/-- **Rectangle induction.** Let `U` be a finite index set of diagonal pairs `(a_i, b_i)` and let
`Bad i j` be a relation on indices. Suppose every subset of `U` without bad pairs has at most
`K` elements. If `T ⊆ U` consists of diagonal pairs on which the protocol `π` answers `false`,
and `π` answers `false` on no bad cross pair `(a_i, b_j)` with `i, j ∈ T`, then
`|T| ≤ leafCount π · K`. -/
theorem diag_accept_le {X Y I : Type} (a : I → X) (b : I → Y) (Bad : I → I → Prop) (K : ℕ)
    (U : Finset I) (hK : ∀ T ⊆ U, (∀ i ∈ T, ∀ j ∈ T, ¬ Bad i j) → T.card ≤ K)
    (π : DetCommProtocol X Y Bool) (T : Finset I) (hTU : T ⊆ U)
    (hdiag : ∀ i ∈ T, π.eval (a i) (b i) = false)
    (hcross : ∀ i ∈ T, ∀ j ∈ T, π.eval (a i) (b j) = false → ¬ Bad i j) :
    T.card ≤ π.leafCount * K := by
  classical
  induction π generalizing T with
  | leaf out =>
      cases out with
      | true =>
          have hT : T = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro i hi
            have := hdiag i hi
            simp [DetCommProtocol.eval] at this
          simp [hT]
      | false =>
          simp only [DetCommProtocol.leafCount, one_mul]
          exact hK T hTU fun i hi j hj => hcross i hi j hj rfl
  | alice f l r ihl ihr =>
      have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun i => f (a i) = true)
      have h1 := ihr (T.filter fun i => f (a i) = true) ((Finset.filter_subset _ _).trans hTU)
        (by
          intro i hi
          obtain ⟨hiT, hf⟩ := Finset.mem_filter.mp hi
          have := hdiag i hiT
          simpa [DetCommProtocol.eval, hf] using this)
        (by
          intro i hi j hj hev
          obtain ⟨hiT, hf⟩ := Finset.mem_filter.mp hi
          exact hcross i hiT j (Finset.mem_of_mem_filter _ hj)
            (by simpa [DetCommProtocol.eval, hf] using hev))
      have h2 := ihl (T.filter fun i => ¬ f (a i) = true) ((Finset.filter_subset _ _).trans hTU)
        (by
          intro i hi
          obtain ⟨hiT, hf⟩ := Finset.mem_filter.mp hi
          have := hdiag i hiT
          simpa [DetCommProtocol.eval, hf] using this)
        (by
          intro i hi j hj hev
          obtain ⟨hiT, hf⟩ := Finset.mem_filter.mp hi
          exact hcross i hiT j (Finset.mem_of_mem_filter _ hj)
            (by simpa [DetCommProtocol.eval, hf] using hev))
      simp only [DetCommProtocol.leafCount, add_mul]
      omega
  | bob g l r ihl ihr =>
      have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun i => g (b i) = true)
      have h1 := ihr (T.filter fun i => g (b i) = true) ((Finset.filter_subset _ _).trans hTU)
        (by
          intro i hi
          obtain ⟨hiT, hg⟩ := Finset.mem_filter.mp hi
          have := hdiag i hiT
          simpa [DetCommProtocol.eval, hg] using this)
        (by
          intro i hi j hj hev
          obtain ⟨hjT, hg⟩ := Finset.mem_filter.mp hj
          exact hcross i (Finset.mem_of_mem_filter _ hi) j hjT
            (by simpa [DetCommProtocol.eval, hg] using hev))
      have h2 := ihl (T.filter fun i => ¬ g (b i) = true) ((Finset.filter_subset _ _).trans hTU)
        (by
          intro i hi
          obtain ⟨hiT, hg⟩ := Finset.mem_filter.mp hi
          have := hdiag i hiT
          simpa [DetCommProtocol.eval, hg] using this)
        (by
          intro i hi j hj hev
          obtain ⟨hjT, hg⟩ := Finset.mem_filter.mp hj
          exact hcross i (Finset.mem_of_mem_filter _ hi) j hjT
            (by simpa [DetCommProtocol.eval, hg] using hev))
      simp only [DetCommProtocol.leafCount, add_mul]
      omega

/-! ## Section 3: One-sided Yao averaging -/

/-- **One-sided lower bound (`oneSided_lb`).** Let `U` index diagonal `false`-instances
`(a_i, b_i)`, let every bad cross pair `(a_i, b_j)` be a `true`-instance, and let every bad-pair-
free subset of `U` have at most `K` elements. Then every public-coin protocol of cost `c` with
one-sided error `ε` on the `M₀` side satisfies `(1 - ε) |U| ≤ 2^c K`. -/
theorem oneSided_lb {X Y I : Type} (a : I → X) (b : I → Y) (Bad : I → I → Prop) (K : ℕ)
    (U : Finset I) (hK : ∀ T ⊆ U, (∀ i ∈ T, ∀ j ∈ T, ¬ Bad i j) → T.card ≤ K)
    (Pr : X → Y → Bool → Prop) (hdiag : ∀ i ∈ U, Pr (a i) (b i) false)
    (hbad : ∀ i j, Bad i j → Pr (a i) (b j) true)
    (P : PublicCoinProtocol X Y) (c : ℕ) (hc : P.CostLe c) (ε : ℝ)
    (hsol : P.OneSidedM0 Pr ε) :
    (1 - ε) * U.card ≤ 2 ^ c * K := by
  classical
  -- For each coin outcome, the accepted diagonal is small.
  have hsmall : ∀ r, ((U.filter fun i => (P.prot r).eval (a i) (b i) = false).card : ℝ) ≤
      2 ^ c * K := by
    intro r
    have h := diag_accept_le a b Bad K U hK (P.prot r)
      (U.filter fun i => (P.prot r).eval (a i) (b i) = false) (Finset.filter_subset _ _)
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (by
        intro i _ j _ hev hb
        have := hsol.1 r _ _ (hbad i j hb)
        rw [hev] at this
        exact Bool.false_ne_true this)
    have hleaf := (P.prot r).leafCount_le_two_pow_ccCost
    have hpow : 2 ^ (P.prot r).ccCost ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (hc r)
    have : (U.filter fun i => (P.prot r).eval (a i) (b i) = false).card ≤ 2 ^ c * K :=
      h.trans (Nat.mul_le_mul_right _ (hleaf.trans hpow))
    exact_mod_cast this
  -- Average over coins.
  have havg : ∑ r, P.w r * ((U.filter fun i => (P.prot r).eval (a i) (b i) = false).card : ℝ) =
      ∑ i ∈ U, P.prob (a i) (b i) false := by
    simp only [Finset.natCast_card_filter, Finset.mul_sum, PublicCoinProtocol.prob]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> simp
  have hlow : (1 - ε) * U.card ≤ ∑ i ∈ U, P.prob (a i) (b i) false := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => hsol.2 _ _ (hdiag i hi)
  have hup : ∑ r, P.w r * ((U.filter fun i => (P.prot r).eval (a i) (b i) = false).card : ℝ) ≤
      2 ^ c * K := by
    calc ∑ r, P.w r * ((U.filter fun i => (P.prot r).eval (a i) (b i) = false).card : ℝ)
        ≤ ∑ r, P.w r * (2 ^ c * K) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hsmall r) (P.w_nonneg r)
      _ = 2 ^ c * K := by rw [← Finset.sum_mul, P.w_sum, one_mul]
  linarith

/-! ## Section 4: The balanced sign-vector subfamily of Raz's problem -/

/-- The balanced sign-vector promise in dimension `4p`: both sets have `2p` elements, answer
`false` when `T = S` (Raz's `U x ∈ M₀`) and answer `true` when the sign vectors are orthogonal
(Raz's `U x ∈ M₁`). -/
def BalancedSignPromise (p : ℕ) (S T : Finset (Fin (4 * p))) (b : Bool) : Prop :=
  S.card = 2 * p ∧ T.card = 2 * p ∧ SignPromise (4 * p) S T b

/-- Every balanced sign-vector instance is a promised instance of Raz's exact problem in
dimension `8p`. -/
theorem balancedSignPromise_raz {p : ℕ} (hp : 0 < p) {S T : Finset (Fin (4 * p))} {b : Bool}
    (h : BalancedSignPromise p S T b) : RazPromise (signAlice S) (signUnitary T) b :=
  signInstance_promise (by omega) h.2.2

/-- **One-sided interactive lower bound on the balanced sign-vector family.** For prime `p`, every
public-coin protocol of cost `c` that never answers `M₀` on an `M₁`-instance and answers `M₀`
with probability at least `1 - ε` on each `M₀`-instance satisfies
`(1 - ε) · 3 · 432^p ≤ 2 (4p + 1) · 256^p · 2^c`. -/
theorem balanced_oneSided_lb {p : ℕ} [hp : Fact p.Prime]
    (P : PublicCoinProtocol (Finset (Fin (4 * p))) (Finset (Fin (4 * p)))) (c : ℕ)
    (hc : P.CostLe c) (ε : ℝ) (hε : ε ≤ 1) (hsol : P.OneSidedM0 (BalancedSignPromise p) ε) :
    (1 - ε) * (3 * 432 ^ p) ≤ 2 * (4 * p + 1) * 256 ^ p * 2 ^ c := by
  classical
  have hp0 := hp.out.pos
  set L := (lowDegSets (4 * p) (p - 1)).card with hL
  have hmain := oneSided_lb id id
    (fun S T => S ∈ balancedSets p ∧ T ∈ balancedSets p ∧ (S ∩ T).card = p) (2 * L)
    (balancedSets p)
    (by
      intro T hTU hfree
      apply orthFree_card_le T hTU
      intro S hS S' hS' heq
      exact hfree S hS S' hS' ⟨hTU hS, hTU hS', heq⟩)
    (BalancedSignPromise p)
    (by
      intro S hS
      have := mem_balancedSets.mp hS
      exact ⟨this, this, rfl⟩)
    (by
      rintro S T ⟨hS, hT, hST⟩
      have hS' := mem_balancedSets.mp hS
      have hT' := mem_balancedSets.mp hT
      exact ⟨hS', hT', (signPromise_true_iff hS' hT').mpr hST⟩)
    P c hc ε hsol
  have hcount := lowDegSets_card_mul_le (4 * p) (p - 1)
  have e1 : 4 * p - (p - 1) = 3 * p + 1 := by omega
  have e2 : (3 : ℕ) ^ (3 * p + 1) = 3 * 27 ^ p := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have e3 : (4 : ℕ) ^ (4 * p) = 256 ^ p := by rw [pow_mul]; norm_num
  rw [e1, e2, e3, ← hL] at hcount
  have hbal := balancedSets_card_ge p
  have hcountR : (3 : ℝ) * 27 ^ p * L ≤ 256 ^ p := by exact_mod_cast hcount
  have hbalR : (16 : ℝ) ^ p ≤ (4 * p + 1) * (balancedSets p).card := by exact_mod_cast hbal
  have h432 : (432 : ℝ) ^ p = 16 ^ p * 27 ^ p := by rw [← mul_pow]; norm_num
  have h1e : 0 ≤ 1 - ε := by linarith
  have h27 : (0 : ℝ) ≤ 27 ^ p := by positivity
  have h2c : (0 : ℝ) ≤ 2 ^ c := by positivity
  push_cast at hmain
  -- (1-ε)·3·432^p = 3·27^p·(1-ε)·16^p ≤ 3·27^p·(1-ε)(4p+1)|U| ≤ 3·27^p (4p+1) 2^c 2L
  calc (1 - ε) * (3 * 432 ^ p)
      = 3 * 27 ^ p * ((1 - ε) * 16 ^ p) := by rw [h432]; ring
    _ ≤ 3 * 27 ^ p * ((1 - ε) * ((4 * p + 1) * (balancedSets p).card)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hbalR h1e
    _ = 3 * 27 ^ p * (4 * p + 1) * ((1 - ε) * (balancedSets p).card) := by ring
    _ ≤ 3 * 27 ^ p * (4 * p + 1) * (2 ^ c * (2 * L)) := by
        apply mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 2 * (4 * p + 1) * 2 ^ c * (3 * 27 ^ p * L) := by ring
    _ ≤ 2 * (4 * p + 1) * 2 ^ c * 256 ^ p := by
        apply mul_le_mul_of_nonneg_left hcountR (by positivity)
    _ = 2 * (4 * p + 1) * 256 ^ p * 2 ^ c := by ring

/-- Exponential beats quadratic: `8 (4p + 1)^2 · 131072^p < 9 · 186624^p` for `p ≥ 64`. -/
theorem exp_beats_quadratic : ∀ p : ℕ, 64 ≤ p →
    8 * (4 * p + 1) ^ 2 * 131072 ^ p < 9 * 186624 ^ p := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have hq : 131072 * (4 * (m + 1) + 1) ^ 2 ≤ 186624 * (4 * m + 1) ^ 2 := by nlinarith
      calc 8 * (4 * (m + 1) + 1) ^ 2 * 131072 ^ (m + 1)
          = 8 * 131072 ^ m * (131072 * (4 * (m + 1) + 1) ^ 2) := by ring
        _ ≤ 8 * 131072 ^ m * (186624 * (4 * m + 1) ^ 2) := Nat.mul_le_mul_left _ hq
        _ = 186624 * (8 * (4 * m + 1) ^ 2 * 131072 ^ m) := by ring
        _ < 186624 * (9 * 186624 ^ m) := by omega
        _ = 9 * 186624 ^ (m + 1) := by ring

/-- From `3 · 432^p ≤ 4 (4p + 1) · 256^p · 2^c` and `p ≥ 64` it follows that `p ≤ 2c`. -/
theorem linear_of_exp_bound {p c : ℕ} (hp : 64 ≤ p)
    (h : 3 * 432 ^ p ≤ 4 * (4 * p + 1) * 256 ^ p * 2 ^ c) : p ≤ 2 * c := by
  by_contra hlt
  have h2c : 2 * c + 1 ≤ p := by omega
  have hsq : 9 * (432 ^ p) ^ 2 ≤ 16 * (4 * p + 1) ^ 2 * (256 ^ p) ^ 2 * (2 ^ c) ^ 2 := by
    have := Nat.mul_le_mul h h
    calc 9 * (432 ^ p) ^ 2 = (3 * 432 ^ p) * (3 * 432 ^ p) := by ring
      _ ≤ (4 * (4 * p + 1) * 256 ^ p * 2 ^ c) * (4 * (4 * p + 1) * 256 ^ p * 2 ^ c) := this
      _ = 16 * (4 * p + 1) ^ 2 * (256 ^ p) ^ 2 * (2 ^ c) ^ 2 := by ring
  have hpow : (2 ^ c) ^ 2 * 2 ≤ 2 ^ p := by
    rw [← pow_mul, ← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have e1 : (432 ^ p) ^ 2 = 186624 ^ p := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : (256 ^ p) ^ 2 * 2 ^ p = 131072 ^ p := by
    rw [← pow_mul, mul_comm p 2, pow_mul, ← mul_pow]; norm_num
  have key : 9 * 186624 ^ p * 2 ≤ 16 * (4 * p + 1) ^ 2 * 131072 ^ p := by
    rw [← e1, ← e2]
    calc 9 * (432 ^ p) ^ 2 * 2 ≤ 16 * (4 * p + 1) ^ 2 * (256 ^ p) ^ 2 * (2 ^ c) ^ 2 * 2 :=
          Nat.mul_le_mul_right _ hsq
      _ = 16 * (4 * p + 1) ^ 2 * (256 ^ p) ^ 2 * ((2 ^ c) ^ 2 * 2) := by ring
      _ ≤ 16 * (4 * p + 1) ^ 2 * (256 ^ p) ^ 2 * 2 ^ p := Nat.mul_le_mul_left _ hpow
      _ = 16 * (4 * p + 1) ^ 2 * ((256 ^ p) ^ 2 * 2 ^ p) := by ring
  have := exp_beats_quadratic p hp
  have e3 : 16 * (4 * p + 1) ^ 2 * 131072 ^ p = 2 * (8 * (4 * p + 1) ^ 2 * 131072 ^ p) := by
    ring
  omega

/-- **Integer form of the one-sided bound for error `1/2`.** -/
theorem balanced_oneSided_lb_half {p : ℕ} [Fact p.Prime]
    (P : PublicCoinProtocol (Finset (Fin (4 * p))) (Finset (Fin (4 * p)))) (c : ℕ)
    (hc : P.CostLe c) (hsol : P.OneSidedM0 (BalancedSignPromise p) (1 / 2)) :
    3 * 432 ^ p ≤ 4 * (4 * p + 1) * 256 ^ p * 2 ^ c := by
  have h := balanced_oneSided_lb P c hc (1 / 2) (by norm_num) hsol
  have h' : ((3 * 432 ^ p : ℕ) : ℝ) ≤ ((4 * (4 * p + 1) * 256 ^ p * 2 ^ c : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h'

/-- **Real-logarithm form.** Under the hypotheses of `balanced_oneSided_lb_half`,
`c ≥ p · log₂(432/256) - log₂(4(4p + 1)/3)`, and `log₂(432/256) ≥ 3/4`. -/
theorem balanced_oneSided_lb_log {p : ℕ} [Fact p.Prime]
    (P : PublicCoinProtocol (Finset (Fin (4 * p))) (Finset (Fin (4 * p)))) (c : ℕ)
    (hc : P.CostLe c) (hsol : P.OneSidedM0 (BalancedSignPromise p) (1 / 2)) :
    (3 / 4 : ℝ) * p - Real.logb 2 (4 * (4 * p + 1) / 3) ≤ c := by
  have h := balanced_oneSided_lb_half P c hc hsol
  have hR : (3 : ℝ) * 432 ^ p ≤ 4 * (4 * p + 1) * 256 ^ p * 2 ^ c := by exact_mod_cast h
  have hA : (0 : ℝ) < 4 * (4 * p + 1) / 3 := by positivity
  -- (432/256)^p ≤ (4(4p+1)/3) · 2^c
  have h1 : ((432 : ℝ) / 256) ^ p ≤ 4 * (4 * p + 1) / 3 * 2 ^ c := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < 256 ^ p by positivity]
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  rw [Real.logb_mul hA.ne' (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hratio : (3 / 4 : ℝ) ≤ Real.logb 2 (432 / 256) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
    have h8 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hq : ((432 : ℝ) / 256) ^ (4 : ℕ) ≥ 8 := by norm_num
    have hpos : (0 : ℝ) ≤ 2 ^ (3 / 4 : ℝ) := by positivity
    by_contra hcon
    have hcon := lt_of_not_ge hcon
    have := pow_lt_pow_left₀ hcon (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have hp0 : (0 : ℝ) ≤ p := by positivity
  nlinarith

/-! ## Section 5: The opposite one-sided error is cheap -/

/-- The deterministic protocol that compares the coordinates in the list `l` one by one (Alice
sends `[i ∈ S]`, Bob replies `[i ∈ T]`) and answers `false` exactly when all of them agree. -/
def agreeProtocol {n : ℕ} :
    List (Fin n) → DetCommProtocol (Finset (Fin n)) (Finset (Fin n)) Bool
  | [] => .leaf false
  | i :: l =>
      .alice (fun S => decide (i ∈ S))
        (.bob (fun T => decide (i ∈ T)) (agreeProtocol l) (.leaf true))
        (.bob (fun T => decide (i ∈ T)) (.leaf true) (agreeProtocol l))

/-- `agreeProtocol l` answers `false` exactly when `S` and `T` agree on every coordinate of `l`.
-/
theorem agreeProtocol_eval {n : ℕ} (l : List (Fin n)) (S T : Finset (Fin n)) :
    (agreeProtocol l).eval S T = false ↔ ∀ i ∈ l, (i ∈ S ↔ i ∈ T) := by
  induction l with
  | nil => simp [agreeProtocol, DetCommProtocol.eval]
  | cons i l ih =>
      by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
        simp [agreeProtocol, DetCommProtocol.eval, hS, hT, ih]

/-- `agreeProtocol l` communicates at most `2 |l|` bits. -/
theorem agreeProtocol_ccCost {n : ℕ} (l : List (Fin n)) :
    (agreeProtocol l).ccCost ≤ 2 * l.length := by
  induction l with
  | nil => simp [agreeProtocol, DetCommProtocol.ccCost]
  | cons i l ih =>
      simp only [agreeProtocol, DetCommProtocol.ccCost, List.length_cons]
      omega

/-- The public-coin protocol that compares `k` uniformly random shared coordinates. -/
noncomputable def agreeCoinProtocol (n k : ℕ) (hn : 0 < n) :
    PublicCoinProtocol (Finset (Fin n)) (Finset (Fin n)) where
  R := Fin k → Fin n
  w _ := 1 / (n : ℝ) ^ k
  w_nonneg _ := by positivity
  w_sum := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
    simp only [Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have : (n : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  prot t := agreeProtocol (List.ofFn t)

/-- `agreeCoinProtocol n k` communicates at most `2k` bits. -/
theorem agreeCoinProtocol_cost (n k : ℕ) (hn : 0 < n) : (agreeCoinProtocol n k hn).CostLe (2 * k) :=
  fun (t : Fin k → Fin n) => (agreeProtocol_ccCost (List.ofFn t)).trans (by simp)

/-- The set of coordinates on which `S` and `T` agree. -/
def agreeSet {n : ℕ} (S T : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => (i ∈ S ↔ i ∈ T)

/-- The probability that `agreeCoinProtocol` answers `false` is `(|agreeSet S T| / n)^k`. -/
theorem agreeCoinProtocol_prob_false (n k : ℕ) (hn : 0 < n) (S T : Finset (Fin n)) :
    (agreeCoinProtocol n k hn).prob S T false = ((agreeSet S T).card : ℝ) ^ k / (n : ℝ) ^ k := by
  classical
  unfold PublicCoinProtocol.prob
  have hfilt : (univ.filter fun t : Fin k → Fin n =>
      (agreeProtocol (List.ofFn t)).eval S T = false) =
      Fintype.piFinset fun _ => agreeSet S T := by
    ext t
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, agreeSet,
      agreeProtocol_eval, List.mem_ofFn]
    constructor
    · intro h l
      exact h (t l) ⟨l, rfl⟩
    · rintro h _ ⟨l, rfl⟩
      exact h l
  rw [← Finset.sum_filter]
  change ∑ _ ∈ univ.filter (fun t : Fin k → Fin n =>
      (agreeProtocol (List.ofFn t)).eval S T = false), 1 / (n : ℝ) ^ k = _
  rw [hfilt, Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Equal sets agree everywhere. -/
theorem agreeSet_self {n : ℕ} (S : Finset (Fin n)) : (agreeSet S S).card = n := by
  simp [agreeSet]

/-- Two balanced sets meeting in `p` elements agree on exactly `2p` of the `4p` coordinates. -/
theorem agreeSet_card_orth {p : ℕ} {S T : Finset (Fin (4 * p))} (hS : S.card = 2 * p)
    (hT : T.card = 2 * p) (hST : (S ∩ T).card = p) : (agreeSet S T).card = 2 * p := by
  classical
  have hsplit : agreeSet S T = (S ∩ T) ∪ (univ \ (S ∪ T)) := by
    ext i
    simp only [agreeSet, mem_filter, mem_univ, true_and, mem_union, mem_inter, mem_sdiff]
    tauto
  have hdisj : Disjoint (S ∩ T) (univ \ (S ∪ T)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [mem_inter, mem_sdiff, mem_union] at hi hi'
    tauto
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset (subset_univ _),
    Finset.card_univ, Fintype.card_fin]
  have := Finset.card_union_add_card_inter S T
  have hU : (S ∪ T).card ≤ 4 * p := by
    have := Finset.card_le_univ (S ∪ T)
    rwa [Fintype.card_fin] at this
  omega

/-- **The opposite one-sided error is cheap (`agreeCoinProtocol_twoSided`).** On the balanced
sign-vector family, comparing `k` shared random coordinates costs `2k` bits, answers `false`
with probability `1` on every `M₀`-instance, and answers `false` with probability exactly `2^{-k}`
on every `M₁`-instance. In particular it has two-sided error `2^{-k}`. -/
theorem agreeCoinProtocol_twoSided (p k : ℕ) (hp : 0 < p) :
    (agreeCoinProtocol (4 * p) k (by omega)).CostLe (2 * k) ∧
      (∀ S T, BalancedSignPromise p S T false →
        (agreeCoinProtocol (4 * p) k (by omega)).prob S T false = 1) ∧
      (∀ S T, BalancedSignPromise p S T true →
        (agreeCoinProtocol (4 * p) k (by omega)).prob S T false = (1 / 2) ^ k) ∧
      (agreeCoinProtocol (4 * p) k (by omega)).TwoSided (BalancedSignPromise p) ((1 / 2) ^ k) := by
  have hn : (0 : ℝ) < 4 * p := by positivity
  have h0 : ∀ S T, BalancedSignPromise p S T false →
      (agreeCoinProtocol (4 * p) k (by omega)).prob S T false = 1 := by
    rintro S T ⟨_, _, hT⟩
    have hT' : T = S := hT
    subst hT'
    rw [agreeCoinProtocol_prob_false, agreeSet_self]
    push_cast
    rw [div_self (by positivity)]
  have h1 : ∀ S T, BalancedSignPromise p S T true →
      (agreeCoinProtocol (4 * p) k (by omega)).prob S T false = (1 / 2) ^ k := by
    rintro S T ⟨hS, hT, hST⟩
    rw [agreeCoinProtocol_prob_false,
      agreeSet_card_orth hS hT ((signPromise_true_iff hS hT).mp hST), ← div_pow]
    push_cast
    congr 1
    field_simp
    ring
  refine ⟨agreeCoinProtocol_cost _ _ _, h0, h1, ?_⟩
  intro S T b hb
  cases b with
  | false =>
      have hsum := (agreeCoinProtocol (4 * p) k (by omega)).prob_add S T
      rw [h0 S T hb] at hsum
      show (agreeCoinProtocol (4 * p) k (by omega)).prob S T true ≤ (1 / 2) ^ k
      have : (agreeCoinProtocol (4 * p) k (by omega)).prob S T true = 0 := by linarith
      rw [this]
      positivity
  | true =>
      show (agreeCoinProtocol (4 * p) k (by omega)).prob S T false ≤ (1 / 2) ^ k
      rw [h1 S T hb]

/-! ## Section 6: The two-sided corruption engine -/

/-- **Rectangle induction for corruption.** If every rectangle satisfies
`μ₀(A × B) ≤ α μ₁(A × B) + β` (with `β ≥ 0`), then for every protocol `π` and every rectangle
`A × B`, the `μ₀`-mass on which `π` answers `false` is at most `α` times the `μ₁`-mass on which it
answers `false`, plus `leafCount π · β`. -/
theorem corruption_induction {X Y : Type} (μ0 μ1 : X → Y → ℝ) (α β : ℝ) (hβ : 0 ≤ β)
    (hcorr : ∀ (A : Finset X) (B : Finset Y),
      ∑ x ∈ A, ∑ y ∈ B, μ0 x y ≤ α * ∑ x ∈ A, ∑ y ∈ B, μ1 x y + β)
    (π : DetCommProtocol X Y Bool) (A : Finset X) (B : Finset Y) :
    ∑ x ∈ A, ∑ y ∈ B, (if π.eval x y = false then μ0 x y else 0) ≤
      α * ∑ x ∈ A, ∑ y ∈ B, (if π.eval x y = false then μ1 x y else 0) + π.leafCount * β := by
  classical
  induction π generalizing A B with
  | leaf out =>
      cases out with
      | true => simp [DetCommProtocol.eval, DetCommProtocol.leafCount, hβ]
      | false =>
          simpa [DetCommProtocol.eval, DetCommProtocol.leafCount] using hcorr A B
  | alice f l r ihl ihr =>
      have h1 := ihr (A.filter fun x => f x = true) B
      have h2 := ihl (A.filter fun x => ¬ f x = true) B
      have e : ∀ μ : X → Y → ℝ,
          ∑ x ∈ A, ∑ y ∈ B, (if (DetCommProtocol.alice f l r).eval x y = false then μ x y
            else 0) =
          ∑ x ∈ A.filter (fun x => f x = true), ∑ y ∈ B,
              (if r.eval x y = false then μ x y else 0) +
            ∑ x ∈ A.filter (fun x => ¬ f x = true), ∑ y ∈ B,
              (if l.eval x y = false then μ x y else 0) := by
        intro μ
        rw [← Finset.sum_filter_add_sum_filter_not A (fun x => f x = true)]
        congr 1
        · apply Finset.sum_congr rfl
          intro x hx
          have hf := (Finset.mem_filter.mp hx).2
          simp [DetCommProtocol.eval, hf]
        · apply Finset.sum_congr rfl
          intro x hx
          have hf := (Finset.mem_filter.mp hx).2
          simp [DetCommProtocol.eval, hf]
      rw [e μ0, e μ1]
      simp only [DetCommProtocol.leafCount]
      push_cast
      nlinarith
  | bob g l r ihl ihr =>
      have h1 := ihr A (B.filter fun y => g y = true)
      have h2 := ihl A (B.filter fun y => ¬ g y = true)
      have e : ∀ μ : X → Y → ℝ,
          ∑ x ∈ A, ∑ y ∈ B, (if (DetCommProtocol.bob g l r).eval x y = false then μ x y
            else 0) =
          ∑ x ∈ A, ∑ y ∈ B.filter (fun y => g y = true),
              (if r.eval x y = false then μ x y else 0) +
            ∑ x ∈ A, ∑ y ∈ B.filter (fun y => ¬ g y = true),
              (if l.eval x y = false then μ x y else 0) := by
        intro μ
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_filter_add_sum_filter_not B (fun y => g y = true)]
        congr 1
        · apply Finset.sum_congr rfl
          intro y hy
          have hg := (Finset.mem_filter.mp hy).2
          simp [DetCommProtocol.eval, hg]
        · apply Finset.sum_congr rfl
          intro y hy
          have hg := (Finset.mem_filter.mp hy).2
          simp [DetCommProtocol.eval, hg]
      rw [e μ0, e μ1]
      simp only [DetCommProtocol.leafCount]
      push_cast
      nlinarith

/-- The `(μ₀, μ₁)`-distributional error of a deterministic protocol: the `μ₀`-mass where it
answers `true` plus the `μ₁`-mass where it answers `false`. -/
noncomputable def distError {X Y : Type} [Fintype X] [Fintype Y] (μ0 μ1 : X → Y → ℝ)
    (π : DetCommProtocol X Y Bool) : ℝ :=
  ∑ x, ∑ y, ((if π.eval x y = true then μ0 x y else 0) + (if π.eval x y = false then μ1 x y
    else 0))

/-- **Distributional corruption bound.** Under the corruption inequality, every deterministic
protocol of cost `c` satisfies `μ₀(total) - (1 + α) · err ≤ 2^c β`. -/
theorem corruption_det_lb {X Y : Type} [Fintype X] [Fintype Y] (μ0 μ1 : X → Y → ℝ)
    (h0 : ∀ x y, 0 ≤ μ0 x y) (h1 : ∀ x y, 0 ≤ μ1 x y) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcorr : ∀ (A : Finset X) (B : Finset Y),
      ∑ x ∈ A, ∑ y ∈ B, μ0 x y ≤ α * ∑ x ∈ A, ∑ y ∈ B, μ1 x y + β)
    (π : DetCommProtocol X Y Bool) (c : ℕ) (hc : π.ccCost ≤ c) :
    ∑ x, ∑ y, μ0 x y - (1 + α) * distError μ0 μ1 π ≤ 2 ^ c * β := by
  have hind := corruption_induction μ0 μ1 α β hβ hcorr π univ univ
  have hleaf : (π.leafCount : ℝ) ≤ 2 ^ c := by
    have := π.leafCount_le_two_pow_ccCost
    have h2 : 2 ^ π.ccCost ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
    exact_mod_cast this.trans h2
  have hsplit : ∑ x, ∑ y, μ0 x y = ∑ x, ∑ y, (if π.eval x y = false then μ0 x y else 0) +
      ∑ x, ∑ y, (if π.eval x y = true then μ0 x y else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    cases π.eval x y <;> simp
  have herr : distError μ0 μ1 π = ∑ x, ∑ y, (if π.eval x y = true then μ0 x y else 0) +
      ∑ x, ∑ y, (if π.eval x y = false then μ1 x y else 0) := by
    unfold distError
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
  have hA : 0 ≤ ∑ x, ∑ y, (if π.eval x y = true then μ0 x y else 0) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split_ifs <;> simp [h0 x y]
  have hB : 0 ≤ ∑ x, ∑ y, (if π.eval x y = false then μ1 x y else 0) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split_ifs <;> simp [h1 x y]
  have hlb : (π.leafCount : ℝ) * β ≤ 2 ^ c * β := mul_le_mul_of_nonneg_right hleaf hβ
  nlinarith

/-- **Two-sided Yao + corruption bound (`corruption_yao_lb`).** Let `μ₀` be supported on
`false`-instances and `μ₁` on `true`-instances of the promise relation `Pr`, and assume the
rectangle corruption inequality. Then every public-coin protocol of cost `c` with two-sided error
`ε` satisfies `μ₀(total) - (1 + α) ε (μ₀(total) + μ₁(total)) ≤ 2^c β`. -/
theorem corruption_yao_lb {X Y : Type} [Fintype X] [Fintype Y] (Pr : X → Y → Bool → Prop)
    (μ0 μ1 : X → Y → ℝ) (h0 : ∀ x y, 0 ≤ μ0 x y) (h1 : ∀ x y, 0 ≤ μ1 x y)
    (hs0 : ∀ x y, μ0 x y ≠ 0 → Pr x y false) (hs1 : ∀ x y, μ1 x y ≠ 0 → Pr x y true)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcorr : ∀ (A : Finset X) (B : Finset Y),
      ∑ x ∈ A, ∑ y ∈ B, μ0 x y ≤ α * ∑ x ∈ A, ∑ y ∈ B, μ1 x y + β)
    (P : PublicCoinProtocol X Y) (c : ℕ) (hc : P.CostLe c) (ε : ℝ)
    (hsol : P.TwoSided Pr ε) :
    ∑ x, ∑ y, μ0 x y - (1 + α) * ε * (∑ x, ∑ y, μ0 x y + ∑ x, ∑ y, μ1 x y) ≤ 2 ^ c * β := by
  -- Average of the distributional errors equals the expected error.
  have havg : ∑ r, P.w r * distError μ0 μ1 (P.prot r) =
      ∑ x, ∑ y, (μ0 x y * P.prob x y true + μ1 x y * P.prob x y false) := by
    unfold distError PublicCoinProtocol.prob
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    cases (P.prot r).eval x y <;> simp <;> ring
  have hexp : ∑ x, ∑ y, (μ0 x y * P.prob x y true + μ1 x y * P.prob x y false) ≤
      ε * (∑ x, ∑ y, μ0 x y + ∑ x, ∑ y, μ1 x y) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    have ha : μ0 x y * P.prob x y true ≤ ε * μ0 x y := by
      by_cases hz : μ0 x y = 0
      · rw [hz]; simp
      · have := hsol x y false (hs0 x y hz)
        rw [mul_comm ε]
        exact mul_le_mul_of_nonneg_left this (h0 x y)
    have hb : μ1 x y * P.prob x y false ≤ ε * μ1 x y := by
      by_cases hz : μ1 x y = 0
      · rw [hz]; simp
      · have := hsol x y true (hs1 x y hz)
        rw [mul_comm ε]
        exact mul_le_mul_of_nonneg_left this (h1 x y)
    linarith
  have hdet : ∀ r, ∑ x, ∑ y, μ0 x y - (1 + α) * distError μ0 μ1 (P.prot r) ≤ 2 ^ c * β :=
    fun r => corruption_det_lb μ0 μ1 h0 h1 α β hα hβ hcorr (P.prot r) c (hc r)
  have hsumw : ∑ r, P.w r * (∑ x, ∑ y, μ0 x y - (1 + α) * distError μ0 μ1 (P.prot r)) ≤
      ∑ r, P.w r * (2 ^ c * β) :=
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hdet r) (P.w_nonneg r)
  rw [← Finset.sum_mul, P.w_sum, one_mul] at hsumw
  simp only [mul_sub, Finset.sum_sub_distrib] at hsumw
  rw [← Finset.sum_mul, P.w_sum, one_mul] at hsumw
  have hre : ∑ r, P.w r * ((1 + α) * distError μ0 μ1 (P.prot r)) =
      (1 + α) * ∑ r, P.w r * distError μ0 μ1 (P.prot r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hre, havg] at hsumw
  have h1α : 0 ≤ 1 + α := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hexp h1α]

/-- The rectangle corruption inequality `μ₀(A × B) ≤ α μ₁(A × B) + β` for all rectangles. -/
def RectangleCorruption {X Y : Type} (μ0 μ1 : X → Y → ℝ) (α β : ℝ) : Prop :=
  ∀ (A : Finset X) (B : Finset Y), ∑ x ∈ A, ∑ y ∈ B, μ0 x y ≤ α * ∑ x ∈ A, ∑ y ∈ B, μ1 x y + β

/-- **Two-sided lower bound for any finite family of Raz instances, given corruption.** Let Alice's
inputs `X` and Bob's inputs `Y` be finite and map to Raz instances via `alice` and `bob`, let
`μ₀` live on instances with `U x ∈ M₀` and `μ₁` on instances with `U x ∈ M₁`, and assume the
rectangle corruption inequality. Then every public-coin protocol of cost `c` with two-sided error
`ε` on Raz's promise satisfies `μ₀(total) - (1 + α) ε (μ₀ + μ₁)(total) ≤ 2^c β`. This is the
reduction of Raz's two-sided lower bound to his rectangle estimate. -/
theorem raz99_two_sided_lb_of_corruption {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
    [Fintype Y] (alice : X → RazAliceInput ι) (bob : Y → Matrix ι ι ℝ) (μ0 μ1 : X → Y → ℝ)
    (h0 : ∀ x y, 0 ≤ μ0 x y) (h1 : ∀ x y, 0 ≤ μ1 x y)
    (hs0 : ∀ x y, μ0 x y ≠ 0 → RazPromise (alice x) (bob y) false)
    (hs1 : ∀ x y, μ1 x y ≠ 0 → RazPromise (alice x) (bob y) true)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hcorr : RectangleCorruption μ0 μ1 α β)
    (P : PublicCoinProtocol X Y) (c : ℕ) (hc : P.CostLe c) (ε : ℝ)
    (hsol : P.TwoSided (fun x y b => RazPromise (alice x) (bob y) b) ε) :
    ∑ x, ∑ y, μ0 x y - (1 + α) * ε * (∑ x, ∑ y, μ0 x y + ∑ x, ∑ y, μ1 x y) ≤ 2 ^ c * β :=
  corruption_yao_lb (fun x y b => RazPromise (alice x) (bob y) b) μ0 μ1 h0 h1 hs0 hs1 α β hα hβ
    hcorr P c hc ε hsol

/-! ## Section 7: The exponential separation -/

/-- **Deterministic lower bound.** Every deterministic interactive protocol that solves the
balanced sign-vector promise exactly has cost `c` with `3 · 432^p ≤ 4 (4p + 1) · 256^p · 2^c`. -/
theorem balanced_det_lb {p : ℕ} [Fact p.Prime]
    (π : DetCommProtocol (Finset (Fin (4 * p))) (Finset (Fin (4 * p))) Bool)
    (hsol : ∀ S T b, BalancedSignPromise p S T b → π.eval S T = b) :
    3 * 432 ^ p ≤ 4 * (4 * p + 1) * 256 ^ p * 2 ^ π.ccCost := by
  apply balanced_oneSided_lb_half (PublicCoinProtocol.ofDet π) π.ccCost (fun _ => le_rfl)
  refine ⟨fun _ S T h => hsol S T true h, fun S T h => ?_⟩
  rw [PublicCoinProtocol.ofDet_prob]
  simp [hsol S T false h]

/-- **Raz-type exponential separation (`raz99_interactive_quantum_vs_classical_sep`).** For every
prime `p`, on the balanced sign-vector subfamily of Raz's problem in dimension `d = 8p`:

1. Raz's two-round quantum protocol uses `2 ⌈log₂ (8p)⌉` qubits and outputs the correct answer
   with probability exactly `1` on every promised input;
2. every interactive public-coin classical protocol of cost `c` that never answers `M₀` on an
   `M₁`-instance and answers `M₀` with probability at least `1/2` on each `M₀`-instance satisfies
   `3 · 432^p ≤ 4 (4p + 1) · 256^p · 2^c` and `c ≥ (3/4) p - log₂(4(4p + 1)/3)`;
3. for `p ≥ 64` such a protocol has `c ≥ p / 2 = d / 16`. -/
theorem raz99_interactive_quantum_vs_classical_sep (p : ℕ) [hp : Fact p.Prime] :
    (razProtocol (Fin (4 * p) ⊕ Fin (4 * p))).cost = 2 * Nat.clog 2 (8 * p) ∧
      (∀ S T b, BalancedSignPromise p S T b →
        (razProtocol (Fin (4 * p) ⊕ Fin (4 * p))).outProb (signAlice S) (signUnitary T) b = 1) ∧
      (∀ (P : PublicCoinProtocol (Finset (Fin (4 * p))) (Finset (Fin (4 * p)))) (c : ℕ),
        P.CostLe c → P.OneSidedM0 (BalancedSignPromise p) (1 / 2) →
          3 * 432 ^ p ≤ 4 * (4 * p + 1) * 256 ^ p * 2 ^ c ∧
            (3 / 4 : ℝ) * p - Real.logb 2 (4 * (4 * p + 1) / 3) ≤ c) ∧
      (64 ≤ p → ∀ (P : PublicCoinProtocol (Finset (Fin (4 * p))) (Finset (Fin (4 * p))))
        (c : ℕ), P.CostLe c → P.OneSidedM0 (BalancedSignPromise p) (1 / 2) → p ≤ 2 * c) := by
  have hp0 := hp.out.pos
  obtain ⟨hcost, hsol⟩ := signFamily_quantum_ub (n := 4 * p) (by omega)
  refine ⟨?_, fun S T b h => hsol S T b h.2.2, fun P c hc hP =>
    ⟨balanced_oneSided_lb_half P c hc hP, balanced_oneSided_lb_log P c hc hP⟩,
    fun h64 P c hc hP => linear_of_exp_bound h64 (balanced_oneSided_lb_half P c hc hP)⟩
  rw [hcost]
  congr 2
  ring

end PNP.Raz99QuantumVsClassicalCommSep
