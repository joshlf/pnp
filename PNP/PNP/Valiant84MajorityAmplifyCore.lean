/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone Formulas, Valiant's Amplification Gadget, & Golden-Ratio Fixed-Point Dynamics

This module establishes the combinatorial and real-analytic core for Leslie G. Valiant's
*"Short monotone formulae for the majority function"*, *Journal of Algorithms* **5**(3):363–366,
1984, `doi:10.1016/0196-6774(84)90016-6`.

## Main Components

1. **Monotone Boolean Formulas (`MonoFormula n`) & Threshold Functions:**
   - Concrete inductive syntax of fan-in-2 monotone formulas over variables `Fin n`, Boolean
     constants `const false` / `const true`, binary `and`, and binary `or`, with exact leaf count
     (`leafSize`), gate count (`gateSize`), depth (`depth`), evaluation (`eval`), and semantic
     monotonicity (`eval_mono`).
   - Exact Hamming weight (`hammingWeight`), general threshold functions `thresholdFn n t`
     (`hammingWeight x ≥ t`), and majority `majorityFn n` (`≥ ⌈n / 2⌉` ones).
   - Valiant's 4-leaf, depth-2 amplification gadget `valiantGadget a b c d := (a ∨ b) ∧ (c ∨ d)`,
     its dual `valiantDualGadget a b c d := (a ∧ b) ∨ (c ∧ d)`, and 5-leaf / 6-leaf `MAJ_3`
     formulas (`maj3FiveLeaf`, `maj3SixLeaf`).

2. **Valiant's Amplification Map `g(p) = (2p - p²)²` & Golden-Ratio Fixed Point `α = (3 - √5)/2`:**
   - Exact preservation of `[0, 1]`, strict monotonicity on `[0, 1]`, and unique interior fixed
     point `goldenAlpha = (3 - √5) / 2 ≈ 0.381966` (`valiantMap_goldenAlpha`,
     `valiantMap_fixedPoint_unique`).
   - Exact algebraic factorization:
     `valiantMap p - α = (p - α) * (1 + p * (1 - p) * (3 - α - p))`
     (`valiantMap_sub_goldenAlpha`).
   - **Phase 1 (Central Repulsion):** On `[3/8, 1/2]`, the amplification multiplier is at least
     `61 / 40 = 1.525` (`valiantAmpMult_ge_61_40`), verified by a manifest sum-of-nonnegative-terms
     polynomial certificate. Since `(61 / 40)^33 ≥ 4^10`, Phase 1 boosts an `Ω(1 / n)` separation
     around `α` outside `[3/8, 1/2]` in `k₁` levels with `(4 ^ k₁) ^ 10 ≤ 2 ^ 53 * n ^ 33`.
   - **Middle Bridge:** Eleven iterations (`valiantMidSteps = 11`) push `p ≤ 3/8` below `1/8`
     (`valiantMap_iter11_three_eighths`) and push `p ≥ 1/2` above `3/4`
     (`valiantMap_iter11_half`).
   - **Phase 2 (Doubly-Exponential Tail Decay):** `4 * g^[m](p) ≤ (4 * p)^(2^m)` on `[0, 1]` and
     `2 * (1 - g^[m](p)) ≤ (2 * (1 - p))^(2^m)` on `[0, 1]`, crushing error from `1/8` (or `1/4`)
     to strictly below `2^{-n}` in `⌈log₂ n⌉ + 1` levels (`4 ^ k₂ ≤ 4 * n ^ 2`).

3. **`MAJ_3` Comparison & Optimality of Valiant's 4-Leaf Gadget:**
   - Exact amplification map `maj3Map p = 3 p² - 2 p³` with fixed point `1/2` and derivative `3/2`.
   - Proof that Valiant's fixed-point slope `4 α = 6 - 2√5` strictly exceeds `3/2` (`81 > 80`),
     and that every fan-in-2 monotone formula computing `MAJ_3` requires at least `5` leaves
     (`maj3_min_leafSize_ge_five`). Thus Valiant's 4-leaf gadget simultaneously beats `MAJ_3` in
     both branching factor (`4 < 5`) and fixed-point repulsion (`6 - 2√5 > 3/2`).
-/

namespace PNP.Valiant84

open Finset

/-! ## Section 1: Monotone Boolean Formulas, Thresholds, & Amplification Gadgets -/

/-- Fan-in-2 monotone Boolean formulas over `n` variables, with constants `false` and `true`. -/
inductive MonoFormula (n : Nat) : Type where
  -- Input variable `x_i`.
  | var (i : Fin n) : MonoFormula n
  -- Boolean constant (`false` or `true`).
  | const (b : Bool) : MonoFormula n
  -- Binary monotone conjunction `l ∧ r`.
  | and (l r : MonoFormula n) : MonoFormula n
  -- Binary monotone disjunction `l ∨ r`.
  | or (l r : MonoFormula n) : MonoFormula n
  deriving DecidableEq, Repr

/-- Standard Boolean evaluation of a monotone formula on an assignment `x : Fin n → Bool`. -/
def MonoFormula.eval {n : Nat} : MonoFormula n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .const b, _ => b
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- Number of leaves (variable and constant occurrences) in a monotone formula. -/
def MonoFormula.leafSize {n : Nat} : MonoFormula n → Nat
  | .var _ => 1
  | .const _ => 1
  | .and l r => l.leafSize + r.leafSize
  | .or l r => l.leafSize + r.leafSize

/-- Number of binary gates (`and`/`or` nodes) in a monotone formula. -/
def MonoFormula.gateSize {n : Nat} : MonoFormula n → Nat
  | .var _ => 0
  | .const _ => 0
  | .and l r => l.gateSize + r.gateSize + 1
  | .or l r => l.gateSize + r.gateSize + 1

/-- Depth (longest root-to-leaf path of binary gates) of a monotone formula. -/
def MonoFormula.depth {n : Nat} : MonoFormula n → Nat
  | .var _ => 0
  | .const _ => 0
  | .and l r => max l.depth r.depth + 1
  | .or l r => max l.depth r.depth + 1

/-- Every monotone formula has at least one leaf. -/
theorem MonoFormula.leafSize_pos {n : Nat} (φ : MonoFormula n) : 1 ≤ φ.leafSize := by
  induction φ with
  | var _ => exact Nat.le_refl 1
  | const _ => exact Nat.le_refl 1
  | and l r ihl ihr => simp only [leafSize]; omega
  | or l r ihl ihr => simp only [leafSize]; omega

/-- Binary trees satisfy `gateSize + 1 = leafSize`. -/
theorem MonoFormula.gateSize_add_one {n : Nat} (φ : MonoFormula n) :
    φ.gateSize + 1 = φ.leafSize := by
  induction φ with
  | var _ => rfl
  | const _ => rfl
  | and l r ihl ihr => simp only [gateSize, leafSize]; omega
  | or l r ihl ihr => simp only [gateSize, leafSize]; omega

/-- Semantic monotonicity: flipping input coordinates from `false` to `true` never turns a
monotone formula from `true` to `false`. -/
theorem MonoFormula.eval_mono {n : Nat} (φ : MonoFormula n) {x y : Fin n → Bool}
    (hxy : ∀ i : Fin n, x i = true → y i = true) :
    φ.eval x = true → φ.eval y = true := by
  induction φ with
  | var i => exact hxy i
  | const b => exact id
  | and l r ihl ihr =>
      simp only [eval, Bool.and_eq_true]
      exact fun ⟨hl, hr⟩ => ⟨ihl hl, ihr hr⟩
  | or l r ihl ihr =>
      simp only [eval, Bool.or_eq_true]
      exact fun h => h.elim (fun hl => Or.inl (ihl hl)) (fun hr => Or.inr (ihr hr))

/-- Hamming weight (number of `true` coordinates) of a Boolean vector `x : Fin n → Bool`. -/
def hammingWeight {n : Nat} (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter (fun i : Fin n => x i = true)).card

/-- Hamming weight is always at most the input length `n`. -/
theorem hammingWeight_le {n : Nat} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  unfold hammingWeight
  calc (Finset.univ.filter (fun i : Fin n => x i = true)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

/-- Hamming weight is monotone under pointwise Boolean implication. -/
theorem hammingWeight_mono {n : Nat} {x y : Fin n → Bool}
    (hxy : ∀ i : Fin n, x i = true → y i = true) :
    hammingWeight x ≤ hammingWeight y := by
  unfold hammingWeight
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hxy i hi

/-- The Boolean threshold function `Th_t^n(x)`, returning `true` iff `hammingWeight x ≥ t`. -/
def thresholdFn (n t : Nat) (x : Fin n → Bool) : Bool :=
  decide (t ≤ hammingWeight x)

/-- Threshold functions are monotone. -/
theorem thresholdFn_mono {n t : Nat} {x y : Fin n → Bool}
    (hxy : ∀ i : Fin n, x i = true → y i = true) :
    thresholdFn n t x = true → thresholdFn n t y = true := by
  simp only [thresholdFn, decide_eq_true_eq]
  exact fun h => Nat.le_trans h (hammingWeight_mono hxy)

/-- The majority function `MAJ_n(x)`, returning `true` iff `hammingWeight x ≥ ⌈n / 2⌉`
(i.e. `t = (n + 1) / 2`). -/
def majorityFn (n : Nat) (x : Fin n → Bool) : Bool :=
  thresholdFn n ((n + 1) / 2) x

/-- Strict majority (`hammingWeight x > n / 2`, i.e. `t = n / 2 + 1`). -/
def strictMajorityFn (n : Nat) (x : Fin n → Bool) : Bool :=
  thresholdFn n (n / 2 + 1) x

/-- Valiant's 4-leaf, depth-2 monotone amplification gadget `(a ∨ b) ∧ (c ∨ d)`. -/
def valiantGadget {n : Nat} (a b c d : MonoFormula n) : MonoFormula n :=
  .and (.or a b) (.or c d)

/-- Exact evaluation of `valiantGadget`. -/
@[simp]
theorem valiantGadget_eval {n : Nat} (a b c d : MonoFormula n) (x : Fin n → Bool) :
    (valiantGadget a b c d).eval x = ((a.eval x || b.eval x) && (c.eval x || d.eval x)) :=
  rfl

/-- Exact leaf count of `valiantGadget`. -/
@[simp]
theorem valiantGadget_leafSize {n : Nat} (a b c d : MonoFormula n) :
    (valiantGadget a b c d).leafSize = a.leafSize + b.leafSize + (c.leafSize + d.leafSize) :=
  rfl

/-- Exact depth of `valiantGadget`. -/
@[simp]
theorem valiantGadget_depth {n : Nat} (a b c d : MonoFormula n) :
    (valiantGadget a b c d).depth = max (max a.depth b.depth) (max c.depth d.depth) + 2 := by
  simp only [valiantGadget, MonoFormula.depth]
  omega

/-- Dual 4-leaf amplification gadget `(a ∧ b) ∨ (c ∧ d)`. -/
def valiantDualGadget {n : Nat} (a b c d : MonoFormula n) : MonoFormula n :=
  .or (.and a b) (.and c d)

/-- Five-leaf monotone formula computing `MAJ_3`: `(a ∧ b) ∨ (c ∧ (a ∨ b))`. -/
def maj3FiveLeaf {n : Nat} (a b c : MonoFormula n) : MonoFormula n :=
  .or (.and a b) (.and c (.or a b))

/-- Six-leaf symmetric monotone formula computing `MAJ_3`: `(a ∧ b) ∨ ((b ∧ c) ∨ (a ∧ c))`. -/
def maj3SixLeaf {n : Nat} (a b c : MonoFormula n) : MonoFormula n :=
  .or (.and a b) (.or (.and b c) (.and a c))

/-- `maj3FiveLeaf` on `x_0, x_1, x_2` has leaf size `5` and computes `majorityFn 3`. -/
theorem maj3FiveLeaf_spec :
    (maj3FiveLeaf (.var (0 : Fin 3)) (.var 1) (.var 2)).leafSize = 5 ∧
    ∀ x : Fin 3 → Bool,
      (maj3FiveLeaf (.var (0 : Fin 3)) (.var 1) (.var 2)).eval x = majorityFn 3 x := by
  refine ⟨rfl, fun x => ?_⟩
  have hw : hammingWeight x =
      (if x 0 = true then 1 else 0) + (if x 1 = true then 1 else 0) +
      (if x 2 = true then 1 else 0) := by
    unfold hammingWeight
    rw [Finset.card_filter, Fin.sum_univ_three]
  simp only [maj3FiveLeaf, MonoFormula.eval, majorityFn, thresholdFn, hw]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- `maj3SixLeaf` on `x_0, x_1, x_2` has leaf size `6` and computes `majorityFn 3`. -/
theorem maj3SixLeaf_spec :
    (maj3SixLeaf (.var (0 : Fin 3)) (.var 1) (.var 2)).leafSize = 6 ∧
    ∀ x : Fin 3 → Bool,
      (maj3SixLeaf (.var (0 : Fin 3)) (.var 1) (.var 2)).eval x = majorityFn 3 x := by
  refine ⟨rfl, fun x => ?_⟩
  have hw : hammingWeight x =
      (if x 0 = true then 1 else 0) + (if x 1 = true then 1 else 0) +
      (if x 2 = true then 1 else 0) := by
    unfold hammingWeight
    rw [Finset.card_filter, Fin.sum_univ_three]
  simp only [maj3SixLeaf, MonoFormula.eval, majorityFn, thresholdFn, hw]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-! ## Section 2: Valiant's Amplification Map & Golden-Ratio Fixed-Point Dynamics -/

/-- Probability transformation of Valiant's 4-leaf gadget `(a ∨ b) ∧ (c ∨ d)` on four independent
Bernoulli(`p`) inputs: `g(p) = (1 - (1 - p)²)² = (2p - p²)²`. -/
def valiantMap (p : ℝ) : ℝ :=
  (1 - (1 - p) ^ 2) ^ 2

/-- Expanded polynomial form `valiantMap p = (2p - p²)²`. -/
theorem valiantMap_eq_poly (p : ℝ) : valiantMap p = (2 * p - p ^ 2) ^ 2 := by
  unfold valiantMap; ring

/-- Boundary value `valiantMap 0 = 0`. -/
@[simp]
theorem valiantMap_zero : valiantMap 0 = 0 := by
  unfold valiantMap; norm_num

/-- Boundary value `valiantMap 1 = 1`. -/
@[simp]
theorem valiantMap_one : valiantMap 1 = 1 := by
  unfold valiantMap; norm_num

/-- `valiantMap` maps `[0, 1]` into `[0, 1]`. -/
theorem valiantMap_mem_unit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ valiantMap p ∧ valiantMap p ≤ 1 := by
  unfold valiantMap
  constructor
  · exact sq_nonneg _
  · have hq0 : 0 ≤ 1 - p := by linarith
    have hq1 : 1 - p ≤ 1 := by linarith
    have hsq0 : 0 ≤ (1 - p) ^ 2 := sq_nonneg _
    have hsq1 : (1 - p) ^ 2 ≤ 1 := by nlinarith
    nlinarith

/-- `valiantMap` is monotone on `[0, 1]`. -/
theorem valiantMap_mono {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    valiantMap p ≤ valiantMap q := by
  unfold valiantMap
  have h1 : 0 ≤ 1 - q := by linarith
  have h2 : 1 - q ≤ 1 - p := by linarith
  have h3 : (1 - q) ^ 2 ≤ (1 - p) ^ 2 := by nlinarith
  have h4 : 0 ≤ 1 - (1 - p) ^ 2 := by nlinarith
  have h5 : 1 - (1 - p) ^ 2 ≤ 1 - (1 - q) ^ 2 := by linarith
  nlinarith

/-- Iterated `valiantMap` preserves `[0, 1]`. -/
theorem valiantMap_iterate_mem_unit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Nat) :
    0 ≤ valiantMap^[k] p ∧ valiantMap^[k] p ≤ 1 := by
  induction k with
  | zero => exact ⟨hp0, hp1⟩
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact valiantMap_mem_unit ih.1 ih.2

/-- Iterated `valiantMap` is monotone on `[0, 1]`. -/
theorem valiantMap_iterate_mono {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) (k : Nat) :
    valiantMap^[k] p ≤ valiantMap^[k] q := by
  induction k with
  | zero => exact hpq
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hp' := valiantMap_iterate_mem_unit hp0 (le_trans hpq hq1) k
      have hq' := valiantMap_iterate_mem_unit (le_trans hp0 hpq) hq1 k
      exact valiantMap_mono hp'.1 ih hq'.2

/-- The unique interior unstable fixed point of `valiantMap`:
`α = (3 - √5) / 2 = 1 - φ⁻¹ ≈ 0.381966`. -/
noncomputable def goldenAlpha : ℝ :=
  (3 - Real.sqrt 5) / 2

/-- Tight rational enclosure `2236 / 1000 < √5 < 2237 / 1000`. -/
theorem sqrt_five_bounds : (2236 : ℝ) / 1000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

/-- Rational enclosure `3815 / 10000 < goldenAlpha < 382 / 1000`. -/
theorem goldenAlpha_bounds :
    (3815 : ℝ) / 10000 < goldenAlpha ∧ goldenAlpha < 382 / 1000 := by
  unfold goldenAlpha
  have ⟨hlo, hhi⟩ := sqrt_five_bounds
  constructor <;> linarith

/-- `goldenAlpha` lies strictly inside `(0, 1)`. -/
theorem goldenAlpha_mem_Ioo : 0 < goldenAlpha ∧ goldenAlpha < 1 := by
  have ⟨hlo, hhi⟩ := goldenAlpha_bounds
  constructor <;> linarith

/-- Minimal quadratic equation satisfied by `goldenAlpha`: `α² - 3 α + 1 = 0`. -/
theorem goldenAlpha_sq_eq : goldenAlpha ^ 2 - 3 * goldenAlpha + 1 = 0 := by
  unfold goldenAlpha
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith

/-- Golden-ratio fixed point: `valiantMap goldenAlpha = goldenAlpha`. -/
theorem valiantMap_goldenAlpha : valiantMap goldenAlpha = goldenAlpha := by
  have hq := goldenAlpha_sq_eq
  rw [valiantMap_eq_poly]
  have h1 : 2 * goldenAlpha - goldenAlpha ^ 2 = 1 - goldenAlpha := by linarith
  rw [h1]
  nlinarith

/-- Exact fixed-point polynomial identity:
`valiantMap p - p = p * (p - 1) * (p - α) * (p + α - 3)`. -/
theorem valiantMap_sub_self (p : ℝ) :
    valiantMap p - p = p * (p - 1) * (p - goldenAlpha) * (p + goldenAlpha - 3) := by
  have hq := goldenAlpha_sq_eq
  rw [valiantMap_eq_poly]
  linear_combination p * (p - 1) * hq

/-- Uniqueness of `goldenAlpha` as an interior fixed point of `valiantMap` on `(0, 1)`. -/
theorem valiantMap_fixedPoint_unique {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hfix : valiantMap p = p) : p = goldenAlpha := by
  have hzero : p * (p - 1) * (p - goldenAlpha) * (p + goldenAlpha - 3) = 0 := by
    rw [← valiantMap_sub_self, hfix, sub_self]
  have hα := goldenAlpha_mem_Ioo
  have h1 : p ≠ 0 := ne_of_gt hp0
  have h2 : p - 1 ≠ 0 := ne_of_lt (by linarith)
  have h4 : p + goldenAlpha - 3 ≠ 0 := ne_of_lt (by linarith)
  rcases mul_eq_zero.mp hzero with h123 | h4'
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exact absurd h1' h1
      · exact absurd h2' h2
    · linarith
  · exact absurd h4' h4

/-- The exact amplification multiplier `M(p) = 1 + p * (1 - p) * (3 - α - p)` satisfying
`valiantMap p - α = (p - α) * M(p)`. -/
noncomputable def valiantAmpMult (p : ℝ) : ℝ :=
  1 + p * (1 - p) * (3 - goldenAlpha - p)

/-- Exact repulsion factorization: `valiantMap p - α = (p - α) * valiantAmpMult p`. -/
theorem valiantMap_sub_goldenAlpha (p : ℝ) :
    valiantMap p - goldenAlpha = (p - goldenAlpha) * valiantAmpMult p := by
  have h := valiantMap_sub_self p
  unfold valiantAmpMult
  linear_combination h

/-- Exact value of the amplification multiplier (derivative) at the fixed point `α`:
`valiantAmpMult α = 4 * α = 6 - 2 * √5`. -/
theorem valiantAmpMult_goldenAlpha : valiantAmpMult goldenAlpha = 4 * goldenAlpha := by
  have hq := goldenAlpha_sq_eq
  unfold valiantAmpMult
  linear_combination (2 * goldenAlpha + 1) * hq

/-- `valiantAmpMult p ≥ 1` everywhere on `[0, 1]`. -/
theorem valiantAmpMult_ge_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 ≤ valiantAmpMult p := by
  unfold valiantAmpMult
  have hα := goldenAlpha_mem_Ioo
  have h1 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have h2 : 0 ≤ 3 - goldenAlpha - p := by linarith
  have h3 : 0 ≤ p * (1 - p) * (3 - goldenAlpha - p) := mul_nonneg h1 h2
  linarith

/-- On `[0, α]`, `valiantMap p ≤ p`; on `[α, 1]`, `p ≤ valiantMap p`. -/
theorem valiantMap_le_self_of_le_alpha {p : ℝ} (hp0 : 0 ≤ p) (hpα : p ≤ goldenAlpha) :
    valiantMap p ≤ p := by
  have hα := goldenAlpha_mem_Ioo
  have hfac := valiantMap_sub_self p
  have h1 : p * (1 - p) ≥ 0 := mul_nonneg hp0 (by linarith)
  have h2 : goldenAlpha - p ≥ 0 := by linarith
  have h3 : 3 - goldenAlpha - p ≥ 0 := by linarith
  have h4 : p * (1 - p) * (goldenAlpha - p) * (3 - goldenAlpha - p) ≥ 0 :=
    mul_nonneg (mul_nonneg h1 h2) h3
  nlinarith

/-- On `[α, 1]`, `p ≤ valiantMap p`. -/
theorem self_le_valiantMap_of_alpha_le {p : ℝ} (hpα : goldenAlpha ≤ p) (hp1 : p ≤ 1) :
    p ≤ valiantMap p := by
  have hα := goldenAlpha_mem_Ioo
  have hfac := valiantMap_sub_self p
  have h1 : p * (1 - p) ≥ 0 := mul_nonneg (by linarith) (by linarith)
  have h2 : p - goldenAlpha ≥ 0 := by linarith
  have h3 : 3 - goldenAlpha - p ≥ 0 := by linarith
  have h4 : p * (1 - p) * (p - goldenAlpha) * (3 - goldenAlpha - p) ≥ 0 :=
    mul_nonneg (mul_nonneg h1 h2) h3
  nlinarith

/-- Iterated monotonicity below `α`: `p ≤ α ⇒ valiantMap^[k] p ≤ p`. -/
theorem valiantMap_iterate_le_self {p : ℝ} (hp0 : 0 ≤ p) (hpα : p ≤ goldenAlpha) (k : Nat) :
    valiantMap^[k] p ≤ p := by
  induction k with
  | zero => exact le_refl p
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hmem := valiantMap_iterate_mem_unit hp0 (le_trans hpα (le_of_lt goldenAlpha_mem_Ioo.2)) k
      exact le_trans (valiantMap_le_self_of_le_alpha hmem.1 (le_trans ih hpα)) ih

/-- Iterated monotonicity above `α`: `α ≤ p ≤ 1 ⇒ p ≤ valiantMap^[k] p`. -/
theorem self_le_valiantMap_iterate {p : ℝ} (hpα : goldenAlpha ≤ p) (hp1 : p ≤ 1) (k : Nat) :
    p ≤ valiantMap^[k] p := by
  induction k with
  | zero => exact le_refl p
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hmem := valiantMap_iterate_mem_unit (le_trans (le_of_lt goldenAlpha_mem_Ioo.1) hpα) hp1 k
      exact le_trans ih (self_le_valiantMap_of_alpha_le (le_trans hpα ih) hmem.2)

/-! ## Section 3: Phase 1 Repulsion (`≥ 61 / 40`), Middle Bridge (`11` Steps), & Phase 2 Decay -/

/-- **Central Repulsion Bound (`valiantAmpMult_ge_61_40`):**
For every `p ∈ [3/8, 1/2]`, `valiantAmpMult p ≥ 61 / 40 = 1.525`.
Verified via the exact shifted polynomial identity in `u = p - 3/8 ∈ [0, 1/8]`. -/
theorem valiantAmpMult_ge_61_40 {p : ℝ} (hlo : (3 : ℝ) / 8 ≤ p) (hhi : p ≤ 1 / 2) :
    (61 : ℝ) / 40 ≤ valiantAmpMult p := by
  unfold valiantAmpMult
  have hαhi : goldenAlpha < 382 / 1000 := goldenAlpha_bounds.2
  have hp0 : 0 ≤ p * (1 - p) := mul_nonneg (by linarith) (by linarith)
  have hstep1 : p * (1 - p) * (2618 / 1000 - p) ≤ p * (1 - p) * (3 - goldenAlpha - p) := by
    apply mul_le_mul_of_nonneg_left _ hp0
    linarith
  set u : ℝ := p - 3 / 8
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : 0 ≤ 1 / 8 - u := by dsimp only [u]; linarith
  have hpoly :
      p * (1 - p) * (2618 / 1000 - p) - 21 / 40 =
        9 / 12800 + u * (59 / 4000 + 2493 / 1000 * (1 / 8 - u)) + u ^ 3 := by
    dsimp only [u]; ring
  have hnonneg :
      0 ≤ 9 / 12800 + u * (59 / 4000 + 2493 / 1000 * (1 / 8 - u)) + u ^ 3 := by
    positivity
  linarith

/-- Phase 1 escape below `α`: if `p ∈ [0, α]` satisfies `α - p ≥ δ` and `(61 / 40) ^ k * δ ≥ 1 / 8`,
then `valiantMap^[k] p ≤ 3 / 8`. -/
theorem phase1_escape_below {p δ : ℝ} {k : Nat}
    (hp0 : 0 ≤ p) (hgap : δ ≤ goldenAlpha - p)
    (hboost : (1 : ℝ) / 8 ≤ ((61 : ℝ) / 40) ^ k * δ) :
    valiantMap^[k] p ≤ 3 / 8 := by
  by_contra hnot
  have hlt : (3 : ℝ) / 8 < valiantMap^[k] p := lt_of_not_ge hnot
  have hα := goldenAlpha_bounds
  have hpα : p ≤ goldenAlpha := by
    have hδ0 : 0 ≤ δ := by
      have hpow_pos : (0 : ℝ) < ((61 : ℝ) / 40) ^ k := by positivity
      nlinarith
    linarith
  have hiter_gap : ∀ j ≤ k, ((61 : ℝ) / 40) ^ j * (goldenAlpha - p) ≤
      goldenAlpha - valiantMap^[j] p := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hjk
        have hjle : j ≤ k := Nat.le_of_succ_le hjk
        have ihj := ih hjle
        have hmem := valiantMap_iterate_mem_unit hp0 (by linarith) j
        have hmono_k : valiantMap^[k] p ≤ valiantMap^[j] p := by
          have hsub : k = (k - j) + j := (Nat.sub_add_cancel hjle).symm
          rw [hsub, Function.iterate_add_apply]
          exact valiantMap_iterate_le_self hmem.1
            (le_trans (valiantMap_iterate_le_self hp0 hpα j) hpα) (k - j)
        have hlo_j : (3 : ℝ) / 8 ≤ valiantMap^[j] p := le_of_lt (lt_of_lt_of_le hlt hmono_k)
        have hhi_j : valiantMap^[j] p ≤ 1 / 2 := by
          have hle_p := valiantMap_iterate_le_self hp0 hpα j
          linarith
        have hmult := valiantAmpMult_ge_61_40 hlo_j hhi_j
        rw [Function.iterate_succ_apply']
        have hsub := valiantMap_sub_goldenAlpha (valiantMap^[j] p)
        have hdiff_eq : goldenAlpha - valiantMap (valiantMap^[j] p) =
            (goldenAlpha - valiantMap^[j] p) * valiantAmpMult (valiantMap^[j] p) := by linarith
        have hdiff_nn : 0 ≤ goldenAlpha - valiantMap^[j] p := by
          have := valiantMap_iterate_le_self hp0 hpα j; linarith
        rw [hdiff_eq, pow_succ]
        calc ((61 : ℝ) / 40) ^ j * (61 / 40) * (goldenAlpha - p)
            = (61 / 40) * (((61 : ℝ) / 40) ^ j * (goldenAlpha - p)) := by ring
          _ ≤ (61 / 40) * (goldenAlpha - valiantMap^[j] p) :=
              mul_le_mul_of_nonneg_left ihj (by norm_num)
          _ ≤ valiantAmpMult (valiantMap^[j] p) * (goldenAlpha - valiantMap^[j] p) :=
              mul_le_mul_of_nonneg_right hmult hdiff_nn
          _ = (goldenAlpha - valiantMap^[j] p) * valiantAmpMult (valiantMap^[j] p) := by ring
  have hk := hiter_gap k (Nat.le_refl k)
  have h1 : (1 : ℝ) / 8 ≤ goldenAlpha - valiantMap^[k] p := by
    calc (1 : ℝ) / 8 ≤ ((61 : ℝ) / 40) ^ k * δ := hboost
      _ ≤ ((61 : ℝ) / 40) ^ k * (goldenAlpha - p) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
      _ ≤ goldenAlpha - valiantMap^[k] p := hk
  linarith

/-- Phase 1 escape above `α`: if `p ∈ [α, 1]` satisfies `p - α ≥ δ` and `(61 / 40) ^ k * δ ≥ 1 / 8`,
then `1 / 2 ≤ valiantMap^[k] p`. -/
theorem phase1_escape_above {p δ : ℝ} {k : Nat}
    (hp1 : p ≤ 1) (hgap : δ ≤ p - goldenAlpha)
    (hboost : (1 : ℝ) / 8 ≤ ((61 : ℝ) / 40) ^ k * δ) :
    (1 : ℝ) / 2 ≤ valiantMap^[k] p := by
  by_contra hnot
  have hlt : valiantMap^[k] p < 1 / 2 := lt_of_not_ge hnot
  have hα := goldenAlpha_bounds
  have hpα : goldenAlpha ≤ p := by
    have hδ0 : 0 ≤ δ := by
      have hpow_pos : (0 : ℝ) < ((61 : ℝ) / 40) ^ k := by positivity
      nlinarith
    linarith
  have hiter_gap : ∀ j ≤ k, ((61 : ℝ) / 40) ^ j * (p - goldenAlpha) ≤
      valiantMap^[j] p - goldenAlpha := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hjk
        have hjle : j ≤ k := Nat.le_of_succ_le hjk
        have ihj := ih hjle
        have hmem := valiantMap_iterate_mem_unit (by linarith) hp1 j
        have hmono_k : valiantMap^[j] p ≤ valiantMap^[k] p := by
          have hsub : k = (k - j) + j := (Nat.sub_add_cancel hjle).symm
          rw [hsub, Function.iterate_add_apply]
          exact self_le_valiantMap_iterate
            (le_trans hpα (self_le_valiantMap_iterate hpα hp1 j)) hmem.2 (k - j)
        have hhi_j : valiantMap^[j] p ≤ 1 / 2 := le_of_lt (lt_of_le_of_lt hmono_k hlt)
        have hlo_j : (3 : ℝ) / 8 ≤ valiantMap^[j] p := by
          have hge_p := self_le_valiantMap_iterate hpα hp1 j
          linarith
        have hmult := valiantAmpMult_ge_61_40 hlo_j hhi_j
        rw [Function.iterate_succ_apply']
        have hsub := valiantMap_sub_goldenAlpha (valiantMap^[j] p)
        have hdiff_nn : 0 ≤ valiantMap^[j] p - goldenAlpha := by
          have := self_le_valiantMap_iterate hpα hp1 j; linarith
        rw [hsub, pow_succ]
        calc ((61 : ℝ) / 40) ^ j * (61 / 40) * (p - goldenAlpha)
            = (61 / 40) * (((61 : ℝ) / 40) ^ j * (p - goldenAlpha)) := by ring
          _ ≤ (61 / 40) * (valiantMap^[j] p - goldenAlpha) :=
              mul_le_mul_of_nonneg_left ihj (by norm_num)
          _ ≤ valiantAmpMult (valiantMap^[j] p) * (valiantMap^[j] p - goldenAlpha) :=
              mul_le_mul_of_nonneg_right hmult hdiff_nn
          _ = (valiantMap^[j] p - goldenAlpha) * valiantAmpMult (valiantMap^[j] p) := by ring
  have hk := hiter_gap k (Nat.le_refl k)
  have h1 : (1 : ℝ) / 8 ≤ valiantMap^[k] p - goldenAlpha := by
    calc (1 : ℝ) / 8 ≤ ((61 : ℝ) / 40) ^ k * δ := hboost
      _ ≤ ((61 : ℝ) / 40) ^ k * (p - goldenAlpha) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
      _ ≤ valiantMap^[k] p - goldenAlpha := hk
  linarith

/-- Number of middle-bridge amplification steps between `[3/8, 1/2]` and the tail regimes
`p ≤ 1/8` and `p ≥ 3/4`. -/
def valiantMidSteps : Nat := 11

private theorem step_le {x y z : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1)
    (hyz : valiantMap y ≤ z) : valiantMap x ≤ z :=
  le_trans (valiantMap_mono hx0 hxy hy1) hyz

private theorem step_ge {x y z : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1)
    (hzy : z ≤ valiantMap y) : z ≤ valiantMap x :=
  le_trans hzy (valiantMap_mono hy0 hyx hx1)

/-- **Middle Bridge (Lower Side):** Eleven iterations of `valiantMap` map `[0, 3/8]` into `[0, 1/8]`. -/
theorem valiantMap_mid_below {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 3 / 8) :
    valiantMap^[valiantMidSteps] p ≤ 1 / 8 := by
  have h1 : valiantMap^[1] p ≤ 93 / 250 := by
    simpa using step_le hp0 hp (by norm_num) (by unfold valiantMap; norm_num)
  have h2 : valiantMap^[2] p ≤ 367 / 1000 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, Function.iterate_succ_apply']
    exact step_le (valiantMap_iterate_mem_unit hp0 (by linarith) 1).1 h1 (by norm_num)
      (by unfold valiantMap; norm_num)
  have h3 : valiantMap^[3] p ≤ 9 / 25 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Function.iterate_succ_apply']
    exact step_le (valiantMap_iterate_mem_unit hp0 (by linarith) 2).1 h2 (by norm_num)
      (by unfold valiantMap; norm_num)
  have h4 : valiantMap^[4] p ≤ 349 / 1000 := by
    rw [show (4 : Nat) = 3 + 1 from rfl, Function.iterate_succ_apply']
    exact step_le (valiantMap_iterate_mem_unit hp0 (by linarith) 3).1 h3 (by norm_num)
      (by unfold valiantMap; norm_num)
  have h5 : valiantMap^[5] p ≤ 17 / 50 := by
    rw [show (5 : Nat) = 4 + 1 from rfl, Function.iterate_succ_apply']
    exact step_le (valiantMap_iterate_mem_unit hp0 (by linarith) 4).1 h4 (by norm_num)
      (by unfold valiantMap; norm_num)
  have h6 : valiantMap^[6] p ≤ 8 / 25 := by
    rw [Function.iterate_succ_apply' valiantMap 5 p]
    exact step_le (valiantMap_iterate_mem_unit hp0 (by linarith) 5).1 h5 (by norm_num)
      (by unfold valiantMap; norm_num)
  have h7 : valiantMap^[7] p ≤ 29 / 100 := by
    rw [show (7 : Nat) = 6 + 1 from rfl, Function.iterate_succ_apply']
    exact step_le (valiantMap_iterate_mem_unit hp0 (by linarith) 6).1 h6 (by norm_num)
      (by unfold valiantMap; norm_num)
  have h8 : valiantMap^[8] p ≤ 1 / 4 := by
    rw [show (8 : Nat) = 7 + 1 from rfl, Function.iterate_succ_apply']
    exact step_le (valiantMap_iterate_mem_unit hp0 (by linarith) 7).1 h7 (by norm_num)
      (by unfold valiantMap; norm_num)
  have h9 : valiantMap^[9] p ≤ 1 / 5 := by
    rw [show (9 : Nat) = 8 + 1 from rfl, Function.iterate_succ_apply']
    exact step_le (valiantMap_iterate_mem_unit hp0 (by linarith) 8).1 h8 (by norm_num)
      (by unfold valiantMap; norm_num)
  have h10 : valiantMap^[10] p ≤ 13 / 100 := by
    rw [show (10 : Nat) = 9 + 1 from rfl, Function.iterate_succ_apply']
    exact step_le (valiantMap_iterate_mem_unit hp0 (by linarith) 9).1 h9 (by norm_num)
      (by unfold valiantMap; norm_num)
  have h11 : valiantMap^[11] p ≤ 3 / 50 := by
    rw [show (11 : Nat) = 10 + 1 from rfl, Function.iterate_succ_apply']
    exact step_le (valiantMap_iterate_mem_unit hp0 (by linarith) 10).1 h10 (by norm_num)
      (by unfold valiantMap; norm_num)
  dsimp only [valiantMidSteps]
  linarith

/-- **Middle Bridge (Upper Side):** Eleven iterations of `valiantMap` map `[1/2, 1]` into `[3/4, 1]`. -/
theorem valiantMap_mid_above {p : ℝ} (hp : (1 : ℝ) / 2 ≤ p) (hp1 : p ≤ 1) :
    (3 : ℝ) / 4 ≤ valiantMap^[valiantMidSteps] p := by
  have h1 : (14 : ℝ) / 25 ≤ valiantMap^[1] p := by
    simpa using step_ge (by norm_num) hp hp1 (by unfold valiantMap; norm_num)
  have h2 : (13 : ℝ) / 20 ≤ valiantMap^[2] p := by
    rw [show (2 : Nat) = 1 + 1 from rfl, Function.iterate_succ_apply']
    exact step_ge (by norm_num) h1 (valiantMap_iterate_mem_unit (by linarith) hp1 1).2
      (by unfold valiantMap; norm_num)
  have h3 : (3 : ℝ) / 4 ≤ valiantMap^[3] p := by
    rw [Function.iterate_succ_apply' valiantMap 2 p]
    exact step_ge (by norm_num) h2 (valiantMap_iterate_mem_unit (by linarith) hp1 2).2
      (by unfold valiantMap; norm_num)
  have h3mem := valiantMap_iterate_mem_unit (by linarith) hp1 3
  have hα := goldenAlpha_bounds.2
  have h11 : valiantMap^[3] p ≤ valiantMap^[11] p := by
    rw [show (11 : Nat) = 8 + 3 from rfl, Function.iterate_add_apply]
    exact self_le_valiantMap_iterate (by linarith) h3mem.2 8
  dsimp only [valiantMidSteps]
  linarith

/-- One-step quadratic decay on the lower tail: `valiantMap p ≤ 4 * p²` for `p ∈ [0, 1]`. -/
theorem valiantMap_le_four_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    valiantMap p ≤ 4 * p ^ 2 := by
  rw [valiantMap_eq_poly]
  have h : 4 * p ^ 2 - (2 * p - p ^ 2) ^ 2 = p ^ 3 * (4 - p) := by ring
  have hnn : 0 ≤ p ^ 3 * (4 - p) := mul_nonneg (pow_nonneg hp0 3) (by linarith)
  linarith

/-- One-step quadratic decay on the upper tail: `1 - valiantMap p ≤ 2 * (1 - p)²` for all `p`. -/
theorem one_sub_valiantMap_le_two_sq (p : ℝ) : 1 - valiantMap p ≤ 2 * (1 - p) ^ 2 := by
  unfold valiantMap
  have h : 2 * (1 - p) ^ 2 - (1 - (1 - (1 - p) ^ 2) ^ 2) = (1 - p) ^ 4 := by ring
  have h4 : 0 ≤ (1 - p) ^ 4 := by positivity
  linarith

/-- Iterated Phase 2 decay on the lower tail: `4 * g^[m](p) ≤ (4 * p) ^ (2 ^ m)` on `[0, 1]`. -/
theorem valiantMap_iterate_four_mul_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : Nat) :
    4 * valiantMap^[m] p ≤ (4 * p) ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hmem := valiantMap_iterate_mem_unit hp0 hp1 m
      have hstep := valiantMap_le_four_sq hmem.1 hmem.2
      have h4nn : 0 ≤ 4 * valiantMap^[m] p := by linarith
      calc 4 * valiantMap (valiantMap^[m] p)
          ≤ 4 * (4 * (valiantMap^[m] p) ^ 2) := by linarith
        _ = (4 * valiantMap^[m] p) ^ 2 := by ring
        _ ≤ ((4 * p) ^ (2 ^ m)) ^ 2 := by nlinarith
        _ = (4 * p) ^ (2 ^ (m + 1)) := by rw [← pow_mul, pow_succ]

/-- Iterated Phase 2 decay on the upper tail:
`2 * (1 - g^[m](p)) ≤ (2 * (1 - p)) ^ (2 ^ m)` on `[0, 1]`. -/
theorem valiantMap_iterate_two_mul_one_sub_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : Nat) :
    2 * (1 - valiantMap^[m] p) ≤ (2 * (1 - p)) ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hmem := valiantMap_iterate_mem_unit hp0 hp1 m
      have hstep := one_sub_valiantMap_le_two_sq (valiantMap^[m] p)
      have h2nn : 0 ≤ 2 * (1 - valiantMap^[m] p) := by linarith
      calc 2 * (1 - valiantMap (valiantMap^[m] p))
          ≤ 2 * (2 * (1 - valiantMap^[m] p) ^ 2) := by linarith
        _ = (2 * (1 - valiantMap^[m] p)) ^ 2 := by ring
        _ ≤ ((2 * (1 - p)) ^ (2 ^ m)) ^ 2 := by nlinarith
        _ = (2 * (1 - p)) ^ (2 ^ (m + 1)) := by rw [← pow_mul, pow_succ]

/-- **Phase 2 Tail Decay (Lower Side):** if `0 ≤ p ≤ 1/8` and `n ≤ 2 ^ m`, then
`valiantMap^[m] p < (1 / 2) ^ n`. -/
theorem phase2_tail_below {p : ℝ} {n m : Nat}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 8) (hm : n ≤ 2 ^ m) :
    valiantMap^[m] p < ((1 : ℝ) / 2) ^ n := by
  have h1 := valiantMap_iterate_four_mul_le hp0 (by linarith) m
  have h2 : (4 * p) ^ (2 ^ m) ≤ ((1 : ℝ) / 2) ^ (2 ^ m) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (2 ^ m)
  have h3 : ((1 : ℝ) / 2) ^ (2 ^ m) ≤ ((1 : ℝ) / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ n := by positivity
  linarith

/-- **Phase 2 Tail Decay (Upper Side):** if `3/4 ≤ p ≤ 1` and `n ≤ 2 ^ m`, then
`1 - valiantMap^[m] p < (1 / 2) ^ n`. -/
theorem phase2_tail_above {p : ℝ} {n m : Nat}
    (hp : (3 : ℝ) / 4 ≤ p) (hp1 : p ≤ 1) (hm : n ≤ 2 ^ m) :
    1 - valiantMap^[m] p < ((1 : ℝ) / 2) ^ n := by
  have h1 := valiantMap_iterate_two_mul_one_sub_le (by linarith) hp1 m
  have h2 : (2 * (1 - p)) ^ (2 ^ m) ≤ ((1 : ℝ) / 2) ^ (2 ^ m) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (2 ^ m)
  have h3 : ((1 : ℝ) / 2) ^ (2 ^ m) ≤ ((1 : ℝ) / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ n := by positivity
  linarith

/-- **Combined 3-Phase Amplification (Lower Side):** boosts any gap `α - p ≥ δ` to error `< 2^{-n}`
in `k₁ + valiantMidSteps + k₂` levels. -/
theorem valiantMap_three_phase_below {p δ : ℝ} {n k₁ k₂ : Nat}
    (hp0 : 0 ≤ p) (hgap : δ ≤ goldenAlpha - p)
    (hboost : (1 : ℝ) / 8 ≤ ((61 : ℝ) / 40) ^ k₁ * δ)
    (hm : n ≤ 2 ^ k₂) :
    valiantMap^[k₁ + valiantMidSteps + k₂] p < ((1 : ℝ) / 2) ^ n := by
  have hp1 : p ≤ 1 := by
    have hα := goldenAlpha_mem_Ioo
    have hδ0 : 0 ≤ δ := by
      have hpow : (0 : ℝ) < ((61 : ℝ) / 40) ^ k₁ := by positivity
      nlinarith
    linarith
  have h1 : valiantMap^[k₁] p ≤ 3 / 8 := phase1_escape_below hp0 hgap hboost
  have hm1 := valiantMap_iterate_mem_unit hp0 hp1 k₁
  have h2 : valiantMap^[valiantMidSteps] (valiantMap^[k₁] p) ≤ 1 / 8 :=
    valiantMap_mid_below hm1.1 h1
  have hm2 := valiantMap_iterate_mem_unit hm1.1 hm1.2 valiantMidSteps
  have h3 := phase2_tail_below hm2.1 h2 hm
  have hcomp : valiantMap^[k₁ + valiantMidSteps + k₂] p =
      valiantMap^[k₂] (valiantMap^[valiantMidSteps] (valiantMap^[k₁] p)) := by
    rw [Nat.add_comm (k₁ + valiantMidSteps) k₂, Function.iterate_add_apply,
      Nat.add_comm k₁ valiantMidSteps, Function.iterate_add_apply]
  rw [hcomp]
  exact h3

/-- **Combined 3-Phase Amplification (Upper Side):** boosts any gap `p - α ≥ δ` to error `< 2^{-n}`
in `k₁ + valiantMidSteps + k₂` levels. -/
theorem valiantMap_three_phase_above {p δ : ℝ} {n k₁ k₂ : Nat}
    (hp1 : p ≤ 1) (hgap : δ ≤ p - goldenAlpha)
    (hboost : (1 : ℝ) / 8 ≤ ((61 : ℝ) / 40) ^ k₁ * δ)
    (hm : n ≤ 2 ^ k₂) :
    1 - valiantMap^[k₁ + valiantMidSteps + k₂] p < ((1 : ℝ) / 2) ^ n := by
  have hp0 : 0 ≤ p := by
    have hα := goldenAlpha_mem_Ioo
    have hδ0 : 0 ≤ δ := by
      have hpow : (0 : ℝ) < ((61 : ℝ) / 40) ^ k₁ := by positivity
      nlinarith
    linarith
  have h1 : (1 : ℝ) / 2 ≤ valiantMap^[k₁] p := phase1_escape_above hp1 hgap hboost
  have hm1 := valiantMap_iterate_mem_unit hp0 hp1 k₁
  have h2 : (3 : ℝ) / 4 ≤ valiantMap^[valiantMidSteps] (valiantMap^[k₁] p) :=
    valiantMap_mid_above h1 hm1.2
  have hm2 := valiantMap_iterate_mem_unit hm1.1 hm1.2 valiantMidSteps
  have h3 := phase2_tail_above h2 hm2.2 hm
  have hcomp : valiantMap^[k₁ + valiantMidSteps + k₂] p =
      valiantMap^[k₂] (valiantMap^[valiantMidSteps] (valiantMap^[k₁] p)) := by
    rw [Nat.add_comm (k₁ + valiantMidSteps) k₂, Function.iterate_add_apply,
      Nat.add_comm k₁ valiantMidSteps, Function.iterate_add_apply]
  rw [hcomp]
  exact h3

/-- Exact integer inequality witnessing `log_{61/40}(4) < 3.3 = 33 / 10`:
`4 ^ 10 * 40 ^ 33 ≤ 61 ^ 33`. -/
theorem valiant_phase1_exponent_ineq : 4 ^ 10 * 40 ^ 33 ≤ 61 ^ 33 := by
  norm_num

/-- Two steps of `61 / 40` more than double (`2 * 40 ^ 2 ≤ 61 ^ 2`). -/
theorem sixtyone_sq_ge_two_forty_sq : 2 * 40 ^ 2 ≤ 61 ^ 2 := by
  norm_num

/-- Existence of a Phase-1 iteration count `k₁` with `n * 40 ^ k₁ ≤ 61 ^ k₁`,
`k₁ ≤ 2 * Nat.log 2 n + 2`, and `(4 ^ k₁) ^ 10 ≤ 4 ^ 10 * n ^ 33`. -/
theorem valiant_phase1_params (n : Nat) (hn : 1 ≤ n) :
    ∃ k₁ : Nat,
      n * 40 ^ k₁ ≤ 61 ^ k₁ ∧
      k₁ ≤ 2 * Nat.log 2 n + 2 ∧
      (4 ^ k₁) ^ 10 ≤ 4 ^ 10 * n ^ 33 := by
  have hex : ∃ k : Nat, n * 40 ^ k ≤ 61 ^ k := by
    let m := Nat.log 2 n + 1
    refine ⟨2 * m, ?_⟩
    have hn_le : n ≤ 2 ^ m := le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
    have hpow : 2 ^ m * 40 ^ (2 * m) ≤ 61 ^ (2 * m) := by
      calc 2 ^ m * 40 ^ (2 * m)
          = 2 ^ m * (40 ^ 2) ^ m := by rw [pow_mul]
        _ = (2 * 40 ^ 2) ^ m := (mul_pow 2 (40 ^ 2) m).symm
        _ ≤ (61 ^ 2) ^ m := Nat.pow_le_pow_left sixtyone_sq_ge_two_forty_sq m
        _ = 61 ^ (2 * m) := (pow_mul 61 2 m).symm
    exact Nat.le_trans (Nat.mul_le_mul_right _ hn_le) hpow
  classical
  let k₁ := Nat.find hex
  have hk₁ : n * 40 ^ k₁ ≤ 61 ^ k₁ := Nat.find_spec hex
  have hk₁_le : k₁ ≤ 2 * Nat.log 2 n + 2 := by
    let m := Nat.log 2 n + 1
    have h2m : n * 40 ^ (2 * m) ≤ 61 ^ (2 * m) := by
      have hn_le : n ≤ 2 ^ m := le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
      have hpow : 2 ^ m * 40 ^ (2 * m) ≤ 61 ^ (2 * m) := by
        calc 2 ^ m * 40 ^ (2 * m)
            = 2 ^ m * (40 ^ 2) ^ m := by rw [pow_mul]
          _ = (2 * 40 ^ 2) ^ m := (mul_pow 2 (40 ^ 2) m).symm
          _ ≤ (61 ^ 2) ^ m := Nat.pow_le_pow_left sixtyone_sq_ge_two_forty_sq m
          _ = 61 ^ (2 * m) := (pow_mul 61 2 m).symm
      exact Nat.le_trans (Nat.mul_le_mul_right _ hn_le) hpow
    have hmin : k₁ ≤ 2 * m := Nat.find_min' hex h2m
    dsimp only [m] at hmin
    omega
  have hpow10 : (4 ^ k₁) ^ 10 ≤ 4 ^ 10 * n ^ 33 := by
    cases hk : k₁ with
    | zero =>
        have hn33 : 1 ≤ n ^ 33 := Nat.one_le_pow 33 n hn
        simp only [pow_zero, one_pow]
        calc 1 ≤ 4 ^ 10 := Nat.one_le_pow 10 4 (by omega)
          _ = 4 ^ 10 * 1 := (Nat.mul_one _).symm
          _ ≤ 4 ^ 10 * n ^ 33 := Nat.mul_le_mul_left _ hn33
    | succ r =>
        have hr_lt : r < k₁ := by omega
        have hr_not : ¬ (n * 40 ^ r ≤ 61 ^ r) := Nat.find_min hex hr_lt
        have hr_le : 61 ^ r ≤ n * 40 ^ r := by omega
        have hmul : (4 ^ r) ^ 10 * 40 ^ (33 * r) ≤ n ^ 33 * 40 ^ (33 * r) := by
          calc (4 ^ r) ^ 10 * 40 ^ (33 * r)
              = (4 ^ 10) ^ r * (40 ^ 33) ^ r := by
                  rw [← pow_mul, Nat.mul_comm r 10, pow_mul, pow_mul]
            _ = (4 ^ 10 * 40 ^ 33) ^ r := (mul_pow _ _ r).symm
            _ ≤ (61 ^ 33) ^ r := Nat.pow_le_pow_left valiant_phase1_exponent_ineq r
            _ = (61 ^ r) ^ 33 := by rw [← pow_mul, Nat.mul_comm 33 r, pow_mul]
            _ ≤ (n * 40 ^ r) ^ 33 := Nat.pow_le_pow_left hr_le 33
            _ = n ^ 33 * (40 ^ r) ^ 33 := mul_pow n (40 ^ r) 33
            _ = n ^ 33 * 40 ^ (33 * r) := by rw [← pow_mul, Nat.mul_comm r 33]
        have h40pos : 0 < 40 ^ (33 * r) := Nat.pos_of_ne_zero (by positivity)
        have hbase : (4 ^ r) ^ 10 ≤ n ^ 33 := Nat.le_of_mul_le_mul_right hmul h40pos
        calc (4 ^ (r + 1)) ^ 10
            = 4 ^ 10 * (4 ^ r) ^ 10 := by rw [pow_succ 4 r, mul_pow]; ring
          _ ≤ 4 ^ 10 * n ^ 33 := Nat.mul_le_mul_left _ hbase
  exact ⟨k₁, hk₁, hk₁_le, hpow10⟩

/-- Combined total iteration count `k = k₁ + 11 + k₂` satisfying:
- Phase-1 boost `(61/40)^k₁ * (1/(16n)) ≥ 1/8`,
- Phase-2 tail `n ≤ 2 ^ k₂`,
- Logarithmic depth `2 * k ≤ 6 * Nat.log 2 n + 32`,
- Sub-`n^{5.3}` leaf count `(4 ^ k) ^ 10 ≤ (256 * 4 ^ 11) ^ 10 * n ^ 53`. -/
theorem valiant_total_params (n : Nat) (hn : 1 ≤ n) :
    ∃ k₁ k₂ : Nat,
      (1 : ℝ) / 8 ≤ ((61 : ℝ) / 40) ^ k₁ * (1 / (16 * (n : ℝ))) ∧
      n ≤ 2 ^ k₂ ∧
      2 * (k₁ + valiantMidSteps + k₂) ≤ 6 * Nat.log 2 n + 32 ∧
      (4 ^ (k₁ + valiantMidSteps + k₂)) ^ 10 ≤ (256 * 4 ^ 11) ^ 10 * n ^ 53 := by
  obtain ⟨k₁, hk₁_pow, hk₁_log, hk₁_size⟩ := valiant_phase1_params (2 * n) (by omega)
  let k₂ := Nat.log 2 n + 1
  refine ⟨k₁, k₂, ?_, ?_, ?_, ?_⟩
  · have hcast : ((2 * n : Nat) : ℝ) * (40 : ℝ) ^ k₁ ≤ (61 : ℝ) ^ k₁ := by exact_mod_cast hk₁_pow
    have h40pos : (0 : ℝ) < (40 : ℝ) ^ k₁ := by positivity
    have hdiv : (2 * (n : ℝ)) ≤ ((61 : ℝ) / 40) ^ k₁ := by
      rw [div_pow, le_div_iff₀ h40pos]
      simpa [Nat.cast_mul] using hcast
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have heq : (1 : ℝ) / 8 = (2 * (n : ℝ)) * (1 / (16 * (n : ℝ))) := by field_simp; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  · exact le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  · have hlog2n : Nat.log 2 (2 * n) ≤ Nat.log 2 n + 1 := by
      have hlt : 2 * n < 2 ^ (Nat.log 2 n + 2) := by
        have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
        rw [show Nat.log 2 n + 2 = (Nat.log 2 n + 1) + 1 from rfl, pow_succ]
        omega
      have hlt2 : Nat.log 2 (2 * n) < Nat.log 2 n + 2 :=
        (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hlt
      omega
    dsimp only [k₂, valiantMidSteps]; omega
  · have hlog_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hk2_size : 4 ^ k₂ ≤ 4 * n ^ 2 := by
      calc 4 ^ (Nat.log 2 n + 1)
          = 4 * 4 ^ Nat.log 2 n := by rw [pow_succ, Nat.mul_comm]
        _ = 4 * (2 ^ 2) ^ Nat.log 2 n := rfl
        _ = 4 * (2 ^ Nat.log 2 n) ^ 2 := by rw [← pow_mul, Nat.mul_comm 2, pow_mul]
        _ ≤ 4 * n ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hlog_le 2)
    have hk2_pow10 : (4 ^ k₂) ^ 10 ≤ 4 ^ 10 * n ^ 20 := by
      calc (4 ^ k₂) ^ 10
          ≤ (4 * n ^ 2) ^ 10 := Nat.pow_le_pow_left hk2_size 10
        _ = 4 ^ 10 * (n ^ 2) ^ 10 := mul_pow 4 (n ^ 2) 10
        _ = 4 ^ 10 * n ^ 20 := by rw [← pow_mul]
    have hsplit : 4 ^ (k₁ + valiantMidSteps + k₂) = 4 ^ 11 * 4 ^ k₁ * 4 ^ k₂ := by
      dsimp only [valiantMidSteps]
      rw [pow_add, pow_add]
      ring
    have hconst : 4 ^ 10 * 2 ^ 33 * 4 ^ 10 ≤ 256 ^ 10 := by norm_num
    rw [hsplit, mul_pow, mul_pow]
    calc (4 ^ 11) ^ 10 * (4 ^ k₁) ^ 10 * (4 ^ k₂) ^ 10
        ≤ (4 ^ 11) ^ 10 * (4 ^ 10 * (2 * n) ^ 33) * (4 ^ 10 * n ^ 20) := by
            have h1 := Nat.mul_le_mul_left ((4 ^ 11) ^ 10) hk₁_size
            exact Nat.mul_le_mul h1 hk2_pow10
      _ = (4 ^ 11) ^ 10 * (4 ^ 10 * 2 ^ 33 * 4 ^ 10) * n ^ 53 := by
            rw [mul_pow]; ring
      _ ≤ (4 ^ 11) ^ 10 * 256 ^ 10 * n ^ 53 := by
            have h1 := Nat.mul_le_mul_left ((4 ^ 11) ^ 10) hconst
            exact Nat.mul_le_mul_right (n ^ 53) h1
      _ = (256 * 4 ^ 11) ^ 10 * n ^ 53 := by rw [mul_pow]; ring

/-! ## Section 4: `MAJ_3` Amplification Comparison & Minimum Leaf Size -/

/-- Exact probability transformation of `MAJ_3` on three independent Bernoulli(`p`) inputs:
`3 p² - 2 p³`. -/
def maj3Map (p : ℝ) : ℝ :=
  3 * p ^ 2 - 2 * p ^ 3

/-- Fixed point `maj3Map (1/2) = 1/2`. -/
theorem maj3Map_half : maj3Map (1 / 2) = 1 / 2 := by
  unfold maj3Map; norm_num

/-- Exact repulsion factorization of `maj3Map` around `1/2`:
`maj3Map p - 1/2 = (p - 1/2) * (3/2 - 2 * (p - 1/2)²)`, giving fixed-point derivative `3/2`. -/
theorem maj3Map_sub_half (p : ℝ) :
    maj3Map p - 1 / 2 = (p - 1 / 2) * (3 / 2 - 2 * (p - 1 / 2) ^ 2) := by
  unfold maj3Map; ring

/-- Valiant's fixed-point amplification slope `4 α = 6 - 2 √5` strictly exceeds the `MAJ_3`
fixed-point slope `3 / 2` (equivalent to `81 > 80`). -/
theorem valiant_slope_gt_maj3_slope : (3 : ℝ) / 2 < valiantAmpMult goldenAlpha := by
  rw [valiantAmpMult_goldenAlpha]
  unfold goldenAlpha
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

/-- Helper: weight-1 indicator vector `e_j : Fin 3 → Bool`. -/
private def unitVec3 (j : Fin 3) : Fin 3 → Bool :=
  fun i => decide (i = j)

/-- Helper: weight-2 co-indicator vector `1 - e_j : Fin 3 → Bool`. -/
private def coUnitVec3 (j : Fin 3) : Fin 3 → Bool :=
  fun i => decide (i ≠ j)

private theorem majorityFn3_unitVec3 (j : Fin 3) : majorityFn 3 (unitVec3 j) = false := by
  fin_cases j <;> decide

private theorem majorityFn3_coUnitVec3 (j : Fin 3) : majorityFn 3 (coUnitVec3 j) = true := by
  fin_cases j <;> decide

private theorem leafSize_eq_one_cases {n : Nat} {φ : MonoFormula n} (h : φ.leafSize = 1) :
    (∃ i : Fin n, φ = .var i) ∨ (∃ b : Bool, φ = .const b) := by
  cases φ with
  | var i => exact Or.inl ⟨i, rfl⟩
  | const b => exact Or.inr ⟨b, rfl⟩
  | and l r =>
      have := l.leafSize_pos; have := r.leafSize_pos
      simp [MonoFormula.leafSize] at h; omega
  | or l r =>
      have := l.leafSize_pos; have := r.leafSize_pos
      simp [MonoFormula.leafSize] at h; omega

/-- A monotone formula on `Fin 3` of leaf size `≤ 2` that evaluates to `true` on all three
weight-2 inputs either is identically `true` or is `var i ∨ var j` (for some `i, j : Fin 3`). -/
private theorem leafSize_le_two_true_on_weight2 (φ : MonoFormula 3) (hsz : φ.leafSize ≤ 2)
    (h2 : ∀ k : Fin 3, φ.eval (coUnitVec3 k) = true) :
    (∀ x, φ.eval x = true) ∨ ∃ i j : Fin 3, i ≠ j ∧ ∀ x, φ.eval x = (x i || x j) := by
  cases φ with
  | const b =>
      cases b
      · exfalso; have := h2 0; simp [MonoFormula.eval] at this
      · left; intro _; rfl
  | var i =>
      exfalso; have := h2 i; simp [MonoFormula.eval, coUnitVec3] at this
  | and l r =>
      have hl1 : l.leafSize = 1 := by
        have := l.leafSize_pos; have := r.leafSize_pos; simp [MonoFormula.leafSize] at hsz; omega
      have hr1 : r.leafSize = 1 := by
        have := l.leafSize_pos; have := r.leafSize_pos; simp [MonoFormula.leafSize] at hsz; omega
      rcases leafSize_eq_one_cases hl1 with ⟨i, rfl⟩ | ⟨b₁, rfl⟩ <;>
        rcases leafSize_eq_one_cases hr1 with ⟨j, rfl⟩ | ⟨b₂, rfl⟩
      · exfalso; have := h2 i; simp [MonoFormula.eval, coUnitVec3] at this
      · exfalso; have := h2 i; simp [MonoFormula.eval, coUnitVec3] at this
      · exfalso; have := h2 j; simp [MonoFormula.eval, coUnitVec3] at this
      · cases b₁ <;> cases b₂
        · exfalso; have := h2 0; simp [MonoFormula.eval] at this
        · exfalso; have := h2 0; simp [MonoFormula.eval] at this
        · exfalso; have := h2 0; simp [MonoFormula.eval] at this
        · left; intro _; rfl
  | or l r =>
      have hl1 : l.leafSize = 1 := by
        have := l.leafSize_pos; have := r.leafSize_pos; simp [MonoFormula.leafSize] at hsz; omega
      have hr1 : r.leafSize = 1 := by
        have := l.leafSize_pos; have := r.leafSize_pos; simp [MonoFormula.leafSize] at hsz; omega
      rcases leafSize_eq_one_cases hl1 with ⟨i, rfl⟩ | ⟨b₁, rfl⟩ <;>
        rcases leafSize_eq_one_cases hr1 with ⟨j, rfl⟩ | ⟨b₂, rfl⟩
      · by_cases hij : i = j
        · subst hij; exfalso; have := h2 i; simp [MonoFormula.eval, coUnitVec3] at this
        · right; exact ⟨i, j, hij, fun _ => rfl⟩
      · cases b₂
        · exfalso; have := h2 i; simp [MonoFormula.eval, coUnitVec3] at this
        · left; intro _; simp [MonoFormula.eval]
      · cases b₁
        · exfalso; have := h2 j; simp [MonoFormula.eval, coUnitVec3] at this
        · left; intro _; simp [MonoFormula.eval]
      · cases b₁ <;> cases b₂
        · exfalso; have := h2 0; simp [MonoFormula.eval] at this
        · left; intro _; rfl
        · left; intro _; rfl
        · left; intro _; rfl

/-- Dual characterization: a monotone formula on `Fin 3` of leaf size `≤ 2` that evaluates to
`false` on all three weight-1 inputs either is identically `false` or is `var i ∧ var j`. -/
private theorem leafSize_le_two_false_on_weight1 (φ : MonoFormula 3) (hsz : φ.leafSize ≤ 2)
    (h1 : ∀ k : Fin 3, φ.eval (unitVec3 k) = false) :
    (∀ x, φ.eval x = false) ∨ ∃ i j : Fin 3, i ≠ j ∧ ∀ x, φ.eval x = (x i && x j) := by
  cases φ with
  | const b =>
      cases b
      · left; intro _; rfl
      · exfalso; have := h1 0; simp [MonoFormula.eval] at this
  | var i =>
      exfalso; have := h1 i; simp [MonoFormula.eval, unitVec3] at this
  | or l r =>
      have hl1 : l.leafSize = 1 := by
        have := l.leafSize_pos; have := r.leafSize_pos; simp [MonoFormula.leafSize] at hsz; omega
      have hr1 : r.leafSize = 1 := by
        have := l.leafSize_pos; have := r.leafSize_pos; simp [MonoFormula.leafSize] at hsz; omega
      rcases leafSize_eq_one_cases hl1 with ⟨i, rfl⟩ | ⟨b₁, rfl⟩ <;>
        rcases leafSize_eq_one_cases hr1 with ⟨j, rfl⟩ | ⟨b₂, rfl⟩
      · exfalso; have := h1 i; simp [MonoFormula.eval, unitVec3] at this
      · exfalso; have := h1 i; simp [MonoFormula.eval, unitVec3] at this
      · exfalso; have := h1 j; simp [MonoFormula.eval, unitVec3] at this
      · cases b₁ <;> cases b₂
        · left; intro _; rfl
        · exfalso; have := h1 0; simp [MonoFormula.eval] at this
        · exfalso; have := h1 0; simp [MonoFormula.eval] at this
        · exfalso; have := h1 0; simp [MonoFormula.eval] at this
  | and l r =>
      have hl1 : l.leafSize = 1 := by
        have := l.leafSize_pos; have := r.leafSize_pos; simp [MonoFormula.leafSize] at hsz; omega
      have hr1 : r.leafSize = 1 := by
        have := l.leafSize_pos; have := r.leafSize_pos; simp [MonoFormula.leafSize] at hsz; omega
      rcases leafSize_eq_one_cases hl1 with ⟨i, rfl⟩ | ⟨b₁, rfl⟩ <;>
        rcases leafSize_eq_one_cases hr1 with ⟨j, rfl⟩ | ⟨b₂, rfl⟩
      · by_cases hij : i = j
        · subst hij; exfalso; have := h1 i; simp [MonoFormula.eval, unitVec3] at this
        · right; exact ⟨i, j, hij, fun _ => rfl⟩
      · cases b₂
        · left; intro _; simp [MonoFormula.eval]
        · exfalso; have := h1 i; simp [MonoFormula.eval, unitVec3] at this
      · cases b₁
        · left; intro _; simp [MonoFormula.eval]
        · exfalso; have := h1 j; simp [MonoFormula.eval, unitVec3] at this
      · cases b₁ <;> cases b₂
        · left; intro _; rfl
        · left; intro _; rfl
        · left; intro _; rfl
        · exfalso; have := h1 0; simp [MonoFormula.eval] at this

private theorem leafSize_ge_two_of_true_on_weight2_and_false_somewhere (φ : MonoFormula 3)
    (h2 : ∀ k : Fin 3, φ.eval (coUnitVec3 k) = true)
    (hf : ∃ x, φ.eval x = false) : 2 ≤ φ.leafSize := by
  by_contra hnot
  have h1 : φ.leafSize = 1 := by have := φ.leafSize_pos; omega
  rcases leafSize_eq_one_cases h1 with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · have := h2 a; simp [MonoFormula.eval, coUnitVec3] at this
  · cases b
    · have := h2 0; simp [MonoFormula.eval] at this
    · obtain ⟨x, hx⟩ := hf; simp [MonoFormula.eval] at hx

private theorem leafSize_ge_two_of_false_on_weight1_and_true_somewhere (φ : MonoFormula 3)
    (h1 : ∀ k : Fin 3, φ.eval (unitVec3 k) = false)
    (ht : ∃ x, φ.eval x = true) : 2 ≤ φ.leafSize := by
  by_contra hnot
  have hsz1 : φ.leafSize = 1 := by have := φ.leafSize_pos; omega
  rcases leafSize_eq_one_cases hsz1 with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · have := h1 a; simp [MonoFormula.eval, unitVec3] at this
  · cases b
    · obtain ⟨x, hx⟩ := ht; simp [MonoFormula.eval] at hx
    · have := h1 0; simp [MonoFormula.eval] at this

/-- **Lower Bound on `MAJ_3` Monotone Formula Size (`maj3_min_leafSize_ge_five`):**
Every fan-in-2 monotone formula computing `MAJ_3` has at least `5` leaves (achieved by
`maj3FiveLeaf`). -/
theorem maj3_min_leafSize_ge_five (φ : MonoFormula 3)
    (hcomp : ∀ x : Fin 3 → Bool, φ.eval x = majorityFn 3 x) :
    5 ≤ φ.leafSize := by
  induction φ with
  | var i =>
      exfalso
      have h := hcomp (unitVec3 i)
      rw [majorityFn3_unitVec3] at h
      simp [MonoFormula.eval, unitVec3] at h
  | const b =>
      exfalso
      cases b
      · have h := hcomp (coUnitVec3 0)
        rw [majorityFn3_coUnitVec3] at h
        simp [MonoFormula.eval] at h
      · have h := hcomp (unitVec3 0)
        rw [majorityFn3_unitVec3] at h
        simp [MonoFormula.eval] at h
  | and l r ihl ihr =>
      have hl2 : ∀ k : Fin 3, l.eval (coUnitVec3 k) = true := fun k => by
        have h := hcomp (coUnitVec3 k)
        rw [majorityFn3_coUnitVec3] at h
        simp [MonoFormula.eval, Bool.and_eq_true] at h
        exact h.1
      have hr2 : ∀ k : Fin 3, r.eval (coUnitVec3 k) = true := fun k => by
        have h := hcomp (coUnitVec3 k)
        rw [majorityFn3_coUnitVec3] at h
        simp [MonoFormula.eval, Bool.and_eq_true] at h
        exact h.2
      by_cases hlsz : l.leafSize ≤ 2
      · rcases leafSize_le_two_true_on_weight2 l hlsz hl2 with hlT | ⟨i, j, hij, hlor⟩
        · have hrcomp : ∀ x, r.eval x = majorityFn 3 x := fun x => by
            have h := hcomp x; simp [MonoFormula.eval, hlT x] at h; exact h
          have := ihr hrcomp; have := l.leafSize_pos; simp [MonoFormula.leafSize]; omega
        · by_cases hrsz : r.leafSize ≤ 2
          · rcases leafSize_le_two_true_on_weight2 r hrsz hr2 with hrT | ⟨u, v, huv, hror⟩
            · have hlcomp : ∀ x, l.eval x = majorityFn 3 x := fun x => by
                have h := hcomp x; simp [MonoFormula.eval, hrT x] at h; exact h
              have := ihl hlcomp; have := r.leafSize_pos; simp [MonoFormula.leafSize]; omega
            · exfalso
              have hinter : ∃ m : Fin 3, (m = i ∨ m = j) ∧ (m = u ∨ m = v) := by
                fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;> simp_all
              obtain ⟨m, hm1, hm2⟩ := hinter
              have hm := hcomp (unitVec3 m)
              rw [majorityFn3_unitVec3] at hm
              simp only [MonoFormula.eval, hlor, hror, unitVec3] at hm
              rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> simp at hm
          · have hlge : 2 ≤ l.leafSize :=
              leafSize_ge_two_of_true_on_weight2_and_false_somewhere l hl2
                ⟨fun _ => false, by simp [hlor]⟩
            simp [MonoFormula.leafSize]; omega
      · by_cases hrsz : r.leafSize ≤ 2
        · rcases leafSize_le_two_true_on_weight2 r hrsz hr2 with hrT | ⟨u, v, huv, hror⟩
          · have hlcomp : ∀ x, l.eval x = majorityFn 3 x := fun x => by
              have h := hcomp x; simp [MonoFormula.eval, hrT x] at h; exact h
            have := ihl hlcomp; have := r.leafSize_pos; simp [MonoFormula.leafSize]; omega
          · have hrge : 2 ≤ r.leafSize :=
              leafSize_ge_two_of_true_on_weight2_and_false_somewhere r hr2
                ⟨fun _ => false, by simp [hror]⟩
            simp [MonoFormula.leafSize]; omega
        · simp [MonoFormula.leafSize]; omega
  | or l r ihl ihr =>
      have hl1 : ∀ k : Fin 3, l.eval (unitVec3 k) = false := fun k => by
        have h := hcomp (unitVec3 k)
        rw [majorityFn3_unitVec3] at h
        simp [MonoFormula.eval, Bool.or_eq_false_iff] at h
        exact h.1
      have hr1 : ∀ k : Fin 3, r.eval (unitVec3 k) = false := fun k => by
        have h := hcomp (unitVec3 k)
        rw [majorityFn3_unitVec3] at h
        simp [MonoFormula.eval, Bool.or_eq_false_iff] at h
        exact h.2
      by_cases hlsz : l.leafSize ≤ 2
      · rcases leafSize_le_two_false_on_weight1 l hlsz hl1 with hlF | ⟨i, j, hij, hland⟩
        · have hrcomp : ∀ x, r.eval x = majorityFn 3 x := fun x => by
            have h := hcomp x; simp [MonoFormula.eval, hlF x] at h; exact h
          have := ihr hrcomp; have := l.leafSize_pos; simp [MonoFormula.leafSize]; omega
        · by_cases hrsz : r.leafSize ≤ 2
          · rcases leafSize_le_two_false_on_weight1 r hrsz hr1 with hrF | ⟨u, v, huv, hrand⟩
            · have hlcomp : ∀ x, l.eval x = majorityFn 3 x := fun x => by
                have h := hcomp x; simp [MonoFormula.eval, hrF x] at h; exact h
              have := ihl hlcomp; have := r.leafSize_pos; simp [MonoFormula.leafSize]; omega
            · exfalso
              have hmiss : ∃ k : Fin 3, (k = i ∨ k = j) ∧ (k = u ∨ k = v) := by
                fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;> simp_all
              obtain ⟨k, hk1, hk2⟩ := hmiss
              have hk := hcomp (coUnitVec3 k)
              rw [majorityFn3_coUnitVec3] at hk
              simp only [MonoFormula.eval, hland, hrand, coUnitVec3] at hk
              rcases hk1 with rfl | rfl <;> rcases hk2 with rfl | rfl <;> simp at hk
          · have hlge : 2 ≤ l.leafSize :=
              leafSize_ge_two_of_false_on_weight1_and_true_somewhere l hl1
                ⟨fun _ => true, by simp [hland]⟩
            simp [MonoFormula.leafSize]; omega
      · by_cases hrsz : r.leafSize ≤ 2
        · rcases leafSize_le_two_false_on_weight1 r hrsz hr1 with hrF | ⟨u, v, huv, hrand⟩
          · have hlcomp : ∀ x, l.eval x = majorityFn 3 x := fun x => by
              have h := hcomp x; simp [MonoFormula.eval, hrF x] at h; exact h
            have := ihl hlcomp; have := r.leafSize_pos; simp [MonoFormula.leafSize]; omega
          · have hrge : 2 ≤ r.leafSize :=
              leafSize_ge_two_of_false_on_weight1_and_true_somewhere r hr1
                ⟨fun _ => true, by simp [hrand]⟩
            simp [MonoFormula.leafSize]; omega
        · simp [MonoFormula.leafSize]; omega

end PNP.Valiant84
