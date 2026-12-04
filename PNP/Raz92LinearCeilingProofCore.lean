/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Raz92SubmodularMeasureCore

/-!
# Razborov's Linear Ceiling Proof for Submodular Complexity Measures

This module formalizes the core inductive averaging and uniform-blending proof of Alexander A.
Razborov, *On Submodular Complexity Measures*, in *Boolean Function Complexity* (London
Mathematical Society Lecture Note Series 169, ed. M. S. Paterson, Cambridge University Press),
pp. 76–83 (1992), `doi:10.1017/cbo9780511526633.007`.

## Main Components

1. **Relaxed Submodular Measures (`Section 1`):**
   - `RelaxedSubmodularMeasure n ε`, capturing non-negative real measures on `BoolFn n` satisfying
     `μ(f ∨ g) + μ(f ∧ g) ≤ μ(f) + μ(g) + ε` without forcing zero constants or unit literals.
   - Canonical embeddings from `WeightedSubmodularMeasure n M` (`ε = 0`).
2. **Coordinate-Subspace Averaging via Shannon Muxing (`Section 2`):**
   - Prefix extension `projPrefix`, cast-free `snocVec`, and the equivalence `muxEquiv m` between
     `BoolFn m × BoolFn m` and `BoolFn (m + 1)`.
   - Exact `m = 1` base identity `subcubeAvg_one_eq` and inductive averaging step `subcubeAvg_step`:
     extending from `m` to `m + 1` coordinates adds at most `(μ(x_m) + μ(¬x_m) - μ(0) - μ(1)) / 2
     + 2ε`.
3. **Four-Fold Uniform Blend and Linear Ceiling Theorems (`Section 3`):**
   - The involutive blend bijection `blendSwapEquiv`, proving
     `μ(f) + μ(¬f) + μ(0) + μ(1) ≤ 4 · avg(μ) + 4ε`.
   - Combining Sections 2 and 3 yields `raz92_submodular_sum_ceiling`, sharp weighted
     `raz92_weighted_linear_ceiling` (`(4n - 2) * M`), unit-normalized `raz92_linear_ceiling_sharp`
     (`4n - 2`), complement-symmetric `raz92_symmetric_linear_ceiling` (`2n - 1`), exact `n = 2`
     optimal `2n` bound (`raz92_n2_exact_2n_ceiling`), and `n = 0` vanishing.
4. **Structural Extensions (`Section 4`):**
   - Direct applications to `B2FormalMeasure` and XOR-subadditive parity bounds, together with
     monotone submodular constant caps.
-/

namespace PNP.Raz92LinearCeilingProofCore

open scoped BigOperators
open PNP.Raz92SubmodularMeasureCore

/-! ## Section 1: Generalized Slack-Submodular Measures and Embeddings -/

/-- Non-negative complexity measure on `BoolFn n` satisfying approximate submodularity with
additive slack `ε ≥ 0`, without forcing `val (fnZero n) = 0` or `val (fnOne n) = 0`. -/
structure RelaxedSubmodularMeasure (n : Nat) (ε : ℝ) : Type where
  -- Measure value assigned to each `n`-variable Boolean function.
  val : BoolFn n → ℝ
  -- Non-negativity on all Boolean functions.
  nonneg : ∀ f : BoolFn n, 0 ≤ val f
  -- Non-negativity of submodularity slack `ε`.
  eps_nonneg : 0 ≤ ε
  -- Approximate submodularity `μ(f ∨ g) + μ(f ∧ g) ≤ μ(f) + μ(g) + ε`.
  submod_slack : ∀ f g : BoolFn n, val (fnOr f g) + val (fnAnd f g) ≤ val f + val g + ε

/-- Embed any `WeightedSubmodularMeasure n M` into `RelaxedSubmodularMeasure n 0`. -/
def WeightedSubmodularMeasure.toRelaxed {n : Nat} {M : ℝ}
    (μ : WeightedSubmodularMeasure n M) : RelaxedSubmodularMeasure n 0 where
  val := μ.val
  nonneg := μ.nonneg
  eps_nonneg := le_refl 0
  submod_slack f g := by simpa using μ.submod f g

/-- Exact cardinality `Fintype.card (BoolFn m) = 2 ^ (2 ^ m)`. -/
theorem card_boolFn (m : Nat) : Fintype.card (BoolFn m) = 2 ^ (2 ^ m) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Global arithmetic average of `val : BoolFn n → ℝ` over all `2 ^ (2 ^ n)` functions. -/
noncomputable def avgBoolFn {n : Nat} (val : BoolFn n → ℝ) : ℝ :=
  (∑ h : BoolFn n, val h) / (Fintype.card (BoolFn n) : ℝ)

/-! ## Section 2: Prefix-Subspace Extension, Shannon Muxing, and Inductive Averaging -/

/-- Append a single Boolean bit `b` at coordinate `m` to `z : Fin m → Bool`. -/
def snocVec {m : Nat} (z : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  fun j => if h : j.val < m then z ⟨j.val, h⟩ else b

/-- Reading the last coordinate `m` of `snocVec z b` returns `b`. -/
@[simp] theorem snocVec_last {m : Nat} (z : Fin m → Bool) (b : Bool) :
    snocVec z b ⟨m, Nat.lt_succ_self m⟩ = b := by
  simp [snocVec]

/-- Reading any prefix coordinate `i : Fin m` of `snocVec z b` returns `z i`. -/
@[simp] theorem snocVec_cast {m : Nat} (z : Fin m → Bool) (b : Bool) (i : Fin m) :
    snocVec z b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = z i := by
  simp [snocVec, i.isLt]

/-- Reconstructing `y : Fin (m + 1) → Bool` via `snocVec` recovers `y` identically. -/
theorem snocVec_eta {m : Nat} (y : Fin (m + 1) → Bool) :
    snocVec (fun i : Fin m => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (y ⟨m, Nat.lt_succ_self m⟩) = y := by
  funext j
  by_cases h : j.val < m
  · simp [snocVec, h]
  · have hjm : j = ⟨m, Nat.lt_succ_self m⟩ :=
      Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.not_lt.mp h))
    simp [snocVec, hjm]

/-- Embed an `m`-variable function into `BoolFn n` by projecting the first `m` coordinates. -/
def projPrefix {m n : Nat} (hm : m ≤ n) (h : BoolFn m) : BoolFn n :=
  fun x => h (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)

/-- `projPrefix` preserves `fnZero`. -/
@[simp] theorem projPrefix_fnZero {m n : Nat} (hm : m ≤ n) :
    projPrefix hm (fnZero m) = fnZero n := rfl

/-- `projPrefix` preserves `fnOne`. -/
@[simp] theorem projPrefix_fnOne {m n : Nat} (hm : m ≤ n) :
    projPrefix hm (fnOne m) = fnOne n := rfl

/-- `projPrefix` preserves `fnNot`. -/
@[simp] theorem projPrefix_fnNot {m n : Nat} (hm : m ≤ n) (h : BoolFn m) :
    projPrefix hm (fnNot h) = fnNot (projPrefix hm h) := rfl

/-- `projPrefix` preserves `fnOr`. -/
@[simp] theorem projPrefix_fnOr {m n : Nat} (hm : m ≤ n) (f g : BoolFn m) :
    projPrefix hm (fnOr f g) = fnOr (projPrefix hm f) (projPrefix hm g) := rfl

/-- `projPrefix` preserves `fnAnd`. -/
@[simp] theorem projPrefix_fnAnd {m n : Nat} (hm : m ≤ n) (f g : BoolFn m) :
    projPrefix hm (fnAnd f g) = fnAnd (projPrefix hm f) (projPrefix hm g) := rfl

/-- At `m = n`, `projPrefix (le_refl n)` is the identity on `BoolFn n`. -/
@[simp] theorem projPrefix_self {n : Nat} (h : BoolFn n) :
    projPrefix (le_refl n) h = h := rfl

/-- Shannon multiplexer combining `f, g : BoolFn m` on variable `x_m`. -/
def muxFn {m : Nat} (f g : BoolFn m) : BoolFn (m + 1) :=
  fun y => if y ⟨m, Nat.lt_succ_self m⟩ then
    f (fun i => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
  else
    g (fun i => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Inverse Shannon split recovering `(f, g)` from `h : BoolFn (m + 1)`. -/
def splitFn {m : Nat} (h : BoolFn (m + 1)) : BoolFn m × BoolFn m :=
  (fun z => h (snocVec z true), fun z => h (snocVec z false))

/-- Explicit equivalence `(BoolFn m × BoolFn m) ≃ BoolFn (m + 1)` via `muxFn` and `splitFn`. -/
def muxEquiv (m : Nat) : (BoolFn m × BoolFn m) ≃ BoolFn (m + 1) where
  toFun p := muxFn p.1 p.2
  invFun h := splitFn h
  left_inv p := by
    ext z <;> simp [muxFn, splitFn]
  right_inv h := by
    funext y
    simp only [muxFn, splitFn]
    cases hy : y ⟨m, Nat.lt_succ_self m⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec : snocVec (fun i : Fin m => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) false = y := by
        simpa [hy] using snocVec_eta y
      rw [hrec]
    · simp only [↓reduceIte]
      have hrec : snocVec (fun i : Fin m => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) true = y := by
        simpa [hy] using snocVec_eta y
      rw [hrec]

private theorem projPrefix_mux_disj_conj {m n : Nat} (hm : m + 1 ≤ n) (f g : BoolFn m) :
    fnOr (fnAnd (projPrefix (Nat.le_of_succ_le hm) f) (fnLit ⟨m, hm⟩ true))
         (fnAnd (projPrefix (Nat.le_of_succ_le hm) g) (fnLit ⟨m, hm⟩ false)) =
      projPrefix hm (muxFn f g) ∧
    fnAnd (fnAnd (projPrefix (Nat.le_of_succ_le hm) f) (fnLit ⟨m, hm⟩ true))
          (fnAnd (projPrefix (Nat.le_of_succ_le hm) g) (fnLit ⟨m, hm⟩ false)) =
      fnZero n := by
  constructor <;> funext x <;>
    simp only [fnOr, fnAnd, fnLit, fnZero, projPrefix, muxFn, ↓reduceIte, Bool.false_eq_true] <;>
    cases x ⟨m, hm⟩ <;> simp

private theorem projPrefix_mux_conj_disj {m n : Nat} (hm : m + 1 ≤ n) (f g : BoolFn m) :
    fnAnd (fnOr (projPrefix (Nat.le_of_succ_le hm) f) (fnLit ⟨m, hm⟩ false))
          (fnOr (projPrefix (Nat.le_of_succ_le hm) g) (fnLit ⟨m, hm⟩ true)) =
      projPrefix hm (muxFn f g) ∧
    fnOr (fnOr (projPrefix (Nat.le_of_succ_le hm) f) (fnLit ⟨m, hm⟩ false))
         (fnOr (projPrefix (Nat.le_of_succ_le hm) g) (fnLit ⟨m, hm⟩ true)) =
      fnOne n := by
  constructor <;> funext x <;>
    simp only [fnOr, fnAnd, fnLit, fnOne, projPrefix, muxFn, ↓reduceIte, Bool.false_eq_true] <;>
    cases x ⟨m, hm⟩ <;> simp

private theorem mux_pointwise_step {m n : Nat} {ε : ℝ}
    (μ : RelaxedSubmodularMeasure n ε) (hm : m + 1 ≤ n) (f g : BoolFn m) :
    2 * μ.val (projPrefix hm (muxFn f g)) + (μ.val (fnZero n) + μ.val (fnOne n)) ≤
      (μ.val (fnAnd (projPrefix (Nat.le_of_succ_le hm) f) (fnLit ⟨m, hm⟩ true)) +
       μ.val (fnOr  (projPrefix (Nat.le_of_succ_le hm) f) (fnLit ⟨m, hm⟩ false))) +
      (μ.val (fnAnd (projPrefix (Nat.le_of_succ_le hm) g) (fnLit ⟨m, hm⟩ false)) +
       μ.val (fnOr  (projPrefix (Nat.le_of_succ_le hm) g) (fnLit ⟨m, hm⟩ true))) + 2 * ε := by
  have h1 := μ.submod_slack
    (fnAnd (projPrefix (Nat.le_of_succ_le hm) f) (fnLit ⟨m, hm⟩ true))
    (fnAnd (projPrefix (Nat.le_of_succ_le hm) g) (fnLit ⟨m, hm⟩ false))
  have h2 := μ.submod_slack
    (fnOr (projPrefix (Nat.le_of_succ_le hm) f) (fnLit ⟨m, hm⟩ false))
    (fnOr (projPrefix (Nat.le_of_succ_le hm) g) (fnLit ⟨m, hm⟩ true))
  obtain ⟨h1o, h1a⟩ := projPrefix_mux_disj_conj hm f g
  obtain ⟨h2a, h2o⟩ := projPrefix_mux_conj_disj hm f g
  rw [h1o, h1a] at h1
  rw [h2a, h2o] at h2
  linarith

/-- Sum of `val (projPrefix hm h)` over all `m`-variable Boolean functions `h : BoolFn m`. -/
noncomputable def subcubeSum {n : Nat} (val : BoolFn n → ℝ) (m : Nat) (hm : m ≤ n) : ℝ :=
  ∑ h : BoolFn m, val (projPrefix hm h)

/-- Normalized average of `val` over the `m`-variable Boolean subcube (`2 ^ (2 ^ m)` functions). -/
noncomputable def subcubeAvg {n : Nat} (val : BoolFn n → ℝ) (m : Nat) (hm : m ≤ n) : ℝ :=
  subcubeSum val m hm / (Fintype.card (BoolFn m) : ℝ)

/-- Equivalence `(Bool × Bool) ≃ BoolFn 1` sending `(b0, b1)` to `fun x => if x 0 then b1 else b0`. -/
def boolFn1Equiv : (Bool × Bool) ≃ BoolFn 1 where
  toFun p x := if x ⟨0, Nat.zero_lt_one⟩ then p.2 else p.1
  invFun h := (h (fun _ => false), h (fun _ => true))
  left_inv p := by ext <;> simp
  right_inv h := by
    funext x
    have hconst : (fun _ : Fin 1 => x ⟨0, Nat.zero_lt_one⟩) = x := by
      funext j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      simp [hj]
    cases hx : x ⟨0, Nat.zero_lt_one⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      have h0 : (fun _ : Fin 1 => false) = x := by rw [← hx]; exact hconst
      rw [h0]
    · simp only [hx, ↓reduceIte]
      have h1 : (fun _ : Fin 1 => true) = x := by rw [← hx]; exact hconst
      rw [h1]

/-- Exact base computation at `m = 1`: `4 * subcubeAvg val 1 h1 = μ(0) + μ(1) + μ(x_0) + μ(¬x_0)`. -/
theorem subcubeAvg_one_eq {n : Nat} (val : BoolFn n → ℝ) (h1 : 1 ≤ n) :
    4 * subcubeAvg val 1 h1 =
      val (fnZero n) + val (fnOne n) +
      val (fnLit ⟨0, h1⟩ true) + val (fnLit ⟨0, h1⟩ false) := by
  unfold subcubeAvg subcubeSum
  have hc : (Fintype.card (BoolFn 1) : ℝ) = 4 := by
    rw [card_boolFn]; norm_num
  rw [hc, mul_div_cancel₀ _ (by norm_num)]
  rw [← Fintype.sum_equiv boolFn1Equiv (fun p => val (projPrefix h1 (boolFn1Equiv p)))
    (fun h => val (projPrefix h1 h)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have e00 : projPrefix h1 (boolFn1Equiv (false, false)) = fnZero n := by
    funext x; simp [projPrefix, boolFn1Equiv, fnZero]
  have e11 : projPrefix h1 (boolFn1Equiv (true, true)) = fnOne n := by
    funext x; simp [projPrefix, boolFn1Equiv, fnOne]
  have e01 : projPrefix h1 (boolFn1Equiv (false, true)) = fnLit ⟨0, h1⟩ true := by
    funext x; simp [projPrefix, boolFn1Equiv, fnLit]
  have e10 : projPrefix h1 (boolFn1Equiv (true, false)) = fnLit ⟨0, h1⟩ false := by
    funext x
    change (if x ⟨0, h1⟩ then false else true) = !(x ⟨0, h1⟩)
    cases x ⟨0, h1⟩ <;> rfl
  rw [e00, e01, e10, e11]
  ring

/-- **Key Inductive Step:** Extending the prefix subcube from `m` to `m + 1` coordinates
increases `subcubeAvg` by at most `(μ(x_m) + μ(¬x_m) - μ(0) - μ(1)) / 2 + 2ε`. -/
theorem subcubeAvg_step {m n : Nat} {ε : ℝ} (μ : RelaxedSubmodularMeasure n ε)
    (hm : m + 1 ≤ n) :
    subcubeAvg μ.val (m + 1) hm + (μ.val (fnZero n) + μ.val (fnOne n)) / 2 ≤
      subcubeAvg μ.val m (Nat.le_of_succ_le hm) +
      (μ.val (fnLit ⟨m, hm⟩ true) + μ.val (fnLit ⟨m, hm⟩ false)) / 2 + 2 * ε := by
  have hcm_pos : (0 : ℝ) < (Fintype.card (BoolFn m) : ℝ) := by positivity
  have hcm1 : (Fintype.card (BoolFn (m + 1)) : ℝ) =
      (Fintype.card (BoolFn m) : ℝ) * (Fintype.card (BoolFn m) : ℝ) := by
    rw [card_boolFn, card_boolFn, pow_succ, Nat.mul_two, pow_add]
    push_cast; ring
  let xm : BoolFn n := fnLit ⟨m, hm⟩ true
  let nxm : BoolFn n := fnLit ⟨m, hm⟩ false
  let Pm := projPrefix (Nat.le_of_succ_le hm)
  have hlhs :
      ∑ p : BoolFn m × BoolFn m,
        (2 * μ.val (projPrefix hm (muxFn p.1 p.2)) + (μ.val (fnZero n) + μ.val (fnOne n))) =
      2 * subcubeSum μ.val (m + 1) hm +
        ((Fintype.card (BoolFn m) : ℝ) * (Fintype.card (BoolFn m) : ℝ)) *
          (μ.val (fnZero n) + μ.val (fnOne n)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    congr 1
    congr 1
    unfold subcubeSum
    exact Fintype.sum_equiv (muxEquiv m) (fun i => μ.val (projPrefix hm (muxFn i.1 i.2)))
      (fun h => μ.val (projPrefix hm h)) (fun _ => rfl)
  have hpt :
      ∑ p : BoolFn m × BoolFn m,
        (2 * μ.val (projPrefix hm (muxFn p.1 p.2)) + (μ.val (fnZero n) + μ.val (fnOne n))) ≤
      ∑ p : BoolFn m × BoolFn m,
        ((μ.val (fnAnd (Pm p.1) xm) + μ.val (fnOr (Pm p.1) nxm)) +
         (μ.val (fnAnd (Pm p.2) nxm) + μ.val (fnOr (Pm p.2) xm)) + 2 * ε) :=
    Finset.sum_le_sum fun p _ => mux_pointwise_step μ hm p.1 p.2
  have hprod_sum :
      ∑ p : BoolFn m × BoolFn m,
        ((μ.val (fnAnd (Pm p.1) xm) + μ.val (fnOr (Pm p.1) nxm)) +
         (μ.val (fnAnd (Pm p.2) nxm) + μ.val (fnOr (Pm p.2) xm)) + 2 * ε) =
      (Fintype.card (BoolFn m) : ℝ) *
        (∑ f : BoolFn m, (μ.val (fnAnd (Pm f) xm) + μ.val (fnOr (Pm f) nxm) +
          (μ.val (fnAnd (Pm f) nxm) + μ.val (fnOr (Pm f) xm)))) +
      ((Fintype.card (BoolFn m) : ℝ) * (Fintype.card (BoolFn m) : ℝ)) * (2 * ε) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      nsmul_eq_mul, Nat.cast_mul]
    congr 1
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hs1 : ∑ x : BoolFn m, ∑ _y : BoolFn m,
          (μ.val (fnAnd (Pm x) xm) + μ.val (fnOr (Pm x) nxm)) =
        (Fintype.card (BoolFn m) : ℝ) *
          ∑ f : BoolFn m, (μ.val (fnAnd (Pm f) xm) + μ.val (fnOr (Pm f) nxm)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs2 : ∑ _x : BoolFn m, ∑ y : BoolFn m,
          (μ.val (fnAnd (Pm y) nxm) + μ.val (fnOr (Pm y) xm)) =
        (Fintype.card (BoolFn m) : ℝ) *
          ∑ g : BoolFn m, (μ.val (fnAnd (Pm g) nxm) + μ.val (fnOr (Pm g) xm)) := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hs1, hs2, ← mul_add, ← Finset.sum_add_distrib]
  have hpair_sub :
      ∑ f : BoolFn m, (μ.val (fnAnd (Pm f) xm) + μ.val (fnOr (Pm f) nxm) +
        (μ.val (fnAnd (Pm f) nxm) + μ.val (fnOr (Pm f) xm))) ≤
      2 * subcubeSum μ.val m (Nat.le_of_succ_le hm) +
        (Fintype.card (BoolFn m) : ℝ) * (μ.val xm + μ.val nxm + 2 * ε) := by
    have hterm : ∀ f : BoolFn m,
        μ.val (fnAnd (Pm f) xm) + μ.val (fnOr (Pm f) nxm) +
          (μ.val (fnAnd (Pm f) nxm) + μ.val (fnOr (Pm f) xm)) ≤
        2 * μ.val (Pm f) + (μ.val xm + μ.val nxm + 2 * ε) := fun f => by
      have ha := μ.submod_slack (Pm f) xm
      have hb := μ.submod_slack (Pm f) nxm
      linarith
    calc ∑ f : BoolFn m, _
        ≤ ∑ f : BoolFn m, (2 * μ.val (Pm f) + (μ.val xm + μ.val nxm + 2 * ε)) :=
          Finset.sum_le_sum fun f _ => hterm f
      _ = 2 * subcubeSum μ.val m (Nat.le_of_succ_le hm) +
            (Fintype.card (BoolFn m) : ℝ) * (μ.val xm + μ.val nxm + 2 * ε) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          rfl
  have hsum_step :
      2 * subcubeSum μ.val (m + 1) hm +
      ((Fintype.card (BoolFn m) : ℝ) * (Fintype.card (BoolFn m) : ℝ)) *
        (μ.val (fnZero n) + μ.val (fnOne n)) ≤
      2 * (Fintype.card (BoolFn m) : ℝ) * subcubeSum μ.val m (Nat.le_of_succ_le hm) +
      ((Fintype.card (BoolFn m) : ℝ) * (Fintype.card (BoolFn m) : ℝ)) *
        (μ.val xm + μ.val nxm + 4 * ε) := by
    have hmul := mul_le_mul_of_nonneg_left hpair_sub hcm_pos.le
    linarith
  have hden_pos : 0 < 2 * ((Fintype.card (BoolFn m) : ℝ) * (Fintype.card (BoolFn m) : ℝ)) := by
    positivity
  have hdiv := div_le_div_of_nonneg_right hsum_step hden_pos.le
  unfold subcubeAvg
  rw [hcm1]
  have hcm_ne : (Fintype.card (BoolFn m) : ℝ) ≠ 0 := hcm_pos.ne'
  calc subcubeSum μ.val (m + 1) hm /
        ((Fintype.card (BoolFn m) : ℝ) * (Fintype.card (BoolFn m) : ℝ)) +
        (μ.val (fnZero n) + μ.val (fnOne n)) / 2
      = (2 * subcubeSum μ.val (m + 1) hm +
          ((Fintype.card (BoolFn m) : ℝ) * (Fintype.card (BoolFn m) : ℝ)) *
            (μ.val (fnZero n) + μ.val (fnOne n))) /
          (2 * ((Fintype.card (BoolFn m) : ℝ) * (Fintype.card (BoolFn m) : ℝ))) := by
        field_simp [hcm_ne]
    _ ≤ (2 * (Fintype.card (BoolFn m) : ℝ) * subcubeSum μ.val m (Nat.le_of_succ_le hm) +
          ((Fintype.card (BoolFn m) : ℝ) * (Fintype.card (BoolFn m) : ℝ)) *
            (μ.val xm + μ.val nxm + 4 * ε)) /
          (2 * ((Fintype.card (BoolFn m) : ℝ) * (Fintype.card (BoolFn m) : ℝ))) := hdiv
    _ = subcubeSum μ.val m (Nat.le_of_succ_le hm) / (Fintype.card (BoolFn m) : ℝ) +
          (μ.val xm + μ.val nxm) / 2 + 2 * ε := by
        field_simp [hcm_ne]
        ring

private theorem subcubeAvg_prefix_bound {n : Nat} {ε : ℝ}
    (μ : RelaxedSubmodularMeasure n ε) :
    ∀ (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ n),
      4 * subcubeAvg μ.val k hk + 2 * ((k - 1 : Nat) : ℝ) * (μ.val (fnZero n) + μ.val (fnOne n)) ≤
        (μ.val (fnZero n) + μ.val (fnOne n)) +
        (μ.val (fnLit ⟨0, Nat.lt_of_lt_of_le hk1 hk⟩ true) +
          μ.val (fnLit ⟨0, Nat.lt_of_lt_of_le hk1 hk⟩ false)) +
        2 * ∑ j : Fin (k - 1),
          (μ.val (fnLit ⟨j.val + 1, by omega⟩ true) +
            μ.val (fnLit ⟨j.val + 1, by omega⟩ false)) +
        8 * ((k - 1 : Nat) : ℝ) * ε
  | 0, hk1, _ => by omega
  | 1, _, hk => by
      have hz : (1 - 1 : Nat) = 0 := rfl
      have hsum : (∑ j : Fin (1 - 1),
          (μ.val (fnLit ⟨j.val + 1, by omega⟩ true) +
            μ.val (fnLit ⟨j.val + 1, by omega⟩ false))) = 0 := by
        rw [Fin.sum_univ_zero]
      have hzero : ((0 : Nat) : ℝ) = 0 := Nat.cast_zero
      rw [hsum, hz, hzero]
      linarith [subcubeAvg_one_eq μ.val hk]
  | k + 2, hk1, hk => by
      have ih := subcubeAvg_prefix_bound μ (k + 1) (by omega) (Nat.le_of_succ_le hk)
      have hstep := subcubeAvg_step μ hk
      have hsum_eq :
          (∑ j : Fin (k + 2 - 1),
            (μ.val (fnLit ⟨j.val + 1, by omega⟩ true) +
              μ.val (fnLit ⟨j.val + 1, by omega⟩ false))) =
          (∑ j : Fin (k + 1 - 1),
            (μ.val (fnLit ⟨j.val + 1, by omega⟩ true) +
              μ.val (fnLit ⟨j.val + 1, by omega⟩ false))) +
          (μ.val (fnLit ⟨k + 1, hk⟩ true) + μ.val (fnLit ⟨k + 1, hk⟩ false)) := by
        change (∑ j : Fin (k + 1),
            (μ.val (fnLit ⟨j.val + 1, by omega⟩ true) +
              μ.val (fnLit ⟨j.val + 1, by omega⟩ false))) =
          (∑ j : Fin k,
            (μ.val (fnLit ⟨j.val + 1, by omega⟩ true) +
              μ.val (fnLit ⟨j.val + 1, by omega⟩ false))) +
          (μ.val (fnLit ⟨k + 1, hk⟩ true) + μ.val (fnLit ⟨k + 1, hk⟩ false))
        rw [Fin.sum_univ_castSucc]
        rfl
      have hksub1 : ((k + 1 - 1 : Nat) : ℝ) = (k : ℝ) := by
        rw [Nat.add_sub_cancel]
      have hksub2 : ((k + 2 - 1 : Nat) : ℝ) = (k : ℝ) + 1 := by
        rw [show k + 2 - 1 = k + 1 from rfl]; push_cast; ring
      have h4step := mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 4)
      have hcomb := add_le_add h4step ih
      have hlhs :
          4 * subcubeAvg μ.val (k + 2) hk +
            2 * ((k + 2 - 1 : Nat) : ℝ) * (μ.val (fnZero n) + μ.val (fnOne n)) +
          4 * subcubeAvg μ.val (k + 1) (Nat.le_of_succ_le hk) =
          4 * (subcubeAvg μ.val (k + 1 + 1) hk + (μ.val (fnZero n) + μ.val (fnOne n)) / 2) +
          (4 * subcubeAvg μ.val (k + 1) (Nat.le_of_succ_le hk) +
            2 * ((k + 1 - 1 : Nat) : ℝ) * (μ.val (fnZero n) + μ.val (fnOne n))) := by
        have havg : subcubeAvg μ.val (k + 1 + 1) hk = subcubeAvg μ.val (k + 2) hk := rfl
        rw [havg, hksub1, hksub2]
        ring
      have hrhs :
          4 * (subcubeAvg μ.val (k + 1) (Nat.le_of_succ_le hk) +
            (μ.val (fnLit ⟨k + 1, hk⟩ true) + μ.val (fnLit ⟨k + 1, hk⟩ false)) / 2 + 2 * ε) +
          ((μ.val (fnZero n) + μ.val (fnOne n)) +
            (μ.val (fnLit ⟨0, Nat.lt_of_lt_of_le (by omega) (Nat.le_of_succ_le hk)⟩ true) +
              μ.val (fnLit ⟨0, Nat.lt_of_lt_of_le (by omega) (Nat.le_of_succ_le hk)⟩ false)) +
            2 * ∑ j : Fin (k + 1 - 1),
              (μ.val (fnLit ⟨j.val + 1, by omega⟩ true) +
                μ.val (fnLit ⟨j.val + 1, by omega⟩ false)) +
            8 * ((k + 1 - 1 : Nat) : ℝ) * ε) =
          ((μ.val (fnZero n) + μ.val (fnOne n)) +
            (μ.val (fnLit ⟨0, Nat.lt_of_lt_of_le hk1 hk⟩ true) +
              μ.val (fnLit ⟨0, Nat.lt_of_lt_of_le hk1 hk⟩ false)) +
            2 * ∑ j : Fin (k + 2 - 1),
              (μ.val (fnLit ⟨j.val + 1, by omega⟩ true) +
                μ.val (fnLit ⟨j.val + 1, by omega⟩ false)) +
            8 * ((k + 2 - 1 : Nat) : ℝ) * ε) +
          4 * subcubeAvg μ.val (k + 1) (Nat.le_of_succ_le hk) := by
        have hlit0t :
            fnLit ⟨0, Nat.lt_of_lt_of_le (by omega) (Nat.le_of_succ_le hk)⟩ true =
              fnLit ⟨0, Nat.lt_of_lt_of_le hk1 hk⟩ true := rfl
        have hlit0f :
            fnLit ⟨0, Nat.lt_of_lt_of_le (by omega) (Nat.le_of_succ_le hk)⟩ false =
              fnLit ⟨0, Nat.lt_of_lt_of_le hk1 hk⟩ false := rfl
        rw [hsum_eq, hksub1, hksub2, hlit0t, hlit0f]
        ring
      rw [← hlhs, hrhs] at hcomb
      exact le_of_add_le_add_right hcomb

/-- Global average `avgBoolFn μ.val` bound over all `2 ^ (2 ^ n)` functions for `1 ≤ n`. -/
theorem avgBoolFn_sum_bound {n : Nat} {ε : ℝ} (μ : RelaxedSubmodularMeasure n ε)
    (hn : 1 ≤ n) :
    4 * avgBoolFn μ.val + 2 * ((n - 1 : Nat) : ℝ) * (μ.val (fnZero n) + μ.val (fnOne n)) ≤
      (μ.val (fnZero n) + μ.val (fnOne n)) +
      (μ.val (fnLit ⟨0, hn⟩ true) + μ.val (fnLit ⟨0, hn⟩ false)) +
      2 * ∑ j : Fin (n - 1),
        (μ.val (fnLit ⟨j.val + 1, by omega⟩ true) +
          μ.val (fnLit ⟨j.val + 1, by omega⟩ false)) +
      8 * ((n - 1 : Nat) : ℝ) * ε := by
  have havg : subcubeAvg μ.val n (le_refl n) = avgBoolFn μ.val := by
    unfold subcubeAvg subcubeSum avgBoolFn
    simp only [projPrefix_self]
  rw [← havg]
  exact subcubeAvg_prefix_bound μ n hn (le_refl n)

/-! ## Section 3: Four-Fold Uniform Blend and Sharp Linear Ceiling Theorems -/

/-- Pointwise coordinate blend `(a ∧ f) ∨ (b ∧ ¬f)` taking value `a` on `f⁻¹(1)` and `b` on `f⁻¹(0)`. -/
def blendFn {n : Nat} (f a b : BoolFn n) : BoolFn n :=
  fnOr (fnAnd a f) (fnAnd b (fnNot f))

/-- Involutive bijection `(a, b) ↦ (blendFn f a b, blendFn (fnNot f) a b)` on pairs. -/
def blendSwapEquiv {n : Nat} (f : BoolFn n) : (BoolFn n × BoolFn n) ≃ (BoolFn n × BoolFn n) where
  toFun p := (blendFn f p.1 p.2, blendFn (fnNot f) p.1 p.2)
  invFun p := (blendFn f p.1 p.2, blendFn (fnNot f) p.1 p.2)
  left_inv p := by
    ext x <;> simp only [blendFn, fnOr, fnAnd, fnNot] <;> cases f x <;> simp
  right_inv p := by
    ext x <;> simp only [blendFn, fnOr, fnAnd, fnNot] <;> cases f x <;> simp

private theorem sum_blendFn_const_eq {n : Nat} (val : BoolFn n → ℝ) (f : BoolFn n)
    (negA negB : Bool) :
    ∑ p : BoolFn n × BoolFn n,
      val (blendFn f (if negA then fnNot p.1 else p.1) (if negB then fnNot p.2 else p.2)) =
    (Fintype.card (BoolFn n) : ℝ) * ∑ g : BoolFn n, val g := by
  let flipA : BoolFn n ≃ BoolFn n :=
    if negA then ⟨fnNot, fnNot, fnNot_fnNot, fnNot_fnNot⟩ else Equiv.refl _
  let flipB : BoolFn n ≃ BoolFn n :=
    if negB then ⟨fnNot, fnNot, fnNot_fnNot, fnNot_fnNot⟩ else Equiv.refl _
  let e : (BoolFn n × BoolFn n) ≃ (BoolFn n × BoolFn n) :=
    (Equiv.prodCongr flipA flipB).trans (blendSwapEquiv f)
  have hmap : ∀ p : BoolFn n × BoolFn n,
      val (e p).1 =
        val (blendFn f (if negA then fnNot p.1 else p.1)
                       (if negB then fnNot p.2 else p.2)) := fun p => by
    cases negA <;> cases negB <;> rfl
  calc ∑ p : BoolFn n × BoolFn n,
        val (blendFn f (if negA then fnNot p.1 else p.1) (if negB then fnNot p.2 else p.2))
      = ∑ p : BoolFn n × BoolFn n, val (e p).1 := by
          refine Finset.sum_congr rfl fun p _ => (hmap p).symm
    _ = ∑ q : BoolFn n × BoolFn n, val q.1 :=
          Fintype.sum_equiv e _ (fun q => val q.1) (fun _ => rfl)
    _ = (Fintype.card (BoolFn n) : ℝ) * ∑ g : BoolFn n, val g := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.mul_sum]

private theorem blend_pointwise_four {n : Nat} {ε : ℝ}
    (μ : RelaxedSubmodularMeasure n ε) (f a b : BoolFn n) :
    μ.val f + μ.val (fnNot f) + μ.val (fnZero n) + μ.val (fnOne n) ≤
      μ.val (blendFn f a b) + μ.val (blendFn f a (fnNot b)) +
      μ.val (blendFn f (fnNot a) b) + μ.val (blendFn f (fnNot a) (fnNot b)) + 4 * ε := by
  have hbot := μ.submod_slack (fnAnd a f) (fnAnd (fnNot a) f)
  have htop := μ.submod_slack (fnOr a (fnNot f)) (fnOr (fnNot a) (fnNot f))
  have hl := μ.submod_slack (blendFn f a b) (blendFn f a (fnNot b))
  have hr := μ.submod_slack (blendFn f (fnNot a) b) (blendFn f (fnNot a) (fnNot b))
  have hb_or : fnOr (fnAnd a f) (fnAnd (fnNot a) f) = f := by
    funext x; simp only [fnOr, fnAnd, fnNot]; cases a x <;> cases f x <;> simp
  have hb_and : fnAnd (fnAnd a f) (fnAnd (fnNot a) f) = fnZero n := by
    funext x; simp only [fnAnd, fnNot, fnZero]; cases a x <;> cases f x <;> simp
  have ht_or : fnOr (fnOr a (fnNot f)) (fnOr (fnNot a) (fnNot f)) = fnOne n := by
    funext x; simp only [fnOr, fnNot, fnOne]; cases a x <;> cases f x <;> simp
  have ht_and : fnAnd (fnOr a (fnNot f)) (fnOr (fnNot a) (fnNot f)) = fnNot f := by
    funext x; simp only [fnAnd, fnOr, fnNot]; cases a x <;> cases f x <;> simp
  have hl_or : fnOr (blendFn f a b) (blendFn f a (fnNot b)) = fnOr a (fnNot f) := by
    funext x; simp only [blendFn, fnOr, fnAnd, fnNot]; cases f x <;> cases a x <;> cases b x <;> simp
  have hl_and : fnAnd (blendFn f a b) (blendFn f a (fnNot b)) = fnAnd a f := by
    funext x; simp only [blendFn, fnOr, fnAnd, fnNot]; cases f x <;> cases a x <;> cases b x <;> simp
  have hr_or : fnOr (blendFn f (fnNot a) b) (blendFn f (fnNot a) (fnNot b)) =
      fnOr (fnNot a) (fnNot f) := by
    funext x; simp only [blendFn, fnOr, fnAnd, fnNot]; cases f x <;> cases a x <;> cases b x <;> simp
  have hr_and : fnAnd (blendFn f (fnNot a) b) (blendFn f (fnNot a) (fnNot b)) =
      fnAnd (fnNot a) f := by
    funext x; simp only [blendFn, fnOr, fnAnd, fnNot]; cases f x <;> cases a x <;> cases b x <;> simp
  rw [hb_or, hb_and] at hbot
  rw [ht_or, ht_and] at htop
  rw [hl_or, hl_and] at hl
  rw [hr_or, hr_and] at hr
  linarith

/-- **Pointwise 4-Fold Uniform Blend Bound:**
`μ(f) + μ(¬f) + μ(0) + μ(1) ≤ 4 · avgBoolFn μ + 4ε`. -/
theorem submodular_pointwise_le_four_avg {n : Nat} {ε : ℝ}
    (μ : RelaxedSubmodularMeasure n ε) (f : BoolFn n) :
    μ.val f + μ.val (fnNot f) + μ.val (fnZero n) + μ.val (fnOne n) ≤
      4 * avgBoolFn μ.val + 4 * ε := by
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (BoolFn n × BoolFn n)))
    fun p _ => blend_pointwise_four μ f p.1 p.2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    nsmul_eq_mul, Nat.cast_mul] at hsum
  have h00 := sum_blendFn_const_eq μ.val f false false
  have h01 := sum_blendFn_const_eq μ.val f false true
  have h10 := sum_blendFn_const_eq μ.val f true false
  have h11 := sum_blendFn_const_eq μ.val f true true
  simp only [Bool.false_eq_true, ↓reduceIte] at h00 h01 h10 h11
  rw [h00, h01, h10, h11] at hsum
  have hc_pos : (0 : ℝ) < (Fintype.card (BoolFn n) : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < (Fintype.card (BoolFn n) : ℝ) * (Fintype.card (BoolFn n) : ℝ) := by
    positivity
  have hdiv := div_le_div_of_nonneg_right hsum hden_pos.le
  have hc_ne : (Fintype.card (BoolFn n) : ℝ) ≠ 0 := hc_pos.ne'
  unfold avgBoolFn
  calc μ.val f + μ.val (fnNot f) + μ.val (fnZero n) + μ.val (fnOne n)
      = ((Fintype.card (BoolFn n) : ℝ) * (Fintype.card (BoolFn n) : ℝ)) *
          (μ.val f + μ.val (fnNot f) + μ.val (fnZero n) + μ.val (fnOne n)) /
          ((Fintype.card (BoolFn n) : ℝ) * (Fintype.card (BoolFn n) : ℝ)) := by
        field_simp [hc_ne]
    _ ≤ (((Fintype.card (BoolFn n) : ℝ) * ∑ g : BoolFn n, μ.val g +
           (Fintype.card (BoolFn n) : ℝ) * ∑ g : BoolFn n, μ.val g +
           (Fintype.card (BoolFn n) : ℝ) * ∑ g : BoolFn n, μ.val g +
           (Fintype.card (BoolFn n) : ℝ) * ∑ g : BoolFn n, μ.val g) +
          ((Fintype.card (BoolFn n) : ℝ) * (Fintype.card (BoolFn n) : ℝ)) * (4 * ε)) /
          ((Fintype.card (BoolFn n) : ℝ) * (Fintype.card (BoolFn n) : ℝ)) := hdiv
    _ = 4 * ((∑ h : BoolFn n, μ.val h) / (Fintype.card (BoolFn n) : ℝ)) + 4 * ε := by
        field_simp [hc_ne]
        ring

/-- **Main General Literal-Sum Ceiling (Relaxed, Unnormalized):**
For every `n ≥ 1` and every `RelaxedSubmodularMeasure n ε`:
`μ(f) + μ(¬f) + 2(n - 1) · (μ(0) + μ(1)) ≤ (μ(x_0) + μ(¬x_0)) + 2 ∑_{k ≥ 1} (μ(x_k) + μ(¬x_k)) + (8n - 4)ε`. -/
theorem raz92_submodular_sum_ceiling {n : Nat} {ε : ℝ}
    (μ : RelaxedSubmodularMeasure n ε) (hn : 1 ≤ n) (f : BoolFn n) :
    μ.val f + μ.val (fnNot f) + 2 * ((n - 1 : Nat) : ℝ) * (μ.val (fnZero n) + μ.val (fnOne n)) ≤
      (μ.val (fnLit ⟨0, hn⟩ true) + μ.val (fnLit ⟨0, hn⟩ false)) +
      2 * ∑ j : Fin (n - 1),
        (μ.val (fnLit ⟨j.val + 1, by omega⟩ true) +
          μ.val (fnLit ⟨j.val + 1, by omega⟩ false)) +
      (8 * (n : ℝ) - 4) * ε := by
  have h1 := submodular_pointwise_le_four_avg μ f
  have h2 := avgBoolFn_sum_bound μ hn
  have hcast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have heps : 4 * ε + 8 * ((n - 1 : Nat) : ℝ) * ε = (8 * (n : ℝ) - 4) * ε := by
    rw [hcast]; ring
  linarith

/-- Uniform literal-sum corollary for `RelaxedSubmodularMeasure n ε`:
`μ(f) + μ(¬f) ≤ 2 ∑_i (μ(x_i) + μ(¬x_i)) + (8n - 4)ε`. -/
theorem raz92_relaxed_submodular_ceiling {n : Nat} {ε : ℝ}
    (μ : RelaxedSubmodularMeasure n ε) (hn : 1 ≤ n) (f : BoolFn n) :
    μ.val f + μ.val (fnNot f) ≤
      2 * ∑ i : Fin n, (μ.val (fnLit i true) + μ.val (fnLit i false)) +
      (8 * (n : ℝ) - 4) * ε := by
  have hmain := raz92_submodular_sum_ceiling μ hn f
  have hconst_nonneg : 0 ≤ 2 * ((n - 1 : Nat) : ℝ) * (μ.val (fnZero n) + μ.val (fnOne n)) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (add_nonneg (μ.nonneg _) (μ.nonneg _))
  have hlit0_nonneg : 0 ≤ μ.val (fnLit ⟨0, hn⟩ true) + μ.val (fnLit ⟨0, hn⟩ false) :=
    add_nonneg (μ.nonneg _) (μ.nonneg _)
  have hsplit :
      (∑ i : Fin n, (μ.val (fnLit i true) + μ.val (fnLit i false))) =
      (μ.val (fnLit ⟨0, hn⟩ true) + μ.val (fnLit ⟨0, hn⟩ false)) +
      ∑ j : Fin (n - 1),
        (μ.val (fnLit ⟨j.val + 1, by omega⟩ true) +
          μ.val (fnLit ⟨j.val + 1, by omega⟩ false)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ => rfl)
  rw [hsplit]
  linarith

/-- **Sharp `(4n - 2) * M` Ceiling (`n ≥ 1`) for Weighted Submodular Complexity Measures.** -/
theorem raz92_weighted_linear_ceiling {n : Nat} {M : ℝ}
    (μ : WeightedSubmodularMeasure n M) (hn : 1 ≤ n) (f : BoolFn n) :
    μ.val f + μ.val (fnNot f) ≤ (4 * (n : ℝ) - 2) * M := by
  have hmain := raz92_submodular_sum_ceiling (WeightedSubmodularMeasure.toRelaxed μ) hn f
  simp only [WeightedSubmodularMeasure.toRelaxed, μ.zero_eq, μ.one_eq, add_zero, mul_zero] at hmain
  have hlit0 : μ.val (fnLit ⟨0, hn⟩ true) + μ.val (fnLit ⟨0, hn⟩ false) ≤ 2 * M := by
    linarith [μ.lit_le ⟨0, hn⟩ true, μ.lit_le ⟨0, hn⟩ false]
  have hlit_tail :
      (∑ j : Fin (n - 1),
        (μ.val (fnLit ⟨j.val + 1, by omega⟩ true) +
          μ.val (fnLit ⟨j.val + 1, by omega⟩ false))) ≤ ((n - 1 : Nat) : ℝ) * (2 * M) := by
    calc ∑ j : Fin (n - 1), _
        ≤ ∑ _j : Fin (n - 1), (2 * M) :=
          Finset.sum_le_sum fun j _ => by
            linarith [μ.lit_le ⟨j.val + 1, by omega⟩ true, μ.lit_le ⟨j.val + 1, by omega⟩ false]
      _ = ((n - 1 : Nat) : ℝ) * (2 * M) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have halg : 2 * M + 2 * (((n - 1 : Nat) : ℝ) * (2 * M)) = (4 * (n : ℝ) - 2) * M := by
    rw [hcast]; ring
  linarith

/-- At `n = 0`, every `WeightedSubmodularMeasure 0 M` vanishes identically. -/
theorem weighted_submodular_zero_vars {M : ℝ} (μ : WeightedSubmodularMeasure 0 M)
    (f : BoolFn 0) : μ.val f = 0 := by
  cases hf : f Fin.elim0
  · have hfn : f = fnZero 0 := by
      funext x
      have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hx, hf]; rfl
    rw [hfn, μ.zero_eq]
  · have hfn : f = fnOne 0 := by
      funext x
      have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hx, hf]; rfl
    rw [hfn, μ.one_eq]

/-- **Flagship Sharp Linear Ceiling (`4n - 2`):**
For any unit-normalized `SubmodularMeasure n`:
- if `1 ≤ n`, `μ.val f + μ.val (fnNot f) ≤ 4 * n - 2` and `μ.val f ≤ 4 * n - 2`;
- for all `n : Nat`, `μ.val f ≤ 4 * n`. -/
theorem raz92_linear_ceiling_sharp {n : Nat} (μ : SubmodularMeasure n) (f : BoolFn n) :
    (1 ≤ n → μ.val f + μ.val (fnNot f) ≤ 4 * (n : ℝ) - 2 ∧ μ.val f ≤ 4 * (n : ℝ) - 2) ∧
    μ.val f ≤ 4 * (n : ℝ) := by
  refine ⟨fun hn => ?_, ?_⟩
  · have h := raz92_weighted_linear_ceiling μ hn f
    rw [mul_one] at h
    exact ⟨h, by linarith [μ.nonneg (fnNot f)]⟩
  · by_cases hn : 1 ≤ n
    · have h := raz92_weighted_linear_ceiling μ hn f
      rw [mul_one] at h
      linarith [μ.nonneg (fnNot f)]
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [weighted_submodular_zero_vars μ f]
      norm_num

/-- **Complement-Symmetric Sharp Ceiling (`2n - 1`):**
For any `SymmetricSubmodularMeasure n`:
- if `1 ≤ n`, `μ.val f ≤ 2 * n - 1`;
- for all `n : Nat`, `μ.val f ≤ 2 * n`. -/
theorem raz92_symmetric_linear_ceiling {n : Nat} (μ : SymmetricSubmodularMeasure n) (f : BoolFn n) :
    (1 ≤ n → μ.val f ≤ 2 * (n : ℝ) - 1) ∧ μ.val f ≤ 2 * (n : ℝ) := by
  refine ⟨fun hn => ?_, ?_⟩
  · have h := (raz92_linear_ceiling_sharp μ.toWeightedSubmodularMeasure f).1 hn |>.1
    rw [μ.symm] at h
    linarith
  · by_cases hn : 1 ≤ n
    · have h := (raz92_linear_ceiling_sharp μ.toWeightedSubmodularMeasure f).1 hn |>.1
      rw [μ.symm] at h
      linarith
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [weighted_submodular_zero_vars μ.toWeightedSubmodularMeasure f]
      norm_num

private def n2V00 : Fin 2 → Bool := fun _ => false
private def n2V01 : Fin 2 → Bool := fun i => decide (i.val = 1)
private def n2V10 : Fin 2 → Bool := fun i => decide (i.val = 0)
private def n2V11 : Fin 2 → Bool := fun _ => true

private theorem n2_eq_of_corners (f g : BoolFn 2)
    (h00 : f n2V00 = g n2V00) (h01 : f n2V01 = g n2V01)
    (h10 : f n2V10 = g n2V10) (h11 : f n2V11 = g n2V11) : f = g := by
  have fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by
    cases i with | mk v hv =>
    match v with
    | 0 => left; rfl
    | 1 => right; rfl
    | _ + 2 => omega
  funext x
  cases hx0 : x (0 : Fin 2) <;> cases hx1 : x (1 : Fin 2)
  · have hx : x = n2V00 := funext fun i => by
      rcases fin2_cases i with rfl | rfl
      · rw [hx0]; decide
      · rw [hx1]; decide
    rw [hx, h00]
  · have hx : x = n2V01 := funext fun i => by
      rcases fin2_cases i with rfl | rfl
      · rw [hx0]; decide
      · rw [hx1]; decide
    rw [hx, h01]
  · have hx : x = n2V10 := funext fun i => by
      rcases fin2_cases i with rfl | rfl
      · rw [hx0]; decide
      · rw [hx1]; decide
    rw [hx, h10]
  · have hx : x = n2V11 := funext fun i => by
      rcases fin2_cases i with rfl | rfl
      · rw [hx0]; decide
      · rw [hx1]; decide
    rw [hx, h11]

private theorem n2_sum_lits {ε : ℝ} (μ : RelaxedSubmodularMeasure 2 ε) :
    (∑ i : Fin 2, (μ.val (fnLit i true) + μ.val (fnLit i false))) =
      (μ.val (fnLit 0 true) + μ.val (fnLit 0 false)) +
      (μ.val (fnLit 1 true) + μ.val (fnLit 1 false)) := by
  rw [Fin.sum_univ_two]

private theorem n2_const_bound {ε : ℝ} (μ : RelaxedSubmodularMeasure 2 ε) :
    μ.val (fnZero 2) + μ.val (fnOne 2) + μ.val (fnZero 2) + μ.val (fnOne 2) ≤
      (∑ i : Fin 2, (μ.val (fnLit i true) + μ.val (fnLit i false))) + 4 * ε := by
  have h0 := μ.submod_slack (fnLit 0 true) (fnLit 0 false)
  have h1 := μ.submod_slack (fnLit 1 true) (fnLit 1 false)
  have ho0 : fnOr (fnLit (0 : Fin 2) true) (fnLit 0 false) = fnOne 2 := by
    funext x; simp only [fnOr, fnLit, fnOne]; cases x 0 <;> rfl
  have ha0 : fnAnd (fnLit (0 : Fin 2) true) (fnLit 0 false) = fnZero 2 := by
    funext x; simp only [fnAnd, fnLit, fnZero]; cases x 0 <;> rfl
  have ho1 : fnOr (fnLit (1 : Fin 2) true) (fnLit 1 false) = fnOne 2 := by
    funext x; simp only [fnOr, fnLit, fnOne]; cases x 1 <;> rfl
  have ha1 : fnAnd (fnLit (1 : Fin 2) true) (fnLit 1 false) = fnZero 2 := by
    funext x; simp only [fnAnd, fnLit, fnZero]; cases x 1 <;> rfl
  rw [ho0, ha0] at h0
  rw [ho1, ha1] at h1
  rw [n2_sum_lits]
  linarith [μ.eps_nonneg]

private theorem n2_lit_bound {ε : ℝ} (μ : RelaxedSubmodularMeasure 2 ε)
    (i : Fin 2) (pos : Bool) :
    μ.val (fnLit i pos) + μ.val (fnNot (fnLit i pos)) + μ.val (fnZero 2) + μ.val (fnOne 2) ≤
      (∑ k : Fin 2, (μ.val (fnLit k true) + μ.val (fnLit k false))) + 4 * ε := by
  have hi : i = 0 ∨ i = 1 := by
    cases i with | mk v hv =>
    match v with
    | 0 => left; rfl
    | 1 => right; rfl
    | _ + 2 => omega
  rcases hi with rfl | rfl
  · have h1 := μ.submod_slack (fnLit 1 true) (fnLit 1 false)
    have ho1 : fnOr (fnLit (1 : Fin 2) true) (fnLit 1 false) = fnOne 2 := by
      funext x; simp only [fnOr, fnLit, fnOne]; cases x 1 <;> rfl
    have ha1 : fnAnd (fnLit (1 : Fin 2) true) (fnLit 1 false) = fnZero 2 := by
      funext x; simp only [fnAnd, fnLit, fnZero]; cases x 1 <;> rfl
    rw [ho1, ha1] at h1
    rw [n2_sum_lits]
    cases pos <;> simp only [fnNot_fnLit, Bool.not_false, Bool.not_true] <;> linarith [μ.eps_nonneg]
  · have h0 := μ.submod_slack (fnLit 0 true) (fnLit 0 false)
    have ho0 : fnOr (fnLit (0 : Fin 2) true) (fnLit 0 false) = fnOne 2 := by
      funext x; simp only [fnOr, fnLit, fnOne]; cases x 0 <;> rfl
    have ha0 : fnAnd (fnLit (0 : Fin 2) true) (fnLit 0 false) = fnZero 2 := by
      funext x; simp only [fnAnd, fnLit, fnZero]; cases x 0 <;> rfl
    rw [ho0, ha0] at h0
    rw [n2_sum_lits]
    cases pos <;> simp only [fnNot_fnLit, Bool.not_false, Bool.not_true] <;> linarith [μ.eps_nonneg]

private theorem n2_conj_bound {ε : ℝ} (μ : RelaxedSubmodularMeasure 2 ε) (p q : Bool) :
    μ.val (fnAnd (fnLit 0 p) (fnLit 1 q)) +
      μ.val (fnNot (fnAnd (fnLit 0 p) (fnLit 1 q))) +
      μ.val (fnZero 2) + μ.val (fnOne 2) ≤
      (∑ k : Fin 2, (μ.val (fnLit k true) + μ.val (fnLit k false))) + 4 * ε := by
  let a := fnLit (0 : Fin 2) p
  let b := fnLit (1 : Fin 2) q
  have h1 := μ.submod_slack a b
  have h2 := μ.submod_slack (fnNot a) (fnNot b)
  have h3 := μ.submod_slack (fnOr a b) (fnAnd (fnNot a) (fnNot b))
  have ho3 : fnOr (fnOr a b) (fnAnd (fnNot a) (fnNot b)) = fnOne 2 := by
    funext x; simp only [fnOr, fnAnd, fnNot, fnOne]; cases a x <;> cases b x <;> simp
  have ha3 : fnAnd (fnOr a b) (fnAnd (fnNot a) (fnNot b)) = fnZero 2 := by
    funext x; simp only [fnOr, fnAnd, fnNot, fnZero]; cases a x <;> cases b x <;> simp
  rw [ho3, ha3] at h3
  rw [← fnNot_fnAnd] at h2
  have hlits : μ.val a + μ.val (fnNot a) + (μ.val b + μ.val (fnNot b)) =
      ∑ k : Fin 2, (μ.val (fnLit k true) + μ.val (fnLit k false)) := by
    rw [n2_sum_lits]
    dsimp only [a, b]
    cases p <;> cases q <;> simp only [fnNot_fnLit, Bool.not_false, Bool.not_true] <;> ring
  linarith [μ.eps_nonneg]

private theorem n2_parity_bound {ε : ℝ} (μ : RelaxedSubmodularMeasure 2 ε) :
    μ.val (parityFn 2) + μ.val (fnNot (parityFn 2)) + μ.val (fnZero 2) + μ.val (fnOne 2) ≤
      (∑ k : Fin 2, (μ.val (fnLit k true) + μ.val (fnLit k false))) + 4 * ε := by
  let x0 := fnLit (0 : Fin 2) true
  let nx0 := fnLit (0 : Fin 2) false
  let x1 := fnLit (1 : Fin 2) true
  let nx1 := fnLit (1 : Fin 2) false
  have h1 := μ.submod_slack (fnOr x0 x1) (fnOr nx0 nx1)
  have h2 := μ.submod_slack x0 x1
  have h3 := μ.submod_slack nx0 nx1
  have h4 := μ.submod_slack (fnAnd x0 x1) (fnAnd nx0 nx1)
  have hsucc : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
  have h1_or : fnOr (fnOr x0 x1) (fnOr nx0 nx1) = fnOne 2 := by
    funext x; simp only [fnOr, fnOne, x0, nx0, x1, nx1, fnLit]; cases x 0 <;> cases x 1 <;> simp
  have h1_and : fnAnd (fnOr x0 x1) (fnOr nx0 nx1) = parityFn 2 := by
    funext x
    simp only [fnAnd, fnOr, x0, nx0, x1, nx1, fnLit, parityFn, List.finRange_succ,
      List.finRange_zero, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, hsucc]
    cases x 0 <;> cases x 1 <;> decide
  have h4_or : fnOr (fnAnd x0 x1) (fnAnd nx0 nx1) = fnNot (parityFn 2) := by
    funext x
    simp only [fnOr, fnAnd, fnNot, x0, nx0, x1, nx1, fnLit, parityFn, List.finRange_succ,
      List.finRange_zero, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, hsucc]
    cases x 0 <;> cases x 1 <;> decide
  have h4_and : fnAnd (fnAnd x0 x1) (fnAnd nx0 nx1) = fnZero 2 := by
    funext x; simp only [fnAnd, fnZero, x0, nx0, x1, nx1, fnLit]; cases x 0 <;> cases x 1 <;> simp
  rw [h1_or, h1_and] at h1
  rw [h4_or, h4_and] at h4
  rw [n2_sum_lits]
  linarith

/-- **Exact `n = 2` Optimal `2n` Ceiling (`≤ 4M` vs `4n - 2 = 6`):**
For every 2-variable function `f : BoolFn 2` and `μ : RelaxedSubmodularMeasure 2 ε`,
`μ(f) + μ(¬f) + μ(0) + μ(1) ≤ ∑_{i ∈ {0,1}} (μ(x_i) + μ(¬x_i)) + 4ε`. -/
theorem raz92_n2_exact_2n_ceiling {ε : ℝ} (μ : RelaxedSubmodularMeasure 2 ε) (f : BoolFn 2) :
    μ.val f + μ.val (fnNot f) + μ.val (fnZero 2) + μ.val (fnOne 2) ≤
      (∑ i : Fin 2, (μ.val (fnLit i true) + μ.val (fnLit i false))) + 4 * ε := by
  have helper_not {g : BoolFn 2}
      (hg : μ.val g + μ.val (fnNot g) + μ.val (fnZero 2) + μ.val (fnOne 2) ≤
        (∑ i : Fin 2, (μ.val (fnLit i true) + μ.val (fnLit i false))) + 4 * ε) :
      μ.val (fnNot g) + μ.val (fnNot (fnNot g)) + μ.val (fnZero 2) + μ.val (fnOne 2) ≤
        (∑ i : Fin 2, (μ.val (fnLit i true) + μ.val (fnLit i false))) + 4 * ε := by
    rw [fnNot_fnNot]; linarith
  cases h00 : f n2V00 <;> cases h01 : f n2V01 <;>
    cases h10 : f n2V10 <;> cases h11 : f n2V11
  · rw [n2_eq_of_corners f (fnZero 2) h00 h01 h10 h11, fnNot_fnZero]
    exact n2_const_bound μ
  · rw [n2_eq_of_corners f (fnAnd (fnLit 0 true) (fnLit 1 true))
      (by simp [h00, fnAnd, fnLit, n2V00]) (by simp [h01, fnAnd, fnLit, n2V01])
      (by simp [h10, fnAnd, fnLit, n2V10]) (by simp [h11, fnAnd, fnLit, n2V11])]
    exact n2_conj_bound μ true true
  · rw [n2_eq_of_corners f (fnAnd (fnLit 0 true) (fnLit 1 false))
      (by simp [h00, fnAnd, fnLit, n2V00]) (by simp [h01, fnAnd, fnLit, n2V01])
      (by simp [h10, fnAnd, fnLit, n2V10]) (by simp [h11, fnAnd, fnLit, n2V11])]
    exact n2_conj_bound μ true false
  · rw [n2_eq_of_corners f (fnLit 0 true)
      (by simp [h00, fnLit, n2V00]) (by simp [h01, fnLit, n2V01])
      (by simp [h10, fnLit, n2V10]) (by simp [h11, fnLit, n2V11])]
    exact n2_lit_bound μ 0 true
  · rw [n2_eq_of_corners f (fnAnd (fnLit 0 false) (fnLit 1 true))
      (by simp [h00, fnAnd, fnLit, n2V00]) (by simp [h01, fnAnd, fnLit, n2V01])
      (by simp [h10, fnAnd, fnLit, n2V10]) (by simp [h11, fnAnd, fnLit, n2V11])]
    exact n2_conj_bound μ false true
  · rw [n2_eq_of_corners f (fnLit 1 true)
      (by simp [h00, fnLit, n2V00]) (by simp [h01, fnLit, n2V01])
      (by simp [h10, fnLit, n2V10]) (by simp [h11, fnLit, n2V11])]
    exact n2_lit_bound μ 1 true
  · rw [n2_eq_of_corners f (parityFn 2)
      (by simp [h00, parityFn, List.finRange_succ, n2V00])
      (by simp [h01, parityFn, List.finRange_succ, n2V01])
      (by simp [h10, parityFn, List.finRange_succ, n2V10])
      (by simp [h11, parityFn, List.finRange_succ, n2V11])]
    exact n2_parity_bound μ
  · rw [n2_eq_of_corners f (fnNot (fnAnd (fnLit 0 false) (fnLit 1 false)))
      (by simp [h00, fnNot, fnAnd, fnLit, n2V00])
      (by simp [h01, fnNot, fnAnd, fnLit, n2V01])
      (by simp [h10, fnNot, fnAnd, fnLit, n2V10])
      (by simp [h11, fnNot, fnAnd, fnLit, n2V11])]
    exact helper_not (n2_conj_bound μ false false)
  · rw [n2_eq_of_corners f (fnAnd (fnLit 0 false) (fnLit 1 false))
      (by simp [h00, fnAnd, fnLit, n2V00]) (by simp [h01, fnAnd, fnLit, n2V01])
      (by simp [h10, fnAnd, fnLit, n2V10]) (by simp [h11, fnAnd, fnLit, n2V11])]
    exact n2_conj_bound μ false false
  · rw [n2_eq_of_corners f (fnNot (parityFn 2))
      (by simp [h00, fnNot, parityFn, List.finRange_succ, n2V00])
      (by simp [h01, fnNot, parityFn, List.finRange_succ, n2V01])
      (by simp [h10, fnNot, parityFn, List.finRange_succ, n2V10])
      (by simp [h11, fnNot, parityFn, List.finRange_succ, n2V11])]
    exact helper_not (n2_parity_bound μ)
  · rw [n2_eq_of_corners f (fnLit 1 false)
      (by simp [h00, fnLit, n2V00]) (by simp [h01, fnLit, n2V01])
      (by simp [h10, fnLit, n2V10]) (by simp [h11, fnLit, n2V11])]
    exact n2_lit_bound μ 1 false
  · rw [n2_eq_of_corners f (fnNot (fnAnd (fnLit 0 false) (fnLit 1 true)))
      (by simp [h00, fnNot, fnAnd, fnLit, n2V00])
      (by simp [h01, fnNot, fnAnd, fnLit, n2V01])
      (by simp [h10, fnNot, fnAnd, fnLit, n2V10])
      (by simp [h11, fnNot, fnAnd, fnLit, n2V11])]
    exact helper_not (n2_conj_bound μ false true)
  · rw [n2_eq_of_corners f (fnLit 0 false)
      (by simp [h00, fnLit, n2V00]) (by simp [h01, fnLit, n2V01])
      (by simp [h10, fnLit, n2V10]) (by simp [h11, fnLit, n2V11])]
    exact n2_lit_bound μ 0 false
  · rw [n2_eq_of_corners f (fnNot (fnAnd (fnLit 0 true) (fnLit 1 false)))
      (by simp [h00, fnNot, fnAnd, fnLit, n2V00])
      (by simp [h01, fnNot, fnAnd, fnLit, n2V01])
      (by simp [h10, fnNot, fnAnd, fnLit, n2V10])
      (by simp [h11, fnNot, fnAnd, fnLit, n2V11])]
    exact helper_not (n2_conj_bound μ true false)
  · rw [n2_eq_of_corners f (fnNot (fnAnd (fnLit 0 true) (fnLit 1 true)))
      (by simp [h00, fnNot, fnAnd, fnLit, n2V00])
      (by simp [h01, fnNot, fnAnd, fnLit, n2V01])
      (by simp [h10, fnNot, fnAnd, fnLit, n2V10])
      (by simp [h11, fnNot, fnAnd, fnLit, n2V11])]
    exact helper_not (n2_conj_bound μ true true)
  · rw [n2_eq_of_corners f (fnOne 2) h00 h01 h10 h11, fnNot_fnOne]
    have hc := n2_const_bound μ
    linarith

/-- On `n = 2`, every `WeightedSubmodularMeasure 2 M` obeys `μ(f) + μ(¬f) ≤ 4 * M = (2 * 2) * M`. -/
theorem raz92_n2_weighted_ceiling {M : ℝ} (μ : WeightedSubmodularMeasure 2 M) (f : BoolFn 2) :
    μ.val f + μ.val (fnNot f) ≤ 4 * M := by
  have h := raz92_n2_exact_2n_ceiling (WeightedSubmodularMeasure.toRelaxed μ) f
  rw [n2_sum_lits] at h
  simp only [WeightedSubmodularMeasure.toRelaxed, μ.zero_eq, μ.one_eq, add_zero, mul_zero] at h
  linarith [μ.lit_le 0 true, μ.lit_le 0 false, μ.lit_le 1 true, μ.lit_le 1 false]

/-! ## Section 4: Circuit/Formula Extensions, XOR-Subadditivity, and Monotone Caps -/

/-- Any `B2FormalMeasure n` caps `parityFn n` at `n` directly via `parityB2Formula`. -/
theorem b2FormalMeasure_parity_le {n : Nat} (μ : B2FormalMeasure n) :
    μ.val (parityFn n) ≤ (n : ℝ) := by
  have h := b2Measure_le_leafSize μ (parityB2Formula n) (parityB2Formula_eval n)
  simpa [parityB2Formula_leafSize] using h

/-- Direct XOR-subadditivity bound: any non-negative measure with `μ(0) = 0`, `μ(x_i) ≤ M`, and
`μ(f ⊕ g) ≤ μ(f) + μ(g)` satisfies `μ(parityFn n) ≤ n * M` without assuming submodularity. -/
theorem xor_subadditive_parity_le {n : Nat} (val : BoolFn n → ℝ) (M : ℝ)
    (h0 : val (fnZero n) = 0)
    (hlit : ∀ i : Fin n, val (fnVar i) ≤ M)
    (hxor : ∀ f g : BoolFn n, val (fnXor f g) ≤ val f + val g) :
    val (parityFn n) ≤ (n : ℝ) * M := by
  suffices h : ∀ (l : List (Fin n)),
      val (fun x => l.foldl (fun acc i => xor acc (x i)) false) ≤ (l.length : ℝ) * M by
    have hres := h (List.finRange n)
    rw [List.length_finRange] at hres
    exact hres
  intro l
  induction l with
  | nil =>
      have hz : (fun x : Fin n → Bool =>
          ([] : List (Fin n)).foldl (fun acc i => xor acc (x i)) false) = fnZero n := rfl
      rw [hz, h0]
      simp only [List.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | cons a l ih =>
      have hfold : (fun x : Fin n → Bool => (a :: l).foldl (fun acc i => xor acc (x i)) false) =
          fnXor (fnVar a) (fun x => l.foldl (fun acc i => xor acc (x i)) false) := by
        funext x
        simp only [List.foldl_cons, Bool.false_xor, fnXor, fnVar]
        clear ih
        induction l generalizing x with
        | nil => simp
        | cons b bs ihb =>
            simp only [List.foldl_cons, Bool.false_xor]
            have hinit : ∀ (init : Bool) (ys : List (Fin n)),
                ys.foldl (fun acc i => xor acc (x i)) init =
                  xor init (ys.foldl (fun acc i => xor acc (x i)) false) := by
              intro init ys
              induction ys generalizing init with
              | nil => simp
              | cons c cs ihc =>
                  simp only [List.foldl_cons, Bool.false_xor]
                  rw [ihc (xor init (x c)), ihc (x c), Bool.xor_assoc]
            rw [hinit (xor (x a) (x b)) bs, hinit (x b) bs, Bool.xor_assoc]
      rw [hfold]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      have hxa := hxor (fnVar a) (fun x => l.foldl (fun acc i => xor acc (x i)) false)
      have ha := hlit a
      linarith

/-- Consolidated ceiling for all `MonotoneSubmodularMeasure n` instances:
unconditional `≤ n` when `f(0^n) = false`, and uniform constant cap `≤ 2` when `μ(¬x_i) ≤ 1`. -/
theorem raz92_monotone_submodular_ceiling {n : Nat} (μ : MonotoneSubmodularMeasure n) :
    (∀ f : BoolFn n, f (fun _ => false) = false → μ.val f ≤ (n : ℝ)) ∧
    (∀ i : Fin n, μ.val (fnLit i false) ≤ 1 → ∀ f : BoolFn n, μ.val f ≤ 2) ∧
    (μ.val (fnOne n) = 0 → ∀ f : BoolFn n, μ.val f = 0) :=
  ⟨(monotoneSubmodular_collapse μ).2.2,
   (monotoneSubmodular_collapse μ).2.1,
   (monotoneSubmodular_collapse μ).1⟩

end PNP.Raz92LinearCeilingProofCore
