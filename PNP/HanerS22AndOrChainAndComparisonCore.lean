/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Sergeev12FormulaEncoderCore
import PNP.HanerS22ANFAndSchnorrLBCore

/-!
# Structurally Prefix-Aligned AND/OR Chains, `B_0` Comparator Bridge, and Comparison Complexity

This module formalizes Definitions 4, Lemma 2, Lemma 3, Listing 1, and Corollary 1 of
Thomas Häner and Mathias Soeken, *The multiplicative complexity of interval checking*
(`arXiv:2201.10200v1`, 2022), anchored directly to the zero-Mathlib standard-basis
formula library `PNP.Sergeev12FormulaEncoderCore` (`B0Form`, `eval`, `leafSize`, `dual`,
`eval_dual`) and `PNP.HanerS22ANFAndSchnorrLBCore`.

## Main Contents

1. **Bitmask & DAG Helpers (`Section 1`):**
   - `dagOr`, `dagApplyOp`, `dagLit` combinators over `XorAndDAG n`, strict submask
     popcount monotonicity `popcount_lt_of_strict_submask`, single-bit XOR popcount
     `popcount_xor_two_pow`, exact single-variable `∧`/`∨` ANF coefficient formulas
     (`anfCoeff_var_and_of_indep`, `anfCoeff_var_or_of_indep`), and contiguous bitmask
     `rangeMask s len`.
2. **Prefix-Aligned AND/OR Chains, `B_0` Bridge & Lemma 2 (`Section 2`):**
   - Structurally prefix-aligned `AndOrChain n` (`start + ops.length < n`), exact bridge
     `AndOrChain.toB0Form` into `PNP.Sergeev12FormulaEncoderCore.B0Form` (`eval_toB0Form`,
     `leafSize_toB0Form`, `dual_toB0Form`, `not_eval_eq_flipOps_eval`), DAG compilation
     `toXorAndDAG` (`andCount = length`), exact ANF support, top monomial, single-bit
     omission identity `anfCoeff_chainOps_dropOne`, and Lemma 2 (`anfDeg_chain_eq`,
     `multComp_chain_eq`).
3. **Constant Comparison, Trailing Zeros & Corollary 1 (`Section 3`):**
   - MSB-first `n`-bit integer decoding `valOfBits`, `trailingZeros` (Footnote 1) with
     maximality and the `Nat`-underflow guard (`trailingZeros_eq_add_two_le`), Listing 1
     subchain generator `comparisonSubchain`, Lemma 3 (`eval_comparisonChain_odd`),
     Corollary 1 (`eval_comparisonChain`, `anfDeg_geConst_eq`, `multComp_geConst_eq`),
     and `HasB0FormulaSizeLe (geConstFn n a) (n - trailingZeros n a)`.
-/

namespace PNP.HanerS22AndOrChainAndComparisonCore

open PNP.Sergeev12FormulaEncoderCore
open PNP.HanerS22ANFAndSchnorrLBCore

/-! ## Section 1: DAG Combinators, Disjoint-Variable ANF Rules, and Contiguous Masks -/

/-- Combine two DAGs with an `OR` gate via De Morgan `¬(¬d1 ∧ ¬d2)` (`+ 1` AND gate). -/
def dagOr {n : Nat} (d1 d2 : XorAndDAG n) : XorAndDAG n := (d1.not.and d2.not).not

/-- Evaluation of `dagOr`. -/
@[simp] theorem eval_dagOr {n : Nat} (d1 d2 : XorAndDAG n) (x : Fin n → Bool) :
    (dagOr d1 d2).eval x = (d1.eval x || d2.eval x) := by simp [dagOr, Bool.not_and]

/-- `andCount` of `dagOr` is `d1.andCount + d2.andCount + 1`. -/
@[simp] theorem andCount_dagOr {n : Nat} (d1 d2 : XorAndDAG n) :
    (dagOr d1 d2).andCount = d1.andCount + d2.andCount + 1 := by simp [dagOr]

/-- Apply `∧` (`op = true`) or `∨` (`op = false`) to two DAGs (`+ 1` AND gate). -/
def dagApplyOp {n : Nat} (op : Bool) (d1 d2 : XorAndDAG n) : XorAndDAG n :=
  if op then d1.and d2 else dagOr d1 d2

/-- Evaluation of `dagApplyOp`. -/
@[simp] theorem eval_dagApplyOp {n : Nat} (op : Bool) (d1 d2 : XorAndDAG n) (x : Fin n → Bool) :
    (dagApplyOp op d1 d2).eval x = (if op then d1.eval x && d2.eval x else d1.eval x || d2.eval x) := by
  cases op <;> simp [dagApplyOp]

/-- `andCount` of `dagApplyOp` is `d1.andCount + d2.andCount + 1`. -/
@[simp] theorem andCount_dagApplyOp {n : Nat} (op : Bool) (d1 d2 : XorAndDAG n) :
    (dagApplyOp op d1 d2).andCount = d1.andCount + d2.andCount + 1 := by
  cases op <;> simp [dagApplyOp]

/-- Conditionally negate a DAG (`polarity = true` keeps `d`; `polarity = false` negates `d`). -/
def dagLit {n : Nat} (polarity : Bool) (d : XorAndDAG n) : XorAndDAG n :=
  if polarity then d else d.not

/-- Evaluation of `dagLit`. -/
@[simp] theorem eval_dagLit {n : Nat} (polarity : Bool) (d : XorAndDAG n) (x : Fin n → Bool) :
    (dagLit polarity d).eval x = (if polarity then d.eval x else !(d.eval x)) := by
  cases polarity <;> simp [dagLit]

/-- `andCount` of `dagLit` equals `d.andCount`. -/
@[simp] theorem andCount_dagLit {n : Nat} (polarity : Bool) (d : XorAndDAG n) :
    (dagLit polarity d).andCount = d.andCount := by cases polarity <;> simp [dagLit]

/-- Strict monotonicity of `popcount` for a proper submask `u ⊂ m` below `2 ^ n`. -/
theorem popcount_lt_of_strict_submask {n u m : Nat} (hu : u < 2 ^ n) (hm : m < 2 ^ n)
    (hsub : isSubmaskB u m = true) (hne : u ≠ m) : popcount n u < popcount n m := by
  have hex : ∃ i, i < n ∧ u.testBit i = false ∧ m.testBit i = true :=
    Classical.byContradiction fun hall => hne <| Nat.eq_of_testBit_eq fun i => by
      by_cases hi : i < n
      · cases h1 : u.testBit i with
        | true => exact ((isSubmaskB_iff_testBit u m).mp hsub i h1).symm
        | false =>
          cases h2 : m.testBit i with
          | false => rfl
          | true => exact absurd ⟨i, hi, h1, h2⟩ hall
      · rw [testBit_eq_false_of_lt_two_pow hu (Nat.le_of_not_lt hi),
            testBit_eq_false_of_lt_two_pow hm (Nat.le_of_not_lt hi)]
  rcases hex with ⟨k, hk, hku, hkm⟩
  clear hu hm hne
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [popcount]
    by_cases hkn : k = n
    · subst hkn; have hle := popcount_le_of_submask (n := k) hsub; simp [hku, hkm]; omega
    · have hlt := ih (by omega)
      cases hu' : u.testBit n with
      | false => cases m.testBit n <;> simp <;> omega
      | true => simp [(isSubmaskB_iff_testBit u m).mp hsub n hu']; omega

/-- Clearing a set bit `s < n` via `m ^^^ 2 ^ s` decreases `popcount` by `1`. -/
theorem popcount_xor_two_pow {n m s : Nat} (hs : s < n) (hbit : m.testBit s = true) :
    popcount n (m ^^^ 2 ^ s) + 1 = popcount n m := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [popcount, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hsn : s = n
    · subst hsn
      rw [popcount_congr (m2 := m) (fun i hi => by simp [Nat.testBit_xor, Nat.ne_of_gt hi])]
      simp [hbit]
    · simp only [hsn, decide_false, Bool.xor_false]
      have hrec := ih (by omega); cases m.testBit n <;> simp <;> omega

/-- Exact ANF coefficient of `x_s ∧ f` when `f` has no monomial containing variable `s`. -/
theorem anfCoeff_var_and_of_indep {n : Nat} (s : Fin n) (f : (Fin n → Bool) → Bool)
    (hindep : ∀ m, m < 2 ^ n → anfCoeff n f m = true → m.testBit s.val = false)
    {m : Nat} (hm : m < 2 ^ n) :
    anfCoeff n (fun x => x s && f x) m =
      (m.testBit s.val && anfCoeff n f (m ^^^ 2 ^ s.val)) := by
  have hpow : 2 ^ s.val < 2 ^ n := Nat.pow_lt_pow_right (by omega) s.isLt
  rw [anfCoeff_and n (fun x => x s) f hm]
  rw [xorRange_congr (h := fun m1 => decide (m1 = 2 ^ s.val) &&
        xorRange (2 ^ n) (fun m2 => decide (m = (m1 ||| m2)) && anfCoeff n f m2))
      (fun m1 hm1 => by
        rw [← xorRange_and_left]
        exact xorRange_congr fun m2 _ => by
          rw [anfCoeff_var s hm1]
          cases decide (m = (m1 ||| m2)) <;> cases decide (m1 = 2 ^ s.val) <;>
            cases anfCoeff n f m2 <;> rfl),
      xorRange_indicator hpow]
  cases hbit : m.testBit s.val with
  | false =>
    simp only [Bool.false_and]
    rw [xorRange_congr (h := fun _ => false) (fun m2 _ => by
      have hne : m ≠ (2 ^ s.val ||| m2) := fun heq => by
        have htb := congrArg (fun z => z.testBit s.val) heq
        rw [hbit, Nat.testBit_or, Nat.testBit_two_pow] at htb; simp at htb
      simp [hne]), xorRange_false]
  | true =>
    simp only [Bool.true_and]
    have hlt_xor : (m ^^^ 2 ^ s.val) < 2 ^ n := Nat.xor_lt_two_pow hm hpow
    rw [xorRange_congr (h := fun m2 => decide (m2 = (m ^^^ 2 ^ s.val)) && anfCoeff n f m2)
      (fun m2 hm2 => by
        cases hfm2 : anfCoeff n f m2 with
        | false => simp
        | true =>
          simp only [Bool.and_true]; have hm2s := hindep m2 hm2 hfm2
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
          constructor
          · intro heq; apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_xor, Nat.testBit_two_pow, heq, Nat.testBit_or, Nat.testBit_two_pow]
            by_cases his : s.val = i
            · subst his; simp [hm2s]
            · simp [his]
          · intro heq; subst heq; apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
            by_cases his : s.val = i
            · subst his; simp [hbit]
            · simp [his]),
      xorRange_indicator hlt_xor]

/-- Exact ANF coefficient of `x_s ∨ f` when `f` has no monomial containing variable `s`. -/
theorem anfCoeff_var_or_of_indep {n : Nat} (s : Fin n) (f : (Fin n → Bool) → Bool)
    (hindep : ∀ m, m < 2 ^ n → anfCoeff n f m = true → m.testBit s.val = false)
    {m : Nat} (hm : m < 2 ^ n) :
    anfCoeff n (fun x => x s || f x) m =
      Bool.xor (decide (m = 2 ^ s.val))
        (Bool.xor (anfCoeff n f m) (m.testBit s.val && anfCoeff n f (m ^^^ 2 ^ s.val))) := by
  have heq : (fun x => x s || f x) =
      (fun x => Bool.xor (x s) (Bool.xor (f x) (x s && f x))) := by
    funext x; cases x s <;> cases f x <;> rfl
  rw [heq, anfCoeff_xor, anfCoeff_xor, anfCoeff_var s hm, anfCoeff_var_and_of_indep s f hindep hm]

/-- Contiguous bitmask with bits `s, s + 1, ..., s + len` set (`len + 1` bits). -/
def rangeMask : Nat → Nat → Nat
  | s, 0 => 2 ^ s
  | s, len + 1 => 2 ^ s ||| rangeMask (s + 1) len

/-- Bit `i` of `rangeMask s len` is `true` iff `s ≤ i ≤ s + len`. -/
theorem testBit_rangeMask (s len i : Nat) :
    (rangeMask s len).testBit i = decide (s ≤ i ∧ i ≤ s + len) := by
  induction len generalizing s with
  | zero =>
    simp only [rangeMask, Nat.testBit_two_pow, Nat.add_zero]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  | succ len ih =>
    simp only [rangeMask, Nat.testBit_or, Nat.testBit_two_pow, ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

/-- `rangeMask s len < 2 ^ n` whenever `s + len < n`. -/
theorem rangeMask_lt_two_pow {s len n : Nat} (h : s + len < n) : rangeMask s len < 2 ^ n := by
  induction len generalizing s with
  | zero => exact Nat.pow_lt_pow_right (by omega) (by omega)
  | succ len ih =>
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by omega) (by omega)) (ih (by omega))

/-- `popcount n (rangeMask s len) = len + 1` whenever `s + len < n`. -/
theorem popcount_rangeMask {s len n : Nat} (h : s + len < n) :
    popcount n (rangeMask s len) = len + 1 := by
  induction len generalizing s with
  | zero => exact popcount_two_pow (by omega)
  | succ len ih =>
    have hbit : (rangeMask s (len + 1)).testBit s = true := by
      rw [testBit_rangeMask]; simp
    have hxor : rangeMask s (len + 1) ^^^ 2 ^ s = rangeMask (s + 1) len := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_xor, testBit_rangeMask, Nat.testBit_two_pow, testBit_rangeMask]
      by_cases h1 : s = i
      · subst h1; simp [show ¬(s + 1 ≤ s) by omega]
      · have hiff : (s ≤ i ∧ i ≤ s + (len + 1)) ↔ (s + 1 ≤ i ∧ i ≤ s + 1 + len) := by omega
        simp [h1, hiff]
    have hstep := popcount_xor_two_pow (n := n) (m := rangeMask s (len + 1)) (s := s) (by omega) hbit
    rw [hxor, ih (by omega)] at hstep
    omega

/-! ## Section 2: Prefix-Aligned AND/OR Chains (Def. 4), `B_0` Bridge, and Lemma 2 -/

/-- Boolean operator application: `true` is `∧`, `false` is `∨`. -/
def applyBoolOp (op a b : Bool) : Bool := if op then a && b else a || b

/-- Evaluate an AND/OR chain starting at variable `s` with operator list `ops`. -/
def evalChainOps {n : Nat} : (s : Nat) → (ops : List Bool) → s + ops.length < n →
    (Fin n → Bool) → Bool
  | s, [], h, x => x ⟨s, by simpa using h⟩
  | s, op :: rest, h, x =>
    applyBoolOp op (x ⟨s, by simp at h; omega⟩)
      (evalChainOps (s + 1) rest (by simp at h; omega) x)

/-- Structurally prefix-aligned AND/OR chain `x_s ◦_0 (x_{s+1} ◦_1 (⋯ ◦_{ℓ-1} x_{s+ℓ}))` (Def. 4). -/
structure AndOrChain (n : Nat) : Type where
  -- Starting variable index `s`.
  start : Nat
  -- Sequence of `∧` (`true`) and `∨` (`false`) operators.
  ops : List Bool
  -- Index bound ensuring all variables `x_s, ..., x_{s + ops.length}` lie in `Fin n`.
  bound : start + ops.length < n
  deriving DecidableEq, Repr

namespace AndOrChain

/-- Length `ℓ(f) = ops.length` of an AND/OR chain (number of binary operators). -/
def length {n : Nat} (c : AndOrChain n) : Nat := c.ops.length

/-- Boolean function evaluated by an AND/OR chain. -/
def eval {n : Nat} (c : AndOrChain n) (x : Fin n → Bool) : Bool :=
  evalChainOps c.start c.ops c.bound x

/-- Flip every operator (`∧ ↔ ∨`) in an AND/OR chain. -/
def flipOps {n : Nat} (c : AndOrChain n) : AndOrChain n :=
  ⟨c.start, c.ops.map (!·), by simpa using c.bound⟩

/-- Compile chain operators into a standard-basis `PNP.Sergeev12FormulaEncoderCore.B0Form n`. -/
def chainOpsToB0Form {n : Nat} : (s : Nat) → (ops : List Bool) → s + ops.length < n → B0Form n
  | s, [], h => .var ⟨s, by simpa using h⟩
  | s, op :: rest, h =>
    let sub := chainOpsToB0Form (s + 1) rest (by simp at h; omega)
    if op then .and (.var ⟨s, by simp at h; omega⟩) sub
    else .or (.var ⟨s, by simp at h; omega⟩) sub

/-- Compile an `AndOrChain n` directly into `PNP.Sergeev12FormulaEncoderCore.B0Form n`. -/
def toB0Form {n : Nat} (c : AndOrChain n) : B0Form n :=
  chainOpsToB0Form c.start c.ops c.bound

private theorem eval_chainOpsToB0Form {n : Nat} (s : Nat) (ops : List Bool)
    (h : s + ops.length < n) (x : Fin n → Bool) :
    (chainOpsToB0Form s ops h).eval x = evalChainOps s ops h x := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp [chainOpsToB0Form, evalChainOps, applyBoolOp, B0Form.eval, ih]

/-- `toB0Form` preserves Boolean evaluation identically. -/
theorem eval_toB0Form {n : Nat} (c : AndOrChain n) (x : Fin n → Bool) :
    c.toB0Form.eval x = c.eval x := eval_chainOpsToB0Form c.start c.ops c.bound x

private theorem leafSize_chainOpsToB0Form {n : Nat} (s : Nat) (ops : List Bool)
    (h : s + ops.length < n) :
    (chainOpsToB0Form s ops h).leafSize = ops.length + 1 := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp [chainOpsToB0Form, B0Form.leafSize, ih] <;> omega

/-- Every AND/OR chain of length `ℓ` compiles to a `B0Form n` of exact `leafSize = ℓ + 1`. -/
theorem leafSize_toB0Form {n : Nat} (c : AndOrChain n) :
    c.toB0Form.leafSize = c.length + 1 := leafSize_chainOpsToB0Form c.start c.ops c.bound

private theorem dual_chainOpsToB0Form {n : Nat} (s : Nat) (ops : List Bool)
    (h : s + ops.length < n) :
    (chainOpsToB0Form s ops h).dual =
      chainOpsToB0Form s (ops.map (!·)) (by simpa using h) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp [chainOpsToB0Form, B0Form.dual, ih]

/-- De Morgan `B0Form.dual` of an AND/OR chain equals `flipOps.toB0Form`. -/
theorem dual_toB0Form {n : Nat} (c : AndOrChain n) :
    c.toB0Form.dual = c.flipOps.toB0Form := dual_chainOpsToB0Form c.start c.ops c.bound

/-- Negating an AND/OR chain equals flipping all operators and complementing all inputs
(via `Sergeev12FormulaEncoderCore.B0Form.eval_dual`). -/
theorem not_eval_eq_flipOps_eval {n : Nat} (c : AndOrChain n) (x : Fin n → Bool) :
    (!c.eval x) = c.flipOps.eval (fun i => !x i) := by
  have h1 := B0Form.eval_dual c.toB0Form (fun i => !x i)
  rw [dual_toB0Form, eval_toB0Form, eval_toB0Form] at h1
  have hinv : (fun i : Fin n => !(!x i)) = x := by funext i; cases x i <;> rfl
  rw [hinv] at h1
  exact h1.symm

/-- Compile chain operators into a `XorAndDAG n` using exactly `ops.length` AND gates. -/
def chainOpsToDAG {n : Nat} : (s : Nat) → (ops : List Bool) → s + ops.length < n → XorAndDAG n
  | s, [], h => XorAndDAG.var ⟨s, by simpa using h⟩
  | s, op :: rest, h =>
    dagApplyOp op (XorAndDAG.var ⟨s, by simp at h; omega⟩)
      (chainOpsToDAG (s + 1) rest (by simp at h; omega))

/-- Compile an `AndOrChain n` into a `XorAndDAG n`. -/
def toXorAndDAG {n : Nat} (c : AndOrChain n) : XorAndDAG n :=
  chainOpsToDAG c.start c.ops c.bound

/-- Evaluation of `chainOpsToDAG` matches `evalChainOps`. -/
theorem eval_chainOpsToDAG {n : Nat} (s : Nat) (ops : List Bool)
    (h : s + ops.length < n) (x : Fin n → Bool) :
    (chainOpsToDAG s ops h).eval x = evalChainOps s ops h x := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp [chainOpsToDAG, evalChainOps, applyBoolOp, ih]

/-- Evaluation of `AndOrChain.toXorAndDAG` matches `AndOrChain.eval`. -/
theorem eval_toXorAndDAG {n : Nat} (c : AndOrChain n) (x : Fin n → Bool) :
    c.toXorAndDAG.eval x = c.eval x := eval_chainOpsToDAG c.start c.ops c.bound x

/-- `andCount` of `chainOpsToDAG` equals `ops.length`. -/
theorem andCount_chainOpsToDAG {n : Nat} (s : Nat) (ops : List Bool) (h : s + ops.length < n) :
    (chainOpsToDAG s ops h).andCount = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => simp [chainOpsToDAG, ih]

/-- `andCount` of `AndOrChain.toXorAndDAG` equals `c.length`. -/
theorem andCount_toXorAndDAG {n : Nat} (c : AndOrChain n) :
    c.toXorAndDAG.andCount = c.length := andCount_chainOpsToDAG c.start c.ops c.bound

end AndOrChain

/-- Every active monomial of `evalChainOps s ops h` is supported inside `rangeMask s ops.length`. -/
theorem anfCoeff_chainOps_support {n : Nat} (s : Nat) (ops : List Bool)
    (h : s + ops.length < n) {m : Nat} (hm : m < 2 ^ n)
    (hcoeff : anfCoeff n (evalChainOps s ops h) m = true) :
    isSubmaskB m (rangeMask s ops.length) = true := by
  induction ops generalizing s m with
  | nil =>
    rw [show evalChainOps s [] h = fun x => x ⟨s, by simpa using h⟩ from rfl,
        anfCoeff_var ⟨s, by simpa using h⟩ hm] at hcoeff
    have heq : m = 2 ^ s := by simpa using hcoeff
    subst heq; simp [rangeMask]
  | cons op rest ih =>
    have hsub : s + 1 + rest.length < n := by simp at h; omega
    have hindep : ∀ k, k < 2 ^ n → anfCoeff n (evalChainOps (s + 1) rest hsub) k = true →
        k.testBit s = false := by
      intro k hk hck
      have hsup := ih (s + 1) hsub hk hck
      cases hks : k.testBit s with
      | false => rfl
      | true =>
        have hrm := (isSubmaskB_iff_testBit k (rangeMask (s + 1) rest.length)).mp hsup s hks
        rw [testBit_rangeMask] at hrm; simp at hrm; omega
    have hstep_sub : ∀ k, k < 2 ^ n → anfCoeff n (evalChainOps (s + 1) rest hsub) k = true →
        isSubmaskB k (rangeMask s (rest.length + 1)) = true := by
      intro k hk hck
      have hsup := ih (s + 1) hsub hk hck
      rw [isSubmaskB_iff_testBit] at hsup ⊢
      intro i hi
      have h1 := hsup i hi; rw [testBit_rangeMask] at h1 ⊢
      simp only [decide_eq_true_eq] at h1 ⊢; omega
    have hpow : 2 ^ s < 2 ^ n := Nat.pow_lt_pow_right (by omega) (by simp at h; omega)
    cases op with
    | true =>
      have hfn : evalChainOps s (true :: rest) h =
          fun x => x ⟨s, by simp at h; omega⟩ && evalChainOps (s + 1) rest hsub x := rfl
      rw [hfn, anfCoeff_var_and_of_indep ⟨s, by simp at h; omega⟩ _ hindep hm] at hcoeff
      simp only [Bool.and_eq_true] at hcoeff
      have hsup := ih (s + 1) hsub (Nat.xor_lt_two_pow hm hpow) hcoeff.2
      rw [isSubmaskB_iff_testBit] at hsup ⊢; intro i hi
      by_cases his : i = s
      · subst his; rw [testBit_rangeMask]; simp
      · have hx : (m ^^^ 2 ^ s).testBit i = true := by
          rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp [Ne.symm his, hi]
        have h1 := hsup i hx; rw [testBit_rangeMask] at h1 ⊢
        simp only [decide_eq_true_eq, List.length_cons] at h1 ⊢; omega
    | false =>
      have hfn : evalChainOps s (false :: rest) h =
          fun x => x ⟨s, by simp at h; omega⟩ || evalChainOps (s + 1) rest hsub x := rfl
      rw [hfn, anfCoeff_var_or_of_indep ⟨s, by simp at h; omega⟩ _ hindep hm] at hcoeff
      by_cases hm_eq : m = 2 ^ s
      · subst hm_eq; rw [isSubmaskB_iff_testBit]; intro i hi
        rw [Nat.testBit_two_pow] at hi; have hsi : s = i := by simpa using hi
        subst hsi; rw [testBit_rangeMask]; simp
      · simp only [hm_eq, decide_false, Bool.false_xor] at hcoeff
        cases h1 : anfCoeff n (evalChainOps (s + 1) rest hsub) m with
        | true => exact hstep_sub m hm h1
        | false =>
          rw [h1, Bool.false_xor] at hcoeff; simp only [Bool.and_eq_true] at hcoeff
          have hsup := ih (s + 1) hsub (Nat.xor_lt_two_pow hm hpow) hcoeff.2
          rw [isSubmaskB_iff_testBit] at hsup ⊢; intro i hi
          by_cases his : i = s
          · subst his; rw [testBit_rangeMask]; simp
          · have hx : (m ^^^ 2 ^ s).testBit i = true := by
              rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp [Ne.symm his, hi]
            have h2 := hsup i hx; rw [testBit_rangeMask] at h2 ⊢
            simp only [decide_eq_true_eq, List.length_cons] at h2 ⊢; omega

private theorem anfCoeff_chainOps_indep_head {n : Nat} (s : Nat) (ops : List Bool)
    (h : s + 1 + ops.length < n) (m : Nat) (hm : m < 2 ^ n)
    (hcoeff : anfCoeff n (evalChainOps (s + 1) ops h) m = true) :
    m.testBit s = false := by
  have hsup := anfCoeff_chainOps_support (s + 1) ops h hm hcoeff
  cases hms : m.testBit s with
  | false => rfl
  | true =>
    have hrm := (isSubmaskB_iff_testBit m (rangeMask (s + 1) ops.length)).mp hsup s hms
    rw [testBit_rangeMask] at hrm; simp at hrm; omega

/-- The unique top monomial `rangeMask s ops.length` (degree `ops.length + 1`) is ALWAYS present. -/
theorem anfCoeff_chainOps_top {n : Nat} (s : Nat) (ops : List Bool) (h : s + ops.length < n) :
    anfCoeff n (evalChainOps s ops h) (rangeMask s ops.length) = true := by
  induction ops generalizing s with
  | nil =>
    have hlt : 2 ^ s < 2 ^ n := Nat.pow_lt_pow_right (by omega) (by simpa using h)
    rw [show evalChainOps s [] h = fun x => x ⟨s, by simpa using h⟩ from rfl,
        show rangeMask s ([] : List Bool).length = 2 ^ s from rfl,
        anfCoeff_var ⟨s, by simpa using h⟩ hlt]; simp
  | cons op rest ih =>
    have hsub : s + 1 + rest.length < n := by simp at h; omega
    have hrm_lt : rangeMask s (rest.length + 1) < 2 ^ n := rangeMask_lt_two_pow (by simp at h; omega)
    have hbit : (rangeMask s (rest.length + 1)).testBit s = true := by rw [testBit_rangeMask]; simp
    have hxor : rangeMask s (rest.length + 1) ^^^ 2 ^ s = rangeMask (s + 1) rest.length := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_xor, testBit_rangeMask, Nat.testBit_two_pow, testBit_rangeMask]
      by_cases h1 : s = i
      · subst h1; simp [show ¬(s + 1 ≤ s) by omega]
      · have hiff : (s ≤ i ∧ i ≤ s + (rest.length + 1)) ↔ (s + 1 ≤ i ∧ i ≤ s + 1 + rest.length) := by omega
        simp [h1, hiff]
    cases op with
    | true =>
      have hfn : evalChainOps s (true :: rest) h =
          fun x => x ⟨s, by simp at h; omega⟩ && evalChainOps (s + 1) rest hsub x := rfl
      rw [List.length_cons, hfn,
          anfCoeff_var_and_of_indep ⟨s, by simp at h; omega⟩ _ (anfCoeff_chainOps_indep_head s rest hsub) hrm_lt,
          hbit, hxor, Bool.true_and]
      exact ih (s + 1) hsub
    | false =>
      have hfn : evalChainOps s (false :: rest) h =
          fun x => x ⟨s, by simp at h; omega⟩ || evalChainOps (s + 1) rest hsub x := rfl
      have hne : rangeMask s (rest.length + 1) ≠ 2 ^ s := fun heq => by
        have h1 := congrArg (fun z => z.testBit (s + 1)) heq
        rw [testBit_rangeMask, Nat.testBit_two_pow] at h1
        simp at h1
      have hzero : anfCoeff n (evalChainOps (s + 1) rest hsub) (rangeMask s (rest.length + 1)) = false := by
        cases hc : anfCoeff n (evalChainOps (s + 1) rest hsub) (rangeMask s (rest.length + 1)) with
        | false => rfl
        | true =>
          have hbad := anfCoeff_chainOps_indep_head s rest hsub _ hrm_lt hc
          rw [hbit] at hbad; cases hbad
      rw [List.length_cons, hfn,
          anfCoeff_var_or_of_indep ⟨s, by simp at h; omega⟩ _ (anfCoeff_chainOps_indep_head s rest hsub) hrm_lt,
          hbit, hxor, hzero]
      simp [hne, ih (s + 1) hsub]

/-- Exact degree-`ℓ` omission identity: dropping variable `s + k` (`k < ops.length`) from the
top monomial gives ANF coefficient `!(ops[k])` (`true` iff operator `k` is `∨`). -/
theorem anfCoeff_chainOps_dropOne {n : Nat} (s : Nat) (ops : List Bool)
    (h : s + ops.length < n) (k : Nat) (hk : k < ops.length) :
    anfCoeff n (evalChainOps s ops h) (rangeMask s ops.length ^^^ 2 ^ (s + k)) = !(ops[k]) := by
  induction ops generalizing s k with
  | nil => simp at hk
  | cons op rest ih =>
    have hsub : s + 1 + rest.length < n := by simp at h; omega
    have hrm_lt : rangeMask s (rest.length + 1) < 2 ^ n := rangeMask_lt_two_pow (by simp at h; omega)
    have hpowk : 2 ^ (s + k) < 2 ^ n :=
      Nat.pow_lt_pow_right (by omega) (by simp only [List.length_cons] at h hk; omega)
    have hm_lt : (rangeMask s (rest.length + 1) ^^^ 2 ^ (s + k)) < 2 ^ n :=
      Nat.xor_lt_two_pow hrm_lt hpowk
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero, List.length_cons] at hm_lt ⊢
      have hbit : (rangeMask s (rest.length + 1) ^^^ 2 ^ s).testBit s = false := by
        rw [Nat.testBit_xor, testBit_rangeMask, Nat.testBit_two_pow]; simp
      have hne : (rangeMask s (rest.length + 1) ^^^ 2 ^ s) ≠ 2 ^ s := fun heq => by
        have h1 := congrArg (fun z => z.testBit s) heq
        rw [hbit, Nat.testBit_two_pow] at h1; simp at h1
      have htop_eq : rangeMask s (rest.length + 1) ^^^ 2 ^ s = rangeMask (s + 1) rest.length := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_xor, testBit_rangeMask, Nat.testBit_two_pow, testBit_rangeMask]
        by_cases h1 : s = i
        · subst h1; simp [show ¬(s + 1 ≤ s) by omega]
        · have hiff : (s ≤ i ∧ i ≤ s + (rest.length + 1)) ↔ (s + 1 ≤ i ∧ i ≤ s + 1 + rest.length) := by omega
          simp [h1, hiff]
      cases op with
      | true =>
        have hfn : evalChainOps s (true :: rest) h =
            fun x => x ⟨s, by simp at h; omega⟩ && evalChainOps (s + 1) rest hsub x := rfl
        rw [hfn, anfCoeff_var_and_of_indep ⟨s, by simp at h; omega⟩ _ (anfCoeff_chainOps_indep_head s rest hsub) hm_lt,
            hbit]; rfl
      | false =>
        have hfn : evalChainOps s (false :: rest) h =
            fun x => x ⟨s, by simp at h; omega⟩ || evalChainOps (s + 1) rest hsub x := rfl
        rw [hfn, anfCoeff_var_or_of_indep ⟨s, by simp at h; omega⟩ _ (anfCoeff_chainOps_indep_head s rest hsub) hm_lt,
            hbit, htop_eq, anfCoeff_chainOps_top (s + 1) rest hsub]
        rw [htop_eq] at hne
        simp [hne]
    | succ k' =>
      simp only [List.getElem_cons_succ, List.length_cons]
      have hk' : k' < rest.length := by simp at hk; omega
      have hbit : (rangeMask s (rest.length + 1) ^^^ 2 ^ (s + (k' + 1))).testBit s = true := by
        rw [Nat.testBit_xor, testBit_rangeMask, Nat.testBit_two_pow]; simp
      have hxor_eq : (rangeMask s (rest.length + 1) ^^^ 2 ^ (s + (k' + 1))) ^^^ 2 ^ s =
          rangeMask (s + 1) rest.length ^^^ 2 ^ (s + 1 + k') := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
            testBit_rangeMask, testBit_rangeMask, Nat.testBit_two_pow, Nat.testBit_two_pow,
            Nat.testBit_two_pow]
        have hidx : s + (k' + 1) = s + 1 + k' := by omega
        rw [hidx]
        by_cases h1 : s = i
        · subst h1; simp [show ¬(s + 1 ≤ s) by omega, show s + 1 + k' ≠ s by omega]
        · have hiff : (s ≤ i ∧ i ≤ s + (rest.length + 1)) ↔ (s + 1 ≤ i ∧ i ≤ s + 1 + rest.length) := by omega
          simp [h1, hiff]
      cases op with
      | true =>
        have hfn : evalChainOps s (true :: rest) h =
            fun x => x ⟨s, by simp at h; omega⟩ && evalChainOps (s + 1) rest hsub x := rfl
        rw [hfn, anfCoeff_var_and_of_indep ⟨s, by simp at h; omega⟩ _ (anfCoeff_chainOps_indep_head s rest hsub) hm_lt,
            hbit, hxor_eq, Bool.true_and]
        exact ih (s + 1) hsub k' hk'
      | false =>
        have hfn : evalChainOps s (false :: rest) h =
            fun x => x ⟨s, by simp at h; omega⟩ || evalChainOps (s + 1) rest hsub x := rfl
        have hne : (rangeMask s (rest.length + 1) ^^^ 2 ^ (s + (k' + 1))) ≠ 2 ^ s := fun heq => by
          have h1 := congrArg (fun z => z.testBit (s + (rest.length + 1))) heq
          rw [Nat.testBit_xor, testBit_rangeMask, Nat.testBit_two_pow, Nat.testBit_two_pow] at h1
          simp at h1; omega
        have hzero : anfCoeff n (evalChainOps (s + 1) rest hsub)
            (rangeMask s (rest.length + 1) ^^^ 2 ^ (s + (k' + 1))) = false := by
          cases hc : anfCoeff n (evalChainOps (s + 1) rest hsub)
              (rangeMask s (rest.length + 1) ^^^ 2 ^ (s + (k' + 1))) with
          | false => rfl
          | true =>
            have hbad := anfCoeff_chainOps_indep_head s rest hsub _ hm_lt hc
            rw [hbit] at hbad; cases hbad
        rw [hfn, anfCoeff_var_or_of_indep ⟨s, by simp at h; omega⟩ _ (anfCoeff_chainOps_indep_head s rest hsub) hm_lt,
            hbit, hxor_eq, hzero]
        simp [hne, ih (s + 1) hsub k' hk']

/-- Lemma 2 (algebraic degree): every AND/OR chain `c` satisfies `deg(c) = ℓ(c) + 1`. -/
theorem anfDeg_chain_eq {n : Nat} (c : AndOrChain n) : anfDeg n c.eval = c.length + 1 := by
  apply Nat.le_antisymm
  · rw [anfDeg_le_iff]; intro m hm hcoeff
    have hsup := anfCoeff_chainOps_support c.start c.ops c.bound hm hcoeff
    calc popcount n m ≤ popcount n (rangeMask c.start c.ops.length) := popcount_le_of_submask hsup
      _ = c.length + 1 := popcount_rangeMask c.bound
  · have hlt := rangeMask_lt_two_pow c.bound
    have hle := popcount_le_anfDeg hlt (anfCoeff_chainOps_top c.start c.ops c.bound)
    rw [popcount_rangeMask c.bound] at hle; exact hle

/-- Lemma 2 (multiplicative complexity): every AND/OR chain `c` satisfies `c_∧(c) = ℓ(c)`. -/
theorem multComp_chain_eq {n : Nat} (c : AndOrChain n) : multComp c.eval = c.length := by
  apply multComp_eq_of_bounds
  · exact ⟨c.toXorAndDAG, funext c.eval_toXorAndDAG, by rw [c.andCount_toXorAndDAG]; exact Nat.le_refl _⟩
  · intro d hd
    have h1 := anfDeg_sub_one_le_andCount d
    rw [hd, anfDeg_chain_eq] at h1
    omega

/-! ## Section 3: MSB-First Integers, Trailing Zeros, Lemma 3, and Corollary 1 -/

/-- MSB-first unsigned integer value of the `len` bits starting at index `s` in `x : Fin n → Bool`. -/
def valOfBitsRange {n : Nat} (s : Nat) : (len : Nat) → s + len ≤ n → (Fin n → Bool) → Nat
  | 0, _, _ => 0
  | l + 1, h, x => (if x ⟨s, by omega⟩ then 2 ^ l else 0) + valOfBitsRange (s + 1) l (by omega) x

/-- MSB-first unsigned `n`-bit integer `(x_0 x_1 ⋯ x_{n-1})_2` decoded from `x : Fin n → Bool`. -/
def valOfBits {n : Nat} (x : Fin n → Bool) : Nat :=
  valOfBitsRange 0 n (by omega) x

/-- `valOfBitsRange s len h x < 2 ^ len`. -/
theorem valOfBitsRange_lt {n : Nat} (s len : Nat) (h : s + len ≤ n) (x : Fin n → Bool) :
    valOfBitsRange s len h x < 2 ^ len := by
  induction len generalizing s with
  | zero => simp [valOfBitsRange]
  | succ l ih =>
    simp only [valOfBitsRange]
    have hlt := ih (s + 1) (by omega)
    have hpow : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [Nat.pow_succ, Nat.mul_two]
    cases x ⟨s, by omega⟩ <;> simp <;> omega

/-- `valOfBits x < 2 ^ n`. -/
theorem valOfBits_lt {n : Nat} (x : Fin n → Bool) : valOfBits x < 2 ^ n :=
  valOfBitsRange_lt 0 n (by omega) x

private theorem valOfBitsRange_congr_idx {n s1 s2 l1 l2 : Nat}
    (h1 : s1 + l1 ≤ n) (h2 : s2 + l2 ≤ n) (hs : s1 = s2) (hl : l1 = l2) (x : Fin n → Bool) :
    valOfBitsRange s1 l1 h1 x = valOfBitsRange s2 l2 h2 x := by
  subst hs; subst hl; rfl

/-- Splitting `valOfBitsRange` across `a + b` bits into high `a` bits and low `b` bits. -/
theorem valOfBitsRange_add {n : Nat} (s a b : Nat) (h : s + (a + b) ≤ n) (x : Fin n → Bool) :
    valOfBitsRange s (a + b) h x =
      valOfBitsRange s a (by omega) x * 2 ^ b + valOfBitsRange (s + a) b (by omega) x := by
  induction a generalizing s with
  | zero => simp [valOfBitsRange]
  | succ a ih =>
    have heq : valOfBitsRange s (a + 1 + b) h x =
        (if x ⟨s, by omega⟩ then 2 ^ (a + b) else 0) +
          valOfBitsRange (s + 1) (a + b) (by omega) x :=
      valOfBitsRange_congr_idx (l2 := (a + b) + 1) h (by omega) rfl (by omega) x
    rw [heq, ih (s + 1) (by omega)]
    simp only [valOfBitsRange, Nat.add_mul, Nat.pow_add]
    rw [valOfBitsRange_congr_idx (s1 := s + 1 + a) (s2 := s + (a + 1)) (by omega) (by omega) (by omega) rfl x]
    cases x ⟨s, by omega⟩ <;> simp <;> omega

/-- Dividing `valOfBits x` by `2 ^ j` (`j ≤ n`) extracts the top `n - j` MSBs. -/
theorem valOfBits_div_two_pow {n j : Nat} (hj : j ≤ n) (x : Fin n → Bool) :
    valOfBits x / 2 ^ j = valOfBitsRange 0 (n - j) (by omega) x := by
  unfold valOfBits
  have heq : valOfBitsRange 0 n (by omega) x =
      valOfBitsRange 0 (n - j) (by omega) x * 2 ^ j +
        valOfBitsRange (n - j) j (by omega) x := by
    have h1 := valOfBitsRange_add 0 (n - j) j (by omega) x
    simp only [Nat.zero_add] at h1
    exact (valOfBitsRange_congr_idx (by omega) (by omega) rfl (by omega) x).trans h1
  rw [heq, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos j),
      Nat.div_eq_of_lt (valOfBitsRange_lt (n - j) j (by omega) x), Nat.add_zero]

/-- MSB-first bit `i` of an `n`-bit constant `a` (`i = 0` is bit `n - 1`, `i = n - 1` is bit `0`). -/
def msbBit (n a i : Nat) : Bool := a.testBit (n - 1 - i)

/-- MSB-first `n`-bit assignment encoding an integer `a`. -/
def bitsOfNat (n a : Nat) : Fin n → Bool := fun i => msbBit n a i.val

/-- Decoding `bitsOfNat n a` recovers `a` for every `a < 2 ^ n`. -/
theorem valOfBits_bitsOfNat {n a : Nat} (ha : a < 2 ^ n) : valOfBits (bitsOfNat n a) = a := by
  have hgen : ∀ (s len m : Nat) (h : s + len ≤ n), s + len = n → m < 2 ^ len →
      valOfBitsRange s len h (bitsOfNat n m) = m := by
    intro s len; induction len generalizing s with
    | zero => intro m _ _ hm; simp [valOfBitsRange]; omega
    | succ l ih =>
      intro m h hsn hm
      have hidx : n - 1 - s = l := by omega
      simp only [valOfBitsRange, bitsOfNat, msbBit, hidx]
      have hmod : m % 2 ^ l < 2 ^ l := Nat.mod_lt m (Nat.two_pow_pos l)
      have htail : valOfBitsRange (s + 1) l (by omega) (bitsOfNat n m) =
          valOfBitsRange (s + 1) l (by omega) (bitsOfNat n (m % 2 ^ l)) := by
        have hcongr : ∀ (t k : Nat) (ht : t + k ≤ n) (h1 h2 : Fin n → Bool),
            (∀ j (hj : j < k), h1 ⟨t + j, by omega⟩ = h2 ⟨t + j, by omega⟩) →
            valOfBitsRange t k ht h1 = valOfBitsRange t k ht h2 := by
          intro t k; induction k generalizing t with
          | zero => intro _ _ _ _; rfl
          | succ k ihk =>
            intro ht h1 h2 hagree
            simp only [valOfBitsRange]
            have h0 := hagree 0 (Nat.zero_lt_succ k)
            simp only [Nat.add_zero] at h0
            rw [h0, ihk (t + 1) (by omega) h1 h2 (fun j hj => by
              have := hagree (j + 1) (by omega)
              have hidx2 : t + (j + 1) = t + 1 + j := by omega
              simpa [hidx2] using this)]
        apply hcongr; intro j hj; simp only [bitsOfNat, msbBit, testBit_mod_two_pow_eq]
        have hlt : n - 1 - (s + 1 + j) < l := by omega
        simp [hlt]
      rw [htail, ih (s + 1) (m % 2 ^ l) (by omega) (by omega) hmod]
      have hdiv : m / 2 ^ l = if m.testBit l then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hq : m / 2 ^ l < 2 := by
          have hpow : 2 ^ (l + 1) = 2 ^ l * 2 := Nat.pow_succ 2 l
          exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l)).mpr (by rw [Nat.mul_comm, ← hpow]; exact hm)
        match hqv : m / 2 ^ l with
        | 0 => simp
        | 1 => simp
        | k + 2 => exfalso; rw [hqv] at hq; omega
      have hdm := Nat.div_add_mod m (2 ^ l)
      rw [hdiv] at hdm
      cases hb : m.testBit l <;> simp [hb] at hdm ⊢ <;> omega
  exact hgen 0 n a (by omega) (by omega) ha

/-- Boolean threshold comparison function `[a ≤ x]` on `n`-bit unsigned inputs `x`. -/
def geConstFn (n a : Nat) (x : Fin n → Bool) : Bool := decide (a ≤ valOfBits x)

/-- Number of trailing zeros `j_a ≤ n` of `a` (Footnote 1): largest `j ≤ n` with `2^j ∣ a`. -/
def trailingZeros : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => if a % 2 = 0 then 1 + trailingZeros n (a / 2) else 0

/-- `trailingZeros n 0 = n` (Footnote 1 convention `j_0 = n`). -/
@[simp] theorem trailingZeros_zero (n : Nat) : trailingZeros n 0 = n := by
  induction n with | zero => rfl | succ n ih => simp [trailingZeros, ih]; omega

/-- `trailingZeros n a ≤ n`. -/
theorem trailingZeros_le (n a : Nat) : trailingZeros n a ≤ n := by
  induction n generalizing a with
  | zero => simp [trailingZeros]
  | succ n ih =>
    simp only [trailingZeros]
    by_cases h : a % 2 = 0
    · simp only [h, ite_true]; have := ih (a / 2); omega
    · simp [h]

/-- `2 ^ (trailingZeros n a)` always divides `a`. -/
theorem two_pow_trailingZeros_dvd (n a : Nat) : 2 ^ trailingZeros n a ∣ a := by
  induction n generalizing a with
  | zero => simp [trailingZeros]
  | succ n ih =>
    simp only [trailingZeros]
    by_cases h : a % 2 = 0
    · simp only [h, ite_true]
      rcases ih (a / 2) with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hpow : 2 ^ (1 + trailingZeros n (a / 2)) = 2 * 2 ^ trailingZeros n (a / 2) := by
        rw [Nat.pow_add, Nat.pow_one]
      rw [hpow, Nat.mul_assoc, ← hk]; omega
    · simp [h]

/-- Maximality of `trailingZeros` (Footnote 1): if `j ≤ n` and `2 ^ j ∣ a`, then `j ≤ trailingZeros n a`. -/
theorem trailingZeros_maximal {n a j : Nat} (hj : j ≤ n) (hdvd : 2 ^ j ∣ a) :
    j ≤ trailingZeros n a := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => exact Nat.zero_le _
    | succ j' =>
      rcases hdvd with ⟨k, hk⟩
      have ha2 : a = 2 * (2 ^ j' * k) := by rw [hk, Nat.pow_succ]; rw [Nat.mul_assoc, Nat.mul_left_comm]
      have heven : a % 2 = 0 := by rw [ha2]; omega
      simp only [trailingZeros, heven, ite_true]
      have hdvd' : 2 ^ j' ∣ a / 2 := ⟨k, by rw [ha2, Nat.mul_div_cancel_left _ (by omega)]⟩
      have := ih (by omega) hdvd'; omega

/-- For `0 < a < 2 ^ n`, `trailingZeros n a < n` and `a / 2 ^ (trailingZeros n a)` is odd. -/
theorem trailingZeros_spec_of_pos_lt {n a : Nat} (ha0 : 0 < a) (halt : a < 2 ^ n) :
    trailingZeros n a < n ∧ (a / 2 ^ trailingZeros n a) % 2 = 1 := by
  have hlt : trailingZeros n a < n := by
    have hle := trailingZeros_le n a
    by_cases heq : trailingZeros n a = n
    · rcases two_pow_trailingZeros_dvd n a with ⟨k, hk⟩
      rw [heq] at hk
      cases k with
      | zero => omega
      | succ k' => have : 2 ^ n ≤ 2 ^ n * (k' + 1) := Nat.le_mul_of_pos_right _ (by omega); omega
    · omega
  refine ⟨hlt, ?_⟩
  let j := trailingZeros n a
  rcases two_pow_trailingZeros_dvd n a with ⟨k, hk⟩
  have hk' : a = 2 ^ j * k := hk
  have hq : a / 2 ^ j = k := by rw [hk', Nat.mul_div_cancel_left k (Nat.two_pow_pos j)]
  change (a / 2 ^ j) % 2 = 1
  rw [hq]
  by_cases hpar : k % 2 = 0
  · exfalso
    have hk2 : k = 2 * (k / 2) := by omega
    have hdvd1 : 2 ^ (j + 1) ∣ a := ⟨k / 2, by
      calc a = 2 ^ j * k := hk'
        _ = 2 ^ j * (2 * (k / 2)) := congrArg (2 ^ j * ·) hk2
        _ = 2 ^ (j + 1) * (k / 2) := by rw [Nat.pow_succ, Nat.mul_assoc]⟩
    have hmax := trailingZeros_maximal (by omega : j + 1 ≤ n) hdvd1
    change j + 1 ≤ j at hmax; omega
  · omega

/-- Underflow guard: if `a < b < 2 ^ n` and `trailingZeros n a = trailingZeros n b`, then
`trailingZeros n a + 2 ≤ n` (ensuring `n - j_a - 2` never underflows in `Nat`). -/
theorem trailingZeros_eq_add_two_le {n a b : Nat} (hab : a < b) (hb : b < 2 ^ n)
    (heq : trailingZeros n a = trailingZeros n b) :
    trailingZeros n a + 2 ≤ n := by
  have hb0 : 0 < b := by omega
  have hjb_lt : trailingZeros n b < n := (trailingZeros_spec_of_pos_lt hb0 hb).1
  have hja_lt : trailingZeros n a < n := by omega
  have ha0 : 0 < a := by
    cases a with
    | zero => rw [trailingZeros_zero] at hja_lt; omega
    | succ _ => exact Nat.zero_lt_succ _
  by_cases htop : trailingZeros n a + 1 = n
  · exfalso
    rcases two_pow_trailingZeros_dvd n a with ⟨ka, hka⟩
    rcases two_pow_trailingZeros_dvd n b with ⟨kb, hkb⟩
    rw [← heq] at hkb
    have hpow2 : 2 ^ n = 2 ^ trailingZeros n a * 2 := by
      calc 2 ^ n = 2 ^ (trailingZeros n a + 1) := congrArg (2 ^ ·) htop.symm
        _ = 2 ^ trailingZeros n a * 2 := Nat.pow_succ _ _
    have hka_lt : ka < 2 := by
      have : 2 ^ trailingZeros n a * ka < 2 ^ trailingZeros n a * 2 := by omega
      exact (Nat.mul_lt_mul_left (Nat.two_pow_pos _)).mp this
    have hkb_lt : kb < 2 := by
      have : 2 ^ trailingZeros n a * kb < 2 ^ trailingZeros n a * 2 := by omega
      exact (Nat.mul_lt_mul_left (Nat.two_pow_pos _)).mp this
    have hka_pos : 0 < ka := by cases ka with | zero => omega | succ _ => omega
    have hkb_pos : 0 < kb := by cases kb with | zero => omega | succ _ => omega
    have hkeq : ka = 1 ∧ kb = 1 := by omega
    rw [hkeq.1] at hka; rw [hkeq.2] at hkb; omega
  · omega

/-- Listing 1 subchain generator: builds the AND/OR chain for bits `lo, ..., hi` of `a`. -/
def comparisonSubchain (n a lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi < n) : AndOrChain n :=
  ⟨lo, (List.range (hi - lo)).map (fun k => msbBit n a (lo + k)), by simp; omega⟩

/-- Full comparison AND/OR chain for `0 < a < 2 ^ n`, spanning MSB bits `0 .. n - 1 - j_a`. -/
def comparisonChain (n a : Nat) (ha0 : 0 < a) (halt : a < 2 ^ n) : AndOrChain n :=
  have hj : trailingZeros n a < n := (trailingZeros_spec_of_pos_lt ha0 halt).1
  comparisonSubchain n a 0 (n - 1 - trailingZeros n a) (Nat.zero_le _) (by omega)

/-- Exact length of `comparisonChain n a` is `n - trailingZeros n a - 1`. -/
theorem length_comparisonChain {n a : Nat} (ha0 : 0 < a) (halt : a < 2 ^ n) :
    (comparisonChain n a ha0 halt).length = n - trailingZeros n a - 1 := by
  simp [comparisonChain, comparisonSubchain, AndOrChain.length]; omega

/-- Operator list of `comparisonSubchain` matches `msbBit n a (lo + k)`. -/
theorem getElem_comparisonSubchain {n a lo hi k : Nat} (hlo : lo ≤ hi) (hhi : hi < n)
    (hk : k < (comparisonSubchain n a lo hi hlo hhi).ops.length) :
    (comparisonSubchain n a lo hi hlo hhi).ops[k] = msbBit n a (lo + k) := by
  simp [comparisonSubchain]

private theorem evalChainOps_range_odd {n : Nat} (s len c : Nat) (hs : s + len ≤ n)
    (hlen : 0 < len) (hc_lt : c < 2 ^ len) (hc_odd : c % 2 = 1) (x : Fin n → Bool) :
    evalChainOps s ((List.range (len - 1)).map (fun k => c.testBit (len - 1 - k))) (by simp; omega) x =
      decide (c ≤ valOfBitsRange s len hs x) := by
  induction len generalizing s c with
  | zero => omega
  | succ l ih =>
    cases l with
    | zero =>
      have hc1 : c = 1 := by omega
      subst hc1
      simp only [Nat.sub_self, List.range_zero, List.map_nil, evalChainOps, valOfBitsRange,
        Nat.pow_zero, Nat.add_zero]
      cases x ⟨s, by omega⟩ <;> rfl
    | succ l' =>
      have hcons : (List.range (l' + 1)).map (fun k => c.testBit (l' + 1 - k)) =
          c.testBit (l' + 1) ::
            (List.range l').map (fun k => (c % 2 ^ (l' + 1)).testBit (l' - k)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.sub_zero, List.cons.injEq, true_and]
        apply List.map_congr_left; intro k hk
        rw [List.mem_range] at hk
        simp only [Function.comp_apply, testBit_mod_two_pow_eq]
        have h1 : l' + 1 - (k + 1) = l' - k := by omega
        have h2 : l' - k < l' + 1 := by omega
        simp [h1, h2]
      have heval_eq : ∀ (ops1 ops2 : List Bool) (h1 : s + ops1.length < n) (h2 : s + ops2.length < n),
          ops1 = ops2 → evalChainOps s ops1 h1 x = evalChainOps s ops2 h2 x := by
        intro ops1 ops2 _ _ heq; subst heq; rfl
      simp only [Nat.add_sub_cancel]
      rw [heval_eq _ _ _ (by rw [← hcons]; simp; omega) hcons]
      have hmod_lt : c % 2 ^ (l' + 1) < 2 ^ (l' + 1) := Nat.mod_lt c (Nat.two_pow_pos _)
      have hmod_odd : (c % 2 ^ (l' + 1)) % 2 = 1 := by
        have hpow : 2 ^ (l' + 1) = 2 * 2 ^ l' := by rw [Nat.pow_succ, Nat.mul_comm]
        have hdm : 2 * (2 ^ l' * (c / 2 ^ (l' + 1))) + c % 2 ^ (l' + 1) = c := by
          rw [← Nat.mul_assoc, ← hpow]; exact Nat.div_add_mod c (2 ^ (l' + 1))
        omega
      have hih := ih (s + 1) (c % 2 ^ (l' + 1)) (by omega) (Nat.zero_lt_succ l') hmod_lt hmod_odd
      simp only [Nat.add_sub_cancel] at hih
      change applyBoolOp (c.testBit (l' + 1)) (x ⟨s, by omega⟩)
          (evalChainOps (s + 1) _ _ x) =
          decide (c ≤ (if x ⟨s, by omega⟩ then 2 ^ (l' + 1) else 0) +
            valOfBitsRange (s + 1) (l' + 1) (by omega) x)
      rw [hih]; unfold applyBoolOp
      have hrem_lt : valOfBitsRange (s + 1) (l' + 1) (by omega) x < 2 ^ (l' + 1) :=
        valOfBitsRange_lt (s + 1) (l' + 1) (by omega) x
      have hq : c / 2 ^ (l' + 1) < 2 := by
        have hpow : 2 ^ (l' + 2) = 2 ^ (l' + 1) * 2 := Nat.pow_succ 2 (l' + 1)
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [Nat.mul_comm, ← hpow]; exact hc_lt)
      have hdm := Nat.div_add_mod c (2 ^ (l' + 1))
      cases hbit : c.testBit (l' + 1) with
      | false =>
        have hq0 : c / 2 ^ (l' + 1) = 0 := by
          rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
          have hne : (c / 2 ^ (l' + 1)) % 2 ≠ 1 := by simpa using hbit
          match hqv : c / 2 ^ (l' + 1) with
          | 0 => rfl
          | 1 => rw [hqv] at hne; exact absurd rfl hne
          | k + 2 => exfalso; rw [hqv] at hq; omega
        have hc_eq : c = c % 2 ^ (l' + 1) := by
          rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm.symm
        rw [← hc_eq]
        cases x ⟨s, by omega⟩ with
        | false => simp
        | true =>
          simp only [ite_true, Bool.true_or]
          have hle : c ≤ 2 ^ (l' + 1) + valOfBitsRange (s + 1) (l' + 1) (by omega) x := by omega
          simp [hle]
      | true =>
        have hq1 : c / 2 ^ (l' + 1) = 1 := by
          rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
          have h1 : (c / 2 ^ (l' + 1)) % 2 = 1 := by simpa using hbit
          match hqv : c / 2 ^ (l' + 1) with
          | 0 => rw [hqv] at h1; cases h1
          | 1 => rfl
          | k + 2 => exfalso; rw [hqv] at hq; omega
        have hc_eq : c = 2 ^ (l' + 1) + c % 2 ^ (l' + 1) := by
          rw [hq1, Nat.mul_one] at hdm; exact hdm.symm
        cases x ⟨s, by omega⟩ with
        | false =>
          simp only [Bool.false_eq_true, ite_false, Nat.zero_add, Bool.false_and]
          have hnot : ¬ (c ≤ valOfBitsRange (s + 1) (l' + 1) (by omega) x) := by omega
          simp [hnot]
        | true =>
          simp only [ite_true, Bool.true_and]
          have hiff : (c % 2 ^ (l' + 1) ≤ valOfBitsRange (s + 1) (l' + 1) (by omega) x) ↔
              (c ≤ 2 ^ (l' + 1) + valOfBitsRange (s + 1) (l' + 1) (by omega) x) := by omega
          simp [hiff]

/-- Lemma 3: for odd `a < 2 ^ n` (`0 < n`), the AND/OR chain `comparisonSubchain n a 0 (n - 1)`
evaluates `[a ≤ x]` identically on all `n`-bit inputs `x`. -/
theorem eval_comparisonChain_odd {n a : Nat} (hn : 0 < n) (ha_lt : a < 2 ^ n) (ha_odd : a % 2 = 1)
    (x : Fin n → Bool) :
    (comparisonSubchain n a 0 (n - 1) (Nat.zero_le _) (by omega)).eval x = geConstFn n a x := by
  have heq : (comparisonSubchain n a 0 (n - 1) (Nat.zero_le _) (by omega)).ops =
      (List.range (n - 1)).map (fun k => a.testBit (n - 1 - k)) := by
    simp [comparisonSubchain, msbBit]
  have h1 := evalChainOps_range_odd (n := n) 0 n a (by omega) hn ha_lt ha_odd x
  have hcongr : ∀ (ops1 ops2 : List Bool) (h1 : 0 + ops1.length < n) (h2 : 0 + ops2.length < n),
      ops1 = ops2 → evalChainOps 0 ops1 h1 x = evalChainOps 0 ops2 h2 x := by
    intro _ _ _ _ h; subst h; rfl
  unfold AndOrChain.eval geConstFn valOfBits
  exact (hcongr _ _ _ _ heq).trans h1

/-- Corollary 1 (correctness): for `0 < a < 2 ^ n`, `comparisonChain n a` evaluates `[a ≤ x]`. -/
theorem eval_comparisonChain {n a : Nat} (ha0 : 0 < a) (halt : a < 2 ^ n) (x : Fin n → Bool) :
    (comparisonChain n a ha0 halt).eval x = geConstFn n a x := by
  have hspec := trailingZeros_spec_of_pos_lt ha0 halt
  let j := trailingZeros n a
  have hj_lt : j < n := hspec.1
  have hodd : (a / 2 ^ j) % 2 = 1 := hspec.2
  have hdiv_lt : a / 2 ^ j < 2 ^ (n - j) := by
    have hpow : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).mpr (by rw [Nat.mul_comm, ← hpow]; exact halt)
  have hops : (comparisonChain n a ha0 halt).ops =
      (List.range (n - j - 1)).map (fun k => (a / 2 ^ j).testBit (n - j - 1 - k)) := by
    simp only [comparisonChain, comparisonSubchain, Nat.sub_zero, Nat.zero_add, msbBit]
    rw [show n - 1 - trailingZeros n a = n - j - 1 by omega]
    apply List.map_congr_left; intro k hk
    rw [List.mem_range] at hk
    rw [Nat.testBit_div_two_pow]
    congr 1; omega
  have h1 := evalChainOps_range_odd (n := n) 0 (n - j) (a / 2 ^ j) (by omega) (by omega) hdiv_lt hodd x
  have hcongr : ∀ (ops1 ops2 : List Bool) (h1 : 0 + ops1.length < n) (h2 : 0 + ops2.length < n),
      ops1 = ops2 → evalChainOps 0 ops1 h1 x = evalChainOps 0 ops2 h2 x := by
    intro _ _ _ _ h; subst h; rfl
  have hchain : (comparisonChain n a ha0 halt).eval x =
      decide (a / 2 ^ j ≤ valOfBitsRange 0 (n - j) (by omega) x) :=
    (hcongr _ _ _ _ hops).trans h1
  rw [hchain, ← valOfBits_div_two_pow (by omega : j ≤ n) x]
  unfold geConstFn
  rcases two_pow_trailingZeros_dvd n a with ⟨q, hq⟩
  have ha_eq : a = 2 ^ j * q := hq
  have hdiv_eq : a / 2 ^ j = q := by rw [ha_eq, Nat.mul_div_cancel_left q (Nat.two_pow_pos j)]
  rw [hdiv_eq]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  constructor
  · intro hle
    have h1 := Nat.mul_le_mul_left (2 ^ j) hle
    have h2 := Nat.mul_div_le (valOfBits x) (2 ^ j)
    omega
  · intro hle
    rw [ha_eq] at hle
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr (by rw [Nat.mul_comm]; exact hle)

/-- Corollary 1 (algebraic degree): for `0 < a < 2 ^ n`, `deg([a ≤ x]) = n - j_a`. -/
theorem anfDeg_geConst_eq {n a : Nat} (ha0 : 0 < a) (halt : a < 2 ^ n) :
    anfDeg n (geConstFn n a) = n - trailingZeros n a := by
  have hfn : geConstFn n a = (comparisonChain n a ha0 halt).eval :=
    (funext (eval_comparisonChain ha0 halt)).symm
  rw [hfn, anfDeg_chain_eq, length_comparisonChain]
  have hj := (trailingZeros_spec_of_pos_lt ha0 halt).1; omega

/-- Corollary 1 (multiplicative complexity): for `0 < a < 2 ^ n`, `c_∧([a ≤ x]) = n - j_a - 1`. -/
theorem multComp_geConst_eq {n a : Nat} (ha0 : 0 < a) (halt : a < 2 ^ n) :
    multComp (geConstFn n a) = n - trailingZeros n a - 1 := by
  have hfn : geConstFn n a = (comparisonChain n a ha0 halt).eval :=
    (funext (eval_comparisonChain ha0 halt)).symm
  rw [hfn, multComp_chain_eq, length_comparisonChain]

/-- `Sergeev12.B0Form` bridge for comparators: `[a ≤ x]` admits a standard-basis `B_0` formula
of exact variable-leaf size `n - j_a`. -/
theorem hasB0FormulaSizeLe_geConst {n a : Nat} (ha0 : 0 < a) (halt : a < 2 ^ n) :
    HasB0FormulaSizeLe (geConstFn n a) (n - trailingZeros n a) := by
  refine ⟨(comparisonChain n a ha0 halt).toB0Form, ?_, ?_⟩
  · funext x; rw [AndOrChain.eval_toB0Form, eval_comparisonChain]
  · rw [AndOrChain.leafSize_toB0Form, length_comparisonChain]
    have hj := (trailingZeros_spec_of_pos_lt ha0 halt).1; omega

end PNP.HanerS22AndOrChainAndComparisonCore
