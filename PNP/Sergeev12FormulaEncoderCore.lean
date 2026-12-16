/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FMP82FullBasisFormulaCore

/-!
# Sergeev (2012) Formula Encoders, Standard-Basis `B_0` Formulas, and Exact CSA Gadgets

This module establishes the constructive Boolean-formula syntax, substitution algebra, and explicit
carry-save adder (`CSA`) gadgets for I. S. Sergeev, *Upper bounds for the formula size of the
majority function* (arXiv:1208.3874, 2012; *Russian Math.* 2014), with zero black boxes and zero
external axioms:

1. **Standard-Basis `B_0 = {∧, ∨, ¬}` Formulas (`Section 1`):**
   - Defines `B0Form n` with exact variable-leaf size `leafSize` (unary negation adds `0` leaf
     occurrences, conjunction/disjunction sum child sizes), per-variable `occCount`, exact
     `sum_occCount_eq_leafSize`, De Morgan duality `dual`, simultaneous formula substitution
     `B0Form.subst` and `B2Form.subst`, and exact leaf-preserving compilation `B0Form.toB2Form` into
     `PNP.FMP82FullBasisFormulaCore.B2Form n`.
2. **Full-Basis `B_2` Gadgets (`Section 2`):**
   - Explicit `MDFA` (`Eq. (1)`, Fig. 1) with repaired `(u_2 ⊕ v_2)` negation, exact `32`-input
     arithmetic identity `2(a + b) + c = x + u_1 + u_2 + v_1 + v_2`, exact `occCount` profile, and
     a formal counterexample refuting the omitted-overline variant (`mdfa_omitted_overline_refutation`).
   - Explicit main `B_2` CSA (`Fig. 2`, `Eq. (2)`) and explicit `(15, 6)`-CSA `b2CSA15to6`
     (4 chained `MDFA`s plus outer `FA_3`) matching the `6 × 15` leaf-occurrence matrix `m3Matrix`
     entry-for-entry and conserving exact weighted sum `63 == 63`.
3. **Standard-Basis `B_0` Gadgets (`Section 3`):**
   - Explicit `SFA_5` (`Eq. (4)`, Fig. 3) with exact `32`-input arithmetic identity and `Eq. (5)`
     leaf counts.
   - Explicit `SFA_7` and `SFA_7'` (`Eqs. (6)–(7)`, Fig. 4) with repaired `q_1^⊕` (removing the
     spurious outer overlines on the 3rd and 4th disjuncts), exact `128`-input verification, and
     explicit counterexample refuting the printed outer-overline form (`sfa7_spurious_overline_refutation`).
   - Explicit zero-black-box inline `(7, 3)`-CSA `top73B0` (`T_7^2`, `T_7^4`, `T_7^6`, plus
     `(wt_7 / 2) % 2 = s_1'' ⊕ s_2'' ⊕ maj(x_1, s_1^⊕, s_2^⊕)`) and complete `(17, 6)`-CSA
     `b0CSA17to6` matching the `6 × 17` leaf-occurrence matrix `m4Matrix` entry-for-entry and
     conserving exact weighted sum `17 == 17`.
4. **Full Adders, Prefix-Carry `ADD_2`, and Threshold Comparators (`Section 4`):**
   - Explicit `FA_3` (`3 → 2`), prefix-carry `ADD_2` bits, and constant threshold comparators over
     both `B_2` and `B_0` with exact linear-in-width leaf-size bounds.
-/

namespace PNP.Sergeev12FormulaEncoderCore

open PNP.FMP82FullBasisFormulaCore

/-! ## Section 1: Standard-Basis `B_0 = {∧, ∨, ¬}` Formulas and Substitution Algebra -/

/-- Build a finite function `Fin n → α` from a list with default fallback `d`. -/
def fnOfList {n : Nat} {α : Type} (d : α) (l : List α) : Fin n → α :=
  fun i => l.getD i.val d

private theorem finSum_indicator_mul {n : Nat} (j : Fin n) (f : Fin n → Nat) :
    finSum (fun i : Fin n => (if j = i then 1 else 0) * f i) = f j := by
  have heq : (fun i : Fin n => (if j = i then 1 else 0) * f i) =
      (fun i : Fin n => f j * (if i = j then 1 else 0)) := by
    funext i
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h; simp [h, h']
  rw [heq, finSum_mul_left, finSum_indicator, Nat.mul_one]

/-- A Boolean formula over the standard De Morgan basis `B_0 = {∧, ∨, ¬}` on `n` variables. -/
inductive B0Form (n : Nat) : Type
  | const (b : Bool) : B0Form n
  | var (i : Fin n) : B0Form n
  | not (f : B0Form n) : B0Form n
  | and (l r : B0Form n) : B0Form n
  | or (l r : B0Form n) : B0Form n
  deriving DecidableEq, Repr

namespace B0Form

/-- Evaluate a `B0Form n` on an assignment `x : Fin n → Bool`. -/
def eval {n : Nat} : B0Form n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .not f, x => !(eval f x)
  | .and l r, x => eval l x && eval r x
  | .or l r, x => eval l x || eval r x

/-- Variable-leaf size `L_{B0}(φ)`: counts variable occurrences (`not` adds `0` leaves). -/
def leafSize {n : Nat} : B0Form n → Nat
  | .const _ => 0
  | .var _ => 1
  | .not f => leafSize f
  | .and l r => leafSize l + leafSize r
  | .or l r => leafSize l + leafSize r

/-- Number of leaf occurrences of variable `i : Fin n` in `φ`. -/
def occCount {n : Nat} : B0Form n → Fin n → Nat
  | .const _, _ => 0
  | .var j, i => if j = i then 1 else 0
  | .not f, i => occCount f i
  | .and l r, i => occCount l i + occCount r i
  | .or l r, i => occCount l i + occCount r i

/-- Sum of `occCount` across all `n` variables equals `leafSize`. -/
theorem sum_occCount_eq_leafSize {n : Nat} (φ : B0Form n) :
    finSum (fun i => φ.occCount i) = φ.leafSize := by
  induction φ with
  | const _ => simp [occCount, leafSize]
  | var j =>
    simp only [occCount, leafSize]
    have heq : (fun i : Fin n => if j = i then 1 else 0) =
        (fun i : Fin n => if i = j then 1 else 0) := by
      funext i; by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h; simp [h, h']
    rw [heq, finSum_indicator]
  | not f ih => exact ih
  | and l r ihl ihr => simp only [occCount, leafSize, finSum_add, ihl, ihr]
  | or l r ihl ihr => simp only [occCount, leafSize, finSum_add, ihl, ihr]

/-- De Morgan dual of a `B0Form n`: swaps `const`, `and`, and `or`, preserving `not` and `var`. -/
def dual {n : Nat} : B0Form n → B0Form n
  | .const b => .const (!b)
  | .var i => .var i
  | .not f => .not (dual f)
  | .and l r => .or (dual l) (dual r)
  | .or l r => .and (dual l) (dual r)

/-- `dual` computes `!(φ.eval (fun i => !x i))`. -/
theorem eval_dual {n : Nat} (φ : B0Form n) (x : Fin n → Bool) :
    φ.dual.eval x = !(φ.eval (fun i => !x i)) := by
  induction φ with
  | const b => cases b <;> rfl
  | var i => simp [dual, eval]
  | not f ih => simp [dual, eval, ih]
  | and l r ihl ihr => simp [dual, eval, ihl, ihr, Bool.not_and]
  | or l r ihl ihr => simp [dual, eval, ihl, ihr, Bool.not_or]

/-- `dual` preserves `leafSize`. -/
theorem leafSize_dual {n : Nat} (φ : B0Form n) : φ.dual.leafSize = φ.leafSize := by
  induction φ with
  | const _ | var _ => rfl
  | not f ih => exact ih
  | and _ _ ihl ihr | or _ _ ihl ihr => simp only [dual, leafSize, ihl, ihr]

/-- `dual` preserves every variable's occurrence count. -/
theorem occCount_dual {n : Nat} (φ : B0Form n) (i : Fin n) :
    φ.dual.occCount i = φ.occCount i := by
  induction φ with
  | const _ | var _ => rfl
  | not f ih => exact ih
  | and _ _ ihl ihr | or _ _ ihl ihr => simp only [dual, occCount, ihl, ihr]

/-- Simultaneous substitution of `Fin n → B0Form m` into a `B0Form n`. -/
def subst {n m : Nat} : B0Form n → (Fin n → B0Form m) → B0Form m
  | .const b, _ => .const b
  | .var i, args => args i
  | .not f, args => .not (subst f args)
  | .and l r, args => .and (subst l args) (subst r args)
  | .or l r, args => .or (subst l args) (subst r args)

/-- `subst` commutes with Boolean evaluation. -/
theorem eval_subst {n m : Nat} (φ : B0Form n) (args : Fin n → B0Form m) (x : Fin m → Bool) :
    (φ.subst args).eval x = φ.eval (fun i => (args i).eval x) := by
  induction φ with
  | const _ | var _ => rfl
  | not f ih => simp [subst, eval, ih]
  | and _ _ ihl ihr | or _ _ ihl ihr => simp [subst, eval, ihl, ihr]

/-- Exact variable occurrence count after `B0Form.subst`. -/
theorem occCount_subst {n m : Nat} (φ : B0Form n) (args : Fin n → B0Form m) (k : Fin m) :
    (φ.subst args).occCount k = finSum (fun i => φ.occCount i * (args i).occCount k) := by
  induction φ with
  | const _ => simp [subst, occCount]
  | var j =>
    simp only [subst, occCount]
    exact (finSum_indicator_mul j (fun i => (args i).occCount k)).symm
  | not f ih => exact ih
  | and l r ihl ihr =>
    simp only [subst, occCount, ihl, ihr, ← finSum_add]
    exact finSum_congr fun i => (Nat.add_mul _ _ _).symm
  | or l r ihl ihr =>
    simp only [subst, occCount, ihl, ihr, ← finSum_add]
    exact finSum_congr fun i => (Nat.add_mul _ _ _).symm

/-- Exact leaf size after `B0Form.subst`. -/
theorem leafSize_subst {n m : Nat} (φ : B0Form n) (args : Fin n → B0Form m) :
    (φ.subst args).leafSize = finSum (fun i => φ.occCount i * (args i).leafSize) := by
  induction φ with
  | const _ => simp [subst, leafSize, occCount]
  | var j =>
    simp only [subst, occCount]
    exact (finSum_indicator_mul j (fun i => (args i).leafSize)).symm
  | not f ih => exact ih
  | and l r ihl ihr =>
    simp only [subst, leafSize, occCount, ihl, ihr, ← finSum_add]
    exact finSum_congr fun i => (Nat.add_mul _ _ _).symm
  | or l r ihl ihr =>
    simp only [subst, leafSize, occCount, ihl, ihr, ← finSum_add]
    exact finSum_congr fun i => (Nat.add_mul _ _ _).symm

/-- `leafSize` bound under coordinatewise size bounds on `args`. -/
theorem leafSize_subst_le {n m : Nat} (φ : B0Form n) (args : Fin n → B0Form m)
    {w : Fin n → Nat} (hw : ∀ i, (args i).leafSize ≤ w i) :
    (φ.subst args).leafSize ≤ finSum (fun i => φ.occCount i * w i) := by
  rw [leafSize_subst]
  exact finSum_le_finSum fun i => Nat.mul_le_mul_left _ (hw i)

/-- Compile a `B0Form n` into a `B2Form n` preserving both semantics and `leafSize`. -/
def toB2Form {n : Nat} : B0Form n → B2Form n
  | .const b => .const b
  | .var i => .var i
  | .not f => (toB2Form f).neg
  | .and l r => .gate (· && ·) (toB2Form l) (toB2Form r)
  | .or l r => .gate (· || ·) (toB2Form l) (toB2Form r)

/-- `toB2Form` preserves Boolean evaluation identically. -/
theorem eval_toB2Form {n : Nat} (φ : B0Form n) (x : Fin n → Bool) :
    φ.toB2Form.eval x = φ.eval x := by
  induction φ with
  | const _ | var _ => rfl
  | not f ih => simp [toB2Form, eval, B2Form.eval_neg, ih]
  | and l r ihl ihr => simp [toB2Form, eval, B2Form.eval, ihl, ihr]
  | or l r ihl ihr => simp [toB2Form, eval, B2Form.eval, ihl, ihr]

/-- `toB2Form` preserves `leafSize` identically. -/
theorem leafSize_toB2Form {n : Nat} (φ : B0Form n) : φ.toB2Form.leafSize = φ.leafSize := by
  induction φ with
  | const _ | var _ => rfl
  | not f ih => simp [toB2Form, leafSize, B2Form.leafSize_neg, ih]
  | and l r ihl ihr => simp [toB2Form, leafSize, B2Form.leafSize, ihl, ihr]
  | or l r ihl ihr => simp [toB2Form, leafSize, B2Form.leafSize, ihl, ihr]

end B0Form

/-- Predicate asserting that `f : (Fin n → Bool) → Bool` has a `B_0` formula of leaf size `≤ s`. -/
def HasB0FormulaSizeLe {n : Nat} (f : (Fin n → Bool) → Bool) (s : Nat) : Prop :=
  ∃ φ : B0Form n, φ.eval = f ∧ φ.leafSize ≤ s

/-- Every `B_0` formula size upper bound implies the same `B_2` formula size upper bound. -/
theorem hasB2FormulaSizeLe_of_b0 {n s : Nat} {f : (Fin n → Bool) → Bool}
    (h : HasB0FormulaSizeLe f s) : HasB2FormulaSizeLe f s := by
  rcases h with ⟨φ, hev, hsz⟩
  refine ⟨φ.toB2Form, ?_, ?_⟩
  · funext x; rw [B0Form.eval_toB2Form, hev]
  · rw [B0Form.leafSize_toB2Form]; exact hsz

/-- Simultaneous substitution of `Fin n → B2Form m` into a `B2Form n`. -/
def b2Subst {n m : Nat} : B2Form n → (Fin n → B2Form m) → B2Form m
  | .const b, _ => .const b
  | .var i, args => args i
  | .gate op l r, args => .gate op (b2Subst l args) (b2Subst r args)

/-- `b2Subst` commutes with Boolean evaluation. -/
theorem eval_b2Subst {n m : Nat} (φ : B2Form n) (args : Fin n → B2Form m) (x : Fin m → Bool) :
    (b2Subst φ args).eval x = φ.eval (fun i => (args i).eval x) := by
  induction φ with
  | const _ | var _ => rfl
  | gate _ _ _ ihl ihr => simp [b2Subst, B2Form.eval, ihl, ihr]

/-- Exact variable occurrence count after `b2Subst`. -/
theorem occCount_b2Subst {n m : Nat} (φ : B2Form n) (args : Fin n → B2Form m) (k : Fin m) :
    (b2Subst φ args).occCount k = finSum (fun i => φ.occCount i * (args i).occCount k) := by
  induction φ with
  | const _ => simp [b2Subst, B2Form.occCount]
  | var j =>
    simp only [b2Subst, B2Form.occCount]
    exact (finSum_indicator_mul j (fun i => (args i).occCount k)).symm
  | gate _ l r ihl ihr =>
    simp only [b2Subst, B2Form.occCount, ihl, ihr, ← finSum_add]
    exact finSum_congr fun i => (Nat.add_mul _ _ _).symm

/-- Exact leaf size after `b2Subst`. -/
theorem leafSize_b2Subst {n m : Nat} (φ : B2Form n) (args : Fin n → B2Form m) :
    (b2Subst φ args).leafSize = finSum (fun i => φ.occCount i * (args i).leafSize) := by
  induction φ with
  | const _ => simp [b2Subst, B2Form.leafSize, B2Form.occCount]
  | var j =>
    simp only [b2Subst, B2Form.occCount]
    exact (finSum_indicator_mul j (fun i => (args i).leafSize)).symm
  | gate _ l r ihl ihr =>
    simp only [b2Subst, B2Form.leafSize, B2Form.occCount, ihl, ihr, ← finSum_add]
    exact finSum_congr fun i => (Nat.add_mul _ _ _).symm

/-- `leafSize` bound for `b2Subst` under coordinatewise size bounds on `args`. -/
theorem leafSize_b2Subst_le {n m : Nat} (φ : B2Form n) (args : Fin n → B2Form m)
    {w : Fin n → Nat} (hw : ∀ i, (args i).leafSize ≤ w i) :
    (b2Subst φ args).leafSize ≤ finSum (fun i => φ.occCount i * w i) := by
  rw [leafSize_b2Subst]
  exact finSum_le_finSum fun i => Nat.mul_le_mul_left _ (hw i)

/-- Standard-basis XOR gadget `(a ∧ ¬b) ∨ (¬a ∧ b)` over `B_0`. -/
def b0Xor {n : Nat} (a b : B0Form n) : B0Form n :=
  .or (.and a (.not b)) (.and (.not a) b)

/-- `b0Xor` evaluates to `xor (a.eval x) (b.eval x)`. -/
@[simp] theorem eval_b0Xor {n : Nat} (a b : B0Form n) (x : Fin n → Bool) :
    (b0Xor a b).eval x = xor (a.eval x) (b.eval x) := by
  simp only [b0Xor, B0Form.eval]
  cases a.eval x <;> cases b.eval x <;> rfl

/-- `b0Xor` has exact leaf size `2 * a.leafSize + 2 * b.leafSize`. -/
@[simp] theorem leafSize_b0Xor {n : Nat} (a b : B0Form n) :
    (b0Xor a b).leafSize = 2 * a.leafSize + 2 * b.leafSize := by
  simp only [b0Xor, B0Form.leafSize]
  omega

/-- `b0Xor` doubles variable occurrences from both operands. -/
@[simp] theorem occCount_b0Xor {n : Nat} (a b : B0Form n) (i : Fin n) :
    (b0Xor a b).occCount i = 2 * a.occCount i + 2 * b.occCount i := by
  simp only [b0Xor, B0Form.occCount]
  omega

/-- Standard-basis `B_0` conjunction of two formulas. -/
abbrev b0And {n : Nat} (a b : B0Form n) : B0Form n := .and a b

/-- Standard-basis `B_0` disjunction of two formulas. -/
abbrev b0Or {n : Nat} (a b : B0Form n) : B0Form n := .or a b

/-- Full-basis `B_2` XOR gate of two formulas. -/
abbrev b2Xor {n : Nat} (a b : B2Form n) : B2Form n := .gate xor a b

/-- Full-basis `B_2` AND gate of two formulas. -/
abbrev b2And {n : Nat} (a b : B2Form n) : B2Form n := .gate and a b

/-- Full-basis `B_2` OR gate of two formulas. -/
abbrev b2Or {n : Nat} (a b : B2Form n) : B2Form n := .gate or a b

/-! ## Section 2: Full-Basis `B_2` Gadgets (`MDFA`, Main `B_2` CSA, and `(15, 6)`-CSA `M_3`) -/

/-- `MDFA` (`Eq. (1)`, Fig. 1) on encoded inputs `(x, v_1, s_1, v_2, s_2)` where
`s_i = u_i ⊕ v_i`, returning `(c, b, a ⊕ b)`. Uses the repaired `\overline{s_2}` factor. -/
def mdfaB2 : Fin 3 → B2Form 5
  | 0 => b2Xor (.var 0) (b2Xor (.var 2) (.var 4))
  | 1 => b2Xor (b2And (b2Xor (.var 0) (.var 1)) (.var 2)) (.var 1)
  | 2 =>
    b2Xor
      (b2Or (b2Xor (.var 0) (.var 1)) (.var 2))
      (b2And (b2Xor (.var 0) (b2Xor (.var 2) (.var 3))) (B2Form.var 4).neg)

/-- Exact Boolean and arithmetic specification of `mdfaB2` on all `32` inputs
`(x, u_1, v_1, u_2, v_2)`. -/
theorem mdfaB2_spec (x u₁ v₁ u₂ v₂ : Bool) :
    let env : Fin 5 → Bool := fnOfList false [x, v₁, xor u₁ v₁, v₂, xor u₂ v₂]
    let c := (mdfaB2 0).eval env
    let b := (mdfaB2 1).eval env
    let ab := (mdfaB2 2).eval env
    let a := xor ab b
    2 * (a.toNat + b.toNat) + c.toNat =
      x.toNat + u₁.toNat + v₁.toNat + u₂.toNat + v₂.toNat := by
  cases x <;> cases u₁ <;> cases v₁ <;> cases u₂ <;> cases v₂ <;> rfl

/-- Literally printed `pdftotext` version of `(a ⊕ b)` in `Eq. (1)` omitting `\overline{s_2}`
(`(s_2)` instead of `\overline{s_2}`). -/
def mdfaLiteralNoBarAB : B2Form 5 :=
  b2Xor
    (b2Or (b2Xor (.var 0) (.var 1)) (.var 2))
    (b2And (b2Xor (.var 0) (b2Xor (.var 2) (.var 3))) (.var 4))

/-- `[Sergeev12-E1]` Counterexample witnessing that omitting the overline on `(u_2 ⊕ v_2)`
in `Eq. (1)` breaks `2(a + b) + c = x + u_1 + u_2 + v_1 + v_2` (and fails `16 / 32` inputs). -/
theorem mdfa_omitted_overline_refutation :
    let env : Fin 5 → Bool := fnOfList false [true, false, false, false, true]
    let c := (mdfaB2 0).eval env
    let b := (mdfaB2 1).eval env
    let abLit := mdfaLiteralNoBarAB.eval env
    2 * ((xor abLit b).toNat + b.toNat) + c.toNat ≠ 1 + 0 + 0 + 1 + 0 ∧
    (let failures := (List.finRange 32).countP fun m =>
      let b0 := m.val % 2 == 1
      let b1 := (m.val / 2) % 2 == 1
      let b2 := (m.val / 4) % 2 == 1
      let b3 := (m.val / 8) % 2 == 1
      let b4 := (m.val / 16) % 2 == 1
      let e : Fin 5 → Bool := fnOfList false [b0, b2, xor b1 b2, b4, xor b3 b4]
      let c' := (mdfaB2 0).eval e
      let b' := (mdfaB2 1).eval e
      let a' := xor (mdfaLiteralNoBarAB.eval e) b'
      2 * (a'.toNat + b'.toNat) + c'.toNat !=
        b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat
     failures = 16) := by
  decide

/-- Exact variable occurrence counts of `mdfaB2` matching `Eq. (2)`. -/
theorem mdfaB2_occ :
    (∀ i : Fin 5, (mdfaB2 0).occCount i = fnOfList 0 [1, 0, 1, 0, 1] i) ∧
    (∀ i : Fin 5, (mdfaB2 1).occCount i = fnOfList 0 [1, 2, 1, 0, 0] i) ∧
    (∀ i : Fin 5, (mdfaB2 2).occCount i = fnOfList 0 [2, 1, 2, 1, 1] i) := by
  decide

/-- Instantiate `mdfaB2` on five `B2Form m` inputs `(x, v_1, s_1, v_2, s_2)`. -/
def mdfaApply {m : Nat} (x v₁ s₁ v₂ s₂ : B2Form m) : Fin 3 → B2Form m :=
  fun r => b2Subst (mdfaB2 r) (fnOfList (.const false) [x, v₁, s₁, v₂, s₂])

/-- Main `B_2` CSA (`Fig. 2`, `Eq. (2)`): combines `x_1, x_2, x_3, x_4` and `3` encoded pairs
`(v_i, s_i)` (`s_i = u_i ⊕ v_i`) into `(c_1, b_1, ab_1, c_2, b_2, ab_2)` (indices `0..5`). -/
def mainB2CSA : Fin 6 → B2Form 10
  | 0 => mdfaApply (.var 0) (.var 4) (.var 5) (.var 2) (b2Xor (.var 1) (.var 2)) 0
  | 1 => mdfaApply (.var 0) (.var 4) (.var 5) (.var 2) (b2Xor (.var 1) (.var 2)) 1
  | 2 => mdfaApply (.var 0) (.var 4) (.var 5) (.var 2) (b2Xor (.var 1) (.var 2)) 2
  | 3 => mdfaApply (.var 3) (.var 6) (.var 7) (.var 8) (.var 9) 0
  | 4 => mdfaApply (.var 3) (.var 6) (.var 7) (.var 8) (.var 9) 1
  | 5 => mdfaApply (.var 3) (.var 6) (.var 7) (.var 8) (.var 9) 2

/-- Exact `2`-weight sum conservation of `mainB2CSA` across both isolated `MDFA` units. -/
theorem mainB2CSA_spec (x₁ x₂ x₃ x₄ u₁ v₁ u₂ v₂ u₃ v₃ : Bool) :
    let env : Fin 10 → Bool :=
      fnOfList false [x₁, x₂, x₃, x₄, v₁, xor u₁ v₁, v₂, xor u₂ v₂, v₃, xor u₃ v₃]
    let c₁ := (mainB2CSA 0).eval env
    let b₁ := (mainB2CSA 1).eval env
    let a₁ := xor ((mainB2CSA 2).eval env) b₁
    let c₂ := (mainB2CSA 3).eval env
    let b₂ := (mainB2CSA 4).eval env
    let a₂ := xor ((mainB2CSA 5).eval env) b₂
    c₁.toNat + c₂.toNat + 2 * (a₁.toNat + b₁.toNat + a₂.toNat + b₂.toNat) =
      x₁.toNat + x₂.toNat + x₃.toNat + x₄.toNat +
      u₁.toNat + v₁.toNat + u₂.toNat + v₂.toNat + u₃.toNat + v₃.toNat := by
  have h1 := mdfaB2_spec x₁ u₁ v₁ x₂ x₃
  have h2 := mdfaB2_spec x₄ u₂ v₂ u₃ v₃
  dsimp only at h1 h2 ⊢
  have hc1 : (mainB2CSA 0).eval
      (fnOfList false [x₁, x₂, x₃, x₄, v₁, xor u₁ v₁, v₂, xor u₂ v₂, v₃, xor u₃ v₃]) =
      (mdfaB2 0).eval (fnOfList false [x₁, v₁, xor u₁ v₁, x₃, xor x₂ x₃]) := rfl
  have hb1 : (mainB2CSA 1).eval
      (fnOfList false [x₁, x₂, x₃, x₄, v₁, xor u₁ v₁, v₂, xor u₂ v₂, v₃, xor u₃ v₃]) =
      (mdfaB2 1).eval (fnOfList false [x₁, v₁, xor u₁ v₁, x₃, xor x₂ x₃]) := rfl
  have hab1 : (mainB2CSA 2).eval
      (fnOfList false [x₁, x₂, x₃, x₄, v₁, xor u₁ v₁, v₂, xor u₂ v₂, v₃, xor u₃ v₃]) =
      (mdfaB2 2).eval (fnOfList false [x₁, v₁, xor u₁ v₁, x₃, xor x₂ x₃]) := rfl
  have hc2 : (mainB2CSA 3).eval
      (fnOfList false [x₁, x₂, x₃, x₄, v₁, xor u₁ v₁, v₂, xor u₂ v₂, v₃, xor u₃ v₃]) =
      (mdfaB2 0).eval (fnOfList false [x₄, v₂, xor u₂ v₂, v₃, xor u₃ v₃]) := rfl
  have hb2 : (mainB2CSA 4).eval
      (fnOfList false [x₁, x₂, x₃, x₄, v₁, xor u₁ v₁, v₂, xor u₂ v₂, v₃, xor u₃ v₃]) =
      (mdfaB2 1).eval (fnOfList false [x₄, v₂, xor u₂ v₂, v₃, xor u₃ v₃]) := rfl
  have hab2 : (mainB2CSA 5).eval
      (fnOfList false [x₁, x₂, x₃, x₄, v₁, xor u₁ v₁, v₂, xor u₂ v₂, v₃, xor u₃ v₃]) =
      (mdfaB2 2).eval (fnOfList false [x₄, v₂, xor u₂ v₂, v₃, xor u₃ v₃]) := rfl
  rw [hc1, hb1, hab1, hc2, hb2, hab2]
  omega

/-- Exact variable occurrence counts of `mainB2CSA` on `(x₁, x₂, x₃, x₄, v₁, s₁, v₂, s₂, v₃, s₃)`,
yielding `Eq. (2)` directly when `V_i ≤ U_i` and `S_i^+ ≤ α U_i`. -/
theorem mainB2CSA_occ :
    (∀ i : Fin 10, (mainB2CSA 0).occCount i = fnOfList 0 [1, 1, 1, 0, 0, 1, 0, 0, 0, 0] i) ∧
    (∀ i : Fin 10, (mainB2CSA 1).occCount i = fnOfList 0 [1, 0, 0, 0, 2, 1, 0, 0, 0, 0] i) ∧
    (∀ i : Fin 10, (mainB2CSA 2).occCount i = fnOfList 0 [2, 1, 2, 0, 1, 2, 0, 0, 0, 0] i) ∧
    (∀ i : Fin 10, (mainB2CSA 3).occCount i = fnOfList 0 [0, 0, 0, 1, 0, 0, 0, 1, 0, 1] i) ∧
    (∀ i : Fin 10, (mainB2CSA 4).occCount i = fnOfList 0 [0, 0, 0, 1, 0, 0, 2, 1, 0, 0] i) ∧
    (∀ i : Fin 10, (mainB2CSA 5).occCount i = fnOfList 0 [0, 0, 0, 2, 0, 0, 1, 2, 1, 1] i) := by
  decide

/-- Full-basis `B_2` `(3, 2)` full adder taking `(z, b, a ⊕ b)` in encoded pair form
and returning `(sum, carry)` where `2 * carry + sum = z + a + b`. -/
def fa3EncodedB2 {m : Nat} (z b ab : B2Form m) : B2Form m × B2Form m :=
  (b2Xor z ab, b2Xor (b2And (b2Xor z b) ab) b)

/-- Exact arithmetic correctness of `fa3EncodedB2`. -/
theorem fa3EncodedB2_spec {m : Nat} (z b ab : B2Form m) (x : Fin m → Bool) :
    let res := fa3EncodedB2 z b ab
    let a := xor (ab.eval x) (b.eval x)
    (res.1.eval x).toNat + 2 * (res.2.eval x).toNat =
      (z.eval x).toNat + a.toNat + (b.eval x).toNat := by
  dsimp only [fa3EncodedB2, B2Form.eval]
  cases z.eval x <;> cases b.eval x <;> cases ab.eval x <;> rfl

/-- Standard `(15, 6)`-CSA (`M_3`, §2 footnote 3) over `B_2`:
4 chained `MDFA` units plus outer `fa3EncodedB2` over 15 standard-encoded inputs
of significances `[4, 3,3,3, 2,2,2, 1,1,1, 0,0,0,0,0]` producing 6 standard-encoded outputs
of significances `[0, 1, 2, 3, 4, 5]`. -/
def b2CSA15to6 : Fin 6 → B2Form 15 :=
  let st1 : Fin 3 → B2Form 15 := mdfaApply (.var 12) (.var 14) (b2Xor (.var 13) (.var 14))
    (.var 11) (b2Xor (.var 10) (.var 11))
  let st2 : Fin 3 → B2Form 15 := mdfaApply (.var 7) (.var 9) (b2Xor (.var 8) (.var 9))
    (st1 1) (st1 2)
  let st3 : Fin 3 → B2Form 15 := mdfaApply (.var 4) (.var 6) (b2Xor (.var 5) (.var 6))
    (st2 1) (st2 2)
  let st4 : Fin 3 → B2Form 15 := mdfaApply (.var 1) (.var 3) (b2Xor (.var 2) (.var 3))
    (st3 1) (st3 2)
  let fa : B2Form 15 × B2Form 15 := fa3EncodedB2 (.var 0) (st4 1) (st4 2)
  fun r => match r with
    | 0 => st1 0
    | 1 => st2 0
    | 2 => st3 0
    | 3 => st4 0
    | 4 => fa.1
    | 5 => fa.2

/-- Input bit significances (`0..4`) for the 15 inputs of `b2CSA15to6` (`M_3`). -/
def m3InSig : Fin 15 → Nat := fnOfList 0 [4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0]

/-- Output bit significances (`0..5`) for the 6 outputs of `b2CSA15to6` (`M_3`). -/
def m3OutSig : Fin 6 → Nat := fnOfList 0 [0, 1, 2, 3, 4, 5]

/-- Exact `6 × 15` leaf-occurrence matrix `M_3` from Footnote 3 of Sergeev (2012). -/
def m3Matrix : Fin 6 → Fin 15 → Nat
  | 0 => fnOfList 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1]
  | 1 => fnOfList 0 [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3]
  | 2 => fnOfList 0 [0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 1, 2, 3, 3, 6]
  | 3 => fnOfList 0 [0, 1, 1, 1, 2, 2, 3, 3, 3, 6, 1, 2, 3, 3, 6]
  | 4 => fnOfList 0 [1, 2, 2, 3, 3, 3, 6, 3, 3, 6, 1, 2, 3, 3, 6]
  | 5 => fnOfList 0 [1, 4, 4, 9, 3, 3, 6, 3, 3, 6, 1, 2, 3, 3, 6]

/-- Exact `occCount` of every output `r : Fin 6` and input `i : Fin 15` of `b2CSA15to6` equals
`m3Matrix r i`. -/
theorem b2CSA15to6_occ : ∀ (r : Fin 6) (i : Fin 15), (b2CSA15to6 r).occCount i = m3Matrix r i := by
  decide

private theorem mdfaApply_spec {m : Nat} (x u₁ v₁ u₂ v₂ : B2Form m) (env : Fin m → Bool) :
    let res := mdfaApply x v₁ (b2Xor u₁ v₁) v₂ (b2Xor u₂ v₂)
    let c := (res 0).eval env
    let b := (res 1).eval env
    let a := xor ((res 2).eval env) b
    2 * (a.toNat + b.toNat) + c.toNat =
      (x.eval env).toNat + (u₁.eval env).toNat + (v₁.eval env).toNat +
      (u₂.eval env).toNat + (v₂.eval env).toNat := by
  dsimp only [mdfaApply]
  rw [eval_b2Subst, eval_b2Subst, eval_b2Subst]
  have heq : (fun i : Fin 5 =>
      (fnOfList (.const false) [x, v₁, b2Xor u₁ v₁, v₂, b2Xor u₂ v₂] i).eval env) =
      fnOfList false [x.eval env, v₁.eval env, xor (u₁.eval env) (v₁.eval env),
        v₂.eval env, xor (u₂.eval env) (v₂.eval env)] := by
    funext i; rcases i with ⟨k, hk⟩
    match k with | 0 | 1 | 2 | 3 | 4 => rfl
  rw [heq]
  exact mdfaB2_spec (x.eval env) (u₁.eval env) (v₁.eval env) (u₂.eval env) (v₂.eval env)

private theorem mdfaApply_pair_spec {m : Nat} (x u₁ v₁ v₂ s₂ : B2Form m) (env : Fin m → Bool) :
    let res := mdfaApply x v₁ (b2Xor u₁ v₁) v₂ s₂
    let c' := (res 0).eval env
    let b' := (res 1).eval env
    let a' := xor ((res 2).eval env) b'
    let u₂Val := xor (s₂.eval env) (v₂.eval env)
    2 * (a'.toNat + b'.toNat) + c'.toNat =
      (x.eval env).toNat + (u₁.eval env).toNat + (v₁.eval env).toNat +
      u₂Val.toNat + (v₂.eval env).toNat := by
  dsimp only [mdfaApply]
  rw [eval_b2Subst, eval_b2Subst, eval_b2Subst]
  have heq : (fun i : Fin 5 =>
      (fnOfList (.const false) [x, v₁, b2Xor u₁ v₁, v₂, s₂] i).eval env) =
      fnOfList false [x.eval env, v₁.eval env, xor (u₁.eval env) (v₁.eval env),
        v₂.eval env, xor (xor (s₂.eval env) (v₂.eval env)) (v₂.eval env)] := by
    funext i; rcases i with ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 => rfl
    | 4 => simp [fnOfList]
  rw [heq]
  exact mdfaB2_spec (x.eval env) (u₁.eval env) (v₁.eval env)
    (xor (s₂.eval env) (v₂.eval env)) (v₂.eval env)

private theorem finSum_6 (f : Fin 6 → Nat) :
    finSum f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  have h : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  simp [finSum, h, Nat.add_assoc]

private theorem finSum_15 (f : Fin 15 → Nat) :
    finSum f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 := by
  have h : List.finRange 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
  simp [finSum, h, Nat.add_assoc]

private theorem finSum_17 (f : Fin 17 → Nat) :
    finSum f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 := by
  have h : List.finRange 17 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := by
    decide
  simp [finSum, h, Nat.add_assoc]

/-- Exact weighted arithmetic conservation of `b2CSA15to6` (`M_3`: `63 == 63`) over `15` inputs,
proved modularly by chaining the four `MDFA`s and outer `fa3EncodedB2`. -/
theorem b2CSA15to6_spec (x : Fin 15 → Bool) :
    finSum (fun r : Fin 6 => 2 ^ m3OutSig r * ((b2CSA15to6 r).eval x).toNat) =
      finSum (fun i : Fin 15 => 2 ^ m3InSig i * (x i).toNat) := by
  rw [finSum_6, finSum_15]
  have ho0 : 2 ^ m3OutSig 0 = 1 := by decide
  have ho1 : 2 ^ m3OutSig 1 = 2 := by decide
  have ho2 : 2 ^ m3OutSig 2 = 4 := by decide
  have ho3 : 2 ^ m3OutSig 3 = 8 := by decide
  have ho4 : 2 ^ m3OutSig 4 = 16 := by decide
  have ho5 : 2 ^ m3OutSig 5 = 32 := by decide
  have hi0 : 2 ^ m3InSig 0 = 16 := by decide
  have hi1 : 2 ^ m3InSig 1 = 8 := by decide
  have hi2 : 2 ^ m3InSig 2 = 8 := by decide
  have hi3 : 2 ^ m3InSig 3 = 8 := by decide
  have hi4 : 2 ^ m3InSig 4 = 4 := by decide
  have hi5 : 2 ^ m3InSig 5 = 4 := by decide
  have hi6 : 2 ^ m3InSig 6 = 4 := by decide
  have hi7 : 2 ^ m3InSig 7 = 2 := by decide
  have hi8 : 2 ^ m3InSig 8 = 2 := by decide
  have hi9 : 2 ^ m3InSig 9 = 2 := by decide
  have hi10 : 2 ^ m3InSig 10 = 1 := by decide
  have hi11 : 2 ^ m3InSig 11 = 1 := by decide
  have hi12 : 2 ^ m3InSig 12 = 1 := by decide
  have hi13 : 2 ^ m3InSig 13 = 1 := by decide
  have hi14 : 2 ^ m3InSig 14 = 1 := by decide
  rw [ho0, ho1, ho2, ho3, ho4, ho5, hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9,
    hi10, hi11, hi12, hi13, hi14]
  dsimp only [b2CSA15to6]
  let st1 : Fin 3 → B2Form 15 := mdfaApply (.var 12) (.var 14) (b2Xor (.var 13) (.var 14))
    (.var 11) (b2Xor (.var 10) (.var 11))
  let st2 : Fin 3 → B2Form 15 := mdfaApply (.var 7) (.var 9) (b2Xor (.var 8) (.var 9))
    (st1 1) (st1 2)
  let st3 : Fin 3 → B2Form 15 := mdfaApply (.var 4) (.var 6) (b2Xor (.var 5) (.var 6))
    (st2 1) (st2 2)
  let st4 : Fin 3 → B2Form 15 := mdfaApply (.var 1) (.var 3) (b2Xor (.var 2) (.var 3))
    (st3 1) (st3 2)
  let fa : B2Form 15 × B2Form 15 := fa3EncodedB2 (.var 0) (st4 1) (st4 2)
  have h1 := mdfaApply_spec (.var 12) (.var 13) (.var 14) (.var 10) (.var 11) x
  have h2 := mdfaApply_pair_spec (.var 7) (.var 8) (.var 9) (st1 1) (st1 2) x
  have h3 := mdfaApply_pair_spec (.var 4) (.var 5) (.var 6) (st2 1) (st2 2) x
  have h4 := mdfaApply_pair_spec (.var 1) (.var 2) (.var 3) (st3 1) (st3 2) x
  have hfa := fa3EncodedB2_spec (.var 0) (st4 1) (st4 2) x
  let x12 := (x 12).toNat; let x13 := (x 13).toNat; let x14 := (x 14).toNat
  let x10 := (x 10).toNat; let x11 := (x 11).toNat
  let x7 := (x 7).toNat; let x8 := (x 8).toNat; let x9 := (x 9).toNat
  let x4 := (x 4).toNat; let x5 := (x 5).toNat; let x6 := (x 6).toNat
  let x1 := (x 1).toNat; let x2 := (x 2).toNat; let x3 := (x 3).toNat
  let x0 := (x 0).toNat
  let c1 := ((st1 0).eval x).toNat; let b1 := ((st1 1).eval x).toNat
  let a1 := (xor ((st1 2).eval x) ((st1 1).eval x)).toNat
  let c2 := ((st2 0).eval x).toNat; let b2 := ((st2 1).eval x).toNat
  let a2 := (xor ((st2 2).eval x) ((st2 1).eval x)).toNat
  let c3 := ((st3 0).eval x).toNat; let b3 := ((st3 1).eval x).toNat
  let a3 := (xor ((st3 2).eval x) ((st3 1).eval x)).toNat
  let c4 := ((st4 0).eval x).toNat; let b4 := ((st4 1).eval x).toNat
  let a4 := (xor ((st4 2).eval x) ((st4 1).eval x)).toNat
  let f1 := (fa.1.eval x).toNat; let f2 := (fa.2.eval x).toNat
  have eq1 : 2 * (a1 + b1) + c1 = x12 + x13 + x14 + x10 + x11 := h1
  have eq2 : 2 * (a2 + b2) + c2 = x7 + x8 + x9 + a1 + b1 := h2
  have eq3 : 2 * (a3 + b3) + c3 = x4 + x5 + x6 + a2 + b2 := h3
  have eq4 : 2 * (a4 + b4) + c4 = x1 + x2 + x3 + a3 + b3 := h4
  have eqfa : f1 + 2 * f2 = x0 + a4 + b4 := hfa
  simp only [Nat.one_mul]
  change c1 + 2 * c2 + 4 * c3 + 8 * c4 + 16 * f1 + 32 * f2 =
      16 * x0 + 8 * x1 + 8 * x2 + 8 * x3 + 4 * x4 + 4 * x5 + 4 * x6 +
      2 * x7 + 2 * x8 + 2 * x9 + x10 + x11 + x12 + x13 + x14
  omega

/-! ## Section 3: Standard-Basis `B_0` Gadgets (`SFA_5`, `SFA_7`, Inline `(7, 3)`-CSA, & `M_4`) -/

/-- `SFA_5` (`Eq. (4)`, Fig. 3) over `B_0`: inputs `(x_1, u_1 v_1, u_1 ∨ v_1, u_2 v_2, u_2 ∨ v_2)`
returning `(c, a_1 b_1, a_1 ∨ b_1)`. Note `a_1 ∨ b_1` is the exact De Morgan dual of `a_1 b_1`. -/
def sfa5B0 : Fin 3 → B0Form 5
  | 0 =>
    let p₁ := B0Form.var 1
    let s₁ := B0Form.var 2
    let p₂ := B0Form.var 3
    let s₂ := B0Form.var 4
    let ψ : B0Form 5 :=
      .or (.and (.var 0) (.or p₁ (.not s₁))) (.and (.not (.var 0)) (.and (.not p₁) s₁))
    let χ : B0Form 5 := .and (.not p₂) s₂
    .or (.and ψ (.not χ)) (.and (.not ψ) χ)
  | 1 =>
    .or (.and (.or (.and (.var 0) (.var 2)) (.var 1)) (.var 3))
      (.and (.var 0) (.and (.var 1) (.var 4)))
  | 2 =>
    -- Dual of `a_1 b_1` with `(p_1 ↔ s_1)` and `(p_2 ↔ s_2)`
    .and (.or (.and (.or (.var 0) (.var 1)) (.var 2)) (.var 4))
      (.or (.var 0) (.or (.var 2) (.var 3)))

/-- Exact `32`-input arithmetic and threshold specification of `sfa5B0` (`Eq. (4)`). -/
theorem sfa5B0_spec (x₁ u₁ v₁ u₂ v₂ : Bool) :
    let env : Fin 5 → Bool := fnOfList false [x₁, u₁ && v₁, u₁ || v₁, u₂ && v₂, u₂ || v₂]
    let c := (sfa5B0 0).eval env
    let ab := (sfa5B0 1).eval env
    let aob := (sfa5B0 2).eval env
    let sum := x₁.toNat + u₁.toNat + v₁.toNat + u₂.toNat + v₂.toNat
    (ab = decide (4 ≤ sum)) ∧ (aob = decide (2 ≤ sum)) ∧
    2 * (ab.toNat + aob.toNat) + c.toNat = sum := by
  cases x₁ <;> cases u₁ <;> cases v₁ <;> cases u₂ <;> cases v₂ <;> decide

/-- Exact variable occurrence counts of `sfa5B0` matching `Eq. (5)`. -/
theorem sfa5B0_occ :
    (∀ i : Fin 5, (sfa5B0 0).occCount i = fnOfList 0 [4, 4, 4, 2, 2] i) ∧
    (∀ i : Fin 5, (sfa5B0 1).occCount i = fnOfList 0 [2, 2, 1, 1, 1] i) ∧
    (∀ i : Fin 5, (sfa5B0 2).occCount i = fnOfList 0 [2, 1, 2, 1, 1] i) := by
  decide

/-- Threshold gates `T_4^1 .. T_4^4(y_1, s', s'', s''')` from `Eq. (7)` on indices `(0, 1, 2, 3)`. -/
def t4MixedB0 : Fin 4 → B0Form 4
  | 0 => .or (.var 0) (.var 1)
  | 1 => .or (.and (.var 0) (.var 1)) (.var 2)
  | 2 => .and (.or (.var 0) (.var 3)) (.var 2)
  | 3 => .and (.var 0) (.var 3)

/-- Exact threshold correctness of `t4MixedB0` when `(s', s'', s''')` encodes `(u, v, w)`. -/
theorem t4MixedB0_spec (y₁ u v w : Bool) :
    let wt3 := u.toNat + v.toNat + w.toNat
    let env : Fin 4 → Bool :=
      fnOfList false [y₁, decide (1 ≤ wt3), decide (2 ≤ wt3), decide (3 ≤ wt3)]
    let wt4 := y₁.toNat + wt3
    (t4MixedB0 0).eval env = decide (1 ≤ wt4) ∧
    (t4MixedB0 1).eval env = decide (2 ≤ wt4) ∧
    (t4MixedB0 2).eval env = decide (3 ≤ wt4) ∧
    (t4MixedB0 3).eval env = decide (4 ≤ wt4) := by
  cases y₁ <;> cases u <;> cases v <;> cases w <;> decide

/-- `SFA_7` (`Eq. (6)`, Fig. 4) over `B_0`: inputs
`(x_1, s_1', s_1'', s_1''', s_1^⊕, s_2', s_2'', s_2''', s_2^⊕)` (indices `0..8`) returning
`(c_1, q_1', q_1'', q_1''', q_1^⊕)` (indices `0..4`). `q_1^⊕` removes the spurious outer
overlines from the 3rd and 4th disjuncts (`[Sergeev12-E3]`). -/
def sfa7B0 : Fin 5 → B0Form 9
  | 0 =>
    let x₁ := B0Form.var 0
    let s₁x := B0Form.var 4
    let s₂x := B0Form.var 8
    let inner : B0Form 9 := .or (.and x₁ (.not s₁x)) (.and (.not x₁) s₁x)
    .or (.and s₂x (.not inner)) (.and (.not s₂x) inner)
  | 1 =>
    let args := fnOfList (B0Form.const false) [B0Form.var 0, .var 1, .var 2, .var 3]
    let t₁ := B0Form.subst (t4MixedB0 0) args
    let t₂ := B0Form.subst (t4MixedB0 1) args
    .or (.or (.and t₁ (.var 5)) t₂) (.var 6)
  | 2 =>
    let args := fnOfList (B0Form.const false) [B0Form.var 0, .var 1, .var 2, .var 3]
    let t₁ := B0Form.subst (t4MixedB0 0) args
    let t₂ := B0Form.subst (t4MixedB0 1) args
    let t₃ := B0Form.subst (t4MixedB0 2) args
    let t₄ := B0Form.subst (t4MixedB0 3) args
    .or (.or t₄ (.and t₃ (.var 5))) (.or (.and t₂ (.var 6)) (.and t₁ (.var 7)))
  | 3 =>
    let args := fnOfList (B0Form.const false) [B0Form.var 0, .var 1, .var 2, .var 3]
    let t₃ := B0Form.subst (t4MixedB0 2) args
    let t₄ := B0Form.subst (t4MixedB0 3) args
    .and (.and (.or t₄ (.var 7)) t₃) (.var 6)
  | 4 =>
    let args := fnOfList (B0Form.const false) [B0Form.var 0, .var 1, .var 2, .var 3]
    let t₁ := B0Form.subst (t4MixedB0 0) args
    let t₂ := B0Form.subst (t4MixedB0 1) args
    let t₃ := B0Form.subst (t4MixedB0 2) args
    let t₄ := B0Form.subst (t4MixedB0 3) args
    let d₁ : B0Form 9 := .and (.not (.var 5)) (.and t₂ (.not t₄))
    let d₂ : B0Form 9 := .and (.var 5) (.and (.not (.var 6)) (.and t₁ (.not t₃)))
    let d₃ : B0Form 9 := .and (.var 6) (.and (.not (.var 7)) (.or t₄ (.not t₂)))
    let d₄ : B0Form 9 := .and (.var 7) (.or t₃ (.not t₁))
    .or (.or d₁ d₂) (.or d₃ d₄)

/-- Literally printed `q_1^⊕` in `Eq. (6)` with the spurious outer overlines on the 3rd and 4th
disjuncts. -/
def sfa7PrintedQ1Xor : B0Form 9 :=
  let args := fnOfList (B0Form.const false) [B0Form.var 0, .var 1, .var 2, .var 3]
  let t₁ := B0Form.subst (t4MixedB0 0) args
  let t₂ := B0Form.subst (t4MixedB0 1) args
  let t₃ := B0Form.subst (t4MixedB0 2) args
  let t₄ := B0Form.subst (t4MixedB0 3) args
  let d₁ : B0Form 9 := .and (.not (.var 5)) (.and t₂ (.not t₄))
  let d₂ : B0Form 9 := .and (.var 5) (.and (.not (.var 6)) (.and t₁ (.not t₃)))
  let d₃ : B0Form 9 := .and (.var 6) (.and (.not (.var 7)) (.not (.or t₄ (.not t₂))))
  let d₄ : B0Form 9 := .and (.var 7) (.not (.or t₃ (.not t₁)))
  .or (.or d₁ d₂) (.or d₃ d₄)

/-- `[Sergeev12-E3]` Refutation of the printed outer overlines in `Eq. (6)`: exhibits a concrete
7-bit assignment where `sfa7PrintedQ1Xor` disagrees with `q_1' ⊕ q_1'' ⊕ q_1'''`, and verifies it
fails `64 / 128` inputs. -/
theorem sfa7_spurious_overline_refutation :
    (let env : Fin 9 → Bool :=
       fnOfList false [false, true, true, false, false, true, true, false, false]
     sfa7PrintedQ1Xor.eval env ≠
       xor ((sfa7B0 1).eval env) (xor ((sfa7B0 2).eval env) ((sfa7B0 3).eval env))) ∧
    (let failures := (List.finRange 128).countP fun m =>
      let b0 := m.val % 2 == 1
      let b1 := (m.val / 2) % 2 == 1
      let b2 := (m.val / 4) % 2 == 1
      let b3 := (m.val / 8) % 2 == 1
      let b4 := (m.val / 16) % 2 == 1
      let b5 := (m.val / 32) % 2 == 1
      let b6 := (m.val / 64) % 2 == 1
      let w1 := b1.toNat + b2.toNat + b3.toNat
      let w2 := b4.toNat + b5.toNat + b6.toNat
      let env : Fin 9 → Bool := fnOfList false
        [b0, decide (1 ≤ w1), decide (2 ≤ w1), decide (3 ≤ w1), xor b1 (xor b2 b3),
          decide (1 ≤ w2), decide (2 ≤ w2), decide (3 ≤ w2), xor b4 (xor b5 b6)]
      sfa7PrintedQ1Xor.eval env !=
        xor ((sfa7B0 1).eval env) (xor ((sfa7B0 2).eval env) ((sfa7B0 3).eval env))
     failures = 64) := by
  decide

/-- Exact `128`-input verification of repaired `sfa7B0`: exact thresholds `T_7^2, T_7^4, T_7^6`,
exact parity `q_1^⊕ = q_1' ⊕ q_1'' ⊕ q_1'''`, and exact sum `c_1 + 2(q_1' + q_1'' + q_1''') = wt_7`. -/
theorem sfa7B0_spec (x₁ u₁ v₁ w₁ u₂ v₂ w₂ : Bool) :
    let wt1 := u₁.toNat + v₁.toNat + w₁.toNat
    let wt2 := u₂.toNat + v₂.toNat + w₂.toNat
    let env : Fin 9 → Bool := fnOfList false
      [x₁, decide (1 ≤ wt1), decide (2 ≤ wt1), decide (3 ≤ wt1), xor u₁ (xor v₁ w₁),
        decide (1 ≤ wt2), decide (2 ≤ wt2), decide (3 ≤ wt2), xor u₂ (xor v₂ w₂)]
    let c₁ := (sfa7B0 0).eval env
    let q₁ := (sfa7B0 1).eval env
    let q₂ := (sfa7B0 2).eval env
    let q₃ := (sfa7B0 3).eval env
    let qx := (sfa7B0 4).eval env
    let wt7 := x₁.toNat + wt1 + wt2
    q₁ = decide (2 ≤ wt7) ∧ q₂ = decide (4 ≤ wt7) ∧ q₃ = decide (6 ≤ wt7) ∧
    qx = xor q₁ (xor q₂ q₃) ∧
    c₁.toNat + 2 * (q₁.toNat + q₂.toNat + q₃.toNat) = wt7 := by
  cases x₁ <;> cases u₁ <;> cases v₁ <;> cases w₁ <;>
    cases u₂ <;> cases v₂ <;> cases w₂ <;> decide

/-- Exact variable occurrence counts of `sfa7B0` matching `Eq. (8)` (`Q_1` and `C_1`). -/
theorem sfa7B0_occ :
    (∀ i : Fin 9, (sfa7B0 0).occCount i = fnOfList 0 [4, 0, 0, 0, 4, 0, 0, 0, 2] i) ∧
    (∀ i : Fin 9, (sfa7B0 1).occCount i = fnOfList 0 [2, 2, 1, 0, 0, 1, 1, 0, 0] i) ∧
    (∀ i : Fin 9, (sfa7B0 2).occCount i = fnOfList 0 [4, 2, 2, 2, 0, 1, 1, 1, 0] i) ∧
    (∀ i : Fin 9, (sfa7B0 3).occCount i = fnOfList 0 [2, 0, 1, 2, 0, 0, 1, 1, 0] i) ∧
    (∀ i : Fin 9, (sfa7B0 4).occCount i = fnOfList 0 [8, 4, 4, 4, 0, 2, 2, 2, 0] i) := by
  decide

/-- Pure 4-variable threshold formulas `T_4^1 .. T_4^4(y_1, y_2, y_3, y_4)` over `B_0`. -/
def t4StdB0 : Fin 4 → B0Form 4
  | 0 => .or (.or (.var 0) (.var 1)) (.or (.var 2) (.var 3))
  | 1 =>
    .or (.or (.and (.or (.var 0) (.var 1)) (.or (.var 2) (.var 3)))
      (.and (.var 0) (.var 1))) (.and (.var 2) (.var 3))
  | 2 =>
    .and (.or (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3)))
      (.and (.or (.var 0) (.var 1)) (.or (.var 2) (.var 3)))
  | 3 => .and (.and (.var 0) (.var 1)) (.and (.var 2) (.var 3))

/-- Exact threshold correctness of `t4StdB0`. -/
theorem t4StdB0_spec (y₁ y₂ y₃ y₄ : Bool) :
    let env : Fin 4 → Bool := fnOfList false [y₁, y₂, y₃, y₄]
    let wt := y₁.toNat + y₂.toNat + y₃.toNat + y₄.toNat
    (t4StdB0 0).eval env = decide (1 ≤ wt) ∧
    (t4StdB0 1).eval env = decide (2 ≤ wt) ∧
    (t4StdB0 2).eval env = decide (3 ≤ wt) ∧
    (t4StdB0 3).eval env = decide (4 ≤ wt) := by
  cases y₁ <;> cases y₂ <;> cases y₃ <;> cases y₄ <;> decide

/-- `SFA_7'` (`Eqs. (6)–(7)`, Fig. 4) over `B_0`: inputs
`(x_2, x_3, x_4, x_5, s_3', s_3'', s_3''', s_3^⊕)` (indices `0..7`) returning
`(c_2, q_2', q_2'', q_2''', q_2^⊕)` (indices `0..4`). -/
def sfa7PrimeB0 : Fin 5 → B0Form 8
  | 0 =>
    let x₂ := B0Form.var 0
    let x₃ := B0Form.var 1
    let x₄ := B0Form.var 2
    let x₅ := B0Form.var 3
    let a := b0Xor x₂ x₃
    let b := b0Xor x₄ x₅
    let ψ := .or (.and a (.not b)) (.and (.not a) b)
    .or (.and ψ (.not (.var 7))) (.and (.not ψ) (.var 7))
  | 1 =>
    let args := fnOfList (B0Form.const false) [B0Form.var 0, .var 1, .var 2, .var 3]
    let t₁ := B0Form.subst (t4StdB0 0) args
    let t₂ := B0Form.subst (t4StdB0 1) args
    .or (.or (.and t₁ (.var 4)) t₂) (.var 5)
  | 2 =>
    let args := fnOfList (B0Form.const false) [B0Form.var 0, .var 1, .var 2, .var 3]
    let t₁ := B0Form.subst (t4StdB0 0) args
    let t₂ := B0Form.subst (t4StdB0 1) args
    let t₃ := B0Form.subst (t4StdB0 2) args
    let t₄ := B0Form.subst (t4StdB0 3) args
    .or (.or t₄ (.and t₃ (.var 4))) (.or (.and t₂ (.var 5)) (.and t₁ (.var 6)))
  | 3 =>
    let args := fnOfList (B0Form.const false) [B0Form.var 0, .var 1, .var 2, .var 3]
    let t₃ := B0Form.subst (t4StdB0 2) args
    let t₄ := B0Form.subst (t4StdB0 3) args
    .and (.and (.or t₄ (.var 6)) t₃) (.var 5)
  | 4 =>
    let args := fnOfList (B0Form.const false) [B0Form.var 0, .var 1, .var 2, .var 3]
    let t₁ := B0Form.subst (t4StdB0 0) args
    let t₂ := B0Form.subst (t4StdB0 1) args
    let t₃ := B0Form.subst (t4StdB0 2) args
    let t₄ := B0Form.subst (t4StdB0 3) args
    let d₁ : B0Form 8 := .and (.not (.var 4)) (.and t₂ (.not t₄))
    let d₂ : B0Form 8 := .and (.var 4) (.and (.not (.var 5)) (.and t₁ (.not t₃)))
    let d₃ : B0Form 8 := .and (.var 5) (.and (.not (.var 6)) (.or t₄ (.not t₂)))
    let d₄ : B0Form 8 := .and (.var 6) (.or t₃ (.not t₁))
    .or (.or d₁ d₂) (.or d₃ d₄)

/-- Exact `128`-input verification of `sfa7PrimeB0`: thresholds `T_7^2, T_7^4, T_7^6`,
`q_2^⊕ = q_2' ⊕ q_2'' ⊕ q_2'''`, and exact sum `c_2 + 2(q_2' + q_2'' + q_2''') = wt_7`. -/
theorem sfa7PrimeB0_spec (x₂ x₃ x₄ x₅ u v w : Bool) :
    let wt3 := u.toNat + v.toNat + w.toNat
    let env : Fin 8 → Bool := fnOfList false
      [x₂, x₃, x₄, x₅, decide (1 ≤ wt3), decide (2 ≤ wt3), decide (3 ≤ wt3), xor u (xor v w)]
    let c₂ := (sfa7PrimeB0 0).eval env
    let q₁ := (sfa7PrimeB0 1).eval env
    let q₂ := (sfa7PrimeB0 2).eval env
    let q₃ := (sfa7PrimeB0 3).eval env
    let qx := (sfa7PrimeB0 4).eval env
    let wt7 := x₂.toNat + x₃.toNat + x₄.toNat + x₅.toNat + wt3
    q₁ = decide (2 ≤ wt7) ∧ q₂ = decide (4 ≤ wt7) ∧ q₃ = decide (6 ≤ wt7) ∧
    qx = xor q₁ (xor q₂ q₃) ∧
    c₂.toNat + 2 * (q₁.toNat + q₂.toNat + q₃.toNat) = wt7 := by
  cases x₂ <;> cases x₃ <;> cases x₄ <;> cases x₅ <;>
    cases u <;> cases v <;> cases w <;> decide

/-- Exact variable occurrence counts of `sfa7PrimeB0` matching `Eq. (8)` (`Q_2` and `C_2`). -/
theorem sfa7PrimeB0_occ :
    (∀ i : Fin 8, (sfa7PrimeB0 0).occCount i = fnOfList 0 [8, 8, 8, 8, 0, 0, 0, 2] i) ∧
    (∀ i : Fin 8, (sfa7PrimeB0 1).occCount i = fnOfList 0 [3, 3, 3, 3, 1, 1, 0, 0] i) ∧
    (∀ i : Fin 8, (sfa7PrimeB0 2).occCount i = fnOfList 0 [6, 6, 6, 6, 1, 1, 1, 0] i) ∧
    (∀ i : Fin 8, (sfa7PrimeB0 3).occCount i = fnOfList 0 [3, 3, 3, 3, 0, 1, 1, 0] i) ∧
    (∀ i : Fin 8, (sfa7PrimeB0 4).occCount i = fnOfList 0 [12, 12, 12, 12, 2, 2, 2, 0] i) := by
  decide

/-- Explicit zero-black-box inline `(7, 3)`-CSA over `B_0` on sorted triple `(q_1, q_2, q_3, q_⊕)`
(indices `0..3`) and two sorted pairs `(p_1, s_1)` (`4, 5`) and `(p_2, s_2)` (`6, 7`), returning
`(d_0, d_1, d_2)` (`indices 0..2`) with `d_0 + 2 d_1 + 4 d_2 = q_1 + q_2 + q_3 + p_1 + s_1 + p_2 + s_2`.
Note `d_1` uses the repaired `Eq. (6)` factor directly on `(p_1, s_1, p_2, s_2)` so that
`occCount(d_1) = 2 * occCount(d_2)`. -/
def top73B0 : Fin 3 → B0Form 8
  | 0 =>
    -- `p_i ⊕ s_i = (¬p_i ∧ s_i)` since `p_i ≤ s_i`, halving occurrences vs generic `b0Xor`.
    let px₁ : B0Form 8 := .and (.not (.var 4)) (.var 5)
    let px₂ : B0Form 8 := .and (.not (.var 6)) (.var 7)
    b0Xor (.var 3) (b0Xor px₁ px₂)
  | 1 =>
    let u₁ : B0Form 8 := .or (.var 5) (.var 7)
    let u₂ : B0Form 8 := .or (.and (.var 5) (.var 7)) (.or (.var 4) (.var 6))
    let u₃ : B0Form 8 := .or (.and (.var 4) (.var 7)) (.and (.var 5) (.var 6))
    let u₄ : B0Form 8 := .and (.var 4) (.var 6)
    let d₁ : B0Form 8 := .and (.not (.var 0)) (.and u₂ (.not u₄))
    let d₂ : B0Form 8 := .and (.var 0) (.and (.not (.var 1)) (.and u₁ (.not u₃)))
    let d₃ : B0Form 8 := .and (.var 1) (.and (.not (.var 2)) (.or u₄ (.not u₂)))
    let d₄ : B0Form 8 := .and (.var 2) (.or u₃ (.not u₁))
    .or (.or d₁ d₂) (.or d₃ d₄)
  | 2 =>
    let u₁ : B0Form 8 := .or (.var 5) (.var 7)
    let u₂ : B0Form 8 := .or (.and (.var 5) (.var 7)) (.or (.var 4) (.var 6))
    let u₃ : B0Form 8 := .or (.and (.var 4) (.var 7)) (.and (.var 5) (.var 6))
    let u₄ : B0Form 8 := .and (.var 4) (.var 6)
    .or (.or (.and (.var 0) u₃) (.and (.var 1) u₂)) (.or (.and (.var 2) u₁) u₄)

/-- Exact arithmetic correctness of `top73B0` whenever `(q_1, q_2, q_3)` is sorted with `q_⊕ = q_1 ⊕ q_2 ⊕ q_3`
and `(p_1, s_1)`, `(p_2, s_2)` are sorted pairs (`p_i ≤ s_i`). -/
theorem top73B0_spec (a₁ a₂ a₃ b₁ b₂ c₁ c₂ : Bool) :
    let wA := a₁.toNat + a₂.toNat + a₃.toNat
    let q₁ := decide (1 ≤ wA)
    let q₂ := decide (2 ≤ wA)
    let q₃ := decide (3 ≤ wA)
    let qx := xor q₁ (xor q₂ q₃)
    let p₁ := b₁ && b₂
    let s₁ := b₁ || b₂
    let p₂ := c₁ && c₂
    let s₂ := c₁ || c₂
    let env : Fin 8 → Bool := fnOfList false [q₁, q₂, q₃, qx, p₁, s₁, p₂, s₂]
    let d₀ := (top73B0 0).eval env
    let d₁ := (top73B0 1).eval env
    let d₂ := (top73B0 2).eval env
    d₀.toNat + 2 * d₁.toNat + 4 * d₂.toNat =
      a₁.toNat + a₂.toNat + a₃.toNat + b₁.toNat + b₂.toNat + c₁.toNat + c₂.toNat := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;>
    cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> decide

/-- Also verify the explicit half-weight parity identity `(wt_7 / 2) % 2 = s_1'' ⊕ s_2'' ⊕ maj(x_1, p_1, p_2)`
for arbitrary `7` Boolean inputs. -/
theorem wt7_half_parity_identity (x₁ u₁ v₁ w₁ u₂ v₂ w₂ : Bool) :
    let wt1 := u₁.toNat + v₁.toNat + w₁.toNat
    let wt2 := u₂.toNat + v₂.toNat + w₂.toNat
    let wt7 := x₁.toNat + wt1 + wt2
    let s₁'' := decide (2 ≤ wt1)
    let s₂'' := decide (2 ≤ wt2)
    let p₁ := xor u₁ (xor v₁ w₁)
    let p₂ := xor u₂ (xor v₂ w₂)
    let maj3 := (x₁ && p₁) || (x₁ && p₂) || (p₁ && p₂)
    decide ((wt7 / 2) % 2 = 1) = xor s₁'' (xor s₂'' maj3) := by
  cases x₁ <;> cases u₁ <;> cases v₁ <;> cases w₁ <;>
    cases u₂ <;> cases v₂ <;> cases w₂ <;> decide

/-- Exact variable occurrence counts of `top73B0`. -/
theorem top73B0_occ :
    (∀ i : Fin 8, (top73B0 0).occCount i = fnOfList 0 [0, 0, 0, 2, 4, 4, 4, 4] i) ∧
    (∀ i : Fin 8, (top73B0 1).occCount i = fnOfList 0 [2, 2, 2, 0, 6, 6, 6, 6] i) ∧
    (∀ i : Fin 8, (top73B0 2).occCount i = fnOfList 0 [1, 1, 1, 0, 3, 3, 3, 3] i) := by
  decide

/-- Standard-basis `(17, 6)`-CSA (`M_4`, §3 footnote 4) over `B_0`:
composes `SFA_7'` (on inputs `0..6`), two `SFA_5` units (on `7..11` and `12..16`), and
`top73B0` (`(7, 3)`-CSA) with zero external black boxes, outputting `[c_2, c_b, c_c, d_0, d_1, d_2]`
of weights `[1, 1, 1, 2, 4, 8]`. -/
def b0CSA17to6 : Fin 6 → B0Form 17 :=
  -- Block A (`0..6`): `0 = w, 1 = u, 2 = v` (triple-encoded), `3..6 = x_2..x_5`
  let w := B0Form.var 0
  let u := B0Form.var 1
  let v := B0Form.var 2
  let s₃' : B0Form 17 := .or w (.or u v)
  let s₃'' : B0Form 17 := .or (.and (.or u v) w) (.and u v)
  let s₃''' : B0Form 17 := .and w (.and u v)
  let s₃x : B0Form 17 := b0Xor (b0Xor u v) w
  let argsA : Fin 8 → B0Form 17 :=
    fnOfList (.const false) [.var 3, .var 4, .var 5, .var 6, s₃', s₃'', s₃''', s₃x]
  let c₂ : B0Form 17 :=
    b0Xor (b0Xor (b0Xor (.var 3) (.var 4)) (b0Xor (.var 5) (.var 6))) (b0Xor (b0Xor u v) w)
  let q₁ := B0Form.subst (sfa7PrimeB0 1) argsA
  let q₂ := B0Form.subst (sfa7PrimeB0 2) argsA
  let q₃ := B0Form.subst (sfa7PrimeB0 3) argsA
  let qx := B0Form.subst (sfa7PrimeB0 4) argsA
  -- Block B (`7..11`): `7 = x_a, 8..9 = (u_2, v_2), 10..11 = (u_1, v_1)`
  let pB₁ : B0Form 17 := .and (.var 10) (.var 11)
  let sB₁ : B0Form 17 := .or (.var 10) (.var 11)
  let pB₂ : B0Form 17 := .and (.var 8) (.var 9)
  let sB₂ : B0Form 17 := .or (.var 8) (.var 9)
  let argsB : Fin 5 → B0Form 17 := fnOfList (.const false) [.var 7, pB₁, sB₁, pB₂, sB₂]
  let cB : B0Form 17 := b0Xor (b0Xor (.var 7) (.var 8)) (b0Xor (.var 9) (b0Xor (.var 10) (.var 11)))
  let abB := B0Form.subst (sfa5B0 1) argsB
  let aobB := B0Form.subst (sfa5B0 2) argsB
  -- Block C (`12..16`): `12 = x_c, 13..14 = (u_2, v_2), 15..16 = (u_1, v_1)`
  let pC₁ : B0Form 17 := .and (.var 15) (.var 16)
  let sC₁ : B0Form 17 := .or (.var 15) (.var 16)
  let pC₂ : B0Form 17 := .and (.var 13) (.var 14)
  let sC₂ : B0Form 17 := .or (.var 13) (.var 14)
  let argsC : Fin 5 → B0Form 17 := fnOfList (.const false) [.var 12, pC₁, sC₁, pC₂, sC₂]
  let cC : B0Form 17 :=
    b0Xor (b0Xor (.var 12) (.var 13)) (b0Xor (.var 14) (b0Xor (.var 15) (.var 16)))
  let abC := B0Form.subst (sfa5B0 1) argsC
  let aobC := B0Form.subst (sfa5B0 2) argsC
  -- Top `(7, 3)`-CSA
  let argsTop : Fin 8 → B0Form 17 :=
    fnOfList (.const false) [q₁, q₂, q₃, qx, abB, aobB, abC, aobC]
  fun r => match r with
    | 0 => c₂
    | 1 => cB
    | 2 => cC
    | 3 => B0Form.subst (top73B0 0) argsTop
    | 4 => B0Form.subst (top73B0 1) argsTop
    | 5 => B0Form.subst (top73B0 2) argsTop

/-- Output significances (`0, 0, 0, 1, 2, 3`) for the 6 outputs of `b0CSA17to6` (`M_4`). -/
def m4OutSig : Fin 6 → Nat := fnOfList 0 [0, 0, 0, 1, 2, 3]

/-- Exact `6 × 17` leaf-occurrence matrix `M_4` from Footnote 4 of Sergeev (2012). -/
def m4Matrix : Fin 6 → Fin 17 → Nat
  | 0 => fnOfList 0 [4, 8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => fnOfList 0 [0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 8, 8, 0, 0, 0, 0, 0]
  | 2 => fnOfList 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 8, 8]
  | 3 => fnOfList 0 [12, 16, 16, 24, 24, 24, 24, 16, 16, 16, 24, 24, 16, 16, 16, 24, 24]
  | 4 => fnOfList 0 [14, 20, 20, 24, 24, 24, 24, 24, 24, 24, 36, 36, 24, 24, 24, 36, 36]
  | 5 => fnOfList 0 [7, 10, 10, 12, 12, 12, 12, 12, 12, 12, 18, 18, 12, 12, 12, 18, 18]

/-- Exact `occCount` of every output `r : Fin 6` and input `i : Fin 17` of `b0CSA17to6` equals
`m4Matrix r i`. -/
theorem b0CSA17to6_occ : ∀ (r : Fin 6) (i : Fin 17), (b0CSA17to6 r).occCount i = m4Matrix r i := by
  decide

private theorem sfa5_top_equiv (x u₁ v₁ u₂ v₂ : Bool) :
    let env : Fin 5 → Bool := fnOfList false [x, u₁ && v₁, u₁ || v₁, u₂ && v₂, u₂ || v₂]
    let ab := (sfa5B0 1).eval env
    let aob := (sfa5B0 2).eval env
    let c := xor (xor x u₂) (xor v₂ (xor u₁ v₁))
    let wt := x.toNat + u₁.toNat + v₁.toNat + u₂.toNat + v₂.toNat
    let a := decide (2 ≤ wt)
    let b := decide (4 ≤ wt)
    ab = (a && b) ∧ aob = (a || b) ∧
      2 * (a.toNat + b.toNat) + c.toNat = wt := by
  cases x <;> cases u₁ <;> cases v₁ <;> cases u₂ <;> cases v₂ <;> decide

private theorem b0_tri_spec (a b c : Bool) :
    (a || (b || c)) = decide (1 ≤ b.toNat + c.toNat + a.toNat) ∧
    (((b || c) && a) || (b && c)) = decide (2 ≤ b.toNat + c.toNat + a.toNat) ∧
    (a && (b && c)) = decide (3 ≤ b.toNat + c.toNat + a.toNat) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Exact `17`-bit weighted arithmetic sum conservation of `b0CSA17to6` (`M_4`: `17 == 17`),
proved modularly by chaining `sfa7PrimeB0_spec`, `sfa5_top_equiv`, and `top73B0_spec`. -/
theorem b0CSA17to6_spec (x : Fin 17 → Bool) :
    finSum (fun r : Fin 6 => 2 ^ m4OutSig r * ((b0CSA17to6 r).eval x).toNat) =
      finSum (fun i : Fin 17 => (x i).toNat) := by
  have hA := sfa7PrimeB0_spec (x 3) (x 4) (x 5) (x 6) (x 1) (x 2) (x 0)
  have hB := sfa5_top_equiv (x 7) (x 10) (x 11) (x 8) (x 9)
  have hC := sfa5_top_equiv (x 12) (x 15) (x 16) (x 13) (x 14)
  dsimp only at hA hB hC
  let wtA := (x 3).toNat + (x 4).toNat + (x 5).toNat + (x 6).toNat +
    ((x 1).toNat + (x 2).toNat + (x 0).toNat)
  let wtB := (x 7).toNat + (x 10).toNat + (x 11).toNat + (x 8).toNat + (x 9).toNat
  let wtC := (x 12).toNat + (x 15).toNat + (x 16).toNat + (x 13).toNat + (x 14).toNat
  have hTop := top73B0_spec (decide (2 ≤ wtA)) (decide (4 ≤ wtA)) (decide (6 ≤ wtA))
    (decide (2 ≤ wtB)) (decide (4 ≤ wtB)) (decide (2 ≤ wtC)) (decide (4 ≤ wtC))
  dsimp only at hTop
  have hSortA : ∀ p₂ p₄ p₆ : Bool, (p₄ = true → p₂ = true) → (p₆ = true → p₄ = true) →
      decide (1 ≤ p₂.toNat + p₄.toNat + p₆.toNat) = p₂ ∧
      decide (2 ≤ p₂.toNat + p₄.toNat + p₆.toNat) = p₄ ∧
      decide (3 ≤ p₂.toNat + p₄.toNat + p₆.toNat) = p₆ := by
    intro p₂ p₄ p₆ hp₂ hp₄
    cases p₂ <;> cases p₄ <;> cases p₆ <;> simp_all
  have hmono24 : decide (4 ≤ wtA) = true → decide (2 ≤ wtA) = true := by
    intro h; simp only [decide_eq_true_eq] at h ⊢; omega
  have hmono46 : decide (6 ≤ wtA) = true → decide (4 ≤ wtA) = true := by
    intro h; simp only [decide_eq_true_eq] at h ⊢; omega
  rcases hSortA (decide (2 ≤ wtA)) (decide (4 ≤ wtA)) (decide (6 ≤ wtA)) hmono24 hmono46 with
    ⟨hS1, hS2, hS3⟩
  rw [hS1, hS2, hS3] at hTop
  have hcA : (b0CSA17to6 0).eval x =
      (sfa7PrimeB0 0).eval (fnOfList false [x 3, x 4, x 5, x 6,
        decide (1 ≤ (x 1).toNat + (x 2).toNat + (x 0).toNat),
        decide (2 ≤ (x 1).toNat + (x 2).toNat + (x 0).toNat),
        decide (3 ≤ (x 1).toNat + (x 2).toNat + (x 0).toNat),
        xor (x 1) (xor (x 2) (x 0))]) := by
    simp only [b0CSA17to6, B0Form.eval, eval_b0Xor, sfa7PrimeB0, fnOfList]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
      cases x 4 <;> cases x 5 <;> cases x 6 <;> decide
  have hevA : ∀ k : Fin 4,
      (B0Form.subst (sfa7PrimeB0 ⟨k.val + 1, by omega⟩)
        (fnOfList (.const false) [.var 3, .var 4, .var 5, .var 6,
          .or (.var 0) (.or (.var 1) (.var 2)),
          .or (.and (.or (.var 1) (.var 2)) (.var 0)) (.and (.var 1) (.var 2)),
          .and (.var 0) (.and (.var 1) (.var 2)),
          b0Xor (b0Xor (.var 1) (.var 2)) (.var 0)])).eval x =
      (sfa7PrimeB0 ⟨k.val + 1, by omega⟩).eval (fnOfList false [x 3, x 4, x 5, x 6,
        decide (1 ≤ (x 1).toNat + (x 2).toNat + (x 0).toNat),
        decide (2 ≤ (x 1).toNat + (x 2).toNat + (x 0).toNat),
        decide (3 ≤ (x 1).toNat + (x 2).toNat + (x 0).toNat),
        xor (x 1) (xor (x 2) (x 0))]) := by
    intro k
    rw [B0Form.eval_subst]
    congr 1
    funext i
    rcases i with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 => rfl
    | 4 =>
      simp only [fnOfList, B0Form.eval, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some]
      exact (b0_tri_spec (x 0) (x 1) (x 2)).1
    | 5 =>
      simp only [fnOfList, B0Form.eval, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some]
      exact (b0_tri_spec (x 0) (x 1) (x 2)).2.1
    | 6 =>
      simp only [fnOfList, B0Form.eval, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some]
      exact (b0_tri_spec (x 0) (x 1) (x 2)).2.2
    | 7 => simp [fnOfList, B0Form.eval, eval_b0Xor]
  have hevB : ∀ k : Fin 2,
      (B0Form.subst (sfa5B0 ⟨k.val + 1, by omega⟩)
        (fnOfList (.const false) [.var 7, .and (.var 10) (.var 11), .or (.var 10) (.var 11),
          .and (.var 8) (.var 9), .or (.var 8) (.var 9)])).eval x =
      (sfa5B0 ⟨k.val + 1, by omega⟩).eval
        (fnOfList false [x 7, x 10 && x 11, x 10 || x 11, x 8 && x 9, x 8 || x 9]) := by
    intro k; rw [B0Form.eval_subst]; congr 1; funext i; rcases i with ⟨v, hv⟩
    match v with | 0 | 1 | 2 | 3 | 4 => rfl
  have hevC : ∀ k : Fin 2,
      (B0Form.subst (sfa5B0 ⟨k.val + 1, by omega⟩)
        (fnOfList (.const false) [.var 12, .and (.var 15) (.var 16), .or (.var 15) (.var 16),
          .and (.var 13) (.var 14), .or (.var 13) (.var 14)])).eval x =
      (sfa5B0 ⟨k.val + 1, by omega⟩).eval
        (fnOfList false [x 12, x 15 && x 16, x 15 || x 16, x 13 && x 14, x 13 || x 14]) := by
    intro k; rw [B0Form.eval_subst]; congr 1; funext i; rcases i with ⟨v, hv⟩
    match v with | 0 | 1 | 2 | 3 | 4 => rfl
  have hcB : (b0CSA17to6 1).eval x = xor (xor (x 7) (x 8)) (xor (x 9) (xor (x 10) (x 11))) := by
    simp [b0CSA17to6, eval_b0Xor, B0Form.eval]
  have hcC : (b0CSA17to6 2).eval x = xor (xor (x 12) (x 13)) (xor (x 14) (xor (x 15) (x 16))) := by
    simp [b0CSA17to6, eval_b0Xor, B0Form.eval]
  have htopEval : ∀ r : Fin 3,
      (b0CSA17to6 ⟨r.val + 3, by omega⟩).eval x =
      (top73B0 r).eval (fnOfList false [decide (2 ≤ wtA), decide (4 ≤ wtA), decide (6 ≤ wtA),
        xor (decide (2 ≤ wtA)) (xor (decide (4 ≤ wtA)) (decide (6 ≤ wtA))),
        decide (2 ≤ wtB) && decide (4 ≤ wtB), decide (2 ≤ wtB) || decide (4 ≤ wtB),
        decide (2 ≤ wtC) && decide (4 ≤ wtC), decide (2 ≤ wtC) || decide (4 ≤ wtC)]) := by
    intro r
    have hmatch : ∀ k : Fin 8,
        ((([B0Form.subst (sfa7PrimeB0 1) (fnOfList (.const false) [.var 3, .var 4, .var 5, .var 6,
            .or (.var 0) (.or (.var 1) (.var 2)),
            .or (.and (.or (.var 1) (.var 2)) (.var 0)) (.and (.var 1) (.var 2)),
            .and (.var 0) (.and (.var 1) (.var 2)), b0Xor (b0Xor (.var 1) (.var 2)) (.var 0)]),
          B0Form.subst (sfa7PrimeB0 2) (fnOfList (.const false) [.var 3, .var 4, .var 5, .var 6,
            .or (.var 0) (.or (.var 1) (.var 2)),
            .or (.and (.or (.var 1) (.var 2)) (.var 0)) (.and (.var 1) (.var 2)),
            .and (.var 0) (.and (.var 1) (.var 2)), b0Xor (b0Xor (.var 1) (.var 2)) (.var 0)]),
          B0Form.subst (sfa7PrimeB0 3) (fnOfList (.const false) [.var 3, .var 4, .var 5, .var 6,
            .or (.var 0) (.or (.var 1) (.var 2)),
            .or (.and (.or (.var 1) (.var 2)) (.var 0)) (.and (.var 1) (.var 2)),
            .and (.var 0) (.and (.var 1) (.var 2)), b0Xor (b0Xor (.var 1) (.var 2)) (.var 0)]),
          B0Form.subst (sfa7PrimeB0 4) (fnOfList (.const false) [.var 3, .var 4, .var 5, .var 6,
            .or (.var 0) (.or (.var 1) (.var 2)),
            .or (.and (.or (.var 1) (.var 2)) (.var 0)) (.and (.var 1) (.var 2)),
            .and (.var 0) (.and (.var 1) (.var 2)), b0Xor (b0Xor (.var 1) (.var 2)) (.var 0)]),
          B0Form.subst (sfa5B0 1) (fnOfList (.const false) [.var 7, .and (.var 10) (.var 11),
            .or (.var 10) (.var 11), .and (.var 8) (.var 9), .or (.var 8) (.var 9)]),
          B0Form.subst (sfa5B0 2) (fnOfList (.const false) [.var 7, .and (.var 10) (.var 11),
            .or (.var 10) (.var 11), .and (.var 8) (.var 9), .or (.var 8) (.var 9)]),
          B0Form.subst (sfa5B0 1) (fnOfList (.const false) [.var 12, .and (.var 15) (.var 16),
            .or (.var 15) (.var 16), .and (.var 13) (.var 14), .or (.var 13) (.var 14)]),
          B0Form.subst (sfa5B0 2) (fnOfList (.const false) [.var 12, .and (.var 15) (.var 16),
            .or (.var 15) (.var 16), .and (.var 13) (.var 14), .or (.var 13) (.var 14)])]
          : List (B0Form 17)).getD k.val (.const false))).eval x =
        fnOfList false [decide (2 ≤ wtA), decide (4 ≤ wtA), decide (6 ≤ wtA),
          xor (decide (2 ≤ wtA)) (xor (decide (4 ≤ wtA)) (decide (6 ≤ wtA))),
          decide (2 ≤ wtB) && decide (4 ≤ wtB), decide (2 ≤ wtB) || decide (4 ≤ wtB),
          decide (2 ≤ wtC) && decide (4 ≤ wtC), decide (2 ≤ wtC) || decide (4 ≤ wtC)] k := by
      intro k
      rcases k with ⟨v, hv⟩
      match v with
      | 0 => exact (hevA 0).trans hA.1
      | 1 => exact (hevA 1).trans hA.2.1
      | 2 => exact (hevA 2).trans hA.2.2.1
      | 3 =>
        have hstep := hA.2.2.2.1
        rw [hA.1, hA.2.1, hA.2.2.1] at hstep
        exact (hevA 3).trans hstep
      | 4 => exact (hevB 0).trans hB.1
      | 5 => exact (hevB 1).trans hB.2.1
      | 6 => exact (hevC 0).trans hC.1
      | 7 => exact (hevC 1).trans hC.2.1
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 | 1 | 2 =>
      dsimp only [b0CSA17to6]
      rw [B0Form.eval_subst]
      congr 1
      funext k
      exact hmatch k
  have hlhs : finSum (fun r : Fin 6 => 2 ^ m4OutSig r * ((b0CSA17to6 r).eval x).toNat) =
      ((b0CSA17to6 0).eval x).toNat + ((b0CSA17to6 1).eval x).toNat +
      ((b0CSA17to6 2).eval x).toNat + 2 * ((b0CSA17to6 3).eval x).toNat +
      4 * ((b0CSA17to6 4).eval x).toNat + 8 * ((b0CSA17to6 5).eval x).toNat := by
    rw [finSum_6]
    have h0 : 2 ^ m4OutSig 0 = 1 := by decide
    have h1 : 2 ^ m4OutSig 1 = 1 := by decide
    have h2 : 2 ^ m4OutSig 2 = 1 := by decide
    have h3 : 2 ^ m4OutSig 3 = 2 := by decide
    have h4 : 2 ^ m4OutSig 4 = 4 := by decide
    have h5 : 2 ^ m4OutSig 5 = 8 := by decide
    rw [h0, h1, h2, h3, h4, h5]
    omega
  have hrhs : finSum (fun i : Fin 17 => (x i).toNat) = wtA + wtB + wtC := by
    rw [finSum_17]
    dsimp only [wtA, wtB, wtC]
    omega
  have hAsum := hA.2.2.2.2
  rw [hA.1, hA.2.1, hA.2.2.1] at hAsum
  have ht0 := htopEval 0
  have ht1 := htopEval 1
  have ht2 := htopEval 2
  change (b0CSA17to6 3).eval x = _ at ht0
  change (b0CSA17to6 4).eval x = _ at ht1
  change (b0CSA17to6 5).eval x = _ at ht2
  rw [hlhs, hrhs, hcA, hcB, hcC, ht0, ht1, ht2]
  dsimp only [wtA, wtB, wtC] at hAsum hB hC hTop ⊢
  omega

/-! ## Section 4: Standard `(3, 2)` Full Adders, Prefix-Carry `ADD_2`, & Threshold Comparators -/

/-- Standard `(3, 2)` full adder over `B_2`: outputs `(sum, carry)` with `occCount` `≤ 2` (`sum`: `1`,
`carry`: `2`). -/
def fa3StdB2 : Fin 2 → B2Form 3
  | 0 => b2Xor (.var 0) (b2Xor (.var 1) (.var 2))
  | 1 => b2Or (b2And (.var 0) (.var 1)) (b2And (b2Xor (.var 0) (.var 1)) (.var 2))

/-- Exact `8`-input arithmetic specification of `fa3StdB2`. -/
theorem fa3StdB2_spec (a b c : Bool) :
    let env : Fin 3 → Bool := fnOfList false [a, b, c]
    ((fa3StdB2 0).eval env).toNat + 2 * ((fa3StdB2 1).eval env).toNat =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

private theorem finSum_3 (f : Fin 3 → Nat) : finSum f = f 0 + f 1 + f 2 := by
  have h : List.finRange 3 = [0, 1, 2] := by decide
  simp [finSum, h, Nat.add_assoc]

/-- Exact leaf-size bound for `fa3StdB2` applied to three `B2Form` inputs. -/
theorem leafSize_fa3StdB2_le {n : Nat} (a b c : B2Form n) :
    (b2Subst (fa3StdB2 0) (fnOfList (.const false) [a, b, c])).leafSize ≤
      a.leafSize + b.leafSize + c.leafSize ∧
    (b2Subst (fa3StdB2 1) (fnOfList (.const false) [a, b, c])).leafSize ≤
      2 * (a.leafSize + b.leafSize + c.leafSize) := by
  have h00 : (fa3StdB2 0).occCount 0 = 1 := by decide
  have h01 : (fa3StdB2 0).occCount 1 = 1 := by decide
  have h02 : (fa3StdB2 0).occCount 2 = 1 := by decide
  have h10 : (fa3StdB2 1).occCount 0 = 2 := by decide
  have h11 : (fa3StdB2 1).occCount 1 = 2 := by decide
  have h12 : (fa3StdB2 1).occCount 2 = 1 := by decide
  constructor
  · rw [leafSize_b2Subst, finSum_3, h00, h01, h02]
    change 1 * a.leafSize + 1 * b.leafSize + 1 * c.leafSize ≤ _
    omega
  · rw [leafSize_b2Subst, finSum_3, h10, h11, h12]
    change 2 * a.leafSize + 2 * b.leafSize + 1 * c.leafSize ≤ _
    omega

/-- Standard `(3, 2)` full adder over `B_0`: outputs `(sum, carry)`. -/
def fa3StdB0 : Fin 2 → B0Form 3
  | 0 => b0Xor (.var 0) (b0Xor (.var 1) (.var 2))
  | 1 => .or (.and (.var 0) (.var 1)) (.and (.or (.var 0) (.var 1)) (.var 2))

/-- Exact `8`-input arithmetic specification of `fa3StdB0`. -/
theorem fa3StdB0_spec (a b c : Bool) :
    let env : Fin 3 → Bool := fnOfList false [a, b, c]
    ((fa3StdB0 0).eval env).toNat + 2 * ((fa3StdB0 1).eval env).toNat =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- Exact leaf-size bound for `fa3StdB0` applied to three `B0Form` inputs. -/
theorem leafSize_fa3StdB0_le {n : Nat} (a b c : B0Form n) :
    (B0Form.subst (fa3StdB0 0) (fnOfList (.const false) [a, b, c])).leafSize ≤
      4 * (a.leafSize + b.leafSize + c.leafSize) ∧
    (B0Form.subst (fa3StdB0 1) (fnOfList (.const false) [a, b, c])).leafSize ≤
      2 * (a.leafSize + b.leafSize + c.leafSize) := by
  have h00 : (fa3StdB0 0).occCount 0 = 2 := by decide
  have h01 : (fa3StdB0 0).occCount 1 = 4 := by decide
  have h02 : (fa3StdB0 0).occCount 2 = 4 := by decide
  have h10 : (fa3StdB0 1).occCount 0 = 2 := by decide
  have h11 : (fa3StdB0 1).occCount 1 = 2 := by decide
  have h12 : (fa3StdB0 1).occCount 2 = 1 := by decide
  constructor
  · rw [B0Form.leafSize_subst, finSum_3, h00, h01, h02]
    change 2 * a.leafSize + 4 * b.leafSize + 4 * c.leafSize ≤ _
    omega
  · rw [B0Form.leafSize_subst, finSum_3, h10, h11, h12]
    change 2 * a.leafSize + 2 * b.leafSize + 1 * c.leafSize ≤ _
    omega

/-- Interpret a `List Bool` (LSB-first) as a natural number. -/
def bitsVal : List Bool → Nat
  | [] => 0
  | b :: rest => b.toNat + 2 * bitsVal rest

/-- Prefix carry `carry_k` over `B_2` computing `decide (2^k ≤ sum_{[0, k)} (A + B))`. -/
def carryPrefixB2 {n : Nat} (as bs : List (B2Form n)) : Nat → B2Form n
  | 0 => .const false
  | k + 1 =>
    let a := as.getD k (.const false)
    let b := bs.getD k (.const false)
    b2Or (b2And a b) (b2And (b2Or a b) (carryPrefixB2 as bs k))

/-- Prefix-carry `ADD_2` output bit `k` over `B_2` (`a_k ⊕ b_k ⊕ carry_k`), giving linear
`∑_{i ≤ k}` leaf-size dependence. -/
def add2BitB2 {n : Nat} (as bs : List (B2Form n)) (k : Nat) : B2Form n :=
  let a := as.getD k (.const false)
  let b := bs.getD k (.const false)
  b2Xor (b2Xor a b) (carryPrefixB2 as bs k)

private theorem bitsVal_take_eq {l : List Bool} {k : Nat} :
    bitsVal (l.take (k + 1)) = bitsVal (l.take k) + 2 ^ k * (l.getD k false).toNat := by
  induction l generalizing k with
  | nil => simp [bitsVal]
  | cons x xs ih =>
    cases k with
    | zero => simp [bitsVal]
    | succ k =>
      simp only [List.take_succ_cons, List.getD_cons_succ, bitsVal]
      rw [ih (k := k), Nat.pow_succ', Nat.mul_add, Nat.mul_assoc]
      omega

private theorem bitsVal_drop_eq (l : List Bool) (k : Nat) :
    bitsVal (l.drop k) = (l.getD k false).toNat + 2 * bitsVal (l.drop (k + 1)) := by
  induction l generalizing k with
  | nil => simp [bitsVal]
  | cons y ys ih =>
    cases k with
    | zero => simp [bitsVal]
    | succ k =>
      simp only [List.drop_succ_cons, List.getD_cons_succ]
      exact ih k

private theorem bitsVal_split (l : List Bool) (k : Nat) :
    bitsVal l = bitsVal (l.take k) + 2 ^ k * bitsVal (l.drop k) := by
  induction l generalizing k with
  | nil => simp [bitsVal]
  | cons y ys ih =>
    cases k with
    | zero => simp [bitsVal]
    | succ k =>
      simp only [List.take_succ_cons, List.drop_succ_cons, bitsVal]
      rw [ih k, Nat.pow_succ', Nat.mul_add, Nat.mul_assoc]
      omega

/-- Exact prefix invariant of `carryPrefixB2`: evaluates to `(sum_{[0, k)} ≥ 2^k)`. -/
theorem eval_carryPrefixB2 {n : Nat} (as bs : List (B2Form n)) (k : Nat) (x : Fin n → Bool) :
    let sumA := bitsVal ((as.map (fun f => f.eval x)).take k)
    let sumB := bitsVal ((bs.map (fun f => f.eval x)).take k)
    ((carryPrefixB2 as bs k).eval x).toNat * 2 ^ k ≤ sumA + sumB ∧
    sumA + sumB < ((carryPrefixB2 as bs k).eval x).toNat * 2 ^ k + 2 ^ k ∧
    ((carryPrefixB2 as bs k).eval x = decide (2 ^ k ≤ sumA + sumB)) := by
  induction k with
  | zero => simp [carryPrefixB2, B2Form.eval, bitsVal]
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3⟩
    simp only [carryPrefixB2, B2Form.eval]
    have htA : bitsVal ((as.map (fun f => f.eval x)).take (k + 1)) =
        bitsVal ((as.map (fun f => f.eval x)).take k) +
        2 ^ k * ((as.getD k (.const false)).eval x).toNat := by
      rw [bitsVal_take_eq]
      congr 2
      simp only [List.getD, List.getElem?_map]
      cases hget : as[k]? <;> simp [B2Form.eval]
    have htB : bitsVal ((bs.map (fun f => f.eval x)).take (k + 1)) =
        bitsVal ((bs.map (fun f => f.eval x)).take k) +
        2 ^ k * ((bs.getD k (.const false)).eval x).toNat := by
      rw [bitsVal_take_eq]
      congr 2
      simp only [List.getD, List.getElem?_map]
      cases hget : bs[k]? <;> simp [B2Form.eval]
    rw [htA, htB, Nat.pow_succ']
    cases ha : (as.getD k (.const false)).eval x <;>
    cases hb : (bs.getD k (.const false)).eval x <;>
    cases hc : (carryPrefixB2 as bs k).eval x <;>
    (rw [hc] at h1 h2;
     simp only [Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or,
       Bool.toNat_true, Bool.toNat_false, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.add_zero] at h1 h2 ⊢;
     refine ⟨by omega, by omega, ?_⟩;
     simp; omega)

/-- Exact arithmetic specification of `add2BitB2`: extracts bit `k` of the sum `A + B`. -/
theorem eval_add2BitB2 {n : Nat} (as bs : List (B2Form n)) (k : Nat) (x : Fin n → Bool) :
    let sumA := bitsVal (as.map (fun f => f.eval x))
    let sumB := bitsVal (bs.map (fun f => f.eval x))
    (add2BitB2 as bs k).eval x = decide (((sumA + sumB) / 2 ^ k) % 2 = 1) := by
  have hdecA := bitsVal_split (as.map (fun f => f.eval x)) k
  have hdecB := bitsVal_split (bs.map (fun f => f.eval x)) k
  have hdropA := bitsVal_drop_eq (as.map (fun f => f.eval x)) k
  have hdropB := bitsVal_drop_eq (bs.map (fun f => f.eval x)) k
  have hgetA : (as.map (fun f => f.eval x)).getD k false = (as.getD k (.const false)).eval x := by
    simp only [List.getD, List.getElem?_map]
    cases as[k]? <;> rfl
  have hgetB : (bs.map (fun f => f.eval x)).getD k false = (bs.getD k (.const false)).eval x := by
    simp only [List.getD, List.getElem?_map]
    cases bs[k]? <;> rfl
  rw [hgetA] at hdropA
  rw [hgetB] at hdropB
  have hcp := eval_carryPrefixB2 as bs k x
  rcases hcp with ⟨hc1, hc2, _⟩
  let takeA := bitsVal ((as.map (fun f => f.eval x)).take k)
  let takeB := bitsVal ((bs.map (fun f => f.eval x)).take k)
  let tailA := bitsVal ((as.map (fun f => f.eval x)).drop (k + 1))
  let tailB := bitsVal ((bs.map (fun f => f.eval x)).drop (k + 1))
  let ak := (as.getD k (.const false)).eval x
  let bk := (bs.getD k (.const false)).eval x
  let ck := (carryPrefixB2 as bs k).eval x
  have hc1' : ck.toNat * 2 ^ k ≤ takeA + takeB := hc1
  have hc2' : takeA + takeB < ck.toNat * 2 ^ k + 2 ^ k := hc2
  have hrem : takeA + takeB - ck.toNat * 2 ^ k < 2 ^ k := by omega
  have hpowPos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hsum : bitsVal (as.map (fun f => f.eval x)) + bitsVal (bs.map (fun f => f.eval x)) =
      (takeA + takeB - ck.toNat * 2 ^ k) +
      2 ^ k * (ak.toNat + bk.toNat + ck.toNat + 2 * (tailA + tailB)) := by
    have hdecA' : bitsVal (as.map (fun f => f.eval x)) = takeA + 2 ^ k * (ak.toNat + 2 * tailA) := by
      rw [hdecA, hdropA]
    have hdecB' : bitsVal (bs.map (fun f => f.eval x)) = takeB + 2 ^ k * (bk.toNat + 2 * tailB) := by
      rw [hdecB, hdropB]
    have hmul : 2 ^ k * (ak.toNat + 2 * tailA) + 2 ^ k * (bk.toNat + 2 * tailB) + ck.toNat * 2 ^ k =
        2 ^ k * (ak.toNat + bk.toNat + ck.toNat + 2 * (tailA + tailB)) := by
      calc 2 ^ k * (ak.toNat + 2 * tailA) + 2 ^ k * (bk.toNat + 2 * tailB) + ck.toNat * 2 ^ k
          = 2 ^ k * (ak.toNat + 2 * tailA) + 2 ^ k * (bk.toNat + 2 * tailB) + 2 ^ k * ck.toNat := by
            rw [Nat.mul_comm ck.toNat (2 ^ k)]
        _ = 2 ^ k * (ak.toNat + 2 * tailA + (bk.toNat + 2 * tailB) + ck.toNat) := by
            rw [← Nat.mul_add, ← Nat.mul_add]
        _ = 2 ^ k * (ak.toNat + bk.toNat + ck.toNat + 2 * (tailA + tailB)) := by
            congr 1; omega
    rw [hdecA', hdecB', ← hmul]
    omega
  have hdiv : (bitsVal (as.map (fun f => f.eval x)) + bitsVal (bs.map (fun f => f.eval x))) / 2 ^ k =
      ak.toNat + bk.toNat + ck.toNat + 2 * (tailA + tailB) := by
    rw [hsum, Nat.add_mul_div_left _ _ hpowPos, Nat.div_eq_of_lt hrem, Nat.zero_add]
  dsimp only [add2BitB2, B2Form.eval]
  rw [hdiv]
  change xor (xor ak bk) ck = decide ((ak.toNat + bk.toNat + ck.toNat + 2 * (tailA + tailB)) % 2 = 1)
  cases ak <;> cases bk <;> cases ck <;> simp

/-- Exact leaf-size bound for `carryPrefixB2` summing `2 * (a_i.leafSize + b_i.leafSize)`
over `0 ≤ i < k`. -/
theorem leafSize_carryPrefixB2_le {n : Nat} (as bs : List (B2Form n)) (k : Nat) :
    (carryPrefixB2 as bs k).leafSize ≤
      2 * (listSum (List.range k) fun i =>
        (as.getD i (.const false)).leafSize + (bs.getD i (.const false)).leafSize) := by
  induction k with
  | zero => simp [carryPrefixB2, B2Form.leafSize]
  | succ k ih =>
    simp only [carryPrefixB2, B2Form.leafSize, List.range_succ, listSum_append, listSum_cons,
      listSum_nil]
    omega

/-- Exact leaf-size bound for `add2BitB2` summing up to index `k`. -/
theorem leafSize_add2BitB2_le {n : Nat} (as bs : List (B2Form n)) (k : Nat) :
    (add2BitB2 as bs k).leafSize ≤
      2 * (listSum (List.range (k + 1)) fun i =>
        (as.getD i (.const false)).leafSize + (bs.getD i (.const false)).leafSize) := by
  have hcp := leafSize_carryPrefixB2_le as bs k
  simp only [add2BitB2, B2Form.leafSize, List.range_succ, listSum_append, listSum_cons, listSum_nil]
  omega

/-- Prefix carry `carry_k` over `B_0` computing `decide (2^k ≤ sum_{[0, k)} (A + B))`. -/
def carryPrefixB0 {n : Nat} (as bs : List (B0Form n)) : Nat → B0Form n
  | 0 => .const false
  | k + 1 =>
    let a := as.getD k (.const false)
    let b := bs.getD k (.const false)
    .or (.and a b) (.and (.or a b) (carryPrefixB0 as bs k))

/-- Prefix-carry `ADD_2` output bit `k` over `B_0` (`a_k ⊕ b_k ⊕ carry_k`). -/
def add2BitB0 {n : Nat} (as bs : List (B0Form n)) (k : Nat) : B0Form n :=
  let a := as.getD k (.const false)
  let b := bs.getD k (.const false)
  b0Xor (b0Xor a b) (carryPrefixB0 as bs k)

/-- Exact prefix invariant of `carryPrefixB0`. -/
theorem eval_carryPrefixB0 {n : Nat} (as bs : List (B0Form n)) (k : Nat) (x : Fin n → Bool) :
    let sumA := bitsVal ((as.map (fun f => f.eval x)).take k)
    let sumB := bitsVal ((bs.map (fun f => f.eval x)).take k)
    ((carryPrefixB0 as bs k).eval x).toNat * 2 ^ k ≤ sumA + sumB ∧
    sumA + sumB < ((carryPrefixB0 as bs k).eval x).toNat * 2 ^ k + 2 ^ k ∧
    ((carryPrefixB0 as bs k).eval x = decide (2 ^ k ≤ sumA + sumB)) := by
  induction k with
  | zero => simp [carryPrefixB0, B0Form.eval, bitsVal]
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3⟩
    simp only [carryPrefixB0, B0Form.eval]
    have htA : bitsVal ((as.map (fun f => f.eval x)).take (k + 1)) =
        bitsVal ((as.map (fun f => f.eval x)).take k) +
        2 ^ k * ((as.getD k (.const false)).eval x).toNat := by
      rw [bitsVal_take_eq]
      congr 2
      simp only [List.getD, List.getElem?_map]
      cases hget : as[k]? <;> simp [B0Form.eval]
    have htB : bitsVal ((bs.map (fun f => f.eval x)).take (k + 1)) =
        bitsVal ((bs.map (fun f => f.eval x)).take k) +
        2 ^ k * ((bs.getD k (.const false)).eval x).toNat := by
      rw [bitsVal_take_eq]
      congr 2
      simp only [List.getD, List.getElem?_map]
      cases hget : bs[k]? <;> simp [B0Form.eval]
    rw [htA, htB, Nat.pow_succ']
    cases ha : (as.getD k (.const false)).eval x <;>
    cases hb : (bs.getD k (.const false)).eval x <;>
    cases hc : (carryPrefixB0 as bs k).eval x <;>
    (rw [hc] at h1 h2;
     simp only [Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or,
       Bool.toNat_true, Bool.toNat_false, Nat.mul_zero, Nat.mul_one, Nat.zero_mul, Nat.add_zero] at h1 h2 ⊢;
     refine ⟨by omega, by omega, ?_⟩;
     simp; omega)

/-- Exact arithmetic specification of `add2BitB0`: extracts bit `k` of the sum `A + B`. -/
theorem eval_add2BitB0 {n : Nat} (as bs : List (B0Form n)) (k : Nat) (x : Fin n → Bool) :
    let sumA := bitsVal (as.map (fun f => f.eval x))
    let sumB := bitsVal (bs.map (fun f => f.eval x))
    (add2BitB0 as bs k).eval x = decide (((sumA + sumB) / 2 ^ k) % 2 = 1) := by
  have hdecA := bitsVal_split (as.map (fun f => f.eval x)) k
  have hdecB := bitsVal_split (bs.map (fun f => f.eval x)) k
  have hdropA := bitsVal_drop_eq (as.map (fun f => f.eval x)) k
  have hdropB := bitsVal_drop_eq (bs.map (fun f => f.eval x)) k
  have hgetA : (as.map (fun f => f.eval x)).getD k false = (as.getD k (.const false)).eval x := by
    simp only [List.getD, List.getElem?_map]
    cases as[k]? <;> rfl
  have hgetB : (bs.map (fun f => f.eval x)).getD k false = (bs.getD k (.const false)).eval x := by
    simp only [List.getD, List.getElem?_map]
    cases bs[k]? <;> rfl
  rw [hgetA] at hdropA
  rw [hgetB] at hdropB
  have hcp := eval_carryPrefixB0 as bs k x
  rcases hcp with ⟨hc1, hc2, _⟩
  let takeA := bitsVal ((as.map (fun f => f.eval x)).take k)
  let takeB := bitsVal ((bs.map (fun f => f.eval x)).take k)
  let tailA := bitsVal ((as.map (fun f => f.eval x)).drop (k + 1))
  let tailB := bitsVal ((bs.map (fun f => f.eval x)).drop (k + 1))
  let ak := (as.getD k (.const false)).eval x
  let bk := (bs.getD k (.const false)).eval x
  let ck := (carryPrefixB0 as bs k).eval x
  have hc1' : ck.toNat * 2 ^ k ≤ takeA + takeB := hc1
  have hc2' : takeA + takeB < ck.toNat * 2 ^ k + 2 ^ k := hc2
  have hrem : takeA + takeB - ck.toNat * 2 ^ k < 2 ^ k := by omega
  have hpowPos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hsum : bitsVal (as.map (fun f => f.eval x)) + bitsVal (bs.map (fun f => f.eval x)) =
      (takeA + takeB - ck.toNat * 2 ^ k) +
      2 ^ k * (ak.toNat + bk.toNat + ck.toNat + 2 * (tailA + tailB)) := by
    have hdecA' : bitsVal (as.map (fun f => f.eval x)) = takeA + 2 ^ k * (ak.toNat + 2 * tailA) := by
      rw [hdecA, hdropA]
    have hdecB' : bitsVal (bs.map (fun f => f.eval x)) = takeB + 2 ^ k * (bk.toNat + 2 * tailB) := by
      rw [hdecB, hdropB]
    have hmul : 2 ^ k * (ak.toNat + 2 * tailA) + 2 ^ k * (bk.toNat + 2 * tailB) + ck.toNat * 2 ^ k =
        2 ^ k * (ak.toNat + bk.toNat + ck.toNat + 2 * (tailA + tailB)) := by
      calc 2 ^ k * (ak.toNat + 2 * tailA) + 2 ^ k * (bk.toNat + 2 * tailB) + ck.toNat * 2 ^ k
          = 2 ^ k * (ak.toNat + 2 * tailA) + 2 ^ k * (bk.toNat + 2 * tailB) + 2 ^ k * ck.toNat := by
            rw [Nat.mul_comm ck.toNat (2 ^ k)]
        _ = 2 ^ k * (ak.toNat + 2 * tailA + (bk.toNat + 2 * tailB) + ck.toNat) := by
            rw [← Nat.mul_add, ← Nat.mul_add]
        _ = 2 ^ k * (ak.toNat + bk.toNat + ck.toNat + 2 * (tailA + tailB)) := by
            congr 1; omega
    rw [hdecA', hdecB', ← hmul]
    omega
  have hdiv : (bitsVal (as.map (fun f => f.eval x)) + bitsVal (bs.map (fun f => f.eval x))) / 2 ^ k =
      ak.toNat + bk.toNat + ck.toNat + 2 * (tailA + tailB) := by
    rw [hsum, Nat.add_mul_div_left _ _ hpowPos, Nat.div_eq_of_lt hrem, Nat.zero_add]
  dsimp only [add2BitB0]
  rw [eval_b0Xor, eval_b0Xor, hdiv]
  change xor (xor ak bk) ck = decide ((ak.toNat + bk.toNat + ck.toNat + 2 * (tailA + tailB)) % 2 = 1)
  cases ak <;> cases bk <;> cases ck <;> simp

/-- Exact leaf-size bound for `carryPrefixB0`. -/
theorem leafSize_carryPrefixB0_le {n : Nat} (as bs : List (B0Form n)) (k : Nat) :
    (carryPrefixB0 as bs k).leafSize ≤
      2 * (listSum (List.range k) fun i =>
        (as.getD i (.const false)).leafSize + (bs.getD i (.const false)).leafSize) := by
  induction k with
  | zero => simp [carryPrefixB0, B0Form.leafSize]
  | succ k ih =>
    simp only [carryPrefixB0, B0Form.leafSize, List.range_succ, listSum_append, listSum_cons,
      listSum_nil]
    omega

/-- Exact leaf-size bound for `add2BitB0`. -/
theorem leafSize_add2BitB0_le {n : Nat} (as bs : List (B0Form n)) (k : Nat) :
    (add2BitB0 as bs k).leafSize ≤
      4 * (listSum (List.range (k + 1)) fun i =>
        (as.getD i (.const false)).leafSize + (bs.getD i (.const false)).leafSize) := by
  have hcp := leafSize_carryPrefixB0_le as bs k
  simp only [add2BitB0, leafSize_b0Xor, List.range_succ, listSum_append, listSum_cons, listSum_nil]
  omega

/-- Encode a natural number `t` into `B` LSB-first constant `B2Form` bits. -/
def constBitsB2 (n : Nat) : Nat → Nat → List (B2Form n)
  | 0, _ => []
  | B + 1, t => .const (t % 2 == 1) :: constBitsB2 n B (t / 2)

/-- Encode a natural number `t` into `B` LSB-first constant `B0Form` bits. -/
def constBitsB0 (n : Nat) : Nat → Nat → List (B0Form n)
  | 0, _ => []
  | B + 1, t => .const (t % 2 == 1) :: constBitsB0 n B (t / 2)

private theorem constBitsB2_length (n B t : Nat) : (constBitsB2 n B t).length = B := by
  induction B generalizing t with
  | zero => rfl
  | succ B ih => simp [constBitsB2, ih]

private theorem constBitsB0_length (n B t : Nat) : (constBitsB0 n B t).length = B := by
  induction B generalizing t with
  | zero => rfl
  | succ B ih => simp [constBitsB0, ih]

private theorem constBitsB2_leafSize (n B v i : Nat) :
    ((constBitsB2 n B v).getD i (.const false)).leafSize = 0 := by
  induction B generalizing v i with
  | zero => simp [constBitsB2, B2Form.leafSize]
  | succ B ih =>
    cases i with
    | zero => simp [constBitsB2, B2Form.leafSize]
    | succ i => exact ih (v / 2) i

private theorem constBitsB0_leafSize (n B v i : Nat) :
    ((constBitsB0 n B v).getD i (.const false)).leafSize = 0 := by
  induction B generalizing v i with
  | zero => simp [constBitsB0, B0Form.leafSize]
  | succ B ih =>
    cases i with
    | zero => simp [constBitsB0, B0Form.leafSize]
    | succ i => exact ih (v / 2) i

private theorem listSum_range_getD_eq {α : Type} (d : α) (f : α → Nat) (l : List α) :
    (listSum (List.range l.length) fun i => f (l.getD i d)) = listSum l f := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.length_cons, List.range_succ_eq_map, listSum_cons, List.getD_cons_zero]
    have hsucc : ∀ a, (y :: ys).getD (a + 1) d = ys.getD a d := fun _ => rfl
    have hmap : ∀ (k : List Nat),
        listSum (k.map Nat.succ) (fun i => f ((y :: ys).getD i d)) =
        listSum k (fun i => f (ys.getD i d)) := by
      intro k; induction k with
      | nil => rfl
      | cons a k ihk => simp only [List.map_cons, listSum_cons, hsucc, ihk]
    rw [hmap, ih]

private theorem nat_mod_two_mul (t M : Nat) (hM : 0 < M) :
    t % (2 * M) = t % 2 + 2 * (t / 2 % M) := by
  have h1 : t = 2 * (t / 2) + t % 2 := (Nat.div_add_mod t 2).symm
  have h2 : t / 2 = M * (t / 2 / M) + t / 2 % M := (Nat.div_add_mod (t / 2) M).symm
  have hlt1 : t % 2 < 2 := Nat.mod_lt t (by omega)
  have hltM : t / 2 % M < M := Nat.mod_lt (t / 2) hM
  have h3 : (2 * M) * (t / 2 / M) + (t % 2 + 2 * (t / 2 % M)) = t := by
    calc
      (2 * M) * (t / 2 / M) + (t % 2 + 2 * (t / 2 % M))
          = 2 * (M * (t / 2 / M) + t / 2 % M) + t % 2 := by
            rw [Nat.mul_add, Nat.mul_assoc]; omega
      _ = 2 * (t / 2) + t % 2 := by rw [← h2]
      _ = t := by rw [← h1]
  calc
    t % (2 * M) = ((2 * M) * (t / 2 / M) + (t % 2 + 2 * (t / 2 % M))) % (2 * M) := by rw [h3]
    _ = (t % 2 + 2 * (t / 2 % M)) % (2 * M) := Nat.mul_add_mod _ _ _
    _ = t % 2 + 2 * (t / 2 % M) := Nat.mod_eq_of_lt (by omega)

/-- `constBitsB2` evaluates to `t % 2 ^ B`. -/
theorem eval_constBitsB2 (n B t : Nat) (x : Fin n → Bool) :
    bitsVal ((constBitsB2 n B t).map (fun f => f.eval x)) = t % 2 ^ B := by
  induction B generalizing t with
  | zero => simp [constBitsB2, bitsVal, Nat.pow_zero, Nat.mod_one]
  | succ B ih =>
    simp only [constBitsB2, List.map_cons, bitsVal, B2Form.eval, ih (t / 2), Nat.pow_succ']
    rw [nat_mod_two_mul t (2 ^ B) (Nat.two_pow_pos B)]
    cases h : (t % 2 == 1)
    · have hm : t % 2 = 0 := by simp at h; omega
      simp [hm]
    · have hm : t % 2 = 1 := by simp at h; exact h
      simp [hm]

/-- `constBitsB0` evaluates to `t % 2 ^ B`. -/
theorem eval_constBitsB0 (n B t : Nat) (x : Fin n → Bool) :
    bitsVal ((constBitsB0 n B t).map (fun f => f.eval x)) = t % 2 ^ B := by
  induction B generalizing t with
  | zero => simp [constBitsB0, bitsVal, Nat.pow_zero, Nat.mod_one]
  | succ B ih =>
    simp only [constBitsB0, List.map_cons, bitsVal, B0Form.eval, ih (t / 2), Nat.pow_succ']
    rw [nat_mod_two_mul t (2 ^ B) (Nat.two_pow_pos B)]
    cases h : (t % 2 == 1)
    · have hm : t % 2 = 0 := by simp at h; omega
      simp [hm]
    · have hm : t % 2 = 1 := by simp at h; exact h
      simp [hm]

/-- Constant threshold comparator `ys ≥ t` over `B_2` via two's-complement carry out
`ys + (2^B - t) ≥ 2^B` (`B = ys.length`). -/
def geConstB2 {n : Nat} (ys : List (B2Form n)) (t : Nat) : B2Form n :=
  if t == 0 then .const true
  else if 2 ^ ys.length ≤ t then .const false
  else carryPrefixB2 ys (constBitsB2 n ys.length (2 ^ ys.length - t)) ys.length

/-- Constant threshold comparator `ys ≥ t` over `B_0` via two's-complement carry out
`ys + (2^B - t) ≥ 2^B` (`B = ys.length`). -/
def geConstB0 {n : Nat} (ys : List (B0Form n)) (t : Nat) : B0Form n :=
  if t == 0 then .const true
  else if 2 ^ ys.length ≤ t then .const false
  else carryPrefixB0 ys (constBitsB0 n ys.length (2 ^ ys.length - t)) ys.length

private theorem bitsVal_lt_pow {l : List Bool} : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [bitsVal, List.length_cons, Nat.pow_succ']
    cases b <;> simp <;> omega

/-- Exact correctness of `geConstB2`: evaluates to `decide (t ≤ bitsVal ys)`. -/
theorem eval_geConstB2 {n : Nat} (ys : List (B2Form n)) (t : Nat) (x : Fin n → Bool) :
    (geConstB2 ys t).eval x = decide (t ≤ bitsVal (ys.map (fun f => f.eval x))) := by
  dsimp only [geConstB2]
  by_cases ht0 : t = 0
  · subst ht0; simp [B2Form.eval]
  · have hne : (t == 0) = false := beq_false_of_ne ht0
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hge : 2 ^ ys.length ≤ t
    · simp only [hge, ↓reduceIte, B2Form.eval]
      have hlt : bitsVal (ys.map (fun f => f.eval x)) < 2 ^ ys.length := by
        simpa [List.length_map] using bitsVal_lt_pow (l := ys.map (fun f => f.eval x))
      have hnt : ¬ (t ≤ bitsVal (ys.map (fun f => f.eval x))) := by omega
      simp [hnt]
    · simp only [hge, ↓reduceIte]
      have hcp := (eval_carryPrefixB2 ys (constBitsB2 n ys.length (2 ^ ys.length - t))
        ys.length x).2.2
      rw [hcp]
      have htake1 : ((ys.map (fun f => f.eval x)).take ys.length) = ys.map (fun f => f.eval x) := by
        simp [List.take_of_length_le]
      have htake2 : (((constBitsB2 n ys.length (2 ^ ys.length - t)).map
          (fun f => f.eval x)).take ys.length) =
          (constBitsB2 n ys.length (2 ^ ys.length - t)).map (fun f => f.eval x) := by
        apply List.take_of_length_le
        simp [constBitsB2_length]
      rw [htake1, htake2, eval_constBitsB2]
      have hmod : (2 ^ ys.length - t) % 2 ^ ys.length = 2 ^ ys.length - t :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hiff : 2 ^ ys.length ≤ bitsVal (ys.map (fun f => f.eval x)) + (2 ^ ys.length - t) ↔
          t ≤ bitsVal (ys.map (fun f => f.eval x)) := by omega
      simp [hiff]

/-- Exact correctness of `geConstB0`: evaluates to `decide (t ≤ bitsVal ys)`. -/
theorem eval_geConstB0 {n : Nat} (ys : List (B0Form n)) (t : Nat) (x : Fin n → Bool) :
    (geConstB0 ys t).eval x = decide (t ≤ bitsVal (ys.map (fun f => f.eval x))) := by
  dsimp only [geConstB0]
  by_cases ht0 : t = 0
  · subst ht0; simp [B0Form.eval]
  · have hne : (t == 0) = false := beq_false_of_ne ht0
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hge : 2 ^ ys.length ≤ t
    · simp only [hge, ↓reduceIte, B0Form.eval]
      have hlt : bitsVal (ys.map (fun f => f.eval x)) < 2 ^ ys.length := by
        simpa [List.length_map] using bitsVal_lt_pow (l := ys.map (fun f => f.eval x))
      have hnt : ¬ (t ≤ bitsVal (ys.map (fun f => f.eval x))) := by omega
      simp [hnt]
    · simp only [hge, ↓reduceIte]
      have hcp := (eval_carryPrefixB0 ys (constBitsB0 n ys.length (2 ^ ys.length - t))
        ys.length x).2.2
      rw [hcp]
      have htake1 : ((ys.map (fun f => f.eval x)).take ys.length) = ys.map (fun f => f.eval x) := by
        simp [List.take_of_length_le]
      have htake2 : (((constBitsB0 n ys.length (2 ^ ys.length - t)).map
          (fun f => f.eval x)).take ys.length) =
          (constBitsB0 n ys.length (2 ^ ys.length - t)).map (fun f => f.eval x) := by
        apply List.take_of_length_le
        simp [constBitsB0_length]
      rw [htake1, htake2, eval_constBitsB0]
      have hmod : (2 ^ ys.length - t) % 2 ^ ys.length = 2 ^ ys.length - t :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hiff : 2 ^ ys.length ≤ bitsVal (ys.map (fun f => f.eval x)) + (2 ^ ys.length - t) ↔
          t ≤ bitsVal (ys.map (fun f => f.eval x)) := by omega
      simp [hiff]

/-- Exact leaf-size bound for `geConstB2`. -/
theorem leafSize_geConstB2_le {n : Nat} (ys : List (B2Form n)) (t : Nat) :
    (geConstB2 ys t).leafSize ≤ 2 * listSum ys B2Form.leafSize := by
  dsimp only [geConstB2]
  split
  · simp [B2Form.leafSize]
  · split
    · simp [B2Form.leafSize]
    · refine Nat.le_trans (leafSize_carryPrefixB2_le ys _ ys.length) ?_
      have h1 : (listSum (List.range ys.length) fun i =>
          (ys.getD i (.const false)).leafSize +
            ((constBitsB2 n ys.length (2 ^ ys.length - t)).getD i (.const false)).leafSize) =
          listSum (List.range ys.length) fun i => (ys.getD i (.const false)).leafSize :=
        listSum_congr fun i _ => by rw [constBitsB2_leafSize, Nat.add_zero]
      rw [h1, listSum_range_getD_eq (.const false) B2Form.leafSize ys]
      exact Nat.le_refl _

/-- Exact leaf-size bound for `geConstB0`. -/
theorem leafSize_geConstB0_le {n : Nat} (ys : List (B0Form n)) (t : Nat) :
    (geConstB0 ys t).leafSize ≤ 2 * listSum ys B0Form.leafSize := by
  dsimp only [geConstB0]
  split
  · simp [B0Form.leafSize]
  · split
    · simp [B0Form.leafSize]
    · refine Nat.le_trans (leafSize_carryPrefixB0_le ys _ ys.length) ?_
      have h1 : (listSum (List.range ys.length) fun i =>
          (ys.getD i (.const false)).leafSize +
            ((constBitsB0 n ys.length (2 ^ ys.length - t)).getD i (.const false)).leafSize) =
          listSum (List.range ys.length) fun i => (ys.getD i (.const false)).leafSize :=
        listSum_congr fun i _ => by rw [constBitsB0_leafSize, Nat.add_zero]
      rw [h1, listSum_range_getD_eq (.const false) B0Form.leafSize ys]
      exact Nat.le_refl _

end PNP.Sergeev12FormulaEncoderCore
