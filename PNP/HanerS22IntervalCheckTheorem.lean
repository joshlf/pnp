/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HanerS22ANFAndSchnorrLBCore
import PNP.HanerS22AndOrChainAndComparisonCore

/-!
# Exact Multiplicative Complexity of Interval Checking (Theorem 1 & Repaired Listing 2)

This module completes the formalization of Sections 3.2 and 4 of Thomas Häner and
Mathias Soeken, *The multiplicative complexity of interval checking*
(`arXiv:2201.10200v1`, 2022), establishing Lemmas 4–7, the repaired Listing 2 circuit
construction, Theorem 1 (`c_∧([a ≤ x < b]) = n - min(j_a, j_b) - 1 - δ_{j_a, j_b}` for
all `n > 0` and `0 ≤ a < b < 2^n`), the strict `> 2x` AND-gate savings separation, and
kernel-checked counterexamples refuting the unguarded/unparenthesized defects in the
published pseudocode and proof.

## Main Contents

1. **Boolean Identities (`Section 1`, Eqs. `(5)`, `(6)`, `(7a)–(7c)`, `(8a)–(8e)`, `(9a)–(9d)`):**
   - Pointwise identities underlying prefix stripping, `ite`-propagation, and terminal cases.
2. **Upper-Bound DAG Constructions (`Section 2`, Lemmas 4 & 5):**
   - Prefix-aligned recursive `iteBarDAG` (`eval_iteBarDAG`, `andCount_iteBarDAG`) and
     `xorChainsDAG` (`eval_xorChainsDAG`, `andCount_xorChainsDAG`), matching the paper's
     upper bounds `u(ite(x, ¬f_2, f_1))` and `u(f_1 ⊕ f_2)` to the exact AND gate.
3. **Algebraic Degree Lower Bounds (`Section 3`, Lemmas 6 & 7):**
   - Exact largest-differing-index degree-`ℓ` witness (`lemma6_sameLen_xor_monomials`)
     and exact algebraic degree formula (`anfDeg_xorChains_eq`).
4. **Repaired Listing 2, Theorem 1, `> 2x` Savings & Refutations (`Section 4`):**
   - Explicit `a = 0` branch (`[0 ≤ x < b] = ¬[b ≤ x]`), explicit parenthesized AST
     nesting `(x_i ⊕ x_j) ◦ (x_i^{negop} ◦̄ f^{j_a < j_b})` in `repairedListing2DAG`,
     Theorem 1 (`anfDeg_intervalCheck_eq`, `multComp_intervalCheck_eq`), single-comparison
     dominance (`multComp_intervalCheck_le_max_single`), `> 2x` separation on
     `[1 ≤ x < 2^n - 1]`, and formal counterexamples for omitted `a = 0` handling,
     `b = 2^n`, unparenthesized `∧ > ∨` precedence, and unaligned variable prefixes.
-/

namespace PNP.HanerS22IntervalCheckTheorem

open PNP.HanerS22ANFAndSchnorrLBCore
open PNP.HanerS22AndOrChainAndComparisonCore

/-! ## Section 1: Boolean Identities (Eqs. 5, 6, 7a–7c, 8a–8e, 9a–9d) -/

/-- The if-then-else Boolean connective `ite(x, f, g) := (x ∧ f) ⊕ (¬x ∧ g)`. -/
def iteBool (x f g : Bool) : Bool := Bool.xor (x && f) ((!x) && g)

/-- The `n`-bit interval checking predicate `[a ≤ x < b]`. -/
def intervalCheckFn (n a b : Nat) (x : Fin n → Bool) : Bool :=
  decide (a ≤ valOfBits x ∧ valOfBits x < b)

/-- Closed-form multiplicative complexity formula from Theorem 1 (`Eq. (1)`). -/
def intervalMultCompFormula (n a b : Nat) : Nat :=
  let ja := trailingZeros n a
  let jb := trailingZeros n b
  if ja ≠ jb then n - min ja jb - 1 else n - ja - 2

/-- Eq. `(5)`: for `a < b`, `[a ≤ x < b] = [a ≤ x] ⊕ [b ≤ x]`. -/
theorem intervalCheckFn_eq_xor_geConst {n a b : Nat} (hab : a < b) (x : Fin n → Bool) :
    intervalCheckFn n a b x = Bool.xor (geConstFn n a x) (geConstFn n b x) := by
  unfold intervalCheckFn geConstFn
  by_cases ha : a ≤ valOfBits x <;> by_cases hb : b ≤ valOfBits x
  · simp [ha, hb, show ¬ (valOfBits x < b) by omega]
  · simp [ha, hb, show valOfBits x < b by omega]
  · exfalso; omega
  · simp [ha, hb]

/-- `a = 0` identity: `[0 ≤ x < b] = ¬[b ≤ x]`. -/
theorem intervalCheckFn_zero_eq_not_geConst (n b : Nat) (x : Fin n → Bool) :
    intervalCheckFn n 0 b x = !(geConstFn n b x) := by
  unfold intervalCheckFn geConstFn
  by_cases hb : b ≤ valOfBits x
  · simp [hb, show ¬ (valOfBits x < b) by omega]
  · simp [hb, show valOfBits x < b by omega]

private theorem beq_false_true : (false == true) = false := rfl
private theorem beq_true_false : (true == false) = false := rfl

/-- Eq. `(6)` (AND case): `x ⊕ (x ∧ f) = x ∧ ¬f`. -/
theorem eq6_and (x f : Bool) : Bool.xor x (x && f) = (x && !f) := by cases x <;> cases f <;> rfl

/-- Eq. `(6)` (OR case): `x ⊕ (x ∨ f) = ¬x ∧ f`. -/
theorem eq6_or (x f : Bool) : Bool.xor x (x || f) = ((!x) && f) := by cases x <;> cases f <;> rfl

/-- Eq. `(7a)`: `(x ∧ f_1) ⊕ (x ∧ f_2) = x ∧ (f_1 ⊕ f_2)`. -/
theorem eq7a (x f1 f2 : Bool) : Bool.xor (x && f1) (x && f2) = (x && Bool.xor f1 f2) := by
  cases x <;> cases f1 <;> cases f2 <;> rfl

/-- Eq. `(7b)`: `(x ∨ f_1) ⊕ (x ∨ f_2) = ¬x ∧ (f_1 ⊕ f_2)`. -/
theorem eq7b (x f1 f2 : Bool) : Bool.xor (x || f1) (x || f2) = ((!x) && Bool.xor f1 f2) := by
  cases x <;> cases f1 <;> cases f2 <;> rfl

/-- Eq. `(7c)`: `(x ∨ f_1) ⊕ (x ∧ f_2) = ite(x, ¬f_2, f_1)`. -/
theorem eq7c (x f1 f2 : Bool) : Bool.xor (x || f1) (x && f2) = iteBool x (!f2) f1 := by
  cases x <;> cases f1 <;> cases f2 <;> rfl

/-- Symmetric Eq. `(7c)`: `(x ∧ f_1) ⊕ (x ∨ f_2) = ite(x, ¬f_1, f_2)`. -/
theorem eq7c_symm (x f1 f2 : Bool) : Bool.xor (x && f1) (x || f2) = iteBool x (!f1) f2 := by
  cases x <;> cases f1 <;> cases f2 <;> rfl

/-- Eq. `(8a)`: `ite(x_i, ¬x_j, x_j) = x_i ⊕ x_j`. -/
theorem eq8a (xi xj : Bool) : iteBool xi (!xj) xj = Bool.xor xi xj := by cases xi <;> cases xj <;> rfl

/-- Eq. `(8b)`: `ite(x_i, ¬x_j, x_j ∧ f) = (x_i ⊕ x_j) ∧ (x_i ∨ f)`. -/
theorem eq8b (xi xj f : Bool) : iteBool xi (!xj) (xj && f) = (Bool.xor xi xj && (xi || f)) := by
  cases xi <;> cases xj <;> cases f <;> rfl

/-- Eq. `(8c)`: `ite(x_i, ¬x_j, x_j ∨ f) = (x_i ⊕ x_j) ∨ (¬x_i ∧ f)`. -/
theorem eq8c (xi xj f : Bool) : iteBool xi (!xj) (xj || f) = (Bool.xor xi xj || ((!xi) && f)) := by
  cases xi <;> cases xj <;> cases f <;> rfl

/-- Eq. `(8d)`: `ite(x_i, ¬(x_j ∧ f), x_j) = (x_i ⊕ x_j) ∨ (x_i ∧ ¬f)`. -/
theorem eq8d (xi xj f : Bool) : iteBool xi (!(xj && f)) xj = (Bool.xor xi xj || (xi && !f)) := by
  cases xi <;> cases xj <;> cases f <;> rfl

/-- Eq. `(8e)`: `ite(x_i, ¬(x_j ∨ f), x_j) = (x_i ⊕ x_j) ∧ (¬x_i ∨ ¬f)`. -/
theorem eq8e (xi xj f : Bool) : iteBool xi (!(xj || f)) xj = (Bool.xor xi xj && ((!xi) || !f)) := by
  cases xi <;> cases xj <;> cases f <;> rfl

/-- Eq. `(9a)`: `ite(x_i, ¬(x_j ∨ f_2), x_j ∧ f_1) = (x_i ⊕ x_j) ∧ ite(x_i, ¬f_2, f_1)`. -/
theorem eq9a (xi xj f1 f2 : Bool) :
    iteBool xi (!(xj || f2)) (xj && f1) = (Bool.xor xi xj && iteBool xi (!f2) f1) := by
  cases xi <;> cases xj <;> cases f1 <;> cases f2 <;> rfl

/-- Eq. `(9b)`: `ite(x_i, ¬(x_j ∧ f_2), x_j ∨ f_1) = (x_i ⊕ x_j) ∨ ite(x_i, ¬f_2, f_1)`. -/
theorem eq9b (xi xj f1 f2 : Bool) :
    iteBool xi (!(xj && f2)) (xj || f1) = (Bool.xor xi xj || iteBool xi (!f2) f1) := by
  cases xi <;> cases xj <;> cases f1 <;> cases f2 <;> rfl

/-- Eq. `(9c)`: `ite(x_i, ¬(x_j ∧ f_2), x_j ∧ f_1) = x_i ⊕ (x_j ∧ (x_i ⊕ ite(x_i, ¬f_2, f_1)))`. -/
theorem eq9c (xi xj f1 f2 : Bool) :
    iteBool xi (!(xj && f2)) (xj && f1) = Bool.xor xi (xj && Bool.xor xi (iteBool xi (!f2) f1)) := by
  cases xi <;> cases xj <;> cases f1 <;> cases f2 <;> rfl

/-- Eq. `(9d)`: `ite(x_i, ¬(x_j ∨ f_2), x_j ∨ f_1) = x_i ⊕ (x_j ∨ (x_i ⊕ ite(x_i, ¬f_2, f_1)))`. -/
theorem eq9d (xi xj f1 f2 : Bool) :
    iteBool xi (!(xj || f2)) (xj || f1) = Bool.xor xi (xj || Bool.xor xi (iteBool xi (!f2) f1)) := by
  cases xi <;> cases xj <;> cases f1 <;> cases f2 <;> rfl

/-! ## Section 2: Recursive `iteBarDAG` (Lemma 4) and `xorChainsDAG` (Lemma 5) -/

/-- Recursive DAG implementing `ite(x_i, ¬f_2, f_1)` for prefix-aligned chains `ops1`, `ops2`
starting at index `s` via Eqs. `(8a)–(8e)` and `(9a)–(9d)`. -/
def iteBarDAG {n : Nat} (xi : Fin n) : (s : Nat) → (ops1 ops2 : List Bool) →
    s + max ops1.length ops2.length < n → XorAndDAG n
  | s, [], [], h =>
    (XorAndDAG.var xi).xor (XorAndDAG.var ⟨s, by simp at h; omega⟩)
  | s, op1 :: rest1, [], h =>
    let xj := XorAndDAG.var ⟨s, by simp at h; omega⟩
    let tail := AndOrChain.chainOpsToDAG (s + 1) rest1 (by simp at h; omega)
    let xij := (XorAndDAG.var xi).xor xj
    if op1 then xij.and (dagOr (XorAndDAG.var xi) tail)
    else dagOr xij ((XorAndDAG.var xi).not.and tail)
  | s, [], op2 :: rest2, h =>
    let xj := XorAndDAG.var ⟨s, by simp at h; omega⟩
    let tail := AndOrChain.chainOpsToDAG (s + 1) rest2 (by simp at h; omega)
    let xij := (XorAndDAG.var xi).xor xj
    if op2 then dagOr xij ((XorAndDAG.var xi).and tail.not)
    else xij.and (dagOr (XorAndDAG.var xi).not tail.not)
  | s, op1 :: rest1, op2 :: rest2, h =>
    let xj := XorAndDAG.var ⟨s, by simp at h; omega⟩
    let sub := iteBarDAG xi (s + 1) rest1 rest2 (by simp at h; omega)
    if op1 == op2 then
      (XorAndDAG.var xi).xor (dagApplyOp op1 xj ((XorAndDAG.var xi).xor sub))
    else
      dagApplyOp op1 ((XorAndDAG.var xi).xor xj) sub

/-- Correctness of `iteBarDAG`: evaluates `ite(x_i, ¬f_2, f_1)` identically. -/
theorem eval_iteBarDAG {n : Nat} (xi : Fin n) (s : Nat) (ops1 ops2 : List Bool)
    (h : s + max ops1.length ops2.length < n) (x : Fin n → Bool) :
    (iteBarDAG xi s ops1 ops2 h).eval x =
      iteBool (x xi)
        (!(evalChainOps s ops2 (by omega) x))
        (evalChainOps s ops1 (by omega) x) := by
  induction ops1 generalizing s ops2 with
  | nil =>
    cases ops2 with
    | nil => simp [iteBarDAG, evalChainOps, eq8a]
    | cons op2 rest2 =>
      cases op2 <;>
        simp only [iteBarDAG, evalChainOps, applyBoolOp, AndOrChain.eval_chainOpsToDAG,
          XorAndDAG.eval_and, XorAndDAG.eval_xor, XorAndDAG.eval_not, XorAndDAG.eval_var,
          eval_dagOr, ite_false, ite_true, Bool.false_eq_true]
      · exact (eq8e _ _ _).symm
      · exact (eq8d _ _ _).symm
  | cons op1 rest1 ih =>
    cases ops2 with
    | nil =>
      cases op1
      · simp only [iteBarDAG, evalChainOps, applyBoolOp, AndOrChain.eval_chainOpsToDAG,
          XorAndDAG.eval_and, XorAndDAG.eval_xor, XorAndDAG.eval_not, XorAndDAG.eval_var,
          eval_dagOr, ite_false, Bool.false_eq_true]; exact (eq8c _ _ _).symm
      · simp only [iteBarDAG, evalChainOps, applyBoolOp, AndOrChain.eval_chainOpsToDAG,
          XorAndDAG.eval_and, XorAndDAG.eval_xor, XorAndDAG.eval_var,
          eval_dagOr, ite_true]; exact (eq8b _ _ _).symm
    | cons op2 rest2 =>
      have hsub := ih (s + 1) rest2 (by simp at h; omega)
      cases op1 <;> cases op2
      · simp only [iteBarDAG, evalChainOps, applyBoolOp, beq_self_eq_true, ite_true, ite_false,
          Bool.false_eq_true, XorAndDAG.eval_xor, XorAndDAG.eval_var, eval_dagApplyOp, hsub]
        exact (eq9d _ _ _ _).symm
      · simp only [iteBarDAG, evalChainOps, applyBoolOp, beq_false_true, ite_false,
          Bool.false_eq_true, XorAndDAG.eval_xor, XorAndDAG.eval_var, eval_dagApplyOp, hsub]
        exact (eq9b _ _ _ _).symm
      · simp only [iteBarDAG, evalChainOps, applyBoolOp, beq_true_false, ite_false, ite_true,
          Bool.false_eq_true, XorAndDAG.eval_xor, XorAndDAG.eval_var, eval_dagApplyOp, hsub]
        exact (eq9a _ _ _ _).symm
      · simp only [iteBarDAG, evalChainOps, applyBoolOp, beq_self_eq_true, ite_true,
          XorAndDAG.eval_xor, XorAndDAG.eval_var, eval_dagApplyOp, hsub]
        exact (eq9c _ _ _ _).symm

/-- Lemma 4: exact AND-gate count of `iteBarDAG` for prefix-aligned chains `ops1`, `ops2`. -/
theorem andCount_iteBarDAG {n : Nat} (xi : Fin n) (s : Nat) (ops1 ops2 : List Bool)
    (h : s + max ops1.length ops2.length < n) :
    (iteBarDAG xi s ops1 ops2 h).andCount =
      if ops1.length = ops2.length then ops1.length else max ops1.length ops2.length + 1 := by
  induction ops1 generalizing s ops2 with
  | nil =>
    cases ops2 with
    | nil => simp [iteBarDAG]
    | cons op2 rest2 =>
      cases op2 <;> simp [iteBarDAG, AndOrChain.andCount_chainOpsToDAG] <;> omega
  | cons op1 rest1 ih =>
    cases ops2 with
    | nil =>
      cases op1 <;> simp [iteBarDAG, AndOrChain.andCount_chainOpsToDAG] <;> omega
    | cons op2 rest2 =>
      have hsub := ih (s + 1) rest2 (by simp at h; omega)
      cases op1 <;> cases op2 <;> simp [iteBarDAG, hsub] <;>
        (by_cases hlen : rest1.length = rest2.length <;> simp [hlen] <;> omega)

/-- Recursive DAG implementing `f_1 ⊕ f_2` for prefix-aligned chains `ops1`, `ops2`
starting at index `s` via Eqs. `(6)`, `(7a)–(7c)`, and `iteBarDAG`. -/
def xorChainsDAG {n : Nat} : (s : Nat) → (ops1 ops2 : List Bool) →
    s + max ops1.length ops2.length < n → XorAndDAG n
  | _, [], [], _ => XorAndDAG.const n false
  | s, op1 :: rest1, [], h =>
    let xs := XorAndDAG.var ⟨s, by simp at h; omega⟩
    let tail := AndOrChain.chainOpsToDAG (s + 1) rest1 (by simp at h; omega)
    if op1 then xs.and tail.not else xs.not.and tail
  | s, [], op2 :: rest2, h =>
    let xs := XorAndDAG.var ⟨s, by simp at h; omega⟩
    let tail := AndOrChain.chainOpsToDAG (s + 1) rest2 (by simp at h; omega)
    if op2 then xs.and tail.not else xs.not.and tail
  | s, op1 :: rest1, op2 :: rest2, h =>
    let xs := XorAndDAG.var ⟨s, by simp at h; omega⟩
    if op1 == op2 then
      (dagLit op1 xs).and (xorChainsDAG (s + 1) rest1 rest2 (by simp at h; omega))
    else if op2 then
      iteBarDAG ⟨s, by simp at h; omega⟩ (s + 1) rest1 rest2 (by simp at h; omega)
    else
      iteBarDAG ⟨s, by simp at h; omega⟩ (s + 1) rest2 rest1 (by simp at h; omega)

/-- Correctness of `xorChainsDAG`: evaluates `f_1 ⊕ f_2` identically. -/
theorem eval_xorChainsDAG {n : Nat} (s : Nat) (ops1 ops2 : List Bool)
    (h : s + max ops1.length ops2.length < n) (x : Fin n → Bool) :
    (xorChainsDAG s ops1 ops2 h).eval x =
      Bool.xor (evalChainOps s ops1 (by omega) x) (evalChainOps s ops2 (by omega) x) := by
  induction ops1 generalizing s ops2 with
  | nil =>
    cases ops2 with
    | nil => simp [xorChainsDAG, evalChainOps]
    | cons op2 rest2 =>
      cases op2 <;> simp [xorChainsDAG, evalChainOps, applyBoolOp, AndOrChain.eval_chainOpsToDAG,
        eq6_and, eq6_or]
  | cons op1 rest1 ih =>
    cases ops2 with
    | nil =>
      cases op1 <;> simp [xorChainsDAG, evalChainOps, applyBoolOp, AndOrChain.eval_chainOpsToDAG]
      · rw [Bool.xor_comm, eq6_or]
      · rw [Bool.xor_comm, eq6_and]
    | cons op2 rest2 =>
      cases op1 <;> cases op2
      · simp [xorChainsDAG, evalChainOps, applyBoolOp, ih (s + 1) rest2 (by simp at h; omega), eq7b]
      · simp [xorChainsDAG, evalChainOps, applyBoolOp, eval_iteBarDAG, eq7c]
      · simp [xorChainsDAG, evalChainOps, applyBoolOp, eval_iteBarDAG, eq7c_symm]
      · simp [xorChainsDAG, evalChainOps, applyBoolOp, ih (s + 1) rest2 (by simp at h; omega), eq7a]

private theorem list_pos_of_ne_len_eq {l1 l2 : List Bool}
    (hne : l1 ≠ l2) (hlen : l1.length = l2.length) : 0 < l1.length := by
  cases l1 with
  | nil => cases l2 with | nil => exact absurd rfl hne | cons _ _ => simp at hlen
  | cons _ _ => exact Nat.zero_lt_succ _

/-- Lemma 5: exact AND-gate count of `xorChainsDAG` for distinct prefix-aligned chains. -/
theorem andCount_xorChainsDAG {n : Nat} (s : Nat) (ops1 ops2 : List Bool)
    (h : s + max ops1.length ops2.length < n) (hne : ops1 ≠ ops2) :
    (xorChainsDAG s ops1 ops2 h).andCount =
      if ops1.length = ops2.length then ops1.length - 1 else max ops1.length ops2.length := by
  induction ops1 generalizing s ops2 with
  | nil =>
    cases ops2 with
    | nil => exact absurd rfl hne
    | cons op2 rest2 => cases op2 <;> simp [xorChainsDAG, AndOrChain.andCount_chainOpsToDAG]
  | cons op1 rest1 ih =>
    cases ops2 with
    | nil => cases op1 <;> simp [xorChainsDAG, AndOrChain.andCount_chainOpsToDAG]
    | cons op2 rest2 =>
      cases op1 <;> cases op2
      · have hne' : rest1 ≠ rest2 := fun heq => hne (congrArg (false :: ·) heq)
        have hsub := ih (s + 1) rest2 (by simp at h; omega) hne'
        simp only [xorChainsDAG, beq_self_eq_true, ite_true, XorAndDAG.andCount_and,
          andCount_dagLit, XorAndDAG.andCount_var, Nat.zero_add, hsub, List.length_cons]
        by_cases hlen : rest1.length = rest2.length
        · have hpos := list_pos_of_ne_len_eq hne' hlen; simp [hlen]; omega
        · simp [hlen]
      · simp only [xorChainsDAG, beq_false_true, Bool.false_eq_true, ite_false, ite_true,
          andCount_iteBarDAG, List.length_cons]
        by_cases hlen : rest1.length = rest2.length <;> simp [hlen] <;> omega
      · simp only [xorChainsDAG, beq_true_false, Bool.false_eq_true, ite_false,
          andCount_iteBarDAG, List.length_cons]
        by_cases hlen : rest1.length = rest2.length
        · rw [hlen]; simp
        · have hne' : rest2.length ≠ rest1.length := Ne.symm hlen
          simp [hlen, hne']; omega
      · have hne' : rest1 ≠ rest2 := fun heq => hne (congrArg (true :: ·) heq)
        have hsub := ih (s + 1) rest2 (by simp at h; omega) hne'
        simp only [xorChainsDAG, beq_self_eq_true, ite_true, XorAndDAG.andCount_and,
          andCount_dagLit, XorAndDAG.andCount_var, Nat.zero_add, hsub, List.length_cons]
        by_cases hlen : rest1.length = rest2.length
        · have hpos := list_pos_of_ne_len_eq hne' hlen; simp [hlen]; omega
        · simp [hlen]

/-! ## Section 3: Algebraic Degree Lower Bounds (Lemmas 6 and 7) -/

/-- Any two distinct equal-length lists of Booleans have a largest index `k` where they differ. -/
theorem exists_largest_diff_index :
    ∀ (l1 l2 : List Bool), l1.length = l2.length → l1 ≠ l2 →
      ∃ k, ∃ (hk1 : k < l1.length) (hk2 : k < l2.length),
        l1[k] ≠ l2[k] ∧ ∀ j (hj1 : j < l1.length) (hj2 : j < l2.length), k < j → l1[j] = l2[j]
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: t1, b :: t2, hlen, hne => by
    have hlen' : t1.length = t2.length := by simpa using hlen
    by_cases ht : t1 = t2
    · subst ht
      refine ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, fun heq => hne (congrArg (· :: t1) heq), ?_⟩
      intro j _ _ hjpos; cases j with | zero => omega | succ _ => rfl
    · rcases exists_largest_diff_index t1 t2 hlen' ht with ⟨k, hk1, hk2, hdiff, hmax⟩
      refine ⟨k + 1, Nat.succ_lt_succ hk1, Nat.succ_lt_succ hk2, hdiff, ?_⟩
      intro j hj1 hj2 hjpos
      cases j with
      | zero => omega
      | succ j' => exact hmax j' (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2) (by omega)

/-- Lemma 6: for two distinct prefix-aligned chains `c1`, `c2` of identical length `ℓ`, their top
monomials `rangeMask s ℓ` coincide (and cancel in `c1 ⊕ c2`), and the largest differing index `k`
yields a monomial `M_k` of degree `ℓ` present in exactly one of `c1` or `c2`. -/
theorem lemma6_sameLen_xor_monomials {n : Nat} (c1 c2 : AndOrChain n)
    (hstart : c1.start = c2.start) (hlen : c1.length = c2.length) (hne : c1.ops ≠ c2.ops) :
    let mTop := rangeMask c1.start c1.length
    (mTop < 2 ^ n ∧ popcount n mTop = c1.length + 1 ∧
      anfCoeff n c1.eval mTop = true ∧ anfCoeff n c2.eval mTop = true ∧
      anfCoeff n (fun x => Bool.xor (c1.eval x) (c2.eval x)) mTop = false) ∧
    (∃ m, m < 2 ^ n ∧ popcount n m = c1.length ∧
      anfCoeff n (fun x => Bool.xor (c1.eval x) (c2.eval x)) m = true) := by
  have hmTop_lt : rangeMask c1.start c1.length < 2 ^ n := rangeMask_lt_two_pow c1.bound
  have hc1_top : anfCoeff n c1.eval (rangeMask c1.start c1.length) = true :=
    anfCoeff_chainOps_top c1.start c1.ops c1.bound
  have hc2_top : anfCoeff n c2.eval (rangeMask c1.start c1.length) = true := by
    have hrm : rangeMask c1.start c1.length = rangeMask c2.start c2.length := by rw [hstart, hlen]
    rw [hrm]; exact anfCoeff_chainOps_top c2.start c2.ops c2.bound
  refine ⟨⟨hmTop_lt, popcount_rangeMask c1.bound, hc1_top, hc2_top, ?_⟩, ?_⟩
  · rw [anfCoeff_xor, hc1_top, hc2_top]; rfl
  · rcases exists_largest_diff_index c1.ops c2.ops hlen hne with ⟨k, hk1, hk2, hdiff, _⟩
    let mk := rangeMask c1.start c1.length ^^^ 2 ^ (c1.start + k)
    have hpow_lt : 2 ^ (c1.start + k) < 2 ^ n :=
      Nat.pow_lt_pow_right (by omega) (by have := c1.bound; omega)
    have hmk_lt : mk < 2 ^ n := Nat.xor_lt_two_pow hmTop_lt hpow_lt
    have hbit : (rangeMask c1.start c1.length).testBit (c1.start + k) = true := by
      rw [testBit_rangeMask]; simp; change k ≤ c1.ops.length; omega
    have hpop : popcount n mk = c1.length := by
      have h1 := popcount_xor_two_pow (n := n) (m := rangeMask c1.start c1.length)
        (s := c1.start + k) (by have := c1.bound; omega) hbit
      have h2 : popcount n (rangeMask c1.start c1.length) = c1.length + 1 :=
        popcount_rangeMask c1.bound
      change popcount n mk + 1 = popcount n (rangeMask c1.start c1.length) at h1
      omega
    have hc1k : anfCoeff n c1.eval mk = !(c1.ops[k]) :=
      anfCoeff_chainOps_dropOne c1.start c1.ops c1.bound k hk1
    have hc2k : anfCoeff n c2.eval mk = !(c2.ops[k]) := by
      have hmk2 : mk = rangeMask c2.start c2.length ^^^ 2 ^ (c2.start + k) := by
        simp [mk, hstart, hlen]
      rw [hmk2]; exact anfCoeff_chainOps_dropOne c2.start c2.ops c2.bound k hk2
    refine ⟨mk, hmk_lt, hpop, ?_⟩
    rw [anfCoeff_xor, hc1k, hc2k]
    cases h1 : c1.ops[k] <;> cases h2 : c2.ops[k]
    · exact absurd (h1.trans h2.symm) hdiff
    · rfl
    · rfl
    · exact absurd (h1.trans h2.symm) hdiff

/-- Lemma 7: exact algebraic degree of `c1 ⊕ c2` for two distinct prefix-aligned chains. -/
theorem anfDeg_xorChains_eq {n : Nat} (c1 c2 : AndOrChain n)
    (hstart : c1.start = c2.start) (hne : c1.ops ≠ c2.ops) :
    anfDeg n (fun x => Bool.xor (c1.eval x) (c2.eval x)) =
      if c1.length = c2.length then c1.length else max c1.length c2.length + 1 := by
  by_cases hlen : c1.length = c2.length
  · simp only [hlen, ite_true]
    rcases lemma6_sameLen_xor_monomials c1 c2 hstart hlen hne with
      ⟨⟨hmTop_lt, hpopTop, _, _, hcancel⟩, ⟨mw, hmw_lt, hmw_pop, hmw_coeff⟩⟩
    apply Nat.le_antisymm
    · rw [anfDeg_le_iff]; intro m hm hcoeff
      rw [anfCoeff_xor] at hcoeff
      have hsub : isSubmaskB m (rangeMask c1.start c1.length) = true := by
        cases h1 : anfCoeff n c1.eval m with
        | true => exact anfCoeff_chainOps_support c1.start c1.ops c1.bound hm h1
        | false =>
          rw [h1, Bool.false_xor] at hcoeff
          have h2 := anfCoeff_chainOps_support c2.start c2.ops c2.bound hm hcoeff
          have hrm : rangeMask c2.start c2.ops.length = rangeMask c1.start c1.length := by
            change rangeMask c2.start c2.length = rangeMask c1.start c1.length
            rw [hstart, hlen]
          rw [hrm] at h2; exact h2
      have hneTop : m ≠ rangeMask c1.start c1.length := fun heq => by
        subst heq; rw [anfCoeff_xor] at hcancel; rw [hcancel] at hcoeff; cases hcoeff
      have hlt := popcount_lt_of_strict_submask hm hmTop_lt hsub hneTop
      omega
    · have hle := popcount_le_anfDeg hmw_lt hmw_coeff
      rw [hmw_pop, hlen] at hle; exact hle
  · simp only [hlen, ite_false]
    apply Nat.le_antisymm
    · have hle := anfDeg_xor_le n c1.eval c2.eval
      rw [anfDeg_chain_eq, anfDeg_chain_eq] at hle; omega
    · have hside : ∀ (u v : AndOrChain n), v.length < u.length →
          u.length + 1 ≤ anfDeg n (fun x => Bool.xor (u.eval x) (v.eval x)) := by
        intro u v hlt
        have hm_lt : rangeMask u.start u.length < 2 ^ n := rangeMask_lt_two_pow u.bound
        have hpop : popcount n (rangeMask u.start u.length) = u.length + 1 := popcount_rangeMask u.bound
        have hu : anfCoeff n u.eval (rangeMask u.start u.length) = true :=
          anfCoeff_chainOps_top u.start u.ops u.bound
        have hv : anfCoeff n v.eval (rangeMask u.start u.length) = false := by
          cases h2 : anfCoeff n v.eval (rangeMask u.start u.length) with
          | false => rfl
          | true =>
            have hle := popcount_le_anfDeg hm_lt h2
            rw [hpop, anfDeg_chain_eq] at hle; omega
        have hxor : anfCoeff n (fun x => Bool.xor (u.eval x) (v.eval x))
            (rangeMask u.start u.length) = true := by rw [anfCoeff_xor, hu, hv]; rfl
        have hle := popcount_le_anfDeg hm_lt hxor; rw [hpop] at hle; exact hle
      by_cases hgt : c2.length < c1.length
      · have := hside c1 c2 hgt; omega
      · have h2 := hside c2 c1 (by omega)
        have hcomm : (fun x => Bool.xor (c2.eval x) (c1.eval x)) =
            (fun x => Bool.xor (c1.eval x) (c2.eval x)) := funext fun x => Bool.xor_comm _ _
        rw [hcomm] at h2; omega

/-! ## Section 4: Repaired Listing 2, Theorem 1, `> 2x` Savings, and Adversarial Refutations -/

private theorem evalChainOps_congr {n s : Nat} {ops1 ops2 : List Bool}
    (h1 : s + ops1.length < n) (h2 : s + ops2.length < n) (heq : ops1 = ops2) (x : Fin n → Bool) :
    evalChainOps s ops1 h1 x = evalChainOps s ops2 h2 x := by subst heq; rfl

private theorem valOfBitsRange_congr_len {n s l1 l2 : Nat}
    (h1 : s + l1 ≤ n) (h2 : s + l2 ≤ n) (hl : l1 = l2) (x : Fin n → Bool) :
    valOfBitsRange s l1 h1 x = valOfBitsRange s l2 h2 x := by subst hl; rfl

/-- Repaired Listing 2 terminal step (`Eqs. (8a)–(8e)`) with explicit parenthesized AST nesting
`(x_i ⊕ x_j) ◦ (x_i^{negop} ◦̄ f^{j_a < j_b})`, eliminating the published precedence defect. -/
def listing2TerminalDAG {n : Nat} (xi : Fin n) (a b ja jb j : Nat)
    (hja : ja < n) (hjb : jb < n) (hj : j = n - 1 - max ja jb) : XorAndDAG n :=
  let xj := XorAndDAG.var ⟨j, by omega⟩
  let xij := (XorAndDAG.var xi).xor xj
  if hne : ja ≠ jb then
    let jaGt := decide (jb < ja)
    let negop1 := if jaGt then !(msbBit n b j) else msbBit n a j
    let num := if jaGt then b else a
    let tail := (comparisonSubchain n num (j + 1) (n - 1 - min ja jb)
      (by omega) (by omega)).toXorAndDAG
    let negop2 := if jaGt then !negop1 else negop1
    let inner := dagApplyOp (!negop1) (dagLit negop2 (XorAndDAG.var xi)) (dagLit (!jaGt) tail)
    dagApplyOp negop1 xij inner
  else
    xij

private def listing2IteLoopDAG {n : Nat} (xi : Fin n) (a b ja jb : Nat)
    (hja : ja < n) (hjb : jb < n) : (j rem : Nat) → j + rem = n - 1 - max ja jb → XorAndDAG n
  | j, 0, hj => listing2TerminalDAG xi a b ja jb j hja hjb (by omega)
  | j, rem + 1, hj =>
    let sub := listing2IteLoopDAG xi a b ja jb hja hjb (j + 1) rem (by omega)
    let opj := msbBit n a j
    let xj := XorAndDAG.var ⟨j, by omega⟩
    if msbBit n a j == msbBit n b j then
      (XorAndDAG.var xi).xor (dagApplyOp opj xj ((XorAndDAG.var xi).xor sub))
    else
      dagApplyOp opj ((XorAndDAG.var xi).xor xj) sub

private def listing2PrefixLoopDAG {n : Nat} (a b ja jb : Nat)
    (hja : ja < n) (hjb : jb < n) : (i rem : Nat) → i + rem = n - 1 - max ja jb → XorAndDAG n
  | i, 0, hi =>
    let xi := XorAndDAG.var ⟨i, by omega⟩
    if hne : ja ≠ jb then
      if h1 : i = n - 1 - ja then
        let f := (comparisonSubchain n b (i + 1) (n - 1 - min ja jb)
          (by omega) (by omega)).toXorAndDAG
        xi.and f.not
      else
        let f := (comparisonSubchain n a (i + 1) (n - 1 - min ja jb)
          (by omega) (by omega)).toXorAndDAG
        xi.not.and f
    else
      XorAndDAG.const n false
  | i, rem + 1, hi =>
    let xi := XorAndDAG.var ⟨i, by omega⟩
    if msbBit n a i == msbBit n b i then
      (dagLit (msbBit n a i) xi).and (listing2PrefixLoopDAG a b ja jb hja hjb (i + 1) rem (by omega))
    else
      listing2IteLoopDAG ⟨i, by omega⟩ a b ja jb hja hjb (i + 1) rem (by omega)

/-- Repaired Listing 2 circuit for `[a ≤ x < b]` (`0 ≤ a < b < 2^n`), incorporating BOTH:
(1) the explicit `a = 0` branch `[0 ≤ x < b] = ¬[b ≤ x]`, and
(2) explicit parenthesized AST nesting `(x_i ⊕ x_j) ◦ (x_i^{negop} ◦̄ f^{j_a < j_b})`. -/
def repairedListing2DAG {n a b : Nat} (hab : a < b) (hb : b < 2 ^ n) : XorAndDAG n :=
  if ha0 : a = 0 then
    (comparisonChain n b (by omega) hb).toXorAndDAG.not
  else
    let ja := trailingZeros n a
    let jb := trailingZeros n b
    have hja : ja < n := (trailingZeros_spec_of_pos_lt (by omega) (by omega)).1
    have hjb : jb < n := (trailingZeros_spec_of_pos_lt (by omega) hb).1
    listing2PrefixLoopDAG a b ja jb hja hjb 0 (n - 1 - max ja jb) (by omega)

/-- Constructive interval-checking DAG via `a = 0` negation branch + `xorChainsDAG`. -/
def intervalCheckDAG {n a b : Nat} (hab : a < b) (hb : b < 2 ^ n) : XorAndDAG n :=
  if ha0 : a = 0 then
    (comparisonChain n b (by omega) hb).toXorAndDAG.not
  else
    let ca := comparisonChain n a (by omega) (by omega)
    let cb := comparisonChain n b (by omega) hb
    xorChainsDAG 0 ca.ops cb.ops (by
      have h1 := ca.bound; have h2 := cb.bound
      have hs1 : ca.start = 0 := rfl; have hs2 : cb.start = 0 := rfl
      rw [hs1] at h1; rw [hs2] at h2; omega)

/-- Correctness of `intervalCheckDAG` for ALL `0 ≤ a < b < 2^n` (including `a = 0`). -/
theorem eval_intervalCheckDAG {n a b : Nat} (hab : a < b) (hb : b < 2 ^ n) (x : Fin n → Bool) :
    (intervalCheckDAG hab hb).eval x = intervalCheckFn n a b x := by
  unfold intervalCheckDAG
  by_cases ha0 : a = 0
  · subst ha0
    simp only [dite_true, XorAndDAG.eval_not, AndOrChain.eval_toXorAndDAG, eval_comparisonChain]
    exact (intervalCheckFn_zero_eq_not_geConst n b x).symm
  · simp only [ha0, dite_false, eval_xorChainsDAG]
    rw [intervalCheckFn_eq_xor_geConst hab]
    have h1 := eval_comparisonChain (n := n) (a := a) (by omega) (by omega) x
    have h2 := eval_comparisonChain (n := n) (a := b) (by omega) hb x
    exact (congrArg (Bool.xor · _) h1).trans (congrArg (Bool.xor _) h2)

private theorem comparisonChain_ops_ne {n a b : Nat} (ha0 : 0 < a) (hab : a < b) (hb : b < 2 ^ n) :
    (comparisonChain n a ha0 (by omega)).ops ≠ (comparisonChain n b (by omega) hb).ops := by
  intro heq
  let ca := comparisonChain n a ha0 (by omega)
  let cb := comparisonChain n b (by omega) hb
  have heval : ca.eval (bitsOfNat n a) = cb.eval (bitsOfNat n a) :=
    evalChainOps_congr ca.bound cb.bound heq (bitsOfNat n a)
  rw [eval_comparisonChain, eval_comparisonChain] at heval
  unfold geConstFn at heval; rw [valOfBits_bitsOfNat (by omega : a < 2 ^ n)] at heval
  simp [show ¬ (b ≤ a) by omega] at heval

/-- Exact AND-gate count of `intervalCheckDAG` matches `intervalMultCompFormula n a b`. -/
theorem andCount_intervalCheckDAG {n a b : Nat} (hab : a < b) (hb : b < 2 ^ n) :
    (intervalCheckDAG hab hb).andCount = intervalMultCompFormula n a b := by
  unfold intervalCheckDAG intervalMultCompFormula
  by_cases ha0 : a = 0
  · subst ha0
    have hjb : trailingZeros n b < n := (trailingZeros_spec_of_pos_lt (by omega) hb).1
    simp only [dite_true, XorAndDAG.andCount_not, AndOrChain.andCount_toXorAndDAG,
      length_comparisonChain, trailingZeros_zero]
    simp [show n ≠ trailingZeros n b by omega]; omega
  · simp only [ha0, dite_false]
    rw [andCount_xorChainsDAG _ _ _ _ (comparisonChain_ops_ne (by omega) hab hb)]
    have hla : (comparisonChain n a (by omega) (by omega)).ops.length = n - trailingZeros n a - 1 :=
      length_comparisonChain _ _
    have hlb : (comparisonChain n b (by omega) hb).ops.length = n - trailingZeros n b - 1 :=
      length_comparisonChain _ _
    have hja : trailingZeros n a < n := (trailingZeros_spec_of_pos_lt (by omega) (by omega)).1
    have hjb : trailingZeros n b < n := (trailingZeros_spec_of_pos_lt (by omega) hb).1
    rw [hla, hlb]
    by_cases hjeq : trailingZeros n a = trailingZeros n b
    · simp [hjeq]; omega
    · simp [hjeq, show n - trailingZeros n a - 1 ≠ n - trailingZeros n b - 1 by omega]; omega

private theorem list_drop_comparisonChain {n a : Nat} (ha0 : 0 < a) (halt : a < 2 ^ n)
    (k : Nat) (hk : k ≤ n - 1 - trailingZeros n a) :
    (comparisonChain n a ha0 halt).ops.drop k =
      (comparisonSubchain n a k (n - 1 - trailingZeros n a) hk
        (by have := (trailingZeros_spec_of_pos_lt ha0 halt).1; omega)).ops := by
  simp only [comparisonChain, comparisonSubchain, Nat.sub_zero, Nat.zero_add]
  apply List.ext_getElem
  · simp
  · intro i _ _; simp

private theorem list_drop_comparisonChain_cons {n a : Nat} (ha0 : 0 < a) (halt : a < 2 ^ n)
    (k : Nat) (hk : k < n - 1 - trailingZeros n a) :
    (comparisonChain n a ha0 halt).ops.drop k =
      msbBit n a k :: (comparisonChain n a ha0 halt).ops.drop (k + 1) := by
  have hj := (trailingZeros_spec_of_pos_lt ha0 halt).1
  rw [list_drop_comparisonChain ha0 halt k (by omega),
      list_drop_comparisonChain ha0 halt (k + 1) (by omega)]
  simp only [comparisonSubchain]
  have hlen : n - 1 - trailingZeros n a - k = (n - 1 - trailingZeros n a - (k + 1)) + 1 := by omega
  rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero, List.cons.injEq, true_and]
  apply List.map_congr_left; intro m _; simp [Function.comp_apply]; congr 1; omega

private theorem list_drop_comparisonChain_nil {n a : Nat} (ha0 : 0 < a) (halt : a < 2 ^ n)
    (k : Nat) (hk : k = n - 1 - trailingZeros n a) :
    (comparisonChain n a ha0 halt).ops.drop k = [] := by
  rw [list_drop_comparisonChain ha0 halt k (by omega)]; simp [comparisonSubchain, hk]

private theorem low_msbBit_false {n a j : Nat} (hj : n - 1 - trailingZeros n a < j) (hjn : j < n) :
    msbBit n a j = false := by
  unfold msbBit
  have hmod : a % 2 ^ trailingZeros n a = 0 := Nat.mod_eq_zero_of_dvd (two_pow_trailingZeros_dvd n a)
  have := congrArg (fun z => z.testBit (n - 1 - j)) hmod
  rw [testBit_mod_two_pow_eq] at this
  simpa [show n - 1 - j < trailingZeros n a by omega] using this

private theorem evalChainOps_drop_eq_subchain {n a s e : Nat} (ha0 : 0 < a) (ha : a < 2 ^ n)
    (hs : s ≤ e) (he : e = n - 1 - trailingZeros n a) (helt : e < n)
    (hdrop : s + ((comparisonChain n a ha0 ha).ops.drop s).length < n) (x : Fin n → Bool) :
    evalChainOps s ((comparisonChain n a ha0 ha).ops.drop s) hdrop x =
      (comparisonSubchain n a s e hs helt).toXorAndDAG.eval x := by
  rw [AndOrChain.eval_toXorAndDAG]
  apply evalChainOps_congr
  rw [list_drop_comparisonChain ha0 ha s (by omega)]
  simp [comparisonSubchain, he]

private theorem eval_listing2TerminalDAG {n : Nat} (xi : Fin n) (a b ja jb j : Nat)
    (ha0 : 0 < a) (hb0 : 0 < b) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hja : ja = trailingZeros n a) (hjb : jb = trailingZeros n b)
    (hja_lt : ja < n) (hjb_lt : jb < n) (hj : j = n - 1 - max ja jb) (x : Fin n → Bool) :
    (listing2TerminalDAG xi a b ja jb j hja_lt hjb_lt hj).eval x =
      iteBool (x xi)
        (!(evalChainOps j ((comparisonChain n b hb0 hb).ops.drop j)
          (by rw [list_drop_comparisonChain hb0 hb j (by omega)]; simp [comparisonSubchain]; omega) x))
        (evalChainOps j ((comparisonChain n a ha0 ha).ops.drop j)
          (by rw [list_drop_comparisonChain ha0 ha j (by omega)]; simp [comparisonSubchain]; omega) x) := by
  dsimp only [listing2TerminalDAG]
  split
  · rename_i hne
    by_cases hgt : jb < ja
    · have hlen_b1 : j + 1 + ((comparisonChain n b hb0 hb).ops.drop (j + 1)).length < n := by
        rw [list_drop_comparisonChain hb0 hb (j + 1) (by omega)]; simp [comparisonSubchain]; omega
      rw [evalChainOps_congr _ (by simp only [List.length_nil]; omega)
            (list_drop_comparisonChain_nil ha0 ha j (by omega)) x,
          evalChainOps_congr _ (by simp only [List.length_cons]; omega)
            (list_drop_comparisonChain_cons hb0 hb j (by omega)) x]
      have htail := evalChainOps_drop_eq_subchain hb0 hb (s := j + 1) (e := n - 1 - min ja jb)
        (by omega) (by omega) (by omega) hlen_b1 x
      cases hbit : msbBit n b j
      · simp only [hgt, decide_true, ite_true, Bool.not_false, Bool.not_true, ite_false,
          Bool.false_eq_true, XorAndDAG.eval_xor, XorAndDAG.eval_var, eval_dagApplyOp,
          eval_dagLit, evalChainOps, applyBoolOp, htail]; exact (eq8e _ _ _).symm
      · simp only [hgt, decide_true, ite_true, Bool.not_true, Bool.not_false,
          XorAndDAG.eval_xor, XorAndDAG.eval_var, eval_dagApplyOp,
          eval_dagLit, evalChainOps, applyBoolOp, htail]; exact (eq8d _ _ _).symm
    · have hlen_a1 : j + 1 + ((comparisonChain n a ha0 ha).ops.drop (j + 1)).length < n := by
        rw [list_drop_comparisonChain ha0 ha (j + 1) (by omega)]; simp [comparisonSubchain]; omega
      rw [evalChainOps_congr _ (by simp only [List.length_nil]; omega)
            (list_drop_comparisonChain_nil hb0 hb j (by omega)) x,
          evalChainOps_congr _ (by simp only [List.length_cons]; omega)
            (list_drop_comparisonChain_cons ha0 ha j (by omega)) x]
      have htail := evalChainOps_drop_eq_subchain ha0 ha (s := j + 1) (e := n - 1 - min ja jb)
        (by omega) (by omega) (by omega) hlen_a1 x
      cases hbit : msbBit n a j
      · simp only [hgt, decide_false, ite_false, Bool.false_eq_true, Bool.not_false,
          XorAndDAG.eval_xor, XorAndDAG.eval_var, eval_dagApplyOp, eval_dagLit,
          evalChainOps, applyBoolOp, htail]; exact (eq8c _ _ _).symm
      · simp only [hgt, decide_false, ite_false, Bool.false_eq_true, Bool.not_false, ite_true,
          XorAndDAG.eval_xor, XorAndDAG.eval_var, eval_dagApplyOp, eval_dagLit,
          evalChainOps, applyBoolOp, htail]; exact (eq8b _ _ _).symm
  · rename_i hne
    have hjeq : ja = jb := Classical.byContradiction hne
    rw [evalChainOps_congr _ (by simp only [List.length_nil]; omega)
          (list_drop_comparisonChain_nil ha0 ha j (by omega)) x,
        evalChainOps_congr _ (by simp only [List.length_nil]; omega)
          (list_drop_comparisonChain_nil hb0 hb j (by omega)) x]
    simp only [XorAndDAG.eval_xor, XorAndDAG.eval_var, evalChainOps]; exact (eq8a _ _).symm

private theorem msbBit_lt_of_prefix_eq {n a b k : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hab : a < b) (hk : k < n) (hpre : ∀ j, j < k → msbBit n a j = msbBit n b j)
    (hdiff : msbBit n a k ≠ msbBit n b k) :
    msbBit n a k = false ∧ msbBit n b k = true := by
  cases h1 : msbBit n a k <;> cases h2 : msbBit n b k
  · exact absurd (h1.trans h2.symm) hdiff
  · exact ⟨rfl, rfl⟩
  · exfalso
    have hpre_eq : valOfBitsRange 0 k (by omega) (bitsOfNat n a) =
        valOfBitsRange 0 k (by omega) (bitsOfNat n b) := by
      have hcongr : ∀ (t l : Nat) (ht : t + l ≤ n) (x y : Fin n → Bool),
          (∀ j (hj : j < l), x ⟨t + j, by omega⟩ = y ⟨t + j, by omega⟩) →
          valOfBitsRange t l ht x = valOfBitsRange t l ht y := by
        intro t l; induction l generalizing t with
        | zero => intro _ _ _ _; rfl
        | succ l ihl =>
          intro ht x y hxy; simp only [valOfBitsRange]
          have h0 := hxy 0 (Nat.zero_lt_succ l); simp only [Nat.add_zero] at h0
          rw [h0, ihl (t + 1) (by omega) x y (fun j hj => by
            have := hxy (j + 1) (by omega)
            simpa [show t + (j + 1) = t + 1 + j by omega] using this)]
      exact hcongr 0 k (by omega) _ _ (fun j hj => by simpa [bitsOfNat] using hpre j hj)
    have hsplit : ∀ m, m < 2 ^ n →
        m = valOfBitsRange 0 k (by omega) (bitsOfNat n m) * 2 ^ (n - k) +
          ((if msbBit n m k then 2 ^ (n - k - 1) else 0) +
            valOfBitsRange (k + 1) (n - k - 1) (by omega) (bitsOfNat n m)) := by
      intro m hm
      calc m = valOfBits (bitsOfNat n m) := (valOfBits_bitsOfNat hm).symm
        _ = valOfBitsRange 0 (k + (n - k)) (by omega) (bitsOfNat n m) :=
            valOfBitsRange_congr_len (by omega) (by omega) (by omega) _
        _ = valOfBitsRange 0 k (by omega) (bitsOfNat n m) * 2 ^ (n - k) +
              valOfBitsRange k (n - k) (by omega) (bitsOfNat n m) := by
            simpa using valOfBitsRange_add 0 k (n - k) (by omega) (bitsOfNat n m)
        _ = _ := by
            congr 1
            exact valOfBitsRange_congr_len (l2 := (n - k - 1) + 1) (by omega) (by omega) (by omega) _
    have hca := hsplit a ha; have hcb := hsplit b hb
    have hrem_b := valOfBitsRange_lt (k + 1) (n - k - 1) (by omega) (bitsOfNat n b)
    rw [h1, hpre_eq] at hca; rw [h2] at hcb; simp at hca hcb; omega
  · exact absurd (h1.trans h2.symm) hdiff

private theorem eval_listing2IteLoopDAG {n : Nat} (xi : Fin n) (a b ja jb : Nat)
    (ha0 : 0 < a) (hb0 : 0 < b) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hja : ja = trailingZeros n a) (hjb : jb = trailingZeros n b)
    (hja_lt : ja < n) (hjb_lt : jb < n) (j rem : Nat) (hj : j + rem = n - 1 - max ja jb)
    (x : Fin n → Bool) :
    (listing2IteLoopDAG xi a b ja jb hja_lt hjb_lt j rem hj).eval x =
      iteBool (x xi)
        (!(evalChainOps j ((comparisonChain n b hb0 hb).ops.drop j)
          (by rw [list_drop_comparisonChain hb0 hb j (by omega)]; simp [comparisonSubchain]; omega) x))
        (evalChainOps j ((comparisonChain n a ha0 ha).ops.drop j)
          (by rw [list_drop_comparisonChain ha0 ha j (by omega)]; simp [comparisonSubchain]; omega) x) := by
  induction rem generalizing j with
  | zero =>
    exact eval_listing2TerminalDAG xi a b ja jb j ha0 hb0 ha hb hja hjb hja_lt hjb_lt (by omega) x
  | succ rem ih =>
    have hstep := ih (j + 1) (by omega)
    have hlen_a1 : j + 1 + ((comparisonChain n a ha0 ha).ops.drop (j + 1)).length < n := by
      rw [list_drop_comparisonChain ha0 ha (j + 1) (by omega)]; simp [comparisonSubchain]; omega
    have hlen_b1 : j + 1 + ((comparisonChain n b hb0 hb).ops.drop (j + 1)).length < n := by
      rw [list_drop_comparisonChain hb0 hb (j + 1) (by omega)]; simp [comparisonSubchain]; omega
    rw [evalChainOps_congr _ (by simp only [List.length_cons]; omega)
          (list_drop_comparisonChain_cons ha0 ha j (by omega)) x,
        evalChainOps_congr _ (by simp only [List.length_cons]; omega)
          (list_drop_comparisonChain_cons hb0 hb j (by omega)) x]
    simp only [listing2IteLoopDAG]
    cases ha_bit : msbBit n a j <;> cases hb_bit : msbBit n b j
    · simp only [beq_self_eq_true, ite_true, XorAndDAG.eval_xor, XorAndDAG.eval_var,
        eval_dagApplyOp, ite_false, Bool.false_eq_true, evalChainOps, applyBoolOp, hstep]
      exact (eq9d _ _ _ _).symm
    · simp only [beq_false_true, Bool.false_eq_true, ite_false, XorAndDAG.eval_xor,
        XorAndDAG.eval_var, eval_dagApplyOp, evalChainOps, applyBoolOp, hstep]; exact (eq9b _ _ _ _).symm
    · simp only [beq_true_false, Bool.false_eq_true, ite_false, ite_true,
        XorAndDAG.eval_xor, XorAndDAG.eval_var, eval_dagApplyOp, evalChainOps, applyBoolOp, hstep]
      exact (eq9a _ _ _ _).symm
    · simp only [beq_self_eq_true, ite_true, XorAndDAG.eval_xor, XorAndDAG.eval_var,
        eval_dagApplyOp, evalChainOps, applyBoolOp, hstep]; exact (eq9c _ _ _ _).symm

private theorem msbBit_at_trailingZeros_eq_true {n a : Nat} (ha0 : 0 < a) (ha : a < 2 ^ n) :
    msbBit n a (n - 1 - trailingZeros n a) = true := by
  have hspec := trailingZeros_spec_of_pos_lt ha0 ha
  unfold msbBit
  rw [show n - 1 - (n - 1 - trailingZeros n a) = trailingZeros n a by omega,
      Nat.testBit_eq_decide_div_mod_eq, hspec.2]; rfl

private theorem eq_of_trailingZeros_eq_and_prefix_eq {n a b : Nat} (ha0 : 0 < a) (hb0 : 0 < b)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) (heq_tz : trailingZeros n a = trailingZeros n b)
    (hpre : ∀ j, j < n - 1 - trailingZeros n a → msbBit n a j = msbBit n b j) : a = b := by
  have ha_end := msbBit_at_trailingZeros_eq_true ha0 ha
  have hb_end := msbBit_at_trailingZeros_eq_true hb0 hb
  have heq_bits : bitsOfNat n a = bitsOfNat n b := by
    funext idx
    by_cases hlt : idx.val < n - 1 - trailingZeros n a
    · exact hpre idx.val hlt
    · by_cases heq' : idx.val = n - 1 - trailingZeros n a
      · simp only [bitsOfNat, heq', ha_end]; rw [heq_tz]; exact hb_end.symm
      · simp only [bitsOfNat, low_msbBit_false (a := a) (by omega) idx.isLt,
          low_msbBit_false (a := b) (by omega) idx.isLt]
  rw [← valOfBits_bitsOfNat ha, ← valOfBits_bitsOfNat hb, heq_bits]

private theorem eval_listing2PrefixLoopDAG {n a b ja jb : Nat}
    (ha0 : 0 < a) (hab : a < b) (hb : b < 2 ^ n)
    (hja : ja = trailingZeros n a) (hjb : jb = trailingZeros n b)
    (hja_lt : ja < n) (hjb_lt : jb < n) (i rem : Nat) (hi : i + rem = n - 1 - max ja jb)
    (hpre : ∀ j, j < i → msbBit n a j = msbBit n b j) (x : Fin n → Bool) :
    (listing2PrefixLoopDAG a b ja jb hja_lt hjb_lt i rem hi).eval x =
      Bool.xor
        (evalChainOps i ((comparisonChain n a ha0 (by omega)).ops.drop i)
          (by rw [list_drop_comparisonChain ha0 (by omega) i (by omega)]; simp [comparisonSubchain]; omega) x)
        (evalChainOps i ((comparisonChain n b (by omega) hb).ops.drop i)
          (by rw [list_drop_comparisonChain (by omega) hb i (by omega)]; simp [comparisonSubchain]; omega) x) := by
  have ha : a < 2 ^ n := by omega
  have hb0 : 0 < b := by omega
  induction rem generalizing i with
  | zero =>
    have hne_ja_jb : ja ≠ jb := fun heq => by
      have hab_eq := eq_of_trailingZeros_eq_and_prefix_eq ha0 hb0 ha hb
        (by omega) (fun j hj => hpre j (by omega))
      omega
    dsimp only [listing2PrefixLoopDAG]
    split
    · rename_i _
      split
      · rename_i h1
        have hlen_b1 : i + 1 + ((comparisonChain n b hb0 hb).ops.drop (i + 1)).length < n := by
          rw [list_drop_comparisonChain hb0 hb (i + 1) (by omega)]; simp [comparisonSubchain]; omega
        have ha_end : msbBit n a i = true := by
          rw [show i = n - 1 - trailingZeros n a by omega]; exact msbBit_at_trailingZeros_eq_true ha0 ha
        have hb_bit : msbBit n b i = true := by
          by_cases hsame : msbBit n a i = msbBit n b i
          · rw [← hsame, ha_end]
          · exact (msbBit_lt_of_prefix_eq ha hb hab (by omega) hpre hsame).2
        rw [evalChainOps_congr _ (by simp only [List.length_nil]; omega)
              (list_drop_comparisonChain_nil ha0 ha i (by omega)) x,
            evalChainOps_congr _ (by simp only [List.length_cons]; omega)
              (list_drop_comparisonChain_cons hb0 hb i (by omega)) x]
        have htail := evalChainOps_drop_eq_subchain hb0 hb (s := i + 1) (e := n - 1 - min ja jb)
          (by omega) (by omega) (by omega) hlen_b1 x
        simp only [hb_bit, XorAndDAG.eval_and, XorAndDAG.eval_var, XorAndDAG.eval_not,
          evalChainOps, applyBoolOp, ite_true, htail]; exact (eq6_and _ _).symm
      · rename_i h1
        have hlen_a1 : i + 1 + ((comparisonChain n a ha0 ha).ops.drop (i + 1)).length < n := by
          rw [list_drop_comparisonChain ha0 ha (i + 1) (by omega)]; simp [comparisonSubchain]; omega
        have ha_bit : msbBit n a i = false := by
          cases hba : msbBit n a i with
          | false => rfl
          | true =>
            exfalso
            have hle_bits : ∀ (t l : Nat) (ht : t + l ≤ n),
                (∀ j, j < l → msbBit n b (t + j) = true → msbBit n a (t + j) = true) →
                valOfBitsRange t l ht (bitsOfNat n b) ≤ valOfBitsRange t l ht (bitsOfNat n a) := by
              intro t l; induction l generalizing t with
              | zero => intro _ _; exact Nat.le_refl 0
              | succ l ihl =>
                intro ht hdom; simp only [valOfBitsRange, bitsOfNat]
                have h0 := hdom 0 (Nat.zero_lt_succ l); simp only [Nat.add_zero] at h0
                have hrec := ihl (t + 1) (by omega) fun j hj hbj => by
                  have := hdom (j + 1) (by omega)
                  rw [show t + (j + 1) = t + 1 + j by omega] at this; exact this hbj
                by_cases hb0' : msbBit n b t = true
                · simp only [hb0', h0 hb0', ite_true]; omega
                · have hbf : msbBit n b t = false := Bool.eq_false_iff.mpr hb0'
                  simp only [hbf, Bool.false_eq_true, ite_false]; omega
            have hge_ab : b ≤ a := by
              rw [← valOfBits_bitsOfNat ha, ← valOfBits_bitsOfNat hb]
              exact hle_bits 0 n (by omega) fun j hj hbj => by
                simp only [Nat.zero_add] at hbj ⊢
                by_cases hlt' : j < i
                · rw [hpre j hlt', hbj]
                · by_cases heq' : j = i
                  · subst heq'; exact hba
                  · rw [low_msbBit_false (a := b) (by omega) hj] at hbj; cases hbj
            omega
        rw [evalChainOps_congr _ (by simp only [List.length_nil]; omega)
              (list_drop_comparisonChain_nil hb0 hb i (by omega)) x,
            evalChainOps_congr _ (by simp only [List.length_cons]; omega)
              (list_drop_comparisonChain_cons ha0 ha i (by omega)) x]
        have htail := evalChainOps_drop_eq_subchain ha0 ha (s := i + 1) (e := n - 1 - min ja jb)
          (by omega) (by omega) (by omega) hlen_a1 x
        simp only [ha_bit, XorAndDAG.eval_and, XorAndDAG.eval_not, XorAndDAG.eval_var,
          evalChainOps, applyBoolOp, ite_false, Bool.false_eq_true, htail]
        rw [Bool.xor_comm]; exact (eq6_or _ _).symm
    · rename_i hne'; exact absurd hne_ja_jb hne'
  | succ rem ih =>
    have hlen_a1 : i + 1 + ((comparisonChain n a ha0 ha).ops.drop (i + 1)).length < n := by
      rw [list_drop_comparisonChain ha0 ha (i + 1) (by omega)]; simp [comparisonSubchain]; omega
    have hlen_b1 : i + 1 + ((comparisonChain n b hb0 hb).ops.drop (i + 1)).length < n := by
      rw [list_drop_comparisonChain hb0 hb (i + 1) (by omega)]; simp [comparisonSubchain]; omega
    rw [evalChainOps_congr _ (by simp only [List.length_cons]; omega)
          (list_drop_comparisonChain_cons ha0 ha i (by omega)) x,
        evalChainOps_congr _ (by simp only [List.length_cons]; omega)
          (list_drop_comparisonChain_cons hb0 hb i (by omega)) x]
    simp only [listing2PrefixLoopDAG]
    by_cases hsame : msbBit n a i = msbBit n b i
    · have hpre' : ∀ j, j < i + 1 → msbBit n a j = msbBit n b j := fun j hj => by
        by_cases hji : j < i
        · exact hpre j hji
        · rw [show j = i by omega]; exact hsame
      have hrec := ih (i + 1) (by omega) hpre'
      cases ha_bit : msbBit n a i with
      | false =>
        have hb_bit : msbBit n b i = false := hsame.symm.trans ha_bit
        simp only [hb_bit, beq_self_eq_true, ite_true, XorAndDAG.eval_and, eval_dagLit,
          XorAndDAG.eval_var, ite_false, Bool.false_eq_true, hrec, evalChainOps, applyBoolOp]
        exact (eq7b _ _ _).symm
      | true =>
        have hb_bit : msbBit n b i = true := hsame.symm.trans ha_bit
        simp only [hb_bit, beq_self_eq_true, ite_true, XorAndDAG.eval_and, eval_dagLit,
          XorAndDAG.eval_var, hrec, evalChainOps, applyBoolOp]; exact (eq7a _ _ _).symm
    · have hbits := msbBit_lt_of_prefix_eq ha hb hab (by omega) hpre hsame
      have hite := eval_listing2IteLoopDAG ⟨i, by omega⟩ a b ja jb ha0 hb0 ha hb
        hja hjb hja_lt hjb_lt (i + 1) rem (by omega) x
      simp only [hbits.1, hbits.2, beq_false_true, Bool.false_eq_true, ite_false, hite,
        evalChainOps, applyBoolOp, ite_true]; exact (eq7c _ _ _).symm

/-- Repaired Listing 2 correctness: `repairedListing2DAG` evaluates `[a ≤ x < b]` identically for
ALL `0 ≤ a < b < 2 ^ n` (including `a = 0` and all `◦ = ∧, ◦̄ = ∨` terminal cases). -/
theorem eval_repairedListing2DAG {n a b : Nat} (hab : a < b) (hb : b < 2 ^ n) (x : Fin n → Bool) :
    (repairedListing2DAG hab hb).eval x = intervalCheckFn n a b x := by
  unfold repairedListing2DAG
  by_cases ha0 : a = 0
  · subst ha0
    simp only [dite_true, XorAndDAG.eval_not, AndOrChain.eval_toXorAndDAG, eval_comparisonChain]
    exact (intervalCheckFn_zero_eq_not_geConst n b x).symm
  · simp only [ha0, dite_false]
    have hja_lt := (trailingZeros_spec_of_pos_lt (by omega : 0 < a) (by omega : a < 2 ^ n)).1
    have hjb_lt := (trailingZeros_spec_of_pos_lt (by omega : 0 < b) hb).1
    have h1 := eval_listing2PrefixLoopDAG (ha0 := by omega) hab hb rfl rfl hja_lt hjb_lt
      0 (n - 1 - max (trailingZeros n a) (trailingZeros n b)) (by omega)
      (fun _ hj => by omega) x
    rw [h1, intervalCheckFn_eq_xor_geConst hab]
    have ha_ev := eval_comparisonChain (n := n) (a := a) (by omega) (by omega) x
    have hb_ev := eval_comparisonChain (n := n) (a := b) (by omega) hb x
    have ha0' : evalChainOps 0 ((comparisonChain n a (by omega) (by omega)).ops.drop 0) _ x =
        geConstFn n a x := ha_ev
    have hb0' : evalChainOps 0 ((comparisonChain n b (by omega) hb).ops.drop 0) _ x =
        geConstFn n b x := hb_ev
    rw [ha0', hb0']

private theorem andCount_listing2IteLoopDAG {n : Nat} (xi : Fin n) (a b ja jb : Nat)
    (hja : ja < n) (hjb : jb < n) (j rem : Nat) (hj : j + rem = n - 1 - max ja jb) :
    (listing2IteLoopDAG xi a b ja jb hja hjb j rem hj).andCount =
      if ja = jb then rem else (n - 1 - min ja jb) - j + 1 := by
  induction rem generalizing j with
  | zero =>
    simp only [listing2IteLoopDAG, listing2TerminalDAG]
    by_cases hne : ja ≠ jb
    · simp [hne, AndOrChain.andCount_toXorAndDAG, AndOrChain.length, comparisonSubchain]; omega
    · have hjeq : ja = jb := Classical.byContradiction hne
      simp [hjeq]
  | succ rem ih =>
    simp only [listing2IteLoopDAG]
    have hsub := ih (j + 1) (by omega)
    cases hsame : (msbBit n a j == msbBit n b j) <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, XorAndDAG.andCount_xor,
        XorAndDAG.andCount_var, andCount_dagApplyOp, hsub] <;>
      (by_cases hjeq : ja = jb <;> simp [hjeq] <;> omega)

/-- Repaired Listing 2 AND-gate count matches `intervalMultCompFormula n a b` to the exact gate. -/
theorem andCount_repairedListing2DAG {n a b : Nat} (hab : a < b) (hb : b < 2 ^ n) :
    (repairedListing2DAG hab hb).andCount = intervalMultCompFormula n a b := by
  unfold repairedListing2DAG intervalMultCompFormula
  by_cases ha0 : a = 0
  · subst ha0
    have hjb : trailingZeros n b < n := (trailingZeros_spec_of_pos_lt (by omega) hb).1
    simp only [dite_true, XorAndDAG.andCount_not, AndOrChain.andCount_toXorAndDAG,
      length_comparisonChain, trailingZeros_zero]
    simp [show n ≠ trailingZeros n b by omega]; omega
  · simp only [ha0, dite_false]
    let ja := trailingZeros n a; let jb := trailingZeros n b
    have hja : ja < n := (trailingZeros_spec_of_pos_lt (by omega) (by omega)).1
    have hjb : jb < n := (trailingZeros_spec_of_pos_lt (by omega) hb).1
    have hloop : ∀ (i rem : Nat) (hi : i + rem = n - 1 - max ja jb),
        (∀ j, j < i → msbBit n a j = msbBit n b j) →
        (listing2PrefixLoopDAG a b ja jb hja hjb i rem hi).andCount =
          if ja ≠ jb then n - 1 - min ja jb - i else rem - 1 := by
      intro i rem; induction rem generalizing i with
      | zero =>
        intro hi hpre; dsimp only [listing2PrefixLoopDAG]
        split
        · rename_i hne
          split <;> simp [AndOrChain.andCount_toXorAndDAG, AndOrChain.length, comparisonSubchain] <;> omega
        · simp
      | succ rem ih =>
        intro hi hpre; simp only [listing2PrefixLoopDAG]
        cases hsame : (msbBit n a i == msbBit n b i)
        · simp only [Bool.false_eq_true, ite_false, andCount_listing2IteLoopDAG]
          by_cases hne : ja ≠ jb
          · simp [hne]; omega
          · simp [Classical.byContradiction hne]
        · have hpre' : ∀ j, j < i + 1 → msbBit n a j = msbBit n b j := fun j hj => by
            by_cases hji : j < i
            · exact hpre j hji
            · rw [show j = i by omega]; exact beq_iff_eq.mp hsame
          simp only [ite_true, XorAndDAG.andCount_and, andCount_dagLit, XorAndDAG.andCount_var,
            Nat.zero_add, ih (i + 1) (by omega) hpre']
          by_cases hne : ja ≠ jb
          · simp [hne]; omega
          · have hjeq : ja = jb := Classical.byContradiction hne
            have hrem_pos : 0 < rem := by
              cases rem with
              | zero =>
                have := eq_of_trailingZeros_eq_and_prefix_eq (by omega) (by omega) (by omega) hb
                  hjeq (fun j hj => hpre' j (by omega)); omega
              | succ _ => exact Nat.zero_lt_succ _
            simp [hne]; omega
    have h0 := hloop 0 (n - 1 - max ja jb) (by omega) (fun _ hj => by omega)
    simp only [Nat.sub_zero] at h0; rw [h0]
    change (if ja ≠ jb then n - 1 - min ja jb else n - 1 - max ja jb - 1) =
      if ja ≠ jb then n - min ja jb - 1 else n - ja - 2
    by_cases hne : ja ≠ jb
    · simp [hne]; omega
    · have := trailingZeros_eq_add_two_le hab hb (Classical.byContradiction hne); simp [hne]; omega

/-- Theorem 1 (exact algebraic degree): for all `n > 0` and `0 ≤ a < b < 2 ^ n`,
`deg([a ≤ x < b]) = intervalMultCompFormula n a b + 1`. -/
theorem anfDeg_intervalCheck_eq {n a b : Nat} (hab : a < b) (hb : b < 2 ^ n) :
    anfDeg n (intervalCheckFn n a b) = intervalMultCompFormula n a b + 1 := by
  unfold intervalMultCompFormula
  by_cases ha0 : a = 0
  · subst ha0
    have hfn : intervalCheckFn n 0 b = fun x => !(geConstFn n b x) :=
      funext (intervalCheckFn_zero_eq_not_geConst n b)
    have hjb : trailingZeros n b < n := (trailingZeros_spec_of_pos_lt (by omega) hb).1
    rw [hfn, anfDeg_not, anfDeg_geConst_eq (by omega) hb, trailingZeros_zero]
    simp [show n ≠ trailingZeros n b by omega]; omega
  · let ca := comparisonChain n a (by omega) (by omega); let cb := comparisonChain n b (by omega) hb
    have hfn : intervalCheckFn n a b = fun x => Bool.xor (ca.eval x) (cb.eval x) := by
      funext x; rw [intervalCheckFn_eq_xor_geConst hab, eval_comparisonChain, eval_comparisonChain]
    rw [hfn, anfDeg_xorChains_eq ca cb rfl (comparisonChain_ops_ne (by omega) hab hb),
      length_comparisonChain, length_comparisonChain]
    have hja := (trailingZeros_spec_of_pos_lt (by omega : 0 < a) (by omega : a < 2 ^ n)).1
    have hjb := (trailingZeros_spec_of_pos_lt (by omega : 0 < b) hb).1
    by_cases hjeq : trailingZeros n a = trailingZeros n b
    · have := trailingZeros_eq_add_two_le hab hb hjeq; simp [hjeq]; omega
    · simp [hjeq, show n - trailingZeros n a - 1 ≠ n - trailingZeros n b - 1 by omega]; omega

/-- **Theorem 1 (Main Result, Häner & Soeken 2022):** for every bit-width `n > 0` and all
constants `0 ≤ a < b < 2 ^ n`, the exact multiplicative complexity of `[a ≤ x < b]` is
`n - min(j_a, j_b) - 1` when `j_a ≠ j_b`, and `n - j_a - 2` when `j_a = j_b`. -/
theorem multComp_intervalCheck_eq {n a b : Nat} (hab : a < b) (hb : b < 2 ^ n) :
    multComp (intervalCheckFn n a b) = intervalMultCompFormula n a b := by
  apply multComp_eq_of_bounds
  · exact ⟨intervalCheckDAG hab hb, funext (eval_intervalCheckDAG hab hb),
      by rw [andCount_intervalCheckDAG]; exact Nat.le_refl _⟩
  · intro d hd; have h1 := anfDeg_sub_one_le_andCount d; rw [hd, anfDeg_intervalCheck_eq hab hb] at h1; omega

/-- Single-comparison dominance (Abstract): for `0 < a < b < 2 ^ n`, checking `[a ≤ x < b]`
never uses more AND gates than the costlier single comparison `[a ≤ x]` or `[b ≤ x]`. -/
theorem multComp_intervalCheck_le_max_single {n a b : Nat} (ha0 : 0 < a) (hab : a < b)
    (hb : b < 2 ^ n) :
    multComp (intervalCheckFn n a b) ≤
      max (multComp (geConstFn n a)) (multComp (geConstFn n b)) := by
  rw [multComp_intervalCheck_eq hab hb, multComp_geConst_eq ha0 (by omega),
      multComp_geConst_eq (by omega) hb]
  unfold intervalMultCompFormula
  by_cases hne : trailingZeros n a ≠ trailingZeros n b <;> simp [hne] <;> omega

/-- Strict `> 2x` AND-gate savings separation on `[1 ≤ x < 2 ^ n - 1]` for every `n ≥ 2`:
interval checking costs `n - 2` AND gates, whereas two separate comparators cost `2 * n - 2`. -/
theorem intervalCheck_gt_twox_savings {n : Nat} (hn : 2 ≤ n) :
    let b := 2 ^ n - 1
    multComp (intervalCheckFn n 1 b) = n - 2 ∧
    multComp (geConstFn n 1) + multComp (geConstFn n b) = 2 * n - 2 ∧
    2 * multComp (intervalCheckFn n 1 b) + 2 =
      multComp (geConstFn n 1) + multComp (geConstFn n b) := by
  have hpow : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega : 0 < 2) hn
  have hja : trailingZeros n 1 = 0 := by cases n with | zero => omega | succ k => simp [trailingZeros]
  have hjb : trailingZeros n (2 ^ n - 1) = 0 := by
    cases n with
    | zero => omega
    | succ k =>
      have heven : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      simp [trailingZeros, show (2 ^ (k + 1) - 1) % 2 = 1 by omega]
  have hmc := multComp_intervalCheck_eq (n := n) (a := 1) (b := 2 ^ n - 1) (by omega) (by omega)
  have hm1 := multComp_geConst_eq (n := n) (a := 1) (by omega) (by omega)
  have hmb := multComp_geConst_eq (n := n) (a := 2 ^ n - 1) (by omega) (by omega)
  unfold intervalMultCompFormula at hmc
  rw [hja, hjb] at hmc; rw [hja] at hm1; rw [hjb] at hmb
  simp only [ne_eq, not_true_eq_false, ite_false, Nat.sub_zero] at hmc; omega

/-- Adversarial refutation of unparenthesized Listing 2 precedence (`∧ > ∨`): at
`(n = 3, a = 3, b = 6)` on `x = (0, 0, 1)_2 = 1`, `((x_0 ⊕ x_1) ∧ x_0) ∨ x_2 = true`
disagrees with `[3 ≤ 1 < 6] = false`, whereas parenthesized `(x_0 ⊕ x_1) ∧ (x_0 ∨ x_2)` agrees. -/
theorem refutation_unparenthesized_listing2_precedence :
    let x := bitsOfNat 3 1
    let unparen := ((Bool.xor (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)) && x ⟨0, by omega⟩) || x ⟨2, by omega⟩
    let repaired := (repairedListing2DAG (n := 3) (a := 3) (b := 6) (by omega) (by omega)).eval x
    unparen ≠ intervalCheckFn 3 3 6 x ∧ repaired = intervalCheckFn 3 3 6 x :=
  ⟨by decide, eval_repairedListing2DAG (n := 3) (a := 3) (b := 6) (by omega) (by omega) _⟩

/-- Adversarial refutation of omitting `b < 2 ^ n`: at `(n = 2, a = 0, b = 4 = 2^2)`,
`[0 ≤ x < 4]` is identically `true` with `multComp = 0`, whereas `(2 : Int) - j_0 - 2 = -2 ≠ 0`;
and at `(n = 1, a = 0, b = 1)`, `j_0 = 1` gives negative chain length `(1 : Int) - j_0 - 1 = -1`. -/
theorem refutation_boundary_a0_and_b_two_pow :
    (multComp (intervalCheckFn 2 0 4) = 0 ∧ ((2 : Int) - (trailingZeros 2 0 : Int) - 2 ≠ 0)) ∧
    ((1 : Int) - (trailingZeros 1 0 : Int) - 1 = -1 ∧ multComp (intervalCheckFn 1 0 1) = 0) := by
  have hconst : intervalCheckFn 2 0 4 = fun _ => true := by
    funext x; unfold intervalCheckFn; simp [valOfBits_lt x]
  have hmc0 : multComp (intervalCheckFn 2 0 4) = 0 := Nat.eq_zero_of_le_zero <|
    multComp_le_of_hasMultCompLe ⟨XorAndDAG.const 2 true, by rw [hconst]; funext _; rfl, Nat.le_refl 0⟩
  have hmc1 : multComp (intervalCheckFn 1 0 1) = 0 := by
    rw [multComp_intervalCheck_eq (n := 1) (a := 0) (b := 1) (by omega) (by omega)]; decide
  exact ⟨⟨hmc0, by decide⟩, ⟨by decide, hmc1⟩⟩

/-- Adversarial refutation of unaligned variable prefixes in Lemmas 6–7: the disjoint length-1
chains `f_1 = x_0 ∧ x_1` (`start = 0`) and `f_2 = x_2 ∧ x_3` (`start = 2`) satisfy
`deg(f_1 ⊕ f_2) = 2 ≠ 1`. -/
theorem refutation_unaligned_prefix_chains :
    let c1 : AndOrChain 4 := ⟨0, [true], by decide⟩
    let c2 : AndOrChain 4 := ⟨2, [true], by decide⟩
    c1.length = 1 ∧ c2.length = 1 ∧ anfDeg 4 (fun x => Bool.xor (c1.eval x) (c2.eval x)) = 2 :=
  ⟨rfl, rfl, by decide⟩

end PNP.HanerS22IntervalCheckTheorem
