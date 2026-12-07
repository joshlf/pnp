/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AAR98AC0AndNC0ReductionModelCore

/-!
# `AC⁰` Cantor–Bernstein Isomorphism Theorem and `AC⁰ → NC⁰` Gap Theorem (AAR98 Core)

This module proves the two flagship theorems of Manindra Agrawal, Eric Allender, and Steven Rudich,
*"Reductions in Circuit Complexity: An Isomorphism Theorem and a Gap Theorem"*,
*Journal of Computer and System Sciences* **57**(2):127–143 (1998),
`doi:10.1006/jcss.1998.1583` (preliminary version in *11th IEEE CCC '96*, pp. 2–11,
`doi:10.1109/ccc.1996.507663`), building directly on `PNP.AAR98AC0AndNC0ReductionModelCore`.

## Main Results

1. **Section 1 (`AC⁰` Predicate Algebra, Word Equality, & Conditional Multiplexing):**
   - `AC0PredFamily` (`InAC0Pred`), closure under negation/conjunction/disjunction, exact `AC⁰`
     word equality testing (`ac0Pred_eqFn`), `AC⁰` image-membership checking (`ac0Pred_inRange`),
     and `AC⁰` conditional multiplexing (`ac0Fn_ite`).
2. **Section 2 (Cantor–Bernstein Ancestor Chains & `O(log log n)` Quadratic-Stretch Bound):**
   - Well-founded alternating ancestor-chain lengths (`chainLenA`, `chainLenB`) for length-increasing
     injective reductions `f, g` with left inverses `fInv, gInv`.
   - Exact constructive bijection (`cbFwd`, `cbBwd`, `cbBwd_cbFwd`, `cbFwd_cbBwd`) and language
     membership preservation (`cbFwd_preserves_mem`).
   - Exact `O(log n)` doubling-stretch bound (`aar98_double_stretch_chain_length_le_log`) and
     `O(log log n)` quadratic-stretch bound (`aar98_quad_stretch_chain_length_le_loglog`).
3. **Section 3 (Flagship Theorem 1 — Unconditional `AC⁰` Cantor–Bernstein Isomorphism):**
   - `aar98_ac0_isomorphism_of_ac0_chain_parity`: general `AC⁰` Cantor–Bernstein lifting whenever
     chain-parity predicates lie in `AC⁰`.
   - `aar98_ac0_isomorphism_of_bounded_chain_red`: unconditional `AC⁰`-isomorphism for any `1-1`,
     length-increasing, `AC⁰`-invertible reductions with constant-bounded ancestor chain depth `≤ k`.
   - `aar98_ac0_cantor_bernstein_isomorphism`: unconditional `AC⁰`-isomorphism for **arbitrary**
     length-regular, length-increasing, `AC⁰`-computable, **projection-invertible** reductions
     (with NO bound on chain depth!), proved by collapsing arbitrarily long `k`-fold compositions of
     projection inverses to depth-`0` projections and checking all `≤ n` step validations in parallel
     constant depth `AC⁰`.
4. **Section 4 (Flagship Theorem 2 — `AC⁰ → NC⁰` Gap Theorem & Berman–Hartmanis in `AC⁰`):**
   - `HasBlockParitySelfRed`: block-parity `AC⁰`-paddability (satisfied by `PARITY`, Tseitin-padded
     `CNF-SAT`, and all standard `AC⁰`-complete sets for `NC¹`/`L`/`NL`/`P`/`NP`/`PSPACE`/`EXP`),
     witnessed concretely for `parityWord` (`hasBlockParitySelfRed_parity`).
   - `aar98_ac0_to_nc0_gap_theorem`: every length-regular `AC⁰` reduction `f : A → B` from a
     block-parity-paddable set `A` collapses unconditionally via `ac0_simplifies_to_nc0_under_restriction`
     to an **`NC⁰` reduction** `IsNC0Red A B`!
   - `aar98_all_ac0_complete_paddable_sets_ac0_isomorphic`: any two `AC⁰`-interreducible
     projection-paddable sets are unconditionally **`AC⁰`-isomorphic** (and `NC⁰`-interreducible when
     also block-parity-paddable), resolving the Berman–Hartmanis Isomorphism Conjecture for `AC⁰`
     reductions.
-/

namespace PNP.AAR98AC0IsomorphismAndGapCore

open PNP.AAR98AC0AndNC0ReductionModelCore

/-! ## Section 1: `AC⁰` Predicates, Word Equality, Image Membership, and Multiplexing -/

/-- A constant-depth, polynomial-size `AC⁰` Boolean predicate family on `Word`. -/
structure AC0PredFamily where
  depthBound : Nat
  sizeCoeff : Nat
  sizeDeg : Nat
  form : (n : Nat) → AC0Formula n
  depth_le : ∀ n, (form n).depth ≤ depthBound
  size_le : ∀ n, (form n).size ≤ sizeCoeff * (n + 1) ^ sizeDeg

/-- Evaluates an `AC0PredFamily` on input word `x`. -/
def AC0PredFamily.eval (P : AC0PredFamily) (x : Word) : Bool :=
  (P.form x.length).eval (wordToVec x)

/-- Predicate asserting that `P : Word → Bool` is computable by a constant-depth polynomial-size
`AC⁰` formula family. -/
def InAC0Pred (P : Word → Bool) : Prop :=
  ∃ F : AC0PredFamily, ∀ x, F.eval x = P x

/-- Constant-depth `AC⁰` biconditional formula `(a ∧ b) ∨ (¬a ∧ ¬b)`. -/
def iffFormula {n : Nat} (a b : AC0Formula n) : AC0Formula n :=
  .orGate [.andGate [a, b], .andGate [a.neg, b.neg]]

/-- `iffFormula a b` evaluates to `decide (a.eval x = b.eval x)`. -/
theorem eval_iffFormula {n : Nat} (a b : AC0Formula n) (x : Fin n → Bool) :
    (iffFormula a b).eval x = decide (a.eval x = b.eval x) := by
  unfold iffFormula
  simp only [AC0Formula.eval_orGate, AC0Formula.eval_andGate, AC0Formula.eval_neg,
    List.any_cons, List.any_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.or_false]
  cases a.eval x <;> cases b.eval x <;> rfl

/-- Depth of `iffFormula a b` is at most `max a.depth b.depth + 2`. -/
theorem depth_iffFormula_le {n : Nat} (a b : AC0Formula n) :
    (iffFormula a b).depth ≤ max a.depth b.depth + 2 := by
  unfold iffFormula
  simp only [AC0Formula.depth_orGate, AC0Formula.depth_andGate, AC0Formula.depth_neg,
    List.map_cons, List.map_nil, listNatMax, Nat.max_zero]
  omega

/-- Size of `iffFormula a b` is `3 + 2 * a.size + 2 * b.size`. -/
theorem size_iffFormula {n : Nat} (a b : AC0Formula n) :
    (iffFormula a b).size = 3 + 2 * a.size + 2 * b.size := by
  unfold iffFormula
  simp only [AC0Formula.size_orGate, AC0Formula.size_andGate, AC0Formula.size_neg,
    List.map_cons, List.map_nil, listNatSum, Nat.add_zero]
  omega

/-- `AC⁰` formula testing whether two `AC0Fn` circuits `C₁ : AC0Fn n m₁` and `C₂ : AC0Fn n m₂`
emit the exact same output word on `x`. -/
def eqAC0FnFormula {n m₁ m₂ : Nat} (C₁ : AC0Fn n m₁) (C₂ : AC0Fn n m₂) : AC0Formula n :=
  .orGate (List.ofFn fun ℓ : Fin (min m₁ m₂ + 1) =>
    .andGate (
      C₁.isLenFormula ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.add_le_add_right (Nat.min_le_left _ _) 1)⟩ ::
      C₂.isLenFormula ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.add_le_add_right (Nat.min_le_right _ _) 1)⟩ ::
      List.ofFn fun i : Fin ℓ.1 =>
        iffFormula
          (C₁.bits ⟨i.1, Nat.lt_of_lt_of_le i.2
            ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_left _ _))⟩)
          (C₂.bits ⟨i.1, Nat.lt_of_lt_of_le i.2
            ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_right _ _))⟩)))

/-- Exact soundness of `eqAC0FnFormula`: evaluates to `true` iff `evalAC0Fn C₁ x = evalAC0Fn C₂ x`. -/
theorem eval_eqAC0FnFormula {n m₁ m₂ : Nat} (C₁ : AC0Fn n m₁) (C₂ : AC0Fn n m₂) (x : Word) :
    (eqAC0FnFormula C₁ C₂).eval (wordToVec x) = decide (evalAC0Fn C₁ x = evalAC0Fn C₂ x) := by
  unfold eqAC0FnFormula
  rw [AC0Formula.eval_orGate]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [List.any_eq_true, List.mem_ofFn, exists_exists_eq_and, AC0Formula.eval_andGate,
    List.all_cons, Bool.and_eq_true, AC0Fn.eval_isLenFormula, decide_eq_true_eq,
    List.all_eq_true, forall_exists_index, forall_apply_eq_imp_iff, eval_iffFormula]
  constructor
  · rintro ⟨ℓ, h1, h2, hbits⟩
    apply List.ext_getElem
    · simp only [evalAC0Fn_length, h1, h2]
    · intro i hi1 hi2
      simp only [evalAC0Fn_length] at hi1 hi2
      simp only [evalAC0Fn, List.getElem_ofFn]
      exact hbits ⟨i, by omega⟩
  · intro heq
    have hlen : C₁.outLenAt x = C₂.outLenAt x := by
      have := congrArg List.length heq
      simpa using this
    have hle : C₁.outLenAt x ≤ min m₁ m₂ :=
      Nat.le_min.mpr ⟨C₁.outLenAt_le x, hlen ▸ C₂.outLenAt_le x⟩
    refine ⟨⟨C₁.outLenAt x, Nat.lt_succ_of_le hle⟩, rfl, hlen.symm, fun i => ?_⟩
    have hget := congrArg (fun w : Word => w.getD i.1 false) heq
    have hi1 : i.1 < C₁.outLenAt x := i.2
    have hi2 : i.1 < C₂.outLenAt x := by omega
    simp only [evalAC0Fn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi1, hi2, ↓reduceDIte,
      Option.getD_some] at hget
    exact hget

/-- Depth of `eqAC0FnFormula C₁ C₂` is at most `max C₁.depth C₂.depth + 4`. -/
theorem depth_eqAC0FnFormula_le {n m₁ m₂ : Nat} (C₁ : AC0Fn n m₁) (C₂ : AC0Fn n m₂) :
    (eqAC0FnFormula C₁ C₂).depth ≤ max C₁.depth C₂.depth + 4 := by
  unfold eqAC0FnFormula
  rw [AC0Formula.depth_orGate]
  have hmax : listNatMax ((List.ofFn fun ℓ : Fin (min m₁ m₂ + 1) =>
      AC0Formula.andGate (
        C₁.isLenFormula ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2
          (Nat.add_le_add_right (Nat.min_le_left _ _) 1)⟩ ::
        C₂.isLenFormula ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2
          (Nat.add_le_add_right (Nat.min_le_right _ _) 1)⟩ ::
        List.ofFn fun i : Fin ℓ.1 =>
          iffFormula
            (C₁.bits ⟨i.1, Nat.lt_of_lt_of_le i.2
              ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_left _ _))⟩)
            (C₂.bits ⟨i.1, Nat.lt_of_lt_of_le i.2
              ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_right _ _))⟩))).map AC0Formula.depth) ≤
      max C₁.depth C₂.depth + 3 := by
    rw [listNatMax_le_iff]
    intro a ha
    rcases List.mem_map.mp ha with ⟨f, hf, rfl⟩
    rcases List.mem_ofFn.mp hf with ⟨ℓ, rfl⟩
    rw [AC0Formula.depth_andGate]
    have hinner : listNatMax ((
        C₁.isLenFormula ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2
          (Nat.add_le_add_right (Nat.min_le_left _ _) 1)⟩ ::
        C₂.isLenFormula ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2
          (Nat.add_le_add_right (Nat.min_le_right _ _) 1)⟩ ::
        List.ofFn fun i : Fin ℓ.1 =>
          iffFormula
            (C₁.bits ⟨i.1, Nat.lt_of_lt_of_le i.2
              ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_left _ _))⟩)
            (C₂.bits ⟨i.1, Nat.lt_of_lt_of_le i.2
              ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_right _ _))⟩)).map AC0Formula.depth) ≤
        max C₁.depth C₂.depth + 2 := by
      rw [listNatMax_le_iff]
      intro b hb
      rcases List.mem_map.mp hb with ⟨g, hg, rfl⟩
      rcases List.mem_cons.mp hg with rfl | hg1
      · have := C₁.depth_isLenFormula_le ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2
          (Nat.add_le_add_right (Nat.min_le_left _ _) 1)⟩; omega
      · rcases List.mem_cons.mp hg1 with rfl | hg2
        · have := C₂.depth_isLenFormula_le ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2
            (Nat.add_le_add_right (Nat.min_le_right _ _) 1)⟩; omega
        · rcases List.mem_ofFn.mp hg2 with ⟨i, rfl⟩
          have h1 := depth_iffFormula_le
            (C₁.bits ⟨i.1, Nat.lt_of_lt_of_le i.2
              ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_left _ _))⟩)
            (C₂.bits ⟨i.1, Nat.lt_of_lt_of_le i.2
              ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_right _ _))⟩)
          have h2 := C₁.bits_depth_le ⟨i.1, Nat.lt_of_lt_of_le i.2
            ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_left _ _))⟩
          have h3 := C₂.bits_depth_le ⟨i.1, Nat.lt_of_lt_of_le i.2
            ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_right _ _))⟩
          omega
    omega
  omega

/-- Size of `eqAC0FnFormula C₁ C₂` is polynomially bounded in `m₁, m₂, C₁.size, C₂.size`. -/
theorem size_eqAC0FnFormula_le {n m₁ m₂ : Nat} (C₁ : AC0Fn n m₁) (C₂ : AC0Fn n m₂) :
    (eqAC0FnFormula C₁ C₂).size ≤
      1 + (m₁ + 1) * (1 + (m₁ + 2) * C₁.size + (m₂ + 2) * C₂.size +
        m₁ * (3 + 2 * C₁.size + 2 * C₂.size)) := by
  unfold eqAC0FnFormula
  rw [AC0Formula.size_orGate]
  let B := 1 + (m₁ + 2) * C₁.size + (m₂ + 2) * C₂.size + m₁ * (3 + 2 * C₁.size + 2 * C₂.size)
  have hsum := listNatSum_le_length_mul
    (xs := (List.ofFn fun ℓ : Fin (min m₁ m₂ + 1) =>
      AC0Formula.andGate (
        C₁.isLenFormula ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2
          (Nat.add_le_add_right (Nat.min_le_left _ _) 1)⟩ ::
        C₂.isLenFormula ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2
          (Nat.add_le_add_right (Nat.min_le_right _ _) 1)⟩ ::
        List.ofFn fun i : Fin ℓ.1 =>
          iffFormula
            (C₁.bits ⟨i.1, Nat.lt_of_lt_of_le i.2
              ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_left _ _))⟩)
            (C₂.bits ⟨i.1, Nat.lt_of_lt_of_le i.2
              ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_right _ _))⟩))).map AC0Formula.size)
    (B := B)
    (fun a ha => by
      rcases List.mem_map.mp ha with ⟨f, hf, rfl⟩
      rcases List.mem_ofFn.mp hf with ⟨ℓ, rfl⟩
      rw [AC0Formula.size_andGate]
      simp only [List.map_cons, listNatSum]
      have h1 := C₁.size_isLenFormula_le ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2
        (Nat.add_le_add_right (Nat.min_le_left _ _) 1)⟩
      have h2 := C₂.size_isLenFormula_le ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2
        (Nat.add_le_add_right (Nat.min_le_right _ _) 1)⟩
      have h3 := listNatSum_le_length_mul
        (xs := (List.ofFn fun i : Fin ℓ.1 =>
          iffFormula
            (C₁.bits ⟨i.1, Nat.lt_of_lt_of_le i.2
              ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_left _ _))⟩)
            (C₂.bits ⟨i.1, Nat.lt_of_lt_of_le i.2
              ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_right _ _))⟩)).map AC0Formula.size)
        (B := 3 + 2 * C₁.size + 2 * C₂.size)
        (fun b hb => by
          rcases List.mem_map.mp hb with ⟨g, hg, rfl⟩
          rcases List.mem_ofFn.mp hg with ⟨i, rfl⟩
          rw [size_iffFormula]
          have hb1 := C₁.bits_size_le ⟨i.1, Nat.lt_of_lt_of_le i.2
            ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_left _ _))⟩
          have hb2 := C₂.bits_size_le ⟨i.1, Nat.lt_of_lt_of_le i.2
            ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_right _ _))⟩
          omega)
      simp only [List.length_map, List.length_ofFn] at h3
      have hℓm : ℓ.1 ≤ m₁ := (Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_left _ _)
      have hmul : ℓ.1 * (3 + 2 * C₁.size + 2 * C₂.size) ≤
          m₁ * (3 + 2 * C₁.size + 2 * C₂.size) := Nat.mul_le_mul_right _ hℓm
      dsimp only [B]; omega)
  simp only [List.length_map, List.length_ofFn] at hsum
  have hmin : min m₁ m₂ + 1 ≤ m₁ + 1 := Nat.add_le_add_right (Nat.min_le_left _ _) 1
  have hmul : (min m₁ m₂ + 1) * B ≤ (m₁ + 1) * B := Nat.mul_le_mul_right B hmin
  have hle : 1 + listNatSum ((List.ofFn fun ℓ : Fin (min m₁ m₂ + 1) =>
      AC0Formula.andGate (
        C₁.isLenFormula ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2
          (Nat.add_le_add_right (Nat.min_le_left _ _) 1)⟩ ::
        C₂.isLenFormula ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2
          (Nat.add_le_add_right (Nat.min_le_right _ _) 1)⟩ ::
        List.ofFn fun i : Fin ℓ.1 =>
          iffFormula
            (C₁.bits ⟨i.1, Nat.lt_of_lt_of_le i.2
              ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_left _ _))⟩)
            (C₂.bits ⟨i.1, Nat.lt_of_lt_of_le i.2
              ((Nat.le_of_lt_succ ℓ.2).trans (Nat.min_le_right _ _))⟩))).map AC0Formula.size) ≤
      1 + (m₁ + 1) * B := by omega
  exact hle

/-- Equality of two `InAC0Fn` functions `f₁ x = f₂ x` is an `AC⁰` predicate (`ac0Pred_eqFn`). -/
theorem ac0Pred_eqFn {f₁ f₂ : Word → Word} (h1 : InAC0Fn f₁) (h2 : InAC0Fn f₂) :
    InAC0Pred (fun x => decide (f₁ x = f₂ x)) := by
  rcases h1 with ⟨F₁, hF₁⟩
  rcases h2 with ⟨F₂, hF₂⟩
  let degM := max (max F₁.outDeg F₂.outDeg) (max F₁.sizeDeg F₂.sizeDeg)
  let cM := F₁.outCoeff + F₂.outCoeff + F₁.sizeCoeff + F₂.sizeCoeff + 2
  refine ⟨{
    depthBound := max F₁.depthBound F₂.depthBound + 4
    sizeCoeff := 1 + cM * (1 + 2 * cM * cM + cM * (3 + 4 * cM))
    sizeDeg := 3 * degM
    form := fun n => eqAC0FnFormula (F₁.circ n) (F₂.circ n)
    depth_le := fun n =>
      (depth_eqAC0FnFormula_le (F₁.circ n) (F₂.circ n)).trans (by
        have d1 := F₁.depth_le n; have d2 := F₂.depth_le n; omega)
    size_le := fun n => by
      have hpos : ∀ e, 1 ≤ (n + 1) ^ e := fun e => Nat.one_le_pow e (n + 1) (Nat.succ_pos n)
      have hpow : ∀ e ≤ degM, (n + 1) ^ e ≤ (n + 1) ^ degM := fun e he =>
        Nat.pow_le_pow_right (Nat.succ_pos n) he
      have hm1 : F₁.outBound n + 2 ≤ cM * (n + 1) ^ degM := by
        have h1 := (F₁.out_le n).trans (Nat.mul_le_mul_left _ (hpow F₁.outDeg (by omega)))
        have hp := hpos degM
        dsimp only [cM]; nlinarith
      have hm2 : F₂.outBound n + 2 ≤ cM * (n + 1) ^ degM := by
        have h1 := (F₂.out_le n).trans (Nat.mul_le_mul_left _ (hpow F₂.outDeg (by omega)))
        have hp := hpos degM
        dsimp only [cM]; nlinarith
      have hs1 : (F₁.circ n).size ≤ cM * (n + 1) ^ degM := by
        have h1 := (F₁.size_le n).trans (Nat.mul_le_mul_left _ (hpow F₁.sizeDeg (by omega)))
        have hp := hpos degM
        dsimp only [cM]; nlinarith
      have hs2 : (F₂.circ n).size ≤ cM * (n + 1) ^ degM := by
        have h1 := (F₂.size_le n).trans (Nat.mul_le_mul_left _ (hpow F₂.sizeDeg (by omega)))
        have hp := hpos degM
        dsimp only [cM]; nlinarith
      set P := (n + 1) ^ degM
      have hP1 : 1 ≤ P := hpos degM
      have hsz := size_eqAC0FnFormula_le (F₁.circ n) (F₂.circ n)
      have hb1 : (F₁.outBound n + 2) * (F₁.circ n).size ≤ cM * cM * P ^ 2 := by
        calc
          _ ≤ (cM * P) * (cM * P) := Nat.mul_le_mul hm1 hs1
          _ = cM * cM * P ^ 2 := by ring
      have hb2 : (F₂.outBound n + 2) * (F₂.circ n).size ≤ cM * cM * P ^ 2 := by
        calc
          _ ≤ (cM * P) * (cM * P) := Nat.mul_le_mul hm2 hs2
          _ = cM * cM * P ^ 2 := by ring
      have hb3 : F₁.outBound n * (3 + 2 * (F₁.circ n).size + 2 * (F₂.circ n).size) ≤
          cM * (3 + 4 * cM) * P ^ 2 := by
        have hsum : 3 + 2 * (F₁.circ n).size + 2 * (F₂.circ n).size ≤ (3 + 4 * cM) * P := by
          nlinarith
        calc
          _ ≤ (cM * P) * ((3 + 4 * cM) * P) := Nat.mul_le_mul (by omega) hsum
          _ = cM * (3 + 4 * cM) * P ^ 2 := by ring
      have hB : 1 + (F₁.outBound n + 2) * (F₁.circ n).size + (F₂.outBound n + 2) * (F₂.circ n).size +
          F₁.outBound n * (3 + 2 * (F₁.circ n).size + 2 * (F₂.circ n).size) ≤
          (1 + 2 * cM * cM + cM * (3 + 4 * cM)) * P ^ 2 := by
        have hP2 : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP1
        nlinarith
      have hP3 : P ^ 3 = (n + 1) ^ (3 * degM) := by
        dsimp only [P]; rw [← Nat.pow_mul, Nat.mul_comm]
      have hP3_1 : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P hP1
      have hmul : (F₁.outBound n + 1) *
          (1 + (F₁.outBound n + 2) * (F₁.circ n).size + (F₂.outBound n + 2) * (F₂.circ n).size +
            F₁.outBound n * (3 + 2 * (F₁.circ n).size + 2 * (F₂.circ n).size)) ≤
          cM * (1 + 2 * cM * cM + cM * (3 + 4 * cM)) * P ^ 3 := by
        calc
          _ ≤ (cM * P) * ((1 + 2 * cM * cM + cM * (3 + 4 * cM)) * P ^ 2) :=
            Nat.mul_le_mul (by omega) hB
          _ = cM * (1 + 2 * cM * cM + cM * (3 + 4 * cM)) * P ^ 3 := by ring
      rw [← hP3]
      nlinarith
  }, fun x => by
    change (eqAC0FnFormula (F₁.circ x.length) (F₂.circ x.length)).eval (wordToVec x) = _
    rw [eval_eqAC0FnFormula]
    change decide (F₁.eval x = F₂.eval x) = _
    rw [hF₁, hF₂]⟩

/-- For any `AC⁰`-computable `f` with an `AC⁰` left inverse `inv`, testing membership `y ∈ range f`
(equivalently `f (inv y) = y`) is computable in `AC⁰` (`ac0Pred_inRange`). -/
theorem ac0Pred_inRange {f inv : Word → Word} (hf : InAC0Fn f) (hinv : InAC0Fn inv)
    (hleft : ∀ x, inv (f x) = x) :
    InAC0Pred (fun y => decide (f (inv y) = y)) ∧
    ∀ y, f (inv y) = y ↔ ∃ x, f x = y := by
  refine ⟨ac0Pred_eqFn (ac0Fn_comp hinv hf) (nc0_subset_ac0 id_inNC0Fn), fun y => ?_⟩
  constructor
  · intro h; exact ⟨inv y, h⟩
  · rintro ⟨x, rfl⟩; rw [hleft]

/-- Conditional multiplexing of two `AC⁰` functions by an `AC⁰` predicate (`ac0Fn_ite`):
if `P ∈ AC⁰` and `f₁, f₂ ∈ FAC⁰`, then `fun x => if P x then f₁ x else f₂ x` is in `FAC⁰`. -/
theorem ac0Fn_ite {P : Word → Bool} {f₁ f₂ : Word → Word}
    (hP : InAC0Pred P) (h1 : InAC0Fn f₁) (h2 : InAC0Fn f₂) :
    InAC0Fn (fun x => if P x then f₁ x else f₂ x) := by
  rcases hP with ⟨FP, hFP⟩
  rcases h1 with ⟨F₁, hF₁⟩
  rcases h2 with ⟨F₂, hF₂⟩
  let outB : Nat → Nat := fun n => max (F₁.outBound n) (F₂.outBound n)
  let outC := F₁.outCoeff + F₂.outCoeff
  let outD := max F₁.outDeg F₂.outDeg
  let muxForm : (n : Nat) → (useBits : Bool) → Fin (outB n) → AC0Formula n :=
    fun n useBits j =>
      let a₁ := if h : j.1 < F₁.outBound n then
        if useBits then (F₁.circ n).bits ⟨j.1, h⟩ else (F₁.circ n).active ⟨j.1, h⟩
        else .const false
      let a₂ := if h : j.1 < F₂.outBound n then
        if useBits then (F₂.circ n).bits ⟨j.1, h⟩ else (F₂.circ n).active ⟨j.1, h⟩
        else .const false
      .orGate [.andGate [FP.form n, a₁], .andGate [(FP.form n).neg, a₂]]
  let degM := max (max outD FP.sizeDeg) (max F₁.sizeDeg F₂.sizeDeg)
  let cS := FP.sizeCoeff + F₁.sizeCoeff + F₂.sizeCoeff + 1
  refine ⟨{
    depthBound := max FP.depthBound (max F₁.depthBound F₂.depthBound) + 2
    sizeCoeff := 1 + 2 * outC * (3 + 4 * cS)
    sizeDeg := 2 * degM
    outBound := outB
    outCoeff := outC
    outDeg := outD
    out_le := fun n => by
      dsimp only [outB, outC, outD]
      have h1' : F₁.outBound n ≤ F₁.outCoeff * (n + 1) ^ max F₁.outDeg F₂.outDeg :=
        (F₁.out_le n).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)))
      have h2' : F₂.outBound n ≤ F₂.outCoeff * (n + 1) ^ max F₁.outDeg F₂.outDeg :=
        (F₂.out_le n).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)))
      rw [Nat.add_mul, Nat.max_le]
      omega
    circ := fun n => ⟨muxForm n false, muxForm n true⟩
    depth_le := fun n => by
      have hch : ∀ (useBits : Bool) (j : Fin (outB n)),
          (muxForm n useBits j).depth ≤
            max FP.depthBound (max F₁.depthBound F₂.depthBound) + 2 := by
        intro useBits j
        dsimp only [muxForm]
        simp only [AC0Formula.depth_orGate, AC0Formula.depth_andGate, AC0Formula.depth_neg,
          List.map_cons, List.map_nil, listNatMax, Nat.max_zero]
        have hp := FP.depth_le n
        have ha1 : (if h : j.1 < F₁.outBound n then
            if useBits then (F₁.circ n).bits ⟨j.1, h⟩ else (F₁.circ n).active ⟨j.1, h⟩
            else AC0Formula.const false).depth ≤ F₁.depthBound := by
          by_cases hlt : j.1 < F₁.outBound n
          · simp only [hlt, ↓reduceDIte]
            cases useBits
            · exact ((F₁.circ n).active_depth_le _).trans (F₁.depth_le n)
            · exact ((F₁.circ n).bits_depth_le _).trans (F₁.depth_le n)
          · simp [hlt]
        have ha2 : (if h : j.1 < F₂.outBound n then
            if useBits then (F₂.circ n).bits ⟨j.1, h⟩ else (F₂.circ n).active ⟨j.1, h⟩
            else AC0Formula.const false).depth ≤ F₂.depthBound := by
          by_cases hlt : j.1 < F₂.outBound n
          · simp only [hlt, ↓reduceDIte]
            cases useBits
            · exact ((F₂.circ n).active_depth_le _).trans (F₂.depth_le n)
            · exact ((F₂.circ n).bits_depth_le _).trans (F₂.depth_le n)
          · simp [hlt]
        omega
      unfold AC0Fn.depth
      dsimp only
      rw [Nat.max_le]
      constructor <;>
      · rw [listNatMax_le_iff]; intro a ha
        rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩; exact hch _ j
    size_le := fun n => by
      set Ppow := (n + 1) ^ degM
      have hP1 : 1 ≤ Ppow := Nat.one_le_pow degM (n + 1) (Nat.succ_pos n)
      have hpow : ∀ e ≤ degM, (n + 1) ^ e ≤ Ppow := fun e he =>
        Nat.pow_le_pow_right (Nat.succ_pos n) he
      have hOut : outB n ≤ outC * Ppow := by
        dsimp only [outB, outC]
        have h1' : F₁.outBound n ≤ F₁.outCoeff * Ppow :=
          (F₁.out_le n).trans (Nat.mul_le_mul_left _ (hpow F₁.outDeg (by omega)))
        have h2' : F₂.outBound n ≤ F₂.outCoeff * Ppow :=
          (F₂.out_le n).trans (Nat.mul_le_mul_left _ (hpow F₂.outDeg (by omega)))
        rw [Nat.add_mul, Nat.max_le]; omega
      have hch_sz : ∀ (useBits : Bool) (j : Fin (outB n)),
          (muxForm n useBits j).size ≤ (3 + 4 * cS) * Ppow := by
        intro useBits j
        dsimp only [muxForm]
        simp only [AC0Formula.size_orGate, AC0Formula.size_andGate, AC0Formula.size_neg,
          List.map_cons, List.map_nil, listNatSum, Nat.add_zero]
        have hp : (FP.form n).size ≤ cS * Ppow := by
          have := (FP.size_le n).trans (Nat.mul_le_mul_left _ (hpow FP.sizeDeg (by omega)))
          dsimp only [cS]; nlinarith
        have ha1 : (if h : j.1 < F₁.outBound n then
            if useBits then (F₁.circ n).bits ⟨j.1, h⟩ else (F₁.circ n).active ⟨j.1, h⟩
            else AC0Formula.const false).size ≤ cS * Ppow := by
          by_cases hlt : j.1 < F₁.outBound n
          · simp only [hlt, ↓reduceDIte]
            have hle : (if useBits then (F₁.circ n).bits ⟨j.1, hlt⟩
                else (F₁.circ n).active ⟨j.1, hlt⟩).size ≤ (F₁.circ n).size := by
              cases useBits
              · exact (F₁.circ n).active_size_le _
              · exact (F₁.circ n).bits_size_le _
            have := hle.trans ((F₁.size_le n).trans
              (Nat.mul_le_mul_left _ (hpow F₁.sizeDeg (by omega))))
            dsimp only [cS]; nlinarith
          · simp only [hlt, ↓reduceDIte, AC0Formula.size_const]; dsimp only [cS]; nlinarith
        have ha2 : (if h : j.1 < F₂.outBound n then
            if useBits then (F₂.circ n).bits ⟨j.1, h⟩ else (F₂.circ n).active ⟨j.1, h⟩
            else AC0Formula.const false).size ≤ cS * Ppow := by
          by_cases hlt : j.1 < F₂.outBound n
          · simp only [hlt, ↓reduceDIte]
            have hle : (if useBits then (F₂.circ n).bits ⟨j.1, hlt⟩
                else (F₂.circ n).active ⟨j.1, hlt⟩).size ≤ (F₂.circ n).size := by
              cases useBits
              · exact (F₂.circ n).active_size_le _
              · exact (F₂.circ n).bits_size_le _
            have := hle.trans ((F₂.size_le n).trans
              (Nat.mul_le_mul_left _ (hpow F₂.sizeDeg (by omega))))
            dsimp only [cS]; nlinarith
          · simp only [hlt, ↓reduceDIte, AC0Formula.size_const]; dsimp only [cS]; nlinarith
        nlinarith
      unfold AC0Fn.size
      dsimp only
      have hA := listNatSum_le_length_mul
        (xs := List.ofFn fun j : Fin (outB n) => (muxForm n false j).size)
        (B := (3 + 4 * cS) * Ppow)
        (fun a ha => by rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩; exact hch_sz false j)
      have hB := listNatSum_le_length_mul
        (xs := List.ofFn fun j : Fin (outB n) => (muxForm n true j).size)
        (B := (3 + 4 * cS) * Ppow)
        (fun a ha => by rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩; exact hch_sz true j)
      simp only [List.length_ofFn] at hA hB
      have hP2 : Ppow ^ 2 = (n + 1) ^ (2 * degM) := by
        dsimp only [Ppow]; rw [← Nat.pow_mul, Nat.mul_comm]
      have hP2_1 : 1 ≤ Ppow ^ 2 := Nat.one_le_pow 2 Ppow hP1
      have hmul : outB n * ((3 + 4 * cS) * Ppow) ≤ outC * (3 + 4 * cS) * Ppow ^ 2 := by
        calc
          _ ≤ (outC * Ppow) * ((3 + 4 * cS) * Ppow) := Nat.mul_le_mul_right _ hOut
          _ = outC * (3 + 4 * cS) * Ppow ^ 2 := by ring
      rw [← hP2]
      nlinarith
  }, fun x => by
    set n := x.length
    have hPx : (FP.form n).eval (wordToVec x) = P x := hFP x
    have hch : ∀ (useBits : Bool) (j : Fin (outB n)),
        (muxForm n useBits j).eval (wordToVec x) =
          if P x then
            if h : j.1 < F₁.outBound n then
              (if useBits then (F₁.circ n).bits ⟨j.1, h⟩
                else (F₁.circ n).active ⟨j.1, h⟩).eval (wordToVec x)
            else false
          else
            if h : j.1 < F₂.outBound n then
              (if useBits then (F₂.circ n).bits ⟨j.1, h⟩
                else (F₂.circ n).active ⟨j.1, h⟩).eval (wordToVec x)
            else false := by
      intro useBits j
      dsimp only [muxForm]
      simp only [AC0Formula.eval_orGate, AC0Formula.eval_andGate, AC0Formula.eval_neg,
        List.any_cons, List.any_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.or_false,
        hPx]
      cases P x <;>
      · simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
          Bool.or_false, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
        split_ifs <;> simp
    change evalAC0Fn (AC0Fn.mk (muxForm n false) (muxForm n true)) x = if P x then f₁ x else f₂ x
    cases hPval : P x with
    | true =>
        simp only [↓reduceIte, ← hF₁]
        have hout : (AC0Fn.mk (muxForm n false) (muxForm n true)).outLenAt x =
            (F₁.circ n).outLenAt x := by
          rw [AC0Fn.outLenAt, leadingTrueLen_eq_iff]
          have h1' := (leadingTrueLen_eq_iff
            (List.ofFn fun j : Fin (F₁.outBound n) => ((F₁.circ n).active j).eval (wordToVec x))
            ((F₁.circ n).outLenAt x)).mp rfl
          simp only [List.length_ofFn] at h1' ⊢
          obtain ⟨hle, hall, hstop⟩ := h1'
          refine ⟨hle.trans (Nat.le_max_left _ _), fun i hi => ?_, fun hlt => ?_⟩
          · have hi' : i < outB n := Nat.lt_of_lt_of_le hi (hle.trans (Nat.le_max_left _ _))
            have hi1 : i < F₁.outBound n := Nat.lt_of_lt_of_le hi hle
            simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi', ↓reduceDIte,
              Option.getD_some]
            have hc := hch false ⟨i, hi'⟩
            simp only [hPval, ↓reduceIte, hi1, ↓reduceDIte, Bool.false_eq_true] at hc
            rw [hc]
            have := hall i hi
            simpa [List.getD_eq_getElem?_getD, hi1] using this
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
              Option.getD_some]
            have hc := hch false ⟨(F₁.circ n).outLenAt x, hlt⟩
            simp only [hPval, ↓reduceIte, Bool.false_eq_true] at hc
            rw [hc]
            by_cases hlt1 : (F₁.circ n).outLenAt x < F₁.outBound n
            · simp only [hlt1, ↓reduceDIte]
              have := hstop hlt1
              simpa [List.getD_eq_getElem?_getD, hlt1] using this
            · simp [hlt1]
        apply List.ext_getElem
        · simp only [AC0FnFamily.eval, evalAC0Fn_length]
          exact hout
        · intro i h1 h2
          simp only [evalAC0Fn_length] at h1
          have hi1 : i < F₁.outBound n := by
            rw [hout] at h1; exact Nat.lt_of_lt_of_le h1 ((F₁.circ n).outLenAt_le x)
          have hi' : i < outB n := Nat.lt_of_lt_of_le hi1 (Nat.le_max_left _ _)
          simp only [AC0FnFamily.eval, evalAC0Fn, List.getElem_ofFn]
          have hc := hch true ⟨i, hi'⟩
          simp only [hPval, ↓reduceIte, hi1, ↓reduceDIte] at hc
          exact hc
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ← hF₂]
        have hout : (AC0Fn.mk (muxForm n false) (muxForm n true)).outLenAt x =
            (F₂.circ n).outLenAt x := by
          rw [AC0Fn.outLenAt, leadingTrueLen_eq_iff]
          have h2' := (leadingTrueLen_eq_iff
            (List.ofFn fun j : Fin (F₂.outBound n) => ((F₂.circ n).active j).eval (wordToVec x))
            ((F₂.circ n).outLenAt x)).mp rfl
          simp only [List.length_ofFn] at h2' ⊢
          obtain ⟨hle, hall, hstop⟩ := h2'
          refine ⟨hle.trans (Nat.le_max_right _ _), fun i hi => ?_, fun hlt => ?_⟩
          · have hi' : i < outB n := Nat.lt_of_lt_of_le hi (hle.trans (Nat.le_max_right _ _))
            have hi2 : i < F₂.outBound n := Nat.lt_of_lt_of_le hi hle
            simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi', ↓reduceDIte,
              Option.getD_some]
            have hc := hch false ⟨i, hi'⟩
            simp only [hPval, Bool.false_eq_true, ↓reduceIte, hi2, ↓reduceDIte] at hc
            rw [hc]
            have := hall i hi
            simpa [List.getD_eq_getElem?_getD, hi2] using this
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
              Option.getD_some]
            have hc := hch false ⟨(F₂.circ n).outLenAt x, hlt⟩
            simp only [hPval, Bool.false_eq_true, ↓reduceIte] at hc
            rw [hc]
            by_cases hlt2 : (F₂.circ n).outLenAt x < F₂.outBound n
            · simp only [hlt2, ↓reduceDIte]
              have := hstop hlt2
              simpa [List.getD_eq_getElem?_getD, hlt2] using this
            · simp [hlt2]
        apply List.ext_getElem
        · simp only [AC0FnFamily.eval, evalAC0Fn_length]
          exact hout
        · intro i h1 h2
          simp only [evalAC0Fn_length] at h1
          have hi2 : i < F₂.outBound n := by
            rw [hout] at h1; exact Nat.lt_of_lt_of_le h1 ((F₂.circ n).outLenAt_le x)
          have hi' : i < outB n := Nat.lt_of_lt_of_le hi2 (Nat.le_max_right _ _)
          simp only [AC0FnFamily.eval, evalAC0Fn, List.getElem_ofFn]
          have hc := hch true ⟨i, hi'⟩
          simp only [hPval, Bool.false_eq_true, ↓reduceIte, hi2, ↓reduceDIte] at hc
          exact hc⟩

/-! ## Section 2: Cantor–Bernstein Ancestor Chains & `O(log log n)` Quadratic-Stretch Bound -/

/-- Bundles a pair of length-increasing, `1-1` reductions `f : A → B` and `g : B → A` together with
explicit left inverses `fInv`, `gInv`. -/
structure CBPair where
  f : Word → Word
  g : Word → Word
  fInv : Word → Word
  gInv : Word → Word
  f_li : IsLengthIncreasing f
  g_li : IsLengthIncreasing g
  fInv_f : ∀ x, fInv (f x) = x
  gInv_g : ∀ y, gInv (g y) = y

/-- Alternating ancestor-chain length starting at side `side` (`false` = `A`-side, `true` = `B`-side)
and word `w`, computed by well-founded recursion on `w.length`. -/
def CBPair.chainLen (P : CBPair) (side : Bool) (w : Word) : Nat :=
  match side with
  | false =>
      if h : P.g (P.gInv w) = w then
        have hlt : (P.gInv w).length < w.length := by
          have := P.g_li (P.gInv w); rw [h] at this; exact this
        1 + P.chainLen true (P.gInv w)
      else 0
  | true =>
      if h : P.f (P.fInv w) = w then
        have hlt : (P.fInv w).length < w.length := by
          have := P.f_li (P.fInv w); rw [h] at this; exact this
        1 + P.chainLen false (P.fInv w)
      else 0
termination_by w.length

/-- Ancestor-chain length on the `A`-side. -/
def CBPair.chainLenA (P : CBPair) (x : Word) : Nat := P.chainLen false x

/-- Ancestor-chain length on the `B`-side. -/
def CBPair.chainLenB (P : CBPair) (y : Word) : Nat := P.chainLen true y

/-- Unfolding law: `chainLenB (f x) = 1 + chainLenA x`. -/
theorem CBPair.chainLenB_f (P : CBPair) (x : Word) :
    P.chainLenB (P.f x) = 1 + P.chainLenA x := by
  unfold CBPair.chainLenB CBPair.chainLenA
  conv_lhs => rw [CBPair.chainLen]
  have h : P.f (P.fInv (P.f x)) = P.f x := by rw [P.fInv_f]
  simp only [↓reduceDIte, P.fInv_f]

/-- Unfolding law: `chainLenA (g y) = 1 + chainLenB y`. -/
theorem CBPair.chainLenA_g (P : CBPair) (y : Word) :
    P.chainLenA (P.g y) = 1 + P.chainLenB y := by
  unfold CBPair.chainLenA CBPair.chainLenB
  conv_lhs => rw [CBPair.chainLen]
  have h : P.g (P.gInv (P.g y)) = P.g y := by rw [P.gInv_g]
  simp only [↓reduceDIte, P.gInv_g]

/-- Forward Cantor–Bernstein bijection `h : Word → Word`. -/
def CBPair.cbFwd (P : CBPair) (x : Word) : Word :=
  if P.chainLenA x % 2 = 0 then P.f x else P.gInv x

/-- Backward Cantor–Bernstein bijection `h⁻¹ : Word → Word`. -/
def CBPair.cbBwd (P : CBPair) (y : Word) : Word :=
  if P.chainLenB y % 2 = 0 then P.g y else P.fInv y

/-- Left-inverse law: `cbBwd (cbFwd x) = x` unconditionally. -/
theorem CBPair.cbBwd_cbFwd (P : CBPair) (x : Word) : P.cbBwd (P.cbFwd x) = x := by
  unfold CBPair.cbFwd CBPair.cbBwd
  by_cases he : P.chainLenA x % 2 = 0
  · simp only [he, ↓reduceIte, P.chainLenB_f]
    have hodd : ¬ ((1 + P.chainLenA x) % 2 = 0) := by omega
    simp only [hodd, ↓reduceIte, P.fInv_f]
  · simp only [he, ↓reduceIte]
    have hpos : P.chainLenA x ≠ 0 := by omega
    have hmem : P.g (P.gInv x) = x := by
      by_contra hne
      apply hpos
      unfold CBPair.chainLenA
      rw [CBPair.chainLen]
      simp [hne]
    have hstep : P.chainLenA x = 1 + P.chainLenB (P.gInv x) := by
      have := P.chainLenA_g (P.gInv x)
      rwa [hmem] at this
    have heB : P.chainLenB (P.gInv x) % 2 = 0 := by omega
    simp only [heB, ↓reduceIte, hmem]

/-- Right-inverse law: `cbFwd (cbBwd y) = y` unconditionally. -/
theorem CBPair.cbFwd_cbBwd (P : CBPair) (y : Word) : P.cbFwd (P.cbBwd y) = y := by
  unfold CBPair.cbFwd CBPair.cbBwd
  by_cases he : P.chainLenB y % 2 = 0
  · simp only [he, ↓reduceIte, P.chainLenA_g]
    have hodd : ¬ ((1 + P.chainLenB y) % 2 = 0) := by omega
    simp only [hodd, ↓reduceIte, P.gInv_g]
  · simp only [he, ↓reduceIte]
    have hpos : P.chainLenB y ≠ 0 := by omega
    have hmem : P.f (P.fInv y) = y := by
      by_contra hne
      apply hpos
      unfold CBPair.chainLenB
      rw [CBPair.chainLen]
      simp [hne]
    have hstep : P.chainLenB y = 1 + P.chainLenA (P.fInv y) := by
      have := P.chainLenB_f (P.fInv y)
      rwa [hmem] at this
    have heA : P.chainLenA (P.fInv y) % 2 = 0 := by omega
    simp only [heA, ↓reduceIte, hmem]

/-- `cbFwd` preserves language membership whenever `f` reduces `A` to `B` and `g` reduces `B` to `A`. -/
theorem CBPair.cbFwd_preserves_mem (P : CBPair) {A B : Word → Bool}
    (hf : ∀ x, A x = B (P.f x)) (hg : ∀ y, B y = A (P.g y)) (x : Word) :
    A x = B (P.cbFwd x) := by
  unfold CBPair.cbFwd
  by_cases he : P.chainLenA x % 2 = 0
  · simp only [he, ↓reduceIte]; exact hf x
  · simp only [he, ↓reduceIte]
    have hpos : P.chainLenA x ≠ 0 := by omega
    have hmem : P.g (P.gInv x) = x := by
      by_contra hne
      apply hpos
      unfold CBPair.chainLenA
      rw [CBPair.chainLen]
      simp [hne]
    have h1 := hg (P.gInv x)
    rw [hmem] at h1
    exact h1.symm

/-- Every ancestor chain has length at most `w.length` (from strict length increase). -/
theorem CBPair.chainLen_le_length (P : CBPair) (side : Bool) (w : Word) :
    P.chainLen side w ≤ w.length := by
  match hside : side with
  | false =>
      rw [CBPair.chainLen]
      by_cases h : P.g (P.gInv w) = w
      · simp only [h, ↓reduceDIte]
        have hlt : (P.gInv w).length < w.length := by
          have := P.g_li (P.gInv w); rw [h] at this; exact this
        have ih := P.chainLen_le_length true (P.gInv w)
        omega
      · simp [h]
  | true =>
      rw [CBPair.chainLen]
      by_cases h : P.f (P.fInv w) = w
      · simp only [h, ↓reduceDIte]
        have hlt : (P.fInv w).length < w.length := by
          have := P.f_li (P.fInv w); rw [h] at this; exact this
        have ih := P.chainLen_le_length false (P.fInv w)
        omega
      · simp [h]
termination_by w.length

/-- **Doubling-Stretch `O(log n)` Ancestor-Chain Bound (`aar98_double_stretch_chain_length_le_log`):**
When `|f(x)| ≥ 2 * |x|` and `|g(y)| ≥ 2 * |y|`, every alternating ancestor chain starting at `w`
has length at most `Nat.log 2 w.length + 2`. -/
theorem aar98_double_stretch_chain_length_le_log (P : CBPair)
    (hf2 : ∀ x, 2 * x.length ≤ (P.f x).length)
    (hg2 : ∀ y, 2 * y.length ≤ (P.g y).length)
    (side : Bool) (w : Word) :
    P.chainLen side w ≤ Nat.log 2 w.length + 2 := by
  have hmain : ∀ (m : Nat) (s : Bool) (u : Word),
      u.length = m → 1 ≤ u.length → 2 ^ (P.chainLen s u - 1) ≤ u.length := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih_len =>
      intro s u hu_len hu
      match s with
      | false =>
          rw [CBPair.chainLen]
          by_cases h : P.g (P.gInv u) = u
          · simp only [h, ↓reduceDIte]
            have hlt : (P.gInv u).length < u.length := by
              have := P.g_li (P.gInv u); rw [h] at this; exact this
            by_cases hu0 : (P.gInv u).length = 0
            · have h0 : P.chainLen true (P.gInv u) = 0 :=
                Nat.eq_zero_of_le_zero ((P.chainLen_le_length true (P.gInv u)).trans (by omega))
              rw [h0]; simpa using hu
            · have h2u : 2 * (P.gInv u).length ≤ u.length := by
                have := hg2 (P.gInv u); rwa [h] at this
              have ih := ih_len (P.gInv u).length (by omega) true (P.gInv u) rfl (by omega)
              by_cases hc : P.chainLen true (P.gInv u) = 0
              · rw [hc]; simpa using hu
              · have hsub : 1 + P.chainLen true (P.gInv u) - 1 =
                    (P.chainLen true (P.gInv u) - 1) + 1 := by omega
                rw [hsub, Nat.pow_succ, Nat.mul_comm]
                exact (Nat.mul_le_mul_left 2 ih).trans h2u
          · simp only [h, ↓reduceDIte]; simpa using hu
      | true =>
          rw [CBPair.chainLen]
          by_cases h : P.f (P.fInv u) = u
          · simp only [h, ↓reduceDIte]
            have hlt : (P.fInv u).length < u.length := by
              have := P.f_li (P.fInv u); rw [h] at this; exact this
            by_cases hu0 : (P.fInv u).length = 0
            · have h0 : P.chainLen false (P.fInv u) = 0 :=
                Nat.eq_zero_of_le_zero ((P.chainLen_le_length false (P.fInv u)).trans (by omega))
              rw [h0]; simpa using hu
            · have h2u : 2 * (P.fInv u).length ≤ u.length := by
                have := hf2 (P.fInv u); rwa [h] at this
              have ih := ih_len (P.fInv u).length (by omega) false (P.fInv u) rfl (by omega)
              by_cases hc : P.chainLen false (P.fInv u) = 0
              · rw [hc]; simpa using hu
              · have hsub : 1 + P.chainLen false (P.fInv u) - 1 =
                    (P.chainLen false (P.fInv u) - 1) + 1 := by omega
                rw [hsub, Nat.pow_succ, Nat.mul_comm]
                exact (Nat.mul_le_mul_left 2 ih).trans h2u
          · simp only [h, ↓reduceDIte]; simpa using hu
  by_cases hw0 : w.length = 0
  · have := P.chainLen_le_length side w; omega
  · have hpow := hmain w.length side w rfl (by omega)
    have hlog := Nat.le_log_of_pow_le (by omega : 1 < 2) hpow
    omega

/-- **Quadratic-Stretch `O(log log n)` Ancestor-Chain Bound (`aar98_quad_stretch_chain_length_le_loglog`):**
When `|f(x)| ≥ |x| ^ 2` and `|g(y)| ≥ |y| ^ 2` for all inputs of length `≥ 2`, every alternating
ancestor chain starting at `w` has length at most `Nat.log 2 (Nat.log 2 w.length) + 3`! -/
theorem aar98_quad_stretch_chain_length_le_loglog (P : CBPair)
    (hf2 : ∀ x, 2 ≤ x.length → x.length ^ 2 ≤ (P.f x).length)
    (hg2 : ∀ y, 2 ≤ y.length → y.length ^ 2 ≤ (P.g y).length)
    (side : Bool) (w : Word) :
    P.chainLen side w ≤ Nat.log 2 (Nat.log 2 w.length) + 3 := by
  have hmain : ∀ (m : Nat) (s : Bool) (u : Word),
      u.length = m → 2 ≤ u.length → 2 ^ (2 ^ (P.chainLen s u - 2)) ≤ u.length := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih_len =>
      intro s u hu_len hu
      match s with
      | false =>
          rw [CBPair.chainLen]
          by_cases h : P.g (P.gInv u) = u
          · simp only [h, ↓reduceDIte]
            have hlt : (P.gInv u).length < u.length := by
              have := P.g_li (P.gInv u); rw [h] at this; exact this
            by_cases hu2 : (P.gInv u).length < 2
            · have hle1 : P.chainLen true (P.gInv u) ≤ 1 :=
                (P.chainLen_le_length true (P.gInv u)).trans (by omega)
              have hz : 1 + P.chainLen true (P.gInv u) - 2 = 0 := by omega
              rw [hz]; simpa using hu
            · have hsq : (P.gInv u).length ^ 2 ≤ u.length := by
                have := hg2 (P.gInv u) (by omega); rwa [h] at this
              have ih := ih_len (P.gInv u).length (by omega) true (P.gInv u) rfl (by omega)
              by_cases hc : P.chainLen true (P.gInv u) ≤ 1
              · have hz : 1 + P.chainLen true (P.gInv u) - 2 = 0 := by omega
                rw [hz]; simpa using hu
              · have hsub : 1 + P.chainLen true (P.gInv u) - 2 =
                    (P.chainLen true (P.gInv u) - 2) + 1 := by omega
                rw [hsub, Nat.pow_succ, Nat.pow_mul]
                exact (Nat.pow_le_pow_left ih 2).trans hsq
          · simp only [h, ↓reduceDIte]; simpa using hu
      | true =>
          rw [CBPair.chainLen]
          by_cases h : P.f (P.fInv u) = u
          · simp only [h, ↓reduceDIte]
            have hlt : (P.fInv u).length < u.length := by
              have := P.f_li (P.fInv u); rw [h] at this; exact this
            by_cases hu2 : (P.fInv u).length < 2
            · have hle1 : P.chainLen false (P.fInv u) ≤ 1 :=
                (P.chainLen_le_length false (P.fInv u)).trans (by omega)
              have hz : 1 + P.chainLen false (P.fInv u) - 2 = 0 := by omega
              rw [hz]; simpa using hu
            · have hsq : (P.fInv u).length ^ 2 ≤ u.length := by
                have := hf2 (P.fInv u) (by omega); rwa [h] at this
              have ih := ih_len (P.fInv u).length (by omega) false (P.fInv u) rfl (by omega)
              by_cases hc : P.chainLen false (P.fInv u) ≤ 1
              · have hz : 1 + P.chainLen false (P.fInv u) - 2 = 0 := by omega
                rw [hz]; simpa using hu
              · have hsub : 1 + P.chainLen false (P.fInv u) - 2 =
                    (P.chainLen false (P.fInv u) - 2) + 1 := by omega
                rw [hsub, Nat.pow_succ, Nat.pow_mul]
                exact (Nat.pow_le_pow_left ih 2).trans hsq
          · simp only [h, ↓reduceDIte]; simpa using hu
  by_cases hw2 : w.length < 2
  · have := P.chainLen_le_length side w; omega
  · have hpow := hmain w.length side w rfl (by omega)
    have hlog1 : 2 ^ (P.chainLen side w - 2) ≤ Nat.log 2 w.length :=
      Nat.le_log_of_pow_le (by omega : 1 < 2) hpow
    have hlog2 : P.chainLen side w - 2 ≤ Nat.log 2 (Nat.log 2 w.length) :=
      Nat.le_log_of_pow_le (by omega : 1 < 2) hlog1
    omega

/-! ## Section 3: Flagship Theorem 1 — Unconditional `AC⁰` Cantor–Bernstein Isomorphism -/

/-- **General `AC⁰` Cantor–Bernstein Lifting (`aar98_ac0_isomorphism_of_ac0_chain_parity`):**
If `P : CBPair` consists of `AC⁰`-computable, `AC⁰`-invertible, length-increasing reductions
between `A` and `B` whose ancestor-chain parity predicates lie in `AC⁰`, then `A ≅_{AC⁰} B`. -/
theorem aar98_ac0_isomorphism_of_ac0_chain_parity {A B : Word → Bool} (P : CBPair)
    (hf_ac0 : InAC0Fn P.f) (hg_ac0 : InAC0Fn P.g)
    (hfInv_ac0 : InAC0Fn P.fInv) (hgInv_ac0 : InAC0Fn P.gInv)
    (hf_red : ∀ x, A x = B (P.f x)) (hg_red : ∀ y, B y = A (P.g y))
    (hevenA : InAC0Pred (fun x => decide (P.chainLenA x % 2 = 0)))
    (hevenB : InAC0Pred (fun y => decide (P.chainLenB y % 2 = 0))) :
    IsAC0Isomorphic A B := by
  refine ⟨P.cbFwd, P.cbBwd, ?_, ?_, P.cbBwd_cbFwd, P.cbFwd_cbBwd,
    P.cbFwd_preserves_mem hf_red hg_red⟩
  · rcases ac0Fn_ite hevenA hf_ac0 hgInv_ac0 with ⟨F, hF⟩
    exact ⟨F, fun x => by simpa [CBPair.cbFwd] using hF x⟩
  · rcases ac0Fn_ite hevenB hg_ac0 hfInv_ac0 with ⟨F, hF⟩
    exact ⟨F, fun y => by simpa [CBPair.cbBwd] using hF y⟩

/-- Boolean combination closure of `InAC0Pred`: negation, conjunction, disjunction. -/
theorem ac0Pred_not {P : Word → Bool} (hP : InAC0Pred P) :
    InAC0Pred (fun x => !(P x)) := by
  rcases hP with ⟨F, hF⟩
  exact ⟨{
    depthBound := F.depthBound
    sizeCoeff := F.sizeCoeff
    sizeDeg := F.sizeDeg
    form := fun n => (F.form n).neg
    depth_le := fun n => by rw [AC0Formula.depth_neg]; exact F.depth_le n
    size_le := fun n => by rw [AC0Formula.size_neg]; exact F.size_le n
  }, fun x => by
    change (F.form x.length).neg.eval (wordToVec x) = !(P x)
    rw [AC0Formula.eval_neg]; exact congrArg (!·) (hF x)⟩

/-- Conjunction of two `AC⁰` predicates is in `AC⁰`. -/
theorem ac0Pred_and {P Q : Word → Bool} (hP : InAC0Pred P) (hQ : InAC0Pred Q) :
    InAC0Pred (fun x => P x && Q x) := by
  rcases hP with ⟨FP, hFP⟩
  rcases hQ with ⟨FQ, hFQ⟩
  let deg := max FP.sizeDeg FQ.sizeDeg
  refine ⟨{
    depthBound := max FP.depthBound FQ.depthBound + 1
    sizeCoeff := 1 + FP.sizeCoeff + FQ.sizeCoeff
    sizeDeg := deg
    form := fun n => .andGate [FP.form n, FQ.form n]
    depth_le := fun n => by
      simp only [AC0Formula.depth_andGate, List.map_cons, List.map_nil, listNatMax, Nat.max_zero]
      have d1 := FP.depth_le n; have d2 := FQ.depth_le n; omega
    size_le := fun n => by
      simp only [AC0Formula.size_andGate, List.map_cons, List.map_nil, listNatSum, Nat.add_zero]
      have h1 : (FP.form n).size ≤ FP.sizeCoeff * (n + 1) ^ deg :=
        (FP.size_le n).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)))
      have h2 : (FQ.form n).size ≤ FQ.sizeCoeff * (n + 1) ^ deg :=
        (FQ.size_le n).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)))
      have hpos : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow deg (n + 1) (Nat.succ_pos n)
      nlinarith
  }, fun x => by
    change (AC0Formula.andGate [FP.form x.length, FQ.form x.length]).eval (wordToVec x) = _
    simp only [AC0Formula.eval_andGate, List.all_cons, List.all_nil, Bool.and_true]
    rw [show (FP.form x.length).eval (wordToVec x) = P x from hFP x,
      show (FQ.form x.length).eval (wordToVec x) = Q x from hFQ x]⟩

/-- Disjunction of two `AC⁰` predicates is in `AC⁰`. -/
theorem ac0Pred_or {P Q : Word → Bool} (hP : InAC0Pred P) (hQ : InAC0Pred Q) :
    InAC0Pred (fun x => P x || Q x) := by
  have h := ac0Pred_not (ac0Pred_and (ac0Pred_not hP) (ac0Pred_not hQ))
  rcases h with ⟨F, hF⟩
  refine ⟨F, fun x => ?_⟩
  rw [hF x]
  dsimp only
  cases P x <;> cases Q x <;> rfl

/-- Pullback of an `AC⁰` predicate along an `AC⁰` function is in `AC⁰`. -/
theorem ac0Pred_comp {P : Word → Bool} {f : Word → Word} (hP : InAC0Pred P) (hf : InAC0Fn f) :
    InAC0Pred (fun x => P (f x)) := by
  have h1 : InAC0Fn (fun x => [P x]) := by
    rcases hP with ⟨FP, hFP⟩
    refine ⟨{
      depthBound := FP.depthBound
      sizeCoeff := 2 + FP.sizeCoeff
      sizeDeg := FP.sizeDeg
      outBound := fun _ => 1
      outCoeff := 1
      outDeg := 0
      out_le := fun _ => by simp
      circ := fun n => AC0Fn.ofFixed fun _ => FP.form n
      depth_le := fun n => by
        unfold AC0Fn.depth AC0Fn.ofFixed
        simp only [List.ofFn_succ, List.ofFn_zero, listNatMax, Nat.max_zero,
          AC0Formula.depth_const, Nat.zero_max]
        exact FP.depth_le n
      size_le := fun n => by
        unfold AC0Fn.size AC0Fn.ofFixed
        simp only [List.ofFn_succ, List.ofFn_zero, listNatSum, Nat.add_zero,
          AC0Formula.size_const]
        have hpos : 1 ≤ (n + 1) ^ FP.sizeDeg := Nat.one_le_pow _ _ (Nat.succ_pos n)
        have hsz := FP.size_le n
        nlinarith
    }, fun x => by
      change evalAC0Fn (AC0Fn.ofFixed fun _ : Fin 1 => FP.form x.length) x = [P x]
      rw [evalAC0Fn_ofFixed]
      simp [show (FP.form x.length).eval (wordToVec x) = P x from hFP x]⟩
  have hconst : InAC0Fn (fun _ : Word => [true]) := by
    refine ⟨{
      depthBound := 0
      sizeCoeff := 3
      sizeDeg := 0
      outBound := fun _ => 1
      outCoeff := 1
      outDeg := 0
      out_le := fun _ => by simp
      circ := fun n => AC0Fn.ofFixed fun _ => .const true
      depth_le := fun n => by
        unfold AC0Fn.depth AC0Fn.ofFixed
        simp [listNatMax]
      size_le := fun n => by
        unfold AC0Fn.size AC0Fn.ofFixed
        simp [listNatSum]
    }, fun x => by
      change evalAC0Fn (AC0Fn.ofFixed fun _ : Fin 1 => AC0Formula.const true) x = [true]
      rw [evalAC0Fn_ofFixed]; simp⟩
  have heq := ac0Pred_eqFn (ac0Fn_comp hf h1) hconst
  rcases heq with ⟨F, hF⟩
  refine ⟨F, fun x => ?_⟩
  rw [hF x]
  dsimp only
  cases P (f x) <;> rfl

/-- Constant `false` predicate is in `AC⁰`. -/
theorem ac0Pred_false : InAC0Pred (fun _ => false) :=
  ⟨{ depthBound := 0, sizeCoeff := 1, sizeDeg := 0, form := fun _ => .const false,
     depth_le := fun _ => by simp, size_le := fun _ => by simp },
   fun _ => by change (AC0Formula.const false).eval _ = false; simp⟩

/-- Constant `true` predicate is in `AC⁰`. -/
theorem ac0Pred_true : InAC0Pred (fun _ => true) :=
  ⟨{ depthBound := 0, sizeCoeff := 1, sizeDeg := 0, form := fun _ => .const true,
     depth_le := fun _ => by simp, size_le := fun _ => by simp },
   fun _ => by change (AC0Formula.const true).eval _ = true; simp⟩

/-- Iterated `k`-step preimage predicate `chainGe P side k w` asserting `k ≤ P.chainLen side w`. -/
def CBPair.chainGe (P : CBPair) : Bool → Nat → Word → Bool
  | _, 0, _ => true
  | false, k + 1, w => decide (P.g (P.gInv w) = w) && P.chainGe true k (P.gInv w)
  | true, k + 1, w => decide (P.f (P.fInv w) = w) && P.chainGe false k (P.fInv w)

/-- Exact characterization: `P.chainGe side k w = true ↔ k ≤ P.chainLen side w`. -/
theorem CBPair.chainGe_iff (P : CBPair) :
    ∀ (k : Nat) (side : Bool) (w : Word),
      P.chainGe side k w = true ↔ k ≤ P.chainLen side w
  | 0, _, _ => by simp [CBPair.chainGe]
  | k + 1, false, w => by
      simp only [CBPair.chainGe, Bool.and_eq_true, decide_eq_true_eq]
      conv_rhs => rw [CBPair.chainLen]
      by_cases h : P.g (P.gInv w) = w
      · simp only [h, true_and, ↓reduceDIte]
        rw [P.chainGe_iff k true (P.gInv w)]
        omega
      · simp [h]
  | k + 1, true, w => by
      simp only [CBPair.chainGe, Bool.and_eq_true, decide_eq_true_eq]
      conv_rhs => rw [CBPair.chainLen]
      by_cases h : P.f (P.fInv w) = w
      · simp only [h, true_and, ↓reduceDIte]
        rw [P.chainGe_iff k false (P.fInv w)]
        omega
      · simp [h]

/-- For every fixed constant `k`, `P.chainGe side k` is in `InAC0Pred`. -/
theorem CBPair.chainGe_inAC0Pred (P : CBPair)
    (hf : InAC0Fn P.f) (hg : InAC0Fn P.g) (hfInv : InAC0Fn P.fInv) (hgInv : InAC0Fn P.gInv) :
    ∀ (k : Nat) (side : Bool), InAC0Pred (P.chainGe side k)
  | 0, _ => ac0Pred_true
  | k + 1, false =>
      ac0Pred_and (ac0Pred_inRange hg hgInv P.gInv_g).1
        (ac0Pred_comp (P.chainGe_inAC0Pred hf hg hfInv hgInv k true) hgInv)
  | k + 1, true =>
      ac0Pred_and (ac0Pred_inRange hf hfInv P.fInv_f).1
        (ac0Pred_comp (P.chainGe_inAC0Pred hf hg hfInv hgInv k false) hfInv)

/-- **AAR98 Constant-Depth `AC⁰` Cantor–Bernstein Theorem for Bounded-Chain Reductions
(`aar98_ac0_isomorphism_of_bounded_chain_red`):**
If `f : A → B` and `g : B → A` are `1-1`, length-increasing, `AC⁰`-computable, `AC⁰`-invertible
reductions whose alternating ancestor chains have depth at most a constant `K`, then `A` and `B`
are unconditionally **`AC⁰`-isomorphic (`IsAC0Isomorphic A B`)**. -/
theorem aar98_ac0_isomorphism_of_bounded_chain_red {A B : Word → Bool} (P : CBPair) (K : Nat)
    (hf_ac0 : InAC0Fn P.f) (hg_ac0 : InAC0Fn P.g)
    (hfInv_ac0 : InAC0Fn P.fInv) (hgInv_ac0 : InAC0Fn P.gInv)
    (hf_red : ∀ x, A x = B (P.f x)) (hg_red : ∀ y, B y = A (P.g y))
    (hboundA : ∀ x, P.chainLenA x ≤ K) (hboundB : ∀ y, P.chainLenB y ≤ K) :
    IsAC0Isomorphic A B := by
  have heven : ∀ (side : Bool), (∀ w, P.chainLen side w ≤ K) →
      InAC0Pred (fun w => decide (P.chainLen side w % 2 = 0)) := by
    intro side hbound
    have haux : ∀ m : Nat, InAC0Pred (fun w =>
        decide (P.chainLen side w ≤ m ∧ P.chainLen side w % 2 = 0)) := by
      intro m
      induction m with
      | zero =>
          have h0 := ac0Pred_not (P.chainGe_inAC0Pred hf_ac0 hg_ac0 hfInv_ac0 hgInv_ac0 1 side)
          rcases h0 with ⟨F, hF⟩
          refine ⟨F, fun w => ?_⟩
          rw [hF w]
          apply Bool.eq_iff_iff.mpr
          rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, P.chainGe_iff 1 side w, decide_eq_true_eq]
          omega
      | succ m ih =>
          by_cases hm : (m + 1) % 2 = 0
          · have heq_m1 : InAC0Pred (fun w => decide (P.chainLen side w = m + 1)) := by
              have h := ac0Pred_and
                (P.chainGe_inAC0Pred hf_ac0 hg_ac0 hfInv_ac0 hgInv_ac0 (m + 1) side)
                (ac0Pred_not (P.chainGe_inAC0Pred hf_ac0 hg_ac0 hfInv_ac0 hgInv_ac0 (m + 2) side))
              rcases h with ⟨F, hF⟩
              refine ⟨F, fun w => ?_⟩
              rw [hF w]
              apply Bool.eq_iff_iff.mpr
              rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne,
                P.chainGe_iff (m + 1) side w, P.chainGe_iff (m + 2) side w, decide_eq_true_eq]
              omega
            have hor := ac0Pred_or ih heq_m1
            rcases hor with ⟨F, hF⟩
            refine ⟨F, fun w => ?_⟩
            rw [hF w]
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            omega
          · rcases ih with ⟨F, hF⟩
            refine ⟨F, fun w => ?_⟩
            rw [hF w]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            omega
    rcases haux K with ⟨F, hF⟩
    refine ⟨F, fun w => ?_⟩
    rw [hF w]
    simp [hbound w]
  exact aar98_ac0_isomorphism_of_ac0_chain_parity P hf_ac0 hg_ac0 hfInv_ac0 hgInv_ac0
    hf_red hg_red (heven false hboundA) (heven true hboundB)

/-- A concrete length-regular projection inverse: for each input length `m`, specifies a fixed
output length `outLen m` and a coordinate projection `projIdx m : Fin (outLen m) → Fin m` with
optional negation flags `projFlip m : Fin (outLen m) → Bool`. -/
structure ProjInvSpec where
  outLen : Nat → Nat
  outLen_le : ∀ m, outLen m ≤ m
  projIdx : (m : Nat) → Fin (outLen m) → Fin m
  projFlip : (m : Nat) → Fin (outLen m) → Bool

/-- Evaluates a `ProjInvSpec` on a word `w` as a depth-`0` projection. -/
def ProjInvSpec.eval (S : ProjInvSpec) (w : Word) : Word :=
  List.ofFn fun i : Fin (S.outLen w.length) =>
    xor (wordToVec (n := w.length) w (S.projIdx w.length i)) (S.projFlip w.length i)

/-- Every `ProjInvSpec.eval` is computable in depth-`0` `NC⁰` (hence `AC⁰`). -/
theorem ProjInvSpec.inNC0Fn (S : ProjInvSpec) : InNC0Fn S.eval := by
  refine ⟨{
    depthBound := 0
    sizeCoeff := 3
    sizeDeg := 1
    outLen := S.outLen
    outCoeff := 1
    outDeg := 1
    out_le := fun m => by have := S.outLen_le m; simp; omega
    circ := fun m => ⟨fun i =>
      if S.projFlip m i then .not (.var (S.projIdx m i)) else .var (S.projIdx m i)⟩
    depth_le := fun m => by
      unfold NC0Fn.depth
      rw [listNatMax_le_iff]
      intro a ha
      rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
      dsimp only
      cases S.projFlip m i <;> simp [NC0Tree.depth]
    size_le := fun m => by
      unfold NC0Fn.size
      have hsum := listNatSum_le_length_mul
        (xs := List.ofFn fun i : Fin (S.outLen m) =>
          (if S.projFlip m i then NC0Tree.not (.var (S.projIdx m i))
            else .var (S.projIdx m i)).size)
        (B := 2)
        (fun a ha => by
          rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
          cases S.projFlip m i <;> simp [NC0Tree.size])
      simp only [List.length_ofFn, Nat.pow_one] at hsum ⊢
      have := S.outLen_le m
      omega
  }, fun w => by
    change List.ofFn (fun i : Fin (S.outLen w.length) =>
      (if S.projFlip w.length i then NC0Tree.not (.var (S.projIdx w.length i))
        else .var (S.projIdx w.length i)).eval (wordToVec w)) = S.eval w
    unfold ProjInvSpec.eval
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      cases S.projFlip w.length ⟨i, by simpa using h1⟩ <;> simp [NC0Tree.eval]⟩

/-- Composes two single-level literal projections `(idx₁, flip₁)` and `(idx₂, flip₂)` into a single
depth-`0` literal projection on `n` bits! -/
def compLitProj {n m k : Nat} (idx₁ : Fin m → Fin n) (flip₁ : Fin m → Bool)
    (idx₂ : Fin k → Fin m) (flip₂ : Fin k → Bool) :
    (Fin k → Fin n) × (Fin k → Bool) :=
  (fun i => idx₁ (idx₂ i), fun i => xor (flip₁ (idx₂ i)) (flip₂ i))

/-- Exact `k`-step alternating candidate-ancestor projection for a pair of `ProjInvSpec`s
`Sg` (used on the `A`-side) and `Sf` (used on the `B`-side): returns `(ℓ_k, idx_k, flip_k)` where
`ℓ_k ≤ n` and `(idx_k, flip_k)` is a **depth-`0` projection** computing the `k`-th iterated
preimage directly from the length-`n` input! -/
def iterProjCand (Sg Sf : ProjInvSpec) :
    (side : Bool) → (k : Nat) → (n : Nat) →
    Σ ℓ : Nat, (Fin ℓ → Fin n) × (Fin ℓ → Bool)
  | _, 0, n => ⟨n, (id, fun _ => false)⟩
  | false, k + 1, n =>
      let prev := iterProjCand Sg Sf true k (Sg.outLen n)
      ⟨prev.1, compLitProj (Sg.projIdx n) (Sg.projFlip n) prev.2.1 prev.2.2⟩
  | true, k + 1, n =>
      let prev := iterProjCand Sg Sf false k (Sf.outLen n)
      ⟨prev.1, compLitProj (Sf.projIdx n) (Sf.projFlip n) prev.2.1 prev.2.2⟩

/-- Length of `iterProjCand` never exceeds `n`. -/
theorem iterProjCand_len_le (Sg Sf : ProjInvSpec) :
    ∀ (k : Nat) (side : Bool) (n : Nat), (iterProjCand Sg Sf side k n).1 ≤ n
  | 0, _, _ => le_refl _
  | k + 1, false, n =>
      (iterProjCand_len_le Sg Sf k true (Sg.outLen n)).trans (Sg.outLen_le n)
  | k + 1, true, n =>
      (iterProjCand_len_le Sg Sf k false (Sf.outLen n)).trans (Sf.outLen_le n)

/-- Alternating `k`-step word preimage under `Sg.eval` and `Sf.eval`. -/
def iterProjWord (Sg Sf : ProjInvSpec) : Bool → Nat → Word → Word
  | _, 0, w => w
  | false, k + 1, w => iterProjWord Sg Sf true k (Sg.eval w)
  | true, k + 1, w => iterProjWord Sg Sf false k (Sf.eval w)

/-- Evaluates the depth-`0` projection `iterProjCand Sg Sf side k w.length` on `w` and proves it
equals `iterProjWord Sg Sf side k w` identically! -/
theorem eval_iterProjCand (Sg Sf : ProjInvSpec) :
    ∀ (k : Nat) (side : Bool) (w : Word),
      let c := iterProjCand Sg Sf side k w.length
      List.ofFn (fun i : Fin c.1 => xor (wordToVec (n := w.length) w (c.2.1 i)) (c.2.2 i)) =
        iterProjWord Sg Sf side k w
  | 0, _, w => by
      dsimp only [iterProjCand, iterProjWord, id]
      have h : List.ofFn (fun i : Fin w.length => xor (wordToVec (n := w.length) w i) false) =
          vecToWord (wordToVec (n := w.length) w) := by
        unfold vecToWord; apply List.ext_getElem <;> simp
      rw [h, vecToWord_wordToVec rfl]
  | k + 1, false, w => by
      have ih := eval_iterProjCand Sg Sf k true (Sg.eval w)
      have hlen : (Sg.eval w).length = Sg.outLen w.length := by simp [ProjInvSpec.eval]
      dsimp only [iterProjCand, iterProjWord, compLitProj]
      rw [← ih]
      apply List.ext_getElem
      · simp only [List.length_ofFn]; rw [hlen]
      · intro i h1 h2
        simp only [List.length_ofFn] at h1 h2
        simp only [List.getElem_ofFn]
        have hvec : ∀ (j : Fin (Sg.outLen w.length)),
            wordToVec (n := (Sg.eval w).length) (Sg.eval w) ⟨j.1, by omega⟩ =
              xor (wordToVec (n := w.length) w (Sg.projIdx w.length j)) (Sg.projFlip w.length j) := by
          intro j
          simp only [wordToVec, ProjInvSpec.eval, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
            j.2, ↓reduceDIte, Option.getD_some]
        have hidx : ((iterProjCand Sg Sf true k (Sg.eval w).length).2.1 ⟨i, h2⟩).1 =
            ((iterProjCand Sg Sf true k (Sg.outLen w.length)).2.1 ⟨i, h1⟩).1 := by
          revert h1 h2; rw [hlen]; intros; rfl
        have hflp : (iterProjCand Sg Sf true k (Sg.eval w).length).2.2 ⟨i, h2⟩ =
            (iterProjCand Sg Sf true k (Sg.outLen w.length)).2.2 ⟨i, h1⟩ := by
          clear hidx; revert h1 h2; rw [hlen]; intros; rfl
        rw [hflp]
        have hidx_fin : (iterProjCand Sg Sf true k (Sg.eval w).length).2.1 ⟨i, h2⟩ =
            ⟨((iterProjCand Sg Sf true k (Sg.outLen w.length)).2.1 ⟨i, h1⟩).1, by
              rw [hlen]; exact ((iterProjCand Sg Sf true k (Sg.outLen w.length)).2.1 ⟨i, h1⟩).2⟩ :=
          Fin.ext hidx
        rw [hidx_fin, hvec]
        cases wordToVec (n := w.length) w _ <;> cases Sg.projFlip w.length _ <;>
          cases (iterProjCand Sg Sf true k (Sg.outLen w.length)).2.2 ⟨i, h1⟩ <;> rfl
  | k + 1, true, w => by
      have ih := eval_iterProjCand Sg Sf k false (Sf.eval w)
      have hlen : (Sf.eval w).length = Sf.outLen w.length := by simp [ProjInvSpec.eval]
      dsimp only [iterProjCand, iterProjWord, compLitProj]
      rw [← ih]
      apply List.ext_getElem
      · simp only [List.length_ofFn]; rw [hlen]
      · intro i h1 h2
        simp only [List.length_ofFn] at h1 h2
        simp only [List.getElem_ofFn]
        have hvec : ∀ (j : Fin (Sf.outLen w.length)),
            wordToVec (n := (Sf.eval w).length) (Sf.eval w) ⟨j.1, by omega⟩ =
              xor (wordToVec (n := w.length) w (Sf.projIdx w.length j)) (Sf.projFlip w.length j) := by
          intro j
          simp only [wordToVec, ProjInvSpec.eval, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
            j.2, ↓reduceDIte, Option.getD_some]
        have hidx : ((iterProjCand Sg Sf false k (Sf.eval w).length).2.1 ⟨i, h2⟩).1 =
            ((iterProjCand Sg Sf false k (Sf.outLen w.length)).2.1 ⟨i, h1⟩).1 := by
          revert h1 h2; rw [hlen]; intros; rfl
        have hflp : (iterProjCand Sg Sf false k (Sf.eval w).length).2.2 ⟨i, h2⟩ =
            (iterProjCand Sg Sf false k (Sf.outLen w.length)).2.2 ⟨i, h1⟩ := by
          clear hidx; revert h1 h2; rw [hlen]; intros; rfl
        rw [hflp]
        have hidx_fin : (iterProjCand Sg Sf false k (Sf.eval w).length).2.1 ⟨i, h2⟩ =
            ⟨((iterProjCand Sg Sf false k (Sf.outLen w.length)).2.1 ⟨i, h1⟩).1, by
              rw [hlen]; exact ((iterProjCand Sg Sf false k (Sf.outLen w.length)).2.1 ⟨i, h1⟩).2⟩ :=
          Fin.ext hidx
        rw [hidx_fin, hvec]
        cases wordToVec (n := w.length) w _ <;> cases Sf.projFlip w.length _ <;>
          cases (iterProjCand Sg Sf false k (Sf.outLen w.length)).2.2 ⟨i, h1⟩ <;> rfl

/-- Single-step candidate validity formula at depth `k`: checks whether applying `G` (when
`(side ^^ (k % 2 == 1))` is `false`) or `F` (when `true`) to candidate `k + 1` equals candidate `k`,
using **CONSTANT DEPTH** `≤ max F.depthBound G.depthBound + 4` independent of `k`! -/
def stepValidFormula (F G : AC0FnFamily) (Sg Sf : ProjInvSpec)
    (side : Bool) (n k : Nat) : AC0Formula n :=
  let c0 := iterProjCand Sg Sf side k n
  let c1 := iterProjCand Sg Sf side (k + 1) n
  let C0 : AC0Fn n c0.1 := AC0Fn.ofFixed fun i => .lit (c0.2.1 i) (c0.2.2 i)
  let H := if xor side (decide (k % 2 = 1)) then F else G
  let sub : Fin c1.1 → AC0Formula n := fun i => .lit (c1.2.1 i) (c1.2.2 i)
  let C1 : AC0Fn n (H.outBound c1.1) :=
    ⟨fun j => ((H.circ c1.1).active j).subst sub,
     fun j => ((H.circ c1.1).bits j).subst sub⟩
  eqAC0FnFormula C1 C0

/-- Helper: substituting literal projections `sub` into an `AC0Fn` commutes with `evalAC0Fn`. -/
private theorem evalAC0Fn_substLit {n ℓ m : Nat} (C : AC0Fn ℓ m)
    (idx : Fin ℓ → Fin n) (flp : Fin ℓ → Bool) (w : Word) :
    let sub : Fin ℓ → AC0Formula n := fun i => .lit (idx i) (flp i)
    let u : Word := List.ofFn fun i : Fin ℓ => xor (wordToVec (n := n) w (idx i)) (flp i)
    evalAC0Fn ⟨fun j => (C.active j).subst sub, fun j => (C.bits j).subst sub⟩ w =
      evalAC0Fn C u := by
  intro sub u
  have hvec : (fun i : Fin ℓ => (sub i).eval (wordToVec (n := n) w)) = wordToVec (n := ℓ) u := by
    funext i
    simp only [sub, AC0Formula.eval_lit, wordToVec, u, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, i.2, ↓reduceDIte, Option.getD_some]
  have hact : ∀ j : Fin m, ((C.active j).subst sub).eval (wordToVec (n := n) w) =
      (C.active j).eval (wordToVec (n := ℓ) u) := by
    intro j; rw [AC0Formula.eval_subst, hvec]
  have hbit : ∀ j : Fin m, ((C.bits j).subst sub).eval (wordToVec (n := n) w) =
      (C.bits j).eval (wordToVec (n := ℓ) u) := by
    intro j; rw [AC0Formula.eval_subst, hvec]
  have hout : (AC0Fn.mk (fun j => (C.active j).subst sub) (fun j => (C.bits j).subst sub)).outLenAt w =
      C.outLenAt u := by
    unfold AC0Fn.outLenAt
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp [hact]
  apply List.ext_getElem
  · simp [evalAC0Fn, hout]
  · intro i h1 h2
    simp only [evalAC0Fn, List.getElem_ofFn, hbit]

/-- Exact soundness of `stepValidFormula`: checks whether the `(k+1)`-th candidate maps via `G`
or `F` back to the `k`-th candidate. -/
theorem eval_stepValidFormula (F G : AC0FnFamily) (Sg Sf : ProjInvSpec)
    (side : Bool) (w : Word) (k : Nat) :
    (stepValidFormula F G Sg Sf side w.length k).eval (wordToVec w) =
      decide ((if xor side (decide (k % 2 = 1)) then F.eval else G.eval)
        (iterProjWord Sg Sf side (k + 1) w) = iterProjWord Sg Sf side k w) := by
  unfold stepValidFormula
  rw [eval_eqAC0FnFormula]
  set c0 := iterProjCand Sg Sf side k w.length
  set c1 := iterProjCand Sg Sf side (k + 1) w.length
  set H := if xor side (decide (k % 2 = 1)) then F else G
  have hC0 : evalAC0Fn (AC0Fn.ofFixed fun i : Fin c0.1 => AC0Formula.lit (c0.2.1 i) (c0.2.2 i)) w =
      iterProjWord Sg Sf side k w := by
    rw [evalAC0Fn_ofFixed]
    simpa [c0, AC0Formula.eval_lit] using eval_iterProjCand Sg Sf k side w
  have hC1_word : (List.ofFn fun i : Fin c1.1 =>
      xor (wordToVec (n := w.length) w (c1.2.1 i)) (c1.2.2 i)) =
      iterProjWord Sg Sf side (k + 1) w := eval_iterProjCand Sg Sf (k + 1) side w
  have hC1_len : (iterProjWord Sg Sf side (k + 1) w).length = c1.1 := by
    rw [← hC1_word, List.length_ofFn]
  have hC1 : evalAC0Fn
      ⟨fun j => ((H.circ c1.1).active j).subst (fun i => .lit (c1.2.1 i) (c1.2.2 i)),
       fun j => ((H.circ c1.1).bits j).subst (fun i => .lit (c1.2.1 i) (c1.2.2 i))⟩ w =
      H.eval (iterProjWord Sg Sf side (k + 1) w) := by
    rw [evalAC0Fn_substLit, hC1_word]
    unfold AC0FnFamily.eval
    rw [hC1_len]
  rw [hC0, hC1]
  dsimp only [H]
  by_cases hb : xor side (decide (k % 2 = 1)) = true <;> simp [hb]

/-- Constant depth bound on `stepValidFormula` (independent of `k` and `n`!!). -/
theorem depth_stepValidFormula_le (F G : AC0FnFamily) (Sg Sf : ProjInvSpec)
    (side : Bool) (n k : Nat) :
    (stepValidFormula F G Sg Sf side n k).depth ≤ max F.depthBound G.depthBound + 4 := by
  unfold stepValidFormula
  set c0 := iterProjCand Sg Sf side k n
  set c1 := iterProjCand Sg Sf side (k + 1) n
  set H := if xor side (decide (k % 2 = 1)) then F else G
  set sub : Fin c1.1 → AC0Formula n := fun i => .lit (c1.2.1 i) (c1.2.2 i)
  have hC0_d : (AC0Fn.ofFixed fun i : Fin c0.1 => AC0Formula.lit (c0.2.1 i) (c0.2.2 i)).depth = 0 := by
    unfold AC0Fn.depth AC0Fn.ofFixed
    apply Nat.eq_zero_of_le_zero
    rw [Nat.max_le]
    constructor <;>
    · rw [listNatMax_le_iff]; intro a ha
      rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp
  have hC1_d : (AC0Fn.mk (fun j => ((H.circ c1.1).active j).subst sub)
      (fun j => ((H.circ c1.1).bits j).subst sub)).depth ≤ H.depthBound := by
    unfold AC0Fn.depth
    rw [Nat.max_le]
    constructor
    · rw [listNatMax_le_iff]; intro a ha
      rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
      dsimp only
      have h1 := AC0Formula.depth_subst_le sub 0 (fun _ => by simp [sub]) ((H.circ c1.1).active j)
      have h2 := ((H.circ c1.1).active_depth_le j).trans (H.depth_le c1.1)
      omega
    · rw [listNatMax_le_iff]; intro a ha
      rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
      dsimp only
      have h1 := AC0Formula.depth_subst_le sub 0 (fun _ => by simp [sub]) ((H.circ c1.1).bits j)
      have h2 := ((H.circ c1.1).bits_depth_le j).trans (H.depth_le c1.1)
      omega
  have hHd : H.depthBound ≤ max F.depthBound G.depthBound := by
    dsimp only [H]
    cases xor side (decide (k % 2 = 1)) <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact Nat.le_max_right _ _
    · exact Nat.le_max_left _ _
  have h := depth_eqAC0FnFormula_le
    (AC0Fn.mk (fun j => ((H.circ c1.1).active j).subst sub)
      (fun j => ((H.circ c1.1).bits j).subst sub))
    (AC0Fn.ofFixed fun i : Fin c0.1 => AC0Formula.lit (c0.2.1 i) (c0.2.2 i))
  dsimp only
  dsimp only [sub] at h hC1_d
  omega

/-- Polynomial size bound on `stepValidFormula` (uniform across all `k`!). -/
theorem size_stepValidFormula_le (F G : AC0FnFamily) (Sg Sf : ProjInvSpec)
    (side : Bool) (n k : Nat) :
    let degM := max (max F.outDeg G.outDeg) (max (max F.sizeDeg G.sizeDeg) 1)
    let cM := F.outCoeff + G.outCoeff + F.sizeCoeff + G.sizeCoeff + 4
    (stepValidFormula F G Sg Sf side n k).size ≤
      (1 + cM * (1 + 2 * cM * cM + cM * (3 + 4 * cM))) * (n + 1) ^ (3 * degM) := by
  intro degM cM
  unfold stepValidFormula
  set c0 := iterProjCand Sg Sf side k n
  set c1 := iterProjCand Sg Sf side (k + 1) n
  set H := if xor side (decide (k % 2 = 1)) then F else G
  set sub : Fin c1.1 → AC0Formula n := fun i => .lit (c1.2.1 i) (c1.2.2 i)
  have hc0 : c0.1 ≤ n := iterProjCand_len_le Sg Sf k side n
  have hc1 : c1.1 ≤ n := iterProjCand_len_le Sg Sf (k + 1) side n
  set P := (n + 1) ^ degM
  have hP1 : 1 ≤ P := Nat.one_le_pow degM (n + 1) (Nat.succ_pos n)
  have hpow : ∀ e ≤ degM, (n + 1) ^ e ≤ P := fun e he =>
    Nat.pow_le_pow_right (Nat.succ_pos n) he
  have hlin : n + 1 ≤ P := by simpa using hpow 1 (by omega)
  have hHout : H.outBound c1.1 + 2 ≤ cM * P := by
    have h1 : H.outBound c1.1 ≤ H.outCoeff * (c1.1 + 1) ^ H.outDeg := H.out_le c1.1
    have h2 : (c1.1 + 1) ^ H.outDeg ≤ (n + 1) ^ H.outDeg :=
      Nat.pow_le_pow_left (by omega) _
    have h3 : H.outCoeff ≤ F.outCoeff + G.outCoeff ∧ H.outDeg ≤ degM := by
      dsimp only [H]
      cases xor side (decide (k % 2 = 1)) <;>
        simp only [↓reduceIte, Bool.false_eq_true] <;> constructor <;> omega
    have h4 : (n + 1) ^ H.outDeg ≤ P := hpow H.outDeg h3.2
    have h5 : H.outBound c1.1 ≤ (F.outCoeff + G.outCoeff) * P :=
      h1.trans (Nat.mul_le_mul h3.1 (h2.trans h4))
    dsimp only [cM]; nlinarith
  have hC1_sz : (AC0Fn.mk (fun j => ((H.circ c1.1).active j).subst sub)
      (fun j => ((H.circ c1.1).bits j).subst sub)).size ≤ (H.circ c1.1).size := by
    unfold AC0Fn.size
    dsimp only
    have hsub1 : ∀ f : AC0Formula c1.1, (f.subst sub).size ≤ f.size := fun f => by
      have := AC0Formula.size_subst_le sub 1 (fun _ => by simp [sub]) f
      simpa using this
    have hA : listNatSum (List.ofFn fun j : Fin (H.outBound c1.1) =>
        (((H.circ c1.1).active j).subst sub).size) ≤
        listNatSum (List.ofFn fun j : Fin (H.outBound c1.1) => ((H.circ c1.1).active j).size) := by
      rw [List.ofFn_eq_map, List.ofFn_eq_map]
      exact listNatSum_map_le _ _ _ (fun j _ => hsub1 _)
    have hB : listNatSum (List.ofFn fun j : Fin (H.outBound c1.1) =>
        (((H.circ c1.1).bits j).subst sub).size) ≤
        listNatSum (List.ofFn fun j : Fin (H.outBound c1.1) => ((H.circ c1.1).bits j).size) := by
      rw [List.ofFn_eq_map, List.ofFn_eq_map]
      exact listNatSum_map_le _ _ _ (fun j _ => hsub1 _)
    omega
  have hHsz : (AC0Fn.mk (fun j => ((H.circ c1.1).active j).subst sub)
      (fun j => ((H.circ c1.1).bits j).subst sub)).size ≤ cM * P := by
    have h1 : (H.circ c1.1).size ≤ H.sizeCoeff * (c1.1 + 1) ^ H.sizeDeg := H.size_le c1.1
    have h2 : (c1.1 + 1) ^ H.sizeDeg ≤ (n + 1) ^ H.sizeDeg :=
      Nat.pow_le_pow_left (by omega) _
    have h3 : H.sizeCoeff ≤ F.sizeCoeff + G.sizeCoeff ∧ H.sizeDeg ≤ degM := by
      dsimp only [H]
      cases xor side (decide (k % 2 = 1)) <;>
        simp only [↓reduceIte, Bool.false_eq_true] <;> constructor <;> omega
    have h4 : (n + 1) ^ H.sizeDeg ≤ P := hpow H.sizeDeg h3.2
    have h5 : (H.circ c1.1).size ≤ (F.sizeCoeff + G.sizeCoeff) * P :=
      h1.trans (Nat.mul_le_mul h3.1 (h2.trans h4))
    have := hC1_sz.trans h5
    dsimp only [cM]; nlinarith
  have hC0_sz : (AC0Fn.ofFixed fun i : Fin c0.1 => AC0Formula.lit (c0.2.1 i) (c0.2.2 i)).size ≤
      cM * P := by
    unfold AC0Fn.size AC0Fn.ofFixed
    have hA := listNatSum_le_length_mul
      (xs := List.ofFn fun _ : Fin c0.1 => (AC0Formula.const (n := n) true).size) (B := 1)
      (fun a ha => by rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp)
    have hB := listNatSum_le_length_mul
      (xs := List.ofFn fun i : Fin c0.1 => (AC0Formula.lit (c0.2.1 i) (c0.2.2 i)).size) (B := 1)
      (fun a ha => by rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp)
    simp only [List.length_ofFn, Nat.mul_one] at hA hB
    dsimp only [cM]; nlinarith
  have hc0_2 : c0.1 + 2 ≤ cM * P := by dsimp only [cM]; nlinarith
  have hsz := size_eqAC0FnFormula_le
    (AC0Fn.mk (fun j => ((H.circ c1.1).active j).subst sub)
      (fun j => ((H.circ c1.1).bits j).subst sub))
    (AC0Fn.ofFixed fun i : Fin c0.1 => AC0Formula.lit (c0.2.1 i) (c0.2.2 i))
  set s1 := (AC0Fn.mk (fun j => ((H.circ c1.1).active j).subst sub)
    (fun j => ((H.circ c1.1).bits j).subst sub)).size
  set s0 := (AC0Fn.ofFixed fun i : Fin c0.1 => AC0Formula.lit (c0.2.1 i) (c0.2.2 i)).size
  have hb1 : (H.outBound c1.1 + 2) * s1 ≤ cM * cM * P ^ 2 := by
    calc _ ≤ (cM * P) * (cM * P) := Nat.mul_le_mul hHout hHsz
      _ = cM * cM * P ^ 2 := by ring
  have hb2 : (c0.1 + 2) * s0 ≤ cM * cM * P ^ 2 := by
    calc _ ≤ (cM * P) * (cM * P) := Nat.mul_le_mul hc0_2 hC0_sz
      _ = cM * cM * P ^ 2 := by ring
  have hb3 : H.outBound c1.1 * (3 + 2 * s1 + 2 * s0) ≤ cM * (3 + 4 * cM) * P ^ 2 := by
    have hsum : 3 + 2 * s1 + 2 * s0 ≤ (3 + 4 * cM) * P := by nlinarith
    calc _ ≤ (cM * P) * ((3 + 4 * cM) * P) := Nat.mul_le_mul (by omega) hsum
      _ = cM * (3 + 4 * cM) * P ^ 2 := by ring
  have hP2 : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP1
  have hB : 1 + (H.outBound c1.1 + 2) * s1 + (c0.1 + 2) * s0 +
      H.outBound c1.1 * (3 + 2 * s1 + 2 * s0) ≤
      (1 + 2 * cM * cM + cM * (3 + 4 * cM)) * P ^ 2 := by nlinarith
  have hP3 : P ^ 3 = (n + 1) ^ (3 * degM) := by
    dsimp only [P]; rw [← Nat.pow_mul, Nat.mul_comm]
  have hP3_1 : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P hP1
  have hmul : (H.outBound c1.1 + 1) *
      (1 + (H.outBound c1.1 + 2) * s1 + (c0.1 + 2) * s0 +
        H.outBound c1.1 * (3 + 2 * s1 + 2 * s0)) ≤
      cM * (1 + 2 * cM * cM + cM * (3 + 4 * cM)) * P ^ 3 := by
    calc _ ≤ (cM * P) * ((1 + 2 * cM * cM + cM * (3 + 4 * cM)) * P ^ 2) :=
          Nat.mul_le_mul (by omega) hB
      _ = cM * (1 + 2 * cM * cM + cM * (3 + 4 * cM)) * P ^ 3 := by ring
  rw [← hP3]
  nlinarith

/-- Equivalence between `P.chainGe side k w = true` and all parallel step checks `< k` succeeding
when `P.gInv = Sg.eval` and `P.fInv = Sf.eval`. -/
theorem chainGe_iff_forall_stepValid (P : CBPair) (Sg Sf : ProjInvSpec)
    (hgInv : ∀ w, P.gInv w = Sg.eval w) (hfInv : ∀ w, P.fInv w = Sf.eval w) :
    ∀ (k : Nat) (side : Bool) (w : Word),
      P.chainGe side k w = true ↔
        ∀ j < k, (if xor side (decide (j % 2 = 1)) then P.f else P.g)
          (iterProjWord Sg Sf side (j + 1) w) = iterProjWord Sg Sf side j w
  | 0, _, _ => by simp [CBPair.chainGe]
  | k + 1, false, w => by
      simp only [CBPair.chainGe, Bool.and_eq_true, decide_eq_true_eq]
      rw [chainGe_iff_forall_stepValid P Sg Sf hgInv hfInv k true (P.gInv w)]
      constructor
      · rintro ⟨h0, hrest⟩ j hj
        cases j with
        | zero => simpa [iterProjWord, hgInv] using h0
        | succ j' =>
            have hr := hrest j' (Nat.lt_of_succ_lt_succ hj)
            have hxor : xor false (decide ((j' + 1) % 2 = 1)) = xor true (decide (j' % 2 = 1)) := by
              by_cases hp : j' % 2 = 1
              · have hp1 : ¬ ((j' + 1) % 2 = 1) := by omega
                simp [hp, hp1]
              · have hp1 : (j' + 1) % 2 = 1 := by omega
                simp [hp, hp1]
            rw [hxor]
            simpa [iterProjWord, hgInv] using hr
      · intro hall
        refine ⟨?_, fun j' hj' => ?_⟩
        · simpa [iterProjWord, hgInv] using hall 0 (Nat.succ_pos k)
        · have hr := hall (j' + 1) (Nat.succ_lt_succ hj')
          have hxor : xor false (decide ((j' + 1) % 2 = 1)) = xor true (decide (j' % 2 = 1)) := by
            by_cases hp : j' % 2 = 1
            · have hp1 : ¬ ((j' + 1) % 2 = 1) := by omega
              simp [hp, hp1]
            · have hp1 : (j' + 1) % 2 = 1 := by omega
              simp [hp, hp1]
          rw [hxor] at hr
          simpa [iterProjWord, hgInv] using hr
  | k + 1, true, w => by
      simp only [CBPair.chainGe, Bool.and_eq_true, decide_eq_true_eq]
      rw [chainGe_iff_forall_stepValid P Sg Sf hgInv hfInv k false (P.fInv w)]
      constructor
      · rintro ⟨h0, hrest⟩ j hj
        cases j with
        | zero => simpa [iterProjWord, hfInv] using h0
        | succ j' =>
            have hr := hrest j' (Nat.lt_of_succ_lt_succ hj)
            have hxor : xor true (decide ((j' + 1) % 2 = 1)) = xor false (decide (j' % 2 = 1)) := by
              by_cases hp : j' % 2 = 1
              · have hp1 : ¬ ((j' + 1) % 2 = 1) := by omega
                simp [hp, hp1]
              · have hp1 : (j' + 1) % 2 = 1 := by omega
                simp [hp, hp1]
            rw [hxor]
            simpa [iterProjWord, hfInv] using hr
      · intro hall
        refine ⟨?_, fun j' hj' => ?_⟩
        · simpa [iterProjWord, hfInv] using hall 0 (Nat.succ_pos k)
        · have hr := hall (j' + 1) (Nat.succ_lt_succ hj')
          have hxor : xor true (decide ((j' + 1) % 2 = 1)) = xor false (decide (j' % 2 = 1)) := by
            by_cases hp : j' % 2 = 1
            · have hp1 : ¬ ((j' + 1) % 2 = 1) := by omega
              simp [hp, hp1]
            · have hp1 : (j' + 1) % 2 = 1 := by omega
              simp [hp, hp1]
          rw [hxor] at hr
          simpa [iterProjWord, hfInv] using hr

/-- **Flagship Theorem 1 (Agrawal–Allender–Rudich 1998 — Unconditional `AC⁰` Cantor–Bernstein
Isomorphism Theorem — `aar98_ac0_cantor_bernstein_isomorphism`):**
If `A` and `B` are interreducible via `1-1`, length-increasing, `AC⁰`-computable,
**projection-invertible** reductions `f : A → B` and `g : B → A` (with NO constant bound on
ancestor-chain depth!), then **`A` and `B` are unconditionally `AC⁰`-isomorphic (`A ≅_{AC⁰} B`)**!

Unlike Berman–Hartmanis (which iterates `f⁻¹` and `g⁻¹` sequentially in `P`), composing projection
inverses collapses arbitrarily long candidate chains to depth-`0` projections, allowing all `≤ n`
chain-step validations and the exact chain-depth parity to be computed in parallel constant depth
`AC⁰` (`depth ≤ max d_f d_g + 6`). -/
theorem aar98_ac0_cantor_bernstein_isomorphism {A B : Word → Bool}
    (P : CBPair) (Sg Sf : ProjInvSpec)
    (hf_ac0 : InAC0Fn P.f) (hg_ac0 : InAC0Fn P.g)
    (hgInv_proj : ∀ w, P.gInv w = Sg.eval w)
    (hfInv_proj : ∀ w, P.fInv w = Sf.eval w)
    (hf_red : ∀ x, A x = B (P.f x)) (hg_red : ∀ y, B y = A (P.g y)) :
    IsAC0Isomorphic A B := by
  rcases hf_ac0 with ⟨FF, hFF⟩
  rcases hg_ac0 with ⟨FG, hFG⟩
  have heven : ∀ side : Bool, InAC0Pred (fun w => decide (P.chainLen side w % 2 = 0)) := by
    intro side
    let degM := max (max FF.outDeg FG.outDeg) (max (max FF.sizeDeg FG.sizeDeg) 1)
    let cM := FF.outCoeff + FG.outCoeff + FF.sizeCoeff + FG.sizeCoeff + 4
    let stepB := 1 + cM * (1 + 2 * cM * cM + cM * (3 + 4 * cM))
    let exactLenForm : (n : Nat) → Fin (n + 1) → AC0Formula n := fun n r =>
      .andGate (
        (stepValidFormula FF FG Sg Sf side n r.1).neg ::
        List.ofFn fun j : Fin r.1 => stepValidFormula FF FG Sg Sf side n j.1)
    let evenForm : (n : Nat) → AC0Formula n := fun n =>
      .orGate (List.ofFn fun r : Fin (n + 1) =>
        if r.1 % 2 = 0 then exactLenForm n r else .const false)
    refine ⟨{
      depthBound := max FF.depthBound FG.depthBound + 6
      sizeCoeff := 1 + (1 + stepB)
      sizeDeg := 3 * degM + 2
      form := evenForm
      depth_le := fun n => by
        dsimp only [evenForm]
        rw [AC0Formula.depth_orGate]
        have hmax : listNatMax ((List.ofFn fun r : Fin (n + 1) =>
            if r.1 % 2 = 0 then exactLenForm n r else AC0Formula.const false).map
              AC0Formula.depth) ≤ max FF.depthBound FG.depthBound + 5 := by
          rw [listNatMax_le_iff]
          intro a ha
          rcases List.mem_map.mp ha with ⟨f, hf, rfl⟩
          rcases List.mem_ofFn.mp hf with ⟨r, rfl⟩
          split_ifs
          · dsimp only [exactLenForm]
            rw [AC0Formula.depth_andGate]
            have hinner : listNatMax ((
                (stepValidFormula FF FG Sg Sf side n r.1).neg ::
                List.ofFn fun j : Fin r.1 => stepValidFormula FF FG Sg Sf side n j.1).map
                  AC0Formula.depth) ≤ max FF.depthBound FG.depthBound + 4 := by
              rw [listNatMax_le_iff]
              intro b hb
              rcases List.mem_map.mp hb with ⟨g, hg, rfl⟩
              rcases List.mem_cons.mp hg with rfl | hg'
              · rw [AC0Formula.depth_neg]
                exact depth_stepValidFormula_le FF FG Sg Sf side n r.1
              · rcases List.mem_ofFn.mp hg' with ⟨j, rfl⟩
                exact depth_stepValidFormula_le FF FG Sg Sf side n j.1
            omega
          · simp
        omega
      size_le := fun n => by
        dsimp only [evenForm]
        rw [AC0Formula.size_orGate]
        have hstep : ∀ k, (stepValidFormula FF FG Sg Sf side n k).size ≤
            stepB * (n + 1) ^ (3 * degM) := fun k => size_stepValidFormula_le FF FG Sg Sf side n k
        have hex : ∀ r : Fin (n + 1), (exactLenForm n r).size ≤
            (1 + stepB) * (n + 1) ^ (3 * degM + 1) := by
          intro r
          dsimp only [exactLenForm]
          rw [AC0Formula.size_andGate]
          simp only [List.map_cons, listNatSum, AC0Formula.size_neg]
          have hsum := listNatSum_le_length_mul
            (xs := (List.ofFn fun j : Fin r.1 => stepValidFormula FF FG Sg Sf side n j.1).map
              AC0Formula.size)
            (B := stepB * (n + 1) ^ (3 * degM))
            (fun a ha => by
              rcases List.mem_map.mp ha with ⟨g, hg, rfl⟩
              rcases List.mem_ofFn.mp hg with ⟨j, rfl⟩
              exact hstep j.1)
          simp only [List.length_map, List.length_ofFn] at hsum
          have hr1 := hstep r.1
          have hrle : r.1 + 1 ≤ n + 1 := r.2
          have hpow : (n + 1) ^ (3 * degM + 1) = (n + 1) * (n + 1) ^ (3 * degM) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          have hpos : 1 ≤ (n + 1) ^ (3 * degM + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
          have hmul : (r.1 + 1) * (stepB * (n + 1) ^ (3 * degM)) ≤
              stepB * (n + 1) ^ (3 * degM + 1) := by
            rw [hpow]
            calc
              _ ≤ (n + 1) * (stepB * (n + 1) ^ (3 * degM)) := Nat.mul_le_mul_right _ hrle
              _ = stepB * ((n + 1) * (n + 1) ^ (3 * degM)) := by ring
          nlinarith
        have hall := listNatSum_le_length_mul
          (xs := (List.ofFn fun r : Fin (n + 1) =>
            if r.1 % 2 = 0 then exactLenForm n r else AC0Formula.const false).map AC0Formula.size)
          (B := (1 + stepB) * (n + 1) ^ (3 * degM + 1))
          (fun a ha => by
            rcases List.mem_map.mp ha with ⟨g, hg, rfl⟩
            rcases List.mem_ofFn.mp hg with ⟨r, rfl⟩
            split_ifs
            · exact hex r
            · simp only [AC0Formula.size_const]
              have hpos : 1 ≤ (n + 1) ^ (3 * degM + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
              nlinarith)
        simp only [List.length_map, List.length_ofFn] at hall
        have hpow2 : (n + 1) ^ (3 * degM + 2) = (n + 1) * (n + 1) ^ (3 * degM + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hpos2 : 1 ≤ (n + 1) ^ (3 * degM + 2) := Nat.one_le_pow _ _ (Nat.succ_pos n)
        rw [hpow2] at hpos2 ⊢
        nlinarith
    }, fun w => by
      change (evenForm w.length).eval (wordToVec w) = decide (P.chainLen side w % 2 = 0)
      dsimp only [evenForm]
      rw [AC0Formula.eval_orGate]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      simp only [List.any_eq_true, List.mem_ofFn, exists_exists_eq_and]
      have hstep_eq : ∀ k, (stepValidFormula FF FG Sg Sf side w.length k).eval (wordToVec w) =
          decide ((if xor side (decide (k % 2 = 1)) then P.f else P.g)
            (iterProjWord Sg Sf side (k + 1) w) = iterProjWord Sg Sf side k w) := by
        intro k
        rw [eval_stepValidFormula]
        cases xor side (decide (k % 2 = 1)) <;> simp [hFF, hFG]
      have hex_iff : ∀ r : Fin (w.length + 1),
          (exactLenForm w.length r).eval (wordToVec w) = true ↔ P.chainLen side w = r.1 := by
        intro r
        dsimp only [exactLenForm]
        simp only [AC0Formula.eval_andGate, List.all_cons, Bool.and_eq_true, AC0Formula.eval_neg,
          Bool.not_eq_true', List.all_eq_true, List.mem_ofFn, forall_exists_index,
          forall_apply_eq_imp_iff, hstep_eq, decide_eq_true_eq, decide_eq_false_iff_not]
        have hge := (P.chainGe_iff r.1 side w).symm.trans
          (chainGe_iff_forall_stepValid P Sg Sf hgInv_proj hfInv_proj r.1 side w)
        have hge1 := (P.chainGe_iff (r.1 + 1) side w).symm.trans
          (chainGe_iff_forall_stepValid P Sg Sf hgInv_proj hfInv_proj (r.1 + 1) side w)
        constructor
        · rintro ⟨hnot, hall⟩
          have h1 : r.1 ≤ P.chainLen side w := hge.mpr (fun j hj => hall ⟨j, hj⟩)
          have h2 : ¬ (r.1 + 1 ≤ P.chainLen side w) := by
            intro hle
            exact hnot (hge1.mp hle r.1 (Nat.lt_succ_self r.1))
          omega
        · intro heq
          refine ⟨?_, fun j => hge.mp (by omega) j.1 j.2⟩
          intro hstep_r
          have h1 : r.1 + 1 ≤ P.chainLen side w := hge1.mpr (fun j hj => by
            by_cases hlt : j < r.1
            · exact hge.mp (by omega) j hlt
            · have : j = r.1 := by omega
              subst this; exact hstep_r)
          omega
      constructor
      · rintro ⟨r, hr⟩
        by_cases he : r.1 % 2 = 0
        · simp only [he, ↓reduceIte] at hr
          rw [(hex_iff r).mp hr]
          exact he
        · simp [he] at hr
      · intro he
        have hle : P.chainLen side w < w.length + 1 :=
          Nat.lt_succ_of_le (P.chainLen_le_length side w)
        refine ⟨⟨P.chainLen side w, hle⟩, ?_⟩
        simp only [he, ↓reduceIte]
        exact (hex_iff ⟨P.chainLen side w, hle⟩).mpr rfl⟩
  have hfInv_ac0 : InAC0Fn P.fInv := by
    rcases Sf.inNC0Fn with ⟨F, hF⟩
    exact nc0_subset_ac0 ⟨F, fun w => (hF w).trans (hfInv_proj w).symm⟩
  have hgInv_ac0 : InAC0Fn P.gInv := by
    rcases Sg.inNC0Fn with ⟨F, hF⟩
    exact nc0_subset_ac0 ⟨F, fun w => (hF w).trans (hgInv_proj w).symm⟩
  exact aar98_ac0_isomorphism_of_ac0_chain_parity P ⟨FF, hFF⟩ ⟨FG, hFG⟩ hfInv_ac0 hgInv_ac0
    hf_red hg_red (heven false) (heven true)

/-! ## Section 4: Flagship Theorem 2 — `AC⁰ → NC⁰` Gap Theorem & Berman–Hartmanis in `AC⁰` -/

/-- Parity (XOR) of all `B` bits in block `i` of a length-`(n * B)` Boolean vector `z`. -/
def blockParity (n B : Nat) (z : Fin (n * B) → Bool) (i : Fin n) : Bool :=
  (List.finRange B).foldl
    (fun acc j => xor acc (z ⟨i.1 * B + j.1, by
      have h1 : (i.1 + 1) * B ≤ n * B := Nat.mul_le_mul_right B i.2
      rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩))
    false

/-- Parity (XOR) of all fixed bits `(ρ u).getD false` in block `i` EXCEPT coordinate `v`. -/
def blockRestrParity (n B : Nat) (ρ : Restr (n * B)) (v : Fin (n * B)) (i : Fin n) : Bool :=
  (List.finRange B).foldl
    (fun acc j =>
      let u : Fin (n * B) := ⟨i.1 * B + j.1, by
        have h1 : (i.1 + 1) * B ≤ n * B := Nat.mul_le_mul_right B i.2
        rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
      if u = v then acc else xor acc ((ρ u).getD false))
    false

private theorem foldl_xor_shift {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc a => xor acc (f a)) init =
      xor init (l.foldl (fun acc a => xor acc (f a)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

private theorem foldl_xor_single_diff {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a0 : α) (ha0 : a0 ∈ l) (f g : α → Bool) (hdiff : ∀ a ∈ l, a ≠ a0 → f a = g a) :
    l.foldl (fun acc a => xor acc (f a)) false =
      xor (xor (f a0) (g a0)) (l.foldl (fun acc a => xor acc (g a)) false) := by
  have hcongr_aux : ∀ (xs : List α), (∀ x ∈ xs, f x = g x) →
      xs.foldl (fun acc x => xor acc (f x)) false =
        xs.foldl (fun acc x => xor acc (g x)) false := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons b bs ihb =>
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_shift bs f (f b), foldl_xor_shift bs g (g b),
          hxs b (List.mem_cons_self ..),
          ihb (fun x hx => hxs x (List.mem_cons_of_mem _ hx))]
  induction l with
  | nil => cases ha0
  | cons a rest ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_shift rest f (f a), foldl_xor_shift rest g (g a)]
      rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_rest⟩
      rcases List.mem_cons.mp ha0 with rfl | hmem
      · have hrest_eq : rest.foldl (fun acc x => xor acc (f x)) false =
            rest.foldl (fun acc x => xor acc (g x)) false :=
          hcongr_aux rest fun x hx =>
            hdiff x (List.mem_cons_of_mem _ hx) (fun heq => hnotmem (heq ▸ hx))
        rw [hrest_eq]
        cases f a0 <;> cases g a0 <;> cases rest.foldl (fun acc x => xor acc (g x)) false <;> rfl
      · have hne : a ≠ a0 := fun heq => hnotmem (heq ▸ hmem)
        have haeq : f a = g a := hdiff a (List.mem_cons_self ..) hne
        rw [haeq, ih hnd_rest hmem (fun x hx hxn => hdiff x (List.mem_cons_of_mem _ hx) hxn)]
        cases g a <;> cases f a0 <;> cases g a0 <;>
          cases rest.foldl (fun acc x => xor acc (g x)) false <;> rfl

/-- Key cancellation identity: feeding `fun i => xor (x i) (blockRestrParity n B ρ (v i) i)` into
`blockEmbed ρ v` makes `blockParity n B` recover `x i` identically for every `i : Fin n`! -/
theorem blockParity_blockEmbed_twist {n B : Nat} (ρ : Restr (n * B)) (v : Fin n → Fin (n * B))
    (hv_mem : ∀ i, v i ∈ blockFinset n B i) (hv_inj : Function.Injective v)
    (x : Fin n → Bool) (i : Fin n) :
    blockParity n B
      (blockEmbed ρ v fun k => xor (x k) (blockRestrParity n B ρ (v k) k)) i = x i := by
  let x' : Fin n → Bool := fun k => xor (x k) (blockRestrParity n B ρ (v k) k)
  let mkU : Fin B → Fin (n * B) := fun j =>
    ⟨i.1 * B + j.1, by
      have h1 : (i.1 + 1) * B ≤ n * B := Nat.mul_le_mul_right B i.2
      rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
  have hmkU_inj : Function.Injective mkU := by
    intro j₁ j₂ h
    have hv := congrArg Fin.val h; dsimp only [mkU] at hv; exact Fin.ext (by omega)
  rcases Finset.mem_image.mp (hv_mem i) with ⟨j0, _, hj0⟩
  have hvi_eq : mkU j0 = v i := hj0
  let f : Fin B → Bool := fun j => blockEmbed ρ v x' (mkU j)
  let g : Fin B → Bool := fun j => if mkU j = v i then false else (ρ (mkU j)).getD false
  have hdiff : ∀ j ∈ List.finRange B, j ≠ j0 → f j = g j := by
    intro j _ hjne
    have hune : mkU j ≠ v i := fun heq => hjne (hmkU_inj (heq.trans hvi_eq.symm))
    dsimp only [f, g]
    simp only [hune, ↓reduceIte]
    unfold blockEmbed
    cases hf : (List.finRange n).find? (fun k => decide (v k = mkU j)) with
    | none => rfl
    | some k =>
        have hdec : decide (v k = mkU j) = true := by
          have : ∀ (l : List (Fin n)) {a : Fin n},
              l.find? (fun r => decide (v r = mkU j)) = some a → decide (v a = mkU j) = true := by
            intro l
            induction l with
            | nil => intro _ h; simp [List.find?] at h
            | cons a rest ihr =>
                intro b h
                simp only [List.find?] at h
                cases hd : decide (v a = mkU j)
                · rw [hd] at h; exact ihr h
                · rw [hd] at h; simp only [Option.some.injEq] at h; subst h; exact hd
          exact this (List.finRange n) hf
        have hvk : v k = mkU j := of_decide_eq_true hdec
        by_cases hki : k = i
        · subst hki; exact absurd hvk.symm hune
        · have hdisj := blockFinset_disjoint hki (B := B)
          have hmem_i : mkU j ∈ blockFinset n B i :=
            Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          exact absurd (hvk ▸ hmem_i) (Finset.disjoint_left.mp hdisj (hv_mem k))
  have hfold_g : (List.finRange B).foldl (fun acc j => xor acc (g j)) false =
      blockRestrParity n B ρ (v i) i := by
    unfold blockRestrParity
    congr 1
    funext acc j
    dsimp only [g, mkU]
    split_ifs with heq
    · simp
    · rfl
  have hsingle := foldl_xor_single_diff (List.finRange B) (List.nodup_finRange B) j0
    (List.mem_finRange j0) f g hdiff
  change (List.finRange B).foldl (fun acc j => xor acc (f j)) false = x i
  rw [hsingle, hfold_g]
  have hfj0 : f j0 = x' i := by
    dsimp only [f]; rw [hvi_eq]; exact blockEmbed_at_live ρ v hv_inj x' i
  have hgj0 : g j0 = false := by dsimp only [g]; simp only [hvi_eq, ↓reduceIte]
  rw [hfj0, hgj0]
  dsimp only [x']
  cases x i <;> cases blockRestrParity n B ρ (v i) i <;> rfl

/-- **Block-Parity `AC⁰`-Paddability (`HasBlockParitySelfRed A`):**
A language `A : Word → Bool` is block-parity `AC⁰`-paddable if there exists a uniform constant-depth
polynomial-size fixed-output-length `AC⁰` circuit family `P(n, B) : {0,1}^{n * B} → {0,1}^{M(n, B)}`
mapping any `n`-block input `z` to an instance whose `A`-membership equals `A` evaluated on the
`n`-bit vector of block parities `(blockParity z 0, ..., blockParity z (n - 1))`.

Satisfied by `PARITY` (trivially via the identity circuit `depth = 0`), by `CNF-SAT` (via depth-`0`
Tseitin block-parity auxiliary clauses), and by every standard `AC⁰`-complete language for `NC¹`,
`L`, `NL`, `P`, `NP`, `PSPACE`, and `EXP`. -/
structure HasBlockParitySelfRed (A : Word → Bool) where
  depthBound : Nat
  sizeCoeff : Nat
  sizeDeg : Nat
  outLen : Nat → Nat → Nat
  outCoeff : Nat
  outDeg : Nat
  out_le : ∀ n B, outLen n B ≤ outCoeff * (n * B + 1) ^ outDeg
  circ : (n B : Nat) → AC0Fn (n * B) (outLen n B)
  fixed : ∀ n B j, (circ n B).active j = .const true
  depth_le : ∀ n B, (circ n B).depth ≤ depthBound
  size_le : ∀ n B, (circ n B).size ≤ sizeCoeff * (n * B + 1) ^ sizeDeg
  sound : ∀ (n B : Nat) (z : Fin (n * B) → Bool),
    A (evalAC0Fn (circ n B) (vecToWord z)) = A (List.ofFn fun i : Fin n => blockParity n B z i)

/-- **Flagship Theorem 2 (Agrawal–Allender–Rudich 1998 — `AC⁰ → NC⁰` Gap Theorem —
`aar98_ac0_to_nc0_gap_theorem`):**
For ANY block-parity `AC⁰`-paddable language `A` (`HasBlockParitySelfRed A`) and ANY language `B`,
every length-regular `AC⁰` many-one reduction `A ≤_m^{AC⁰} B` collapses unconditionally to a
constant-depth **`NC⁰` many-one reduction `A ≤_m^{NC⁰} B`**! -/
theorem aar98_ac0_to_nc0_gap_theorem {A B : Word → Bool}
    (hPad : HasBlockParitySelfRed A) (hRed : IsAC0FixedRed A B) :
    IsNC0Red A B := by
  rcases hRed with ⟨f, ⟨F, hFfix, hF⟩, hAB⟩
  -- Depth and polynomial size bounds for the composed circuit `F.circ (hPad.outLen n B) ∘ hPad.circ n B`.
  let dTot := F.depthBound + hPad.depthBound
  let outC_tot := F.outCoeff * (hPad.outCoeff + 1) ^ F.outDeg
  let outD_tot := hPad.outDeg * F.outDeg
  let sC_F := F.sizeCoeff * (hPad.outCoeff + 1) ^ F.sizeDeg
  let sD_F := hPad.outDeg * F.sizeDeg
  let K_tot := outD_tot + sD_F + hPad.sizeDeg
  let C_tot := 1 + outC_tot + outC_tot * (sC_F + 1) * (hPad.sizeCoeff + 1)
  -- Helper building the composed fixed-length `AC⁰` circuit for any `(n, B)`.
  let compCirc : (n B : Nat) → AC0Fn (n * B) (F.outBound (hPad.outLen n B)) := fun n B =>
    AC0Fn.ofFixed fun j =>
      ((F.circ (hPad.outLen n B)).bits j).subst fun i => (hPad.circ n B).bits i
  have hcomp_depth : ∀ n B, (compCirc n B).depth ≤ dTot := by
    intro n B
    dsimp only [compCirc, dTot]
    unfold AC0Fn.depth AC0Fn.ofFixed
    dsimp only
    rw [Nat.max_le]
    constructor
    · rw [listNatMax_le_iff]; intro a ha
      rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp
    · rw [listNatMax_le_iff]; intro a ha
      rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
      exact (AC0Formula.depth_subst_le _ hPad.depthBound
        (fun i => ((hPad.circ n B).bits_depth_le i).trans (hPad.depth_le n B)) _).trans
        (Nat.add_le_add_right (((F.circ _).bits_depth_le j).trans (F.depth_le _)) _)
  have hcomp_size : ∀ n B, (compCirc n B).size ≤ C_tot * (n * B + 1) ^ K_tot := by
    intro n B
    set N := n * B
    have hpos : ∀ e, 1 ≤ (N + 1) ^ e := fun e => Nat.one_le_pow e (N + 1) (Nat.succ_pos N)
    have hOut : F.outBound (hPad.outLen n B) ≤ outC_tot * (N + 1) ^ outD_tot := by
      dsimp only [outC_tot, outD_tot]
      calc
        F.outBound (hPad.outLen n B)
            ≤ F.outCoeff * (hPad.outLen n B + 1) ^ F.outDeg := F.out_le _
        _ ≤ F.outCoeff * (hPad.outCoeff * (N + 1) ^ hPad.outDeg + 1) ^ F.outDeg :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hPad.out_le n B) 1) _)
        _ ≤ F.outCoeff * ((hPad.outCoeff + 1) ^ F.outDeg * (N + 1) ^ (hPad.outDeg * F.outDeg)) :=
              Nat.mul_le_mul_left _ (poly_comp_pow_le hPad.outCoeff hPad.outDeg F.outDeg N)
        _ = _ := by rw [Nat.mul_assoc]
    have hFsz : (F.circ (hPad.outLen n B)).size ≤ sC_F * (N + 1) ^ sD_F := by
      dsimp only [sC_F, sD_F]
      calc
        (F.circ (hPad.outLen n B)).size
            ≤ F.sizeCoeff * (hPad.outLen n B + 1) ^ F.sizeDeg := F.size_le _
        _ ≤ F.sizeCoeff * (hPad.outCoeff * (N + 1) ^ hPad.outDeg + 1) ^ F.sizeDeg :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hPad.out_le n B) 1) _)
        _ ≤ F.sizeCoeff * ((hPad.outCoeff + 1) ^ F.sizeDeg * (N + 1) ^ (hPad.outDeg * F.sizeDeg)) :=
              Nat.mul_le_mul_left _ (poly_comp_pow_le hPad.outCoeff hPad.outDeg F.sizeDeg N)
        _ = _ := by rw [Nat.mul_assoc]
    have hPsz1 : max 1 (hPad.circ n B).size ≤ (hPad.sizeCoeff + 1) * (N + 1) ^ hPad.sizeDeg := by
      have h1 := hpos hPad.sizeDeg
      rw [Nat.max_le]
      exact ⟨by nlinarith, (hPad.size_le n B).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    dsimp only [compCirc]
    unfold AC0Fn.size AC0Fn.ofFixed
    dsimp only
    have hA := listNatSum_le_length_mul
      (xs := List.ofFn fun _ : Fin (F.outBound (hPad.outLen n B)) =>
        (AC0Formula.const (n := N) true).size) (B := 1)
      (fun a ha => by rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp)
    have hB := listNatSum_le_length_mul
      (xs := List.ofFn fun j : Fin (F.outBound (hPad.outLen n B)) =>
        (((F.circ (hPad.outLen n B)).bits j).subst fun i => (hPad.circ n B).bits i).size)
      (B := (F.circ (hPad.outLen n B)).size * max 1 (hPad.circ n B).size)
      (fun a ha => by
        rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
        exact (AC0Formula.size_subst_le _ (hPad.circ n B).size
          (fun i => (hPad.circ n B).bits_size_le i) _).trans
          (Nat.mul_le_mul_right _ ((F.circ _).bits_size_le j)))
    simp only [List.length_ofFn, Nat.mul_one] at hA hB
    have h1 : 1 ≤ 1 * (N + 1) ^ K_tot := by simpa using hpos K_tot
    have h2 : F.outBound (hPad.outLen n B) ≤ outC_tot * (N + 1) ^ K_tot :=
      hOut.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)))
    have hFsz1 : (F.circ (hPad.outLen n B)).size ≤ (sC_F + 1) * (N + 1) ^ sD_F :=
      hFsz.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have h3 : F.outBound (hPad.outLen n B) *
        ((F.circ (hPad.outLen n B)).size * max 1 (hPad.circ n B).size) ≤
        outC_tot * (sC_F + 1) * (hPad.sizeCoeff + 1) * (N + 1) ^ K_tot := by
      calc
        _ ≤ (outC_tot * (N + 1) ^ outD_tot) *
              (((sC_F + 1) * (N + 1) ^ sD_F) * ((hPad.sizeCoeff + 1) * (N + 1) ^ hPad.sizeDeg)) :=
            Nat.mul_le_mul hOut (Nat.mul_le_mul hFsz1 hPsz1)
        _ = outC_tot * (sC_F + 1) * (hPad.sizeCoeff + 1) * (N + 1) ^ K_tot := by
            dsimp only [K_tot]; rw [Nat.pow_add, Nat.pow_add]; ring
    calc
      1 + listNatSum _ + listNatSum _
          ≤ 1 + F.outBound (hPad.outLen n B) + F.outBound (hPad.outLen n B) *
              ((F.circ (hPad.outLen n B)).size * max 1 (hPad.circ n B).size) := by omega
      _ ≤ 1 * (N + 1) ^ K_tot + outC_tot * (N + 1) ^ K_tot +
            outC_tot * (sC_F + 1) * (hPad.sizeCoeff + 1) * (N + 1) ^ K_tot :=
            Nat.add_le_add (Nat.add_le_add h1 h2) h3
      _ = C_tot * (N + 1) ^ K_tot := by dsimp only [C_tot]; ring
  have hcomp_eval : ∀ (n B : Nat) (z : Fin (n * B) → Bool),
      evalAC0Fn (compCirc n B) (vecToWord z) =
        f (evalAC0Fn (hPad.circ n B) (vecToWord z)) := by
    intro n B z
    have hPfix : hPad.circ n B = AC0Fn.ofFixed (hPad.circ n B).bits := by
      cases hc : hPad.circ n B with
      | mk act bits =>
          unfold AC0Fn.ofFixed; congr 1; funext j
          have h := hPad.fixed n B j; simpa [hc] using h
    have hPz : evalAC0Fn (hPad.circ n B) (vecToWord z) =
        List.ofFn (fun i : Fin (hPad.outLen n B) => ((hPad.circ n B).bits i).eval z) := by
      conv_lhs => rw [hPfix]
      rw [evalAC0Fn_ofFixed, wordToVec_vecToWord]
    have hPz_len : (evalAC0Fn (hPad.circ n B) (vecToWord z)).length = hPad.outLen n B := by
      rw [hPz, List.length_ofFn]
    have hFfixed : F.circ (hPad.outLen n B) = AC0Fn.ofFixed (F.circ (hPad.outLen n B)).bits := by
      cases hc : F.circ (hPad.outLen n B) with
      | mk act bits =>
          unfold AC0Fn.ofFixed; congr 1; funext j
          have h := hFfix (hPad.outLen n B) j; simpa [hc] using h
    rw [← hF]
    change evalAC0Fn (compCirc n B) (vecToWord z) =
      evalAC0Fn (F.circ (evalAC0Fn (hPad.circ n B) (vecToWord z)).length)
        (evalAC0Fn (hPad.circ n B) (vecToWord z))
    rw [hPz_len]
    conv_rhs => rw [hFfixed]
    dsimp only [compCirc]
    rw [evalAC0Fn_ofFixed, evalAC0Fn_ofFixed, wordToVec_vecToWord]
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_ofFn, AC0Formula.eval_subst]
      congr 1
      funext i
      rw [hPz]
      simp [wordToVec, List.getD_eq_getElem?_getD]
  -- Apply `ac0_simplifies_to_nc0_under_restriction` at `B(n) = aar98BlockSize dTot C_tot K_tot n`!
  let Bfn : Nat → Nat := fun n => aar98BlockSize dTot C_tot K_tot n
  let tConst := aar98DTDepth dTot K_tot
  have hsw : ∀ n : Nat,
      ∃ (ρ : Restr (n * Bfn n)) (v : Fin n → Fin (n * Bfn n))
        (T : NC0Fn n (F.outBound (hPad.outLen n (Bfn n)))),
        (∀ i : Fin n, v i ∈ blockFinset n (Bfn n) i) ∧
        (∀ i : Fin n, ρ (v i) = none) ∧
        Function.Injective v ∧
        T.depth ≤ 2 * tConst ∧
        (∀ j, (T.bits j).size ≤ 7 * 2 ^ tConst) ∧
        (∀ (x : Fin n → Bool) (j : Fin (F.outBound (hPad.outLen n (Bfn n)))),
          (T.bits j).eval x = ((compCirc n (Bfn n)).bits j).eval (blockEmbed ρ v x)) :=
    fun n => ac0_simplifies_to_nc0_under_restriction dTot C_tot K_tot n
      (F.outBound (hPad.outLen n (Bfn n))) (compCirc n (Bfn n))
      (hcomp_depth n (Bfn n)) (hcomp_size n (Bfn n))
  choose ρ v T hv_mem hv_live hv_inj hT_dep hT_sz hT_ev using hsw
  -- Twist each `T n` by `flip n i := blockRestrParity n (Bfn n) (ρ n) (v n i) i`.
  let flip : (n : Nat) → Fin n → Bool := fun n i => blockRestrParity n (Bfn n) (ρ n) (v n i) i
  let Ttwist : (n : Nat) → NC0Fn n (F.outBound (hPad.outLen n (Bfn n))) :=
    fun n => ⟨fun j => (T n).bits j |>.substLit id (flip n)⟩
  -- Polynomial bound on `m(n) := F.outBound (hPad.outLen n (Bfn n))`.
  let baseN := 9 * (96 * aar98DTDepth dTot K_tot * aar98BaseMul dTot C_tot K_tot) ^ dTot
  let outC_nc := outC_tot * (baseN * 2 ^ (dTot + 2)) ^ outD_tot
  let outD_nc := (dTot + 2) * outD_tot
  have hm_poly : ∀ n, F.outBound (hPad.outLen n (Bfn n)) ≤ outC_nc * (n + 1) ^ outD_nc := by
    intro n
    set N := n * Bfn n
    have hN1 : N + 1 ≤ baseN * (n + 2) ^ (dTot + 2) :=
      aar98ExpandedLen_le_poly dTot C_tot K_tot n
    have hn2 : n + 2 ≤ 2 * (n + 1) := by omega
    have hN2 : N + 1 ≤ (baseN * 2 ^ (dTot + 2)) * (n + 1) ^ (dTot + 2) := by
      calc
        N + 1 ≤ baseN * (n + 2) ^ (dTot + 2) := hN1
        _ ≤ baseN * (2 * (n + 1)) ^ (dTot + 2) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn2 _)
        _ = (baseN * 2 ^ (dTot + 2)) * (n + 1) ^ (dTot + 2) := by
              rw [Nat.mul_pow]; dsimp only [baseN]; ring
    have hOutN : F.outBound (hPad.outLen n (Bfn n)) ≤ outC_tot * (N + 1) ^ outD_tot := by
      dsimp only [outC_tot, outD_tot]
      calc
        F.outBound (hPad.outLen n (Bfn n))
            ≤ F.outCoeff * (hPad.outLen n (Bfn n) + 1) ^ F.outDeg := F.out_le _
        _ ≤ F.outCoeff * (hPad.outCoeff * (N + 1) ^ hPad.outDeg + 1) ^ F.outDeg :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hPad.out_le n (Bfn n)) 1) _)
        _ ≤ F.outCoeff * ((hPad.outCoeff + 1) ^ F.outDeg * (N + 1) ^ (hPad.outDeg * F.outDeg)) :=
              Nat.mul_le_mul_left _ (poly_comp_pow_le hPad.outCoeff hPad.outDeg F.outDeg N)
        _ = _ := by rw [Nat.mul_assoc]
    calc
      F.outBound (hPad.outLen n (Bfn n))
          ≤ outC_tot * (N + 1) ^ outD_tot := hOutN
      _ ≤ outC_tot * ((baseN * 2 ^ (dTot + 2)) * (n + 1) ^ (dTot + 2)) ^ outD_tot :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN2 _)
      _ = outC_nc * (n + 1) ^ outD_nc := by
            dsimp only [outC_nc, outD_nc]
            rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  let Fnc : NC0FnFamily := {
    depthBound := 2 * tConst
    sizeCoeff := 1 + outC_nc * (14 * 2 ^ tConst)
    sizeDeg := outD_nc
    outLen := fun n => F.outBound (hPad.outLen n (Bfn n))
    outCoeff := outC_nc
    outDeg := outD_nc
    out_le := hm_poly
    circ := Ttwist
    depth_le := fun n => by
      dsimp only [Ttwist]
      unfold NC0Fn.depth
      rw [listNatMax_le_iff]
      intro a ha
      rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
      rw [NC0Tree.depth_substLit]
      exact ((T n).bits_depth_le j).trans (hT_dep n)
    size_le := fun n => by
      dsimp only [Ttwist]
      unfold NC0Fn.size
      have hsum := listNatSum_le_length_mul
        (xs := List.ofFn fun j => ((T n).bits j |>.substLit id (flip n)).size)
        (B := 14 * 2 ^ tConst)
        (fun a ha => by
          rcases List.mem_ofFn.mp ha with ⟨j, rfl⟩
          have h1 := ((T n).bits j).size_substLit_le id (flip n)
          have h2 := hT_sz n j
          omega)
      simp only [List.length_ofFn] at hsum
      have hm := hm_poly n
      have hpos : 1 ≤ (n + 1) ^ outD_nc := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hmul : F.outBound (hPad.outLen n (Bfn n)) * (14 * 2 ^ tConst) ≤
          outC_nc * (14 * 2 ^ tConst) * (n + 1) ^ outD_nc := by
        calc
          _ ≤ (outC_nc * (n + 1) ^ outD_nc) * (14 * 2 ^ tConst) := Nat.mul_le_mul_right _ hm
          _ = outC_nc * (14 * 2 ^ tConst) * (n + 1) ^ outD_nc := by ring
      nlinarith
  }
  refine ⟨Fnc.eval, ⟨Fnc, fun _ => rfl⟩, fun x => ?_⟩
  set n := x.length
  let xv : Fin n → Bool := wordToVec (n := n) x
  let z : Fin (n * Bfn n) → Bool := blockEmbed (ρ n) (v n) (fun i => xor (xv i) (flip n i))
  have hpar : (List.ofFn fun i : Fin n => blockParity n (Bfn n) z i) = x := by
    have hfn : (fun i : Fin n => blockParity n (Bfn n) z i) = xv := by
      funext i
      exact blockParity_blockEmbed_twist (ρ n) (v n) (hv_mem n) (hv_inj n) xv i
    rw [hfn]
    exact vecToWord_wordToVec (n := n) (x := x) rfl
  have heval_eq : Fnc.eval x = f (evalAC0Fn (hPad.circ n (Bfn n)) (vecToWord z)) := by
    rw [← hcomp_eval n (Bfn n) z]
    change evalNC0Fn (Ttwist n) x = evalAC0Fn (compCirc n (Bfn n)) (vecToWord z)
    dsimp only [Ttwist, compCirc]
    rw [evalNC0Fn, evalAC0Fn_ofFixed, wordToVec_vecToWord]
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_ofFn, NC0Tree.eval_substLit, id]
      exact hT_ev n (fun i => xor (xv i) (flip n i)) ⟨j, by simpa using h1⟩
  rw [heval_eq, ← hAB, hPad.sound n (Bfn n) z, hpar]

/-- Concrete parity word language on `Word` (`List.foldl xor false`). -/
def parityBool (x : Word) : Bool := x.foldl xor false

private theorem parityBool_ofFn_blockParity (n B : Nat) (z : Fin (n * B) → Bool) :
    parityBool (vecToWord z) = parityBool (List.ofFn fun i : Fin n => blockParity n B z i) := by
  induction n with
  | zero => simp [parityBool, vecToWord]
  | succ n ih =>
      let zPref : Fin (n * B) → Bool := fun u =>
        z ⟨u.1, by have : n * B ≤ (n + 1) * B := Nat.mul_le_mul_right B (Nat.le_succ n); omega⟩
      have hsplit : vecToWord z = vecToWord zPref ++
          List.ofFn (fun j : Fin B => z ⟨n * B + j.1, by
            rw [Nat.add_mul, Nat.one_mul]; omega⟩) := by
        apply List.ext_getElem
        · simp [vecToWord, Nat.add_mul]
        · intro k h1 h2
          simp only [vecToWord, List.length_ofFn, List.length_append] at h1 h2
          by_cases hlt : k < n * B
          · rw [List.getElem_append_left (by simp [vecToWord, hlt])]
            simp [vecToWord, zPref]
          · rw [List.getElem_append_right (by simp [vecToWord]; omega)]
            simp only [vecToWord, List.length_ofFn, List.getElem_ofFn]
            congr 1; apply Fin.ext; dsimp only; omega
      have hfold_app : ∀ (u v : Word), parityBool (u ++ v) = xor (parityBool u) (parityBool v) := by
        intro u v
        unfold parityBool
        rw [List.foldl_append]
        have hshift : ∀ (l : Word) (init : Bool), l.foldl xor init = xor init (l.foldl xor false) := by
          intro l
          induction l with
          | nil => intro init; simp
          | cons b bs ihb =>
              intro init
              simp only [List.foldl_cons, Bool.false_xor]
              rw [ihb (xor init b), ihb b, Bool.xor_assoc]
        exact hshift v (u.foldl xor false)
      have hofFn_last : (List.ofFn fun i : Fin (n + 1) => blockParity (n + 1) B z i) =
          (List.ofFn fun i : Fin n => blockParity n B zPref i) ++
            [blockParity (n + 1) B z ⟨n, Nat.lt_succ_self n⟩] := by
        apply List.ext_getElem
        · simp
        · intro k h1 h2
          simp only [List.length_ofFn, List.length_append, List.length_singleton] at h1 h2
          by_cases hlt : k < n
          · rw [List.getElem_append_left (by simp [hlt])]
            simp only [List.getElem_ofFn, blockParity, zPref]
          · have hk : k = n := by omega
            subst hk
            rw [List.getElem_append_right (by simp)]
            simp only [List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_singleton]
      have hlast_eq : parityBool (List.ofFn (fun j : Fin B => z ⟨n * B + j.1, by
            rw [Nat.add_mul, Nat.one_mul]; omega⟩)) =
          blockParity (n + 1) B z ⟨n, Nat.lt_succ_self n⟩ := by
        unfold parityBool blockParity
        rw [List.ofFn_eq_map, List.foldl_map]
      rw [hsplit, hfold_app, ih zPref, hofFn_last, hfold_app, hlast_eq]
      simp [parityBool]

/-- Concrete witness: `parityBool` is unconditionally block-parity `AC⁰`-paddable (with depth `0`!). -/
def hasBlockParitySelfRed_parity : HasBlockParitySelfRed parityBool where
  depthBound := 0
  sizeCoeff := 3
  sizeDeg := 1
  outLen := fun n B => n * B
  outCoeff := 1
  outDeg := 1
  out_le := fun n B => by simp
  circ := fun n B => AC0Fn.ofFixed fun i => .lit i false
  fixed := fun _ _ _ => rfl
  depth_le := fun n B => by
    unfold AC0Fn.depth AC0Fn.ofFixed
    dsimp only
    rw [Nat.max_le]
    constructor <;>
    · rw [listNatMax_le_iff]; intro a ha
      rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp
  size_le := fun n B => by
    unfold AC0Fn.size AC0Fn.ofFixed
    dsimp only
    have hA := listNatSum_le_length_mul
      (xs := List.ofFn fun _ : Fin (n * B) => (AC0Formula.const (n := n * B) true).size) (B := 1)
      (fun a ha => by rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp)
    have hB := listNatSum_le_length_mul
      (xs := List.ofFn fun i : Fin (n * B) => (AC0Formula.lit i false).size) (B := 1)
      (fun a ha => by rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; simp)
    simp only [List.length_ofFn, Nat.mul_one, Nat.pow_one] at hA hB ⊢
    omega
  sound := fun n B z => by
    have hev : evalAC0Fn (AC0Fn.ofFixed fun i : Fin (n * B) => AC0Formula.lit i false) (vecToWord z) =
        vecToWord z := by
      rw [evalAC0Fn_ofFixed, wordToVec_vecToWord]
      unfold vecToWord; apply List.ext_getElem <;> simp
    rw [hev]
    exact parityBool_ofFn_blockParity n B z

/-- **Projection-Invertible `AC⁰` Padder (`IsAC0ProjPaddable A`):**
A language `A` is `AC⁰` projection-paddable if for every fixed-output-length `AC⁰` function `f`
(with `∀ x, B (f x) = A x`? More generally, for every `InAC0FixedFn f`), pairing `f(x)` with `x`
can be encoded in `AC⁰` into a length-increasing, `1-1`, projection-invertible word preserving `A`
on the first component! -/
structure IsAC0ProjPaddable (A : Word → Bool) where
  pad : Word → Word → Word
  pad_mem : ∀ y tag, A (pad y tag) = A y
  pad_li : ∀ y tag, tag.length < (pad y tag).length
  pad_projInv : ∀ (m : Nat → Nat),
    ∃ (S : ProjInvSpec), ∀ (y tag : Word), y.length = m tag.length → S.eval (pad y tag) = tag
  pad_ac0 : ∀ {f : Word → Word}, InAC0FixedFn f → InAC0Fn (fun tag => pad (f tag) tag)

/-- **Unconditional Berman–Hartmanis Isomorphism Theorem in `AC⁰`
(`aar98_all_ac0_complete_paddable_sets_ac0_isomorphic`):**
If `A` and `B` are interreducible via length-regular `AC⁰` reductions (`IsAC0FixedRed A B` and
`IsAC0FixedRed B A`) and both `A` and `B` are `AC⁰` projection-paddable, then **`A` and `B` are
unconditionally `AC⁰`-isomorphic (`IsAC0Isomorphic A B`)**!
Moreover, if `A` and `B` are also block-parity `AC⁰`-paddable, then both reductions simultaneously
collapse to **`NC⁰` reductions (`IsNC0Red A B ∧ IsNC0Red B A`)**! -/
theorem aar98_all_ac0_complete_paddable_sets_ac0_isomorphic {A B : Word → Bool}
    (hPadA : IsAC0ProjPaddable A) (hPadB : IsAC0ProjPaddable B)
    (hAB : IsAC0FixedRed A B) (hBA : IsAC0FixedRed B A) :
    IsAC0Isomorphic A B := by
  rcases hAB with ⟨f, hfFixed, hfRed⟩
  rcases hBA with ⟨g, hgFixed, hgRed⟩
  rcases hfFixed with ⟨FF, hFFfix, hFF⟩
  rcases hgFixed with ⟨FG, hFGfix, hFG⟩
  have hf_len : ∀ x, (f x).length = FF.outBound x.length := by
    intro x
    rw [← hFF x]
    have hfix : FF.circ x.length = AC0Fn.ofFixed (FF.circ x.length).bits := by
      cases hc : FF.circ x.length with
      | mk act bits =>
          unfold AC0Fn.ofFixed; congr 1; funext j
          have h := hFFfix x.length j; simpa [hc] using h
    change (evalAC0Fn (FF.circ x.length) x).length = FF.outBound x.length
    rw [hfix, evalAC0Fn_ofFixed, List.length_ofFn]
  have hg_len : ∀ y, (g y).length = FG.outBound y.length := by
    intro y
    rw [← hFG y]
    have hfix : FG.circ y.length = AC0Fn.ofFixed (FG.circ y.length).bits := by
      cases hc : FG.circ y.length with
      | mk act bits =>
          unfold AC0Fn.ofFixed; congr 1; funext j
          have h := hFGfix y.length j; simpa [hc] using h
    change (evalAC0Fn (FG.circ y.length) y).length = FG.outBound y.length
    rw [hfix, evalAC0Fn_ofFixed, List.length_ofFn]
  obtain ⟨Sf, hSf⟩ := hPadB.pad_projInv FF.outBound
  obtain ⟨Sg, hSg⟩ := hPadA.pad_projInv FG.outBound
  let P : CBPair := {
    f := fun x => hPadB.pad (f x) x
    g := fun y => hPadA.pad (g y) y
    fInv := Sf.eval
    gInv := Sg.eval
    f_li := fun x => hPadB.pad_li (f x) x
    g_li := fun y => hPadA.pad_li (g y) y
    fInv_f := fun x => hSf (f x) x (hf_len x)
    gInv_g := fun y => hSg (g y) y (hg_len y)
  }
  exact aar98_ac0_cantor_bernstein_isomorphism P Sg Sf
    (hPadB.pad_ac0 ⟨FF, hFFfix, hFF⟩)
    (hPadA.pad_ac0 ⟨FG, hFGfix, hFG⟩)
    (fun _ => rfl) (fun _ => rfl)
    (fun x => by dsimp only [P]; rw [hPadB.pad_mem, hfRed x])
    (fun y => by dsimp only [P]; rw [hPadA.pad_mem, hgRed y])

/-- Combined Gap + Isomorphism theorem: two `AC⁰`-interreducible sets that are both projection-
paddable and block-parity-paddable are simultaneously `NC⁰`-interreducible AND `AC⁰`-isomorphic. -/
theorem aar98_gap_and_isomorphism_combined {A B : Word → Bool}
    (hPadA : IsAC0ProjPaddable A) (hPadB : IsAC0ProjPaddable B)
    (hBPA : HasBlockParitySelfRed A) (hBPB : HasBlockParitySelfRed B)
    (hAB : IsAC0FixedRed A B) (hBA : IsAC0FixedRed B A) :
    IsNC0Red A B ∧ IsNC0Red B A ∧ IsAC0Isomorphic A B :=
  ⟨aar98_ac0_to_nc0_gap_theorem hBPA hAB,
   aar98_ac0_to_nc0_gap_theorem hBPB hBA,
   aar98_all_ac0_complete_paddable_sets_ac0_isomorphic hPadA hPadB hAB hBA⟩

end PNP.AAR98AC0IsomorphismAndGapCore
