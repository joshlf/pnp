/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# De Morgan Formula Shrinkage Foundations, Subbotovskaya Baseline, and Andreev Reduction

This module builds the foundational Boolean-formula, random-restriction, counting, and
reduction machinery for Johan Håstad, *The Shrinkage Exponent of de Morgan Formulas is 2*,
SIAM Journal on Computing 27(1):48–64 (1998), `doi:10.1137/s0097539794261556`
(preliminary version FOCS '93, pp. 114–123, `doi:10.1109/sfcs.1993.366876`).

## Main Components

1. **De Morgan Formulas and Minimal Leaf Size (`Section 1`):**
   - `DMFormula n`: binary De Morgan formulas with constants `0`/`1`, literals `x_i`/`¬x_i`,
     conjunction `∧`, and disjunction `∨`, with `eval`, `leafSize`, `depth`, De Morgan negation
     `negForm`, and constant-propagation simplification `simplifyConst`.
   - `minLeafSize f`: the semantic minimum De Morgan leaf size `L*(f)` over all formulas
     computing `f : (Fin n → Bool) → Bool`, with exact characterizations of `L*(f) = 0`
     (constant functions) and `L*(f) = 1` (single literals).
2. **Random Restrictions `R_p` and Constant Simplification (`Section 2`):**
   - `Restriction n := Fin n → Option Bool`, `restrictEval`, `restrictForm`, `cSimp`, and
     exact `p`-restriction weights `restrWeight p ρ`, probability `restrProb`, and expectation
     `restrExpect` with exact normalization `∑ ρ, restrWeight p ρ = 1`.
3. **Subbotovskaya (1961) Baseline `Γ ≥ 3/2` Shrinkage (`Section 3`):**
   - Proves that minimal De Morgan formulas satisfy the no-sibling-variable invariant
     (`minimal_no_sibling_var`), single-variable expected drop `≤ (1 - 3/(2n)) · L*(φ)`
     (`subbotovskaya_single_var_sum`), uniform `k`-restriction shrinkage
     `𝔼_{R^{(k)}}[L*(φ|_ρ)] ≤ (k/n)^{3/2} · L*(φ) + 1`, and independent `R_p` shrinkage
     `𝔼_{R_p}[L*(φ|_ρ)] ≤ (p^{3/2} + p / √n) · L*(φ) + 1`.
4. **Shannon/Riordan Hard Truth-Table Counting (`Section 4`):**
   - Proves unconditionally (`exists_hard_truthTable`) that for every `k ≥ 4`, there exists
     a `k`-variable Boolean function `x*` with `minLeafSize x* ≥ 2^k / (6 + Nat.log 2 k)`.
5. **Andreev's Function and Generic Shrinkage Reduction (`Section 5`):**
   - Defines `andreevFn k m` on `2^k + k * m` variables and proves unconditionally
     (`andreev_lb_of_shrinkage`) that any shrinkage upper bound yields a corresponding explicit
     formula lower bound for `andreevFn`, with immediate Subbotovskaya `Ω(n^{5/2 - o(1)})`
     corollary (`subbotovskaya_andreev_lb`).
-/

namespace PNP.Hastad98FormulaShrinkCore

open scoped BigOperators

/-! ## Section 1: De Morgan Formulas and Semantic Minimal Leaf Size -/

/-- A De Morgan Boolean formula on `n` input variables, with negations pushed to literal leaves.
`lit i true` denotes `x_i` and `lit i false` denotes `¬x_i`. -/
inductive DMFormula (n : Nat) : Type where
  | const (b : Bool) : DMFormula n
  | lit (i : Fin n) (pos : Bool) : DMFormula n
  | and (a b : DMFormula n) : DMFormula n
  | or (a b : DMFormula n) : DMFormula n
  deriving DecidableEq, Repr

/-- Boolean evaluation of a De Morgan formula `φ` on assignment `x : Fin n → Bool`. -/
def DMFormula.eval {n : Nat} : DMFormula n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .lit i pos, x => if pos then x i else !x i
  | .and a b, x => a.eval x && b.eval x
  | .or a b, x => a.eval x || b.eval x

/-- Leaf size `L(φ)` of a De Morgan formula: the number of literal leaves (constants have size `0`). -/
def DMFormula.leafSize {n : Nat} : DMFormula n → Nat
  | .const _ => 0
  | .lit _ _ => 1
  | .and a b => a.leafSize + b.leafSize
  | .or a b => a.leafSize + b.leafSize

/-- Binary-gate depth of a De Morgan formula (constants and literals have depth `0`). -/
def DMFormula.depth {n : Nat} : DMFormula n → Nat
  | .const _ => 0
  | .lit _ _ => 0
  | .and a b => max a.depth b.depth + 1
  | .or a b => max a.depth b.depth + 1

/-- Push Boolean negation to the leaves via De Morgan's laws, preserving leaf size and depth. -/
def DMFormula.negForm {n : Nat} : DMFormula n → DMFormula n
  | .const b => .const (!b)
  | .lit i pos => .lit i (!pos)
  | .and a b => .or a.negForm b.negForm
  | .or a b => .and a.negForm b.negForm

/-- `negForm` computes the exact Boolean negation of `eval`. -/
@[simp] theorem DMFormula.eval_negForm {n : Nat} (φ : DMFormula n) (x : Fin n → Bool) :
    φ.negForm.eval x = !φ.eval x := by
  induction φ with
  | const b => rfl
  | lit i pos => cases pos <;> simp [negForm, eval]
  | and a b iha ihb => simp [negForm, eval, iha, ihb, Bool.not_and]
  | or a b iha ihb => simp [negForm, eval, iha, ihb, Bool.not_or]

/-- `negForm` preserves `leafSize`. -/
@[simp] theorem DMFormula.leafSize_negForm {n : Nat} (φ : DMFormula n) :
    φ.negForm.leafSize = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | lit _ _ => rfl
  | and _ _ iha ihb => simp [negForm, leafSize, iha, ihb]
  | or _ _ iha ihb => simp [negForm, leafSize, iha, ihb]

/-- `negForm` preserves `depth`. -/
@[simp] theorem DMFormula.depth_negForm {n : Nat} (φ : DMFormula n) :
    φ.negForm.depth = φ.depth := by
  induction φ with
  | const _ => rfl
  | lit _ _ => rfl
  | and _ _ iha ihb => simp [negForm, depth, iha, ihb]
  | or _ _ iha ihb => simp [negForm, depth, iha, ihb]

/-- Number of literal leaves in `φ` mentioning variable `i`. -/
def DMFormula.varOcc {n : Nat} : DMFormula n → Fin n → Nat
  | .const _, _ => 0
  | .lit j _, i => if j = i then 1 else 0
  | .and a b, i => a.varOcc i + b.varOcc i
  | .or a b, i => a.varOcc i + b.varOcc i

/-- Summing `varOcc φ i` over all variables `i : Fin n` equals `φ.leafSize`. -/
theorem DMFormula.sum_varOcc {n : Nat} (φ : DMFormula n) :
    (∑ i : Fin n, φ.varOcc i) = φ.leafSize := by
  induction φ with
  | const _ => simp [varOcc, leafSize]
  | lit j _ => simp [varOcc, leafSize]
  | and a b iha ihb => simp [varOcc, leafSize, Finset.sum_add_distrib, iha, ihb]
  | or a b iha ihb => simp [varOcc, leafSize, Finset.sum_add_distrib, iha, ihb]

/-- A formula is constant-free if no `.const` constructor occurs anywhere inside it. -/
def DMFormula.ConstFree {n : Nat} : DMFormula n → Prop
  | .const _ => False
  | .lit _ _ => True
  | .and a b => a.ConstFree ∧ b.ConstFree
  | .or a b => a.ConstFree ∧ b.ConstFree

/-- Every constant-free formula has leaf size at least `1`. -/
theorem DMFormula.one_le_leafSize_of_constFree {n : Nat} {φ : DMFormula n} (h : φ.ConstFree) :
    1 ≤ φ.leafSize := by
  induction φ with
  | const _ => exact False.elim h
  | lit _ _ => exact Nat.le_refl 1
  | and _ _ iha _ =>
      have := iha h.1
      simp only [leafSize]; omega
  | or _ _ iha _ =>
      have := iha h.1
      simp only [leafSize]; omega

/-- Every constant-free formula has `depth ≤ leafSize`. -/
theorem DMFormula.depth_le_leafSize_of_constFree {n : Nat} {φ : DMFormula n} (h : φ.ConstFree) :
    φ.depth ≤ φ.leafSize := by
  induction φ with
  | const _ => exact False.elim h
  | lit _ _ => simp [depth, leafSize]
  | and a b iha ihb =>
      have ha := iha h.1
      have hb := ihb h.2
      have h1a := one_le_leafSize_of_constFree h.1
      have h1b := one_le_leafSize_of_constFree h.2
      simp only [depth, leafSize]; omega
  | or a b iha ihb =>
      have ha := iha h.1
      have hb := ihb h.2
      have h1a := one_le_leafSize_of_constFree h.1
      have h1b := one_le_leafSize_of_constFree h.2
      simp only [depth, leafSize]; omega

/-- Constant-propagating smart conjunction constructor. -/
def DMFormula.mkAnd {n : Nat} : DMFormula n → DMFormula n → DMFormula n
  | .const false, _ => .const false
  | _, .const false => .const false
  | .const true, b => b
  | a, .const true => a
  | a, b => .and a b

/-- Constant-propagating smart disjunction constructor. -/
def DMFormula.mkOr {n : Nat} : DMFormula n → DMFormula n → DMFormula n
  | .const true, _ => .const true
  | _, .const true => .const true
  | .const false, b => b
  | a, .const false => a
  | a, b => .or a b

/-- `mkAnd` preserves conjunction semantics on every assignment. -/
@[simp] theorem DMFormula.eval_mkAnd {n : Nat} (a b : DMFormula n) (x : Fin n → Bool) :
    (a.mkAnd b).eval x = (a.eval x && b.eval x) := by
  cases a with
  | const ca =>
      cases ca
      · simp [mkAnd, eval]
      · cases b with
        | const cb => cases cb <;> simp [mkAnd, eval]
        | lit _ _ | and _ _ | or _ _ => simp [mkAnd, eval]
  | lit _ _ | and _ _ | or _ _ =>
      cases b with
      | const cb => cases cb <;> simp [mkAnd, eval]
      | lit _ _ | and _ _ | or _ _ => simp [mkAnd, eval]

/-- `mkOr` preserves disjunction semantics on every assignment. -/
@[simp] theorem DMFormula.eval_mkOr {n : Nat} (a b : DMFormula n) (x : Fin n → Bool) :
    (a.mkOr b).eval x = (a.eval x || b.eval x) := by
  cases a with
  | const ca =>
      cases ca
      · cases b with
        | const cb => cases cb <;> simp [mkOr, eval]
        | lit _ _ | and _ _ | or _ _ => simp [mkOr, eval]
      · simp [mkOr, eval]
  | lit _ _ | and _ _ | or _ _ =>
      cases b with
      | const cb => cases cb <;> simp [mkOr, eval]
      | lit _ _ | and _ _ | or _ _ => simp [mkOr, eval]

/-- `mkAnd` never increases total leaf count beyond `a.leafSize + b.leafSize`. -/
theorem DMFormula.leafSize_mkAnd_le {n : Nat} (a b : DMFormula n) :
    (a.mkAnd b).leafSize ≤ a.leafSize + b.leafSize := by
  cases a with
  | const ca =>
      cases ca
      · simp [mkAnd, leafSize]
      · cases b with
        | const cb => cases cb <;> simp [mkAnd, leafSize]
        | lit _ _ | and _ _ | or _ _ => simp [mkAnd, leafSize]
  | lit _ _ | and _ _ | or _ _ =>
      cases b with
      | const cb => cases cb <;> simp [mkAnd, leafSize]
      | lit _ _ | and _ _ | or _ _ => simp [mkAnd, leafSize]

/-- `mkOr` never increases total leaf count beyond `a.leafSize + b.leafSize`. -/
theorem DMFormula.leafSize_mkOr_le {n : Nat} (a b : DMFormula n) :
    (a.mkOr b).leafSize ≤ a.leafSize + b.leafSize := by
  cases a with
  | const ca =>
      cases ca
      · cases b with
        | const cb => cases cb <;> simp [mkOr, leafSize]
        | lit _ _ | and _ _ | or _ _ => simp [mkOr, leafSize]
      · simp [mkOr, leafSize]
  | lit _ _ | and _ _ | or _ _ =>
      cases b with
      | const cb => cases cb <;> simp [mkOr, leafSize]
      | lit _ _ | and _ _ | or _ _ => simp [mkOr, leafSize]

/-- Left-annihilation of `mkAnd` by `const false`. -/
@[simp] theorem DMFormula.mkAnd_const_false_left {n : Nat} (b : DMFormula n) :
    (DMFormula.const false).mkAnd b = .const false := rfl

/-- Right-annihilation of `mkAnd` by `const false`. -/
@[simp] theorem DMFormula.mkAnd_const_false_right {n : Nat} (a : DMFormula n) :
    a.mkAnd (.const false) = .const false := by
  cases a with
  | const ca => cases ca <;> rfl
  | lit _ _ | and _ _ | or _ _ => rfl

/-- Left-annihilation of `mkOr` by `const true`. -/
@[simp] theorem DMFormula.mkOr_const_true_left {n : Nat} (b : DMFormula n) :
    (DMFormula.const true).mkOr b = .const true := rfl

/-- Right-annihilation of `mkOr` by `const true`. -/
@[simp] theorem DMFormula.mkOr_const_true_right {n : Nat} (a : DMFormula n) :
    a.mkOr (.const true) = .const true := by
  cases a with
  | const ca => cases ca <;> rfl
  | lit _ _ | and _ _ | or _ _ => rfl

/-- `mkAnd` preserves the invariant of being either a constant or constant-free. -/
theorem DMFormula.mkAnd_const_or_constFree {n : Nat} {a b : DMFormula n}
    (ha : (∃ c, a = .const c) ∨ a.ConstFree)
    (hb : (∃ c, b = .const c) ∨ b.ConstFree) :
    (∃ c, a.mkAnd b = .const c) ∨ (a.mkAnd b).ConstFree := by
  rcases ha with ⟨ca, rfl⟩ | ha <;> rcases hb with ⟨cb, rfl⟩ | hb
  · cases ca <;> cases cb <;> exact Or.inl ⟨_, rfl⟩
  · cases ca
    · exact Or.inl ⟨false, rfl⟩
    · cases b with
      | const cb => cases cb <;> exact Or.inl ⟨_, rfl⟩
      | lit _ _ => exact Or.inr trivial
      | and _ _ => exact Or.inr hb
      | or _ _ => exact Or.inr hb
  · cases cb
    · exact Or.inl ⟨false, mkAnd_const_false_right a⟩
    · cases a with
      | const ca => cases ca <;> exact Or.inl ⟨_, rfl⟩
      | lit _ _ => exact Or.inr trivial
      | and _ _ => exact Or.inr ha
      | or _ _ => exact Or.inr ha
  · cases a with
    | const _ => exact False.elim ha
    | lit _ _ | and _ _ | or _ _ =>
        cases b with
        | const _ => exact False.elim hb
        | lit _ _ | and _ _ | or _ _ => exact Or.inr ⟨ha, hb⟩

/-- `mkOr` preserves the invariant of being either a constant or constant-free. -/
theorem DMFormula.mkOr_const_or_constFree {n : Nat} {a b : DMFormula n}
    (ha : (∃ c, a = .const c) ∨ a.ConstFree)
    (hb : (∃ c, b = .const c) ∨ b.ConstFree) :
    (∃ c, a.mkOr b = .const c) ∨ (a.mkOr b).ConstFree := by
  rcases ha with ⟨ca, rfl⟩ | ha <;> rcases hb with ⟨cb, rfl⟩ | hb
  · cases ca <;> cases cb <;> exact Or.inl ⟨_, rfl⟩
  · cases ca
    · cases b with
      | const cb => cases cb <;> exact Or.inl ⟨_, rfl⟩
      | lit _ _ => exact Or.inr trivial
      | and _ _ => exact Or.inr hb
      | or _ _ => exact Or.inr hb
    · exact Or.inl ⟨true, rfl⟩
  · cases cb
    · cases a with
      | const ca => cases ca <;> exact Or.inl ⟨_, rfl⟩
      | lit _ _ => exact Or.inr trivial
      | and _ _ => exact Or.inr ha
      | or _ _ => exact Or.inr ha
    · exact Or.inl ⟨true, mkOr_const_true_right a⟩
  · cases a with
    | const _ => exact False.elim ha
    | lit _ _ | and _ _ | or _ _ =>
        cases b with
        | const _ => exact False.elim hb
        | lit _ _ | and _ _ | or _ _ => exact Or.inr ⟨ha, hb⟩

/-- Bottom-up constant-propagation simplification of a De Morgan formula. -/
def DMFormula.simplifyConst {n : Nat} : DMFormula n → DMFormula n
  | .const b => .const b
  | .lit i pos => .lit i pos
  | .and a b => a.simplifyConst.mkAnd b.simplifyConst
  | .or a b => a.simplifyConst.mkOr b.simplifyConst

/-- `simplifyConst` preserves Boolean evaluation. -/
@[simp] theorem DMFormula.eval_simplifyConst {n : Nat} (φ : DMFormula n) (x : Fin n → Bool) :
    φ.simplifyConst.eval x = φ.eval x := by
  induction φ with
  | const _ => rfl
  | lit _ _ => rfl
  | and _ _ iha ihb => simp [simplifyConst, eval, iha, ihb]
  | or _ _ iha ihb => simp [simplifyConst, eval, iha, ihb]

/-- `simplifyConst` never increases leaf size. -/
theorem DMFormula.leafSize_simplifyConst_le {n : Nat} (φ : DMFormula n) :
    φ.simplifyConst.leafSize ≤ φ.leafSize := by
  induction φ with
  | const _ => exact Nat.le_refl 0
  | lit _ _ => exact Nat.le_refl 1
  | and a b iha ihb =>
      exact Nat.le_trans (leafSize_mkAnd_le _ _) (Nat.add_le_add iha ihb)
  | or a b iha ihb =>
      exact Nat.le_trans (leafSize_mkOr_le _ _) (Nat.add_le_add iha ihb)

/-- After `simplifyConst`, a formula is either a single `.const b` or completely `ConstFree`. -/
theorem DMFormula.simplifyConst_const_or_constFree {n : Nat} (φ : DMFormula n) :
    (∃ b, φ.simplifyConst = .const b) ∨ φ.simplifyConst.ConstFree := by
  induction φ with
  | const b => exact Or.inl ⟨b, rfl⟩
  | lit _ _ => exact Or.inr trivial
  | and _ _ iha ihb => exact mkAnd_const_or_constFree iha ihb
  | or _ _ iha ihb => exact mkOr_const_or_constFree iha ihb

/-- Every Boolean function `f : (Fin n → Bool) → Bool` is computable by a De Morgan formula
(via full DNF / Shannon expansion on the `n` coordinates). -/
theorem exists_dmFormula_eval {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ φ : DMFormula n, ∀ x, φ.eval x = f x := by
  induction n with
  | zero =>
      refine ⟨.const (f Fin.elim0), fun x => ?_⟩
      have hx : x = Fin.elim0 := funext (fun i => i.elim0)
      subst hx; rfl
  | succ m ih =>
      let f0 : (Fin m → Bool) → Bool := fun y => f (Fin.cons false y)
      let f1 : (Fin m → Bool) → Bool := fun y => f (Fin.cons true y)
      obtain ⟨φ0, hφ0⟩ := ih f0
      obtain ⟨φ1, hφ1⟩ := ih f1
      let lift : DMFormula m → DMFormula (m + 1) :=
        DMFormula.rec (fun b => .const b) (fun i pos => .lit i.succ pos)
          (fun _ _ a b => .and a b) (fun _ _ a b => .or a b)
      have hlift : ∀ (ψ : DMFormula m) (x : Fin (m + 1) → Bool),
          (lift ψ).eval x = ψ.eval (fun i => x i.succ) := by
        intro ψ x
        induction ψ with
        | const _ => rfl
        | lit _ pos => cases pos <;> rfl
        | and _ _ iha ihb => simp only [lift, DMFormula.eval, iha, ihb]
        | or _ _ iha ihb => simp only [lift, DMFormula.eval, iha, ihb]
      refine ⟨.or (.and (.lit 0 true) (lift φ1)) (.and (.lit 0 false) (lift φ0)), fun x => ?_⟩
      simp only [DMFormula.eval, hlift, hφ0, hφ1, f0, f1]
      have hcons : ∀ b : Bool, x 0 = b → Fin.cons b (fun i => x i.succ) = x := by
        intro b hb
        funext j
        refine Fin.cases ?_ ?_ j
        · simpa using hb.symm
        · intro k; rfl
      cases hx0 : x 0
      · simp [hcons false hx0]
      · simp [hcons true hx0]

/-- Semantic minimal De Morgan formula leaf size `L*(f)` of a Boolean function
`f : (Fin n → Bool) → Bool`. -/
noncomputable def minLeafSize {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  @Nat.find (fun s => ∃ φ : DMFormula n, (∀ x, φ.eval x = f x) ∧ φ.leafSize ≤ s)
    (Classical.decPred _)
    (let ⟨φ, hφ⟩ := exists_dmFormula_eval f; ⟨φ.leafSize, φ, hφ, Nat.le_refl _⟩)

/-- Every formula computing `f` has leaf size at least `minLeafSize f`. -/
theorem minLeafSize_le_leafSize {n : Nat} {f : (Fin n → Bool) → Bool} {φ : DMFormula n}
    (h : ∀ x, φ.eval x = f x) : minLeafSize f ≤ φ.leafSize :=
  @Nat.find_min' (fun s => ∃ ψ : DMFormula n, (∀ x, ψ.eval x = f x) ∧ ψ.leafSize ≤ s)
    (Classical.decPred _) _ _ ⟨φ, h, Nat.le_refl _⟩

/-- Every Boolean function `f` is realized by a minimal De Morgan formula of leaf size
exactly `minLeafSize f`, which is either a `.const` or `ConstFree`. -/
theorem exists_minimal_dmFormula {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ φ : DMFormula n, (∀ x, φ.eval x = f x) ∧ φ.leafSize = minLeafSize f ∧
      ((∃ b, φ = .const b) ∨ φ.ConstFree) := by
  obtain ⟨φ₀, hφ₀, hsz⟩ := @Nat.find_spec
    (fun s => ∃ φ : DMFormula n, (∀ x, φ.eval x = f x) ∧ φ.leafSize ≤ s)
    (Classical.decPred _)
    (let ⟨φ, hφ⟩ := exists_dmFormula_eval f; ⟨φ.leafSize, φ, hφ, Nat.le_refl _⟩)
  refine ⟨φ₀.simplifyConst, fun x => by rw [DMFormula.eval_simplifyConst, hφ₀], ?_,
    φ₀.simplifyConst_const_or_constFree⟩
  have hle1 := minLeafSize_le_leafSize (f := f) (φ := φ₀.simplifyConst)
    (fun x => by rw [DMFormula.eval_simplifyConst, hφ₀])
  have hle2 := Nat.le_trans φ₀.leafSize_simplifyConst_le hsz
  exact Nat.le_antisymm hle2 hle1

/-- Extensionality of `minLeafSize`. -/
theorem minLeafSize_congr {n : Nat} {f g : (Fin n → Bool) → Bool} (h : ∀ x, f x = g x) :
    minLeafSize f = minLeafSize g := by
  have hfg : f = g := funext h
  subst hfg; rfl

/-- Constant functions have minimal leaf size `0`. -/
theorem minLeafSize_const {n : Nat} (b : Bool) : minLeafSize (fun _ : Fin n → Bool => b) = 0 :=
  Nat.eq_zero_of_le_zero (minLeafSize_le_leafSize (φ := .const b) (fun _ => rfl))

/-- A literal function has minimal leaf size at most `1`. -/
theorem minLeafSize_lit_le {n : Nat} (i : Fin n) (pos : Bool) :
    minLeafSize (fun x : Fin n → Bool => if pos then x i else !x i) ≤ 1 :=
  minLeafSize_le_leafSize (φ := .lit i pos) (fun _ => rfl)

/-- A literal function has minimal leaf size exactly `1`. -/
theorem minLeafSize_lit {n : Nat} (i : Fin n) (pos : Bool) :
    minLeafSize (fun x : Fin n → Bool => if pos then x i else !x i) = 1 := by
  have hle := minLeafSize_lit_le i pos
  have hne : minLeafSize (fun x : Fin n → Bool => if pos then x i else !x i) ≠ 0 := by
    intro h0
    obtain ⟨φ, hφ, hsz, hc⟩ := exists_minimal_dmFormula
      (fun x : Fin n → Bool => if pos then x i else !x i)
    rw [h0] at hsz
    rcases hc with ⟨b, rfl⟩ | hcf
    · have h1 := hφ (fun _ => false)
      have h2 := hφ (fun _ => true)
      simp only [DMFormula.eval] at h1 h2
      cases pos <;> simp at h1 h2 <;> simp [h1] at h2
    · have := DMFormula.one_le_leafSize_of_constFree hcf; omega
  omega

/-- `minLeafSize f = 0` iff `f` is a constant Boolean function. -/
theorem minLeafSize_eq_zero_iff {n : Nat} (f : (Fin n → Bool) → Bool) :
    minLeafSize f = 0 ↔ ∃ b : Bool, ∀ x, f x = b := by
  constructor
  · intro h0
    obtain ⟨φ, hφ, hsz, hc⟩ := exists_minimal_dmFormula f
    rw [h0] at hsz
    rcases hc with ⟨b, rfl⟩ | hcf
    · exact ⟨b, fun x => (hφ x).symm⟩
    · have := DMFormula.one_le_leafSize_of_constFree hcf; omega
  · rintro ⟨b, hb⟩
    rw [minLeafSize_congr hb]
    exact minLeafSize_const b

/-- `minLeafSize f = 1` iff `f` is semantically a single literal `x_i` or `¬x_i`. -/
theorem minLeafSize_eq_one_iff {n : Nat} (f : (Fin n → Bool) → Bool) :
    minLeafSize f = 1 ↔ ∃ (i : Fin n) (pos : Bool),
      ∀ x, f x = (if pos then x i else !x i) := by
  constructor
  · intro h1
    obtain ⟨φ, hφ, hsz, hc⟩ := exists_minimal_dmFormula f
    rw [h1] at hsz
    rcases hc with ⟨b, rfl⟩ | hcf
    · simp [DMFormula.leafSize] at hsz
    · cases φ with
      | const _ => exact False.elim hcf
      | lit i pos => exact ⟨i, pos, fun x => (hφ x).symm⟩
      | and a b =>
          have ha := DMFormula.one_le_leafSize_of_constFree hcf.1
          have hb := DMFormula.one_le_leafSize_of_constFree hcf.2
          simp only [DMFormula.leafSize] at hsz; omega
      | or a b =>
          have ha := DMFormula.one_le_leafSize_of_constFree hcf.1
          have hb := DMFormula.one_le_leafSize_of_constFree hcf.2
          simp only [DMFormula.leafSize] at hsz; omega
  · rintro ⟨i, pos, h⟩
    rw [minLeafSize_congr h]
    exact minLeafSize_lit i pos

/-- Negation preserves minimal De Morgan leaf size. -/
theorem minLeafSize_not {n : Nat} (f : (Fin n → Bool) → Bool) :
    minLeafSize (fun x => !f x) = minLeafSize f := by
  apply Nat.le_antisymm
  · obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula f
    calc minLeafSize (fun x => !f x)
        ≤ φ.negForm.leafSize := minLeafSize_le_leafSize (fun x => by simp [hφ])
      _ = minLeafSize f := by rw [DMFormula.leafSize_negForm, hsz]
  · obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula (fun x => !f x)
    calc minLeafSize f
        ≤ φ.negForm.leafSize :=
          minLeafSize_le_leafSize (fun x => by simp [hφ])
      _ = minLeafSize (fun x => !f x) := by rw [DMFormula.leafSize_negForm, hsz]

/-- Subadditivity of `minLeafSize` under conjunction. -/
theorem minLeafSize_and_le {n : Nat} (f g : (Fin n → Bool) → Bool) :
    minLeafSize (fun x => f x && g x) ≤ minLeafSize f + minLeafSize g := by
  obtain ⟨φ, hφ, hsφ, _⟩ := exists_minimal_dmFormula f
  obtain ⟨ψ, hψ, hsψ, _⟩ := exists_minimal_dmFormula g
  calc minLeafSize (fun x => f x && g x)
      ≤ (DMFormula.and φ ψ).leafSize :=
        minLeafSize_le_leafSize (fun x => by simp [DMFormula.eval, hφ, hψ])
    _ = minLeafSize f + minLeafSize g := by simp [DMFormula.leafSize, hsφ, hsψ]

/-- Subadditivity of `minLeafSize` under disjunction. -/
theorem minLeafSize_or_le {n : Nat} (f g : (Fin n → Bool) → Bool) :
    minLeafSize (fun x => f x || g x) ≤ minLeafSize f + minLeafSize g := by
  obtain ⟨φ, hφ, hsφ, _⟩ := exists_minimal_dmFormula f
  obtain ⟨ψ, hψ, hsψ, _⟩ := exists_minimal_dmFormula g
  calc minLeafSize (fun x => f x || g x)
      ≤ (DMFormula.or φ ψ).leafSize :=
        minLeafSize_le_leafSize (fun x => by simp [DMFormula.eval, hφ, hψ])
    _ = minLeafSize f + minLeafSize g := by simp [DMFormula.leafSize, hsφ, hsψ]

/-- Substituting a constant into a formula and applying constant propagation. -/
def DMFormula.substConst {n : Nat} (φ : DMFormula n) (i : Fin n) (val : Bool) : DMFormula n :=
  match φ with
  | .const b => .const b
  | .lit j pos => if j = i then .const (if pos then val else !val) else .lit j pos
  | .and a b => (a.substConst i val).mkAnd (b.substConst i val)
  | .or a b => (a.substConst i val).mkOr (b.substConst i val)

/-- `substConst` evaluates identically to updating coordinate `i` to `val`. -/
@[simp] theorem DMFormula.eval_substConst {n : Nat} (φ : DMFormula n) (i : Fin n) (val : Bool)
    (x : Fin n → Bool) :
    (φ.substConst i val).eval x = φ.eval (Function.update x i val) := by
  induction φ with
  | const _ => rfl
  | lit j pos =>
      simp only [substConst, eval]
      by_cases h : j = i
      · subst h; simp [Function.update_self, eval]
      · simp [h, eval]
  | and _ _ iha ihb => simp [substConst, eval, iha, ihb]
  | or _ _ iha ihb => simp [substConst, eval, iha, ihb]

/-- `substConst` removes at least `varOcc φ i` leaves from `φ`. -/
theorem DMFormula.leafSize_substConst_add_varOcc {n : Nat} (φ : DMFormula n) (i : Fin n)
    (val : Bool) :
    (φ.substConst i val).leafSize + φ.varOcc i ≤ φ.leafSize := by
  induction φ with
  | const _ => simp [substConst, varOcc, leafSize]
  | lit j pos =>
      simp only [substConst, varOcc, leafSize]
      by_cases h : j = i <;> simp [h, leafSize]
  | and a b iha ihb =>
      have hmk := leafSize_mkAnd_le (a.substConst i val) (b.substConst i val)
      simp only [substConst, varOcc, leafSize]; omega
  | or a b iha ihb =>
      have hmk := leafSize_mkOr_le (a.substConst i val) (b.substConst i val)
      simp only [substConst, varOcc, leafSize]; omega

/-- Fixing a single variable never increases `minLeafSize`. -/
theorem minLeafSize_update_le {n : Nat} (f : (Fin n → Bool) → Bool) (i : Fin n) (val : Bool) :
    minLeafSize (fun x => f (Function.update x i val)) ≤ minLeafSize f := by
  obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula f
  have h1 : minLeafSize (fun x => f (Function.update x i val)) ≤ (φ.substConst i val).leafSize :=
    minLeafSize_le_leafSize (fun x => by simp [hφ])
  have h2 := φ.leafSize_substConst_add_varOcc i val
  omega

/-! ## Section 2: Restrictions `R_p` and Exact Product Measures -/

/-- A partial restriction `ρ : Fin n → Option Bool`, where `none` leaves a variable free (`*`)
and `some b` fixes it to constant `b`. -/
abbrev Restriction (n : Nat) := Fin n → Option Bool

/-- Fill the unassigned (`none`) coordinates of `ρ` using a total assignment `x`. -/
def fillRestr {n : Nat} (ρ : Restriction n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => (ρ i).getD (x i)

/-- The restricted Boolean function `f|_ρ(x) = f(fillRestr ρ x)`. -/
def restrictEval {n : Nat} (f : (Fin n → Bool) → Bool) (ρ : Restriction n) :
    (Fin n → Bool) → Bool :=
  fun x => f (fillRestr ρ x)

/-- Restrict a De Morgan formula syntactically by substituting assigned coordinates. -/
def restrictForm {n : Nat} : DMFormula n → Restriction n → DMFormula n
  | .const b, _ => .const b
  | .lit i pos, ρ =>
      match ρ i with
      | none => .lit i pos
      | some b => .const (if pos then b else !b)
  | .and a b, ρ => .and (restrictForm a ρ) (restrictForm b ρ)
  | .or a b, ρ => .or (restrictForm a ρ) (restrictForm b ρ)

/-- Syntactic restriction followed by bottom-up constant propagation (`cSimp`). -/
def restrictSimplify {n : Nat} (φ : DMFormula n) (ρ : Restriction n) : DMFormula n :=
  (restrictForm φ ρ).simplifyConst

/-- `restrictForm` computes `restrictEval`. -/
@[simp] theorem eval_restrictForm {n : Nat} (φ : DMFormula n) (ρ : Restriction n)
    (x : Fin n → Bool) :
    (restrictForm φ ρ).eval x = restrictEval φ.eval ρ x := by
  induction φ with
  | const _ => rfl
  | lit i pos =>
      cases h : ρ i <;> simp [restrictForm, restrictEval, fillRestr, h, DMFormula.eval]
  | and a b iha ihb => simp only [restrictForm, DMFormula.eval, restrictEval, iha, ihb]
  | or a b iha ihb => simp only [restrictForm, DMFormula.eval, restrictEval, iha, ihb]

/-- `restrictSimplify` computes `restrictEval`. -/
@[simp] theorem eval_restrictSimplify {n : Nat} (φ : DMFormula n) (ρ : Restriction n)
    (x : Fin n → Bool) :
    (restrictSimplify φ ρ).eval x = restrictEval φ.eval ρ x := by
  simp [restrictSimplify]

/-- `restrictForm` never increases `leafSize`. -/
theorem leafSize_restrictForm_le {n : Nat} (φ : DMFormula n) (ρ : Restriction n) :
    (restrictForm φ ρ).leafSize ≤ φ.leafSize := by
  induction φ with
  | const _ => exact Nat.le_refl 0
  | lit i pos =>
      simp only [restrictForm, DMFormula.leafSize]
      cases ρ i <;> simp [DMFormula.leafSize]
  | and _ _ iha ihb => simp only [restrictForm, DMFormula.leafSize]; omega
  | or _ _ iha ihb => simp only [restrictForm, DMFormula.leafSize]; omega

/-- Restricting a formula never increases `minLeafSize`. -/
theorem minLeafSize_restrictEval_le {n : Nat} (f : (Fin n → Bool) → Bool) (ρ : Restriction n) :
    minLeafSize (restrictEval f ρ) ≤ minLeafSize f := by
  obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula f
  calc minLeafSize (restrictEval f ρ)
      ≤ (restrictForm φ ρ).leafSize :=
        minLeafSize_le_leafSize (fun x => by simp [restrictEval, hφ])
    _ ≤ φ.leafSize := leafSize_restrictForm_le φ ρ
    _ = minLeafSize f := hsz

/-- Extending a restriction by fixing a free (`none`) variable `i` to `b` corresponds to updating
coordinate `i` in `restrictEval`. -/
theorem restrictEval_update_some {n : Nat} (f : (Fin n → Bool) → Bool) (ρ : Restriction n)
    (i : Fin n) (hnone : ρ i = none) (b : Bool) (x : Fin n → Bool) :
    restrictEval f (Function.update ρ i (some b)) x =
      restrictEval f ρ (Function.update x i b) := by
  simp only [restrictEval]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp [fillRestr, hnone]
  · simp [fillRestr, Function.update_of_ne h]

/-- Fixing one additional free variable in a restriction never increases `minLeafSize`. -/
theorem minLeafSize_restrictEval_update_le {n : Nat} (f : (Fin n → Bool) → Bool)
    (ρ : Restriction n) (i : Fin n) (hnone : ρ i = none) (b : Bool) :
    minLeafSize (restrictEval f (Function.update ρ i (some b))) ≤
      minLeafSize (restrictEval f ρ) := by
  rw [minLeafSize_congr (restrictEval_update_some f ρ i hnone b)]
  exact minLeafSize_update_le (restrictEval f ρ) i b

/-- Single-coordinate probability weight under `R_p`: `p` for `none`, `(1 - p) / 2` for `some b`. -/
noncomputable def coordWeight (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

/-- Product probability weight of a restriction `ρ : Restriction n` under `R_p`. -/
noncomputable def restrWeight {n : Nat} (p : ℝ) (ρ : Restriction n) : ℝ :=
  ∏ i : Fin n, coordWeight p (ρ i)

/-- Single-coordinate weights sum to `1`. -/
theorem sum_coordWeight (p : ℝ) : (∑ o : Option Bool, coordWeight p o) = 1 := by
  have h : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by decide
  rw [h]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
    Option.some.injEq, Bool.false_eq_true, or_self, not_false_eq_true, Finset.sum_singleton,
    coordWeight]
  ring

/-- `coordWeight p o ≥ 0` for `p ∈ [0, 1]`. -/
theorem coordWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (o : Option Bool) :
    0 ≤ coordWeight p o := by
  cases o <;> simp only [coordWeight] <;> linarith

/-- `restrWeight p ρ ≥ 0` for `p ∈ [0, 1]`. -/
theorem restrWeight_nonneg {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Restriction n) :
    0 ≤ restrWeight p ρ :=
  Finset.prod_nonneg (fun i _ => coordWeight_nonneg hp0 hp1 (ρ i))

/-- `restrWeight p ρ > 0` for `p ∈ (0, 1)`. -/
theorem restrWeight_pos {n : Nat} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : Restriction n) :
    0 < restrWeight p ρ := by
  apply Finset.prod_pos
  intro i _
  cases ρ i <;> simp only [coordWeight] <;> linarith

/-- Total `R_p` probability mass over all restrictions is `1`. -/
theorem sum_restrWeight {n : Nat} (p : ℝ) :
    (∑ ρ : Restriction n, restrWeight p ρ) = 1 := by
  unfold restrWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (o : Option Bool) => coordWeight p o)]
  simp only [sum_coordWeight, Finset.prod_const_one]

/-- Expected value of a real-valued random variable `X` under `ρ ~ R_p`. -/
noncomputable def restrExpect {n : Nat} (p : ℝ) (X : Restriction n → ℝ) : ℝ :=
  ∑ ρ : Restriction n, restrWeight p ρ * X ρ

/-- Probability of a decidable event `E` under `ρ ~ R_p`. -/
noncomputable def restrProb {n : Nat} (p : ℝ) (E : Restriction n → Prop) [DecidablePred E] : ℝ :=
  ∑ ρ : Restriction n, if E ρ then restrWeight p ρ else 0

/-- Expectation is monotone under pointwise inequalities. -/
theorem restrExpect_mono {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X Y : Restriction n → ℝ} (h : ∀ ρ, X ρ ≤ Y ρ) :
    restrExpect p X ≤ restrExpect p Y := by
  apply Finset.sum_le_sum
  intro ρ _
  exact mul_le_mul_of_nonneg_left (h ρ) (restrWeight_nonneg hp0 hp1 ρ)

/-- Expectation of a constant `c` equals `c`. -/
theorem restrExpect_const {n : Nat} (p c : ℝ) :
    restrExpect p (fun _ : Restriction n => c) = c := by
  simp only [restrExpect, ← Finset.sum_mul, sum_restrWeight, one_mul]

/-- Linearity of `restrExpect` under addition. -/
theorem restrExpect_add {n : Nat} (p : ℝ) (X Y : Restriction n → ℝ) :
    restrExpect p (fun ρ => X ρ + Y ρ) = restrExpect p X + restrExpect p Y := by
  simp only [restrExpect, mul_add, Finset.sum_add_distrib]

/-- Linearity of `restrExpect` under scalar multiplication. -/
theorem restrExpect_const_mul {n : Nat} (p c : ℝ) (X : Restriction n → ℝ) :
    restrExpect p (fun ρ => c * X ρ) = c * restrExpect p X := by
  simp only [restrExpect, Finset.mul_sum]
  congr 1; funext ρ; ring

/-- Markov's lower bound: if `X ρ ≥ c` whenever `E ρ` and `X ≥ 0`, then
`c * restrProb p E ≤ restrExpect p X`. -/
theorem mul_restrProb_le_restrExpect {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E : Restriction n → Prop} [DecidablePred E] {X : Restriction n → ℝ} {c : ℝ}
    (hX0 : ∀ ρ, 0 ≤ X ρ) (hE : ∀ ρ, E ρ → c ≤ X ρ) :
    c * restrProb p E ≤ restrExpect p X := by
  simp only [restrProb, restrExpect, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ _
  have hw := restrWeight_nonneg hp0 hp1 ρ
  by_cases h : E ρ
  · simp only [h, ↓reduceIte]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hE ρ h) hw
  · simp only [h, ↓reduceIte, mul_zero]
    exact mul_nonneg hw (hX0 ρ)

/-- Weight-shift identity when flipping a free (`none`) coordinate `i` to `some b`:
`restrWeight p ρ * ((1 - p) / 2) = p * restrWeight p (Function.update ρ i (some b))`. -/
theorem restrWeight_update_some_of_none {n : Nat} (p : ℝ) (ρ : Restriction n) (i : Fin n)
    (hnone : ρ i = none) (b : Bool) :
    restrWeight p ρ * ((1 - p) / 2) = p * restrWeight p (Function.update ρ i (some b)) := by
  unfold restrWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hprod : ∏ j ∈ Finset.univ.erase i, coordWeight p (Function.update ρ i (some b) j) =
      ∏ j ∈ Finset.univ.erase i, coordWeight p (ρ j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod, hnone, Function.update_self]
  simp only [coordWeight]
  ring

/-- Set of alive (`none`) coordinates of a restriction `ρ`. -/
def aliveSet {n : Nat} (ρ : Restriction n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ρ i = none)

/-- Number of alive (`none`) coordinates of `ρ`. -/
def aliveCount {n : Nat} (ρ : Restriction n) : Nat :=
  (aliveSet ρ).card

/-- Exact binomial weight formula: `restrWeight p ρ = p^k * ((1 - p)/2)^(n - k)` where
`k = aliveCount ρ`. -/
theorem restrWeight_eq_pow {n : Nat} (p : ℝ) (ρ : Restriction n) :
    restrWeight p ρ = p ^ (aliveCount ρ) * ((1 - p) / 2) ^ (n - aliveCount ρ) := by
  unfold restrWeight aliveCount aliveSet
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => ρ i = none)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ρ i = none), coordWeight p (ρ i) =
      p ^ (Finset.univ.filter (fun i : Fin n => ρ i = none)).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]; rfl
  have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ρ i = none), coordWeight p (ρ i) =
      ((1 - p) / 2) ^ (n - (Finset.univ.filter (fun i : Fin n => ρ i = none)).card) := by
    have hcard : (Finset.univ.filter (fun i : Fin n => ¬ρ i = none)).card =
        n - (Finset.univ.filter (fun i : Fin n => ρ i = none)).card := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => ρ i = none))
          (Finset.univ.filter (fun i : Fin n => ¬ρ i = none)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hunion : Finset.univ.filter (fun i : Fin n => ρ i = none) ∪
          Finset.univ.filter (fun i : Fin n => ¬ρ i = none) = Finset.univ := by
        ext i; simp [em]
      have htot : (Finset.univ.filter (fun i : Fin n => ρ i = none)).card +
          (Finset.univ.filter (fun i : Fin n => ¬ρ i = none)).card = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    rw [← hcard, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    have hne : ρ i ≠ none := (Finset.mem_filter.mp hi).2
    cases h : ρ i with
    | none => exact absurd h hne
    | some _ => rfl
  rw [h1, h2]

/-- Expected number of alive coordinates under `R_p` is `n * p`. -/
theorem restrExpect_aliveCount {n : Nat} (p : ℝ) :
    restrExpect p (fun ρ : Restriction n => (aliveCount ρ : ℝ)) = (n : ℝ) * p := by
  have hcoord : ∀ i : Fin n,
      (∑ ρ : Restriction n, restrWeight p ρ * (if ρ i = none then (1 : ℝ) else 0)) = p := by
    intro i
    let g : Fin n → Option Bool → ℝ := fun j o =>
      if j = i then (if o = none then p else 0) else coordWeight p o
    have hfn : ∀ ρ : Restriction n,
        restrWeight p ρ * (if ρ i = none then (1 : ℝ) else 0) = ∏ j : Fin n, g j (ρ j) := by
      intro ρ
      unfold restrWeight
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest : ∏ j ∈ Finset.univ.erase i, g j (ρ j) =
          ∏ j ∈ Finset.univ.erase i, coordWeight p (ρ j) := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [g, Finset.ne_of_mem_erase hj]
      rw [hrest]
      simp only [g, ↓reduceIte]
      cases h : ρ i <;> simp [coordWeight]
    simp_rw [hfn]
    rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, ∑ o : Option Bool, g j o = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp only [g, Finset.ne_of_mem_erase hj, ↓reduceIte]
      exact sum_coordWeight p
    rw [hrest, mul_one]
    have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by decide
    simp only [g, ↓reduceIte, huniv, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      reduceCtorEq, Option.some.injEq, Bool.false_eq_true, or_self, not_false_eq_true,
      Finset.sum_singleton, add_zero]
  have hexp : ∀ ρ : Restriction n,
      (aliveCount ρ : ℝ) = ∑ i : Fin n, (if ρ i = none then (1 : ℝ) else 0) := by
    intro ρ
    simp [aliveCount, aliveSet]
  simp only [restrExpect, hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Expected square of alive count under `R_p` equals `n * p + n * (n - 1) * p^2`
(equivalently `n^2 * p^2 + n * p * (1 - p)`). -/
theorem restrExpect_aliveCount_sq {n : Nat} (p : ℝ) :
    restrExpect p (fun ρ : Restriction n => ((aliveCount ρ : ℝ) ^ 2)) =
      (n : ℝ) ^ 2 * p ^ 2 + (n : ℝ) * p * (1 - p) := by
  have hpair : ∀ i j : Fin n, i ≠ j →
      (∑ ρ : Restriction n, restrWeight p ρ *
        ((if ρ i = none then (1 : ℝ) else 0) * (if ρ j = none then (1 : ℝ) else 0))) = p ^ 2 := by
    intro i j hij
    let g : Fin n → Option Bool → ℝ := fun k o =>
      if k = i ∨ k = j then (if o = none then p else 0) else coordWeight p o
    have hfn : ∀ ρ : Restriction n,
        restrWeight p ρ * ((if ρ i = none then (1 : ℝ) else 0) *
          (if ρ j = none then (1 : ℝ) else 0)) = ∏ k : Fin n, g k (ρ k) := by
      intro ρ
      unfold restrWeight
      have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ hji,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ hji]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, g k (ρ k) =
          ∏ k ∈ (Finset.univ.erase i).erase j, coordWeight p (ρ k) := by
        apply Finset.prod_congr rfl
        intro k hk
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [g, hki, hkj]
      rw [hrest]
      simp only [g, true_or, or_true, ↓reduceIte]
      cases hi : ρ i <;> cases hj : ρ j <;> simp [coordWeight]
    simp_rw [hfn]
    rw [← Fintype.prod_sum g]
    have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hji]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∑ o : Option Bool, g k o = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      simp only [g, hki, hkj, or_self, ↓reduceIte]
      exact sum_coordWeight p
    have hsingle : ∀ k : Fin n, (k = i ∨ k = j) → (∑ o : Option Bool, g k o) = p := by
      intro k hk
      have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by decide
      simp only [g, hk, ↓reduceIte, huniv, Finset.sum_insert, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, Option.some.injEq, Bool.false_eq_true, or_self,
        not_false_eq_true, Finset.sum_singleton, add_zero]
    rw [hrest, mul_one, hsingle i (Or.inl rfl), hsingle j (Or.inr rfl), sq]
  have hdiag : ∀ i : Fin n,
      (∑ ρ : Restriction n, restrWeight p ρ *
        ((if ρ i = none then (1 : ℝ) else 0) * (if ρ i = none then (1 : ℝ) else 0))) = p := by
    intro i
    have h1 : ∀ ρ : Restriction n,
        (if ρ i = none then (1 : ℝ) else 0) * (if ρ i = none then (1 : ℝ) else 0) =
          (if ρ i = none then (1 : ℝ) else 0) := by
      intro ρ; split_ifs <;> ring
    simp_rw [h1]
    let g : Fin n → Option Bool → ℝ := fun k o =>
      if k = i then (if o = none then p else 0) else coordWeight p o
    have hfn : ∀ ρ : Restriction n,
        restrWeight p ρ * (if ρ i = none then (1 : ℝ) else 0) = ∏ k : Fin n, g k (ρ k) := by
      intro ρ
      unfold restrWeight
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest : ∏ k ∈ Finset.univ.erase i, g k (ρ k) =
          ∏ k ∈ Finset.univ.erase i, coordWeight p (ρ k) := by
        apply Finset.prod_congr rfl
        intro k hk; simp [g, Finset.ne_of_mem_erase hk]
      rw [hrest]; simp only [g, ↓reduceIte]; cases ρ i <;> simp [coordWeight]
    simp_rw [hfn]
    rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : ∏ k ∈ Finset.univ.erase i, ∑ o : Option Bool, g k o = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      simp only [g, Finset.ne_of_mem_erase hk, ↓reduceIte]
      exact sum_coordWeight p
    rw [hrest, mul_one]
    have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by decide
    simp only [g, ↓reduceIte, huniv, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      reduceCtorEq, Option.some.injEq, Bool.false_eq_true, or_self, not_false_eq_true,
      Finset.sum_singleton, add_zero]
  have hsq : ∀ ρ : Restriction n,
      (aliveCount ρ : ℝ) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (if ρ i = none then (1 : ℝ) else 0) * (if ρ j = none then (1 : ℝ) else 0) := by
    intro ρ
    have hc : (aliveCount ρ : ℝ) = ∑ i : Fin n, (if ρ i = none then (1 : ℝ) else 0) := by
      simp [aliveCount, aliveSet]
    rw [hc, sq, Finset.sum_mul_sum]
  simp only [restrExpect, hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      (∑ ρ : Restriction n, ∑ j : Fin n, restrWeight p ρ *
        ((if ρ i = none then (1 : ℝ) else 0) * (if ρ j = none then (1 : ℝ) else 0))) =
      p + ((n : ℝ) - 1) * p ^ 2 := by
    intro i
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
    have hoth : ∑ j ∈ Finset.univ.erase i,
        (∑ ρ : Restriction n, restrWeight p ρ *
          ((if ρ i = none then (1 : ℝ) else 0) * (if ρ j = none then (1 : ℝ) else 0))) =
        ((Finset.univ.erase i).card : ℝ) * p ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro j hj
      exact hpair i j (Finset.ne_of_mem_erase hj).symm
    rw [hoth]
    have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcard]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## Section 3: Subbotovskaya (1961) Baseline `Γ ≥ 3/2` Shrinkage Lemma -/

/-- A formula satisfies `NoSiblingVar` if whenever one child of an `and`/`or` gate is a literal
on variable `i`, variable `i` does not occur anywhere in its sibling subtree. -/
def DMFormula.NoSiblingVar {n : Nat} : DMFormula n → Prop
  | .const _ => True
  | .lit _ _ => True
  | .and a b =>
      a.NoSiblingVar ∧ b.NoSiblingVar ∧
      (∀ i pos, a = .lit i pos → b.varOcc i = 0) ∧
      (∀ i pos, b = .lit i pos → a.varOcc i = 0)
  | .or a b =>
      a.NoSiblingVar ∧ b.NoSiblingVar ∧
      (∀ i pos, a = .lit i pos → b.varOcc i = 0) ∧
      (∀ i pos, b = .lit i pos → a.varOcc i = 0)

/-- Replacing any subformula of a De Morgan formula preserves minimality: every minimal
De Morgan formula satisfies `NoSiblingVar`. -/
theorem minimal_no_sibling_var {n : Nat} (φ : DMFormula n)
    (hmin : ∀ ψ : DMFormula n, (∀ x, ψ.eval x = φ.eval x) → φ.leafSize ≤ ψ.leafSize) :
    φ.NoSiblingVar := by
  induction φ with
  | const _ => trivial
  | lit _ _ => trivial
  | and a b iha ihb =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply iha
        intro a' ha'
        have h := hmin (.and a' b) (fun x => by simp [DMFormula.eval, ha'])
        simp only [DMFormula.leafSize] at h; omega
      · apply ihb
        intro b' hb'
        have h := hmin (.and a b') (fun x => by simp [DMFormula.eval, hb'])
        simp only [DMFormula.leafSize] at h; omega
      · rintro i pos rfl
        by_contra hne
        have hpos : 1 ≤ b.varOcc i := Nat.pos_of_ne_zero hne
        let ψ : DMFormula n := .and (.lit i pos) (b.substConst i pos)
        have heval : ∀ x, ψ.eval x = (DMFormula.and (.lit i pos) b).eval x := by
          intro x
          simp only [ψ, DMFormula.eval, DMFormula.eval_substConst]
          cases pos
          · cases hx : x i
            · have hupd : Function.update x i false = x := Function.update_eq_self_iff.mpr hx.symm
              simp [hupd]
            · simp
          · cases hx : x i
            · simp
            · have hupd : Function.update x i true = x := Function.update_eq_self_iff.mpr hx.symm
              simp [hupd]
        have hle := hmin ψ heval
        have hdrop := b.leafSize_substConst_add_varOcc i pos
        simp only [ψ, DMFormula.leafSize] at hle
        omega
      · rintro i pos rfl
        by_contra hne
        have hpos : 1 ≤ a.varOcc i := Nat.pos_of_ne_zero hne
        let ψ : DMFormula n := .and (a.substConst i pos) (.lit i pos)
        have heval : ∀ x, ψ.eval x = (DMFormula.and a (.lit i pos)).eval x := by
          intro x
          simp only [ψ, DMFormula.eval, DMFormula.eval_substConst]
          cases pos
          · cases hx : x i
            · have hupd : Function.update x i false = x := Function.update_eq_self_iff.mpr hx.symm
              simp [hupd]
            · simp
          · cases hx : x i
            · simp
            · have hupd : Function.update x i true = x := Function.update_eq_self_iff.mpr hx.symm
              simp [hupd]
        have hle := hmin ψ heval
        have hdrop := a.leafSize_substConst_add_varOcc i pos
        simp only [ψ, DMFormula.leafSize] at hle
        omega
  | or a b iha ihb =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply iha
        intro a' ha'
        have h := hmin (.or a' b) (fun x => by simp [DMFormula.eval, ha'])
        simp only [DMFormula.leafSize] at h; omega
      · apply ihb
        intro b' hb'
        have h := hmin (.or a b') (fun x => by simp [DMFormula.eval, hb'])
        simp only [DMFormula.leafSize] at h; omega
      · rintro i pos rfl
        by_contra hne
        have hpos : 1 ≤ b.varOcc i := Nat.pos_of_ne_zero hne
        let ψ : DMFormula n := .or (.lit i pos) (b.substConst i (!pos))
        have heval : ∀ x, ψ.eval x = (DMFormula.or (.lit i pos) b).eval x := by
          intro x
          simp only [ψ, DMFormula.eval, DMFormula.eval_substConst]
          cases pos
          · cases hx : x i
            · simp
            · have hupd : Function.update x i true = x := Function.update_eq_self_iff.mpr hx.symm
              simp [hupd]
          · cases hx : x i
            · have hupd : Function.update x i false = x := Function.update_eq_self_iff.mpr hx.symm
              simp [hupd]
            · simp
        have hle := hmin ψ heval
        have hdrop := b.leafSize_substConst_add_varOcc i (!pos)
        simp only [ψ, DMFormula.leafSize] at hle
        omega
      · rintro i pos rfl
        by_contra hne
        have hpos : 1 ≤ a.varOcc i := Nat.pos_of_ne_zero hne
        let ψ : DMFormula n := .or (a.substConst i (!pos)) (.lit i pos)
        have heval : ∀ x, ψ.eval x = (DMFormula.or a (.lit i pos)).eval x := by
          intro x
          simp only [ψ, DMFormula.eval, DMFormula.eval_substConst]
          cases pos
          · cases hx : x i
            · simp
            · have hupd : Function.update x i true = x := Function.update_eq_self_iff.mpr hx.symm
              simp [hupd]
          · cases hx : x i
            · have hupd : Function.update x i false = x := Function.update_eq_self_iff.mpr hx.symm
              simp [hupd]
            · simp
        have hle := hmin ψ heval
        have hdrop := a.leafSize_substConst_add_varOcc i (!pos)
        simp only [ψ, DMFormula.leafSize] at hle
        omega

private theorem substConst_and_leafSize_le {n : Nat} (a b : DMFormula n) (i : Fin n) (val : Bool) :
    ((DMFormula.and a b).substConst i val).leafSize ≤
      (a.substConst i val).leafSize + (b.substConst i val).leafSize :=
  DMFormula.leafSize_mkAnd_le _ _

private theorem substConst_or_leafSize_le {n : Nat} (a b : DMFormula n) (i : Fin n) (val : Bool) :
    ((DMFormula.or a b).substConst i val).leafSize ≤
      (a.substConst i val).leafSize + (b.substConst i val).leafSize :=
  DMFormula.leafSize_mkOr_le _ _

/-- **Subbotovskaya's Per-Variable Drop Inequality:** For any constant-free De Morgan formula `φ`
with `L(φ) ≥ 2` and `NoSiblingVar`, fixing variable `i` to `false` vs. `true` satisfies
`L(φ|_{i=0}) + L(φ|_{i=1}) + 3 · varOcc(φ, i) ≤ 2 · L(φ)`. -/
theorem subbotovskaya_per_var_drop {n : Nat} (φ : DMFormula n) (hcf : φ.ConstFree)
    (hnsv : φ.NoSiblingVar) (h2 : 2 ≤ φ.leafSize) (i : Fin n) :
    (φ.substConst i false).leafSize + (φ.substConst i true).leafSize + 3 * φ.varOcc i ≤
      2 * φ.leafSize := by
  induction φ with
  | const _ => exact False.elim hcf
  | lit _ _ => simp [DMFormula.leafSize] at h2
  | and a b iha ihb =>
      have ha1 := DMFormula.one_le_leafSize_of_constFree hcf.1
      have hb1 := DMFormula.one_le_leafSize_of_constFree hcf.2
      by_cases ha2 : 2 ≤ a.leafSize
      · by_cases hb2 : 2 ≤ b.leafSize
        · have hA := iha hcf.1 hnsv.1 ha2
          have hB := ihb hcf.2 hnsv.2.1 hb2
          have hf := substConst_and_leafSize_le a b i false
          have ht := substConst_and_leafSize_le a b i true
          simp only [DMFormula.varOcc, DMFormula.leafSize]; omega
        · cases b with
          | const _ => exact False.elim hcf.2
          | and _ _ =>
              have := DMFormula.one_le_leafSize_of_constFree hcf.2.1
              have := DMFormula.one_le_leafSize_of_constFree hcf.2.2
              simp only [DMFormula.leafSize] at hb2; omega
          | or _ _ =>
              have := DMFormula.one_le_leafSize_of_constFree hcf.2.1
              have := DMFormula.one_le_leafSize_of_constFree hcf.2.2
              simp only [DMFormula.leafSize] at hb2; omega
          | lit j pos =>
              have hnoA : a.varOcc j = 0 := hnsv.2.2.2 j pos rfl
              by_cases hij : j = i
              · subst hij
                have hocc : (DMFormula.and a (.lit j pos)).varOcc j = 1 := by
                  simp [DMFormula.varOcc, hnoA]
                have hf := a.leafSize_substConst_add_varOcc j false
                have ht := a.leafSize_substConst_add_varOcc j true
                have hsum : ((DMFormula.and a (.lit j pos)).substConst j false).leafSize +
                    ((DMFormula.and a (.lit j pos)).substConst j true).leafSize ≤ a.leafSize := by
                  cases pos
                  · have h1 : ((a.substConst j false).mkAnd (.const true)).leafSize ≤
                        (a.substConst j false).leafSize := by
                      simpa [DMFormula.leafSize] using DMFormula.leafSize_mkAnd_le (a.substConst j false) (.const true)
                    simp only [DMFormula.substConst, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
                      Bool.not_true, DMFormula.mkAnd_const_false_right, DMFormula.leafSize]
                    omega
                  · have h1 : ((a.substConst j true).mkAnd (.const true)).leafSize ≤
                        (a.substConst j true).leafSize := by
                      simpa [DMFormula.leafSize] using DMFormula.leafSize_mkAnd_le (a.substConst j true) (.const true)
                    simp only [DMFormula.substConst, ↓reduceIte,
                      DMFormula.mkAnd_const_false_right, DMFormula.leafSize]
                    omega
                simp only [DMFormula.leafSize] at hsum ⊢
                rw [hocc]; omega
              · have hA := iha hcf.1 hnsv.1 ha2
                have hf := substConst_and_leafSize_le a (.lit j pos) i false
                have ht := substConst_and_leafSize_le a (.lit j pos) i true
                have hbf : ((DMFormula.lit j pos).substConst i false).leafSize = 1 := by
                  simp [DMFormula.substConst, hij, DMFormula.leafSize]
                have hbt : ((DMFormula.lit j pos).substConst i true).leafSize = 1 := by
                  simp [DMFormula.substConst, hij, DMFormula.leafSize]
                simp only [DMFormula.varOcc, hij, ↓reduceIte, DMFormula.leafSize] at hf ht ⊢
                omega
      · cases a with
        | const _ => exact False.elim hcf.1
        | and _ _ =>
            have := DMFormula.one_le_leafSize_of_constFree hcf.1.1
            have := DMFormula.one_le_leafSize_of_constFree hcf.1.2
            simp only [DMFormula.leafSize] at ha2; omega
        | or _ _ =>
            have := DMFormula.one_le_leafSize_of_constFree hcf.1.1
            have := DMFormula.one_le_leafSize_of_constFree hcf.1.2
            simp only [DMFormula.leafSize] at ha2; omega
        | lit j pos =>
            have hnoB : b.varOcc j = 0 := hnsv.2.2.1 j pos rfl
            by_cases hij : j = i
            · subst hij
              have hocc : (DMFormula.and (.lit j pos) b).varOcc j = 1 := by
                simp [DMFormula.varOcc, hnoB]
              have hf := b.leafSize_substConst_add_varOcc j false
              have ht := b.leafSize_substConst_add_varOcc j true
              have hsum : ((DMFormula.and (.lit j pos) b).substConst j false).leafSize +
                  ((DMFormula.and (.lit j pos) b).substConst j true).leafSize ≤ b.leafSize := by
                cases pos
                · have h1 : ((DMFormula.const true).mkAnd (b.substConst j false)).leafSize ≤
                      (b.substConst j false).leafSize := by
                    simpa [DMFormula.leafSize] using DMFormula.leafSize_mkAnd_le (.const true) (b.substConst j false)
                  simp only [DMFormula.substConst, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
                    Bool.not_true, DMFormula.mkAnd_const_false_left, DMFormula.leafSize]
                  omega
                · have h1 : ((DMFormula.const true).mkAnd (b.substConst j true)).leafSize ≤
                      (b.substConst j true).leafSize := by
                    simpa [DMFormula.leafSize] using DMFormula.leafSize_mkAnd_le (.const true) (b.substConst j true)
                  simp only [DMFormula.substConst, ↓reduceIte,
                    DMFormula.mkAnd_const_false_left, DMFormula.leafSize]
                  omega
              simp only [DMFormula.leafSize] at hsum ⊢
              rw [hocc]; omega
            · by_cases hb2 : 2 ≤ b.leafSize
              · have hB := ihb hcf.2 hnsv.2.1 hb2
                have hf := substConst_and_leafSize_le (.lit j pos) b i false
                have ht := substConst_and_leafSize_le (.lit j pos) b i true
                have haf : ((DMFormula.lit j pos).substConst i false).leafSize = 1 := by
                  simp [DMFormula.substConst, hij, DMFormula.leafSize]
                have hat : ((DMFormula.lit j pos).substConst i true).leafSize = 1 := by
                  simp [DMFormula.substConst, hij, DMFormula.leafSize]
                simp only [DMFormula.varOcc, hij, ↓reduceIte, DMFormula.leafSize] at hf ht ⊢
                omega
              · cases b with
                | const _ => exact False.elim hcf.2
                | and _ _ =>
                    have := DMFormula.one_le_leafSize_of_constFree hcf.2.1
                    have := DMFormula.one_le_leafSize_of_constFree hcf.2.2
                    simp only [DMFormula.leafSize] at hb2; omega
                | or _ _ =>
                    have := DMFormula.one_le_leafSize_of_constFree hcf.2.1
                    have := DMFormula.one_le_leafSize_of_constFree hcf.2.2
                    simp only [DMFormula.leafSize] at hb2; omega
                | lit k pos' =>
                    by_cases hik : k = i
                    · subst hik
                      cases pos' <;>
                        simp [DMFormula.substConst, hij, DMFormula.varOcc, DMFormula.mkAnd,
                          DMFormula.leafSize]
                    · simp [DMFormula.substConst, hij, hik, DMFormula.varOcc, DMFormula.mkAnd,
                        DMFormula.leafSize]
  | or a b iha ihb =>
      have ha1 := DMFormula.one_le_leafSize_of_constFree hcf.1
      have hb1 := DMFormula.one_le_leafSize_of_constFree hcf.2
      by_cases ha2 : 2 ≤ a.leafSize
      · by_cases hb2 : 2 ≤ b.leafSize
        · have hA := iha hcf.1 hnsv.1 ha2
          have hB := ihb hcf.2 hnsv.2.1 hb2
          have hf := substConst_or_leafSize_le a b i false
          have ht := substConst_or_leafSize_le a b i true
          simp only [DMFormula.varOcc, DMFormula.leafSize]; omega
        · cases b with
          | const _ => exact False.elim hcf.2
          | and _ _ =>
              have := DMFormula.one_le_leafSize_of_constFree hcf.2.1
              have := DMFormula.one_le_leafSize_of_constFree hcf.2.2
              simp only [DMFormula.leafSize] at hb2; omega
          | or _ _ =>
              have := DMFormula.one_le_leafSize_of_constFree hcf.2.1
              have := DMFormula.one_le_leafSize_of_constFree hcf.2.2
              simp only [DMFormula.leafSize] at hb2; omega
          | lit j pos =>
              have hnoA : a.varOcc j = 0 := hnsv.2.2.2 j pos rfl
              by_cases hij : j = i
              · subst hij
                have hocc : (DMFormula.or a (.lit j pos)).varOcc j = 1 := by
                  simp [DMFormula.varOcc, hnoA]
                have hf := a.leafSize_substConst_add_varOcc j false
                have ht := a.leafSize_substConst_add_varOcc j true
                have hsum : ((DMFormula.or a (.lit j pos)).substConst j false).leafSize +
                    ((DMFormula.or a (.lit j pos)).substConst j true).leafSize ≤ a.leafSize := by
                  cases pos
                  · have h1 : ((a.substConst j true).mkOr (.const false)).leafSize ≤
                        (a.substConst j true).leafSize := by
                      simpa [DMFormula.leafSize] using DMFormula.leafSize_mkOr_le (a.substConst j true) (.const false)
                    simp only [DMFormula.substConst, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
                      Bool.not_true, DMFormula.mkOr_const_true_right, DMFormula.leafSize]
                    omega
                  · have h1 : ((a.substConst j false).mkOr (.const false)).leafSize ≤
                        (a.substConst j false).leafSize := by
                      simpa [DMFormula.leafSize] using DMFormula.leafSize_mkOr_le (a.substConst j false) (.const false)
                    simp only [DMFormula.substConst, ↓reduceIte,
                      DMFormula.mkOr_const_true_right, DMFormula.leafSize]
                    omega
                simp only [DMFormula.leafSize] at hsum ⊢
                rw [hocc]; omega
              · have hA := iha hcf.1 hnsv.1 ha2
                have hf := substConst_or_leafSize_le a (.lit j pos) i false
                have ht := substConst_or_leafSize_le a (.lit j pos) i true
                have hbf : ((DMFormula.lit j pos).substConst i false).leafSize = 1 := by
                  simp [DMFormula.substConst, hij, DMFormula.leafSize]
                have hbt : ((DMFormula.lit j pos).substConst i true).leafSize = 1 := by
                  simp [DMFormula.substConst, hij, DMFormula.leafSize]
                simp only [DMFormula.varOcc, hij, ↓reduceIte, DMFormula.leafSize] at hf ht ⊢
                omega
      · cases a with
        | const _ => exact False.elim hcf.1
        | and _ _ =>
            have := DMFormula.one_le_leafSize_of_constFree hcf.1.1
            have := DMFormula.one_le_leafSize_of_constFree hcf.1.2
            simp only [DMFormula.leafSize] at ha2; omega
        | or _ _ =>
            have := DMFormula.one_le_leafSize_of_constFree hcf.1.1
            have := DMFormula.one_le_leafSize_of_constFree hcf.1.2
            simp only [DMFormula.leafSize] at ha2; omega
        | lit j pos =>
            have hnoB : b.varOcc j = 0 := hnsv.2.2.1 j pos rfl
            by_cases hij : j = i
            · subst hij
              have hocc : (DMFormula.or (.lit j pos) b).varOcc j = 1 := by
                simp [DMFormula.varOcc, hnoB]
              have hf := b.leafSize_substConst_add_varOcc j false
              have ht := b.leafSize_substConst_add_varOcc j true
              have hsum : ((DMFormula.or (.lit j pos) b).substConst j false).leafSize +
                  ((DMFormula.or (.lit j pos) b).substConst j true).leafSize ≤ b.leafSize := by
                cases pos
                · have h1 : ((DMFormula.const false).mkOr (b.substConst j true)).leafSize ≤
                      (b.substConst j true).leafSize := by
                    simpa [DMFormula.leafSize] using DMFormula.leafSize_mkOr_le (.const false) (b.substConst j true)
                  simp only [DMFormula.substConst, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
                    Bool.not_true, DMFormula.mkOr_const_true_left, DMFormula.leafSize]
                  omega
                · have h1 : ((DMFormula.const false).mkOr (b.substConst j false)).leafSize ≤
                      (b.substConst j false).leafSize := by
                    simpa [DMFormula.leafSize] using DMFormula.leafSize_mkOr_le (.const false) (b.substConst j false)
                  simp only [DMFormula.substConst, ↓reduceIte,
                    DMFormula.mkOr_const_true_left, DMFormula.leafSize]
                  omega
              simp only [DMFormula.leafSize] at hsum ⊢
              rw [hocc]; omega
            · by_cases hb2 : 2 ≤ b.leafSize
              · have hB := ihb hcf.2 hnsv.2.1 hb2
                have hf := substConst_or_leafSize_le (.lit j pos) b i false
                have ht := substConst_or_leafSize_le (.lit j pos) b i true
                have haf : ((DMFormula.lit j pos).substConst i false).leafSize = 1 := by
                  simp [DMFormula.substConst, hij, DMFormula.leafSize]
                have hat : ((DMFormula.lit j pos).substConst i true).leafSize = 1 := by
                  simp [DMFormula.substConst, hij, DMFormula.leafSize]
                simp only [DMFormula.varOcc, hij, ↓reduceIte, DMFormula.leafSize] at hf ht ⊢
                omega
              · cases b with
                | const _ => exact False.elim hcf.2
                | and _ _ =>
                    have := DMFormula.one_le_leafSize_of_constFree hcf.2.1
                    have := DMFormula.one_le_leafSize_of_constFree hcf.2.2
                    simp only [DMFormula.leafSize] at hb2; omega
                | or _ _ =>
                    have := DMFormula.one_le_leafSize_of_constFree hcf.2.1
                    have := DMFormula.one_le_leafSize_of_constFree hcf.2.2
                    simp only [DMFormula.leafSize] at hb2; omega
                | lit k pos' =>
                    by_cases hik : k = i
                    · subst hik
                      cases pos' <;>
                        simp [DMFormula.substConst, hij, DMFormula.varOcc, DMFormula.mkOr,
                          DMFormula.leafSize]
                    · simp [DMFormula.substConst, hij, hik, DMFormula.varOcc, DMFormula.mkOr,
                        DMFormula.leafSize]

/-- **Subbotovskaya's Single-Variable Sum Bound:** For any Boolean function `f` with
`minLeafSize f ≥ 2`, summing `minLeafSize` over all `2n` single-variable restrictions
drops total leaf size by at least `3 * minLeafSize f`. -/
theorem subbotovskaya_single_var_sum {n : Nat} (f : (Fin n → Bool) → Bool)
    (h2 : 2 ≤ minLeafSize f) :
    (∑ i : Fin n,
      (minLeafSize (fun x => f (Function.update x i false)) +
       minLeafSize (fun x => f (Function.update x i true)))) + 3 * minLeafSize f ≤
      2 * n * minLeafSize f := by
  obtain ⟨φ, hφ, hsz, hc⟩ := exists_minimal_dmFormula f
  have hcf : φ.ConstFree := by
    rcases hc with ⟨b, rfl⟩ | hcf
    · simp [DMFormula.leafSize] at hsz; omega
    · exact hcf
  have hnsv : φ.NoSiblingVar := minimal_no_sibling_var φ (fun ψ hψ => by
    rw [hsz]; exact minLeafSize_le_leafSize (fun x => by rw [hψ, hφ]))
  have hsum_drop :
      (∑ i : Fin n, ((φ.substConst i false).leafSize + (φ.substConst i true).leafSize)) +
        3 * φ.leafSize ≤ 2 * n * φ.leafSize := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ =>
      subbotovskaya_per_var_drop φ hcf hnsv (by omega) i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, DMFormula.sum_varOcc,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    linarith
  have hle_sum :
      (∑ i : Fin n, (minLeafSize (fun x => f (Function.update x i false)) +
        minLeafSize (fun x => f (Function.update x i true)))) ≤
      ∑ i : Fin n, ((φ.substConst i false).leafSize + (φ.substConst i true).leafSize) := by
    apply Finset.sum_le_sum
    intro i _
    exact Nat.add_le_add
      (minLeafSize_le_leafSize (fun x => by simp [hφ]))
      (minLeafSize_le_leafSize (fun x => by simp [hφ]))
  rw [← hsz]
  omega

/-- Set of restrictions with exactly `k` alive (`none`) coordinates. -/
def restrOfAlive (n k : Nat) : Finset (Restriction n) :=
  Finset.univ.filter (fun ρ : Restriction n => aliveCount ρ = k)

/-- Count of restrictions on `n` variables with exactly `k` alive coordinates: `C(n, k) · 2^(n - k)`. -/
theorem card_restrOfAlive (n k : Nat) :
    (restrOfAlive n k).card = Nat.choose n k * 2 ^ (n - k) := by
  -- Bijection between `restrOfAlive n k` and pairs `(S : Finset (Fin n) with card k, (Sᶜ → Bool))`
  let f : Restriction n → Σ (S : Finset (Fin n)), (Fin n → Bool) :=
    fun ρ => ⟨aliveSet ρ, fun i => (ρ i).getD false⟩
  -- Compute via fiber sum over `S` of card `k`
  have hpart : restrOfAlive n k =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion
        (fun S => Finset.univ.filter (fun ρ : Restriction n => aliveSet ρ = S)) := by
    ext ρ
    simp only [restrOfAlive, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro h; exact ⟨aliveSet ρ, h, rfl⟩
    · rintro ⟨S, hS, rfl⟩; exact hS
  rw [hpart, Finset.card_biUnion]
  · have hfib : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter (fun ρ : Restriction n => aliveSet ρ = S)).card = 2 ^ (n - k) := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      let e : {ρ : Restriction n // aliveSet ρ = S} ≃ ({i : Fin n // i ∉ S} → Bool) :=
        { toFun := fun ⟨ρ, _⟩ ⟨i, _⟩ => (ρ i).getD false
          invFun := fun g =>
            ⟨fun i => if hi : i ∈ S then none else some (g ⟨i, hi⟩), by
              ext i; simp [aliveSet]⟩
          left_inv := fun ⟨ρ, hρ⟩ => by
            apply Subtype.ext
            funext i
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceDIte]
              have : i ∈ aliveSet ρ := hρ.symm ▸ hi
              exact (Finset.mem_filter.mp this).2.symm
            · simp only [hi, ↓reduceDIte]
              cases h : ρ i with
              | none =>
                  exfalso
                  have : i ∈ aliveSet ρ := by simp [aliveSet, h]
                  exact hi (hρ ▸ this)
              | some b => simp
          right_inv := fun g => by
            funext ⟨i, hi⟩
            simp [hi] }
      have hcard_eq : (Finset.univ.filter (fun ρ : Restriction n => aliveSet ρ = S)).card =
          Fintype.card {ρ : Restriction n // aliveSet ρ = S} := by
        rw [Fintype.card_subtype]
      rw [hcard_eq, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
      have hcomp : Fintype.card {i : Fin n // i ∉ S} = n - k := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
      rw [hcomp]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Double-counting step for Subbotovskaya: summing `minLeafSize (restrictEval f ρ)` over
restrictions with `k` alive variables vs. `k + 1` alive variables. -/
theorem subbotovskaya_level_sum_step {n k : Nat} (f : (Fin n → Bool) → Bool) (hk : k + 1 ≤ n) :
    ((n - k : Nat) : ℝ) * (∑ ρ ∈ restrOfAlive n k, (minLeafSize (restrictEval f ρ) : ℝ)) ≤
      (2 * (k + 1 : ℝ) - 3) *
        (∑ σ ∈ restrOfAlive n (k + 1), (minLeafSize (restrictEval f σ) : ℝ)) +
      3 * ((restrOfAlive n (k + 1)).card : ℝ) := by
  have hdouble :
      (∑ σ ∈ restrOfAlive n (k + 1),
        ∑ i ∈ aliveSet σ,
          ((minLeafSize (restrictEval f (Function.update σ i (some false))) : ℝ) +
           (minLeafSize (restrictEval f (Function.update σ i (some true))) : ℝ))) =
      ((n - k : Nat) : ℝ) * ∑ ρ ∈ restrOfAlive n k, (minLeafSize (restrictEval f ρ) : ℝ) := by
    have hsplit : ∀ σ ∈ restrOfAlive n (k + 1),
        (∑ i ∈ aliveSet σ,
          ((minLeafSize (restrictEval f (Function.update σ i (some false))) : ℝ) +
           (minLeafSize (restrictEval f (Function.update σ i (some true))) : ℝ))) =
        ∑ ρ ∈ restrOfAlive n k,
          (if ∃ i : Fin n, σ i = none ∧ (ρ = Function.update σ i (some false) ∨
              ρ = Function.update σ i (some true))
           then (minLeafSize (restrictEval f ρ) : ℝ) else 0) := by
      intro σ hσ
      have hσcard : aliveCount σ = k + 1 := (Finset.mem_filter.mp hσ).2
      rw [Finset.sum_add_distrib]
      have hmap : ∀ b : Bool,
          (∑ i ∈ aliveSet σ, (minLeafSize (restrictEval f (Function.update σ i (some b))) : ℝ)) =
          ∑ ρ ∈ (aliveSet σ).image (fun i => Function.update σ i (some b)),
            (minLeafSize (restrictEval f ρ) : ℝ) := by
        intro b
        symm
        apply Finset.sum_image
        intro i hi j hj heq
        by_contra hne
        have h1 := congrFun heq i
        simp only [Function.update_self, Function.update_of_ne hne] at h1
        have hinone : σ i = none := (Finset.mem_filter.mp hi).2
        rw [hinone] at h1
        exact Option.some_ne_none b h1
      rw [hmap false, hmap true]
      have hdisj : Disjoint
          ((aliveSet σ).image (fun i => Function.update σ i (some false)))
          ((aliveSet σ).image (fun i => Function.update σ i (some true))) := by
        rw [Finset.disjoint_left]
        intro ρ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨j, hj, heq⟩
        by_cases hij : i = j
        · subst hij
          have := congrFun heq i
          simp at this
        · have := congrFun heq j
          simp only [Function.update_self, Function.update_of_ne (Ne.symm hij)] at this
          have hjnone : σ j = none := (Finset.mem_filter.mp hj).2
          rw [hjnone] at this
          exact Option.some_ne_none true this
      rw [← Finset.sum_union hdisj]
      have hsub : ((aliveSet σ).image (fun i => Function.update σ i (some false)) ∪
          (aliveSet σ).image (fun i => Function.update σ i (some true))) ⊆ restrOfAlive n k := by
        intro ρ hρ
        have hstep : ∀ (i : Fin n) (b : Bool), σ i = none →
            aliveCount (Function.update σ i (some b)) = k := by
          intro i b hi
          have heqset : aliveSet (Function.update σ i (some b)) = (aliveSet σ).erase i := by
            ext j
            simp only [aliveSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji]
          unfold aliveCount at hσcard ⊢
          rw [heqset, Finset.card_erase_of_mem (by simp [aliveSet, hi])]
          exact Nat.sub_eq_of_eq_add (by omega)
        simp only [restrOfAlive, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_union.mp hρ with h | h <;>
          rcases Finset.mem_image.mp h with ⟨i, hi, rfl⟩
        · exact hstep i false (Finset.mem_filter.mp hi).2
        · exact hstep i true (Finset.mem_filter.mp hi).2
      have hiff : ∀ ρ : Restriction n,
          (∃ i : Fin n, σ i = none ∧ (ρ = Function.update σ i (some false) ∨
            ρ = Function.update σ i (some true))) ↔
          ρ ∈ ((aliveSet σ).image (fun i => Function.update σ i (some false)) ∪
            (aliveSet σ).image (fun i => Function.update σ i (some true))) := by
        intro ρ
        simp only [Finset.mem_union, Finset.mem_image, aliveSet, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl | rfl⟩
          · exact Or.inl ⟨i, hi, rfl⟩
          · exact Or.inr ⟨i, hi, rfl⟩
        · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
          · exact ⟨i, hi, Or.inl rfl⟩
          · exact ⟨i, hi, Or.inr rfl⟩
      calc ∑ ρ ∈ ((aliveSet σ).image (fun i => Function.update σ i (some false)) ∪
              (aliveSet σ).image (fun i => Function.update σ i (some true))),
              (minLeafSize (restrictEval f ρ) : ℝ)
          = ∑ ρ ∈ ((aliveSet σ).image (fun i => Function.update σ i (some false)) ∪
              (aliveSet σ).image (fun i => Function.update σ i (some true))),
              (if ∃ i : Fin n, σ i = none ∧ (ρ = Function.update σ i (some false) ∨
                ρ = Function.update σ i (some true))
               then (minLeafSize (restrictEval f ρ) : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro ρ hρ
              simp only [hiff, hρ, ↓reduceIte]
        _ = ∑ ρ ∈ restrOfAlive n k,
              (if ∃ i : Fin n, σ i = none ∧ (ρ = Function.update σ i (some false) ∨
                ρ = Function.update σ i (some true))
               then (minLeafSize (restrictEval f ρ) : ℝ) else 0) := by
              apply Finset.sum_subset hsub
              intro ρ _ hnot
              simp only [hiff, hnot, ↓reduceIte]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hρcard : aliveCount ρ = k := (Finset.mem_filter.mp hρ).2
    have hcnt : (Finset.filter (fun σ : Restriction n =>
        ∃ i : Fin n, σ i = none ∧ (ρ = Function.update σ i (some false) ∨
          ρ = Function.update σ i (some true))) (restrOfAlive n (k + 1))).card = n - k := by
      have heq : Finset.filter (fun σ : Restriction n =>
          ∃ i : Fin n, σ i = none ∧ (ρ = Function.update σ i (some false) ∨
            ρ = Function.update σ i (some true))) (restrOfAlive n (k + 1)) =
          (Finset.univ.filter (fun i : Fin n => ρ i ≠ none)).image
            (fun i => Function.update ρ i none) := by
        ext σ
        simp only [Finset.mem_filter, restrOfAlive, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨_, i, hi, hfl | htr⟩
          · refine ⟨i, by rw [hfl]; simp, ?_⟩
            funext j
            by_cases hji : j = i
            · subst hji; simp [hi]
            · rw [Function.update_of_ne hji, hfl, Function.update_of_ne hji]
          · refine ⟨i, by rw [htr]; simp, ?_⟩
            funext j
            by_cases hji : j = i
            · subst hji; simp [hi]
            · rw [Function.update_of_ne hji, htr, Function.update_of_ne hji]
        · rintro ⟨i, hi, rfl⟩
          have hset : aliveSet (Function.update ρ i none) = insert i (aliveSet ρ) := by
            ext j
            simp only [aliveSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji]
          have hnotmem : i ∉ aliveSet ρ := by simp [aliveSet, hi]
          refine ⟨?_, i, Function.update_self i none ρ, ?_⟩
          · unfold aliveCount at hρcard ⊢
            rw [hset, Finset.card_insert_of_notMem hnotmem, hρcard]
          · cases hri : ρ i with
            | none => exact absurd hri hi
            | some b =>
                cases b
                · left; funext j; by_cases hji : j = i
                  · subst hji; simp [hri]
                  · simp [Function.update_of_ne hji]
                · right; funext j; by_cases hji : j = i
                  · subst hji; simp [hri]
                  · simp [Function.update_of_ne hji]
      rw [heq, Finset.card_image_of_injOn]
      · have hdisj' : Disjoint (Finset.univ.filter (fun i : Fin n => ρ i = none))
            (Finset.univ.filter (fun i : Fin n => ρ i ≠ none)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
        have hunion' : Finset.univ.filter (fun i : Fin n => ρ i = none) ∪
            Finset.univ.filter (fun i : Fin n => ρ i ≠ none) = Finset.univ := by
          ext i; simp [em]
        have htot : (Finset.univ.filter (fun i : Fin n => ρ i = none)).card +
            (Finset.univ.filter (fun i : Fin n => ρ i ≠ none)).card = n := by
          rw [← Finset.card_union_of_disjoint hdisj', hunion', Finset.card_univ, Fintype.card_fin]
        have : (Finset.univ.filter (fun i : Fin n => ρ i = none)).card = k := hρcard
        omega
      · intro i hi j hj heq2
        by_contra hne
        have h1 := congrFun heq2 i
        simp only [Function.update_self, Function.update_of_ne hne] at h1
        exact (Finset.mem_filter.mp hi).2 h1.symm
    rw [← Finset.sum_filter, Finset.sum_const, hcnt, nsmul_eq_mul]
  have hper_sigma : ∀ σ ∈ restrOfAlive n (k + 1),
      (∑ i ∈ aliveSet σ,
        ((minLeafSize (restrictEval f (Function.update σ i (some false))) : ℝ) +
         (minLeafSize (restrictEval f (Function.update σ i (some true))) : ℝ))) ≤
      (2 * (k + 1 : ℝ) - 3) * (minLeafSize (restrictEval f σ) : ℝ) + 3 := by
    intro σ hσ
    have hσcard : (aliveSet σ).card = k + 1 := (Finset.mem_filter.mp hσ).2
    by_cases h2 : 2 ≤ minLeafSize (restrictEval f σ)
    · obtain ⟨φ, hφ, hsz, hc⟩ := exists_minimal_dmFormula (restrictEval f σ)
      have hcf : φ.ConstFree := by
        rcases hc with ⟨b, rfl⟩ | hcf
        · simp [DMFormula.leafSize] at hsz; omega
        · exact hcf
      have hnsv : φ.NoSiblingVar := minimal_no_sibling_var φ (fun ψ hψ => by
        rw [hsz]; exact minLeafSize_le_leafSize (fun x => by rw [hψ, hφ]))
      have hdead : ∀ j : Fin n, σ j ≠ none → φ.varOcc j = 0 := by
        intro j hj
        by_contra hne
        have hpos : 1 ≤ φ.varOcc j := Nat.pos_of_ne_zero hne
        have heq : ∀ x, (φ.substConst j false).eval x = restrictEval f σ x := by
          intro x
          rw [DMFormula.eval_substConst, hφ]
          simp only [restrictEval]
          congr 1; funext t
          by_cases ht : t = j
          · subst ht
            cases hσj : σ t with
            | none => exact absurd hσj hj
            | some b => simp [fillRestr, hσj]
          · simp [fillRestr, Function.update_of_ne ht]
        have hle := minLeafSize_le_leafSize heq
        have hdrop := φ.leafSize_substConst_add_varOcc j false
        omega
      have hsum_alive : (∑ i ∈ aliveSet σ, φ.varOcc i) = φ.leafSize := by
        rw [← φ.sum_varOcc]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        exact hdead j (by simpa [aliveSet] using hj)
      have hnat : (∑ i ∈ aliveSet σ,
          (minLeafSize (restrictEval f (Function.update σ i (some false))) +
           minLeafSize (restrictEval f (Function.update σ i (some true))))) +
          3 * minLeafSize (restrictEval f σ) ≤
          2 * (k + 1) * minLeafSize (restrictEval f σ) := by
        have h1 := Finset.sum_le_sum (s := aliveSet σ) (fun i _ =>
          subbotovskaya_per_var_drop φ hcf hnsv (by omega) i)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_alive,
          Finset.sum_const, hσcard, smul_eq_mul] at h1
        have hle_s :
            (∑ i ∈ aliveSet σ,
              (minLeafSize (restrictEval f (Function.update σ i (some false))) +
               minLeafSize (restrictEval f (Function.update σ i (some true))))) ≤
            ∑ i ∈ aliveSet σ,
              ((φ.substConst i false).leafSize + (φ.substConst i true).leafSize) := by
          apply Finset.sum_le_sum
          intro i hi
          have hnone : σ i = none := (Finset.mem_filter.mp hi).2
          exact Nat.add_le_add
            (minLeafSize_le_leafSize (fun x => by
              rw [DMFormula.eval_substConst, hφ, restrictEval_update_some f σ i hnone false]))
            (minLeafSize_le_leafSize (fun x => by
              rw [DMFormula.eval_substConst, hφ, restrictEval_update_some f σ i hnone true]))
        rw [← hsz]; linarith
      have hcast : ((∑ i ∈ aliveSet σ,
          (minLeafSize (restrictEval f (Function.update σ i (some false))) +
           minLeafSize (restrictEval f (Function.update σ i (some true))))) : ℝ) +
          3 * (minLeafSize (restrictEval f σ) : ℝ) ≤
          2 * ((k + 1 : Nat) : ℝ) * (minLeafSize (restrictEval f σ) : ℝ) := by
        exact_mod_cast hnat
      simp only [Nat.cast_add, Nat.cast_one] at hcast
      linarith
    · have h1 : minLeafSize (restrictEval f σ) ≤ 1 := by omega
      have hterm : ∀ i ∈ aliveSet σ,
          (minLeafSize (restrictEval f (Function.update σ i (some false))) : ℝ) +
          (minLeafSize (restrictEval f (Function.update σ i (some true))) : ℝ) ≤
          2 * (minLeafSize (restrictEval f σ) : ℝ) := by
        intro i hi
        have hnone : σ i = none := (Finset.mem_filter.mp hi).2
        have hf : (minLeafSize (restrictEval f (Function.update σ i (some false))) : ℝ) ≤
            (minLeafSize (restrictEval f σ) : ℝ) := by
          exact_mod_cast minLeafSize_restrictEval_update_le f σ i hnone false
        have ht : (minLeafSize (restrictEval f (Function.update σ i (some true))) : ℝ) ≤
            (minLeafSize (restrictEval f σ) : ℝ) := by
          exact_mod_cast minLeafSize_restrictEval_update_le f σ i hnone true
        linarith
      have hsum := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, hσcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
      have hle1 : (minLeafSize (restrictEval f σ) : ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
  have hsum_sigma := Finset.sum_le_sum hper_sigma
  rw [hdouble, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_sigma
  linarith

/-- Uniform average of `minLeafSize (restrictEval f ρ)` over restrictions with exactly `k`
alive variables. -/
noncomputable def uniformAliveAvg {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) : ℝ :=
  (∑ ρ ∈ restrOfAlive n k, (minLeafSize (restrictEval f ρ) : ℝ)) / ((restrOfAlive n k).card : ℝ)

/-- Exact ratio identity between consecutive alive-count cardinalities:
`(n - k) * |R^{(k)}| = 2 * (k + 1) * |R^{(k + 1)}|`. -/
theorem card_restrOfAlive_step {n k : Nat} (hk : k + 1 ≤ n) :
    (n - k) * (restrOfAlive n k).card = 2 * (k + 1) * (restrOfAlive n (k + 1)).card := by
  rw [card_restrOfAlive, card_restrOfAlive]
  have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  have hch : (n - k) * Nat.choose n k = (k + 1) * Nat.choose n (k + 1) := by
    have h1 := Nat.choose_succ_right_eq n k
    linarith
  rw [hpow]
  calc (n - k) * (Nat.choose n k * (2 * 2 ^ (n - (k + 1))))
      = ((n - k) * Nat.choose n k) * (2 * 2 ^ (n - (k + 1))) := by ring
    _ = ((k + 1) * Nat.choose n (k + 1)) * (2 * 2 ^ (n - (k + 1))) := by rw [hch]
    _ = 2 * (k + 1) * (Nat.choose n (k + 1) * 2 ^ (n - (k + 1))) := by ring

/-- One-step average drop in Subbotovskaya's induction:
`uniformAliveAvg f k ≤ (1 - 3 / (2 * (k + 1))) * uniformAliveAvg f (k + 1) + 3 / (2 * (k + 1))`. -/
theorem subbotovskaya_uniform_step {n k : Nat} (f : (Fin n → Bool) → Bool)
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    uniformAliveAvg f k ≤
      (1 - 3 / (2 * (k + 1 : ℝ))) * uniformAliveAvg f (k + 1) + 3 / (2 * (k + 1 : ℝ)) := by
  have hc1_pos : 0 < ((restrOfAlive n (k + 1)).card : ℝ) := by
    rw [card_restrOfAlive]
    have hch : 0 < Nat.choose n (k + 1) := Nat.choose_pos hkn
    have hpow : 0 < 2 ^ (n - (k + 1)) := pow_pos (by norm_num) _
    exact_mod_cast Nat.mul_pos hch hpow
  have hc0_pos : 0 < ((restrOfAlive n k).card : ℝ) := by
    rw [card_restrOfAlive]
    have hch : 0 < Nat.choose n k := Nat.choose_pos (by omega)
    have hpow : 0 < 2 ^ (n - k) := pow_pos (by norm_num) _
    exact_mod_cast Nat.mul_pos hch hpow
  have hnk_pos : 0 < ((n - k : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hk_pos : 0 < (k + 1 : ℝ) := by positivity
  have hstep := subbotovskaya_level_sum_step f hkn
  have hcard : ((n - k : Nat) : ℝ) * ((restrOfAlive n k).card : ℝ) =
      2 * (k + 1 : ℝ) * ((restrOfAlive n (k + 1)).card : ℝ) := by
    have hnat := card_restrOfAlive_step hkn
    exact_mod_cast hnat
  have hne0 : ((restrOfAlive n k).card : ℝ) ≠ 0 := ne_of_gt hc0_pos
  have hne1 : ((restrOfAlive n (k + 1)).card : ℝ) ≠ 0 := ne_of_gt hc1_pos
  have hne_k : 2 * (k + 1 : ℝ) ≠ 0 := by positivity
  unfold uniformAliveAvg
  have hmul_le :
      (2 * (k + 1 : ℝ) * ((restrOfAlive n (k + 1)).card : ℝ)) *
        ((∑ ρ ∈ restrOfAlive n k, (minLeafSize (restrictEval f ρ) : ℝ)) /
          ((restrOfAlive n k).card : ℝ)) ≤
      (2 * (k + 1 : ℝ) * ((restrOfAlive n (k + 1)).card : ℝ)) *
        ((1 - 3 / (2 * (k + 1 : ℝ))) *
          ((∑ σ ∈ restrOfAlive n (k + 1), (minLeafSize (restrictEval f σ) : ℝ)) /
            ((restrOfAlive n (k + 1)).card : ℝ)) + 3 / (2 * (k + 1 : ℝ))) := by
    have hlhs : (2 * (k + 1 : ℝ) * ((restrOfAlive n (k + 1)).card : ℝ)) *
        ((∑ ρ ∈ restrOfAlive n k, (minLeafSize (restrictEval f ρ) : ℝ)) /
          ((restrOfAlive n k).card : ℝ)) =
        ((n - k : Nat) : ℝ) *
          (∑ ρ ∈ restrOfAlive n k, (minLeafSize (restrictEval f ρ) : ℝ)) := by
      rw [← hcard, mul_assoc, mul_div_cancel₀ _ hne0]
    have hrhs : (2 * (k + 1 : ℝ) * ((restrOfAlive n (k + 1)).card : ℝ)) *
        ((1 - 3 / (2 * (k + 1 : ℝ))) *
          ((∑ σ ∈ restrOfAlive n (k + 1), (minLeafSize (restrictEval f σ) : ℝ)) /
            ((restrOfAlive n (k + 1)).card : ℝ)) + 3 / (2 * (k + 1 : ℝ))) =
        (2 * (k + 1 : ℝ) - 3) *
          (∑ σ ∈ restrOfAlive n (k + 1), (minLeafSize (restrictEval f σ) : ℝ)) +
        3 * ((restrOfAlive n (k + 1)).card : ℝ) := by
      have h1 : (2 * (k + 1 : ℝ)) * (1 - 3 / (2 * (k + 1 : ℝ))) = 2 * (k + 1 : ℝ) - 3 := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hne_k]
      have h2 : (2 * (k + 1 : ℝ)) * (3 / (2 * (k + 1 : ℝ))) = 3 := mul_div_cancel₀ _ hne_k
      calc (2 * (k + 1 : ℝ) * ((restrOfAlive n (k + 1)).card : ℝ)) *
            ((1 - 3 / (2 * (k + 1 : ℝ))) *
              ((∑ σ ∈ restrOfAlive n (k + 1), (minLeafSize (restrictEval f σ) : ℝ)) /
                ((restrOfAlive n (k + 1)).card : ℝ)) + 3 / (2 * (k + 1 : ℝ)))
          = ((2 * (k + 1 : ℝ)) * (1 - 3 / (2 * (k + 1 : ℝ)))) *
              (((restrOfAlive n (k + 1)).card : ℝ) *
                ((∑ σ ∈ restrOfAlive n (k + 1), (minLeafSize (restrictEval f σ) : ℝ)) /
                  ((restrOfAlive n (k + 1)).card : ℝ))) +
            ((2 * (k + 1 : ℝ)) * (3 / (2 * (k + 1 : ℝ)))) *
              ((restrOfAlive n (k + 1)).card : ℝ) := by ring
        _ = (2 * (k + 1 : ℝ) - 3) *
              (∑ σ ∈ restrOfAlive n (k + 1), (minLeafSize (restrictEval f σ) : ℝ)) +
            3 * ((restrOfAlive n (k + 1)).card : ℝ) := by
            rw [h1, h2, mul_div_cancel₀ _ hne1]
    rw [hlhs, hrhs]; exact hstep
  have hpos : 0 < 2 * (k + 1 : ℝ) * ((restrOfAlive n (k + 1)).card : ℝ) :=
    mul_pos (by positivity) hc1_pos
  exact le_of_mul_le_mul_left hmul_le hpos

/-- Elementary polynomial inequality: `(1 - 3 / (2j))^2 ≤ ((j - 1) / j)^3` for `j ≥ 2`. -/
theorem subbotovskaya_factor_sq_le {j : Nat} (hj : 2 ≤ j) :
    (1 - 3 / (2 * (j : ℝ))) ^ 2 ≤ (((j : ℝ) - 1) / (j : ℝ)) ^ 3 := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hdiff : (((j : ℝ) - 1) / (j : ℝ)) ^ 3 - (1 - 3 / (2 * (j : ℝ))) ^ 2 =
      (3 * (j : ℝ) - 4) / (4 * (j : ℝ) ^ 3) := by
    field_simp; ring
  have hnum : 0 ≤ 3 * (j : ℝ) - 4 := by linarith
  have hden : 0 ≤ 4 * (j : ℝ) ^ 3 := by positivity
  linarith [div_nonneg hnum hden]

/-- **Subbotovskaya (1961) Uniform `k`-Restriction Shrinkage (`Γ ≥ 3/2`):**
For every `1 ≤ k ≤ n` and every Boolean function `f` on `n` variables,
`uniformAliveAvg f k ≤ (k / n)^(3/2) * minLeafSize f + 1`. -/
theorem subbotovskaya_uniform_k {n k : Nat} (f : (Fin n → Bool) → Bool)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    uniformAliveAvg f k ≤
      ((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) * (minLeafSize f : ℝ) + 1 := by
  -- Prove by induction on `d = n - k` that `uniformAliveAvg f k ≤ P * minLeafSize f + 1`
  -- where `P = ∏ j ∈ Finset.Ico k n, (1 - 3 / (2 * (j + 1)))`.
  have hind : ∀ d : Nat, k + d ≤ n →
      uniformAliveAvg f (n - d) ≤
        (∏ j ∈ Finset.Ico (n - d) n, (1 - 3 / (2 * ((j : ℝ) + 1)))) * (minLeafSize f : ℝ) + 1 := by
    intro d hd
    induction d with
    | zero =>
        simp only [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty, one_mul]
        -- At `k = n`, `restrOfAlive n n` is the singleton `{fun _ => none}`.
        have hall : restrOfAlive n n = {fun _ => none} := by
          ext ρ
          simp only [restrOfAlive, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · intro h
            have hfull : aliveSet ρ = Finset.univ := Finset.eq_univ_of_card _ (by
              simpa [aliveCount] using h)
            funext i
            have hi : i ∈ aliveSet ρ := hfull ▸ Finset.mem_univ i
            exact (Finset.mem_filter.mp hi).2
          · rintro rfl
            simp [aliveCount, aliveSet]
        unfold uniformAliveAvg
        rw [hall, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
        have hre : restrictEval f (fun _ => none) = f := by
          funext x; rfl
        rw [hre]; linarith
    | succ d' ih =>
        have h1 : 1 ≤ n - (d' + 1) := by omega
        have h2 : (n - (d' + 1)) + 1 = n - d' := by omega
        have hstep := subbotovskaya_uniform_step f h1 (by omega : n - (d' + 1) + 1 ≤ n)
        rw [h2] at hstep
        have hih := ih (by omega)
        have hfac_nonneg : 0 ≤ 1 - 3 / (2 * ((n - (d' + 1) : Nat) + 1 : ℝ)) := by
          have : (2 : ℝ) ≤ ((n - (d' + 1) : Nat) + 1 : ℝ) := by
            exact_mod_cast (by omega : 2 ≤ n - (d' + 1) + 1)
          have hdiv : 3 / (2 * ((n - (d' + 1) : Nat) + 1 : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith
        have hIco : Finset.Ico (n - (d' + 1)) n =
            insert (n - (d' + 1)) (Finset.Ico (n - d') n) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.prod_insert (by simp; omega)]
        calc uniformAliveAvg f (n - (d' + 1))
            ≤ (1 - 3 / (2 * ((n - (d' + 1) : Nat) + 1 : ℝ))) * uniformAliveAvg f (n - d') +
                3 / (2 * ((n - (d' + 1) : Nat) + 1 : ℝ)) := hstep
          _ ≤ (1 - 3 / (2 * ((n - (d' + 1) : Nat) + 1 : ℝ))) *
                ((∏ j ∈ Finset.Ico (n - d') n, (1 - 3 / (2 * ((j : ℝ) + 1)))) *
                  (minLeafSize f : ℝ) + 1) +
                3 / (2 * ((n - (d' + 1) : Nat) + 1 : ℝ)) := by
              nlinarith
          _ = (1 - 3 / (2 * ((n - (d' + 1) : Nat) + 1 : ℝ))) *
                (∏ j ∈ Finset.Ico (n - d') n, (1 - 3 / (2 * ((j : ℝ) + 1)))) *
                (minLeafSize f : ℝ) + 1 := by ring
  have hmain := hind (n - k) (by omega)
  have hnk : n - (n - k) = k := by omega
  rw [hnk] at hmain
  -- Bound the product `P ≤ (k / n)^(3/2)` via squaring and telescoping.
  have hP_nonneg : 0 ≤ ∏ j ∈ Finset.Ico k n, (1 - 3 / (2 * ((j : ℝ) + 1))) := by
    apply Finset.prod_nonneg
    intro j hj
    have hj1 : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
    have hj2 : (2 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ j + 1)
    have hdiv : 3 / (2 * ((j : ℝ) + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hP_sq : (∏ j ∈ Finset.Ico k n, (1 - 3 / (2 * ((j : ℝ) + 1)))) ^ 2 ≤
      ((k : ℝ) / (n : ℝ)) ^ 3 := by
    rw [← Finset.prod_pow]
    have hle1 : (∏ j ∈ Finset.Ico k n, (1 - 3 / (2 * ((j : ℝ) + 1))) ^ 2) ≤
        ∏ j ∈ Finset.Ico k n, (((j : ℝ) / ((j : ℝ) + 1)) ^ 3) := by
      have hprod_le : ∀ (s : Finset Nat) (f₁ f₂ : Nat → ℝ),
          (∀ j ∈ s, 0 ≤ f₁ j) → (∀ j ∈ s, f₁ j ≤ f₂ j) →
          (∏ j ∈ s, f₁ j) ≤ ∏ j ∈ s, f₂ j := by
        intro s f₁ f₂
        refine Finset.induction_on s ?_ ?_
        · intro _ _; simp
        · intro a t ha ih hnn hle
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have h1 := hle a (Finset.mem_insert_self a t)
          have h1nn := hnn a (Finset.mem_insert_self a t)
          have h2 := ih (fun j hj => hnn j (Finset.mem_insert_of_mem hj))
            (fun j hj => hle j (Finset.mem_insert_of_mem hj))
          have h2nn : 0 ≤ ∏ j ∈ t, f₁ j :=
            Finset.prod_nonneg (fun j hj => hnn j (Finset.mem_insert_of_mem hj))
          exact mul_le_mul h1 h2 h2nn (le_trans h1nn h1)
      apply hprod_le
      · intro j _; exact sq_nonneg _
      · intro j hj
        have hj1 : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
        have hfac := subbotovskaya_factor_sq_le (j := j + 1) (by omega)
        have hcast : ((j + 1 : Nat) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hfac
        simpa [add_sub_cancel_right] using hfac
    have htele : (∏ j ∈ Finset.Ico k n, ((j : ℝ) / ((j : ℝ) + 1))) = (k : ℝ) / (n : ℝ) := by
      have htele_aux : ∀ m : Nat, k ≤ m →
          (∏ j ∈ Finset.Ico k m, ((j : ℝ) / ((j : ℝ) + 1))) = (k : ℝ) / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m' ihm =>
            by_cases hkm : k ≤ m'
            · rw [Finset.prod_Ico_succ_top hkm, ihm hkm]
              have hm'_pos : (m' : ℝ) ≠ 0 := by exact_mod_cast (by omega : m' ≠ 0)
              have hm1_pos : (m' : ℝ) + 1 ≠ 0 := by positivity
              push_cast; field_simp
            · have hkeq : k = m' + 1 := by omega
              subst hkeq
              simp only [Finset.Ico_self, Finset.prod_empty]
              have hpos : ((m' + 1 : Nat) : ℝ) ≠ 0 := by positivity
              exact (div_self hpos).symm
      exact htele_aux n hkn
    calc (∏ j ∈ Finset.Ico k n, (1 - 3 / (2 * ((j : ℝ) + 1))) ^ 2)
        ≤ ∏ j ∈ Finset.Ico k n, (((j : ℝ) / ((j : ℝ) + 1)) ^ 3) := hle1
      _ = (∏ j ∈ Finset.Ico k n, ((j : ℝ) / ((j : ℝ) + 1))) ^ 3 := by rw [Finset.prod_pow]
      _ = ((k : ℝ) / (n : ℝ)) ^ 3 := by rw [htele]
  have hP_le : (∏ j ∈ Finset.Ico k n, (1 - 3 / (2 * ((j : ℝ) + 1)))) ≤
      ((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) := by
    have hrhs_nonneg : 0 ≤ ((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) := by positivity
    have hrhs_sq : (((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 = ((k : ℝ) / (n : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    nlinarith [sq_nonneg (∏ j ∈ Finset.Ico k n, (1 - 3 / (2 * ((j : ℝ) + 1)))),
      sq_nonneg (((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2))]
  have hL_nonneg : (0 : ℝ) ≤ (minLeafSize f : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- At `k = 0` alive variables, every restricted function is constant, so `uniformAliveAvg f 0 = 0`. -/
theorem uniformAliveAvg_zero {n : Nat} (f : (Fin n → Bool) → Bool) :
    uniformAliveAvg f 0 = 0 := by
  unfold uniformAliveAvg
  have h0 : ∀ ρ ∈ restrOfAlive n 0, (minLeafSize (restrictEval f ρ) : ℝ) = 0 := by
    intro ρ hρ
    have hc : aliveCount ρ = 0 := (Finset.mem_filter.mp hρ).2
    have hnone : ∀ i : Fin n, ρ i ≠ none := by
      intro i hi
      have hmem : i ∈ aliveSet ρ := by simp [aliveSet, hi]
      have hpos : 0 < (aliveSet ρ).card := Finset.card_pos.mpr ⟨i, hmem⟩
      unfold aliveCount at hc; omega
    have hconst : ∀ x : Fin n → Bool, restrictEval f ρ x = restrictEval f ρ (fun _ => false) := by
      intro x
      simp only [restrictEval]
      congr 1; funext i
      cases hri : ρ i with
      | none => exact absurd hri (hnone i)
      | some b => simp [fillRestr, hri]
    have hz : minLeafSize (restrictEval f ρ) = 0 :=
      (minLeafSize_eq_zero_iff _).mpr ⟨restrictEval f ρ (fun _ => false), hconst⟩
    simp [hz]
  rw [Finset.sum_eq_zero h0, zero_div]

/-- **Subbotovskaya (1961) Independent `R_p` Shrinkage (`Γ ≥ 3/2`):**
For every `n ≥ 1`, `p ∈ [0, 1]`, and Boolean function `f` on `n` variables,
`𝔼_{ρ ~ R_p}[L*(f|_ρ)] ≤ (p^(3/2) + p / √n) · L*(f) + 1`. -/
theorem subbotovskaya_rp_shrinkage {n : Nat} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → Bool) :
    restrExpect p (fun ρ => (minLeafSize (restrictEval f ρ) : ℝ)) ≤
      (p ^ ((3 : ℝ) / 2) + p / Real.sqrt (n : ℝ)) * (minLeafSize f : ℝ) + 1 := by
  -- Partition `Finset.univ : Finset (Restriction n)` by `aliveCount ρ = k ∈ {0, ..., n}`.
  have hpart : (Finset.univ : Finset (Restriction n)) =
      (Finset.range (n + 1)).biUnion (fun k => restrOfAlive n k) := by
    ext ρ
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, restrOfAlive,
      Finset.mem_filter, true_and, true_iff]
    refine ⟨aliveCount ρ, ?_, rfl⟩
    have hle : aliveCount ρ ≤ n := by
      simpa [aliveCount] using (Finset.card_le_univ (aliveSet ρ))
    omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set Nat) (fun k => restrOfAlive n k) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Express `restrExpect` via conditional expectation over `k = aliveCount ρ`.
  have hexp_eq :
      restrExpect p (fun ρ => (minLeafSize (restrictEval f ρ) : ℝ)) =
      ∑ k ∈ Finset.range (n + 1),
        (p ^ k * ((1 - p) / 2) ^ (n - k) * ((restrOfAlive n k).card : ℝ)) *
          uniformAliveAvg f k := by
    unfold restrExpect
    rw [hpart, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hc_pos : 0 < ((restrOfAlive n k).card : ℝ) := by
      rw [card_restrOfAlive]
      exact_mod_cast Nat.mul_pos (Nat.choose_pos hkn) (pow_pos (by norm_num) _)
    have hterm : ∀ ρ ∈ restrOfAlive n k,
        restrWeight p ρ * (minLeafSize (restrictEval f ρ) : ℝ) =
        (p ^ k * ((1 - p) / 2) ^ (n - k)) * (minLeafSize (restrictEval f ρ) : ℝ) := by
      intro ρ hρ
      rw [restrWeight_eq_pow, (Finset.mem_filter.mp hρ).2]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    unfold uniformAliveAvg
    field_simp
  -- For every `k ∈ range (n + 1)`, `uniformAliveAvg f k ≤ (k / n)^(3/2) * minLeafSize f + 1`.
  have havg_le : ∀ k ∈ Finset.range (n + 1),
      uniformAliveAvg f k ≤ ((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) * (minLeafSize f : ℝ) + 1 := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0
      rw [uniformAliveAvg_zero]
      simp only [Nat.cast_zero, zero_div]
      have h0 : (0 : ℝ) ^ ((3 : ℝ) / 2) = 0 := Real.zero_rpow (by norm_num)
      rw [h0]; linarith
    · exact subbotovskaya_uniform_k f (Nat.pos_of_ne_zero hk0) hkn
  have hweight_nonneg : ∀ k ∈ Finset.range (n + 1),
      0 ≤ p ^ k * ((1 - p) / 2) ^ (n - k) * ((restrOfAlive n k).card : ℝ) := by
    intro k _
    have h1 : 0 ≤ (1 - p) / 2 := by linarith
    positivity
  have hstep1 :
      restrExpect p (fun ρ => (minLeafSize (restrictEval f ρ) : ℝ)) ≤
      (∑ k ∈ Finset.range (n + 1),
        (p ^ k * ((1 - p) / 2) ^ (n - k) * ((restrOfAlive n k).card : ℝ)) *
          ((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2)) * (minLeafSize f : ℝ) +
      (∑ k ∈ Finset.range (n + 1),
        p ^ k * ((1 - p) / 2) ^ (n - k) * ((restrOfAlive n k).card : ℝ)) := by
    rw [hexp_eq]
    calc ∑ k ∈ Finset.range (n + 1),
          (p ^ k * ((1 - p) / 2) ^ (n - k) * ((restrOfAlive n k).card : ℝ)) *
            uniformAliveAvg f k
        ≤ ∑ k ∈ Finset.range (n + 1),
          (p ^ k * ((1 - p) / 2) ^ (n - k) * ((restrOfAlive n k).card : ℝ)) *
            (((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) * (minLeafSize f : ℝ) + 1) := by
            apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul_of_nonneg_left (havg_le k hk) (hweight_nonneg k hk)
      _ = _ := by
            simp only [mul_add, mul_one, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
  -- Rewrite the two sums back as expectations over `ρ ~ R_p`!
  have hsum_w :
      (∑ k ∈ Finset.range (n + 1),
        p ^ k * ((1 - p) / 2) ^ (n - k) * ((restrOfAlive n k).card : ℝ)) = 1 := by
    trans (∑ ρ : Restriction n, restrWeight p ρ)
    · rw [hpart, Finset.sum_biUnion hdisj]
      apply Finset.sum_congr rfl
      intro k _
      have hterm : ∀ ρ ∈ restrOfAlive n k,
          restrWeight p ρ = p ^ k * ((1 - p) / 2) ^ (n - k) := by
        intro ρ hρ; rw [restrWeight_eq_pow, (Finset.mem_filter.mp hρ).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · exact sum_restrWeight p
  have hsum_32 :
      (∑ k ∈ Finset.range (n + 1),
        (p ^ k * ((1 - p) / 2) ^ (n - k) * ((restrOfAlive n k).card : ℝ)) *
          ((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2)) =
      restrExpect p (fun ρ : Restriction n => ((aliveCount ρ : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2)) := by
    unfold restrExpect
    rw [hpart, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro k _
    have hterm : ∀ ρ ∈ restrOfAlive n k,
        restrWeight p ρ * ((aliveCount ρ : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) =
        (p ^ k * ((1 - p) / 2) ^ (n - k)) * ((k : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) := by
      intro ρ hρ
      rw [restrWeight_eq_pow, (Finset.mem_filter.mp hρ).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  -- Bound `𝔼[(X/n)^{3/2}] ≤ √(𝔼[X/n] · 𝔼[(X/n)^2])` by Cauchy-Schwarz!
  have hcs : restrExpect p (fun ρ : Restriction n => ((aliveCount ρ : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2)) ≤
      p ^ ((3 : ℝ) / 2) + p / Real.sqrt (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hE1 : restrExpect p (fun ρ : Restriction n => (aliveCount ρ : ℝ) / (n : ℝ)) = p := by
      have : (fun ρ : Restriction n => (aliveCount ρ : ℝ) / (n : ℝ)) =
          fun ρ => (1 / (n : ℝ)) * (aliveCount ρ : ℝ) := by funext ρ; ring
      rw [this, restrExpect_const_mul, restrExpect_aliveCount]
      field_simp
    have hE2 : restrExpect p (fun ρ : Restriction n => ((aliveCount ρ : ℝ) / (n : ℝ)) ^ 2) =
        p ^ 2 + p * (1 - p) / (n : ℝ) := by
      have : (fun ρ : Restriction n => ((aliveCount ρ : ℝ) / (n : ℝ)) ^ 2) =
          fun ρ => (1 / ((n : ℝ) ^ 2)) * ((aliveCount ρ : ℝ) ^ 2) := by funext ρ; ring
      rw [this, restrExpect_const_mul, restrExpect_aliveCount_sq]
      field_simp
    -- Cauchy-Schwarz: `(∑ w_ρ · x_ρ^{3/2})^2 ≤ (∑ w_ρ · x_ρ) · (∑ w_ρ · x_ρ^2)`.
    have hsq_le :
        (restrExpect p (fun ρ : Restriction n => ((aliveCount ρ : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2))) ^ 2 ≤
        restrExpect p (fun ρ : Restriction n => (aliveCount ρ : ℝ) / (n : ℝ)) *
          restrExpect p (fun ρ : Restriction n => ((aliveCount ρ : ℝ) / (n : ℝ)) ^ 2) := by
      have hterm_eq : ∀ ρ : Restriction n,
          restrWeight p ρ * ((aliveCount ρ : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) =
          (Real.sqrt (restrWeight p ρ * ((aliveCount ρ : ℝ) / (n : ℝ)))) *
          (Real.sqrt (restrWeight p ρ * ((aliveCount ρ : ℝ) / (n : ℝ)) ^ 2)) := by
        intro ρ
        have hw := restrWeight_nonneg hp0 hp1 ρ
        have hx : 0 ≤ (aliveCount ρ : ℝ) / (n : ℝ) := by positivity
        rw [← Real.sqrt_mul (mul_nonneg hw hx)]
        have hmul : restrWeight p ρ * ((aliveCount ρ : ℝ) / (n : ℝ)) *
            (restrWeight p ρ * ((aliveCount ρ : ℝ) / (n : ℝ)) ^ 2) =
            (restrWeight p ρ * ((aliveCount ρ : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 := by
          have hrpow : (((aliveCount ρ : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 =
              ((aliveCount ρ : ℝ) / (n : ℝ)) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
          rw [mul_pow, hrpow]; ring
        rw [hmul, Real.sqrt_sq (mul_nonneg hw (Real.rpow_nonneg hx _))]
      unfold restrExpect
      simp_rw [hterm_eq]
      have hfin := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Restriction n))
        (fun ρ => Real.sqrt (restrWeight p ρ * ((aliveCount ρ : ℝ) / (n : ℝ))))
        (fun ρ => Real.sqrt (restrWeight p ρ * ((aliveCount ρ : ℝ) / (n : ℝ)) ^ 2))
      have hsq1 : ∀ ρ : Restriction n,
          (Real.sqrt (restrWeight p ρ * ((aliveCount ρ : ℝ) / (n : ℝ)))) ^ 2 =
          restrWeight p ρ * ((aliveCount ρ : ℝ) / (n : ℝ)) := fun ρ =>
        Real.sq_sqrt (mul_nonneg (restrWeight_nonneg hp0 hp1 ρ) (by positivity))
      have hsq2 : ∀ ρ : Restriction n,
          (Real.sqrt (restrWeight p ρ * ((aliveCount ρ : ℝ) / (n : ℝ)) ^ 2)) ^ 2 =
          restrWeight p ρ * ((aliveCount ρ : ℝ) / (n : ℝ)) ^ 2 := fun ρ =>
        Real.sq_sqrt (mul_nonneg (restrWeight_nonneg hp0 hp1 ρ) (by positivity))
      simpa [hsq1, hsq2] using hfin
    rw [hE1, hE2] at hsq_le
    have hprod_le : p * (p ^ 2 + p * (1 - p) / (n : ℝ)) ≤
        (p ^ ((3 : ℝ) / 2) + p / Real.sqrt (n : ℝ)) ^ 2 := by
      have hp3 : (p ^ ((3 : ℝ) / 2)) ^ 2 = p ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]; norm_num
      have hsqn : (p / Real.sqrt (n : ℝ)) ^ 2 = p ^ 2 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      have hcross : 0 ≤ 2 * p ^ ((3 : ℝ) / 2) * (p / Real.sqrt (n : ℝ)) := by positivity
      have h1mp : p * (1 - p) / (n : ℝ) ≤ p / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
        nlinarith
      calc p * (p ^ 2 + p * (1 - p) / (n : ℝ))
          ≤ p * (p ^ 2 + p / (n : ℝ)) := by nlinarith
        _ = p ^ 3 + p ^ 2 / (n : ℝ) := by ring
        _ ≤ (p ^ ((3 : ℝ) / 2)) ^ 2 + (p / Real.sqrt (n : ℝ)) ^ 2 +
              2 * p ^ ((3 : ℝ) / 2) * (p / Real.sqrt (n : ℝ)) := by
            rw [hp3, hsqn]; linarith
        _ = (p ^ ((3 : ℝ) / 2) + p / Real.sqrt (n : ℝ)) ^ 2 := by ring
    have hle_sq : (restrExpect p (fun ρ : Restriction n =>
        ((aliveCount ρ : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2))) ^ 2 ≤
        (p ^ ((3 : ℝ) / 2) + p / Real.sqrt (n : ℝ)) ^ 2 := le_trans hsq_le hprod_le
    have hrhs_nn : 0 ≤ p ^ ((3 : ℝ) / 2) + p / Real.sqrt (n : ℝ) := by positivity
    have hlhs_nn : 0 ≤ restrExpect p (fun ρ : Restriction n =>
        ((aliveCount ρ : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2)) := by
      apply Finset.sum_nonneg
      intro ρ _
      exact mul_nonneg (restrWeight_nonneg hp0 hp1 ρ) (Real.rpow_nonneg (by positivity) _)
    nlinarith
  rw [hsum_w, hsum_32] at hstep1
  have hL_nn : (0 : ℝ) ≤ (minLeafSize f : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Corollary: for `1 / n ≤ p ≤ 1`, `𝔼_{R_p}[L*(f|_ρ)] ≤ 2 * p^(3/2) * L*(f) + 1`. -/
theorem subbotovskaya_rp_shrinkage_of_ge_inv {n : Nat} (hn : 1 ≤ n) {p : ℝ}
    (hp_lb : (1 : ℝ) / (n : ℝ) ≤ p) (hp1 : p ≤ 1) (f : (Fin n → Bool) → Bool) :
    restrExpect p (fun ρ => (minLeafSize (restrictEval f ρ) : ℝ)) ≤
      2 * p ^ ((3 : ℝ) / 2) * (minLeafSize f : ℝ) + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp0 : 0 ≤ p := le_trans (by positivity) hp_lb
  have hsub := subbotovskaya_rp_shrinkage hn hp0 hp1 f
  have hinv : p / Real.sqrt (n : ℝ) ≤ p ^ ((3 : ℝ) / 2) := by
    have hsq : (1 / Real.sqrt (n : ℝ)) ^ 2 ≤ p := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hn_pos)]; exact hp_lb
    have hsqrt_le : 1 / Real.sqrt (n : ℝ) ≤ Real.sqrt p := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (n : ℝ))]
      exact Real.sqrt_le_sqrt hsq
    have hp32 : p ^ ((3 : ℝ) / 2) = p * Real.sqrt p := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num]
      rw [Real.rpow_add' hp0 (by norm_num), Real.rpow_one]
    rw [hp32, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hsqrt_le hp0
  have hL_nn : (0 : ℝ) ≤ (minLeafSize f : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ## Section 4: Shannon/Riordan Hard Truth-Table Counting Lemma -/

/-- Polish prefix symbol alphabet for encoding constant-free De Morgan formulas on `k` variables. -/
abbrev PolishSym (k : Nat) := Bool ⊕ (Fin k × Bool)

/-- Polish prefix encoding of a De Morgan formula. -/
def DMFormula.toPolish {k : Nat} : DMFormula k → List (PolishSym k)
  | .const _ => []
  | .lit i pos => [.inr (i, pos)]
  | .and a b => .inl false :: (a.toPolish ++ b.toPolish)
  | .or a b => .inl true :: (a.toPolish ++ b.toPolish)

/-- Exact length of the Polish prefix encoding of a constant-free formula: `2 * leafSize - 1`. -/
theorem DMFormula.toPolish_length {k : Nat} (φ : DMFormula k) (hcf : φ.ConstFree) :
    φ.toPolish.length + 1 = 2 * φ.leafSize := by
  induction φ with
  | const _ => exact False.elim hcf
  | lit _ _ => simp [toPolish, leafSize]
  | and a b iha ihb =>
      have ha := iha hcf.1
      have hb := ihb hcf.2
      simp only [toPolish, List.length_cons, List.length_append, leafSize]; omega
  | or a b iha ihb =>
      have ha := iha hcf.1
      have hb := ihb hcf.2
      simp only [toPolish, List.length_cons, List.length_append, leafSize]; omega

/-- Prefix-freeness (and injectivity) of `toPolish` on constant-free De Morgan formulas. -/
theorem DMFormula.toPolish_prefix_injective {k : Nat} :
    ∀ (φ₁ φ₂ : DMFormula k), φ₁.ConstFree → φ₂.ConstFree →
      ∀ (s₁ s₂ : List (PolishSym k)),
        φ₁.toPolish ++ s₁ = φ₂.toPolish ++ s₂ → φ₁ = φ₂ ∧ s₁ = s₂ := by
  intro φ₁
  induction φ₁ with
  | const _ => intro _ hcf; exact False.elim hcf
  | lit i pos =>
      intro φ₂ _ hcf₂ s₁ s₂ h
      cases φ₂ with
      | const _ => exact False.elim hcf₂
      | lit j pos' =>
          simp only [toPolish, List.cons_append, List.nil_append, List.cons.injEq,
            Sum.inr.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨rfl, rfl⟩
      | and _ _ => simp [toPolish] at h
      | or _ _ => simp [toPolish] at h
  | and a₁ b₁ iha ihb =>
      intro φ₂ hcf₁ hcf₂ s₁ s₂ h
      cases φ₂ with
      | const _ => exact False.elim hcf₂
      | lit _ _ => simp [toPolish] at h
      | or _ _ => simp [toPolish] at h
      | and a₂ b₂ =>
          simp only [toPolish, List.cons_append, List.cons.injEq, List.append_assoc] at h
          obtain ⟨rfl, hrest⟩ := iha a₂ hcf₁.1 hcf₂.1 (b₁.toPolish ++ s₁) (b₂.toPolish ++ s₂) h.2
          obtain ⟨rfl, hs⟩ := ihb b₂ hcf₁.2 hcf₂.2 s₁ s₂ hrest
          exact ⟨rfl, hs⟩
  | or a₁ b₁ iha ihb =>
      intro φ₂ hcf₁ hcf₂ s₁ s₂ h
      cases φ₂ with
      | const _ => exact False.elim hcf₂
      | lit _ _ => simp [toPolish] at h
      | and _ _ => simp [toPolish] at h
      | or a₂ b₂ =>
          simp only [toPolish, List.cons_append, List.cons.injEq, List.append_assoc] at h
          obtain ⟨rfl, hrest⟩ := iha a₂ hcf₁.1 hcf₂.1 (b₁.toPolish ++ s₁) (b₂.toPolish ++ s₂) h.2
          obtain ⟨rfl, hs⟩ := ihb b₂ hcf₁.2 hcf₂.2 s₁ s₂ hrest
          exact ⟨rfl, hs⟩

/-- **Counting Hard Truth-Table Lemma (Shannon/Riordan):**
For every `k ≥ 4`, there exists a Boolean function `f : (Fin k → Bool) → Bool` whose minimal
De Morgan formula leaf size satisfies `minLeafSize f ≥ 2^k / (2 * Nat.log 2 k + 8)`. -/
theorem exists_hard_truthTable {k : Nat} (hk : 4 ≤ k) :
    ∃ f : (Fin k → Bool) → Bool, 2 ^ k / (2 * Nat.log 2 k + 8) ≤ minLeafSize f := by
  let D : Nat := 2 * Nat.log 2 k + 8
  let S : Nat := 2 ^ k / D
  by_contra hnone
  push Not at hnone
  -- Every Boolean function `f` has `minLeafSize f < S`, hence maps injectively into
  -- `Bool ⊕ (Fin (2 * S) → Option (PolishSym k))`.
  let minForm : ((Fin k → Bool) → Bool) → DMFormula k :=
    fun f => (exists_minimal_dmFormula f).choose
  let codeForm : DMFormula k → Bool ⊕ (Fin (2 * S) → Option (PolishSym k)) := fun φ =>
    match φ with
    | .const b => .inl b
    | _ => .inr (fun idx => φ.toPolish[idx.val]?)
  let code : ((Fin k → Bool) → Bool) → Bool ⊕ (Fin (2 * S) → Option (PolishSym k)) :=
    fun f => codeForm (minForm f)
  have hinj : Function.Injective code := by
    intro f₁ f₂ heq
    have hspec₁ := (exists_minimal_dmFormula f₁).choose_spec
    have hspec₂ := (exists_minimal_dmFormula f₂).choose_spec
    change (∀ x, (minForm f₁).eval x = f₁ x) ∧ (minForm f₁).leafSize = minLeafSize f₁ ∧
      ((∃ b, minForm f₁ = .const b) ∨ (minForm f₁).ConstFree) at hspec₁
    change (∀ x, (minForm f₂).eval x = f₂ x) ∧ (minForm f₂).leafSize = minLeafSize f₂ ∧
      ((∃ b, minForm f₂ = .const b) ∨ (minForm f₂).ConstFree) at hspec₂
    have hlt₁ : (minForm f₁).leafSize < S := by rw [hspec₁.2.1]; exact hnone f₁
    have hlt₂ : (minForm f₂).leafSize < S := by rw [hspec₂.2.1]; exact hnone f₂
    have hcf_of_ne : ∀ (φ : DMFormula k),
        ((∃ b, φ = .const b) ∨ φ.ConstFree) → (∀ b, φ ≠ .const b) → φ.ConstFree := by
      intro φ h hne
      rcases h with ⟨b, rfl⟩ | hcf
      · exact absurd rfl (hne b)
      · exact hcf
    have heq_form : minForm f₁ = minForm f₂ := by
      change codeForm (minForm f₁) = codeForm (minForm f₂) at heq
      cases hφ₁ : minForm f₁ with
      | const b₁ =>
          cases hφ₂ : minForm f₂ with
          | const b₂ =>
              rw [hφ₁, hφ₂] at heq
              simp only [codeForm, Sum.inl.injEq] at heq
              rw [heq]
          | lit _ _ | and _ _ | or _ _ =>
              rw [hφ₁, hφ₂] at heq
              simp [codeForm] at heq
      | lit _ _ | and _ _ | or _ _ =>
          have hcf₁ : (minForm f₁).ConstFree :=
            hcf_of_ne (minForm f₁) hspec₁.2.2 (fun b h => by rw [hφ₁] at h; cases h)
          have hcf₂ : (minForm f₂).ConstFree := by
            rcases hspec₂.2.2 with ⟨b, hb⟩ | hcf
            · rw [hφ₁, hb] at heq; simp [codeForm] at heq
            · exact hcf
          have hpol_eq : ∀ idx : Fin (2 * S),
              (minForm f₁).toPolish[idx.val]? = (minForm f₂).toPolish[idx.val]? := by
            intro idx
            have hfn : (fun i : Fin (2 * S) => (minForm f₁).toPolish[i.val]?) =
                (fun i : Fin (2 * S) => (minForm f₂).toPolish[i.val]?) := by
              cases hφ₂ : minForm f₂ with
              | const b => rw [hφ₂] at hcf₂; exact False.elim hcf₂
              | lit _ _ | and _ _ | or _ _ =>
                  rw [hφ₁, hφ₂] at heq
                  simpa only [codeForm, Sum.inr.injEq, hφ₁, hφ₂] using heq
            exact congrFun hfn idx
          have hlen₁ : (minForm f₁).toPolish.length < 2 * S := by
            have := (minForm f₁).toPolish_length hcf₁; omega
          have hlen₂ : (minForm f₂).toPolish.length < 2 * S := by
            have := (minForm f₂).toPolish_length hcf₂; omega
          have hlist_eq : (minForm f₁).toPolish = (minForm f₂).toPolish := by
            apply List.ext_getElem?
            intro i
            by_cases hi : i < 2 * S
            · exact hpol_eq ⟨i, hi⟩
            · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
          have hpi := DMFormula.toPolish_prefix_injective (minForm f₁) (minForm f₂) hcf₁ hcf₂ [] []
            (by simpa using hlist_eq)
          rw [← hφ₁]; exact hpi.1
    funext x
    rw [← hspec₁.1 x, ← hspec₂.1 x, heq_form]
  have hcard_le := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_option, Fintype.card_prod] at hcard_le
  -- Now show `2 + (2 + k * 2 + 1) ^ (2 * S) < 2 ^ (2 ^ k)`.
  have hlog_le : Nat.log 2 k ≤ k := Nat.log_le_self 2 k
  have hpow_ge : 2 * k + 8 ≤ 2 ^ k := by
    have haux : ∀ m : Nat, 2 * (m + 4) + 8 ≤ 2 ^ (m + 4) := by
      intro m
      induction m with
      | zero => decide
      | succ m' ih =>
          rw [show m' + 1 + 4 = (m' + 4) + 1 by omega, pow_succ]
          omega
    have := haux (k - 4)
    rwa [show k - 4 + 4 = k by omega] at this
  have hD_le : D ≤ 2 ^ k := by
    dsimp only [D]; omega
  have hS_pos : 1 ≤ S := Nat.div_pos hD_le (by dsimp only [D]; omega)
  have hbase_le : 2 + k * 2 + 1 ≤ 2 ^ (Nat.log 2 k + 3) := by
    have hk_lt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have h1 : 2 ^ (Nat.log 2 k + 3) = 4 * 2 ^ (Nat.log 2 k + 1) := by
      rw [show Nat.log 2 k + 3 = (Nat.log 2 k + 1) + 2 by omega, pow_add]; ring
    omega
  have hexp_le : (Nat.log 2 k + 3) * (2 * S) + 2 ≤ 2 ^ k := by
    have hmul : D * S ≤ 2 ^ k := Nat.mul_div_le (2 ^ k) D
    have hlin : (Nat.log 2 k + 3) * (2 * S) + 2 * S = D * S := by
      dsimp only [D]; ring
    omega
  have hpow_strict : 2 + (2 + k * 2 + 1) ^ (2 * S) < 2 ^ (2 ^ k) := by
    calc 2 + (2 + k * 2 + 1) ^ (2 * S)
        ≤ 2 + (2 ^ (Nat.log 2 k + 3)) ^ (2 * S) :=
          Nat.add_le_add_left (Nat.pow_le_pow_left hbase_le _) 2
      _ = 2 + 2 ^ ((Nat.log 2 k + 3) * (2 * S)) := by rw [← pow_mul]
      _ ≤ 2 + 2 ^ (2 ^ k - 2) :=
          Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) (by omega)) 2
      _ < 2 ^ (2 ^ k) := by
          have h4 : 4 ≤ 2 ^ k := by
            calc 4 ≤ 2 ^ 4 := by decide
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
          have h2k : 2 ^ (2 ^ k) = 4 * 2 ^ (2 ^ k - 2) := by
            have : 2 ^ k = (2 ^ k - 2) + 2 := by omega
            conv_lhs => rw [this, pow_add]
            ring
          have hpos : 1 ≤ 2 ^ (2 ^ k - 2) := Nat.one_le_pow _ _ (by norm_num)
          omega
  omega

/-! ## Section 5: Parity, Andreev's Function, and Generic Shrinkage Reduction -/

/-- Exact `n`-variable Boolean parity function `x_0 ⊕ x_1 ⊕ ... ⊕ x_{n-1}`. -/
def parityFn (n : Nat) (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i)) false

private theorem foldl_xor_shift {α : Type} (f : α → Bool) (init : Bool) (l : List α) :
    l.foldl (fun acc a => xor acc (f a)) init =
      xor init (l.foldl (fun acc a => xor acc (f a)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

/-- Flipping coordinate `i` negates `parityFn n x`. -/
theorem parityFn_update_not {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    parityFn n (Function.update x i (!x i)) = !parityFn n x := by
  -- Prove for any duplicate-free list `l : List (Fin n)` with `i ∈ l`.
  have hlist : ∀ (l : List (Fin n)), l.Nodup → i ∈ l →
      l.foldl (fun acc j => xor acc (Function.update x i (!x i) j)) false =
        !(l.foldl (fun acc j => xor acc (x j)) false) := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a t ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_shift (fun j => Function.update x i (!x i) j),
            foldl_xor_shift (fun j => x j)]
        rcases List.mem_cons.mp hmem with rfl | hmt
        · have hrest : t.foldl (fun acc j => xor acc (Function.update x i (!x i) j)) false =
              t.foldl (fun acc j => xor acc (x j)) false := by
            have hcong : ∀ (l' : List (Fin n)), i ∉ l' → ∀ (init : Bool),
                l'.foldl (fun acc j => xor acc (Function.update x i (!x i) j)) init =
                l'.foldl (fun acc j => xor acc (x j)) init := by
              intro l'
              induction l' with
              | nil => intro _ _; rfl
              | cons b t' iht =>
                  intro hni init
                  have hba : b ≠ i := fun h => hni (h ▸ List.mem_cons_self)
                  have hna : i ∉ t' := fun h => hni (List.mem_cons_of_mem _ h)
                  simp only [List.foldl_cons, Function.update_of_ne hba]
                  exact iht hna _
            exact hcong t hnd.1 false
          rw [Function.update_self, hrest]
          cases x i <;> cases t.foldl (fun acc j => xor acc (x j)) false <;> rfl
        · have hai : a ≠ i := fun h => hnd.1 (h ▸ hmt)
          rw [Function.update_of_ne hai, ih hnd.2 hmt]
          cases x a <;> cases t.foldl (fun acc j => xor acc (x j)) false <;> rfl
  exact hlist (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)

/-- Parity of `x` updated at `i` to `b` equals `xor b (parity of x updated at i to false)`. -/
theorem parityFn_update_eq_xor {n : Nat} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    parityFn n (Function.update x i b) =
      xor b (parityFn n (Function.update x i false)) := by
  cases b
  · simp
  · have h : Function.update x i true =
        Function.update (Function.update x i false) i (!(Function.update x i false i)) := by
      simp
    rw [h, parityFn_update_not]
    cases parityFn n (Function.update x i false) <;> rfl

/-- Encode a `k`-bit Boolean vector `a : Fin k → Bool` into `Fin (2 ^ k)`. -/
def bitsToFin : {k : Nat} → (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, by norm_num⟩
  | k + 1, a =>
      let rest := bitsToFin (fun j : Fin k => a j.succ)
      ⟨(if a 0 then 1 else 0) + 2 * rest.val, by
        have hr := rest.isLt
        rw [pow_succ']
        split_ifs <;> omega⟩

/-- Decode an index `idx : Fin (2 ^ k)` back to a `k`-bit Boolean vector. -/
def finToBits : {k : Nat} → Fin (2 ^ k) → (Fin k → Bool)
  | 0, _ => Fin.elim0
  | k + 1, idx =>
      Fin.cons (idx.val % 2 == 1)
        (finToBits ⟨idx.val / 2, by
          have h : idx.val < 2 * 2 ^ k := by simpa [pow_succ'] using idx.isLt
          omega⟩)

/-- `finToBits` is a left inverse to `bitsToFin`. -/
theorem finToBits_bitsToFin {k : Nat} (a : Fin k → Bool) :
    finToBits (bitsToFin a) = a := by
  induction k with
  | zero => funext i; exact i.elim0
  | succ k' ih =>
      funext j
      refine Fin.cases ?_ ?_ j
      · simp only [bitsToFin, finToBits, Fin.cons_zero]
        cases a 0 <;> simp
      · intro i
        simp only [bitsToFin, finToBits, Fin.cons_succ]
        have hdiv : ((if a 0 then 1 else 0) + 2 * (bitsToFin (fun j : Fin k' => a j.succ)).val) / 2 =
            (bitsToFin (fun j : Fin k' => a j.succ)).val := by
          split_ifs <;> omega
        have hfin : (⟨((if a 0 then 1 else 0) +
            2 * (bitsToFin (fun j : Fin k' => a j.succ)).val) / 2, by
            have hr := (bitsToFin (fun j : Fin k' => a j.succ)).isLt
            split_ifs <;> omega⟩ : Fin (2 ^ k')) =
            bitsToFin (fun j : Fin k' => a j.succ) := Fin.ext hdiv
        rw [hfin, ih (fun j : Fin k' => a j.succ)]

/-- **Andreev's Function `Andreev_{k, m}`:**
On `2^k + k * m` Boolean variables `(x, y)` where `x` encodes a `2^k`-bit truth table and
`y = (y_0, …, y_{k-1})` consists of `k` parity blocks of `m` bits each, computes
`x[PARITY(y_0), …, PARITY(y_{k-1})]`. -/
def andreevFn (k m : Nat) (z : Fin (2 ^ k + k * m) → Bool) : Bool :=
  let addr : Fin k → Bool := fun j =>
    parityFn m (fun i : Fin m =>
      z ⟨2 ^ k + j.val * m + i.val, by
        have hj := j.isLt
        have hi := i.isLt
        have hmul : j.val * m + m ≤ k * m := by
          calc j.val * m + m = (j.val + 1) * m := by ring
            _ ≤ k * m := Nat.mul_le_mul_right m hj
        omega⟩)
  z ⟨(bitsToFin addr).val, by have := (bitsToFin addr).isLt; omega⟩

/-- The `y`-projection of `andreevFn k m` with a fixed truth table `f : (Fin k → Bool) → Bool`:
computes `f(PARITY(y_0), …, PARITY(y_{k-1}))` on `k * m` variables. -/
def andreevFixed (k m : Nat) (f : (Fin k → Bool) → Bool) (y : Fin (k * m) → Bool) : Bool :=
  f (fun j : Fin k =>
    parityFn m (fun i : Fin m =>
      y ⟨j.val * m + i.val, by
        have hj := j.isLt; have hi := i.isLt
        have hmul : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
        nlinarith⟩))

/-- Fixing the `x`-portion of `andreevFn k m` to the truth table of `f` yields a function on
`k * m` variables with `minLeafSize (andreevFixed k m f) ≤ minLeafSize (andreevFn k m)`. -/
theorem minLeafSize_andreevFixed_le (k m : Nat) (f : (Fin k → Bool) → Bool) :
    minLeafSize (andreevFixed k m f) ≤ minLeafSize (andreevFn k m) := by
  obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula (andreevFn k m)
  let fixX : DMFormula (2 ^ k + k * m) → DMFormula (k * m) :=
    DMFormula.rec
      (fun b => .const b)
      (fun idx pos =>
        if h : idx.val < 2 ^ k then
          .const (if pos then f (finToBits ⟨idx.val, h⟩) else !f (finToBits ⟨idx.val, h⟩))
        else
          .lit ⟨idx.val - 2 ^ k, by omega⟩ pos)
      (fun _ _ a b => .and a b)
      (fun _ _ a b => .or a b)
  have hfix_sz : ∀ ψ : DMFormula (2 ^ k + k * m), (fixX ψ).leafSize ≤ ψ.leafSize := by
    intro ψ
    induction ψ with
    | const _ => exact Nat.le_refl 0
    | lit idx pos =>
        simp only [fixX, DMFormula.leafSize]
        split_ifs <;> simp [DMFormula.leafSize]
    | and a b iha ihb =>
        change (fixX a).leafSize + (fixX b).leafSize ≤ a.leafSize + b.leafSize
        omega
    | or a b iha ihb =>
        change (fixX a).leafSize + (fixX b).leafSize ≤ a.leafSize + b.leafSize
        omega
  have hfix_eval : ∀ (ψ : DMFormula (2 ^ k + k * m)) (y : Fin (k * m) → Bool),
      (fixX ψ).eval y = ψ.eval (fun idx =>
        if h : idx.val < 2 ^ k then f (finToBits ⟨idx.val, h⟩)
        else y ⟨idx.val - 2 ^ k, by omega⟩) := by
    intro ψ y
    induction ψ with
    | const _ => rfl
    | lit idx pos =>
        simp only [fixX]
        by_cases h : idx.val < 2 ^ k
        · simp only [h, ↓reduceDIte, DMFormula.eval]
        · simp only [h, ↓reduceDIte, DMFormula.eval]
    | and a b iha ihb =>
        change ((fixX a).eval y && (fixX b).eval y) = _
        simp only [DMFormula.eval, iha, ihb]
    | or a b iha ihb =>
        change ((fixX a).eval y || (fixX b).eval y) = _
        simp only [DMFormula.eval, iha, ihb]
  have heq : ∀ y : Fin (k * m) → Bool, (fixX φ).eval y = andreevFixed k m f y := by
    intro y
    rw [hfix_eval, hφ]
    simp only [andreevFn, andreevFixed]
    let addr : Fin k → Bool := fun j =>
      parityFn m (fun i : Fin m =>
        if h : 2 ^ k + j.val * m + i.val < 2 ^ k then
          f (finToBits ⟨2 ^ k + j.val * m + i.val, h⟩)
        else y ⟨2 ^ k + j.val * m + i.val - 2 ^ k, by
          have hj := j.isLt; have hi := i.isLt
          have hmul : j.val * m + m ≤ k * m := by
            calc j.val * m + m = (j.val + 1) * m := by ring
              _ ≤ k * m := Nat.mul_le_mul_right m hj
          omega⟩)
    change (if h : (bitsToFin addr).val < 2 ^ k then f (finToBits ⟨(bitsToFin addr).val, h⟩)
      else y ⟨(bitsToFin addr).val - 2 ^ k, by have := (bitsToFin addr).isLt; omega⟩) = _
    have hlt : (bitsToFin addr).val < 2 ^ k := (bitsToFin addr).isLt
    simp only [hlt, ↓reduceDIte]
    have hfin : (⟨(bitsToFin addr).val, hlt⟩ : Fin (2 ^ k)) = bitsToFin addr := rfl
    rw [hfin, finToBits_bitsToFin]
    congr 1; funext j; dsimp only [addr]; congr 1; funext i
    have hge : ¬(2 ^ k + j.val * m + i.val < 2 ^ k) := by omega
    simp only [hge, ↓reduceDIte]
    congr 1; ext; dsimp; omega
  calc minLeafSize (andreevFixed k m f)
      ≤ (fixX φ).leafSize := minLeafSize_le_leafSize heq
    _ ≤ φ.leafSize := hfix_sz φ
    _ = minLeafSize (andreevFn k m) := hsz

/-- The event that every parity block `j : Fin k` retains at least one alive variable under `ρ`. -/
def BlocksSurvive (k m : Nat) (ρ : Restriction (k * m)) : Prop :=
  ∀ j : Fin k, ∃ i : Fin m,
    ρ ⟨j.val * m + i.val, by
      have hj := j.isLt; have hi := i.isLt
      have hmul : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
      nlinarith⟩ = none

instance (k m : Nat) : DecidablePred (BlocksSurvive k m) := fun ρ => by
  unfold BlocksSurvive; infer_instance

/-- Whenever `BlocksSurvive k m ρ` holds, restricting `andreevFixed k m f` by `ρ` preserves
the full De Morgan formula complexity of `f`: `minLeafSize f ≤ minLeafSize (restrictEval ...)`. -/
theorem andreev_minLeafSize_ge_of_blocksSurvive {k m : Nat} (f : (Fin k → Bool) → Bool)
    {ρ : Restriction (k * m)} (hsurv : BlocksSurvive k m ρ) :
    minLeafSize f ≤ minLeafSize (restrictEval (andreevFixed k m f) ρ) := by
  choose aliveIdx halive using hsurv
  -- Build a total baseline assignment `base : Fin (k * m) → Bool` filling all `*`s with `false`,
  -- and record the parity `flip j` of block `j` under `base`.
  let base : Fin (k * m) → Bool := fun idx => (ρ idx).getD false
  let flip : Fin k → Bool := fun j =>
    parityFn m (fun i : Fin m =>
      base ⟨j.val * m + i.val, by
        have hj := j.isLt; have hi := i.isLt
        have hmul : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
        nlinarith⟩)
  -- Given `a : Fin k → Bool`, lift `a` to `liftA a : Fin (k * m) → Bool` by setting
  -- the chosen alive coordinate `(j, aliveIdx j)` to `xor (a j) (flip j)` and all other `*`s to `false`.
  let liftA : (Fin k → Bool) → (Fin (k * m) → Bool) := fun a idx =>
    if hm : 0 < m then
      let j : Fin k := ⟨idx.val / m, Nat.div_lt_of_lt_mul (by linarith [idx.isLt, mul_comm k m])⟩
      let i : Fin m := ⟨idx.val % m, Nat.mod_lt _ hm⟩
      if i = aliveIdx j then xor (a j) (flip j) else false
    else false
  -- Verify `restrictEval (andreevFixed k m f) ρ (liftA a) = f a`.
  have hlhs : ∀ a : Fin k → Bool,
      restrictEval (andreevFixed k m f) ρ (liftA a) = f a := by
    intro a
    simp only [restrictEval, andreevFixed]
    congr 1; funext j
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact (aliveIdx j).elim0)
    have hblock : (fun i : Fin m =>
        fillRestr ρ (liftA a) ⟨j.val * m + i.val, by
          have hj := j.isLt; have hi := i.isLt
          have hmul : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
          nlinarith⟩) =
        Function.update
          (fun i : Fin m => base ⟨j.val * m + i.val, by
            have hj := j.isLt; have hi := i.isLt
            have hmul : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
            nlinarith⟩)
          (aliveIdx j) (xor (a j) (flip j)) := by
      funext i
      have hdiv : (j.val * m + i.val) / m = j.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
      have hmod : (j.val * m + i.val) % m = i.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      by_cases hi : i = aliveIdx j
      · subst hi
        simp only [Function.update_self, fillRestr, halive j, Option.getD_none, liftA, hm,
          ↓reduceDIte]
        have hlt_km : j.val * m + (aliveIdx j).val < m * k := by
          have hj := j.isLt; have hi' := (aliveIdx j).isLt
          have hmul : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
          nlinarith
        have hj_eq : (⟨(j.val * m + (aliveIdx j).val) / m,
            Nat.div_lt_of_lt_mul hlt_km⟩ : Fin k) = j := Fin.ext hdiv
        have hi_eq : (⟨(j.val * m + (aliveIdx j).val) % m, Nat.mod_lt _ hm⟩ : Fin m) =
            aliveIdx j := Fin.ext hmod
        simp only [hj_eq, hi_eq, ↓reduceIte]
      · simp only [Function.update_of_ne hi, fillRestr, base, liftA, hm, ↓reduceDIte]
        have hlt_km : j.val * m + i.val < m * k := by
          have hj := j.isLt; have hi' := i.isLt
          have hmul : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
          nlinarith
        have hj_eq : (⟨(j.val * m + i.val) / m,
            Nat.div_lt_of_lt_mul hlt_km⟩ : Fin k) = j := Fin.ext hdiv
        have hi_eq : (⟨(j.val * m + i.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = i := Fin.ext hmod
        simp only [hj_eq, hi_eq, hi, ↓reduceIte]
    rw [hblock]
    have hbase_false :
        Function.update
          (fun i : Fin m => base ⟨j.val * m + i.val, by
            have hj := j.isLt; have hi := i.isLt
            have hmul : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
            nlinarith⟩)
          (aliveIdx j) false =
        (fun i : Fin m => base ⟨j.val * m + i.val, by
          have hj := j.isLt; have hi := i.isLt
          have hmul : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
          nlinarith⟩) := by
      funext i
      by_cases hi : i = aliveIdx j
      · subst hi
        simp only [Function.update_self, base, halive j, Option.getD_none]
      · simp [Function.update_of_ne hi]
    rw [parityFn_update_eq_xor, hbase_false]
    change xor (xor (a j) (flip j)) (flip j) = a j
    cases a j <;> cases flip j <;> rfl
  -- Now pull back any minimal formula `ψ` for `restrictEval (andreevFixed k m f) ρ` along `liftA`!
  obtain ⟨ψ, hψ, hsz, _⟩ := exists_minimal_dmFormula (restrictEval (andreevFixed k m f) ρ)
  let pull : DMFormula (k * m) → DMFormula k :=
    DMFormula.rec
      (fun b => .const b)
      (fun idx pos =>
        if hm : 0 < m then
          let j : Fin k := ⟨idx.val / m, Nat.div_lt_of_lt_mul (by linarith [idx.isLt, mul_comm k m])⟩
          let i : Fin m := ⟨idx.val % m, Nat.mod_lt _ hm⟩
          if i = aliveIdx j then .lit j (if flip j then !pos else pos)
          else .const (!pos)
        else .const (!pos))
      (fun _ _ a b => .and a b)
      (fun _ _ a b => .or a b)
  have hpull_sz : ∀ χ : DMFormula (k * m), (pull χ).leafSize ≤ χ.leafSize := by
    intro χ
    induction χ with
    | const _ => exact Nat.le_refl 0
    | lit idx pos =>
        simp only [pull, DMFormula.leafSize]
        split_ifs <;> simp [DMFormula.leafSize]
    | and a b iha ihb =>
        change (pull a).leafSize + (pull b).leafSize ≤ a.leafSize + b.leafSize
        omega
    | or a b iha ihb =>
        change (pull a).leafSize + (pull b).leafSize ≤ a.leafSize + b.leafSize
        omega
  have hpull_eval : ∀ (χ : DMFormula (k * m)) (a : Fin k → Bool),
      (pull χ).eval a = χ.eval (liftA a) := by
    intro χ a
    induction χ with
    | const _ => rfl
    | lit idx pos =>
        simp only [pull, liftA]
        by_cases hm : 0 < m
        · simp only [hm, ↓reduceDIte]
          by_cases hi : (⟨idx.val % m, Nat.mod_lt _ hm⟩ : Fin m) =
              aliveIdx ⟨idx.val / m, Nat.div_lt_of_lt_mul (by linarith [idx.isLt, mul_comm k m])⟩
          · simp only [hi, ↓reduceIte, DMFormula.eval]
            cases flip ⟨idx.val / m, _⟩ <;> cases pos <;> cases a ⟨idx.val / m, _⟩ <;> rfl
          · simp only [hi, ↓reduceIte, DMFormula.eval]
            cases pos <;> rfl
        · simp only [hm, ↓reduceDIte, DMFormula.eval]
          cases pos <;> rfl
    | and a' b' iha ihb =>
        change ((pull a').eval a && (pull b').eval a) = _
        simp only [DMFormula.eval, iha, ihb]
    | or a' b' iha ihb =>
        change ((pull a').eval a || (pull b').eval a) = _
        simp only [DMFormula.eval, iha, ihb]
  calc minLeafSize f
      ≤ (pull ψ).leafSize :=
        minLeafSize_le_leafSize (fun a => by rw [hpull_eval, hψ, hlhs])
    _ ≤ ψ.leafSize := hpull_sz ψ
    _ = minLeafSize (restrictEval (andreevFixed k m f) ρ) := hsz

/-- **Block-Survival Probability Lower Bound:**
Under `R_p` (`p ∈ [0, 1]`), every parity block retains at least one alive variable with
probability at least `1 - k * (1 - p)^m`. -/
theorem andreev_block_survival_prob {k m : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (k : ℝ) * (1 - p) ^ m ≤ restrProb p (BlocksSurvive k m) := by
  -- For each block `j : Fin k`, let `Dead j ρ := ∀ i : Fin m, ρ (j, i) ≠ none`.
  let Dead : Fin k → Restriction (k * m) → Prop := fun j ρ =>
    ∀ i : Fin m,
      ρ ⟨j.val * m + i.val, by
        have hj := j.isLt; have hi := i.isLt
        have hmul : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
        nlinarith⟩ ≠ none
  -- Exact probability `restrProb p (Dead j) = (1 - p)^m`.
  have hdead_prob : ∀ j : Fin k,
      (∑ ρ : Restriction (k * m), if Dead j ρ then restrWeight p ρ else 0) = (1 - p) ^ m := by
    intro j
    let S : Finset (Fin (k * m)) :=
      (Finset.univ : Finset (Fin m)).image (fun i =>
        ⟨j.val * m + i.val, by
          have hj := j.isLt; have hi := i.isLt
          have hmul : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
          nlinarith⟩)
    have hScard : S.card = m := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro i₁ _ i₂ _ h
        have hv : j.val * m + i₁.val = j.val * m + i₂.val := congrArg Fin.val h
        exact Fin.ext (by omega)
    let g : Fin (k * m) → Option Bool → ℝ := fun idx o =>
      if idx ∈ S then (if o = none then 0 else coordWeight p o) else coordWeight p o
    have hfn : ∀ ρ : Restriction (k * m),
        (if Dead j ρ then restrWeight p ρ else 0) = ∏ idx : Fin (k * m), g idx (ρ idx) := by
      intro ρ
      by_cases hD : Dead j ρ
      · simp only [hD, ↓reduceIte, restrWeight]
        apply Finset.prod_congr rfl
        intro idx _
        dsimp only [g]
        split_ifs with hmem hnone
        · rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
          exact absurd hnone (hD i)
        · rfl
        · rfl
      · simp only [hD, ↓reduceIte]
        have hnot : ∃ i : Fin m,
            ρ ⟨j.val * m + i.val, by
              have hj := j.isLt; have hi := i.isLt
              have hmul : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
              nlinarith⟩ = none := by
          unfold Dead at hD; push Not at hD; exact hD
        rcases hnot with ⟨i, hi⟩
        symm
        apply Finset.prod_eq_zero (i := ⟨j.val * m + i.val, by
          have hj := j.isLt; have hi' := i.isLt
          have hmul : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
          nlinarith⟩) (Finset.mem_univ _)
        have hmem : (⟨j.val * m + i.val, _⟩ : Fin (k * m)) ∈ S :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        simp [g, hmem, hi]
    simp_rw [hfn]
    rw [← Fintype.prod_sum]
    have hfactor : ∀ idx : Fin (k * m),
        (∑ o : Option Bool, g idx o) = if idx ∈ S then 1 - p else 1 := by
      intro idx
      dsimp only [g]
      by_cases hmem : idx ∈ S
      · simp only [hmem, ↓reduceIte]
        have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by decide
        rw [huniv]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          Option.some.injEq, Bool.false_eq_true, or_self, not_false_eq_true, Finset.sum_singleton,
          ↓reduceIte, coordWeight]
        ring
      · simp only [hmem, ↓reduceIte, sum_coordWeight]
    simp_rw [hfactor]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun idx : Fin (k * m) => idx ∈ S)]
    have h1 : ∏ idx ∈ Finset.univ.filter (fun idx : Fin (k * m) => idx ∈ S),
        (if idx ∈ S then (1 - p) else 1) = (1 - p) ^ m := by
      have hflt : Finset.univ.filter (fun idx : Fin (k * m) => idx ∈ S) = S := by
        ext x; simp
      have h1' : (∏ idx ∈ S, if idx ∈ S then (1 - p) else 1) = ∏ _idx ∈ S, (1 - p) :=
        Finset.prod_congr rfl (fun idx hidx => by simp [hidx])
      rw [hflt, h1', Finset.prod_const, hScard]
    have h2 : ∏ idx ∈ Finset.univ.filter (fun idx : Fin (k * m) => ¬idx ∈ S),
        (if idx ∈ S then (1 - p) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro idx hidx
      simp [(Finset.mem_filter.mp hidx).2]
    rw [h1, h2, mul_one]
  -- Union bound: `1 - restrProb p (BlocksSurvive k m) ≤ ∑ j, Pr[Dead j] = k * (1 - p)^m`.
  have hcomp : 1 - restrProb p (BlocksSurvive k m) ≤
      ∑ j : Fin k, (∑ ρ : Restriction (k * m), if Dead j ρ then restrWeight p ρ else 0) := by
    have h1 : 1 - restrProb p (BlocksSurvive k m) =
        ∑ ρ : Restriction (k * m), if ¬BlocksSurvive k m ρ then restrWeight p ρ else 0 := by
      rw [← sum_restrWeight p (n := k * m), restrProb, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ρ _; split_ifs <;> ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_le_sum
    intro ρ _
    have hw := restrWeight_nonneg hp0 hp1 ρ
    by_cases hs : BlocksSurvive k m ρ
    · simp only [hs, not_true_eq_false, ↓reduceIte]
      apply Finset.sum_nonneg
      intro j _; split_ifs <;> linarith
    · simp only [hs, not_false_eq_true, ↓reduceIte]
      have hex : ∃ j : Fin k, Dead j ρ := by
        unfold BlocksSurvive at hs
        push Not at hs
        exact hs
      rcases hex with ⟨j₀, hj₀⟩
      calc restrWeight p ρ
          = (if Dead j₀ ρ then restrWeight p ρ else 0) := by simp [hj₀]
        _ ≤ ∑ j : Fin k, (if Dead j ρ then restrWeight p ρ else 0) :=
            Finset.single_le_sum (f := fun j : Fin k => if Dead j ρ then restrWeight p ρ else 0)
              (fun j _ => by split_ifs <;> linarith) (Finset.mem_univ j₀)
  simp_rw [hdead_prob] at hcomp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcomp
  linarith

/-- **Generic Andreev Restriction Reduction:**
Any shrinkage upper bound `𝔼_{ρ ~ R_p}[L*(f|_ρ)] ≤ F · L*(f) + C` (valid for `f = andreevFixed k m x*`)
with `p ∈ [0, 1]`, `F > 0`, and `k ≥ 4` immediately implies
`((2^k / (2 * Nat.log 2 k + 8)) * (1 - k * (1 - p)^m) - C) / F ≤ minLeafSize (andreevFn k m)`. -/
theorem andreev_lb_of_shrinkage {k m : Nat} (hk : 4 ≤ k) {p F C : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hF : 0 < F)
    (hshrink : ∀ g : (Fin (k * m) → Bool) → Bool,
      restrExpect p (fun ρ => (minLeafSize (restrictEval g ρ) : ℝ)) ≤
        F * (minLeafSize g : ℝ) + C) :
    (((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ) * (1 - (k : ℝ) * (1 - p) ^ m) - C) / F ≤
      (minLeafSize (andreevFn k m) : ℝ) := by
  obtain ⟨xStar, hxStar⟩ := exists_hard_truthTable hk
  have hmarkov :
      (((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ)) * restrProb p (BlocksSurvive k m) ≤
      restrExpect p (fun ρ => (minLeafSize (restrictEval (andreevFixed k m xStar) ρ) : ℝ)) := by
    apply mul_restrProb_le_restrExpect hp0 hp1 (fun _ => Nat.cast_nonneg _)
    intro ρ hsurv
    exact_mod_cast le_trans hxStar (andreev_minLeafSize_ge_of_blocksSurvive xStar hsurv)
  have hsurv := andreev_block_survival_prob (k := k) (m := m) hp0 hp1
  have hsh := hshrink (andreevFixed k m xStar)
  have hfix : (minLeafSize (andreevFixed k m xStar) : ℝ) ≤ (minLeafSize (andreevFn k m) : ℝ) := by
    exact_mod_cast minLeafSize_andreevFixed_le k m xStar
  have hS_nn : (0 : ℝ) ≤ ((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hF]
  nlinarith

/-- **Subbotovskaya (1961) Andreev `Ω(n^{5/2 - o(1)})` Lower Bound:**
Applying `andreev_lb_of_shrinkage` with `subbotovskaya_rp_shrinkage_of_ge_inv` yields an
unconditional `Ω(n^{5/2} / (log n)^{5/2})` De Morgan formula lower bound for `andreevFn`. -/
theorem subbotovskaya_andreev_lb {k m : Nat} (hk : 4 ≤ k)
    (hm : 4 * k ≤ m) :
    let p : ℝ := (Real.log (2 * (k : ℝ)) + 1) / (m : ℝ)
    (((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ) / 2 - 1) / (2 * p ^ ((3 : ℝ) / 2)) ≤
      (minLeafSize (andreevFn k m) : ℝ) := by
  intro p
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (2 * (k : ℝ)) := by
    apply Real.log_pos; exact_mod_cast (by omega : 1 < 2 * k)
  have hlog_le : Real.log (2 * (k : ℝ)) + 1 ≤ 2 * (k : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos h2k_pos
    linarith
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one hm_pos]
    have hm_ge : 4 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hkm_pos : 1 ≤ k * m := by nlinarith
  have hp_ge_inv : (1 : ℝ) / ((k * m : Nat) : ℝ) ≤ p := by
    dsimp only [p]
    have hkm : ((k * m : Nat) : ℝ) = (k : ℝ) * (m : ℝ) := by push_cast; rfl
    rw [hkm, div_le_div_iff₀ (mul_pos hk_pos hm_pos) hm_pos]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith
  have hpow_le : (1 - p) ^ m ≤ Real.exp (-(p * (m : ℝ))) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc (1 - p) ^ m
        ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
      _ = Real.exp ((m : ℝ) * (-p)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(p * (m : ℝ))) := by ring_nf
  have hpm : p * (m : ℝ) = Real.log (2 * (k : ℝ)) + 1 := by
    dsimp only [p]; field_simp
  have hexp_bound : (k : ℝ) * (1 - p) ^ m ≤ 1 / 2 := by
    have he1 : Real.exp (-(Real.log (2 * (k : ℝ)) + 1)) ≤ 1 / (2 * (k : ℝ)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log h2k_pos]
      have he : Real.exp (-1) ≤ 1 := by
        rw [Real.exp_le_one_iff]; norm_num
      have hinv_nn : 0 ≤ (2 * (k : ℝ))⁻¹ := by positivity
      calc (2 * (k : ℝ))⁻¹ * Real.exp (-1)
          ≤ (2 * (k : ℝ))⁻¹ * 1 := mul_le_mul_of_nonneg_left he hinv_nn
        _ = 1 / (2 * (k : ℝ)) := by ring
    calc (k : ℝ) * (1 - p) ^ m
        ≤ (k : ℝ) * Real.exp (-(p * (m : ℝ))) := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hk_pos)
      _ = (k : ℝ) * Real.exp (-(Real.log (2 * (k : ℝ)) + 1)) := by rw [hpm]
      _ ≤ (k : ℝ) * (1 / (2 * (k : ℝ))) := mul_le_mul_of_nonneg_left he1 (le_of_lt hk_pos)
      _ = 1 / 2 := by field_simp
  have hred := andreev_lb_of_shrinkage (k := k) (m := m) hk hp0 hp1
    (F := 2 * p ^ ((3 : ℝ) / 2)) (C := 1) (by positivity)
    (fun g => subbotovskaya_rp_shrinkage_of_ge_inv hkm_pos hp_ge_inv hp1 g)
  have hS_nn : (0 : ℝ) ≤ ((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ) := Nat.cast_nonneg _
  have hF_pos : 0 < 2 * p ^ ((3 : ℝ) / 2) := by positivity
  calc (((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ) / 2 - 1) / (2 * p ^ ((3 : ℝ) / 2))
      ≤ (((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ) * (1 - (k : ℝ) * (1 - p) ^ m) - 1) /
          (2 * p ^ ((3 : ℝ) / 2)) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hF_pos)
        nlinarith
    _ ≤ (minLeafSize (andreevFn k m) : ℝ) := hred

end PNP.Hastad98FormulaShrinkCore
