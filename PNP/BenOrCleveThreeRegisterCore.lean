/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Algebraic Formulas, Register Programs, and the Transvection Commutator Identity

This module sets up the objects of Ben-Or and Cleve, *Computing Algebraic Formulas Using a
Constant Number of Registers* (*STOC 1988*, pp. 254–257; *SIAM J. Comput.* 21(1):54–58, 1992),
over an arbitrary, possibly non-commutative, ring `R`:

1. **Algebraic formulas (`AlgFormula R ι`).** Trees built from constants `c : R`, variables
   `x_i` (`i : ι`), addition, negation, and *ordered* multiplication, with pointwise semantics
   `AlgFormula.eval`, gate count `size`, nesting `depth`, leaf count `leafCount`, and
   multiplicative nesting `mulDepth`. The usual `n`-variable case is `ι = Fin n`.

2. **Register programs (`SLP R ι w`, `ThreeRegSLP`, `TwoRegSLP`).** A program over `w`
   registers is a list of instructions `r_dst ← r_dst + α · r_src` with `dst ≠ src`, where
   the coefficient `α` is a constant, a variable `x_k`, or a negated variable `-x_k`
   (`Coef R ι`). `exec` runs a program on a register state `Fin w → R`.

3. **Transvections (`tv`).** `tv i j a = 1 + a · e_{i,j}` is the elementary matrix of the
   instruction `r_i ← r_i + a · r_j`. Over every ring we prove the additivity law
   `tv_mul_tv_same`, the inverse law `tv_mul_tv_neg`, and the commutator identity
   `sl3_commutator_identity`: for pairwise distinct `i, k, j`,
   `tv i k a * tv k j b * tv i k (-a) * tv k j (-b) = tv i j (a * b)`, with the product `a * b`
   in its original order even when `R` is non-commutative.

4. **Programs as matrix products (`slpMatrix`).** `exec_eq_slpMatrix_mulVec` shows that running
   a program equals multiplying the state by the product of its instruction matrices.

5. **Clean offset computation (`ComputesOffset`).** `ComputesOffset P i j f` says that `P` adds
   `f(x) · r_j` to register `r_i` and leaves every other register unchanged, for every input
   `x` and every initial state. It is equivalent to `slpMatrix P x = tv i j (f x)`
   (`computesOffset_iff_slpMatrix`). Offsets add under concatenation
   (`ComputesOffset.append`), and four offset programs arranged as a commutator compute a
   product (`ComputesOffset.commutator`). These are the two composition rules behind the
   Ben-Or–Cleve compiler in `PNP.BenOrCleveFormulaToSL3Compiler`.

## Conventions

Instruction lists are executed from head to tail. Consequently `slpMatrix (I :: P) x =
slpMatrix P x * instrMatrix I x`: later instructions multiply on the left, matching the
action of matrices on column vectors.
-/

namespace PNP.BenOrCleveThreeRegister

open Matrix

/-! ### 1. Algebraic formulas -/

/-- Algebraic formulas over a ring `R` with variables indexed by `ι`. Multiplication is
ordered, so the same syntax serves commutative and non-commutative rings. -/
inductive AlgFormula (R : Type*) (ι : Type*) : Type _ where
  -- Constant leaf `c`.
  | const (c : R) : AlgFormula R ι
  -- Variable leaf `x_i`.
  | var (i : ι) : AlgFormula R ι
  -- Addition gate `F + G`.
  | add (F G : AlgFormula R ι) : AlgFormula R ι
  -- Negation gate `-F`.
  | neg (F : AlgFormula R ι) : AlgFormula R ι
  -- Ordered multiplication gate `F * G`.
  | mul (F G : AlgFormula R ι) : AlgFormula R ι

namespace AlgFormula

variable {R : Type*} {ι : Type*}

/-- Pointwise evaluation of a formula at the input `x : ι → R`. -/
def eval [Ring R] (x : ι → R) : AlgFormula R ι → R
  | const c => c
  | var i => x i
  | add F G => F.eval x + G.eval x
  | neg F => -F.eval x
  | mul F G => F.eval x * G.eval x

/-- Gate count: every leaf and every gate counts `1`. -/
def size : AlgFormula R ι → ℕ
  | const _ => 1
  | var _ => 1
  | add F G => F.size + G.size + 1
  | neg F => F.size + 1
  | mul F G => F.size + G.size + 1

/-- Nesting depth: leaves have depth `0` and every gate (including negation) adds `1`. -/
def depth : AlgFormula R ι → ℕ
  | const _ => 0
  | var _ => 0
  | add F G => max F.depth G.depth + 1
  | neg F => F.depth + 1
  | mul F G => max F.depth G.depth + 1

/-- Number of leaves (constants and variables). -/
def leafCount : AlgFormula R ι → ℕ
  | const _ => 1
  | var _ => 1
  | add F G => F.leafCount + G.leafCount
  | neg F => F.leafCount
  | mul F G => F.leafCount + G.leafCount

/-- Multiplicative depth: the largest number of multiplication gates on a root-to-leaf path. -/
def mulDepth : AlgFormula R ι → ℕ
  | const _ => 0
  | var _ => 0
  | add F G => max F.mulDepth G.mulDepth
  | neg F => F.mulDepth
  | mul F G => max F.mulDepth G.mulDepth + 1

/-- Every formula has at least one leaf. -/
theorem leafCount_pos (F : AlgFormula R ι) : 0 < F.leafCount := by
  induction F with
  | const _ => simp [leafCount]
  | var _ => simp [leafCount]
  | add F G ihF _ => simp only [leafCount]; omega
  | neg F ihF => simpa [leafCount] using ihF
  | mul F G ihF _ => simp only [leafCount]; omega

/-- A formula of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth (F : AlgFormula R ι) : F.leafCount ≤ 2 ^ F.depth := by
  induction F with
  | const _ => simp [leafCount, depth]
  | var _ => simp [leafCount, depth]
  | add F G ihF ihG =>
      simp only [leafCount, depth, pow_succ]
      have h1 : 2 ^ F.depth ≤ 2 ^ max F.depth G.depth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h2 : 2 ^ G.depth ≤ 2 ^ max F.depth G.depth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      omega
  | neg F ihF =>
      simp only [leafCount, depth, pow_succ]
      omega
  | mul F G ihF ihG =>
      simp only [leafCount, depth, pow_succ]
      have h1 : 2 ^ F.depth ≤ 2 ^ max F.depth G.depth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h2 : 2 ^ G.depth ≤ 2 ^ max F.depth G.depth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      omega

/-- A formula of depth `d` has fewer than `2 ^ (d + 1)` gates: `size + 1 ≤ 2 ^ (depth + 1)`. -/
theorem size_add_one_le_two_pow (F : AlgFormula R ι) : F.size + 1 ≤ 2 ^ (F.depth + 1) := by
  induction F with
  | const _ => simp [size, depth]
  | var _ => simp [size, depth]
  | add F G ihF ihG =>
      simp only [size, depth, pow_succ] at *
      have h1 : 2 ^ F.depth ≤ 2 ^ max F.depth G.depth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h2 : 2 ^ G.depth ≤ 2 ^ max F.depth G.depth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      omega
  | neg F ihF =>
      simp only [size, depth, pow_succ] at *
      omega
  | mul F G ihF ihG =>
      simp only [size, depth, pow_succ] at *
      have h1 : 2 ^ F.depth ≤ 2 ^ max F.depth G.depth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h2 : 2 ^ G.depth ≤ 2 ^ max F.depth G.depth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      omega

/-- Multiplicative depth never exceeds depth. -/
theorem mulDepth_le_depth (F : AlgFormula R ι) : F.mulDepth ≤ F.depth := by
  induction F with
  | const _ => simp [mulDepth, depth]
  | var _ => simp [mulDepth, depth]
  | add F G ihF ihG => simp only [mulDepth, depth]; omega
  | neg F ihF => simp only [mulDepth, depth]; omega
  | mul F G ihF ihG => simp only [mulDepth, depth]; omega

end AlgFormula

/-! ### 2. Register programs -/

/-- Coefficients allowed in a single register instruction: a constant, a variable, or a negated
variable. -/
inductive Coef (R : Type*) (ι : Type*) : Type _ where
  -- Constant coefficient `c`.
  | const (c : R) : Coef R ι
  -- Variable coefficient `x_k`.
  | var (k : ι) : Coef R ι
  -- Negated variable coefficient `-x_k`.
  | negVar (k : ι) : Coef R ι

namespace Coef

variable {R : Type*} {ι : Type*}

/-- Value of a coefficient at the input `x`. -/
def eval [Ring R] (x : ι → R) : Coef R ι → R
  | const c => c
  | var k => x k
  | negVar k => -x k

end Coef

/-- One instruction `r_dst ← r_dst + coef · r_src` of a `w`-register program. The source and
destination registers must differ, so every instruction is invertible. -/
structure Instr (R : Type*) (ι : Type*) (w : ℕ) where
  -- Register that is updated.
  dst : Fin w
  -- Register that is read.
  src : Fin w
  -- The two registers differ.
  ne : dst ≠ src
  -- Coefficient multiplying the source register (on the left).
  coef : Coef R ι

/-- A straight-line program over `w` registers: a list of instructions executed head first. -/
abbrev SLP (R : Type*) (ι : Type*) (w : ℕ) : Type _ := List (Instr R ι w)

/-- Three-register straight-line programs, the model of Ben-Or and Cleve. -/
abbrev ThreeRegSLP (R : Type*) (ι : Type*) : Type _ := SLP R ι 3

/-- Two-register straight-line programs. -/
abbrev TwoRegSLP (R : Type*) (ι : Type*) : Type _ := SLP R ι 2

variable {R : Type*} {ι : Type*} {w : ℕ}

/-- Effect of one instruction on a register state at the input `x`. -/
def Instr.step [Ring R] (I : Instr R ι w) (x : ι → R) (r : Fin w → R) : Fin w → R :=
  Function.update r I.dst (r I.dst + I.coef.eval x * r I.src)

/-- Run a program on the register state `r` at the input `x`. -/
def exec [Ring R] : SLP R ι w → (ι → R) → (Fin w → R) → (Fin w → R)
  | [], _, r => r
  | I :: P, x, r => exec P x (I.step x r)

/-- Running an empty program leaves the state unchanged. -/
@[simp] theorem exec_nil [Ring R] (x : ι → R) (r : Fin w → R) :
    exec ([] : SLP R ι w) x r = r := rfl

/-- Running `I :: P` runs `I` and then `P`. -/
@[simp] theorem exec_cons [Ring R] (I : Instr R ι w) (P : SLP R ι w) (x : ι → R)
    (r : Fin w → R) : exec (I :: P) x r = exec P x (I.step x r) := rfl

/-- Running a concatenation runs the two halves in order. -/
theorem exec_append [Ring R] (P Q : SLP R ι w) (x : ι → R) (r : Fin w → R) :
    exec (P ++ Q) x r = exec Q x (exec P x r) := by
  induction P generalizing r with
  | nil => rfl
  | cons I P ih => simp [ih]

/-! ### 3. Transvections -/

/-- The elementary matrix `1 + a · e_{i,j}` of the instruction `r_i ← r_i + a · r_j`. For a
commutative ring this is Mathlib's `Matrix.transvection i j a`; here it is defined for every
ring. -/
def tv [Ring R] (i j : Fin w) (a : R) : Matrix (Fin w) (Fin w) R :=
  1 + Matrix.single i j a

/-- Action of a transvection on a state vector: it adds `a · r_j` to register `i`. -/
theorem tv_mulVec [Ring R] (i j : Fin w) (a : R) (r : Fin w → R) :
    tv i j a *ᵥ r = Function.update r i (r i + a * r j) := by
  rw [tv, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  funext t
  by_cases h : t = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Entries of a transvection with distinct indices. -/
theorem tv_apply [Ring R] (i j : Fin w) (a : R) (s t : Fin w) :
    tv i j a s t = (if s = t then 1 else 0) + (if i = s ∧ j = t then a else 0) := by
  simp [tv, Matrix.one_apply, Matrix.single]

/-- The transvection with coefficient `0` is the identity. -/
@[simp] theorem tv_zero [Ring R] (i j : Fin w) : tv i j (0 : R) = 1 := by
  simp [tv]

/-- **Additivity:** `tv i j a * tv i j b = tv i j (a + b)` for `i ≠ j`. -/
theorem tv_mul_tv_same [Ring R] {i j : Fin w} (h : i ≠ j) (a b : R) :
    tv i j a * tv i j b = tv i j (a + b) := by
  rw [Matrix.ext_iff_mulVec]
  intro r
  rw [← Matrix.mulVec_mulVec, tv_mulVec, tv_mulVec, tv_mulVec,
    Function.update_of_ne h.symm, Function.update_self, Function.update_idem]
  congr 1
  noncomm_ring

/-- **Inverse law:** `tv i j a * tv i j (-a) = 1` for `i ≠ j`. -/
theorem tv_mul_tv_neg [Ring R] {i j : Fin w} (h : i ≠ j) (a : R) :
    tv i j a * tv i j (-a) = 1 := by
  rw [tv_mul_tv_same h, add_neg_cancel, tv_zero]

/-- **Inverse law, reversed:** `tv i j (-a) * tv i j a = 1` for `i ≠ j`. -/
theorem tv_neg_mul_tv [Ring R] {i j : Fin w} (h : i ≠ j) (a : R) :
    tv i j (-a) * tv i j a = 1 := by
  rw [tv_mul_tv_same h, neg_add_cancel, tv_zero]

/-- **Commutator identity over every ring (`sl3_commutator_identity`).** For pairwise distinct
indices `i, k, j`,
`tv i k a * tv k j b * tv i k (-a) * tv k j (-b) = tv i j (a * b)`.
The product `a * b` keeps its order, so the identity holds verbatim over non-commutative rings.
For `w = 3` this is the commutator identity in `SL_3(R)` used by Ben-Or and Cleve. -/
theorem sl3_commutator_identity [Ring R] {i k j : Fin w} (hik : i ≠ k) (hkj : k ≠ j)
    (hij : i ≠ j) (a b : R) :
    tv i k a * tv k j b * tv i k (-a) * tv k j (-b) = tv i j (a * b) := by
  rw [Matrix.ext_iff_mulVec]
  intro r
  simp only [← Matrix.mulVec_mulVec, tv_mulVec]
  funext t
  simp only [Function.update_apply]
  split_ifs <;> subst_vars <;> first | (exfalso; simp_all; done) | noncomm_ring

/-! ### 4. Programs as matrix products -/

/-- Matrix of one instruction at the input `x`. -/
def instrMatrix [Ring R] (I : Instr R ι w) (x : ι → R) : Matrix (Fin w) (Fin w) R :=
  tv I.dst I.src (I.coef.eval x)

/-- Matrix of a whole program: the product of its instruction matrices, later instructions on
the left. -/
def slpMatrix [Ring R] : SLP R ι w → (ι → R) → Matrix (Fin w) (Fin w) R
  | [], _ => 1
  | I :: P, x => slpMatrix P x * instrMatrix I x

/-- The empty program has the identity matrix. -/
@[simp] theorem slpMatrix_nil [Ring R] (x : ι → R) :
    slpMatrix ([] : SLP R ι w) x = 1 := rfl

/-- Matrix of `I :: P`. -/
@[simp] theorem slpMatrix_cons [Ring R] (I : Instr R ι w) (P : SLP R ι w) (x : ι → R) :
    slpMatrix (I :: P) x = slpMatrix P x * instrMatrix I x := rfl

/-- One instruction step is multiplication by its matrix. -/
theorem Instr.step_eq_mulVec [Ring R] (I : Instr R ι w) (x : ι → R) (r : Fin w → R) :
    I.step x r = instrMatrix I x *ᵥ r := by
  rw [instrMatrix, tv_mulVec]; rfl

/-- **Execution is matrix-vector multiplication:** `exec P x r = slpMatrix P x *ᵥ r`. -/
theorem exec_eq_slpMatrix_mulVec [Ring R] (P : SLP R ι w) (x : ι → R) (r : Fin w → R) :
    exec P x r = slpMatrix P x *ᵥ r := by
  induction P generalizing r with
  | nil => simp
  | cons I P ih => rw [exec_cons, ih, Instr.step_eq_mulVec, slpMatrix_cons,
      Matrix.mulVec_mulVec]

/-- The matrix of a concatenation is the product of the matrices, second program on the left. -/
theorem slpMatrix_append [Ring R] (P Q : SLP R ι w) (x : ι → R) :
    slpMatrix (P ++ Q) x = slpMatrix Q x * slpMatrix P x := by
  rw [Matrix.ext_iff_mulVec]
  intro r
  rw [← exec_eq_slpMatrix_mulVec, exec_append, exec_eq_slpMatrix_mulVec,
    exec_eq_slpMatrix_mulVec, Matrix.mulVec_mulVec]

/-! ### 5. Clean offset computation -/

/-- `ComputesOffset P i j f`: for every input `x` and every initial state `r`, running `P` adds
`f x * r j` to register `i` and leaves all other registers unchanged. -/
def ComputesOffset [Ring R] (P : SLP R ι w) (i j : Fin w) (f : (ι → R) → R) : Prop :=
  ∀ x r, exec P x r = Function.update r i (r i + f x * r j)

/-- `ComputesOffset P i j f` holds exactly when the matrix of `P` at every input `x` is the
transvection `tv i j (f x)`. -/
theorem computesOffset_iff_slpMatrix [Ring R] (P : SLP R ι w) (i j : Fin w)
    (f : (ι → R) → R) :
    ComputesOffset P i j f ↔ ∀ x, slpMatrix P x = tv i j (f x) := by
  constructor
  · intro h x
    rw [Matrix.ext_iff_mulVec]
    intro r
    rw [← exec_eq_slpMatrix_mulVec, h, tv_mulVec]
  · intro h x r
    rw [exec_eq_slpMatrix_mulVec, h, tv_mulVec]

/-- Offsets are insensitive to how the offset function is written. -/
theorem ComputesOffset.congr [Ring R] {P : SLP R ι w} {i j : Fin w} {f g : (ι → R) → R}
    (h : ComputesOffset P i j f) (hfg : ∀ x, f x = g x) : ComputesOffset P i j g := by
  intro x r; rw [h, hfg]

/-- A single instruction computes the offset given by its coefficient. -/
theorem computesOffset_single [Ring R] (I : Instr R ι w) :
    ComputesOffset [I] I.dst I.src (fun x => I.coef.eval x) := by
  intro x r; rfl

/-- **Addition rule:** concatenating programs for offsets `f` and `g` (same `i ≠ j`) computes
the offset `f + g`. -/
theorem ComputesOffset.append [Ring R] {P Q : SLP R ι w} {i j : Fin w} (hij : i ≠ j)
    {f g : (ι → R) → R} (hP : ComputesOffset P i j f) (hQ : ComputesOffset Q i j g) :
    ComputesOffset (P ++ Q) i j (fun x => f x + g x) := by
  intro x r
  rw [exec_append, hP, hQ, Function.update_self, Function.update_of_ne hij.symm,
    Function.update_idem, add_mul, add_assoc]

/-- **Multiplication rule (commutator).** For pairwise distinct `i, k, j`, if `P₁, P₂, P₃, P₄`
compute the offsets `-a` on `(i, k)`, `b` on `(k, j)`, `a` on `(i, k)`, and `-b` on `(k, j)`,
then running them in this order computes the offset `a * b` on `(i, j)`, restoring the scratch
register `k`. -/
theorem ComputesOffset.commutator [Ring R] {P₁ P₂ P₃ P₄ : SLP R ι w} {i k j : Fin w}
    (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) {a b : (ι → R) → R}
    (h₁ : ComputesOffset P₁ i k (fun x => -a x)) (h₂ : ComputesOffset P₂ k j b)
    (h₃ : ComputesOffset P₃ i k a) (h₄ : ComputesOffset P₄ k j (fun x => -b x)) :
    ComputesOffset (P₁ ++ P₂ ++ P₃ ++ P₄) i j (fun x => a x * b x) := by
  intro x r
  rw [exec_append, exec_append, exec_append, h₁, h₂, h₃, h₄]
  clear h₁ h₂ h₃ h₄
  funext t
  simp only [Function.update_apply]
  split_ifs <;> subst_vars <;> first | (exfalso; simp_all; done) | noncomm_ring

end PNP.BenOrCleveThreeRegister
