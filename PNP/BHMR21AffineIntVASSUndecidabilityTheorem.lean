/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.Dioph
import Mathlib.Computability.Halting
import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PNP.Minsky61TwoCounterUniversalCore

/-!
# Blondin–Haase–Mazowiecki–Raskin (2021): Monogenic Affine `ℤ`-VASS Reachability Undecidability

This module gives an unconditional, kernel-checked formalization of the undecidability of the
reachability problem for **monogenic affine `ℤ`-VASS** (Michael Blondin, Christoph Haase,
Filip Mazowiecki, and Mikhail Raskin, *Affine Extensions of Integer Vector Addition Systems with
States*, Logical Methods in Computer Science **17**(3:1), 2021, `doi:10.46298/lmcs-17(3:1)2021`).

## Main Components

1. **Monogenic Affine `ℤ`-VASS & Nonnegative Quadratic Squaring Matrix (`Transition`,
   `Configuration`, `Step`, `Reachable`, `IsMonogenic`, `sqMatrix`, `sqMatrix_pow_unit`):**
   Every transition carries an affine update `v ↦ M v + b` over `ℤ^d`, and a system is monogenic
   when every transition matrix is a nonnegative integer power `A ^ n` of a single generator `A`.
   The nonnegative upper-triangular matrix `sqMatrix = [[1, 2, 1], [0, 1, 1], [0, 0, 1]]` satisfies
   `sqMatrix ^ k · [0, 0, 1]^T = [k^2, k, 1]^T` for every `k : ℕ`, while fixing frozen blocks
   `sqMatrix · [a, 0, 0]^T = [a, 0, 0]^T`.
2. **Quadratic Diophantine Systems to Monogenic Affine `ℤ`-VASS (`QuadDiophSystem`,
   `quadVASS`, `quadVASS_isMonogenic`, `quadSystem_iff_reachable`):**
   Compiles any single-parameter system of linear-plus-quadratic Diophantine equations over `ℕ`
   into a fixed monogenic affine `ℤ`-VASS using only `A^0 = I` and `A^1 = A` (block-diagonal
   copies of `sqMatrix` plus identity on equation accumulators). Exact bidirectional reachability
   holds because the target zero constraint on linear coordinates retroactively forces every
   linear loop count `u_i = k_i`, freezing block `i` under all subsequent `A` iterations and
   forcing `v_i = k_i^2`.
3. **Arbitrary `Poly` to `QuadDiophSystem` (`poly_to_quadSystem`, `dioph_to_monogenicVASS`):**
   Compiles any multivariate integer polynomial `Poly` into a `QuadDiophSystem` by
   structural induction (representing signed values as `z_+ - z_-` with `z_+, z_- ∈ ℕ` and
   eliminating multiplication via `2 * u * v = (u + v)^2 - u^2 - v^2`).
4. **Jones–Matiyasevich (1984) Diophantine Arithmetization of `2`-Counter Minsky Halting
   (`choose_dioph`, `bitMask_dioph`, `minsky2CM_halting_dioph`):**
   Builds `choose` and bitwise masking `a ≼ b` (via Mathlib's `Dioph.pow_dioph` and Lucas's
   theorem mod `2`), then encodes full halting computations of any `Minsky2CM` in base `Q = 2^(m+1)`
   without carries or bounded universal quantifiers.
5. **Fixed-Polynomial Hilbert 10 & Monogenic Affine `ℤ`-VASS Undecidability
   (`hilbert10_fixed_poly_undecidable`, `monogenic_reachability_undecidable`,
   `bhmr21_monogenic_affine_vass_undecidability_main`):**
   Combines `minsky2CM_halting_dioph` with `PNP.Minsky61.exists_universal_two_counter` to prove
   that there exists a fixed monogenic affine `ℤ`-VASS `(d, q, T)` (`0 < d`) whose reachability
   relation on `Configuration d q × Configuration d q` is undecidable (`¬ ComputablePred`).
-/

namespace PNP.BHMR21AffineIntVASSUndecidability

open Matrix
open PNP.Minsky61

/-! ## Section 1: Monogenic Affine `ℤ`-VASS and Quadratic Squaring Matrix -/

/-- A transition in an affine `ℤ`-VASS of dimension `d` with `q` control states:
from control state `src` to `dst`, applying the affine update `v ↦ mat · v + vec`. -/
structure Transition (d q : ℕ) where
  -- Source control state.
  src : Fin q
  -- Destination control state.
  dst : Fin q
  -- Linear update matrix in `ℤ^{d × d}`.
  mat : Matrix (Fin d) (Fin d) ℤ
  -- Translation vector in `ℤ^d`.
  vec : Fin d → ℤ
  deriving DecidableEq

/-- A configuration `(state, counterVector)` of a `d`-dimensional `q`-state affine `ℤ`-VASS. -/
abbrev Configuration (d q : ℕ) := Fin q × (Fin d → ℤ)

/-- Single-step transition relation of an affine `ℤ`-VASS defined by finite transition set `T`. -/
def Step {d q : ℕ} (T : Finset (Transition d q)) (c c' : Configuration d q) : Prop :=
  ∃ t ∈ T, t.src = c.1 ∧ t.dst = c'.1 ∧ c'.2 = t.mat.mulVec c.2 + t.vec

/-- Multi-step reachability relation of an affine `ℤ`-VASS: reflexive-transitive closure of `Step`. -/
def Reachable {d q : ℕ} (T : Finset (Transition d q)) :
    Configuration d q → Configuration d q → Prop :=
  Relation.ReflTransGen (Step T)

/-- An affine `ℤ`-VASS `T` is **monogenic** if all its transition matrices are nonnegative integer
powers `A ^ n` of a single matrix `A ∈ ℤ^{d × d}`. -/
def IsMonogenic {d q : ℕ} (T : Finset (Transition d q)) : Prop :=
  ∃ A : Matrix (Fin d) (Fin d) ℤ, ∀ t ∈ T, ∃ n : ℕ, t.mat = A ^ n

/-- Reflexivity of `Reachable`. -/
theorem reachable_refl {d q : ℕ} (T : Finset (Transition d q)) (c : Configuration d q) :
    Reachable T c c :=
  Relation.ReflTransGen.refl

/-- Transitivity of `Reachable`. -/
theorem reachable_trans {d q : ℕ} {T : Finset (Transition d q)} {c₁ c₂ c₃ : Configuration d q}
    (h₁ : Reachable T c₁ c₂) (h₂ : Reachable T c₂ c₃) : Reachable T c₁ c₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Single step implies reachability. -/
theorem reachable_single {d q : ℕ} {T : Finset (Transition d q)} {c₁ c₂ : Configuration d q}
    (h : Step T c₁ c₂) : Reachable T c₁ c₂ :=
  Relation.ReflTransGen.single h

/-- The nonnegative `3 × 3` upper-triangular squaring matrix `[[1, 2, 1], [0, 1, 1], [0, 0, 1]]`
(Blondin–Haase–Mazowiecki–Raskin 2021). -/
def sqMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![1, 2, 1],
    ![0, 1, 1],
    ![0, 0, 1]]

/-- Every entry of `sqMatrix` is nonnegative. -/
theorem sqMatrix_nonneg (i j : Fin 3) : 0 ≤ sqMatrix i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Exact single-step action of `sqMatrix` on `![a, b, c]`. -/
theorem sqMatrix_mulVec (a b c : ℤ) :
    sqMatrix.mulVec ![a, b, c] = ![a + 2 * b + c, b + c, c] := by
  funext i; unfold Matrix.mulVec dotProduct; rw [Fin.sum_univ_three]
  have h00 : sqMatrix 0 0 = 1 := rfl; have h01 : sqMatrix 0 1 = 2 := rfl; have h02 : sqMatrix 0 2 = 1 := rfl
  have h10 : sqMatrix 1 0 = 0 := rfl; have h11 : sqMatrix 1 1 = 1 := rfl; have h12 : sqMatrix 1 2 = 1 := rfl
  have h20 : sqMatrix 2 0 = 0 := rfl; have h21 : sqMatrix 2 1 = 0 := rfl; have h22 : sqMatrix 2 2 = 1 := rfl
  fin_cases i
  · change sqMatrix 0 0 * a + sqMatrix 0 1 * b + sqMatrix 0 2 * c = a + 2 * b + c
    rw [h00, h01, h02]; ring
  · change sqMatrix 1 0 * a + sqMatrix 1 1 * b + sqMatrix 1 2 * c = b + c
    rw [h10, h11, h12]; ring
  · change sqMatrix 2 0 * a + sqMatrix 2 1 * b + sqMatrix 2 2 * c = c
    rw [h20, h21, h22]; ring

/-- Freezing property: once linear and unit coordinates vanish, `sqMatrix` fixes `![a, 0, 0]`. -/
theorem sqMatrix_mulVec_frozen (a : ℤ) :
    sqMatrix.mulVec ![a, 0, 0] = ![a, 0, 0] := by
  rw [sqMatrix_mulVec]
  funext i; fin_cases i <;> simp

/-- Exact `k`-th iterate of `sqMatrix` on an arbitrary vector `![a, b, c]`:
`sqMatrix ^ k · ![a, b, c] = ![a + 2*k*b + k^2*c, b + k*c, c]`. -/
theorem sqMatrix_pow_mulVec (k : ℕ) (a b c : ℤ) :
    (sqMatrix ^ k).mulVec ![a, b, c] =
      ![a + 2 * (k : ℤ) * b + (k : ℤ) ^ 2 * c, b + (k : ℤ) * c, c] := by
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero]
    funext i; fin_cases i <;> simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, sqMatrix_mulVec]
    funext i
    fin_cases i
    · simp; ring
    · simp; ring
    · simp

/-- **Core BHMR '21 Squaring Identity:** `sqMatrix ^ k · ![0, 0, 1] = ![k^2, k, 1]`. -/
theorem sqMatrix_pow_unit (k : ℕ) :
    (sqMatrix ^ k).mulVec ![0, 0, 1] = ![(k : ℤ) ^ 2, (k : ℤ), 1] := by
  rw [sqMatrix_pow_mulVec]
  funext i; fin_cases i <;> simp

/-- Concrete numerical witness for `k = 3`: `sqMatrix ^ 3 · ![0, 0, 1] = ![9, 3, 1]`. -/
theorem sqMatrix_pow_3 :
    (sqMatrix ^ 3).mulVec ![0, 0, 1] = ![9, 3, 1] := by
  simpa using sqMatrix_pow_unit 3

/-! ## Section 2: Quadratic Diophantine Systems to Monogenic Affine `ℤ`-VASS -/

/-- A single-parameter system of `s` linear-plus-quadratic Diophantine equations over `r` natural
number unknowns `y : Fin r → ℕ`:
`constTerm e + paramCoeff e * n + ∑ i, (linCoeff e i * y i + sqCoeff e i * (y i)^2) = 0`. -/
structure QuadDiophSystem (r s : ℕ) where
  -- Linear coefficients `a_{e, i}` multiplying `y_i`.
  linCoeff : Fin s → Fin r → ℤ
  -- Quadratic coefficients `b_{e, i}` multiplying `y_i^2`.
  sqCoeff : Fin s → Fin r → ℤ
  -- Linear coefficient multiplying the input parameter `n : ℕ`.
  paramCoeff : Fin s → ℤ
  -- Constant term `c_e` in equation `e`.
  constTerm : Fin s → ℤ

/-- Solution predicate for `QuadDiophSystem r s` at parameter `n : ℕ`. -/
def QuadDiophSystem.Solves {r s : ℕ} (Q : QuadDiophSystem r s) (n : ℕ) : Prop :=
  ∃ y : Fin r → ℕ, ∀ e : Fin s,
    Q.constTerm e + Q.paramCoeff e * (n : ℤ) +
      ∑ i : Fin r, (Q.linCoeff e i * (y i : ℤ) + Q.sqCoeff e i * (y i : ℤ) ^ 2) = 0

section QuadToVASS

variable {r s : ℕ}

/-- Coordinate index of the `sq_i` register for variable `i : Fin r` in `Fin (3 * r + s)`. -/
def sqIdx (i : Fin r) : Fin (3 * r + s) := ⟨3 * i.val, by omega⟩

/-- Coordinate index of the `lin_i` register for variable `i : Fin r` in `Fin (3 * r + s)`. -/
def linIdx (i : Fin r) : Fin (3 * r + s) := ⟨3 * i.val + 1, by omega⟩

/-- Coordinate index of the `one_i` register for variable `i : Fin r` in `Fin (3 * r + s)`. -/
def oneIdx (i : Fin r) : Fin (3 * r + s) := ⟨3 * i.val + 2, by omega⟩

/-- Coordinate index of the equation accumulator `acc_e` for `e : Fin s` in `Fin (3 * r + s)`. -/
def eqIdx (e : Fin s) : Fin (3 * r + s) := ⟨3 * r + e.val, by omega⟩

/-- Standard basis vector `e_idx : Fin d → ℤ` with `1` at `idx` and `0` elsewhere. -/
def basisVec {d : ℕ} (idx : Fin d) : Fin d → ℤ :=
  fun k => if k = idx then 1 else 0

/-- Generator matrix `A ∈ ℤ^{(3r+s) × (3r+s)}`: block-diagonal `sqMatrix` on each triple
`(sqIdx i, linIdx i, oneIdx i)` and identity on all equation accumulators `eqIdx e`. -/
def quadGenMat (r s : ℕ) : Matrix (Fin (3 * r + s)) (Fin (3 * r + s)) ℤ :=
  fun row col =>
    if row.val < 3 * r ∧ col.val < 3 * r ∧ row.val / 3 = col.val / 3 then
      sqMatrix ⟨row.val % 3, Nat.mod_lt _ (by omega)⟩ ⟨col.val % 3, Nat.mod_lt _ (by omega)⟩
    else if row = col then
      1
    else
      0

/-- Helper: action of `quadGenMat r s` on coordinate `3 * i + o` (`o < 3`). -/
private theorem quadGenMat_mulVec_block (x : Fin (3 * r + s) → ℤ) (i : Fin r) (o : Fin 3) :
    (quadGenMat r s).mulVec x ⟨3 * i.val + o.val, by omega⟩ =
      sqMatrix o 0 * x (sqIdx i) + sqMatrix o 1 * x (linIdx i) + sqMatrix o 2 * x (oneIdx i) := by
  unfold Matrix.mulVec dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ ({sqIdx (s := s) i, linIdx (s := s) i, oneIdx (s := s) i}))]
  · have h12 : sqIdx (s := s) i ≠ linIdx (s := s) i := fun h => by
      have := congrArg Fin.val h; simp [sqIdx, linIdx] at this
    have h13 : sqIdx (s := s) i ≠ oneIdx (s := s) i := fun h => by
      have := congrArg Fin.val h; simp [sqIdx, oneIdx] at this
    have h23 : linIdx (s := s) i ≠ oneIdx (s := s) i := fun h => by
      have := congrArg Fin.val h; simp [linIdx, oneIdx] at this
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    have hq : ∀ c : Fin 3,
        quadGenMat r s ⟨3 * i.val + o.val, by omega⟩ ⟨3 * i.val + c.val, by omega⟩ = sqMatrix o c := by
      intro c; unfold quadGenMat
      have hcond : 3 * i.val + o.val < 3 * r ∧ 3 * i.val + c.val < 3 * r ∧
          (3 * i.val + o.val) / 3 = (3 * i.val + c.val) / 3 := by omega
      simp only [hcond, and_self, ↓reduceIte]
      congr 1 <;> apply Fin.ext <;> dsimp <;> omega
    have h0 : quadGenMat r s ⟨3 * i.val + o.val, by omega⟩ (sqIdx i) = sqMatrix o 0 := by
      simpa [sqIdx] using hq 0
    have h1 : quadGenMat r s ⟨3 * i.val + o.val, by omega⟩ (linIdx i) = sqMatrix o 1 := by
      simpa [linIdx] using hq 1
    have h2 : quadGenMat r s ⟨3 * i.val + o.val, by omega⟩ (oneIdx i) = sqMatrix o 2 := by
      simpa [oneIdx] using hq 2
    dsimp only; rw [h0, h1, h2]; ring
  · intro col _ hcol
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcol
    have hne : col.val ≠ 3 * i.val ∧ col.val ≠ 3 * i.val + 1 ∧ col.val ≠ 3 * i.val + 2 :=
      ⟨fun h => hcol.1 (Fin.ext h), fun h => hcol.2.1 (Fin.ext h), fun h => hcol.2.2 (Fin.ext h)⟩
    have hzero : quadGenMat r s ⟨3 * i.val + o.val, by omega⟩ col = 0 := by
      unfold quadGenMat; split_ifs with h1 h2
      · exfalso; dsimp only at h1; omega
      · exfalso; have := congrArg Fin.val h2; dsimp at this; omega
      · rfl
    simp [hzero]

/-- Exact action of `quadGenMat r s` on `sqIdx i`. -/
theorem quadGenMat_mulVec_sq (x : Fin (3 * r + s) → ℤ) (i : Fin r) :
    (quadGenMat r s).mulVec x (sqIdx i) = x (sqIdx i) + 2 * x (linIdx i) + x (oneIdx i) := by
  have h := quadGenMat_mulVec_block x i 0
  have h0 : sqMatrix 0 0 = 1 := rfl; have h1 : sqMatrix 0 1 = 2 := rfl; have h2 : sqMatrix 0 2 = 1 := rfl
  rw [h0, h1, h2] at h
  have h' : (quadGenMat r s).mulVec x (sqIdx i) = 1 * x (sqIdx i) + 2 * x (linIdx i) + 1 * x (oneIdx i) := h
  rw [h']; ring

/-- Exact action of `quadGenMat r s` on `linIdx i`. -/
theorem quadGenMat_mulVec_lin (x : Fin (3 * r + s) → ℤ) (i : Fin r) :
    (quadGenMat r s).mulVec x (linIdx i) = x (linIdx i) + x (oneIdx i) := by
  have h := quadGenMat_mulVec_block x i 1
  have h0 : sqMatrix 1 0 = 0 := rfl; have h1 : sqMatrix 1 1 = 1 := rfl; have h2 : sqMatrix 1 2 = 1 := rfl
  rw [h0, h1, h2] at h
  have h' : (quadGenMat r s).mulVec x (linIdx i) = 0 * x (sqIdx i) + 1 * x (linIdx i) + 1 * x (oneIdx i) := h
  rw [h']; ring

/-- Exact action of `quadGenMat r s` on `oneIdx i`. -/
theorem quadGenMat_mulVec_one (x : Fin (3 * r + s) → ℤ) (i : Fin r) :
    (quadGenMat r s).mulVec x (oneIdx i) = x (oneIdx i) := by
  have h := quadGenMat_mulVec_block x i 2
  have h0 : sqMatrix 2 0 = 0 := rfl; have h1 : sqMatrix 2 1 = 0 := rfl; have h2 : sqMatrix 2 2 = 1 := rfl
  rw [h0, h1, h2] at h
  have h' : (quadGenMat r s).mulVec x (oneIdx i) = 0 * x (sqIdx i) + 0 * x (linIdx i) + 1 * x (oneIdx i) := h
  rw [h']; ring

/-- Exact action of `quadGenMat r s` on equation accumulator `eqIdx e`: identity. -/
theorem quadGenMat_mulVec_eq (x : Fin (3 * r + s) → ℤ) (e : Fin s) :
    (quadGenMat r s).mulVec x (eqIdx e) = x (eqIdx e) := by
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single (eqIdx (r := r) e)]
  · have hlt : ¬ (eqIdx (r := r) e).val < 3 * r := by simp [eqIdx]
    simp [quadGenMat, hlt]
  · intro col _ hne
    have hlt : ¬ (eqIdx (r := r) e).val < 3 * r := by simp [eqIdx]
    have hne' : eqIdx (r := r) e ≠ col := hne.symm
    simp [quadGenMat, hlt, hne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Iterated action of `quadGenMat r s` (`k` applications) on all four coordinate families. -/
theorem quadGenMat_pow_mulVec_coords (k : ℕ) (x : Fin (3 * r + s) → ℤ) :
    (∀ i : Fin r, ((quadGenMat r s) ^ k).mulVec x (sqIdx i) =
      x (sqIdx i) + 2 * (k : ℤ) * x (linIdx i) + (k : ℤ) ^ 2 * x (oneIdx i)) ∧
    (∀ i : Fin r, ((quadGenMat r s) ^ k).mulVec x (linIdx i) =
      x (linIdx i) + (k : ℤ) * x (oneIdx i)) ∧
    (∀ i : Fin r, ((quadGenMat r s) ^ k).mulVec x (oneIdx i) = x (oneIdx i)) ∧
    (∀ e : Fin s, ((quadGenMat r s) ^ k).mulVec x (eqIdx e) = x (eqIdx e)) := by
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero]
    exact ⟨fun _ => by ring, fun _ => by ring, fun _ => trivial, fun _ => trivial⟩
  | succ k ih =>
    obtain ⟨ih_sq, ih_lin, ih_one, ih_eq⟩ := ih
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun e => ?_⟩
    · rw [pow_succ', ← Matrix.mulVec_mulVec, quadGenMat_mulVec_sq, ih_sq, ih_lin, ih_one]
      push_cast; ring
    · rw [pow_succ', ← Matrix.mulVec_mulVec, quadGenMat_mulVec_lin, ih_lin, ih_one]
      push_cast; ring
    · rw [pow_succ', ← Matrix.mulVec_mulVec, quadGenMat_mulVec_one, ih_one]
    · rw [pow_succ', ← Matrix.mulVec_mulVec, quadGenMat_mulVec_eq, ih_eq]

/-- Linear-drain self-loop vector for variable `i`: decrements `lin_i` by `1` and adds `linCoeff e i`
to each equation accumulator `acc_e`. -/
def linLoopVec (Q : QuadDiophSystem r s) (i : Fin r) : Fin (3 * r + s) → ℤ :=
  fun k =>
    if k = linIdx i then -1
    else if h : 3 * r ≤ k.val then Q.linCoeff ⟨k.val - 3 * r, by omega⟩ i
    else 0

/-- Quadratic-drain self-loop vector for variable `i`: decrements `sq_i` by `1` and adds `sqCoeff e i`
to each equation accumulator `acc_e`. -/
def sqLoopVec (Q : QuadDiophSystem r s) (i : Fin r) : Fin (3 * r + s) → ℤ :=
  fun k =>
    if k = sqIdx i then -1
    else if h : 3 * r ≤ k.val then Q.sqCoeff ⟨k.val - 3 * r, by omega⟩ i
    else 0

/-- The 7 transitions belonging to phase `i : Fin r` of the monogenic affine `ℤ`-VASS for `Q`. -/
def phaseTransitions (Q : QuadDiophSystem r s) (i : Fin r) :
    List (Transition (3 * r + s) (4 * r + 1)) :=
  [ { src := ⟨4 * i.val, by omega⟩, dst := ⟨4 * i.val + 1, by omega⟩,
      mat := 1, vec := basisVec (oneIdx i) },
    { src := ⟨4 * i.val + 1, by omega⟩, dst := ⟨4 * i.val + 1, by omega⟩,
      mat := quadGenMat r s, vec := 0 },
    { src := ⟨4 * i.val + 1, by omega⟩, dst := ⟨4 * i.val + 2, by omega⟩,
      mat := 1, vec := -basisVec (oneIdx i) },
    { src := ⟨4 * i.val + 2, by omega⟩, dst := ⟨4 * i.val + 2, by omega⟩,
      mat := 1, vec := linLoopVec Q i },
    { src := ⟨4 * i.val + 2, by omega⟩, dst := ⟨4 * i.val + 3, by omega⟩,
      mat := 1, vec := 0 },
    { src := ⟨4 * i.val + 3, by omega⟩, dst := ⟨4 * i.val + 3, by omega⟩,
      mat := 1, vec := sqLoopVec Q i },
    { src := ⟨4 * i.val + 3, by omega⟩, dst := ⟨4 * i.val + 4, by omega⟩,
      mat := 1, vec := 0 } ]

/-- Finite transition set of the monogenic affine `ℤ`-VASS compiled from `Q : QuadDiophSystem r s`. -/
def quadVASS (Q : QuadDiophSystem r s) : Finset (Transition (3 * r + s) (4 * r + 1)) :=
  (Finset.univ : Finset (Fin r)).biUnion fun i => (phaseTransitions Q i).toFinset

/-- Every transition in `quadVASS Q` uses either `(quadGenMat r s)^0 = 1` or `(quadGenMat r s)^1`;
hence `quadVASS Q` is unconditionally **monogenic**. -/
theorem quadVASS_isMonogenic (Q : QuadDiophSystem r s) : IsMonogenic (quadVASS Q) := by
  refine ⟨quadGenMat r s, fun t ht => ?_⟩
  simp only [quadVASS, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    phaseTransitions, List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨i, ht⟩ := ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩

/-- Initial configuration `quadInitCfg Q n`: state `0`, all variable triples `0`, and each equation
accumulator `acc_e` initialized to `Q.constTerm e + Q.paramCoeff e * n`. -/
def quadInitVec (Q : QuadDiophSystem r s) (n : ℕ) : Fin (3 * r + s) → ℤ :=
  fun k =>
    if h : 3 * r ≤ k.val then
      Q.constTerm ⟨k.val - 3 * r, by omega⟩ + Q.paramCoeff ⟨k.val - 3 * r, by omega⟩ * (n : ℤ)
    else 0

/-- Initial configuration for `quadVASS Q` at input `n : ℕ`. -/
def quadInitCfg (Q : QuadDiophSystem r s) (n : ℕ) : Configuration (3 * r + s) (4 * r + 1) :=
  (⟨0, by omega⟩, quadInitVec Q n)

/-- Target configuration for `quadVASS Q`: terminal state `4 * r` with all coordinates `0`. -/
def quadTargetCfg (_Q : QuadDiophSystem r s) : Configuration (3 * r + s) (4 * r + 1) :=
  (⟨4 * r, by omega⟩, 0)

/-- Deterministic vector transformation effected by phase `i` with squaring count `k`, linear drain
count `u`, and quadratic drain count `v`. -/
def phaseTransform (Q : QuadDiophSystem r s) (i : Fin r) (k u v : ℕ)
    (x : Fin (3 * r + s) → ℤ) : Fin (3 * r + s) → ℤ :=
  ((quadGenMat r s) ^ k).mulVec (x + basisVec (oneIdx i)) +
    (-basisVec (oneIdx i)) + (u : ℤ) • linLoopVec Q i + (v : ℤ) • sqLoopVec Q i

/-- Helper: every transition in `quadVASS Q` has `src.val ≤ dst.val ≤ src.val + 1`. -/
theorem quadVASS_step_monotone {Q : QuadDiophSystem r s}
    {c c' : Configuration (3 * r + s) (4 * r + 1)}
    (h : Step (quadVASS Q) c c') : c.1.val ≤ c'.1.val ∧ c'.1.val ≤ c.1.val + 1 := by
  obtain ⟨t, ht, hsrc, hdst, _⟩ := h
  simp only [quadVASS, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    phaseTransitions, List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨i, ht⟩ := ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (have hs := congrArg Fin.val hsrc; have hd := congrArg Fin.val hdst; dsimp at hs hd; omega)

/-- Helper: along any `Reachable (quadVASS Q)` path, control state indices are nondecreasing. -/
theorem quadVASS_reachable_le {Q : QuadDiophSystem r s}
    {c c' : Configuration (3 * r + s) (4 * r + 1)}
    (h : Reachable (quadVASS Q) c c') : c.1.val ≤ c'.1.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (quadVASS_step_monotone hstep).1

/-- Helper: exact classification of outgoing steps from any state `4*i + offset` (`offset < 4`). -/
theorem quadVASS_step_from_phase {Q : QuadDiophSystem r s} (i : Fin r)
    {c c' : Configuration (3 * r + s) (4 * r + 1)}
    (h : Step (quadVASS Q) c c') :
    (c.1 = ⟨4 * i.val, by omega⟩ →
      c'.1 = ⟨4 * i.val + 1, by omega⟩ ∧ c'.2 = c.2 + basisVec (oneIdx i)) ∧
    (c.1 = ⟨4 * i.val + 1, by omega⟩ →
      (c'.1 = ⟨4 * i.val + 1, by omega⟩ ∧ c'.2 = (quadGenMat r s).mulVec c.2) ∨
      (c'.1 = ⟨4 * i.val + 2, by omega⟩ ∧ c'.2 = c.2 + -basisVec (oneIdx i))) ∧
    (c.1 = ⟨4 * i.val + 2, by omega⟩ →
      (c'.1 = ⟨4 * i.val + 2, by omega⟩ ∧ c'.2 = c.2 + linLoopVec Q i) ∨
      (c'.1 = ⟨4 * i.val + 3, by omega⟩ ∧ c'.2 = c.2)) ∧
    (c.1 = ⟨4 * i.val + 3, by omega⟩ →
      (c'.1 = ⟨4 * i.val + 3, by omega⟩ ∧ c'.2 = c.2 + sqLoopVec Q i) ∨
      (c'.1 = ⟨4 * i.val + 4, by omega⟩ ∧ c'.2 = c.2)) := by
  obtain ⟨t, ht, hsrc, hdst, hvec⟩ := h
  simp only [quadVASS, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    phaseTransitions, List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨j, ht⟩ := ht
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · rw [h0] at hsrc; have hs := congrArg Fin.val hsrc
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hs
    · have hij : j = i := Fin.ext (by omega); subst hij; exact ⟨hdst.symm, by simpa [Matrix.one_mulVec] using hvec⟩
    all_goals omega
  · rw [h1] at hsrc; have hs := congrArg Fin.val hsrc
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hs
    · omega
    · have hij : j = i := Fin.ext (by omega); subst hij; exact Or.inl ⟨hdst.symm, by simpa using hvec⟩
    · have hij : j = i := Fin.ext (by omega); subst hij
      exact Or.inr ⟨hdst.symm, by simpa [Matrix.one_mulVec] using hvec⟩
    all_goals omega
  · rw [h2] at hsrc; have hs := congrArg Fin.val hsrc
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hs
    · omega
    · omega
    · omega
    · have hij : j = i := Fin.ext (by omega); subst hij
      exact Or.inl ⟨hdst.symm, by simpa [Matrix.one_mulVec] using hvec⟩
    · have hij : j = i := Fin.ext (by omega); subst hij
      exact Or.inr ⟨hdst.symm, by simpa [Matrix.one_mulVec] using hvec⟩
    all_goals omega
  · rw [h3] at hsrc; have hs := congrArg Fin.val hsrc
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hs
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hij : j = i := Fin.ext (by omega); subst hij
      exact Or.inl ⟨hdst.symm, by simpa [Matrix.one_mulVec] using hvec⟩
    · have hij : j = i := Fin.ext (by omega); subst hij
      exact Or.inr ⟨hdst.symm, by simpa [Matrix.one_mulVec] using hvec⟩

/-- Helper: a single transition in `phaseTransitions Q i` belongs to `quadVASS Q`. -/
theorem mem_quadVASS_of_mem_phase {Q : QuadDiophSystem r s} {i : Fin r}
    {t : Transition (3 * r + s) (4 * r + 1)} (ht : t ∈ phaseTransitions Q i) :
    t ∈ quadVASS Q := by
  simp only [quadVASS, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  exact ⟨i, ht⟩

/-- Helper: reachability from state `q` to state `q' > q` must cross every intermediate state
`m` with `q ≤ m ≤ q'`. -/
theorem quadVASS_reachable_split {Q : QuadDiophSystem r s}
    {c₁ c₂ : Configuration (3 * r + s) (4 * r + 1)}
    (h : Reachable (quadVASS Q) c₁ c₂) (m : Fin (4 * r + 1))
    (hle₁ : c₁.1.val ≤ m.val) (hle₂ : m.val ≤ c₂.1.val) :
    ∃ v : Fin (3 * r + s) → ℤ,
      Reachable (quadVASS Q) c₁ (m, v) ∧ Reachable (quadVASS Q) (m, v) c₂ := by
  induction h with
  | refl =>
    have hm : c₁.1 = m := Fin.ext (by omega)
    exact ⟨c₁.2, by rw [← hm]; exact reachable_refl _ _, by rw [← hm]; exact reachable_refl _ _⟩
  | @tail b c hab hbc ih =>
    by_cases hbm : m.val ≤ b.1.val
    · obtain ⟨v, hv1, hv2⟩ := ih hbm
      exact ⟨v, hv1, reachable_trans hv2 (reachable_single hbc)⟩
    · have hstep := quadVASS_step_monotone hbc
      have hmc : m = c.1 := Fin.ext (by omega)
      exact ⟨c.2, by rw [hmc]; exact reachable_trans hab (reachable_single hbc),
        by rw [hmc]; exact reachable_refl _ _⟩

/-- Exact characterization of one complete phase `4*i → 4*i + 4` in `quadVASS Q`:
reachable iff `x' = phaseTransform Q i k u v x` for some loop counts `k u v : ℕ`. -/
theorem quadVASS_phase_iff (Q : QuadDiophSystem r s) (i : Fin r) (x x' : Fin (3 * r + s) → ℤ) :
    Reachable (quadVASS Q) (⟨4 * i.val, by omega⟩, x) (⟨4 * i.val + 4, by omega⟩, x') ↔
    ∃ k u v : ℕ, x' = phaseTransform Q i k u v x := by
  let s0 : Fin (4 * r + 1) := ⟨4 * i.val, by omega⟩
  let s1 : Fin (4 * r + 1) := ⟨4 * i.val + 1, by omega⟩
  let s2 : Fin (4 * r + 1) := ⟨4 * i.val + 2, by omega⟩
  let s3 : Fin (4 * r + 1) := ⟨4 * i.val + 3, by omega⟩
  let s4 : Fin (4 * r + 1) := ⟨4 * i.val + 4, by omega⟩
  have h1_loop : ∀ (a b : Fin (3 * r + s) → ℤ),
      Reachable (quadVASS Q) (s1, a) (s1, b) ↔ ∃ k : ℕ, b = ((quadGenMat r s) ^ k).mulVec a := by
    intro a b; constructor
    · intro h; generalize hc₁ : (s1, a) = c₁ at h; generalize hc₂ : (s1, b) = c₂ at h
      induction h generalizing b with
      | refl => rw [← hc₁] at hc₂; obtain ⟨_, rfl⟩ := Prod.mk.inj hc₂; exact ⟨0, by simp⟩
      | @tail mid fin h1m hmf ih =>
        subst hc₁ hc₂
        have hle1 := quadVASS_reachable_le h1m; have hle2 := (quadVASS_step_monotone hmf).1
        dsimp only at hle1 hle2
        have hmid_st : mid.1 = s1 := Fin.ext (by omega)
        obtain ⟨k, hk⟩ := ih mid.2 (Prod.ext hmid_st.symm rfl)
        rcases (quadVASS_step_from_phase i hmf).2.1 hmid_st with ⟨_, hvec⟩ | ⟨hne, _⟩
        · exact ⟨k + 1, by dsimp only at hvec; rw [hvec, hk, pow_succ', ← Matrix.mulVec_mulVec]⟩
        · have := congrArg Fin.val hne; simp [s1] at this
    · rintro ⟨k, rfl⟩; induction k with
      | zero => simpa using reachable_refl (quadVASS Q) (s1, a)
      | succ k ih =>
        refine reachable_trans ih (reachable_single ⟨{ src := s1, dst := s1, mat := quadGenMat r s, vec := 0 },
          mem_quadVASS_of_mem_phase (i := i) (by simp [phaseTransitions, s1]), rfl, rfl,
          by rw [pow_succ', ← Matrix.mulVec_mulVec, add_zero]⟩)
  have hadd_loop : ∀ (st : Fin (4 * r + 1)) (dv : Fin (3 * r + s) → ℤ),
      ({ src := st, dst := st, mat := 1, vec := dv } : Transition (3 * r + s) (4 * r + 1)) ∈ phaseTransitions Q i →
      (∀ {c c'}, Step (quadVASS Q) c c' → c.1 = st → c'.1 = st → c'.2 = c.2 + dv) →
      ∀ (a b : Fin (3 * r + s) → ℤ),
        Reachable (quadVASS Q) (st, a) (st, b) ↔ ∃ u : ℕ, b = a + (u : ℤ) • dv := by
    intro st dv hmem hstep a b; constructor
    · intro h; generalize hc₁ : (st, a) = c₁ at h; generalize hc₂ : (st, b) = c₂ at h
      induction h generalizing b with
      | refl => rw [← hc₁] at hc₂; obtain ⟨_, rfl⟩ := Prod.mk.inj hc₂; exact ⟨0, by simp⟩
      | @tail mid fin h1m hmf ih =>
        subst hc₁ hc₂
        have hle1 := quadVASS_reachable_le h1m; have hle2 := (quadVASS_step_monotone hmf).1
        dsimp only at hle1 hle2
        have hmid_st : mid.1 = st := Fin.ext (by omega)
        obtain ⟨u, hu⟩ := ih mid.2 (Prod.ext hmid_st.symm rfl)
        have hstep_eq := hstep hmf hmid_st rfl
        dsimp only at hstep_eq
        exact ⟨u + 1, by rw [hstep_eq, hu]; funext idx; simp; ring⟩
    · rintro ⟨u, rfl⟩; induction u with
      | zero => simpa using reachable_refl (quadVASS Q) (st, a)
      | succ u ih =>
        refine reachable_trans ih (reachable_single ⟨{ src := st, dst := st, mat := 1, vec := dv },
          mem_quadVASS_of_mem_phase hmem, rfl, rfl,
          by rw [Matrix.one_mulVec]; funext idx; simp; ring⟩)
  have h2_loop := hadd_loop s2 (linLoopVec Q i) (by simp [phaseTransitions, s2])
    (fun hmf hst hdst => by
      rcases (quadVASS_step_from_phase i hmf).2.2.1 hst with ⟨_, hv⟩ | ⟨hne, _⟩
      · exact hv
      · have := congrArg Fin.val (hdst.symm.trans hne); simp [s2] at this)
  have h3_loop := hadd_loop s3 (sqLoopVec Q i) (by simp [phaseTransitions, s3])
    (fun hmf hst hdst => by
      rcases (quadVASS_step_from_phase i hmf).2.2.2 hst with ⟨_, hv⟩ | ⟨hne, _⟩
      · exact hv
      · have := congrArg Fin.val (hdst.symm.trans hne); simp [s3] at this)
  have hcross : ∀ (sa sb : Fin (4 * r + 1)) (_ : sb.val = sa.val + 1) (va vb : Fin (3 * r + s) → ℤ),
      Reachable (quadVASS Q) (sa, va) (sb, vb) →
      ∃ m₁ m₂ : Fin (3 * r + s) → ℤ,
        Reachable (quadVASS Q) (sa, va) (sa, m₁) ∧ Step (quadVASS Q) (sa, m₁) (sb, m₂) ∧
        Reachable (quadVASS Q) (sb, m₂) (sb, vb) := by
    intro sa sb hsucc va vb h; generalize hc₁ : (sa, va) = c₁ at h; generalize hc₂ : (sb, vb) = c₂ at h
    induction h generalizing vb with
    | refl => rw [← hc₁] at hc₂; have := congrArg (fun c => c.1.val) hc₂; dsimp at this; omega
    | @tail mid fin hab hbc ih =>
      subst hc₁ hc₂
      have hle1 := quadVASS_reachable_le hab; have hle2 := (quadVASS_step_monotone hbc).1
      dsimp only at hle1 hle2
      by_cases hmb : mid.1 = sb
      · obtain ⟨m₁, m₂, h1, h2, h3⟩ := ih mid.2 (Prod.ext hmb.symm rfl)
        exact ⟨m₁, m₂, h1, h2, reachable_trans h3 (reachable_single hbc)⟩
      · have hma : mid.1 = sa := Fin.ext (by have : mid.1.val ≠ sb.val := fun h' => hmb (Fin.ext h'); omega)
        have hmid_eq : mid = (sa, mid.2) := Prod.ext hma rfl
        exact ⟨mid.2, vb, by rwa [← hmid_eq], by rwa [← hmid_eq], reachable_refl _ _⟩
  constructor
  · intro h
    obtain ⟨v1, h01, h14⟩ := quadVASS_reachable_split h s1 (by dsimp [s0, s1]; omega) (by dsimp [s1, s4]; omega)
    obtain ⟨v2, h12, h24⟩ := quadVASS_reachable_split h14 s2 (by dsimp [s1, s2]; omega) (by dsimp [s2, s4]; omega)
    obtain ⟨v3, h23, h34⟩ := quadVASS_reachable_split h24 s3 (by dsimp [s2, s3]; omega) (by dsimp [s3, s4]; omega)
    obtain ⟨m0, m1, h00, hstep01, h11⟩ := hcross s0 s1 rfl x v1 h01
    have hm0 : m0 = x := by
      cases Relation.ReflTransGen.cases_head h00 with
      | inl heq => exact (Prod.mk.inj heq).2.symm
      | inr hbad =>
        obtain ⟨c, hst, hrest⟩ := hbad; have hc1 := ((quadVASS_step_from_phase i hst).1 rfl).1
        have hle := quadVASS_reachable_le hrest; rw [hc1] at hle; dsimp [s0] at hle; omega
    rw [hm0] at hstep01
    have hm1 : m1 = x + basisVec (oneIdx i) := ((quadVASS_step_from_phase i hstep01).1 rfl).2
    rw [hm1] at h11
    obtain ⟨k, hk⟩ := (h1_loop _ _).mp h11
    obtain ⟨p1, p2, hp1, hstep12, hp2⟩ := hcross s1 s2 rfl v1 v2 h12
    obtain ⟨k', hk'⟩ := (h1_loop _ _).mp hp1
    have hp2_eq : p2 = p1 + -basisVec (oneIdx i) := by
      rcases (quadVASS_step_from_phase i hstep12).2.1 rfl with ⟨hne, _⟩ | ⟨_, hv⟩
      · have := congrArg Fin.val hne; dsimp [s2] at this; omega
      · exact hv
    rw [hp2_eq] at hp2; obtain ⟨u, hu⟩ := (h2_loop _ _).mp hp2
    obtain ⟨q2, q3, hq2, hstep23, hq3⟩ := hcross s2 s3 rfl v2 v3 h23
    obtain ⟨u', hu'⟩ := (h2_loop _ _).mp hq2
    have hq3_eq : q3 = q2 := by
      rcases (quadVASS_step_from_phase i hstep23).2.2.1 rfl with ⟨hne, _⟩ | ⟨_, hv⟩
      · have := congrArg Fin.val hne; dsimp [s3] at this; omega
      · exact hv
    rw [hq3_eq] at hq3; obtain ⟨v, hv⟩ := (h3_loop _ _).mp hq3
    obtain ⟨w3, w4, hw3, hstep34, hw4⟩ := hcross s3 s4 rfl v3 x' h34
    obtain ⟨v', hv'⟩ := (h3_loop _ _).mp hw3
    have hw4_eq : w4 = w3 := by
      rcases (quadVASS_step_from_phase i hstep34).2.2.2 rfl with ⟨hne, _⟩ | ⟨_, hv⟩
      · have := congrArg Fin.val hne; dsimp [s4] at this; omega
      · exact hv
    rw [hw4_eq] at hw4
    have hx' : x' = w3 := by
      cases Relation.ReflTransGen.cases_head hw4 with
      | inl heq => exact (Prod.mk.inj heq).2.symm
      | inr hbad =>
        obtain ⟨c, ⟨t, ht, hsrc, hdst, _⟩, hrest⟩ := hbad
        simp only [quadVASS, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
          phaseTransitions, List.mem_cons, List.not_mem_nil, or_false] at ht
        obtain ⟨j, ht⟩ := ht; have hs := congrArg Fin.val hsrc; have hd := congrArg Fin.val hdst
        have hle := quadVASS_reachable_le hrest
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [s4] at hs hd hle; omega)
    refine ⟨k' + k, u + u', v + v', ?_⟩
    rw [hx', hv', hv, hu', hu, hk', hk]; unfold phaseTransform; rw [pow_add, ← Matrix.mulVec_mulVec]
    funext idx; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  · rintro ⟨k, u, v, rfl⟩
    let v1 := ((quadGenMat r s) ^ k).mulVec (x + basisVec (oneIdx i))
    let v2 := v1 + -basisVec (oneIdx i) + (u : ℤ) • linLoopVec Q i
    exact reachable_trans
      (reachable_single ⟨{ src := s0, dst := s1, mat := 1, vec := basisVec (oneIdx i) },
        mem_quadVASS_of_mem_phase (i := i) (by simp [phaseTransitions, s0, s1]),
        rfl, rfl, by simp [Matrix.one_mulVec]⟩)
      (reachable_trans ((h1_loop (x + basisVec (oneIdx i)) v1).mpr ⟨k, rfl⟩)
        (reachable_trans
          (reachable_single ⟨{ src := s1, dst := s2, mat := 1, vec := -basisVec (oneIdx i) },
            mem_quadVASS_of_mem_phase (i := i) (by simp [phaseTransitions, s1, s2]), rfl, rfl, by simp⟩)
          (reachable_trans ((h2_loop (v1 + -basisVec (oneIdx i)) v2).mpr ⟨u, rfl⟩)
            (reachable_trans
              (reachable_single ⟨{ src := s2, dst := s3, mat := 1, vec := 0 },
                mem_quadVASS_of_mem_phase (i := i) (by simp [phaseTransitions, s2, s3]),
                rfl, rfl, by simp [Matrix.one_mulVec]⟩)
              (reachable_trans ((h3_loop v2 (phaseTransform Q i k u v x)).mpr ⟨v, rfl⟩)
                (reachable_single ⟨{ src := s3, dst := s4, mat := 1, vec := 0 },
                  mem_quadVASS_of_mem_phase (i := i) (by simp [phaseTransitions, s3, s4]), rfl, rfl,
                  by simp [Matrix.one_mulVec]⟩))))))

/-- Coordinate evaluation of `linLoopVec Q i` on all four coordinate families. -/
theorem linLoopVec_coords (Q : QuadDiophSystem r s) (i : Fin r) :
    (∀ j : Fin r, linLoopVec Q i (sqIdx j) = 0) ∧
    (∀ j : Fin r, linLoopVec Q i (linIdx j) = if j = i then -1 else 0) ∧
    (∀ j : Fin r, linLoopVec Q i (oneIdx j) = 0) ∧
    (∀ e : Fin s, linLoopVec Q i (eqIdx e) = Q.linCoeff e i) :=
  ⟨fun j => by
    have h1 : sqIdx (s := s) j ≠ linIdx i := fun h => by
      have := congrArg Fin.val h; simp [sqIdx, linIdx] at this; omega
    simp [linLoopVec, h1, show ¬ 3 * r ≤ (sqIdx (s := s) j).val by simp [sqIdx]],
   fun j => by
    have heq : linIdx (s := s) j = linIdx i ↔ j = i :=
      ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simp [linIdx] at this; omega), fun h => by rw [h]⟩
    simp [linLoopVec, show ¬ 3 * r ≤ (linIdx (s := s) j).val by simp [linIdx]; omega, heq],
   fun j => by
    have h1 : oneIdx (s := s) j ≠ linIdx i := fun h => by
      have := congrArg Fin.val h; simp [oneIdx, linIdx] at this; omega
    simp [linLoopVec, h1, show ¬ 3 * r ≤ (oneIdx (s := s) j).val by simp [oneIdx]; omega],
   fun e => by
    have h1 : eqIdx (r := r) e ≠ linIdx i := fun h => by
      have := congrArg Fin.val h; simp [eqIdx, linIdx] at this; omega
    have hsub : (⟨(eqIdx (r := r) e).val - 3 * r, by simp [eqIdx]⟩ : Fin s) = e := Fin.ext (by simp [eqIdx])
    simp [linLoopVec, h1, show 3 * r ≤ (eqIdx (r := r) e).val by simp [eqIdx], hsub]⟩

/-- Coordinate evaluation of `sqLoopVec Q i` on all four coordinate families. -/
theorem sqLoopVec_coords (Q : QuadDiophSystem r s) (i : Fin r) :
    (∀ j : Fin r, sqLoopVec Q i (sqIdx j) = if j = i then -1 else 0) ∧
    (∀ j : Fin r, sqLoopVec Q i (linIdx j) = 0) ∧
    (∀ j : Fin r, sqLoopVec Q i (oneIdx j) = 0) ∧
    (∀ e : Fin s, sqLoopVec Q i (eqIdx e) = Q.sqCoeff e i) :=
  ⟨fun j => by
    have heq : sqIdx (s := s) j = sqIdx i ↔ j = i :=
      ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simp [sqIdx] at this; omega), fun h => by rw [h]⟩
    simp [sqLoopVec, show ¬ 3 * r ≤ (sqIdx (s := s) j).val by simp [sqIdx], heq],
   fun j => by
    have h1 : linIdx (s := s) j ≠ sqIdx i := fun h => by
      have := congrArg Fin.val h; simp [linIdx, sqIdx] at this; omega
    simp [sqLoopVec, h1, show ¬ 3 * r ≤ (linIdx (s := s) j).val by simp [linIdx]; omega],
   fun j => by
    have h1 : oneIdx (s := s) j ≠ sqIdx i := fun h => by
      have := congrArg Fin.val h; simp [oneIdx, sqIdx] at this; omega
    simp [sqLoopVec, h1, show ¬ 3 * r ≤ (oneIdx (s := s) j).val by simp [oneIdx]; omega],
   fun e => by
    have h1 : eqIdx (r := r) e ≠ sqIdx i := fun h => by
      have := congrArg Fin.val h; simp [eqIdx, sqIdx] at this; omega
    have hsub : (⟨(eqIdx (r := r) e).val - 3 * r, by simp [eqIdx]⟩ : Fin s) = e := Fin.ext (by simp [eqIdx])
    simp [sqLoopVec, h1, show 3 * r ≤ (eqIdx (r := r) e).val by simp [eqIdx], hsub]⟩

/-- Coordinate evaluation of `basisVec (oneIdx i)` on all four coordinate families. -/
theorem basisVec_oneIdx_coords (i : Fin r) :
    (∀ j : Fin r, basisVec (oneIdx (s := s) i) (sqIdx j) = 0) ∧
    (∀ j : Fin r, basisVec (oneIdx (s := s) i) (linIdx j) = 0) ∧
    (∀ j : Fin r, basisVec (oneIdx (s := s) i) (oneIdx j) = if j = i then 1 else 0) ∧
    (∀ e : Fin s, basisVec (oneIdx (s := s) i) (eqIdx e) = 0) :=
  ⟨fun j => by
    have h1 : sqIdx (s := s) j ≠ oneIdx i := fun h => by
      have := congrArg Fin.val h; simp [sqIdx, oneIdx] at this; omega
    simp [basisVec, h1],
   fun j => by
    have h1 : linIdx (s := s) j ≠ oneIdx i := fun h => by
      have := congrArg Fin.val h; simp [linIdx, oneIdx] at this; omega
    simp [basisVec, h1],
   fun j => by
    have heq : oneIdx (s := s) j = oneIdx i ↔ j = i :=
      ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simp [oneIdx] at this; omega), fun h => by rw [h]⟩
    simp [basisVec, heq],
   fun e => by
    have h1 : eqIdx (r := r) e ≠ oneIdx i := fun h => by
      have := congrArg Fin.val h; simp [eqIdx, oneIdx] at this; omega
    simp [basisVec, h1]⟩

/-- Exact coordinate update of `phaseTransform Q i k u v x` assuming `∀ j, x (oneIdx j) = 0`. -/
theorem phaseTransform_coords (Q : QuadDiophSystem r s) (i : Fin r) (k u v : ℕ)
    (x : Fin (3 * r + s) → ℤ) (hone : ∀ j : Fin r, x (oneIdx j) = 0) :
    (∀ j : Fin r, phaseTransform Q i k u v x (oneIdx j) = 0) ∧
    (∀ j : Fin r, phaseTransform Q i k u v x (linIdx j) =
      if j = i then x (linIdx i) + (k : ℤ) - (u : ℤ) else x (linIdx j)) ∧
    (∀ j : Fin r, phaseTransform Q i k u v x (sqIdx j) =
      if j = i then x (sqIdx i) + 2 * (k : ℤ) * x (linIdx i) + (k : ℤ) ^ 2 - (v : ℤ)
      else x (sqIdx j) + 2 * (k : ℤ) * x (linIdx j)) ∧
    (∀ e : Fin s, phaseTransform Q i k u v x (eqIdx e) =
      x (eqIdx e) + (u : ℤ) * Q.linCoeff e i + (v : ℤ) * Q.sqCoeff e i) := by
  have hpow := quadGenMat_pow_mulVec_coords (r := r) (s := s) k (x + basisVec (oneIdx i))
  have hlin := linLoopVec_coords Q i
  have hsq := sqLoopVec_coords Q i
  have hb := basisVec_oneIdx_coords (r := r) (s := s) i
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun e => ?_⟩
  · unfold phaseTransform
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hpow.2.2.1,
      hlin.2.2.1, hsq.2.2.1, hb.2.2.1, hone]
    split_ifs <;> ring
  · unfold phaseTransform
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hpow.2.1,
      hlin.2.1, hsq.2.1, hb.2.1, hb.2.2.1, hone]
    split_ifs with hji
    · subst hji; ring
    · ring
  · unfold phaseTransform
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hpow.1,
      hlin.1, hsq.1, hb.1, hb.2.1, hb.2.2.1, hone]
    split_ifs with hji
    · subst hji; ring
    · ring
  · unfold phaseTransform
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hpow.2.2.2,
      hlin.2.2.2, hsq.2.2.2, hb.2.2.2]
    ring

/-- Sequential execution of the first `m ≤ r` phases of `quadVASS Q` with loop counts `k u v`. -/
def runPhases (Q : QuadDiophSystem r s) (k u v : Fin r → ℕ) (x₀ : Fin (3 * r + s) → ℤ) :
    (m : ℕ) → m ≤ r → Fin (3 * r + s) → ℤ
  | 0, _ => x₀
  | m + 1, hm =>
    phaseTransform Q ⟨m, by omega⟩ (k ⟨m, by omega⟩) (u ⟨m, by omega⟩) (v ⟨m, by omega⟩)
      (runPhases Q k u v x₀ m (by omega))

/-- Reachability from `(0, x₀)` to `(4 * m, x)` in `quadVASS Q` holds iff `x = runPhases Q k u v x₀ m hm`
for some loop counts `k u v : Fin r → ℕ`. -/
theorem quadVASS_runPhases_iff (Q : QuadDiophSystem r s) (x₀ x : Fin (3 * r + s) → ℤ)
    (m : ℕ) (hm : m ≤ r) :
    Reachable (quadVASS Q) (⟨0, by omega⟩, x₀) (⟨4 * m, by omega⟩, x) ↔
    ∃ k u v : Fin r → ℕ, x = runPhases Q k u v x₀ m hm := by
  induction m generalizing x with
  | zero =>
    constructor
    · intro h
      have hx : x = x₀ := by
        cases Relation.ReflTransGen.cases_head h with
        | inl heq => exact (Prod.mk.inj heq).2.symm
        | inr hbad =>
          obtain ⟨c, hst, hrest⟩ := hbad
          obtain ⟨t, ht, hsrc, hdst, _⟩ := hst
          simp only [quadVASS, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
            phaseTransitions, List.mem_cons, List.not_mem_nil, or_false] at ht
          obtain ⟨i, ht⟩ := ht
          have hs := congrArg Fin.val hsrc
          have hd := congrArg Fin.val hdst
          have hle := quadVASS_reachable_le hrest
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp at hs hd hle; omega)
      exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, hx⟩
    · rintro ⟨_, _, _, rfl⟩
      exact reachable_refl _ _
  | succ m ih =>
    constructor
    · intro h
      obtain ⟨xm, h0m, hm1⟩ := quadVASS_reachable_split h ⟨4 * m, by omega⟩
        (by simp) (by simp)
      obtain ⟨k, u, v, hxm⟩ := (ih xm (by omega)).mp h0m
      have hm1' : Reachable (quadVASS Q) (⟨4 * (⟨m, by omega⟩ : Fin r).val, by omega⟩, xm)
          (⟨4 * (⟨m, by omega⟩ : Fin r).val + 4, by omega⟩, x) := by
        simpa [Nat.mul_succ] using hm1
      obtain ⟨km, um, vm, hx⟩ := (quadVASS_phase_iff Q ⟨m, by omega⟩ xm x).mp hm1'
      let k' : Fin r → ℕ := Function.update k ⟨m, by omega⟩ km
      let u' : Fin r → ℕ := Function.update u ⟨m, by omega⟩ um
      let v' : Fin r → ℕ := Function.update v ⟨m, by omega⟩ vm
      have hagree : ∀ (t : ℕ) (ht : t ≤ m),
          runPhases Q k' u' v' x₀ t (by omega) = runPhases Q k u v x₀ t (by omega) := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t iht =>
          unfold runPhases
          have hne : (⟨t, by omega⟩ : Fin r) ≠ ⟨m, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [k', u', v', hne, iht (by omega)]
      refine ⟨k', u', v', ?_⟩
      unfold runPhases
      rw [hagree m le_rfl, ← hxm]
      simpa [k', u', v'] using hx
    · rintro ⟨k, u, v, rfl⟩
      have h0m := (ih (runPhases Q k u v x₀ m (by omega)) (by omega)).mpr ⟨k, u, v, rfl⟩
      have hm1 := (quadVASS_phase_iff Q ⟨m, by omega⟩ (runPhases Q k u v x₀ m (by omega))
        (runPhases Q k u v x₀ (m + 1) hm)).mpr ⟨k ⟨m, by omega⟩, u ⟨m, by omega⟩, v ⟨m, by omega⟩, rfl⟩
      exact reachable_trans h0m (by simpa [Nat.mul_succ] using hm1)

/-- Algebraic invariant of `runPhases` on `one`, `lin`, and `eq` coordinates for arbitrary loop
counts `k u v : Fin r → ℕ`. -/
theorem runPhases_one_lin_eq (Q : QuadDiophSystem r s) (n : ℕ) (k u v : Fin r → ℕ)
    (m : ℕ) (hm : m ≤ r) :
    (∀ j : Fin r, runPhases Q k u v (quadInitVec Q n) m hm (oneIdx j) = 0) ∧
    (∀ j : Fin r, runPhases Q k u v (quadInitVec Q n) m hm (linIdx j) =
      if j.val < m then (k j : ℤ) - (u j : ℤ) else 0) ∧
    (∀ e : Fin s, runPhases Q k u v (quadInitVec Q n) m hm (eqIdx e) =
      Q.constTerm e + Q.paramCoeff e * (n : ℤ) +
        ∑ j ∈ (Finset.univ : Finset (Fin r)).filter (fun j => j.val < m),
          ((u j : ℤ) * Q.linCoeff e j + (v j : ℤ) * Q.sqCoeff e j)) := by
  induction m with
  | zero =>
    refine ⟨fun j => by simp [runPhases, quadInitVec, show ¬ 3 * r ≤ (oneIdx (s := s) j).val by simp [oneIdx]; omega],
      fun j => by simp [runPhases, quadInitVec, show ¬ 3 * r ≤ (linIdx (s := s) j).val by simp [linIdx]; omega],
      fun e => by
        have hsub : (⟨(eqIdx (r := r) e).val - 3 * r, by simp [eqIdx]⟩ : Fin s) = e :=
          Fin.ext (by simp [eqIdx])
        simp [runPhases, quadInitVec, show 3 * r ≤ (eqIdx (r := r) e).val by simp [eqIdx], hsub]⟩
  | succ m ih =>
    obtain ⟨ih_one, ih_lin, ih_eq⟩ := ih (by omega)
    let im : Fin r := ⟨m, by omega⟩
    have hstep := phaseTransform_coords Q im (k im) (u im) (v im)
      (runPhases Q k u v (quadInitVec Q n) m (by omega)) ih_one
    refine ⟨hstep.1, fun j => ?_, fun e => ?_⟩
    · change phaseTransform Q im (k im) (u im) (v im) _ (linIdx j) = _
      rw [hstep.2.1 j]; by_cases hji : j = im
      · subst hji; simp [ih_lin im, im]
      · simp only [hji, ↓reduceIte, ih_lin j]
        have hne : j.val ≠ m := fun h => hji (Fin.ext h)
        by_cases hlt : j.val < m <;> simp [hlt, show j.val < m + 1 ↔ j.val < m by omega]
    · change phaseTransform Q im (k im) (u im) (v im) _ (eqIdx e) = _
      rw [hstep.2.2.2 e, ih_eq e]
      have hfilt : (Finset.univ : Finset (Fin r)).filter (fun j => j.val < m + 1) =
          insert im ((Finset.univ : Finset (Fin r)).filter (fun j => j.val < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h => if hm : j.val = m then Or.inl (Fin.ext hm) else Or.inr (by omega),
          fun h => h.elim (fun h => by subst h; simp [im]) (fun h => by omega)⟩
      rw [hfilt, Finset.sum_insert (by simp [im])]; ring

/-- Algebraic invariant of `runPhases` on `sq` coordinates once `∀ j, u j = k j` (so every finished
block has `lin_j = 0`, freezing it under all later iterations of `quadGenMat`). -/
theorem runPhases_sq_of_u_eq_k (Q : QuadDiophSystem r s) (n : ℕ) (k u v : Fin r → ℕ)
    (huk : ∀ j : Fin r, u j = k j) (m : ℕ) (hm : m ≤ r) :
    ∀ j : Fin r, runPhases Q k u v (quadInitVec Q n) m hm (sqIdx j) =
      if j.val < m then (k j : ℤ) ^ 2 - (v j : ℤ) else 0 := by
  induction m with
  | zero => intro j; simp [runPhases, quadInitVec, show ¬ 3 * r ≤ (sqIdx (s := s) j).val by simp [sqIdx]]
  | succ m ih =>
    intro j; let im : Fin r := ⟨m, by omega⟩
    have hprev := runPhases_one_lin_eq Q n k u v m (by omega)
    have hlin0 : ∀ j' : Fin r, runPhases Q k u v (quadInitVec Q n) m (by omega) (linIdx j') = 0 := fun j' => by
      rw [hprev.2.1 j']; split_ifs
      · rw [huk j']; ring
      · rfl
    have hstep := phaseTransform_coords Q im (k im) (u im) (v im) _ hprev.1
    change phaseTransform Q im (k im) (u im) (v im) _ (sqIdx j) = _
    rw [hstep.2.2.1 j]; by_cases hji : j = im
    · subst hji; simp [ih (by omega) im, hlin0 im, im]
    · simp only [hji, ↓reduceIte, ih (by omega) j, hlin0 j]
      have hne : j.val ≠ m := fun h => hji (Fin.ext h)
      by_cases hlt : j.val < m <;> simp [hlt, show j.val < m + 1 ↔ j.val < m by omega]

/-- **Main Quadratic-Diophantine to Monogenic Affine `ℤ`-VASS Equivalence (`quadSystem_iff_reachable`):**
For every `Q : QuadDiophSystem r s` and input `n : ℕ`, `Q.Solves n` holds iff `quadTargetCfg Q` is
reachable from `quadInitCfg Q n` in the fixed monogenic affine `ℤ`-VASS `quadVASS Q`. -/
theorem quadSystem_iff_reachable (Q : QuadDiophSystem r s) (n : ℕ) :
    Q.Solves n ↔ Reachable (quadVASS Q) (quadInitCfg Q n) (quadTargetCfg Q) := by
  rw [quadInitCfg, quadTargetCfg, quadVASS_runPhases_iff Q (quadInitVec Q n) 0 r le_rfl]
  constructor
  · rintro ⟨y, hy⟩; refine ⟨y, y, fun j => (y j) ^ 2, funext fun idx => ?_⟩
    have hinv := runPhases_one_lin_eq Q n y y (fun j => (y j) ^ 2) r le_rfl
    have hsq := runPhases_sq_of_u_eq_k Q n y y (fun j => (y j) ^ 2) (fun _ => rfl) r le_rfl
    by_cases hlt : idx.val < 3 * r
    · let j : Fin r := ⟨idx.val / 3, by omega⟩
      have hmod : idx.val % 3 = 0 ∨ idx.val % 3 = 1 ∨ idx.val % 3 = 2 := by omega
      rcases hmod with hm0 | hm1 | hm2
      · rw [show idx = sqIdx j from Fin.ext (by simp [sqIdx, j]; omega), hsq j]
        simp only [j.isLt, ↓reduceIte, Pi.zero_apply]; push_cast; ring
      · rw [show idx = linIdx j from Fin.ext (by simp [linIdx, j]; omega), hinv.2.1 j]; simp [j.isLt]
      · rw [show idx = oneIdx j from Fin.ext (by simp [oneIdx, j]; omega), hinv.1 j]; rfl
    · let e : Fin s := ⟨idx.val - 3 * r, by omega⟩
      rw [show idx = eqIdx e from Fin.ext (by simp [eqIdx, e]; omega), hinv.2.2 e,
        show (Finset.univ : Finset (Fin r)).filter (fun j => j.val < r) = Finset.univ by ext j; simp]
      simpa [mul_comm, Pi.zero_apply] using (hy e).symm
  · rintro ⟨k, u, v, hzero⟩
    have hinv := runPhases_one_lin_eq Q n k u v r le_rfl
    have huk : ∀ j : Fin r, u j = k j := fun j => by
      have h0 : runPhases Q k u v (quadInitVec Q n) r le_rfl (linIdx j) = 0 := by
        simpa using (congrFun hzero (linIdx j)).symm
      rw [hinv.2.1 j] at h0; simp only [j.isLt, ↓reduceIte] at h0; omega
    have hsq := runPhases_sq_of_u_eq_k Q n k u v huk r le_rfl
    have hvk : ∀ j : Fin r, v j = (k j) ^ 2 := fun j => by
      have h0 : runPhases Q k u v (quadInitVec Q n) r le_rfl (sqIdx j) = 0 := by
        simpa using (congrFun hzero (sqIdx j)).symm
      rw [hsq j] at h0; simp only [j.isLt, ↓reduceIte] at h0
      exact Int.ofNat.inj (by push_cast; omega : (v j : ℤ) = ((k j) ^ 2 : ℕ))
    refine ⟨k, fun e => ?_⟩
    have h0 : runPhases Q k u v (quadInitVec Q n) r le_rfl (eqIdx e) = 0 := by
      simpa using (congrFun hzero (eqIdx e)).symm
    rw [hinv.2.2 e, show (Finset.univ : Finset (Fin r)).filter (fun j => j.val < r) = Finset.univ by ext j; simp] at h0
    rw [← h0]; congr 1; refine Finset.sum_congr rfl fun j _ => by rw [huk j, hvk j]; push_cast; ring

end QuadToVASS

/-! ## Section 3: Arbitrary `Poly` Compilation to `QuadDiophSystem` -/

section PolyToQuad

/-- Every `Poly (Fin 1 ⊕ β)` depends only on finitely many dummy variables in `β`,
so existential solvability over `β → ℕ` reduces to existential solvability over `Fin m → ℕ`. -/
theorem poly_fin_vars {β : Type} (p : Poly (Fin 1 ⊕ β)) :
    ∃ (m : ℕ) (q : Poly (Fin 1 ⊕ Fin m)),
      ∀ n : ℕ, (∃ t : β → ℕ, p (Sum.elim (fun _ => n) t) = 0) ↔
        (∃ t : Fin m → ℕ, q (Sum.elim (fun _ => n) t) = 0) := by
  classical
  have hmerge : ∀ (l₁ l₂ : List β), ∃ (l : List β) (mf : Fin l₁.length → Fin l.length)
      (mg : Fin l₂.length → Fin l.length), l.Nodup ∧
      (∀ i, l[(mf i).val] = l₁[i.val]) ∧ (∀ i, l[(mg i).val] = l₂[i.val]) := by
    intro l₁ l₂; let l := (l₁ ++ l₂).dedup
    have h1 : ∀ i : Fin l₁.length, ∃ j : Fin l.length, l[j.val] = l₁[i.val] := fun i => by
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem
        (List.mem_dedup.mpr (List.mem_append_left l₂ (List.getElem_mem i.isLt)))
      exact ⟨⟨k, hk⟩, hget⟩
    have h2 : ∀ i : Fin l₂.length, ∃ j : Fin l.length, l[j.val] = l₂[i.val] := fun i => by
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem
        (List.mem_dedup.mpr (List.mem_append_right l₁ (List.getElem_mem i.isLt)))
      exact ⟨⟨k, hk⟩, hget⟩
    choose mf hmf using h1; choose mg hmg using h2
    exact ⟨l, mf, mg, List.nodup_dedup _, hmf, hmg⟩
  have hsupp : ∃ l : List β, l.Nodup ∧ ∃ q : Poly (Fin 1 ⊕ Fin l.length),
      ∀ (v : Fin 1 → ℕ) (t : β → ℕ),
        p (Sum.elim v t) = q (Sum.elim v (fun i : Fin l.length => t l[i.val])) := by
    induction p using Poly.induction with
    | H1 i => cases i with
      | inl a => exact ⟨[], List.nodup_nil, Poly.proj (Sum.inl a), fun _ _ => rfl⟩
      | inr b => exact ⟨[b], List.nodup_singleton b, Poly.proj (Sum.inr ⟨0, by simp⟩), fun _ _ => rfl⟩
    | H2 c => exact ⟨[], List.nodup_nil, Poly.const c, fun _ _ => rfl⟩
    | H3 f g ihf ihg =>
      obtain ⟨l₁, _, q₁, hq₁⟩ := ihf; obtain ⟨l₂, _, q₂, hq₂⟩ := ihg
      obtain ⟨l, mf, mg, hnd, hmf, hmg⟩ := hmerge l₁ l₂
      refine ⟨l, hnd, q₁.map (Sum.elim Sum.inl (Sum.inr ∘ mf)) -
        q₂.map (Sum.elim Sum.inl (Sum.inr ∘ mg)), fun v t => ?_⟩
      simp only [Poly.sub_apply, Poly.map_apply]; rw [hq₁ v t, hq₂ v t]
      have h1 : (Sum.elim v fun i : Fin l.length => t l[i.val]) ∘ Sum.elim Sum.inl (Sum.inr ∘ mf) =
          Sum.elim v fun i : Fin l₁.length => t l₁[i.val] := funext fun x => by cases x <;> simp [hmf]
      have h2 : (Sum.elim v fun i : Fin l.length => t l[i.val]) ∘ Sum.elim Sum.inl (Sum.inr ∘ mg) =
          Sum.elim v fun i : Fin l₂.length => t l₂[i.val] := funext fun x => by cases x <;> simp [hmg]
      rw [h1, h2]
    | H4 f g ihf ihg =>
      obtain ⟨l₁, _, q₁, hq₁⟩ := ihf; obtain ⟨l₂, _, q₂, hq₂⟩ := ihg
      obtain ⟨l, mf, mg, hnd, hmf, hmg⟩ := hmerge l₁ l₂
      refine ⟨l, hnd, q₁.map (Sum.elim Sum.inl (Sum.inr ∘ mf)) *
        q₂.map (Sum.elim Sum.inl (Sum.inr ∘ mg)), fun v t => ?_⟩
      simp only [Poly.mul_apply, Poly.map_apply]; rw [hq₁ v t, hq₂ v t]
      have h1 : (Sum.elim v fun i : Fin l.length => t l[i.val]) ∘ Sum.elim Sum.inl (Sum.inr ∘ mf) =
          Sum.elim v fun i : Fin l₁.length => t l₁[i.val] := funext fun x => by cases x <;> simp [hmf]
      have h2 : (Sum.elim v fun i : Fin l.length => t l[i.val]) ∘ Sum.elim Sum.inl (Sum.inr ∘ mg) =
          Sum.elim v fun i : Fin l₂.length => t l₂[i.val] := funext fun x => by cases x <;> simp [hmg]
      rw [h1, h2]
  obtain ⟨l, hnodup, q, hq⟩ := hsupp
  refine ⟨l.length, q, fun n => ⟨fun ⟨t, ht⟩ => ⟨fun i => t l[i.val], by rwa [← hq (fun _ => n) t]⟩, ?_⟩⟩
  rintro ⟨t', ht'⟩
  let t : β → ℕ := fun b => if h : b ∈ l then t' ⟨l.idxOf b, List.idxOf_lt_length_of_mem h⟩ else 0
  refine ⟨t, ?_⟩; rw [hq (fun _ => n) t]
  have hcomp : (fun i : Fin l.length => t l[i.val]) = t' := funext fun i => by
    have hmem : l[i.val] ∈ l := List.getElem_mem i.isLt
    simp only [t, hmem, ↓reduceDIte]; exact congrArg t' (Fin.ext (hnodup.idxOf_getElem i.val i.isLt))
  rwa [hcomp]

/-- Evaluate equation `e` of `Q : QuadDiophSystem r s` at parameter `n` and assignment `y`. -/
def QuadDiophSystem.evalEq {r s : ℕ} (Q : QuadDiophSystem r s) (n : ℕ) (y : Fin r → ℕ)
    (e : Fin s) : ℤ :=
  Q.constTerm e + Q.paramCoeff e * (n : ℤ) +
    ∑ i : Fin r, (Q.linCoeff e i * (y i : ℤ) + Q.sqCoeff e i * (y i : ℤ) ^ 2)

/-- A single quadratic equation over `Fin r` variables plus parameter `n`. -/
structure QuadEq (r : ℕ) where
  -- Linear coefficients on `Fin r`.
  lin : Fin r → ℤ
  -- Quadratic coefficients on `Fin r`.
  sq : Fin r → ℤ
  -- Linear coefficient on the input parameter `n`.
  param : ℤ
  -- Constant term.
  const : ℤ

/-- Evaluate a single `QuadEq r` at `(n, y)`. -/
def QuadEq.eval {r : ℕ} (E : QuadEq r) (n : ℕ) (y : Fin r → ℕ) : ℤ :=
  E.const + E.param * (n : ℤ) + ∑ i : Fin r, (E.lin i * (y i : ℤ) + E.sq i * (y i : ℤ) ^ 2)

/-- Build a `QuadDiophSystem r eqs.length` from a list of `QuadEq r`. -/
def quadSystemOfList {r : ℕ} (eqs : List (QuadEq r)) : QuadDiophSystem r eqs.length where
  linCoeff e := eqs[e.val].lin
  sqCoeff e := eqs[e.val].sq
  paramCoeff e := eqs[e.val].param
  constTerm e := eqs[e.val].const

/-- Helper: reindex a `QuadEq r₁` along an injective map `f : Fin r₁ → Fin r₂` (extending by `0`). -/
def QuadEq.lift {r₁ r₂ : ℕ} (f : Fin r₁ → Fin r₂) (E : QuadEq r₁) : QuadEq r₂ where
  lin j := ∑ i : Fin r₁, if f i = j then E.lin i else 0
  sq j := ∑ i : Fin r₁, if f i = j then E.sq i else 0
  param := E.param
  const := E.const

/-- Reindexing a `QuadEq` along any map `f : Fin r₁ → Fin r₂` preserves evaluation on `y ∘ f`. -/
theorem QuadEq.eval_lift {r₁ r₂ : ℕ} (f : Fin r₁ → Fin r₂) (E : QuadEq r₁)
    (n : ℕ) (y : Fin r₂ → ℕ) :
    (E.lift f).eval n y = E.eval n (y ∘ f) := by
  unfold QuadEq.eval QuadEq.lift
  congr 1
  simp only [Finset.sum_mul, ite_mul, zero_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (f i)]
  · simp [Function.comp]
  · intro j _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: `QuadEq r` representing `y a - y b = 0`. -/
def eqSubVar {r : ℕ} (a b : Fin r) : QuadEq r where
  lin i := (if i = a then 1 else 0) + (if i = b then -1 else 0)
  sq _ := 0
  param := 0
  const := 0

/-- Evaluation of `eqSubVar a b`. -/
theorem eqSubVar_eval {r : ℕ} (a b : Fin r) (n : ℕ) (y : Fin r → ℕ) :
    (eqSubVar a b).eval n y = (y a : ℤ) - (y b : ℤ) := by
  unfold QuadEq.eval eqSubVar
  simp only [zero_mul, zero_add, add_zero, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Helper: `QuadEq r` representing `y a - c = 0`. -/
def eqVarConst {r : ℕ} (a : Fin r) (c : ℤ) : QuadEq r where
  lin i := if i = a then 1 else 0
  sq _ := 0
  param := 0
  const := -c

/-- Evaluation of `eqVarConst a c`. -/
theorem eqVarConst_eval {r : ℕ} (a : Fin r) (c : ℤ) (n : ℕ) (y : Fin r → ℕ) :
    (eqVarConst a c).eval n y = (y a : ℤ) - c := by
  unfold QuadEq.eval eqVarConst
  simp only [zero_mul, add_zero, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Helper: `QuadEq r` representing `y a - n = 0`. -/
def eqVarParam {r : ℕ} (a : Fin r) : QuadEq r where
  lin i := if i = a then 1 else 0
  sq _ := 0
  param := -1
  const := 0

/-- Evaluation of `eqVarParam a`. -/
theorem eqVarParam_eval {r : ℕ} (a : Fin r) (n : ℕ) (y : Fin r → ℕ) :
    (eqVarParam a).eval n y = (y a : ℤ) - (n : ℤ) := by
  unfold QuadEq.eval eqVarParam
  simp only [zero_mul, zero_add, add_zero, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  ring

/-- Helper: `QuadEq r` representing `y out - y a - y b = 0`. -/
def eqAdd {r : ℕ} (out a b : Fin r) : QuadEq r where
  lin i := (if i = out then 1 else 0) + (if i = a then -1 else 0) + (if i = b then -1 else 0)
  sq _ := 0
  param := 0
  const := 0

/-- Evaluation of `eqAdd out a b`. -/
theorem eqAdd_eval {r : ℕ} (out a b : Fin r) (n : ℕ) (y : Fin r → ℕ) :
    (eqAdd out a b).eval n y = (y out : ℤ) - (y a : ℤ) - (y b : ℤ) := by
  unfold QuadEq.eval eqAdd
  simp only [zero_mul, zero_add, add_zero, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Helper: `QuadEq r` representing `2 * y prod + (y a)^2 + (y b)^2 - (y sum)^2 = 0`
(coupled with `eqAdd sum a b`, this forces `y prod = y a * y b`). -/
def eqProdFromSq {r : ℕ} (prod sum a b : Fin r) : QuadEq r where
  lin i := if i = prod then 2 else 0
  sq i := (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = sum then -1 else 0)
  param := 0
  const := 0

/-- Evaluation of `eqProdFromSq prod sum a b`. -/
theorem eqProdFromSq_eval {r : ℕ} (prod sum a b : Fin r) (n : ℕ) (y : Fin r → ℕ) :
    (eqProdFromSq prod sum a b).eval n y =
      2 * (y prod : ℤ) + (y a : ℤ) ^ 2 + (y b : ℤ) ^ 2 - (y sum : ℤ) ^ 2 := by
  unfold QuadEq.eval eqProdFromSq
  simp only [zero_mul, zero_add, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Structural compilation of any `q : Poly (Fin 1 ⊕ Fin m)` into a list of quadratic
equations over `Fin (m + k)` variables (`y 0..m-1` are the inputs `t`, and two designated variables
`posIdx, negIdx` satisfy `y posIdx - y negIdx = q (n, t)`). -/
theorem compile_poly_to_quadEqs {m : ℕ} (q : Poly (Fin 1 ⊕ Fin m)) :
    ∃ (k : ℕ) (posIdx negIdx : Fin (m + k)) (eqs : List (QuadEq (m + k))),
      (∀ (n : ℕ) (t : Fin m → ℕ), ∃ y : Fin (m + k) → ℕ,
        (∀ j : Fin m, y ⟨j.val, by omega⟩ = t j) ∧
        (∀ E ∈ eqs, E.eval n y = 0)) ∧
      (∀ (n : ℕ) (y : Fin (m + k) → ℕ),
        (∀ E ∈ eqs, E.eval n y = 0) →
        (y posIdx : ℤ) - (y negIdx : ℤ) =
          q (Sum.elim (fun _ => n) (fun j : Fin m => y ⟨j.val, by omega⟩))) := by
  induction q using Poly.induction with
  | H1 idx =>
    let posI : Fin (m + 2) := ⟨m, by omega⟩; let negI : Fin (m + 2) := ⟨m + 1, by omega⟩
    cases idx with
    | inl a =>
      refine ⟨2, posI, negI, [eqVarParam posI, eqVarConst negI 0],
        fun n t => ⟨fun i => if h : i.val < m then t ⟨i.val, h⟩ else if i.val = m then n else 0,
          fun j => by simp [j.isLt], fun E hE => by
            rcases List.mem_cons.mp hE with rfl | hE'
            · rw [eqVarParam_eval]; simp [posI]
            · rcases List.mem_singleton.mp hE' with rfl; rw [eqVarConst_eval]; simp [negI]⟩,
        fun n y hE => by
          have h1 : (eqVarParam posI).eval n y = 0 := hE _ (by simp)
          have h2 : (eqVarConst negI 0).eval n y = 0 := hE _ (by simp)
          rw [eqVarParam_eval] at h1; rw [eqVarConst_eval] at h2
          rw [Subsingleton.elim a 0]; simp only [Poly.proj_apply, Sum.elim_inl]; omega⟩
    | inr j =>
      let jI : Fin (m + 2) := ⟨j.val, by omega⟩
      refine ⟨2, posI, negI, [eqSubVar posI jI, eqVarConst negI 0],
        fun n t => ⟨fun i => if h : i.val < m then t ⟨i.val, h⟩ else if i.val = m then t j else 0,
          fun j' => by simp [j'.isLt], fun E hE => by
            rcases List.mem_cons.mp hE with rfl | hE'
            · rw [eqSubVar_eval]; simp [posI, jI, j.isLt]
            · rcases List.mem_singleton.mp hE' with rfl; rw [eqVarConst_eval]; simp [negI]⟩,
        fun n y hE => by
          have h1 : (eqSubVar posI jI).eval n y = 0 := hE _ (by simp)
          have h2 : (eqVarConst negI 0).eval n y = 0 := hE _ (by simp)
          rw [eqSubVar_eval] at h1; rw [eqVarConst_eval] at h2
          simp only [Poly.proj_apply, Sum.elim_inr]
          change (y posI : ℤ) - (y negI : ℤ) = (y jI : ℤ); omega⟩
  | H2 c =>
    let posI : Fin (m + 2) := ⟨m, by omega⟩; let negI : Fin (m + 2) := ⟨m + 1, by omega⟩
    by_cases hc : 0 ≤ c
    · refine ⟨2, posI, negI, [eqVarConst posI c, eqVarConst negI 0],
        fun n t => ⟨fun i => if h : i.val < m then t ⟨i.val, h⟩ else if i.val = m then c.toNat else 0,
          fun j => by simp [j.isLt], fun E hE => by
            rcases List.mem_cons.mp hE with rfl | hE'
            · rw [eqVarConst_eval]; simp [posI, Int.toNat_of_nonneg hc]
            · rcases List.mem_singleton.mp hE' with rfl; rw [eqVarConst_eval]; simp [negI]⟩,
        fun n y hE => by
          have h1 : (eqVarConst posI c).eval n y = 0 := hE _ (by simp)
          have h2 : (eqVarConst negI 0).eval n y = 0 := hE _ (by simp)
          rw [eqVarConst_eval] at h1 h2; simp only [Poly.const_apply]; omega⟩
    · refine ⟨2, posI, negI, [eqVarConst posI 0, eqVarConst negI (-c)],
        fun n t => ⟨fun i => if h : i.val < m then t ⟨i.val, h⟩ else if i.val = m then 0 else (-c).toNat,
          fun j => by simp [j.isLt], fun E hE => by
            rcases List.mem_cons.mp hE with rfl | hE'
            · rw [eqVarConst_eval]; simp [posI]
            · rcases List.mem_singleton.mp hE' with rfl
              rw [eqVarConst_eval]; simp [negI, Int.toNat_of_nonneg (by omega : 0 ≤ -c)]⟩,
        fun n y hE => by
          have h1 : (eqVarConst posI 0).eval n y = 0 := hE _ (by simp)
          have h2 : (eqVarConst negI (-c)).eval n y = 0 := hE _ (by simp)
          rw [eqVarConst_eval] at h1 h2; simp only [Poly.const_apply]; omega⟩
  | H3 f g ihf ihg =>
    obtain ⟨k₁, p₁, n₁, eqs₁, hcomp₁, hsound₁⟩ := ihf; obtain ⟨k₂, p₂, n₂, eqs₂, hcomp₂, hsound₂⟩ := ihg
    let k := k₁ + k₂ + 2; let b := m + k₁ + k₂
    let emb₁ : Fin (m + k₁) → Fin (m + k) := fun i => ⟨i.val, by omega⟩
    let emb₂ : Fin (m + k₂) → Fin (m + k) := fun i =>
      if h : i.val < m then ⟨i.val, by omega⟩ else ⟨i.val + k₁, by omega⟩
    let posI : Fin (m + k) := ⟨b, by omega⟩; let negI : Fin (m + k) := ⟨b + 1, by omega⟩
    let eqs := eqs₁.map (QuadEq.lift emb₁) ++ eqs₂.map (QuadEq.lift emb₂) ++
      [eqAdd posI (emb₁ p₁) (emb₂ n₂), eqAdd negI (emb₁ n₁) (emb₂ p₂)]
    refine ⟨k, posI, negI, eqs, fun n t => ?_, fun n y hE => ?_⟩
    · obtain ⟨y₁, hy₁t, hy₁e⟩ := hcomp₁ n t; obtain ⟨y₂, hy₂t, hy₂e⟩ := hcomp₂ n t
      let y : Fin (m + k) → ℕ := fun i =>
        if h₁ : i.val < m + k₁ then y₁ ⟨i.val, h₁⟩ else if h₂ : i.val < b then y₂ ⟨i.val - k₁, by omega⟩
        else if i.val = b then y₁ p₁ + y₂ n₂ else y₁ n₁ + y₂ p₂
      have hy_emb₁ : ∀ i, y (emb₁ i) = y₁ i := fun i => by simp [y, emb₁, i.isLt]
      have hy_emb₂ : ∀ i, y (emb₂ i) = y₂ i := fun i => by
        by_cases hlt : i.val < m
        · simp only [emb₂, hlt, ↓reduceDIte, y, show i.val < m + k₁ by omega]
          rw [hy₁t ⟨i.val, hlt⟩, hy₂t ⟨i.val, hlt⟩]
        · simp only [emb₂, hlt, ↓reduceDIte, y, show ¬ i.val + k₁ < m + k₁ by omega,
            show i.val + k₁ < b by omega]
          congr 1; apply Fin.ext; dsimp; omega
      refine ⟨y, fun j => by simp only [y, show j.val < m + k₁ by omega, ↓reduceDIte]; exact hy₁t j, fun E hE => ?_⟩
      simp only [eqs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with (⟨E₁, hE₁, rfl⟩ | ⟨E₂, hE₂, rfl⟩) | (rfl | rfl)
      · rw [QuadEq.eval_lift, show y ∘ emb₁ = y₁ from funext hy_emb₁]; exact hy₁e E₁ hE₁
      · rw [QuadEq.eval_lift, show y ∘ emb₂ = y₂ from funext hy_emb₂]; exact hy₂e E₂ hE₂
      · rw [eqAdd_eval, hy_emb₁ p₁, hy_emb₂ n₂]
        have hp : y posI = y₁ p₁ + y₂ n₂ := by dsimp [y, posI]; split_ifs <;> first | rfl | omega
        rw [hp]; push_cast; ring
      · rw [eqAdd_eval, hy_emb₁ n₁, hy_emb₂ p₂]
        have hn : y negI = y₁ n₁ + y₂ p₂ := by dsimp [y, negI]; split_ifs <;> first | rfl | omega
        rw [hn]; push_cast; ring
    · have hsf := hsound₁ n (y ∘ emb₁) fun E₁ hE₁ => by
        rw [← QuadEq.eval_lift emb₁]
        exact hE _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hE₁)))
      have hsg := hsound₂ n (y ∘ emb₂) fun E₂ hE₂ => by
        rw [← QuadEq.eval_lift emb₂]
        exact hE _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hE₂)))
      have hp : (eqAdd posI (emb₁ p₁) (emb₂ n₂)).eval n y = 0 := hE _ (by simp [eqs])
      have hn : (eqAdd negI (emb₁ n₁) (emb₂ p₂)).eval n y = 0 := hE _ (by simp [eqs])
      rw [eqAdd_eval] at hp hn
      have harg₂ : (fun j : Fin m => (y ∘ emb₂) ⟨j.val, by omega⟩) = fun j : Fin m => y ⟨j.val, by omega⟩ :=
        funext fun j => by simp [Function.comp, emb₂, j.isLt]
      rw [harg₂] at hsg; simp only [Poly.sub_apply]
      have hsf' : (y (emb₁ p₁) : ℤ) - (y (emb₁ n₁) : ℤ) =
          f (Sum.elim (fun _ => n) fun j : Fin m => y ⟨j.val, by omega⟩) := hsf
      have hsg' : (y (emb₂ p₂) : ℤ) - (y (emb₂ n₂) : ℤ) =
          g (Sum.elim (fun _ => n) fun j : Fin m => y ⟨j.val, by omega⟩) := hsg
      omega
  | H4 f g ihf ihg =>
    obtain ⟨k₁, p₁, n₁, eqs₁, hcomp₁, hsound₁⟩ := ihf; obtain ⟨k₂, p₂, n₂, eqs₂, hcomp₂, hsound₂⟩ := ihg
    let k := k₁ + k₂ + 10; let b := m + k₁ + k₂
    let emb₁ : Fin (m + k₁) → Fin (m + k) := fun i => ⟨i.val, by omega⟩
    let emb₂ : Fin (m + k₂) → Fin (m + k) := fun i =>
      if h : i.val < m then ⟨i.val, by omega⟩ else ⟨i.val + k₁, by omega⟩
    let s1 : Fin (m + k) := ⟨b, by omega⟩; let r1 : Fin (m + k) := ⟨b + 1, by omega⟩
    let s2 : Fin (m + k) := ⟨b + 2, by omega⟩; let r2 : Fin (m + k) := ⟨b + 3, by omega⟩
    let s3 : Fin (m + k) := ⟨b + 4, by omega⟩; let r3 : Fin (m + k) := ⟨b + 5, by omega⟩
    let s4 : Fin (m + k) := ⟨b + 6, by omega⟩; let r4 : Fin (m + k) := ⟨b + 7, by omega⟩
    let posI : Fin (m + k) := ⟨b + 8, by omega⟩; let negI : Fin (m + k) := ⟨b + 9, by omega⟩
    let eqs := eqs₁.map (QuadEq.lift emb₁) ++ eqs₂.map (QuadEq.lift emb₂) ++
      [ eqAdd s1 (emb₁ p₁) (emb₂ p₂), eqProdFromSq r1 s1 (emb₁ p₁) (emb₂ p₂),
        eqAdd s2 (emb₁ n₁) (emb₂ n₂), eqProdFromSq r2 s2 (emb₁ n₁) (emb₂ n₂),
        eqAdd s3 (emb₁ p₁) (emb₂ n₂), eqProdFromSq r3 s3 (emb₁ p₁) (emb₂ n₂),
        eqAdd s4 (emb₁ n₁) (emb₂ p₂), eqProdFromSq r4 s4 (emb₁ n₁) (emb₂ p₂),
        eqAdd posI r1 r2, eqAdd negI r3 r4 ]
    refine ⟨k, posI, negI, eqs, fun n t => ?_, fun n y hE => ?_⟩
    · obtain ⟨y₁, hy₁t, hy₁e⟩ := hcomp₁ n t; obtain ⟨y₂, hy₂t, hy₂e⟩ := hcomp₂ n t
      let aP := y₁ p₁; let aN := y₁ n₁; let bP := y₂ p₂; let bN := y₂ n₂
      let auxVal : ℕ → ℕ := fun off => match off with
        | 0 => aP + bP | 1 => aP * bP | 2 => aN + bN | 3 => aN * bN
        | 4 => aP + bN | 5 => aP * bN | 6 => aN + bP | 7 => aN * bP
        | 8 => aP * bP + aN * bN | _ => aP * bN + aN * bP
      let y : Fin (m + k) → ℕ := fun i =>
        if h₁ : i.val < m + k₁ then y₁ ⟨i.val, h₁⟩ else if h₂ : i.val < b then y₂ ⟨i.val - k₁, by omega⟩
        else auxVal (i.val - b)
      have hy_emb₁ : ∀ i, y (emb₁ i) = y₁ i := fun i => by simp [y, emb₁, i.isLt]
      have hy_emb₂ : ∀ i, y (emb₂ i) = y₂ i := fun i => by
        by_cases hlt : i.val < m
        · simp only [emb₂, hlt, ↓reduceDIte, y, show i.val < m + k₁ by omega]
          rw [hy₁t ⟨i.val, hlt⟩, hy₂t ⟨i.val, hlt⟩]
        · simp only [emb₂, hlt, ↓reduceDIte, y, show ¬ i.val + k₁ < m + k₁ by omega,
            show i.val + k₁ < b by omega]
          congr 1; apply Fin.ext; dsimp; omega
      have hy_aux : ∀ (off : ℕ) (hoff : b + off < m + k), y ⟨b + off, hoff⟩ = auxVal off := fun off hoff => by
        simp only [y, show ¬ b + off < m + k₁ by omega, show ¬ b + off < b by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left]
      have hy_s1 : y s1 = auxVal 0 := hy_aux 0 _
      refine ⟨y, fun j => by simp only [y, show j.val < m + k₁ by omega, ↓reduceDIte]; exact hy₁t j, fun E hE => ?_⟩
      simp only [eqs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with (⟨E₁, hE₁, rfl⟩ | ⟨E₂, hE₂, rfl⟩) | hrest
      · rw [QuadEq.eval_lift, show y ∘ emb₁ = y₁ from funext hy_emb₁]; exact hy₁e E₁ hE₁
      · rw [QuadEq.eval_lift, show y ∘ emb₂ = y₂ from funext hy_emb₂]; exact hy₂e E₂ hE₂
      · rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [eqAdd_eval, hy_emb₁ p₁, hy_emb₂ p₂, hy_s1]; dsimp [auxVal, aP, bP]; push_cast; ring
        · rw [eqProdFromSq_eval, hy_emb₁ p₁, hy_emb₂ p₂, hy_aux 1 _, hy_s1]; dsimp [auxVal, aP, bP]
          push_cast; ring
        · rw [eqAdd_eval, hy_emb₁ n₁, hy_emb₂ n₂, hy_aux 2 _]; dsimp [auxVal, aN, bN]; push_cast; ring
        · rw [eqProdFromSq_eval, hy_emb₁ n₁, hy_emb₂ n₂, hy_aux 3 _, hy_aux 2 _]; dsimp [auxVal, aN, bN]
          push_cast; ring
        · rw [eqAdd_eval, hy_emb₁ p₁, hy_emb₂ n₂, hy_aux 4 _]; dsimp [auxVal, aP, bN]; push_cast; ring
        · rw [eqProdFromSq_eval, hy_emb₁ p₁, hy_emb₂ n₂, hy_aux 5 _, hy_aux 4 _]; dsimp [auxVal, aP, bN]
          push_cast; ring
        · rw [eqAdd_eval, hy_emb₁ n₁, hy_emb₂ p₂, hy_aux 6 _]; dsimp [auxVal, aN, bP]; push_cast; ring
        · rw [eqProdFromSq_eval, hy_emb₁ n₁, hy_emb₂ p₂, hy_aux 7 _, hy_aux 6 _]; dsimp [auxVal, aN, bP]
          push_cast; ring
        · rw [eqAdd_eval, hy_aux 8 _, hy_aux 1 _, hy_aux 3 _]; dsimp [auxVal]; push_cast; ring
        · rw [eqAdd_eval, hy_aux 9 _, hy_aux 5 _, hy_aux 7 _]; dsimp [auxVal]; push_cast; ring
    · have hsf := hsound₁ n (y ∘ emb₁) fun E₁ hE₁ => by
        rw [← QuadEq.eval_lift emb₁]
        exact hE _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hE₁)))
      have hsg := hsound₂ n (y ∘ emb₂) fun E₂ hE₂ => by
        rw [← QuadEq.eval_lift emb₂]
        exact hE _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hE₂)))
      have harg₂ : (fun j : Fin m => (y ∘ emb₂) ⟨j.val, by omega⟩) = fun j : Fin m => y ⟨j.val, by omega⟩ :=
        funext fun j => by simp [Function.comp, emb₂, j.isLt]
      rw [harg₂] at hsg
      have hs1 : (eqAdd s1 (emb₁ p₁) (emb₂ p₂)).eval n y = 0 := hE _ (by simp [eqs])
      have hr1 : (eqProdFromSq r1 s1 (emb₁ p₁) (emb₂ p₂)).eval n y = 0 := hE _ (by simp [eqs])
      have hs2 : (eqAdd s2 (emb₁ n₁) (emb₂ n₂)).eval n y = 0 := hE _ (by simp [eqs])
      have hr2 : (eqProdFromSq r2 s2 (emb₁ n₁) (emb₂ n₂)).eval n y = 0 := hE _ (by simp [eqs])
      have hs3 : (eqAdd s3 (emb₁ p₁) (emb₂ n₂)).eval n y = 0 := hE _ (by simp [eqs])
      have hr3 : (eqProdFromSq r3 s3 (emb₁ p₁) (emb₂ n₂)).eval n y = 0 := hE _ (by simp [eqs])
      have hs4 : (eqAdd s4 (emb₁ n₁) (emb₂ p₂)).eval n y = 0 := hE _ (by simp [eqs])
      have hr4 : (eqProdFromSq r4 s4 (emb₁ n₁) (emb₂ p₂)).eval n y = 0 := hE _ (by simp [eqs])
      have hp : (eqAdd posI r1 r2).eval n y = 0 := hE _ (by simp [eqs])
      have hn : (eqAdd negI r3 r4).eval n y = 0 := hE _ (by simp [eqs])
      rw [eqAdd_eval] at hs1 hs2 hs3 hs4 hp hn; rw [eqProdFromSq_eval] at hr1 hr2 hr3 hr4
      have hprod : ∀ a b s' p' : ℤ, s' - a - b = 0 → 2 * p' + a ^ 2 + b ^ 2 - s' ^ 2 = 0 → p' = a * b :=
        fun a b s' p' h1 h2 => by have hs' : s' = a + b := (by omega); subst hs'; linarith
      have hp1 := hprod _ _ _ _ hs1 hr1; have hp2 := hprod _ _ _ _ hs2 hr2
      have hp3 := hprod _ _ _ _ hs3 hr3; have hp4 := hprod _ _ _ _ hs4 hr4
      simp only [Poly.mul_apply]
      have hsf' : (y (emb₁ p₁) : ℤ) - (y (emb₁ n₁) : ℤ) =
          f (Sum.elim (fun _ => n) fun j : Fin m => y ⟨j.val, by omega⟩) := hsf
      have hsg' : (y (emb₂ p₂) : ℤ) - (y (emb₂ n₂) : ℤ) =
          g (Sum.elim (fun _ => n) fun j : Fin m => y ⟨j.val, by omega⟩) := hsg
      rw [← hsf', ← hsg']; linarith

/-- Every `Dioph` set `S ⊆ ℕ^1` is represented by a `QuadDiophSystem r s` with `0 < s`. -/
theorem dioph_to_quadSystem {S : Set (Fin 1 → ℕ)} (hS : Dioph S) :
    ∃ (r s : ℕ) (Q : QuadDiophSystem r s), 0 < s ∧
      ∀ n : ℕ, (fun _ : Fin 1 => n) ∈ S ↔ Q.Solves n := by
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨m, q, hq⟩ := poly_fin_vars p
  obtain ⟨k, posI, negI, eqs, hcomp, hsound⟩ := compile_poly_to_quadEqs q
  let allEqs : List (QuadEq (m + k)) := eqSubVar posI negI :: eqs
  refine ⟨m + k, allEqs.length, quadSystemOfList allEqs, by simp [allEqs], fun n => ?_⟩
  rw [hp (fun _ => n), hq n]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨y, hyt, hye⟩ := hcomp n t
    refine ⟨y, fun e => ?_⟩
    have hmem : allEqs[e.val] ∈ allEqs := List.getElem_mem e.isLt
    change allEqs[e.val].eval n y = 0
    simp only [allEqs, List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · rw [hhead, eqSubVar_eval]
      rw [hsound n y hye]
      have harg : (fun j : Fin m => y ⟨j.val, by omega⟩) = t := funext hyt
      rwa [harg]
    · exact hye _ htail
  · rintro ⟨y, hy⟩
    have hall : ∀ E ∈ allEqs, E.eval n y = 0 := by
      intro E hE
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hE
      exact hy ⟨idx, hidx⟩
    have hhead : (eqSubVar posI negI).eval n y = 0 := hall _ (by simp [allEqs])
    have htail : ∀ E ∈ eqs, E.eval n y = 0 := fun E hE => hall E (by simp [allEqs, hE])
    rw [eqSubVar_eval] at hhead
    refine ⟨fun j : Fin m => y ⟨j.val, by omega⟩, ?_⟩
    rw [← hsound n y htail]
    exact hhead

/-- **Any Diophantine Set Compiles to a Fixed Monogenic Affine `ℤ`-VASS (`dioph_to_monogenicVASS`):**
Every `Dioph` set `S ⊆ ℕ^1` reduces via an explicit affine initial-vector map `n ↦ quadInitCfg Q n`
to reachability in a fixed monogenic affine `ℤ`-VASS `quadVASS Q` of positive dimension `0 < d`. -/
theorem dioph_to_monogenicVASS {S : Set (Fin 1 → ℕ)} (hS : Dioph S) :
    ∃ (r s : ℕ) (Q : QuadDiophSystem r s), 0 < 3 * r + s ∧ IsMonogenic (quadVASS Q) ∧
      ∀ n : ℕ, (fun _ : Fin 1 => n) ∈ S ↔
        Reachable (quadVASS Q) (quadInitCfg Q n) (quadTargetCfg Q) := by
  obtain ⟨r, s, Q, hs, hQ⟩ := dioph_to_quadSystem hS
  exact ⟨r, s, Q, by omega, quadVASS_isMonogenic Q,
    fun n => (hQ n).trans (quadSystem_iff_reachable Q n)⟩

end PolyToQuad

/-! ## Section 4: Jones–Matiyasevich Diophantine Arithmetization of `2`-Counter Minsky Halting -/

section JonesMatiyasevich

open Dioph

/-- Binomial coefficient extraction formula: for `k ≤ n`,
`n.choose k = ((2^n + 2)^n / (2^n + 1)^k) % (2^n + 1)`. -/
theorem choose_eq_div_mod (n k : ℕ) (hk : k ≤ n) :
    Nat.choose n k = ((2 ^ n + 2) ^ n / (2 ^ n + 1) ^ k) % (2 ^ n + 1) := by
  let u : ℕ := 2 ^ n + 1; have hu_pos : 0 < u := Nat.succ_pos _
  have hsum_all : ∑ j ∈ Finset.range (n + 1), n.choose j = 2 ^ n := Nat.sum_range_choose n
  have hbinom : (u + 1) ^ n = ∑ j ∈ Finset.range (n + 1), n.choose j * u ^ j := by
    rw [add_pow]; exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  let low := ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j < k), n.choose j * u ^ j
  let high := ∑ j ∈ (Finset.range (n + 1)).filter (fun j => k < j), n.choose j * u ^ j
  have hsplit : (u + 1) ^ n = low + (n.choose k * u ^ k + high) := by
    rw [hbinom, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun j => j < k)]
    congr 1
    have hrest : (Finset.range (n + 1)).filter (fun j => ¬ j < k) =
        insert k ((Finset.range (n + 1)).filter (fun j => k < j)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
    rw [hrest, Finset.sum_insert (by simp)]
  have hlow_lt : low < u ^ k := by
    cases k with
    | zero => simp [low]
    | succ k' =>
      calc low ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j < k' + 1), n.choose j * u ^ k' :=
            Finset.sum_le_sum fun j hj =>
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu_pos (by simp only [Finset.mem_filter] at hj; omega))
        _ = (∑ j ∈ (Finset.range (n + 1)).filter (fun j => j < k' + 1), n.choose j) * u ^ k' := by rw [Finset.sum_mul]
        _ ≤ 2 ^ n * u ^ k' := Nat.mul_le_mul_right _ (hsum_all ▸ Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ < u * u ^ k' := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hu_pos)
        _ = u ^ (k' + 1) := by rw [pow_succ']
  obtain ⟨q, hq⟩ : u ^ (k + 1) ∣ high := Finset.dvd_sum fun j hj =>
    dvd_mul_of_dvd_right (pow_dvd_pow u (by simp only [Finset.mem_filter] at hj; omega)) _
  have hck_lt : n.choose k < u := by
    have := hsum_all ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : k < n + 1))
    omega
  have heq : (2 ^ n + 2) ^ n = low + u ^ k * (n.choose k + u * q) := by
    rw [show 2 ^ n + 2 = u + 1 by omega, hsplit, hq, pow_succ]; ring
  rw [heq, Nat.add_mul_div_left _ _ (Nat.pow_pos hu_pos), Nat.div_eq_of_lt hlow_lt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hck_lt]

/-- Binomial coefficient `Nat.choose (f v) (g v)` is a Diophantine function (`DiophFn`). -/
theorem choose_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.choose (f v) (g v) := by
  refine diophFn_comp2 df dg ((diophFn_vec _).2 ?_)
  have h2pow : DiophFn (fun v : Vector3 ℕ 3 => 2 ^ v &1) := Dioph.pow_dioph (D.2) (D&1)
  have hquot : DiophFn (fun v : Vector3 ℕ 3 =>
      ((2 ^ v &1 + 2) ^ v &1 / (2 ^ v &1 + 1) ^ v &2) % (2 ^ v &1 + 1)) :=
    (Dioph.pow_dioph (h2pow D+ D.2) (D&1) D/ Dioph.pow_dioph (h2pow D+ D.1) (D&2)) D% (h2pow D+ D.1)
  refine Dioph.ext (((D&1 D< D&2) D∧ (D&0 D= D.0)) D∨ ((D&2 D≤ D&1) D∧ (D&0 D= hquot))) fun v => ?_
  change ((v &1 < v &2 ∧ v &0 = 0) ∨
      (v &2 ≤ v &1 ∧ v &0 = ((2 ^ v &1 + 2) ^ v &1 / (2 ^ v &1 + 1) ^ v &2) % (2 ^ v &1 + 1))) ↔
      Nat.choose (v &1) (v &2) = v &0
  by_cases hlt : v &1 < v &2
  · simp [hlt, show ¬ v &2 ≤ v &1 by omega, Nat.choose_eq_zero_of_lt hlt, eq_comm]
  · have hle : v &2 ≤ v &1 := by omega
    rw [choose_eq_div_mod (v &1) (v &2) hle]; simp [hlt, hle, eq_comm]

/-- Bitwise masking relation `a ≼ b`: every `1`-bit of `a` is a `1`-bit of `b`. -/
def BitMask (a b : ℕ) : Prop :=
  ∀ j : ℕ, a.testBit j = true → b.testBit j = true

/-- **Lucas Mod-2 Characterization of Bitwise Masking (`bitMask_iff_choose_odd`):**
`BitMask a b` holds if and only if `Nat.choose b a % 2 = 1`. -/
theorem bitMask_iff_choose_odd (a b : ℕ) : BitMask a b ↔ Nat.choose b a % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb0 : b = 0
    · subst hb0; cases a with
      | zero => simp [BitMask]
      | succ a' =>
        simp only [Nat.choose_zero_succ, Nat.zero_mod, zero_ne_one, iff_false]
        intro hbm
        have h0 : a' + 1 = 0 := Nat.eq_of_testBit_eq fun j => by
          cases hb : (a' + 1).testBit j
          · simp
          · have := hbm j hb; simp at this
        omega
    · have hlucas : Nat.choose b a % 2 =
          (Nat.choose (b % 2) (a % 2) * Nat.choose (b / 2) (a / 2)) % 2 :=
        Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := b) (k := a)
      have hsplit : BitMask a b ↔ (a.testBit 0 = true → b.testBit 0 = true) ∧ BitMask (a / 2) (b / 2) :=
        ⟨fun h => ⟨h 0, fun j hj => by simpa [Nat.testBit_succ] using h (j + 1) (by rwa [Nat.testBit_succ])⟩,
         fun ⟨h0, hhi⟩ j hj => by cases j with
           | zero => exact h0 hj | succ j' => rw [Nat.testBit_succ] at hj ⊢; exact hhi j' hj⟩
      have hih : BitMask (a / 2) (b / 2) ↔ Nat.choose (b / 2) (a / 2) % 2 = 1 :=
        ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by omega)) (a / 2)
      rw [hsplit, hih, hlucas]
      have hbit0 : (a.testBit 0 = true → b.testBit 0 = true) ↔ Nat.choose (b % 2) (a % 2) = 1 := by
        rw [Nat.testBit_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]
      rw [hbit0]; rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]

/-- Bitwise masking `BitMask (f v) (g v)` is Diophantine (`bitMask_dioph`). -/
theorem bitMask_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    Dioph {v | BitMask (f v) (g v)} := by
  have hD : Dioph {v | Nat.choose (g v) (f v) % 2 = 1} :=
    (choose_dioph dg df D% D.2) D= D.1
  exact Dioph.ext hD fun v => (bitMask_iff_choose_odd (f v) (g v)).symm

/-- Universal Diophantine conjunction over `Fin n`. -/
theorem dioph_forall_fin {α : Type} {n : ℕ} (P : Fin n → Set (α → ℕ))
    (hP : ∀ i : Fin n, Dioph (P i)) :
    Dioph {v : α → ℕ | ∀ i : Fin n, v ∈ P i} := by
  induction n with
  | zero =>
    refine Dioph.ext (D.0 D= D.0) fun v => ?_
    simp
  | succ n ih =>
    have hhead : Dioph (P 0) := hP 0
    have htail : Dioph {v : α → ℕ | ∀ i : Fin n, v ∈ P i.succ} :=
      ih (fun i => P i.succ) (fun i => hP i.succ)
    refine Dioph.ext (hhead D∧ htail) fun v => ?_
    exact (Fin.forall_fin_succ (P := fun i : Fin (n + 1) => v ∈ P i)).symm

/-- Finite sum of Diophantine functions over `Fin n` is Diophantine. -/
theorem diophFn_sum_fin {α : Type} {n : ℕ} (f : Fin n → (α → ℕ) → ℕ)
    (hf : ∀ i : Fin n, DiophFn (f i)) :
    DiophFn fun v => ∑ i : Fin n, f i v := by
  induction n with
  | zero =>
    have h0 : (fun v : α → ℕ => ∑ i : Fin 0, f i v) = Function.const (α → ℕ) 0 := by
      funext v; simp
    rw [h0]; exact const_dioph 0
  | succ n ih =>
    have hsum : DiophFn fun v => f 0 v + ∑ i : Fin n, f i.succ v :=
      hf 0 D+ ih (fun i => f i.succ) (fun i => hf i.succ)
    have heq : (fun v : α → ℕ => f 0 v + ∑ i : Fin n, f i.succ v) =
        (fun v : α → ℕ => ∑ i : Fin (n + 1), f i v) := by
      funext v; exact (Fin.sum_univ_succ (fun i => f i v)).symm
    rwa [heq] at hsum

/-! ### Base-`Q = 2^(m + 1)` Carry-Free Block-Digit Calculus -/

/-- Base-`Q` digit `t` of a natural number `A`: `(A / Q^t) % Q`. -/
def blockDigit (Q t A : ℕ) : ℕ := (A / Q ^ t) % Q

/-- Geometric sum `∑_{t = 0}^{T} Q ^ t`. -/
def onesMask (Q T : ℕ) : ℕ := ∑ t ∈ Finset.range (T + 1), Q ^ t

/-- Unique algebraic characterization of `onesMask Q T` for `Q ≥ 2`:
`(Q - 1) * I + 1 = Q ^ (T + 1) ↔ I = onesMask Q T`. -/
theorem onesMask_eq_iff (Q T I : ℕ) (hQ : 2 ≤ Q) :
    (Q - 1) * I + 1 = Q ^ (T + 1) ↔ I = onesMask Q T := by
  have hgeom : (Q - 1) * onesMask Q T + 1 = Q ^ (T + 1) := by
    induction T with
    | zero =>
      simp only [onesMask, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
        pow_one]
      omega
    | succ T ih =>
      unfold onesMask at ih ⊢
      rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
      have h1 : Q - 1 + 1 = Q := by omega
      calc Q ^ (T + 1) + (Q - 1) * Q ^ (T + 1)
          = (1 + (Q - 1)) * Q ^ (T + 1) := by ring
        _ = Q * Q ^ (T + 1) := by rw [add_comm, h1]
        _ = Q ^ (T + 1 + 1) := (pow_succ' Q (T + 1)).symm
  constructor
  · intro h
    have hmul : (Q - 1) * I = (Q - 1) * onesMask Q T := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q - 1) hmul
  · rintro rfl; exact hgeom

/-- Base-`Q` equality principle: two natural numbers with identical base-`Q` digits (`Q ≥ 2`)
are equal. -/
theorem eq_of_forall_blockDigit_eq {Q A B : ℕ} (hQ : 2 ≤ Q)
    (h : ∀ t : ℕ, blockDigit Q t A = blockDigit Q t B) : A = B := by
  have hzero : ∀ X : ℕ, (∀ t, blockDigit Q t X = 0) → X = 0 := fun X => by
    induction X using Nat.strong_induction_on with
    | h X ih =>
      intro hd; by_cases hX0 : X = 0
      · exact hX0
      · have hXdiv : X / Q = 0 := ih (X / Q) (Nat.div_lt_self (Nat.pos_of_ne_zero hX0) hQ) fun t => by
          simpa [blockDigit, pow_succ', ← Nat.div_div_eq_div_mul] using hd (t + 1)
        have hXmod : X % Q = 0 := by simpa [blockDigit] using hd 0
        have := Nat.div_add_mod X Q; rw [hXdiv, hXmod, mul_zero, zero_add] at this; exact this.symm
  induction A using Nat.strong_induction_on generalizing B with
  | h A ih =>
    by_cases hA0 : A = 0
    · subst hA0; exact (hzero B fun t => (h t).symm.trans (by simp [blockDigit])).symm
    · have hmod : A % Q = B % Q := by simpa [blockDigit] using h 0
      have hdiv : A / Q = B / Q := ih (A / Q) (Nat.div_lt_self (Nat.pos_of_ne_zero hA0) hQ) fun t => by
        simpa [blockDigit, pow_succ', ← Nat.div_div_eq_div_mul] using h (t + 1)
      rw [← Nat.div_add_mod A Q, ← Nat.div_add_mod B Q, hdiv, hmod]

/-- Exact base-`Q` digits of `∑_{t ≤ T} d_t * Q ^ t` when `∀ t ≤ T, d_t < Q`. -/
theorem blockDigit_sum_base {Q T : ℕ} (hQ : 2 ≤ Q) (d : ℕ → ℕ) (hd : ∀ t ≤ T, d t < Q) :
    ∀ t : ℕ, blockDigit Q t (∑ j ∈ Finset.range (T + 1), d j * Q ^ j) =
      if t ≤ T then d t else 0 := by
  induction T generalizing d with
  | zero =>
    intro t
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    cases t with
    | zero =>
      simp only [blockDigit, pow_zero, Nat.div_one, le_refl, ↓reduceIte]
      exact Nat.mod_eq_of_lt (hd 0 le_rfl)
    | succ t =>
      have hlt : d 0 < Q ^ (t + 1) :=
        lt_of_lt_of_le (hd 0 le_rfl) (le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ t + 1)))
      simp [blockDigit, Nat.div_eq_of_lt hlt]
  | succ T ih =>
    intro t
    have hsplit : (∑ j ∈ Finset.range (T + 2), d j * Q ^ j) =
        d 0 + Q * (∑ j ∈ Finset.range (T + 1), d (j + 1) * Q ^ j) := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']; ring
    rw [hsplit]
    cases t with
    | zero =>
      simp only [blockDigit, pow_zero, Nat.div_one, Nat.zero_le, ↓reduceIte]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0 (Nat.zero_le _))]
    | succ t =>
      unfold blockDigit
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega : 0 < Q),
        Nat.div_eq_of_lt (hd 0 (Nat.zero_le _)), zero_add]
      have hstep := ih (fun j => d (j + 1)) (fun j hj => hd (j + 1) (by omega)) t
      simpa [blockDigit] using hstep

/-- Carry-free base-`Q` addition: if `blockDigit Q t A + blockDigit Q t B < Q` for all `t`,
then `blockDigit Q t (A + B) = blockDigit Q t A + blockDigit Q t B` for all `t`. -/
theorem blockDigit_add_of_lt {Q A B : ℕ} (hQ : 2 ≤ Q)
    (h : ∀ t : ℕ, blockDigit Q t A + blockDigit Q t B < Q) :
    ∀ t : ℕ, blockDigit Q t (A + B) = blockDigit Q t A + blockDigit Q t B := by
  intro t
  induction t generalizing A B with
  | zero =>
    have h0 : A % Q + B % Q < Q := by simpa [blockDigit] using h 0
    simp only [blockDigit, pow_zero, Nat.div_one]
    have hA := Nat.div_add_mod A Q
    have hB := Nat.div_add_mod B Q
    have hAB : A + B = (A % Q + B % Q) + Q * (A / Q + B / Q) := by rw [mul_add]; omega
    rw [hAB, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  | succ t ih =>
    have h0 : A % Q + B % Q < Q := by simpa [blockDigit] using h 0
    have hdiv : (A + B) / Q = A / Q + B / Q := by
      have hA := Nat.div_add_mod A Q
      have hB := Nat.div_add_mod B Q
      have hAB : A + B = (A % Q + B % Q) + Q * (A / Q + B / Q) := by rw [mul_add]; omega
      rw [hAB, Nat.add_mul_div_left _ _ (by omega : 0 < Q), Nat.div_eq_of_lt h0, zero_add]
    unfold blockDigit
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    exact ih fun j => by
      have hj := h (j + 1)
      simp only [blockDigit, pow_succ', ← Nat.div_div_eq_div_mul] at hj ⊢
      exact hj

/-- Carry-free base-`Q` finite sum over `Fin n`. -/
theorem blockDigit_sum_fin_of_lt {Q n : ℕ} (hQ : 2 ≤ Q) (f : Fin n → ℕ)
    (h : ∀ t : ℕ, (∑ i : Fin n, blockDigit Q t (f i)) < Q) :
    ∀ t : ℕ, blockDigit Q t (∑ i : Fin n, f i) = ∑ i : Fin n, blockDigit Q t (f i) := by
  induction n with
  | zero =>
    intro t; simp [blockDigit]
  | succ n ih =>
    intro t
    have htail_lt : ∀ t' : ℕ, (∑ i : Fin n, blockDigit Q t' (f i.succ)) < Q := by
      intro t'
      have ht' := h t'
      rw [Fin.sum_univ_succ] at ht'
      omega
    have iht := ih (fun i => f i.succ) htail_lt
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rw [blockDigit_add_of_lt hQ (fun t' => by rw [iht t']; simpa [Fin.sum_univ_succ] using h t') t, iht t]

/-- Multiplying by `Q` shifts base-`Q` digits up by one position. -/
theorem blockDigit_mul_Q {Q : ℕ} (hQ : 2 ≤ Q) (A : ℕ) :
    blockDigit Q 0 (Q * A) = 0 ∧ ∀ t : ℕ, blockDigit Q (t + 1) (Q * A) = blockDigit Q t A := by
  refine ⟨by simp [blockDigit], fun t => ?_⟩
  simp only [blockDigit, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_right _ (by omega : 0 < Q)]

/-- Digits of `c * Q ^ k` when `c < Q`. -/
theorem blockDigit_mul_pow {Q c k : ℕ} (hQ : 2 ≤ Q) (hc : c < Q) (t : ℕ) :
    blockDigit Q t (c * Q ^ k) = if t = k then c else 0 := by
  have h : c * Q ^ k = ∑ j ∈ Finset.range (k + 1), (if j = k then c else 0) * Q ^ j := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [h, blockDigit_sum_base hQ (fun j => if j = k then c else 0) (fun j _ => by split_ifs <;> omega)]
  split_ifs <;> first | rfl | omega

/-- Digits of `c * onesMask Q T` when `c < Q`. -/
theorem blockDigit_mul_onesMask {Q T c : ℕ} (hQ : 2 ≤ Q) (hc : c < Q) (t : ℕ) :
    blockDigit Q t (c * onesMask Q T) = if t ≤ T then c else 0 := by
  have h : c * onesMask Q T = ∑ j ∈ Finset.range (T + 1), c * Q ^ j := by
    unfold onesMask
    rw [Finset.mul_sum]
  rw [h, blockDigit_sum_base hQ (fun _ => c) (fun _ _ => hc)]

/-- Convenience lemma: carry-free base-`Q` sum of `n < Q` terms each with digits `≤ 1`. -/
theorem blockDigit_sum_fin_le_one {Q n : ℕ} (hQ : 2 ≤ Q) (f : Fin n → ℕ)
    (hf : ∀ i t, blockDigit Q t (f i) ≤ 1) (hn : n < Q) (t : ℕ) :
    blockDigit Q t (∑ i : Fin n, f i) = ∑ i : Fin n, blockDigit Q t (f i) :=
  blockDigit_sum_fin_of_lt hQ f (fun u =>
    calc ∑ i : Fin n, blockDigit Q u (f i) ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => hf i u
      _ = n := by simp
      _ < Q := hn) t

/-- Exact bit-level decomposition of `A.testBit j` into base-`2^B` block digits (`B ≥ 1`). -/
theorem testBit_eq_blockDigit_testBit {B : ℕ} (hB : 0 < B) (A j : ℕ) :
    A.testBit j = (blockDigit (2 ^ B) (j / B) A).testBit (j % B) := by
  have hmod : j % B < B := Nat.mod_lt j hB
  have hdiv : j = (j / B) * B + j % B := by
    rw [mul_comm]; exact (Nat.div_add_mod j B).symm
  conv_lhs => rw [hdiv]
  unfold blockDigit
  rw [Nat.testBit_mod_two_pow, decide_eq_true hmod, Bool.true_and, ← pow_mul, mul_comm B (j / B)]
  rw [Nat.testBit_div_two_pow, add_comm]

/-- **Block-wise Decomposition of `BitMask` (`bitMask_iff_forall_blockDigit`):**
For `B > 0` and `Q = 2^B`, `BitMask A C` holds iff `BitMask (blockDigit Q t A) (blockDigit Q t C)`
holds independently at every block index `t : ℕ`. -/
theorem bitMask_iff_forall_blockDigit {B : ℕ} (hB : 0 < B) (A C : ℕ) :
    BitMask A C ↔ ∀ t : ℕ, BitMask (blockDigit (2 ^ B) t A) (blockDigit (2 ^ B) t C) := by
  constructor
  · intro h t r hr
    have hlt : r < B := by
      by_contra hge
      have hge' : B ≤ r := by omega
      have hdlt : blockDigit (2 ^ B) t A < 2 ^ B := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have h0 : (blockDigit (2 ^ B) t A).testBit r = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hdlt (Nat.pow_le_pow_right (by omega) hge'))
      rw [h0] at hr; cases hr
    have hdiv : (t * B + r) / B = t := by
      rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hlt, add_zero]
    have hmod : (t * B + r) % B = r := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have h1 := testBit_eq_blockDigit_testBit hB A (t * B + r)
    have h2 := testBit_eq_blockDigit_testBit hB C (t * B + r)
    rw [hdiv, hmod] at h1 h2
    rw [← h2]
    exact h (t * B + r) (by rwa [h1])
  · intro h j hj
    rw [testBit_eq_blockDigit_testBit hB] at hj ⊢
    exact h (j / B) (j % B) hj

/-- `BitMask d 0 ↔ d = 0`. -/
theorem bitMask_zero_iff (d : ℕ) : BitMask d 0 ↔ d = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.zero_testBit]
    cases hbit : d.testBit j
    · rfl
    · have := h j hbit; simp at this
  · rintro rfl j hj; simp at hj

/-- `BitMask d 1 ↔ d ≤ 1`. -/
theorem bitMask_one_iff (d : ℕ) : BitMask d 1 ↔ d ≤ 1 := by
  constructor
  · intro h
    have hdiv : d / 2 = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [Nat.zero_testBit]
      cases hbit : (d / 2).testBit j
      · rfl
      · have h1 := h (j + 1) (by rwa [Nat.testBit_succ])
        have hlt : (1 : ℕ) < 2 ^ (j + 1) := by
          have : 2 ≤ 2 ^ (j + 1) := by
            calc 2 = 2 ^ 1 := by simp
              _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [Nat.testBit_lt_two_pow hlt] at h1; cases h1
    have := Nat.div_add_mod d 2
    have := Nat.mod_lt d (by omega : 0 < 2)
    omega
  · intro hle j hj
    have hd : d = 0 ∨ d = 1 := by omega
    rcases hd with rfl | rfl
    · simp at hj
    · exact hj

/-- `BitMask d (2^m - 1) ↔ d < 2^m`. -/
theorem bitMask_two_pow_sub_one_iff (m d : ℕ) : BitMask d (2 ^ m - 1) ↔ d < 2 ^ m := by
  have hbit_mask : ∀ j : ℕ, (2 ^ m - 1).testBit j = decide (j < m) := by
    intro j
    exact Nat.testBit_two_pow_sub_one m j
  constructor
  · intro h
    by_contra hge
    have hdiv_ne : d / 2 ^ m ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨by positivity, by omega⟩
    have hex : ∃ k, (d / 2 ^ m).testBit k = true := by
      by_contra hall; push Not at hall
      apply hdiv_ne; apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.zero_testBit]
      cases hb : (d / 2 ^ m).testBit k
      · rfl
      · exact absurd hb (hall k)
    obtain ⟨k, hk⟩ := hex
    have hdm : d.testBit (m + k) = true := by
      rw [Nat.testBit_div_two_pow, Nat.add_comm] at hk
      exact hk
    have hbad := h (m + k) hdm
    rw [hbit_mask] at hbad
    simp only [decide_eq_true_eq] at hbad; omega
  · intro hlt j hj
    rw [hbit_mask, decide_eq_true_eq]
    by_contra hge
    have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega : m ≤ j)))
    rw [h0] at hj; cases hj

/-- Guard-bit characterization for single-block zero testing (`m ≥ 1`, `x < 2^m`, `z ≤ 1`):
`BitMask (2^m * z) (x + (2^m - 1)) ∧ BitMask (x + (2^m - 1)) ((2^m - 1) + 2^m * z)`
holds iff `z = if x = 0 then 0 else 1`. -/
theorem single_block_pos_indicator_iff {m x z : ℕ} (hx : x < 2 ^ m) (hz : z ≤ 1) :
    (BitMask (2 ^ m * z) (x + (2 ^ m - 1)) ∧
      BitMask (x + (2 ^ m - 1)) ((2 ^ m - 1) + 2 ^ m * z)) ↔
    z = if x = 0 then 0 else 1 := by
  have hm_pos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  have hbit_lhs : (x + (2 ^ m - 1)).testBit m = decide (x ≠ 0) := by
    by_cases hx0 : x = 0
    · subst hx0
      simp only [zero_add, ne_eq, not_true_eq_false, decide_false]
      exact Nat.testBit_lt_two_pow (by omega)
    · simp only [ne_eq, hx0, not_false_eq_true, decide_true]
      have hwrite : x + (2 ^ m - 1) = (x - 1) + 2 ^ m := by omega
      rw [hwrite, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : ((x - 1) + 2 ^ m) / 2 ^ m = 1 := by
        have := Nat.add_mul_div_left (x - 1) 1 hm_pos
        rw [mul_one, Nat.div_eq_of_lt (by omega : x - 1 < 2 ^ m), zero_add] at this
        exact this
      rw [hdiv]; decide
  have hbit_rhs : ((2 ^ m - 1) + 2 ^ m * z).testBit m = decide (z = 1) := by
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
    · simp only [mul_zero, add_zero, zero_ne_one, decide_false]
      exact Nat.testBit_lt_two_pow (by omega)
    · simp only [mul_one, decide_true]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : ((2 ^ m - 1) + 2 ^ m) / 2 ^ m = 1 := by
        have := Nat.add_mul_div_left (2 ^ m - 1) 1 hm_pos
        rw [mul_one, Nat.div_eq_of_lt (by omega : 2 ^ m - 1 < 2 ^ m), zero_add] at this
        exact this
      rw [hdiv]; decide
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hx0 : x = 0
    · simp only [hx0, ↓reduceIte]
      by_contra hz0
      have hz1 : z = 1 := by omega
      subst hz1
      have hset : (2 ^ m * 1).testBit m = true := by simp [Nat.testBit_two_pow_self]
      have hbad := h1 m hset
      rw [hbit_lhs] at hbad; simp [hx0] at hbad
    · simp only [hx0, ↓reduceIte]
      have hset : (x + (2 ^ m - 1)).testBit m = true := by rw [hbit_lhs]; simp [hx0]
      have hgood := h2 m hset
      rw [hbit_rhs] at hgood; simpa using hgood
  · intro hzeq
    by_cases hx0 : x = 0
    · simp only [hx0, ↓reduceIte] at hzeq
      subst hx0; subst hzeq
      refine ⟨fun j hj => by simp at hj, fun j hj => by simpa using hj⟩
    · simp only [hx0, ↓reduceIte] at hzeq
      subst hzeq
      have h2m1 : (2 ^ m - 1) + 2 ^ m * 1 = 2 ^ (m + 1) - 1 := by
        rw [pow_succ']; omega
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · simp only [mul_one, Nat.testBit_two_pow, decide_eq_true_eq] at hj
        subst hj
        rw [hbit_lhs]; simp [hx0]
      · rw [h2m1]
        exact (bitMask_two_pow_sub_one_iff (m + 1) (x + (2 ^ m - 1))).mpr (by rw [pow_succ']; omega) j hj

/-! ### Jones–Matiyasevich (1984) Diophantine Arithmetization of `Minsky2CM` Halting -/

/-- Decidable halting-PC check for a `2`-counter Minsky machine `M` at clamped index `i : Fin (L + 1)`:
`true` iff `i = L` (out-of-bounds) or `M.prog[i]? = some .halt`. -/
def isHaltingIdx (M : Minsky2CM) (i : Fin (M.prog.length + 1)) : Bool :=
  match M.prog[i.val]? with
  | none => true
  | some .halt => true
  | _ => false

/-- Clamped next-PC index in `Fin (M.prog.length + 1)`: maps any `pc ≥ L` to `L`. -/
def clampIdx (L pc : ℕ) : Fin (L + 1) :=
  ⟨min pc L, by omega⟩

/-- Witness index type for the Jones–Matiyasevich trace of `M : Minsky2CM`:
`13` scalar parameters (`T, m, H, Q, I, X, Y, Z_X, W_X, Z_Y, W_Y, x_end, y_end`)
plus `3 * (L + 1)` state-track numbers (`S, S_pos, S_zero : Fin (L + 1) → ℕ`). -/
abbrev JMIdx (L : ℕ) := Fin 13 ⊕ (Fin 3 × Fin (L + 1))

/-- Full Jones–Matiyasevich Diophantine trace predicate for `M : Minsky2CM` on input `n : ℕ`. -/
def JMTraceCond (M : Minsky2CM) (n : ℕ) (w : JMIdx M.prog.length → ℕ) : Prop :=
  let L := M.prog.length
  let T := w (Sum.inl 0)
  let m := w (Sum.inl 1)
  let H := w (Sum.inl 2)
  let Q := w (Sum.inl 3)
  let I := w (Sum.inl 4)
  let X := w (Sum.inl 5)
  let Y := w (Sum.inl 6)
  let ZX := w (Sum.inl 7)
  let WX := w (Sum.inl 8)
  let ZY := w (Sum.inl 9)
  let WY := w (Sum.inl 10)
  let xEnd := w (Sum.inl 11)
  let yEnd := w (Sum.inl 12)
  let S : Fin (L + 1) → ℕ := fun i => w (Sum.inr (0, i))
  let Spos : Fin (L + 1) → ℕ := fun i => w (Sum.inr (1, i))
  let Szero : Fin (L + 1) → ℕ := fun i => w (Sum.inr (2, i))
  let F := (H - 1) * I
  let nextInto : Fin (L + 1) → ℕ := fun j =>
    ∑ i : Fin (L + 1),
      match M.prog[i.val]? with
      | some (.inc _ nxt) => if clampIdx L nxt = j then S i else 0
      | some (.decJump _ nz ns) =>
        (if clampIdx L nz = j then Szero i else 0) +
        (if clampIdx L ns = j then Spos i else 0)
      | _ => 0
  let incX := ∑ i : Fin (L + 1), match M.prog[i.val]? with | some (.inc 0 _) => S i | _ => 0
  let decX := ∑ i : Fin (L + 1), match M.prog[i.val]? with | some (.decJump 0 _ _) => Spos i | _ => 0
  let incY := ∑ i : Fin (L + 1), match M.prog[i.val]? with | some (.inc 1 _) => S i | _ => 0
  let decY := ∑ i : Fin (L + 1), match M.prog[i.val]? with | some (.decJump 1 _ _) => Spos i | _ => 0
  let haltSum := ∑ i : Fin (L + 1), if isHaltingIdx M i then S i else 0
  -- (1) Base and mask parameters
  1 ≤ m ∧ H = 2 ^ m ∧ Q = 2 * H ∧
  n < H ∧ xEnd < H ∧ yEnd < H ∧ L + 2 ≤ H ∧
  (Q - 1) * I + 1 = Q ^ (T + 1) ∧
  -- (2) State track masks, partition of unity, and exact halting at `t = T`
  (∀ i : Fin (L + 1), BitMask (S i) I) ∧
  (∑ i : Fin (L + 1), S i) = I ∧
  haltSum = Q ^ T ∧
  -- (3) Register bounds and positive/zero indicator masks
  BitMask X F ∧ BitMask Y F ∧
  BitMask ZX I ∧ ZX + WX = I ∧
  BitMask (H * ZX) (X + F) ∧ BitMask (X + F) (F + H * ZX) ∧
  BitMask ZY I ∧ ZY + WY = I ∧
  BitMask (H * ZY) (Y + F) ∧ BitMask (Y + F) (F + H * ZY) ∧
  -- (4) `decJump` branch splitting into `Spos` and `Szero`
  (∀ i : Fin (L + 1), Spos i + Szero i = S i) ∧
  (∀ i : Fin (L + 1), match M.prog[i.val]? with
    | some (.decJump 0 _ _) => BitMask (Spos i) ZX ∧ BitMask (Szero i) WX
    | some (.decJump 1 _ _) => BitMask (Spos i) ZY ∧ BitMask (Szero i) WY
    | _ => True) ∧
  -- (5) State transition equations for every `j : Fin (L + 1)`
  (∀ j : Fin (L + 1), S j = (if j.val = 0 then 1 else 0) + Q * nextInto j) ∧
  -- (6) Register `X` and `Y` transition equations
  X + Q * decX + xEnd * Q ^ (T + 1) = n + Q * X + Q * incX ∧
  Y + Q * decY + yEnd * Q ^ (T + 1) = Q * Y + Q * incY

/-- Helper: rewrite a register-filtered `decJump` sum to a literal-register match sum. -/
private theorem jm_decSum_eq (M : Minsky2CM) (f : Fin (M.prog.length + 1) → ℕ) :
    ((∑ i : Fin (M.prog.length + 1), match M.prog[i.val]? with
        | some (.decJump r' _ _) => if r' = 0 then f i else 0 | _ => 0) =
      ∑ i : Fin (M.prog.length + 1), match M.prog[i.val]? with | some (.decJump 0 _ _) => f i | _ => 0) ∧
    ((∑ i : Fin (M.prog.length + 1), match M.prog[i.val]? with
        | some (.decJump r' _ _) => if r' = 1 then f i else 0 | _ => 0) =
      ∑ i : Fin (M.prog.length + 1), match M.prog[i.val]? with | some (.decJump 1 _ _) => f i | _ => 0) :=
  ⟨Finset.sum_congr rfl fun i _ => by
     cases M.prog[i.val]? with | none => rfl | some ins => cases ins with
       | decJump r' _ _ => fin_cases r' <;> rfl | _ => rfl,
   Finset.sum_congr rfl fun i _ => by
     cases M.prog[i.val]? with | none => rfl | some ins => cases ins with
       | decJump r' _ _ => fin_cases r' <;> rfl | _ => rfl⟩

/-- Helper: rewrite a register-filtered `inc` sum to a literal-register match sum. -/
private theorem jm_incSum_eq (M : Minsky2CM) (f : Fin (M.prog.length + 1) → ℕ) :
    ((∑ i : Fin (M.prog.length + 1), match M.prog[i.val]? with
        | some (.inc r' _) => if r' = 0 then f i else 0 | _ => 0) =
      ∑ i : Fin (M.prog.length + 1), match M.prog[i.val]? with | some (.inc 0 _) => f i | _ => 0) ∧
    ((∑ i : Fin (M.prog.length + 1), match M.prog[i.val]? with
        | some (.inc r' _) => if r' = 1 then f i else 0 | _ => 0) =
      ∑ i : Fin (M.prog.length + 1), match M.prog[i.val]? with | some (.inc 1 _) => f i | _ => 0) :=
  ⟨Finset.sum_congr rfl fun i _ => by
     cases M.prog[i.val]? with | none => rfl | some ins => cases ins with
       | inc r' _ => fin_cases r' <;> rfl | _ => rfl,
   Finset.sum_congr rfl fun i _ => by
     cases M.prog[i.val]? with | none => rfl | some ins => cases ins with
       | inc r' _ => fin_cases r' <;> rfl | _ => rfl⟩

/-- Forward direction of Jones–Matiyasevich (1984): every halting `2`-counter Minsky execution
induces an explicit base-`Q` trace witness satisfying `JMTraceCond M n`. -/
private theorem jmTrace_of_minsky2CM_halts (M : Minsky2CM) (n : ℕ)
    (h : MinskyHaltsFrom M (mkCfg2 0 n 0)) : ∃ w, JMTraceCond M n w := by
  let L := M.prog.length
  obtain ⟨T, c_end, hrun, hhalt⟩ := h
  have hex_cfg : ∀ t : ℕ, t ≤ T → ∃ c : MinskyConfig 2, minskyStepN M t (mkCfg2 0 n 0) = some c := by
    intro t ht
    cases hst : minskyStepN M t (mkCfg2 0 n 0) with
    | some c => exact ⟨c, rfl⟩
    | none =>
      exfalso
      have hadd : minskyStepN M (t + (T - t)) (mkCfg2 0 n 0) = some c_end := by
        rwa [Nat.add_sub_of_le ht]
      rw [minskyStepN, detStepN_add] at hadd
      change (minskyStepN M t (mkCfg2 0 n 0)).bind _ = some c_end at hadd
      rw [hst] at hadd; cases hadd
  let cfg : ℕ → MinskyConfig 2 := fun t =>
    match minskyStepN M t (mkCfg2 0 n 0) with | some c => c | none => mkCfg2 L 0 0
  have hcfg_some : ∀ t ≤ T, minskyStepN M t (mkCfg2 0 n 0) = some (cfg t) := fun t ht => by
    obtain ⟨c, hc⟩ := hex_cfg t ht; simp [cfg, hc]
  have hcfg_0 : cfg 0 = mkCfg2 0 n 0 := by
    have h0 := hcfg_some 0 (Nat.zero_le T); simp [minskyStepN] at h0; exact h0.symm
  have hcfg_T : cfg T = c_end := by
    have hT := hcfg_some T le_rfl; unfold minskyStepN at hT; rw [hrun] at hT; exact Option.some.inj hT.symm
  have hcfg_step : ∀ t < T, minskyStep M (cfg t) = some (cfg (t + 1)) := by
    intro t ht
    have h1 := hcfg_some t (by omega)
    have h2 := hcfg_some (t + 1) (by omega)
    rw [minskyStepN, detStepN_add] at h2
    change (minskyStepN M t (mkCfg2 0 n 0)).bind (detStepN (minskyStep M) 1) = some (cfg (t + 1)) at h2
    rwa [h1, Option.bind_some, detStepN_one] at h2
  have hreg_bound : ∀ t ≤ T, (cfg t).regs 0 ≤ n + t ∧ (cfg t).regs 1 ≤ t := by
    intro t; induction t with
    | zero => intro _; rw [hcfg_0]; simp [mkCfg2]
    | succ t ih =>
      intro ht; obtain ⟨h0, h1⟩ := ih (by omega)
      have hst := hcfg_step t (by omega); unfold minskyStep at hst
      cases hp : M.prog[(cfg t).pc]? with
      | none => rw [hp] at hst; cases hst
      | some ins =>
        rw [hp] at hst; cases ins with
        | halt => cases hst
        | inc r nxt =>
          have hce := Option.some.inj hst; rw [← hce]
          fin_cases r <;> simp [Function.update] <;> omega
        | decJump r nz ns =>
          dsimp only at hst; split_ifs at hst with hz
          · have hce := Option.some.inj hst; rw [← hce]; dsimp only; omega
          · have hce := Option.some.inj hst; rw [← hce]
            fin_cases r <;> simp [Function.update] <;> omega
  let m := n + T + L + 3
  let H := 2 ^ m
  let Q := 2 * H
  have hm_ge : 1 ≤ m := by omega
  have hlt_pow : m < H := Nat.lt_two_pow_self
  have hQ_eq : Q = 2 ^ (m + 1) := (pow_succ' 2 m).symm
  have hQ_ge : 2 ≤ Q := by have : 1 ≤ H := Nat.one_le_two_pow; omega
  let I := onesMask Q T
  let F := (H - 1) * I
  let xAt : ℕ → ℕ := fun t => (cfg t).regs 0
  let yAt : ℕ → ℕ := fun t => (cfg t).regs 1
  let pcAt : ℕ → Fin (L + 1) := fun t => clampIdx L (cfg t).pc
  have hx_lt : ∀ t ≤ T, xAt t < H := fun t ht => by
    have := (hreg_bound t ht).1; dsimp only [xAt, m] at *; omega
  have hy_lt : ∀ t ≤ T, yAt t < H := fun t ht => by
    have := (hreg_bound t ht).2; dsimp only [yAt, m] at *; omega
  have hpc_lt : ∀ t < T, (cfg t).pc < L := fun t ht => by
    have hst := hcfg_step t ht; unfold minskyStep at hst
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hst; cases hst
  have hpc_val : ∀ t < T, (pcAt t).val = (cfg t).pc := fun t ht =>
    Nat.min_eq_left (by have := hpc_lt t ht; omega)
  have hhalt_pc : ∀ t ≤ T, isHaltingIdx M (pcAt t) = true ↔ t = T := by
    intro t ht; constructor
    · intro hh; by_contra hne
      have hlt : t < T := by omega
      have hst := hcfg_step t hlt; unfold minskyStep at hst
      have hval := hpc_val t hlt
      unfold isHaltingIdx at hh; rw [hval] at hh
      cases hp : M.prog[(cfg t).pc]? with
      | none => rw [hp] at hst; cases hst
      | some ins =>
        rw [hp] at hh hst; cases ins with
        | halt => cases hst
        | inc _ _ => simp at hh
        | decJump _ _ _ => simp at hh
    · intro hteq; subst hteq; unfold isHaltingIdx
      have hv : (pcAt t).val = min c_end.pc L := by dsimp [pcAt, clampIdx]; rw [hcfg_T]
      rw [hv]; unfold minskyStep at hhalt
      by_cases hlt : c_end.pc < L
      · rw [Nat.min_eq_left hlt.le]
        cases hp : M.prog[c_end.pc]? with
        | none => rfl
        | some ins =>
          rw [hp] at hhalt; cases ins with
          | halt => rfl
          | inc _ _ => cases hhalt
          | decJump r _ _ => by_cases hz : c_end.regs r = 0 <;> simp [hz] at hhalt
      · rw [Nat.min_eq_right (by omega), List.getElem?_eq_none le_rfl]
  let X := ∑ t ∈ Finset.range (T + 1), xAt t * Q ^ t
  let Y := ∑ t ∈ Finset.range (T + 1), yAt t * Q ^ t
  let ZX := ∑ t ∈ Finset.range (T + 1), (if xAt t = 0 then 0 else 1) * Q ^ t
  let WX := ∑ t ∈ Finset.range (T + 1), (if xAt t = 0 then 1 else 0) * Q ^ t
  let ZY := ∑ t ∈ Finset.range (T + 1), (if yAt t = 0 then 0 else 1) * Q ^ t
  let WY := ∑ t ∈ Finset.range (T + 1), (if yAt t = 0 then 1 else 0) * Q ^ t
  let S : Fin (L + 1) → ℕ := fun i =>
    ∑ t ∈ Finset.range (T + 1), (if pcAt t = i then 1 else 0) * Q ^ t
  let spC : Fin (L + 1) → ℕ → ℕ := fun i t =>
    if pcAt t = i then
      match M.prog[i.val]? with
      | some (.decJump 0 _ _) => if xAt t = 0 then 0 else 1
      | some (.decJump 1 _ _) => if yAt t = 0 then 0 else 1
      | _ => 0
    else 0
  let szC : Fin (L + 1) → ℕ → ℕ := fun i t =>
    if pcAt t = i then
      match M.prog[i.val]? with
      | some (.decJump 0 _ _) => if xAt t = 0 then 1 else 0
      | some (.decJump 1 _ _) => if yAt t = 0 then 1 else 0
      | _ => 1
    else 0
  let Spos : Fin (L + 1) → ℕ := fun i => ∑ t ∈ Finset.range (T + 1), spC i t * Q ^ t
  let Szero : Fin (L + 1) → ℕ := fun i => ∑ t ∈ Finset.range (T + 1), szC i t * Q ^ t
  let w : JMIdx L → ℕ := fun idx =>
    match idx with
    | Sum.inl k =>
      match k.val with
      | 0 => T | 1 => m | 2 => H | 3 => Q | 4 => I
      | 5 => X | 6 => Y | 7 => ZX | 8 => WX | 9 => ZY | 10 => WY
      | 11 => xAt T | _ => yAt T
    | Sum.inr (c, i) =>
      match c.val with | 0 => S i | 1 => Spos i | _ => Szero i
  have hsp_le : ∀ i t, spC i t ≤ 1 := fun i t => by
    dsimp only [spC]; by_cases hpc : pcAt t = i
    · simp only [hpc, ↓reduceIte]
      cases hp : M.prog[i.val]? with
      | none => simp
      | some ins => cases ins with
        | decJump r _ _ => fin_cases r <;> (simp only [Fin.zero_eta, Fin.mk_one]; split_ifs <;> omega)
        | _ => simp
    · simp only [hpc, ↓reduceIte]; omega
  have hsz_le : ∀ i t, szC i t ≤ 1 := fun i t => by
    dsimp only [szC]; by_cases hpc : pcAt t = i
    · simp only [hpc, ↓reduceIte]
      cases hp : M.prog[i.val]? with
      | none => simp
      | some ins => cases ins with
        | decJump r _ _ => fin_cases r <;> (simp only [Fin.zero_eta, Fin.mk_one]; split_ifs <;> omega)
        | _ => simp
    · simp only [hpc, ↓reduceIte]; omega
  have hI_dig : ∀ t, blockDigit Q t I = if t ≤ T then 1 else 0 :=
    fun t => by simpa [I] using blockDigit_mul_onesMask (c := 1) hQ_ge (by omega) t
  have hF_dig : ∀ t, blockDigit Q t F = if t ≤ T then H - 1 else 0 :=
    fun t => blockDigit_mul_onesMask hQ_ge (by omega) t
  have hX_dig : ∀ t, blockDigit Q t X = if t ≤ T then xAt t else 0 :=
    blockDigit_sum_base hQ_ge xAt (fun t ht => lt_trans (hx_lt t ht) (by omega))
  have hY_dig : ∀ t, blockDigit Q t Y = if t ≤ T then yAt t else 0 :=
    blockDigit_sum_base hQ_ge yAt (fun t ht => lt_trans (hy_lt t ht) (by omega))
  have hZX_dig : ∀ t, blockDigit Q t ZX = if t ≤ T then (if xAt t = 0 then 0 else 1) else 0 :=
    blockDigit_sum_base hQ_ge _ (fun _ _ => by split_ifs <;> omega)
  have hWX_dig : ∀ t, blockDigit Q t WX = if t ≤ T then (if xAt t = 0 then 1 else 0) else 0 :=
    blockDigit_sum_base hQ_ge _ (fun _ _ => by split_ifs <;> omega)
  have hZY_dig : ∀ t, blockDigit Q t ZY = if t ≤ T then (if yAt t = 0 then 0 else 1) else 0 :=
    blockDigit_sum_base hQ_ge _ (fun _ _ => by split_ifs <;> omega)
  have hWY_dig : ∀ t, blockDigit Q t WY = if t ≤ T then (if yAt t = 0 then 1 else 0) else 0 :=
    blockDigit_sum_base hQ_ge _ (fun _ _ => by split_ifs <;> omega)
  have hS_dig : ∀ i t, blockDigit Q t (S i) = if t ≤ T then (if pcAt t = i then 1 else 0) else 0 :=
    fun i => blockDigit_sum_base hQ_ge _ (fun _ _ => by split_ifs <;> omega)
  have hSpos_dig : ∀ i t, blockDigit Q t (Spos i) = if t ≤ T then spC i t else 0 :=
    fun i => blockDigit_sum_base hQ_ge _ (fun t _ => lt_of_le_of_lt (hsp_le i t) (by omega))
  have hSzero_dig : ∀ i t, blockDigit Q t (Szero i) = if t ≤ T then szC i t else 0 :=
    fun i => blockDigit_sum_base hQ_ge _ (fun t _ => lt_of_le_of_lt (hsz_le i t) (by omega))
  refine ⟨w, ?_⟩
  dsimp only [JMTraceCond]
  change 1 ≤ m ∧ H = 2 ^ m ∧ Q = 2 * H ∧
    n < H ∧ xAt T < H ∧ yAt T < H ∧ L + 2 ≤ H ∧
    (Q - 1) * I + 1 = Q ^ (T + 1) ∧
    (∀ i : Fin (L + 1), BitMask (S i) I) ∧
    (∑ i : Fin (L + 1), S i) = I ∧
    (∑ i : Fin (L + 1), if isHaltingIdx M i then S i else 0) = Q ^ T ∧
    BitMask X F ∧ BitMask Y F ∧
    BitMask ZX I ∧ ZX + WX = I ∧
    BitMask (H * ZX) (X + F) ∧ BitMask (X + F) (F + H * ZX) ∧
    BitMask ZY I ∧ ZY + WY = I ∧
    BitMask (H * ZY) (Y + F) ∧ BitMask (Y + F) (F + H * ZY) ∧
    (∀ i : Fin (L + 1), Spos i + Szero i = S i) ∧
    (∀ i : Fin (L + 1), match M.prog[i.val]? with
      | some (.decJump 0 _ _) => BitMask (Spos i) ZX ∧ BitMask (Szero i) WX
      | some (.decJump 1 _ _) => BitMask (Spos i) ZY ∧ BitMask (Szero i) WY
      | _ => True) ∧
    (∀ j : Fin (L + 1), S j = (if j.val = 0 then 1 else 0) + Q *
      (∑ i : Fin (L + 1),
        match M.prog[i.val]? with
        | some (.inc _ nxt) => if clampIdx L nxt = j then S i else 0
        | some (.decJump _ nz ns) =>
          (if clampIdx L nz = j then Szero i else 0) +
          (if clampIdx L ns = j then Spos i else 0)
        | _ => 0)) ∧
    X + Q * (∑ i : Fin (L + 1), match M.prog[i.val]? with | some (.decJump 0 _ _) => Spos i | _ => 0) +
      xAt T * Q ^ (T + 1) =
      n + Q * X + Q * (∑ i : Fin (L + 1), match M.prog[i.val]? with | some (.inc 0 _) => S i | _ => 0) ∧
    Y + Q * (∑ i : Fin (L + 1), match M.prog[i.val]? with | some (.decJump 1 _ _) => Spos i | _ => 0) +
      yAt T * Q ^ (T + 1) =
      Q * Y + Q * (∑ i : Fin (L + 1), match M.prog[i.val]? with | some (.inc 1 _) => S i | _ => 0)
  have hB : 0 < m + 1 := by omega
  have hpos_mask : ∀ (R Z : ℕ) (rAt : ℕ → ℕ),
      (∀ t ≤ T, rAt t < H) →
      (∀ t, blockDigit Q t R = if t ≤ T then rAt t else 0) →
      (∀ t, blockDigit Q t Z = if t ≤ T then (if rAt t = 0 then 0 else 1) else 0) →
      BitMask (H * Z) (R + F) ∧ BitMask (R + F) (F + H * Z) := by
    intro R Z rAt hr_lt hR_d hZ_d
    have hHZ_d : ∀ t, blockDigit Q t (H * Z) =
        if t ≤ T then H * (if rAt t = 0 then 0 else 1) else 0 := by
      intro t
      have hZ_sum : Z = ∑ j ∈ Finset.range (T + 1), (if rAt j = 0 then 0 else 1) * Q ^ j := by
        apply eq_of_forall_blockDigit_eq hQ_ge; intro u
        rw [hZ_d u, blockDigit_sum_base hQ_ge _ (fun _ _ => by split_ifs <;> omega) u]
      have heq : H * Z = ∑ j ∈ Finset.range (T + 1), (H * (if rAt j = 0 then 0 else 1)) * Q ^ j := by
        rw [hZ_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [heq, blockDigit_sum_base hQ_ge _ (fun _ _ => by split_ifs <;> omega)]
    have hRF_d : ∀ t, blockDigit Q t (R + F) = if t ≤ T then rAt t + (H - 1) else 0 := by
      intro t
      rw [blockDigit_add_of_lt hQ_ge (fun u => by
        rw [hR_d u, hF_dig u]; by_cases hu : u ≤ T
        · simp only [hu, ↓reduceIte]; have := hr_lt u hu; omega
        · simp only [hu, ↓reduceIte]; omega) t, hR_d t, hF_dig t]
      by_cases ht : t ≤ T <;> simp [ht]
    have hFHZ_d : ∀ t, blockDigit Q t (F + H * Z) =
        if t ≤ T then (H - 1) + H * (if rAt t = 0 then 0 else 1) else 0 := by
      intro t
      rw [blockDigit_add_of_lt hQ_ge (fun u => by
        rw [hF_dig u, hHZ_d u]; by_cases hu : u ≤ T
        · simp only [hu, ↓reduceIte]; split_ifs <;> omega
        · simp only [hu, ↓reduceIte]; omega) t, hF_dig t, hHZ_d t]
      by_cases ht : t ≤ T <;> simp [ht]
    refine ⟨?_, ?_⟩
    · rw [bitMask_iff_forall_blockDigit hB, ← hQ_eq]
      intro t; rw [hHZ_d t, hRF_d t]; by_cases ht : t ≤ T
      · simp only [ht, ↓reduceIte]
        exact ((single_block_pos_indicator_iff (hr_lt t ht) (by split_ifs <;> omega)).mpr rfl).1
      · simp only [ht, ↓reduceIte]; exact (bitMask_zero_iff 0).mpr rfl
    · rw [bitMask_iff_forall_blockDigit hB, ← hQ_eq]
      intro t; rw [hRF_d t, hFHZ_d t]; by_cases ht : t ≤ T
      · simp only [ht, ↓reduceIte]
        exact ((single_block_pos_indicator_iff (hr_lt t ht) (by split_ifs <;> omega)).mpr rfl).2
      · simp only [ht, ↓reduceIte]; exact (bitMask_zero_iff 0).mpr rfl
  have hZX_masks := hpos_mask X ZX xAt hx_lt hX_dig hZX_dig
  have hZY_masks := hpos_mask Y ZY yAt hy_lt hY_dig hZY_dig
  have hreg_fwd : ∀ (r : Fin 2) (R : ℕ) (rAt : ℕ → ℕ) (initV : ℕ),
      R = ∑ t ∈ Finset.range (T + 1), rAt t * Q ^ t →
      rAt 0 = initV → (∀ t ≤ T, rAt t = (cfg t).regs r) →
      R + Q * (∑ i : Fin (L + 1),
            match M.prog[i.val]? with | some (.decJump r' _ _) => if r' = r then Spos i else 0 | _ => 0) +
          rAt T * Q ^ (T + 1) =
        initV + Q * R + Q * (∑ i : Fin (L + 1),
            match M.prog[i.val]? with | some (.inc r' _) => if r' = r then S i else 0 | _ => 0) := by
    intro r R rAt initV hR_eq hr0 hr_cfg
    let decC : ℕ → ℕ := fun t =>
      match M.prog[(cfg t).pc]? with
      | some (.decJump r' _ _) => if r' = r ∧ rAt t ≠ 0 then 1 else 0
      | _ => 0
    let incC : ℕ → ℕ := fun t =>
      match M.prog[(cfg t).pc]? with
      | some (.inc r' _) => if r' = r then 1 else 0
      | _ => 0
    have hdec_sum : (∑ i : Fin (L + 1),
          match M.prog[i.val]? with | some (.decJump r' _ _) => if r' = r then Spos i else 0 | _ => 0) =
        ∑ t ∈ Finset.range T, decC t * Q ^ t := by
      have hrew : ∀ i : Fin (L + 1),
          (match M.prog[i.val]? with | some (.decJump r' _ _) => if r' = r then Spos i else 0 | _ => 0) =
          ∑ t ∈ Finset.range (T + 1),
            (match M.prog[i.val]? with | some (.decJump r' _ _) => if r' = r then spC i t else 0 | _ => 0) * Q ^ t := by
        intro i; cases M.prog[i.val]? with
        | none => simp
        | some ins => cases ins with
          | decJump r' _ _ => by_cases h : r' = r <;> simp [h, Spos]
          | _ => simp
      simp_rw [hrew]; rw [Finset.sum_comm, Finset.sum_range_succ]
      have hT0 : (∑ i : Fin (L + 1),
          (match M.prog[i.val]? with
           | some (.decJump r' _ _) => if r' = r then spC i T else 0 | _ => 0) * Q ^ T) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        cases hp : M.prog[i.val]? with
        | none => simp
        | some ins => cases ins with
          | decJump r' _ _ =>
            by_cases hpc : pcAt T = i
            · exfalso; have hh := (hhalt_pc T le_rfl).mpr rfl
              rw [hpc] at hh; simp [isHaltingIdx, hp] at hh
            · simp [spC, hpc]
          | _ => simp
      rw [hT0, add_zero]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : t < T := Finset.mem_range.mp ht
      rw [Finset.sum_eq_single (pcAt t)]
      · rw [hpc_val t hlt]; dsimp only [decC]
        cases hp : M.prog[(cfg t).pc]? with
        | none => simp
        | some ins => cases ins with
          | decJump r' _ _ =>
            by_cases hrr : r' = r
            · subst hrr; have hrc := hr_cfg t hlt.le
              dsimp only [spC]; rw [hpc_val t hlt, hp]
              simp only [↓reduceIte]
              fin_cases r' <;> (
                simp only [Fin.zero_eta, Fin.mk_one] at hrc ⊢
                by_cases hz : rAt t = 0 <;> simp [xAt, yAt, ← hrc, hz])
            · simp [hrr]
          | _ => simp
      · intro i _ hne; cases M.prog[i.val]? with
        | none => simp
        | some ins => cases ins with
          | decJump r' _ _ => by_cases h : r' = r <;> simp [h, spC, hne.symm]
          | _ => simp
      · intro h; exact absurd (Finset.mem_univ _) h
    have hinc_sum : (∑ i : Fin (L + 1),
          match M.prog[i.val]? with | some (.inc r' _) => if r' = r then S i else 0 | _ => 0) =
        ∑ t ∈ Finset.range T, incC t * Q ^ t := by
      have hrew : ∀ i : Fin (L + 1),
          (match M.prog[i.val]? with | some (.inc r' _) => if r' = r then S i else 0 | _ => 0) =
          ∑ t ∈ Finset.range (T + 1),
            (match M.prog[i.val]? with
             | some (.inc r' _) => if r' = r then (if pcAt t = i then 1 else 0) else 0
             | _ => 0) * Q ^ t := by
        intro i; cases M.prog[i.val]? with
        | none => simp
        | some ins => cases ins with
          | inc r' _ => by_cases h : r' = r <;> simp [h, S]
          | _ => simp
      simp_rw [hrew]; rw [Finset.sum_comm, Finset.sum_range_succ]
      have hT0 : (∑ i : Fin (L + 1),
          (match M.prog[i.val]? with
           | some (.inc r' _) => if r' = r then (if pcAt T = i then 1 else 0) else 0
           | _ => 0) * Q ^ T) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        cases hp : M.prog[i.val]? with
        | none => simp
        | some ins => cases ins with
          | inc r' _ =>
            by_cases hpc : pcAt T = i
            · exfalso; have hh := (hhalt_pc T le_rfl).mpr rfl
              rw [hpc] at hh; simp [isHaltingIdx, hp] at hh
            · simp [hpc]
          | _ => simp
      rw [hT0, add_zero]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : t < T := Finset.mem_range.mp ht
      rw [Finset.sum_eq_single (pcAt t)]
      · rw [hpc_val t hlt]; dsimp only [incC]
        cases M.prog[(cfg t).pc]? with
        | none => simp
        | some ins => cases ins with
          | inc r' _ => by_cases h : r' = r <;> simp [h]
          | _ => simp
      · intro i _ hne; cases M.prog[i.val]? with
        | none => simp
        | some ins => cases ins with
          | inc r' _ => by_cases h : r' = r <;> simp [h, hne.symm]
          | _ => simp
      · intro h; exact absurd (Finset.mem_univ _) h
    have hstep_r : ∀ t < T, rAt (t + 1) + decC t = rAt t + incC t := by
      intro t hlt
      have hst := hcfg_step t hlt; unfold minskyStep at hst
      have h1 := hr_cfg (t + 1) (by omega); have h0 := hr_cfg t hlt.le
      dsimp only [decC, incC]
      cases hp : M.prog[(cfg t).pc]? with
      | none => rw [hp] at hst; cases hst
      | some ins =>
        rw [hp] at hst; cases ins with
        | halt => cases hst
        | inc r' nxt =>
          have hce := Option.some.inj hst; rw [h1, h0, ← hce]
          by_cases hrr : r' = r
          · subst hrr; simp
          · simp [hrr, Function.update_of_ne (Ne.symm hrr)]
        | decJump r' nz ns =>
          dsimp only at hst; split_ifs at hst with hz
          · have hce := Option.some.inj hst; rw [h1, ← hce]
            by_cases hrr : r' = r
            · subst hrr; simp [h0, hz]
            · simp [hrr, h0]
          · have hce := Option.some.inj hst; rw [h1, ← hce]
            by_cases hrr : r' = r
            · subst hrr; simp only [h0, hz, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
                Function.update_self, add_zero]; omega
            · simp [hrr, h0, Function.update_of_ne (Ne.symm hrr)]
    rw [hdec_sum, hinc_sum, hR_eq]
    have hL_split : (∑ t ∈ Finset.range (T + 1), rAt t * Q ^ t) =
        initV + ∑ t ∈ Finset.range T, rAt (t + 1) * Q ^ (t + 1) := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, hr0, add_comm]
    have hR_split : Q * (∑ t ∈ Finset.range (T + 1), rAt t * Q ^ t) =
        (∑ t ∈ Finset.range T, rAt t * Q ^ (t + 1)) + rAt T * Q ^ (T + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      congr 1
      · exact Finset.sum_congr rfl fun t _ => by rw [pow_succ']; ring
      · rw [pow_succ']; ring
    have hQ_dec : Q * (∑ t ∈ Finset.range T, decC t * Q ^ t) =
        ∑ t ∈ Finset.range T, decC t * Q ^ (t + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by rw [pow_succ']; ring
    have hQ_inc : Q * (∑ t ∈ Finset.range T, incC t * Q ^ t) =
        ∑ t ∈ Finset.range T, incC t * Q ^ (t + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by rw [pow_succ']; ring
    have hsum_eq : (∑ t ∈ Finset.range T, rAt (t + 1) * Q ^ (t + 1)) +
          (∑ t ∈ Finset.range T, decC t * Q ^ (t + 1)) =
        (∑ t ∈ Finset.range T, rAt t * Q ^ (t + 1)) +
          (∑ t ∈ Finset.range T, incC t * Q ^ (t + 1)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [← add_mul, ← add_mul, hstep_r t (Finset.mem_range.mp ht)]
    rw [hR_split, hL_split, hQ_dec, hQ_inc]; linarith
  refine ⟨hm_ge, rfl, rfl, by dsimp [m] at hlt_pow; omega, hx_lt T le_rfl, hy_lt T le_rfl,
    by dsimp [m] at hlt_pow; omega,
    (onesMask_eq_iff Q T I hQ_ge).mpr rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hZX_masks.1, hZX_masks.2,
    ?_, ?_, hZY_masks.1, hZY_masks.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [bitMask_iff_forall_blockDigit hB, ← hQ_eq]
    intro t; rw [hS_dig i t, hI_dig t]; split_ifs <;> simp [bitMask_zero_iff, bitMask_one_iff]
  · unfold S I onesMask; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul]; simp
  · have hrew : ∀ i : Fin (L + 1), (if isHaltingIdx M i then S i else 0) =
        ∑ t ∈ Finset.range (T + 1),
          (if isHaltingIdx M i then (if pcAt t = i then 1 else 0) else 0) * Q ^ t := fun i => by
      by_cases h : isHaltingIdx M i = true <;> simp [h, S]
    simp_rw [hrew]; rw [Finset.sum_comm, Finset.sum_eq_single T]
    · rw [Finset.sum_eq_single (pcAt T)]
      · simp [(hhalt_pc T le_rfl).mpr rfl]
      · intro i _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t ht hne
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hpc : pcAt t = i
      · subst hpc
        have hnh : isHaltingIdx M (pcAt t) ≠ true :=
          fun h => hne ((hhalt_pc t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))).mp h)
        simp [hnh]
      · simp [hpc]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self T)) h
  · rw [bitMask_iff_forall_blockDigit hB, ← hQ_eq]
    intro t; rw [hX_dig t, hF_dig t]; by_cases ht : t ≤ T
    · simp only [ht, ↓reduceIte]; exact (bitMask_two_pow_sub_one_iff m (xAt t)).mpr (hx_lt t ht)
    · simp only [ht, ↓reduceIte]; exact (bitMask_zero_iff 0).mpr rfl
  · rw [bitMask_iff_forall_blockDigit hB, ← hQ_eq]
    intro t; rw [hY_dig t, hF_dig t]; by_cases ht : t ≤ T
    · simp only [ht, ↓reduceIte]; exact (bitMask_two_pow_sub_one_iff m (yAt t)).mpr (hy_lt t ht)
    · simp only [ht, ↓reduceIte]; exact (bitMask_zero_iff 0).mpr rfl
  · rw [bitMask_iff_forall_blockDigit hB, ← hQ_eq]
    intro t; rw [hZX_dig t, hI_dig t]; split_ifs <;> simp [bitMask_zero_iff, bitMask_one_iff]
  · unfold ZX WX I onesMask; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  · rw [bitMask_iff_forall_blockDigit hB, ← hQ_eq]
    intro t; rw [hZY_dig t, hI_dig t]; split_ifs <;> simp [bitMask_zero_iff, bitMask_one_iff]
  · unfold ZY WY I onesMask; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  · intro i; unfold Spos Szero S; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [spC, szC]; by_cases hpc : pcAt t = i
    · simp only [hpc, ↓reduceIte]
      cases M.prog[i.val]? with
      | none => ring
      | some ins => cases ins with
        | decJump r _ _ => fin_cases r <;> (simp only [Fin.zero_eta, Fin.mk_one]; split_ifs <;> ring)
        | _ => ring
    · simp [hpc]
  · intro i; cases hp : M.prog[i.val]? with
    | none => trivial
    | some ins => cases ins with
      | decJump r nz ns =>
        fin_cases r
        · refine ⟨?_, ?_⟩
          · rw [bitMask_iff_forall_blockDigit hB, ← hQ_eq]
            intro t; rw [hSpos_dig i t, hZX_dig t]; dsimp only [spC]; rw [hp]
            split_ifs <;> simp [bitMask_zero_iff, bitMask_one_iff]
          · rw [bitMask_iff_forall_blockDigit hB, ← hQ_eq]
            intro t; rw [hSzero_dig i t, hWX_dig t]; dsimp only [szC]; rw [hp]
            split_ifs <;> simp [bitMask_zero_iff, bitMask_one_iff]
        · refine ⟨?_, ?_⟩
          · rw [bitMask_iff_forall_blockDigit hB, ← hQ_eq]
            intro t; rw [hSpos_dig i t, hZY_dig t]; dsimp only [spC]; rw [hp]
            split_ifs <;> simp [bitMask_zero_iff, bitMask_one_iff]
          · rw [bitMask_iff_forall_blockDigit hB, ← hQ_eq]
            intro t; rw [hSzero_dig i t, hWY_dig t]; dsimp only [szC]; rw [hp]
            split_ifs <;> simp [bitMask_zero_iff, bitMask_one_iff]
      | _ => trivial
  · intro j
    let ntC : Fin (L + 1) → ℕ → ℕ := fun i t =>
      match M.prog[i.val]? with
      | some (.inc _ nxt) => if clampIdx L nxt = j then (if pcAt t = i then 1 else 0) else 0
      | some (.decJump _ nz ns) =>
        (if clampIdx L nz = j then szC i t else 0) + (if clampIdx L ns = j then spC i t else 0)
      | _ => 0
    have hnt_rew : ∀ i : Fin (L + 1),
        (match M.prog[i.val]? with
         | some (.inc _ nxt) => if clampIdx L nxt = j then S i else 0
         | some (.decJump _ nz ns) =>
           (if clampIdx L nz = j then Szero i else 0) + (if clampIdx L ns = j then Spos i else 0)
         | _ => 0) =
        ∑ t ∈ Finset.range (T + 1), ntC i t * Q ^ t := by
      intro i; dsimp only [ntC]; cases M.prog[i.val]? with
      | none => simp
      | some ins => cases ins with
        | halt => simp
        | inc _ nxt => by_cases h : clampIdx L nxt = j <;> simp [h, S]
        | decJump _ nz ns =>
          by_cases h1 : clampIdx L nz = j <;> by_cases h2 : clampIdx L ns = j <;>
            simp [h1, h2, Szero, Spos, ← Finset.sum_add_distrib, ← add_mul]
    have hnext_eq : (∑ i : Fin (L + 1),
          match M.prog[i.val]? with
          | some (.inc _ nxt) => if clampIdx L nxt = j then S i else 0
          | some (.decJump _ nz ns) =>
            (if clampIdx L nz = j then Szero i else 0) + (if clampIdx L ns = j then Spos i else 0)
          | _ => 0) =
        ∑ t ∈ Finset.range T, (if pcAt (t + 1) = j then 1 else 0) * Q ^ t := by
      simp_rw [hnt_rew]; rw [Finset.sum_comm, Finset.sum_range_succ]
      have hT0 : (∑ i : Fin (L + 1), ntC i T * Q ^ T) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only [ntC]; cases hp : M.prog[i.val]? with
        | none => simp
        | some ins => cases ins with
          | halt => simp
          | inc _ nxt =>
            by_cases hpc : pcAt T = i
            · exfalso; have hh := (hhalt_pc T le_rfl).mpr rfl
              rw [hpc] at hh; simp [isHaltingIdx, hp] at hh
            · simp [hpc]
          | decJump _ nz ns =>
            by_cases hpc : pcAt T = i
            · exfalso; have hh := (hhalt_pc T le_rfl).mpr rfl
              rw [hpc] at hh; simp [isHaltingIdx, hp] at hh
            · simp [spC, szC, hpc]
      rw [hT0, add_zero]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : t < T := Finset.mem_range.mp ht
      rw [Finset.sum_eq_single (pcAt t)]
      · have hst := hcfg_step t hlt; unfold minskyStep at hst
        dsimp only [ntC]; rw [hpc_val t hlt]
        cases hp : M.prog[(cfg t).pc]? with
        | none => rw [hp] at hst; cases hst
        | some ins =>
          rw [hp] at hst; cases ins with
          | halt => cases hst
          | inc _ nxt =>
            have hce := Option.some.inj hst
            have hpc1 : pcAt (t + 1) = clampIdx L nxt := by dsimp [pcAt]; rw [← hce]
            simp [hpc1]
          | decJump r nz ns =>
            dsimp only at hst; dsimp only [spC, szC]
            rw [hpc_val t hlt, hp]; simp only [↓reduceIte]
            split_ifs at hst with hz
            · have hce := Option.some.inj hst
              have hpc1 : pcAt (t + 1) = clampIdx L nz := by dsimp [pcAt]; rw [← hce]
              fin_cases r <;> (simp only [Fin.zero_eta, Fin.mk_one] at hz ⊢; simp [hpc1, xAt, yAt, hz])
            · have hce := Option.some.inj hst
              have hpc1 : pcAt (t + 1) = clampIdx L ns := by dsimp [pcAt]; rw [← hce]
              fin_cases r <;> (simp only [Fin.zero_eta, Fin.mk_one] at hz ⊢; simp [hpc1, xAt, yAt, hz])
      · intro i _ hne; dsimp only [ntC]; cases M.prog[i.val]? with
        | none => simp
        | some ins => cases ins with
          | halt => simp
          | inc _ nxt => simp [hne.symm]
          | decJump _ nz ns => simp [spC, szC, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hnext_eq, Finset.mul_sum]
    have hS_split : S j = (if pcAt 0 = j then 1 else 0) +
        ∑ t ∈ Finset.range T, (if pcAt (t + 1) = j then 1 else 0) * Q ^ (t + 1) := by
      dsimp only [S]; rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
    have hpc0 : (pcAt 0 = j) ↔ j.val = 0 := by
      have h0 : pcAt 0 = ⟨0, by omega⟩ := by dsimp [pcAt, clampIdx]; rw [hcfg_0]; simp [mkCfg2]
      rw [h0]; exact ⟨fun h => (congrArg Fin.val h).symm, fun h => Fin.ext h.symm⟩
    rw [hS_split, if_congr hpc0 rfl rfl]
    congr 1; exact Finset.sum_congr rfl fun t _ => by rw [pow_succ']; ring
  · have hx_eq := hreg_fwd 0 X xAt n rfl (by dsimp [xAt]; rw [hcfg_0]; simp [mkCfg2]) (fun _ _ => rfl)
    rwa [(jm_decSum_eq M Spos).1, (jm_incSum_eq M S).1] at hx_eq
  · have hy_eq := hreg_fwd 1 Y yAt 0 rfl (by dsimp [yAt]; rw [hcfg_0]; simp [mkCfg2]) (fun _ _ => rfl)
    rw [(jm_decSum_eq M Spos).2, (jm_incSum_eq M S).2, zero_add] at hy_eq
    exact hy_eq

/-- Backward direction of Jones–Matiyasevich (1984): every witness satisfying `JMTraceCond M n`
decodes into a concrete halting execution of `M` from `mkCfg2 0 n 0`. -/
private theorem minsky2CM_halts_of_jmTrace (M : Minsky2CM) (n : ℕ)
  (h : ∃ w, JMTraceCond M n w) : MinskyHaltsFrom M (mkCfg2 0 n 0) := by
  let L := M.prog.length
  obtain ⟨w, hw⟩ := h
  dsimp only [JMTraceCond] at hw
  obtain ⟨hm_ge, hH_eq, hQ_eq2, hn_lt, hxEnd_lt, hyEnd_lt, hL_le, hI_eq,
    hS_mask, hS_sum, hHalt_eq, hX_mask, hY_mask,
    hZX_mask, hZXW, hZX_lo, hZX_hi,
    hZY_mask, hZYW, hZY_lo, hZY_hi,
    hSsplit, hSbranch, hStrans, hXtrans, hYtrans⟩ := hw
  set T := w (Sum.inl 0); set m := w (Sum.inl 1); set H := w (Sum.inl 2)
  set Q := w (Sum.inl 3); set I := w (Sum.inl 4); set X := w (Sum.inl 5)
  set Y := w (Sum.inl 6); set ZX := w (Sum.inl 7); set WX := w (Sum.inl 8)
  set ZY := w (Sum.inl 9); set WY := w (Sum.inl 10)
  set xEnd := w (Sum.inl 11); set yEnd := w (Sum.inl 12)
  let S : Fin (L + 1) → ℕ := fun i => w (Sum.inr (0, i))
  let Spos : Fin (L + 1) → ℕ := fun i => w (Sum.inr (1, i))
  let Szero : Fin (L + 1) → ℕ := fun i => w (Sum.inr (2, i))
  let F := (H - 1) * I
  change ∀ i, BitMask (S i) I at hS_mask
  change (∑ i, S i) = I at hS_sum
  change (∑ i, if isHaltingIdx M i = true then S i else 0) = Q ^ T at hHalt_eq
  change ∀ i, Spos i + Szero i = S i at hSsplit
  have hB : 0 < m + 1 := by omega
  have hQ_pow : Q = 2 ^ (m + 1) := by rw [hQ_eq2, hH_eq, pow_succ']
  have hH_ge : 2 ≤ H := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm_ge; omega
  have hQ_ge : 2 ≤ Q := by omega
  have hI_val : I = onesMask Q T := (onesMask_eq_iff Q T I hQ_ge).mp hI_eq
  have hI_dig : ∀ t, blockDigit Q t I = if t ≤ T then 1 else 0 := fun t => by
    rw [hI_val]; simpa using blockDigit_mul_onesMask (c := 1) hQ_ge (by omega) t
  have hF_dig : ∀ t, blockDigit Q t F = if t ≤ T then H - 1 else 0 := fun t => by
    dsimp [F]; rw [hI_val]; exact blockDigit_mul_onesMask hQ_ge (by omega) t
  have hbit_le : ∀ A, BitMask A I → ∀ t, blockDigit Q t A ≤ if t ≤ T then 1 else 0 := by
    intro A hA t
    have hbm := (bitMask_iff_forall_blockDigit hB A I).mp hA t
    rw [← hQ_pow, hI_dig t] at hbm; split_ifs at hbm ⊢
    · exact (bitMask_one_iff _).mp hbm
    · rw [(bitMask_zero_iff _).mp hbm]
  have hreg_lt : ∀ R, BitMask R F → ∀ t, blockDigit Q t R < if t ≤ T then H else 1 := by
    intro R hR t
    have hbm := (bitMask_iff_forall_blockDigit hB R F).mp hR t
    rw [← hQ_pow, hF_dig t] at hbm; split_ifs at hbm ⊢
    · rw [hH_eq] at hbm ⊢; exact (bitMask_two_pow_sub_one_iff m _).mp hbm
    · rw [(bitMask_zero_iff _).mp hbm]; omega
  have hS_le : ∀ i t, blockDigit Q t (S i) ≤ if t ≤ T then 1 else 0 := fun i => hbit_le (S i) (hS_mask i)
  have hX_lt := hreg_lt X hX_mask
  have hY_lt := hreg_lt Y hY_mask
  have hZX_le := hbit_le ZX hZX_mask
  have hZY_le := hbit_le ZY hZY_mask
  have hmulH_dig : ∀ Z : ℕ, (∀ t, blockDigit Q t Z ≤ if t ≤ T then 1 else 0) →
      ∀ t, blockDigit Q t (H * Z) = H * blockDigit Q t Z := by
    intro Z hZ t
    have hZ_eq : Z = ∑ j ∈ Finset.range (T + 1), blockDigit Q j Z * Q ^ j := by
      apply eq_of_forall_blockDigit_eq hQ_ge; intro u
      rw [blockDigit_sum_base hQ_ge (fun j => blockDigit Q j Z)
        (fun j _ => by have := hZ j; by_cases hj : j ≤ T <;> (simp [hj] at this; omega))]
      by_cases hu : u ≤ T
      · simp [hu]
      · simp only [hu, ↓reduceIte]; have := hZ u; simp [hu] at this; exact this
    conv_lhs => rw [hZ_eq, Finset.mul_sum]
    have hrew : (∑ j ∈ Finset.range (T + 1), H * (blockDigit Q j Z * Q ^ j)) =
        ∑ j ∈ Finset.range (T + 1), (H * blockDigit Q j Z) * Q ^ j :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, blockDigit_sum_base hQ_ge _ (fun j hj => by
      have h1 : blockDigit Q j Z ≤ 1 := by have := hZ j; simp [hj] at this; exact this
      have h2 : H * blockDigit Q j Z ≤ H := by simpa using Nat.mul_le_mul_left H h1
      omega)]
    by_cases ht : t ≤ T
    · simp [ht]
    · simp only [ht, ↓reduceIte]; have := hZ t; simp [ht] at this; simp [this]
  have hpos_dec : ∀ (R Z : ℕ),
      (∀ t, blockDigit Q t R < if t ≤ T then H else 1) →
      (∀ t, blockDigit Q t Z ≤ if t ≤ T then 1 else 0) →
      BitMask (H * Z) (R + F) → BitMask (R + F) (F + H * Z) →
      ∀ t ≤ T, blockDigit Q t Z = if blockDigit Q t R = 0 then 0 else 1 := by
    intro R Z hR_lt hZ_le hlo hhi t ht
    have h1 := (bitMask_iff_forall_blockDigit hB (H * Z) (R + F)).mp hlo t
    have h2 := (bitMask_iff_forall_blockDigit hB (R + F) (F + H * Z)).mp hhi t
    rw [← hQ_pow] at h1 h2; rw [hmulH_dig Z hZ_le t] at h1
    have hRF : blockDigit Q t (R + F) = blockDigit Q t R + (H - 1) := by
      rw [blockDigit_add_of_lt hQ_ge (fun u => by
        have := hR_lt u; rw [hF_dig u]; split_ifs at this ⊢ <;> omega) t, hF_dig t]; simp [ht]
    have hFHZ : blockDigit Q t (F + H * Z) = (H - 1) + H * blockDigit Q t Z := by
      rw [blockDigit_add_of_lt hQ_ge (fun u => by
        rw [hF_dig u, hmulH_dig Z hZ_le u]
        have hu := hZ_le u
        by_cases hle : u ≤ T
        · simp only [hle, ↓reduceIte] at hu ⊢
          have hmul : H * blockDigit Q u Z ≤ H := by simpa using Nat.mul_le_mul_left H hu
          omega
        · simp only [hle, ↓reduceIte, Nat.le_zero] at hu ⊢
          rw [hu]; omega) t,
        hF_dig t, hmulH_dig Z hZ_le t]; simp [ht]
    rw [hRF] at h1 h2; rw [hFHZ] at h2
    have hrlt : blockDigit Q t R < 2 ^ m := by have := hR_lt t; simp [ht, hH_eq] at this; exact this
    have hzle : blockDigit Q t Z ≤ 1 := by have := hZ_le t; simp [ht] at this; exact this
    rw [hH_eq] at h1 h2; exact (single_block_pos_indicator_iff hrlt hzle).mp ⟨h1, h2⟩
  have hcomp_dec : ∀ (Z W : ℕ),
      (∀ t, blockDigit Q t Z ≤ if t ≤ T then 1 else 0) → Z + W = I →
      ∀ t, blockDigit Q t W = if t ≤ T then 1 - blockDigit Q t Z else 0 := by
    intro Z W hZ_le hZW t
    have hW_eq : W = ∑ j ∈ Finset.range (T + 1), (1 - blockDigit Q j Z) * Q ^ j := by
      have hsum : Z + ∑ j ∈ Finset.range (T + 1), (1 - blockDigit Q j Z) * Q ^ j = I := by
        apply eq_of_forall_blockDigit_eq hQ_ge; intro u
        have hd := blockDigit_sum_base (T := T) hQ_ge (fun j => 1 - blockDigit Q j Z) (fun _ _ => by omega) u
        rw [blockDigit_add_of_lt hQ_ge (fun u' => by
          rw [blockDigit_sum_base (T := T) hQ_ge _ (fun _ _ => by omega) u']
          have := hZ_le u'; split_ifs at this ⊢ <;> omega) u, hd, hI_dig u]
        have := hZ_le u; split_ifs at this ⊢ <;> omega
      omega
    rw [hW_eq, blockDigit_sum_base hQ_ge _ (fun _ _ => by omega) t]
  have hZX_val := hpos_dec X ZX hX_lt hZX_le hZX_lo hZX_hi
  have hZY_val := hpos_dec Y ZY hY_lt hZY_le hZY_lo hZY_hi
  have hWX_dig := hcomp_dec ZX WX hZX_le hZXW
  have hWY_dig := hcomp_dec ZY WY hZY_le hZYW
  have hS_sum_dig : ∀ t, (∑ i : Fin (L + 1), blockDigit Q t (S i)) = if t ≤ T then 1 else 0 := fun t => by
    have h1 := blockDigit_sum_fin_le_one hQ_ge S (fun i u => by have := hS_le i u; split_ifs at this <;> omega)
      (by omega) t
    rw [hS_sum, hI_dig t] at h1; exact h1.symm
  have hex_pc : ∀ t ≤ T, ∃ i : Fin (L + 1),
      blockDigit Q t (S i) = 1 ∧ ∀ j : Fin (L + 1), j ≠ i → blockDigit Q t (S j) = 0 := by
    intro t ht
    have hsum1 : ∑ i : Fin (L + 1), blockDigit Q t (S i) = 1 := by simpa [ht] using hS_sum_dig t
    have hne0 : ∃ i ∈ (Finset.univ : Finset (Fin (L + 1))), blockDigit Q t (S i) ≠ 0 := by
      by_contra hall; push Not at hall; have := Finset.sum_eq_zero hall; omega
    obtain ⟨i, _, hi0⟩ := hne0
    have hi1 : blockDigit Q t (S i) = 1 := by have := hS_le i t; simp [ht] at this; omega
    refine ⟨i, hi1, fun j hji => ?_⟩
    have hsplit : ∑ k : Fin (L + 1), blockDigit Q t (S k) =
        blockDigit Q t (S i) + ∑ k ∈ Finset.univ.erase i, blockDigit Q t (S k) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have herase : ∑ k ∈ Finset.univ.erase i, blockDigit Q t (S k) = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp herase) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  choose pcAt hpc_one hpc_zero using hex_pc
  have hhalt_pc : ∀ t (ht : t ≤ T), isHaltingIdx M (pcAt t ht) = true ↔ t = T := by
    intro t ht
    have hdig := congrArg (blockDigit Q t) hHalt_eq
    have hle1 : ∀ i u, blockDigit Q u (if isHaltingIdx M i = true then S i else 0) ≤ 1 := by
      intro i u; by_cases h : isHaltingIdx M i = true
      · simp only [h, ↓reduceIte]; have := hS_le i u; split_ifs at this <;> omega
      · simp [h, blockDigit]
    rw [blockDigit_sum_fin_le_one hQ_ge (fun i => if isHaltingIdx M i = true then S i else 0) hle1
      (by omega) t] at hdig
    have hqt : blockDigit Q t (Q ^ T) = if t = T then 1 else 0 := by
      simpa using blockDigit_mul_pow (c := 1) hQ_ge (by omega) t
    rw [hqt, Finset.sum_eq_single (pcAt t ht)] at hdig
    · by_cases hh : isHaltingIdx M (pcAt t ht) = true <;> by_cases hteq : t = T
      · exact ⟨fun _ => hteq, fun _ => hh⟩
      · simp only [hh, hteq, ↓reduceIte, hpc_one t ht] at hdig; omega
      · simp only [hh] at hdig; simp [hteq, blockDigit] at hdig
      · exact ⟨fun h => absurd h hh, fun h => absurd h hteq⟩
    · intro i _ hne; by_cases h : isHaltingIdx M i = true
      · simp only [h, ↓reduceIte]; exact hpc_zero t ht i hne
      · simp [h, blockDigit]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdec_split : ∀ (i : Fin (L + 1)) (r : Fin 2) (nz ns : ℕ),
      M.prog[i.val]? = some (.decJump r nz ns) →
      ∀ t,
        (blockDigit Q t (Spos i) =
          if ht : t ≤ T then
            if pcAt t ht = i then (if blockDigit Q t (if r = 0 then X else Y) = 0 then 0 else 1) else 0
          else 0) ∧
        (blockDigit Q t (Szero i) =
          if ht : t ≤ T then
            if pcAt t ht = i then (if blockDigit Q t (if r = 0 then X else Y) = 0 then 1 else 0) else 0
          else 0) := by
    intro i r nz ns hp t
    have hbr := hSbranch i; rw [hp] at hbr
    let Z := if r = 0 then ZX else ZY; let W := if r = 0 then WX else WY
    have hZ_bm : BitMask (Spos i) Z ∧ BitMask (Szero i) W := by
      fin_cases r <;> simpa [Z, W, Fin.zero_eta, Fin.mk_one] using hbr
    have hZ_d : ∀ u, blockDigit Q u Z =
        if u ≤ T then (if blockDigit Q u (if r = 0 then X else Y) = 0 then 0 else 1) else 0 := fun u => by
      fin_cases r
      · simp only [Z, Fin.zero_eta, ↓reduceIte]; by_cases hu : u ≤ T
        · simp [hu, hZX_val u hu]
        · have := hZX_le u; simp [hu] at this ⊢; exact this
      · simp only [Z, Fin.mk_one, one_ne_zero, ↓reduceIte]; by_cases hu : u ≤ T
        · simp [hu, hZY_val u hu]
        · have := hZY_le u; simp [hu] at this ⊢; exact this
    have hW_d : ∀ u, blockDigit Q u W =
        if u ≤ T then (if blockDigit Q u (if r = 0 then X else Y) = 0 then 1 else 0) else 0 := fun u => by
      fin_cases r
      · simp only [W, Fin.zero_eta, ↓reduceIte]; rw [hWX_dig u]; by_cases hu : u ≤ T
        · simp [hu, hZX_val u hu]; split_ifs <;> rfl
        · simp [hu]
      · simp only [W, Fin.mk_one, one_ne_zero, ↓reduceIte]; rw [hWY_dig u]; by_cases hu : u ≤ T
        · simp [hu, hZY_val u hu]; split_ifs <;> rfl
        · simp [hu]
    have hpos_le : ∀ u, blockDigit Q u (Spos i) ≤ blockDigit Q u Z := fun u => by
      have hb := (bitMask_iff_forall_blockDigit hB (Spos i) Z).mp hZ_bm.1 u
      rw [← hQ_pow] at hb; rw [hZ_d u] at hb ⊢
      by_cases hu : u ≤ T
      · simp only [hu, ↓reduceIte] at hb ⊢
        by_cases h0 : blockDigit Q u (if r = 0 then X else Y) = 0
        · simp only [h0, ↓reduceIte] at hb ⊢; rw [(bitMask_zero_iff _).mp hb]
        · simp only [h0, ↓reduceIte] at hb ⊢; exact (bitMask_one_iff _).mp hb
      · simp only [hu, ↓reduceIte] at hb ⊢; rw [(bitMask_zero_iff _).mp hb]
    have hzero_le : ∀ u, blockDigit Q u (Szero i) ≤ blockDigit Q u W := fun u => by
      have hb := (bitMask_iff_forall_blockDigit hB (Szero i) W).mp hZ_bm.2 u
      rw [← hQ_pow] at hb; rw [hW_d u] at hb ⊢
      by_cases hu : u ≤ T
      · simp only [hu, ↓reduceIte] at hb ⊢
        by_cases h0 : blockDigit Q u (if r = 0 then X else Y) = 0
        · simp only [h0, ↓reduceIte] at hb ⊢; exact (bitMask_one_iff _).mp hb
        · simp only [h0, ↓reduceIte] at hb ⊢; rw [(bitMask_zero_iff _).mp hb]
      · simp only [hu, ↓reduceIte] at hb ⊢; rw [(bitMask_zero_iff _).mp hb]
    have hsum_d := congrArg (blockDigit Q t) (hSsplit i)
    rw [blockDigit_add_of_lt hQ_ge (fun u => by
      have h1 := hpos_le u; have h2 := hzero_le u; rw [hZ_d u] at h1; rw [hW_d u] at h2
      split_ifs at h1 h2 <;> omega) t] at hsum_d
    have h1 := hpos_le t; have h2 := hzero_le t; rw [hZ_d t] at h1; rw [hW_d t] at h2
    by_cases ht : t ≤ T
    · simp only [ht, ↓reduceDIte]
      by_cases hpc : pcAt t ht = i
      · subst hpc; rw [hpc_one t ht] at hsum_d; simp only [↓reduceIte]
        split_ifs at h1 h2 ⊢ <;> omega
      · rw [hpc_zero t ht i (Ne.symm hpc)] at hsum_d; simp only [hpc, ↓reduceIte]; omega
    · simp only [ht, ↓reduceDIte]; simp only [ht, ↓reduceIte] at h1 h2; omega
  have hpc0 : (pcAt 0 (Nat.zero_le T)).val = 0 := by
    have h0 := congrArg (blockDigit Q 0) (hStrans ⟨0, by omega⟩)
    simp only [↓reduceIte] at h0
    rw [blockDigit_add_of_lt hQ_ge (fun u => by
      cases u with
      | zero => rw [(blockDigit_mul_Q hQ_ge _).1]; simp [blockDigit, Nat.mod_eq_of_lt (by omega : 1 < Q)]; omega
      | succ u =>
        have h1 : blockDigit Q (u + 1) 1 = 0 := by
          have hlt : 1 < Q ^ (u + 1) := by have := le_self_pow₀ (a := Q) (by omega) (by omega : u + 1 ≠ 0); omega
          simp [blockDigit, Nat.div_eq_of_lt hlt]
        rw [h1, zero_add]; exact Nat.mod_lt _ (by omega)) 0,
      (blockDigit_mul_Q hQ_ge _).1, add_zero] at h0
    have h1 : blockDigit Q 0 1 = 1 := by simp [blockDigit, Nat.mod_eq_of_lt (by omega : 1 < Q)]
    rw [h1] at h0; by_contra hne
    have hz := hpc_zero 0 (Nat.zero_le T) ⟨0, by omega⟩ (fun h => hne (congrArg Fin.val h).symm)
    change blockDigit Q 0 (S ⟨0, by omega⟩) = 1 at h0
    omega
  -- Unified backward register decoder for `r : Fin 2` (handles BOTH `t = 0` and every `t < T`)
  have hreg_bwd : ∀ (r : Fin 2) (initV rEnd : ℕ),
      initV < H → rEnd < H →
      let R := if r = 0 then X else Y
      R + Q * (∑ i : Fin (L + 1),
            match M.prog[i.val]? with | some (.decJump r' _ _) => if r' = r then Spos i else 0 | _ => 0) +
          rEnd * Q ^ (T + 1) =
        initV + Q * R + Q * (∑ i : Fin (L + 1),
            match M.prog[i.val]? with | some (.inc r' _) => if r' = r then S i else 0 | _ => 0) →
      blockDigit Q 0 R = initV ∧
      ∀ t (ht : t < T),
        blockDigit Q (t + 1) R +
          (match M.prog[(pcAt t ht.le).val]? with
           | some (.decJump r' _ _) => if r' = r then (if blockDigit Q t R = 0 then 0 else 1) else 0
           | _ => 0) =
        blockDigit Q t R +
          (match M.prog[(pcAt t ht.le).val]? with
           | some (.inc r' _) => if r' = r then 1 else 0
           | _ => 0) := by
    intro r initV rEnd hinit_lt hrEnd_lt R hRtrans
    have hR_lt : ∀ t, blockDigit Q t R < if t ≤ T then H else 1 := by
      dsimp only [R]; fin_cases r
      · simpa using hX_lt
      · simpa using hY_lt
    let decT : Fin (L + 1) → ℕ := fun i =>
      match M.prog[i.val]? with | some (.decJump r' _ _) => if r' = r then Spos i else 0 | _ => 0
    let incT : Fin (L + 1) → ℕ := fun i =>
      match M.prog[i.val]? with | some (.inc r' _) => if r' = r then S i else 0 | _ => 0
    have hdec_le1 : ∀ i u, blockDigit Q u (decT i) ≤ 1 := fun i u => by
      dsimp only [decT]; cases hp : M.prog[i.val]? with
      | none => simp [blockDigit]
      | some ins => cases ins with
        | decJump r' _ _ =>
          dsimp only; by_cases hrr : r' = r
          · subst hrr; simp only [↓reduceIte]; rw [(hdec_split i r' _ _ hp u).1]; split_ifs <;> omega
          · simp [hrr, blockDigit]
        | _ => simp [blockDigit]
    have hinc_le1 : ∀ i u, blockDigit Q u (incT i) ≤ 1 := fun i u => by
      dsimp only [incT]; cases M.prog[i.val]? with
      | none => simp [blockDigit]
      | some ins => cases ins with
        | inc r' _ =>
          dsimp only; by_cases hrr : r' = r
          · simp only [hrr, ↓reduceIte]; have := hS_le i u; split_ifs at this <;> omega
          · simp [hrr, blockDigit]
        | _ => simp [blockDigit]
    have hdec_val : ∀ u, blockDigit Q u (∑ i, decT i) =
        if hu : u < T then
          match M.prog[(pcAt u hu.le).val]? with
          | some (.decJump r' _ _) => if r' = r then (if blockDigit Q u R = 0 then 0 else 1) else 0
          | _ => 0
        else 0 := by
      intro u; rw [blockDigit_sum_fin_le_one hQ_ge decT hdec_le1 (by omega) u]
      by_cases hu : u < T
      · simp only [hu, ↓reduceDIte]; rw [Finset.sum_eq_single (pcAt u hu.le)]
        · dsimp only [decT]; cases hp : M.prog[(pcAt u hu.le).val]? with
          | none => simp [blockDigit]
          | some ins => cases ins with
            | decJump r' _ _ =>
              dsimp only; by_cases hrr : r' = r
              · subst hrr; simp only [↓reduceIte]; rw [(hdec_split _ r' _ _ hp u).1]; simp [hu.le, R]
              · simp [hrr, blockDigit]
            | _ => simp [blockDigit]
        · intro i _ hne; dsimp only [decT]; cases hp : M.prog[i.val]? with
          | none => simp [blockDigit]
          | some ins => cases ins with
            | decJump r' _ _ =>
              dsimp only; by_cases hrr : r' = r
              · subst hrr; simp only [↓reduceIte]; rw [(hdec_split i r' _ _ hp u).1]; simp [hu.le, hne.symm]
              · simp [hrr, blockDigit]
            | _ => simp [blockDigit]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hu, ↓reduceDIte]; refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only [decT]; cases hp : M.prog[i.val]? with
        | none => simp [blockDigit]
        | some ins => cases ins with
          | decJump r' _ _ =>
            dsimp only; by_cases hrr : r' = r
            · subst hrr; simp only [↓reduceIte]; rw [(hdec_split i r' _ _ hp u).1]
              by_cases hueq : u = T
              · subst hueq; by_cases hpc : pcAt T le_rfl = i
                · exfalso; have hh := (hhalt_pc T le_rfl).mpr rfl
                  rw [hpc] at hh; simp [isHaltingIdx, hp] at hh
                · simp [hpc]
              · have hnot : ¬ u ≤ T := by omega
                simp [hnot]
            · simp [hrr, blockDigit]
          | _ => simp [blockDigit]
    have hinc_val : ∀ u, blockDigit Q u (∑ i, incT i) =
        if hu : u < T then
          match M.prog[(pcAt u hu.le).val]? with | some (.inc r' _) => if r' = r then 1 else 0 | _ => 0
        else 0 := by
      intro u; rw [blockDigit_sum_fin_le_one hQ_ge incT hinc_le1 (by omega) u]
      by_cases hu : u < T
      · simp only [hu, ↓reduceDIte]; rw [Finset.sum_eq_single (pcAt u hu.le)]
        · dsimp only [incT]; cases M.prog[(pcAt u hu.le).val]? with
          | none => simp [blockDigit]
          | some ins => cases ins with
            | inc r' _ =>
              dsimp only; by_cases hrr : r' = r
              · simp only [hrr, ↓reduceIte]; exact hpc_one u hu.le
              · simp [hrr, blockDigit]
            | _ => simp [blockDigit]
        · intro i _ hne; dsimp only [incT]; cases M.prog[i.val]? with
          | none => simp [blockDigit]
          | some ins => cases ins with
            | inc r' _ =>
              dsimp only; by_cases hrr : r' = r
              · simp only [hrr, ↓reduceIte]; exact hpc_zero u hu.le i hne
              · simp [hrr, blockDigit]
            | _ => simp [blockDigit]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hu, ↓reduceDIte]; refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only [incT]; cases hp : M.prog[i.val]? with
        | none => simp [blockDigit]
        | some ins => cases ins with
          | inc r' _ =>
            dsimp only; by_cases hrr : r' = r
            · simp only [hrr, ↓reduceIte]
              by_cases hueq : u = T
              · subst hueq; by_cases hpc : pcAt T le_rfl = i
                · exfalso; have hh := (hhalt_pc T le_rfl).mpr rfl
                  rw [hpc] at hh; simp [isHaltingIdx, hp] at hh
                · exact hpc_zero T le_rfl i (Ne.symm hpc)
              · have := hS_le i u
                have hnot : ¬ u ≤ T := by omega
                simp [hnot] at this; exact this
            · simp [hrr, blockDigit]
          | _ => simp [blockDigit]
    have hdec_ub : ∀ u, blockDigit Q u (∑ i, decT i) ≤ if u < T then 1 else 0 := fun u => by
      rw [hdec_val u]; by_cases hu : u < T
      · simp only [hu, ↓reduceDIte, ↓reduceIte]
        cases M.prog[(pcAt u hu.le).val]? with
        | none => simp
        | some ins => cases ins with
          | decJump r' _ _ =>
            dsimp only; by_cases hrr : r' = r
            · simp only [hrr, ↓reduceIte]; split_ifs <;> omega
            · simp [hrr]
          | _ => simp
      · simp [hu]
    have hinc_ub : ∀ u, blockDigit Q u (∑ i, incT i) ≤ if u < T then 1 else 0 := fun u => by
      rw [hinc_val u]; by_cases hu : u < T
      · simp only [hu, ↓reduceDIte, ↓reduceIte]
        cases M.prog[(pcAt u hu.le).val]? with
        | none => simp
        | some ins => cases ins with
          | inc r' _ => dsimp only; by_cases hrr : r' = r <;> simp [hrr]
          | _ => simp
      · simp [hu]
    have hL12_lt : ∀ u, blockDigit Q u R + blockDigit Q u (Q * ∑ i, decT i) < Q := fun u => by
      have hr := hR_lt u; cases u with
      | zero => rw [(blockDigit_mul_Q hQ_ge _).1]; split_ifs at hr <;> omega
      | succ u => rw [(blockDigit_mul_Q hQ_ge _).2]; have hd := hdec_ub u; split_ifs at hr hd <;> omega
    have hL12 := blockDigit_add_of_lt hQ_ge hL12_lt
    have hL123_lt : ∀ u, blockDigit Q u (R + Q * ∑ i, decT i) + blockDigit Q u (rEnd * Q ^ (T + 1)) < Q := fun u => by
      rw [hL12 u, blockDigit_mul_pow hQ_ge (by omega : rEnd < Q) u]; split_ifs with hu
      · subst hu; have hr := hR_lt (T + 1); have hd := hdec_ub T
        rw [(blockDigit_mul_Q hQ_ge _).2]; simp at hr hd; omega
      · rw [add_zero]; exact hL12_lt u
    have hi_d : ∀ u, blockDigit Q u initV = if u = 0 then initV else 0 :=
      fun u => by simpa using blockDigit_mul_pow (k := 0) hQ_ge (by omega : initV < Q) u
    have hR12_lt : ∀ u, blockDigit Q u initV + blockDigit Q u (Q * R) < Q := fun u => by
      rw [hi_d u]; cases u with
      | zero => rw [(blockDigit_mul_Q hQ_ge _).1]; simp; omega
      | succ u => rw [(blockDigit_mul_Q hQ_ge _).2]; have hr := hR_lt u; simp; split_ifs at hr <;> omega
    have hR12 := blockDigit_add_of_lt hQ_ge hR12_lt
    have hR123_lt : ∀ u, blockDigit Q u (initV + Q * R) + blockDigit Q u (Q * ∑ i, incT i) < Q := fun u => by
      rw [hR12 u, hi_d u]; cases u with
      | zero => rw [(blockDigit_mul_Q hQ_ge _).1, (blockDigit_mul_Q hQ_ge _).1]; simp; omega
      | succ u =>
        rw [(blockDigit_mul_Q hQ_ge _).2, (blockDigit_mul_Q hQ_ge _).2]
        have hr := hR_lt u; have hi := hinc_ub u
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]; split_ifs at hr hi <;> omega
    refine ⟨?_, fun t ht => ?_⟩
    · have h0 := congrArg (blockDigit Q 0) hRtrans
      rw [blockDigit_add_of_lt hQ_ge hL123_lt 0, hL12 0,
        blockDigit_mul_pow hQ_ge (by omega : rEnd < Q) 0,
        (blockDigit_mul_Q hQ_ge _).1,
        blockDigit_add_of_lt hQ_ge hR123_lt 0, hR12 0, hi_d 0,
        (blockDigit_mul_Q hQ_ge _).1, (blockDigit_mul_Q hQ_ge _).1] at h0
      simpa using h0
    · have hdig := congrArg (blockDigit Q (t + 1)) hRtrans
      have hneT : t ≠ T := by omega
      rw [blockDigit_add_of_lt hQ_ge hL123_lt (t + 1), hL12 (t + 1),
        blockDigit_mul_pow hQ_ge (by omega : rEnd < Q) (t + 1),
        (blockDigit_mul_Q hQ_ge _).2,
        blockDigit_add_of_lt hQ_ge hR123_lt (t + 1), hR12 (t + 1), hi_d (t + 1),
        (blockDigit_mul_Q hQ_ge _).2,
        (blockDigit_mul_Q hQ_ge _).2, hdec_val t, hinc_val t] at hdig
      simpa [ht, hneT] using hdig
  have hX_bwd := hreg_bwd 0 n xEnd hn_lt hxEnd_lt (by
    rw [(jm_decSum_eq M Spos).1, (jm_incSum_eq M S).1]; exact hXtrans)
  have hY_bwd := hreg_bwd 1 0 yEnd (by omega) hyEnd_lt (by
    rw [(jm_decSum_eq M Spos).2, (jm_incSum_eq M S).2, zero_add]; exact hYtrans)
  have hx0 : blockDigit Q 0 X = n := hX_bwd.1
  have hy0 : blockDigit Q 0 Y = 0 := hY_bwd.1
  -- Single-step soundness at every `t < T`
  have hstep_bwd : ∀ t (ht : t < T),
      ∃ nxtPC : ℕ, clampIdx L nxtPC = pcAt (t + 1) (by omega) ∧
        minskyStep M (mkCfg2 (pcAt t (by omega)).val (blockDigit Q t X) (blockDigit Q t Y)) =
          some (mkCfg2 nxtPC (blockDigit Q (t + 1) X) (blockDigit Q (t + 1) Y)) := by
    intro t ht
    have ht_le : t ≤ T := by omega
    have ht1_le : t + 1 ≤ T := by omega
    have hnhalt : isHaltingIdx M (pcAt t ht_le) = false := by
      cases hh : isHaltingIdx M (pcAt t ht_le)
      · rfl
      · exfalso; exact (by omega : t ≠ T) ((hhalt_pc t ht_le).mp hh)
    have hX_step := hX_bwd.2 t ht
    have hY_step := hY_bwd.2 t ht
    let jNext := pcAt (t + 1) ht1_le
    have hSnext := congrArg (blockDigit Q (t + 1)) (hStrans jNext)
    let nTerm : Fin (L + 1) → ℕ := fun i =>
      match M.prog[i.val]? with
      | some (.inc _ nxt) => if clampIdx L nxt = jNext then S i else 0
      | some (.decJump _ nz ns) =>
        (if clampIdx L nz = jNext then Szero i else 0) + (if clampIdx L ns = jNext then Spos i else 0)
      | _ => 0
    have hadd_s : blockDigit Q (t + 1) ((if jNext.val = 0 then 1 else 0) + Q * ∑ i, nTerm i) =
        blockDigit Q t (∑ i, nTerm i) := by
      have hc0 : ∀ u, blockDigit Q (u + 1) (if jNext.val = 0 then 1 else 0) = 0 := fun u => by
        have hlt : (if jNext.val = 0 then 1 else 0) < Q ^ (u + 1) := by
          have := le_self_pow₀ (a := Q) (by omega) (by omega : u + 1 ≠ 0); split_ifs <;> omega
        unfold blockDigit; rw [Nat.div_eq_of_lt hlt]; simp
      rw [blockDigit_add_of_lt hQ_ge (fun u => by
        cases u with
        | zero =>
          rw [(blockDigit_mul_Q hQ_ge _).1, add_zero]
          have hlt : (if jNext.val = 0 then 1 else 0) < Q := by split_ifs <;> omega
          rw [blockDigit, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlt]; exact hlt
        | succ u => rw [hc0 u, zero_add]; exact Nat.mod_lt _ (by omega)) (t + 1),
        hc0 t, zero_add, (blockDigit_mul_Q hQ_ge _).2]
    rw [hpc_one (t + 1) ht1_le, hadd_s] at hSnext
    have hdj_le1 : ∀ (i : Fin (L + 1)) (r : Fin 2) (nz ns : ℕ),
        M.prog[i.val]? = some (.decJump r nz ns) →
        ∀ v, blockDigit Q v (Spos i) ≤ 1 ∧ blockDigit Q v (Szero i) ≤ 1 := by
      intro i r nz ns hp v
      obtain ⟨h1, h2⟩ := hdec_split i r nz ns hp v
      rw [h1, h2]
      by_cases hv : v ≤ T
      · simp only [hv, ↓reduceDIte]
        constructor <;> (split_ifs <;> omega)
      · simp only [hv, ↓reduceDIte]; omega
    have hdj_add : ∀ (i : Fin (L + 1)) (r : Fin 2) (nz ns : ℕ),
        M.prog[i.val]? = some (.decJump r nz ns) →
        ∀ u, blockDigit Q u ((if clampIdx L nz = jNext then Szero i else 0) +
          (if clampIdx L ns = jNext then Spos i else 0)) =
          blockDigit Q u (if clampIdx L nz = jNext then Szero i else 0) +
          blockDigit Q u (if clampIdx L ns = jNext then Spos i else 0) := by
      intro i r nz ns hp u
      refine blockDigit_add_of_lt hQ_ge (fun v => ?_) u
      have h1 : blockDigit Q v (if clampIdx L nz = jNext then Szero i else 0) ≤ 1 := by
        by_cases h : clampIdx L nz = jNext
        · simp only [h, ↓reduceIte]; exact (hdj_le1 i r nz ns hp v).2
        · simp [h, blockDigit]
      have h2 : blockDigit Q v (if clampIdx L ns = jNext then Spos i else 0) ≤ 1 := by
        by_cases h : clampIdx L ns = jNext
        · simp only [h, ↓reduceIte]; exact (hdj_le1 i r nz ns hp v).1
        · simp [h, blockDigit]
      omega
    have hnTerm_le : ∀ i u, blockDigit Q u (nTerm i) ≤ 2 := fun i u => by
      dsimp only [nTerm]; cases hp : M.prog[i.val]? with
      | none => simp [blockDigit]
      | some ins => cases ins with
        | halt => simp [blockDigit]
        | inc _ nxt =>
          dsimp only; by_cases h : clampIdx L nxt = jNext
          · simp only [h, ↓reduceIte]; have := hS_le i u; split_ifs at this <;> omega
          · simp [h, blockDigit]
        | decJump r nz ns =>
          dsimp only; rw [hdj_add i r nz ns hp u]
          have h1 : blockDigit Q u (if clampIdx L nz = jNext then Szero i else 0) ≤ 1 := by
            by_cases h : clampIdx L nz = jNext
            · simp only [h, ↓reduceIte]; exact (hdj_le1 i r nz ns hp u).2
            · simp [h, blockDigit]
          have h2 : blockDigit Q u (if clampIdx L ns = jNext then Spos i else 0) ≤ 1 := by
            by_cases h : clampIdx L ns = jNext
            · simp only [h, ↓reduceIte]; exact (hdj_le1 i r nz ns hp u).1
            · simp [h, blockDigit]
          omega
    have hsum_lt_n : ∀ u, (∑ i : Fin (L + 1), blockDigit Q u (nTerm i)) < Q := fun u =>
      calc ∑ i : Fin (L + 1), blockDigit Q u (nTerm i)
          ≤ ∑ _i : Fin (L + 1), 2 := Finset.sum_le_sum fun i _ => hnTerm_le i u
        _ = 2 * (L + 1) := by simp [mul_comm]
        _ < Q := by omega
    rw [blockDigit_sum_fin_of_lt hQ_ge nTerm hsum_lt_n t, Finset.sum_eq_single (pcAt t ht_le)] at hSnext
    · cases hp : M.prog[(pcAt t ht_le).val]? with
      | none => simp [isHaltingIdx, hp] at hnhalt
      | some ins => cases ins with
        | halt => simp [isHaltingIdx, hp] at hnhalt
        | inc r nxt =>
          dsimp only [nTerm] at hSnext; rw [hp] at hSnext hX_step hY_step
          have hcl : clampIdx L nxt = jNext := by by_contra hne; simp [hne, blockDigit] at hSnext
          refine ⟨nxt, hcl, ?_⟩; unfold minskyStep; simp only [mkCfg2, hp]
          congr 1; refine MinskyConfig.ext rfl (fun r' => ?_)
          fin_cases r <;> fin_cases r' <;>
            (simp [Function.update] at hX_step hY_step ⊢; omega)
        | decJump r nz ns =>
          dsimp only [nTerm] at hSnext; rw [hp] at hSnext hX_step hY_step
          dsimp only at hSnext; rw [hdj_add _ r nz ns hp t] at hSnext
          by_cases hrz : blockDigit Q t (if r = 0 then X else Y) = 0
          · have hsp : blockDigit Q t (Spos (pcAt t ht_le)) = 0 := by
              rw [(hdec_split _ r nz ns hp t).1]; simp [ht_le, hrz]
            have hcl : clampIdx L nz = jNext := by
              by_contra hne
              have h1z : blockDigit Q t (if clampIdx L nz = jNext then Szero (pcAt t ht_le) else 0) = 0 := by
                simp [hne, blockDigit]
              have h2z : blockDigit Q t (if clampIdx L ns = jNext then Spos (pcAt t ht_le) else 0) = 0 := by
                by_cases h2 : clampIdx L ns = jNext
                · simp only [h2, ↓reduceIte]; exact hsp
                · simp [h2, blockDigit]
              rw [h1z, h2z] at hSnext; omega
            refine ⟨nz, hcl, ?_⟩; unfold minskyStep; simp only [mkCfg2, hp]
            fin_cases r
            · simp only [Fin.zero_eta, ↓reduceIte] at hrz hX_step hY_step ⊢
              simp only [hrz, ↓reduceIte]; congr 1; refine MinskyConfig.ext rfl (fun r' => ?_)
              fin_cases r' <;> simp [hrz] at hX_step hY_step ⊢ <;> omega
            · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte] at hrz hX_step hY_step ⊢
              simp only [hrz, ↓reduceIte]; congr 1; refine MinskyConfig.ext rfl (fun r' => ?_)
              fin_cases r' <;> simp [hrz] at hX_step hY_step ⊢ <;> omega
          · have hsz : blockDigit Q t (Szero (pcAt t ht_le)) = 0 := by
              rw [(hdec_split _ r nz ns hp t).2]; simp [ht_le, hrz]
            have hcl : clampIdx L ns = jNext := by
              by_contra hne
              have h1z : blockDigit Q t (if clampIdx L nz = jNext then Szero (pcAt t ht_le) else 0) = 0 := by
                by_cases h1 : clampIdx L nz = jNext
                · simp only [h1, ↓reduceIte]; exact hsz
                · simp [h1, blockDigit]
              have h2z : blockDigit Q t (if clampIdx L ns = jNext then Spos (pcAt t ht_le) else 0) = 0 := by
                simp [hne, blockDigit]
              rw [h1z, h2z] at hSnext; omega
            refine ⟨ns, hcl, ?_⟩; unfold minskyStep; simp only [mkCfg2, hp]
            fin_cases r
            · simp only [Fin.zero_eta, ↓reduceIte] at hrz hX_step hY_step ⊢
              simp only [hrz, ↓reduceIte]; congr 1; refine MinskyConfig.ext rfl (fun r' => ?_)
              fin_cases r' <;> simp [Function.update, hrz] at hX_step hY_step ⊢ <;> omega
            · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte] at hrz hX_step hY_step ⊢
              simp only [hrz, ↓reduceIte]; congr 1; refine MinskyConfig.ext rfl (fun r' => ?_)
              fin_cases r' <;> simp [Function.update, hrz] at hX_step hY_step ⊢ <;> omega
    · intro i _ hne; dsimp only [nTerm]; cases hp : M.prog[i.val]? with
      | none => simp [blockDigit]
      | some ins => cases ins with
        | halt => simp [blockDigit]
        | inc _ nxt =>
          dsimp only; by_cases h : clampIdx L nxt = jNext
          · simp only [h, ↓reduceIte]; exact hpc_zero t ht_le i hne
          · simp [h, blockDigit]
        | decJump r nz ns =>
          dsimp only; rw [hdj_add i r nz ns hp t]
          have hsp0 : blockDigit Q t (Spos i) = 0 := by rw [(hdec_split i r nz ns hp t).1]; simp [ht_le, hne.symm]
          have hsz0 : blockDigit Q t (Szero i) = 0 := by rw [(hdec_split i r nz ns hp t).2]; simp [ht_le, hne.symm]
          have h1z : blockDigit Q t (if clampIdx L nz = jNext then Szero i else 0) = 0 := by
            by_cases h1 : clampIdx L nz = jNext
            · simp only [h1, ↓reduceIte]; exact hsz0
            · simp [h1, blockDigit]
          have h2z : blockDigit Q t (if clampIdx L ns = jNext then Spos i else 0) = 0 := by
            by_cases h2 : clampIdx L ns = jNext
            · simp only [h2, ↓reduceIte]; exact hsp0
            · simp [h2, blockDigit]
          rw [h1z, h2z, add_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Assemble the full `T`-step halting execution
  have hrun_lt : ∀ t (ht : t < T),
      minskyStepN M t (mkCfg2 0 n 0) =
        some (mkCfg2 (pcAt t ht.le).val (blockDigit Q t X) (blockDigit Q t Y)) := by
    intro t; induction t with
    | zero => intro _; rw [minskyStepN, detStepN_zero, hpc0, hx0, hy0]
    | succ t ih =>
      intro ht; have hprev := ih (by omega)
      obtain ⟨nxtPC, hcl, hst⟩ := hstep_bwd t (by omega)
      have hnhalt : isHaltingIdx M (pcAt (t + 1) ht.le) = false := by
        cases hh : isHaltingIdx M (pcAt (t + 1) ht.le)
        · rfl
        · exfalso; exact (by omega : t + 1 ≠ T) ((hhalt_pc (t + 1) ht.le).mp hh)
      have hnxt_lt : nxtPC < L := by
        by_contra hge
        have hL : clampIdx L nxtPC = ⟨L, by omega⟩ := Fin.ext (Nat.min_eq_right (by omega))
        rw [hL] at hcl; rw [← hcl] at hnhalt
        simp [isHaltingIdx, L] at hnhalt
      have hnxt_eq : nxtPC = (pcAt (t + 1) ht.le).val := by
        have := congrArg Fin.val hcl; simp [clampIdx, Nat.min_eq_left (by omega : nxtPC ≤ L)] at this; exact this
      rw [hnxt_eq] at hst; exact detStepN_trans hprev (by rwa [detStepN_one])
  cases hT : T with
  | zero =>
    have hh0 := (hhalt_pc 0 (Nat.zero_le T)).mpr hT.symm
    refine ⟨0, mkCfg2 0 n 0, rfl, ?_⟩
    unfold minskyStep; simp only [mkCfg2]
    unfold isHaltingIdx at hh0; rw [hpc0] at hh0
    cases hp : M.prog[0]? with
    | none => rfl
    | some ins => rw [hp] at hh0; cases ins <;> simp at hh0 ⊢
  | succ T' =>
    have hprev := hrun_lt T' (by omega)
    obtain ⟨nxtPC, hcl, hst⟩ := hstep_bwd T' (by omega)
    have hhT := (hhalt_pc (T' + 1) (by omega)).mpr hT.symm
    refine ⟨T' + 1, mkCfg2 nxtPC (blockDigit Q (T' + 1) X) (blockDigit Q (T' + 1) Y),
      detStepN_trans hprev (by rwa [detStepN_one]), ?_⟩
    unfold minskyStep; simp only [mkCfg2]
    by_cases hlt : nxtPC < L
    · have heq : (pcAt (T' + 1) (by omega)).val = nxtPC := by
        have := congrArg Fin.val hcl; simp [clampIdx, Nat.min_eq_left hlt.le] at this; exact this.symm
      unfold isHaltingIdx at hhT; rw [heq] at hhT
      cases hp : M.prog[nxtPC]? with
      | none => rfl
      | some ins => rw [hp] at hhT; cases ins <;> simp at hhT ⊢
    · rw [List.getElem?_eq_none (by omega)]

/-- **Exact Bidirectional Equivalence (`minsky2CM_halts_iff_jmTrace`):**
A `2`-counter Minsky machine `M` halts from `mkCfg2 0 n 0` iff there exists a witness satisfying
the Jones–Matiyasevich Diophantine trace system `JMTraceCond M n`. -/
theorem minsky2CM_halts_iff_jmTrace (M : Minsky2CM) (n : ℕ) :
    MinskyHaltsFrom M (mkCfg2 0 n 0) ↔ ∃ w, JMTraceCond M n w :=
  ⟨jmTrace_of_minsky2CM_halts M n, minsky2CM_halts_of_jmTrace M n⟩

/-- **Jones–Matiyasevich (1984) Diophantine Theorem for `2`-Counter Minsky Halting
(`minsky2CM_halting_dioph`):**
For every `M : Minsky2CM`, the halting set `{v : Fin 1 → ℕ | MinskyHaltsFrom M (mkCfg2 0 (v 0) 0)}`
is Diophantine (`Dioph`). -/
theorem minsky2CM_halting_dioph (M : Minsky2CM) :
    Dioph {v : Fin 1 → ℕ | MinskyHaltsFrom M (mkCfg2 0 (v 0) 0)} := by
  let L := M.prog.length; let α := Fin 1 ⊕ JMIdx L
  let pN : (α → ℕ) → ℕ := fun u => u (Sum.inl 0)
  let pIn : Fin 13 → (α → ℕ) → ℕ := fun k u => u (Sum.inr (Sum.inl k))
  let pS : Fin (L + 1) → (α → ℕ) → ℕ := fun i u => u (Sum.inr (Sum.inr (0, i)))
  let pSpos : Fin (L + 1) → (α → ℕ) → ℕ := fun i u => u (Sum.inr (Sum.inr (1, i)))
  let pSzero : Fin (L + 1) → (α → ℕ) → ℕ := fun i u => u (Sum.inr (Sum.inr (2, i)))
  have dN : DiophFn pN := proj_dioph _
  have dIn : ∀ k : Fin 13, DiophFn (pIn k) := fun _ => proj_dioph _
  have dS : ∀ i, DiophFn (pS i) := fun _ => proj_dioph _
  have dSpos : ∀ i, DiophFn (pSpos i) := fun _ => proj_dioph _
  have dSzero : ∀ i, DiophFn (pSzero i) := fun _ => proj_dioph _
  have dF : DiophFn fun u => (pIn 2 u - 1) * pIn 4 u := (dIn 2 D- const_dioph 1) D* dIn 4
  have dnext : ∀ j : Fin (L + 1), DiophFn fun u =>
      ∑ i : Fin (L + 1),
        match M.prog[i.val]? with
        | some (.inc _ nxt) => if clampIdx L nxt = j then pS i u else 0
        | some (.decJump _ nz ns) =>
          (if clampIdx L nz = j then pSzero i u else 0) + (if clampIdx L ns = j then pSpos i u else 0)
        | _ => 0 := fun j => diophFn_sum_fin _ fun i => by
    cases M.prog[i.val]? with
    | none => exact const_dioph 0
    | some ins => cases ins with
      | halt => exact const_dioph 0
      | inc _ nxt =>
        by_cases h : clampIdx L nxt = j <;> simp only [h, ↓reduceIte]
        · exact dS i
        · exact const_dioph 0
      | decJump _ nz ns =>
        have d1 : DiophFn fun u => if clampIdx L nz = j then pSzero i u else 0 := by
          by_cases h : clampIdx L nz = j <;> simp only [h, ↓reduceIte]
          · exact dSzero i
          · exact const_dioph 0
        have d2 : DiophFn fun u => if clampIdx L ns = j then pSpos i u else 0 := by
          by_cases h : clampIdx L ns = j <;> simp only [h, ↓reduceIte]
          · exact dSpos i
          · exact const_dioph 0
        exact d1 D+ d2
  have dincX : DiophFn fun u => ∑ i : Fin (L + 1),
      match M.prog[i.val]? with | some (.inc 0 _) => pS i u | _ => 0 :=
    diophFn_sum_fin _ fun i => by
      cases M.prog[i.val]? with
      | none => exact const_dioph 0
      | some ins => cases ins with
        | inc r _ => fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one] <;> first | exact dS i | exact const_dioph 0
        | _ => exact const_dioph 0
  have ddecX : DiophFn fun u => ∑ i : Fin (L + 1),
      match M.prog[i.val]? with | some (.decJump 0 _ _) => pSpos i u | _ => 0 :=
    diophFn_sum_fin _ fun i => by
      cases M.prog[i.val]? with
      | none => exact const_dioph 0
      | some ins => cases ins with
        | decJump r _ _ =>
          fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one] <;> first | exact dSpos i | exact const_dioph 0
        | _ => exact const_dioph 0
  have dincY : DiophFn fun u => ∑ i : Fin (L + 1),
      match M.prog[i.val]? with | some (.inc 1 _) => pS i u | _ => 0 :=
    diophFn_sum_fin _ fun i => by
      cases M.prog[i.val]? with
      | none => exact const_dioph 0
      | some ins => cases ins with
        | inc r _ => fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one] <;> first | exact dS i | exact const_dioph 0
        | _ => exact const_dioph 0
  have ddecY : DiophFn fun u => ∑ i : Fin (L + 1),
      match M.prog[i.val]? with | some (.decJump 1 _ _) => pSpos i u | _ => 0 :=
    diophFn_sum_fin _ fun i => by
      cases M.prog[i.val]? with
      | none => exact const_dioph 0
      | some ins => cases ins with
        | decJump r _ _ =>
          fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one] <;> first | exact dSpos i | exact const_dioph 0
        | _ => exact const_dioph 0
  have dhalt : DiophFn fun u => ∑ i : Fin (L + 1), if isHaltingIdx M i then pS i u else 0 :=
    diophFn_sum_fin _ fun i => by
      cases h : isHaltingIdx M i
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact const_dioph 0
      · simp only [↓reduceIte]; exact dS i
  have dcond : Dioph {u : α → ℕ | JMTraceCond M (u (Sum.inl 0)) (u ∘ Sum.inr)} := by
    have h1 := (const_dioph 1 D≤ dIn 1) D∧ (dIn 2 D= pow_dioph (const_dioph 2) (dIn 1)) D∧
      (dIn 3 D= const_dioph 2 D* dIn 2) D∧ (dN D< dIn 2) D∧ (dIn 11 D< dIn 2) D∧ (dIn 12 D< dIn 2) D∧
      (const_dioph (L + 2) D≤ dIn 2) D∧
      (((dIn 3 D- const_dioph 1) D* dIn 4 D+ const_dioph 1) D= pow_dioph (dIn 3) (dIn 0 D+ const_dioph 1))
    have h2 := (dioph_forall_fin _ fun i => bitMask_dioph (dS i) (dIn 4)) D∧
      (diophFn_sum_fin pS dS D= dIn 4) D∧ (dhalt D= pow_dioph (dIn 3) (dIn 0))
    have h3 := bitMask_dioph (dIn 5) dF D∧ bitMask_dioph (dIn 6) dF D∧
      bitMask_dioph (dIn 7) (dIn 4) D∧ (dIn 7 D+ dIn 8 D= dIn 4) D∧
      bitMask_dioph (dIn 2 D* dIn 7) (dIn 5 D+ dF) D∧ bitMask_dioph (dIn 5 D+ dF) (dF D+ dIn 2 D* dIn 7) D∧
      bitMask_dioph (dIn 9) (dIn 4) D∧ (dIn 9 D+ dIn 10 D= dIn 4) D∧
      bitMask_dioph (dIn 2 D* dIn 9) (dIn 6 D+ dF) D∧ bitMask_dioph (dIn 6 D+ dF) (dF D+ dIn 2 D* dIn 9)
    have h4 : Dioph {u : α → ℕ |
        (∀ i : Fin (L + 1), pSpos i u + pSzero i u = pS i u) ∧
        (∀ i : Fin (L + 1), match M.prog[i.val]? with
          | some (.decJump 0 _ _) => BitMask (pSpos i u) (pIn 7 u) ∧ BitMask (pSzero i u) (pIn 8 u)
          | some (.decJump 1 _ _) => BitMask (pSpos i u) (pIn 9 u) ∧ BitMask (pSzero i u) (pIn 10 u)
          | _ => True)} := by
      refine (dioph_forall_fin _ fun i => (dSpos i D+ dSzero i) D= dS i) D∧ (dioph_forall_fin _ fun i => ?_)
      cases M.prog[i.val]? with
      | none => exact Dioph.ext (const_dioph 0 D= const_dioph 0) fun _ => ⟨fun _ => trivial, fun _ => rfl⟩
      | some ins => cases ins with
        | decJump r _ _ =>
          fin_cases r
          · exact bitMask_dioph (dSpos i) (dIn 7) D∧ bitMask_dioph (dSzero i) (dIn 8)
          · exact bitMask_dioph (dSpos i) (dIn 9) D∧ bitMask_dioph (dSzero i) (dIn 10)
        | _ => exact Dioph.ext (const_dioph 0 D= const_dioph 0) fun _ => ⟨fun _ => trivial, fun _ => rfl⟩
    have h5 := (dioph_forall_fin _ fun j => dS j D= (const_dioph (if j.val = 0 then 1 else 0) D+ dIn 3 D* dnext j)) D∧
      (((dIn 5 D+ dIn 3 D* ddecX) D+ (dIn 11 D* pow_dioph (dIn 3) (dIn 0 D+ const_dioph 1))) D=
        ((dN D+ dIn 3 D* dIn 5) D+ dIn 3 D* dincX)) D∧
      (((dIn 6 D+ dIn 3 D* ddecY) D+ (dIn 12 D* pow_dioph (dIn 3) (dIn 0 D+ const_dioph 1))) D=
        ((dIn 3 D* dIn 6) D+ dIn 3 D* dincY))
    refine Dioph.ext (h1 D∧ h2 D∧ h3 D∧ h4 D∧ h5) fun u => ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, JMTraceCond, Function.comp, pN, pIn, pS, pSpos, pSzero]
    tauto
  refine Dioph.ext (Dioph.ex_dioph dcond) fun v => ?_
  change (∃ w, JMTraceCond M (v 0) (Sum.elim v w ∘ Sum.inr)) ↔ MinskyHaltsFrom M (mkCfg2 0 (v 0) 0)
  have hcomp : ∀ w : JMIdx L → ℕ, Sum.elim v w ∘ Sum.inr = w := fun _ => rfl
  simp_rw [hcomp]; exact (minsky2CM_halts_iff_jmTrace M (v 0)).symm

end JonesMatiyasevich

/-! ## Section 5: Fixed-Polynomial Hilbert 10 & Monogenic Affine `ℤ`-VASS Undecidability -/

section Undecidability

open Encodable
open Nat.Partrec (Code)

/-- Helper: any affine map `n ↦ c + d * (n : ℤ)` (`ℕ → ℤ`) is primitive recursive. -/
private theorem primrec_int_affine (c d : ℤ) : Primrec (fun n : ℕ => c + d * (n : ℤ)) := by
  let cp : ℕ := c.toNat
  let cn : ℕ := (-c).toNat
  let dp : ℕ := d.toNat
  let dn : ℕ := (-d).toNat
  have hc : c = (cp : ℤ) - (cn : ℤ) := by dsimp [cp, cn]; omega
  have hd : d = (dp : ℤ) - (dn : ℤ) := by dsimp [dp, dn]; omega
  have hpos : Primrec (fun n : ℕ => cp + dp * n) :=
    Primrec.nat_add.comp (Primrec.const cp) (Primrec.nat_mul.comp (Primrec.const dp) Primrec.id)
  have hneg : Primrec (fun n : ℕ => cn + dn * n) :=
    Primrec.nat_add.comp (Primrec.const cn) (Primrec.nat_mul.comp (Primrec.const dn) Primrec.id)
  have henc_fn : Primrec (fun n : ℕ =>
      if cn + dn * n ≤ cp + dp * n then 2 * ((cp + dp * n) - (cn + dn * n))
      else 2 * ((cn + dn * n) - (cp + dp * n) - 1) + 1) :=
    Primrec.ite (Primrec.nat_le.comp hneg hpos)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hpos hneg))
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_sub.comp (Primrec.nat_sub.comp hneg hpos) (Primrec.const 1)))
        (Primrec.const 1))
  refine Primrec.encode_iff.mp (henc_fn.of_eq fun n => ?_)
  have hval : c + d * (n : ℤ) = ((cp + dp * n : ℕ) : ℤ) - ((cn + dn * n : ℕ) : ℤ) := by
    rw [hc, hd]; push_cast; ring
  rw [hval]
  by_cases hle : cn + dn * n ≤ cp + dp * n
  · simp only [hle, ↓reduceIte]
    have hnn : ((cp + dp * n : ℕ) : ℤ) - ((cn + dn * n : ℕ) : ℤ) =
        Int.ofNat ((cp + dp * n) - (cn + dn * n)) := by
      exact_mod_cast (Nat.cast_sub hle).symm
    rw [hnn]
    change 2 * ((cp + dp * n) - (cn + dn * n)) = Equiv.intEquivNat (Int.ofNat _)
    rfl
  · simp only [hle, ↓reduceIte]
    have hns : ((cp + dp * n : ℕ) : ℤ) - ((cn + dn * n : ℕ) : ℤ) =
        Int.negSucc ((cn + dn * n) - (cp + dp * n) - 1) := by
      rw [Int.negSucc_eq]; omega
    rw [hns]
    change 2 * ((cn + dn * n) - (cp + dp * n) - 1) + 1 = Equiv.intEquivNat (Int.negSucc _)
    rfl

/-- Helper: `n ↦ 2 ^ n` is primitive recursive. -/
private theorem primrec_two_pow_local : Primrec (fun n : ℕ => 2 ^ n) :=
  (Primrec.nat_rec₁ (1 : ℕ) (Primrec.nat_double.comp Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      change 2 * Nat.rec 1 (fun _ a => 2 * a) n = 2 ^ (n + 1)
      rw [ih, Nat.pow_succ, Nat.mul_comm]

/-- Helper: for any fixed `Q : QuadDiophSystem r s`, the initial-configuration map
`n ↦ (quadInitCfg Q n, quadTargetCfg Q)` is primitive recursive. -/
theorem primrec_quadInitPair {r s : ℕ} (Q : QuadDiophSystem r s) :
    Primrec (fun n : ℕ => (quadInitCfg Q n, quadTargetCfg Q)) := by
  have hcoord : ∀ k : Fin (3 * r + s), Primrec (fun n : ℕ => quadInitVec Q n k) := by
    intro k
    unfold quadInitVec
    by_cases hk : 3 * r ≤ k.val
    · simp only [hk, ↓reduceDIte]
      exact primrec_int_affine (Q.constTerm ⟨k.val - 3 * r, by omega⟩)
        (Q.paramCoeff ⟨k.val - 3 * r, by omega⟩)
    · simp only [hk, ↓reduceDIte]
      exact Primrec.const 0
  have hvec : Primrec (fun n : ℕ => quadInitVec Q n) := by
    have hof : Primrec (fun n : ℕ => List.Vector.ofFn fun k : Fin (3 * r + s) => quadInitVec Q n k) :=
      Primrec.vector_ofFn hcoord
    have heqv : Primrec (fun v : List.Vector ℤ (3 * r + s) =>
        (Equiv.vectorEquivFin ℤ (3 * r + s)) v) :=
      Primrec.of_equiv_symm (e := (Equiv.vectorEquivFin ℤ (3 * r + s)).symm)
    exact (heqv.comp hof).of_eq fun n => by
      funext k; simp [Equiv.vectorEquivFin]
  have hinit : Primrec (fun n : ℕ => quadInitCfg Q n) :=
    (Primrec.const (⟨0, by omega⟩ : Fin (4 * r + 1))).pair hvec
  exact hinit.pair (Primrec.const (quadTargetCfg Q))

/-- **Hilbert's Tenth Problem Undecidability for a Fixed Universal Polynomial
(`hilbert10_fixed_poly_undecidable`):**
There exist `m : ℕ` and a fixed integer polynomial `p : Poly (Fin 1 ⊕ Fin m)` such that
`fun n : ℕ => ∃ t : Fin m → ℕ, p (Sum.elim (fun _ => n) t) = 0` is undecidable. -/
theorem hilbert10_fixed_poly_undecidable :
    ∃ (m : ℕ) (p : Poly (Fin 1 ⊕ Fin m)),
      ¬ ComputablePred (fun n : ℕ => ∃ t : Fin m → ℕ, p (Sum.elim (fun _ => n) t) = 0) := by
  obtain ⟨U, hU⟩ := exists_universal_two_counter
  obtain ⟨β, p₀, hp₀⟩ := minsky2CM_halting_dioph U
  obtain ⟨m, p, hp⟩ := poly_fin_vars p₀
  refine ⟨m, p, fun hcomp => ?_⟩
  obtain ⟨d, hd⟩ := hcomp
  have hred : Computable (fun c : Code => 2 ^ encode c) :=
    (primrec_two_pow_local.comp Primrec.encode).to_comp
  have hhalt : ComputablePred (fun c : Code => (c.eval 0).Dom) := by
    classical
    refine ⟨inferInstance, (hd.comp hred).of_eq fun c => ?_⟩
    simp only [decide_eq_decide]
    have h1 : MinskyHaltsFrom U (mkCfg2 0 (2 ^ encode c) 0) ↔
        ∃ t : β → ℕ, p₀ (Sum.elim (fun _ => 2 ^ encode c) t) = 0 :=
      hp₀ (fun _ => 2 ^ encode c)
    rw [← hU c, h1, hp (2 ^ encode c)]
  exact ComputablePred.halting_problem 0 hhalt

/-- **Main Theorem (Blondin–Haase–Mazowiecki–Raskin 2021, `monogenic_reachability_undecidable`):**
There exist a positive dimension `d > 0`, state count `q`, and a finite monogenic affine `ℤ`-VASS
transition set `T : Finset (Transition d q)` whose reachability problem on
`Configuration d q × Configuration d q` is undecidable (`¬ ComputablePred`). -/
theorem monogenic_reachability_undecidable :
    ∃ (d q : ℕ) (T : Finset (Transition d q)),
      0 < d ∧ IsMonogenic T ∧
      ¬ ComputablePred (fun c : Configuration d q × Configuration d q =>
        Reachable T c.1 c.2) := by
  obtain ⟨U, hU⟩ := exists_universal_two_counter
  obtain ⟨r, s, Q, hd_pos, hmono, hQ⟩ := dioph_to_monogenicVASS (minsky2CM_halting_dioph U)
  refine ⟨3 * r + s, 4 * r + 1, quadVASS Q, hd_pos, hmono, fun hcomp => ?_⟩
  obtain ⟨d, hd⟩ := hcomp
  have hred : Computable (fun c : Code => (quadInitCfg Q (2 ^ encode c), quadTargetCfg Q)) :=
    ((primrec_quadInitPair Q).comp (primrec_two_pow_local.comp Primrec.encode)).to_comp
  have hhalt : ComputablePred (fun c : Code => (c.eval 0).Dom) := by
    classical
    refine ⟨inferInstance, (hd.comp hred).of_eq fun c => ?_⟩
    simp only [decide_eq_decide]
    rw [← hU c]
    exact (hQ (2 ^ encode c)).symm
  exact ComputablePred.halting_problem 0 hhalt

/-- **Consolidated BHMR '21 Master Theorem (`bhmr21_monogenic_affine_vass_undecidability_main`):**
Packages the nonnegative quadratic squaring matrix `sqMatrix`, the concrete `k = 3` witness,
the general `Dioph →` monogenic affine `ℤ`-VASS compiler, Jones–Matiyasevich `Minsky2CM`
arithmetization, fixed-polynomial Hilbert 10 undecidability, and monogenic affine `ℤ`-VASS
reachability undecidability. -/
theorem bhmr21_monogenic_affine_vass_undecidability_main :
    ((∀ i j, 0 ≤ sqMatrix i j) ∧
      (∀ k : ℕ, (sqMatrix ^ k).mulVec ![0, 0, 1] = ![(k : ℤ) ^ 2, (k : ℤ), 1]) ∧
      (sqMatrix ^ 3).mulVec ![0, 0, 1] = ![9, 3, 1]) ∧
    (∀ (r s : ℕ) (Q : QuadDiophSystem r s),
      IsMonogenic (quadVASS Q) ∧
      ∀ n : ℕ, Q.Solves n ↔ Reachable (quadVASS Q) (quadInitCfg Q n) (quadTargetCfg Q)) ∧
    (∀ M : Minsky2CM, Dioph {v : Fin 1 → ℕ | MinskyHaltsFrom M (mkCfg2 0 (v 0) 0)}) ∧
    (∃ (m : ℕ) (p : Poly (Fin 1 ⊕ Fin m)),
      ¬ ComputablePred (fun n : ℕ => ∃ t : Fin m → ℕ, p (Sum.elim (fun _ => n) t) = 0)) ∧
    (∃ (d q : ℕ) (T : Finset (Transition d q)),
      0 < d ∧ IsMonogenic T ∧
      ¬ ComputablePred (fun c : Configuration d q × Configuration d q =>
        Reachable T c.1 c.2)) :=
  ⟨⟨sqMatrix_nonneg, sqMatrix_pow_unit, sqMatrix_pow_3⟩,
   fun _ _ Q => ⟨quadVASS_isMonogenic Q, quadSystem_iff_reachable Q⟩,
   minsky2CM_halting_dioph,
   hilbert10_fixed_poly_undecidable,
   monogenic_reachability_undecidable⟩

end Undecidability

end PNP.BHMR21AffineIntVASSUndecidability

