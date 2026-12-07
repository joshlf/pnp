/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NonCommutativeFormulaAndABPCore
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Non-Commutative Formulas and Circuits with Division, Power Series, and Schur Complements

This module develops the foundational syntax, semantics, and block-matrix inversion algebra for
non-commutative arithmetic formulas and circuits equipped with multiplicative inversion gates
(Hrubeš–Wigderson, *ITCS* 2014 / *Theory of Computing* 11(14):357–393, 2015,
`doi:10.4086/toc.2015.v011a014`):

1. **Non-Commutative Formulas with Division (`NCDivFormula`):**
   - Inductive formulas over `{const, var, add, mul, inv}` with syntactic gate count `size`,
     inversion height `invHeight`, inversion gate count `invCount`, variable renaming `mapVars`,
     substitution `substFormula`, and embedding `ofNCFormula` from division-free `NCFormula`.
   - Universal `R`-algebra relational semantics `EvalInAlg` (deterministic across all rings `S`
     with `[Algebra R S]`, functorial under `R`-algebra homomorphisms) and decidable matrix
     evaluation `evalMatrix?` over `Matrix (Fin d) (Fin d) F`.
2. **Non-Commutative DAG Circuits with Division (`NCDivGate`, `NCDivCircuit`, `MultiOutNCDivCircuit`):**
   - Straight-line acyclic circuits with wire validation `WellFormed`, `size`, `invHeight`,
     compositional wire semantics `EvalWiresInAlg`, and linear-size formula compilation `toCircuit`.
3. **Computable Truncated Formal Non-Commutative Power Series (`TruncNCSeries`):**
   - Computable degree-`≤ D` truncated non-commutative power series ring `TruncNCSeries R n D`
     with explicit geometric-series inversion `invTruncWith` / `invTrunc?`, truncation homomorphisms
     `truncCast`, word-path nilpotent evaluation homomorphisms `evalNilpotentTrunc`, and exact
     compatibility with matrix evaluations on `D`-nilpotent tuples.
4. **Non-Commutative `2 × 2` Block Matrix Schur-Complement Inversion:**
   - Proves the exact two-sided inverse identity (`fromBlocks_mul_schurInvBlock`,
     `schurInvBlock_mul_fromBlocks`) and invertible shear equivalence (`fromBlocks_shear_equiv`)
     for `Matrix.fromBlocks A B C D` over an arbitrary non-commutative `[Ring R]`, together with
     `Fin (m₁ + m₂)` transport (`reindexSchurInv`) and upper-triangular specializations.
-/

namespace PNP.NonCommDivisionCircuitsCore

open scoped BigOperators Matrix
open PNP.NonCommutativeFormulaAndABP

/-! ## Section 1: Non-Commutative Formulas with Inversion (`NCDivFormula`) -/

/-- Non-commutative arithmetic formulas with inversion gates over coefficient type `R` in `n`
non-commuting indeterminates. -/
inductive NCDivFormula (R : Type*) (n : Nat) : Type _ where
  -- Scalar constant leaf `c`.
  | const (c : R) : NCDivFormula R n
  -- Input variable leaf `x_i`.
  | var (i : Fin n) : NCDivFormula R n
  -- Addition gate `f + g`.
  | add (f g : NCDivFormula R n) : NCDivFormula R n
  -- Non-commutative multiplication gate `f * g`.
  | mul (f g : NCDivFormula R n) : NCDivFormula R n
  -- Multiplicative inversion gate `f⁻¹`.
  | inv (f : NCDivFormula R n) : NCDivFormula R n
  deriving DecidableEq, Repr

namespace NCDivFormula

/-- Constant zero formula. -/
def zero {R : Type*} [Zero R] {n : Nat} : NCDivFormula R n := const 0

/-- Constant one formula. -/
def one {R : Type*} [One R] {n : Nat} : NCDivFormula R n := const 1

/-- Derived negation formula `(-1) * f`. -/
def neg {R : Type*} [One R] [Neg R] {n : Nat} (f : NCDivFormula R n) : NCDivFormula R n :=
  mul (const (-1)) f

/-- Derived subtraction formula `f + (-1) * g`. -/
def sub {R : Type*} [One R] [Neg R] {n : Nat} (f g : NCDivFormula R n) : NCDivFormula R n :=
  add f (neg g)

/-- Scalar multiplication helper `c * f`. -/
def smul {R : Type*} {n : Nat} (c : R) (f : NCDivFormula R n) : NCDivFormula R n :=
  mul (const c) f

/-- Syntactic gate count (`size`) of an `NCDivFormula`. -/
def size {R : Type*} {n : Nat} : NCDivFormula R n → Nat
  | const _ => 1
  | var _ => 1
  | add f g => f.size + g.size + 1
  | mul f g => f.size + g.size + 1
  | inv f => f.size + 1

/-- Every `NCDivFormula` has strictly positive syntactic `size`. -/
lemma size_pos {R : Type*} {n : Nat} (φ : NCDivFormula R n) : 0 < φ.size := by
  cases φ <;> simp [size]

/-- Maximum nesting depth of `.inv` gates (`invHeight`) along any root-to-leaf path. -/
def invHeight {R : Type*} {n : Nat} : NCDivFormula R n → Nat
  | const _ => 0
  | var _ => 0
  | add f g => max f.invHeight g.invHeight
  | mul f g => max f.invHeight g.invHeight
  | inv f => f.invHeight + 1

/-- Total number of `.inv` gates (`invCount`) in an `NCDivFormula`. -/
def invCount {R : Type*} {n : Nat} : NCDivFormula R n → Nat
  | const _ => 0
  | var _ => 0
  | add f g => f.invCount + g.invCount
  | mul f g => f.invCount + g.invCount
  | inv f => f.invCount + 1

/-- Boolean check whether a formula is division-free (`invHeight = 0`). -/
def isDivFree {R : Type*} {n : Nat} (φ : NCDivFormula R n) : Bool :=
  decide (φ.invHeight = 0)

/-- `invHeight` never exceeds `size`. -/
lemma invHeight_le_size {R : Type*} {n : Nat} (φ : NCDivFormula R n) : φ.invHeight ≤ φ.size := by
  induction φ with
  | const _ | var _ => simp [invHeight, size]
  | add f g ihf ihg | mul f g ihf ihg => simp [invHeight, size]; omega
  | inv f ih => simp [invHeight, size]; omega

/-- `invHeight = 0` iff `invCount = 0`. -/
theorem invHeight_eq_zero_iff_invCount_eq_zero {R : Type*} {n : Nat} (φ : NCDivFormula R n) :
    φ.invHeight = 0 ↔ φ.invCount = 0 := by
  induction φ with
  | const _ | var _ => simp [invHeight, invCount]
  | add f g ihf ihg | mul f g ihf ihg =>
    simp [invHeight, invCount, ihf, ihg]
  | inv f _ => simp [invHeight, invCount]

/-- Rename variables along `σ : Fin n → Fin m`. -/
def mapVars {R : Type*} {n m : Nat} (σ : Fin n → Fin m) : NCDivFormula R n → NCDivFormula R m
  | const c => const c
  | var i => var (σ i)
  | add f g => add (f.mapVars σ) (g.mapVars σ)
  | mul f g => mul (f.mapVars σ) (g.mapVars σ)
  | inv f => inv (f.mapVars σ)

/-- Variable renaming preserves `size`. -/
@[simp]
lemma size_mapVars {R : Type*} {n m : Nat} (σ : Fin n → Fin m) (φ : NCDivFormula R n) :
    (φ.mapVars σ).size = φ.size := by
  induction φ with
  | const _ | var _ => rfl
  | add _ _ ihf ihg | mul _ _ ihf ihg => simp [mapVars, size, ihf, ihg]
  | inv _ ih => simp [mapVars, size, ih]

/-- Variable renaming preserves `invHeight`. -/
@[simp]
lemma invHeight_mapVars {R : Type*} {n m : Nat} (σ : Fin n → Fin m) (φ : NCDivFormula R n) :
    (φ.mapVars σ).invHeight = φ.invHeight := by
  induction φ with
  | const _ | var _ => rfl
  | add _ _ ihf ihg | mul _ _ ihf ihg => simp [mapVars, invHeight, ihf, ihg]
  | inv _ ih => simp [mapVars, invHeight, ih]

/-- Substitute formula assignment `σ : Fin n → NCDivFormula R m` for input variables. -/
def substFormula {R : Type*} {n m : Nat} (σ : Fin n → NCDivFormula R m) :
    NCDivFormula R n → NCDivFormula R m
  | const c => const c
  | var i => σ i
  | add f g => add (substFormula σ f) (substFormula σ g)
  | mul f g => mul (substFormula σ f) (substFormula σ g)
  | inv f => inv (substFormula σ f)

/-- Syntactic size bound for `substFormula`. -/
theorem size_substFormula_le {R : Type*} {n m : Nat} (σ : Fin n → NCDivFormula R m) (B : Nat)
    (hB : ∀ i : Fin n, (σ i).size ≤ B) (hBpos : 1 ≤ B) (φ : NCDivFormula R n) :
    (substFormula σ φ).size ≤ B * φ.size := by
  induction φ with
  | const _ => simpa [substFormula, size] using hBpos
  | var i => simpa [substFormula, size] using hB i
  | add f g ihf ihg | mul f g ihf ihg =>
    simp only [substFormula, size]
    calc
      (substFormula σ f).size + (substFormula σ g).size + 1 ≤
          B * f.size + B * g.size + B := by omega
      _ = B * (f.size + g.size + 1) := by ring
  | inv f ih =>
    simp only [substFormula, size]
    calc
      (substFormula σ f).size + 1 ≤ B * f.size + B := by omega
      _ = B * (f.size + 1) := by ring

/-- Inversion height bound for `substFormula`. -/
theorem invHeight_substFormula_le {R : Type*} {n m : Nat} (σ : Fin n → NCDivFormula R m)
    (H : Nat) (hH : ∀ i : Fin n, (σ i).invHeight ≤ H) (φ : NCDivFormula R n) :
    (substFormula σ φ).invHeight ≤ H + φ.invHeight := by
  induction φ with
  | const _ => simp [substFormula, invHeight]
  | var i => simpa [substFormula, invHeight] using hH i
  | add f g ihf ihg | mul f g ihf ihg =>
    simp only [substFormula, invHeight]
    omega
  | inv f ih =>
    simp only [substFormula, invHeight]
    omega

/-- Embed a division-free `NCFormula R n` into `NCDivFormula R n`. -/
def ofNCFormula {R : Type*} [One R] [Neg R] {n : Nat} : NCFormula R n → NCDivFormula R n
  | .const c => const c
  | .var i => var i
  | .add f g => add (ofNCFormula f) (ofNCFormula g)
  | .neg f => neg (ofNCFormula f)
  | .mul f g => mul (ofNCFormula f) (ofNCFormula g)

/-- `ofNCFormula` always produces an inversion-free formula (`invHeight = 0`). -/
@[simp]
lemma invHeight_ofNCFormula {R : Type*} [One R] [Neg R] {n : Nat} (F : NCFormula R n) :
    (ofNCFormula F).invHeight = 0 := by
  induction F with
  | const _ | var _ => rfl
  | add _ _ ihf ihg | mul _ _ ihf ihg => simp [ofNCFormula, invHeight, ihf, ihg]
  | neg _ ih => simp [ofNCFormula, neg, invHeight, ih]

/-- `ofNCFormula` has linear size overhead `≤ 3 * F.size`. -/
lemma size_ofNCFormula_le {R : Type*} [One R] [Neg R] {n : Nat} (F : NCFormula R n) :
    (ofNCFormula F).size ≤ 3 * F.size := by
  induction F with
  | const _ | var _ => simp [ofNCFormula, size, NCFormula.size]
  | add f g ihf ihg | mul f g ihf ihg =>
    simp only [ofNCFormula, size, NCFormula.size]
    omega
  | neg f ih =>
    simp only [ofNCFormula, neg, size, NCFormula.size]
    omega

/-- Extract an `NCFormula R n` from an `NCDivFormula R n` (mapping `.inv` to `0` if present). -/
def toNCFormula {R : Type*} [Zero R] {n : Nat} : NCDivFormula R n → NCFormula R n
  | const c => .const c
  | var i => .var i
  | add f g => .add f.toNCFormula g.toNCFormula
  | mul f g => .mul f.toNCFormula g.toNCFormula
  | inv _ => .const 0

/-- `toNCFormula` has size equal to `φ.size` whenever `φ` is division-free. -/
lemma size_toNCFormula_of_divFree {R : Type*} [Zero R] {n : Nat} {φ : NCDivFormula R n}
    (h : φ.invHeight = 0) : φ.toNCFormula.size = φ.size := by
  induction φ with
  | const _ | var _ => rfl
  | add f g ihf ihg | mul f g ihf ihg =>
    simp only [invHeight, Nat.max_eq_zero_iff] at h
    simp [toNCFormula, NCFormula.size, size, ihf h.1, ihg h.2]
  | inv _ _ => simp [invHeight] at h

/-- Universal `R`-algebra relational semantics `EvalInAlg φ x val` asserting that `φ` evaluates
without undefined inversions at `x : Fin n → S` to `val : S`. Every `.inv f` requires `f` to
evaluate to an element possessing an exact two-sided inverse in `S`. -/
inductive EvalInAlg {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat} :
    NCDivFormula R n → (Fin n → S) → S → Prop where
  | const (c : R) (x : Fin n → S) : EvalInAlg (const c) x (algebraMap R S c)
  | var (i : Fin n) (x : Fin n → S) : EvalInAlg (var i) x (x i)
  | add {f g : NCDivFormula R n} {x : Fin n → S} {a b : S} :
      EvalInAlg f x a → EvalInAlg g x b → EvalInAlg (add f g) x (a + b)
  | mul {f g : NCDivFormula R n} {x : Fin n → S} {a b : S} :
      EvalInAlg f x a → EvalInAlg g x b → EvalInAlg (mul f g) x (a * b)
  | inv {f : NCDivFormula R n} {x : Fin n → S} {a v : S} :
      EvalInAlg f x a → a * v = 1 → v * a = 1 → EvalInAlg (inv f) x v

/-- Domain predicate: `φ` has a valid defined evaluation at `x : Fin n → S`. -/
def DefinedAtAlg {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    (φ : NCDivFormula R n) (x : Fin n → S) : Prop :=
  ∃ v : S, EvalInAlg φ x v

/-- `EvalInAlg` is deterministic: any two outputs for `(φ, x)` are equal. -/
theorem EvalInAlg.unique {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    {φ : NCDivFormula R n} {x : Fin n → S} {v₁ v₂ : S}
    (h₁ : EvalInAlg φ x v₁) (h₂ : EvalInAlg φ x v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | const c x =>
    cases h₂
    rfl
  | var i x =>
    cases h₂
    rfl
  | add _ _ ihf ihg =>
    cases h₂ with
    | add hf₂ hg₂ => rw [ihf hf₂, ihg hg₂]
  | mul _ _ ihf ihg =>
    cases h₂ with
    | mul hf₂ hg₂ => rw [ihf hf₂, ihg hg₂]
  | @inv f x a v₁ hf₁ ha₁ hv₁ ih =>
    cases h₂ with
    | @inv _ _ a₂ _ hf₂ ha₂ hv₂ =>
      have ha : a = a₂ := ih hf₂
      subst ha
      calc
        v₁ = v₁ * 1 := (mul_one v₁).symm
        _ = v₁ * (a * v₂) := by rw [ha₂]
        _ = (v₁ * a) * v₂ := (mul_assoc _ _ _).symm
        _ = 1 * v₂ := by rw [hv₁]
        _ = v₂ := one_mul v₂

/-- `EvalInAlg` for `neg f` evaluates to `-a`. -/
lemma evalInAlg_neg {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    {f : NCDivFormula R n} {x : Fin n → S} {a : S} (h : EvalInAlg f x a) :
    EvalInAlg (neg f) x (-a) := by
  have h1 : EvalInAlg (const (-1 : R)) x (algebraMap R S (-1)) := EvalInAlg.const (-1) x
  have hm := EvalInAlg.mul h1 h
  simpa [neg, map_neg, map_one, neg_one_mul] using hm

/-- `EvalInAlg` for `sub f g` evaluates to `a - b`. -/
lemma evalInAlg_sub {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    {f g : NCDivFormula R n} {x : Fin n → S} {a b : S}
    (hf : EvalInAlg f x a) (hg : EvalInAlg g x b) :
    EvalInAlg (sub f g) x (a - b) := by
  have hadd := EvalInAlg.add hf (evalInAlg_neg hg)
  simpa [sub, sub_eq_add_neg] using hadd

/-- `EvalInAlg` is preserved by every `R`-algebra homomorphism `ψ : S →ₐ[R] T`. -/
theorem EvalInAlg.map_algHom {R S T : Type*} [CommRing R] [Ring S] [Algebra R S]
    [Ring T] [Algebra R T] {n : Nat} (ψ : S →ₐ[R] T) {φ : NCDivFormula R n}
    {x : Fin n → S} {v : S} (h : EvalInAlg φ x v) :
    EvalInAlg φ (fun i => ψ (x i)) (ψ v) := by
  induction h with
  | const c _ =>
    rw [AlgHom.commutes]
    exact EvalInAlg.const c _
  | var i _ => exact EvalInAlg.var i _
  | add _ _ ihf ihg =>
    rw [map_add]
    exact EvalInAlg.add ihf ihg
  | mul _ _ ihf ihg =>
    rw [map_mul]
    exact EvalInAlg.mul ihf ihg
  | inv _ ha hv ih =>
    exact EvalInAlg.inv ih (by rw [← map_mul, ha, map_one]) (by rw [← map_mul, hv, map_one])

/-- Compatibility of `EvalInAlg` with `mapVars`. -/
theorem EvalInAlg.mapVars_iff {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n m : Nat}
    (σ : Fin n → Fin m) (φ : NCDivFormula R n) (x : Fin m → S) (v : S) :
    EvalInAlg (φ.mapVars σ) x v ↔ EvalInAlg φ (fun i => x (σ i)) v := by
  constructor
  · intro h
    induction φ generalizing v with
    | const c =>
      cases h
      exact EvalInAlg.const c _
    | var i =>
      cases h
      exact EvalInAlg.var i _
    | add f g ihf ihg =>
      cases h with
      | add hf hg => exact EvalInAlg.add (ihf _ hf) (ihg _ hg)
    | mul f g ihf ihg =>
      cases h with
      | mul hf hg => exact EvalInAlg.mul (ihf _ hf) (ihg _ hg)
    | inv f ih =>
      cases h with
      | inv hf ha hv => exact EvalInAlg.inv (ih _ hf) ha hv
  · intro h
    induction φ generalizing v with
    | const c =>
      cases h
      exact EvalInAlg.const c _
    | var i =>
      cases h
      exact EvalInAlg.var (σ i) _
    | add f g ihf ihg =>
      cases h with
      | add hf hg => exact EvalInAlg.add (ihf _ hf) (ihg _ hg)
    | mul f g ihf ihg =>
      cases h with
      | mul hf hg => exact EvalInAlg.mul (ihf _ hf) (ihg _ hg)
    | inv f ih =>
      cases h with
      | inv hf ha hv => exact EvalInAlg.inv (ih _ hf) ha hv

/-- Compatibility of `EvalInAlg` with `substFormula`: if every substituted variable formula
evaluates to `y i`, then `substFormula σ φ` evaluates to `v` iff `φ` evaluates to `v` at `y`. -/
theorem evalInAlg_substFormula {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n m : Nat}
    {σ : Fin n → NCDivFormula R m} {x : Fin m → S} {y : Fin n → S}
    (hσ : ∀ i : Fin n, EvalInAlg (σ i) x (y i)) {φ : NCDivFormula R n} {v : S} :
    EvalInAlg (substFormula σ φ) x v ↔ EvalInAlg φ y v := by
  constructor
  · intro h
    induction φ generalizing v with
    | const c =>
      cases h
      exact EvalInAlg.const c _
    | var i =>
      have heq := EvalInAlg.unique h (hσ i)
      subst heq
      exact EvalInAlg.var i _
    | add f g ihf ihg =>
      cases h with
      | add hf hg => exact EvalInAlg.add (ihf hf) (ihg hg)
    | mul f g ihf ihg =>
      cases h with
      | mul hf hg => exact EvalInAlg.mul (ihf hf) (ihg hg)
    | inv f ih =>
      cases h with
      | inv hf ha hv => exact EvalInAlg.inv (ih hf) ha hv
  · intro h
    induction φ generalizing v with
    | const c =>
      cases h
      exact EvalInAlg.const c _
    | var i =>
      cases h
      exact hσ i
    | add f g ihf ihg =>
      cases h with
      | add hf hg => exact EvalInAlg.add (ihf hf) (ihg hg)
    | mul f g ihf ihg =>
      cases h with
      | mul hf hg => exact EvalInAlg.mul (ihf hf) (ihg hg)
    | inv f ih =>
      cases h with
      | inv hf ha hv => exact EvalInAlg.inv (ih hf) ha hv

/-- Every division-free formula `F : NCFormula R n` evaluates via `ofNCFormula` in every
`R`-algebra `S` unconditionally to `evalNCPolyAlg x F.evalFormal`. -/
theorem evalInAlg_ofNCFormula {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    (F : NCFormula R n) (x : Fin n → S) :
    EvalInAlg (ofNCFormula F) x (evalNCPolyAlg x F.evalFormal) := by
  induction F with
  | const c =>
    simp only [NCDivFormula.ofNCFormula, NCFormula.evalFormal, evalNCPolyAlg_ncC]
    exact EvalInAlg.const c x
  | var i =>
    simp only [NCDivFormula.ofNCFormula, NCFormula.evalFormal, evalNCPolyAlg_ncX]
    exact EvalInAlg.var i x
  | add f g ihf ihg =>
    simp only [NCDivFormula.ofNCFormula, NCFormula.evalFormal, map_add]
    exact EvalInAlg.add ihf ihg
  | neg f ih =>
    simp only [NCDivFormula.ofNCFormula, NCFormula.evalFormal, map_neg]
    exact evalInAlg_neg ih
  | mul f g ihf ihg =>
    simp only [NCDivFormula.ofNCFormula, NCFormula.evalFormal, map_mul]
    exact EvalInAlg.mul ihf ihg

/-- Over `S = R`, `EvalInAlg (ofNCFormula F) x (F.evalPoint x)` holds unconditionally. -/
theorem evalInAlg_ofNCFormula_point {R : Type*} [CommRing R] {n : Nat}
    (F : NCFormula R n) (x : Fin n → R) :
    EvalInAlg (ofNCFormula F) x (F.evalPoint x) := by
  rw [← NCFormula.evalNCPolyAlg_evalFormal F x]
  exact evalInAlg_ofNCFormula F x

/-- Any division-free `NCDivFormula` evaluates unconditionally via `toNCFormula.evalFormal`. -/
theorem EvalInAlg.of_invHeight_zero {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    {φ : NCDivFormula R n} (h : φ.invHeight = 0) (x : Fin n → S) :
    EvalInAlg φ x (evalNCPolyAlg x φ.toNCFormula.evalFormal) := by
  induction φ with
  | const c =>
    simp only [toNCFormula, NCFormula.evalFormal, evalNCPolyAlg_ncC]
    exact EvalInAlg.const c x
  | var i =>
    simp only [toNCFormula, NCFormula.evalFormal, evalNCPolyAlg_ncX]
    exact EvalInAlg.var i x
  | add f g ihf ihg =>
    simp only [invHeight, Nat.max_eq_zero_iff] at h
    simp only [toNCFormula, NCFormula.evalFormal, map_add]
    exact EvalInAlg.add (ihf h.1) (ihg h.2)
  | mul f g ihf ihg =>
    simp only [invHeight, Nat.max_eq_zero_iff] at h
    simp only [toNCFormula, NCFormula.evalFormal, map_mul]
    exact EvalInAlg.mul (ihf h.1) (ihg h.2)
  | inv _ _ => simp [invHeight] at h

/-- Matrix-tuple evaluation `evalMatrix?` over `Matrix (Fin d) (Fin d) F`, returning `none`
whenever any `.inv` subformula evaluates to a singular matrix. -/
noncomputable def evalMatrix? {F : Type*} [Field F] [DecidableEq F] {n d : Nat} :
    NCDivFormula F n → (Fin n → Matrix (Fin d) (Fin d) F) → Option (Matrix (Fin d) (Fin d) F)
  | const c, _ => some (c • (1 : Matrix (Fin d) (Fin d) F))
  | var i, M => some (M i)
  | add f g, M => do
    let a ← evalMatrix? f M
    let b ← evalMatrix? g M
    some (a + b)
  | mul f g, M => do
    let a ← evalMatrix? f M
    let b ← evalMatrix? g M
    some (a * b)
  | inv f, M => do
    let a ← evalMatrix? f M
    if a.det = 0 then none else some (a⁻¹)

/-- Exact equivalence between `evalMatrix?` returning `some A` and `EvalInAlg` over
`Matrix (Fin d) (Fin d) F`. -/
theorem evalMatrix?_eq_some_iff {F : Type*} [Field F] [DecidableEq F] {n d : Nat}
    (φ : NCDivFormula F n) (M : Fin n → Matrix (Fin d) (Fin d) F)
    (A : Matrix (Fin d) (Fin d) F) :
    evalMatrix? φ M = some A ↔ EvalInAlg φ M A := by
  induction φ generalizing A with
  | const c =>
    simp only [evalMatrix?, Option.some.injEq]
    constructor
    · rintro rfl
      simpa [Algebra.algebraMap_eq_smul_one] using EvalInAlg.const c M
    · intro h
      cases h
      simp [Algebra.algebraMap_eq_smul_one]
  | var i =>
    simp only [evalMatrix?, Option.some.injEq]
    constructor
    · rintro rfl
      exact EvalInAlg.var i M
    · intro h
      cases h
      rfl
  | add f g ihf ihg =>
    simp only [evalMatrix?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact EvalInAlg.add ((ihf a).mp ha) ((ihg b).mp hb)
    · intro h
      cases h with
      | add hf hg => exact ⟨_, (ihf _).mpr hf, _, (ihg _).mpr hg, rfl⟩
  | mul f g ihf ihg =>
    simp only [evalMatrix?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact EvalInAlg.mul ((ihf a).mp ha) ((ihg b).mp hb)
    · intro h
      cases h with
      | mul hf hg => exact ⟨_, (ihf _).mpr hf, _, (ihg _).mpr hg, rfl⟩
  | inv f ih =>
    simp only [evalMatrix?, Option.bind_eq_bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨a, ha, hres⟩
      split_ifs at hres with hdet
      cases hres
      have hunit : IsUnit a.det := Ne.isUnit hdet
      exact EvalInAlg.inv ((ih a).mp ha) (Matrix.mul_nonsing_inv a hunit)
        (Matrix.nonsing_inv_mul a hunit)
    · intro h
      cases h with
      | @inv _ _ a _ hf ha hv =>
        refine ⟨a, (ih a).mpr hf, ?_⟩
        have hunit : IsUnit a := ⟨⟨a, A, ha, hv⟩, rfl⟩
        have hdet : a.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det a).mp hunit).ne_zero
        simp only [hdet, ↓reduceIte]
        have hinv_eq : A = a⁻¹ := by
          calc
            A = 1 * A := (one_mul A).symm
            _ = (a⁻¹ * a) * A := by rw [Matrix.nonsing_inv_mul a ((Matrix.isUnit_iff_isUnit_det a).mp hunit)]
            _ = a⁻¹ * (a * A) := Matrix.mul_assoc _ _ _
            _ = a⁻¹ * 1 := by rw [ha]
            _ = a⁻¹ := Matrix.mul_one _
        exact congrArg some hinv_eq.symm

end NCDivFormula

/-! ## Section 2: Non-Commutative DAG Circuits with Division (`NCDivCircuit`) -/

/-- Single gate in a non-commutative arithmetic DAG circuit with inversion over `R` in `n`
variables `Fin n`. Wire indices reference strictly earlier gates. -/
inductive NCDivGate (R : Type*) (n : Nat) : Type _ where
  -- Scalar constant gate.
  | const (c : R)
  -- Input variable gate `x_i`.
  | var (i : Fin n)
  -- Addition gate `w_u + w_v`.
  | add (u v : Nat)
  -- Non-commutative multiplication gate `w_u * w_v`.
  | mul (u v : Nat)
  -- Multiplicative inversion gate `w_u⁻¹`.
  | inv (u : Nat)
  deriving DecidableEq, Repr

namespace NCDivGate

/-- Local acyclicity check ensuring all referenced wires are strictly below `idx`. -/
def valid {R : Type*} {n : Nat} (idx : Nat) : NCDivGate R n → Bool
  | .const _ => true
  | .var _ => true
  | .add u v => decide (u < idx) && decide (v < idx)
  | .mul u v => decide (u < idx) && decide (v < idx)
  | .inv u => decide (u < idx)

/-- Inversion-height step given prior gate inversion heights `hs`. -/
def invHeightStep {R : Type*} {n : Nat} (hs : List Nat) : NCDivGate R n → Nat
  | .const _ => 0
  | .var _ => 0
  | .add u v => max (hs.getD u 0) (hs.getD v 0)
  | .mul u v => max (hs.getD u 0) (hs.getD v 0)
  | .inv u => hs.getD u 0 + 1

/-- Boolean check whether a gate is not an `.inv` gate. -/
def isDivFree {R : Type*} {n : Nat} : NCDivGate R n → Bool
  | .inv _ => false
  | _ => true

/-- Single-step relational evaluation in any `R`-algebra `S` against wire prefix `vals`. -/
def EvalStep {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    (x : Fin n → S) (vals : List S) (out : S) : NCDivGate R n → Prop
  | .const c => out = algebraMap R S c
  | .var i => out = x i
  | .add u v => out = vals.getD u 0 + vals.getD v 0
  | .mul u v => out = vals.getD u 0 * vals.getD v 0
  | .inv u => vals.getD u 0 * out = 1 ∧ out * vals.getD u 0 = 1

/-- `EvalStep` uniquely determines `out`. -/
lemma EvalStep.unique {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    {x : Fin n → S} {vals : List S} {g : NCDivGate R n} {o₁ o₂ : S}
    (h₁ : EvalStep x vals o₁ g) (h₂ : EvalStep x vals o₂ g) : o₁ = o₂ := by
  cases g with
  | const _ | var _ | add _ _ | mul _ _ =>
    exact h₁.trans h₂.symm
  | inv u =>
    rcases h₁ with ⟨hl₁, hr₁⟩
    rcases h₂ with ⟨hl₂, _⟩
    calc
      o₁ = o₁ * 1 := (mul_one _).symm
      _ = o₁ * (vals.getD u 0 * o₂) := by rw [hl₂]
      _ = (o₁ * vals.getD u 0) * o₂ := (mul_assoc _ _ _).symm
      _ = 1 * o₂ := by rw [hr₁]
      _ = o₂ := one_mul _

/-- `EvalStep` is preserved by any `R`-algebra homomorphism `ψ : S →ₐ[R] T`. -/
lemma EvalStep.map_algHom {R S T : Type*} [CommRing R] [Ring S] [Algebra R S]
    [Ring T] [Algebra R T] {n : Nat} (ψ : S →ₐ[R] T) {x : Fin n → S}
    {vals : List S} {out : S} {g : NCDivGate R n} (h : EvalStep x vals out g) :
    EvalStep (fun i => ψ (x i)) (vals.map ψ) (ψ out) g := by
  cases g with
  | const c => simp [EvalStep] at h ⊢; rw [h, AlgHom.commutes]
  | var i => simp [EvalStep] at h ⊢; rw [h]
  | add u v =>
    simp only [EvalStep, List.getD_eq_getElem?_getD] at h ⊢
    have hget : ∀ k : Nat, ((vals.map ψ)[k]?).getD 0 = ψ (vals[k]?.getD 0) := by
      intro k
      rw [List.getElem?_map]
      cases vals[k]? <;> simp
    rw [h, map_add, hget u, hget v]
  | mul u v =>
    simp only [EvalStep, List.getD_eq_getElem?_getD] at h ⊢
    have hget : ∀ k : Nat, ((vals.map ψ)[k]?).getD 0 = ψ (vals[k]?.getD 0) := by
      intro k
      rw [List.getElem?_map]
      cases vals[k]? <;> simp
    rw [h, map_mul, hget u, hget v]
  | inv u =>
    simp only [EvalStep, List.getD_eq_getElem?_getD] at h ⊢
    have hget : (Option.map (⇑ψ) vals[u]?).getD 0 = ψ (vals[u]?.getD 0) := by
      cases vals[u]? <;> simp
    rw [List.getElem?_map, hget]
    exact ⟨by rw [← map_mul, h.1, map_one], by rw [← map_mul, h.2, map_one]⟩

end NCDivGate

/-- Sequential acyclicity check on a gate list starting at wire index `idx`. -/
def gatesValidFrom {R : Type*} {n : Nat} : Nat → List (NCDivGate R n) → Bool
  | _, [] => true
  | idx, g :: gs => g.valid idx && gatesValidFrom (idx + 1) gs

/-- Splitting `gatesValidFrom` across list concatenation. -/
theorem gatesValidFrom_append {R : Type*} {n : Nat} :
    ∀ (gs₁ gs₂ : List (NCDivGate R n)) (idx : Nat),
      gatesValidFrom idx (gs₁ ++ gs₂) =
        (gatesValidFrom idx gs₁ && gatesValidFrom (idx + gs₁.length) gs₂)
  | [], gs₂, idx => by simp [gatesValidFrom]
  | g :: gs₁, gs₂, idx => by
    simp only [List.cons_append, gatesValidFrom, gatesValidFrom_append gs₁ gs₂ (idx + 1),
      List.length_cons, Bool.and_assoc]
    rw [show idx + 1 + gs₁.length = idx + (gs₁.length + 1) by omega]

/-- Individual gate validity inside a valid gate list. -/
theorem gatesValidFrom_getElem {R : Type*} {n : Nat} :
    ∀ {gs : List (NCDivGate R n)} {idx k : Nat},
      gatesValidFrom idx gs = true → (hk : k < gs.length) →
      (gs[k]'hk).valid (idx + k) = true
  | [], _, k, _, hk => by simp at hk
  | g :: gs, idx, 0, hv, _ => by
    simp only [gatesValidFrom, Bool.and_eq_true] at hv
    simpa using hv.1
  | g :: gs, idx, k + 1, hv, hk => by
    simp only [gatesValidFrom, Bool.and_eq_true] at hv
    have hk' : k < gs.length := Nat.lt_of_succ_lt_succ hk
    have ih := gatesValidFrom_getElem hv.2 hk'
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

/-- Sequential wire inversion heights across a gate list. -/
def invHeightWires {R : Type*} {n : Nat} (gs : List (NCDivGate R n)) : List Nat :=
  gs.foldl (fun hs g => hs ++ [g.invHeightStep hs]) []

private lemma foldl_snoc_len {α β : Type*} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β),
      (gs.foldl (fun vs g => vs ++ [step vs g]) acc).length = acc.length + gs.length
  | [], acc => by simp
  | g :: gs, acc => by
    simp only [List.foldl_cons, foldl_snoc_len step gs (acc ++ [step acc g]),
      List.length_append, List.length_cons, List.length_nil]
    omega

/-- `invHeightWires` produces one inversion height per gate. -/
@[simp]
lemma invHeightWires_length {R : Type*} {n : Nat} (gs : List (NCDivGate R n)) :
    (invHeightWires gs).length = gs.length := by
  simpa [invHeightWires] using foldl_snoc_len NCDivGate.invHeightStep gs []

/-- Single-output non-commutative arithmetic DAG circuit with inversion. -/
structure NCDivCircuit (R : Type*) (n : Nat) : Type _ where
  -- Topologically ordered list of circuit gates.
  gates : List (NCDivGate R n)
  -- Index of the designated output wire.
  out : Nat
  deriving DecidableEq, Repr

/-- Number of gates in `C : NCDivCircuit R n`. -/
def NCDivCircuit.numGates {R : Type*} {n : Nat} (C : NCDivCircuit R n) : Nat :=
  C.gates.length

/-- Positive syntactic size `C.gates.length + 1` of `C : NCDivCircuit R n`. -/
def NCDivCircuit.size {R : Type*} {n : Nat} (C : NCDivCircuit R n) : Nat :=
  C.gates.length + 1

/-- Acyclicity and output-bounds well-formedness check for `NCDivCircuit`. -/
def NCDivCircuit.WellFormed {R : Type*} {n : Nat} (C : NCDivCircuit R n) : Bool :=
  gatesValidFrom 0 C.gates && decide (C.out < C.gates.length)

/-- Inversion height of the designated output wire of `C`. -/
def NCDivCircuit.invHeight {R : Type*} {n : Nat} (C : NCDivCircuit R n) : Nat :=
  (invHeightWires C.gates).getD C.out 0

/-- Maximum inversion height across all gates of `C`. -/
def NCDivCircuit.maxInvHeight {R : Type*} {n : Nat} (C : NCDivCircuit R n) : Nat :=
  (invHeightWires C.gates).foldl max 0

/-- Boolean check whether every gate in `C` is division-free. -/
def NCDivCircuit.isDivFree {R : Type*} {n : Nat} (C : NCDivCircuit R n) : Bool :=
  C.gates.all NCDivGate.isDivFree

/-- Multi-output non-commutative arithmetic DAG circuit with inversion (`m` outputs). -/
structure MultiOutNCDivCircuit (R : Type*) (n m : Nat) : Type _ where
  -- Topologically ordered list of circuit gates.
  gates : List (NCDivGate R n)
  -- Output wire indices for each of the `m` outputs.
  outputs : Fin m → Nat

/-- Gate count (`numGates`) of a multi-output circuit. -/
def MultiOutNCDivCircuit.numGates {R : Type*} {n m : Nat} (C : MultiOutNCDivCircuit R n m) : Nat :=
  C.gates.length

/-- Positive syntactic size `C.gates.length + 1` of a multi-output circuit. -/
def MultiOutNCDivCircuit.size {R : Type*} {n m : Nat} (C : MultiOutNCDivCircuit R n m) : Nat :=
  C.gates.length + 1

/-- Well-formedness check ensuring valid gates and in-bounds output indices. -/
def MultiOutNCDivCircuit.WellFormed {R : Type*} {n m : Nat}
    (C : MultiOutNCDivCircuit R n m) : Bool :=
  gatesValidFrom 0 C.gates && (List.finRange m).all fun j => decide (C.outputs j < C.gates.length)

/-- Project a single output `j : Fin m` of a multi-output circuit as an `NCDivCircuit R n`. -/
def MultiOutNCDivCircuit.selectOutput {R : Type*} {n m : Nat}
    (C : MultiOutNCDivCircuit R n m) (j : Fin m) : NCDivCircuit R n where
  gates := C.gates
  out := C.outputs j

/-- Projecting an output preserves `WellFormed`. -/
theorem MultiOutNCDivCircuit.selectOutput_wellFormed {R : Type*} {n m : Nat}
    {C : MultiOutNCDivCircuit R n m} (hWF : C.WellFormed = true) (j : Fin m) :
    (C.selectOutput j).WellFormed = true := by
  simp only [WellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    decide_eq_true_eq, true_implies] at hWF
  simp only [NCDivCircuit.WellFormed, selectOutput, Bool.and_eq_true]
  exact ⟨hWF.1, decide_eq_true (hWF.2 j)⟩

/-- Sequential inductive relation witnessing that `vals` is a valid evaluation of every gate
in `gs` starting from an already-evaluated prefix `acc` under input `x : Fin n → S`. -/
inductive EvalWiresFromInAlg {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    (x : Fin n → S) : List S → List (NCDivGate R n) → List S → Prop where
  | nil (acc : List S) : EvalWiresFromInAlg x acc [] acc
  | cons {acc vals : List S} {g : NCDivGate R n} {gs : List (NCDivGate R n)} {v : S} :
      NCDivGate.EvalStep x acc v g →
      EvalWiresFromInAlg x (acc ++ [v]) gs vals →
      EvalWiresFromInAlg x acc (g :: gs) vals

/-- Length of an `EvalWiresFromInAlg` output equals `acc.length + gs.length`. -/
lemma EvalWiresFromInAlg.length {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    {x : Fin n → S} {acc vals : List S} {gs : List (NCDivGate R n)}
    (h : EvalWiresFromInAlg x acc gs vals) : vals.length = acc.length + gs.length := by
  induction h with
  | nil _ => simp
  | cons _ _ ih => simp [ih]; omega

/-- `EvalWiresFromInAlg` preserves every value in the prefix `acc`. -/
lemma EvalWiresFromInAlg.prefix_getD {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    {x : Fin n → S} {acc vals : List S} {gs : List (NCDivGate R n)}
    (h : EvalWiresFromInAlg x acc gs vals) {u : Nat} (hu : u < acc.length) :
    vals.getD u 0 = acc.getD u 0 := by
  induction h with
  | nil _ => rfl
  | @cons acc' _ _ _ v _ _ ih =>
    have hu' : u < (acc' ++ [v]).length := by simp; omega
    rw [ih hu', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hu]

/-- `EvalWiresFromInAlg` is deterministic given `acc`, `gs`, and `x`. -/
theorem EvalWiresFromInAlg.unique {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    {x : Fin n → S} {acc vals₁ vals₂ : List S} {gs : List (NCDivGate R n)}
    (h₁ : EvalWiresFromInAlg x acc gs vals₁) (h₂ : EvalWiresFromInAlg x acc gs vals₂) :
    vals₁ = vals₂ := by
  induction h₁ with
  | nil _ =>
    cases h₂
    rfl
  | cons hs₁ _ ih =>
    cases h₂ with
    | cons hs₂ ht₂ =>
      have hv := NCDivGate.EvalStep.unique hs₁ hs₂
      subst hv
      exact ih ht₂

/-- Composing two consecutive gate segments in `EvalWiresFromInAlg`. -/
theorem EvalWiresFromInAlg.append {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    {x : Fin n → S} {acc mid vals : List S} {gs₁ gs₂ : List (NCDivGate R n)}
    (h₁ : EvalWiresFromInAlg x acc gs₁ mid) (h₂ : EvalWiresFromInAlg x mid gs₂ vals) :
    EvalWiresFromInAlg x acc (gs₁ ++ gs₂) vals := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs ht ih => exact EvalWiresFromInAlg.cons hs (ih h₂)

/-- `EvalWiresFromInAlg` is preserved by every `R`-algebra homomorphism `ψ : S →ₐ[R] T`. -/
theorem EvalWiresFromInAlg.map_algHom {R S T : Type*} [CommRing R] [Ring S] [Algebra R S]
    [Ring T] [Algebra R T] {n : Nat} (ψ : S →ₐ[R] T) {x : Fin n → S}
    {acc vals : List S} {gs : List (NCDivGate R n)}
    (h : EvalWiresFromInAlg x acc gs vals) :
    EvalWiresFromInAlg (fun i => ψ (x i)) (acc.map ψ) gs (vals.map ψ) := by
  induction h with
  | nil _ => exact EvalWiresFromInAlg.nil _
  | cons hs _ ih =>
    exact EvalWiresFromInAlg.cons (NCDivGate.EvalStep.map_algHom ψ hs)
      (by simpa [List.map_append] using ih)

/-- Single-gate emission helper preserving `EvalWiresFromInAlg` whenever the new gate's `EvalStep`
holds on the accumulated prefix. -/
lemma EvalWiresFromInAlg.snoc_step {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    {x : Fin n → S} {acc mid : List S} {gs : List (NCDivGate R n)} {g : NCDivGate R n} {v : S}
    (h : EvalWiresFromInAlg x acc gs mid) (hg : NCDivGate.EvalStep x mid v g) :
    EvalWiresFromInAlg x acc (gs ++ [g]) (mid ++ [v]) :=
  h.append (EvalWiresFromInAlg.cons hg (EvalWiresFromInAlg.nil _))

/-- Relational evaluation of a single-output `NCDivCircuit` in any `R`-algebra `S`. -/
def NCDivCircuit.EvalInAlg {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    (C : NCDivCircuit R n) (x : Fin n → S) (out : S) : Prop :=
  ∃ vals : List S, EvalWiresFromInAlg x [] C.gates vals ∧ out = vals.getD C.out 0

/-- Uniqueness of `NCDivCircuit.EvalInAlg`. -/
theorem NCDivCircuit.EvalInAlg.unique {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    {C : NCDivCircuit R n} {x : Fin n → S} {o₁ o₂ : S}
    (h₁ : C.EvalInAlg x o₁) (h₂ : C.EvalInAlg x o₂) : o₁ = o₂ := by
  rcases h₁ with ⟨vals₁, hv₁, rfl⟩
  rcases h₂ with ⟨vals₂, hv₂, rfl⟩
  rw [EvalWiresFromInAlg.unique hv₁ hv₂]

/-- Functoriality of `NCDivCircuit.EvalInAlg` under `R`-algebra homomorphisms. -/
theorem NCDivCircuit.EvalInAlg.map_algHom {R S T : Type*} [CommRing R] [Ring S] [Algebra R S]
    [Ring T] [Algebra R T] {n : Nat} (ψ : S →ₐ[R] T)
    {C : NCDivCircuit R n} {x : Fin n → S} {out : S}
    (h : C.EvalInAlg x out) :
    C.EvalInAlg (fun i => ψ (x i)) (ψ out) := by
  rcases h with ⟨vals, hv, rfl⟩
  refine ⟨vals.map ψ, hv.map_algHom ψ, ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases vals[C.out]? <;> simp

/-- Relational vector evaluation of a multi-output `MultiOutNCDivCircuit` in any `R`-algebra `S`. -/
def MultiOutNCDivCircuit.EvalInAlgVec {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    {n m : Nat} (C : MultiOutNCDivCircuit R n m) (x : Fin n → S) (vec : Fin m → S) : Prop :=
  ∃ vals : List S, EvalWiresFromInAlg x [] C.gates vals ∧ ∀ j : Fin m, vec j = vals.getD (C.outputs j) 0

/-- Projecting a single output of a multi-output evaluation yields `NCDivCircuit.EvalInAlg`. -/
theorem MultiOutNCDivCircuit.EvalInAlgVec.select {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    {n m : Nat} {C : MultiOutNCDivCircuit R n m} {x : Fin n → S} {vec : Fin m → S}
    (h : C.EvalInAlgVec x vec) (j : Fin m) :
    (C.selectOutput j).EvalInAlg x (vec j) := by
  rcases h with ⟨vals, hv, hvec⟩
  exact ⟨vals, hv, hvec j⟩

/-- Functoriality of `MultiOutNCDivCircuit.EvalInAlgVec` under `R`-algebra homomorphisms. -/
theorem MultiOutNCDivCircuit.EvalInAlgVec.map_algHom {R S T : Type*} [CommRing R] [Ring S]
    [Algebra R S] [Ring T] [Algebra R T] {n m : Nat} (ψ : S →ₐ[R] T)
    {C : MultiOutNCDivCircuit R n m} {x : Fin n → S} {vec : Fin m → S}
    (h : C.EvalInAlgVec x vec) :
    C.EvalInAlgVec (fun i => ψ (x i)) (fun j => ψ (vec j)) := by
  rcases h with ⟨vals, hv, hvec⟩
  refine ⟨vals.map ψ, hv.map_algHom ψ, fun j => ?_⟩
  dsimp only
  rw [hvec j]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases vals[C.outputs j]? <;> simp

/-- Compile an `NCDivFormula R n` linearly into a gate list and output wire index. -/
def NCDivFormula.compileAux {R : Type*} {n : Nat} :
    NCDivFormula R n → List (NCDivGate R n) → List (NCDivGate R n) × Nat
  | .const c, gs => (gs ++ [.const c], gs.length)
  | .var i, gs => (gs ++ [.var i], gs.length)
  | .add f g, gs =>
    let (gs₁, u) := f.compileAux gs
    let (gs₂, v) := g.compileAux gs₁
    (gs₂ ++ [.add u v], gs₂.length)
  | .mul f g, gs =>
    let (gs₁, u) := f.compileAux gs
    let (gs₂, v) := g.compileAux gs₁
    (gs₂ ++ [.mul u v], gs₂.length)
  | .inv f, gs =>
    let (gs₁, u) := f.compileAux gs
    (gs₁ ++ [.inv u], gs₁.length)

/-- Compile an `NCDivFormula R n` into an `NCDivCircuit R n` of size `φ.size + 1`. -/
def NCDivFormula.toCircuit {R : Type*} {n : Nat} (φ : NCDivFormula R n) : NCDivCircuit R n :=
  let (gs, out) := φ.compileAux []
  ⟨gs, out⟩

private lemma compileAux_spec {R : Type*} {n : Nat} (φ : NCDivFormula R n) :
    ∀ gs : List (NCDivGate R n),
      gatesValidFrom 0 gs = true →
      ∃ ext : List (NCDivGate R n),
        (φ.compileAux gs).1 = gs ++ ext ∧
        ext.length = φ.size ∧
        (φ.compileAux gs).2 < (φ.compileAux gs).1.length ∧
        gatesValidFrom 0 (φ.compileAux gs).1 = true ∧
        (∀ {S : Type*} [CommRing R] [Ring S] [Algebra R S] (x : Fin n → S)
            (acc : List S), acc.length = gs.length → ∀ (v : S),
          NCDivFormula.EvalInAlg φ x v →
          ∃ extVals : List S,
            EvalWiresFromInAlg x acc ext (acc ++ extVals) ∧
            (acc ++ extVals).getD (φ.compileAux gs).2 0 = v) := by
  induction φ with
  | const c =>
    intro gs hgs
    refine ⟨[.const c], rfl, rfl, by simp [NCDivFormula.compileAux], ?_, ?_⟩
    · simp [NCDivFormula.compileAux, gatesValidFrom_append, hgs, gatesValidFrom, NCDivGate.valid]
    · intro S _ _ _ x acc hacc v hv
      cases hv
      refine ⟨[algebraMap R S c], ?_, ?_⟩
      · exact EvalWiresFromInAlg.cons (g := .const c) rfl (EvalWiresFromInAlg.nil _)
      · simp [NCDivFormula.compileAux, ← hacc, List.getD_eq_getElem?_getD]
  | var i =>
    intro gs hgs
    refine ⟨[.var i], rfl, rfl, by simp [NCDivFormula.compileAux], ?_, ?_⟩
    · simp [NCDivFormula.compileAux, gatesValidFrom_append, hgs, gatesValidFrom, NCDivGate.valid]
    · intro S _ _ _ x acc hacc v hv
      cases hv
      refine ⟨[x i], ?_, ?_⟩
      · exact EvalWiresFromInAlg.cons (g := .var i) rfl (EvalWiresFromInAlg.nil _)
      · simp [NCDivFormula.compileAux, ← hacc, List.getD_eq_getElem?_getD]
  | add f g ihf ihg =>
    intro gs hgs
    obtain ⟨ext₁, heq₁, hlen₁, hu_lt, hval₁, hev₁⟩ := ihf gs hgs
    obtain ⟨ext₂, heq₂, hlen₂, hv_lt, hval₂, hev₂⟩ := ihg (f.compileAux gs).1 hval₁
    set gs₁ := (f.compileAux gs).1
    set u := (f.compileAux gs).2
    set gs₂ := (g.compileAux gs₁).1
    set v := (g.compileAux gs₁).2
    have hu_lt₂ : u < gs₂.length := by rw [heq₂, List.length_append]; omega
    refine ⟨ext₁ ++ ext₂ ++ [.add u v], ?_, ?_, ?_, ?_, ?_⟩
    · change gs₂ ++ [.add u v] = gs ++ (ext₁ ++ ext₂ ++ [.add u v])
      rw [heq₂, heq₁, List.append_assoc]
      simp only [List.append_assoc]
    · simp [hlen₁, hlen₂, NCDivFormula.size]; omega
    · simp [NCDivFormula.compileAux]
    · change gatesValidFrom 0 (gs₂ ++ [.add u v]) = true
      rw [gatesValidFrom_append]
      simp [hval₂, gatesValidFrom, NCDivGate.valid, hu_lt₂, hv_lt]
    · intro S _ _ _ x acc hacc w hw
      cases hw with
      | @add _ _ _ a b hf hg =>
        obtain ⟨ev₁, hw₁, ha⟩ := hev₁ x acc hacc a hf
        have hgs₁_len : gs₁.length = gs.length + ext₁.length := by
          rw [heq₁, List.length_append]
        have hacc₁ : (acc ++ ev₁).length = gs₁.length := by
          rw [hw₁.length, hacc, hgs₁_len]
        obtain ⟨ev₂, hw₂, hb⟩ := hev₂ x (acc ++ ev₁) hacc₁ b hg
        have hw_mid : EvalWiresFromInAlg x acc (ext₁ ++ ext₂) (acc ++ (ev₁ ++ ev₂)) :=
          hw₁.append (by simpa [List.append_assoc] using hw₂)
        have hu_mid : (acc ++ (ev₁ ++ ev₂)).getD u 0 = a := by
          rw [← List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
          exact ha
        have hv_mid : (acc ++ (ev₁ ++ ev₂)).getD v 0 = b := by
          rw [← List.append_assoc]
          exact hb
        have hg_step : NCDivGate.EvalStep (R := R) x (acc ++ (ev₁ ++ ev₂)) (a + b) (.add u v) := by
          simp only [NCDivGate.EvalStep, hu_mid, hv_mid]
        refine ⟨ev₁ ++ ev₂ ++ [a + b], ?_, ?_⟩
        · simpa [List.append_assoc] using hw_mid.snoc_step hg_step
        · have hgs₂_len : gs₂.length = gs₁.length + ext₂.length := by
            rw [heq₂, List.length_append]
          have hl₂ : (acc ++ (ev₁ ++ ev₂)).length = gs₂.length := by
            rw [← List.append_assoc, hw₂.length, hacc₁, hgs₂_len]
          change (acc ++ (ev₁ ++ ev₂ ++ [a + b])).getD gs₂.length 0 = a + b
          rw [show acc ++ (ev₁ ++ ev₂ ++ [a + b]) = (acc ++ (ev₁ ++ ev₂)) ++ [a + b] by
            simp [List.append_assoc]]
          rw [← hl₂, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self]
          rfl
  | mul f g ihf ihg =>
    intro gs hgs
    obtain ⟨ext₁, heq₁, hlen₁, hu_lt, hval₁, hev₁⟩ := ihf gs hgs
    obtain ⟨ext₂, heq₂, hlen₂, hv_lt, hval₂, hev₂⟩ := ihg (f.compileAux gs).1 hval₁
    set gs₁ := (f.compileAux gs).1
    set u := (f.compileAux gs).2
    set gs₂ := (g.compileAux gs₁).1
    set v := (g.compileAux gs₁).2
    have hu_lt₂ : u < gs₂.length := by rw [heq₂, List.length_append]; omega
    refine ⟨ext₁ ++ ext₂ ++ [.mul u v], ?_, ?_, ?_, ?_, ?_⟩
    · change gs₂ ++ [.mul u v] = gs ++ (ext₁ ++ ext₂ ++ [.mul u v])
      rw [heq₂, heq₁, List.append_assoc]
      simp only [List.append_assoc]
    · simp [hlen₁, hlen₂, NCDivFormula.size]; omega
    · simp [NCDivFormula.compileAux]
    · change gatesValidFrom 0 (gs₂ ++ [.mul u v]) = true
      rw [gatesValidFrom_append]
      simp [hval₂, gatesValidFrom, NCDivGate.valid, hu_lt₂, hv_lt]
    · intro S _ _ _ x acc hacc w hw
      cases hw with
      | @mul _ _ _ a b hf hg =>
        obtain ⟨ev₁, hw₁, ha⟩ := hev₁ x acc hacc a hf
        have hgs₁_len : gs₁.length = gs.length + ext₁.length := by
          rw [heq₁, List.length_append]
        have hacc₁ : (acc ++ ev₁).length = gs₁.length := by
          rw [hw₁.length, hacc, hgs₁_len]
        obtain ⟨ev₂, hw₂, hb⟩ := hev₂ x (acc ++ ev₁) hacc₁ b hg
        have hw_mid : EvalWiresFromInAlg x acc (ext₁ ++ ext₂) (acc ++ (ev₁ ++ ev₂)) :=
          hw₁.append (by simpa [List.append_assoc] using hw₂)
        have hu_mid : (acc ++ (ev₁ ++ ev₂)).getD u 0 = a := by
          rw [← List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
          exact ha
        have hv_mid : (acc ++ (ev₁ ++ ev₂)).getD v 0 = b := by
          rw [← List.append_assoc]
          exact hb
        have hg_step : NCDivGate.EvalStep (R := R) x (acc ++ (ev₁ ++ ev₂)) (a * b) (.mul u v) := by
          simp only [NCDivGate.EvalStep, hu_mid, hv_mid]
        refine ⟨ev₁ ++ ev₂ ++ [a * b], ?_, ?_⟩
        · simpa [List.append_assoc] using hw_mid.snoc_step hg_step
        · have hgs₂_len : gs₂.length = gs₁.length + ext₂.length := by
            rw [heq₂, List.length_append]
          have hl₂ : (acc ++ (ev₁ ++ ev₂)).length = gs₂.length := by
            rw [← List.append_assoc, hw₂.length, hacc₁, hgs₂_len]
          change (acc ++ (ev₁ ++ ev₂ ++ [a * b])).getD gs₂.length 0 = a * b
          rw [show acc ++ (ev₁ ++ ev₂ ++ [a * b]) = (acc ++ (ev₁ ++ ev₂)) ++ [a * b] by
            simp [List.append_assoc]]
          rw [← hl₂, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self]
          rfl
  | inv f ih =>
    intro gs hgs
    obtain ⟨ext₁, heq₁, hlen₁, hu_lt, hval₁, hev₁⟩ := ih gs hgs
    set gs₁ := (f.compileAux gs).1
    set u := (f.compileAux gs).2
    refine ⟨ext₁ ++ [.inv u], ?_, ?_, ?_, ?_, ?_⟩
    · change gs₁ ++ [.inv u] = gs ++ (ext₁ ++ [.inv u])
      rw [heq₁, List.append_assoc]
    · simp [hlen₁, NCDivFormula.size]
    · simp [NCDivFormula.compileAux]
    · change gatesValidFrom 0 (gs₁ ++ [.inv u]) = true
      rw [gatesValidFrom_append]
      simp [hval₁, gatesValidFrom, NCDivGate.valid, hu_lt]
    · intro S _ _ _ x acc hacc w hw
      cases hw with
      | @inv _ _ a _ hf ha_mul h_mul_a =>
        obtain ⟨ev₁, hw₁, ha⟩ := hev₁ x acc hacc a hf
        have hg_step : NCDivGate.EvalStep (R := R) x (acc ++ ev₁) w (.inv u) :=
          ⟨by rw [ha]; exact ha_mul, by rw [ha]; exact h_mul_a⟩
        refine ⟨ev₁ ++ [w], ?_, ?_⟩
        · simpa [List.append_assoc] using hw₁.snoc_step hg_step
        · have hgs₁_len : gs₁.length = gs.length + ext₁.length := by
            rw [heq₁, List.length_append]
          have hl₁ : (acc ++ ev₁).length = gs₁.length := by
            rw [hw₁.length, hacc, hgs₁_len]
          change (acc ++ (ev₁ ++ [w])).getD gs₁.length 0 = w
          rw [← List.append_assoc, ← hl₁, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega), Nat.sub_self]
          rfl

/-- Specification of `NCDivFormula.toCircuit`: well-formed, `numGates = φ.size`, and preserves
`EvalInAlg` whenever `φ` evaluates. -/
theorem NCDivFormula.toCircuit_spec {R : Type*} {n : Nat} (φ : NCDivFormula R n) :
    φ.toCircuit.WellFormed = true ∧
    φ.toCircuit.numGates = φ.size ∧
    ∀ {S : Type*} [CommRing R] [Ring S] [Algebra R S] (x : Fin n → S) (v : S),
      NCDivFormula.EvalInAlg φ x v → φ.toCircuit.EvalInAlg x v := by
  obtain ⟨ext, heq, hlen, hout, hval, hev⟩ := compileAux_spec φ [] rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [NCDivCircuit.WellFormed, NCDivFormula.toCircuit, hval, hout]
  · simp [NCDivCircuit.numGates, NCDivFormula.toCircuit, heq, hlen]
  · intro S _ _ _ x v hv
    obtain ⟨ev, hwev, hout_v⟩ := hev x [] rfl v hv
    refine ⟨ev, ?_, hout_v.symm⟩
    change EvalWiresFromInAlg x [] (φ.compileAux []).1 ([] ++ ev)
    rw [heq]
    exact hwev

/-- Partial evaluation of a gate list over `Matrix (Fin d) (Fin d) F`. -/
noncomputable def evalCircuitWiresMatrix? {F : Type*} [Field F] [DecidableEq F] {n d : Nat}
    (M : Fin n → Matrix (Fin d) (Fin d) F) :
    List (NCDivGate F n) → List (Matrix (Fin d) (Fin d) F) →
      Option (List (Matrix (Fin d) (Fin d) F))
  | [], vals => some vals
  | g :: gs, vals =>
    match g with
    | .const c => evalCircuitWiresMatrix? M gs (vals ++ [c • (1 : Matrix (Fin d) (Fin d) F)])
    | .var i => evalCircuitWiresMatrix? M gs (vals ++ [M i])
    | .add u v => evalCircuitWiresMatrix? M gs (vals ++ [vals.getD u 0 + vals.getD v 0])
    | .mul u v => evalCircuitWiresMatrix? M gs (vals ++ [vals.getD u 0 * vals.getD v 0])
    | .inv u =>
      let a := vals.getD u 0
      if a.det = 0 then none else evalCircuitWiresMatrix? M gs (vals ++ [a⁻¹])

/-- Partial evaluation of `C : NCDivCircuit F n` over `Matrix (Fin d) (Fin d) F`. -/
noncomputable def NCDivCircuit.evalMatrix? {F : Type*} [Field F] [DecidableEq F] {n d : Nat}
    (C : NCDivCircuit F n) (M : Fin n → Matrix (Fin d) (Fin d) F) :
    Option (Matrix (Fin d) (Fin d) F) :=
  (evalCircuitWiresMatrix? M C.gates []).map fun vals => vals.getD C.out 0

private lemma evalCircuitWiresMatrix?_eq_some_iff {F : Type*} [Field F] [DecidableEq F]
    {n d : Nat} (M : Fin n → Matrix (Fin d) (Fin d) F)
    (gs : List (NCDivGate F n)) (acc vals : List (Matrix (Fin d) (Fin d) F)) :
    evalCircuitWiresMatrix? M gs acc = some vals ↔ EvalWiresFromInAlg M acc gs vals := by
  induction gs generalizing acc with
  | nil =>
    simp only [evalCircuitWiresMatrix?, Option.some.injEq]
    constructor
    · rintro rfl; exact EvalWiresFromInAlg.nil acc
    · intro h; cases h; rfl
  | cons g gs ih =>
    cases g with
    | const c =>
      simp only [evalCircuitWiresMatrix?, ih]
      constructor
      · intro h
        exact EvalWiresFromInAlg.cons (by simp [NCDivGate.EvalStep, Algebra.algebraMap_eq_smul_one]) h
      · intro h
        cases h with
        | cons hs ht =>
          simp only [NCDivGate.EvalStep, Algebra.algebraMap_eq_smul_one] at hs
          rwa [hs] at ht
    | var i =>
      simp only [evalCircuitWiresMatrix?, ih]
      constructor
      · intro h; exact EvalWiresFromInAlg.cons rfl h
      · intro h; cases h with | cons hs ht => simp only [NCDivGate.EvalStep] at hs; rwa [hs] at ht
    | add u v =>
      simp only [evalCircuitWiresMatrix?, ih]
      constructor
      · intro h; exact EvalWiresFromInAlg.cons rfl h
      · intro h; cases h with | cons hs ht => simp only [NCDivGate.EvalStep] at hs; rwa [hs] at ht
    | mul u v =>
      simp only [evalCircuitWiresMatrix?, ih]
      constructor
      · intro h; exact EvalWiresFromInAlg.cons rfl h
      · intro h; cases h with | cons hs ht => simp only [NCDivGate.EvalStep] at hs; rwa [hs] at ht
    | inv u =>
      simp only [evalCircuitWiresMatrix?]
      constructor
      · intro h
        split_ifs at h with hdet
        have hunit : IsUnit (acc.getD u 0).det := Ne.isUnit hdet
        exact EvalWiresFromInAlg.cons
          ⟨Matrix.mul_nonsing_inv _ hunit, Matrix.nonsing_inv_mul _ hunit⟩ ((ih _).mp h)
      · intro h
        cases h with
        | @cons _ _ _ _ v hs ht =>
          rcases hs with ⟨ha, hv⟩
          have hunit : IsUnit (acc.getD u 0) := ⟨⟨acc.getD u 0, v, ha, hv⟩, rfl⟩
          have hdet : (acc.getD u 0).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
          have hinv_eq : v = (acc.getD u 0)⁻¹ := by
            calc
              v = 1 * v := (one_mul _).symm
              _ = ((acc.getD u 0)⁻¹ * acc.getD u 0) * v := by
                rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
              _ = (acc.getD u 0)⁻¹ * (acc.getD u 0 * v) := Matrix.mul_assoc _ _ _
              _ = (acc.getD u 0)⁻¹ * 1 := by rw [ha]
              _ = (acc.getD u 0)⁻¹ := Matrix.mul_one _
          simp only [hdet, ↓reduceIte]
          rw [ih, ← hinv_eq]
          exact ht

/-- Exact equivalence between `NCDivCircuit.evalMatrix?` and `NCDivCircuit.EvalInAlg`. -/
theorem NCDivCircuit.evalMatrix?_eq_some_iff {F : Type*} [Field F] [DecidableEq F] {n d : Nat}
    (C : NCDivCircuit F n) (M : Fin n → Matrix (Fin d) (Fin d) F)
    (A : Matrix (Fin d) (Fin d) F) :
    C.evalMatrix? M = some A ↔ C.EvalInAlg M A := by
  simp only [NCDivCircuit.evalMatrix?, Option.map_eq_some_iff, NCDivCircuit.EvalInAlg]
  constructor
  · rintro ⟨vals, hvals, rfl⟩
    exact ⟨vals, (evalCircuitWiresMatrix?_eq_some_iff M C.gates [] vals).mp hvals, rfl⟩
  · rintro ⟨vals, hvals, rfl⟩
    exact ⟨vals, (evalCircuitWiresMatrix?_eq_some_iff M C.gates [] vals).mpr hvals, rfl⟩

/-! ## Section 3: Computable Truncated Non-Commutative Power Series (`TruncNCSeries`) -/

/-- Computable truncated formal non-commutative power series in `n` indeterminates up to total
degree `D`: functions `List (Fin n) → R` vanishing on every word of length strictly greater than `D`. -/
@[ext]
structure TruncNCSeries (R : Type*) [Zero R] (n D : Nat) : Type _ where
  -- Coefficient of a word `w : List (Fin n)`.
  coeff : List (Fin n) → R
  -- Truncation invariant: all words of length `> D` have coefficient `0`.
  zero_of_gt : ∀ w : List (Fin n), D < w.length → coeff w = 0

namespace TruncNCSeries

/-- Zero power series. -/
def zero {R : Type*} [Zero R] {n D : Nat} : TruncNCSeries R n D where
  coeff := fun _ => 0
  zero_of_gt := fun _ _ => rfl

/-- Constant power series `c` (coefficient `c` on the empty word `[]`, `0` elsewhere). -/
def const {R : Type*} [Zero R] {n D : Nat} (c : R) : TruncNCSeries R n D where
  coeff := fun w => if w.isEmpty then c else 0
  zero_of_gt := fun w hw => by
    have hne : w.isEmpty = false := by cases w with | nil => simp at hw | cons _ _ => rfl
    simp [hne]

/-- Unit power series `1`. -/
def one {R : Type*} [Zero R] [One R] {n D : Nat} : TruncNCSeries R n D :=
  const 1

/-- Single-monomial power series `c · w` (truncated to `0` if `w.length > D`). -/
def singleWord {R : Type*} [Zero R] {n D : Nat} (w : List (Fin n)) (c : R) :
    TruncNCSeries R n D where
  coeff := fun u => if u.length ≤ D ∧ u = w then c else 0
  zero_of_gt := fun u hu => by
    have hle : ¬ (u.length ≤ D) := by omega
    simp [hle]

/-- Single indeterminate `x_i` (`singleWord [i] 1`). -/
def var {R : Type*} [Zero R] [One R] {n D : Nat} (i : Fin n) : TruncNCSeries R n D :=
  singleWord [i] 1

/-- Pointwise addition of truncated power series. -/
def add {R : Type*} [AddZeroClass R] {n D : Nat}
    (f g : TruncNCSeries R n D) : TruncNCSeries R n D where
  coeff := fun w => f.coeff w + g.coeff w
  zero_of_gt := fun w hw => by rw [f.zero_of_gt w hw, g.zero_of_gt w hw, add_zero]

/-- Pointwise negation of truncated power series. -/
def neg {R : Type*} [AddGroup R] {n D : Nat} (f : TruncNCSeries R n D) : TruncNCSeries R n D where
  coeff := fun w => -f.coeff w
  zero_of_gt := fun w hw => by rw [f.zero_of_gt w hw, neg_zero]

/-- Pointwise subtraction of truncated power series. -/
def sub {R : Type*} [AddGroup R] {n D : Nat}
    (f g : TruncNCSeries R n D) : TruncNCSeries R n D where
  coeff := fun w => f.coeff w - g.coeff w
  zero_of_gt := fun w hw => by rw [f.zero_of_gt w hw, g.zero_of_gt w hw, sub_zero]

/-- Scalar multiplication by `c : R`. -/
def smul {R : Type*} [MulZeroClass R] {n D : Nat}
    (c : R) (f : TruncNCSeries R n D) : TruncNCSeries R n D where
  coeff := fun w => c * f.coeff w
  zero_of_gt := fun w hw => by rw [f.zero_of_gt w hw, mul_zero]

/-- Computable Cauchy product of truncated non-commutative power series up to degree `D`. -/
def mul {R : Type*} [Semiring R] {n D : Nat}
    (f g : TruncNCSeries R n D) : TruncNCSeries R n D where
  coeff := fun w =>
    if w.length ≤ D then
      ∑ i : Fin (w.length + 1), f.coeff (w.take i.val) * g.coeff (w.drop i.val)
    else 0
  zero_of_gt := fun w hw => by
    have hle : ¬ (w.length ≤ D) := by omega
    simp [hle]

/-- Natural number scalar multiplication on `TruncNCSeries`. -/
def nsmulRec {R : Type*} [AddMonoid R] {n D : Nat} (k : Nat) (f : TruncNCSeries R n D) :
    TruncNCSeries R n D where
  coeff := fun w => k • f.coeff w
  zero_of_gt := fun w hw => by rw [f.zero_of_gt w hw, smul_zero]

/-- Integer scalar multiplication on `TruncNCSeries`. -/
def zsmulRec {R : Type*} [AddGroup R] {n D : Nat} (k : Int) (f : TruncNCSeries R n D) :
    TruncNCSeries R n D where
  coeff := fun w => k • f.coeff w
  zero_of_gt := fun w hw => by rw [f.zero_of_gt w hw, smul_zero]

/-- Natural number embedding into `TruncNCSeries`. -/
def natCastRec {R : Type*} [AddMonoidWithOne R] {n D : Nat} (k : Nat) :
    TruncNCSeries R n D :=
  const (k : R)

/-- Integer embedding into `TruncNCSeries`. -/
def intCastRec {R : Type*} [AddGroupWithOne R] {n D : Nat} (k : Int) :
    TruncNCSeries R n D :=
  const (k : R)

private lemma mul_assoc_aux {R : Type*} [Semiring R] {n D : Nat}
    (f g h : TruncNCSeries R n D) (w : List (Fin n)) (hw : w.length ≤ D) :
    (mul (mul f g) h).coeff w = (mul f (mul g h)).coeff w := by
  simp only [mul, hw, ↓reduceIte]
  let F : Fin (w.length + 1) → Fin (w.length + 1) → R := fun i j =>
    if j.val ≤ i.val then
      f.coeff (w.take j.val) * (g.coeff ((w.drop j.val).take (i.val - j.val)) *
        h.coeff (w.drop i.val))
    else 0
  have hL :
      ∑ i : Fin (w.length + 1),
        (if (w.take i.val).length ≤ D then
          ∑ j : Fin ((w.take i.val).length + 1),
            f.coeff ((w.take i.val).take j.val) * g.coeff ((w.take i.val).drop j.val)
        else 0) * h.coeff (w.drop i.val) =
      ∑ p : Fin (w.length + 1) × Fin (w.length + 1), F p.1 p.2 := by
    have hsplit : ∀ i : Fin (w.length + 1),
        (if (w.take i.val).length ≤ D then
          ∑ j : Fin ((w.take i.val).length + 1),
            f.coeff ((w.take i.val).take j.val) * g.coeff ((w.take i.val).drop j.val)
        else 0) * h.coeff (w.drop i.val) = ∑ j : Fin (w.length + 1), F i j := by
      intro i
      have hi_len : (w.take i.val).length = i.val := List.length_take_of_le (by omega)
      have hiD : (w.take i.val).length ≤ D := by omega
      simp only [hiD, ↓reduceIte, Finset.sum_mul]
      let f_i : Fin ((w.take i.val).length + 1) → R := fun j =>
        f.coeff ((w.take i.val).take j.val) * g.coeff ((w.take i.val).drop j.val) *
          h.coeff (w.drop i.val)
      have heq_len : (∑ j : Fin ((w.take i.val).length + 1), f_i j) =
          ∑ j : Fin (i.val + 1),
            f.coeff (w.take j.val) * (g.coeff ((w.drop j.val).take (i.val - j.val)) *
              h.coeff (w.drop i.val)) := by
        rw [← Equiv.sum_comp (finCongr (by rw [hi_len]))]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmin : min j.val i.val = j.val := Nat.min_eq_left (by omega)
        have htake : (w.take i.val).take j.val = w.take j.val := by
          rw [List.take_take, hmin]
        have hdrop : (w.take i.val).drop j.val = (w.drop j.val).take (i.val - j.val) := by
          rw [List.drop_take]
        simp only [f_i, finCongr_apply, Fin.val_cast, htake, hdrop, mul_assoc]
      rw [heq_len]
      symm
      rw [← Equiv.sum_comp (finCongr (by omega : i.val + 1 + (w.length - i.val) = w.length + 1)),
        Fin.sum_univ_add]
      have hhi : ∑ j : Fin (i.val + 1),
          F i (finCongr (by omega : i.val + 1 + (w.length - i.val) = w.length + 1)
            (Fin.castAdd (w.length - i.val) j)) =
          ∑ j : Fin (i.val + 1),
            f.coeff (w.take j.val) * (g.coeff ((w.drop j.val).take (i.val - j.val)) *
              h.coeff (w.drop i.val)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hji : (finCongr (by omega : i.val + 1 + (w.length - i.val) = w.length + 1)
            (Fin.castAdd (w.length - i.val) j)).val ≤ i.val := by
          simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]
          exact Nat.lt_succ_iff.mp j.isLt
        dsimp only [F]
        simp only [hji, ↓reduceIte]
        simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      have hlo : ∑ j : Fin (w.length - i.val),
          F i (finCongr (by omega : i.val + 1 + (w.length - i.val) = w.length + 1)
            (Fin.natAdd (i.val + 1) j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬ ((finCongr (by omega : i.val + 1 + (w.length - i.val) = w.length + 1)
            (Fin.natAdd (i.val + 1) j)).val ≤ i.val) := by
          simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]
          omega
        dsimp only [F]
        simp only [hnot, ↓reduceIte]
      rw [hhi, hlo, add_zero]
    simp_rw [hsplit]
    rw [← Fintype.sum_prod_type']
  have hR :
      ∑ j : Fin (w.length + 1),
        f.coeff (w.take j.val) *
          (if (w.drop j.val).length ≤ D then
            ∑ k : Fin ((w.drop j.val).length + 1),
              g.coeff ((w.drop j.val).take k.val) * h.coeff ((w.drop j.val).drop k.val)
          else 0) =
      ∑ p : Fin (w.length + 1) × Fin (w.length + 1), F p.1 p.2 := by
    have hsplit : ∀ j : Fin (w.length + 1),
        f.coeff (w.take j.val) *
          (if (w.drop j.val).length ≤ D then
            ∑ k : Fin ((w.drop j.val).length + 1),
              g.coeff ((w.drop j.val).take k.val) * h.coeff ((w.drop j.val).drop k.val)
          else 0) = ∑ i : Fin (w.length + 1), F i j := by
      intro j
      have hj_len : (w.drop j.val).length = w.length - j.val := List.length_drop
      have hjD : (w.drop j.val).length ≤ D := by omega
      simp only [hjD, ↓reduceIte, Finset.mul_sum]
      let g_j : Fin ((w.drop j.val).length + 1) → R := fun k =>
        f.coeff (w.take j.val) *
          (g.coeff ((w.drop j.val).take k.val) * h.coeff ((w.drop j.val).drop k.val))
      have heq_len : (∑ k : Fin ((w.drop j.val).length + 1), g_j k) =
          ∑ k : Fin (w.length - j.val + 1),
            f.coeff (w.take j.val) *
              (g.coeff ((w.drop j.val).take k.val) * h.coeff (w.drop (j.val + k.val))) := by
        rw [← Equiv.sum_comp (finCongr (by rw [hj_len]))]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [g_j, List.drop_drop]
      rw [heq_len]
      symm
      rw [← Equiv.sum_comp (finCongr (by omega : j.val + (w.length - j.val + 1) = w.length + 1)),
        Fin.sum_univ_add]
      have hlo : ∑ i : Fin j.val,
          F (finCongr (by omega : j.val + (w.length - j.val + 1) = w.length + 1)
            (Fin.castAdd (w.length - j.val + 1) i)) j = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : ¬ (j.val ≤ (finCongr (by omega : j.val + (w.length - j.val + 1) = w.length + 1)
            (Fin.castAdd (w.length - j.val + 1) i)).val) := by
          simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]
          omega
        simp only [F, hnot, ↓reduceIte]
      have hhi : ∑ k : Fin (w.length - j.val + 1),
          F (finCongr (by omega : j.val + (w.length - j.val + 1) = w.length + 1)
            (Fin.natAdd j.val k)) j =
          ∑ k : Fin (w.length - j.val + 1),
            f.coeff (w.take j.val) *
              (g.coeff ((w.drop j.val).take k.val) * h.coeff (w.drop (j.val + k.val))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hji : j.val ≤ (finCongr (by omega : j.val + (w.length - j.val + 1) = w.length + 1)
            (Fin.natAdd j.val k)).val := by
          simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]
          omega
        dsimp only [F]
        simp only [hji, ↓reduceIte]
        simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Nat.add_sub_cancel_left]
      rw [hlo, zero_add, hhi]
    simp_rw [hsplit]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact hL.trans hR.symm

instance instRingTruncNCSeries {R : Type*} [Ring R] {n D : Nat} :
    Ring (TruncNCSeries R n D) where
  add := add
  add_assoc a b c := by
    ext w
    change (add (add a b) c).coeff w = (add a (add b c)).coeff w
    simp [add, add_assoc]
  zero := zero
  zero_add a := by
    ext w
    change (add zero a).coeff w = a.coeff w
    simp [zero, add]
  add_zero a := by
    ext w
    change (add a zero).coeff w = a.coeff w
    simp [zero, add]
  nsmul := nsmulRec
  nsmul_zero a := by
    ext w
    change (nsmulRec 0 a).coeff w = (zero : TruncNCSeries R n D).coeff w
    simp [nsmulRec, zero]
  nsmul_succ k a := by
    ext w
    change (nsmulRec (k + 1) a).coeff w = (add (nsmulRec k a) a).coeff w
    dsimp only [nsmulRec, add]
    rw [add_nsmul, one_nsmul]
  neg := neg
  sub := sub
  sub_eq_add_neg a b := by
    ext w
    change (sub a b).coeff w = (add a (neg b)).coeff w
    simp [sub, add, neg, _root_.sub_eq_add_neg]
  zsmul := zsmulRec
  zsmul_zero' a := by
    ext w
    change (zsmulRec 0 a).coeff w = (zero : TruncNCSeries R n D).coeff w
    simp [zsmulRec, zero]
  zsmul_succ' k a := by
    ext w
    change (zsmulRec (Int.ofNat k.succ) a).coeff w = (add (zsmulRec (Int.ofNat k) a) a).coeff w
    dsimp only [zsmulRec, add]
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' k a := by
    ext w
    change (zsmulRec (Int.negSucc k) a).coeff w = (neg (zsmulRec (↑k.succ) a)).coeff w
    dsimp only [zsmulRec, neg]
    rw [Int.negSucc_eq, neg_zsmul]
    congr 2
  neg_add_cancel a := by
    ext w
    change (add (neg a) a).coeff w = (zero : TruncNCSeries R n D).coeff w
    simp [neg, add, zero]
  add_comm a b := by
    ext w
    change (add a b).coeff w = (add b a).coeff w
    simp [add, add_comm]
  one := one
  mul := mul
  zero_mul a := by
    ext w
    change (mul zero a).coeff w = (zero : TruncNCSeries R n D).coeff w
    simp [zero, mul]
  mul_zero a := by
    ext w
    change (mul a zero).coeff w = (zero : TruncNCSeries R n D).coeff w
    simp [zero, mul]
  one_mul a := by
    ext w
    change (mul one a).coeff w = a.coeff w
    by_cases hw : w.length ≤ D
    · simp only [mul, one, const, hw, ↓reduceIte]
      rw [Finset.sum_eq_single (0 : Fin (w.length + 1))]
      · simp
      · intro i _ hi
        have hne : (w.take i.val).isEmpty = false := by
          have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
          have hlen : 0 < (w.take i.val).length := by
            rw [List.length_take_of_le (by omega)]
            exact hi0
          cases ht : w.take i.val with
          | nil => simp [ht] at hlen
          | cons _ _ => rfl
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have hgt : D < w.length := by omega
      simp [mul, hw, a.zero_of_gt w hgt]
  mul_one a := by
    ext w
    change (mul a one).coeff w = a.coeff w
    by_cases hw : w.length ≤ D
    · simp only [mul, one, const, hw, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨w.length, Nat.lt_succ_self _⟩]
      · simp
      · intro i _ hi
        have hlt : i.val < w.length := by
          have := i.isLt
          have hne : i.val ≠ w.length := fun h => hi (Fin.ext h)
          omega
        have hne : (w.drop i.val).isEmpty = false := by
          have hlen : 0 < (w.drop i.val).length := by simp; omega
          cases hd : w.drop i.val with
          | nil => simp [hd] at hlen
          | cons _ _ => rfl
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have hgt : D < w.length := by omega
      simp [mul, hw, a.zero_of_gt w hgt]
  mul_assoc a b c := by
    ext w
    by_cases hw : w.length ≤ D
    · exact mul_assoc_aux a b c w hw
    · change (mul (mul a b) c).coeff w = (mul a (mul b c)).coeff w
      simp [mul, hw]
  left_distrib a b c := by
    ext w
    change (mul a (add b c)).coeff w = (add (mul a b) (mul a c)).coeff w
    by_cases hw : w.length ≤ D
    · simp [mul, add, hw, mul_add, Finset.sum_add_distrib]
    · simp [mul, add, hw]
  right_distrib a b c := by
    ext w
    change (mul (add a b) c).coeff w = (add (mul a c) (mul b c)).coeff w
    by_cases hw : w.length ≤ D
    · simp [mul, add, hw, add_mul, Finset.sum_add_distrib]
    · simp [mul, add, hw]
  natCast := natCastRec
  natCast_zero := by
    ext w
    change (natCastRec (0 : Nat) : TruncNCSeries R n D).coeff w = (zero : TruncNCSeries R n D).coeff w
    simp [natCastRec, const, zero]
  natCast_succ k := by
    ext w
    change (natCastRec (k + 1) : TruncNCSeries R n D).coeff w =
      (add (natCastRec k) one).coeff w
    simp [natCastRec, const, one, add]
    split_ifs <;> simp
  intCast := intCastRec
  intCast_ofNat k := by
    ext w
    change (intCastRec (k : Int) : TruncNCSeries R n D).coeff w =
      (natCastRec k : TruncNCSeries R n D).coeff w
    simp [intCastRec, natCastRec]
  intCast_negSucc k := by
    ext w
    change (intCastRec (Int.negSucc k) : TruncNCSeries R n D).coeff w =
      (neg (natCastRec (k + 1) : TruncNCSeries R n D)).coeff w
    simp [intCastRec, natCastRec, neg, const]
    split_ifs <;> simp

instance instAlgebraTruncNCSeries {R : Type*} [CommRing R] {n D : Nat} :
    Algebra R (TruncNCSeries R n D) where
  algebraMap :=
    { toFun := const
      map_one' := rfl
      map_mul' := fun x y => by
        ext w
        change (const (x * y)).coeff w = (mul (const x) (const y)).coeff w
        simp only [const, mul]
        by_cases hw : w.length ≤ D
        · simp only [hw, ↓reduceIte]
          cases w with
          | nil => simp
          | cons a ws =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases hi : i.val = 0
            · simp [hi]
            · have htake : ((a :: ws).take i.val).isEmpty = false := by
                cases ht : (a :: ws).take i.val with
                | nil =>
                  have := congrArg List.length ht
                  simp only [List.length_take, List.length_cons, List.length_nil] at this
                  omega
                | cons _ _ => rfl
              simp [htake]
        · have hw' : w.isEmpty = false := by cases w with | nil => simp at hw | cons _ _ => rfl
          simp [hw, hw']
      map_zero' := by ext w; change (const (0 : R)).coeff w = (zero : TruncNCSeries R n D).coeff w; simp [const, zero]
      map_add' := fun x y => by
        ext w
        change (const (x + y)).coeff w = (add (const x) (const y)).coeff w
        simp [const, add]
        split_ifs <;> simp }
  smul := smul
  commutes' r f := by
    ext w
    change (mul (const r) f).coeff w = (mul f (const r)).coeff w
    by_cases hw : w.length ≤ D
    · simp only [mul, const, hw, ↓reduceIte]
      have hL : ∑ i : Fin (w.length + 1), (if (w.take i.val).isEmpty then r else 0) * f.coeff (w.drop i.val) =
          r * f.coeff w := by
        rw [Finset.sum_eq_single (0 : Fin (w.length + 1))]
        · simp
        · intro i _ hi
          have hne : (w.take i.val).isEmpty = false := by
            have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
            have hlen : 0 < (w.take i.val).length := by
              rw [List.length_take_of_le (by omega)]
              exact hi0
            cases ht : w.take i.val with
            | nil => simp [ht] at hlen
            | cons _ _ => rfl
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hR : ∑ i : Fin (w.length + 1), f.coeff (w.take i.val) * (if (w.drop i.val).isEmpty then r else 0) =
          f.coeff w * r := by
        rw [Finset.sum_eq_single ⟨w.length, Nat.lt_succ_self _⟩]
        · simp
        · intro i _ hi
          have hlt : i.val < w.length := by
            have := i.isLt
            have hne : i.val ≠ w.length := fun h => hi (Fin.ext h)
            omega
          have hne : (w.drop i.val).isEmpty = false := by
            have hlen : 0 < (w.drop i.val).length := by simp; omega
            cases hd : w.drop i.val with
            | nil => simp [hd] at hlen
            | cons _ _ => rfl
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hL, hR, mul_comm]
    · simp [mul, hw]
  smul_def' r f := by
    ext w
    change (smul r f).coeff w = (mul (const r) f).coeff w
    by_cases hw : w.length ≤ D
    · simp only [smul, mul, const, hw, ↓reduceIte]
      symm
      rw [Finset.sum_eq_single (0 : Fin (w.length + 1))]
      · simp
      · intro i _ hi
        have hne : (w.take i.val).isEmpty = false := by
          have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
          have hlen : 0 < (w.take i.val).length := by
            rw [List.length_take_of_le (by omega)]
            exact hi0
          cases ht : w.take i.val with
          | nil => simp [ht] at hlen
          | cons _ _ => rfl
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp [smul, mul, hw, f.zero_of_gt w (by omega)]

/-- Coefficient of `0` on any word `w`. -/
@[simp]
lemma coeff_zero {R : Type*} [Ring R] {n D : Nat} (w : List (Fin n)) :
    (0 : TruncNCSeries R n D).coeff w = 0 := rfl

/-- Coefficient of `1` on any word `w`. -/
@[simp]
lemma coeff_one {R : Type*} [Ring R] {n D : Nat} (w : List (Fin n)) :
    (1 : TruncNCSeries R n D).coeff w = if w.isEmpty then 1 else 0 := rfl

/-- Coefficient of `f + g`. -/
@[simp]
lemma coeff_add {R : Type*} [Ring R] {n D : Nat} (f g : TruncNCSeries R n D) (w : List (Fin n)) :
    (f + g).coeff w = f.coeff w + g.coeff w := rfl

/-- Coefficient of `f - g`. -/
@[simp]
lemma coeff_sub {R : Type*} [Ring R] {n D : Nat} (f g : TruncNCSeries R n D) (w : List (Fin n)) :
    (f - g).coeff w = f.coeff w - g.coeff w := rfl

/-- Coefficient of `-f`. -/
@[simp]
lemma coeff_neg {R : Type*} [Ring R] {n D : Nat} (f : TruncNCSeries R n D) (w : List (Fin n)) :
    (-f).coeff w = -f.coeff w := rfl

/-- Coefficient of `r • f`. -/
@[simp]
lemma coeff_smul {R : Type*} [CommRing R] {n D : Nat} (r : R) (f : TruncNCSeries R n D)
    (w : List (Fin n)) :
    (r • f).coeff w = r * f.coeff w := rfl

/-- Coefficient of `algebraMap R (TruncNCSeries R n D) c`. -/
@[simp]
lemma coeff_algebraMap {R : Type*} [CommRing R] {n D : Nat} (c : R) (w : List (Fin n)) :
    (algebraMap R (TruncNCSeries R n D) c).coeff w = if w.isEmpty then c else 0 := rfl

/-- Coefficient of `singleWord w c`. -/
@[simp]
lemma coeff_singleWord {R : Type*} [Zero R] {n D : Nat} (w u : List (Fin n)) (c : R) :
    (singleWord (R := R) (n := n) (D := D) w c).coeff u =
      if u.length ≤ D ∧ u = w then c else 0 := rfl

/-- Coefficient of `var i` (`1` on `[i]` when `1 ≤ D`, `0` otherwise). -/
@[simp]
lemma coeff_var {R : Type*} [Zero R] [One R] {n D : Nat} (i : Fin n) (u : List (Fin n)) :
    (var (R := R) (n := n) (D := D) i).coeff u = if u.length ≤ D ∧ u = [i] then 1 else 0 := rfl

/-- Coefficient of `f * g` on any word `w` with `w.length ≤ D`. -/
lemma coeff_mul_of_le {R : Type*} [Ring R] {n D : Nat} (f g : TruncNCSeries R n D)
    {w : List (Fin n)} (hw : w.length ≤ D) :
    (f * g).coeff w =
      ∑ i : Fin (w.length + 1), f.coeff (w.take i.val) * g.coeff (w.drop i.val) := by
  change (mul f g).coeff w = _
  simp [mul, hw]

/-- Constant-term projection `TruncNCSeries R n D →ₐ[R] R` sending `f` to `f.coeff []`. -/
def constantCoeffAlg {R : Type*} [CommRing R] {n D : Nat} : TruncNCSeries R n D →ₐ[R] R where
  toFun f := f.coeff []
  map_one' := by simp
  map_mul' f g := by
    rw [coeff_mul_of_le (w := []) f g (Nat.zero_le D)]
    simp
  map_zero' := rfl
  map_add' f g := rfl
  commutes' r := by simp

/-- Truncation `R`-algebra homomorphism `TruncNCSeries R n D₂ →ₐ[R] TruncNCSeries R n D₁`
for `D₁ ≤ D₂`. -/
def truncCast {R : Type*} [CommRing R] {n D₁ D₂ : Nat} (h : D₁ ≤ D₂) :
    TruncNCSeries R n D₂ →ₐ[R] TruncNCSeries R n D₁ where
  toFun f :=
    { coeff := fun w => if w.length ≤ D₁ then f.coeff w else 0
      zero_of_gt := fun w hw => by simp [show ¬ (w.length ≤ D₁) by omega] }
  map_one' := by
    ext w
    by_cases hw : w.length ≤ D₁ <;> simp [hw]
    cases w with | nil => simp at hw | cons _ _ => simp
  map_mul' f g := by
    ext w
    by_cases hw : w.length ≤ D₁
    · have hw₂ : w.length ≤ D₂ := hw.trans h
      change (if w.length ≤ D₁ then (f * g).coeff w else 0) = (mul _ _).coeff w
      simp only [hw, ↓reduceIte, coeff_mul_of_le f g hw₂, mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have ht : (w.take i.val).length ≤ D₁ := by simp [List.length_take]; omega
      have hd : (w.drop i.val).length ≤ D₁ := by rw [List.length_drop]; omega
      simp only [ht, hd, ↓reduceIte]
    · change (if w.length ≤ D₁ then (f * g).coeff w else 0) = (mul _ _).coeff w
      simp [mul, hw]
  map_zero' := by ext w; simp
  map_add' f g := by
    ext w
    change (if w.length ≤ D₁ then (f + g).coeff w else 0) =
      (if w.length ≤ D₁ then f.coeff w else 0) + (if w.length ≤ D₁ then g.coeff w else 0)
    split_ifs <;> simp
  commutes' r := by
    ext w
    by_cases hw : w.length ≤ D₁ <;> simp [hw]
    cases w with | nil => simp at hw | cons _ _ => simp

/-- Embed an `NCPoly R n` into `TruncNCSeries R n D` by dropping words of length `> D`. -/
noncomputable def ofNCPoly {R : Type*} [CommRing R] {n D : Nat} :
    NCPoly R n →ₐ[R] TruncNCSeries R n D where
  toFun p :=
    { coeff := fun w => if w.length ≤ D then p.coeff (FreeMonoid.ofList w) else 0
      zero_of_gt := fun w hw => by simp [show ¬ (w.length ≤ D) by omega] }
  map_one' := by
    ext w
    by_cases hw : w.length ≤ D
    · simp only [hw, ↓reduceIte, coeff_one]
      cases w with
      | nil => simp [MonoidAlgebra.one_def]
      | cons a ws =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, MonoidAlgebra.one_def]
        rw [coeff_single_apply]
        split_ifs with h
        · have := congrArg FreeMonoid.toList h
          simp at this
        · rfl
    · simp only [hw, ↓reduceIte, coeff_one]
      cases w with | nil => simp at hw | cons _ _ => rfl
  map_mul' p q := by
    classical
    ext w
    by_cases hw : w.length ≤ D
    · change (if w.length ≤ D then (p * q).coeff (FreeMonoid.ofList w) else 0) =
        (mul _ _).coeff w
      simp only [hw, ↓reduceIte, mul, MonoidAlgebra.coeff_mul, Finsupp.sum]
      have htake : ∀ i : Fin (w.length + 1), (w.take i.val).length ≤ D :=
        fun i => by simp [List.length_take]; omega
      have hdrop : ∀ i : Fin (w.length + 1), (w.drop i.val).length ≤ D :=
        fun i => by rw [List.length_drop]; omega
      simp only [htake, hdrop, ↓reduceIte]
      have hfactor : ∀ (u v : NCMonomial n),
          u * v = FreeMonoid.ofList w ↔
            ∃ i : Fin (w.length + 1), u = FreeMonoid.ofList (w.take i.val) ∧
              v = FreeMonoid.ofList (w.drop i.val) := by
        intro u v
        constructor
        · intro huv
          have hlist : u.toList ++ v.toList = w := by
            have := congrArg FreeMonoid.toList huv
            simpa using this
          refine ⟨⟨u.toList.length, by rw [← hlist, List.length_append]; omega⟩, ?_, ?_⟩
          · apply FreeMonoid.toList.injective
            rw [FreeMonoid.toList_ofList]
            change u.toList = List.take u.toList.length w
            conv_rhs => rw [← hlist]
            rw [List.take_left]
          · apply FreeMonoid.toList.injective
            rw [FreeMonoid.toList_ofList]
            change v.toList = List.drop u.toList.length w
            conv_rhs => rw [← hlist]
            rw [List.drop_left]
        · rintro ⟨i, rfl, rfl⟩
          apply FreeMonoid.toList.injective
          simp [List.take_append_drop]
      have hsplit_sum :
          ∑ u ∈ p.coeff.support, ∑ v ∈ q.coeff.support,
            (if u * v = FreeMonoid.ofList w then p.coeff u * q.coeff v else 0) =
          ∑ i : Fin (w.length + 1),
            p.coeff (FreeMonoid.ofList (w.take i.val)) *
              q.coeff (FreeMonoid.ofList (w.drop i.val)) := by
        have hinner : ∀ u ∈ p.coeff.support,
            (∑ v ∈ q.coeff.support,
              if u * v = FreeMonoid.ofList w then p.coeff u * q.coeff v else 0) =
            ∑ i : Fin (w.length + 1),
              if u = FreeMonoid.ofList (w.take i.val) then
                p.coeff (FreeMonoid.ofList (w.take i.val)) *
                  q.coeff (FreeMonoid.ofList (w.drop i.val))
              else 0 := by
          intro u _
          by_cases hu : ∃ i : Fin (w.length + 1), u = FreeMonoid.ofList (w.take i.val)
          · rcases hu with ⟨i₀, rfl⟩
            have hi₀_uniq : ∀ i : Fin (w.length + 1),
                FreeMonoid.ofList (w.take i₀.val) = FreeMonoid.ofList (w.take i.val) → i = i₀ := by
              intro i hi
              have hlen := congrArg (fun m : NCMonomial n => m.toList.length) hi
              simp only [FreeMonoid.toList_ofList, List.length_take] at hlen
              apply Fin.ext
              omega
            rw [Finset.sum_eq_single i₀]
            · simp only [↓reduceIte]
              by_cases hmem : FreeMonoid.ofList (w.drop i₀.val) ∈ q.coeff.support
              · rw [Finset.sum_eq_single (FreeMonoid.ofList (w.drop i₀.val))]
                · have hmul : FreeMonoid.ofList (w.take i₀.val) *
                      FreeMonoid.ofList (w.drop i₀.val) = FreeMonoid.ofList w := by
                    apply FreeMonoid.toList.injective; simp
                  simp [hmul]
                · intro v _ hv
                  have hne : FreeMonoid.ofList (w.take i₀.val) * v ≠ FreeMonoid.ofList w := by
                    intro heq
                    apply hv
                    have := congrArg FreeMonoid.toList heq
                    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] at this
                    apply FreeMonoid.toList.injective
                    have hdrop := congrArg (List.drop i₀.val) this
                    have hlen : (w.take i₀.val).length = i₀.val :=
                      List.length_take_of_le (by omega)
                    simpa [hlen] using hdrop
                  simp [hne]
                · intro hnot; exact absurd hmem hnot
              · have hq0 : q.coeff (FreeMonoid.ofList (w.drop i₀.val)) = 0 :=
                  Finsupp.notMem_support_iff.mp hmem
                rw [hq0, mul_zero]
                refine Finset.sum_eq_zero fun v hv => ?_
                by_cases heq : FreeMonoid.ofList (w.take i₀.val) * v = FreeMonoid.ofList w
                · exfalso
                  apply hmem
                  have := congrArg FreeMonoid.toList heq
                  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] at this
                  have hdrop := congrArg (List.drop i₀.val) this
                  have hlen : (w.take i₀.val).length = i₀.val := List.length_take_of_le (by omega)
                  have hv_eq : v = FreeMonoid.ofList (w.drop i₀.val) :=
                    FreeMonoid.toList.injective (by simpa [hlen] using hdrop)
                  rwa [← hv_eq]
                · simp [heq]
            · intro i _ hi
              have hne : FreeMonoid.ofList (w.take i₀.val) ≠ FreeMonoid.ofList (w.take i.val) :=
                fun h => hi (hi₀_uniq i h)
              simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · have hR0 : ∑ i : Fin (w.length + 1),
                (if u = FreeMonoid.ofList (w.take i.val) then
                  p.coeff (FreeMonoid.ofList (w.take i.val)) *
                    q.coeff (FreeMonoid.ofList (w.drop i.val))
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              have hne : u ≠ FreeMonoid.ofList (w.take i.val) := fun h => hu ⟨i, h⟩
              simp [hne]
            rw [hR0]
            refine Finset.sum_eq_zero fun v _ => ?_
            have hne : u * v ≠ FreeMonoid.ofList w := by
              intro hmul
              obtain ⟨i, hi, _⟩ := (hfactor u v).mp hmul
              exact hu ⟨i, hi⟩
            simp [hne]
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hmem : FreeMonoid.ofList (w.take i.val) ∈ p.coeff.support
        · rw [Finset.sum_eq_single (FreeMonoid.ofList (w.take i.val))]
          · simp
          · intro u _ hu; simp [hu]
          · intro hnot; exact absurd hmem hnot
        · have hp0 : p.coeff (FreeMonoid.ofList (w.take i.val)) = 0 :=
            Finsupp.notMem_support_iff.mp hmem
          rw [hp0, zero_mul]
          refine Finset.sum_eq_zero fun u hu => ?_
          have hne : u ≠ FreeMonoid.ofList (w.take i.val) := fun h => hmem (h ▸ hu)
          simp [hne]
      exact hsplit_sum
    · change (if w.length ≤ D then _ else 0) = (mul _ _).coeff w
      simp [mul, hw]
  map_zero' := by ext w; simp
  map_add' p q := by
    ext w
    change (if w.length ≤ D then (p + q).coeff (FreeMonoid.ofList w) else 0) =
      (if w.length ≤ D then p.coeff (FreeMonoid.ofList w) else 0) +
        (if w.length ≤ D then q.coeff (FreeMonoid.ofList w) else 0)
    split_ifs <;> simp
  commutes' r := by
    ext w
    by_cases hw : w.length ≤ D
    · simp only [hw, ↓reduceIte, coeff_algebraMap]
      rw [show (algebraMap R (NCPoly R n) r) = ncC r from rfl, ncC_eq_single, coeff_single_apply]
      cases w with
      | nil => simp [show FreeMonoid.ofList ([] : List (Fin n)) = 1 from rfl]
      | cons a ws =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        split_ifs with h
        · have := congrArg FreeMonoid.toList h
          simp at this
        · rfl
    · simp only [hw, ↓reduceIte, coeff_algebraMap]
      cases w with | nil => simp at hw | cons _ _ => simp [List.isEmpty]

/-- Evaluate a word `w : List (Fin n)` inside any monoid `S` along `M : Fin n → S`. -/
def evalWord {S : Type*} [Monoid S] {n : Nat} (M : Fin n → S) : List (Fin n) → S
  | [] => 1
  | i :: ws => M i * evalWord M ws

/-- `evalWord` on a singleton `[i]` is `M i`. -/
@[simp]
lemma evalWord_singleton {S : Type*} [Monoid S] {n : Nat} (M : Fin n → S) (i : Fin n) :
    evalWord M [i] = M i := by
  simp [evalWord]

/-- `evalWord` distributes multiplicatively over list concatenation. -/
lemma evalWord_append {S : Type*} [Monoid S] {n : Nat} (M : Fin n → S) (u v : List (Fin n)) :
    evalWord M (u ++ v) = evalWord M u * evalWord M v := by
  induction u with
  | nil => simp [evalWord]
  | cons i us ih => simp [evalWord, ih, mul_assoc]

/-- Computable duplicate-free list of all words of length `k` over `Fin n`. -/
def allWordsOfLen (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (List.finRange n).flatMap fun i => (allWordsOfLen n k).map (i :: ·)

/-- Every word in `allWordsOfLen n k` has exact length `k`. -/
lemma mem_allWordsOfLen_iff {n : Nat} :
    ∀ (k : Nat) (w : List (Fin n)), w ∈ allWordsOfLen n k ↔ w.length = k
  | 0, w => by cases w <;> simp [allWordsOfLen]
  | k + 1, w => by
    simp only [allWordsOfLen, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      simp [(mem_allWordsOfLen_iff k t).mp ht]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons i t =>
        exact ⟨i, t, (mem_allWordsOfLen_iff k t).mpr (by simpa using hw), rfl⟩

/-- `allWordsOfLen n k` contains no duplicate words. -/
lemma allWordsOfLen_nodup (n : Nat) : ∀ k : Nat, (allWordsOfLen n k).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => by
    unfold allWordsOfLen
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (allWordsOfLen_nodup n k).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    refine (List.nodup_finRange n).pairwise_of_forall_ne fun a _ b _ hab => ?_
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨_, _, hcons⟩ := List.mem_map.mp hx₂
    exact hab (List.cons.inj hcons).1.symm

/-- Predicate asserting that every product of `D + 1` elements from `M : Fin n → S` vanishes. -/
def IsNilpotentTuple {S : Type*} [Ring S] {n : Nat} (D : Nat) (M : Fin n → S) : Prop :=
  ∀ w : List (Fin n), w.length = D + 1 → evalWord M w = 0

/-- Every word of length strictly greater than `D` evaluates to `0` under a `D`-nilpotent tuple. -/
lemma evalWord_eq_zero_of_nilpotent {S : Type*} [Ring S] {n D : Nat} {M : Fin n → S}
    (hM : IsNilpotentTuple D M) {w : List (Fin n)} (hw : D < w.length) :
    evalWord M w = 0 := by
  have hsplit : w = w.take (D + 1) ++ w.drop (D + 1) := (List.take_append_drop (D + 1) w).symm
  have hlen : (w.take (D + 1)).length = D + 1 := List.length_take_of_le hw
  rw [hsplit, evalWord_append, hM _ hlen, zero_mul]

private lemma list_map_sum_add {α S : Type*} [AddCommMonoid S] (xs : List α) (f g : α → S) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

private lemma list_map_sum_mul_left {α S : Type*} [NonUnitalNonAssocSemiring S]
    (xs : List α) (a : S) (f : α → S) :
    a * (xs.map f).sum = (xs.map fun x => a * f x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma list_map_sum_mul_right {α S : Type*} [NonUnitalNonAssocSemiring S]
    (xs : List α) (f : α → S) (b : S) :
    (xs.map f).sum * b = (xs.map fun x => f x * b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [add_mul, ih]

private lemma list_sum_flatMap_map {α β S : Type*} [AddCommMonoid S]
    (xs : List α) (g : α → List β) (f : β → S) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma sum_allWordsOfLen_split {n : Nat} {S : Type*} [AddCommMonoid S] :
    ∀ (k₁ k₂ : Nat) (F : List (Fin n) → List (Fin n) → S),
      ((allWordsOfLen n (k₁ + k₂)).map fun w => F (w.take k₁) (w.drop k₁)).sum =
        ((allWordsOfLen n k₁).map fun u =>
          ((allWordsOfLen n k₂).map fun v => F u v).sum).sum
  | 0, k₂, F => by simp [allWordsOfLen]
  | k₁ + 1, k₂, F => by
    have hassoc : (k₁ + 1) + k₂ = (k₁ + k₂) + 1 := by omega
    rw [hassoc, allWordsOfLen, list_sum_flatMap_map, allWordsOfLen, list_sum_flatMap_map]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    simp only [List.map_map, Function.comp_def]
    exact sum_allWordsOfLen_split k₁ k₂ (fun u v => F (i :: u) v)

private lemma sum_range_eq_fin_univ {S : Type*} [AddCommMonoid S] (N : Nat) (f : Nat → S) :
    ((List.range N).map f).sum = ∑ i : Fin N, f i.val := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

private lemma list_sum_map_eq_zero {α S : Type*} [AddCommMonoid S] (xs : List α) (f : α → S)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, h x List.mem_cons_self, zero_add]
    exact ih fun y hy => h y (List.mem_cons_of_mem x hy)

/-- Computable `R`-algebra evaluation of `TruncNCSeries R n D` at any `D`-nilpotent tuple
`M : Fin n → S`. -/
def evalNilpotentTrunc {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n D : Nat}
    (M : Fin n → S) (hM : IsNilpotentTuple D M) : TruncNCSeries R n D →ₐ[R] S where
  toFun f :=
    ((List.range (D + 1)).map fun k =>
      ((allWordsOfLen n k).map fun w => algebraMap R S (f.coeff w) * evalWord M w).sum).sum
  map_one' := by
    rw [sum_range_eq_fin_univ, Fin.sum_univ_succ]
    have h0 : ((allWordsOfLen n 0).map fun w =>
        algebraMap R S ((1 : TruncNCSeries R n D).coeff w) * evalWord M w).sum = 1 := by
      simp [allWordsOfLen, evalWord]
    have htail : ∑ k : Fin D, ((allWordsOfLen n k.succ.val).map fun w =>
        algebraMap R S ((1 : TruncNCSeries R n D).coeff w) * evalWord M w).sum = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      refine list_sum_map_eq_zero _ _ fun w hw => ?_
      have hlen := (mem_allWordsOfLen_iff (k.val + 1) w).mp hw
      have hne : w.isEmpty = false := by
        cases w with | nil => simp at hlen | cons _ _ => rfl
      simp [hne]
    dsimp only [Fin.val_zero]
    rw [h0, htail, add_zero]
  map_mul' f g := by
    let term : List (Fin n) → List (Fin n) → S := fun u v =>
      algebraMap R S (f.coeff u * g.coeff v) * evalWord M (u ++ v)
    let wordSum : Nat → Nat → S := fun k₁ k₂ =>
      ((allWordsOfLen n k₁).map fun u =>
        ((allWordsOfLen n k₂).map fun v => term u v).sum).sum
    have hLHS :
        ((List.range (D + 1)).map fun k =>
          ((allWordsOfLen n k).map fun w => algebraMap R S ((f * g).coeff w) * evalWord M w).sum).sum =
        ∑ k : Fin (D + 1), ∑ k₁ : Fin (k.val + 1), wordSum k₁.val (k.val - k₁.val) := by
      rw [sum_range_eq_fin_univ]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk_le : k.val ≤ D := Nat.lt_succ_iff.mp k.isLt
      have hmap_w : ((allWordsOfLen n k.val).map fun w =>
          algebraMap R S ((f * g).coeff w) * evalWord M w).sum =
          ((allWordsOfLen n k.val).map fun w =>
            ∑ k₁ : Fin (k.val + 1), term (w.take k₁.val) (w.drop k₁.val)).sum := by
        refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
        have hlen := (mem_allWordsOfLen_iff k.val w).mp hw
        have hwD : w.length ≤ D := by omega
        rw [coeff_mul_of_le f g hwD, map_sum, Finset.sum_mul,
          ← Equiv.sum_comp (finCongr (by omega : k.val + 1 = w.length + 1))]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        have htd : evalWord M w = evalWord M (w.take k₁.val ++ w.drop k₁.val) := by
          rw [List.take_append_drop]
        simp only [term, finCongr_apply, Fin.val_cast]
        rw [← htd]
      have hcomm : ∀ (xs : List (List (Fin n))) (m : Nat) (h : List (Fin n) → Fin m → S),
          (xs.map fun w => ∑ i : Fin m, h w i).sum = ∑ i : Fin m, (xs.map fun w => h w i).sum := by
        intro xs m h
        induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
      rw [hmap_w, hcomm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      have hk₁_le : k₁.val ≤ k.val := Nat.lt_succ_iff.mp k₁.isLt
      have hsub : k₁.val + (k.val - k₁.val) = k.val := Nat.add_sub_cancel' hk₁_le
      have hsplit := sum_allWordsOfLen_split k₁.val (k.val - k₁.val) term
      rw [hsub] at hsplit
      exact hsplit
    have hRHS :
        ((List.range (D + 1)).map fun k₁ =>
            ((allWordsOfLen n k₁).map fun u => algebraMap R S (f.coeff u) * evalWord M u).sum).sum *
          ((List.range (D + 1)).map fun k₂ =>
            ((allWordsOfLen n k₂).map fun v => algebraMap R S (g.coeff v) * evalWord M v).sum).sum =
        ∑ k₁ : Fin (D + 1), ∑ k₂ : Fin (D + 1), wordSum k₁.val k₂.val := by
      rw [sum_range_eq_fin_univ, sum_range_eq_fin_univ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [list_map_sum_mul_right]
      refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
      rw [list_map_sum_mul_left]
      refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
      dsimp only [term]
      rw [map_mul, evalWord_append, mul_assoc, mul_assoc]
      congr 1
      rw [← mul_assoc (evalWord M u), ← Algebra.commutes (g.coeff v) (evalWord M u), mul_assoc]
    rw [hLHS, hRHS]
    have hzero_hi : ∀ p : Fin (D + 1) × Fin (D + 1),
        D < p.1.val + p.2.val → wordSum p.1.val p.2.val = 0 := by
      intro p hp
      refine list_sum_map_eq_zero _ _ fun u hu => list_sum_map_eq_zero _ _ fun v hv => ?_
      have hlen_u := (mem_allWordsOfLen_iff p.1.val u).mp hu
      have hlen_v := (mem_allWordsOfLen_iff p.2.val v).mp hv
      have hlen_uv : D < (u ++ v).length := by simp [hlen_u, hlen_v]; omega
      simp [term, evalWord_eq_zero_of_nilpotent hM hlen_uv]
    rw [← Fintype.sum_prod_type']
    have hfilt :
        (∑ p : Fin (D + 1) × Fin (D + 1), wordSum p.1.val p.2.val) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin (D + 1) × Fin (D + 1) => p.1.val + p.2.val ≤ D),
            wordSum p.1.val p.2.val := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun p : Fin (D + 1) × Fin (D + 1) => p.1.val + p.2.val ≤ D)]
      have hz : ∑ p ∈ Finset.univ.filter (fun p : Fin (D + 1) × Fin (D + 1) =>
          ¬ (p.1.val + p.2.val ≤ D)), wordSum p.1.val p.2.val = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        exact hzero_hi p (Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2)
      rw [hz, add_zero]
    rw [hfilt, Finset.sum_sigma']
    refine Finset.sum_bij (fun (p : Σ k : Fin (D + 1), Fin (k.val + 1)) _ =>
        (⟨p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩,
         ⟨p.1.val - p.2.val, by have := p.1.isLt; omega⟩)) ?_ ?_ ?_ ?_
    · intro p _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := p.1.isLt
      have := p.2.isLt
      omega
    · rintro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h1v : j₁.val = j₂.val := congrArg Fin.val h1
      have h2v : k₁.val - j₁.val = k₂.val - j₂.val := congrArg Fin.val h2
      have hk : k₁ = k₂ := Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega)
      subst hk
      congr 1
      exact Fin.ext h1v
    · intro q hq
      have hle : q.1.val + q.2.val ≤ D := (Finset.mem_filter.mp hq).2
      refine ⟨⟨⟨q.1.val + q.2.val, Nat.lt_succ_of_le hle⟩,
          ⟨q.1.val, Nat.lt_succ_iff.mpr (Nat.le_add_right q.1.val q.2.val)⟩⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      ext <;> simp
    · intro p _
      rfl
  map_zero' := by
    rw [sum_range_eq_fin_univ]
    refine Finset.sum_eq_zero fun k _ => list_sum_map_eq_zero _ _ fun w _ => by simp
  map_add' f g := by
    simp_rw [coeff_add, map_add, add_mul, list_map_sum_add]
  commutes' r := by
    rw [sum_range_eq_fin_univ, Fin.sum_univ_succ]
    have h0 : ((allWordsOfLen n 0).map fun w =>
        algebraMap R S ((algebraMap R (TruncNCSeries R n D) r).coeff w) * evalWord M w).sum =
        algebraMap R S r := by
      simp [allWordsOfLen, evalWord]
    have htail : ∑ k : Fin D, ((allWordsOfLen n k.succ.val).map fun w =>
        algebraMap R S ((algebraMap R (TruncNCSeries R n D) r).coeff w) * evalWord M w).sum = 0 := by
      refine Finset.sum_eq_zero fun k _ => list_sum_map_eq_zero _ _ fun w hw => ?_
      have hlen := (mem_allWordsOfLen_iff (k.val + 1) w).mp hw
      have hne : w.isEmpty = false := by
        cases w with | nil => simp at hlen | cons _ _ => rfl
      simp [hne]
    dsimp only [Fin.val_zero]
    rw [h0, htail, add_zero]

/-- Evaluating `var i` under `evalNilpotentTrunc M hM` returns `M i`. -/
@[simp]
lemma evalNilpotentTrunc_var {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n D : Nat}
    (M : Fin n → S) (hM : IsNilpotentTuple D M) (i : Fin n) :
    evalNilpotentTrunc M hM (var i : TruncNCSeries R n D) = M i := by
  dsimp only [evalNilpotentTrunc, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  cases D with
  | zero =>
    have hz : M i = 0 := by simpa [evalWord] using hM [i] (by simp)
    rw [hz]
    simp [allWordsOfLen]
  | succ D =>
    rw [sum_range_eq_fin_univ, Fin.sum_univ_succ]
    have h0 : ((allWordsOfLen n 0).map fun w =>
        algebraMap R S ((var (R := R) (n := n) (D := D + 1) i).coeff w) * evalWord M w).sum = 0 := by
      simp [allWordsOfLen]
    dsimp only [Fin.val_zero]
    rw [h0, zero_add, Fin.sum_univ_succ]
    have h1 : ((allWordsOfLen n 1).map fun w =>
        algebraMap R S ((var (R := R) (n := n) (D := D + 1) i).coeff w) * evalWord M w).sum = M i := by
      have hall : allWordsOfLen n 1 = (List.finRange n).map fun j => [j] := by
        simp [allWordsOfLen, List.flatMap_eq_foldl]
        clear h0
        induction List.finRange n with
        | nil => rfl
        | cons a tl ih => simp [ih]
      rw [hall, List.map_map]
      have hsum : ∑ j : Fin n,
          algebraMap R S ((var (R := R) (n := n) (D := D + 1) i).coeff [j]) * evalWord M [j] = M i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          have hne : [j] ≠ [i] := fun h => hj (List.cons.inj h).1
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      have hmap_fin : ∀ (f : Fin n → S), ((List.finRange n).map f).sum = ∑ j : Fin n, f j := by
        intro f
        clear h0 hsum hall
        have hlen : ∀ (l : List (Fin n)), (l.map f).sum = ∑ k : Fin l.length, f l[k.val] := by
          intro l
          induction l with
          | nil => simp
          | cons a tl ih =>
            rw [List.map_cons, List.sum_cons, ih]
            symm
            change (∑ k : Fin (tl.length + 1), f (a :: tl)[k.val]) = _
            rw [Fin.sum_univ_succ]
            rfl
        rw [hlen, ← Equiv.sum_comp (finCongr List.length_finRange) f]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp
      rw [hmap_fin]
      exact hsum
    have hhi : ∑ k : Fin D, ((allWordsOfLen n (k.val + 1 + 1)).map fun w =>
        algebraMap R S ((var (R := R) (n := n) (D := D + 1) i).coeff w) * evalWord M w).sum = 0 := by
      refine Finset.sum_eq_zero fun k _ => list_sum_map_eq_zero _ _ fun w hw => ?_
      have hlen := (mem_allWordsOfLen_iff (k.val + 1 + 1) w).mp hw
      have hne : w ≠ [i] := fun h => by subst h; simp at hlen
      simp [hne]
    dsimp only [Fin.val_zero, Fin.val_succ]
    rw [h1, hhi, add_zero]

/-- If `f.coeff [] = 0`, then every entry of `f ^ k` vanishes on words of length `< k`. -/
lemma pow_coeff_eq_zero_of_length_lt {R : Type*} [Ring R] {n D : Nat}
    {f : TruncNCSeries R n D} (hf : f.coeff [] = 0) :
    ∀ (k : Nat) (w : List (Fin n)), w.length < k → (f ^ k).coeff w = 0 := by
  intro k
  induction k with
  | zero => intro w hw; omega
  | succ k ih =>
    intro w hw
    by_cases hwD : w.length ≤ D
    · rw [pow_succ, coeff_mul_of_le (f ^ k) f hwD]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i.val = w.length
      · have hdrop : w.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop, hf, mul_zero]
      · have hlen_take : (w.take i.val).length < k := by
          have := i.isLt
          have h1 : (w.take i.val).length = i.val := List.length_take_of_le (by omega)
          omega
        rw [ih (w.take i.val) hlen_take, zero_mul]
    · exact (f ^ (k + 1)).zero_of_gt w (by omega)

/-- Any `f : TruncNCSeries R n D` with zero constant term satisfies `f ^ (D + 1) = 0`. -/
theorem pow_succ_eq_zero_of_coeff_nil {R : Type*} [Ring R] {n D : Nat}
    {f : TruncNCSeries R n D} (hf : f.coeff [] = 0) : f ^ (D + 1) = 0 := by
  ext w
  by_cases hw : w.length ≤ D
  · exact pow_coeff_eq_zero_of_length_lt hf (D + 1) w (by omega)
  · exact (f ^ (D + 1)).zero_of_gt w (by omega)

/-- Finite geometric series `∑_{k = 0}^D f^k` inverting `1 - f` whenever `f.coeff [] = 0`. -/
def invUnitOneSub {R : Type*} [Ring R] {n D : Nat} (f : TruncNCSeries R n D) :
    TruncNCSeries R n D :=
  ∑ k ∈ Finset.range (D + 1), f ^ k

private lemma finset_range_sub_shift {α : Type*} [AddCommGroup α] (g : Nat → α) (N : Nat) :
    (∑ k ∈ Finset.range N, g k) - ∑ k ∈ Finset.range N, g (k + 1) = g 0 - g N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    calc
      (∑ k ∈ Finset.range N, g k + g N) - (∑ k ∈ Finset.range N, g (k + 1) + g (N + 1))
        = (∑ k ∈ Finset.range N, g k - ∑ k ∈ Finset.range N, g (k + 1)) + (g N - g (N + 1)) := by
          abel
      _ = (g 0 - g N) + (g N - g (N + 1)) := by rw [ih]
      _ = g 0 - g (N + 1) := by abel

/-- Left inverse law `(1 - f) * invUnitOneSub f = 1` whenever `f.coeff [] = 0`. -/
theorem one_sub_mul_invUnitOneSub {R : Type*} [Ring R] {n D : Nat}
    {f : TruncNCSeries R n D} (hf : f.coeff [] = 0) :
    (1 - f) * invUnitOneSub f = 1 := by
  rw [invUnitOneSub, sub_mul, one_mul, Finset.mul_sum]
  have hshift : ∑ k ∈ Finset.range (D + 1), f * f ^ k =
      ∑ k ∈ Finset.range (D + 1), f ^ (k + 1) :=
    Finset.sum_congr rfl fun k _ => (pow_succ' f k).symm
  rw [hshift, finset_range_sub_shift (fun k => f ^ k) (D + 1), pow_zero,
    pow_succ_eq_zero_of_coeff_nil hf, sub_zero]

/-- Right inverse law `invUnitOneSub f * (1 - f) = 1` whenever `f.coeff [] = 0`. -/
theorem invUnitOneSub_mul_one_sub {R : Type*} [Ring R] {n D : Nat}
    {f : TruncNCSeries R n D} (hf : f.coeff [] = 0) :
    invUnitOneSub f * (1 - f) = 1 := by
  rw [invUnitOneSub, mul_sub, mul_one, Finset.sum_mul]
  have hshift : ∑ k ∈ Finset.range (D + 1), f ^ k * f =
      ∑ k ∈ Finset.range (D + 1), f ^ (k + 1) :=
    Finset.sum_congr rfl fun k _ => (pow_succ f k).symm
  rw [hshift, finset_range_sub_shift (fun k => f ^ k) (D + 1), pow_zero,
    pow_succ_eq_zero_of_coeff_nil hf, sub_zero]

/-- Explicit computable inverse of `f : TruncNCSeries R n D` given an inverse `cInv : R` of
its constant term `f.coeff []`. -/
def invTruncWith {R : Type*} [CommRing R] {n D : Nat}
    (f : TruncNCSeries R n D) (cInv : R) : TruncNCSeries R n D :=
  invUnitOneSub (1 - algebraMap R (TruncNCSeries R n D) cInv * f) *
    algebraMap R (TruncNCSeries R n D) cInv

/-- Left inverse identity `invTruncWith f cInv * f = 1` whenever `cInv * f.coeff [] = 1`. -/
theorem invTruncWith_mul {R : Type*} [CommRing R] {n D : Nat}
    (f : TruncNCSeries R n D) (cInv : R) (hc : cInv * f.coeff [] = 1) :
    invTruncWith f cInv * f = 1 := by
  let N := 1 - algebraMap R (TruncNCSeries R n D) cInv * f
  have hN0 : N.coeff [] = 0 := by
    have hmul : (algebraMap R (TruncNCSeries R n D) cInv * f).coeff [] = cInv * f.coeff [] := by
      rw [coeff_mul_of_le _ _ (Nat.zero_le D)]
      simp
    simp [N, hmul, hc]
  calc
    invTruncWith f cInv * f =
        invUnitOneSub N * (algebraMap R (TruncNCSeries R n D) cInv * f) := by
      simp [invTruncWith, N, mul_assoc]
    _ = invUnitOneSub N * (1 - N) := by simp [N]
    _ = 1 := invUnitOneSub_mul_one_sub hN0

/-- Right inverse identity `f * invTruncWith f cInv = 1` whenever
`f.coeff [] * cInv = 1 ∧ cInv * f.coeff [] = 1`. -/
theorem mul_invTruncWith {R : Type*} [CommRing R] {n D : Nat}
    (f : TruncNCSeries R n D) (cInv : R)
    (hcr : f.coeff [] * cInv = 1) (hcl : cInv * f.coeff [] = 1) :
    f * invTruncWith f cInv = 1 := by
  let c0 := f.coeff []
  let N := 1 - algebraMap R (TruncNCSeries R n D) cInv * f
  have hN0 : N.coeff [] = 0 := by
    have hmul : (algebraMap R (TruncNCSeries R n D) cInv * f).coeff [] = cInv * c0 := by
      rw [coeff_mul_of_le (w := []) _ _ (Nat.zero_le D)]
      simp [c0]
    dsimp only [N]
    rw [coeff_sub, coeff_one, hmul]
    simpa [c0] using sub_eq_zero.mpr hcl.symm
  have hf_eq : algebraMap R (TruncNCSeries R n D) c0 * (1 - N) = f := by
    calc
      algebraMap R (TruncNCSeries R n D) c0 * (1 - N) =
          algebraMap R (TruncNCSeries R n D) c0 * (algebraMap R (TruncNCSeries R n D) cInv * f) := by
        simp [N]
      _ = algebraMap R (TruncNCSeries R n D) (c0 * cInv) * f := by
        rw [← mul_assoc, ← map_mul]
      _ = f := by rw [hcr, map_one, one_mul]
  calc
    f * invTruncWith f cInv =
        (algebraMap R (TruncNCSeries R n D) c0 * (1 - N)) *
          (invUnitOneSub N * algebraMap R (TruncNCSeries R n D) cInv) := by
      rw [hf_eq]; rfl
    _ = algebraMap R (TruncNCSeries R n D) c0 *
          ((1 - N) * invUnitOneSub N) * algebraMap R (TruncNCSeries R n D) cInv := by
      simp [mul_assoc]
    _ = algebraMap R (TruncNCSeries R n D) c0 * 1 * algebraMap R (TruncNCSeries R n D) cInv := by
      rw [one_sub_mul_invUnitOneSub hN0]
    _ = algebraMap R (TruncNCSeries R n D) (c0 * cInv) := by
      rw [mul_one, ← map_mul]
    _ = 1 := by rw [hcr, map_one]

/-- Computable partial inverse on `TruncNCSeries F n D` over a field `F` with decidable equality. -/
def invTrunc? {F : Type*} [Field F] [DecidableEq F] {n D : Nat}
    (f : TruncNCSeries F n D) : Option (TruncNCSeries F n D) :=
  if f.coeff [] = 0 then none else some (invTruncWith f (f.coeff [])⁻¹)

/-- `invTrunc? f = some g` iff `f` has a two-sided inverse `g` in `TruncNCSeries F n D`. -/
theorem invTrunc?_eq_some_iff {F : Type*} [Field F] [DecidableEq F] {n D : Nat}
    (f g : TruncNCSeries F n D) :
    invTrunc? f = some g ↔ f * g = 1 ∧ g * f = 1 := by
  unfold invTrunc?
  split_ifs with h0
  · constructor
    · intro h; cases h
    · rintro ⟨hfg, _⟩
      have hc := congrArg (fun s : TruncNCSeries F n D => s.coeff []) hfg
      have hmul : (f * g).coeff [] = f.coeff [] * g.coeff [] := by
        rw [coeff_mul_of_le (w := []) f g (Nat.zero_le D)]
        simp
      rw [hmul, h0, zero_mul, coeff_one] at hc
      exact absurd hc (by simp)
  · constructor
    · rintro ⟨rfl⟩
      exact ⟨mul_invTruncWith f (f.coeff [])⁻¹ (mul_inv_cancel₀ h0) (inv_mul_cancel₀ h0),
        invTruncWith_mul f (f.coeff [])⁻¹ (inv_mul_cancel₀ h0)⟩
    · rintro ⟨hfg, _⟩
      have hg' := mul_invTruncWith f (f.coeff [])⁻¹ (mul_inv_cancel₀ h0) (inv_mul_cancel₀ h0)
      have hl' := invTruncWith_mul f (f.coeff [])⁻¹ (inv_mul_cancel₀ h0)
      congr 1
      calc
        invTruncWith f (f.coeff [])⁻¹ = invTruncWith f (f.coeff [])⁻¹ * 1 := (mul_one _).symm
        _ = invTruncWith f (f.coeff [])⁻¹ * (f * g) := by rw [hfg]
        _ = (invTruncWith f (f.coeff [])⁻¹ * f) * g := (mul_assoc _ _ _).symm
        _ = 1 * g := by rw [hl']
        _ = g := one_mul g

/-- Computable `TruncNCSeries F n D` evaluation for `NCDivFormula F n`. -/
def evalTruncSeries? {F : Type*} [Field F] [DecidableEq F] {n : Nat} :
    NCDivFormula F n → (D : Nat) → Option (TruncNCSeries F n D)
  | .const c, D => some (algebraMap F (TruncNCSeries F n D) c)
  | .var i, D => some (var i : TruncNCSeries F n D)
  | .add f g, D => do
    let a ← evalTruncSeries? f D
    let b ← evalTruncSeries? g D
    some (a + b)
  | .mul f g, D => do
    let a ← evalTruncSeries? f D
    let b ← evalTruncSeries? g D
    some (a * b)
  | .inv f, D => do
    let a ← evalTruncSeries? f D
    invTrunc? a

/-- `evalTruncSeries? φ D = some S` iff `NCDivFormula.EvalInAlg φ var S` holds in `TruncNCSeries F n D`. -/
theorem evalTruncSeries?_eq_some_iff {F : Type*} [Field F] [DecidableEq F] {n D : Nat}
    (φ : NCDivFormula F n) (S : TruncNCSeries F n D) :
    evalTruncSeries? φ D = some S ↔ NCDivFormula.EvalInAlg φ var S := by
  induction φ generalizing S with
  | const c =>
    simp only [evalTruncSeries?, Option.some.injEq]
    constructor
    · rintro rfl; exact NCDivFormula.EvalInAlg.const c _
    · intro h; cases h; rfl
  | var i =>
    simp only [evalTruncSeries?, Option.some.injEq]
    constructor
    · rintro rfl; exact NCDivFormula.EvalInAlg.var i _
    · intro h; cases h; rfl
  | add f g ihf ihg =>
    simp only [evalTruncSeries?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact NCDivFormula.EvalInAlg.add ((ihf a).mp ha) ((ihg b).mp hb)
    · intro h
      cases h with
      | add hf hg => exact ⟨_, (ihf _).mpr hf, _, (ihg _).mpr hg, rfl⟩
  | mul f g ihf ihg =>
    simp only [evalTruncSeries?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact NCDivFormula.EvalInAlg.mul ((ihf a).mp ha) ((ihg b).mp hb)
    · intro h
      cases h with
      | mul hf hg => exact ⟨_, (ihf _).mpr hf, _, (ihg _).mpr hg, rfl⟩
  | inv f ih =>
    simp only [evalTruncSeries?, Option.bind_eq_bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨a, ha, hinv⟩
      obtain ⟨hfg, hgf⟩ := (invTrunc?_eq_some_iff a S).mp hinv
      exact NCDivFormula.EvalInAlg.inv ((ih a).mp ha) hfg hgf
    · intro h
      cases h with
      | inv hf hfg hgf =>
        exact ⟨_, (ih _).mpr hf, (invTrunc?_eq_some_iff _ S).mpr ⟨hfg, hgf⟩⟩

/-- **Homomorphism Compatibility (`evalTruncSeries` vs. `evalMatrix`):**
Whenever `φ : NCDivFormula F n` evaluates in `TruncNCSeries F n D` to `S`, for every `D`-nilpotent
matrix tuple `M : Fin n → Matrix (Fin d) (Fin d) F`, `φ` is defined at `M` and evaluates to
`evalNilpotentTrunc M hM S`. -/
theorem evalTruncSeries?_evalNilpotent_compat {F : Type*} [Field F] [DecidableEq F] {n d D : Nat}
    {φ : NCDivFormula F n} {S : TruncNCSeries F n D} (hφ : evalTruncSeries? φ D = some S)
    {M : Fin n → Matrix (Fin d) (Fin d) F} (hM : IsNilpotentTuple D M) :
    NCDivFormula.EvalInAlg φ M (evalNilpotentTrunc M hM S) ∧
      NCDivFormula.evalMatrix? φ M = some (evalNilpotentTrunc M hM S) := by
  have htrunc := (evalTruncSeries?_eq_some_iff φ S).mp hφ
  have hmap := NCDivFormula.EvalInAlg.map_algHom (evalNilpotentTrunc M hM) htrunc
  have hvars : (fun i : Fin n => evalNilpotentTrunc M hM (var i : TruncNCSeries F n D)) = M := by
    funext i; exact evalNilpotentTrunc_var M hM i
  rw [hvars] at hmap
  exact ⟨hmap, (NCDivFormula.evalMatrix?_eq_some_iff φ M _).mpr hmap⟩

/-- Computable `TruncNCSeries F n D` evaluation of a gate list. -/
def evalCircuitWiresTrunc? {F : Type*} [Field F] [DecidableEq F] {n D : Nat} :
    List (NCDivGate F n) → List (TruncNCSeries F n D) → Option (List (TruncNCSeries F n D))
  | [], vals => some vals
  | g :: gs, vals =>
    match g with
    | .const c => evalCircuitWiresTrunc? gs (vals ++ [algebraMap F (TruncNCSeries F n D) c])
    | .var i => evalCircuitWiresTrunc? gs (vals ++ [var i])
    | .add u v => evalCircuitWiresTrunc? gs (vals ++ [vals.getD u 0 + vals.getD v 0])
    | .mul u v => evalCircuitWiresTrunc? gs (vals ++ [vals.getD u 0 * vals.getD v 0])
    | .inv u =>
      match invTrunc? (vals.getD u 0) with
      | none => none
      | some w => evalCircuitWiresTrunc? gs (vals ++ [w])

/-- Computable `TruncNCSeries F n D` evaluation of `C : NCDivCircuit F n`. -/
def evalCircuitTruncSeries? {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (C : NCDivCircuit F n) (D : Nat) : Option (TruncNCSeries F n D) :=
  (evalCircuitWiresTrunc? C.gates []).map fun vals => vals.getD C.out 0

private lemma evalCircuitWiresTrunc?_eq_some_iff {F : Type*} [Field F] [DecidableEq F] {n D : Nat}
    (gs : List (NCDivGate F n)) (acc vals : List (TruncNCSeries F n D)) :
    evalCircuitWiresTrunc? gs acc = some vals ↔ EvalWiresFromInAlg var acc gs vals := by
  induction gs generalizing acc with
  | nil =>
    simp only [evalCircuitWiresTrunc?, Option.some.injEq]
    constructor
    · rintro rfl; exact EvalWiresFromInAlg.nil acc
    · intro h; cases h; rfl
  | cons g gs ih =>
    cases g with
    | const c =>
      simp only [evalCircuitWiresTrunc?, ih]
      constructor
      · intro h; exact EvalWiresFromInAlg.cons rfl h
      · intro h; cases h with | cons hs ht => simp only [NCDivGate.EvalStep] at hs; rwa [hs] at ht
    | var i =>
      simp only [evalCircuitWiresTrunc?, ih]
      constructor
      · intro h; exact EvalWiresFromInAlg.cons rfl h
      · intro h; cases h with | cons hs ht => simp only [NCDivGate.EvalStep] at hs; rwa [hs] at ht
    | add u v =>
      simp only [evalCircuitWiresTrunc?, ih]
      constructor
      · intro h; exact EvalWiresFromInAlg.cons rfl h
      · intro h; cases h with | cons hs ht => simp only [NCDivGate.EvalStep] at hs; rwa [hs] at ht
    | mul u v =>
      simp only [evalCircuitWiresTrunc?, ih]
      constructor
      · intro h; exact EvalWiresFromInAlg.cons rfl h
      · intro h; cases h with | cons hs ht => simp only [NCDivGate.EvalStep] at hs; rwa [hs] at ht
    | inv u =>
      simp only [evalCircuitWiresTrunc?]
      constructor
      · intro h
        cases hinv : invTrunc? (acc.getD u 0) with
        | none =>
          rw [hinv] at h
          cases h
        | some w =>
          rw [hinv] at h
          dsimp only at h
          obtain ⟨h1, h2⟩ := (invTrunc?_eq_some_iff _ w).mp hinv
          exact EvalWiresFromInAlg.cons ⟨h1, h2⟩ ((ih _).mp h)
      · intro h
        cases h with
        | @cons _ _ _ _ w hs ht =>
          have hinv := (invTrunc?_eq_some_iff (acc.getD u 0) w).mpr hs
          rw [hinv]
          exact (ih _).mpr ht

/-- Exact equivalence between `evalCircuitTruncSeries?` and `NCDivCircuit.EvalInAlg` over
`TruncNCSeries F n D`. -/
theorem evalCircuitTruncSeries?_eq_some_iff {F : Type*} [Field F] [DecidableEq F] {n D : Nat}
    (C : NCDivCircuit F n) (S : TruncNCSeries F n D) :
    evalCircuitTruncSeries? C D = some S ↔ C.EvalInAlg var S := by
  simp only [evalCircuitTruncSeries?, Option.map_eq_some_iff, NCDivCircuit.EvalInAlg]
  constructor
  · rintro ⟨vals, hvals, rfl⟩
    exact ⟨vals, (evalCircuitWiresTrunc?_eq_some_iff C.gates [] vals).mp hvals, rfl⟩
  · rintro ⟨vals, hvals, rfl⟩
    exact ⟨vals, (evalCircuitWiresTrunc?_eq_some_iff C.gates [] vals).mpr hvals, rfl⟩

/-- Homomorphism compatibility between `evalCircuitTruncSeries?` and matrix evaluation on
`D`-nilpotent tuples. -/
theorem evalCircuitTruncSeries?_evalNilpotent_compat {F : Type*} [Field F] [DecidableEq F]
    {n d D : Nat} {C : NCDivCircuit F n} {S : TruncNCSeries F n D}
    (hC : evalCircuitTruncSeries? C D = some S)
    {M : Fin n → Matrix (Fin d) (Fin d) F} (hM : IsNilpotentTuple D M) :
    C.EvalInAlg M (evalNilpotentTrunc M hM S) ∧
      C.evalMatrix? M = some (evalNilpotentTrunc M hM S) := by
  have htrunc := (evalCircuitTruncSeries?_eq_some_iff C S).mp hC
  have hmap := NCDivCircuit.EvalInAlg.map_algHom (evalNilpotentTrunc M hM) htrunc
  have hvars : (fun i : Fin n => evalNilpotentTrunc M hM (var i : TruncNCSeries F n D)) = M := by
    funext i; exact evalNilpotentTrunc_var M hM i
  rw [hvars] at hmap
  exact ⟨hmap, (C.evalMatrix?_eq_some_iff M _).mpr hmap⟩

end TruncNCSeries

/-! ## Section 4: Non-Commutative `2 × 2` Block Matrix Schur-Complement Inversion -/

section SchurComplement

/-- Non-commutative Schur complement `S := D - C * A⁻¹ * B` of block `(A, B; C, D)` with
explicit inverse `AInv` of `A` over an arbitrary `[Ring R]`. -/
def schurComplement {α β R : Type*} [Fintype α] [Ring R]
    (AInv : Matrix α α R) (B : Matrix α β R) (C : Matrix β α R) (D : Matrix β β R) :
    Matrix β β R :=
  D - C * AInv * B

/-- Explicit non-commutative `2 × 2` block Schur-complement inverse:
`[[AInv + AInv * B * SInv * C * AInv, -AInv * B * SInv], [-SInv * C * AInv, SInv]]`. -/
def schurInvBlock {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Ring R] (AInv : Matrix α α R) (B : Matrix α β R) (C : Matrix β α R)
    (SInv : Matrix β β R) : Matrix (α ⊕ β) (α ⊕ β) R :=
  Matrix.fromBlocks
    (AInv + AInv * B * SInv * C * AInv)
    (-(AInv * B * SInv))
    (-(SInv * C * AInv))
    SInv

/-- Right inverse identity for non-commutative `2 × 2` block Schur-complement inversion over
an arbitrary `[Ring R]`: `[[A, B], [C, D]] * schurInvBlock AInv B C SInv = 1`. -/
theorem fromBlocks_mul_schurInvBlock {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Ring R]
    {A AInv : Matrix α α R} (B : Matrix α β R) (C : Matrix β α R) (D : Matrix β β R)
    {SInv : Matrix β β R}
    (hAA : A * AInv = 1)
    (hSS : schurComplement AInv B C D * SInv = 1) :
    Matrix.fromBlocks A B C D * schurInvBlock AInv B C SInv = 1 := by
  rw [schurInvBlock, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc
      A * (AInv + AInv * B * SInv * C * AInv) + B * -(SInv * C * AInv)
        = A * AInv + A * (AInv * B * SInv * C * AInv) - B * (SInv * C * AInv) := by
          rw [mul_add, Matrix.mul_neg, ← sub_eq_add_neg]
      _ = 1 + (A * AInv) * B * SInv * C * AInv - B * (SInv * C * AInv) := by
          simp only [← Matrix.mul_assoc, hAA]
      _ = 1 + B * (SInv * C * AInv) - B * (SInv * C * AInv) := by
          simp only [hAA, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := add_sub_cancel_right _ _
  · calc
      A * -(AInv * B * SInv) + B * SInv
        = -((A * AInv) * (B * SInv)) + B * SInv := by
          simp [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(B * SInv) + B * SInv := by rw [hAA, Matrix.one_mul]
      _ = 0 := neg_add_cancel _
  · calc
      C * (AInv + AInv * B * SInv * C * AInv) + D * -(SInv * C * AInv)
        = C * AInv + (C * AInv * B - D) * SInv * C * AInv := by
          simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]
          abel_nf
      _ = C * AInv - (schurComplement AInv B C D * SInv) * (C * AInv) := by
          have hsub : C * AInv * B - D = -schurComplement AInv B C D := by
            simp [schurComplement]
          rw [hsub, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, ← sub_eq_add_neg,
            Matrix.mul_assoc, Matrix.mul_assoc]
      _ = C * AInv - C * AInv := by rw [hSS, Matrix.one_mul]
      _ = 0 := sub_self _
  · calc
      C * -(AInv * B * SInv) + D * SInv
        = (D - C * AInv * B) * SInv := by
          simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]
          abel_nf
      _ = schurComplement AInv B C D * SInv := rfl
      _ = 1 := hSS

/-- Left inverse identity for non-commutative `2 × 2` block Schur-complement inversion over
an arbitrary `[Ring R]`: `schurInvBlock AInv B C SInv * [[A, B], [C, D]] = 1`. -/
theorem schurInvBlock_mul_fromBlocks {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Ring R]
    {A AInv : Matrix α α R} (B : Matrix α β R) (C : Matrix β α R) (D : Matrix β β R)
    {SInv : Matrix β β R}
    (hAA : AInv * A = 1)
    (hSS : SInv * schurComplement AInv B C D = 1) :
    schurInvBlock AInv B C SInv * Matrix.fromBlocks A B C D = 1 := by
  rw [schurInvBlock, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc
      (AInv + AInv * B * SInv * C * AInv) * A + -(AInv * B * SInv) * C
        = AInv * A + AInv * B * SInv * C * (AInv * A) - AInv * B * SInv * C := by
          simp only [add_mul, Matrix.neg_mul, Matrix.mul_assoc, ← sub_eq_add_neg]
      _ = 1 + AInv * B * SInv * C - AInv * B * SInv * C := by rw [hAA, mul_one]
      _ = 1 := add_sub_cancel_right _ _
  · calc
      (AInv + AInv * B * SInv * C * AInv) * B + -(AInv * B * SInv) * D
        = AInv * B + AInv * B * (SInv * (C * AInv * B - D)) := by
          simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel_nf
      _ = AInv * B - AInv * B * (SInv * schurComplement AInv B C D) := by
          have hsub : C * AInv * B - D = -schurComplement AInv B C D := by
            simp [schurComplement]
          rw [hsub, Matrix.mul_neg, Matrix.mul_neg, ← sub_eq_add_neg]
      _ = AInv * B - AInv * B := by rw [hSS, Matrix.mul_one]
      _ = 0 := sub_self _
  · calc
      -(SInv * C * AInv) * A + SInv * C
        = -(SInv * C * (AInv * A)) + SInv * C := by
          simp [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(SInv * C) + SInv * C := by rw [hAA, Matrix.mul_one]
      _ = 0 := neg_add_cancel _
  · calc
      -(SInv * C * AInv) * B + SInv * D
        = SInv * (D - C * AInv * B) := by
          simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel_nf
      _ = SInv * schurComplement AInv B C D := rfl
      _ = 1 := hSS

/-- Invertibility of `A` and `schurComplement AInv B C D` implies invertibility of
`Matrix.fromBlocks A B C D` over any ring `R`. -/
theorem schurInvBlock_isUnit {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Ring R]
    {A AInv : Matrix α α R} (B : Matrix α β R) (C : Matrix β α R) (D : Matrix β β R)
    {SInv : Matrix β β R}
    (hAA₁ : A * AInv = 1) (hAA₂ : AInv * A = 1)
    (hSS₁ : schurComplement AInv B C D * SInv = 1)
    (hSS₂ : SInv * schurComplement AInv B C D = 1) :
    IsUnit (Matrix.fromBlocks A B C D) :=
  ⟨⟨Matrix.fromBlocks A B C D, schurInvBlock AInv B C SInv,
    fromBlocks_mul_schurInvBlock B C D hAA₁ hSS₁,
    schurInvBlock_mul_fromBlocks B C D hAA₂ hSS₂⟩, rfl⟩

/-- Left block-shear matrix `[[1, 0], [-(C * AInv), 1]]`. -/
def shearLeft {α β R : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] [Ring R]
    (AInv : Matrix α α R) (C : Matrix β α R) : Matrix (α ⊕ β) (α ⊕ β) R :=
  Matrix.fromBlocks 1 0 (-(C * AInv)) 1

/-- Right block-shear matrix `[[1, -(AInv * B)], [0, 1]]`. -/
def shearRight {α β R : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] [Ring R]
    (AInv : Matrix α α R) (B : Matrix α β R) : Matrix (α ⊕ β) (α ⊕ β) R :=
  Matrix.fromBlocks 1 (-(AInv * B)) 0 1

/-- Two-sided inverse of `shearLeft AInv C` is `shearLeft (-AInv) C`. -/
lemma shearLeft_mul_inv {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Ring R]
    (AInv : Matrix α α R) (C : Matrix β α R) :
    shearLeft AInv C * shearLeft (-AInv) C = 1 ∧
      shearLeft (-AInv) C * shearLeft AInv C = 1 := by
  constructor <;>
  · rw [shearLeft, shearLeft, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> simp

/-- Two-sided inverse of `shearRight AInv B` is `shearRight (-AInv) B`. -/
lemma shearRight_mul_inv {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Ring R]
    (AInv : Matrix α α R) (B : Matrix α β R) :
    shearRight AInv B * shearRight (-AInv) B = 1 ∧
      shearRight (-AInv) B * shearRight AInv B = 1 := by
  constructor <;>
  · rw [shearRight, shearRight, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> simp

/-- Explicit non-commutative block-diagonalization via unit shears:
`shearLeft AInv C * [[A, B], [C, D]] * shearRight AInv B = [[A, 0], [0, schurComplement AInv B C D]]`. -/
theorem fromBlocks_shear_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Ring R]
    {A AInv : Matrix α α R} (B : Matrix α β R) (C : Matrix β α R) (D : Matrix β β R)
    (hAA₁ : A * AInv = 1) (hAA₂ : AInv * A = 1) :
    shearLeft AInv C * Matrix.fromBlocks A B C D * shearRight AInv B =
      Matrix.fromBlocks A 0 0 (schurComplement AInv B C D) := by
  have h1 : shearLeft AInv C * Matrix.fromBlocks A B C D =
      Matrix.fromBlocks A B 0 (schurComplement AInv B C D) := by
    rw [shearLeft, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · simp only [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_assoc, hAA₂, Matrix.mul_one, neg_add_cancel]
    · simp [schurComplement, sub_eq_add_neg, add_comm]
  rw [h1, shearRight, Matrix.fromBlocks_multiply]
  congr 1
  · simp
  · simp [← Matrix.mul_assoc, hAA₁]
  · simp
  · simp

/-- Upper-triangular `2 × 2` block inversion (`C = 0`): `[[A, B], [0, D]]` has two-sided inverse
`[[AInv, -(AInv * B * DInv)], [0, DInv]]`. -/
theorem upperBlockInv {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Ring R]
    {A AInv : Matrix α α R} (B : Matrix α β R) {D DInv : Matrix β β R}
    (hAA₁ : A * AInv = 1) (hAA₂ : AInv * A = 1)
    (hDD₁ : D * DInv = 1) (hDD₂ : DInv * D = 1) :
    Matrix.fromBlocks A B 0 D * Matrix.fromBlocks AInv (-(AInv * B * DInv)) 0 DInv = 1 ∧
      Matrix.fromBlocks AInv (-(AInv * B * DInv)) 0 DInv * Matrix.fromBlocks A B 0 D = 1 := by
  have hS : schurComplement AInv B (0 : Matrix β α R) D = D := by
    simp [schurComplement]
  have h1 := fromBlocks_mul_schurInvBlock B (0 : Matrix β α R) D hAA₁ (by rwa [hS])
  have h2 := schurInvBlock_mul_fromBlocks B (0 : Matrix β α R) D hAA₂ (by rwa [hS])
  simpa [schurInvBlock] using And.intro h1 h2

/-- Reindexing along `Equiv` preserves matrix multiplication. -/
lemma reindex_mul {α γ R : Type*} [Fintype α] [Fintype γ] [Semiring R]
    (e₁ : α ≃ γ) (M N : Matrix α α R) :
    Matrix.reindex e₁ e₁ M * Matrix.reindex e₁ e₁ N = Matrix.reindex e₁ e₁ (M * N) := by
  simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- Reindexing along `Equiv` preserves the identity matrix `1`. -/
lemma reindex_one {α γ R : Type*} [DecidableEq α] [DecidableEq γ] [Zero R] [One R]
    (e : α ≃ γ) : Matrix.reindex e e (1 : Matrix α α R) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.apply_eq_iff_eq]

/-- Transport of non-commutative `2 × 2` block Schur-complement inversion onto `Fin (m₁ + m₂)`
via `finSumFinEquiv`. -/
theorem reindexSchurInv {m₁ m₂ : Nat} {R : Type*} [Ring R]
    {A AInv : Matrix (Fin m₁) (Fin m₁) R}
    (B : Matrix (Fin m₁) (Fin m₂) R) (C : Matrix (Fin m₂) (Fin m₁) R)
    (D : Matrix (Fin m₂) (Fin m₂) R) {SInv : Matrix (Fin m₂) (Fin m₂) R}
    (hAA₁ : A * AInv = 1) (hAA₂ : AInv * A = 1)
    (hSS₁ : schurComplement AInv B C D * SInv = 1)
    (hSS₂ : SInv * schurComplement AInv B C D = 1) :
    let M : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) R :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)
    let MInv : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) R :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (schurInvBlock AInv B C SInv)
    M * MInv = 1 ∧ MInv * M = 1 := by
  refine ⟨?_, ?_⟩
  · rw [reindex_mul, fromBlocks_mul_schurInvBlock B C D hAA₁ hSS₁, reindex_one]
  · rw [reindex_mul, schurInvBlock_mul_fromBlocks B C D hAA₂ hSS₂, reindex_one]

end SchurComplement

end PNP.NonCommDivisionCircuitsCore

