/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Beame–Van den Broeck–Gribkoff–Suciu (2015): `FO²` Cell-Partition Domain Liftability

This module formalizes symmetric Weighted First-Order Model Counting (`WFOMC`) for the
two-variable first-order logic fragment `FO²` (both universal sentences `∀ x y, φ(x, y)` and
full Scott-normal-form sentences `(∀ x y, ψ(x, y)) ∧ (∀ r, ∀ x, ∃ y, χ_r(x, y))`) over any
commutative ring `R`, proving exact domain liftability via cell-partition multinomial sums:

1. **`FO²` Worlds, `1`-Types (Cells), `2`-Tables & Canonical Decomposition (`Section 1`):**
   - Defines relational `FO²` worlds `FO2World n u b` over finite domain `Fin n` with `u` unary
     and `b` binary predicates, `1`-types (cells) `CellType u b` (`card = 2 ^ (u + b)`),
     directed off-diagonal `2`-tables `PairTable b` (`card = 4 ^ b`), and the exact world
     decomposition equivalence `fo2WorldEquivCellAndPairs`.

2. **Quantifier-Free `FO²` Matrix Semantics & Cell-Pair Factoring (`Section 2`):**
   - Defines `FO2Matrix u b` with equality, unary/binary atoms, and Boolean connectives,
     proving exact diagonal (`eval_diag_eq`) and off-diagonal (`eval_offDiag_eq`) locality and
     the complete characterization `fo2_universal_iff_cell_and_pair`.

3. **Cell-Partition Multinomial Sum & Polynomial Domain Liftability (`Section 3`):**
   - Proves symmetric world-weight decomposition (`fo2WorldWeight_eq_cell_mul_pairs`),
     pair-factor symmetry (`pairFactor_symm`), and cell-assignment factorization
     (`wfomcFO2_eq_sum_cellAssign`).
   - Proves the exact histogram-fiber multinomial identity (`card_fun_with_hist`) via bijection
     counting `α ≃ Σ b, Fin (k b)` and `Nat.multinomial_spec`.
   - Proves the master cell-partition multinomial theorem (`wfomcFO2_eq_multinomial_sum`):
     `wfomcFO2 n φ wt = ∑ k ∈ cellCompositions n u b, (Nat.multinomial Finset.univ k : R) *
       cellConfigWeight φ wt k`.
   - Proves exact stars-and-bars cardinality (`card_cellCompositions_eq_choose`) and the
     polynomial-in-`n` complexity bound (`card_cellCompositions_le_poly`:
     `(cellCompositions n u b).card ≤ (n + 1) ^ (2 ^ (u + b) - 1)`), establishing domain
     liftability for universal `FO²` (independent of `n` in exponent).

4. **Full Scott-Normal-Form `FO²` via Negative-Weight Skolemization (`Section 4`):**
   - Formalizes `wfomcFO2Scott n ψ χ wt` for `∀ x y, ψ(x, y)` conjoined with `m` existential
     constraints `∀ r : Fin m, ∀ x, ∃ y, χ_r(x, y)`.
   - Constructs `skolemMatrix ψ χ : FO2Matrix (u + m) b` and `skolemWeight wt` assigning
     `uPos = -1, uNeg = 1` to the `m` auxiliary unary Skolem predicates, and proves the exact
     inclusion-exclusion cancellation identity `wfomcFO2Scott_eq_universal_skolem` over any
     commutative ring `R`, yielding full `FO²` domain liftability
     (`fo2_scott_domain_liftable_multinomial`) with at most `(n + 1) ^ (2 ^ (u + m + b) - 1)`
     cell-partition summands.

## References

- P. Beame, G. Van den Broeck, E. Gribkoff, and D. Suciu, *Symmetric Weighted First-Order Model
  Counting*, *PODS 2015*, pp. 313–328 (2015), `doi:10.1145/2745754.2745760`.
- O. Kuželka, *Weighted First-Order Model Counting in the Two-Variable Fragment With Counting
  Quantifiers*, *Journal of Artificial Intelligence Research* **70**:1281–1307 (2021),
  `doi:10.1613/jair.1.12320`.
- M. Richardson and P. Domingos, *Markov Logic Networks*, *Machine Learning* **62**(1–2):107–136
  (2006), `doi:10.1007/s10994-006-5833-1`.
-/

set_option autoImplicit false

namespace PNP.BVGS15FO2CellPartitionLiftCore

open scoped BigOperators Nat

/-! ## Section 1: `FO²` Worlds, `1`-Types (Cells), `2`-Tables & World Decomposition -/

/-- A relational `FO²` world on finite domain `Fin n` with `u` unary predicates and `b` binary
predicates. -/
@[ext]
structure FO2World (n u b : ℕ) where
  -- Truth values of unary predicates `U_i(x)`.
  uVal : Fin u → Fin n → Bool
  -- Truth values of binary predicates `B_j(x, y)`.
  bVal : Fin b → Fin n → Fin n → Bool
deriving DecidableEq

/-- Equivalence between `FO2World n u b` and the raw product of unary and binary tables. -/
def fo2WorldEquivProd (n u b : ℕ) :
    FO2World n u b ≃ (Fin u → Fin n → Bool) × (Fin b → Fin n → Fin n → Bool) where
  toFun W := (W.uVal, W.bVal)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n u b : ℕ) : Fintype (FO2World n u b) :=
  Fintype.ofEquiv _ (fo2WorldEquivProd n u b).symm

/-- A `1`-type (cell) of a domain element `x`: its truth assignment on all `u` unary predicates
`U_i(x)` and all `b` reflexive binary atoms `B_j(x, x)`. -/
@[ext]
structure CellType (u b : ℕ) where
  -- Truth values of `U_i(x)`.
  uBits : Fin u → Bool
  -- Truth values of reflexive atoms `B_j(x, x)`.
  rBits : Fin b → Bool
deriving DecidableEq

/-- Equivalence between `CellType u b` and `(Fin u → Bool) × (Fin b → Bool)`. -/
def cellTypeEquivProd (u b : ℕ) :
    CellType u b ≃ (Fin u → Bool) × (Fin b → Bool) where
  toFun τ := (τ.uBits, τ.rBits)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (u b : ℕ) : Fintype (CellType u b) :=
  Fintype.ofEquiv _ (cellTypeEquivProd u b).symm

/-- Exact cardinality of `CellType u b`: there are `2 ^ (u + b)` possible `1`-types, strictly
independent of the domain size `n`. -/
theorem card_cellType (u b : ℕ) : Fintype.card (CellType u b) = 2 ^ (u + b) := by
  rw [Fintype.card_congr (cellTypeEquivProd u b)]
  simp [Fintype.card_bool, Fintype.card_fin, pow_add]

/-- A directed `2`-table on an ordered pair `(x, y)` (`x < y`), recording `B_j(x, y)` (`fwd`)
and `B_j(y, x)` (`bwd`) for every binary predicate `j : Fin b`. -/
@[ext]
structure PairTable (b : ℕ) where
  -- Forward directed edges `B_j(x, y)`.
  fwd : Fin b → Bool
  -- Backward directed edges `B_j(y, x)`.
  bwd : Fin b → Bool
deriving DecidableEq

/-- Equivalence between `PairTable b` and `(Fin b → Bool) × (Fin b → Bool)`. -/
def pairTableEquivProd (b : ℕ) :
    PairTable b ≃ (Fin b → Bool) × (Fin b → Bool) where
  toFun e := (e.fwd, e.bwd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (b : ℕ) : Fintype (PairTable b) :=
  Fintype.ofEquiv _ (pairTableEquivProd b).symm

/-- Exact cardinality of `PairTable b`: there are `4 ^ b` directed `2`-tables. -/
theorem card_pairTable (b : ℕ) : Fintype.card (PairTable b) = 4 ^ b := by
  rw [Fintype.card_congr (pairTableEquivProd b)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← mul_pow]
  rfl

/-- Swap the orientation of a directed `2`-table (`(B(x, y), B(y, x)) ↦ (B(y, x), B(x, y))`). -/
def PairTable.swap {b : ℕ} (e : PairTable b) : PairTable b :=
  ⟨e.bwd, e.fwd⟩

/-- Swapping a `2`-table twice is the identity. -/
theorem PairTable.swap_swap {b : ℕ} (e : PairTable b) : e.swap.swap = e := rfl

/-- Involution equivalence `PairTable.swap` on `PairTable b`. -/
def pairTableSwapEquiv (b : ℕ) : PairTable b ≃ PairTable b where
  toFun := PairTable.swap
  invFun := PairTable.swap
  left_inv := PairTable.swap_swap
  right_inv := PairTable.swap_swap

/-- Strictly ordered pairs `(x, y)` of domain elements with `x < y`. -/
abbrev OrderedPair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- The `1`-type (cell) of domain element `x` in world `W`. -/
def cellOf {n u b : ℕ} (W : FO2World n u b) (x : Fin n) : CellType u b :=
  ⟨fun i => W.uVal i x, fun j => W.bVal j x x⟩

/-- The directed `2`-table between elements `x` and `y` in world `W`. -/
def pairTableOf {n u b : ℕ} (W : FO2World n u b) (x y : Fin n) : PairTable b :=
  ⟨fun j => W.bVal j x y, fun j => W.bVal j y x⟩

/-- Swapping the order of `x` and `y` swaps `pairTableOf`. -/
theorem pairTableOf_swap {n u b : ℕ} (W : FO2World n u b) (x y : Fin n) :
    (pairTableOf W x y).swap = pairTableOf W y x := rfl

/-- Reconstruct an `FO2World n u b` from a cell assignment `κ : Fin n → CellType u b` and
off-diagonal pair tables `E : OrderedPair n → PairTable b`. -/
def worldOfCellAndPairs {n u b : ℕ}
    (κ : Fin n → CellType u b) (E : OrderedPair n → PairTable b) : FO2World n u b where
  uVal i x := (κ x).uBits i
  bVal j x y :=
    if h : x = y then (κ x).rBits j
    else if hlt : x < y then (E ⟨(x, y), hlt⟩).fwd j
    else (E ⟨(y, x), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩).bwd j

/-- **Canonical Cell-and-Pair World Equivalence (`fo2WorldEquivCellAndPairs`):**
Every relational `FO²` world on `Fin n` decomposes uniquely into its cell assignment
`κ : Fin n → CellType u b` and its independent off-diagonal `2`-tables
`E : OrderedPair n → PairTable b`. -/
def fo2WorldEquivCellAndPairs (n u b : ℕ) :
    FO2World n u b ≃ (Fin n → CellType u b) × (OrderedPair n → PairTable b) where
  toFun W := (cellOf W, fun p => pairTableOf W p.1.1 p.1.2)
  invFun p := worldOfCellAndPairs p.1 p.2
  left_inv W := by
    apply FO2World.ext
    · funext i x; rfl
    · funext j x y
      dsimp only [worldOfCellAndPairs, cellOf, pairTableOf]
      by_cases hxy : x = y
      · subst hxy; simp
      · by_cases hlt : x < y
        · simp [hxy, hlt]
        · simp [hxy, hlt]
  right_inv p := by
    rcases p with ⟨κ, E⟩
    apply Prod.ext
    · funext x
      apply CellType.ext
      · funext i; rfl
      · funext j; simp [worldOfCellAndPairs, cellOf]
    · funext q
      apply PairTable.ext
      · funext j
        have hne : q.1.1 ≠ q.1.2 := ne_of_lt q.2
        simp [worldOfCellAndPairs, pairTableOf, hne, q.2]
      · funext j
        have hne : q.1.2 ≠ q.1.1 := ne_of_gt q.2
        have hnot : ¬ (q.1.2 < q.1.1) := not_lt.mpr (le_of_lt q.2)
        simp [worldOfCellAndPairs, pairTableOf, hne, hnot]

/-! ## Section 2: Quantifier-Free `FO²` Matrix Syntax, Semantics & Cell-Pair Factoring -/

/-- Quantifier-free two-variable relational formula over variables `x, y`, `u` unary predicates,
and `b` binary predicates. -/
inductive FO2Matrix (u b : ℕ) : Type
  -- Logical truth `⊤`.
  | tt
  -- Logical falsehood `⊥`.
  | ff
  -- Equality atom `x = y`.
  | eqXY
  -- Unary atom `U_i(x)`.
  | uAtomX (i : Fin u)
  -- Unary atom `U_i(y)`.
  | uAtomY (i : Fin u)
  -- Reflexive binary atom `B_j(x, x)`.
  | bAtomXX (j : Fin b)
  -- Reflexive binary atom `B_j(y, y)`.
  | bAtomYY (j : Fin b)
  -- Binary atom `B_j(x, y)`.
  | bAtomXY (j : Fin b)
  -- Binary atom `B_j(y, x)`.
  | bAtomYX (j : Fin b)
  -- Negation `¬ φ`.
  | neg (φ : FO2Matrix u b)
  -- Conjunction `φ ∧ ψ`.
  | and (φ ψ : FO2Matrix u b)
  -- Disjunction `φ ∨ ψ`.
  | or (φ ψ : FO2Matrix u b)
  -- Implication `φ → ψ`.
  | imp (φ ψ : FO2Matrix u b)
  -- Biconditional `φ ↔ ψ`.
  | iff (φ ψ : FO2Matrix u b)
deriving DecidableEq

/-- Evaluate an `FO2Matrix u b` at domain pair `(x, y)` in world `W`. -/
def FO2Matrix.eval {n u b : ℕ} : FO2Matrix u b → FO2World n u b → Fin n → Fin n → Bool
  | .tt, _, _, _ => true
  | .ff, _, _, _ => false
  | .eqXY, _, x, y => decide (x = y)
  | .uAtomX i, W, x, _ => W.uVal i x
  | .uAtomY i, W, _, y => W.uVal i y
  | .bAtomXX j, W, x, _ => W.bVal j x x
  | .bAtomYY j, W, _, y => W.bVal j y y
  | .bAtomXY j, W, x, y => W.bVal j x y
  | .bAtomYX j, W, x, y => W.bVal j y x
  | .neg φ, W, x, y => !(φ.eval W x y)
  | .and φ ψ, W, x, y => φ.eval W x y && ψ.eval W x y
  | .or φ ψ, W, x, y => φ.eval W x y || ψ.eval W x y
  | .imp φ ψ, W, x, y => !(φ.eval W x y) || ψ.eval W x y
  | .iff φ ψ, W, x, y => decide (φ.eval W x y = ψ.eval W x y)

/-- Local diagonal evaluation of `φ(x, x)` depending solely on the `1`-type `τ = cellOf W x`. -/
def FO2Matrix.evalDiag {u b : ℕ} : FO2Matrix u b → CellType u b → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .eqXY, _ => true
  | .uAtomX i, τ => τ.uBits i
  | .uAtomY i, τ => τ.uBits i
  | .bAtomXX j, τ => τ.rBits j
  | .bAtomYY j, τ => τ.rBits j
  | .bAtomXY j, τ => τ.rBits j
  | .bAtomYX j, τ => τ.rBits j
  | .neg φ, τ => !(φ.evalDiag τ)
  | .and φ ψ, τ => φ.evalDiag τ && ψ.evalDiag τ
  | .or φ ψ, τ => φ.evalDiag τ || ψ.evalDiag τ
  | .imp φ ψ, τ => !(φ.evalDiag τ) || ψ.evalDiag τ
  | .iff φ ψ, τ => decide (φ.evalDiag τ = ψ.evalDiag τ)

/-- Local off-diagonal evaluation of `φ(x, y)` (for `x ≠ y`) depending solely on `τ₁ = cellOf W x`,
`τ₂ = cellOf W y`, and the directed `2`-table `e = pairTableOf W x y`. -/
def FO2Matrix.evalOffDiag {u b : ℕ} :
    FO2Matrix u b → CellType u b → CellType u b → PairTable b → Bool
  | .tt, _, _, _ => true
  | .ff, _, _, _ => false
  | .eqXY, _, _, _ => false
  | .uAtomX i, τ₁, _, _ => τ₁.uBits i
  | .uAtomY i, _, τ₂, _ => τ₂.uBits i
  | .bAtomXX j, τ₁, _, _ => τ₁.rBits j
  | .bAtomYY j, _, τ₂, _ => τ₂.rBits j
  | .bAtomXY j, _, _, e => e.fwd j
  | .bAtomYX j, _, _, e => e.bwd j
  | .neg φ, τ₁, τ₂, e => !(φ.evalOffDiag τ₁ τ₂ e)
  | .and φ ψ, τ₁, τ₂, e => φ.evalOffDiag τ₁ τ₂ e && ψ.evalOffDiag τ₁ τ₂ e
  | .or φ ψ, τ₁, τ₂, e => φ.evalOffDiag τ₁ τ₂ e || ψ.evalOffDiag τ₁ τ₂ e
  | .imp φ ψ, τ₁, τ₂, e => !(φ.evalOffDiag τ₁ τ₂ e) || ψ.evalOffDiag τ₁ τ₂ e
  | .iff φ ψ, τ₁, τ₂, e => decide (φ.evalOffDiag τ₁ τ₂ e = ψ.evalOffDiag τ₁ τ₂ e)

/-- Exact diagonal locality: `φ.eval W x x = φ.evalDiag (cellOf W x)`. -/
theorem FO2Matrix.eval_diag_eq {n u b : ℕ} (φ : FO2Matrix u b) (W : FO2World n u b) (x : Fin n) :
    φ.eval W x x = φ.evalDiag (cellOf W x) := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | eqXY => simp [FO2Matrix.eval, FO2Matrix.evalDiag]
  | uAtomX _ => rfl
  | uAtomY _ => rfl
  | bAtomXX _ => rfl
  | bAtomYY _ => rfl
  | bAtomXY _ => rfl
  | bAtomYX _ => rfl
  | neg _ ih => simp [FO2Matrix.eval, FO2Matrix.evalDiag, ih]
  | and _ _ ih1 ih2 => simp [FO2Matrix.eval, FO2Matrix.evalDiag, ih1, ih2]
  | or _ _ ih1 ih2 => simp [FO2Matrix.eval, FO2Matrix.evalDiag, ih1, ih2]
  | imp _ _ ih1 ih2 => simp [FO2Matrix.eval, FO2Matrix.evalDiag, ih1, ih2]
  | iff _ _ ih1 ih2 => simp [FO2Matrix.eval, FO2Matrix.evalDiag, ih1, ih2]

/-- Exact off-diagonal locality: for `x ≠ y`,
`φ.eval W x y = φ.evalOffDiag (cellOf W x) (cellOf W y) (pairTableOf W x y)`. -/
theorem FO2Matrix.eval_offDiag_eq {n u b : ℕ} (φ : FO2Matrix u b) (W : FO2World n u b)
    {x y : Fin n} (hne : x ≠ y) :
    φ.eval W x y = φ.evalOffDiag (cellOf W x) (cellOf W y) (pairTableOf W x y) := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | eqXY => simp [FO2Matrix.eval, FO2Matrix.evalOffDiag, hne]
  | uAtomX _ => rfl
  | uAtomY _ => rfl
  | bAtomXX _ => rfl
  | bAtomYY _ => rfl
  | bAtomXY _ => rfl
  | bAtomYX _ => rfl
  | neg _ ih => simp [FO2Matrix.eval, FO2Matrix.evalOffDiag, ih]
  | and _ _ ih1 ih2 => simp [FO2Matrix.eval, FO2Matrix.evalOffDiag, ih1, ih2]
  | or _ _ ih1 ih2 => simp [FO2Matrix.eval, FO2Matrix.evalOffDiag, ih1, ih2]
  | imp _ _ ih1 ih2 => simp [FO2Matrix.eval, FO2Matrix.evalOffDiag, ih1, ih2]
  | iff _ _ ih1 ih2 => simp [FO2Matrix.eval, FO2Matrix.evalOffDiag, ih1, ih2]

/-- Validity of a `1`-type `τ` for universal `FO²` matrix `φ`: `φ(x, x)` holds on `τ`. -/
def cellValid {u b : ℕ} (φ : FO2Matrix u b) (τ : CellType u b) : Prop :=
  φ.evalDiag τ = true

instance {u b : ℕ} (φ : FO2Matrix u b) (τ : CellType u b) : Decidable (cellValid φ τ) :=
  inferInstanceAs (Decidable (φ.evalDiag τ = true))

/-- Validity of an unordered pair's `2`-table `e` between cells `τ₁, τ₂`: both `φ(x, y)` and
`φ(y, x)` hold. -/
def pairValid {u b : ℕ} (φ : FO2Matrix u b) (τ₁ τ₂ : CellType u b) (e : PairTable b) : Prop :=
  φ.evalOffDiag τ₁ τ₂ e = true ∧ φ.evalOffDiag τ₂ τ₁ e.swap = true

instance {u b : ℕ} (φ : FO2Matrix u b) (τ₁ τ₂ : CellType u b) (e : PairTable b) :
    Decidable (pairValid φ τ₁ τ₂ e) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Symmetry of `pairValid` under swapping `(τ₁, τ₂)` and `e.swap`. -/
theorem pairValid_symm {u b : ℕ} (φ : FO2Matrix u b) (τ₁ τ₂ : CellType u b) (e : PairTable b) :
    pairValid φ τ₁ τ₂ e ↔ pairValid φ τ₂ τ₁ e.swap := by
  unfold pairValid
  rw [PairTable.swap_swap, and_comm]

/-- **Universal `FO²` Cell-and-Pair Characterization (`fo2_universal_iff_cell_and_pair`):**
A world `W` satisfies `∀ x y, φ.eval W x y = true` iff every element has a valid cell
`cellValid φ (cellOf W x)` and every strictly ordered pair `x < y` has a valid `2`-table
`pairValid φ (cellOf W x) (cellOf W y) (pairTableOf W x y)`. -/
theorem fo2_universal_iff_cell_and_pair {n u b : ℕ} (φ : FO2Matrix u b) (W : FO2World n u b) :
    (∀ x y : Fin n, φ.eval W x y = true) ↔
    (∀ x : Fin n, cellValid φ (cellOf W x)) ∧
    (∀ p : OrderedPair n,
      pairValid φ (cellOf W p.1.1) (cellOf W p.1.2) (pairTableOf W p.1.1 p.1.2)) := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun p => ?_⟩
    · unfold cellValid; rw [← φ.eval_diag_eq W x]; exact h x x
    · refine ⟨?_, ?_⟩
      · rw [← φ.eval_offDiag_eq W (ne_of_lt p.2)]; exact h p.1.1 p.1.2
      · rw [pairTableOf_swap, ← φ.eval_offDiag_eq W (ne_of_gt p.2)]; exact h p.1.2 p.1.1
  · rintro ⟨hcell, hpair⟩ x y
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · rw [φ.eval_offDiag_eq W (ne_of_lt hlt)]
      exact (hpair ⟨(x, y), hlt⟩).1
    · rw [φ.eval_diag_eq W x]
      exact hcell x
    · rw [φ.eval_offDiag_eq W (ne_of_gt hgt), ← pairTableOf_swap]
      exact (hpair ⟨(y, x), hgt⟩).2

/-! ## Section 3: Symmetric Weights, Cell-Partition Multinomial Sum & Domain Liftability -/

/-- Symmetric per-predicate weights for an `FO²` vocabulary `(u, b)` over a commutative semiring
or ring `R`. -/
structure FO2SymWeight (u b : ℕ) (R : Type*) where
  -- Positive weights for unary predicates `U_i`.
  uPos : Fin u → R
  -- Negative weights for unary predicates `U_i`.
  uNeg : Fin u → R
  -- Positive weights for binary predicates `B_j`.
  bPos : Fin b → R
  -- Negative weights for binary predicates `B_j`.
  bNeg : Fin b → R

/-- Total symmetric weight of an `FO²` world `W` under `wt : FO2SymWeight u b R`. -/
def fo2WorldWeight {n u b : ℕ} {R : Type*} [CommSemiring R]
    (wt : FO2SymWeight u b R) (W : FO2World n u b) : R :=
  (∏ i : Fin u, ∏ x : Fin n, if W.uVal i x then wt.uPos i else wt.uNeg i) *
  (∏ j : Fin b, ∏ x : Fin n, ∏ y : Fin n, if W.bVal j x y then wt.bPos j else wt.bNeg j)

/-- Symmetric weight contributed by a single element's `1`-type `τ` (all unary atoms `U_i(x)`
and reflexive binary atoms `B_j(x, x)`). -/
def cellWeight {u b : ℕ} {R : Type*} [CommSemiring R]
    (wt : FO2SymWeight u b R) (τ : CellType u b) : R :=
  (∏ i : Fin u, if τ.uBits i then wt.uPos i else wt.uNeg i) *
  (∏ j : Fin b, if τ.rBits j then wt.bPos j else wt.bNeg j)

/-- Symmetric weight contributed by an off-diagonal `2`-table `e` (both `B_j(x, y)` and
`B_j(y, x)` for all `j : Fin b`). -/
def pairWeight {u b : ℕ} {R : Type*} [CommSemiring R]
    (wt : FO2SymWeight u b R) (e : PairTable b) : R :=
  ∏ j : Fin b,
    (if e.fwd j then wt.bPos j else wt.bNeg j) *
    (if e.bwd j then wt.bPos j else wt.bNeg j)

/-- `pairWeight` is invariant under `PairTable.swap`. -/
theorem pairWeight_swap {u b : ℕ} {R : Type*} [CommSemiring R]
    (wt : FO2SymWeight u b R) (e : PairTable b) :
    pairWeight wt e.swap = pairWeight wt e := by
  unfold pairWeight PairTable.swap
  refine Finset.prod_congr rfl fun j _ => mul_comm _ _

/-- Product over all ordered pairs `(x, y) ∈ Fin n × Fin n` splits into diagonal `(x, x)` and
paired off-diagonal `(x, y), (y, x)` for `x < y`. -/
private theorem prod_fin_sq_split {n : ℕ} {R : Type*} [CommSemiring R] (f : Fin n → Fin n → R) :
    (∏ x : Fin n, ∏ y : Fin n, f x y) =
      (∏ x : Fin n, f x x) * (∏ p : OrderedPair n, f p.1.1 p.1.2 * f p.1.2 p.1.1) := by
  have hsq : (∏ x : Fin n, ∏ y : Fin n, f x y) = ∏ p : Fin n × Fin n, f p.1 p.2 :=
    (Fintype.prod_prod_type fun p : Fin n × Fin n => f p.1 p.2).symm
  rw [hsq]
  let diag : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 = p.2
  let ltSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let gtSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2 < p.1
  have hdisj1 : Disjoint diag ltSet := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    exact (ne_of_lt h2) h1
  have hdisj2 : Disjoint (diag ∪ ltSet) gtSet := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hgt := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with h1 | h2
    · exact (ne_of_gt hgt) (Finset.mem_filter.mp h1).2
    · exact (not_lt.mpr (le_of_lt (Finset.mem_filter.mp h2).2)) hgt
  have huniv : diag ∪ ltSet ∪ gtSet = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      diag, ltSet, gtSet]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inl (Or.inl heq)
    · exact Or.inr hgt
  rw [← huniv, Finset.prod_union hdisj2, Finset.prod_union hdisj1, mul_assoc]
  have hdiag : ∏ p ∈ diag, f p.1 p.2 = ∏ x : Fin n, f x x := by
    refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      have e1 := (Finset.mem_filter.mp hp₁).2
      have e2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext h (e1.symm.trans (h.trans e2))
    · intro x _
      exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp
      have e := (Finset.mem_filter.mp hp).2
      rw [e]
  have hlt_eq : ∏ p ∈ ltSet, f p.1 p.2 = ∏ p : OrderedPair n, f p.1.1 p.1.2 := by
    refine Finset.prod_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
    · intro q _; exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩
    · intro _ _; rfl
  have hgt_eq : ∏ p ∈ gtSet, f p.1 p.2 = ∏ p : OrderedPair n, f p.1.2 p.1.1 := by
    refine Finset.prod_bij (fun p hp => ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h
      have hval := congrArg Subtype.val h
      exact Prod.ext (congrArg Prod.snd hval) (congrArg Prod.fst hval)
    · intro q _
      exact ⟨(q.1.2, q.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩,
        Subtype.ext (Prod.ext rfl rfl)⟩
    · intro _ _; rfl
  rw [hdiag, hlt_eq, hgt_eq, ← Finset.prod_mul_distrib]

/-- **World Weight Decomposition (`fo2WorldWeight_eq_cell_mul_pairs`):**
Every symmetric `FO²` world weight factors cleanly into the product of `1`-type cell weights
and the product of independent off-diagonal `2`-table weights. -/
theorem fo2WorldWeight_eq_cell_mul_pairs {n u b : ℕ} {R : Type*} [CommSemiring R]
    (wt : FO2SymWeight u b R) (W : FO2World n u b) :
    fo2WorldWeight wt W =
      (∏ x : Fin n, cellWeight wt (cellOf W x)) *
      (∏ p : OrderedPair n, pairWeight wt (pairTableOf W p.1.1 p.1.2)) := by
  unfold fo2WorldWeight cellWeight pairWeight cellOf pairTableOf
  have hbin :
      (∏ j : Fin b, ∏ x : Fin n, ∏ y : Fin n, if W.bVal j x y then wt.bPos j else wt.bNeg j) =
      (∏ x : Fin n, ∏ j : Fin b, if W.bVal j x x then wt.bPos j else wt.bNeg j) *
      (∏ p : OrderedPair n, ∏ j : Fin b,
        (if W.bVal j p.1.1 p.1.2 then wt.bPos j else wt.bNeg j) *
        (if W.bVal j p.1.2 p.1.1 then wt.bPos j else wt.bNeg j)) := by
    have hsplit : ∀ j : Fin b,
        (∏ x : Fin n, ∏ y : Fin n, if W.bVal j x y then wt.bPos j else wt.bNeg j) =
        (∏ x : Fin n, if W.bVal j x x then wt.bPos j else wt.bNeg j) *
        (∏ p : OrderedPair n,
          (if W.bVal j p.1.1 p.1.2 then wt.bPos j else wt.bNeg j) *
          (if W.bVal j p.1.2 p.1.1 then wt.bPos j else wt.bNeg j)) :=
      fun j => prod_fin_sq_split (fun x y => if W.bVal j x y then wt.bPos j else wt.bNeg j)
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib]
    congr 1
    · exact Finset.prod_comm
    · exact Finset.prod_comm
  rw [hbin, Finset.prod_mul_distrib, Finset.prod_comm (s := (Finset.univ : Finset (Fin u)))]
  ring

/-- Local pair factor `pairFactor φ wt τ₁ τ₂`: sum of `pairWeight wt e` over all valid `2`-tables
`e : PairTable b` compatible with cells `τ₁` and `τ₂`. -/
def pairFactor {u b : ℕ} {R : Type*} [CommSemiring R]
    (φ : FO2Matrix u b) (wt : FO2SymWeight u b R) (τ₁ τ₂ : CellType u b) : R :=
  ∑ e : PairTable b, if pairValid φ τ₁ τ₂ e then pairWeight wt e else 0

/-- Symmetry of `pairFactor` in its two `1`-type arguments (`pairFactor φ wt τ₁ τ₂ =
pairFactor φ wt τ₂ τ₁`). -/
theorem pairFactor_symm {u b : ℕ} {R : Type*} [CommSemiring R]
    (φ : FO2Matrix u b) (wt : FO2SymWeight u b R) (τ₁ τ₂ : CellType u b) :
    pairFactor φ wt τ₁ τ₂ = pairFactor φ wt τ₂ τ₁ := by
  unfold pairFactor
  refine Fintype.sum_equiv (pairTableSwapEquiv b) _ _ fun e => ?_
  dsimp only [pairTableSwapEquiv, Equiv.coe_fn_mk]
  rw [pairWeight_swap]
  exact if_congr (pairValid_symm φ τ₁ τ₂ e) rfl rfl

/-- Symmetric `WFOMC` of a universal `FO²` sentence `∀ x y, φ(x, y)` on domain `Fin n` over
commutative semiring `R`. -/
def wfomcFO2 (n : ℕ) {u b : ℕ} {R : Type*} [CommSemiring R]
    (φ : FO2Matrix u b) (wt : FO2SymWeight u b R) : R :=
  ∑ W : FO2World n u b, if ∀ x y : Fin n, φ.eval W x y = true then fo2WorldWeight wt W else 0

/-- **Cell-Assignment Factorization (`wfomcFO2_eq_sum_cellAssign`):**
Summing over all `FO²` worlds satisfying `∀ x y, φ(x, y)` factors identically into an outer sum
over cell assignments `κ : Fin n → CellType u b` and an inner product of local cell weights and
`pairFactor` terms over all `n(n-1)/2` unordered domain pairs. -/
theorem wfomcFO2_eq_sum_cellAssign (n : ℕ) {u b : ℕ} {R : Type*} [CommSemiring R]
    (φ : FO2Matrix u b) (wt : FO2SymWeight u b R) :
    wfomcFO2 n φ wt =
      ∑ κ : Fin n → CellType u b,
        (∏ x : Fin n, if cellValid φ (κ x) then cellWeight wt (κ x) else 0) *
        (∏ p : OrderedPair n, pairFactor φ wt (κ p.1.1) (κ p.1.2)) := by
  unfold wfomcFO2
  rw [Fintype.sum_equiv (fo2WorldEquivCellAndPairs n u b)
    (fun W => if ∀ x y : Fin n, φ.eval W x y = true then fo2WorldWeight wt W else 0)
    (fun q =>
      if (∀ x : Fin n, cellValid φ (q.1 x)) ∧
         (∀ p : OrderedPair n, pairValid φ (q.1 p.1.1) (q.1 p.1.2) (q.2 p))
      then (∏ x : Fin n, cellWeight wt (q.1 x)) * (∏ p : OrderedPair n, pairWeight wt (q.2 p))
      else 0)
    (fun W =>
      if_congr (fo2_universal_iff_cell_and_pair φ W)
        (fo2WorldWeight_eq_cell_mul_pairs wt W) rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun κ _ => ?_
  by_cases hcell : ∀ x : Fin n, cellValid φ (κ x)
  · have hcellProd : (∏ x : Fin n, if cellValid φ (κ x) then cellWeight wt (κ x) else 0) =
        ∏ x : Fin n, cellWeight wt (κ x) :=
      Finset.prod_congr rfl fun x _ => by simp [hcell x]
    rw [hcellProd]
    have hinner :
        (∑ E : OrderedPair n → PairTable b,
          if (∀ x : Fin n, cellValid φ (κ x)) ∧
             (∀ p : OrderedPair n, pairValid φ (κ p.1.1) (κ p.1.2) (E p))
          then (∏ x : Fin n, cellWeight wt (κ x)) * (∏ p : OrderedPair n, pairWeight wt (E p))
          else 0) =
        (∏ x : Fin n, cellWeight wt (κ x)) *
          ∑ E : OrderedPair n → PairTable b,
            ∏ p : OrderedPair n,
              if pairValid φ (κ p.1.1) (κ p.1.2) (E p) then pairWeight wt (E p) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun E _ => ?_
      by_cases hE : ∀ p : OrderedPair n, pairValid φ (κ p.1.1) (κ p.1.2) (E p)
      · have hP : (∏ p : OrderedPair n,
            if pairValid φ (κ p.1.1) (κ p.1.2) (E p) then pairWeight wt (E p) else 0) =
            ∏ p : OrderedPair n, pairWeight wt (E p) :=
          Finset.prod_congr rfl fun p _ => by simp [hE p]
        rw [hP]
        simp [hcell, hE]
      · push Not at hE
        obtain ⟨p₀, hp₀⟩ := hE
        have hP : (∏ p : OrderedPair n,
            if pairValid φ (κ p.1.1) (κ p.1.2) (E p) then pairWeight wt (E p) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hp₀])
        have hnotAll : ¬ ∀ p : OrderedPair n, pairValid φ (κ p.1.1) (κ p.1.2) (E p) :=
          fun hall => hp₀ (hall p₀)
        rw [hP, mul_zero, ite_eq_right_iff]
        intro h
        exact False.elim (hnotAll h.2)
    rw [hinner]
    congr 1
    unfold pairFactor
    exact (Fintype.prod_sum fun (p : OrderedPair n) (e : PairTable b) =>
      if pairValid φ (κ p.1.1) (κ p.1.2) e then pairWeight wt e else 0).symm
  · push Not at hcell
    obtain ⟨x₀, hx₀⟩ := hcell
    have hzeroL : (∑ E : OrderedPair n → PairTable b,
        if (∀ x : Fin n, cellValid φ (κ x)) ∧
           (∀ p : OrderedPair n, pairValid φ (κ p.1.1) (κ p.1.2) (E p))
        then (∏ x : Fin n, cellWeight wt (κ x)) * (∏ p : OrderedPair n, pairWeight wt (E p))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun E _ => ?_
      have hnotAll : ¬ ∀ x : Fin n, cellValid φ (κ x) := fun hall => hx₀ (hall x₀)
      simp [hnotAll]
    have hzeroR : (∏ x : Fin n, if cellValid φ (κ x) then cellWeight wt (κ x) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀])
    rw [hzeroL, hzeroR, zero_mul]

/-- Canonical linear-order rank of a `1`-type `CellType u b` in `Fin (2 ^ (u + b))`. -/
noncomputable def cellRank {u b : ℕ} : CellType u b ≃ Fin (2 ^ (u + b)) :=
  Fintype.equivFinOfCardEq (card_cellType u b)

/-- Strictly ordered pairs `(τ₁, τ₂)` of distinct `1`-types with `cellRank τ₁ < cellRank τ₂`. -/
abbrev OrderedCellPair (u b : ℕ) :=
  { q : CellType u b × CellType u b // cellRank q.1 < cellRank q.2 }

/-- Histogram `cellHist κ τ` counting how many domain elements `x : Fin n` are assigned cell `τ`. -/
def cellHist {n u b : ℕ} (κ : Fin n → CellType u b) (τ : CellType u b) : ℕ :=
  (Finset.univ.filter fun x : Fin n => κ x = τ).card

/-- The sum of cell histogram counts equals the domain size `n`. -/
theorem sum_cellHist {n u b : ℕ} (κ : Fin n → CellType u b) :
    ∑ τ : CellType u b, cellHist κ τ = n := by
  unfold cellHist
  have h := Finset.card_eq_sum_card_fiberwise
    (f := κ) (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (CellType u b)))
    (fun _ _ => Finset.mem_univ _)
  simpa [Finset.card_univ, Fintype.card_fin] using h.symm

/-- Finset of all weak compositions `k : CellType u b → ℕ` summing to `n`. -/
def cellCompositions (n u b : ℕ) : Finset (CellType u b → ℕ) :=
  (Fintype.piFinset fun _ : CellType u b => Finset.range (n + 1)).filter
    fun k => ∑ τ : CellType u b, k τ = n

/-- Membership characterization for `cellCompositions n u b`. -/
theorem mem_cellCompositions_iff {n u b : ℕ} {k : CellType u b → ℕ} :
    k ∈ cellCompositions n u b ↔ ∑ τ : CellType u b, k τ = n := by
  unfold cellCompositions
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun τ => Finset.mem_range.mpr ?_, hsum⟩
    have hle : k τ ≤ ∑ τ' : CellType u b, k τ' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ τ)
    omega

/-- Weight contribution of a single cell-count configuration `k : CellType u b → ℕ` in the
Beame–Van den Broeck–Gribkoff–Suciu (2015) `FO²` cell-partition algorithm. -/
noncomputable def cellConfigWeight {u b : ℕ} {R : Type*} [CommSemiring R]
    (φ : FO2Matrix u b) (wt : FO2SymWeight u b R) (k : CellType u b → ℕ) : R :=
  (∏ τ : CellType u b, (if cellValid φ τ then cellWeight wt τ else 0) ^ (k τ)) *
  (∏ τ : CellType u b, (pairFactor φ wt τ τ) ^ (Nat.choose (k τ) 2)) *
  (∏ q : OrderedCellPair u b, (pairFactor φ wt q.1.1 q.1.2) ^ (k q.1.1 * k q.1.2))

/-- Exact cardinality of ordered pairs `(x, y)` with `x < y` inside a subset `S : Finset (Fin n)`:
equals `Nat.choose S.card 2`. -/
private theorem card_orderedPairs_in_finset {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun p : OrderedPair n => p.1.1 ∈ S ∧ p.1.2 ∈ S).card =
      Nat.choose S.card 2 := by
  have hbij :
      (Finset.univ.filter fun p : OrderedPair n => p.1.1 ∈ S ∧ p.1.2 ∈ S).card =
      (S.powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1.1, p.1.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro p hp
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (ne_of_lt p.2)⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact h1
      · exact (Finset.mem_singleton.mp hz') ▸ h2
    · intro p₁ _ p₂ _ heq
      have hmin1 : p₁.1.1 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin n)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have hmax1 : p₁.1.2 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin n)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have h1lt := p₁.2
      have h2lt := p₂.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmin1 hmax1
      rcases hmin1 with h1 | h1 <;> rcases hmax1 with h2 | h2
      · exfalso; exact ne_of_lt h1lt (h1.trans h2.symm)
      · exact Subtype.ext (Prod.ext h1 h2)
      · exfalso; rw [h1, h2] at h1lt; exact not_lt.mpr (le_of_lt h2lt) h1lt
      · exfalso; exact ne_of_lt h1lt (h1.trans h2.symm)
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      obtain ⟨hsub, hcard⟩ := hT
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have ha : a ∈ S := hsub (Finset.mem_insert_self _ _)
      have hb : b ∈ S := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩, rfl⟩
      · refine ⟨⟨(b, a), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, ha⟩, ?_⟩
        exact Finset.pair_comm b a
  rw [hbij, Finset.card_powersetCard]

/-- Exact cardinality of unordered pairs `{x < y}` connecting two disjoint subsets `S₁, S₂`
of `Fin n`: equals `S₁.card * S₂.card`. -/
private theorem card_orderedPairs_between_disjoint {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) :
    (Finset.univ.filter fun p : OrderedPair n =>
      (p.1.1 ∈ S₁ ∧ p.1.2 ∈ S₂) ∨ (p.1.1 ∈ S₂ ∧ p.1.2 ∈ S₁)).card = S₁.card * S₂.card := by
  have hbij :
      (Finset.univ.filter fun p : OrderedPair n =>
        (p.1.1 ∈ S₁ ∧ p.1.2 ∈ S₂) ∨ (p.1.1 ∈ S₂ ∧ p.1.2 ∈ S₁)).card =
      (S₁ ×ˢ S₂).card := by
    refine Finset.card_bij
      (fun p hp =>
        if p.1.1 ∈ S₁ then (p.1.1, p.1.2) else (p.1.2, p.1.1)) ?_ ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · have hnot : p.1.1 ∉ S₁ := Finset.disjoint_right.mp hdisj h1
        simp [hnot, h1, h2]
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases (Finset.mem_filter.mp hp₁).2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases (Finset.mem_filter.mp hp₂).2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · simp only [h1a, h2a, ↓reduceIte, Prod.mk.injEq] at heq
        exact Subtype.ext (Prod.ext heq.1 heq.2)
      · have hn2 : p₂.1.1 ∉ S₁ := Finset.disjoint_right.mp hdisj h2a
        simp only [h1a, hn2, ↓reduceIte, Prod.mk.injEq] at heq
        exfalso
        have hlt1 := p₁.2
        have hlt2 := p₂.2
        rw [heq.1, heq.2] at hlt1
        exact not_lt.mpr (le_of_lt hlt2) hlt1
      · have hn1 : p₁.1.1 ∉ S₁ := Finset.disjoint_right.mp hdisj h1a
        simp only [hn1, h2a, ↓reduceIte, Prod.mk.injEq] at heq
        exfalso
        have hlt1 := p₁.2
        have hlt2 := p₂.2
        rw [← heq.1, ← heq.2] at hlt2
        exact not_lt.mpr (le_of_lt hlt1) hlt2
      · have hn1 : p₁.1.1 ∉ S₁ := Finset.disjoint_right.mp hdisj h1a
        have hn2 : p₂.1.1 ∉ S₁ := Finset.disjoint_right.mp hdisj h2a
        simp only [hn1, hn2, ↓reduceIte, Prod.mk.injEq] at heq
        exact Subtype.ext (Prod.ext heq.2 heq.1)
    · intro ab hab
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      have hne : ab.1 ≠ ab.2 := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨⟨(ab.1, ab.2), hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ha, hb⟩⟩, ?_⟩
        simp [ha]
      · have hnb : ab.2 ∉ S₁ := Finset.disjoint_right.mp hdisj hb
        refine ⟨⟨(ab.2, ab.1), hgt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hb, ha⟩⟩, ?_⟩
        simp [hnb]
  rw [hbij, Finset.card_product]

/-- **Configuration Collapse (`cellAssign_weight_eq_cellConfigWeight`):**
The weight of any cell assignment `κ : Fin n → CellType u b` depends exclusively on its
cell-count histogram `k = cellHist κ`, equaling `cellConfigWeight φ wt k`. -/
theorem cellAssign_weight_eq_cellConfigWeight {n u b : ℕ} {R : Type*} [CommSemiring R]
    (φ : FO2Matrix u b) (wt : FO2SymWeight u b R) (κ : Fin n → CellType u b) :
    (∏ x : Fin n, if cellValid φ (κ x) then cellWeight wt (κ x) else 0) *
    (∏ p : OrderedPair n, pairFactor φ wt (κ p.1.1) (κ p.1.2)) =
      cellConfigWeight φ wt (cellHist κ) := by
  unfold cellConfigWeight
  rw [mul_assoc]
  congr 1
  · rw [← Finset.prod_fiberwise_of_maps_to
      (g := κ) (t := (Finset.univ : Finset (CellType u b))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun τ _ => ?_
    have hcongr :
        (∏ x ∈ Finset.univ.filter fun x : Fin n => κ x = τ,
          if cellValid φ (κ x) then cellWeight wt (κ x) else 0) =
        ∏ _x ∈ Finset.univ.filter fun x : Fin n => κ x = τ,
          if cellValid φ τ then cellWeight wt τ else 0 :=
      Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.prod_const]
    rfl
  · let samePairs : Finset (OrderedPair n) :=
      Finset.univ.filter fun p => κ p.1.1 = κ p.1.2
    let diffPairs : Finset (OrderedPair n) :=
      Finset.univ.filter fun p => κ p.1.1 ≠ κ p.1.2
    have hdisj : Disjoint samePairs diffPairs := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have huniv : samePairs ∪ diffPairs = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        samePairs, diffPairs]
      exact em _
    rw [← huniv, Finset.prod_union hdisj]
    congr 1
    · rw [← Finset.prod_fiberwise_of_maps_to
        (g := fun p : OrderedPair n => κ p.1.1)
        (t := (Finset.univ : Finset (CellType u b))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun τ _ => ?_
      have hset : samePairs.filter (fun p => κ p.1.1 = τ) =
          Finset.univ.filter (fun p : OrderedPair n =>
            p.1.1 ∈ Finset.univ.filter (fun x : Fin n => κ x = τ) ∧
            p.1.2 ∈ Finset.univ.filter (fun x : Fin n => κ x = τ)) := by
        ext p
        simp only [samePairs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨heq, h1⟩; exact ⟨h1, heq.symm.trans h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
      rw [hset]
      have hcongr :
          (∏ p ∈ Finset.univ.filter (fun p : OrderedPair n =>
              p.1.1 ∈ Finset.univ.filter (fun x : Fin n => κ x = τ) ∧
              p.1.2 ∈ Finset.univ.filter (fun x : Fin n => κ x = τ)),
            pairFactor φ wt (κ p.1.1) (κ p.1.2)) =
          ∏ _p ∈ Finset.univ.filter (fun p : OrderedPair n =>
              p.1.1 ∈ Finset.univ.filter (fun x : Fin n => κ x = τ) ∧
              p.1.2 ∈ Finset.univ.filter (fun x : Fin n => κ x = τ)),
            pairFactor φ wt τ τ := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
        rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      rw [hcongr, Finset.prod_const, card_orderedPairs_in_finset]
      rfl
    · let pairCellMap : OrderedPair n → Option (OrderedCellPair u b) := fun p =>
        if hlt : cellRank (κ p.1.1) < cellRank (κ p.1.2) then
          some ⟨(κ p.1.1, κ p.1.2), hlt⟩
        else if hgt : cellRank (κ p.1.2) < cellRank (κ p.1.1) then
          some ⟨(κ p.1.2, κ p.1.1), hgt⟩
        else none
      have hmaps : ∀ p ∈ diffPairs, pairCellMap p ∈ Finset.univ.image some := by
        intro p hp
        have hne : κ p.1.1 ≠ κ p.1.2 := (Finset.mem_filter.mp hp).2
        have hrne : cellRank (κ p.1.1) ≠ cellRank (κ p.1.2) :=
          fun h => hne (cellRank.injective h)
        rcases lt_or_gt_of_ne hrne with hlt | hgt
        · refine Finset.mem_image.mpr ⟨⟨(κ p.1.1, κ p.1.2), hlt⟩, Finset.mem_univ _, ?_⟩
          simp [pairCellMap, hlt]
        · have hnot : ¬ (cellRank (κ p.1.1) < cellRank (κ p.1.2)) := not_lt.mpr (le_of_lt hgt)
          refine Finset.mem_image.mpr ⟨⟨(κ p.1.2, κ p.1.1), hgt⟩, Finset.mem_univ _, ?_⟩
          simp [pairCellMap, hnot, hgt]
      rw [← Finset.prod_fiberwise_of_maps_to hmaps,
          Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)]
      refine Finset.prod_congr rfl fun q _ => ?_
      have hqne : q.1.1 ≠ q.1.2 := fun h => (ne_of_lt q.2) (congrArg cellRank h)
      let S₁ : Finset (Fin n) := Finset.univ.filter fun x => κ x = q.1.1
      let S₂ : Finset (Fin n) := Finset.univ.filter fun x => κ x = q.1.2
      have hdisjS : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact hqne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hset : diffPairs.filter (fun p => pairCellMap p = some q) =
          Finset.univ.filter (fun p : OrderedPair n =>
            (p.1.1 ∈ S₁ ∧ p.1.2 ∈ S₂) ∨ (p.1.1 ∈ S₂ ∧ p.1.2 ∈ S₁)) := by
        ext p
        simp only [diffPairs, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hmap⟩
          dsimp only [pairCellMap] at hmap
          split_ifs at hmap with hlt hgt
          · have hpair := congrArg Subtype.val (Option.some.inj hmap)
            exact Or.inl ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
          · have hpair := congrArg Subtype.val (Option.some.inj hmap)
            exact Or.inr ⟨congrArg Prod.snd hpair, congrArg Prod.fst hpair⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · refine ⟨by rw [h1, h2]; exact hqne, ?_⟩
            have hlt : cellRank (κ p.1.1) < cellRank (κ p.1.2) := by rw [h1, h2]; exact q.2
            dsimp only [pairCellMap]
            split_ifs
            exact congrArg some (Subtype.ext (Prod.ext h1 h2))
          · refine ⟨by rw [h1, h2]; exact hqne.symm, ?_⟩
            have hgt : cellRank (κ p.1.2) < cellRank (κ p.1.1) := by rw [h1, h2]; exact q.2
            have hnot : ¬ (cellRank (κ p.1.1) < cellRank (κ p.1.2)) :=
              not_lt.mpr (le_of_lt hgt)
            dsimp only [pairCellMap]
            split_ifs
            exact congrArg some (Subtype.ext (Prod.ext h2 h1))
      rw [hset]
      have hcongr :
          (∏ p ∈ Finset.univ.filter (fun p : OrderedPair n =>
              (p.1.1 ∈ S₁ ∧ p.1.2 ∈ S₂) ∨ (p.1.1 ∈ S₂ ∧ p.1.2 ∈ S₁)),
            pairFactor φ wt (κ p.1.1) (κ p.1.2)) =
          ∏ _p ∈ Finset.univ.filter (fun p : OrderedPair n =>
              (p.1.1 ∈ S₁ ∧ p.1.2 ∈ S₂) ∨ (p.1.1 ∈ S₂ ∧ p.1.2 ∈ S₁)),
            pairFactor φ wt q.1.1 q.1.2 := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
        · rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2, pairFactor_symm]
      rw [hcongr, Finset.prod_const, card_orderedPairs_between_disjoint hdisjS]
      rfl

/-- Extensionality for dependent pairs `Σ b : β, Fin (k b)` via first coordinate and `Fin.val`. -/
private theorem sigmaFinExt {β : Type*} {k : β → ℕ} {x y : Σ b : β, Fin (k b)}
    (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨b₁, i₁⟩
  rcases y with ⟨b₂, i₂⟩
  dsimp only at h1 h2
  subst h1
  exact congrArg (Sigma.mk b₁) (Fin.ext h2)

/-- **Histogram Fiber Multinomial Identity (`card_fun_with_hist`):**
For any finite types `α, β` and histogram `k : β → ℕ` summing to `Fintype.card α`, the number of
functions `f : α → β` whose fibers have sizes `k b` equals `Nat.multinomial Finset.univ k`. -/
theorem card_fun_with_hist {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (k : β → ℕ) (hk : ∑ b : β, k b = Fintype.card α) :
    (Finset.univ.filter fun f : α → β =>
      ∀ b : β, (Finset.univ.filter fun a : α => f a = b).card = k b).card =
      Nat.multinomial Finset.univ k := by
  classical
  let HistFuns : Finset (α → β) := Finset.univ.filter fun f : α → β =>
    ∀ b : β, (Finset.univ.filter fun a : α => f a = b).card = k b
  let Target := Σ b : β, Fin (k b)
  have hcardT : Fintype.card Target = Fintype.card α := by
    simp [Target, Fintype.card_sigma, Fintype.card_fin, hk]
  have hcardEquiv : Fintype.card (α ≃ Target) = (Fintype.card α)! := by
    let e0 : α ≃ Target := Fintype.equivOfCardEq hcardT.symm
    have hbij : (α ≃ Target) ≃ Equiv.Perm α :=
      { toFun := fun e => e.trans e0.symm
        invFun := fun σ => σ.trans e0
        left_inv := fun e => Equiv.ext fun a => by simp
        right_inv := fun σ => Equiv.ext fun a => by simp }
    rw [Fintype.card_congr hbij, Fintype.card_perm]
  let proj : (α ≃ Target) → (α → β) := fun e a => (e a).1
  have hmaps : ∀ e ∈ (Finset.univ : Finset (α ≃ Target)), proj e ∈ HistFuns := by
    intro e _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b => ?_⟩
    have hbij : (Finset.univ.filter fun a : α => (e a).1 = b).card =
        (Finset.univ : Finset (Fin (k b))).card := by
      refine Finset.card_bij
        (fun a ha => Fin.cast (congrArg k (Finset.mem_filter.mp ha).2) (e a).2)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 : (e a₁).1 = b := (Finset.mem_filter.mp ha₁).2
        have h2 : (e a₂).1 = b := (Finset.mem_filter.mp ha₂).2
        have hval : (e a₁).2.val = (e a₂).2.val := by
          have := congrArg Fin.val heq
          simpa using this
        exact e.injective (sigmaFinExt (h1.trans h2.symm) hval)
      · intro j _
        refine ⟨e.symm ⟨b, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
        apply Fin.ext
        rw [Fin.val_cast, Equiv.apply_symm_apply]
    simpa using hbij
  have hfiber : ∀ f ∈ HistFuns,
      (Finset.univ.filter fun e : α ≃ Target => proj e = f).card = ∏ b : β, (k b)! := by
    intro f hf
    have hfk : ∀ b : β, (Finset.univ.filter fun a : α => f a = b).card = k b :=
      (Finset.mem_filter.mp hf).2
    let FiberProd := ∀ b : β, ({ a : α // f a = b } ≃ Fin (k b))
    have hcardFP : Fintype.card FiberProd = ∏ b : β, (k b)! := by
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun b _ => ?_
      have hcb : Fintype.card { a : α // f a = b } = k b := by
        rw [Fintype.card_subtype]; exact hfk b
      let eb : { a : α // f a = b } ≃ Fin (k b) := Fintype.equivOfCardEq (by simp [hcb])
      have hperm : ({ a : α // f a = b } ≃ Fin (k b)) ≃ Equiv.Perm (Fin (k b)) :=
        { toFun := fun e => eb.symm.trans e
          invFun := fun σ => eb.trans σ
          left_inv := fun e => Equiv.ext fun x => by simp
          right_inv := fun σ => Equiv.ext fun x => by simp }
      rw [Fintype.card_congr hperm, Fintype.card_perm, Fintype.card_fin]
    rw [← hcardFP, ← Finset.card_univ]
    refine Finset.card_bij
      (fun e he b =>
        { toFun := fun x =>
            have h1 : (e x.1).1 = b := (congrFun (Finset.mem_filter.mp he).2 x.1).trans x.2
            Fin.cast (congrArg k h1) (e x.1).2
          invFun := fun j =>
            ⟨e.symm ⟨b, j⟩, by
              have hpe := (Finset.mem_filter.mp he).2
              have := congrFun hpe (e.symm ⟨b, j⟩)
              simpa [proj] using this.symm⟩
          left_inv := fun x => by
            apply Subtype.ext
            have h1 : (e x.1).1 = b := (congrFun (Finset.mem_filter.mp he).2 x.1).trans x.2
            have hsig : (⟨b, Fin.cast (congrArg k h1) (e x.1).2⟩ : Target) = e x.1 :=
              sigmaFinExt h1.symm (by simp)
            simp [hsig]
          right_inv := fun j => by
            apply Fin.ext
            rw [Fin.val_cast, Equiv.apply_symm_apply] })
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro e₁ he₁ e₂ he₂ hfeq
      refine Equiv.ext fun a => ?_
      have h1 : (e₁ a).1 = f a := congrFun (Finset.mem_filter.mp he₁).2 a
      have h2 : (e₂ a).1 = f a := congrFun (Finset.mem_filter.mp he₂).2 a
      have hstep : (e₁ a).2.val = (e₂ a).2.val :=
        congrArg (fun g : FiberProd => (g (f a) ⟨a, rfl⟩).val) hfeq
      exact sigmaFinExt (h1.trans h2.symm) hstep
    · intro g _
      let e : α ≃ Target :=
        { toFun := fun a => ⟨f a, g (f a) ⟨a, rfl⟩⟩
          invFun := fun t => ((g t.1).symm t.2).1
          left_inv := fun a => by
            have := (g (f a)).symm_apply_apply ⟨a, rfl⟩
            exact congrArg Subtype.val this
          right_inv := fun t => by
            rcases t with ⟨b, j⟩
            have hfb : f ((g b).symm j).1 = b := ((g b).symm j).2
            have hval : (g (f ((g b).symm j).1) ⟨((g b).symm j).1, rfl⟩).val = j.val := by
              have hsub : (⟨((g b).symm j).1, hfb⟩ : { a : α // f a = b }) = (g b).symm j := rfl
              have heq : g b ⟨((g b).symm j).1, hfb⟩ = j := by
                rw [hsub]; exact (g b).apply_symm_apply j
              have hcast : ∀ (b' : β) (hb : f ((g b).symm j).1 = b'),
                  (g b' ⟨((g b).symm j).1, hb⟩).val =
                    (g b ⟨((g b).symm j).1, hfb⟩).val := by
                intro b' hb
                have hbb : b' = b := hb.symm.trans hfb
                subst hbb
                rfl
              rw [hcast _ rfl, heq]
            exact sigmaFinExt hfb hval }
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      funext b
      refine Equiv.ext fun x => ?_
      rcases x with ⟨a, rfl⟩
      apply Fin.ext
      simp [e]
  have htotal : Fintype.card (α ≃ Target) = HistFuns.card * ∏ b : β, (k b)! := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hspec := Nat.multinomial_spec (Finset.univ : Finset β) k
  rw [hk] at hspec
  have hprodPos : 0 < ∏ b : β, (k b)! :=
    Finset.prod_pos fun b _ => Nat.factorial_pos (k b)
  have heq : (∏ b : β, (k b)!) * HistFuns.card =
      (∏ b : β, (k b)!) * Nat.multinomial Finset.univ k := by
    rw [mul_comm, ← htotal, hcardEquiv, hspec]
  exact Nat.mul_left_cancel hprodPos heq

/-- **Master `FO²` Cell-Partition Multinomial Theorem (`wfomcFO2_eq_multinomial_sum`,
Beame–Van den Broeck–Gribkoff–Suciu 2015, §3):**
Over any commutative semiring `R`, the symmetric `WFOMC` of a universal `FO²` sentence
`∀ x y, φ(x, y)` on a domain of size `n` equals identically the multinomial sum over all
weak compositions `k ∈ cellCompositions n u b` of `n` into `2 ^ (u + b)` cell counts. -/
theorem wfomcFO2_eq_multinomial_sum (n : ℕ) {u b : ℕ} {R : Type*} [CommSemiring R]
    (φ : FO2Matrix u b) (wt : FO2SymWeight u b R) :
    wfomcFO2 n φ wt =
      ∑ k ∈ cellCompositions n u b,
        (Nat.multinomial Finset.univ k : R) * cellConfigWeight φ wt k := by
  rw [wfomcFO2_eq_sum_cellAssign]
  have hmaps : ∀ κ ∈ (Finset.univ : Finset (Fin n → CellType u b)),
      cellHist κ ∈ cellCompositions n u b :=
    fun κ _ => mem_cellCompositions_iff.mpr (sum_cellHist κ)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hcongr :
      (∑ κ ∈ Finset.univ.filter (fun κ : Fin n → CellType u b => cellHist κ = k),
        (∏ x : Fin n, if cellValid φ (κ x) then cellWeight wt (κ x) else 0) *
        (∏ p : OrderedPair n, pairFactor φ wt (κ p.1.1) (κ p.1.2))) =
      ∑ _κ ∈ Finset.univ.filter (fun κ : Fin n → CellType u b => cellHist κ = k),
        cellConfigWeight φ wt k := by
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [cellAssign_weight_eq_cellConfigWeight, (Finset.mem_filter.mp hκ).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt :
      (Finset.univ.filter fun κ : Fin n → CellType u b => cellHist κ = k) =
      (Finset.univ.filter fun κ : Fin n → CellType u b =>
        ∀ τ : CellType u b, (Finset.univ.filter fun x : Fin n => κ x = τ).card = k τ) := by
    ext κ
    simp [cellHist, funext_iff]
  rw [hfilt]
  have hk' : ∑ τ : CellType u b, k τ = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact mem_cellCompositions_iff.mp hk
  exact congrArg Nat.cast (card_fun_with_hist k hk')

/-- Exact stars-and-bars count of weak compositions of `n` into `m + 1` nonnegative parts. -/
private theorem card_fin_compositions (m : ℕ) :
    ∀ n : ℕ,
      ((Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (n + 1)).filter
        fun k : Fin (m + 1) → ℕ => ∑ i : Fin (m + 1), k i = n).card =
        Nat.choose (n + m) m := by
  induction m with
  | zero =>
    intro n
    have hcard :
        ((Fintype.piFinset fun _ : Fin 1 => Finset.range (n + 1)).filter
          fun k : Fin 1 → ℕ => ∑ i : Fin 1, k i = n) = {fun _ => n} := by
      ext k
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Fin.sum_univ_one, Finset.mem_singleton]
      constructor
      · intro ⟨_, h0⟩; funext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact h0
      · intro h; subst h; exact ⟨fun _ => Nat.lt_succ_self n, rfl⟩
    rw [hcard, Finset.card_singleton, Nat.choose_zero_right]
  | succ m ih =>
    intro n
    let S := (Fintype.piFinset fun _ : Fin (m + 2) => Finset.range (n + 1)).filter
      fun k : Fin (m + 2) → ℕ => ∑ i : Fin (m + 2), k i = n
    have hmaps : ∀ k ∈ S, k 0 ∈ Finset.range (n + 1) := by
      intro k hk
      exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hk).1) 0
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ j ∈ Finset.range (n + 1),
        (S.filter fun k => k 0 = j).card = Nat.choose (n - j + m) m := by
      intro j hj
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let T := (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (n - j + 1)).filter
        fun k' : Fin (m + 1) → ℕ => ∑ i : Fin (m + 1), k' i = n - j
      have hbij : (S.filter fun k => k 0 = j).card = T.card := by
        refine Finset.card_bij (fun k _ i => k i.succ) ?_ ?_ ?_
        · intro k hk
          have hkS := (Finset.mem_filter.mp hk).1
          have hk0 : k 0 = j := (Finset.mem_filter.mp hk).2
          have hksum : ∑ i : Fin (m + 2), k i = n := (Finset.mem_filter.mp hkS).2
          rw [Fin.sum_univ_succ, hk0] at hksum
          have htail : ∑ i : Fin (m + 1), k i.succ = n - j := by omega
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_,
            htail⟩
          have hle : k i.succ ≤ ∑ i' : Fin (m + 1), k i'.succ :=
            Finset.single_le_sum (f := fun i' : Fin (m + 1) => k i'.succ)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          have h10 : k₁ 0 = j := (Finset.mem_filter.mp hk₁).2
          have h20 : k₂ 0 = j := (Finset.mem_filter.mp hk₂).2
          funext i
          refine Fin.cases ?_ (fun i' => congrFun heq i') i
          exact h10.trans h20.symm
        · intro k' hk'
          have hk'sum : ∑ i : Fin (m + 1), k' i = n - j := (Finset.mem_filter.mp hk').2
          let k : Fin (m + 2) → ℕ := Fin.cons j k'
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩, ?_⟩
          · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
            refine Fin.cases ?_ (fun i' => ?_) i
            · simp only [k, Fin.cons_zero]; omega
            · have hlt := Finset.mem_range.mp
                (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hk').1 i')
              simp only [k, Fin.cons_succ]; omega
          · rw [Fin.sum_univ_succ]
            simp only [k, Fin.cons_zero, Fin.cons_succ]
            omega
          · funext i; rfl
      rw [hbij, ih (n - j)]
    rw [Finset.sum_congr rfl hfib]
    have hrev : ∑ j ∈ Finset.range (n + 1), Nat.choose (n - j + m) m =
        ∑ r ∈ Finset.range (n + 1), Nat.choose (r + m) m := by
      refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Finset.mem_range.mp hj₁
        have h2 := Finset.mem_range.mp hj₂
        omega
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        exact ⟨n - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hrev]
    clear hrev hfib hmaps S ih
    induction n with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, ihk]
      have h1 : k + 1 + (m + 1) = (k + m + 1) + 1 := by omega
      have h2 : k + (m + 1) = k + m + 1 := by omega
      have h3 : k + 1 + m = k + m + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (k + m + 1) m, add_comm]

/-- Elementary hockey-stick polynomial upper bound `Nat.choose (n + m) m ≤ (n + 1) ^ m`. -/
theorem choose_add_le_pow (n : ℕ) : ∀ m : ℕ, Nat.choose (n + m) m ≤ (n + 1) ^ m
  | 0 => by simp
  | m + 1 => by
    have hsum : Nat.choose (n + (m + 1)) (m + 1) =
        ∑ r ∈ Finset.range (n + 1), Nat.choose (r + m) m := by
      clear choose_add_le_pow
      induction n with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, ← ihk]
        have h1 : k + 1 + (m + 1) = (k + m + 1) + 1 := by omega
        have h2 : k + (m + 1) = k + m + 1 := by omega
        have h3 : k + 1 + m = k + m + 1 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ, add_comm]
    rw [hsum]
    calc ∑ r ∈ Finset.range (n + 1), Nat.choose (r + m) m
        ≤ ∑ _r ∈ Finset.range (n + 1), (n + 1) ^ m := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          exact le_trans (Nat.choose_le_choose m (Nat.add_le_add_right hrle m))
            (choose_add_le_pow n m)
      _ = (n + 1) * (n + 1) ^ m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = (n + 1) ^ (m + 1) := by rw [pow_succ']

/-- **Exact Stars-and-Bars Cardinality of Cell Partitions (`card_cellCompositions_eq_choose`):**
The number of cell-count configurations of domain size `n` over vocabulary `(u, b)` is exactly
`Nat.choose (n + 2 ^ (u + b) - 1) (2 ^ (u + b) - 1)`. -/
theorem card_cellCompositions_eq_choose (n u b : ℕ) :
    (cellCompositions n u b).card =
      Nat.choose (n + (2 ^ (u + b) - 1)) (2 ^ (u + b) - 1) := by
  have hpos : 0 < 2 ^ (u + b) := Nat.pow_pos (by decide)
  set m := 2 ^ (u + b) - 1 with hm
  have hm1 : m + 1 = 2 ^ (u + b) := by omega
  let e : CellType u b ≃ Fin (m + 1) :=
    cellRank.trans (finCongr hm1.symm)
  have hbij :
      (cellCompositions n u b).card =
      ((Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (n + 1)).filter
        fun k : Fin (m + 1) → ℕ => ∑ i : Fin (m + 1), k i = n).card := by
    refine Finset.card_bij (fun k _ i => k (e.symm i)) ?_ ?_ ?_
    · intro k hk
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
        (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hk).1) (e.symm i), ?_⟩
      rw [Fintype.sum_equiv e.symm _ k (fun _ => rfl)]
      exact (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ heq
      funext τ
      have := congrFun heq (e τ)
      simpa using this
    · intro k' hk'
      refine ⟨fun τ => k' (e τ), ?_, by funext i; simp⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun τ =>
        (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hk').1) (e τ), ?_⟩
      rw [Fintype.sum_equiv e _ k' (fun _ => rfl)]
      exact (Finset.mem_filter.mp hk').2
  rw [hbij, card_fin_compositions m n]

/-- **Polynomial Domain Liftability Bound (`card_cellCompositions_le_poly`):**
For any fixed `FO²` vocabulary `(u, b)`, the number of multinomial summands in
`wfomcFO2_eq_multinomial_sum` is bounded by `(n + 1) ^ (2 ^ (u + b) - 1)`, a fixed-degree
polynomial in the domain size `n`. -/
theorem card_cellCompositions_le_poly (n u b : ℕ) :
    (cellCompositions n u b).card ≤ (n + 1) ^ (2 ^ (u + b) - 1) := by
  rw [card_cellCompositions_eq_choose]
  exact choose_add_le_pow n (2 ^ (u + b) - 1)

/-! ## Section 4: Full Scott-Normal-Form `FO²` via Negative-Weight Skolemization -/

/-- Lift an `FO2Matrix u b` into `FO2Matrix (u + m) b` by embedding original unary indices
via `Fin.castAdd m`. -/
def FO2Matrix.liftUnary {u b : ℕ} (m : ℕ) : FO2Matrix u b → FO2Matrix (u + m) b
  | .tt => .tt
  | .ff => .ff
  | .eqXY => .eqXY
  | .uAtomX i => .uAtomX (Fin.castAdd m i)
  | .uAtomY i => .uAtomY (Fin.castAdd m i)
  | .bAtomXX j => .bAtomXX j
  | .bAtomYY j => .bAtomYY j
  | .bAtomXY j => .bAtomXY j
  | .bAtomYX j => .bAtomYX j
  | .neg φ => .neg (φ.liftUnary m)
  | .and φ ψ => .and (φ.liftUnary m) (ψ.liftUnary m)
  | .or φ ψ => .or (φ.liftUnary m) (ψ.liftUnary m)
  | .imp φ ψ => .imp (φ.liftUnary m) (ψ.liftUnary m)
  | .iff φ ψ => .iff (φ.liftUnary m) (ψ.liftUnary m)

/-- Finite conjunction of a family of `m` matrices `Fin m → FO2Matrix u b`. -/
def FO2Matrix.bigAnd {u b : ℕ} : ∀ {m : ℕ}, (Fin m → FO2Matrix u b) → FO2Matrix u b
  | 0, _ => .tt
  | _ + 1, fs => .and (fs 0) (FO2Matrix.bigAnd fun r => fs r.succ)

/-- Semantics of `FO2Matrix.bigAnd`: evaluates to `true` iff every conjunct evaluates to `true`. -/
theorem FO2Matrix.eval_bigAnd {n u b : ℕ} :
    ∀ {m : ℕ} (fs : Fin m → FO2Matrix u b) (W : FO2World n u b) (x y : Fin n),
      (FO2Matrix.bigAnd fs).eval W x y = true ↔ ∀ r : Fin m, (fs r).eval W x y = true
  | 0, _, _, _, _ => by simp [FO2Matrix.bigAnd, FO2Matrix.eval]
  | _ + 1, fs, W, x, y => by
    simp only [FO2Matrix.bigAnd, FO2Matrix.eval, Bool.and_eq_true,
      FO2Matrix.eval_bigAnd, Fin.forall_fin_succ]

/-- Combine a base world `W : FO2World n u b` with `m` auxiliary unary Skolem predicates
`S : Fin m → Fin n → Bool` into an extended world `FO2World n (u + m) b`. -/
def combineSkolemWorld {n u b m : ℕ} (W : FO2World n u b) (S : Fin m → Fin n → Bool) :
    FO2World n (u + m) b where
  uVal i := Fin.addCases W.uVal S i
  bVal := W.bVal

/-- Exact equivalence `FO2World n (u + m) b ≃ FO2World n u b × (Fin m → Fin n → Bool)`. -/
def fo2WorldSkolemEquiv (n u b m : ℕ) :
    FO2World n (u + m) b ≃ FO2World n u b × (Fin m → Fin n → Bool) where
  toFun W :=
    (⟨fun i => W.uVal (Fin.castAdd m i), W.bVal⟩,
     fun r => W.uVal (Fin.natAdd u r))
  invFun p := combineSkolemWorld p.1 p.2
  left_inv W := by
    ext i x
    · dsimp only [combineSkolemWorld]
      refine Fin.addCases (fun i' => ?_) (fun r' => ?_) i
      · simp
      · simp
    · rfl
  right_inv p := by
    rcases p with ⟨W, S⟩
    ext i x
    · simp [combineSkolemWorld]
    · rfl
    · simp [combineSkolemWorld]

/-- Lifted formulas evaluate identically on `combineSkolemWorld W S` as on `W`. -/
theorem FO2Matrix.eval_liftUnary {n u b m : ℕ} (φ : FO2Matrix u b)
    (W : FO2World n u b) (S : Fin m → Fin n → Bool) (x y : Fin n) :
    (φ.liftUnary m).eval (combineSkolemWorld W S) x y = φ.eval W x y := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | eqXY => rfl
  | uAtomX i => simp [FO2Matrix.liftUnary, FO2Matrix.eval, combineSkolemWorld]
  | uAtomY i => simp [FO2Matrix.liftUnary, FO2Matrix.eval, combineSkolemWorld]
  | bAtomXX _ => rfl
  | bAtomYY _ => rfl
  | bAtomXY _ => rfl
  | bAtomYX _ => rfl
  | neg _ ih => simp [FO2Matrix.liftUnary, FO2Matrix.eval, ih]
  | and _ _ ih1 ih2 => simp [FO2Matrix.liftUnary, FO2Matrix.eval, ih1, ih2]
  | or _ _ ih1 ih2 => simp [FO2Matrix.liftUnary, FO2Matrix.eval, ih1, ih2]
  | imp _ _ ih1 ih2 => simp [FO2Matrix.liftUnary, FO2Matrix.eval, ih1, ih2]
  | iff _ _ ih1 ih2 => simp [FO2Matrix.liftUnary, FO2Matrix.eval, ih1, ih2]

/-- Purely universal Skolemized matrix for a Scott-normal-form `FO²` sentence
`(∀ x y, ψ(x, y)) ∧ (∀ r, ∀ x, ∃ y, χ_r(x, y))`: adds universal implications
`S_r(x) → ¬ χ_r(x, y)` for `m` auxiliary unary Skolem predicates `S_r`. -/
def skolemMatrix {u b m : ℕ} (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b) :
    FO2Matrix (u + m) b :=
  .and (ψ.liftUnary m)
    (FO2Matrix.bigAnd fun r : Fin m =>
      .imp (.uAtomX (Fin.natAdd u r)) (.neg ((χ r).liftUnary m)))

/-- Extended symmetric weights for negative-weight Skolemization over a commutative ring `R`:
original predicates keep their weights `wt`, while every Skolem predicate `S_r` receives
`uPos = -1` and `uNeg = 1`. -/
def skolemWeight {u b m : ℕ} {R : Type*} [CommRing R]
    (wt : FO2SymWeight u b R) : FO2SymWeight (u + m) b R where
  uPos := Fin.addCases wt.uPos (fun _ => (-1 : R))
  uNeg := Fin.addCases wt.uNeg (fun _ => (1 : R))
  bPos := wt.bPos
  bNeg := wt.bNeg

/-- Symmetric `WFOMC` of a Scott-normal-form `FO²` sentence
`(∀ x y, ψ(x, y)) ∧ (∀ r : Fin m, ∀ x, ∃ y, χ_r(x, y))` over commutative ring `R`. -/
def wfomcFO2Scott (n : ℕ) {u b m : ℕ} {R : Type*} [CommRing R]
    (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b) (wt : FO2SymWeight u b R) : R :=
  ∑ W : FO2World n u b,
    if (∀ x y : Fin n, ψ.eval W x y = true) ∧
       (∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true)
    then fo2WorldWeight wt W else 0

/-- World weight factorization on `combineSkolemWorld W S`. -/
private theorem fo2WorldWeight_combineSkolem {n u b m : ℕ} {R : Type*} [CommRing R]
    (wt : FO2SymWeight u b R) (W : FO2World n u b) (S : Fin m → Fin n → Bool) :
    fo2WorldWeight (skolemWeight wt) (combineSkolemWorld W S) =
      fo2WorldWeight wt W *
      (∏ r : Fin m, ∏ x : Fin n, if S r x then (-1 : R) else 1) := by
  unfold fo2WorldWeight skolemWeight combineSkolemWorld
  rw [Fin.prod_univ_add]
  have h1 :
      (∏ i : Fin u, ∏ x : Fin n,
        if Fin.addCases (motive := fun _ => Fin n → Bool) W.uVal S (Fin.castAdd m i) x
        then Fin.addCases (motive := fun _ => R) wt.uPos (fun _ => (-1 : R)) (Fin.castAdd m i)
        else Fin.addCases (motive := fun _ => R) wt.uNeg (fun _ => (1 : R)) (Fin.castAdd m i)) =
      ∏ i : Fin u, ∏ x : Fin n, if W.uVal i x then wt.uPos i else wt.uNeg i := by
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun x _ => ?_
    simp only [Fin.addCases_left]
  have h2 :
      (∏ r : Fin m, ∏ x : Fin n,
        if Fin.addCases (motive := fun _ => Fin n → Bool) W.uVal S (Fin.natAdd u r) x
        then Fin.addCases (motive := fun _ => R) wt.uPos (fun _ => (-1 : R)) (Fin.natAdd u r)
        else Fin.addCases (motive := fun _ => R) wt.uNeg (fun _ => (1 : R)) (Fin.natAdd u r)) =
      ∏ r : Fin m, ∏ x : Fin n, if S r x then (-1 : R) else 1 := by
    refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun x _ => ?_
    simp only [Fin.addCases_right]
  rw [h1, h2]
  ring

/-- **Exact Negative-Weight Skolemization Theorem (`wfomcFO2Scott_eq_universal_skolem`,
Beame–Van den Broeck–Gribkoff–Suciu 2015, §3.2):**
For every Scott-normal-form `FO²` sentence `(∀ x y, ψ(x, y)) ∧ (∀ r, ∀ x, ∃ y, χ_r(x, y))`
and any commutative ring `R`, its symmetric `WFOMC` equals identically the purely universal
`FO²` `WFOMC` of `skolemMatrix ψ χ` under `skolemWeight wt`. -/
theorem wfomcFO2Scott_eq_universal_skolem (n : ℕ) {u b m : ℕ} {R : Type*} [CommRing R]
    (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b) (wt : FO2SymWeight u b R) :
    wfomcFO2Scott n ψ χ wt = wfomcFO2 n (skolemMatrix ψ χ) (skolemWeight wt) := by
  unfold wfomcFO2Scott wfomcFO2
  rw [Fintype.sum_equiv (fo2WorldSkolemEquiv n u b m)
    (fun W => if ∀ x y : Fin n, (skolemMatrix ψ χ).eval W x y = true
      then fo2WorldWeight (skolemWeight wt) W else 0)
    (fun p => if ∀ x y : Fin n, (skolemMatrix ψ χ).eval (combineSkolemWorld p.1 p.2) x y = true
      then fo2WorldWeight (skolemWeight wt) (combineSkolemWorld p.1 p.2) else 0)
    (fun W => by
      have hW : combineSkolemWorld (fo2WorldSkolemEquiv n u b m W).1
          (fo2WorldSkolemEquiv n u b m W).2 = W :=
        (fo2WorldSkolemEquiv n u b m).left_inv W
      simp only [hW])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun W _ => ?_
  have hsat_iff : ∀ S : Fin m → Fin n → Bool,
      (∀ x y : Fin n, (skolemMatrix ψ χ).eval (combineSkolemWorld W S) x y = true) ↔
      (∀ x y : Fin n, ψ.eval W x y = true) ∧
      (∀ r : Fin m, ∀ x : Fin n, S r x = true → ∀ y : Fin n, (χ r).eval W x y = false) := by
    intro S
    have hstep : ∀ x y : Fin n,
        (skolemMatrix ψ χ).eval (combineSkolemWorld W S) x y = true ↔
        ψ.eval W x y = true ∧
        ∀ r : Fin m, S r x = false ∨ (χ r).eval W x y = false := by
      intro x y
      unfold skolemMatrix
      simp only [FO2Matrix.eval, Bool.and_eq_true, FO2Matrix.eval_liftUnary,
        FO2Matrix.eval_bigAnd]
      refine and_congr Iff.rfl (forall_congr' fun r => ?_)
      simp only [Bool.or_eq_true, Bool.not_eq_true', combineSkolemWorld, Fin.addCases_right]
    simp_rw [hstep]
    constructor
    · intro h
      refine ⟨fun x y => (h x y).1, fun r x hS y => ?_⟩
      rcases (h x y).2 r with hF | hχ
      · exact absurd hS (by simp [hF])
      · exact hχ
    · rintro ⟨hψ, hS⟩ x y
      refine ⟨hψ x y, fun r => ?_⟩
      cases hval : S r x
      · exact Or.inl rfl
      · exact Or.inr (hS r x hval y)
  by_cases hψ : ∀ x y : Fin n, ψ.eval W x y = true
  · have hsum_S :
        (∑ S : Fin m → Fin n → Bool,
          if ∀ x y : Fin n, (skolemMatrix ψ χ).eval (combineSkolemWorld W S) x y = true
          then fo2WorldWeight (skolemWeight wt) (combineSkolemWorld W S) else 0) =
        fo2WorldWeight wt W *
          ∑ S : Fin m → Fin n → Bool,
            ∏ r : Fin m, ∏ x : Fin n,
              if S r x = true → ∀ y : Fin n, (χ r).eval W x y = false
              then (if S r x then (-1 : R) else 1) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [if_congr (hsat_iff S) (fo2WorldWeight_combineSkolem wt W S) rfl]
      by_cases hS : ∀ r : Fin m, ∀ x : Fin n,
          S r x = true → ∀ y : Fin n, (χ r).eval W x y = false
      · have hprod :
            (∏ r : Fin m, ∏ x : Fin n,
              if S r x = true → ∀ y : Fin n, (χ r).eval W x y = false
              then (if S r x then (-1 : R) else 1) else 0) =
            ∏ r : Fin m, ∏ x : Fin n, if S r x then (-1 : R) else 1 :=
          Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun x _ =>
            ite_eq_left_iff.mpr (fun h => False.elim (h (hS r x)))
        rw [hprod, ite_eq_left_iff.mpr (fun h => False.elim (h ⟨hψ, hS⟩))]
      · push Not at hS
        obtain ⟨r₀, x₀, hS0, y₀, hχ0⟩ := hS
        have hbad : ¬ (S r₀ x₀ = true → ∀ y : Fin n, (χ r₀).eval W x₀ y = false) := by
          intro himp
          have := himp hS0 y₀
          rw [this] at hχ0
          exact hχ0 rfl
        have hinner0 :
            (∏ x : Fin n,
              if S r₀ x = true → ∀ y : Fin n, (χ r₀).eval W x y = false
              then (if S r₀ x then (-1 : R) else 1) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hbad])
        have houter0 :
            (∏ r : Fin m, ∏ x : Fin n,
              if S r x = true → ∀ y : Fin n, (χ r).eval W x y = false
              then (if S r x then (-1 : R) else 1) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r₀) hinner0
        have hnotAll : ¬ ∀ r : Fin m, ∀ x : Fin n,
            S r x = true → ∀ y : Fin n, (χ r).eval W x y = false :=
          fun hall => hbad (hall r₀ x₀)
        rw [houter0]
        simp [hnotAll]
    rw [hsum_S]
    let eS : (Fin m → Fin n → Bool) ≃ (Fin m × Fin n → Bool) :=
      Equiv.curry (Fin m) (Fin n) Bool |>.symm
    have hfactor :
        (∑ S : Fin m → Fin n → Bool,
          ∏ r : Fin m, ∏ x : Fin n,
            if S r x = true → ∀ y : Fin n, (χ r).eval W x y = false
            then (if S r x then (-1 : R) else 1) else 0) =
        ∏ p : Fin m × Fin n,
          ∑ bval : Bool,
            if bval = true → ∀ y : Fin n, (χ p.1).eval W p.2 y = false
            then (if bval then (-1 : R) else 1) else 0 := by
      rw [Fintype.sum_equiv eS _ (fun f : Fin m × Fin n → Bool =>
          ∏ p : Fin m × Fin n,
            if f p = true → ∀ y : Fin n, (χ p.1).eval W p.2 y = false
            then (if f p then (-1 : R) else 1) else 0)
        (fun S => by
          rw [Fintype.prod_prod_type]
          rfl)]
      exact (Fintype.prod_sum fun (p : Fin m × Fin n) (bval : Bool) =>
        if bval = true → ∀ y : Fin n, (χ p.1).eval W p.2 y = false
        then (if bval then (-1 : R) else 1) else 0).symm
    rw [hfactor]
    have hpoint : ∀ p : Fin m × Fin n,
        (∑ bval : Bool,
          if bval = true → ∀ y : Fin n, (χ p.1).eval W p.2 y = false
          then (if bval then (-1 : R) else 1) else 0) =
        if ∃ y : Fin n, (χ p.1).eval W p.2 y = true then (1 : R) else 0 := by
      intro p
      rw [Fintype.sum_bool]
      by_cases hex : ∃ y : Fin n, (χ p.1).eval W p.2 y = true
      · rcases hex with ⟨y₀, hy₀⟩
        have hnot : ¬ ∀ y : Fin n, (χ p.1).eval W p.2 y = false := by
          intro hall; have := hall y₀; rw [hy₀] at this; cases this
        have hex' : ∃ y : Fin n, (χ p.1).eval W p.2 y = true := ⟨y₀, hy₀⟩
        simp [hnot, hex']
      · have hall : ∀ y : Fin n, (χ p.1).eval W p.2 y = false := by
          intro y
          cases hval : (χ p.1).eval W p.2 y
          · rfl
          · exfalso; exact hex ⟨y, hval⟩
        simp [hall]
    simp_rw [hpoint]
    by_cases hexAll : ∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true
    · have hprod1 : (∏ p : Fin m × Fin n,
          if ∃ y : Fin n, (χ p.1).eval W p.2 y = true then (1 : R) else 0) = 1 :=
        Finset.prod_eq_one fun p _ => by simp [hexAll p.1 p.2]
      rw [hprod1]
      simp [hψ, hexAll]
    · push Not at hexAll
      obtain ⟨r₀, x₀, hno⟩ := hexAll
      have hprod0 : (∏ p : Fin m × Fin n,
          if ∃ y : Fin n, (χ p.1).eval W p.2 y = true then (1 : R) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (r₀, x₀)) (by
          have hn : ¬ ∃ y : Fin n, (χ r₀).eval W x₀ y = true := fun ⟨y, hy⟩ => hno y hy
          simp [hn])
      have hnotAll : ¬ ∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true :=
        fun hall => by obtain ⟨y, hy⟩ := hall r₀ x₀; exact hno y hy
      rw [hprod0]
      simp [hnotAll]
  · have hzeroR :
        (∑ S : Fin m → Fin n → Bool,
          if ∀ x y : Fin n, (skolemMatrix ψ χ).eval (combineSkolemWorld W S) x y = true
          then fo2WorldWeight (skolemWeight wt) (combineSkolemWorld W S) else 0) = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      rw [if_congr (hsat_iff S) rfl rfl]
      simp [hψ]
    simp [hψ, hzeroR]

/-- **Full Scott-Normal-Form `FO²` Domain Liftability (`fo2_scott_domain_liftable_multinomial`):**
Every Scott-normal-form `FO²` sentence `(∀ x y, ψ(x, y)) ∧ (∀ r : Fin m, ∀ x, ∃ y, χ_r(x, y))`
equals the exact cell-partition multinomial sum of `skolemMatrix ψ χ`, whose summand count is
bounded by the fixed-degree polynomial `(n + 1) ^ (2 ^ (u + m + b) - 1)` in domain size `n`. -/
theorem fo2_scott_domain_liftable_multinomial (n : ℕ) {u b m : ℕ} {R : Type*} [CommRing R]
    (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b) (wt : FO2SymWeight u b R) :
    wfomcFO2Scott n ψ χ wt =
      ∑ k ∈ cellCompositions n (u + m) b,
        (Nat.multinomial Finset.univ k : R) *
          cellConfigWeight (skolemMatrix ψ χ) (skolemWeight wt) k ∧
    (cellCompositions n (u + m) b).card ≤ (n + 1) ^ (2 ^ (u + m + b) - 1) :=
  ⟨(wfomcFO2Scott_eq_universal_skolem n ψ χ wt).trans
      (wfomcFO2_eq_multinomial_sum n (skolemMatrix ψ χ) (skolemWeight wt)),
   card_cellCompositions_le_poly n (u + m) b⟩

end PNP.BVGS15FO2CellPartitionLiftCore
