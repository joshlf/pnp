/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PNP.MorgensternBoundedCoeffLinearLB

/-!
# Bounded-Coefficient Arithmetic Circuits, Bilinearization, and Matrix-Product Linear Slices

This module builds the circuit-model foundation for Ran Raz's `Ω_c(n² log n)` lower bound for
matrix multiplication (*SIAM J. Comput.* 32(5):1356–1369, 2003, *"On the Complexity of Matrix
Product"*, `doi:10.1137/s0097539702402147`; preliminary *STOC 2002*, pp. 144–153,
`doi:10.1145/509931.509932`):

1. **General Bounded-Coefficient Arithmetic Circuits (`ArithGate`, `MatMulArithCirc`):**
   - Straight-line DAG circuits over a commutative ring `R` taking `2 n²` matrix variable inputs
     `X_{i,j}, Y_{j,k}` (with no standalone constant inputs, as in Morgenstern 1973 and Raz 2003),
     bounded-coefficient linear combination gates `.lin α u β v` (`|α| ≤ c ∧ |β| ≤ c`), and
     unrestricted fan-in-2 multiplication gates `.mul u v`.
   - Includes an explicit repeated-squaring lemma (`repeatedSquaring_growth`) explaining why
     standalone constant inputs combined with unbounded multiplication gates generate scalars of
     size `2 ^ (2 ^ k)` in `k` gates, justifying the standard no-constant-input convention.
2. **Bounded-Coefficient Bilinear Circuits (`BilinMatMulCirc`):**
   - Three-stage decomposition built directly on `PNP.MorgensternBoundedCoeffLinearLB.LinFormCirc`:
     a `leftCirc` computing `M` linear forms `L_t(X)`, a `rightCirc` computing `M` linear forms
     `R_t(Y)`, `M` bilinear product gates `L_t(X) * R_t(Y)`, and an `outCirc` combining them into
     `X * Y`.
   - Embeds cleanly into `MatMulArithCirc` (`BilinMatMulCirc.toArithCirc`) with identical size
     and coefficient bound.
3. **Raz (2003) Exact Bilinearization Reduction (`MatMulArithCirc.bilinearize`):**
   - Evaluates any well-formed `c`-bounded (`1 ≤ c`) general arithmetic circuit `C` over the
     bivariate polynomial ring `Polynomial (Polynomial ℝ)` and projects into the 4-component dual
     ring `BiDual ℝ ≃ ℝ[t, s] / (t², s²)` to extract an equivalent `c`-bounded bilinear circuit
     `C.bilinearize` with zero scalar blowup (`c' = c`), `leftCirc.size ≤ C.size`,
     `rightCirc.size ≤ C.size`, `numMul ≤ 2 * C.size`, `outCirc.size ≤ C.size`, and total size
     `≤ 5 * C.size`.
4. **Morgenstern Minor Bound & Matrix-Product Linear-Slice Specialization:**
   - Lifts `PNP.MorgensternBoundedCoeffLinearLB.morgenstern_det_potential` to arbitrary `r × r`
     minors of rectangular `LinFormCirc` maps (`morgenstern_minor_potential`,
     `morgenstern_minor_sym_bound`).
   - Specializes `X = U` in a bilinear circuit (`BilinMatMulCirc.fixLeft U`) to obtain a linear
     circuit computing the Kronecker left-multiplication map `I_n ⊗ U`, proving the exact
     determinant identity `det((I_n ⊗ U)_{R×n, C×n}) = (det U_{R, C})^n`, the specialization
     potential inequality `morgenstern_fixLeft_minor_bound`, and the bilinear rank lower bound
     `n * n ≤ C.numMul`.
-/

namespace PNP.Raz03BoundedCoeffArithCircuitCore

open scoped BigOperators Matrix
open PNP.MorgensternBoundedCoeffLinearLB

/-! ## Section 1: Matrix–Vector Flattening & Kronecker Left-Multiplication -/

/-- Flatten an `n × n` matrix into a vector of length `n * n` via `finProdFinEquiv`. -/
def matToVec {R : Type} {n : Nat} (M : Matrix (Fin n) (Fin n) R) : Fin (n * n) → R :=
  fun p => M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Unflatten a vector of length `n * n` back into an `n × n` matrix via `finProdFinEquiv`. -/
def vecToMat {R : Type} {n : Nat} (v : Fin (n * n) → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => v (finProdFinEquiv (i, j))

/-- Round-trip identity `vecToMat (matToVec M) = M`. -/
@[simp] theorem vecToMat_matToVec {R : Type} {n : Nat} (M : Matrix (Fin n) (Fin n) R) :
    vecToMat (matToVec M) = M := by
  ext i j
  simp [vecToMat, matToVec]

/-- Round-trip identity `matToVec (vecToMat v) = v`. -/
@[simp] theorem matToVec_vecToMat {R : Type} {n : Nat} (v : Fin (n * n) → R) :
    matToVec (vecToMat v) = v := by
  ext p
  change v (finProdFinEquiv (finProdFinEquiv.symm p)) = v p
  rw [Equiv.apply_symm_apply]

/-- Kronecker left-multiplication matrix `leftMulMatrix U` of order `(n * n) × (n * n)`
representing the linear map `Y ↦ U * Y` in flattened coordinates. -/
def leftMulMatrix {R : Type} [Zero R] {n : Nat} (U : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n * n)) (Fin (n * n)) R :=
  Matrix.of fun p q =>
    let ip := finProdFinEquiv.symm p
    let iq := finProdFinEquiv.symm q
    if ip.2 = iq.2 then U ip.1 iq.1 else 0

/-- `leftMulMatrix U *ᵥ matToVec Y = matToVec (U * Y)` for all `U, Y : Matrix (Fin n) (Fin n) R`. -/
theorem leftMulMatrix_mulVec {R : Type} [CommRing R] {n : Nat}
    (U Y : Matrix (Fin n) (Fin n) R) :
    leftMulMatrix U *ᵥ matToVec Y = matToVec (U * Y) := by
  ext p
  rcases h : finProdFinEquiv.symm p with ⟨i, k⟩
  simp only [Matrix.mulVec, dotProduct, leftMulMatrix, matToVec, Matrix.of_apply, h,
    Matrix.mul_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk
    have hne : k ≠ l := Ne.symm hlk
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ k) hnot

/-- `leftMulMatrix 1 = 1` on `Fin (n * n)`. -/
theorem leftMulMatrix_one {R : Type} [CommRing R] (n : Nat) :
    leftMulMatrix (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext p q
  simp only [leftMulMatrix, Matrix.of_apply, Matrix.one_apply]
  rcases hp : finProdFinEquiv.symm p with ⟨i, k⟩
  rcases hq : finProdFinEquiv.symm q with ⟨j, l⟩
  have hpq : p = q ↔ i = j ∧ k = l := by
    rw [← finProdFinEquiv.symm.injective.eq_iff, hp, hq, Prod.mk.injEq]
  by_cases hkl : k = l
  · subst hkl
    by_cases hij : i = j
    · subst hij
      have heq : p = q := hpq.mpr ⟨rfl, rfl⟩
      simp [heq]
    · have hne : p ≠ q := fun h => hij (hpq.mp h).1
      simp [hij, hne]
  · have hne : p ≠ q := fun h => hkl (hpq.mp h).2
    simp [hkl, hne]

/-- Row/column embedding of `Fin m × Fin n` into `Fin (n * n)` selecting rows `R : Fin m ↪ Fin n`
across all `n` columns. -/
def kronSliceEmb {n m : Nat} (R : Fin m ↪ Fin n) : Fin (m * n) ↪ Fin (n * n) where
  toFun idx :=
    let p := finProdFinEquiv.symm idx
    finProdFinEquiv (R p.1, p.2)
  inj' a b h := by
    have h1 := finProdFinEquiv.injective h
    rw [Prod.mk.injEq] at h1
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (R.injective h1.1) h1.2

/-- Exact determinant of a Kronecker block submatrix of `leftMulMatrix U`:
`det ((leftMulMatrix U).submatrix (kronSliceEmb R) (kronSliceEmb C)) = (det (U.submatrix R C)) ^ n`. -/
theorem leftMulMatrix_submatrix_det {S : Type} [CommRing S] {n m : Nat}
    (U : Matrix (Fin n) (Fin n) S) (R C : Fin m ↪ Fin n) :
    ((leftMulMatrix U).submatrix (kronSliceEmb R) (kronSliceEmb C)).det =
      (U.submatrix R C).det ^ n := by
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  have hconj :
      ((leftMulMatrix U).submatrix (kronSliceEmb R) (kronSliceEmb C)).det =
        (((leftMulMatrix U).submatrix (kronSliceEmb R) (kronSliceEmb C)).submatrix e e).det :=
    (Matrix.det_submatrix_equiv_self e _).symm
  rw [hconj]
  have hblk :
      (((leftMulMatrix U).submatrix (kronSliceEmb R) (kronSliceEmb C)).submatrix e e) =
        Matrix.blockDiagonal (fun _ : Fin n => U.submatrix R C) := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    have h1 : kronSliceEmb R (e (i₁, k₁)) = finProdFinEquiv (R i₁, k₁) := by
      change finProdFinEquiv (R (finProdFinEquiv.symm (finProdFinEquiv (i₁, k₁))).1,
        (finProdFinEquiv.symm (finProdFinEquiv (i₁, k₁))).2) = _
      rw [Equiv.symm_apply_apply]
    have h2 : kronSliceEmb C (e (i₂, k₂)) = finProdFinEquiv (C i₂, k₂) := by
      change finProdFinEquiv (C (finProdFinEquiv.symm (finProdFinEquiv (i₂, k₂))).1,
        (finProdFinEquiv.symm (finProdFinEquiv (i₂, k₂))).2) = _
      rw [Equiv.symm_apply_apply]
    simp only [Matrix.submatrix_apply, h1, h2, leftMulMatrix, Matrix.of_apply,
      Equiv.symm_apply_apply, Matrix.blockDiagonal_apply]
  rw [hblk, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## Section 2: General Bounded-Coefficient Arithmetic Circuits -/

/-- A gate in a general arithmetic straight-line DAG over `R`: either a two-input linear combination
`.lin α u β v` computing `α * w_u + β * w_v`, or a fan-in-2 product `.mul u v` computing
`w_u * w_v`. -/
inductive ArithGate (R : Type) : Type
  | lin (α : R) (u : Nat) (β : R) (v : Nat) : ArithGate R
  | mul (u : Nat) (v : Nat) : ArithGate R
  deriving Repr, DecidableEq

/-- Acyclic wire-index validity check for an arithmetic gate emitted at wire `idx`. -/
def ArithGate.valid {R : Type} (idx : Nat) : ArithGate R → Bool
  | .lin _ u _ v => decide (u < idx) && decide (v < idx)
  | .mul u v     => decide (u < idx) && decide (v < idx)

/-- Symmetric coefficient bound `|α| ≤ c ∧ |β| ≤ c` on linear gates (multiplication gates are
unweighted). -/
def ArithGate.SymBounded {R : Type} [LinearOrder R] [Ring R] (c : R) : ArithGate R → Prop
  | .lin α _ β _ => |α| ≤ c ∧ |β| ≤ c
  | .mul _ _     => True

/-- Boolean validity predicate over a list of arithmetic gates starting at wire offset `idx`. -/
def arithGatesValidFrom {R : Type} (idx : Nat) : List (ArithGate R) → Bool
  | []      => true
  | g :: gs => g.valid idx && arithGatesValidFrom (idx + 1) gs

/-- Validity of concatenated arithmetic gate lists splits at `idx + gs₁.length`. -/
theorem arithGatesValidFrom_append {R : Type} (idx : Nat)
    (gs₁ gs₂ : List (ArithGate R)) :
    arithGatesValidFrom idx (gs₁ ++ gs₂) =
      (arithGatesValidFrom idx gs₁ && arithGatesValidFrom (idx + gs₁.length) gs₂) := by
  induction gs₁ generalizing idx with
  | nil => simp [arithGatesValidFrom]
  | cons g gs₁ ih =>
      simp only [List.cons_append, arithGatesValidFrom, List.length_cons, ih, Bool.and_assoc]
      rw [Nat.add_right_comm, Nat.add_assoc]

/-- General straight-line arithmetic circuit computing an `n × n` matrix from two `n × n` input
matrices `X` (wires `0 .. n² - 1`) and `Y` (wires `n² .. 2 n² - 1`), with no standalone constant
inputs. -/
structure MatMulArithCirc (R : Type) (n : Nat) : Type where
  gates   : List (ArithGate R)
  outputs : Fin n → Fin n → Nat

/-- Gate count (excluding the `2 n²` free input wires). -/
def MatMulArithCirc.size {R : Type} {n : Nat} (C : MatMulArithCirc R n) : Nat :=
  C.gates.length

/-- Number of multiplication gates in `C`. -/
def MatMulArithCirc.mulCount {R : Type} {n : Nat} (C : MatMulArithCirc R n) : Nat :=
  C.gates.countP fun g => match g with | .mul _ _ => true | .lin _ _ _ _ => false

/-- Structural well-formedness: every gate references strictly earlier wires and every output wire
is in range `< 2 * n² + C.size`. -/
def MatMulArithCirc.WellFormed {R : Type} {n : Nat} (C : MatMulArithCirc R n) : Bool :=
  arithGatesValidFrom (2 * (n * n)) C.gates &&
    (List.finRange n).all fun i =>
      (List.finRange n).all fun k =>
        decide (C.outputs i k < 2 * (n * n) + C.gates.length)

/-- Symmetric coefficient bound `c` across every linear gate of `C`. -/
def MatMulArithCirc.AllSymBounded {R : Type} [LinearOrder R] [Ring R] {n : Nat}
    (c : R) (C : MatMulArithCirc R n) : Prop :=
  ∀ g ∈ C.gates, g.SymBounded c

/-- Evaluate arithmetic gates over a target commutative ring `S` via a scalar homomorphism
`φ : R →+* S`, starting from an existing wire list `ws`. -/
def evalArithWiresFromHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (ws : List S) (gs : List (ArithGate R)) : List S :=
  gs.foldl
    (fun acc g =>
      match g with
      | .lin α u β v => acc ++ [φ α * acc.getD u 0 + φ β * acc.getD v 0]
      | .mul u v     => acc ++ [acc.getD u 0 * acc.getD v 0])
    ws

/-- Evaluate arithmetic gates over `R` directly. -/
def evalArithWiresFrom {R : Type} [CommRing R] (ws : List R) (gs : List (ArithGate R)) : List R :=
  evalArithWiresFromHom (RingHom.id R) ws gs

/-- Initial `2 * n²` wire values `[vec X, vec Y]`. -/
def initMatMulWires {R : Type} {n : Nat} (X Y : Matrix (Fin n) (Fin n) R) : List R :=
  initWireVals (matToVec X) ++ initWireVals (matToVec Y)

/-- Matrix output computed by `C : MatMulArithCirc R n` on `(X, Y)`. -/
def MatMulArithCirc.eval {R : Type} [CommRing R] {n : Nat}
    (C : MatMulArithCirc R n) (X Y : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  let ws := evalArithWiresFrom (initMatMulWires X Y) C.gates
  Matrix.of fun i k => ws.getD (C.outputs i k) 0

/-- Specification predicate: `C` computes the matrix product `X * Y` on every pair of `n × n`
matrices over `R`. -/
def MatMulArithCirc.ComputesMatMul {R : Type} [CommRing R] {n : Nat}
    (C : MatMulArithCirc R n) : Prop :=
  ∀ X Y : Matrix (Fin n) (Fin n) R, C.eval X Y = X * Y

/-- Repeated squaring from a constant wire `2` reaches `2 ^ (2 ^ k)` in `k` multiplication gates
(demonstrating why standalone constant inputs combined with unrestricted `.mul` gates defeat
bounded-coefficient restrictions in `O(log log M)` gates). -/
def repeatedSquaringGates {R : Type} : Nat → List (ArithGate R)
  | 0     => []
  | k + 1 => repeatedSquaringGates k ++ [.mul k k]

/-- Exact value of the final wire after `k` repeated squaring gates starting from `[2]`. -/
theorem repeatedSquaring_growth {R : Type} [CommRing R] (k : Nat) :
    (evalArithWiresFrom [(2 : R)] (repeatedSquaringGates (R := R) k)).length = k + 1 ∧
      (evalArithWiresFrom [(2 : R)] (repeatedSquaringGates (R := R) k)).getD k 0 =
        (2 : R) ^ (2 ^ k) := by
  induction k with
  | zero =>
      simp [repeatedSquaringGates, evalArithWiresFrom, evalArithWiresFromHom]
  | succ k ih =>
      simp only [repeatedSquaringGates, evalArithWiresFrom, evalArithWiresFromHom,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      set ws := evalArithWiresFrom [(2 : R)] (repeatedSquaringGates (R := R) k)
      change (ws ++ [ws.getD k 0 * ws.getD k 0]).length = k + 1 + 1 ∧
        (ws ++ [ws.getD k 0 * ws.getD k 0]).getD (k + 1) 0 = (2 : R) ^ (2 ^ (k + 1))
      refine ⟨by rw [List.length_append, List.length_singleton, ih.1], ?_⟩
      rw [← ih.1, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, ih.1, ih.2]
      rw [← pow_add, ← Nat.mul_two, ← Nat.pow_succ]

private theorem list_getD_append_left' {α : Type} (xs ys : List α) (d : α)
    {k : Nat} (hk : k < xs.length) :
    (xs ++ ys).getD k d = xs.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem list_getD_snoc_self' {α : Type} (xs : List α) (a d : α) :
    (xs ++ [a]).getD xs.length d = a := by
  simp [List.getD_eq_getElem?_getD]

private theorem list_getD_map {α β : Type} (f : α → β) (xs : List α) (k : Nat) (d : α) :
    (xs.map f).getD k (f d) = f (xs.getD k d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[k]? <;> rfl

/-- Ring-homomorphism functoriality for `evalArithWiresFromHom`. -/
theorem evalArithWiresFromHom_map {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) (ws : List S) (gs : List (ArithGate R)) :
    (evalArithWiresFromHom φ ws gs).map ψ =
      evalArithWiresFromHom (ψ.comp φ) (ws.map ψ) gs := by
  induction gs generalizing ws with
  | nil => simp [evalArithWiresFromHom]
  | cons g gs ih =>
      cases g with
      | lin α u β v =>
          simp only [evalArithWiresFromHom, List.foldl_cons]
          change (evalArithWiresFromHom φ _ gs).map ψ = _
          rw [ih]
          congr 1
          simp only [List.map_append, List.map_cons, List.map_nil, map_add, map_mul,
            RingHom.comp_apply]
          rw [← map_zero ψ, list_getD_map, list_getD_map]
      | mul u v =>
          simp only [evalArithWiresFromHom, List.foldl_cons]
          change (evalArithWiresFromHom φ _ gs).map ψ = _
          rw [ih]
          congr 1
          simp only [List.map_append, List.map_cons, List.map_nil, map_mul]
          rw [← map_zero ψ, list_getD_map, list_getD_map]

/-- Wire-list length after evaluating `gs` via `evalArithWiresFromHom`. -/
theorem evalArithWiresFromHom_length {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (ws : List S) (gs : List (ArithGate R)) :
    (evalArithWiresFromHom φ ws gs).length = ws.length + gs.length := by
  induction gs generalizing ws with
  | nil => simp [evalArithWiresFromHom]
  | cons g gs ih =>
      cases g with
      | lin α u β v =>
          simp only [evalArithWiresFromHom, List.foldl_cons, List.length_cons]
          change (evalArithWiresFromHom φ _ gs).length = _
          rw [ih, List.length_append, List.length_singleton]; omega
      | mul u v =>
          simp only [evalArithWiresFromHom, List.foldl_cons, List.length_cons]
          change (evalArithWiresFromHom φ _ gs).length = _
          rw [ih, List.length_append, List.length_singleton]; omega

/-! ## Section 3: Bounded-Coefficient Bilinear Circuits -/

/-- Three-stage bilinear arithmetic circuit computing an `n × n` matrix product over `R`:
- `leftCirc` computes `numMul` linear forms `L_t(X)` from `matToVec X`,
- `rightCirc` computes `numMul` linear forms `R_t(Y)` from `matToVec Y`,
- `numMul` product gates form `P_t = L_t(X) * R_t(Y)`,
- `outCirc` computes `matToVec (X * Y)` from `P`. -/
structure BilinMatMulCirc (R : Type) (n : Nat) : Type where
  numMul    : Nat
  leftCirc  : LinFormCirc R (n * n) numMul
  rightCirc : LinFormCirc R (n * n) numMul
  outCirc   : LinFormCirc R numMul (n * n)

/-- Structural well-formedness of all three linear subcircuits. -/
def BilinMatMulCirc.WellFormed {R : Type} {n : Nat} (C : BilinMatMulCirc R n) : Bool :=
  C.leftCirc.WellFormed && C.rightCirc.WellFormed && C.outCirc.WellFormed

/-- Symmetric coefficient bound `|α| ≤ c ∧ |β| ≤ c` across all linear gates of `C`. -/
def BilinMatMulCirc.AllSymBounded {R : Type} [LinearOrder R] [Ring R] {n : Nat}
    (c : R) (C : BilinMatMulCirc R n) : Prop :=
  C.leftCirc.AllSymBounded c ∧ C.rightCirc.AllSymBounded c ∧ C.outCirc.AllSymBounded c

/-- Total gate count of a bilinear circuit: all linear gates plus the `numMul` product gates. -/
def BilinMatMulCirc.size {R : Type} {n : Nat} (C : BilinMatMulCirc R n) : Nat :=
  C.leftCirc.size + C.rightCirc.size + C.numMul + C.outCirc.size

/-- Evaluate a bilinear circuit on `(X, Y)`. -/
def BilinMatMulCirc.eval {R : Type} [Ring R] {n : Nat}
    (C : BilinMatMulCirc R n) (X Y : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  let l := C.leftCirc.evalVec (matToVec X)
  let r := C.rightCirc.evalVec (matToVec Y)
  vecToMat (C.outCirc.evalVec fun t => l t * r t)

/-- Specification predicate: `C` computes `X * Y` for all `X, Y : Matrix (Fin n) (Fin n) R`. -/
def BilinMatMulCirc.ComputesMatMul {R : Type} [Ring R] {n : Nat}
    (C : BilinMatMulCirc R n) : Prop :=
  ∀ X Y : Matrix (Fin n) (Fin n) R, C.eval X Y = X * Y

/-- Remap wire indices in a `LinFormGate` via `f : Nat → Nat`. -/
def remapLinGate {R : Type} (f : Nat → Nat) : LinFormGate R → LinFormGate R
  | .lin α u β v => .lin α (f u) β (f v)

/-- Embed a `LinFormGate` as an `ArithGate` after remapping wire indices via `f`. -/
def linGateToArith {R : Type} (f : Nat → Nat) : LinFormGate R → ArithGate R
  | .lin α u β v => .lin α (f u) β (f v)

/-- Embed a `BilinMatMulCirc` as a general `MatMulArithCirc` with identical size and coefficient
bound. -/
def BilinMatMulCirc.toArithCirc {R : Type} {n : Nat} (C : BilinMatMulCirc R n) :
    MatMulArithCirc R n :=
  let N := n * n
  let sL := C.leftCirc.size
  let sR := C.rightCirc.size
  let M := C.numMul
  let mapL : Nat → Nat := fun w => if w < N then w else w + N
  let mapR : Nat → Nat := fun w => if w < N then N + w else N + sL + w
  let mapO : Nat → Nat := fun w => 2 * N + sL + sR + w
  let gsL := C.leftCirc.gates.map (linGateToArith mapL)
  let gsR := C.rightCirc.gates.map (linGateToArith mapR)
  let gsM := (List.finRange M).map fun t =>
    ArithGate.mul (mapL (C.leftCirc.outputs t)) (mapR (C.rightCirc.outputs t))
  let gsO := C.outCirc.gates.map (linGateToArith mapO)
  { gates := gsL ++ gsR ++ gsM ++ gsO
    outputs := fun i k => mapO (C.outCirc.outputs (finProdFinEquiv (i, k))) }

private theorem arithGatesValidFrom_map_lin {R : Type} (f : Nat → Nat) (idx base : Nat)
    (gs : List (LinFormGate R))
    (hvalid : linFormGatesValidFrom base gs = true)
    (hf : ∀ k < gs.length, ∀ w < base + k, f w < idx + k) :
    arithGatesValidFrom idx (gs.map (linGateToArith f)) = true := by
  induction gs generalizing idx base with
  | nil => rfl
  | cons g gs ih =>
      rcases g with ⟨α, u, β, v⟩
      simp only [linFormGatesValidFrom, LinFormGate.valid, Bool.and_eq_true,
        decide_eq_true_eq] at hvalid
      simp only [List.map_cons, arithGatesValidFrom, linGateToArith, ArithGate.valid,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hf 0 (by simp) u (by omega), hf 0 (by simp) v (by omega)⟩, ?_⟩
      apply ih (idx + 1) (base + 1) hvalid.2
      intro k hk w hw
      have h1 := hf (k + 1) (by simp [hk]) w (by omega)
      omega

private theorem evalArithWiresFrom_append {R : Type} [CommRing R]
    (ws : List R) (gs₁ gs₂ : List (ArithGate R)) :
    evalArithWiresFrom ws (gs₁ ++ gs₂) = evalArithWiresFrom (evalArithWiresFrom ws gs₁) gs₂ := by
  simp [evalArithWiresFrom, evalArithWiresFromHom, List.foldl_append]

private theorem evalArithWiresFrom_prefix {R : Type} [CommRing R]
    (ws : List R) (gs : List (ArithGate R)) {w : Nat} (hw : w < ws.length) :
    (evalArithWiresFrom ws gs).getD w 0 = ws.getD w 0 := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
      cases g with
      | lin α u β v =>
          simp only [evalArithWiresFrom, evalArithWiresFromHom, List.foldl_cons]
          have hw' : w < (ws ++ [RingHom.id R α * ws.getD u 0 + RingHom.id R β * ws.getD v 0]).length := by
            rw [List.length_append]; omega
          change (evalArithWiresFrom _ gs).getD w 0 = _
          rw [ih _ hw', list_getD_append_left' ws _ 0 hw]
      | mul u v =>
          simp only [evalArithWiresFrom, evalArithWiresFromHom, List.foldl_cons]
          have hw' : w < (ws ++ [ws.getD u 0 * ws.getD v 0]).length := by
            rw [List.length_append]; omega
          change (evalArithWiresFrom _ gs).getD w 0 = _
          rw [ih _ hw', list_getD_append_left' ws _ 0 hw]

private theorem evalArithWiresFrom_sim_lin {R : Type} [CommRing R]
    (f : Nat → Nat) (base : Nat) (wsA wsL : List R) (gs : List (LinFormGate R))
    (hlenL : wsL.length = base)
    (hf_in : ∀ w < base, wsA.getD (f w) 0 = wsL.getD w 0 ∧ f w < wsA.length)
    (hf_new : ∀ k < gs.length, f (base + k) = wsA.length + k)
    (hvalid : linFormGatesValidFrom base gs = true) :
    ∀ w < base + gs.length,
      (evalArithWiresFrom wsA (gs.map (linGateToArith f))).getD (f w) 0 =
        (evalLinFormWiresFrom wsL gs).getD w 0 := by
  induction gs generalizing base wsA wsL with
  | nil =>
      intro w hw
      exact (hf_in w (by simpa using hw)).1
  | cons g gs ih =>
      rcases g with ⟨α, u, β, v⟩
      simp only [linFormGatesValidFrom, LinFormGate.valid, Bool.and_eq_true,
        decide_eq_true_eq] at hvalid
      simp only [List.map_cons, linGateToArith, evalArithWiresFrom, evalArithWiresFromHom,
        evalLinFormWiresFrom, List.foldl_cons, RingHom.id_apply]
      set valA := α * wsA.getD (f u) 0 + β * wsA.getD (f v) 0
      set valL := α * wsL.getD u 0 + β * wsL.getD v 0
      have hval : valA = valL := by
        simp only [valA, valL, (hf_in u hvalid.1.1).1, (hf_in v hvalid.1.2).1]
      set wsA1 := wsA ++ [valA]
      set wsL1 := wsL ++ [valL]
      have hlenL1 : wsL1.length = base + 1 := by simp [wsL1, hlenL]
      have hf_in1 : ∀ w < base + 1, wsA1.getD (f w) 0 = wsL1.getD w 0 ∧ f w < wsA1.length := by
        intro w hw
        by_cases hlt : w < base
        · have hprev := hf_in w hlt
          refine ⟨?_, by simp [wsA1]; omega⟩
          rw [show wsA1 = wsA ++ [valA] from rfl, show wsL1 = wsL ++ [valL] from rfl,
            list_getD_append_left' wsA _ 0 hprev.2,
            list_getD_append_left' wsL _ 0 (hlenL ▸ hlt), hprev.1]
        · have heq : w = base := by omega
          have hf0 : f base = wsA.length := by simpa using hf_new 0 (by simp)
          rw [heq, hf0]
          refine ⟨?_, by simp [wsA1]⟩
          rw [show wsA1 = wsA ++ [valA] from rfl, list_getD_snoc_self',
            show wsL1 = wsL ++ [valL] from rfl, ← hlenL, list_getD_snoc_self', hval]
      have hf_new1 : ∀ k < gs.length, f (base + 1 + k) = wsA1.length + k := by
        intro k hk
        have h := hf_new (k + 1) (by simp [hk])
        rw [show base + 1 + k = base + (k + 1) by omega, h]
        simp only [wsA1, List.length_append, List.length_singleton]
        omega
      intro w hw
      have hw' : w < base + 1 + gs.length := by simp only [List.length_cons] at hw; omega
      exact ih (base + 1) wsA1 wsL1 hlenL1 hf_in1 hf_new1 hvalid.2 w hw'

/-- Embedding specification for `BilinMatMulCirc.toArithCirc`: preserves well-formedness, size,
symmetric coefficient bound, and exact evaluation semantics. -/
theorem BilinMatMulCirc.toArithCirc_spec {R : Type} [CommRing R] [LinearOrder R]
    {n : Nat} (C : BilinMatMulCirc R n) (hWF : C.WellFormed = true)
    (c : R) (hb : C.AllSymBounded c) :
    let A := C.toArithCirc
    A.WellFormed = true ∧
    A.size = C.size ∧
    A.AllSymBounded c ∧
    (∀ X Y : Matrix (Fin n) (Fin n) R, A.eval X Y = C.eval X Y) := by
  simp only [BilinMatMulCirc.WellFormed, LinFormCirc.WellFormed, Bool.and_eq_true,
    List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies] at hWF
  rcases hWF with ⟨⟨⟨hLval, hLout⟩, ⟨hRval, hRout⟩⟩, ⟨hOval, hOout⟩⟩
  set N := n * n
  set sL := C.leftCirc.size
  set sR := C.rightCirc.size
  set M := C.numMul
  let mapL : Nat → Nat := fun w => if w < N then w else w + N
  let mapR : Nat → Nat := fun w => if w < N then N + w else N + sL + w
  let mapO : Nat → Nat := fun w => 2 * N + sL + sR + w
  have hsize : C.toArithCirc.size = C.size := by
    simp [BilinMatMulCirc.toArithCirc, MatMulArithCirc.size, BilinMatMulCirc.size,
      LinFormCirc.size, Nat.add_assoc]
  have hL_map_lt : ∀ w < N + sL, mapL w < 2 * N + sL := fun w hw => by
    dsimp only [mapL]; split_ifs <;> omega
  have hR_map_lt : ∀ w < N + sR, mapR w < 2 * N + sL + sR := fun w hw => by
    dsimp only [mapR]; split_ifs <;> omega
  have hAWF : C.toArithCirc.WellFormed = true := by
    simp only [MatMulArithCirc.WellFormed, BilinMatMulCirc.toArithCirc, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, true_implies]
    refine ⟨?_, ?_⟩
    · rw [arithGatesValidFrom_append, arithGatesValidFrom_append, arithGatesValidFrom_append]
      simp only [List.length_append, List.length_map, List.length_finRange, Bool.and_eq_true]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact arithGatesValidFrom_map_lin mapL (2 * N) N C.leftCirc.gates hLval fun k _ w hw => by
          dsimp only [mapL]; split_ifs <;> omega
      · exact arithGatesValidFrom_map_lin mapR (2 * N + C.leftCirc.gates.length) N
          C.rightCirc.gates hRval fun k _ w hw => by
            dsimp only [mapR, sL, LinFormCirc.size]; split_ifs <;> omega
      · have hm_val : ∀ (off : Nat) (xs : List (Fin M)),
            2 * N + sL + sR ≤ off →
            arithGatesValidFrom off (xs.map fun t =>
              ArithGate.mul (R := R) (mapL (C.leftCirc.outputs t))
                (mapR (C.rightCirc.outputs t))) = true := by
          intro off xs hoff
          induction xs generalizing off with
          | nil => rfl
          | cons t xs ih =>
              simp only [List.map_cons, arithGatesValidFrom, ArithGate.valid, Bool.and_eq_true,
                decide_eq_true_eq]
              refine ⟨⟨?_, ?_⟩, ih (off + 1) (by omega)⟩
              · exact lt_of_lt_of_le (hL_map_lt _ (hLout t)) (by omega)
              · exact lt_of_lt_of_le (hR_map_lt _ (hRout t)) (by omega)
        exact hm_val _ (List.finRange M) (by simp only [sL, sR, LinFormCirc.size]; omega)
      · exact arithGatesValidFrom_map_lin mapO
          (2 * N + (C.leftCirc.gates.length + C.rightCirc.gates.length + M)) M
          C.outCirc.gates hOval fun k _ w hw => by
            dsimp only [mapO, sL, sR, LinFormCirc.size]; omega
    · intro i k
      simp only [decide_eq_true_eq, List.length_append, List.length_map, List.length_finRange]
      have ho := hOout (finProdFinEquiv (i, k))
      change 2 * (n * n) + C.leftCirc.gates.length + C.rightCirc.gates.length +
        C.outCirc.outputs (finProdFinEquiv (i, k)) <
        2 * (n * n) + (C.leftCirc.gates.length + C.rightCirc.gates.length + C.numMul +
          C.outCirc.gates.length)
      omega
  have hAbnd : C.toArithCirc.AllSymBounded c := by
    intro g hg
    simp only [BilinMatMulCirc.toArithCirc, List.mem_append, List.mem_map] at hg
    rcases hg with (((⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩) | ⟨t, _, rfl⟩) | ⟨g', hg', rfl⟩)
    · rcases g' with ⟨α, u, β, v⟩; exact hb.1 _ hg'
    · rcases g' with ⟨α, u, β, v⟩; exact hb.2.1 _ hg'
    · trivial
    · rcases g' with ⟨α, u, β, v⟩; exact hb.2.2 _ hg'
  have heval : ∀ X Y : Matrix (Fin n) (Fin n) R, C.toArithCirc.eval X Y = C.eval X Y := by
    intro X Y
    set ws0 := initMatMulWires X Y
    have hws0_len : ws0.length = 2 * N := by
      simp [ws0, initMatMulWires, initWireVals, N]; omega
    set gsL := C.leftCirc.gates.map (linGateToArith mapL)
    set gsR := C.rightCirc.gates.map (linGateToArith mapR)
    set gsM := (List.finRange M).map fun t =>
      ArithGate.mul (mapL (C.leftCirc.outputs t)) (mapR (C.rightCirc.outputs t))
    set gsO := C.outCirc.gates.map (linGateToArith mapO)
    set ws1 := evalArithWiresFrom ws0 gsL
    set ws2 := evalArithWiresFrom ws1 gsR
    set ws3 := evalArithWiresFrom ws2 gsM
    set ws4 := evalArithWiresFrom ws3 gsO
    have hws1_len : ws1.length = 2 * N + sL := by
      simp [ws1, evalArithWiresFrom, evalArithWiresFromHom_length, hws0_len, gsL, sL,
        LinFormCirc.size]
    have hws2_len : ws2.length = 2 * N + sL + sR := by
      simp [ws2, evalArithWiresFrom, evalArithWiresFromHom_length, hws1_len, gsR, sR,
        LinFormCirc.size]
    have hws3_len : ws3.length = 2 * N + sL + sR + M := by
      simp [ws3, evalArithWiresFrom, evalArithWiresFromHom_length, hws2_len, gsM]
    have hsimL : ∀ w < N + sL,
        ws1.getD (mapL w) 0 = (evalLinFormWiresFrom (initWireVals (matToVec X)) C.leftCirc.gates).getD w 0 := by
      apply evalArithWiresFrom_sim_lin mapL N ws0 (initWireVals (matToVec X)) C.leftCirc.gates
      · simp [initWireVals, N]
      · intro w hw
        have hmw : mapL w = w := by simp [mapL, hw]
        rw [hmw]
        refine ⟨?_, by omega⟩
        simp only [ws0, initMatMulWires]
        have hlenX : (initWireVals (matToVec X)).length = N := by simp [initWireVals, N]
        exact list_getD_append_left' _ _ 0 (hlenX ▸ hw)
      · intro k _
        simp only [mapL, show ¬ (N + k < N) by omega, ↓reduceIte]; omega
      · exact hLval
    have hsimR : ∀ w < N + sR,
        ws2.getD (mapR w) 0 = (evalLinFormWiresFrom (initWireVals (matToVec Y)) C.rightCirc.gates).getD w 0 := by
      apply evalArithWiresFrom_sim_lin mapR N ws1 (initWireVals (matToVec Y)) C.rightCirc.gates
      · simp [initWireVals, N]
      · intro w hw
        have hmw : mapR w = N + w := by simp [mapR, hw]
        rw [hmw]
        have hlt0 : N + w < ws0.length := by omega
        refine ⟨?_, by omega⟩
        rw [show ws1 = evalArithWiresFrom ws0 gsL from rfl, evalArithWiresFrom_prefix ws0 gsL hlt0]
        simp only [ws0, initMatMulWires, List.getD_eq_getElem?_getD]
        have hlenX : (initWireVals (matToVec X)).length = N := by simp [initWireVals, N]
        rw [List.getElem?_append_right (by omega), hlenX, Nat.add_sub_cancel_left]
      · intro k _
        simp only [mapR, show ¬ (N + k < N) by omega, ↓reduceIte]; omega
      · exact hRval
    have hws2_L : ∀ t : Fin M, ws2.getD (mapL (C.leftCirc.outputs t)) 0 =
        C.leftCirc.evalVec (matToVec X) t := fun t => by
      have hlt : mapL (C.leftCirc.outputs t) < ws1.length := by
        rw [hws1_len]; exact hL_map_lt _ (hLout t)
      rw [show ws2 = evalArithWiresFrom ws1 gsR from rfl, evalArithWiresFrom_prefix ws1 gsR hlt]
      exact hsimL _ (hLout t)
    have hws2_R : ∀ t : Fin M, ws2.getD (mapR (C.rightCirc.outputs t)) 0 =
        C.rightCirc.evalVec (matToVec Y) t := fun t => hsimR _ (hRout t)
    have hmul_step : ∀ (wcur : List R) (xs : List (Fin M)),
        (∀ t : Fin M, wcur.getD (mapL (C.leftCirc.outputs t)) 0 = C.leftCirc.evalVec (matToVec X) t ∧
          wcur.getD (mapR (C.rightCirc.outputs t)) 0 = C.rightCirc.evalVec (matToVec Y) t ∧
          mapL (C.leftCirc.outputs t) < wcur.length ∧ mapR (C.rightCirc.outputs t) < wcur.length) →
        ∀ (idx : Nat) (hidx : idx < xs.length),
          (evalArithWiresFrom wcur (xs.map fun t =>
            ArithGate.mul (mapL (C.leftCirc.outputs t)) (mapR (C.rightCirc.outputs t)))).getD
              (wcur.length + idx) 0 =
            C.leftCirc.evalVec (matToVec X) (xs[idx]'hidx) *
              C.rightCirc.evalVec (matToVec Y) (xs[idx]'hidx) := by
      intro wcur xs hwcur idx hidx
      induction xs generalizing wcur idx with
      | nil => simp at hidx
      | cons t xs ih =>
          simp only [List.map_cons, evalArithWiresFrom, evalArithWiresFromHom, List.foldl_cons]
          set w1 := wcur ++ [wcur.getD (mapL (C.leftCirc.outputs t)) 0 *
            wcur.getD (mapR (C.rightCirc.outputs t)) 0]
          cases idx with
          | zero =>
              simp only [Nat.add_zero, List.getElem_cons_zero]
              change (evalArithWiresFrom w1 _).getD wcur.length 0 = _
              rw [evalArithWiresFrom_prefix w1 _ (by simp [w1])]
              simp only [w1, list_getD_snoc_self', (hwcur t).1, (hwcur t).2.1]
          | succ idx =>
              have hidx' : idx < xs.length := Nat.lt_of_succ_lt_succ hidx
              have hw1_len : w1.length = wcur.length + 1 := by simp [w1]
              have hw1_inv : ∀ t' : Fin M,
                  w1.getD (mapL (C.leftCirc.outputs t')) 0 = C.leftCirc.evalVec (matToVec X) t' ∧
                  w1.getD (mapR (C.rightCirc.outputs t')) 0 = C.rightCirc.evalVec (matToVec Y) t' ∧
                  mapL (C.leftCirc.outputs t') < w1.length ∧
                  mapR (C.rightCirc.outputs t') < w1.length := fun t' => by
                have h' := hwcur t'
                refine ⟨?_, ?_, by omega, by omega⟩
                · rw [show w1 = wcur ++ _ from rfl, list_getD_append_left' wcur _ 0 h'.2.2.1, h'.1]
                · rw [show w1 = wcur ++ _ from rfl, list_getD_append_left' wcur _ 0 h'.2.2.2, h'.2.1]
              have hrec := ih w1 hw1_inv idx hidx'
              rw [hw1_len, Nat.add_assoc, Nat.add_comm 1 idx] at hrec
              exact hrec
    let prodVec : Fin M → R := fun t =>
      C.leftCirc.evalVec (matToVec X) t * C.rightCirc.evalVec (matToVec Y) t
    have hsimO : ∀ w < M + C.outCirc.gates.length,
        ws4.getD (mapO w) 0 = (evalLinFormWiresFrom (initWireVals prodVec) C.outCirc.gates).getD w 0 := by
      apply evalArithWiresFrom_sim_lin mapO M ws3 (initWireVals prodVec) C.outCirc.gates
      · simp [initWireVals]
      · intro w hw
        have hm := hmul_step ws2 (List.finRange M) (fun t =>
          ⟨hws2_L t, hws2_R t,
            lt_of_lt_of_le (hL_map_lt _ (hLout t)) (by omega),
            by rw [hws2_len]; exact hR_map_lt _ (hRout t)⟩) w (by simp [hw])
        simp only [hws2_len, List.getElem_finRange] at hm
        refine ⟨?_, by dsimp only [mapO]; omega⟩
        change ws3.getD (2 * N + sL + sR + w) 0 = _
        rw [hm]
        simp [initWireVals, prodVec, List.getD_eq_getElem?_getD, List.getElem_finRange, hw]
      · intro k _
        dsimp only [mapO]; omega
      · exact hOval
    ext i k
    simp only [MatMulArithCirc.eval, BilinMatMulCirc.eval, vecToMat, Matrix.of_apply,
      BilinMatMulCirc.toArithCirc, LinFormCirc.evalVec]
    rw [evalArithWiresFrom_append, evalArithWiresFrom_append, evalArithWiresFrom_append]
    exact hsimO (C.outCirc.outputs (finProdFinEquiv (i, k))) (hOout (finProdFinEquiv (i, k)))
  exact ⟨hAWF, hsize, hAbnd, heval⟩

/-! ## Section 4: Dual Ring `BiDual` and Raz (2003) Exact Bilinearization Reduction -/

/-- Truncated bivariate dual ring `R[t, s] / (t², s²)` with components `(c0, cx, cy, cxy)`
representing `c0 + cx * t + cy * s + cxy * t * s`. -/
@[ext]
structure BiDual (R : Type) : Type where
  c0  : R
  cx  : R
  cy  : R
  cxy : R
  deriving Repr, DecidableEq

/-- Zero element of `BiDual R`. -/
instance instZeroBiDual {R : Type} [Zero R] : Zero (BiDual R) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Multiplicative identity of `BiDual R`. -/
instance instOneBiDual {R : Type} [Zero R] [One R] : One (BiDual R) := ⟨⟨1, 0, 0, 0⟩⟩

/-- Componentwise addition on `BiDual R`. -/
instance instAddBiDual {R : Type} [Add R] : Add (BiDual R) :=
  ⟨fun a b => ⟨a.c0 + b.c0, a.cx + b.cx, a.cy + b.cy, a.cxy + b.cxy⟩⟩

/-- Componentwise negation on `BiDual R`. -/
instance instNegBiDual {R : Type} [Neg R] : Neg (BiDual R) :=
  ⟨fun a => ⟨-a.c0, -a.cx, -a.cy, -a.cxy⟩⟩

/-- Componentwise subtraction on `BiDual R`. -/
instance instSubBiDual {R : Type} [Sub R] : Sub (BiDual R) :=
  ⟨fun a b => ⟨a.c0 - b.c0, a.cx - b.cx, a.cy - b.cy, a.cxy - b.cxy⟩⟩

/-- Truncated bivariate product on `BiDual R`. -/
instance instMulBiDual {R : Type} [CommRing R] : Mul (BiDual R) :=
  ⟨fun a b =>
    ⟨a.c0 * b.c0,
     a.c0 * b.cx + a.cx * b.c0,
     a.c0 * b.cy + a.cy * b.c0,
     a.c0 * b.cxy + a.cx * b.cy + a.cy * b.cx + a.cxy * b.c0⟩⟩

@[simp] private theorem biDual_zero_c0 {R : Type} [Zero R] : (0 : BiDual R).c0 = 0 := rfl
@[simp] private theorem biDual_zero_cx {R : Type} [Zero R] : (0 : BiDual R).cx = 0 := rfl
@[simp] private theorem biDual_zero_cy {R : Type} [Zero R] : (0 : BiDual R).cy = 0 := rfl
@[simp] private theorem biDual_zero_cxy {R : Type} [Zero R] : (0 : BiDual R).cxy = 0 := rfl
@[simp] private theorem biDual_one_c0 {R : Type} [Zero R] [One R] : (1 : BiDual R).c0 = 1 := rfl
@[simp] private theorem biDual_one_cx {R : Type} [Zero R] [One R] : (1 : BiDual R).cx = 0 := rfl
@[simp] private theorem biDual_one_cy {R : Type} [Zero R] [One R] : (1 : BiDual R).cy = 0 := rfl
@[simp] private theorem biDual_one_cxy {R : Type} [Zero R] [One R] : (1 : BiDual R).cxy = 0 := rfl
@[simp] private theorem biDual_add_c0 {R : Type} [Add R] (a b : BiDual R) :
    (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] private theorem biDual_add_cx {R : Type} [Add R] (a b : BiDual R) :
    (a + b).cx = a.cx + b.cx := rfl
@[simp] private theorem biDual_add_cy {R : Type} [Add R] (a b : BiDual R) :
    (a + b).cy = a.cy + b.cy := rfl
@[simp] private theorem biDual_add_cxy {R : Type} [Add R] (a b : BiDual R) :
    (a + b).cxy = a.cxy + b.cxy := rfl
@[simp] private theorem biDual_neg_c0 {R : Type} [Neg R] (a : BiDual R) : (-a).c0 = -a.c0 := rfl
@[simp] private theorem biDual_neg_cx {R : Type} [Neg R] (a : BiDual R) : (-a).cx = -a.cx := rfl
@[simp] private theorem biDual_neg_cy {R : Type} [Neg R] (a : BiDual R) : (-a).cy = -a.cy := rfl
@[simp] private theorem biDual_neg_cxy {R : Type} [Neg R] (a : BiDual R) : (-a).cxy = -a.cxy := rfl
@[simp] private theorem biDual_sub_c0 {R : Type} [Sub R] (a b : BiDual R) :
    (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] private theorem biDual_sub_cx {R : Type} [Sub R] (a b : BiDual R) :
    (a - b).cx = a.cx - b.cx := rfl
@[simp] private theorem biDual_sub_cy {R : Type} [Sub R] (a b : BiDual R) :
    (a - b).cy = a.cy - b.cy := rfl
@[simp] private theorem biDual_sub_cxy {R : Type} [Sub R] (a b : BiDual R) :
    (a - b).cxy = a.cxy - b.cxy := rfl
@[simp] private theorem biDual_mul_c0 {R : Type} [CommRing R] (a b : BiDual R) :
    (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] private theorem biDual_mul_cx {R : Type} [CommRing R] (a b : BiDual R) :
    (a * b).cx = a.c0 * b.cx + a.cx * b.c0 := rfl
@[simp] private theorem biDual_mul_cy {R : Type} [CommRing R] (a b : BiDual R) :
    (a * b).cy = a.c0 * b.cy + a.cy * b.c0 := rfl
@[simp] private theorem biDual_mul_cxy {R : Type} [CommRing R] (a b : BiDual R) :
    (a * b).cxy = a.c0 * b.cxy + a.cx * b.cy + a.cy * b.cx + a.cxy * b.c0 := rfl

/-- Commutative ring structure on `BiDual R` (quotient `R[t, s] / (t², s²)`). -/
instance instCommRingBiDual {R : Type} [CommRing R] : CommRing (BiDual R) where
  add_assoc a b c := by
    ext <;> simp only [biDual_add_c0, biDual_add_cx, biDual_add_cy, biDual_add_cxy] <;> ring
  zero_add a := by
    ext <;> simp only [biDual_add_c0, biDual_add_cx, biDual_add_cy, biDual_add_cxy,
      biDual_zero_c0, biDual_zero_cx, biDual_zero_cy, biDual_zero_cxy] <;> ring
  add_zero a := by
    ext <;> simp only [biDual_add_c0, biDual_add_cx, biDual_add_cy, biDual_add_cxy,
      biDual_zero_c0, biDual_zero_cx, biDual_zero_cy, biDual_zero_cxy] <;> ring
  add_comm a b := by
    ext <;> simp only [biDual_add_c0, biDual_add_cx, biDual_add_cy, biDual_add_cxy] <;> ring
  neg_add_cancel a := by
    ext <;> simp only [biDual_add_c0, biDual_add_cx, biDual_add_cy, biDual_add_cxy,
      biDual_neg_c0, biDual_neg_cx, biDual_neg_cy, biDual_neg_cxy,
      biDual_zero_c0, biDual_zero_cx, biDual_zero_cy, biDual_zero_cxy] <;> ring
  sub_eq_add_neg a b := by
    ext <;> simp only [biDual_sub_c0, biDual_sub_cx, biDual_sub_cy, biDual_sub_cxy,
      biDual_add_c0, biDual_add_cx, biDual_add_cy, biDual_add_cxy,
      biDual_neg_c0, biDual_neg_cx, biDual_neg_cy, biDual_neg_cxy] <;> ring
  mul_assoc a b c := by
    ext <;> simp only [biDual_mul_c0, biDual_mul_cx, biDual_mul_cy, biDual_mul_cxy] <;> ring
  one_mul a := by
    ext <;> simp only [biDual_mul_c0, biDual_mul_cx, biDual_mul_cy, biDual_mul_cxy,
      biDual_one_c0, biDual_one_cx, biDual_one_cy, biDual_one_cxy] <;> ring
  mul_one a := by
    ext <;> simp only [biDual_mul_c0, biDual_mul_cx, biDual_mul_cy, biDual_mul_cxy,
      biDual_one_c0, biDual_one_cx, biDual_one_cy, biDual_one_cxy] <;> ring
  left_distrib a b c := by
    ext <;> simp only [biDual_mul_c0, biDual_mul_cx, biDual_mul_cy, biDual_mul_cxy,
      biDual_add_c0, biDual_add_cx, biDual_add_cy, biDual_add_cxy] <;> ring
  right_distrib a b c := by
    ext <;> simp only [biDual_mul_c0, biDual_mul_cx, biDual_mul_cy, biDual_mul_cxy,
      biDual_add_c0, biDual_add_cx, biDual_add_cy, biDual_add_cxy] <;> ring
  zero_mul a := by
    ext <;> simp only [biDual_mul_c0, biDual_mul_cx, biDual_mul_cy, biDual_mul_cxy,
      biDual_zero_c0, biDual_zero_cx, biDual_zero_cy, biDual_zero_cxy] <;> ring
  mul_zero a := by
    ext <;> simp only [biDual_mul_c0, biDual_mul_cx, biDual_mul_cy, biDual_mul_cxy,
      biDual_zero_c0, biDual_zero_cx, biDual_zero_cy, biDual_zero_cxy] <;> ring
  mul_comm a b := by
    ext <;> simp only [biDual_mul_c0, biDual_mul_cx, biDual_mul_cy, biDual_mul_cxy] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Canonical scalar embedding `R →+* BiDual R` sending `r` to `(r, 0, 0, 0)`. -/
def biDualScalar {R : Type} [CommRing R] : R →+* BiDual R where
  toFun r := ⟨r, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp [biDual_mul_c0, biDual_mul_cx, biDual_mul_cy, biDual_mul_cxy]
  map_zero' := rfl
  map_add' a b := by ext <;> simp [biDual_add_c0, biDual_add_cx, biDual_add_cy, biDual_add_cxy]

/-- Truncation ring homomorphism `Polynomial (Polynomial R) →+* BiDual R` extracting the
`(1, t, s, t*s)` coefficients of a bivariate polynomial (where outer `X` is `s` and inner `X` is
`t`). -/
noncomputable def biDualTrunc {R : Type} [CommRing R] :
    Polynomial (Polynomial R) →+* BiDual R where
  toFun p :=
    ⟨(p.coeff 0).coeff 0,
     (p.coeff 0).coeff 1,
     (p.coeff 1).coeff 0,
     (p.coeff 1).coeff 1⟩
  map_one' := by
    ext <;> simp [Polynomial.coeff_one]
  map_zero' := by
    ext <;> simp
  map_add' p q := by
    ext <;> simp [Polynomial.coeff_add]
  map_mul' p q := by
    have h0 : ∀ f g : Polynomial R, (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := fun f g => by
      simp [Polynomial.coeff_mul]
    have h1 : ∀ f g : Polynomial R,
        (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := fun f g => by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      simp
    have h0p : (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
      simp [Polynomial.coeff_mul]
    have h1p : (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      simp
    ext
    · simp only [biDual_mul_c0, h0p, h0]
    · simp only [biDual_mul_cx, h0p, h1]
    · simp only [biDual_mul_cy, h1p, Polynomial.coeff_add, h0]
    · simp only [biDual_mul_cxy, h1p, Polynomial.coeff_add, h1]; ring

/-- Pointwise bivariate evaluation homomorphism `Polynomial (Polynomial R) →+* R` at `(t = a, s = b)`. -/
noncomputable def bivarEval {R : Type} [CommRing R] (a b : R) :
    Polynomial (Polynomial R) →+* R :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom a) b

private theorem bivarEval_comp_C_C {R : Type} [CommRing R] (a b : R) :
    (bivarEval a b).comp (Polynomial.C.comp Polynomial.C) = RingHom.id R := by
  ext r
  simp [bivarEval]

private theorem biDualTrunc_comp_C_C {R : Type} [CommRing R] :
    (biDualTrunc (R := R)).comp (Polynomial.C.comp Polynomial.C) = biDualScalar := by
  ext r <;> simp [biDualTrunc, biDualScalar, Polynomial.coeff_C]

private theorem poly_eq_zero_of_eval_real (p : Polynomial ℝ) (h : ∀ a : ℝ, p.eval a = 0) :
    p = 0 := by
  by_contra hne
  have hinf : Set.Infinite (Set.univ : Set ℝ) := Set.infinite_univ
  have hsub : (Set.univ : Set ℝ) ⊆ (p.roots.toFinset : Set ℝ) := by
    intro a _
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact h a
  exact hinf ((Finset.finite_toSet _).subset hsub)

private theorem bivar_eq_of_eval_real (p q : Polynomial (Polynomial ℝ))
    (h : ∀ a b : ℝ, bivarEval a b p = bivarEval a b q) : p = q := by
  rw [← sub_eq_zero]
  set r := p - q
  have hr : ∀ a b : ℝ, bivarEval a b r = 0 := fun a b => by
    simp only [r, map_sub, h a b, sub_self]
  apply Polynomial.ext
  intro d
  simp only [Polynomial.coeff_zero]
  apply poly_eq_zero_of_eval_real
  intro a
  have hmap0 : r.map (Polynomial.evalRingHom a) = 0 := by
    apply poly_eq_zero_of_eval_real
    intro b
    simpa [bivarEval, Polynomial.eval_map] using hr a b
  have hcoeff := congrArg (fun f : Polynomial ℝ => f.coeff d) hmap0
  simpa [Polynomial.coeff_map] using hcoeff

/-- Initial `BiDual` wire list assigning `(0, X_{i,j}, 0, 0)` to `X`-wires and
`(0, 0, Y_{j,k}, 0)` to `Y`-wires. -/
def initBiDualWires {R : Type} [Zero R] {n : Nat}
    (X Y : Matrix (Fin n) (Fin n) R) : List (BiDual R) :=
  (initWireVals (matToVec X)).map (fun r => ⟨0, r, 0, 0⟩) ++
    (initWireVals (matToVec Y)).map (fun r => ⟨0, 0, r, 0⟩)

/-- Every wire produced from `initBiDualWires` has zero constant term `c0 = 0`. -/
theorem evalBiDual_c0_zero {R : Type} [CommRing R] {n : Nat}
    (X Y : Matrix (Fin n) (Fin n) R) (gs : List (ArithGate R)) :
    ∀ w, ((evalArithWiresFromHom biDualScalar (initBiDualWires X Y) gs).getD w 0).c0 = 0 := by
  have hinv : ∀ (ws : List (BiDual R)) (gs : List (ArithGate R)),
      (∀ w, (ws.getD w 0).c0 = 0) →
      ∀ w, ((evalArithWiresFromHom biDualScalar ws gs).getD w 0).c0 = 0 := by
    intro ws gs
    induction gs generalizing ws with
    | nil => exact id
    | cons g gs ih =>
        intro hws
        cases g with
        | lin α u β v =>
            simp only [evalArithWiresFromHom, List.foldl_cons]
            apply ih
            intro w
            by_cases hw : w < ws.length
            · rw [list_getD_append_left' ws _ 0 hw]; exact hws w
            · by_cases heq : w = ws.length
              · subst heq
                rw [list_getD_snoc_self']
                change α * (ws.getD u 0).c0 + β * (ws.getD v 0).c0 = 0
                rw [hws u, hws v]; ring
              · have hge :
                    (ws ++ [biDualScalar α * ws.getD u 0 + biDualScalar β * ws.getD v 0]).length ≤ w := by
                  simp; omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
        | mul u v =>
            simp only [evalArithWiresFromHom, List.foldl_cons]
            apply ih
            intro w
            by_cases hw : w < ws.length
            · rw [list_getD_append_left' ws _ 0 hw]; exact hws w
            · by_cases heq : w = ws.length
              · subst heq
                rw [list_getD_snoc_self']
                change (ws.getD u 0).c0 * (ws.getD v 0).c0 = 0
                rw [hws u, hws v]; ring
              · have hge : (ws ++ [ws.getD u 0 * ws.getD v 0]).length ≤ w := by simp; omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
  apply hinv
  intro w
  simp only [initBiDualWires, List.getD_eq_getElem?_getD]
  by_cases hw1 : w < ((initWireVals (matToVec X)).map fun r => (⟨0, r, 0, 0⟩ : BiDual R)).length
  · rw [List.getElem?_append_left hw1, List.getElem?_eq_getElem hw1]; simp
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hw1)]
    cases hget : ((initWireVals (matToVec Y)).map fun r => (⟨0, 0, r, 0⟩ : BiDual R))[w - _]? with
    | none => rfl
    | some x =>
        have hmem : x ∈ (initWireVals (matToVec Y)).map fun r => (⟨0, 0, r, 0⟩ : BiDual R) :=
          List.mem_of_getElem? hget
        simp only [List.mem_map] at hmem
        obtain ⟨r, _, rfl⟩ := hmem
        rfl

/-- Any real arithmetic circuit `C` computing `X * Y` has exact `BiDual` bilinear component
`(ws.getD (C.outputs i k) 0).cxy = (X * Y) i k`. -/
theorem computesMatMul_biDual_cxy {n : Nat} (C : MatMulArithCirc ℝ n)
    (hcomp : C.ComputesMatMul) (X Y : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    ((evalArithWiresFromHom biDualScalar (initBiDualWires X Y) C.gates).getD
      (C.outputs i k) 0).cxy = (X * Y) i k := by
  let polyX : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℝ)) :=
    Matrix.of fun r c => Polynomial.C (Polynomial.X * Polynomial.C (X r c))
  let polyY : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℝ)) :=
    Matrix.of fun r c => Polynomial.X * Polynomial.C (Polynomial.C (Y r c))
  let wsP := evalArithWiresFromHom (Polynomial.C.comp Polynomial.C)
    (initMatMulWires polyX polyY) C.gates
  let p := wsP.getD (C.outputs i k) 0
  let target : Polynomial (Polynomial ℝ) :=
    Polynomial.X * Polynomial.C (Polynomial.X * Polynomial.C ((X * Y) i k))
  have hmap_eval : ∀ a b : ℝ, bivarEval a b p = bivarEval a b target := fun a b => by
    have hinit : (initMatMulWires polyX polyY).map (bivarEval a b) =
        initMatMulWires (a • X) (b • Y) := by
      simp only [initMatMulWires, List.map_append, initWireVals, List.map_map]
      congr 1
      · refine List.map_congr_left fun q _ => ?_
        simp only [Function.comp, matToVec, polyX, Matrix.of_apply, bivarEval,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_evalRingHom,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Matrix.smul_apply, smul_eq_mul]
      · refine List.map_congr_left fun q _ => ?_
        simp only [Function.comp, matToVec, polyY, Matrix.of_apply, bivarEval,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
          Polynomial.coe_evalRingHom, Polynomial.eval_C, Matrix.smul_apply, smul_eq_mul]
    have hfun := evalArithWiresFromHom_map (Polynomial.C.comp Polynomial.C) (bivarEval a b)
      (initMatMulWires polyX polyY) C.gates
    rw [bivarEval_comp_C_C, hinit] at hfun
    have hget : bivarEval a b p =
        (evalArithWiresFrom (initMatMulWires (a • X) (b • Y)) C.gates).getD (C.outputs i k) 0 := by
      change bivarEval a b (wsP.getD (C.outputs i k) 0) = _
      rw [← list_getD_map (bivarEval a b) wsP (C.outputs i k) 0, map_zero, hfun]
      rfl
    rw [hget]
    have hce := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i k) (hcomp (a • X) (b • Y))
    simp only [MatMulArithCirc.eval, Matrix.of_apply, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul] at hce
    rw [hce]
    simp only [target, bivarEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
  have hp_eq : p = target := bivar_eq_of_eval_real p target hmap_eval
  have hinit_dual : (initMatMulWires polyX polyY).map biDualTrunc = initBiDualWires X Y := by
    simp only [initMatMulWires, initBiDualWires, List.map_append, initWireVals, List.map_map]
    congr 1
    · refine List.map_congr_left fun q _ => ?_
      ext <;> simp [Function.comp, matToVec, polyX, biDualTrunc, Polynomial.coeff_C]
    · refine List.map_congr_left fun q _ => ?_
      ext <;> simp [Function.comp, matToVec, polyY, biDualTrunc]
  have hfun2 := evalArithWiresFromHom_map (Polynomial.C.comp Polynomial.C) biDualTrunc
    (initMatMulWires polyX polyY) C.gates
  rw [biDualTrunc_comp_C_C, hinit_dual] at hfun2
  have hget2 : biDualTrunc p =
      (evalArithWiresFromHom biDualScalar (initBiDualWires X Y) C.gates).getD (C.outputs i k) 0 := by
    change biDualTrunc (wsP.getD (C.outputs i k) 0) = _
    rw [← list_getD_map biDualTrunc wsP (C.outputs i k) 0, map_zero, hfun2]
  rw [← hget2, hp_eq]
  simp [target, biDualTrunc, Polynomial.coeff_C]

/-- Single linear extraction pass turning `.lin` gates of an arithmetic circuit into a
`LinFormGate` list and an optional wire-index map (`none` denotes identically zero). -/
def extractLinPass {R : Type} [Zero R] :
    (nextIdx : Nat) → (tab : List (Option Nat)) → List (ArithGate R) →
      List (LinFormGate R) × List (Option Nat)
  | _, tab, [] => ([], tab)
  | nextIdx, tab, .mul _ _ :: gs =>
      extractLinPass nextIdx (tab ++ [none]) gs
  | nextIdx, tab, .lin α u β v :: gs =>
      match tab.getD u none, tab.getD v none with
      | some u', some v' =>
          let res := extractLinPass (nextIdx + 1) (tab ++ [some nextIdx]) gs
          (.lin α u' β v' :: res.1, res.2)
      | some u', none =>
          let res := extractLinPass (nextIdx + 1) (tab ++ [some nextIdx]) gs
          (.lin α u' 0 u' :: res.1, res.2)
      | none, some v' =>
          let res := extractLinPass (nextIdx + 1) (tab ++ [some nextIdx]) gs
          (.lin 0 v' β v' :: res.1, res.2)
      | none, none =>
          extractLinPass nextIdx (tab ++ [none]) gs

private theorem extractLinPass_spec {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (c : R) (hc : 0 ≤ c) (proj : BiDual R → R)
    (hproj_zero : proj 0 = 0)
    (hproj_lin : ∀ (α β : R) (a b : BiDual R),
      proj (biDualScalar α * a + biDualScalar β * b) = α * proj a + β * proj b)
    (hproj_mul : ∀ a b : BiDual R, a.c0 = 0 → b.c0 = 0 → proj (a * b) = 0) :
    ∀ (nextIdx : Nat) (tab : List (Option Nat)) (gs : List (ArithGate R))
      (wsLin : List R) (wsDual : List (BiDual R)),
      wsLin.length = nextIdx →
      wsDual.length = tab.length →
      (∀ w, (wsDual.getD w 0).c0 = 0) →
      (∀ g ∈ gs, g.SymBounded c) →
      arithGatesValidFrom tab.length gs = true →
      (∀ w < tab.length, match tab.getD w none with
        | some u' => u' < nextIdx ∧ wsLin.getD u' 0 = proj (wsDual.getD w 0)
        | none    => proj (wsDual.getD w 0) = 0) →
      let res := extractLinPass nextIdx tab gs
      res.1.length ≤ gs.length ∧
      res.2.length = tab.length + gs.length ∧
      linFormGatesValidFrom nextIdx res.1 = true ∧
      (∀ g ∈ res.1, g.SymBounded c) ∧
      (∀ w < res.2.length, match res.2.getD w none with
        | some u' => u' < nextIdx + res.1.length ∧
            (evalLinFormWiresFrom wsLin res.1).getD u' 0 =
              proj ((evalArithWiresFromHom biDualScalar wsDual gs).getD w 0)
        | none    => proj ((evalArithWiresFromHom biDualScalar wsDual gs).getD w 0) = 0)
  | nextIdx, tab, [], wsLin, wsDual, _, _, _, _, _, hinv => by
      refine ⟨Nat.le_refl 0, by simp [extractLinPass], rfl, fun g hg => by simp [extractLinPass] at hg, ?_⟩
      simpa [extractLinPass, evalLinFormWiresFrom, evalArithWiresFromHom] using hinv
  | nextIdx, tab, g :: gs, wsLin, wsDual, hlenL, hlenD, hc0, hbnd, hval, hinv => by
      have hbg : g.SymBounded c := hbnd g List.mem_cons_self
      have hbgs : ∀ g' ∈ gs, g'.SymBounded c := fun g' hg' => hbnd g' (List.mem_cons_of_mem g hg')
      simp only [arithGatesValidFrom, Bool.and_eq_true] at hval
      cases g with
      | mul u v =>
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          set wsDual1 := wsDual ++ [wsDual.getD u 0 * wsDual.getD v 0]
          have hc01 : ∀ w, (wsDual1.getD w 0).c0 = 0 := fun w => by
            by_cases hw : w < wsDual.length
            · rw [show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 hw]; exact hc0 w
            · by_cases heq : w = wsDual.length
              · subst heq
                rw [show wsDual1 = _ from rfl, list_getD_snoc_self']
                change (wsDual.getD u 0).c0 * (wsDual.getD v 0).c0 = 0
                rw [hc0 u, hc0 v]; ring
              · have hge : wsDual1.length ≤ w := by simp [wsDual1]; omega
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
          have hinv1 : ∀ w < (tab ++ [none]).length, match (tab ++ [none]).getD w none with
              | some u' => u' < nextIdx ∧ wsLin.getD u' 0 = proj (wsDual1.getD w 0)
              | none    => proj (wsDual1.getD w 0) = 0 := fun w hw => by
            rw [List.length_append, List.length_singleton] at hw
            by_cases hlt : w < tab.length
            · rw [list_getD_append_left' tab _ none hlt,
                show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 (hlenD ▸ hlt)]
              exact hinv w hlt
            · have heq : w = tab.length := by omega
              subst heq
              rw [list_getD_snoc_self', ← hlenD, show wsDual1 = _ from rfl, list_getD_snoc_self']
              exact hproj_mul _ _ (hc0 u) (hc0 v)
          have hih := extractLinPass_spec c hc proj hproj_zero hproj_lin hproj_mul
            nextIdx (tab ++ [none]) gs wsLin wsDual1 hlenL (by simp [wsDual1, hlenD])
            hc01 hbgs (by simpa [List.length_append] using hval.2) hinv1
          dsimp only at hih
          have htab_len : (tab ++ [none]).length = tab.length + 1 := by simp
          refine ⟨Nat.le_trans hih.1 (Nat.le_succ _), ?_, hih.2.2.1, hih.2.2.2.1, ?_⟩
          · simp only [extractLinPass, hih.2.1, htab_len, List.length_cons]; omega
          · simpa [extractLinPass, evalArithWiresFromHom, wsDual1] using hih.2.2.2.2
      | lin α u β v =>
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          have hαc : |α| ≤ c := hbg.1
          have hβc : |β| ≤ c := hbg.2
          set valD := biDualScalar α * wsDual.getD u 0 + biDualScalar β * wsDual.getD v 0
          set wsDual1 := wsDual ++ [valD]
          have hc01 : ∀ w, (wsDual1.getD w 0).c0 = 0 := fun w => by
            by_cases hw : w < wsDual.length
            · rw [show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 hw]; exact hc0 w
            · by_cases heq : w = wsDual.length
              · subst heq
                rw [show wsDual1 = _ from rfl, list_getD_snoc_self']
                change α * (wsDual.getD u 0).c0 + β * (wsDual.getD v 0).c0 = 0
                rw [hc0 u, hc0 v]; ring
              · have hge : wsDual1.length ≤ w := by simp [wsDual1]; omega
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
          have hu_inv := hinv u hval.1.1
          have hv_inv := hinv v hval.1.2
          cases hu_eq : tab.getD u none <;> cases hv_eq : tab.getD v none
          · rw [hu_eq] at hu_inv; rw [hv_eq] at hv_inv
            have hinv1 : ∀ w < (tab ++ [none]).length, match (tab ++ [none]).getD w none with
                | some u' => u' < nextIdx ∧ wsLin.getD u' 0 = proj (wsDual1.getD w 0)
                | none    => proj (wsDual1.getD w 0) = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tab.length
              · rw [list_getD_append_left' tab _ none hlt,
                  show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 (hlenD ▸ hlt)]
                exact hinv w hlt
              · have heq : w = tab.length := by omega
                subst heq
                rw [list_getD_snoc_self', ← hlenD, show wsDual1 = _ from rfl, list_getD_snoc_self',
                  show valD = _ from rfl, hproj_lin, hu_inv, hv_inv]; ring
            have hih := extractLinPass_spec c hc proj hproj_zero hproj_lin hproj_mul
              nextIdx (tab ++ [none]) gs wsLin wsDual1 hlenL (by simp [wsDual1, hlenD])
              hc01 hbgs (by simpa [List.length_append] using hval.2) hinv1
            dsimp only at hih
            have htab_len : (tab ++ [none]).length = tab.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [extractLinPass, hu_eq, hv_eq]; exact Nat.le_trans hih.1 (Nat.le_succ _)
            · simp only [extractLinPass, hu_eq, hv_eq, hih.2.1, htab_len, List.length_cons]; omega
            · simp only [extractLinPass, hu_eq, hv_eq]; exact hih.2.2.1
            · simp only [extractLinPass, hu_eq, hv_eq]; exact hih.2.2.2.1
            · simp only [extractLinPass, hu_eq, hv_eq]; exact hih.2.2.2.2
          · rename_i v'
            rw [hu_eq] at hu_inv; rw [hv_eq] at hv_inv
            set wsLin1 := wsLin ++ [0 * wsLin.getD v' 0 + β * wsLin.getD v' 0]
            have hinv1 : ∀ w < (tab ++ [some nextIdx]).length,
                match (tab ++ [some nextIdx]).getD w none with
                | some u' => u' < nextIdx + 1 ∧ wsLin1.getD u' 0 = proj (wsDual1.getD w 0)
                | none    => proj (wsDual1.getD w 0) = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tab.length
              · rw [list_getD_append_left' tab _ none hlt,
                  show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 (hlenD ▸ hlt)]
                have hw0 := hinv w hlt
                cases htw : tab.getD w none with
                | none => rw [htw] at hw0; exact hw0
                | some u' =>
                    rw [htw] at hw0
                    refine ⟨by omega, ?_⟩
                    rw [show wsLin1 = _ from rfl, list_getD_append_left' wsLin _ 0 (hlenL ▸ hw0.1)]
                    exact hw0.2
              · have heq : w = tab.length := by omega
                subst heq
                rw [list_getD_snoc_self', ← hlenD, show wsDual1 = _ from rfl, list_getD_snoc_self']
                refine ⟨by omega, ?_⟩
                rw [← hlenL, show wsLin1 = _ from rfl, list_getD_snoc_self',
                  show valD = _ from rfl, hproj_lin, hu_inv, ← hv_inv.2]; ring
            have hih := extractLinPass_spec c hc proj hproj_zero hproj_lin hproj_mul
              (nextIdx + 1) (tab ++ [some nextIdx]) gs wsLin1 wsDual1
              (by simp [wsLin1, hlenL]) (by simp [wsDual1, hlenD])
              hc01 hbgs (by simpa [List.length_append] using hval.2) hinv1
            dsimp only at hih
            have htab_len : (tab ++ [some nextIdx]).length = tab.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [extractLinPass, hu_eq, hv_eq, List.length_cons]; omega
            · simp only [extractLinPass, hu_eq, hv_eq, hih.2.1, htab_len, List.length_cons]; omega
            · simp only [extractLinPass, hu_eq, hv_eq, linFormGatesValidFrom, LinFormGate.valid,
                Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hv_inv.1, hv_inv.1⟩, hih.2.2.1⟩
            · intro g' hg'
              simp only [extractLinPass, hu_eq, hv_eq, List.mem_cons] at hg'
              rcases hg' with rfl | hg'
              · exact ⟨by rw [abs_zero]; exact hc, hβc⟩
              · exact hih.2.2.2.1 g' hg'
            · simp only [extractLinPass, hu_eq, hv_eq, List.length_cons]
              intro w hw
              have h := hih.2.2.2.2 w hw
              cases htab : (extractLinPass (nextIdx + 1) (tab ++ [some nextIdx]) gs).2.getD w none with
              | none =>
                  rw [htab] at h
                  exact h
              | some u' =>
                  rw [htab] at h
                  exact ⟨by omega, h.2⟩
          · rename_i u'
            rw [hu_eq] at hu_inv; rw [hv_eq] at hv_inv
            set wsLin1 := wsLin ++ [α * wsLin.getD u' 0 + 0 * wsLin.getD u' 0]
            have hinv1 : ∀ w < (tab ++ [some nextIdx]).length,
                match (tab ++ [some nextIdx]).getD w none with
                | some k' => k' < nextIdx + 1 ∧ wsLin1.getD k' 0 = proj (wsDual1.getD w 0)
                | none    => proj (wsDual1.getD w 0) = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tab.length
              · rw [list_getD_append_left' tab _ none hlt,
                  show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 (hlenD ▸ hlt)]
                have hw0 := hinv w hlt
                cases htw : tab.getD w none with
                | none => rw [htw] at hw0; exact hw0
                | some k' =>
                    rw [htw] at hw0
                    refine ⟨by omega, ?_⟩
                    rw [show wsLin1 = _ from rfl, list_getD_append_left' wsLin _ 0 (hlenL ▸ hw0.1)]
                    exact hw0.2
              · have heq : w = tab.length := by omega
                subst heq
                rw [list_getD_snoc_self', ← hlenD, show wsDual1 = _ from rfl, list_getD_snoc_self']
                refine ⟨by omega, ?_⟩
                rw [← hlenL, show wsLin1 = _ from rfl, list_getD_snoc_self',
                  show valD = _ from rfl, hproj_lin, hv_inv, ← hu_inv.2]; ring
            have hih := extractLinPass_spec c hc proj hproj_zero hproj_lin hproj_mul
              (nextIdx + 1) (tab ++ [some nextIdx]) gs wsLin1 wsDual1
              (by simp [wsLin1, hlenL]) (by simp [wsDual1, hlenD])
              hc01 hbgs (by simpa [List.length_append] using hval.2) hinv1
            dsimp only at hih
            have htab_len : (tab ++ [some nextIdx]).length = tab.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [extractLinPass, hu_eq, hv_eq, List.length_cons]; omega
            · simp only [extractLinPass, hu_eq, hv_eq, hih.2.1, htab_len, List.length_cons]; omega
            · simp only [extractLinPass, hu_eq, hv_eq, linFormGatesValidFrom, LinFormGate.valid,
                Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hu_inv.1, hu_inv.1⟩, hih.2.2.1⟩
            · intro g' hg'
              simp only [extractLinPass, hu_eq, hv_eq, List.mem_cons] at hg'
              rcases hg' with rfl | hg'
              · exact ⟨hαc, by rw [abs_zero]; exact hc⟩
              · exact hih.2.2.2.1 g' hg'
            · simp only [extractLinPass, hu_eq, hv_eq, List.length_cons]
              intro w hw
              have h := hih.2.2.2.2 w hw
              cases htab : (extractLinPass (nextIdx + 1) (tab ++ [some nextIdx]) gs).2.getD w none with
              | none => rw [htab] at h; exact h
              | some k' => rw [htab] at h; exact ⟨by omega, h.2⟩
          · rename_i u' v'
            rw [hu_eq] at hu_inv; rw [hv_eq] at hv_inv
            set wsLin1 := wsLin ++ [α * wsLin.getD u' 0 + β * wsLin.getD v' 0]
            have hinv1 : ∀ w < (tab ++ [some nextIdx]).length,
                match (tab ++ [some nextIdx]).getD w none with
                | some k' => k' < nextIdx + 1 ∧ wsLin1.getD k' 0 = proj (wsDual1.getD w 0)
                | none    => proj (wsDual1.getD w 0) = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tab.length
              · rw [list_getD_append_left' tab _ none hlt,
                  show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 (hlenD ▸ hlt)]
                have hw0 := hinv w hlt
                cases htw : tab.getD w none with
                | none => rw [htw] at hw0; exact hw0
                | some k' =>
                    rw [htw] at hw0
                    refine ⟨by omega, ?_⟩
                    rw [show wsLin1 = _ from rfl, list_getD_append_left' wsLin _ 0 (hlenL ▸ hw0.1)]
                    exact hw0.2
              · have heq : w = tab.length := by omega
                subst heq
                rw [list_getD_snoc_self', ← hlenD, show wsDual1 = _ from rfl, list_getD_snoc_self']
                refine ⟨by omega, ?_⟩
                rw [← hlenL, show wsLin1 = _ from rfl, list_getD_snoc_self',
                  show valD = _ from rfl, hproj_lin, ← hu_inv.2, ← hv_inv.2]
            have hih := extractLinPass_spec c hc proj hproj_zero hproj_lin hproj_mul
              (nextIdx + 1) (tab ++ [some nextIdx]) gs wsLin1 wsDual1
              (by simp [wsLin1, hlenL]) (by simp [wsDual1, hlenD])
              hc01 hbgs (by simpa [List.length_append] using hval.2) hinv1
            dsimp only at hih
            have htab_len : (tab ++ [some nextIdx]).length = tab.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [extractLinPass, hu_eq, hv_eq, List.length_cons]; omega
            · simp only [extractLinPass, hu_eq, hv_eq, hih.2.1, htab_len, List.length_cons]; omega
            · simp only [extractLinPass, hu_eq, hv_eq, linFormGatesValidFrom, LinFormGate.valid,
                Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hu_inv.1, hv_inv.1⟩, hih.2.2.1⟩
            · intro g' hg'
              simp only [extractLinPass, hu_eq, hv_eq, List.mem_cons] at hg'
              rcases hg' with rfl | hg'
              · exact ⟨hαc, hβc⟩
              · exact hih.2.2.2.1 g' hg'
            · simp only [extractLinPass, hu_eq, hv_eq, List.length_cons]
              intro w hw
              have h := hih.2.2.2.2 w hw
              cases htab : (extractLinPass (nextIdx + 1) (tab ++ [some nextIdx]) gs).2.getD w none with
              | none => rw [htab] at h; exact h
              | some k' => rw [htab] at h; exact ⟨by omega, h.2⟩

/-- Collect all `(leftWire, rightWire)` bilinear multiplication pairs needed across `gs`,
given the precomputed `X`-wire map `tabX` and `Y`-wire map `tabY`. -/
def collectBilinPairs {R : Type} (tabX tabY : List (Option Nat)) :
    List (ArithGate R) → List (Nat × Nat)
  | [] => []
  | .lin _ _ _ _ :: gs => collectBilinPairs tabX tabY gs
  | .mul u v :: gs =>
      let p1 := match tabX.getD u none, tabY.getD v none with
        | some lu, some rv => [(lu, rv)]
        | _, _             => []
      let p2 := match tabX.getD v none, tabY.getD u none with
        | some lv, some ru => [(lv, ru)]
        | _, _             => []
      p1 ++ p2 ++ collectBilinPairs tabX tabY gs

private theorem collectBilinPairs_length_le {R : Type} (tabX tabY : List (Option Nat))
    (gs : List (ArithGate R)) :
    (collectBilinPairs tabX tabY gs).length ≤ 2 * gs.length := by
  induction gs with
  | nil => simp [collectBilinPairs]
  | cons g gs ih =>
      cases g with
      | lin α u β v =>
          simp only [collectBilinPairs, List.length_cons]; omega
      | mul u v =>
          simp only [collectBilinPairs, List.length_append, List.length_cons]
          have h1 : (match tabX.getD u none, tabY.getD v none with
            | some lu, some rv => [(lu, rv)] | _, _ => []).length ≤ 1 := by
            cases tabX.getD u none <;> cases tabY.getD v none <;> simp
          have h2 : (match tabX.getD v none, tabY.getD u none with
            | some lv, some ru => [(lv, ru)] | _, _ => []).length ≤ 1 := by
            cases tabX.getD v none <;> cases tabY.getD u none <;> simp
          omega

private theorem collectBilinPairs_mem_bounds {R : Type} (tabX tabY : List (Option Nat))
    (bX bY : Nat)
    (hX : ∀ w, match tabX.getD w none with | some lu => lu < bX | none => True)
    (hY : ∀ w, match tabY.getD w none with | some rv => rv < bY | none => True)
    (gs : List (ArithGate R)) :
    ∀ p ∈ collectBilinPairs tabX tabY gs, p.1 < bX ∧ p.2 < bY := by
  induction gs with
  | nil => intro p hp; simp [collectBilinPairs] at hp
  | cons g gs ih =>
      cases g with
      | lin α u β v => exact ih
      | mul u v =>
          intro p hp
          simp only [collectBilinPairs, List.mem_append] at hp
          rcases hp with (hp1 | hp2) | hrest
          · rcases hu : tabX.getD u none with _ | lu <;>
              rcases hv : tabY.getD v none with _ | rv <;>
              rw [hu, hv] at hp1
            all_goals try exact False.elim ((List.not_mem_nil) hp1)
            rw [List.mem_singleton] at hp1
            subst hp1
            have hx := hX u; rw [hu] at hx
            have hy := hY v; rw [hv] at hy
            exact ⟨hx, hy⟩
          · rcases hv : tabX.getD v none with _ | lv <;>
              rcases hu : tabY.getD u none with _ | ru <;>
              rw [hv, hu] at hp2
            all_goals try exact False.elim ((List.not_mem_nil) hp2)
            rw [List.mem_singleton] at hp2
            subst hp2
            have hx := hX v; rw [hv] at hx
            have hy := hY u; rw [hu] at hy
            exact ⟨hx, hy⟩
          · exact ih p hrest

/-- Output linear pass for bilinearization: emits at most one `LinFormGate` per gate of `gs`
(using unit coefficients `1` for cross-product sums `ux * vy + uy * vx`) and builds the optional
wire map `tabO`. -/
def extractOutPass {R : Type} [Zero R] [One R] (tabX tabY : List (Option Nat)) :
    (prodOff nextIdx : Nat) → (tabO : List (Option Nat)) → List (ArithGate R) →
      List (LinFormGate R) × List (Option Nat)
  | _, _, tabO, [] => ([], tabO)
  | prodOff, nextIdx, tabO, .lin α u β v :: gs =>
      match tabO.getD u none, tabO.getD v none with
      | some u', some v' =>
          let res := extractOutPass tabX tabY prodOff (nextIdx + 1) (tabO ++ [some nextIdx]) gs
          (.lin α u' β v' :: res.1, res.2)
      | some u', none =>
          let res := extractOutPass tabX tabY prodOff (nextIdx + 1) (tabO ++ [some nextIdx]) gs
          (.lin α u' 0 u' :: res.1, res.2)
      | none, some v' =>
          let res := extractOutPass tabX tabY prodOff (nextIdx + 1) (tabO ++ [some nextIdx]) gs
          (.lin 0 v' β v' :: res.1, res.2)
      | none, none =>
          extractOutPass tabX tabY prodOff nextIdx (tabO ++ [none]) gs
  | prodOff, nextIdx, tabO, .mul u v :: gs =>
      match tabX.getD u none, tabY.getD v none, tabX.getD v none, tabY.getD u none with
      | some _, some _, some _, some _ =>
          let res := extractOutPass tabX tabY (prodOff + 2) (nextIdx + 1) (tabO ++ [some nextIdx]) gs
          (.lin 1 prodOff 1 (prodOff + 1) :: res.1, res.2)
      | some _, some _, _, _ =>
          extractOutPass tabX tabY (prodOff + 1) nextIdx (tabO ++ [some prodOff]) gs
      | _, _, some _, some _ =>
          extractOutPass tabX tabY (prodOff + 1) nextIdx (tabO ++ [some prodOff]) gs
      | _, _, _, _ =>
          extractOutPass tabX tabY prodOff nextIdx (tabO ++ [none]) gs

private theorem evalArithWiresFromHom_prefix {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (ws : List S) (gs : List (ArithGate R)) {w : Nat} (hw : w < ws.length) :
    (evalArithWiresFromHom φ ws gs).getD w 0 = ws.getD w 0 := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
      cases g with
      | lin α u β v =>
          simp only [evalArithWiresFromHom, List.foldl_cons]
          have hw' : w < (ws ++ [φ α * ws.getD u 0 + φ β * ws.getD v 0]).length := by
            rw [List.length_append]; omega
          change (evalArithWiresFromHom φ _ gs).getD w 0 = _
          rw [ih _ hw', list_getD_append_left' ws _ 0 hw]
      | mul u v =>
          simp only [evalArithWiresFromHom, List.foldl_cons]
          have hw' : w < (ws ++ [ws.getD u 0 * ws.getD v 0]).length := by
            rw [List.length_append]; omega
          change (evalArithWiresFromHom φ _ gs).getD w 0 = _
          rw [ih _ hw', list_getD_append_left' ws _ 0 hw]

private theorem extractOutPass_spec {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (c : R) (hc1 : 1 ≤ c) (tabX tabY : List (Option Nat))
    (wsX wsY : List R) :
    ∀ (prodOff nextIdx : Nat) (tabO : List (Option Nat)) (gs : List (ArithGate R))
      (wsOut : List R) (wsDual : List (BiDual R)),
      let wsDualFull := evalArithWiresFromHom biDualScalar wsDual gs
      wsOut.length = nextIdx →
      wsDual.length = tabO.length →
      (∀ w < wsDualFull.length, match tabX.getD w none with
        | some lu => wsX.getD lu 0 = (wsDualFull.getD w 0).cx
        | none    => (wsDualFull.getD w 0).cx = 0) →
      (∀ w < wsDualFull.length, match tabY.getD w none with
        | some rv => wsY.getD rv 0 = (wsDualFull.getD w 0).cy
        | none    => (wsDualFull.getD w 0).cy = 0) →
      (∀ w, (wsDual.getD w 0).c0 = 0) →
      (∀ g ∈ gs, g.SymBounded c) →
      arithGatesValidFrom tabO.length gs = true →
      prodOff + (collectBilinPairs tabX tabY gs).length ≤ nextIdx →
      (∀ t < (collectBilinPairs tabX tabY gs).length,
        let p := (collectBilinPairs tabX tabY gs).getD t (0, 0)
        wsOut.getD (prodOff + t) 0 = wsX.getD p.1 0 * wsY.getD p.2 0) →
      (∀ w < tabO.length, match tabO.getD w none with
        | some u' => u' < nextIdx ∧ wsOut.getD u' 0 = (wsDual.getD w 0).cxy
        | none    => (wsDual.getD w 0).cxy = 0) →
      let res := extractOutPass tabX tabY prodOff nextIdx tabO gs
      res.1.length ≤ gs.length ∧
      res.2.length = tabO.length + gs.length ∧
      linFormGatesValidFrom nextIdx res.1 = true ∧
      (∀ g ∈ res.1, g.SymBounded c) ∧
      (∀ w < res.2.length, match res.2.getD w none with
        | some u' => u' < nextIdx + res.1.length ∧
            (evalLinFormWiresFrom wsOut res.1).getD u' 0 = (wsDualFull.getD w 0).cxy
        | none    => (wsDualFull.getD w 0).cxy = 0)
  | _, _, tabO, [], wsOut, wsDual, _, _, _, _, _, _, _, _, _, hinv => by
      refine ⟨Nat.le_refl 0, by simp [extractOutPass], rfl,
        fun g hg => by simp [extractOutPass] at hg, ?_⟩
      simpa [extractOutPass, evalLinFormWiresFrom, evalArithWiresFromHom] using hinv
  | prodOff, nextIdx, tabO, g :: gs, wsOut, wsDual,
    hlenO, hlenD, hX_sem, hY_sem, hc0, hbnd, hval, hpbound, hpsem, hinv => by
      have hc0_le : (0 : R) ≤ c := le_trans zero_le_one hc1
      have hbg : g.SymBounded c := hbnd g List.mem_cons_self
      have hbgs : ∀ g' ∈ gs, g'.SymBounded c := fun g' hg' => hbnd g' (List.mem_cons_of_mem g hg')
      simp only [arithGatesValidFrom, Bool.and_eq_true] at hval
      cases g with
      | lin α u β v =>
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          have hαc : |α| ≤ c := hbg.1
          have hβc : |β| ≤ c := hbg.2
          set valD := biDualScalar α * wsDual.getD u 0 + biDualScalar β * wsDual.getD v 0
          set wsDual1 := wsDual ++ [valD]
          have hfull_eq : evalArithWiresFromHom biDualScalar wsDual1 gs =
              evalArithWiresFromHom biDualScalar wsDual (.lin α u β v :: gs) := rfl
          have hc01 : ∀ w, (wsDual1.getD w 0).c0 = 0 := fun w => by
            by_cases hw : w < wsDual.length
            · rw [show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 hw]; exact hc0 w
            · by_cases heq : w = wsDual.length
              · subst heq
                rw [show wsDual1 = _ from rfl, list_getD_snoc_self']
                change α * (wsDual.getD u 0).c0 + β * (wsDual.getD v 0).c0 = 0
                rw [hc0 u, hc0 v]; ring
              · have hge : wsDual1.length ≤ w := by simp [wsDual1]; omega
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
          have hu_inv := hinv u hval.1.1
          have hv_inv := hinv v hval.1.2
          have hpbound' : prodOff + (collectBilinPairs tabX tabY gs).length ≤ nextIdx := by
            simpa [collectBilinPairs] using hpbound
          have hpsem' : ∀ t < (collectBilinPairs tabX tabY gs).length,
              let p := (collectBilinPairs tabX tabY gs).getD t (0, 0)
              wsOut.getD (prodOff + t) 0 = wsX.getD p.1 0 * wsY.getD p.2 0 := by
            simpa [collectBilinPairs] using hpsem
          cases hu_eq : tabO.getD u none <;> cases hv_eq : tabO.getD v none
          · rw [hu_eq] at hu_inv; rw [hv_eq] at hv_inv
            have hinv1 : ∀ w < (tabO ++ [none]).length, match (tabO ++ [none]).getD w none with
                | some k' => k' < nextIdx ∧ wsOut.getD k' 0 = (wsDual1.getD w 0).cxy
                | none    => (wsDual1.getD w 0).cxy = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tabO.length
              · rw [list_getD_append_left' tabO _ none hlt,
                  show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 (hlenD ▸ hlt)]
                exact hinv w hlt
              · have heq : w = tabO.length := by omega
                subst heq
                rw [list_getD_snoc_self', ← hlenD, show wsDual1 = _ from rfl, list_getD_snoc_self']
                change α * (wsDual.getD u 0).cxy + 0 * _ + 0 * _ + 0 * _ +
                  (β * (wsDual.getD v 0).cxy + 0 * _ + 0 * _ + 0 * _) = 0
                rw [hu_inv, hv_inv]; ring
            have hih := extractOutPass_spec c hc1 tabX tabY wsX wsY
              prodOff nextIdx (tabO ++ [none]) gs wsOut wsDual1
              hlenO (by simp [wsDual1, hlenD]) (hfull_eq ▸ hX_sem) (hfull_eq ▸ hY_sem)
              hc01 hbgs (by simpa [List.length_append] using hval.2) hpbound' hpsem' hinv1
            dsimp only at hih
            have htab_len : (tabO ++ [none]).length = tabO.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [extractOutPass, hu_eq, hv_eq]; exact Nat.le_trans hih.1 (Nat.le_succ _)
            · simp only [extractOutPass, hu_eq, hv_eq, hih.2.1, htab_len, List.length_cons]; omega
            · simp only [extractOutPass, hu_eq, hv_eq]; exact hih.2.2.1
            · simp only [extractOutPass, hu_eq, hv_eq]; exact hih.2.2.2.1
            · simp only [extractOutPass, hu_eq, hv_eq]; exact hih.2.2.2.2
          · rename_i v'
            rw [hu_eq] at hu_inv; rw [hv_eq] at hv_inv
            set wsOut1 := wsOut ++ [0 * wsOut.getD v' 0 + β * wsOut.getD v' 0]
            have hpsem1 : ∀ t < (collectBilinPairs tabX tabY gs).length,
                let p := (collectBilinPairs tabX tabY gs).getD t (0, 0)
                wsOut1.getD (prodOff + t) 0 = wsX.getD p.1 0 * wsY.getD p.2 0 := fun t ht => by
              have hlt : prodOff + t < wsOut.length := by omega
              rw [show wsOut1 = _ from rfl, list_getD_append_left' wsOut _ 0 hlt]
              exact hpsem' t ht
            have hinv1 : ∀ w < (tabO ++ [some nextIdx]).length,
                match (tabO ++ [some nextIdx]).getD w none with
                | some k' => k' < nextIdx + 1 ∧ wsOut1.getD k' 0 = (wsDual1.getD w 0).cxy
                | none    => (wsDual1.getD w 0).cxy = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tabO.length
              · rw [list_getD_append_left' tabO _ none hlt,
                  show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 (hlenD ▸ hlt)]
                have hw0 := hinv w hlt
                cases htw : tabO.getD w none with
                | none => rw [htw] at hw0; exact hw0
                | some k' =>
                    rw [htw] at hw0
                    refine ⟨by omega, ?_⟩
                    rw [show wsOut1 = _ from rfl, list_getD_append_left' wsOut _ 0 (hlenO ▸ hw0.1)]
                    exact hw0.2
              · have heq : w = tabO.length := by omega
                subst heq
                rw [list_getD_snoc_self', ← hlenD, show wsDual1 = _ from rfl, list_getD_snoc_self']
                refine ⟨by omega, ?_⟩
                rw [← hlenO, show wsOut1 = _ from rfl, list_getD_snoc_self']
                change 0 * _ + β * wsOut.getD v' 0 =
                  (α * (wsDual.getD u 0).cxy + 0 * _ + 0 * _ + 0 * _) +
                  (β * (wsDual.getD v 0).cxy + 0 * _ + 0 * _ + 0 * _)
                rw [hu_inv, hv_inv.2]; ring
            have hih := extractOutPass_spec c hc1 tabX tabY wsX wsY
              prodOff (nextIdx + 1) (tabO ++ [some nextIdx]) gs wsOut1 wsDual1
              (by simp [wsOut1, hlenO]) (by simp [wsDual1, hlenD])
              (hfull_eq ▸ hX_sem) (hfull_eq ▸ hY_sem)
              hc01 hbgs (by simpa [List.length_append] using hval.2) (by omega) hpsem1 hinv1
            dsimp only at hih
            have htab_len : (tabO ++ [some nextIdx]).length = tabO.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [extractOutPass, hu_eq, hv_eq, List.length_cons]; omega
            · simp only [extractOutPass, hu_eq, hv_eq, hih.2.1, htab_len, List.length_cons]; omega
            · simp only [extractOutPass, hu_eq, hv_eq, linFormGatesValidFrom, LinFormGate.valid,
                Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hv_inv.1, hv_inv.1⟩, hih.2.2.1⟩
            · intro g' hg'
              simp only [extractOutPass, hu_eq, hv_eq, List.mem_cons] at hg'
              rcases hg' with rfl | hg'
              · exact ⟨by rw [abs_zero]; exact hc0_le, hβc⟩
              · exact hih.2.2.2.1 g' hg'
            · simp only [extractOutPass, hu_eq, hv_eq, List.length_cons]
              intro w hw
              have h := hih.2.2.2.2 w hw
              cases htab : (extractOutPass tabX tabY prodOff (nextIdx + 1)
                (tabO ++ [some nextIdx]) gs).2.getD w none with
              | none => rw [htab] at h; exact h
              | some k' => rw [htab] at h; exact ⟨by omega, h.2⟩
          · rename_i u'
            rw [hu_eq] at hu_inv; rw [hv_eq] at hv_inv
            set wsOut1 := wsOut ++ [α * wsOut.getD u' 0 + 0 * wsOut.getD u' 0]
            have hpsem1 : ∀ t < (collectBilinPairs tabX tabY gs).length,
                let p := (collectBilinPairs tabX tabY gs).getD t (0, 0)
                wsOut1.getD (prodOff + t) 0 = wsX.getD p.1 0 * wsY.getD p.2 0 := fun t ht => by
              have hlt : prodOff + t < wsOut.length := by omega
              rw [show wsOut1 = _ from rfl, list_getD_append_left' wsOut _ 0 hlt]
              exact hpsem' t ht
            have hinv1 : ∀ w < (tabO ++ [some nextIdx]).length,
                match (tabO ++ [some nextIdx]).getD w none with
                | some k' => k' < nextIdx + 1 ∧ wsOut1.getD k' 0 = (wsDual1.getD w 0).cxy
                | none    => (wsDual1.getD w 0).cxy = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tabO.length
              · rw [list_getD_append_left' tabO _ none hlt,
                  show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 (hlenD ▸ hlt)]
                have hw0 := hinv w hlt
                cases htw : tabO.getD w none with
                | none => rw [htw] at hw0; exact hw0
                | some k' =>
                    rw [htw] at hw0
                    refine ⟨by omega, ?_⟩
                    rw [show wsOut1 = _ from rfl, list_getD_append_left' wsOut _ 0 (hlenO ▸ hw0.1)]
                    exact hw0.2
              · have heq : w = tabO.length := by omega
                subst heq
                rw [list_getD_snoc_self', ← hlenD, show wsDual1 = _ from rfl, list_getD_snoc_self']
                refine ⟨by omega, ?_⟩
                rw [← hlenO, show wsOut1 = _ from rfl, list_getD_snoc_self']
                change α * wsOut.getD u' 0 + 0 * _ =
                  (α * (wsDual.getD u 0).cxy + 0 * _ + 0 * _ + 0 * _) +
                  (β * (wsDual.getD v 0).cxy + 0 * _ + 0 * _ + 0 * _)
                rw [hv_inv, hu_inv.2]; ring
            have hih := extractOutPass_spec c hc1 tabX tabY wsX wsY
              prodOff (nextIdx + 1) (tabO ++ [some nextIdx]) gs wsOut1 wsDual1
              (by simp [wsOut1, hlenO]) (by simp [wsDual1, hlenD])
              (hfull_eq ▸ hX_sem) (hfull_eq ▸ hY_sem)
              hc01 hbgs (by simpa [List.length_append] using hval.2) (by omega) hpsem1 hinv1
            dsimp only at hih
            have htab_len : (tabO ++ [some nextIdx]).length = tabO.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [extractOutPass, hu_eq, hv_eq, List.length_cons]; omega
            · simp only [extractOutPass, hu_eq, hv_eq, hih.2.1, htab_len, List.length_cons]; omega
            · simp only [extractOutPass, hu_eq, hv_eq, linFormGatesValidFrom, LinFormGate.valid,
                Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hu_inv.1, hu_inv.1⟩, hih.2.2.1⟩
            · intro g' hg'
              simp only [extractOutPass, hu_eq, hv_eq, List.mem_cons] at hg'
              rcases hg' with rfl | hg'
              · exact ⟨hαc, by rw [abs_zero]; exact hc0_le⟩
              · exact hih.2.2.2.1 g' hg'
            · simp only [extractOutPass, hu_eq, hv_eq, List.length_cons]
              intro w hw
              have h := hih.2.2.2.2 w hw
              cases htab : (extractOutPass tabX tabY prodOff (nextIdx + 1)
                (tabO ++ [some nextIdx]) gs).2.getD w none with
              | none => rw [htab] at h; exact h
              | some k' => rw [htab] at h; exact ⟨by omega, h.2⟩
          · rename_i u' v'
            rw [hu_eq] at hu_inv; rw [hv_eq] at hv_inv
            set wsOut1 := wsOut ++ [α * wsOut.getD u' 0 + β * wsOut.getD v' 0]
            have hpsem1 : ∀ t < (collectBilinPairs tabX tabY gs).length,
                let p := (collectBilinPairs tabX tabY gs).getD t (0, 0)
                wsOut1.getD (prodOff + t) 0 = wsX.getD p.1 0 * wsY.getD p.2 0 := fun t ht => by
              have hlt : prodOff + t < wsOut.length := by omega
              rw [show wsOut1 = _ from rfl, list_getD_append_left' wsOut _ 0 hlt]
              exact hpsem' t ht
            have hinv1 : ∀ w < (tabO ++ [some nextIdx]).length,
                match (tabO ++ [some nextIdx]).getD w none with
                | some k' => k' < nextIdx + 1 ∧ wsOut1.getD k' 0 = (wsDual1.getD w 0).cxy
                | none    => (wsDual1.getD w 0).cxy = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tabO.length
              · rw [list_getD_append_left' tabO _ none hlt,
                  show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 (hlenD ▸ hlt)]
                have hw0 := hinv w hlt
                cases htw : tabO.getD w none with
                | none => rw [htw] at hw0; exact hw0
                | some k' =>
                    rw [htw] at hw0
                    refine ⟨by omega, ?_⟩
                    rw [show wsOut1 = _ from rfl, list_getD_append_left' wsOut _ 0 (hlenO ▸ hw0.1)]
                    exact hw0.2
              · have heq : w = tabO.length := by omega
                subst heq
                rw [list_getD_snoc_self', ← hlenD, show wsDual1 = _ from rfl, list_getD_snoc_self']
                refine ⟨by omega, ?_⟩
                rw [← hlenO, show wsOut1 = _ from rfl, list_getD_snoc_self']
                change α * wsOut.getD u' 0 + β * wsOut.getD v' 0 =
                  (α * (wsDual.getD u 0).cxy + 0 * _ + 0 * _ + 0 * _) +
                  (β * (wsDual.getD v 0).cxy + 0 * _ + 0 * _ + 0 * _)
                rw [hu_inv.2, hv_inv.2]; ring
            have hih := extractOutPass_spec c hc1 tabX tabY wsX wsY
              prodOff (nextIdx + 1) (tabO ++ [some nextIdx]) gs wsOut1 wsDual1
              (by simp [wsOut1, hlenO]) (by simp [wsDual1, hlenD])
              (hfull_eq ▸ hX_sem) (hfull_eq ▸ hY_sem)
              hc01 hbgs (by simpa [List.length_append] using hval.2) (by omega) hpsem1 hinv1
            dsimp only at hih
            have htab_len : (tabO ++ [some nextIdx]).length = tabO.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [extractOutPass, hu_eq, hv_eq, List.length_cons]; omega
            · simp only [extractOutPass, hu_eq, hv_eq, hih.2.1, htab_len, List.length_cons]; omega
            · simp only [extractOutPass, hu_eq, hv_eq, linFormGatesValidFrom, LinFormGate.valid,
                Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hu_inv.1, hv_inv.1⟩, hih.2.2.1⟩
            · intro g' hg'
              simp only [extractOutPass, hu_eq, hv_eq, List.mem_cons] at hg'
              rcases hg' with rfl | hg'
              · exact ⟨hαc, hβc⟩
              · exact hih.2.2.2.1 g' hg'
            · simp only [extractOutPass, hu_eq, hv_eq, List.length_cons]
              intro w hw
              have h := hih.2.2.2.2 w hw
              cases htab : (extractOutPass tabX tabY prodOff (nextIdx + 1)
                (tabO ++ [some nextIdx]) gs).2.getD w none with
              | none => rw [htab] at h; exact h
              | some k' => rw [htab] at h; exact ⟨by omega, h.2⟩
      | mul u v =>
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          set valD := wsDual.getD u 0 * wsDual.getD v 0
          set wsDual1 := wsDual ++ [valD]
          have hfull_eq : evalArithWiresFromHom biDualScalar wsDual1 gs =
              evalArithWiresFromHom biDualScalar wsDual (.mul u v :: gs) := rfl
          have hc01 : ∀ w, (wsDual1.getD w 0).c0 = 0 := fun w => by
            by_cases hw : w < wsDual.length
            · rw [show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 hw]; exact hc0 w
            · by_cases heq : w = wsDual.length
              · subst heq
                rw [show wsDual1 = _ from rfl, list_getD_snoc_self']
                change (wsDual.getD u 0).c0 * (wsDual.getD v 0).c0 = 0
                rw [hc0 u, hc0 v]; ring
              · have hge : wsDual1.length ≤ w := by simp [wsDual1]; omega
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
          have hu_lt : u < wsDual.length := hlenD ▸ hval.1.1
          have hv_lt : v < wsDual.length := hlenD ▸ hval.1.2
          have hfull_len : (evalArithWiresFromHom biDualScalar wsDual (.mul u v :: gs)).length =
              wsDual.length + (gs.length + 1) := by
            rw [evalArithWiresFromHom_length, List.length_cons]
          have hu_full : (evalArithWiresFromHom biDualScalar wsDual (.mul u v :: gs)).getD u 0 =
              wsDual.getD u 0 :=
            evalArithWiresFromHom_prefix biDualScalar wsDual (.mul u v :: gs) hu_lt
          have hv_full : (evalArithWiresFromHom biDualScalar wsDual (.mul u v :: gs)).getD v 0 =
              wsDual.getD v 0 :=
            evalArithWiresFromHom_prefix biDualScalar wsDual (.mul u v :: gs) hv_lt
          have hXu := hX_sem u (by omega); rw [hu_full] at hXu
          have hXv := hX_sem v (by omega); rw [hv_full] at hXv
          have hYu := hY_sem u (by omega); rw [hu_full] at hYu
          have hYv := hY_sem v (by omega); rw [hv_full] at hYv
          have hval_cxy : valD.cxy =
              (wsDual.getD u 0).cx * (wsDual.getD v 0).cy +
                (wsDual.getD v 0).cx * (wsDual.getD u 0).cy := by
            change (wsDual.getD u 0).c0 * (wsDual.getD v 0).cxy +
              (wsDual.getD u 0).cx * (wsDual.getD v 0).cy +
              (wsDual.getD u 0).cy * (wsDual.getD v 0).cx +
              (wsDual.getD u 0).cxy * (wsDual.getD v 0).c0 = _
            rw [hc0 u, hc0 v]; ring
          cases hXu_eq : tabX.getD u none <;> cases hYv_eq : tabY.getD v none <;>
          cases hXv_eq : tabX.getD v none <;> cases hYu_eq : tabY.getD u none
          all_goals
            simp only [collectBilinPairs, hXu_eq, hYv_eq, hXv_eq, hYu_eq, List.nil_append,
              List.cons_append] at hpbound hpsem
          case some.some.some.some lu rv lv ru =>
            rw [hXu_eq] at hXu; rw [hYv_eq] at hYv; rw [hXv_eq] at hXv; rw [hYu_eq] at hYu
            have hp0 : wsOut.getD prodOff 0 = wsX.getD lu 0 * wsY.getD rv 0 := by
              have h := hpsem 0 (by simp)
              simpa [Nat.add_zero] using h
            have hp1 : wsOut.getD (prodOff + 1) 0 = wsX.getD lv 0 * wsY.getD ru 0 := by
              have h := hpsem 1 (by simp)
              simpa using h
            set wsOut1 := wsOut ++ [1 * wsOut.getD prodOff 0 + 1 * wsOut.getD (prodOff + 1) 0]
            have hbound_gs : prodOff + 2 + (collectBilinPairs tabX tabY gs).length ≤ nextIdx + 1 := by
              simp only [List.length_cons] at hpbound; omega
            have hpsem1 : ∀ t < (collectBilinPairs tabX tabY gs).length,
                let p := (collectBilinPairs tabX tabY gs).getD t (0, 0)
                wsOut1.getD (prodOff + 2 + t) 0 = wsX.getD p.1 0 * wsY.getD p.2 0 := fun t ht => by
              have hlt : prodOff + 2 + t < wsOut.length := by
                simp only [List.length_cons] at hpbound; omega
              rw [show wsOut1 = _ from rfl, list_getD_append_left' wsOut _ 0 hlt]
              have h := hpsem (t + 2) (by simp only [List.length_cons]; omega)
              have heq_idx : prodOff + (t + 2) = prodOff + 2 + t := by omega
              rw [heq_idx] at h
              simpa [List.getD_eq_getElem?_getD] using h
            have hinv1 : ∀ w < (tabO ++ [some nextIdx]).length,
                match (tabO ++ [some nextIdx]).getD w none with
                | some k' => k' < nextIdx + 1 ∧ wsOut1.getD k' 0 = (wsDual1.getD w 0).cxy
                | none    => (wsDual1.getD w 0).cxy = 0 := fun w hw => by
              rw [List.length_append, List.length_singleton] at hw
              by_cases hlt : w < tabO.length
              · rw [list_getD_append_left' tabO _ none hlt,
                  show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 (hlenD ▸ hlt)]
                have hw0 := hinv w hlt
                cases htw : tabO.getD w none with
                | none => rw [htw] at hw0; exact hw0
                | some k' =>
                    rw [htw] at hw0
                    refine ⟨by omega, ?_⟩
                    rw [show wsOut1 = _ from rfl, list_getD_append_left' wsOut _ 0 (hlenO ▸ hw0.1)]
                    exact hw0.2
              · have heq : w = tabO.length := by omega
                subst heq
                rw [list_getD_snoc_self', ← hlenD, show wsDual1 = _ from rfl, list_getD_snoc_self']
                refine ⟨by omega, ?_⟩
                rw [← hlenO, show wsOut1 = _ from rfl, list_getD_snoc_self',
                  hp0, hp1, hval_cxy, hXu, hYv, hXv, hYu]; ring
            have hih := extractOutPass_spec c hc1 tabX tabY wsX wsY
              (prodOff + 2) (nextIdx + 1) (tabO ++ [some nextIdx]) gs wsOut1 wsDual1
              (by simp [wsOut1, hlenO]) (by simp [wsDual1, hlenD])
              (hfull_eq ▸ hX_sem) (hfull_eq ▸ hY_sem)
              hc01 hbgs (by simpa [List.length_append] using hval.2) hbound_gs hpsem1 hinv1
            dsimp only at hih
            have htab_len : (tabO ++ [some nextIdx]).length = tabO.length + 1 := by simp
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq, List.length_cons]; omega
            · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq, hih.2.1,
                htab_len, List.length_cons]; omega
            · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq, linFormGatesValidFrom,
                LinFormGate.valid, Bool.and_eq_true, decide_eq_true_eq]
              simp only [List.length_cons] at hpbound
              exact ⟨⟨by omega, by omega⟩, hih.2.2.1⟩
            · intro g' hg'
              simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq, List.mem_cons] at hg'
              rcases hg' with rfl | hg'
              · exact ⟨by rw [abs_one]; exact hc1, by rw [abs_one]; exact hc1⟩
              · exact hih.2.2.2.1 g' hg'
            · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq, List.length_cons]
              intro w hw
              have h := hih.2.2.2.2 w hw
              cases htab : (extractOutPass tabX tabY (prodOff + 2) (nextIdx + 1)
                (tabO ++ [some nextIdx]) gs).2.getD w none with
              | none => rw [htab] at h; exact h
              | some k' => rw [htab] at h; exact ⟨by omega, h.2⟩
          all_goals
            first
            | ( rw [hXu_eq] at hXu; rw [hYv_eq] at hYv
                have h2zero : (wsDual.getD v 0).cx * (wsDual.getD u 0).cy = 0 := by
                  first
                  | (rw [hXv_eq] at hXv; rw [hXv, zero_mul])
                  | (rw [hYu_eq] at hYu; rw [hYu, mul_zero])
                have hp0 := hpsem 0 (by simp)
                simp only [Nat.add_zero] at hp0
                have hp0' : wsOut.getD prodOff 0 = (wsDual.getD u 0).cx * (wsDual.getD v 0).cy := by
                  rw [← hXu, ← hYv]
                  exact hp0
                have hbound_gs : prodOff + 1 + (collectBilinPairs tabX tabY gs).length ≤ nextIdx := by
                  simp only [List.length_cons] at hpbound; omega
                have hpsem1 : ∀ t < (collectBilinPairs tabX tabY gs).length,
                    let p := (collectBilinPairs tabX tabY gs).getD t (0, 0)
                    wsOut.getD (prodOff + 1 + t) 0 = wsX.getD p.1 0 * wsY.getD p.2 0 := fun t ht => by
                  have h := hpsem (t + 1) (by simp only [List.length_cons]; omega)
                  have heq_idx : prodOff + (t + 1) = prodOff + 1 + t := by omega
                  rw [heq_idx] at h
                  simpa [List.getD_eq_getElem?_getD] using h
                have hinv1 : ∀ w < (tabO ++ [some prodOff]).length,
                    match (tabO ++ [some prodOff]).getD w none with
                    | some k' => k' < nextIdx ∧ wsOut.getD k' 0 = (wsDual1.getD w 0).cxy
                    | none    => (wsDual1.getD w 0).cxy = 0 := fun w hw => by
                  rw [List.length_append, List.length_singleton] at hw
                  by_cases hlt : w < tabO.length
                  · rw [list_getD_append_left' tabO _ none hlt,
                      show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 (hlenD ▸ hlt)]
                    exact hinv w hlt
                  · have heq : w = tabO.length := by omega
                    subst heq
                    rw [list_getD_snoc_self', ← hlenD, show wsDual1 = _ from rfl, list_getD_snoc_self']
                    simp only [List.length_cons] at hpbound
                    refine ⟨by omega, ?_⟩
                    rw [hp0', hval_cxy, h2zero, add_zero]
                have hih := extractOutPass_spec c hc1 tabX tabY wsX wsY
                  (prodOff + 1) nextIdx (tabO ++ [some prodOff]) gs wsOut wsDual1
                  hlenO (by simp [wsDual1, hlenD]) (hfull_eq ▸ hX_sem) (hfull_eq ▸ hY_sem)
                  hc01 hbgs (by simpa [List.length_append] using hval.2) hbound_gs hpsem1 hinv1
                dsimp only at hih
                have htab_len : (tabO ++ [some prodOff]).length = tabO.length + 1 := by simp
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq]
                  exact Nat.le_trans hih.1 (Nat.le_succ _)
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq, hih.2.1,
                    htab_len, List.length_cons]; omega
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq]; exact hih.2.2.1
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq]; exact hih.2.2.2.1
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq]; exact hih.2.2.2.2 )
            | ( rw [hXv_eq] at hXv; rw [hYu_eq] at hYu
                have h1zero : (wsDual.getD u 0).cx * (wsDual.getD v 0).cy = 0 := by
                  first
                  | (rw [hXu_eq] at hXu; rw [hXu, zero_mul])
                  | (rw [hYv_eq] at hYv; rw [hYv, mul_zero])
                have hp0 := hpsem 0 (by simp)
                simp only [Nat.add_zero] at hp0
                have hp0' : wsOut.getD prodOff 0 = (wsDual.getD v 0).cx * (wsDual.getD u 0).cy := by
                  rw [← hXv, ← hYu]
                  exact hp0
                have hbound_gs : prodOff + 1 + (collectBilinPairs tabX tabY gs).length ≤ nextIdx := by
                  simp only [List.length_cons] at hpbound; omega
                have hpsem1 : ∀ t < (collectBilinPairs tabX tabY gs).length,
                    let p := (collectBilinPairs tabX tabY gs).getD t (0, 0)
                    wsOut.getD (prodOff + 1 + t) 0 = wsX.getD p.1 0 * wsY.getD p.2 0 := fun t ht => by
                  have h := hpsem (t + 1) (by simp only [List.length_cons]; omega)
                  have heq_idx : prodOff + (t + 1) = prodOff + 1 + t := by omega
                  rw [heq_idx] at h
                  simpa [List.getD_eq_getElem?_getD] using h
                have hinv1 : ∀ w < (tabO ++ [some prodOff]).length,
                    match (tabO ++ [some prodOff]).getD w none with
                    | some k' => k' < nextIdx ∧ wsOut.getD k' 0 = (wsDual1.getD w 0).cxy
                    | none    => (wsDual1.getD w 0).cxy = 0 := fun w hw => by
                  rw [List.length_append, List.length_singleton] at hw
                  by_cases hlt : w < tabO.length
                  · rw [list_getD_append_left' tabO _ none hlt,
                      show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 (hlenD ▸ hlt)]
                    exact hinv w hlt
                  · have heq : w = tabO.length := by omega
                    subst heq
                    rw [list_getD_snoc_self', ← hlenD, show wsDual1 = _ from rfl, list_getD_snoc_self']
                    simp only [List.length_cons] at hpbound
                    refine ⟨by omega, ?_⟩
                    rw [hp0', hval_cxy, h1zero, zero_add]
                have hih := extractOutPass_spec c hc1 tabX tabY wsX wsY
                  (prodOff + 1) nextIdx (tabO ++ [some prodOff]) gs wsOut wsDual1
                  hlenO (by simp [wsDual1, hlenD]) (hfull_eq ▸ hX_sem) (hfull_eq ▸ hY_sem)
                  hc01 hbgs (by simpa [List.length_append] using hval.2) hbound_gs hpsem1 hinv1
                dsimp only at hih
                have htab_len : (tabO ++ [some prodOff]).length = tabO.length + 1 := by simp
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq]
                  exact Nat.le_trans hih.1 (Nat.le_succ _)
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq, hih.2.1,
                    htab_len, List.length_cons]; omega
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq]; exact hih.2.2.1
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq]; exact hih.2.2.2.1
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq]; exact hih.2.2.2.2 )
            | ( have h1zero : (wsDual.getD u 0).cx * (wsDual.getD v 0).cy = 0 := by
                  first
                  | (rw [hXu_eq] at hXu; rw [hXu, zero_mul])
                  | (rw [hYv_eq] at hYv; rw [hYv, mul_zero])
                have h2zero : (wsDual.getD v 0).cx * (wsDual.getD u 0).cy = 0 := by
                  first
                  | (rw [hXv_eq] at hXv; rw [hXv, zero_mul])
                  | (rw [hYu_eq] at hYu; rw [hYu, mul_zero])
                have hinv1 : ∀ w < (tabO ++ [none]).length,
                    match (tabO ++ [none]).getD w none with
                    | some k' => k' < nextIdx ∧ wsOut.getD k' 0 = (wsDual1.getD w 0).cxy
                    | none    => (wsDual1.getD w 0).cxy = 0 := fun w hw => by
                  rw [List.length_append, List.length_singleton] at hw
                  by_cases hlt : w < tabO.length
                  · rw [list_getD_append_left' tabO _ none hlt,
                      show wsDual1 = _ from rfl, list_getD_append_left' wsDual _ 0 (hlenD ▸ hlt)]
                    exact hinv w hlt
                  · have heq : w = tabO.length := by omega
                    subst heq
                    rw [list_getD_snoc_self', ← hlenD, show wsDual1 = _ from rfl, list_getD_snoc_self',
                      hval_cxy, h1zero, h2zero, add_zero]
                have hih := extractOutPass_spec c hc1 tabX tabY wsX wsY
                  prodOff nextIdx (tabO ++ [none]) gs wsOut wsDual1
                  hlenO (by simp [wsDual1, hlenD]) (hfull_eq ▸ hX_sem) (hfull_eq ▸ hY_sem)
                  hc01 hbgs (by simpa [List.length_append] using hval.2) hpbound hpsem hinv1
                dsimp only at hih
                have htab_len : (tabO ++ [none]).length = tabO.length + 1 := by simp
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq]
                  exact Nat.le_trans hih.1 (Nat.le_succ _)
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq, hih.2.1,
                    htab_len, List.length_cons]; omega
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq]; exact hih.2.2.1
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq]; exact hih.2.2.2.1
                · simp only [extractOutPass, hXu_eq, hYv_eq, hXv_eq, hYu_eq]; exact hih.2.2.2.2 )

/-- **Raz (2003) Exact Bilinearization Construction (`MatMulArithCirc.bilinearize`):**
Transforms any general arithmetic circuit `C : MatMulArithCirc R n` into a three-stage
`BilinMatMulCirc R n` computing the exact `(1, 1)` bilinear part of `C`. -/
def MatMulArithCirc.bilinearize {R : Type} [Zero R] [One R] {n : Nat}
    (C : MatMulArithCirc R n) : BilinMatMulCirc R n :=
  let N := n * n
  let initX : List (Option Nat) := (List.range N).map some ++ List.replicate N none
  let initY : List (Option Nat) := List.replicate N none ++ (List.range N).map some
  let resX := extractLinPass N initX C.gates
  let resY := extractLinPass N initY C.gates
  let pairs := collectBilinPairs resX.2 resY.2 C.gates
  let M := pairs.length
  let resO := extractOutPass resX.2 resY.2 0 M (List.replicate (2 * N) none) C.gates
  { numMul := M
    leftCirc :=
      { gates := resX.1
        outputs := fun t => (pairs[t.val]'t.isLt).1 }
    rightCirc :=
      { gates := resY.1
        outputs := fun t => (pairs[t.val]'t.isLt).2 }
    outCirc :=
      { gates := resO.1
        outputs := fun p =>
          let ik := finProdFinEquiv.symm p
          (resO.2.getD (C.outputs ik.1 ik.2) none).getD 0 } }

/-- **Raz (2003) Proposition 2.1 — Exact Bilinearization Theorem (`bilinearize_spec`):**
Every well-formed `c`-bounded (`1 ≤ c`) general arithmetic circuit `C : MatMulArithCirc ℝ n`
(`1 ≤ n`) computing `X * Y` bilinearizes to a well-formed `c`-bounded `BilinMatMulCirc ℝ n`
computing `X * Y` with zero scalar blowup and tight component size bounds:
- `leftCirc.size ≤ C.size`, `rightCirc.size ≤ C.size`, `numMul ≤ 2 * C.size`,
  `outCirc.size ≤ C.size`, and `total size ≤ 5 * C.size`. -/
theorem MatMulArithCirc.bilinearize_spec {n : Nat} (hn : 1 ≤ n)
    (C : MatMulArithCirc ℝ n) (hWF : C.WellFormed = true)
    (c : ℝ) (hc1 : 1 ≤ c) (hb : C.AllSymBounded c) (hcomp : C.ComputesMatMul) :
    let B := C.bilinearize
    B.WellFormed = true ∧
    B.AllSymBounded c ∧
    B.ComputesMatMul ∧
    B.leftCirc.size ≤ C.size ∧
    B.rightCirc.size ≤ C.size ∧
    B.numMul ≤ 2 * C.size ∧
    B.outCirc.size ≤ C.size ∧
    B.size ≤ 5 * C.size := by
  have hc0 : (0 : ℝ) ≤ c := le_trans zero_le_one hc1
  simp only [MatMulArithCirc.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hWF
  rcases hWF with ⟨hval, hout⟩
  set N := n * n
  set initX : List (Option Nat) := (List.range N).map some ++ List.replicate N none
  set initY : List (Option Nat) := List.replicate N none ++ (List.range N).map some
  have hinitX_len : initX.length = 2 * N := by simp [initX]; omega
  have hinitY_len : initY.length = 2 * N := by simp [initY]; omega
  -- Instantiate extractLinPass_spec on an arbitrary (X, Y)
  have hX_all : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      let resX := extractLinPass N initX C.gates
      resX.1.length ≤ C.gates.length ∧
      resX.2.length = 2 * N + C.gates.length ∧
      linFormGatesValidFrom N resX.1 = true ∧
      (∀ g ∈ resX.1, g.SymBounded c) ∧
      (∀ w < resX.2.length, match resX.2.getD w none with
        | some u' => u' < N + resX.1.length ∧
            (evalLinFormWiresFrom (initWireVals (matToVec X)) resX.1).getD u' 0 =
              ((evalArithWiresFromHom biDualScalar (initBiDualWires X Y) C.gates).getD w 0).cx
        | none    =>
            ((evalArithWiresFromHom biDualScalar (initBiDualWires X Y) C.gates).getD w 0).cx = 0) := by
    intro X Y
    have hsp := extractLinPass_spec c hc0 BiDual.cx rfl
      (fun α β a b => by
        change α * a.cx + 0 * a.c0 + (β * b.cx + 0 * b.c0) = α * a.cx + β * b.cx; ring)
      (fun a b ha hb => by change a.c0 * b.cx + a.cx * b.c0 = 0; rw [ha, hb]; ring)
      N initX C.gates (initWireVals (matToVec X)) (initBiDualWires X Y)
      (by simp [initWireVals, N])
      (by simp [initBiDualWires, initWireVals, hinitX_len, N]; omega)
      (by simpa [evalArithWiresFromHom] using evalBiDual_c0_zero X Y [])
      hb (hinitX_len ▸ hval)
      (by
        intro w hw
        rw [hinitX_len] at hw
        by_cases hwN : w < N
        · have h1 : initX.getD w none = some w := by
            simp [initX, List.getD_eq_getElem?_getD, List.getElem?_append_left, hwN]
          rw [h1]
          refine ⟨hwN, ?_⟩
          have hlenX : (initWireVals (matToVec X)).length = N := by simp [initWireVals, N]
          simp only [initBiDualWires, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by simp [hlenX, hwN]),
            List.getElem?_eq_getElem (by simp [hlenX, hwN]),
            List.getElem?_eq_getElem (by simp [hlenX, hwN])]
          simp
        · have h1 : initX.getD w none = none := by
            simp only [initX, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by simp; omega)]
            simp [show w - N < N by omega]
          rw [h1]
          have hlenX : ((initWireVals (matToVec X)).map fun r => (⟨0, r, 0, 0⟩ : BiDual ℝ)).length = N := by
            simp [initWireVals, N]
          simp only [initBiDualWires, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega)]
          have hsub : w - N < ((initWireVals (matToVec Y)).map fun r => (⟨0, 0, r, 0⟩ : BiDual ℝ)).length := by
            simp [initWireVals, N]; omega
          rw [hlenX, List.getElem?_eq_getElem hsub]; simp)
    simpa [hinitX_len] using hsp
  have hY_all : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      let resY := extractLinPass N initY C.gates
      resY.1.length ≤ C.gates.length ∧
      resY.2.length = 2 * N + C.gates.length ∧
      linFormGatesValidFrom N resY.1 = true ∧
      (∀ g ∈ resY.1, g.SymBounded c) ∧
      (∀ w < resY.2.length, match resY.2.getD w none with
        | some u' => u' < N + resY.1.length ∧
            (evalLinFormWiresFrom (initWireVals (matToVec Y)) resY.1).getD u' 0 =
              ((evalArithWiresFromHom biDualScalar (initBiDualWires X Y) C.gates).getD w 0).cy
        | none    =>
            ((evalArithWiresFromHom biDualScalar (initBiDualWires X Y) C.gates).getD w 0).cy = 0) := by
    intro X Y
    have hsp := extractLinPass_spec c hc0 BiDual.cy rfl
      (fun α β a b => by
        change α * a.cy + 0 * a.c0 + (β * b.cy + 0 * b.c0) = α * a.cy + β * b.cy; ring)
      (fun a b ha hb => by change a.c0 * b.cy + a.cy * b.c0 = 0; rw [ha, hb]; ring)
      N initY C.gates (initWireVals (matToVec Y)) (initBiDualWires X Y)
      (by simp [initWireVals, N])
      (by simp [initBiDualWires, initWireVals, hinitY_len, N]; omega)
      (by simpa [evalArithWiresFromHom] using evalBiDual_c0_zero X Y [])
      hb (hinitY_len ▸ hval)
      (by
        intro w hw
        rw [hinitY_len] at hw
        by_cases hwN : w < N
        · have h1 : initY.getD w none = none := by
            simp only [initY, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by simp [hwN]), List.getElem?_replicate]
            simp [hwN]
          rw [h1]
          have hlenX : (initWireVals (matToVec X)).length = N := by simp [initWireVals, N]
          simp only [initBiDualWires, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by simp [hlenX, hwN]),
            List.getElem?_eq_getElem (by simp [hlenX, hwN])]
          simp
        · have h1 : initY.getD w none = some (w - N) := by
            simp only [initY, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by simp; omega)]
            simp [show w - N < N by omega]
          rw [h1]
          refine ⟨by omega, ?_⟩
          have hlenX : ((initWireVals (matToVec X)).map fun r => (⟨0, r, 0, 0⟩ : BiDual ℝ)).length = N := by
            simp [initWireVals, N]
          have hlenY : (initWireVals (matToVec Y)).length = N := by simp [initWireVals, N]
          simp only [initBiDualWires, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega), hlenX,
            List.getElem?_eq_getElem (by simp [hlenY]; omega),
            List.getElem?_eq_getElem (by simp [hlenY]; omega)]
          simp)
    simpa [hinitY_len] using hsp
  set resX := extractLinPass N initX C.gates
  set resY := extractLinPass N initY C.gates
  set pairs := collectBilinPairs resX.2 resY.2 C.gates
  set M := pairs.length
  set resO := extractOutPass resX.2 resY.2 0 M (List.replicate (2 * N) none) C.gates
  have hX0 := hX_all 0 0
  have hY0 := hY_all 0 0
  have hpairs_bounds : ∀ p ∈ pairs, p.1 < N + resX.1.length ∧ p.2 < N + resY.1.length := by
    apply collectBilinPairs_mem_bounds
    · intro w
      by_cases hw : w < resX.2.length
      · have h := hX0.2.2.2.2 w hw
        cases ht : resX.2.getD w none with
        | none => trivial
        | some lu => rw [ht] at h; exact h.1
      · have hnone : resX.2.getD w none = none := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hw)]
        rw [hnone]; trivial
    · intro w
      by_cases hw : w < resY.2.length
      · have h := hY0.2.2.2.2 w hw
        cases ht : resY.2.getD w none with
        | none => trivial
        | some rv => rw [ht] at h; exact h.1
      · have hnone : resY.2.getD w none = none := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hw)]
        rw [hnone]; trivial
  have hO_all : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      let wsX := evalLinFormWiresFrom (initWireVals (matToVec X)) resX.1
      let wsY := evalLinFormWiresFrom (initWireVals (matToVec Y)) resY.1
      let prodVec : Fin M → ℝ := fun t =>
        wsX.getD (pairs[t.val]'t.isLt).1 0 * wsY.getD (pairs[t.val]'t.isLt).2 0
      resO.1.length ≤ C.gates.length ∧
      resO.2.length = 2 * N + C.gates.length ∧
      linFormGatesValidFrom M resO.1 = true ∧
      (∀ g ∈ resO.1, g.SymBounded c) ∧
      (∀ w < resO.2.length, match resO.2.getD w none with
        | some u' => u' < M + resO.1.length ∧
            (evalLinFormWiresFrom (initWireVals prodVec) resO.1).getD u' 0 =
              ((evalArithWiresFromHom biDualScalar (initBiDualWires X Y) C.gates).getD w 0).cxy
        | none    =>
            ((evalArithWiresFromHom biDualScalar (initBiDualWires X Y) C.gates).getD w 0).cxy = 0) := by
    intro X Y
    have hX := hX_all X Y
    have hY := hY_all X Y
    let wsX := evalLinFormWiresFrom (initWireVals (matToVec X)) resX.1
    let wsY := evalLinFormWiresFrom (initWireVals (matToVec Y)) resY.1
    let prodVec : Fin M → ℝ := fun t =>
      wsX.getD (pairs[t.val]'t.isLt).1 0 * wsY.getD (pairs[t.val]'t.isLt).2 0
    have hlen_dual : (evalArithWiresFromHom biDualScalar (initBiDualWires X Y) C.gates).length =
        2 * N + C.gates.length := by
      rw [evalArithWiresFromHom_length]
      simp [initBiDualWires, initWireVals, N]; omega
    have hsp := extractOutPass_spec c hc1 resX.2 resY.2 wsX wsY
      0 M (List.replicate (2 * N) none) C.gates (initWireVals prodVec) (initBiDualWires X Y)
      (by simp [initWireVals])
      (by simp [initBiDualWires, initWireVals, N]; omega)
      (by
        intro w hw
        have hw' : w < resX.2.length := by omega
        have hx := hX.2.2.2.2 w hw'
        cases ht : resX.2.getD w none with
        | none => rw [ht] at hx; exact hx
        | some lu => rw [ht] at hx; exact hx.2)
      (by
        intro w hw
        have hw' : w < resY.2.length := by omega
        have hy := hY.2.2.2.2 w hw'
        cases ht : resY.2.getD w none with
        | none => rw [ht] at hy; exact hy
        | some rv => rw [ht] at hy; exact hy.2)
      (by simpa [evalArithWiresFromHom] using evalBiDual_c0_zero X Y [])
      hb (by simpa [List.length_replicate] using hval) (by simp [M, pairs])
      (by
        intro t ht
        have htM : t < M := ht
        have hlen_iv : (initWireVals prodVec).length = M := by simp [initWireVals]
        have ht_iv : t < (initWireVals prodVec).length := hlen_iv.symm ▸ htM
        have h1 : (initWireVals prodVec).getD (0 + t) 0 = prodVec ⟨t, htM⟩ := by
          rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_iv]
          simp [initWireVals, List.getElem_finRange]
        have h2 : pairs.getD t (0, 0) = pairs[t]'htM := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htM]
        rw [h1]
        change prodVec ⟨t, htM⟩ = wsX.getD (pairs.getD t (0, 0)).1 0 * wsY.getD (pairs.getD t (0, 0)).2 0
        rw [h2])
      (by
        intro w hw
        rw [List.length_replicate] at hw
        have hnone : (List.replicate (2 * N) (none : Option Nat)).getD w none = none := by
          simp [List.getD_eq_getElem?_getD, hw]
        rw [hnone]
        simp only [initBiDualWires, List.getD_eq_getElem?_getD]
        by_cases hwN : w < ((initWireVals (matToVec X)).map fun r => (⟨0, r, 0, 0⟩ : BiDual ℝ)).length
        · rw [List.getElem?_append_left hwN, List.getElem?_eq_getElem hwN]; simp
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hwN)]
          have hsub : w - ((initWireVals (matToVec X)).map fun r => (⟨0, r, 0, 0⟩ : BiDual ℝ)).length <
              ((initWireVals (matToVec Y)).map fun r => (⟨0, 0, r, 0⟩ : BiDual ℝ)).length := by
            simp [initWireVals] at hwN ⊢; omega
          rw [List.getElem?_eq_getElem hsub]; simp)
    dsimp only at hsp
    rw [List.length_replicate] at hsp
    exact hsp
  have hO0 := hO_all 0 0
  -- Every output (i, k) must map to `some w` in resO.2 because (X * Y) i k is not identically 0!
  have hout_some : ∀ i k : Fin n, ∃ u', resO.2.getD (C.outputs i k) none = some u' ∧
      u' < M + resO.1.length := by
    intro i k
    have h0 : Fin n := ⟨0, by omega⟩
    let X0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c => if r = i ∧ c = h0 then 1 else 0
    let Y0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c => if r = h0 ∧ c = k then 1 else 0
    have hprod_one : (X0 * Y0) i k = 1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single h0]
      · simp [X0, Y0]
      · intro b _ hb; simp [X0, Y0, hb]
      · intro hnot; exact absurd (Finset.mem_univ h0) hnot
    have hcxy := computesMatMul_biDual_cxy C hcomp X0 Y0 i k
    rw [hprod_one] at hcxy
    have hOxy := hO_all X0 Y0
    have hlt : C.outputs i k < resO.2.length := by
      rw [hOxy.2.1]; exact hout i k
    have hstep := hOxy.2.2.2.2 (C.outputs i k) hlt
    cases htab : resO.2.getD (C.outputs i k) none with
    | none =>
        rw [htab] at hstep
        exfalso; linarith
    | some u' =>
        rw [htab] at hstep
        exact ⟨u', rfl, hstep.1⟩
  have hWF_B : C.bilinearize.WellFormed = true := by
    simp only [BilinMatMulCirc.WellFormed, MatMulArithCirc.bilinearize, LinFormCirc.WellFormed,
      Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
    refine ⟨⟨⟨hX0.2.2.1, fun t =>
        decide_eq_true (hpairs_bounds (pairs[t.val]'t.isLt) (List.getElem_mem t.isLt)).1⟩,
      ⟨hY0.2.2.1, fun t =>
        decide_eq_true (hpairs_bounds (pairs[t.val]'t.isLt) (List.getElem_mem t.isLt)).2⟩⟩,
      ⟨hO0.2.2.1, fun p => ?_⟩⟩
    obtain ⟨u', hu', hult⟩ := hout_some (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    apply decide_eq_true
    change ((resO.2.getD (C.outputs (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      none).getD 0) < M + resO.1.length
    rw [hu']
    exact hult
  have hb_B : C.bilinearize.AllSymBounded c :=
    ⟨hX0.2.2.2.1, hY0.2.2.2.1, hO0.2.2.2.1⟩
  have hcomp_B : C.bilinearize.ComputesMatMul := by
    intro X Y
    ext i k
    have hOxy := hO_all X Y
    obtain ⟨u', hu', _⟩ := hout_some i k
    have hlt : C.outputs i k < resO.2.length := by rw [hOxy.2.1]; exact hout i k
    have hstep := hOxy.2.2.2.2 (C.outputs i k) hlt
    rw [hu'] at hstep
    have hcxy := computesMatMul_biDual_cxy C hcomp X Y i k
    change (evalLinFormWiresFrom (initWireVals fun t : Fin M =>
      (evalLinFormWiresFrom (initWireVals (matToVec X)) resX.1).getD (pairs[t.val]'t.isLt).1 0 *
      (evalLinFormWiresFrom (initWireVals (matToVec Y)) resY.1).getD (pairs[t.val]'t.isLt).2 0)
      resO.1).getD
        ((resO.2.getD (C.outputs (finProdFinEquiv.symm (finProdFinEquiv (i, k))).1
          (finProdFinEquiv.symm (finProdFinEquiv (i, k))).2) none).getD 0) 0 = (X * Y) i k
    rw [Equiv.symm_apply_apply, hu', Option.getD_some]
    exact hstep.2.trans hcxy
  have hM_le : M ≤ 2 * C.size := collectBilinPairs_length_le resX.2 resY.2 C.gates
  have hLX_le : C.bilinearize.leftCirc.size ≤ C.size := hX0.1
  have hLY_le : C.bilinearize.rightCirc.size ≤ C.size := hY0.1
  have hLO_le : C.bilinearize.outCirc.size ≤ C.size := hO0.1
  have hS_le : C.bilinearize.size ≤ 5 * C.size := by
    change C.bilinearize.leftCirc.size + C.bilinearize.rightCirc.size + M +
      C.bilinearize.outCirc.size ≤ 5 * C.size
    omega
  exact ⟨hWF_B, hb_B, hcomp_B, hLX_le, hLY_le, hM_le, hLO_le, hS_le⟩

/-! ## Section 5: Morgenstern Minor Bounds & Matrix-Product Linear-Slice Specialization -/

/-- **Morgenstern Rectangular Minor Potential Bound (`morgenstern_minor_potential`):**
Every `r × r` submatrix `L.toMatrix.submatrix I J` of a well-formed rectangular linear circuit
`L : LinFormCirc R N M` satisfies
`|det (L.toMatrix.submatrix I J)| ≤ (L.gates.map LinFormGate.detWeight).prod`. -/
theorem morgenstern_minor_potential {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {N M r : Nat} (L : LinFormCirc R N M)
    (hWF : L.WellFormed = true) (I : Fin r ↪ Fin M) (J : Fin r ↪ Fin N) :
    |(L.toMatrix.submatrix I J).det| ≤ (L.gates.map LinFormGate.detWeight).prod := by
  classical
  have hWF' := hWF
  simp only [LinFormCirc.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hWF'
  let outSq : Fin N → Nat := fun a =>
    if h : ∃ t : Fin r, J t = a then L.outputs (I (Classical.choose h)) else a.val
  let Lsq : LinFormCirc R N N := { gates := L.gates, outputs := outSq }
  have hWFsq : Lsq.WellFormed = true := by
    simp only [Lsq, LinFormCirc.WellFormed, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, decide_eq_true_eq, true_implies]
    refine ⟨hWF'.1, fun a => ?_⟩
    dsimp only [outSq]
    split_ifs with h
    · exact hWF'.2 _
    · exact lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)
  -- Partition `Fin N` into `range J ≃ Fin r` and `(range J)ᶜ`
  let S : Set (Fin N) := Set.range J
  let e1 : Fin r ≃ {a : Fin N // a ∈ S} := Equiv.ofInjective J J.injective
  let eSplit : Fin r ⊕ {a : Fin N // a ∉ S} ≃ Fin N :=
    (Equiv.sumCongr e1 (Equiv.refl _)).trans (Equiv.Set.sumCompl S)
  have hdet_eq : Lsq.toMatrix.det = (L.toMatrix.submatrix I J).det := by
    rw [← Matrix.det_submatrix_equiv_self eSplit Lsq.toMatrix]
    -- Show the conjugated matrix is block upper-triangular with blocks (L.submatrix I J, *, 0, 1)
    have hrows_init : ∀ a : Fin N,
        (evalWireRowsFrom (initWireRows R N) L.gates).getD a.val 0 =
          fun k => if a = k then 1 else 0 := by
      intro a
      have hprefix : ∀ (rows : List (Fin N → R)) (gs : List (LinFormGate R)) {w : Nat},
          w < rows.length → (evalWireRowsFrom rows gs).getD w 0 = rows.getD w 0 := by
        intro rows gs
        induction gs generalizing rows with
        | nil => intro w _; rfl
        | cons g gs ih =>
            intro w hw
            rcases g with ⟨α, u, β, v⟩
            simp only [evalWireRowsFrom, List.foldl_cons, stepWireRows]
            have hw' : w < (rows ++ [fun k => α * rows.getD u 0 k + β * rows.getD v 0 k]).length := by
              simp; omega
            change (evalWireRowsFrom _ gs).getD w 0 = _
            rw [ih _ hw', list_getD_append_left' rows _ 0 hw]
      rw [hprefix (initWireRows R N) L.gates (by simp [initWireRows, a.isLt])]
      simp [initWireRows, List.getD_eq_getElem?_getD, List.getElem_finRange]
    have heSplit_inl : ∀ t : Fin r, eSplit (Sum.inl t) = J t := fun t => by
      change ((Equiv.Set.sumCompl S) (Sum.inl (e1 t)) : Fin N) = J t
      rfl
    have heSplit_inr : ∀ a : {a : Fin N // a ∉ S}, eSplit (Sum.inr a) = a.val := fun a => by
      change ((Equiv.Set.sumCompl S) (Sum.inr a) : Fin N) = a.val
      rfl
    have hblk : Lsq.toMatrix.submatrix eSplit eSplit =
        Matrix.fromBlocks (L.toMatrix.submatrix I J)
          (Matrix.of fun t (b : {a : Fin N // a ∉ S}) => L.toMatrix (I t) b.val)
          0
          1 := by
      ext x y
      cases x with
      | inl t =>
          have hex : ∃ t' : Fin r, J t' = J t := ⟨t, rfl⟩
          have hch : Classical.choose hex = t := J.injective (Classical.choose_spec hex)
          cases y with
          | inl t2 =>
              simp only [Matrix.submatrix_apply, heSplit_inl, Matrix.fromBlocks_apply₁₁, Lsq,
                LinFormCirc.toMatrix, Matrix.of_apply, outSq, hex, ↓reduceDIte, hch]
          | inr b =>
              simp only [Matrix.submatrix_apply, heSplit_inl, heSplit_inr,
                Matrix.fromBlocks_apply₁₂, Lsq, LinFormCirc.toMatrix, Matrix.of_apply, outSq,
                hex, ↓reduceDIte, hch]
      | inr a =>
          have hnex : ¬ ∃ t' : Fin r, J t' = a.val := a.property
          cases y with
          | inl t2 =>
              have hne : a.val ≠ J t2 := fun h => hnex ⟨t2, h.symm⟩
              simp only [Matrix.submatrix_apply, heSplit_inr, heSplit_inl,
                Matrix.fromBlocks_apply₂₁, Lsq, LinFormCirc.toMatrix, Matrix.of_apply, outSq,
                hnex, ↓reduceDIte, hrows_init, hne, ↓reduceIte, Matrix.zero_apply]
          | inr b =>
              simp only [Matrix.submatrix_apply, heSplit_inr, Matrix.fromBlocks_apply₂₂, Lsq,
                LinFormCirc.toMatrix, Matrix.of_apply, outSq, hnex, ↓reduceDIte, hrows_init,
                Matrix.one_apply, Subtype.ext_iff]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  rw [← hdet_eq]
  exact morgenstern_det_potential Lsq hWFsq

/-- **Morgenstern Symmetric Bounded-Coefficient Rectangular Minor Bound
(`morgenstern_minor_sym_bound`):**
Every `r × r` minor of a well-formed `c`-bounded (`1 ≤ c`) rectangular `LinFormCirc R N M`
satisfies `|det (L.toMatrix.submatrix I J)| ≤ (2 * c) ^ L.size`. -/
theorem morgenstern_minor_sym_bound {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {N M r : Nat} (L : LinFormCirc R N M)
    (hWF : L.WellFormed = true) (c : R) (hc : 1 ≤ c) (hb : L.AllSymBounded c)
    (I : Fin r ↪ Fin M) (J : Fin r ↪ Fin N) :
    |(L.toMatrix.submatrix I J).det| ≤ (2 * c) ^ L.size := by
  have h1 := morgenstern_minor_potential L hWF I J
  have h2c : (0 : R) ≤ 2 * c := by linarith
  have hprod : ∀ gs : List (LinFormGate R),
      (∀ g ∈ gs, g.SymBounded c) → (gs.map LinFormGate.detWeight).prod ≤ (2 * c) ^ gs.length := by
    intro gs
    induction gs with
    | nil => intro _; simp
    | cons g gs ih =>
        intro hgs
        have hg := hgs g List.mem_cons_self
        have htail := ih fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')
        have hw_le : g.detWeight ≤ 2 * c := by
          rcases g with ⟨α, u, β, v⟩
          exact max_le (by linarith) (by linarith [hg.1, hg.2])
        have htail_nonneg : 0 ≤ (gs.map LinFormGate.detWeight).prod :=
          List.prod_nonneg fun w hw => by
            simp only [List.mem_map] at hw
            obtain ⟨g', _, rfl⟩ := hw
            rcases g' with ⟨α, u, β, v⟩
            exact le_trans zero_le_one (le_max_left 1 _)
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        exact mul_le_mul hw_le htail htail_nonneg h2c
  exact h1.trans (hprod L.gates hb)

/-- Specialize the left matrix input `X := U` in a bilinear circuit `C : BilinMatMulCirc R n`,
yielding a square `LinFormCirc R (n * n) (n * n)` computing `Y ↦ C.eval U Y`. -/
def BilinMatMulCirc.fixLeft {R : Type} [Ring R] {n : Nat}
    (C : BilinMatMulCirc R n) (U : Matrix (Fin n) (Fin n) R) :
    LinFormCirc R (n * n) (n * n) :=
  let N := n * n
  let sR := C.rightCirc.size
  let lam := C.leftCirc.evalVec (matToVec U)
  let gsScale := (List.finRange C.numMul).map fun t =>
    LinFormGate.lin (lam t) (C.rightCirc.outputs t) 0 (C.rightCirc.outputs t)
  let gsOut := C.outCirc.gates.map (remapLinGate fun w => N + sR + w)
  { gates := C.rightCirc.gates ++ gsScale ++ gsOut
    outputs := fun p => N + sR + C.outCirc.outputs p }

private theorem linFormGatesValidFrom_map {R : Type} (f : Nat → Nat) (idx base : Nat)
    (gs : List (LinFormGate R))
    (hvalid : linFormGatesValidFrom base gs = true)
    (hf : ∀ k < gs.length, ∀ w < base + k, f w < idx + k) :
    linFormGatesValidFrom idx (gs.map (remapLinGate f)) = true := by
  induction gs generalizing idx base with
  | nil => rfl
  | cons g gs ih =>
      rcases g with ⟨α, u, β, v⟩
      simp only [linFormGatesValidFrom, LinFormGate.valid, Bool.and_eq_true,
        decide_eq_true_eq] at hvalid
      simp only [List.map_cons, linFormGatesValidFrom, remapLinGate, LinFormGate.valid,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hf 0 (by simp) u (by omega), hf 0 (by simp) v (by omega)⟩, ?_⟩
      apply ih (idx + 1) (base + 1) hvalid.2
      intro k hk w hw
      have h1 := hf (k + 1) (by simp [hk]) w (by omega)
      omega

private theorem evalLinFormWiresFrom_append' {R : Type} [Ring R]
    (ws : List R) (gs₁ gs₂ : List (LinFormGate R)) :
    evalLinFormWiresFrom ws (gs₁ ++ gs₂) =
      evalLinFormWiresFrom (evalLinFormWiresFrom ws gs₁) gs₂ := by
  simp [evalLinFormWiresFrom, List.foldl_append]

private theorem evalLinFormWiresFrom_length' {R : Type} [Ring R]
    (ws : List R) (gs : List (LinFormGate R)) :
    (evalLinFormWiresFrom ws gs).length = ws.length + gs.length := by
  induction gs generalizing ws with
  | nil => simp [evalLinFormWiresFrom]
  | cons g gs ih =>
      rcases g with ⟨α, u, β, v⟩
      simp only [evalLinFormWiresFrom, List.foldl_cons, List.length_cons]
      change (evalLinFormWiresFrom _ gs).length = _
      rw [ih, List.length_append, List.length_singleton]; omega

private theorem evalLinFormWiresFrom_prefix' {R : Type} [Ring R]
    (ws : List R) (gs : List (LinFormGate R)) {w : Nat} (hw : w < ws.length) :
    (evalLinFormWiresFrom ws gs).getD w 0 = ws.getD w 0 := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
      rcases g with ⟨α, u, β, v⟩
      simp only [evalLinFormWiresFrom, List.foldl_cons]
      have hw' : w < (ws ++ [α * ws.getD u 0 + β * ws.getD v 0]).length := by
        rw [List.length_append]; omega
      change (evalLinFormWiresFrom _ gs).getD w 0 = _
      rw [ih _ hw', list_getD_append_left' ws _ 0 hw]

private theorem evalLinFormWiresFrom_sim_remap {R : Type} [Ring R]
    (off : Nat) (base : Nat) (wsA wsL : List R) (gs : List (LinFormGate R))
    (hlenL : wsL.length = base)
    (hlenA : wsA.length = off + base)
    (hmatch : ∀ w < base, wsA.getD (off + w) 0 = wsL.getD w 0)
    (hvalid : linFormGatesValidFrom base gs = true) :
    ∀ w < base + gs.length,
      (evalLinFormWiresFrom wsA (gs.map (remapLinGate (fun k => off + k)))).getD (off + w) 0 =
        (evalLinFormWiresFrom wsL gs).getD w 0 := by
  induction gs generalizing base wsA wsL with
  | nil =>
      intro w hw; exact hmatch w (by simpa using hw)
  | cons g gs ih =>
      rcases g with ⟨α, u, β, v⟩
      simp only [linFormGatesValidFrom, LinFormGate.valid, Bool.and_eq_true,
        decide_eq_true_eq] at hvalid
      simp only [List.map_cons, remapLinGate, evalLinFormWiresFrom, List.foldl_cons]
      set valA := α * wsA.getD (off + u) 0 + β * wsA.getD (off + v) 0
      set valL := α * wsL.getD u 0 + β * wsL.getD v 0
      have hval : valA = valL := by
        simp only [valA, valL, hmatch u hvalid.1.1, hmatch v hvalid.1.2]
      set wsA1 := wsA ++ [valA]
      set wsL1 := wsL ++ [valL]
      have hmatch1 : ∀ w < base + 1, wsA1.getD (off + w) 0 = wsL1.getD w 0 := fun w hw => by
        by_cases hlt : w < base
        · rw [show wsA1 = _ from rfl, show wsL1 = _ from rfl,
            list_getD_append_left' wsA _ 0 (by omega),
            list_getD_append_left' wsL _ 0 (by omega), hmatch w hlt]
        · have heq : w = base := by omega
          subst heq
          rw [show wsA1 = _ from rfl, show wsL1 = _ from rfl, ← hlenA, list_getD_snoc_self',
            ← hlenL, list_getD_snoc_self', hval]
      intro w hw
      have hw' : w < base + 1 + gs.length := by simp only [List.length_cons] at hw; omega
      exact ih (base + 1) wsA1 wsL1 (by simp [wsL1, hlenL]) (by simp [wsA1, hlenA]; omega)
        hmatch1 hvalid.2 w hw'

/-- Specification of `BilinMatMulCirc.fixLeft U`: well-formed linear circuit realizing
`toMatrix = leftMulMatrix U` whenever `C.ComputesMatMul`, with determinant weight product bounded
by `(2 * c) ^ (C.rightCirc.size + C.outCirc.size) * ∏ t, max 1 |L_t(U)|`. -/
theorem BilinMatMulCirc.fixLeft_spec {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : Nat} (C : BilinMatMulCirc R n)
    (hWF : C.WellFormed = true) (c : R) (hc : 1 ≤ c) (hb : C.AllSymBounded c)
    (hcomp : C.ComputesMatMul) (U : Matrix (Fin n) (Fin n) R) :
    let F := C.fixLeft U
    F.WellFormed = true ∧
    F.toMatrix = leftMulMatrix U ∧
    (F.gates.map LinFormGate.detWeight).prod ≤
      (2 * c) ^ (C.rightCirc.size + C.outCirc.size) *
        ∏ t : Fin C.numMul, max 1 |C.leftCirc.evalVec (matToVec U) t| := by
  simp only [BilinMatMulCirc.WellFormed, LinFormCirc.WellFormed, Bool.and_eq_true,
    List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies] at hWF
  rcases hWF with ⟨⟨⟨hLval, hLout⟩, ⟨hRval, hRout⟩⟩, ⟨hOval, hOout⟩⟩
  set N := n * n
  set sR := C.rightCirc.size
  set M := C.numMul
  set lam := C.leftCirc.evalVec (matToVec U)
  set gsScale := (List.finRange M).map fun t =>
    LinFormGate.lin (lam t) (C.rightCirc.outputs t) 0 (C.rightCirc.outputs t)
  set gsOut := C.outCirc.gates.map (remapLinGate fun w => N + sR + w)
  have hWF_F : (C.fixLeft U).WellFormed = true := by
    simp only [BilinMatMulCirc.fixLeft, LinFormCirc.WellFormed, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, true_implies]
    refine ⟨?_, ?_⟩
    · rw [linFormGatesValidFrom_append, linFormGatesValidFrom_append]
      simp only [List.length_append, List.length_map, List.length_finRange, Bool.and_eq_true]
      refine ⟨⟨hRval, ?_⟩, ?_⟩
      · have hsc : ∀ (off : Nat) (xs : List (Fin M)),
            N + sR ≤ off →
            linFormGatesValidFrom off (xs.map fun t =>
              LinFormGate.lin (lam t) (C.rightCirc.outputs t) 0 (C.rightCirc.outputs t)) = true := by
          intro off xs hoff
          induction xs generalizing off with
          | nil => rfl
          | cons t xs ih =>
              simp only [List.map_cons, linFormGatesValidFrom, LinFormGate.valid, Bool.and_eq_true,
                decide_eq_true_eq]
              have ht : C.rightCirc.outputs t < N + sR := hRout t
              refine ⟨⟨by omega, by omega⟩, ih (off + 1) (by omega)⟩
        exact hsc _ (List.finRange M) (by change N + C.rightCirc.gates.length ≤ _; omega)
      · exact linFormGatesValidFrom_map (fun w => N + sR + w)
          (N + (C.rightCirc.gates.length + M)) M C.outCirc.gates hOval fun k _ w hw => by
            simp only [sR, LinFormCirc.size]; omega
    · intro p
      apply decide_eq_true
      simp only [List.length_append, List.length_map, List.length_finRange]
      have hp := hOout p
      change n * n + C.rightCirc.gates.length + C.outCirc.outputs p <
        n * n + (C.rightCirc.gates.length + C.numMul + C.outCirc.gates.length)
      omega
  have heval_F : ∀ Y : Matrix (Fin n) (Fin n) R,
      (C.fixLeft U).evalVec (matToVec Y) = matToVec (U * Y) := by
    intro Y
    set ws0 := initWireVals (matToVec Y)
    set ws1 := evalLinFormWiresFrom ws0 C.rightCirc.gates
    set ws2 := evalLinFormWiresFrom ws1 gsScale
    set ws3 := evalLinFormWiresFrom ws2 gsOut
    have hws0_len : ws0.length = N := by simp [ws0, initWireVals, N]
    have hws1_len : ws1.length = N + sR := by
      simp [ws1, evalLinFormWiresFrom_length', hws0_len, sR, LinFormCirc.size]
    have hws2_len : ws2.length = N + sR + M := by
      simp [ws2, evalLinFormWiresFrom_length', hws1_len, gsScale]
    have hsc_eval : ∀ (wcur : List R) (xs : List (Fin M)),
        (∀ t : Fin M, C.rightCirc.outputs t < wcur.length ∧
          wcur.getD (C.rightCirc.outputs t) 0 = C.rightCirc.evalVec (matToVec Y) t) →
        ∀ (idx : Nat) (hidx : idx < xs.length),
          (evalLinFormWiresFrom wcur (xs.map fun t =>
            LinFormGate.lin (lam t) (C.rightCirc.outputs t) 0 (C.rightCirc.outputs t))).getD
              (wcur.length + idx) 0 =
            lam (xs[idx]'hidx) * C.rightCirc.evalVec (matToVec Y) (xs[idx]'hidx) := by
      intro wcur xs hwcur idx hidx
      induction xs generalizing wcur idx with
      | nil => simp at hidx
      | cons t xs ih =>
          simp only [List.map_cons, evalLinFormWiresFrom, List.foldl_cons]
          set w1 := wcur ++ [lam t * wcur.getD (C.rightCirc.outputs t) 0 +
            0 * wcur.getD (C.rightCirc.outputs t) 0]
          cases idx with
          | zero =>
              simp only [Nat.add_zero, List.getElem_cons_zero]
              change (evalLinFormWiresFrom w1 _).getD wcur.length 0 = _
              rw [evalLinFormWiresFrom_prefix' w1 _ (by simp [w1])]
              simp only [w1, list_getD_snoc_self', zero_mul, add_zero, (hwcur t).2]
          | succ idx =>
              have hidx' : idx < xs.length := Nat.lt_of_succ_lt_succ hidx
              have hw1_len : w1.length = wcur.length + 1 := by simp [w1]
              have hw1_inv : ∀ t' : Fin M, C.rightCirc.outputs t' < w1.length ∧
                  w1.getD (C.rightCirc.outputs t') 0 = C.rightCirc.evalVec (matToVec Y) t' := fun t' => by
                have h' := hwcur t'
                refine ⟨by omega, ?_⟩
                rw [show w1 = wcur ++ _ from rfl, list_getD_append_left' wcur _ 0 h'.1, h'.2]
              have hrec := ih w1 hw1_inv idx hidx'
              rw [hw1_len, Nat.add_assoc, Nat.add_comm 1 idx] at hrec
              exact hrec
    let prodVec : Fin M → R := fun t => lam t * C.rightCirc.evalVec (matToVec Y) t
    have hsimO : ∀ w < M + C.outCirc.gates.length,
        ws3.getD (N + sR + w) 0 =
          (evalLinFormWiresFrom (initWireVals prodVec) C.outCirc.gates).getD w 0 := by
      apply evalLinFormWiresFrom_sim_remap (N + sR) M ws2 (initWireVals prodVec) C.outCirc.gates
      · simp [initWireVals]
      · exact hws2_len
      · intro w hw
        have h := hsc_eval ws1 (List.finRange M)
          (fun t => ⟨by rw [hws1_len]; exact hRout t, rfl⟩) w (by simp [hw])
        simp only [hws1_len, List.getElem_finRange] at h
        change ws2.getD (N + sR + w) 0 = _
        rw [h]
        simp [initWireVals, prodVec, List.getD_eq_getElem?_getD, List.getElem_finRange, hw]
      · exact hOval
    have hce := congrArg matToVec (hcomp U Y)
    rw [← hce]
    ext p
    simp only [BilinMatMulCirc.fixLeft, LinFormCirc.evalVec, BilinMatMulCirc.eval, matToVec_vecToMat]
    rw [evalLinFormWiresFrom_append', evalLinFormWiresFrom_append']
    exact hsimO (C.outCirc.outputs p) (hOout p)
  have hmat_F : (C.fixLeft U).toMatrix = leftMulMatrix U := by
    ext p q
    let e : Fin N → R := fun t => if t = q then 1 else 0
    have h1 := congrArg (fun v : Fin N → R => v p) (heval_F (vecToMat e))
    rw [matToVec_vecToMat, LinFormCirc.evalVec_eq_mulVec _ hWF_F,
      ← leftMulMatrix_mulVec U (vecToMat e), matToVec_vecToMat] at h1
    simpa [Matrix.mulVec, dotProduct, e] using h1
  have hwt_F : ((C.fixLeft U).gates.map LinFormGate.detWeight).prod ≤
      (2 * c) ^ (C.rightCirc.size + C.outCirc.size) *
        ∏ t : Fin M, max 1 |lam t| := by
    have h2c : (0 : R) ≤ 2 * c := by linarith
    have hsym_prod : ∀ gs : List (LinFormGate R),
        (∀ g ∈ gs, g.SymBounded c) →
        (gs.map LinFormGate.detWeight).prod ≤ (2 * c) ^ gs.length := by
      intro gs
      induction gs with
      | nil => intro _; simp
      | cons g gs ih =>
          intro hgs
          have hg := hgs g List.mem_cons_self
          have htail := ih fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')
          have hw_le : g.detWeight ≤ 2 * c := by
            rcases g with ⟨α, u, β, v⟩
            exact max_le (by linarith) (by linarith [hg.1, hg.2])
          have htail_nonneg : 0 ≤ (gs.map LinFormGate.detWeight).prod :=
            List.prod_nonneg fun w hw => by
              simp only [List.mem_map] at hw
              obtain ⟨g', _, rfl⟩ := hw
              rcases g' with ⟨α, u, β, v⟩
              exact le_trans zero_le_one (le_max_left 1 _)
          simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
          exact mul_le_mul hw_le htail htail_nonneg h2c
    have hR_prod : (C.rightCirc.gates.map LinFormGate.detWeight).prod ≤
        (2 * c) ^ C.rightCirc.size := hsym_prod C.rightCirc.gates hb.2.1
    have hO_prod : (gsOut.map LinFormGate.detWeight).prod ≤ (2 * c) ^ C.outCirc.size := by
      have hmap_eq : gsOut.map LinFormGate.detWeight = C.outCirc.gates.map LinFormGate.detWeight := by
        simp only [gsOut, List.map_map]
        refine List.map_congr_left fun g _ => ?_
        rcases g with ⟨α, u, β, v⟩; rfl
      rw [hmap_eq]
      exact hsym_prod C.outCirc.gates hb.2.2
    have hS_prod : (gsScale.map LinFormGate.detWeight).prod =
        ∏ t : Fin M, max 1 |lam t| := by
      simp only [gsScale, List.map_map]
      have hfun : (LinFormGate.detWeight ∘ fun t : Fin M =>
          LinFormGate.lin (lam t) (C.rightCirc.outputs t) 0 (C.rightCirc.outputs t)) =
          fun t : Fin M => max 1 |lam t| := by
        funext t
        simp [Function.comp, LinFormGate.detWeight]
      rw [hfun, ← Fin.prod_univ_def]
    have hS_nonneg : 0 ≤ ∏ t : Fin M, max (1 : R) |lam t| :=
      Finset.prod_nonneg fun t _ => le_trans zero_le_one (le_max_left 1 _)
    have hR_nonneg : 0 ≤ (C.rightCirc.gates.map LinFormGate.detWeight).prod :=
      List.prod_nonneg fun w hw => by
        simp only [List.mem_map] at hw; obtain ⟨g', _, rfl⟩ := hw
        rcases g' with ⟨α, u, β, v⟩; exact le_trans zero_le_one (le_max_left 1 _)
    have hO_nonneg : 0 ≤ (gsOut.map LinFormGate.detWeight).prod :=
      List.prod_nonneg fun w hw => by
        simp only [List.mem_map] at hw; obtain ⟨g', _, rfl⟩ := hw
        rcases g' with ⟨α, u, β, v⟩; exact le_trans zero_le_one (le_max_left 1 _)
    simp only [BilinMatMulCirc.fixLeft, List.map_append, List.prod_append]
    change (C.rightCirc.gates.map LinFormGate.detWeight).prod *
        (gsScale.map LinFormGate.detWeight).prod * (gsOut.map LinFormGate.detWeight).prod ≤ _
    rw [hS_prod, pow_add]
    calc (C.rightCirc.gates.map LinFormGate.detWeight).prod *
          (∏ t : Fin M, max 1 |lam t|) * (gsOut.map LinFormGate.detWeight).prod
        = ((C.rightCirc.gates.map LinFormGate.detWeight).prod *
            (gsOut.map LinFormGate.detWeight).prod) * (∏ t : Fin M, max 1 |lam t|) := by ring
      _ ≤ ((2 * c) ^ C.rightCirc.size * (2 * c) ^ C.outCirc.size) *
            (∏ t : Fin M, max 1 |lam t|) := by
          apply mul_le_mul_of_nonneg_right _ hS_nonneg
          exact mul_le_mul hR_prod hO_prod hO_nonneg (pow_nonneg h2c _)
  exact ⟨hWF_F, hmat_F, hwt_F⟩

/-- **Specialization Minor Potential Bound (`morgenstern_fixLeft_minor_bound`):**
For any `m × m` submatrix `U.submatrix R C` of `U` and any well-formed `c`-bounded (`1 ≤ c`)
bilinear circuit `B` computing `X * Y`:
`|(U.submatrix R C).det| ^ n ≤ (2 * c) ^ (B.rightCirc.size + B.outCirc.size) * ∏ t, max 1 |L_t(U)|`. -/
theorem morgenstern_fixLeft_minor_bound {S : Type} [CommRing S] [LinearOrder S]
    [IsStrictOrderedRing S] {n m : Nat} (B : BilinMatMulCirc S n)
    (hWF : B.WellFormed = true) (c : S) (hc : 1 ≤ c) (hb : B.AllSymBounded c)
    (hcomp : B.ComputesMatMul) (U : Matrix (Fin n) (Fin n) S)
    (R C : Fin m ↪ Fin n) :
    |(U.submatrix R C).det| ^ n ≤
      (2 * c) ^ (B.rightCirc.size + B.outCirc.size) *
        ∏ t : Fin B.numMul, max 1 |B.leftCirc.evalVec (matToVec U) t| := by
  have hsp := B.fixLeft_spec hWF c hc hb hcomp U
  dsimp only at hsp
  have hmin := morgenstern_minor_potential (B.fixLeft U) hsp.1 (kronSliceEmb R) (kronSliceEmb C)
  rw [hsp.2.1, leftMulMatrix_submatrix_det, abs_pow] at hmin
  exact hmin.trans hsp.2.2

/-- **Bilinear Multiplication Rank Lower Bound (`bilinear_rank_ge_sq`):**
Every well-formed bilinear circuit `B : BilinMatMulCirc ℝ n` computing `n × n` matrix
multiplication uses at least `n * n` multiplication gates (`n * n ≤ B.numMul`). -/
theorem bilinear_rank_ge_sq {n : Nat} (B : BilinMatMulCirc ℝ n)
    (hWF : B.WellFormed = true) (hcomp : B.ComputesMatMul) :
    n * n ≤ B.numMul := by
  simp only [BilinMatMulCirc.WellFormed, Bool.and_eq_true] at hWF
  rcases hWF with ⟨⟨hLWF, hRWF⟩, hOWF⟩
  let lam : Fin B.numMul → ℝ := B.leftCirc.evalVec (matToVec (1 : Matrix (Fin n) (Fin n) ℝ))
  let f : (Fin (n * n) → ℝ) →ₗ[ℝ] (Fin B.numMul → ℝ) :=
    Matrix.toLin' (Matrix.diagonal lam * B.rightCirc.toMatrix)
  have hinj : Function.Injective f := by
    intro v₁ v₂ hfv
    have hstep : ∀ v : Fin (n * n) → ℝ,
        B.outCirc.toMatrix *ᵥ (f v) = v := fun v => by
      have hce := congrArg matToVec (hcomp 1 (vecToMat v))
      simp only [Matrix.one_mul, matToVec_vecToMat] at hce
      have h1 : B.outCirc.toMatrix *ᵥ (f v) = matToVec (B.eval 1 (vecToMat v)) := by
        simp only [BilinMatMulCirc.eval, matToVec_vecToMat,
          LinFormCirc.evalVec_eq_mulVec _ hOWF, LinFormCirc.evalVec_eq_mulVec _ hRWF]
        congr 1
        ext t
        simp [f, Matrix.toLin'_apply, Matrix.mulVec_diagonal, lam]
      exact h1.trans hce
    rw [← hstep v₁, hfv, hstep v₂]
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fin_fun] using hfin

end PNP.Raz03BoundedCoeffArithCircuitCore

