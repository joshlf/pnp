/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import PNP.LocalCommNCFormulaIPSCore

/-!
# Arkhipov / PRSS23 Non-Planar `LCS` Games, Mermin–Peres `M_4(ℤ)`, & Non-Local Commutator LB

This module formalizes the topological characterization of Linear Constraint System (`LCS`)
nonlocal games over non-planar graphs (`K_{3,3}`, `K_5`, and arbitrary discrete 2D tori `T_{R,C}`
for `R, C ≥ 3`) due to Arkhipov (2012) and Paddock–Russo–Silverthorne–Slofstra (*Algebr. Comb.*
2023, `arXiv:2205.04645`), proving an infinite quantum-vs-local proof-size separation and showing
that **non-local commutators `[X_e, X_{e'}]` are indispensable** for `LocalComm-NCFormula-IPS` on
non-planar multiplicative Tseitin instances over every field of characteristic `≠ 2`, contrasted
directly against `O(n)` additive `𝔽₂` `GF(2)` RREF and global-commutator `NCFormula-IPS`:

1. **LCS Nonlocal Games & Integer `{0, ±1}` Operator Solutions (`Section 1`):**
   - Defines `EvenEdgeIncidence G` (every edge appears an even number of times across vertex
     incidences) and proves `no_classical_solution_of_even_edge_odd_charge` (`¬ TseitinAddSat G b`)
     alongside an `O(m)` additive `𝔽₂` / `GF(2)` RREF parity-sum dual refutation
     (`F2RREFRefutation`, `f2_rref_linear_refutation`).
   - Defines `IntOperatorSolution d G b`: symmetric involutory `{0, ±1}` matrices in `M_d(ℤ)`
     satisfying local co-occurrence commutation and all vertex multiplicative parity constraints.
   - Proves universal field lifting (`IntOperatorSolution.toLocalOperatorSolution`) and
     unconditional `LocalComm-NCFormula-IPS` impossibility (`localCommNCIPS_empty_of_intOpSol`):
     any `IntOperatorSolution d G b` (`d ≥ 1`) implies `IsEmpty (LocalCommNCIPSProof F G b)` over
     **every** field `F` (including `ℚ`, `ℝ`, and all fields of `char ≠ 2`).

2. **Mermin–Peres `M_4(ℤ)` `{0, ±1}` Pseudotelepathy on `K_{3,3}` (`Section 2`):**
   - Constructs `k33Graph : ConstraintGraph 9 6`, `k33Charge`, and the 9 explicit real symmetric
     `{0, ±1}` matrices `merminPeresMat : Fin 9 → Matrix (Fin 4) (Fin 4) Int`, verified by
     `decide` (`merminPeresOpSolution : IntOperatorSolution 4 k33Graph k33Charge`).
   - Proves the exact classical winning ceiling `≤ 8/9` (`mermin_peres_classical_le_eight_ninths`),
     non-local anticommutation (`M_0 * M_4 = -(M_4 * M_0)` and `M_0 * M_4 ≠ M_4 * M_0`), and
     unconditional `IsEmpty (LocalCommNCIPSProof F k33Graph k33Charge)` over every field `F`.

3. **Arkhipov `K_5` Pentagram (`M_8(ℤ)`), Graph-Minor Lifting, & All Discrete 2D Tori (`Section 3`):**
   - Constructs the 10-edge complete graph `k5Graph : ConstraintGraph 10 5` and an explicit
     3-qubit real `{I, X, Z}` operator solution `k5OpSolution : IntOperatorSolution 8 k5Graph k5Charge`
     via Kronecker product algebra (`kron3_mul`), proving `IsEmpty (LocalCommNCIPSProof F k5Graph k5Charge)`.
   - Proves all three **Arkhipov / PRSS23 (`arXiv:2205.04645`) graph-minor lifting lemmas**:
     edge insertion (`liftInsertEdge`), edge subdivision (`liftSubdivide`), and vertex splitting
     (`liftSplitVertex`, inverse of edge contraction), preserving `IntOperatorSolution d`.
   - Constructs `torusGraph r c` for every `(r + 3) × (c + 3)` discrete 2D torus and proves
     `torusOpSolution r c : IntOperatorSolution 4 (torusGraph r c) (torusOddCharge r c)`, yielding
     `torus_localComm_impossible` for every `R ≥ 3, C ≥ 3` and every field `F`.

4. **Indispensability of Non-Local Commutators vs Global `NCFormula-IPS` & `𝔽₂` RREF (`Section 4`):**
   - Defines `GlobalCommNCIPSProof F G b` (allowing unrestricted commutators `[X_i, X_j]`) and
     proves `globalCommNCIPS_of_even_edge_incidence`: every `EvenEdgeIncidence` graph `G` with
     `totalCharge b = true` (including `k33Graph`, `k5Graph`, and `torusGraph r c`) admits an
     explicit polynomial-size `GlobalCommNCIPSProof F G b` over every field `F` with `(2 : F) ≠ 0`,
     while `LocalCommNCIPSProof F G b` is **empty** (`nonlocal_commutators_indispensable_capstone`).

## Prior art and references

- Paddock, Russo, Silverthorne, and Slofstra (2023), *Arkhipov's theorem, graph minors, and linear
  system nonlocal games*, Algebraic Combinatorics 6(4):1041–1079 (`arXiv:2205.04645`).
- Adam Bene Watts, J. William Helton, and Igor Klep (2023), *Noncommutative Nullstellensätze and
  perfect games*, Ann. Henri Poincaré 24:2183–2239 (`arXiv:2111.14928`).
- Alex Arkhipov (2012), *Extending and characterizing quantum magic games*.
- Complementary Lean 4 nonlocal-game definitions in `cslib-community/cslib-frontier`
  (`MIPStar/Defs.lean`), credited for its nonlocal-game strategy interface.
-/

namespace PNP.ArkhipovMerminPeresNonPlanarLB

open scoped BigOperators Matrix
open PNP.NonCommutativeFormulaAndABP
open PNP.NonCommutativeFormulaIPSAndEFSim
open PNP.LocalCommNCFormulaIPSCore

/-! ## Section 1: `EvenEdgeIncidence`, `GF(2)` RREF, & Integer `{0, ±1}` Operator Solutions -/

/-- Total incidence multiplicity of edge `e` across all vertex constraint lists of `G`. -/
def edgeMultiplicity {n m : Nat} (G : ConstraintGraph n m) (e : Fin n) : Nat :=
  ((List.finRange m).map fun v => (G.inc v).count e).sum

/-- Graph parity condition: every edge appears an even number of times across all vertex lists
(in particular, every simple graph has `edgeMultiplicity G e = 2`, hence even). -/
def EvenEdgeIncidence {n m : Nat} (G : ConstraintGraph n m) : Prop :=
  ∀ e : Fin n, edgeMultiplicity G e % 2 = 0

/-- Parity sum of `xorBools` across a list of Boolean lists equals `xorBools` of their flattening. -/
lemma xorBools_flatMap {α : Type*} (xs : List α) (f : α → List Bool) :
    xorBools (xs.flatMap f) = xorBools (xs.map fun a => xorBools (f a)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [List.flatMap_cons, xorBools, ih]

/-- Parity of `xorBools (es.map x)` equals the parity of the count of `e ∈ es` with `x e = true`,
expressed via per-edge occurrences. -/
private lemma xorBools_map_eq_count_true {n : Nat} (x : Fin n → Bool) (es : List (Fin n)) :
    xorBools (es.map x) = decide ((es.countP x) % 2 = 1) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, xorBools, ih, List.countP_cons]
    cases hx : x e
    · simp
    · simp only [↓reduceIte]
      have hmod := Nat.mod_two_eq_zero_or_one (rest.countP x)
      rcases hmod with h0 | h1
      · simp [Nat.add_mod, h0]
      · simp [Nat.add_mod, h1]

/-- Counting elements of `es` satisfying `x` equals summing `es.count e` over `e` with `x e = true`. -/
private lemma countP_eq_sum_count {n : Nat} (x : Fin n → Bool) (es : List (Fin n)) :
    es.countP x = ∑ e : Fin n, if x e then es.count e else 0 := by
  induction es with
  | nil => simp
  | cons a rest ih =>
    simp only [List.countP_cons, ih, List.count_cons]
    have hsplit : (∑ e : Fin n, if x e then rest.count e + (if a == e then 1 else 0) else 0) =
        (∑ e : Fin n, if x e then rest.count e else 0) +
        (∑ e : Fin n, if x e then (if a == e then 1 else 0) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> omega
    rw [hsplit]
    have hsingle : (∑ e : Fin n, if x e then (if a == e then 1 else 0) else 0) =
        if x a then 1 else 0 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro e _ hne
        have hbeq : (a == e) = false := beq_false_of_ne (Ne.symm hne)
        simp [hbeq]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hsingle]

/-- In any `EvenEdgeIncidence` graph, the flattened incidence list has even total `x`-parity for
every assignment `x : Fin n → Bool`. -/
theorem evenEdgeIncidence_flat_xor_false {n m : Nat} {G : ConstraintGraph n m}
    (heven : EvenEdgeIncidence G) (x : Fin n → Bool) :
    xorBools ((List.finRange m).map fun v => xorBools ((G.inc v).map x)) = false := by
  have hflat : xorBools ((List.finRange m).map fun v => xorBools ((G.inc v).map x)) =
      xorBools (((List.finRange m).flatMap G.inc).map x) := by
    rw [List.map_flatMap, xorBools_flatMap]
  rw [hflat, xorBools_map_eq_count_true, countP_eq_sum_count]
  have hcount : ∀ e : Fin n, ((List.finRange m).flatMap G.inc).count e = edgeMultiplicity G e := by
    intro e
    unfold edgeMultiplicity
    have haux : ∀ vs : List (Fin m), (vs.flatMap G.inc).count e =
        (vs.map fun v => (G.inc v).count e).sum := by
      intro vs; induction vs with
      | nil => simp
      | cons v rest ih => simp [List.flatMap_cons, List.count_append, ih]
    exact haux (List.finRange m)
  have hev_sum : (∑ e : Fin n, if x e then ((List.finRange m).flatMap G.inc).count e else 0) % 2 = 0 := by
    have hall : ∀ e : Fin n, (if x e then ((List.finRange m).flatMap G.inc).count e else 0) % 2 = 0 := by
      intro e
      rw [hcount e]
      split_ifs
      · exact heven e
      · rfl
    have hmod : ∀ s : Finset (Fin n),
        (∑ e ∈ s, if x e then ((List.finRange m).flatMap G.inc).count e else 0) % 2 = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Nat.add_mod, hall a, ih]
    exact hmod Finset.univ
  simp [hev_sum]

/-- **Classical Unsatisfiability of Odd-Charge `EvenEdgeIncidence` Graphs
(`no_classical_solution_of_even_edge_odd_charge`):**
no classical Boolean assignment satisfies `TseitinAddSat G b` when every edge has even multiplicity
and `totalCharge b = true`. -/
theorem no_classical_solution_of_even_edge_odd_charge {n m : Nat} {G : ConstraintGraph n m}
    {b : Fin m → Bool} (heven : EvenEdgeIncidence G) (hodd : totalCharge b = true) :
    ¬ TseitinAddSat G b := by
  rintro ⟨x, hx⟩
  have h0 := evenEdgeIncidence_flat_xor_false heven x
  have hmap : ((List.finRange m).map fun v => xorBools ((G.inc v).map x)) =
      (List.finRange m).map b := List.map_congr_left fun v _ => hx v
  rw [hmap] at h0
  change totalCharge b = false at h0
  rw [hodd] at h0
  cases h0

/-- **Linear-Size `O(m)` Additive `𝔽₂` / `GF(2)` RREF Dual Certificate (`F2RREFRefutation G b`):**
an explicit subset `dualMask : List (Fin m)` of rows whose `𝔽₂` linear combination cancels every
edge variable modulo `2` while summing the RHS charges to `1 (mod 2)`. -/
structure F2RREFRefutation {n m : Nat} (G : ConstraintGraph n m) (b : Fin m → Bool) where
  -- Row subset summed in `GF(2)` Gaussian elimination (`RREF`).
  rows : List (Fin m)
  -- Every edge variable cancels mod `2` across `rows`.
  lhs_zero : ∀ e : Fin n, (rows.map fun v => (G.inc v).count e).sum % 2 = 0
  -- The RHS parity sum across `rows` equals `true` (`1 mod 2`).
  rhs_one : xorBools (rows.map b) = true

/-- Linear-size `O(m)` `GF(2)` RREF refutation size: number of summed rows `rows.length`. -/
def F2RREFRefutation.size {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (π : F2RREFRefutation G b) : Nat :=
  π.rows.length

/-- Unconditional soundness of `F2RREFRefutation`. -/
theorem f2RREF_sound {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (π : F2RREFRefutation G b) : ¬ TseitinAddSat G b := by
  rintro ⟨x, hx⟩
  have hflat : xorBools (π.rows.map fun v => xorBools ((G.inc v).map x)) =
      xorBools ((π.rows.flatMap G.inc).map x) := by
    rw [List.map_flatMap, xorBools_flatMap]
  have hmap : (π.rows.map fun v => xorBools ((G.inc v).map x)) = π.rows.map b :=
    List.map_congr_left fun v _ => hx v
  rw [hmap, π.rhs_one, xorBools_map_eq_count_true, countP_eq_sum_count] at hflat
  have hcount : ∀ e : Fin n, (π.rows.flatMap G.inc).count e =
      (π.rows.map fun v => (G.inc v).count e).sum := by
    intro e
    induction π.rows with
    | nil => simp
    | cons v rest ih => simp [List.flatMap_cons, List.count_append, ih]
  have hev : (∑ e : Fin n, if x e then (π.rows.flatMap G.inc).count e else 0) % 2 = 0 := by
    have hall : ∀ e : Fin n, (if x e then (π.rows.flatMap G.inc).count e else 0) % 2 = 0 := by
      intro e; rw [hcount e]; split_ifs
      · exact π.lhs_zero e
      · rfl
    have hmod : ∀ s : Finset (Fin n),
        (∑ e ∈ s, if x e then (π.rows.flatMap G.inc).count e else 0) % 2 = 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Nat.add_mod, hall a, ih]
    exact hmod Finset.univ
  simp [hev] at hflat

/-- **Exact `O(m)` `GF(2)` RREF Refutation on Every Odd-Charge Graph (`f2_rref_linear_refutation`):**
works identically on BOTH planar grids AND non-planar `K_{3,3}`, `K_5`, and tori `T_{R,C}`! -/
def f2_rref_linear_refutation {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (heven : EvenEdgeIncidence G) (hodd : totalCharge b = true) :
    F2RREFRefutation G b where
  rows := List.finRange m
  lhs_zero := heven
  rhs_one := hodd

/-- Size of `f2_rref_linear_refutation` is exactly `m`. -/
lemma size_f2_rref_linear_refutation {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (heven : EvenEdgeIncidence G) (hodd : totalCharge b = true) :
    (f2_rref_linear_refutation heven hodd).size = m := by
  simp [f2_rref_linear_refutation, F2RREFRefutation.size]

/-- **Integer `{0, ±1}` Symmetric Involutory Operator Solution (`IntOperatorSolution d G b`):**
a `d × d` matrix assignment over `ℤ` with entries in `{0, 1, -1}` satisfying symmetry,
involutory squares, local co-occurrence commutation, and all vertex multiplicative constraints. -/
structure IntOperatorSolution (d : Nat) {n m : Nat}
    (G : ConstraintGraph n m) (b : Fin m → Bool) where
  -- Integer `{0, ±1}` matrix assigned to each edge `e : Fin n`.
  op : Fin n → Matrix (Fin d) (Fin d) Int
  -- Every matrix entry lies in `{0, 1, -1}`.
  entries_pm1 : ∀ e i j, op e i j = 0 ∨ op e i j = 1 ∨ op e i j = -1
  -- Every observable matrix is real symmetric (`op e ᵀ = op e`).
  symm : ∀ e, (op e)ᵀ = op e
  -- Every observable is involutory (`op e ^ 2 = I_d`).
  involution : ∀ e, op e * op e = 1
  -- Locally co-occurring edge observables commute.
  local_comm : ∀ i j, G.coOccur i j → op i * op j = op j * op i
  -- Every vertex product equals `chargeSign Int (b v) • I_d`.
  vertex_eq : ∀ v, ((G.inc v).map op).prod = chargeSign Int (b v) • (1 : Matrix (Fin d) (Fin d) Int)

/-- Entrywise ring-homomorphism cast of integer matrices to `Matrix (Fin d) (Fin d) F`. -/
def matIntCast (F : Type*) [CommRing F] {d : Nat} (M : Matrix (Fin d) (Fin d) Int) :
    Matrix (Fin d) (Fin d) F :=
  M.map (Int.castRingHom F)

/-- `matIntCast` preserves matrix identity `1`. -/
lemma matIntCast_one (F : Type*) [CommRing F] {d : Nat} :
    matIntCast F (1 : Matrix (Fin d) (Fin d) Int) = 1 := by
  ext i j
  unfold matIntCast
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- `matIntCast` preserves matrix multiplication. -/
lemma matIntCast_mul (F : Type*) [CommRing F] {d : Nat}
    (A B : Matrix (Fin d) (Fin d) Int) :
    matIntCast F (A * B) = matIntCast F A * matIntCast F B := by
  ext i j
  simp [matIntCast, Matrix.mul_apply]

/-- `matIntCast` preserves list products of matrices. -/
lemma matIntCast_listProd (F : Type*) [CommRing F] {d : Nat}
    (Ms : List (Matrix (Fin d) (Fin d) Int)) :
    matIntCast F Ms.prod = (Ms.map (matIntCast F)).prod := by
  induction Ms with
  | nil => exact matIntCast_one F
  | cons M rest ih => rw [List.prod_cons, List.map_cons, List.prod_cons, matIntCast_mul, ih]

/-- `matIntCast` maps `chargeSign Int b • 1` to `algebraMap F (Matrix ...) (chargeSign F b)`. -/
lemma matIntCast_chargeSign_one (F : Type*) [CommRing F] {d : Nat} (b : Bool) :
    matIntCast F (chargeSign Int b • (1 : Matrix (Fin d) (Fin d) Int)) =
      algebraMap F (Matrix (Fin d) (Fin d) F) (chargeSign F b) := by
  ext i j
  unfold matIntCast
  rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    simp only [↓reduceIte]
    cases b <;> simp [chargeSign]
  · rw [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, map_zero]
    simp only [h, ↓reduceIte]

/-- Lift any `IntOperatorSolution d G b` to a `LocalOperatorSolution F (Matrix (Fin d) (Fin d) F) G b`
over EVERY commutative ring / field `F`. -/
def IntOperatorSolution.toLocalOperatorSolution (F : Type*) [CommRing F] {d n m : Nat}
    {G : ConstraintGraph n m} {b : Fin m → Bool} (S : IntOperatorSolution d G b) :
    LocalOperatorSolution F (Matrix (Fin d) (Fin d) F) G b where
  op := fun e => matIntCast F (S.op e)
  involution := fun e => by rw [← matIntCast_mul, S.involution e, matIntCast_one]
  local_comm := fun i j h => by rw [← matIntCast_mul, S.local_comm i j h, matIntCast_mul]
  vertex_eq := fun v => by
    have hmap : (G.inc v).map (fun e => matIntCast F (S.op e)) =
        ((G.inc v).map S.op).map (matIntCast F) := by rw [List.map_map]; rfl
    rw [hmap, ← matIntCast_listProd, S.vertex_eq v, matIntCast_chargeSign_one]

/-- `Matrix (Fin d) (Fin d) F` is nontrivial whenever `0 < d` and `F` is a field. -/
lemma matrix_nontrivial_of_pos (F : Type*) [Field F] {d : Nat} (hd : 0 < d) :
    Nontrivial (Matrix (Fin d) (Fin d) F) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h00 := congrFun (congrFun h ⟨0, hd⟩) ⟨0, hd⟩
  simp at h00

/-- **Unconditional `LocalComm-NCFormula-IPS` Impossibility from Integer Operator Solutions
(`localCommNCIPS_empty_of_intOpSol`):**
if `TseitinMul(G, b)` admits an `IntOperatorSolution d G b` (`0 < d`), then NO
`LocalCommNCIPSProof F G b` of ANY size exists over ANY field `F`. -/
theorem localCommNCIPS_empty_of_intOpSol (F : Type*) [Field F] {d n m : Nat} (hd : 0 < d)
    {G : ConstraintGraph n m} {b : Fin m → Bool} (S : IntOperatorSolution d G b) :
    IsEmpty (LocalCommNCIPSProof F G b) := by
  have : Nontrivial (Matrix (Fin d) (Fin d) F) := matrix_nontrivial_of_pos F hd
  exact localCommNCIPS_operator_sound (S.toLocalOperatorSolution F)

/-! ## Section 2: Mermin–Peres `M_4(ℤ)` `{0, ±1}` Quantum Pseudotelepathy on `K_{3,3}` -/

/-- The complete bipartite graph `K_{3,3}` (`9` edges, `6` vertices: rows `0,1,2` and cols `3,4,5`),
underlying the Mermin–Peres magic square game. -/
def k33Graph : ConstraintGraph 9 6 where
  inc v := match v.val with
    | 0 => [0, 1, 2]
    | 1 => [3, 4, 5]
    | 2 => [6, 7, 8]
    | 3 => [0, 3, 6]
    | 4 => [1, 4, 7]
    | _ => [2, 5, 8]

/-- Mermin–Peres odd parity charge on `K_{3,3}`: rows `0,1,2` and cols `0,1` have even parity
(`+1`), col `2` (vertex `5`) has odd parity (`-1`). -/
def k33Charge : Fin 6 → Bool := fun v => decide (v.val = 5)

/-- `K_{3,3}` has even edge incidence (every edge belongs to exactly 1 row and 1 column). -/
theorem k33Graph_evenEdgeIncidence : EvenEdgeIncidence k33Graph := by
  intro e; fin_cases e <;> decide

/-- `k33Charge` has odd total charge `true`. -/
theorem totalCharge_k33Charge : totalCharge k33Charge = true := by decide

/-- `2 × 2` integer identity matrix `I₂`. -/
def pauliI2 : Matrix (Fin 2) (Fin 2) Int :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 | 1, 1 => 1
    | _, _ => 0

/-- `2 × 2` integer Pauli-`X` matrix `X₂`. -/
def pauliX2 : Matrix (Fin 2) (Fin 2) Int :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 1 | 1, 0 => 1
    | _, _ => 0

/-- `2 × 2` integer Pauli-`Z` matrix `Z₂`. -/
def pauliZ2 : Matrix (Fin 2) (Fin 2) Int :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => -1
    | _, _ => 0

/-- `2 × 2` integer product `X₂ * Z₂ = [[0, -1], [1, 0]]` (`-i Y₂`). -/
def pauliXZ2 : Matrix (Fin 2) (Fin 2) Int :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 1 => -1
    | 1, 0 => 1
    | _, _ => 0

/-- Explicit `4 × 4` Kronecker product of two `2 × 2` integer matrices. -/
def kron22 (A B : Matrix (Fin 2) (Fin 2) Int) : Matrix (Fin 4) (Fin 4) Int :=
  Matrix.of fun i j =>
    A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ * B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

/-- Multiplicativity of `kron22`: `kron22 A B * kron22 C D = kron22 (A * C) (B * D)`. -/
theorem kron22_mul (A B C D : Matrix (Fin 2) (Fin 2) Int) :
    kron22 A B * kron22 C D = kron22 (A * C) (B * D) := by
  ext i j
  simp only [kron22, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  change A ⟨i.val / 2, by omega⟩ 0 * B ⟨i.val % 2, by omega⟩ 0 *
      (C 0 ⟨j.val / 2, by omega⟩ * D 0 ⟨j.val % 2, by omega⟩) +
    A ⟨i.val / 2, by omega⟩ 0 * B ⟨i.val % 2, by omega⟩ 1 *
      (C 0 ⟨j.val / 2, by omega⟩ * D 1 ⟨j.val % 2, by omega⟩) +
    A ⟨i.val / 2, by omega⟩ 1 * B ⟨i.val % 2, by omega⟩ 0 *
      (C 1 ⟨j.val / 2, by omega⟩ * D 0 ⟨j.val % 2, by omega⟩) +
    A ⟨i.val / 2, by omega⟩ 1 * B ⟨i.val % 2, by omega⟩ 1 *
      (C 1 ⟨j.val / 2, by omega⟩ * D 1 ⟨j.val % 2, by omega⟩) =
    (A ⟨i.val / 2, by omega⟩ 0 * C 0 ⟨j.val / 2, by omega⟩ +
      A ⟨i.val / 2, by omega⟩ 1 * C 1 ⟨j.val / 2, by omega⟩) *
    (B ⟨i.val % 2, by omega⟩ 0 * D 0 ⟨j.val % 2, by omega⟩ +
      B ⟨i.val % 2, by omega⟩ 1 * D 1 ⟨j.val % 2, by omega⟩)
  ring

/-- Transpose of `kron22`: `(kron22 A B)ᵀ = kron22 Aᵀ Bᵀ`. -/
lemma kron22_transpose (A B : Matrix (Fin 2) (Fin 2) Int) :
    (kron22 A B)ᵀ = kron22 Aᵀ Bᵀ := by
  ext i j; simp [kron22]

/-- Identity of `kron22`: `kron22 pauliI2 pauliI2 = 1`. -/
lemma kron22_one : kron22 pauliI2 pauliI2 = (1 : Matrix (Fin 4) (Fin 4) Int) := by
  decide

/-- The 9 explicit Mermin–Peres `M_4(ℤ)` `{0, ±1}` symmetric involutory observables:
row 0: `X⊗I, I⊗X, X⊗X`; row 1: `I⊗Z, Z⊗I, Z⊗Z`; row 2: `X⊗Z, Z⊗X, -(XZ⊗XZ)`. -/
def merminPeresMat : Fin 9 → Matrix (Fin 4) (Fin 4) Int
  | ⟨0, _⟩ => kron22 pauliX2 pauliI2
  | ⟨1, _⟩ => kron22 pauliI2 pauliX2
  | ⟨2, _⟩ => kron22 pauliX2 pauliX2
  | ⟨3, _⟩ => kron22 pauliI2 pauliZ2
  | ⟨4, _⟩ => kron22 pauliZ2 pauliI2
  | ⟨5, _⟩ => kron22 pauliZ2 pauliZ2
  | ⟨6, _⟩ => kron22 pauliX2 pauliZ2
  | ⟨7, _⟩ => kron22 pauliZ2 pauliX2
  | ⟨8, _⟩ => -kron22 pauliXZ2 pauliXZ2

/-- Decidable check of all Mermin–Peres `M_4(ℤ)` algebraic laws (entries `{0, ±1}`, symmetry,
involutions, all 18 local commutations, all 6 vertex products, and non-local anticommutation). -/
theorem mermin_peres_m4z_all_laws_decide :
    (∀ e : Fin 9, ∀ i j : Fin 4,
      merminPeresMat e i j = 0 ∨ merminPeresMat e i j = 1 ∨ merminPeresMat e i j = -1) ∧
    (∀ e : Fin 9, (merminPeresMat e)ᵀ = merminPeresMat e) ∧
    (∀ e : Fin 9, merminPeresMat e * merminPeresMat e = 1) ∧
    (∀ v : Fin 6, ∀ i ∈ k33Graph.inc v, ∀ j ∈ k33Graph.inc v,
      merminPeresMat i * merminPeresMat j = merminPeresMat j * merminPeresMat i) ∧
    (∀ v : Fin 6, ((k33Graph.inc v).map merminPeresMat).prod =
      chargeSign Int (k33Charge v) • (1 : Matrix (Fin 4) (Fin 4) Int)) ∧
    (merminPeresMat 0 * merminPeresMat 4 = -(merminPeresMat 4 * merminPeresMat 0)) ∧
    (merminPeresMat 0 * merminPeresMat 4 ≠ merminPeresMat 4 * merminPeresMat 0) := by
  refine ⟨?_, by decide, by decide, ?_, by decide, by decide, by decide⟩
  · intro e i j; fin_cases e <;> fin_cases i <;> fin_cases j <;> decide
  · intro v i hi j hj
    fin_cases v <;>
      simp only [k33Graph, List.mem_cons, List.not_mem_nil, or_false] at hi hj <;>
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide

/-- **Mermin–Peres `M_4(ℤ)` `{0, ±1}` Quantum Pseudotelepathy Strategy (`merminPeresOpSolution`):**
exact `IntOperatorSolution 4 k33Graph k33Charge`. -/
def merminPeresOpSolution : IntOperatorSolution 4 k33Graph k33Charge where
  op := merminPeresMat
  entries_pm1 := mermin_peres_m4z_all_laws_decide.1
  symm := mermin_peres_m4z_all_laws_decide.2.1
  involution := mermin_peres_m4z_all_laws_decide.2.2.1
  local_comm := fun i j ⟨v, hi, hj⟩ => mermin_peres_m4z_all_laws_decide.2.2.2.1 v i hi j hj
  vertex_eq := mermin_peres_m4z_all_laws_decide.2.2.2.2.1

/-- **Classical Value Ceiling `ω_c(K_{3,3}) ≤ 8/9` (`mermin_peres_classical_le_eight_ninths`):**
for EVERY valid deterministic row assignment `R` (even row parities) and column assignment `C`
(col 0, 1 even, col 2 odd), at most `8` of the `9` cells `(r, c)` agree (strictly `< 9`), whereas
`8` is achievable (`mermin_peres_classical_achieves_eight`). -/
theorem mermin_peres_classical_le_eight_ninths
    (R C : Fin 3 → Fin 3 → Bool)
    (hR : ∀ r : Fin 3, xor (xor (R r 0) (R r 1)) (R r 2) = false)
    (hC0 : xor (xor (C 0 0) (C 1 0)) (C 2 0) = false)
    (hC1 : xor (xor (C 0 1) (C 1 1)) (C 2 1) = false)
    (hC2 : xor (xor (C 0 2) (C 1 2)) (C 2 2) = true) :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 => R p.1 p.2 = C p.1 p.2).card ≤ 8 := by
  by_contra hgt
  have h9 : (Finset.univ.filter fun p : Fin 3 × Fin 3 => R p.1 p.2 = C p.1 p.2).card = 9 := by
    have hle : (Finset.univ.filter fun p : Fin 3 × Fin 3 => R p.1 p.2 = C p.1 p.2).card ≤ 9 := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin 3 × Fin 3))
        (fun p => R p.1 p.2 = C p.1 p.2)
    omega
  have hall : ∀ p : Fin 3 × Fin 3, R p.1 p.2 = C p.1 p.2 := by
    have heq : (Finset.univ.filter fun p : Fin 3 × Fin 3 => R p.1 p.2 = C p.1 p.2) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using h9)
    intro p
    have hp : p ∈ Finset.univ.filter fun q : Fin 3 × Fin 3 => R q.1 q.2 = C q.1 q.2 := by
      rw [heq]; exact Finset.mem_univ p
    exact (Finset.mem_filter.mp hp).2
  let x : Fin 9 → Bool := fun e => C ⟨e.val / 3, by omega⟩ ⟨e.val % 3, by omega⟩
  have hsat : TseitinAddSat k33Graph k33Charge := by
    refine ⟨x, fun v => ?_⟩
    fin_cases v
    · simpa [k33Graph, k33Charge, xorBools, x, hall (0, 0), hall (0, 1), hall (0, 2),
        Bool.xor_assoc] using hR 0
    · simpa [k33Graph, k33Charge, xorBools, x, hall (1, 0), hall (1, 1), hall (1, 2),
        Bool.xor_assoc] using hR 1
    · simpa [k33Graph, k33Charge, xorBools, x, hall (2, 0), hall (2, 1), hall (2, 2),
        Bool.xor_assoc] using hR 2
    · simpa [k33Graph, k33Charge, xorBools, x, Bool.xor_assoc] using hC0
    · simpa [k33Graph, k33Charge, xorBools, x, Bool.xor_assoc] using hC1
    · simpa [k33Graph, k33Charge, xorBools, x, Bool.xor_assoc] using hC2
  exact no_classical_solution_of_even_edge_odd_charge
    k33Graph_evenEdgeIncidence totalCharge_k33Charge hsat

/-- Sharpness of the `8/9` classical ceiling on Mermin–Peres: `8` agreements are achievable. -/
theorem mermin_peres_classical_achieves_eight :
    let R : Fin 3 → Fin 3 → Bool := fun _ _ => false
    let C : Fin 3 → Fin 3 → Bool := fun r c => decide (r = 2 ∧ c = 2)
    (∀ r : Fin 3, xor (xor (R r 0) (R r 1)) (R r 2) = false) ∧
    xor (xor (C 0 0) (C 1 0)) (C 2 0) = false ∧
    xor (xor (C 0 1) (C 1 1)) (C 2 1) = false ∧
    xor (xor (C 0 2) (C 1 2)) (C 2 2) = true ∧
    (Finset.univ.filter fun p : Fin 3 × Fin 3 => R p.1 p.2 = C p.1 p.2).card = 8 := by
  decide

/-- **Unconditional `LocalComm-NCFormula-IPS` Impossibility on `K_{3,3}` (`k33_localComm_impossible`):**
no `LocalCommNCIPSProof F k33Graph k33Charge` of ANY size exists over ANY field `F`. -/
theorem k33_localComm_impossible (F : Type*) [Field F] :
    IsEmpty (LocalCommNCIPSProof F k33Graph k33Charge) :=
  localCommNCIPS_empty_of_intOpSol F (by decide : 0 < 4) merminPeresOpSolution

/-! ## Section 3: Arkhipov `K_5` Pentagram (`M_8(ℤ)`), Minor Lifting, & Discrete 2D Tori -/

/-- The complete graph `K_5` (`10` edges, `5` vertices of degree `4`):
edges `0..9` are `(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)`. -/
def k5Graph : ConstraintGraph 10 5 where
  inc v := match v.val with
    | 0 => [0, 1, 2, 3]
    | 1 => [0, 4, 5, 6]
    | 2 => [1, 4, 7, 8]
    | 3 => [2, 5, 7, 9]
    | _ => [3, 6, 8, 9]

/-- Odd parity charge on `K_5`: vertices `0, 1, 2, 3` have `+1` (`false`), vertex `4` has `-1`. -/
def k5Charge : Fin 5 → Bool := fun v => decide (v.val = 4)

/-- `K_5` has even edge incidence (every edge appears at its two endpoints). -/
theorem k5Graph_evenEdgeIncidence : EvenEdgeIncidence k5Graph := by
  intro e; fin_cases e <;> decide

/-- `k5Charge` has odd total charge `true`. -/
theorem totalCharge_k5Charge : totalCharge k5Charge = true := by decide

/-- Explicit `8 × 8` 3-qubit Kronecker product `A ⊗ B ⊗ C` of three `2 × 2` integer matrices. -/
def kron3 (A B C : Matrix (Fin 2) (Fin 2) Int) : Matrix (Fin 8) (Fin 8) Int :=
  Matrix.of fun i j =>
    A ⟨i.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩ *
    B ⟨(i.val / 2) % 2, by omega⟩ ⟨(j.val / 2) % 2, by omega⟩ *
    C ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

/-- Multiplicativity of `kron3`: `(A₁ ⊗ B₁ ⊗ C₁) * (A₂ ⊗ B₂ ⊗ C₂) = (A₁*A₂) ⊗ (B₁*B₂) ⊗ (C₁*C₂)`. -/
theorem kron3_mul (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (Fin 2) (Fin 2) Int) :
    kron3 A₁ B₁ C₁ * kron3 A₂ B₂ C₂ = kron3 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  ext i j
  simp only [kron3, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_eight, Fin.sum_univ_two]
  change
    A₁ ⟨i.val / 4, by omega⟩ 0 * B₁ ⟨(i.val / 2) % 2, by omega⟩ 0 * C₁ ⟨i.val % 2, by omega⟩ 0 *
      (A₂ 0 ⟨j.val / 4, by omega⟩ * B₂ 0 ⟨(j.val / 2) % 2, by omega⟩ * C₂ 0 ⟨j.val % 2, by omega⟩) +
    A₁ ⟨i.val / 4, by omega⟩ 0 * B₁ ⟨(i.val / 2) % 2, by omega⟩ 0 * C₁ ⟨i.val % 2, by omega⟩ 1 *
      (A₂ 0 ⟨j.val / 4, by omega⟩ * B₂ 0 ⟨(j.val / 2) % 2, by omega⟩ * C₂ 1 ⟨j.val % 2, by omega⟩) +
    A₁ ⟨i.val / 4, by omega⟩ 0 * B₁ ⟨(i.val / 2) % 2, by omega⟩ 1 * C₁ ⟨i.val % 2, by omega⟩ 0 *
      (A₂ 0 ⟨j.val / 4, by omega⟩ * B₂ 1 ⟨(j.val / 2) % 2, by omega⟩ * C₂ 0 ⟨j.val % 2, by omega⟩) +
    A₁ ⟨i.val / 4, by omega⟩ 0 * B₁ ⟨(i.val / 2) % 2, by omega⟩ 1 * C₁ ⟨i.val % 2, by omega⟩ 1 *
      (A₂ 0 ⟨j.val / 4, by omega⟩ * B₂ 1 ⟨(j.val / 2) % 2, by omega⟩ * C₂ 1 ⟨j.val % 2, by omega⟩) +
    A₁ ⟨i.val / 4, by omega⟩ 1 * B₁ ⟨(i.val / 2) % 2, by omega⟩ 0 * C₁ ⟨i.val % 2, by omega⟩ 0 *
      (A₂ 1 ⟨j.val / 4, by omega⟩ * B₂ 0 ⟨(j.val / 2) % 2, by omega⟩ * C₂ 0 ⟨j.val % 2, by omega⟩) +
    A₁ ⟨i.val / 4, by omega⟩ 1 * B₁ ⟨(i.val / 2) % 2, by omega⟩ 0 * C₁ ⟨i.val % 2, by omega⟩ 1 *
      (A₂ 1 ⟨j.val / 4, by omega⟩ * B₂ 0 ⟨(j.val / 2) % 2, by omega⟩ * C₂ 1 ⟨j.val % 2, by omega⟩) +
    A₁ ⟨i.val / 4, by omega⟩ 1 * B₁ ⟨(i.val / 2) % 2, by omega⟩ 1 * C₁ ⟨i.val % 2, by omega⟩ 0 *
      (A₂ 1 ⟨j.val / 4, by omega⟩ * B₂ 1 ⟨(j.val / 2) % 2, by omega⟩ * C₂ 0 ⟨j.val % 2, by omega⟩) +
    A₁ ⟨i.val / 4, by omega⟩ 1 * B₁ ⟨(i.val / 2) % 2, by omega⟩ 1 * C₁ ⟨i.val % 2, by omega⟩ 1 *
      (A₂ 1 ⟨j.val / 4, by omega⟩ * B₂ 1 ⟨(j.val / 2) % 2, by omega⟩ * C₂ 1 ⟨j.val % 2, by omega⟩) =
    (A₁ ⟨i.val / 4, by omega⟩ 0 * A₂ 0 ⟨j.val / 4, by omega⟩ +
      A₁ ⟨i.val / 4, by omega⟩ 1 * A₂ 1 ⟨j.val / 4, by omega⟩) *
    (B₁ ⟨(i.val / 2) % 2, by omega⟩ 0 * B₂ 0 ⟨(j.val / 2) % 2, by omega⟩ +
      B₁ ⟨(i.val / 2) % 2, by omega⟩ 1 * B₂ 1 ⟨(j.val / 2) % 2, by omega⟩) *
    (C₁ ⟨i.val % 2, by omega⟩ 0 * C₂ 0 ⟨j.val % 2, by omega⟩ +
      C₁ ⟨i.val % 2, by omega⟩ 1 * C₂ 1 ⟨j.val % 2, by omega⟩)
  ring

/-- Transpose of `kron3`. -/
lemma kron3_transpose (A B C : Matrix (Fin 2) (Fin 2) Int) :
    (kron3 A B C)ᵀ = kron3 Aᵀ Bᵀ Cᵀ := by
  ext i j; simp [kron3]

/-- Identity of `kron3`: `I₂ ⊗ I₂ ⊗ I₂ = I₈`. -/
lemma kron3_one : kron3 pauliI2 pauliI2 pauliI2 = (1 : Matrix (Fin 8) (Fin 8) Int) := by
  decide

/-- Negation pulls out of the middle factor of `kron3`. -/
lemma kron3_neg_mid (A B C : Matrix (Fin 2) (Fin 2) Int) :
    kron3 A (-B) C = -kron3 A B C := by
  ext i j; simp [kron3]

/-- Entrywise `{0, ±1}` preservation for `kron3`. -/
lemma kron3_entries_pm1 {A B C : Matrix (Fin 2) (Fin 2) Int}
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1 ∨ B i j = -1)
    (hC : ∀ i j, C i j = 0 ∨ C i j = 1 ∨ C i j = -1) (i j : Fin 8) :
    kron3 A B C i j = 0 ∨ kron3 A B C i j = 1 ∨ kron3 A B C i j = -1 := by
  unfold kron3; simp only [Matrix.of_apply]
  rcases hA ⟨i.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩ with ha | ha | ha <;>
    rcases hB ⟨(i.val / 2) % 2, by omega⟩ ⟨(j.val / 2) % 2, by omega⟩ with hb | hb | hb <;>
    rcases hC ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩ with hc | hc | hc <;>
    simp [ha, hb, hc]

/-- Elementary `2 × 2` Pauli identities used for instant `M_8(ℤ)` verification. -/
private lemma pauli2_laws :
    pauliI2 * pauliI2 = pauliI2 ∧ pauliX2 * pauliX2 = pauliI2 ∧ pauliZ2 * pauliZ2 = pauliI2 ∧
    pauliI2 * pauliX2 = pauliX2 ∧ pauliX2 * pauliI2 = pauliX2 ∧
    pauliI2 * pauliZ2 = pauliZ2 ∧ pauliZ2 * pauliI2 = pauliZ2 ∧
    pauliX2 * pauliZ2 = pauliXZ2 ∧ pauliZ2 * pauliX2 = -pauliXZ2 ∧
    pauliXZ2 * pauliXZ2 = -pauliI2 ∧
    pauliI2ᵀ = pauliI2 ∧ pauliX2ᵀ = pauliX2 ∧ pauliZ2ᵀ = pauliZ2 ∧
    (∀ i j, pauliI2 i j = 0 ∨ pauliI2 i j = 1 ∨ pauliI2 i j = -1) ∧
    (∀ i j, pauliX2 i j = 0 ∨ pauliX2 i j = 1 ∨ pauliX2 i j = -1) ∧
    (∀ i j, pauliZ2 i j = 0 ∨ pauliZ2 i j = 1 ∨ pauliZ2 i j = -1) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide,
   fun i j => by fin_cases i <;> fin_cases j <;> decide,
   fun i j => by fin_cases i <;> fin_cases j <;> decide,
   fun i j => by fin_cases i <;> fin_cases j <;> decide⟩

/-- The 10 explicit real `{I, X, Z}` 3-qubit observables in `M_8(ℤ)` for Arkhipov's `K_5` magic
game (every entry in `{0, +1, -1}`, real symmetric, involutory, locally commuting, with vertex `4`
product equal to `-I₈`). -/
def k5PentagramMat : Fin 10 → Matrix (Fin 8) (Fin 8) Int
  | ⟨0, _⟩ => kron3 pauliX2 pauliI2 pauliI2
  | ⟨1, _⟩ => kron3 pauliI2 pauliX2 pauliI2
  | ⟨2, _⟩ => kron3 pauliI2 pauliI2 pauliX2
  | ⟨3, _⟩ => kron3 pauliX2 pauliX2 pauliX2
  | ⟨4, _⟩ => kron3 pauliI2 pauliI2 pauliZ2
  | ⟨5, _⟩ => kron3 pauliI2 pauliZ2 pauliI2
  | ⟨6, _⟩ => kron3 pauliX2 pauliZ2 pauliZ2
  | ⟨7, _⟩ => kron3 pauliZ2 pauliI2 pauliI2
  | ⟨8, _⟩ => kron3 pauliZ2 pauliX2 pauliZ2
  | ⟨9, _⟩ => kron3 pauliZ2 pauliZ2 pauliX2

/-- Auxiliary lemma: negation pulls out of the first factor of `kron3`. -/
private lemma kron3_neg_fst (A B C : Matrix (Fin 2) (Fin 2) Int) :
    kron3 (-A) B C = -kron3 A B C := by
  ext i j; simp [kron3]

/-- Auxiliary lemma: negation pulls out of the third factor of `kron3`. -/
private lemma kron3_neg_thd (A B C : Matrix (Fin 2) (Fin 2) Int) :
    kron3 A B (-C) = -kron3 A B C := by
  ext i j; simp [kron3]

/-- **Arkhipov `K_5` Pentagram `M_8(ℤ)` `{0, ±1}` Quantum Operator Solution (`k5OpSolution`):**
exact `IntOperatorSolution 8 k5Graph k5Charge`. -/
def k5OpSolution : IntOperatorSolution 8 k5Graph k5Charge where
  op := k5PentagramMat
  entries_pm1 := fun e i j => by
    have hI := pauli2_laws.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hX := pauli2_laws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hZ := pauli2_laws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    fin_cases e <;> exact kron3_entries_pm1 (by assumption) (by assumption) (by assumption) i j
  symm := fun e => by
    have hIt := pauli2_laws.2.2.2.2.2.2.2.2.2.2.1
    have hXt := pauli2_laws.2.2.2.2.2.2.2.2.2.2.2.1
    have hZt := pauli2_laws.2.2.2.2.2.2.2.2.2.2.2.2.1
    fin_cases e <;> simp [k5PentagramMat, kron3_transpose, hIt, hXt, hZt]
  involution := fun e => by
    have hII := pauli2_laws.1
    have hXX := pauli2_laws.2.1
    have hZZ := pauli2_laws.2.2.1
    fin_cases e <;> simp [k5PentagramMat, kron3_mul, hII, hXX, hZZ, kron3_one]
  local_comm := fun i j ⟨v, hi, hj⟩ => by
    have ⟨hII, hXX, hZZ, hIX, hXI, hIZ, hZI, hXZ, hZX, _, _⟩ := pauli2_laws
    fin_cases v <;> simp only [k5Graph, List.mem_cons, List.not_mem_nil, or_false] at hi hj <;>
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      simp [k5PentagramMat, kron3_mul, hII, hXX, hZZ, hIX, hXI, hIZ, hZI, hXZ, hZX,
        kron3_neg_fst, kron3_neg_mid, kron3_neg_thd]
  vertex_eq := fun v => by
    have ⟨hII, hXX, hZZ, hIX, hXI, hIZ, _, hXZ, hZX, _, _⟩ := pauli2_laws
    have hZ_XZ : pauliZ2 * pauliXZ2 = -pauliX2 := by decide
    have hZ_nXZ : pauliZ2 * (-pauliXZ2) = pauliX2 := by decide
    fin_cases v
    · simp [k5Graph, k5Charge, chargeSign, k5PentagramMat, kron3_mul, hII, hXX, hIX, kron3_one]
    · simp [k5Graph, k5Charge, chargeSign, k5PentagramMat, kron3_mul, hII, hXX, hZZ, hIX, hIZ,
        kron3_one]
    · simp [k5Graph, k5Charge, chargeSign, k5PentagramMat, kron3_mul, hII, hXX, hZZ, hIX, hIZ,
        kron3_one]
    · simp [k5Graph, k5Charge, chargeSign, k5PentagramMat, kron3_mul, hII, hXX, hZZ, hIX, hIZ,
        kron3_one]
    · change k5PentagramMat 3 * (k5PentagramMat 6 * (k5PentagramMat 8 * (k5PentagramMat 9 * 1))) =
        (-1 : Int) • (1 : Matrix (Fin 8) (Fin 8) Int)
      simp only [mul_one, k5PentagramMat, kron3_mul, hZZ, hXZ, hZX, hXI, hZ_XZ, hZ_nXZ,
        kron3_neg_mid, mul_neg, hXX, kron3_one, neg_smul, one_smul]

/-- **Unconditional `LocalComm-NCFormula-IPS` Impossibility on `K_5` (`k5_localComm_impossible`):**
no `LocalCommNCIPSProof F k5Graph k5Charge` of ANY size exists over ANY field `F`. -/
theorem k5_localComm_impossible (F : Type*) [Field F] :
    IsEmpty (LocalCommNCIPSProof F k5Graph k5Charge) :=
  localCommNCIPS_empty_of_intOpSol F (by decide : 0 < 8) k5OpSolution

/-- Concrete `decide` verification of `K_5` vertex `4` product `-I₈` and non-commutation
`k5PentagramMat 0 * k5PentagramMat 7 = -(k5PentagramMat 7 * k5PentagramMat 0)`. -/
theorem k5_pentagram_vertex4_and_anticomm_decide :
    ((k5Graph.inc 4).map k5PentagramMat).prod = -(1 : Matrix (Fin 8) (Fin 8) Int) ∧
    k5PentagramMat 0 * k5PentagramMat 7 = -(k5PentagramMat 7 * k5PentagramMat 0) ∧
    k5PentagramMat 0 * k5PentagramMat 7 ≠ k5PentagramMat 7 * k5PentagramMat 0 := by
  decide

/-! ### Arkhipov / PRSS23 (`arXiv:2205.04645`) Graph-Minor Lifting Lemmas -/

/-- Auxiliary: if every matrix in `Ms` commutes with `B`, then `Ms.prod` commutes with `B`. -/
private lemma listProd_comm_right {d : Nat} (Ms : List (Matrix (Fin d) (Fin d) Int))
    (B : Matrix (Fin d) (Fin d) Int) (h : ∀ M ∈ Ms, M * B = B * M) :
    Ms.prod * B = B * Ms.prod := by
  induction Ms with
  | nil => simp
  | cons M rest ih =>
    rw [List.prod_cons, mul_assoc, ih (fun X hX => h X (List.mem_cons_of_mem _ hX)), ← mul_assoc,
      h M List.mem_cons_self, mul_assoc]

/-- Auxiliary: if matrices in `Ms` are pairwise commuting involutions, then `Ms.prod` is an
involution (`Ms.prod * Ms.prod = 1`). -/
private lemma listProd_involution_of_comm {d : Nat} (Ms : List (Matrix (Fin d) (Fin d) Int))
    (hinv : ∀ M ∈ Ms, M * M = 1) (hcomm : ∀ M ∈ Ms, ∀ N ∈ Ms, M * N = N * M) :
    Ms.prod * Ms.prod = 1 := by
  induction Ms with
  | nil => simp
  | cons M rest ih =>
    rw [List.prod_cons]
    have hMrest : rest.prod * M = M * rest.prod :=
      listProd_comm_right rest M fun X hX =>
        hcomm X (List.mem_cons_of_mem _ hX) M List.mem_cons_self
    calc (M * rest.prod) * (M * rest.prod)
        = M * (rest.prod * M) * rest.prod := by noncomm_ring
      _ = M * (M * rest.prod) * rest.prod := by rw [hMrest]
      _ = (M * M) * (rest.prod * rest.prod) := by noncomm_ring
      _ = 1 * 1 := by
          rw [hinv M List.mem_cons_self,
            ih (fun X hX => hinv X (List.mem_cons_of_mem _ hX))
              (fun X hX Y hY => hcomm X (List.mem_cons_of_mem _ hX) Y (List.mem_cons_of_mem _ hY))]
      _ = 1 := one_mul 1

/-- Auxiliary: if matrices in `Ms` are pairwise commuting symmetric matrices, then `Ms.prod` is
symmetric. -/
private lemma listProd_symm_of_comm {d : Nat} (Ms : List (Matrix (Fin d) (Fin d) Int))
    (hsym : ∀ M ∈ Ms, Mᵀ = M) (hcomm : ∀ M ∈ Ms, ∀ N ∈ Ms, M * N = N * M) :
    Ms.prodᵀ = Ms.prod := by
  induction Ms with
  | nil => simp
  | cons M rest ih =>
    rw [List.prod_cons, Matrix.transpose_mul, hsym M List.mem_cons_self,
      ih (fun X hX => hsym X (List.mem_cons_of_mem _ hX))
        (fun X hX Y hY => hcomm X (List.mem_cons_of_mem _ hX) Y (List.mem_cons_of_mem _ hY))]
    exact listProd_comm_right rest M fun X hX =>
      hcomm X (List.mem_cons_of_mem _ hX) M List.mem_cons_self

/-- **Arkhipov Minor Lift 1 — Edge Insertion (Inverse of Edge Deletion):**
inserting a new edge `n` into any subset of vertices `mask : Fin m → Bool` preserves any
`IntOperatorSolution d` by assigning `op n := +I_d`. -/
def graphInsertEdge {n m : Nat} (G : ConstraintGraph n m) (mask : Fin m → Bool) :
    ConstraintGraph (n + 1) m where
  inc v :=
    (G.inc v).map (fun e => ⟨e.val, by omega⟩) ++
    if mask v then [⟨n, Nat.lt_succ_self n⟩] else []

/-- Auxiliary: extract `e = ⟨i.val, h⟩` from a cast equality in `Fin (n + 1)`. -/
private lemma fin_eq_of_cast_eq {n : Nat} {e : Fin n} {i : Fin (n + 1)} (h : i.val < n)
    (heq : (⟨e.val, by omega⟩ : Fin (n + 1)) = i) : e = ⟨i.val, h⟩ := by
  have hv : e.val = i.val := congrArg Fin.val heq
  exact Fin.ext hv

/-- Auxiliary: `i.val < n` contradicts `i = ⟨n, _⟩` in `Fin (n + 1)`. -/
private lemma fin_lt_n_ne_last {n : Nat} {i : Fin (n + 1)} (h : i.val < n)
    (heq : i = ⟨n, Nat.lt_succ_self n⟩) : False := by
  have hv : i.val = n := congrArg Fin.val heq
  omega

/-- Auxiliary: `i.val < n` contradicts `⟨n, _⟩ = i` in `Fin (n + 1)`. -/
private lemma fin_last_ne_lt_n {n : Nat} {i : Fin (n + 1)} (h : i.val < n)
    (heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i) : False :=
  fin_lt_n_ne_last h heq.symm

/-- Lifting an `IntOperatorSolution d` across `graphInsertEdge` (`op n = +I_d`). -/
def IntOperatorSolution.liftInsertEdge {d n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (S : IntOperatorSolution d G b) (mask : Fin m → Bool) :
    IntOperatorSolution d (graphInsertEdge G mask) b where
  op := fun e => if h : e.val < n then S.op ⟨e.val, h⟩ else 1
  entries_pm1 := fun e i j => by
    split_ifs with h
    · exact S.entries_pm1 ⟨e.val, h⟩ i j
    · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  symm := fun e => by
    split_ifs with h
    · exact S.symm ⟨e.val, h⟩
    · simp
  involution := fun e => by
    split_ifs with h
    · exact S.involution ⟨e.val, h⟩
    · simp
  local_comm := fun i j ⟨v, hi, hj⟩ => by
    split_ifs with h1 h2
    · have hi' : ⟨i.val, h1⟩ ∈ G.inc v := by
        simp only [graphInsertEdge, List.mem_append, List.mem_map] at hi
        rcases hi with ⟨e, he, heq⟩ | hnew
        · exact (fin_eq_of_cast_eq h1 heq) ▸ he
        · split_ifs at hnew
          · simp only [List.mem_singleton] at hnew
            exact absurd hnew (fin_lt_n_ne_last h1)
          · simp at hnew
      have hj' : ⟨j.val, h2⟩ ∈ G.inc v := by
        simp only [graphInsertEdge, List.mem_append, List.mem_map] at hj
        rcases hj with ⟨e, he, heq⟩ | hnew
        · exact (fin_eq_of_cast_eq h2 heq) ▸ he
        · split_ifs at hnew
          · simp only [List.mem_singleton] at hnew
            exact absurd hnew (fin_lt_n_ne_last h2)
          · simp at hnew
      exact S.local_comm ⟨i.val, h1⟩ ⟨j.val, h2⟩ ⟨v, hi', hj'⟩
    · simp
    · simp
    · simp
  vertex_eq := fun v => by
    have hmap : ((G.inc v).map fun e => (⟨e.val, by omega⟩ : Fin (n + 1))).map
        (fun e => if h : e.val < n then S.op ⟨e.val, h⟩ else 1) = (G.inc v).map S.op := by
      rw [List.map_map]
      refine List.map_congr_left fun e _ => ?_
      simp [e.isLt]
    simp only [graphInsertEdge, List.map_append, List.prod_append, hmap, S.vertex_eq v]
    cases mask v <;> simp

/-- **Arkhipov Minor Lift 2 — Edge Subdivision:**
replacing edge `e₀` at a chosen vertex subset by a fresh edge `n` and adding a degree-2 vertex `m`
with incidence `[e₀, n]` and charge `false` (`+1`) lifts any `IntOperatorSolution d` by setting
`op n := op e₀`. -/
def graphSubdivideEdge {n m : Nat} (G : ConstraintGraph n m) (e₀ : Fin n)
    (replaceAt : Fin m → Bool) : ConstraintGraph (n + 1) (m + 1) where
  inc v :=
    if hv : v.val < m then
      (G.inc ⟨v.val, hv⟩).map fun e =>
        if replaceAt ⟨v.val, hv⟩ && decide (e = e₀) then ⟨n, Nat.lt_succ_self n⟩
        else ⟨e.val, by omega⟩
    else
      [⟨e₀.val, by omega⟩, ⟨n, Nat.lt_succ_self n⟩]

/-- Charge vector after subdividing an edge (new degree-2 vertex has parity `false` / `+1`). -/
def subdivideCharge {m : Nat} (b : Fin m → Bool) : Fin (m + 1) → Bool :=
  fun v => if hv : v.val < m then b ⟨v.val, hv⟩ else false

/-- Lifting an `IntOperatorSolution d` across `graphSubdivideEdge` (`op n = op e₀`). -/
def IntOperatorSolution.liftSubdivide {d n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (S : IntOperatorSolution d G b) (e₀ : Fin n) (replaceAt : Fin m → Bool) :
    IntOperatorSolution d (graphSubdivideEdge G e₀ replaceAt) (subdivideCharge b) where
  op := fun e => if h : e.val < n then S.op ⟨e.val, h⟩ else S.op e₀
  entries_pm1 := fun e i j => by split_ifs <;> exact S.entries_pm1 _ i j
  symm := fun e => by split_ifs <;> exact S.symm _
  involution := fun e => by split_ifs <;> exact S.involution _
  local_comm := fun i j ⟨v, hi, hj⟩ => by
    let mapOp (e : Fin (n + 1)) : Fin n := if h : e.val < n then ⟨e.val, h⟩ else e₀
    have hval : ∀ e : Fin (n + 1),
        (if h : e.val < n then S.op ⟨e.val, h⟩ else S.op e₀) = S.op (mapOp e) := by
      intro e; dsimp only [mapOp]; split_ifs <;> rfl
    rw [hval i, hval j]
    by_cases hv : v.val < m
    · simp only [graphSubdivideEdge, hv, ↓reduceDIte, List.mem_map] at hi hj
      obtain ⟨ei, hei, rfl⟩ := hi
      obtain ⟨ej, hej, rfl⟩ := hj
      have hmi : mapOp (if replaceAt ⟨v.val, hv⟩ && decide (ei = e₀) then ⟨n, Nat.lt_succ_self n⟩
          else ⟨ei.val, by omega⟩) = ei := by
        cases h1 : replaceAt ⟨v.val, hv⟩ && decide (ei = e₀)
        · simp only [Bool.false_eq_true, ↓reduceIte, mapOp, ei.isLt, ↓reduceDIte, Fin.eta]
        · simp only [↓reduceIte, mapOp, lt_irrefl, ↓reduceDIte]
          exact (of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2).symm
      have hmj : mapOp (if replaceAt ⟨v.val, hv⟩ && decide (ej = e₀) then ⟨n, Nat.lt_succ_self n⟩
          else ⟨ej.val, by omega⟩) = ej := by
        cases h1 : replaceAt ⟨v.val, hv⟩ && decide (ej = e₀)
        · simp only [Bool.false_eq_true, ↓reduceIte, mapOp, ej.isLt, ↓reduceDIte, Fin.eta]
        · simp only [↓reduceIte, mapOp, lt_irrefl, ↓reduceDIte]
          exact (of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2).symm
      rw [hmi, hmj]
      exact S.local_comm ei ej ⟨⟨v.val, hv⟩, hei, hej⟩
    · simp only [graphSubdivideEdge, hv, ↓reduceDIte, List.mem_cons, List.not_mem_nil,
        or_false] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp [mapOp, e₀.isLt]
  vertex_eq := fun v => by
    by_cases hv : v.val < m
    · simp only [graphSubdivideEdge, subdivideCharge, hv, ↓reduceDIte, List.map_map]
      have hcongr : (G.inc ⟨v.val, hv⟩).map ((fun e : Fin (n + 1) =>
          if h : e.val < n then S.op ⟨e.val, h⟩ else S.op e₀) ∘ fun e =>
          if replaceAt ⟨v.val, hv⟩ && decide (e = e₀) then ⟨n, Nat.lt_succ_self n⟩
          else ⟨e.val, by omega⟩) = (G.inc ⟨v.val, hv⟩).map S.op := by
        refine List.map_congr_left fun e _ => ?_
        dsimp only [Function.comp_def]
        cases h1 : replaceAt ⟨v.val, hv⟩ && decide (e = e₀)
        · simp only [Bool.false_eq_true, ↓reduceIte, e.isLt, ↓reduceDIte, Fin.eta]
        · simp only [↓reduceIte, lt_irrefl, ↓reduceDIte]
          exact congrArg S.op (of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2).symm
      rw [hcongr, S.vertex_eq ⟨v.val, hv⟩]
    · simp only [graphSubdivideEdge, subdivideCharge, hv, ↓reduceDIte, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, e₀.isLt, lt_irrefl,
        S.involution e₀, chargeSign, Bool.false_eq_true, ↓reduceIte, one_smul]

/-- **Arkhipov Minor Lift 3 — Vertex Splitting (Inverse of Edge Contraction):**
splitting vertex `v₀` with `G.inc v₀ = E₁ ++ E₂` into two vertices `v₀` (`E₁ ++ [e*]`, charge `b₁`)
and `m` (`[e*] ++ E₂`, charge `xor b₁ (b v₀)`) lifts any `IntOperatorSolution d` whenever the
product `chargeSign Int b₁ • (E₁.map S.op).prod` has `{0, ±1}` entries (automatic for monomial /
Pauli matrices and in particular for every `M_4(ℤ)` / `M_8(ℤ)` solution!). -/
def graphSplitVertex {n m : Nat} (G : ConstraintGraph n m) (v₀ : Fin m)
    (E₁ E₂ : List (Fin n)) : ConstraintGraph (n + 1) (m + 1) where
  inc v :=
    if hv : v.val < m then
      if ⟨v.val, hv⟩ = v₀ then
        E₁.map (fun e => ⟨e.val, by omega⟩) ++ [⟨n, Nat.lt_succ_self n⟩]
      else
        (G.inc ⟨v.val, hv⟩).map fun e => ⟨e.val, by omega⟩
    else
      ⟨n, Nat.lt_succ_self n⟩ :: E₂.map fun e => ⟨e.val, by omega⟩

/-- Charge vector after splitting vertex `v₀` into charges `b₁` and `xor b₁ (b v₀)`. -/
def splitVertexCharge {m : Nat} (b : Fin m → Bool) (v₀ : Fin m) (b₁ : Bool) : Fin (m + 1) → Bool :=
  fun v =>
    if hv : v.val < m then
      if ⟨v.val, hv⟩ = v₀ then b₁ else b ⟨v.val, hv⟩
    else xor b₁ (b v₀)

/-- Lifting an `IntOperatorSolution d` across `graphSplitVertex` (`arXiv:2205.04645`). -/
def IntOperatorSolution.liftSplitVertex {d n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (S : IntOperatorSolution d G b) (v₀ : Fin m) (E₁ E₂ : List (Fin n)) (b₁ : Bool)
    (hsplit : G.inc v₀ = E₁ ++ E₂)
    (hpm1 : ∀ i j, (chargeSign Int b₁ • (E₁.map S.op).prod) i j = 0 ∨
      (chargeSign Int b₁ • (E₁.map S.op).prod) i j = 1 ∨
      (chargeSign Int b₁ • (E₁.map S.op).prod) i j = -1) :
    IntOperatorSolution d (graphSplitVertex G v₀ E₁ E₂) (splitVertexCharge b v₀ b₁) :=
  let Mstar : Matrix (Fin d) (Fin d) Int := chargeSign Int b₁ • (E₁.map S.op).prod
  have hE1_comm : ∀ M ∈ E₁.map S.op, ∀ N ∈ E₁.map S.op, M * N = N * M := by
    intro M hM N hN
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hM
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hN
    exact S.local_comm e₁ e₂ ⟨v₀, by rw [hsplit]; exact List.mem_append_left _ he₁,
      by rw [hsplit]; exact List.mem_append_left _ he₂⟩
  have hMstar_inv : Mstar * Mstar = 1 := by
    dsimp only [Mstar]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, chargeSign_mul_self, one_smul]
    exact listProd_involution_of_comm (E₁.map S.op)
      (fun M hM => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hM; exact S.involution e) hE1_comm
  have hMstar_symm : Mstarᵀ = Mstar := by
    dsimp only [Mstar]
    rw [Matrix.transpose_smul]
    congr 1
    exact listProd_symm_of_comm (E₁.map S.op)
      (fun M hM => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hM; exact S.symm e) hE1_comm
  have hMstar_comm_inc : ∀ e ∈ G.inc v₀, Mstar * S.op e = S.op e * Mstar := by
    intro e he
    dsimp only [Mstar]
    rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    exact listProd_comm_right (E₁.map S.op) (S.op e) fun M hM => by
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hM
      exact S.local_comm e₁ e ⟨v₀, by rw [hsplit]; exact List.mem_append_left _ he₁, he⟩
  { op := fun e => if h : e.val < n then S.op ⟨e.val, h⟩ else Mstar
    entries_pm1 := fun e i j => by
      split_ifs with h
      · exact S.entries_pm1 ⟨e.val, h⟩ i j
      · exact hpm1 i j
    symm := fun e => by
      split_ifs with h
      · exact S.symm ⟨e.val, h⟩
      · exact hMstar_symm
    involution := fun e => by
      split_ifs with h
      · exact S.involution ⟨e.val, h⟩
      · exact hMstar_inv
    local_comm := fun i j ⟨v, hi, hj⟩ => by
      split_ifs with h1 h2 h3
      · -- Both `i, j < n`.
        by_cases hv : v.val < m
        · simp only [graphSplitVertex, hv, ↓reduceDIte] at hi hj
          split_ifs at hi hj with heqv
          · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hi hj
            have hi' : ⟨i.val, h1⟩ ∈ E₁ := by
              rcases hi with ⟨e, he, heq⟩ | hne
              · exact (fin_eq_of_cast_eq h1 heq) ▸ he
              · exact absurd hne (fin_lt_n_ne_last h1)
            have hj' : ⟨j.val, h2⟩ ∈ E₁ := by
              rcases hj with ⟨e, he, heq⟩ | hne
              · exact (fin_eq_of_cast_eq h2 heq) ▸ he
              · exact absurd hne (fin_lt_n_ne_last h2)
            exact S.local_comm ⟨i.val, h1⟩ ⟨j.val, h2⟩
              ⟨v₀, by rw [hsplit]; exact List.mem_append_left _ hi',
                by rw [hsplit]; exact List.mem_append_left _ hj'⟩
          · simp only [List.mem_map] at hi hj
            obtain ⟨ei, hei, heqi⟩ := hi
            obtain ⟨ej, hej, heqj⟩ := hj
            exact S.local_comm _ _
              ⟨⟨v.val, hv⟩, (fin_eq_of_cast_eq h1 heqi) ▸ hei, (fin_eq_of_cast_eq h2 heqj) ▸ hej⟩
        · simp only [graphSplitVertex, hv, ↓reduceDIte, List.mem_cons, List.mem_map] at hi hj
          have hi' : ⟨i.val, h1⟩ ∈ E₂ := by
            rcases hi with hne | ⟨e, he, heq⟩
            · exact absurd hne (fin_lt_n_ne_last h1)
            · exact (fin_eq_of_cast_eq h1 heq) ▸ he
          have hj' : ⟨j.val, h2⟩ ∈ E₂ := by
            rcases hj with hne | ⟨e, he, heq⟩
            · exact absurd hne (fin_lt_n_ne_last h2)
            · exact (fin_eq_of_cast_eq h2 heq) ▸ he
          exact S.local_comm _ _
            ⟨v₀, by rw [hsplit]; exact List.mem_append_right _ hi',
              by rw [hsplit]; exact List.mem_append_right _ hj'⟩
      · -- `i < n`, `j = n`.
        have hi_inc : ⟨i.val, h1⟩ ∈ G.inc v₀ := by
          by_cases hv : v.val < m
          · simp only [graphSplitVertex, hv, ↓reduceDIte] at hi hj
            split_ifs at hi hj with heqv
            · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hi
              rcases hi with ⟨e, he, heq⟩ | hne
              · rw [hsplit]; exact List.mem_append_left _ ((fin_eq_of_cast_eq h1 heq) ▸ he)
              · exact absurd hne (fin_lt_n_ne_last h1)
            · simp only [List.mem_map] at hj
              obtain ⟨ej, _, heqj⟩ := hj
              have hvj : ej.val = j.val := congrArg Fin.val heqj
              omega
          · simp only [graphSplitVertex, hv, ↓reduceDIte, List.mem_cons, List.mem_map] at hi
            rcases hi with hne | ⟨e, he, heq⟩
            · exact absurd hne (fin_lt_n_ne_last h1)
            · rw [hsplit]; exact List.mem_append_right _ ((fin_eq_of_cast_eq h1 heq) ▸ he)
        exact (hMstar_comm_inc _ hi_inc).symm
      · -- `i = n`, `j < n`.
        have hj_inc : ⟨j.val, h3⟩ ∈ G.inc v₀ := by
          by_cases hv : v.val < m
          · simp only [graphSplitVertex, hv, ↓reduceDIte] at hi hj
            split_ifs at hi hj with heqv
            · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hj
              rcases hj with ⟨e, he, heq⟩ | hne
              · rw [hsplit]; exact List.mem_append_left _ ((fin_eq_of_cast_eq h3 heq) ▸ he)
              · exact absurd hne (fin_lt_n_ne_last h3)
            · simp only [List.mem_map] at hi
              obtain ⟨ei, _, heqi⟩ := hi
              have hvi : ei.val = i.val := congrArg Fin.val heqi
              omega
          · simp only [graphSplitVertex, hv, ↓reduceDIte, List.mem_cons, List.mem_map] at hj
            rcases hj with hne | ⟨e, he, heq⟩
            · exact absurd hne (fin_lt_n_ne_last h3)
            · rw [hsplit]; exact List.mem_append_right _ ((fin_eq_of_cast_eq h3 heq) ▸ he)
        exact hMstar_comm_inc _ hj_inc
      · rfl
    vertex_eq := fun v => by
      have hmap : ∀ es : List (Fin n),
          (es.map fun e => (⟨e.val, by omega⟩ : Fin (n + 1))).map
            (fun e => if h : e.val < n then S.op ⟨e.val, h⟩ else Mstar) = es.map S.op := by
        intro es; rw [List.map_map]; exact List.map_congr_left fun e _ => by simp [e.isLt]
      by_cases hv : v.val < m
      · simp only [graphSplitVertex, splitVertexCharge, hv, ↓reduceDIte]
        split_ifs with heqv
        · simp only [List.map_append, List.prod_append, hmap, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, lt_irrefl, ↓reduceDIte, mul_one]
          dsimp only [Mstar]
          rw [Matrix.mul_smul,
            listProd_involution_of_comm (E₁.map S.op)
              (fun M hM => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hM; exact S.involution e)
              hE1_comm]
        · rw [hmap, S.vertex_eq ⟨v.val, hv⟩]
      · simp only [graphSplitVertex, splitVertexCharge, hv, ↓reduceDIte, List.map_cons,
          List.prod_cons, lt_irrefl, hmap, chargeSign_xor]
        dsimp only [Mstar]
        rw [Matrix.smul_mul, ← List.prod_append, ← List.map_append, ← hsplit, S.vertex_eq v₀,
          smul_smul] }

/-! ### Arbitrary Discrete 2D Torus `T_{r+3, c+3}` (`R ≥ 3, C ≥ 3`) `M_4(ℤ)` Operator Solution -/

/-- Number of vertices `(r + 3) * (c + 3)` on the discrete 2D torus `T_{r+3, c+3}`. -/
def torusVertCount (r c : Nat) : Nat := (r + 3) * (c + 3)

/-- Number of edges `2 * (r + 3) * (c + 3)` on the discrete 2D torus `T_{r+3, c+3}`. -/
def torusEdgeCount (r c : Nat) : Nat := (r + 3) * (c + 3) + (r + 3) * (c + 3)

/-- Horizontal wrap-around edge `(i, j) — (i, (j + 1) % (c + 3))` on `T_{r+3, c+3}`. -/
def torusHEdge {r c : Nat} (i : Fin (r + 3)) (j : Fin (c + 3)) : Fin (torusEdgeCount r c) :=
  ⟨i.val * (c + 3) + j.val, by
    unfold torusEdgeCount
    have hi : i.val + 1 ≤ r + 3 := i.isLt
    have hj : j.val < c + 3 := j.isLt
    have h1 : i.val * (c + 3) + j.val < (r + 3) * (c + 3) := by
      calc i.val * (c + 3) + j.val < i.val * (c + 3) + (c + 3) := by omega
        _ = (i.val + 1) * (c + 3) := by ring
        _ ≤ (r + 3) * (c + 3) := Nat.mul_le_mul_right _ hi
    omega⟩

/-- Vertical wrap-around edge `(i, j) — ((i + 1) % (r + 3), j)` on `T_{r+3, c+3}`. -/
def torusVEdge {r c : Nat} (i : Fin (r + 3)) (j : Fin (c + 3)) : Fin (torusEdgeCount r c) :=
  ⟨(r + 3) * (c + 3) + i.val * (c + 3) + j.val, by
    unfold torusEdgeCount
    have hi : i.val + 1 ≤ r + 3 := i.isLt
    have hj : j.val < c + 3 := j.isLt
    have h1 : i.val * (c + 3) + j.val < (r + 3) * (c + 3) := by
      calc i.val * (c + 3) + j.val < i.val * (c + 3) + (c + 3) := by omega
        _ = (i.val + 1) * (c + 3) := by ring
        _ ≤ (r + 3) * (c + 3) := Nat.mul_le_mul_right _ hi
    omega⟩

/-- Cyclic predecessor modulo `N ≥ 1`. -/
def finPredMod {N : Nat} (i : Fin (N + 1)) : Fin (N + 1) :=
  if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else ⟨N, Nat.lt_succ_self N⟩

/-- The 4-regular discrete 2D torus graph `T_{r+3, c+3}` (`R = r + 3 ≥ 3`, `C = c + 3 ≥ 3`). -/
def torusGraph (r c : Nat) : ConstraintGraph (torusEdgeCount r c) (torusVertCount r c) where
  inc v :=
    let i : Fin (r + 3) := ⟨v.val / (c + 3), by
      have hv := v.isLt; unfold torusVertCount at hv
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)⟩
    let j : Fin (c + 3) := ⟨v.val % (c + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩
    [torusHEdge i (finPredMod j), torusVEdge (finPredMod i) j, torusVEdge i j, torusHEdge i j]

/-- Odd parity charge on `T_{r+3, c+3}`: `-1` at vertex `(2, 1)`, `+1` everywhere else. -/
def torusOddCharge (r c : Nat) : Fin (torusVertCount r c) → Bool :=
  fun v => decide (v.val / (c + 3) = 2 ∧ v.val % (c + 3) = 1)

/-- Horizontal Mermin–Peres operator assignment on `T_{r+3, c+3}`. -/
def torusHOp (i j : Nat) : Matrix (Fin 4) (Fin 4) Int :=
  if i = 0 ∧ j = 0 then merminPeresMat 2
  else if i = 0 ∧ 2 ≤ j then merminPeresMat 0
  else if i = 1 ∧ j = 1 then merminPeresMat 5
  else if i = 1 ∧ 2 ≤ j then merminPeresMat 4
  else if i = 2 ∧ j = 1 then merminPeresMat 8
  else if i = 2 ∧ 2 ≤ j then merminPeresMat 7
  else 1

/-- Vertical Mermin–Peres operator assignment on `T_{r+3, c+3}`. -/
def torusVOp (i j : Nat) : Matrix (Fin 4) (Fin 4) Int :=
  if j = 0 ∧ i = 0 then merminPeresMat 1
  else if j = 0 ∧ i = 1 then merminPeresMat 7
  else if j = 1 ∧ i = 1 then merminPeresMat 5
  else if j = 1 ∧ 2 ≤ i then merminPeresMat 2
  else if j = 2 ∧ i = 0 then merminPeresMat 3
  else if j = 2 ∧ 2 ≤ i then merminPeresMat 6
  else 1

/-- Combined edge operator map on `T_{r+3, c+3}` in `M_4(ℤ)`. -/
def torusEdgeOp (r c : Nat) (e : Fin (torusEdgeCount r c)) : Matrix (Fin 4) (Fin 4) Int :=
  if e.val < (r + 3) * (c + 3) then
    torusHOp (e.val / (c + 3)) (e.val % (c + 3))
  else
    let rel := e.val - (r + 3) * (c + 3)
    torusVOp (rel / (c + 3)) (rel % (c + 3))

/-- Evaluating `torusEdgeOp` on a horizontal edge `torusHEdge i j`. -/
private lemma torusEdgeOp_hEdge (r c : Nat) (i : Fin (r + 3)) (j : Fin (c + 3)) :
    torusEdgeOp r c (torusHEdge i j) = torusHOp i.val j.val := by
  have hlt : (torusHEdge i j).val < (r + 3) * (c + 3) := by
    dsimp [torusHEdge]
    have hi : i.val + 1 ≤ r + 3 := i.isLt
    calc i.val * (c + 3) + j.val < i.val * (c + 3) + (c + 3) := by omega
      _ = (i.val + 1) * (c + 3) := by ring
      _ ≤ (r + 3) * (c + 3) := Nat.mul_le_mul_right _ hi
  have hdiv : (i.val * (c + 3) + j.val) / (c + 3) = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * (c + 3) + j.val) % (c + 3) = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  unfold torusEdgeOp
  simp only [hlt, ↓reduceIte]
  change torusHOp ((i.val * (c + 3) + j.val) / (c + 3)) ((i.val * (c + 3) + j.val) % (c + 3)) = _
  rw [hdiv, hmod]

/-- Evaluating `torusEdgeOp` on a vertical edge `torusVEdge i j`. -/
private lemma torusEdgeOp_vEdge (r c : Nat) (i : Fin (r + 3)) (j : Fin (c + 3)) :
    torusEdgeOp r c (torusVEdge i j) = torusVOp i.val j.val := by
  have hnotlt : ¬ ((torusVEdge i j).val < (r + 3) * (c + 3)) := by dsimp [torusVEdge]; omega
  have hrel : (torusVEdge i j).val - (r + 3) * (c + 3) = i.val * (c + 3) + j.val := by
    dsimp [torusVEdge]; omega
  have hdiv : (i.val * (c + 3) + j.val) / (c + 3) = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * (c + 3) + j.val) % (c + 3) = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  unfold torusEdgeOp
  simp only [hnotlt, ↓reduceIte, hrel, hdiv, hmod]

/-- Finite `4 × 4` case-table verification of all local commutation and vertex product identities
for `torusHOp` / `torusVOp` (valid for ALL `r, c : Nat` by clamping coordinates `≥ 3` to `3`!). -/
private lemma torusOp_clamped_laws_decide :
    ∀ ic jc : Fin 4,
      let ip : Nat := match ic.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 2
      let jp : Nat := match jc.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 2
      let ms : List (Matrix (Fin 4) (Fin 4) Int) :=
        [torusHOp ic.val jp, torusVOp ip jc.val, torusVOp ic.val jc.val, torusHOp ic.val jc.val]
      (∀ A ∈ ms, ∀ B ∈ ms, A * B = B * A) ∧
      ms.prod = chargeSign Int (decide (ic.val = 2 ∧ jc.val = 1)) • (1 : Matrix (Fin 4) (Fin 4) Int) := by
  intro ic jc
  refine ⟨?_, ?_⟩
  · intro A hA B hB
    fin_cases ic <;> fin_cases jc <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA hB <;>
      rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;> decide
  · fin_cases ic <;> fin_cases jc <;> decide

/-- Clamping coordinates `≥ 3` preserves `torusHOp`. -/
private lemma torusHOp_clamp (i j : Nat) :
    torusHOp i j = torusHOp (min i 3) (min j 3) := by
  unfold torusHOp
  have hi0 : i = 0 ↔ min i 3 = 0 := by omega
  have hi1 : i = 1 ↔ min i 3 = 1 := by omega
  have hi2 : i = 2 ↔ min i 3 = 2 := by omega
  have hj0 : j = 0 ↔ min j 3 = 0 := by omega
  have hj1 : j = 1 ↔ min j 3 = 1 := by omega
  have hj2 : 2 ≤ j ↔ 2 ≤ min j 3 := by omega
  simp only [hi0, hi1, hi2, hj0, hj1, hj2]

/-- Clamping coordinates `≥ 3` preserves `torusVOp`. -/
private lemma torusVOp_clamp (i j : Nat) :
    torusVOp i j = torusVOp (min i 3) (min j 3) := by
  unfold torusVOp
  have hi0 : i = 0 ↔ min i 3 = 0 := by omega
  have hi1 : i = 1 ↔ min i 3 = 1 := by omega
  have hi2 : 2 ≤ i ↔ 2 ≤ min i 3 := by omega
  have hj0 : j = 0 ↔ min j 3 = 0 := by omega
  have hj1 : j = 1 ↔ min j 3 = 1 := by omega
  have hj2 : j = 2 ↔ min j 3 = 2 := by omega
  simp only [hi0, hi1, hi2, hj0, hj1, hj2]

/-- Clamped cyclic predecessor matches `torusHOp` / `torusVOp` behavior for all `N + 3`. -/
private lemma finPredMod_clamp {k : Nat} (x : Fin (k + 3)) :
    let xc := min x.val 3
    let xp := match xc with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 2
    ((finPredMod x).val = 0 ↔ xp = 0) ∧
    ((finPredMod x).val = 1 ↔ xp = 1) ∧
    (2 ≤ (finPredMod x).val ↔ 2 ≤ xp) := by
  unfold finPredMod
  have hx : x.val < k + 3 := x.isLt
  by_cases h0 : x.val = 0
  · simp [h0]
  · by_cases h1 : x.val = 1
    · simp [h1]
    · by_cases h2 : x.val = 2
      · simp [h2]
      · have h3 : 3 ≤ x.val := by omega
        have hmin : min x.val 3 = 3 := by omega
        have hpos : 0 < x.val := by omega
        simp [hmin, hpos]; omega

/-- **Uniform `M_4(ℤ)` `{0, ±1}` Quantum Operator Solution on EVERY Discrete 2D Torus
(`torusOpSolution r c`):**
for EVERY `r, c : Nat` (`R = r + 3 ≥ 3`, `C = c + 3 ≥ 3`), constructs an exact
`IntOperatorSolution 4 (torusGraph r c) (torusOddCharge r c)`. -/
def torusOpSolution (r c : Nat) :
    IntOperatorSolution 4 (torusGraph r c) (torusOddCharge r c) where
  op := torusEdgeOp r c
  entries_pm1 := fun e a b => by
    have hmp := mermin_peres_m4z_all_laws_decide.1
    unfold torusEdgeOp
    split_ifs
    · unfold torusHOp; split_ifs
      all_goals try exact hmp _ a b
      by_cases h : a = b <;> simp [Matrix.one_apply, h]
    · dsimp only; unfold torusVOp; split_ifs
      all_goals try exact hmp _ a b
      by_cases h : a = b <;> simp [Matrix.one_apply, h]
  symm := fun e => by
    have hmp := mermin_peres_m4z_all_laws_decide.2.1
    unfold torusEdgeOp
    split_ifs
    · unfold torusHOp; split_ifs <;> first | exact hmp _ | simp
    · dsimp only; unfold torusVOp; split_ifs <;> first | exact hmp _ | simp
  involution := fun e => by
    have hmp := mermin_peres_m4z_all_laws_decide.2.2.1
    unfold torusEdgeOp
    split_ifs
    · unfold torusHOp; split_ifs <;> first | exact hmp _ | simp
    · dsimp only; unfold torusVOp; split_ifs <;> first | exact hmp _ | simp
  local_comm := fun e₁ e₂ ⟨v, h1, h2⟩ => by
    let i : Fin (r + 3) := ⟨v.val / (c + 3), by
      have hv := v.isLt; unfold torusVertCount at hv
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)⟩
    let j : Fin (c + 3) := ⟨v.val % (c + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩
    let ic : Fin 4 := ⟨min i.val 3, by omega⟩
    let jc : Fin 4 := ⟨min j.val 3, by omega⟩
    have hpi := finPredMod_clamp i
    have hpj := finPredMod_clamp j
    have hlaw := (torusOp_clamped_laws_decide ic jc).1
    have hHpred : torusHOp i.val (finPredMod j).val =
        torusHOp ic.val (match jc.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 2) := by
      rw [torusHOp_clamp i.val (finPredMod j).val]
      unfold torusHOp
      dsimp only [ic, jc] at hpj ⊢
      have hmin0 : min (finPredMod j).val 3 = 0 ↔ (finPredMod j).val = 0 := by omega
      have hmin1 : min (finPredMod j).val 3 = 1 ↔ (finPredMod j).val = 1 := by omega
      have hmin2 : 2 ≤ min (finPredMod j).val 3 ↔ 2 ≤ (finPredMod j).val := by omega
      simp only [hmin0, hmin1, hmin2, hpj.1, hpj.2.1, hpj.2.2]
    have hVpred : torusVOp (finPredMod i).val j.val =
        torusVOp (match ic.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 2) jc.val := by
      rw [torusVOp_clamp (finPredMod i).val j.val]
      unfold torusVOp
      dsimp only [ic, jc] at hpi ⊢
      have hmin0 : min (finPredMod i).val 3 = 0 ↔ (finPredMod i).val = 0 := by omega
      have hmin1 : min (finPredMod i).val 3 = 1 ↔ (finPredMod i).val = 1 := by omega
      have hmin2 : 2 ≤ min (finPredMod i).val 3 ↔ 2 ≤ (finPredMod i).val := by omega
      simp only [hmin0, hmin1, hmin2, hpi.1, hpi.2.1, hpi.2.2]
    have hListEq : ((torusGraph r c).inc v).map (torusEdgeOp r c) =
        [torusHOp ic.val (match jc.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 2),
         torusVOp (match ic.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 2) jc.val,
         torusVOp ic.val jc.val,
         torusHOp ic.val jc.val] := by
      simp only [torusGraph, List.map_cons, List.map_nil]
      change [torusEdgeOp r c (torusHEdge i (finPredMod j)),
        torusEdgeOp r c (torusVEdge (finPredMod i) j),
        torusEdgeOp r c (torusVEdge i j),
        torusEdgeOp r c (torusHEdge i j)] = _
      rw [torusEdgeOp_hEdge, torusEdgeOp_vEdge, torusEdgeOp_vEdge, torusEdgeOp_hEdge,
        hHpred, hVpred, torusVOp_clamp i.val j.val, torusHOp_clamp i.val j.val]
    have hm1 : torusEdgeOp r c e₁ ∈ ((torusGraph r c).inc v).map (torusEdgeOp r c) :=
      List.mem_map_of_mem h1
    have hm2 : torusEdgeOp r c e₂ ∈ ((torusGraph r c).inc v).map (torusEdgeOp r c) :=
      List.mem_map_of_mem h2
    rw [hListEq] at hm1 hm2
    exact hlaw _ hm1 _ hm2
  vertex_eq := fun v => by
    let i : Fin (r + 3) := ⟨v.val / (c + 3), by
      have hv := v.isLt; unfold torusVertCount at hv
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)⟩
    let j : Fin (c + 3) := ⟨v.val % (c + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩
    let ic : Fin 4 := ⟨min i.val 3, by omega⟩
    let jc : Fin 4 := ⟨min j.val 3, by omega⟩
    have hpi := finPredMod_clamp i
    have hpj := finPredMod_clamp j
    have hlaw := (torusOp_clamped_laws_decide ic jc).2
    have hHpred : torusHOp i.val (finPredMod j).val =
        torusHOp ic.val (match jc.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 2) := by
      rw [torusHOp_clamp i.val (finPredMod j).val]
      unfold torusHOp
      dsimp only [ic, jc] at hpj ⊢
      have hmin0 : min (finPredMod j).val 3 = 0 ↔ (finPredMod j).val = 0 := by omega
      have hmin1 : min (finPredMod j).val 3 = 1 ↔ (finPredMod j).val = 1 := by omega
      have hmin2 : 2 ≤ min (finPredMod j).val 3 ↔ 2 ≤ (finPredMod j).val := by omega
      simp only [hmin0, hmin1, hmin2, hpj.1, hpj.2.1, hpj.2.2]
    have hVpred : torusVOp (finPredMod i).val j.val =
        torusVOp (match ic.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 2) jc.val := by
      rw [torusVOp_clamp (finPredMod i).val j.val]
      unfold torusVOp
      dsimp only [ic, jc] at hpi ⊢
      have hmin0 : min (finPredMod i).val 3 = 0 ↔ (finPredMod i).val = 0 := by omega
      have hmin1 : min (finPredMod i).val 3 = 1 ↔ (finPredMod i).val = 1 := by omega
      have hmin2 : 2 ≤ min (finPredMod i).val 3 ↔ 2 ≤ (finPredMod i).val := by omega
      simp only [hmin0, hmin1, hmin2, hpi.1, hpi.2.1, hpi.2.2]
    have hListEq : ((torusGraph r c).inc v).map (torusEdgeOp r c) =
        [torusHOp ic.val (match jc.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 2),
         torusVOp (match ic.val with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 2) jc.val,
         torusVOp ic.val jc.val,
         torusHOp ic.val jc.val] := by
      simp only [torusGraph, List.map_cons, List.map_nil]
      change [torusEdgeOp r c (torusHEdge i (finPredMod j)),
        torusEdgeOp r c (torusVEdge (finPredMod i) j),
        torusEdgeOp r c (torusVEdge i j),
        torusEdgeOp r c (torusHEdge i j)] = _
      rw [torusEdgeOp_hEdge, torusEdgeOp_vEdge, torusEdgeOp_vEdge, torusEdgeOp_hEdge,
        hHpred, hVpred, torusVOp_clamp i.val j.val, torusHOp_clamp i.val j.val]
    rw [hListEq, hlaw]
    have hch : decide (ic.val = 2 ∧ jc.val = 1) = torusOddCharge r c v := by
      unfold torusOddCharge
      dsimp only [ic, jc, i, j]
      have hi2 : min (v.val / (c + 3)) 3 = 2 ↔ v.val / (c + 3) = 2 := by omega
      have hj1 : min (v.val % (c + 3)) 3 = 1 ↔ v.val % (c + 3) = 1 := by omega
      simp [hi2, hj1]
    rw [hch]

/-- **Unconditional `LocalComm-NCFormula-IPS` Impossibility on EVERY Discrete 2D Torus
(`torus_localComm_impossible`):**
for EVERY `r, c : Nat` (`R = r + 3 ≥ 3`, `C = c + 3 ≥ 3`) and EVERY field `F`, NO
`LocalCommNCIPSProof F (torusGraph r c) (torusOddCharge r c)` of ANY size exists! -/
theorem torus_localComm_impossible (F : Type*) [Field F] (r c : Nat) :
    IsEmpty (LocalCommNCIPSProof F (torusGraph r c) (torusOddCharge r c)) :=
  localCommNCIPS_empty_of_intOpSol F (by decide : 0 < 4) (torusOpSolution r c)

/-! ## Section 4: Global `NCFormula-IPS` vs `LocalComm` — Non-Local Commutators Indispensable -/

/-- **Global-Commutator `NCFormula-IPS` Proof (`GlobalCommNCIPSProof F G b`):**
identical to `LocalCommNCIPSProof F G b` EXCEPT that `commPairs` may contain arbitrary (non-local)
commutator pairs `[X_i, X_j]` across the entire graph `G`. -/
structure GlobalCommNCIPSProof (F : Type*) [Field F] {n m : Nat}
    (G : ConstraintGraph n m) (b : Fin m → Bool) : Type _ where
  -- Unrestricted list of commutator pairs `[X_i, X_j]`.
  commPairs : List (Fin n × Fin n)
  -- Non-commutative formula certificate `C(X, y, z, w)`.
  cert : NCFormula F (n + m + n + commPairs.length)
  -- Formal identity `C(X, 0, 0, 0) = 0` in `NCPoly F n`.
  zero_eq : (substFormula (localCommZeroSubst F n m commPairs.length) cert).evalFormal = 0
  -- Formal identity `C(X, vertices, involutions, globalComm) - 1 = 0` in `NCPoly F n`.
  one_eq : ((substFormula (localCommAxiomSubst F G b commPairs) cert).sub .one).evalFormal = 0

/-- Syntactic size of a `GlobalCommNCIPSProof`. -/
def GlobalCommNCIPSProof.size {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m}
    {b : Fin m → Bool} (π : GlobalCommNCIPSProof F G b) : Nat :=
  π.cert.size + π.commPairs.length

/-- Every `LocalCommNCIPSProof` embeds trivially into `GlobalCommNCIPSProof` with identical size. -/
def LocalCommNCIPSProof.toGlobal {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m}
    {b : Fin m → Bool} (π : LocalCommNCIPSProof F G b) : GlobalCommNCIPSProof F G b where
  commPairs := π.commPairs
  cert := π.cert
  zero_eq := π.zero_eq
  one_eq := π.one_eq

/-- List of ALL ordered variable pairs `(i, j) : Fin n × Fin n` (`length = n * n`). -/
def allVarPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)

/-- Exact length of `allVarPairs n` is `n * n`. -/
lemma length_allVarPairs (n : Nat) : (allVarPairs n).length = n * n := by
  unfold allVarPairs
  rw [List.length_flatMap]
  have hmap : ((List.finRange n).map fun i => ((List.finRange n).map fun j => (i, j)).length) =
      List.replicate n n := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Global ideal derivation over `allVarPairs n` (same machinery as `LocalIdealDer`, without the
locality predicate on `commPairs`). -/
structure GlobalIdealDer (F : Type*) [Field F] {n m : Nat}
    (G : ConstraintGraph n m) (b : Fin m → Bool) (target : NCPoly F n) : Type _ where
  -- Formula certificate over base + vertex + involution + all `n^2` commutator slots.
  cert : NCFormula F (n + m + n + (allVarPairs n).length)
  -- Zero-substitution identity `cert(X, 0, 0, 0) = 0`.
  zero_eq : (substFormula (localCommZeroSubst F n m (allVarPairs n).length) cert).evalFormal = 0
  -- Axiom-substitution identity `cert(X, vertices, involutions, allComm) = target`.
  axiom_eq : (substFormula (localCommAxiomSubst F G b (allVarPairs n)) cert).evalFormal = target

namespace GlobalIdealDer

/-- Zero global derivation (`size = 1`). -/
def zero {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool} :
    GlobalIdealDer F G b 0 where
  cert := .const 0
  zero_eq := by simp [substFormula, NCFormula.evalFormal]
  axiom_eq := by simp [substFormula, NCFormula.evalFormal]

/-- Rewrite target polynomial along equality. -/
def castTarget {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {t₁ t₂ : NCPoly F n} (h : t₁ = t₂) (d : GlobalIdealDer F G b t₁) : GlobalIdealDer F G b t₂ where
  cert := d.cert
  zero_eq := d.zero_eq
  axiom_eq := h ▸ d.axiom_eq

/-- Vertex axiom (`size = 1`). -/
def vertex {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (v : Fin m) :
    GlobalIdealDer F G b (((G.inc v).map (ncX (R := F))).prod - ncC (chargeSign F (b v))) where
  cert := .var ⟨n + v.val, by omega⟩
  zero_eq := by
    have h1 : ¬ (n + v.val < n) := by omega
    simp [substFormula, localCommZeroSubst, h1, NCFormula.evalFormal]
  axiom_eq := by
    have h1 : ¬ (n + v.val < n) := by omega
    have h2 : n + v.val < n + m := by omega
    have hsub : n + v.val - n = v.val := by omega
    simp [substFormula, localCommAxiomSubst, h1, h2, hsub]

/-- Involution axiom `X_e * X_e - 1` (`size = 1`). -/
def involution {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (e : Fin n) : GlobalIdealDer F G b (ncX e * ncX e - 1) where
  cert := .var ⟨n + m + e.val, by omega⟩
  zero_eq := by
    have h1 : ¬ (n + m + e.val < n) := by omega
    simp [substFormula, localCommZeroSubst, h1, NCFormula.evalFormal]
  axiom_eq := by
    have h1 : ¬ (n + m + e.val < n) := by omega
    have h2 : ¬ (n + m + e.val < n + m) := by omega
    have h3 : n + m + e.val < n + m + n := by omega
    have hsub : n + m + e.val - (n + m) = e.val := by omega
    simp [substFormula, localCommAxiomSubst, h1, h2, h3, hsub]

/-- Arbitrary (possibly non-local!) commutator `X_i * X_j - X_j * X_i` (`size = 1`). -/
noncomputable def comm {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m}
    {b : Fin m → Bool} (i j : Fin n) : GlobalIdealDer F G b (ncX i * ncX j - ncX j * ncX i) :=
  have hmem : (i, j) ∈ allVarPairs n := by
    unfold allVarPairs
    rw [List.mem_flatMap]
    refine ⟨i, List.mem_finRange i, ?_⟩
    rw [List.mem_map]
    exact ⟨j, List.mem_finRange j, rfl⟩
  let P := allVarPairs n
  let k := Classical.choose (List.mem_iff_getElem.mp hmem)
  have hk : ∃ h : k < P.length, P[k]'h = (i, j) :=
    Classical.choose_spec (List.mem_iff_getElem.mp hmem)
  have hkl : k < P.length := hk.1
  have hkeq : P[k]'hkl = (i, j) := hk.2
  { cert := .var ⟨n + m + n + k, by dsimp only [P] at hkl; omega⟩
    zero_eq := by
      have h1 : ¬ (n + m + n + k < n) := by omega
      simp [substFormula, localCommZeroSubst, h1, NCFormula.evalFormal]
    axiom_eq := by
      have h1 : ¬ (n + m + n + k < n) := by omega
      have h2 : ¬ (n + m + n + k < n + m) := by omega
      have h3 : ¬ (n + m + n + k < n + m + n) := by omega
      have hsub : n + m + n + k - (n + m + n) = k := by omega
      have hget : P[n + m + n + k - (n + m + n)]'(by omega) = (i, j) := by
        simpa only [hsub] using hkeq
      simp only [substFormula, localCommAxiomSubst, h1, h2, h3, ↓reduceDIte]
      change (commAxiomPoly (R := F) (P[n + m + n + k - (n + m + n)]'(by omega)).1
        (P[n + m + n + k - (n + m + n)]'(by omega)).2).evalFormal = _
      rw [hget, evalFormal_commAxiomPoly_local] }

/-- Addition of global derivations (`size = d₁.cert.size + d₂.cert.size + 1`). -/
def add {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {t₁ t₂ : NCPoly F n} (d₁ : GlobalIdealDer F G b t₁) (d₂ : GlobalIdealDer F G b t₂) :
    GlobalIdealDer F G b (t₁ + t₂) where
  cert := .add d₁.cert d₂.cert
  zero_eq := by simp [substFormula, NCFormula.evalFormal, d₁.zero_eq, d₂.zero_eq]
  axiom_eq := by simp [substFormula, NCFormula.evalFormal, d₁.axiom_eq, d₂.axiom_eq]

/-- Scalar multiplication (`size = d.cert.size + 2`). -/
def smul {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {t : NCPoly F n} (c : F) (d : GlobalIdealDer F G b t) : GlobalIdealDer F G b (ncC c * t) where
  cert := .mul (.const c) d.cert
  zero_eq := by simp [substFormula, NCFormula.evalFormal, d.zero_eq]
  axiom_eq := by simp [substFormula, NCFormula.evalFormal, d.axiom_eq]

/-- Left multiplication by a base formula `U`. -/
def mulLeft {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {t : NCPoly F n} (U : NCFormula F n) (d : GlobalIdealDer F G b t) :
    GlobalIdealDer F G b (U.evalFormal * t) where
  cert := .mul (LocalIdealDer.liftBase U) d.cert
  zero_eq := by simp only [substFormula, NCFormula.evalFormal, d.zero_eq, mul_zero]
  axiom_eq := by
    rw [substFormula, NCFormula.evalFormal, LocalIdealDer.evalFormal_axiomSubst_liftBase, d.axiom_eq]

/-- Right multiplication by a base formula `V`. -/
def mulRight {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {t : NCPoly F n} (d : GlobalIdealDer F G b t) (V : NCFormula F n) :
    GlobalIdealDer F G b (t * V.evalFormal) where
  cert := .mul d.cert (LocalIdealDer.liftBase V)
  zero_eq := by simp only [substFormula, NCFormula.evalFormal, d.zero_eq, zero_mul]
  axiom_eq := by
    rw [substFormula, NCFormula.evalFormal, LocalIdealDer.evalFormal_axiomSubst_liftBase, d.axiom_eq]

/-- Convert a global derivation of `1` to `GlobalCommNCIPSProof F G b`. -/
def toProof {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (d : GlobalIdealDer F G b 1) : GlobalCommNCIPSProof F G b where
  commPairs := allVarPairs n
  cert := d.cert
  zero_eq := d.zero_eq
  one_eq := by simp only [NCFormula.evalFormal_sub, NCFormula.evalFormal_one, d.axiom_eq, sub_self]

/-- Pull a single variable `a` from the front past `pre` and cancel it with a matching `a`:
derives `X_a * varProd (pre ++ a :: suf) - varProd (pre ++ suf)` using global commutators and one
involution, with size `≤ 4 * (pre.length + suf.length + 1)^2 + 10`. -/
noncomputable def pullAndCancel {F : Type*} [Field F] {n m : Nat}
    {G : ConstraintGraph n m} {b : Fin m → Bool} (a : Fin n) :
    (pre suf : List (Fin n)) →
    GlobalIdealDer F G b
      (ncX a * (LocalIdealDer.varProd F (pre ++ a :: suf)).evalFormal -
        (LocalIdealDer.varProd F (pre ++ suf)).evalFormal)
  | [], suf =>
    castTarget (by
      simp only [List.nil_append, LocalIdealDer.evalFormal_varProd, List.map_cons, List.prod_cons]
      noncomm_ring) (mulRight (involution a) (LocalIdealDer.varProd F suf))
  | x :: pre', suf =>
    let dSwap := mulRight (comm (F := F) (G := G) (b := b) a x)
      (LocalIdealDer.varProd F (pre' ++ a :: suf))
    let dRest := mulLeft (.var x) (pullAndCancel a pre' suf)
    castTarget (by
      simp only [List.cons_append, LocalIdealDer.evalFormal_varProd, List.map_cons, List.prod_cons,
        NCFormula.evalFormal]
      noncomm_ring) (add dSwap dRest)

/-- Size bound for `pullAndCancel`: linear in `|pre| * (|pre| + |suf| + 1)`. -/
lemma size_pullAndCancel_le {F : Type*} [Field F] {n m : Nat}
    {G : ConstraintGraph n m} {b : Fin m → Bool} (a : Fin n) (pre suf : List (Fin n)) :
    (pullAndCancel (F := F) (G := G) (b := b) a pre suf).cert.size ≤
      (pre.length + 1) * (2 * (pre.length + suf.length) + 8) := by
  induction pre with
  | nil =>
    have hs := LocalIdealDer.size_varProd_le F suf
    simp only [pullAndCancel, castTarget, mulRight, involution, LocalIdealDer.liftBase,
      NCFormula.size, NCFormula.size_mapVars, List.length_nil, Nat.zero_add, Nat.one_mul]
    omega
  | cons x rest ih =>
    have hs := LocalIdealDer.size_varProd_le F (rest ++ a :: suf)
    simp only [List.length_append, List.length_cons] at hs
    have hcomm_sz : (comm (F := F) (G := G) (b := b) a x).cert.size = 1 := by
      dsimp only [comm, NCFormula.size]
    simp only [pullAndCancel, castTarget, add, mulRight, mulLeft, LocalIdealDer.liftBase,
      NCFormula.size, NCFormula.size_mapVars, hcomm_sz, List.length_cons]
    nlinarith

/-- Reduce any word `es` where every variable appears an even number of times to `1` in
`GlobalIdealDer F G b`, with explicit polynomial size `≤ 2 * (es.length + 1)^3`. -/
noncomputable def reduceEvenWord {F : Type*} [Field F] {n m : Nat}
    {G : ConstraintGraph n m} {b : Fin m → Bool}
    (es : List (Fin n)) (heven : ∀ e : Fin n, es.count e % 2 = 0) :
    GlobalIdealDer F G b ((LocalIdealDer.varProd F es).evalFormal - 1) :=
  match es, heven with
  | [], _ =>
    castTarget (by simp [LocalIdealDer.evalFormal_varProd]) zero
  | a :: rest, heven =>
    have ha_in : a ∈ rest := by
      have hc := heven a
      rw [List.count_cons_self] at hc
      exact List.count_pos_iff.mp (by omega)
    let split := Classical.choose (List.mem_iff_append.mp ha_in)
    have hsplit : ∃ suf, rest = split ++ a :: suf := Classical.choose_spec (List.mem_iff_append.mp ha_in)
    let suf := Classical.choose hsplit
    have hrest : rest = split ++ a :: suf := Classical.choose_spec hsplit
    have hlen_lt : (split ++ suf).length < (a :: rest).length := by
      have hr : rest.length = split.length + suf.length + 1 := by
        rw [hrest, List.length_append, List.length_cons]; omega
      simp only [List.length_append, List.length_cons]; omega
    have heven' : ∀ e : Fin n, (split ++ suf).count e % 2 = 0 := by
      intro e
      have hc := heven e
      rw [hrest, List.count_cons, List.count_append, List.count_cons] at hc
      rw [List.count_append]
      by_cases h : a = e
      · subst h; simp only [beq_self_eq_true, ↓reduceIte] at hc; omega
      · have hne : (a == e) = false := beq_false_of_ne h
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc; exact hc
    let d1 := pullAndCancel (F := F) (G := G) (b := b) a split suf
    let d2 := reduceEvenWord (split ++ suf) heven'
    castTarget (by
      rw [hrest]
      simp only [LocalIdealDer.evalFormal_varProd, List.map_cons, List.prod_cons]
      noncomm_ring) (add d1 d2)
termination_by es.length
decreasing_by exact hlen_lt

/-- Cubic size bound `(es.length + 1)^3 * 4` for `reduceEvenWord`. -/
lemma size_reduceEvenWord_le {F : Type*} [Field F] {n m : Nat}
    {G : ConstraintGraph n m} {b : Fin m → Bool}
    (es : List (Fin n)) (heven : ∀ e : Fin n, es.count e % 2 = 0) :
    (reduceEvenWord (F := F) (G := G) (b := b) es heven).cert.size ≤
      (es.length + 1) ^ 3 * 4 := by
  suffices ∀ L (es : List (Fin n)), es.length ≤ L → (heven : ∀ e, es.count e % 2 = 0) →
      (reduceEvenWord (F := F) (G := G) (b := b) es heven).cert.size ≤ (L + 1) ^ 3 * 4 by
    exact this es.length es (le_refl _) heven
  intro L
  induction L with
  | zero =>
    intro es hlen heven
    cases es with
    | nil =>
      rw [reduceEvenWord]
      simp [castTarget, zero, NCFormula.size]
    | cons _ _ => simp at hlen
  | succ L ih =>
    intro es hlen heven
    cases es with
    | nil =>
      rw [reduceEvenWord]
      simp only [castTarget, zero, NCFormula.size]
      have h1 : 1 ≤ (L + 1 + 1) ^ 3 := Nat.one_le_pow 3 (L + 1 + 1) (by omega)
      omega
    | cons a rest =>
      rw [reduceEvenWord]
      simp only [castTarget, add, NCFormula.size]
      have ha_in : a ∈ rest := by
        have hc := heven a; rw [List.count_cons_self] at hc
        exact List.count_pos_iff.mp (by omega)
      let split := Classical.choose (List.mem_iff_append.mp ha_in)
      have hsplit : ∃ suf, rest = split ++ a :: suf :=
        Classical.choose_spec (List.mem_iff_append.mp ha_in)
      let suf := Classical.choose hsplit
      have hrest : rest = split ++ a :: suf := Classical.choose_spec hsplit
      have hlen_ss : (split ++ suf).length ≤ L := by
        have hr : rest.length = split.length + suf.length + 1 := by
          rw [hrest, List.length_append, List.length_cons]; omega
        simp only [List.length_cons] at hlen
        simp only [List.length_append]; omega
      have h1 := size_pullAndCancel_le (F := F) (G := G) (b := b) a split suf
      have heven' : ∀ e : Fin n, (split ++ suf).count e % 2 = 0 := by
        intro e; have hc := heven e
        rw [hrest, List.count_cons, List.count_append, List.count_cons] at hc
        rw [List.count_append]
        by_cases h : a = e
        · subst h; simp only [beq_self_eq_true, ↓reduceIte] at hc; omega
        · have hne : (a == e) = false := beq_false_of_ne h
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc; exact hc
      have h2 := ih (split ++ suf) hlen_ss heven'
      have hsp_le : split.length + suf.length ≤ L := by
        simpa [List.length_append] using hlen_ss
      have hstep_le : (split.length + 1) * (2 * (split.length + suf.length) + 8) ≤
          (L + 1) * (2 * L + 8) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hcube : (L + 1) * (2 * L + 8) + (L + 1) ^ 3 * 4 + 1 ≤ (L + 1 + 1) ^ 3 * 4 := by
        nlinarith
      change (pullAndCancel (F := F) (G := G) (b := b) a split suf).cert.size +
          (reduceEvenWord (F := F) (G := G) (b := b) (split ++ suf) heven').cert.size + 1 ≤ _
      exact le_trans (by omega) hcube

/-- Derive `(∏_{v ∈ vs} ∏_{e ∈ inc v} X_e) - ∏_{v ∈ vs} chargeSign F (b v)` in `GlobalIdealDer`. -/
noncomputable def prodVertexAxioms {F : Type*} [Field F] {n m : Nat}
    {G : ConstraintGraph n m} {b : Fin m → Bool} :
    (vs : List (Fin m)) →
    GlobalIdealDer F G b
      ((LocalIdealDer.varProd F (vs.flatMap G.inc)).evalFormal -
        ncC (chargeSign F (xorBools (vs.map b))))
  | [] =>
    castTarget (by simp [LocalIdealDer.evalFormal_varProd, xorBools, chargeSign]) zero
  | v :: rest =>
    let d1 := mulRight (vertex v) (LocalIdealDer.varProd F (rest.flatMap G.inc))
    let d2 := smul (chargeSign F (b v)) (prodVertexAxioms rest)
    castTarget (by
      simp only [List.flatMap_cons, LocalIdealDer.evalFormal_varProd, List.map_append,
        List.prod_append, List.map_cons, xorBools, chargeSign_xor, map_mul]
      noncomm_ring) (add d1 d2)

/-- Size bound for `prodVertexAxioms`: at most `vs.length * (2 * totalLen + 6) + 1`. -/
lemma size_prodVertexAxioms_le {F : Type*} [Field F] {n m : Nat}
    {G : ConstraintGraph n m} {b : Fin m → Bool} (vs : List (Fin m)) :
    (prodVertexAxioms (F := F) (G := G) (b := b) vs).cert.size ≤
      vs.length * (2 * (vs.flatMap G.inc).length + 6) + 1 := by
  induction vs with
  | nil => simp [prodVertexAxioms, castTarget, zero, NCFormula.size]
  | cons v rest ih =>
    have hv := LocalIdealDer.size_varProd_le F (rest.flatMap G.inc)
    simp only [prodVertexAxioms, castTarget, add, mulRight, smul, vertex, LocalIdealDer.liftBase,
      NCFormula.size, NCFormula.size_mapVars, List.length_cons, List.flatMap_cons,
      List.length_append]
    have hmono : rest.length * (2 * (rest.flatMap G.inc).length + 6) ≤
        rest.length * (2 * ((G.inc v).length + (rest.flatMap G.inc).length) + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith

end GlobalIdealDer

/-- **Polynomial-Size Global-Commutator `NCFormula-IPS` Refutation on EVERY Odd-Charge Graph
(`globalCommNCIPS_of_even_edge_incidence`):**
for EVERY `EvenEdgeIncidence` graph `G` (planar OR non-planar: `K_{3,3}`, `K_5`, `T_{R,C}`!), EVERY
field `F` with `(2 : F) ≠ 0`, and EVERY odd charge `b`, constructs a polynomial-size
`GlobalCommNCIPSProof F G b`! -/
noncomputable def globalCommNCIPS_of_even_edge_incidence {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {n m : Nat} (G : ConstraintGraph n m) (b : Fin m → Bool)
    (heven : EvenEdgeIncidence G) (hodd : totalCharge b = true) :
    GlobalCommNCIPSProof F G b :=
  let allEdges := (List.finRange m).flatMap G.inc
  have hall_even : ∀ e : Fin n, allEdges.count e % 2 = 0 := by
    intro e
    have hcount : allEdges.count e = edgeMultiplicity G e := by
      unfold allEdges edgeMultiplicity
      have haux : ∀ vs : List (Fin m), (vs.flatMap G.inc).count e =
          (vs.map fun v => (G.inc v).count e).sum := by
        intro vs; induction vs with
        | nil => simp
        | cons v rest ih => simp [List.flatMap_cons, List.count_append, ih]
      exact haux (List.finRange m)
    rw [hcount]
    exact heven e
  let dV := GlobalIdealDer.prodVertexAxioms (F := F) (G := G) (b := b) (List.finRange m)
  let dE := GlobalIdealDer.reduceEvenWord (F := F) (G := G) (b := b) allEdges hall_even
  -- `dV` derives `W - (-1) = W + 1`; `dE` derives `W - 1`; so `dV - dE` derives `2`!
  let dNegE : GlobalIdealDer F G b (-( (LocalIdealDer.varProd F allEdges).evalFormal - 1)) :=
    GlobalIdealDer.castTarget (by simp) (GlobalIdealDer.smul (-1 : F) dE)
  let dTwo : GlobalIdealDer F G b (ncC (2 : F)) :=
    GlobalIdealDer.castTarget (by
      have hch : xorBools ((List.finRange m).map b) = true := hodd
      rw [hch]
      have h2c : (ncC (2 : F) : NCPoly F n) = 1 + 1 := by
        rw [← one_add_one_eq_two, map_add, map_one]
      simp only [chargeSign, ↓reduceIte, map_neg, map_one, sub_neg_eq_add, h2c]
      noncomm_ring) (GlobalIdealDer.add dV dNegE)
  let dOne : GlobalIdealDer F G b 1 :=
    GlobalIdealDer.castTarget (by rw [← map_mul, inv_mul_cancel₀ h2, map_one])
      (GlobalIdealDer.smul (2 : F)⁻¹ dTwo)
  dOne.toProof

/-- Explicit polynomial size bound for `globalCommNCIPS_of_even_edge_incidence`:
at most `4 * (L + 1)^3 + m * (2 * L + 6) + n^2 + 10`, where `L = ((List.finRange m).flatMap G.inc).length`. -/
theorem size_globalCommNCIPS_of_even_edge_incidence {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {n m : Nat} (G : ConstraintGraph n m) (b : Fin m → Bool)
    (heven : EvenEdgeIncidence G) (hodd : totalCharge b = true) :
    let L := ((List.finRange m).flatMap G.inc).length
    (globalCommNCIPS_of_even_edge_incidence h2 G b heven hodd).size ≤
      4 * (L + 1) ^ 3 + m * (2 * L + 6) + n * n + 10 := by
  intro L
  have h1 := GlobalIdealDer.size_prodVertexAxioms_le (F := F) (G := G) (b := b) (List.finRange m)
  have h2' := GlobalIdealDer.size_reduceEvenWord_le (F := F) (G := G) (b := b)
    ((List.finRange m).flatMap G.inc) (by
      intro e
      have haux : ∀ vs : List (Fin m), (vs.flatMap G.inc).count e =
          (vs.map fun v => (G.inc v).count e).sum := by
        intro vs; induction vs with
        | nil => simp
        | cons v rest ih => simp [List.flatMap_cons, List.count_append, ih]
      rw [haux]; exact heven e)
  have hpairs := length_allVarPairs n
  simp only [List.length_finRange] at h1
  dsimp only [globalCommNCIPS_of_even_edge_incidence, GlobalCommNCIPSProof.size,
    GlobalIdealDer.toProof, GlobalIdealDer.castTarget, GlobalIdealDer.smul,
    GlobalIdealDer.add, NCFormula.size]
  have h2'' : (GlobalIdealDer.reduceEvenWord (F := F) (G := G) (b := b)
      ((List.finRange m).flatMap G.inc) _).cert.size ≤ (L + 1) ^ 3 * 4 := h2'
  dsimp only [L] at h1 h2'' ⊢
  omega

/-- **Capstone Theorem 2 (`nonlocal_commutators_indispensable_capstone`):**
establishes the infinite quantum-vs-local separation and indispensability of non-local commutators
on non-planar `K_{3,3}`, `K_5`, and every `(r + 3) × (c + 3)` discrete 2D torus over EVERY field
`F` with `(2 : F) ≠ 0`, directly contrasted with `O(m)` additive `𝔽₂` RREF and polynomial-size
global-commutator `NCFormula-IPS`:
1. **`K_{3,3}` Mermin–Peres (`M_4(ℤ)` `{0, ±1}`):** `IsEmpty (LocalCommNCIPSProof F k33Graph k33Charge)`
   yet `GlobalCommNCIPSProof F k33Graph k33Charge` AND `6`-row `F2RREFRefutation` exist, while
   classical value satisfies `ω_c ≤ 8/9 < 1 = ω_q`;
2. **`K_5` Arkhipov Pentagram (`M_8(ℤ)` `{0, ±1}`):** `IsEmpty (LocalCommNCIPSProof F k5Graph k5Charge)`
   yet `GlobalCommNCIPSProof F k5Graph k5Charge` AND `5`-row `F2RREFRefutation` exist;
3. **Every Discrete 2D Torus `T_{r+3, c+3}` (`M_4(ℤ)` `{0, ±1}`):**
   `IsEmpty (LocalCommNCIPSProof F (torusGraph r c) (torusOddCharge r c))` for ALL `r, c : Nat`! -/
theorem nonlocal_commutators_indispensable_capstone :
    (∀ (F : Type*) [Field F],
      IsEmpty (LocalCommNCIPSProof F k33Graph k33Charge) ∧
      IsEmpty (LocalCommNCIPSProof F k5Graph k5Charge) ∧
      (∀ r c : Nat, IsEmpty (LocalCommNCIPSProof F (torusGraph r c) (torusOddCharge r c)))) ∧
    (∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
      Nonempty (GlobalCommNCIPSProof F k33Graph k33Charge) ∧
      Nonempty (GlobalCommNCIPSProof F k5Graph k5Charge)) ∧
    ((f2_rref_linear_refutation k33Graph_evenEdgeIncidence totalCharge_k33Charge).size = 6 ∧
     (f2_rref_linear_refutation k5Graph_evenEdgeIncidence totalCharge_k5Charge).size = 5) ∧
    (∀ (R C : Fin 3 → Fin 3 → Bool),
      (∀ r : Fin 3, xor (xor (R r 0) (R r 1)) (R r 2) = false) →
      xor (xor (C 0 0) (C 1 0)) (C 2 0) = false →
      xor (xor (C 0 1) (C 1 1)) (C 2 1) = false →
      xor (xor (C 0 2) (C 1 2)) (C 2 2) = true →
      (Finset.univ.filter fun p : Fin 3 × Fin 3 => R p.1 p.2 = C p.1 p.2).card ≤ 8) :=
  ⟨fun F _ => ⟨k33_localComm_impossible F, k5_localComm_impossible F,
      fun r c => torus_localComm_impossible F r c⟩,
   fun _ _ h2 =>
     ⟨⟨globalCommNCIPS_of_even_edge_incidence h2 k33Graph k33Charge
         k33Graph_evenEdgeIncidence totalCharge_k33Charge⟩,
      ⟨globalCommNCIPS_of_even_edge_incidence h2 k5Graph k5Charge
         k5Graph_evenEdgeIncidence totalCharge_k5Charge⟩⟩,
   ⟨size_f2_rref_linear_refutation k33Graph_evenEdgeIncidence totalCharge_k33Charge,
    size_f2_rref_linear_refutation k5Graph_evenEdgeIncidence totalCharge_k5Charge⟩,
   mermin_peres_classical_le_eight_ninths⟩

end PNP.ArkhipovMerminPeresNonPlanarLB
