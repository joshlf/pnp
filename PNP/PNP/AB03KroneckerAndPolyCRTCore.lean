/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Agrawal–Biswas (2003): Multivariate Arithmetic Circuits, Kronecker Substitution, and Polynomial CRT

This module establishes the first algebraic core of Manindra Agrawal and Somenath Biswas,
*"Primality and Identity Testing via Chinese Remaindering"*, *Journal of the ACM* **50**(4):429–443
(2003), `doi:10.1145/792538.792540` (conference version: *40th Annual IEEE Symposium on Foundations
of Computer Science (FOCS '99)*, pp. 202–208, `doi:10.1109/sffcs.1999.814592`).

## Main Components

1. **Unrestricted-depth arithmetic circuit DAGs (`Section 1`).** Defines acyclic multi-fan-out
   arithmetic circuit DAGs `ArithCircuitDAG` and rooted circuits `ArithCircuit` over an arbitrary
   commutative ring `R` in `n` variables (`input`, `const`, `add`, `sub`, `mul`), generic ring
   evaluation `evalDAG`, formal multivariate polynomial semantics `evalPoly`, and a linear-size
   repeated-squaring DAG family `iterSqCircuit` achieving exponential degree `2 ^ k` in `k + 1`
   gates.
2. **Syntactic degree bounds (`Section 2`).** Defines per-variable syntactic degree bounds
   `varDegBound` and total syntactic degree bounds `totalDegBound`, proving that every formal
   polynomial computed by a circuit satisfies `degreeOf i ≤ varDegBound i` and
   `totalDegree ≤ totalDegBound`.
3. **Exact base-`D` Kronecker bijection (`Section 3`).** Defines the base-`D` exponent packing
   `kroneckerExp`, its inverse digit decoder `kroneckerDecode`, and the ring homomorphism
   `kroneckerMap D : MvPolynomial (Fin n) R →+* Polynomial R` sending `X_i ↦ X^(D^i)`. Proves exact
   coefficient preservation (`kroneckerMap_coeff_eq`), the strict degree bound
   `kroneckerMap_natDegree_lt`, and **Key Theorem 1 (`ab03_kronecker_univariate_nonvanishing`)**:
   over *any* commutative ring `R` (with zero field-size hypothesis, including `ZMod 2`),
   `P ≠ 0 ↔ kroneckerMap D P ≠ 0` whenever every variable has degree `< D`.
4. **Fast modular polynomial evaluation and the polynomial CRT bound (`Section 4`).** Proves full
   congruence laws for `Polynomial.modByMonic`, defines repeated-squaring modular exponentiation
   `powModPoly` and gate-by-gate modular circuit evaluation `evalModPoly C D Q`, proves
   `ab03_evalModPoly_correct` (`evalModPoly C D Q = (kroneckerMap D (evalPoly C)) %ₘ Q`), verifies
   that all intermediate wires stay at degree `< deg(Q)` with an explicit operation bound
   `O((n · log D + |C|) · deg(Q)^2)`, and proves **Key Theorem 2
   (`ab03_poly_crt_bad_moduli_bound`)**: across any pairwise coprime family of moduli of degree
   `≥ r`, at most `⌊deg(f) / r⌋` moduli can divide a nonzero univariate polynomial `f`.
-/

namespace PNP.AB03

open Polynomial
open scoped BigOperators

/-! ## Section 1: Unrestricted-Depth Multivariate Arithmetic Circuit DAGs -/

/-- A single gate in an unrestricted-depth arithmetic circuit DAG over ring `R` in `n` variables,
placed at wire index `k`. Referencing indices in `Fin k` structurally enforces acyclicity while
permitting arbitrary fan-out and arbitrary multiplicative depth. -/
inductive ArithGate (R : Type) (n : ℕ) (k : ℕ) : Type where
  -- Input wire reading variable `x_i`.
  | input (i : Fin n) : ArithGate R n k
  -- Constant wire outputting scalar `c : R`.
  | const (c : R) : ArithGate R n k
  -- Addition gate summing wires `u` and `v`.
  | add (u v : Fin k) : ArithGate R n k
  -- Subtraction gate taking the difference of wires `u` and `v`.
  | sub (u v : Fin k) : ArithGate R n k
  -- Multiplication gate multiplying wires `u` and `v`.
  | mul (u v : Fin k) : ArithGate R n k

/-- An acyclic arithmetic circuit DAG over `R` in `n` variables with `s` wires, built by appending
one gate at a time. Each gate may reuse any previously defined wire arbitrarily many times. -/
inductive ArithCircuitDAG (R : Type) (n : ℕ) : ℕ → Type where
  -- The empty DAG with `0` wires.
  | empty : ArithCircuitDAG R n 0
  -- Appends one gate `g` to an `s`-wire DAG, producing wire index `s`.
  | snoc {s : ℕ} (prev : ArithCircuitDAG R n s) (g : ArithGate R n s) :
      ArithCircuitDAG R n (s + 1)

/-- A rooted unrestricted-depth arithmetic circuit over `R` in `n` variables: a DAG of `size` wires
together with a designated output wire `out`. -/
structure ArithCircuit (R : Type) (n : ℕ) : Type where
  -- Total number of gates (wires) in the circuit DAG.
  size : ℕ
  -- Underlying acyclic gate sequence.
  dag : ArithCircuitDAG R n size
  -- Index of the output wire.
  out : Fin size

/-- Evaluates a single `ArithGate` inside any commutative ring `S`, given a scalar homomorphism
`φ : R →+* S`, variable assignment `ρ : Fin n → S`, and values `vals : Fin k → S` of prior
wires. -/
def evalGate {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (φ : R →+* S) (ρ : Fin n → S) {k : ℕ}
    (vals : Fin k → S) : ArithGate R n k → S
  | .input i => ρ i
  | .const c => φ c
  | .add u v => vals u + vals v
  | .sub u v => vals u - vals v
  | .mul u v => vals u * vals v

/-- Evaluates every wire of an `ArithCircuitDAG` in a single topological pass inside `S`. -/
def evalDAG {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (φ : R →+* S) (ρ : Fin n → S) :
    {s : ℕ} → ArithCircuitDAG R n s → (Fin s → S)
  | 0, .empty => Fin.elim0
  | _ + 1, .snoc prev g =>
      let vals := evalDAG φ ρ prev
      Fin.snoc vals (evalGate φ ρ vals g)

/-- Evaluates the output wire of a rooted `ArithCircuit` inside `S`. -/
def evalCircuitIn {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (φ : R →+* S) (ρ : Fin n → S)
    (C : ArithCircuit R n) : S :=
  evalDAG φ ρ C.dag C.out

/-- Ring homomorphisms commute with single-gate evaluation. -/
theorem evalGate_map {R S₁ S₂ : Type} [CommRing R] [CommRing S₁] [CommRing S₂] {n : ℕ}
    (φ : R →+* S₁) (ψ : S₁ →+* S₂) (ρ : Fin n → S₁) {k : ℕ}
    (vals : Fin k → S₁) (g : ArithGate R n k) :
    ψ (evalGate φ ρ vals g) = evalGate (ψ.comp φ) (fun i => ψ (ρ i)) (fun j => ψ (vals j)) g := by
  cases g with
  | input i => rfl
  | const c => rfl
  | add u v => exact map_add ψ _ _
  | sub u v => exact map_sub ψ _ _
  | mul u v => exact map_mul ψ _ _

/-- Ring homomorphisms commute with wire-by-wire DAG evaluation. -/
theorem evalDAG_map {R S₁ S₂ : Type} [CommRing R] [CommRing S₁] [CommRing S₂] {n : ℕ}
    (φ : R →+* S₁) (ψ : S₁ →+* S₂) (ρ : Fin n → S₁) {s : ℕ}
    (dag : ArithCircuitDAG R n s) (w : Fin s) :
    ψ (evalDAG φ ρ dag w) = evalDAG (ψ.comp φ) (fun i => ψ (ρ i)) dag w := by
  induction dag with
  | empty => exact Fin.elim0 w
  | @snoc s prev g ih =>
    refine Fin.lastCases ?_ ?_ w
    · simp only [evalDAG, Fin.snoc_last]
      rw [evalGate_map]
      congr 1
      funext j
      exact ih j
    · intro j
      simp only [evalDAG, Fin.snoc_castSucc]
      exact ih j

/-- Ring homomorphisms commute with rooted circuit evaluation. -/
theorem evalCircuitIn_map {R S₁ S₂ : Type} [CommRing R] [CommRing S₁] [CommRing S₂] {n : ℕ}
    (φ : R →+* S₁) (ψ : S₁ →+* S₂) (ρ : Fin n → S₁) (C : ArithCircuit R n) :
    ψ (evalCircuitIn φ ρ C) = evalCircuitIn (ψ.comp φ) (fun i => ψ (ρ i)) C :=
  evalDAG_map φ ψ ρ C.dag C.out

/-- Formal multivariate polynomial computed at every wire of an arithmetic circuit DAG. -/
noncomputable def evalPolyDAG {R : Type} [CommRing R] {n s : ℕ}
    (dag : ArithCircuitDAG R n s) : Fin s → MvPolynomial (Fin n) R :=
  evalDAG MvPolynomial.C MvPolynomial.X dag

/-- Formal multivariate polynomial computed by a rooted arithmetic circuit. -/
noncomputable def evalPoly {R : Type} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) : MvPolynomial (Fin n) R :=
  evalCircuitIn MvPolynomial.C MvPolynomial.X C

/-- Pointwise evaluation of `evalPoly C` at `a : Fin n → R` matches direct circuit evaluation in
`R`. -/
theorem eval_evalPoly {R : Type} [CommRing R] {n : ℕ} (C : ArithCircuit R n) (a : Fin n → R) :
    MvPolynomial.eval a (evalPoly C) = evalCircuitIn (RingHom.id R) a C := by
  unfold evalPoly
  have h := evalCircuitIn_map (MvPolynomial.C (R := R) (σ := Fin n))
    (MvPolynomial.eval a) MvPolynomial.X C
  have hcomp : (MvPolynomial.eval a).comp (MvPolynomial.C (R := R) (σ := Fin n)) =
      RingHom.id R := by
    ext r
    simp
  have hvar : (fun i : Fin n => MvPolynomial.eval a (MvPolynomial.X i)) = a := by
    funext i
    simp
  rw [hcomp, hvar] at h
  exact h

/-- Lifts a gate referencing wires in `Fin k` into a larger context `Fin (k + m)` by shifting wire
indices via `Fin.castAdd`. -/
def ArithGate.castAdd {R : Type} {n k : ℕ} (m : ℕ) : ArithGate R n k → ArithGate R n (k + m)
  | .input i => .input i
  | .const c => .const c
  | .add u v => .add (u.castAdd m) (v.castAdd m)
  | .sub u v => .sub (u.castAdd m) (v.castAdd m)
  | .mul u v => .mul (u.castAdd m) (v.castAdd m)

/-- Shifts all wire references of a gate upward by `offset` (`Fin.natAdd`). -/
def ArithGate.natAdd {R : Type} {n k : ℕ} (offset : ℕ) :
    ArithGate R n k → ArithGate R n (offset + k)
  | .input i => .input i
  | .const c => .const c
  | .add u v => .add (u.natAdd offset) (v.natAdd offset)
  | .sub u v => .sub (u.natAdd offset) (v.natAdd offset)
  | .mul u v => .mul (u.natAdd offset) (v.natAdd offset)

/-- Appends a second DAG `d₂` onto a first DAG `d₁`, shifting wire references in `d₂` by `s₁`. -/
def ArithCircuitDAG.append {R : Type} {n s₁ : ℕ} (d₁ : ArithCircuitDAG R n s₁) :
    {s₂ : ℕ} → ArithCircuitDAG R n s₂ → ArithCircuitDAG R n (s₁ + s₂)
  | 0, .empty => d₁
  | _ + 1, .snoc prev g => .snoc (d₁.append prev) (g.natAdd s₁)

/-- Evaluating wires from the left half of `d₁.append d₂` agrees with evaluating `d₁`. -/
theorem evalDAG_append_castAdd {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (ρ : Fin n → S)
    {s₁ s₂ : ℕ} (d₁ : ArithCircuitDAG R n s₁) (d₂ : ArithCircuitDAG R n s₂) (w : Fin s₁) :
    evalDAG φ ρ (d₁.append d₂) (w.castAdd s₂) = evalDAG φ ρ d₁ w := by
  induction d₂ with
  | empty => rfl
  | @snoc s₂ prev g ih =>
    have hcast : w.castAdd (s₂ + 1) = (w.castAdd s₂).castSucc := by
      ext
      rfl
    rw [hcast]
    simp only [ArithCircuitDAG.append, evalDAG, Fin.snoc_castSucc]
    exact ih

/-- Evaluating a shifted gate `g.natAdd s₁` on the concatenated wire vector agrees with evaluating
`g` on the right-hand wire vector. -/
theorem evalGate_natAdd {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (ρ : Fin n → S)
    {s₁ k : ℕ} (vals₁₂ : Fin (s₁ + k) → S) (vals₂ : Fin k → S)
    (hvals : ∀ j : Fin k, vals₁₂ (j.natAdd s₁) = vals₂ j) (g : ArithGate R n k) :
    evalGate φ ρ vals₁₂ (g.natAdd s₁) = evalGate φ ρ vals₂ g := by
  cases g with
  | input i => rfl
  | const c => rfl
  | add u v => simp [evalGate, ArithGate.natAdd, hvals]
  | sub u v => simp [evalGate, ArithGate.natAdd, hvals]
  | mul u v => simp [evalGate, ArithGate.natAdd, hvals]

/-- Evaluating wires from the right half of `d₁.append d₂` agrees with evaluating `d₂`. -/
theorem evalDAG_append_natAdd {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (ρ : Fin n → S)
    {s₁ s₂ : ℕ} (d₁ : ArithCircuitDAG R n s₁) (d₂ : ArithCircuitDAG R n s₂) (w : Fin s₂) :
    evalDAG φ ρ (d₁.append d₂) (w.natAdd s₁) = evalDAG φ ρ d₂ w := by
  induction d₂ with
  | empty => exact Fin.elim0 w
  | @snoc s₂ prev g ih =>
    refine Fin.lastCases ?_ ?_ w
    · have hlast : (Fin.last s₂).natAdd s₁ = Fin.last (s₁ + s₂) := by
        ext
        simp
      rw [hlast]
      simp only [ArithCircuitDAG.append, evalDAG, Fin.snoc_last]
      exact evalGate_natAdd φ ρ _ _ ih g
    · intro j
      have hcast : j.castSucc.natAdd s₁ = (j.natAdd s₁).castSucc := by
        ext
        simp
      rw [hcast]
      simp only [ArithCircuitDAG.append, evalDAG, Fin.snoc_castSucc]
      exact ih j

/-- Single-gate circuit computing variable `x_i`. -/
def ArithCircuit.input {R : Type} {n : ℕ} (i : Fin n) : ArithCircuit R n :=
  ⟨1, .snoc .empty (.input i), Fin.last 0⟩

/-- Single-gate circuit computing constant `c : R`. -/
def ArithCircuit.const {R : Type} {n : ℕ} (c : R) : ArithCircuit R n :=
  ⟨1, .snoc .empty (.const c), Fin.last 0⟩

/-- Composes two circuits with an addition gate. -/
def ArithCircuit.add {R : Type} {n : ℕ} (C₁ C₂ : ArithCircuit R n) : ArithCircuit R n :=
  ⟨C₁.size + C₂.size + 1,
    .snoc (C₁.dag.append C₂.dag) (.add (C₁.out.castAdd C₂.size) (C₂.out.natAdd C₁.size)),
    Fin.last (C₁.size + C₂.size)⟩

/-- Composes two circuits with a subtraction gate. -/
def ArithCircuit.sub {R : Type} {n : ℕ} (C₁ C₂ : ArithCircuit R n) : ArithCircuit R n :=
  ⟨C₁.size + C₂.size + 1,
    .snoc (C₁.dag.append C₂.dag) (.sub (C₁.out.castAdd C₂.size) (C₂.out.natAdd C₁.size)),
    Fin.last (C₁.size + C₂.size)⟩

/-- Composes two circuits with a multiplication gate. -/
def ArithCircuit.mul {R : Type} {n : ℕ} (C₁ C₂ : ArithCircuit R n) : ArithCircuit R n :=
  ⟨C₁.size + C₂.size + 1,
    .snoc (C₁.dag.append C₂.dag) (.mul (C₁.out.castAdd C₂.size) (C₂.out.natAdd C₁.size)),
    Fin.last (C₁.size + C₂.size)⟩

/-- Formal polynomial of an input circuit is `MvPolynomial.X i`. -/
theorem evalPoly_input {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    evalPoly (ArithCircuit.input (R := R) i) = MvPolynomial.X i := by
  simp only [evalPoly, evalCircuitIn, ArithCircuit.input, evalDAG, Fin.snoc_last, evalGate]

/-- Formal polynomial of a constant circuit is `MvPolynomial.C c`. -/
theorem evalPoly_const {R : Type} [CommRing R] {n : ℕ} (c : R) :
    evalPoly (ArithCircuit.const (n := n) c) = MvPolynomial.C c := by
  simp only [evalPoly, evalCircuitIn, ArithCircuit.const, evalDAG, Fin.snoc_last, evalGate]

/-- Formal polynomial of `C₁.add C₂` is `evalPoly C₁ + evalPoly C₂`. -/
theorem evalPoly_add {R : Type} [CommRing R] {n : ℕ} (C₁ C₂ : ArithCircuit R n) :
    evalPoly (C₁.add C₂) = evalPoly C₁ + evalPoly C₂ := by
  simp only [evalPoly, evalCircuitIn, ArithCircuit.add, evalDAG, Fin.snoc_last, evalGate,
    evalDAG_append_castAdd, evalDAG_append_natAdd]

/-- Formal polynomial of `C₁.sub C₂` is `evalPoly C₁ - evalPoly C₂`. -/
theorem evalPoly_sub {R : Type} [CommRing R] {n : ℕ} (C₁ C₂ : ArithCircuit R n) :
    evalPoly (C₁.sub C₂) = evalPoly C₁ - evalPoly C₂ := by
  simp only [evalPoly, evalCircuitIn, ArithCircuit.sub, evalDAG, Fin.snoc_last, evalGate,
    evalDAG_append_castAdd, evalDAG_append_natAdd]

/-- Formal polynomial of `C₁.mul C₂` is `evalPoly C₁ * evalPoly C₂`. -/
theorem evalPoly_mul {R : Type} [CommRing R] {n : ℕ} (C₁ C₂ : ArithCircuit R n) :
    evalPoly (C₁.mul C₂) = evalPoly C₁ * evalPoly C₂ := by
  simp only [evalPoly, evalCircuitIn, ArithCircuit.mul, evalDAG, Fin.snoc_last, evalGate,
    evalDAG_append_castAdd, evalDAG_append_natAdd]

/-- Repeated-squaring DAG of size `k + 1` computing `x_i ^ (2 ^ k)` by feeding each wire into both
inputs of the next multiplication gate (demonstrating exponential degree from linear DAG size). -/
def iterSqDAG {R : Type} {n : ℕ} (i : Fin n) : (k : ℕ) → ArithCircuitDAG R n (k + 1)
  | 0 => .snoc .empty (.input i)
  | k + 1 => .snoc (iterSqDAG i k) (.mul (Fin.last k) (Fin.last k))

/-- Rooted repeated-squaring circuit of size `k + 1` computing `x_i ^ (2 ^ k)`. -/
def iterSqCircuit {R : Type} {n : ℕ} (i : Fin n) (k : ℕ) : ArithCircuit R n :=
  ⟨k + 1, iterSqDAG i k, Fin.last k⟩

/-- The `k`-step repeated-squaring circuit has exact size `k + 1` and formal polynomial
`(X i) ^ (2 ^ k)`. -/
theorem evalPoly_iterSqCircuit {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (k : ℕ) :
    evalPoly (iterSqCircuit (R := R) i k) = MvPolynomial.X i ^ (2 ^ k) := by
  unfold evalPoly evalCircuitIn iterSqCircuit
  induction k with
  | zero =>
    simp only [iterSqDAG, evalDAG, Fin.snoc_last, evalGate, pow_zero, pow_one]
  | succ k ih =>
    simp only [iterSqDAG, evalDAG, Fin.snoc_last, evalGate]
    rw [ih, pow_succ, pow_mul, sq]

/-! ## Section 2: Syntactic Per-Variable and Total Degree Bounds -/

/-- Computes the syntactic per-variable degree bound vector for a single gate. -/
def varDegGate {R : Type} {n k : ℕ} (bounds : Fin k → Fin n → ℕ) :
    ArithGate R n k → (Fin n → ℕ)
  | .input i => fun j => if j = i then 1 else 0
  | .const _ => fun _ => 0
  | .add u v => fun j => max (bounds u j) (bounds v j)
  | .sub u v => fun j => max (bounds u j) (bounds v j)
  | .mul u v => fun j => bounds u j + bounds v j

/-- Computes the syntactic per-variable degree bound at every wire of an arithmetic circuit DAG. -/
def varDegBoundDAG {R : Type} {n : ℕ} :
    {s : ℕ} → ArithCircuitDAG R n s → (Fin s → Fin n → ℕ)
  | 0, .empty => Fin.elim0
  | _ + 1, .snoc prev g =>
      let b := varDegBoundDAG prev
      Fin.snoc b (varDegGate b g)

/-- Syntactic per-variable degree bound of a rooted circuit in variable `i`. -/
def varDegBound {R : Type} {n : ℕ} (C : ArithCircuit R n) (i : Fin n) : ℕ :=
  varDegBoundDAG C.dag C.out i

/-- Maximum syntactic individual variable degree across all variables, plus `1`, serving as a
canonical safe Kronecker base `D`. -/
def canonicalKroneckerBase {R : Type} {n : ℕ} (C : ArithCircuit R n) : ℕ :=
  Finset.univ.sup (fun i : Fin n => varDegBound C i) + 1

/-- Computes the syntactic total degree bound for a single gate. -/
def totalDegGate {R : Type} {n k : ℕ} (bounds : Fin k → ℕ) : ArithGate R n k → ℕ
  | .input _ => 1
  | .const _ => 0
  | .add u v => max (bounds u) (bounds v)
  | .sub u v => max (bounds u) (bounds v)
  | .mul u v => bounds u + bounds v

/-- Computes the syntactic total degree bound at every wire of an arithmetic circuit DAG. -/
def totalDegBoundDAG {R : Type} {n : ℕ} : {s : ℕ} → ArithCircuitDAG R n s → (Fin s → ℕ)
  | 0, .empty => Fin.elim0
  | _ + 1, .snoc prev g =>
      let b := totalDegBoundDAG prev
      Fin.snoc b (totalDegGate b g)

/-- Syntactic total degree bound of a rooted circuit. -/
def totalDegBound {R : Type} {n : ℕ} (C : ArithCircuit R n) : ℕ :=
  totalDegBoundDAG C.dag C.out

/-- For every wire `w` and variable `i`, the formal degree in `x_i` is bounded by `varDegBoundDAG`. -/
theorem degreeOf_evalPolyDAG_le {R : Type} [CommRing R] {n s : ℕ}
    (dag : ArithCircuitDAG R n s) (w : Fin s) (i : Fin n) :
    (evalPolyDAG dag w).degreeOf i ≤ varDegBoundDAG dag w i := by
  induction dag with
  | empty => exact Fin.elim0 w
  | @snoc s prev g ih =>
    refine Fin.lastCases ?_ ?_ w
    · simp only [evalPolyDAG, evalDAG, varDegBoundDAG, Fin.snoc_last]
      cases g with
      | input j =>
        simp only [evalGate, varDegGate]
        by_cases hsub : Nontrivial R
        · by_cases hji : i = j <;> simp [MvPolynomial.degreeOf_X, hji]
        · rw [not_nontrivial_iff_subsingleton] at hsub
          have hzero : (MvPolynomial.X j : MvPolynomial (Fin n) R) = 0 := Subsingleton.elim _ _
          rw [hzero, MvPolynomial.degreeOf_zero]
          exact Nat.zero_le _
      | const c =>
        simp [evalGate, varDegGate, MvPolynomial.degreeOf_C]
      | add u v =>
        simp only [evalGate, varDegGate]
        exact le_trans (MvPolynomial.degreeOf_add_le i _ _) (max_le_max (ih u) (ih v))
      | sub u v =>
        simp only [evalGate, varDegGate, sub_eq_add_neg]
        have hneg : (-evalDAG MvPolynomial.C MvPolynomial.X prev v).degreeOf i =
            (evalDAG MvPolynomial.C MvPolynomial.X prev v).degreeOf i := by
          simp [MvPolynomial.degreeOf_def]
        exact le_trans (MvPolynomial.degreeOf_add_le i _ _)
          (by rw [hneg]; exact max_le_max (ih u) (ih v))
      | mul u v =>
        simp only [evalGate, varDegGate]
        exact le_trans (MvPolynomial.degreeOf_mul_le i _ _) (Nat.add_le_add (ih u) (ih v))
    · intro j
      simp only [evalPolyDAG, evalDAG, varDegBoundDAG, Fin.snoc_castSucc]
      exact ih j

/-- The formal degree of `evalPoly C` in variable `i` is bounded by `varDegBound C i`. -/
theorem degreeOf_evalPoly_le_varDegBound {R : Type} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) (i : Fin n) :
    (evalPoly C).degreeOf i ≤ varDegBound C i :=
  degreeOf_evalPolyDAG_le C.dag C.out i

/-- Every variable has formal degree strictly below `canonicalKroneckerBase C`. -/
theorem degreeOf_evalPoly_lt_canonicalBase {R : Type} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) (i : Fin n) :
    (evalPoly C).degreeOf i < canonicalKroneckerBase C := by
  unfold canonicalKroneckerBase
  have h1 : (evalPoly C).degreeOf i ≤ varDegBound C i := degreeOf_evalPoly_le_varDegBound C i
  have h2 : varDegBound C i ≤ Finset.univ.sup (fun j : Fin n => varDegBound C j) :=
    Finset.le_sup (f := fun j : Fin n => varDegBound C j) (Finset.mem_univ i)
  omega

/-- For every wire `w`, the formal total degree is bounded by `totalDegBoundDAG`. -/
theorem totalDegree_evalPolyDAG_le {R : Type} [CommRing R] {n s : ℕ}
    (dag : ArithCircuitDAG R n s) (w : Fin s) :
    (evalPolyDAG dag w).totalDegree ≤ totalDegBoundDAG dag w := by
  induction dag with
  | empty => exact Fin.elim0 w
  | @snoc s prev g ih =>
    refine Fin.lastCases ?_ ?_ w
    · simp only [evalPolyDAG, evalDAG, totalDegBoundDAG, Fin.snoc_last]
      cases g with
      | input j =>
        simp only [evalGate, totalDegGate]
        by_cases hnt : Nontrivial R
        · rw [MvPolynomial.totalDegree_X]
        · rw [not_nontrivial_iff_subsingleton] at hnt
          have hzero : (MvPolynomial.X j : MvPolynomial (Fin n) R) = 0 := Subsingleton.elim _ _
          rw [hzero, MvPolynomial.totalDegree_zero]
          exact Nat.zero_le _
      | const c =>
        simp [evalGate, totalDegGate]
      | add u v =>
        simp only [evalGate, totalDegGate]
        exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max (ih u) (ih v))
      | sub u v =>
        simp only [evalGate, totalDegGate]
        exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le_max (ih u) (ih v))
      | mul u v =>
        simp only [evalGate, totalDegGate]
        exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (ih u) (ih v))
    · intro j
      simp only [evalPolyDAG, evalDAG, totalDegBoundDAG, Fin.snoc_castSucc]
      exact ih j

/-- The formal total degree of `evalPoly C` is bounded by `totalDegBound C`. -/
theorem totalDegree_evalPoly_le_totalDegBound {R : Type} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) :
    (evalPoly C).totalDegree ≤ totalDegBound C :=
  totalDegree_evalPolyDAG_le C.dag C.out

/-! ## Section 3: Exact Base-`D` Kronecker Substitution Bijection -/

/-- Base-`D` Kronecker exponent packing: maps a multi-index `e : Fin n →₀ ℕ` to the single natural
number `∑ i : Fin n, e i * D ^ i.val`. -/
def kroneckerExp (D : ℕ) {n : ℕ} (e : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, e i * D ^ i.val

/-- Inverse base-`D` digit decoder recovering a multi-index `Fin n →₀ ℕ` from a univariate
exponent `k : ℕ`. -/
noncomputable def kroneckerDecode (D n k : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin n => (k / D ^ i.val) % D)

/-- Recursive decomposition of `kroneckerExp` on `Fin (n + 1)` separating the least-significant digit
`e 0` from `D` times the shifted tail. -/
theorem kroneckerExp_succ (D : ℕ) {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    kroneckerExp D e =
      e 0 + D * ∑ j : Fin n, e j.succ * D ^ j.val := by
  unfold kroneckerExp
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Strict upper bound on packed Kronecker exponents: if every digit `e i < D`, then
`kroneckerExp D e < D ^ n`. -/
theorem kroneckerExp_lt_pow {D n : ℕ} {e : Fin n →₀ ℕ} (he : ∀ i : Fin n, e i < D) :
    kroneckerExp D e < D ^ n := by
  induction n with
  | zero =>
    simp [kroneckerExp]
  | succ n ih =>
    rw [kroneckerExp_succ]
    let e' : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => e j.succ)
    have he' : ∀ j : Fin n, e' j < D := fun j => by
      simpa [e'] using he j.succ
    have htail : ∑ j : Fin n, e j.succ * D ^ j.val < D ^ n := by
      simpa [kroneckerExp, e'] using ih (e := e') he'
    have h0 : e 0 < D := he 0
    have hD : 1 ≤ D := Nat.pos_of_ne_zero (by omega)
    have hmul : D * (∑ j : Fin n, e j.succ * D ^ j.val) + D ≤ D * D ^ n := by
      have hle : ∑ j : Fin n, e j.succ * D ^ j.val + 1 ≤ D ^ n := htail
      calc
        D * (∑ j : Fin n, e j.succ * D ^ j.val) + D
            = D * (∑ j : Fin n, e j.succ * D ^ j.val + 1) := by ring
        _ ≤ D * D ^ n := Nat.mul_le_mul_left D hle
    rw [pow_succ']
    omega

/-- Exact base-`D` digit uniqueness: if two multi-indices `e₁, e₂ : Fin n →₀ ℕ` both have all
digits strictly below `D` and the same packed Kronecker exponent, then `e₁ = e₂`. -/
theorem kroneckerExp_injOn {D n : ℕ} {e₁ e₂ : Fin n →₀ ℕ}
    (h₁ : ∀ i : Fin n, e₁ i < D) (h₂ : ∀ i : Fin n, e₂ i < D)
    (heq : kroneckerExp D e₁ = kroneckerExp D e₂) : e₁ = e₂ := by
  induction n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [kroneckerExp_succ, kroneckerExp_succ] at heq
    have hD : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) (h₁ 0)
    have hmod : e₁ 0 = e₂ 0 := by
      have hm := congrArg (· % D) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h₁ 0), Nat.mod_eq_of_lt (h₂ 0)] at hm
      exact hm
    have htail_mul :
        D * ∑ j : Fin n, e₁ j.succ * D ^ j.val = D * ∑ j : Fin n, e₂ j.succ * D ^ j.val := by
      omega
    have htail :
        ∑ j : Fin n, e₁ j.succ * D ^ j.val = ∑ j : Fin n, e₂ j.succ * D ^ j.val :=
      Nat.eq_of_mul_eq_mul_left hD htail_mul
    let e₁' : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => e₁ j.succ)
    let e₂' : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => e₂ j.succ)
    have heq' : e₁' = e₂' :=
      ih (e₁ := e₁') (e₂ := e₂') (fun j => by simpa [e₁'] using h₁ j.succ)
        (fun j => by simpa [e₂'] using h₂ j.succ) (by simpa [kroneckerExp, e₁', e₂'] using htail)
    ext i
    refine Fin.cases ?_ ?_ i
    · exact hmod
    · intro j
      have hj := congrArg (fun f : Fin n →₀ ℕ => f j) heq'
      simpa [e₁', e₂'] using hj

/-- Left-inverse property of `kroneckerDecode`: decoding `kroneckerExp D e` recovers `e` exactly
whenever every digit of `e` is strictly below `D`. -/
theorem kroneckerDecode_kroneckerExp {D n : ℕ} {e : Fin n →₀ ℕ} (he : ∀ i : Fin n, e i < D) :
    kroneckerDecode D n (kroneckerExp D e) = e := by
  induction n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    have hD : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) (he 0)
    ext i
    refine Fin.cases ?_ ?_ i
    · change (kroneckerExp D e / D ^ 0) % D = e 0
      rw [pow_zero, Nat.div_one, kroneckerExp_succ, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (he 0)]
    · intro j
      let e' : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun t => e t.succ)
      have hih : (kroneckerExp D e' / D ^ j.val) % D = e' j := by
        simpa [kroneckerDecode] using congrArg (fun f : Fin n →₀ ℕ => f j)
          (ih (e := e') (fun t => by simpa [e'] using he t.succ))
      change (kroneckerExp D e / D ^ (j.val + 1)) % D = e j.succ
      rw [pow_succ', kroneckerExp_succ, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt (he 0), zero_add]
      simpa [kroneckerExp, e'] using hih

/-- The base-`D` Kronecker substitution ring homomorphism sending `x_i ↦ X ^ (D ^ i)`. -/
noncomputable def kroneckerMap (D : ℕ) {R : Type} [CommRing R] {n : ℕ} :
    MvPolynomial (Fin n) R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin n => Polynomial.X ^ (D ^ i.val))

/-- Action of `kroneckerMap D` on a single multivariate monomial `monomial e c`. -/
theorem kroneckerMap_monomial {R : Type} [CommRing R] {n : ℕ} (D : ℕ)
    (e : Fin n →₀ ℕ) (c : R) :
    kroneckerMap D (MvPolynomial.monomial e c) =
      Polynomial.C c * Polynomial.X ^ (kroneckerExp D e) := by
  unfold kroneckerMap kroneckerExp
  rw [MvPolynomial.eval₂Hom_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [← pow_mul, mul_comm (D ^ _)]
  rw [Finset.prod_pow_eq_pow_sum]

/-- Evaluating a circuit under `kroneckerMap D` agrees with direct evaluation of the DAG in
`Polynomial R` at `x_i ↦ X ^ (D ^ i)`. -/
theorem kroneckerMap_evalPoly {R : Type} [CommRing R] {n : ℕ} (D : ℕ) (C : ArithCircuit R n) :
    kroneckerMap D (evalPoly C) =
      evalCircuitIn Polynomial.C (fun i : Fin n => Polynomial.X ^ (D ^ i.val)) C := by
  unfold evalPoly
  have h := evalCircuitIn_map (MvPolynomial.C (R := R) (σ := Fin n)) (kroneckerMap D)
    MvPolynomial.X C
  have hcomp : (kroneckerMap D (R := R) (n := n)).comp MvPolynomial.C = Polynomial.C := by
    ext r
    simp [kroneckerMap]
  have hvar : (fun i : Fin n => kroneckerMap D (MvPolynomial.X i : MvPolynomial (Fin n) R)) =
      (fun i : Fin n => Polynomial.X ^ (D ^ i.val)) := by
    funext i
    simp [kroneckerMap]
  rw [hcomp, hvar] at h
  exact h

/-- **Exact coefficient preservation under Kronecker substitution:** if every variable has formal
degree `< D` in `P`, then for every multi-index `e` with digits `< D`, the coefficient of
`X^(kroneckerExp D e)` in `kroneckerMap D P` equals `P.coeff e`. -/
theorem kroneckerMap_coeff_eq {R : Type} [CommRing R] {n : ℕ} (D : ℕ)
    (P : MvPolynomial (Fin n) R) (hdeg : ∀ i : Fin n, P.degreeOf i < D)
    (e : Fin n →₀ ℕ) (he : ∀ i : Fin n, e i < D) :
    (kroneckerMap D P).coeff (kroneckerExp D e) = P.coeff e := by
  have hP : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) := P.as_sum
  conv_lhs => rw [hP]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ P.support,
      (kroneckerMap D (MvPolynomial.monomial m (P.coeff m))).coeff (kroneckerExp D e) =
        if m = e then P.coeff m else 0 := by
    intro m hm
    rw [kroneckerMap_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hm_lt : ∀ i : Fin n, m i < D := fun i =>
      lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hm) (hdeg i)
    by_cases hme : m = e
    · subst hme
      simp
    · have hexp_ne : kroneckerExp D e ≠ kroneckerExp D m := fun h =>
        hme (kroneckerExp_injOn hm_lt he h.symm)
      simp [hme, hexp_ne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : e ∈ P.support
  · simp [Finset.sum_ite_eq', hmem]
  · simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
    exact (MvPolynomial.notMem_support_iff.mp hmem).symm

/-- **Key Theorem 1 (`ab03_kronecker_univariate_nonvanishing`):**
Over *any* commutative ring `R` (with zero restriction on characteristic or field size—in
particular over `ZMod 2`), for every `n`, `D`, and multivariate polynomial `P` whose individual
variable degrees are all `< D`, Kronecker base-`D` substitution preserves non-vanishing exactly:
`P ≠ 0 ↔ kroneckerMap D P ≠ 0`. -/
theorem ab03_kronecker_univariate_nonvanishing {R : Type} [CommRing R] {n : ℕ} (D : ℕ)
    (P : MvPolynomial (Fin n) R) (hdeg : ∀ i : Fin n, P.degreeOf i < D) :
    P ≠ 0 ↔ kroneckerMap D P ≠ 0 := by
  constructor
  · intro hP hK
    apply hP
    ext e
    change P.coeff e = 0
    by_cases he : ∀ i : Fin n, e i < D
    · rw [← kroneckerMap_coeff_eq D P hdeg e he, hK, Polynomial.coeff_zero]
    · push Not at he
      obtain ⟨i, hi⟩ := he
      by_contra hne
      have hmem : e ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      have hlt : e i < D := lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hmem) (hdeg i)
      omega
  · intro hK hP
    rw [hP, map_zero] at hK
    exact hK rfl

/-- Zero-equivalence form of `ab03_kronecker_univariate_nonvanishing`. -/
theorem ab03_kronecker_zero_iff {R : Type} [CommRing R] {n : ℕ} (D : ℕ)
    (P : MvPolynomial (Fin n) R) (hdeg : ∀ i : Fin n, P.degreeOf i < D) :
    P = 0 ↔ kroneckerMap D P = 0 := by
  have h := ab03_kronecker_univariate_nonvanishing D P hdeg
  tauto

/-- **Strict degree bound for Kronecker substitution:** if every variable has degree `< D` in `P`
and `1 ≤ D`, then `(kroneckerMap D P).natDegree < D ^ n`. -/
theorem kroneckerMap_natDegree_lt {R : Type} [CommRing R] {n : ℕ} (D : ℕ) (hD : 1 ≤ D)
    (P : MvPolynomial (Fin n) R) (hdeg : ∀ i : Fin n, P.degreeOf i < D) :
    (kroneckerMap D P).natDegree < D ^ n := by
  have hpow_pos : 0 < D ^ n := pow_pos (by omega) n
  have hP : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) := P.as_sum
  rw [hP, map_sum]
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le P.support _) ?_
  change Finset.sup P.support
    (fun m => (kroneckerMap D (MvPolynomial.monomial m (P.coeff m))).natDegree) < D ^ n
  rw [Finset.sup_lt_iff hpow_pos]
  intro m hm
  rw [kroneckerMap_monomial]
  have hm_lt : ∀ i : Fin n, m i < D := fun i =>
    lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hm) (hdeg i)
  have hdeg_le :
      (Polynomial.C (P.coeff m) * Polynomial.X ^ kroneckerExp D m).natDegree ≤
        kroneckerExp D m := by
    calc
      (Polynomial.C (P.coeff m) * Polynomial.X ^ kroneckerExp D m).natDegree
          ≤ (Polynomial.C (P.coeff m)).natDegree +
              (Polynomial.X ^ kroneckerExp D m : Polynomial R).natDegree :=
            Polynomial.natDegree_mul_le
      _ = (Polynomial.X ^ kroneckerExp D m : Polynomial R).natDegree := by simp
      _ ≤ kroneckerExp D m := Polynomial.natDegree_X_pow_le _
  exact lt_of_le_of_lt hdeg_le (kroneckerExp_lt_pow hm_lt)

/-- Non-strict degree bound `(kroneckerMap D P).natDegree ≤ D ^ n - 1` under `1 ≤ D`. -/
theorem kroneckerMap_natDegree_le_sub_one {R : Type} [CommRing R] {n : ℕ} (D : ℕ) (hD : 1 ≤ D)
    (P : MvPolynomial (Fin n) R) (hdeg : ∀ i : Fin n, P.degreeOf i < D) :
    (kroneckerMap D P).natDegree ≤ D ^ n - 1 := by
  have h := kroneckerMap_natDegree_lt D hD P hdeg
  omega

/-- Circuit specialization of `ab03_kronecker_univariate_nonvanishing` using the syntactic
`canonicalKroneckerBase C`. -/
theorem ab03_circuit_kronecker_nonvanishing {R : Type} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) :
    evalPoly C ≠ 0 ↔ kroneckerMap (canonicalKroneckerBase C) (evalPoly C) ≠ 0 :=
  ab03_kronecker_univariate_nonvanishing (canonicalKroneckerBase C) (evalPoly C)
    (degreeOf_evalPoly_lt_canonicalBase C)

/-! ## Section 4: Modular Polynomial Arithmetic, `evalModPoly`, and Polynomial CRT Bound -/

/-- Uniqueness helper: if `Q` is monic and `Q ∣ (f - g)`, then `f %ₘ Q = g %ₘ Q`. -/
theorem modByMonic_eq_of_dvd_sub {R : Type} [CommRing R] {f g Q : Polynomial R}
    (hQ : Q.Monic) (hdvd : Q ∣ f - g) : f %ₘ Q = g %ₘ Q := by
  have hsub : (f - g) %ₘ Q = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hQ).mpr hdvd
  have hf := Polynomial.modByMonic_add_div f Q
  have hg := Polynomial.modByMonic_add_div g Q
  have hdiff : Q ∣ (f %ₘ Q - g %ₘ Q) := by
    have h1 := Polynomial.dvd_modByMonic_sub f Q
    have h2 := Polynomial.dvd_modByMonic_sub g Q
    have hcomb : f %ₘ Q - g %ₘ Q = (f %ₘ Q - f) - (g %ₘ Q - g) + (f - g) := by ring
    rw [hcomb]
    exact dvd_add (dvd_sub h1 h2) hdvd
  by_cases hnt : Nontrivial R
  · have hlt_f : (f %ₘ Q).degree < Q.degree := Polynomial.degree_modByMonic_lt f hQ
    have hlt_g : (g %ₘ Q).degree < Q.degree := Polynomial.degree_modByMonic_lt g hQ
    have hlt_sub : (f %ₘ Q - g %ₘ Q).degree < Q.degree := by
      rw [sub_eq_add_neg]
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hlt_f (by simpa using hlt_g))
    by_contra hne
    have hsub_ne : f %ₘ Q - g %ₘ Q ≠ 0 := sub_ne_zero.mpr hne
    rcases hdiff with ⟨k, hk⟩
    have hk_ne : k ≠ 0 := by
      intro hk0
      rw [hk0, mul_zero] at hk
      exact hsub_ne hk
    have hge : Q.degree ≤ (f %ₘ Q - g %ₘ Q).degree := by
      rw [hk, mul_comm, hQ.degree_mul]
      have hk0 : (0 : WithBot ℕ) ≤ k.degree := Polynomial.zero_le_degree_iff.mpr hk_ne
      simpa using add_le_add_left hk0 Q.degree
    exact not_lt_of_ge hge hlt_sub
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

/-- Congruence of `modByMonic` with respect to addition. -/
theorem modByMonic_add_eq {R : Type} [CommRing R] {f g Q : Polynomial R} (hQ : Q.Monic) :
    (f + g) %ₘ Q = ((f %ₘ Q) + (g %ₘ Q)) %ₘ Q := by
  refine modByMonic_eq_of_dvd_sub hQ ?_
  have h1 := Polynomial.dvd_modByMonic_sub f Q
  have h2 := Polynomial.dvd_modByMonic_sub g Q
  have hcomb : (f + g) - (f %ₘ Q + g %ₘ Q) = -(f %ₘ Q - f) + -(g %ₘ Q - g) := by ring
  rw [hcomb]
  exact dvd_add (dvd_neg.mpr h1) (dvd_neg.mpr h2)

/-- Congruence of `modByMonic` with respect to subtraction. -/
theorem modByMonic_sub_eq {R : Type} [CommRing R] {f g Q : Polynomial R} (hQ : Q.Monic) :
    (f - g) %ₘ Q = ((f %ₘ Q) - (g %ₘ Q)) %ₘ Q := by
  refine modByMonic_eq_of_dvd_sub hQ ?_
  have h1 := Polynomial.dvd_modByMonic_sub f Q
  have h2 := Polynomial.dvd_modByMonic_sub g Q
  have hcomb : (f - g) - (f %ₘ Q - g %ₘ Q) = -(f %ₘ Q - f) + (g %ₘ Q - g) := by ring
  rw [hcomb]
  exact dvd_add (dvd_neg.mpr h1) h2

/-- Congruence of `modByMonic` with respect to multiplication. -/
theorem modByMonic_mul_eq {R : Type} [CommRing R] {f g Q : Polynomial R} (hQ : Q.Monic) :
    (f * g) %ₘ Q = ((f %ₘ Q) * (g %ₘ Q)) %ₘ Q := by
  refine modByMonic_eq_of_dvd_sub hQ ?_
  have h1 := Polynomial.dvd_modByMonic_sub f Q
  have h2 := Polynomial.dvd_modByMonic_sub g Q
  have hcomb :
      f * g - (f %ₘ Q) * (g %ₘ Q) = -(f %ₘ Q - f) * g + (f %ₘ Q) * -(g %ₘ Q - g) := by ring
  rw [hcomb]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr h1) g)
    (dvd_mul_of_dvd_right (dvd_neg.mpr h2) (f %ₘ Q))

/-- Idempotence of `modByMonic` for monic `Q`. -/
theorem modByMonic_modByMonic {R : Type} [CommRing R] {f Q : Polynomial R} (hQ : Q.Monic) :
    (f %ₘ Q) %ₘ Q = f %ₘ Q :=
  modByMonic_eq_of_dvd_sub hQ (Polynomial.dvd_modByMonic_sub f Q)

/-- Congruence of `modByMonic` with respect to natural-number powers. -/
theorem modByMonic_pow_eq {R : Type} [CommRing R] {f Q : Polynomial R} (hQ : Q.Monic) (e : ℕ) :
    (f ^ e) %ₘ Q = ((f %ₘ Q) ^ e) %ₘ Q := by
  induction e with
  | zero => simp
  | succ e ih =>
    calc
      (f ^ (e + 1)) %ₘ Q = (f ^ e * f) %ₘ Q := by rw [pow_succ]
      _ = ((f ^ e %ₘ Q) * (f %ₘ Q)) %ₘ Q := modByMonic_mul_eq hQ
      _ = (((f %ₘ Q) ^ e %ₘ Q) * (f %ₘ Q)) %ₘ Q := by rw [ih]
      _ = (((f %ₘ Q) ^ e %ₘ Q) * ((f %ₘ Q) %ₘ Q)) %ₘ Q := by rw [modByMonic_modByMonic hQ]
      _ = ((f %ₘ Q) ^ e * (f %ₘ Q)) %ₘ Q := (modByMonic_mul_eq hQ).symm
      _ = ((f %ₘ Q) ^ (e + 1)) %ₘ Q := by rw [pow_succ]

/-- Scalar multiplication commutes with `modByMonic` for every monic `Q`. -/
theorem modByMonic_C_mul {R : Type} [CommRing R] (c : R) (f Q : Polynomial R) (hQ : Q.Monic) :
    (Polynomial.C c * f) %ₘ Q = Polynomial.C c * (f %ₘ Q) := by
  by_cases hnt : Nontrivial R
  · have hlt : (Polynomial.C c * (f %ₘ Q)).degree < Q.degree := by
      have h1 : (Polynomial.C c * (f %ₘ Q)).degree ≤ (Polynomial.C c).degree + (f %ₘ Q).degree :=
        Polynomial.degree_mul_le _ _
      have h2 : (Polynomial.C c).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
      have h3 : (Polynomial.C c).degree + (f %ₘ Q).degree ≤ (0 : WithBot ℕ) + (f %ₘ Q).degree :=
        add_le_add_left h2 _
      have h4 : (0 : WithBot ℕ) + (f %ₘ Q).degree = (f %ₘ Q).degree := zero_add _
      exact lt_of_le_of_lt (h1.trans (h3.trans_eq h4)) (Polynomial.degree_modByMonic_lt f hQ)
    have hdecomp : Polynomial.C c * (f %ₘ Q) + Q * (Polynomial.C c * (f /ₘ Q)) =
        Polynomial.C c * f := by
      have hf := Polynomial.modByMonic_add_div f Q
      calc
        Polynomial.C c * (f %ₘ Q) + Q * (Polynomial.C c * (f /ₘ Q))
            = Polynomial.C c * (f %ₘ Q + Q * (f /ₘ Q)) := by ring
        _ = Polynomial.C c * f := by rw [hf]
    exact (Polynomial.div_modByMonic_unique (Polynomial.C c * (f /ₘ Q))
      (Polynomial.C c * (f %ₘ Q)) hQ ⟨hdecomp, hlt⟩).2
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

/-- Binary repeated-squaring modular polynomial exponentiation computing `base ^ e %ₘ Q` while
keeping every intermediate polynomial reduced modulo `Q`. -/
noncomputable def powModPoly {R : Type} [CommRing R] (base : Polynomial R) (Q : Polynomial R) :
    ℕ → Polynomial R
  | 0 => 1 %ₘ Q
  | e + 1 =>
      let half := powModPoly base Q ((e + 1) / 2)
      let sq := (half * half) %ₘ Q
      if (e + 1) % 2 = 0 then sq else (sq * (base %ₘ Q)) %ₘ Q
termination_by e => e

/-- Exact algebraic correctness of `powModPoly`: for every monic `Q`,
`powModPoly base Q e = (base ^ e) %ₘ Q`. -/
theorem powModPoly_eq_pow_modByMonic {R : Type} [CommRing R]
    (base Q : Polynomial R) (hQ : Q.Monic) (e : ℕ) :
    powModPoly base Q e = (base ^ e) %ₘ Q := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero =>
      simp [powModPoly]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      unfold powModPoly
      rw [ih ((k + 1) / 2) hlt]
      simp only
      have hsq :
          ((base ^ ((k + 1) / 2) %ₘ Q) * (base ^ ((k + 1) / 2) %ₘ Q)) %ₘ Q =
            (base ^ (2 * ((k + 1) / 2))) %ₘ Q := by
        rw [← modByMonic_mul_eq hQ, ← pow_add, two_mul]
      rw [hsq]
      split_ifs with heven
      · have h2 : 2 * ((k + 1) / 2) = k + 1 := by omega
        rw [h2]
      · rw [← modByMonic_mul_eq hQ, ← pow_succ]
        have h2 : 2 * ((k + 1) / 2) + 1 = k + 1 := by omega
        rw [h2]

/-- Degree invariant of `powModPoly`: when `Q` is monic of degree `≥ 1`, the output of
`powModPoly` has degree strictly below `Q.natDegree`. -/
theorem natDegree_powModPoly_lt {R : Type} [CommRing R] (base Q : Polynomial R)
    (hQ : Q.Monic) (hdeg : 0 < Q.natDegree) (e : ℕ) :
    (powModPoly base Q e).natDegree < Q.natDegree := by
  rw [powModPoly_eq_pow_modByMonic base Q hQ e]
  have hQne1 : Q ≠ 1 := by
    intro h1
    rw [h1, Polynomial.natDegree_one] at hdeg
    exact Nat.lt_irrefl 0 hdeg
  exact Polynomial.natDegree_modByMonic_lt _ hQ hQne1

/-- Exact count of modular polynomial multiplications performed by `powModPoly` on exponent `e`. -/
def powModPolyMulCount : ℕ → ℕ
  | 0 => 0
  | e + 1 =>
      powModPolyMulCount ((e + 1) / 2) + (if (e + 1) % 2 = 0 then 1 else 2)
termination_by e => e

/-- Logarithmic upper bound on modular multiplications inside `powModPoly`: at most
`2 * (Nat.log 2 e + 1)` modular multiplications for every `e`. -/
theorem powModPolyMulCount_le (e : ℕ) :
    powModPolyMulCount e ≤ 2 * (Nat.log 2 e + 1) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [powModPolyMulCount]
    | succ k =>
      rw [powModPolyMulCount]
      by_cases hk : k = 0
      · subst hk
        simp [powModPolyMulCount]
      · have hge2 : 2 ≤ k + 1 := by omega
        have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
        have hsub := ih ((k + 1) / 2) hlt
        have hlog : Nat.log 2 (k + 1) = Nat.log 2 ((k + 1) / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by decide) hge2
        rw [hlog]
        split_ifs <;> omega

/-- Precomputes the reduced Kronecker monomials `X ^ (D ^ i) %ₘ Q` for `i : Fin n` by iterated
`D`-th modular powering: `pow_0 = X %ₘ Q`, `pow_{i+1} = powModPoly pow_i Q D`. -/
noncomputable def kroneckerVarMod {R : Type} [CommRing R] (D : ℕ) (Q : Polynomial R) :
    ℕ → Polynomial R
  | 0 => Polynomial.X %ₘ Q
  | i + 1 => powModPoly (kroneckerVarMod D Q i) Q D

/-- Correctness of iterated Kronecker monomial precomputation:
`kroneckerVarMod D Q i = (X ^ (D ^ i)) %ₘ Q` for every monic `Q`. -/
theorem kroneckerVarMod_eq {R : Type} [CommRing R] (D : ℕ) (Q : Polynomial R)
    (hQ : Q.Monic) (i : ℕ) :
    kroneckerVarMod D Q i = (Polynomial.X ^ (D ^ i)) %ₘ Q := by
  induction i with
  | zero =>
    simp [kroneckerVarMod]
  | succ i ih =>
    rw [kroneckerVarMod, ih, powModPoly_eq_pow_modByMonic _ Q hQ D,
      ← modByMonic_pow_eq hQ D, ← pow_mul, ← pow_succ]

/-- Degree invariant for precomputed Kronecker variable images modulo `Q`. -/
theorem natDegree_kroneckerVarMod_lt {R : Type} [CommRing R] (D : ℕ) (Q : Polynomial R)
    (hQ : Q.Monic) (hdeg : 0 < Q.natDegree) (i : ℕ) :
    (kroneckerVarMod D Q i).natDegree < Q.natDegree := by
  rw [kroneckerVarMod_eq D Q hQ i]
  have hQne1 : Q ≠ 1 := by
    intro h1
    rw [h1, Polynomial.natDegree_one] at hdeg
    exact Nat.lt_irrefl 0 hdeg
  exact Polynomial.natDegree_modByMonic_lt _ hQ hQne1

/-- Evaluates a single gate modulo `Q`, immediately reducing every output modulo `Q`. -/
noncomputable def evalModGate {R : Type} [CommRing R] {n k : ℕ} (D : ℕ) (Q : Polynomial R)
    (vals : Fin k → Polynomial R) : ArithGate R n k → Polynomial R
  | .input i => kroneckerVarMod D Q i.val
  | .const c => (Polynomial.C c) %ₘ Q
  | .add u v => (vals u + vals v) %ₘ Q
  | .sub u v => (vals u - vals v) %ₘ Q
  | .mul u v => (vals u * vals v) %ₘ Q

/-- Evaluates every wire of an `ArithCircuitDAG` under base-`D` Kronecker substitution modulo `Q`,
keeping every intermediate polynomial strictly reduced modulo `Q`. -/
noncomputable def evalModDAG {R : Type} [CommRing R] {n : ℕ} (D : ℕ) (Q : Polynomial R) :
    {s : ℕ} → ArithCircuitDAG R n s → (Fin s → Polynomial R)
  | 0, .empty => Fin.elim0
  | _ + 1, .snoc prev g =>
      let vals := evalModDAG D Q prev
      Fin.snoc vals (evalModGate D Q vals g)

/-- Fast modular univariate evaluator for an unrestricted-depth multivariate arithmetic circuit
`C` under base-`D` Kronecker substitution modulo `Q`. -/
noncomputable def evalModPoly {R : Type} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) (D : ℕ) (Q : Polynomial R) : Polynomial R :=
  evalModDAG D Q C.dag C.out

/-- Wire-by-wire modular congruence invariant: every wire of `evalModDAG D Q dag` equals the
exact Kronecker univariate polynomial at that wire reduced modulo `Q`. -/
theorem evalModDAG_eq_modByMonic {R : Type} [CommRing R] {n s : ℕ}
    (D : ℕ) (Q : Polynomial R) (hQ : Q.Monic) (dag : ArithCircuitDAG R n s) (w : Fin s) :
    evalModDAG D Q dag w =
      (evalDAG Polynomial.C (fun i : Fin n => Polynomial.X ^ (D ^ i.val)) dag w) %ₘ Q := by
  induction dag with
  | empty => exact Fin.elim0 w
  | @snoc s prev g ih =>
    refine Fin.lastCases ?_ ?_ w
    · simp only [evalModDAG, evalDAG, Fin.snoc_last]
      cases g with
      | input i =>
        exact kroneckerVarMod_eq D Q hQ i.val
      | const c =>
        rfl
      | add u v =>
        simp only [evalModGate, evalGate]
        rw [ih u, ih v, ← modByMonic_add_eq hQ]
      | sub u v =>
        simp only [evalModGate, evalGate]
        rw [ih u, ih v, ← modByMonic_sub_eq hQ]
      | mul u v =>
        simp only [evalModGate, evalGate]
        rw [ih u, ih v, ← modByMonic_mul_eq hQ]
    · intro j
      simp only [evalModDAG, evalDAG, Fin.snoc_castSucc]
      exact ih j

/-- **Correctness of modular circuit evaluation (`ab03_evalModPoly_correct`):**
For every commutative ring `R`, arithmetic circuit `C`, Kronecker base `D`, and monic modulus `Q`,
gate-by-gate modular evaluation computes `(kroneckerMap D (evalPoly C)) %ₘ Q`. -/
theorem ab03_evalModPoly_correct {R : Type} [CommRing R] {n : ℕ}
    (C : ArithCircuit R n) (D : ℕ) (Q : Polynomial R) (hQ : Q.Monic) :
    evalModPoly C D Q = (kroneckerMap D (evalPoly C)) %ₘ Q := by
  rw [kroneckerMap_evalPoly]
  exact evalModDAG_eq_modByMonic D Q hQ C.dag C.out

/-- **Intermediate degree bound (`ab03_evalModPoly_intermediate_deg_lt`):**
When `Q` is monic of degree `≥ 1`, *every* intermediate wire produced by `evalModDAG D Q C.dag`
has degree strictly below `Q.natDegree`, even when `deg(kroneckerMap D (evalPoly C))` is
exponential (`≈ D ^ n`). -/
theorem ab03_evalModPoly_intermediate_deg_lt {R : Type} [CommRing R] {n s : ℕ}
    (D : ℕ) (Q : Polynomial R) (hQ : Q.Monic) (hdeg : 0 < Q.natDegree)
    (dag : ArithCircuitDAG R n s) (w : Fin s) :
    (evalModDAG D Q dag w).natDegree < Q.natDegree := by
  rw [evalModDAG_eq_modByMonic D Q hQ dag w]
  have hQne1 : Q ≠ 1 := by
    intro h1
    rw [h1, Polynomial.natDegree_one] at hdeg
    exact Nat.lt_irrefl 0 hdeg
  exact Polynomial.natDegree_modByMonic_lt _ hQ hQne1

/-- Accounting model for ring operations in `evalModPoly C D Q`: each precomputed variable power
`X^(D^i) mod Q` uses `powModPolyMulCount D` modular multiplications, and each of the `s` circuit
gates uses at most `1` modular polynomial operation of cost `4 * (r + 1)^2` ring operations where
`r = deg(Q)`. -/
def evalModPolyRingOps (n s D r : ℕ) : ℕ :=
  (n * powModPolyMulCount D + s) * (4 * (r + 1) ^ 2)

/-- Explicit polynomial-time operation count for `evalModPoly`:
`evalModPolyRingOps n s D r ≤ (2 * n * (Nat.log 2 D + 1) + s) * (4 * (r + 1)^2)`, i.e.,
`O((n · log D + |C|) · deg(Q)^2)` ring operations. -/
theorem evalModPolyRingOps_le (n s D r : ℕ) :
    evalModPolyRingOps n s D r ≤
      (2 * n * (Nat.log 2 D + 1) + s) * (4 * (r + 1) ^ 2) := by
  unfold evalModPolyRingOps
  have hmul : n * powModPolyMulCount D ≤ 2 * n * (Nat.log 2 D + 1) := by
    calc
      n * powModPolyMulCount D ≤ n * (2 * (Nat.log 2 D + 1)) :=
        Nat.mul_le_mul_left n (powModPolyMulCount_le D)
      _ = 2 * n * (Nat.log 2 D + 1) := by ring
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hmul s)

/-- Degree of a finite product of monic polynomials over any nontrivial commutative ring equals the
sum of their degrees. -/
theorem natDegree_finset_prod_monic {R : Type} [CommRing R] [Nontrivial R] {ι : Type*}
    (s : Finset ι) (Q : ι → Polynomial R) (hmon : ∀ i ∈ s, (Q i).Monic) :
    (∏ i ∈ s, Q i).natDegree = ∑ i ∈ s, (Q i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_mon : (Q a).Monic := hmon a (Finset.mem_insert_self a t)
    have ht_mon : (∏ i ∈ t, Q i).Monic :=
      Polynomial.monic_prod_of_monic t Q (fun i hi => hmon i (Finset.mem_insert_of_mem hi))
    rw [ha_mon.natDegree_mul ht_mon, ih (fun i hi => hmon i (Finset.mem_insert_of_mem hi))]

/-- If a monic polynomial `d` divides a nonzero polynomial `f` over a nontrivial commutative ring,
then `d.natDegree ≤ f.natDegree`. -/
theorem natDegree_le_of_monic_dvd {R : Type} [CommRing R] [Nontrivial R] {d f : Polynomial R}
    (hd : d.Monic) (hf : f ≠ 0) (hdvd : d ∣ f) : d.natDegree ≤ f.natDegree := by
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hf hq
  rw [hq, hd.natDegree_mul' hq_ne]
  exact Nat.le_add_right _ _

/-- **Key Theorem 2 — Polynomial CRT / Distinct-Factor Bound (`ab03_poly_crt_bad_moduli_bound`):**
Over any field `F`, let `f : Polynomial F` be nonzero and let `Q : ι → Polynomial F` be pairwise
coprime on a finite index set `S`, with every `Q i` nonzero and of degree `≥ r`. Then
`#{i ∈ S : Q i ∣ f} * r ≤ f.natDegree`. -/
theorem ab03_poly_crt_bad_moduli_bound {F : Type} [Field F] {ι : Type*} [DecidableEq ι]
    (f : Polynomial F) (hf : f ≠ 0) (S : Finset ι) (Q : ι → Polynomial F) (r : ℕ)
    [DecidablePred (fun i => Q i ∣ f)]
    (hcop : Set.Pairwise (S : Set ι) (fun i j => IsCoprime (Q i) (Q j)))
    (hQne : ∀ i ∈ S, Q i ≠ 0) (hdeg : ∀ i ∈ S, r ≤ (Q i).natDegree) :
    (S.filter (fun i => Q i ∣ f)).card * r ≤ f.natDegree := by
  let B := S.filter (fun i => Q i ∣ f)
  have hB_sub : B ⊆ S := Finset.filter_subset _ _
  have hB_cop : Set.Pairwise (B : Set ι) (fun i j => IsCoprime (Q i) (Q j)) :=
    hcop.mono (Finset.coe_subset.mpr hB_sub)
  have hprod_dvd : (∏ i ∈ B, Q i) ∣ f :=
    Finset.prod_dvd_of_coprime hB_cop (fun i hi => (Finset.mem_filter.mp hi).2)
  have hprod_deg_le : (∏ i ∈ B, Q i).natDegree ≤ f.natDegree :=
    Polynomial.natDegree_le_of_dvd hprod_dvd hf
  have hprod_deg_eq : (∏ i ∈ B, Q i).natDegree = ∑ i ∈ B, (Q i).natDegree :=
    Polynomial.natDegree_prod B Q (fun i hi => hQne i (hB_sub hi))
  have hsum_ge : B.card * r ≤ ∑ i ∈ B, (Q i).natDegree := by
    calc
      B.card * r = ∑ _i ∈ B, r := by simp
      _ ≤ ∑ i ∈ B, (Q i).natDegree :=
        Finset.sum_le_sum (fun i hi => hdeg i (hB_sub hi))
  exact le_trans hsum_ge (hprod_deg_eq ▸ hprod_deg_le)

/-- Division form of `ab03_poly_crt_bad_moduli_bound`: when `f.natDegree ≤ M` and `0 < r`,
at most `M / r` moduli in `S` divide `f`. -/
theorem ab03_poly_crt_bad_moduli_card_le_div {F : Type} [Field F] {ι : Type*} [DecidableEq ι]
    (f : Polynomial F) (hf : f ≠ 0) (M : ℕ) (hfM : f.natDegree ≤ M)
    (S : Finset ι) (Q : ι → Polynomial F) (r : ℕ) (hr : 0 < r)
    [DecidablePred (fun i => Q i ∣ f)]
    (hcop : Set.Pairwise (S : Set ι) (fun i j => IsCoprime (Q i) (Q j)))
    (hQne : ∀ i ∈ S, Q i ≠ 0) (hdeg : ∀ i ∈ S, r ≤ (Q i).natDegree) :
    (S.filter (fun i => Q i ∣ f)).card ≤ M / r := by
  have h := ab03_poly_crt_bad_moduli_bound f hf S Q r hcop hQne hdeg
  exact (Nat.le_div_iff_mul_le hr).mpr (le_trans h hfM)

/-- Commutative-ring generalization of `ab03_poly_crt_bad_moduli_bound` for monic pairwise coprime
moduli over any nontrivial `CommRing R` (no field hypothesis needed). -/
theorem ab03_poly_crt_bad_moduli_bound_monic {R : Type} [CommRing R] [Nontrivial R]
    {ι : Type*} [DecidableEq ι]
    (f : Polynomial R) (hf : f ≠ 0) (S : Finset ι) (Q : ι → Polynomial R) (r : ℕ)
    [DecidablePred (fun i => Q i ∣ f)]
    (hcop : Set.Pairwise (S : Set ι) (fun i j => IsCoprime (Q i) (Q j)))
    (hmon : ∀ i ∈ S, (Q i).Monic) (hdeg : ∀ i ∈ S, r ≤ (Q i).natDegree) :
    (S.filter (fun i => Q i ∣ f)).card * r ≤ f.natDegree := by
  let B := S.filter (fun i => Q i ∣ f)
  have hB_sub : B ⊆ S := Finset.filter_subset _ _
  have hB_cop : Set.Pairwise (B : Set ι) (fun i j => IsCoprime (Q i) (Q j)) :=
    hcop.mono (Finset.coe_subset.mpr hB_sub)
  have hprod_dvd : (∏ i ∈ B, Q i) ∣ f :=
    Finset.prod_dvd_of_coprime hB_cop (fun i hi => (Finset.mem_filter.mp hi).2)
  have hprod_mon : (∏ i ∈ B, Q i).Monic :=
    Polynomial.monic_prod_of_monic B Q (fun i hi => hmon i (hB_sub hi))
  have hprod_deg_le : (∏ i ∈ B, Q i).natDegree ≤ f.natDegree :=
    natDegree_le_of_monic_dvd hprod_mon hf hprod_dvd
  have hprod_deg_eq : (∏ i ∈ B, Q i).natDegree = ∑ i ∈ B, (Q i).natDegree :=
    natDegree_finset_prod_monic B Q (fun i hi => hmon i (hB_sub hi))
  have hsum_ge : B.card * r ≤ ∑ i ∈ B, (Q i).natDegree := by
    calc
      B.card * r = ∑ _i ∈ B, r := by simp
      _ ≤ ∑ i ∈ B, (Q i).natDegree :=
        Finset.sum_le_sum (fun i hi => hdeg i (hB_sub hi))
  exact le_trans hsum_ge (hprod_deg_eq ▸ hprod_deg_le)

/-- **Ring-homomorphism lifting of the polynomial CRT bound (`ab03_ring_hom_dvd_bad_moduli`):**
Let `φ : R →+* F` be a ring homomorphism from a commutative ring `R` into a field `F`, and let
`f : Polynomial R` have nonzero reduction `f.map φ ≠ 0`. Across any finite family `Q : ι → R[X]`
whose images `(Q i).map φ` are pairwise coprime, nonzero, and of degree `≥ r`, at most
`⌊(f.map φ).natDegree / r⌋` (hence at most `⌊f.natDegree / r⌋`) moduli divide `f` in `R[X]`. -/
theorem ab03_ring_hom_dvd_bad_moduli {R F : Type} [CommRing R] [Field F]
    {ι : Type*} [DecidableEq ι] (φ : R →+* F)
    (f : Polynomial R) (hfφ : f.map φ ≠ 0) (S : Finset ι) (Q : ι → Polynomial R) (r : ℕ)
    [DecidablePred (fun i => Q i ∣ f)]
    (hcop : Set.Pairwise (S : Set ι) (fun i j => IsCoprime ((Q i).map φ) ((Q j).map φ)))
    (hQne : ∀ i ∈ S, (Q i).map φ ≠ 0) (hdeg : ∀ i ∈ S, r ≤ ((Q i).map φ).natDegree) :
    (S.filter (fun i => Q i ∣ f)).card * r ≤ (f.map φ).natDegree := by
  classical
  have hsub : S.filter (fun i => Q i ∣ f) ⊆ S.filter (fun i => (Q i).map φ ∣ f.map φ) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiS, hdvd⟩
    refine Finset.mem_filter.mpr ⟨hiS, ?_⟩
    rcases hdvd with ⟨q, hq⟩
    exact ⟨q.map φ, by rw [hq, Polynomial.map_mul]⟩
  have hcard : (S.filter (fun i => Q i ∣ f)).card ≤
      (S.filter (fun i => (Q i).map φ ∣ f.map φ)).card := Finset.card_le_card hsub
  exact le_trans (Nat.mul_le_mul_right r hcard)
    (ab03_poly_crt_bad_moduli_bound (f.map φ) hfφ S (fun i => (Q i).map φ) r hcop hQne hdeg)

/-- Combined circuit-level CRT bad-moduli bound: for any nonzero arithmetic circuit `C` over a field
`F` with all individual variable degrees `< D` (`1 ≤ D`), across any pairwise coprime family of
monic moduli `Q_i` of degree `≥ r`, at most `(D ^ n - 1) / r` moduli produce `evalModPoly C D Q_i = 0`. -/
theorem ab03_circuit_bad_moduli_bound {F : Type} [Field F] {n : ℕ} {ι : Type*} [DecidableEq ι]
    (C : ArithCircuit F n) (hC : evalPoly C ≠ 0) (D : ℕ) (hD : 1 ≤ D)
    (hdeg : ∀ i : Fin n, (evalPoly C).degreeOf i < D)
    (S : Finset ι) (Q : ι → Polynomial F) (r : ℕ)
    [DecidablePred (fun i => evalModPoly C D (Q i) = 0)]
    (hcop : Set.Pairwise (S : Set ι) (fun i j => IsCoprime (Q i) (Q j)))
    (hmon : ∀ i ∈ S, (Q i).Monic) (hQdeg : ∀ i ∈ S, r ≤ (Q i).natDegree) :
    (S.filter (fun i => evalModPoly C D (Q i) = 0)).card * r ≤ D ^ n - 1 := by
  classical
  have hKne : kroneckerMap D (evalPoly C) ≠ 0 :=
    (ab03_kronecker_univariate_nonvanishing D (evalPoly C) hdeg).mp hC
  have hKdeg : (kroneckerMap D (evalPoly C)).natDegree ≤ D ^ n - 1 :=
    kroneckerMap_natDegree_le_sub_one D hD (evalPoly C) hdeg
  have hfilt : S.filter (fun i => evalModPoly C D (Q i) = 0) =
      S.filter (fun i => Q i ∣ kroneckerMap D (evalPoly C)) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, hev⟩
      refine ⟨hi, (Polynomial.modByMonic_eq_zero_iff_dvd (hmon i hi)).mp ?_⟩
      rwa [← ab03_evalModPoly_correct C D (Q i) (hmon i hi)]
    · rintro ⟨hi, hdvd⟩
      refine ⟨hi, ?_⟩
      rw [ab03_evalModPoly_correct C D (Q i) (hmon i hi)]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (hmon i hi)).mpr hdvd
  rw [hfilt]
  exact le_trans (ab03_poly_crt_bad_moduli_bound (kroneckerMap D (evalPoly C)) hKne S Q r
    hcop (fun i hi => (hmon i hi).ne_zero) hQdeg) hKdeg

end PNP.AB03
