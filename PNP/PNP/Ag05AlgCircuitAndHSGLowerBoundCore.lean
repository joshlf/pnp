/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Algebraic DAG Circuits, Strassen Homogenization, and Hitting-Set Lower Bounds (Agrawal 2005)

This module develops the algebraic-circuit foundation and Direction 1 of Manindra Agrawal,
*"Proving Lower Bounds Via Pseudo-random Generators"*, *25th FSTTCS 2005*, LNCS 3821,
pp. 92–105 (`doi:10.1007/11590156_6`).

1. **Concrete Algebraic DAG Circuits (`AlgDAG`, `AlgCircuit`):**
   A topological straight-line program (directed acyclic graph) over a commutative semiring `𝔽`
   in `n` variables with gates `const`, `var`, `add`, `mul`, and `scale`. Sharing is native:
   gate `k` may reference any earlier wires `< k` arbitrarily many times without tree blowup.
   An `AlgDAG.Extends` relation makes incremental DAG construction (`push`, `sumWires`,
   `composeCircuit`, `shiftVarsCircuit`, Strassen homogenization) completely modular.
2. **Degree Truncation and Strassen Homogeneous Component Extraction (`homogTruncCircuit`):**
   Defines exact polynomial degree truncation `truncDeg D p` (sum of homogeneous components of
   degree `≤ D`) and compiles any circuit `C : AlgCircuit 𝔽 n` into an algebraic DAG circuit
   computing `truncDeg D C.evalPoly` of size `≤ C.size * ((D + 1) * (2 * D + 3)) + (D + 2)`.
3. **Direction 1 — Black-Box PIT / Hitting Set ⇒ Hard Multilinear Polynomial:**
   For any finite monomial basis `B : Finset (Fin n →₀ ℕ)` and any hitting set
   `H : Fin s → (Fin n → 𝔽)` with `s < B.card`, finite-dimensional rank-nullity on the
   `s × |B|` evaluation map produces a nonzero polynomial `Q` supported on `B` that vanishes at
   every point of `H`. Specializing `B` to the `2^n` multilinear monomials yields a nonzero
   multilinear polynomial `Q` (`totalDegree ≤ n`) vanishing on `H` (`ag05_hsg_vanishing_multilinear`),
   which therefore cannot be computed by any `AlgCircuit 𝔽 n` of size `≤ S` whenever `H` hits
   `Circ(n, d, S)` with `n ≤ d` (`ag05_hsg_implies_hard_multilinear_poly`).
-/

namespace PNP.Ag05AlgCircuitAndHSGLowerBoundCore

open MvPolynomial

/-! ## Section 1: Concrete Algebraic DAG Circuits -/

/-- A single gate at topological index `k` of an `n`-variable algebraic DAG over `𝔽`.
All predecessor wire indices are strictly less than `k`, enforcing acyclicity by type. -/
inductive AlgGate (𝔽 : Type*) (n : ℕ) (k : ℕ) where
  -- Constant scalar `c ∈ 𝔽`.
  | const (c : 𝔽)
  -- Input indeterminate `X_i` for `i : Fin n`.
  | var (i : Fin n)
  -- Sum of two earlier wires `u, v < k`.
  | add (u v : Fin k)
  -- Product of two earlier wires `u, v < k`.
  | mul (u v : Fin k)
  -- Scalar multiple `c · u` of an earlier wire `u < k`.
  | scale (c : 𝔽) (u : Fin k)

/-- Cast the wire-index bound of an `AlgGate` along an equality `k₁ = k₂`. -/
def AlgGate.cast {𝔽 : Type*} {n k₁ k₂ : ℕ} (h : k₁ = k₂) :
    AlgGate 𝔽 n k₁ → AlgGate 𝔽 n k₂
  | .const c => .const c
  | .var i => .var i
  | .add u v => .add (u.cast h) (v.cast h)
  | .mul u v => .mul (u.cast h) (v.cast h)
  | .scale c u => .scale c (u.cast h)

/-- Casting a gate along `rfl` is the identity. -/
@[simp] theorem AlgGate.cast_rfl {𝔽 : Type*} {n k : ℕ} (g : AlgGate 𝔽 n k) :
    g.cast rfl = g := by
  cases g <;> rfl

/-- An open `n`-variable algebraic DAG (straight-line program without a designated output wire)
over `𝔽`, storing `numGates` topologically ordered gates. -/
structure AlgDAG (𝔽 : Type*) (n : ℕ) where
  -- Total number of gates (wires) in the DAG.
  numGates : ℕ
  -- The gate definition at each topological index `k < numGates`.
  gate : (k : Fin numGates) → AlgGate 𝔽 n k.val

/-- An `n`-variable algebraic circuit over `𝔽`: an `AlgDAG` together with a designated output wire. -/
structure AlgCircuit (𝔽 : Type*) (n : ℕ) extends AlgDAG 𝔽 n where
  -- Designated output wire index.
  out : Fin numGates

/-- Syntactic gate count (circuit size) of an `AlgCircuit`. -/
def AlgCircuit.size {𝔽 : Type*} {n : ℕ} (C : AlgCircuit 𝔽 n) : ℕ :=
  C.numGates

/-- Formal polynomial computed at wire `k < G.numGates` of an algebraic DAG `G`. -/
noncomputable def AlgDAG.evalWire {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (G : AlgDAG 𝔽 n) (k : ℕ) (hk : k < G.numGates) : MvPolynomial (Fin n) 𝔽 :=
  match G.gate ⟨k, hk⟩ with
  | .const c => C c
  | .var i => X i
  | .add u v =>
      G.evalWire u.val (lt_trans u.isLt hk) + G.evalWire v.val (lt_trans v.isLt hk)
  | .mul u v =>
      G.evalWire u.val (lt_trans u.isLt hk) * G.evalWire v.val (lt_trans v.isLt hk)
  | .scale c u =>
      C c * G.evalWire u.val (lt_trans u.isLt hk)
termination_by k

/-- Unfolding equation for `AlgDAG.evalWire`. -/
theorem AlgDAG.evalWire_eq {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (G : AlgDAG 𝔽 n) (k : ℕ) (hk : k < G.numGates) :
    G.evalWire k hk =
      match G.gate ⟨k, hk⟩ with
      | .const c => C c
      | .var i => X i
      | .add u v =>
          G.evalWire u.val (lt_trans u.isLt hk) + G.evalWire v.val (lt_trans v.isLt hk)
      | .mul u v =>
          G.evalWire u.val (lt_trans u.isLt hk) * G.evalWire v.val (lt_trans v.isLt hk)
      | .scale c u =>
          C c * G.evalWire u.val (lt_trans u.isLt hk) := by
  rw [AlgDAG.evalWire]

/-- Direct scalar evaluation of wire `k < G.numGates` at an assignment `x : Fin n → 𝔽`. -/
def AlgDAG.evalWireAt {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (G : AlgDAG 𝔽 n) (x : Fin n → 𝔽) (k : ℕ) (hk : k < G.numGates) : 𝔽 :=
  match G.gate ⟨k, hk⟩ with
  | .const c => c
  | .var i => x i
  | .add u v =>
      G.evalWireAt x u.val (lt_trans u.isLt hk) + G.evalWireAt x v.val (lt_trans v.isLt hk)
  | .mul u v =>
      G.evalWireAt x u.val (lt_trans u.isLt hk) * G.evalWireAt x v.val (lt_trans v.isLt hk)
  | .scale c u =>
      c * G.evalWireAt x u.val (lt_trans u.isLt hk)
termination_by k

/-- Direct scalar evaluation of a wire agrees with evaluating its formal `MvPolynomial`. -/
theorem AlgDAG.evalWireAt_eq_eval {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (G : AlgDAG 𝔽 n) (x : Fin n → 𝔽) (k : ℕ) (hk : k < G.numGates) :
    G.evalWireAt x k hk = MvPolynomial.eval x (G.evalWire k hk) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [AlgDAG.evalWireAt, AlgDAG.evalWire_eq]
    cases G.gate ⟨k, hk⟩ with
    | const c => simp
    | var i => simp
    | add u v =>
      simp only [map_add]
      rw [ih u.val u.isLt (lt_trans u.isLt hk), ih v.val v.isLt (lt_trans v.isLt hk)]
    | mul u v =>
      simp only [map_mul]
      rw [ih u.val u.isLt (lt_trans u.isLt hk), ih v.val v.isLt (lt_trans v.isLt hk)]
    | scale c u =>
      simp only [map_mul, eval_C]
      rw [ih u.val u.isLt (lt_trans u.isLt hk)]

/-- Formal `n`-variate polynomial computed at the output wire of an algebraic circuit `C`. -/
noncomputable def AlgCircuit.evalPoly {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (C : AlgCircuit 𝔽 n) : MvPolynomial (Fin n) 𝔽 :=
  C.toAlgDAG.evalWire C.out.val C.out.isLt

/-- Direct scalar evaluation of an algebraic circuit `C` at a point `x : Fin n → 𝔽`. -/
def AlgCircuit.evalAt {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (C : AlgCircuit 𝔽 n) (x : Fin n → 𝔽) : 𝔽 :=
  C.toAlgDAG.evalWireAt x C.out.val C.out.isLt

/-- Direct scalar evaluation of a circuit agrees with evaluating `C.evalPoly` at `x`. -/
theorem AlgCircuit.evalAt_eq_eval {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (C : AlgCircuit 𝔽 n) (x : Fin n → 𝔽) :
    C.evalAt x = MvPolynomial.eval x C.evalPoly :=
  C.toAlgDAG.evalWireAt_eq_eval x C.out.val C.out.isLt

/-- Syntactic upper bound on the total degree of wire `k < G.numGates`. -/
def AlgDAG.wireDegBound {𝔽 : Type*} {n : ℕ}
    (G : AlgDAG 𝔽 n) (k : ℕ) (hk : k < G.numGates) : ℕ :=
  match G.gate ⟨k, hk⟩ with
  | .const _ => 0
  | .var _ => 1
  | .add u v =>
      max (G.wireDegBound u.val (lt_trans u.isLt hk))
        (G.wireDegBound v.val (lt_trans v.isLt hk))
  | .mul u v =>
      G.wireDegBound u.val (lt_trans u.isLt hk) + G.wireDegBound v.val (lt_trans v.isLt hk)
  | .scale _ u =>
      G.wireDegBound u.val (lt_trans u.isLt hk)
termination_by k

/-- Syntactic total-degree bound at the output wire of an algebraic circuit. -/
def AlgCircuit.degBound {𝔽 : Type*} {n : ℕ} (C : AlgCircuit 𝔽 n) : ℕ :=
  C.toAlgDAG.wireDegBound C.out.val C.out.isLt

/-- The total degree of every wire polynomial is bounded above by its syntactic degree bound. -/
theorem AlgDAG.totalDegree_evalWire_le {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (G : AlgDAG 𝔽 n) (k : ℕ) (hk : k < G.numGates) :
    (G.evalWire k hk).totalDegree ≤ G.wireDegBound k hk := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [AlgDAG.evalWire_eq, AlgDAG.wireDegBound]
    cases G.gate ⟨k, hk⟩ with
    | const c => simp [totalDegree_C]
    | var i =>
      refine le_trans (totalDegree_monomial_le (Finsupp.single i 1) (1 : 𝔽)) ?_
      simp
    | add u v =>
      refine le_trans (totalDegree_add _ _) ?_
      exact max_le_max (ih u.val u.isLt (lt_trans u.isLt hk))
        (ih v.val v.isLt (lt_trans v.isLt hk))
    | mul u v =>
      refine le_trans (totalDegree_mul _ _) ?_
      exact Nat.add_le_add (ih u.val u.isLt (lt_trans u.isLt hk))
        (ih v.val v.isLt (lt_trans v.isLt hk))
    | scale c u =>
      refine le_trans (totalDegree_mul _ _) ?_
      simp only [totalDegree_C, zero_add]
      exact ih u.val u.isLt (lt_trans u.isLt hk)

/-- The total degree of `C.evalPoly` is bounded above by `C.degBound`. -/
theorem AlgCircuit.totalDegree_evalPoly_le {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (C : AlgCircuit 𝔽 n) : C.evalPoly.totalDegree ≤ C.degBound :=
  C.toAlgDAG.totalDegree_evalWire_le C.out.val C.out.isLt

/-- The class `HasAlgCircuit d S P` holds when `P` has total degree `≤ d` and is computed
by an algebraic DAG circuit of size `≤ S`. -/
def HasAlgCircuit {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (d S : ℕ) (P : MvPolynomial (Fin n) 𝔽) : Prop :=
  P.totalDegree ≤ d ∧ ∃ C : AlgCircuit 𝔽 n, C.evalPoly = P ∧ C.size ≤ S

/-! ## Section 2: Modular Algebraic DAG Builders (`Extends`, `push`, `sumWires`, `composeCircuit`) -/

/-- The empty `n`-variable algebraic DAG with zero gates. -/
def AlgDAG.empty (𝔽 : Type*) (n : ℕ) : AlgDAG 𝔽 n where
  numGates := 0
  gate k := nomatch k

/-- `G₂.Extends G₁` means `G₂` contains at least as many gates as `G₁` and agrees identically
with `G₁` on all gates `k < G₁.numGates`. -/
structure AlgDAG.Extends {𝔽 : Type*} {n : ℕ} (G₂ G₁ : AlgDAG 𝔽 n) : Prop where
  -- Gate count monotonicity.
  le_gates : G₁.numGates ≤ G₂.numGates
  -- Gate definitions agree on the prefix `k < G₁.numGates`.
  gate_eq : ∀ (k : ℕ) (hk : k < G₁.numGates),
    G₂.gate ⟨k, lt_of_lt_of_le hk le_gates⟩ = G₁.gate ⟨k, hk⟩

/-- `AlgDAG.Extends` is reflexive. -/
theorem AlgDAG.Extends.refl {𝔽 : Type*} {n : ℕ} (G : AlgDAG 𝔽 n) : G.Extends G :=
  ⟨le_rfl, fun _ _ => rfl⟩

/-- `AlgDAG.Extends` is transitive. -/
theorem AlgDAG.Extends.trans {𝔽 : Type*} {n : ℕ} {G₃ G₂ G₁ : AlgDAG 𝔽 n}
    (h₃₂ : G₃.Extends G₂) (h₂₁ : G₂.Extends G₁) : G₃.Extends G₁ :=
  ⟨le_trans h₂₁.le_gates h₃₂.le_gates, fun k hk => by
    rw [h₃₂.gate_eq k (lt_of_lt_of_le hk h₂₁.le_gates), h₂₁.gate_eq k hk]⟩

/-- Extending a DAG preserves the polynomial computed at every pre-existing wire. -/
theorem AlgDAG.Extends.evalWire_eq {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    {G₂ G₁ : AlgDAG 𝔽 n} (h : G₂.Extends G₁) (k : ℕ) (hk : k < G₁.numGates) :
    G₂.evalWire k (lt_of_lt_of_le hk h.le_gates) = G₁.evalWire k hk := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [AlgDAG.evalWire_eq G₂, AlgDAG.evalWire_eq G₁, h.gate_eq k hk]
    cases G₁.gate ⟨k, hk⟩ with
    | const c => rfl
    | var i => rfl
    | add u v =>
      dsimp only
      rw [ih u.val u.isLt (lt_trans u.isLt hk), ih v.val v.isLt (lt_trans v.isLt hk)]
    | mul u v =>
      dsimp only
      rw [ih u.val u.isLt (lt_trans u.isLt hk), ih v.val v.isLt (lt_trans v.isLt hk)]
    | scale c u =>
      dsimp only
      rw [ih u.val u.isLt (lt_trans u.isLt hk)]

/-- Lift a wire index `w : Fin G₁.numGates` into an extending DAG `G₂`. -/
def AlgDAG.Extends.liftWire {𝔽 : Type*} {n : ℕ} {G₂ G₁ : AlgDAG 𝔽 n}
    (h : G₂.Extends G₁) (w : Fin G₁.numGates) : Fin G₂.numGates :=
  ⟨w.val, lt_of_lt_of_le w.isLt h.le_gates⟩

/-- Evaluating a lifted wire in `G₂` yields the same polynomial as evaluating it in `G₁`. -/
theorem AlgDAG.Extends.evalWire_lift {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    {G₂ G₁ : AlgDAG 𝔽 n} (h : G₂.Extends G₁) (w : Fin G₁.numGates) :
    G₂.evalWire (h.liftWire w).val (h.liftWire w).isLt = G₁.evalWire w.val w.isLt :=
  h.evalWire_eq w.val w.isLt

/-- Result of extending a DAG `G` with an output payload `out` depending on the extended DAG. -/
structure AlgDAG.ExtRes {𝔽 : Type*} {n : ℕ} (G : AlgDAG 𝔽 n) (α : AlgDAG 𝔽 n → Type*) where
  -- The extended DAG.
  dag : AlgDAG 𝔽 n
  -- Proof that `dag` extends `G`.
  ext : dag.Extends G
  -- Output wires or data living in `dag`.
  out : α dag

/-- Append a single new gate `g` to an algebraic DAG `G`. -/
def AlgDAG.push {𝔽 : Type*} {n : ℕ} (G : AlgDAG 𝔽 n) (g : AlgGate 𝔽 n G.numGates) :
    AlgDAG 𝔽 n where
  numGates := G.numGates + 1
  gate k :=
    if hk : k.val < G.numGates then
      G.gate ⟨k.val, hk⟩
    else
      g.cast (by omega)

/-- The index of the newly pushed wire in `G.push g`. -/
def AlgDAG.lastWire {𝔽 : Type*} {n : ℕ} (G : AlgDAG 𝔽 n) (g : AlgGate 𝔽 n G.numGates) :
    Fin (G.push g).numGates :=
  ⟨G.numGates, Nat.lt_succ_self G.numGates⟩

/-- Gate count of `G.push g` is `G.numGates + 1`. -/
@[simp] theorem AlgDAG.numGates_push {𝔽 : Type*} {n : ℕ}
    (G : AlgDAG 𝔽 n) (g : AlgGate 𝔽 n G.numGates) :
    (G.push g).numGates = G.numGates + 1 := rfl

/-- `G.push g` extends `G`. -/
theorem AlgDAG.push_extends {𝔽 : Type*} {n : ℕ}
    (G : AlgDAG 𝔽 n) (g : AlgGate 𝔽 n G.numGates) :
    (G.push g).Extends G :=
  ⟨Nat.le_succ G.numGates, fun k hk => by simp [AlgDAG.push, hk]⟩

/-- The last gate of `G.push g` is definitionally `g`. -/
theorem AlgDAG.push_gate_last {𝔽 : Type*} {n : ℕ}
    (G : AlgDAG 𝔽 n) (g : AlgGate 𝔽 n G.numGates) :
    (G.push g).gate (G.lastWire g) = g := by
  simp [AlgDAG.push, AlgDAG.lastWire]

/-- Evaluating the newly pushed wire for a `const` gate yields `C c`. -/
theorem AlgDAG.evalWire_push_const {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (G : AlgDAG 𝔽 n) (c : 𝔽) (hk : G.numGates < (G.push (.const c)).numGates) :
    (G.push (.const c)).evalWire G.numGates hk = C c := by
  rw [AlgDAG.evalWire_eq]
  simp [AlgDAG.push]

/-- Evaluating the newly pushed wire for a `var` gate yields `X i`. -/
theorem AlgDAG.evalWire_push_var {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (G : AlgDAG 𝔽 n) (i : Fin n) (hk : G.numGates < (G.push (.var i)).numGates) :
    (G.push (.var i)).evalWire G.numGates hk = X i := by
  rw [AlgDAG.evalWire_eq]
  simp [AlgDAG.push]

/-- Evaluating the newly pushed wire for an `add` gate yields the sum of the two input wires. -/
theorem AlgDAG.evalWire_push_add {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (G : AlgDAG 𝔽 n) (u v : Fin G.numGates) (hk : G.numGates < (G.push (.add u v)).numGates) :
    (G.push (.add u v)).evalWire G.numGates hk =
      G.evalWire u.val u.isLt + G.evalWire v.val v.isLt := by
  rw [AlgDAG.evalWire_eq]
  have hgate : (G.push (.add u v)).gate ⟨G.numGates, hk⟩ = .add u v := by simp [AlgDAG.push]
  rw [hgate]
  dsimp only
  rw [(G.push_extends (.add u v)).evalWire_eq u.val u.isLt,
      (G.push_extends (.add u v)).evalWire_eq v.val v.isLt]

/-- Evaluating the newly pushed wire for a `mul` gate yields the product of the two input wires. -/
theorem AlgDAG.evalWire_push_mul {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (G : AlgDAG 𝔽 n) (u v : Fin G.numGates) (hk : G.numGates < (G.push (.mul u v)).numGates) :
    (G.push (.mul u v)).evalWire G.numGates hk =
      G.evalWire u.val u.isLt * G.evalWire v.val v.isLt := by
  rw [AlgDAG.evalWire_eq]
  have hgate : (G.push (.mul u v)).gate ⟨G.numGates, hk⟩ = .mul u v := by simp [AlgDAG.push]
  rw [hgate]
  dsimp only
  rw [(G.push_extends (.mul u v)).evalWire_eq u.val u.isLt,
      (G.push_extends (.mul u v)).evalWire_eq v.val v.isLt]

/-- Evaluating the newly pushed wire for a `scale` gate yields `C c` times the input wire. -/
theorem AlgDAG.evalWire_push_scale {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (G : AlgDAG 𝔽 n) (c : 𝔽) (u : Fin G.numGates)
    (hk : G.numGates < (G.push (.scale c u)).numGates) :
    (G.push (.scale c u)).evalWire G.numGates hk =
      C c * G.evalWire u.val u.isLt := by
  rw [AlgDAG.evalWire_eq]
  have hgate : (G.push (.scale c u)).gate ⟨G.numGates, hk⟩ = .scale c u := by simp [AlgDAG.push]
  rw [hgate]
  dsimp only
  rw [(G.push_extends (.scale c u)).evalWire_eq u.val u.isLt]

/-- Package a DAG `G` and an output wire `w` into an `AlgCircuit`. -/
def AlgDAG.toCircuit {𝔽 : Type*} {n : ℕ} (G : AlgDAG 𝔽 n) (w : Fin G.numGates) :
    AlgCircuit 𝔽 n where
  toAlgDAG := G
  out := w

/-- Accumulate a list of natural wire indices `ws` (all `< G.numGates`) onto an accumulator wire
`acc` by repeated binary addition, adding `ws.length` gates. -/
def AlgDAG.addWiresNat {𝔽 : Type*} {n : ℕ} (G : AlgDAG 𝔽 n)
    (acc : Fin G.numGates) :
    (ws : List ℕ) → (∀ w ∈ ws, w < G.numGates) →
      G.ExtRes (fun G' => Fin G'.numGates)
  | [], _ => ⟨G, AlgDAG.Extends.refl G, acc⟩
  | w :: rest, hws =>
      have hw : w < G.numGates := hws w (List.mem_cons_self ..)
      let g := AlgGate.add acc ⟨w, hw⟩
      let G₁ := G.push g
      let ext₁ : G₁.Extends G := G.push_extends g
      let acc₁ : Fin G₁.numGates := G.lastWire g
      let hrest : ∀ u ∈ rest, u < G₁.numGates := fun u hu =>
        lt_of_lt_of_le (hws u (List.mem_cons_of_mem w hu)) ext₁.le_gates
      let res₂ := G₁.addWiresNat acc₁ rest hrest
      ⟨res₂.dag, res₂.ext.trans ext₁, res₂.out⟩

/-- Exact gate count of `addWiresNat`: adds `ws.length` gates. -/
theorem AlgDAG.addWiresNat_numGates {𝔽 : Type*} {n : ℕ} (G : AlgDAG 𝔽 n)
    (acc : Fin G.numGates) (ws : List ℕ) (hws : ∀ w ∈ ws, w < G.numGates) :
    (G.addWiresNat acc ws hws).dag.numGates = G.numGates + ws.length := by
  induction ws generalizing G with
  | nil => simp [AlgDAG.addWiresNat]
  | cons w rest ih =>
    simp only [AlgDAG.addWiresNat, List.length_cons]
    rw [ih]
    simp only [AlgDAG.numGates_push]
    omega

/-- Polynomial computed by `addWiresNat` is `evalWire acc` plus the sum of `evalWire` on `ws`. -/
theorem AlgDAG.addWiresNat_eval {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ} (G : AlgDAG 𝔽 n)
    (acc : Fin G.numGates) (ws : List ℕ) (hws : ∀ w ∈ ws, w < G.numGates) :
    let res := G.addWiresNat acc ws hws
    res.dag.evalWire res.out.val res.out.isLt =
      G.evalWire acc.val acc.isLt +
        (ws.attach.map (fun ⟨w, hw⟩ => G.evalWire w (hws w hw))).sum := by
  induction ws generalizing G with
  | nil => simp [AlgDAG.addWiresNat]
  | cons w rest ih =>
    dsimp only [AlgDAG.addWiresNat]
    set hw : w < G.numGates := hws w (List.mem_cons_self ..)
    set g := AlgGate.add acc ⟨w, hw⟩
    set ext₁ := G.push_extends g
    rw [ih (G.push g) (G.lastWire g)]
    simp only [AlgDAG.lastWire]
    rw [AlgDAG.evalWire_push_add]
    have hmap :
        (rest.attach.map (fun ⟨u, hu⟩ =>
          (G.push g).evalWire u (lt_of_lt_of_le (hws u (List.mem_cons_of_mem w hu)) ext₁.le_gates))) =
        (rest.attach.map (fun ⟨u, hu⟩ =>
          G.evalWire u (hws u (List.mem_cons_of_mem w hu)))) := by
      congr 1; funext ⟨u, hu⟩
      exact ext₁.evalWire_eq u (hws u (List.mem_cons_of_mem w hu))
    rw [hmap]
    simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map]
    rw [add_assoc]
    rfl

/-- Sum a list of wires `ws : List (Fin G.numGates)` in `G` (emitting `const 0` for the empty list).
Adds at most `ws.length + 1` gates. -/
def AlgDAG.sumWires {𝔽 : Type*} [Zero 𝔽] {n : ℕ} (G : AlgDAG 𝔽 n)
    (ws : List (Fin G.numGates)) : G.ExtRes (fun G' => Fin G'.numGates) :=
  match ws with
  | [] => ⟨G.push (.const 0), G.push_extends (.const 0), G.lastWire (.const 0)⟩
  | w :: rest =>
      G.addWiresNat w (rest.map Fin.val) (fun u hu => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
        exact x.isLt)

/-- Gate-count bound for `sumWires`: adds at most `ws.length + 1` gates. -/
theorem AlgDAG.sumWires_numGates_le {𝔽 : Type*} [Zero 𝔽] {n : ℕ} (G : AlgDAG 𝔽 n)
    (ws : List (Fin G.numGates)) :
    (G.sumWires ws).dag.numGates ≤ G.numGates + ws.length + 1 := by
  cases ws with
  | nil => simp [AlgDAG.sumWires]
  | cons w rest =>
    simp only [AlgDAG.sumWires, AlgDAG.addWiresNat_numGates, List.length_map, List.length_cons]
    omega

/-- Tight gate-count formula for nonempty `sumWires`: adds `rest.length` gates. -/
theorem AlgDAG.sumWires_cons_numGates {𝔽 : Type*} [Zero 𝔽] {n : ℕ} (G : AlgDAG 𝔽 n)
    (w : Fin G.numGates) (rest : List (Fin G.numGates)) :
    (G.sumWires (w :: rest)).dag.numGates = G.numGates + rest.length := by
  simp [AlgDAG.sumWires, AlgDAG.addWiresNat_numGates]

private theorem sum_attach_cons {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ} (G : AlgDAG 𝔽 n)
    (a : ℕ) (l : List ℕ) (h : ∀ u ∈ a :: l, u < G.numGates) :
    ((a :: l).attach.map (fun ⟨u, hu⟩ => G.evalWire u (h u hu))).sum =
      G.evalWire a (h a (List.mem_cons_self ..)) +
        (l.attach.map (fun ⟨u, hu⟩ => G.evalWire u (h u (List.mem_cons_of_mem a hu)))).sum := by
  rw [List.attach_cons, List.map_cons, List.sum_cons, List.map_map]
  rfl

private theorem sum_attach_map_finVal {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ} (G : AlgDAG 𝔽 n)
    (rest : List (Fin G.numGates))
    (h : ∀ u ∈ rest.map Fin.val, u < G.numGates) :
    ((rest.map Fin.val).attach.map (fun ⟨u, hu⟩ => G.evalWire u (h u hu))).sum =
      (rest.map (fun x => G.evalWire x.val x.isLt)).sum := by
  induction rest with
  | nil => rfl
  | cons x xs ih =>
    exact (sum_attach_cons G x.val (xs.map Fin.val) h).trans (by
      rw [ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
      rfl)

/-- Polynomial computed by `sumWires` equals the sum of the polynomials of `ws`. -/
theorem AlgDAG.sumWires_eval {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ} (G : AlgDAG 𝔽 n)
    (ws : List (Fin G.numGates)) :
    let res := G.sumWires ws
    res.dag.evalWire res.out.val res.out.isLt =
      (ws.map (fun w => G.evalWire w.val w.isLt)).sum := by
  cases ws with
  | nil =>
    simp only [AlgDAG.sumWires, AlgDAG.lastWire, List.map_nil, List.sum_nil]
    rw [AlgDAG.evalWire_push_const, map_zero]
  | cons w rest =>
    simp only [AlgDAG.sumWires, List.map_cons, List.sum_cons]
    rw [AlgDAG.addWiresNat_eval]
    rw [sum_attach_map_finVal]

/-- Single-gate replay step used by `AlgDAG.replayPrefix`. -/
def AlgDAG.replayStep {𝔽 : Type*} {n m k : ℕ} (G₁ : AlgDAG 𝔽 n)
    (inp : Fin m → Fin G₁.numGates) (wmap : Fin k → Fin G₁.numGates)
    (g : AlgGate 𝔽 m k) : G₁.ExtRes (fun G₂ => Fin G₂.numGates) :=
  match g with
  | .const c => ⟨G₁.push (.const c), G₁.push_extends (.const c), G₁.lastWire (.const c)⟩
  | .var i => ⟨G₁, AlgDAG.Extends.refl G₁, inp i⟩
  | .add u v =>
      let gt := AlgGate.add (wmap u) (wmap v)
      ⟨G₁.push gt, G₁.push_extends gt, G₁.lastWire gt⟩
  | .mul u v =>
      let gt := AlgGate.mul (wmap u) (wmap v)
      ⟨G₁.push gt, G₁.push_extends gt, G₁.lastWire gt⟩
  | .scale c u =>
      let gt := AlgGate.scale c (wmap u)
      ⟨G₁.push gt, G₁.push_extends gt, G₁.lastWire gt⟩

/-- `replayStep` adds at most `1` gate. -/
theorem AlgDAG.replayStep_numGates_le {𝔽 : Type*} {n m k : ℕ} (G₁ : AlgDAG 𝔽 n)
    (inp : Fin m → Fin G₁.numGates) (wmap : Fin k → Fin G₁.numGates) (g : AlgGate 𝔽 m k) :
    (G₁.replayStep inp wmap g).dag.numGates ≤ G₁.numGates + 1 := by
  cases g <;> simp [AlgDAG.replayStep]

/-- Correctness of `replayStep` for a single gate `g`. -/
theorem AlgDAG.replayStep_eval {𝔽 : Type*} [CommSemiring 𝔽] {n m k : ℕ} (G₁ : AlgDAG 𝔽 n)
    (inp : Fin m → Fin G₁.numGates) (wmap : Fin k → Fin G₁.numGates) (g : AlgGate 𝔽 m k) :
    let res := G₁.replayStep inp wmap g
    res.dag.evalWire res.out.val res.out.isLt =
      match g with
      | .const c => C c
      | .var i => G₁.evalWire (inp i).val (inp i).isLt
      | .add u v => G₁.evalWire (wmap u).val (wmap u).isLt + G₁.evalWire (wmap v).val (wmap v).isLt
      | .mul u v => G₁.evalWire (wmap u).val (wmap u).isLt * G₁.evalWire (wmap v).val (wmap v).isLt
      | .scale c u => C c * G₁.evalWire (wmap u).val (wmap u).isLt := by
  cases g with
  | const c => exact G₁.evalWire_push_const c _
  | var i => rfl
  | add u v => exact G₁.evalWire_push_add (wmap u) (wmap v) _
  | mul u v => exact G₁.evalWire_push_mul (wmap u) (wmap v) _
  | scale c u => exact G₁.evalWire_push_scale c (wmap u) _

/-- Replay the first `k ≤ Q.numGates` gates of an `m`-variable circuit `Q` onto a base
`n`-variable DAG `G₀`, wiring input variable `i : Fin m` to existing wire `inp i : Fin G₀.numGates`. -/
def AlgDAG.replayPrefix {𝔽 : Type*} {n m : ℕ} (G₀ : AlgDAG 𝔽 n)
    (inp : Fin m → Fin G₀.numGates) (Q : AlgDAG 𝔽 m) :
    (k : ℕ) → (hk : k ≤ Q.numGates) → G₀.ExtRes (fun G => Fin k → Fin G.numGates)
  | 0, _ => ⟨G₀, AlgDAG.Extends.refl G₀, fun i => nomatch i⟩
  | k + 1, hk =>
      let prev := G₀.replayPrefix inp Q k (Nat.le_of_succ_le hk)
      let step := prev.dag.replayStep (fun i => prev.ext.liftWire (inp i)) prev.out (Q.gate ⟨k, hk⟩)
      let wmap' : Fin (k + 1) → Fin step.dag.numGates := fun j =>
        if hj : j.val < k then step.ext.liftWire (prev.out ⟨j.val, hj⟩) else step.out
      ⟨step.dag, step.ext.trans prev.ext, wmap'⟩

/-- Replaying `k` gates adds at most `k` gates to `G₀`. -/
theorem AlgDAG.replayPrefix_numGates_le {𝔽 : Type*} {n m : ℕ} (G₀ : AlgDAG 𝔽 n)
    (inp : Fin m → Fin G₀.numGates) (Q : AlgDAG 𝔽 m) (k : ℕ) (hk : k ≤ Q.numGates) :
    (G₀.replayPrefix inp Q k hk).dag.numGates ≤ G₀.numGates + k := by
  induction k with
  | zero => simp [AlgDAG.replayPrefix]
  | succ k ih =>
    dsimp only [AlgDAG.replayPrefix]
    have hprev := ih (Nat.le_of_succ_le hk)
    have hstep := AlgDAG.replayStep_numGates_le
      (G₀.replayPrefix inp Q k (Nat.le_of_succ_le hk)).dag
      (fun i => (G₀.replayPrefix inp Q k (Nat.le_of_succ_le hk)).ext.liftWire (inp i))
      (G₀.replayPrefix inp Q k (Nat.le_of_succ_le hk)).out (Q.gate ⟨k, hk⟩)
    exact le_trans hstep (by omega)

/-- Every replayed wire `j < k` evaluates to `MvPolynomial.bind₁ p (Q.evalWire j)`, where
`p i` is the polynomial of `inp i` in `G₀`. -/
theorem AlgDAG.replayPrefix_eval {𝔽 : Type*} [CommSemiring 𝔽] {n m : ℕ} (G₀ : AlgDAG 𝔽 n)
    (inp : Fin m → Fin G₀.numGates) (Q : AlgDAG 𝔽 m) (k : ℕ) (hk : k ≤ Q.numGates)
    (j : Fin k) :
    (G₀.replayPrefix inp Q k hk).dag.evalWire
        ((G₀.replayPrefix inp Q k hk).out j).val
        ((G₀.replayPrefix inp Q k hk).out j).isLt =
      MvPolynomial.bind₁ (fun i => G₀.evalWire (inp i).val (inp i).isLt)
        (Q.evalWire j.val (lt_of_lt_of_le j.isLt hk)) := by
  induction k with
  | zero => exact nomatch j
  | succ k ih =>
    have hprev := fun u => ih (Nat.le_of_succ_le hk) u
    dsimp only [AlgDAG.replayPrefix]
    set prev := G₀.replayPrefix inp Q k (Nat.le_of_succ_le hk)
    set step := prev.dag.replayStep (fun i => prev.ext.liftWire (inp i)) prev.out (Q.gate ⟨k, hk⟩)
    by_cases hj : j.val < k
    · simp only [hj, ↓reduceDIte]
      rw [step.ext.evalWire_lift, hprev ⟨j.val, hj⟩]
    · have hjk : j.val = k := by omega
      simp only [hj, ↓reduceDIte]
      have hQ : Q.evalWire j.val (lt_of_lt_of_le j.isLt hk) = Q.evalWire k hk := by congr 1
      rw [hQ, AlgDAG.evalWire_eq Q k hk]
      have hstep := prev.dag.replayStep_eval (fun i => prev.ext.liftWire (inp i)) prev.out
        (Q.gate ⟨k, hk⟩)
      rw [hstep]
      cases Q.gate ⟨k, hk⟩ with
      | const c => simp
      | var i =>
        dsimp only
        rw [prev.ext.evalWire_lift]
        simp
      | add u v =>
        dsimp only
        simp only [map_add]
        rw [hprev u, hprev v]
      | mul u v =>
        dsimp only
        simp only [map_mul]
        rw [hprev u, hprev v]
      | scale c u =>
        dsimp only
        simp only [map_mul, bind₁_C_right]
        rw [hprev u]

/-- Compose an `m`-variable algebraic circuit `Q` onto a base `n`-variable DAG `G₀` at input
wires `inp : Fin m → Fin G₀.numGates`, adding at most `Q.size` gates. -/
def AlgDAG.composeCircuit {𝔽 : Type*} {n m : ℕ} (G₀ : AlgDAG 𝔽 n)
    (inp : Fin m → Fin G₀.numGates) (Q : AlgCircuit 𝔽 m) :
    G₀.ExtRes (fun G => Fin G.numGates) :=
  let res := G₀.replayPrefix inp Q.toAlgDAG Q.numGates le_rfl
  ⟨res.dag, res.ext, res.out Q.out⟩

/-- `composeCircuit` adds at most `Q.size` gates to `G₀`. -/
theorem AlgDAG.composeCircuit_numGates_le {𝔽 : Type*} {n m : ℕ} (G₀ : AlgDAG 𝔽 n)
    (inp : Fin m → Fin G₀.numGates) (Q : AlgCircuit 𝔽 m) :
    (G₀.composeCircuit inp Q).dag.numGates ≤ G₀.numGates + Q.size :=
  G₀.replayPrefix_numGates_le inp Q.toAlgDAG Q.numGates le_rfl

/-- `composeCircuit` computes `MvPolynomial.bind₁` of `Q.evalPoly` on the input wire polynomials. -/
theorem AlgDAG.composeCircuit_eval {𝔽 : Type*} [CommSemiring 𝔽] {n m : ℕ} (G₀ : AlgDAG 𝔽 n)
    (inp : Fin m → Fin G₀.numGates) (Q : AlgCircuit 𝔽 m) :
    let res := G₀.composeCircuit inp Q
    res.dag.evalWire res.out.val res.out.isLt =
      MvPolynomial.bind₁ (fun i => G₀.evalWire (inp i).val (inp i).isLt) Q.evalPoly :=
  G₀.replayPrefix_eval inp Q.toAlgDAG Q.numGates le_rfl Q.out

/-- Build a fresh DAG containing the `n` variable wires `X_0, ..., X_{n-1}` at indices `0, ..., n-1`. -/
def AlgDAG.varDAG (𝔽 : Type*) (n : ℕ) : AlgDAG 𝔽 n where
  numGates := n
  gate k := .var k

/-- Wire `i` of `AlgDAG.varDAG 𝔽 n` computes `X i`. -/
theorem AlgDAG.evalWire_varDAG {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (i : Fin n) (hi : i.val < (AlgDAG.varDAG 𝔽 n).numGates) :
    (AlgDAG.varDAG 𝔽 n).evalWire i.val hi = X i := by
  rw [AlgDAG.evalWire_eq]
  rfl

/-- Base `3 * n`-gate DAG computing the shifted variables `X i + C (b i)` at wires `2 * n + i`. -/
def shiftBaseDAG {𝔽 : Type*} {n : ℕ} (b : Fin n → 𝔽) : AlgDAG 𝔽 n where
  numGates := 3 * n
  gate k :=
    if h₁ : k.val < n then
      .var ⟨k.val, h₁⟩
    else if h₂ : k.val < 2 * n then
      .const (b ⟨k.val - n, by omega⟩)
    else
      .add ⟨k.val - 2 * n, by omega⟩ ⟨k.val - n, by omega⟩

/-- Wire `2 * n + i` of `shiftBaseDAG b` evaluates to `X i + C (b i)`. -/
theorem shiftBaseDAG_evalWire {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (b : Fin n → 𝔽) (i : Fin n) (hi : 2 * n + i.val < (shiftBaseDAG b).numGates) :
    (shiftBaseDAG b).evalWire (2 * n + i.val) hi = X i + C (b i) := by
  have hiLt : i.val < n := i.isLt
  rw [AlgDAG.evalWire_eq]
  have h1 : ¬(2 * n + i.val < n) := by omega
  have h2 : ¬(2 * n + i.val < 2 * n) := by omega
  simp only [shiftBaseDAG, h1, h2, ↓reduceDIte]
  rw [AlgDAG.evalWire_eq, AlgDAG.evalWire_eq]
  have hv1 : 2 * n + i.val - 2 * n < n := by omega
  have hv2a : ¬(2 * n + i.val - n < n) := by omega
  have hv2b : 2 * n + i.val - n < 2 * n := by omega
  simp only [hv1, hv2a, hv2b, ↓reduceDIte]
  congr 1
  · congr 1; apply Fin.ext; dsimp only; omega
  · congr 2; apply Fin.ext; dsimp only; omega

/-- Substitute variable `i ↦ X i + C (b i)` into an algebraic circuit `C`, using at most
`3 * n + C.size` gates. -/
def AlgCircuit.shiftVarsCircuit {𝔽 : Type*} {n : ℕ}
    (b : Fin n → 𝔽) (C : AlgCircuit 𝔽 n) : AlgCircuit 𝔽 n :=
  let G₀ := shiftBaseDAG b
  let inp : Fin n → Fin G₀.numGates := fun i => ⟨2 * n + i.val, by show 2 * n + i.val < 3 * n; omega⟩
  let res := G₀.composeCircuit inp C
  res.dag.toCircuit res.out

/-- Gate-count bound for `shiftVarsCircuit`: at most `3 * n + C.size` gates. -/
theorem AlgCircuit.shiftVarsCircuit_size_le {𝔽 : Type*} {n : ℕ}
    (b : Fin n → 𝔽) (C : AlgCircuit 𝔽 n) :
    (C.shiftVarsCircuit b).size ≤ 3 * n + C.size :=
  AlgDAG.composeCircuit_numGates_le (shiftBaseDAG b) _ C

/-- Polynomial computed by `shiftVarsCircuit b C` is `bind₁ (fun i => X i + C (b i)) C.evalPoly`. -/
theorem AlgCircuit.shiftVarsCircuit_evalPoly {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (b : Fin n → 𝔽) (C : AlgCircuit 𝔽 n) :
    (C.shiftVarsCircuit b).evalPoly =
      MvPolynomial.bind₁ (fun i => X i + MvPolynomial.C (b i)) C.evalPoly := by
  unfold AlgCircuit.shiftVarsCircuit AlgCircuit.evalPoly AlgDAG.toCircuit
  dsimp only
  rw [AlgDAG.composeCircuit_eval]
  have hfun : (fun i : Fin n => (shiftBaseDAG b).evalWire (2 * n + i.val)
      (by show 2 * n + i.val < 3 * n; omega)) =
    (fun i : Fin n => X i + MvPolynomial.C (b i)) := by
    funext i; exact shiftBaseDAG_evalWire b i _
  exact congrArg (fun f => MvPolynomial.bind₁ f C.evalPoly) hfun

/-! ## Section 3: Degree Truncation and Strassen Homogeneous Component Extraction -/

/-- Exact degree-`≤ D` truncation of a multivariate polynomial `p`: sum of its homogeneous
components of degrees `0, 1, ..., D`. -/
noncomputable def truncDeg {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (D : ℕ) (p : MvPolynomial (Fin n) 𝔽) : MvPolynomial (Fin n) 𝔽 :=
  ∑ r ∈ Finset.range (D + 1), homogeneousComponent r p

/-- `Finsupp.degree d` equals `d.sum (fun _ e => e)`. -/
private theorem finsupp_degree_eq_sum {n : ℕ} (d : Fin n →₀ ℕ) :
    Finsupp.degree d = d.sum (fun _ e => e) := rfl

/-- Coefficient formula for `truncDeg D p`: retains monomials of total degree `≤ D` and
zeroes out all higher-degree monomials. -/
theorem coeff_truncDeg {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (D : ℕ) (p : MvPolynomial (Fin n) 𝔽) (d : Fin n →₀ ℕ) :
    (truncDeg D p).coeff d = if d.sum (fun _ e => e) ≤ D then p.coeff d else 0 := by
  unfold truncDeg
  rw [coeff_sum]
  by_cases hd : d.sum (fun _ e => e) ≤ D
  · simp only [hd, ↓reduceIte]
    rw [Finset.sum_eq_single (d.sum (fun _ e => e))]
    · simp [coeff_homogeneousComponent, finsupp_degree_eq_sum]
    · intro r _ hne
      simp [coeff_homogeneousComponent, finsupp_degree_eq_sum, Ne.symm hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) hnot
  · simp only [hd, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro r hr
    have hlt : r < d.sum (fun _ e => e) := lt_of_lt_of_le (Finset.mem_range.mp hr) (by omega)
    have hne : d.sum (fun _ e => e) ≠ r := Nat.ne_of_gt hlt
    simp [coeff_homogeneousComponent, finsupp_degree_eq_sum, hne]

/-- `truncDeg D` is additive. -/
theorem truncDeg_add {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (D : ℕ) (p q : MvPolynomial (Fin n) 𝔽) :
    truncDeg D (p + q) = truncDeg D p + truncDeg D q := by
  unfold truncDeg
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  exact map_add (homogeneousComponent r) p q

/-- `truncDeg D` preserves subtraction. -/
theorem truncDeg_sub {𝔽 : Type*} [CommRing 𝔽] {n : ℕ}
    (D : ℕ) (p q : MvPolynomial (Fin n) 𝔽) :
    truncDeg D (p - q) = truncDeg D p - truncDeg D q := by
  unfold truncDeg
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  exact map_sub (homogeneousComponent r) p q

/-- `truncDeg D` fixes every polynomial of total degree `≤ D`. -/
theorem truncDeg_eq_self_of_totalDegree_le {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    {D : ℕ} {p : MvPolynomial (Fin n) 𝔽} (h : p.totalDegree ≤ D) :
    truncDeg D p = p := by
  ext d
  rw [coeff_truncDeg]
  by_cases hd : d.sum (fun _ e => e) ≤ D
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    symm
    by_contra hne
    have hmem : d ∈ p.support := mem_support_iff.mpr hne
    have hle : d.sum (fun _ e => e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hmem
    exact hd (le_trans hle h)

/-- Homogeneous component of a constant `C c`. -/
theorem homogeneousComponent_C {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (r : ℕ) (c : 𝔽) :
    homogeneousComponent r (C c : MvPolynomial (Fin n) 𝔽) = if r = 0 then C c else 0 := by
  ext d
  rw [coeff_homogeneousComponent, finsupp_degree_eq_sum]
  by_cases hr : r = 0
  · subst hr
    simp only [↓reduceIte]
    by_cases hd : d = 0
    · subst hd; simp
    · have h0 : (C c : MvPolynomial (Fin n) 𝔽).coeff d = 0 := by
        rw [coeff_C]; simp [Ne.symm hd]
      split_ifs <;> simp [h0]
  · simp only [hr, ↓reduceIte]
    rw [show (0 : MvPolynomial (Fin n) 𝔽).coeff d = 0 from rfl]
    by_cases hd : d = 0
    · subst hd; simp [Ne.symm hr]
    · have h0 : (C c : MvPolynomial (Fin n) 𝔽).coeff d = 0 := by
        rw [coeff_C]; simp [Ne.symm hd]
      split_ifs <;> simp [h0]

/-- Homogeneous component of a variable `X i`. -/
theorem homogeneousComponent_X {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (r : ℕ) (i : Fin n) :
    homogeneousComponent r (X i : MvPolynomial (Fin n) 𝔽) = if r = 1 then X i else 0 := by
  ext d
  rw [coeff_homogeneousComponent, finsupp_degree_eq_sum]
  by_cases hd : d = Finsupp.single i 1
  · subst hd
    have hdeg : (Finsupp.single i 1).sum (fun _ e => e) = 1 := by simp
    rw [hdeg]
    by_cases hr : r = 1
    · subst hr; simp
    · simp [hr, Ne.symm hr]
  · have hzero : (X i : MvPolynomial (Fin n) 𝔽).coeff d = 0 := by
      rw [MvPolynomial.coeff_X]
      simp [Ne.symm hd]
    split_ifs <;> simp [hzero]

/-- Homogeneous component of a scalar multiple `C c * p`. -/
theorem homogeneousComponent_C_mul {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (r : ℕ) (c : 𝔽) (p : MvPolynomial (Fin n) 𝔽) :
    homogeneousComponent r (C c * p) = C c * homogeneousComponent r p := by
  ext d
  rw [coeff_homogeneousComponent, coeff_C_mul, coeff_C_mul, coeff_homogeneousComponent]
  split_ifs <;> simp

/-- Cauchy-product formula for the `r`-th homogeneous component of a product `p * q`. -/
theorem homogeneousComponent_mul {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (r : ℕ) (p q : MvPolynomial (Fin n) 𝔽) :
    homogeneousComponent r (p * q) =
      ∑ j ∈ Finset.range (r + 1), homogeneousComponent j p * homogeneousComponent (r - j) q := by
  ext d
  rw [coeff_homogeneousComponent, finsupp_degree_eq_sum, coeff_sum]
  by_cases hd : d.sum (fun _ e => e) = r
  · simp only [hd, ↓reduceIte]
    rw [coeff_mul]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        (homogeneousComponent j p * homogeneousComponent (r - j) q).coeff d =
          ∑ x ∈ Finset.antidiagonal d,
            if x.1.sum (fun _ e => e) = j then p.coeff x.1 * q.coeff x.2 else 0 := by
      intro j _
      rw [coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [coeff_homogeneousComponent, coeff_homogeneousComponent,
          finsupp_degree_eq_sum, finsupp_degree_eq_sum]
      have hsum : x.1.sum (fun _ e => e) + x.2.sum (fun _ e => e) = r := by
        have hadd := Finset.mem_antidiagonal.mp hx
        have hlin : (x.1 + x.2).sum (fun _ e => e) =
            x.1.sum (fun _ e => e) + x.2.sum (fun _ e => e) :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        rw [← hlin, hadd, hd]
      by_cases h1 : x.1.sum (fun _ e => e) = j
      · have h2 : x.2.sum (fun _ e => e) = r - j := by omega
        simp [h1, h2]
      · simp [h1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    have hsum : x.1.sum (fun _ e => e) + x.2.sum (fun _ e => e) = r := by
      have hadd := Finset.mem_antidiagonal.mp hx
      have hlin : (x.1 + x.2).sum (fun _ e => e) =
          x.1.sum (fun _ e => e) + x.2.sum (fun _ e => e) :=
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      rw [← hlin, hadd, hd]
    have hmem : x.1.sum (fun _ e => e) ∈ Finset.range (r + 1) :=
      Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (x.1.sum (fun _ e => e))]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hmem hnot
  · simp only [hd, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent,
        finsupp_degree_eq_sum, finsupp_degree_eq_sum]
    have hadd := Finset.mem_antidiagonal.mp hx
    have hlin : (x.1 + x.2).sum (fun _ e => e) =
        x.1.sum (fun _ e => e) + x.2.sum (fun _ e => e) :=
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    split_ifs with h1 h2
    · exfalso; apply hd
      rw [← hadd, hlin, h1, h2]; omega
    · simp
    · simp
    · simp

/-- Build a list of `count` pairwise product wires `u(j) * v(r - j)` (`0 ≤ j < count`) on top
of `G`, adding `count` gates. -/
def AlgDAG.buildCauchyProducts {𝔽 : Type*} {n : ℕ} (G : AlgDAG 𝔽 n)
    (u v : ℕ → Fin G.numGates) (r : ℕ) :
    (count : ℕ) → G.ExtRes (fun G' => List (Fin G'.numGates))
  | 0 => ⟨G, AlgDAG.Extends.refl G, []⟩
  | count + 1 =>
      let prev := G.buildCauchyProducts u v r count
      let g := AlgGate.mul (prev.ext.liftWire (u count)) (prev.ext.liftWire (v (r - count)))
      let G₂ := prev.dag.push g
      let ext₂ := prev.dag.push_extends g
      ⟨G₂, ext₂.trans prev.ext, prev.out.map ext₂.liftWire ++ [prev.dag.lastWire g]⟩

/-- `buildCauchyProducts` adds exactly `count` gates. -/
theorem AlgDAG.buildCauchyProducts_numGates {𝔽 : Type*} {n : ℕ} (G : AlgDAG 𝔽 n)
    (u v : ℕ → Fin G.numGates) (r count : ℕ) :
    (G.buildCauchyProducts u v r count).dag.numGates = G.numGates + count := by
  induction count with
  | zero => simp [AlgDAG.buildCauchyProducts]
  | succ count ih =>
    simp only [AlgDAG.buildCauchyProducts, AlgDAG.numGates_push]
    omega

/-- `buildCauchyProducts` produces a list of length `count`. -/
theorem AlgDAG.buildCauchyProducts_length {𝔽 : Type*} {n : ℕ} (G : AlgDAG 𝔽 n)
    (u v : ℕ → Fin G.numGates) (r count : ℕ) :
    (G.buildCauchyProducts u v r count).out.length = count := by
  induction count with
  | zero => simp [AlgDAG.buildCauchyProducts]
  | succ count ih =>
    dsimp only [AlgDAG.buildCauchyProducts]
    rw [List.length_append, List.length_map, List.length_singleton, ih]

/-- The sum of polynomials of wires produced by `buildCauchyProducts u v r count` equals
`∑ j ∈ range count, u(j) * v(r - j)`. -/
theorem AlgDAG.buildCauchyProducts_sum {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ} (G : AlgDAG 𝔽 n)
    (u v : ℕ → Fin G.numGates) (r count : ℕ) :
    let res := G.buildCauchyProducts u v r count
    (res.out.map (fun w => res.dag.evalWire w.val w.isLt)).sum =
      ∑ j ∈ Finset.range count,
        G.evalWire (u j).val (u j).isLt * G.evalWire (v (r - j)).val (v (r - j)).isLt := by
  induction count with
  | zero => simp [AlgDAG.buildCauchyProducts]
  | succ count ih =>
    dsimp only [AlgDAG.buildCauchyProducts]
    set res := G.buildCauchyProducts u v r count
    set g := AlgGate.mul (res.ext.liftWire (u count)) (res.ext.liftWire (v (r - count)))
    rw [List.map_append, List.sum_append, List.map_map]
    have hmap : res.out.map ((fun w : Fin (res.dag.push g).numGates =>
        (res.dag.push g).evalWire w.val w.isLt) ∘ (res.dag.push_extends g).liftWire) =
      res.out.map (fun w => res.dag.evalWire w.val w.isLt) := by
      congr 1; funext w
      exact (res.dag.push_extends g).evalWire_lift w
    rw [hmap, ih, List.map_singleton, List.sum_singleton]
    simp only [AlgDAG.lastWire]
    rw [AlgDAG.evalWire_push_mul, res.ext.evalWire_lift, res.ext.evalWire_lift,
        Finset.sum_range_succ]

/-- Single homogeneous-degree step (`r = count`) for one gate `g` of `C`. -/
def AlgDAG.homogRowStep {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {n D k : ℕ}
    (G₁ : AlgDAG 𝔽 n) (wmap : Fin k → Fin (D + 1) → Fin G₁.numGates)
    (g : AlgGate 𝔽 n k) (r : Fin (D + 1)) : G₁.ExtRes (fun G₂ => Fin G₂.numGates) :=
  match g with
  | .const c =>
      let gt := if r.val = 0 then AlgGate.const c else AlgGate.const 0
      ⟨G₁.push gt, G₁.push_extends gt, G₁.lastWire gt⟩
  | .var i =>
      let gt := if r.val = 1 then AlgGate.var i else AlgGate.const 0
      ⟨G₁.push gt, G₁.push_extends gt, G₁.lastWire gt⟩
  | .add u v =>
      let gt := AlgGate.add (wmap u r) (wmap v r)
      ⟨G₁.push gt, G₁.push_extends gt, G₁.lastWire gt⟩
  | .scale c u =>
      let gt := AlgGate.scale c (wmap u r)
      ⟨G₁.push gt, G₁.push_extends gt, G₁.lastWire gt⟩
  | .mul u v =>
      let uFn : ℕ → Fin G₁.numGates := fun j =>
        if hj : j < D + 1 then wmap u ⟨j, hj⟩ else wmap u ⟨0, Nat.zero_lt_succ D⟩
      let vFn : ℕ → Fin G₁.numGates := fun j =>
        if hj : j < D + 1 then wmap v ⟨j, hj⟩ else wmap v ⟨0, Nat.zero_lt_succ D⟩
      let prodRes := G₁.buildCauchyProducts uFn vFn r.val (r.val + 1)
      let sumRes := prodRes.dag.sumWires prodRes.out
      ⟨sumRes.dag, sumRes.ext.trans prodRes.ext, sumRes.out⟩

/-- Gate-count bound for `homogRowStep`: adds at most `2 * D + 3` gates. -/
theorem AlgDAG.homogRowStep_numGates_le {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {n D k : ℕ}
    (G₁ : AlgDAG 𝔽 n) (wmap : Fin k → Fin (D + 1) → Fin G₁.numGates)
    (g : AlgGate 𝔽 n k) (r : Fin (D + 1)) :
    (G₁.homogRowStep wmap g r).dag.numGates ≤ G₁.numGates + (2 * D + 3) := by
  cases g with
  | const c => dsimp [AlgDAG.homogRowStep]; omega
  | var i => dsimp [AlgDAG.homogRowStep]; omega
  | add u v => dsimp [AlgDAG.homogRowStep]; omega
  | scale c u => dsimp [AlgDAG.homogRowStep]; omega
  | mul u v =>
    dsimp only [AlgDAG.homogRowStep]
    let uFn : ℕ → Fin G₁.numGates := fun j =>
      if hj : j < D + 1 then wmap u ⟨j, hj⟩ else wmap u ⟨0, Nat.zero_lt_succ D⟩
    let vFn : ℕ → Fin G₁.numGates := fun j =>
      if hj : j < D + 1 then wmap v ⟨j, hj⟩ else wmap v ⟨0, Nat.zero_lt_succ D⟩
    have hsum := AlgDAG.sumWires_numGates_le
      (G₁.buildCauchyProducts uFn vFn r.val (r.val + 1)).dag
      (G₁.buildCauchyProducts uFn vFn r.val (r.val + 1)).out
    have h1 := AlgDAG.buildCauchyProducts_numGates G₁ uFn vFn r.val (r.val + 1)
    have h2 := AlgDAG.buildCauchyProducts_length G₁ uFn vFn r.val (r.val + 1)
    have hr : r.val ≤ D := Nat.lt_succ_iff.mp r.isLt
    exact le_trans hsum (by omega)

/-- Correctness of `homogRowStep` for degree `r`. -/
theorem AlgDAG.homogRowStep_eval {𝔽 : Type*} [CommSemiring 𝔽] {n D k : ℕ}
    (G₁ : AlgDAG 𝔽 n) (wmap : Fin k → Fin (D + 1) → Fin G₁.numGates)
    (poly : Fin k → MvPolynomial (Fin n) 𝔽)
    (hwmap : ∀ u (s : Fin (D + 1)),
      G₁.evalWire (wmap u s).val (wmap u s).isLt = homogeneousComponent s.val (poly u))
    (g : AlgGate 𝔽 n k) (r : Fin (D + 1)) :
    let res := G₁.homogRowStep wmap g r
    res.dag.evalWire res.out.val res.out.isLt =
      homogeneousComponent r.val
        (match g with
         | .const c => C c
         | .var i => X i
         | .add u v => poly u + poly v
         | .mul u v => poly u * poly v
         | .scale c u => C c * poly u) := by
  cases g with
  | const c =>
    dsimp only [AlgDAG.homogRowStep, AlgDAG.lastWire]
    rw [homogeneousComponent_C]
    split_ifs with h0
    · exact G₁.evalWire_push_const c _
    · rw [G₁.evalWire_push_const 0 _, map_zero]
  | var i =>
    dsimp only [AlgDAG.homogRowStep, AlgDAG.lastWire]
    rw [homogeneousComponent_X]
    split_ifs with h1
    · exact G₁.evalWire_push_var i _
    · rw [G₁.evalWire_push_const 0 _, map_zero]
  | add u v =>
    dsimp only [AlgDAG.homogRowStep, AlgDAG.lastWire]
    rw [map_add, G₁.evalWire_push_add, hwmap u r, hwmap v r]
  | scale c u =>
    dsimp only [AlgDAG.homogRowStep, AlgDAG.lastWire]
    rw [homogeneousComponent_C_mul, G₁.evalWire_push_scale, hwmap u r]
  | mul u v =>
    dsimp only [AlgDAG.homogRowStep]
    rw [homogeneousComponent_mul, AlgDAG.sumWires_eval, AlgDAG.buildCauchyProducts_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have htLt : t < D + 1 := lt_of_lt_of_le (Finset.mem_range.mp ht) (Nat.succ_le_of_lt r.isLt)
    have hsubLt : r.val - t < D + 1 := by omega
    simp only [htLt, hsubLt, ↓reduceDIte]
    rw [hwmap u ⟨t, htLt⟩, hwmap v ⟨r.val - t, hsubLt⟩]

/-- Compute all `count ≤ D + 1` homogeneous components `0, ..., count - 1` for one single gate
`g` of `C`, given tables `wmap` of homogeneous component wires for all earlier gates. -/
def AlgDAG.buildGateHomogRow {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {n : ℕ}
    (D : ℕ) (G : AlgDAG 𝔽 n) {k : ℕ}
    (wmap : Fin k → Fin (D + 1) → Fin G.numGates) (g : AlgGate 𝔽 n k) :
    (count : ℕ) → (hc : count ≤ D + 1) → G.ExtRes (fun G' => Fin count → Fin G'.numGates)
  | 0, _ => ⟨G, AlgDAG.Extends.refl G, fun i => nomatch i⟩
  | count + 1, hc =>
      let prev := G.buildGateHomogRow D wmap g count (Nat.le_of_succ_le hc)
      let step := prev.dag.homogRowStep (fun u s => prev.ext.liftWire (wmap u s)) g ⟨count, hc⟩
      let row₂ : Fin (count + 1) → Fin step.dag.numGates := fun j =>
        if hj : j.val < count then step.ext.liftWire (prev.out ⟨j.val, hj⟩) else step.out
      ⟨step.dag, step.ext.trans prev.ext, row₂⟩

/-- Each homogeneous row of length `count ≤ D + 1` adds at most `count * (2 * D + 3)` gates. -/
theorem AlgDAG.buildGateHomogRow_numGates_le {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {n : ℕ}
    (D : ℕ) (G : AlgDAG 𝔽 n) {k : ℕ}
    (wmap : Fin k → Fin (D + 1) → Fin G.numGates) (g : AlgGate 𝔽 n k)
    (count : ℕ) (hc : count ≤ D + 1) :
    (G.buildGateHomogRow D wmap g count hc).dag.numGates ≤ G.numGates + count * (2 * D + 3) := by
  induction count with
  | zero => simp [AlgDAG.buildGateHomogRow]
  | succ count ih =>
    dsimp only [AlgDAG.buildGateHomogRow]
    set prev := G.buildGateHomogRow D wmap g count (Nat.le_of_succ_le hc)
    have hprev := ih (Nat.le_of_succ_le hc)
    have hstep := AlgDAG.homogRowStep_numGates_le prev.dag
      (fun u s => prev.ext.liftWire (wmap u s)) g ⟨count, hc⟩
    nlinarith

/-- Correctness of `buildGateHomogRow`: entry `j < count` computes the `j`-th homogeneous
component of the gate `g`. -/
theorem AlgDAG.buildGateHomogRow_eval {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (D : ℕ) (G : AlgDAG 𝔽 n) {k : ℕ}
    (wmap : Fin k → Fin (D + 1) → Fin G.numGates)
    (poly : Fin k → MvPolynomial (Fin n) 𝔽)
    (hwmap : ∀ u (r : Fin (D + 1)),
      G.evalWire (wmap u r).val (wmap u r).isLt = homogeneousComponent r.val (poly u))
    (g : AlgGate 𝔽 n k) (count : ℕ) (hc : count ≤ D + 1) (j : Fin count) :
    (G.buildGateHomogRow D wmap g count hc).dag.evalWire
        ((G.buildGateHomogRow D wmap g count hc).out j).val
        ((G.buildGateHomogRow D wmap g count hc).out j).isLt =
      homogeneousComponent j.val
        (match g with
         | .const c => C c
         | .var i => X i
         | .add u v => poly u + poly v
         | .mul u v => poly u * poly v
         | .scale c u => C c * poly u) := by
  induction count with
  | zero => exact nomatch j
  | succ count ih =>
    have hprev := fun x => ih (Nat.le_of_succ_le hc) x
    dsimp only [AlgDAG.buildGateHomogRow]
    set prev := G.buildGateHomogRow D wmap g count (Nat.le_of_succ_le hc)
    set step := prev.dag.homogRowStep (fun u s => prev.ext.liftWire (wmap u s)) g ⟨count, hc⟩
    by_cases hj : j.val < count
    · simp only [hj, ↓reduceDIte]
      rw [step.ext.evalWire_lift]
      exact hprev ⟨j.val, hj⟩
    · have hjeq : j.val = count := by omega
      simp only [hj, ↓reduceDIte]
      have hstep := prev.dag.homogRowStep_eval (fun u s => prev.ext.liftWire (wmap u s))
        poly (fun u s => by rw [prev.ext.evalWire_lift]; exact hwmap u s) g ⟨count, hc⟩
      rw [hstep, hjeq]

/-- Table result for Strassen homogenization prefix: the built DAG and wire lookup table. -/
structure HomogTable (𝔽 : Type*) (n D k : ℕ) where
  -- The constructed algebraic DAG.
  dag : AlgDAG 𝔽 n
  -- Wire index computing the `r`-th homogeneous component of original gate `j`.
  wire : Fin k → Fin (D + 1) → Fin dag.numGates

/-- Strassen homogenization table for the first `k ≤ C.numGates` gates of `C`, computing every
homogeneous component of degree `0, ..., D`. -/
def AlgDAG.homogPrefix {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {n : ℕ}
    (D : ℕ) (C : AlgDAG 𝔽 n) :
    (k : ℕ) → (hk : k ≤ C.numGates) → HomogTable 𝔽 n D k
  | 0, _ => ⟨AlgDAG.empty 𝔽 n, fun i => nomatch i⟩
  | k + 1, hk =>
      let prev := AlgDAG.homogPrefix D C k (Nat.le_of_succ_le hk)
      let step := prev.dag.buildGateHomogRow D prev.wire (C.gate ⟨k, hk⟩) (D + 1) le_rfl
      let wire' : Fin (k + 1) → Fin (D + 1) → Fin step.dag.numGates := fun j r =>
        if hj : j.val < k then step.ext.liftWire (prev.wire ⟨j.val, hj⟩ r) else step.out r
      ⟨step.dag, wire'⟩

/-- Gate-count bound for `homogPrefix`: at most `k * ((D + 1) * (2 * D + 3))` gates. -/
theorem AlgDAG.homogPrefix_numGates_le {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {n : ℕ}
    (D : ℕ) (C : AlgDAG 𝔽 n) (k : ℕ) (hk : k ≤ C.numGates) :
    (AlgDAG.homogPrefix D C k hk).dag.numGates ≤ k * ((D + 1) * (2 * D + 3)) := by
  induction k with
  | zero => simp [AlgDAG.homogPrefix, AlgDAG.empty]
  | succ k ih =>
    dsimp only [AlgDAG.homogPrefix]
    have hprev := ih (Nat.le_of_succ_le hk)
    have hrow := AlgDAG.buildGateHomogRow_numGates_le D
      (AlgDAG.homogPrefix D C k (Nat.le_of_succ_le hk)).dag
      (AlgDAG.homogPrefix D C k (Nat.le_of_succ_le hk)).wire
      (C.gate ⟨k, hk⟩) (D + 1) le_rfl
    have hmul : (k + 1) * ((D + 1) * (2 * D + 3)) =
        k * ((D + 1) * (2 * D + 3)) + (D + 1) * (2 * D + 3) := by ring
    omega

/-- Correctness of `homogPrefix`: wire `(j, r)` computes `homogeneousComponent r (C.evalWire j)`. -/
theorem AlgDAG.homogPrefix_eval {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (D : ℕ) (C : AlgDAG 𝔽 n) (k : ℕ) (hk : k ≤ C.numGates) (j : Fin k) (r : Fin (D + 1)) :
    (AlgDAG.homogPrefix D C k hk).dag.evalWire
        ((AlgDAG.homogPrefix D C k hk).wire j r).val
        ((AlgDAG.homogPrefix D C k hk).wire j r).isLt =
      homogeneousComponent r.val (C.evalWire j.val (lt_of_lt_of_le j.isLt hk)) := by
  induction k generalizing r with
  | zero => exact nomatch j
  | succ k ih =>
    have hprev := fun u s => ih (Nat.le_of_succ_le hk) u s
    dsimp only [AlgDAG.homogPrefix]
    set prev := AlgDAG.homogPrefix D C k (Nat.le_of_succ_le hk)
    set step := prev.dag.buildGateHomogRow D prev.wire (C.gate ⟨k, hk⟩) (D + 1) le_rfl
    by_cases hj : j.val < k
    · simp only [hj, ↓reduceDIte]
      rw [step.ext.evalWire_lift]
      exact hprev ⟨j.val, hj⟩ r
    · have hjk : j.val = k := by omega
      simp only [hj, ↓reduceDIte]
      have hrow := AlgDAG.buildGateHomogRow_eval D prev.dag prev.wire
        (fun u : Fin k => C.evalWire u.val (lt_of_lt_of_le u.isLt (Nat.le_of_succ_le hk)))
        (fun u s => hprev u s) (C.gate ⟨k, hk⟩) (D + 1) le_rfl r
      rw [hrow]
      have hC : C.evalWire j.val (lt_of_lt_of_le j.isLt hk) = C.evalWire k hk := by congr 1
      rw [hC, AlgDAG.evalWire_eq C k hk]
      cases C.gate ⟨k, hk⟩ <;> rfl

/-- **Strassen Homogeneous Truncation Circuit (`homogTruncCircuit`):**
Given any algebraic circuit `C : AlgCircuit 𝔽 n` and degree bound `D`, constructs an algebraic
DAG circuit computing `truncDeg D C.evalPoly` in size
`≤ C.size * ((D + 1) * (2 * D + 3)) + (D + 2)`. -/
def homogTruncCircuit {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {n : ℕ}
    (D : ℕ) (C : AlgCircuit 𝔽 n) : AlgCircuit 𝔽 n :=
  let tbl := AlgDAG.homogPrefix D C.toAlgDAG C.numGates le_rfl
  let compList : List (Fin tbl.dag.numGates) :=
    (List.finRange (D + 1)).map (fun r => tbl.wire C.out r)
  let res := tbl.dag.sumWires compList
  res.dag.toCircuit res.out

/-- Size bound for `homogTruncCircuit`: `O(D^2 · C.size)`. -/
theorem homogTruncCircuit_size_le {𝔽 : Type*} [Zero 𝔽] [One 𝔽] {n : ℕ}
    (D : ℕ) (C : AlgCircuit 𝔽 n) :
    (homogTruncCircuit D C).size ≤ C.size * ((D + 1) * (2 * D + 3)) + (D + 2) := by
  unfold homogTruncCircuit AlgCircuit.size AlgDAG.toCircuit
  dsimp only
  have h1 := AlgDAG.homogPrefix_numGates_le D C.toAlgDAG C.numGates le_rfl
  have h2 := AlgDAG.sumWires_numGates_le
    (AlgDAG.homogPrefix D C.toAlgDAG C.numGates le_rfl).dag
    ((List.finRange (D + 1)).map
      (fun r => (AlgDAG.homogPrefix D C.toAlgDAG C.numGates le_rfl).wire C.out r))
  simp only [List.length_map, List.length_finRange] at h2
  omega

/-- Helper relating `List.sum` over `List.finRange m` to `Finset.sum` over `Finset.range m`. -/
private theorem list_sum_finRange_eq_sum_range {M : Type*} [AddCommMonoid M]
    (m : ℕ) (f : ℕ → M) :
    ((List.finRange m).map (fun r : Fin m => f r.val)).sum = ∑ r ∈ Finset.range m, f r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, List.map_map, Finset.sum_range_succ, ← ih]
    rfl

/-- Correctness of `homogTruncCircuit`: its formal polynomial is literally `truncDeg D C.evalPoly`. -/
theorem homogTruncCircuit_evalPoly {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (D : ℕ) (C : AlgCircuit 𝔽 n) :
    (homogTruncCircuit D C).evalPoly = truncDeg D C.evalPoly := by
  unfold homogTruncCircuit AlgCircuit.evalPoly AlgDAG.toCircuit
  dsimp only
  rw [AlgDAG.sumWires_eval, List.map_map]
  set tbl := AlgDAG.homogPrefix D C.toAlgDAG C.numGates le_rfl
  have hfn : (List.finRange (D + 1)).map
      ((fun w : Fin tbl.dag.numGates => tbl.dag.evalWire w.val w.isLt) ∘ fun r => tbl.wire C.out r) =
    (List.finRange (D + 1)).map
      (fun r => homogeneousComponent r.val (C.toAlgDAG.evalWire C.out.val C.out.isLt)) := by
    congr 1; funext r
    exact AlgDAG.homogPrefix_eval D C.toAlgDAG C.numGates le_rfl C.out r
  rw [hfn]
  exact list_sum_finRange_eq_sum_range (D + 1)
    (fun r => homogeneousComponent r (C.toAlgDAG.evalWire C.out.val C.out.isLt))

/-! ## Section 4: Multilinear Polynomials and Direction 1 (HSG ⇒ Hard Polynomial) -/

/-- The indicator exponent vector `Fin n →₀ ℕ` of a subset `A : Finset (Fin n)`:
exponent `1` on `i ∈ A` and `0` outside `A`. -/
noncomputable def subsetExp {n : ℕ} (A : Finset (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i ∈ A then 1 else 0)

/-- Evaluation of `subsetExp A` at variable `i`. -/
@[simp] theorem subsetExp_apply {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    subsetExp A i = if i ∈ A then 1 else 0 := by
  simp [subsetExp]

/-- `subsetExp` is injective: distinct subsets define distinct multilinear monomials. -/
theorem subsetExp_injective (n : ℕ) : Function.Injective (subsetExp (n := n)) := by
  intro A B h
  ext i
  have hi := congrFun (congrArg DFunLike.coe h) i
  simp only [subsetExp_apply] at hi
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all

/-- Total degree of `subsetExp A` equals `A.card`. -/
theorem subsetExp_sum {n : ℕ} (A : Finset (Fin n)) :
    (subsetExp A).sum (fun _ e => e) = A.card := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [subsetExp_apply]

/-- The monomial `monomial (subsetExp A) 1` equals the product `∏ i ∈ A, X i`. -/
theorem monomial_subsetExp_eq_prod {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (A : Finset (Fin n)) :
    (monomial (subsetExp A) (1 : 𝔽)) = ∏ i ∈ A, X i := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have h0 : subsetExp (∅ : Finset (Fin n)) = 0 := by
      ext i; simp
    rw [h0, Finset.prod_empty, monomial_zero', map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih]
    have hadd : subsetExp (insert a s) = Finsupp.single a 1 + subsetExp s := by
      ext i
      simp only [subsetExp_apply, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
      by_cases hia : i = a
      · subst hia; simp [ha]
      · simp [hia, Ne.symm hia]
    rw [hadd, show (X a : MvPolynomial (Fin n) 𝔽) = monomial (Finsupp.single a 1) 1 from rfl,
        monomial_mul_monomial, one_mul]

/-- A polynomial `P : MvPolynomial (Fin n) 𝔽` is multilinear if every variable has exponent `≤ 1`
in every monomial in `P.support`. -/
def IsMultilinear {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (P : MvPolynomial (Fin n) 𝔽) : Prop :=
  ∀ d ∈ P.support, ∀ i : Fin n, d i ≤ 1

/-- Every multilinear `n`-variate polynomial has total degree at most `n`. -/
theorem IsMultilinear.totalDegree_le {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    {P : MvPolynomial (Fin n) 𝔽} (hP : IsMultilinear P) :
    P.totalDegree ≤ n := by
  rw [totalDegree]
  refine Finset.sup_le fun d hd => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc
    ∑ i : Fin n, d i ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => hP d hd i
    _ = n := by simp

/-- The finite set of all `2^n` multilinear monomials in `n` variables. -/
noncomputable def multilinearMonomials (n : ℕ) : Finset (Fin n →₀ ℕ) :=
  Finset.univ.image (subsetExp (n := n))

/-- There are exactly `2^n` multilinear monomials in `n` variables. -/
theorem card_multilinearMonomials (n : ℕ) :
    (multilinearMonomials n).card = 2 ^ n := by
  rw [multilinearMonomials, Finset.card_image_of_injective _ (subsetExp_injective n),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- A polynomial supported on `multilinearMonomials n` is multilinear. -/
theorem isMultilinear_of_support_subset {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    {P : MvPolynomial (Fin n) 𝔽} (h : P.support ⊆ multilinearMonomials n) :
    IsMultilinear P := by
  intro d hd i
  obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (h hd)
  simp only [subsetExp_apply]
  split_ifs <;> omega

/-- A finite point set `H : Fin s → (Fin n → 𝔽)` is a hitting set for degree-`≤ d`, size-`≤ S`
algebraic circuits if every nonzero polynomial in that class is nonzero at some point of `H`. -/
def IsHittingSet {𝔽 : Type*} [CommSemiring 𝔽] {n s : ℕ}
    (d S : ℕ) (H : Fin s → (Fin n → 𝔽)) : Prop :=
  ∀ P : MvPolynomial (Fin n) 𝔽, HasAlgCircuit d S P → P ≠ 0 →
    ∃ i : Fin s, MvPolynomial.eval (H i) P ≠ 0

/-- The `𝔽`-linear evaluation map sending a coefficient vector `c : B → 𝔽` supported on a
finite monomial basis `B : Finset (Fin n →₀ ℕ)` to its evaluations at the `s` points of `H`. -/
noncomputable def basisEvalLinearMap {𝔽 : Type*} [Field 𝔽] {n s : ℕ}
    (B : Finset (Fin n →₀ ℕ)) (H : Fin s → (Fin n → 𝔽)) :
    (B → 𝔽) →ₗ[𝔽] (Fin s → 𝔽) where
  toFun c i := ∑ d : B, c d * MvPolynomial.eval (H i) (monomial d.val (1 : 𝔽))
  map_add' c₁ c₂ := by
    ext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- Polynomial assembled from a coefficient vector `c : B → 𝔽` over monomial basis `B`. -/
noncomputable def polyOfBasisCoeff {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (B : Finset (Fin n →₀ ℕ)) (c : B → 𝔽) : MvPolynomial (Fin n) 𝔽 :=
  ∑ d : B, C (c d) * monomial d.val (1 : 𝔽)

/-- Every monomial in `polyOfBasisCoeff B c` belongs to `B`. -/
theorem support_polyOfBasisCoeff_subset {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (B : Finset (Fin n →₀ ℕ)) (c : B → 𝔽) :
    (polyOfBasisCoeff B c).support ⊆ B := by
  intro d hd
  rw [mem_support_iff, polyOfBasisCoeff, coeff_sum] at hd
  by_contra hnot
  apply hd
  apply Finset.sum_eq_zero
  intro e _
  rw [coeff_C_mul, coeff_monomial]
  have hne : e.val ≠ d := fun h => hnot (h ▸ e.property)
  simp [hne]

/-- For `d ∈ B`, the coefficient of `d` in `polyOfBasisCoeff B c` is `c ⟨d, hd⟩`. -/
theorem coeff_polyOfBasisCoeff {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (B : Finset (Fin n →₀ ℕ)) (c : B → 𝔽) (d : B) :
    (polyOfBasisCoeff B c).coeff d.val = c d := by
  rw [polyOfBasisCoeff, coeff_sum]
  rw [Finset.sum_eq_single d]
  · simp [coeff_C_mul, coeff_monomial]
  · intro e _ hne
    rw [coeff_C_mul, coeff_monomial]
    have hval : e.val ≠ d.val := fun h => hne (Subtype.ext h)
    simp [hval]
  · intro hnot; exact absurd (Finset.mem_univ d) hnot

/-- Evaluating `polyOfBasisCoeff B c` at `H i` equals `(basisEvalLinearMap B H c) i`. -/
theorem eval_polyOfBasisCoeff {𝔽 : Type*} [Field 𝔽] {n s : ℕ}
    (B : Finset (Fin n →₀ ℕ)) (H : Fin s → (Fin n → 𝔽)) (c : B → 𝔽) (i : Fin s) :
    MvPolynomial.eval (H i) (polyOfBasisCoeff B c) = basisEvalLinearMap B H c i := by
  simp [polyOfBasisCoeff, basisEvalLinearMap, map_sum, map_mul, eval_C]

/-- **General Monomial-Basis Vanishing Theorem (Rank-Nullity Kernel Construction):**
For any finite monomial basis `B : Finset (Fin n →₀ ℕ)` and any `s < B.card` points
`H : Fin s → (Fin n → 𝔽)` over a field `𝔽`, there exists a nonzero polynomial `Q` supported on
`B` that vanishes at every point `H i`. -/
theorem ag05_basis_vanishing_poly {𝔽 : Type*} [Field 𝔽] {n s : ℕ}
    (B : Finset (Fin n →₀ ℕ)) (H : Fin s → (Fin n → 𝔽)) (hs : s < B.card) :
    ∃ Q : MvPolynomial (Fin n) 𝔽,
      Q ≠ 0 ∧ Q.support ⊆ B ∧ ∀ i : Fin s, MvPolynomial.eval (H i) Q = 0 := by
  let f := basisEvalLinearMap B H
  have hdom : Module.finrank 𝔽 (B → 𝔽) = B.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hcod : Module.finrank 𝔽 (Fin s → 𝔽) = s := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hlt : Module.finrank 𝔽 (Fin s → 𝔽) < Module.finrank 𝔽 (B → 𝔽) := by
    rw [hdom, hcod]; exact hs
  have hker_pos : 0 < Module.finrank 𝔽 (LinearMap.ker f) := by
    have hrn : Module.finrank 𝔽 (LinearMap.range f) + Module.finrank 𝔽 (LinearMap.ker f) =
        Module.finrank 𝔽 (B → 𝔽) := by
      have h := LinearMap.rank_range_add_rank_ker f
      rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h
      exact_mod_cast h
    have hrange_le : Module.finrank 𝔽 (LinearMap.range f) ≤ Module.finrank 𝔽 (Fin s → 𝔽) :=
      Submodule.finrank_le (LinearMap.range f)
    omega
  have hker_nontriv : Nontrivial (LinearMap.ker f) :=
    Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨c, hc_mem⟩, hc_ne⟩ := exists_ne (0 : LinearMap.ker f)
  have hc0 : c ≠ 0 := fun h => hc_ne (Subtype.ext h)
  refine ⟨polyOfBasisCoeff B c, ?_, support_polyOfBasisCoeff_subset B c, ?_⟩
  · intro hQ0
    apply hc0
    funext d
    have := congrArg (fun p : MvPolynomial (Fin n) 𝔽 => p.coeff d.val) hQ0
    rw [coeff_polyOfBasisCoeff] at this
    simpa using this
  · intro i
    rw [eval_polyOfBasisCoeff]
    have hfi : f c = 0 := LinearMap.mem_ker.mp hc_mem
    exact congrFun hfi i

/-- **Multilinear Vanishing Theorem (`s < 2^n`):**
Given any `s < 2^n` points `H : Fin s → (Fin n → 𝔽)` over a field `𝔽`, there exists a nonzero
multilinear polynomial `Q` (`totalDegree ≤ n`) vanishing at all `s` points of `H`. -/
theorem ag05_hsg_vanishing_multilinear {𝔽 : Type*} [Field 𝔽] {n s : ℕ}
    (H : Fin s → (Fin n → 𝔽)) (hs : s < 2 ^ n) :
    ∃ Q : MvPolynomial (Fin n) 𝔽,
      Q ≠ 0 ∧ IsMultilinear Q ∧ Q.totalDegree ≤ n ∧
        ∀ i : Fin s, MvPolynomial.eval (H i) Q = 0 := by
  have hs' : s < (multilinearMonomials n).card := by
    rw [card_multilinearMonomials]; exact hs
  obtain ⟨Q, hQne, hQsupp, hQvan⟩ := ag05_basis_vanishing_poly (multilinearMonomials n) H hs'
  have hml : IsMultilinear Q := isMultilinear_of_support_subset hQsupp
  exact ⟨Q, hQne, hml, hml.totalDegree_le, hQvan⟩

/-- **Direction 1 Flagship (`ag05_hsg_implies_hard_multilinear_poly` — Agrawal 2005, Thm. 3.1):**
If `H : Fin s → (Fin n → 𝔽)` is a black-box hitting set of size `s < 2^n` for all nonzero
`n`-variate polynomials of degree `≤ d` (`n ≤ d`) computed by algebraic circuits of size `≤ S`,
then there exists a nonzero multilinear polynomial `Q` (`totalDegree ≤ n`) vanishing on `H`
that cannot be computed by any `AlgCircuit 𝔽 n` of size `≤ S`. -/
theorem ag05_hsg_implies_hard_multilinear_poly {𝔽 : Type*} [Field 𝔽] {n d S s : ℕ}
    (H : Fin s → (Fin n → 𝔽)) (hHSG : IsHittingSet d S H)
    (hs : s < 2 ^ n) (hnd : n ≤ d) :
    ∃ Q : MvPolynomial (Fin n) 𝔽,
      Q ≠ 0 ∧ IsMultilinear Q ∧ Q.totalDegree ≤ n ∧
        (∀ i : Fin s, MvPolynomial.eval (H i) Q = 0) ∧
        ¬∃ C : AlgCircuit 𝔽 n, C.evalPoly = Q ∧ C.size ≤ S := by
  obtain ⟨Q, hQne, hQml, hQdeg, hQvan⟩ := ag05_hsg_vanishing_multilinear H hs
  refine ⟨Q, hQne, hQml, hQdeg, hQvan, ?_⟩
  intro ⟨C, hCe, hCs⟩
  have hCirc : HasAlgCircuit d S Q := ⟨le_trans hQdeg hnd, C, hCe, hCs⟩
  obtain ⟨i, hi⟩ := hHSG Q hCirc hQne
  exact hi (hQvan i)

end PNP.Ag05AlgCircuitAndHSGLowerBoundCore
