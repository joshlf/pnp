/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin

/-!
# Raz's Subspace Promise Problem and its `2 ⌈log₂ d⌉`-Qubit Quantum Protocol

This module formalizes the promise problem and the quantum upper bound of Ran Raz,
*Exponential Separation of Quantum and Classical Communication Complexity*, Proceedings of the
31st Annual ACM Symposium on Theory of Computing (STOC 1999), pp. 358–367,
`doi:10.1145/301250.301343`.

## Raz's problem

Fix a finite index type `ι` of size `d` and work in `ℝ^ι`.

* **Alice** receives a unit vector `x ∈ ℝ^ι` together with an orthogonal decomposition
  `ℝ^ι = M₀ ⊕ M₁` into two subspaces of dimension `d / 2`. The decomposition is represented by
  the orthogonal projector `P₀` onto `M₀` (`P₀ * P₀ = P₀`, `P₀ᵀ = P₀`, `2 · trace P₀ = d`); the
  projector onto `M₁` is `P₁ = 1 - P₀` (`RazAliceInput`, `RazValidInstance`).
* **Bob** receives an orthogonal matrix `U` (`Uᵀ * U = 1`).
* **Promise.** Either `U x ∈ M₀` (answer `false`, Raz's output `0`) or `U x ∈ M₁` (answer
  `true`, Raz's output `1`) (`RazPromise`). A robust variant only asks that the Born weight of
  the correct subspace be at least `1 - δ` (`RazGapPromise`).

## The quantum protocol

`TwoRoundQuantumProtocol` models protocols of the following shape: Alice prepares a pure real
state in `ℝ^ι` and sends it on `q₁` qubits (`d ≤ 2^{q₁}`), Bob applies an orthogonal map chosen
from his input and sends the result back on `q₂` qubits, and Alice performs a two-outcome
projective measurement chosen from her input. Outcome probabilities follow the Born rule
(`bornProb`), and they sum to one for every well-formed protocol (`outProb_add`).

Raz's protocol (`razProtocol`) sends `|x⟩`, lets Bob apply `U`, and measures `{P₀, P₁}`. The main
theorem `raz99_quantum_interactive_ub` shows that it uses `2 ⌈log₂ d⌉` qubits, answers every
exact promise instance with probability exactly `1`, and errs with probability at most `δ` on
every `δ`-gap promise instance.

## A finite sign-vector subfamily

Section 5 builds a finite family of genuine instances of Raz's problem from subsets of
`Fin n`. A set `S` defines the sign vector `s_S` (`-1` on `S`, `+1` off `S`). Alice holds
`x = s_S / √n` (padded with zeros to `ℝ^{Fin n ⊕ Fin n}`) and the fixed projector `P₀` onto
`span{(1, …, 1)} ⊕ {v : v₀ = 0}`; Bob holds the diagonal orthogonal matrix `diag(s_T) ⊕ 1`.
Then `U x ∈ M₀` exactly when `S = T`, and `U x ∈ M₁` exactly when `s_S ⊥ s_T`
(`signInstance_valid`, `signInstance_promise`). The classical lower bound in the companion module
`PNP.Raz99QuantumVsClassicalCommSep` is proved on this subfamily.

The real-amplitude model is the standard real-orthogonal fragment of quantum mechanics: every
state used is a real unit vector, every operation is a real orthogonal matrix, and every
measurement is a real orthogonal projector.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.Raz99SubspacePromiseQuantumCore

open Matrix Finset

/-! ## Section 1: Orthogonal projectors, orthogonal matrices, and Born weights -/

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A real square matrix is an orthogonal projector when it is idempotent and symmetric. -/
def IsOrthProjector (P : Matrix ι ι ℝ) : Prop :=
  P * P = P ∧ Pᵀ = P

/-- A real square matrix is orthogonal when `Uᵀ * U = 1`. -/
def IsOrthogonalMatrix (U : Matrix ι ι ℝ) : Prop :=
  Uᵀ * U = 1

/-- A real vector is a unit vector when its squared Euclidean norm is `1`. -/
def IsUnitVector (x : ι → ℝ) : Prop :=
  x ⬝ᵥ x = 1

/-- The complementary projector `P₁ = 1 - P₀` onto the orthogonal complement `M₁` of `M₀`. -/
def complProj (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - P

/-- `‖A v‖² = v ⬝ (Aᵀ A v)`: the squared norm of an image as a quadratic form. -/
theorem mulVec_dot_mulVec (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec v Aᵀ, vecMul_transpose]

/-- An orthogonal matrix preserves squared Euclidean norms. -/
theorem orthogonal_preserves_norm {U : Matrix ι ι ℝ} (hU : IsOrthogonalMatrix U) (v : ι → ℝ) :
    (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
  rw [mulVec_dot_mulVec, hU, one_mulVec]

/-- An orthogonal matrix maps unit vectors to unit vectors. -/
theorem orthogonal_unit {U : Matrix ι ι ℝ} (hU : IsOrthogonalMatrix U) {x : ι → ℝ}
    (hx : IsUnitVector x) : IsUnitVector (U *ᵥ x) := by
  unfold IsUnitVector at *
  rw [orthogonal_preserves_norm hU, hx]

/-- For an orthogonal projector, `‖P v‖² = v ⬝ P v`. -/
theorem proj_norm_sq {P : Matrix ι ι ℝ} (hP : IsOrthProjector P) (v : ι → ℝ) :
    (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
  rw [mulVec_dot_mulVec, hP.2, hP.1]

/-- The complement of an orthogonal projector is again an orthogonal projector. -/
theorem complProj_isOrthProjector {P : Matrix ι ι ℝ} (hP : IsOrthProjector P) :
    IsOrthProjector (complProj P) := by
  unfold complProj
  refine ⟨?_, ?_⟩
  · rw [sub_mul, mul_sub, mul_sub, hP.1, one_mul, mul_one, Matrix.one_mul]
    abel
  · rw [transpose_sub, transpose_one, hP.2]

/-- The squared norm of a vector splits along `P₀` and `P₁ = 1 - P₀` (Pythagoras). -/
theorem proj_pythagoras {P : Matrix ι ι ℝ} (hP : IsOrthProjector P) (v : ι → ℝ) :
    (P *ᵥ v) ⬝ᵥ (P *ᵥ v) + (complProj P *ᵥ v) ⬝ᵥ (complProj P *ᵥ v) = v ⬝ᵥ v := by
  rw [proj_norm_sq hP, proj_norm_sq (complProj_isOrthProjector hP)]
  unfold complProj
  rw [sub_mulVec, one_mulVec, dotProduct_sub]
  ring

/-- The Born-rule probability of outcome `o` when the state `v` is measured with the two-outcome
projective measurement `{P, 1 - P}`: outcome `false` has weight `‖P v‖²` and outcome `true` has
weight `‖(1 - P) v‖²`. -/
def bornProb (P : Matrix ι ι ℝ) (v : ι → ℝ) : Bool → ℝ
  | false => (P *ᵥ v) ⬝ᵥ (P *ᵥ v)
  | true => (complProj P *ᵥ v) ⬝ᵥ (complProj P *ᵥ v)

/-- A squared norm is nonnegative. -/
theorem dot_self_nonneg' (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- Born weights are nonnegative. -/
theorem bornProb_nonneg (P : Matrix ι ι ℝ) (v : ι → ℝ) (o : Bool) : 0 ≤ bornProb P v o := by
  cases o <;> exact dot_self_nonneg' _

/-- The two Born weights of an orthogonal-projector measurement sum to `‖v‖²`. -/
theorem bornProb_add {P : Matrix ι ι ℝ} (hP : IsOrthProjector P) (v : ι → ℝ) :
    bornProb P v false + bornProb P v true = v ⬝ᵥ v :=
  proj_pythagoras hP v

/-- On a unit state, the two Born weights sum to `1`. -/
theorem bornProb_add_unit {P : Matrix ι ι ℝ} (hP : IsOrthProjector P) {v : ι → ℝ}
    (hv : IsUnitVector v) : bornProb P v false + bornProb P v true = 1 := by
  rw [bornProb_add hP]
  exact hv

/-- A vector lies in `M₀ = range P` exactly when `P v = v`. -/
def InM0 (P : Matrix ι ι ℝ) (v : ι → ℝ) : Prop :=
  P *ᵥ v = v

/-- A vector lies in `M₁ = ker P = range (1 - P)` exactly when `P v = 0`. -/
def InM1 (P : Matrix ι ι ℝ) (v : ι → ℝ) : Prop :=
  P *ᵥ v = 0

/-- A unit vector in `M₀` is measured as `false` with probability exactly `1`. -/
theorem bornProb_of_inM0 {P : Matrix ι ι ℝ} {v : ι → ℝ} (hv : IsUnitVector v)
    (h0 : InM0 P v) : bornProb P v false = 1 := by
  show (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = 1
  rw [h0]
  exact hv

/-- A unit vector in `M₁` is measured as `true` with probability exactly `1`. -/
theorem bornProb_of_inM1 {P : Matrix ι ι ℝ} {v : ι → ℝ} (hv : IsUnitVector v)
    (h1 : InM1 P v) : bornProb P v true = 1 := by
  show (complProj P *ᵥ v) ⬝ᵥ (complProj P *ᵥ v) = 1
  unfold complProj
  rw [sub_mulVec, one_mulVec, h1, sub_zero]
  exact hv

/-- A unit vector in `M₀` is never measured as `true`. -/
theorem bornProb_true_of_inM0 {P : Matrix ι ι ℝ} (hP : IsOrthProjector P) {v : ι → ℝ}
    (hv : IsUnitVector v) (h0 : InM0 P v) : bornProb P v true = 0 := by
  have h := bornProb_add_unit hP hv
  rw [bornProb_of_inM0 hv h0] at h
  linarith

/-- A unit vector in `M₁` is never measured as `false`. -/
theorem bornProb_false_of_inM1 {P : Matrix ι ι ℝ} (hP : IsOrthProjector P) {v : ι → ℝ}
    (hv : IsUnitVector v) (h1 : InM1 P v) : bornProb P v false = 0 := by
  have h := bornProb_add_unit hP hv
  rw [bornProb_of_inM1 hv h1] at h
  linarith

/-! ## Section 2: Raz's promise problem -/

/-- Alice's input in Raz's problem: a vector `x` and the projector `P₀` onto `M₀`. -/
structure RazAliceInput (ι : Type) where
  -- Alice's vector `x ∈ ℝ^ι`.
  x : ι → ℝ
  -- The orthogonal projector onto Alice's subspace `M₀`; `M₁` is its orthogonal complement.
  P0 : Matrix ι ι ℝ

/-- Well-formedness of an instance `((x, P₀), U)`: `x` is a unit vector, `P₀` is an orthogonal
projector of trace `d / 2` (so `M₀` and `M₁ = M₀^⊥` both have dimension `d / 2`), and `U` is
orthogonal. -/
structure RazValidInstance (a : RazAliceInput ι) (U : Matrix ι ι ℝ) : Prop where
  -- Alice's vector has norm one.
  unit : IsUnitVector a.x
  -- `P₀` is an orthogonal projector.
  proj : IsOrthProjector a.P0
  -- `M₀` has half the ambient dimension: `2 · trace P₀ = d`.
  half_dim : 2 * trace a.P0 = (Fintype.card ι : ℝ)
  -- Bob's matrix is orthogonal.
  orth : IsOrthogonalMatrix U

/-- Raz's exact promise relation: the instance is valid, and the answer `false` means
`U x ∈ M₀` while the answer `true` means `U x ∈ M₁`. -/
def RazPromise (a : RazAliceInput ι) (U : Matrix ι ι ℝ) : Bool → Prop
  | false => RazValidInstance a U ∧ InM0 a.P0 (U *ᵥ a.x)
  | true => RazValidInstance a U ∧ InM1 a.P0 (U *ᵥ a.x)

/-- Raz's robust `δ`-gap promise relation: the instance is valid and the Born weight of the
subspace named by the answer is at least `1 - δ`. -/
def RazGapPromise (δ : ℝ) (a : RazAliceInput ι) (U : Matrix ι ι ℝ) (b : Bool) : Prop :=
  RazValidInstance a U ∧ 1 - δ ≤ bornProb a.P0 (U *ᵥ a.x) b

/-- The two branches of the exact promise are mutually exclusive: a unit vector cannot lie in
both `M₀` and `M₁`. -/
theorem razPromise_exclusive {a : RazAliceInput ι} {U : Matrix ι ι ℝ}
    (h0 : RazPromise a U false) (h1 : RazPromise a U true) : False := by
  obtain ⟨hv, hM0⟩ := h0
  obtain ⟨_, hM1⟩ := h1
  have hunit := orthogonal_unit hv.orth hv.unit
  have heq : U *ᵥ a.x = 0 := by
    unfold InM0 at hM0
    unfold InM1 at hM1
    rw [← hM0, hM1]
  unfold IsUnitVector at hunit
  rw [heq, dotProduct_zero] at hunit
  exact zero_ne_one hunit

/-- The exact promise implies the `δ`-gap promise for every `δ ≥ 0`. -/
theorem razPromise_gap {a : RazAliceInput ι} {U : Matrix ι ι ℝ} {b : Bool} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : RazPromise a U b) : RazGapPromise δ a U b := by
  cases b with
  | false =>
      obtain ⟨hv, h0⟩ := h
      refine ⟨hv, ?_⟩
      rw [bornProb_of_inM0 (orthogonal_unit hv.orth hv.unit) h0]
      linarith
  | true =>
      obtain ⟨hv, h1⟩ := h
      refine ⟨hv, ?_⟩
      rw [bornProb_of_inM1 (orthogonal_unit hv.orth hv.unit) h1]
      linarith

end General

/-! ## Section 3: Two-round interactive quantum protocols -/

/-- A two-round interactive quantum protocol with real amplitudes on the register `ℝ^ι`.

Alice prepares the state `aliceState a` and sends it on `q₁` qubits; Bob applies the orthogonal
map `bobMap b` and returns the state on `q₂` qubits; Alice measures with the projective
measurement `{aliceMeas a, 1 - aliceMeas a}`. The register fits on the declared qubits because
`card ι ≤ 2^{q₁}` and `card ι ≤ 2^{q₂}`. -/
structure TwoRoundQuantumProtocol (A B ι : Type) [Fintype ι] where
  -- Number of qubits of Alice's message.
  q₁ : ℕ
  -- Number of qubits of Bob's reply.
  q₂ : ℕ
  -- The register fits in Alice's message.
  fits₁ : Fintype.card ι ≤ 2 ^ q₁
  -- The register fits in Bob's reply.
  fits₂ : Fintype.card ι ≤ 2 ^ q₂
  -- Alice's first message, a pure state determined by her input.
  aliceState : A → ι → ℝ
  -- Bob's orthogonal operation, determined by his input.
  bobMap : B → Matrix ι ι ℝ
  -- Alice's final measurement projector (outcome `false`), determined by her input.
  aliceMeas : A → Matrix ι ι ℝ

namespace TwoRoundQuantumProtocol

variable {A B ι : Type} [Fintype ι] [DecidableEq ι]

/-- Total quantum communication `q₁ + q₂` of a two-round protocol. -/
def cost (Q : TwoRoundQuantumProtocol A B ι) : ℕ :=
  Q.q₁ + Q.q₂

/-- Probability that the protocol outputs `o` on inputs `(a, b)`, given by the Born rule applied
to the returned state `bobMap b · aliceState a`. -/
def outProb (Q : TwoRoundQuantumProtocol A B ι) (a : A) (b : B) (o : Bool) : ℝ :=
  bornProb (Q.aliceMeas a) (Q.bobMap b *ᵥ Q.aliceState a) o

/-- Physical well-formedness on a pair of inputs: Alice's state is a unit vector, Bob's map is
orthogonal, and Alice's measurement is an orthogonal projector. -/
structure WellFormedAt (Q : TwoRoundQuantumProtocol A B ι) (a : A) (b : B) : Prop where
  -- Alice's message is normalized.
  state_unit : IsUnitVector (Q.aliceState a)
  -- Bob's operation is orthogonal (a real unitary).
  bob_orth : IsOrthogonalMatrix (Q.bobMap b)
  -- Alice's measurement is projective.
  meas_proj : IsOrthProjector (Q.aliceMeas a)

/-- Outcome probabilities are nonnegative. -/
theorem outProb_nonneg (Q : TwoRoundQuantumProtocol A B ι) (a : A) (b : B) (o : Bool) :
    0 ≤ Q.outProb a b o :=
  bornProb_nonneg _ _ _

/-- On well-formed inputs, the two outcome probabilities sum to `1`. -/
theorem outProb_add (Q : TwoRoundQuantumProtocol A B ι) {a : A} {b : B}
    (h : Q.WellFormedAt a b) : Q.outProb a b false + Q.outProb a b true = 1 :=
  bornProb_add_unit h.meas_proj (orthogonal_unit h.bob_orth h.state_unit)

/-- The protocol solves a promise relation with zero error: on every promised `(a, b, o)` it
outputs `o` with probability exactly `1`. -/
def SolvesExactly (Q : TwoRoundQuantumProtocol A B ι) (R : A → B → Bool → Prop) : Prop :=
  ∀ a b o, R a b o → Q.outProb a b o = 1

/-- The protocol solves a promise relation with error at most `δ`: on every promised `(a, b, o)`
the wrong output `!o` has probability at most `δ`. -/
def SolvesWithError (Q : TwoRoundQuantumProtocol A B ι) (R : A → B → Bool → Prop)
    (δ : ℝ) : Prop :=
  ∀ a b o, R a b o → Q.outProb a b (!o) ≤ δ

end TwoRoundQuantumProtocol

/-! ## Section 4: Raz's protocol and the quantum upper bound -/

section RazProtocol

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Number of qubits needed to hold a register of dimension `d = card ι`, namely `⌈log₂ d⌉`. -/
def registerQubits (ι : Type) [Fintype ι] : ℕ :=
  Nat.clog 2 (Fintype.card ι)

/-- A register of dimension `d` fits on `⌈log₂ d⌉` qubits. -/
theorem card_le_two_pow_registerQubits (ι : Type) [Fintype ι] :
    Fintype.card ι ≤ 2 ^ registerQubits ι :=
  Nat.le_pow_clog (by decide) _

/-- **Raz's protocol.** Round 1: Alice sends `|x⟩` on `⌈log₂ d⌉` qubits. Round 2: Bob applies `U`
and sends `U |x⟩` back on `⌈log₂ d⌉` qubits. Alice then measures `{P₀, P₁}` and outputs the
index of the observed subspace. -/
def razProtocol (ι : Type) [Fintype ι] :
    TwoRoundQuantumProtocol (RazAliceInput ι) (Matrix ι ι ℝ) ι where
  q₁ := registerQubits ι
  q₂ := registerQubits ι
  fits₁ := card_le_two_pow_registerQubits ι
  fits₂ := card_le_two_pow_registerQubits ι
  aliceState a := a.x
  bobMap U := U
  aliceMeas a := a.P0

/-- Raz's protocol communicates exactly `2 ⌈log₂ d⌉` qubits. -/
theorem razProtocol_cost : (razProtocol ι).cost = 2 * registerQubits ι := by
  show registerQubits ι + registerQubits ι = 2 * registerQubits ι
  ring

/-- The outcome probabilities of Raz's protocol are `‖P₀ U x‖²` and `‖P₁ U x‖²`. -/
theorem razProtocol_outProb (a : RazAliceInput ι) (U : Matrix ι ι ℝ) (o : Bool) :
    (razProtocol ι).outProb a U o = bornProb a.P0 (U *ᵥ a.x) o :=
  rfl

/-- Raz's protocol is physically well formed on every valid instance. -/
theorem razProtocol_wellFormed {a : RazAliceInput ι} {U : Matrix ι ι ℝ}
    (h : RazValidInstance a U) : (razProtocol ι).WellFormedAt a U :=
  ⟨h.unit, h.orth, h.proj⟩

/-- On valid instances the outcome `false` has probability `‖P₀ U x‖²` and the outcome `true`
has probability `1 - ‖P₀ U x‖²`. -/
theorem razProtocol_outProb_true {a : RazAliceInput ι} {U : Matrix ι ι ℝ}
    (h : RazValidInstance a U) :
    (razProtocol ι).outProb a U true = 1 - (a.P0 *ᵥ (U *ᵥ a.x)) ⬝ᵥ (a.P0 *ᵥ (U *ᵥ a.x)) := by
  have hsum := (razProtocol ι).outProb_add (razProtocol_wellFormed h)
  have hf : (razProtocol ι).outProb a U false =
      (a.P0 *ᵥ (U *ᵥ a.x)) ⬝ᵥ (a.P0 *ᵥ (U *ᵥ a.x)) := rfl
  linarith

/-- Raz's protocol answers every exact promise instance correctly with probability exactly `1`.
-/
theorem razProtocol_solvesExactly : (razProtocol ι).SolvesExactly RazPromise := by
  intro a U o h
  rw [razProtocol_outProb]
  cases o with
  | false => exact bornProb_of_inM0 (orthogonal_unit h.1.orth h.1.unit) h.2
  | true => exact bornProb_of_inM1 (orthogonal_unit h.1.orth h.1.unit) h.2

/-- Raz's protocol errs with probability at most `δ` on every `δ`-gap promise instance. -/
theorem razProtocol_solvesWithError (δ : ℝ) :
    (razProtocol ι).SolvesWithError (RazGapPromise δ) δ := by
  intro a U o h
  have hsum := (razProtocol ι).outProb_add (razProtocol_wellFormed h.1)
  have hcorrect : 1 - δ ≤ (razProtocol ι).outProb a U o := h.2
  cases o with
  | false => show (razProtocol ι).outProb a U true ≤ δ; linarith
  | true => show (razProtocol ι).outProb a U false ≤ δ; linarith

/-- **Raz's quantum upper bound (`raz99_quantum_interactive_ub`).** Raz's two-round protocol
uses `2 ⌈log₂ d⌉` qubits, both messages fit on `⌈log₂ d⌉` qubits, it answers every exact
promise instance with probability `1` (and the wrong answer with probability `0`), and on the
`δ`-gap promise it errs with probability at most `δ`. -/
theorem raz99_quantum_interactive_ub (δ : ℝ) :
    (razProtocol ι).cost = 2 * Nat.clog 2 (Fintype.card ι) ∧
      Fintype.card ι ≤ 2 ^ Nat.clog 2 (Fintype.card ι) ∧
      (razProtocol ι).SolvesExactly RazPromise ∧
      (∀ a U o, RazPromise a U o → (razProtocol ι).outProb a U (!o) = 0) ∧
      (razProtocol ι).SolvesWithError (RazGapPromise δ) δ := by
  refine ⟨razProtocol_cost, card_le_two_pow_registerQubits ι, razProtocol_solvesExactly,
    ?_, razProtocol_solvesWithError δ⟩
  intro a U o h
  rw [razProtocol_outProb]
  cases o with
  | false => exact bornProb_true_of_inM0 h.1.proj (orthogonal_unit h.1.orth h.1.unit) h.2
  | true => exact bornProb_false_of_inM1 h.1.proj (orthogonal_unit h.1.orth h.1.unit) h.2

/-- The one-round special case "is `y ∈ M₀` or `y ∈ M₀^⊥`?" is the instance with `U = 1`: Alice
sends `|y⟩` and the receiver measures `{P₀, P₁}`; the answer is again exact. -/
theorem raz99_identity_special_case (a : RazAliceInput ι) (o : Bool)
    (h : RazPromise a (1 : Matrix ι ι ℝ) o) : bornProb a.P0 a.x o = 1 := by
  have := razProtocol_solvesExactly a 1 o h
  rwa [razProtocol_outProb, one_mulVec] at this

end RazProtocol

/-! ## Section 5: The finite sign-vector subfamily of Raz's problem -/

section SignFamily

variable {n : ℕ}

/-- The sign vector of `S ⊆ Fin n`: `-1` on `S` and `+1` off `S`, i.e. `1 - 2 · 1_S`. -/
def signVec (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  1 - 2 * (if i ∈ S then 1 else 0)

/-- Every coordinate of a sign vector squares to `1`. -/
theorem signVec_mul_self (S : Finset (Fin n)) (i : Fin n) : signVec S i * signVec S i = 1 := by
  unfold signVec
  split_ifs <;> norm_num

/-- **Sign-vector inner products.** `⟨s_S, s_T⟩ = n - 2|S| - 2|T| + 4|S ∩ T|`. -/
theorem signVec_dot (S T : Finset (Fin n)) :
    signVec S ⬝ᵥ signVec T =
      (n : ℝ) - 2 * S.card - 2 * T.card + 4 * (S ∩ T).card := by
  unfold dotProduct signVec
  have hexp : ∀ i : Fin n, (1 - 2 * (if i ∈ S then (1 : ℝ) else 0)) *
      (1 - 2 * (if i ∈ T then (1 : ℝ) else 0)) =
      1 - 2 * (if i ∈ S then (1 : ℝ) else 0) - 2 * (if i ∈ T then (1 : ℝ) else 0) +
        4 * (if i ∈ S ∩ T then (1 : ℝ) else 0) := by
    intro i
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> norm_num [hS, hT]
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The sign vector of `S` has squared norm `n`. -/
theorem signVec_dot_self (S : Finset (Fin n)) : signVec S ⬝ᵥ signVec S = n := by
  unfold dotProduct
  simp only [signVec_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Two sign vectors are orthogonal exactly when `n + 4|S ∩ T| = 2|S| + 2|T|`. -/
theorem signVec_orth_iff (S T : Finset (Fin n)) :
    signVec S ⬝ᵥ signVec T = 0 ↔ n + 4 * (S ∩ T).card = 2 * S.card + 2 * T.card := by
  rw [signVec_dot]
  constructor
  · intro h
    have h' : ((n + 4 * (S ∩ T).card : ℕ) : ℝ) = ((2 * S.card + 2 * T.card : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h'
  · intro h
    have h' : ((n + 4 * (S ∩ T).card : ℕ) : ℝ) = ((2 * S.card + 2 * T.card : ℕ) : ℝ) := by
      rw [h]
    push_cast at h'
    linarith

/-- Alice's vector `x_S = (s_S / √n) ⊕ 0 ∈ ℝ^{Fin n ⊕ Fin n}`. -/
noncomputable def signState (S : Finset (Fin n)) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i => signVec S i / Real.sqrt n) 0

/-- Bob's orthogonal matrix `U_T = diag(s_T) ⊕ 1`. -/
noncomputable def signUnitary (T : Finset (Fin n)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks (diagonal (signVec T)) 0 0 1

/-- The selector of the coordinates `i ≠ 0` of the second block, as a `0/1` vector. -/
def tailMask (i : Fin n) : ℝ :=
  if (i : ℕ) = 0 then 0 else 1

/-- Alice's fixed projector `P₀ = (J / n) ⊕ diag(tailMask)`: the orthogonal projector onto
`M₀ = span{(1, …, 1)} ⊕ {v : v₀ = 0}`, a subspace of dimension `1 + (n - 1) = n`. -/
noncomputable def signProj (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks (of fun _ _ => (1 : ℝ) / n) 0 0 (diagonal tailMask)

/-- Alice's input of the sign-vector instance attached to `S`. -/
noncomputable def signAlice (S : Finset (Fin n)) : RazAliceInput (Fin n ⊕ Fin n) :=
  ⟨signState S, signProj n⟩

/-- Each `tailMask` coordinate is idempotent. -/
theorem tailMask_mul_self (i : Fin n) : tailMask i * tailMask i = tailMask i := by
  unfold tailMask
  split_ifs <;> norm_num

/-- The sum of `tailMask` over `Fin n` is `n - 1` when `n ≥ 1`. -/
theorem sum_tailMask (hn : 0 < n) : ∑ i : Fin n, tailMask i = (n : ℝ) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  simp [tailMask, Fin.val_succ]

/-- The matrix `J / n` is idempotent. -/
theorem avgMatrix_mul_self (hn : 0 < n) :
    (of fun (_ : Fin n) (_ : Fin n) => (1 : ℝ) / n) * (of fun _ _ => (1 : ℝ) / n) =
      of fun _ _ => (1 : ℝ) / n := by
  ext i j
  simp only [mul_apply, of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- `P₀` is an orthogonal projector. -/
theorem signProj_isOrthProjector (hn : 0 < n) : IsOrthProjector (signProj n) := by
  refine ⟨?_, ?_⟩
  · unfold signProj
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, avgMatrix_mul_self hn,
      diagonal_mul_diagonal, tailMask_mul_self]
  · unfold signProj
    rw [fromBlocks_transpose]
    simp only [transpose_zero, diagonal_transpose]
    congr 1

/-- `2 · trace P₀ = 2n = card (Fin n ⊕ Fin n)`, so `M₀` has half the ambient dimension. -/
theorem signProj_half_dim (hn : 0 < n) :
    2 * trace (signProj n) = (Fintype.card (Fin n ⊕ Fin n) : ℝ) := by
  unfold trace signProj
  rw [Fintype.sum_sum_type]
  simp only [diag_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂, of_apply, diagonal_apply_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_sum]
  rw [sum_tailMask hn]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp
  ring

/-- `U_T` is orthogonal. -/
theorem signUnitary_orth (T : Finset (Fin n)) : IsOrthogonalMatrix (signUnitary T) := by
  unfold IsOrthogonalMatrix signUnitary
  rw [fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_zero, transpose_one, diagonal_transpose, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, diagonal_mul_diagonal,
    signVec_mul_self]
  rw [← diagonal_one, fromBlocks_diagonal]
  ext i j
  cases i <;> cases j <;> simp [diagonal_apply, one_apply]

/-- `x_S` is a unit vector (for `n ≥ 1`). -/
theorem signState_unit (hn : 0 < n) (S : Finset (Fin n)) : IsUnitVector (signState S) := by
  unfold IsUnitVector dotProduct signState
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero]
  have hs : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
  have : ∀ i : Fin n, signVec S i / Real.sqrt n * (signVec S i / Real.sqrt n) = 1 / n := by
    intro i
    rw [div_mul_div_comm, signVec_mul_self, hsq]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Every sign-vector instance is a valid instance of Raz's problem. -/
theorem signInstance_valid (hn : 0 < n) (S T : Finset (Fin n)) :
    RazValidInstance (signAlice S) (signUnitary T) :=
  ⟨signState_unit hn S, signProj_isOrthProjector hn, signProj_half_dim hn, signUnitary_orth T⟩

/-- Bob's transformed state: `U_T x_S = (s_S ⊙ s_T / √n) ⊕ 0`. -/
theorem signUnitary_mulVec (S T : Finset (Fin n)) :
    signUnitary T *ᵥ signState S =
      Sum.elim (fun i => signVec T i * (signVec S i / Real.sqrt n)) 0 := by
  unfold signUnitary signState
  rw [fromBlocks_mulVec]
  ext i
  cases i with
  | inl i =>
      simp only [Sum.elim_inl, Function.comp_def, Sum.elim_inr, zero_mulVec,
        add_zero, mulVec_diagonal]
  | inr i =>
      simp only [Sum.elim_inr, Function.comp_def, Sum.elim_inl, zero_mulVec,
        zero_add, mulVec_zero]

/-- `P₀ (U_T x_S) = (⟨s_S, s_T⟩ / (n √n)) · (1, …, 1) ⊕ 0`. -/
theorem signProj_mulVec (S T : Finset (Fin n)) :
    signProj n *ᵥ (signUnitary T *ᵥ signState S) =
      Sum.elim (fun _ => (signVec S ⬝ᵥ signVec T) / (n * Real.sqrt n)) 0 := by
  rw [signUnitary_mulVec]
  unfold signProj
  rw [fromBlocks_mulVec]
  ext i
  cases i with
  | inl i =>
      simp only [Sum.elim_inl, Function.comp_def, Sum.elim_inr, zero_mulVec, add_zero]
      unfold mulVec dotProduct
      simp only [of_apply]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp
      have hs : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [eq_div_iff (by positivity), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      field_simp
  | inr i =>
      simp only [Sum.elim_inr, Function.comp_def, Sum.elim_inl, zero_mulVec, zero_add]
      have : (fun x : Fin n => (0 : Fin n → ℝ) x) = 0 := rfl
      rw [this, mulVec_zero]

/-- When `S = T`, `U_T x_S ∈ M₀`. -/
theorem signInstance_inM0 (hn : 0 < n) (S : Finset (Fin n)) :
    InM0 (signAlice S).P0 (signUnitary S *ᵥ (signAlice S).x) := by
  show signProj n *ᵥ (signUnitary S *ᵥ signState S) = signUnitary S *ᵥ signState S
  rw [signProj_mulVec, signUnitary_mulVec, signVec_dot_self]
  ext i
  cases i with
  | inl i =>
      simp only [Sum.elim_inl]
      have hs : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [mul_div_assoc', mul_comm (signVec S i) (signVec S i), signVec_mul_self]
      field_simp
  | inr i => rfl

/-- When `s_S ⊥ s_T`, `U_T x_S ∈ M₁`. -/
theorem signInstance_inM1 {S T : Finset (Fin n)} (horth : signVec S ⬝ᵥ signVec T = 0) :
    InM1 (signAlice S).P0 (signUnitary T *ᵥ (signAlice S).x) := by
  show signProj n *ᵥ (signUnitary T *ᵥ signState S) = 0
  rw [signProj_mulVec, horth]
  ext i
  cases i <;> simp

/-- The sign-vector promise: answer `false` when `T = S` and answer `true` when `s_S ⊥ s_T`,
i.e. when `n + 4|S ∩ T| = 2|S| + 2|T|`. -/
def SignPromise (n : ℕ) (S T : Finset (Fin n)) : Bool → Prop
  | false => T = S
  | true => n + 4 * (S ∩ T).card = 2 * S.card + 2 * T.card

/-- **The sign-vector family is a subfamily of Raz's problem.** Every promised sign-vector input
`(S, T, b)` maps to a promised instance `((x_S, P₀), U_T, b)` of Raz's exact problem. -/
theorem signInstance_promise (hn : 0 < n) {S T : Finset (Fin n)} {b : Bool}
    (h : SignPromise n S T b) : RazPromise (signAlice S) (signUnitary T) b := by
  cases b with
  | false =>
      have hT : T = S := h
      subst hT
      exact ⟨signInstance_valid hn T T, signInstance_inM0 hn T⟩
  | true =>
      exact ⟨signInstance_valid hn S T, signInstance_inM1 ((signVec_orth_iff S T).mpr h)⟩

/-- **Quantum protocol for the sign-vector family.** Raz's protocol, run on the embedded instance,
uses `2 ⌈log₂ (2n)⌉` qubits and answers every promised sign-vector input with probability `1`. -/
theorem signFamily_quantum_ub (hn : 0 < n) :
    (razProtocol (Fin n ⊕ Fin n)).cost = 2 * Nat.clog 2 (2 * n) ∧
      ∀ S T b, SignPromise n S T b →
        (razProtocol (Fin n ⊕ Fin n)).outProb (signAlice S) (signUnitary T) b = 1 := by
  refine ⟨?_, fun S T b h => razProtocol_solvesExactly _ _ _ (signInstance_promise hn h)⟩
  rw [razProtocol_cost]
  unfold registerQubits
  rw [Fintype.card_sum, Fintype.card_fin, ← two_mul]

end SignFamily

end PNP.Raz99SubspacePromiseQuantumCore
