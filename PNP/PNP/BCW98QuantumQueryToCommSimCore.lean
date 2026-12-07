/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Query Algorithms and the BCW Query-to-Communication Compiler

This module develops the finite-dimensional foundations for the simulation theorem of Harry
Buhrman, Richard Cleve, and Avi Wigderson (*Quantum vs. classical communication and computation*,
STOC '98, pp. 63–68, `doi:10.1145/276698.276713`): every `T`-query quantum query algorithm for
`f : {0,1}^N → {0,1}` compiles into a `2T`-message quantum communication protocol for
`f(g(x_1, y_1), …, g(x_N, y_N))` that sends `2T · (⌈log₂ N⌉ + 1)` qubits and has exactly the same
acceptance probability on every input.

## Contents

1. **Real orthogonal state model.** States are real vectors `ι → ℝ`; an `OrthOp ι` is a real
   matrix whose action preserves the squared Euclidean norm. Constructors cover the identity,
   composition, permutations, diagonal sign phases, block-controlled operators, transport along
   equivalences, reflections `2|s⟩⟨s| - I`, Householder reflections, and the one-qubit Hadamard.
   `prepOp` maps any computational basis state to any prescribed unit vector.
2. **Quantum query algorithms (`QQueryAlg`).** A register type `S`, input-independent orthogonal
   operators, and before each query a choice `qry t : S → Option (Fin N)` of which basis states
   carry a query index. The oracle is the phase oracle `|s⟩ ↦ (-1)^{z_i} |s⟩` on basis states with
   query index `i`, and the identity elsewhere (so controlled queries and idle steps are allowed).
3. **Combinators.** Weighted superposition of algorithms (`QQueryAlg.mixW`), whose acceptance
   probability is the corresponding convex combination, and sequential OR composition
   (`QQueryAlg.orComp`) with acceptance probability `1 - (1 - p₁)(1 - p₂)`.
4. **Two-party quantum communication protocols (`QCommProtocol`).** Alice holds a private register
   `A` and Bob holds `B`. A channel register `C` with `|C| ≤ 2^m` (`m` qubits) travels back and
   forth: in each round trip Alice acts on `A × C`, sends `C`, Bob acts on `C × B`, and sends `C`
   back. Cost is `2 · roundTrips · m` qubits.
5. **BCW compiler (`bcw_query_to_comm_simulation`).** For every Boolean gadget
   `g : Bool → Bool → Bool`, the identity
   `(-1)^{g(a,b)} = (-1)^{g(a,0)} · (-1)^{(g(a,0) ⊕ g(a,1)) ∧ b}` lets Alice load the query index
   and one message bit into the channel, Bob apply the phase `(-1)^{bit ∧ y_i}`, and Alice
   uncompute the channel exactly.

## Honest scope notes

- Amplitudes are real. Real-amplitude circuits simulate complex ones with one extra qubit, but
  that simulation is not formalized here; all statements are about the real model.
- The query location may depend on the time step (`qry t`). In the standard fixed-register model
  this corresponds to input-independent SWAPs before and after each query.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BCW98QuantumQueryToCommSimCore

open scoped BigOperators

/-! ## Section 1: Real states and norm-preserving operators -/

/-- A finite-dimensional real quantum state vector indexed by the basis type `ι`. -/
abbrev QState (ι : Type*) := ι → ℝ

/-- Squared Euclidean norm `‖v‖² = ∑ i, v i ^ 2`. -/
def normSq {ι : Type*} [Fintype ι] (v : QState ι) : ℝ :=
  ∑ i, v i ^ 2

/-- Euclidean inner product `⟨u, v⟩ = ∑ i, u i * v i`. -/
def qInner {ι : Type*} [Fintype ι] (u v : QState ι) : ℝ :=
  ∑ i, u i * v i

/-- Computational basis vector `|a⟩`. -/
def basisState {ι : Type*} [DecidableEq ι] (a : ι) : QState ι :=
  fun i => if i = a then 1 else 0

/-- Squared norms are nonnegative. -/
theorem normSq_nonneg {ι : Type*} [Fintype ι] (v : QState ι) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

/-- Every basis vector is a unit vector. -/
theorem normSq_basisState {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) :
    normSq (basisState a) = 1 := by
  simp [normSq, basisState]

/-- The inner product of a vector with itself is its squared norm. -/
theorem qInner_self {ι : Type*} [Fintype ι] (v : QState ι) : qInner v v = normSq v := by
  simp only [qInner, normSq, sq]

/-- Cauchy–Schwarz for finite real vectors: `⟨u, v⟩² ≤ ‖u‖² · ‖v‖²`. -/
theorem qInner_sq_le {ι : Type*} [Fintype ι] (u v : QState ι) :
    qInner u v ^ 2 ≤ normSq u * normSq v :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- A vector with squared norm zero is the zero vector. -/
theorem eq_zero_of_normSq_eq_zero {ι : Type*} [Fintype ι] {v : QState ι}
    (h : normSq v = 0) : v = 0 := by
  funext i
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).mp h i
    (Finset.mem_univ i)
  simpa using h0

/-- A real orthogonal operator: a matrix whose action preserves squared norms. -/
structure OrthOp (ι : Type*) [Fintype ι] where
  -- Matrix entries.
  mat : ι → ι → ℝ
  -- Norm preservation of the induced linear map.
  norm_apply : ∀ v : QState ι, normSq (fun i => ∑ j, mat i j * v j) = normSq v

/-- Action of an `OrthOp` on a state. -/
def OrthOp.apply {ι : Type*} [Fintype ι] (U : OrthOp ι) (v : QState ι) : QState ι :=
  fun i => ∑ j, U.mat i j * v j

/-- Orthogonal operators preserve squared norms. -/
theorem OrthOp.normSq_apply {ι : Type*} [Fintype ι] (U : OrthOp ι) (v : QState ι) :
    normSq (U.apply v) = normSq v :=
  U.norm_apply v

/-- Linearity of `OrthOp.apply` over finite sums. -/
theorem OrthOp.apply_sum {ι H : Type*} [Fintype ι] [Fintype H] (U : OrthOp ι)
    (f : H → QState ι) :
    U.apply (fun i => ∑ h, f h i) = fun i => ∑ h, U.apply (f h) i := by
  funext i
  simp only [OrthOp.apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Homogeneity of `OrthOp.apply`. -/
theorem OrthOp.apply_smul {ι : Type*} [Fintype ι] (U : OrthOp ι) (c : ℝ) (f : QState ι) :
    U.apply (fun i => c * f i) = fun i => c * U.apply f i := by
  funext i
  simp only [OrthOp.apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `OrthOp.apply` maps the zero vector to zero. -/
theorem OrthOp.apply_zero {ι : Type*} [Fintype ι] (U : OrthOp ι) :
    U.apply (fun _ => 0) = fun _ => 0 := by
  funext i
  simp [OrthOp.apply]

/-- The identity operator. -/
def OrthOp.id (ι : Type*) [Fintype ι] [DecidableEq ι] : OrthOp ι where
  mat i j := if i = j then 1 else 0
  norm_apply v := by
    have h : (fun i => ∑ j, (if i = j then (1 : ℝ) else 0) * v j) = v := by
      funext i; simp
    rw [h]

/-- The identity operator acts trivially. -/
@[simp] theorem OrthOp.apply_id {ι : Type*} [Fintype ι] [DecidableEq ι] (v : QState ι) :
    (OrthOp.id ι).apply v = v := by
  funext i; simp [OrthOp.apply, OrthOp.id]

/-- Composition `U ∘ V` of orthogonal operators. -/
def OrthOp.comp {ι : Type*} [Fintype ι] (U V : OrthOp ι) : OrthOp ι where
  mat i k := ∑ j, U.mat i j * V.mat j k
  norm_apply v := by
    have h : (fun i => ∑ k, (∑ j, U.mat i j * V.mat j k) * v k) = U.apply (V.apply v) := by
      funext i
      simp only [OrthOp.apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h, U.normSq_apply, V.normSq_apply]

/-- Composition acts sequentially. -/
@[simp] theorem OrthOp.apply_comp {ι : Type*} [Fintype ι] (U V : OrthOp ι) (v : QState ι) :
    (U.comp V).apply v = U.apply (V.apply v) := by
  funext i
  simp only [OrthOp.apply, OrthOp.comp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- Permutation operator `|j⟩ ↦ |e j⟩` induced by a bijection `e`. -/
def OrthOp.ofEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ ι) : OrthOp ι where
  mat i j := if j = e.symm i then 1 else 0
  norm_apply v := by
    have h : (fun i => ∑ j, (if j = e.symm i then (1 : ℝ) else 0) * v j) =
        fun i => v (e.symm i) := by
      funext i; simp
    rw [h]
    exact Equiv.sum_comp e.symm (fun i => v i ^ 2)

/-- Pointwise action of a permutation operator. -/
@[simp] theorem OrthOp.apply_ofEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ ι)
    (v : QState ι) (i : ι) : (OrthOp.ofEquiv e).apply v i = v (e.symm i) := by
  simp [OrthOp.apply, OrthOp.ofEquiv]

/-- The real sign `(-1)^b`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- Signs square to one. -/
@[simp] theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> norm_num [sgn]

/-- Signs multiply like `xor`. -/
theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

/-- Diagonal sign-phase operator `|i⟩ ↦ (-1)^{s i} |i⟩`. -/
def OrthOp.signPhase {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → Bool) : OrthOp ι where
  mat i j := if i = j then sgn (s i) else 0
  norm_apply v := by
    have h : (fun i => ∑ j, (if i = j then sgn (s i) else 0) * v j) =
        fun i => sgn (s i) * v i := by
      funext i; simp
    rw [h]
    unfold normSq
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, sgn_sq, one_mul]

/-- Pointwise action of a sign-phase operator. -/
@[simp] theorem OrthOp.apply_signPhase {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → Bool)
    (v : QState ι) (i : ι) : (OrthOp.signPhase s).apply v i = sgn (s i) * v i := by
  simp [OrthOp.apply, OrthOp.signPhase]

/-- Pointwise formula for block-controlled matrices. -/
private theorem ctrl_sum {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (U : α → OrthOp β) (v : QState (α × β)) (p : α × β) :
    ∑ q : α × β, (if p.1 = q.1 then (U p.1).mat p.2 q.2 else 0) * v q =
      (U p.1).apply (fun b => v (p.1, b)) p.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · simp [OrthOp.apply]
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb]
  · simp

/-- Block-controlled operator on `α × β`: apply `U a` to the `β` component when the control is
`a`. -/
def OrthOp.ctrl {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] (U : α → OrthOp β) :
    OrthOp (α × β) where
  mat p q := if p.1 = q.1 then (U p.1).mat p.2 q.2 else 0
  norm_apply v := by
    have h : (fun p : α × β => ∑ q : α × β, (if p.1 = q.1 then (U p.1).mat p.2 q.2 else 0) * v q) =
        fun p => (U p.1).apply (fun b => v (p.1, b)) p.2 := by
      funext p; exact ctrl_sum U v p
    rw [h]
    unfold normSq
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => (U a).normSq_apply (fun b => v (a, b))

/-- Pointwise action of a block-controlled operator. -/
theorem OrthOp.apply_ctrl {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (U : α → OrthOp β) (v : QState (α × β)) (a : α) (b : β) :
    (OrthOp.ctrl U).apply v (a, b) = (U a).apply (fun b' => v (a, b')) b :=
  ctrl_sum U v (a, b)

/-- Transport an operator along an equivalence `e : α ≃ β`. -/
def OrthOp.conjEquiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (U : OrthOp α) :
    OrthOp β where
  mat b b' := U.mat (e.symm b) (e.symm b')
  norm_apply v := by
    have h : (fun b => ∑ b', U.mat (e.symm b) (e.symm b') * v b') =
        fun b => U.apply (fun a => v (e a)) (e.symm b) := by
      funext b
      simp only [OrthOp.apply]
      exact Fintype.sum_equiv e.symm _ _ fun b' => by simp
    rw [h]
    unfold normSq
    rw [Equiv.sum_comp e.symm (fun a => U.apply (fun a => v (e a)) a ^ 2)]
    have h2 := U.normSq_apply (fun a => v (e a))
    unfold normSq at h2
    rw [h2]
    exact Equiv.sum_comp e (fun b => v b ^ 2)

/-- Pointwise action of a transported operator. -/
theorem OrthOp.apply_conjEquiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (U : OrthOp α) (v : QState β) (b : β) :
    (OrthOp.conjEquiv e U).apply v b = U.apply (fun a => v (e a)) (e.symm b) := by
  simp only [OrthOp.apply, OrthOp.conjEquiv]
  exact Fintype.sum_equiv e.symm _ _ fun b' => by simp

/-- Act with `U` on the first factor of `α × β` (that is, `U ⊗ I`). -/
def OrthOp.onFst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (U : OrthOp α) :
    OrthOp (α × β) :=
  OrthOp.conjEquiv (Equiv.prodComm β α) (OrthOp.ctrl fun _ : β => U)

/-- Pointwise action of `U ⊗ I`. -/
theorem OrthOp.apply_onFst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (U : OrthOp α) (v : QState (α × β)) (a : α) (b : β) :
    (OrthOp.onFst U).apply v (a, b) = U.apply (fun a' => v (a', b)) a := by
  rw [OrthOp.onFst, OrthOp.apply_conjEquiv]
  exact OrthOp.apply_ctrl _ _ b a

/-- Act with `V` on the second factor of `α × β` (that is, `I ⊗ V`). -/
def OrthOp.onSnd {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] (V : OrthOp β) :
    OrthOp (α × β) :=
  OrthOp.ctrl fun _ : α => V

/-- Pointwise action of `I ⊗ V`. -/
theorem OrthOp.apply_onSnd {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (V : OrthOp β) (v : QState (α × β)) (a : α) (b : β) :
    (OrthOp.onSnd V).apply v (a, b) = V.apply (fun b' => v (a, b')) b :=
  OrthOp.apply_ctrl _ _ a b

/-- Closed form of the reflection matrix action. -/
private theorem reflect_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (s v : QState ι) (i : ι) :
    ∑ j, (2 * s i * s j - if i = j then (1 : ℝ) else 0) * v j = 2 * qInner s v * s i - v i := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · have e : ∀ j, 2 * s i * s j * v j = (2 * s i) * (s j * v j) := fun j => by ring
    simp only [e, ← Finset.mul_sum, qInner]
    ring
  · simp

/-- The reflection `2|s⟩⟨s| - I` about a unit vector `s`. -/
def OrthOp.reflect {ι : Type*} [Fintype ι] [DecidableEq ι] (s : QState ι)
    (hs : normSq s = 1) : OrthOp ι where
  mat i j := 2 * s i * s j - if i = j then 1 else 0
  norm_apply v := by
    have h : (fun i => ∑ j, (2 * s i * s j - if i = j then (1 : ℝ) else 0) * v j) =
        fun i => 2 * qInner s v * s i - v i := funext fun i => reflect_sum s v i
    rw [h]
    unfold normSq
    have e1 : ∀ i, (2 * qInner s v * s i - v i) ^ 2 =
        4 * qInner s v ^ 2 * s i ^ 2 - 4 * qInner s v * (s i * v i) + v i ^ 2 := fun i => by ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs' : ∑ i, s i ^ 2 = 1 := hs
    have hq : ∑ i, s i * v i = qInner s v := rfl
    rw [hs', hq]
    ring

/-- Pointwise action of the reflection about `s`. -/
theorem OrthOp.apply_reflect {ι : Type*} [Fintype ι] [DecidableEq ι] (s : QState ι)
    (hs : normSq s = 1) (v : QState ι) (i : ι) :
    (OrthOp.reflect s hs).apply v i = 2 * qInner s v * s i - v i :=
  reflect_sum s v i

/-- Closed form of the Householder matrix action. -/
private theorem householder_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (w v : QState ι)
    (W : ℝ) (i : ι) :
    ∑ j, ((if i = j then (1 : ℝ) else 0) - 2 * w i * w j / W) * v j =
      v i - 2 * qInner w v / W * w i := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp
  · have e : ∀ j, 2 * w i * w j / W * v j = (2 / W * w i) * (w j * v j) := fun j => by ring
    simp only [e, ← Finset.mul_sum, qInner]
    ring

/-- The Householder reflection `I - 2 |w⟩⟨w| / ‖w‖²` for a nonzero vector `w`. -/
noncomputable def OrthOp.householder {ι : Type*} [Fintype ι] [DecidableEq ι] (w : QState ι)
    (hw : normSq w ≠ 0) : OrthOp ι where
  mat i j := (if i = j then 1 else 0) - 2 * w i * w j / normSq w
  norm_apply v := by
    have h : (fun i => ∑ j, ((if i = j then (1 : ℝ) else 0) - 2 * w i * w j / normSq w) * v j) =
        fun i => v i - 2 * qInner w v / normSq w * w i :=
      funext fun i => householder_sum w v _ i
    rw [h]
    unfold normSq
    set W := ∑ i, w i ^ 2 with hW
    set c := qInner w v
    have hc : ∑ i, w i * v i = c := rfl
    have e1 : ∀ i, (v i - 2 * c / W * w i) ^ 2 =
        v i ^ 2 - 4 * c / W * (w i * v i) + 4 * c ^ 2 / W ^ 2 * w i ^ 2 := fun i => by ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
    rw [← hW]
    have hW0 : W ≠ 0 := hw
    field_simp
    ring

/-- Pointwise action of a Householder reflection. -/
theorem OrthOp.apply_householder {ι : Type*} [Fintype ι] [DecidableEq ι] (w : QState ι)
    (hw : normSq w ≠ 0) (v : QState ι) (i : ι) :
    (OrthOp.householder w hw).apply v i = v i - 2 * qInner w v / normSq w * w i :=
  householder_sum w v _ i

/-- The operator `prepOp a v hv` maps `|a⟩` to the unit vector `v` (a Householder reflection, or
the identity when `v = |a⟩`). -/
noncomputable def OrthOp.prepOp {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (v : QState ι) :
    OrthOp ι :=
  if h : normSq (fun i => basisState a i - v i) = 0 then OrthOp.id ι
  else OrthOp.householder (fun i => basisState a i - v i) h

/-- `prepOp a v` maps `|a⟩` to `v` when `v` is a unit vector. -/
theorem OrthOp.prepOp_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (v : QState ι)
    (hv : normSq v = 1) : (OrthOp.prepOp a v).apply (basisState a) = v := by
  unfold OrthOp.prepOp
  split_ifs with h
  · have h0 := eq_zero_of_normSq_eq_zero h
    funext i
    have := congrFun h0 i
    simp only [Pi.zero_apply, sub_eq_zero] at this
    simp [this]
  · funext i
    rw [OrthOp.apply_householder]
    set w : QState ι := fun i => basisState a i - v i
    have hinner : qInner w (basisState a) = 1 - v a := by
      simp [qInner, w, basisState]
    have hnorm : normSq w = 2 * (1 - v a) := by
      have e1 : ∀ j, (basisState a j - v j) ^ 2 =
          basisState a j ^ 2 - 2 * (basisState a j * v j) + v j ^ 2 := fun j => by ring
      have hb : ∑ j, basisState a j * v j = v a := by simp [basisState]
      have hb2 : ∑ j, basisState a j ^ 2 = 1 := normSq_basisState a
      have hv' : ∑ j, v j ^ 2 = 1 := hv
      simp only [normSq, w, e1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hb, hb2, hv']
      ring
    have hne : (1 : ℝ) - v a ≠ 0 := by
      intro h1
      apply h
      rw [hnorm, h1, mul_zero]
    rw [hinner, hnorm, div_self (mul_ne_zero two_ne_zero hne)]
    ring

/-- The `a`-coordinate of `prepOp a v` applied to `u` is `⟨v, u⟩` (for unit `v`). -/
theorem OrthOp.prepOp_apply_at {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (v : QState ι)
    (hv : normSq v = 1) (u : QState ι) : (OrthOp.prepOp a v).apply u a = qInner v u := by
  unfold OrthOp.prepOp
  split_ifs with h
  · have h0 := eq_zero_of_normSq_eq_zero h
    have hv' : v = basisState a := by
      funext i
      have := congrFun h0 i
      simp only [Pi.zero_apply, sub_eq_zero] at this
      exact this.symm
    subst hv'
    simp [qInner, basisState]
  · rw [OrthOp.apply_householder]
    set w : QState ι := fun i => basisState a i - v i
    have hnorm : normSq w = 2 * (1 - v a) := by
      have e1 : ∀ j, (basisState a j - v j) ^ 2 =
          basisState a j ^ 2 - 2 * (basisState a j * v j) + v j ^ 2 := fun j => by ring
      have hb : ∑ j, basisState a j * v j = v a := by simp [basisState]
      have hb2 : ∑ j, basisState a j ^ 2 = 1 := normSq_basisState a
      have hv' : ∑ j, v j ^ 2 = 1 := hv
      simp only [normSq, w, e1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hb, hb2, hv']
      ring
    have hne : (1 : ℝ) - v a ≠ 0 := by
      intro h1
      apply h
      rw [hnorm, h1, mul_zero]
    have hinner : qInner w u = u a - qInner v u := by
      simp only [qInner, w, sub_mul, Finset.sum_sub_distrib]
      simp [basisState]
    have hwa : w a = 1 - v a := by simp [w, basisState]
    rw [hinner, hnorm]
    have hb : basisState a a = 1 := by simp [basisState]
    rw [hb]
    field_simp
    ring

/-- The real one-qubit Hadamard matrix `(1/√2) [[1, 1], [1, -1]]` as an orthogonal operator. -/
noncomputable def OrthOp.hadamard : OrthOp Bool where
  mat a b := sgn (a && b) / Real.sqrt 2
  norm_apply v := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    simp only [normSq, Fintype.sum_bool, sgn]
    simp only [Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    have key : ∀ a b u w : ℝ, (a / Real.sqrt 2 * u + b / Real.sqrt 2 * w) ^ 2 =
        (a * u + b * w) ^ 2 / 2 :=
      fun a b u w => by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_pow, h2]
    rw [key, key]
    ring

/-- Pointwise action of the Hadamard operator. -/
theorem OrthOp.apply_hadamard (v : QState Bool) (b : Bool) :
    OrthOp.hadamard.apply v b = (v false + sgn b * v true) / Real.sqrt 2 := by
  simp only [OrthOp.apply, OrthOp.hadamard, Fintype.sum_bool]
  cases b <;> simp [sgn] <;> ring

/-- Basis vectors of a product type factor as products. -/
theorem basisState_prod {α β : Type*} [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (p : α × β) : basisState (a, b) p = basisState a p.1 * basisState b p.2 := by
  rcases p with ⟨a', b'⟩
  by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [basisState, ha, hb]

/-- The probability mass `∑_{s : acc s} v(s)²` that measuring `v` gives an accepting outcome. -/
def accMass {ι : Type*} [Fintype ι] (acc : ι → Bool) (v : QState ι) : ℝ :=
  ∑ s, if acc s then v s ^ 2 else 0

/-- Accepting mass is nonnegative. -/
theorem accMass_nonneg {ι : Type*} [Fintype ι] (acc : ι → Bool) (v : QState ι) :
    0 ≤ accMass acc v :=
  Finset.sum_nonneg fun s _ => by split_ifs <;> positivity

/-- Accepting and rejecting masses add up to the squared norm. -/
theorem accMass_add_not {ι : Type*} [Fintype ι] (acc : ι → Bool) (v : QState ι) :
    accMass acc v + accMass (fun s => !acc s) v = normSq v := by
  unfold accMass normSq
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by cases h : acc s <;> simp [h]

/-- Accepting mass is at most the squared norm. -/
theorem accMass_le_normSq {ι : Type*} [Fintype ι] (acc : ι → Bool) (v : QState ι) :
    accMass acc v ≤ normSq v := by
  have h := accMass_add_not acc v
  have h2 := accMass_nonneg (fun s => !acc s) v
  linarith

/-! ## Section 2: Quantum query algorithms -/

/-- Oracle bit for a basis state: `z i` if the basis state carries query index `i`, and `false`
(no phase) if it carries no query index. -/
def qbit {N : Nat} (z : Fin N → Bool) : Option (Fin N) → Bool
  | some i => z i
  | none => false

/-- Phase oracle `|s⟩ ↦ (-1)^{qbit z (q s)} |s⟩` for a query-location map `q`. -/
def oracleOp {N : Nat} {S : Type*} [Fintype S] [DecidableEq S] (z : Fin N → Bool)
    (q : S → Option (Fin N)) : OrthOp S :=
  OrthOp.signPhase fun s => qbit z (q s)

/-- A quantum query algorithm on `N` input bits with register basis `S`. Starting from `|start⟩`,
it applies `ops 0`, then for each `t < queries` the oracle (with locations `qry t`) followed by
`ops (t + 1)`, and finally measures in the computational basis, accepting on `accept`. -/
structure QQueryAlg (N : Nat) (S : Type*) [Fintype S] [DecidableEq S] where
  -- Number of oracle queries.
  queries : Nat
  -- Initial basis state.
  start : S
  -- Input-independent operator applied before query `t` (and `ops queries` at the end).
  ops : Nat → OrthOp S
  -- Query index carried by each basis state at query `t` (`none` means no query).
  qry : Nat → S → Option (Fin N)
  -- Accepting basis states.
  accept : S → Bool

namespace QQueryAlg

variable {N : Nat} {S : Type*} [Fintype S] [DecidableEq S]

/-- State immediately before `ops t` on input `z`. -/
def chi (A : QQueryAlg N S) (z : Fin N → Bool) : Nat → QState S
  | 0 => basisState A.start
  | t + 1 => (oracleOp z (A.qry t)).apply ((A.ops t).apply (A.chi z t))

/-- Final state of the algorithm on input `z`. -/
def finalState (A : QQueryAlg N S) (z : Fin N → Bool) : QState S :=
  (A.ops A.queries).apply (A.chi z A.queries)

/-- Unfolding `chi` at time zero. -/
theorem chi_zero (A : QQueryAlg N S) (z : Fin N → Bool) : A.chi z 0 = basisState A.start := rfl

/-- Unfolding `chi` at a successor time. -/
theorem chi_succ (A : QQueryAlg N S) (z : Fin N → Bool) (t : Nat) :
    A.chi z (t + 1) = (oracleOp z (A.qry t)).apply ((A.ops t).apply (A.chi z t)) := rfl

/-- Every intermediate state is a unit vector. -/
theorem normSq_chi (A : QQueryAlg N S) (z : Fin N → Bool) : ∀ t, normSq (A.chi z t) = 1
  | 0 => normSq_basisState _
  | t + 1 => by
      simp only [chi]
      rw [OrthOp.normSq_apply, OrthOp.normSq_apply, normSq_chi A z t]

/-- The final state is a unit vector. -/
theorem normSq_finalState (A : QQueryAlg N S) (z : Fin N → Bool) :
    normSq (A.finalState z) = 1 := by
  rw [finalState, OrthOp.normSq_apply, normSq_chi]

/-- Acceptance probability on input `z`. -/
def acceptProb (A : QQueryAlg N S) (z : Fin N → Bool) : ℝ :=
  accMass A.accept (A.finalState z)

/-- Acceptance probabilities are nonnegative. -/
theorem acceptProb_nonneg (A : QQueryAlg N S) (z : Fin N → Bool) : 0 ≤ A.acceptProb z :=
  accMass_nonneg _ _

/-- Acceptance probabilities are at most one. -/
theorem acceptProb_le_one (A : QQueryAlg N S) (z : Fin N → Bool) : A.acceptProb z ≤ 1 := by
  have h := accMass_le_normSq A.accept (A.finalState z)
  rwa [normSq_finalState] at h

/-- Two-sided bounded-error computation of `f` with error at most `ε`. -/
def ComputesWithError (A : QQueryAlg N S) (f : (Fin N → Bool) → Bool) (ε : ℝ) : Prop :=
  ∀ z, (f z = true → 1 - ε ≤ A.acceptProb z) ∧ (f z = false → A.acceptProb z ≤ ε)

/-- One-sided-error computation: never accepts a `0`-input, accepts a `1`-input with probability
at least `1 - ε`. -/
def ComputesOneSided (A : QQueryAlg N S) (f : (Fin N → Bool) → Bool) (ε : ℝ) : Prop :=
  ∀ z, (f z = false → A.acceptProb z = 0) ∧ (f z = true → 1 - ε ≤ A.acceptProb z)

/-- Exact computation of a partial function `f` on its promise. -/
def ComputesPartialExact (A : QQueryAlg N S) (f : (Fin N → Bool) → Option Bool) : Prop :=
  ∀ z b, f z = some b → A.acceptProb z = if b then 1 else 0

/-- One-sided error implies two-sided error with the same bound. -/
theorem ComputesOneSided.withError {A : QQueryAlg N S} {f : (Fin N → Bool) → Bool} {ε : ℝ}
    (h : A.ComputesOneSided f ε) (hε : 0 ≤ ε) : A.ComputesWithError f ε := fun z =>
  ⟨(h z).2, fun hf => by rw [(h z).1 hf]; exact hε⟩

/-- Flip the acceptance predicate. -/
def negate (A : QQueryAlg N S) : QQueryAlg N S :=
  { A with accept := fun s => !A.accept s }

/-- Negation does not change the evolution. -/
theorem negate_chi (A : QQueryAlg N S) (z : Fin N → Bool) : ∀ t, A.negate.chi z t = A.chi z t
  | 0 => rfl
  | t + 1 => by rw [chi_succ, chi_succ, negate_chi A z t]; rfl

/-- Negation complements the acceptance probability. -/
theorem negate_acceptProb (A : QQueryAlg N S) (z : Fin N → Bool) :
    A.negate.acceptProb z = 1 - A.acceptProb z := by
  have h := accMass_add_not A.accept (A.finalState z)
  rw [normSq_finalState] at h
  have hf : A.negate.finalState z = A.finalState z := by
    unfold finalState; rw [negate_chi]; rfl
  have : A.negate.acceptProb z = accMass (fun s => !A.accept s) (A.finalState z) := by
    unfold acceptProb; rw [hf]; rfl
  unfold acceptProb at *
  linarith

/-! ### Weighted superpositions of algorithms -/

/-- Weighted superposition of `R` algorithms sharing a start state and query count: prepare
`∑_r w(r) |r⟩` in a control register, then run algorithm `A r` controlled on `r`. -/
noncomputable def mixW {R : Nat} (hR : 0 < R) (w : QState (Fin R)) (T : Nat) (s0 : S)
    (A : Fin R → QQueryAlg N S) : QQueryAlg N (Fin R × S) where
  queries := T
  start := (⟨0, hR⟩, s0)
  ops t := if t = 0 then
      (OrthOp.ctrl fun r => (A r).ops 0).comp (OrthOp.onFst (OrthOp.prepOp ⟨0, hR⟩ w))
    else OrthOp.ctrl fun r => (A r).ops t
  qry t p := (A p.1).qry t p.2
  accept p := (A p.1).accept p.2

/-- The first operator of a weighted superposition. -/
theorem mixW_ops_zero {R : Nat} (hR : 0 < R) (w : QState (Fin R)) (T : Nat) (s0 : S)
    (A : Fin R → QQueryAlg N S) : (mixW hR w T s0 A).ops 0 =
      (OrthOp.ctrl fun r => (A r).ops 0).comp (OrthOp.onFst (OrthOp.prepOp ⟨0, hR⟩ w)) := rfl

/-- The later operators of a weighted superposition. -/
theorem mixW_ops_succ {R : Nat} (hR : 0 < R) (w : QState (Fin R)) (T : Nat) (s0 : S)
    (A : Fin R → QQueryAlg N S) (t : Nat) :
    (mixW hR w T s0 A).ops (t + 1) = OrthOp.ctrl fun r => (A r).ops (t + 1) := rfl

/-- In a weighted superposition, the post-operator state at every step is `∑_r w(r) |r⟩ ⊗ ψ_r`. -/
theorem mixW_ops_chi {R : Nat} (hR : 0 < R) (w : QState (Fin R)) (hw : normSq w = 1) (T : Nat)
    (s0 : S) (A : Fin R → QQueryAlg N S) (hS : ∀ r, (A r).start = s0) (z : Fin N → Bool) :
    ∀ t r s, ((mixW hR w T s0 A).ops t).apply ((mixW hR w T s0 A).chi z t) (r, s) =
      w r * ((A r).ops t).apply ((A r).chi z t) s := by
  intro t
  induction t with
  | zero =>
    intro r s
    rw [mixW_ops_zero, OrthOp.apply_comp, OrthOp.apply_ctrl]
    have hinner : (fun s' => (OrthOp.onFst (OrthOp.prepOp ⟨0, hR⟩ w)).apply
        ((mixW hR w T s0 A).chi z 0) (r, s')) = fun s' => w r * basisState s0 s' := by
      funext s'
      rw [OrthOp.apply_onFst]
      have hb : (fun a' : Fin R => (mixW hR w T s0 A).chi z 0 (a', s')) =
          fun a' => basisState s0 s' * basisState (⟨0, hR⟩ : Fin R) a' := by
        funext a'
        rw [chi_zero]
        change basisState ((⟨0, hR⟩ : Fin R), s0) (a', s') = _
        rw [basisState_prod]
        ring
      rw [hb, OrthOp.apply_smul, OrthOp.prepOp_basis _ _ hw]
      ring
    rw [hinner, OrthOp.apply_smul, chi_zero, hS r]
  | succ t ih =>
    intro r s
    rw [mixW_ops_succ, OrthOp.apply_ctrl]
    have hinner : (fun s' => (mixW hR w T s0 A).chi z (t + 1) (r, s')) =
        fun s' => w r * (A r).chi z (t + 1) s' := by
      funext s'
      rw [chi_succ, chi_succ, oracleOp, oracleOp, OrthOp.apply_signPhase,
        OrthOp.apply_signPhase, ih r s']
      change sgn (qbit z ((A r).qry t s')) * _ = _
      ring
    rw [hinner, OrthOp.apply_smul]

/-- The acceptance probability of a weighted superposition is `∑_r w(r)² · p_r`. -/
theorem mixW_acceptProb {R : Nat} (hR : 0 < R) (w : QState (Fin R)) (hw : normSq w = 1)
    (T : Nat) (s0 : S) (A : Fin R → QQueryAlg N S) (hS : ∀ r, (A r).start = s0)
    (hQ : ∀ r, (A r).queries = T) (z : Fin N → Bool) :
    (mixW hR w T s0 A).acceptProb z = ∑ r, w r ^ 2 * (A r).acceptProb z := by
  unfold acceptProb accMass finalState
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := mixW_ops_chi hR w hw T s0 A hS z T r s
  have hq : (mixW hR w T s0 A).queries = T := rfl
  rw [hq, h, ← hQ r]
  change (if (A r).accept s = true then _ else 0) = _
  split_ifs <;> ring

/-! ### Sequential OR composition -/

/-- Run `A` on the first register and then `B` on the second, accepting if either accepts. -/
def orComp {S₁ S₂ : Type*} [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    (A : QQueryAlg N S₁) (B : QQueryAlg N S₂) : QQueryAlg N (S₁ × S₂) where
  queries := A.queries + B.queries
  start := (A.start, B.start)
  ops t := if t < A.queries then OrthOp.onFst (A.ops t)
    else if t = A.queries then (OrthOp.onSnd (B.ops 0)).comp (OrthOp.onFst (A.ops t))
    else OrthOp.onSnd (B.ops (t - A.queries))
  qry t p := if t < A.queries then A.qry t p.1 else B.qry (t - A.queries) p.2
  accept p := A.accept p.1 || B.accept p.2

section OrComp

variable {S₁ S₂ : Type*} [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]

/-- Operators of `orComp` during the first phase. -/
theorem orComp_ops_lt (A : QQueryAlg N S₁) (B : QQueryAlg N S₂) {t : Nat} (h : t < A.queries) :
    (orComp A B).ops t = OrthOp.onFst (A.ops t) := by
  simp [orComp, h]

/-- Operator of `orComp` at the switching time. -/
theorem orComp_ops_eq (A : QQueryAlg N S₁) (B : QQueryAlg N S₂) :
    (orComp A B).ops A.queries = (OrthOp.onSnd (B.ops 0)).comp (OrthOp.onFst (A.ops A.queries)) := by
  simp [orComp]

/-- Operators of `orComp` during the second phase. -/
theorem orComp_ops_gt (A : QQueryAlg N S₁) (B : QQueryAlg N S₂) {t : Nat} (h : A.queries < t) :
    (orComp A B).ops t = OrthOp.onSnd (B.ops (t - A.queries)) := by
  have h1 : ¬ t < A.queries := by omega
  have h2 : t ≠ A.queries := by omega
  simp [orComp, h1, h2]

/-- Query locations of `orComp` during the first phase. -/
theorem orComp_qry_lt (A : QQueryAlg N S₁) (B : QQueryAlg N S₂) {t : Nat} (h : t < A.queries)
    (p : S₁ × S₂) : (orComp A B).qry t p = A.qry t p.1 := by
  simp [orComp, h]

/-- Query locations of `orComp` during the second phase. -/
theorem orComp_qry_ge (A : QQueryAlg N S₁) (B : QQueryAlg N S₂) {t : Nat} (h : ¬ t < A.queries)
    (p : S₁ × S₂) : (orComp A B).qry t p = B.qry (t - A.queries) p.2 := by
  simp [orComp, h]

/-- During the first phase of `orComp`, the state is `χ^A_t ⊗ |start_B⟩`. -/
theorem orComp_chi_fst (A : QQueryAlg N S₁) (B : QQueryAlg N S₂) (z : Fin N → Bool) :
    ∀ t, t ≤ A.queries → ∀ p, (orComp A B).chi z t p = A.chi z t p.1 * basisState B.start p.2 := by
  intro t
  induction t with
  | zero =>
    intro _ p
    rw [chi_zero, chi_zero]
    exact basisState_prod _ _ p
  | succ t ih =>
    intro ht p
    have hlt : t < A.queries := ht
    rw [chi_succ, chi_succ, oracleOp, oracleOp, OrthOp.apply_signPhase, OrthOp.apply_signPhase,
      orComp_qry_lt A B hlt, orComp_ops_lt A B hlt]
    rcases p with ⟨a, b⟩
    rw [OrthOp.apply_onFst]
    have hfun : (fun a' => (orComp A B).chi z t (a', b)) =
        fun a' => basisState B.start b * A.chi z t a' := by
      funext a'
      rw [ih (Nat.le_of_lt hlt)]
      ring
    rw [hfun, OrthOp.apply_smul]
    ring

/-- During the second phase of `orComp`, the post-operator state is `ψ^A_final ⊗ ψ^B_k`. -/
theorem orComp_ops_chi_snd (A : QQueryAlg N S₁) (B : QQueryAlg N S₂) (z : Fin N → Bool) :
    ∀ k, k ≤ B.queries → ∀ p,
      ((orComp A B).ops (A.queries + k)).apply ((orComp A B).chi z (A.queries + k)) p =
        A.finalState z p.1 * (B.ops k).apply (B.chi z k) p.2 := by
  intro k
  induction k with
  | zero =>
    intro _ p
    rcases p with ⟨a, b⟩
    rw [Nat.add_zero, orComp_ops_eq, OrthOp.apply_comp, OrthOp.apply_onSnd]
    have hfun : (fun b' => (OrthOp.onFst (A.ops A.queries)).apply
        ((orComp A B).chi z A.queries) (a, b')) =
        fun b' => A.finalState z a * basisState B.start b' := by
      funext b'
      rw [OrthOp.apply_onFst]
      have hg : (fun a' => (orComp A B).chi z A.queries (a', b')) =
          fun a' => basisState B.start b' * A.chi z A.queries a' := by
        funext a'
        rw [orComp_chi_fst A B z A.queries le_rfl]
        ring
      rw [hg, OrthOp.apply_smul, finalState]
      ring
    rw [hfun, OrthOp.apply_smul, chi_zero]
  | succ k ih =>
    intro hk p
    rcases p with ⟨a, b⟩
    have hgt : A.queries < A.queries + (k + 1) := by omega
    have h3 : A.queries + (k + 1) - A.queries = k + 1 := by omega
    have h4 : ¬ (A.queries + k < A.queries) := by omega
    have h5 : A.queries + k - A.queries = k := by omega
    have hchi : ∀ b', (orComp A B).chi z (A.queries + (k + 1)) (a, b') =
        A.finalState z a * B.chi z (k + 1) b' := by
      intro b'
      rw [show A.queries + (k + 1) = (A.queries + k) + 1 by omega, chi_succ, oracleOp,
        OrthOp.apply_signPhase, ih (by omega) (a, b'), orComp_qry_ge A B h4, h5, chi_succ,
        oracleOp, OrthOp.apply_signPhase]
      ring
    rw [orComp_ops_gt A B hgt, h3, OrthOp.apply_onSnd]
    simp only [hchi]
    rw [OrthOp.apply_smul]

/-- The final state of `orComp A B` is the product of the final states. -/
theorem orComp_finalState (A : QQueryAlg N S₁) (B : QQueryAlg N S₂) (z : Fin N → Bool)
    (p : S₁ × S₂) : (orComp A B).finalState z p = A.finalState z p.1 * B.finalState z p.2 :=
  orComp_ops_chi_snd A B z B.queries le_rfl p

/-- The acceptance probability of `orComp A B` is `1 - (1 - p_A)(1 - p_B)`. -/
theorem orComp_acceptProb (A : QQueryAlg N S₁) (B : QQueryAlg N S₂) (z : Fin N → Bool) :
    (orComp A B).acceptProb z = 1 - (1 - A.acceptProb z) * (1 - B.acceptProb z) := by
  have hA := accMass_add_not A.accept (A.finalState z)
  have hB := accMass_add_not B.accept (B.finalState z)
  rw [normSq_finalState] at hA hB
  have hrA : 1 - A.acceptProb z = accMass (fun s => !A.accept s) (A.finalState z) := by
    unfold acceptProb; linarith
  have hrB : 1 - B.acceptProb z = accMass (fun s => !B.accept s) (B.finalState z) := by
    unfold acceptProb; linarith
  rw [hrA, hrB]
  have htot : normSq ((orComp A B).finalState z) = 1 := normSq_finalState _ z
  have hsplit := accMass_add_not (orComp A B).accept ((orComp A B).finalState z)
  rw [htot] at hsplit
  have hrej : accMass (fun s => !(orComp A B).accept s) ((orComp A B).finalState z) =
      accMass (fun s => !A.accept s) (A.finalState z) *
        accMass (fun s => !B.accept s) (B.finalState z) := by
    unfold accMass
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [orComp_finalState]
    change (if (!(A.accept a || B.accept b)) = true then _ else 0) = _
    cases ha : A.accept a <;> cases hb : B.accept b <;> simp [ha, hb, mul_pow]
  unfold acceptProb
  linarith

/-- `orComp` uses the sum of the query counts. -/
theorem orComp_queries (A : QQueryAlg N S₁) (B : QQueryAlg N S₂) :
    (orComp A B).queries = A.queries + B.queries := rfl

end OrComp

end QQueryAlg

/-! ## Section 3: Two-party quantum communication protocols -/

/-- A two-party quantum communication protocol with Alice register `A`, channel register `C`
(at most `2 ^ msgQubits` basis states) and Bob register `B`. Each round trip: Alice applies
`aliceOp t x` to `A × C` and sends `C`; Bob applies `bobOp t y` to `C × B` and sends `C` back.
At the end Alice applies `finalOp x` and measures `A × C`. -/
structure QCommProtocol (X Y A C B : Type*) [Fintype A] [DecidableEq A] [Fintype C]
    [DecidableEq C] [Fintype B] [DecidableEq B] where
  -- Number of qubits in the channel register.
  msgQubits : Nat
  -- The channel register fits into `msgQubits` qubits.
  card_le : Fintype.card C ≤ 2 ^ msgQubits
  -- Number of round trips (each sends the channel twice).
  roundTrips : Nat
  -- Initial basis state of Alice's register.
  a0 : A
  -- Initial basis state of the channel register.
  c0 : C
  -- Initial basis state of Bob's register.
  b0 : B
  -- Alice's operator in round trip `t` (depends only on Alice's input).
  aliceOp : Nat → X → OrthOp (A × C)
  -- Bob's operator in round trip `t` (depends only on Bob's input).
  bobOp : Nat → Y → OrthOp (C × B)
  -- Alice's final operator.
  finalOp : X → OrthOp (A × C)
  -- Alice's accepting outcomes.
  accept : A × C → Bool

namespace QCommProtocol

variable {X Y A C B : Type*} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
  [Fintype B] [DecidableEq B]

/-- Alice applies `U` to her register and the channel. -/
def aliceStep (U : OrthOp (A × C)) (ψ : QState (A × C × B)) : QState (A × C × B) :=
  fun p => U.apply (fun q => ψ (q.1, q.2, p.2.2)) (p.1, p.2.1)

/-- Bob applies `V` to the channel and his register. -/
def bobStep (V : OrthOp (C × B)) (ψ : QState (A × C × B)) : QState (A × C × B) :=
  fun p => V.apply (fun q => ψ (p.1, q.1, q.2)) (p.2.1, p.2.2)

/-- Alice's local step preserves the squared norm. -/
theorem normSq_aliceStep (U : OrthOp (A × C)) (ψ : QState (A × C × B)) :
    normSq (aliceStep U ψ) = normSq ψ := by
  have h : aliceStep U ψ = (OrthOp.conjEquiv (Equiv.prodAssoc A C B) (OrthOp.onFst U)).apply ψ := by
    funext p
    rw [OrthOp.apply_conjEquiv]
    rcases p with ⟨a, c, b⟩
    simp only [Equiv.prodAssoc_symm_apply]
    rw [OrthOp.apply_onFst]
    rfl
  rw [h, OrthOp.normSq_apply]

/-- Bob's local step preserves the squared norm. -/
theorem normSq_bobStep (V : OrthOp (C × B)) (ψ : QState (A × C × B)) :
    normSq (bobStep V ψ) = normSq ψ := by
  have h : bobStep V ψ = (OrthOp.onSnd V).apply ψ := by
    funext p
    rcases p with ⟨a, c, b⟩
    rw [OrthOp.apply_onSnd]
    rfl
  rw [h, OrthOp.normSq_apply]

/-- Joint state after `t` round trips on inputs `(x, y)`. -/
def state (P : QCommProtocol X Y A C B) (x : X) (y : Y) : Nat → QState (A × C × B)
  | 0 => basisState (P.a0, P.c0, P.b0)
  | t + 1 => bobStep (P.bobOp t y) (aliceStep (P.aliceOp t x) (P.state x y t))

/-- Final joint state on inputs `(x, y)`. -/
def finalState (P : QCommProtocol X Y A C B) (x : X) (y : Y) : QState (A × C × B) :=
  aliceStep (P.finalOp x) (P.state x y P.roundTrips)

/-- Acceptance probability on inputs `(x, y)`. -/
def acceptProb (P : QCommProtocol X Y A C B) (x : X) (y : Y) : ℝ :=
  accMass (fun p => P.accept (p.1, p.2.1)) (P.finalState x y)

/-- Total number of qubits communicated: `2 · roundTrips · msgQubits`. -/
def totalQubits (P : QCommProtocol X Y A C B) : Nat :=
  2 * P.roundTrips * P.msgQubits

/-- Every intermediate joint state is a unit vector. -/
theorem normSq_state (P : QCommProtocol X Y A C B) (x : X) (y : Y) :
    ∀ t, normSq (P.state x y t) = 1
  | 0 => normSq_basisState _
  | t + 1 => by
      simp only [state]
      rw [normSq_bobStep, normSq_aliceStep, normSq_state P x y t]

/-- The final joint state is a unit vector. -/
theorem normSq_finalState (P : QCommProtocol X Y A C B) (x : X) (y : Y) :
    normSq (P.finalState x y) = 1 := by
  rw [finalState, normSq_aliceStep, normSq_state]

/-- Acceptance probabilities lie in `[0, 1]`. -/
theorem acceptProb_mem_Icc (P : QCommProtocol X Y A C B) (x : X) (y : Y) :
    0 ≤ P.acceptProb x y ∧ P.acceptProb x y ≤ 1 := by
  refine ⟨accMass_nonneg _ _, ?_⟩
  have h := accMass_le_normSq (fun p : A × C × B => P.accept (p.1, p.2.1)) (P.finalState x y)
  rwa [normSq_finalState] at h

/-- Two-sided bounded-error computation of `F` with error at most `ε`. -/
def ComputesWithError (P : QCommProtocol X Y A C B) (F : X → Y → Bool) (ε : ℝ) : Prop :=
  ∀ x y, (F x y = true → 1 - ε ≤ P.acceptProb x y) ∧ (F x y = false → P.acceptProb x y ≤ ε)

/-- One-sided-error computation of `F`. -/
def ComputesOneSided (P : QCommProtocol X Y A C B) (F : X → Y → Bool) (ε : ℝ) : Prop :=
  ∀ x y, (F x y = false → P.acceptProb x y = 0) ∧ (F x y = true → 1 - ε ≤ P.acceptProb x y)

/-- Exact computation of a partial function on its promise. -/
def ComputesPartialExact (P : QCommProtocol X Y A C B) (F : X → Y → Option Bool) : Prop :=
  ∀ x y b, F x y = some b → P.acceptProb x y = if b then 1 else 0

/-- One-sided error implies two-sided error. -/
theorem ComputesOneSided.withError {P : QCommProtocol X Y A C B} {F : X → Y → Bool} {ε : ℝ}
    (h : P.ComputesOneSided F ε) (hε : 0 ≤ ε) : P.ComputesWithError F ε := fun x y =>
  ⟨(h x y).2, fun hf => by rw [(h x y).1 hf]; exact hε⟩

/-- Flip Alice's acceptance predicate. -/
def negate (P : QCommProtocol X Y A C B) : QCommProtocol X Y A C B :=
  { P with accept := fun q => !P.accept q }

/-- Negation does not change the evolution. -/
theorem negate_state (P : QCommProtocol X Y A C B) (x : X) (y : Y) :
    ∀ t, P.negate.state x y t = P.state x y t
  | 0 => rfl
  | t + 1 => by
      change bobStep (P.bobOp t y) (aliceStep (P.aliceOp t x) (P.negate.state x y t)) = _
      rw [negate_state P x y t]
      rfl

/-- Negation complements the acceptance probability. -/
theorem negate_acceptProb (P : QCommProtocol X Y A C B) (x : X) (y : Y) :
    P.negate.acceptProb x y = 1 - P.acceptProb x y := by
  have h := accMass_add_not (fun p : A × C × B => P.accept (p.1, p.2.1)) (P.finalState x y)
  rw [normSq_finalState] at h
  have hf : P.negate.finalState x y = P.finalState x y := by
    unfold finalState; rw [negate_state]; rfl
  have : P.negate.acceptProb x y =
      accMass (fun p : A × C × B => !P.accept (p.1, p.2.1)) (P.finalState x y) := by
    unfold acceptProb; rw [hf]; rfl
  unfold acceptProb at *
  linarith

/-- Negation preserves the communication cost. -/
theorem negate_totalQubits (P : QCommProtocol X Y A C B) :
    P.negate.totalQubits = P.totalQubits := rfl

end QCommProtocol

/-! ## Section 4: The BCW query-to-communication compiler -/

/-- Phase factorization behind the BCW compiler: for every Boolean gadget `g`,
`(-1)^{g(u, v)} = (-1)^{g(u, 0)} · (-1)^{(g(u, 0) ⊕ g(u, 1)) ∧ v}`. -/
theorem sgn_gadget_factor (g : Bool → Bool → Bool) (u v : Bool) :
    sgn (g u v) = sgn (g u false) * sgn (xor (g u false) (g u true) && v) := by
  cases v <;> cases h0 : g u false <;> cases h1 : g u true <;> simp [sgn, h0, h1]

section BCW

variable {N : Nat} {S : Type*} [Fintype S] [DecidableEq S]

/-- Channel register of the BCW compiler: a query index and one message bit. -/
abbrev BCWChan (N : Nat) := Fin N × Bool

/-- Alice's message bit for gadget `g` and her input bit `u`: `g(u, 0) ⊕ g(u, 1)`. -/
def gadgetDelta (g : Bool → Bool → Bool) (u : Bool) : Bool :=
  xor (g u false) (g u true)

/-- Alice's channel loading map in round `t`: on a register state carrying query index `i`, swap
the channel index `i₀ ↔ i` and xor `gadgetDelta g (x i)` into the message bit. -/
def bcwLoadFun (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S) (t : Nat)
    (x : Fin N → Bool) (p : S × BCWChan N) : S × BCWChan N :=
  match A.qry t p.1 with
  | some i => (p.1, (Equiv.swap ⟨0, hN⟩ i p.2.1, xor p.2.2 (gadgetDelta g (x i))))
  | none => p

/-- The loading map is an involution. -/
theorem bcwLoadFun_invol (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S) (t : Nat)
    (x : Fin N → Bool) (p : S × BCWChan N) :
    bcwLoadFun hN g A t x (bcwLoadFun hN g A t x p) = p := by
  rcases p with ⟨s, i', a⟩
  unfold bcwLoadFun
  cases h : A.qry t s with
  | none => simp [h]
  | some i => simp [h, Bool.xor_assoc]

/-- The loading map as a permutation of `S × BCWChan N`. -/
def bcwLoadEquiv (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S) (t : Nat)
    (x : Fin N → Bool) : S × BCWChan N ≃ S × BCWChan N where
  toFun := bcwLoadFun hN g A t x
  invFun := bcwLoadFun hN g A t x
  left_inv := bcwLoadFun_invol hN g A t x
  right_inv := bcwLoadFun_invol hN g A t x

/-- The first component is untouched by loading. -/
theorem bcwLoadFun_fst (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S) (t : Nat)
    (x : Fin N → Bool) (p : S × BCWChan N) : (bcwLoadFun hN g A t x p).1 = p.1 := by
  unfold bcwLoadFun
  cases A.qry t p.1 <;> rfl

/-- Alice's local phase bit in round `t`: `g(x_i, 0)` on states carrying query index `i`. -/
def bcwAliceBit (g : Bool → Bool → Bool) (A : QQueryAlg N S) (t : Nat) (x : Fin N → Bool)
    (s : S) : Bool :=
  match A.qry t s with
  | some i => g (x i) false
  | none => false

/-- Alice's loading operator. -/
def bcwLoadOp (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S) (t : Nat)
    (x : Fin N → Bool) : OrthOp (S × BCWChan N) :=
  OrthOp.ofEquiv (bcwLoadEquiv hN g A t x)

/-- Undo the loading of the previous round (nothing before round `0`). -/
def bcwPrevLoad (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S) (x : Fin N → Bool) :
    Nat → OrthOp (S × BCWChan N)
  | 0 => OrthOp.id _
  | t + 1 => bcwLoadOp hN g A t x

/-- The BCW-compiled protocol for a gadget `g` and a query algorithm `A`. -/
def bcwCompile (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S) :
    QCommProtocol (Fin N → Bool) (Fin N → Bool) S (BCWChan N) Unit where
  msgQubits := Nat.clog 2 N + 1
  card_le := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_succ]
    exact Nat.mul_le_mul_right 2 (Nat.le_pow_clog (by norm_num) N)
  roundTrips := A.queries
  a0 := A.start
  c0 := (⟨0, hN⟩, false)
  b0 := ()
  aliceOp t x := (bcwLoadOp hN g A t x).comp ((OrthOp.signPhase fun p => bcwAliceBit g A t x p.1).comp
    ((OrthOp.onFst (A.ops t)).comp (bcwPrevLoad hN g A x t)))
  bobOp _ y := OrthOp.signPhase fun q => q.1.2 && y q.1.1
  finalOp x := (OrthOp.onFst (A.ops A.queries)).comp (bcwPrevLoad hN g A x A.queries)
  accept q := A.accept q.1

/-- Embed a register state with the channel in its reset state `|i₀, 0⟩`. -/
def bcwEmb (hN : 0 < N) (u : QState S) : QState (S × BCWChan N) :=
  fun q => u q.1 * basisState ((⟨0, hN⟩, false) : BCWChan N) q.2

/-- Extend an Alice-side state trivially to Bob's one-point register. -/
def bcwLift (f : QState (S × BCWChan N)) : QState (S × BCWChan N × Unit) :=
  fun p => f (p.1, p.2.1)

/-- Applying the loading operator twice is the identity. -/
theorem bcwLoadOp_invol (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S) (t : Nat)
    (x : Fin N → Bool) (f : QState (S × BCWChan N)) :
    (bcwLoadOp hN g A t x).apply ((bcwLoadOp hN g A t x).apply f) = f := by
  funext p
  simp only [bcwLoadOp, OrthOp.apply_ofEquiv]
  exact congrArg f (bcwLoadFun_invol hN g A t x p)

/-- Applying the previous-round unloading twice is the identity. -/
theorem bcwPrevLoad_invol (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S)
    (x : Fin N → Bool) (t : Nat) (f : QState (S × BCWChan N)) :
    (bcwPrevLoad hN g A x t).apply ((bcwPrevLoad hN g A x t).apply f) = f := by
  cases t with
  | zero => simp [bcwPrevLoad]
  | succ t => exact bcwLoadOp_invol hN g A t x f

/-- A register operator acts on the embedded state through the register only. -/
theorem onFst_bcwEmb (hN : 0 < N) (U : OrthOp S) (u : QState S) :
    (OrthOp.onFst U).apply (bcwEmb hN u) = bcwEmb hN (U.apply u) := by
  funext q
  rcases q with ⟨s, c⟩
  rw [OrthOp.apply_onFst]
  have h : (fun s' => bcwEmb hN u (s', c)) =
      fun s' => basisState ((⟨0, hN⟩, false) : BCWChan N) c * u s' := by
    funext s'; simp only [bcwEmb]; ring
  rw [h, OrthOp.apply_smul]
  simp only [bcwEmb]
  ring

/-- **Clean-uncomputation identity.** Alice's phase, her loading, Bob's phase `(-1)^{a ∧ y_i}`
and Alice's next unloading together act on the embedded state exactly as the oracle for
`z_i = g(x_i, y_i)`, leaving the channel back in its reset state. -/
theorem bcw_round_identity (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S) (t : Nat)
    (x y : Fin N → Bool) (ψ : QState S) :
    (fun q : S × BCWChan N => sgn (q.2.2 && y q.2.1) *
      (bcwLoadOp hN g A t x).apply
        ((OrthOp.signPhase fun p : S × BCWChan N => bcwAliceBit g A t x p.1).apply
          (bcwEmb hN ψ)) q) =
    (bcwLoadOp hN g A t x).apply
      (bcwEmb hN ((oracleOp (fun i => g (x i) (y i)) (A.qry t)).apply ψ)) := by
  funext q
  rcases q with ⟨s, i', a⟩
  simp only [bcwLoadOp, OrthOp.apply_ofEquiv, OrthOp.apply_signPhase, oracleOp, bcwEmb]
  change sgn (a && y i') * (sgn (bcwAliceBit g A t x (bcwLoadFun hN g A t x (s, i', a)).1) *
      (ψ (bcwLoadFun hN g A t x (s, i', a)).1 *
        basisState ((⟨0, hN⟩, false) : BCWChan N) (bcwLoadFun hN g A t x (s, i', a)).2)) =
    sgn (qbit (fun i => g (x i) (y i)) (A.qry t (bcwLoadFun hN g A t x (s, i', a)).1)) *
      ψ (bcwLoadFun hN g A t x (s, i', a)).1 *
        basisState ((⟨0, hN⟩, false) : BCWChan N) (bcwLoadFun hN g A t x (s, i', a)).2
  rw [bcwLoadFun_fst]
  unfold bcwLoadFun bcwAliceBit
  cases h : A.qry t s with
  | none =>
    simp only [h, qbit]
    by_cases hc : ((i', a) : BCWChan N) = (⟨0, hN⟩, false)
    · have ha : a = false := (Prod.mk.inj hc).2
      subst ha
      simp [sgn]
    · simp [basisState, hc]
  | some i =>
    simp only [h, qbit]
    by_cases hc : ((Equiv.swap ⟨0, hN⟩ i i', xor a (gadgetDelta g (x i))) : BCWChan N) =
        (⟨0, hN⟩, false)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hc
      have hi' : i' = i := by
        have := congrArg (Equiv.swap ⟨0, hN⟩ i) h1
        simpa using this
      have ha : a = gadgetDelta g (x i) := by
        cases a <;> cases hd : gadgetDelta g (x i) <;> simp_all
      subst hi'
      subst ha
      rw [hc, sgn_gadget_factor g (x i') (y i')]
      simp only [gadgetDelta]
      ring
    · simp [basisState, hc]

/-- Invariant of the compiled protocol: at the start of round trip `t` the joint state is the
algorithm's state `χ_t` with the channel reset and the previous loading still applied. -/
theorem bcwCompile_state (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S)
    (x y : Fin N → Bool) : ∀ t, (bcwCompile hN g A).state x y t =
      bcwLift ((bcwPrevLoad hN g A x t).apply (bcwEmb hN (A.chi (fun i => g (x i) (y i)) t))) := by
  intro t
  induction t with
  | zero =>
    funext p
    rcases p with ⟨s, c, u⟩
    simp only [QCommProtocol.state, bcwCompile, bcwLift, bcwPrevLoad, OrthOp.apply_id, bcwEmb,
      QQueryAlg.chi, basisState_prod]
    simp [basisState]
  | succ t ih =>
    simp only [QCommProtocol.state]
    rw [ih]
    funext p
    rcases p with ⟨s, c, u⟩
    simp only [QCommProtocol.bobStep, QCommProtocol.aliceStep, bcwCompile,
      OrthOp.apply_signPhase]
    change sgn (c.2 && y c.1) *
        ((bcwLoadOp hN g A t x).comp ((OrthOp.signPhase fun p => bcwAliceBit g A t x p.1).comp
          ((OrthOp.onFst (A.ops t)).comp (bcwPrevLoad hN g A x t)))).apply
          ((bcwPrevLoad hN g A x t).apply (bcwEmb hN (A.chi (fun i => g (x i) (y i)) t))) (s, c) =
      (bcwLoadOp hN g A t x).apply
        (bcwEmb hN (A.chi (fun i => g (x i) (y i)) (t + 1))) (s, c)
    simp only [OrthOp.apply_comp]
    rw [bcwPrevLoad_invol, onFst_bcwEmb]
    have h := congrFun (bcw_round_identity hN g A t x y
      ((A.ops t).apply (A.chi (fun i => g (x i) (y i)) t))) (s, c)
    simpa only [QQueryAlg.chi] using h

/-- The final joint state of the compiled protocol embeds the algorithm's final state. -/
theorem bcwCompile_finalState (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S)
    (x y : Fin N → Bool) : (bcwCompile hN g A).finalState x y =
      bcwLift (bcwEmb hN (A.finalState (fun i => g (x i) (y i)))) := by
  unfold QCommProtocol.finalState
  rw [bcwCompile_state]
  funext p
  rcases p with ⟨s, c, u⟩
  simp only [QCommProtocol.aliceStep, bcwCompile, bcwLift, OrthOp.apply_comp]
  change ((OrthOp.onFst (A.ops A.queries)).apply ((bcwPrevLoad hN g A x A.queries).apply
      ((bcwPrevLoad hN g A x A.queries).apply
        (bcwEmb hN (A.chi (fun i => g (x i) (y i)) A.queries))))) (s, c) = _
  rw [bcwPrevLoad_invol, onFst_bcwEmb]
  rfl

/-- **BCW simulation theorem.** For every gadget `g : Bool → Bool → Bool` (including `AND`, `OR`,
`XOR` and `EQ`) and every `T`-query algorithm `A` on `N ≥ 1` input bits, the compiled protocol
uses `T` round trips (`2T` messages), communicates `2T · (⌈log₂ N⌉ + 1)` qubits, and accepts
`(x, y)` with exactly the probability that `A` accepts `z = (g(x_i, y_i))_i`. -/
theorem bcw_query_to_comm_simulation (hN : 0 < N) (g : Bool → Bool → Bool)
    (A : QQueryAlg N S) :
    (bcwCompile hN g A).roundTrips = A.queries ∧
    (bcwCompile hN g A).totalQubits = 2 * A.queries * (Nat.clog 2 N + 1) ∧
    ∀ x y, (bcwCompile hN g A).acceptProb x y = A.acceptProb (fun i => g (x i) (y i)) := by
  refine ⟨rfl, rfl, fun x y => ?_⟩
  unfold QCommProtocol.acceptProb QQueryAlg.acceptProb accMass
  rw [bcwCompile_finalState, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  change (∑ q : BCWChan N × Unit, if A.accept s then
      (A.finalState (fun i => g (x i) (y i)) s *
        basisState ((⟨0, hN⟩, false) : BCWChan N) q.1) ^ 2 else 0) =
    if A.accept s then A.finalState (fun i => g (x i) (y i)) s ^ 2 else 0
  split_ifs with h
  · have h1 : ∑ q : BCWChan N × Unit,
        basisState ((⟨0, hN⟩, false) : BCWChan N) q.1 ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp [basisState]
    simp_rw [mul_pow]
    rw [← Finset.mul_sum, h1, mul_one]
  · simp

/-- Bounded-error transfer through the BCW compiler. -/
theorem bcw_preserves_error (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S)
    {f : (Fin N → Bool) → Bool} {ε : ℝ} (hA : A.ComputesWithError f ε) :
    (bcwCompile hN g A).ComputesWithError (fun x y => f fun i => g (x i) (y i)) ε := by
  intro x y
  rw [(bcw_query_to_comm_simulation hN g A).2.2 x y]
  exact hA _

/-- One-sided-error transfer through the BCW compiler. -/
theorem bcw_preserves_oneSided (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S)
    {f : (Fin N → Bool) → Bool} {ε : ℝ} (hA : A.ComputesOneSided f ε) :
    (bcwCompile hN g A).ComputesOneSided (fun x y => f fun i => g (x i) (y i)) ε := by
  intro x y
  rw [(bcw_query_to_comm_simulation hN g A).2.2 x y]
  exact hA _

/-- Exactness transfer through the BCW compiler for partial functions. -/
theorem bcw_preserves_partialExact (hN : 0 < N) (g : Bool → Bool → Bool) (A : QQueryAlg N S)
    {f : (Fin N → Bool) → Option Bool} (hA : A.ComputesPartialExact f) :
    (bcwCompile hN g A).ComputesPartialExact (fun x y => f fun i => g (x i) (y i)) := by
  intro x y b hb
  rw [(bcw_query_to_comm_simulation hN g A).2.2 x y]
  exact hA _ b hb

/-- BCW simulation for the `AND` gadget (used for disjointness and inner product). -/
theorem bcw_sim_and (hN : 0 < N) (A : QQueryAlg N S) (x y : Fin N → Bool) :
    (bcwCompile hN (· && ·) A).acceptProb x y = A.acceptProb (fun i => x i && y i) :=
  (bcw_query_to_comm_simulation hN _ A).2.2 x y

/-- BCW simulation for the `OR` gadget. -/
theorem bcw_sim_or (hN : 0 < N) (A : QQueryAlg N S) (x y : Fin N → Bool) :
    (bcwCompile hN (· || ·) A).acceptProb x y = A.acceptProb (fun i => x i || y i) :=
  (bcw_query_to_comm_simulation hN _ A).2.2 x y

/-- BCW simulation for the `XOR` gadget. -/
theorem bcw_sim_xor (hN : 0 < N) (A : QQueryAlg N S) (x y : Fin N → Bool) :
    (bcwCompile hN xor A).acceptProb x y = A.acceptProb (fun i => xor (x i) (y i)) :=
  (bcw_query_to_comm_simulation hN _ A).2.2 x y

/-- BCW simulation for the `EQ` gadget. -/
theorem bcw_sim_eq (hN : 0 < N) (A : QQueryAlg N S) (x y : Fin N → Bool) :
    (bcwCompile hN (· == ·) A).acceptProb x y = A.acceptProb (fun i => x i == y i) :=
  (bcw_query_to_comm_simulation hN _ A).2.2 x y

end BCW

end PNP.BCW98QuantumQueryToCommSimCore
