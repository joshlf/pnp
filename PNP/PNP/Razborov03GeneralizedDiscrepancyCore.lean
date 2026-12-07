/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entangled Quantum Protocols & Razborov's Generalized Discrepancy Method

This module develops the quantum-protocol half of Alexander A. Razborov, *"Quantum communication
complexity of symmetric predicates"*, *Izvestiya: Mathematics* 67(1):145–159 (2003),
`doi:10.1070/im2003v067n01abeh000422` (arXiv:quant-ph/0204025): a concrete model of interactive
qubit protocols **with arbitrary prior entanglement**, the Kremer–Yao–Razborov decomposition of
their final states, and Razborov's generalized discrepancy ("matrix") method for `Q^*_ε`.

## Contents

1. **Vectors & contractions (Sections 1–3).** Hermitian products, Cauchy–Schwarz
   `norm_herm_le`, contractions `IsContr` (closed under products and conjugate transposes,
   containing all unitaries `isContr_of_unitary`), bipartite local actions `actA`/`actB` with
   their adjoint identities, and blocks of contractions `isContr_blockL`/`isContr_blockR`.
2. **Protocol model (Section 4).** `EntangledProtocol X Y ιA ιB`: an arbitrary shared bipartite
   initial state over registers of arbitrary finite dimension, followed by rounds `QStep` in which
   the holder of the single message qubit applies an input-dependent local contraction (e.g. a
   unitary) and transmits the qubit; cost is the number of transmitted qubits. Includes local
   reindexing `comap`, `Q^*_ε(F) ≤ c` as `HasEntangledQCommLe`, and the physical sanity check
   `EntangledProtocol.acceptProb_le_one`.
3. **Kremer–Yao–Razborov decomposition (Section 5).** `kyDecomp_finalState`: the final state of
   a `c`-qubit protocol is a sum of at most `2^c` product terms `(L x k ⊗ R y k) ψ` of local
   contractions depending only on Alice's (resp. Bob's) input.
4. **Factorization (Section 6).** `acceptProb_factorization`: acceptance probabilities are real
   inner products `P(x, y) = ⟨U x, V y⟩` with `‖U x‖², ‖V y‖² ≤ 4^c`.
5. **Matrix method (Sections 7–8).** For any witness `W` with spectral bound `‖W‖_op ≤ B`
   (`HasBilinearBound`): `abs_corr_acceptProb_le` gives `|⟨W, P⟩| ≤ B √|X| √|Y| 4^c`, and
   `razborov_matrix_method_lb` gives `⟨W, ±F⟩ - 2 ε ‖W‖₁ ≤ B √|X| √|Y| (1 + 2 · 4^c)`.

## Scope Notes

- Local operations are allowed to be arbitrary contractions, which strictly contains the unitary
  model, so all lower bounds apply verbatim to unitary protocols; rounds may be scheduled in any
  order (consecutive rounds by one party are each charged one qubit).
- The bound is stated through a factorization norm (`4^c` rather than Razborov's sharper
  constants); this affects only constant factors in the exponent.
-/

set_option autoImplicit false

noncomputable section

namespace PNP.Razborov03GeneralizedDiscrepancyCore

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Finite Complex Vectors, Hermitian Products, & Contractions -/

section Vectors

variable {ι : Type} [Fintype ι]

/-- Squared Euclidean norm `‖v‖² = ∑ᵢ |vᵢ|²` of a finite complex vector. -/
def sqNorm (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- Hermitian inner product `⟨v, w⟩ = ∑ᵢ conj(vᵢ) wᵢ` (conjugate-linear in the first slot). -/
def herm (v w : ι → ℂ) : ℂ := ∑ i, conj (v i) * w i

/-- The squared norm is nonnegative. -/
theorem sqNorm_nonneg (v : ι → ℂ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The Hermitian square of a vector is its squared norm (as a complex number). -/
theorem herm_self (v : ι → ℂ) : herm v v = (sqNorm v : ℂ) := by
  unfold herm sqNorm
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  exact RCLike.conj_mul (v i)

/-- **Cauchy–Schwarz** for the Hermitian product: `‖⟨v, w⟩‖ ≤ ‖v‖ · ‖w‖`. -/
theorem norm_herm_le (v w : ι → ℂ) :
    ‖herm v w‖ ≤ Real.sqrt (sqNorm v) * Real.sqrt (sqNorm w) := by
  unfold herm sqNorm
  calc ‖∑ i, conj (v i) * w i‖ ≤ ∑ i, ‖conj (v i) * w i‖ := norm_sum_le _ _
    _ = ∑ i, ‖v i‖ * ‖w i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_conj]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- Adjoint identity `⟨M v, w⟩ = ⟨v, Mᴴ w⟩`. -/
theorem herm_mulVec_left (M : Matrix ι ι ℂ) (v w : ι → ℂ) :
    herm (M *ᵥ v) w = herm v (Mᴴ *ᵥ w) := by
  unfold herm
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.star_def]
  ring

/-- A matrix is a *contraction* when it never increases the Euclidean norm. -/
def IsContr (M : Matrix ι ι ℂ) : Prop := ∀ v : ι → ℂ, sqNorm (M *ᵥ v) ≤ sqNorm v

/-- The identity matrix is a contraction. -/
theorem isContr_one [DecidableEq ι] : IsContr (1 : Matrix ι ι ℂ) := fun v => by
  rw [Matrix.one_mulVec]

/-- The zero matrix is a contraction. -/
theorem isContr_zero : IsContr (0 : Matrix ι ι ℂ) := fun v => by
  rw [Matrix.zero_mulVec]
  unfold sqNorm
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero]
  exact sqNorm_nonneg v

/-- Products of contractions are contractions. -/
theorem IsContr.mul {M N : Matrix ι ι ℂ} (hM : IsContr M) (hN : IsContr N) :
    IsContr (M * N) := fun v => by
  rw [← Matrix.mulVec_mulVec]
  exact (hM _).trans (hN v)

/-- The conjugate transpose of a contraction is a contraction. -/
theorem IsContr.conjTranspose {M : Matrix ι ι ℂ} (hM : IsContr M) : IsContr Mᴴ := fun v => by
  set u := Mᴴ *ᵥ v with hu
  have h1 : (sqNorm u : ℂ) = herm (M *ᵥ u) v := by
    rw [herm_mulVec_left, ← hu, herm_self]
  have h3 : sqNorm u = ‖herm (M *ᵥ u) v‖ := by
    rw [← h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqNorm_nonneg u)]
  have h2 : sqNorm u ≤ Real.sqrt (sqNorm u) * Real.sqrt (sqNorm v) := by
    calc sqNorm u = ‖herm (M *ᵥ u) v‖ := h3
      _ ≤ Real.sqrt (sqNorm (M *ᵥ u)) * Real.sqrt (sqNorm v) := norm_herm_le _ _
      _ ≤ Real.sqrt (sqNorm u) * Real.sqrt (sqNorm v) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM u)) (Real.sqrt_nonneg _)
  have hsu := Real.sq_sqrt (sqNorm_nonneg u)
  have hsv := Real.sq_sqrt (sqNorm_nonneg v)
  have hle : Real.sqrt (sqNorm u) ≤ Real.sqrt (sqNorm v) := by
    rcases (Real.sqrt_nonneg (sqNorm u)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact Real.sqrt_nonneg _
    · nlinarith [Real.sqrt_nonneg (sqNorm v)]
  nlinarith [Real.sqrt_nonneg (sqNorm u), Real.sqrt_nonneg (sqNorm v)]

/-- Unitary matrices preserve the Euclidean norm. -/
theorem sqNorm_unitary_mulVec [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (v : ι → ℂ) : sqNorm (U *ᵥ v) = sqNorm v := by
  have h : (sqNorm (U *ᵥ v) : ℂ) = (sqNorm v : ℂ) := by
    rw [← herm_self, ← herm_self, herm_mulVec_left, Matrix.mulVec_mulVec]
    rw [Matrix.mem_unitaryGroup_iff'] at hU
    rw [show Uᴴ * U = 1 from hU, Matrix.one_mulVec]
  exact_mod_cast h

/-- Every unitary matrix (in particular every local unitary of a quantum protocol) is a
contraction. -/
theorem isContr_of_unitary [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    IsContr U := fun v => (sqNorm_unitary_mulVec hU v).le

end Vectors

/-! ## Section 2: Bipartite Vectors & Local Operators `G ⊗ I`, `I ⊗ H` -/

section Bipartite

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB]

/-- Squared norm of a bipartite vector `ψ ∈ ℂ^{ιA} ⊗ ℂ^{ιB}` (stored as `ιA → ιB → ℂ`). -/
def sqNorm2 (ψ : ιA → ιB → ℂ) : ℝ := ∑ a, ∑ b, ‖ψ a b‖ ^ 2

/-- Hermitian product of bipartite vectors. -/
def herm2 (φ ψ : ιA → ιB → ℂ) : ℂ := ∑ a, ∑ b, conj (φ a b) * ψ a b

/-- Alice's local action `(G ⊗ I) ψ`. -/
def actA (G : Matrix ιA ιA ℂ) (ψ : ιA → ιB → ℂ) : ιA → ιB → ℂ :=
  fun a b => ∑ a', G a a' * ψ a' b

/-- Bob's local action `(I ⊗ H) ψ`. -/
def actB (H : Matrix ιB ιB ℂ) (ψ : ιA → ιB → ℂ) : ιA → ιB → ℂ :=
  fun a b => ∑ b', H b b' * ψ a b'

/-- The bipartite squared norm is nonnegative. -/
theorem sqNorm2_nonneg (ψ : ιA → ιB → ℂ) : 0 ≤ sqNorm2 ψ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

omit [Fintype ιB] in
/-- Alice's identity action is trivial. -/
theorem actA_one [DecidableEq ιA] (ψ : ιA → ιB → ℂ) : actA (1 : Matrix ιA ιA ℂ) ψ = ψ := by
  funext a b
  simp [actA, Matrix.one_apply]

omit [Fintype ιA] in
/-- Bob's identity action is trivial. -/
theorem actB_one [DecidableEq ιB] (ψ : ιA → ιB → ℂ) : actB (1 : Matrix ιB ιB ℂ) ψ = ψ := by
  funext a b
  simp [actB, Matrix.one_apply]

omit [Fintype ιB] in
/-- Alice's actions compose: `(G ⊗ I)(G' ⊗ I) = (G G' ⊗ I)`. -/
theorem actA_mul (G G' : Matrix ιA ιA ℂ) (ψ : ιA → ιB → ℂ) :
    actA (G * G') ψ = actA G (actA G' ψ) := by
  funext a b
  simp only [actA, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Fintype ιA] in
/-- Bob's actions compose: `(I ⊗ H)(I ⊗ H') = (I ⊗ H H')`. -/
theorem actB_mul (H H' : Matrix ιB ιB ℂ) (ψ : ιA → ιB → ℂ) :
    actB (H * H') ψ = actB H (actB H' ψ) := by
  funext a b
  simp only [actB, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Local actions of different parties commute: `(G ⊗ I)(I ⊗ H) = (I ⊗ H)(G ⊗ I)`. -/
theorem actA_actB_comm (G : Matrix ιA ιA ℂ) (H : Matrix ιB ιB ℂ) (ψ : ιA → ιB → ℂ) :
    actA G (actB H ψ) = actB H (actA G ψ) := by
  funext a b
  simp only [actA, actB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Column decomposition `⟨φ, ψ⟩ = ∑_b ⟨φ(·, b), ψ(·, b)⟩` of the bipartite product. -/
theorem herm2_eq_sum_cols (φ ψ : ιA → ιB → ℂ) :
    herm2 φ ψ = ∑ b, herm (fun a => φ a b) (fun a => ψ a b) := by
  unfold herm2 herm
  exact Finset.sum_comm

/-- Row decomposition `⟨φ, ψ⟩ = ∑_a ⟨φ(a, ·), ψ(a, ·)⟩` of the bipartite product. -/
theorem herm2_eq_sum_rows (φ ψ : ιA → ιB → ℂ) :
    herm2 φ ψ = ∑ a, herm (φ a) (ψ a) := rfl

/-- Adjoint identity for Alice: `⟨(G ⊗ I) φ, ψ⟩ = ⟨φ, (Gᴴ ⊗ I) ψ⟩`. -/
theorem herm2_actA_left (G : Matrix ιA ιA ℂ) (φ ψ : ιA → ιB → ℂ) :
    herm2 (actA G φ) ψ = herm2 φ (actA Gᴴ ψ) := by
  rw [herm2_eq_sum_cols, herm2_eq_sum_cols]
  exact Finset.sum_congr rfl fun b _ => herm_mulVec_left G (fun a => φ a b) (fun a => ψ a b)

/-- Adjoint identity for Bob: `⟨(I ⊗ H) φ, ψ⟩ = ⟨φ, (I ⊗ Hᴴ) ψ⟩`. -/
theorem herm2_actB_left (H : Matrix ιB ιB ℂ) (φ ψ : ιA → ιB → ℂ) :
    herm2 (actB H φ) ψ = herm2 φ (actB Hᴴ ψ) := by
  rw [herm2_eq_sum_rows, herm2_eq_sum_rows]
  exact Finset.sum_congr rfl fun a _ => herm_mulVec_left H (φ a) (ψ a)

/-- Alice's contractions act contractively on bipartite vectors: `‖(G ⊗ I) ψ‖ ≤ ‖ψ‖`. -/
theorem sqNorm2_actA_le {G : Matrix ιA ιA ℂ} (hG : IsContr G) (ψ : ιA → ιB → ℂ) :
    sqNorm2 (actA G ψ) ≤ sqNorm2 ψ := by
  unfold sqNorm2
  calc ∑ a, ∑ b, ‖actA G ψ a b‖ ^ 2 = ∑ b, ∑ a, ‖actA G ψ a b‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ b, ∑ a, ‖ψ a b‖ ^ 2 := Finset.sum_le_sum fun b _ => hG (fun a => ψ a b)
    _ = ∑ a, ∑ b, ‖ψ a b‖ ^ 2 := Finset.sum_comm

/-- Bob's contractions act contractively on bipartite vectors: `‖(I ⊗ H) ψ‖ ≤ ‖ψ‖`. -/
theorem sqNorm2_actB_le {H : Matrix ιB ιB ℂ} (hH : IsContr H) (ψ : ιA → ιB → ℂ) :
    sqNorm2 (actB H ψ) ≤ sqNorm2 ψ := by
  unfold sqNorm2
  refine Finset.sum_le_sum fun a _ => ?_
  exact hH (fun b => ψ a b)

end Bipartite

/-! ## Section 3: Blocks of Contractions on `ι × Fin 2` and `Fin 2 × ι` -/

section Blocks

variable {ι : Type} [Fintype ι]

/-- Alice-side block `(a, a') ↦ M (a, c) (a', d)` of an operator on `ι × Fin 2`. -/
def blockL (M : Matrix (ι × Fin 2) (ι × Fin 2) ℂ) (c d : Fin 2) : Matrix ι ι ℂ :=
  fun a a' => M (a, c) (a', d)

/-- Bob-side block `(b, b') ↦ M (c, b) (d, b')` of an operator on `Fin 2 × ι`. -/
def blockR (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) (c d : Fin 2) : Matrix ι ι ℂ :=
  fun b b' => M (c, b) (d, b')

/-- Every block of a contraction on `ι × Fin 2` is a contraction. -/
theorem isContr_blockL {M : Matrix (ι × Fin 2) (ι × Fin 2) ℂ} (hM : IsContr M) (c d : Fin 2) :
    IsContr (blockL M c d) := fun v => by
  let w : ι × Fin 2 → ℂ := fun p => if p.2 = d then v p.1 else 0
  have hw : sqNorm w = sqNorm v := by
    unfold sqNorm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single d]
    · simp [w]
    · intro e _ he; simp [w, he]
    · simp
  have hMw : ∀ a, (blockL M c d *ᵥ v) a = (M *ᵥ w) (a, c) := by
    intro a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockL, w]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single d]
    · simp
    · intro e _ he; simp [he]
    · simp
  calc sqNorm (blockL M c d *ᵥ v) = ∑ a, ‖(M *ᵥ w) (a, c)‖ ^ 2 := by
        unfold sqNorm; exact Finset.sum_congr rfl fun a _ => by rw [hMw]
    _ ≤ ∑ a, ∑ e, ‖(M *ᵥ w) (a, e)‖ ^ 2 :=
        Finset.sum_le_sum fun a _ =>
          Finset.single_le_sum (f := fun e => ‖(M *ᵥ w) (a, e)‖ ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ c)
    _ = sqNorm (M *ᵥ w) := by unfold sqNorm; rw [Fintype.sum_prod_type]
    _ ≤ sqNorm w := hM w
    _ = sqNorm v := hw

/-- Every block of a contraction on `Fin 2 × ι` is a contraction. -/
theorem isContr_blockR {M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ} (hM : IsContr M) (c d : Fin 2) :
    IsContr (blockR M c d) := fun v => by
  let w : Fin 2 × ι → ℂ := fun p => if p.1 = d then v p.2 else 0
  have hw : sqNorm w = sqNorm v := by
    unfold sqNorm
    rw [Fintype.sum_prod_type, Finset.sum_eq_single d]
    · simp [w]
    · intro e _ he; simp [w, he]
    · simp
  have hMw : ∀ b, (blockR M c d *ᵥ v) b = (M *ᵥ w) (c, b) := by
    intro b
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockR, w]
    rw [Finset.sum_eq_single d]
    · simp
    · intro e _ he; simp [he]
    · simp
  calc sqNorm (blockR M c d *ᵥ v) = ∑ b, ‖(M *ᵥ w) (c, b)‖ ^ 2 := by
        unfold sqNorm; exact Finset.sum_congr rfl fun b _ => by rw [hMw]
    _ ≤ ∑ e, ∑ b, ‖(M *ᵥ w) (e, b)‖ ^ 2 :=
        Finset.single_le_sum (f := fun e => ∑ b, ‖(M *ᵥ w) (e, b)‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ c)
    _ = sqNorm (M *ᵥ w) := by unfold sqNorm; rw [Fintype.sum_prod_type]
    _ ≤ sqNorm w := hM w
    _ = sqNorm v := hw

end Blocks

/-! ## Section 4: Interactive Qubit Protocols With Arbitrary Prior Entanglement -/

/-- Joint pure state of a protocol: amplitudes indexed by Alice's private register `ιA`, the
single message qubit `Fin 2`, and Bob's private register `ιB`. -/
abbrev QState (ιA ιB : Type) : Type := ιA → Fin 2 → ιB → ℂ

/-- One round of a qubit protocol: the current holder of the message qubit applies an
input-dependent operator to its private register together with the message qubit, and then
sends the message qubit to the other party. -/
inductive QStep (X Y ιA ιB : Type) : Type where
  -- Alice applies `op x` to `ιA × (message qubit)` and transmits the qubit.
  | alice (op : X → Matrix (ιA × Fin 2) (ιA × Fin 2) ℂ)
  -- Bob applies `op y` to `(message qubit) × ιB` and transmits the qubit.
  | bob (op : Y → Matrix (Fin 2 × ιB) (Fin 2 × ιB) ℂ)

namespace QStep

variable {X Y ιA ιB : Type} [Fintype ιA] [Fintype ιB]

/-- A step is *admissible* when every one of its local operators is a contraction (this
includes all local unitaries, by `isContr_of_unitary`). -/
def Valid : QStep X Y ιA ιB → Prop
  | alice op => ∀ x, IsContr (op x)
  | bob op => ∀ y, IsContr (op y)

/-- Action of one round on the joint state, for inputs `x` (Alice) and `y` (Bob). -/
def apply (x : X) (y : Y) : QStep X Y ιA ιB → QState ιA ιB → QState ιA ιB
  | alice op, Φ => fun a c b => ∑ a', ∑ c', op x (a, c) (a', c') * Φ a' c' b
  | bob op, Φ => fun a c b => ∑ c', ∑ b', op y (c, b) (c', b') * Φ a c' b'

/-- Reindex the inputs of a step along local maps `α : X' → X` and `β : Y' → Y`. -/
def comap {X' Y' : Type} (α : X' → X) (β : Y' → Y) : QStep X Y ιA ιB → QStep X' Y' ιA ιB
  | alice op => alice (fun x' => op (α x'))
  | bob op => bob (fun y' => op (β y'))

/-- Reindexing preserves admissibility. -/
theorem valid_comap {X' Y' : Type} (α : X' → X) (β : Y' → Y) (s : QStep X Y ιA ιB)
    (h : s.Valid) : (s.comap α β).Valid := by
  cases s with
  | alice op => exact fun x' => h (α x')
  | bob op => exact fun y' => h (β y')

/-- Reindexing commutes with execution. -/
theorem apply_comap {X' Y' : Type} (α : X' → X) (β : Y' → Y) (s : QStep X Y ιA ιB)
    (x' : X') (y' : Y') (Φ : QState ιA ιB) :
    (s.comap α β).apply x' y' Φ = s.apply (α x') (β y') Φ := by
  cases s <;> rfl

end QStep

/-- A `c`-qubit quantum communication protocol **with arbitrary prior entanglement**: an
arbitrary (sub)normalized bipartite initial state `init ∈ ℂ^{ιA} ⊗ ℂ^{ιB}` shared between the
players (the message qubit starts in `|0⟩`), followed by `steps.length` rounds, each consisting
of an arbitrary local contraction (e.g. unitary) by the holder of the message qubit and a
one-qubit transmission. The output is the measurement of the message qubit after the last
round. -/
structure EntangledProtocol (X Y ιA ιB : Type) [Fintype ιA] [Fintype ιB] where
  -- Arbitrary shared initial bipartite state (prior entanglement).
  init : ιA → ιB → ℂ
  -- The initial state is (sub)normalized.
  init_norm : sqNorm2 init ≤ 1
  -- The sequence of rounds.
  steps : List (QStep X Y ιA ιB)
  -- Every round uses only local contractions.
  steps_valid : ∀ s ∈ steps, s.Valid

namespace EntangledProtocol

variable {X Y ιA ιB : Type} [Fintype ιA] [Fintype ιB]

/-- Initial joint state `init ⊗ |0⟩`. -/
def initState (ψ : ιA → ιB → ℂ) : QState ιA ιB := fun a c b => if c = 0 then ψ a b else 0

/-- Execute a list of rounds from a given joint state. -/
def runSteps (x : X) (y : Y) (l : List (QStep X Y ιA ιB)) (Φ : QState ιA ιB) : QState ιA ιB :=
  l.foldl (fun Ψ s => s.apply x y Ψ) Φ

/-- Final joint state on inputs `x`, `y`. -/
def finalState (P : EntangledProtocol X Y ιA ιB) (x : X) (y : Y) : QState ιA ιB :=
  runSteps x y P.steps (initState P.init)

/-- Acceptance probability: the probability that the message qubit is measured as `1`. -/
def acceptProb (P : EntangledProtocol X Y ιA ιB) (x : X) (y : Y) : ℝ :=
  ∑ a, ∑ b, ‖P.finalState x y a 1 b‖ ^ 2

/-- Communication cost: the number of transmitted qubits. -/
def cost (P : EntangledProtocol X Y ιA ιB) : ℕ := P.steps.length

/-- `0/1` indicator of a Boolean. -/
def boolInd (b : Bool) : ℝ := if b then 1 else 0

/-- `P` computes `F` with (two-sided) error at most `ε`. -/
def Computes (P : EntangledProtocol X Y ιA ιB) (F : X → Y → Bool) (ε : ℝ) : Prop :=
  ∀ x y, |P.acceptProb x y - boolInd (F x y)| ≤ ε

/-- Acceptance probabilities are nonnegative. -/
theorem acceptProb_nonneg (P : EntangledProtocol X Y ιA ιB) (x : X) (y : Y) :
    0 ≤ P.acceptProb x y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- Reindex a protocol's inputs along local maps: the resulting protocol has the same cost. -/
def comap {X' Y' : Type} (P : EntangledProtocol X Y ιA ιB) (α : X' → X) (β : Y' → Y) :
    EntangledProtocol X' Y' ιA ιB where
  init := P.init
  init_norm := P.init_norm
  steps := P.steps.map (QStep.comap α β)
  steps_valid := by
    intro s hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    exact QStep.valid_comap α β s₀ (P.steps_valid s₀ hs₀)

/-- Reindexing preserves cost. -/
theorem cost_comap {X' Y' : Type} (P : EntangledProtocol X Y ιA ιB) (α : X' → X)
    (β : Y' → Y) : (P.comap α β).cost = P.cost := by
  simp [cost, comap]

/-- Running reindexed rounds equals running the original rounds on reindexed inputs. -/
theorem runSteps_comap {X' Y' : Type} (α : X' → X) (β : Y' → Y) (x' : X') (y' : Y') :
    ∀ (l : List (QStep X Y ιA ιB)) (Φ : QState ιA ιB),
      runSteps x' y' (l.map (QStep.comap α β)) Φ = runSteps (α x') (β y') l Φ
  | [], _ => rfl
  | s :: l, Φ => by
      simp only [runSteps, List.map_cons, List.foldl_cons] at *
      rw [QStep.apply_comap]
      exact runSteps_comap α β x' y' l _

/-- Reindexing preserves acceptance probabilities. -/
theorem acceptProb_comap {X' Y' : Type} (P : EntangledProtocol X Y ιA ιB) (α : X' → X)
    (β : Y' → Y) (x' : X') (y' : Y') :
    (P.comap α β).acceptProb x' y' = P.acceptProb (α x') (β y') := by
  simp only [acceptProb, finalState]
  rw [show (P.comap α β).steps = P.steps.map (QStep.comap α β) from rfl,
    show (P.comap α β).init = P.init from rfl, runSteps_comap]

/-- A protocol for `F` yields a protocol of the same cost for any locally reindexed `F`. -/
theorem computes_comap {X' Y' : Type} (P : EntangledProtocol X Y ιA ιB) {F : X → Y → Bool}
    {ε : ℝ} (hP : P.Computes F ε) (α : X' → X) (β : Y' → Y) :
    (P.comap α β).Computes (fun x' y' => F (α x') (β y')) ε := fun x' y' => by
  rw [acceptProb_comap]
  exact hP (α x') (β y')

end EntangledProtocol

/-- `Q^*_ε(F) ≤ c`: some entangled qubit protocol (with finite private registers of arbitrary
dimension) computes `F` with error at most `ε` using at most `c` qubits of communication. -/
def HasEntangledQCommLe {X Y : Type} (F : X → Y → Bool) (ε : ℝ) (c : ℕ) : Prop :=
  ∃ (ιA ιB : Type) (_ : Fintype ιA) (_ : Fintype ιB) (_ : DecidableEq ιA) (_ : DecidableEq ιB)
    (P : EntangledProtocol X Y ιA ιB), P.cost ≤ c ∧ P.Computes F ε

/-- Local reindexing of inputs preserves `Q^*_ε(F) ≤ c`. -/
theorem hasEntangledQCommLe_comap {X Y X' Y' : Type} {F : X → Y → Bool} {ε : ℝ} {c : ℕ}
    (h : HasEntangledQCommLe F ε c) (α : X' → X) (β : Y' → Y) :
    HasEntangledQCommLe (fun x' y' => F (α x') (β y')) ε c := by
  obtain ⟨ιA, ιB, i1, i2, i3, i4, P, hc, hP⟩ := h
  exact ⟨ιA, ιB, i1, i2, i3, i4, P.comap α β, (P.cost_comap α β).trans_le hc,
    P.computes_comap hP α β⟩

/-- Monotonicity of `Q^*_ε(F) ≤ c` in the error and the cost. -/
theorem HasEntangledQCommLe.mono {X Y : Type} {F : X → Y → Bool} {ε ε' : ℝ} {c c' : ℕ}
    (h : HasEntangledQCommLe F ε c) (hε : ε ≤ ε') (hc : c ≤ c') :
    HasEntangledQCommLe F ε' c' := by
  obtain ⟨ιA, ιB, i1, i2, i3, i4, P, hcP, hP⟩ := h
  exact ⟨ιA, ιB, i1, i2, i3, i4, P, hcP.trans hc, fun x y => (hP x y).trans hε⟩

/-! ### Physical sanity: total norm never increases, so acceptance probabilities lie in `[0, 1]` -/

section Norms

variable {X Y ιA ιB : Type} [Fintype ιA] [Fintype ιB]

/-- Total squared norm of a joint state. -/
def stateNorm (Φ : QState ιA ιB) : ℝ := ∑ a, ∑ c, ∑ b, ‖Φ a c b‖ ^ 2

/-- Every admissible round is norm-nonincreasing on the joint state. -/
theorem stateNorm_apply_le (x : X) (y : Y) (s : QStep X Y ιA ιB) (hs : s.Valid)
    (Φ : QState ιA ιB) : stateNorm (s.apply x y Φ) ≤ stateNorm Φ := by
  cases s with
  | alice op =>
    have hrw : ∀ Ψ : QState ιA ιB,
        stateNorm Ψ = ∑ b, sqNorm (fun p : ιA × Fin 2 => Ψ p.1 p.2 b) := by
      intro Ψ
      unfold stateNorm sqNorm
      simp only [Fintype.sum_prod_type]
      calc ∑ a, ∑ c, ∑ b, ‖Ψ a c b‖ ^ 2 = ∑ a, ∑ b, ∑ c, ‖Ψ a c b‖ ^ 2 :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ b, ∑ a, ∑ c, ‖Ψ a c b‖ ^ 2 := Finset.sum_comm
    rw [hrw, hrw]
    refine Finset.sum_le_sum fun b _ => ?_
    have hv := hs x (fun p : ιA × Fin 2 => Φ p.1 p.2 b)
    refine le_of_eq_of_le ?_ hv
    unfold sqNorm
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [QStep.apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  | bob op =>
    have hrw : ∀ Ψ : QState ιA ιB,
        stateNorm Ψ = ∑ a, sqNorm (fun p : Fin 2 × ιB => Ψ a p.1 p.2) := by
      intro Ψ
      unfold stateNorm sqNorm
      simp only [Fintype.sum_prod_type]
    rw [hrw, hrw]
    refine Finset.sum_le_sum fun a _ => ?_
    have hv := hs y (fun p : Fin 2 × ιB => Φ a p.1 p.2)
    refine le_of_eq_of_le ?_ hv
    unfold sqNorm
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [QStep.apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Admissible rounds never increase the total norm. -/
theorem stateNorm_runSteps_le (x : X) (y : Y) :
    ∀ (l : List (QStep X Y ιA ιB)), (∀ s ∈ l, s.Valid) → ∀ Φ : QState ιA ιB,
      stateNorm (EntangledProtocol.runSteps x y l Φ) ≤ stateNorm Φ
  | [], _, Φ => le_refl _
  | s :: l, hv, Φ => by
      have h1 := stateNorm_runSteps_le x y l (fun t ht => hv t (List.mem_cons_of_mem _ ht))
        (s.apply x y Φ)
      exact h1.trans (stateNorm_apply_le x y s (hv s List.mem_cons_self) Φ)

/-- The acceptance probability of every entangled protocol is at most `1`. -/
theorem EntangledProtocol.acceptProb_le_one (P : EntangledProtocol X Y ιA ιB) (x : X) (y : Y) :
    P.acceptProb x y ≤ 1 := by
  have hinit : stateNorm (EntangledProtocol.initState P.init) = sqNorm2 P.init := by
    unfold stateNorm sqNorm2 EntangledProtocol.initState
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_two]
    simp
  have hfin := stateNorm_runSteps_le x y P.steps P.steps_valid (EntangledProtocol.initState P.init)
  have hsub : P.acceptProb x y ≤ stateNorm (P.finalState x y) := by
    unfold EntangledProtocol.acceptProb stateNorm
    refine Finset.sum_le_sum fun a _ => ?_
    exact Finset.single_le_sum (f := fun c => ∑ b, ‖P.finalState x y a c b‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ 1)
  calc P.acceptProb x y ≤ stateNorm (P.finalState x y) := hsub
    _ ≤ stateNorm (EntangledProtocol.initState P.init) := hfin
    _ = sqNorm2 P.init := hinit
    _ ≤ 1 := P.init_norm

end Norms

/-! ## Section 5: The Kremer–Yao–Razborov Decomposition of Protocol States -/

section Decomposition

variable {X Y ιA ιB : Type} [Fintype ιA] [Fintype ιB]

omit [Fintype ιB] in
/-- Alice's zero action vanishes. -/
theorem actA_zero (ψ : ιA → ιB → ℂ) : actA (0 : Matrix ιA ιA ℂ) ψ = 0 := by
  funext a b
  simp [actA]

/-- **Kremer–Yao–Razborov decomposition with `N` terms.** The family of joint states
`Φ x y` is a sum of at most `N` product terms
`Φ x y (a, c, b) = ∑_{k : tag k = c} ((L x k ⊗ R y k) ψ)(a, b)`, where each `L x k` depends only
on Alice's input, each `R y k` depends only on Bob's input, and all are contractions. -/
def KYDecomp (ψ : ιA → ιB → ℂ) (Φ : X → Y → QState ιA ιB) (N : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K), Fintype.card K ≤ N ∧
    ∃ (tag : K → Fin 2) (L : X → K → Matrix ιA ιA ℂ) (R : Y → K → Matrix ιB ιB ℂ),
      (∀ x k, IsContr (L x k)) ∧ (∀ y k, IsContr (R y k)) ∧
      ∀ x y a c b, Φ x y a c b =
        ∑ k, if tag k = c then actA (L x k) (actB (R y k) ψ) a b else 0

/-- The initial state `ψ ⊗ |0⟩` has a one-term decomposition. -/
theorem kyDecomp_init [DecidableEq ιA] [DecidableEq ιB] (ψ : ιA → ιB → ℂ) :
    KYDecomp ψ (fun (_ : X) (_ : Y) => EntangledProtocol.initState ψ) 1 := by
  refine ⟨Unit, inferInstance, by simp, fun _ => 0, fun _ _ => 1, fun _ _ => 1,
    fun _ _ => isContr_one, fun _ _ => isContr_one, ?_⟩
  intro x y a c b
  simp only [Finset.univ_unique, Finset.sum_singleton, actA_one, actB_one,
    EntangledProtocol.initState]
  by_cases h : c = 0
  · simp [h]
  · simp [h, Ne.symm h]

/-- An Alice round at most doubles the number of decomposition terms. -/
theorem kyDecomp_alice {ψ : ιA → ιB → ℂ} {Φ : X → Y → QState ιA ιB} {N : ℕ}
    (h : KYDecomp ψ Φ N) (op : X → Matrix (ιA × Fin 2) (ιA × Fin 2) ℂ)
    (hop : ∀ x, IsContr (op x)) :
    KYDecomp ψ (fun x y => (QStep.alice op).apply x y (Φ x y)) (2 * N) := by
  obtain ⟨K, _, hK, tag, L, R, hL, hR, hΦ⟩ := h
  refine ⟨K × Fin 2, inferInstance, ?_, fun p => p.2,
    fun x p => blockL (op x) p.2 (tag p.1) * L x p.1, fun y p => R y p.1,
    fun x p => (isContr_blockL (hop x) _ _).mul (hL x p.1), fun y p => hR y p.1, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    omega
  · intro x y a c b
    have key : ∀ k : K, actA (blockL (op x) c (tag k) * L x k) (actB (R y k) ψ) a b =
        ∑ a', op x (a, c) (a', tag k) * actA (L x k) (actB (R y k) ψ) a' b := by
      intro k
      rw [actA_mul]
      rfl
    calc (QStep.alice op).apply x y (Φ x y) a c b
        = ∑ a', ∑ c', op x (a, c) (a', c') * Φ x y a' c' b := rfl
      _ = ∑ a', ∑ k, op x (a, c) (a', tag k) * actA (L x k) (actB (R y k) ψ) a' b := by
          refine Finset.sum_congr rfl fun a' _ => ?_
          simp only [hΦ, Finset.mul_sum, mul_ite, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_ite_eq]
          simp
      _ = ∑ k, ∑ a', op x (a, c) (a', tag k) * actA (L x k) (actB (R y k) ψ) a' b :=
          Finset.sum_comm
      _ = ∑ p : K × Fin 2, if p.2 = c then
            actA (blockL (op x) p.2 (tag p.1) * L x p.1) (actB (R y p.1) ψ) a b else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ite_true]
          rw [key]

/-- A Bob round at most doubles the number of decomposition terms. -/
theorem kyDecomp_bob {ψ : ιA → ιB → ℂ} {Φ : X → Y → QState ιA ιB} {N : ℕ}
    (h : KYDecomp ψ Φ N) (op : Y → Matrix (Fin 2 × ιB) (Fin 2 × ιB) ℂ)
    (hop : ∀ y, IsContr (op y)) :
    KYDecomp ψ (fun x y => (QStep.bob op).apply x y (Φ x y)) (2 * N) := by
  obtain ⟨K, _, hK, tag, L, R, hL, hR, hΦ⟩ := h
  refine ⟨K × Fin 2, inferInstance, ?_, fun p => p.2, fun x p => L x p.1,
    fun y p => blockR (op y) p.2 (tag p.1) * R y p.1,
    fun x p => hL x p.1, fun y p => (isContr_blockR (hop y) _ _).mul (hR y p.1), ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    omega
  · intro x y a c b
    have key : ∀ k : K, actA (L x k) (actB (blockR (op y) c (tag k) * R y k) ψ) a b =
        ∑ b', op y (c, b) (tag k, b') * actA (L x k) (actB (R y k) ψ) a b' := by
      intro k
      rw [actB_mul, actA_actB_comm]
      rfl
    calc (QStep.bob op).apply x y (Φ x y) a c b
        = ∑ c', ∑ b', op y (c, b) (c', b') * Φ x y a c' b' := rfl
      _ = ∑ b', ∑ c', op y (c, b) (c', b') * Φ x y a c' b' := Finset.sum_comm
      _ = ∑ b', ∑ k, op y (c, b) (tag k, b') * actA (L x k) (actB (R y k) ψ) a b' := by
          refine Finset.sum_congr rfl fun b' _ => ?_
          simp only [hΦ, Finset.mul_sum, mul_ite, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_ite_eq]
          simp
      _ = ∑ k, ∑ b', op y (c, b) (tag k, b') * actA (L x k) (actB (R y k) ψ) a b' :=
          Finset.sum_comm
      _ = ∑ p : K × Fin 2, if p.2 = c then
            actA (L x p.1) (actB (blockR (op y) p.2 (tag p.1) * R y p.1) ψ) a b else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ite_true]
          rw [key]

/-- After `l.length` admissible rounds the number of decomposition terms grows by at most a
factor `2 ^ l.length`. -/
theorem kyDecomp_runSteps {ψ : ιA → ιB → ℂ} :
    ∀ (l : List (QStep X Y ιA ιB)) {Φ : X → Y → QState ιA ιB} {N : ℕ},
      KYDecomp ψ Φ N → (∀ s ∈ l, s.Valid) →
      KYDecomp ψ (fun x y => EntangledProtocol.runSteps x y l (Φ x y)) (2 ^ l.length * N)
  | [], Φ, N, h, _ => by
      simpa [EntangledProtocol.runSteps] using h
  | s :: l, Φ, N, h, hv => by
      have h1 : KYDecomp ψ (fun x y => s.apply x y (Φ x y)) (2 * N) := by
        cases s with
        | alice op => exact kyDecomp_alice h op (hv _ List.mem_cons_self)
        | bob op => exact kyDecomp_bob h op (hv _ List.mem_cons_self)
      have h2 := kyDecomp_runSteps l h1 (fun s hs => hv s (List.mem_cons_of_mem _ hs))
      have e : 2 ^ (s :: l).length * N = 2 ^ l.length * (2 * N) := by
        rw [List.length_cons, pow_succ]
        ring
      rw [e]
      exact h2

/-- **Kremer–Yao–Razborov:** the final state of a `c`-qubit entangled protocol is a sum of at
most `2^c` product terms `(L x k ⊗ R y k) ψ` of local contractions. -/
theorem kyDecomp_finalState [DecidableEq ιA] [DecidableEq ιB]
    (P : EntangledProtocol X Y ιA ιB) :
    KYDecomp P.init (fun x y => P.finalState x y) (2 ^ P.cost) := by
  have h := kyDecomp_runSteps P.steps (kyDecomp_init (X := X) (Y := Y) P.init) P.steps_valid
  rw [mul_one] at h
  exact h

end Decomposition

/-! ## Section 6: Real Factorization of the Acceptance-Probability Matrix -/

section Factorization

variable {X Y ιA ιB : Type} [Fintype ιA] [Fintype ιB]

/-- Linearity of the bipartite product in its first argument over finite sums. -/
theorem herm2_sum_left {K : Type} [Fintype K] (f : K → ιA → ιB → ℂ) (ψ : ιA → ιB → ℂ) :
    herm2 (fun a b => ∑ k, f k a b) ψ = ∑ k, herm2 (f k) ψ := by
  unfold herm2
  simp only [map_sum, Finset.sum_mul]
  calc ∑ a, ∑ b, ∑ k, conj (f k a b) * ψ a b = ∑ a, ∑ k, ∑ b, conj (f k a b) * ψ a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Linearity of the bipartite product in its second argument over finite sums. -/
theorem herm2_sum_right {K : Type} [Fintype K] (φ : ιA → ιB → ℂ) (f : K → ιA → ιB → ℂ) :
    herm2 φ (fun a b => ∑ k, f k a b) = ∑ k, herm2 φ (f k) := by
  unfold herm2
  simp only [Finset.mul_sum]
  calc ∑ a, ∑ b, ∑ k, conj (φ a b) * f k a b = ∑ a, ∑ k, ∑ b, conj (φ a b) * f k a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The bipartite Hermitian square is the squared norm. -/
theorem herm2_self (ψ : ιA → ιB → ℂ) : herm2 ψ ψ = (sqNorm2 ψ : ℂ) := by
  unfold herm2 sqNorm2
  push_cast
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => RCLike.conj_mul _

/-- Real part of the bipartite product: `Re ⟨φ, ψ⟩ = ∑ (Re φ Re ψ + Im φ Im ψ)`. -/
theorem herm2_re (φ ψ : ιA → ιB → ℂ) :
    (herm2 φ ψ).re = ∑ a, ∑ b, ((φ a b).re * (ψ a b).re + (φ a b).im * (ψ a b).im) := by
  unfold herm2
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Squared norm in real coordinates: `‖ψ‖² = ∑ ((Re ψ)² + (Im ψ)²)`. -/
theorem sqNorm2_eq_re_im (ψ : ιA → ιB → ℂ) :
    sqNorm2 ψ = ∑ a, ∑ b, ((ψ a b).re ^ 2 + (ψ a b).im ^ 2) := by
  unfold sqNorm2
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **Moving local operators across the inner product.** For product terms,
`⟨(ℓ ⊗ R) ψ, (ℓ' ⊗ R') ψ⟩ = ⟨(ℓ'ᴴ ℓ ⊗ I) ψ, (I ⊗ Rᴴ R') ψ⟩`; the left vector depends only on
Alice's operators and the right vector only on Bob's. -/
theorem herm2_product_terms (ℓ ℓ' : Matrix ιA ιA ℂ) (R R' : Matrix ιB ιB ℂ)
    (ψ : ιA → ιB → ℂ) :
    herm2 (actA ℓ (actB R ψ)) (actA ℓ' (actB R' ψ)) =
      herm2 (actA (ℓ'ᴴ * ℓ) ψ) (actB (Rᴴ * R') ψ) := by
  rw [herm2_actA_left, ← actA_mul, actA_actB_comm, herm2_actB_left, ← actB_mul,
    ← actA_actB_comm, herm2_actA_left (ℓ'ᴴ * ℓ), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- **Razborov's factorization of entangled protocols.** The acceptance probability of any
`c`-qubit protocol with prior entanglement is a real inner product
`P(x, y) = ∑_j U x j · V y j` of vectors depending only on `x` (resp. only on `y`), with
`‖U x‖² ≤ 4^c` and `‖V y‖² ≤ 4^c`. -/
theorem acceptProb_factorization [DecidableEq ιA] [DecidableEq ιB]
    (P : EntangledProtocol X Y ιA ιB) :
    ∃ (J : Type) (_ : Fintype J) (U : X → J → ℝ) (V : Y → J → ℝ),
      (∀ x y, P.acceptProb x y = ∑ j, U x j * V y j) ∧
      (∀ x, ∑ j, U x j ^ 2 ≤ 4 ^ P.cost) ∧ (∀ y, ∑ j, V y j ^ 2 ≤ 4 ^ P.cost) := by
  obtain ⟨K, _, hK, tag, L, R, hL, hR, hΦ⟩ := kyDecomp_finalState P
  set ψ := P.init with hψ
  let ℓ : X → K → Matrix ιA ιA ℂ := fun x k => if tag k = 1 then L x k else 0
  have hℓ : ∀ x k, IsContr (ℓ x k) := by
    intro x k
    by_cases h : tag k = 1
    · simp only [ℓ, h, ↓reduceIte]; exact hL x k
    · simp only [ℓ, h, ↓reduceIte]; exact isContr_zero
  let w : X → Y → K → ιA → ιB → ℂ := fun x y k => actA (ℓ x k) (actB (R y k) ψ)
  have hfin : ∀ x y a b, P.finalState x y a 1 b = ∑ k, w x y k a b := by
    intro x y a b
    refine (hΦ x y a 1 b).trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : tag k = 1
    · simp [w, ℓ, h]
    · simp [w, ℓ, h, actA_zero]
  let α : X → K → K → ιA → ιB → ℂ := fun x k k' => actA ((ℓ x k')ᴴ * ℓ x k) ψ
  let β : Y → K → K → ιA → ιB → ℂ := fun y k k' => actB ((R y k)ᴴ * R y k') ψ
  have hacc : ∀ x y, P.acceptProb x y = ∑ k, ∑ k', (herm2 (α x k k') (β y k k')).re := by
    intro x y
    have h1 : (P.acceptProb x y : ℂ) =
        herm2 (fun a b => ∑ k, w x y k a b) (fun a b => ∑ k, w x y k a b) := by
      rw [herm2_self]
      unfold EntangledProtocol.acceptProb sqNorm2
      simp only [hfin]
    have h2 : herm2 (fun a b => ∑ k, w x y k a b) (fun a b => ∑ k, w x y k a b) =
        ∑ k, ∑ k', herm2 (α x k k') (β y k k') := by
      rw [herm2_sum_left]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [herm2_sum_right]
      refine Finset.sum_congr rfl fun k' _ => ?_
      exact herm2_product_terms _ _ _ _ ψ
    have h3 := congrArg Complex.re (h1.trans h2)
    rw [Complex.ofReal_re, Complex.re_sum] at h3
    rw [h3]
    exact Finset.sum_congr rfl fun k _ => Complex.re_sum _ _
  let U : X → (K × K × ιA × ιB × Bool) → ℝ := fun x j =>
    if j.2.2.2.2 then (α x j.1 j.2.1 j.2.2.1 j.2.2.2.1).re
    else (α x j.1 j.2.1 j.2.2.1 j.2.2.2.1).im
  let V : Y → (K × K × ιA × ιB × Bool) → ℝ := fun y j =>
    if j.2.2.2.2 then (β y j.1 j.2.1 j.2.2.1 j.2.2.2.1).re
    else (β y j.1 j.2.1 j.2.2.1 j.2.2.2.1).im
  have hcard : ((Fintype.card K : ℝ)) ^ 2 ≤ 4 ^ P.cost := by
    have h4 : (Fintype.card K : ℝ) ≤ 2 ^ P.cost := by exact_mod_cast hK
    calc (Fintype.card K : ℝ) ^ 2 ≤ (2 ^ P.cost) ^ 2 := by
          gcongr
      _ = 4 ^ P.cost := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hαn : ∀ x k k', sqNorm2 (α x k k') ≤ 1 := fun x k k' =>
    (sqNorm2_actA_le (((hℓ x k').conjTranspose).mul (hℓ x k)) ψ).trans P.init_norm
  have hβn : ∀ y k k', sqNorm2 (β y k k') ≤ 1 := fun y k k' =>
    (sqNorm2_actB_le (((hR y k).conjTranspose).mul (hR y k')) ψ).trans P.init_norm
  refine ⟨K × K × ιA × ιB × Bool, inferInstance, U, V, ?_, ?_, ?_⟩
  · intro x y
    rw [hacc]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, U, V, ite_true, Bool.false_eq_true,
      ite_false]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    rw [herm2_re]
  · intro x
    calc ∑ j, U x j ^ 2 = ∑ k : K, ∑ k' : K, sqNorm2 (α x k k') := by
          simp only [Fintype.sum_prod_type, Fintype.sum_bool, U, ite_true, Bool.false_eq_true,
            ite_false, sqNorm2_eq_re_im]
      _ ≤ ∑ _k : K, ∑ _k' : K, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => hαn x k k'
      _ = (Fintype.card K : ℝ) ^ 2 := by simp [sq]
      _ ≤ 4 ^ P.cost := hcard
  · intro y
    calc ∑ j, V y j ^ 2 = ∑ k : K, ∑ k' : K, sqNorm2 (β y k k') := by
          simp only [Fintype.sum_prod_type, Fintype.sum_bool, V, ite_true, Bool.false_eq_true,
            ite_false, sqNorm2_eq_re_im]
      _ ≤ ∑ _k : K, ∑ _k' : K, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => hβn y k k'
      _ = (Fintype.card K : ℝ) ^ 2 := by simp [sq]
      _ ≤ 4 ^ P.cost := hcard

end Factorization

/-! ## Section 7: Spectral-Norm (Bilinear) Bounds Against Factorized Matrices -/

section Bilinear

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- `W` has *bilinear (spectral-norm) bound* `B`: `|uᵀ W v| ≤ B ‖u‖ ‖v‖` for all real `u`, `v`
(i.e. `‖W‖_op ≤ B`). This is exactly the shape of the published pattern-matrix spectral
bounds. -/
def HasBilinearBound (W : Matrix X Y ℝ) (B : ℝ) : Prop :=
  ∀ (u : X → ℝ) (v : Y → ℝ),
    |u ⬝ᵥ (W *ᵥ v)| ≤ B * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v)

/-- Exchange of summation: `∑_{x,y} W x y ⟨U x, V y⟩ = ∑_k (U_k)ᵀ W (V_k)`. -/
theorem sum_W_inner_eq {K : Type} [Fintype K] (W : Matrix X Y ℝ) (U : X → K → ℝ)
    (V : Y → K → ℝ) :
    ∑ x, ∑ y, W x y * ∑ k, U x k * V y k =
      ∑ k, (fun x => U x k) ⬝ᵥ (W *ᵥ fun y => V y k) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc ∑ x, ∑ y, ∑ k, W x y * (U x k * V y k) = ∑ x, ∑ k, ∑ y, U x k * (W x y * V y k) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = _ := Finset.sum_comm

/-- **Factorization–spectral-norm duality.** If `‖W‖_op ≤ B` then for every real
factorization `M x y = ⟨U x, V y⟩`,
`|⟨W, M⟩| ≤ B · √(∑ₓ ‖U x‖²) · √(∑_y ‖V y‖²)`. -/
theorem abs_sum_W_inner_le {K : Type} [Fintype K] {W : Matrix X Y ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : HasBilinearBound W B) (U : X → K → ℝ) (V : Y → K → ℝ) :
    |∑ x, ∑ y, W x y * ∑ k, U x k * V y k| ≤
      B * Real.sqrt (∑ x, ∑ k, U x k ^ 2) * Real.sqrt (∑ y, ∑ k, V y k ^ 2) := by
  rw [sum_W_inner_eq]
  let a : K → ℝ := fun k => (fun x => U x k) ⬝ᵥ (fun x => U x k)
  let b : K → ℝ := fun k => (fun y => V y k) ⬝ᵥ (fun y => V y k)
  have ha : ∀ k, 0 ≤ a k := fun k => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hb : ∀ k, 0 ≤ b k := fun k => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hsa : ∑ k, a k = ∑ x, ∑ k, U x k ^ 2 := by
    simp only [a, dotProduct, ← sq]
    exact Finset.sum_comm
  have hsb : ∑ k, b k = ∑ y, ∑ k, V y k ^ 2 := by
    simp only [b, dotProduct, ← sq]
    exact Finset.sum_comm
  calc |∑ k, (fun x => U x k) ⬝ᵥ (W *ᵥ fun y => V y k)|
      ≤ ∑ k, |(fun x => U x k) ⬝ᵥ (W *ᵥ fun y => V y k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, B * (Real.sqrt (a k) * Real.sqrt (b k)) :=
        Finset.sum_le_sum fun k _ => by rw [← mul_assoc]; exact hB _ _
    _ = B * ∑ k, Real.sqrt (a k) * Real.sqrt (b k) := by rw [Finset.mul_sum]
    _ ≤ B * (Real.sqrt (∑ k, a k) * Real.sqrt (∑ k, b k)) :=
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _ ha hb) hB0
    _ = _ := by rw [hsa, hsb, mul_assoc]

/-- The constant all-ones test vectors give `|∑_{x,y} W x y| ≤ B √|X| √|Y|`. -/
theorem abs_sum_le_of_bilinear {W : Matrix X Y ℝ} {B : ℝ} (hB : HasBilinearBound W B) :
    |∑ x, ∑ y, W x y| ≤ B * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y) := by
  have h := hB (fun _ => 1) (fun _ => 1)
  simp only [dotProduct, Matrix.mulVec, mul_one, one_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  exact h

end Bilinear

/-! ## Section 8: Razborov's Generalized Discrepancy (Matrix) Method for `Q^*` -/

section MatrixMethod

variable {X Y ιA ιB : Type} [Fintype X] [Fintype Y] [Fintype ιA] [Fintype ιB]

/-- `±1` encoding of a Boolean (`true ↦ -1`, `false ↦ 1`). -/
def signOf (b : Bool) : ℝ := if b then -1 else 1

/-- `signOf b = 1 - 2 · [b]`. -/
theorem signOf_eq (b : Bool) : signOf b = 1 - 2 * EntangledProtocol.boolInd b := by
  cases b <;> norm_num [signOf, EntangledProtocol.boolInd]

/-- **Correlation bound for entangled protocols.** For every `c`-qubit protocol with prior
entanglement and every `W` with `‖W‖_op ≤ B`,
`|∑_{x,y} W x y · P(x, y)| ≤ B · √|X| · √|Y| · 4^c`. -/
theorem abs_corr_acceptProb_le [DecidableEq ιA] [DecidableEq ιB]
    (P : EntangledProtocol X Y ιA ιB) {W : Matrix X Y ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : HasBilinearBound W B) :
    |∑ x, ∑ y, W x y * P.acceptProb x y| ≤
      B * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y) * 4 ^ P.cost := by
  obtain ⟨J, _, U, V, hPUV, hU, hV⟩ := acceptProb_factorization P
  have hrw : ∑ x, ∑ y, W x y * P.acceptProb x y = ∑ x, ∑ y, W x y * ∑ j, U x j * V y j := by
    simp only [hPUV]
  rw [hrw]
  refine (abs_sum_W_inner_le hB0 hB U V).trans ?_
  have hc : (0 : ℝ) ≤ 4 ^ P.cost := by positivity
  have hsU : Real.sqrt (∑ x, ∑ j, U x j ^ 2) ≤
      Real.sqrt (Fintype.card X) * Real.sqrt (4 ^ P.cost) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ x, ∑ j, U x j ^ 2 ≤ ∑ _x : X, (4 : ℝ) ^ P.cost := Finset.sum_le_sum fun x _ => hU x
      _ = _ := by simp
  have hsV : Real.sqrt (∑ y, ∑ j, V y j ^ 2) ≤
      Real.sqrt (Fintype.card Y) * Real.sqrt (4 ^ P.cost) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ y, ∑ j, V y j ^ 2 ≤ ∑ _y : Y, (4 : ℝ) ^ P.cost := Finset.sum_le_sum fun y _ => hV y
      _ = _ := by simp
  have h4 : Real.sqrt (4 ^ P.cost) * Real.sqrt (4 ^ P.cost) = 4 ^ P.cost :=
    Real.mul_self_sqrt hc
  calc B * Real.sqrt (∑ x, ∑ j, U x j ^ 2) * Real.sqrt (∑ y, ∑ j, V y j ^ 2)
      ≤ B * (Real.sqrt (Fintype.card X) * Real.sqrt (4 ^ P.cost)) *
          (Real.sqrt (Fintype.card Y) * Real.sqrt (4 ^ P.cost)) := by
        gcongr
    _ = B * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y) *
          (Real.sqrt (4 ^ P.cost) * Real.sqrt (4 ^ P.cost)) := by ring
    _ = _ := by rw [h4]

/-- **Razborov's Generalized Discrepancy Method (`razborov_matrix_method_lb`).** If an
entangled `c`-qubit protocol computes `F` with error `ε`, then for every real witness matrix
`W` with `‖W‖_op ≤ B`,
`⟨W, ±F⟩ - 2 ε ‖W‖₁ ≤ B · √|X| · √|Y| · (1 + 2 · 4^c)`. -/
theorem razborov_matrix_method_lb [DecidableEq ιA] [DecidableEq ιB]
    (P : EntangledProtocol X Y ιA ιB) {F : X → Y → Bool} {ε : ℝ} (hP : P.Computes F ε)
    {W : Matrix X Y ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : HasBilinearBound W B) :
    ∑ x, ∑ y, W x y * signOf (F x y) - 2 * ε * ∑ x, ∑ y, |W x y| ≤
      B * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y) * (1 + 2 * 4 ^ P.cost) := by
  set S := B * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y) with hS
  have hW1 := abs_sum_le_of_bilinear hB
  have hWP := abs_corr_acceptProb_le P hB0 hB
  have herr : |∑ x, ∑ y, W x y * (EntangledProtocol.boolInd (F x y) - P.acceptProb x y)| ≤
      ε * ∑ x, ∑ y, |W x y| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [abs_mul, mul_comm ε]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_sub_comm]
    exact hP x y
  have hdecomp : ∑ x, ∑ y, W x y * signOf (F x y) =
      ∑ x, ∑ y, W x y - 2 * ∑ x, ∑ y, W x y * P.acceptProb x y -
        2 * ∑ x, ∑ y, W x y * (EntangledProtocol.boolInd (F x y) - P.acceptProb x y) := by
    simp only [signOf_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hdecomp]
  have h1 := le_abs_self (∑ x, ∑ y, W x y)
  have h2 := neg_abs_le (∑ x, ∑ y, W x y * P.acceptProb x y)
  have h3 := neg_abs_le
    (∑ x, ∑ y, W x y * (EntangledProtocol.boolInd (F x y) - P.acceptProb x y))
  nlinarith

/-- **Lower-bound form of the matrix method.** If `‖W‖₁ = 1`, `δ < ⟨W, ±F⟩`, and
`‖W‖_op ≤ B`, then every `ε`-error entangled protocol of cost `c` satisfies
`δ - 2 ε < B · √|X| · √|Y| · (1 + 2 · 4^c)`. -/
theorem razborov_matrix_method_lb_normalized [DecidableEq ιA] [DecidableEq ιB]
    (P : EntangledProtocol X Y ιA ιB) {F : X → Y → Bool} {ε δ : ℝ} (hP : P.Computes F ε)
    {W : Matrix X Y ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : HasBilinearBound W B)
    (hl1 : ∑ x, ∑ y, |W x y| = 1) (hcorr : δ < ∑ x, ∑ y, W x y * signOf (F x y)) :
    δ - 2 * ε < B * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y) *
      (1 + 2 * 4 ^ P.cost) := by
  have h := razborov_matrix_method_lb P hP hB0 hB
  rw [hl1, mul_one] at h
  linarith

/-- Complexity-measure form: `Q^*_ε(F) ≤ c` forces
`δ - 2 ε < B · √|X| · √|Y| · (1 + 2 · 4^c)` for every normalized witness `W`. -/
theorem hasEntangledQCommLe_matrix_method {F : X → Y → Bool} {ε δ : ℝ} {c : ℕ}
    (hQ : HasEntangledQCommLe F ε c) {W : Matrix X Y ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : HasBilinearBound W B) (hl1 : ∑ x, ∑ y, |W x y| = 1)
    (hcorr : δ < ∑ x, ∑ y, W x y * signOf (F x y)) :
    δ - 2 * ε < B * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y) *
      (1 + 2 * 4 ^ c) := by
  obtain ⟨ιA, ιB, _, _, _, _, P, hc, hP⟩ := hQ
  have h := razborov_matrix_method_lb_normalized P hP hB0 hB hl1 hcorr
  have hS : 0 ≤ B * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y) := by positivity
  have hpow : (4 : ℝ) ^ P.cost ≤ 4 ^ c := pow_le_pow_right₀ (by norm_num) hc
  nlinarith

end MatrixMethod

end PNP.Razborov03GeneralizedDiscrepancyCore

end
