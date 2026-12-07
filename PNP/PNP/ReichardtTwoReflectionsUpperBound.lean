/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantumSpanProgramDualityCore
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Reichardt's Two-Reflections Algorithm: `Q(f) = O(wsize)`

This module proves the algorithmic half of Reichardt's characterization of quantum query
complexity (B. W. Reichardt, *Reflections for quantum query algorithms*, SODA 2011,
`doi:10.1137/1.9781611973082.44`, `arXiv:1005.1601`): a span program of witness size `W` yields a
bounded-error quantum query algorithm making `O(W)` queries.

## The walk

Let `P` be a real span program with target `τ` and columns `v_j`, and let `s > 0`. On the space
`ℝ^{1 + m}` (coordinate `none` for the target, one coordinate per column) consider
* the input-independent reflection `R_Δ` about `ker A'`, where `A' = [s⁻¹ τ | v_1 ⋯ v_m]`
  (`reflDelta`), and
* the input-dependent reflection `R_x` about the available coordinates (`reflInput`), which
  keeps available coordinates and negates the others (`reflInput_apply`), so that each
  application of `R_x` is one query.

The walk is `U_x = R_x R_Δ` (`walk`). The algorithm prepares `|0⟩`, applies `U_x^t` controlled
on a uniform superposition over `t < T`, and accepts when the control register returns to its
uniform state; the acceptance probability is `‖(1/T) ∑_{t < T} U_x^t |0⟩‖²` (`accProb`), and the
controlled powers use `T - 1` applications of `U_x`.

## Analysis

* On a `1`-input with positive witness `w`, the state `ψ = s |0⟩ - w` lies in `ker A'` and is
  supported on available coordinates, so `U_x ψ = ψ` (`walk_posState`). The averaged state keeps
  overlap `s` with `ψ`, giving `accProb ≥ s² / (s² + ‖w‖²)` (`accProb_ge`).
* On a `0`-input with negative witness `w'`, the state `φ = A'ᵀ w'` is orthogonal to `ker A'` and
  agrees with `s⁻¹ |0⟩` on the available coordinates, so `φ - U_x φ = 2 s⁻¹ |0⟩`
  (`negState_sub_walk`). The averaged state telescopes to `(s/2)(φ - U_x^T φ)`, giving
  `accProb ≤ (1 + s² negSize) / T²` (`accProb_le`).

This telescoping argument replaces the effective spectral gap lemma (and Jordan's lemma) of the
original analysis: no spectral decomposition of `U_x` is needed.

## Main results

* `reflection_algorithm_correct`: with `s = √(3W)` and `T² ≥ 4 + 12 W²`, `1`-inputs are accepted
  with probability `≥ 3/4` and `0`-inputs with probability `≤ 1/4`.
* `reflection_algorithm_query_bound`: a walk length `T ≤ 4 W + 8` suffices.
* `query_algorithm_of_dual`: the same for the span program built from a dual adversary solution.
* `adversary_and_algorithm`: for a span program of witness size `W`, every negative-weight
  adversary certificate has ratio `≤ W`, and the algorithm uses a walk of length `≤ 4 W + 8`.
* `orTwo_reflections`, `andTwo_reflections`, `majThree_reflections`: kernel-checked (`decide`)
  integer identities for `3 R_Δ` and the witness states of explicit span programs for `OR₂`,
  `AND₂`, and `MAJ₃`.

## Prior art

The `cslib-frontier` project (`https://github.com/cslib-community/cslib-frontier`,
`Computability/QueryComplexity/Quantum/SpectralAdversary.lean`) proves the spectral adversary
lower bound `ADV^± ≤ O(Q)`. The present module supplies the matching upper-bound direction
`Q = O(wsize)` for span programs; together with the weak duality of
`PNP.QuantumSpanProgramDualityCore` the two directions are stated in terms of the same quantity
`W`.

## Scope

The algorithm is analyzed at the level of the walk operator and the acceptance probability; it
is not compiled into a circuit of a fixed query model, so the query count is the number `T - 1`
of controlled walk steps. Strong duality (that the minimum witness size equals `ADV^±(f)`) is
not proved, so the tight statement `Q(f) = Θ(ADV^±(f))` is not derived here; what is proved is
that both the adversary certificates and the algorithm's cost are controlled by the witness size
of any span program for `f`.
-/

set_option linter.unusedSectionVars false

namespace PNP.ReichardtTwoReflectionsUpperBound

open Finset
open PNP.QuantumSpanProgramDualityCore

/-! ## Section 1: The two reflections -/

section Reflections

variable {V α ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq α]

/-- The Hilbert space `ℝ^{1 + m}` of the algorithm: coordinate `none` for the scaled target and
one coordinate per column. -/
abbrev Space (J : Type*) := EuclideanSpace ℝ (Option J)

/-- The augmented constraint map `A'_s z = s⁻¹ z_none τ + ∑_j z_j v_j`. Its kernel is the
input-independent subspace reflected by the first reflection. -/
noncomputable def augMap (P : SpanProgram ℝ V α ι J) (s : ℝ) : Space J →ₗ[ℝ] (ι → ℝ) where
  toFun z := (s⁻¹ * z none) • P.target + ∑ j, z (some j) • P.vec j
  map_add' z w := by
    simp only [PiLp.add_apply, mul_add, add_smul, add_smul, Finset.sum_add_distrib]; abel
  map_smul' c z := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum,
      smul_smul]
    ring_nf

/-- Coordinate `c` is available on `x`: the target coordinate always is, column coordinates
when their column is. -/
def colAvail (P : SpanProgram ℝ V α ι J) (x : V → α) (c : Option J) : Prop :=
  ∀ j ∈ c, P.Avail x j

instance (P : SpanProgram ℝ V α ι J) (x : V → α) (c : Option J) : Decidable (colAvail P x c) := by
  unfold colAvail; infer_instance

/-- The subspace of vectors supported on available coordinates. -/
def availSub (P : SpanProgram ℝ V α ι J) (x : V → α) : Submodule ℝ (Space J) where
  carrier := {z | ∀ c, ¬ colAvail P x c → z c = 0}
  add_mem' {z w} hz hw c hc := by simp [hz c hc, hw c hc]
  zero_mem' c _ := rfl
  smul_mem' a z hz c hc := by simp [hz c hc]

/-- The input-independent reflection `R_Δ = 2 Π_{ker A'} - 1`. -/
noncomputable def reflDelta (P : SpanProgram ℝ V α ι J) (s : ℝ) : Space J ≃ₗᵢ[ℝ] Space J :=
  (LinearMap.ker (augMap P s)).reflection

/-- The input-dependent reflection `R_x = 2 Π_x - 1` about the available coordinates. -/
noncomputable def reflInput (P : SpanProgram ℝ V α ι J) (x : V → α) : Space J ≃ₗᵢ[ℝ] Space J :=
  (availSub P x).reflection

/-- The two-reflections walk operator `U_x = R_x R_Δ`. -/
noncomputable def walk (P : SpanProgram ℝ V α ι J) (s : ℝ) (x : V → α) :
    Space J ≃ₗᵢ[ℝ] Space J :=
  (reflDelta P s).trans (reflInput P x)

/-- `U_x z = R_x (R_Δ z)`. -/
theorem walk_apply (P : SpanProgram ℝ V α ι J) (s : ℝ) (x : V → α) (z : Space J) :
    walk P s x z = reflInput P x (reflDelta P s z) := rfl

/-- The available part of a vector. -/
def availPart (P : SpanProgram ℝ V α ι J) (x : V → α) (z : Space J) : Space J :=
  WithLp.toLp 2 fun c => if colAvail P x c then z c else 0

/-- The available part lies in the available subspace. -/
theorem availPart_mem (P : SpanProgram ℝ V α ι J) (x : V → α) (z : Space J) :
    availPart P x z ∈ availSub P x := by
  intro c hc; simp [availPart, hc]

/-- The unavailable part is orthogonal to the available subspace. -/
theorem sub_availPart_mem_orthogonal (P : SpanProgram ℝ V α ι J) (x : V → α) (z : Space J) :
    z - availPart P x z ∈ (availSub P x)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : colAvail P x c
  · simp [availPart, hc]
  · rw [hw c hc]; simp

/-- **The input reflection is a sign oracle.** `R_x` keeps available coordinates and negates
unavailable ones, so one application of `R_x` is one query to the input. -/
theorem reflInput_apply (P : SpanProgram ℝ V α ι J) (x : V → α) (z : Space J) (c : Option J) :
    reflInput P x z c = if colAvail P x c then z c else -z c := by
  have hdec : z = availPart P x z + (z - availPart P x z) := by abel
  have h1 := Submodule.reflection_mem_subspace_eq_self (availPart_mem P x z)
  have h2 := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    (sub_availPart_mem_orthogonal P x z)
  have : reflInput P x z = availPart P x z - (z - availPart P x z) := by
    conv_lhs => rw [hdec]
    rw [reflInput, map_add, h1, h2]; abel
  rw [this]
  by_cases hc : colAvail P x c <;> simp [availPart, hc]

end Reflections

/-! ## Section 2: Witness states -/

section WitnessStates

variable {V α ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq α]
variable {P : SpanProgram ℝ V α ι J} {s : ℝ} {x : V → α}

/-- The initial state `|0⟩` on the target coordinate. -/
def initState (J : Type*) : Space J := WithLp.toLp 2 fun c => c.elim 1 fun _ => 0

/-- The positive witness state `ψ = s |0⟩ - ∑_j w_j |j⟩`. -/
def posState (s : ℝ) (w : J → ℝ) : Space J := WithLp.toLp 2 fun c => c.elim s fun j => -w j

/-- The negative witness state `φ = s⁻¹ |0⟩ + ∑_j ⟨w', v_j⟩ |j⟩`. -/
noncomputable def negState (P : SpanProgram ℝ V α ι J) (s : ℝ) (w : ι → ℝ) : Space J :=
  WithLp.toLp 2 fun c => c.elim s⁻¹ fun j => w ⬝ᵥ P.vec j

/-- The target coordinate is always available. -/
theorem colAvail_none (P : SpanProgram ℝ V α ι J) (x : V → α) : colAvail P x none :=
  fun _ hj => by cases hj

/-- A column coordinate is available exactly when its column is. -/
theorem colAvail_some (P : SpanProgram ℝ V α ι J) (x : V → α) (j : J) :
    colAvail P x (some j) ↔ P.Avail x j :=
  ⟨fun h => h j rfl, fun h j' hj' => by cases hj'; exact h⟩

/-- The initial state is supported on available coordinates. -/
theorem initState_mem_availSub : initState J ∈ availSub P x := by
  intro c hc
  cases c with
  | none => exact absurd (colAvail_none P x) hc
  | some j => rfl

/-- The positive witness state lies in `ker A'`. -/
theorem posState_mem_ker (hs : s ≠ 0) {w : J → ℝ} (hw : P.IsPosWitness x w) :
    posState s w ∈ LinearMap.ker (augMap P s) := by
  rw [LinearMap.mem_ker]
  simp only [augMap, LinearMap.coe_mk, AddHom.coe_mk, posState, Option.elim_none,
    Option.elim_some, inv_mul_cancel₀ hs, one_smul, neg_smul, Finset.sum_neg_distrib, hw.2,
    add_neg_cancel]

/-- The positive witness state is supported on available coordinates. -/
theorem posState_mem_availSub {w : J → ℝ} (hw : P.IsPosWitness x w) :
    posState s w ∈ availSub P x := by
  intro c hc
  cases c with
  | none => exact absurd (colAvail_none P x) hc
  | some j =>
    have : ¬ P.Avail x j := fun h => hc ((colAvail_some P x j).2 h)
    simp [posState, hw.1 j this]

/-- **The positive witness state is a `1`-eigenvector of the walk.** -/
theorem walk_posState (hs : s ≠ 0) {w : J → ℝ} (hw : P.IsPosWitness x w) :
    walk P s x (posState s w) = posState s w := by
  rw [walk_apply, reflDelta, Submodule.reflection_mem_subspace_eq_self (posState_mem_ker hs hw),
    reflInput, Submodule.reflection_mem_subspace_eq_self (posState_mem_availSub hw)]

/-- The overlap of the positive witness state with `|0⟩` is `s`. -/
theorem inner_posState_init (w : J → ℝ) : inner ℝ (posState s w) (initState J) = s := by
  simp [PiLp.inner_apply, posState, initState, Fintype.sum_option]

/-- `‖ψ‖² = s² + posSize w`. -/
theorem norm_sq_posState (w : J → ℝ) : ‖posState s w‖ ^ 2 = s ^ 2 + SpanProgram.posSize w := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [posState, Fintype.sum_option, SpanProgram.posSize]

/-- The negative witness state is orthogonal to `ker A'`. -/
theorem negState_mem_orthogonal {w : ι → ℝ} (hw : P.IsNegWitness x w) :
    negState P s w ∈ (LinearMap.ker (augMap P s))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have h := congrArg (fun v => w ⬝ᵥ v) hz
  simp only [augMap, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_add, dotProduct_smul,
    dotProduct_sum, hw.1, smul_eq_mul, mul_one, dotProduct_zero] at h
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_option, negState,
    Option.elim_none, Option.elim_some]
  rw [← h]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The remainder `φ - s⁻¹ |0⟩` of the negative witness state. -/
noncomputable def negRest (P : SpanProgram ℝ V α ι J) (s : ℝ) (w : ι → ℝ) : Space J :=
  negState P s w - s⁻¹ • initState J

/-- The remainder is supported on unavailable coordinates, hence orthogonal to the available
subspace. -/
theorem negRest_mem_orthogonal {w : ι → ℝ} (hw : P.IsNegWitness x w) :
    negRest P s w ∈ (availSub P x)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro z hz
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_eq_zero fun c _ => ?_
  cases c with
  | none => simp [negRest, negState, initState]
  | some j =>
    by_cases hj : P.Avail x j
    · simp [negRest, negState, initState, hw.2 j hj]
    · have : z (some j) = 0 := hz (some j) fun h => hj ((colAvail_some P x j).1 h)
      simp [this]

/-- **The negative witness state telescopes the initial state.** `φ - U_x φ = 2 s⁻¹ |0⟩`. -/
theorem negState_sub_walk {w : ι → ℝ} (hw : P.IsNegWitness x w) :
    negState P s w - walk P s x (negState P s w) = (2 * s⁻¹) • initState J := by
  have hΔ : reflDelta P s (negState P s w) = -negState P s w :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg (negState_mem_orthogonal hw)
  have hφ : negState P s w = s⁻¹ • initState J + negRest P s w := by
    simp [negRest]
  have hx : reflInput P x (negState P s w) = s⁻¹ • initState J - negRest P s w := by
    conv_lhs => rw [hφ]
    rw [reflInput, map_add, map_smul,
      Submodule.reflection_mem_subspace_eq_self initState_mem_availSub,
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg (negRest_mem_orthogonal hw)]
    abel
  rw [walk_apply, hΔ, map_neg, hx]
  simp only [negRest]
  module

/-- `‖φ‖² = s⁻² + negSize w`. -/
theorem norm_sq_negState (w : ι → ℝ) :
    ‖negState P s w‖ ^ 2 = s⁻¹ ^ 2 + P.negSize w := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [negState, Fintype.sum_option, SpanProgram.negSize]

end WitnessStates

/-! ## Section 3: The averaged walk and its acceptance probability -/

section Averaging

variable {V α ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq α]
variable {P : SpanProgram ℝ V α ι J} {s : ℝ} {x : V → α}

/-- `U^(t+1) z = U^t (U z)`. -/
theorem pow_succ_apply' (U : Space J ≃ₗᵢ[ℝ] Space J) (t : ℕ) (z : Space J) :
    (U ^ (t + 1)) z = (U ^ t) (U z) := by
  rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply]

/-- **Telescoping**: `∑_{t < T} U^t (z - U z) = z - U^T z`. -/
theorem sum_pow_sub (U : Space J ≃ₗᵢ[ℝ] Space J) (z : Space J) (T : ℕ) :
    ∑ t ∈ range T, (U ^ t) (z - U z) = z - (U ^ T) z := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ, ih, map_sub, ← pow_succ_apply']; abel

/-- Overlaps with a fixed vector of `U` are invariant under the powers of `U`. -/
theorem inner_pow_of_fixed (U : Space J ≃ₗᵢ[ℝ] Space J) {ψ : Space J} (hψ : U ψ = ψ)
    (z : Space J) (t : ℕ) : inner ℝ ψ ((U ^ t) z) = inner ℝ ψ z := by
  induction t generalizing z with
  | zero => simp
  | succ t ih =>
    rw [pow_succ_apply', ih]
    conv_lhs => rw [← hψ]
    exact U.inner_map_map ψ z

/-- The unnormalized averaged state `∑_{t < T} U_x^t |0⟩`. -/
noncomputable def sumState (P : SpanProgram ℝ V α ι J) (s : ℝ) (x : V → α) (T : ℕ) : Space J :=
  ∑ t ∈ range T, (walk P s x ^ t) (initState J)

/-- The acceptance probability `‖(1/T) ∑_{t < T} U_x^t |0⟩‖²`. It is the probability of
measuring the control register back in its uniform state `(1/√T) ∑_t |t⟩` after preparing
`|0⟩ ⊗ (1/√T) ∑_t |t⟩` and applying `U_x^t` controlled on `|t⟩`; the controlled powers use
`T - 1` applications of `U_x`, each containing one query `R_x`. -/
noncomputable def accProb (P : SpanProgram ℝ V α ι J) (s : ℝ) (x : V → α) (T : ℕ) : ℝ :=
  ‖(T : ℝ)⁻¹ • sumState P s x T‖ ^ 2

/-- `accProb = ‖∑_{t < T} U_x^t |0⟩‖² / T²`. -/
theorem accProb_eq (T : ℕ) : accProb P s x T = ‖sumState P s x T‖ ^ 2 / T ^ 2 := by
  rw [accProb, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, div_eq_inv_mul]

/-- **Acceptance on `1`-inputs.** The averaged state keeps overlap `s` with the `1`-eigenvector
`ψ`, so `accProb ≥ s² / (s² + posSize w)`. -/
theorem accProb_ge (hs : 0 < s) {w : J → ℝ} (hw : P.IsPosWitness x w) {T : ℕ} (hT : 0 < T) :
    s ^ 2 / (s ^ 2 + SpanProgram.posSize w) ≤ accProb P s x T := by
  have hfix := walk_posState hs.ne' hw
  have hin : inner ℝ (posState s w) (sumState P s x T) = T * s := by
    rw [sumState, inner_sum]
    simp_rw [inner_pow_of_fixed _ hfix, inner_posState_init]
    simp
  have hcs := real_inner_le_norm (posState s w) (sumState P s x T)
  rw [hin] at hcs
  have hTs : 0 ≤ (T : ℝ) * s := by positivity
  have hsq : ((T : ℝ) * s) ^ 2 ≤ ‖posState s w‖ ^ 2 * ‖sumState P s x T‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hTs hcs 2
  rw [norm_sq_posState] at hsq
  have hp : 0 < s ^ 2 + SpanProgram.posSize w :=
    add_pos_of_pos_of_nonneg (pow_pos hs 2) (SpanProgram.posSize_nonneg w)
  have hT2 : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  rw [accProb_eq, div_le_div_iff₀ hp hT2]
  nlinarith [hsq]

/-- **Rejection on `0`-inputs.** Since `|0⟩ = (s/2)(φ - U_x φ)`, the averaged state telescopes
to `(s/2)(φ - U_x^T φ)`, so `accProb ≤ (1 + s² negSize w') / T²`. -/
theorem accProb_le (hs : 0 < s) {w : ι → ℝ} (hw : P.IsNegWitness x w) (T : ℕ) :
    accProb P s x T ≤ (1 + s ^ 2 * P.negSize w) / T ^ 2 := by
  set φ := negState P s w with hφ
  have he : initState J = (s / 2) • (φ - walk P s x φ) := by
    rw [hφ, negState_sub_walk hw, smul_smul]
    have : s / 2 * (2 * s⁻¹) = 1 := by field_simp
    rw [this, one_smul]
  have hS : sumState P s x T = (s / 2) • (φ - (walk P s x ^ T) φ) := by
    rw [sumState]
    simp_rw [he, map_smul]
    rw [← Finset.smul_sum, sum_pow_sub]
  have hnorm : ‖sumState P s x T‖ ≤ s * ‖φ‖ := by
    rw [hS, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc s / 2 * ‖φ - (walk P s x ^ T) φ‖ ≤ s / 2 * (‖φ‖ + ‖(walk P s x ^ T) φ‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = s * ‖φ‖ := by rw [LinearIsometryEquiv.norm_map]; ring
  have hsq : ‖sumState P s x T‖ ^ 2 ≤ 1 + s ^ 2 * P.negSize w := by
    calc ‖sumState P s x T‖ ^ 2 ≤ (s * ‖φ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = s ^ 2 * ‖φ‖ ^ 2 := by ring
      _ = 1 + s ^ 2 * P.negSize w := by
          rw [hφ, norm_sq_negState]; field_simp
  rw [accProb_eq]
  exact div_le_div_of_nonneg_right hsq (by positivity)

end Averaging

/-! ## Section 4: Bounded-error query algorithms from span programs -/

section MainTheorem

variable {V α ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq α]

/-- The scale `s = √(3 W)` used by the algorithm for witness size `W`. -/
noncomputable def scaleOf (W : ℝ) : ℝ := Real.sqrt (3 * W)

/-- **Reichardt's two-reflections algorithm decides `f` with error at most `1/4`.** If `P`
computes `f` with witness size `W > 0`, then for every `T` with `T² ≥ 4 + 12 W²` the averaged
walk with scale `√(3W)` accepts every `1`-input with probability `≥ 3/4` and every `0`-input with
probability `≤ 1/4`. -/
theorem reflection_algorithm_correct {P : SpanProgram ℝ V α ι J} {f : (V → α) → Bool} {W : ℝ}
    (hW : 0 < W) (hP : P.ComputesWithin f W W) {T : ℕ} (hT : 4 + 12 * W ^ 2 ≤ (T : ℝ) ^ 2)
    (x : V → α) :
    (f x = true → 3 / 4 ≤ accProb P (scaleOf W) x T) ∧
      (f x = false → accProb P (scaleOf W) x T ≤ 1 / 4) := by
  have hs : 0 < scaleOf W := Real.sqrt_pos.2 (by positivity)
  have hs2 : scaleOf W ^ 2 = 3 * W := Real.sq_sqrt (by positivity)
  have hT2 : (0 : ℝ) < (T : ℝ) ^ 2 := by nlinarith [sq_nonneg W]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨w, hw, hsz⟩ := (hP x).1 hx
    have hT0 : 0 < T := by
      rcases Nat.eq_zero_or_pos T with h | h
      · subst h; simp at hT2
      · exact h
    refine le_trans ?_ (accProb_ge hs hw hT0)
    rw [hs2, le_div_iff₀ (by linarith [SpanProgram.posSize_nonneg w])]
    linarith
  · obtain ⟨w, hw, hsz⟩ := (hP x).2 hx
    refine (accProb_le hs hw T).trans ?_
    rw [hs2, div_le_iff₀ hT2]
    nlinarith [mul_le_mul_of_nonneg_left hsz (by positivity : (0 : ℝ) ≤ 3 * W)]

/-- **`Q(f) = O(wsize)`.** A span program of witness size `W > 0` yields a bounded-error
algorithm whose averaged walk has length `T ≤ 4 W + 8`, hence uses fewer than `4 W + 8`
queries. -/
theorem reflection_algorithm_query_bound {P : SpanProgram ℝ V α ι J} {f : (V → α) → Bool}
    {W : ℝ} (hW : 0 < W) (hP : P.ComputesWithin f W W) :
    ∃ T : ℕ, (T : ℝ) ≤ 4 * W + 8 ∧ ∀ x,
      (f x = true → 3 / 4 ≤ accProb P (scaleOf W) x T) ∧
        (f x = false → accProb P (scaleOf W) x T ≤ 1 / 4) := by
  refine ⟨4 * (⌈W⌉₊ + 1), ?_, reflection_algorithm_correct hW hP ?_⟩
  · push_cast
    have := Nat.ceil_lt_add_one hW.le
    linarith
  · push_cast
    have hc := Nat.le_ceil W
    nlinarith [mul_le_mul hc hc hW.le (le_trans hW.le hc)]

/-- **Dual adversary solutions give query algorithms** (Boolean inputs). A real dual adversary
solution with objective `W > 0` yields, through the span program `ofDual f u`, a bounded-error
algorithm with walk length `T ≤ 4 W + 8`. -/
theorem query_algorithm_of_dual {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    {f : (V → Bool) → Bool} {u : (V → Bool) → V → K → ℝ} {W : ℝ} (hW : 0 < W)
    (hu : DualWithin f u W W) :
    ∃ T : ℕ, (T : ℝ) ≤ 4 * W + 8 ∧ ∀ x,
      (f x = true → 3 / 4 ≤ accProb (ofDual f u) (scaleOf W) x T) ∧
        (f x = false → accProb (ofDual f u) (scaleOf W) x T ≤ 1 / 4) :=
  reflection_algorithm_query_bound hW (computesWithin_ofDual hu)

/-- **The two-sided span-program characterization.** For a real span program `P` computing
`f` with witness size `W > 0`: every negative-weight adversary certificate for `f` has ratio at
most `W`, and the two-reflections algorithm decides `f` with error `≤ 1/4` using a walk of
length `≤ 4 W + 8`. So the adversary lower bound and the algorithm's cost are governed by the
same quantity `W`. -/
theorem adversary_and_algorithm {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype α] {P : SpanProgram ℝ V α ι J} {f : (V → α) → Bool} {W : ℝ} (hW : 0 < W)
    (hP : P.ComputesWithin f W W) :
    (∀ r, AdvLowerBound f r → r ≤ W) ∧
      ∃ T : ℕ, (T : ℝ) ≤ 4 * W + 8 ∧ ∀ x,
        (f x = true → 3 / 4 ≤ accProb P (scaleOf W) x T) ∧
          (f x = false → accProb P (scaleOf W) x T ≤ 1 / 4) :=
  ⟨fun _ hr => hr.le_wsize_real hP, reflection_algorithm_query_bound hW hP⟩

end MainTheorem

/-! ## Section 5: Concrete reflections for `OR₂`, `AND₂`, and `MAJ₃` -/

section Concrete

open Matrix

/-- `3 R_Δ` for the `OR₂` program (target `1`, columns `1, 1`): `3 I - 2 J`. -/
def orTwoRefl : Matrix (Fin 3) (Fin 3) ℤ := !![1, -2, -2; -2, 1, -2; -2, -2, 1]

/-- `3 R_Δ` for the `AND₂` program (target `(1,1)`, columns `e₁, e₂`). -/
def andTwoRefl : Matrix (Fin 3) (Fin 3) ℤ := !![-1, -2, -2; -2, -1, 2; -2, 2, -1]

/-- `3 R_Δ` for the `MAJ₃` program (target `(1,1)`, columns `e₁, e₂, e₁ - e₂`). -/
def majThreeRefl : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, -2, -2, 0; -2, 1, 0, -2; -2, 0, 1, 2; 0, -2, 2, -1]

/-- **`OR₂`.** `(3 R_Δ)² = 9 I`; on input `10` the witness state `(1, -1, 0)` is fixed by
`R_x R_Δ` (`R_x = diag(1, 1, -1)`); on input `00` the negative witness state `φ = (1, 1, 1)`
satisfies `3 φ - R_x (3 R_Δ) φ = 6 |0⟩` (`R_x = diag(1, -1, -1)`), the identity
`φ - U_x φ = 2 |0⟩`. -/
theorem orTwo_reflections :
    orTwoRefl * orTwoRefl = 9 • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
      (diagonal ![1, 1, -1] *ᵥ (orTwoRefl *ᵥ ![1, -1, 0]) = 3 • ![1, -1, 0]) ∧
      (3 • ![1, 1, 1] - diagonal ![1, -1, -1] *ᵥ (orTwoRefl *ᵥ ![1, 1, 1]) =
        (![6, 0, 0] : Fin 3 → ℤ)) := by
  decide

/-- **`AND₂`.** `(3 R_Δ)² = 9 I`; on input `11` the witness state `(1, -1, -1)` is fixed; on
input `01` (negative witness `(1, 0)`) the state `φ = (1, 1, 0)` telescopes to `2 |0⟩`. -/
theorem andTwo_reflections :
    andTwoRefl * andTwoRefl = 9 • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
      (diagonal ![1, 1, 1] *ᵥ (andTwoRefl *ᵥ ![1, -1, -1]) = 3 • ![1, -1, -1]) ∧
      (3 • ![1, 1, 0] - diagonal ![1, -1, 1] *ᵥ (andTwoRefl *ᵥ ![1, 1, 0]) =
        (![6, 0, 0] : Fin 3 → ℤ)) := by
  decide

/-- **`MAJ₃`.** `(3 R_Δ)² = 9 I`; on input `110` the witness state `(1, -1, -1, 0)` and on input
`101` the witness state `(1, -2, 0, 1)` are fixed; on input `100` (negative witness `(0, 1)`)
the state `φ = (1, 0, 1, -1)` telescopes to `2 |0⟩`. -/
theorem majThree_reflections :
    majThreeRefl * majThreeRefl = 9 • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
      (diagonal ![1, 1, 1, -1] *ᵥ (majThreeRefl *ᵥ ![1, -1, -1, 0]) = 3 • ![1, -1, -1, 0]) ∧
      (diagonal ![1, 1, -1, 1] *ᵥ (majThreeRefl *ᵥ ![1, -2, 0, 1]) = 3 • ![1, -2, 0, 1]) ∧
      (3 • ![1, 0, 1, -1] - diagonal ![1, 1, -1, -1] *ᵥ (majThreeRefl *ᵥ ![1, 0, 1, -1]) =
        (![6, 0, 0, 0] : Fin 4 → ℤ)) := by
  decide

end Concrete

end PNP.ReichardtTwoReflectionsUpperBound
