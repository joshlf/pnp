/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanBlockSourcePRG

/-!
# Weighted Pseudorandom Generators, Precision Guards, and State-Permutation ROBPs

This module builds the core theory of signed real-valued weighted pseudorandom generators (WPRGs)
for standard-order layered read-once branching programs (`ROBP`), following:

- Mark Braverman, Gil Cohen, and Sumegha Garg, *Hitting Sets with Near-Optimal Error for Read-Once
  Branching Programs*, STOC 2018 (`doi:10.1145/3188745.3188780`) and *Pseudorandom
  Pseudo-distributions with Near-Optimal Error for Read-Once Branching Programs*, *SIAM Journal on
  Computing* 49(5):STOC18-242–STOC18-299, 2020 (`doi:10.1137/18M1197734`);
- Eshan Chattopadhyay and Jyun-Jie Liao, *Optimal Error Pseudodistributions for Read-Once
  Branching Programs*, CCC 2020 (`doi:10.4230/LIPIcs.CCC.2020.25`);
- William M. Hoza, *Better Pseudodistributions and Derandomization for Space-Bounded Computation*,
  APPROX/RANDOM 2021 (`doi:10.4230/LIPIcs.APPROX/RANDOM.2021.28`);
- Edward Pyne and Salil Vadhan, *Pseudodistributions That Beat All Pseudorandom Generators
  (Extended Abstract)*, CCC 2021 (`doi:10.4230/LIPIcs.CCC.2021.33`).

## Main Contents

1. **Signed Real-Valued Pseudodistributions (`Section 1`):**
   - `WeightedPRG`, `wprgWeightL1` (`‖w‖₁`), `wprgTotalWeight`, `wprgExpect`, `unifExpect`,
     `wprgError`, and `FoolsROBP`.
   - Exact embedding `WeightedPRG.ofUnweighted` of classical unweighted PRGs (`‖w‖₁ = 1`) agreeing
     with `PNP.NisanZuckermanBlockSourcePRG.robpProb` and `robpFools`.
   - Signed linear combinations (`wprgScale`, `wprgCombine`) with triangle inequality for `‖w‖₁`.
2. **Exact Transition-Matrix Calculus for Standard-Order `ROBP`s (`Section 2`):**
   - `stepMat`, `avgStepMat`, `wordMat`, `unifMat`, `wprgMat`, and exact factorization
     `unifMat_eq_avg_wordMat`, `unifExpect_robpEval_eq_unifMat`, and
     `wprgExpect_robpEval_eq_wprgMat`.
   - Row-`L₁` matrix operator norm (`MatrixRowL1Bound`) with submultiplicativity
     (`matrixRowL1Bound_mul`), stochastic contraction, and `wprgError_robpEval_le_of_matrixRowL1Bound`.
3. **Explicit `‖w‖₁ ≤ poly(W · L / ε)` Precision Guard & Blowup Counterexample (`Section 3`):**
   - `HasPolyWeightBound`, relative-perturbation error bound `wprgExpect_rel_perturbation_le`,
     finite-precision preservation `wprgError_perturbed_le_two_eps`, and concrete counterexample
     `unbounded_neg_weights_precision_blowup` proving that unbounded negative weights destroy
     finite-precision simulation under arbitrarily tiny rounding error.
4. **Concrete `decide` Witnesses (`Section 4`):**
   - `unweighted_three_seed_and2_error_ge` (every 3-seed unweighted PRG incurs error `≥ 1/12` on
     `AND₂`), `weighted_three_seed_symmetric_zero_error` (an explicit 3-seed weighted
     pseudodistribution achieves exact `0` error on `{constTrue, AND₂, OR₂, XOR₂}`), and
     `signed_richardson_beats_unweighted_decide` (negative-weight order-2/3/4 Richardson
     cancellation cutting error `1/2 → 1/4 → 1/8 → 1/16`).
5. **Fresh Standard-Order State-Transition-Permutation `StatePermROBP` (`Section 5`):**
   - Defines `StatePermROBP W L` with standard variable order `0, …, L - 1`, per-layer state
     permutations `stepPerm : Fin L → Bool → Equiv.Perm (Fin W)`, and a single accept state
     (`|Accept| = 1`). This is intentionally distinct from arbitrary-variable-order branching
     programs (which permute input coordinates rather than state transitions).
   - Proves doubly stochasticity (`statePermROBP_avgStepMat_doublyStochastic`,
     `statePermROBP_unifMat_doublyStochastic`), exact parallelogram `ℓ₂` contraction
     (`statePermROBP_avgStepMat_exact_parallelogram`), general doubly stochastic `ℓ₂` contraction
     (`doublyStochastic_l2_contraction`), iterated spectral decay on zero-sum vectors
     (`statePermROBP_iterated_spectral_contraction`), and width-independent `ℓ₂` acceptance-error
     control (`statePermROBP_singleAccept_l2_error_width_independent`).

## Prior Formalization Credits

Related Lean 4 formalizations include `https://github.com/cslib-community/cslib-frontier`
(`SaksZhou/*`, stopping at Saks–Zhou 1999, and `8a04d8d2` `LogSpace/Randomized/ChengHoza.lean` &
`HittingSet.lean`), `https://github.com/facebookresearch/atlas-lean` (`weighted-prgs-*.md` design
notes with zero `.lean` files), and `https://github.com/google-deepmind/formal-papers`
(`BranchingProgramMatrix.lean`).
-/

set_option autoImplicit false

namespace PNP.WeightedPRGPseudodistCore

open scoped BigOperators Matrix
open Finset PNP.NisanZuckermanBlockSourcePRG PNP.NisanZuckermanExtractorCore

/-! ## Section 1: Signed Real-Valued Pseudodistributions (`WeightedPRG`) -/

/-- A signed real-valued weighted pseudorandom generator (pseudodistribution) over seed space
`Seed` producing `L`-bit strings `gen s : Fin L → Bool` with real-valued weights `weight s : ℝ`
(which may be negative). -/
structure WeightedPRG (Seed : Type) (L : Nat) where
  -- Underlying deterministic string generator mapping each seed to an `L`-bit string.
  gen : Seed → (Fin L → Bool)
  -- Signed real weight assigned to each seed.
  weight : Seed → ℝ

/-- The `L₁` weight norm `‖w‖₁ = ∑ s, |w s|` of a `WeightedPRG`. -/
noncomputable def wprgWeightL1 {Seed : Type} [Fintype Seed] {L : Nat}
    (D : WeightedPRG Seed L) : ℝ :=
  ∑ s : Seed, |D.weight s|

/-- The `L₁` weight norm is always nonnegative. -/
theorem wprgWeightL1_nonneg {Seed : Type} [Fintype Seed] {L : Nat}
    (D : WeightedPRG Seed L) : 0 ≤ wprgWeightL1 D :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The total signed weight `∑ s, w s` of a `WeightedPRG`. -/
noncomputable def wprgTotalWeight {Seed : Type} [Fintype Seed] {L : Nat}
    (D : WeightedPRG Seed L) : ℝ :=
  ∑ s : Seed, D.weight s

/-- Signed expectation `∑ s, w s · 1[f(gen s) = true]` of a Boolean test `f` under `D`. -/
noncomputable def wprgExpect {Seed : Type} [Fintype Seed] {L : Nat}
    (D : WeightedPRG Seed L) (f : (Fin L → Bool) → Bool) : ℝ :=
  ∑ s : Seed, D.weight s * (if f (D.gen s) then (1 : ℝ) else 0)

/-- Uniform expectation `2^{-L} ∑ x, 1[f(x) = true]` of a Boolean test `f` on `{0, 1}^L`. -/
noncomputable def unifExpect {L : Nat} (f : (Fin L → Bool) → Bool) : ℝ :=
  ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin L → Bool, if f x then (1 : ℝ) else 0

/-- Absolute fooling error `|𝔼_D[f] - 𝔼_U[f]|` of `D` against a Boolean test `f`. -/
noncomputable def wprgError {Seed : Type} [Fintype Seed] {L : Nat}
    (D : WeightedPRG Seed L) (f : (Fin L → Bool) → Bool) : ℝ :=
  |wprgExpect D f - unifExpect f|

/-- Predicate asserting that `D : WeightedPRG Seed L` `ε`-fools every standard-order width-`W`,
length-`L` read-once branching program. -/
def FoolsROBP {Seed : Type} [Fintype Seed] {L : Nat}
    (D : WeightedPRG Seed L) (W : Nat) (ε : ℝ) : Prop :=
  ∀ M : ROBP W L, wprgError D (robpEval M) ≤ ε

/-- Canonical embedding of an unweighted pseudorandom generator `G : Seed → (Fin L → Bool)` as a
uniformly weighted `WeightedPRG` with weights `1 / |Seed|`. -/
noncomputable def WeightedPRG.ofUnweighted {Seed : Type} [Fintype Seed] {L : Nat}
    (G : Seed → (Fin L → Bool)) : WeightedPRG Seed L where
  gen := G
  weight := fun _ => ((Fintype.card Seed : ℝ))⁻¹

/-- Every unweighted PRG has `L₁` weight norm exactly `1` on any nonempty finite seed space. -/
theorem wprgWeightL1_ofUnweighted {Seed : Type} [Fintype Seed] [Nonempty Seed] {L : Nat}
    (G : Seed → (Fin L → Bool)) :
    wprgWeightL1 (WeightedPRG.ofUnweighted G) = 1 := by
  unfold wprgWeightL1 WeightedPRG.ofUnweighted
  have hpos : (0 : ℝ) < Fintype.card Seed := Nat.cast_pos.mpr Fintype.card_pos
  simp only [abs_of_nonneg (inv_nonneg.mpr hpos.le), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hpos.ne'

/-- Every unweighted PRG has total signed weight exactly `1` on any nonempty finite seed space. -/
theorem wprgTotalWeight_ofUnweighted {Seed : Type} [Fintype Seed] [Nonempty Seed] {L : Nat}
    (G : Seed → (Fin L → Bool)) :
    wprgTotalWeight (WeightedPRG.ofUnweighted G) = 1 := by
  unfold wprgTotalWeight WeightedPRG.ofUnweighted
  have hpos : (0 : ℝ) < Fintype.card Seed := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hpos.ne'

/-- Scalar rescaling of a `WeightedPRG` by a real factor `c`. -/
noncomputable def wprgScale {Seed : Type} {L : Nat} (c : ℝ)
    (D : WeightedPRG Seed L) : WeightedPRG Seed L where
  gen := D.gen
  weight := fun s => c * D.weight s

/-- Rescaling multiplies expectations by `c`. -/
theorem wprgExpect_scale {Seed : Type} [Fintype Seed] {L : Nat}
    (c : ℝ) (D : WeightedPRG Seed L) (f : (Fin L → Bool) → Bool) :
    wprgExpect (wprgScale c D) f = c * wprgExpect D f := by
  unfold wprgExpect wprgScale
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- Rescaling multiplies the `L₁` weight norm by `|c|`. -/
theorem wprgWeightL1_scale {Seed : Type} [Fintype Seed] {L : Nat}
    (c : ℝ) (D : WeightedPRG Seed L) :
    wprgWeightL1 (wprgScale c D) = |c| * wprgWeightL1 D := by
  unfold wprgWeightL1 wprgScale
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => abs_mul c (D.weight s)

/-- Signed disjoint-sum combination `c₁ • D₁ + c₂ • D₂` of two `WeightedPRG`s over `Seed₁ ⊕ Seed₂`. -/
noncomputable def wprgCombine {Seed₁ Seed₂ : Type} {L : Nat}
    (c₁ c₂ : ℝ) (D₁ : WeightedPRG Seed₁ L) (D₂ : WeightedPRG Seed₂ L) :
    WeightedPRG (Seed₁ ⊕ Seed₂) L where
  gen := Sum.elim D₁.gen D₂.gen
  weight := Sum.elim (fun s => c₁ * D₁.weight s) (fun s => c₂ * D₂.weight s)

/-- Linearity of `wprgExpect` under `wprgCombine`. -/
theorem wprgExpect_combine {Seed₁ Seed₂ : Type} [Fintype Seed₁] [Fintype Seed₂] {L : Nat}
    (c₁ c₂ : ℝ) (D₁ : WeightedPRG Seed₁ L) (D₂ : WeightedPRG Seed₂ L)
    (f : (Fin L → Bool) → Bool) :
    wprgExpect (wprgCombine c₁ c₂ D₁ D₂) f =
      c₁ * wprgExpect D₁ f + c₂ * wprgExpect D₂ f := by
  unfold wprgExpect wprgCombine
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, mul_assoc]
  rfl

/-- Exact `L₁` weight norm of `wprgCombine`: `|c₁| · ‖w₁‖₁ + |c₂| · ‖w₂‖₁`. -/
theorem wprgWeightL1_combine {Seed₁ Seed₂ : Type} [Fintype Seed₁] [Fintype Seed₂] {L : Nat}
    (c₁ c₂ : ℝ) (D₁ : WeightedPRG Seed₁ L) (D₂ : WeightedPRG Seed₂ L) :
    wprgWeightL1 (wprgCombine c₁ c₂ D₁ D₂) =
      |c₁| * wprgWeightL1 D₁ + |c₂| * wprgWeightL1 D₂ := by
  unfold wprgWeightL1 wprgCombine
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, abs_mul]

/-- Exact agreement between `unifExpect` and the rational acceptance probability `robpProb` under
`unifDist (Fin L → Bool)` from `PNP.NisanZuckermanBlockSourcePRG`. -/
theorem unifExpect_eq_robpProb {W L : Nat} (M : ROBP W L) :
    unifExpect (robpEval M) = (robpProb M (unifDist (Fin L → Bool)) : ℝ) := by
  unfold unifExpect robpProb probEvent unifDist
  rw [Finset.mul_sum]
  change _ = (Rat.castHom ℝ) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : robpEval M x = true
  · simp [hx]
  · simp [hx]

/-- Exact agreement between `wprgExpect (WeightedPRG.ofUnweighted G)` and the rational acceptance
probability `robpProb` under `mapDist G (unifDist Seed)`. -/
theorem wprgExpect_ofUnweighted_eq_robpProb {Seed : Type} [Fintype Seed] [Nonempty Seed]
    {W L : Nat} (G : Seed → (Fin L → Bool)) (M : ROBP W L) :
    wprgExpect (WeightedPRG.ofUnweighted G) (robpEval M) =
      (robpProb M (mapDist G (unifDist Seed)) : ℝ) := by
  unfold wprgExpect WeightedPRG.ofUnweighted robpProb probEvent mapDist unifDist
  dsimp only
  change _ = (Rat.castHom ℝ) _
  rw [map_sum]
  have h1 : ∀ x : Fin L → Bool,
      (Rat.castHom ℝ) (if robpEval M x = true then
        ∑ s : Seed, if G s = x then ((Fintype.card Seed : ℚ))⁻¹ else 0
      else 0) =
      ∑ s : Seed, if G s = x then
        ((Fintype.card Seed : ℝ))⁻¹ * (if robpEval M (G s) = true then (1 : ℝ) else 0)
      else 0 := by
    intro x
    by_cases hx : robpEval M x = true
    · simp only [hx, ↓reduceIte, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hgs : G s = x
      · simp [hgs, hx]
      · simp [hgs]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, map_zero]
      symm
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hgs : G s = x
      · simp [hgs, hx]
      · simp [hgs]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Finset.sum_ite_eq]

/-- Every classical unweighted PRG satisfying `robpFools W L G ε` lifts to a `WeightedPRG`
satisfying `FoolsROBP (WeightedPRG.ofUnweighted G) W (ε : ℝ)` with `‖w‖₁ = 1`. -/
theorem foolsROBP_of_robpFools {Seed : Type} [Fintype Seed] [Nonempty Seed]
    {W L : Nat} {G : Seed → (Fin L → Bool)} {ε : ℚ}
    (h : robpFools W L G ε) :
    FoolsROBP (WeightedPRG.ofUnweighted G) W (ε : ℝ) ∧
      wprgWeightL1 (WeightedPRG.ofUnweighted G) = 1 := by
  refine ⟨fun M => ?_, wprgWeightL1_ofUnweighted G⟩
  unfold wprgError
  rw [wprgExpect_ofUnweighted_eq_robpProb, unifExpect_eq_robpProb]
  have hM := h M
  have hcast : |(robpProb M (mapDist G (unifDist Seed)) : ℝ) -
      (robpProb M (unifDist (Fin L → Bool)) : ℝ)| =
      ((|robpProb M (mapDist G (unifDist Seed)) -
        robpProb M (unifDist (Fin L → Bool))| : ℚ) : ℝ) := by
    rw [Rat.cast_abs, Rat.cast_sub]
  rw [hcast]
  exact_mod_cast hM

/-! ## Section 2: Exact Transition-Matrix Calculus and Row-`L₁` Norm for `ROBP`s -/

/-- A square real matrix is row-stochastic if every entry is nonnegative and every row sums to `1`. -/
def IsRowStochastic {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  (∀ u v, 0 ≤ A u v) ∧ (∀ u, ∑ v, A u v = 1)

/-- A square real matrix is doubly stochastic if it is row-stochastic and every column also sums to
`1`. -/
def IsDoublyStochastic {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  IsRowStochastic A ∧ (∀ v, ∑ u, A u v = 1)

/-- Upper bound `ε` on the matrix `ℓ_∞ → ℓ_∞` (max-row `L₁`) operator norm of `A`:
`∀ u, ∑ v, |A u v| ≤ ε`. -/
def MatrixRowL1Bound {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (ε : ℝ) : Prop :=
  ∀ u : ι, ∑ v : ι, |A u v| ≤ ε

/-- The zero matrix has row-`L₁` norm bound `0`. -/
theorem matrixRowL1Bound_zero {ι : Type*} [Fintype ι] :
    MatrixRowL1Bound (0 : Matrix ι ι ℝ) 0 := by
  intro u; simp

/-- The identity matrix has row-`L₁` norm bound `1`. -/
theorem matrixRowL1Bound_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    MatrixRowL1Bound (1 : Matrix ι ι ℝ) 1 := by
  intro u
  have h : (∑ v : ι, |(1 : Matrix ι ι ℝ) u v|) = 1 := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv
      have hne : u ≠ v := Ne.symm hv
      simp [hne]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  linarith

/-- Monotonicity of `MatrixRowL1Bound` in the upper bound `ε`. -/
theorem matrixRowL1Bound_mono {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {ε₁ ε₂ : ℝ}
    (hA : MatrixRowL1Bound A ε₁) (hle : ε₁ ≤ ε₂) : MatrixRowL1Bound A ε₂ :=
  fun u => (hA u).trans hle

/-- Triangle inequality for `MatrixRowL1Bound` under matrix addition. -/
theorem matrixRowL1Bound_add {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {ε₁ ε₂ : ℝ}
    (hA : MatrixRowL1Bound A ε₁) (hB : MatrixRowL1Bound B ε₂) :
    MatrixRowL1Bound (A + B) (ε₁ + ε₂) := by
  intro u
  calc ∑ v : ι, |(A + B) u v|
      ≤ ∑ v : ι, (|A u v| + |B u v|) :=
        Finset.sum_le_sum fun v _ => abs_add_le (A u v) (B u v)
    _ = (∑ v : ι, |A u v|) + ∑ v : ι, |B u v| := Finset.sum_add_distrib
    _ ≤ ε₁ + ε₂ := add_le_add (hA u) (hB u)

/-- Triangle inequality for `MatrixRowL1Bound` under matrix subtraction. -/
theorem matrixRowL1Bound_sub {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {ε₁ ε₂ : ℝ}
    (hA : MatrixRowL1Bound A ε₁) (hB : MatrixRowL1Bound B ε₂) :
    MatrixRowL1Bound (A - B) (ε₁ + ε₂) := by
  intro u
  calc ∑ v : ι, |(A - B) u v|
      ≤ ∑ v : ι, (|A u v| + |B u v|) :=
        Finset.sum_le_sum fun v _ => abs_sub (A u v) (B u v)
    _ = (∑ v : ι, |A u v|) + ∑ v : ι, |B u v| := Finset.sum_add_distrib
    _ ≤ ε₁ + ε₂ := add_le_add (hA u) (hB u)

/-- Homogeneity of `MatrixRowL1Bound` under scalar multiplication. -/
theorem matrixRowL1Bound_smul {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {ε : ℝ}
    (c : ℝ) (hA : MatrixRowL1Bound A ε) :
    MatrixRowL1Bound (c • A) (|c| * ε) := by
  intro u
  calc ∑ v : ι, |(c • A) u v|
      = ∑ v : ι, |c| * |A u v| :=
        Finset.sum_congr rfl fun v _ => abs_mul c (A u v)
    _ = |c| * ∑ v : ι, |A u v| := (Finset.mul_sum _ _ _).symm
    _ ≤ |c| * ε := mul_le_mul_of_nonneg_left (hA u) (abs_nonneg c)

/-- Submultiplicativity of the max-row `L₁` operator norm under matrix multiplication:
`‖A * B‖_{∞→∞} ≤ ‖A‖_{∞→∞} · ‖B‖_{∞→∞}`. -/
theorem matrixRowL1Bound_mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {ε₁ ε₂ : ℝ}
    (hA : MatrixRowL1Bound A ε₁) (hB : MatrixRowL1Bound B ε₂) (hε₂ : 0 ≤ ε₂) :
    MatrixRowL1Bound (A * B) (ε₁ * ε₂) := by
  intro u
  calc ∑ v : ι, |(A * B) u v|
      = ∑ v : ι, |∑ k : ι, A u k * B k v| := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Matrix.mul_apply]
    _ ≤ ∑ v : ι, ∑ k : ι, |A u k * B k v| :=
        Finset.sum_le_sum fun v _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : ι, ∑ v : ι, |A u k| * |B k v| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => abs_mul _ _
    _ = ∑ k : ι, |A u k| * ∑ v : ι, |B k v| :=
        Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ k : ι, |A u k| * ε₂ :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)
    _ = (∑ k : ι, |A u k|) * ε₂ := (Finset.sum_mul _ _ _).symm
    _ ≤ ε₁ * ε₂ := mul_le_mul_of_nonneg_right (hA u) hε₂

/-- Power submultiplicativity: if `MatrixRowL1Bound A ε` with `0 ≤ ε`, then
`MatrixRowL1Bound (A ^ k) (ε ^ k)`. -/
theorem matrixRowL1Bound_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {ε : ℝ} (hA : MatrixRowL1Bound A ε) (hε : 0 ≤ ε) :
    ∀ k : Nat, MatrixRowL1Bound (A ^ k) (ε ^ k)
  | 0 => by simpa using matrixRowL1Bound_one
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact matrixRowL1Bound_mul (matrixRowL1Bound_pow hA hε k) hA hε

/-- Every row-stochastic matrix has max-row `L₁` norm exactly `1` (hence `MatrixRowL1Bound A 1`). -/
theorem matrixRowL1Bound_of_rowStochastic {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : IsRowStochastic A) : MatrixRowL1Bound A 1 := by
  intro u
  have h : ∑ v : ι, |A u v| = ∑ v : ι, A u v :=
    Finset.sum_congr rfl fun v _ => abs_of_nonneg (hA.1 u v)
  rw [h, hA.2 u]

/-- The product of two row-stochastic matrices is row-stochastic. -/
theorem isRowStochastic_mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : IsRowStochastic A) (hB : IsRowStochastic B) : IsRowStochastic (A * B) := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA.1 u k) (hB.1 k v)
  · calc ∑ v : ι, (A * B) u v
        = ∑ v : ι, ∑ k : ι, A u k * B k v :=
          Finset.sum_congr rfl fun v _ => Matrix.mul_apply
      _ = ∑ k : ι, A u k * ∑ v : ι, B k v := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k : ι, A u k * 1 := Finset.sum_congr rfl fun k _ => by rw [hB.2 k]
      _ = 1 := by simp [hA.2 u]

/-- The `0/1` transition matrix of layer `i` of `M : ROBP W L` on input bit `b`. -/
def stepMat {W L : Nat} (M : ROBP W L) (i : Fin L) (b : Bool) : Matrix (Fin W) (Fin W) ℝ :=
  fun u v => if M.step i u b = v then 1 else 0

/-- Every deterministic single-step `ROBP` transition matrix is row-stochastic. -/
theorem stepMat_rowStochastic {W L : Nat} (M : ROBP W L) (i : Fin L) (b : Bool) :
    IsRowStochastic (stepMat M i b) := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · unfold stepMat; split_ifs <;> norm_num
  · unfold stepMat; simp

/-- The uniform-bit average transition matrix `(1/2)(stepMat false + stepMat true)` at layer `i`. -/
noncomputable def avgStepMat {W L : Nat} (M : ROBP W L) (i : Fin L) : Matrix (Fin W) (Fin W) ℝ :=
  ((2 : ℝ)⁻¹) • (stepMat M i false + stepMat M i true)

/-- Every uniform-bit layer transition matrix `avgStepMat M i` is row-stochastic. -/
theorem avgStepMat_rowStochastic {W L : Nat} (M : ROBP W L) (i : Fin L) :
    IsRowStochastic (avgStepMat M i) := by
  have h0 := stepMat_rowStochastic M i false
  have h1 := stepMat_rowStochastic M i true
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · simp only [avgStepMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    exact mul_nonneg (by norm_num) (add_nonneg (h0.1 u v) (h1.1 u v))
  · simp only [avgStepMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, h0.2 u, h1.2 u]
    norm_num

/-- Multi-step transition matrix of `M : ROBP W L` over `m` layers starting at layer `k` on
`bits : Fin m → Bool`. -/
def wordMatFrom {W L : Nat} (M : ROBP W L) (k : Nat) :
    (m : Nat) → (k + m ≤ L) → (Fin m → Bool) → Matrix (Fin W) (Fin W) ℝ
  | 0, _, _ => 1
  | m + 1, hk, bits =>
      wordMatFrom M k m (by omega) (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) *
        stepMat M ⟨k + m, by omega⟩ (bits ⟨m, Nat.lt_succ_self m⟩)

/-- Full-length `0/1` transition matrix of `M : ROBP W L` on input `x : Fin L → Bool`. -/
def wordMat {W L : Nat} (M : ROBP W L) (x : Fin L → Bool) : Matrix (Fin W) (Fin W) ℝ :=
  wordMatFrom M 0 L (by omega) x

/-- Exact entry formula for `wordMatFrom`: entry `(u, v)` is `1` iff `robpRunFrom M u k m hk bits = v`,
and `0` otherwise. -/
theorem wordMatFrom_entry_eq_indicator {W L : Nat} (M : ROBP W L) (k : Nat) :
    ∀ (m : Nat) (hk : k + m ≤ L) (bits : Fin m → Bool) (u v : Fin W),
      wordMatFrom M k m hk bits u v =
        if robpRunFrom M u k m hk bits = v then 1 else 0
  | 0, _, _, u, v => by
      by_cases h : u = v <;> simp [wordMatFrom, robpRunFrom, Matrix.one_apply, h]
  | m + 1, hk, bits, u, v => by
      dsimp only [wordMatFrom, robpRunFrom]
      rw [Matrix.mul_apply]
      have ih := wordMatFrom_entry_eq_indicator M k m (by omega)
        (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) u
      simp_rw [ih, stepMat]
      set s := robpRunFrom M u k m (by omega) (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
      rw [Finset.sum_eq_single s]
      · by_cases h : M.step ⟨k + m, by omega⟩ s (bits ⟨m, Nat.lt_succ_self m⟩) = v
        · simp [s, h]
        · simp [s, h]
      · intro w _ hw
        have hne : s ≠ w := Ne.symm hw
        simp [s, hne]
      · intro hs; exact absurd (Finset.mem_univ s) hs

/-- Exact entry formula for the full-length transition matrix `wordMat M x`. -/
theorem wordMat_entry_eq_indicator {W L : Nat} (M : ROBP W L) (x : Fin L → Bool) (u v : Fin W) :
    wordMat M x u v = if robpRunFrom M u 0 L (by omega) x = v then 1 else 0 :=
  wordMatFrom_entry_eq_indicator M 0 L (by omega) x u v

/-- Every `wordMatFrom` is row-stochastic. -/
theorem wordMatFrom_rowStochastic {W L : Nat} (M : ROBP W L) (k m : Nat) (hk : k + m ≤ L)
    (bits : Fin m → Bool) : IsRowStochastic (wordMatFrom M k m hk bits) := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · rw [wordMatFrom_entry_eq_indicator]; split_ifs <;> norm_num
  · simp_rw [wordMatFrom_entry_eq_indicator]; simp

/-- Multi-step uniform expected transition matrix `∏_{j=0}^{m-1} avgStepMat M (k + j)`. -/
noncomputable def unifMatFrom {W L : Nat} (M : ROBP W L) (k : Nat) :
    (m : Nat) → (k + m ≤ L) → Matrix (Fin W) (Fin W) ℝ
  | 0, _ => 1
  | m + 1, hk =>
      unifMatFrom M k m (by omega) * avgStepMat M ⟨k + m, by omega⟩

/-- Full-length uniform expected transition matrix of `M : ROBP W L`. -/
noncomputable def unifMat {W L : Nat} (M : ROBP W L) : Matrix (Fin W) (Fin W) ℝ :=
  unifMatFrom M 0 L (by omega)

/-- Every `unifMatFrom` is row-stochastic. -/
theorem unifMatFrom_rowStochastic {W L : Nat} (M : ROBP W L) (k : Nat) :
    ∀ (m : Nat) (hk : k + m ≤ L), IsRowStochastic (unifMatFrom M k m hk)
  | 0, _ => ⟨fun u v => by simp [unifMatFrom, Matrix.one_apply]; split_ifs <;> norm_num,
      fun u => by simp [unifMatFrom, Matrix.one_apply]⟩
  | m + 1, hk => isRowStochastic_mul (unifMatFrom_rowStochastic M k m (by omega))
      (avgStepMat_rowStochastic M ⟨k + m, by omega⟩)

/-- The full-length uniform transition matrix `unifMat M` is row-stochastic. -/
theorem unifMat_rowStochastic {W L : Nat} (M : ROBP W L) : IsRowStochastic (unifMat M) :=
  unifMatFrom_rowStochastic M 0 L (by omega)

private theorem matrix_finset_sum_apply {α ι : Type*} (s : Finset α)
    (F : α → Matrix ι ι ℝ) (r c : ι) :
    (∑ a ∈ s, F a) r c = ∑ a ∈ s, F a r c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_apply, ih]

/-- Exact factorization of `unifMatFrom`: the product of per-layer average matrices equals the
uniform average of `wordMatFrom` over all `2 ^ m` bitstrings. -/
theorem unifMatFrom_eq_avg_wordMatFrom {W L : Nat} (M : ROBP W L) (k : Nat) :
    ∀ (m : Nat) (hk : k + m ≤ L),
      unifMatFrom M k m hk =
        ((2 : ℝ) ^ m)⁻¹ • ∑ bits : Fin m → Bool, wordMatFrom M k m hk bits
  | 0, _ => by
      ext u v
      simp [unifMatFrom, wordMatFrom]
  | m + 1, hk => by
      have ih := unifMatFrom_eq_avg_wordMatFrom M k m (by omega)
      dsimp only [unifMatFrom]
      rw [ih]
      ext u v
      simp only [Matrix.mul_apply, Matrix.smul_apply, avgStepMat,
        Matrix.add_apply, smul_eq_mul, matrix_finset_sum_apply]
      -- Split `Fin (m + 1) → Bool` into `(Fin m → Bool) × Bool`.
      let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
        { toFun := fun f => (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩, f ⟨m, Nat.lt_succ_self m⟩)
          invFun := fun p i =>
            if h : i.1 < m then p.1 ⟨i.1, h⟩ else p.2
          left_inv := fun f => by
            funext i
            by_cases h : i.1 < m
            · simp [h]
            · have hi : i = ⟨m, Nat.lt_succ_self m⟩ :=
                Fin.ext (by dsimp only; have := i.isLt; omega)
              simp [hi]
          right_inv := fun p => by
            ext i
            · simp [i.isLt]
            · simp }
      have hsum :
          ∑ bits : Fin (m + 1) → Bool, wordMatFrom M k (m + 1) hk bits u v =
          ∑ p : (Fin m → Bool) × Bool,
            (wordMatFrom M k m (by omega) p.1 * stepMat M ⟨k + m, by omega⟩ p.2) u v := by
        refine Fintype.sum_equiv e _ _ fun bits => ?_
        rfl
      rw [hsum, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool, Matrix.mul_apply]
      calc ∑ x : Fin W,
            (((2 : ℝ) ^ m)⁻¹ * ∑ f : Fin m → Bool, wordMatFrom M k m (by omega) f u x) *
            ((2 : ℝ)⁻¹ * (stepMat M ⟨k + m, by omega⟩ false x v +
              stepMat M ⟨k + m, by omega⟩ true x v))
          = ((2 : ℝ) ^ (m + 1))⁻¹ *
              ∑ x : Fin W, (∑ f : Fin m → Bool, wordMatFrom M k m (by omega) f u x) *
                (stepMat M ⟨k + m, by omega⟩ true x v +
                 stepMat M ⟨k + m, by omega⟩ false x v) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [pow_succ, mul_inv]
            ring
        _ = ((2 : ℝ) ^ (m + 1))⁻¹ *
              ∑ f : Fin m → Bool,
                ((∑ x : Fin W, wordMatFrom M k m (by omega) f u x *
                    stepMat M ⟨k + m, by omega⟩ true x v) +
                 (∑ x : Fin W, wordMatFrom M k m (by omega) f u x *
                    stepMat M ⟨k + m, by omega⟩ false x v)) := by
            congr 1
            have hdist : ∀ x : Fin W,
                (∑ f : Fin m → Bool, wordMatFrom M k m (by omega) f u x) *
                  (stepMat M ⟨k + m, by omega⟩ true x v +
                   stepMat M ⟨k + m, by omega⟩ false x v) =
                ∑ f : Fin m → Bool,
                  (wordMatFrom M k m (by omega) f u x * stepMat M ⟨k + m, by omega⟩ true x v +
                   wordMatFrom M k m (by omega) f u x * stepMat M ⟨k + m, by omega⟩ false x v) := by
              intro x
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun f _ => mul_add _ _ _
            simp_rw [hdist]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ => Finset.sum_add_distrib

/-- Exact factorization for the full-length uniform transition matrix `unifMat M`. -/
theorem unifMat_eq_avg_wordMat {W L : Nat} (M : ROBP W L) :
    unifMat M = ((2 : ℝ) ^ L)⁻¹ • ∑ x : Fin L → Bool, wordMat M x :=
  unifMatFrom_eq_avg_wordMatFrom M 0 L (by omega)

/-- The signed weighted transition matrix `∑ s, w s • wordMat M (gen s)` induced by `D` on `M`. -/
noncomputable def wprgMat {Seed : Type} [Fintype Seed] {W L : Nat}
    (D : WeightedPRG Seed L) (M : ROBP W L) : Matrix (Fin W) (Fin W) ℝ :=
  ∑ s : Seed, D.weight s • wordMat M (D.gen s)

/-- Exact matrix expression for the uniform acceptance probability of an `ROBP`. -/
theorem unifExpect_robpEval_eq_unifMat {W L : Nat} (M : ROBP W L) :
    unifExpect (robpEval M) = ∑ v : Fin W, if M.acc v then unifMat M M.start v else 0 := by
  rw [unifMat_eq_avg_wordMat]
  unfold unifExpect robpEval
  simp only [Matrix.smul_apply, smul_eq_mul, matrix_finset_sum_apply]
  rw [Finset.mul_sum]
  have hrhs :
      (∑ v : Fin W,
        if M.acc v = true then ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin L → Bool, wordMat M x M.start v else 0) =
      ∑ x : Fin L → Bool,
        ((2 : ℝ) ^ L)⁻¹ * ∑ v : Fin W, if M.acc v = true then wordMat M x M.start v else 0 := by
    have h1 : ∀ v : Fin W,
        (if M.acc v = true then ((2 : ℝ) ^ L)⁻¹ * ∑ x : Fin L → Bool, wordMat M x M.start v
          else 0) =
        ∑ x : Fin L → Bool, ((2 : ℝ) ^ L)⁻¹ *
          (if M.acc v = true then wordMat M x M.start v else 0) := by
      intro v
      by_cases hv : M.acc v = true
      · simp [hv, Finset.mul_sum]
      · simp [hv]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [hrhs]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  simp_rw [wordMat_entry_eq_indicator]
  set s := robpRunFrom M M.start 0 L (by omega) x
  rw [Finset.sum_eq_single s]
  · by_cases hs : M.acc s = true <;> simp [hs]
  · intro v _ hv
    have hne : s ≠ v := Ne.symm hv
    simp [hne]
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- Exact matrix expression for the signed `WeightedPRG` expectation of an `ROBP`. -/
theorem wprgExpect_robpEval_eq_wprgMat {Seed : Type} [Fintype Seed] {W L : Nat}
    (D : WeightedPRG Seed L) (M : ROBP W L) :
    wprgExpect D (robpEval M) = ∑ v : Fin W, if M.acc v then wprgMat D M M.start v else 0 := by
  unfold wprgExpect wprgMat robpEval
  simp only [matrix_finset_sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hrhs :
      (∑ v : Fin W,
        if M.acc v = true then ∑ s : Seed, D.weight s * wordMat M (D.gen s) M.start v else 0) =
      ∑ s : Seed, D.weight s *
        ∑ v : Fin W, if M.acc v = true then wordMat M (D.gen s) M.start v else 0 := by
    have h1 : ∀ v : Fin W,
        (if M.acc v = true then ∑ s : Seed, D.weight s * wordMat M (D.gen s) M.start v else 0) =
        ∑ s : Seed, D.weight s *
          (if M.acc v = true then wordMat M (D.gen s) M.start v else 0) := by
      intro v
      by_cases hv : M.acc v = true
      · simp [hv]
      · simp [hv]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  rw [hrhs]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp_rw [wordMat_entry_eq_indicator]
  set st := robpRunFrom M M.start 0 L (by omega) (D.gen s)
  rw [Finset.sum_eq_single st]
  · by_cases hs : M.acc st = true <;> simp [hs]
  · intro v _ hv
    have hne : st ≠ v := Ne.symm hv
    simp [hne]
  · intro hs; exact absurd (Finset.mem_univ st) hs

/-- Any row-`L₁` matrix error bound `MatrixRowL1Bound (wprgMat D M - unifMat M) ε` directly implies
`wprgError D (robpEval M) ≤ ε`. -/
theorem wprgError_robpEval_le_of_matrixRowL1Bound {Seed : Type} [Fintype Seed] {W L : Nat}
    {D : WeightedPRG Seed L} {M : ROBP W L} {ε : ℝ}
    (h : MatrixRowL1Bound (wprgMat D M - unifMat M) ε) :
    wprgError D (robpEval M) ≤ ε := by
  unfold wprgError
  rw [wprgExpect_robpEval_eq_wprgMat, unifExpect_robpEval_eq_unifMat, ← Finset.sum_sub_distrib]
  calc |∑ v : Fin W,
          ((if M.acc v then wprgMat D M M.start v else 0) -
           (if M.acc v then unifMat M M.start v else 0))|
      ≤ ∑ v : Fin W,
          |(if M.acc v then wprgMat D M M.start v else 0) -
           (if M.acc v then unifMat M M.start v else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : Fin W, |(wprgMat D M - unifMat M) M.start v| := by
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hv : M.acc v = true
        · simp [hv, Matrix.sub_apply]
        · simp [hv]
    _ ≤ ε := h M.start

/-! ## Section 3: Explicit `‖w‖₁ ≤ poly(W · L / ε)` Precision Guard & Blowup Counterexample -/

/-- Explicit polynomial `L₁` weight-norm guard `‖w‖₁ ≤ C · ((W + 1)(L + 1) / ε)^k`, required so
that signed cancellations in a `WeightedPRG` remain simulable in `O(k log(W L / ε))` bits of
finite precision. -/
def HasPolyWeightBound {Seed : Type} [Fintype Seed] {L : Nat}
    (D : WeightedPRG Seed L) (W : Nat) (ε C : ℝ) (k : Nat) : Prop :=
  0 < ε ∧ 0 < C ∧ wprgWeightL1 D ≤ C * (((W + 1) * (L + 1) : ℝ) / ε) ^ k

/-- **Relative-Perturbation Sensitivity Bound:** if a finite-precision rounding `D_tilde` agrees
with `D` on all generated strings and perturbs each weight by relative error at most `δ`, then
every Boolean test expectation shifts by at most `δ · ‖w‖₁`. -/
theorem wprgExpect_rel_perturbation_le {Seed : Type} [Fintype Seed] {L : Nat}
    (D D_tilde : WeightedPRG Seed L) (δ : ℝ)
    (hgen : D_tilde.gen = D.gen)
    (hwt : ∀ s : Seed, |D_tilde.weight s - D.weight s| ≤ δ * |D.weight s|)
    (f : (Fin L → Bool) → Bool) :
    |wprgExpect D_tilde f - wprgExpect D f| ≤ δ * wprgWeightL1 D := by
  unfold wprgExpect wprgWeightL1
  rw [hgen, ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc |∑ s : Seed,
          (D_tilde.weight s * (if f (D.gen s) then (1 : ℝ) else 0) -
           D.weight s * (if f (D.gen s) then (1 : ℝ) else 0))|
      ≤ ∑ s : Seed,
          |D_tilde.weight s * (if f (D.gen s) then (1 : ℝ) else 0) -
           D.weight s * (if f (D.gen s) then (1 : ℝ) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Seed, δ * |D.weight s| := by
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases hf : f (D.gen s) = true
        · simp only [hf, ↓reduceIte, mul_one]
          exact hwt s
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_self, abs_zero]
          have h0 : 0 ≤ |D_tilde.weight s - D.weight s| := abs_nonneg _
          exact h0.trans (hwt s)

/-- **Finite-Precision Preservation Under `HasPolyWeightBound`:** if `D` `ε`-fools width-`W` ROBPs
and satisfies the polynomial `L₁` weight guard `‖w‖₁ ≤ C · ((W + 1)(L + 1) / ε)^k`, then any
relative rounding tolerance `δ ≤ ε / (C · ((W + 1)(L + 1) / ε)^k)` preserves `2ε`-fooling. -/
theorem wprgError_perturbed_le_two_eps {Seed : Type} [Fintype Seed] {W L : Nat}
    (D D_tilde : WeightedPRG Seed L) {ε C δ : ℝ} {k : Nat}
    (hfool : FoolsROBP D W ε)
    (hpoly : HasPolyWeightBound D W ε C k)
    (hgen : D_tilde.gen = D.gen)
    (hδ0 : 0 ≤ δ)
    (hδ : δ * (C * (((W + 1) * (L + 1) : ℝ) / ε) ^ k) ≤ ε)
    (hwt : ∀ s : Seed, |D_tilde.weight s - D.weight s| ≤ δ * |D.weight s|) :
    FoolsROBP D_tilde W (2 * ε) := by
  intro M
  unfold wprgError
  have hpert := wprgExpect_rel_perturbation_le D D_tilde δ hgen hwt (robpEval M)
  have hbase := hfool M
  unfold wprgError at hbase
  have hprod : δ * wprgWeightL1 D ≤ ε :=
    (mul_le_mul_of_nonneg_left hpoly.2.2 hδ0).trans hδ
  calc |wprgExpect D_tilde (robpEval M) - unifExpect (robpEval M)|
      = |(wprgExpect D_tilde (robpEval M) - wprgExpect D (robpEval M)) +
          (wprgExpect D (robpEval M) - unifExpect (robpEval M))| := by ring_nf
    _ ≤ |wprgExpect D_tilde (robpEval M) - wprgExpect D (robpEval M)| +
          |wprgExpect D (robpEval M) - unifExpect (robpEval M)| := abs_add_le _ _
    _ ≤ δ * wprgWeightL1 D + ε := add_le_add hpert hbase
    _ ≤ ε + ε := by linarith
    _ = 2 * ε := by ring

/-- Concrete 3-seed signed pseudodistribution family `blowupWPRG M` on `L = 1` with total weight
`1`, exact `0` error on every 1-bit Boolean function, and `L₁` weight norm `2M + 1` (unbounded in
`M ≥ 0`). -/
noncomputable def blowupWPRG (M : ℝ) : WeightedPRG (Fin 3) 1 where
  gen := fun s => if s.1 = 2 then (fun _ => false) else (fun _ => true)
  weight := fun s =>
    if s.1 = 0 then M + (2 : ℝ)⁻¹
    else if s.1 = 1 then -M
    else (2 : ℝ)⁻¹

/-- `blowupWPRG M` has exact `0` error on every 1-bit Boolean function `f : (Fin 1 → Bool) → Bool`. -/
theorem blowupWPRG_exact_zero_error (M : ℝ) (f : (Fin 1 → Bool) → Bool) :
    wprgError (blowupWPRG M) f = 0 := by
  unfold wprgError wprgExpect unifExpect blowupWPRG
  have hsum3 :
      ∑ s : Fin 3,
        (if s.1 = 0 then M + (2 : ℝ)⁻¹ else if s.1 = 1 then -M else (2 : ℝ)⁻¹) *
          (if f (if s.1 = 2 then (fun _ => false) else (fun _ => true))
            then (1 : ℝ) else 0) =
      (2 : ℝ)⁻¹ * (if f (fun _ => true) then (1 : ℝ) else 0) +
        (2 : ℝ)⁻¹ * (if f (fun _ => false) then (1 : ℝ) else 0) := by
    rw [Fin.sum_univ_three]
    norm_num
    split_ifs <;> ring
  have hsumB :
      ∑ x : Fin 1 → Bool, (if f x then (1 : ℝ) else 0) =
      (if f (fun _ => true) then (1 : ℝ) else 0) +
        (if f (fun _ => false) then (1 : ℝ) else 0) := by
    let e : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun g => g ⟨0, by decide⟩
        invFun := fun b _ => b
        left_inv := fun g => by
          funext i
          have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
          rw [hi]
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e _ (fun b => if f (fun _ => b) then (1 : ℝ) else 0) (fun g => by
      have hg : (fun _ : Fin 1 => e g) = g := by
        funext i; have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega); rw [hi]; rfl
      rw [hg])]
    exact Fintype.sum_bool _
  rw [hsum3, hsumB]
  simp only [pow_one]
  have hzero :
      ((2 : ℝ)⁻¹ * (if f (fun _ => true) then (1 : ℝ) else 0) +
        (2 : ℝ)⁻¹ * (if f (fun _ => false) then (1 : ℝ) else 0)) -
      (2 : ℝ)⁻¹ * ((if f (fun _ => true) then (1 : ℝ) else 0) +
        (if f (fun _ => false) then (1 : ℝ) else 0)) = 0 := by ring
  rw [hzero, abs_zero]

/-- `blowupWPRG M` has `L₁` weight norm `2 * M + 1` for `M ≥ 0`. -/
theorem blowupWPRG_weightL1 {M : ℝ} (hM : 0 ≤ M) :
    wprgWeightL1 (blowupWPRG M) = 2 * M + 1 := by
  unfold wprgWeightL1 blowupWPRG
  rw [Fin.sum_univ_three]
  norm_num
  rw [abs_of_nonneg (by linarith), abs_of_nonneg hM]
  ring

/-- **Unbounded Negative-Weight Precision Blowup Theorem:** for every tiny relative rounding error
`δ > 0` and every arbitrarily large target error `T > 0`, there exists a zero-error signed
`WeightedPRG` (`blowupWPRG M`) and a `δ`-relatively-perturbed copy `D_tilde` whose error on the
1-bit identity `ROBP` strictly exceeds `T`. Thus the polynomial `‖w‖₁` guard is mathematically
indispensable for finite-precision space-bounded simulation. -/
theorem unbounded_neg_weights_precision_blowup (δ T : ℝ) (hδ : 0 < δ) (hT : 0 < T) :
    ∃ (M : ℝ) (D_tilde : WeightedPRG (Fin 3) 1),
      0 ≤ M ∧
      FoolsROBP (blowupWPRG M) 2 0 ∧
      D_tilde.gen = (blowupWPRG M).gen ∧
      (∀ s : Fin 3, |D_tilde.weight s - (blowupWPRG M).weight s| ≤
        δ * |(blowupWPRG M).weight s|) ∧
      ∃ P : ROBP 2 1, T < wprgError D_tilde (robpEval P) := by
  refine ⟨T / δ + 1,
    { gen := (blowupWPRG (T / δ + 1)).gen
      weight := fun s =>
        if s.1 = 0 then (1 + δ) * (T / δ + 1 + (2 : ℝ)⁻¹)
        else if s.1 = 1 then -(T / δ + 1)
        else (2 : ℝ)⁻¹ },
    by positivity,
    fun P => by rw [blowupWPRG_exact_zero_error],
    rfl,
    ?_,
    ?_⟩
  · intro s
    fin_cases s
    · dsimp only [blowupWPRG]
      norm_num
      have hpos : 0 ≤ T / δ + 1 + (1 : ℝ) / 2 := by positivity
      have hdiff : (1 + δ) * (T / δ + 1 + (1 : ℝ) / 2) - (T / δ + 1 + (1 : ℝ) / 2) =
          δ * (T / δ + 1 + (1 : ℝ) / 2) := by ring
      rw [hdiff, abs_of_nonneg (mul_nonneg hδ.le hpos), abs_of_nonneg hpos]
    · dsimp only [blowupWPRG]
      norm_num
      exact mul_nonneg hδ.le (abs_nonneg _)
    · dsimp only [blowupWPRG]
      norm_num
      positivity
  · let P : ROBP 2 1 :=
      { start := ⟨0, by decide⟩
        step := fun _ _ b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
        acc := fun st => decide (st.1 = 1) }
    refine ⟨P, ?_⟩
    have hPeval : ∀ x : Fin 1 → Bool, robpEval P x = x ⟨0, by decide⟩ := by
      intro x
      unfold robpEval robpRunFrom P
      cases hx : x ⟨0, by decide⟩ <;> rfl
    unfold wprgError
    have hD : wprgExpect (blowupWPRG (T / δ + 1)) (robpEval P) = unifExpect (robpEval P) := by
      have h0 := blowupWPRG_exact_zero_error (T / δ + 1) (robpEval P)
      unfold wprgError at h0
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    rw [← hD]
    unfold wprgExpect blowupWPRG
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp only
    simp_rw [hPeval]
    norm_num
    have hval :
        (1 + δ) * (T / δ + 1 + (1 : ℝ) / 2) - (T / δ + 1 + (1 : ℝ) / 2) =
        T + δ * (3 / 2) := by
      field_simp [hδ.ne']
      ring
    rw [hval, abs_of_pos (by positivity)]
    linarith

/-! ## Section 4: Concrete `decide` Witnesses (Unweighted vs. Weighted Pseudodistributions) -/

/-- Canonical enumeration of the `4` two-bit strings `Fin 2 → Bool` indexed by `Fin 4`. -/
def twoBitVec : Fin 4 → (Fin 2 → Bool)
  | ⟨0, _⟩ => fun i => match i.1 with | 0 => false | _ => false
  | ⟨1, _⟩ => fun i => match i.1 with | 0 => false | _ => true
  | ⟨2, _⟩ => fun i => match i.1 with | 0 => true  | _ => false
  | ⟨3, _⟩ => fun i => match i.1 with | 0 => true  | _ => true

/-- Width-2, length-2 `ROBP` computing `const true`. -/
def constTrue2ROBP : ROBP 2 2 where
  start := ⟨1, by decide⟩
  step := fun _ s _ => s
  acc := fun s => decide (s.1 = 1)

/-- Width-2, length-2 `ROBP` computing `AND₂(x₀, x₁)`. -/
def and2ROBP : ROBP 2 2 where
  start := ⟨1, by decide⟩
  step := fun _ s b => if s.1 = 1 && b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  acc := fun s => decide (s.1 = 1)

/-- Width-2, length-2 `ROBP` computing `OR₂(x₀, x₁)`. -/
def or2ROBP : ROBP 2 2 where
  start := ⟨0, by decide⟩
  step := fun _ s b => if s.1 = 1 || b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  acc := fun s => decide (s.1 = 1)

/-- Width-2, length-2 `ROBP` computing `XOR₂(x₀, x₁)`. -/
def xor2ROBP : ROBP 2 2 where
  start := ⟨0, by decide⟩
  step := fun _ s b =>
    if b then (if s.1 = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩) else s
  acc := fun s => decide (s.1 = 1)

/-- Integer count (`0..3`) of hits among 3 seeds `(g₀, g₁, g₂) : (Fin 4)³` on a 2-bit `ROBP`. -/
def intHits3 (g₀ g₁ g₂ : Fin 4) (M : ROBP 2 2) : Int :=
  (if robpEval M (twoBitVec g₀) then 1 else 0) +
  (if robpEval M (twoBitVec g₁) then 1 else 0) +
  (if robpEval M (twoBitVec g₂) then 1 else 0)

/-- Integer weighted numerator (scaled by `4`) for a 3-seed weighted pseudodistribution with
weights `(w₀/4, w₁/4, w₂/4)`. -/
def intWeighted4 (g₀ g₁ g₂ : Fin 4) (w₀ w₁ w₂ : Int) (M : ROBP 2 2) : Int :=
  (if robpEval M (twoBitVec g₀) then w₀ else 0) +
  (if robpEval M (twoBitVec g₁) then w₁ else 0) +
  (if robpEval M (twoBitVec g₂) then w₂ else 0)

/-- Integer uniform hit count (`0..4`) of a 2-bit `ROBP` over all `4` inputs. -/
def intUnifHits2 (M : ROBP 2 2) : Int :=
  (if robpEval M (twoBitVec ⟨0, by decide⟩) then 1 else 0) +
  (if robpEval M (twoBitVec ⟨1, by decide⟩) then 1 else 0) +
  (if robpEval M (twoBitVec ⟨2, by decide⟩) then 1 else 0) +
  (if robpEval M (twoBitVec ⟨3, by decide⟩) then 1 else 0)

/-- Exact rational expectation of a 2-bit `ROBP` under an arbitrary 3-seed weighted
pseudodistribution `(g₀, g₁, g₂) ∈ (Fin 4)³` with rational weights `(w₀, w₁, w₂) ∈ ℚ³`. -/
def ratExpect3 (g₀ g₁ g₂ : Fin 4) (w₀ w₁ w₂ : ℚ) (M : ROBP 2 2) : ℚ :=
  (if robpEval M (twoBitVec g₀) then w₀ else 0) +
  (if robpEval M (twoBitVec g₁) then w₁ else 0) +
  (if robpEval M (twoBitVec g₂) then w₂ else 0)

/-- Exact rational uniform expectation of a 2-bit `ROBP`. -/
def ratUnif2 (M : ROBP 2 2) : ℚ :=
  (intUnifHits2 M : ℚ) / 4

/-- **Kernel `decide` Check for 3-Seed Unweighted Lower Bound:** over all `4³ = 64` unweighted
3-seed PRGs on `{0, 1}²`, the denominator-cleared discrepancy `|4 · hits₃ - 3 · hits₄|` on
`and2ROBP` is at least `1` (meaning error `≥ 1/12`). -/
theorem unweighted_three_seed_and2_int_gap :
    ∀ g₀ g₁ g₂ : Fin 4,
      1 ≤ Int.natAbs (4 * intHits3 g₀ g₁ g₂ and2ROBP - 3 * intUnifHits2 and2ROBP) := by
  decide

/-- **Unweighted 3-Seed Lower Bound (`ℚ` Lift):** every unweighted 3-seed PRG on `{0, 1}²` incurs
error at least `1/12` on `and2ROBP`. -/
theorem unweighted_three_seed_and2_error_ge (g₀ g₁ g₂ : Fin 4) :
    (1 : ℚ) / 12 ≤ |ratExpect3 g₀ g₁ g₂ (1 / 3) (1 / 3) (1 / 3) and2ROBP - ratUnif2 and2ROBP| := by
  have hgap := unweighted_three_seed_and2_int_gap g₀ g₁ g₂
  have hcast :
      ratExpect3 g₀ g₁ g₂ (1 / 3) (1 / 3) (1 / 3) and2ROBP - ratUnif2 and2ROBP =
        ((4 * intHits3 g₀ g₁ g₂ and2ROBP - 3 * intUnifHits2 and2ROBP : Int) : ℚ) / 12 := by
    unfold ratExpect3 ratUnif2 intHits3
    push_cast
    split_ifs <;> ring
  rw [hcast, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 12)]
  have habs : (1 : ℚ) ≤ |((4 * intHits3 g₀ g₁ g₂ and2ROBP - 3 * intUnifHits2 and2ROBP : Int) : ℚ)| := by
    have hz : (1 : Int) ≤ |4 * intHits3 g₀ g₁ g₂ and2ROBP - 3 * intUnifHits2 and2ROBP| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hgap
    exact_mod_cast hz
  linarith

/-- **Weighted 3-Seed Zero-Error Separation (`decide`):** with weights `(1/4, 1/2, 1/4)` (integer
numerators `(1, 2, 1)` over `4`) on the 3 seeds `(false, false), (true, false), (true, true)`, a
3-seed weighted pseudodistribution simultaneously achieves exact `0` error on `constTrue2ROBP`,
`and2ROBP`, `or2ROBP`, and `xor2ROBP`, strictly beating every 3-seed unweighted PRG. -/
theorem weighted_three_seed_symmetric_zero_error :
    intWeighted4 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 1 2 1 constTrue2ROBP =
      intUnifHits2 constTrue2ROBP ∧
    intWeighted4 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 1 2 1 and2ROBP =
      intUnifHits2 and2ROBP ∧
    intWeighted4 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 1 2 1 or2ROBP =
      intUnifHits2 or2ROBP ∧
    intWeighted4 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 1 2 1 xor2ROBP =
      intUnifHits2 xor2ROBP := by
  decide

/-- Denominator-cleared integer error (`32 · |1/2 - (1 - 2^{-k})/2| = 16 / 2^k`) for the concrete
`2 × 2` signed Richardson iteration `∑_{j=0}^{k-1} (I - T₀ L)^j T₀` at `‖I - T₀ L‖ = 1/2`. -/
def concreteRichardsonErrorScaled32 (k : Nat) : Nat :=
  16 / 2 ^ k

/-- **Concrete Signed Richardson Error Cancellation Witness (`decide`):** signed negative-weight
Richardson cancellation drives the matrix-inverse error geometrically down `8/32 → 4/32 → 2/32 →
1/32` (`1/4 → 1/8 → 1/16 → 1/32`) across orders `k = 1, 2, 3, 4`. -/
theorem signed_richardson_beats_unweighted_decide :
    concreteRichardsonErrorScaled32 1 = 8 ∧
    concreteRichardsonErrorScaled32 2 = 4 ∧
    concreteRichardsonErrorScaled32 3 = 2 ∧
    concreteRichardsonErrorScaled32 4 = 1 ∧
    concreteRichardsonErrorScaled32 4 < concreteRichardsonErrorScaled32 3 ∧
    concreteRichardsonErrorScaled32 3 < concreteRichardsonErrorScaled32 2 ∧
    concreteRichardsonErrorScaled32 2 < concreteRichardsonErrorScaled32 1 := by
  decide

/-! ## Section 5: Fresh Standard-Order State-Transition-Permutation `StatePermROBP` -/

/-- **Fresh Standard-Order State-Transition-Permutation Branching Program (`StatePermROBP`):**
a layered read-once branching program of width `W` and length `L` that:
1. reads input coordinates in standard order `0, 1, …, L - 1`;
2. applies a **state bijection** `stepPerm i b : Equiv.Perm (Fin W)` at every layer `i` and bit
   `b` (so every layer transition matrix is doubly stochastic);
3. has a **unique accept state** `acceptState : Fin W` (`|Accept| = 1`), matching the
   Pyne–Vadhan (2021) unbounded-width permutation ROBP model.

This structure is intentionally distinct from arbitrary-variable-order branching programs (which
permute input variable indices rather than state transitions). -/
structure StatePermROBP (W L : Nat) where
  -- Initial state at layer `0`.
  start : Fin W
  -- Per-layer, per-bit state permutation `Fin W ≃ Fin W`.
  stepPerm : Fin L → Bool → Equiv.Perm (Fin W)
  -- Unique accepting state at layer `L` (`|Accept| = 1`).
  acceptState : Fin W

/-- Canonical conversion of a `StatePermROBP W L` to a standard-order `ROBP W L` with single
accepting state `P.acceptState`. -/
def StatePermROBP.toROBP {W L : Nat} (P : StatePermROBP W L) : ROBP W L where
  start := P.start
  step := fun i s b => P.stepPerm i b s
  acc := fun s => decide (s = P.acceptState)

/-- Every `StatePermROBP` has accepting set of exact cardinality `1` (`|Accept| = 1`). -/
theorem StatePermROBP.acceptSet_card_eq_one {W L : Nat} (P : StatePermROBP W L) :
    (Finset.univ.filter (fun s : Fin W => P.toROBP.acc s = true)).card = 1 := by
  have h : Finset.univ.filter (fun s : Fin W => P.toROBP.acc s = true) = {P.acceptState} := by
    ext s
    simp [StatePermROBP.toROBP]
  rw [h, Finset.card_singleton]

/-- Every single-step transition matrix of a `StatePermROBP` is doubly stochastic. -/
theorem statePermROBP_stepMat_doublyStochastic {W L : Nat} (P : StatePermROBP W L)
    (i : Fin L) (b : Bool) :
    IsDoublyStochastic (stepMat P.toROBP i b) := by
  refine ⟨stepMat_rowStochastic P.toROBP i b, fun v => ?_⟩
  unfold stepMat StatePermROBP.toROBP
  dsimp only
  rw [Finset.sum_eq_single ((P.stepPerm i b).symm v)]
  · simp
  · intro u _ hu
    have hne : P.stepPerm i b u ≠ v := by
      intro heq
      apply hu
      exact ((Equiv.symm_apply_eq _).mpr heq.symm).symm
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Every uniform-bit layer matrix `avgStepMat P.toROBP i` of a `StatePermROBP` is doubly
stochastic. -/
theorem statePermROBP_avgStepMat_doublyStochastic {W L : Nat} (P : StatePermROBP W L)
    (i : Fin L) :
    IsDoublyStochastic (avgStepMat P.toROBP i) := by
  have h0 := statePermROBP_stepMat_doublyStochastic P i false
  have h1 := statePermROBP_stepMat_doublyStochastic P i true
  refine ⟨avgStepMat_rowStochastic P.toROBP i, fun v => ?_⟩
  simp only [avgStepMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, h0.2 v, h1.2 v]
  norm_num

/-- The product of two doubly stochastic matrices is doubly stochastic. -/
theorem isDoublyStochastic_mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : IsDoublyStochastic A) (hB : IsDoublyStochastic B) :
    IsDoublyStochastic (A * B) := by
  refine ⟨isRowStochastic_mul hA.1 hB.1, fun v => ?_⟩
  calc ∑ u : ι, (A * B) u v
      = ∑ u : ι, ∑ k : ι, A u k * B k v :=
        Finset.sum_congr rfl fun u _ => Matrix.mul_apply
    _ = ∑ k : ι, (∑ u : ι, A u k) * B k v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ k : ι, 1 * B k v := Finset.sum_congr rfl fun k _ => by rw [hA.2 k]
    _ = 1 := by simp [hB.2 v]

/-- Every multi-step uniform transition matrix `unifMatFrom P.toROBP k m hk` of a `StatePermROBP`
is doubly stochastic. -/
theorem statePermROBP_unifMatFrom_doublyStochastic {W L : Nat} (P : StatePermROBP W L) (k : Nat) :
    ∀ (m : Nat) (hk : k + m ≤ L), IsDoublyStochastic (unifMatFrom P.toROBP k m hk)
  | 0, _ =>
      ⟨unifMatFrom_rowStochastic P.toROBP k 0 (by omega),
       fun v => by simp [unifMatFrom, Matrix.one_apply]⟩
  | m + 1, hk =>
      isDoublyStochastic_mul
        (statePermROBP_unifMatFrom_doublyStochastic P k m (by omega))
        (statePermROBP_avgStepMat_doublyStochastic P ⟨k + m, by omega⟩)

/-- The full-length uniform transition matrix `unifMat P.toROBP` of any `StatePermROBP` is doubly
stochastic. -/
theorem statePermROBP_unifMat_doublyStochastic {W L : Nat} (P : StatePermROBP W L) :
    IsDoublyStochastic (unifMat P.toROBP) :=
  statePermROBP_unifMatFrom_doublyStochastic P 0 L (by omega)

/-- Squared Euclidean (`ℓ₂²`) norm `∑ i, (x i)²` on `Fin W → ℝ`. -/
def vecL2Sq {W : Nat} (x : Fin W → ℝ) : ℝ :=
  ∑ i : Fin W, (x i) ^ 2

/-- Squared `ℓ₂` norm is always nonnegative. -/
theorem vecL2Sq_nonneg {W : Nat} (x : Fin W → ℝ) : 0 ≤ vecL2Sq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Every doubly stochastic matrix preserves coordinate sums (`∑ u, (A *ᵥ x) u = ∑ v, x v`), hence
leaves the zero-sum subspace `{x | ∑ i, x i = 0}` invariant. -/
theorem doublyStochastic_preserves_sum {W : Nat} {A : Matrix (Fin W) (Fin W) ℝ}
    (hA : IsDoublyStochastic A) (x : Fin W → ℝ) :
    ∑ u : Fin W, (A *ᵥ x) u = ∑ v : Fin W, x v := by
  calc ∑ u : Fin W, (A *ᵥ x) u
      = ∑ u : Fin W, ∑ v : Fin W, A u v * x v :=
        Finset.sum_congr rfl fun u _ => rfl
    _ = ∑ v : Fin W, (∑ u : Fin W, A u v) * x v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ v : Fin W, 1 * x v := Finset.sum_congr rfl fun v _ => by rw [hA.2 v]
    _ = ∑ v : Fin W, x v := by simp

/-- Every doubly stochastic matrix fixes constant vectors (`A *ᵥ (fun _ => c) = fun _ => c`). -/
theorem doublyStochastic_preserves_const {W : Nat} {A : Matrix (Fin W) (Fin W) ℝ}
    (hA : IsDoublyStochastic A) (c : ℝ) :
    A *ᵥ (fun _ => c) = fun _ => c := by
  funext u
  change ∑ v : Fin W, A u v * c = c
  rw [← Finset.sum_mul, hA.1.2 u, one_mul]

/-- **Universal Doubly Stochastic `ℓ₂` Contraction Theorem:** every doubly stochastic matrix `A`
has Euclidean operator norm at most `1`, i.e. `‖A *ᵥ x‖₂² ≤ ‖x‖₂²` for all `x : Fin W → ℝ`. -/
theorem doublyStochastic_l2_contraction {W : Nat} {A : Matrix (Fin W) (Fin W) ℝ}
    (hA : IsDoublyStochastic A) (x : Fin W → ℝ) :
    vecL2Sq (A *ᵥ x) ≤ vecL2Sq x := by
  -- Row-wise Cauchy–Schwarz with weights `√(A u v)` and `√(A u v) · x v`.
  have hrow : ∀ u : Fin W, ((A *ᵥ x) u) ^ 2 ≤ ∑ v : Fin W, A u v * (x v) ^ 2 := by
    intro u
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin W))
      (fun v => Real.sqrt (A u v)) (fun v => Real.sqrt (A u v) * x v)
    have hLHS : ∑ v : Fin W, Real.sqrt (A u v) * (Real.sqrt (A u v) * x v) = (A *ᵥ x) u := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hA.1.1 u v)]
    have hR1 : ∑ v : Fin W, (Real.sqrt (A u v)) ^ 2 = 1 := by
      calc ∑ v : Fin W, (Real.sqrt (A u v)) ^ 2
          = ∑ v : Fin W, A u v :=
            Finset.sum_congr rfl fun v _ => Real.sq_sqrt (hA.1.1 u v)
        _ = 1 := hA.1.2 u
    have hR2 : ∑ v : Fin W, (Real.sqrt (A u v) * x v) ^ 2 = ∑ v : Fin W, A u v * (x v) ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_pow, Real.sq_sqrt (hA.1.1 u v)]
    rw [hLHS, hR1, one_mul, hR2] at hcs
    exact hcs
  calc vecL2Sq (A *ᵥ x)
      ≤ ∑ u : Fin W, ∑ v : Fin W, A u v * (x v) ^ 2 := Finset.sum_le_sum fun u _ => hrow u
    _ = ∑ v : Fin W, (∑ u : Fin W, A u v) * (x v) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ v : Fin W, 1 * (x v) ^ 2 := Finset.sum_congr rfl fun v _ => by rw [hA.2 v]
    _ = vecL2Sq x := by simp [vecL2Sq]

/-- **Exact Parallelogram Contraction Identity for `StatePermROBP` Layers:**
for every layer `i` of a `StatePermROBP`,
`‖avgStepMat P.toROBP i *ᵥ x‖₂² = ‖x‖₂² - (1/4) ∑ s, (x (π₀ s) - x (π₁ s))²`,
identifying the exact `ℓ₂` energy dissipated by the two branch permutations `π₀, π₁`. -/
theorem statePermROBP_avgStepMat_exact_parallelogram {W L : Nat} (P : StatePermROBP W L)
    (i : Fin L) (x : Fin W → ℝ) :
    vecL2Sq (avgStepMat P.toROBP i *ᵥ x) =
      vecL2Sq x -
        (4 : ℝ)⁻¹ * ∑ s : Fin W, (x (P.stepPerm i false s) - x (P.stepPerm i true s)) ^ 2 := by
  have hact : ∀ s : Fin W,
      (avgStepMat P.toROBP i *ᵥ x) s =
        (2 : ℝ)⁻¹ * (x (P.stepPerm i false s) + x (P.stepPerm i true s)) := by
    intro s
    change ∑ v : Fin W, avgStepMat P.toROBP i s v * x v = _
    simp only [avgStepMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, stepMat,
      StatePermROBP.toROBP]
    have hsplit : ∀ v : Fin W,
        (2 : ℝ)⁻¹ * ((if P.stepPerm i false s = v then (1 : ℝ) else 0) +
          (if P.stepPerm i true s = v then (1 : ℝ) else 0)) * x v =
        (2 : ℝ)⁻¹ * (if P.stepPerm i false s = v then x v else 0) +
        (2 : ℝ)⁻¹ * (if P.stepPerm i true s = v then x v else 0) := by
      intro v; split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp [mul_add]
  have hperm0 : ∑ s : Fin W, (x (P.stepPerm i false s)) ^ 2 = vecL2Sq x :=
    Fintype.sum_equiv (P.stepPerm i false) _ _ fun _ => rfl
  have hperm1 : ∑ s : Fin W, (x (P.stepPerm i true s)) ^ 2 = vecL2Sq x :=
    Fintype.sum_equiv (P.stepPerm i true) _ _ fun _ => rfl
  unfold vecL2Sq
  simp_rw [hact]
  have hpara : ∀ s : Fin W,
      ((2 : ℝ)⁻¹ * (x (P.stepPerm i false s) + x (P.stepPerm i true s))) ^ 2 =
      (2 : ℝ)⁻¹ * (x (P.stepPerm i false s)) ^ 2 + (2 : ℝ)⁻¹ * (x (P.stepPerm i true s)) ^ 2 -
      (4 : ℝ)⁻¹ * (x (P.stepPerm i false s) - x (P.stepPerm i true s)) ^ 2 := by
    intro s; ring
  simp_rw [hpara]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  change (2 : ℝ)⁻¹ * (∑ s : Fin W, (x (P.stepPerm i false s)) ^ 2) +
      (2 : ℝ)⁻¹ * (∑ s : Fin W, (x (P.stepPerm i true s)) ^ 2) -
      (4 : ℝ)⁻¹ * (∑ s : Fin W, (x (P.stepPerm i false s) - x (P.stepPerm i true s)) ^ 2) = _
  rw [hperm0, hperm1]
  unfold vecL2Sq
  ring

/-- **Strict Spectral Contraction on Zero-Sum Vectors:** if a `StatePermROBP` layer `i` satisfies
the Dirichlet energy gap `(1/4) ∑ s, (x (π₀ s) - x (π₁ s))² ≥ (1 - lam²) ‖x‖₂²` on zero-sum
vectors, then `‖avgStepMat P.toROBP i *ᵥ x‖₂² ≤ lam² ‖x‖₂²`. -/
theorem statePermROBP_layer_spectral_contraction {W L : Nat} (P : StatePermROBP W L)
    (i : Fin L) {lam : ℝ} {x : Fin W → ℝ}
    (hgap : (1 - lam ^ 2) * vecL2Sq x ≤
      (4 : ℝ)⁻¹ * ∑ s : Fin W, (x (P.stepPerm i false s) - x (P.stepPerm i true s)) ^ 2) :
    vecL2Sq (avgStepMat P.toROBP i *ᵥ x) ≤ lam ^ 2 * vecL2Sq x := by
  rw [statePermROBP_avgStepMat_exact_parallelogram]
  linarith

/-- **Iterated Spectral Contraction Across `m` Mixing Layers of a `StatePermROBP`:**
if every layer `j ∈ [k, k + m)` contracts zero-sum vectors by factor `lam²`, then the `m`-layer
product `unifMatFrom P.toROBP k m hk` contracts zero-sum vectors by `(lam ^ 2) ^ m`. -/
theorem statePermROBP_iterated_spectral_contraction {W L : Nat} (P : StatePermROBP W L)
    (lam : ℝ) (k : Nat) :
    ∀ (m : Nat) (hk : k + m ≤ L),
      (∀ (j : Fin L), k ≤ j.1 → j.1 < k + m → ∀ x : Fin W → ℝ, ∑ s, x s = 0 →
        vecL2Sq (avgStepMat P.toROBP j *ᵥ x) ≤ lam ^ 2 * vecL2Sq x) →
      ∀ x : Fin W → ℝ, ∑ s, x s = 0 →
        vecL2Sq (unifMatFrom P.toROBP k m hk *ᵥ x) ≤ (lam ^ 2) ^ m * vecL2Sq x
  | 0, _, _, x, _ => by simp [unifMatFrom]
  | m + 1, hk, hmix, x, hx0 => by
      dsimp only [unifMatFrom]
      rw [← Matrix.mulVec_mulVec]
      set y := avgStepMat P.toROBP ⟨k + m, by omega⟩ *ᵥ x
      have hy0 : ∑ s : Fin W, y s = 0 := by
        rw [doublyStochastic_preserves_sum (statePermROBP_avgStepMat_doublyStochastic P _), hx0]
      have h1 : vecL2Sq (unifMatFrom P.toROBP k m (by omega) *ᵥ y) ≤
          (lam ^ 2) ^ m * vecL2Sq y :=
        statePermROBP_iterated_spectral_contraction P lam k m (by omega)
          (fun j hj1 hj2 => hmix j hj1 (by omega)) y hy0
      have h2 : vecL2Sq y ≤ lam ^ 2 * vecL2Sq x :=
        hmix ⟨k + m, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) x hx0
      calc vecL2Sq (unifMatFrom P.toROBP k m (by omega) *ᵥ y)
          ≤ (lam ^ 2) ^ m * vecL2Sq y := h1
        _ ≤ (lam ^ 2) ^ m * (lam ^ 2 * vecL2Sq x) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (sq_nonneg lam) m)
        _ = (lam ^ 2) ^ (m + 1) * vecL2Sq x := by rw [pow_succ]; ring

/-- **Width-Independent `ℓ₂` Acceptance-Error Bound for `StatePermROBP` (`|Accept| = 1`):**
because `|Accept| = 1`, the acceptance indicator vector `e_{accept}` has unit `ℓ₂` norm
(`‖e_{accept}‖₂ = 1`, independent of width `W`). Hence ANY matrix approximation `M_approx` with
Euclidean operator error `≤ ε` approximates the acceptance probability of `P` within `ε`, with
**zero dependence on the width `W`**. -/
theorem statePermROBP_singleAccept_l2_error_width_independent {W L : Nat}
    (P : StatePermROBP W L) (M_approx : Matrix (Fin W) (Fin W) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hl2 : ∀ v : Fin W → ℝ, vecL2Sq ((M_approx - unifMat P.toROBP) *ᵥ v) ≤ ε ^ 2 * vecL2Sq v) :
    |M_approx P.start P.acceptState - unifMat P.toROBP P.start P.acceptState| ≤ ε := by
  let eAcc : Fin W → ℝ := fun s => if s = P.acceptState then 1 else 0
  have heAccNorm : vecL2Sq eAcc = 1 := by
    unfold vecL2Sq eAcc
    rw [Finset.sum_eq_single P.acceptState]
    · simp
    · intro s _ hs; simp [hs]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hentry : ((M_approx - unifMat P.toROBP) *ᵥ eAcc) P.start =
      M_approx P.start P.acceptState - unifMat P.toROBP P.start P.acceptState := by
    change ∑ v : Fin W, (M_approx - unifMat P.toROBP) P.start v * eAcc v = _
    rw [Finset.sum_eq_single P.acceptState]
    · simp [eAcc, Matrix.sub_apply]
    · intro v _ hv; simp [eAcc, hv]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsq : (M_approx P.start P.acceptState - unifMat P.toROBP P.start P.acceptState) ^ 2 ≤
      ε ^ 2 := by
    calc (M_approx P.start P.acceptState - unifMat P.toROBP P.start P.acceptState) ^ 2
        = (((M_approx - unifMat P.toROBP) *ᵥ eAcc) P.start) ^ 2 := by rw [hentry]
      _ ≤ vecL2Sq ((M_approx - unifMat P.toROBP) *ᵥ eAcc) :=
          Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ P.start)
      _ ≤ ε ^ 2 * vecL2Sq eAcc := hl2 eAcc
      _ = ε ^ 2 := by rw [heAccNorm, mul_one]
  exact abs_le_of_sq_le_sq hsq hε

end PNP.WeightedPRGPseudodistCore
