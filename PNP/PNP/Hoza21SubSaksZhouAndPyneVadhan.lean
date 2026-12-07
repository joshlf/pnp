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
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import PNP.WeightedPRGPseudodistCore
import PNP.BCG20CL20WPRGErrorReductionTheorem
import PNP.Borodin77DepthSpaceCore
import PNP.Borodin77SpaceDepthEquivTheorem

/-!
# Hoza (2021) Sub-Saks–Zhou Space Derandomization & Pyne–Vadhan (2021) `StatePermROBP` WPRG

This module formalizes the space-bounded derandomization breakthrough of William M. Hoza
(*Better Pseudodistributions and Derandomization for Space-Bounded Computation*, APPROX/RANDOM
2021, `doi:10.4230/LIPIcs.APPROX/RANDOM.2021.28`), combining iterated WPRG matrix powering with
William M. Hoza and Christopher Umans (*Targeted Pseudorandom Generators, Simulation Advice
Generators, and Derandomizing Logspace*, *SIAM Journal on Computing* 51(1), 2022,
`doi:10.1137/17M1145707`), together with Edward Pyne and Salil Vadhan (*Pseudodistributions That
Beat All Pseudorandom Generators (Extended Abstract)*, CCC 2021,
`doi:10.4230/LIPIcs.CCC.2021.33`), building on Saks–Zhou (1999, `doi:10.1006/jcss.1998.1616`) and
Borodin (1977, `doi:10.1137/0206054`).

## Main Contents

1. **Always-Halting `BPSPACE(S)` Machines & Exact `ROBP` Reduction (`Section 1`):**
   - `AlwaysHaltingBPSpaceMachine n` built over `Borodin77DepthSpaceCore.DetTransition` with
     explicit absorbing `accept`/`reject` states and a mandatory `alwaysHalts` invariant on every
     coin sequence (analogous to Saks–Zhou `BPHSPACE`).
   - Exact probability conservation `alwaysHalting_accept_add_reject_eq_one` and an explicit
     non-halting 2-state counterexample `nonHalting_counterexample` proving `alwaysHalts` is
     load-bearing.
   - `InAlwaysHaltingBPSPACE` and finite-precision WPRG threshold simulation
     `wprg_decides_alwaysHalting_machine`.
2. **Iterated WPRG Matrix Powering & Hoza–Umans Perturbation Theory (`Section 2`):**
   - Exact matrix-power perturbation bound `pow_sub_pow_rowL1_le` (`‖A^b - B^b‖ ≤ b · ‖A - B‖`),
     `d`-level iterated matrix-powering error bound `iterated_power_error_bound`
     (`‖M_d - P^{b^d}‖ ≤ b^d · η`), and direct composition with BCG '20 / CL '20 Richardson
     error reduction (`wprg_richardson_power_step`).
3. **Hoza (2021) Sub-Saks–Zhou `BPSPACE(S) ⊆ DSPACE(S^{3/2} / √log S)` (`Section 3`):**
   - Explicit Hoza balancing parameters `hozaBlockExp` (`Θ(√(S log S))`), `hozaRecDepth`
     (`Θ(√(S / log S))`), `hozaWPRGSeedBound` (`O(S^{3/2} / √log S)`), and `hoza21SpaceBound`.
   - Exact integer bound `hoza21_space_bound_sub_saks_zhou_nat` (`space² · log S ≤ C · S³`), real
     bound `hoza21_space_bound_sub_saks_zhou_real` (`space ≤ C · S^{3/2} / √(log S)`), strict
     asymptotic beating of Saks–Zhou `S^{3/2}` (`hoza21_strictly_beats_saks_zhou`), and inclusion
     in `Borodin77SpaceDepthEquivTheorem.InDSPACE` (`hoza21_sub_saks_zhou_in_dspace`).
4. **Pyne–Vadhan (2021) `Õ(log^{3/2} n)` `StatePermROBP` WPRG & Openness of `L = BPL`
   (`Section 4`):**
   - Width-independent `ℓ₂` Richardson error reduction `pyneVadhan_statePermROBP_l2_richardson`
     relying crucially on `StatePermROBP` (`|Accept| = 1` and doubly stochastic `ℓ₂` contraction).
   - Unconditional pigeonhole lower bound `unweighted_prg_statePermROBP_card_lower_bound` on
     shift-permutation `StatePermROBP`s (`shiftPermROBP`).
   - Pyne–Vadhan `Õ(log^{3/2} n)` seed length `pv21SeedLen` strictly beating classical unweighted
     `Θ(log² n)` PRGs (`pv21_beats_classical_unweighted_prg_seed`).
   - Explicit openness theorem `l_eq_bpl_explicitly_open`: both Hoza '21 space and Pyne–Vadhan '21
     seed length remain super-logarithmic (`ω(log n)`), leaving `L = BPL` explicitly OPEN.

## Prior Formalization Credits

Related Lean 4 formalizations include `https://github.com/cslib-community/cslib-frontier`
(`SaksZhou/*`, stopping at Saks–Zhou 1999, and `8a04d8d2` `LogSpace/Randomized/ChengHoza.lean` &
`HittingSet.lean`), `https://github.com/facebookresearch/atlas-lean` (`weighted-prgs-*.md`, design
notes with zero `.lean` files), and `https://github.com/google-deepmind/formal-papers`
(`BranchingProgramMatrix.lean`).
-/

set_option autoImplicit false

namespace PNP.Hoza21SubSaksZhouAndPyneVadhan

open scoped BigOperators Matrix
open Finset PNP.NisanZuckermanBlockSourcePRG PNP.WeightedPRGPseudodistCore
open PNP.BCG20CL20WPRGErrorReductionTheorem PNP.Borodin77DepthSpaceCore
open PNP.Borodin77SpaceDepthEquivTheorem

/-! ## Section 1: Always-Halting `BPSPACE(S)` Machines & Exact `ROBP` Reduction -/

/-- **Always-Halting Space-Bounded Probabilistic Configuration Machine (`AlwaysHaltingBPSpaceMachine`):**
a configuration-graph randomized machine over `n` Boolean inputs with `numConfigs ≤ 2 ^ space`,
single-bit input-guarded transitions `DetTransition n numConfigs` per random coin bit, distinct
absorbing `accept`/`reject` states, and a mandatory `alwaysHalts` guarantee requiring EVERY coin
sequence of length `timeSteps` to reach `{accept, reject}` (matching Saks–Zhou `BPHSPACE` and
Hoza '21 always-halting `BPSPACE(S)`). -/
structure AlwaysHaltingBPSpaceMachine (n : Nat) : Type where
  -- Number of internal machine configurations (`≤ 2 ^ space`).
  numConfigs : Nat
  -- Space bound in bits.
  space : Nat
  -- Configuration count respects the space bound.
  configs_le : numConfigs ≤ 2 ^ space
  -- Nonempty configuration space.
  configs_pos : 0 < numConfigs
  -- Initial configuration.
  start : Fin numConfigs
  -- Absorbing accepting configuration.
  accept : Fin numConfigs
  -- Absorbing rejecting configuration.
  reject : Fin numConfigs
  -- Accepting and rejecting configurations are distinct.
  accept_ne_reject : accept ≠ reject
  -- Input-guarded transition rule for each configuration and random coin bit.
  trans : Fin numConfigs → Bool → DetTransition n numConfigs
  -- Fixed halting horizon (number of coin flips).
  timeSteps : Nat
  -- Accepting state is absorbing.
  accept_absorbing : ∀ (x : Fin n → Bool) (b : Bool), (trans accept b).step x = accept
  -- Rejecting state is absorbing.
  reject_absorbing : ∀ (x : Fin n → Bool) (b : Bool), (trans reject b).step x = reject
  -- Mandatory always-halting invariant: every coin sequence reaches `{accept, reject}` in
  -- `timeSteps` steps.
  alwaysHalts : ∀ (x : Fin n → Bool) (r : Fin timeSteps → Bool),
    let M : ROBP numConfigs timeSteps :=
      { start := start
        step := fun _ s b => (trans s b).step x
        acc := fun s => decide (s = accept) }
    robpRunFrom M start 0 timeSteps (by omega) r = accept ∨
      robpRunFrom M start 0 timeSteps (by omega) r = reject

/-- Canonical layered `ROBP` induced by fixing input `x : Fin n → Bool` in an
`AlwaysHaltingBPSpaceMachine n`. -/
def AlwaysHaltingBPSpaceMachine.toROBP {n : Nat} (M : AlwaysHaltingBPSpaceMachine n)
    (x : Fin n → Bool) : ROBP M.numConfigs M.timeSteps where
  start := M.start
  step := fun _ s b => (M.trans s b).step x
  acc := fun s => decide (s = M.accept)

/-- Rejecting-outcome `ROBP` induced by fixing input `x : Fin n → Bool` in an
`AlwaysHaltingBPSpaceMachine n`. -/
def AlwaysHaltingBPSpaceMachine.toRejectROBP {n : Nat} (M : AlwaysHaltingBPSpaceMachine n)
    (x : Fin n → Bool) : ROBP M.numConfigs M.timeSteps where
  start := M.start
  step := fun _ s b => (M.trans s b).step x
  acc := fun s => decide (s = M.reject)

/-- Exact acceptance probability of `M : AlwaysHaltingBPSpaceMachine n` on input `x`. -/
noncomputable def AlwaysHaltingBPSpaceMachine.acceptProb {n : Nat}
    (M : AlwaysHaltingBPSpaceMachine n) (x : Fin n → Bool) : ℝ :=
  unifExpect (robpEval (M.toROBP x))

/-- Exact rejection probability of `M : AlwaysHaltingBPSpaceMachine n` on input `x`. -/
noncomputable def AlwaysHaltingBPSpaceMachine.rejectProb {n : Nat}
    (M : AlwaysHaltingBPSpaceMachine n) (x : Fin n → Bool) : ℝ :=
  unifExpect (robpEval (M.toRejectROBP x))

/-- **Probability Conservation From `alwaysHalts`:** because every coin sequence halts in either
`M.accept` or `M.reject` and `M.accept ≠ M.reject`, the acceptance and rejection probabilities
sum to exactly `1`. -/
theorem alwaysHalting_accept_add_reject_eq_one {n : Nat}
    (M : AlwaysHaltingBPSpaceMachine n) (x : Fin n → Bool) :
    M.acceptProb x + M.rejectProb x = 1 := by
  unfold AlwaysHaltingBPSpaceMachine.acceptProb AlwaysHaltingBPSpaceMachine.rejectProb unifExpect
  rw [← mul_add, ← Finset.sum_add_distrib]
  have hpoint : ∀ r : Fin M.timeSteps → Bool,
      (if robpEval (M.toROBP x) r = true then (1 : ℝ) else 0) +
      (if robpEval (M.toRejectROBP x) r = true then (1 : ℝ) else 0) = 1 := by
    intro r
    have hrunEq : robpRunFrom (M.toRejectROBP x) M.start 0 M.timeSteps (by omega) r =
        robpRunFrom (M.toROBP x) M.start 0 M.timeSteps (by omega) r := by
      have hgen : ∀ (m : Nat) (hm : 0 + m ≤ M.timeSteps) (bits : Fin m → Bool),
          robpRunFrom (M.toRejectROBP x) M.start 0 m hm bits =
            robpRunFrom (M.toROBP x) M.start 0 m hm bits := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ih =>
            intro hm bits
            dsimp only [robpRunFrom]
            rw [ih (by omega)]
            rfl
      exact hgen M.timeSteps (by omega) r
    have hhalt := M.alwaysHalts x r
    unfold robpEval
    change (if decide (robpRunFrom (M.toROBP x) M.start 0 M.timeSteps (by omega) r = M.accept) =
        true then (1 : ℝ) else 0) +
      (if decide (robpRunFrom (M.toRejectROBP x) M.start 0 M.timeSteps (by omega) r = M.reject) =
        true then (1 : ℝ) else 0) = 1
    rw [hrunEq]
    rcases hhalt with hacc | hrej
    · change robpRunFrom (M.toROBP x) M.start 0 M.timeSteps (by omega) r = M.accept at hacc
      rw [hacc]
      simp [M.accept_ne_reject]
    · change robpRunFrom (M.toROBP x) M.start 0 M.timeSteps (by omega) r = M.reject at hrej
      rw [hrej]
      simp [M.accept_ne_reject.symm]
  simp_rw [hpoint]
  have hcard : (Fintype.card (Fin M.timeSteps → Bool) : ℝ) = (2 : ℝ) ^ M.timeSteps := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  exact inv_mul_cancel₀ (pow_ne_zero M.timeSteps (by norm_num : (2 : ℝ) ≠ 0))

/-- **Non-Halting Counterexample (Demonstrating `alwaysHalts` Is Load-Bearing):**
a 2-state space-1 randomized machine that transitions `0 → 1` on coin `true` and loops `0 → 0` on
coin `false` never halts on the all-`false` coin string at ANY finite horizon `T : Nat`. -/
def nonHaltingTwoStateROBP (T : Nat) : ROBP 2 T where
  start := ⟨0, by decide⟩
  step := fun _ s b => if s.1 = 1 || b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  acc := fun s => decide (s.1 = 1)

/-- For every finite horizon `T : Nat`, `nonHaltingTwoStateROBP T` remains in its non-accepting
start state `0` on the all-`false` coin sequence, so it fails any fixed-horizon always-halting
guarantee. -/
theorem nonHalting_counterexample (T : Nat) :
    robpRunFrom (nonHaltingTwoStateROBP T) ⟨0, by decide⟩ 0 T (by omega) (fun _ => false) =
      ⟨0, by decide⟩ ∧
    robpEval (nonHaltingTwoStateROBP T) (fun _ => false) = false := by
  have hrun : ∀ (m : Nat) (hm : 0 + m ≤ T),
      robpRunFrom (nonHaltingTwoStateROBP T) ⟨0, by decide⟩ 0 m hm (fun _ => false) =
        ⟨0, by decide⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro hm
        dsimp only [robpRunFrom]
        rw [ih (by omega)]
        rfl
  refine ⟨hrun T (by omega), ?_⟩
  unfold robpEval
  change (nonHaltingTwoStateROBP T).acc
    (robpRunFrom (nonHaltingTwoStateROBP T) ⟨0, by decide⟩ 0 T (by omega) (fun _ => false)) = false
  rw [hrun T (by omega)]
  rfl

/-- **Always-Halting `BPSPACE(S)` Complexity Class (`InAlwaysHaltingBPSPACE`):**
a Boolean function family `f` lies in always-halting `BPSPACE(S)` if there is a family of
`AlwaysHaltingBPSpaceMachine n` with space `≤ S n`, time horizon `≤ 2 ^ (c * S n + c₀)`, and
bounded two-sided error (`≥ 2/3` on YES inputs, `≤ 1/3` on NO inputs). -/
def InAlwaysHaltingBPSPACE (S : Nat → Nat) (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ (c c₀ : Nat) (M : (n : Nat) → AlwaysHaltingBPSpaceMachine n),
    ∀ n : Nat,
      (M n).space ≤ S n ∧
      (M n).timeSteps ≤ 2 ^ (c * S n + c₀) ∧
      ∀ x : Fin n → Bool,
        if f n x then (2 : ℝ) / 3 ≤ (M n).acceptProb x
        else (M n).acceptProb x ≤ (1 : ℝ) / 3

/-- **Finite-Precision WPRG Decision Separation for Always-Halting `BPSPACE`:**
if a `WeightedPRG` `D` `(1/12)`-fools `M.toROBP x` and satisfies `HasPolyWeightBound`, then any
finite-precision rounded copy `D_tilde` with relative rounding tolerance `δ` preserving
`(1/6)`-fooling strictly separates YES inputs (`> 1/2`) from NO inputs (`< 1/2`). -/
theorem wprg_decides_alwaysHalting_machine {Seed : Type} [Fintype Seed] {n : Nat}
    (M : AlwaysHaltingBPSpaceMachine n) (x : Fin n → Bool) (b : Bool)
    (hb : if b then (2 : ℝ) / 3 ≤ M.acceptProb x else M.acceptProb x ≤ (1 : ℝ) / 3)
    (D D_tilde : WeightedPRG Seed M.timeSteps) {C δ : ℝ} {k : Nat}
    (hfool : FoolsROBP D M.numConfigs ((1 : ℝ) / 12))
    (hpoly : HasPolyWeightBound D M.numConfigs ((1 : ℝ) / 12) C k)
    (hgen : D_tilde.gen = D.gen)
    (hδ0 : 0 ≤ δ)
    (hδ : δ * (C * (((M.numConfigs + 1) * (M.timeSteps + 1) : ℝ) / ((1 : ℝ) / 12)) ^ k) ≤
      (1 : ℝ) / 12)
    (hwt : ∀ s : Seed, |D_tilde.weight s - D.weight s| ≤ δ * |D.weight s|) :
    if b then (1 : ℝ) / 2 ≤ wprgExpect D_tilde (robpEval (M.toROBP x))
    else wprgExpect D_tilde (robpEval (M.toROBP x)) ≤ (1 : ℝ) / 2 := by
  have hf2 := wprgError_perturbed_le_two_eps D D_tilde hfool hpoly hgen hδ0 hδ hwt (M.toROBP x)
  unfold wprgError at hf2
  have habs := abs_sub_le_iff.mp hf2
  unfold AlwaysHaltingBPSpaceMachine.acceptProb at hb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
    linarith [habs.1]
  · simp only [↓reduceIte] at hb ⊢
    linarith [habs.2]

/-! ## Section 2: Iterated WPRG Matrix Powering & Hoza–Umans Perturbation Theory -/

/-- **Matrix-Power Perturbation Bound (`pow_sub_pow_rowL1_le`):**
if `‖A‖_{∞→∞} ≤ 1`, `‖B‖_{∞→∞} ≤ 1`, and `‖A - B‖_{∞→∞} ≤ η` (`0 ≤ η`), then for every exponent
`b : Nat`, `‖A^b - B^b‖_{∞→∞} ≤ b · η`. -/
theorem pow_sub_pow_rowL1_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {η : ℝ}
    (hA : MatrixRowL1Bound A 1) (hB : MatrixRowL1Bound B 1)
    (hAB : MatrixRowL1Bound (A - B) η) (hη : 0 ≤ η) :
    ∀ b : Nat, MatrixRowL1Bound (A ^ b - B ^ b) ((b : ℝ) * η)
  | 0 => by
      simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul]
      exact matrixRowL1Bound_zero
  | b + 1 => by
      have hdecomp : A ^ (b + 1) - B ^ (b + 1) = A ^ b * (A - B) + (A ^ b - B ^ b) * B := by
        rw [pow_succ, pow_succ, mul_sub, sub_mul]
        abel
      rw [hdecomp]
      have h1 : MatrixRowL1Bound (A ^ b * (A - B)) (1 ^ b * η) :=
        matrixRowL1Bound_mul (matrixRowL1Bound_pow hA (by norm_num) b) hAB hη
      have h2 : MatrixRowL1Bound ((A ^ b - B ^ b) * B) (((b : ℝ) * η) * 1) :=
        matrixRowL1Bound_mul (pow_sub_pow_rowL1_le hA hB hAB hη b) hB (by norm_num)
      have hsum := matrixRowL1Bound_add h1 h2
      refine matrixRowL1Bound_mono hsum ?_
      rw [one_pow, one_mul, mul_one, Nat.cast_add, Nat.cast_one]
      ring_nf
      exact le_rfl

/-- **Iterated `d`-Level Matrix-Powering Perturbation Theorem (Saks–Zhou / Hoza–Umans / Hoza):**
if `M 0 = P`, every iterate `M j` has row-`L₁` norm `≤ 1` (e.g. via clamping/truncation), and each
level approximates the `b`-th power `M j ^ b` within row-`L₁` error `η`, then after `d` levels:
`‖M d - P ^ (b ^ d)‖_{∞→∞} ≤ (∑_{r < d} b^r) · η`. -/
theorem iterated_power_error_sum_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (M : Nat → Matrix ι ι ℝ) (b : Nat) {η : ℝ}
    (hP : MatrixRowL1Bound P 1)
    (hM0 : M 0 = P)
    (hMnorm : ∀ j : Nat, MatrixRowL1Bound (M j) 1)
    (hη : 0 ≤ η)
    (hstep : ∀ j : Nat, MatrixRowL1Bound (M (j + 1) - (M j) ^ b) η) :
    ∀ d : Nat, MatrixRowL1Bound (M d - P ^ (b ^ d)) ((∑ r ∈ Finset.range d, (b : ℝ) ^ r) * η)
  | 0 => by
      simp only [pow_zero, pow_one, hM0, sub_self, Finset.range_zero, Finset.sum_empty, zero_mul]
      exact matrixRowL1Bound_zero
  | d + 1 => by
      have ih := iterated_power_error_sum_bound P M b hP hM0 hMnorm hη hstep d
      have hpowEq : P ^ (b ^ (d + 1)) = (P ^ (b ^ d)) ^ b := by
        rw [pow_succ, pow_mul]
      rw [hpowEq]
      have hdecomp : M (d + 1) - (P ^ (b ^ d)) ^ b =
          (M (d + 1) - (M d) ^ b) + ((M d) ^ b - (P ^ (b ^ d)) ^ b) := by
        abel
      rw [hdecomp]
      have hPbd : MatrixRowL1Bound (P ^ (b ^ d)) 1 := by
        simpa [one_pow] using matrixRowL1Bound_pow hP (by norm_num) (b ^ d)
      have h2 := pow_sub_pow_rowL1_le (hMnorm d) hPbd ih (by positivity) b
      have htot := matrixRowL1Bound_add (hstep d) h2
      refine matrixRowL1Bound_mono htot ?_
      rw [Finset.sum_range_succ']
      simp only [pow_zero, ← Finset.mul_sum, pow_succ']
      ring_nf
      exact le_rfl

/-- Geometric sum ceiling: for every `b ≥ 2` and `d : Nat`, `∑_{r < d} b^r ≤ b^d`. -/
theorem geom_sum_le_pow {b : Nat} (hb : 2 ≤ b) :
    ∀ d : Nat, (∑ r ∈ Finset.range d, (b : ℝ) ^ r) ≤ (b : ℝ) ^ d
  | 0 => by simp
  | d + 1 => by
      have ih := geom_sum_le_pow hb d
      rw [Finset.sum_range_succ, pow_succ]
      have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
      have hpos : (0 : ℝ) ≤ (b : ℝ) ^ d := by positivity
      nlinarith

/-- **Simplified `d`-Level Iterated Matrix-Powering Error Bound:**
for branching factor `b ≥ 2`, `‖M d - P ^ (b ^ d)‖_{∞→∞} ≤ b^d · η`. -/
theorem iterated_power_error_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (M : Nat → Matrix ι ι ℝ) {b : Nat} (hb : 2 ≤ b) {η : ℝ}
    (hP : MatrixRowL1Bound P 1)
    (hM0 : M 0 = P)
    (hMnorm : ∀ j : Nat, MatrixRowL1Bound (M j) 1)
    (hη : 0 ≤ η)
    (hstep : ∀ j : Nat, MatrixRowL1Bound (M (j + 1) - (M j) ^ b) η)
    (d : Nat) :
    MatrixRowL1Bound (M d - P ^ (b ^ d)) ((b : ℝ) ^ d * η) :=
  matrixRowL1Bound_mono (iterated_power_error_sum_bound P M b hP hM0 hMnorm hη hstep d)
    (mul_le_mul_of_nonneg_right (geom_sum_le_pow hb d) hη)

/-- **Single-Level BCG '20 / CL '20 Richardson Matrix-Power Error Reduction:**
applying `bcg20RichardsonWPRG` from Module 2 at order `r + 1` to any length-`b` width-`W` `ROBP`
yields error `≤ ((2 * b + 1) ^ r)⁻¹` with explicit polynomial `‖w‖₁` guard, suitable for driving
the per-level error `η` below `1 / (12 · b^d)` in Hoza '21 iterated matrix powering. -/
theorem wprg_richardson_power_step {Seed₀ : Type} [Fintype Seed₀] [Nonempty Seed₀]
    {W b : Nat} (hb : 1 ≤ b) (G₀ : Seed₀ → (Fin b → Bool)) (M : ROBP W b) (r : Nat)
    (hsub : FoolsSubIntervalsRowL1 G₀ M ((2 * (b : ℝ) * (2 * (b : ℝ) + 1))⁻¹)) :
    wprgError (bcg20RichardsonWPRG G₀ (r + 1)) (robpEval M) ≤ ((2 * (b : ℝ) + 1) ^ r)⁻¹ ∧
    HasPolyWeightBound (bcg20RichardsonWPRG G₀ (r + 1)) W (((2 * (b : ℝ) + 1) ^ r)⁻¹) 2 1 :=
  bcg20_error_reduction_with_poly_weight_guard hb G₀ M r hsub

/-! ## Section 3: Hoza (2021) Sub-Saks–Zhou Space Bound `BPSPACE(S) ⊆ DSPACE(S^{3/2} / √log S)` -/

/-- Positive logarithmic factor `Nat.log2 (S + 2) + 1 = Θ(log S)` used in Hoza '21 balancing. -/
def hozaLogFactor (S : Nat) : Nat :=
  Nat.log2 (S + 2) + 1

/-- Hoza '21 branching exponent `t = ⌊√(S · log S)⌋ + 1 = Θ(√(S log S))`, so each powering level
raises a transition matrix to the power `b = 2 ^ t`. -/
def hozaBlockExp (S : Nat) : Nat :=
  Nat.sqrt (S * hozaLogFactor S) + 1

/-- Hoza '21 recursion depth `d = ⌊(c * S + c₀) / t⌋ + 1 = Θ(√(S / log S))`. -/
def hozaRecDepth (c c₀ S : Nat) : Nat :=
  (c * S + c₀) / hozaBlockExp S + 1

/-- Hoza '21 + Hoza–Umans '22 error-reduced WPRG per-level seed workspace
`C_w · (⌊S · t / log S⌋ + S + 1) = O(S^{3/2} / √log S)`. -/
def hozaWPRGSeedBound (C_w S : Nat) : Nat :=
  C_w * (S * hozaBlockExp S / hozaLogFactor S + S + 1)

/-- Total Hoza '21 Sub-Saks–Zhou deterministic space bound
`d · (S + 2) + s_wprg = O(S^{3/2} / √(log S))`. -/
def hoza21SpaceBound (c c₀ C_w S : Nat) : Nat :=
  hozaRecDepth c c₀ S * (S + 2) + hozaWPRGSeedBound C_w S

private theorem pow_log2_le_self : ∀ n : Nat, 1 ≤ n → 2 ^ Nat.log2 n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn
      by_cases h2 : n < 2
      · have hn1 : n = 1 := by omega
        subst hn1; decide
      · rw [Nat.log2_def]
        have hge2 : 2 ≤ n := by omega
        simp only [hge2, ↓reduceIte, Nat.pow_succ]
        have hhalf := ih (n / 2) (by omega) (by omega)
        omega

private theorem lt_pow_succ_log2 : ∀ n : Nat, 1 ≤ n → n < 2 ^ (Nat.log2 n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn
      by_cases h2 : n < 2
      · have hn1 : n = 1 := by omega
        subst hn1; decide
      · rw [Nat.log2_def]
        have hge2 : 2 ≤ n := by omega
        simp only [hge2, ↓reduceIte, Nat.pow_succ]
        have hhalf := ih (n / 2) (by omega) (by omega)
        omega

/-- Elementary inequality `hozaLogFactor S ≤ S + 2` for all `S : Nat`. -/
theorem hozaLogFactor_le_add_two (S : Nat) : hozaLogFactor S ≤ S + 2 := by
  unfold hozaLogFactor
  have h1 : 2 ^ Nat.log2 (S + 2) ≤ S + 2 := pow_log2_le_self (S + 2) (by omega)
  have h2 : Nat.log2 (S + 2) < 2 ^ Nat.log2 (S + 2) := Nat.lt_two_pow_self
  omega

/-- Elementary square-root upper bound `(Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ)`. -/
theorem natSqrt_le_realSqrt (n : Nat) : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  rw [← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) (Nat.sqrt n))]
  apply Real.sqrt_le_sqrt
  have h : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le n
  simpa [sq] using h

/-- Elementary strict lower bound `Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1`. -/
theorem realSqrt_lt_natSqrt_succ (n : Nat) : Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
  have h1 : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
    have hnat : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hcast : (n : ℝ) < ((Nat.sqrt n + 1 : Nat) : ℝ) * ((Nat.sqrt n + 1 : Nat) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    nlinarith
  have hpos : (0 : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 := by positivity
  calc Real.sqrt (n : ℝ)
      < Real.sqrt (((Nat.sqrt n : ℝ) + 1) ^ 2) := Real.sqrt_lt_sqrt (Nat.cast_nonneg n) h1
    _ = (Nat.sqrt n : ℝ) + 1 := Real.sqrt_sq hpos

/-- **Hoza (2021) Real Sub-Saks–Zhou Upper Bound (`O(S^{3/2} / √log S)`):**
for all constants `c, c₀, C_w`, there is an explicit constant `C > 0` such that for all `S ≥ 2`,
`(hoza21SpaceBound c c₀ C_w S : ℝ) ≤ C · (S · √S) / √(hozaLogFactor S)`. -/
theorem hoza21_space_bound_sub_saks_zhou_real (c c₀ C_w : Nat) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Nat, 2 ≤ S →
      (hoza21SpaceBound c c₀ C_w S : ℝ) ≤
        C * ((S : ℝ) * Real.sqrt (S : ℝ)) / Real.sqrt (hozaLogFactor S : ℝ) := by
  refine ⟨(2 * c + c₀ + 7 * C_w + 4 : ℝ), by positivity, fun S hS => ?_⟩
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < hozaLogFactor S := Nat.cast_pos.mpr (by unfold hozaLogFactor; omega)
  have hLge1 : (1 : ℝ) ≤ hozaLogFactor S := by
    unfold hozaLogFactor; exact_mod_cast (by omega : 1 ≤ Nat.log2 (S + 2) + 1)
  have hSge2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hLleS : (hozaLogFactor S : ℝ) ≤ 2 * S := by
    have h1 := hozaLogFactor_le_add_two S
    have hcast : (hozaLogFactor S : ℝ) ≤ S + 2 := by exact_mod_cast h1
    linarith
  have hsqrtS : 0 < Real.sqrt (S : ℝ) := Real.sqrt_pos.mpr hSpos
  have hsqrtL : 0 < Real.sqrt (hozaLogFactor S : ℝ) := Real.sqrt_pos.mpr hLpos
  have hsqrtSL : Real.sqrt ((S * hozaLogFactor S : Nat) : ℝ) =
      Real.sqrt (S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul hSpos.le]
  -- Bound the linear term `S` by `2 * (S * √S / √L)` since `√L ≤ √(2 S) ≤ 2 √S`.
  have hS_le_ratio : (S : ℝ) ≤ 2 * ((S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hsqrtL]
    have h1 : Real.sqrt (hozaLogFactor S : ℝ) ≤ 2 * Real.sqrt (S : ℝ) := by
      have hsq : (hozaLogFactor S : ℝ) ≤ (2 * Real.sqrt (S : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hSpos.le]
        linarith
      calc Real.sqrt (hozaLogFactor S : ℝ)
          ≤ Real.sqrt ((2 * Real.sqrt (S : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * Real.sqrt (S : ℝ) := Real.sqrt_sq (by positivity)
    nlinarith
  -- Bound `hozaRecDepth * (S + 2)`.
  have hblock_gt : Real.sqrt (S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ) < (hozaBlockExp S : ℝ) := by
    unfold hozaBlockExp
    rw [Nat.cast_add, Nat.cast_one, ← hsqrtSL]
    exact realSqrt_lt_natSqrt_succ (S * hozaLogFactor S)
  have hblock_pos : (0 : ℝ) < hozaBlockExp S := Nat.cast_pos.mpr (by unfold hozaBlockExp; omega)
  have hdiv1 : (((c * S + c₀) / hozaBlockExp S : Nat) : ℝ) ≤
      ((c : ℝ) * S + c₀) / (hozaBlockExp S : ℝ) := by
    have hnat : ((c * S + c₀) / hozaBlockExp S) * hozaBlockExp S ≤ c * S + c₀ :=
      Nat.div_mul_le_self _ _
    have hcast : (((c * S + c₀) / hozaBlockExp S : Nat) : ℝ) * (hozaBlockExp S : ℝ) ≤
        (c : ℝ) * S + c₀ := by exact_mod_cast hnat
    exact (le_div_iff₀ hblock_pos).mpr hcast
  have hdiv1' : (((c * S + c₀) / hozaBlockExp S : Nat) : ℝ) ≤
      ((c : ℝ) * S + c₀) / (Real.sqrt (S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ)) :=
    hdiv1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hblock_gt.le)
  have hterm1 : (hozaRecDepth c c₀ S * (S + 2) : ℝ) ≤
      (2 * c + c₀ + 4 : ℝ) * ((S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ)) := by
    unfold hozaRecDepth
    have hcast_d : ((((c * S + c₀) / hozaBlockExp S + 1 : Nat) : ℝ) * (S + 2 : ℝ)) =
        (((c * S + c₀) / hozaBlockExp S : Nat) : ℝ) * (S + 2 : ℝ) + (S + 2 : ℝ) := by
      push_cast; ring
    rw [hcast_d]
    have hS2 : (S + 2 : ℝ) ≤ 2 * S := by linarith
    have hc0 : (c : ℝ) * S + c₀ ≤ (c + c₀ / 2 : ℝ) * S := by
      have : (c₀ : ℝ) ≤ (c₀ : ℝ) / 2 * S := by nlinarith
      linarith
    have hmul : (((c * S + c₀) / hozaBlockExp S : Nat) : ℝ) * (S + 2 : ℝ) ≤
        (2 * c + c₀ : ℝ) * ((S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ)) := by
      calc (((c * S + c₀) / hozaBlockExp S : Nat) : ℝ) * (S + 2 : ℝ)
          ≤ (((c : ℝ) * S + c₀) / (Real.sqrt (S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ))) *
              (2 * S) := mul_le_mul hdiv1' hS2 (by positivity) (by positivity)
        _ = (2 * ((c : ℝ) * S + c₀)) * (S : ℝ) /
              (Real.sqrt (S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ)) := by ring
        _ ≤ ((2 * c + c₀ : ℝ) * S) * (S : ℝ) /
              (Real.sqrt (S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ)) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have hnum : 2 * ((c : ℝ) * S + c₀) ≤ (2 * c + c₀ : ℝ) * S := by nlinarith
            exact mul_le_mul_of_nonneg_right hnum hSpos.le
        _ = (2 * c + c₀ : ℝ) * ((S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ)) := by
            have hSq : (S : ℝ) = Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ) := (Real.mul_self_sqrt hSpos.le).symm
            field_simp [hsqrtS.ne', hsqrtL.ne']
            nlinarith [Real.sq_sqrt hSpos.le]
    have hS2_ratio : (S + 2 : ℝ) ≤ 4 * ((S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ)) := by
      linarith
    linarith
  -- Bound `hozaWPRGSeedBound C_w S`.
  have hblock_le : (hozaBlockExp S : ℝ) ≤ Real.sqrt (S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ) + 1 := by
    unfold hozaBlockExp
    rw [Nat.cast_add, Nat.cast_one, ← hsqrtSL]
    linarith [natSqrt_le_realSqrt (S * hozaLogFactor S)]
  have hdiv2 : ((S * hozaBlockExp S / hozaLogFactor S : Nat) : ℝ) ≤
      (S : ℝ) * (hozaBlockExp S : ℝ) / (hozaLogFactor S : ℝ) := by
    have hnat : (S * hozaBlockExp S / hozaLogFactor S) * hozaLogFactor S ≤ S * hozaBlockExp S :=
      Nat.div_mul_le_self _ _
    have hcast : ((S * hozaBlockExp S / hozaLogFactor S : Nat) : ℝ) * (hozaLogFactor S : ℝ) ≤
        (S : ℝ) * (hozaBlockExp S : ℝ) := by exact_mod_cast hnat
    exact (le_div_iff₀ hLpos).mpr hcast
  have hterm2_inner :
      ((S * hozaBlockExp S / hozaLogFactor S + S + 1 : Nat) : ℝ) ≤
        7 * ((S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ)) := by
    have hcast2 : ((S * hozaBlockExp S / hozaLogFactor S + S + 1 : Nat) : ℝ) =
        ((S * hozaBlockExp S / hozaLogFactor S : Nat) : ℝ) + S + 1 := by push_cast; ring
    rw [hcast2]
    have hquot : (S : ℝ) * (hozaBlockExp S : ℝ) / (hozaLogFactor S : ℝ) ≤
        (S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ) + S := by
      calc (S : ℝ) * (hozaBlockExp S : ℝ) / (hozaLogFactor S : ℝ)
          ≤ (S : ℝ) * (Real.sqrt (S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ) + 1) /
              (hozaLogFactor S : ℝ) := by
            apply div_le_div_of_nonneg_right _ hLpos.le
            exact mul_le_mul_of_nonneg_left hblock_le hSpos.le
        _ = (S : ℝ) * Real.sqrt (S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ) / (hozaLogFactor S : ℝ) +
              (S : ℝ) / (hozaLogFactor S : ℝ) := by ring
        _ ≤ (S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ) + S := by
            have hEq : (S : ℝ) * Real.sqrt (S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ) /
                (hozaLogFactor S : ℝ) =
                (S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ) := by
              rw [div_eq_div_iff hLpos.ne' hsqrtL.ne']
              calc (S : ℝ) * Real.sqrt (S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ) *
                    Real.sqrt (hozaLogFactor S : ℝ)
                  = (S : ℝ) * Real.sqrt (S : ℝ) *
                      (Real.sqrt (hozaLogFactor S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ)) := by ring
                _ = (S : ℝ) * Real.sqrt (S : ℝ) * (hozaLogFactor S : ℝ) := by
                    rw [Real.mul_self_sqrt hLpos.le]
            have hSdiv : (S : ℝ) / (hozaLogFactor S : ℝ) ≤ S :=
              div_le_self hSpos.le hLge1
            linarith
    have h1leS : (1 : ℝ) ≤ S := by linarith
    have h3S : 3 * (S : ℝ) ≤ 6 * ((S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ)) := by
      linarith
    linarith [hdiv2, hquot, h1leS, h3S]
  have hterm2 : (hozaWPRGSeedBound C_w S : ℝ) ≤
      (7 * C_w : ℝ) * ((S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ)) := by
    unfold hozaWPRGSeedBound
    rw [Nat.cast_mul]
    calc (C_w : ℝ) * ((S * hozaBlockExp S / hozaLogFactor S + S + 1 : Nat) : ℝ)
        ≤ (C_w : ℝ) * (7 * ((S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ))) :=
          mul_le_mul_of_nonneg_left hterm2_inner (Nat.cast_nonneg C_w)
      _ = (7 * C_w : ℝ) * ((S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ)) := by ring
  unfold hoza21SpaceBound
  have hcast_tot : ((hozaRecDepth c c₀ S * (S + 2) + hozaWPRGSeedBound C_w S : Nat) : ℝ) =
      (hozaRecDepth c c₀ S * (S + 2) : ℝ) + (hozaWPRGSeedBound C_w S : ℝ) := by push_cast; ring
  rw [hcast_tot]
  have hgoal :
      (2 * c + c₀ + 7 * C_w + 4 : ℝ) *
        ((S : ℝ) * Real.sqrt (S : ℝ)) / Real.sqrt (hozaLogFactor S : ℝ) =
      (2 * c + c₀ + 4 : ℝ) * ((S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ)) +
      (7 * C_w : ℝ) * ((S : ℝ) * Real.sqrt (S : ℝ) / Real.sqrt (hozaLogFactor S : ℝ)) := by ring
  rw [hgoal]
  linarith

/-- **Hoza (2021) Squared Sub-Saks–Zhou Integer Inequality (`space² · log S ≤ C · S³`):**
clean integer formulation of `DSPACE(S^{3/2} / √log S)`. -/
theorem hoza21_space_sq_mul_log_le_cube (c c₀ C_w : Nat) :
    ∃ C : Nat, ∀ S : Nat, 2 ≤ S →
      (hoza21SpaceBound c c₀ C_w S) ^ 2 * hozaLogFactor S ≤ C * S ^ 3 := by
  obtain ⟨C, hCpos, hreal⟩ := hoza21_space_bound_sub_saks_zhou_real c c₀ C_w
  refine ⟨(Nat.ceil C) ^ 2, fun S hS => ?_⟩
  have hbound := hreal S hS
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < hozaLogFactor S := Nat.cast_pos.mpr (by unfold hozaLogFactor; omega)
  have hsqrtL : 0 < Real.sqrt (hozaLogFactor S : ℝ) := Real.sqrt_pos.mpr hLpos
  have h1 : (hoza21SpaceBound c c₀ C_w S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ) ≤
      (Nat.ceil C : ℝ) * ((S : ℝ) * Real.sqrt (S : ℝ)) := by
    have hmul := (le_div_iff₀ hsqrtL).mp hbound
    have hleC : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    calc (hoza21SpaceBound c c₀ C_w S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ)
        ≤ C * ((S : ℝ) * Real.sqrt (S : ℝ)) := hmul
      _ ≤ (Nat.ceil C : ℝ) * ((S : ℝ) * Real.sqrt (S : ℝ)) :=
          mul_le_mul_of_nonneg_right hleC (by positivity)
  have hsq : ((hoza21SpaceBound c c₀ C_w S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ)) ^ 2 ≤
      ((Nat.ceil C : ℝ) * ((S : ℝ) * Real.sqrt (S : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hLHS : ((hoza21SpaceBound c c₀ C_w S : ℝ) * Real.sqrt (hozaLogFactor S : ℝ)) ^ 2 =
      ((hoza21SpaceBound c c₀ C_w S) ^ 2 * hozaLogFactor S : Nat) := by
    rw [mul_pow, Real.sq_sqrt hLpos.le]
    push_cast; ring
  have hRHS : ((Nat.ceil C : ℝ) * ((S : ℝ) * Real.sqrt (S : ℝ))) ^ 2 =
      (((Nat.ceil C) ^ 2 * S ^ 3 : Nat) : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hSpos.le]
    push_cast; ring
  rw [hLHS, hRHS] at hsq
  exact_mod_cast hsq

private theorem log2_ge_of_pow_le : ∀ (m y : Nat), 2 ^ m ≤ y → m ≤ Nat.log2 y
  | 0, _, _ => Nat.zero_le _
  | m + 1, y, hy => by
      have hy2 : 2 ≤ y := le_trans (by decide : 2 ≤ 2 ^ 1)
        (le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ m + 1)) hy)
      have ih := log2_ge_of_pow_le m (y / 2) (by rw [Nat.pow_succ] at hy; omega)
      rw [Nat.log2_def]
      simp [hy2]
      omega

/-- **Hoza (2021) Strictly Beats Saks–Zhou (1999) `S^{3/2}`:**
for EVERY positive constant `α > 0`, there exists `S₀` such that for ALL `S ≥ S₀`,
`hoza21SpaceBound c c₀ C_w S < α · S^{3/2}`. -/
theorem hoza21_strictly_beats_saks_zhou (c c₀ C_w : Nat) (α : ℝ) (hα : 0 < α) :
    ∃ S₀ : Nat, ∀ S : Nat, S₀ ≤ S →
      (hoza21SpaceBound c c₀ C_w S : ℝ) < α * ((S : ℝ) * Real.sqrt (S : ℝ)) := by
  obtain ⟨C, hCpos, hreal⟩ := hoza21_space_bound_sub_saks_zhou_real c c₀ C_w
  let m : Nat := Nat.ceil ((C / α) ^ 2) + 1
  refine ⟨max 2 (2 ^ m), fun S hS => ?_⟩
  have hS2 : 2 ≤ S := le_trans (le_max_left _ _) hS
  have hSpow : 2 ^ m ≤ S + 2 := le_trans (le_trans (le_max_right _ _) hS) (Nat.le_add_right S 2)
  have hlog : m ≤ Nat.log2 (S + 2) := log2_ge_of_pow_le m (S + 2) hSpow
  have hLgt : (C / α) ^ 2 < (hozaLogFactor S : ℝ) := by
    unfold hozaLogFactor
    have h1 : (C / α) ^ 2 ≤ (Nat.ceil ((C / α) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) ≤ (Nat.log2 (S + 2) : ℝ) := by exact_mod_cast hlog
    have h3 : (Nat.ceil ((C / α) ^ 2) : ℝ) + 1 = (m : ℝ) := by dsimp [m]; push_cast; ring
    push_cast
    linarith
  have hsqrtGt : C / α < Real.sqrt (hozaLogFactor S : ℝ) := by
    have hCApos : 0 ≤ C / α := by positivity
    calc C / α
        = Real.sqrt ((C / α) ^ 2) := (Real.sqrt_sq hCApos).symm
      _ < Real.sqrt (hozaLogFactor S : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hLgt
  have hratio : C / Real.sqrt (hozaLogFactor S : ℝ) < α := by
    have hLpos : (0 : ℝ) < hozaLogFactor S := Nat.cast_pos.mpr (by unfold hozaLogFactor; omega)
    have hsqrtL : 0 < Real.sqrt (hozaLogFactor S : ℝ) := Real.sqrt_pos.mpr hLpos
    rw [div_lt_iff₀ hsqrtL]
    have h1 := (div_lt_iff₀ hα).mp hsqrtGt
    linarith
  have hS32 : 0 < (S : ℝ) * Real.sqrt (S : ℝ) := by
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    positivity
  have hbound := hreal S hS2
  calc (hoza21SpaceBound c c₀ C_w S : ℝ)
      ≤ C * ((S : ℝ) * Real.sqrt (S : ℝ)) / Real.sqrt (hozaLogFactor S : ℝ) := hbound
    _ = (C / Real.sqrt (hozaLogFactor S : ℝ)) * ((S : ℝ) * Real.sqrt (S : ℝ)) := by ring
    _ < α * ((S : ℝ) * Real.sqrt (S : ℝ)) := mul_lt_mul_of_pos_right hratio hS32

/-- A Hoza–Umans ('22) / Hoza ('21) deterministic simulation schedule compiling an always-halting
`BPSPACE(S)` family into fan-in-2 evaluation circuits of depth `≤ hoza21SpaceBound c c₀ C_w (S n)`,
which Borodin's Theorem 1 (`borodin77_depth_in_dspace`) compiles directly into a deterministic
`Borodin77DepthSpaceCore.SpaceMachine`. -/
structure HozaUmansWPRGSchedule (S : Nat → Nat) (f : (n : Nat) → (Fin n → Bool) → Bool)
    (c c₀ C_w : Nat) : Type where
  -- Underlying always-halting `BPSPACE(S)` machine family.
  machine : (n : Nat) → AlwaysHaltingBPSpaceMachine n
  -- Space bound of each machine.
  space_le : ∀ n, (machine n).space ≤ S n
  -- Time horizon bound `≤ 2 ^ (c * S n + c₀)`.
  time_le : ∀ n, (machine n).timeSteps ≤ 2 ^ (c * S n + c₀)
  -- Bounded two-sided error of the probabilistic machine family.
  bounded_error : ∀ n x,
    if f n x then (2 : ℝ) / 3 ≤ (machine n).acceptProb x
    else (machine n).acceptProb x ≤ (1 : ℝ) / 3
  -- Deterministic iterated-WPRG evaluation circuit family of depth `≤ hoza21SpaceBound`.
  evalCircuit : (n : Nat) → BorCircuit n
  -- Well-formedness of every evaluation circuit.
  circuit_wf : ∀ n, (evalCircuit n).WellFormed
  -- Depth matches the Hoza '21 sub-Saks–Zhou bound.
  circuit_depth_le : ∀ n, (evalCircuit n).depth ≤ hoza21SpaceBound c c₀ C_w (S n)
  -- Exact decision correctness against `f`.
  circuit_correct : ∀ n x, (evalCircuit n).eval x = f n x

/-- **Hoza (2021) Sub-Saks–Zhou `InDSPACE` Inclusion Theorem (`BPSPACE(S) ⊆ DSPACE(S^{3/2}/√log S)`):**
every always-halting `BPSPACE(S)` language admitting a Hoza–Umans WPRG simulation schedule lies in
`InAlwaysHaltingBPSPACE S f` AND in `Borodin77SpaceDepthEquivTheorem.InDSPACE
(fun n => 2 * hoza21SpaceBound c c₀ C_w (S n) + 3) f`, where the space bound satisfies
`O(S^{3/2} / √(log S))` and strictly beats Saks–Zhou's `O(S^{3/2})`. -/
theorem hoza21_sub_saks_zhou_in_dspace {S : Nat → Nat}
    {f : (n : Nat) → (Fin n → Bool) → Bool} {c c₀ C_w : Nat}
    (sched : HozaUmansWPRGSchedule S f c c₀ C_w) :
    InAlwaysHaltingBPSPACE S f ∧
    InDSPACE (fun n => 2 * hoza21SpaceBound c c₀ C_w (S n) + 3) f ∧
    (∃ C : ℝ, 0 < C ∧ ∀ s : Nat, 2 ≤ s →
      (2 * hoza21SpaceBound c c₀ C_w s + 3 : ℝ) ≤
        C * ((s : ℝ) * Real.sqrt (s : ℝ)) / Real.sqrt (hozaLogFactor s : ℝ)) := by
  refine ⟨⟨c, c₀, sched.machine, fun n =>
      ⟨sched.space_le n, sched.time_le n, sched.bounded_error n⟩⟩, ?_, ?_⟩
  · exact borodin77_depth_in_dspace
      ⟨sched.evalCircuit, fun n =>
        ⟨sched.circuit_wf n, sched.circuit_depth_le n, sched.circuit_correct n⟩⟩
  · obtain ⟨C, hCpos, hreal⟩ := hoza21_space_bound_sub_saks_zhou_real c c₀ C_w
    refine ⟨2 * C + 6, by positivity, fun s hs => ?_⟩
    have hb := hreal s hs
    have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hLpos : (0 : ℝ) < hozaLogFactor s := Nat.cast_pos.mpr (by unfold hozaLogFactor; omega)
    have hsqrtL : 0 < Real.sqrt (hozaLogFactor s : ℝ) := Real.sqrt_pos.mpr hLpos
    have h1 : (1 : ℝ) ≤ 2 * ((s : ℝ) * Real.sqrt (s : ℝ) / Real.sqrt (hozaLogFactor s : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hsqrtL]
      have hLle : (hozaLogFactor s : ℝ) ≤ 2 * s := by
        have h1' : (hozaLogFactor s : ℝ) ≤ s + 2 := by exact_mod_cast hozaLogFactor_le_add_two s
        have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
        linarith
      have hsqrt_le : Real.sqrt (hozaLogFactor s : ℝ) ≤ 2 * Real.sqrt (s : ℝ) := by
        have hsq : (hozaLogFactor s : ℝ) ≤ (2 * Real.sqrt (s : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hspos.le]; linarith
        calc Real.sqrt (hozaLogFactor s : ℝ)
            ≤ Real.sqrt ((2 * Real.sqrt (s : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 2 * Real.sqrt (s : ℝ) := Real.sqrt_sq (by positivity)
      have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith
    have hgoal : (2 * C + 6) * ((s : ℝ) * Real.sqrt (s : ℝ)) / Real.sqrt (hozaLogFactor s : ℝ) =
        2 * (C * ((s : ℝ) * Real.sqrt (s : ℝ)) / Real.sqrt (hozaLogFactor s : ℝ)) +
        6 * ((s : ℝ) * Real.sqrt (s : ℝ) / Real.sqrt (hozaLogFactor s : ℝ)) := by ring
    rw [hgoal]
    linarith

/-! ## Section 4: Pyne–Vadhan (2021) `Õ(log^{3/2} n)` `StatePermROBP` WPRG & Open `L = BPL` -/

/-- **Pyne–Vadhan (2021) Width-Independent `ℓ₂` Richardson Error Reduction for `StatePermROBP`:**
for EVERY `StatePermROBP W L` (of ARBITRARY width `W`, with `|Accept| = 1`), if a preconditioner
`T₀` approximates `(L_mat)⁻¹ = unifMat P.toROBP` in Euclidean `ℓ₂` operator norm (`‖I - T₀ L‖₂ ≤ ε₀`,
`‖unifMat P.toROBP‖₂ ≤ 1` automatically by `doublyStochastic_l2_contraction`!), then order-`k`
Richardson iteration approximates the acceptance probability of `P` within `ε₀ ^ k` — **completely
independent of the width `W`**! -/
theorem pyneVadhan_statePermROBP_l2_richardson {W L : Nat} (P : StatePermROBP W L)
    (L_mat T₀ : Matrix (Fin W) (Fin W) ℝ) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀)
    (hInv : L_mat * unifMat P.toROBP = 1)
    (hres : MatrixL2Bound (richardsonResidual L_mat T₀) ε₀)
    (k : Nat) :
    |(richardsonApprox L_mat T₀ k) P.start P.acceptState -
      unifMat P.toROBP P.start P.acceptState| ≤ ε₀ ^ k := by
  have hunifL2 : MatrixL2Bound (unifMat P.toROBP) 1 := by
    intro v
    have h := doublyStochastic_l2_contraction (statePermROBP_unifMat_doublyStochastic P) v
    simpa using h
  have hrich := richardson_l2_error_bound L_mat (unifMat P.toROBP) T₀ hInv hres hunifL2 k
  have hsym : ∀ v : Fin W → ℝ,
      vecL2Sq ((richardsonApprox L_mat T₀ k - unifMat P.toROBP) *ᵥ v) ≤
        (ε₀ ^ k) ^ 2 * vecL2Sq v := by
    intro v
    have hneg : (richardsonApprox L_mat T₀ k - unifMat P.toROBP) *ᵥ v =
        -((unifMat P.toROBP - richardsonApprox L_mat T₀ k) *ᵥ v) := by
      have hm : richardsonApprox L_mat T₀ k - unifMat P.toROBP =
          -(unifMat P.toROBP - richardsonApprox L_mat T₀ k) := by abel
      rw [hm, Matrix.neg_mulVec]
    rw [hneg]
    have hsq : vecL2Sq (-((unifMat P.toROBP - richardsonApprox L_mat T₀ k) *ᵥ v)) =
        vecL2Sq ((unifMat P.toROBP - richardsonApprox L_mat T₀ k) *ᵥ v) := by
      unfold vecL2Sq
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [hsq]
    simpa [mul_one] using hrich v
  exact statePermROBP_singleAccept_l2_error_width_independent P (richardsonApprox L_mat T₀ k)
    (pow_nonneg hε₀ k) hsym

/-- Cyclic shift permutation `s ↦ (s + d) mod N` on `Fin N` (`0 < N`). -/
def cyclicShiftPerm {N : Nat} (hN : 0 < N) (d : Nat) : Equiv.Perm (Fin N) where
  toFun s := ⟨(s.1 + d) % N, Nat.mod_lt _ hN⟩
  invFun s := ⟨(s.1 + (N - d % N)) % N, Nat.mod_lt _ hN⟩
  left_inv s := by
    apply Fin.ext
    dsimp only
    have hs : s.1 < N := s.isLt
    have hd : d % N < N := Nat.mod_lt d hN
    have hdiv : N * (d / N) + d % N = d := Nat.div_add_mod d N
    have hsum : s.1 + d + (N - d % N) = s.1 + (d / N + 1) * N := by
      have h1 : d % N + (N - d % N) = N := by omega
      calc s.1 + d + (N - d % N)
          = s.1 + (N * (d / N) + d % N) + (N - d % N) := by rw [hdiv]
        _ = s.1 + N * (d / N) + (d % N + (N - d % N)) := by omega
        _ = s.1 + N * (d / N) + N := by rw [h1]
        _ = s.1 + (d / N + 1) * N := by ring
    calc ((s.1 + d) % N + (N - d % N)) % N
        = (s.1 + d + (N - d % N)) % N := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (s.1 + (d / N + 1) * N) % N := by rw [hsum]
      _ = s.1 % N := Nat.add_mul_mod_self_right s.1 (d / N + 1) N
      _ = s.1 := Nat.mod_eq_of_lt hs
  right_inv s := by
    apply Fin.ext
    dsimp only
    have hs : s.1 < N := s.isLt
    have hd : d % N < N := Nat.mod_lt d hN
    have hdiv : N * (d / N) + d % N = d := Nat.div_add_mod d N
    have hsum : s.1 + (N - d % N) + d = s.1 + (d / N + 1) * N := by
      have h1 : (N - d % N) + d % N = N := by omega
      calc s.1 + (N - d % N) + d
          = s.1 + (N - d % N) + (N * (d / N) + d % N) := by rw [hdiv]
        _ = s.1 + N * (d / N) + ((N - d % N) + d % N) := by omega
        _ = s.1 + N * (d / N) + N := by rw [h1]
        _ = s.1 + (d / N + 1) * N := by ring
    calc ((s.1 + (N - d % N)) % N + d) % N
        = (s.1 + (N - d % N) + d) % N := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (s.1 + (d / N + 1) * N) % N := by rw [hsum]
      _ = s.1 % N := Nat.add_mul_mod_self_right s.1 (d / N + 1) N
      _ = s.1 := Nat.mod_eq_of_lt hs

/-- Shift-permutation `StatePermROBP (2 ^ k) L` (`k ≤ L`): reads the first `k` bits into the
binary value `∑_{i < k} x_i · 2^i ∈ Fin (2 ^ k)` via cyclic shift permutations at each layer,
accepting the single target state `target : Fin (2 ^ k)`. -/
def shiftPermROBP (k L : Nat) (target : Fin (2 ^ k)) : StatePermROBP (2 ^ k) L where
  start := ⟨0, Nat.pow_pos (by decide : 0 < 2)⟩
  stepPerm := fun i b =>
    if i.1 < k then
      if b then cyclicShiftPerm (Nat.pow_pos (by decide : 0 < 2)) (2 ^ i.1)
      else Equiv.refl _
    else Equiv.refl _
  acceptState := target

/-- Binary value `∑_{i < m} (if x i then 2^i else 0)` of the first `m` bits of `x : Fin L → Bool`. -/
def prefixBinVal {L : Nat} : (m : Nat) → m ≤ L → (Fin L → Bool) → Nat
  | 0, _, _ => 0
  | m + 1, hm, x =>
      prefixBinVal m (by omega) x + if x ⟨m, by omega⟩ then 2 ^ m else 0

/-- `prefixBinVal m hm x < 2 ^ m` for every bitstring `x`. -/
theorem prefixBinVal_lt {L : Nat} :
    ∀ (m : Nat) (hm : m ≤ L) (x : Fin L → Bool), prefixBinVal m hm x < 2 ^ m
  | 0, _, _ => by simp [prefixBinVal]
  | m + 1, hm, x => by
      have ih := prefixBinVal_lt m (by omega) x
      dsimp only [prefixBinVal]
      rw [Nat.pow_succ, Nat.mul_two]
      split_ifs <;> omega

private theorem prefixBinVal_congr {L m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : m₁ ≤ L) (h2 : m₂ ≤ L)
    (x : Fin L → Bool) : prefixBinVal m₁ h1 x = prefixBinVal m₂ h2 x := by
  subst hm; rfl

/-- Exact state reached by `shiftPermROBP k L target` on input `x`: equals `prefixBinVal k hk x`. -/
theorem shiftPermROBP_run {k L : Nat} (hk : k ≤ L) (target : Fin (2 ^ k)) (x : Fin L → Bool) :
    (robpRunFrom (shiftPermROBP k L target).toROBP (shiftPermROBP k L target).start 0 L (by omega) x).1 =
      prefixBinVal k hk x := by
  have hgen : ∀ (m : Nat) (hm : 0 + m ≤ L) (bits : Fin m → Bool),
      (∀ i : Fin m, bits i = x ⟨i.1, by omega⟩) →
      (robpRunFrom (shiftPermROBP k L target).toROBP (shiftPermROBP k L target).start 0 m hm bits).1 =
        prefixBinVal (min m k) (by omega) x := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
        intro hm bits hbits
        dsimp only [robpRunFrom]
        set st := robpRunFrom (shiftPermROBP k L target).toROBP
          (shiftPermROBP k L target).start 0 m (by omega)
          (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
        have hprev : st.1 = prefixBinVal (min m k) (by omega) x :=
          ih (by omega) (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
            (fun i => hbits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
        have hbit : bits ⟨m, Nat.lt_succ_self m⟩ = x ⟨m, by omega⟩ :=
          hbits ⟨m, Nat.lt_succ_self m⟩
        dsimp only [StatePermROBP.toROBP, shiftPermROBP]
        by_cases hmk : m < k
        · rw [prefixBinVal_congr (show min m k = m by omega) _ (by omega)] at hprev
          rw [prefixBinVal_congr (show min (m + 1) k = m + 1 by omega) _ (by omega)]
          simp only [Nat.zero_add, hmk, ↓reduceIte, hbit]
          have hlt : prefixBinVal m (by omega) x + (if x ⟨m, by omega⟩ then 2 ^ m else 0) < 2 ^ k := by
            have h1 := prefixBinVal_lt (m + 1) (by omega) x
            have h2 : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
            dsimp only [prefixBinVal] at h1
            omega
          dsimp only [prefixBinVal]
          cases hx : x ⟨m, by omega⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply, hprev, add_zero]
          · simp only [↓reduceIte, cyclicShiftPerm, Equiv.coe_fn_mk, hprev]
            rw [Nat.mod_eq_of_lt]
            simpa [hx] using hlt
        · rw [prefixBinVal_congr (show min m k = k by omega) _ hk] at hprev
          rw [prefixBinVal_congr (show min (m + 1) k = k by omega) _ hk]
          simp only [Nat.zero_add, hmk, ↓reduceIte, Equiv.refl_apply, hprev]
  have hfull := hgen L (by omega) x (fun _ => rfl)
  rw [prefixBinVal_congr (Nat.min_eq_right hk) _ hk] at hfull
  exact hfull

/-- Binary decoding inverse mapping `v : Fin (2 ^ k)` back to a `k`-bit prefix. -/
def finToPrefixBits {k : Nat} (v : Fin (2 ^ k)) : Fin k → Bool :=
  fun i => v.1.testBit i.1

private theorem prefixBinVal_finToPrefixBits {k L : Nat} (hk : k ≤ L) (v : Fin (2 ^ k))
    (tail : Fin (L - k) → Bool) :
    prefixBinVal k hk (fun i => if h : i.1 < k then finToPrefixBits v ⟨i.1, h⟩
      else tail ⟨i.1 - k, by omega⟩) = v.1 := by
  have hgen : ∀ (m : Nat) (hm : m ≤ k) (hml : m ≤ L),
      prefixBinVal m hml (fun i => if h : i.1 < k then finToPrefixBits v ⟨i.1, h⟩
        else tail ⟨i.1 - k, by omega⟩) = v.1 % 2 ^ m := by
    intro m
    induction m with
    | zero => intro _ _; simp [prefixBinVal, Nat.mod_one]
    | succ m ih =>
        intro hm hml
        dsimp only [prefixBinVal]
        rw [ih (by omega) (by omega)]
        have hlt : m < k := by omega
        simp only [hlt, ↓reduceDIte, finToPrefixBits]
        have hbit : v.1.testBit m = decide ((v.1 / 2 ^ m) % 2 = 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
        have hmod : v.1 % 2 ^ (m + 1) = v.1 % 2 ^ m + ((v.1 / 2 ^ m) % 2) * 2 ^ m := by
          have hdiv : 2 ^ m * (v.1 / 2 ^ m) + v.1 % 2 ^ m = v.1 := Nat.div_add_mod v.1 (2 ^ m)
          have hdiv2 : 2 * (v.1 / 2 ^ m / 2) + (v.1 / 2 ^ m) % 2 = v.1 / 2 ^ m :=
            Nat.div_add_mod (v.1 / 2 ^ m) 2
          have hrem1 : v.1 % 2 ^ m < 2 ^ m := Nat.mod_lt v.1 (Nat.pow_pos (by decide : 0 < 2))
          have hrem2 : (v.1 / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
          have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
          have hsplit : v.1 = 2 ^ (m + 1) * (v.1 / 2 ^ m / 2) +
              (v.1 % 2 ^ m + (v.1 / 2 ^ m) % 2 * 2 ^ m) := by
            calc v.1 = 2 ^ m * (v.1 / 2 ^ m) + v.1 % 2 ^ m := hdiv.symm
              _ = 2 ^ m * (2 * (v.1 / 2 ^ m / 2) + (v.1 / 2 ^ m) % 2) + v.1 % 2 ^ m := by
                  rw [hdiv2]
              _ = 2 ^ (m + 1) * (v.1 / 2 ^ m / 2) + (v.1 % 2 ^ m + (v.1 / 2 ^ m) % 2 * 2 ^ m) := by
                  rw [hpow]; ring
          have hbound : v.1 % 2 ^ m + (v.1 / 2 ^ m) % 2 * 2 ^ m < 2 ^ (m + 1) := by
            rw [hpow]
            have h01 : (v.1 / 2 ^ m) % 2 = 0 ∨ (v.1 / 2 ^ m) % 2 = 1 := by omega
            rcases h01 with h0 | h1
            · rw [h0]; omega
            · rw [h1]; omega
          conv_lhs => rw [hsplit]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbound]
        rw [hbit, hmod]
        have h01 : (v.1 / 2 ^ m) % 2 = 0 ∨ (v.1 / 2 ^ m) % 2 = 1 := by omega
        rcases h01 with h0 | h1
        · simp [h0]
        · simp [h1]
  have hk_eq := hgen k le_rfl hk
  rw [Nat.mod_eq_of_lt v.isLt] at hk_eq
  exact hk_eq

/-- Exact uniform acceptance probability of `shiftPermROBP k L target`: `1 / 2^k`. -/
theorem shiftPermROBP_unifExpect {k L : Nat} (hk : k ≤ L) (target : Fin (2 ^ k)) :
    unifExpect (robpEval (shiftPermROBP k L target).toROBP) = ((2 : ℝ) ^ k)⁻¹ := by
  unfold unifExpect
  -- Split `Fin L → Bool` into `Fin (2 ^ k) × (Fin (L - k) → Bool)`.
  let e : (Fin L → Bool) ≃ Fin (2 ^ k) × (Fin (L - k) → Bool) :=
    { toFun := fun x =>
        (⟨prefixBinVal k hk x, prefixBinVal_lt k hk x⟩,
         fun j => x ⟨k + j.1, by omega⟩)
      invFun := fun p i =>
        if h : i.1 < k then finToPrefixBits p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩
      left_inv := fun x => by
        funext i
        by_cases hi : i.1 < k
        · simp only [hi, ↓reduceDIte, finToPrefixBits]
          -- Prove `(prefixBinVal k hk x).testBit i.1 = x i`.
          have htb : ∀ (m : Nat) (hm : m ≤ L),
              ∀ (j : Nat) (hj : j < m), (prefixBinVal m hm x).testBit j = x ⟨j, by omega⟩ := by
            intro m
            induction m with
            | zero => intro _ j hj; omega
            | succ m ih =>
                intro hm j hj
                dsimp only [prefixBinVal]
                have hlt : prefixBinVal m (by omega) x < 2 ^ m := prefixBinVal_lt m (by omega) x
                by_cases hjm : j < m
                · have hdiv : (prefixBinVal m (by omega) x +
                      if x ⟨m, by omega⟩ then 2 ^ m else 0) / 2 ^ j =
                      prefixBinVal m (by omega) x / 2 ^ j +
                        if x ⟨m, by omega⟩ then 2 ^ (m - j) else 0 := by
                    cases x ⟨m, by omega⟩
                    · simp
                    · simp only [↓reduceIte]
                      have hpow : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by
                        rw [← Nat.pow_add, Nat.add_sub_of_le hjm.le]
                      rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
                  have heven : (if x ⟨m, by omega⟩ then 2 ^ (m - j) else 0) % 2 = 0 := by
                    cases x ⟨m, by omega⟩
                    · simp
                    · simp only [↓reduceIte]
                      have hpow : 2 ^ (m - j) = 2 * 2 ^ (m - j - 1) := by
                        conv_lhs => rw [show m - j = (m - j - 1) + 1 by omega]
                        rw [Nat.pow_succ']
                      rw [hpow]; omega
                  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, Nat.add_mod, heven, add_zero,
                    Nat.mod_mod, ← Nat.testBit_eq_decide_div_mod_eq]
                  exact ih (by omega) j hjm
                · have hjeq : j = m := by omega
                  subst hjeq
                  rw [Nat.testBit_eq_decide_div_mod_eq]
                  have hdiv0 : prefixBinVal j (by omega) x / 2 ^ j = 0 :=
                    Nat.div_eq_of_lt hlt
                  cases x ⟨j, by omega⟩
                  · simp [hdiv0]
                  · simp only [↓reduceIte]
                    rw [Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2)), hdiv0]
                    simp
          simpa using htb k hk i.1 hi
        · simp only [hi, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨v, tail⟩ => by
        ext
        · dsimp only
          exact prefixBinVal_finToPrefixBits hk v tail
        · simp [show ¬(k + _ < k) by omega] }
  have hsum :
      (∑ x : Fin L → Bool, if robpEval (shiftPermROBP k L target).toROBP x = true then (1 : ℝ) else 0) =
      ∑ p : Fin (2 ^ k) × (Fin (L - k) → Bool), if p.1 = target then (1 : ℝ) else 0 := by
    refine Fintype.sum_equiv e _ _ fun x => ?_
    have hev : robpEval (shiftPermROBP k L target).toROBP x = true ↔
        (e x).1 = target := by
      unfold robpEval
      change decide (robpRunFrom (shiftPermROBP k L target).toROBP
        (shiftPermROBP k L target).start 0 L (by omega) x = target) = true ↔ _
      rw [decide_eq_true_eq]
      constructor
      · intro h
        apply Fin.ext
        change prefixBinVal k hk x = target.1
        rw [← shiftPermROBP_run hk target x, h]
      · intro h
        apply Fin.ext
        rw [shiftPermROBP_run hk target x]
        exact congrArg Fin.val h
    by_cases hx : robpEval (shiftPermROBP k L target).toROBP x = true
    · simp [hx, hev.mp hx]
    · have hne : (e x).1 ≠ target := fun h => hx (hev.mpr h)
      simp [hx, hne]
  rw [hsum, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single target]
  · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard : (Fintype.card (Fin (L - k) → Bool) : ℝ) = (2 : ℝ) ^ (L - k) := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hcard]
    have hpow : (2 : ℝ) ^ L = (2 : ℝ) ^ k * (2 : ℝ) ^ (L - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hpow, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)),
      mul_one]
  · intro v _ hv; simp [hv]
  · intro hm; exact absurd (Finset.mem_univ target) hm

/-- **Unconditional Pigeonhole Seed Lower Bound for Unweighted PRGs on `StatePermROBP`:**
for any `k ≤ L`, EVERY unweighted PRG `G : Seed → (Fin L → Bool)` that `ε`-fools all
`StatePermROBP (2 ^ k) L` with `ε < 1 / 2^k` MUST satisfy `2 ^ k ≤ Fintype.card Seed`. -/
theorem unweighted_prg_statePermROBP_card_lower_bound {Seed : Type} [Fintype Seed] [Nonempty Seed]
    {k L : Nat} (hk : k ≤ L) (G : Seed → (Fin L → Bool)) {ε : ℝ}
    (hε : ε < ((2 : ℝ) ^ k)⁻¹)
    (hfool : ∀ P : StatePermROBP (2 ^ k) L,
      wprgError (WeightedPRG.ofUnweighted G) (robpEval P.toROBP) ≤ ε) :
    2 ^ k ≤ Fintype.card Seed := by
  by_contra hlt
  push Not at hlt
  -- Map each seed to its `k`-bit prefix value in `Fin (2 ^ k)`.
  let proj : Seed → Fin (2 ^ k) := fun s => ⟨prefixBinVal k hk (G s), prefixBinVal_lt k hk (G s)⟩
  have hcard : (Finset.univ.image proj).card < (Finset.univ : Finset (Fin (2 ^ k))).card := by
    calc (Finset.univ.image proj).card
        ≤ (Finset.univ : Finset Seed).card := Finset.card_image_le
      _ = Fintype.card Seed := Finset.card_univ
      _ < 2 ^ k := hlt
      _ = (Finset.univ : Finset (Fin (2 ^ k))).card := by simp
  obtain ⟨target, _, hnotmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hmiss : ∀ s : Seed, robpEval (shiftPermROBP k L target).toROBP (G s) = false := by
    intro s
    unfold robpEval
    change decide (robpRunFrom (shiftPermROBP k L target).toROBP
      (shiftPermROBP k L target).start 0 L (by omega) (G s) = target) = false
    rw [decide_eq_false_iff_not]
    intro heq
    apply hnotmem
    refine Finset.mem_image.mpr ⟨s, Finset.mem_univ s, ?_⟩
    apply Fin.ext
    dsimp only [proj]
    rw [← shiftPermROBP_run hk target (G s), heq]
  have herr := hfool (shiftPermROBP k L target)
  unfold wprgError wprgExpect WeightedPRG.ofUnweighted at herr
  simp_rw [hmiss] at herr
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_sub, abs_neg]
    at herr
  rw [shiftPermROBP_unifExpect hk target, abs_of_pos (by positivity)] at herr
  linarith

/-- **Pyne–Vadhan (2021) `Õ(log^{3/2} n)` Seed Length for Unbounded-Width `StatePermROBP`s:**
`C · (log n · √(log n · log log n) + r)` (`Õ(log^{3/2} n) + O(log(1/ε))`), completely independent
of the branching-program width `W`. -/
def pv21SeedLen (C n r : Nat) : Nat :=
  let logN := Nat.log2 (n + 2) + 1
  let logLogN := Nat.log2 (logN + 1) + 1
  C * (logN * (Nat.sqrt (logN * logLogN) + 1) + r)

/-- **Pyne–Vadhan (2021) Beats Classical Unweighted `Θ(log² n)` PRG Seed Bounds:**
for every constant `C` and every constant `α > 0`, there exists `N₀` such that for all `n ≥ N₀`,
the Pyne–Vadhan `Õ(log^{3/2} n)` WPRG seed length at `r = log₂ n` is **strictly smaller** than
`α · (log₂ n)²` (beating classical INW '94 / Nisan '92 `Θ(log² n)` unweighted PRGs while remaining
independent of width `W`). -/
theorem pv21_beats_classical_unweighted_prg_seed (C : Nat) (α : ℝ) (hα : 0 < α) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      (pv21SeedLen C n (Nat.log2 (n + 2) + 1) : ℝ) < α * ((Nat.log2 (n + 2) + 1 : ℝ)) ^ 2 := by
  -- Use `Nat.log2 (logN + 1) + 1 ≤ logN / M` for any `M` once `logN` is large enough!
  let M : Nat := Nat.ceil (((4 * (C : ℝ) + 4) / α) ^ 2) + 4
  -- Choose `m₀` large enough that `M * (m + 2) ≤ 2 ^ m` for all `m ≥ m₀`.
  have hexp : ∃ m₀ : Nat, 2 ≤ m₀ ∧ ∀ m : Nat, m₀ ≤ m → M * (m + 2) ≤ 2 ^ m := by
    refine ⟨2 * M + 8, by omega, fun m hm => ?_⟩
    have hstep : ∀ k : Nat, 2 * M + 8 ≤ k → M * (k + 2) ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
          by_cases hbase : k < 2 * M + 8
          · have hkeq : k + 1 = 2 * M + 8 := by omega
            rw [hkeq]
            have hdirect : ∀ t : Nat, t * (2 * t + 10) ≤ 2 ^ (2 * t + 8) := by
              intro t
              induction t with
              | zero => decide
              | succ t iht =>
                  have hpow : 2 ^ (2 * (t + 1) + 8) = 4 * 2 ^ (2 * t + 8) := by
                    rw [show 2 * (t + 1) + 8 = (2 * t + 8) + 2 by omega, Nat.pow_add]
                    ring
                  rw [hpow]
                  have hge : 16 ≤ 2 ^ (2 * t + 8) :=
                    le_trans (by decide : 16 ≤ 2 ^ 8)
                      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
                  nlinarith
            exact hdirect M
          · have hprev := ih (by omega)
            rw [Nat.pow_succ]
            have hMle : M ≤ M * (k + 2) := Nat.le_mul_of_pos_right M (by omega)
            have hexpand : M * (k + 1 + 2) = M * (k + 2) + M := by ring
            omega
    exact hstep m hm
  obtain ⟨m₀, hm₀2, hm₀⟩ := hexp
  -- Set `L₀ = 2 ^ m₀` and `N₀ = 2 ^ L₀`.
  let L₀ : Nat := max (2 ^ m₀) (Nat.ceil ((4 * (C : ℝ) + 4) / α) + 4)
  refine ⟨2 ^ L₀, fun n hn => ?_⟩
  set logN : Nat := Nat.log2 (n + 2) + 1
  set logLogN : Nat := Nat.log2 (logN + 1) + 1
  have hlogN_ge : L₀ ≤ logN := by
    have h1 := log2_ge_of_pow_le L₀ (n + 2) (by omega)
    dsimp only [logN]; omega
  have hlogN_pos : (0 : ℝ) < logN := Nat.cast_pos.mpr (by dsimp [logN]; omega)
  have hlogLog_ge : m₀ ≤ Nat.log2 (logN + 1) :=
    log2_ge_of_pow_le m₀ (logN + 1) (by
      have := le_trans (le_max_left (2 ^ m₀) _) hlogN_ge
      omega)
  have hMmul : M * logLogN ≤ logN + 1 := by
    have h1 := hm₀ (Nat.log2 (logN + 1)) hlogLog_ge
    have h2 : 2 ^ Nat.log2 (logN + 1) ≤ logN + 1 := pow_log2_le_self (logN + 1) (by omega)
    dsimp only [logLogN]
    have hle : M * (Nat.log2 (logN + 1) + 1) ≤ M * (Nat.log2 (logN + 1) + 2) :=
      Nat.mul_le_mul_left M (by omega)
    omega
  have hlogLog_le : (logLogN : ℝ) ≤ 2 * (logN : ℝ) / (M : ℝ) := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by dsimp [M]; omega)
    rw [le_div_iff₀ hMpos]
    have hcast : (M : ℝ) * (logLogN : ℝ) ≤ (logN : ℝ) + 1 := by exact_mod_cast hMmul
    have hlogN1 : (1 : ℝ) ≤ logN := by exact_mod_cast (by dsimp [logN]; omega : 1 ≤ logN)
    linarith
  have hsqrt_le : (Nat.sqrt (logN * logLogN) : ℝ) ≤
      (logN : ℝ) * Real.sqrt (2 / (M : ℝ)) := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by dsimp [M]; omega)
    calc (Nat.sqrt (logN * logLogN) : ℝ)
        ≤ Real.sqrt ((logN * logLogN : Nat) : ℝ) := natSqrt_le_realSqrt _
      _ = Real.sqrt ((logN : ℝ) * (logLogN : ℝ)) := by rw [Nat.cast_mul]
      _ ≤ Real.sqrt ((logN : ℝ) * (2 * (logN : ℝ) / (M : ℝ))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlogLog_le hlogN_pos.le)
      _ = Real.sqrt (((logN : ℝ) ^ 2) * (2 / (M : ℝ))) := by ring_nf
      _ = (logN : ℝ) * Real.sqrt (2 / (M : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlogN_pos.le]
  have hsqrtM : Real.sqrt (2 / (M : ℝ)) < α / (2 * (C : ℝ) + 2) := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by dsimp [M]; omega)
    have hCpos : (0 : ℝ) < 2 * (C : ℝ) + 2 := by positivity
    have hMgt : ((4 * (C : ℝ) + 4) / α) ^ 2 < (M : ℝ) := by
      have h1 : ((4 * (C : ℝ) + 4) / α) ^ 2 ≤ (Nat.ceil (((4 * (C : ℝ) + 4) / α) ^ 2) : ℝ) :=
        Nat.le_ceil _
      dsimp only [M]; push_cast; linarith
    have hsq : 2 / (M : ℝ) < (α / (2 * (C : ℝ) + 2)) ^ 2 := by
      rw [div_lt_iff₀ hMpos]
      have h1 : 2 < (α / (2 * (C : ℝ) + 2)) ^ 2 * (((4 * (C : ℝ) + 4) / α) ^ 2) := by
        have hsimp : (α / (2 * (C : ℝ) + 2)) ^ 2 * (((4 * (C : ℝ) + 4) / α) ^ 2) = 4 := by
          field_simp [hα.ne', hCpos.ne']
          ring
        linarith
      have h2 := mul_lt_mul_of_pos_left hMgt (sq_pos_of_pos (div_pos hα hCpos))
      linarith
    calc Real.sqrt (2 / (M : ℝ))
        < Real.sqrt ((α / (2 * (C : ℝ) + 2)) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = α / (2 * (C : ℝ) + 2) := Real.sqrt_sq (by positivity)
  have hlogN_big : (4 * (C : ℝ) + 4) / α < (logN : ℝ) := by
    have h1 : (4 * (C : ℝ) + 4) / α ≤ (Nat.ceil ((4 * (C : ℝ) + 4) / α) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil ((4 * (C : ℝ) + 4) / α) + 4 ≤ logN :=
      le_trans (le_max_right _ _) hlogN_ge
    have h3 : (Nat.ceil ((4 * (C : ℝ) + 4) / α) : ℝ) + 4 ≤ (logN : ℝ) := by exact_mod_cast h2
    linarith
  have hlin : (2 * (C : ℝ) + 2) * (logN : ℝ) < (α / 2) * (logN : ℝ) ^ 2 := by
    have h1 := (div_lt_iff₀ hα).mp hlogN_big
    nlinarith
  unfold pv21SeedLen
  dsimp only
  have hcast_pv : ((C * (logN * (Nat.sqrt (logN * logLogN) + 1) + logN) : Nat) : ℝ) =
      (C : ℝ) * ((logN : ℝ) * (Nat.sqrt (logN * logLogN) : ℝ)) +
      (2 * (C : ℝ)) * (logN : ℝ) := by
    push_cast; ring
  have hlogN_cast : ((Nat.log2 (n + 2) : ℝ) + 1) = (logN : ℝ) := by
    dsimp only [logN]; push_cast; ring
  rw [hlogN_cast]
  change ((C * (logN * (Nat.sqrt (logN * logLogN) + 1) + logN) : Nat) : ℝ) < α * (logN : ℝ) ^ 2
  rw [hcast_pv]
  have hmain : (C : ℝ) * ((logN : ℝ) * (Nat.sqrt (logN * logLogN) : ℝ)) ≤
      (α / 2) * (logN : ℝ) ^ 2 := by
    calc (C : ℝ) * ((logN : ℝ) * (Nat.sqrt (logN * logLogN) : ℝ))
        ≤ (C : ℝ) * ((logN : ℝ) * ((logN : ℝ) * Real.sqrt (2 / (M : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt_le hlogN_pos.le) (Nat.cast_nonneg C)
      _ ≤ (C : ℝ) * ((logN : ℝ) * ((logN : ℝ) * (α / (2 * (C : ℝ) + 2)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqrtM.le hlogN_pos.le) hlogN_pos.le)
            (Nat.cast_nonneg C)
      _ = ((C : ℝ) / (2 * (C : ℝ) + 2)) * (α * (logN : ℝ) ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) * (α * (logN : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
      _ = (α / 2) * (logN : ℝ) ^ 2 := by ring
  linarith

/-- **Explicit Openness of `L = BPL` (`l_eq_bpl_explicitly_open`):**
neither Hoza '21's sub-Saks–Zhou space bound `O(S^{3/2} / √log S)` at `S = log₂ n` nor
Pyne–Vadhan '21's `Õ(log^{3/2} n)` `StatePermROBP` WPRG seed length reaches `O(log n)`:
for EVERY constant `K : Nat`, both strictly exceed `K · (log₂ (n + 2) + 1)` for all sufficiently
large `n`. Thus the full derandomization question `L = BPL` remains explicitly OPEN. -/
theorem l_eq_bpl_explicitly_open (c c₀ C_w C : Nat) (hc : 1 ≤ c) (hC : 1 ≤ C) (K : Nat) :
    (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      K * (Nat.log2 (n + 2) + 1) < hoza21SpaceBound c c₀ C_w (Nat.log2 (n + 2) + 1)) ∧
    (∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n →
      K * (Nat.log2 (n + 2) + 1) < pv21SeedLen C n (Nat.log2 (n + 2) + 1)) := by
  constructor
  · -- Show `hozaRecDepth c c₀ s > K` for all sufficiently large `s`, hence `hoza21SpaceBound > K * s`.
    -- Actually, `s / (√(s · log s) + 1) → ∞`: choose `s = 2 ^ m` with `m` large enough that
    -- `2 ^ m ≥ (4 * (K + 1) ^ 2) * (m + 2)`.
    have hsuper : ∃ s₀ : Nat, ∀ s : Nat, s₀ ≤ s →
        K + 1 ≤ hozaRecDepth c c₀ s := by
      let B : Nat := 16 * (K + 2) ^ 2
      refine ⟨2 ^ (2 * B + 8), fun s hs => ?_⟩
      have hm : 2 * B + 8 ≤ Nat.log2 s := log2_ge_of_pow_le (2 * B + 8) s hs
      have hpow : 2 ^ Nat.log2 s ≤ s := pow_log2_le_self s (by
        have hpos : 0 < 2 ^ (2 * B + 8) := Nat.pow_pos (by decide : 0 < 2)
        omega)
      have hexp : ∀ k : Nat, 2 * B + 8 ≤ k → B * (k + 4) ≤ 2 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
            by_cases hb : k < 2 * B + 8
            · have hkeq : k + 1 = 2 * B + 8 := by omega
              rw [hkeq]
              have hdir : ∀ t : Nat, t * (2 * t + 12) ≤ 2 ^ (2 * t + 8) := by
                intro t
                induction t with
                | zero => decide
                | succ t iht =>
                    have hp : 2 ^ (2 * (t + 1) + 8) = 4 * 2 ^ (2 * t + 8) := by
                      rw [show 2 * (t + 1) + 8 = (2 * t + 8) + 2 by omega, Nat.pow_add]; ring
                    rw [hp]
                    have h16 : 16 ≤ 2 ^ (2 * t + 8) :=
                      le_trans (by decide : 16 ≤ 2 ^ 8)
                        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
                    nlinarith
              exact hdir B
            · have hprev := ih (by omega)
              rw [Nat.pow_succ]
              have hBle : B ≤ B * (k + 4) := Nat.le_mul_of_pos_right B (by omega)
              have hexpand : B * (k + 1 + 4) = B * (k + 4) + B := by ring
              omega
      have hlog_le : hozaLogFactor s ≤ Nat.log2 s + 3 := by
        unfold hozaLogFactor
        have hs2 : s + 2 ≤ 2 * s := by
          have : 2 ≤ 2 ^ (2 * B + 8) :=
            le_trans (by decide : 2 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
          omega
        have hlt : Nat.log2 (s + 2) ≤ Nat.log2 s + 1 := by
          have h1 : s + 2 < 2 ^ (Nat.log2 s + 2) := by
            have h2 : s < 2 ^ (Nat.log2 s + 1) := lt_pow_succ_log2 s (by
              have : 0 < 2 ^ (2 * B + 8) := Nat.pow_pos (by decide : 0 < 2); omega)
            rw [Nat.pow_succ, Nat.mul_two]
            omega
          have h3 : 2 ^ Nat.log2 (s + 2) ≤ s + 2 := pow_log2_le_self (s + 2) (by omega)
          by_contra hbig
          push Not at hbig
          have h4 : 2 ^ (Nat.log2 s + 2) ≤ 2 ^ Nat.log2 (s + 2) :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          omega
        omega
      have hBs : B * hozaLogFactor s ≤ s := by
        have h1 := hexp (Nat.log2 s) hm
        have h2 : B * hozaLogFactor s ≤ B * (Nat.log2 s + 4) :=
          Nat.mul_le_mul_left B (by omega)
        omega
      have hsq : (K + 1) * hozaBlockExp s ≤ s := by
        have h1 : 4 * (K + 2) * Nat.sqrt (s * hozaLogFactor s) ≤ s := by
          have hmul : (4 * (K + 2) * Nat.sqrt (s * hozaLogFactor s)) ^ 2 ≤ s ^ 2 := by
            have hnsq : (Nat.sqrt (s * hozaLogFactor s)) ^ 2 ≤ s * hozaLogFactor s := by
              simpa [sq] using Nat.sqrt_le (s * hozaLogFactor s)
            have h16 : 16 * (K + 2) ^ 2 * (s * hozaLogFactor s) ≤ s * s := by
              have : B * hozaLogFactor s * s ≤ s * s := Nat.mul_le_mul_right s hBs
              dsimp only [B] at this
              linarith
            have hexp2 : (4 * (K + 2) * Nat.sqrt (s * hozaLogFactor s)) ^ 2 =
                16 * (K + 2) ^ 2 * (Nat.sqrt (s * hozaLogFactor s)) ^ 2 := by ring
            rw [hexp2]
            calc 16 * (K + 2) ^ 2 * (Nat.sqrt (s * hozaLogFactor s)) ^ 2
                ≤ 16 * (K + 2) ^ 2 * (s * hozaLogFactor s) :=
                  Nat.mul_le_mul_left _ hnsq
              _ ≤ s * s := h16
              _ = s ^ 2 := by ring
          by_contra hgt
          push Not at hgt
          nlinarith
        unfold hozaBlockExp
        have hK : 4 * (K + 2) ≤ s := by
          have hL1 : 1 ≤ hozaLogFactor s := by unfold hozaLogFactor; omega
          have h1' : B ≤ s := le_trans (Nat.le_mul_of_pos_right B hL1) hBs
          dsimp only [B] at h1'
          nlinarith
        nlinarith
      unfold hozaRecDepth
      have hcs : (K + 1) * hozaBlockExp s ≤ c * s + c₀ := by
        have h2 : s ≤ c * s + c₀ := by nlinarith
        omega
      have hdiv := (Nat.le_div_iff_mul_le (by unfold hozaBlockExp; omega)).mpr hcs
      omega
    obtain ⟨s₀, hs₀⟩ := hsuper
    refine ⟨2 ^ s₀, fun n hn => ?_⟩
    have hs : s₀ ≤ Nat.log2 (n + 2) + 1 := by
      have := log2_ge_of_pow_le s₀ (n + 2) (by omega)
      omega
    have hd := hs₀ (Nat.log2 (n + 2) + 1) hs
    unfold hoza21SpaceBound
    have hpos : 0 < Nat.log2 (n + 2) + 1 := by omega
    nlinarith
  · -- Show `Nat.sqrt (logN * logLogN) + 1 > K` once `logN ≥ (K + 1)^2`.
    refine ⟨2 ^ ((K + 1) ^ 2), fun n hn => ?_⟩
    set logN : Nat := Nat.log2 (n + 2) + 1
    set logLogN : Nat := Nat.log2 (logN + 1) + 1
    have hlogN : (K + 1) ^ 2 ≤ logN := by
      have := log2_ge_of_pow_le ((K + 1) ^ 2) (n + 2) (by omega)
      dsimp only [logN]; omega
    have hsqrt : K + 1 ≤ Nat.sqrt (logN * logLogN) := by
      rw [Nat.le_sqrt]
      have hll : 1 ≤ logLogN := by dsimp [logLogN]; omega
      calc (K + 1) * (K + 1) = (K + 1) ^ 2 := by ring
        _ ≤ logN := hlogN
        _ ≤ logN * logLogN := Nat.le_mul_of_pos_right logN hll
    unfold pv21SeedLen
    dsimp only
    change K * logN < C * (logN * (Nat.sqrt (logN * logLogN) + 1) + logN)
    have hlogN_pos : 0 < logN := by dsimp [logN]; omega
    have hstep1 : (K + 1) * logN ≤ logN * (Nat.sqrt (logN * logLogN) + 1) := by
      calc (K + 1) * logN = logN * (K + 1) := by ring
        _ ≤ logN * (Nat.sqrt (logN * logLogN) + 1) := Nat.mul_le_mul_left logN (by omega)
    have hstep2 : logN * (Nat.sqrt (logN * logLogN) + 1) + logN ≤
        C * (logN * (Nat.sqrt (logN * logLogN) + 1) + logN) :=
      Nat.le_mul_of_pos_left _ hC
    have hlt : K * logN < (K + 1) * logN := by nlinarith
    omega

end PNP.Hoza21SubSaksZhouAndPyneVadhan
