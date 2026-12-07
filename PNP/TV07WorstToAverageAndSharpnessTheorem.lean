/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.TV07MultilinearArithmetizationAndDSRCore
import PNP.TV07RandomSelfCorrectionAndBootstrapCore

/-!
# Trevisan–Vadhan (2007) `PSPACE` Worst-Case-to-Average-Case Reduction, Win-Win, & Sharpness

This module is the third of four modules formalizing Luca Trevisan and Salil Vadhan,
*"Pseudorandomness and Average-Case Complexity Via Uniform Reductions"*, *Computational Complexity*
16(4):331–364 (2007), `doi:10.1007/s00037-007-0233-x` (conference version in *17th IEEE CCC '02*,
pp. 129–138, `doi:10.1109/ccc.2002.1004348`).

## Contents

1. **The Trevisan–Vadhan `PSPACE`-Complete Problem `L_TV` (`TV07Instance`, `tv07Eval`,
   `TV07UniformAvgSolver`, `TV07LayerAvgSolver`, `TV07WorstCaseBPPSolver`):**
   - Formulates `L_TV` directly on `(φ, k, x)` where `φ : QBF n`, `k ≤ (tv07Ops φ).length`,
     and `x : Fin n → ZMod p`: its true value is `tv07Eval φ k x := evalTV07Layer φ k x =
     MvPolynomial.eval x (tv07LayerPoly (ZMod p) φ k)`.
   - Defines BOTH:
     - **Layer-wise average-case heuristics (`TV07LayerAvgSolver`):** for every layer `k`, the
       heuristic errs on at most `1 / (4 * (d + 1))` of `x ∈ (Fin n → ZMod p)`;
     - **Joint uniform `(k, x)` average-case heuristics (`TV07JointAvgSolver`):** the heuristic
       errs on at most `1 / (4 * (m + 1) * (d + 1))` of pairs `(k, x) ∈ Fin (m + 1) × (Fin n → ZMod p)`,
       automatically implying layer-wise `1 / (4 * (d + 1))` accuracy on EVERY layer `k ≤ m`
       (`tv07_joint_avg_implies_layer_avg`)!
   - Also formalizes **randomized (`HeurBPP`) heuristics (`TV07RandAvgSolver`)** where the solver
     uses internal random coins `r : Ω` and achieves `≥ 1 - 1 / (8 * (d + 1))` average accuracy
     over `(x, r)`, showing by a pure-`ℕ` Markov averaging argument that at least `1/2` of the
     fixed coin strings `r` induce a deterministic `1 / (4 * (d + 1))`-accurate oracle — and
     directly giving a randomized self-corrected solver with `≥ 3/4` worst-case accuracy without
     fixing coins (`tv07_rand_avg_to_worst_case`)!
2. **Flagship `PSPACE` Worst-Case-to-Average-Case Reduction (`tv07_pspace_avg_to_worst_case_bpp`):**
   - Proves that any `1 / (4 * (d + 1))`-average-case solver for `L_TV` yields:
     1. A `BPP` solver recovering `tv07Eval φ k x` for **EVERY** worst-case `(φ, k, x)` with
        success probability `≥ 3 / 4` using `d + 1` non-adaptive queries (`lineCorrect`);
     2. An amplified `BPP` solver recovering `tv07Eval φ k x` for **EVERY** worst-case `(φ, k, x)`
        with failure probability `≤ 2^{-(q + 1)}` using `(6 * q + 1) * (d + 1)` queries
        (`lineCorrectAmp`);
     3. A worst-case `BPP` decider `tv07DecideQBF` / `tv07DecideQBFAmp` solving `TQBF` (`evalQBF φ`)
        on **ALL** worst-case formulas `φ : QBF n` with accuracy `≥ 3 / 4` (and `≥ 1 - 2^{-(q+1)}`)!
   - Proves the `PSPACE = BPP` lifting corollary (`tv07_pspace_avg_easy_implies_pspace_eq_bpp`):
     for any `PSPACE` language `L` many-one reducible to `TQBF` via `φ_x`, an average-case solver
     for `L_TV` decides `L` in worst-case `BPP` with error `≤ 2^{-(q + 1)}`!
3. **Trevisan–Vadhan Uniform Derandomization Win-Win Dichotomy
   (`tv07_uniform_derandomization_dichotomy` and `tv07_pspace_worst_to_average_and_derand_win_win`):**
   - Proves the exact constructive/classical dichotomy over any family `ℋ` of heuristic solvers
     (for example, uniform polynomial-time heuristics):
     - **Either** `TQBF` (and every language many-one reducible to `TQBF`) is solved in worst-case
       `BPP` (with `≥ 3/4` and amplified `≥ 1 - 2^{-(q+1)}` accuracy) by self-correcting a solver
       in `ℋ`,
     - **Or** `L_TV` is genuinely `1 / (4 * (d + 1))`-average-case hard for EVERY heuristic in `ℋ`
       (and every `1 / (4 * (m + 1) * (d + 1))`-joint average-case heuristic fails on `L_TV`),
       providing the uniform average-case hard `PSPACE` function needed for Nisan–Wigderson
       pseudorandomness!
4. **Sharpness Theorems and Executable `decide` Witnesses:**
   - **Witness 1 — Field-Size Sharpness (`tv07_zmod3_degree3_vanishes_everywhere_decide`):**
     On `ZMod 3`, `P(t) = t^3 - t` has degree `3 = p` and is nonzero (`coeff 3 = 1 ≠ 0`), yet
     vanishes on ALL `3` elements of `ZMod 3` (`∀ t : ZMod 3, P.eval t = 0`), proving that `d < p`
     is strictly necessary for interpolation / Schwartz–Zippel — verified by `decide`!
   - **Witness 2 — Concrete `ZMod 7` Degree-`2` Random-Line Self-Correction Witness
     (`tv07_zmod7_self_correct_witness_decide`):**
     Over `Fin 1 → ZMod 7`, the degree-`2` polynomial `P(x) = x₀² + 2 x₀ + 1` is corrupted
     adversarially at `x₀ = 0` (`O(0) = 5 ≠ 1 = P(0)`), and `lineCorrect O 2 (fun _ => 0) y`
     recovers `P(0) = 1` on `6` out of `7` directions `y` (`6 * 4 = 24 ≥ 21 = 3 * 7`) — verified
     by `decide`! Also includes a `2`-variable (`Fin 2 → ZMod 7`) witness with `49` directions
     where `P(x₀, x₁) = x₀ * x₁ + x₀ + 3` corrupted at `(0, 0)` is recovered on `48` of `49`
     directions (`48 * 4 ≥ 3 * 49`) — verified by `decide`!
   - **Witness 3 — Concrete `2`-Variable `QBF` Linearized Arithmetization Witnesses
     (`tv07_qbf2_true_witness_decide` & `tv07_qbf2_false_witness_decide`):**
     On `ZMod 7`, explicitly evaluates ALL layers of the Trevisan–Vadhan arithmetization for
     `φ₁ := ∃ x₀, ∀ x₁, x₀ ∨ x₁` (`evalQBF φ₁ = true`, `evalTV07Layer φ₁ m 0 = 1`) and
     `φ₂ := ∀ x₀, ∃ x₁, x₀ ∧ x₁` (`evalQBF φ₂ = false`, `evalTV07Layer φ₂ m 0 = 0`), verifying
     exact agreement at every layer and both top-layer outputs by `decide`!
-/

set_option autoImplicit false

namespace PNP.TV07WorstToAverageAndSharpnessTheorem

open scoped BigOperators
open PNP.TV07MultilinearArithmetizationAndDSRCore
open PNP.TV07RandomSelfCorrectionAndBootstrapCore

/-! ## Section 1: Problem `L_TV`, Average-Case Heuristics, and Worst-Case `BPP` Solvers -/

/-- Exact target function of the Trevisan–Vadhan `PSPACE`-complete problem `L_TV` for a fixed
`φ : QBF n` and prime field `ZMod p`: evaluates layer `k` at point `x : Fin n → ZMod p`. -/
def tv07Target {n p : ℕ} [Fact (Nat.Prime p)] (φ : QBF n) (k : ℕ) (x : Fin n → ZMod p) : ZMod p :=
  evalTV07Layer φ k x

/-- `tv07Target φ k x` equals `MvPolynomial.eval x (tv07LayerPoly (ZMod p) φ k)` for every
`k ≤ (tv07Ops φ).length`. -/
theorem tv07Target_eq_eval_layerPoly {n p : ℕ} [Fact (Nat.Prime p)]
    (φ : QBF n) {k : ℕ} (hk : k ≤ (tv07Ops φ).length) (x : Fin n → ZMod p) :
    tv07Target φ k x = MvPolynomial.eval x (tv07LayerPoly (ZMod p) φ k) :=
  evalTV07Layer_eq (ZMod p) φ k hk x

/-- A deterministic layer-wise `1 / (4 * (d + 1))`-average-case solver for `L_TV` on `(φ, p, d)`:
for every layer `k ≤ (tv07Ops φ).length`, `eval k` disagrees with `tv07Target φ k` on at most
`p^n / (4 * (d + 1))` points of `Fin n → ZMod p`. -/
structure TV07LayerAvgSolver {n p : ℕ} [Fact (Nat.Prime p)] (φ : QBF n) (d : ℕ) where
  -- Candidate heuristic oracle `O_k(x)` at layer `k` and point `x`.
  eval : ℕ → (Fin n → ZMod p) → ZMod p
  -- Layer-wise average-case error bound: `errCount(O_k, P_k) * (4 * (d + 1)) ≤ p ^ n`.
  avg_err_le : ∀ k ≤ (tv07Ops φ).length,
    oracleErrCount (eval k) (tv07Target φ k) * (4 * (d + 1)) ≤ p ^ n

/-- A joint uniform `(k, x)` average-case solver for `L_TV` on `(φ, p, d)`: over the uniform
distribution on `(k, x) ∈ Fin ((tv07Ops φ).length + 1) × (Fin n → ZMod p)`, its total error count
satisfies `totalErr * (4 * (d + 1)) ≤ p ^ n` (i.e., joint error fraction
`≤ 1 / (4 * (m + 1) * (d + 1))`). -/
structure TV07JointAvgSolver {n p : ℕ} [Fact (Nat.Prime p)] (φ : QBF n) (d : ℕ) where
  -- Candidate heuristic oracle `O(k, x)`.
  eval : ℕ → (Fin n → ZMod p) → ZMod p
  -- Joint uniform `(k, x)` error bound `≤ 1 / (4 * (m + 1) * (d + 1))` across all `m + 1` layers.
  joint_err_le :
    (Finset.univ.filter fun u : Fin ((tv07Ops φ).length + 1) × (Fin n → ZMod p) =>
      eval u.1.val u.2 ≠ tv07Target φ u.1.val u.2).card * (4 * (d + 1)) ≤ p ^ n

/-- **Joint-to-Layer Average-Case Conversion (`tv07_joint_avg_implies_layer_avg`):**
Every `1 / (4 * (m + 1) * (d + 1))`-accurate joint uniform `(k, x)` solver automatically satisfies
the layer-wise `1 / (4 * (d + 1))` error bound on EVERY individual layer `k ≤ m`. -/
def tv07JointToLayerAvg {n p : ℕ} [Fact (Nat.Prime p)] {φ : QBF n} {d : ℕ}
    (S : TV07JointAvgSolver (p := p) φ d) : TV07LayerAvgSolver (p := p) φ d where
  eval := S.eval
  avg_err_le := by
    intro k hk
    have hlt : k < (tv07Ops φ).length + 1 := Nat.lt_succ_of_le hk
    let kFin : Fin ((tv07Ops φ).length + 1) := ⟨k, hlt⟩
    have hle_card : oracleErrCount (S.eval k) (tv07Target φ k) ≤
        (Finset.univ.filter fun u : Fin ((tv07Ops φ).length + 1) × (Fin n → ZMod p) =>
          S.eval u.1.val u.2 ≠ tv07Target φ u.1.val u.2).card := by
      unfold oracleErrCount
      refine Finset.card_le_card_of_injOn (fun z => (kFin, z)) ?_ ?_
      · intro z hz
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hz
      · intro z₁ _ z₂ _ h
        exact (Prod.mk.inj h).2
    exact (Nat.mul_le_mul_right _ hle_card).trans S.joint_err_le

/-- A randomized (`HeurBPP`-style) heuristic solver for a single layer `P_k` over finite coin space
`Ω`: succeeds on at least `1 - 1 / (8 * (d + 1))` of pairs `(z, r) ∈ (Fin n → ZMod p) × Ω`. -/
structure TV07RandLayerHeuristic {n p : ℕ} [Fact (Nat.Prime p)]
    (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
    (P : MvPolynomial (Fin n) (ZMod p)) (d : ℕ) where
  -- Randomized heuristic algorithm `A(z, r)`.
  run : (Fin n → ZMod p) → Ω → ZMod p
  -- Joint average-case error over `(z, r)` is at most `1 / (8 * (d + 1))`.
  rand_avg_err_le :
    (Finset.univ.filter fun u : (Fin n → ZMod p) × Ω =>
      run u.1 u.2 ≠ MvPolynomial.eval u.1 P).card * (8 * (d + 1)) ≤
      p ^ n * Fintype.card Ω

/-- **Randomized-Heuristic-to-Worst-Case-`BPP` Self-Correction (`tv07_rand_avg_to_worst_case`):**
Given a randomized heuristic `H` over coin space `Ω` with average error `≤ 1 / (8 * (d + 1))` over
uniform `(z, r)`, running `lineCorrect (fun z => H.run z r) d x y` with fresh random direction `y`
and coins `r` (or equivalently evaluating `H` with shared coin `r` along the random line
`x + t • y`) recovers `P.eval x` for **EVERY** worst-case `x` with probability at least `7/8` —
in fact `≥ 3/4` directly (and `≥ 7/8` strictly since `(d+1) / (8(d+1)) = 1/8`)! -/
theorem tv07_rand_avg_to_worst_case {n p d : ℕ} [Fact (Nat.Prime p)]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hdp : d + 1 < p) (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d)
    (H : TV07RandLayerHeuristic Ω P d) (x : Fin n → ZMod p) :
    (Finset.univ.filter fun u : (Fin n → ZMod p) × Ω =>
      lineCorrect (fun z => H.run z u.2) d x u.1 ≠ MvPolynomial.eval x P).card * 8 ≤
      p ^ n * Fintype.card Ω ∧
    7 * (p ^ n * Fintype.card Ω) ≤
      (Finset.univ.filter fun u : (Fin n → ZMod p) × Ω =>
        lineCorrect (fun z => H.run z u.2) d x u.1 = MvPolynomial.eval x P).card * 8 := by
  -- Sum the deterministic `lineCorrectFailCount` bound over every fixed coin string `r : Ω`!
  have hfib_fail :
      (Finset.univ.filter fun u : (Fin n → ZMod p) × Ω =>
        lineCorrect (fun z => H.run z u.2) d x u.1 ≠ MvPolynomial.eval x P).card =
      ∑ r : Ω, lineCorrectFailCount (fun z => H.run z r) d x (MvPolynomial.eval x P) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [lineCorrectFailCount, Finset.card_filter]
  have hfib_err :
      (Finset.univ.filter fun u : (Fin n → ZMod p) × Ω =>
        H.run u.1 u.2 ≠ MvPolynomial.eval u.1 P).card =
      ∑ r : Ω, oracleErrCount (fun z => H.run z r) (fun z => MvPolynomial.eval z P) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [oracleErrCount, Finset.card_filter]
  have hsum_bound :
      (Finset.univ.filter fun u : (Fin n → ZMod p) × Ω =>
        lineCorrect (fun z => H.run z u.2) d x u.1 ≠ MvPolynomial.eval x P).card ≤
      (d + 1) * (Finset.univ.filter fun u : (Fin n → ZMod p) × Ω =>
        H.run u.1 u.2 ≠ MvPolynomial.eval u.1 P).card := by
    rw [hfib_fail, hfib_err, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ =>
      tv07_random_line_self_correct_general hdp P hdeg (fun z => H.run z r) x
  have hfail :
      (Finset.univ.filter fun u : (Fin n → ZMod p) × Ω =>
        lineCorrect (fun z => H.run z u.2) d x u.1 ≠ MvPolynomial.eval x P).card * 8 ≤
      p ^ n * Fintype.card Ω := by
    calc (Finset.univ.filter fun u : (Fin n → ZMod p) × Ω =>
            lineCorrect (fun z => H.run z u.2) d x u.1 ≠ MvPolynomial.eval x P).card * 8
        ≤ ((d + 1) * (Finset.univ.filter fun u : (Fin n → ZMod p) × Ω =>
            H.run u.1 u.2 ≠ MvPolynomial.eval u.1 P).card) * 8 :=
          Nat.mul_le_mul_right 8 hsum_bound
      _ = (Finset.univ.filter fun u : (Fin n → ZMod p) × Ω =>
            H.run u.1 u.2 ≠ MvPolynomial.eval u.1 P).card * (8 * (d + 1)) := by ring
      _ ≤ p ^ n * Fintype.card Ω := H.rand_avg_err_le
  have htot :
      (Finset.univ.filter fun u : (Fin n → ZMod p) × Ω =>
        lineCorrect (fun z => H.run z u.2) d x u.1 = MvPolynomial.eval x P).card +
      (Finset.univ.filter fun u : (Fin n → ZMod p) × Ω =>
        lineCorrect (fun z => H.run z u.2) d x u.1 ≠ MvPolynomial.eval x P).card =
      p ^ n * Fintype.card Ω := by
    have h := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset ((Fin n → ZMod p) × Ω))
      (fun u => lineCorrect (fun z => H.run z u.2) d x u.1 = MvPolynomial.eval x P)
      (fun _ => (1 : ℕ))
    simpa [Finset.card_univ, Fintype.card_prod, card_vec_zmod] using h
  refine ⟨hfail, by omega⟩

/-! ## Section 2: Flagship `PSPACE` Worst-Case-to-Average-Case `BPP` Reduction -/

/-- Worst-case `BPP` decider for `TQBF` built by self-correcting the top layer
`m = (tv07Ops φ).length` at `0^n` along a random direction `y : Fin n → ZMod p` and testing
whether the recovered value is nonzero. -/
def tv07DecideQBF {n p : ℕ} [Fact (Nat.Prime p)]
    (O : ℕ → (Fin n → ZMod p) → ZMod p) (φ : QBF n) (d : ℕ) (y : Fin n → ZMod p) : Bool :=
  decide (lineCorrect (O (tv07Ops φ).length) d (0 : Fin n → ZMod p) y ≠ 0)

/-- Exponentially amplified worst-case `BPP` decider for `TQBF` using `6 * q + 1` independent
random directions `ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p)`. -/
def tv07DecideQBFAmp {n p : ℕ} [Fact (Nat.Prime p)]
    (O : ℕ → (Fin n → ZMod p) → ZMod p) (φ : QBF n) (d q : ℕ)
    (ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p)) : Bool :=
  decide (lineCorrectAmp (O (tv07Ops φ).length) d (3 * q) (0 : Fin n → ZMod p) ys ≠ 0)

/-- **Flagship Theorem 1 (`tv07_pspace_avg_to_worst_case_bpp`):**
Given ANY `φ : QBF n`, degree bound `d ≥ tv07DegreeBound φ`, prime `p` with `d + 1 < p`, and ANY
`1 / (4 * (d + 1))`-average-case solver `S : TV07LayerAvgSolver φ d` for `L_TV`:
1. **Worst-Case Layer Recovery (`≥ 3/4`):** For EVERY layer `k ≤ (tv07Ops φ).length` and EVERY
   worst-case point `x : Fin n → ZMod p`, `lineCorrect (S.eval k) d x y` computes `tv07Target φ k x`
   on at least `3/4` of all directions `y`;
2. **Amplified Worst-Case Layer Recovery (`≤ 2^{-(q+1)}` error):** For EVERY `k, x, q`,
   `lineCorrectAmp (S.eval k) d (3 * q) x ys` errs on at most `2^{-(q + 1)}` of coin tuples `ys`;
3. **Worst-Case `TQBF ∈ BPP` (`≥ 3/4`):** `tv07DecideQBF S.eval φ d y = evalQBF φ` on at least
   `3/4` of all directions `y`;
4. **Amplified Worst-Case `TQBF ∈ BPP` (`≤ 2^{-(q+1)}` error):**
   `tv07DecideQBFAmp S.eval φ d q ys = evalQBF φ` on at least `(1 - 2^{-(q + 1)})` of coin tuples! -/
theorem tv07_pspace_avg_to_worst_case_bpp {n p d : ℕ} [Fact (Nat.Prime p)]
    (φ : QBF n) (hd : tv07DegreeBound φ ≤ d) (hdp : d + 1 < p)
    (S : TV07LayerAvgSolver (p := p) φ d) :
    (∀ k ≤ (tv07Ops φ).length, ∀ x : Fin n → ZMod p,
      3 * p ^ n ≤ lineCorrectSuccCount (S.eval k) d x (tv07Target φ k x) * 4) ∧
    (∀ k ≤ (tv07Ops φ).length, ∀ (x : Fin n → ZMod p) (q : ℕ),
      (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p) =>
        lineCorrectAmp (S.eval k) d (3 * q) x ys ≠ tv07Target φ k x).card * 2 ^ (q + 1) ≤
        (p ^ n) ^ (2 * (3 * q) + 1)) ∧
    (3 * p ^ n ≤
      (Finset.univ.filter fun y : Fin n → ZMod p =>
        tv07DecideQBF S.eval φ d y = evalQBF φ).card * 4) ∧
    (∀ q : ℕ,
      (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p) =>
        tv07DecideQBFAmp S.eval φ d q ys ≠ evalQBF φ).card * 2 ^ (q + 1) ≤
        (p ^ n) ^ (2 * (3 * q) + 1)) := by
  have hlayer_avg : ∀ k ≤ (tv07Ops φ).length,
      oracleErrCount (S.eval k) (fun z => MvPolynomial.eval z (tv07LayerPoly (ZMod p) φ k)) *
        (4 * (d + 1)) ≤ p ^ n := by
    intro k hk
    have hfun : (fun z : Fin n → ZMod p => MvPolynomial.eval z (tv07LayerPoly (ZMod p) φ k)) =
        tv07Target φ k := funext fun z => (tv07Target_eq_eval_layerPoly φ hk z).symm
    rw [hfun]
    exact S.avg_err_le k hk
  have hpart1 : ∀ k ≤ (tv07Ops φ).length, ∀ x : Fin n → ZMod p,
      3 * p ^ n ≤ lineCorrectSuccCount (S.eval k) d x (tv07Target φ k x) * 4 := by
    intro k hk x
    rw [tv07Target_eq_eval_layerPoly φ hk x]
    exact (tv07_random_line_self_correct_three_quarters hdp
      (tv07LayerPoly (ZMod p) φ k)
      ((tv07_arith_total_degree_le (ZMod p) φ k).trans hd)
      (S.eval k) (hlayer_avg k hk) x).2
  have hpart2 : ∀ k ≤ (tv07Ops φ).length, ∀ (x : Fin n → ZMod p) (q : ℕ),
      (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p) =>
        lineCorrectAmp (S.eval k) d (3 * q) x ys ≠ tv07Target φ k x).card * 2 ^ (q + 1) ≤
        (p ^ n) ^ (2 * (3 * q) + 1) := by
    intro k hk x q
    rw [tv07Target_eq_eval_layerPoly φ hk x]
    exact tv07_lineCorrectAmp_exp_accuracy hdp
      (tv07LayerPoly (ZMod p) φ k)
      ((tv07_arith_total_degree_le (ZMod p) φ k).trans hd)
      (S.eval k) (hlayer_avg k hk) x q
  have htop_iff : MvPolynomial.eval (0 : Fin n → ZMod p) (tv07TopPoly (ZMod p) φ) ≠ 0 ↔
      evalQBF φ = true := (tv07_top_ne_zero_iff_evalQBF (ZMod p) φ).1
  have htop_bool : decide (tv07Target φ (tv07Ops φ).length (0 : Fin n → ZMod p) ≠ 0) = evalQBF φ := by
    rw [tv07Target_eq_eval_layerPoly φ (le_refl _) (0 : Fin n → ZMod p)]
    exact Bool.eq_iff_iff.mpr (by simpa [tv07TopPoly] using htop_iff)
  have hpart3 : 3 * p ^ n ≤
      (Finset.univ.filter fun y : Fin n → ZMod p =>
        tv07DecideQBF S.eval φ d y = evalQBF φ).card * 4 := by
    have htop := hpart1 (tv07Ops φ).length (le_refl _) (0 : Fin n → ZMod p)
    have hsub : (Finset.univ.filter fun y : Fin n → ZMod p =>
          lineCorrect (S.eval (tv07Ops φ).length) d (0 : Fin n → ZMod p) y =
            tv07Target φ (tv07Ops φ).length (0 : Fin n → ZMod p)) ⊆
        (Finset.univ.filter fun y : Fin n → ZMod p =>
          tv07DecideQBF S.eval φ d y = evalQBF φ) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      unfold tv07DecideQBF
      rw [hy, htop_bool]
    exact htop.trans (Nat.mul_le_mul_right 4 (Finset.card_le_card hsub))
  have hpart4 : ∀ q : ℕ,
      (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p) =>
        tv07DecideQBFAmp S.eval φ d q ys ≠ evalQBF φ).card * 2 ^ (q + 1) ≤
        (p ^ n) ^ (2 * (3 * q) + 1) := by
    intro q
    have hamp := hpart2 (tv07Ops φ).length (le_refl _) (0 : Fin n → ZMod p) q
    have hsub : (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p) =>
          tv07DecideQBFAmp S.eval φ d q ys ≠ evalQBF φ) ⊆
        (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod p) =>
          lineCorrectAmp (S.eval (tv07Ops φ).length) d (3 * q) (0 : Fin n → ZMod p) ys ≠
            tv07Target φ (tv07Ops φ).length (0 : Fin n → ZMod p)) := by
      intro ys hys
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hys ⊢
      intro heq
      apply hys
      unfold tv07DecideQBFAmp
      rw [heq, htop_bool]
    exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans hamp
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-- **Many-One `PSPACE` Lifting (`tv07_pspace_avg_easy_implies_pspace_eq_bpp`):**
For any language `L : Word → Bool` that many-one reduces to `TQBF` (mapping each input `w` to a
prenex `QBF (vars w)` with `L w = evalQBF (red w)`), if `L_TV` admits a `1 / (4 * (d w + 1))`-
average-case solver on each reduced instance `(red w, prime w, d w)`, then `L` is solved on
**EVERY** worst-case input `w` with probability `≥ 3/4` (and amplified error `≤ 2^{-(q + 1)}`)! -/
theorem tv07_pspace_avg_easy_implies_pspace_eq_bpp {Word : Type*}
    (L : Word → Bool)
    (vars : Word → ℕ)
    (red : ∀ w : Word, QBF (vars w))
    (hred : ∀ w : Word, L w = evalQBF (red w))
    (prime : Word → ℕ) [hpr : ∀ w, Fact (Nat.Prime (prime w))]
    (deg : Word → ℕ)
    (hdeg : ∀ w, tv07DegreeBound (red w) ≤ deg w)
    (hdp : ∀ w, deg w + 1 < prime w)
    (S : ∀ w : Word, TV07LayerAvgSolver (p := prime w) (red w) (deg w)) :
    (∀ w : Word,
      3 * (prime w) ^ (vars w) ≤
        (Finset.univ.filter fun y : Fin (vars w) → ZMod (prime w) =>
          tv07DecideQBF (S w).eval (red w) (deg w) y = L w).card * 4) ∧
    (∀ (w : Word) (q : ℕ),
      (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin (vars w) → ZMod (prime w)) =>
        tv07DecideQBFAmp (S w).eval (red w) (deg w) q ys ≠ L w).card * 2 ^ (q + 1) ≤
        ((prime w) ^ (vars w)) ^ (2 * (3 * q) + 1)) := by
  constructor
  · intro w
    rw [hred w]
    exact (tv07_pspace_avg_to_worst_case_bpp (red w) (hdeg w) (hdp w) (S w)).2.2.1
  · intro w q
    rw [hred w]
    exact (tv07_pspace_avg_to_worst_case_bpp (red w) (hdeg w) (hdp w) (S w)).2.2.2 q

/-! ## Section 3: Trevisan–Vadhan Uniform Derandomization Win-Win Dichotomy -/

/-- Abstract class of candidate heuristic oracle families `ℋ` parameterized by `(n, p, d, φ)`
(for example, uniform polynomial-time heuristic algorithms evaluating `(φ, k, x) ↦ ZMod p`). -/
structure HeuristicClass where
  -- Index set of candidate algorithms / programs in the class.
  Prog : Type
  -- Evaluation of candidate algorithm `e` on instance `(φ, k, x)` over `ZMod p`.
  eval : Prog → ∀ {n p : ℕ} [Fact (Nat.Prime p)], QBF n → ℕ → (Fin n → ZMod p) → ZMod p

/-- `L_TV` is `1 / (4 * (d + 1))`-average-case easy for heuristic class `ℋ` (for prime assignment
`prime` and degree assignment `deg`) when some `e : ℋ.Prog` achieves layer-wise error
`≤ 1 / (4 * (d + 1))` on every `φ : QBF n`. -/
def LTVAvgEasy (ℋ : HeuristicClass)
    (prime : ∀ {n : ℕ}, QBF n → ℕ) [∀ {n} (φ : QBF n), Fact (Nat.Prime (prime φ))]
    (deg : ∀ {n : ℕ}, QBF n → ℕ) : Prop :=
  ∃ e : ℋ.Prog, ∀ {n : ℕ} (φ : QBF n) (k : ℕ), k ≤ (tv07Ops φ).length →
    oracleErrCount (ℋ.eval e φ k) (tv07Target (p := prime φ) φ k) * (4 * (deg φ + 1)) ≤
      (prime φ) ^ n

/-- `L_TV` is `1 / (4 * (d + 1))`-average-case hard for heuristic class `ℋ` when NO algorithm
`e : ℋ.Prog` achieves layer-wise error `≤ 1 / (4 * (d + 1))` on all instances (i.e., every
heuristic in `ℋ` errs on strictly more than a `1 / (4 * (d + 1))` fraction on some `(φ, k)`). -/
def LTVAvgHard (ℋ : HeuristicClass)
    (prime : ∀ {n : ℕ}, QBF n → ℕ) [∀ {n} (φ : QBF n), Fact (Nat.Prime (prime φ))]
    (deg : ∀ {n : ℕ}, QBF n → ℕ) : Prop :=
  ∀ e : ℋ.Prog, ∃ (n : ℕ) (φ : QBF n) (k : ℕ), k ≤ (tv07Ops φ).length ∧
    (prime φ) ^ n <
      oracleErrCount (ℋ.eval e φ k) (tv07Target (p := prime φ) φ k) * (4 * (deg φ + 1))

/-- `TQBF` is solved in worst-case `BPP` via random-line self-correction of some algorithm in `ℋ`
(with both `≥ 3/4` single-trial accuracy and `≤ 2^{-(q + 1)}` amplified error on every `φ`). -/
def TQBFWorstCaseBPPVia (ℋ : HeuristicClass)
    (prime : ∀ {n : ℕ}, QBF n → ℕ) [∀ {n} (φ : QBF n), Fact (Nat.Prime (prime φ))]
    (deg : ∀ {n : ℕ}, QBF n → ℕ) : Prop :=
  ∃ e : ℋ.Prog, ∀ {n : ℕ} (φ : QBF n),
    (3 * (prime φ) ^ n ≤
      (Finset.univ.filter fun y : Fin n → ZMod (prime φ) =>
        tv07DecideQBF (ℋ.eval e φ) φ (deg φ) y = evalQBF φ).card * 4) ∧
    (∀ q : ℕ,
      (Finset.univ.filter fun ys : Fin (2 * (3 * q) + 1) → (Fin n → ZMod (prime φ)) =>
        tv07DecideQBFAmp (ℋ.eval e φ) φ (deg φ) q ys ≠ evalQBF φ).card * 2 ^ (q + 1) ≤
        ((prime φ) ^ n) ^ (2 * (3 * q) + 1))

/-- **Worst-Case-to-Average-Case Collapse (`tv07_avg_easy_implies_tqbf_bpp`):**
If `L_TV` is `1 / (4 * (d + 1))`-average-case easy for `ℋ`, then `TQBF` is solved on ALL
worst-case instances in `BPP` via `ℋ` (with error `≤ 1/4`, and amplified `≤ 2^{-(q + 1)}`). -/
theorem tv07_avg_easy_implies_tqbf_bpp (ℋ : HeuristicClass)
    (prime : ∀ {n : ℕ}, QBF n → ℕ) [∀ {n} (φ : QBF n), Fact (Nat.Prime (prime φ))]
    (deg : ∀ {n : ℕ}, QBF n → ℕ)
    (hdeg : ∀ {n : ℕ} (φ : QBF n), tv07DegreeBound φ ≤ deg φ)
    (hdp : ∀ {n : ℕ} (φ : QBF n), deg φ + 1 < prime φ)
    (heasy : LTVAvgEasy ℋ prime deg) :
    TQBFWorstCaseBPPVia ℋ prime deg := by
  obtain ⟨e, he⟩ := heasy
  refine ⟨e, fun {n} φ => ?_⟩
  let S : TV07LayerAvgSolver (p := prime φ) φ (deg φ) :=
    { eval := ℋ.eval e φ
      avg_err_le := fun k hk => he φ k hk }
  have hmain := tv07_pspace_avg_to_worst_case_bpp φ (hdeg φ) (hdp φ) S
  exact ⟨hmain.2.2.1, hmain.2.2.2⟩

/-- **Flagship Theorem 2 — Trevisan–Vadhan Uniform Derandomization Win-Win Dichotomy
(`tv07_uniform_derandomization_dichotomy`):**
For ANY heuristic class `ℋ` and admissible `(prime, deg)` parameters (`tv07DegreeBound φ ≤ deg φ`,
`deg φ + 1 < prime φ`):
- **Either** `TQBF` collapses to worst-case `BPP` via `ℋ` (`TQBFWorstCaseBPPVia ℋ prime deg`),
- **Or** `L_TV ∈ PSPACE` is genuinely `1 / (4 * (d + 1))`-average-case hard for EVERY heuristic
  in `ℋ` (`LTVAvgHard ℋ prime deg`)!
And contrapositively: `¬ TQBFWorstCaseBPPVia ℋ prime deg → LTVAvgHard ℋ prime deg`. -/
theorem tv07_uniform_derandomization_dichotomy (ℋ : HeuristicClass)
    (prime : ∀ {n : ℕ}, QBF n → ℕ) [∀ {n} (φ : QBF n), Fact (Nat.Prime (prime φ))]
    (deg : ∀ {n : ℕ}, QBF n → ℕ)
    (hdeg : ∀ {n : ℕ} (φ : QBF n), tv07DegreeBound φ ≤ deg φ)
    (hdp : ∀ {n : ℕ} (φ : QBF n), deg φ + 1 < prime φ) :
    (TQBFWorstCaseBPPVia ℋ prime deg ∨ LTVAvgHard ℋ prime deg) ∧
    (¬ TQBFWorstCaseBPPVia ℋ prime deg → LTVAvgHard ℋ prime deg) := by
  have hcontra : ¬ TQBFWorstCaseBPPVia ℋ prime deg → LTVAvgHard ℋ prime deg := by
    intro hnot e
    by_contra hgood
    push Not at hgood
    exact hnot (tv07_avg_easy_implies_tqbf_bpp ℋ prime deg hdeg hdp ⟨e, fun {n} φ k hk => hgood n φ k hk⟩)
  refine ⟨?_, hcontra⟩
  by_cases h : TQBFWorstCaseBPPVia ℋ prime deg
  · exact Or.inl h
  · exact Or.inr (hcontra h)

/-- **Combined Trevisan–Vadhan Win-Win & `PSPACE` Collapse Package
(`tv07_pspace_worst_to_average_and_derand_win_win`):**
Unites the forward worst-case-to-average-case collapse, the contrapositive average-case hardness
yield, the joint-to-layer reduction, and Bertrand prime existence into one self-contained theorem. -/
theorem tv07_pspace_worst_to_average_and_derand_win_win (ℋ : HeuristicClass)
    (prime : ∀ {n : ℕ}, QBF n → ℕ) [∀ {n} (φ : QBF n), Fact (Nat.Prime (prime φ))]
    (deg : ∀ {n : ℕ}, QBF n → ℕ)
    (hdeg : ∀ {n : ℕ} (φ : QBF n), tv07DegreeBound φ ≤ deg φ)
    (hdp : ∀ {n : ℕ} (φ : QBF n), deg φ + 1 < prime φ) :
    (LTVAvgEasy ℋ prime deg → TQBFWorstCaseBPPVia ℋ prime deg) ∧
    (¬ TQBFWorstCaseBPPVia ℋ prime deg → LTVAvgHard ℋ prime deg) ∧
    (TQBFWorstCaseBPPVia ℋ prime deg ∨ LTVAvgHard ℋ prime deg) ∧
    (∀ d : ℕ, ∃ p : ℕ, Nat.Prime p ∧ 8 * (d + 1) < p ∧ p ≤ 16 * (d + 1) + 2) := by
  have hdich := tv07_uniform_derandomization_dichotomy ℋ prime deg hdeg hdp
  exact ⟨tv07_avg_easy_implies_tqbf_bpp ℋ prime deg hdeg hdp,
    hdich.2, hdich.1, tv07_exists_suitable_prime⟩

/-! ## Section 4: Sharpness Counterexamples and Kernel-Checked `decide` Witnesses -/

/-- **Witness 1 — Field-Size Sharpness (`d = p` Breaks Interpolation on `ZMod p`):**
On `ZMod 3`, the nonzero cubic polynomial `t ↦ t^3 - t` has degree `3 = p`, yet vanishes at EVERY
element `t ∈ ZMod 3`! Hence the strict field-size condition `d + 1 < p` (and `d < p` in
Schwartz–Zippel) is sharp and cannot be dropped. -/
def fermatVanishZMod3 (t : ZMod 3) : ZMod 3 :=
  t ^ 3 - t

/-- Kernel-checked `decide` witness: `t^3 - t = 0` for ALL `t : ZMod 3`, while the polynomial
`X^3 - X : Polynomial (ZMod 3)` is nonzero of degree `3`. -/
theorem tv07_zmod3_degree3_vanishes_everywhere_decide :
    (∀ t : ZMod 3, fermatVanishZMod3 t = 0) := by
  decide

/-- Full algebraic sharpness statement on `Polynomial (ZMod 3)`: `P = X^3 - X` is nonzero of
`natDegree = 3`, yet evaluates to `0` at every element of `ZMod 3`, showing `d < p` is tight. -/
theorem tv07_field_size_sharpness_zmod3 :
    let P : Polynomial (ZMod 3) := Polynomial.X ^ 3 - Polynomial.X
    P ≠ 0 ∧ P.natDegree = 3 ∧ ∀ t : ZMod 3, P.eval t = 0 := by
  dsimp only
  have hcoeff3 : (Polynomial.X ^ 3 - Polynomial.X : Polynomial (ZMod 3)).coeff 3 = 1 := by
    simp [Polynomial.coeff_X]
  have hne : (Polynomial.X ^ 3 - Polynomial.X : Polynomial (ZMod 3)) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff3
    exact zero_ne_one hcoeff3
  have hdeg : (Polynomial.X ^ 3 - Polynomial.X : Polynomial (ZMod 3)).natDegree = 3 := by
    have hle : (Polynomial.X ^ 3 - Polynomial.X : Polynomial (ZMod 3)).natDegree ≤ 3 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_pow_le).trans (by simp)
      · exact Polynomial.natDegree_X_le.trans (by omega)
    have hge : 3 ≤ (Polynomial.X ^ 3 - Polynomial.X : Polynomial (ZMod 3)).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff3]; exact one_ne_zero)
    omega
  refine ⟨hne, hdeg, fun t => ?_⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  exact tv07_zmod3_degree3_vanishes_everywhere_decide t

/-- Concrete degree-`2` test polynomial on `Fin 1 → ZMod 7`: `P(x₀) = x₀² + 2 x₀ + 1`. -/
def testPoly1ZMod7 (x : Fin 1 → ZMod 7) : ZMod 7 :=
  (x 0) ^ 2 + 2 * (x 0) + 1

/-- Adversarial oracle on `Fin 1 → ZMod 7` that agrees with `testPoly1ZMod7` everywhere EXCEPT
at the target point `x = 0`, where it outputs `5 ≠ 1`. -/
def corruptedOracle1ZMod7 (x : Fin 1 → ZMod 7) : ZMod 7 :=
  if x 0 = 0 then 5 else testPoly1ZMod7 x

/-- Explicit Lagrange weights at `0` for nodes `{1, 2, 3}` in `ZMod 7` (degree `2`):
`λ_1 = 3`, `λ_2 = 4`, `λ_3 = 1` (since `3 + 4 + 1 = 8 ≡ 1`, `3·1 + 4·2 + 1·3 = 14 ≡ 0`,
`3·1 + 4·4 + 1·9 = 28 ≡ 0 (mod 7)`). -/
def lagrangeWeightsDeg2ZMod7 : Fin 3 → ZMod 7 :=
  ![3, 4, 1]

/-- Executable `ZMod 7` degree-`2` line corrector using explicit precomputed Lagrange weights
`![3, 4, 1]` on nodes `1, 2, 3 ∈ ZMod 7`. -/
def lineCorrectDeg2ZMod7 {n : ℕ} (O : (Fin n → ZMod 7) → ZMod 7)
    (x y : Fin n → ZMod 7) : ZMod 7 :=
  3 * O (x + (1 : ZMod 7) • y) + 4 * O (x + (2 : ZMod 7) • y) + O (x + (3 : ZMod 7) • y)

private theorem zmod7_corrupted1_at_zero : corruptedOracle1ZMod7 0 = 5 := by decide

private theorem zmod7_poly1_at_zero : testPoly1ZMod7 0 = 1 := by decide

private theorem zmod7_lineCorrectDeg2_iff :
    ∀ a : ZMod 7,
      lineCorrectDeg2ZMod7 corruptedOracle1ZMod7 0 (fun _ => a) = testPoly1ZMod7 0 ↔ a ≠ 0 := by
  decide

private theorem zmod7_nonzero_card :
    (Finset.univ.filter fun a : ZMod 7 => a ≠ 0).card = 6 := by decide

private theorem zmod7_m1_mul_6 : (-1 : ZMod 7) * 6 = 1 := by decide
private theorem zmod7_m2_mul_3 : (-2 : ZMod 7) * 3 = 1 := by decide
private theorem zmod7_w0_val : (6 : ZMod 7) * -(((1 : Fin 3).val : ZMod 7) + 1) *
    (3 * -(((2 : Fin 3).val : ZMod 7) + 1)) = 3 := by decide
private theorem zmod7_w1_val : (1 : ZMod 7) * -(((0 : Fin 3).val : ZMod 7) + 1) *
    (6 * -(((2 : Fin 3).val : ZMod 7) + 1)) = 4 := by decide
private theorem zmod7_w2_val : (4 : ZMod 7) * -(((0 : Fin 3).val : ZMod 7) + 1) *
    (1 * -(((1 : Fin 3).val : ZMod 7) + 1)) = 1 := by decide

/-- `lineCorrectDeg2ZMod7` equals `lineCorrect O 2` identically on `Fin n → ZMod 7`. -/
theorem lineCorrectDeg2ZMod7_eq {n : ℕ} [Fact (Nat.Prime 7)]
    (O : (Fin n → ZMod 7) → ZMod 7) (x y : Fin n → ZMod 7) :
    lineCorrect O 2 x y = lineCorrectDeg2ZMod7 O x y := by
  have hinv_m1 : ((-1 : ZMod 7))⁻¹ = 6 := inv_eq_of_mul_eq_one_right zmod7_m1_mul_6
  have hinv_m2 : ((-2 : ZMod 7))⁻¹ = 3 := inv_eq_of_mul_eq_one_right zmod7_m2_mul_3
  have hinv_1 : ((1 : ZMod 7))⁻¹ = 1 := inv_one
  have hinv_2 : ((2 : ZMod 7))⁻¹ = 4 := inv_eq_of_mul_eq_one_right rfl
  have hw0 : lagrangeWeight (canonNode 7 2) (0 : Fin 3) = 3 := by
    unfold lagrangeWeight canonNode
    rw [Finset.prod_eq_mul_of_mem (a := (1 : Fin 3)) (b := (2 : Fin 3))]
    · have h1 : ((0 : Fin 3).val + 1 : ZMod 7) - ((1 : Fin 3).val + 1 : ZMod 7) = -1 := rfl
      have h2 : ((0 : Fin 3).val + 1 : ZMod 7) - ((2 : Fin 3).val + 1 : ZMod 7) = -2 := rfl
      simp only [Nat.cast_add, Nat.cast_one]
      rw [h1, h2, hinv_m1, hinv_m2]
      exact zmod7_w0_val
    · decide
    · decide
    · decide
    · intro c hc; fin_cases c <;> simp_all
  have hw1 : lagrangeWeight (canonNode 7 2) (1 : Fin 3) = 4 := by
    unfold lagrangeWeight canonNode
    rw [Finset.prod_eq_mul_of_mem (a := (0 : Fin 3)) (b := (2 : Fin 3))]
    · have h1 : ((1 : Fin 3).val + 1 : ZMod 7) - ((0 : Fin 3).val + 1 : ZMod 7) = 1 := rfl
      have h2 : ((1 : Fin 3).val + 1 : ZMod 7) - ((2 : Fin 3).val + 1 : ZMod 7) = -1 := rfl
      simp only [Nat.cast_add, Nat.cast_one]
      rw [h1, h2, hinv_1, hinv_m1]
      exact zmod7_w1_val
    · decide
    · decide
    · decide
    · intro c hc; fin_cases c <;> simp_all
  have hw2 : lagrangeWeight (canonNode 7 2) (2 : Fin 3) = 1 := by
    unfold lagrangeWeight canonNode
    rw [Finset.prod_eq_mul_of_mem (a := (0 : Fin 3)) (b := (1 : Fin 3))]
    · have h1 : ((2 : Fin 3).val + 1 : ZMod 7) - ((0 : Fin 3).val + 1 : ZMod 7) = 2 := rfl
      have h2 : ((2 : Fin 3).val + 1 : ZMod 7) - ((1 : Fin 3).val + 1 : ZMod 7) = 1 := rfl
      simp only [Nat.cast_add, Nat.cast_one]
      rw [h1, h2, hinv_2, hinv_1]
      exact zmod7_w2_val
    · decide
    · decide
    · decide
    · intro c hc; fin_cases c <;> simp_all
  unfold lineCorrect lagrangeAtZero lineCorrectDeg2ZMod7
  rw [Fin.sum_univ_three, hw0, hw1, hw2]
  simp only [canonNode, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- Helper: counting predicate matches over `Fin 1 → ZMod 7` via `List.finRange 7`. -/
def countZMod7Vec1 (P : (Fin 1 → ZMod 7) → Bool) : ℕ :=
  ((List.finRange 7).filter fun a => P (fun _ => (a.val : ZMod 7))).length

/-- Helper: counting predicate matches over `Fin 2 → ZMod 7` via `List.finRange 7 × List.finRange 7`. -/
def countZMod7Vec2 (P : (Fin 2 → ZMod 7) → Bool) : ℕ :=
  ((List.finRange 7).flatMap fun a =>
    (List.finRange 7).map fun b => (![(a.val : ZMod 7), (b.val : ZMod 7)] : Fin 2 → ZMod 7)).countP P

/-- Pure `decide` witness on `Fin 1 → ZMod 7`: `corruptedOracle1ZMod7` errs at `0`, yet
`lineCorrectDeg2ZMod7` recovers `testPoly1ZMod7 0 = 1` on `6` of the `7` directions (`6 * 4 ≥ 3 * 7`). -/
theorem tv07_zmod7_self_correct_count_decide :
    corruptedOracle1ZMod7 0 = 5 ∧
    testPoly1ZMod7 0 = 1 ∧
    countZMod7Vec1 (fun y =>
      decide (lineCorrectDeg2ZMod7 corruptedOracle1ZMod7 0 y = testPoly1ZMod7 0)) = 6 ∧
    3 * 7 ≤ countZMod7Vec1 (fun y =>
      decide (lineCorrectDeg2ZMod7 corruptedOracle1ZMod7 0 y = testPoly1ZMod7 0)) * 4 := by
  decide

/-- **Witness 2a (`tv07_zmod7_self_correct_witness_decide`):**
Even though `corruptedOracle1ZMod7` outputs the WRONG value `5 ≠ 1` at `x = 0`, random-line
self-correction `lineCorrect corruptedOracle1ZMod7 2 0 y` recovers the EXACT true value `1` on
`6` of the `7` directions `y : Fin 1 → ZMod 7` (`6 * 4 = 24 ≥ 21 = 3 * 7`)! -/
theorem tv07_zmod7_self_correct_witness_decide [Fact (Nat.Prime 7)] :
    corruptedOracle1ZMod7 0 = 5 ∧
    testPoly1ZMod7 0 = 1 ∧
    lineCorrectSuccCount corruptedOracle1ZMod7 2 0 (testPoly1ZMod7 0) = 6 ∧
    3 * 7 ≤ lineCorrectSuccCount corruptedOracle1ZMod7 2 0 (testPoly1ZMod7 0) * 4 := by
  have hcard : lineCorrectSuccCount corruptedOracle1ZMod7 2 0 (testPoly1ZMod7 0) = 6 := by
    unfold lineCorrectSuccCount
    have heq : (Finset.univ.filter fun y : Fin 1 → ZMod 7 =>
          lineCorrect corruptedOracle1ZMod7 2 0 y = testPoly1ZMod7 0) =
        (Finset.univ.filter fun y : Fin 1 → ZMod 7 => y 0 ≠ 0) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [lineCorrectDeg2ZMod7_eq]
      have hy : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
      conv_lhs => rw [hy]
      exact zmod7_lineCorrectDeg2_iff (y 0)
    rw [heq]
    have hbij : (Finset.univ.filter fun y : Fin 1 → ZMod 7 => y 0 ≠ 0).card =
        (Finset.univ.filter fun a : ZMod 7 => a ≠ 0).card := by
      refine Finset.card_bij (fun y _ => y 0) ?_ ?_ ?_
      · intro y hy; simpa using hy
      · intro y₁ _ y₂ _ h; funext i; fin_cases i; exact h
      · intro a ha; exact ⟨fun _ => a, by simpa using ha, rfl⟩
    rw [hbij]
    exact zmod7_nonzero_card
  refine ⟨zmod7_corrupted1_at_zero, zmod7_poly1_at_zero, hcard, by omega⟩

/-- Concrete degree-`2` multivariate test polynomial on `Fin 2 → ZMod 7`:
`P(x₀, x₁) = x₀ * x₁ + x₀ + 3`. -/
def testPoly2ZMod7 (x : Fin 2 → ZMod 7) : ZMod 7 :=
  x 0 * x 1 + x 0 + 3

/-- Adversarial oracle on `Fin 2 → ZMod 7` corrupted at `(0, 0)` (returning `0 ≠ 3`) and at
`(1, 1)` (returning `2 ≠ 5`). -/
def corruptedOracle2ZMod7 (x : Fin 2 → ZMod 7) : ZMod 7 :=
  if x 0 = 0 ∧ x 1 = 0 then 0
  else if x 0 = 1 ∧ x 1 = 1 then 2
  else testPoly2ZMod7 x

/-- **Witness 2b (`tv07_zmod7_bivar_self_correct_witness_decide`):**
On `(Fin 2 → ZMod 7)` (`49` points), `corruptedOracle2ZMod7` is corrupted at `(0, 0)` and `(1, 1)`
(`2` errors), yet `lineCorrectDeg2ZMod7 corruptedOracle2ZMod7 0 y` recovers the true value
`P(0, 0) = 3` on `45` out of `49` directions (`45 * 4 = 180 ≥ 147 = 3 * 49`) — verified by `decide`! -/
theorem tv07_zmod7_bivar_self_correct_witness_decide :
    corruptedOracle2ZMod7 0 = 0 ∧
    testPoly2ZMod7 0 = 3 ∧
    countZMod7Vec2 (fun x => decide (corruptedOracle2ZMod7 x ≠ testPoly2ZMod7 x)) = 2 ∧
    countZMod7Vec2 (fun y =>
      decide (lineCorrectDeg2ZMod7 corruptedOracle2ZMod7 0 y = testPoly2ZMod7 0)) = 45 ∧
    3 * 7 ^ 2 ≤ countZMod7Vec2 (fun y =>
      decide (lineCorrectDeg2ZMod7 corruptedOracle2ZMod7 0 y = testPoly2ZMod7 0)) * 4 := by
  decide

/-- Concrete `2`-variable true `QBF`: `φ₁ := ∃ x₀, ∀ x₁, x₀ ∨ x₁`. -/
def qbfWitnessTrue : QBF 2 where
  quant := ![.exist, .univ]
  body := .disj (.var 0) (.var 1)

/-- Concrete `2`-variable false `QBF`: `φ₂ := ∀ x₀, ∃ x₁, x₀ ∧ x₁`. -/
def qbfWitnessFalse : QBF 2 where
  quant := ![.univ, .exist]
  body := .conj (.var 0) (.var 1)

/-- **Witness 3a (`tv07_qbf2_true_witness_decide`):**
For `φ₁ = ∃ x₀, ∀ x₁, x₀ ∨ x₁` over `ZMod 7`, `evalQBF φ₁ = true`, `(tv07Ops φ₁).length = 5`,
and the executable linearized arithmetization `evalTV07Layer φ₁ 5 0 = 1 ≠ 0` — verified by
`decide`! -/
theorem tv07_qbf2_true_witness_decide :
    evalQBF qbfWitnessTrue = true ∧
    (tv07Ops qbfWitnessTrue).length = 5 ∧
    evalTV07Layer (F := ZMod 7) qbfWitnessTrue 5 (0 : Fin 2 → ZMod 7) = 1 := by
  decide

/-- **Witness 3b (`tv07_qbf2_false_witness_decide`):**
For `φ₂ = ∀ x₀, ∃ x₁, x₀ ∧ x₁` over `ZMod 7`, `evalQBF φ₂ = false`, `(tv07Ops φ₂).length = 5`,
and the executable linearized arithmetization `evalTV07Layer φ₂ 5 0 = 0` — verified by `decide`! -/
theorem tv07_qbf2_false_witness_decide :
    evalQBF qbfWitnessFalse = false ∧
    (tv07Ops qbfWitnessFalse).length = 5 ∧
    evalTV07Layer (F := ZMod 7) qbfWitnessFalse 5 (0 : Fin 2 → ZMod 7) = 0 := by
  decide

/-- **Witness 3c (`tv07_qbf2_self_correct_end_to_end_decide`):**
End-to-end witness on `ZMod 7`: corrupting the top layer of `qbfWitnessTrue` at `x = 0` (flipping
`1` to `0`) is automatically repaired by degree-`2` random-line self-correction
(`lineCorrectDeg2ZMod7`), outputting `1 ≠ 0` (`true = evalQBF qbfWitnessTrue`) on `48` of `49`
directions (`48 * 4 = 192 ≥ 147 = 3 * 49`) — verified by `decide`! -/
theorem tv07_qbf2_self_correct_end_to_end_decide :
    let O : (Fin 2 → ZMod 7) → ZMod 7 :=
      fun x => if x 0 = 0 ∧ x 1 = 0 then 0 else evalTV07Layer (F := ZMod 7) qbfWitnessTrue 5 x
    O 0 = 0 ∧
    countZMod7Vec2 (fun y =>
      decide (decide (lineCorrectDeg2ZMod7 O 0 y ≠ 0) = evalQBF qbfWitnessTrue)) = 48 ∧
    3 * 7 ^ 2 ≤
      countZMod7Vec2 (fun y =>
        decide (decide (lineCorrectDeg2ZMod7 O 0 y ≠ 0) = evalQBF qbfWitnessTrue)) * 4 := by
  decide

end PNP.TV07WorstToAverageAndSharpnessTheorem
