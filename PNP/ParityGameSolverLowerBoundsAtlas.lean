/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.Real.Sqrt
import PNP.Friedmann11ZielonkaExpLowerBoundCore
import PNP.VJ00DiscreteStrategyImprovementCore
import PNP.Friedmann09StrategyIterCounterLBCore
import PNP.Friedmann09StrategyIterCounterLBTheorem
import PNP.ParityGameUPCoUPAndWitnessing
import PNP.ParityGamesProofComplexityAtlas
import PNP.InfiniteGamesBuchiLandweber69Atlas
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Exponential Lower Bounds for Parity-Game Solvers & Complexity Bridges

This atlas synthesizes the unconditional algorithmic exponential lower bounds for the two classic
parity-game solving paradigms and links them to parity-game determinacy, canonical `UP ∩ coUP`
witnessing, propositional proof complexity, infinite-game synthesis, and unconditional circuit
separations in `PNP`:

1. **Zielonka's Recursive Algorithm — Exact `Ω(φ^n)` Fibonacci Lower Bound
   (`PNP.Friedmann11ZielonkaExpLowerBoundCore`):**
   Friedmann's (*RAIRO-ITA* 2011, `doi:10.1051/ita/2011124`) explicit `5n`-vertex, `(11n - 3)`-edge,
   `(3n + 2)`-priority game family `friedmann11Game n` triggers exact recursive call counts
   `T(n) = 5 * F_{n+2} - 6` total and `N(n) = 3 * F_{n+2} - 4` non-empty subgame calls, proved
   here to satisfy `φ^n ≤ fib (n + 2)` for the golden ratio `φ = (1 + √5) / 2 ≥ 8 / 5`, hence
   `3 * φ^n ≤ N(n) + 4` and `5 * φ^n ≤ T(n) + 6` for every `n ≥ 1`.
2. **Discrete Strategy Improvement — Exact `Ω(2^n)` Binary-Counter Lower Bound
   (`PNP.VJ00DiscreteStrategyImprovementCore`, `PNP.Friedmann09StrategyIterCounterLBCore`,
   `PNP.Friedmann09StrategyIterCounterLBTheorem`):**
   Within Vöge–Jurdziński's (*CAV* 2000, `doi:10.1007/10722167_18`) discrete strategy valuation
   `(ω, P, d)` and finite termination framework, Friedmann's (*LICS* 2009 / *LMCS* 2011,
   `doi:10.1109/LICS.2009.27`, `doi:10.2168/LMCS-7(3:23)2011`) explicit `(10n + 5)`-vertex game
   family `friedmann09Game n` forces exact `9 * 2^n - 8` simultaneous-switch (`switch_all`) steps
   (`10, 28, 64, 136` for `n = 1..4`) and `≥ 9 * 2^n - 8` ascending-priority `single_switch` steps
   before reaching a joint winning-region fixed point.
3. **Cross-Domain Structural Bridges:**
   Contrasts these exponential algorithmic lower bounds against `UP ∩ coUP` / `NP ∩ coNP` canonical
   small progress measures (`PNP.ParityGameUPCoUPAndWitnessing`), propositional parity-game proof
   complexity (`PNP.ParityGamesProofComplexityAtlas`), Büchi–Landweber infinite-game determinacy and
   Church synthesis (`PNP.InfiniteGamesBuchiLandweber69Atlas`), and unconditional constructive
   circuit separations (`PNP.GrandBarrierSynthesis`).

## References

- O. Friedmann, *Exponential lower bounds for solving infinitary payoff games and linear programs*,
  *RAIRO - Theor. Inf. Appl.* 45(4):449–457 (2011), `doi:10.1051/ita/2011124`.
- J. Vöge and M. Jurdziński, *A discrete strategy improvement algorithm for solving parity games*,
  *CAV* 2000, LNCS 1855, pp. 202–215, `doi:10.1007/10722167_18`.
- O. Friedmann, *An exponential lower bound for the parity game strategy improvement algorithm as
  we know it*, *LICS* 2009, pp. 145–156, `doi:10.1109/LICS.2009.27`; extended version *LMCS*
  7(3:23) (2011), `doi:10.2168/LMCS-7(3:23)2011`.
-/

namespace PNP.ParityGameSolverLowerBoundsAtlas

open PNP.ParityGameUPCoUPAndWitnessing
open PNP.Friedmann11ZielonkaExpLowerBoundCore
open PNP.VJ00DiscreteStrategyImprovementCore
open PNP.Friedmann09StrategyIterCounterLBCore
open PNP.Friedmann09StrategyIterCounterLBTheorem

/-! ## Section 1: Golden Ratio `φ` & Real-Valued `Ω(φ^n)` Zielonka Lower Bound -/

/-- Golden ratio `φ = (1 + √5) / 2` governing the exponential base of Zielonka's recursive solver
on Friedmann's 2011 game family. -/
noncomputable def f11Phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Positivity `0 < f11Phi`. -/
theorem f11Phi_pos : 0 < f11Phi := by
  dsimp only [f11Phi]
  have hsqrt : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

/-- Defining quadratic identity `f11Phi ^ 2 = f11Phi + 1`. -/
theorem f11Phi_sq : f11Phi ^ 2 = f11Phi + 1 := by
  dsimp only [f11Phi]
  have h5 : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Rational lower bound `(8 / 5 : ℝ) ≤ f11Phi` (`φ ≥ 1.6`). -/
theorem f11Phi_ge_eight_fifths : (8 / 5 : ℝ) ≤ f11Phi := by
  dsimp only [f11Phi]
  have hsqrt : (11 / 5 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

/-- Upper bound `f11Phi < 2`. -/
theorem f11Phi_lt_two : f11Phi < 2 := by
  dsimp only [f11Phi]
  have hsqrt : Real.sqrt 5 < (3 : ℝ) := by
    have hle : Real.sqrt 5 ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by norm_num)
    have h9 : Real.sqrt 9 = (3 : ℝ) := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlt : Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  linarith

/-- Fibonacci recurrence for powers of the golden ratio: `φ^(k + 2) = φ^(k + 1) + φ^k`. -/
theorem f11Phi_pow_rec (k : Nat) : f11Phi ^ (k + 2) = f11Phi ^ (k + 1) + f11Phi ^ k := by
  calc
    f11Phi ^ (k + 2) = f11Phi ^ k * f11Phi ^ 2 := by ring
    _ = f11Phi ^ k * (f11Phi + 1) := by rw [f11Phi_sq]
    _ = f11Phi ^ (k + 1) + f11Phi ^ k := by ring

/-- Lower bound `f11Phi ^ n ≤ (fib (n + 2) : ℝ)` for every `n : Nat`. -/
theorem f11Phi_pow_le_fib : ∀ n : Nat, f11Phi ^ n ≤ (fib (n + 2) : ℝ)
  | 0 => by simp [fib]
  | 1 => by
      simp only [pow_one]
      have hlt : f11Phi < 2 := f11Phi_lt_two
      have hfib3 : (fib 3 : ℝ) = 2 := by norm_num [fib]
      linarith
  | k + 2 => by
      have ih1 := f11Phi_pow_le_fib k
      have ih2 := f11Phi_pow_le_fib (k + 1)
      have hpow := f11Phi_pow_rec k
      have hfib : (fib (k + 4) : ℝ) = (fib (k + 3) : ℝ) + (fib (k + 2) : ℝ) := by
        have hnat : fib (k + 4) = fib (k + 3) + fib (k + 2) := by
          simpa [Nat.add_assoc] using fib_succ_succ (k + 2)
        exact_mod_cast hnat
      rw [hpow, show k + 2 + 2 = k + 4 by omega, hfib]
      linarith

/-- Concrete rational exponential lower bound `(8 / 5 : ℝ) ^ n ≤ (fib (n + 2) : ℝ)`. -/
theorem eight_fifths_pow_le_fib (n : Nat) : (8 / 5 : ℝ) ^ n ≤ (fib (n + 2) : ℝ) :=
  le_trans (pow_le_pow_left₀ (by norm_num) f11Phi_ge_eight_fifths n) (f11Phi_pow_le_fib n)

/-- **Real-Valued `Ω(φ^n)` Zielonka Lower Bound (`Friedmann 2011`):**
For every `n ≥ 1`, `friedmann11Game n` (`5n` vertices, `11n - 3` edges, `3n + 2` max priority)
forces `3 * φ^n ≤ N(n) + 4` non-empty subgame calls and `5 * φ^n ≤ T(n) + 6` total recursive calls,
with `(8 / 5)^n ≤ φ^n`. -/
theorem zielonka_real_phi_lower_bound {n : Nat} (hn : 1 ≤ n) :
    let G := friedmann11Game n
    vsetCard (fun _ : Fin (5 * n) => true) = 5 * n ∧
    f11EdgeCount n = 11 * n - 3 ∧
    maxPrioInVSet G (fun _ => true) = 3 * n + 2 ∧
    (8 / 5 : ℝ) ^ n ≤ f11Phi ^ n ∧
    3 * f11Phi ^ n ≤ (zielonkaNonemptyCalls G : ℝ) + 4 ∧
    5 * f11Phi ^ n ≤ (zielonkaTotalCalls G : ℝ) + 6 ∧
    zielonkaTotalCalls G = 5 * fib (n + 2) - 6 ∧
    zielonkaNonemptyCalls G = 3 * fib (n + 2) - 4 := by
  obtain ⟨hv, he, hp, hT, hN, _, _⟩ := zielonka_exponential_lower_bound hn
  have hfib := f11Phi_pow_le_fib n
  have h2 : 2 ≤ fib (n + 2) := by
    have : ∀ m, 1 ≤ m → 2 ≤ fib (m + 2) := fun m => by
      induction m with
      | zero => intro hm; omega
      | succ k ih =>
          intro _
          by_cases hk : 1 ≤ k
          · have hih := ih hk
            have hstep : fib (k + 1 + 2) = fib (k + 2) + fib (k + 1) := by
              simpa [Nat.add_assoc] using fib_succ_succ (k + 1)
            omega
          · have hk0 : k = 0 := by omega
            subst hk0; decide
    exact this n hn
  have hpow85 : (8 / 5 : ℝ) ^ n ≤ f11Phi ^ n :=
    pow_le_pow_left₀ (by norm_num) f11Phi_ge_eight_fifths n
  have hNreal : 3 * f11Phi ^ n ≤ (zielonkaNonemptyCalls (friedmann11Game n) : ℝ) + 4 := by
    have h1 : (zielonkaNonemptyCalls (friedmann11Game n) : ℝ) + 4 = 3 * (fib (n + 2) : ℝ) := by
      have : zielonkaNonemptyCalls (friedmann11Game n) + 4 = 3 * fib (n + 2) := by rw [hN]; omega
      exact_mod_cast this
    rw [h1]; linarith
  have hTreal : 5 * f11Phi ^ n ≤ (zielonkaTotalCalls (friedmann11Game n) : ℝ) + 6 := by
    have h1 : (zielonkaTotalCalls (friedmann11Game n) : ℝ) + 6 = 5 * (fib (n + 2) : ℝ) := by
      have : zielonkaTotalCalls (friedmann11Game n) + 6 = 5 * fib (n + 2) := by rw [hT]; omega
      exact_mod_cast this
    rw [h1]; linarith
  exact ⟨hv, he, hp, hpow85, hNreal, hTreal, hT, hN⟩

/-- Concrete recursive-call table for Zielonka's algorithm on `friedmann11Game n` (`n = 1..5`):
total calls `4, 9, 19, 34, 59` and non-empty calls `2, 5, 11, 20, 35`. -/
theorem zielonka_concrete_counts_summary :
    (zielonkaTotalCalls (friedmann11Game 1) = 4 ∧
      zielonkaTotalCalls (friedmann11Game 2) = 9 ∧
      zielonkaTotalCalls (friedmann11Game 3) = 19 ∧
      zielonkaTotalCalls (friedmann11Game 4) = 34 ∧
      zielonkaTotalCalls (friedmann11Game 5) = 59) ∧
    (zielonkaNonemptyCalls (friedmann11Game 1) = 2 ∧
      zielonkaNonemptyCalls (friedmann11Game 2) = 5 ∧
      zielonkaNonemptyCalls (friedmann11Game 3) = 11 ∧
      zielonkaNonemptyCalls (friedmann11Game 4) = 20 ∧
      zielonkaNonemptyCalls (friedmann11Game 5) = 35) := by
  obtain ⟨t1, t2, t3, t4, t5, n1, n2, n3, n4, n5⟩ := friedmann11Game_concrete_counts
  exact ⟨⟨t1, t2, t3, t4, t5⟩, ⟨n1, n2, n3, n4, n5⟩⟩

/-! ## Section 2: `Ω(2^n)` Strategy-Iteration Lower Bound & VJ00 Termination Integration -/

/-- Quantitative lower bounds on Friedmann's exact `switch_all` step count `9 * 2^n - 8`:
it satisfies `2^n + 2 ≤ 9 * 2^n - 8` for all `n ≥ 1` and strictly exceeds the vertex count
`10 * n + 5` for all `n ≥ 2`. -/
theorem friedmann09_step_count_beats_linear :
    (∀ n : Nat, 1 ≤ n → 2 ^ n + 2 ≤ 9 * 2 ^ n - 8) ∧
    (∀ n : Nat, 2 ≤ n → 10 * n + 5 < 9 * 2 ^ n - 8) := by
  constructor
  · intro n hn
    have hpow : 2 ≤ 2 ^ n := by
      have hn1 : n = (n - 1) + 1 := by omega
      rw [hn1, Nat.pow_succ]; have := Nat.one_le_pow (n - 1) 2 (by omega); omega
    omega
  · intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
        by_cases hm2 : 2 ≤ m
        · have hih := ih hm2
          have hpow : 4 ≤ 2 ^ m := by
            have hm : m = (m - 2) + 2 := by omega
            rw [hm, Nat.pow_add]; have := Nat.one_le_pow (m - 2) 2 (by omega); omega
          rw [Nat.pow_succ]
          omega
        · have hm1 : m = 1 := by omega
          subst hm1; decide

/-- **Real-Valued `Ω(2^n)` Strategy-Iteration Lower Bound (`Vöge–Jurdziński 2000` +
`Friedmann 2009 / 2011`):**
For every `n ≥ 1`, `friedmann09Game n` (`10n + 5` vertices, distinct priorities in `0..12n+10`)
exhibits valid `IsSwitchAllStep` and `IsSingleSwitchStep` trajectories of step counts
`N = 9 * 2^n - 8` and `M ≥ 9 * 2^n - 8`, respectively, reaching an exact joint fixed point
partition `(W₀, W₁)` bounded by `vj_switchAll_terminates` / `vj_singleSwitch_terminates`. -/
theorem friedmann09_real_exp_lower_bound {n : Nat} (hn : 1 ≤ n) :
    let G := friedmann09Game n
    HasDistinctPrios G ∧
    (∃ (seqAll seqSingle : Nat → EvenPosStrat (10 * n + 5)) (M : Nat)
        (W₀ W₁ : Fin (10 * n + 5) → Bool),
      let N := 9 * 2 ^ n - 8
      seqAll 0 = f09CfgToStrat (f09CfgOfTag n .init) ∧
      (∀ i : Nat, i ≤ N → ValidEvenStrat G (seqAll i)) ∧
      (∀ i : Nat, i < N → IsSwitchAllStep G (seqAll i) (seqAll (i + 1))) ∧
      IsJointFixedPoint G (seqAll N) (f09BestOdd (f09CfgOfTag n (.finalWalk (2 * n)))) ∧
      (9 : ℝ) * (2 : ℝ) ^ n - 8 = (N : ℝ) ∧
      N ≤ M ∧ (9 : ℝ) * (2 : ℝ) ^ n - 8 ≤ (M : ℝ) ∧
      seqSingle 0 = f09CfgToStrat (f09CfgOfTag n .init) ∧ seqSingle M = seqAll N ∧
      (∀ i : Nat, i ≤ M → ValidEvenStrat G (seqSingle i)) ∧
      (∀ i : Nat, i < M → IsSingleSwitchStep G (seqSingle i) (seqSingle (i + 1))) ∧
      (M + 1 ≤ (allFinFuns (10 * n + 5) (10 * n + 5)).length) ∧
      (∀ v : Fin (10 * n + 5), W₀ v = true ↔ EvenWinsFrom G v) ∧
      (∀ v : Fin (10 * n + 5), W₁ v = true ↔ OddWinsFrom G v)) := by
  obtain ⟨seqAll, seqSingle, M, W₀, W₁, h0, hVA, hSA, hFP, _,
    ⟨hNM, hS0, hSM, hVS, hSS, hTS⟩, ⟨hW0, hW1, _⟩⟩ := friedmann09_strategy_improvement_exp_lb n hn
  have hpow : 2 ≤ 2 ^ n := by
    have hn1 : n = (n - 1) + 1 := by omega
    rw [hn1, Nat.pow_succ]; have := Nat.one_le_pow (n - 1) 2 (by omega); omega
  have hNreal : (9 : ℝ) * (2 : ℝ) ^ n - 8 = ((9 * 2 ^ n - 8 : Nat) : ℝ) := by
    have hge : 8 ≤ 9 * 2 ^ n := by omega
    rw [Nat.cast_sub hge]; push_cast; rfl
  have hMreal : (9 : ℝ) * (2 : ℝ) ^ n - 8 ≤ (M : ℝ) := by
    rw [hNreal]; exact_mod_cast hNM
  exact ⟨friedmann09Game_hasDistinctPrios n,
    ⟨seqAll, seqSingle, M, W₀, W₁, h0, hVA, hSA, hFP, hNreal, hNM, hMreal, hS0, hSM, hVS, hSS,
      hTS, hW0, hW1⟩⟩

/-- **VJ00 Joint Fixed Point ↔ Canonical `UP ∩ coUP` Least Progress Measure Bridge:**
On every finite parity game with distinct priorities, Vöge–Jurdziński discrete strategy improvement
possesses a joint fixed point `(σ*, τ*)` whose valuation parity `(evalPair G σ* τ* v).omega % 2`
characterizes the exact same winning partition as Jurdziński's canonical least small progress
measures `leastEvenProgressMeasure G` and `leastEvenProgressMeasure G.dual`. -/
theorem vj_fixedPoint_matches_canonical_progress_measure {V P : Nat}
    (G : PNP.ParityGameUPCoUPAndWitnessing.ParityGame V P) (hdist : HasDistinctPrios G) :
    ∃ (σ : EvenPosStrat V) (τ : OddPosStrat V),
      IsJointFixedPoint G σ τ ∧
      (∀ v : Fin V,
        ((evalPair G σ τ v).omega % 2 = 0 ↔
          PNP.ParityGameUPCoUPAndWitnessing.leastEvenProgressMeasure G v ≠ none) ∧
        ((evalPair G σ τ v).omega % 2 = 1 ↔
          PNP.ParityGameUPCoUPAndWitnessing.leastEvenProgressMeasure G.dual v ≠ none)) := by
  obtain ⟨σ, τ, hfp⟩ := vj_jointFixedPoint_exists hdist
  refine ⟨σ, τ, hfp, fun v => ?_⟩
  obtain ⟨hE, hO⟩ := vj_fixedPoint_winning_regions hdist hfp v
  obtain ⟨hPM0, hPM1, _⟩ :=
    PNP.ParityGameUPCoUPAndWitnessing.parityGame_up_inter_coup_canonical_witness G v
  exact ⟨hE.symm.trans hPM0, hO.symm.trans hPM1⟩

/-! ## Section 3: Cross-Domain Synthesis with `UP ∩ coUP`, Proof Complexity, & Complexity Barriers -/

/-- **Solver Lower Bounds vs. Structural Witnessing & Barrier Atlas:**
Unites:
1. Friedmann (2011) `Ω(φ^n)` worst-case lower bound for Zielonka's recursive algorithm (`n ≥ 1`),
   together with concrete spot checks (`T(1..5) = 4, 9, 19, 34, 59`; `N(1..5) = 2, 5, 11, 20, 35`),
2. Vöge–Jurdziński (2000) + Friedmann (2009 / 2011) `Ω(2^n)` worst-case lower bound for both
   `IsSwitchAllStep` and `IsSingleSwitchStep` discrete strategy improvement (`10, 28, 64, 136` steps
   for `n = 1..4`) and general finite-game termination (`vj_switchAll_terminates`,
   `vj_singleSwitch_terminates`, `vj_jointFixedPoint_exists`),
3. Canonical `UP ∩ coUP` / `NP ∩ coNP` parity-game progress-measure witnessing & determinacy
   (`PNP.ParityGameUPCoUPAndWitnessing`),
4. Propositional parity-game proof complexity & `TFNP` witnessing
   (`PNP.ParityGamesProofComplexityAtlas`),
5. Büchi–Landweber (1969) infinite-game determinacy & finite-state Church synthesis
   (`PNP.InfiniteGamesBuchiLandweber69Atlas`), and
6. Unconditional constructive circuit separations (`PNP.GrandBarrierSynthesis`). -/
theorem parity_game_solver_lower_bounds_grand_atlas
    {V P : Nat} {V₀ I O Q : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype Q] [DecidableEq Q]
    (G_pg : PNP.ParityGameUPCoUPAndWitnessing.ParityGame V P) (v₀ : Fin V)
    (G_bl : PNP.BL69ParityAndMullerDeterminacyCore.ParityGame V₀)
    (M_bl : PNP.BL69ParityAndMullerDeterminacyCore.MullerGame V₀)
    (P_bl : PNP.BL69ChurchSynthesisAndSharpnessTheorem.ChurchProblem I O Q)
    (F_bl : Finset V₀) (u₀ : V₀) :
    -- (1) Zielonka's recursive algorithm: `Ω(φ^n)` lower bound & concrete counts
    (∀ n : Nat, 1 ≤ n →
      3 * f11Phi ^ n ≤ (zielonkaNonemptyCalls (friedmann11Game n) : ℝ) + 4 ∧
      5 * f11Phi ^ n ≤ (zielonkaTotalCalls (friedmann11Game n) : ℝ) + 6) ∧
    (zielonkaTotalCalls (friedmann11Game 1) = 4 ∧ zielonkaTotalCalls (friedmann11Game 2) = 9 ∧
      zielonkaTotalCalls (friedmann11Game 3) = 19 ∧ zielonkaTotalCalls (friedmann11Game 4) = 34 ∧
      zielonkaTotalCalls (friedmann11Game 5) = 59) ∧
    -- (2) Discrete strategy improvement: `Ω(2^n)` lower bound & concrete counts
    (∀ n : Nat, 1 ≤ n →
      ∃ (seqAll seqSingle : Nat → EvenPosStrat (10 * n + 5)) (M : Nat)
        (W₀ W₁ : Fin (10 * n + 5) → Bool),
        let N : Nat := 9 * 2 ^ n - 8
        (9 : ℝ) * (2 : ℝ) ^ n - 8 = (N : ℝ) ∧ N ≤ M ∧
        (∀ i : Nat, i < N → IsSwitchAllStep (friedmann09Game n) (seqAll i) (seqAll (i + 1))) ∧
        (∀ i : Nat, i < M → IsSingleSwitchStep (friedmann09Game n) (seqSingle i) (seqSingle (i + 1))) ∧
        (∀ v : Fin (10 * n + 5), W₀ v = true ↔ EvenWinsFrom (friedmann09Game n) v) ∧
        (∀ v : Fin (10 * n + 5), W₁ v = true ↔ OddWinsFrom (friedmann09Game n) v)) ∧
    ((f09TagList 1).length - 1 = 10 ∧ (f09TagList 2).length - 1 = 28 ∧
      (f09TagList 3).length - 1 = 64 ∧ (f09TagList 4).length - 1 = 136) ∧
    -- (3) VJ00 general fixed-point existence matched with canonical `UP ∩ coUP` progress measures
    (HasDistinctPrios G_pg →
      ∃ (σ : EvenPosStrat V) (τ : OddPosStrat V),
        IsJointFixedPoint G_pg σ τ ∧
        ((evalPair G_pg σ τ v₀).omega % 2 = 0 ↔
          PNP.ParityGameUPCoUPAndWitnessing.leastEvenProgressMeasure G_pg v₀ ≠ none)) ∧
    -- (4) Parity-game positional determinacy & canonical `UP ∩ coUP` least progress measure
    (((PNP.ParityGameUPCoUPAndWitnessing.EvenWinsFrom G_pg v₀ ∨
        PNP.ParityGameUPCoUPAndWitnessing.OddWinsFrom G_pg v₀) ∧
      ¬ (PNP.ParityGameUPCoUPAndWitnessing.EvenWinsFrom G_pg v₀ ∧
        PNP.ParityGameUPCoUPAndWitnessing.OddWinsFrom G_pg v₀)) ∧
      (PNP.ParityGameUPCoUPAndWitnessing.EvenWinsFrom G_pg v₀ ↔
        PNP.ParityGameUPCoUPAndWitnessing.leastEvenProgressMeasure G_pg v₀ ≠ none) ∧
      (PNP.ParityGameUPCoUPAndWitnessing.OddWinsFrom G_pg v₀ ↔
        PNP.ParityGameUPCoUPAndWitnessing.leastEvenProgressMeasure G_pg.dual v₀ ≠ none)) ∧
    -- (5) Propositional parity-game proof complexity, BL69 infinite games, & GrandBarrierSynthesis
    (type_of% @PNP.ParityGamesProofComplexityAtlas.parity_games_proof_complexity_atlas) ∧
    (type_of% (@PNP.InfiniteGamesBuchiLandweber69Atlas.bl69_grand_atlas_synthesis
      V₀ I O Q _ _ _ _ _ _ _ _ G_bl M_bl P_bl F_bl u₀)) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang := by
  refine ⟨fun n hn => let h := zielonka_real_phi_lower_bound hn; ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
    zielonka_concrete_counts_summary.1,
    fun n hn => by
      obtain ⟨_, seqAll, seqSingle, M, W₀, W₁, _, _, hSA, _, hNreal, hNM, _, _, _, _, hSS, _, hW0, hW1⟩ :=
        friedmann09_real_exp_lower_bound hn
      exact ⟨seqAll, seqSingle, M, W₀, W₁, hNreal, hNM, hSA, hSS, hW0, hW1⟩,
    friedmann09_concrete_step_counts,
    fun hdist => by
      obtain ⟨σ, τ, hfp, hpm⟩ := vj_fixedPoint_matches_canonical_progress_measure G_pg hdist
      exact ⟨σ, τ, hfp, (hpm v₀).1⟩,
    ⟨PNP.ParityGameUPCoUPAndWitnessing.parityGame_positional_determinacy G_pg v₀,
     (PNP.ParityGameUPCoUPAndWitnessing.parityGame_up_inter_coup_canonical_witness G_pg v₀).1,
     (PNP.ParityGameUPCoUPAndWitnessing.parityGame_up_inter_coup_canonical_witness G_pg v₀).2.1⟩,
    @PNP.ParityGamesProofComplexityAtlas.parity_games_proof_complexity_atlas,
    PNP.InfiniteGamesBuchiLandweber69Atlas.bl69_grand_atlas_synthesis G_bl M_bl P_bl F_bl u₀,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end PNP.ParityGameSolverLowerBoundsAtlas
