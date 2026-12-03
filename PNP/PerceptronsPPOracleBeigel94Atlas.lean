/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BeigelOraclePNPvPPTheorem
import PNP.AC0ParityLowerBound
import PNP.Depth3ThresholdCircuitCore
import PNP.BKZTodaCollapseBoundedArith
import PNP.OracleComplexityClasses

/-!
# Atlas: Perceptrons, `PP`, and the Polynomial Hierarchy (Beigel 1994)

This capstone packages the four-module formalization of Richard Beigel, *"Perceptrons, `PP`, and
the Polynomial Hierarchy"* (*Computational Complexity* 4(4):339–349, 1994,
`doi:10.1007/BF01263422`; preliminary version *Structures 1992*, pp. 14–19), together with the
Minsky–Papert order lower bound (*Perceptrons*, MIT Press, 1969), into four pillars:

1. **Pillar 1 — perceptron order and the Minsky–Papert bound
   (`PNP.BeigelPerceptronOrderDegreeCore`):** order-`d` Perceptrons with real, rational, or
   integer weights compute exactly the functions of threshold degree `≤ d`;
   `AND_m ∘ OR_{4m²}` needs order exactly `m`; `PARITY_n` needs order exactly `n`; `OMB_n` has an
   order-`1` Perceptron with weights `± 2^i` but every order-`1` integer Perceptron for it has total
   weight `≥ fib (n - 1)`, and every order-`d` integer Perceptron for it has
   `3 ^ (n / (32 d²)) ≤ 4 · weight + 3`.
2. **Pillar 2 — from `PP^A` machines to perceptrons (`PNP.BeigelAC0PerceptronSwitchingCore`):**
   a `PP` machine whose paths make `≤ t` queries is an order-`≤ t` Perceptron on each oracle slice;
   computing `OMB_N` then needs `3 ^ (N / (32 t²)) ≤ 2 · paths + 1`; thresholds of shallow
   decision trees cannot compute `PARITY` after a collapsing restriction; `OMB` on a `2ⁿ`-bit slice
   is decided by `n + 1` adaptive `NP^A` queries.
3. **Pillar 3 — the oracle (`PNP.BeigelOraclePNPvPPTheorem`):** for every sequence of clocked
   polynomial-time `PP` oracle machines there is an oracle `A` with `L_OMB(A) ∈ P^{NP^A}` that no
   machine of the sequence decides; hence no relativizing argument proves `P^{NP} ⊆ PP`.
4. **Pillar 4 — published bridges:** the unconditional `PARITY ∉ AC⁰` theorem
   (`PNP.AC0ParityLowerBound.parity_not_in_AC0`), the depth-`3` threshold upper bound for `GIP`
   (`PNP.Depth3ThresholdCircuitCore.gipSymCircuit_computes`), the degree bound for Toda's
   modulus-amplifying polynomials (`PNP.BKZTodaCollapseBoundedArith.todaPoly_natDegree_le`), and
   the relativized inclusion `P^A ⊆ NP^A`
   (`PNP.OracleComplexityClasses.inPA_imp_inNPA`).

## Scope

* The separating language is `L_OMB ∈ P^{NP^A}`. The statement `P^{NP^A}_{tt} ⊄ PP^A` is not
  claimed: `P^{NP}_{tt} ⊆ PP` holds relative to every oracle (Beigel–Hemachandra–Wechsung).
* `AND_m ∘ OR_k` is a depth-`2` `AC⁰` formula, so it lies in `THR ∘ AC⁰`; the order lower bound
  for it concerns Perceptrons (thresholds of `AND`s of bounded fan-in), not `THR ∘ AC⁰`.
* The `THR ∘ AC⁰` lower bound for `PARITY` is proved relative to a collapsing restriction; the
  probabilistic switching lemma supplying that restriction is not reproved in these modules.
* Toda's theorem `PH ⊆ P^{PP}` itself is not formalized here; Pillar 3 shows only that no
  relativizing proof can sharpen it to `PH ⊆ PP`.
-/

set_option autoImplicit false

namespace PNP.PerceptronsPPOracleBeigel94Atlas

open PNP.SherstovApproxDegreeDualCore PNP.BeigelPerceptronOrderDegreeCore
open PNP.BeigelAC0PerceptronSwitchingCore PNP.BeigelOraclePNPvPPTheorem

/-- **Pillar 1 (`PerceptronOrderAndMinskyPapertLB`):** the perceptron-order facts. Every field is
a closed theorem. -/
structure PerceptronOrderAndMinskyPapertLB : Prop where
  -- Order-`d` Perceptrons compute exactly the functions of threshold degree `≤ d`.
  orderIffDegree : ∀ (n d : ℕ) (f : (Fin n → Bool) → Bool),
    (∃ P : Perceptron n, P.OrderLe d ∧ P.Computes f) ↔ HasThresholdDegLe (sgnFn f) d
  -- Real and integer weights give the same order-`d` Perceptrons.
  realIffInt : ∀ (n d : ℕ) (f : (Fin n → Bool) → Bool),
    (∃ P : Perceptron n, P.OrderLe d ∧ P.Computes f) ↔
      (∃ P : IntPerceptron n, P.OrderLe d ∧ P.Computes f)
  -- `AND_m ∘ OR_{4m²}` needs order `≥ m`.
  mpOrderLB : ∀ (m : ℕ), 1 ≤ m → ∀ P : Perceptron (m * (4 * m ^ 2)),
    P.Computes (mpAndOr m (4 * m ^ 2)) → m ≤ P.order ∧ m * (4 * m ^ 2) ≤ 4 * P.order ^ 3
  -- `AND_m ∘ OR_k` has an order-`m` Perceptron.
  mpOrderUB : ∀ m k : ℕ, ∃ P : Perceptron (m * k), P.OrderLe m ∧ P.Computes (mpAndOr m k)
  -- `PARITY_n` needs order exactly `n`.
  parityExact : ∀ n d : ℕ,
    (∃ P : Perceptron n, P.OrderLe d ∧ P.Computes (parityBool (n := n))) ↔ n ≤ d
  -- `OMB_n` has an order-`1` Perceptron with exponential weights.
  ombThr1 : ∀ n : ℕ, (ombExpThr1 n).OrderLe 1 ∧ (ombExpThr1 n).Computes (ombBool n)
  -- Every order-`1` integer Perceptron for `OMB_n` has total weight `≥ fib (n - 1)`.
  ombOrder1WeightLB : ∀ (n : ℕ), 2 ≤ n → ∀ P : IntPerceptron n, P.OrderLe 1 →
    P.Computes (ombBool n) → Nat.fib (n - 1) ≤ P.totalWeight
  -- Beigel's weight-order tradeoff for `OMB_n`.
  ombWeightOrderLB : ∀ (n d : ℕ), 2 ≤ n → 1 ≤ d → ∀ P : IntPerceptron n, P.OrderLe d →
    P.Computes (ombBool n) → 3 ^ (n / (32 * d ^ 2)) ≤ 4 * P.totalWeight + 3

/-- Pillar 1 holds. -/
theorem perceptronOrderAndMinskyPapertLB : PerceptronOrderAndMinskyPapertLB where
  orderIffDegree := fun _ _ f => perceptron_iff_hasThresholdDegLe f
  realIffInt := fun _ _ f => perceptron_iff_intPerceptron f
  mpOrderLB := fun _ hm P hP => mpAndOr_perceptron_order_lb hm P hP
  mpOrderUB := mpAndOr_perceptron_order_ub
  parityExact := parity_exact_perceptron_order
  ombThr1 := omb_thr1_exp_weight_ub
  ombOrder1WeightLB := fun _ hn P hord hP => omb_order1_weight_lb hn P hord hP
  ombWeightOrderLB := fun _ _ hn hd P hord hP => beigel_omb_intPerceptron_weight_lb hn hd P hord hP

/-- **Pillar 2 (`PPToPerceptronAndTHRAC0LB`):** the machine-to-perceptron translation and its
consequences. Every field is a closed theorem. -/
structure PPToPerceptronAndTHRAC0LB : Prop where
  -- A `PP` machine with `≤ t` queries per path is an order-`≤ t` Perceptron on the slice.
  ppToPerceptron : ∀ (N t : ℕ) (M : PPTreeMachine N), M.DepthLe t →
    ∃ P : Perceptron N, P.OrderLe t ∧ P.Computes M.eval
  -- Fueled operational `PP` machines with fuel `t` induce order-`≤ t` Perceptrons.
  fuelToPerceptron : ∀ (C α : Type) (N : ℕ) (P : PPFuelMachine C α)
    (enc : α → Option (Fin N)) (bg : α → Bool),
    ∃ Q : Perceptron N, Q.OrderLe P.fuel ∧ ∀ y, Q.eval y = P.accepts (sliceOracle enc bg y)
  -- Computing `OMB_N` with `≤ t` queries per path needs exponentially many paths.
  ombPathsLB : ∀ (N t : ℕ), 1 ≤ t → ∀ M : PPTreeMachine N, M.DepthLe t →
    (∀ x, M.eval x = ombBool N x) → (3 : ℝ) ^ (N / (32 * t ^ 2)) ≤ 2 * M.paths + 1
  -- Computing `AND_m ∘ OR_{4m²}` needs `m` queries on some path.
  mpQueriesLB : ∀ (m t : ℕ), 1 ≤ m → ∀ M : PPTreeMachine (m * (4 * m ^ 2)), M.DepthLe t →
    (∀ x, M.eval x = mpAndOr m (4 * m ^ 2) x) → m ≤ t
  -- A collapsing restriction rules out `THR ∘ C` circuits for `PARITY`.
  parityRestrictionLB : ∀ (n' e d : ℕ), 1 ≤ n' → d < n' → ∀ (C : ThrOver (n' + e))
    (zt : Fin e → Bool),
    (∀ j, ∃ T : DTree n', T.depth ≤ d ∧ ∀ y, T.eval y = C.sub j (Fin.append y zt)) →
    ¬ ∀ x, C.eval x = parityBool x
  -- `AND_m ∘ OR_k` is a depth-`≤ 2` `AC⁰` formula.
  mpInAC0 : ∀ m k : ℕ, (∀ x, (mpCircuit m k).eval x = mpAndOr m k x) ∧
    (mpCircuit m k).depth ≤ 2 ∧ (mpCircuit m k).size = m * (k + 1) + 1
  -- `OMB` on a `2ⁿ`-bit slice is decided by `n + 1` adaptive `NP^A` queries.
  ombInPNP : ∀ (n : ℕ) (x : Fin (2 ^ n) → Bool),
    ClockedOracle.outcome (ombSearchTree n) (existsAbove n (sliceToNat x)) =
      some (ombBool (2 ^ n) x) ∧ qtHeight (ombSearchTree n) = n + 1

/-- Pillar 2 holds. -/
theorem ppToPerceptronAndTHRAC0LB : PPToPerceptronAndTHRAC0LB where
  ppToPerceptron := fun _ _ M hM => ppTree_to_perceptron M hM
  fuelToPerceptron := fun _ _ _ P enc bg => ppFuel_to_perceptron P enc bg
  ombPathsLB := fun _ _ ht M hM hcomp => ppTree_omb_paths_lb ht M hM hcomp
  mpQueriesLB := fun _ _ hm M hM hcomp => ppTree_mp_order_lb hm M hM hcomp
  parityRestrictionLB := fun _ _ _ hn' hd C zt hc => thrOver_parity_restriction_lb hn' hd C zt hc
  mpInAC0 := fun m k => ⟨mpCircuit_eval m k, mpCircuit_depth_le m k, mpCircuit_size m k⟩
  ombInPNP := fun n x => ⟨ombSearchTree_outcome n x, ombSearchTree_height n⟩

/-- **Pillar 3 (`OracleSeparationPNPvPP`):** the oracle construction and the relativization
barrier. Every field is a closed theorem. -/
structure OracleSeparationPNPvPP : Prop where
  -- The finite diagonalization stage.
  finiteStage : ∀ (M : PPOracleMachine) (n : ℕ) (B : Orc), Good M n →
    ∃ y : Fin (2 ^ n) → Bool, M.accepts (patch B n y) n ≠ lomb (patch B n y) n
  -- Every polynomial-time `PP` machine has arbitrarily large good stage lengths.
  goodLengths : ∀ (M : PPOracleMachine) (b : ℕ), ∃ n, b ≤ n ∧ Good M n
  -- The oracle separating `P^{NP^A}` from the given `PP^A` machines.
  separation : ∀ Ms : ℕ → PPOracleMachine, ∃ A : Orc,
    (∀ n, ClockedOracle.outcome (ombSearchTree n) (existsAbove n (A n)) = some (lomb A n) ∧
      qtHeight (ombSearchTree n) = n + 1) ∧
    ∀ e, ∃ n, (Ms e).accepts A n ≠ lomb A n
  -- No relativizing argument places `L_OMB` in `PP`.
  barrier : ∀ Ms : ℕ → PPOracleMachine, ¬ ∀ A : Orc, ∃ e, ∀ n, (Ms e).accepts A n = lomb A n

/-- Pillar 3 holds. -/
theorem oracleSeparationPNPvPP : OracleSeparationPNPvPP where
  finiteStage := diag_stage
  goodLengths := exists_good
  separation := beigel_oracle_separation
  barrier := no_relativizing_PNP_in_PP

/-- **Pillar 4 (`PublishedTodaAC0OracleBridges`):** statements imported from published modules
that frame the development. Every field is a closed theorem. -/
structure PublishedTodaAC0OracleBridges : Prop where
  -- `PARITY ∉ AC⁰`: no polynomial-size bounded-depth family computes `parityWord`.
  parityNotInAC0 : ∀ (d A k : ℕ) (C : ℕ → PNP.AC0ParityLowerBound.AC0Circuit),
    (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) → (∀ n, (C n).depth ≤ d) →
    (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
    ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
      (C n).eval x = PNP.AC0ParityLowerBound.parityWord x)
  -- `GIP` has a depth-`3` `MAJ ∘ SYM ∘ AND` circuit.
  gipDepth3 : ∀ (k n : ℕ) (y : Fin k → Fin n → Bool),
    (PNP.Depth3ThresholdCircuitCore.gipSymCircuit k n).eval
        (PNP.Depth3ThresholdCircuitCore.nofAssign y) =
      PNP.BPSNOFDiscrepancyAndGIPBounds.gip k n y
  -- Toda's modulus-amplifying polynomials have degree `≤ 3^t`.
  todaDegree : ∀ t : ℕ, (PNP.BKZTodaCollapseBoundedArith.todaPoly t).natDegree ≤ 3 ^ t
  -- Relativized `P^A ⊆ NP^A`.
  pInNP : ∀ A L : PNP.OracleCircuit.Word → Bool,
    PNP.OracleComplexityClasses.InPA A L → PNP.OracleComplexityClasses.InNPA A L

/-- Pillar 4 holds. -/
theorem publishedTodaAC0OracleBridges : PublishedTodaAC0OracleBridges where
  parityNotInAC0 := PNP.AC0ParityLowerBound.parity_not_in_AC0
  gipDepth3 := PNP.Depth3ThresholdCircuitCore.gipSymCircuit_computes
  todaDegree := PNP.BKZTodaCollapseBoundedArith.todaPoly_natDegree_le
  pInNP := fun _ _ h => PNP.OracleComplexityClasses.inPA_imp_inNPA h

/-- **Beigel 1994 atlas (`beigel94_atlas`):** all four pillars hold. -/
theorem beigel94_atlas :
    PerceptronOrderAndMinskyPapertLB ∧ PPToPerceptronAndTHRAC0LB ∧ OracleSeparationPNPvPP ∧
      PublishedTodaAC0OracleBridges :=
  ⟨perceptronOrderAndMinskyPapertLB, ppToPerceptronAndTHRAC0LB, oracleSeparationPNPvPP,
    publishedTodaAC0OracleBridges⟩

end PNP.PerceptronsPPOracleBeigel94Atlas
