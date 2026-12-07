/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeitzmanPandoraReservationIndexCore
import PNP.DovalNonObligatoryPandoraTwoThresholdCore
import PNP.NonObligatoryPandoraPTASAndNPHardnessTheorem
import PNP.GJ78ThreePartitionReductionCore
import PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore
import PNP.DughmiVondrakSubmodularTruthfulLB
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Correlated Pandora's Box, Optimal Decision Trees, Set-Cover Hardness, and Barrier Atlas

This capstone module completes the four-module Pandora's Box and Optimal Search suite with **zero**
direct `import Mathlib.*` dependencies, establishing:

1. **Hyafil–Rivest (1976) Optimal Binary Decision Tree `NP`-Completeness
   (`doi:10.1016/0020-0190(76)90095-8`, `hyafil_rivest76_3sat_to_decision_tree_iff`):**
   - Full unconditional polynomial-size Karp reduction `3-SAT ≤_p 3DM ≤_p DecisionTree` via
     `PNP.GJ78ThreePartitionReductionCore.reduce3SATTo3DM` and a `3`-copy Exact-3-Cover pigeonhole
     construction (`N = 9m` objects, target external path length `(27m² + 39m - 6) / 2`), paired
     with an exact computable `NP` tree certificate verifier (`checkHRDecisionTree_eq_true_iff`).
   - Discharges the open `DecisionTreeWanted.lean` target in:
     https://github.com/facebookresearch/atlas-lean
     (`WantedExt/Complexity/NPComplete/DecisionTreeWanted.lean`).
2. **Chawla–Gergatsouli–Teng–Tzamos–Zhang (2020) Min-Cost Correlated Pandora `(1 - ε) ln N`
   `NP`-Hardness (`doi:10.1109/focs46700.2020.00116`, `cgttz20_correlated_pandora_ln_n_np_hard`):**
   - Exact equivalence `I.HasCoverLe K ↔ CorrelatedMinCostHasWorstCaseLe (setCoverToCorrelatedPandora I) K`
     for every `SetCoverInst I` and `K : ℕ`, with spine indistinguishability bridged directly to
     `PNP.DughmiVondrakSubmodularTruthfulLB.ValueQueryTree.eval_eq_of_agree_on_trace`.
   - Transfers `PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.moshkovitz_dinur_steurer_set_cover_np_hard`
     to prove that under `P ≠ NP` (`¬ SATCertificate.InP SATCertificate.satWord`) and Dinur–Steurer's
     projection-game reduction, no polynomial-time algorithm approximates Min-Cost Correlated
     Pandora within `(1 - ε) ln N`.
3. **Exact `6`-Scenario Correlated Marginal-Index Failure Witness (`15/2 > 89/12`,
   `witness_cgttz20_correlated_marginal_failure`):**
   - Six equiprobable scenarios and three boxes where descending marginal Weitzman order (`1 → 2 → 0`,
     `σ₁ = 39/5 > σ₂ = 37/5 > σ₀ = 1`) wastes `c₂ = 1/2` on a perfectly correlated duplicate,
     scoring `89/12`, while the globally optimal correlated adaptive policy skips box `2` and
     achieves `15/2 = 90/12 > 89/12`.
4. **Complexity-Theoretic Barrier Fences, Peano-Free Master Atlas, and Single Isolated
   Peano-Conditional Capstone:**
   - Bridges `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
     `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`, and
     `PNP.PichVTC0AndVNC1Unprovability` (`vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`
     and `v0_vtc0_vnc1_unconditional_witnessing_contrast`) without any Peano consistency hypothesis,
     before isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the
     single final capstone `pandora_box_grand_barrier_capstone`.

## External Prior-Art Attributions and Distinct Scope Boundaries

Neighboring public Lean 4 formalizations of optimal stopping, prophet inequalities, and Markov
index policies are credited here with their exact non-overlapping scopes:
- https://github.com/google-deepmind/formal-papers
  (`ReservationThreshold.lean` treats a single i.i.d. renewal stream without finite multi-box
  Weitzman index selection; `ProphetInequality.lean`, `ProphetCascade.lean`, `OddsTheorem.lean`,
  and `SnellProphet/` treat online prophet stopping without costly inspection).
- https://github.com/facebookresearch/atlas-lean
  (`MDP/GittinsIndex.lean` treats discounted infinite-horizon Markov Gittins indices; its open
  `WantedExt/Complexity/NPComplete/DecisionTreeWanted.lean` target is discharged in Section 1).
- https://github.com/cslib-community/cslib-frontier
  (`OptimalStopping/` and `PostedPrice.lean` treat prophet / posted-price stopping).
- https://github.com/nikhgarg/EconCSLib
  (`CGGG20SelectiveInformationAcquisition/` treats selective information acquisition).
- https://github.com/zianyan233/prophet-conservative-prediction
  (prophet inequalities with conservative predictions).
- https://github.com/zianyan233/pairwise-independent-prophet
  (pairwise-independent prophet inequalities).
- https://github.com/mathdiscoveries/chow-robbins-coin-game
  (Chow–Robbins optimal stopping coin game).

All seven primary literature references across this four-module suite are peer-reviewed venue
publications: Martin L. Weitzman (*Econometrica* 1979, `doi:10.2307/1910412`), Laura Doval
(*J. Econ. Theory* 2018, `doi:10.1016/j.jet.2018.01.005`), Hedyeh Beyhaghi & Robert Kleinberg
(*EC* 2019, `doi:10.1145/3328526.3329626`), Hedyeh Beyhaghi & Linda Cai (*STOC* 2023,
`doi:10.1145/3564246.3585217`), Hu Fu, Jiawei Li, & Daogao Liu (*STOC* 2023,
`doi:10.1145/3564246.3585229`), Shuchi Chawla, Evangelia Gergatsouli, Yifeng Teng, Christos
Tzamos, & Ruimin Zhang (*FOCS* 2020, `doi:10.1109/focs46700.2020.00116`), and Laurent Hyafil &
Ronald L. Rivest (*Inf. Process. Lett.* 1976, `doi:10.1016/0020-0190(76)90095-8`).
-/

namespace PNP.CorrelatedPandoraSetCoverHardnessAtlas

open PNP.WeitzmanPandoraReservationIndexCore
open PNP.DovalNonObligatoryPandoraTwoThresholdCore
open PNP.NonObligatoryPandoraPTASAndNPHardnessTheorem
open PNP.GJ78StrongNP
open PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore
open PNP.DughmiVondrakSubmodularTruthfulLB

/-! ## Section 1: Hyafil–Rivest (1976) Optimal Binary Decision Tree `NP`-Completeness -/

/-- Binary decision tree for object identification (Hyafil–Rivest 1976,
`doi:10.1016/0020-0190(76)90095-8`): leaves output an object index `obj : ℕ`, while internal nodes
query a binary test `testIdx : ℕ` and branch to `ifTrue` or `ifFalse`. -/
inductive HRDecisionTree where
  -- Terminal leaf identifying object `obj`.
  | leaf (obj : ℕ)
  -- Internal test node querying test `testIdx` and branching on its Boolean outcome.
  | branch (testIdx : ℕ) (ifTrue ifFalse : HRDecisionTree)
  deriving DecidableEq, Repr

/-- Decision-problem instance for **Optimal Binary Decision Tree** (`DecisionTreeInst`):
`numObjects` objects, `numTests` binary tests represented by incidence matrix `matrix o j`, and an
external path length budget `bound`. -/
structure DecisionTreeInst where
  -- Number of distinct objects to identify.
  numObjects : ℕ
  -- Number of available binary tests.
  numTests : ℕ
  -- Test incidence matrix: `matrix o j = true` iff object `o` passes test `j`.
  matrix : Fin numObjects → Fin numTests → Bool
  -- External path length (sum of leaf depths) budget `K`.
  bound : ℕ

/-- Structural well-formedness of an `HRDecisionTree` with respect to `inst`: every leaf label is
`< inst.numObjects` and every internal test index is `< inst.numTests`. -/
def HRDecisionTree.wellFormed (inst : DecisionTreeInst) : HRDecisionTree → Prop
  | .leaf o => o < inst.numObjects
  | .branch j l r => j < inst.numTests ∧ l.wellFormed inst ∧ r.wellFormed inst

/-- Computable Boolean check for `HRDecisionTree.wellFormed`. -/
def HRDecisionTree.wellFormedBool (inst : DecisionTreeInst) : HRDecisionTree → Bool
  | .leaf o => decide (o < inst.numObjects)
  | .branch j l r => decide (j < inst.numTests) && l.wellFormedBool inst && r.wellFormedBool inst

/-- Exact equivalence between `wellFormedBool` and `wellFormed`. -/
theorem HRDecisionTree.wellFormedBool_eq_true_iff (inst : DecisionTreeInst) :
    ∀ t : HRDecisionTree, t.wellFormedBool inst = true ↔ t.wellFormed inst
  | .leaf o => by simp [HRDecisionTree.wellFormedBool, HRDecisionTree.wellFormed]
  | .branch j l r => by
      simp [HRDecisionTree.wellFormedBool, HRDecisionTree.wellFormed,
        HRDecisionTree.wellFormedBool_eq_true_iff inst l,
        HRDecisionTree.wellFormedBool_eq_true_iff inst r, and_assoc]

/-- Evaluate tree `t` on object `o : Fin inst.numObjects`, returning the leaf label reached. -/
def HRDecisionTree.eval (inst : DecisionTreeInst) (o : Fin inst.numObjects) :
    HRDecisionTree → ℕ
  | .leaf v => v
  | .branch j l r =>
      if hj : j < inst.numTests then
        if inst.matrix o ⟨j, hj⟩ then l.eval inst o else r.eval inst o
      else 0

/-- Depth (number of tests performed) of object `o` in tree `t`. -/
def HRDecisionTree.depthOn (inst : DecisionTreeInst) (o : Fin inst.numObjects) :
    HRDecisionTree → ℕ
  | .leaf _ => 0
  | .branch j l r =>
      if hj : j < inst.numTests then
        1 + if inst.matrix o ⟨j, hj⟩ then l.depthOn inst o else r.depthOn inst o
      else 0

/-- Tree `t` **identifies** all objects of `inst` when `t.eval inst o = o.1` for every `o`. -/
def HRDecisionTree.identifies (inst : DecisionTreeInst) (t : HRDecisionTree) : Prop :=
  ∀ o : Fin inst.numObjects, t.eval inst o = o.1

/-- External path length `EPL(t) = ∑ o : Fin inst.numObjects, t.depthOn inst o`. -/
def HRDecisionTree.externalPathLength (inst : DecisionTreeInst) (t : HRDecisionTree) : ℕ :=
  ∑ o : Fin inst.numObjects, t.depthOn inst o

/-- Subset-restricted external path length `∑ o ∈ S, t.depthOn inst o`. -/
def HRDecisionTree.eplOn (inst : DecisionTreeInst) (S : Finset (Fin inst.numObjects))
    (t : HRDecisionTree) : ℕ :=
  ∑ o ∈ S, t.depthOn inst o

/-- **Optimal Binary Decision Tree Feasibility (`DecisionTreeFeasible`):**
there exists a well-formed decision tree identifying all objects of `inst` with external path
length at most `inst.bound`. -/
def DecisionTreeFeasible (inst : DecisionTreeInst) : Prop :=
  ∃ t : HRDecisionTree,
    t.wellFormed inst ∧ t.identifies inst ∧ t.externalPathLength inst ≤ inst.bound

/-- Computable polynomial-time `NP` certificate verifier for `DecisionTreeFeasible`. -/
def checkHRDecisionTree (inst : DecisionTreeInst) (t : HRDecisionTree) : Bool :=
  t.wellFormedBool inst &&
    (List.finRange inst.numObjects).all (fun o => decide (t.eval inst o = o.1)) &&
    decide (t.externalPathLength inst ≤ inst.bound)

/-- **Membership in `NP` (`checkHRDecisionTree_eq_true_iff`):**
`checkHRDecisionTree inst t = true` if and only if `t` is a valid decision tree certificate for
`inst` with external path length `≤ inst.bound`. -/
theorem checkHRDecisionTree_eq_true_iff (inst : DecisionTreeInst) (t : HRDecisionTree) :
    checkHRDecisionTree inst t = true ↔
      t.wellFormed inst ∧ t.identifies inst ∧ t.externalPathLength inst ≤ inst.bound := by
  unfold checkHRDecisionTree HRDecisionTree.identifies
  simp only [Bool.and_eq_true, HRDecisionTree.wellFormedBool_eq_true_iff, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq, and_assoc]

/-- Exact branching decomposition of `eplOn` at an internal node `.branch j l r` (`hj : j < numTests`):
`eplOn S (.branch j l r) = S.card + eplOn (S.filter T_j) l + eplOn (S.filter ¬T_j) r`. -/
theorem HRDecisionTree.eplOn_branch (inst : DecisionTreeInst)
    (S : Finset (Fin inst.numObjects)) {j : ℕ} (hj : j < inst.numTests)
    (l r : HRDecisionTree) :
    HRDecisionTree.eplOn inst S (.branch j l r) =
      S.card +
        HRDecisionTree.eplOn inst (S.filter fun o => inst.matrix o ⟨j, hj⟩ = true) l +
        HRDecisionTree.eplOn inst (S.filter fun o => inst.matrix o ⟨j, hj⟩ = false) r := by
  unfold HRDecisionTree.eplOn
  have h1 : ∑ o ∈ S, HRDecisionTree.depthOn inst o (.branch j l r) =
      ∑ o ∈ S, (1 + if inst.matrix o ⟨j, hj⟩ = true then l.depthOn inst o else r.depthOn inst o) := by
    refine Finset.sum_congr rfl fun o _ => ?_
    simp [HRDecisionTree.depthOn, hj]
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hsplit : ∑ o ∈ S,
      (if inst.matrix o ⟨j, hj⟩ = true then l.depthOn inst o else r.depthOn inst o) =
      (∑ o ∈ S.filter (fun o => inst.matrix o ⟨j, hj⟩ = true), l.depthOn inst o) +
      (∑ o ∈ S.filter (fun o => inst.matrix o ⟨j, hj⟩ = false), r.depthOn inst o) := by
    rw [Finset.sum_ite]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext o
    simp [Finset.mem_filter]
  rw [hsplit, add_assoc]

/-- Closed-form minimum external path length `minEPL3 n` achievable on `n` objects when every binary
test is `true` on at most `3` objects (`minEPL3 (3q) = (3q² + 13q - 6) / 2` for `q ≥ 1`). -/
def minEPL3 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 5
  | n =>
      let q := n / 3
      match n % 3 with
      | 0 => (3 * q * q + 13 * q - 6) / 2
      | 1 => (3 * q * q + 15 * q - 2) / 2
      | _ => (3 * q * q + 17 * q + 4) / 2

/-- Small values of `minEPL3` (`n = 0..8`). -/
theorem minEPL3_small :
    minEPL3 0 = 0 ∧ minEPL3 1 = 0 ∧ minEPL3 2 = 2 ∧ minEPL3 3 = 5 ∧
    minEPL3 4 = 8 ∧ minEPL3 5 = 12 ∧ minEPL3 6 = 16 ∧ minEPL3 7 = 20 ∧ minEPL3 8 = 25 := by
  decide

/-- Parity identity `2 * minEPL3 n` for all `n ≥ 4` (written without `Nat` subtraction),
eliminating integer division in arithmetic recurrences. -/
theorem two_mul_minEPL3_of_ge_four {n : ℕ} (hn : 4 ≤ n) :
    (n % 3 = 0 → 2 * minEPL3 n + 6 = 3 * (n / 3) * (n / 3) + 13 * (n / 3)) ∧
    (n % 3 = 1 → 2 * minEPL3 n + 2 = 3 * (n / 3) * (n / 3) + 15 * (n / 3)) ∧
    (n % 3 = 2 → 2 * minEPL3 n = 3 * (n / 3) * (n / 3) + 17 * (n / 3) + 4) := by
  have hunfold : minEPL3 n =
      match n % 3 with
      | 0 => (3 * (n / 3) * (n / 3) + 13 * (n / 3) - 6) / 2
      | 1 => (3 * (n / 3) * (n / 3) + 15 * (n / 3) - 2) / 2
      | _ => (3 * (n / 3) * (n / 3) + 17 * (n / 3) + 4) / 2 := by
    match n, hn with
    | n + 4, _ => rfl
  have hdiv_even_sub : ∀ (q a b c : ℕ), (a + b) % 2 = 0 → c % 2 = 0 → c ≤ a * q * q + b * q →
      2 * ((a * q * q + b * q - c) / 2) + c = a * q * q + b * q := fun q a b c hab hc hge => by
    have hev : (a * q * q + b * q - c) % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
      · obtain ⟨k, hk⟩ : ∃ k, q = 2 * k := ⟨q / 2, by omega⟩
        rw [hk]
        have h1 : a * (2 * k) * (2 * k) + b * (2 * k) = 2 * (2 * a * k * k + b * k) := by ring
        omega
      · obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
        rw [hk]
        have h1 : a * (2 * k + 1) * (2 * k + 1) + b * (2 * k + 1) =
            2 * (2 * a * k * k + 2 * a * k + b * k) + (a + b) := by ring
        omega
    omega
  have hdiv_even_add : ∀ (q a b c : ℕ), (a + b) % 2 = 0 → c % 2 = 0 →
      2 * ((a * q * q + b * q + c) / 2) = a * q * q + b * q + c := fun q a b c hab hc => by
    have hev : (a * q * q + b * q + c) % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
      · obtain ⟨k, hk⟩ : ∃ k, q = 2 * k := ⟨q / 2, by omega⟩
        rw [hk]
        have h1 : a * (2 * k) * (2 * k) + b * (2 * k) = 2 * (2 * a * k * k + b * k) := by ring
        omega
      · obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
        rw [hk]
        have h1 : a * (2 * k + 1) * (2 * k + 1) + b * (2 * k + 1) =
            2 * (2 * a * k * k + 2 * a * k + b * k) + (a + b) := by ring
        omega
    omega
  refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
  · have hq2 : 2 ≤ n / 3 := by omega
    rw [hunfold, hr]
    exact hdiv_even_sub (n / 3) 3 13 6 rfl rfl (by nlinarith)
  · have hq1 : 1 ≤ n / 3 := by omega
    rw [hunfold, hr]
    exact hdiv_even_sub (n / 3) 3 15 2 rfl rfl (by nlinarith)
  · rw [hunfold, hr]
    exact hdiv_even_add (n / 3) 3 17 4 rfl rfl

/-- Exact Bellman optimality and strict `k = 3` uniqueness for `minEPL3`:
1. For ALL `n ≥ 4` and `k ∈ {1, 2, 3}`, `minEPL3 n ≤ n + minEPL3 k + minEPL3 (n - k)`;
2. For ALL `n ≥ 6`, `n + minEPL3 3 + minEPL3 (n - 3) = minEPL3 n`;
3. For ALL `n ≥ 7`, `k = 1` and `k = 2` are **strictly** suboptimal
   (`minEPL3 n < n + minEPL3 1 + minEPL3 (n - 1)` and `minEPL3 n < n + minEPL3 2 + minEPL3 (n - 2)`). -/
theorem minEPL3_recurrence_properties :
    (∀ n, 4 ≤ n → minEPL3 n ≤ n + minEPL3 1 + minEPL3 (n - 1)) ∧
    (∀ n, 4 ≤ n → minEPL3 n ≤ n + minEPL3 2 + minEPL3 (n - 2)) ∧
    (∀ n, 4 ≤ n → minEPL3 n ≤ n + minEPL3 3 + minEPL3 (n - 3)) ∧
    (∀ n, 6 ≤ n → n + minEPL3 3 + minEPL3 (n - 3) = minEPL3 n) ∧
    (∀ n, 7 ≤ n → minEPL3 n < n + minEPL3 1 + minEPL3 (n - 1)) ∧
    (∀ n, 7 ≤ n → minEPL3 n < n + minEPL3 2 + minEPL3 (n - 2)) := by
  have hge7 : ∀ n, 7 ≤ n →
      n + minEPL3 3 + minEPL3 (n - 3) = minEPL3 n ∧
      minEPL3 n < n + minEPL3 1 + minEPL3 (n - 1) ∧
      minEPL3 n < n + minEPL3 2 + minEPL3 (n - 2) := by
    intro n hn
    have h0 := two_mul_minEPL3_of_ge_four (by omega : 4 ≤ n)
    have h1 := two_mul_minEPL3_of_ge_four (by omega : 4 ≤ n - 1)
    have h2 := two_mul_minEPL3_of_ge_four (by omega : 4 ≤ n - 2)
    have h3 := two_mul_minEPL3_of_ge_four (by omega : 4 ≤ n - 3)
    have hm1 : minEPL3 1 = 0 := rfl
    have hm2 : minEPL3 2 = 2 := rfl
    have hm3 : minEPL3 3 = 5 := rfl
    rw [hm1, hm2, hm3]
    set q := n / 3
    have hr_cases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr_cases with hr0 | hr1 | hr2
    · obtain ⟨p, hp_eq, hp2⟩ : ∃ p, q = p + 1 ∧ 2 ≤ p := ⟨q - 1, by omega, by omega⟩
      have hfn := h0.1 hr0
      have hfn3 := h3.1 (by omega : (n - 3) % 3 = 0)
      have hfn2 := h2.2.1 (by omega : (n - 2) % 3 = 1)
      have hfn1 := h1.2.2 (by omega : (n - 1) % 3 = 2)
      have hd3 : (n - 3) / 3 = p := by omega
      have hd2 : (n - 2) / 3 = p := by omega
      have hd1 : (n - 1) / 3 = p := by omega
      rw [hp_eq] at hfn; rw [hd3] at hfn3; rw [hd2] at hfn2; rw [hd1] at hfn1
      have hnq : n = 3 * (p + 1) := by omega
      have hid3 : 3 * (p + 1) * (p + 1) + 13 * (p + 1) =
          2 * (3 * (p + 1) + 5) + (3 * p * p + 13 * p) := by ring
      have hid1 : 2 * (3 * (p + 1)) + (3 * p * p + 17 * p + 4) + 6 =
          (3 * (p + 1) * (p + 1) + 13 * (p + 1)) + (4 * p) := by ring
      have hid2 : 2 * (3 * (p + 1) + 2) + (3 * p * p + 15 * p) + 6 =
          (3 * (p + 1) * (p + 1) + 13 * (p + 1)) + 2 * p := by ring
      refine ⟨by omega, by omega, by omega⟩
    · obtain ⟨p, hp_eq, hp1⟩ : ∃ p, q = p + 1 ∧ 1 ≤ p := ⟨q - 1, by omega, by omega⟩
      have hfn := h0.2.1 hr1
      have hfn3 := h3.2.1 (by omega : (n - 3) % 3 = 1)
      have hfn2 := h2.2.2 (by omega : (n - 2) % 3 = 2)
      have hfn1 := h1.1 (by omega : (n - 1) % 3 = 0)
      have hd3 : (n - 3) / 3 = p := by omega
      have hd2 : (n - 2) / 3 = p := by omega
      have hd1 : (n - 1) / 3 = p + 1 := by omega
      rw [hp_eq] at hfn; rw [hd3] at hfn3; rw [hd2] at hfn2; rw [hd1] at hfn1
      have hnq : n = 3 * (p + 1) + 1 := by omega
      have hid3 : 3 * (p + 1) * (p + 1) + 15 * (p + 1) =
          2 * (3 * (p + 1) + 1 + 5) + (3 * p * p + 15 * p) := by ring
      have hid1 : 2 * (3 * (p + 1) + 1) + (3 * (p + 1) * (p + 1) + 13 * (p + 1)) =
          (3 * (p + 1) * (p + 1) + 15 * (p + 1)) + (4 * p + 6) := by ring
      have hid2 : 2 * (3 * (p + 1) + 1 + 2) + (3 * p * p + 17 * p + 4) + 2 =
          (3 * (p + 1) * (p + 1) + 15 * (p + 1)) + (2 * p) := by ring
      refine ⟨by omega, by omega, by omega⟩
    · obtain ⟨p, hp_eq, hp1⟩ : ∃ p, q = p + 1 ∧ 1 ≤ p := ⟨q - 1, by omega, by omega⟩
      have hfn := h0.2.2 hr2
      have hfn3 := h3.2.2 (by omega : (n - 3) % 3 = 2)
      have hfn2 := h2.1 (by omega : (n - 2) % 3 = 0)
      have hfn1 := h1.2.1 (by omega : (n - 1) % 3 = 1)
      have hd3 : (n - 3) / 3 = p := by omega
      have hd2 : (n - 2) / 3 = p + 1 := by omega
      have hd1 : (n - 1) / 3 = p + 1 := by omega
      rw [hp_eq] at hfn; rw [hd3] at hfn3; rw [hd2] at hfn2; rw [hd1] at hfn1
      have hnq : n = 3 * (p + 1) + 2 := by omega
      have hid3 : 3 * (p + 1) * (p + 1) + 17 * (p + 1) + 4 =
          2 * (3 * (p + 1) + 2 + 5) + (3 * p * p + 17 * p + 4) := by ring
      have hid1 : 2 * (3 * (p + 1) + 2) + (3 * (p + 1) * (p + 1) + 15 * (p + 1)) =
          (3 * (p + 1) * (p + 1) + 17 * (p + 1) + 4) + (4 * p + 4) := by ring
      have hid2 : 2 * (3 * (p + 1) + 2 + 2) + (3 * (p + 1) * (p + 1) + 13 * (p + 1)) =
          (3 * (p + 1) * (p + 1) + 17 * (p + 1) + 4) + (2 * p + 6) := by ring
      refine ⟨by omega, by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, fun n hn => (hge7 n hn).2.1, fun n hn => (hge7 n hn).2.2⟩
  · intro n hn
    by_cases h7 : 7 ≤ n
    · exact Nat.le_of_lt (hge7 n h7).2.1
    · interval_cases n <;> decide
  · intro n hn
    by_cases h7 : 7 ≤ n
    · exact Nat.le_of_lt (hge7 n h7).2.2
    · interval_cases n <;> decide
  · intro n hn
    by_cases h7 : 7 ≤ n
    · exact Nat.le_of_eq (hge7 n h7).1.symm
    · interval_cases n <;> decide
  · intro n hn
    by_cases h7 : 7 ≤ n
    · exact (hge7 n h7).1
    · have : n = 6 := by omega
      subst this; decide

/-- **Universal External-Path-Length Lower Bound (`eplOn_ge_minEPL3`):**
Whenever every binary test of `inst` is `true` on at most `3` objects, every well-formed decision
tree `t` identifying all objects in `S` has `minEPL3 S.card ≤ t.eplOn inst S`. -/
theorem eplOn_ge_minEPL3 (inst : DecisionTreeInst)
    (hle3 : ∀ j : Fin inst.numTests, (Finset.univ.filter fun o => inst.matrix o j = true).card ≤ 3) :
    ∀ (t : HRDecisionTree) (S : Finset (Fin inst.numObjects)),
      t.wellFormed inst → (∀ o ∈ S, t.eval inst o = o.1) →
        minEPL3 S.card ≤ t.eplOn inst S
  | .leaf v, S, _, hid => by
      by_cases hle1 : S.card ≤ 1
      · have h0 : minEPL3 S.card = 0 := by interval_cases S.card <;> decide
        omega
      · have hgt1 : 1 < S.card := by omega
        obtain ⟨o₁, ho₁, o₂, ho₂, hne⟩ := Finset.one_lt_card.mp hgt1
        have h1 : v = o₁.1 := hid o₁ ho₁
        have h2 : v = o₂.1 := hid o₂ ho₂
        exact absurd (Fin.ext (by omega)) hne
  | .branch j l r, S, ⟨hj, hwl, hwr⟩, hid => by
      rw [HRDecisionTree.eplOn_branch inst S hj l r]
      set S₁ := S.filter (fun o => inst.matrix o ⟨j, hj⟩ = true)
      set S₂ := S.filter (fun o => inst.matrix o ⟨j, hj⟩ = false)
      have hcard_sum : S₁.card + S₂.card = S.card := by
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun o h1 h2 => by
          have ht := (Finset.mem_filter.mp h1).2
          have hf := (Finset.mem_filter.mp h2).2
          rw [ht] at hf; cases hf
        have hun : S₁ ∪ S₂ = S := by
          ext o; simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
          cases inst.matrix o ⟨j, hj⟩ <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hun]
      have hS₁_le3 : S₁.card ≤ 3 :=
        le_trans (Finset.card_le_card fun o ho =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ o, (Finset.mem_filter.mp ho).2⟩) (hle3 ⟨j, hj⟩)
      have hid_l : ∀ o ∈ S₁, l.eval inst o = o.1 := fun o ho => by
        have hm : inst.matrix o ⟨j, hj⟩ = true := (Finset.mem_filter.mp ho).2
        have h := hid o (Finset.mem_filter.mp ho).1
        simpa [HRDecisionTree.eval, hj, hm] using h
      have hid_r : ∀ o ∈ S₂, r.eval inst o = o.1 := fun o ho => by
        have hm : inst.matrix o ⟨j, hj⟩ = false := (Finset.mem_filter.mp ho).2
        have h := hid o (Finset.mem_filter.mp ho).1
        simpa [HRDecisionTree.eval, hj, hm] using h
      have ihl := eplOn_ge_minEPL3 inst hle3 l S₁ hwl hid_l
      have ihr := eplOn_ge_minEPL3 inst hle3 r S₂ hwr hid_r
      have hrec := minEPL3_recurrence_properties
      by_cases hle3S : S.card ≤ 3
      · interval_cases hSc : S.card
        · simp [minEPL3]
        · simp [minEPL3]
        · simp [minEPL3]; omega
        · have hS1c : S₁.card = 0 ∨ S₁.card = 1 ∨ S₁.card = 2 ∨ S₁.card = 3 := by omega
          rcases hS1c with h0 | h1 | h2 | h3
          · have hS2 : S₂.card = 3 := by omega
            rw [hS2] at ihr; simp [minEPL3] at ihr ⊢; omega
          · have hS2 : S₂.card = 2 := by omega
            rw [hS2] at ihr; simp [minEPL3] at ihr ⊢; omega
          · rw [h2] at ihl; simp [minEPL3] at ihl ⊢; omega
          · rw [h3] at ihl; simp [minEPL3] at ihl ⊢; omega
      · have hS4 : 4 ≤ S.card := by omega
        have hS1c : S₁.card = 0 ∨ S₁.card = 1 ∨ S₁.card = 2 ∨ S₁.card = 3 := by omega
        rcases hS1c with h0 | h1 | h2 | h3
        · have hS2 : S₂.card = S.card := by omega
          rw [hS2] at ihr; omega
        · have hS2 : S₂.card = S.card - 1 := by omega
          rw [h1] at ihl; rw [hS2] at ihr
          have hstep := hrec.1 S.card hS4
          omega
        · have hS2 : S₂.card = S.card - 2 := by omega
          rw [h2] at ihl; rw [hS2] at ihr
          have hstep := hrec.2.1 S.card hS4
          omega
        · have hS2 : S₂.card = S.card - 3 := by omega
          rw [h3] at ihl; rw [hS2] at ihr
          have hstep := hrec.2.2.1 S.card hS4
          omega

/-- **Exact Size-`3` Test Extraction along the Right Spine (`extract_disjoint_three_tests`):**
When every test has at most `3` true objects, any well-formed identifying tree on a subset `S` of
cardinality `6 + 3 * r` achieving `eplOn inst S t ≤ minEPL3 S.card` necessarily peels off `r`
pairwise-disjoint size-`3` tests wholly contained in `S`. -/
theorem extract_disjoint_three_tests (inst : DecisionTreeInst)
    (hle3 : ∀ j : Fin inst.numTests, (Finset.univ.filter fun o => inst.matrix o j = true).card ≤ 3) :
    ∀ (r : ℕ) (S : Finset (Fin inst.numObjects)) (t : HRDecisionTree),
      S.card = 6 + 3 * r → t.wellFormed inst → (∀ o ∈ S, t.eval inst o = o.1) →
      t.eplOn inst S ≤ minEPL3 S.card →
      ∃ chosen : Finset (Fin inst.numTests),
        chosen.card = r ∧
        (∀ j ∈ chosen, (Finset.univ.filter fun o => inst.matrix o j = true) ⊆ S ∧
          (Finset.univ.filter fun o => inst.matrix o j = true).card = 3) ∧
        (∀ j₁ ∈ chosen, ∀ j₂ ∈ chosen, j₁ ≠ j₂ →
          Disjoint (Finset.univ.filter fun o => inst.matrix o j₁ = true)
            (Finset.univ.filter fun o => inst.matrix o j₂ = true)) := by
  intro r
  induction r with
  | zero =>
      intro S t _ _ _ _
      exact ⟨∅, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ r ih =>
      intro S t hcard hwf hid hepl
      have hS7 : 7 ≤ S.card := by omega
      cases t with
      | leaf v =>
          obtain ⟨o₁, ho₁, o₂, ho₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
          have h1 : v = o₁.1 := hid o₁ ho₁
          have h2 : v = o₂.1 := hid o₂ ho₂
          exact absurd (Fin.ext (by omega)) hne
      | branch j l rTree =>
          rcases hwf with ⟨hj, hwl, hwr⟩
          rw [HRDecisionTree.eplOn_branch inst S hj l rTree] at hepl
          set jFin : Fin inst.numTests := ⟨j, hj⟩
          set T := Finset.univ.filter (fun o => inst.matrix o jFin = true)
          set S₁ := S.filter (fun o => inst.matrix o jFin = true)
          set S₂ := S.filter (fun o => inst.matrix o jFin = false)
          have hcard_sum : S₁.card + S₂.card = S.card := by
            have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun o h1 h2 => by
              have ht := (Finset.mem_filter.mp h1).2
              have hf := (Finset.mem_filter.mp h2).2
              rw [ht] at hf; cases hf
            have hun : S₁ ∪ S₂ = S := by
              ext o; simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
              cases inst.matrix o jFin <;> simp
            rw [← Finset.card_union_of_disjoint hdisj, hun]
          have hS₁_sub_T : S₁ ⊆ T := fun o ho =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ o, (Finset.mem_filter.mp ho).2⟩
          have hS₁_le3 : S₁.card ≤ 3 := le_trans (Finset.card_le_card hS₁_sub_T) (hle3 jFin)
          have hid_l : ∀ o ∈ S₁, l.eval inst o = o.1 := fun o ho => by
            have hm : inst.matrix o jFin = true := (Finset.mem_filter.mp ho).2
            have h := hid o (Finset.mem_filter.mp ho).1
            simpa [HRDecisionTree.eval, hj, hm, jFin] using h
          have hid_r : ∀ o ∈ S₂, rTree.eval inst o = o.1 := fun o ho => by
            have hm : inst.matrix o jFin = false := (Finset.mem_filter.mp ho).2
            have h := hid o (Finset.mem_filter.mp ho).1
            simpa [HRDecisionTree.eval, hj, hm, jFin] using h
          have ihl := eplOn_ge_minEPL3 inst hle3 l S₁ hwl hid_l
          have ihr := eplOn_ge_minEPL3 inst hle3 rTree S₂ hwr hid_r
          have hrec := minEPL3_recurrence_properties
          have hS₁_eq3 : S₁.card = 3 := by
            have hcases : S₁.card = 0 ∨ S₁.card = 1 ∨ S₁.card = 2 ∨ S₁.card = 3 := by omega
            rcases hcases with h0 | h1 | h2 | h3
            · have hS2 : S₂.card = S.card := by omega
              rw [hS2] at ihr; omega
            · have hS2 : S₂.card = S.card - 1 := by omega
              rw [h1] at ihl; rw [hS2] at ihr
              have hlt := hrec.2.2.2.2.1 S.card hS7
              omega
            · have hS2 : S₂.card = S.card - 2 := by omega
              rw [h2] at ihl; rw [hS2] at ihr
              have hlt := hrec.2.2.2.2.2 S.card hS7
              omega
            · exact h3
          have hT_le3 : T.card ≤ 3 := hle3 jFin
          have hT_eq_S₁ : T = S₁ :=
            (Finset.eq_of_subset_of_card_le hS₁_sub_T (by omega)).symm
          have hT_sub_S : T ⊆ S := by
            rw [hT_eq_S₁]; exact Finset.filter_subset _ S
          have hT_card : T.card = 3 := by rw [hT_eq_S₁]; exact hS₁_eq3
          have hS₂_card : S₂.card = 6 + 3 * r := by omega
          have heq_step : S.card + minEPL3 3 + minEPL3 (S.card - 3) = minEPL3 S.card :=
            hrec.2.2.2.1 S.card (by omega)
          have hS₂_sub3 : S₂.card = S.card - 3 := by omega
          rw [hS₁_eq3] at ihl
          rw [hS₂_sub3] at ihr
          have hepl_r : rTree.eplOn inst S₂ ≤ minEPL3 S₂.card := by
            rw [hS₂_sub3]; omega
          obtain ⟨chosen', hcard', hsub', hdisj'⟩ := ih S₂ rTree hS₂_card hwr hid_r hepl_r
          have hT_disj_S₂ : Disjoint T S₂ := by
            refine Finset.disjoint_left.mpr fun o hoT hoS₂ => ?_
            have h1 : inst.matrix o jFin = true := (Finset.mem_filter.mp hoT).2
            have h2 : inst.matrix o jFin = false := (Finset.mem_filter.mp hoS₂).2
            rw [h1] at h2; cases h2
          have hj_not_mem : jFin ∉ chosen' := by
            intro hmem
            have hsubT := (hsub' jFin hmem).1
            have hcardT := (hsub' jFin hmem).2
            obtain ⟨o, ho⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
            exact Finset.disjoint_left.mp hT_disj_S₂ ho (hsubT ho)
          refine ⟨insert jFin chosen', by rw [Finset.card_insert_of_notMem hj_not_mem, hcard'], ?_, ?_⟩
          · intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact ⟨hT_sub_S, hT_card⟩
            · exact ⟨Finset.Subset.trans (hsub' u hu').1 (Finset.filter_subset _ S), (hsub' u hu').2⟩
          · intro u₁ hu₁ u₂ hu₂ hne
            rcases Finset.mem_insert.mp hu₁ with rfl | hu₁'
            · rcases Finset.mem_insert.mp hu₂ with rfl | hu₂'
              · exact absurd rfl hne
              · exact Finset.disjoint_of_subset_right (hsub' u₂ hu₂').1 hT_disj_S₂
            · rcases Finset.mem_insert.mp hu₂ with rfl | hu₂'
              · exact (Finset.disjoint_of_subset_right (hsub' u₁ hu₁').1 hT_disj_S₂).symm
              · exact hdisj' u₁ hu₁' u₂ hu₂' hne

/-- Encode `(copy, coord, elem) : Fin 3 × Fin 3 × Fin m` into `Fin (9 * m)`. -/
def hr3CopyObj {m : ℕ} (c : Fin 3) (k : Fin 3) (e : Fin m) : Fin (9 * m) :=
  ⟨(3 * c.1 + k.1) * m + e.1, by
    have hc : c.1 ≤ 2 := by omega
    have hk : k.1 ≤ 2 := by omega
    have h9 : 3 * c.1 + k.1 ≤ 8 := by omega
    have hmul : (3 * c.1 + k.1) * m ≤ 8 * m := Nat.mul_le_mul_right m h9
    omega⟩

/-- Injectivity of `hr3CopyObj` when `0 < m`. -/
theorem hr3CopyObj_inj {m : ℕ} {c₁ c₂ k₁ k₂ : Fin 3} {e₁ e₂ : Fin m}
    (h : hr3CopyObj c₁ k₁ e₁ = hr3CopyObj c₂ k₂ e₂) :
    c₁ = c₂ ∧ k₁ = k₂ ∧ e₁ = e₂ := by
  have hval : (3 * c₁.1 + k₁.1) * m + e₁.1 = (3 * c₂.1 + k₂.1) * m + e₂.1 :=
    congrArg Fin.val h
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) e₁.2
  have hmod := congrArg (· % m) hval
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt e₁.2, Nat.mod_eq_of_lt e₂.2] at hmod
  have hdiv : ∀ a b : ℕ, b < m → (a * m + b) / m = a := fun a b hb => by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, add_zero]
  have hq : 3 * c₁.1 + k₁.1 = 3 * c₂.1 + k₂.1 := by
    have := congrArg (· / m) hval
    rw [hdiv _ _ e₁.2, hdiv _ _ e₂.2] at this
    exact this
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext hmod⟩

/-- Positive-`m` Hyafil–Rivest `3`-copy `DecisionTreeInst` with definitionally exact dimensions
`numObjects = 9 * inst.m` and `numTests = 3 * inst.triples.length + 9 * inst.m` (avoiding
dependent `Fin.cast` conversions inside proofs). -/
abbrev reduce3DMToDecisionTreePos (inst : ThreeDMInst) : DecisionTreeInst where
  numObjects := 9 * inst.m
  numTests := 3 * inst.triples.length + 9 * inst.m
  matrix := fun o j =>
    if hlt : j.1 < 3 * inst.triples.length then
      if hT : 0 < inst.triples.length then
        let c : Fin 3 := ⟨j.1 / inst.triples.length, Nat.div_lt_of_lt_mul (by omega)⟩
        let idx : Fin inst.triples.length := ⟨j.1 % inst.triples.length, Nat.mod_lt _ hT⟩
        let t := inst.triples[idx.1]
        decide (o = hr3CopyObj c 0 t.1 ∨ o = hr3CopyObj c 1 t.2.1 ∨ o = hr3CopyObj c 2 t.2.2)
      else false
    else
      decide (o.1 = j.1 - 3 * inst.triples.length)
  bound := minEPL3 (9 * inst.m)

/-- Trivial 1-object, 0-test YES instance used when `inst.m = 0`. -/
abbrev trivialOneObjDT : DecisionTreeInst where
  numObjects := 1
  numTests := 0
  matrix := fun _ j => Fin.elim0 j
  bound := 0

/-- **Hyafil–Rivest (1976) `3`-Copy `3DM ≤_p DecisionTree` Reduction (`reduce3DMToDecisionTree`):**
Given `inst : ThreeDMInst`:
- For `m = 0`: `trivialOneObjDT` (matching vacuous `ThreeDMYes`);
- For `m ≥ 1`: `reduce3DMToDecisionTreePos inst` (`9 * m` objects, `3 * T + 9 * m` tests,
  budget `minEPL3 (9 * m) = (27 * m² + 39 * m - 6) / 2`). -/
def reduce3DMToDecisionTree (inst : ThreeDMInst) : DecisionTreeInst :=
  if inst.m = 0 then trivialOneObjDT else reduce3DMToDecisionTreePos inst

/-- Every test in `reduce3DMToDecisionTreePos inst` is `true` on at most `3` objects; singleton
tests (`j ≥ 3 * T`) are `true` on at most `1` object, and triple tests (`j < 3 * T`) are `true` on
at most `3` objects belonging to a single copy `c : Fin 3`. -/
theorem reduce3DMToDecisionTreePos_test_card (inst : ThreeDMInst) :
    ∀ j : Fin (reduce3DMToDecisionTreePos inst).numTests,
      (Finset.univ.filter fun o => (reduce3DMToDecisionTreePos inst).matrix o j = true).card ≤ 3 ∧
      ((Finset.univ.filter fun o => (reduce3DMToDecisionTreePos inst).matrix o j = true).card = 3 →
        j.1 < 3 * inst.triples.length ∧ 0 < inst.triples.length) := by
  intro j
  by_cases hlt : j.1 < 3 * inst.triples.length
  · by_cases hT : 0 < inst.triples.length
    · let c : Fin 3 := ⟨j.1 / inst.triples.length, Nat.div_lt_of_lt_mul (by omega)⟩
      let idx : Fin inst.triples.length := ⟨j.1 % inst.triples.length, Nat.mod_lt _ hT⟩
      let t := inst.triples[idx.1]
      let o0 : Fin (9 * inst.m) := hr3CopyObj c 0 t.1
      let o1 : Fin (9 * inst.m) := hr3CopyObj c 1 t.2.1
      let o2 : Fin (9 * inst.m) := hr3CopyObj c 2 t.2.2
      have hset : (Finset.univ.filter fun o => (reduce3DMToDecisionTreePos inst).matrix o j = true) ⊆
          ({o0, o1, o2} : Finset (Fin (9 * inst.m))) := by
        intro o ho
        have hmat : (reduce3DMToDecisionTreePos inst).matrix o j = true := (Finset.mem_filter.mp ho).2
        simp only [hlt, ↓reduceDIte, hT, decide_eq_true_eq] at hmat
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hmat
      have hle : (Finset.univ.filter fun o => (reduce3DMToDecisionTreePos inst).matrix o j = true).card ≤ 3 :=
        le_trans (Finset.card_le_card hset) (by
          calc ({o0, o1, o2} : Finset _).card ≤ ({o1, o2} : Finset _).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({o2} : Finset _).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp)
      exact ⟨hle, fun _ => ⟨hlt, hT⟩⟩
    · have h0 : inst.triples.length = 0 := by omega
      omega
  · have hcard_le1 :
        (Finset.univ.filter fun o => (reduce3DMToDecisionTreePos inst).matrix o j = true).card ≤ 1 := by
      have hj_sub : j.1 - 3 * inst.triples.length < 9 * inst.m := by
        have := j.2; dsimp [reduce3DMToDecisionTreePos] at this; omega
      let oStar : Fin (9 * inst.m) := ⟨j.1 - 3 * inst.triples.length, hj_sub⟩
      have hsub : (Finset.univ.filter fun o => (reduce3DMToDecisionTreePos inst).matrix o j = true) ⊆
          ({oStar} : Finset (Fin (9 * inst.m))) := by
        intro o ho
        have hmat : (reduce3DMToDecisionTreePos inst).matrix o j = true := (Finset.mem_filter.mp ho).2
        simp only [hlt, ↓reduceDIte, decide_eq_true_eq] at hmat
        exact Finset.mem_singleton.mpr (Fin.ext hmat)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    exact ⟨by omega, fun h3 => by omega⟩

/-- Helper: build a 2-test singleton-peeling tree identifying any `3` distinct objects `{a, b, c}`
using singleton tests `j_a, j_b` with exact external path length `5` (`1 + 2 + 2 = 5`). -/
def tripleLeafTree (a b c ja jb : ℕ) : HRDecisionTree :=
  .branch ja (.leaf a) (.branch jb (.leaf b) (.leaf c))

/-- **Hyafil–Rivest (1976) Exact `3DM ≤_p DecisionTree` Equivalence
(`reduce3DMToDecisionTree_iff`):**
For EVERY `ThreeDMInst inst`, `ThreeDMYes inst ↔ DecisionTreeFeasible (reduce3DMToDecisionTree inst)`. -/
theorem reduce3DMToDecisionTree_iff (inst : ThreeDMInst) :
    ThreeDMYes inst ↔ DecisionTreeFeasible (reduce3DMToDecisionTree inst) := by
  by_cases hm : inst.m = 0
  · simp only [reduce3DMToDecisionTree, hm, ↓reduceIte]
    constructor
    · intro _
      refine ⟨.leaf 0, ?_, ?_, ?_⟩
      · simp [HRDecisionTree.wellFormed]
      · intro o
        simp [HRDecisionTree.eval]
      · simp [trivialOneObjDT, HRDecisionTree.externalPathLength, HRDecisionTree.depthOn]
    · intro _
      exact ⟨fun w => Fin.elim0 (hm ▸ w), fun w => Fin.elim0 (hm ▸ w),
        ⟨fun w₁ => Fin.elim0 (hm ▸ w₁), fun w => Fin.elim0 (hm ▸ w)⟩,
        ⟨fun w₁ => Fin.elim0 (hm ▸ w₁), fun w => Fin.elim0 (hm ▸ w)⟩,
        fun w => Fin.elim0 (hm ▸ w)⟩
  · simp only [reduce3DMToDecisionTree, hm, ↓reduceIte]
    have hm_pos : 0 < inst.m := Nat.pos_of_ne_zero hm
    let D := reduce3DMToDecisionTreePos inst
    constructor
    · -- Completeness (`ThreeDMYes inst → DecisionTreeFeasible D`):
      rintro ⟨f, g, hf, hg, hmem⟩
      have hidx : ∀ w : Fin inst.m,
          ∃ idx : Fin inst.triples.length, inst.triples[idx.1] = (w, f w, g w) := fun w => by
        rcases List.getElem_of_mem (hmem w) with ⟨k, hk, heq⟩
        exact ⟨⟨k, hk⟩, heq⟩
      choose idxOf hidxOf using hidx
      have hT_pos : 0 < inst.triples.length :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (idxOf ⟨0, hm_pos⟩).2
      let copyOf (p : Fin (3 * inst.m)) : Fin 3 :=
        ⟨p.1 / inst.m, Nat.div_lt_of_lt_mul (by omega)⟩
      let wOf (p : Fin (3 * inst.m)) : Fin inst.m :=
        ⟨p.1 % inst.m, Nat.mod_lt _ hm_pos⟩
      let testOf (p : Fin (3 * inst.m)) : Fin D.numTests :=
        ⟨(copyOf p).1 * inst.triples.length + (idxOf (wOf p)).1, by
          have hc : (copyOf p).1 ≤ 2 := by omega
          have hi : (idxOf (wOf p)).1 < inst.triples.length := (idxOf (wOf p)).2
          have h1 : (copyOf p).1 * inst.triples.length ≤ 2 * inst.triples.length :=
            Nat.mul_le_mul_right _ hc
          change _ < 3 * inst.triples.length + 9 * inst.m
          omega⟩
      let obj0 (p : Fin (3 * inst.m)) : Fin (9 * inst.m) := hr3CopyObj (copyOf p) 0 (wOf p)
      let obj1 (p : Fin (3 * inst.m)) : Fin (9 * inst.m) := hr3CopyObj (copyOf p) 1 (f (wOf p))
      let obj2 (p : Fin (3 * inst.m)) : Fin (9 * inst.m) := hr3CopyObj (copyOf p) 2 (g (wOf p))
      let tripSet (p : Fin (3 * inst.m)) : Finset (Fin (9 * inst.m)) :=
        {obj0 p, obj1 p, obj2 p}
      have hmat_testOf : ∀ (p : Fin (3 * inst.m)) (o : Fin (9 * inst.m)),
          D.matrix o (testOf p) = true ↔ o ∈ tripSet p := fun p o => by
        have hlt : (testOf p).1 < 3 * inst.triples.length := by
          dsimp only [testOf]
          have hc : (copyOf p).1 ≤ 2 := by omega
          have hi : (idxOf (wOf p)).1 < inst.triples.length := (idxOf (wOf p)).2
          have h1 : (copyOf p).1 * inst.triples.length ≤ 2 * inst.triples.length :=
            Nat.mul_le_mul_right _ hc
          omega
        have hdiv : (testOf p).1 / inst.triples.length = (copyOf p).1 := by
          dsimp only [testOf]
          rw [Nat.mul_comm, Nat.mul_add_div hT_pos, Nat.div_eq_of_lt (idxOf (wOf p)).2, add_zero]
        have hmod : (testOf p).1 % inst.triples.length = (idxOf (wOf p)).1 := by
          dsimp only [testOf]
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (idxOf (wOf p)).2]
        simp only [D, hlt, ↓reduceDIte, hT_pos, decide_eq_true_eq]
        have hc_eq : (⟨(testOf p).1 / inst.triples.length,
            Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 3) = copyOf p := Fin.ext hdiv
        have ht_eq : inst.triples[(testOf p).1 % inst.triples.length]'(Nat.mod_lt _ hT_pos) =
            (wOf p, f (wOf p), g (wOf p)) := by
          simpa [hmod] using hidxOf (wOf p)
        simp only [hc_eq, ht_eq, tripSet, obj0, obj1, obj2, Finset.mem_insert, Finset.mem_singleton]
      have hdisj_trip : ∀ p₁ p₂ : Fin (3 * inst.m), p₁ ≠ p₂ → Disjoint (tripSet p₁) (tripSet p₂) := by
        intro p₁ p₂ hne
        refine Finset.disjoint_left.mpr fun o ho₁ ho₂ => hne ?_
        have hp_eq : ∀ q₁ q₂ : Fin (3 * inst.m),
            copyOf q₁ = copyOf q₂ → wOf q₁ = wOf q₂ → q₁ = q₂ := fun q₁ q₂ hc hw => by
          apply Fin.ext
          have h1 : q₁.1 = (copyOf q₁).1 * inst.m + (wOf q₁).1 := by
            dsimp [copyOf, wOf]; exact (Nat.div_add_mod' q₁.1 inst.m).symm
          have h2 : q₂.1 = (copyOf q₂).1 * inst.m + (wOf q₂).1 := by
            dsimp [copyOf, wOf]; exact (Nat.div_add_mod' q₂.1 inst.m).symm
          rw [h1, h2, hc, hw]
        simp only [tripSet, Finset.mem_insert, Finset.mem_singleton] at ho₁ ho₂
        rcases ho₁ with rfl | rfl | rfl <;> rcases ho₂ with heq | heq | heq
        · have h := hr3CopyObj_inj heq; exact hp_eq p₁ p₂ h.1 h.2.2
        · have h := hr3CopyObj_inj heq; cases h.2.1
        · have h := hr3CopyObj_inj heq; cases h.2.1
        · have h := hr3CopyObj_inj heq; cases h.2.1
        · have h := hr3CopyObj_inj heq; exact hp_eq p₁ p₂ h.1 (hf.1 h.2.2)
        · have h := hr3CopyObj_inj heq; cases h.2.1
        · have h := hr3CopyObj_inj heq; cases h.2.1
        · have h := hr3CopyObj_inj heq; cases h.2.1
        · have h := hr3CopyObj_inj heq; exact hp_eq p₁ p₂ h.1 (hg.1 h.2.2)
      have hcard_trip : ∀ p : Fin (3 * inst.m), (tripSet p).card = 3 := fun p => by
        have h01 : obj0 p ≠ obj1 p := fun h => by have := (hr3CopyObj_inj h).2.1; cases this
        have h02 : obj0 p ≠ obj2 p := fun h => by have := (hr3CopyObj_inj h).2.1; cases this
        have h12 : obj1 p ≠ obj2 p := fun h => by have := (hr3CopyObj_inj h).2.1; cases this
        simp [tripSet, h01, h02, h12]
      have hcover_univ : ∀ o : Fin (9 * inst.m), ∃ p : Fin (3 * inst.m), o ∈ tripSet p := by
        intro o
        let block := o.1 / inst.m
        let elem : Fin inst.m := ⟨o.1 % inst.m, Nat.mod_lt _ hm_pos⟩
        have hb_lt : block < 9 := Nat.div_lt_of_lt_mul (by omega)
        let c : Fin 3 := ⟨block / 3, by omega⟩
        let k : Fin 3 := ⟨block % 3, by omega⟩
        have ho_eq : o = hr3CopyObj c k elem := by
          apply Fin.ext
          dsimp [hr3CopyObj, c, k, block, elem]
          have h1 : 3 * (o.1 / inst.m / 3) + o.1 / inst.m % 3 = o.1 / inst.m := by omega
          rw [h1]; exact (Nat.div_add_mod' o.1 inst.m).symm
        have hpair : ∀ w : Fin inst.m,
            let p : Fin (3 * inst.m) := ⟨c.1 * inst.m + w.1, by
              have : c.1 ≤ 2 := by omega
              have := Nat.mul_le_mul_right inst.m this; omega⟩
            copyOf p = c ∧ wOf p = w := fun w => by
          refine ⟨Fin.ext ?_, Fin.ext ?_⟩
          · dsimp [copyOf]; rw [Nat.mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt w.2, add_zero]
          · dsimp [wOf]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt w.2]
        have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by
          rcases k with ⟨kv, hkv⟩
          interval_cases kv
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hk_cases with hk0 | hk1 | hk2
        · let p : Fin (3 * inst.m) := ⟨c.1 * inst.m + elem.1, by
            have : c.1 ≤ 2 := by omega
            have := Nat.mul_le_mul_right inst.m this; omega⟩
          have hp := hpair elem
          refine ⟨p, ?_⟩
          simp only [tripSet, obj0, Finset.mem_insert, Finset.mem_singleton]
          left; rw [ho_eq, hk0, hp.1, hp.2]
        · obtain ⟨w, hw⟩ := hf.2 elem
          let p : Fin (3 * inst.m) := ⟨c.1 * inst.m + w.1, by
            have : c.1 ≤ 2 := by omega
            have := Nat.mul_le_mul_right inst.m this; omega⟩
          have hp := hpair w
          refine ⟨p, ?_⟩
          simp only [tripSet, obj1, Finset.mem_insert, Finset.mem_singleton]
          right; left; rw [ho_eq, hk1, hp.1, hp.2, hw]
        · obtain ⟨w, hw⟩ := hg.2 elem
          let p : Fin (3 * inst.m) := ⟨c.1 * inst.m + w.1, by
            have : c.1 ≤ 2 := by omega
            have := Nat.mul_le_mul_right inst.m this; omega⟩
          have hp := hpair w
          refine ⟨p, ?_⟩
          simp only [tripSet, obj2, Finset.mem_insert, Finset.mem_singleton]
          right; right; rw [ho_eq, hk2, hp.1, hp.2, hw]
      let singTest (o : Fin (9 * inst.m)) : Fin D.numTests :=
        ⟨3 * inst.triples.length + o.1, by
          change 3 * inst.triples.length + o.1 < 3 * inst.triples.length + 9 * inst.m; omega⟩
      have hmat_sing : ∀ (o₀ o : Fin (9 * inst.m)),
          D.matrix o (singTest o₀) = true ↔ o = o₀ := fun o₀ o => by
        have hnot : ¬(singTest o₀).1 < 3 * inst.triples.length := by dsimp [singTest]; omega
        simp only [D, hnot, ↓reduceDIte, decide_eq_true_eq]
        dsimp only [singTest]
        constructor
        · intro h; apply Fin.ext; omega
        · intro h; rw [h]; omega
      let subTree (p : Fin (3 * inst.m)) : HRDecisionTree :=
        tripleLeafTree (obj0 p).1 (obj1 p).1 (obj2 p).1 (singTest (obj0 p)).1 (singTest (obj1 p)).1
      have hsub_props : ∀ p : Fin (3 * inst.m),
          (subTree p).wellFormed D ∧
          (∀ o ∈ tripSet p, (subTree p).eval D o = o.1) ∧
          (subTree p).eplOn D (tripSet p) = 5 := fun p => by
        have h01 : obj0 p ≠ obj1 p := fun h => by have := (hr3CopyObj_inj h).2.1; cases this
        have h02 : obj0 p ≠ obj2 p := fun h => by have := (hr3CopyObj_inj h).2.1; cases this
        have h12 : obj1 p ≠ obj2 p := fun h => by have := (hr3CopyObj_inj h).2.1; cases this
        have hm00 : D.matrix (obj0 p) (singTest (obj0 p)) = true := (hmat_sing _ _).mpr rfl
        have hm10 : D.matrix (obj1 p) (singTest (obj0 p)) = false := by
          cases h : D.matrix (obj1 p) (singTest (obj0 p))
          · rfl
          · exact absurd ((hmat_sing _ _).mp h) h01.symm
        have hm20 : D.matrix (obj2 p) (singTest (obj0 p)) = false := by
          cases h : D.matrix (obj2 p) (singTest (obj0 p))
          · rfl
          · exact absurd ((hmat_sing _ _).mp h) h02.symm
        have hm11 : D.matrix (obj1 p) (singTest (obj1 p)) = true := (hmat_sing _ _).mpr rfl
        have hm21 : D.matrix (obj2 p) (singTest (obj1 p)) = false := by
          cases h : D.matrix (obj2 p) (singTest (obj1 p))
          · rfl
          · exact absurd ((hmat_sing _ _).mp h) h12.symm
        refine ⟨⟨(singTest (obj0 p)).2, (obj0 p).2,
          ⟨(singTest (obj1 p)).2, (obj1 p).2, (obj2 p).2⟩⟩, ?_, ?_⟩
        · intro o ho
          simp only [tripSet, Finset.mem_insert, Finset.mem_singleton] at ho
          rcases ho with rfl | rfl | rfl
          · simp only [subTree, tripleLeafTree, HRDecisionTree.eval, (singTest (obj0 p)).2, ↓reduceDIte,
              Fin.eta, hm00, ↓reduceIte]
          · simp only [subTree, tripleLeafTree, HRDecisionTree.eval, (singTest (obj0 p)).2,
              (singTest (obj1 p)).2, ↓reduceDIte, Fin.eta, hm10, Bool.false_eq_true, ↓reduceIte, hm11]
          · simp only [subTree, tripleLeafTree, HRDecisionTree.eval, (singTest (obj0 p)).2,
              (singTest (obj1 p)).2, ↓reduceDIte, Fin.eta, hm20, Bool.false_eq_true, ↓reduceIte, hm21]
        · unfold HRDecisionTree.eplOn
          dsimp only [tripSet]
          rw [Finset.sum_insert (by simp [h01, h02] : obj0 p ∉ ({obj1 p, obj2 p} : Finset _)),
              Finset.sum_insert (by simp [h12] : obj1 p ∉ ({obj2 p} : Finset _)),
              Finset.sum_singleton]
          simp only [subTree, tripleLeafTree, HRDecisionTree.depthOn, (singTest (obj0 p)).2,
            (singTest (obj1 p)).2, ↓reduceDIte, Fin.eta, hm00, hm10, hm11, hm20, hm21,
            Bool.false_eq_true, ↓reduceIte]
          rfl
      have hbuild : ∀ (ps : List (Fin (3 * inst.m))), ps.Nodup → ps ≠ [] →
          let S : Finset (Fin (9 * inst.m)) := ps.foldr (fun p acc => tripSet p ∪ acc) ∅
          ∃ t : HRDecisionTree,
            t.wellFormed D ∧ (∀ o ∈ S, t.eval D o = o.1) ∧
            S.card = 3 * ps.length ∧ t.eplOn D S = minEPL3 (3 * ps.length) := by
        intro ps
        induction ps with
        | nil => intro _ hne; exact absurd rfl hne
        | cons p rest ih =>
            intro hnd _
            rcases List.nodup_cons.mp hnd with ⟨hnp, hnd_rest⟩
            cases rest with
            | nil =>
                refine ⟨subTree p, (hsub_props p).1, ?_, ?_, ?_⟩
                · intro o ho; simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty] at ho
                  exact (hsub_props p).2.1 o ho
                · simp [hcard_trip p]
                · simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty, List.length_singleton,
                    mul_one]
                  exact (hsub_props p).2.2
            | cons p₂ rest₂ =>
                obtain ⟨t_rest, hwf_rest, hid_rest, hcard_rest, hepl_rest⟩ :=
                  ih hnd_rest (List.cons_ne_nil p₂ rest₂)
                set S_rest := (p₂ :: rest₂).foldr (fun q acc => tripSet q ∪ acc) ∅
                set S_all := tripSet p ∪ S_rest
                have hdisj : Disjoint (tripSet p) S_rest := by
                  have haux : ∀ (l : List (Fin (3 * inst.m))), p ∉ l →
                      Disjoint (tripSet p) (l.foldr (fun q acc => tripSet q ∪ acc) ∅) := by
                    intro l
                    induction l with
                    | nil => intro _; exact Finset.disjoint_empty_right _
                    | cons q qs ihq =>
                        intro hnot
                        rw [List.foldr_cons]
                        exact Finset.disjoint_union_right.mpr
                          ⟨hdisj_trip p q (fun heq => hnot (heq ▸ List.mem_cons_self)),
                           ihq (fun h => hnot (List.mem_cons_of_mem q h))⟩
                  exact haux (p₂ :: rest₂) hnp
                have hS_card : S_all.card = 3 * (p :: p₂ :: rest₂).length := by
                  rw [Finset.card_union_of_disjoint hdisj, hcard_trip p, hcard_rest]
                  simp only [List.length_cons]; omega
                have hfilt_t : S_all.filter (fun o => D.matrix o (testOf p) = true) = tripSet p := by
                  ext o
                  simp only [Finset.mem_filter, hmat_testOf p o, S_all, Finset.mem_union]
                  tauto
                have hfilt_f : S_all.filter (fun o => D.matrix o (testOf p) = false) = S_rest := by
                  ext o
                  simp only [Finset.mem_filter, S_all, Finset.mem_union]
                  constructor
                  · rintro ⟨ho | ho, hm_f⟩
                    · have hmt := (hmat_testOf p o).mpr ho
                      rw [hmt] at hm_f; cases hm_f
                    · exact ho
                  · intro ho
                    refine ⟨Or.inr ho, ?_⟩
                    cases hmt : D.matrix o (testOf p)
                    · rfl
                    · exact absurd ((hmat_testOf p o).mp hmt) (Finset.disjoint_right.mp hdisj ho)
                let t := HRDecisionTree.branch (testOf p).1 (subTree p) t_rest
                refine ⟨t, ⟨(testOf p).2, (hsub_props p).1, hwf_rest⟩, ?_, hS_card, ?_⟩
                · intro o ho
                  simp only [t, HRDecisionTree.eval, (testOf p).2, ↓reduceDIte]
                  by_cases hop : o ∈ tripSet p
                  · have hmt : D.matrix o (testOf p) = true := (hmat_testOf p o).mpr hop
                    simp only [hmt, ↓reduceIte]
                    exact (hsub_props p).2.1 o hop
                  · have ho_rest : o ∈ S_rest := by
                      rcases Finset.mem_union.mp ho with h | h
                      · exact absurd h hop
                      · exact h
                    have hmf : D.matrix o (testOf p) = false := by
                      cases h : D.matrix o (testOf p)
                      · rfl
                      · exact absurd ((hmat_testOf p o).mp h) hop
                    simp only [hmf, Bool.false_eq_true, ↓reduceIte]
                    exact hid_rest o ho_rest
                · dsimp only [t]
                  change HRDecisionTree.eplOn D S_all
                    (HRDecisionTree.branch (testOf p).1 (subTree p) t_rest) = _
                  rw [HRDecisionTree.eplOn_branch D S_all (testOf p).2 (subTree p) t_rest,
                      hfilt_t, hfilt_f, hS_card, (hsub_props p).2.2, hepl_rest]
                  have hge6 : 6 ≤ 3 * (p :: p₂ :: rest₂).length := by simp; omega
                  have hstep := minEPL3_recurrence_properties.2.2.2.1 (3 * (p :: p₂ :: rest₂).length) hge6
                  have hsub3 : 3 * (p :: p₂ :: rest₂).length - 3 = 3 * (p₂ :: rest₂).length := by
                    simp; omega
                  rw [hsub3] at hstep
                  have h5 : minEPL3 3 = 5 := rfl
                  omega
      have hne_fin : List.finRange (3 * inst.m) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      obtain ⟨t, hwf, hid, _, hepl⟩ := hbuild (List.finRange (3 * inst.m)) (List.nodup_finRange _) hne_fin
      have hfold_univ : (List.finRange (3 * inst.m)).foldr (fun p acc => tripSet p ∪ acc) ∅ =
          Finset.univ := by
        ext o
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨p, hp⟩ := hcover_univ o
        have hmem_fold : ∀ (l : List (Fin (3 * inst.m))), p ∈ l →
            o ∈ l.foldr (fun q acc => tripSet q ∪ acc) ∅ := by
          intro l
          induction l with
          | nil => intro h; cases h
          | cons q qs ihq =>
              intro h
              rw [List.foldr_cons, Finset.mem_union]
              rcases List.mem_cons.mp h with rfl | hqs
              · exact Or.inl hp
              · exact Or.inr (ihq hqs)
        exact hmem_fold _ (List.mem_finRange p)
      rw [hfold_univ] at hid hepl
      refine ⟨t, hwf, fun o => hid o (Finset.mem_univ o), ?_⟩
      change t.eplOn D Finset.univ ≤ minEPL3 (9 * inst.m)
      rw [hepl, List.length_finRange]
      have h9 : 3 * (3 * inst.m) = 9 * inst.m := by ring
      rw [h9]
    · -- Soundness (`DecisionTreeFeasible D → ThreeDMYes inst`):
      rintro ⟨t, hwf, hid, hepl⟩
      have hle3 : ∀ j : Fin D.numTests,
          (Finset.univ.filter fun o => D.matrix o j = true).card ≤ 3 :=
        fun j => (reduce3DMToDecisionTreePos_test_card inst j).1
      have hcard_univ : (Finset.univ : Finset (Fin D.numObjects)).card = 6 + 3 * (3 * inst.m - 2) := by
        change (Finset.univ : Finset (Fin (9 * inst.m))).card = 6 + 3 * (3 * inst.m - 2)
        rw [Finset.card_fin]; omega
      have hepl_le : t.eplOn D Finset.univ ≤ minEPL3 (Finset.univ : Finset (Fin D.numObjects)).card := by
        have hcard9 : (Finset.univ : Finset (Fin D.numObjects)).card = 9 * inst.m := Finset.card_fin _
        rw [hcard9]
        exact hepl
      obtain ⟨chosen, hchosen_card, hchosen_size, hchosen_disj⟩ :=
        extract_disjoint_three_tests D hle3 (3 * inst.m - 2) Finset.univ t hcard_univ hwf
          (fun o _ => hid o) hepl_le
      have hchosen_lt : ∀ j ∈ chosen, j.1 < 3 * inst.triples.length ∧ 0 < inst.triples.length :=
        fun j hj => (reduce3DMToDecisionTreePos_test_card inst j).2 (hchosen_size j hj).2
      have hT_pos : 0 < inst.triples.length := by
        have hpos : 0 < chosen.card := by omega
        obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
        exact (hchosen_lt j₀ hj₀).2
      let copyBin (c : Fin 3) : Finset (Fin D.numTests) :=
        chosen.filter fun j => j.1 / inst.triples.length = c.1
      have hsum_bins : ∑ c : Fin 3, (copyBin c).card = chosen.card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext j
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, copyBin, Finset.mem_filter]
          constructor
          · rintro ⟨_, hj, _⟩; exact hj
          · intro hj
            have hlt := (hchosen_lt j hj).1
            exact ⟨⟨j.1 / inst.triples.length, Nat.div_lt_of_lt_mul (by omega)⟩, hj, rfl⟩
        · intro c₁ _ c₂ _ hne
          refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => hne ?_
          exact Fin.ext ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
      have hex_copy : ∃ cStar : Fin 3, inst.m ≤ (copyBin cStar).card := by
        by_contra hall
        push Not at hall
        have hsum_lt : ∑ c : Fin 3, (copyBin c).card ≤ ∑ _c : Fin 3, (inst.m - 1) :=
          Finset.sum_le_sum fun c _ => by have := hall c; omega
        simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_lt
        omega
      obtain ⟨cStar, hcStar_ge⟩ := hex_copy
      let tripleOf (j : Fin D.numTests) : Fin inst.m × Fin inst.m × Fin inst.m :=
        inst.triples[j.1 % inst.triples.length]'(Nat.mod_lt _ hT_pos)
      have hmem_true : ∀ j ∈ copyBin cStar,
          let t := tripleOf j
          hr3CopyObj cStar 0 t.1 ∈ (Finset.univ.filter fun o => D.matrix o j = true) ∧
          hr3CopyObj cStar 1 t.2.1 ∈ (Finset.univ.filter fun o => D.matrix o j = true) ∧
          hr3CopyObj cStar 2 t.2.2 ∈ (Finset.univ.filter fun o => D.matrix o j = true) := fun j hj => by
        have hjc : j ∈ chosen := (Finset.mem_filter.mp hj).1
        have hdiv : j.1 / inst.triples.length = cStar.1 := (Finset.mem_filter.mp hj).2
        have hlt : j.1 < 3 * inst.triples.length := (hchosen_lt j hjc).1
        have hc_eq : (⟨j.1 / inst.triples.length, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 3) = cStar :=
          Fin.ext hdiv
        refine ⟨?_, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, D, reduce3DMToDecisionTreePos,
            hlt, ↓reduceDIte, hT_pos, decide_eq_true_eq, hc_eq]
          exact Or.inl rfl
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, D, reduce3DMToDecisionTreePos,
            hlt, ↓reduceDIte, hT_pos, decide_eq_true_eq, hc_eq]
          exact Or.inr (Or.inl rfl)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, D, reduce3DMToDecisionTreePos,
            hlt, ↓reduceDIte, hT_pos, decide_eq_true_eq, hc_eq]
          exact Or.inr (Or.inr rfl)
      have hcoord_inj : ∀ j₁ ∈ copyBin cStar, ∀ j₂ ∈ copyBin cStar,
          ((tripleOf j₁).1 = (tripleOf j₂).1 ∨
           (tripleOf j₁).2.1 = (tripleOf j₂).2.1 ∨
           (tripleOf j₁).2.2 = (tripleOf j₂).2.2) → j₁ = j₂ := by
        intro j₁ hj₁ j₂ hj₂ hshare
        by_contra hne
        have hdisj := hchosen_disj j₁ (Finset.mem_filter.mp hj₁).1 j₂ (Finset.mem_filter.mp hj₂).1 hne
        have hm₁ := hmem_true j₁ hj₁
        have hm₂ := hmem_true j₂ hj₂
        rcases hshare with h1 | h2 | h3
        · exact Finset.disjoint_left.mp hdisj hm₁.1 (h1 ▸ hm₂.1)
        · exact Finset.disjoint_left.mp hdisj hm₁.2.1 (h2 ▸ hm₂.2.1)
        · exact Finset.disjoint_left.mp hdisj hm₁.2.2 (h3 ▸ hm₂.2.2)
      let M := (copyBin cStar).image tripleOf
      have htriple_inj : Set.InjOn tripleOf (copyBin cStar : Set _) := fun j₁ hj₁ j₂ hj₂ heq =>
        hcoord_inj j₁ (Finset.mem_coe.mp hj₁) j₂ (Finset.mem_coe.mp hj₂)
          (Or.inl (congrArg Prod.fst heq))
      have hM_ge : inst.m ≤ M.card := by
        rw [Finset.card_image_of_injOn htriple_inj]; exact hcStar_ge
      have hM_le : M.card ≤ inst.m := by
        have hfst_inj :
            Set.InjOn (Prod.fst : Fin inst.m × Fin inst.m × Fin inst.m → Fin inst.m) (M : Set _) :=
          fun t₁ ht₁ t₂ ht₂ h1 => by
            rcases Finset.mem_image.mp (Finset.mem_coe.mp ht₁) with ⟨j₁, hj₁, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp ht₂) with ⟨j₂, hj₂, rfl⟩
            rw [hcoord_inj j₁ hj₁ j₂ hj₂ (Or.inl h1)]
        calc M.card = (M.image Prod.fst).card := (Finset.card_image_of_injOn hfst_inj).symm
          _ ≤ (Finset.univ : Finset (Fin inst.m)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = inst.m := Finset.card_fin inst.m
      rw [threeDMYes_iff_finset]
      refine ⟨M, le_antisymm hM_le hM_ge, ?_, ?_, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
        exact List.getElem_mem _
      · intro t₁ ht₁ t₂ ht₂ h1
        rcases Finset.mem_image.mp ht₁ with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨j₂, hj₂, rfl⟩
        rw [hcoord_inj j₁ hj₁ j₂ hj₂ (Or.inl h1)]
      · intro t₁ ht₁ t₂ ht₂ h2
        rcases Finset.mem_image.mp ht₁ with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨j₂, hj₂, rfl⟩
        rw [hcoord_inj j₁ hj₁ j₂ hj₂ (Or.inr (Or.inl h2))]
      · intro t₁ ht₁ t₂ ht₂ h3
        rcases Finset.mem_image.mp ht₁ with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨j₂, hj₂, rfl⟩
        rw [hcoord_inj j₁ hj₁ j₂ hj₂ (Or.inr (Or.inr h3))]

/-- Composed polynomial-size reduction `3-SAT ≤_p 3DM ≤_p DecisionTree` (Hyafil–Rivest 1976). -/
def reduce3SATToDecisionTree (φ : Formula3SAT) : DecisionTreeInst :=
  reduce3DMToDecisionTree (reduce3SATTo3DM φ)

/-- **Hyafil–Rivest (1976) Main `NP`-Completeness Theorem (`doi:10.1016/0020-0190(76)90095-8`,
`hyafil_rivest76_3sat_to_decision_tree_iff`):**
Every `3-SAT` formula `φ` is satisfiable **if and only if** `reduce3SATToDecisionTree φ` admits a
well-formed identifying binary decision tree of external path length at most its budget, with
strictly polynomial object and test counts (`numObjects ≤ 18 · |φ|²`, `numTests ≤ 24 · |φ|⁴ + 18 · |φ|²`). -/
theorem hyafil_rivest76_3sat_to_decision_tree_iff (φ : Formula3SAT) :
    (Satisfiable3SAT φ ↔ DecisionTreeFeasible (reduce3SATToDecisionTree φ)) ∧
    (reduce3SATToDecisionTree φ).numObjects ≤ 18 * φ.size ^ 2 ∧
    (reduce3SATToDecisionTree φ).numTests ≤ 24 * φ.size ^ 4 + 18 * φ.size ^ 2 := by
  have hiff := (reduce3SATTo3DM_iff φ).trans (reduce3DMToDecisionTree_iff (reduce3SATTo3DM φ))
  obtain ⟨hm_le, ht_le⟩ := reduce3SATTo3DM_size_le φ
  have h1 : 1 ≤ φ.size := by simp [Formula3SAT.size]
  have hsq : 1 ≤ φ.size ^ 2 := Nat.one_le_pow 2 _ h1
  refine ⟨hiff, ?_, ?_⟩
  · unfold reduce3SATToDecisionTree reduce3DMToDecisionTree
    split_ifs <;> dsimp [trivialOneObjDT, reduce3DMToDecisionTreePos] <;> omega
  · unfold reduce3SATToDecisionTree reduce3DMToDecisionTree
    split_ifs <;> dsimp [trivialOneObjDT, reduce3DMToDecisionTreePos] <;> omega

/-! ## Section 2: Chawla–Gergatsouli–Teng–Tzamos–Zhang (2020) `(1 - ε) ln N` Set-Cover Hardness -/

/-- Concrete **Min-Cost Correlated Pandora's Box** instance (Chawla–Gergatsouli–Teng–Tzamos–Zhang
2020, *FOCS '20*, `doi:10.1109/focs46700.2020.00116`):
`numScenarios` correlated scenarios `ω : Fin numScenarios`, `numBoxes` boxes `j : Fin numBoxes`
with inspection costs `cost j`, and correlated realization costs `val ω j : Option ℕ` (`some v`
means box `j` can be selected at cost `v` in scenario `ω`; `none` means `+∞` / infeasible). -/
structure CorrelatedMinCostPandoraInst where
  -- Number of correlated scenarios `N`.
  numScenarios : ℕ
  -- Number of boxes `m`.
  numBoxes : ℕ
  -- Inspection cost `c_j` of box `j`.
  cost : Fin numBoxes → ℕ
  -- Correlated selection cost `v_j(ω) ∈ ℕ ∪ {+∞}` (`none` = infeasible / `+∞`).
  val : Fin numScenarios → Fin numBoxes → Option ℕ

/-- Adaptive decision tree for Min-Cost Correlated Pandora's Box: either abort without selecting
(infeasible cost `+∞`), stop and accept an already-inspected box `chosen`, or open box `j` and
branch on its observed outcome `Option ℕ`. -/
inductive CorrelatedSearchTree (m : ℕ) where
  -- Abort without selecting any box (infeasible cost `none` = `+∞`).
  | abort
  -- Stop and accept box `chosen` (must have been inspected earlier on the path).
  | accept (chosen : Fin m)
  -- Inspect box `j` and continue adaptively based on the observed `Option ℕ` realization.
  | openBox (j : Fin m) (cont : Option ℕ → CorrelatedSearchTree m)

/-- Validity of a `CorrelatedSearchTree` with respect to the list `opened` of already-inspected
boxes: every `.accept chosen` selects a previously opened box. -/
def CorrelatedSearchTree.Valid {m : ℕ} : List (Fin m) → CorrelatedSearchTree m → Prop
  | _, .abort => True
  | opened, .accept chosen => chosen ∈ opened
  | opened, .openBox j cont => ∀ r : Option ℕ, (cont r).Valid (j :: opened)

/-- Total cost (`Option ℕ`, where `none` denotes infeasible `+∞`) incurred by `t` on scenario `ω`. -/
def CorrelatedSearchTree.totalCostOn (inst : CorrelatedMinCostPandoraInst)
    (ω : Fin inst.numScenarios) : CorrelatedSearchTree inst.numBoxes → Option ℕ
  | .abort => none
  | .accept chosen => inst.val ω chosen
  | .openBox j cont =>
      match (cont (inst.val ω j)).totalCostOn inst ω with
      | none => none
      | some c => some (inst.cost j + c)

/-- Feasibility predicate: `inst` admits an adaptive correlated search tree achieving worst-case
total cost at most `K` across all scenarios `ω : Fin inst.numScenarios`. -/
def CorrelatedMinCostHasWorstCaseLe (inst : CorrelatedMinCostPandoraInst) (K : ℕ) : Prop :=
  ∃ t : CorrelatedSearchTree inst.numBoxes,
    t.Valid [] ∧
    ∀ ω : Fin inst.numScenarios, ∃ c : ℕ, t.totalCostOn inst ω = some c ∧ c ≤ K

/-- **Set Cover to Min-Cost Correlated Pandora Reduction (`setCoverToCorrelatedPandora`):**
Given `I : SetCoverInst`, each universe element `x : Fin I.numElems` is a correlated scenario, each
covering set `S_j` (`j : Fin I.sets.length`) is a box of unit inspection cost `c_j = 1`, and box `j`
offers free selection (`some 0`) iff `x ∈ I.sets[j.1]` and `+∞` (`none`) otherwise. -/
def setCoverToCorrelatedPandora (I : SetCoverInst) : CorrelatedMinCostPandoraInst where
  numScenarios := I.numElems
  numBoxes := I.sets.length
  cost _ := 1
  val x j := if x ∈ I.sets[j.1] then some 0 else none

/-- Encode a scenario `x : Fin I.numElems` as a bundle-query oracle `Finset (Fin m) → ℚ` for
bridging directly to `PNP.DughmiVondrakSubmodularTruthfulLB.ValueQueryTree`: on singleton `{j}`,
returns `0` if `x ∈ I.sets[j.1]` and `1` otherwise. -/
def setCoverQueryOracle (I : SetCoverInst) (x : Fin I.numElems)
    (B : Finset (Fin I.sets.length)) : ℚ :=
  if ∃ j ∈ B, x ∈ I.sets[j.1] then 0 else 1

/-- Convert a `CorrelatedSearchTree` along the all-miss (`none`) spine into a `ValueQueryTree`
querying singleton bundles `{j}` and outputting the spine's terminal box (or `none` on abort). -/
def correlatedTreeToValueQueryTree {m : ℕ} :
    CorrelatedSearchTree m → ValueQueryTree m (Option (Fin m))
  | .abort => .leaf none
  | .accept chosen => .leaf (some chosen)
  | .openBox j cont =>
      .query {j} fun q =>
        if q = 0 then correlatedTreeToValueQueryTree (cont (some 0))
        else correlatedTreeToValueQueryTree (cont none)

/-- Extract the all-`none` (miss-spine) list of opened boxes of a `CorrelatedSearchTree`. -/
def CorrelatedSearchTree.missSpine {m : ℕ} : CorrelatedSearchTree m → List (Fin m)
  | .abort => []
  | .accept _ => []
  | .openBox j cont => j :: (cont none).missSpine

/-- **Bridge to `ValueQueryTree.eval_eq_of_agree_on_trace` (`missSpine_indistinguishable_bridge`):**
Any two scenarios `x₁, x₂` that both miss every box on `t.missSpine` induce identical query
answers along the entire `ValueQueryTree` trace and therefore reach the exact same output box via
`PNP.DughmiVondrakSubmodularTruthfulLB.ValueQueryTree.eval_eq_of_agree_on_trace`. -/
theorem missSpine_indistinguishable_bridge (I : SetCoverInst)
    (t : CorrelatedSearchTree I.sets.length) (x₁ x₂ : Fin I.numElems)
    (hx₁ : ∀ j ∈ t.missSpine, x₁ ∉ I.sets[j.1])
    (hx₂ : ∀ j ∈ t.missSpine, x₂ ∉ I.sets[j.1]) :
    (correlatedTreeToValueQueryTree t).eval (setCoverQueryOracle I x₂) =
      (correlatedTreeToValueQueryTree t).eval (setCoverQueryOracle I x₁) := by
  have htrace_sub : ∀ (u : CorrelatedSearchTree I.sets.length),
      (∀ j ∈ u.missSpine, x₁ ∉ I.sets[j.1]) →
      ∀ B ∈ (correlatedTreeToValueQueryTree u).trace (setCoverQueryOracle I x₁),
        ∃ j ∈ u.missSpine, B = {j} := by
    intro u
    induction u with
    | abort =>
        intro _ B hB; cases hB
    | accept chosen =>
        intro _ B hB; cases hB
    | openBox j cont ih =>
        intro hmiss B hB
        have hj_miss : x₁ ∉ I.sets[j.1] := hmiss j List.mem_cons_self
        have hq : setCoverQueryOracle I x₁ {j} = 1 := by
          unfold setCoverQueryOracle
          simp [hj_miss]
        dsimp only [correlatedTreeToValueQueryTree, ValueQueryTree.trace] at hB
        rw [hq] at hB
        simp only [one_ne_zero, ↓reduceIte, List.mem_cons] at hB
        rcases hB with rfl | hB_tail
        · exact ⟨j, List.mem_cons_self, rfl⟩
        · obtain ⟨j', hj', rfl⟩ :=
            ih none (fun k hk => hmiss k (List.mem_cons_of_mem j hk)) B hB_tail
          exact ⟨j', List.mem_cons_of_mem j hj', rfl⟩
  refine ValueQueryTree.eval_eq_of_agree_on_trace
    (correlatedTreeToValueQueryTree t) (setCoverQueryOracle I x₁) (setCoverQueryOracle I x₂) ?_
  intro B hB
  obtain ⟨j, hj, rfl⟩ := htrace_sub t hx₁ B hB
  have h1 : x₁ ∉ I.sets[j.1] := hx₁ j hj
  have h2 : x₂ ∉ I.sets[j.1] := hx₂ j hj
  simp [setCoverQueryOracle, h1, h2]

/-- **Exact Equivalence between Set Cover and Min-Cost Correlated Pandora
(`cgttz20_minimax_setCover_iff`):**
For EVERY `I : SetCoverInst` and EVERY budget `K : ℕ`:
`I.HasCoverLe K ↔ CorrelatedMinCostHasWorstCaseLe (setCoverToCorrelatedPandora I) K`. -/
theorem cgttz20_minimax_setCover_iff (I : SetCoverInst) (K : ℕ) :
    I.HasCoverLe K ↔ CorrelatedMinCostHasWorstCaseLe (setCoverToCorrelatedPandora I) K := by
  set P := setCoverToCorrelatedPandora I
  constructor
  · rintro ⟨C, hClen, hvalid⟩
    -- Build the adaptive tree scanning `C` in order and accepting the first box returning `some 0`.
    have hbuild : ∀ (rem opened : List (Fin I.sets.length)),
        (∀ x : Fin I.numElems, (∃ j ∈ opened, x ∈ I.sets[j.1]) ∨ (∃ j ∈ rem, x ∈ I.sets[j.1])) →
        ∀ (fallback : Fin I.sets.length),
          (rem ≠ [] ∨ fallback ∈ opened) →
        ∃ t : CorrelatedSearchTree I.sets.length,
          t.Valid opened ∧
          ∀ x : Fin I.numElems,
            (∀ j ∈ opened, x ∉ I.sets[j.1]) →
            ∃ c : ℕ, t.totalCostOn P x = some c ∧ c ≤ rem.length := by
      intro rem
      induction rem with
      | nil =>
          intro opened hcov fallback hfb
          have hfb_mem : fallback ∈ opened := hfb.resolve_left (fun h => h rfl)
          refine ⟨.accept fallback, hfb_mem, fun x hmiss => ?_⟩
          rcases hcov x with ⟨j, hj, hxj⟩ | ⟨j, hj, _⟩
          · exact absurd hxj (hmiss j hj)
          · cases hj
      | cons j rest ih =>
          intro opened hcov _ _
          have hcov' : ∀ x : Fin I.numElems,
              (∃ k ∈ j :: opened, x ∈ I.sets[k.1]) ∨ (∃ k ∈ rest, x ∈ I.sets[k.1]) := fun x => by
            rcases hcov x with ⟨k, hk, hxk⟩ | ⟨k, hk, hxk⟩
            · exact Or.inl ⟨k, List.mem_cons_of_mem j hk, hxk⟩
            · rcases List.mem_cons.mp hk with rfl | hk_rest
              · exact Or.inl ⟨k, List.mem_cons_self, hxk⟩
              · exact Or.inr ⟨k, hk_rest, hxk⟩
          obtain ⟨t_miss, hval_miss, hcost_miss⟩ := ih (j :: opened) hcov' j (Or.inr List.mem_cons_self)
          let cont : Option ℕ → CorrelatedSearchTree I.sets.length := fun r =>
            match r with
            | some _ => .accept j
            | none => t_miss
          refine ⟨.openBox j cont, ?_, ?_⟩
          · intro r
            cases r with
            | none => exact hval_miss
            | some _ => exact List.mem_cons_self
          · intro x hmiss
            dsimp only [CorrelatedSearchTree.totalCostOn, cont]
            by_cases hxj : x ∈ I.sets[j.1]
            · have hval_j : P.val x j = some 0 := by simp [P, setCoverToCorrelatedPandora, hxj]
              rw [hval_j]
              dsimp only [CorrelatedSearchTree.totalCostOn]
              rw [hval_j]
              refine ⟨1, rfl, by simp⟩
            · have hval_j : P.val x j = none := by simp [P, setCoverToCorrelatedPandora, hxj]
              rw [hval_j]
              have hmiss' : ∀ k ∈ j :: opened, x ∉ I.sets[k.1] := fun k hk => by
                rcases List.mem_cons.mp hk with rfl | hk_old
                · exact hxj
                · exact hmiss k hk_old
              obtain ⟨c, hc_eq, hc_le⟩ := hcost_miss x hmiss'
              rw [hc_eq]
              refine ⟨1 + c, rfl, by simp only [List.length_cons]; omega⟩
    cases hC : C with
    | nil =>
        have hzero : I.numElems = 0 := by
          by_contra hne
          obtain ⟨j, hj, _⟩ := hvalid ⟨0, Nat.pos_of_ne_zero hne⟩
          rw [hC] at hj; cases hj
        exact ⟨.abort, trivial, fun ω => Fin.elim0 (hzero ▸ ω)⟩
    | cons j0 rest =>
        obtain ⟨t, hval, hcost⟩ := hbuild (j0 :: rest) []
          (fun x => Or.inr (by rw [← hC]; exact hvalid x)) j0 (Or.inl (List.cons_ne_nil j0 rest))
        refine ⟨t, hval, fun x => ?_⟩
        obtain ⟨c, hc_eq, hc_le⟩ := hcost x (fun _ h => by cases h)
        rw [← hC] at hc_le
        exact ⟨c, hc_eq, le_trans hc_le hClen⟩
  · -- Soundness (`CorrelatedMinCostHasWorstCaseLe P K → I.HasCoverLe K`):
    rintro ⟨t, hval, hcost⟩
    -- Take `C = t.missSpine.take K`: length `≤ K`, and we prove `I.IsValidCover C`!
    refine ⟨t.missSpine.take K, List.length_take_le K t.missSpine, fun x => ?_⟩
    by_contra hnot
    push Not at hnot
    -- Any scenario `x` missing every box in `t.missSpine.take K` incurs cost `> K` (or `none`)!
    have hlb : ∀ (u : CorrelatedSearchTree I.sets.length) (opened : List (Fin I.sets.length)) (b : ℕ),
        u.Valid opened →
        (∀ j ∈ opened, x ∉ I.sets[j.1]) →
        (∀ j ∈ u.missSpine.take b, x ∉ I.sets[j.1]) →
        ∀ c : ℕ, u.totalCostOn P x = some c → b < c := by
      intro u
      induction u with
      | abort =>
          intro _ _ _ _ _ c hc
          cases hc
      | accept chosen =>
          intro opened b hvu hopen _ c hc
          have hcm : chosen ∈ opened := hvu
          have hmiss_c : x ∉ I.sets[chosen.1] := hopen chosen hcm
          have hnone : P.val x chosen = none := by simp [P, setCoverToCorrelatedPandora, hmiss_c]
          dsimp only [CorrelatedSearchTree.totalCostOn] at hc
          rw [hnone] at hc; cases hc
      | openBox j cont ih =>
          intro opened b hvu hopen htake c hc
          cases b with
          | zero =>
              dsimp only [CorrelatedSearchTree.totalCostOn] at hc
              cases hsub : (cont (P.val x j)).totalCostOn P x with
              | none => rw [hsub] at hc; cases hc
              | some c' =>
                  rw [hsub] at hc
                  injection hc with hc_eq
                  dsimp only [P, setCoverToCorrelatedPandora] at hc_eq
                  omega
          | succ b' =>
              have hj_in : j ∈ (CorrelatedSearchTree.openBox j cont).missSpine.take (b' + 1) := by
                simp [CorrelatedSearchTree.missSpine]
              have hj_miss : x ∉ I.sets[j.1] := htake j hj_in
              have hval_j : P.val x j = none := by simp [P, setCoverToCorrelatedPandora, hj_miss]
              dsimp only [CorrelatedSearchTree.totalCostOn] at hc
              rw [hval_j] at hc
              cases hsub : (cont none).totalCostOn P x with
              | none => rw [hsub] at hc; cases hc
              | some c' =>
                  rw [hsub] at hc
                  injection hc with hc_eq
                  have hopen' : ∀ k ∈ j :: opened, x ∉ I.sets[k.1] := fun k hk => by
                    rcases List.mem_cons.mp hk with rfl | hk_old
                    · exact hj_miss
                    · exact hopen k hk_old
                  have htake' : ∀ k ∈ (cont none).missSpine.take b', x ∉ I.sets[k.1] := fun k hk =>
                    htake k (by simp [CorrelatedSearchTree.missSpine, hk])
                  have hlt := ih none (j :: opened) b' (hvu none) hopen' htake' c' hsub
                  dsimp only [P, setCoverToCorrelatedPandora] at hc_eq
                  omega
    obtain ⟨c, hc_eq, hc_le⟩ := hcost x
    have hgt := hlb t [] K hval (fun _ h => by cases h) hnot c hc_eq
    omega

/-- Codec mapping `CorrelatedMinCostPandoraInst` instances into binary strings for complexity-class
gap-decider reductions. -/
structure CorrelatedPandoraCodec where
  -- Binary encoding of a Min-Cost Correlated Pandora instance.
  encode : CorrelatedMinCostPandoraInst → List Bool

/-- Polynomial-time `α(N)`-approximation gap decider for Min-Cost Correlated Pandora's Box:
accepts instances of worst-case optimal cost `≤ K` and rejects instances whose every valid
adaptive policy has worst-case cost exceeding `α(N) · K`. -/
def PolyTimeCorrelatedPandoraGapDecider (CP : CorrelatedPandoraCodec) (α : ℕ → ℝ) : Prop :=
  ∃ (p : BinaryMachine.Program) (c k : ℕ),
    ∀ (inst : CorrelatedMinCostPandoraInst) (K : ℕ),
      (CorrelatedMinCostHasWorstCaseLe inst K →
        BinaryMachine.evaluate p (CP.encode inst ++ SATCertificate.unary K)
          (c * ((CP.encode inst ++ SATCertificate.unary K).length + 1) ^ k) = some true) ∧
      ((∀ L : ℕ, CorrelatedMinCostHasWorstCaseLe inst L →
          α inst.numScenarios * (K : ℝ) < (L : ℝ)) →
        BinaryMachine.evaluate p (CP.encode inst ++ SATCertificate.unary K)
          (c * ((CP.encode inst ++ SATCertificate.unary K).length + 1) ^ k) = some false)

/-- **Chawla–Gergatsouli–Teng–Tzamos–Zhang (2020) `(1 - ε) ln N` `NP`-Hardness of Min-Cost
Correlated Pandora's Box (`doi:10.1109/focs46700.2020.00116`,
`cgttz20_correlated_pandora_ln_n_np_hard`):**
Under `P ≠ NP` (`¬ SATCertificate.InP SATCertificate.satWord`) and Dinur–Steurer `'14`'s proved
projection-game reduction (`Nonempty (DinurSteurerProjGameReduction C ε)`), for any
`CorrelatedPandoraCodec CP` compatible with `C` on `setCoverToCorrelatedPandora`, NO
polynomial-time algorithm approximates Min-Cost Correlated Pandora's Box within `(1 - ε) ln N`. -/
theorem cgttz20_correlated_pandora_ln_n_np_hard (C : SetCoverCodec) (CP : CorrelatedPandoraCodec)
    (hcompat : ∀ I : SetCoverInst, CP.encode (setCoverToCorrelatedPandora I) = C.encode I)
    (hPneNP : ¬ SATCertificate.InP SATCertificate.satWord)
    {ε : ℝ} (hDS : Nonempty (DinurSteurerProjGameReduction C ε)) :
    ¬ PolyTimeCorrelatedPandoraGapDecider CP (fun N => (1 - ε) * Real.log (N : ℝ)) := by
  intro hdec
  apply moshkovitz_dinur_steurer_set_cover_np_hard C hPneNP hDS
  rcases hdec with ⟨p, c, k, hp⟩
  refine ⟨p, c, k, fun I K => ?_⟩
  have hcase := hp (setCoverToCorrelatedPandora I) K
  rw [hcompat I] at hcase
  refine ⟨fun hcov => hcase.1 ((cgttz20_minimax_setCover_iff I K).mp hcov), fun hno => hcase.2 ?_⟩
  intro L hL
  obtain ⟨C_cov, hClen, hvalid⟩ := (cgttz20_minimax_setCover_iff I L).mpr hL
  have hgt := hno C_cov hvalid
  have hle_r : (C_cov.length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hClen
  exact lt_of_lt_of_le hgt hle_r

/-! ## Section 3: Exact `6`-Scenario Correlated Marginal-Index Failure Witness (`15/2 > 89/12`) -/

/-- Exact `6`-scenario, `3`-box correlated Pandora witness (`cgttz6Val`, `cgttz6Cost`):
- Box `0`: value `7` on scenario `5` (and `0` on `0..4`), cost `1` (`σ₀ = 1`);
- Box `1`: value `9` on scenarios `0..4` (and `0` on `5`), cost `1` (`σ₁ = 39/5`);
- Box `2`: value `8` on scenarios `0..4` (and `0` on `5`), cost `1/2` (`σ₂ = 37/5`).
Box `2` is a perfectly correlated inferior duplicate of Box `1`. -/
def cgttz6Val (s : Fin 6) (i : Fin 3) : ℚ :=
  match i with
  | 0 => if s.1 = 5 then 7 else 0
  | 1 => if s.1 < 5 then 9 else 0
  | 2 => if s.1 < 5 then 8 else 0

/-- Inspection costs for the `6`-scenario correlated marginal-index witness (`1, 1, 1/2`). -/
def cgttz6Cost : Fin 3 → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 1 / 2

/-- Marginal Weitzman upside `𝔼[max(X_i - σ, 0)]` under the uniform distribution on `Fin 6`. -/
def cgttz6MarginalUpside (i : Fin 3) (σ : ℚ) : ℚ :=
  (1 / 6 : ℚ) * ∑ s : Fin 6, max (cgttz6Val s i - σ) 0

/-- Net utility of the **marginal Weitzman descending-`σ` policy** (`1 → 2 → 0`) on scenario `s`:
opens Box `1`; stops on `9 ≥ 37/5`; on `0 < 37/5` opens correlated duplicate Box `2` (`0 < 1`)
wasting `c₂ = 1/2`, then opens Box `0` (`7`). -/
def cgttz6MarginalWeitzmanNet (s : Fin 6) : ℚ :=
  let v1 := cgttz6Val s 1
  if (37 / 5 : ℚ) ≤ v1 then v1 - cgttz6Cost 1
  else
    let best12 := max v1 (cgttz6Val s 2)
    if (1 : ℚ) ≤ best12 then best12 - cgttz6Cost 1 - cgttz6Cost 2
    else max best12 (cgttz6Val s 0) - cgttz6Cost 1 - cgttz6Cost 2 - cgttz6Cost 0

/-- Net utility of the **correlated adaptive optimal policy** (`open 1; if 9 stop; else skip 2 and
open 0`) on scenario `s`. -/
def cgttz6CorrelatedAdaptiveNet (s : Fin 6) : ℚ :=
  let v1 := cgttz6Val s 1
  if (9 : ℚ) ≤ v1 then v1 - cgttz6Cost 1
  else max v1 (cgttz6Val s 0) - cgttz6Cost 1 - cgttz6Cost 0

/-- **Chawla–Gergatsouli–Teng–Tzamos–Zhang (2020) `6`-Scenario Marginal-Index Failure Witness
(`witness_cgttz20_correlated_marginal_failure`):**
Exact rational verification on `cgttz6Val` / `cgttz6Cost`:
1. Marginal reservation indices solve `upside_i(σ_i) = c_i`: `σ₁ = 39/5 > σ₂ = 37/5 > σ₀ = 1`;
2. Marginal Weitzman order (`1 → 2 → 0`) achieves expected utility **`89 / 12`**;
3. Correlated adaptive policy (`open 1`, skip duplicate `2` on `s = 5`, `open 0`) achieves
   expected utility **`15 / 2 = 90 / 12`**;
4. Strict separation: **`15 / 2 > 89 / 12`** (and no policy can exceed `15 / 2`, since every
   scenario `s ∈ {0..4}` has maximum possible net `≤ 9 - 1 = 8` when any box with value `9` is
   opened, while scenario `5` has maximum value `7` requiring at least Box `0` at cost `1`, plus
   at least one test distinguishing `s = 5` from `s < 5`). -/
theorem witness_cgttz20_correlated_marginal_failure :
    cgttz6MarginalUpside 1 (39 / 5) = cgttz6Cost 1 ∧
    cgttz6MarginalUpside 2 (37 / 5) = cgttz6Cost 2 ∧
    cgttz6MarginalUpside 0 1 = cgttz6Cost 0 ∧
    ((1 / 6 : ℚ) * ∑ s : Fin 6, cgttz6MarginalWeitzmanNet s) = 89 / 12 ∧
    ((1 / 6 : ℚ) * ∑ s : Fin 6, cgttz6CorrelatedAdaptiveNet s) = 15 / 2 ∧
    ((89 / 12 : ℚ) < 15 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · norm_num [cgttz6MarginalUpside, Fin.sum_univ_six, cgttz6Val, cgttz6Cost]
  · norm_num [cgttz6MarginalUpside, Fin.sum_univ_six, cgttz6Val, cgttz6Cost]
  · norm_num [cgttz6MarginalUpside, Fin.sum_univ_six, cgttz6Val, cgttz6Cost]
  · norm_num [Fin.sum_univ_six, cgttz6MarginalWeitzmanNet, cgttz6Val, cgttz6Cost]
  · norm_num [Fin.sum_univ_six, cgttz6CorrelatedAdaptiveNet, cgttz6Val, cgttz6Cost]

/-! ## Section 4: Complexity-Theoretic Barrier Fence Bridges (Peano-Free) -/

/-- **Peano-Free Complexity Barrier Fence Bridge (`bridge_pandora_complexity_barriers`):**
Connects the `NP`-hardness and `(1 - ε) ln N` inapproximability theorems of optimal search
(Hyafil–Rivest '76, Fu–Li–Liu '23, and Chawla–Gergatsouli–Teng–Tzamos–Zhang '20) directly to the
repository's unconditional complexity-barrier anchors without any Peano consistency assumption:
1. Relativization and algebrization barriers (`PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`);
2. Razborov–Rudich natural proofs barrier (`PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`);
3. Bounded-arithmetic `V⁰ / VTC⁰ / VNC¹` unprovability contrast
   (`PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast` and
   `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`). -/
theorem bridge_pandora_complexity_barriers :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant⟩

/-! ## Section 5: Peano-Free Pandora's Box & Optimal Search Master Atlas -/

/-- **Peano-Free Pandora's Box & Optimal Search Master Atlas
(`pandora_box_optimal_search_master_atlas`):**
Unifies all four modules — Weitzman '79, Doval '18, Beyhaghi–Kleinberg '19, Beyhaghi–Cai '23,
Fu–Li–Liu '23, Hyafil–Rivest '76 (discharging `DecisionTreeWanted.lean`), and
Chawla–Gergatsouli–Teng–Tzamos–Zhang '20 — together with the Peano-free barrier fence bridges. -/
theorem pandora_box_optimal_search_master_atlas :
    -- Module 1: Weitzman (1979) reservation price, amortization, global optimality, 244-tree witness
    (type_of% @weitzman_reservation_price_exists_unique) ∧
    (type_of% @weitzman_fair_cap_amortization) ∧
    (type_of% @weitzman_policy_optimal) ∧
    (type_of% @witness_weitzman_244_trees_exact) ∧
    -- Module 2: Doval (2018) two-threshold backup interval, Bellman dichotomy, 2-box & 3-box witnesses
    (type_of% @doval_single_box_two_threshold_trichotomy) ∧
    (type_of% @doval_nonObligatory_bellman_dichotomy) ∧
    (type_of% @witness_doval_2box_weitzman_reversal) ∧
    (type_of% @witness_doval_3box_fixed_order_impossibility) ∧
    -- Module 3: Beyhaghi–Cai (2023), Beyhaghi–Kleinberg (2019), Fu–Li–Liu (2023)
    (type_of% @obligOPT_eq_expectedMaxCapOn) ∧
    (type_of% @bc23_two_order_and_unique_backup) ∧
    (type_of% @bc23_committing_four_fifths_bound) ∧
    (type_of% @bc23_four_fifths_tight_family) ∧
    (type_of% @bk19_committing_one_minus_inv_e_bound) ∧
    (type_of% @fll23_ptas_approximation_guarantee) ∧
    (type_of% @fll23_two_order_np_certificate) ∧
    (type_of% @fll23_amgm_product_partition_core) ∧
    -- Module 4: Hyafil–Rivest (1976), CGTTZ (2020), 6-scenario witness, and barrier fences
    (type_of% @checkHRDecisionTree_eq_true_iff) ∧
    (type_of% @hyafil_rivest76_3sat_to_decision_tree_iff) ∧
    (type_of% @missSpine_indistinguishable_bridge) ∧
    (type_of% @cgttz20_minimax_setCover_iff) ∧
    (type_of% @cgttz20_correlated_pandora_ln_n_np_hard) ∧
    (type_of% @witness_cgttz20_correlated_marginal_failure) ∧
    (type_of% @bridge_pandora_complexity_barriers) :=
  ⟨@weitzman_reservation_price_exists_unique,
   @weitzman_fair_cap_amortization,
   @weitzman_policy_optimal,
   @witness_weitzman_244_trees_exact,
   @doval_single_box_two_threshold_trichotomy,
   @doval_nonObligatory_bellman_dichotomy,
   @witness_doval_2box_weitzman_reversal,
   @witness_doval_3box_fixed_order_impossibility,
   @obligOPT_eq_expectedMaxCapOn,
   @bc23_two_order_and_unique_backup,
   @bc23_committing_four_fifths_bound,
   @bc23_four_fifths_tight_family,
   @bk19_committing_one_minus_inv_e_bound,
   @fll23_ptas_approximation_guarantee,
   @fll23_two_order_np_certificate,
   @fll23_amgm_product_partition_core,
   @checkHRDecisionTree_eq_true_iff,
   @hyafil_rivest76_3sat_to_decision_tree_iff,
   @missSpine_indistinguishable_bridge,
   @cgttz20_minimax_setCover_iff,
   @cgttz20_correlated_pandora_ln_n_np_hard,
   @witness_cgttz20_correlated_marginal_failure,
   @bridge_pandora_complexity_barriers⟩

/-! ## Section 6: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Strictly Isolated Peano-Conditional Grand Barrier Capstone
(`pandora_box_grand_barrier_capstone`):**
the **sole** declaration across all four modules (`WeitzmanPandoraReservationIndexCore`,
`DovalNonObligatoryPandoraTwoThresholdCore`, `NonObligatoryPandoraPTASAndNPHardnessTheorem`, and
`CorrelatedPandoraSetCoverHardnessAtlas`) assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. It pairs the complete Peano-free
Pandora's Box & optimal search atlas (`pandora_box_optimal_search_master_atlas`) with the
choice-free active-variable SAT equivalence and `diagonalHardLang ∉ P/poly` separation of
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and the four-barrier
synthesis of `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (including
`PNP.OracleCounterexample.counterexampleOracle`). Unrelativized `P` versus `NP` remains completely
neutral and open. -/
theorem pandora_box_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) ∧
    (type_of% @pandora_box_optimal_search_master_atlas) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.1.1, hb.2.2.1.2.2, hb.2.2.2.1⟩,
   pandora_box_optimal_search_master_atlas⟩

end PNP.CorrelatedPandoraSetCoverHardnessAtlas
