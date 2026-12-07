/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KWWCappedSurrogateAndDutchSearchCore
import PNP.SinglaPriceOfInformationFrugalCore
import PNP.MarkovianAndOnlinePandoraPoITheorem
import PNP.ContentionResolutionSubmodularCore
import PNP.MeasuredContinuousGreedyMatroidCore
import PNP.FeigeMaxKCoverAndBarrierBridgeAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Precedence-Constrained Pandora's Box (`BFLL '20/'23`), Tree vs. OR-DAG Hardness, & Barrier Atlas

This module establishes the **order-constrained Pandora's Box dichotomy** of
**Boodaghians–Fusco–Lazos–Leonardi (`BFLL '20/'23`)** — contrasting polynomial-time super-node
contraction on out-trees against super-node failure and `NP`/`APX`-inapproximability on shared-sink
OR-DAGs — and bridges the full four-module Price-of-Information theory (`KWW '16`, `Singla '18`,
`GJSS '19`, `EHLM '19`, `BFLL '20/'23`) into the repository's submodular contention-resolution,
Max-`k`-Cover hardness, and complexity-barrier modules.

This module uses **zero direct `import Mathlib.*` statements**, relying solely on transitive `PNP.*`
imports.

## Formal Literature Credits & External Deductions

- **S. Boodaghians, F. Fusco, P. Lazos, and S. Leonardi** (*EC '20*,
  `doi:10.1145/3391403.3399501`; *Math. Oper. Res.* 48(1), 2023, `doi:10.1287/moor.2022.1271`):
  out-tree polynomial super-node contraction (`σ_{01} = 6` witness) sharply separated from
  shared-sink OR-DAG super-node failure (`451269/10000 > 4460931/100000`) and `NP`/`APX`-hardness.
- **Companion Price-of-Information papers formalized in the three core modules:**
  - **R. Kleinberg, B. Waggoner, and E. G. Weyl** (*EC '16*, `doi:10.1145/2940716.2940760`),
  - **S. Singla** (*SODA '18*, `doi:10.1137/1.9781611975031.161`),
  - **A. Gupta, H. Jiang, Z. Scully, and S. Singla** (*IPCO '19*,
    `doi:10.1007/978-3-030-17953-3_18`),
  - **H. Esfandiari, M. HajiAghayi, B. Lucier, and M. Mitzenmacher** (*AAAI '19*,
    `doi:10.1609/aaai.v33i01.33011885`).
- **Related external Lean 4 repositories (deducted and credited without duplication):**
  - `https://github.com/cslib-community/cslib-frontier`
    (`CslibFrontier/GameTheory/Mechanism/Frugality.lean`, commit `6eaaf759b3`): formalizes auction
    payment frugality only, which is strictly distinct from Singla's frugal marginal-index search
    algorithms (`SinglaPriceOfInformationFrugalCore`).
  - `https://github.com/facebookresearch/atlas-lean`
    (`CSLibExt/Algorithms/Lean/MDP/GittinsIndex.lean`, commit `8f0192d6`): formalizes single-arm
    discounted infinite-horizon Markov Gittins indices only, strictly distinct from undiscounted
    terminating multi-stage combinatorial Markovian `PoI` (`MarkovianAndOnlinePandoraPoITheorem`).
  - `https://github.com/facebookresearch/atlas-lean`
    (`WantedExt/Complexity/NPComplete/TreePartiallyOrderedKnapsackWanted.lean`, commit `8f0192d6`):
    specifies `NP`-completeness of Tree Partially Ordered Knapsack (not discharged here). By sharp
    contrast, `BFLL '20/'23` proves that out-tree Precedence Pandora's Box is solvable in polynomial
    time via super-node contraction, while shared-sink OR-DAG Precedence Pandora's Box is
    `NP`/`APX`-hard.

## Main Components

1. **Out-Tree Precedence Pandora & Super-Node Contraction (`Section 1`):**
   - Defines `PrecedenceDAG`, `IsOutTreeDAG`, AND-unlocking vs. OR-unlocking (proving equivalence on
     every out-tree in `outTree_and_iff_or`), and precedence-respecting policies.
   - Proves `bfll_outtree_monotone_weitzman_optimality`: when reservation values are nonincreasing
     along every precedence edge, unconstrained descending-`σ` Weitzman/Dutch search automatically
     respects all precedence constraints and attains `PoI = 1`.
   - Defines the exact 2-node super-node surplus `superNodeSurplus`, proves threshold existence
     (`exists_superNodeThreshold`) and bracketing `σ₀ ≤ σ₀₁ ≤ σ₁`
     (`bfll_supernode_threshold_bracket`), proves `n`-node convergence in at most `n - 1` merges
     (`bfll_outtree_poly_merge_steps`), and certifies the exact rational witness
     `bfll_outtree_sigma01_eq_6_witness` (`σ₀ = 5 < σ₀₁ = 6 < σ₁ = 8`, contracted utility
     `47 / 8 > 11 / 2` beating naive individual-`σ` ordering).
2. **Shared-Sink OR-DAG Super-Node Failure & `NP`/`APX`-Hardness (`Section 2`):**
   - Certifies the exact 9-node shared-sink OR-DAG witness `bfll_shared_sink_dag_supernode_failure`
     (`σ_{F0} = 333900 / 3439 > 26100 / 271 = σ_{F1}`, yet
     `U(G1 → G2) = 451269 / 10000 > 4460931 / 100000 = U(G0 → G1 → G2)` and strictly beating every
     policy opening `r0` first).
   - Proves the exact nonlinear two-layer OR-DAG Pandora reduction from balanced `MaxKCoverInst`
     (`bfll_or_dag_completeness`, `bfll_or_dag_apx_soundness` across arbitrary sequence lengths,
     `bfll_or_dag_apx_gap` yielding constant APX factor `(3 * γ + 1) / 4 < 1`), verifies that
     `feigeHypercubePartSystem` produces balanced instances (`feigeMaxKCover_balanced`), and proves
     conditional `P ≠ NP` `BinaryMachine` APX-inapproximability (`bfll_or_dag_pandora_apx_np_hard`).
3. **Cross-Module `PoI` / Submodular-CRS / Complexity-Barrier Bridges & Capstone (`Section 3`):**
   - `poi_vs_submodular_crs_matroid_bridge`, `poi_and_precedence_pandora_barriers_bridge`, and the
     single isolated `Peano`-consistency capstone
     `poi_precedence_pandora_grand_barrier_peano_capstone`.

**Scope boundary.** The super-node contraction lemmas, concrete witnesses, and nonlinear OR-DAG
APX-gap reduction from balanced Max-`k`-Cover are proved outright. Conditional `P ≠ NP` hardness
`bfll_or_dag_pandora_apx_np_hard` takes an instance of `BalancedFeigeProjGameReduction` (extending
`FeigeProjGameReduction` with the partition cell-size bound satisfied by `feigeHypercubePartSystem`)
and does not construct a `PCP` prover.
-/

set_option autoImplicit false

namespace PNP.PrecedencePandoraTreeVsDAGHardnessAtlas

open scoped BigOperators
open PNP.BrandenHuhLorentzianCore (FinMatroid)
open PNP.KWWCappedSurrogateAndDutchSearchCore
  (ProbDist prodDist PandoraBox bernoulliBox bernoulliBox_reservationValue
   SearchPolicy AtMostOne atMostOne_empty atMostOne_singleton argmaxFin argmaxFin_mem
   argmaxFin_ge dutchSearchAux dutchSearchPolicy
   kww_free_info_surrogate_upper_bound kww_dutch_search_exact_optimality
   freeInfoSurrogateOpt kwwWitnessBoxes kwwWitnessSigma kww_two_box_dutch_vs_exposed_witness)
open PNP.SinglaPriceOfInformationFrugalCore
  (argmaxFin_le_of_eq FrugalAlg frugalPandoraPolicy singla18_frugal_poi_bound IsKSystem
   greedyFrugalAlg finMatroid_isDownClosed singla18_matroid_poi_eq_one singla18_ksystem_poi_le_k
   singla18_kmatroid_poi_le_k mk3_matroid_poi_seven_over_seven_witness
   p4_two_matroid_poi_23_22_witness)
open PNP.MarkovianAndOnlinePandoraPoITheorem
  (MarkovArm MarkovPolicy markovFreeInfoOpt markovFrugalPolicy gjss19_markov_frugal_poi
   gjss19_markov_matroid_poi_eq_one gjss19_markov_ksystem_poi_le_k gjssWitnessArm gjssOptPolicy
   gjss19_two_stage_witness ehlm19_optimistic_per_round_regret
   ehlm19_cumulative_bandit_regret_bound ehlmOptimisticSigma
   ehlm19_optimistic_vs_underestimate_witness)
open PNP.ContentionResolutionSubmodularCore
  (InMatroidPolytope CRScheme IsMonotoneCRS cvz14_matroid_monotone_crs_exists
   VondrakCGTrajectory vondrak08_submodular_welfare_approx)
open PNP.MeasuredContinuousGreedyMatroidCore
  (IsCommonIndep IsMonotoneFn lsv10_monotone_k_matroid_approx)
open PNP.FeigeMaxKCoverAndBarrierBridgeAtlas
  (MaxKCoverInst MaxKCoverCodec FeigeKProverPartSystem feigeHypercubePartSystem
   feigeMaxKCover feigeMaxKCover_complete feigeMaxKCover_sound feige_threshold_epsilon_bound
   FeigeProjGameReduction PolyTimeMaxKCoverGapDecider feige98_max_k_cover_np_hard)

/-! ## Section 1: `BFLL '20/'23` Out-Tree Precedence Pandora & Super-Node Contraction -/

section BFLLOutTreeContraction

/-- A finite directed acyclic precedence graph on `Fin n` boxes, certified acyclic by a strict
topological rank function `rank : Fin n → ℕ`. -/
structure PrecedenceDAG (n : ℕ) where
  -- Prerequisite parents of each box `v`.
  parents : Fin n → Finset (Fin n)
  -- Topological rank certifying acyclicity.
  rank : Fin n → ℕ
  -- Every parent has strictly smaller topological rank than its child.
  acyclic : ∀ v u, u ∈ parents v → rank u < rank v

/-- An out-tree (rooted forest) precedence DAG has in-degree at most `1` at every vertex. -/
def PrecedenceDAG.IsOutTreeDAG {n : ℕ} (G : PrecedenceDAG n) : Prop :=
  ∀ v : Fin n, (G.parents v).card ≤ 1

/-- AND-precedence unlocking: `v` can be inspected once every parent of `v` has been inspected. -/
def PrecedenceDAG.IsAndUnlockable {n : ℕ} (G : PrecedenceDAG n)
    (inspected : Finset (Fin n)) (v : Fin n) : Prop :=
  G.parents v ⊆ inspected

/-- OR-precedence unlocking: `v` can be inspected if it is a root (`parents v = ∅`) or at least one
of its parents has been inspected. -/
def PrecedenceDAG.IsOrUnlockable {n : ℕ} (G : PrecedenceDAG n)
    (inspected : Finset (Fin n)) (v : Fin n) : Prop :=
  G.parents v = ∅ ∨ ∃ u ∈ G.parents v, u ∈ inspected

/-- **Out-Tree AND/OR Equivalence (`outTree_and_iff_or`):**
On every out-tree (rooted forest) DAG, AND-precedence and OR-precedence coincide identically. -/
theorem outTree_and_iff_or {n : ℕ} {G : PrecedenceDAG n} (htree : G.IsOutTreeDAG)
    (inspected : Finset (Fin n)) (v : Fin n) :
    G.IsAndUnlockable inspected v ↔ G.IsOrUnlockable inspected v := by
  unfold PrecedenceDAG.IsAndUnlockable PrecedenceDAG.IsOrUnlockable
  constructor
  · intro hsub
    by_cases hemp : G.parents v = ∅
    · exact Or.inl hemp
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      exact Or.inr ⟨u, hu, hsub hu⟩
  · rintro (hemp | ⟨u, hu, huI⟩)
    · rw [hemp]; exact Finset.empty_subset _
    · intro w hw
      have hcard := htree v
      have heq : w = u := Finset.card_le_one.mp hcard w hw u hu
      exact heq ▸ huI

/-- Inductive predicate certifying that a `SearchPolicy` respects AND-precedence `G` starting from
already-inspected set `inspected`. -/
def policyRespectsAndPrec {n : ℕ} {Ω : Fin n → Type*} {ℱ : Finset (Fin n) → Prop}
    (G : PrecedenceDAG n) : SearchPolicy n Ω ℱ → Finset (Fin n) → Prop
  | .stop _ _, _ => True
  | .probe i next, inspected =>
      G.IsAndUnlockable inspected i ∧
      ∀ x : Ω i, policyRespectsAndPrec G (next x) (insert i inspected)

/-- Inductive predicate certifying that a `SearchPolicy` respects OR-precedence `G` starting from
already-inspected set `inspected`. -/
def policyRespectsOrPrec {n : ℕ} {Ω : Fin n → Type*} {ℱ : Finset (Fin n) → Prop}
    (G : PrecedenceDAG n) : SearchPolicy n Ω ℱ → Finset (Fin n) → Prop
  | .stop _ _, _ => True
  | .probe i next, inspected =>
      G.IsOrUnlockable inspected i ∧
      ∀ x : Ω i, policyRespectsOrPrec G (next x) (insert i inspected)

/-- Any policy respecting AND-precedence automatically respects OR-precedence. -/
theorem policyRespectsOrPrec_of_and {n : ℕ} {Ω : Fin n → Type*} {ℱ : Finset (Fin n) → Prop}
    {G : PrecedenceDAG n} :
    ∀ {π : SearchPolicy n Ω ℱ} {insp : Finset (Fin n)},
      policyRespectsAndPrec G π insp → policyRespectsOrPrec G π insp
  | .stop _ _, _, _ => trivial
  | .probe i next, insp, ⟨hand, hnext⟩ => by
      refine ⟨?_, fun x => policyRespectsOrPrec_of_and (hnext x)⟩
      by_cases hemp : G.parents i = ∅
      · exact Or.inl hemp
      · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        exact Or.inr ⟨u, hu, hand hu⟩

/-- A reservation-value vector `σ` is **precedence-monotone** on `G` if every parent strictly
dominates its child in Weitzman's tie-broken ordering (`σ v < σ u` or `σ v = σ u ∧ u < v`). -/
def IsPrecMonotone {n : ℕ} (G : PrecedenceDAG n) (σ : Fin n → ℝ) : Prop :=
  ∀ v u, u ∈ G.parents v → σ v < σ u ∨ (σ v = σ u ∧ u < v)

private theorem dutchSearchAux_respectsAndPrec {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (G : PrecedenceDAG n) (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ)
    (hmono : IsPrecMonotone G σ) :
    ∀ (U : Finset (Fin n)) (best : Option (Fin n)) (bestVal : ℝ),
      policyRespectsAndPrec G (dutchSearchAux B σ U best bestVal) Uᶜ := by
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | h k ih =>
      intro best bestVal
      rw [dutchSearchAux.eq_def]
      by_cases hU : U.Nonempty
      · simp only [hU, ↓reduceDIte]
        set i := argmaxFin σ U hU
        by_cases hstop : σ i ≤ max bestVal 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hstop h)]
          cases best with
          | none => trivial
          | some _ => split_ifs <;> trivial
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hstop)]
          refine ⟨?_, fun x => ?_⟩
          · intro u hu
            rw [Finset.mem_compl]
            intro huU
            have hge := argmaxFin_ge σ U hU huU
            rcases hmono i u hu with hlt | ⟨heq, hult⟩
            · linarith
            · have hle := argmaxFin_le_of_eq σ U hU huU heq.symm
              exact not_lt_of_ge hle hult
          · dsimp only
            have hiU : i ∈ U := argmaxFin_mem σ U hU
            have hcompl : insert i Uᶜ = (U.erase i)ᶜ := by
              ext j; simp only [Finset.mem_insert, Finset.mem_compl, Finset.mem_erase]
              by_cases hji : j = i
              · subst hji; simp [hiU]
              · simp [hji]
            by_cases htake : σ i ≤ (B i).val x
            · rw [ite_eq_left_iff.mpr (fun h => absurd htake h)]
              trivial
            · rw [ite_eq_right_iff.mpr (fun h => absurd h htake)]
              rw [hcompl]
              by_cases hgt : bestVal < (B i).val x
              · rw [ite_eq_left_iff.mpr (fun h => absurd hgt h)]
                exact ih _ (hcard ▸ Finset.card_erase_lt_of_mem hiU) (U.erase i) rfl
                  (some i) ((B i).val x)
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hgt)]
                exact ih _ (hcard ▸ Finset.card_erase_lt_of_mem hiU) (U.erase i) rfl
                  best bestVal
      · simp only [hU, ↓reduceDIte]
        cases best with
        | none => trivial
        | some _ => split_ifs <;> trivial

/-- **Monotone-Precedence Weitzman Optimality (`bfll_outtree_monotone_weitzman_optimality`):**
Whenever reservation values `σ` are precedence-monotone on `G`, unconstrained descending-`σ`
Weitzman/Dutch search `dutchSearchPolicy B σ` automatically satisfies AND- and OR-precedence on `G`
and achieves the exact unconstrained free-information optimum (`PoI = 1`). -/
theorem bfll_outtree_monotone_weitzman_optimality {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Nonempty (Ω i)]
    (G : PrecedenceDAG n) (B : ∀ i : Fin n, PandoraBox (Ω i)) {σ : Fin n → ℝ}
    (hσ : ∀ i, (B i).IsReservationValue (σ i)) (hmono : IsPrecMonotone G σ) :
    let π := dutchSearchPolicy B σ
    π.Valid ∧
    policyRespectsAndPrec G π ∅ ∧
    policyRespectsOrPrec G π ∅ ∧
    π.expectUtility B = freeInfoSurrogateOpt B σ AtMostOne atMostOne_empty ∧
    ∀ π' : SearchPolicy n Ω AtMostOne, π'.Valid → π'.expectUtility B ≤ π.expectUtility B := by
  have hval := PNP.KWWCappedSurrogateAndDutchSearchCore.dutchSearchPolicy_valid B σ
  have hopt := kww_dutch_search_exact_optimality B hσ
  have hand : policyRespectsAndPrec G (dutchSearchPolicy B σ) ∅ := by
    unfold dutchSearchPolicy
    have hcomp : (Finset.univ : Finset (Fin n))ᶜ = ∅ := Finset.compl_univ
    rw [← hcomp]
    exact dutchSearchAux_respectsAndPrec G B σ hmono Finset.univ none 0
  exact ⟨hval, hand, policyRespectsOrPrec_of_and hand, hopt.1, hopt.2⟩

/-! ### Out-Tree Super-Node Contraction Operator (`BFLL '20/'23`) -/

/-- **Two-Node Super-Node Surplus (`superNodeSurplus`):**
Expected net surplus above outside option `τ` from committing to inspect parent `B₀` (paying
`B₀.cost`), observing `X₀`, and then optimally deciding whether to stop at `max τ X₀` or also
inspect child `B₁` (paying `B₁.cost`). -/
noncomputable def superNodeSurplus {Ω₀ Ω₁ : Type*} [Fintype Ω₀] [Fintype Ω₁]
    (B₀ : PandoraBox Ω₀) (B₁ : PandoraBox Ω₁) (τ : ℝ) : ℝ :=
  B₀.dist.expect (fun x₀ =>
    max (B₀.val x₀ - τ) 0 + max 0 (B₁.surplus (max τ (B₀.val x₀)) - B₁.cost)) - B₀.cost

/-- Exact decomposition of `superNodeSurplus` into `B₀.surplus τ - B₀.cost` plus the nonnegative
child-continuation option value. -/
theorem superNodeSurplus_eq_parent_add_child {Ω₀ Ω₁ : Type*} [Fintype Ω₀] [Fintype Ω₁]
    (B₀ : PandoraBox Ω₀) (B₁ : PandoraBox Ω₁) (τ : ℝ) :
    superNodeSurplus B₀ B₁ τ =
      (B₀.surplus τ - B₀.cost) +
      B₀.dist.expect (fun x₀ => max 0 (B₁.surplus (max τ (B₀.val x₀)) - B₁.cost)) := by
  unfold superNodeSurplus PandoraBox.surplus
  rw [B₀.dist.expect_add]
  ring

/-- `superNodeSurplus B₀ B₁ τ` is antitone (nonincreasing) in `τ`. -/
theorem superNodeSurplus_antitone {Ω₀ Ω₁ : Type*} [Fintype Ω₀] [Fintype Ω₁]
    (B₀ : PandoraBox Ω₀) (B₁ : PandoraBox Ω₁) : Antitone (superNodeSurplus B₀ B₁) := by
  intro τ₁ τ₂ hle
  unfold superNodeSurplus
  refine sub_le_sub_right (B₀.dist.expect_mono fun x₀ => add_le_add ?_ ?_) _
  · exact max_le_max_right 0 (by linarith)
  · exact max_le_max_left 0 (sub_le_sub_right (B₁.surplus_antitone (max_le_max_right _ hle)) _)

/-- `superNodeSurplus B₀ B₁ τ` is continuous in `τ`. -/
theorem superNodeSurplus_continuous {Ω₀ Ω₁ : Type*} [Fintype Ω₀] [Fintype Ω₁]
    (B₀ : PandoraBox Ω₀) (B₁ : PandoraBox Ω₁) : Continuous (superNodeSurplus B₀ B₁) := by
  unfold superNodeSurplus ProbDist.expect
  refine (continuous_finsetSum Finset.univ fun x₀ _ => continuous_const.mul ?_).sub continuous_const
  refine ((continuous_const.sub continuous_id).max continuous_const).add ?_
  exact continuous_const.max
    ((B₁.surplus_continuous.comp (continuous_id.max continuous_const)).sub continuous_const)

/-- **Existence of Super-Node Contraction Threshold (`exists_superNodeThreshold`):**
Every parent-child box pair `(B₀, B₁)` admits an exact contracted super-node threshold `σ₀₁ : ℝ`
with `superNodeSurplus B₀ B₁ σ₀₁ = 0`. -/
theorem exists_superNodeThreshold {Ω₀ Ω₁ : Type*} [Fintype Ω₀] [Fintype Ω₁] [Nonempty Ω₀]
    (B₀ : PandoraBox Ω₀) (B₁ : PandoraBox Ω₁) :
    ∃ σ₀₁ : ℝ, superNodeSurplus B₀ B₁ σ₀₁ = 0 := by
  classical
  obtain ⟨M₀, hM₀⟩ := Finset.exists_max_image Finset.univ B₀.val Finset.univ_nonempty
  obtain ⟨m₀, hm₀⟩ := Finset.exists_min_image Finset.univ B₀.val Finset.univ_nonempty
  let Bmax : ℝ := max (B₀.val M₀)
    (if h1 : Nonempty Ω₁ then
      letI := h1
      Finset.univ.sup' Finset.univ_nonempty B₁.val
     else 0)
  have hhi : superNodeSurplus B₀ B₁ Bmax ≤ 0 := by
    rw [superNodeSurplus_eq_parent_add_child]
    have hp0 : B₀.surplus Bmax = 0 := by
      unfold PandoraBox.surplus ProbDist.expect
      refine Finset.sum_eq_zero fun x₀ _ => ?_
      dsimp only
      have hle : B₀.val x₀ ≤ Bmax := le_trans (hM₀.2 x₀ (Finset.mem_univ x₀)) (le_max_left _ _)
      rw [max_eq_right (by linarith), mul_zero]
    have hc0 : ∀ x₀ : Ω₀, B₁.surplus (max Bmax (B₀.val x₀)) ≤ B₁.cost := by
      intro x₀
      have hs0 : B₁.surplus (max Bmax (B₀.val x₀)) = 0 := by
        unfold PandoraBox.surplus ProbDist.expect
        refine Finset.sum_eq_zero fun x₁ _ => ?_
        dsimp only
        have h1ne : Nonempty Ω₁ := ⟨x₁⟩
        have hle1 : B₁.val x₁ ≤ Bmax := by
          refine le_trans ?_ (le_max_right _ _)
          simp only [h1ne, ↓reduceDIte]
          exact Finset.le_sup' B₁.val (Finset.mem_univ x₁)
        have hle2 : B₁.val x₁ ≤ max Bmax (B₀.val x₀) := le_trans hle1 (le_max_left _ _)
        rw [max_eq_right (by linarith), mul_zero]
      rw [hs0]; exact B₁.cost_nonneg
    have hexp0 : B₀.dist.expect (fun x₀ => max 0 (B₁.surplus (max Bmax (B₀.val x₀)) - B₁.cost)) = 0 := by
      unfold ProbDist.expect
      refine Finset.sum_eq_zero fun x₀ _ => ?_
      dsimp only
      rw [max_eq_left (sub_nonpos.mpr (hc0 x₀)), mul_zero]
    rw [hp0, hexp0]; linarith [B₀.cost_nonneg]
  let a : ℝ := min Bmax (B₀.val m₀ - B₀.cost)
  have hlo : 0 ≤ superNodeSurplus B₀ B₁ a := by
    rw [superNodeSurplus_eq_parent_add_child]
    have hp : B₀.cost ≤ B₀.surplus a := by
      unfold PandoraBox.surplus
      calc B₀.cost = B₀.dist.expect (fun _ => B₀.cost) := (B₀.dist.expect_const _).symm
        _ ≤ B₀.dist.expect (fun x₀ => max (B₀.val x₀ - a) 0) := by
            refine B₀.dist.expect_mono fun x₀ => le_trans ?_ (le_max_left _ _)
            have ha : a ≤ B₀.val m₀ - B₀.cost := min_le_right _ _
            have hmx : B₀.val m₀ ≤ B₀.val x₀ := hm₀.2 x₀ (Finset.mem_univ x₀)
            linarith
    have hc_nn : 0 ≤ B₀.dist.expect (fun x₀ => max 0 (B₁.surplus (max a (B₀.val x₀)) - B₁.cost)) :=
      B₀.dist.expect_nonneg fun _ => le_max_left _ _
    linarith
  have hab : a ≤ Bmax := min_le_left _ _
  have hmem : (0 : ℝ) ∈ Set.Icc (superNodeSurplus B₀ B₁ Bmax) (superNodeSurplus B₀ B₁ a) :=
    ⟨hhi, hlo⟩
  obtain ⟨σ₀₁, _, hσ⟩ := intermediate_value_Icc' hab
    (superNodeSurplus_continuous B₀ B₁).continuousOn hmem
  exact ⟨σ₀₁, hσ⟩

/-- **BFLL '20/'23 Super-Node Threshold Bracket (`bfll_supernode_threshold_bracket`):**
For any parent `B₀` (`IsReservationValue σ₀`) and child `B₁` (`IsReservationValue σ₁`) with
`σ₀ ≤ σ₁` and contracted threshold `superNodeSurplus B₀ B₁ σ₀₁ = 0`:
1. `superNodeSurplus B₀ B₁ σ₀ ≥ 0` and `superNodeSurplus B₀ B₁ σ₁ ≤ 0` (so `σ₀₁` lies in the
   convex bracket between `σ₀` and `σ₁`);
2. Whenever `superNodeSurplus B₀ B₁ σ₀ > 0` and `superNodeSurplus B₀ B₁ σ₁ < 0`, the bracket is
   strict: `σ₀ < σ₀₁ ∧ σ₀₁ < σ₁`. -/
theorem bfll_supernode_threshold_bracket {Ω₀ Ω₁ : Type*} [Fintype Ω₀] [Fintype Ω₁]
    (B₀ : PandoraBox Ω₀) (B₁ : PandoraBox Ω₁) {σ₀ σ₁ σ₀₁ : ℝ}
    (hσ₀ : B₀.IsReservationValue σ₀) (hσ₁ : B₁.IsReservationValue σ₁)
    (h01 : σ₀ ≤ σ₁) (hcomb : superNodeSurplus B₀ B₁ σ₀₁ = 0) :
    0 ≤ superNodeSurplus B₀ B₁ σ₀ ∧
    superNodeSurplus B₀ B₁ σ₁ ≤ 0 ∧
    (0 < superNodeSurplus B₀ B₁ σ₀ → σ₀ < σ₀₁) ∧
    (superNodeSurplus B₀ B₁ σ₁ < 0 → σ₀₁ < σ₁) := by
  unfold PandoraBox.IsReservationValue at hσ₀ hσ₁
  have hge0 : 0 ≤ superNodeSurplus B₀ B₁ σ₀ := by
    rw [superNodeSurplus_eq_parent_add_child, hσ₀, sub_self, zero_add]
    exact B₀.dist.expect_nonneg fun _ => le_max_left _ _
  have hle1 : superNodeSurplus B₀ B₁ σ₁ ≤ 0 := by
    rw [superNodeSurplus_eq_parent_add_child]
    have hp : B₀.surplus σ₁ - B₀.cost ≤ 0 := by
      have := B₀.surplus_antitone h01
      linarith
    have hc : B₀.dist.expect (fun x₀ => max 0 (B₁.surplus (max σ₁ (B₀.val x₀)) - B₁.cost)) = 0 := by
      unfold ProbDist.expect
      refine Finset.sum_eq_zero fun x₀ _ => ?_
      dsimp only
      have h1 : B₁.surplus (max σ₁ (B₀.val x₀)) ≤ B₁.cost := by
        rw [← hσ₁]; exact B₁.surplus_antitone (le_max_left _ _)
      rw [max_eq_left (sub_nonpos.mpr h1), mul_zero]
    linarith
  refine ⟨hge0, hle1, fun hpos => ?_, fun hneg => ?_⟩
  · by_contra hle
    push Not at hle
    have := superNodeSurplus_antitone B₀ B₁ hle
    linarith
  · by_contra hle
    push Not at hle
    have := superNodeSurplus_antitone B₀ B₁ hle
    linarith

/-- **Polynomial Super-Node Merge Bound (`bfll_outtree_poly_merge_steps`):**
Any bottom-up out-tree contraction sequence starting with `n ≥ 1` singleton super-nodes in which
each contraction merges two adjacent super-nodes (strictly decreasing the super-node count by `1`)
terminates in at most `n - 1` merges. -/
theorem bfll_outtree_poly_merge_steps (n : ℕ) (hn : 1 ≤ n) :
    ∀ (steps : ℕ) (count : ℕ → ℕ),
      count 0 = n →
      (∀ t < steps, count (t + 1) + 1 ≤ count t) →
      (∀ t ≤ steps, 1 ≤ count t) →
      steps ≤ n - 1 := by
  intro steps count h0 hdec hpos
  have hinv : ∀ t ≤ steps, count t + t ≤ n := by
    intro t
    induction t with
    | zero => intro _; omega
    | succ t ih =>
        intro ht
        have h1 := ih (Nat.le_of_succ_le ht)
        have h2 := hdec t (Nat.lt_of_succ_le ht)
        omega
  have hend := hinv steps le_rfl
  have hp := hpos steps le_rfl
  omega

/-! ### Exact `σ_{01} = 6` Out-Tree Contraction Witness (`BFLL '20/'23`) -/

/-- Parent box `0` in the out-tree witness: `10` w.p. `1/2`, `0` w.p. `1/2`, cost `5/2`, `σ₀ = 5`. -/
noncomputable def bfllParentBox : PandoraBox Bool :=
  bernoulliBox (1 / 2) 10 (5 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- Child box `1` in the out-tree witness: `10` w.p. `1/2`, `0` w.p. `1/2`, cost `1`, `σ₁ = 8`. -/
noncomputable def bfllChildBox : PandoraBox Bool :=
  bernoulliBox (1 / 2) 10 1 (by norm_num) (by norm_num) (by norm_num)

/-- Sibling root box `2` in the out-tree witness: deterministic `11/2` with cost `0`, `σ₂ = 11/2`. -/
noncomputable def bfllSiblingBox : PandoraBox Bool :=
  bernoulliBox 1 (11 / 2) 0 (by norm_num) (by norm_num) (by norm_num)

/-- Three-box out-tree instance: root `0` → child `1` (`σ₀ = 5 < σ₁ = 8`, `σ₀₁ = 6`), plus
independent root `2` (`σ₂ = 11/2`). -/
noncomputable def bfllTreeBoxes : Fin 3 → PandoraBox Bool
  | ⟨0, _⟩ => bfllParentBox
  | ⟨1, _⟩ => bfllChildBox
  | ⟨2, _⟩ => bfllSiblingBox

/-- Out-tree DAG on `Fin 3` with single directed edge `0 → 1` and isolated root `2`. -/
def bfllTreeDAG : PrecedenceDAG 3 where
  parents v := if v = 1 then {0} else ∅
  rank v := if v = 1 then 1 else 0
  acyclic v u hu := by
    fin_cases v <;> fin_cases u <;> simp at hu ⊢

/-- Contracted super-node optimal policy (`01 → 2`): opens `0`, takes `10` if high, else opens `1`,
takes `10` if high, else opens `2` and takes `11/2`. -/
def bfllContractedPolicy : SearchPolicy 3 (fun _ => Bool) AtMostOne :=
  .probe 0 fun b0 =>
    if b0 then .stop {0} (atMostOne_singleton 0)
    else .probe 1 fun b1 =>
      if b1 then .stop {1} (atMostOne_singleton 1)
      else .probe 2 fun _ => .stop {2} (atMostOne_singleton 2)

/-- Naive individual-`σ` root policy: opens sibling `2` first (since `σ₂ = 11/2 > 5 = σ₀`) and
stops with `11/2` because `11/2 > σ₀ = 5`. -/
def bfllNaiveRootPolicy : SearchPolicy 3 (fun _ => Bool) AtMostOne :=
  .probe 2 fun _ => .stop {2} (atMostOne_singleton 2)

/-- **Exact `BFLL '20/'23` Out-Tree `σ_{01} = 6` Witness (`bfll_outtree_sigma01_eq_6_witness`):**
1. `bfllTreeDAG` is an out-tree (`IsOutTreeDAG`),
2. Individual reservation values are `σ₀ = 5`, `σ₁ = 8`, `σ₂ = 11 / 2`,
3. Contracted super-node threshold is exact `σ₀₁ = 6` (`superNodeSurplus bfllParentBox bfllChildBox 6 = 0`)
   strictly inside `(5, 8)` and strictly above `σ₂ = 11 / 2`,
4. `bfllContractedPolicy` respects `bfllTreeDAG` and earns `47 / 8`, strictly beating the naive
   individual-`σ` root policy earning `11 / 2` (`11 / 2 < 47 / 8`). -/
theorem bfll_outtree_sigma01_eq_6_witness :
    bfllTreeDAG.IsOutTreeDAG ∧
    bfllParentBox.IsReservationValue 5 ∧
    bfllChildBox.IsReservationValue 8 ∧
    bfllSiblingBox.IsReservationValue (11 / 2) ∧
    superNodeSurplus bfllParentBox bfllChildBox 6 = 0 ∧
    bfllContractedPolicy.Valid ∧
    policyRespectsAndPrec bfllTreeDAG bfllContractedPolicy ∅ ∧
    bfllContractedPolicy.expectUtility bfllTreeBoxes = 47 / 8 ∧
    bfllNaiveRootPolicy.expectUtility bfllTreeBoxes = 11 / 2 ∧
    (11 / 2 : ℝ) < 47 / 8 := by
  have htree : bfllTreeDAG.IsOutTreeDAG := by
    intro v; fin_cases v <;> simp [bfllTreeDAG]
  have hσ0 : bfllParentBox.IsReservationValue 5 := by
    have h := bernoulliBox_reservationValue (1 / 2) 10 (5 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have heq : (10 : ℝ) - (5 / 2) / (1 / 2) = 5 := by norm_num
    rw [heq] at h; exact h
  have hσ1 : bfllChildBox.IsReservationValue 8 := by
    have h := bernoulliBox_reservationValue (1 / 2) 10 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have heq : (10 : ℝ) - 1 / (1 / 2) = 8 := by norm_num
    rw [heq] at h; exact h
  have hσ2 : bfllSiblingBox.IsReservationValue (11 / 2) := by
    have h := bernoulliBox_reservationValue 1 (11 / 2) 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have heq : (11 / 2 : ℝ) - 0 / 1 = 11 / 2 := by norm_num
    rw [heq] at h; exact h
  have hsup6 : superNodeSurplus bfllParentBox bfllChildBox 6 = 0 := by
    unfold superNodeSurplus
    have hd0 : bfllParentBox.dist = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) := rfl
    rw [hd0, ProbDist.expect_bernoulli]
    have hs1_10 : bfllChildBox.surplus (max 6 (bfllParentBox.val true)) = 0 := by
      unfold PandoraBox.surplus
      change (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)).expect
        (fun b => max ((if b then (10 : ℝ) else 0) - max 6 10) 0) = 0
      rw [ProbDist.expect_bernoulli]; norm_num
    have hs1_0 : bfllChildBox.surplus (max 6 (bfllParentBox.val false)) = 2 := by
      unfold PandoraBox.surplus
      change (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)).expect
        (fun b => max ((if b then (10 : ℝ) else 0) - max 6 0) 0) = 2
      rw [ProbDist.expect_bernoulli]; norm_num
    have hv0t : bfllParentBox.val true = 10 := rfl
    have hv0f : bfllParentBox.val false = 0 := rfl
    have hc0 : bfllParentBox.cost = 5 / 2 := rfl
    have hc1 : bfllChildBox.cost = 1 := rfl
    rw [hs1_10, hs1_0, hv0t, hv0f, hc0, hc1]
    norm_num
  have hval_pol : bfllContractedPolicy.Valid := by
    unfold SearchPolicy.Valid bfllContractedPolicy
    refine ⟨by simp, fun b0 => ?_⟩
    cases b0
    · simp only [Bool.false_eq_true, ↓reduceIte, SearchPolicy.ValidFrom]
      refine ⟨by decide, fun b1 => ?_⟩
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte, SearchPolicy.ValidFrom]
        refine ⟨by decide, fun _ => by decide⟩
      · simp [SearchPolicy.ValidFrom]
    · simp [SearchPolicy.ValidFrom]
  have hprec_pol : policyRespectsAndPrec bfllTreeDAG bfllContractedPolicy ∅ := by
    refine ⟨by simp [PrecedenceDAG.IsAndUnlockable, bfllTreeDAG], fun b0 => ?_⟩
    cases b0
    · refine ⟨by simp [PrecedenceDAG.IsAndUnlockable, bfllTreeDAG], fun b1 => ?_⟩
      cases b1
      · refine ⟨by simp [PrecedenceDAG.IsAndUnlockable, bfllTreeDAG], fun _ => trivial⟩
      · trivial
    · trivial
  have hexp_tree : ∀ f : (Fin 3 → Bool) → ℝ,
      (prodDist fun i => (bfllTreeBoxes i).dist).expect f =
      (1 / 4) * f ![true, true, true] + (1 / 4) * f ![true, false, true] +
      (1 / 4) * f ![false, true, true] + (1 / 4) * f ![false, false, true] := by
    intro f
    rw [← PNP.KWWCappedSurrogateAndDutchSearchCore.condExpect_univ _ (fun _ => false)]
    have h012 : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 ({2} : Finset (Fin 3))) := by
      decide
    rw [h012,
      PNP.KWWCappedSurrogateAndDutchSearchCore.condExpect_insert _ (by decide) _,
      show (bfllTreeBoxes 0).dist = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) from rfl,
      ProbDist.expect_bernoulli]
    have h12 : ∀ b0 : Bool,
        PNP.KWWCappedSurrogateAndDutchSearchCore.condExpect
          (fun i => (bfllTreeBoxes i).dist) (insert 1 ({2} : Finset (Fin 3)))
          (Function.update (fun _ : Fin 3 => false) 0 b0) f =
        (1 / 2) * f ![b0, true, true] + (1 / 2) * f ![b0, false, true] := by
      intro b0
      rw [PNP.KWWCappedSurrogateAndDutchSearchCore.condExpect_insert _ (by decide) _,
        show (bfllTreeBoxes 1).dist = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) from rfl,
        ProbDist.expect_bernoulli]
      have h2 : ∀ b1 : Bool,
          PNP.KWWCappedSurrogateAndDutchSearchCore.condExpect
            (fun i => (bfllTreeBoxes i).dist) ({2} : Finset (Fin 3))
            (Function.update (Function.update (fun _ : Fin 3 => false) 0 b0) 1 b1) f =
          f ![b0, b1, true] := by
        intro b1
        have hsing : ({2} : Finset (Fin 3)) = insert 2 ∅ := rfl
        rw [hsing, PNP.KWWCappedSurrogateAndDutchSearchCore.condExpect_insert _ (by decide) _,
          show (bfllTreeBoxes 2).dist = ProbDist.bernoulli 1 (by norm_num) (by norm_num) from rfl,
          ProbDist.expect_bernoulli]
        simp only [PNP.KWWCappedSurrogateAndDutchSearchCore.condExpect_empty]
        have heq : Function.update (Function.update (Function.update
            (fun _ : Fin 3 => false) 0 b0) 1 b1) 2 true = ![b0, b1, true] := by
          ext i; fin_cases i <;> simp
        rw [heq]; ring
      rw [h2 true, h2 false]; ring
    rw [h12 true, h12 false]; ring
  have hu_cont : bfllContractedPolicy.expectUtility bfllTreeBoxes = 47 / 8 := by
    unfold SearchPolicy.expectUtility
    rw [hexp_tree]
    have h0v : (bfllTreeBoxes 0).val true = 10 := rfl
    have h1v : (bfllTreeBoxes 1).val true = 10 := rfl
    have h2v : (bfllTreeBoxes 2).val true = 11 / 2 := rfl
    have h0c : (bfllTreeBoxes 0).cost = 5 / 2 := rfl
    have h1c : (bfllTreeBoxes 1).cost = 1 := rfl
    have h2c : (bfllTreeBoxes 2).cost = 0 := rfl
    have hu_tt : bfllContractedPolicy.utility bfllTreeBoxes ![true, true, true] = 15 / 2 := by
      unfold SearchPolicy.utility
      have ha : bfllContractedPolicy.accepted ![true, true, true] = {0} := rfl
      have hi : bfllContractedPolicy.inspected ![true, true, true] = {0} := by decide
      rw [ha, hi, Finset.sum_singleton, Finset.sum_singleton]
      change (bfllTreeBoxes 0).val true - (bfllTreeBoxes 0).cost = 15 / 2
      rw [h0v, h0c]; norm_num
    have hu_tf : bfllContractedPolicy.utility bfllTreeBoxes ![true, false, true] = 15 / 2 := by
      unfold SearchPolicy.utility
      have ha : bfllContractedPolicy.accepted ![true, false, true] = {0} := rfl
      have hi : bfllContractedPolicy.inspected ![true, false, true] = {0} := by decide
      rw [ha, hi, Finset.sum_singleton, Finset.sum_singleton]
      change (bfllTreeBoxes 0).val true - (bfllTreeBoxes 0).cost = 15 / 2
      rw [h0v, h0c]; norm_num
    have hu_ft : bfllContractedPolicy.utility bfllTreeBoxes ![false, true, true] = 13 / 2 := by
      unfold SearchPolicy.utility
      have ha : bfllContractedPolicy.accepted ![false, true, true] = {1} := rfl
      have hi : bfllContractedPolicy.inspected ![false, true, true] = {0, 1} := by decide
      rw [ha, hi, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      change (bfllTreeBoxes 1).val true - ((bfllTreeBoxes 0).cost + (bfllTreeBoxes 1).cost) = 13 / 2
      rw [h1v, h0c, h1c]; norm_num
    have hu_ff : bfllContractedPolicy.utility bfllTreeBoxes ![false, false, true] = 2 := by
      unfold SearchPolicy.utility
      have ha : bfllContractedPolicy.accepted ![false, false, true] = {2} := rfl
      have hi : bfllContractedPolicy.inspected ![false, false, true] = {0, 1, 2} := by decide
      rw [ha, hi, Finset.sum_singleton,
        Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      change (bfllTreeBoxes 2).val true -
        ((bfllTreeBoxes 0).cost + ((bfllTreeBoxes 1).cost + (bfllTreeBoxes 2).cost)) = 2
      rw [h2v, h0c, h1c, h2c]; norm_num
    rw [hu_tt, hu_tf, hu_ft, hu_ff]; norm_num
  have hu_naive : bfllNaiveRootPolicy.expectUtility bfllTreeBoxes = 11 / 2 := by
    unfold SearchPolicy.expectUtility
    rw [hexp_tree]
    have h2v : (bfllTreeBoxes 2).val true = 11 / 2 := rfl
    have h2c : (bfllTreeBoxes 2).cost = 0 := rfl
    have hu : ∀ ω : Fin 3 → Bool, ω 2 = true →
        bfllNaiveRootPolicy.utility bfllTreeBoxes ω = 11 / 2 := fun ω hω => by
      unfold SearchPolicy.utility
      have ha : bfllNaiveRootPolicy.accepted ω = {2} := rfl
      have hi : bfllNaiveRootPolicy.inspected ω = {2} := rfl
      rw [ha, hi, Finset.sum_singleton, Finset.sum_singleton, hω, h2v, h2c]; norm_num
    rw [hu _ rfl, hu _ rfl, hu _ rfl, hu _ rfl]; norm_num
  exact ⟨htree, hσ0, hσ1, hσ2, hsup6, hval_pol, hprec_pol, hu_cont, hu_naive, by norm_num⟩

end BFLLOutTreeContraction

/-! ## Section 2: `BFLL '20/'23` Shared-Sink OR-DAG Super-Node Failure & `NP`/`APX`-Hardness -/

section BFLLOrDagHardness

/-- Exact expected utility of opening root sequence `seq` in a two-layer OR-DAG Pandora instance
derived from `I : MaxKCoverInst`, where every root box has cost `c` and value `0` and every leaf
element in `Fin I.numElems` has cost `0` and independent Bernoulli reward `V` w.p. `p`.
Opening roots sequentially inspects all newly unlocked leaves for free and stops immediately upon
observing a high leaf (`V`):
`U(seq) = V * (1 - (1 - p) ^ covCount seq) - ∑_{a < seq.length} c * (1 - p) ^ covCount (seq.take a)`. -/
noncomputable def orDagSeqUtility (I : MaxKCoverInst) (p V c : ℝ)
    (seq : List (Fin I.sets.length)) : ℝ :=
  V * (1 - (1 - p) ^ I.covCount seq) -
    ∑ a ∈ Finset.range seq.length, c * (1 - p) ^ I.covCount (seq.take a)

/-- Exact single-root super-node reservation threshold for a root of cost `c` unlocking `m` fresh
i.i.d. Bernoulli `(p, V)` leaves: `σ(m) = V - c / (1 - (1 - p)^m)`. -/
noncomputable def orDagRootThreshold (V p c : ℝ) (m : ℕ) : ℝ :=
  V - c / (1 - (1 - p) ^ m)

/-- Exact surplus-zero characterization of `orDagRootThreshold`:
`(1 - (1 - p)^m) * (V - τ) - c = 0` at `τ = orDagRootThreshold V p c m`. -/
theorem orDagRootThreshold_spec {V p c : ℝ} {m : ℕ} (hden : 1 - (1 - p) ^ m ≠ 0) :
    (1 - (1 - p) ^ m) * (V - orDagRootThreshold V p c m) - c = 0 := by
  unfold orDagRootThreshold
  have hsub : V - (V - c / (1 - (1 - p) ^ m)) = c / (1 - (1 - p) ^ m) := by ring
  rw [hsub, mul_div_cancel₀ c hden, sub_self]

/-! ### Exact 9-Node Shared-Sink OR-DAG Super-Node Failure Witness -/

/-- Nine-node (3 roots, 6 leaves) shared-sink OR-DAG instance (`BFLL '20/'23`):
- root `0` (`G₀`, size `4`) unlocks `{0, 1, 3, 4}`,
- root `1` (`G₁`, size `3`) unlocks `{0, 1, 2}`,
- root `2` (`G₂`, size `3`) unlocks `{3, 4, 5}`. -/
def bfllDagWitnessInst : MaxKCoverInst where
  numElems := 6
  sets := [{0, 1, 3, 4}, {0, 1, 2}, {3, 4, 5}]

/-- Root index `0` (`G₀`, unlocking 4 leaves) in `bfllDagWitnessInst`. -/
def bfllDagR0 : Fin bfllDagWitnessInst.sets.length := ⟨0, by decide⟩

/-- Root index `1` (`G₁`, unlocking 3 leaves) in `bfllDagWitnessInst`. -/
def bfllDagR1 : Fin bfllDagWitnessInst.sets.length := ⟨1, by decide⟩

/-- Root index `2` (`G₂`, unlocking 3 leaves) in `bfllDagWitnessInst`. -/
def bfllDagR2 : Fin bfllDagWitnessInst.sets.length := ⟨2, by decide⟩

/-- **Exact 9-Node Shared-Sink OR-DAG Super-Node Failure Witness
(`bfll_shared_sink_dag_supernode_failure`):**
On `bfllDagWitnessInst` with `V = 100`, `p = 1/10`, `c = 1`:
1. Super-node `F₀` (root `0` + 4 leaves) has exact threshold `σ_{F0} = 333900 / 3439`, strictly
   exceeding `σ_{F1} = σ_{F2} = 26100 / 271` (`26100 / 271 < 333900 / 3439`);
2. Yet opening the disjoint pair `[bfllDagR1, bfllDagR2]` (`G₁ → G₂`) achieves exact expected
   utility `451269 / 10000`, strictly exceeding `[bfllDagR0, bfllDagR1, bfllDagR2]` (`G₀ → G₁ → G₂`)
   at `4460931 / 100000`;
3. Moreover, EVERY sequence starting with `bfllDagR0` earns strictly less than `451269 / 10000`,
   proving that super-node index ordering fails on shared-sink OR-DAGs. -/
theorem bfll_shared_sink_dag_supernode_failure :
    orDagRootThreshold 100 (1 / 10) 1 4 = 333900 / 3439 ∧
    orDagRootThreshold 100 (1 / 10) 1 3 = 26100 / 271 ∧
    (26100 / 271 : ℝ) < 333900 / 3439 ∧
    orDagSeqUtility bfllDagWitnessInst (1 / 10) 100 1 [bfllDagR1, bfllDagR2] = 451269 / 10000 ∧
    orDagSeqUtility bfllDagWitnessInst (1 / 10) 100 1 [bfllDagR0, bfllDagR1, bfllDagR2] =
      4460931 / 100000 ∧
    (4460931 / 100000 : ℝ) < 451269 / 10000 ∧
    (∀ tail : List (Fin bfllDagWitnessInst.sets.length),
      orDagSeqUtility bfllDagWitnessInst (1 / 10) 100 1 (bfllDagR0 :: tail) < 451269 / 10000) := by
  have hσ4 : orDagRootThreshold 100 (1 / 10) 1 4 = 333900 / 3439 := by
    unfold orDagRootThreshold; norm_num
  have hσ3 : orDagRootThreshold 100 (1 / 10) 1 3 = 26100 / 271 := by
    unfold orDagRootThreshold; norm_num
  have hcov_nil : bfllDagWitnessInst.covCount [] = 0 := by decide
  have hcov_0 : bfllDagWitnessInst.covCount [bfllDagR0] = 4 := by decide
  have hcov_1 : bfllDagWitnessInst.covCount [bfllDagR1] = 3 := by decide
  have hcov_12 : bfllDagWitnessInst.covCount [bfllDagR1, bfllDagR2] = 6 := by decide
  have hcov_01 : bfllDagWitnessInst.covCount [bfllDagR0, bfllDagR1] = 5 := by decide
  have hcov_012 : bfllDagWitnessInst.covCount [bfllDagR0, bfllDagR1, bfllDagR2] = 6 := by decide
  have hu12 : orDagSeqUtility bfllDagWitnessInst (1 / 10) 100 1 [bfllDagR1, bfllDagR2] =
      451269 / 10000 := by
    unfold orDagSeqUtility
    have hlen : ([bfllDagR1, bfllDagR2] : List (Fin bfllDagWitnessInst.sets.length)).length = 2 := rfl
    rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have ht0 : ([bfllDagR1, bfllDagR2] : List (Fin bfllDagWitnessInst.sets.length)).take 0 = [] := rfl
    have ht1 : ([bfllDagR1, bfllDagR2] : List (Fin bfllDagWitnessInst.sets.length)).take 1 =
      [bfllDagR1] := rfl
    rw [ht0, ht1, hcov_nil, hcov_1, hcov_12]
    norm_num
  have hu012 : orDagSeqUtility bfllDagWitnessInst (1 / 10) 100 1 [bfllDagR0, bfllDagR1, bfllDagR2] =
      4460931 / 100000 := by
    unfold orDagSeqUtility
    have hlen : ([bfllDagR0, bfllDagR1, bfllDagR2] :
      List (Fin bfllDagWitnessInst.sets.length)).length = 3 := rfl
    rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    have ht0 : ([bfllDagR0, bfllDagR1, bfllDagR2] :
      List (Fin bfllDagWitnessInst.sets.length)).take 0 = [] := rfl
    have ht1 : ([bfllDagR0, bfllDagR1, bfllDagR2] :
      List (Fin bfllDagWitnessInst.sets.length)).take 1 = [bfllDagR0] := rfl
    have ht2 : ([bfllDagR0, bfllDagR1, bfllDagR2] :
      List (Fin bfllDagWitnessInst.sets.length)).take 2 = [bfllDagR0, bfllDagR1] := rfl
    rw [ht0, ht1, ht2, hcov_nil, hcov_0, hcov_01, hcov_012]
    norm_num
  have hall0 : ∀ tail : List (Fin bfllDagWitnessInst.sets.length),
      orDagSeqUtility bfllDagWitnessInst (1 / 10) 100 1 (bfllDagR0 :: tail) < 451269 / 10000 := by
    intro tail
    unfold orDagSeqUtility
    have hcov_le6 : ∀ s : List (Fin bfllDagWitnessInst.sets.length),
        bfllDagWitnessInst.covCount s ≤ 6 := fun s => by
      unfold MaxKCoverInst.covCount
      exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact le_refl 6)
    have hcov_0x_le5 : ∀ x : Fin bfllDagWitnessInst.sets.length,
        bfllDagWitnessInst.covCount [bfllDagR0, x] ≤ 5 := by
      intro x
      have hx : x = bfllDagR0 ∨ x = bfllDagR1 ∨ x = bfllDagR2 := by
        rcases x with ⟨v, hv⟩
        have hv3 : v < 3 := hv
        have hdisj : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases hdisj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hx with rfl | rfl | rfl <;> decide
    cases tail with
    | nil =>
        have hlen : ([bfllDagR0] : List (Fin bfllDagWitnessInst.sets.length)).length = 1 := rfl
        rw [hlen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have ht0 : ([bfllDagR0] : List (Fin bfllDagWitnessInst.sets.length)).take 0 = [] := rfl
        rw [ht0, hcov_nil, hcov_0]; norm_num
    | cons x rest =>
        cases rest with
        | nil =>
            have hcov_0x : bfllDagWitnessInst.covCount [bfllDagR0, x] ≤ 5 := hcov_0x_le5 x
            have hpow : ((9 / 10 : ℝ) ^ 5) ≤
                (1 - 1 / 10 : ℝ) ^ bfllDagWitnessInst.covCount [bfllDagR0, x] := by
              have h9 : (1 - 1 / 10 : ℝ) = 9 / 10 := by norm_num
              rw [h9]
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hcov_0x
            have hlen : ([bfllDagR0, x] : List (Fin bfllDagWitnessInst.sets.length)).length = 2 := rfl
            rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
            have ht0 : ([bfllDagR0, x] : List (Fin bfllDagWitnessInst.sets.length)).take 0 = [] := rfl
            have ht1 : ([bfllDagR0, x] : List (Fin bfllDagWitnessInst.sets.length)).take 1 =
              [bfllDagR0] := rfl
            rw [ht0, ht1, hcov_nil, hcov_0]
            linarith [show (100 : ℝ) * (1 - (9 / 10) ^ 5) -
              (1 * (1 - 1 / 10) ^ 0 + 1 * (1 - 1 / 10) ^ 4) < 451269 / 10000 by norm_num]
        | cons y rest' =>
            have hcov_0x : bfllDagWitnessInst.covCount [bfllDagR0, x] ≤ 5 := hcov_0x_le5 x
            have hcov_all : bfllDagWitnessInst.covCount (bfllDagR0 :: x :: y :: rest') ≤ 6 :=
              hcov_le6 _
            have hpow_top : ((9 / 10 : ℝ) ^ 6) ≤
                (1 - 1 / 10 : ℝ) ^ bfllDagWitnessInst.covCount (bfllDagR0 :: x :: y :: rest') := by
              have h9 : (1 - 1 / 10 : ℝ) = 9 / 10 := by norm_num
              rw [h9]
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hcov_all
            have hpow_2 : ((9 / 10 : ℝ) ^ 5) ≤
                (1 - 1 / 10 : ℝ) ^ bfllDagWitnessInst.covCount [bfllDagR0, x] := by
              have h9 : (1 - 1 / 10 : ℝ) = 9 / 10 := by norm_num
              rw [h9]
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hcov_0x
            have hlen3 : 3 ≤ (bfllDagR0 :: x :: y :: rest').length := by simp
            have hsub3 : Finset.range 3 ⊆ Finset.range (bfllDagR0 :: x :: y :: rest').length :=
              Finset.range_mono hlen3
            have hcost_ge :
                ∑ a ∈ Finset.range 3,
                  (1 : ℝ) * (1 - 1 / 10) ^
                    bfllDagWitnessInst.covCount ((bfllDagR0 :: x :: y :: rest').take a) ≤
                ∑ a ∈ Finset.range (bfllDagR0 :: x :: y :: rest').length,
                  (1 : ℝ) * (1 - 1 / 10) ^
                    bfllDagWitnessInst.covCount ((bfllDagR0 :: x :: y :: rest').take a) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun a _ _ =>
                mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
            have h3_eval :
                ∑ a ∈ Finset.range 3,
                  (1 : ℝ) * (1 - 1 / 10) ^
                    bfllDagWitnessInst.covCount ((bfllDagR0 :: x :: y :: rest').take a) =
                (1 : ℝ) * (1 - 1 / 10) ^ 0 + (1 : ℝ) * (1 - 1 / 10) ^ 4 +
                (1 : ℝ) * (1 - 1 / 10) ^ bfllDagWitnessInst.covCount [bfllDagR0, x] := by
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
                Finset.sum_range_zero, zero_add]
              have ht0 : (bfllDagR0 :: x :: y :: rest').take 0 = [] := rfl
              have ht1 : (bfllDagR0 :: x :: y :: rest').take 1 = [bfllDagR0] := rfl
              have ht2 : (bfllDagR0 :: x :: y :: rest').take 2 = [bfllDagR0, x] := rfl
              rw [ht0, ht1, ht2, hcov_nil, hcov_0]
            linarith [show (100 : ℝ) * (1 - (9 / 10) ^ 6) -
              ((1 : ℝ) * (1 - 1 / 10) ^ 0 + (1 : ℝ) * (1 - 1 / 10) ^ 4 + (9 / 10) ^ 5) <
              451269 / 10000 by norm_num]
  exact ⟨hσ4, hσ3, by norm_num, hu12, hu012, by norm_num, hall0⟩

/-! ### Exact Nonlinear OR-DAG APX-Hardness Reduction from Balanced `MaxKCoverInst` -/

/-- Elementary Bernoulli upper bound: `1 - (1 - p)^m ≤ m * p` for `0 ≤ p ≤ 1`. -/
theorem one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    1 - (1 - p) ^ m ≤ (m : ℝ) * p := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have hpow_le : (1 - p) ^ m ≤ 1 := pow_le_one₀ h1p (by linarith)
      nlinarith

/-- Elementary second-order Bernoulli lower bound:
`m * p - (m * p)^2 / 2 ≤ 1 - (1 - p)^m` for `0 ≤ p ≤ 1`. -/
theorem one_sub_pow_ge_linear_sub_quad {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    (m : ℝ) * p - ((m : ℝ) * p) ^ 2 / 2 ≤ 1 - (1 - p) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ (1 - p) m, Nat.cast_succ]
      have hlin := one_sub_pow_le_mul hp0 hp1 m
      have hpm : p * (1 - (m : ℝ) * p) ≤ p * (1 - p) ^ m :=
        mul_le_mul_of_nonneg_left (by linarith) hp0
      have hp2_nn : 0 ≤ p ^ 2 := sq_nonneg p
      nlinarith

/-- A `MaxKCoverInst` is **balanced** for budget `K` if every set covers at most a `1 / K` fraction
of the universe (`K * |S_idx| ≤ N`). -/
def isBalancedMaxKCover (I : MaxKCoverInst) (K : ℕ) : Prop :=
  ∀ idx : Fin I.sets.length, K * (I.sets[idx.1]).card ≤ I.numElems

/-- On a balanced `MaxKCoverInst`, any `t` sets cover at most `t * N / K` elements
(`K * covCount seq ≤ seq.length * N`). -/
theorem covCount_le_of_balanced {I : MaxKCoverInst} {K : ℕ}
    (hbal : isBalancedMaxKCover I K) (seq : List (Fin I.sets.length)) :
    K * I.covCount seq ≤ seq.length * I.numElems := by
  have hsub : I.covCount seq ≤ (seq.map fun idx => (I.sets[idx.1]).card).sum := by
    induction seq with
    | nil =>
        unfold MaxKCoverInst.covCount
        simp only [List.not_mem_nil, false_and, exists_false, Finset.filter_false,
          Finset.card_empty, List.map_nil, List.sum_nil, le_refl]
    | cons idx rest ih =>
        unfold MaxKCoverInst.covCount at ih ⊢
        have hun :
            (Finset.univ.filter fun e : Fin I.numElems => ∃ j ∈ idx :: rest, e ∈ I.sets[j.1]) ⊆
            I.sets[idx.1] ∪
            (Finset.univ.filter fun e : Fin I.numElems => ∃ j ∈ rest, e ∈ I.sets[j.1]) := by
          intro e he
          rw [Finset.mem_union]
          rcases (Finset.mem_filter.mp he).2 with ⟨j, hj, hej⟩
          rcases List.mem_cons.mp hj with rfl | hjr
          · exact Or.inl hej
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ e, j, hjr, hej⟩)
        exact (Finset.card_le_card hun).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _))
  have hsum_le : ∀ s : List (Fin I.sets.length),
      K * (s.map fun idx => (I.sets[idx.1]).card).sum ≤ s.length * I.numElems := by
    intro s
    induction s with
    | nil => simp
    | cons idx rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.add_mul,
          one_mul]
        rw [Nat.add_comm (rest.length * I.numElems)]
        exact Nat.add_le_add (hbal idx) ih
  exact (Nat.mul_le_mul_left K hsub).trans (hsum_le seq)

/-- **Hypercube Partition Cell Cardinality (`feigeHypercubePartSystem_cell_card`):**
Every partition cell of `feigeHypercubePartSystem R d` has exact size `d ^ (R - 1)`, satisfying
`d * |part β i| = d ^ R`. -/
theorem feigeHypercubePartSystem_cell_card (R d : ℕ) (hR : 1 ≤ R) (hd : 2 ≤ d)
    (β : Fin R) (i : Fin d) :
    d * ((feigeHypercubePartSystem R d hR hd).part β i).card = d ^ R := by
  let eqU : (Fin R → Fin d) ≃ Fin (d ^ R) :=
    (Fintype.equivFin (Fin R → Fin d)).trans (finCongr (by simp))
  have hdisj : Pairwise fun j₁ j₂ : Fin d =>
      Disjoint ((feigeHypercubePartSystem R d hR hd).part β j₁)
        ((feigeHypercubePartSystem R d hR hd).part β j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    change x ∈ (Finset.univ.filter fun y : Fin R → Fin d => y β = j₁).image eqU at hx1
    change x ∈ (Finset.univ.filter fun y : Fin R → Fin d => y β = j₂).image eqU at hx2
    rcases Finset.mem_image.mp hx1 with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨y₂, hy₂, heq⟩
    have hy : y₁ = y₂ := eqU.injective heq.symm
    subst hy
    exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
  -- By symmetry of `gadgetSet β i`, all `d` slices `i ∈ Fin d` have equal cardinality.
  have hsame : ∀ j : Fin d,
      ((feigeHypercubePartSystem R d hR hd).part β j).card =
      ((feigeHypercubePartSystem R d hR hd).part β i).card := by
    intro j
    have h1 : ∀ k : Fin d,
        ((feigeHypercubePartSystem R d hR hd).part β k).card =
        (Finset.univ.filter fun y : Fin R → Fin d => y β = k).card := by
      intro k
      change ((Finset.univ.filter fun y : Fin R → Fin d => y β = k).image eqU).card = _
      exact Finset.card_image_of_injective _ eqU.injective
    rw [h1 j, h1 i]
    refine Finset.card_bij (fun y _ => Function.update y β i) ?_ ?_ ?_
    · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self β i y⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      funext r
      by_cases hrb : r = β
      · subst hrb
        have h1' : y₁ r = j := (Finset.mem_filter.mp hy₁).2
        have h2' : y₂ r = j := (Finset.mem_filter.mp hy₂).2
        exact h1'.trans h2'.symm
      · have h := congrFun heq r
        rw [Function.update_of_ne hrb, Function.update_of_ne hrb] at h
        exact h
    · intro z hz
      refine ⟨Function.update z β j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self β j z⟩, ?_⟩
      ext r
      by_cases hrb : r = β
      · subst hrb; simp [(Finset.mem_filter.mp hz).2]
      · simp [Function.update_of_ne hrb]
  have hunion : Finset.univ.biUnion (fun j : Fin d => (feigeHypercubePartSystem R d hR hd).part β j) =
      Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact (feigeHypercubePartSystem R d hR hd).covers_all β x
  have hsum : (∑ j : Fin d, ((feigeHypercubePartSystem R d hR hd).part β j).card) = d ^ R := by
    rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne => hdisj hne), hunion, Finset.card_univ,
      Fintype.card_fin]
  have hsum_eq : (∑ j : Fin d, ((feigeHypercubePartSystem R d hR hd).part β j).card) =
      d * ((feigeHypercubePartSystem R d hR hd).part β i).card := by
    calc ∑ j : Fin d, ((feigeHypercubePartSystem R d hR hd).part β j).card
        = ∑ _j : Fin d, ((feigeHypercubePartSystem R d hR hd).part β i).card :=
          Finset.sum_congr rfl fun j _ => hsame j
      _ = d * ((feigeHypercubePartSystem R d hR hd).part β i).card := by simp
  omega

/-- **`feigeMaxKCover` Balance Theorem (`feigeMaxKCover_balanced`):**
Whenever a `FeigeKProverPartSystem` satisfies `G.degB * |P.part β i| ≤ M` (as satisfied with
equality by `feigeHypercubePartSystem`), the induced Max-`k`-Cover instance `feigeMaxKCover G P` is
balanced for `K = G.numA`: every set has size at most `N / K`. -/
theorem feigeMaxKCover_balanced (G : PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.BipartiteProjInstance)
    {M : ℕ} (P : FeigeKProverPartSystem G.alphaB G.degB M)
    (hcell : ∀ β i, G.degB * (P.part β i).card ≤ M) :
    isBalancedMaxKCover (feigeMaxKCover G P) G.numA := by
  intro idx
  have hlen : (feigeMaxKCover G P).sets.length = G.numA * G.alphaA := by
    dsimp [feigeMaxKCover]; simp
  have hidx_lt : idx.1 < G.numA * G.alphaA := hlen ▸ idx.2
  let p := finProdFinEquiv.symm ⟨idx.1, hidx_lt⟩
  let edges : Finset (Fin G.numB × Fin G.degB) :=
    Finset.univ.filter fun bi => G.nbrsB bi.1 bi.2 = p.1
  have hedges_card : edges.card = G.degA := G.hdegA p.1
  have hcard_le :
      ((feigeMaxKCover G P).sets[idx.1]).card ≤
      ∑ bi ∈ edges, (P.part (G.proj bi.1 bi.2 p.2) bi.2).card := by
    let blk (bi : Fin G.numB × Fin G.degB) : Finset (Fin (feigeMaxKCover G P).numElems) :=
      (P.part (G.proj bi.1 bi.2 p.2) bi.2).image fun x =>
        let e' := finProdFinEquiv (bi.1, x)
        ⟨e'.1, e'.2⟩
    have hsub : (feigeMaxKCover G P).sets[idx.1] ⊆ edges.biUnion blk := by
      intro e he
      let L := (List.finRange (G.numA * G.alphaA)).map
        (fun idx' : Fin (G.numA * G.alphaA) =>
          let p' := finProdFinEquiv.symm idx'
          Finset.univ.filter fun e' : Fin (G.numB * M) =>
            let q := finProdFinEquiv.symm e'
            ∃ i : Fin G.degB, G.nbrsB q.1 i = p'.1 ∧ q.2 ∈ P.part (G.proj q.1 i p'.2) i)
      have hL : L.length = G.numA * G.alphaA := by simp [L]
      have he' : (⟨e.1, e.2⟩ : Fin (G.numB * M)) ∈ L[idx.1]'(by rw [hL]; exact hidx_lt) := he
      simp only [L, List.getElem_map, List.getElem_finRange, Finset.mem_filter,
        Finset.mem_univ, true_and] at he'
      set q := finProdFinEquiv.symm (⟨e.1, e.2⟩ : Fin (G.numB * M))
      rcases he' with ⟨i, hnbr, hpart⟩
      rw [Finset.mem_biUnion]
      refine ⟨(q.1, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnbr⟩, ?_⟩
      rw [Finset.mem_image]
      refine ⟨q.2, hpart, ?_⟩
      ext
      have hinv := finProdFinEquiv.apply_symm_apply (⟨e.1, e.2⟩ : Fin (G.numB * M))
      exact congrArg Fin.val hinv
    calc ((feigeMaxKCover G P).sets[idx.1]).card
        ≤ (edges.biUnion blk).card := Finset.card_le_card hsub
      _ ≤ ∑ bi ∈ edges, (blk bi).card := Finset.card_biUnion_le
      _ ≤ ∑ bi ∈ edges, (P.part (G.proj bi.1 bi.2 p.2) bi.2).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have hmul_degB :
      G.degB * ((feigeMaxKCover G P).sets[idx.1]).card ≤ G.degA * M := by
    calc G.degB * ((feigeMaxKCover G P).sets[idx.1]).card
        ≤ G.degB * ∑ bi ∈ edges, (P.part (G.proj bi.1 bi.2 p.2) bi.2).card :=
          Nat.mul_le_mul_left G.degB hcard_le
      _ = ∑ bi ∈ edges, G.degB * (P.part (G.proj bi.1 bi.2 p.2) bi.2).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _bi ∈ edges, M := Finset.sum_le_sum fun bi _ => hcell _ _
      _ = edges.card * M := by simp
      _ = G.degA * M := by rw [hedges_card]
  have hdegB_pos : 0 < G.degB := lt_of_lt_of_le (by decide : 0 < 2) G.hdeg
  have hmul :
      G.degB * (G.numA * ((feigeMaxKCover G P).sets[idx.1]).card) ≤
      G.degB * (feigeMaxKCover G P).numElems := by
    have hnum : (feigeMaxKCover G P).numElems = G.numB * M := rfl
    conv_rhs => rw [hnum]
    calc G.degB * (G.numA * ((feigeMaxKCover G P).sets[idx.1]).card)
        = G.numA * (G.degB * ((feigeMaxKCover G P).sets[idx.1]).card) := by ring
      _ ≤ G.numA * (G.degA * M) := Nat.mul_le_mul_left G.numA hmul_degB
      _ = (G.numA * G.degA) * M := by ring
      _ = (G.numB * G.degB) * M := by rw [G.edge_count]
      _ = G.degB * (G.numB * M) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hdegB_pos

/-- Exact canonical OR-DAG Pandora reduction parameters `(p, V)` from `(N, K, γ)`:
`p := (1 - γ) / (8 * (K + 1) * N)`, `α := 1 + 1 / (K * (1 - γ))`, `V := K * α / (N * p)`. -/
noncomputable def bfllRedProb (N K : ℕ) (γ : ℝ) : ℝ :=
  (1 - γ) / (8 * ((K : ℝ) + 1) * (N : ℝ))

/-- Canonical leaf reward `V` paired with `bfllRedProb N K γ`. -/
noncomputable def bfllRedReward (N K : ℕ) (γ : ℝ) : ℝ :=
  ((K : ℝ) * (1 + 1 / ((K : ℝ) * (1 - γ)))) / ((N : ℝ) * bfllRedProb N K γ)

/-- **BFLL '20/'23 OR-DAG Completeness (`bfll_or_dag_completeness`):**
If `I.HasCovGe K I.numElems` (`100%` covered by `≤ K` sets), then opening that covering sequence
in the two-layer OR-DAG achieves exact nonlinear utility at least `1 / (1 - γ) - 1 / 16`. -/
theorem bfll_or_dag_completeness {I : MaxKCoverInst} {K : ℕ} {γ : ℝ}
    (hN : 1 ≤ I.numElems) (hK : 1 ≤ K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hYES : I.HasCovGe K (I.numElems : ℝ)) :
    ∃ seq : List (Fin I.sets.length),
      seq.length ≤ K ∧
      1 / (1 - γ) - 1 / 16 ≤
        orDagSeqUtility I (bfllRedProb I.numElems K γ) (bfllRedReward I.numElems K γ) 1 seq := by
  obtain ⟨seq, hlen, hcov⟩ := hYES
  refine ⟨seq, hlen, ?_⟩
  have hNpos : (0 : ℝ) < (I.numElems : ℝ) := by exact_mod_cast hN
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set p := bfllRedProb I.numElems K γ
  set V := bfllRedReward I.numElems K γ
  have hNp : (I.numElems : ℝ) * p = (1 - γ) / (8 * ((K : ℝ) + 1)) := by
    dsimp only [p, bfllRedProb]
    field_simp [hNpos.ne', (show (K : ℝ) + 1 ≠ 0 by linarith)]
  have hp0 : 0 ≤ p := by
    dsimp only [p, bfllRedProb]; positivity
  have hp1 : p ≤ 1 := by
    have h1 : (I.numElems : ℝ) * p ≤ 1 := by
      rw [hNp]
      rw [div_le_one (by positivity)]
      linarith
    have hN1 : (1 : ℝ) ≤ (I.numElems : ℝ) := by exact_mod_cast hN
    nlinarith
  have hcov_eq : I.covCount seq = I.numElems := by
    have hle : I.covCount seq ≤ I.numElems := by
      unfold MaxKCoverInst.covCount
      exact (Finset.card_le_univ _).trans (by simp)
    have hge : I.numElems ≤ I.covCount seq := by exact_mod_cast hcov
    omega
  have hVnn : 0 ≤ V := by
    dsimp only [V, bfllRedReward]
    rw [hNp]; positivity
  have hVNp : V * ((I.numElems : ℝ) * p) = (K : ℝ) + 1 / (1 - γ) := by
    dsimp only [V, bfllRedReward]
    have hNp_pos : 0 < (I.numElems : ℝ) * p := by rw [hNp]; positivity
    rw [div_mul_cancel₀ _ hNp_pos.ne']
    field_simp [hKpos.ne', h1γ.ne']
  have hrew : V * ((I.numElems : ℝ) * p - ((I.numElems : ℝ) * p) ^ 2 / 2) ≤
      V * (1 - (1 - p) ^ I.covCount seq) := by
    rw [hcov_eq]
    exact mul_le_mul_of_nonneg_left (one_sub_pow_ge_linear_sub_quad hp0 hp1 I.numElems) hVnn
  have hcost : ∑ a ∈ Finset.range seq.length, (1 : ℝ) * (1 - p) ^ I.covCount (seq.take a) ≤
      (K : ℝ) := by
    have h1 : ∑ a ∈ Finset.range seq.length, (1 : ℝ) * (1 - p) ^ I.covCount (seq.take a) ≤
        ∑ _a ∈ Finset.range seq.length, (1 : ℝ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [one_mul]
      exact pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)
    have hlen_r : (seq.length : ℝ) ≤ (K : ℝ) := by exact_mod_cast hlen
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    exact h1.trans hlen_r
  have herr : (V * ((I.numElems : ℝ) * p)) * ((I.numElems : ℝ) * p) / 2 ≤ 1 / 16 := by
    rw [hVNp, hNp]
    have hK_le : (K : ℝ) + 1 / (1 - γ) ≤ ((K : ℝ) + 1) / (1 - γ) := by
      rw [le_div_iff₀ h1γ]
      have hmul : ((K : ℝ) + 1 / (1 - γ)) * (1 - γ) = (K : ℝ) * (1 - γ) + 1 := by
        field_simp [h1γ.ne']
      rw [hmul]
      nlinarith
    have h1 : ((K : ℝ) + 1 / (1 - γ)) * ((1 - γ) / (8 * ((K : ℝ) + 1))) ≤
        (((K : ℝ) + 1) / (1 - γ)) * ((1 - γ) / (8 * ((K : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_right hK_le (by positivity)
    have h2 : (((K : ℝ) + 1) / (1 - γ)) * ((1 - γ) / (8 * ((K : ℝ) + 1))) = 1 / 8 := by
      field_simp [h1γ.ne', (show (K : ℝ) + 1 ≠ 0 by linarith)]
    linarith
  unfold orDagSeqUtility
  have hring : V * ((I.numElems : ℝ) * p - ((I.numElems : ℝ) * p) ^ 2 / 2) =
      V * ((I.numElems : ℝ) * p) - (V * ((I.numElems : ℝ) * p)) * ((I.numElems : ℝ) * p) / 2 := by
    ring
  linarith

/-- **BFLL '20/'23 OR-DAG Quantitative APX-Soundness (`bfll_or_dag_apx_soundness`):**
If `I` is balanced (`K * |S_idx| ≤ N`) and every `≤ K`-set family covers at most `γ * N` elements,
then **every** root sequence `seq` of **arbitrary length** `t ∈ ℕ` earns exact nonlinear OR-DAG
utility at most `γ / (1 - γ) + 1 / 8`. -/
theorem bfll_or_dag_apx_soundness {I : MaxKCoverInst} {K : ℕ} {γ : ℝ}
    (hN : 1 ≤ I.numElems) (hK : 1 ≤ K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hbal : isBalancedMaxKCover I K)
    (hNO : ∀ C : List (Fin I.sets.length), C.length ≤ K → (I.covCount C : ℝ) ≤ γ * (I.numElems : ℝ)) :
    ∀ seq : List (Fin I.sets.length),
      orDagSeqUtility I (bfllRedProb I.numElems K γ) (bfllRedReward I.numElems K γ) 1 seq ≤
        γ / (1 - γ) + 1 / 8 := by
  intro seq
  have hNpos : (0 : ℝ) < (I.numElems : ℝ) := by exact_mod_cast hN
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set p := bfllRedProb I.numElems K γ
  set V := bfllRedReward I.numElems K γ
  have hNp : (I.numElems : ℝ) * p = (1 - γ) / (8 * ((K : ℝ) + 1)) := by
    dsimp only [p, bfllRedProb]
    field_simp [hNpos.ne', (show (K : ℝ) + 1 ≠ 0 by linarith)]
  have hp0 : 0 ≤ p := by dsimp only [p, bfllRedProb]; positivity
  have hp1 : p ≤ 1 := by
    have h1 : (I.numElems : ℝ) * p ≤ 1 := by
      rw [hNp, div_le_one (by positivity)]; linarith
    have hN1 : (1 : ℝ) ≤ (I.numElems : ℝ) := by exact_mod_cast hN
    nlinarith
  have hVnn : 0 ≤ V := by dsimp only [V, bfllRedReward]; rw [hNp]; positivity
  have hVNp : V * ((I.numElems : ℝ) * p) = (K : ℝ) + 1 / (1 - γ) := by
    dsimp only [V, bfllRedReward]
    have hNp_pos : 0 < (I.numElems : ℝ) * p := by rw [hNp]; positivity
    rw [div_mul_cancel₀ _ hNp_pos.ne']
    field_simp [hKpos.ne', h1γ.ne']
  have hVp : V * p = ((K : ℝ) + 1 / (1 - γ)) / (I.numElems : ℝ) := by
    rw [eq_div_iff hNpos.ne']
    linarith [hVNp]
  have hrew_ub : V * (1 - (1 - p) ^ I.covCount seq) ≤ V * ((I.covCount seq : ℝ) * p) :=
    mul_le_mul_of_nonneg_left (one_sub_pow_le_mul hp0 hp1 (I.covCount seq)) hVnn
  have hterm_lb : ∀ a : ℕ, 1 - (I.numElems : ℝ) * p ≤ (1 - p) ^ I.covCount (seq.take a) := by
    intro a
    have hcov_le : I.covCount (seq.take a) ≤ I.numElems := by
      unfold MaxKCoverInst.covCount
      exact (Finset.card_le_univ _).trans (by simp)
    have hcov_r : (I.covCount (seq.take a) : ℝ) ≤ (I.numElems : ℝ) := by exact_mod_cast hcov_le
    have h1 := one_sub_pow_le_mul hp0 hp1 (I.covCount (seq.take a))
    have h2 : (I.covCount (seq.take a) : ℝ) * p ≤ (I.numElems : ℝ) * p :=
      mul_le_mul_of_nonneg_right hcov_r hp0
    linarith
  unfold orDagSeqUtility
  by_cases ht : seq.length ≤ K
  · -- Case 1: `seq.length ≤ K`. Use BOTH `covCount seq ≤ γ * N` AND `K * covCount seq ≤ t * N`.
    have hcov_γ : (I.covCount seq : ℝ) ≤ γ * (I.numElems : ℝ) := hNO seq ht
    have hcov_bal : (K : ℝ) * (I.covCount seq : ℝ) ≤ (seq.length : ℝ) * (I.numElems : ℝ) := by
      exact_mod_cast covCount_le_of_balanced hbal seq
    have hcost_lb : (seq.length : ℝ) * (1 - (I.numElems : ℝ) * p) ≤
        ∑ a ∈ Finset.range seq.length, (1 : ℝ) * (1 - p) ^ I.covCount (seq.take a) := by
      calc (seq.length : ℝ) * (1 - (I.numElems : ℝ) * p)
          = ∑ _a ∈ Finset.range seq.length, (1 - (I.numElems : ℝ) * p) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ a ∈ Finset.range seq.length, (1 : ℝ) * (1 - p) ^ I.covCount (seq.take a) :=
            Finset.sum_le_sum fun a _ => by rw [one_mul]; exact hterm_lb a
    have hVp_cov : V * ((I.covCount seq : ℝ) * p) =
        ((K : ℝ) * (I.covCount seq : ℝ)) / (I.numElems : ℝ) +
        ((I.covCount seq : ℝ) / (I.numElems : ℝ)) / (1 - γ) := by
      have h1 : V * ((I.covCount seq : ℝ) * p) = (V * p) * (I.covCount seq : ℝ) := by ring
      rw [h1, hVp]
      field_simp [hNpos.ne', h1γ.ne']
    have hterm1 : ((K : ℝ) * (I.covCount seq : ℝ)) / (I.numElems : ℝ) ≤ (seq.length : ℝ) := by
      rw [div_le_iff₀ hNpos]; exact hcov_bal
    have hterm2 : ((I.covCount seq : ℝ) / (I.numElems : ℝ)) / (1 - γ) ≤ γ / (1 - γ) := by
      refine div_le_div_of_nonneg_right ?_ h1γ.le
      rw [div_le_iff₀ hNpos]; exact hcov_γ
    have herr : (seq.length : ℝ) * ((I.numElems : ℝ) * p) ≤ 1 / 8 := by
      rw [hNp]
      have ht_r : (seq.length : ℝ) ≤ (K : ℝ) + 1 := by
        have : (seq.length : ℝ) ≤ (K : ℝ) := by exact_mod_cast ht
        linarith
      have h1 : (seq.length : ℝ) * ((1 - γ) / (8 * ((K : ℝ) + 1))) ≤
          ((K : ℝ) + 1) * ((1 - γ) / (8 * ((K : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right ht_r (by positivity)
      have h2 : ((K : ℝ) + 1) * ((1 - γ) / (8 * ((K : ℝ) + 1))) = (1 - γ) / 8 := by
        field_simp [(show (K : ℝ) + 1 ≠ 0 by linarith)]
      linarith
    linarith
  · -- Case 2: `seq.length ≥ K + 1`. The first `K + 1` root costs exceed `V * N * p - γ / (1 - γ)`.
    have hgeK1 : K + 1 ≤ seq.length := by omega
    have hcov_N : (I.covCount seq : ℝ) ≤ (I.numElems : ℝ) := by
      have : I.covCount seq ≤ I.numElems := by
        unfold MaxKCoverInst.covCount
        exact (Finset.card_le_univ _).trans (by simp)
      exact_mod_cast this
    have hrew_N : V * ((I.covCount seq : ℝ) * p) ≤ (K : ℝ) + 1 / (1 - γ) := by
      rw [← hVNp]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcov_N hp0) hVnn
    have hsub : Finset.range (K + 1) ⊆ Finset.range seq.length := Finset.range_mono hgeK1
    have hcost_lb : ((K : ℝ) + 1) * (1 - (I.numElems : ℝ) * p) ≤
        ∑ a ∈ Finset.range seq.length, (1 : ℝ) * (1 - p) ^ I.covCount (seq.take a) := by
      calc ((K : ℝ) + 1) * (1 - (I.numElems : ℝ) * p)
          = ∑ _a ∈ Finset.range (K + 1), (1 - (I.numElems : ℝ) * p) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        _ ≤ ∑ a ∈ Finset.range (K + 1), (1 : ℝ) * (1 - p) ^ I.covCount (seq.take a) :=
            Finset.sum_le_sum fun a _ => by rw [one_mul]; exact hterm_lb a
        _ ≤ ∑ a ∈ Finset.range seq.length, (1 : ℝ) * (1 - p) ^ I.covCount (seq.take a) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
              mul_nonneg zero_le_one (pow_nonneg (sub_nonneg.mpr hp1) _)
    have herr : ((K : ℝ) + 1) * ((I.numElems : ℝ) * p) = (1 - γ) / 8 := by
      rw [hNp]; field_simp [(show (K : ℝ) + 1 ≠ 0 by linarith)]
    have hident : 1 / (1 - γ) - 1 = γ / (1 - γ) := by field_simp [h1γ.ne']; ring
    linarith

/-- **BFLL '20/'23 Constant APX-Gap Theorem (`bfll_or_dag_apx_gap`):**
For every `γ ∈ [0, 1)`, the YES threshold `1 / (1 - γ) - 1 / 16` strictly exceeds the NO ceiling
`γ / (1 - γ) + 1 / 8` by a multiplicative constant factor strictly less than `1`:
`γ / (1 - γ) + 1 / 8 < ((3 * γ + 1) / 4) * (1 / (1 - γ) - 1 / 16)` with `(3 * γ + 1) / 4 < 1`. -/
theorem bfll_or_dag_apx_gap {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (3 * γ + 1) / 4 < 1 ∧
    0 < 1 / (1 - γ) - 1 / 16 ∧
    γ / (1 - γ) + 1 / 8 < ((3 * γ + 1) / 4) * (1 / (1 - γ) - 1 / 16) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hpos : 0 < 1 / (1 - γ) - 1 / 16 := by
    have hge1 : (1 : ℝ) ≤ 1 / (1 - γ) := by
      rw [le_div_iff₀ h1γ]; linarith
    linarith
  have hgap : γ / (1 - γ) + 1 / 8 < ((3 * γ + 1) / 4) * (1 / (1 - γ) - 1 / 16) := by
    have hdiff : ((3 * γ + 1) / 4) * (1 / (1 - γ) - 1 / 16) - (γ / (1 - γ) + 1 / 8) =
        (3 * (1 - γ) + 4) / 64 := by
      field_simp [h1γ.ne']
      ring
    linarith [show (0 : ℝ) < (3 * (1 - γ) + 4) / 64 by linarith]
  exact ⟨by linarith, hpos, hgap⟩

/-- A deterministic polynomial-time `BinaryMachine` `ρ`-gap decider for two-layer OR-DAG Precedence
Pandora's Box (parameterized by `γ`), distinguishing YES instances (`∃ seq, U ≥ 1/(1-γ) - 1/16`)
from NO instances (`∀ seq, U ≤ ρ * (1/(1-γ) - 1/16)`). -/
def PolyTimeOrDagPandoraGapDecider (C : MaxKCoverCodec) (γ ρ : ℝ) : Prop :=
  ∃ (p : BinaryMachine.Program) (c k : ℕ),
    ∀ (I : MaxKCoverInst) (K : ℕ),
      ((∃ seq : List (Fin I.sets.length),
          1 / (1 - γ) - 1 / 16 ≤
            orDagSeqUtility I (bfllRedProb I.numElems K γ) (bfllRedReward I.numElems K γ) 1 seq) →
        BinaryMachine.evaluate p (C.encode I ++ SATCertificate.unary K)
          (c * ((C.encode I ++ SATCertificate.unary K).length + 1) ^ k) = some true) ∧
      ((∀ seq : List (Fin I.sets.length),
          orDagSeqUtility I (bfllRedProb I.numElems K γ) (bfllRedReward I.numElems K γ) 1 seq ≤
            ρ * (1 / (1 - γ) - 1 / 16)) →
        BinaryMachine.evaluate p (C.encode I ++ SATCertificate.unary K)
          (c * ((C.encode I ++ SATCertificate.unary K).length + 1) ^ k) = some false)

/-- **Balanced Feige Projection-Game Reduction Interface (`BalancedFeigeProjGameReduction C ε`):**
Extends `FeigeProjGameReduction C ε` with the partition cell-size balance bound
`degB * |part β i| ≤ M` (satisfied identically by `feigeHypercubePartSystem`) and positivity of
`partSize` and `numA`. -/
structure BalancedFeigeProjGameReduction (C : MaxKCoverCodec) (ε : ℝ)
    extends FeigeProjGameReduction C ε where
  -- Every partition cell has size at most `M / degB`.
  cell_balanced : ∀ x β i,
    (projRed x).degB * ((partSys x).part β i).card ≤ partSize x
  -- Partition universe size is positive.
  partSize_pos : ∀ x, 1 ≤ partSize x
  -- Left vertex count `K = numA` is positive.
  numA_pos : ∀ x, 1 ≤ (projRed x).numA

/-- **BFLL '20/'23 Two-Layer OR-DAG Pandora Conditional `NP`/`APX`-Hardness Theorem
(`bfll_or_dag_pandora_apx_np_hard`):**
Under `P ≠ NP` (`¬ SATCertificate.InP SATCertificate.satWord`) and any
`BalancedFeigeProjGameReduction C ε` with `ε < Real.exp (-1)`, setting `γ := 1 - Real.exp (-1) + ε`,
no polynomial-time `BinaryMachine` can approximate two-layer OR-DAG Precedence Pandora's Box within
the constant factor `ρ = (3 * γ + 1) / 4 < 1`. -/
theorem bfll_or_dag_pandora_apx_np_hard (C : MaxKCoverCodec)
    (hPneNP : ¬ SATCertificate.InP SATCertificate.satWord)
    {ε : ℝ} (hε_lt : ε < Real.exp (-1))
    (hRed : Nonempty (BalancedFeigeProjGameReduction C ε)) :
    let γ := 1 - Real.exp (-1) + ε
    (3 * γ + 1) / 4 < 1 ∧
    ¬ PolyTimeOrDagPandoraGapDecider C γ ((3 * γ + 1) / 4) := by
  obtain ⟨red⟩ := hRed
  set γ := 1 - Real.exp (-1) + ε
  have hγ0 : 0 ≤ γ := by
    have hexp_le : Real.exp (-1) ≤ 1 := by
      have h := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num)
      rwa [Real.exp_zero] at h
    linarith [red.hε]
  have hγ1 : γ < 1 := by linarith
  have hgap := bfll_or_dag_apx_gap hγ0 hγ1
  refine ⟨hgap.1, fun ⟨p, c, k, hp⟩ => ?_⟩
  have hdec : ∀ x : List Bool,
      BinaryMachine.evaluate p
        (C.encode (feigeMaxKCover (red.projRed x) (red.partSys x)) ++
          SATCertificate.unary (red.projRed x).numA)
        (c * ((C.encode (feigeMaxKCover (red.projRed x) (red.partSys x)) ++
          SATCertificate.unary (red.projRed x).numA).length + 1) ^ k) =
        some (SATCertificate.satWord x) := by
    intro x
    set I := feigeMaxKCover (red.projRed x) (red.partSys x)
    set K := (red.projRed x).numA
    have hN : 1 ≤ I.numElems := Nat.mul_pos (red.projRed x).hB (red.partSize_pos x)
    have hK : 1 ≤ K := red.numA_pos x
    have hbal : isBalancedMaxKCover I K := feigeMaxKCover_balanced (red.projRed x) (red.partSys x)
      (red.cell_balanced x)
    have hcase := hp I K
    cases hsat : SATCertificate.satWord x with
    | true =>
        have hYES := feigeMaxKCover_complete (red.projRed x) (red.partSys x) (red.complete x hsat)
        obtain ⟨seq, _, hseq⟩ := bfll_or_dag_completeness hN hK hγ0 hγ1 hYES
        exact hcase.1 ⟨seq, hseq⟩
    | false =>
        have hNO : ∀ C_cov : List (Fin I.sets.length), C_cov.length ≤ K →
            (I.covCount C_cov : ℝ) ≤ γ * (I.numElems : ℝ) := by
          intro C_cov hC_len
          have hs := feigeMaxKCover_sound (red.projRed x) (red.partSys x) red.hlist
            red.hη0 red.hη_lt (red.sound x hsat) hC_len
          have hbd := feige_threshold_epsilon_bound (red.partSys x).hdelta0 (red.partSys x).hdelta1
            red.hη0 red.hη_lt (red.projRed x).hdeg (red.hgap_cond x)
          exact le_trans hs (mul_le_mul_of_nonneg_right hbd (Nat.cast_nonneg I.numElems))
        refine hcase.2 fun seq => ?_
        exact le_trans (bfll_or_dag_apx_soundness hN hK hγ0 hγ1 hbal hNO seq) hgap.2.2.le
  -- Compose `red.polyTimePacket` with `p` via `PNP.HeytingFPBinaryBridge` to contradict `hPneNP`.
  let f := fun x : List Bool =>
    C.encode (feigeMaxKCover (red.projRed x) (red.partSys x)) ++
      SATCertificate.unary (red.projRed x).numA
  let fcw : List Bool → List Bool := fun _ => List.replicate c true
  have hfcw : PNP.HeytingFPBinaryBridge.BMPolyTimeFn fcw :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_const (List.replicate c true)
  have hcode : PNP.HeytingFPBinaryBridge.BMPolyTimeFn
      (fun _ => PNP.HeytingFPBinaryBridge.encBMProg p) :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_const (PNP.HeytingFPBinaryBridge.encBMProg p)
  have heval : PNP.HeytingFPBinaryBridge.BMPolyTimeFn
      (fun x => PNP.HeytingFPBinaryBridge.evalBMCodeBounded (fcw x).length k
        (PNP.HeytingFPBinaryBridge.encBMProg p) (f x)) :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_evalBMCodeBounded hcode red.polyTimePacket hfcw k
  have hhead := PNP.HeytingFPBinaryBridge.bmPolyTimeFn_comp
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_headBit heval
  have hpt : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [SATCertificate.satWord x]) := by
    refine hhead.of_eq fun x => ?_
    have hlen_fcw : (fcw x).length = c := List.length_replicate
    rw [hlen_fcw, PNP.HeytingFPBinaryBridge.evalBMCodeBounded_eq]
    obtain ⟨t, ht, final, hexec, hhalt⟩ :=
      (BinaryMachine.evaluate_spec p (f x) (c * ((f x).length + 1) ^ k)
        (SATCertificate.satWord x)).mp (hdec x)
    have hrun : BinaryMachine.evaluate p (f x) ((c + 1) * ((f x).length + 1) ^ k) =
        some (SATCertificate.satWord x) :=
      (BinaryMachine.evaluate_spec p (f x) ((c + 1) * ((f x).length + 1) ^ k)
        (SATCertificate.satWord x)).mpr
        ⟨t, ht.trans (Nat.mul_le_mul_right _ (Nat.le_succ c)), final, hexec, hhalt⟩
    unfold BinaryMachine.evaluate BinaryMachine.haltOutput at hrun
    unfold PNP.HeytingFPBinaryBridge.evalTransducer
      PNP.HeytingFPBinaryBridge.haltWordOutput
      PNP.HeytingFPBinaryBridge.isHaltConfig
      PNP.HeytingFPBinaryBridge.tapeWord
    cases hl : BinaryMachine.lookup p
        (BinaryMachine.boundedRun p ((c + 1) * ((f x).length + 1) ^ k)
          (BinaryMachine.initial (f x))).1.1
        (BinaryMachine.boundedRun p ((c + 1) * ((f x).length + 1) ^ k)
          (BinaryMachine.initial (f x))).1.2.2.1 with
    | none => simp [hl] at hrun
    | some ins =>
        simp only [hl, Option.bind_some] at hrun
        by_cases ho : ins.2 = 0
        · simp only [ho, ↓reduceIte] at hrun
          simp only [ho, beq_self_eq_true, ↓reduceIte, Option.getD_some, hrun,
            PNP.HeytingFPBinaryBridge.readTapePrefix]
        · simp [ho] at hrun
  obtain ⟨w⟩ := hpt
  apply hPneNP
  refine ⟨w.prog, w.coeff, w.deg, fun x => ?_⟩
  have hs := w.spec x
  dsimp only [PNP.HeytingFPBinaryBridge.evalTransducer,
    PNP.HeytingFPBinaryBridge.haltWordOutput,
    PNP.HeytingFPBinaryBridge.isHaltConfig] at hs
  dsimp only [BinaryMachine.evaluate, BinaryMachine.haltOutput]
  set cfg := (BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
    (BinaryMachine.initial x)).1
  cases hl : BinaryMachine.lookup w.prog cfg.1 cfg.2.2.1 with
  | none => simp [hl] at hs
  | some ins =>
      simp only [hl, Option.bind_some] at hs ⊢
      by_cases ho : ins.2 = 0
      · simp only [ho, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs ⊢
        dsimp only [PNP.HeytingFPBinaryBridge.tapeWord] at hs
        cases hh : cfg.2.2.1 with
        | none => rw [hh] at hs; simp [PNP.HeytingFPBinaryBridge.readTapePrefix] at hs
        | some b =>
            rw [hh] at hs
            simp only [PNP.HeytingFPBinaryBridge.readTapePrefix, List.cons.injEq] at hs
            exact congrArg some hs.1
      · simp [ho] at hs

end BFLLOrDagHardness

/-! ## Section 3: Cross-Module `PoI`, Submodular-CRS, & Complexity-Barrier Bridge Atlas -/

section CrossModuleBridgeAtlas

/-- **Bridge 1 — Price of Information vs. Submodular Contention Resolution & `k`-Matroid Hardness
(`poi_vs_submodular_crs_matroid_bridge`):**
Conjunction unifying all four Price-of-Information modules with live submodular/CRS/hardness modules:
1. **`KWW '16` & `Singla '18`:** Dutch-auction search optimality (`4 > 15 / 4` witness), exact
   matroid `PoI(M) = 1` (`M(K_3)` witness `7 / 7 = 1`), strict `2`-matroid intersection gap on
   bipartite `P_4` (`23 / 22 > 1`), and `PoI ≤ k` on `k`-matroid intersections;
2. **`GJSS '19` & `EHLM '19`:** undiscounted terminating multi-stage Markovian `PoI(M) = 1`
   (`3 / 2` vs. `-1` witness) and `O(√(n m T))` online Pandora-bandits regret (`(6, 7)` vs. `(3, 4)`
   witness);
3. **`BFLL '20/'23`:** out-tree contraction (`σ_{01} = 6`, `47 / 8 > 11 / 2`) sharply separated from
   shared-sink OR-DAG super-node failure (`451269 / 10000 > 4460931 / 100000`) and conditional
   `P ≠ NP` APX-hardness (`bfll_or_dag_pandora_apx_np_hard`);
4. **Submodular / CRS / Feige `'98` anchors:** `cvz14_matroid_monotone_crs_exists`,
   `lsv10_monotone_k_matroid_approx`, `vondrak08_submodular_welfare_approx`, and
   `feige98_max_k_cover_np_hard`. -/
theorem poi_vs_submodular_crs_matroid_bridge :
    -- (1) KWW '16 Dutch Search & Singla '18 Matroid (`PoI = 1`) vs. `P_4` (`23/22 > 1`) & `k`-Matroid:
    ((∀ {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
        [∀ i, Nonempty (Ω i)] (M : FinMatroid n) (B : ∀ i, PandoraBox (Ω i)) {σ : Fin n → ℝ},
        (∀ i, (B i).IsReservationValue (σ i)) →
        (frugalPandoraPolicy (greedyFrugalAlg n M.IsIndep (finMatroid_isDownClosed M).1) B σ).expectUtility B =
          freeInfoSurrogateOpt B σ M.IsIndep (finMatroid_isDownClosed M).1) ∧
      (∀ {n k : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
        [∀ i, Nonempty (Ω i)], 1 ≤ k → ∀ (M : Fin k → FinMatroid n)
        (B : ∀ i, PandoraBox (Ω i)) {σ : Fin n → ℝ},
        (∀ i, (B i).IsReservationValue (σ i)) →
        freeInfoSurrogateOpt B σ (IsCommonIndep M) (fun _ => (finMatroid_isDownClosed _).1) ≤
          (k : ℝ) * (frugalPandoraPolicy
            (greedyFrugalAlg n (IsCommonIndep M) (fun _ => (finMatroid_isDownClosed _).1))
            B σ).expectUtility B) ∧
      ((dutchSearchPolicy kwwWitnessBoxes kwwWitnessSigma).expectUtility kwwWitnessBoxes = 4 ∧
        (1 : ℝ) < 23 / 22)) ∧
    -- (2) GJSS '19 Markovian `PoI(M) = 1` & EHLM '19 Bandit Regret:
    ((∀ {n : ℕ} {S : Fin n → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
        (M : FinMatroid n) (A : ∀ i, MarkovArm (S i)) {grade : ∀ i, S i → ℝ},
        (∀ i s, (A i).IsGrade s (grade i s)) →
        (markovFrugalPolicy (greedyFrugalAlg n M.IsIndep (finMatroid_isDownClosed M).1) A grade).expectUtil A =
          markovFreeInfoOpt A grade M.IsIndep (finMatroid_isDownClosed M).1) ∧
      (gjssOptPolicy.expectUtil (fun _ => gjssWitnessArm) = 3 / 2 ∧
        (dutchSearchPolicy kwwWitnessBoxes ehlmOptimisticSigma).expectUtility kwwWitnessBoxes = 7 / 2)) ∧
    -- (3) BFLL '20/'23 Out-Tree (`σ_{01} = 6`, `47/8 > 11/2`) vs. Shared-Sink OR-DAG APX-Hardness:
    ((superNodeSurplus bfllParentBox bfllChildBox 6 = 0 ∧
        (11 / 2 : ℝ) < 47 / 8 ∧
        (4460931 / 100000 : ℝ) < 451269 / 10000) ∧
      (∀ (C : MaxKCoverCodec), ¬ SATCertificate.InP SATCertificate.satWord →
        ∀ {ε : ℝ}, ε < Real.exp (-1) → Nonempty (BalancedFeigeProjGameReduction C ε) →
        ¬ PolyTimeOrDagPandoraGapDecider C (1 - Real.exp (-1) + ε)
            ((3 * (1 - Real.exp (-1) + ε) + 1) / 4))) ∧
    -- (4) Live Submodular CRS, `k`-Matroid Local Search, Welfare, & Feige '98 Anchors:
    ((∀ {n : ℕ} (M : FinMatroid n) {x : Fin n → ℝ}, InMatroidPolytope M x →
        ∀ {b : ℝ}, 0 < b → b ≤ 1 →
        ∃ π : CRScheme M.IsIndep, IsMonotoneCRS π ∧
          ∀ i : Fin n, 0 < x i → (1 - Real.exp (-b)) / b ≤ π.condAcceptProb (fun j => b * x j) i) ∧
      (∀ {n k : ℕ} {f : Finset (Fin n) → ℝ}, IsMonotoneFn f → 0 ≤ f ∅ → 1 ≤ k →
        ∀ {ε : ℝ}, 0 ≤ ε → ∀ {M : Fin k → FinMatroid n} {S OPT : Finset (Fin n)},
        IsCommonIndep M S → IsCommonIndep M OPT →
        f (S ∪ OPT) - f S ≤ ((k : ℝ) - 1 + ε) * (f S - f (S ∩ OPT)) →
        f OPT ≤ ((k : ℝ) + ε) * f S) ∧
      (∀ {m n : ℕ} {v : Fin m → PNP.DobzinskiTaxationCommunicationEquivCore.Valuation n},
        (∀ i : Fin m, PNP.DughmiVondrakSubmodularTruthfulLB.IsSubmodularVal (v i).val) →
        ∀ {x dir : ℝ → Fin m → Fin n → ℝ}, VondrakCGTrajectory m n v x dir →
        (∀ j, (∑ i : Fin m, x 1 i j) ≤ 1) →
        ∀ a_opt : PNP.DobzinskiTaxationCommunicationEquivCore.Alloc m n,
        ∃ a_alg : PNP.DobzinskiTaxationCommunicationEquivCore.Alloc m n,
          (1 - Real.exp (-1)) *
            (PNP.DobzinskiTaxationCommunicationEquivCore.socialWelfare v a_opt : ℝ) ≤
            (PNP.DobzinskiTaxationCommunicationEquivCore.socialWelfare v a_alg : ℝ)) ∧
      (∀ (C : MaxKCoverCodec), ¬ SATCertificate.InP SATCertificate.satWord →
        ∀ {ε : ℝ}, Nonempty (FeigeProjGameReduction C ε) →
        ¬ PolyTimeMaxKCoverGapDecider C (fun N => (1 - Real.exp (-1) + ε) * (N : ℝ)))) := by
  refine ⟨⟨fun {_ _ _ _ _} M B {_} hσ => (singla18_matroid_poi_eq_one M B hσ).2.1,
      fun {_ _ _ _ _ _} hk M B {_} hσ => (singla18_kmatroid_poi_le_k hk M B hσ).2.1,
      ⟨kww_two_box_dutch_vs_exposed_witness.2.1, p4_two_matroid_poi_23_22_witness.2.2.2.2⟩⟩,
    ⟨fun {_ _ _ _} M A {_} hgrade => (gjss19_markov_matroid_poi_eq_one M A hgrade).2.1,
      ⟨gjss19_two_stage_witness.2.2.1, ehlm19_optimistic_vs_underestimate_witness.2.1⟩⟩,
    ⟨⟨bfll_outtree_sigma01_eq_6_witness.2.2.2.2.1,
        bfll_outtree_sigma01_eq_6_witness.2.2.2.2.2.2.2.2.2,
        bfll_shared_sink_dag_supernode_failure.2.2.2.2.2.1⟩,
      fun C hP _ hlt hRed => (bfll_or_dag_pandora_apx_np_hard C hP hlt hRed).2⟩,
    ⟨fun {_} M {_} hx {_} hb0 hb1 => cvz14_matroid_monotone_crs_exists M hx hb0 hb1,
      fun {_ _ _} hf hf0 hk {_} hε {_ _ _} hS hOPT hexch =>
        lsv10_monotone_k_matroid_approx hf hf0 hk hε hS hOPT hexch,
      fun {_ _ _} hv {_ _} htraj hxsum a_opt => vondrak08_submodular_welfare_approx hv htraj hxsum a_opt,
      fun C hP _ hFeige => feige98_max_k_cover_np_hard C hP hFeige⟩⟩

/-- **Bridge 2 — Precedence Pandora `NP`-Hardness vs. Complexity Barriers
(`poi_and_precedence_pandora_barriers_bridge`):**
Conjunction connecting the `¬ satExists` / `¬ InP satWord` antecedent driving both
`bfll_or_dag_pandora_apx_np_hard` and `feige98_max_k_cover_np_hard` to:
1. `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`,
2. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` (relativization, natural proofs, and
   algebrization),
3. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` and
   `compileTableauWord_non_extensional`,
4. `PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant` and
   `v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem poi_and_precedence_pandora_barriers_bridge :
    -- (1) `¬ satExists` drives OR-DAG Precedence Pandora APX-hardness & Feige '98 Max-`k`-Cover:
    ((¬ SATCertificate.satExists.Evalb (M := Nat) ![]) →
      (∀ (C : MaxKCoverCodec) {ε : ℝ}, ε < Real.exp (-1) →
        Nonempty (BalancedFeigeProjGameReduction C ε) →
        ¬ PolyTimeOrDagPandoraGapDecider C (1 - Real.exp (-1) + ε)
            ((3 * (1 - Real.exp (-1) + ε) + 1) / 4)) ∧
      (∀ (C : MaxKCoverCodec) {ε : ℝ}, Nonempty (FeigeProjGameReduction C ε) →
        ¬ PolyTimeMaxKCoverGapDecider C (fun N => (1 - Real.exp (-1) + ε) * (N : ℝ)))) ∧
    -- (2) Algebrization & Relativization separation (`Aaronson–Wigderson`):
    ((PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L)) ∧
    -- (3) Razborov–Rudich Natural-Proofs barrier & tableau non-extensionality:
    ((∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : List Bool) (m T : ℕ) (w : List Bool), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : List Bool) (m T : ℕ),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) ∧
    -- (4) Bounded-arithmetic witnessing & unprovability contrast (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`):
    (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
        (∀ n : ℕ,
          let N := n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
            (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) := by
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨fun hNotSAT => ?_,
    ⟨h3.2.2.2.2.2, h3.2.2.2.2.1⟩,
    ⟨fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
      h3.2.1.2.2⟩,
    ⟨hpich.1.2.2.2.2.2, hpich.1.2.2.2.1, hpich.2.1⟩⟩
  · have hPneNP : ¬ SATCertificate.InP SATCertificate.satWord := h7.1.mpr hNotSAT
    exact ⟨fun C _ hlt hRed => (bfll_or_dag_pandora_apx_np_hard C hPneNP hlt hRed).2,
      fun C _ hFeige => feige98_max_k_cover_np_hard C hPneNP hFeige⟩

/-- **Isolated `Peano`-Consistency Capstone (`poi_precedence_pandora_grand_barrier_peano_capstone`):**
The **only** declaration across all four Price-of-Information modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. Pairs the flagship theorems of
`KWW '16`, `Singla '18`, `GJSS '19`, and `BFLL '20/'23` with the `Peano`-consistent synthesis
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem poi_precedence_pandora_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Four-module Price-of-Information & Precedence Pandora flagship results (no `Peano` dep):
    (∀ {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
        [∀ i, Nonempty (Ω i)] (M : FinMatroid n) (B : ∀ i, PandoraBox (Ω i)) {σ : Fin n → ℝ},
        (∀ i, (B i).IsReservationValue (σ i)) →
        (frugalPandoraPolicy (greedyFrugalAlg n M.IsIndep (finMatroid_isDownClosed M).1) B σ).expectUtility B =
          freeInfoSurrogateOpt B σ M.IsIndep (finMatroid_isDownClosed M).1) ∧
    (∀ {n : ℕ} {S : Fin n → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
        (M : FinMatroid n) (A : ∀ i, MarkovArm (S i)) {grade : ∀ i, S i → ℝ},
        (∀ i s, (A i).IsGrade s (grade i s)) →
        (markovFrugalPolicy (greedyFrugalAlg n M.IsIndep (finMatroid_isDownClosed M).1) A grade).expectUtil A =
          markovFreeInfoOpt A grade M.IsIndep (finMatroid_isDownClosed M).1) ∧
    (∀ (C : MaxKCoverCodec), ¬ SATCertificate.InP SATCertificate.satWord →
      ∀ {ε : ℝ}, ε < Real.exp (-1) → Nonempty (BalancedFeigeProjGameReduction C ε) →
      ¬ PolyTimeOrDagPandoraGapDecider C (1 - Real.exp (-1) + ε)
          ((3 * (1 - Real.exp (-1) + ε) + 1) / 4)) ∧
    -- (2) `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (`Peano Consistent`):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ (p : BinaryMachine.Program) (x : List Bool) (m T : ℕ),
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length)) := by
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun {_ _ _ _ _} M B {_} hσ => (singla18_matroid_poi_eq_one M B hσ).2.1,
    fun {_ _ _ _} M A {_} hgrade => (gjss19_markov_matroid_poi_eq_one M A hgrade).2.1,
    fun C hP _ hlt hRed => (bfll_or_dag_pandora_apx_np_hard C hP hlt hRed).2,
    ⟨h4.1.1.1, h4.1.1.2.2.2.2.2.2, fun p x m T => (h4.2.2.1.1 p x m T).2⟩⟩

end CrossModuleBridgeAtlas

end PNP.PrecedencePandoraTreeVsDAGHardnessAtlas
