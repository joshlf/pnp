/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlgebrizationBarrier
import PNP.GrandBarrierSynthesis
import PNP.MM1QFAClosureAndForbiddenTheorem
import PNP.MM1QFAPiecewiseTestableTheorem
import PNP.MO1QFAGroupAndSuccinctnessCore
import PNP.OneWayQuantumAutomataCore
import PNP.PichVTC0AndVNC1Unprovability
import PNP.QuantumOneWayCommGKKRW08Atlas
import PNP.QuantumPolyMethodBBCMW01Atlas
import PNP.Rabin63NonRegularAndStabilityTheorem
import PNP.SeparatingWordsPeriodsAndGroupAutomataCore

/-!
# One-Way Quantum Finite Automata Atlas

Capstone synthesis assembling the formalization of measure-once (`MO-1QFA`), measure-many
(`MM-1QFA`), and mixed-state (`Mixed 1QFA`) one-way quantum finite automata across five
peer-reviewed references:

* Ambainis & Yakaryılmaz, *Automata and Quantum Computing*, Handbook of Automata Theory Vol. II,
  EMS Press (2021), pp. 1457–1493 (`doi:10.4171/AUTOMATA-2/17`).
* Kondacs & Watrous, *On the Power of Quantum Finite State Automata*, FOCS 1997, pp. 66–75
  (`doi:10.1109/SFCS.1997.646094`).
* Ambainis & Freivalds, *1-Way Quantum Finite Automata: Strengths, Weaknesses and
  Generalizations*, FOCS 1998, pp. 332–342 (`doi:10.1109/SFCS.1998.743469`).
* Moore & Crutchfield, *Quantum Automata and Quantum Grammars*, Theoretical Computer Science
  237(1–2):275–306 (2000) (`doi:10.1016/S0304-3975(98)00191-1`).
* Brodsky & Pippenger, *Characterizations of 1-Way Quantum Finite Automata*, SIAM J. Comput.
  31(5):1456–1478 (2002) (`doi:10.1137/S0097539799353443`).

## Architecture

1. **Hierarchy and Thresholds (`Section 1`):** Strict inclusion chain
   `MO-1QFA ⊂ MM-1QFA ⊂ Mixed 1QFA = REG`, exact acceptance-probability semantics, isolated
   cut-point shifting, the Kondacs–Watrous non-recognition of `endsWithTrue` with its `2`-state
   negative control, and the Ambainis–Freivalds `> 7/9` reversible-FA collapse paired with the
   `4`-state `a^* b^*` witness at the algebraic root `p³ + p = 1` (`p ∈ (0.68, 0.69)`).
2. **Group Languages, Succinctness, and Classical Automata (`Section 2`):** Exact
   characterization `MO-1QFA = GFA` with full closure properties, exponential `O(log p)` vs.
   `≥ p` state succinctness for `MOD_p` against `1DFA` and isolated-cut-point `1PFA`, bridged
   to Rabin's isolated-cut-point compilation theorem and separating-words obstructions for
   permutation and dihedral automata.
3. **Measure-Many Closure and Piecewise Testable Languages (`Section 3`):** Closure of
   `MM-1QFA` under complement, inverse homomorphism, and left/right word quotient, non-closure
   under homomorphism, Brodsky–Pippenger's partial-order condition (`po_cond_necessary`,
   `po_min`, `inter_po`, `po_int`), and the full inclusion `PiecewiseTestable ⊆ MM-1QFA`.
4. **Quantum Query and One-Way Communication Contrast (`Section 4`):** Unifies finite-memory
   one-way quantum automata succinctness with the polynomial method in quantum query complexity
   and exponential one-way quantum communication separations.
5. **Complexity Barriers Synthesis & Capstone (`Section 5`):** Pairs the unconditional
   quantum automata separations with Peano-free relativization, natural-proofs, algebrization,
   and bounded-arithmetic (`V⁰ ⊊ VTC⁰`) barriers, isolating the single `Peano`-consistency
   hypothesis strictly to `oneway_qfa_grand_barrier_capstone`.
-/

set_option autoImplicit false

namespace PNP.OneWayQuantumFiniteAutomataAtlas

open PNP.OneWayQuantumAutomata
open PNP.MO1QFAGroupAndSuccinctness
open PNP.MM1QFAClosureAndForbidden
open PNP.MM1QFAPiecewiseTestable

/-! ## Section 1: Strict Hierarchy, Acceptance Semantics, and the `7/9` Threshold -/

/-- Exact acceptance-probability interface for all three `OneWayQFA` models: every machine
induces a total probability map `List α → Prob` agreeing with `acceptanceWeight` and matching
`RecognizesWithBoundedError`. -/
theorem pillar_acceptance_probability {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) :
    ∃ f : List α → Prob,
      (∀ w, (f w : ℝ) = M.acceptanceWeight w) ∧
      (∀ L : Set (List α), M.RecognizesWithBoundedError L ↔
        ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 / 2 ∧
          (∀ w ∈ L, 1 - ε ≤ (f w : ℝ)) ∧ (∀ w ∉ L, (f w : ℝ) ≤ ε)) :=
  let ⟨f, hf⟩ := acceptance_probability M
  ⟨f, hf⟩

/-- Isolated cut-point shifting preserves each `OneWayQFA` model class (`MO`, `MM`, `Mixed`)
while lifting any `δ`-isolated cut-point language to bounded-error recognition. -/
theorem pillar_cutPoint_shift {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) {lam δ : ℝ} (hiso : M.IsIsolatedCutPoint lam δ) :
    ∃ (n : ℕ) (M' : OneWayQFA (Fin n) α),
      M'.RecognizesWithBoundedError (M.cutPointLang lam) ∧
      (M.IsMeasureOnce → M'.IsMeasureOnce) ∧
      (M.IsMeasureMany → M'.IsMeasureMany) ∧
      (M.IsMixed → M'.IsMixed) :=
  cutPoint_shift_to_boundedError M hiso

/-- **Pillar 1 (`oneway_qfa_hierarchy_and_thresholds`):** Strict hierarchy
`MO-1QFA ⊂ MM-1QFA ⊂ Mixed 1QFA = REG`, Kondacs–Watrous negative control on `endsWithTrue`,
Ambainis–Freivalds `> 7/9` reversible-FA characterization (`MM_{>7/9} = RFA`), and the exact
`a^* b^*` threshold gap at `p³ + p = 1` (`p ∈ (0.68, 0.69)`). -/
theorem oneway_qfa_hierarchy_and_thresholds :
    -- (1) Strict inclusion hierarchy `MO-1QFA ⊂ MM-1QFA ⊂ Mixed 1QFA = REG`
    ((∀ {α : Type*} (L : Set (List α)), InMO1QFA L → InMM1QFA L) ∧
      (∃ (L : Set (List Bool)), InMM1QFA L ∧ ¬ InMO1QFA L) ∧
      (∀ {α : Type*} (L : Set (List α)), InMM1QFA L → InMixed1QFA L) ∧
      (∃ (L : Set (List Bool)), InMixed1QFA L ∧ ¬ InMM1QFA L) ∧
      (∀ {α : Type} (L : Language α), InMixed1QFA L ↔ L.IsRegular)) ∧
    -- (2) Explicit `2`-state reversible `MM-1QFA` negative control failing `endsWithTrue`
    (¬ negControlTwoStateMM.RecognizesWithBoundedError endsWithTrue) ∧
    -- (3) Ambainis–Freivalds `> 7/9` characterization: `MM_{>7/9} = RFA`
    (∀ {α : Type} (L : Set (List α)), InMM1QFA_gtSevenNinths L ↔ InRFA L) ∧
    -- (4) Exact algebraic threshold gap on `a^* b^*` at `p³ + p = 1`
    ((∃ p : ℝ, (0.68 : ℝ) < p ∧ p < (0.69 : ℝ) ∧ p ^ 3 + p = 1 ∧
        ∃ (M : OneWayQFA (Fin 4) Bool), M.IsMeasureMany ∧
          (∀ w ∈ aStarBStar, M.acceptanceWeight w = p) ∧
          (∀ w ∉ aStarBStar, M.acceptanceWeight w ≤ 1 - p) ∧
          RecognizesWithError M aStarBStar (1 - p)) ∧
      InMM1QFA aStarBStar ∧
      ¬ InMM1QFA_gtSevenNinths aStarBStar ∧
      ¬ InRFA aStarBStar) :=
  ⟨oneway_qfa_strict_hierarchy,
   mm1qfa_strict_subset_mixed1qfa.{0}.2.2.1,
   fun L => mm1qfa_gt_seven_ninths_iff_rfa L,
   mm1qfa_seven_ninths_gap⟩

/-! ## Section 2: `MO-1QFA = GFA`, `O(log p)` Succinctness, Rabin (1963), and Group Automata -/

/-- **Pillar 2 (`oneway_qfa_succinctness_vs_rabin63_and_groups`):** Unifies the
Moore–Crutchfield / Brodsky–Pippenger characterization `MO-1QFA = GFA` and closure laws, the
Ambainis–Freivalds `O(log p)` vs. `≥ p` succinctness separation on `MOD_p` against both `1DFA`
and isolated-cut-point `1PFA`, Rabin's isolated-cut-point `PFA → DFA` compilation bound, and
separating-words obstructions for permutation and dihedral automata. -/
theorem oneway_qfa_succinctness_vs_rabin63_and_groups (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    -- (1) Exact group-language characterization `MO-1QFA = GFA`
    (∀ {α : Type} (L : Language α), InMO1QFA (L : Set (List α)) ↔ IsGroupLang (L : Set (List α))) ∧
    -- (2) Structural closure of `MO-1QFA` under Boolean operations, inverse hom, and quotients
    ((∀ {α : Type} (L : Language α), InMO1QFA (L : Set (List α)) → InMO1QFA (L : Set (List α))ᶜ) ∧
      (∀ {α : Type} (L₁ L₂ : Language α), InMO1QFA (L₁ : Set (List α)) →
        InMO1QFA (L₂ : Set (List α)) → InMO1QFA ((L₁ : Set (List α)) ∪ (L₂ : Set (List α)))) ∧
      (∀ {α : Type} (L₁ L₂ : Language α), InMO1QFA (L₁ : Set (List α)) →
        InMO1QFA (L₂ : Set (List α)) → InMO1QFA ((L₁ : Set (List α)) ∩ (L₂ : Set (List α)))) ∧
      (∀ {α β : Type} (f : α → List β) (L : Language β),
        InMO1QFA (L : Set (List β)) → InMO1QFA (List.flatMap f ⁻¹' (L : Set (List β)))) ∧
      (∀ {α : Type} (u v : List α) (L : Language α),
        InMO1QFA (L : Set (List α)) → InMO1QFA { w : List α | u ++ w ++ v ∈ L })) ∧
    -- (3) Exponential succinctness on `MOD_p`: `O(log p)` `MO-1QFA` vs. `≥ p` `1DFA` / `1PFA`
    (∃ C : ℕ, ∀ p : ℕ, Nat.Prime p →
      (∃ (n : ℕ) (M : OneWayQFA (Fin n) Unit),
        M.IsMeasureOnce ∧ M.RecognizesWithBoundedError (modLang p) ∧
          (∀ w ∈ modLang p, M.acceptanceWeight w = 1) ∧
          (∀ w ∉ modLang p, M.acceptanceWeight w ≤ ε) ∧
          n ≤ C * (Nat.log 2 p + 1)) ∧
      (∀ (Q : Type) [Fintype Q] (D : DFA Unit Q), D.accepts = modLang p → p ≤ Fintype.card Q) ∧
      (∀ (n : ℕ) (A : PNP.Rabin63ProbAutomataCore.PFA n Unit) (lam δ : ℝ),
        PNP.Rabin63ProbAutomataCore.IsIsolatedCutPoint A lam δ →
          PNP.Rabin63ProbAutomataCore.cutPointLang A lam = modLang p → p ≤ n)) ∧
    -- (4) Bridge to Rabin (1963): isolated-cut-point `PFA`s characterize `REG` with explicit bound
    (∀ {α : Type} (L : Language α),
      (∃ (n : ℕ) (A : PNP.Rabin63ProbAutomataCore.PFA n α) (lam δ : ℝ),
        PNP.Rabin63ProbAutomataCore.IsIsolatedCutPoint A lam δ ∧
          PNP.Rabin63ProbAutomataCore.cutPointLang A lam = L) ↔ L.IsRegular) ∧
    -- (5) Bridge to separating-words obstructions on permutation & dihedral DFAs
    ((∀ {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q),
        PNP.SeparatingWordsPeriodsAndGroupAutomataCore.IsPermDFA M →
        ∀ u v : List α,
          ¬ PNP.SeparatingWordsCyclesAndHammingTheorem.Separates M
              (PNP.SeparatingWordsPeriodsAndGroupAutomataCore.wordPow u
                (PNP.SeparatingWordsPeriodsAndGroupAutomataCore.lcmUpTo (Fintype.card Q)) ++ v) v) ∧
      (∀ {α Q : Type} {n : ℕ} [MulAction (DihedralGroup n) Q]
        (σ : α → DihedralGroup n) (q₀ : Q) (F : Set Q) (u v : List α),
        ¬ PNP.SeparatingWordsCyclesAndHammingTheorem.Separates
            (PNP.SeparatingWordsPeriodsAndGroupAutomataCore.groupDFA σ q₀ F)
            (u ++ u ++ v ++ v) (v ++ v ++ u ++ u))) :=
  ⟨fun L => mo1qfa_iff_group_lang L,
   mo1qfa_closures,
   mo1qfa_exponential_succinctness_separation ε hε0 hε1,
   fun L => PNP.Rabin63NonRegularAndStabilityTheorem.rabin63_isolated_cutpoint_iff_bounded_dfa.1 L,
   ⟨fun M hM u v =>
      PNP.SeparatingWordsPeriodsAndGroupAutomataCore.permDFA_not_separates_wordPow_lcm M hM u v,
    fun σ q₀ F u v =>
      PNP.SeparatingWordsPeriodsAndGroupAutomataCore.dihedralDFA_not_separates σ q₀ F u v⟩⟩

/-! ## Section 3: Measure-Many Closure, Partial-Order Condition, and Piecewise Testable Sets -/

/-- **Pillar 3 (`oneway_qfa_mm_closure_and_piecewise_testable`):** Assembles the
Brodsky–Pippenger closure laws for `MM-1QFA` (complement, inverse homomorphism, left/right
quotients), failure of homomorphism closure via `abStarC ↦ endsWithTrue`, necessity and
minimal-DFA invariance of the partial-order condition (`po_cond_necessary`, `po_min`,
`inter_po`, `po_int`), and the full inclusion `PiecewiseTestable ⊆ MM-1QFA`. -/
theorem oneway_qfa_mm_closure_and_piecewise_testable :
    -- (1) Positive closure laws: complement, inverse homomorphism, left/right word quotient
    (∀ {α β : Type*} [Fintype β] {L : Set (List α)}, InMM1QFA L →
      InMM1QFA Lᶜ ∧
      (∀ φ : β → List α, InMM1QFA { w | w.flatMap φ ∈ L }) ∧
      (∀ u : List α, InMM1QFA (leftQuot u L) ∧ InMM1QFA (rightQuot L u))) ∧
    -- (2) Non-closure under homomorphism: `abStarC ∈ RFA ⊆ MM-1QFA`, image `endsWithTrue ∉ MM-1QFA`
    (InRFA abStarC ∧ InMM1QFA abStarC ∧
      (∃ h : Fin 3 → Bool, { v | ∃ w ∈ abStarC, v = w.map h } = endsWithTrue ∧
        ¬ InMM1QFA { v | ∃ w ∈ abStarC, v = w.map h })) ∧
    -- (3) Partial-order condition necessity & minimal-DFA transfer
    ((∀ {α Q : Type*} [Fintype Q] [DecidableEq Q] {L : Set (List α)},
        InMM1QFA L → ∀ (D : DFA α Q), IsReachableDFA D →
          (D.accepts : Set (List α)) = L → SatisfiesPartialOrderCond D) ∧
      (∀ {α Q Q' : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
        (M : DFA α Q) (M' : DFA α Q'), IsReachableDFA M' →
          (M.accepts : Set (List α)) = (M'.accepts : Set (List α)) →
          SatisfiesPartialOrderCond M → SatisfiesPartialOrderCond M')) ∧
    -- (4) Conditional intersection closure from partial-order sufficiency
    (∀ {α : Type},
      (∀ (L : Set (List α)),
        (∀ (Q : Type) [Fintype Q] [DecidableEq Q] (D : DFA α Q),
          (D.accepts : Set (List α)) = L → IsReachableDFA D → IsReducedDFA D →
            SatisfiesPartialOrderCond D) →
        Language.IsRegular (L : Language α) → InMM1QFA L) →
      ∀ {L₁ L₂ : Set (List α)}, InMM1QFA L₁ → InMM1QFA L₂ → InMM1QFA (L₁ ∩ L₂)) ∧
    -- (5) Piecewise testable DNF, subword positive-amplitude witness, and `PiecewiseTestable ⊆ MM-1QFA`
    ((∀ {α : Type*} {L : Set (List α)}, PiecewiseTestable L →
        ∃ cs : List (PTClause α), ptDnfLang cs = L) ∧
      (∀ {α : Type*} [DecidableEq α] (z : List α),
        ∃ (n : ℕ) (M : OneWayQFA (Fin n) α) (a : ℝ),
          Nonempty (PosAmpEndDecisive M (subwordLang z) a)) ∧
      (∀ {α : Type*} {L : Set (List α)}, PiecewiseTestable L → InMM1QFA L)) :=
  ⟨fun h => mm_closure_properties h,
   mm_not_closed_hom,
   ⟨fun hMM D hreach hacc => po_cond_necessary hMM D hreach hacc,
    fun M M' hreach' heq hpo => po_min M M' hreach' heq hpo⟩,
   fun h_suff => po_int h_suff,
   ⟨fun hL => piecewiseTestable_dnf hL,
    fun z => partial_subword_posAmp z,
    fun hL => piecewise_testable_in_mm1qfa hL⟩⟩

/-! ## Section 4: Bridges to Quantum Query Complexity and One-Way Quantum Communication -/

/-- **Pillar 4 (`oneway_qfa_quantum_query_and_comm_atlas`):** Places one-way quantum finite
automata succinctness alongside the polynomial-method query complexity bounds (Beals–Buhrman–
Cleve–Mosca–de Wolf: `bs(f) ≤ 20 Q₂(f)²`, `D(f) ≤ 8000 Q₂(f)⁶`, `D(f) ≤ 16 Q_E(f)⁴`) and the
exponential one-way quantum communication separation for Boolean Hidden Matching
(`O(log n)` qubits vs. `Ω(√n)` randomized one-way bits). -/
theorem oneway_qfa_quantum_query_and_comm_atlas :
    -- (1) Finite-memory one-way quantum succinctness (`MOD_p`, `ε = 1/3`)
    (∃ C : ℕ, ∀ p : ℕ, Nat.Prime p →
      (∃ (n : ℕ) (M : OneWayQFA (Fin n) Unit),
        M.IsMeasureOnce ∧ M.RecognizesWithBoundedError (modLang p) ∧
          (∀ w ∈ modLang p, M.acceptanceWeight w = 1) ∧
          (∀ w ∉ modLang p, M.acceptanceWeight w ≤ 1 / 3) ∧
          n ≤ C * (Nat.log 2 p + 1)) ∧
      (∀ (Q : Type) [Fintype Q] (D : DFA Unit Q), D.accepts = modLang p → p ≤ Fintype.card Q)) ∧
    -- (2) Quantum query polynomial method (`bs`, `D`, `Q₂`, `Q_E`)
    (∀ {n : ℕ} (f : PNP.FiniteSearch.Assignment n → Bool),
      PNP.BBCMWBlockSensitivityDegreeCore.bs f ≤ PNP.BBCMWQuantumVsDetQueryTheorem.detDepth f ∧
      (∀ T, PNP.BBCMWQuantumQueryPolyCore.Q2Le f T →
        PNP.BBCMWBlockSensitivityDegreeCore.bs f ≤ 20 * T ^ 2 ∧
        PNP.BBCMWQuantumVsDetQueryTheorem.detDepth f ≤ 8000 * T ^ 6) ∧
      (∀ T, PNP.BBCMWQuantumQueryPolyCore.QELe f T →
        PNP.BBCMWQuantumVsDetQueryTheorem.detDepth f ≤ 16 * T ^ 4)) ∧
    -- (3) One-way quantum vs. randomized communication exponential separation (BHM)
    (∀ (k : ℕ), 0 < k →
      (∃ P : PNP.GKKRWHiddenMatchingQuantumCore.OneWayQuantumProtocol
          (Fin (64 * k) → Bool) (PNP.GKKRWHiddenMatchingQuantumCore.BHMInput (64 * k) k),
        P.SolvesWithError PNP.GKKRWHiddenMatchingQuantumCore.BHMPromise (1 / 3) ∧
          P.qubits ≤ 13 * Nat.clog 2 (64 * k)) ∧
      (∀ c : ℕ,
        PNP.GKKRWHiddenMatchingQuantumCore.HasRandOneWayCost
          (PNP.GKKRWHiddenMatchingQuantumCore.BHMPromise (n := 64 * k) (k := k)) c (1 / 3) →
          64 * k < 128 * (c + 3) ^ 2 + 256)) := by
  refine ⟨?_, fun f => PNP.QuantumPolyMethodBBCMW01Atlas.bbcmw_headline f, fun k hk => ?_⟩
  · have hsep := mo1qfa_exponential_succinctness_separation (1 / 3) (by norm_num) (by norm_num)
    exact let ⟨C, hC⟩ := hsep; ⟨C, fun p hp => ⟨(hC p hp).1, (hC p hp).2.1⟩⟩
  · exact ⟨(PNP.QuantumOneWayCommGKKRW08Atlas.gkkrw08_grand_atlas k hk).1,
      (PNP.QuantumOneWayCommGKKRW08Atlas.gkkrw08_grand_atlas k hk).2.1⟩

/-! ## Section 5: Peano-Free Complexity Barriers, Grand Unification, and Peano Capstone -/

/-- **Pillar 5 (`oneway_qfa_peano_free_barriers_synthesis`):** Pairs the unconditional one-way
quantum automata separations (`MO-1QFA ⊂ MM-1QFA ⊂ Mixed 1QFA = REG`, `O(log p)` vs. `≥ p`
succinctness, `PiecewiseTestable ⊆ MM-1QFA`) with the Peano-free relativization, natural-proofs,
and `V⁰ ⊊ VTC⁰` bounded-arithmetic barriers. -/
theorem oneway_qfa_peano_free_barriers_synthesis :
    -- (1) Relativization collapse and separation oracles
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
          PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (2) Razborov–Rudich natural proofs barrier against PRFs
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (3) Bounded-arithmetic strict separation `V⁰ ⊊ VTC⁰` on parity prefix
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    -- (4) Unconditional one-way quantum automata separations & `PiecewiseTestable ⊆ MM-1QFA`
    ((∃ L : Set (List Bool), InMM1QFA L ∧ ¬ InMO1QFA L) ∧
      (∃ L : Set (List Bool), InMixed1QFA L ∧ ¬ InMM1QFA L) ∧
      (∀ {α : Type*} {L : Set (List α)}, PiecewiseTestable L → InMM1QFA L)) :=
  ⟨⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
    PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.1⟩,
   PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.1.1,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
   ⟨oneway_qfa_strict_hierarchy.{0, 0}.2.1,
    oneway_qfa_strict_hierarchy.{0, 0}.2.2.2.1,
    fun hL => piecewise_testable_in_mm1qfa hL⟩⟩

/-- **Grand Peano-Free Unification (`oneway_qfa_grand_unification`):** Single Peano-free master
theorem combining all four pillars of one-way quantum finite automata theory:
1. Strict hierarchy `MO-1QFA ⊂ MM-1QFA ⊂ Mixed 1QFA = REG`, `> 7/9` collapse to `RFA`, and the
   exact `a^* b^*` threshold witness at `p³ + p = 1`;
2. `MO-1QFA = GFA` with closure laws, `O(log p)` vs. `≥ p` succinctness for `MOD_p`, and
   bridges to Rabin (1963) and permutation/dihedral separating-words obstructions;
3. `MM-1QFA` closure laws, homomorphism non-closure, partial-order condition, and
   `PiecewiseTestable ⊆ MM-1QFA`;
4. Bridges to the quantum polynomial method and exponential one-way quantum communication. -/
theorem oneway_qfa_grand_unification (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    -- Pillar 1: Hierarchy, negative control, `> 7/9` collapse, and `a^* b^*` gap
    (((∀ {α : Type*} (L : Set (List α)), InMO1QFA L → InMM1QFA L) ∧
        (∃ (L : Set (List Bool)), InMM1QFA L ∧ ¬ InMO1QFA L) ∧
        (∀ {α : Type*} (L : Set (List α)), InMM1QFA L → InMixed1QFA L) ∧
        (∃ (L : Set (List Bool)), InMixed1QFA L ∧ ¬ InMM1QFA L) ∧
        (∀ {α : Type} (L : Language α), InMixed1QFA L ↔ L.IsRegular)) ∧
      (∀ {α : Type} (L : Set (List α)), InMM1QFA_gtSevenNinths L ↔ InRFA L) ∧
      (InMM1QFA aStarBStar ∧ ¬ InMM1QFA_gtSevenNinths aStarBStar ∧ ¬ InRFA aStarBStar)) ∧
    -- Pillar 2: `MO-1QFA = GFA` and `O(log p)` vs. `≥ p` succinctness on `MOD_p`
    ((∀ {α : Type} (L : Language α),
        InMO1QFA (L : Set (List α)) ↔ IsGroupLang (L : Set (List α))) ∧
      (∃ C : ℕ, ∀ p : ℕ, Nat.Prime p →
        (∃ (n : ℕ) (M : OneWayQFA (Fin n) Unit),
          M.IsMeasureOnce ∧ M.RecognizesWithBoundedError (modLang p) ∧
            (∀ w ∈ modLang p, M.acceptanceWeight w = 1) ∧
            (∀ w ∉ modLang p, M.acceptanceWeight w ≤ ε) ∧
            n ≤ C * (Nat.log 2 p + 1)) ∧
        (∀ (Q : Type) [Fintype Q] (D : DFA Unit Q), D.accepts = modLang p → p ≤ Fintype.card Q) ∧
        (∀ (n : ℕ) (A : PNP.Rabin63ProbAutomataCore.PFA n Unit) (lam δ : ℝ),
          PNP.Rabin63ProbAutomataCore.IsIsolatedCutPoint A lam δ →
            PNP.Rabin63ProbAutomataCore.cutPointLang A lam = modLang p → p ≤ n))) ∧
    -- Pillar 3: `MM-1QFA` closure, homomorphism non-closure, partial order, and piecewise testable
    ((∀ {α β : Type*} [Fintype β] {L : Set (List α)}, InMM1QFA L →
        InMM1QFA Lᶜ ∧
        (∀ φ : β → List α, InMM1QFA { w | w.flatMap φ ∈ L }) ∧
        (∀ u : List α, InMM1QFA (leftQuot u L) ∧ InMM1QFA (rightQuot L u))) ∧
      (InRFA abStarC ∧ InMM1QFA abStarC ∧
        (∃ h : Fin 3 → Bool, { v | ∃ w ∈ abStarC, v = w.map h } = endsWithTrue ∧
          ¬ InMM1QFA { v | ∃ w ∈ abStarC, v = w.map h })) ∧
      (∀ {α : Type*} {L : Set (List α)}, PiecewiseTestable L → InMM1QFA L)) ∧
    -- Pillar 4: Quantum query polynomial method and one-way communication separation
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Assignment n → Bool),
        PNP.BBCMWBlockSensitivityDegreeCore.bs f ≤ PNP.BBCMWQuantumVsDetQueryTheorem.detDepth f ∧
        (∀ T, PNP.BBCMWQuantumQueryPolyCore.Q2Le f T →
          PNP.BBCMWBlockSensitivityDegreeCore.bs f ≤ 20 * T ^ 2 ∧
          PNP.BBCMWQuantumVsDetQueryTheorem.detDepth f ≤ 8000 * T ^ 6) ∧
        (∀ T, PNP.BBCMWQuantumQueryPolyCore.QELe f T →
          PNP.BBCMWQuantumVsDetQueryTheorem.detDepth f ≤ 16 * T ^ 4)) ∧
      (∀ (k : ℕ), 0 < k →
        (∃ P : PNP.GKKRWHiddenMatchingQuantumCore.OneWayQuantumProtocol
            (Fin (64 * k) → Bool) (PNP.GKKRWHiddenMatchingQuantumCore.BHMInput (64 * k) k),
          P.SolvesWithError PNP.GKKRWHiddenMatchingQuantumCore.BHMPromise (1 / 3) ∧
            P.qubits ≤ 13 * Nat.clog 2 (64 * k)) ∧
        (∀ c : ℕ,
          PNP.GKKRWHiddenMatchingQuantumCore.HasRandOneWayCost
            (PNP.GKKRWHiddenMatchingQuantumCore.BHMPromise (n := 64 * k) (k := k)) c (1 / 3) →
            64 * k < 128 * (c + 3) ^ 2 + 256))) :=
  ⟨⟨oneway_qfa_strict_hierarchy,
    fun L => mm1qfa_gt_seven_ninths_iff_rfa L,
    ⟨mm1qfa_seven_ninths_gap.2.1, mm1qfa_seven_ninths_gap.2.2.1, mm1qfa_seven_ninths_gap.2.2.2⟩⟩,
   ⟨fun L => mo1qfa_iff_group_lang L,
    mo1qfa_exponential_succinctness_separation ε hε0 hε1⟩,
   ⟨fun h => mm_closure_properties h,
    mm_not_closed_hom,
    fun hL => piecewise_testable_in_mm1qfa hL⟩,
   ⟨oneway_qfa_quantum_query_and_comm_atlas.2.1,
    oneway_qfa_quantum_query_and_comm_atlas.2.2⟩⟩

/-- **Grand Complexity-Barrier Capstone (`oneway_qfa_grand_barrier_capstone`):** The sole
theorem in this atlas invoking `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
pairing the unconditional one-way quantum automata hierarchy, succinctness, and piecewise
testable inclusion with the non-extensional white-box oracle counterexample from
`PNP.GrandBarrierSynthesis`. -/
theorem oneway_qfa_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    -- (1) Full Peano-free one-way QFA hierarchy, succinctness, and piecewise testable synthesis
    ((∀ {α : Type} (L : Language α),
        InMO1QFA (L : Set (List α)) ↔ IsGroupLang (L : Set (List α))) ∧
      (∀ {α : Type} (L : Set (List α)), InMM1QFA_gtSevenNinths L ↔ InRFA L) ∧
      (∀ {α : Type*} {L : Set (List α)}, PiecewiseTestable L → InMM1QFA L) ∧
      (∃ C : ℕ, ∀ p : ℕ, Nat.Prime p →
        (∃ (n : ℕ) (M : OneWayQFA (Fin n) Unit),
          M.IsMeasureOnce ∧ M.RecognizesWithBoundedError (modLang p) ∧
            (∀ w ∈ modLang p, M.acceptanceWeight w = 1) ∧
            (∀ w ∉ modLang p, M.acceptanceWeight w ≤ ε) ∧
            n ≤ C * (Nat.log 2 p + 1)) ∧
        (∀ (Q : Type) [Fintype Q] (D : DFA Unit Q), D.accepts = modLang p → p ≤ Fintype.card Q))) ∧
    -- (2) Peano-dependent white-box non-extensional counterexample oracle from `GrandBarrierSynthesis`
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : List Bool,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  let ⟨C, hC⟩ := mo1qfa_exponential_succinctness_separation ε hε0 hε1
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨fun L => mo1qfa_iff_group_lang L,
    fun L => mm1qfa_gt_seven_ninths_iff_rfa L,
    fun hL => piecewise_testable_in_mm1qfa hL,
    ⟨C, fun p hp => ⟨(hC p hp).1, (hC p hp).2.1⟩⟩⟩,
   hb.1.1⟩

end PNP.OneWayQuantumFiniteAutomataAtlas
