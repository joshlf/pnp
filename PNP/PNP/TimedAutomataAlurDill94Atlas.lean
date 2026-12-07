/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AD94TimedAutomataClockCore
import PNP.AD94ClockRegionEquivalenceCore
import PNP.AD94RegionEmptinessAndComplementTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Timed Automata, Clock-Region Bisimulation & Expressiveness (Alur & Dill 1994 Atlas)

This capstone atlas synthesizes the four-module formalization of Rajeev Alur and David L. Dill's
landmark *A theory of timed automata* (*Theoretical Computer Science* **126**(2):183–235, April
1994, `doi:10.1016/0304-3975(94)90010-8`, Gödel Prize 2016), together with five live cross-module
bridges across the repository's automata, alternating-complexity, PSPACE, and barrier modules:

1. **Timed Automata & Closure Core (`PNP.AD94TimedAutomataClockCore`):**
   - Dense non-negative rational time `Time := ℚ≥0` (`time_dense`), clock valuations `Val k`,
     uniform time elapse `delayVal`, clock reset `resetVal`, integer-bounded clock constraints
     `ClockConstr k`, timed automata `TimedAut Q α k`, timestamped runs `TARun`, equivalent
     delay-step runs `TADelayRun`, timed languages `timedLang A`, and untimed projections
     `untimeLang (timedLang A)`.
   - Constructive **Union (`taUnion`)** and **Product Intersection (`taInter`, disjoint clock
     union `k₁ + k₂`)** proving `timedLang_taUnion` and `timedLang_taInter`.
2. **Clock-Region Equivalence & Bisimulation (`PNP.AD94ClockRegionEquivalenceCore`):**
   - Alur–Dill clock-region equivalence `RegionEquiv c v w` (`v ∼_c w`), concrete finite
     `ClockRegion c` with canonical representative valuation `repVal` (`regionOf_repVal`, zero
     ghost regions), exact quotient characterization (`regionOf_eq_iff_regionEquiv`), and
     quantitative Alur–Dill cardinality bounds (`ad94_region_card_le`,
     `ad94_region_card_le_alur_dill`:
     `Fintype.card (ClockRegion c) ≤ k! · 2^k · ∏ x, (c x + 2) ≤ k! · 2^k · ∏ x, (2 * c x + 2)`).
   - **Flagship Theorem 1 (Alur–Dill Lemma 4.3):** guard invariance (`ad94_region_guard_iff`),
     reset congruence (`ad94_region_reset_congr`), and dense time-elapse bisimulation
     (`ad94_region_delay_bisim`), plus potential-convergent immediate time-successor `timeSucc`.
3. **Region Automaton, Emptiness Decidability & Sharpness
   (`PNP.AD94RegionEmptinessAndComplementTheorem`):**
   - Pure-`ℕ`/`Fin` executable region operations (`zeroRegionFast`, `satConstrRegionBool`,
     `resetRegionFast`, `timeSuccFast`) and finite region automaton `regionNFA A`.
   - **Flagship Theorem 2 (Alur–Dill Theorem 4.17):** exact untime language equality
     `ad94_regionNFA_untime_eq`, subset-construction DFA regularity `ad94_untime_regular`,
     emptiness equivalence `ad94_emptiness_iff_region_nonempty`, and sound/complete executable
     BFS emptiness decider `decideTANonempty` (`ad94_emptiness_decidable`).
   - **Flagship Theorem 3 (Alur–Dill Theorem 3.16 & Corollary 4.2):** 3-location, 1-clock
     nondeterministic `unitGapTA` recognizing `L_unit_gap` (`timedLang_unitGapTA`), unified
     unit-interval retiming lemma (`TARun.retime_unit_interval`), strict separation
     `DetTimedLang ⊊ TimedLang` (`ad94_no_detTA_recognizes_unitGap`,
     `ad94_det_strict_subset_nondet`), and strict non-closure under complementation
     (`ad94_no_ta_recognizes_noUnitGap`, `ad94_not_closed_under_complement`), plus kernel-verified
     `decide` witnesses.
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Direct `regionDFA A` conversion into Mathlib /
     `PNP.FiniteAutomata`'s `DFA` and `Language.IsRegular` framework, contrasting untimed
     Rabin–Scott `NFA = DFA` and DFA complement closure against timed `DetTimedLang ⊊ TimedLang`
     and complement non-closure.
   - **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs Chandra–Kozen–Stockmeyer alternating
     time/space simulations (`alogspace_p_simulations`, `apspace_exptime_simulations`,
     `sigma_in_dspace`) with the exponential-in-`|X|` finite region quotient and decidable
     reachability.
   - **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Pairs `TQBF` collapsing-oracle self-reducibility
     (`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`) with timed-automaton region
     reachability decidability (`ad94_emptiness_decidable`).
   - **Bridge 4 (`PNP.SATTimeSpaceTradeoff`):** Pairs indirect-diagonalization exponent ceilings
     (`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`) with exact dense-time
     region bisimulation and clock-pigeonhole lower bounds.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Alur–Dill 1994 timed
     automata theory with the repository's unconditional constructive separations and
     consistency-conditional four-barrier synthesis.

## Prior Art & Honest Scope Disclosure

- **Prior Art:** Timed automata, clock-region equivalence, the finite region automaton, and the
  non-determinizability / non-closure-under-complementation theorems are due to Rajeev Alur and
  David L. Dill (ICALP 1990; *Theoretical Computer Science* **126**(2):183–235, 1994,
  `doi:10.1016/0304-3975(94)90010-8`). Landmark prior mechanizations include Simon Wimmer's
  Isabelle/HOL Archive of Formal Proofs `Timed_Automata` library and certified `MunTa` model
  checker, as well as Coq and Lean formalizations of timed transition systems.
- **Scope Notes:**
  - This development formalizes **finite-word** timed automata over dense non-negative rational
    time `ℚ≥0` with integer-bounded atomic and conjunctive clock constraints (`<`, `≤`, `=`, `≥`,
    `>`), exact clock-region bisimulation, finite region-automaton regularity, computable BFS
    emptiness decidability, and the exact `L_unit_gap` non-determinizability and complement
    non-closure theorems.
  - Infinite-word Büchi / Muller timed acceptance conditions (ω-timed languages with non-Zeno
    progress conditions), diagonal clock constraints `x - y ∼ c`, and the `PSPACE`-hardness lower
    bound for timed-automaton emptiness are outside the scope of these four modules.
-/

namespace PNP.TimedAutomataAlurDill94Atlas

open PNP.AD94TimedAutomata

/-! ## Bridge 1: Live `PNP.FiniteAutomata` DFA Regularity & Untimed vs. Timed Separation -/

/-- Direct finite-state `DFA` recognizing `untimeLang (timedLang A)` via the subset construction
    on `regionNFA A`. -/
def regionDFA {Q α : Type} [DecidableEq Q] [DecidableEq α] {k : ℕ}
    (A : TimedAut Q α k) : DFA α (Set (RegionState A)) :=
  (regionNFA A).toDFA

/-- The untimed language of every finite-location timed automaton is regular in Mathlib's and
    `PNP.FiniteAutomata`'s `Language.IsRegular` framework. -/
theorem ad94_untime_isRegular {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α] {k : ℕ}
    (A : TimedAut Q α k) :
    Language.IsRegular (untimeLang (timedLang A) : Language α) := by
  classical
  refine ⟨Set (RegionState A), inferInstance, regionDFA A, ?_⟩
  exact ad94_untime_regular A

/-- Complementing the accepting state set of any `DFA` recognizes the exact language complement. -/
theorem dfa_complement_accepts {α σ : Type} (D : DFA α σ) :
    (DFA.mk D.step D.start D.acceptᶜ).accepts = D.acceptsᶜ := by
  ext w
  rfl

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
    Directly unites `PNP.FiniteAutomata`'s concrete DFA compiler (`list_language_regular`,
    `decideWord_iff`) and untimed Rabin–Scott determinizability (`NFA.toDFA_correct`) + DFA
    complement closure (`dfa_complement_accepts`) with Alur–Dill's untime regularity
    (`ad94_untime_isRegular`), positive union/intersection closure (`timedLang_taUnion`,
    `timedLang_taInter`), and the sharp timed-automaton divergence: `DetTimedLang ⊊ TimedLang`
    and strict non-closure under complementation. -/
theorem bridge1_finite_automata_vs_timed_automata :
    -- (1) Untimed regular languages: finite-word lists compile to DFAs, every NFA determinizes,
    --     and every DFA complements:
    (∀ (α : Type) [DecidableEq α] (words : List (List α)),
      Language.IsRegular ({input | input ∈ words} : Language α) ∧
      ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    (∀ (α σ : Type) (M : NFA α σ), M.toDFA.accepts = M.accepts) ∧
    (∀ (α σ : Type) (D : DFA α σ), (DFA.mk D.step D.start D.acceptᶜ).accepts = D.acceptsᶜ) ∧
    -- (2) Every finite-location timed automaton projects to a regular untimed language via `regionDFA`:
    (∀ (Q α : Type) [Fintype Q] [DecidableEq Q] [DecidableEq α] (k : ℕ) (A : TimedAut Q α k),
      (regionDFA A).accepts = (untimeLang (timedLang A) : Language α) ∧
      Language.IsRegular (untimeLang (timedLang A) : Language α)) ∧
    -- (3) Timed languages are closed under union and intersection:
    (∀ (Q₁ Q₂ α : Type) [DecidableEq α] (k₁ k₂ : ℕ)
        (A : TimedAut Q₁ α k₁) (B : TimedAut Q₂ α k₂),
      timedLang (taUnion A B) = timedLang A ∪ timedLang B ∧
      timedLang (taInter A B) = timedLang A ∩ timedLang B) ∧
    -- (4) Yet unlike untimed finite automata, timed automata are strictly non-determinizable
    --     and strictly NOT closed under complementation:
    (∃ L : Set (TimedWord Unit), IsTimedLang L ∧ ¬ IsDetTimedLang L) ∧
    (∃ L : Set (TimedWord Unit), IsTimedLang L ∧ ¬ IsTimedLang { w | IsTimedWord w ∧ w ∉ L }) := by
  refine ⟨fun α _ words =>
      ⟨PNP.FiniteAutomata.list_language_regular words, PNP.FiniteAutomata.decideWord_iff words⟩,
    fun _ _ M => NFA.toDFA_correct,
    fun _ _ D => dfa_complement_accepts D,
    fun _ _ _ _ _ _ A => ⟨ad94_untime_regular A, ad94_untime_isRegular A⟩,
    fun _ _ _ _ _ _ A B => ⟨timedLang_taUnion A B, timedLang_taInter A B⟩,
    ad94_det_strict_subset_nondet.2,
    ad94_not_closed_under_complement.1⟩

/-! ## Bridge 2: `PNP.CKSAPTimeEqPSPACETheorem` — Region Quotient & Alternating Space -/

/-- **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):**
    Pairs Chandra–Kozen–Stockmeyer's alternating-time/space hierarchy (`sigma_in_dspace`,
    `alogspace_p_simulations`, `apspace_exptime_simulations`) with Alur–Dill's quantitative
    finite region-quotient cardinality (`ad94_region_card_le_alur_dill`, `card_regionState_le`),
    dense-time bisimulation (`ad94_region_delay_bisim`), and decidable finite-graph emptiness
    (`ad94_emptiness_decidable`). -/
theorem bridge2_cks_pspace_and_region_quotient :
    -- (1) CKS alternating-quantifier path-replay evaluation in deterministic space:
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
        ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    -- (2) Alur–Dill finite region-count upper bound and bisimulation:
    (∀ (k : ℕ) (c : Fin k → ℕ),
      Fintype.card (ClockRegion c) ≤ Nat.factorial k * 2 ^ k * ∏ x : Fin k, (2 * c x + 2)) ∧
    (∀ (k : ℕ) (c : Fin k → ℕ) (v w : Val k),
      RegionEquiv c v w → ∀ d : Time, ∃ d' : Time, RegionEquiv c (delayVal v d) (delayVal w d')) ∧
    -- (3) Finite region-state cardinality bound & decidable emptiness:
    (∀ (Q α : Type) [Fintype Q] [DecidableEq Q] [DecidableEq α] (k : ℕ) (A : TimedAut Q α k),
      Fintype.card (RegionState A) ≤ regionStateBound A ∧
      (decideTANonempty A = true ↔ (timedLang A).Nonempty)) := by
  refine ⟨fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1,
    fun _ c => ad94_region_card_le_alur_dill c,
    fun _ _ _ _ h d => ad94_region_delay_bisim h d,
    fun _ _ _ _ _ _ A => ⟨card_regionState_le A, ad94_emptiness_decidable A⟩⟩

/-! ## Bridge 3: `PNP.SelfReduciblePSPACE` — Decidable Region Reachability vs. QBF Oracles -/

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):**
    Contrasts unconditional decidability of timed-automaton reachability via finite region BFS
    (`ad94_emptiness_decidable`, `witness_sampleReachableTA_nonempty`, `witness_sampleEmptyTA_empty`)
    against the non-existence of a uniform polynomial-time oracle solver for self-reducible
    `OracleQBF.Sat` across collapsing oracles (`bstarQBF_collapsing`,
    `no_uniform_qbf_collapsing_solver`). -/
theorem bridge3_self_reducible_pspace_and_timed_emptiness :
    -- (1) Self-reducible PSPACE collapsing oracle & uniform-solver refutation:
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    -- (2) Exact timed-to-region emptiness reduction & executable BFS decider with witnesses:
    (∀ (Q α : Type) [Fintype Q] [DecidableEq Q] [DecidableEq α] (k : ℕ) (A : TimedAut Q α k),
      ((timedLang A).Nonempty ↔ ((regionNFA A).accepts : Set (List α)).Nonempty) ∧
      (decideTANonempty A = true ↔ (timedLang A).Nonempty)) ∧
    (decideTANonempty sampleReachableTA = true ∧
      decideTANonempty unitGapTA = true ∧
      timedLang sampleEmptyTA = ∅) := by
  refine ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
    fun _ _ _ _ _ _ A => ⟨ad94_emptiness_iff_region_nonempty A, ad94_emptiness_decidable A⟩,
    ⟨witness_sampleReachableTA_nonempty, witness_unitGapTA_nonempty, witness_sampleEmptyTA_empty⟩⟩

/-! ## Bridge 4: `PNP.SATTimeSpaceTradeoff` — Quotient Compression & Pigeonhole Lower Bounds -/

/-- **Bridge 4 (`PNP.SATTimeSpaceTradeoff`):**
    Pairs the time-space indirect-diagonalization ceiling (`indirect_diag_ceiling_barrier`,
    `indirect_diag_barrier_model`) with Alur–Dill's exact clock-region quotient bijection
    (`regionOf_repVal`, `regionOf_eq_iff_regionEquiv`), guard/reset/delay bisimulation, and
    finite-clock pigeonhole lower bounds (`ad94_no_detTA_recognizes_unitGap`,
    `ad94_no_ta_recognizes_noUnitGap`). -/
theorem bridge4_time_space_tradeoff_and_clock_bisimulation :
    -- (1) Indirect-diagonalization barrier model at `c = 2`:
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
    -- (2) Exact dense-time region quotient bijection & guard/reset congruence:
    (∀ (k : ℕ) (c : Fin k → ℕ) (r : ClockRegion c), regionOf c (repVal r) = r) ∧
    (∀ (k : ℕ) (c : Fin k → ℕ) (v w : Val k), regionOf c v = regionOf c w ↔ RegionEquiv c v w) ∧
    (∀ (k : ℕ) (c : Fin k → ℕ) (v w : Val k) (g : ClockConstr k) (R : Finset (Fin k)),
      RegionEquiv c v w → ConstrBoundedBy c g →
      (satConstr v g ↔ satConstr w g) ∧ RegionEquiv c (resetVal v R) (resetVal w R)) ∧
    -- (3) Unconditional finite-clock pigeonhole separations for `L_unit_gap` & `L_no_unit_gap`:
    (∀ (Q : Type) (k : ℕ) (A : TimedAut Q Unit k),
      IsDeterministic A → timedLang A ≠ L_unit_gap) ∧
    (∀ (Q : Type) (k : ℕ) (A : TimedAut Q Unit k), timedLang A ≠ L_no_unit_gap) := by
  refine ⟨PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
    fun D c ε a₀ hD hc hε ha =>
      let h := PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
      ⟨h.2.2.1, h.2.2.2.1⟩,
    fun _ _ r => regionOf_repVal r,
    fun _ c v w => regionOf_eq_iff_regionEquiv c v w,
    fun _ _ _ _ _ R h hb => ⟨ad94_region_guard_iff h hb, ad94_region_reset_congr h R⟩,
    fun _ _ A hdet => ad94_no_detTA_recognizes_unitGap A hdet,
    fun _ _ A => ad94_no_ta_recognizes_noUnitGap A⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Capstone Synthesis -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis` — Choice-Free Constructive & Timed Automata Capstone):**
    Unites all flagship Alur–Dill (1994) timed-automata theorems with the repository's
    unconditional constructive separations (`unconditional_constructive_separations_choice_free`). -/
theorem bridge5_timed_automata_and_unconditional_separations :
    -- (1) Full Alur–Dill 1994 timed automata theory (closure, bisimulation, regularity,
    --     decidable emptiness, strict non-determinizability, strict complement non-closure):
    (∀ (Q₁ Q₂ α : Type) [DecidableEq α] (k₁ k₂ : ℕ)
        (A : TimedAut Q₁ α k₁) (B : TimedAut Q₂ α k₂),
      timedLang (taUnion A B) = timedLang A ∪ timedLang B ∧
      timedLang (taInter A B) = timedLang A ∩ timedLang B) ∧
    (∀ (k : ℕ) (c : Fin k → ℕ),
      Fintype.card (ClockRegion c) ≤ Nat.factorial k * 2 ^ k * ∏ x : Fin k, (2 * c x + 2) ∧
      ∀ (v w : Val k), RegionEquiv c v w →
        ∀ d : Time, ∃ d' : Time, RegionEquiv c (delayVal v d) (delayVal w d')) ∧
    (∀ (Q α : Type) [Fintype Q] [DecidableEq Q] [DecidableEq α] (k : ℕ) (A : TimedAut Q α k),
      ((regionNFA A).accepts : Set (List α)) = untimeLang (timedLang A) ∧
      (decideTANonempty A = true ↔ (timedLang A).Nonempty)) ∧
    (timedLang unitGapTA = L_unit_gap ∧
      (∃ L : Set (TimedWord Unit), IsTimedLang L ∧ ¬ IsDetTimedLang L) ∧
      (∃ L : Set (TimedWord Unit), IsTimedLang L ∧ ¬ IsTimedLang { w | IsTimedWord w ∧ w ∉ L })) ∧
    -- (2) Repository unconditional constructive separations (`PNP.GrandBarrierSynthesis`):
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have huc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨fun _ _ _ _ _ _ A B => ⟨timedLang_taUnion A B, timedLang_taInter A B⟩,
    fun _ c => ⟨ad94_region_card_le_alur_dill c, fun _ _ h d => ad94_region_delay_bisim h d⟩,
    fun _ _ _ _ _ _ A => ⟨ad94_regionNFA_untime_eq A, ad94_emptiness_decidable A⟩,
    ⟨timedLang_unitGapTA, ad94_det_strict_subset_nondet.2, ad94_not_closed_under_complement.1⟩,
    huc.1, huc.2.1⟩

/-- **Bridge 5b (`PNP.GrandBarrierSynthesis` — Consistency-Conditional Four-Barrier Synthesis):**
    Pairs the full Alur–Dill 1994 timed-automata expressiveness & decidability package with
    `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under Peano consistency. -/
theorem bridge5_grand_barrier_and_timed_automata_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Alur–Dill 1994 full theorem bundle:
    (∀ (Q α : Type) [Fintype Q] [DecidableEq Q] [DecidableEq α] (k : ℕ) (A : TimedAut Q α k),
      Language.IsRegular (untimeLang (timedLang A) : Language α) ∧
      (decideTANonempty A = true ↔ (timedLang A).Nonempty)) ∧
    (timedLang unitGapTA = L_unit_gap ∧
      (∀ (Q : Type) (k : ℕ) (A : TimedAut Q Unit k), IsDeterministic A → timedLang A ≠ L_unit_gap) ∧
      (∀ (Q : Type) (k : ℕ) (A : TimedAut Q Unit k), timedLang A ≠ L_no_unit_gap)) ∧
    -- (2) Four-barrier synthesis (indirect-diagonalization ceiling & barrier model projection):
    ((∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) := by
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨fun _ _ _ _ _ _ A => ⟨ad94_untime_isRegular A, ad94_emptiness_decidable A⟩,
    ⟨timedLang_unitGapTA, fun _ _ A hdet => ad94_no_detTA_recognizes_unitGap A hdet,
      fun _ _ A => ad94_no_ta_recognizes_noUnitGap A⟩,
    ⟨h4.2.2.1.2.1, h4.2.2.1.2.2⟩⟩

end PNP.TimedAutomataAlurDill94Atlas
