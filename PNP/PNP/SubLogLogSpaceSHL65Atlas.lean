/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SHL65OfflineSpaceTMCore
import PNP.SHL65SubLogLogCollapseCore
import PNP.SHL65TightLogLogWitnessTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Stearns–Hartmanis–Lewis (1965) Sublogarithmic Space Threshold Atlas

This atlas module unifies the complete formalization of the **Stearns–Hartmanis–Lewis (1965)**
sublogarithmic space threshold theorem (R. E. Stearns, J. Hartmanis, & P. M. Lewis II,
*Hierarchies of memory limited computations*, 6th Annual Symposium on Switching Circuit Theory
and Logical Design (SWCT / FOCS 1965), pp. 179–190, `doi:10.1109/focs.1965.11`) with five live
complexity-theory modules in the `PNP` library:

1. `PNP.FiniteAutomata`: connects `DSPACE(o(log log n)) = REG` directly to finite-list and
   finite-diagonal regular languages.
2. `PNP.CKSAPTimeEqPSPACETheorem`: situates the sharp sublogarithmic ladder
   `REG = DSPACE(o(log log n)) ⊊ DSPACE(O(log log n))` below the `ALOGSPACE = P` and
   `APSPACE = EXPTIME` alternation-space hierarchy and depth-first `QBF`/`Σ_k` space bounds.
3. `PNP.SelfReduciblePSPACE`: contrasts the `O(log log n)` non-regular binary-counter witness
   against `PSPACE`-complete quantified Boolean formulas (`QBF`) and oracle-QBF collapse.
4. `PNP.SATTimeSpaceTradeoff`: contrasts unconditional sublogarithmic space collapse, linear
   space tape compression, and exponential space-to-time bounds against polynomial time-space
   tradeoff ceilings for `SAT`.
5. `PNP.GrandBarrierSynthesis`: integrates the SHL65 sublogarithmic-space threshold into the
   repository's unconditional separation panorama and four-barrier synthesis.

## Honest Scope & Prior-Art Disclosures

- **Strong (every-input) vs. weak (accepting-input) space convention:** This formalization uses
  the strong space convention (`RunsInSpace` / `InDSPACE`), requiring the off-line Turing machine
  to halt within space `S(|w|)` on every input `w`. Under weak space conventions (charging space
  only on accepting computations, or allowing non-halting rejections), subtleties arise at and
  below `log log n` (as analyzed in later literature by Alberts 1985 and Szepietowski 1994).
- **Deterministic vs. nondeterministic sublogarithmic space:** The collapse theorem proved here
  targets deterministic off-line Turing machines (`DSPACE(o(log log n)) = REG`). The analogous
  nondeterministic collapse (`NSPACE(o(log log n)) = REG`) under strong space conventions is a
  distinct extension not mechanized in this chain.
- **Prior-art credit:** General space-bounded machine models, alternation-space simulations, and
  halting-space constructions appear across `PNP.CKSAPTimeEqPSPACETheorem`,
  `PNP.Sipser80HaltingSpaceTheorem`, and broader Lean formal-complexity efforts such as
  `cslib-frontier`. This four-module chain specifically contributes the off-line TM crossing-sequence
  cut-and-paste core, the double-exponential `o(log log n)` space collapse to `REG`, the
  `O(log log n)` binary-counter non-regular witness, and linear space tape compression.
-/

set_option autoImplicit false

namespace PNP.SubLogLogSpaceSHL65Atlas

open PNP.SHL65OfflineSpaceTMCore
open PNP.SHL65SubLogLogCollapseCore
open PNP.SHL65TightLogLogWitnessTheorem

/-! ## Bridge 1 — Live `PNP.FiniteAutomata` Regular-Language Core -/

/-- **Bridge 1 (`shl65_finite_automata_bridge`):**
Connects the SHL65 sublogarithmic space collapse `DSPACE(o(log log n)) = REG` directly to
`PNP.FiniteAutomata`:
1. Every finite-list language (`PNP.FiniteAutomata.list_language_regular`) is regular and belongs
   to `InDSPACE S` for every space bound `S` with `∀ n, 1 ≤ S n` (even constant space `1`).
2. Every finite-diagonal language (`PNP.FiniteAutomata.diagonal_language_regular`) is regular and
   belongs to `InDSPACE S` for every space bound `S` with `∀ n, 1 ≤ S n`.
3. Conversely, every language in `InDSPACE S` for any `SubLogLog S` is regular, and strictly
   excludes the `O(log log n)` binary-counter witness `shlLogLogLang`. -/
theorem shl65_finite_automata_bridge :
    (∀ {α : Type} [DecidableEq α] (words : List (List α)) (S : ℕ → ℕ), (∀ n, 1 ≤ S n) →
      InDSPACE S ({input | input ∈ words} : Language α)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : ℕ) (S : ℕ → ℕ), (∀ n, 1 ≤ S n) →
      InDSPACE S ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) ∧
    (∀ {α : Type} (S : ℕ → ℕ), SubLogLog S → (∀ n, 1 ≤ S n) → ∀ L : Language α,
      InDSPACE S L ↔ Language.IsRegular L) ∧
    (InDSPACE logLogSpace shlLogLogLang ∧ ¬ Language.IsRegular shlLogLogLang) := by
  refine ⟨?_, ?_, ?_, shlLogLogLang_in_dspace_loglog, shlLogLogLang_not_regular⟩
  · intro α _ words S hS
    exact regular_subset_dspace hS (PNP.FiniteAutomata.list_language_regular words)
  · intro run p S hS
    exact regular_subset_dspace hS (PNP.FiniteAutomata.diagonal_language_regular run p)
  · intro α S hS hS1 L
    exact shl65_sub_loglog_space_eq_regular hS hS1 L

/-! ## Bridge 2 — Live `PNP.CKSAPTimeEqPSPACETheorem` Space & Alternation Ladder -/

/-- **Bridge 2 (`shl65_cks_space_ladder_bridge`):**
Situates the sharp sublogarithmic space threshold
`REG = DSPACE(o(log log n)) ⊊ DSPACE(O(log log n))` alongside the higher alternation-space
simulations from `PNP.CKSAPTimeEqPSPACETheorem` (`QBF` and `Σ_k` depth-first space bounds,
`NPSPACE ⊆ APSPACE`, and complement closure of `APSPACE` and `ALOGSPACE`). -/
theorem shl65_cks_space_ladder_bridge :
    (∀ S : ℕ → ℕ, SubLogLog S → (∀ n, 1 ≤ S n) → ∀ L : Language CounterSym,
      InDSPACE S L ↔ Language.IsRegular L) ∧
    (InDSPACE logLogSpace shlLogLogLang ∧ ¬ Language.IsRegular shlLogLogLang) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩
          qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
    (∀ {L : List Bool → Bool}, PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.APSPACE L) ∧
    (∀ {L : List Bool → Bool}, PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.APSPACE (fun x => !L x)) ∧
    (∀ {L : List Bool → Bool}, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE (fun x => !L x)) :=
  ⟨fun _ hS hS1 L => shl65_sub_loglog_space_eq_regular hS hS1 L,
   ⟨shlLogLogLang_in_dspace_loglog, shlLogLogLang_not_regular⟩,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
   fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1,
   fun h => PNP.CKSAPTimeEqPSPACETheorem.npspace_subset_apspace h,
   fun h => PNP.CKSAPTimeEqPSPACETheorem.apspace_compl h,
   fun h => PNP.CKSAPTimeEqPSPACETheorem.alogspace_compl h⟩

/-! ## Bridge 3 — Live `PNP.SelfReduciblePSPACE` QBF Contrast -/

/-- **Bridge 3 (`shl65_self_reducible_qbf_bridge`):**
Contrasts the unconditional sublogarithmic threshold (`o(log log n)` collapse to `REG`, with
`shlLogLogLang ∈ DSPACE(O(log log n)) \ REG`) against `PSPACE`-complete `QBF` properties in
`PNP.SelfReduciblePSPACE`: primitive-recursive `qbfWord`, the collapsing oracle `bstarQBF`, and
exact `OracleQBF` satisfiability correspondence. -/
theorem shl65_self_reducible_qbf_bridge :
    (InDSPACE logLogSpace shlLogLogLang ∧ ¬ Language.IsRegular shlLogLogLang) ∧
    (∀ S : ℕ → ℕ, SubLogLog S → ¬ InDSPACE S shlLogLogLang) ∧
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (∀ (A : List Bool → Bool) (xs : List Bool),
      PNP.SelfReduciblePSPACE.qbfOracleSatBool A xs = true ↔
        PNP.SelfReduciblePSPACE.OracleQBF.Sat A xs) ∧
    (∀ (A : List Bool → Bool) (n : ℕ),
      PNP.SelfReduciblePSPACE.OracleQBF.Sat A
          (PNP.SelfReduciblePSPACE.encodeOracleQBF (PNP.SelfReduciblePSPACE.testOracleQBF n)) ↔
        PNP.FreshBlock.BlockTrue A n) :=
  ⟨⟨shlLogLogLang_in_dspace_loglog, shlLogLogLang_not_regular⟩,
   shl65_loglog_nonregular_witness.2.2.1,
   PNP.SelfReduciblePSPACE.qbfWord_primrec,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.qbfOracleSatBool_iff_sat,
   PNP.SelfReduciblePSPACE.testOracleQBF_sat⟩

/-! ## Bridge 4 — Live `PNP.SATTimeSpaceTradeoff` Compression & Tradeoff Contrast -/

/-- **Bridge 4 (`shl65_sat_time_space_tradeoff_bridge`):**
Contrasts the unconditional space-compression, exponential time-from-space, and sublogarithmic
collapse results of Stearns–Hartmanis–Lewis (1965) against the polynomial time-space tradeoffs
and indirect-diagonalization ceilings for `SAT` in `PNP.SATTimeSpaceTradeoff`. -/
theorem shl65_sat_time_space_tradeoff_bridge :
    (∀ {α Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
      (M : OfflineSpaceTM α Q Γ) (S : ℕ → ℕ), RunsInSpace M S → ∀ c : ℕ, 0 < c →
      ∃ (Q' Γ' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (_ : Fintype Γ') (_ : DecidableEq Γ')
        (M' : OfflineSpaceTM α Q' Γ'),
        (∀ w, Accepts M' w ↔ Accepts M w) ∧
        (∀ w, Halts M' w ↔ Halts M w) ∧
        RunsInSpace M' (fun n => (S n + c - 1) / c + 2) ∧
        (∀ w, workSpace M' w ≤ (workSpace M w + c - 1) / c + 2)) ∧
    (∀ {α Q Γ : Type} [DecidableEq Q] [Fintype Q] [Fintype Γ]
      (M : OfflineSpaceTM α Q Γ) (w : List α) (s : ℕ),
      Halts M w → UsesAtMostSpace M w s →
      ∃ T < Fintype.card Q * (w.length + 2) * (s + 2) * (Fintype.card Γ) ^ s,
        M.isHalting (runCfg M w T).state) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang)
      (c ε : ℚ), 0 ≤ c → 0 ≤ ε →
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c ε →
      sys.D ^ 2 * c * (c + ε) < 2 → False) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang)
      (c ε : ℚ), 0 ≤ c → 0 ≤ ε →
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c ε →
      sys.D ^ 3 * c ^ 2 * (c + ε) < 2 → False) :=
  ⟨fun M S hRun c hc => shl65_linear_space_compression M S hRun c hc,
   fun M w s hh hsp => shl65_space_implies_exp_time_bound M w s hh hsp,
   fun sys _ _ hc hε hsat hexp =>
     PNP.SATTimeSpaceTradeoff.one_round_indirect_diag_contradiction sys hc hε hsat hexp,
   fun sys _ _ hc hε hsat hexp =>
     PNP.SATTimeSpaceTradeoff.two_round_indirect_diag_contradiction sys hc hε hsat hexp⟩

/-! ## Bridge 5 — Live `PNP.GrandBarrierSynthesis` Unconditional Separations & Barriers -/

/-- **Bridge 5 (`shl65_grand_barrier_synthesis_bridge`):**
Integrates the unconditional sublogarithmic-space threshold and space-hierarchy separation from
Stearns–Hartmanis–Lewis (1965) with the repository's choice-free unconditional separation
panorama and four-barrier synthesis in `PNP.GrandBarrierSynthesis`. -/
theorem shl65_grand_barrier_synthesis_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {α : Type} (S : ℕ → ℕ), SubLogLog S → (∀ n, 1 ≤ S n) → ∀ L : Language α,
      InDSPACE S L ↔ Language.IsRegular L) ∧
    (InDSPACE logLogSpace shlLogLogLang ∧ ¬ Language.IsRegular shlLogLogLang) ∧
    (∀ (M : SpaceHierarchyModel) (S₁ S₂ : ℕ → ℕ),
      M.Constructible S₂ → SpaceLittleO S₁ S₂ →
      ∃ L : Language Bool, M.InSpace S₂ L ∧ ¬ M.InSpace S₁ L) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) :=
  ⟨fun _ hS hS1 L => shl65_sub_loglog_space_eq_regular hS hS1 L,
   ⟨shlLogLogLang_in_dspace_loglog, shlLogLogLang_not_regular⟩,
   fun M S₁ S₂ hS₂ ho => shl65_space_hierarchy_separation M S₁ S₂ hS₂ ho,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1⟩

/-! ## Grand Synthesis Atlas Theorem -/

/-- **Grand Synthesis Atlas (`subLogLogSpaceSHL65_grand_atlas`):**
Master theorem bundling the complete Stearns–Hartmanis–Lewis (1965) sublogarithmic space
threshold formalization (`doi:10.1109/focs.1965.11`):
1. **Flagship Theorem 1 (`DSPACE(o(log log n)) = REG`):** every language decided in strong
   `o(log log n)` space collapses to constant space and is regular.
2. **Flagship Theorem 2 (`DSPACE(o(log log n)) = REG ⊊ DSPACE(O(log log n))`):** sharp threshold
   tightness witnessed by the concrete binary-counter language `shlLogLogLang` and off-line TM
   `shlLogLogTM`.
3. **Flagship Theorem 3 (Space-Time Bound, Space Hierarchy & Concrete Witnesses):** exponential
   time-from-space upper bound, space-hierarchy separation with non-vacuous polynomial instance,
   and kernel-verified witnesses including crossing-sequence cut-and-paste on `parityOfflineTM`.
4. **Live Five-Module Integration:** bridges to `PNP.FiniteAutomata`,
   `PNP.CKSAPTimeEqPSPACETheorem`, `PNP.SelfReduciblePSPACE`, `PNP.SATTimeSpaceTradeoff`, and
   `PNP.GrandBarrierSynthesis`. -/
theorem subLogLogSpaceSHL65_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1: `DSPACE(o(log log n)) = REG`
    (∀ {α : Type} (S : ℕ → ℕ), SubLogLog S → (∀ n, 1 ≤ S n) → ∀ L : Language α,
      InDSPACE S L ↔ Language.IsRegular L) ∧
    -- (2) Flagship Theorem 2: Sharp `Θ(log log n)` non-regular witness
    (InDSPACE logLogSpace shlLogLogLang ∧
      ¬ Language.IsRegular shlLogLogLang ∧
      ∀ S : ℕ → ℕ, SubLogLog S → ¬ InDSPACE S shlLogLogLang) ∧
    -- (3) Flagship Theorem 3: Exponential space-to-time bound, hierarchy, & concrete witnesses
    ((∀ {α Q Γ : Type} [DecidableEq Q] [Fintype Q] [Fintype Γ]
        (M : OfflineSpaceTM α Q Γ) (w : List α) (s : ℕ),
        Halts M w → UsesAtMostSpace M w s →
        ∃ T < Fintype.card Q * (w.length + 2) * (s + 2) * (Fintype.card Γ) ^ s,
          M.isHalting (runCfg M w T).state) ∧
      (∃ L : Language Bool,
        polySpaceHierarchyModel.InSpace (fun n => (n + 2) ^ 2) L ∧
        ¬ polySpaceHierarchyModel.InSpace (fun n => (n + 2) ^ 1) L) ∧
      (counterWord 3 = [.zero, .sep, .one, .sep, .one, .zero, .sep, .one, .one] ∧
        shlLogLogLang (counterWord 3) ∧
        Accepts shlLogLogTM (counterWord 3) ∧
        ¬ shlLogLogLang [.zero, .sep, .one, .zero] ∧
        Accepts parityOfflineTM [false] ∧
        UsesAtMostSpace parityOfflineTM [false] 1)) ∧
    -- (4) Linear space tape compression
    (∀ {α Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
      (M : OfflineSpaceTM α Q Γ) (S : ℕ → ℕ), RunsInSpace M S → ∀ c : ℕ, 0 < c →
      ∃ (Q' Γ' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (_ : Fintype Γ') (_ : DecidableEq Γ')
        (M' : OfflineSpaceTM α Q' Γ'),
        (∀ w, Accepts M' w ↔ Accepts M w) ∧
        (∀ w, Halts M' w ↔ Halts M w) ∧
        RunsInSpace M' (fun n => (S n + c - 1) / c + 2) ∧
        (∀ w, workSpace M' w ≤ (workSpace M w + c - 1) / c + 2)) ∧
    -- (5) Live 5-module bridges
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)) (S : ℕ → ℕ), (∀ n, 1 ≤ S n) →
        InDSPACE S ({input | input ∈ words} : Language α)) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩
            qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang)
        (c ε : ℚ), 0 ≤ c → 0 ≤ ε →
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c ε →
        sys.D ^ 2 * c * (c + ε) < 2 → False) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨fun _ hS hS1 L => shl65_sub_loglog_space_eq_regular hS hS1 L,
   ⟨shlLogLogLang_in_dspace_loglog, shlLogLogLang_not_regular,
    shl65_loglog_nonregular_witness.2.2.1⟩,
   ⟨fun M w s hh hsp => shl65_space_implies_exp_time_bound M w s hh hsp,
    polySpaceHierarchy_linear_lt_quadratic,
    ⟨counterWord_three_eq, counterWord_three_mem.1, counterWord_three_mem.2,
     invalid_successor_rejected.1,
     parityOfflineTM_cut_and_paste_witness.2.1,
     parityOfflineTM_cut_and_paste_witness.2.2⟩⟩,
   fun M S hRun c hc => shl65_linear_space_compression M S hRun c hc,
   ⟨shl65_finite_automata_bridge.1,
    shl65_cks_space_ladder_bridge.2.2.1,
    shl65_self_reducible_qbf_bridge.2.2.2.1,
    shl65_sat_time_space_tradeoff_bridge.2.2.1,
    shl65_grand_barrier_synthesis_bridge.2.2.2.1⟩⟩

end PNP.SubLogLogSpaceSHL65Atlas
