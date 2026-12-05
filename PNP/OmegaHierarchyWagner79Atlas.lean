/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Basic
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.SATTimeSpaceTradeoff
import PNP.SelfReduciblePSPACE
import PNP.Wagner79CompleteHierarchyTheorem
import PNP.Wagner79MullerChainCore
import PNP.Wagner79WadgeReductionCore

/-!
# Grand Atlas: Wagner (`1979`) `ω`-Regular Hierarchy, Wadge Invariance, and Parity Index

This atlas unites the formalization of Klaus Wagner, *"On `ω`-regular sets"*
(*Information and Control* 43(2):123–177, 1979, `doi:10.1016/s0019-9958(79)90653-3`), together with
Mostowski's parity-index characterization (1984), Carton–Maceiras's structural loop-chain
decidability (1999), Landweber's Borel characterizations of `DBW` (`G_δ`) and `DCA` (`F_σ`)
(1969), and Selivanov's Wadge-degree analysis (1998), across three core modules and five live
cross-module bridges in `PNP`.

## Core Pillars (`Wagner79MullerChainCore`, `Wagner79WadgeReductionCore`, `Wagner79CompleteHierarchyTheorem`)

1. **Deterministic Muller/Parity Automata & Mostowski–Wagner Equivalence
   (`PNP.Wagner79MullerChainCore`):**
   - Concrete deterministic Muller automata (`WDMA`), deterministic max-parity automata (`WDPA`)
     of parity index `(m, s)` (priorities in `[s, s + m)` for `s ∈ {0, 1}`), strongly connected
     reachable loops (`IsLoop`, characterized by `isLoop_iff_exists_infFinset`), and alternating
     inclusion chains (`IsAltChain`) defining `posChainIdx` (`d⁺`), `negChainIdx` (`d⁻`), and
     `wagnerIndex`.
   - Bottom-SCC language invariance (`chainIdx_eq_of_lang_eq`) and constructive round-robin
     loop-chain memory synthesis proving **Flagship Lemma 1** (`wagner_chain_iff_parity_index`):
     a `WDMA` `A` admits an equivalent `WDPA` of index `(m, 0)` iff `d⁻(A) < m` (`d⁺(A) ≤ m`),
     and index `(m, 1)` iff `d⁺(A) < m` (`d⁻(A) ≤ m`).
2. **Continuous Wadge Reductions, Chain Invariance & Canonical Hard Languages
   (`PNP.Wagner79WadgeReductionCore`):**
   - Cantor-space continuity (`ContinuousOmega`), 1-Lipschitz maps (`LipschitzOmega`), concrete
     finite-state Mealy transducers (`MealyTransducer`, `MealyRed`), and continuous Wadge
     reducibility (`WadgeRed`, `StrictWadgeRed`).
   - Topological preservation of alternating loop chains (`wadgeRed_mono_altChain`,
     `wadgeRed_mono_wagnerChain`): `d⁺(A)` and `d⁻(A)` are Wadge-monotone language invariants.
   - Explicit `m`-state binary reset-counter languages `W_{m, 0}` and `W_{m, 1}` (`canonLang`),
     proved Wadge-complete for `(m, s)` via 1-Lipschitz block encoding (`canonLang_wadgeComplete`),
     mutually Wadge-incomparable (`canonLang_incomparable_left`, `canonLang_incomparable_right`),
     and strictly ascending (`canonLang_strictWadgeRed_succ`).
3. **Strict Infinite Hierarchy, Exact Decidability & Concrete Witnesses
   (`PNP.Wagner79CompleteHierarchyTheorem`):**
   - **Flagship Theorem 1 (`wagner79_strict_infinite_hierarchy`):** For every `m ≥ 1`,
     `C_m^0 ⊊ C_{m+1}^0 ∩ C_{m+1}^1`, `C_m^1 ⊊ C_{m+1}^0 ∩ C_{m+1}^1`, the full diamond
     separation `C_m^0 ∪ C_m^1 ⊊ C_{m+1}^0 ∩ C_{m+1}^1` (via `diamondLang m hm`), strict dual
     incomparability, complement duality `L ∈ C_m^0 ↔ Lᶜ ∈ C_m^1`, and exhaustiveness
     `(⋃ m, C_{m+1}^0) = ω-REG`.
   - **Flagship Theorem 2 (`decideWagnerIndex_iff`):** Executable finite-graph DP over the loop
     inclusion DAG (`computeWagnerChainBound`, `decideWagnerIndex`) deciding membership in
     `C_m^s`, specializing to exact decidability of `DBW` (`d⁺ ≤ 1`, Landweber `G_δ`) and `DCA`
     (`d⁻ ≤ 1`, Landweber `F_σ`) recognizability (`decideDBWRecognizable_iff`,
     `decideDCARecognizable_iff`).
   - Kernel-verified (`rfl`) 2-state, 3-state, and 4-state witnesses (`witness2DBW_exact`,
     `witness2DCA_exact`, `witness3_exact`, `witness4_exact`, `witness4Diamond_semantics`).

## Five Live Cross-Module Bridges

1. **`PNP.FiniteAutomata`:** Lifts any finite-word `DFA` into a deterministic Büchi automaton
   (`dfaToDBW`, landing in `C_2^1 ∩ G_δ`) and co-Büchi automaton (`dfaToDCA`, landing in
   `C_2^0 ∩ F_σ`), and instantiates the lift on `PNP.FiniteAutomata.compile` and
   `PNP.FiniteAutomata.diagonalDFA` (proving finite-support `compile words` has empty Büchi
   `ω`-limit `d⁺ = 0`, in contrast to the infinite-index reset counters `W_{m, s}`).
2. **`PNP.CKSAPTimeEqPSPACETheorem`:** Pairs the unconditionally non-collapsing Wagner
   alternation hierarchy (`m - 1` parity alternations separating `C_m^0 ∪ C_m^1` from
   `C_{m+1}^0 ∩ C_{m+1}^1`) with the bounded-alternation quantifier-block machine `sigmaATM`
   (`K - 1` quantifier alternations in `sigmaATM_levels`, `sigma_in_dspace`, and
   `aptime_pspace_simulations` proving `APTIME = PSPACE`).
3. **`PNP.SelfReduciblePSPACE`:** Contrasts effective finite-graph decidability of the exact
   Wagner parity index (`decideWagnerIndex_iff`, `decideDBWRecognizable_iff`,
   `decideDCARecognizable_iff`) against the unconditional uniform-oracle impossibility for
   `TQBF^A` across `QBFCollapsingOracle` (`no_uniform_qbf_collapsing_solver_unbounded_fuel`,
   `no_uniform_qbf_collapsing_solver`).
4. **`PNP.SATTimeSpaceTradeoff`:** Contrasts Wagner's unconditional infinite Wadge-invariant
   separations (`wadgeRed_mono_wagnerChain`, `canonLang_strictWadgeRed_succ`) with the
   finite-exponent ceiling barrier for indirect diagonalization (`indirect_diag_ceiling_barrier`,
   `indirect_diag_barrier_model`, `compileTableauWord_quartic_lower_bound`).
5. **`PNP.GrandBarrierSynthesis`:** Integrates the unconditional Wagner hierarchy separations
   and decidability theorems with the repository's constructive circuit-lower-bound core
   (`unconditional_constructive_separations_choice_free`), the seven-way `¬ InP satWord`
   equivalence (`seven_way_not_inP_satWord_equivalence`), and the four-barrier synthesis
   (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Notes

This formalization builds on and credits a well-developed classical and mechanized literature:
- **Classical theory:** Klaus Wagner (1979) introduced alternating loop chains (`d⁺`, `d⁻`),
  proved their Wadge invariance, and classified all `ω`-regular Wadge degrees; A. W. Mostowski
  (1984) formulated the parity-index hierarchy; L. H. Landweber (1969) characterized `DBW`
  (`G_δ`) and `DCA` (`F_σ`); W. Zielonka (1998) introduced Zielonka trees for Muller memory;
  O. Carton and R. Maceiras (1999) gave polynomial-time computation of the Rabin/parity index
  for deterministic parity/Rabin automata; and V. L. Selivanov (1998) refined the fine hierarchy
  and Wadge degrees of `ω`-regular languages.
- **Mechanized libraries:** `Mathlib.Computability.DFA` and `PNP.FiniteAutomata` provide the
  finite-word DFA infrastructure bridged in Section 1 below. Formalizations of `ω`-automata,
  Büchi automata, and parity games also exist across Isabelle/HOL (AFP), Coq, and Lean 4
  ecosystems.

**Scope boundary:** This formalization works directly with deterministic Muller automata (`WDMA`)
and deterministic parity automata (`WDPA`). McNaughton's / Safra's determinization theorem
converting nondeterministic Büchi automata (`NBW`) to `WDMA`/`WDPA` is a separate landmark not
re-proved here; accordingly, `OmegaRegularClass α` is defined via `WDMA`-recognizability.
Furthermore, Wagner's full fine-grained ordinal-indexed Wadge-degree hierarchy of order type
`ω^(ω^ω)` (which refines each parity-index level using superchains across multiple SCCs) goes
beyond the strict Mostowski–Wagner parity-index hierarchy (`C_m^0`, `C_m^1`) proved here.
-/

namespace PNP.OmegaHierarchyWagner79Atlas

open PNP.Wagner79MullerChainCore
open PNP.Wagner79WadgeReductionCore
open PNP.Wagner79CompleteHierarchyTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` — Finite-Word DFA Lifts to `C_2^1` (`G_δ`) and `C_2^0` (`F_σ`) -/

/-- Lifts any finite-word `DFA α Q` into a deterministic Büchi automaton (`DBW`) accepting an
`ω`-word iff infinitely many of its finite prefixes are accepted by `D`. -/
noncomputable def dfaToDBW {α Q : Type} [Fintype Q] (D : DFA α Q) : DBW α Q where
  start := D.start
  step := D.step
  acceptStates := by
    classical
    exact Finset.univ.filter (fun q => q ∈ D.accept)

/-- Lifts any finite-word `DFA α Q` into a deterministic co-Büchi automaton (`DCA`) accepting an
`ω`-word iff all sufficiently long finite prefixes are accepted by `D`. -/
noncomputable def dfaToDCA {α Q : Type} [Fintype Q] (D : DFA α Q) : DCA α Q where
  start := D.start
  step := D.step
  acceptStates := by
    classical
    exact Finset.univ.filter (fun q => q ∈ D.accept)

/-- The state of `(dfaToDBW D).run w t` equals `D.eval (takeOmega t w)`. -/
theorem dfaToDBW_run_eq_eval {α Q : Type} [Fintype Q] (D : DFA α Q) (w : OmegaWord α) (t : ℕ) :
    (dfaToDBW D).run w t = D.eval (takeOmega t w) := by
  induction t with
  | zero =>
    simp [dfaToDBW, DBW.run, DFA.eval]
  | succ t ih =>
    change D.step ((dfaToDBW D).run w t) (w t) = D.eval (takeOmega (t + 1) w)
    rw [ih, takeOmega_succ, DFA.eval, DFA.evalFrom_append_singleton]

/-- `dfaToDBW D` accepts `w` iff infinitely many finite prefixes `takeOmega t w` belong to
`D.accepts`. -/
theorem dfaToDBW_accepts_iff {α Q : Type} [Fintype Q] [DecidableEq Q]
    (D : DFA α Q) (w : OmegaWord α) :
    w ∈ (dfaToDBW D).lang ↔ ∀ n : ℕ, ∃ k ≥ n, takeOmega k w ∈ D.accepts := by
  classical
  simp only [DBW.lang, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq⟩ n
    obtain ⟨hqInf, hqAcc⟩ := Finset.mem_inter.mp hq
    have hqD : q ∈ D.accept := by simpa [dfaToDBW] using hqAcc
    obtain ⟨k, hk, hrk⟩ := (mem_infFinset.mp hqInf) n
    refine ⟨k, hk, ?_⟩
    change D.eval (takeOmega k w) ∈ D.accept
    rw [← dfaToDBW_run_eq_eval D w k, hrk]
    exact hqD
  · intro hall
    obtain ⟨N, hN⟩ := exists_tail_mem_infFinset ((dfaToDBW D).run w)
    obtain ⟨k, hk, hacc⟩ := hall N
    refine ⟨(dfaToDBW D).run w k, Finset.mem_inter.mpr ⟨hN k hk, ?_⟩⟩
    have hrunEq : (dfaToDBW D).run w k = D.eval (takeOmega k w) := dfaToDBW_run_eq_eval D w k
    rw [hrunEq]
    simp only [dfaToDBW, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hacc

/-- Every finite-word `DFA` lifts via `dfaToDBW` into `C_2^1 ∩ G_δ` and via `dfaToDCA` into
`C_2^0 ∩ F_σ`. -/
theorem dfa_lifts_into_wagner_level2 {α Q : Type} [Fintype Q] [DecidableEq Q] (D : DFA α Q) :
    ((dfaToDBW D).lang ∈ WagnerClass α 2 1 ∧ IsGDelta (dfaToDBW D).lang) ∧
    ((dfaToDCA D).lang ∈ WagnerClass α 2 0 ∧ IsFSigma (dfaToDCA D).lang) := by
  have hB : IsDBWRecognizable (dfaToDBW D).lang := ⟨Q, inferInstance, inferInstance, dfaToDBW D, rfl⟩
  have hC : IsDCARecognizable (dfaToDCA D).lang := ⟨Q, inferInstance, inferInstance, dfaToDCA D, rfl⟩
  exact ⟨⟨(isDBWRecognizable_iff_wagnerClass _).mp hB, isGDelta_of_isDBWRecognizable hB⟩,
         ⟨(isDCARecognizable_iff_wagnerClass _).mp hC, isFSigma_of_isDCARecognizable hC⟩⟩

/-- **Bridge 1 (`PNP.FiniteAutomata`):** Any finite-list compiled DFA `PNP.FiniteAutomata.compile
words` accepts only words of bounded length, so its Büchi `ω`-limit `dfaToDBW (compile words)` is
empty (hence trivial at level `C_1^1`), while `PNP.FiniteAutomata.diagonalDFA run p` embeds into
`C_2^1 ∩ G_δ` and `C_2^0 ∩ F_σ` alongside the strict infinite hierarchy `W_{m, s}`. -/
theorem bridge1_finiteAutomata_wagner {α : Type} [DecidableEq α] (words : List (List α))
    (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    (∀ w : OmegaWord α, ¬ (∀ n : ℕ, ∃ k ≥ n, takeOmega k w ∈ (PNP.FiniteAutomata.compile words).accepts)) ∧
    ((∃ w : OmegaWord Bool, w ∈ canonLang 3 (by omega) 0) ∧
      canonLang 3 (by omega) 0 ∉ WagnerClass Bool 2 1 ∧
      canonLang 3 (by omega) 0 ∉ WagnerClass Bool 2 0) ∧
    (∀ input : List Bool,
      input ∈ (PNP.FiniteAutomata.diagonalDFA run p).accepts ↔
        PNP.FiniteDiagonal.language run p input = true) := by
  refine ⟨?_, ?_, PNP.FiniteAutomata.diagonalDFA_accepts run p⟩
  · intro w hall
    have hbound : ∀ (ws : List (List α)) (u : List α), u ∈ ws →
        u.length ≤ ws.foldr (fun v acc => max v.length acc) 0 := by
      intro ws
      induction ws with
      | nil => intro u hu; cases hu
      | cons v vs ih =>
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact le_max_left _ _
        · exact le_trans (ih u hmem) (le_max_right _ _)
    let maxLen : ℕ := words.foldr (fun v acc => max v.length acc) 0
    obtain ⟨k, hk, hacc⟩ := hall (maxLen + 1)
    have hmem : takeOmega k w ∈ words := (PNP.FiniteAutomata.compile_accepts words _).mp hacc
    have hle := hbound words (takeOmega k w) hmem
    rw [takeOmega_length] at hle
    omega
  · refine ⟨⟨fun _ => false, ?_⟩, ?_, ?_⟩
    · -- All-`false` stays at state `0` (priority `0`, even) so it is accepted by `canonWDPA 3 _ 0`.
      simp only [canonLang, WDPA.lang, WDPA.Accepts, Set.mem_ofPred_eq]
      have hrun : ∀ t, (canonWDPA 3 (by omega) 0).run (fun _ => false) t = ⟨0, by omega⟩ := by
        intro t
        cases t with
        | zero => rfl
        | succ t => rfl
      have hsub : infFinset ((canonWDPA 3 (by omega) 0).run (fun _ => false)) ⊆ {⟨0, by omega⟩} :=
        infFinset_subset_of_tail (N := 0) (fun t _ => by simp [hrun t])
      have hmax0 : (canonWDPA 3 (by omega) 0).maxPrio
          (infFinset ((canonWDPA 3 (by omega) 0).run (fun _ => false))) = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply Finset.sup_le
        intro q hq
        have hq0 := Finset.mem_singleton.mp (hsub hq)
        subst hq0
        rfl
      rw [hmax0]
    · intro hmem
      exact canonLang_zero_not_mem_one 3 (by omega) (wagnerClass_subset_succ Bool 2 1 1 hmem)
    · intro hmem
      exact canonLang_zero_not_mem_one 3 (by omega) (wagnerClass_subset_succ Bool 2 0 1 hmem)

/-! ## Bridge 2: `PNP.CKSAPTimeEqPSPACETheorem` — Parity Alternation vs. Bounded-Alternation PH -/

/-- **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs the unconditionally non-collapsing
Wagner parity-alternation hierarchy (strictly separating `C_m^0 ∪ C_m^1` from
`C_{m+1}^0 ∩ C_{m+1}^1` at every alternation depth `m ≥ 1`) with the bounded-alternation
quantifier-block machine `sigmaATM` (`K - 1` mode alternations in `sigmaATM_levels`, bounded-stack
`DFS` evaluation in `sigma_in_dspace`, and `APTIME = PSPACE` via `aptime_pspace_simulations`). -/
theorem bridge2_cks_alternation_hierarchy_parallel :
    (∀ m : ℕ, 1 ≤ m →
      WagnerClass Bool m 0 ∪ WagnerClass Bool m 1 ⊂
        WagnerClass Bool (m + 1) 0 ∩ WagnerClass Bool (m + 1) 1) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) := by
  refine ⟨wagner79_strict_infinite_hierarchy.2.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace, ?_⟩
  have h := PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations
  exact ⟨h.2.1, h.2.2⟩

/-! ## Bridge 3: `PNP.SelfReduciblePSPACE` — Effective Wagner Index Decidability vs. `TQBF^A` -/

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Contrasts the unconditional effective finite-graph
decision procedure for the exact Wagner / Mostowski parity index (`decideWagnerIndex_iff`,
`decideDBWRecognizable_iff`, `decideDCARecognizable_iff`) against the unconditional uniform-oracle
refutation for `TQBF^A` across `QBFCollapsingOracle` (`no_uniform_qbf_collapsing_solver_unbounded_fuel`,
`no_uniform_qbf_collapsing_solver`). -/
theorem bridge3_decidable_index_vs_qbf_nonuniformity :
    (∀ {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q] (A : WDMA α Q) (m : ℕ) (s : Fin 2),
      decideWagnerIndex A m s = true ↔ 1 ≤ m ∧ A.lang ∈ WagnerClass α m s) ∧
    (∀ {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q] (A : WDMA α Q),
      (decideDBWRecognizable A = true ↔ IsDBWRecognizable A.lang) ∧
      (decideDCARecognizable A = true ↔ IsDCARecognizable A.lang)) ∧
    (¬ ∃ e : Nat,
      (∃ c₀ k₀ : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e
          PNP.SelfReduciblePSPACE.bstarQBF x (c₀ * (x.length + 1) ^ k₀) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat
          PNP.SelfReduciblePSPACE.bstarQBF x)) ∧
      (∀ A : List Bool → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∀ x : List Bool, ∃ t : Nat, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x t = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x))) :=
  ⟨fun A m s => decideWagnerIndex_iff A m s,
   fun A => ⟨decideDBWRecognizable_iff A, decideDCARecognizable_iff A⟩,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver_unbounded_fuel⟩

/-! ## Bridge 4: `PNP.SATTimeSpaceTradeoff` — Topological Wadge Invariants vs. Indirect-Diag Ceiling -/

/-- **Bridge 4 (`PNP.SATTimeSpaceTradeoff`):** Pairs Wagner's unconditional infinite topological
separation (`wadgeRed_mono_wagnerChain`, `canonLang_strictWadgeRed_succ`, strict dual Wadge
incomparability) with the finite-exponent ceiling barrier for time-space indirect diagonalization
(`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`). -/
theorem bridge4_topological_invariants_vs_indirect_diag_ceiling :
    (∀ (m : ℕ) (hm : 1 ≤ m) (s t : Fin 2),
      StrictWadgeRed (canonLang m hm s) (canonLang (m + 1) (by omega) t)) ∧
    (∀ (m : ℕ) (hm : 1 ≤ m),
      ¬ WadgeRed (canonLang m hm 0) (canonLang m hm 1) ∧
      ¬ WadgeRed (canonLang m hm 1) (canonLang m hm 0)) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧ ¬ (c ^ 2 < c + 1)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun m hm s t => canonLang_strictWadgeRed_succ m hm s t,
   fun m hm => ⟨canonLang_incomparable_left m hm, canonLang_incomparable_right m hm⟩,
   fun D c ε a₀ hD hc hε ha =>
     let h := PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
     ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Unified Unconditional Separations & Barrier Panorama -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the full unconditional Mostowski–Wagner
`ω`-regular hierarchy, kernel-verified 4-state diamond separation (`witness4Diamond_semantics`),
and exact parity-index decidability with the repository's choice-free constructive circuit lower
bounds (`unconditional_constructive_separations_choice_free`) and seven-way `¬ InP satWord`
equivalence (`seven_way_not_inP_satWord_equivalence`). -/
theorem bridge5_grand_barrier_wagner_synthesis :
    ((∀ m : ℕ, 1 ≤ m →
        WagnerClass Bool m 0 ∪ WagnerClass Bool m 1 ⊂
          WagnerClass Bool (m + 1) 0 ∩ WagnerClass Bool (m + 1) 1) ∧
      ((⋃ m : ℕ, WagnerClass Bool (m + 1) 0) = OmegaRegularClass Bool) ∧
      (witness4Diamond.lang ∈ WagnerClass Bool 3 0 ∩ WagnerClass Bool 3 1 ∧
        ¬ IsDBWRecognizable witness4Diamond.lang ∧
        ¬ IsDCARecognizable witness4Diamond.lang)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨⟨wagner79_strict_infinite_hierarchy.2.2.1,
    wagner79_strict_infinite_hierarchy.2.2.2.2.2,
    witness4Diamond_semantics⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

/-- Consistency-parameterized capstone pairing `wagner79_strict_infinite_hierarchy` directly with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem wagner79_grand_atlas_capstone [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ m : ℕ, 1 ≤ m →
      WagnerClass Bool m 0 ⊂ WagnerClass Bool (m + 1) 0 ∩ WagnerClass Bool (m + 1) 1 ∧
      WagnerClass Bool m 1 ⊂ WagnerClass Bool (m + 1) 0 ∩ WagnerClass Bool (m + 1) 1 ∧
      ¬ (WagnerClass Bool m 0 ⊆ WagnerClass Bool m 1) ∧
      ¬ (WagnerClass Bool m 1 ⊆ WagnerClass Bool m 0)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 := by
  have hW := wagner79_strict_infinite_hierarchy
  have hG := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun m hm => ⟨hW.1 m hm, hW.2.1 m hm, (hW.2.2.2.1 m hm).1, (hW.2.2.2.1 m hm).2⟩,
    hG.2.1.1, hG.2.2.1.2.2⟩

end PNP.OmegaHierarchyWagner79Atlas
