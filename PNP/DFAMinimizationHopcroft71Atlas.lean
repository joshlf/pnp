/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis
import PNP.Hop71PartitionRefinementCore
import PNP.Hop71SmallerHalfWorklistCore
import PNP.Hop71NLogNComplexityTheorem

/-!
# Hopcroft (`1971`) DFA Minimization Atlas (`DFAMinimizationHopcroft71Atlas`)

This capstone module collects the formalization of John Hopcroft, *An `n log n` Algorithm for
Minimizing States in a Finite Automaton*, in *Theory of Machines and Computations* (Z. Kohavi &
A. Paz, eds.), Academic Press, pp. 189–196 (1971), `doi:10.1016/b978-0-12-417750-5.50022-1`,
developed in `PNP.Hop71PartitionRefinementCore`, `PNP.Hop71SmallerHalfWorklistCore`, and
`PNP.Hop71NLogNComplexityTheorem`, and connects it to five existing modules.

## Bridges

1. **`PNP.FiniteAutomata`:** every Mathlib `DFA` is converted to a `HopDFA` with the same language
   (`ofMathlibDFA_lang`); in particular the product-union word-list automata
   `FiniteAutomata.compile words` are minimized by `hopcroftMinimize`, which recognizes exactly
   `{w | w ∈ words}` and has at most as many states as the compiled automaton
   (`wordList_hopcroft_minimization`).
2. **`PNP.SelfReduciblePSPACE`:** a co-statement placing the `O(|Σ| n log n)` DFA bound next to
   the exact fast `TQBF` evaluator `qbfWordFast = qbfWord` (`dfa_minimization_vs_qbf_contrast`).
   No hardness result for NFA minimization is proved here.
3. **`PNP.CKSAPTimeEqPSPACETheorem`:** for every fixed alphabet size `s`, the work bound
   `n ↦ 3 · s · n · (log₂ n + 1)` is `PolyBounded` in the sense of that module
   (`hopcroft_work_polyBounded`), stated alongside its `APTIME = PSPACE` simulations.
4. **`PNP.SATTimeSpaceTradeoff`:** every Hopcroft trace keeps at most `|Σ| · |Q|` queued
   splitters and `|Q|` blocks (`hopcroft_linear_space_bound`), stated alongside the
   time-space barrier model `indirect_diag_barrier_model`.
5. **`PNP.GrandBarrierSynthesis`:** the master theorem
   `dfa_minimization_hopcroft71_grand_atlas` packages the above with the constructive Shannon
   lower bound from `unconditional_constructive_separations_choice_free`.

Bridges 2, 4, and 5 are co-statements: they place independent results side by side and do not
claim any reduction between them.

## Prior Art and Scope

Mathlib already contains deterministic automata (`Mathlib.Computability.DFA`) and a Myhill–Nerode
theorem (`Mathlib.Computability.MyhillNerode`). Hopcroft's algorithm was previously verified in
Isabelle/HOL by Lammich and Tuerk (*Applying Data Refinement for Monadic Programs to Hopcroft's
Algorithm*, ITP 2012), and minimal automata via Myhill–Nerode were developed in Coq by Doczkal,
Kaiser, and Smolka (*A Constructive Theory of Regular Languages in Coq*, CPP 2013). This module
is a Lean 4 development in that tradition, preceded by those prior mechanizations.

The `O(|Σ| n log n)` bound measures the abstract inverse-transition, splitter-scan, and pop
operations counted by `hopcroftWork`, not pointer-level RAM bit complexity (which carries an
additional `O(log n)` word-size factor).
-/

namespace PNP.DFAMinimizationHopcroft71Atlas

open PNP.Hop71PartitionRefinementCore PNP.Hop71SmallerHalfWorklistCore
open PNP.Hop71NLogNComplexityTheorem

section FiniteAutomataBridge

variable {α σ : Type*}

/-- Converts a Mathlib `DFA` into a `HopDFA` with classically decided acceptance. -/
noncomputable def ofMathlibDFA (M : DFA α σ) : HopDFA σ α where
  start := M.start
  step := M.step
  accept q := by classical exact decide (q ∈ M.accept)

/-- Evaluation in `ofMathlibDFA M` agrees with Mathlib's `DFA.evalFrom`. -/
theorem ofMathlibDFA_evalFrom (M : DFA α σ) (s : σ) (w : List α) :
    (ofMathlibDFA M).evalFrom s w = M.evalFrom s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
      rw [HopDFA.evalFrom_cons, DFA.evalFrom_cons]
      exact ih (M.step s a)

/-- `ofMathlibDFA M` accepts `w` iff `w ∈ M.accepts`. -/
theorem ofMathlibDFA_accepts (M : DFA α σ) (w : List α) :
    (ofMathlibDFA M).accepts w ↔ w ∈ M.accepts := by
  classical
  unfold HopDFA.accepts HopDFA.acceptsFrom
  rw [DFA.mem_accepts, ofMathlibDFA_evalFrom]
  change (ofMathlibDFA M).accept (M.evalFrom M.start w) = true ↔ M.evalFrom M.start w ∈ M.accept
  simp [ofMathlibDFA]

/-- `ofMathlibDFA M` recognizes exactly `M.accepts`. -/
theorem ofMathlibDFA_lang (M : DFA α σ) : (ofMathlibDFA M).lang = (M.accepts : Set (List α)) := by
  ext w
  exact ofMathlibDFA_accepts M w

/-- **Bridge 1 (`PNP.FiniteAutomata`):** Hopcroft's minimal DFA for the compiled word-list
automaton `FiniteAutomata.compile words` recognizes exactly `{w | w ∈ words}`, has at most as many
states as the compiled automaton, and has at most as many states as any finite DFA for that
language. -/
theorem wordList_hopcroft_minimization {β : Type} [DecidableEq β] [Fintype β]
    (words : List (List β)) [DecidableEq (FiniteAutomata.ListState words)] :
    (hopcroftMinimize (ofMathlibDFA (FiniteAutomata.compile words))).lang = {w | w ∈ words} ∧
    Fintype.card (HopMinState (ofMathlibDFA (FiniteAutomata.compile words))) ≤
      Fintype.card (FiniteAutomata.ListState words) ∧
    (∀ (Q' : Type) [Fintype Q'] (B : HopDFA Q' β), B.lang = {w | w ∈ words} →
      Fintype.card (HopMinState (ofMathlibDFA (FiniteAutomata.compile words))) ≤
        Fintype.card Q') := by
  have hlang : (ofMathlibDFA (FiniteAutomata.compile words)).lang = {w | w ∈ words} := by
    rw [ofMathlibDFA_lang]
    ext w
    exact FiniteAutomata.compile_accepts words w
  refine ⟨(hopcroftMinimize_lang _).trans hlang, hopcroftMinimize_card_le_self _,
    fun Q' _ B hB => hopcroftMinimize_card_le _ B (hB.trans hlang.symm)⟩

end FiniteAutomataBridge

section ComplexityBridges

/-- **Bridge 2 (`PNP.SelfReduciblePSPACE`, co-statement):** Hopcroft's `n log n` work bound for
every DFA over a finite alphabet, alongside the exact fast `TQBF` evaluator of that module. -/
theorem dfa_minimization_vs_qbf_contrast :
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α] (A : HopDFA Q α),
      hopcroftWork A (hopcroftLoop A).2 ≤
        3 * Fintype.card α * Fintype.card Q * (Nat.log 2 (Fintype.card Q) + 1)) ∧
    (∀ xs, PNP.SelfReduciblePSPACE.qbfWordFast xs = PNP.SelfReduciblePSPACE.qbfWord xs) :=
  ⟨fun A => hopcroftLoop_work_bound A, PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord⟩

/-- `log₂ n + 1 ≤ n` for every `n ≥ 1`. -/
theorem log_add_one_le_self (n : ℕ) (hn : 1 ≤ n) : Nat.log 2 n + 1 ≤ n := by
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_two_pow_self
  omega

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** for every fixed alphabet size `s`, Hopcroft's
work bound `n ↦ 3 · s · n · (log₂ n + 1)` is `PolyBounded`. -/
theorem hopcroft_work_polyBounded (s : ℕ) :
    PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => 3 * s * n * (Nat.log 2 n + 1)) := by
  refine ⟨3 * s + 2, fun n => ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp
    · simp
      omega
  · have hlog : Nat.log 2 n + 1 ≤ n := log_add_one_le_self n (by omega)
    have h3s : 3 * s ≤ 2 ^ (3 * s) := Nat.le_of_lt Nat.lt_two_pow_self
    have hpow : 2 ^ (3 * s) ≤ n ^ (3 * s) := Nat.pow_le_pow_left hn _
    calc 3 * s * n * (Nat.log 2 n + 1) ≤ 3 * s * n * n := Nat.mul_le_mul_left _ hlog
      _ ≤ n ^ (3 * s) * n * n := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          exact h3s.trans hpow
      _ = n ^ (3 * s + 2) := by ring
      _ ≤ n ^ (3 * s + 2) + (3 * s + 2) := Nat.le_add_right _ _

/-- **Bridge 3 (co-statement):** Hopcroft's polynomially bounded work alongside the
`APTIME = PSPACE` two-way simulation form of `PNP.CKSAPTimeEqPSPACETheorem`. -/
theorem hopcroft_inside_polynomial_resources :
    (∀ s : ℕ,
      PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => 3 * s * n * (Nat.log 2 n + 1))) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) :=
  ⟨hopcroft_work_polyBounded, PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩

/-- Every Hopcroft trace from `initState A` keeps at most `|Σ| · |Q|` queued splitters and at
most `|Q|` blocks. -/
theorem hopcroft_linear_space {Q α : Type*} [Fintype Q] [DecidableEq Q] [Fintype α]
    [DecidableEq α] {A : HopDFA Q α} {st_f : HopState Q α} {trace : List (Finset Q × α)}
    (hrun : HopRun A (initState A) st_f trace) :
    st_f.W.card ≤ Fintype.card α * Fintype.card Q ∧ st_f.P.blocks.card ≤ Fintype.card Q := by
  have heq := hrun.measure_eq (hopcroftInvariant_init A).worklist_valid
  have hinit := hopcroftMeasure_init_le A
  have hW : st_f.W.card ≤ hopcroftMeasure st_f := Nat.le_add_right _ _
  exact ⟨by omega, st_f.P.card_blocks_le⟩

/-- **Bridge 4 (`PNP.SATTimeSpaceTradeoff`, co-statement):** Hopcroft's linear worklist and
partition space, alongside the explicit time-space barrier model of that module. -/
theorem hopcroft_linear_space_bound :
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α] (A : HopDFA Q α),
      (hopcroftLoop A).1.W.card ≤ Fintype.card α * Fintype.card Q ∧
      (hopcroftLoop A).1.P.blocks.card ≤ Fintype.card Q) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun A => hopcroft_linear_space (hopcroftLoop_run A).1,
    PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

end ComplexityBridges

section MasterAtlas

/-- **Master Atlas (`dfa_minimization_hopcroft71_grand_atlas`):** Hopcroft's algorithm returns
the Nerode partition for every DFA, obeys the per-state logarithmic pop bound and the
`3 · |Σ| · |Q| · (log₂ |Q| + 1)` work bound, compiles exactly minimal unique DFAs, separates from
Moore's quadratic refinement on long chains, and is stated alongside the five bridge modules
(including the constructive Shannon lower bound of `PNP.GrandBarrierSynthesis`). -/
theorem dfa_minimization_hopcroft71_grand_atlas :
    -- (1) Correctness, halving, work bound, and minimal DFA compiler:
    (∀ {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α] (A : HopDFA Q α),
      hopcroftRefine A = nerodePartition A ∧
      (∀ (q : Q) (a : α), popCount q a (hopcroftLoop A).2 ≤ Nat.log 2 (Fintype.card Q) + 1) ∧
      hopcroftWork A (hopcroftLoop A).2 ≤
        3 * Fintype.card α * Fintype.card Q * (Nat.log 2 (Fintype.card Q) + 1) ∧
      (hopcroftMinimize A).lang = A.lang ∧
      (∀ (Q' : Type) [Fintype Q'] (B : HopDFA Q' α),
        B.lang = A.lang → Fintype.card (HopMinState A) ≤ Fintype.card Q') ∧
      (∀ (Q' : Type) [Fintype Q'] (B : HopDFA Q' α),
        B.lang = A.lang → Fintype.card Q' ≤ Fintype.card (HopMinState A) →
        Nonempty (DFAIso (hopcroftMinimize A) B))) ∧
    -- (2) Moore-versus-Hopcroft separation on unary chains with `n ≥ 64` states:
    (∀ m : ℕ, 63 ≤ m →
      (∀ k, moorePartition (chainDFA m) k = nerodePartition (chainDFA m) →
        (m - 1) * (m + 1) ≤ mooreWork (chainDFA m) k) ∧
      3 * (m + 1) * (Nat.log 2 (m + 1) + 1) < (m - 1) * (m + 1)) ∧
    -- (3) Concrete witnesses:
    (Fintype.card (HopMinState evenOnesDFA) = 2 ∧ Fintype.card (HopMinState mod3DFA) = 3 ∧
      Fintype.card (HopMinState redundant6DFA) = 2) ∧
    -- (4) Bridges:
    (∀ s : ℕ,
      PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => 3 * s * n * (Nat.log 2 n + 1))) ∧
    (∀ xs, PNP.SelfReduciblePSPACE.qbfWordFast xs = PNP.SelfReduciblePSPACE.qbfWord xs) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun A => ⟨hopcroft_returns_nerode_partition A,
      fun q a => popCount_le_log (hopcroftLoop_run A).1 q a,
      hopcroftLoop_work_bound A, hopcroftMinimize_lang A,
      fun _ _ B h => hopcroftMinimize_card_le A B h,
      fun _ _ B h hc => hopcroftMinimize_unique_iso A B h hc⟩,
    fun m hm => ⟨(moore_quadratic_vs_hopcroft_nlogn m hm).1,
      (moore_quadratic_vs_hopcroft_nlogn m hm).2.2⟩,
    ⟨evenOnes_minimal_card, mod3_minimal_card, redundant6_collapse.1⟩,
    hopcroft_work_polyBounded,
    PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord,
    PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end MasterAtlas

end PNP.DFAMinimizationHopcroft71Atlas
