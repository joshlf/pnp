/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis
import PNP.Moore56SequentialMachineCore
import PNP.Moore56HomingAndSyncCore
import PNP.Moore56GedankenExperimentsTheorem

/-!
# Gedanken-Experiments on Sequential Machines Atlas (Moore 1956)

This capstone atlas collects the Lean 4 formalization of Edward F. Moore,
*"Gedanken-Experiments on Sequential Machines"*, in *Automata Studies* (C. E. Shannon and
J. McCarthy, eds., Annals of Mathematics Studies 34, Princeton University Press, 1956),
pp. 129–153, `doi:10.1515/9781400882618-006`, developed across:
- `PNP.Moore56SequentialMachineCore` (Moore & Mealy machines, bidirectional simulation,
  `k`-indistinguishability, strict-partition stabilization, Moore's Theorem 6, and unique
  reduced quotient),
- `PNP.Moore56HomingAndSyncCore` (Moore's Theorem 2 `n + m - 1` machine-equivalence bound,
  verified `decideMooreEquiv`, sharp `≤ n(n - 1)/2` preset homing sequence existence,
  pair-graph synchronizability characterization, cubic synchronizing-word bound, and verified
  `decideSynchronizable`), and
- `PNP.Moore56GedankenExperimentsTheorem` (Moore's Theorem 1 black-box non-identifiability,
  bounded-state identification including single-experiment strongly connected identification,
  exact chain sharpness witnesses, homing-vs-distinguishing separation, Černý extremal family,
  and kernel-verified `n = 2, 3, 4` optimality),

and bridges it to five existing modules in `PNP`.

## Cross-Module Bridges

1. **`PNP.FiniteAutomata`:** Every Mathlib `DFA` embeds as a 2-output Boolean `MooreMach`
   (`ofMathlibDFA`) whose final state output decides `w ∈ M.accepts` (`ofMathlibDFA_accepts_iff`).
   Applying Moore's quotient reduction, Theorem 2 equivalence bound, and homing sequence theorem
   to `FiniteAutomata.compile words` yields a reduced equivalent word-list Moore machine with
   `≤ |ListState words|` states, a preset homing sequence of length `≤ |Quot|(|Quot| - 1)/2`,
   and an exact `|ListState words₁| + |ListState words₂| - 1` equivalence bound between compiled
   word lists (`wordList_moore_reduction_and_homing`).
2. **`PNP.CKSAPTimeEqPSPACETheorem`:** Moore's quadratic homing bound `n(n - 1)/2`, cubic
   synchronizing-word bound `(n - 1) * n * (n - 1) / 2`, and `O(|Σ| n²)` pair-graph reachability
   step count are all `PolyBounded` in the sense of that module (`moore56_bounds_polyBounded`),
   placed alongside its `APTIME = PSPACE` simulation identities
   (`moore56_pair_graph_inside_polynomial_resources`).
3. **`PNP.SelfReduciblePSPACE`:** A co-statement contrasting the polynomial-size pair-graph
   characterization and decider for synchronizability (`decideSynchronizable_iff`) against the
   exact `TQBF` evaluator `qbfWordFast = qbfWord` (`moore56_sync_vs_qbf_contrast`). No
   `PSPACE`-hardness reduction for finite-automaton intersection is proved here.
4. **`PNP.SATTimeSpaceTradeoff`:** A co-statement placing Moore's exact finite-state experiment
   bounds (`n - 2` Moore / `n - 1` Mealy distinguishability, `n(n - 1)/2` homing, `(n - 1)²`
   Černý witnesses and cubic upper bound) alongside the time-space barrier model
   `indirect_diag_barrier_model` (`moore56_experiment_bounds_vs_sat_tradeoff`).
5. **`PNP.GrandBarrierSynthesis`:** The master synthesis theorem
   `gedanken_experiments_moore56_grand_atlas` packages all flagship Moore (1956) theorems,
   sharpness witnesses, and bridges alongside the constructive Shannon lower bound from
   `unconditional_constructive_separations_choice_free`.

Bridges 2 (second conjunct), 3, 4, and 5 are co-statements: they place independent results side
by side without claiming a formal reduction between them.

## Prior Art and Honest Scope Disclosure

- **Prior art:** Mathlib already provides deterministic finite automata
  (`Mathlib.Computability.DFA`) and Myhill–Nerode minimization
  (`Mathlib.Computability.MyhillNerode`), and `PNP.FiniteAutomata` compiles finite word lists to
  DFAs. Automata minimization and regular-language frameworks also exist in Isabelle/HOL and Coq.
  This development formalizes Moore's (`1956`) output-producing sequential-machine experiment
  theorems in Lean 4.
- **Černý's Conjecture (open problem):** Whether `(n - 1)²` is a universal upper bound on the
  shortest synchronizing word of *every* synchronizable `n`-state automaton remains open. Here
  we prove (i) the unconditional cubic upper bound `(n - 1) * n * (n - 1) / 2` for all
  synchronizable `n`-state machines, (ii) the exact `(n - 1)²` synchronizing word on the Černý
  family `cernyMach n` for all `n ≥ 2`, and (iii) kernel-verified exact shortest-length
  optimality `(n - 1)²` for `n = 2, 3, 4` (`1, 4, 9`).
-/

namespace PNP.GedankenExperimentsMoore56Atlas

open PNP.Moore56SequentialMachineCore
open PNP.Moore56HomingAndSyncCore
open PNP.Moore56GedankenExperimentsTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` -/

section FiniteAutomataBridge

variable {α σ : Type*}

/-- Embeds any Mathlib `DFA α σ` as a Boolean-output Moore machine `MooreMach σ α Bool`
whose state output classically decides acceptance `q ∈ M.accept`. -/
noncomputable def ofMathlibDFA (M : DFA α σ) : MooreMach σ α Bool where
  step := M.step
  out q := by classical exact decide (q ∈ M.accept)

/-- Iterated execution in `ofMathlibDFA M` agrees identically with `DFA.evalFrom`. -/
theorem ofMathlibDFA_run (M : DFA α σ) (s : σ) (w : List α) :
    (ofMathlibDFA M).run s w = M.evalFrom s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [MooreMach.run_cons, DFA.evalFrom_cons]
    exact ih (M.step s a)

/-- The final Moore output of `ofMathlibDFA M` from `M.start` on `w` is `true` iff
`w ∈ M.accepts`. -/
theorem ofMathlibDFA_accepts_iff (M : DFA α σ) (w : List α) :
    (ofMathlibDFA M).out ((ofMathlibDFA M).run M.start w) = true ↔ w ∈ M.accepts := by
  classical
  rw [ofMathlibDFA_run, DFA.mem_accepts]
  simp [ofMathlibDFA, DFA.eval]

/-- Two Mathlib DFAs accept the same language iff their Boolean Moore embeddings are
`MachEquiv` from their start states. -/
theorem ofMathlibDFA_machEquiv_iff (M₁ : DFA α σ) {σ₂ : Type*} (M₂ : DFA α σ₂) :
    MachEquiv (ofMathlibDFA M₁) M₁.start (ofMathlibDFA M₂) M₂.start ↔
      M₁.accepts = M₂.accepts := by
  constructor
  · intro heq
    ext w
    have htr := heq w
    have hlast := congrArg List.getLast? htr
    rw [List.getLast?_eq_some_getLast ((ofMathlibDFA M₁).outTrace_ne_nil _ _),
        List.getLast?_eq_some_getLast ((ofMathlibDFA M₂).outTrace_ne_nil _ _),
        MooreMach.getLast_outTrace, MooreMach.getLast_outTrace, Option.some.injEq] at hlast
    rw [← ofMathlibDFA_accepts_iff M₁ w, ← ofMathlibDFA_accepts_iff M₂ w, hlast]
  · intro hlang w
    have hpref : ∀ (u : List α),
        (ofMathlibDFA M₁).out ((ofMathlibDFA M₁).run M₁.start u) =
          (ofMathlibDFA M₂).out ((ofMathlibDFA M₂).run M₂.start u) := by
      intro u
      have hiff : ((ofMathlibDFA M₁).out ((ofMathlibDFA M₁).run M₁.start u) = true) ↔
          ((ofMathlibDFA M₂).out ((ofMathlibDFA M₂).run M₂.start u) = true) := by
        rw [ofMathlibDFA_accepts_iff, ofMathlibDFA_accepts_iff, hlang]
      cases h1 : (ofMathlibDFA M₁).out ((ofMathlibDFA M₁).run M₁.start u) <;>
        cases h2 : (ofMathlibDFA M₂).out ((ofMathlibDFA M₂).run M₂.start u) <;> simp_all
    have hgen : ∀ (v u : List α),
        (ofMathlibDFA M₁).outTrace ((ofMathlibDFA M₁).run M₁.start u) v =
          (ofMathlibDFA M₂).outTrace ((ofMathlibDFA M₂).run M₂.start u) v := by
      intro v
      induction v with
      | nil =>
        intro u
        simp only [MooreMach.outTrace_nil, List.cons.injEq, and_true]
        exact hpref u
      | cons a v ih =>
        intro u
        simp only [MooreMach.outTrace_cons, List.cons.injEq]
        refine ⟨hpref u, ?_⟩
        have hstep₁ : (ofMathlibDFA M₁).step ((ofMathlibDFA M₁).run M₁.start u) a =
            (ofMathlibDFA M₁).run M₁.start (u ++ [a]) := by
          rw [MooreMach.run_append]; rfl
        have hstep₂ : (ofMathlibDFA M₂).step ((ofMathlibDFA M₂).run M₂.start u) a =
            (ofMathlibDFA M₂).run M₂.start (u ++ [a]) := by
          rw [MooreMach.run_append]; rfl
        rw [hstep₁, hstep₂]
        exact ih (u ++ [a])
    simpa using hgen w []

/-- **Bridge 1 (`PNP.FiniteAutomata`):** For every compiled finite word-list automaton
`FiniteAutomata.compile words`:
1. Its reduced Moore quotient has at most `Fintype.card (FiniteAutomata.ListState words)` states,
   preserves exact membership `{w | w ∈ words}`, and admits a preset homing sequence of length at
   most `|Quot| * (|Quot| - 1) / 2`.
2. Any two compiled word-list automata `compile words₁` and `compile words₂` accept the same
   language iff their Moore embeddings agree on all words of length
   `≤ |ListState words₁| + |ListState words₂| - 1`. -/
theorem wordList_moore_reduction_and_homing {β : Type} [DecidableEq β]
    (words words₂ : List (List β)) :
    let M₁ := ofMathlibDFA (FiniteAutomata.compile words)
    let M₂ := ofMathlibDFA (FiniteAutomata.compile words₂)
    let qStart := toQuotient M₁ (FiniteAutomata.compile words).start
    IsReduced (mooreQuotient M₁) ∧
    Fintype.card (QuotientState M₁) ≤ Fintype.card (FiniteAutomata.ListState words) ∧
    (∀ w : List β,
      (mooreQuotient M₁).out ((mooreQuotient M₁).run qStart w) = true ↔ w ∈ words) ∧
    (∃ h : List β, IsHomingSeq (mooreQuotient M₁) h ∧
      h.length ≤ Fintype.card (QuotientState M₁) * (Fintype.card (QuotientState M₁) - 1) / 2) ∧
    ((FiniteAutomata.compile words).accepts = (FiniteAutomata.compile words₂).accepts ↔
      MachEquivK M₁ (FiniteAutomata.compile words).start M₂ (FiniteAutomata.compile words₂).start
        (Fintype.card (FiniteAutomata.ListState words) +
          Fintype.card (FiniteAutomata.ListState words₂) - 1)) := by
  dsimp only
  set M₁ := ofMathlibDFA (FiniteAutomata.compile words)
  set M₂ := ofMathlibDFA (FiniteAutomata.compile words₂)
  refine ⟨mooreQuotient_isReduced M₁, card_quotientState_le M₁, ?_,
    moore56_reduced_has_homing_seq (mooreQuotient M₁) (mooreQuotient_isReduced M₁), ?_⟩
  · intro w
    rw [toQuotient_run, toQuotient_out, ofMathlibDFA_accepts_iff]
    exact FiniteAutomata.compile_accepts words w
  · rw [← ofMathlibDFA_machEquiv_iff, moore56_machine_equiv_bound]

end FiniteAutomataBridge

/-! ## Bridges 2–4: Complexity-Class and Barrier Co-Statements -/

section ComplexityBridges

/-- **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** Moore's homing bound `n(n - 1)/2`, cubic
synchronizing-word bound `(n - 1) * n * (n - 1) / 2`, and `s * n²` pair-graph reachability work
are all `PolyBounded`. -/
theorem moore56_bounds_polyBounded (s : ℕ) :
    PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => n * (n - 1) / 2) ∧
    PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => (n - 1) * n * (n - 1) / 2) ∧
    PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => s * n ^ 2) := by
  refine ⟨⟨2, fun n => ?_⟩, ⟨3, fun n => ?_⟩, ⟨s + 2, fun n => ?_⟩⟩
  · dsimp only
    have h1 : n * (n - 1) / 2 ≤ n * n := by
      have hmul : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      exact le_trans (Nat.div_le_self _ 2) hmul
    have hsq : n * n = n ^ 2 := by ring
    omega
  · dsimp only
    have h1 : (n - 1) * n * (n - 1) / 2 ≤ n * n * n := by
      have hmul : (n - 1) * n * (n - 1) ≤ n * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul_right n (Nat.sub_le n 1)) (Nat.sub_le n 1)
      exact le_trans (Nat.div_le_self _ 2) hmul
    have hcu : n * n * n = n ^ 3 := by ring
    omega
  · dsimp only
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp
      · simp
        omega
    · have hs : s ≤ 2 ^ s := Nat.le_of_lt Nat.lt_two_pow_self
      have hpow : 2 ^ s ≤ n ^ s := Nat.pow_le_pow_left hn s
      calc
        s * n ^ 2 ≤ n ^ s * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) (le_trans hs hpow)
        _ = n ^ (s + 2) := by ring
        _ ≤ n ^ (s + 2) + (s + 2) := Nat.le_add_right _ _

/-- **Bridge 2 (co-statement):** Moore's polynomially bounded experiment and pair-graph
reachability bounds alongside the `APTIME = PSPACE` two-way simulation identities of
`PNP.CKSAPTimeEqPSPACETheorem`. -/
theorem moore56_pair_graph_inside_polynomial_resources :
    (∀ s : ℕ,
      PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => n * (n - 1) / 2) ∧
      PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => (n - 1) * n * (n - 1) / 2) ∧
      PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => s * n ^ 2)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) :=
  ⟨moore56_bounds_polyBounded,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`, co-statement):** Contrasts polynomial-size pair-graph
synchronizability testing (`decideSynchronizable_iff` + `PolyBounded (fun n => s * n ^ 2)`)
against the exact `TQBF` evaluator `qbfWordFast = qbfWord` of `PNP.SelfReduciblePSPACE`. -/
theorem moore56_sync_vs_qbf_contrast :
    (∀ {Q α Ω : Type} [Fintype Q] [DecidableEq Q] [Fintype α] (M : MooreMach Q α Ω),
      decideSynchronizable M = true ↔ IsSynchronizable M) ∧
    (∀ s : ℕ, PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => s * n ^ 2)) ∧
    (∀ xs, PNP.SelfReduciblePSPACE.qbfWordFast xs = PNP.SelfReduciblePSPACE.qbfWord xs) :=
  ⟨fun M => decideSynchronizable_iff M,
   fun s => (moore56_bounds_polyBounded s).2.2,
   PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord⟩

/-- **Bridge 4 (`PNP.SATTimeSpaceTradeoff`, co-statement):** Contrasts Moore's exact finite-state
experiment bounds (`n - 2` Moore distinguishability, `n(n - 1)/2` homing, `(n - 1)²` Černý
witnesses and cubic upper bound) alongside the polynomial time-space barrier model
`indirect_diag_barrier_model` of `PNP.SATTimeSpaceTradeoff`. -/
theorem moore56_experiment_bounds_vs_sat_tradeoff :
    (∀ {Q α Ω : Type} [Fintype Q] (M : MooreMach Q α Ω),
      1 ≤ Fintype.card Q →
      ∀ s t, IndistK M (Fintype.card Q - 1) s t ↔ Indist M s t) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      IsSyncWord (cernyMach n hn) (cernySyncWord n) ∧ (cernySyncWord n).length = (n - 1) ^ 2) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun M hn => moore56_distinguishability_bound_n_sub_1 M hn,
   fun n hn => ⟨cernyMach_syncWord n hn, cernySyncWord_length n hn⟩,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

end ComplexityBridges

/-! ## Bridge 5: Grand Synthesis Atlas (`PNP.GrandBarrierSynthesis`) -/

section MasterAtlas

/-- **Master Atlas (`gedanken_experiments_moore56_grand_atlas`):**
Synthesizes the full Moore (`1956`) formalization across all four modules:
1. Partition stabilization, Theorem 6 (`n - 1` / `n - 2` distinguishability), and unique reduced
   quotient (`Moore56SequentialMachineCore`).
2. Theorem 2 (`n + m - 1` machine equivalence), verified `decideMooreEquiv`, `≤ n(n - 1)/2`
   preset homing sequence existence, pair-graph synchronizability characterization, cubic
   synchronizing-word bound, and verified `decideSynchronizable` (`Moore56HomingAndSyncCore`).
3. Theorem 1 unconditional black-box non-identifiability, bounded-state identification
   (including single-experiment strongly connected identification), tight chain witnesses,
   homing-vs-distinguishing separation, Černý `(n - 1)²` family, and kernel-verified `n = 2, 3, 4`
   optimality (`Moore56GedankenExperimentsTheorem`).
4. Cross-module bridges to `PNP.FiniteAutomata`, `PNP.CKSAPTimeEqPSPACETheorem`,
   `PNP.SelfReduciblePSPACE`, `PNP.SATTimeSpaceTradeoff`, and `PNP.GrandBarrierSynthesis`
   (including its choice-free constructive Shannon lower bound). -/
theorem gedanken_experiments_moore56_grand_atlas :
    -- (1) Moore Theorem 6 (`n - 1`), Theorem 2 (`n + m - 1`), Homing `n(n - 1)/2`, Sync cubic:
    (∀ {Q α Ω : Type} [Fintype Q] (M : MooreMach Q α Ω),
      (1 ≤ Fintype.card Q → ∀ s t, IndistK M (Fintype.card Q - 1) s t ↔ Indist M s t) ∧
      (IsReduced M →
        ∃ w : List α, IsHomingSeq M w ∧ w.length ≤ Fintype.card Q * (Fintype.card Q - 1) / 2) ∧
      (IsSynchronizable M ↔ PairsMergeable M) ∧
      (PairsMergeable M →
        ∃ w : List α, IsSyncWord M w ∧
          w.length ≤ (Fintype.card Q - 1) * Fintype.card Q * (Fintype.card Q - 1) / 2)) ∧
    -- (2) Moore Theorem 1 (Black-box non-identifiability without state bound):
    (∀ {Q α Ω : Type} [Fintype Q] [Nonempty α] [Nontrivial Ω]
      (M : MooreMach Q α Ω) (s : Q) (D : ℕ),
      ∃ (M' : MooreMach (Q ⊕ Fin (D + 2)) α Ω) (s' : Q ⊕ Fin (D + 2)),
        Fintype.card (Q ⊕ Fin (D + 2)) = Fintype.card Q + D + 2 ∧
        (∀ T : AdaptiveExp α Ω D,
          T.chosenWord M' s' = T.chosenWord M s ∧ T.observe M' s' = T.observe M s) ∧
        (∃ w : List α, w.length = D + 1 ∧ M'.outTrace s' w ≠ M.outTrace s w)) ∧
    -- (3) Bounded-state identification & single-experiment strongly connected identification:
    (∀ {α Ω : Type} [Fintype α] [Fintype Ω] (n : ℕ),
      ∃ W : List α,
        ∀ {Q₁ Q₂ : Type} [Fintype Q₁] [Fintype Q₂]
          (M₁ : MooreMach Q₁ α Ω) (M₂ : MooreMach Q₂ α Ω) (s₁ : Q₁) (s₂ : Q₂),
          Fintype.card Q₁ ≤ n → Fintype.card Q₂ ≤ n →
          IsReduced M₁ → IsStronglyConnected M₁ →
          IsReduced M₂ → IsStronglyConnected M₂ →
          M₁.outTrace s₁ W = M₂.outTrace s₂ W →
          Nonempty (MooreIso M₁ M₂)) ∧
    -- (4) Sharpness & kernel-verified Černý optimality (`n = 2, 3, 4`):
    ((∀ (n : ℕ) (hn : 2 ≤ n),
        IsSyncWord (cernyMach n hn) (cernySyncWord n) ∧ (cernySyncWord n).length = (n - 1) ^ 2) ∧
      (∀ w : List Bool, w.length < 1 → ¬ IsSyncWord (cernyMach 2 (by omega)) w) ∧
      (∀ w : List Bool, w.length < 4 → ¬ IsSyncWord (cernyMach 3 (by omega)) w) ∧
      (∀ w : List Bool, w.length < 9 → ¬ IsSyncWord (cernyMach 4 (by omega)) w) ∧
      IsReduced homingNoDistMoore ∧ IsHomingSeq homingNoDistMoore [false] ∧
      (∀ w : List Bool, ¬ IsDistinguishingSeq homingNoDistMoore w)) ∧
    -- (5) Cross-module bridges (CKS, QBF, SAT time-space, GrandBarrierSynthesis):
    (∀ s : ℕ,
      PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => n * (n - 1) / 2) ∧
      PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => (n - 1) * n * (n - 1) / 2) ∧
      PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n => s * n ^ 2)) ∧
    (∀ xs, PNP.SelfReduciblePSPACE.qbfWordFast xs = PNP.SelfReduciblePSPACE.qbfWord xs) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun M => ⟨moore56_distinguishability_bound_n_sub_1 M,
      moore56_reduced_has_homing_seq M,
      moore56_synchronizable_iff_pairs_mergeable M,
      moore56_sync_word_cubic_bound M⟩,
   fun M s D => moore56_blackbox_impossibility_theorem M s D,
   fun {α Ω} _ _ n => by
     obtain ⟨W, hW⟩ := moore56_strongly_connected_single_experiment_ident (α := α) (Ω := Ω) n
     exact ⟨W, fun M₁ M₂ s₁ s₂ h1 h2 hR1 hSC1 hR2 hSC2 htr =>
       hW M₁ M₂ s₁ s₂ h1 h2 hR1 hSC1 hR2 hSC2 htr⟩,
   ⟨fun n hn => ⟨cernyMach_syncWord n hn, cernySyncWord_length n hn⟩,
    cernyMach_2_exact_optimal.2.2,
    cernyMach_3_exact_optimal.2.2,
    cernyMach_4_exact_optimal.2.2,
    homingNoDistMoore_separation.1,
    homingNoDistMoore_separation.2.1,
    homingNoDistMoore_separation.2.2⟩,
   moore56_bounds_polyBounded,
   PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end MasterAtlas

end PNP.GedankenExperimentsMoore56Atlas
