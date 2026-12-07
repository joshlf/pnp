/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.HM85AlgebraicLawsAndDistinguishabilityTheorem
import PNP.HM85LTSAndBisimulationCore
import PNP.HM85ModalLogicAndHennessyMilnerCore
import PNP.SATTimeSpaceTradeoff
import PNP.SelfReduciblePSPACE

/-!
# Hennessy–Milner (1985) Bisimulation, Modal Logic, and Process Algebra Atlas

This atlas unifies the 4-module mechanization of Matthew Hennessy and Robin Milner,
*Algebraic laws for nondeterminism and concurrency* (*Journal of the ACM* 32(1):137–161,
January 1985, `doi:10.1145/2455.2460`), together with five cross-module bridges to published
modules in this repository covering deterministic finite automata (`PNP.FiniteAutomata`),
alternating game-tree semantics (`PNP.CKSAPTimeEqPSPACETheorem`), downward self-reducible
`PSPACE` (`PNP.SelfReduciblePSPACE`), alternating time–space indirect diagonalization
(`PNP.SATTimeSpaceTradeoff`), and unconditional constructive separations
(`PNP.GrandBarrierSynthesis`).

## Prior Art and Attribution

The semantic and algebraic theory mechanized here originates in Park's coinductive
characterization of strong bisimulation (1981), Milner's Calculus of Communicating Systems
(*A Calculus of Communicating Systems*, 1980; *Communication and Concurrency*, 1989), and
Hennessy & Milner (1985, `doi:10.1145/2455.2460`). Prior interactive-theorem-prover
mechanizations of Hennessy–Milner Logic, strong bisimulation, and finite CCS algebraic
completeness exist in Coq, Isabelle/HOL, Agda, and Lean, including Kripke-frame bisimulation
for provability logic in `FormalizedFormalLogic/Foundation`
(`Foundation/ProvabilityLogic/Kripke/Bisimulation.lean`) and labeled-transition-system work
in `leanprover/cslib`.

## 4-Module Architecture

1. **`PNP.HM85LTSAndBisimulationCore`**:
   Labeled transition systems (`LTS`), `ImageFinite`, `Deterministic`, strong bisimulation
   (`IsBisim`, `Bisim`), equivalence (`bisim_equivalence`), Tarski–Knaster greatest fixed point
   characterization (`bisim_iff_gfp` via `F_bisim`), finite-depth stratification (`BisimN`) with
   coinductive closure at `ω` under image-finiteness (`imageFinite_bisim_iff_forall_bisimN`),
   and a memoized early-exiting finite-state partition-refinement decider (`decideBisim`, proved
   sound and complete in `decideBisim_eq_true_iff_bisim`).
2. **`PNP.HM85ModalLogicAndHennessyMilnerCore`**:
   Hennessy–Milner Logic (`HML`, `hmlDepth`, `hmlSat`, `hmlEval`), modal-depth stratification
   with distinguishing formula construction (`distinguishFormula`, `finDistinguishFormula`,
   `hm85_bisimN_iff_hml_depth`), **Flagship Theorem 1** (`hm85_hennessy_milner_theorem`: on
   every image-finite LTS, `Bisim L s t ↔ ∀ φ, hmlSat L s φ ↔ hmlSat L t φ`), and the explicit
   infinitely-branching sharpness counterexample (`hm85_infinite_branching_counterexample`).
3. **`PNP.HM85AlgebraicLawsAndDistinguishabilityTheorem`**:
   Finite basic CCS (`Proc`, `ProcStep`, `procLTS`, `bisim_congr`), **Flagship Theorem 2**
   (`hm85_algebra_sound`, `hm85_algebra_complete`, `hm85_algebra_sound_and_complete`: exact
   soundness and completeness of the `A1`–`A4` axioms for strong bisimilarity on all finite
   processes), **Flagship Theorem 3** (`hm85_vending_machine_separation` and
   `hm85_left_distributivity_fails`: Milner's vending machines `a.(b.0 + c.0)` vs.
   `a.b.0 + a.c.0` separated by `⟨a⟩(⟨b⟩ ⊤ ∧ ⟨c⟩ ⊤)`), deterministic trace/bisimulation
   coincidence (`deterministic_bisim_iff_traceEquiv`), and kernel-verified `decide` witnesses.
4. **`PNP.BisimulationModalLogicHM85Atlas`** (this module):
   Aggregates the four HM85 pillars and establishes five cross-module bridges, including the
   exact deterministic `DFA` bisimulation = language equivalence theorem (`dfa_bisim_iff_lang_eq`)
   and an explicit CKS81 alternating-machine encoding of the Ehrenfeucht–Fraïssé / Stirling
   bisimulation game (`bisimGameATM`, `bisimGameATM_eval_iff_not_bisimN`,
   `bisimGameATM_eval_iff_not_bisim`).

## Honest Scope

- **Finite basic CCS fragment (`0`, `a.P`, `P + Q`):** Algebraic completeness
  (`hm85_algebra_sound_and_complete`) covers the finite nondeterministic process fragment
  axiomatized by `A1`–`A4` (commutativity, associativity, idempotence, and `0`-identity).
- **Out of scope:** Parallel composition (`P | Q`) with Milner's expansion law, restriction
  and relabelling operators, guarded recursion / infinite-state process terms, and weak /
  observational bisimulation with Milner's silent-action `τ`-laws are outside the scope of
  this 4-module mechanization.
-/

namespace PNP.BisimulationModalLogicHM85Atlas

open PNP.HM85LTSAndBisimulationCore
open PNP.HM85ModalLogicAndHennessyMilnerCore
open PNP.HM85AlgebraicLawsAndDistinguishabilityTheorem

/-! ## Section 1: The Four Hennessy–Milner (1985) Pillars -/

/-- **Pillar 1 (`hm85_lts_gfp_and_decider_pillar`):**
Strong bisimilarity is an equivalence relation equal to the Tarski–Knaster greatest fixed
point of `F_bisim`, closes at `ω` under image-finiteness, and is exactly decided on finite
state spaces by memoized partition refinement (`decideBisim`). -/
theorem hm85_lts_gfp_and_decider_pillar :
    (∀ {S Act : Type} (L : LTS S Act), Equivalence (Bisim L)) ∧
    (∀ {S Act : Type} (L : LTS S Act) (s t : S), Bisim L s t ↔ (F_bisim L).gfp (s, t)) ∧
    (∀ {S Act : Type} {L : LTS S Act}, ImageFinite L →
      ∀ s t : S, Bisim L s t ↔ ∀ n : ℕ, BisimN L n s t) ∧
    (∀ {m k : ℕ} (L : FinLTS m k) (s t : Fin m),
      decideBisim L s t = true ↔ Bisim L.toLTS s t) :=
  ⟨fun L => bisim_equivalence L,
   fun L s t => bisim_iff_gfp L s t,
   fun hfin s t => imageFinite_bisim_iff_forall_bisimN hfin s t,
   fun L s t => decideBisim_eq_true_iff_bisim L s t⟩

/-- **Pillar 2 (`hm85_modal_logic_and_sharpness_pillar`):**
Modal-depth stratification (`BisimN L n ↔ HMLEquivN L n`), Flagship Theorem 1 (Hennessy–Milner
Theorem on image-finite LTSs), and the infinitely-branching sharpness counterexample proving
image-finiteness is indispensable. -/
theorem hm85_modal_logic_and_sharpness_pillar :
    (∀ {S Act : Type} {L : LTS S Act}, ImageFinite L →
      ∀ (n : ℕ) (s t : S), BisimN L n s t ↔ HMLEquivN L n s t) ∧
    (∀ {S Act : Type} {L : LTS S Act}, ImageFinite L →
      ∀ s t : S, Bisim L s t ↔ (∀ φ : HML Act, hmlSat L s φ ↔ hmlSat L t φ)) ∧
    (¬ ImageFinite infBranchLTS ∧
      (∀ n : ℕ, BisimN infBranchLTS n .p .q) ∧
      (∀ φ : HML Unit, hmlSat infBranchLTS .p φ ↔ hmlSat infBranchLTS .q φ) ∧
      ¬ Bisim infBranchLTS .p .q) :=
  ⟨fun hfin n s t => hm85_bisimN_iff_hml_depth hfin n s t,
   fun hfin s t => hm85_hennessy_milner_theorem hfin s t,
   hm85_infinite_branching_counterexample⟩

/-- **Pillar 3 (`hm85_algebraic_completeness_pillar`):**
Bisimilarity congruence on finite CCS processes and Flagship Theorem 2 (exact soundness and
completeness of the `A1`–`A4` axioms for strong bisimilarity over every action alphabet). -/
theorem hm85_algebraic_completeness_pillar :
    (∀ (Act : Type), ImageFinite (procLTS Act)) ∧
    (∀ {Act : Type} (P Q : Proc Act), Bisim (procLTS Act) P Q ↔ HMEq P Q) ∧
    HMEq
      (.choice vendingChoice
        (.choice (.act .coin (.choice (.act .tea .nil) (.act .coffee .nil))) .nil))
      vendingChoice :=
  ⟨procLTS_imageFinite,
   fun P Q => hm85_algebra_sound_and_complete P Q,
   vending_hmEq_derivation_witness⟩

/-- **Pillar 4 (`hm85_trace_separation_and_witnesses_pillar`):**
Deterministic coincidence of trace equivalence and bisimilarity, Flagship Theorem 3 (Milner's
vending-machine separation and failure of left-distributivity), and kernel-verified `decide`
witnesses for `decideBisim` and `hmlEval`. -/
theorem hm85_trace_separation_and_witnesses_pillar :
    (∀ {S Act : Type} {L : LTS S Act}, Deterministic L →
      ∀ s t : S, Bisim L s t ↔ TraceEquiv L s t) ∧
    (TraceEquiv (procLTS VendAct) vendingChoice vendingSplit ∧
      hmlSat (procLTS VendAct) vendingChoice vendingDistinguisher ∧
      ¬ hmlSat (procLTS VendAct) vendingSplit vendingDistinguisher ∧
      ¬ Bisim (procLTS VendAct) vendingChoice vendingSplit) ∧
    (¬ HMEq vendingChoice vendingSplit ∧
      ¬ (∀ (a : VendAct) (P Q : Proc VendAct),
          HMEq (.act a (.choice P Q)) (.choice (.act a P) (.act a Q))) ∧
      ¬ (∀ (a : VendAct) (P Q : Proc VendAct),
          Bisim (procLTS VendAct) (.act a (.choice P Q)) (.choice (.act a P) (.act a Q)))) ∧
    (decideBisim vendingFinLTS 0 2 = false ∧ ¬ Bisim vendingFinLTS.toLTS 0 2) ∧
    (decideBisim vendingFinLTS 0 5 = true ∧ Bisim vendingFinLTS.toLTS 0 5) ∧
    (hmlEval vendingFinLTS 0 vendingFinDistinguisher = true ∧
      hmlEval vendingFinLTS 2 vendingFinDistinguisher = false ∧
      hmlSat vendingFinLTS.toLTS 0 vendingFinDistinguisher ∧
      ¬ hmlSat vendingFinLTS.toLTS 2 vendingFinDistinguisher) :=
  ⟨fun hdet s t => deterministic_bisim_iff_traceEquiv hdet s t,
   hm85_vending_machine_separation,
   hm85_left_distributivity_fails,
   vendingFinLTS_not_bisim_witness,
   vendingFinLTS_bisim_witness,
   vendingFinLTS_hmlEval_witness⟩

/-! ## Section 2: Cross-Module Bridges -/

/-! ### Bridge 1: Deterministic Finite Automata (`PNP.FiniteAutomata`) -/

/-- Encodes any `DFA α σ` as a deterministic labeled transition system over `Option α`:
- `some c` transitions deterministically `s ↦ M.step s c`,
- `none` is an acceptance probe self-loop `s ↦ s` enabled iff `s ∈ M.accept`. -/
def dfaLTS {α σ : Type*} (M : DFA α σ) : LTS σ (Option α) where
  step s a t :=
    match a with
    | none => s ∈ M.accept ∧ t = s
    | some c => t = M.step s c

/-- Every DFA transition system is deterministic. -/
theorem dfaLTS_deterministic {α σ : Type*} (M : DFA α σ) : Deterministic (dfaLTS M) := by
  intro s a t₁ t₂ h₁ h₂
  cases a with
  | none => exact h₁.2.trans h₂.2.symm
  | some c => exact h₁.trans h₂.symm

/-- Every DFA transition system is image-finite. -/
theorem dfaLTS_imageFinite {α σ : Type*} (M : DFA α σ) : ImageFinite (dfaLTS M) :=
  deterministic_imageFinite (dfaLTS_deterministic M)

/-- Helper: executing the input word `w` followed by the acceptance probe `none` in `dfaLTS M`
succeeds from state `s` iff `M.evalFrom s w ∈ M.accept`. -/
private theorem dfaLTS_hasTrace_accept_iff {α σ : Type*} (M : DFA α σ) :
    ∀ (w : List α) (s : σ),
      HasTrace (dfaLTS M) s (w.map some ++ [none]) ↔ M.evalFrom s w ∈ M.accept
  | [], s => by
      simp only [List.map_nil, List.nil_append, DFA.evalFrom_nil]
      constructor
      · intro h
        cases h with
        | cons hstep _ => exact hstep.1
      · intro hs
        exact HasTrace.cons ⟨hs, rfl⟩ (HasTrace.nil s)
  | a :: ws, s => by
      simp only [List.map_cons, List.cons_append, DFA.evalFrom_cons]
      constructor
      · intro h
        cases h with
        | cons hstep hrest =>
            have hnext : _ = M.step s a := hstep
            rw [hnext] at hrest
            exact (dfaLTS_hasTrace_accept_iff M ws (M.step s a)).mp hrest
      · intro hacc
        exact HasTrace.cons rfl ((dfaLTS_hasTrace_accept_iff M ws (M.step s a)).mpr hacc)

/-- **Deterministic `DFA` Bisimulation = Language Equivalence (`dfa_bisim_iff_lang_eq`):**
Two states of any deterministic finite automaton `M : DFA α σ` are strongly bisimilar in
`dfaLTS M` if and only if they accept the exact same residual language (Myhill–Nerode
equivalence). -/
theorem dfa_bisim_iff_lang_eq {α σ : Type*} (M : DFA α σ) (s t : σ) :
    Bisim (dfaLTS M) s t ↔
      ∀ w : List α, M.evalFrom s w ∈ M.accept ↔ M.evalFrom t w ∈ M.accept := by
  constructor
  · intro hbis w
    have htr := bisim_imp_traceEquiv hbis (w.map some ++ [none])
    exact (dfaLTS_hasTrace_accept_iff M w s).symm.trans
      (htr.trans (dfaLTS_hasTrace_accept_iff M w t))
  · intro hlang
    refine bisim_coind
      (R := fun x y => ∀ w : List α, M.evalFrom x w ∈ M.accept ↔ M.evalFrom y w ∈ M.accept)
      ?_ hlang
    intro x y hxy
    refine ⟨fun a x' hx' => ?_, fun a y' hy' => ?_⟩
    · cases a with
      | none =>
          obtain ⟨hx_acc, rfl⟩ := hx'
          have hy_acc : y ∈ M.accept := (hxy []).mp hx_acc
          exact ⟨y, ⟨hy_acc, rfl⟩, hxy⟩
      | some c =>
          have hx_eq : x' = M.step x c := hx'
          subst hx_eq
          refine ⟨M.step y c, rfl, fun w => ?_⟩
          simpa only [DFA.evalFrom_cons] using hxy (c :: w)
    · cases a with
      | none =>
          obtain ⟨hy_acc, rfl⟩ := hy'
          have hx_acc : x ∈ M.accept := (hxy []).mpr hy_acc
          exact ⟨x, ⟨hx_acc, rfl⟩, hxy⟩
      | some c =>
          have hy_eq : y' = M.step y c := hy'
          subst hy_eq
          refine ⟨M.step x c, rfl, fun w => ?_⟩
          simpa only [DFA.evalFrom_cons] using hxy (c :: w)

/-- On any DFA, strong bisimilarity, trace equivalence, and residual language equivalence all
coincide. -/
theorem dfa_bisim_iff_traceEquiv {α σ : Type*} (M : DFA α σ) (s t : σ) :
    Bisim (dfaLTS M) s t ↔ TraceEquiv (dfaLTS M) s t :=
  deterministic_bisim_iff_traceEquiv (dfaLTS_deterministic M) s t

/-- **Bridge 1 (`hm85_bridge_finite_automata`):**
Connects Hennessy–Milner bisimulation to `PNP.FiniteAutomata`: on any DFA (and in particular on
every compiled finite-word DFA `PNP.FiniteAutomata.compile words`), strong bisimulation equals
residual language equivalence and trace equivalence (`Bisim ↔ TraceEquiv ↔ LangEq`), whereas on
nondeterministic processes `TraceEquiv` is strictly coarser than `Bisim`
(`hm85_vending_machine_separation`). -/
theorem hm85_bridge_finite_automata :
    (∀ {α σ : Type} (M : DFA α σ) (s t : σ),
      Bisim (dfaLTS M) s t ↔
        ∀ w : List α, M.evalFrom s w ∈ M.accept ↔ M.evalFrom t w ∈ M.accept) ∧
    (∀ {α σ : Type} (M : DFA α σ) (s t : σ),
      Bisim (dfaLTS M) s t ↔ TraceEquiv (dfaLTS M) s t) ∧
    (∀ {α : Type} [DecidableEq α] (words : List (List α))
        (s : PNP.FiniteAutomata.ListState words),
      Bisim (dfaLTS (PNP.FiniteAutomata.compile words)) s
        (PNP.FiniteAutomata.compile words).start ↔
          ∀ w : List α,
            (PNP.FiniteAutomata.compile words).evalFrom s w ∈
              (PNP.FiniteAutomata.compile words).accept ↔ w ∈ words) ∧
    (TraceEquiv (procLTS VendAct) vendingChoice vendingSplit ∧
      ¬ Bisim (procLTS VendAct) vendingChoice vendingSplit) := by
  refine ⟨fun M s t => dfa_bisim_iff_lang_eq M s t,
          fun M s t => dfa_bisim_iff_traceEquiv M s t, ?_,
          hm85_vending_machine_separation.1,
          hm85_vending_machine_separation.2.2.2⟩
  intro α _ words s
  rw [dfa_bisim_iff_lang_eq]
  constructor
  · intro h w
    exact (h w).trans (PNP.FiniteAutomata.compile_accepts words w)
  · intro h w
    exact (h w).trans (PNP.FiniteAutomata.compile_accepts words w).symm

/-! ### Bridge 2: Ehrenfeucht–Fraïssé / Bisimulation Games as CKS81 `ATM`s -/

/-- Configurations of the two-player Ehrenfeucht–Fraïssé / Stirling bisimulation game on a
finite-state LTS `FinLTS m k`:
- `spoiler s t` (existential): Spoiler chooses a side, an action `a`, and a move,
- `dupL s' a t` (universal): Duplicator must respond from `t` along `a` (Spoiler wins iff
  every response `t'` lets Spoiler win from `(s', t')`),
- `dupR s a t'` (universal): symmetric response from `s` along `a`. -/
inductive BisimGameCfg (m k : ℕ) where
  -- Spoiler's turn comparing states `s` and `t` (existential configuration).
  | spoiler (s t : Fin m) : BisimGameCfg m k
  -- Duplicator's turn matching left move `s --a--> s'` from `t` (universal configuration).
  | dupL (s' : Fin m) (a : Fin k) (t : Fin m) : BisimGameCfg m k
  -- Duplicator's turn matching right move `t --a--> t'` from `s` (universal configuration).
  | dupR (s : Fin m) (a : Fin k) (t' : Fin m) : BisimGameCfg m k
  deriving DecidableEq, Repr

/-- Explicit Chandra–Kozen–Stockmeyer alternating configuration graph (`ATM`) for the
bisimulation game on `L : FinLTS m k`: acceptance in `2 * n` plies means Spoiler has a
winning strategy within `n` rounds. -/
def bisimGameATM {m k : ℕ} (L : FinLTS m k) :
    PNP.CKSAlternatingTMCore.ATM (BisimGameCfg m k) where
  mode
    | .spoiler _ _ => .exist
    | .dupL _ _ _ => .univ
    | .dupR _ _ _ => .univ
  next
    | .spoiler s t =>
        ((List.finRange k).flatMap fun a =>
          ((List.finRange m).filter fun s' => L.step s a s').map fun s' =>
            BisimGameCfg.dupL s' a t) ++
        ((List.finRange k).flatMap fun a =>
          ((List.finRange m).filter fun t' => L.step t a t').map fun t' =>
            BisimGameCfg.dupR s a t')
    | .dupL s' a t =>
        ((List.finRange m).filter fun t' => L.step t a t').map fun t' =>
          BisimGameCfg.spoiler s' t'
    | .dupR s a t' =>
        ((List.finRange m).filter fun s' => L.step s a s').map fun s' =>
          BisimGameCfg.spoiler s' t'

/-- **Exact Game-Tree Equivalence (`bisimGameATM_eval_iff_not_bisimN`):**
On any finite LTS `L : FinLTS m k`, the CKS81 minimax evaluator `(bisimGameATM L).eval (2 * n)`
accepts `.spoiler s t` if and only if `¬ BisimN L.toLTS n s t`. -/
theorem bisimGameATM_eval_iff_not_bisimN {m k : ℕ} (L : FinLTS m k) :
    ∀ (n : ℕ) (s t : Fin m),
      (bisimGameATM L).eval (2 * n) (.spoiler s t) = true ↔ ¬ BisimN L.toLTS n s t
  | 0, s, t => by
      simp [PNP.CKSAlternatingTMCore.ATM.eval, bisimGameATM, BisimN]
  | n + 1, s, t => by
      have hply : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [hply]
      have hdupL : ∀ (s' : Fin m) (a : Fin k),
          (bisimGameATM L).eval (2 * n + 1) (.dupL s' a t) = true ↔
          (∀ t' : Fin m, L.toLTS.step t a t' → ¬ BisimN L.toLTS n s' t') := by
        intro s' a
        simp only [PNP.CKSAlternatingTMCore.ATM.eval, bisimGameATM, List.all_eq_true,
          List.mem_map, List.mem_filter, List.mem_finRange, true_and]
        constructor
        · intro hall t' ht'
          have h1 : (bisimGameATM L).eval (2 * n) (.spoiler s' t') = true :=
            hall _ ⟨t', ht', rfl⟩
          exact (bisimGameATM_eval_iff_not_bisimN L n s' t').mp h1
        · rintro hall _ ⟨t', ht', rfl⟩
          exact (bisimGameATM_eval_iff_not_bisimN L n s' t').mpr (hall t' ht')
      have hdupR : ∀ (a : Fin k) (t' : Fin m),
          (bisimGameATM L).eval (2 * n + 1) (.dupR s a t') = true ↔
          (∀ s' : Fin m, L.toLTS.step s a s' → ¬ BisimN L.toLTS n s' t') := by
        intro a t'
        simp only [PNP.CKSAlternatingTMCore.ATM.eval, bisimGameATM, List.all_eq_true,
          List.mem_map, List.mem_filter, List.mem_finRange, true_and]
        constructor
        · intro hall s' hs'
          have h1 : (bisimGameATM L).eval (2 * n) (.spoiler s' t') = true :=
            hall _ ⟨s', hs', rfl⟩
          exact (bisimGameATM_eval_iff_not_bisimN L n s' t').mp h1
        · rintro hall _ ⟨s', hs', rfl⟩
          exact (bisimGameATM_eval_iff_not_bisimN L n s' t').mpr (hall s' hs')
      simp only [PNP.CKSAlternatingTMCore.ATM.eval, bisimGameATM, List.any_append,
        Bool.or_eq_true, List.any_eq_true, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and]
      constructor
      · intro hor hbis
        rcases hor with
          ⟨_, ⟨a, s', hs', rfl⟩, hall⟩ | ⟨_, ⟨a, t', ht', rfl⟩, hall⟩
        · obtain ⟨t', ht', hbn⟩ := hbis.1 a s' hs'
          exact (hdupL s' a).mp hall t' ht' hbn
        · obtain ⟨s', hs', hbn⟩ := hbis.2 a t' ht'
          exact (hdupR a t').mp hall s' hs' hbn
      · intro hnbis
        have hfail :
            (∃ a s', L.toLTS.step s a s' ∧
              ∀ t', L.toLTS.step t a t' → ¬ BisimN L.toLTS n s' t') ∨
            (∃ a t', L.toLTS.step t a t' ∧
              ∀ s', L.toLTS.step s a s' → ¬ BisimN L.toLTS n s' t') := by
          by_contra hboth
          push Not at hboth
          exact hnbis hboth
        rcases hfail with ⟨a, s', hs', hno⟩ | ⟨a, t', ht', hno⟩
        · exact Or.inl ⟨BisimGameCfg.dupL s' a t, ⟨a, s', hs', rfl⟩, (hdupL s' a).mpr hno⟩
        · exact Or.inr ⟨BisimGameCfg.dupR s a t', ⟨a, t', ht', rfl⟩, (hdupR a t').mpr hno⟩

/-- Full bisimulation game characterization: on an `m`-state `FinLTS`, Spoiler wins the CKS81
alternating game within `2 * (m * m)` plies iff `¬ Bisim L.toLTS s t`. -/
theorem bisimGameATM_eval_iff_not_bisim {m k : ℕ} (L : FinLTS m k) (s t : Fin m) :
    (bisimGameATM L).eval (2 * (m * m)) (.spoiler s t) = true ↔ ¬ Bisim L.toLTS s t :=
  (bisimGameATM_eval_iff_not_bisimN L (m * m) s t).trans
    (not_congr (finLTS_bisimN_sq_iff_bisim L s t))

/-- Kernel-verified CKS81 game witness on Milner's vending machines: Spoiler wins from `(0, 2)`
in 4 plies (2 modal rounds), while Duplicator survives from the bisimilar pair `(0, 5)`. -/
theorem vending_bisimGameATM_witness :
    (bisimGameATM vendingFinLTS).eval 4 (.spoiler 0 2) = true ∧
    (bisimGameATM vendingFinLTS).eval 4 (.spoiler 0 5) = false :=
  ⟨by decide, by decide⟩

/-- **Bridge 2 (`hm85_bridge_cks_alternation_game`):**
Connects Hennessy–Milner bisimulation games directly to Chandra–Kozen–Stockmeyer (1981)
alternation (`PNP.CKSAPTimeEqPSPACETheorem`): finite-state non-bisimilarity is decided exactly
by the alternating game machine `bisimGameATM`, paired with `ALOGSPACE = P`
(`alogspace_p_simulations`). -/
theorem hm85_bridge_cks_alternation_game :
    (∀ {m k : ℕ} (L : FinLTS m k) (n : ℕ) (s t : Fin m),
      (bisimGameATM L).eval (2 * n) (.spoiler s t) = true ↔ ¬ BisimN L.toLTS n s t) ∧
    (∀ {m k : ℕ} (L : FinLTS m k) (s t : Fin m),
      (bisimGameATM L).eval (2 * (m * m)) (.spoiler s t) = true ↔ ¬ Bisim L.toLTS s t) ∧
    ((bisimGameATM vendingFinLTS).eval 4 (.spoiler 0 2) = true ∧
      (bisimGameATM vendingFinLTS).eval 4 (.spoiler 0 5) = false) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (c b : ℕ),
        ∀ x : List Bool,
          (L x = true ↔
            M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
              (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c))
              (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
                (c * Nat.log 2 x.length + c)).card) ∧
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
            (c * Nat.log 2 x.length + c)).card ≤
            Fintype.card Q * ((x.length + 1) * ((c * Nat.log 2 x.length + c) *
              ((Fintype.card Γ + 1) ^ c * (x.length + 1) ^ (c * Fintype.card Γ)))) ∧
          PNP.CKSAlternatingTimeVsSpaceCore.fixpointTests (M.toATM x)
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c)) ≤
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (c * Nat.log 2 x.length + c)).card *
              (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
                (c * Nat.log 2 x.length + c)).card * (b + 1)) :=
  ⟨fun L n s t => bisimGameATM_eval_iff_not_bisimN L n s t,
   fun L s t => bisimGameATM_eval_iff_not_bisim L s t,
   vending_bisimGameATM_witness,
   PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.1⟩

/-! ### Bridge 3: Downward Self-Reducible `PSPACE` (`PNP.SelfReduciblePSPACE`) -/

/-- **Bridge 3 (`hm85_bridge_self_reducible_pspace`):**
Pairs Hennessy–Milner modal-depth stratification (`hm85_bisimN_iff_hml_depth` and
`hm85_hennessy_milner_theorem`, characterizing bisimulation by bounded-depth alternating modal
quantifiers) with `PNP.SelfReduciblePSPACE`'s `QBF`-collapsing oracle `bstarQBF` and
unconditional refutation of uniform `QBF`-collapsing solvers
(`no_uniform_qbf_collapsing_solver`). -/
theorem hm85_bridge_self_reducible_pspace :
    (∀ {S Act : Type} {L : LTS S Act}, ImageFinite L →
      ∀ (n : ℕ) (s t : S), BisimN L n s t ↔ HMLEquivN L n s t) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : PNP.OracleCircuit.Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : PNP.OracleCircuit.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun hfin n s t => hm85_bisimN_iff_hml_depth hfin n s t,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ### Bridge 4: Time–Space Indirect Diagonalization (`PNP.SATTimeSpaceTradeoff`) -/

/-- **Bridge 4 (`hm85_bridge_sat_time_space_tradeoff`):**
Pairs HM85's finite-state polynomial-iteration partition refinement (`decideBisim`) and complete
finite-CCS axiomatization (`hm85_algebra_sound_and_complete`) with `PNP.SATTimeSpaceTradeoff`'s
one-round indirect-diagonalization refutation (`one_round_indirect_diag_contradiction`) and
finite-round ceiling barrier (`indirect_diag_ceiling_barrier`). -/
theorem hm85_bridge_sat_time_space_tradeoff :
    (∀ {m k : ℕ} (L : FinLTS m k) (s t : Fin m),
      decideBisim L s t = true ↔ Bisim L.toLTS s t) ∧
    (∀ {Act : Type} (P Q : Proc Act), Bisim (procLTS Act) P Q ↔ HMEq P Q) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang) {c ε : ℚ},
      0 ≤ c → 0 ≤ ε → PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c ε →
      sys.D ^ 2 * c * (c + ε) < 2 → False) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterOneRoundExp D c ε a₀ r) ∧
      (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterTwoRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧
      ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
      ¬ (c ^ 2 < c + 1)) :=
  ⟨fun L s t => decideBisim_eq_true_iff_bisim L s t,
   fun P Q => hm85_algebra_sound_and_complete P Q,
   PNP.SATTimeSpaceTradeoff.one_round_indirect_diag_contradiction,
   PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier⟩

/-! ### Bridge 5: Unconditional Separations Panorama (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 (`hm85_bridge_grand_barrier_synthesis`):**
Situates HM85's two unconditional sharpness separations — the infinite-branching
counterexample to `HML ↔ Bisim` (`hm85_infinite_branching_counterexample`) and Milner's
vending-machine separation between trace equivalence and bisimilarity
(`hm85_vending_machine_separation`) — alongside `PNP.GrandBarrierSynthesis`'s unconditional
choice-free constructive separations (`unconditional_constructive_separations_choice_free`). -/
theorem hm85_bridge_grand_barrier_synthesis :
    (¬ ImageFinite infBranchLTS ∧
      (∀ n : ℕ, BisimN infBranchLTS n .p .q) ∧
      (∀ φ : HML Unit, hmlSat infBranchLTS .p φ ↔ hmlSat infBranchLTS .q φ) ∧
      ¬ Bisim infBranchLTS .p .q) ∧
    (TraceEquiv (procLTS VendAct) vendingChoice vendingSplit ∧
      hmlSat (procLTS VendAct) vendingChoice vendingDistinguisher ∧
      ¬ hmlSat (procLTS VendAct) vendingSplit vendingDistinguisher ∧
      ¬ Bisim (procLTS VendAct) vendingChoice vendingSplit) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat,
        PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
        ∀ n ≥ 2 ^ (c + k + 5),
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) :=
  ⟨hm85_infinite_branching_counterexample,
   hm85_vending_machine_separation,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1⟩⟩

/-! ## Section 3: Master Atlas -/

/-- **Hennessy–Milner (1985) Master Atlas (`hm85_bisimulation_modal_logic_atlas`):**
Single-entry theorem uniting strong bisimulation (`gfp`, `ω`-closure, computable partition
refinement), the Hennessy–Milner Theorem and its infinite-branching sharpness counterexample,
finite CCS `A1`–`A4` algebraic completeness, Milner's vending-machine trace-vs.-bisimulation
separation, deterministic `DFA` bisimulation = language equivalence, CKS81 alternating
bisimulation games, and the live complexity-theoretic bridges. -/
theorem hm85_bisimulation_modal_logic_atlas :
    (∀ {S Act : Type} (L : LTS S Act) (s t : S), Bisim L s t ↔ (F_bisim L).gfp (s, t)) ∧
    (∀ {m k : ℕ} (L : FinLTS m k) (s t : Fin m),
      decideBisim L s t = true ↔ Bisim L.toLTS s t) ∧
    (∀ {S Act : Type} {L : LTS S Act}, ImageFinite L →
      ∀ s t : S, Bisim L s t ↔ (∀ φ : HML Act, hmlSat L s φ ↔ hmlSat L t φ)) ∧
    (¬ ImageFinite infBranchLTS ∧
      (∀ n : ℕ, BisimN infBranchLTS n .p .q) ∧
      (∀ φ : HML Unit, hmlSat infBranchLTS .p φ ↔ hmlSat infBranchLTS .q φ) ∧
      ¬ Bisim infBranchLTS .p .q) ∧
    (∀ {Act : Type} (P Q : Proc Act), Bisim (procLTS Act) P Q ↔ HMEq P Q) ∧
    (TraceEquiv (procLTS VendAct) vendingChoice vendingSplit ∧
      hmlSat (procLTS VendAct) vendingChoice vendingDistinguisher ∧
      ¬ hmlSat (procLTS VendAct) vendingSplit vendingDistinguisher ∧
      ¬ Bisim (procLTS VendAct) vendingChoice vendingSplit) ∧
    (∀ {α σ : Type} (M : DFA α σ) (s t : σ),
      Bisim (dfaLTS M) s t ↔
        ∀ w : List α, M.evalFrom s w ∈ M.accept ↔ M.evalFrom t w ∈ M.accept) ∧
    (∀ {m k : ℕ} (L : FinLTS m k) (s t : Fin m),
      (bisimGameATM L).eval (2 * (m * m)) (.spoiler s t) = true ↔ ¬ Bisim L.toLTS s t) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨fun L s t => bisim_iff_gfp L s t,
   fun L s t => decideBisim_eq_true_iff_bisim L s t,
   fun hfin s t => hm85_hennessy_milner_theorem hfin s t,
   hm85_infinite_branching_counterexample,
   fun P Q => hm85_algebra_sound_and_complete P Q,
   hm85_vending_machine_separation,
   fun M s t => dfa_bisim_iff_lang_eq M s t,
   fun L s t => bisimGameATM_eval_iff_not_bisim L s t,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end PNP.BisimulationModalLogicHM85Atlas
