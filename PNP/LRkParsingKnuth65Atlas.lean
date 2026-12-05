/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.DFA
import Mathlib.Computability.Language
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Basic
import PNP.Knuth65LRGrammarAndHandleCore
import PNP.Knuth65ViablePrefixAndShiftReduceCore
import PNP.Knuth65LRkDPDAHelpers
import PNP.Knuth65LRkDPDAEquivalenceTheorem
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Knuth (1965) LR(k) Parsing Atlas and Live Complexity-Hierarchy Bridges

This atlas module synthesizes the full Lean 4 formalization of Donald E. Knuth's 1965 paper
*"On the translation of languages from left to right"* (*Information and Control* 8(6):607–639,
`doi:10.1016/s0019-9958(65)90426-2`) and connects it to five live modules of the complexity and
automata formalization library (`PNP.FiniteAutomata`, `PNP.SelfReduciblePSPACE`,
`PNP.CKSAPTimeEqPSPACETheorem`, `PNP.SATTimeSpaceTradeoff`, and `PNP.GrandBarrierSynthesis`).

## Prior Formalizations and Scope Notes

Several prior mechanizations address fragments or related formalisms of `LR(k)` parsing and
deterministic pushdown automata:

- `nielstron/langlib` (`@c5fb8340`) formalizes `is_LR_iff_is_DPDA` in Lean 4;
- `cslib-frontier` provides `DPDA/Basic.lean` and `DeterministicContextFree.lean` for general
  deterministic pushdown automata;
- Coq/CompCert's `Menhir` verified `LR(1)` validator (Jourdan–Pottier–Leroy 2012) certifies
  generated `LR(1)` parse tables inside a verified compiler pipeline.

Our contribution in this five-module chain (`Knuth65LRGrammarAndHandleCore`,
`Knuth65ViablePrefixAndShiftReduceCore`, `Knuth65LRkDPDAHelpers`,
`Knuth65LRkDPDAEquivalenceTheorem`, and `LRkParsingKnuth65Atlas`) complements those efforts by
mechanizing Knuth's end-to-end 1965 architecture in one unified development:

1. **Viable-Prefix Regularity DFA (`lrkAutomaton`, `knuth65_viable_prefixes_regular`):**
   Exact subset-construction DFA over `LR(k)` items recognizing the viable-prefix language of an
   augmented context-free grammar for every `k : ℕ`.
2. **Constructive Conflict-Free `LR(k)` Deciders (`decideIsLRk`, `decideIsLR0`, `decideIsLR1`):**
   Complete decision procedure `decideIsLRk G k = true ↔ IsLRk G k` over finitely many reachable
   item-set states, verified entirely inside the Lean 4 kernel.
3. **Linear-Time Shift-Reduce Parsing (`runLRkParser`, `knuth65_lr_parser_correct_and_linear`):**
   Exact soundness, completeness, and `O(|w|)` step-budget termination with full rightmost
   derivation rule-sequence reconstruction.
4. **`LR(1) = DCFL` and `LR(k) = LR(1)` (`k ≥ 1`) Collapse (`knuth65_lr1_eq_dcfl`,
   `knuth65_lrk_collapse`):** Two-way constructive compilation between `LR(k)` grammars and
   normalized two-phase acyclic deterministic pushdown automata (`KnuthDPDA`), plus `Regular ⊆ DCFL`.
   *(Scope note: `KnuthDPDA` models normalized two-phase DPDAs with explicit endmarker transition
   and acyclic `ε`-push ranking; showing equivalence with unnormalized general DPDAs is standard
   automata preprocessing orthogonal to Knuth's handle-translation theorems.)*
5. **Hierarchy Sharpness and Concrete Witnesses (`knuth65_hierarchy_sharpness_and_witnesses`):**
   `LR(0) ⊊ LR(1)` and non-closure of `LR(0)` under finite union via `{a, aa}`, the ambiguity
   barrier via `S → S + S | a`, and kernel-verified `LR(1)` shift-reduce parse traces for `Dyck_1`
   and left-recursive arithmetic expressions.
-/

namespace PNP.LRkParsingKnuth65Atlas

open PNP.Knuth65LRGrammarAndHandleCore
open PNP.Knuth65ViablePrefixAndShiftReduceCore
open PNP.Knuth65LRkDPDAHelpers
open PNP.Knuth65LRkDPDAEquivalenceTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` — Regular Languages Inside `DCFL = LR(1)` and Viable Prefixes -/

section FiniteAutomataBridge

/-- Compiles any finite-state `DFA T Q` into a normalized `KnuthDPDA T` with a single stack
symbol `Unit` and zero `ε`-push transitions. -/
noncomputable def dfaToKnuthDPDA {T Q : Type} [Fintype Q] [DecidableEq Q] (D : DFA T Q) :
    KnuthDPDA T where
  Q1 := Q
  Q2 := Bool
  Γ := Unit
  instFinQ1 := inferInstance
  instDecQ1 := inferInstance
  instFinQ2 := inferInstance
  instDecQ2 := inferInstance
  instFinΓ := inferInstance
  instDecΓ := inferInstance
  q0 := D.start
  Z0 := ()
  qAcc := true
  step1 := fun q _ =>
    .read (fun a => .push1 (D.step q a) ())
      (if @Decidable.decide (q ∈ D.accept) (Classical.propDecidable _) then .pop true else .reject)
  step2 := fun _ _ => .reject
  rank := fun _ => 0
  rank_epsPush1 := by intro _ _ _ _ h; cases h
  rank_epsPush2 := by intro _ _ _ _ _ h; cases h
  rank_endPush1 := by
    intro _ _ _ _ _ _ h1 h2
    simp only [Step1.read.injEq] at h1
    rw [← h1.2] at h2
    split_ifs at h2
  rank_endPush2 := by
    intro _ _ _ _ _ _ _ h1 h2
    simp only [Step1.read.injEq] at h1
    rw [← h1.2] at h2
    split_ifs at h2
  rank_p2Push1 := by intro _ _ _ _ h; cases h
  rank_p2Push2 := by intro _ _ _ _ _ h; cases h

/-- Exact multi-step simulation of `D.evalFrom q w` by `dfaToKnuthDPDA D`. -/
private theorem dfaToKnuthDPDA_run_iff {T Q : Type} [Fintype Q] [DecidableEq Q] (D : DFA T Q) :
    ∀ (w : List T) (q : Q),
      (∃ n : ℕ, (dfaToKnuthDPDA D).runSteps n ⟨.inl q, [()], w⟩ =
        some (dfaToKnuthDPDA D).acceptCfg) ↔ D.evalFrom q w ∈ D.accept := by
  intro w
  induction w with
  | nil =>
      intro q
      constructor
      · rintro ⟨n, hn⟩
        cases n with
        | zero => simp [KnuthDPDA.runSteps, KnuthDPDA.acceptCfg, dfaToKnuthDPDA] at hn
        | succ m =>
            simp only [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, dfaToKnuthDPDA] at hn
            by_cases hacc : q ∈ D.accept
            · exact hacc
            · simp [hacc] at hn
      · intro hacc
        have hq : q ∈ D.accept := hacc
        refine ⟨1, ?_⟩
        simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, KnuthDPDA.acceptCfg, dfaToKnuthDPDA, hq]
  | cons a rest ih =>
      intro q
      constructor
      · rintro ⟨n, hn⟩
        cases n with
        | zero => simp [KnuthDPDA.runSteps, KnuthDPDA.acceptCfg, dfaToKnuthDPDA] at hn
        | succ m =>
            simp only [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, dfaToKnuthDPDA] at hn
            exact (ih (D.step q a)).mp ⟨m, hn⟩
      · intro hacc
        rcases (ih (D.step q a)).mpr (by simpa [DFA.evalFrom_cons] using hacc) with ⟨m, hm⟩
        exact ⟨m + 1, by simpa [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, dfaToKnuthDPDA] using hm⟩

/-- Exact language preservation for `dfaToKnuthDPDA`: `(dfaToKnuthDPDA D).language = D.accepts`. -/
theorem dfaToKnuthDPDA_language {T Q : Type} [Fintype Q] [DecidableEq Q] (D : DFA T Q) :
    (dfaToKnuthDPDA D).language = D.accepts := by
  ext w
  exact dfaToKnuthDPDA_run_iff D w D.start

/-- Every regular language over a finite alphabet `T` is a deterministic context-free language
and therefore an `LR(1)` language (`REG ⊆ DCFL = LR(1)`). -/
theorem regular_subset_dcfl_and_lr1 {T : Type} [Fintype T] [DecidableEq T]
    {L : Language T} (hR : L.IsRegular) : IsDCFL (L : Set (List T)) ∧ IsLR1Language L := by
  rcases hR with ⟨Q, instFinQ, D, rfl⟩
  let _ := instFinQ
  let _ : DecidableEq Q := Classical.decEq Q
  have hDCFL : IsDCFL (D.accepts : Set (List T)) :=
    ⟨@dfaToKnuthDPDA T Q instFinQ (Classical.decEq Q) D,
      @dfaToKnuthDPDA_language T Q instFinQ (Classical.decEq Q) D⟩
  exact ⟨hDCFL, knuth65_lr1_eq_dcfl.mpr hDCFL⟩

/-- **Live Bridge 1 (`PNP.FiniteAutomata`):**
1. Every finite word list compiled by `PNP.FiniteAutomata.compile` defines a regular language
   that is both `DCFL` and `LR(1)`.
2. Every singleton language recognized by `PNP.FiniteAutomata.wordDFA` is `LR(1)`.
3. Conversely, for every context-free grammar `G`, the viable-prefix language
   `{γ | IsViablePrefix G γ}` is regular (`Language.IsRegular`) via Knuth's canonical automaton. -/
theorem bridge_finiteAutomata_regular_and_viable_prefixes {T : Type} [Fintype T] [DecidableEq T] :
    (∀ words : List (List T),
      (∀ input, input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) ∧
      IsDCFL {input : List T | input ∈ words} ∧
      IsLR1Language {input : List T | input ∈ words}) ∧
    (∀ word : List T,
      (∀ input, input ∈ (PNP.FiniteAutomata.wordDFA word).accepts ↔ input = word) ∧
      IsLR1Language (PNP.FiniteAutomata.wordDFA word).accepts) ∧
    (∀ {N : Type} [DecidableEq N] (G : LRGrammar N T),
      Language.IsRegular ({γ | IsViablePrefix G γ} : Language (Sym N T))) := by
  refine ⟨fun words => ?_, fun word => ?_, fun G => knuth65_viable_prefixes_regular G⟩
  · have hreg := PNP.FiniteAutomata.list_language_regular words
    rcases regular_subset_dcfl_and_lr1 hreg with ⟨hD, hLR⟩
    exact ⟨PNP.FiniteAutomata.compile_accepts words, hD, hLR⟩
  · have hreg : (PNP.FiniteAutomata.wordDFA word).accepts.IsRegular :=
      ⟨PNP.FiniteAutomata.WordState word, inferInstance, PNP.FiniteAutomata.wordDFA word, rfl⟩
    exact ⟨PNP.FiniteAutomata.wordDFA_accepts word, (regular_subset_dcfl_and_lr1 hreg).2⟩

end FiniteAutomataBridge

/-! ## Bridge 2: `PNP.SelfReduciblePSPACE` — Deterministic `LR(k)` Parsing vs. `PSPACE`-Complete `qbfWord` -/

section SelfReduciblePSPACEBridge

/-- **Live Bridge 2 (`PNP.SelfReduciblePSPACE`):**
Contrasts the constructive linear-time deterministic decidability of every `LR(k)` language via
Knuth's shift-reduce parser `runLRkParser` against the `PSPACE`-complete quantified Boolean
formula language `PNP.SelfReduciblePSPACE.qbfWord` (which is primitive recursive and whose
polynomial-time decidability is equivalent to the arithmetic sentence `qbfExists`). -/
theorem bridge_selfReduciblePSPACE_lrk_vs_qbf {N T : Type} [DecidableEq N] [Fintype T]
    [DecidableEq T] (G : LRGrammar N T) (k : ℕ) (hLR : IsLRk G k) :
    ((∀ w : List T, (runLRkParser G k w).isSome ↔ w ∈ language G) ∧
      (∀ w tr, runLRkParser G k w = some tr →
        ∃ steps : List (RMStep N T),
          ValidRMTrace G steps [Sym.nt G.start] (ofTerminals w) ∧
          steps.map RMStep.rule = tr.map (fun i => G.prods[i]))) ∧
    (Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
      (∀ xs, PNP.SelfReduciblePSPACE.qbfWordFast xs = PNP.SelfReduciblePSPACE.qbfWord xs) ∧
      (SATCertificate.InP PNP.SelfReduciblePSPACE.qbfWord ↔
        PNP.SelfReduciblePSPACE.qbfExists.Evalb (M := Nat) ![])) :=
  ⟨knuth65_lr_parser_correct_and_linear G k hLR,
   ⟨PNP.SelfReduciblePSPACE.qbfWord_primrec,
    PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord,
    PNP.SelfReduciblePSPACE.inP_qbfWord_iff_qbfExists⟩⟩

end SelfReduciblePSPACEBridge

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Linear Parsing Budget in `PolyBounded` vs. `APTIME = PSPACE` -/

section CKSBridge

/-- Knuth's linear shift-reduce step budget `n ↦ (linearParseConst G + 1) * (n + 1) + 1` is
`PNP.CKSAPTimeEqPSPACETheorem.PolyBounded` (in fact bounded by a linear function of `n`). -/
theorem lrParserBudget_polyBounded {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) :
    PNP.CKSAPTimeEqPSPACETheorem.PolyBounded
      (fun n => (linearParseConst G + 1) * (n + 1) + 1) := by
  let c := linearParseConst G + 1
  refine ⟨2 * c + 2, fun n => ?_⟩
  change c * (n + 1) + 1 ≤ n ^ (2 * c + 2) + (2 * c + 2)
  cases n with
  | zero =>
      simp only [Nat.zero_add, Nat.mul_one]
      have h0 : 0 ^ (2 * c + 2) = 0 := Nat.zero_pow (by omega)
      omega
  | succ m =>
      cases m with
      | zero =>
          have h1 : (0 + 1 : ℕ) ^ (2 * c + 2) = 1 := Nat.one_pow _
          have h2 : c * 2 = 2 * c := Nat.mul_comm c 2
          omega
      | succ m' =>
          have hn2 : 2 ≤ m' + 2 := by omega
          have h2pow : ∀ t : ℕ, t + 1 ≤ 2 ^ t := by
            intro t; induction t with
            | zero => simp
            | succ t' iht => rw [Nat.pow_succ]; omega
          have hpow_mono : 2 ^ (2 * c + 1) ≤ (m' + 2) ^ (2 * c + 1) :=
            Nat.pow_le_pow_left hn2 (2 * c + 1)
          have hmul : (m' + 2) * (2 * c + 2) ≤ (m' + 2) * (m' + 2) ^ (2 * c + 1) :=
            Nat.mul_le_mul_left (m' + 2) (Nat.le_trans (h2pow (2 * c + 1)) hpow_mono)
          have hpow_eq : (m' + 2) * (m' + 2) ^ (2 * c + 1) = (m' + 2) ^ (2 * c + 2) := by
            rw [Nat.mul_comm, ← Nat.pow_succ]
          have hlin : c * (m' + 2 + 1) + 1 ≤ (m' + 2) * (2 * c + 2) + (2 * c + 2) := by
            have h1 : c * (m' + 2 + 1) = c * (m' + 2) + c := by rw [Nat.mul_add, Nat.mul_one]
            have h2 : (m' + 2) * (2 * c + 2) = (m' + 2) * (2 * c) + (m' + 2) * 2 :=
              Nat.mul_add (m' + 2) (2 * c) 2
            have h3 : (m' + 2) * (2 * c) = c * (m' + 2) + c * (m' + 2) := by
              rw [Nat.mul_comm, Nat.two_mul, Nat.add_mul]
            omega
          calc c * (m' + 2 + 1) + 1
              ≤ (m' + 2) * (2 * c + 2) + (2 * c + 2) := hlin
            _ ≤ (m' + 2) ^ (2 * c + 2) + (2 * c + 2) := by rw [← hpow_eq]; omega

/-- **Live Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Places Knuth's `O(|w|)` deterministic `LR(k)` shift-reduce parser budget inside the
`PolyBounded` complexity-budget class of `PNP.CKSAPTimeEqPSPACETheorem` alongside the
Chandra–Kozen–Stockmeyer `APTIME = PSPACE` simulation theorems and linear-depth alternating
`TQBF` evaluator `qbfATM_eval`. -/
theorem bridge_cks_polyBounded_and_aptime_pspace {N T : Type} [DecidableEq N] [Fintype T]
    [DecidableEq T] (G : LRGrammar N T) :
    PNP.CKSAPTimeEqPSPACETheorem.PolyBounded
      (fun n => (linearParseConst G + 1) * (n + 1) + 1) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) :=
  ⟨lrParserBudget_polyBounded G,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval⟩

end CKSBridge

/-! ## Bridge 4: `PNP.SATTimeSpaceTradeoff` — Linear `LR(k)` Parsing vs. Quadratic Tableau Size -/

section SATTimeSpaceBridge

/-- **Live Bridge 4 (`PNP.SATTimeSpaceTradeoff`):**
Pairs Knuth's linear-step deterministic `LR(k)` parser (`lrParserBudget G w` is linear in `|w|`)
with the sharpened quadratic gate-count upper bound `tableauDAG_length_le_quadratic` for
Cook–Levin computation tableaux from `PNP.SATTimeSpaceTradeoff`. -/
theorem bridge_satTimeSpace_linear_parse_vs_quadratic_tableau {N T : Type} [DecidableEq N]
    [Fintype T] [DecidableEq T] (G : LRGrammar N T) (k : ℕ) (hLR : IsLRk G k) :
    (∀ w : List T,
      lrParserBudget G w = (linearParseConst G + 1) * (w.length + 1) + 1 ∧
      ((runLRkParserFuel G k (lrParserBudget G w) (srInit G k w)).isSome ↔ w ∈ language G)) ∧
    (∀ (p : BinaryMachine.Program) (x : BinaryMachine.Word) (m t : Nat),
      (SATCertificate.tableauDAG p x m t).1.length ≤
        176 * (p.length + 1) ^ 2 * (t + 1) * (t + x.length + m + 2)) :=
  ⟨fun w => ⟨rfl, (knuth65_lr_parser_correct_and_linear G k hLR).1 w⟩,
   PNP.SATTimeSpaceTradeoff.tableauDAG_length_le_quadratic⟩

end SATTimeSpaceBridge

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Knuth (1965) LR(k) Parsing Atlas Theorem -/

section GrandAtlas

/-- **Grand Synthesis Theorem (`knuth65_lrk_parsing_atlas`):**
Unifies all flagship theorems of Knuth (1965) (*Information and Control* 8(6):607–639,
`doi:10.1016/s0019-9958(65)90426-2`) with the unconditional constructive complexity separations
and seven-way `¬ InP satWord` equivalence of `PNP.GrandBarrierSynthesis`:

1. **Viable-Prefix Regularity and Constructive `LR(k)` Decidability:**
   For every finite alphabet `T`, grammar `G`, and `k : ℕ`, `{γ | IsViablePrefix G γ}` is regular,
   `decideIsLRk G k = true ↔ IsLRk G k`, and `runLRkParser G k` decides `language G` in linear
   `lrParserBudget G w` shift-reduce steps with exact rightmost derivation reconstruction.
2. **Exact `LR(1) = DCFL` Equivalence and `LR(k) = LR(1)` Collapse (`k ≥ 1`):**
   Over every finite alphabet `T`, `IsLR1Language L ↔ IsDCFL L`, and for all `k ≥ 1`,
   `IsLRkLanguage k L ↔ IsLR1Language L`.
3. **Regular Inclusion (`REG ⊆ DCFL = LR(1)`):**
   Every regular language is `DCFL` and `LR(1)` via `dfaToKnuthDPDA`.
4. **Hierarchy Sharpness and Concrete `LR(1)` Witnesses:**
   `LR(0) ⊊ LR(1)`, non-closure of `LR(0)` under union (`{a} ∪ {aa}`), the ambiguity barrier
   (`S → S + S | a` is not `LR(k)` for any `k`), and kernel-verified `runLR1Parser` parse traces
   for `Dyck_1` (`"()"`) and left-recursive arithmetic expressions (`"a + a"`).
5. **Grand Complexity-Hierarchy Bridge (`PNP.GrandBarrierSynthesis`):**
   Pairs Knuth's constructive linear-time deterministic parsing theory with the choice-free
   constructive circuit lower bounds (`unconditional_constructive_separations_choice_free`) and
   the seven-way `¬ InP satWord` equivalence (`seven_way_not_inP_satWord_equivalence`). -/
theorem knuth65_lrk_parsing_atlas :
    -- (1) Viable-prefix regularity, constructive `LR(k)` decidability, and linear-time parsing:
    (∀ {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T] (G : LRGrammar N T) (k : ℕ),
      Language.IsRegular ({γ | IsViablePrefix G γ} : Language (Sym N T)) ∧
      (decideIsLRk G k = true ↔ IsLRk G k) ∧
      (decideIsLR0 G = true ↔ IsLR0 G) ∧
      (decideIsLR1 G = true ↔ IsLR1 G) ∧
      (decideIsLRk G k = true →
        (∀ w : List T, (runLRkParser G k w).isSome ↔ w ∈ language G) ∧
        (∀ w tr, runLRkParser G k w = some tr →
          ∃ steps : List (RMStep N T),
            ValidRMTrace G steps [Sym.nt G.start] (ofTerminals w) ∧
            steps.map RMStep.rule = tr.map (fun i => G.prods[i])))) ∧
    -- (2) `LR(1) = DCFL` and `LR(k) = LR(1)` hierarchy collapse for all `k ≥ 1`:
    (∀ {T : Type} [Fintype T] [DecidableEq T] (L : Set (List T)),
      (IsLR1Language L ↔ IsDCFL L) ∧
      (∀ k : ℕ, 1 ≤ k → (IsLRkLanguage k L ↔ IsLR1Language L))) ∧
    -- (3) `REG ⊆ DCFL = LR(1)`:
    (∀ {T : Type} [Fintype T] [DecidableEq T] (L : Language T),
      L.IsRegular → IsDCFL (L : Set (List T)) ∧ IsLR1Language L) ∧
    -- (4) Hierarchy sharpness, union non-closure, ambiguity barrier, and concrete parse witnesses:
    ((IsLR1Language (language prefixGrammar) ∧ ¬ IsLR0Language (language prefixGrammar)) ∧
     (IsLR0Language (language singleAGrammar) ∧ IsLR0Language (language doubleAGrammar) ∧
       ¬ IsLR0Language (language singleAGrammar ∪ language doubleAGrammar)) ∧
     (∀ k : ℕ, ¬ IsLRk ambigExprGrammar k) ∧
     (IsLR1 dyck1Grammar ∧ ¬ IsLR0 dyck1Grammar ∧
       runLR1Parser dyck1Grammar [false, true] =
         some [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩]) ∧
     (IsLR1 arithGrammar ∧ ¬ IsLR0 arithGrammar ∧
       runLR1Parser arithGrammar [false, true, false] =
         some [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩])) ∧
    -- (5) GrandBarrierSynthesis bridge (choice-free circuit separations + 7-way `¬ InP satWord`):
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ((¬ SATCertificate.InP SATCertificate.satWord) ↔
       (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  refine ⟨fun G k => ?_, fun L => ?_, fun _ hR => regular_subset_dcfl_and_lr1 hR,
    knuth65_hierarchy_sharpness_and_witnesses, ?_⟩
  · rcases knuth65_lrk_decidable_membership_and_test G k with ⟨h1, h2, h3, h4⟩
    exact ⟨knuth65_viable_prefixes_regular G, h1, h2, h3, h4⟩
  · exact ⟨knuth65_lr1_eq_dcfl, fun k hk => knuth65_lrk_collapse hk⟩
  · exact ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
      PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

end GrandAtlas

end PNP.LRkParsingKnuth65Atlas
