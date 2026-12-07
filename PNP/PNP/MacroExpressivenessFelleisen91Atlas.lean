/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Felleisen91LanguageAndMacroCore
import PNP.Felleisen91EliminabilityAndTerminationCore
import PNP.Felleisen91ControlAndStateSeparationTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Macro-Expressibility and Control/State Separations (Felleisen 1991 Atlas)

This capstone atlas synthesizes the complete four-module formalization of **programming-language
expressive power and macro-expressibility**, introduced by Matthias Felleisen, *"On the expressive
power of programming languages"*, *Science of Computer Programming* **17**(1–3):35–75 (December
1991), `doi:10.1016/0167-6423(91)90036-w` (extended from ESOP 1990), together with five live
cross-module bridges across the repository:

1. **Abstract Language Framework, Theorem 3.14, Pure `L_v`, and Positive Syntactic Sugar
   (`PNP.Felleisen91LanguageAndMacroCore`):**
   - Abstract programming-language interface (`ProgLang`), observational/contextual equivalence
     (`ObsEquiv`) with equivalence and single- and multi-hole congruence laws (`obsEquiv_plug`,
     `obsEquiv_multiPlug`), language extensions (`LangExt`), conservative extensions
     (`ConservativeExt`), and strict/weak/multi-hole macro-eliminability (`MacroEliminable`,
     `WeakMacroEliminable`, `MultiHoleMacroEliminable`) with reflexivity and transitivity
     (`macro_refl`, `macro_trans`).
   - **Flagship Theorem 1 (Theorem 3.14):** Every macro-eliminable extension is conservative
     (`felleisen91_macro_implies_conservative`); contrapositively, breaking any `L₀`-observational
     equivalence in `L₁` rules out all strict, weak, and duplicating/erasing multi-hole local
     macro translations (`felleisen91_non_conservative_implies_not_macro`,
     `felleisen91_non_conservative_implies_not_multi_macro`).
   - Concrete call-by-value base language `L_v` (`LvExpr`, `LvCtx`, `LvStep`, `lvStep_det`,
     `lvStep?`, `lvEvalFuel`, `lvOmega_not_halts`) and positive strict macro-expressibility of
     `L_sugar` adding `let`, short-circuiting `and`, and short-circuiting `or`
     (`sugar_macro_eliminable`, `sugar_conservative_ext`).
2. **Concrete Control/State Extensions & Pure `L_v` Contextual-Equivalence Laws
   (`PNP.Felleisen91EliminabilityAndTerminationCore`):**
   - Non-local control extension `L_abort = L_v + abort` (`E[abort v] ↦ v`) with unique redex
     decomposition (`abort_decomp_unique`), strict determinism (`abortStep_det`), executable
     stepper (`abortStep?`, `abortEvalFuel`), and exact conservative embedding of `L_v`
     (`evalLv_iff_evalLabort_on_pure`, `abortExt`).
   - Global mutable-cell extension `L_state = L_v + get/set` with strict determinism
     (`stateStep_det`), executable stepper (`stateStep?`, `stateEvalFuel`), and exact
     conservative embedding of `L_v` (`evalLv_iff_evalLstate_on_pure`, `stateExt`).
   - **Purity Law A (`lv_lawA_strict_discard_obsEquiv`):** `ObsEquiv LvLang e_seq e_bot` for
     `e_seq := λf. (f () ; Ω)` and `e_bot := λf. Ω` via a compatible operational simulation
     relation `RelA`.
   - **Purity Law B (`lv_lawB_idempotent_call_obsEquiv`):** `ObsEquiv LvLang e_twice_eq e_once`
     for repeated vs. single thunk invocation via a compatible simulation relation `RelB`.
3. **Strict Control & State Separations vs. Faithful Global Compilation
   (`PNP.Felleisen91ControlAndStateSeparationTheorem`):**
   - **Flagship Theorem 2 (`felleisen91_abort_not_macro_expressible`):** Context
     `C_abort := [·] (λ_. abort ())` makes `C_abort[e_seq]` halt while `C_abort[e_bot]` diverges,
     proving `L_abort` is not macro-expressible in `L_v` (even with multi-hole macros).
   - **Flagship Theorem 3 (`felleisen91_state_not_macro_expressible`):** Context
     `C_state := set 0 ; [·] (λ_. let x = get in set (succ x) ; x)` makes `C_state[e_once]` halt
     while `C_state[e_twice_eq]` observes `0 ≠ 1` and diverges, proving `L_state` is not
     macro-expressible in `L_v`.
   - **Sharpness Contrast (`felleisen91_global_compilation_contrast`):** Faithful global CBV CPS
     compilation (`cps_compilation_faithful`) and faithful global state-passing compilation
     (`sp_compilation_faithful`) compile `L_abort` and `L_state` into pure `L_v`, escaping
     Theorem 3.14 by globally transforming `λ`-abstractions and breaking base observational
     equivalence (`cps_breaks_base_obsEquiv`), accompanied by kernel-verified `rfl` traces
     (`felleisen91_kernel_witnesses`).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Compiles bounded balanced macro-context words
     `[1^k 0^k | k < N]` into exact DFAs via `FiniteAutomata.compile` and proves that the
     unbounded balanced syntactic-frame language `balancedMacroCtxLang` is **non-regular**
     (`balancedMacroCtxLang_not_regular`, `bridge_finite_automata_felleisen91`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Proves unary successor iteration evaluation in
     pure `L_v` (`iterSucc_eval`) and pairs primitive-recursive Peano proof checking
     (`checkProofPeanoNat_primrec`, `primrecPred_proof_peano`, `primrecRel_proof_peano`) with
     Felleisen's non-conservativity barrier and global CPS/state-passing compilations
     (`bridge_peano_proof_checker_vs_felleisen91`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Faithfully embeds Boolean outputs of the
     Chandra–Kozen–Stockmeyer alternating `QBF` machine (`qbfATM_eval`) into `L_sugar` / `L_v`
     short-circuiting Boolean macros and conditionals, paired with `APTIME = PSPACE` simulations
     and macro conservativity (`bridge_cks_alternation_vs_felleisen91`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Connects Felleisen's multi-hole contextual
     congruence (`obsEquiv_multiPlug`) and Law A / Law B purity equivalences with `PSPACE`-complete
     `TQBF` downward local-test self-reducibility (`passesQBFLocalTests_iff_correct`,
     `decodeQBF_encodeQBF`, `bridge_self_reducible_pspace_vs_felleisen91`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Felleisen (1991)
     expressiveness hierarchy and global-compilation contrast with the repository's unconditional
     constructive separations (`felleisen_1991_grand_atlas_synthesis`) and consistency-conditional
     four-barrier synthesis (`felleisen_1991_four_barrier_bridge`), highlighting the structural
     parallel between Felleisen's local-homomorphic barrier vs. global non-homomorphic CPS
     compilation and the relativization barrier vs. white-box non-extensional tableau compilation.

## Prior Art Credit & Honest Scope Disclosures

- **Historical Lineage:** Macro-expressibility and the non-conservativity criterion were
  introduced by Matthias Felleisen (ESOP 1990; *Science of Computer Programming* **17**(1–3):35–75,
  December 1991, `doi:10.1016/0167-6423(91)90036-w`), building on Landin's syntactic-sugar
  tradition (1966) and Plotkin's call-by-value `λ_v` calculus and CPS translation (1975).
  Subsequent semantic and security-oriented refinements of expressiveness and full abstraction
  were developed by Riecke (1993), Mitchell (1993), and Patrignani (2021).
- **Existing Formalizations:** Operational semantics, contextual equivalence, CPS translations,
  and macro-expressiveness separations have been formalized previously in Coq/Rocq, Agda, and
  Lean.
- **Honest Scope Notes:**
  1. Our base language `L_v` and its concrete extensions `L_abort` (`L_v + abort`) and `L_state`
     (`L_v + get/set`) are clean minimal untyped call-by-value calculi designed to isolate
     Felleisen's exact non-conservativity theorems (Theorem 3.14, control separation, mutable-state
     separation, and global CPS / state-passing compilation). Full Scheme features such as
     delimited prompts, first-class `call/cc` / `F` / `C`, `letrec`, `dynamic-wind`, and dynamic
     multi-location heaps (`ref` / `!` / `:=`) are not mechanized here; note that `abort` is a
     strict fragment of `call/cc` and a single global natural cell is a strict fragment of a
     general mutable heap, so any extension containing `abort` or a mutable cell inherits the
     same non-conservativity barrier over pure `L_v`.
  2. The global CPS (`cps`) and state-passing (`sp`) compilations prove exact termination
     preservation (`AbortHalts e ↔ LvHalts (runCPS e)` and `StateHalts e ↔ LvHalts (runSP e)`)
     on all phrases of `L_abort` and `L_state` without requiring well-typedness, matching
     Felleisen's untyped `λ_v` setting.
  3. Bridge 5 pairs Felleisen's PL-theoretic local-homomorphism barrier alongside complexity-theoretic
     relativization and non-extensionality barriers from `PNP.GrandBarrierSynthesis` as a verified
     structural parallel; it does not claim a complexity-class collapse or an unrelativized
     resolution of `P vs NP`.

## References

- M. Felleisen, *On the expressive power of programming languages*, *Science of Computer
  Programming* **17**(1–3):35–75, December 1991, `doi:10.1016/0167-6423(91)90036-w`.
- P. J. Landin, *The next 700 programming languages*, *Communications of the ACM* **9**(3):157–166,
  1966.
- G. D. Plotkin, *Call-by-name, call-by-value and the `λ`-calculus*, *Theoretical Computer
  Science* **1**(2):125–159, 1975.
- J. G. Riecke, *Fully abstract translations between functional languages*, *Mathematical
  Structures in Computer Science* **3**(4):387–415, 1993.
- J. C. Mitchell, *On abstraction and the expressive power of programming languages*, *Science
  of Computer Programming* **21**(2):141–163, 1993.
- M. Patrignani, *Why should anyone use colours? Or, syntax highlighting beyond code snippets*,
  and *On the semantic expressiveness of recursive types* / formal compilation surveys, 2021.
-/

namespace PNP.MacroExpressivenessFelleisen91Atlas

open PNP.Felleisen91LanguageAndMacroCore
open PNP.Felleisen91EliminabilityAndTerminationCore
open PNP.Felleisen91ControlAndStateSeparationTheorem
open PNP.FiniteAutomata (compile compile_accepts decideWord decideWord_iff)
open PNP.ComputablePeanoProof (checkProofPeanoNat checkProofPeanoNat_primrec
  primrecPred_proof_peano primrecRel_proof_peano)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE aptime_pspace_simulations
  qbfATM qbfATM_eval)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Bounded Context DFAs & Non-Regularity) -/

/-- Balanced syntactic-context frame language `{ true^k ++ false^k | k ∈ ℕ }`, modeling arbitrary
nested open/close single-hole context wrappers around a macro hole. -/
def balancedMacroCtxLang : Language Bool :=
  { w | ∃ k : Nat, w = List.replicate k true ++ List.replicate k false }

/-- Helper: counting occurrences of `true` in `List.replicate a true ++ List.replicate b false`. -/
private theorem count_true_rep_append (a b : Nat) :
    (List.replicate a true ++ List.replicate b false).count true = a := by
  rw [List.count_append, List.count_replicate, List.count_replicate]
  simp

/-- The balanced syntactic-frame language `balancedMacroCtxLang = { 1^k 0^k | k ∈ ℕ }` is
**non-regular**: no finite-state `DFA Bool Q` accepts it. -/
theorem balancedMacroCtxLang_not_regular :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = balancedMacroCtxLang := by
  rintro ⟨Q, _, D, hacc⟩
  let q := Fintype.card Q
  let f : Fin (q + 1) → Q := fun i => D.eval (List.replicate i.val true)
  have hcard : Fintype.card Q < Fintype.card (Fin (q + 1)) := by simp [q]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hw_mem : List.replicate i.val true ++ List.replicate i.val false ∈ D.accepts := by
    rw [hacc]
    exact ⟨i.val, rfl⟩
  have heval_eq :
      D.eval (List.replicate j.val true ++ List.replicate i.val false) =
      D.eval (List.replicate i.val true ++ List.replicate i.val false) := by
    change D.evalFrom D.start (List.replicate j.val true ++ List.replicate i.val false) =
      D.evalFrom D.start (List.replicate i.val true ++ List.replicate i.val false)
    rw [D.evalFrom_of_append, D.evalFrom_of_append]
    change D.evalFrom (D.eval (List.replicate j.val true)) _ =
      D.evalFrom (D.eval (List.replicate i.val true)) _
    dsimp only [f] at hfeq
    rw [hfeq.symm]
  have hpump_mem : List.replicate j.val true ++ List.replicate i.val false ∈ D.accepts := by
    change D.eval (List.replicate j.val true ++ List.replicate i.val false) ∈ D.accept
    rw [heval_eq]
    exact hw_mem
  rw [hacc] at hpump_mem
  rcases hpump_mem with ⟨m, hm⟩
  have hc1 := congrArg (fun l => l.count true) hm
  simp only [count_true_rep_append] at hc1
  have hlen := congrArg List.length hm
  simp only [List.length_append, List.length_replicate] at hlen
  omega

/-- Finite list of bounded balanced-context witnesses `[1^0 0^0, ..., 1^{N-1} 0^{N-1}]`. -/
def boundedMacroCtxWitnesses (N : Nat) : List (List Bool) :=
  (List.range N).map (fun k => List.replicate k true ++ List.replicate k false)

/-- **Bridge 1 (`bridge_finite_automata_felleisen91`):**
Unites exact finite-automaton compilation of bounded balanced-context witnesses via
`FiniteAutomata.compile` / `FiniteAutomata.decideWord`, non-regularity of unbounded balanced
syntactic contexts (`balancedMacroCtxLang_not_regular`), positive macro-expressibility of
`L_sugar` (`sugar_macro_eliminable`), and strict non-macro-expressibility of `L_abort`
(`felleisen91_abort_not_macro_expressible`). -/
theorem bridge_finite_automata_felleisen91 (N : Nat) :
    (∀ input : List Bool,
      input ∈ (compile (boundedMacroCtxWitnesses N)).accepts ↔
        input ∈ boundedMacroCtxWitnesses N) ∧
    (∀ input : List Bool,
      decideWord (boundedMacroCtxWitnesses N) input = true ↔
        input ∈ boundedMacroCtxWitnesses N) ∧
    (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = balancedMacroCtxLang) ∧
    Nonempty (MacroEliminable sugarExt) ∧
    ¬ Nonempty (MultiHoleMacroEliminable abortExt) :=
  ⟨compile_accepts (boundedMacroCtxWitnesses N),
   decideWord_iff (boundedMacroCtxWitnesses N),
   balancedMacroCtxLang_not_regular,
   ⟨sugar_macro_eliminable⟩,
   felleisen91_abort_not_macro_expressible.2.2⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (Pure `L_v` Numerals & PA Proof Checking) -/

/-- `n`-fold nested successor term `succ^n (nat 0)` in pure `L_v`. -/
def iterSuccLv : Nat → LvExpr
  | 0 => .nat 0
  | n + 1 => .succ (iterSuccLv n)

/-- Every unary numeral term `iterSuccLv n` evaluates to `.nat n` in pure `L_v`. -/
theorem iterSuccLv_eval (n : Nat) : LvStepStar (iterSuccLv n) (.nat n) := by
  induction n with
  | zero => exact .refl (.nat 0)
  | succ k ih => exact (lvStepStar_succ ih).trans (.single .succNat)

/-- Every unary numeral term `iterSuccLv n` halts in pure `L_v`, `L_abort`, and `L_state`. -/
theorem iterSuccLv_halts_all (n : Nat) :
    LvHalts (iterSuccLv n) ∧
    AbortHalts (embedAbort (iterSuccLv n)) ∧
    StateHalts (embedState (iterSuccLv n)) := by
  have hlv : LvHalts (iterSuccLv n) := ⟨.nat n, iterSuccLv_eval n, by simp [IsLvVal]⟩
  exact ⟨hlv,
   (evalLv_iff_evalLabort_on_pure (iterSuccLv n)).mp hlv,
   (evalLv_iff_evalLstate_on_pure (iterSuccLv n)).mp hlv⟩

/-- **Bridge 2 (`bridge_peano_proof_checker_vs_felleisen91`):**
Pairs primitive-recursive Peano arithmetic proof checking (`checkProofPeanoNat_primrec`,
`primrecPred_proof_peano`, `primrecRel_proof_peano`) with pure `L_v` numeral evaluation
(`iterSuccLv_halts_all`), Felleisen's non-conservativity barrier for `L_abort` and `L_state`,
and faithful global CPS / state-passing compilation into pure `L_v`. -/
theorem bridge_peano_proof_checker_vs_felleisen91 :
    (∀ n : Nat, LvHalts (iterSuccLv n) ∧
      AbortHalts (embedAbort (iterSuccLv n)) ∧
      StateHalts (embedState (iterSuccLv n))) ∧
    (¬ Nonempty (MultiHoleMacroEliminable abortExt) ∧
      ¬ Nonempty (MultiHoleMacroEliminable stateExt)) ∧
    ((∀ e : AbortExpr, AbortHalts e ↔ LvHalts (runCPS e)) ∧
      (∀ e : StateExpr, StateHalts e ↔ LvHalts (runSP e))) ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat => Bootstrapping.Proof Peano p.1 p.2) ∧
    PrimrecRel (Bootstrapping.Proof (V := Nat) Peano) :=
  ⟨iterSuccLv_halts_all,
   ⟨felleisen91_abort_not_macro_expressible.2.2,
    felleisen91_state_not_macro_expressible.2.2⟩,
   ⟨cps_compilation_faithful, sp_compilation_faithful⟩,
   checkProofPeanoNat_primrec,
   primrecPred_proof_peano,
   primrecRel_proof_peano⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (`L_sugar` Booleans & `APTIME = PSPACE`) -/

/-- Desugared short-circuiting conjunction `.sand (.bool b₁) (.bool b₂)` evaluates to
`.bool (b₁ && b₂)` in pure `L_v`. -/
theorem desugar_sand_bool_eval (b₁ b₂ : Bool) :
    LvStepStar (desugar (.sand (.bool b₁) (.bool b₂))) (.bool (b₁ && b₂)) := by
  cases b₁
  · exact .single .iteFalse
  · exact .single .iteTrue

/-- Desugared short-circuiting disjunction `.sor (.bool b₁) (.bool b₂)` evaluates to
`.bool (b₁ || b₂)` in pure `L_v`. -/
theorem desugar_sor_bool_eval (b₁ b₂ : Bool) :
    LvStepStar (desugar (.sor (.bool b₁) (.bool b₂))) (.bool (b₁ || b₂)) := by
  cases b₁
  · exact .single .iteFalse
  · exact .single .iteTrue

/-- Evaluating a pure `L_v` conditional on `.bool b` steps in one step to `if b then t else f`. -/
theorem lv_ite_bool_step (b : Bool) (t f : LvExpr) :
    LvStep (.ite (.bool b) t f) (if b then t else f) := by
  cases b
  · exact .iteFalse
  · exact .iteTrue

/-- **Bridge 3 (`bridge_cks_alternation_vs_felleisen91`):**
Embeds Boolean outputs of the Chandra–Kozen–Stockmeyer alternating `QBF` machine (`qbfATM_eval`)
into `L_sugar` / `L_v` conditionals and short-circuiting Boolean macros, paired with
`sugar_conservative_ext` and `APTIME = PSPACE` simulations (`aptime_pspace_simulations`). -/
theorem bridge_cks_alternation_vs_felleisen91 :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) (t e : LvExpr),
      LvStep (desugar (.ite (.bool (qbfATM.eval qs.length ⟨qs, f⟩)) (embedSugar t) (embedSugar e)))
        (if evalQBF qs f then t else e)) ∧
    (∀ b₁ b₂ : Bool,
      LvStepStar (desugar (.sand (.bool b₁) (.bool b₂))) (.bool (b₁ && b₂)) ∧
      LvStepStar (desugar (.sor (.bool b₁) (.bool b₂))) (.bool (b₁ || b₂))) ∧
    ConservativeExt sugarExt ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) :=
  ⟨fun qs f t e => by
      simp only [desugar, desugar_embed]
      rw [qbfATM_eval qs f]
      exact lv_ite_bool_step (evalQBF qs f) t e,
   fun b₁ b₂ => ⟨desugar_sand_bool_eval b₁ b₂, desugar_sor_bool_eval b₁ b₂⟩,
   sugar_conservative_ext,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Contextual Congruence vs. Local Self-Reduction) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_vs_felleisen91`):**
Unites Felleisen's multi-hole contextual congruence (`obsEquiv_multiPlug`), Theorem 3.14
(`felleisen91_macro_implies_conservative`), and pure `L_v` contextual laws (Laws A & B) with
`PSPACE`-complete `TQBF` local-test self-reducibility (`passesQBFLocalTests_iff_correct`,
`decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_vs_felleisen91 :
    (∀ {L : ProgLang} {F : L.Phrase → L.Phrase} {e₁ e₂ : L.Phrase},
      ObsEquiv L e₁ e₂ → MultiPlug L F → (L.Halts (F e₁) ↔ L.Halts (F e₂))) ∧
    (ObsEquiv LvLang e_seq e_bot ∧ ObsEquiv LvLang e_twice_eq e_once) ∧
    (¬ ConservativeExt abortExt ∧ ¬ ConservativeExt stateExt) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨fun heq hmp => obsEquiv_multiPlug heq hmp,
   ⟨lv_lawA_strict_discard_obsEquiv, lv_lawB_idempotent_call_obsEquiv⟩,
   ⟨felleisen91_abort_non_conservative, felleisen91_state_non_conservative⟩,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone & Four-Barrier Bridge) -/

/-- **Grand Atlas Synthesis (`felleisen_1991_grand_atlas_synthesis`):**
Unites all flagship theorems of the Felleisen (1991) macro-expressibility formalization —
Theorem 3.14 (non-conservativity barrier), positive macro-expressibility of `let`/`and`/`or`,
exact conservative embeddings and Purity Laws A & B in pure `L_v`, strict non-macro-expressibility
of `abort` control and mutable `cell` state, faithful global CPS and state-passing compilation
contrast, kernel-verified `rfl` witnesses, and balanced-context non-regularity — with the
repository's unconditional constructive complexity separations. -/
theorem felleisen_1991_grand_atlas_synthesis :
    -- (1) Flagship Theorem 1: Felleisen Theorem 3.14 (Non-Conservativity Implies Non-Macro):
    ((∀ {L₀ L₁ : ProgLang} {E : LangExt L₀ L₁},
        MultiHoleMacroEliminable E → ConservativeExt E) ∧
      Nonempty (MacroEliminable sugarExt) ∧ ConservativeExt sugarExt) ∧
    -- (2) Pure `L_v` Contextual Laws A & B and Exact Conservative Embeddings:
    ((ObsEquiv LvLang e_seq e_bot ∧ ObsEquiv LvLang e_twice_eq e_once) ∧
      (∀ e : LvExpr, LvHalts e ↔ AbortHalts (embedAbort e)) ∧
      (∀ e : LvExpr, LvHalts e ↔ StateHalts (embedState e))) ∧
    -- (3) Flagship Theorems 2 & 3: Control (`abort`) & Mutable-State (`cell`) Separations:
    ((¬ Nonempty (MacroEliminable abortExt) ∧
        ¬ Nonempty (WeakMacroEliminable abortExt) ∧
        ¬ Nonempty (MultiHoleMacroEliminable abortExt)) ∧
      (¬ Nonempty (MacroEliminable stateExt) ∧
        ¬ Nonempty (WeakMacroEliminable stateExt) ∧
        ¬ Nonempty (MultiHoleMacroEliminable stateExt))) ∧
    -- (4) Sharpness Contrast (Global CPS / State-Passing) & Kernel `rfl` Witnesses:
    (((∀ e : AbortExpr, AbortHalts e ↔ LvHalts (runCPS e)) ∧
        ¬ ObsEquiv LvLang (cps (embedAbort e_seq)) (cps (embedAbort e_bot)) ∧
        (∀ e : StateExpr, StateHalts e ↔ LvHalts (runSP e))) ∧
      (lvEvalFuel 10 (desugar sampleSugarProg) = some (.bool true) ∧
        abortEvalFuel 10 (C_abort.plug (embedAbort e_seq)) = some .unit ∧
        stateEvalFuel 30 (C_state.plug (embedState e_once)) 0 = some (.unit, 1) ∧
        stateStepsFuel 27 (C_state.plug (embedState e_twice_eq)) 0 = (embedState lvOmega, 2)) ∧
      (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = balancedMacroCtxLang)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` unconditional constructive core:
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨fun M => felleisen91_macro_implies_conservative M,
    ⟨sugar_macro_eliminable⟩,
    sugar_conservative_ext⟩,
   ⟨⟨lv_lawA_strict_discard_obsEquiv, lv_lawB_idempotent_call_obsEquiv⟩,
    evalLv_iff_evalLabort_on_pure,
    evalLv_iff_evalLstate_on_pure⟩,
   ⟨felleisen91_abort_not_macro_expressible,
    felleisen91_state_not_macro_expressible⟩,
   ⟨⟨cps_compilation_faithful, cps_breaks_base_obsEquiv, sp_compilation_faithful⟩,
    ⟨witness_sugar_desugar_eval, witness_abort_e_seq_eval,
      witness_state_e_once_eval, witness_state_e_twice_eq_steps⟩,
    balancedMacroCtxLang_not_regular⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`felleisen_1991_four_barrier_bridge`):**
Connects Felleisen's local-homomorphic-reduction barrier (control and state cannot be locally
macro-eliminated into `L_v`, yet globally compile by breaking base observational equivalence)
directly to `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`: both the
relativization barrier (`OracleCounterexample`) and the white-box non-extensional compilation
escape (`compileTableauWord_non_extensional`, where extensionally equivalent programs receive
distinct compiled representations). -/
theorem felleisen_1991_four_barrier_bridge [Entailment.Consistent Peano] :
    -- Local homomorphic barriers in Felleisen (1991):
    ¬ Nonempty (MultiHoleMacroEliminable abortExt) ∧
    ¬ Nonempty (MultiHoleMacroEliminable stateExt) ∧
    -- Global non-homomorphic compilation escaping Theorem 3.14 by breaking `ObsEquiv`:
    ((∀ e : AbortExpr, AbortHalts e ↔ LvHalts (runCPS e)) ∧
      ¬ ObsEquiv LvLang (cps (embedAbort e_seq)) (cps (embedAbort e_bot)) ∧
      (∀ e : StateExpr, StateHalts e ↔ LvHalts (runSP e))) ∧
    -- Relativization barrier in `GrandBarrierSynthesis`:
    PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
    -- White-box non-extensional compilation escape in `GrandBarrierSynthesis`:
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : List Bool) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) :=
  ⟨felleisen91_abort_not_macro_expressible.2.2,
   felleisen91_state_not_macro_expressible.2.2,
   ⟨cps_compilation_faithful, cps_breaks_base_obsEquiv, sp_compilation_faithful⟩,
   four_barrier_and_escape_route_synthesis.1.1.1,
   four_barrier_and_escape_route_synthesis.1.2⟩

end PNP.MacroExpressivenessFelleisen91Atlas
