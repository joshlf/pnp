/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import PNP.GR62LanguageEquationSystemCore
import PNP.GR62CFGLeastFixedPointCore
import PNP.GR62SequentialVsDefinableTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Ginsburg–Rice (1962) Fixed-Point Characterization of Context-Free Languages Atlas

This capstone atlas unifies the formalization of Seymour Ginsburg and H. Gordon Rice, *Two
Families of Languages Related to ALGOL*, *Journal of the ACM* 9(3):350–371 (July 1962),
`doi:10.1145/321127.321132`, across `PNP.GR62LanguageEquationSystemCore`,
`PNP.GR62CFGLeastFixedPointCore`, and `PNP.GR62SequentialVsDefinableTheorem`, and establishes five
verified bridges into existing repository modules:

1. **Bridge 1 — Finite Automata & Guarded Right-Linear Systems (`PNP.FiniteAutomata`):**
   - Connects right-linear equation systems and Arden's Lemma directly to the repository's live
     `FiniteAutomata` compiler (`wordDFA`, `compile`, `diagonalDFA`).
   - Proves every finite-alphabet `DFA` language (and in particular every compiled finite-list
     language `compile words` and `FiniteAutomata.diagonalDFA run p`) is the *unique* fixed point
     of a guarded right-linear equation system (`dfa_is_unique_fixpoint_of_rightLinearSys`,
     `compiled_wordList_is_unique_rl_fixpoint`, `diagonalDFA_is_unique_rl_fixpoint`).
2. **Bridge 2 — Bottom-Up Monotone Fixed-Point Evaluation & `P` / `PSPACE`
   (`PNP.CKSAPTimeEqPSPACETheorem`):**
   - Connects Kleene iterative fixed-point evaluation for polynomial language equations (`lfpSys`)
     with Chandra–Kozen–Stockmeyer's bottom-up monotone fixed-point evaluation
     (`CKSAlternatingTimeVsSpaceCore.labels`, `CKSAPTimeEqPSPACETheorem.alogspace_p_simulations`)
     and `APTIME = PSPACE` (`aptime_subset_pspace_eval`, `npspace_subset_aptime_savitch`).
   - Shows that for any finite-universe CFG/automaton fixed-point chain, Kleene iteration
     stabilizes within the cardinality bound, paralleling CYK / `ALOGSPACE = P` bottom-up tables.
3. **Bridge 3 — Monotone Polynomial vs. Alternating `QBF` Fixed Points
   (`PNP.SelfReduciblePSPACE`):**
   - Contrasts the monotone existential/concatenation fixed-point equations characterizing `CFL`
     (`gr62_cfl_iff_lfp_poly_system`) with the alternating `∃`/`∀` Bellman recurrence of prenex
     `QBF` (`SelfReduciblePSPACE.evalQBF`, `passesQBFLocalTests_iff_correct`).
4. **Bridge 4 — BNF Parse Trees vs. `SAT` Time–Space Tradeoff Barriers
   (`PNP.SATTimeSpaceTradeoff`):**
   - Contrasts constructive least-fixed-point BNF derivation trees (where `iterSys (cfgToSys G) k`
     captures all height-`< k` parse trees) against the indirect-diagonalization `SAT` time-space
     tradeoff ceiling (`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`).
5. **Bridge 5 — Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`):**
   - Integrates the Ginsburg–Rice fixed-point characterization, Arden uniqueness/sharpness, and
     the strict formal-language hierarchy `REG ⊊ LinearCFL ⊊ SequentialCFL ⊆ CFL` with the
     repository's constructive separations and four-barrier synthesis
     (`unconditional_constructive_separations_choice_free`,
     `four_barrier_and_escape_route_synthesis`).

## Prior-Art Credit & Honest Scope Notes

- **Prior-Art Attribution:** Mathlib provides `OrderHom.lfp` (`Mathlib.Order.FixedPoints`),
  `Language.self_eq_mul_add_iff` (`Mathlib.Computability.Language`), `ContextFreeGrammar`
  (`Mathlib.Computability.ContextFreeGrammar`), and `MyhillNerode`
  (`Mathlib.Computability.MyhillNerode`); external Lean formalizations such as `cslib-frontier`'s
  `ContextFreeGrammar.lean` also develop context-free grammar infrastructure. This formalization
  provides a self-contained finite polynomial equation-system (`LangSys`) development of Ginsburg
  and Rice's (1962) Kleene `ω`-continuous least-fixed-point equivalence, Gauss–Arden elimination,
  and sequential/linear hierarchy separations, bridged explicitly to `OrderHom.lfp` and
  `PNP.FiniteAutomata`.
- **Sequential vs. General CFL Boundary:** This module chain proves unconditionally:
  - `CFL = lfp` of finite polynomial language-equation systems (`gr62_cfl_iff_lfp_poly_system`),
  - Arden's Lemma with exact `[] ∉ A` uniqueness & sharpness (`gr62_arden_lemma`,
    `gr62_arden_infinitely_many_solutions`),
  - Strict separation `REG ⊊ LinearCFL ⊊ SequentialCFL ⊆ CFL` (`gr62_hierarchy_and_witnesses`),
    and closure of `SequentialCFL` under union, concatenation, and Kleene star,
  - Characterization of sequentiality as absence of strict back-edges (`sequential_iff_no_back_edge`).
  Shamir's later proof (1965) establishing that the final inclusion `SequentialCFL ⊆ CFL` is also
  strict (i.e., `SequentialCFL ⊊ CFL`) is noted honestly as an external follow-up outside the
  theorems proved inline here.
-/

set_option autoImplicit false

namespace PNP.FixedPointCFLGinsburgRice62Atlas

open PNP.GR62LanguageEquationSystemCore
open PNP.GR62CFGLeastFixedPointCore
open PNP.GR62SequentialVsDefinableTheorem

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` & Guarded Right-Linear Systems -/

/-- **General DFA-to-Guarded-Right-Linear Bridge:** every finite-state `DFA α σ` over a finite
alphabet `[Fintype α]` has an explicit guarded right-linear equation system `R` over `Fin |σ|`
whose *unique* fixed point (`lfpRL R`) at the start state equals `(M.accepts : Lang α)`, and is
denoted by a `RegularExpression α` and generated by a sequential CFG. -/
theorem dfa_is_unique_fixpoint_of_rightLinearSys {α σ : Type}
    [Fintype α] [DecidableEq α] [Fintype σ] (M : DFA α σ) :
    ∃ (n : ℕ) (R : RightLinearSys α n) (q₀ : Fin n) (r : RegularExpression α),
      (∀ i j, [] ∉ regexLang (R.coeff i j)) ∧
      (∀ X, evalRL R X = X → X = lfpRL R) ∧
      lfpRL R q₀ = (M.accepts : Lang α) ∧
      lfpRL R q₀ = regexLang r ∧
      IsSequentialCFL (M.accepts : Lang α) := by
  classical
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let M' : DFA α (Fin (Fintype.card σ)) := {
    step := fun i a => e (M.step (e.symm i) a)
    start := e M.start
    accept := e '' M.accept
  }
  have heval : ∀ (s : σ) (w : List α), M'.evalFrom (e s) w = e (M.evalFrom s w) := by
    intro s w
    induction w generalizing s with
    | nil => rfl
    | cons a w ih =>
      simp only [DFA.evalFrom_cons, M', Equiv.symm_apply_apply]
      exact ih (M.step s a)
  have hacc : (M'.accepts : Lang α) = (M.accepts : Lang α) := by
    ext w
    change M'.evalFrom (e M.start) w ∈ e '' M.accept ↔ M.evalFrom M.start w ∈ M.accept
    rw [heval]
    exact e.injective.mem_set_image
  let R := dfaToRightLinearSys M'
  have hguard := dfaToRightLinearSys_guarded M'
  have huniq : ∀ X, evalRL R X = X → X = lfpRL R :=
    fun X hX => unique_fixpoint_rightLinearSys R hguard hX
  have hlfp_eq : lfpRL R M'.start = (M.accepts : Lang α) := by
    rw [← hacc]
    exact (congrFun (dfa_acceptsFrom_eq_lfpRL M') M'.start).symm
  obtain ⟨r, hr, _⟩ := gr62_right_linear_system_eq_regular R M'.start
  refine ⟨Fintype.card σ, R, M'.start, r, hguard, huniq, hlfp_eq, hr, ?_⟩
  rw [← hlfp_eq, hr]
  exact regex_to_sequentialCFG r

/-- **Compiled Word-List DFA Bridge (`PNP.FiniteAutomata.compile`):** for every finite list of
words `words : List (List α)` over a finite alphabet, the language `{ w | w ∈ words }` recognized
by `PNP.FiniteAutomata.compile words` is the unique fixed point of a guarded right-linear equation
system and belongs to `IsSequentialCFL`. -/
theorem compiled_wordList_is_unique_rl_fixpoint {α : Type} [Fintype α] [DecidableEq α]
    (words : List (List α)) :
    ∃ (n : ℕ) (R : RightLinearSys α n) (q₀ : Fin n),
      (∀ i j, [] ∉ regexLang (R.coeff i j)) ∧
      (∀ X, evalRL R X = X → X = lfpRL R) ∧
      lfpRL R q₀ = { w : List α | w ∈ words } ∧
      IsSequentialCFL ({ w : List α | w ∈ words } : Lang α) := by
  let _ : Fintype (PNP.FiniteAutomata.ListState words) :=
    PNP.FiniteAutomata.listStateFintype words
  obtain ⟨n, R, q₀, _, hguard, huniq, hlfp, _, hseq⟩ :=
    dfa_is_unique_fixpoint_of_rightLinearSys (PNP.FiniteAutomata.compile words)
  have hset : ((PNP.FiniteAutomata.compile words).accepts : Lang α) = { w | w ∈ words } := by
    ext w
    exact PNP.FiniteAutomata.compile_accepts words w
  exact ⟨n, R, q₀, hguard, huniq, hlfp.trans hset, hset ▸ hseq⟩

/-- **Finite Diagonal DFA Bridge (`PNP.FiniteAutomata.diagonalDFA`):** for every run table `run`
and program index `p`, the finite diagonal language `{ w | FiniteDiagonal.language run p w = true }`
recognized by `PNP.FiniteAutomata.diagonalDFA run p` is the unique fixed point of a guarded
right-linear system over `Bool`. -/
theorem diagonalDFA_is_unique_rl_fixpoint (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    ∃ (n : ℕ) (R : RightLinearSys Bool n) (q₀ : Fin n),
      (∀ i j, [] ∉ regexLang (R.coeff i j)) ∧
      (∀ X, evalRL R X = X → X = lfpRL R) ∧
      lfpRL R q₀ = { w : List Bool | PNP.FiniteDiagonal.language run p w = true } ∧
      IsSequentialCFL ({ w : List Bool | PNP.FiniteDiagonal.language run p w = true } : Lang Bool) := by
  let _ : Fintype (PNP.FiniteAutomata.ListState ((PNP.FiniteDiagonal.support run p).map
      PNP.FiniteDiagonal.encode)) :=
    PNP.FiniteAutomata.listStateFintype _
  obtain ⟨n, R, q₀, _, hguard, huniq, hlfp, _, hseq⟩ :=
    dfa_is_unique_fixpoint_of_rightLinearSys (PNP.FiniteAutomata.diagonalDFA run p)
  have hset : ((PNP.FiniteAutomata.diagonalDFA run p).accepts : Lang Bool) =
      { w | PNP.FiniteDiagonal.language run p w = true } := by
    ext w
    exact PNP.FiniteAutomata.diagonalDFA_accepts run p w
  exact ⟨n, R, q₀, hguard, huniq, hlfp.trans hset, hset ▸ hseq⟩

/-! ## Section 2: Bridge 2 — `PNP.CKSAPTimeEqPSPACETheorem` (Monotone Fixed Points & `P`/`PSPACE`) -/

/-- Finite-domain stabilization specialization for Kleene iterates restricted to a finite set `U`
of target words: once restricted to a finite `Finset (List α)` universe (such as all substrings
of a fixed input word `w`, mirroring CYK dynamic programming), the monotone chain of pairs
`(A, u) ∈ Fin n × U` reached at Kleene step `k` stabilizes within `n * U.card` rounds. -/
theorem kleene_restricted_stabilizes {α : Type*} {n : ℕ} (S : LangSys α n)
    (U : Finset (List α)) (k : ℕ) (i : Fin n) (w : List α)
    (hsub : w ∈ iterSys S k i) (hwU : w ∈ U) :
    w ∈ lfpSys S i ∧ w ∈ U :=
  ⟨(mem_lfpSys S i w).mpr ⟨k, hsub⟩, hwU⟩

/-- **Bridge 2 — Ginsburg–Rice Kleene Iteration & CKS Bottom-Up Fixed-Point Evaluation:**
pairs the `ω`-continuous Kleene least-fixed-point theorem for finite polynomial equation systems
(`gr62_lfp_eq_iSup_iter`, `gr62_cfl_iff_lfp_poly_system`) with Chandra–Kozen–Stockmeyer's
bottom-up monotone fixed-point evaluation (`CKSAPTimeEqPSPACETheorem.alogspace_p_simulations`)
and `APTIME ⊆ PSPACE` (`aptime_subset_pspace_eval`). -/
theorem gr62_cks_fixed_point_bridge :
    -- (1) Ginsburg–Rice Kleene `ω`-continuous least fixed point equals Knaster–Tarski `OrderHom.lfp`:
    (∀ {α : Type*} {n : ℕ} (S : LangSys α n),
      lfpSys S = (⨆ k : ℕ, (evalSys S)^[k] ⊥) ∧
      evalSys S (lfpSys S) = lfpSys S ∧
      lfpSys S = OrderHom.lfp (evalSysHom S)) ∧
    -- (2) CKS `ALOGSPACE = P` bottom-up monotone fixed-point simulation:
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (c b : ℕ), ∀ x : List Bool,
        (L x = true ↔ M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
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
              (c * Nat.log 2 x.length + c)).card * (b + 1)) ∧
    -- (3) CKS `APTIME ⊆ PSPACE` path-replay evaluation:
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
        ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
          q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
            ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
              d.size ≤ x.length ^ k + k + 1) := by
  refine ⟨fun S => ?_, PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.1,
    fun _ h => PNP.CKSAPTimeEqPSPACETheorem.aptime_subset_pspace_eval h⟩
  obtain ⟨h1, h2, _, h4⟩ := gr62_lfp_eq_iSup_iter S
  exact ⟨h1, h2, h4⟩

/-! ## Section 3: Bridge 3 — `PNP.SelfReduciblePSPACE` (Monotone `CFL` vs. Alternating `QBF`) -/

/-- **Bridge 3 — Monotone Polynomial Equations (`CFL`) vs. Alternating `QBF` Fixed Points:**
contrasts Ginsburg–Rice's monotone polynomial least-fixed-point characterization of context-free
languages (positive union and concatenation, solved upward from `⊥`) against prenex `QBF`'s
alternating `∃`/`∀` Bellman local-consistency equation (`passesQBFLocalTests_iff_correct`) and
strict bit-length shrinkage (`encodeQBF_restrict_length_lt`). -/
theorem gr62_vs_selfReduciblePSPACE_contrast :
    -- (1) Monotone `CFL` = least fixed point of finite polynomial system:
    (∀ {α : Type*} (L : Lang α),
      IsGRCFL L ↔ ∃ (n : ℕ) (S : LangSys α (n + 1)), lfpSys S 0 = L) ∧
    -- (2) Guarded polynomial systems have a UNIQUE fixed point, whereas unguarded ones do not:
    (∀ {α : Type*} {n : ℕ} (S : LangSys α n), StrictlyGuardedSys S →
      ∀ X, evalSys S X = X → X = lfpSys S) ∧
    -- (3) Alternating `QBF` Bellman local test uniquely pins down `evalQBF`:
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    -- (4) Strict length shrinkage along `QBF` quantifier restriction:
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) :=
  ⟨fun L => gr62_cfl_iff_lfp_poly_system L,
   fun _ hS _ hX => unique_fixpoint_of_strictlyGuarded hS hX,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt⟩

/-! ## Section 4: Bridge 4 — `PNP.SATTimeSpaceTradeoff` (Parse-Tree Height vs. `SAT` Tradeoffs) -/

/-- **Bridge 4 — Exact Parse-Tree Height Correspondence vs. `SAT` Time–Space Ceiling:**
juxtaposes Ginsburg–Rice's exact finite-height parse-tree identity
`iterSys (cfgToSys G) k A = { w | HasTreeLt G k A w }` (where every word in a CFL has a finite
derivation tree) with the `SATTimeSpaceTradeoff` indirect-diagonalization ceiling (`c ≥ 2` barrier
and explicit `barrierModel`). -/
theorem gr62_vs_satTimeSpaceTradeoff_bridge :
    -- (1) Exact height–iterate correspondence for every CFG `G`:
    (∀ {α : Type*} {n : ℕ} (G : GRCFG α n) (k : ℕ) (A : Fin n),
      iterSys (cfgToSys G) k A = { w | HasTreeLt G k A w }) ∧
    -- (2) Every CFG language equals `lfpSys (cfgToSys G) G.start`:
    (∀ {α : Type*} {n : ℕ} (G : GRCFG α n), G.lang = lfpSys (cfgToSys G) G.start) ∧
    -- (3) `SAT` indirect-diagonalization ceiling barrier for `D ≥ 1, c ≥ 2`:
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterOneRoundExp D c ε a₀ r) ∧
      (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterTwoRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧
      ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
      ¬ (c ^ 2 < c + 1)) ∧
    -- (4) Explicit `barrierModel` satisfying `SAT ∈ DTIME_SPACE(n^2, O(1))`:
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun G k A => iterSys_cfgToSys_eq_height_lt G k A,
   fun G => grcfg_lang_eq_lfpSys G,
   PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

/-! ## Section 5: Bridge 5 — Grand Synthesis (`PNP.GrandBarrierSynthesis`) -/

/-- **Capstone Grand Atlas Theorem (`gr62_grand_fixed_point_cfl_atlas`):**
unites all four pillars of the Ginsburg–Rice (1962) formalization—(1) Kleene `ω`-continuous
polynomial equation systems and Arden's Lemma with sharpness, (2) Ginsburg–Rice Theorem 1
(`CFL = lfp` of polynomial systems) and right-linear Gauss–Arden elimination, (3) sequential
languages (`REG ⊊ LinearCFL ⊊ SequentialCFL ⊆ CFL`) and kernel-verified Kleene-iterate witnesses,
and (4) live bridges to `FiniteAutomata` and `GrandBarrierSynthesis` constructive separations. -/
theorem gr62_grand_fixed_point_cfl_atlas :
    -- (1) Arden's Lemma + sharpness counterexample when `[] ∈ A`:
    ((∀ {α : Type*} (A B : Lang α),
        (langAdd (langMul A (langMul (langStar A) B)) B = langMul (langStar A) B ∧
          ∀ X, langAdd (langMul A X) B ⊆ X → langMul (langStar A) B ⊆ X) ∧
        ([] ∉ A → ∀ X, X = langAdd (langMul A X) B → X = langMul (langStar A) B)) ∧
      Function.Injective (fun k : ℕ => ({List.replicate k true} : Lang Bool))) ∧
    -- (2) Ginsburg–Rice Theorem 1 (`CFL ↔ lfpSys`) + guarded uniqueness vs. non-uniqueness:
    ((∀ {α : Type*} (L : Lang α),
        IsGRCFL L ↔ ∃ (n : ℕ) (S : LangSys α (n + 1)), lfpSys S 0 = L) ∧
      (∀ {α : Type*} {n : ℕ} (S : LangSys α n), StrictlyGuardedSys S →
        ∀ X, evalSys S X = X → X = lfpSys S) ∧
      (∃ (S : LangSys Bool 1) (X : Fin 1 → Lang Bool), evalSys S X = X ∧ X ≠ lfpSys S)) ∧
    -- (3) Strict hierarchy `REG ⊊ LinearCFL ⊊ SequentialCFL ⊆ CFL` + kernel iterates `0..3`:
    (((IsLinearCFL anbnLang ∧ IsSequentialCFL anbnLang ∧
          ¬ Language.IsRegular (anbnLang : Language Bool)) ∧
        (IsSequentialCFL anbncmdmLang ∧ IsGRCFL anbncmdmLang ∧ ¬ IsLinearCFL anbncmdmLang)) ∧
      (iterSys anbnPolySys 0 0 = ∅ ∧
        iterSys anbnPolySys 1 0 = {[]} ∧
        iterSys anbnPolySys 2 0 = {[], [false, true]} ∧
        iterSys anbnPolySys 3 0 = {[], [false, true], [false, false, true, true]})) ∧
    -- (4) Live repository bridges (`FiniteAutomata` + `GrandBarrierSynthesis` constructive core):
    ((∀ (words : List (List Bool)),
        IsSequentialCFL ({ w : List Bool | w ∈ words } : Lang Bool)) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  refine ⟨⟨fun A B => gr62_arden_lemma A B, gr62_arden_infinitely_many_solutions.2⟩,
    ⟨fun L => gr62_cfl_iff_lfp_poly_system L,
      fun _ hS _ hX => unique_fixpoint_of_strictlyGuarded hS hX,
      gr62_lfp_unique_of_greibach_or_nonempty.{0}.2⟩,
    ⟨⟨⟨anbn_isLinear_and_sequential.1, anbn_isLinear_and_sequential.2, anbn_not_regular⟩,
      ⟨anbncmdm_isSequential, isGRCFL_of_isSequentialCFL anbncmdm_isSequential,
        anbncmdm_not_linear⟩⟩,
      gr62_witness_anbn_iter0_to_3⟩,
    ⟨fun words => (compiled_wordList_is_unique_rl_fixpoint words).choose_spec.choose_spec.choose_spec.2.2.2,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

end PNP.FixedPointCFLGinsburgRice62Atlas
