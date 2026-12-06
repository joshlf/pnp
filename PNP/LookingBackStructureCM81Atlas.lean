/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CM81SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Chew–Machtey (1981): Looking-Back Structure & Subrecursive Degrees Atlas

This capstone atlas synthesizes the complete formalization of Paul Chew and Michael Machtey,
*"A note on structure and looking back applied to the relative complexity of computable
functions"*, *Journal of Computer and System Sciences* **22**(1):53–59 (February 1981),
`doi:10.1016/0022-0000(81)90021-0`, across four core modules and five live cross-module bridges:

1. **Concrete Machine, Transducer & Oracle-Stack Model (`PNP.CM81MachineAndRedModelCore`):**
   - Self-delimiting binary word pairing (`pairWord`/`unpairWord`), exact step-counted
     polynomial transducers (`WordTrans`, `evalTrans`), oracle-stack decision programs
     (`WordProg`, `evalWPWith`), injective Gödel encodings (`decodeTrans_encodeTrans`,
     `decodeProg_encodeProg`), the uniform looking-back state machine (`lbStepCap`, `lbRunCap`),
     and stack-composition soundness (`evalWPWith_stack_sound`).
2. **Complexity Classes, Reducibilities & Looking-Back Engine
   (`PNP.CM81LookingBackDiagonalizationCore`):**
   - Uniform complexity classes (`ComputableLang`, `InP`, `InNP`, `InE`), polynomial-time
     many-one and Turing reducibilities (`PolyManyOneRed`, `PolyTuringRed`), self-contained
     closure (`inter_inP_polyTuringRed`, `inNP_inter_inP`, `inE_inter_inP`), universal
     `NP`-complete language `npCompleteLang`, and the master looking-back uniform gap theorem
     (`cm81_lookback_uniform_gap`).
3. **Subrecursive Lattice Embeddings, Incomparable Pairs & Minimal Pairs
   (`PNP.CM81SubrecursiveLatticeAndPairsCore`):**
   - **Flagship Theorem 1 (`cm81_generalized_ladner_incomparable_pairs`):** For any computable
     `A ∉ InP`, constructs computable `C₀, C₁ ∈ InP(A)` strictly above `InP`, strictly below
     `A`, and `≤_T^p`-incomparable, plus an infinite pairwise incomparable antichain and an
     order-, join-, and meet-preserving embedding of the countable atomless Boolean algebra
     `B_∞` (`cm81_boolean_lattice_embedding`) strictly below `A`.
   - **Flagship Theorem 2 (`cm81_minimal_pair_and_exp_unconditional` &
     `cm81_unconditional_incomparable_and_minimal_exp_pair`):** Constructive Chew–Machtey
     minimal pair theorem (`∀ E, E ≤_T^p D₀ → E ≤_T^p D₁ → E ∈ InP`), unconditionally
     instantiated in `InE \ InP` via `expDiagLang` and conditionally in `InNP \ InP` under
     `¬ InP npCompleteLang`.
4. **Sharpness Contrasts & Executable Witnesses (`PNP.CM81SharpnessAndWitnessTheorem`):**
   - **Contrast 1 (`cm81_sharpness_p_collapse_obstruction`):** Collapse of every pair below
     `A ∈ InP`.
   - **Contrast 2 (`cm81_sharpness_unbounded_lookback_exp_escape` &
     `cm81_sharpness_overfast_schedule_failure`):** Exponential escape when dropping the
     step-bounded look-back budget, and failure of incomparability/minimal-pair collapse under
     the over-fast schedule `stage(n) = n` on `mod2PadDiagLang ∈ InE \ InP`.
   - **Contrast 3 (`cm81_sharpness_manyOne_vs_turing_minimal_pair`):** Explicit separation of
     `≤_m^p`-minimal pairs from `≤_T^p`-minimal pairs via `(towerDiagLang, complLang towerDiagLang)`,
     accompanied by kernel-checked `decide` & operational trace witnesses
     (`cm81_concrete_decide_witnesses`).
5. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ConstructiveKarpLipton`):** Pairs Chew–Machtey's uniform looking-back
     structure with choice-free Shannon non-uniform circuit lower bounds and self-reducible
     Karp–Lipton $\Pi_2 \leftrightarrow \Sigma_2$ collapse.
   - **Bridge 2 (`PNP.SelfReduciblePSPACE`):** Contrasts Chew–Machtey's uniform step-bounded
     oracle-splitting simulator against `TQBF` Bellman local tests and the unconditional
     non-uniformity of `QBF`-collapsing oracle solvers.
   - **Bridge 3 (`PNP.FiniteAutomata`):** Compiles every finite length-bounded prefix of any
     `CM81` language (including the unconditional `InE \ InP` minimal pair `D₀, D₁`) into an
     exact finite-state DFA (`FiniteAutomata.compile`) lying in both `Language.IsRegular` and
     `CM81.InP`, sharpening the finite-window vs. infinite-horizon boundary.
   - **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs the unconditional `InE \ InP`
     looking-back lattice and minimal-pair theorems with Chandra–Kozen–Stockmeyer's
     `ALOGSPACE = P` and `APSPACE = EXPTIME` simulation identities and `TQBF ∈ ATIME(n)`.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unifies the entire Chew–Machtey development
     with the repository's constructive separation core and four-barrier synthesis, isolating
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5 and
     the capstone `cm81_looking_back_structure_atlas`.

## Scope Disclosure

- All `InE \ InP` looking-back lattice embeddings, infinite antichains, incomparable pairs,
  `≤_T^p`-minimal pairs, and `≤_m^p` vs. `≤_T^p` minimal-pair separations are proved
  unconditionally inside the concrete `WordTrans`/`WordProg` model.
- The `InNP \ InP` intermediate-degree and minimal-pair consequences are explicitly
  conditioned on `¬ InP npCompleteLang`; unrelativized `P vs NP` remains open and is not
  claimed to be resolved.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LookingBackStructureCM81Atlas

open PNP.CM81
open PNP.ConstructiveKarpLipton (InPPoly diagonalHardLang diagonalHardLang_not_inPPoly
  diagonalHardLang_not_inP inPPoly_satWord_imp_pi2_iff_sigma2)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF bstarQBF bstarQBF_collapsing
  no_uniform_qbf_collapsing_solver)
open PNP.FiniteAutomata (compile compile_accepts decideWord decideWord_iff list_language_regular)
open PNP.CKSAPTimeEqPSPACETheorem (alogspace_p_simulations apspace_exptime_simulations
  qbfATM qbfATM_eval)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.ConstructiveKarpLipton` -/

/-- **Bridge 1 (`PNP.ConstructiveKarpLipton`):**
Unites Chew–Machtey's unconditional `InE \ InP` incomparable/minimal pair & `B_∞` lattice and
conditional `InNP \ InP` intermediate minimal pair with `ConstructiveKarpLipton`'s choice-free
non-uniform circuit lower bound (`diagonalHardLang ∉ P/poly`, `diagonalHardLang ∉ P`) and
self-reducible Karp–Lipton collapse (`InPPoly satWord → Π₂ ↔ Σ₂`). -/
theorem bridge_cm81_constructive_karp_lipton :
    -- (1) Unconditional `InE \ InP` Chew–Machtey minimal & incomparable pair + `B_∞` embedding:
    (∃ (D₀ D₁ : Lang) (embed : DyadicElem → Lang),
      InE D₀ ∧ InE D₁ ∧ ¬ InP D₀ ∧ ¬ InP D₁ ∧
      ¬ PolyTuringRed D₀ D₁ ∧ ¬ PolyTuringRed D₁ D₀ ∧
      (∀ E : Lang, PolyTuringRed E D₀ → PolyTuringRed E D₁ → InP E) ∧
      (∀ d₁ d₂ : DyadicElem, d₁.Le d₂ ↔ PolyTuringRed (embed d₁) (embed d₂))) ∧
    -- (2) Conditional `P ≠ NP` intermediate minimal pair in `InNP \ InP`:
    (¬ InP npCompleteLang →
      ∃ C₀ C₁ : Lang, InNP C₀ ∧ InNP C₁ ∧ ¬ InP C₀ ∧ ¬ InP C₁ ∧
        ¬ PolyTuringRed C₀ C₁ ∧ ¬ PolyTuringRed C₁ C₀ ∧
        (∀ E : Lang, PolyTuringRed E C₀ → PolyTuringRed E C₁ → InP E)) ∧
    -- (3) Choice-free non-uniform lower bound & Karp–Lipton `Π₂ ↔ Σ₂` collapse:
    (¬ InPPoly diagonalHardLang ∧ ¬ SATCertificate.InP diagonalHardLang ∧
      (InPPoly SATCertificate.satWord →
        ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
          PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
            ∃ Cs : List PNP.OracleCircuit.Circuit,
              Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
              (∀ (m : Nat) (hm : m < Cs.length),
                (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
              ∀ (u : PNP.ConstructiveKarpLipton.Word) (hu : u.length = n₁),
                (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                  (fun i => PNP.OracleCircuit.lookup
                    (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                      (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) := by
  obtain ⟨D₀, D₁, embed, hE0, hE1, hnP0, hnP1, _, _, _, _, h01, h10, hMin, _, hOrd⟩ :=
    cm81_unconditional_incomparable_and_minimal_exp_pair
  refine ⟨⟨D₀, D₁, embed, hE0, hE1, hnP0, hnP1, h01, h10, hMin, hOrd⟩, ?_,
    ⟨diagonalHardLang_not_inPPoly, diagonalHardLang_not_inP,
      inPPoly_satWord_imp_pi2_iff_sigma2⟩⟩
  intro hPneNP
  obtain ⟨C₀, C₁, hNP0, hNP1, h0P, h1P, _, _, _, _, h01', h10', hMin'⟩ :=
    cm81_np_intermediate_incomparable_and_minimal_pair hPneNP
  exact ⟨C₀, C₁, hNP0, hNP1, h0P, h1P, h01', h10', hMin'⟩

/-! ## Section 2: Bridge 2 — `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 2 (`PNP.SelfReduciblePSPACE`):**
Contrasts Chew–Machtey's uniform looking-back oracle-splitting simulator and `WordProg` Gödel
codec against the `SelfReduciblePSPACE` `TQBF` regime (`passesQBFLocalTests_iff_correct`,
`decodeQBF_encodeQBF`, `bstarQBF_collapsing`, and `no_uniform_qbf_collapsing_solver`). -/
theorem bridge_cm81_self_reducible_pspace :
    -- (1) Generalized Chew–Machtey minimal pair below any computable `A ∉ InP` + codec round-trip:
    ((∀ (A : Lang), ComputableLang A → ¬ InP A →
        ∃ D₀ D₁ : Lang, PolyTuringRed D₀ A ∧ PolyTuringRed D₁ A ∧
          ¬ InP D₀ ∧ ¬ InP D₁ ∧ ¬ PolyTuringRed D₀ D₁ ∧ ¬ PolyTuringRed D₁ D₀ ∧
          (∀ E : Lang, PolyTuringRed E D₀ → PolyTuringRed E D₁ → InP E)) ∧
      (∀ p : WordProg, decodeProg (encodeProg p) = p)) ∧
    -- (2) `TQBF` 3-call Bellman local-test equivalence & monotone codec round-trip:
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (evalQBF qs f))) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩)) ∧
    -- (3) `QBF`-collapsing closure oracle & unconditional uniform-oracle refutation:
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle bstarQBF ∧
      ¬ ∃ e : Nat, ∀ A : PNP.SATCertificate.Word → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
          ∃ c k : Nat, ∀ x : PNP.SATCertificate.Word, ∃ b : Bool,
            PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
            (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨⟨fun A hC hNP => ?_, decodeProg_encodeProg⟩,
    ⟨passesQBFLocalTests_iff_correct, decodeQBF_encodeQBF⟩,
    ⟨bstarQBF_collapsing, no_uniform_qbf_collapsing_solver⟩⟩
  obtain ⟨D₀, D₁, _, _, h0A, h1A, _, _, h0P, h1P, h01, h10, hMin, _, _⟩ :=
    cm81_minimal_pair_and_exp_unconditional hC hNP
  exact ⟨D₀, D₁, h0A, h1A, h0P, h1P, h01, h10, hMin⟩

/-! ## Section 3: Bridge 3 — `PNP.FiniteAutomata` -/

/-- Explicit finite support list of a language `L : Lang` truncated to word length `≤ N`. -/
def cm81PrefixSupport (L : Lang) (N : ℕ) : List Word :=
  (wordsUpTo N).filter (fun w => L w)

/-- Membership characterization for `cm81PrefixSupport L N`. -/
theorem mem_cm81PrefixSupport_iff (L : Lang) (N : ℕ) (w : Word) :
    w ∈ cm81PrefixSupport L N ↔ w.length ≤ N ∧ L w = true := by
  simp only [cm81PrefixSupport, List.mem_filter, mem_wordsUpTo_iff]

/-- **Bridge 3 (`PNP.FiniteAutomata` — Finite-Prefix DFA Compilation vs. Infinite Look-Back):**
For EVERY language `L : Lang` and EVERY cutoff `N : ℕ`:
1. `FiniteAutomata.compile (cm81PrefixSupport L N)` is an explicit finite-state DFA recognizing
   `{w | w.length ≤ N ∧ L w = true}`, establishing both `Language.IsRegular` and `CM81.InP`;
2. Applied to the unconditional `InE \ InP` Chew–Machtey minimal pair `(D₀, D₁)`: every finite
   prefix truncation of `D₀` and `D₁` compiles to a regular DFA in `CM81.InP`, while the full
   unbounded look-back slices `D₀, D₁` escape `CM81.InP`, remain `≤_T^p`-incomparable, and
   collapse every common Turing lower bound into `CM81.InP`! -/
theorem bridge_cm81_finite_automata :
    -- (1) Universal finite-prefix DFA compilation & `InP` membership:
    (∀ (L : Lang) (N : ℕ),
      (∀ w : Word, w ∈ (compile (cm81PrefixSupport L N)).accepts ↔
        w.length ≤ N ∧ L w = true) ∧
      (∀ w : Word, decideWord (cm81PrefixSupport L N) w = true ↔
        w.length ≤ N ∧ L w = true) ∧
      Language.IsRegular ({w : Word | w.length ≤ N ∧ L w = true} : Language Bool) ∧
      InP (fun w => (cm81PrefixSupport L N).contains w)) ∧
    -- (2) Contrast on the unconditional `InE \ InP` Chew–Machtey minimal pair:
    (∃ D₀ D₁ : Lang,
      InE D₀ ∧ InE D₁ ∧ ¬ InP D₀ ∧ ¬ InP D₁ ∧
      ¬ PolyTuringRed D₀ D₁ ∧ ¬ PolyTuringRed D₁ D₀ ∧
      (∀ E : Lang, PolyTuringRed E D₀ → PolyTuringRed E D₁ → InP E) ∧
      (∀ N : ℕ,
        Language.IsRegular ({w : Word | w.length ≤ N ∧ D₀ w = true} : Language Bool) ∧
        Language.IsRegular ({w : Word | w.length ≤ N ∧ D₁ w = true} : Language Bool))) := by
  have hPrefix : ∀ (L : Lang) (N : ℕ),
      (∀ w : Word, w ∈ (compile (cm81PrefixSupport L N)).accepts ↔
        w.length ≤ N ∧ L w = true) ∧
      (∀ w : Word, decideWord (cm81PrefixSupport L N) w = true ↔
        w.length ≤ N ∧ L w = true) ∧
      Language.IsRegular ({w : Word | w.length ≤ N ∧ L w = true} : Language Bool) ∧
      InP (fun w => (cm81PrefixSupport L N).contains w) := by
    intro L N
    have hreg : Language.IsRegular ({w : Word | w.length ≤ N ∧ L w = true} : Language Bool) := by
      have heq : ({w : Word | w.length ≤ N ∧ L w = true} : Language Bool) =
          {w | w ∈ cm81PrefixSupport L N} := by
        ext w; exact (mem_cm81PrefixSupport_iff L N w).symm
      rw [heq]
      exact list_language_regular (cm81PrefixSupport L N)
    exact ⟨fun w => (compile_accepts _ w).trans (mem_cm81PrefixSupport_iff L N w),
      fun w => (decideWord_iff _ w).trans (mem_cm81PrefixSupport_iff L N w),
      hreg,
      inP_mem_list (cm81PrefixSupport L N)⟩
  obtain ⟨D₀, D₁, _, hE0, hE1, hnP0, hnP1, _, _, _, _, h01, h10, hMin, _, _⟩ :=
    cm81_unconditional_incomparable_and_minimal_exp_pair
  exact ⟨hPrefix, ⟨D₀, D₁, hE0, hE1, hnP0, hnP1, h01, h10, hMin,
    fun N => ⟨(hPrefix D₀ N).2.2.1, (hPrefix D₁ N).2.2.1⟩⟩⟩

/-! ## Section 4: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Pairs Chew–Machtey's unconditional `InE \ InP` looking-back minimal pair, `≤_m^p` vs. `≤_T^p`
minimal-pair separation, and `P`-collapse sharpness obstruction with Chandra–Kozen–Stockmeyer's
`TQBF ∈ ATIME(n)`, `ALOGSPACE = P`, and `APSPACE = EXPTIME` simulation theorems. -/
theorem bridge_cm81_cks_alternation_hierarchy :
    -- (1) Unconditional `CM81` `InE \ InP` minimal pair & `≤_m^p` vs `≤_T^p` boundary:
    ((∃ D₀ D₁ : Lang, InE D₀ ∧ InE D₁ ∧ ¬ InP D₀ ∧ ¬ InP D₁ ∧
        ¬ PolyTuringRed D₀ D₁ ∧ ¬ PolyTuringRed D₁ D₀ ∧
        (∀ E : Lang, PolyTuringRed E D₀ → PolyTuringRed E D₁ → InP E)) ∧
      (∃ L₀ L₁ : Lang, InE L₀ ∧ InE L₁ ∧ ¬ InP L₀ ∧ ¬ InP L₁ ∧
        (∀ E : Lang, PolyManyOneRed E L₀ → PolyManyOneRed E L₁ → InP E) ∧
        PolyTuringRed L₀ L₁ ∧
        ¬ (∀ E : Lang, PolyTuringRed E L₀ → PolyTuringRed E L₁ → InP E))) ∧
    -- (2) CKS alternating `TQBF` evaluation:
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) ∧
    -- (3) CKS `ALOGSPACE ⊆ P` & `APSPACE ⊆ EXPTIME` fixpoint simulations:
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
        ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
          (_ : DecidableEq Γ) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (c b : ℕ),
          ∀ x : List Bool,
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
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
        ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
          (_ : DecidableEq Γ) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (S : ℕ → ℕ) (b : ℕ),
          PNP.CKSAPTimeEqPSPACETheorem.PolyBounded S ∧
          ∀ x : List Bool,
            (L x = true ↔ M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
              (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (S x.length))
              (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
                (S x.length)).card) ∧
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (S x.length)).card ≤
              Fintype.card Q * ((x.length + 1) *
                (S x.length * (Fintype.card Γ + 1) ^ S x.length)) ∧
            PNP.CKSAlternatingTimeVsSpaceCore.fixpointTests (M.toATM x)
              (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (S x.length)) ≤
              (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
                (S x.length)).card *
                (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
                  (S x.length)).card * (b + 1))) := by
  obtain ⟨D₀, D₁, _, hE0, hE1, hnP0, hnP1, _, _, _, _, h01, h10, hMin, _, _⟩ :=
    cm81_unconditional_incomparable_and_minimal_exp_pair
  obtain ⟨L₀, L₁, hLE0, hLE1, hLnP0, hLnP1, hMMin, hLT01, _, hNotTMin⟩ :=
    cm81_sharpness_manyOne_vs_turing_minimal_pair
  exact ⟨⟨⟨D₀, D₁, hE0, hE1, hnP0, hnP1, h01, h10, hMin⟩,
      ⟨L₀, L₁, hLE0, hLE1, hLnP0, hLnP1, hMMin, hLT01, hNotTMin⟩⟩,
    qbfATM_eval,
    ⟨alogspace_p_simulations.1, apspace_exptime_simulations.1⟩⟩

/-! ## Section 5: Bridge 5 (`PNP.GrandBarrierSynthesis`) & Unified Atlas Capstone -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Synthesizes Chew–Machtey's unconditional looking-back lattice & minimal-pair structure, all
three sharpness boundaries, and the executable witness suite with `GrandBarrierSynthesis`'s
constructive separation core and four-barrier synthesis (isolating
`[Entailment.Consistent Peano]` strictly to this bridge and the unified Atlas). -/
theorem bridge_cm81_grand_barrier_synthesis [Entailment.Consistent Peano] :
    -- (1) Unconditional `CM81` looking-back lattice, minimal pair & sharpness boundaries:
    ((∃ (D₀ D₁ : Lang) (embed : DyadicElem → Lang),
        InE D₀ ∧ InE D₁ ∧ ¬ InP D₀ ∧ ¬ InP D₁ ∧
        ¬ PolyTuringRed D₀ D₁ ∧ ¬ PolyTuringRed D₁ D₀ ∧
        (∀ E : Lang, PolyTuringRed E D₀ → PolyTuringRed E D₁ → InP E) ∧
        (∀ d₁ d₂ : DyadicElem, d₁.Le d₂ ↔ PolyTuringRed (embed d₁) (embed d₂))) ∧
      (∀ A : Lang, InP A → ∀ D : Lang, PolyTuringRed D A → InP D) ∧
      (∃ L₀ L₁ : Lang, InE L₀ ∧ InE L₁ ∧ ¬ InP L₀ ∧ ¬ InP L₁ ∧
        (∀ E : Lang, PolyManyOneRed E L₀ → PolyManyOneRed E L₁ → InP E) ∧
        PolyTuringRed L₀ L₁ ∧
        ¬ (∀ E : Lang, PolyTuringRed E L₀ → PolyTuringRed E L₁ → InP E))) ∧
    -- (2) `GrandBarrierSynthesis` constructive `[propext, Quot.sound]` lower-bound core:
    (¬ InPPoly diagonalHardLang ∧
      (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f)) ∧
    -- (3) `GrandBarrierSynthesis` relativization & natural-proofs barrier components:
    ((¬ PNP.OracleCounterexample.RelativizedQ1 ∧
        (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  obtain ⟨D₀, D₁, embed, hE0, hE1, hnP0, hnP1, _, _, _, _, h01, h10, hMin, _, hOrd⟩ :=
    cm81_unconditional_incomparable_and_minimal_exp_pair
  obtain ⟨L₀, L₁, hLE0, hLE1, hLnP0, hLnP1, hMMin, hLT01, _, hNotTMin⟩ :=
    cm81_sharpness_manyOne_vs_turing_minimal_pair
  have hCore := unconditional_constructive_separations_choice_free
  have hBar := four_barrier_and_escape_route_synthesis
  exact ⟨⟨⟨D₀, D₁, embed, hE0, hE1, hnP0, hnP1, h01, h10, hMin, hOrd⟩,
      fun A hA => (cm81_sharpness_p_collapse_obstruction hA).1,
      ⟨L₀, L₁, hLE0, hLE1, hLnP0, hLnP1, hMMin, hLT01, hNotTMin⟩⟩,
    ⟨hCore.2.1, hCore.1⟩,
    ⟨⟨hBar.1.1.2.1, hBar.1.1.2.2.2.2.2.2⟩, hBar.2.1.1⟩⟩

/-- **Unified Chew–Machtey (1981) Looking-Back Structure Atlas
(`cm81_looking_back_structure_atlas`):**
Single capstone theorem uniting:
1. Flagship Theorem 1 (generalized Ladner incomparable pairs, infinite antichain & countable
   atomless Boolean lattice `B_∞` below any computable `A ∉ InP`),
2. Flagship Theorem 2 (constructive `≤_T^p`-minimal pair theorem + unconditional `InE \ InP`
   and conditional `InNP \ InP` instantiations),
3. All three sharpness contrasts (`P`-collapse obstruction, unbounded look-back `EXP` escape
   & over-fast `stage(n) = n` failure, and `≤_m^p` vs. `≤_T^p` minimal-pair boundary),
4. Kernel-checked executable `decide` witness suite (`cm81_concrete_decide_witnesses`), and
5. All five live cross-module bridges (`ConstructiveKarpLipton`, `SelfReduciblePSPACE`,
   `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem cm81_looking_back_structure_atlas [Entailment.Consistent Peano] :
    -- (1) Generalized Chew–Machtey looking-back incomparable pairs & `B_∞` lattice below `A ∉ P`:
    (∀ A : Lang, ComputableLang A → ¬ InP A →
      ∃ (C₀ C₁ : Lang) (antichain : ℕ → Lang) (embed : DyadicElem → Lang),
        ComputableLang C₀ ∧ ComputableLang C₁ ∧
        PolyTuringRed C₀ A ∧ PolyTuringRed C₁ A ∧
        ¬ PolyTuringRed A C₀ ∧ ¬ PolyTuringRed A C₁ ∧
        ¬ InP C₀ ∧ ¬ InP C₁ ∧
        ¬ PolyTuringRed C₀ C₁ ∧ ¬ PolyTuringRed C₁ C₀ ∧
        (InNP A → InNP C₀ ∧ InNP C₁) ∧
        (∀ i : ℕ, ComputableLang (antichain i) ∧ PolyTuringRed (antichain i) A ∧
          ¬ PolyTuringRed A (antichain i) ∧ ¬ InP (antichain i)) ∧
        (∀ i j : ℕ, i ≠ j → ¬ PolyTuringRed (antichain i) (antichain j)) ∧
        (∀ d : DyadicElem, PolyTuringRed (embed d) A ∧ ¬ PolyTuringRed A (embed d)) ∧
        (∀ d₁ d₂ : DyadicElem, d₁.Le d₂ ↔ PolyTuringRed (embed d₁) (embed d₂)) ∧
        (∀ d₁ d₂ : DyadicElem, ∀ E : Lang,
          (PolyTuringRed E (embed d₁) ∧ PolyTuringRed E (embed d₂)) ↔
            PolyTuringRed E (embed (d₁.inter d₂)))) ∧
    -- (2) Unconditional `InE \ InP` minimal pair & conditional `P ≠ NP` minimal pair:
    ((∃ (D₀ D₁ : Lang) (embed : DyadicElem → Lang),
        InE D₀ ∧ InE D₁ ∧ ¬ InP D₀ ∧ ¬ InP D₁ ∧
        ¬ PolyTuringRed D₀ D₁ ∧ ¬ PolyTuringRed D₁ D₀ ∧
        (∀ E : Lang, PolyTuringRed E D₀ → PolyTuringRed E D₁ → InP E) ∧
        (∀ d₁ d₂ : DyadicElem, d₁.Le d₂ ↔ PolyTuringRed (embed d₁) (embed d₂))) ∧
      (¬ InP npCompleteLang →
        ∃ C₀ C₁ : Lang, InNP C₀ ∧ InNP C₁ ∧ ¬ InP C₀ ∧ ¬ InP C₁ ∧
          ¬ PolyTuringRed C₀ C₁ ∧ ¬ PolyTuringRed C₁ C₀ ∧
          (∀ E : Lang, PolyTuringRed E C₀ → PolyTuringRed E C₁ → InP E))) ∧
    -- (3) Three sharpness contrasts (`P`-collapse, look-back budget/schedule, `≤_m^p` vs `≤_T^p`):
    ((∀ A : Lang, InP A → ∀ D : Lang, PolyTuringRed D A → InP D) ∧
      (¬ PolyTuringRed (interLang (fun _ => true) expDiagLang) (fun _ => true)) ∧
      (InE mod2PadDiagLang ∧ ¬ InP fastMod2Slice0 ∧
        PolyManyOneRed fastMod2Slice0 fastMod2Slice1) ∧
      (∃ L₀ L₁ : Lang, InE L₀ ∧ InE L₁ ∧ ¬ InP L₀ ∧ ¬ InP L₁ ∧
        (∀ E : Lang, PolyManyOneRed E L₀ → PolyManyOneRed E L₁ → InP E) ∧
        PolyTuringRed L₀ L₁ ∧
        ¬ (∀ E : Lang, PolyTuringRed E L₀ → PolyTuringRed E L₁ → InP E))) ∧
    -- (4) Concrete `decide` & operational trace witnesses:
    (cm81LookBackStage (.constB true) 2 = 1 ∧ cm81LookBackStage (.constB true) 6 = 2 ∧
      tower 1 = 16 ∧ towerStage 16 = 1) ∧
    -- (5) Live five-module bridge conclusions:
    (¬ InPPoly diagonalHardLang ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle bstarQBF ∧
      (∀ (L : Lang) (N : ℕ),
        Language.IsRegular ({w : Word | w.length ≤ N ∧ L w = true} : Language Bool)) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hb1 := bridge_cm81_constructive_karp_lipton
  have hb2 := bridge_cm81_self_reducible_pspace
  have hb3 := bridge_cm81_finite_automata
  have hb4 := bridge_cm81_cks_alternation_hierarchy
  have hb5 := bridge_cm81_grand_barrier_synthesis
  have hExp := cm81_sharpness_unbounded_lookback_exp_escape
  have hFast := cm81_sharpness_overfast_schedule_failure
  have hWit := cm81_concrete_decide_witnesses
  exact ⟨fun A hC hNP => cm81_generalized_ladner_incomparable_pairs hC hNP,
    ⟨hb1.1, hb1.2.1⟩,
    ⟨hb5.1.2.1, hExp.2.2.2.2.1, ⟨hFast.2.1, hFast.2.2.2.1, hFast.2.2.2.2.1⟩, hb5.1.2.2⟩,
    ⟨hWit.2.2.2.1.1, hWit.2.2.2.1.2, hWit.2.2.2.2.2.2.1, hWit.2.2.2.2.2.2.2⟩,
    ⟨hb1.2.2.1, hb2.2.2.1, fun L N => (hb3.1 L N).2.2.1, hb4.2.1, hb5.2.2.1.2⟩⟩

end PNP.LookingBackStructureCM81Atlas
