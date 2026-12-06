/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kozen97KATAlgebraAndGuardedCore
import PNP.Kozen97KATCompletenessCore
import PNP.Kozen97HoareAndCompilerOptTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Kleene Algebra with Tests (Kozen 1997 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Dexter Kozen's
1997 TOPLAS landmark (*Kleene algebra with tests*, ACM Trans. Program. Lang. Syst.
19(3):427–443, May 1997, `doi:10.1145/256167.256195`), together with Kozen's 1994
completeness of Kleene algebra, Kozen & Smith's (1996) guarded-string and relational
completeness of KAT, Kozen's (2000) algebraic subsumption of Propositional Hoare Logic,
and five live structural cross-module bridges across the repository's automata,
computability, alternation, and complexity-barrier infrastructure:

1. **KAT Algebra, Guarded-String & Relational Models (`PNP.Kozen97KATAlgebraAndGuardedCore`):**
   - Complete axiomatizations of `KleeneAlg K`, `TestOps B`, and `KAT K B` (`b ≤ 1`,
     `b · b = b`, `b · c = c · b`, `b + ¬b = 1`, `b · ¬b = 0`) together with the KA order
     and star calculus (`kstar_slide`, `kstar_denest`, `kstar_bisim`, `kstar_bisim_right_le`).
   - Canonical semantic models: **Relational KAT** (`RelKAT S`) and **Guarded-String
     Language KAT** (`GSKAT Atom A`) with coalesced product `⋄` and Kleene star.
   - Boolean-test normal forms (`BExpr.evalK_normalForm`, `BExpr.evalK_eq_of_eval_eq`),
     finite matrix Kleene algebras (`FMat Q K`, `FMat.matStarFin`, `FMat.fmat_bisim`),
     and Antimirov partial derivatives (`KARegExp.pderivList`, `KARegExp.closureList`).
2. **Guarded-String Completeness, Decidability & Relational Completeness
   (`PNP.Kozen97KATCompletenessCore`):**
   - Plain KA completeness (`ka_completeness_theorem`) via Antimirov NFA → subset DFA →
     reachable product-DFA matrix bisimulation, plus a verified bitmask-BFS decider
     (`decideKAEquivList_iff`).
   - Constructive Kozen–Smith reduction (`katToMatList`, `regRedList`, `katNormalFormList`)
     proving `KATDeriv e (katNormalFormList ts atoms e)` and exact guarded-string language
     coincidence (`regRedList_lang_eq_iff`), yielding **Flagship KAT Completeness**
     (`kozen97_kat_completeness`), **Decidable Equational Equivalence**
     (`decideKATEquivList_iff`, `decideKATEquiv_iff`), and **Relational Completeness**
     (`kozen97_relational_completeness`) via the faithful embedding
     `gsToRel : GSKAT (Atom T) A → RelKAT (GuardedString (Atom T) A)`.
3. **Propositional Hoare Logic, Compiler Optimizations & Sharpness
   (`PNP.Kozen97HoareAndCompilerOptTheorem`):**
   - **Flagship Theorem 1 (`kozen97_phl_subsumption_theorem`):** Pure equational Hoare
     triples `HoareTriple b p c := tEmb b * p * tEmb (¬c) = 0`, deriving every PHL rule
     (skip, abort, test, choice, sequence, conditional, while-loop, consequence) in any
     `KAT`, plus relational exactness (`hoareTriple_relKAT_iff`) and syntactic completeness
     (`katDeriv_hoare_iff_rel`).
   - **Flagship Theorem 2 (`kozen97_compiler_optimizations_theorem`):** Dead-code
     elimination, `k`-fold loop unrolling, loop-invariant test and initialization hoisting,
     disjunctive-guard loop splitting, and Kozen's nested-`while` denesting normal form.
   - **Flagship Theorem 3 (`kozen97_sharpness_and_decide_witnesses`):** Two-state
     non-commutativity `b · p ≠ p · b`, axiom-omission countermodels proving both
     `b · ¬b = 0` (`kozen97_omit_mul_not_breaks_hoare_while`) and `b ≤ 1`
     (`kozen97_omit_le_one_breaks_hoare_while`) are necessary for Hoare-While soundness,
     and kernel-checked `decide` witnesses on `decideKATEquivList` and `decideKAEquivList`.
4. **Five Live Structural Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Structurally compiles every Mathlib `DFA`
     (including `PNP.FiniteAutomata.compile` and `PNP.FiniteAutomata.diagonalDFA`) into
     `FiniteDFA` (`dfaToFiniteDFA`), proving exact run and language coincidence
     (`dfaToFiniteDFA_lang`) and universal algebraic Kleene-matrix equivalence across all
     Kleene algebras (`compile_val_eq_of_words_eq`), paired with `decideKATEquivList_iff`.
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Contrasts primitive-recursive Peano
     arithmetic proof verification (`primrecRel_proof_peano`, `primrecPred_badCode`) with
     Kozen's decidable equational theory of KAT (`decideKATEquiv_iff`) and decidable
     Propositional Hoare Logic equations (`katDeriv_hoare_iff_rel`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Directly encodes every alternating
     machine configuration graph `M : ATM C` into `RelKAT C` via the active-configuration
     test `atmActivePred M` and successor relation `atmNextRel M`, proving that KAT Kleene
     star `(b · p)⋆` coincides with `ATM.Reach` (`atmReach_iff_kstar`), KAT `whileDo`
     coincides with halting execution paths (`atmWhile_iff_halting_reach`), and CKS
     `SpaceBound` coincides with a KAT Hoare triple (`atmSpaceBound_iff_hoare`), paired
     with CKS alternation/space closure (`pspace_subset_npspace`, `aptime_compl`,
     `sigma_in_dspace`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs local downward self-testing for `TQBF`
     (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with Kozen–Smith's constructive
     guarded-string reduction (`regRedList_lang_eq_iff`), relational completeness
     (`kozen97_relational_completeness`), and verified compiler optimizations.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites all KAT completeness, PHL, compiler
     optimization, and sharpness theorems with the repository's unconditional constructive
     circuit lower bounds (`kleeneAlgebraTests_kozen97_grand_atlas`) and consistency-conditional
     four-barrier synthesis (`kleeneAlgebraTests_kozen97_with_barriers`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Prior Mechanizations:** Kleene algebra completeness is due to Dexter
  Kozen (Information and Computation 1994); KAT, its guarded-string and relational
  completeness, decidable equational theory, Propositional Hoare Logic subsumption, and
  algebraic compiler optimization proofs are due to Kozen & Smith (CSL 1996) and Kozen
  (TOPLAS 1997, `doi:10.1145/256167.256195`; TOCL 2000). Notable prior mechanizations
  include Damien Pous's Coq `RelationAlgebra` library (including KAT completeness and
  coinductive decision procedures) and Alasdair Armstrong, Victor B. F. Gomes, and Georg
  Struth's Isabelle/HOL `KAT_and_DRA` AFP library.
- **Scope Notes:**
  - The equational theory of KAT (and hence Propositional Hoare Logic equations with
    eliminable Hoare premises) is decidable (`PSPACE`-complete in the literature; our
    verified computable decider `decideKATEquivList` uses explicit bitmask product-DFA
    reachability, which is exponential in the worst case rather than space-optimal
    `PSPACE`).
  - Adding arbitrary unrestricted equational hypotheses yields the universal Horn theory of
    KAT, which is undecidable in general and outside the scope of `decideKATEquiv`.
  - Propositional Hoare Logic treats atomic tests and actions abstractly without
    first-order variable substitution or arithmetic completeness.

## References

- D. Kozen, *A completeness theorem for Kleene algebras and the algebra of regular events*,
  Information and Computation 110(2):366–390, 1994.
- D. Kozen and F. Smith, *Kleene algebra with tests: completeness and decidability*,
  CSL 1996, LNCS 1258, pp. 244–259, 1997.
- D. Kozen, *Kleene algebra with tests*, ACM Trans. Program. Lang. Syst. 19(3):427–443,
  1997, `doi:10.1145/256167.256195`.
- D. Kozen, *On Hoare logic and Kleene algebra with tests*, ACM Trans. Comput. Logic
  1(1):60–76, 2000.
- D. Pous, *Kleene algebra with tests and Coq tools for while programs*, ITP 2013,
  LNCS 7998, pp. 180–196, 2013.
- A. Armstrong, V. B. F. Gomes, and G. Struth, *Building program construction and
  verification tools from algebraic principles*, Formal Aspects of Computing 28(2):265–293,
  2016.
-/

namespace PNP.KleeneAlgebraTestsKozen97Atlas

open PNP.Kozen97KATAlgebraAndGuardedCore
open PNP.Kozen97KATCompletenessCore
open PNP.Kozen97HoareAndCompilerOptTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1: Structural Compilation of `PNP.FiniteAutomata` DFAs into Algebraic KA/KAT Matrices -/

-- Decidable equality on `PNP.FiniteAutomata.ListState words` for any decidable alphabet `α`.
instance instDecidableEqListState {α : Type} [DecidableEq α] :
    (words : List (List α)) → DecidableEq (PNP.FiniteAutomata.ListState words)
  | [] => inferInstanceAs (DecidableEq Unit)
  | word :: words =>
    letI := instDecidableEqListState words
    inferInstanceAs (DecidableEq (PNP.FiniteAutomata.WordState word ×
      PNP.FiniteAutomata.ListState words))

/-- Structurally compiles any Mathlib `DFA Γ Q` into a `FiniteDFA Γ Q` whose transition
matrix and Kleene-star state value live in any `KleeneAlg K`. -/
noncomputable def dfaToFiniteDFA {Γ Q : Type} (M : DFA Γ Q) : FiniteDFA Γ Q where
  start := M.start
  step := M.step
  accept q := by
    classical
    exact decide (q ∈ M.accept)

/-- Running `dfaToFiniteDFA M` reproduces `DFA.evalFrom` identically on every input word. -/
theorem dfaToFiniteDFA_runFrom {Γ Q : Type} (M : DFA Γ Q) (q : Q) (w : List Γ) :
    (dfaToFiniteDFA M).runFrom q w = M.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q a)

/-- Exact language coincidence: `(dfaToFiniteDFA M).lang = M.accepts`. -/
theorem dfaToFiniteDFA_lang {Γ Q : Type} (M : DFA Γ Q) :
    (dfaToFiniteDFA M).lang = M.accepts := by
  ext w
  change (dfaToFiniteDFA M).accept ((dfaToFiniteDFA M).runFrom (dfaToFiniteDFA M).start w) = true ↔
    M.eval w ∈ M.accept
  rw [dfaToFiniteDFA_runFrom]
  unfold dfaToFiniteDFA DFA.eval
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Two word lists defining the same finite language compile under `PNP.FiniteAutomata.compile`
to DFAs with identical algebraic Kleene-matrix values in every `KleeneAlg K`. -/
theorem compile_val_eq_of_words_eq {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    {K : Type} [Semiring K] [KleeneAlg K] (σ : Γ → K)
    (words₁ words₂ : List (List Γ)) (heq : ∀ w : List Γ, w ∈ words₁ ↔ w ∈ words₂) :
    (dfaToFiniteDFA (PNP.FiniteAutomata.compile words₁)).val σ =
      (dfaToFiniteDFA (PNP.FiniteAutomata.compile words₂)).val σ := by
  apply dfa_val_eq_of_lang_eq σ
  rw [dfaToFiniteDFA_lang, dfaToFiniteDFA_lang]
  ext w
  exact (PNP.FiniteAutomata.compile_accepts words₁ w).trans
    ((heq w).trans (PNP.FiniteAutomata.compile_accepts words₂ w).symm)

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Unites Mathlib DFA compilation (`compile`, `diagonalDFA`, `decideWord_iff`) with our
algebraic Kleene-matrix DFA equivalence theorem (`compile_val_eq_of_words_eq`) and
computable guarded-string KAT equivalence (`decideKATEquivList_iff`). -/
theorem kozen97_bridge_finite_automata :
    (∀ {Γ K : Type} [Fintype Γ] [DecidableEq Γ] [Semiring K] [KleeneAlg K]
      (σ : Γ → K) (words₁ words₂ : List (List Γ)),
      (∀ w, w ∈ words₁ ↔ w ∈ words₂) →
      (dfaToFiniteDFA (PNP.FiniteAutomata.compile words₁)).val σ =
        (dfaToFiniteDFA (PNP.FiniteAutomata.compile words₂)).val σ) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      (dfaToFiniteDFA (PNP.FiniteAutomata.diagonalDFA run p)).lang =
        { w | PNP.FiniteDiagonal.language run p w = true } ∧
      Language.IsRegular ({ w | PNP.FiniteDiagonal.language run p w = true } : Language Bool)) ∧
    (∀ {T A : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
      (atoms : List (Atom T)), atoms.Nodup → (∀ α, α ∈ atoms) →
      ∀ (acts : List A), (∀ p, p ∈ acts) → ∀ e₁ e₂ : KATExpr T A,
      decideKATEquivList atoms acts e₁ e₂ = true ↔ KATDeriv e₁ e₂) := by
  refine ⟨fun σ words₁ words₂ h => compile_val_eq_of_words_eq σ words₁ words₂ h,
          fun run p => ⟨?_, PNP.FiniteAutomata.diagonal_language_regular run p⟩,
          fun atoms hnd ha acts hacts e₁ e₂ =>
            decideKATEquivList_iff atoms hnd ha acts hacts e₁ e₂⟩
  rw [dfaToFiniteDFA_lang]
  ext w
  exact PNP.FiniteAutomata.diagonalDFA_accepts run p w

/-! ## Bridge 2: Peano Arithmetic Proof Checking vs. Decidable KAT & PHL Equational Theories -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Contrasts primitive-recursive Peano arithmetic proof checking (`primrecRel_proof_peano`,
`primrecPred_badCode`) with Kozen's decidable equational theory of KAT (`decideKATEquiv_iff`),
guarded-string completeness (`kozen97_kat_completeness`), and complete equational
Propositional Hoare Logic (`katDeriv_hoare_iff_rel`). -/
theorem kozen97_bridge_peano_proof_vs_kat_decidability :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {T A : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
      (e₁ e₂ : KATExpr T A),
      decideKATEquiv e₁ e₂ = true ↔ KATDeriv e₁ e₂) ∧
    (∀ {T A : Type} [Fintype T] [DecidableEq T] [DecidableEq A]
      (e₁ e₂ : KATExpr T A),
      KATDeriv e₁ e₂ ↔ e₁.gsLang = e₂.gsLang) ∧
    (∀ {T A : Type} [Fintype T] [DecidableEq T] [DecidableEq A]
      (b c : BExpr T) (e : KATExpr T A),
      KATDeriv (.mul (.mul (.test b) e) (.test (.neg c))) .zero ↔
        ∀ (S : Type) (ρT : T → Set S) (ρA : A → RelKAT S) (s t : S),
          s ∈ BExpr.evalB ρT b → (e.relEval S ρT ρA).rel s t → t ∈ BExpr.evalB ρT c) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun e₁ e₂ => decideKATEquiv_iff e₁ e₂,
   fun e₁ e₂ => kozen97_kat_completeness e₁ e₂,
   fun b c e => katDeriv_hoare_iff_rel b c e⟩

/-! ## Bridge 3: Relational KAT Semantics of `CKSAPTimeEqPSPACETheorem` Configuration Graphs -/

/-- Active-configuration test predicate `{ c | (M.mode c).IsActive }` of an alternating
machine `M : ATM C` in `RelKAT C`. -/
def atmActivePred {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) : Set C :=
  { c | (M.mode c).IsActive }

/-- One-step successor relation `d ∈ M.next c` of an alternating machine `M : ATM C` in
`RelKAT C`. -/
def atmNextRel {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) : RelKAT C :=
  ⟨fun c d => d ∈ M.next c⟩

/-- **Exact Reachability Characterization via KAT Kleene Star:**
In `RelKAT C`, the guarded-step Kleene star `(active · next)⋆` coincides with finite-length
`ATM.Reach` paths. -/
theorem atmReach_iff_kstar {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (c d : C) :
    ((tEmb (K := RelKAT C) (atmActivePred M) * atmNextRel M)⋆).rel c d ↔
      ∃ n : ℕ, M.Reach n c d := by
  have hstep : ∀ x y : C,
      (tEmb (K := RelKAT C) (atmActivePred M) * atmNextRel M).rel x y ↔
        (M.mode x).IsActive ∧ y ∈ M.next x := by
    intro x y
    change (∃ u : C, (x = u ∧ (M.mode x).IsActive) ∧ y ∈ M.next u) ↔
      (M.mode x).IsActive ∧ y ∈ M.next x
    constructor
    · rintro ⟨_, ⟨rfl, ha⟩, hy⟩; exact ⟨ha, hy⟩
    · rintro ⟨ha, hy⟩; exact ⟨x, ⟨rfl, ha⟩, hy⟩
  constructor
  · intro hrt
    induction hrt with
    | refl => exact ⟨0, .refl c⟩
    | @tail u v _ huv ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨ha, hv⟩ := (hstep u v).mp huv
      exact ⟨n + 1, M.reach_snoc hn ha hv⟩
  · rintro ⟨n, hr⟩
    induction hr with
    | refl x => exact Relation.ReflTransGen.refl
    | step ha hd _ ih =>
      exact Relation.ReflTransGen.head ((hstep _ _).mpr ⟨ha, hd⟩) ih

/-- **Exact Halting-Path Characterization via KAT `whileDo`:**
The KAT `while` loop `whileDo (atmActivePred M) (atmNextRel M)` relates `c` to `d` iff `d`
is a halting configuration reachable from `c`. -/
theorem atmWhile_iff_halting_reach {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (c d : C) :
    (whileDo (K := RelKAT C) (atmActivePred M) (atmNextRel M)).rel c d ↔
      (∃ n : ℕ, M.Reach n c d) ∧ ¬(M.mode d).IsActive := by
  unfold whileDo
  change (∃ u : C, ((tEmb (K := RelKAT C) (atmActivePred M) * atmNextRel M)⋆).rel c u ∧
      (u = d ∧ ¬(M.mode u).IsActive)) ↔ (∃ n : ℕ, M.Reach n c d) ∧ ¬(M.mode d).IsActive
  constructor
  · rintro ⟨u, hstar, rfl, hnot⟩
    exact ⟨(atmReach_iff_kstar M c u).mp hstar, hnot⟩
  · rintro ⟨hreach, hnot⟩
    exact ⟨d, (atmReach_iff_kstar M c d).mpr hreach, rfl, hnot⟩

/-- **Exact Space-Bound Characterization via KAT Hoare Triple:**
`M.SpaceBound size s c` is equivalent to the pure KAT Hoare triple
`HoareTriple {c} ((active · next)⋆) { d | size d ≤ s }` in `RelKAT C`. -/
theorem atmSpaceBound_iff_hoare {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C)
    (size : C → ℕ) (s : ℕ) (c : C) :
    M.SpaceBound size s c ↔
      HoareTriple (K := RelKAT C) {c}
        ((tEmb (K := RelKAT C) (atmActivePred M) * atmNextRel M)⋆)
        { d | size d ≤ s } := by
  rw [hoareTriple_relKAT_iff]
  constructor
  · intro hsb x d hx hstar
    have hx' : x = c := hx
    subst hx'
    obtain ⟨n, hn⟩ := (atmReach_iff_kstar M x d).mp hstar
    exact hsb n d hn
  · intro hhoare n d hreach
    exact hhoare c d rfl ((atmReach_iff_kstar M c d).mpr ⟨n, hreach⟩)

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Combines the direct `RelKAT` encoding of alternating configuration graphs
(`atmReach_iff_kstar`, `atmWhile_iff_halting_reach`, `atmSpaceBound_iff_hoare`) with the
Chandra–Kozen–Stockmeyer space/alternation theorems (`pspace_subset_npspace`, `aptime_compl`,
`sigma_in_dspace`). -/
theorem kozen97_bridge_cks_alternation_and_relkat :
    (∀ {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (size : C → ℕ) (s : ℕ) (c d : C),
      (((tEmb (K := RelKAT C) (atmActivePred M) * atmNextRel M)⋆).rel c d ↔
        ∃ n : ℕ, M.Reach n c d) ∧
       ((whileDo (K := RelKAT C) (atmActivePred M) (atmNextRel M)).rel c d ↔
        (∃ n : ℕ, M.Reach n c d) ∧ ¬(M.mode d).IsActive) ∧
       (M.SpaceBound size s c ↔
        HoareTriple (K := RelKAT C) {c}
          ((tEmb (K := RelKAT C) (atmActivePred M) * atmNextRel M)⋆)
          { x | size x ≤ s })) ∧
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) :=
  ⟨fun M size s c d =>
      ⟨atmReach_iff_kstar M c d, atmWhile_iff_halting_reach M c d,
       atmSpaceBound_iff_hoare M size s c⟩,
   ⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩⟩

/-! ## Bridge 4: Self-Reducible `PSPACE` Certificates & Constructive Kozen–Smith Reduction -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs local Bellman `QBF` self-testing certification (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with Kozen–Smith's constructive guarded-string reduction
(`regRedList_lang_eq_iff`), relational completeness (`kozen97_relational_completeness`),
and verified KAT compiler optimizations (`kozen97_compiler_optimizations_theorem`). -/
theorem kozen97_bridge_self_reducible_pspace :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {T A : Type} [Fintype T] [DecidableEq T]
      (atoms : List (Atom T)), atoms.Nodup → (∀ α, α ∈ atoms) →
      ∀ (e₁ e₂ : KATExpr T A),
      e₁.gsLang = e₂.gsLang ↔ (regRedList atoms e₁).lang = (regRedList atoms e₂).lang) ∧
    (∀ {T A : Type} [Fintype T] [DecidableEq T] [DecidableEq A] (e₁ e₂ : KATExpr T A),
      KATDeriv e₁ e₂ ↔
        ∀ (S : Type) (ρT : T → Set S) (ρA : A → RelKAT S),
          e₁.relEval S ρT ρA = e₂.relEval S ρT ρA) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   fun atoms hnd ha e₁ e₂ => regRedList_lang_eq_iff atoms hnd ha e₁ e₂,
   fun e₁ e₂ => kozen97_relational_completeness e₁ e₂⟩

/-! ## Bridge 5: Unconditional Grand Atlas & Consistency-Conditional Barrier Pairing -/

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites Kozen's (1997) guarded-string and relational completeness, decidable KAT equational
equivalence, Propositional Hoare Logic subsumption, verified compiler optimizations,
non-commutative sharpness and axiom countermodels, and kernel-checked `decide` witnesses
with the repository's unconditional constructive circuit lower bounds. -/
theorem kleeneAlgebraTests_kozen97_grand_atlas :
    -- 1. Guarded-string completeness, relational completeness, and decidability
    ((∀ {T A : Type} [Fintype T] [DecidableEq T] [DecidableEq A] (e₁ e₂ : KATExpr T A),
        KATDeriv e₁ e₂ ↔ e₁.gsLang = e₂.gsLang) ∧
     (∀ {T A : Type} [Fintype T] [DecidableEq T] [DecidableEq A] (e₁ e₂ : KATExpr T A),
        KATDeriv e₁ e₂ ↔
          ∀ (S : Type) (ρT : T → Set S) (ρA : A → RelKAT S),
            e₁.relEval S ρT ρA = e₂.relEval S ρT ρA) ∧
     (∀ {T A : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
        (e₁ e₂ : KATExpr T A),
        decideKATEquiv e₁ e₂ = true ↔ KATDeriv e₁ e₂)) ∧
    -- 2. Propositional Hoare Logic subsumption in every KAT + relational exactness
    ((∀ {K B : Type} [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B],
        (∀ b : B, HoareTriple (K := K) b 1 b) ∧
        (∀ {b c d : B} {p q : K},
          HoareTriple b p c → HoareTriple c q d → HoareTriple b (p * q) d) ∧
        (∀ {b c d : B} {p q : K},
          HoareTriple (TestOps.tMul b d) p c →
          HoareTriple (TestOps.tMul b (TestOps.tNot d)) q c →
          HoareTriple b (ite d p q) c) ∧
        (∀ {b c : B} {p : K},
          HoareTriple (TestOps.tMul c b) p c →
          HoareTriple c (whileDo b p) (TestOps.tMul c (TestOps.tNot b))) ∧
        (∀ {b b' c c' : B} {p : K},
          tEmb (K := K) b' ≤ₖ tEmb b → HoareTriple b p c → tEmb (K := K) c ≤ₖ tEmb c' →
          HoareTriple b' p c')) ∧
     (∀ {S : Type} (b : Set S) (p : RelKAT S) (c : Set S),
        HoareTriple (K := RelKAT S) b p c ↔ ∀ s t : S, s ∈ b → p.rel s t → t ∈ c)) ∧
    -- 3. Verified compiler optimizations (DCE, unrolling, LICM, nested-while denesting)
    (∀ {K B : Type} [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B],
      (∀ {b c : B} {p q r : K}, HoareTriple b p c → tEmb b * p * ite c q r = tEmb b * p * q) ∧
      (∀ (b : B) (p : K) (k : ℕ), whileDo b p = unrollWhile b p k) ∧
      (∀ {b : B} {u p : K},
        u * tEmb b = tEmb b * u → u * p = p * u → u * u = u →
        whileDo b (u * p) = ite b (u * p * whileDo b p) 1) ∧
      (∀ (b c : B) (p q : K),
        whileDo b (p * whileDo c q) =
          ite b (p * (tEmb c * q + tEmb (TestOps.tNot c) * tEmb b * p)⋆ *
            tEmb (TestOps.tNot c) * tEmb (TestOps.tNot b)) 1)) ∧
    -- 4. Sharpness, axiom-omission countermodels, and kernel-checked `decide` witnesses
    ((tEmb (K := RelKAT Bool) isTruePred * bitFlipRel ≠
        bitFlipRel * tEmb (K := RelKAT Bool) isTruePred) ∧
     (nonSubOneC * nonSubOneB * nonSubOneP * nonSubOneNotC = 0 ∧
      nonSubOneC * ((nonSubOneB * nonSubOneP)⋆ * nonSubOneNotB) * nonSubOneNotC ≠ 0) ∧
     (KATDeriv (.mul (.test synB0) (synIte synB0 synP0 .one)) (.mul (.test synB0) synP0)) ∧
     (¬ KATDeriv (.mul (.test synB0) synP0) (.mul synP0 (.test synB0)))) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separation core
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) :=
  ⟨⟨fun e₁ e₂ => kozen97_kat_completeness e₁ e₂,
    fun e₁ e₂ => kozen97_relational_completeness e₁ e₂,
    fun e₁ e₂ => decideKATEquiv_iff e₁ e₂⟩,
   ⟨fun {_ _ _ _ _ _} =>
      ⟨hoare_skip, hoare_seq, hoare_ite, hoare_while, hoare_conseq⟩,
    fun b p c => hoareTriple_relKAT_iff b p c⟩,
   fun {_ _ _ _ _ _} =>
     ⟨opt_dead_branch_after_hoare, opt_while_unroll_k,
      opt_hoist_invariant_init, opt_while_denest⟩,
   ⟨kozen97_sharpness_and_decide_witnesses.1,
    kozen97_sharpness_and_decide_witnesses.2.1,
    kozen97_sharpness_and_decide_witnesses.2.2.1,
    kozen97_sharpness_and_decide_witnesses.2.2.2.2.2⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    fun c k =>
      (PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Kozen's (1997) relational completeness and Propositional Hoare Logic subsumption with
the consistency-conditional four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem kleeneAlgebraTests_kozen97_with_barriers [Entailment.Consistent Peano] :
    (∀ {T A : Type} [Fintype T] [DecidableEq T] [DecidableEq A] (e₁ e₂ : KATExpr T A),
      KATDeriv e₁ e₂ ↔
        ∀ (S : Type) (ρT : T → Set S) (ρA : A → RelKAT S),
          e₁.relEval S ρT ρA = e₂.relEval S ρT ρA) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun e₁ e₂ => kozen97_relational_completeness e₁ e₂,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.KleeneAlgebraTestsKozen97Atlas
