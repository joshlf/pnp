/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FL79PDLSyntaxKripkeCore
import PNP.FL79FiltrationFiniteModelCore
import PNP.FL79SegerbergCompleteAndHoareTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Propositional Dynamic Logic (Fischer–Ladner 1979 & Kozen–Parikh 1981 Atlas)

This capstone atlas synthesizes the complete four-module formalization of **Propositional
Dynamic Logic (`PDL`)** after Michael J. Fischer and Richard E. Ladner (*Propositional dynamic
logic of regular programs*, JCSS 18(2):194–211, April 1979,
`doi:10.1016/0022-0000(79)90046-1`) and Dexter Kozen and Rohit Parikh (*An elementary proof of
the completeness of PDL*, TCS 14(1):113–118, April 1981,
`doi:10.1016/0304-3975(81)90019-0`), together with five live cross-module bridges across the
repository's automata, proof-checking, alternating-complexity, and barrier infrastructure:

1. **PDL Syntax, Kripke Relational Semantics & Bisimulation
   (`PNP.FL79PDLSyntaxKripkeCore`):**
   - Mutually inductive `PDLForm` (`ff`, `atom p`, `imp φ ψ`, `box α φ`, plus derived `tt`,
     `neg`, `and`, `or`, `iff`, `dia α φ`) and regular programs `PDLProg` (`prog a`,
     `seq α β`, `choice α β`, `star α`, `test φ`, plus `skip`, `fail`, `pow α n`).
   - Standard Kripke models `PDLModel W` with exact reflexive-transitive closure
     `Relation.ReflTransGen` for `star α` and diagonal guarded transitions for `test φ`.
   - All Segerberg semantic validities (`pdl_valid_K`, `pdl_valid_seq`, `pdl_valid_choice`,
     `pdl_valid_test`, `pdl_valid_mix`, and **Segerberg's Induction Axiom** `pdl_valid_ind`),
     plus full **Bisimulation Invariance** (`pdl_bisimulation_invariance`,
     `pdl_bisimulation_prog`).
2. **Fischer–Ladner Closure, Filtration FMP & Decidability
   (`PNP.FL79FiltrationFiniteModelCore`):**
   - Computable **Fischer–Ladner Closure** `flClosure : PDLForm → Finset PDLForm` satisfying
     the exact linear bound `flClosure_card_le : (flClosure φ).card ≤ formSize φ` and all
     closure properties (`flClosure_isFLClosed`).
   - **Fischer–Ladner Filtration Quotient** `FiltrationModel M (flClosure φ)` of cardinality
     `≤ 2 ^ (flClosure φ).card` (`filtrationState_card_le`) and the **Filtration Lemma**
     (`fl79_filtration_lemma`, `fl79_filtration_rel_forward`, `fl79_filtration_box_backward`).
   - **Flagship Theorem 1 (Fischer–Ladner 1979 Finite Model Property & Decidability):**
     - `fl79_finite_model_property`: `PDLSat φ ↔ ∃ n M w, n ≤ 2 ^ (flClosure φ).card ∧ pdlSat M w φ`.
     - `fl79_pdl_decidable`: executable Pratt/Fischer–Ladner Hintikka-type elimination deciders
       `decidePDLSat` and `decidePDLValid`, proved sound and complete.
3. **Segerberg Completeness, Hoare Embedding & Non-Compactness
   (`PNP.FL79SegerbergCompleteAndHoareTheorem`):**
   - **Flagship Theorem 2 (Kozen–Parikh 1981 Completeness of Segerberg's Axioms):**
     - Segerberg Hilbert proof system `PDLProof φ` with `axInd`, sound (`kp81_segerberg_sound`)
       and complete (`kp81_segerberg_complete`, `kp81_segerberg_sound_and_complete`:
       `PDLProof φ ↔ PDLValid φ`) via the finite canonical filtration model `CanModel (flList φ)`
       over consistent atoms `KPAtom (flList φ)` and the **Truth Lemma** (`kp81_truth_lemma`).
   - **Flagship Theorem 3 (Hoare Logic Embedding & Compactness Failure Sharpness):**
     - Exact imperative encodings `hoareIf B α β := (?B; α) ∪ (?¬B; β)` and
       `hoareWhile B α := (?B; α)*; ?¬B` with Hoare triples `{P} α {Q} := P → [α]Q`, deriving
       Skip, Consequence, Sequence, Conditional, and While-Invariant rules purely inside
       `PDLProof` (`hoare_skip_proof`, `hoare_conseq_proof`, `hoare_seq_proof`,
       `hoare_if_proof`, `hoare_while_schema_proof`, `hoare_while_proof`).
     - **Failure of Compactness (`fl79_pdl_not_compact`):** Every finite subset of
       `compactnessGamma a p := { ⟨a*⟩ p } ∪ { [a^n] ¬p | n : ℕ }` is satisfiable on a finite
       chain model, yet `compactnessGamma a p` is unsatisfiable.
     - **Kernel-Verified `decide` Witnesses:** `fl79_witness_flClosure_sizes`,
       `fl79_witness_decidePDLValid_segerberg_and_hoare`,
       `fl79_witness_decidePDLValid_refutations`, and `fl79_explicit_finite_countermodels`.
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Direct structural embedding of finite word-list DFAs
     into PDL regular programs (`wordProg`, `wordsProg`, `pdlRel_wordsProg_iff_mem`) linking
     `PDL` regular program algebra (`seq`, `choice`, `star`) to `PNP.FiniteAutomata` (`compile`,
     `decideWord_iff`, `list_language_regular`, `diagonal_language_regular`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with decidable, sound, and complete
     Segerberg `PDLProof` (`kp81_segerberg_sound_and_complete`, `pdlProof_decidable`) and
     internalized Hoare-logic derivation (`hoare_while_proof`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs Chandra–Kozen–Stockmeyer bounded
     alternation and space-time simulations (`pspace_subset_npspace`, `aptime_compl`,
     `sigma_in_dspace`) with Fischer–Ladner exponential small-model finitization
     (`fl79_finite_model_property`, `flClosure_card_le`) and Hintikka-type elimination
     decidability (`fl79_pdl_decidable`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Contrasts local downward self-testing
     certification for `TQBF` (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with
     local-to-global failure of semantic compactness in `PDL` (`fl79_pdl_not_compact`) alongside
     finite filtration certification (`fl79_filtration_lemma`, `kp81_truth_lemma`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the entire Fischer–Ladner (1979) and
     Kozen–Parikh (1981) PDL theory with the repository's unconditional constructive complexity
     separations (`unconditional_constructive_separations_choice_free`) and consistency-conditional
     four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Existing Mechanizations:** Dynamic logic was introduced by Vaughan Pratt
  (1976); Segerberg (1977) proposed the complete Hilbert axiomatization; Fischer & Ladner
  (1979, `doi:10.1016/0022-0000(79)90046-1`) defined propositional dynamic logic, the
  Fischer–Ladner closure, the `≤ 2^{O(|φ|)}` finite model property, decidability, and the
  Hoare-logic embedding; Kozen & Parikh (1981, `doi:10.1016/0304-3975(81)90019-0`) proved
  elementary completeness via maximally consistent subsets of `FL(φ)`; Harel, Kozen, and
  Tiuryn (2000 *Dynamic Logic*) gave the standard textbook synthesis. Notable prior ITP
  mechanizations include Christian Doczkal & Gert Smolka's Coq formalization of PDL
  completeness and decidability, Malvin Gattinger's Lean 4 `pdl` development, and the modal
  Kripke semantics infrastructure in `FormalizedFormalLogic/Foundation`.
- **Scope Notes:**
  - Decidability is established both semantically via the `≤ 2^{|FL(φ)|}` finite model property
    (`fl79_finite_model_property`) and algorithmically via the kernel-computable Hintikka-type
    elimination deciders `decidePDLSat` / `decidePDLValid` (`fl79_pdl_decidable`), which
    certify all Segerberg axioms and the `while`-loop Hoare schema directly by `decide`.
  - Formalizing the exact deterministic `EXPTIME` upper bound of Pratt's optimal tableau
    algorithm and Fischer–Ladner's alternating-Turing-machine `EXPTIME`-hardness lower bound
    on PDL satisfiability are distinct asymptotic complexity theorems outside the present
    four-module scope.
  - All results in the core and Atlas bridges are unconditional structural theorems without
    wrapper predicates; only Bridge 5b carries `[Entailment.Consistent Peano]` inherited from
    `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## References

- V. R. Pratt, *Semantical considerations on Floyd–Hoare logic*, FOCS 1976, pp. 109–121, 1976.
- K. Segerberg, *A completeness theorem in the modal logic of programs*, Notices of the AMS
  24(6):A-552, 1977.
- M. J. Fischer and R. E. Ladner, *Propositional dynamic logic of regular programs*, JCSS
  18(2):194–211, 1979, `doi:10.1016/0022-0000(79)90046-1`.
- D. Kozen and R. Parikh, *An elementary proof of the completeness of PDL*, TCS
  14(1):113–118, 1981, `doi:10.1016/0304-3975(81)90019-0`.
- D. Harel, D. Kozen, and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000.
-/

namespace PNP.DynamicLogicFischerLadner79Atlas

open PNP.FL79PDLSyntaxKripkeCore
open PNP.FL79FiltrationFiniteModelCore
open PNP.FL79SegerbergCompleteAndHoareTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Structural Automaton-to-PDL Regular Program Bridge -/

/-- Encodes a binary symbol (`false ↦ 0`, `true ↦ 1`) as an atomic PDL program. -/
def bitProg (b : Bool) : PDLProg :=
  .prog (if b then 1 else 0)

/-- Compiles a finite bitstring `w : List Bool` into a sequential PDL regular program
`b₀; (b₁; ...; skip)`. -/
def wordProg : List Bool → PDLProg
  | [] => PDLProg.skip
  | b :: bs => .seq (bitProg b) (wordProg bs)

/-- Compiles a finite list of bitstrings `words : List (List Bool)` into a nondeterministic
choice PDL regular program `wordProg w₀ ∪ (wordProg w₁ ∪ ... ∪ fail)`. -/
def wordsProg : List (List Bool) → PDLProg
  | [] => PDLProg.fail
  | w :: ws => .choice (wordProg w) (wordsProg ws)

/-- Universal binary word-tree Kripke model on `List Bool`: atomic program `bitProg b`
appends `b` to the current trace (`u —b→ u ++ [b]`). -/
def wordTreeModel : PDLModel (List Bool) where
  val _ _ := False
  rel a u v := (a = 0 ∧ v = u ++ [false]) ∨ (a = 1 ∧ v = u ++ [true])

/-- In `wordTreeModel`, executing `wordProg w` from trace `u` reaches `v` iff `v = u ++ w`. -/
theorem pdlRel_wordProg_iff (w u v : List Bool) :
    pdlRel wordTreeModel (wordProg w) u v ↔ v = u ++ w := by
  induction w generalizing u with
  | nil =>
    simp only [wordProg, pdlRel_skip, List.append_nil]
    exact eq_comm
  | cons b bs ih =>
    rw [wordProg, pdlRel_seq]
    constructor
    · rintro ⟨x, hux, hxv⟩
      rw [bitProg, pdlRel_prog] at hux
      have hxv' := (ih x).mp hxv
      cases b <;> simp [wordTreeModel] at hux <;> subst hux <;> simp [hxv']
    · intro hv
      refine ⟨u ++ [b], ?_, (ih (u ++ [b])).mpr (by simpa [List.append_assoc] using hv)⟩
      rw [bitProg, pdlRel_prog]
      cases b <;> simp [wordTreeModel]

/-- **Regular-Program / Finite-Automaton Correspondence (`pdlRel_wordsProg_iff_accepts`):**
Starting at the empty trace `[]` in `wordTreeModel`, the PDL regular program `wordsProg words`
reaches `input` if and only if the compiled DFA `PNP.FiniteAutomata.compile words` accepts
`input` (equivalently `PNP.FiniteAutomata.decideWord words input = true`). -/
theorem pdlRel_wordsProg_iff_accepts (words : List (List Bool)) (input : List Bool) :
    pdlRel wordTreeModel (wordsProg words) [] input ↔
      input ∈ (PNP.FiniteAutomata.compile words).accepts := by
  rw [PNP.FiniteAutomata.compile_accepts]
  induction words with
  | nil => simp [wordsProg]
  | cons w ws ih =>
    rw [wordsProg, pdlRel_choice, pdlRel_wordProg_iff, List.nil_append, ih, List.mem_cons]

/-! ## Five Live Cross-Module Atlas Bridges -/

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Connects PDL regular-program execution (`wordsProg`, `pdlRel_wordsProg_iff_accepts`) directly to
`PNP.FiniteAutomata` (`compile_accepts`, `decideWord_iff`, `list_language_regular`,
`diagonal_language_regular`), alongside bisimulation lifting for all regular programs
(`pdl_bisimulation_prog`). -/
theorem fl79_bridge_finite_automata_regular_programs :
    (∀ (words : List (List Bool)) (input : List Bool),
      (pdlRel wordTreeModel (wordsProg words) [] input ↔
        input ∈ (PNP.FiniteAutomata.compile words).accepts) ∧
      (PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words)) ∧
    (∀ (words : List (List Bool)),
      Language.IsRegular ({ input | input ∈ words } : Language Bool)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
        Language Bool)) ∧
    (∀ {W₁ W₂ : Type} {M₁ : PDLModel W₁} {M₂ : PDLModel W₂} {Z : W₁ → W₂ → Prop},
      PDLBisimulation M₁ M₂ Z → ∀ {w₁ w₂}, Z w₁ w₂ → ∀ φ,
        pdlSat M₁ w₁ φ ↔ pdlSat M₂ w₂ φ) := by
  refine ⟨fun words input => ⟨pdlRel_wordsProg_iff_accepts words input,
                              PNP.FiniteAutomata.decideWord_iff words input⟩,
          fun words => PNP.FiniteAutomata.list_language_regular words,
          PNP.FiniteAutomata.diagonal_language_regular,
          fun {_ _ _ _ _} hZ {_ _} hw φ => pdl_bisimulation_invariance hZ hw φ⟩

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Pairs primitive-recursive proof checking in Peano arithmetic (`primrecRel_proof_peano`,
`primrecPred_badCode`) with Segerberg's sound, complete, and decidable proof system for `PDL`
(`kp81_segerberg_sound_and_complete`, `pdlProof_decidable`) and the purely syntactic Hoare
`while`-loop invariant derivation inside `PDLProof` (`hoare_while_schema_proof`,
`hoare_while_proof`). -/
theorem fl79_bridge_peano_segerberg_hoare :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ φ : PDLForm, (PDLProof φ ↔ PDLValid φ) ∧ (decidePDLValid φ = true ↔ PDLProof φ)) ∧
    (∀ (I B : PDLForm) (α : PDLProg),
      PDLProof (hoareTriple (PDLForm.and I B) α I) →
      PDLProof (hoareTriple I (hoareWhile B α) (PDLForm.and I (PDLForm.neg B)))) := by
  refine ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
           PNP.ComputablePeanoProof.primrecPred_badCode⟩,
          fun φ => ⟨kp81_segerberg_sound_and_complete φ, pdlProof_decidable φ⟩,
          fun _ _ _ hInv => hoare_while_proof hInv⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Pairs Chandra–Kozen–Stockmeyer alternating-time and space-closure theorems
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with Fischer–Ladner's linear
closure bound (`flClosure_card_le`), exponential small-model property
(`fl79_finite_model_property`), and Hintikka-type elimination decidability
(`fl79_pdl_decidable`). -/
theorem fl79_bridge_cks_pspace_small_model :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    (∀ φ : PDLForm,
      (flClosure φ).card ≤ formSize φ ∧
      (PDLSat φ ↔ ∃ (n : ℕ) (M : PDLModel (Fin n)) (w : Fin n),
        n ≤ 2 ^ (flClosure φ).card ∧ pdlSat M w φ) ∧
      ((decidePDLSat φ = true ↔ PDLSat φ) ∧ (decidePDLValid φ = true ↔ PDLValid φ))) := by
  refine ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
           fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
           fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
          fun φ => ⟨flClosure_card_le φ, fl79_finite_model_property φ, fl79_pdl_decidable φ⟩⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Contrasts `TQBF` local downward self-testing certification (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with the failure of semantic compactness in `PDL` (`fl79_pdl_not_compact`)
alongside finite Fischer–Ladner filtration preservation (`fl79_filtration_lemma`) and the
Kozen–Parikh canonical Truth Lemma (`kp81_truth_lemma`). -/
theorem fl79_bridge_self_reducible_noncompactness :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ a p : ℕ,
      (∀ Δ : Finset PDLForm,
        (∀ ψ ∈ Δ, ψ ∈ compactnessGamma a p) → PDLSetSat (Δ : Set PDLForm)) ∧
      ¬ PDLSetSat (compactnessGamma a p)) ∧
    (∀ {W : Type} (M : PDLModel W) (φ : PDLForm) {ψ : PDLForm},
      ψ ∈ flClosure φ → ∀ w : W,
        pdlSat (FiltrationModel M (flClosure φ)) (filtrationRep M (flClosure φ) w) ψ ↔
          pdlSat M w ψ) ∧
    (∀ (φ : PDLForm) {ψ : PDLForm},
      ψ ∈ flList φ → ∀ A : KPAtom (flList φ),
        pdlSat (CanModel (flList φ)) A ψ ↔ ψ ∈ A.1) := by
  refine ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
           PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
          fl79_pdl_not_compact,
          fun {_} M φ {_} hψ w => fl79_filtration_lemma M φ hψ w,
          fun φ {_} hψ A => kp81_truth_lemma φ hψ A⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Fischer–Ladner (1979) and Kozen–Parikh (1981) Flagship Theorems, the
regular-program DFA correspondence, and the kernel-verified `decide` witnesses with the
repository's unconditional constructive complexity separations. -/
theorem dynamicLogic_fischerLadner79_grand_atlas :
    -- 1. Flagship Theorem 1: Linear FL closure, ≤ 2^{|FL|} Finite Model Property & Decidability
    (∀ φ : PDLForm,
      (flClosure φ).card ≤ formSize φ ∧
      (PDLSat φ ↔ ∃ (n : ℕ) (M : PDLModel (Fin n)) (w : Fin n),
        n ≤ 2 ^ (flClosure φ).card ∧ pdlSat M w φ) ∧
      (decidePDLSat φ = true ↔ PDLSat φ) ∧
      (decidePDLValid φ = true ↔ PDLValid φ)) ∧
    -- 2. Flagship Theorem 2: Kozen–Parikh Soundness & Completeness of Segerberg's Axioms
    (∀ φ : PDLForm, PDLProof φ ↔ PDLValid φ) ∧
    -- 3. Flagship Theorem 3: Hoare Logic Embedding & Failure of Compactness
    ((∀ (P B Q : PDLForm) (α β : PDLProg),
        PDLProof (hoareTriple (PDLForm.and P B) α Q) →
        PDLProof (hoareTriple (PDLForm.and P (PDLForm.neg B)) β Q) →
        PDLProof (hoareTriple P (hoareIf B α β) Q)) ∧
     (∀ (I B : PDLForm) (α : PDLProg),
        PDLProof (hoareTriple (PDLForm.and I B) α I) →
        PDLProof (hoareTriple I (hoareWhile B α) (PDLForm.and I (PDLForm.neg B)))) ∧
     (∀ a p : ℕ,
        (∀ Δ : Finset PDLForm,
          (∀ ψ ∈ Δ, ψ ∈ compactnessGamma a p) → PDLSetSat (Δ : Set PDLForm)) ∧
        ¬ PDLSetSat (compactnessGamma a p))) ∧
    -- 4. Kernel-verified `decide` certificates & explicit 2-state finite countermodels
    ((decidePDLValid exSegerbergInd = true ∧ decidePDLValid exHoareWhileRule = true) ∧
     (¬ PDLValid exNonValidStarToOther ∧ ¬ PDLValid exNonValidDiaStarToNow)) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separation core
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
         (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) := by
  refine ⟨fun φ => ⟨flClosure_card_le φ, fl79_finite_model_property φ,
                    decidePDLSat_iff φ, decidePDLValid_iff φ⟩,
          kp81_segerberg_sound_and_complete,
          ⟨fun _ _ _ _ _ h1 h2 => hoare_if_proof h1 h2,
           fun _ _ _ hInv => hoare_while_proof hInv,
           fl79_pdl_not_compact⟩,
          ⟨⟨fl79_witness_decidePDLValid_segerberg_and_hoare.2.2.2.2.2.1,
            fl79_witness_decidePDLValid_segerberg_and_hoare.2.2.2.2.2.2⟩,
           fl79_explicit_finite_countermodels⟩,
          ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
           PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
           fun c k =>
             (PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Kozen–Parikh completeness and Fischer–Ladner compactness failure with the
consistency-conditional four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem dynamicLogic_fischerLadner79_with_barriers [Entailment.Consistent Peano] :
    ((∀ φ : PDLForm, PDLProof φ ↔ PDLValid φ) ∧
     ¬ PDLSetSat (compactnessGamma 0 0)) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨kp81_segerberg_sound_and_complete, (fl79_pdl_not_compact 0 0).2⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.DynamicLogicFischerLadner79Atlas
