/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Chom59PhraseStructureCore
import PNP.Chom59Type0TuringEquivCore
import PNP.Chom59StrictHierarchyTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Chomsky (1959) Formal-Language Hierarchy — Cross-Module Atlas

This atlas module packages the complete formalization of Noam Chomsky's four-tier grammar
hierarchy (*On certain formal properties of grammars*, Information and Control **2**(2):137–167,
June 1959, `doi:10.1016/s0019-9958(59)90362-6`) together with five verified bridges to live
automata, proof-checking, alternating-complexity, PSPACE, and barrier-synthesis modules in `PNP`.

## Scope, Conventions, and Prior-Art Disclosure

- **Unified Formalism:** All four grammar tiers (`IsType3`, `IsType2`, `IsType1`, `IsType0`) are
  defined as syntactic predicates over a single phrase-structure grammar type `PSGrammar N α`
  (`PNP.Chom59PhraseStructureCore`), eliminating representation mismatches across tiers.
- **Empty-Word Convention:** Following standard textbook presentations of Chomsky (1959), `IsType1`
  permits the single contracting rule `S → ε` provided the start nonterminal `S` never occurs on
  the right-hand side of any production. Combined with constructive `ε`-elimination for Type-2
  grammars (`elimEpsCFG`), this yields the complete inclusion chain
  `Type3 ⊆ Type2 ⊆ Type1 ⊆ DEC ⊆ Type0` across **all** languages, including languages containing
  the empty word `ε`.
- **Prior-Art Credits:** This formalization builds upon and relates to substantial existing
  mechanized formal-language and computability libraries:
  - **Mathlib** (`Mathlib.Computability.DFA`, `Mathlib.Computability.ContextFreeGrammar`,
    `Mathlib.Computability.Partrec`, `Mathlib.Computability.Halting`, and the
    `PartrecToTM2` → `TM2to1` → `TM1to0` Turing-machine pipeline in
    `Mathlib.Computability.TuringMachine.ToPartrec`), which supplies the DFA acceptance theory,
    halting-problem predicates, and `Partrec`-to-`TM0` compilation used here;
  - **`cslib-frontier`** (`ContextFreeGrammar.lean`), a Lean 4 formalization of context-free
    grammars and derivations;
  - **`nielstron/langlib`**, a prior Lean 4 formal-language mechanization including the
    context-sensitive / linear-bounded-automaton equivalence (`CS_eq_LBA`);
  - **Isabelle AFP** (`Context_Free_Grammar`), a comprehensive mechanized library of context-free
    grammars and normal forms.

## Five Live Cross-Module Bridges

1. **`PNP.FiniteAutomata`:** Compiles finite word-list DFAs (`compile`) and finite-automaton
   diagonal languages (`diagonal_language_regular`) directly into Type-3 right-linear grammars via
   `dfaToType3` and `chom59_type3_iff_regular`.
2. **`PNP.ComputablePeanoProof`:** Places primitive-recursive Peano proof checking
   (`checkProofPeanoNat_primrec`, `primrecPred_proof_peano`) inside the decidable (`DEC ⊆ Type0`)
   tier alongside `Type1 ⊆ DEC`, contrasted with undecidable Type-0 membership (`DEC ⊊ Type0 = RE`).
3. **`PNP.CKSAPTimeEqPSPACETheorem`:** Connects the strict formal-language separations
   `Type3 ⊊ Type2 ⊊ Type1` with alternating-time / polynomial-space simulations
   (`aptime_pspace_simulations`, `qbf_in_dspace`, `sigma_in_dspace`).
4. **`PNP.SelfReduciblePSPACE`:** Proves that the encoded QBF language (`qbfWord`) is decidable
   and hence Type-0 (`IsTMRecognizable`), contrasting decidable PSPACE membership and the absence
   of uniform QBF collapsing solvers (`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`)
   with undecidable Type-0 membership (`haltingLang`).
5. **`PNP.GrandBarrierSynthesis`:** Unifies the full five-tier strict formal-language hierarchy
   `REG ⊊ CFL ⊊ CSL ⊊ DEC ⊊ RE ⊊ All` and concrete four-tier witnesses with the choice-free
   constructive separations and seven-way `¬InP satWord` equivalence of `GrandBarrierSynthesis`.
-/

namespace PNP.ChomskyHierarchy1959Atlas

open PNP.Chom59PhraseStructureCore
open PNP.Chom59Type0TuringEquivCore
open PNP.Chom59StrictHierarchyTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` ↔ Type-3 Right-Linear Grammars -/

/-- Every finite list of words `words : List (List α)` over a finite decidable alphabet compiles
via `PNP.FiniteAutomata.compile` and `dfaToType3` to an explicit Type-3 grammar generating
`{ w | w ∈ words }`. -/
theorem chom59_finite_word_list_is_type3 {α : Type} [Fintype α] [DecidableEq α]
    (words : List (List α)) :
    IsType3Lang ({ w : List α | w ∈ words } : Language α) :=
  (chom59_type3_iff_regular ({ w : List α | w ∈ words } : Language α)).2
    (PNP.FiniteAutomata.list_language_regular words)

/-- Direct constructive compilation from `PNP.FiniteAutomata.compile words` to a Type-3
phrase-structure grammar with exact language equality `(dfaToType3 ...).lang = { w | w ∈ words }`. -/
theorem chom59_compile_dfa_to_type3 {α : Type} [Fintype α] [DecidableEq α]
    (words : List (List α)) :
    let M := PNP.FiniteAutomata.compile words
    IsType3 (dfaToType3 M) ∧ (dfaToType3 M).lang = { w : List α | w ∈ words } := by
  intro M
  refine ⟨dfaToType3_isType3 M, ?_⟩
  rw [dfaToType3_lang M]
  ext w
  exact PNP.FiniteAutomata.compile_accepts words w

/-- Every finite-automaton diagonal language from `PNP.FiniteAutomata` is a Chomsky Type-3
language. -/
theorem chom59_diagonal_language_is_type3 (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    IsType3Lang ({ input : List Bool | PNP.FiniteDiagonal.language run p input = true } :
      Language Bool) :=
  (chom59_type3_iff_regular _).2 (PNP.FiniteAutomata.diagonal_language_regular run p)

/-! ## Bridge 2: `PNP.ComputablePeanoProof` ↔ `Type1 ⊆ DEC ⊊ Type0 = RE` -/

/-- Unary-encoded Peano proof-pair language over `Bool`: `w` belongs to `peanoProofLang` iff the
Cantor-unpaired `(d, φ) = Nat.unpair w.length` passes the primitive-recursive Peano proof checker
`checkProofPeanoNat d φ`. -/
def peanoProofLang : Language Bool :=
  { w | PNP.ComputablePeanoProof.checkProofPeanoNat w.length.unpair.1 w.length.unpair.2 = true }

/-- `peanoProofLang` is decidable (`ComputablePred`) and therefore a Type-0 (Turing-recognizable)
language. -/
theorem chom59_peano_proof_lang_decidable_and_type0 :
    ComputablePred (fun w : List Bool => w ∈ peanoProofLang) ∧ IsType0Lang peanoProofLang := by
  have hpr : Primrec (fun w : List Bool =>
      PNP.ComputablePeanoProof.checkProofPeanoNat w.length.unpair.1 w.length.unpair.2) :=
    PNP.ComputablePeanoProof.checkProofPeanoNat_primrec.comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.list_length))
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.list_length))
  have hcomp : ComputablePred (fun w : List Bool => w ∈ peanoProofLang) :=
    ⟨fun w => Bool.decEq (PNP.ComputablePeanoProof.checkProofPeanoNat
      w.length.unpair.1 w.length.unpair.2) true, hpr.to_comp.of_eq fun w => by
      change _ = decide (PNP.ComputablePeanoProof.checkProofPeanoNat
        w.length.unpair.1 w.length.unpair.2 = true)
      cases PNP.ComputablePeanoProof.checkProofPeanoNat
        w.length.unpair.1 w.length.unpair.2 <;> simp⟩
  exact ⟨hcomp, (chom59_type0_iff_re peanoProofLang).2 hcomp.to_re⟩

/-- Combined bridge between `PNP.ComputablePeanoProof` and the Chomsky computability boundary:
Peano proof checking is primitive recursive (`primrecPred_proof_peano`) and `peanoProofLang` sits
in `DEC ⊆ Type0`, while `haltingLang` witnesses the strict separation `DEC ⊊ Type0 = RE`. -/
theorem chom59_peano_proof_vs_type0_undecidability :
    PrimrecPred (fun p : Nat × Nat => FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
      FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    (ComputablePred (fun w : List Bool => w ∈ peanoProofLang) ∧ IsType0Lang peanoProofLang) ∧
    (∀ L : Language Bool, IsType1Lang L → ComputablePred (fun w => w ∈ L)) ∧
    (IsType0Lang haltingLang ∧ ¬ ComputablePred (fun w => w ∈ haltingLang)) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
   chom59_peano_proof_lang_decidable_and_type0,
   fun _ => chom59_type1_is_computablePred,
   ⟨haltingLang_isType0, haltingLang_not_computable⟩⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` ↔ `Type3 ⊊ Type2 ⊊ Type1` & Space Bounds -/

/-- Bridge uniting the strict lower Chomsky hierarchy (`Type3 ⊊ Type2 ⊊ Type1 ⊆ DEC`) with
the CKS alternating-time / polynomial-space simulations (`APTIME` ↔ `PSPACE`, `PSPACE ⊆ NPSPACE`,
`qbf_in_dspace`, and `sigma_in_dspace`). -/
theorem chom59_hierarchy_meets_cks_aptime_pspace :
    ((IsType2Lang anbnBool ∧ ¬ IsType3Lang anbnBool) ∧
     (IsType1Lang anbncnBool ∧ ¬ IsType2Lang anbncnBool) ∧
     (∀ L : Language Bool, IsType1Lang L → ComputablePred (fun w => w ∈ L))) ∧
    (∀ L : List Bool → Bool, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L : List Bool → Bool, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩
        qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) :=
  ⟨⟨⟨anbnOf_isType2 false true, anbnOf_not_type3 (by decide)⟩,
    ⟨anbncnBool_isType1, anbncnBool_not_type2⟩,
    fun _ => chom59_type1_is_computablePred⟩,
   fun _ => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace,
   fun _ => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` ↔ Decidable QBF vs. Undecidable Type-0 Membership -/

/-- The encoded QBF language `{ xs : List Bool | qbfWord xs = true }` from
`PNP.SelfReduciblePSPACE`. -/
def qbfLang : Language Bool :=
  { xs | PNP.SelfReduciblePSPACE.qbfWord xs = true }

/-- `qbfLang` is decidable (`ComputablePred`, via `qbfWord_primrec`), hence Type-0 and
Turing-recognizable (`IsTMRecognizable`). -/
theorem chom59_qbf_lang_decidable_and_type0 :
    ComputablePred (fun xs : List Bool => xs ∈ qbfLang) ∧
    IsType0Lang qbfLang ∧ IsTMRecognizable qbfLang := by
  have hcomp : ComputablePred (fun xs : List Bool => xs ∈ qbfLang) :=
    ⟨fun xs => Bool.decEq (PNP.SelfReduciblePSPACE.qbfWord xs) true,
      PNP.SelfReduciblePSPACE.qbfWord_primrec.to_comp.of_eq fun xs => by
      change PNP.SelfReduciblePSPACE.qbfWord xs =
        decide (PNP.SelfReduciblePSPACE.qbfWord xs = true)
      cases PNP.SelfReduciblePSPACE.qbfWord xs <;> simp⟩
  have h0 : IsType0Lang qbfLang := (chom59_type0_iff_re qbfLang).2 hcomp.to_re
  exact ⟨hcomp, h0, (chom59_type0_iff_tm qbfLang).1 h0⟩

/-- Contrast bridge between `PNP.SelfReduciblePSPACE` and Chomsky's Type-0 tier:
1. QBF membership (`qbfLang`) is primitive-recursively decidable (`DEC ⊆ Type0 = TM`),
2. No uniform polynomial-time solver collapses all QBF-collapsing oracles
   (`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`),
3. General Type-0 membership is undecidable (`haltingLang_isType0`, `haltingLang_not_computable`),
   and non-RE languages lie strictly outside Type-0 (`nonRELang_not_type0`). -/
theorem chom59_pspace_qbf_vs_type0_undecidability :
    (ComputablePred (fun xs : List Bool => xs ∈ qbfLang) ∧
      IsType0Lang qbfLang ∧ IsTMRecognizable qbfLang) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : PNP.SATCertificate.Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : PNP.SATCertificate.Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (IsType0Lang haltingLang ∧ ¬ ComputablePred (fun w => w ∈ haltingLang)) ∧
    ¬ IsType0Lang nonRELang :=
  ⟨chom59_qbf_lang_decidable_and_type0,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   ⟨haltingLang_isType0, haltingLang_not_computable⟩,
   nonRELang_not_type0⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Chomsky (1959) Formal-Language Atlas -/

/-- **Grand Chomsky (1959) Atlas Synthesis (`chom59_grand_atlas_synthesis`):**
Unifies the complete five-tier strict Chomsky hierarchy (`Type3 ⊊ Type2 ⊊ Type1 ⊊ DEC ⊊ Type0 ⊊
All`), the Type-3 ↔ DFA equivalence, the Type-0 ↔ Turing Machine ↔ `REPred` equivalence, the
textbook alphabet witnesses (`a^n b^n` over `Fin 2`, `a^n b^n c^n` over `Fin 3`), the concrete
four-tier kernel-verified witnesses, and the live barrier synthesis theorems from
`PNP.GrandBarrierSynthesis` (`unconditional_constructive_separations_choice_free` and
`seven_way_not_inP_satWord_equivalence`). -/
theorem chom59_grand_atlas_synthesis :
    -- (1) Type-3 = Regular (DFA) across all languages over `Bool`
    (∀ L : Language Bool, IsType3Lang L ↔ L.IsRegular) ∧
    -- (2) Type-0 = Single-Tape TM = RE across all languages over `Bool`
    (∀ L : Language Bool,
      (IsType0Lang L ↔ IsTMRecognizable L) ∧
      (IsType0Lang L ↔ REPred (fun w : List Bool => w ∈ L))) ∧
    -- (3) Complete strict 5-tier hierarchy `Type3 ⊊ Type2 ⊊ Type1 ⊊ DEC ⊊ Type0 ⊊ All`
    ((∀ L : Language Bool, IsType3Lang L → IsType2Lang L) ∧
     (∀ L : Language Bool, IsType2Lang L → IsType1Lang L) ∧
     (∀ L : Language Bool, IsType1Lang L → ComputablePred (fun w => w ∈ L)) ∧
     (∀ L : Language Bool, ComputablePred (fun w => w ∈ L) → IsType0Lang L) ∧
     (∃ L : Language Bool, IsType2Lang L ∧ ¬ IsType3Lang L) ∧
     (∃ L : Language Bool, IsType1Lang L ∧ ¬ IsType2Lang L) ∧
     (∃ L : Language Bool, ComputablePred (fun w => w ∈ L) ∧ ¬ IsType1Lang L) ∧
     (∃ L : Language Bool, IsType0Lang L ∧ ¬ ComputablePred (fun w => w ∈ L)) ∧
     (∃ L : Language Bool, ¬ IsType0Lang L)) ∧
    -- (4) Textbook alphabet separations (`Fin 2` and `Fin 3`)
    ((IsType2Lang anbnLang ∧ ¬ IsType3Lang anbnLang) ∧
     (IsType1Lang anbncnLang ∧ ¬ IsType2Lang anbncnLang)) ∧
    -- (5) Concrete kernel-verified witnesses at all four grammar tiers
    ((IsType3 abStarType3Grammar ∧ [false, false, true] ∈ abStarType3Grammar.lang) ∧
     (IsType2 (anbnGrammarOf (0 : Fin 2) 1) ∧
       [(0 : Fin 2), 0, 1, 1] ∈ (anbnGrammarOf (0 : Fin 2) 1).lang ∧
       [(0 : Fin 2), 1, 0] ∉ (anbnGrammarOf (0 : Fin 2) 1).lang) ∧
     (IsType1 anbncnGrammar ∧
       [(0 : Fin 3), 0, 1, 1, 2, 2] ∈ anbncnGrammar.lang ∧
       [(0 : Fin 3), 1] ∉ anbncnGrammar.lang) ∧
     (IsType0 (tmToType0 startsWithTrueTM) ∧
       [true, false] ∈ (tmToType0 startsWithTrueTM).lang ∧
       [false, true] ∉ (tmToType0 startsWithTrueTM).lang)) ∧
    -- (6) Live `GrandBarrierSynthesis` choice-free Shannon non-uniform separation
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (7) Live `GrandBarrierSynthesis` seven-way `¬InP satWord` equivalence (head link)
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) :=
  ⟨chom59_type3_iff_regular,
   chom59_type0_eq_re,
   chom59_strict_five_tier_hierarchy,
   chom59_textbook_alphabet_separations,
   chom59_concrete_witnesses,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

end PNP.ChomskyHierarchy1959Atlas
