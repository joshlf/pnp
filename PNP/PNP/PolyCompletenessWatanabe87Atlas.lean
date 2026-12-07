/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Watanabe87PolyReducibilityCore
import PNP.Watanabe87ECompletenessSeparationCore
import PNP.Watanabe87RedHierarchyAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Polynomial-Time Completeness Separations in `E`: Repository Atlas

This module integrates the mechanized polynomial-time completeness hierarchy for concrete
exponential time `E` (developed in `PNP.Watanabe87PolyReducibilityCore`,
`PNP.Watanabe87ECompletenessSeparationCore`, and `PNP.Watanabe87RedHierarchyAndSharpnessTheorem`,
following Watanabe 1987, Ladner–Lynch–Selman 1975, Berman 1976, and Homer–Kurtz–Royer 1993) with
five public modules of the repository:

1. **Finite-automata regular languages (`PNP.FiniteAutomata`):** every finite-list regular language
   `decideWord words` compiles constructively into an explicit polynomial-time `OWProg` witness
   (`finiteAutomata_decideWord_polyFn`), belongs to `InP` and `InE`, many-one reduces to every
   non-trivial language, and is strictly below every `≤_T^p`-complete degree for `InE`
   (`finiteAutomata_decideWord_not_E_complete`).
2. **Effective Peano proof checking (`PNP.ComputablePeanoProof`):** pairs the primitive-recursive
   Peano proof predicate (`primrecRel_proof_peano`, `checkProofPeanoNat_iff`) with the concrete
   `OWProg` Gödel enumeration (`decodeProg_encodeProg`), universal `E`-completeness
   (`universalELang_m_complete`), and the unconditional completeness lattice in `E`.
3. **Alternation and space-time simulations (`PNP.CKSAPTimeEqPSPACETheorem`):** compiles the finite
   2-query adaptive binary-search functional `adaptiveSearch4` into a depth-1 alternating machine
   (`adaptiveSearch4ATM`, verified for both `.eval` and path-replay `dfsEval`), contrasting its
   impossibility under 2-query non-adaptive truth tables (`adaptiveSearch4_not_2tt`) with
   `watanabe87_tt_strict_sub_T_inE` and the Chandra–Kozen–Stockmeyer simulation equivalences
   (`aptime_pspace_simulations`, `alogspace_p_simulations`, `apspace_exptime_simulations`).
4. **Self-reducibility and quantifier polarity (`PNP.SelfReduciblePSPACE`):** pairs 3-call local
   `QBF` self-reducibility (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`) and
   uniform `QBF`-collapsing oracle non-existence (`no_uniform_qbf_collapsing_solver`) with
   conjunctive-vs.-disjunctive completeness incomparability (`watanabe87_ctt_dtt_incomparable_inE`)
   and adaptive-vs.-non-adaptive completeness separation (`watanabe87_tt_strict_sub_T_inE`).
5. **Grand barrier synthesis (`PNP.GrandBarrierSynthesis`):** assembles the capstone theorem
   `watanabe87_poly_completeness_grand_atlas`, uniting the complete unconditional `E`-completeness
   lattice and `P = NP` collapse contrast with the seven-way `SAT` equivalence and four-barrier
   synthesis.

## Scope

All completeness separations in `E` proved here are unconditional for the concrete word-machine
model `OWProg` (`InP`, `InNP`, `InE`, and explicit polynomial-time reducibilities `RedM` through
`RedT`). Whether the corresponding completeness degrees separate inside `NP` remains open and is
shown to imply `P ≠ NP` (`np_completeness_separation_implies_p_ne_np`).
-/

namespace PNP.PolyCompletenessWatanabe87Atlas

open PNP.Watanabe87PolyReducibilityCore
open PNP.Watanabe87ECompletenessSeparationCore
open PNP.Watanabe87RedHierarchyAndSharpnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Constructive compilation of any finite-list DFA language `PNP.FiniteAutomata.decideWord words`
into an explicit polynomial-time `OWProg` witness (`PolyFn`). -/
theorem finiteAutomata_decideWord_polyFn (words : List Word) :
    PolyFn (fun x : Word => [PNP.FiniteAutomata.decideWord words x]) := by
  induction words with
  | nil =>
      exact polyFn_of_eq (polyFn_const [false]) fun x => by
        simp [PNP.FiniteAutomata.decideWord, PNP.FiniteAutomata.acceptState]
  | cons w ws ih =>
      have heqW : PolyFn (fun x : Word => [x == w]) :=
        polyFn_eqWord polyFn_id (polyFn_const w)
      exact polyFn_of_eq (polyFn_ite heqW (polyFn_const [true]) ih) fun x => by
        have hith : isTrueHead [x == w] = (x == w) := by cases (x == w) <;> rfl
        rw [hith]
        have hiff := PNP.FiniteAutomata.decideWord_iff (w :: ws) x
        have hiff_ws := PNP.FiniteAutomata.decideWord_iff ws x
        by_cases hxw : x = w
        · subst hxw
          have hd : PNP.FiniteAutomata.decideWord (x :: ws) x = true :=
            hiff.mpr List.mem_cons_self
          simp [hd]
        · have hbeq : (x == w) = false := beq_false_of_ne hxw
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          congr 1
          cases h1 : PNP.FiniteAutomata.decideWord ws x with
          | true =>
              have hmem : x ∈ ws := hiff_ws.mp h1
              exact (hiff.mpr (List.mem_cons_of_mem w hmem)).symm
          | false =>
              cases h2 : PNP.FiniteAutomata.decideWord (w :: ws) x with
              | false => rfl
              | true =>
                  rcases List.mem_cons.mp (hiff.mp h2) with rfl | hmem
                  · exact absurd rfl hxw
                  · exact absurd (hiff_ws.mpr hmem) (by simp [h1])

/-- Every finite-list DFA language `PNP.FiniteAutomata.decideWord words` lies in concrete `InP`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) :=
  finiteAutomata_decideWord_polyFn words

/-- Every finite-list DFA language `PNP.FiniteAutomata.decideWord words` lies in concrete `InE`. -/
theorem finiteAutomata_decideWord_inE (words : List Word) :
    InE (PNP.FiniteAutomata.decideWord words) :=
  inP_imp_inE (finiteAutomata_decideWord_inP words)

/-- Every finite-list DFA language many-one reduces (`≤_m^p`) to any non-trivial language `A`. -/
theorem finiteAutomata_decideWord_redM_of_nontrivial (words : List Word) {A : Lang}
    {w₁ w₀ : Word} (h1 : A w₁ = true) (h0 : A w₀ = false) :
    RedM (PNP.FiniteAutomata.decideWord words) A :=
  inP_redM_of_nontrivial (finiteAutomata_decideWord_inP words) h1 h0

/-- No finite-list DFA language `PNP.FiniteAutomata.decideWord words` is `≤_T^p`-complete for
concrete `InE` (since `InP` is closed under `RedT` while `diagP ∈ InE \ InP`). -/
theorem finiteAutomata_decideWord_not_E_complete (words : List Word) :
    ¬ IsComplete InE RedT (PNP.FiniteAutomata.decideWord words) := by
  intro hcomp
  have hred : RedT diagP (PNP.FiniteAutomata.decideWord words) := hcomp.2 diagP diagP_inE
  exact diagP_not_inP (inP_closed_under_redT hred (finiteAutomata_decideWord_inP words))

/-- **Finite-Automata Completeness Bridge**: Every finite-list DFA language compiled by
`PNP.FiniteAutomata.compile` is regular, belongs to `InP ∩ InE`, many-one reduces to every
non-trivial `E`-complete set, and sits strictly below every `≤_T^p`-complete degree for `InE`. -/
theorem finiteAutomata_compile_vs_watanabe_completeness (words : List Word) :
    (∀ input : Word,
      input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) ∧
    (∀ input : Word,
      PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    Language.IsRegular {input : Word | input ∈ words} ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    InE (PNP.FiniteAutomata.decideWord words) ∧
    RedM (PNP.FiniteAutomata.decideWord words) universalELang ∧
    ¬ IsComplete InE RedT (PNP.FiniteAutomata.decideWord words) := by
  have hThard : IsHard InE RedT universalELang := fun B hB =>
    redTT_imp_redT (redBTT_imp_redTT (redKTT_imp_redBTT (red1TT_imp_redKTT (Nat.le_refl 1)
      (redM_imp_red1TT (universalELang_m_complete.2 B hB)))))
  obtain ⟨w₁, w₀, h1, h0⟩ := inE_hard_nontrivial hThard
  exact ⟨PNP.FiniteAutomata.compile_accepts words,
    PNP.FiniteAutomata.decideWord_iff words,
    PNP.FiniteAutomata.list_language_regular words,
    finiteAutomata_decideWord_inP words,
    finiteAutomata_decideWord_inE words,
    finiteAutomata_decideWord_redM_of_nontrivial words h1 h0,
    finiteAutomata_decideWord_not_E_complete words⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- **Effective Enumeration & Peano Proof-Checking Bridge**: Pairs the primitive-recursive Peano
proof checker (`PNP.ComputablePeanoProof`) with the effective `OWProg` Gödel enumeration
(`decodeProg_encodeProg`), universal `E`-completeness (`universalELang_m_complete`), and the
unconditional completeness lattice in `E` (`watanabe87_complete_E_lattice`). -/
theorem peano_proof_check_and_watanabe_effective_enumeration :
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
        Proof (V := Nat) Peano d φ) ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    (∀ p : OWProg, decodeProg (encodeProg p) = p) ∧
    IsComplete InE RedM universalELang ∧
    (∀ k : Nat, 1 ≤ k → ∃ A : Lang,
      IsComplete InE (RedKDTT (k + 1)) A ∧
      IsComplete InE (RedKTT (k + 1)) A ∧
      ¬ IsComplete InE (RedKTT k) A) ∧
    (∃ A : Lang, IsComplete InE RedT A ∧ ¬ IsComplete InE RedTT A) :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_badCode,
   decodeProg_encodeProg,
   universalELang_m_complete,
   watanabe87_kTT_strict_hierarchy,
   watanabe87_tt_strict_sub_T_inE⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- Concrete depth-1 alternating machine evaluating the 2-query adaptive binary-search functional
`adaptiveSearch4 O` over `Fin 4`: from the root `none`, it branches to `some (O 0)` and evaluates
the adaptive target `O 2` (when `O 0 = true`) or `O 3` (when `O 0 = false`). -/
def adaptiveSearch4ATM (O : Fin 4 → Bool) :
    PNP.CKSAlternatingTMCore.ATM (Option Bool) where
  mode
    | none => .exist
    | some b => if (if b then O 2 else O 3) then .acc else .rej
  next
    | none => [some (O 0)]
    | some _ => []

/-- `adaptiveSearch4ATM O` evaluates to `adaptiveSearch4 O` at alternation depth `1`. -/
theorem adaptiveSearch4ATM_eval (O : Fin 4 → Bool) :
    (adaptiveSearch4ATM O).eval 1 none = adaptiveSearch4 O := by
  change [(adaptiveSearch4ATM O).eval 0 (some (O 0))].any id = adaptiveSearch4 O
  simp only [List.any_cons, List.any_nil, id_eq, Bool.or_false, adaptiveSearch4]
  change decide ((adaptiveSearch4ATM O).mode (some (O 0)) = .acc) = if O 0 then O 2 else O 3
  cases h0 : O 0 <;> simp [adaptiveSearch4ATM]

/-- The Chandra–Kozen–Stockmeyer path-replay evaluator `dfsEval` decides `adaptiveSearch4ATM O`
in stack depth `1`, matching `adaptiveSearch4 O` on all 16 oracles `O : Fin 4 → Bool`. -/
theorem adaptiveSearch4ATM_dfsEval (O : Fin 4 → Bool) :
    PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (adaptiveSearch4ATM O) none 1 [] =
      adaptiveSearch4 O := by
  rw [PNP.CKSAlternatingTimeVsSpaceCore.dfsEval_eq_eval, adaptiveSearch4ATM_eval]

/-- **CKS Alternation & Adaptive-Completeness Bridge**: Unites the constructive `ATM` / `dfsEval`
evaluation of `adaptiveSearch4` and its 2-query non-adaptive impossibility (`adaptiveSearch4_not_2tt`)
with Watanabe's adaptive-vs.-non-adaptive completeness separation (`Comp_{tt}(E) ⊊ Comp_T(E)`) and
the CKS `APTIME = PSPACE`, `ALOGSPACE = P`, and `APSPACE = EXPTIME` simulation theorems. -/
theorem cks_alternation_and_watanabe_completeness_bridge :
    (∀ O : Fin 4 → Bool,
      (adaptiveSearch4ATM O).eval 1 none = adaptiveSearch4 O ∧
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (adaptiveSearch4ATM O) none 1 [] =
        adaptiveSearch4 O) ∧
    (∀ (q₁ q₂ : Fin 4) (f : Bool → Bool → Bool),
      ∃ O : Fin 4 → Bool, adaptiveSearch4 O ≠ f (O q₁) (O q₂)) ∧
    (∃ A : Lang, IsComplete InE RedT A ∧ ¬ IsComplete InE RedTT A) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩ qs.length [] =
        PNP.SelfReduciblePSPACE.evalQBF qs f) :=
  ⟨fun O => ⟨adaptiveSearch4ATM_eval O, adaptiveSearch4ATM_dfsEval O⟩,
   adaptiveSearch4_not_2tt,
   watanabe87_tt_strict_sub_T_inE,
   fun _ => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl,
   fun _ => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- **QBF Self-Reducibility & Truth-Table Duality Bridge**: Connects 3-call local `QBF`
self-reducibility (`passesQBFLocalTests_iff_correct`), strict bit-length shrinkage under
single-variable restriction (`encodeQBF_restrict_length_lt`), primitive recursiveness of `qbfWord`,
and uniform `QBF`-collapsing oracle impossibility (`no_uniform_qbf_collapsing_solver`) with
Watanabe's conjunctive-vs.-disjunctive completeness incomparability (`Comp_{ctt}(E) ⊥ Comp_{dtt}(E)`),
finite Boolean polarity witnesses (`ctt_not_dtt_bool2`, `dtt_not_ctt_bool2`), and adaptive-vs.-
non-adaptive separation (`Comp_{tt}(E) ⊊ Comp_T(E)`). -/
theorem qbf_self_reducibility_and_watanabe_adaptive_duality :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    ((∃ A : Lang, IsComplete InE (RedKDTT 2) A ∧ IsComplete InE RedDTT A ∧
        ¬ IsComplete InE RedCTT A) ∧
     (∃ A : Lang, IsComplete InE (RedKCTT 2) A ∧ IsComplete InE RedCTT A ∧
        ¬ IsComplete InE RedDTT A)) ∧
    (∀ c₀ c₁ c₂ : Bool, ∃ a b : Bool, (a && b) ≠ (c₀ || (c₁ && a) || (c₂ && b))) ∧
    (∀ c₀ c₁ c₂ : Bool, ∃ a b : Bool, (a || b) ≠ (c₀ && (!c₁ || a) && (!c₂ || b))) ∧
    (∃ A : Lang, IsComplete InE RedT A ∧ ¬ IsComplete InE RedTT A) :=
  ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.qbfWord_primrec,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   watanabe87_ctt_dtt_incomparable_inE,
   ctt_not_dtt_bool2,
   dtt_not_ctt_bool2,
   watanabe87_tt_strict_sub_T_inE⟩

/-! ## Section 5: Grand Atlas Capstone (`PNP.GrandBarrierSynthesis`) -/

/-- **Grand Atlas Capstone (`watanabe87_poly_completeness_grand_atlas`)**:
Unites the entire Watanabe (1987) / Ladner–Lynch–Selman (1975) / Homer–Kurtz–Royer (1993)
polynomial-time completeness lattice in concrete `E` with the `P = NP` collapse contrast,
finite-automata lower bounds, `QBF` self-reducibility, CKS alternation, and the repository's
seven-way `SAT` equivalence and four-barrier synthesis (`PNP.GrandBarrierSynthesis`). -/
theorem watanabe87_poly_completeness_grand_atlas [Entailment.Consistent Peano] :
    -- (1) Complete unconditional `E`-completeness lattice (`1-tt = m`, `≤_m ⊊ ≤_{1-tt}`,
    --     `k-tt ⊊ (k+1)-tt`, `btt ⊊ tt`, `ctt ⊥ dtt`, `tt ⊊ T`):
    ((∀ A : Lang, IsComplete InE Red1TT A ↔ IsComplete InE RedM A) ∧
     (∃ A : Lang, InE A ∧ (∃ w₁ w₀ : Word, A w₁ = true ∧ A w₀ = false) ∧
       Red1TT (complLang A) A ∧ ¬ RedM (complLang A) A) ∧
     (∀ k : Nat, 1 ≤ k → ∃ A : Lang,
       IsComplete InE (RedKDTT (k + 1)) A ∧ IsComplete InE (RedKTT (k + 1)) A ∧
       ¬ IsComplete InE (RedKTT k) A) ∧
     (∃ A : Lang, IsComplete InE RedDTT A ∧ IsComplete InE RedTT A ∧ ¬ IsComplete InE RedBTT A) ∧
     ((∃ A : Lang, IsComplete InE (RedKDTT 2) A ∧ IsComplete InE RedDTT A ∧
         ¬ IsComplete InE RedCTT A) ∧
      (∃ A : Lang, IsComplete InE (RedKCTT 2) A ∧ IsComplete InE RedCTT A ∧
         ¬ IsComplete InE RedDTT A)) ∧
     (∃ A : Lang, IsComplete InE RedT A ∧ ¬ IsComplete InE RedTT A)) ∧
    -- (2) `P = NP` collapse & contrapositive barrier for `NP`-completeness degrees:
    (((∀ L : Lang, InNP L → InP L) → ∀ {A : Lang}, InNP A →
        (∃ w₁ w₀ : Word, A w₁ = true ∧ A w₀ = false) →
        IsComplete InNP RedM A ∧ (IsComplete InNP RedM A ↔ IsComplete InNP RedT A)) ∧
     ((∃ A : Lang, (∃ w₁ w₀ : Word, A w₁ = true ∧ A w₀ = false) ∧
        IsComplete InNP RedT A ∧ ¬ IsComplete InNP RedM A) →
      ¬ (∀ L : Lang, InNP L → InP L))) ∧
    -- (3) Finite-automata regular languages sit strictly below every `E`-complete degree:
    (∀ words : List Word,
      InP (PNP.FiniteAutomata.decideWord words) ∧
      ¬ IsComplete InE RedT (PNP.FiniteAutomata.decideWord words)) ∧
    -- (4) Constructive Shannon non-uniform lower bound (`PNP.ConstructiveKarpLipton`):
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (5) Seven-way `SAT` non-polynomial-time equivalence (`PNP.GrandBarrierSynthesis`):
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    -- (6) Relativization + Razborov–Rudich natural proofs + Williams barrier slice:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨watanabe87_complete_E_lattice,
    ⟨fun hPeqNP _ hA hnt => p_eq_np_collapses_np_completeness_degrees hPeqNP hA hnt,
     np_completeness_separation_implies_p_ne_np⟩,
    fun words => ⟨finiteAutomata_decideWord_inP words, finiteAutomata_decideWord_not_E_complete words⟩,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    h7.1,
    ⟨h4.1.1.1, h4.2.1.1⟩⟩

end PNP.PolyCompletenessWatanabe87Atlas
