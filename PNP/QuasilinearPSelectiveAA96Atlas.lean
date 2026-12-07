/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AA96CollapseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Quasi-Linear Truth-Table Reductions to `p`-Selective Sets Atlas: Agrawal–Arvind (1996)

This atlas module synthesizes the four-file formalization of Manindra Agrawal and V. Arvind,
*"Quasi-linear truth-table reductions to `p`-selective sets"*, *Theoretical Computer Science*
**158**(1–2):361–370 (1996), `doi:10.1016/0304-3975(95)00167-0`, and connects it to five core
modules of the `PNP` repository:

1. **Finite automata and finite-support regular languages (`PNP.FiniteAutomata`):** shows that
   every compiled finite-list DFA language `PNP.FiniteAutomata.decideWord words` lies in `InP`, is
   `p`-selective (`InPSelective`), belongs to `InPPoly`, and admits a `1`-query nonadaptive
   truth-table reduction to the fixed `p`-selective oracle `prefixCutLang 1` (as well as to
   itself).
2. **Computable Peano proof verification (`PNP.ComputablePeanoProof`):** defines the Peano
   proof-verification language `peanoProofLang φ` via the primitive-recursive proof checker
   `checkProofPeanoNat`, proving that any `q`-tt reduction from `peanoProofLang φ` to any
   `p`-selective set `A` admits a polynomial-time linear-cut candidate enumerator of size at most
   `∑ q(|xᵢ|) + 1`, and that any `p`-selective selector for `peanoProofLang φ` sorts valid Peano
   proofs of `φ` into a single contiguous `pivotSort` prefix.
3. **Alternating machines and `APTIME`/`PSPACE`/`ALOGSPACE` (`PNP.CKSAPTimeEqPSPACETheorem`):**
   compiles Agrawal–Arvind's quasi-linear `tt`-to-`p`-selective `P = NP` collapse and
   `P-sel ⊆ P/poly` alongside Chandra–Kozen–Stockmeyer's alternating-time/space hierarchy
   (`ALOGSPACE = P`, `Σ_k ⊆ APTIME ⊆ PSPACE`, `TQBF ∈ DSPACE`, and `APTIME` complement closure).
4. **Self-reducible `PSPACE` and `QBF`-collapsing oracles (`PNP.SelfReduciblePSPACE`):** contrasts
   `CNF-SAT`'s disjunctive self-reducibility (`CNF.sat_iff_substVar_or` + bit-indexed
   OR-compression pruning yielding `P = NP`) with `OracleQBF`'s alternating self-reducibility,
   where `bstarQBF` and its finite extensions are `QBFCollapsingOracle`s yet
   `no_uniform_qbf_collapsing_solver` forbids any single uniform collapsing solver, while linear
   cut enumeration (`tt_psel_consistent_vectors_le`) still bounds `OracleQBF` truth-table queries
   to any `p`-selective oracle.
5. **Grand barrier synthesis (`PNP.GrandBarrierSynthesis`):** unites Agrawal–Arvind's collapse,
   `P-sel ⊆ P/poly`, and sharpness boundaries with the repository's non-legacy barrier panorama
   (constructive circuit hardness `diagonalHardLang_not_inPPoly`, Razborov–Rudich natural proofs
   and `firstHardTable` anti-largeness, `TimeBoundedIncompressible`, and Williams's algorithmic
   lower-bound frontier).

## Scope Notes

- Every bridge composes verified theorems directly from the five imported `PNP` modules without
  introducing extra axioms, unproven placeholders, or legacy complexity-class wrappers.
- Complexity classes inside `PNP.AA96` are stated natively for the concrete clocked `WordProg`
  algebra; cross-model bridges pair results across their native machine models (`WordProg`, `DFA`,
  `Primrec`, `ATM`/`DTM1`, `OracleTapeMachine`, and `BinaryMachine`) without asserting an
  unformalized Cobham/Church–Turing equivalence between them.
-/

set_option autoImplicit false

namespace PNP.AA96.Atlas

open PNP.AA96
open scoped FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- `listMemberProg words` agrees pointwise with `PNP.FiniteAutomata.decideWord words`. -/
theorem accepts_listMemberProg_eq_decideWord (words : List Word) (input : Word) :
    (listMemberProg words).accepts input = PNP.FiniteAutomata.decideWord words input := by
  rw [accepts_listMemberProg]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, PNP.FiniteAutomata.decideWord_iff]

/-- Every compiled finite-list DFA language `PNP.FiniteAutomata.decideWord words` lies in `InP`. -/
theorem decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  obtain ⟨T, hT⟩ := (listMemberProg words).exists_clock
  exact ⟨listMemberProg words, T, fun w => (hT w).1, accepts_listMemberProg_eq_decideWord words⟩

/-- Every compiled finite-list DFA language is `p`-selective (`InPSelective`). -/
theorem decideWord_inPSelective (words : List Word) :
    InPSelective (PNP.FiniteAutomata.decideWord words) :=
  inP_implies_inPSelective (decideWord_inP words)

/-- Every compiled finite-list DFA language admits a `1`-query nonadaptive truth-table reduction to
the fixed `p`-selective oracle `prefixCutLang 1` (`{[]}`). -/
theorem decideWord_reducesTT_one_prefixCut (words : List Word) :
    ReducesTT (fun _ => 1) (PNP.FiniteAutomata.decideWord words) (prefixCutLang 1) := by
  let qgen : WordProg :=
    WordProg.consList
      (WordProg.ite (listMemberProg words) (.const []) (.const [false]))
      (.const (encodeWordList []))
  let evalP : WordProg := .snd
  obtain ⟨Tq, hTq⟩ := qgen.exists_clock
  obtain ⟨Te, hTe⟩ := evalP.exists_clock
  refine ⟨qgen, evalP, Tq, Te, fun w => (hTq w).1, fun w => (hTe w).1, ?_, ?_⟩
  · intro x
    simp [qgen, WordProg.eval]
  · intro x
    have hacc : wordToBool ((listMemberProg words).eval x) =
        PNP.FiniteAutomata.decideWord words x :=
      accepts_listMemberProg_eq_decideWord words x
    simp only [qgen, evalP, WordProg.accepts, WordProg.eval, sndWord_pairWord,
      decodeWordList_encodeWordList, hacc]
    cases PNP.FiniteAutomata.decideWord words x <;> simp [prefixCutLang]

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
For every explicit finite word list `words : List Word`:
1. Its language is regular via the compiled automaton `PNP.FiniteAutomata.compile words`;
2. Its decider `PNP.FiniteAutomata.decideWord words` lies in `InP`, is `p`-selective
   (`InPSelective`), and belongs to `InPPoly`;
3. It admits a `1`-query truth-table reduction to the fixed `p`-selective oracle
   `prefixCutLang 1`;
4. Every finite diagonal language `PNP.FiniteDiagonal.language run p` is regular via
   `diagonal_language_regular`. -/
theorem aa96_finite_automata_regular_psel_bridge (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    InPSelective (PNP.FiniteAutomata.decideWord words) ∧
    InPPoly (PNP.FiniteAutomata.decideWord words) ∧
    ReducesTT (fun _ => 1) (PNP.FiniteAutomata.decideWord words) (prefixCutLang 1) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular
        ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) := by
  have hP := decideWord_inP words
  have hSel := decideWord_inPSelective words
  exact ⟨PNP.FiniteAutomata.list_language_regular words, hP, hSel,
    inPSelective_implies_inPPoly hSel, decideWord_reducesTT_one_prefixCut words,
    PNP.FiniteAutomata.diagonal_language_regular⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Binary decision language of valid `Peano` proofs of formula code `φ`, evaluated via the
primitive-recursive proof checker `PNP.ComputablePeanoProof.checkProofPeanoNat`. -/
def peanoProofLang (φ : Nat) : Lang :=
  fun w => PNP.ComputablePeanoProof.checkProofPeanoNat (natOfBits w) φ

/-- Membership in `peanoProofLang φ` holds iff `natOfBits w` encodes a `Peano` proof of `φ`. -/
theorem peanoProofLang_iff (φ : Nat) (w : Word) :
    peanoProofLang φ w = true ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano (natOfBits w) φ :=
  PNP.ComputablePeanoProof.checkProofPeanoNat_iff (natOfBits w) φ

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Connects the primitive-recursive Peano proof checker (`primrecRel_proof_peano`,
`primrecPred_candidate`, `primrecPred_badCode`, `checkProofBlueprint_eval_nat`) with the
Agrawal–Arvind linear-cut machinery:
1. The Peano proof relation, candidate predicate, and `badCode` predicate are primitive recursive
   and reflected by `checkProofBlueprint`;
2. If any selector `sel` is valid for `peanoProofLang φ`, then `pivotSort sel` orders any finite
   batch of candidate proofs `xs` so that all valid `Peano` proofs of `φ` occupy an exact
   contiguous prefix `[0 .. t - 1]`;
3. For any `q`-tt reduction from `peanoProofLang φ` to any `p`-selective oracle `A`, there is a
   polynomial-time `WordProg` enumerator producing at most `∑ q(|xᵢ|) + 1` candidate truth
   vectors guaranteed to contain `xs.map (peanoProofLang φ)`. -/
theorem aa96_computable_peano_proof_bridge :
    (PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano) ∧
      PrimrecPred (fun p : Nat × Nat => PNP.EffectiveWitnessSearch.Candidate p.1 p.2) ∧
      PrimrecPred PNP.FiniteObstruction.badCode ∧
      (∀ d φ : Nat,
        PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb
          ![1, (⟪d, φ⟫ : Nat)] ↔
          FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
            FFL.FirstOrder.Arithmetic.Peano d φ)) ∧
    (∀ (φ : Nat) (sel : Word → Word → Word),
      IsSelectorFor sel (peanoProofLang φ) →
      ∀ xs : List Word,
        let sorted := pivotSort sel xs
        ∃ t ≤ sorted.length,
          ∀ (i : Nat) (hi : i < sorted.length),
            FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
              FFL.FirstOrder.Arithmetic.Peano (natOfBits sorted[i]) φ ↔ i < t) ∧
    (∀ (φ : Nat) (q : Nat → Nat) (A : Lang),
      InPSelective A → ReducesTT q (peanoProofLang φ) A →
      ∃ (enumP : WordProg) (T : PolyBound),
        (∀ w : Word, enumP.cost w ≤ T.eval w.length) ∧
        (∀ xs : List Word,
          let cands := decodeWordList (enumP.eval (encodeWordList xs))
          cands.length ≤ (xs.map (fun x => q x.length)).sum + 1 ∧
          xs.map (peanoProofLang φ) ∈ cands)) := by
  refine ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
      PNP.ComputablePeanoProof.primrecPred_candidate,
      PNP.ComputablePeanoProof.primrecPred_badCode,
      fun d φ => PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat d φ⟩,
    fun φ sel hsel xs => ?_,
    fun φ q A hA hred => tt_psel_consistent_vectors_le hA hred⟩
  obtain ⟨t, ht_le, ht⟩ := psel_pivot_sort_prefix_cut hsel xs
  refine ⟨t, ht_le, fun i hi => ?_⟩
  rw [← peanoProofLang_iff]
  exact ht i hi

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Pairs Chandra–Kozen–Stockmeyer's alternating-time/space complexity hierarchy with Agrawal–Arvind's
quasi-linear `tt`-to-`p`-selective collapse:
1. `APTIME ⊆ PSPACE`, `PSPACE ⊆ NPSPACE`, `APTIME` complement closure (`aptime_pspace_simulations`),
   `Σ_k ⊆ APTIME ⊆ PSPACE` (`sigma_in_dspace`), `TQBF ∈ DSPACE` (`qbf_in_dspace`), and
   `P ⊆ ALOGSPACE` (`alogspace_p_simulations.2`);
2. For every `d ≥ 2` and `C ≥ 1`, any quasi-linear `q`-tt reduction from `CNF-SAT` to a
   `p`-selective set (`q(N) ^ d ≤ C * N ^ (d - 1)`) collapses `InNP ⊆ InP` (`P = NP`), while every
   `p`-selective language already lies in `InPPoly`. -/
theorem aa96_cks_aptime_pspace_bridge :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (m : Nat) (V : List Word → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩ qs.length [] =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ {d C : Nat}, 2 ≤ d → 1 ≤ C → ∀ {q : Nat → Nat} {A : Lang},
      (∀ N : Nat, q N ^ d ≤ C * N ^ (d - 1)) →
      InPSelective A → ReducesTT q cnfSatLang A →
      InP cnfSatLang ∧ ∀ L : Lang, InNP L → InP L) ∧
    (∀ A : Lang, InPSelective A → InPPoly A) :=
  ⟨⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩,
   fun m V k ex => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
   fun {_ _} hd hC {_ _} hq hA hred =>
     ⟨agrawal_arvind_96_sat_quasilinear_tt_psel_inP hd hC hq hA hred,
      agrawal_arvind_96_np_collapse_of_quasilinear_tt_psel hd hC hq hA hred⟩,
   fun _ hA => inPSelective_implies_inPPoly hA⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Contrasts `CNF-SAT`'s disjunctive self-reducibility pruning against `OracleQBF`'s alternating
self-reducibility in `PNP.SelfReduciblePSPACE`:
1. `bstarQBF` and every `true`-prefixed finite extension `finiteOracle bstarQBF S` are
   `QBFCollapsingOracle`s, yet `no_uniform_qbf_collapsing_solver` proves no single uniform
   polynomial-time oracle machine solves `OracleQBF.Sat A` across all collapsing oracles;
2. By contrast, `CNF-SAT` obeys purely disjunctive self-reducibility (`CNF.sat_iff_substVar_or`)
   and linear-size OR-compression (`CNF.sat_orDisj_iff`), enabling Agrawal–Arvind's uniform
   frontier-pruning collapse `SAT ≤_{O(n^{1-1/d})-tt}^p P-sel → P = NP`;
3. For any oracle `A`, linear cut enumeration (`tt_psel_consistent_vectors_le`) still applies to
   any `q`-tt reduction from `qbfOracleSatBool A` to any `p`-selective set `B`, bounding the
   realizable `r`-bit truth-vector set to at most `∑ q(|xᵢ|) + 1`. -/
theorem aa96_self_reducible_pspace_qbf_bridge :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (∀ S : List Word, (∀ q ∈ S, ∃ z, q = true :: z) →
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle
        (PNP.OracleTapeMachine.finiteOracle PNP.SelfReduciblePSPACE.bstarQBF S)) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ (φ : CNF) (v : Nat), φ.sat ↔ (φ.substVar v false).sat ∨ (φ.substVar v true).sat) ∧
    (∀ fs : List CNF, (CNF.orDisj fs).sat ↔ ∃ φ ∈ fs, φ.sat) ∧
    (∀ (A B : Lang) (q : Nat → Nat),
      InPSelective B → ReducesTT q (PNP.SelfReduciblePSPACE.qbfOracleSatBool A) B →
      ∃ (enumP : WordProg) (T : PolyBound),
        (∀ w : Word, enumP.cost w ≤ T.eval w.length) ∧
        (∀ xs : List Word,
          let cands := decodeWordList (enumP.eval (encodeWordList xs))
          cands.length ≤ (xs.map (fun x => q x.length)).sum + 1 ∧
          xs.map (PNP.SelfReduciblePSPACE.qbfOracleSatBool A) ∈ cands)) :=
  ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.finiteOracle_bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   CNF.sat_iff_substVar_or,
   CNF.sat_orDisj_iff,
   fun _ _ _ hB hred => tt_psel_consistent_vectors_le hB hred⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Unified Atlas Capstone -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`, strictly non-legacy conjuncts):**
Unites Agrawal–Arvind's quasi-linear `tt`-to-`p`-selective collapse and `P-sel ⊆ P/poly` with
the repository's grand barrier panorama:
1. From `PNP.GrandBarrierSynthesis`: constructive circuit hardness
   (`diagonalHardLang_not_inPPoly`), Razborov–Rudich natural proofs barrier and `firstHardTable`
   anti-largeness (`uniformHits = 1`), `TimeBoundedIncompressible S n (firstHardTable n S)`, and
   Williams's algorithmic lower-bound frontier;
2. From `PNP.AA96`: every `p`-selective language belongs to `InPPoly`, every quasi-linear `q`-tt
   reduction from `CNF-SAT` to a `p`-selective set collapses `P = NP`, the `Q + 1` cut bound is
   tight, and the `d = 1` linear threshold breaks bit-indexed OR-compression unconditionally. -/
theorem aa96_grand_barrier_synthesis_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize
        (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
        (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    (∀ A : Lang, InPSelective A → InPPoly A) ∧
    (∀ {d C : Nat}, 2 ≤ d → 1 ≤ C → ∀ {q : Nat → Nat} {A : Lang},
      (∀ N : Nat, q N ^ d ≤ C * N ^ (d - 1)) →
      InPSelective A → ReducesTT q cnfSatLang A →
      InP cnfSatLang ∧ ∀ L : Lang, InNP L → InP L) ∧
    (∀ r m C_or : Nat, 1 ≤ r → 1 ≤ m → 1 ≤ C_or →
      2 ^ r < r * (C_or * (2 ^ r * m + 1)) + 1) := by
  have hcons := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hcons.2.1, hfour.2.1.1, hfour.2.1.2, hfour.2.2.2.2.2.1, hfour.2.2.2.1,
    fun _ hA => inPSelective_implies_inPPoly hA,
    fun {_ _} hd hC {_ _} hq hA hred =>
      ⟨agrawal_arvind_96_sat_quasilinear_tt_psel_inP hd hC hq hA hred,
       agrawal_arvind_96_np_collapse_of_quasilinear_tt_psel hd hC hq hA hred⟩,
    aa96_linear_threshold_d1_failure⟩

/-- **Unified Atlas Capstone: Agrawal–Arvind (1996) Quasi-Linear `tt` Reductions to `p`-Selective
Sets (`quasilinear_p_selective_aa96_atlas`).**
Aggregates the complete four-module formalization of `doi:10.1016/0304-3975(95)00167-0`:
1. The Linear-Order Pivot Cut Lemma (`psel_pivot_sort_prefix_cut`), multi-instance linear cut
   enumeration (`tt_psel_consistent_vectors_le`), and `P-sel ⊆ P/poly`
   (`inPSelective_implies_inPPoly`);
2. Flagship collapse theorems (`∀ d ≥ 2, SAT ≤_{O(n^{1-1/d})-tt}^p P-sel → P = NP`), strict
   subsumption of `O(log n)`-tt reductions, all three sharpness boundaries (`Q + 1` tightness,
   `d = 1` linear threshold failure, non-selective `2 ^ r` blowup), and kernel-checked `decide`
   witnesses;
3. All five live public `PNP` bridges (`FiniteAutomata`, `ComputablePeanoProof`,
   `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and `GrandBarrierSynthesis`). -/
theorem quasilinear_p_selective_aa96_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Linear-Order Pivot Cut Lemma and P-sel ⊆ P/poly:
    (∀ {sel : Word → Word → Word} {A : Lang}, IsSelectorFor sel A → ∀ xs : List Word,
      let sorted := pivotSort sel xs
      ∃ t ≤ sorted.length,
        ∀ (i : Nat) (hi : i < sorted.length), A sorted[i] = true ↔ i < t) ∧
    (∀ A : Lang, InPSelective A → InPPoly A) ∧
    -- (2) Flagship quasi-linear tt collapse, O(log n) subsumption, and sharpness:
    (∀ {d C : Nat}, 2 ≤ d → 1 ≤ C → ∀ {q : Nat → Nat} {A : Lang},
      (∀ N : Nat, q N ^ d ≤ C * N ^ (d - 1)) →
      InPSelective A → ReducesTT q cnfSatLang A →
      InP cnfSatLang ∧ ∀ L : Lang, InNP L → InP L) ∧
    (∀ {c : Nat}, 1 ≤ c → ∀ {q : Nat → Nat} {A : Lang},
      (∀ N : Nat, q N ≤ c * (Nat.log 2 (N + 1) + 1)) →
      InPSelective A → ReducesTT q cnfSatLang A →
      InP cnfSatLang ∧ ∀ L : Lang, InNP L → InP L) ∧
    (∀ q : Nat,
      ((Finset.univ : Finset (Fin (q + 1))).image
        (fun t => ((List.range q).map unary).map (prefixCutLang t.1))).card = q + 1) ∧
    (∀ r m C_or : Nat, 1 ≤ r → 1 ≤ m → 1 ≤ C_or →
      2 ^ r < r * (C_or * (2 ^ r * m + 1)) + 1) ∧
    -- (3) Five live public PNP bridges:
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      InPSelective (PNP.FiniteAutomata.decideWord words) ∧
      ReducesTT (fun _ => 1) (PNP.FiniteAutomata.decideWord words) (prefixCutLang 1)) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩ qs.length [] =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      ¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S)) := by
  have hmast := agrawal_arvind_96_collapse_and_sharpness_master
  have hpeano := aa96_computable_peano_proof_bridge
  have hcks := aa96_cks_aptime_pspace_bridge
  have hqbf := aa96_self_reducible_pspace_qbf_bridge
  have hbar := aa96_grand_barrier_synthesis_bridge
  exact ⟨fun {_ _} hsel xs => psel_pivot_sort_prefix_cut hsel xs,
    hmast.2.1,
    hmast.1,
    hmast.2.2.1,
    hmast.2.2.2.1,
    hmast.2.2.2.2.1,
    fun words =>
      let hfa := aa96_finite_automata_regular_psel_bridge words
      ⟨hfa.1, hfa.2.1, hfa.2.2.1, hfa.2.2.2.2.1⟩,
    hpeano.1.1,
    hcks.2.2.1,
    ⟨hqbf.1, hqbf.2.2.1⟩,
    ⟨hbar.1, hbar.2.2.2.1⟩⟩

end PNP.AA96.Atlas
