/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGO89SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Beigel–Gasarch–Owings (1989) Nondeterministic Bounded-Query Reducibilities Atlas

This capstone atlas unites the complete formalization of Richard Beigel, William I. Gasarch, and
James C. Owings (1989), *"Nondeterministic bounded query reducibilities"*, *Annals of Pure and
Applied Logic* **41**(2):107–118 (`doi:10.1016/0168-0072(89)90010-9`), with five bridges into
public `PNP` modules:

1. **`PNP.ConstructiveKarpLipton` (`bgo89_bridge_constructive_karp_lipton`):**
   Contrasts BGO89's unconditional adaptive-to-parallel collapse `NP^{A[k]} = NP^{A[k]}_{||}` and
   infinite relativized hierarchy `NP^{A[k]} ⊊ NP^{A[k+1]}` against constructive polynomial-hierarchy
   collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`) and non-uniform circuit lower bounds
   (`diagonalHardLang_not_inPPoly`).
2. **`PNP.FiniteAutomata` (`bgo89_bridge_finite_automata_zero_query`):**
   Substantive reduction placing every compiled finite-list DFA decider
   `PNP.FiniteAutomata.decideWord words` and every finite diagonal language
   `PNP.FiniteDiagonal.language run p` inside `0`-query `P^{A[0]} = P ⊆ NP^{A[0]}` for EVERY
   oracle `A`, sharply separating `0`-query regular languages from bounded-query languages like
   `Odd_1^A` and `OR_m^A`.
3. **`PNP.ComputablePeanoProof` (`bgo89_bridge_computable_peano_proof`):**
   Connects primitive-recursive Peano proof checking (`checkProofPeanoNat_primrec`,
   `primrecRel_proof_peano`, `primrecPred_badCode`) with oracle-independent `0`-query `NP^{A[0]}`
   versus positive-query `NP^{A[k]}` hierarchies.
4. **`PNP.CKSAPTimeEqPSPACETheorem` (`bgo89_bridge_cks_aptime_pspace`):**
   Contrasts alternating-time / `PSPACE` complementation closure (`aptime_pspace_simulations`)
   with BGO89's relativized asymmetry `co-NP^{A[1]} ⊈ NP^{A[k]}` and `NP^{A[k]} ≠ co-NP^{A[k]}`
   for all `k ≥ 1`.
5. **`PNP.GrandBarrierSynthesis` (`bgo89_bridge_grand_barrier_synthesis`):**
   Unites BGO89's adaptive-to-parallel collapse, infinite bounded-query hierarchy, and `OR_m`
   single-query sharpness with the active-variable SAT equivalence, Shannon non-uniform circuit
   lower bound (`unconditional_constructive_separations_choice_free`), and the four-barrier
   synthesis (`four_barrier_and_escape_route_synthesis`). The consistency hypothesis
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this
   bridge and the unified atlas theorem `nondet_bounded_queries_bgo89_atlas`.
-/

set_option autoImplicit false

namespace PNP.BGO89

open PNP.HeytingRefutationLattice (Word)
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Five Live Public `PNP` Bridges -/

/-- **Bridge 1 (`PNP.ConstructiveKarpLipton`):**
Unites BGO89's nondeterministic adaptive-to-parallel collapse (`∀ A k L, NP^{A[k]} ↔ NP^{A[k]}_{||}`)
and infinite relativized bounded-query hierarchy (`∀ k, NP^{diagOracle[k]} ⊊ NP^{diagOracle[k+1]}`)
with constructive non-uniform circuit lower bounds (`diagonalHardLang_not_inPPoly`) and
constructive `Π₂ → Σ₂` Karp–Lipton collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`). -/
theorem bgo89_bridge_constructive_karp_lipton :
    (∀ (A : Oracle) (k : Nat) (L : Lang), InNPQuery A k L ↔ InNPParQuery A k L) ∧
    (∀ k : Nat,
      InNPQuery diagOracle (k + 1) (oddTupleLang diagOracle (k + 1)) ∧
      ¬ InNPQuery diagOracle k (oddTupleLang diagOracle (k + 1))) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) :=
  ⟨bgo89_np_adaptive_eq_parallel,
    fun k => ⟨oddTupleLang_in_npQuery diagOracle (k + 1),
      oddTupleLang_not_in_npQuery_diagOracle k⟩,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩

/-- **Bridge 2 (`PNP.FiniteAutomata` — Substantive Zero-Query Reduction):**
Every finite-list compiled DFA decider `PNP.FiniteAutomata.decideWord words` is regular AND lies
inside `0`-query `P^{A[0]} = P ⊆ NP^{A[0]}` for EVERY oracle `A`; likewise, every finite diagonal
language `PNP.FiniteDiagonal.language run p` is regular and lies in `P^{A[0]} ⊆ NP^{A[0]}` for
every oracle `A`. -/
theorem bgo89_bridge_finite_automata_zero_query :
    (∀ (A : Oracle) (words : List Word),
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      InPQuery A 0 (PNP.FiniteAutomata.decideWord words) ∧
      InNPQuery A 0 (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (A : Oracle) (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool) ∧
      InPQuery A 0 (PNP.FiniteDiagonal.language run p) ∧
      InNPQuery A 0 (PNP.FiniteDiagonal.language run p)) := by
  have hdecideInP : ∀ words : List Word, InP (PNP.FiniteAutomata.decideWord words) := by
    intro words
    refine inP_of_eq (inP_mem_const_words core_id words) fun x => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (PNP.FiniteAutomata.decideWord_iff words x).symm
  constructor
  · intro A words
    have hP := hdecideInP words
    have hP0 := (inP_iff_inPQuery_zero A _).mp hP
    exact ⟨PNP.FiniteAutomata.list_language_regular words, hP, hP0, inPQuery_subset_inNPQuery hP0⟩
  · intro A run p
    let sup : List Word := (PNP.FiniteDiagonal.support run p).map PNP.FiniteDiagonal.encode
    have hP : InP (PNP.FiniteDiagonal.language run p) := by
      refine inP_of_eq (hdecideInP sup) fun x => ?_
      apply Bool.eq_iff_iff.mpr
      exact (PNP.FiniteAutomata.decideWord_iff sup x).trans
        (PNP.FiniteDiagonal.language_support run p x).symm
    have hP0 := (inP_iff_inPQuery_zero A _).mp hP
    exact ⟨PNP.FiniteAutomata.diagonal_language_regular run p, hP0,
      inPQuery_subset_inNPQuery hP0⟩

open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic in
/-- **Bridge 3 (`PNP.ComputablePeanoProof`):**
Connects primitive-recursive Peano proof checking (`checkProofPeanoNat_primrec`,
`primrecRel_proof_peano`, `primrecPred_badCode`) with BGO89's oracle-independence of `0`-query
`NP^{A[0]}` (`inNPQuery_zero_oracle_indep`) contrasted against the strict positive-query
`NP^{diagOracle[k]} ⊊ NP^{diagOracle[k+1]}` hierarchy. -/
theorem bgo89_bridge_computable_peano_proof :
    (Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      PrimrecRel (Proof (V := Nat) FFL.FirstOrder.Arithmetic.Peano) ∧
      PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ (A B : Oracle) (L : Lang), InNPQuery A 0 L ↔ InNPQuery B 0 L) ∧
    (∀ k : Nat,
      InNPQuery diagOracle (k + 1) (oddTupleLang diagOracle (k + 1)) ∧
      ¬ InNPQuery diagOracle k (oddTupleLang diagOracle (k + 1))) :=
  ⟨⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
      PNP.ComputablePeanoProof.primrecRel_proof_peano,
      PNP.ComputablePeanoProof.primrecPred_badCode⟩,
    inNPQuery_zero_oracle_indep,
    fun k => ⟨oddTupleLang_in_npQuery diagOracle (k + 1),
      oddTupleLang_not_in_npQuery_diagOracle k⟩⟩

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Unites Chandra–Kozen–Stockmeyer alternating-time / `PSPACE` simulations (including unconditional
complementation closure of `APTIME`) with BGO89's adaptive-to-parallel collapse
`NP^{A[k]} = NP^{A[k]}_{||}`, contrasting `APTIME`'s complementation symmetry against the
relativized `NP^{diagOracle[k]} ≠ co-NP^{diagOracle[k]}` asymmetry (`k ≥ 1`) and
`co-NP^{diagOracle[1]} ⊈ NP^{diagOracle[k]}` for all `k`. -/
theorem bgo89_bridge_cks_aptime_pspace :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (A : Oracle) (k : Nat) (L : Lang), InNPQuery A k L ↔ InNPParQuery A k L) ∧
    (InCoNPQuery diagOracle 1 (norListLang diagOracle) ∧
      ∀ k : Nat, ¬ InNPQuery diagOracle k (norListLang diagOracle)) :=
  ⟨⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
      PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩,
    bgo89_np_adaptive_eq_parallel,
    ⟨norListLang_in_coNPQuery_one diagOracle, norListLang_not_in_npQuery_diagOracle⟩⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis` — Peano Consistency Strictly Isolated Here):**
Unites BGO89's `NP^{A[k]} = NP^{A[k]}_{||}` collapse, infinite `NP^{A[k]} ⊊ NP^{A[k+1]}` oracle
hierarchy, and `OR_m ∈ NP^{A[1]}` sharpness with the choice-free constructive separations
(`satActiveVars = sat` and `¬ InPPoly diagonalHardLang` from
`unconditional_constructive_separations_choice_free`) and the four-barrier synthesis
(`four_barrier_and_escape_route_synthesis`). -/
theorem bgo89_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (A : Oracle) (k : Nat) (L : Lang), InNPQuery A k L ↔ InNPParQuery A k L) ∧
    (∀ k : Nat,
      InNPQuery diagOracle (k + 1) (oddTupleLang diagOracle (k + 1)) ∧
      ¬ InNPQuery diagOracle k (oddTupleLang diagOracle (k + 1))) ∧
    (∀ A : Oracle, InNPQuery A 1 (orListLang A)) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q =
        PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨bgo89_np_adaptive_eq_parallel,
    fun k => ⟨oddTupleLang_in_npQuery diagOracle (k + 1),
      oddTupleLang_not_in_npQuery_diagOracle k⟩,
    orListLang_in_npQuery_one,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1⟩

/-! ## Section 2: Peano-Free Core Atlas and Unified BGO89 Atlas Theorem -/

/-- **Beigel–Gasarch–Owings (1989) Core Atlas (Zero Peano Consistency Hypothesis):**
Bundles every unconditional BGO89 theorem — adaptive-to-parallel collapse, deterministic
`2^k - 1` binary-search contrast, verbose `2^(m - k)` / `m - k + 1` cardinality bounds,
nondeterministic `k` vs `k + 1` nonspeedup, unified diagonalized oracle hierarchies (`NP`, `P`,
`co-NP`), `OR_m ∈ NP^{A[1]}` vs `AND_{k+1} ∉ NP^{A[k]}` polarity sharpness, same-oracle
`P^{A[2]}_{||} ⊊ P^{A[2]}` separation, and all 5 executable `decide` witnesses. -/
theorem bgo89_core_atlas :
    -- (1) Flagship Theorem 1: `NP^{A[k]} = NP^{A[k]}_{||}` for all `A, k`
    (∀ (A : Oracle) (k : Nat) (L : Lang), InNPQuery A k L ↔ InNPParQuery A k L) ∧
    -- (2) Deterministic `k`-adaptive binary search decides `Odd_{2^k - 1}^A`
    (∀ (A : Oracle) (k : Nat), InPQuery (censusThreshOracle A) k (oddTupleLang A (2 ^ k - 1))) ∧
    -- (3) Verbose `2^(m - k)` / `m - k + 1` cardinality lower bounds
    (∀ {k m s : Nat} (ws : Fin m → Word), Function.Injective ws →
      (VerboseTupleCover k m s ws → 2 ^ (m - k) ≤ s) ∧
      (VerboseCensusCover k m s ws → m - k + 1 ≤ s)) ∧
    -- (4) Unified oracle separation `∀ k, NP^{A[k]} ⊊ NP^{A[k+1]}` (`Odd_{k+1}` & `AND_{k+1}`)
    (∃ A : Oracle, ∀ k : Nat,
      (∀ L : Lang, InNPQuery A k L → InNPQuery A (k + 1) L) ∧
      (InNPQuery A (k + 1) (oddTupleLang A (k + 1)) ∧
        ¬ InNPQuery A k (oddTupleLang A (k + 1))) ∧
      (InNPQuery A (k + 1) (andTupleLang A (k + 1)) ∧
        ¬ InNPQuery A k (andTupleLang A (k + 1)))) ∧
    -- (5) Full deterministic vs nondeterministic & `co-NP` hierarchy separation
    (∃ A : Oracle,
      (∀ k : Nat,
        (∀ L : Lang, InNPQuery A k L → InNPQuery A (k + 1) L) ∧
        (∃ L : Lang, InNPQuery A (k + 1) L ∧ ¬ InNPQuery A k L)) ∧
      (∀ k : Nat,
        (∀ L : Lang, InPQuery A k L → InPQuery A (k + 1) L) ∧
        (∃ L : Lang, InPQuery A (k + 1) L ∧ ¬ InPQuery A k L)) ∧
      (∀ k : Nat, ∃ L : Lang, InCoNPQuery A 1 L ∧ ¬ InNPQuery A k L) ∧
      (∀ k : Nat, 1 ≤ k → ∃ L : Lang, InCoNPQuery A k L ∧ ¬ InNPQuery A k L) ∧
      (∀ k : Nat, ∃ L : Lang, InNPQuery A 1 L ∧ ¬ InPQuery A k L) ∧
      (∀ k : Nat, 1 ≤ k →
        (∀ L : Lang, InPQuery A k L → InNPQuery A k L) ∧
        (∃ L : Lang, InNPQuery A k L ∧ ¬ InPQuery A k L))) ∧
    -- (6) Sharpness: `OR_m ∈ NP^{A[1]}` vs `AND_{k+1} ∉ NP^{A[k]}` and `P^{A[2]}_{||} ⊊ P^{A[2]}`
    ((∀ A : Oracle, InNPQuery A 1 (orListLang A) ∧ InNPParQuery A 1 (orListLang A)) ∧
      (∃ A : Oracle, InPQuery A 2 (adaptive2Lang A) ∧ ¬ InPParQuery A 2 (adaptive2Lang A) ∧
        ∀ L : Lang, InNPQuery A 2 L ↔ InNPParQuery A 2 L)) ∧
    -- (7) Executable `decide`-verified finite witnesses (1–5)
    ((∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
        let O := mkFin8Oracle b0 b1 b2 b3 b4 b5 b6 b7
        finAdaptiveAccepts O = finParallelGuessAccepts O) ∧
      (∀ (q0 q1 : Fin 3) (mask : Fin 8),
        let O : Fin 3 → Bool := fun i => Nat.testBit mask.val i.val
        ∃ j : Fin 3, j ≠ q0 ∧ j ≠ q1 ∧
          finFlip3 O j q0 = O q0 ∧ finFlip3 O j q1 = O q1 ∧
          finOdd3 (finFlip3 O j) = !finOdd3 O ∧
          (finAnd3 O = true → finAnd3 (finFlip3 O j) = false)) ∧
      (∀ mask : Fin 16,
        let O : Fin 4 → Bool := fun i => Nat.testBit mask.val i.val
        (O ⟨0, by decide⟩ || O ⟨1, by decide⟩ || O ⟨2, by decide⟩ || O ⟨3, by decide⟩) =
          decide (∃ i : Fin 4, O i = true)) ∧
      (∀ mask : Fin 8,
        let O : Fin 3 → Bool := fun i => Nat.testBit mask.val i.val
        finBinSearch2Adaptive O = finCensus3 O ∧
        decide (finBinSearch2Adaptive O % 2 = 1) = finOdd3 O) ∧
      (∀ (q0 q1 : Fin 3) (fmask : Fin 16),
        let f : Bool → Bool → Bool := fun a b =>
          Nat.testBit fmask.val ((if a then 2 else 0) + (if b then 1 else 0))
        ∃ mask : Fin 8,
          let O : Fin 3 → Bool := fun i => Nat.testBit mask.val i.val
          f (O q0) (O q1) ≠ finPointerChase2 O)) :=
  ⟨bgo89_np_adaptive_eq_parallel,
    bgo89_det_k_adaptive_decides_odd_2powk_minus_1,
    fun ws hinj => bgo89_nondet_verbose_vs_query_bound ws hinj,
    bgo89_oracle_separates_np_k_from_np_k_plus_1,
    bgo89_det_vs_nondet_query_hierarchy,
    ⟨bgo89_or_unbounded_in_np_1_query.1,
      let ⟨A, _, ⟨hP2, hNPar2⟩, hEq2⟩ := bgo89_det_adaptive_vs_parallel_at_two.1
      ⟨A, hP2, hNPar2, hEq2⟩⟩,
    ⟨bgo89_witness1_adaptive_eq_parallel_fin8,
      bgo89_witness2_pigeonhole_flip_fin3,
      bgo89_witness3_or4_one_query_fin4,
      bgo89_witness4_binsearch_2adaptive_3parallel,
      bgo89_witness5_pointer_chase_separates_2par_fin3⟩⟩

/-- **Unified Beigel–Gasarch–Owings (1989) Atlas Theorem (`nondet_bounded_queries_bgo89_atlas`):**
Combines `bgo89_core_atlas` with all five live public `PNP` bridges (`ConstructiveKarpLipton`,
`FiniteAutomata` zero-query reduction, `ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`, and
`GrandBarrierSynthesis`). The hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
is required solely by the `GrandBarrierSynthesis` bridge. -/
theorem nondet_bounded_queries_bgo89_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Core BGO89 collapse, nonspeedup, hierarchies, sharpness, and witnesses:
    ((∀ (A : Oracle) (k : Nat) (L : Lang), InNPQuery A k L ↔ InNPParQuery A k L) ∧
      (∀ (A : Oracle) (k : Nat), InPQuery (censusThreshOracle A) k (oddTupleLang A (2 ^ k - 1))) ∧
      (∀ k : Nat,
        InNPQuery diagOracle (k + 1) (oddTupleLang diagOracle (k + 1)) ∧
        ¬ InNPQuery diagOracle k (oddTupleLang diagOracle (k + 1)) ∧
        InNPQuery diagOracle (k + 1) (andTupleLang diagOracle (k + 1)) ∧
        ¬ InNPQuery diagOracle k (andTupleLang diagOracle (k + 1))) ∧
      (∀ A : Oracle, InNPQuery A 1 (orListLang A)) ∧
      (InPQuery par2SepOracle 2 (adaptive2Lang par2SepOracle) ∧
        ¬ InPParQuery par2SepOracle 2 (adaptive2Lang par2SepOracle))) ∧
    -- Bridge 1 (ConstructiveKarpLipton):
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- Bridge 2 (FiniteAutomata -> 0-query `P^{A[0]} ⊆ NP^{A[0]}`):
    (∀ (A : Oracle) (words : List Word),
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InPQuery A 0 (PNP.FiniteAutomata.decideWord words) ∧
      InNPQuery A 0 (PNP.FiniteAutomata.decideWord words)) ∧
    -- Bridge 3 (ComputablePeanoProof + oracle-independent `NP^{A[0]}`):
    (Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      ∀ (A B : Oracle) (L : Lang), InNPQuery A 0 L ↔ InNPQuery B 0 L) ∧
    -- Bridge 4 (CKSAPTimeEqPSPACETheorem complementation vs `co-NP^{A[1]} ⊈ NP^{A[k]}`):
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      InCoNPQuery diagOracle 1 (norListLang diagOracle) ∧
      ∀ k : Nat, ¬ InNPQuery diagOracle k (norListLang diagOracle)) ∧
    -- Bridge 5 (GrandBarrierSynthesis four-barrier synthesis):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨⟨bgo89_np_adaptive_eq_parallel,
      bgo89_det_k_adaptive_decides_odd_2powk_minus_1,
      fun k => ⟨oddTupleLang_in_npQuery diagOracle (k + 1),
        oddTupleLang_not_in_npQuery_diagOracle k,
        andTupleLang_in_npQuery diagOracle (k + 1),
        andTupleLang_not_in_npQuery_diagOracle k⟩,
      orListLang_in_npQuery_one,
      ⟨adaptive2Lang_in_pQuery_two par2SepOracle, adaptive2Lang_not_in_pParQuery_two⟩⟩,
    bgo89_bridge_constructive_karp_lipton.2.2.1,
    fun A words =>
      let ⟨hReg, _, hP0, hNP0⟩ := bgo89_bridge_finite_automata_zero_query.1 A words
      ⟨hReg, hP0, hNP0⟩,
    ⟨bgo89_bridge_computable_peano_proof.1.1, bgo89_bridge_computable_peano_proof.2.1⟩,
    ⟨bgo89_bridge_cks_aptime_pspace.1.2, bgo89_bridge_cks_aptime_pspace.2.2.1,
      bgo89_bridge_cks_aptime_pspace.2.2.2⟩,
    ⟨bgo89_bridge_grand_barrier_synthesis.2.2.2.1.1,
      bgo89_bridge_grand_barrier_synthesis.2.2.2.2.2.2.2.2.2.2⟩⟩

end PNP.BGO89
