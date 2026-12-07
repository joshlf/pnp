/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Beigel91QueryTreeAndCensusCore
import PNP.Beigel91AdaptiveParallelAndBHCore
import PNP.Beigel91OracleSeparationAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Beigel (1991) Bounded Queries to `SAT` and the Boolean Hierarchy: Unified Atlas

This capstone assembles the formalization of Richard Beigel, *"Bounded Queries to SAT and
the Boolean Hierarchy"*, *Theoretical Computer Science* **84**(2):199–223 (1991),
`doi:10.1016/0304-3975(91)90160-4`, developed across:

- `PNP.Beigel91QueryTreeAndCensusCore` (clocked syntactic oracle model `OracleProg`,
  relativized query classes `InPAdaptiveNP`, `InPParallelNP`, `InPAdaptiveLogNP`,
  `InPParallelPolyNP`, Boolean hierarchy `InBH`, Boolean-cube alternation `maxChainAlt`,
  and census binary search),
- `PNP.Beigel91AdaptiveParallelAndBHCore` (`P^{NP^A[k]} = P^{NP^A_{||}[2^k - 1]}`,
  `P^{NP^A[O(log n)]} = P^{NP^A_{||}}`, `MindChange_m` equivalence, exact interleaving
  `BH_{2^k - 1} ⊆ P^{NP[k]} ⊆ BH_{2^k} ∩ co-BH_{2^k}`, and upward collapse), and
- `PNP.Beigel91OracleSeparationAndSharpnessTheorem` (simultaneous relativized oracle
  separation of `BH`, `P^{NP_{||}[m]}`, and `P^{NP[k]}` via `beigelDiagOracle`, `2^k - 1`
  vs. `2^k` parity sharpness, and exhaustive `decide` verification on all `256` truth tables
  over `{0, 1}^3`),

and bridges it to five published modules of this repository:

1. **Finite automata and zero-query base polynomial time (`PNP.FiniteAutomata`):**
   constructs an explicit oracle-free `OracleProg` (`memWordsProg`) matching the compiled
   DFA decider `PNP.FiniteAutomata.decideWord`, proving that every finite-list regular
   language sits in `P = P^{NP^A[0]} = P^{NP^A_{||}[0]} ⊆ P^{NP^A[k]}` for every oracle `A`
   and query budget `k`.
2. **Bounded proof verification in Peano arithmetic (`PNP.ComputablePeanoProof`):**
   pairs the primitive-recursive proof verifier `checkProofPeanoNat` / `primrecPred_proof_peano`
   for `Peano` with Beigel's exact query-tree / Boolean-hierarchy collapse and interleaving.
3. **Alternating time/space and `APTIME = PSPACE` (`PNP.CKSAPTimeEqPSPACETheorem`):**
   connects Beigel's logarithmic–parallel collapse `P^{NP^A[O(log n)]} = P^{NP^A_{||}}` with
   Chandra–Kozen–Stockmeyer's `APTIME = PSPACE` path-replay simulations
   (`aptime_pspace_simulations`) and bounded-alternation space theorem (`sigma_in_dspace`).
4. **`QBF` self-reducibility vs. bounded `NP` query collapse (`PNP.SelfReduciblePSPACE`):**
   contrasts the relativized strictness of bounded `NP^A` queries (`beigelDiagOracle`) and
   their exact adaptive–parallel equivalence against `QBF`-collapsing oracles
   (`bstarQBF_collapsing`) and the non-existence of uniform `QBF` collapsing solvers
   (`no_uniform_qbf_collapsing_solver`).
5. **Master barrier synthesis (`PNP.GrandBarrierSynthesis`):**
   unites the Beigel (1991) atlas with the repository's unconditional non-uniform lower
   bounds, seven-way `¬InP satWord` equivalence, and four-barrier synthesis under
   `Entailment.Consistent Peano`.

## Scope Notes

- All bounded-query equivalences (`beigel91_adaptive_iff_parallel_all_k`,
  `beigel91_log_adaptive_iff_poly_parallel`, `beigel91_bh_interleaving`,
  `beigel91_query_collapse_implies_bh_collapse`) and the relativized oracle separation
  (`beigel91_simultaneous_relativized_hierarchy_separation`) are proved natively for the
  clocked syntactic `OracleProg` / `AdaptiveQueryMachine` / `ParallelQueryMachine` model.
- Equivalence between `OracleProg` and multitape oracle Turing machines is not mechanized;
  no unrelativized open separations (such as `P ≠ NP` or non-collapse of the unrelativized
  Boolean hierarchy) are claimed or assumed.
-/

set_option autoImplicit false

namespace PNP.BoundedQueriesBHBeigel91Atlas

open PNP.Beigel91
open CKSAlternatingTMCore CKSAlternatingTimeVsSpaceCore

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` (`0`-Query Regular Languages) -/

/-- Explicit oracle-free `OracleProg` deciding membership in a concrete finite word list
`words : List Word`. -/
def memWordsProg : List Word → OracleProg
  | [] => progConstBool false
  | w :: ws => progOr (.binOp .eqWord .input (.constWord w)) (memWordsProg ws)

/-- Correctness of `memWordsProg` against `PNP.FiniteAutomata.decideWord`. -/
theorem memWordsProg_evalBool (words : List Word) (x : Word) :
    (memWordsProg words).evalBool emptyOracle x = PNP.FiniteAutomata.decideWord words x := by
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff]
  induction words with
  | nil => simp [memWordsProg]
  | cons w ws ih =>
    simp only [memWordsProg, evalBool_progOr, Bool.or_eq_true, List.mem_cons, ih]
    simp [OracleProg.evalBool, OracleProg.eval, BinaryOp.eval, headBool]

/-- Every finite-list regular language decided by `PNP.FiniteAutomata.decideWord words` lies
in base polynomial time `InPBase`, hence in `P^{NP^A[0]}`, `P^{NP^A_{||}[0]}`, and
`P^{NP^A[k]}` for every oracle `A` and query count `k`. -/
theorem finiteAutomata_decideWord_in_zero_queries (words : List Word) :
    Language.IsRegular ({w | w ∈ words} : Language Bool) ∧
    InPBase (PNP.FiniteAutomata.decideWord words) ∧
    (∀ (A : Oracle) (k : Nat),
      InPAdaptiveNP A 0 (PNP.FiniteAutomata.decideWord words) ∧
      InPParallelNP A 0 (PNP.FiniteAutomata.decideWord words) ∧
      InPAdaptiveNP A k (PNP.FiniteAutomata.decideWord words)) := by
  have hP : InPBase (PNP.FiniteAutomata.decideWord words) :=
    ⟨memWordsProg words, memWordsProg_evalBool words⟩
  refine ⟨PNP.FiniteAutomata.list_language_regular words, hP, fun A k => ?_⟩
  have h0 : InPAdaptiveNP A 0 (PNP.FiniteAutomata.decideWord words) :=
    (inPAdaptiveNP_zero_iff A _).mpr hP
  exact ⟨h0, (inPParallelNP_zero_iff A _).mpr hP, inPAdaptiveNP_mono (Nat.zero_le k) h0⟩

/-- **Live Bridge 1 (`beigel91_finite_automata_bridge`):** connects finite-list regular
languages requiring `0` `NP^A` queries with Beigel's exact `P^{NP^A[k]} = P^{NP^A_{||}[2^k - 1]}`
characterization for all `k`. -/
theorem beigel91_finite_automata_bridge :
    (∀ words : List Word,
      Language.IsRegular ({w | w ∈ words} : Language Bool) ∧
      ∀ (A : Oracle) (k : Nat),
        InPAdaptiveNP A 0 (PNP.FiniteAutomata.decideWord words) ∧
        InPAdaptiveNP A k (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (A : Oracle) (k : Nat) (L : Lang),
      InPAdaptiveNP A k L ↔ InPParallelNP A (2 ^ k - 1) L) :=
  ⟨fun words =>
     let h := finiteAutomata_decideWord_in_zero_queries words
     ⟨h.1, fun A k => ⟨(h.2.2 A k).1, (h.2.2 A k).2.2⟩⟩,
   beigel91_adaptive_iff_parallel_all_k⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` (Peano Proof Checking & BH) -/

/-- **Live Bridge 2 (`beigel91_computable_peano_bridge`):** pairs the primitive-recursive
Peano proof checker (`checkProofPeanoNat`, `primrecPred_proof_peano`) with Beigel's
bounded-query equivalence and Boolean-hierarchy interleaving
(`BH_{2^k - 1}(NP^A) ⊆ P^{NP^A[k]} ⊆ BH_{2^k}(NP^A) ∩ co-BH_{2^k}(NP^A)`). -/
theorem beigel91_computable_peano_bridge :
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    (∀ (A : Oracle) (k : Nat) (L : Lang),
      (InBH A (2 ^ k - 1) L → InPAdaptiveNP A k L) ∧
      (InCoBH A (2 ^ k - 1) L → InPAdaptiveNP A k L) ∧
      (InPAdaptiveNP A k L → InBH A (2 ^ k) L ∧ InCoBH A (2 ^ k) L)) :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   beigel91_bh_interleaving⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` (`P^{NP[O(log n)]}` & `APTIME = PSPACE`) -/

/-- **Live Bridge 3 (`beigel91_cks_aptime_pspace_bridge`):** pairs Beigel's logarithmic–parallel
collapse `P^{NP^A[O(log n)]} = P^{NP^A_{||}}` with Chandra–Kozen–Stockmeyer's `APTIME = PSPACE`
path-replay simulations (`aptime_pspace_simulations`) and bounded-alternation space theorem
(`sigma_in_dspace`). -/
theorem beigel91_cks_aptime_pspace_bridge :
    (∀ (A : Oracle) (L : Lang), InPAdaptiveLogNP A L ↔ InPParallelPolyNP A L) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
            ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, follow (M.toATM x) M.init q = some d ∧
                  d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨beigel91_log_adaptive_iff_poly_parallel,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` (`QBF` vs. Bounded `NP` Queries) -/

/-- **Live Bridge 4 (`beigel91_self_reducible_qbf_bridge`):** contrasts Beigel's relativized
strict bounded-query hierarchy (`∃ A, ∀ k ≥ 1, P^{NP^A[k]} ⊊ P^{NP^A[k + 1]}`) and upward
collapse against `QBF`-collapsing oracles (`bstarQBF_collapsing`) and the non-existence of
uniform `QBF` collapsing solvers (`no_uniform_qbf_collapsing_solver`). -/
theorem beigel91_self_reducible_qbf_bridge :
    (∃ A : Oracle, ∀ k ≥ 1, ∃ L : Lang,
      InPAdaptiveNP A (k + 1) L ∧ ¬ InPAdaptiveNP A k L) ∧
    (∀ (A : Oracle) (k : Nat), 1 ≤ k →
      (∀ L, InPAdaptiveNP A (k + 1) L → InPAdaptiveNP A k L) →
      (∀ r ≥ 2 ^ k, ∀ L, InBH A r L → InBH A (2 ^ k) L) ∧
      (∀ j : Nat, ∀ L, InPAdaptiveNP A j L → InPAdaptiveNP A k L)) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    ¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x) :=
  ⟨beigel91_exists_oracle_strict_query_hierarchy,
   fun _ _ hk hcoll =>
     let h := beigel91_query_collapse_implies_bh_collapse hk hcoll
     ⟨h.2.1, h.2.2⟩,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 5: Master Beigel (1991) Atlas and Grand Barrier Companion -/

/-- **Master Beigel (1991) Atlas (`beigel91_atlas`):** unites
1. Exact adaptive–parallel equivalence for all `k` (`P^{NP^A[k]} = P^{NP^A_{||}[2^k - 1]}`)
   and logarithmic–parallel collapse (`P^{NP^A[O(log n)]} = P^{NP^A_{||}}`);
2. Mind-change characterization (`P^{NP^A_{||}[m]} = MindChange_m(NP^A)`), exact Boolean
   hierarchy interleaving (`BH_{2^k - 1} ⊆ P^{NP[k]} ⊆ BH_{2^k} ∩ co-BH_{2^k}`), and
   upward collapse (`P^{NP[k]} = P^{NP[k + 1]} ⇒ BH` collapses);
3. Simultaneous relativized oracle separation of `BH`, `P^{NP_{||}[m]}`, and `P^{NP[k]}`
   together with `2^k - 1` vs. `2^k` parity sharpness and exhaustive `decide` witnesses over
   all `256` truth tables on `{0, 1}^3`;
4. Five live repository bridges (`FiniteAutomata`, `ComputablePeanoProof`,
   `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and `GrandBarrierSynthesis`). -/
theorem beigel91_atlas :
    -- (1) Exact adaptive–parallel equivalence for all k and O(log n) ↔ poly:
    ((∀ (A : Oracle) (k : Nat) (L : Lang),
        InPAdaptiveNP A k L ↔ InPParallelNP A (2 ^ k - 1) L) ∧
     (∀ (A : Oracle) (L : Lang),
        InPAdaptiveLogNP A L ↔ InPParallelPolyNP A L)) ∧
    -- (2) Mind-change equivalence, BH interleaving, and upward collapse:
    ((∀ (A : Oracle) (m : Nat) (L : Lang), InPParallelNP A m L ↔ InMindChangeNP A m L) ∧
     (∀ (A : Oracle) (k : Nat) (L : Lang),
        (InBH A (2 ^ k - 1) L → InPAdaptiveNP A k L) ∧
        (InCoBH A (2 ^ k - 1) L → InPAdaptiveNP A k L) ∧
        (InPAdaptiveNP A k L → InBH A (2 ^ k) L ∧ InCoBH A (2 ^ k) L)) ∧
     (∀ (A : Oracle) (k : Nat), 1 ≤ k →
        (∀ L, InPAdaptiveNP A (k + 1) L → InPAdaptiveNP A k L) →
        (∀ L, InBH A (2 ^ k) L → InCoBH A (2 ^ k) L) ∧
        (∀ r ≥ 2 ^ k, ∀ L, InBH A r L → InBH A (2 ^ k) L) ∧
        (∀ j : Nat, ∀ L, InPAdaptiveNP A j L → InPAdaptiveNP A k L))) ∧
    -- (3) Simultaneous relativized oracle separation, sharpness, and exhaustive decide witnesses:
    ((∃ A : Oracle,
        (∀ m ≥ 1, ∃ L : Lang, InBH A (m + 1) L ∧ ¬ InBH A m L) ∧
        (∀ m ≥ 1, ∃ L : Lang, InPParallelNP A (m + 1) L ∧ ¬ InPParallelNP A m L) ∧
        (∀ k ≥ 1, ∃ L : Lang, InPAdaptiveNP A (k + 1) L ∧ ¬ InPAdaptiveNP A k L)) ∧
     (∀ k : Nat,
        maxChainAlt (parityVec (2 ^ k)) (fun _ => true) = 2 ^ k ∧
        2 ^ k - 1 < maxChainAlt (parityVec (2 ^ k)) (fun _ => true) ∧
        ∀ r ≤ 2 ^ k, ∃ v : BinVec (2 ^ k), maxChainAlt (parityVec (2 ^ k)) v = r) ∧
     ((∀ (tt : Fin 256) (idx : Fin 8), maxChainAlt3 tt idx ≤ 3) ∧
      (∀ (tt : Fin 256) (idx : Fin 8),
        xor (Nat.testBit tt.val 0) (maxChainAlt3 tt idx % 2 == 1) = Nat.testBit tt.val idx.val) ∧
      (∀ (tt : Fin 256) (idx : Fin 8), adaptiveBinSearch2 tt idx = Nat.testBit tt.val idx.val) ∧
      (parity4AltAtAllOnes = 4 ∧ 3 < parity4AltAtAllOnes))) ∧
    -- (4) Five live repository bridges (strictly non-legacy conjuncts):
    ((∀ words : List Word,
        Language.IsRegular ({w | w ∈ words} : Language Bool) ∧
        InPBase (PNP.FiniteAutomata.decideWord words)) ∧
     PrimrecPred (fun p : Nat × Nat =>
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨beigel91_adaptive_iff_parallel_all_k, beigel91_log_adaptive_iff_poly_parallel⟩,
   ⟨beigel91_parallel_iff_mind_change, beigel91_bh_interleaving,
    fun _ _ hk hcoll => beigel91_query_collapse_implies_bh_collapse hk hcoll⟩,
   ⟨beigel91_simultaneous_relativized_hierarchy_separation,
    beigel91_parity_maxChainAlt_sharp,
    ⟨beigel91_decide_all_256_cube3_bound, beigel91_decide_all_256_cube3_parity,
     beigel91_decide_all_256_cube3_binsearch2, beigel91_decide_parity4_exceeds_3⟩⟩,
   ⟨fun words =>
      let h := finiteAutomata_decideWord_in_zero_queries words
      ⟨h.1, h.2.1⟩,
    PNP.ComputablePeanoProof.primrecPred_proof_peano,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Grand Barrier Companion (`beigel91_grand_barrier_companion`):** pairs Beigel's
adaptive–parallel bounded-query equivalence and relativized strict query hierarchy with the
relativization and four-barrier synthesis of `PNP.GrandBarrierSynthesis` under
`Entailment.Consistent Peano`. -/
theorem beigel91_grand_barrier_companion
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (A : Oracle) (k : Nat) (L : Lang),
      InPAdaptiveNP A k L ↔ InPParallelNP A (2 ^ k - 1) L) ∧
    (∃ A : Oracle, ∀ k ≥ 1, ∃ L : Lang,
      InPAdaptiveNP A (k + 1) L ∧ ¬ InPAdaptiveNP A k L) ∧
    ((¬ SATCertificate.InP SATCertificate.satWord) ↔
      (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1) :=
  ⟨beigel91_adaptive_iff_parallel_all_k,
   beigel91_exists_oracle_strict_query_hierarchy,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.1⟩⟩

end PNP.BoundedQueriesBHBeigel91Atlas
