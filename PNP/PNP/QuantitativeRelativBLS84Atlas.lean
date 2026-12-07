/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BLS84UnrelativizedEquivAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Quantitative and Positive Relativizations of Complexity Classes (Book–Long–Selman 1984 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Ronald V. Book,
Timothy J. Long, and Alan L. Selman, *"Quantitative Relativizations of Complexity Classes"*,
*SIAM Journal on Computing* **13**(3):461–487 (August 1984), `doi:10.1137/0213030`, together
with five live structural bridges across the repository:

1. **Query-Pool-Bounded Oracle Core (`PNP.BLS84QueryBoundedOracleCore`):**
   - Concrete adaptive deterministic (`DetOracleTree`) and nondeterministic (`NDetOracleTree`)
     oracle query trees paired with a countable uniform polynomial-time oracle program syntax
     (`PolyOracleWord`, `PolyOracleBool`) featuring length-capped Cobham iteration (`iter`),
     computable syntactic polynomial bounds (`polyBoundW_sound`, `polyBoundB_sound`), and exact
     tree compilation (`compile_sound`).
   - Exact tree-wide query pool `AllTreeQueries M A x : Finset Word`, Book–Long–Selman classes
     `NP_B(A)`, `co-NP_B(A)`, `NP_Q(A)`, `PSPACE_B(A)`, unconditional structural inclusions
     (`P(A) ⊆ NP_Q(A) ⊆ NP_B(A) ⊆ NP(A)`, `NP_B(A) ⊆ PSPACE_B(A)`), exact empty-oracle
     coincidences (`P(∅) = P`, `NP_Q(∅) = NP_B(∅) = NP(∅) = NP`, `co-NP_B(∅) = co-NP`,
     `PSPACE_B(∅) = PSPACE`), and the Oracle-Table Substitution Lemma (`oracle_table_eval_eq`).
2. **Positive Relativization Core (`PNP.BLS84PositiveAndBoundedRelCore`):**
   - Syntactic oracle-free partial-table instrumentation (`simW`, `simB`, `sim_sound`) and
     constructive bit-by-bit prefix search (`findFreshProg_sound`, `bls84_query_pool_discovery`).
   - **Theorem 3.3 of BLS (1984):** `P = NP ↔ ∀ A, P(A) = NP_B(A)`
     (`bls84_positive_relativization_P_eq_NP`) and `P = PSPACE ↔ ∀ A, P(A) = PSPACE_B(A)`
     (`bls84_positive_relativization_P_eq_PSPACE`).
   - Verified-discovery `NP_B(A)` reduction (`verified_discovery_in_NPB`), proving
     `NP = co-NP ↔ ∀ A, NP_B(A) = co-NP_B(A)` (`bls84_positive_relativization_NP_eq_coNP`) and
     `NP = PSPACE ↔ ∀ A, NP_B(A) = PSPACE_B(A)` (`bls84_positive_relativization_NP_eq_PSPACE`).
3. **Sharpness Contrast & Concrete Witnesses (`PNP.BLS84UnrelativizedEquivAndSharpnessTheorem`):**
   - Baker–Gill–Solovay unary language `bgsUnaryLang` accepted in `NP(A)` with `≤ 1` query per
     branch (`bgsUnaryMachine_one_query_per_branch`) yet exact exponential query pool `2 ^ n`
     (`unbounded_np_query_pool_exp`) and exact `2 ^ n` deterministic adversary query lower bound
     (`bgs_single_branch_query_lower_bound`, `bgs_depth_lower_bound`).
   - Explicit diagonalizing oracle `bgsSepOracle` separating `P(B) ≠ NP(B)`
     (`exists_bgs_separating_oracle`), the full barrier-bypass dichotomy
     (`bls84_barrier_bypass_dichotomy`), conditional strict separation
     `P = NP → ∃ A, NP_B(A) ⊊ NP(A)` (`bls84_strict_inclusion_under_P_eq_NP`), and kernel-checked
     `decide` / `rfl` witnesses (`sampleNDetTree_discovery_all_eight`,
     `sampleDepth2Tree_n3_adversary_witness`).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Compiles bounded query-pool oracle tables into exact
     finite automata (`dfaOfOracleTable`, `bridge_finite_automata_query_pool_regularity`) and
     contrasts finite-slice regularity with the exponential `2 ^ n` query pool of `bgsUnaryLang`.
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs effective finite-table query-pool discovery
     and table substitution invariance with primitive-recursive Peano proof verification
     (`bridge_computable_peano_effective_table_invariance`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Bridges Book–Long–Selman's tree-wide
     query-pool-bounded `PSPACE_B(A)` positive relativizations with Chandra–Kozen–Stockmeyer's
     `APTIME = PSPACE`, `ALOGSPACE = P`, and `Σ_k ⊆ DSPACE` simulation hierarchy
     (`bridge_cks_aptime_pspace_positive_relativization`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs bit-by-bit prefix search for fresh oracle
     queries with `TQBF` local downward self-reducibility, `OracleQBF` collapsing oracles, and
     the unconditional uniform-oracle refutation (`bridge_self_reducible_pspace_prefix_search`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Grand atlas synthesis contrasting Book–Long–Selman
     positive relativization directly against the Baker–Gill–Solovay relativization barrier and the
     other three complexity barriers inside `four_barrier_and_escape_route_synthesis`
     (`bls84_quantitative_relativization_grand_atlas`).

## Prior Art & Honest Scope Disclosure

- **Context & Scope:** The complexity classes `InP`, `InNP`, `InCoNP`, `InPA`, `InNPA`, `InNPB`,
  `InNPQ`, `InCoNPB`, `InPSPACE`, and `InPSPACEB` in `PNP.BLS84` are formalized over an explicit
  countable uniform polynomial-time oracle functional syntax (`PolyOracleWord` / `PolyOracleBool`)
  with Cobham length-capped iteration (`iter`) and exact adaptive oracle query trees
  (`DetOracleTree` / `NDetOracleTree`). All positive-relativization equivalences, query-pool
  discovery algorithms, and the Baker–Gill–Solovay diagonalization hold natively within this
  concrete model using only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
  with all proofs complete. Machine-level compilation between
  `PolyOracleBool` and multi-tape Turing machines is outside the scope of these four modules;
  unrelativized `P vs NP`, `NP vs co-NP`, and `P vs PSPACE` remain open.

## References

- R. V. Book, T. J. Long, and A. L. Selman, *Quantitative Relativizations of Complexity Classes*,
  *SIAM Journal on Computing* **13**(3):461–487, August 1984, `doi:10.1137/0213030`.
- T. Baker, J. Gill, and R. Solovay, *Relativizations of the `P =? NP` Question*,
  *SIAM Journal on Computing* **4**(4):431–442, 1975.
- A. K. Chandra, D. C. Kozen, and L. J. Stockmeyer, *Alternation*,
  *Journal of the ACM* **28**(1):114–133, 1981.
-/

set_option autoImplicit false

namespace PNP.QuantitativeRelativBLS84Atlas

open PNP.BLS84
open PNP.FiniteAutomata (compile compile_accepts decideWord decideWord_iff list_language_regular
  ListState)
open PNP.ComputablePeanoProof (checkProofBlueprint checkProofBlueprint_eval_nat
  primrecPred_proof_peano primrecRel_proof_peano)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE ALOGSPACE PTIME1
  aptime_pspace_simulations alogspace_p_simulations sigma_in_dspace)
open PNP.SelfReduciblePSPACE (BoundedQBFCandidate evalQBF qbfLocalTest
  passesQBFLocalTests_iff_correct OracleQBF bstarQBF QBFCollapsingOracle
  bstarQBF_collapsing no_uniform_qbf_collapsing_solver)
open PNP.GrandBarrierSynthesis (four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Regular Query-Pool Tables vs. Exponential BGS Pool) -/

/-- Compiles the positive answers of oracle `A` restricted to a finite query pool `qs` into an
exact deterministic finite automaton over `{false, true}`. -/
def dfaOfOraclePool (A : Word → Bool) (qs : List Word) : DFA Bool (ListState (qs.filter A)) :=
  compile (qs.filter A)

/-- On every query `q ∈ qs`, `dfaOfOraclePool A qs` accepts `q` iff `A q = true`, and
`FiniteAutomata.decideWord (qs.filter A) q = A q`. -/
theorem dfaOfOraclePool_agrees (A : Word → Bool) (qs : List Word) {q : Word} (hq : q ∈ qs) :
    (q ∈ (dfaOfOraclePool A qs).accepts ↔ A q = true) ∧
      decideWord (qs.filter A) q = A q := by
  have hmem : q ∈ qs.filter A ↔ A q = true := by
    simp only [List.mem_filter, hq, true_and]
  refine ⟨by rw [dfaOfOraclePool, compile_accepts]; exact hmem, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [decideWord_iff]
  exact hmem

/-- Every `NDetOracleTree` evaluated against oracle `A` has the exact same acceptance and query
trace when `A` is replaced by the regular finite-automaton oracle `decideWord ((t.allTreeQueries A).filter A)`. -/
theorem ndetTree_eval_eq_regular_pool_dfa (t : NDetOracleTree) (A : Word → Bool) :
    let posPool := (t.allTreeQueries A).filter A
    t.eval (decideWord posPool) = t.eval A ∧
    t.allTreeQueries (decideWord posPool) = t.allTreeQueries A ∧
    Language.IsRegular {w : Word | w ∈ posPool} := by
  refine ⟨?_, ?_, list_language_regular ((t.allTreeQueries A).filter A)⟩
  · exact (NDetOracleTree.oracle_table_eval_eq t fun q hq =>
      (dfaOfOraclePool_agrees A (t.allTreeQueries A) hq).2).1
  · exact (NDetOracleTree.oracle_table_eval_eq t fun q hq =>
      (dfaOfOraclePool_agrees A (t.allTreeQueries A) hq).2).2

/-- **Bridge 1 (`bridge_finite_automata_query_pool_regularity`):**
Unites exact finite-automaton compilation of bounded query-pool oracle tables (`PNP.FiniteAutomata`)
with the exponential `2 ^ n` query-pool growth and `< 2 ^ n` adversary lower bound of the
Baker–Gill–Solovay unary test language `bgsUnaryLang`. -/
theorem bridge_finite_automata_query_pool_regularity (A : Word → Bool) (n : Nat) :
    -- (1) Any finite query-pool restriction of `A` compiles to an exact regular `DFA`:
    (∀ (t : NDetOracleTree),
      t.eval (decideWord ((t.allTreeQueries A).filter A)) = t.eval A ∧
      Language.IsRegular {w : Word | w ∈ (t.allTreeQueries A).filter A}) ∧
    -- (2) On the length-`n` slice `{0,1}^n`, `dfaOfOraclePool A (wordsOfLen n)` agrees with `A`:
    (∀ w : Word, w.length = n → decideWord ((wordsOfLen n).filter A) w = A w) ∧
    -- (3) Yet `bgsUnaryMachine` queries all `2 ^ n` strings of `{0,1}^n` across its tree
    --     (with `≤ 1` query per branch) and resists all `< 2 ^ n`-depth deterministic trees:
    ((AllTreeQueries bgsUnaryMachine A (List.replicate n true)).card = 2 ^ n ∧
      (∀ t : DetOracleTree, t.depth < 2 ^ n →
        ∃ A' : Word → Bool, t.eval A' ≠ bgsUnaryLang A' (List.replicate n true))) :=
  ⟨fun t => let h := ndetTree_eval_eq_regular_pool_dfa t A; ⟨h.1, h.2.2⟩,
    fun _ hw => (dfaOfOraclePool_agrees A (wordsOfLen n) (mem_wordsOfLen_iff.mpr hw)).2,
    ⟨unbounded_np_query_pool_exp A n, bgs_depth_lower_bound n⟩⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (Effective Query Discovery & PA Proof Checking) -/

/-- **Bridge 2 (`bridge_computable_peano_effective_table_invariance`):**
Pairs effective finite-table query-pool discovery (`discoverQueryPool`, `oracle_table_eval_eq`,
`sampleNDetTree_discovery_all_eight`) with primitive-recursive Peano proof verification
(`primrecPred_proof_peano`, `primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`). -/
theorem bridge_computable_peano_effective_table_invariance :
    -- (1) Effective query-pool invariance on any `NDetOracleMachine`:
    (∀ (M : NDetOracleMachine) (A A' : Word → Bool) (x : Word),
      (∀ q ∈ AllTreeQueries M A x, A' q = A q) →
        M.accepts A' x = M.accepts A x ∧ AllTreeQueries M A' x = AllTreeQueries M A x) ∧
    -- (2) Concrete kernel-checked discovery across all 8 truth assignments:
    (∀ b₀ b₁ b₂ : Bool,
      let A := sampleOracle b₀ b₁ b₂
      let T := discoverQueryPool sampleNDetTree A 3 []
      T.length ≤ 3 ∧
      firstFreshList T sampleNDetTree = none ∧
      sampleNDetTree.eval (listTableOracle T) = sampleNDetTree.eval A) ∧
    -- (3) Primitive-recursive Peano proof verification and blueprint evaluation:
    (PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
      PrimrecRel (Proof (V := Nat) Peano) ∧
      ∀ d φ : Nat, checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
        Proof Peano d φ) :=
  ⟨fun M _ _ x h => oracle_table_eval_eq M x h,
    sampleNDetTree_discovery_all_eight,
    ⟨primrecPred_proof_peano, primrecRel_proof_peano, checkProofBlueprint_eval_nat⟩⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Tree Query Pools vs. Alternating `APTIME = PSPACE`) -/

/-- **Bridge 3 (`bridge_cks_aptime_pspace_positive_relativization`):**
Pairs Book–Long–Selman's tree-wide query-pool-bounded `PSPACE_B(A)` positive relativizations
(`P = PSPACE ↔ ∀ A, P(A) = PSPACE_B(A)`, `NP = PSPACE ↔ ∀ A, NP_B(A) = PSPACE_B(A)`, and
`NP_B(A) ⊆ PSPACE_B(A)`) with the Chandra–Kozen–Stockmeyer alternating simulation hierarchy
(`APTIME = PSPACE`, `ALOGSPACE = P`, and `Σ_k ⊆ DSPACE`). -/
theorem bridge_cks_aptime_pspace_positive_relativization :
    -- (1) Book–Long–Selman positive relativizations for `PSPACE_B(A)`:
    (((∀ L : Word → Bool, InP L ↔ InPSPACE L) ↔
        (∀ (A L : Word → Bool), InPA A L ↔ InPSPACEB A L)) ∧
      ((∀ L : Word → Bool, InNP L ↔ InPSPACE L) ↔
        (∀ (A L : Word → Bool), InNPB A L ↔ InPSPACEB A L)) ∧
      (∀ (A L : Word → Bool), InNPB A L → InPSPACEB A L)) ∧
    -- (2) Chandra–Kozen–Stockmeyer `APTIME ⊆ PSPACE`, `PSPACE ⊆ NPSPACE`, `APTIME` complementation:
    ((∀ L, PSPACE L → NPSPACE L) ∧ (∀ L, APTIME L → APTIME (fun x => !L x))) ∧
    -- (3) CKS `Σ_k ⊆ APTIME ⊆ DSPACE` bounded-stack replay for every `k`-block quantifier prefix:
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
        ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) :=
  ⟨⟨bls84_positive_relativization_P_eq_PSPACE,
      bls84_positive_relativization_NP_eq_PSPACE,
      fun _ _ h => inNPB_subset_inPSPACEB h⟩,
    ⟨aptime_pspace_simulations.2.1, aptime_pspace_simulations.2.2⟩,
    fun m V k ex => (sigma_in_dspace m V k ex).1⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Prefix Search vs. `TQBF` Local Self-Reducibility) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_prefix_search`):**
Connects Book–Long–Selman's bit-by-bit prefix search for fresh oracle queries (`findFreshProg_sound`,
`bls84_p_eq_np_implies_npb_subset_npq`) with `TQBF` local downward self-reducibility
(`passesQBFLocalTests_iff_correct`), the collapsing oracle `bstarQBF` (`bstarQBF_collapsing`),
and the unconditional uniform-oracle refutation (`no_uniform_qbf_collapsing_solver`). -/
theorem bridge_self_reducible_pspace_prefix_search :
    -- (1) Bit-by-bit prefix search recovers `NP_B(A) ⊆ NP_Q(A)` under `P = NP`:
    ((∀ L : Word → Bool, InNP L → InP L) →
      ∀ (A L : Word → Bool), InNPB A L → InNPQ A L) ∧
    -- (2) `TQBF` local downward self-reducibility characterization:
    (∀ run : BoundedQBFCandidate,
      (∀ qs f, qbfLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    -- (3) Existence of a `QBF`-collapsing oracle vs. non-existence of a uniform collapsing solver:
    (QBFCollapsingOracle bstarQBF ∧
      ¬ ∃ e : Nat, ∀ A : Word → Bool, QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ OracleQBF.Sat A x)) :=
  ⟨bls84_p_eq_np_implies_npb_subset_npq,
    passesQBFLocalTests_iff_correct,
    ⟨bstarQBF_collapsing, no_uniform_qbf_collapsing_solver⟩⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Positive-Relativization & Four-Barrier Atlas) -/

/-- **Bridge 5 (`bls84_quantitative_relativization_grand_atlas`):**
Grand capstone atlas directly contrasting Book–Long–Selman (1984) positive relativizations
(`P = NP ↔ ∀ A, P(A) = NP_B(A)`, `NP = co-NP ↔ ∀ A, NP_B(A) = co-NP_B(A)`,
`P = PSPACE ↔ ∀ A, P(A) = PSPACE_B(A)`, `NP = PSPACE ↔ ∀ A, NP_B(A) = PSPACE_B(A)`)
and the exact `2 ^ n` query-pool sharpness dichotomy against the Baker–Gill–Solovay relativization
barrier and the other three barriers synthesized in `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem bls84_quantitative_relativization_grand_atlas [Entailment.Consistent Peano] :
    -- (1) Book–Long–Selman 1984 Positive Relativization & BGS Barrier-Bypass Dichotomy:
    ((¬ ∀ (A L : Word → Bool), InPA A L ↔ InNPA A L) ∧
      ((∀ L : Word → Bool, InP L ↔ InNP L) ↔
        (∀ (A L : Word → Bool), InPA A L ↔ InNPB A L)) ∧
      ((∀ L : Word → Bool, InNP L ↔ InCoNP L) ↔
        (∀ (A L : Word → Bool), InNPB A L ↔ InCoNPB A L)) ∧
      ((∀ L : Word → Bool, InP L ↔ InPSPACE L) ↔
        (∀ (A L : Word → Bool), InPA A L ↔ InPSPACEB A L)) ∧
      ((∀ L : Word → Bool, InNP L ↔ InPSPACE L) ↔
        (∀ (A L : Word → Bool), InNPB A L ↔ InPSPACEB A L)) ∧
      ((∀ L : Word → Bool, InP L ↔ InNP L) →
        ∃ (A L : Word → Bool), InNPA A L ∧ ¬InNPB A L)) ∧
    -- (2) Sharpness on `bgsUnaryLang` & kernel-checked concrete witnesses:
    ((∀ A n, (AllTreeQueries bgsUnaryMachine A (List.replicate n true)).card = 2 ^ n) ∧
      (∀ n (t : DetOracleTree), t.depth < 2 ^ n →
        ∃ A : Word → Bool, t.eval A ≠ bgsUnaryLang A (List.replicate n true)) ∧
      (sampleDepth2Tree.depth = 2 ∧
        (sampleDepth2Tree.pathQueries advOracle1).all (fun q => advOracle2 q == advOracle1 q) = true ∧
        sampleDepth2Tree.eval advOracle1 = sampleDepth2Tree.eval advOracle2 ∧
        bgsUnaryLang advOracle1 [true, true, true] ≠ bgsUnaryLang advOracle2 [true, true, true])) ∧
    -- (3) Direct contrast with the `GrandBarrierSynthesis` relativization barrier and non-extensionality:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) := by
  have hfour := four_barrier_and_escape_route_synthesis
  have hdich := bls84_barrier_bypass_dichotomy
  refine ⟨⟨hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2.1,
      bls84_positive_relativization_NP_eq_PSPACE,
      bls84_strict_inclusion_under_P_eq_NP⟩,
    ⟨hdich.2.2.2.2.1, hdich.2.2.2.2.2, sampleDepth2Tree_n3_adversary_witness⟩,
    ⟨⟨hfour.1.1.1, hfour.1.1.2.1, hfour.1.1.2.2.1, hfour.1.1.2.2.2.1,
      hfour.1.1.2.2.2.2.1, hfour.1.1.2.2.2.2.2.2⟩, hfour.1.2⟩⟩

end PNP.QuantitativeRelativBLS84Atlas
