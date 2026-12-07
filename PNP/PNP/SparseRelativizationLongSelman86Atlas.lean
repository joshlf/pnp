/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LS86TallyRelAndSparseSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Long–Selman (1986) Sparse-Oracle Positive Relativization Atlas

This module integrates the sparse-oracle and tally-oracle positive relativization theorems of
Timothy J. Long and Alan L. Selman, *"Relativizing complexity classes with sparse oracles"*,
*Journal of the ACM* **33**(3):618–627 (July 1986), `doi:10.1145/5925.5938`, into the public
`PNP` complexity-theory atlas via five structural bridges:

1. **Finite Automata (`PNP.FiniteAutomata`):** Every finite word-list language
   `FiniteAutomata.decideWord ws` is regular, polynomially sparse (`census ≤ ws.length`), and lies
   in `InP emptyOracle`, hence in `InP S ⊆ InSigmaP k S ∩ InPiP k S` invariantly across all sparse
   and tally oracles `S`. Conversely, for any oracle `S` and length cutoff `m`, the compiled DFA
   `FiniteAutomata.compile (oracleTable S m)` recognizes `{w | |w| ≤ m ∧ S w = true}` with
   polynomially many accepted words whenever `S` is sparse.
2. **Computable Peano Proof Checking (`PNP.ComputablePeanoProof`):** Pairs unrelativized
   `EvalTable` compilation (`eval_substTable_eq`, `evalTable_mem_unrel_SigmaP`,
   `evalTable_mem_unrel_PiP`) and deterministic tally-table reconstruction (`evalW_tallyTableProg`)
   with primitive-recursive Peano proof checking (`checkProofPeanoNat_iff`,
   `primrecPred_proof_peano`, `checkProofBlueprint_eval_nat`).
3. **Alternating Time/Space Hierarchy (`PNP.CKSAPTimeEqPSPACETheorem`):** Unites Long–Selman's
   sparse `PH` collapse (`long_selman_sparse_ph_collapse_iff`) and tally `P = APTIME` positive
   relativization (`long_selman_tally_P_eq_APTIME_iff`) with Chandra–Kozen–Stockmeyer alternating
   time/space simulations (`aptime_pspace_simulations`, `apspace_exptime_simulations`,
   `alogspace_p_simulations`, and bounded-alternation `sigma_in_dspace`).
4. **Sparse-Table Guessing vs. `TQBF` Self-Reducibility (`PNP.SelfReduciblePSPACE`):** Contrasts
   Long–Selman's `Π_1^P(S)` sparse-table completeness verification (`goodTableBool_pairWord_iff`,
   `goodTableBool_inPiP1`, `evalTable_mem_unrel_PiP`) with `TQBF` local downward self-reducibility
   (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`, `decodeQBF_encodeQBF`).
5. **Grand Barrier & Constructive Separation Synthesis (`PNP.GrandBarrierSynthesis`):** Unites
   Long–Selman 1986 sparse positive relativization (`k ≥ 2`), tally positive relativization
   (`k = 1`), and sparse Baker–Gill–Solovay `P(S) ≠ NP(S)` sharpness with choice-free active-
   variable SAT equivalence, Shannon's non-uniform circuit lower bound, and the four-barrier
   synthesis (relativization, natural proofs, indirect diagonalization, and Williams/meta-complexity
   frontiers).

## Scope Note

This atlas proves exact positive-relativization equivalences, unconditional sparse BGS sharpness,
and structural bridges; unrelativized `P =? NP`, `NP =? co-NP`, and `PH` collapse remain open.
-/

set_option autoImplicit false

namespace PNP.SparseRelativizationLongSelman86Atlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore
open PNP.ConstructiveKarpLipton (emptyOracle)
open PNP.OracleComplexityClasses (pairWord)
open PNP.LS86SparseTableOraclePHCore hiding Word
open PNP.LS86SparsePHCollapseRelCore
open PNP.LS86TallyRelAndSparseSharpnessTheorem

/-- Alias for binary words `List Bool` used across the atlas bridges. -/
abbrev Word := PNP.LS86SparseTableOraclePHCore.Word

/-! ## Bridge 1: Finite Automata and Oracle-Invariant Regular Languages (`PNP.FiniteAutomata`) -/

/-- Every finite-list DFA language `FiniteAutomata.decideWord ws` has slice census at most
`ws.length` at every input length `n`. -/
theorem census_decideWord_le (ws : List Word) (n : Nat) :
    census (PNP.FiniteAutomata.decideWord ws) n ≤ ws.length := by
  have hsub : ∀ w ∈ sliceWords (PNP.FiniteAutomata.decideWord ws) n, w ∈ ws := by
    intro w hw
    have hacc := ((mem_sliceWords_iff (PNP.FiniteAutomata.decideWord ws) n w).mp hw).2
    exact (PNP.FiniteAutomata.decideWord_iff ws w).mp hacc
  have hnd : (sliceWords (PNP.FiniteAutomata.decideWord ws) n).Nodup :=
    (PNP.ConstructiveKarpLipton.wordsOfLen_nodup n).filter _
  have hcard :
      (sliceWords (PNP.FiniteAutomata.decideWord ws) n).toFinset.card ≤ ws.toFinset.card := by
    apply Finset.card_le_card
    intro w hw
    exact List.mem_toFinset.mpr (hsub w (List.mem_toFinset.mp hw))
  rw [List.toFinset_card_of_nodup hnd] at hcard
  exact le_trans hcard (List.toFinset_card_le ws)

/-- Every finite-list DFA language `FiniteAutomata.decideWord ws` is sparse (bounded by the
constant `ws.length` at every length). -/
theorem finite_list_language_isSparse (ws : List Word) :
    IsSparse (PNP.FiniteAutomata.decideWord ws) :=
  ⟨PolyBound.const ws.length, fun n => by
    simpa [PolyBound.eval_const] using census_decideWord_le ws n⟩

/-- Concrete query-free `OracleBoolProg` deciding membership in a fixed finite word list `ws`. -/
def finiteListProg : List Word → OracleBoolProg
  | [] => .bConst false
  | w :: ws => .bOr (.bEq .id (.const w)) (finiteListProg ws)

/-- `finiteListProg ws` agrees with `FiniteAutomata.decideWord ws` under every oracle `S`. -/
theorem evalB_finiteListProg (ws : List Word) (S : Oracle) (x : Word) :
    evalB (finiteListProg ws) S x = PNP.FiniteAutomata.decideWord ws x := by
  induction ws with
  | nil =>
      apply Bool.eq_iff_iff.mpr
      simp [finiteListProg, evalB, PNP.FiniteAutomata.decideWord_iff]
  | cons w rest ih =>
      apply Bool.eq_iff_iff.mpr
      simp only [finiteListProg, evalB, evalW, Bool.or_eq_true, beq_iff_eq, ih,
        PNP.FiniteAutomata.decideWord_iff, List.mem_cons]

/-- Every finite-list DFA language `FiniteAutomata.decideWord ws` lies in `InP S`, `InSigmaP k S`,
and `InPiP k S` invariantly across every oracle `S` and every alternation level `k`. -/
theorem finite_list_language_in_oracle_hierarchy (ws : List Word) (S : Oracle) (k : Nat) :
    InP S (PNP.FiniteAutomata.decideWord ws) ∧
    InSigmaP k S (PNP.FiniteAutomata.decideWord ws) ∧
    InPiP k S (PNP.FiniteAutomata.decideWord ws) := by
  have hP : InP S (PNP.FiniteAutomata.decideWord ws) :=
    ⟨finiteListProg ws, evalB_finiteListProg ws S⟩
  exact ⟨hP, inP_subset_inSigmaP hP, inP_subset_inPiP hP⟩

/-- **Bridge 1 — Finite Automata & Oracle-Invariant Regular Languages (`PNP.FiniteAutomata`):**
1. Every finite word list `ws` defines a regular, sparse language in `InP S ⊆ InSigmaP k S ∩ InPiP k S`
   for every oracle `S` and every level `k`.
2. For any oracle `S` and cutoff `m`, the compiled DFA `FiniteAutomata.compile (oracleTable S m)`
   accepts exactly `{w | |w| ≤ m ∧ S w = true}`.
3. Whenever `S` is sparse, the DFA word table `oracleTable S m` has polynomial cardinality in `m`. -/
theorem ls86_finite_automata_oracle_invariance_bridge :
    (∀ (ws : List Word) (S : Oracle) (k : Nat),
      Language.IsRegular ({w | w ∈ ws} : Language Bool) ∧
      IsSparse (PNP.FiniteAutomata.decideWord ws) ∧
      InP S (PNP.FiniteAutomata.decideWord ws) ∧
      InSigmaP k S (PNP.FiniteAutomata.decideWord ws) ∧
      InPiP k S (PNP.FiniteAutomata.decideWord ws)) ∧
    (∀ (S : Oracle) (m : Nat) (w : Word),
      w ∈ (PNP.FiniteAutomata.compile (oracleTable S m)).accepts ↔
        w.length ≤ m ∧ S w = true) ∧
    (∀ S : Oracle, IsSparse S →
      ∃ pb : PolyBound, ∀ m : Nat,
        (oracleTable S m).length ≤ pb.eval m ∧
        ∀ w : Word,
          PNP.FiniteAutomata.decideWord (oracleTable S m) w = true ↔
            w.length ≤ m ∧ S w = true) := by
  refine ⟨fun ws S k => ?_, fun S m w => ?_, fun S hS => ?_⟩
  · rcases finite_list_language_in_oracle_hierarchy ws S k with ⟨hP, hSig, hPi⟩
    exact ⟨PNP.FiniteAutomata.list_language_regular ws, finite_list_language_isSparse ws,
      hP, hSig, hPi⟩
  · exact (PNP.FiniteAutomata.compile_accepts (oracleTable S m) w).trans (mem_oracleTable_iff S m w)
  · rcases oracleTable_length_poly_of_sparse hS with ⟨pb, hpb⟩
    exact ⟨pb, fun m => ⟨hpb m, fun w =>
      (PNP.FiniteAutomata.decideWord_iff (oracleTable S m) w).trans (mem_oracleTable_iff S m w)⟩⟩

/-! ## Bridge 2: Computable Peano Proof Checking (`PNP.ComputablePeanoProof`) -/

/-- **Bridge 2 — Unrelativized `EvalTable` Compilation & Computable Peano Proof Checking:**
Pairs Long–Selman's syntactic query-free table substitution (`eval_substTable_eq`), unrelativized
`EvalTable` compilation (`evalTable_mem_unrel_PiP`), and deterministic tally-table reconstruction
(`evalW_tallyTableProg`) with primitive-recursive Peano proof checking (`checkProofPeanoNat_iff`,
`primrecPred_proof_peano`, and `checkProofBlueprint_eval_nat`). -/
theorem ls86_evalTable_and_peano_proof_bridge :
    (∀ (p : OracleBoolProg) (A : Oracle) (x : Word) (T : List Word),
      tableExact A ((qBoundB p).eval x.length) T →
      evalB (substTableB p) emptyOracle (pairWord x (encodeWordList T)) = evalB p A x) ∧
    (∀ (k : Nat) (S : Oracle) (L : Word → Bool), InPiP k S L →
      ∃ (qb : PolyBound) (E : Word → Bool),
        InPiP k emptyOracle E ∧ IsEvalTable S L qb E) ∧
    (∀ (qb : PolyBound) (T : Oracle) (x : Word),
      evalW (tallyTableProg qb) T x = encodeWordList (tallyTable T (qb.eval x.length))) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔ Proof Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
        Proof Peano d φ) :=
  ⟨eval_substTable_eq,
   fun _ _ _ h => evalTable_mem_unrel_PiP h,
   evalW_tallyTableProg,
   PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat⟩

/-! ## Bridge 3: Alternating Time/Space Hierarchy (`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- **Bridge 3 — Long–Selman Sparse/Tally Relativization & CKS Alternating Hierarchy:**
Pairs Long–Selman's sparse `PH` collapse (`k ≥ 2`), tally `P = APTIME` positive relativization,
and tally `PH` collapse (`k ≥ 1`) with Chandra–Kozen–Stockmeyer alternating time/space
simulations (`PSPACE → NPSPACE`, `APTIME` complementation, and bounded-alternation `Σ_k` in
deterministic space via `sigma_in_dspace`). -/
theorem ls86_sparse_ph_and_cks_alternation_bridge :
    (∀ k : Nat, 2 ≤ k →
      ((∀ L : Word → Bool, InPH emptyOracle L → InSigmaP k emptyOracle L) ↔
        (∀ S : Oracle, IsSparse S →
          ∀ L : Word → Bool, InPH S L → InSigmaP k S L))) ∧
    ((∀ L : Word → Bool, InAPTime emptyOracle L → InP emptyOracle L) ↔
      (∀ T : Oracle, IsTally T → ∀ L : Word → Bool, InAPTime T L → InP T L)) ∧
    (∀ k : Nat, 1 ≤ k →
      ((∀ L : Word → Bool, InPH emptyOracle L → InSigmaP k emptyOracle L) ↔
        (∀ T : Oracle, IsTally T →
          ∀ L : Word → Bool, InPH T L → InSigmaP k T L))) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] =
          true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q,
        Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
          q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) := by
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations
  exact ⟨fun _ hk => long_selman_sparse_ph_collapse_iff hk,
    long_selman_tally_P_eq_APTIME_iff,
    fun _ hk => long_selman_tally_ph_collapse_iff hk,
    hcks.2.1,
    hcks.2.2,
    PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-- Companion bridge pairing Long–Selman's sparse `Σ_k^P = Π_k^P` positive relativization with the
full `CKSAPTimeEqPSPACETheorem.apspace_exptime_simulations` (`APSPACE` ↔ `EXPTIME`) and
`alogspace_p_simulations` (`ALOGSPACE` ↔ `P`) witnesses. -/
theorem ls86_apspace_exptime_and_alogspace_p_bridge :
    (∀ k : Nat, 2 ≤ k →
      ((∀ L : Word → Bool, InSigmaP k emptyOracle L ↔ InPiP k emptyOracle L) ↔
        (∀ S : Oracle, IsSparse S →
          ∀ L : Word → Bool, InSigmaP k S L ↔ InPiP k S L))) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : TapeATM Q Γ) (S : Nat → Nat) (b : Nat),
        PNP.CKSAPTimeEqPSPACETheorem.PolyBounded S ∧
        ∀ x : List Bool,
          (L x = true ↔ M.init ∈ labels (M.toATM x) (cfgSet x.length (S x.length))
              (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) ∧
          (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card ≤
            Fintype.card Q * ((x.length + 1) * (S x.length * (Fintype.card Γ + 1) ^ S x.length)) ∧
          fixpointTests (M.toATM x) (cfgSet x.length (S x.length)) ≤
            (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card *
              (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card * (b + 1)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : TapeATM Q Γ) (c b : Nat),
        ∀ x : List Bool,
          (L x = true ↔ M.init ∈ labels (M.toATM x)
              (cfgSet x.length (c * Nat.log 2 x.length + c))
              (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card) ∧
          (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card ≤
            Fintype.card Q * ((x.length + 1) * ((c * Nat.log 2 x.length + c) *
              ((Fintype.card Γ + 1) ^ c * (x.length + 1) ^ (c * Fintype.card Γ)))) ∧
          fixpointTests (M.toATM x) (cfgSet x.length (c * Nat.log 2 x.length + c)) ≤
            (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card *
              (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card * (b + 1)) :=
  ⟨fun _ hk => long_selman_sparse_sigma_eq_pi_iff hk,
   PNP.CKSAPTimeEqPSPACETheorem.apspace_exptime_simulations.1,
   PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.1⟩

/-! ## Bridge 4: Sparse-Table Guessing vs. `TQBF` Self-Reducibility (`PNP.SelfReduciblePSPACE`) -/

/-- **Bridge 4 — Sparse-Table Guessing & `TQBF` Downward Self-Reducibility:**
Contrasts Long–Selman's `Π_1^P(S)` sparse-table soundness/completeness verification
(`goodTableBool_pairWord_iff`, `goodTableBool_inPiP1`, `evalTable_mem_unrel_PiP`) with `TQBF`
local downward self-reducibility (`passesQBFLocalTests_iff_correct`,
`encodeQBF_restrict_length_lt`, and `decodeQBF_encodeQBF`). -/
theorem ls86_sparse_table_and_tqbf_self_reducibility_bridge :
    (∀ (S : Oracle) (qb : PolyBound) (x t : Word),
      goodTableBool S qb (pairWord x t) = true ↔
        ∃ T : List Word, t = encodeWordList T ∧ tableExact S (qb.eval x.length) T) ∧
    (∀ (S : Oracle) (qb : PolyBound), InPiP 1 S (goodTableBool S qb)) ∧
    (∀ (k : Nat) (S : Oracle) (L : Word → Bool), InPiP k S L →
      ∃ (qb : PolyBound) (E : Word → Bool),
        InPiP k emptyOracle E ∧ IsEvalTable S L qb E) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.decodeQBF (PNP.SelfReduciblePSPACE.encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨goodTableBool_pairWord_iff,
   goodTableBool_inPiP1,
   fun _ _ _ h => evalTable_mem_unrel_PiP h,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.decodeQBF_encodeQBF⟩

/-! ## Bridge 5: Grand Barrier & Constructive Separation Synthesis (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 — Long–Selman (1986) Grand Barrier & Constructive Separation Atlas Synthesis:**
Unites:
1. Long–Selman (1986) Sparse Positive Relativization (`k ≥ 2`: `Σ_k^P = Π_k^P` and `PH = Σ_k^P`
   transfer across all sparse oracles);
2. Long–Selman (1986) Tally Positive Relativization (`k = 1`: `P = NP`, `NP = co-NP`, and
   `P = APTIME` transfer across all tally oracles);
3. Sparse Baker–Gill–Solovay sharpness (`exists_sparse_oracle_separating_P_NP`: there exists a
   sparse oracle `S` with `census S n ≤ 1` separating `P(S) ≠ NP(S)`);
4. Choice-free active-variable SAT equivalence and constructive Shannon non-uniform circuit lower
   bound from `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`;
5. The four-barrier and escape-route synthesis from
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization vs. white-box
   non-extensionality, natural proofs vs. `firstHardTable` anti-largeness, indirect diagonalization
   quartic tableau ceiling, and Williams/meta-complexity frontiers). -/
theorem ls86_grand_barrier_atlas_synthesis [Entailment.Consistent Peano] :
    -- (1) Long–Selman 1986 sparse positive relativization (`k ≥ 2`):
    ((∀ k : Nat, 2 ≤ k →
        ((∀ L : Word → Bool, InSigmaP k emptyOracle L ↔ InPiP k emptyOracle L) ↔
          (∀ S : Oracle, IsSparse S →
            ∀ L : Word → Bool, InSigmaP k S L ↔ InPiP k S L))) ∧
      (∀ k : Nat, 2 ≤ k →
        ((∀ L : Word → Bool, InPH emptyOracle L → InSigmaP k emptyOracle L) ↔
          (∀ S : Oracle, IsSparse S →
            ∀ L : Word → Bool, InPH S L → InSigmaP k S L)))) ∧
    -- (2) Long–Selman 1986 tally positive relativization (`k = 1` and `APTIME`):
    (((∀ L : Word → Bool, InNP emptyOracle L → InP emptyOracle L) ↔
        (∀ T : Oracle, IsTally T → ∀ L : Word → Bool, InNP T L → InP T L)) ∧
      ((∀ L : Word → Bool, InNP emptyOracle L ↔ InCoNP emptyOracle L) ↔
        (∀ T : Oracle, IsTally T → ∀ L : Word → Bool, InNP T L ↔ InCoNP T L)) ∧
      ((∀ L : Word → Bool, InAPTime emptyOracle L → InP emptyOracle L) ↔
        (∀ T : Oracle, IsTally T → ∀ L : Word → Bool, InAPTime T L → InP T L))) ∧
    -- (3) Unconditional sparse BGS sharpness (`census ≤ 1`, `P(S) ≠ NP(S)`):
    (∃ S : Oracle, IsSparse S ∧ (∀ n : Nat, census S n ≤ 1) ∧
      ∃ L : Word → Bool, InNP S L ∧ ¬InP S L) ∧
    -- (4) Choice-free active-variable SAT equivalence & Shannon non-uniform lower bound:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (5) Four-barrier & escape-route synthesis (relativization, natural proofs, indirect
    --     diagonalization, and Williams/meta-complexity frontiers):
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : Word,
          PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : Word) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize
            (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            PNP.NaturalProofsBarrier.uniformHits
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) :=
  ⟨⟨fun _ hk => long_selman_sparse_sigma_eq_pi_iff hk,
    fun _ hk => long_selman_sparse_ph_collapse_iff hk⟩,
   ⟨long_selman_tally_P_eq_NP_iff,
    long_selman_tally_NP_eq_coNP_iff,
    long_selman_tally_P_eq_APTIME_iff⟩,
   exists_sparse_oracle_separating_P_NP,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.SparseRelativizationLongSelman86Atlas
