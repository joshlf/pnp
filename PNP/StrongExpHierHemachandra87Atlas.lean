/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hema87CollapseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Hemachandra (1987) Strong Exponential Hierarchy Collapse Atlas

This atlas integrates the formalization of Lane A. Hemachandra,
*"The Strong Exponential Hierarchy Collapses"* (2nd Annual Structure in Complexity Theory
Conference / STOC 1987, `doi:10.1109/psct.1987.10319270`; *J. Comput. System Sci.*
**39**(3):299–322, 1989) with five structural bridges across the `PNP` formalization:

1. **Finite-Automata Prefix Compilation (`PNP.FiniteAutomata`, Section 1):**
   Compiles the length-`≤ m` oracle slice `oracleYesList A m` into a concrete product-union `DFA`
   (`censusPrefixDFA A m`), proves exact recognition on all words of length `≤ m` and regularity
   of every finite prefix slice, and contrasts the linear census `m + 1` of the 2-state unary
   automaton `unaryOnesDFA` with the exponential census `2 ^ (m + 1) - 1` of `denseOracle`.
2. **Primitive-Recursive Peano Proof Verification (`PNP.ComputablePeanoProof`, Section 2):**
   Defines the binary Peano proof oracle `peanoProofBinaryOracle φ`, proves exact equivalence with
   `Bootstrapping.Proof Peano (bitsToNat w) φ` via `ComputablePeanoProof.checkProofPeanoNat_iff`,
   connects exact census binary search and full-table certification on length-`≤ m` bit-codes to
   `primrecPred_proof_peano` and `primrecRel_proof_peano`, and pairs them with
   `censusThreshold_mem_NE`.
3. **Bounded-Alternation `sigmaATM` & `PSPACE` Path-Replay (`PNP.CKSAPTimeEqPSPACETheorem`,
   Section 3):**
   Constructs a unary-delimited fixed-width block codec `encodeFixedBlock` / `decodeFixedBlock`,
   proves the exact equivalence `npOracle_iff_cks_QPred` compiling any well-clocked
   `ConcreteNPOracleMachine` at `(A, x)` into a 1-block existential `sigmaATM` and its `PSPACE`
   path-replay evaluator `dfsEval` (stack bound `M.wBound |x| + 2`), and pairs this CKS
   `APTIME = PSPACE` evaluation with Hemachandra's `AcceptWithCensusPred` collapse (`SEH = P^{NE}`).
4. **Exact Census Certification & `QBF` Bellman Local Consistency (`PNP.SelfReduciblePSPACE`,
   Section 4):**
   Proves that any `Nodup` witness table `T` of length-`≤ m` `qbfWord`-true instances reaching the
   exact census `|T| = oracleCensus qbfWord m` automatically passes the 3-call Bellman local test
   `SelfReduciblePSPACE.qbfLocalTest` on every quantified formula of encoded length `≤ m` (via
   `encodeQBF_restrict_length_lt` and `census_table_decides_all_queries`), paired with
   `passesQBFLocalTests_iff_correct`.
5. **Grand Complexity-Barrier Synthesis (`PNP.GrandBarrierSynthesis`, Section 5):**
   Unites Hemachandra's full `SEH = P^{NE}` collapse, quantitative adaptive-query collapse,
   census-blowup and under-counting sharpness theorems, and concrete `ConcreteE` non-vacuity with
   the choice-free constructive separations (active-variable SAT equivalence and Shannon's
   `¬ InPPoly diagonalHardLang`, omitting `InPolySigma*` wrapper components) and the four-barrier
   synthesis of `PNP.GrandBarrierSynthesis`.
-/

set_option autoImplicit false

namespace PNP.Hema87.Atlas

open PNP.OracleCircuit (Word)
open PNP.OracleComplexityClasses (pairWord unpairWord)
open PNP.ConstructiveKarpLipton (emptyOracle wordsUpTo mem_wordsUpTo_iff)
open PNP.Hema87

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Compiles the exact length-`≤ m` prefix slice `oracleYesList A m` of any oracle `A` into an
explicit finite-state product-union `DFA` via `PNP.FiniteAutomata.compile`. -/
def censusPrefixDFA (A : Word → Bool) (m : Nat) :
    DFA Bool (PNP.FiniteAutomata.ListState (oracleYesList A m)) :=
  PNP.FiniteAutomata.compile (oracleYesList A m)

/-- Exact language accepted by `censusPrefixDFA A m`: precisely the words of length `≤ m`
accepted by `A`. -/
theorem censusPrefixDFA_accepts_iff (A : Word → Bool) (m : Nat) (w : Word) :
    w ∈ (censusPrefixDFA A m).accepts ↔ w.length ≤ m ∧ A w = true := by
  unfold censusPrefixDFA
  rw [PNP.FiniteAutomata.compile_accepts, mem_oracleYesList_iff]

/-- Executable DFA decider `decideWord (oracleYesList A m)` agrees pointwise with `A` on all
words of length `≤ m`. -/
theorem censusPrefixDFA_decides_upTo (A : Word → Bool) (m : Nat) {w : Word} (hw : w.length ≤ m) :
    PNP.FiniteAutomata.decideWord (oracleYesList A m) w = A w := by
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff, mem_oracleYesList_iff]
  exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩

/-- Every length-bounded oracle slice `{w | |w| ≤ m ∧ A w = true}` is a regular language. -/
theorem census_prefix_slice_regular (A : Word → Bool) (m : Nat) :
    Language.IsRegular ({w : Word | w.length ≤ m ∧ A w = true} : Language Bool) := by
  have hset : ({w : Word | w.length ≤ m ∧ A w = true} : Language Bool) =
      ({input : Word | input ∈ oracleYesList A m} : Language Bool) := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_oracleYesList_iff]
  rw [hset]
  exact PNP.FiniteAutomata.list_language_regular (oracleYesList A m)

/-- The unary all-ones language `{1}^*`. -/
def unaryOnesLang (w : Word) : Bool := w.all (· == true)

/-- Explicit 2-state DFA recognizing `unaryOnesLang = {1}^*`. -/
def unaryOnesDFA : DFA Bool Bool where
  step s b := s && b
  start := true
  accept := {true}

private theorem unaryOnesDFA_evalFrom (s : Bool) (w : Word) :
    unaryOnesDFA.evalFrom s w = (s && w.all (· == true)) := by
  induction w generalizing s with
  | nil => simp [unaryOnesDFA]
  | cons b bs ih =>
    rw [DFA.evalFrom_cons, ih]
    cases s <;> cases b <;> simp [unaryOnesDFA]

/-- `unaryOnesDFA` accepts `w` iff `unaryOnesLang w = true`. -/
theorem unaryOnesDFA_accepts_iff (w : Word) :
    w ∈ unaryOnesDFA.accepts ↔ unaryOnesLang w = true := by
  change unaryOnesDFA.evalFrom true w ∈ ({true} : Set Bool) ↔ _
  rw [unaryOnesDFA_evalFrom]
  simp [unaryOnesLang]

/-- A word `w` lies in `unaryOnesLang` iff `w = List.replicate w.length true`. -/
private theorem unaryOnesLang_eq_true_iff (w : Word) :
    unaryOnesLang w = true ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [unaryOnesLang]
  | cons b bs ih =>
    cases b with
    | false => simp [unaryOnesLang, List.replicate_succ]
    | true =>
      simp only [unaryOnesLang, List.all_cons, beq_self_eq_true, Bool.true_and,
        List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      exact ih

/-- The regular unary language `unaryOnesLang` has linear census `oracleCensus unaryOnesLang m = m + 1`,
in sharp contrast to `oracleCensus denseOracle m = 2 ^ (m + 1) - 1`. -/
theorem oracleCensus_unaryOnesLang (m : Nat) :
    oracleCensus unaryOnesLang m = m + 1 := by
  rw [oracleCensus_eq_card]
  have hfin : oracleYesFinset unaryOnesLang m =
      (Finset.range (m + 1)).image (fun k => List.replicate k true) := by
    ext w
    simp only [mem_oracleYesFinset_iff, unaryOnesLang_eq_true_iff, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨hlen, hw⟩
      exact ⟨w.length, by omega, hw.symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by simp; omega, by simp⟩
  rw [hfin, Finset.card_image_of_injective]
  · exact Finset.card_range (m + 1)
  · intro a b hab
    have hlen := congrArg List.length hab
    simpa using hlen

/-- **Bridge 1 Summary (`FiniteAutomata`):**
Every length-`≤ m` oracle slice compiles to an exact product-union `DFA`, `unaryOnesLang` is
globally regular via the 2-state `unaryOnesDFA` with linear census `m + 1`, while `denseOracle`
has regular finite slices yet exponential census `2 ^ (m + 1) - 1`. -/
theorem hema87_finite_automata_bridge :
    (∀ (A : Word → Bool) (m : Nat) (w : Word),
      w ∈ (censusPrefixDFA A m).accepts ↔ w.length ≤ m ∧ A w = true) ∧
    (∀ (A : Word → Bool) (m : Nat),
      Language.IsRegular ({w : Word | w.length ≤ m ∧ A w = true} : Language Bool)) ∧
    Language.IsRegular ({w : Word | unaryOnesLang w = true} : Language Bool) ∧
    (∀ m : Nat, oracleCensus unaryOnesLang m = m + 1) ∧
    (∀ m : Nat, oracleCensus denseOracle m = 2 ^ (m + 1) - 1) := by
  refine ⟨censusPrefixDFA_accepts_iff, census_prefix_slice_regular, ?_,
    oracleCensus_unaryOnesLang, oracleCensus_denseOracle⟩
  refine ⟨Bool, inferInstance, unaryOnesDFA, ?_⟩
  ext w
  exact unaryOnesDFA_accepts_iff w

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Binary-word oracle for Peano arithmetic proofs of sentence code `φ`: accepts `w` iff
`bitsToNat w` is a valid `Peano` derivation code of `φ`. -/
def peanoProofBinaryOracle (φ : Nat) (w : Word) : Bool :=
  PNP.ComputablePeanoProof.checkProofPeanoNat (bitsToNat w) φ

/-- Exact arithmetic specification of `peanoProofBinaryOracle φ`: accepts `w` iff
`Bootstrapping.Proof Peano (bitsToNat w) φ`. -/
theorem peanoProofBinaryOracle_iff (φ : Nat) (w : Word) :
    peanoProofBinaryOracle φ w = true ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano (bitsToNat w) φ :=
  PNP.ComputablePeanoProof.checkProofPeanoNat_iff (bitsToNat w) φ

/-- Exact census-table certification for bounded-length Peano proofs: any `Nodup` list `T` of
length-`≤ m` valid proof bit-codes reaching `|T| = oracleCensus (peanoProofBinaryOracle φ) m`
decides `Proof Peano (bitsToNat w) φ` on every word `w` of length `≤ m` (both positive and
negative instances). -/
theorem peanoProof_census_table_certifies (φ m : Nat) {T : List Word}
    (hnd : T.Nodup)
    (hvalid : ∀ y ∈ T, y.length ≤ m ∧
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano (bitsToNat y) φ)
    (hcard : T.length = oracleCensus (peanoProofBinaryOracle φ) m) :
    ∀ w : Word, w.length ≤ m →
      (w ∈ T ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano (bitsToNat w) φ) := by
  have hvalid' : ∀ y ∈ T, y.length ≤ m ∧ peanoProofBinaryOracle φ y = true := fun y hy =>
    ⟨(hvalid y hy).1, (peanoProofBinaryOracle_iff φ y).mpr (hvalid y hy).2⟩
  have hdec := census_table_decides_all_queries hnd hvalid' hcard
  intro w hw
  rw [← peanoProofBinaryOracle_iff φ w, ← hdec w hw, decide_eq_true_eq]

/-- **Bridge 2 Summary (`ComputablePeanoProof`):**
Unites the primitive-recursive Peano proof verifier (`primrecPred_proof_peano`,
`primrecRel_proof_peano`), exact binary-oracle proof semantics (`peanoProofBinaryOracle_iff`),
exact `m + 1`-query binary-search census recovery on `peanoProofBinaryOracle φ`, full census-table
certification of bounded-length Peano proofs, and `CensusNE(A) ∈ NE` (`censusThreshold_mem_NE`). -/
theorem hema87_peano_proof_bridge :
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    (∀ (φ : Nat) (w : Word),
      peanoProofBinaryOracle φ w = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano (bitsToNat w) φ) ∧
    (∀ (φ m : Nat),
      computeCensus (censusThresholdLang (peanoProofBinaryOracle φ)) m =
        oracleCensus (peanoProofBinaryOracle φ) m) ∧
    (∀ (A : Word → Bool), ConcreteNE A → ConcreteNE (censusThresholdLang A)) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   peanoProofBinaryOracle_iff,
   fun φ m => computeCensus_exact (peanoProofBinaryOracle φ) m,
   fun _ hA => censusThreshold_mem_NE hA⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- Unary-delimited fixed-width block encoder for words of length `≤ B`:
pads on the left with `B - w.length` copies of `false`, followed by a single `true` delimiter and
the payload `w`, yielding exact length `B + 1`. -/
def encodeFixedBlock (B : Nat) (w : Word) : Word :=
  List.replicate (B - w.length) false ++ [true] ++ w

/-- Exact inverse decoder for `encodeFixedBlock`: strips leading `false` padding and the first
`true` delimiter. -/
def decodeFixedBlock : Word → Word
  | [] => []
  | false :: rest => decodeFixedBlock rest
  | true :: rest => rest

/-- `encodeFixedBlock B w` has exact width `B + 1` whenever `w.length ≤ B`. -/
theorem encodeFixedBlock_length {B : Nat} {w : Word} (hw : w.length ≤ B) :
    (encodeFixedBlock B w).length = B + 1 := by
  simp only [encodeFixedBlock, List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- `decodeFixedBlock` is an exact left inverse of `encodeFixedBlock B` on every word `w`. -/
theorem decodeFixedBlock_encode (B : Nat) (w : Word) :
    decodeFixedBlock (encodeFixedBlock B w) = w := by
  unfold encodeFixedBlock
  generalize B - w.length = k
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, decodeFixedBlock] using ih

/-- `decodeFixedBlock blk` never exceeds `blk.length`. -/
theorem decodeFixedBlock_length_le (blk : Word) :
    (decodeFixedBlock blk).length ≤ blk.length := by
  induction blk with
  | nil => simp [decodeFixedBlock]
  | cons b rest ih =>
    cases b with
    | false => simp only [decodeFixedBlock, List.length_cons]; omega
    | true => simp [decodeFixedBlock]

/-- 1-block fixed-width verifier compiling a `ConcreteNPOracleMachine` `M` at `(A, x)` into a
verifier for `CKSAPTimeEqPSPACETheorem.QPred (M.wBound x.length + 1) _ 1 true []`. -/
def npOracleBlockVerifier (M : ConcreteNPOracleMachine) (A : Word → Bool) (x : Word) :
    List Word → Bool
  | [blk] =>
      let w := decodeFixedBlock blk
      decide (w.length ≤ M.wBound x.length) && wordToBool (runProg A M.prog (pairWord x w)).val
  | _ => false

/-- Exact equivalence between `ConcreteNPOracleMachine.accepts M A x` and the 1-block existential
CKS predicate `QPred (M.wBound x.length + 1) (npOracleBlockVerifier M A x) 1 true []`. -/
theorem npOracle_iff_cks_QPred (M : ConcreteNPOracleMachine) (A : Word → Bool) (x : Word) :
    M.accepts A x ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred (M.wBound x.length + 1)
        (npOracleBlockVerifier M A x) 1 true [] := by
  simp only [ConcreteNPOracleMachine.accepts, PNP.CKSAPTimeEqPSPACETheorem.QPred,
    List.nil_append, npOracleBlockVerifier, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw, hacc⟩
    refine ⟨encodeFixedBlock (M.wBound x.length) w, encodeFixedBlock_length hw, ?_⟩
    rw [decodeFixedBlock_encode]
    exact ⟨hw, hacc⟩
  · rintro ⟨blk, _, hw, hacc⟩
    exact ⟨decodeFixedBlock blk, hw, hacc⟩

/-- **Bridge 3 Summary (`CKSAPTimeEqPSPACETheorem`):**
Every `ConcreteNPOracleMachine` `M` at `(A, x)` compiles directly into CKS's quantifier-block
alternating machine `sigmaATM` and its `PSPACE` path-replay evaluator `dfsEval` with binary
branch stack depth `≤ M.wBound |x| + 2` and alternation invariant `SigmaInv 1 true`; moreover,
when `M` is well-clocked and `A ∈ ConcreteNE`, Hemachandra's exact-census characterization
simultaneously collapses `M.accepts A x` to `AcceptWithCensusPred` and collapses the entire
`SEH` alternation tower atop `NE` down to `P^{NE}`. -/
theorem hema87_cks_aptime_pspace_bridge (M : ConcreteNPOracleMachine) (hM : M.WellClocked)
    (A : Word → Bool) (x : Word) :
    let m := M.wBound x.length + 1
    let V := npOracleBlockVerifier M A x
    let atm := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V
    (atm.eval (1 * (m + 1)) ⟨1, true, [], []⟩ = true ↔ M.accepts A x) ∧
    (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval atm ⟨1, true, [], []⟩ (1 * (m + 1)) [] = true ↔
      M.accepts A x) ∧
    (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls atm ⟨1, true, [], []⟩ (1 * (m + 1)) [] t' q →
      q.length ≤ M.wBound x.length + 2 ∧ ∀ i ∈ q, i < 2) ∧
    (AcceptWithCensusPred M A x (M.tBound x.length) (oracleCensus A (M.tBound x.length)) ↔
      M.accepts A x) ∧
    (∀ L : Word → Bool, InSEH L ↔ InP_NE L) := by
  intro m V atm
  have hev := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval m V 1 true []
  have hdsp := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V 1 true
  have hiff := npOracle_iff_cks_QPred M A x
  refine ⟨hev.trans hiff.symm, hdsp.1.trans hiff.symm, ?_,
    acceptWithCensus_iff_npOracle hM A x (Nat.le_refl _), hema87_seh_eq_p_ne⟩
  intro t' q hcall
  obtain ⟨hlen, hbin⟩ := hdsp.2 t' q hcall
  exact ⟨by dsimp only [m] at hlen; omega, hbin⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- Local Bellman soundness of any exact census table for `SelfReduciblePSPACE.qbfWord`:
if `T` is a `Nodup` list of length-`≤ m` true `qbfWord` encodings whose cardinality equals
`oracleCensus qbfWord m`, then the table-lookup candidate agrees with `evalQBF` AND passes
the 3-call Bellman local test `SelfReduciblePSPACE.qbfLocalTest` on every prenex `QBF`
`(qs, f)` of encoded length `≤ m` (using strict length shrinkage `encodeQBF_restrict_length_lt`). -/
theorem qbf_census_table_local_bellman (m : Nat) {T : List Word}
    (hnd : T.Nodup)
    (hvalid : ∀ y ∈ T, y.length ≤ m ∧ PNP.SelfReduciblePSPACE.qbfWord y = true)
    (hcard : T.length = oracleCensus PNP.SelfReduciblePSPACE.qbfWord m) :
    let cand : PNP.SelfReduciblePSPACE.BoundedQBFCandidate :=
      fun qs f => some (decide (PNP.SelfReduciblePSPACE.encodeQBF qs f ∈ T))
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      (PNP.SelfReduciblePSPACE.encodeQBF qs f).length ≤ m →
      cand qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      PNP.SelfReduciblePSPACE.qbfLocalTest cand qs f = true := by
  intro cand qs f hlen
  have hdec := census_table_decides_all_queries hnd hvalid hcard
  have hcand_eq : ∀ (qs' : List Bool) (f' : PNP.FiniteSearch.Formula qs'.length),
      (PNP.SelfReduciblePSPACE.encodeQBF qs' f').length ≤ m →
      cand qs' f' = some (PNP.SelfReduciblePSPACE.evalQBF qs' f') := by
    intro qs' f' hlen'
    dsimp only [cand]
    rw [hdec _ hlen', PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF]
  refine ⟨hcand_eq qs f hlen, ?_⟩
  cases qs with
  | nil =>
    simp only [PNP.SelfReduciblePSPACE.qbfLocalTest, hcand_eq [] f hlen]
    exact beq_self_eq_true _
  | cons q qs' =>
    have hlt0 : (PNP.SelfReduciblePSPACE.encodeQBF qs' (f.restrict false)).length ≤ m :=
      Nat.le_trans
        (Nat.le_of_lt (PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt q qs' f false)) hlen
    have hlt1 : (PNP.SelfReduciblePSPACE.encodeQBF qs' (f.restrict true)).length ≤ m :=
      Nat.le_trans
        (Nat.le_of_lt (PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt q qs' f true)) hlen
    simp only [PNP.SelfReduciblePSPACE.qbfLocalTest, hcand_eq (q :: qs') f hlen,
      hcand_eq qs' (f.restrict false) hlt0, hcand_eq qs' (f.restrict true) hlt1]
    cases q <;> exact beq_self_eq_true _

/-- **Bridge 4 Summary (`SelfReduciblePSPACE`):**
Unites exact `m + 1`-query binary-search census computation on `SelfReduciblePSPACE.qbfWord`,
exact census-table Bellman local consistency (`qbf_census_table_local_bellman`), and the global
Bellman characterization `SelfReduciblePSPACE.passesQBFLocalTests_iff_correct`. -/
theorem hema87_self_reducible_qbf_bridge :
    (∀ m : Nat,
      computeCensus (censusThresholdLang PNP.SelfReduciblePSPACE.qbfWord) m =
        oracleCensus PNP.SelfReduciblePSPACE.qbfWord m) ∧
    (∀ (m : Nat) (T : List Word),
      T.Nodup →
      (∀ y ∈ T, y.length ≤ m ∧ PNP.SelfReduciblePSPACE.qbfWord y = true) →
      T.length = oracleCensus PNP.SelfReduciblePSPACE.qbfWord m →
      ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        (PNP.SelfReduciblePSPACE.encodeQBF qs f).length ≤ m →
        PNP.SelfReduciblePSPACE.qbfLocalTest
          (fun qs' f' => some (decide (PNP.SelfReduciblePSPACE.encodeQBF qs' f' ∈ T))) qs f =
            true) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) :=
  ⟨fun m => computeCensus_exact PNP.SelfReduciblePSPACE.qbfWord m,
   fun m _ hnd hval hcard qs f hlen =>
     (qbf_census_table_local_bellman m hnd hval hcard qs f hlen).2,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` -/

/-- **Grand Hemachandra (1987) × Complexity-Barrier Atlas Synthesis:**
Consolidates:
1. Hemachandra's Strong Exponential Hierarchy Collapse (`∀ k ≥ 2, SEH k = P^{NE}`, `SEH = P^{NE}`,
   `NP^{NE} = P^{NE}`, `co-NP^{NE} = P^{NE}`, quantitative polynomial adaptive-query collapse,
   and `ConcreteE` non-vacuity via `diagConcreteE`);
2. Census Technique core (`CensusNE(A) ∈ NE`, exact `m + 1`-query binary search, and
   `AcceptWithCensus` bidirectional equivalence + `NE` membership);
3. Sharpness theorems (`census_blowup_sharpness` explaining why Census collapses `SEH` but not
   `PH`, `undercount_census_unsound`, and the kernel-checked `demoOracle3` binary-search witness);
4. Choice-free constructive separations from `GrandBarrierSynthesis` (active-variable SAT
   equivalence and Shannon's `¬ InPPoly diagonalHardLang`, intentionally omitting `InPolySigma*`
   wrapper components);
5. Core four-barrier synthesis results from `GrandBarrierSynthesis` (relativization `O05`/`O07`/
   `O08`, Razborov–Rudich natural proofs, and indirect diagonalization quartic tableau bounds). -/
theorem hema87_grand_barrier_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Hemachandra (1987) Collapse & Non-Vacuity:
    ((∀ k : Nat, 2 ≤ k → ∀ L : Word → Bool, SEH k L ↔ InP_NE L) ∧
      (∀ L : Word → Bool, InSEH L ↔ InP_NE L) ∧
      (∀ L : Word → Bool, InNP_NE L ↔ InP_NE L) ∧
      (∀ L : Word → Bool, InNP_NE (fun x => !L x) ↔ InP_NE L) ∧
      (∃ L : Word → Bool, ¬ ConcreteE L)) ∧
    -- (2) Census Binary Search & Single-Query `AcceptWithCensus` Core:
    ((∀ A : Word → Bool, ConcreteNE A → ConcreteNE (censusThresholdLang A)) ∧
      (∀ (A : Word → Bool) (m : Nat),
        computeCensus (censusThresholdLang A) m = oracleCensus A m) ∧
      (∀ (A : Word → Bool) (M : ConcreteNPOracleMachine),
        ConcreteNE A → M.WellClocked → ConcreteNE (acceptWithCensusLang M A))) ∧
    -- (3) Sharpness Counterexamples (`SEH` vs `PH` & Under-Counting Unsoundness) + Kernel Witness:
    ((∀ c d : Nat, ∃ m₀ : Nat, ∀ m : Nat, m₀ ≤ m →
        c * (m + 1) ^ d < oracleCensus denseOracle m) ∧
      (oracleCensus sharpOracle3 3 = 3 ∧
        ¬ AcceptWithCensusPred negQueryMachine3 sharpOracle3 [] 3 3 ∧
        AcceptWithCensusPred negQueryMachine3 sharpOracle3 [] 3 2) ∧
      (oracleCensus demoOracle3 3 = 5 ∧
        computeCensus (censusThresholdLang demoOracle3) 3 = 5)) ∧
    -- (4) GrandBarrierSynthesis Constructive Choice-Free Core (non-wrapper components):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (5) GrandBarrierSynthesis Four-Barrier Synthesis Core:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : BinaryMachine.Program) (x : Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length)) := by
  have hcol := hema87_strong_exp_hierarchy_collapses
  have hblow := census_blowup_sharpness
  have hund := undercount_census_unsound
  have hdemo := demoOracle3_kernel_witness
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨hcol.1, hcol.2.1, hcol.2.2.1, hcol.2.2.2.1, concreteE_non_vacuous⟩,
    ⟨fun _ hA => censusThreshold_mem_NE hA,
     computeCensus_exact,
     fun _ _ hA hM => acceptWithCensus_mem_NE hA hM⟩,
    ⟨hblow.2.2.2.1,
     ⟨hund.1, hund.2.2.1, hund.2.2.2⟩,
     ⟨hdemo.1, hdemo.2.2.1⟩⟩,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩,
     h4b.2.1.1,
     h4b.2.2.1.1⟩⟩

end PNP.Hema87.Atlas
