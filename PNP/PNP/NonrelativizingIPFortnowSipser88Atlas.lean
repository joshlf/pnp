/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FS88OracleInteractiveProofCore
import PNP.FS88QueryHidingFoolingCore
import PNP.FS88CoNPNotInIPOracleTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Non-Relativization Barrier for `IP = PSPACE` (Fortnow–Sipser 1988)

This atlas packages the four-module Lean 4 formalization of Lance Fortnow and Michael Sipser,
*"Are there interactive protocols for co-NP languages?"*, *Information Processing Letters*
28(5):249–251 (August 1988), `doi:10.1016/0020-0190(88)90199-8`, and establishes five
structural bridges to public modules in the repository.

## Architecture

1. `PNP.FS88OracleInteractiveProofCore`:
   - Concrete relativized interactive proof verifiers (`OracleIPVerifier`), step-by-step
     adaptive oracle execution (`execSteps`, `runProtocol`, `queriedStrings`), exact rational
     acceptance probabilities over `Fin (2 ^ r(|x|))` (`acceptProb`, `maxAcceptProb`), and
     the concrete countable polynomial-query class `InOracleIP` with surjective enumeration
     `enumProgram : ℕ → OracleIPProgram`.
   - Concrete relativized `co-NP^A`, `NP^A`, and `PSPACE^A` (`InOracleCoNP`, `InOracleNP`,
     `InOraclePSPACE`), with 1-query universal verifier `coUnaryVerifier` proving
     `CoUnaryLang A ∈ co-NP^A ⊆ PSPACE^A` for every oracle `A`.
2. `PNP.FS88QueryHidingFoolingCore`:
   - Exact integer and rational query-mass double counting (`sum_hitProb_le_queryBound`),
     computable minimum-hit witness selector (`findMinHitWord`), pigeonhole bound
     (`exists_rarely_queried_word`), and single-point oracle-flip protocol coupling
     (`flip_oracle_acceptance_drop_le_hitProb`, `fooling_refutes_soundness`).
3. `PNP.FS88CoNPNotInIPOracleTheorem`:
   - Staged diagonal oracle `fsOracle` proving `CoUnaryLang fsOracle ∈ co-NP^{fsOracle}` and
     `CoUnaryLang fsOracle ∉ IP^{fsOracle}`, yielding `co-NP^{fsOracle} ⊄ IP^{fsOracle}`,
     `PSPACE^{fsOracle} ⊄ IP^{fsOracle}`, and `IP^{fsOracle} ≠ PSPACE^{fsOracle}`.
   - Sharpness (`exp_query_verifier_decides_coUnary` at `q(n) = 2 ^ n`), exact polarity
     asymmetry (`np_relativizes_inside_ip`: `NP^A ⊆ IP^A` unconditionally for every oracle
     `A`, and `UnaryLang A ∈ NP^A ∩ IP^A`), and kernel-checked `decide` witnesses at `n = 3`
     (`q = 2`, `3 * 2 = 6 < 8`) and `n = 4` (`q = 4`, `3 * 4 = 12 < 16`).
4. `PNP.NonrelativizingIPFortnowSipser88Atlas` (this module):
   - Five structural bridges connecting Fortnow–Sipser 1988 to `PNP.FiniteAutomata`,
     `PNP.ComputablePeanoProof`, `PNP.CKSAPTimeEqPSPACETheorem`, `PNP.SelfReduciblePSPACE`,
     and `PNP.GrandBarrierSynthesis`.

## Honest Scope Notes

- **Relativized Interactive Verifier Model:** `InOracleIP A` formalizes countable
  `Nat.Partrec.Code`-backed interactive verifiers with explicit polynomial query-count,
  query-length, round-count, and random-coin bounds; local transitions between oracle queries
  allow arbitrary computable steps, which is strictly broader than polynomial-time local
  transitions and therefore makes the negative separation `CoUnaryLang fsOracle ∉ IP^{fsOracle}`
  strictly stronger against query-bounded interactive protocols.
- **Standard Foundations:** Every theorem across all four modules is proved outright using
  only Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace PNP.FS88

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Zero-Oracle Regular DFAs inside `IP^A`) -/

/-- Characteristic indicator of membership in a finite word list is primitive recursive. -/
theorem primrec_mem_wordList_indicator (words : List Word) :
    Primrec (fun w : Word => if w ∈ words then (1 : ℕ) else 0) := by
  induction words with
  | nil =>
    simpa using (Primrec.const 0 : Primrec (fun _ : Word => (0 : ℕ)))
  | cons u us ih =>
    have hpred : PrimrecPred (fun w : Word => w = u) :=
      Primrec.eq.comp Primrec.id (Primrec.const u)
    have hstep : Primrec (fun w : Word => if w = u then (1 : ℕ) else if w ∈ us then 1 else 0) :=
      Primrec.ite hpred (Primrec.const 1) ih
    refine hstep.of_eq fun w => ?_
    by_cases hwu : w = u
    · simp [hwu]
    · simp [hwu]

/-- Computable 0-oracle action function deciding membership in `(compile words).accepts`. -/
def compiledDFAActionFn (words : List Word) (n : ℕ) : ℕ :=
  if decodeWord n.unpair.1.unpair.1 ∈ words then 1 else 0

/-- `compiledDFAActionFn words` is computable for every finite word list `words`. -/
theorem computable_compiledDFAActionFn (words : List Word) :
    Computable (compiledDFAActionFn words) := by
  unfold compiledDFAActionFn
  have hx : Primrec (fun n : ℕ => decodeWord n.unpair.1.unpair.1) :=
    primrec_decodeWord.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  exact ((primrec_mem_wordList_indicator words).comp hx).to_comp

/-- Concrete zero-oracle, zero-round, zero-coin `OracleIPProgram` recognizing
`(PNP.FiniteAutomata.compile words).accepts`. -/
noncomputable def compiledDFAProgram (words : List Word) : OracleIPProgram where
  queryCoeff := 0
  queryDeg := 0
  lenCoeff := 0
  lenDeg := 0
  roundCoeff := 0
  roundDeg := 0
  coinCoeff := 0
  coinDeg := 0
  initState := 0
  actionCode := Classical.choose (exists_code_of_computable (computable_compiledDFAActionFn words))
  replyCode := Nat.Partrec.Code.zero

/-- Action-code evaluation spec for `compiledDFAProgram`. -/
theorem compiledDFAProgram_actionCode_spec (words : List Word) (n : ℕ) :
    evalTotal (compiledDFAProgram words).actionCode n = compiledDFAActionFn words n :=
  Classical.choose_spec (exists_code_of_computable (computable_compiledDFAActionFn words)) n

/-- **Bridge 1a (`compiled_dfa_in_oracleIP`):**
Every finite-automaton language compiled by `PNP.FiniteAutomata.compile words` sits inside
`IP^A` for EVERY oracle `A` (with zero oracle queries, zero rounds, and zero error). -/
theorem compiled_dfa_in_oracleIP (words : List Word) (A : Oracle) :
    InOracleIP A (fun x => x ∈ (PNP.FiniteAutomata.compile words).accepts) := by
  refine ⟨compiledDFAProgram words, ?_, ?_⟩
  · intro x hx
    have hmem : x ∈ words := (PNP.FiniteAutomata.compile_accepts words x).mp hx
    refine ⟨fun _ _ _ => [], ?_⟩
    rw [acceptProb_eq_one_of_forall]
    · norm_num
    · intro c
      have hact : evalTotal (compiledDFAProgram words).actionCode
          (Nat.pair (Nat.pair (encodeWord x) c.val) 0) = 1 := by
        rw [compiledDFAProgram_actionCode_spec]
        simp [compiledDFAActionFn, hmem]
      unfold runProtocol runProtocolPair
      change (execSteps (compiledDFAProgram words).toVerifier (fun _ _ _ => []) A x c.val
        (0 + 0 + 1) 0 0 0 [] 0).1 = true
      dsimp only [execSteps, OracleIPProgram.toVerifier]
      rw [hact]
      rfl
  · intro x hx P
    have hmem : x ∉ words := fun hm => hx ((PNP.FiniteAutomata.compile_accepts words x).mpr hm)
    rw [acceptProb_eq_zero_of_forall]
    · norm_num
    · intro c
      have hact : evalTotal (compiledDFAProgram words).actionCode
          (Nat.pair (Nat.pair (encodeWord x) c.val) 0) = 0 := by
        rw [compiledDFAProgram_actionCode_spec]
        simp [compiledDFAActionFn, hmem]
      unfold runProtocol runProtocolPair
      change (execSteps (compiledDFAProgram words).toVerifier P A x c.val
        (0 + 0 + 1) 0 0 0 [] 0).1 = false
      dsimp only [execSteps, OracleIPProgram.toVerifier]
      rw [hact]
      rfl

/-- **Bridge 1 (`finite_automata_in_ip_vs_fs88_barrier`):**
Unites `PNP.FiniteAutomata`'s regular DFA compiler (sitting inside `IP^A` for every oracle
`A`, including `fsOracle`) against Fortnow–Sipser's `CoUnaryLang fsOracle ∈ co-NP^{fsOracle} \ IP^{fsOracle}`. -/
theorem finite_automata_in_ip_vs_fs88_barrier (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    (∀ A : Oracle, InOracleIP A (fun x => x ∈ (PNP.FiniteAutomata.compile words).accepts)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : ℕ),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) ∧
    InOracleCoNP fsOracle (CoUnaryLang fsOracle) ∧
    ¬ InOracleIP fsOracle (CoUnaryLang fsOracle) :=
  ⟨PNP.FiniteAutomata.list_language_regular words,
    fun A => compiled_dfa_in_oracleIP words A,
    fun run p => PNP.FiniteAutomata.diagonal_language_regular run p,
    fortnow_sipser_1988_coNP_not_in_IP.1,
    fortnow_sipser_1988_coNP_not_in_IP.2⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (Bounded Peano Proofs inside `NP^A ⊆ IP^A`) -/

/-- Bounded-length Peano arithmetic provability language: input word `x` (encoding formula `φ`)
admits a Peano proof code `w` of exact polynomial length `a * |x| ^ d + b`. -/
def PeanoBoundedProvable (a d b : ℕ) (x : Word) : Prop :=
  ∃ w : Word, w.length = a * x.length ^ d + b ∧
    FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano
      (encodeWord w) (encodeWord x)

/-- Zero-query deterministic witness action checking `checkProofPeanoNat (encodeWord w) (encodeWord x)`. -/
def peanoProofActionFn (n : ℕ) : ℕ :=
  let (xw, _st) := n.unpair
  let xCode := xw.unpair.1
  let wCode := xw.unpair.2
  if PNP.ComputablePeanoProof.checkProofPeanoNat wCode xCode then 1 else 0

/-- `peanoProofActionFn` is computable, directly from `checkProofPeanoNat_primrec`. -/
theorem computable_peanoProofActionFn : Computable peanoProofActionFn := by
  unfold peanoProofActionFn
  have hxCode : Primrec (fun n : ℕ => n.unpair.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hwCode : Primrec (fun n : ℕ => n.unpair.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hchk : Primrec (fun n : ℕ =>
      PNP.ComputablePeanoProof.checkProofPeanoNat n.unpair.1.unpair.2 n.unpair.1.unpair.1) :=
    PNP.ComputablePeanoProof.checkProofPeanoNat_primrec.comp hwCode hxCode
  have hpred : PrimrecPred (fun n : ℕ =>
      PNP.ComputablePeanoProof.checkProofPeanoNat n.unpair.1.unpair.2 n.unpair.1.unpair.1 = true) :=
    Primrec.eq.comp hchk (Primrec.const true)
  exact (Primrec.ite hpred (Primrec.const 1) (Primrec.const 0)).to_comp

/-- Concrete zero-query `OracleWitnessVerifier` for `PeanoBoundedProvable a d b`. -/
noncomputable def peanoProofWitnessVerifier (a d b : ℕ) : OracleWitnessVerifier where
  witnessCoeff := a
  witnessDeg := d
  witnessConst := b
  queryCoeff := 0
  queryDeg := 0
  lenCoeff := 0
  lenDeg := 0
  initState := 0
  actionCode := Classical.choose (exists_code_of_computable computable_peanoProofActionFn)

/-- Evaluation spec for `peanoProofWitnessVerifier.actionCode`. -/
theorem peanoProofWitnessVerifier_actionCode_spec (a d b n : ℕ) :
    evalTotal (peanoProofWitnessVerifier a d b).actionCode n = peanoProofActionFn n :=
  Classical.choose_spec (exists_code_of_computable computable_peanoProofActionFn) n

/-- Exact correctness of `(peanoProofWitnessVerifier a d b).check A x w`. -/
theorem peanoProofWitnessVerifier_check_iff (a d b : ℕ) (A : Oracle) (x w : Word) :
    (peanoProofWitnessVerifier a d b).check A x w = true ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano
        (encodeWord w) (encodeWord x) := by
  unfold OracleWitnessVerifier.check
  have hqb : (peanoProofWitnessVerifier a d b).queryBound x.length = 0 := by
    simp [OracleWitnessVerifier.queryBound, peanoProofWitnessVerifier]
  have hinit : (peanoProofWitnessVerifier a d b).initState = 0 := rfl
  rw [hqb, hinit]
  dsimp only [execWitnessSteps]
  rw [peanoProofWitnessVerifier_actionCode_spec]
  simp only [peanoProofActionFn, Nat.unpair_pair]
  cases h : PNP.ComputablePeanoProof.checkProofPeanoNat (encodeWord w) (encodeWord x) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact iff_of_false not_false
      ((PNP.ComputablePeanoProof.checkProofPeanoNat_eq_false_iff _ _).mp h)
  | true =>
    simp only [↓reduceIte]
    exact iff_of_true trivial ((PNP.ComputablePeanoProof.checkProofPeanoNat_iff _ _).mp h)

/-- **Bridge 2 (`peano_bounded_provable_in_np_and_ip`):**
Bounded Peano proof verification (`PNP.ComputablePeanoProof`) lies unconditionally in
`NP^A ∩ IP^A` for EVERY oracle `A` via `np_relativizes_inside_ip`, paired with
`primrecRel_proof_peano`. -/
theorem peano_bounded_provable_in_np_and_ip (a d b : ℕ) (A : Oracle) :
    InOracleNP A (PeanoBoundedProvable a d b) ∧
    InOracleIP A (PeanoBoundedProvable a d b) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
      (V := Nat) FFL.FirstOrder.Arithmetic.Peano) := by
  have hNP : InOracleNP A (PeanoBoundedProvable a d b) := by
    refine ⟨peanoProofWitnessVerifier a d b, fun x => ?_⟩
    simp only [PeanoBoundedProvable, OracleWitnessVerifier.witnessLen, peanoProofWitnessVerifier]
    constructor
    · rintro ⟨w, hw, hp⟩
      exact ⟨w, hw, (peanoProofWitnessVerifier_check_iff a d b A x w).mpr hp⟩
    · rintro ⟨w, hw, hc⟩
      exact ⟨w, hw, (peanoProofWitnessVerifier_check_iff a d b A x w).mp hc⟩
  exact ⟨hNP, np_relativizes_inside_ip A _ hNP, PNP.ComputablePeanoProof.primrecRel_proof_peano⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (`APTIME = PSPACE` vs. `IP^A ≠ PSPACE^A`) -/

/-- **Bridge 3 (`cks_aptime_pspace_vs_fortnow_sipser_barrier`):**
Contrasts Chandra–Kozen–Stockmeyer's unrelativized `APTIME = PSPACE` simulations and
complement closure (together with `co-NP^A ⊆ PSPACE^A` for every oracle `A`) against
Fortnow–Sipser's oracle `fsOracle` where `co-NP^{fsOracle} ⊄ IP^{fsOracle}` and
`IP^{fsOracle} ≠ PSPACE^{fsOracle}`. -/
theorem cks_aptime_pspace_vs_fortnow_sipser_barrier :
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ A L, InOracleCoNP A L → InOraclePSPACE A L) ∧
    InOracleCoNP fsOracle (CoUnaryLang fsOracle) ∧
    InOraclePSPACE fsOracle (CoUnaryLang fsOracle) ∧
    ¬ InOracleIP fsOracle (CoUnaryLang fsOracle) ∧
    InOracleIP fsOracle ≠ InOraclePSPACE fsOracle := by
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations
  refine ⟨hcks.2.1, hcks.2.2, fun _ _ h => inOracleCoNP_subset_inOraclePSPACE h,
    fortnow_sipser_1988_coNP_not_in_IP.1,
    coUnaryLang_mem_pspace fsOracle,
    fortnow_sipser_1988_coNP_not_in_IP.2, ?_⟩
  intro heq
  have hps := coUnaryLang_mem_pspace fsOracle
  rw [← heq] at hps
  exact fortnow_sipser_1988_coNP_not_in_IP.2 hps

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (`TQBF^A` Collapsing Oracles vs. `fsOracle`) -/

/-- **Bridge 4 (`self_reducible_qbf_vs_fortnow_sipser_oracle_barrier`):**
Pairs `PNP.SelfReduciblePSPACE`'s `QBF`-collapsing oracle `bstarQBF` and its non-uniformity
refutation (`no_uniform_qbf_collapsing_solver`) with Fortnow–Sipser's relativized
`PSPACE^{fsOracle} ⊄ IP^{fsOracle}` separation. -/
theorem self_reducible_qbf_vs_fortnow_sipser_oracle_barrier :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    InOraclePSPACE fsOracle (CoUnaryLang fsOracle) ∧
    ¬ InOracleIP fsOracle (CoUnaryLang fsOracle) :=
  ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
    coUnaryLang_mem_pspace fsOracle,
    fortnow_sipser_1988_coNP_not_in_IP.2⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` & Bundled Fortnow–Sipser 1988 Atlas -/

/-- **Bundled Atlas Structure (`NonrelativizingIPFortnowSipser88Atlas`):**
Packages the complete Fortnow–Sipser 1988 non-relativization barrier (`co-NP^A ⊄ IP^A`,
`IP^A ≠ PSPACE^A`, `q = 2^n` sharpness, `NP^A ⊆ IP^A` asymmetry, `n = 3, 4` kernel-checked
witnesses) alongside all five live public repository bridges (`FiniteAutomata`,
`ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and clean
non-wrapper projections from `GrandBarrierSynthesis`). -/
structure NonrelativizingIPFortnowSipser88Atlas [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Prop where
  -- Flagship Fortnow–Sipser 1988 separation: `CoUnaryLang fsOracle ∈ co-NP^{fsOracle} \ IP^{fsOracle}`.
  conp_not_in_ip :
    InOracleCoNP fsOracle (CoUnaryLang fsOracle) ∧ ¬ InOracleIP fsOracle (CoUnaryLang fsOracle)
  -- Non-relativization of `IP = PSPACE`: `IP^{fsOracle} ≠ PSPACE^{fsOracle}`.
  ip_ne_pspace :
    InOracleIP fsOracle ≠ InOraclePSPACE fsOracle
  -- Sharpness: `q(n) = 2 ^ n` decides `CoUnaryLang A` with zero error for every oracle `A`.
  exp_query_sharpness :
    ∀ A : Oracle, DecidesInOracleIP expCoUnaryVerifier A (CoUnaryLang A)
  -- Relativizing polarity asymmetry: `NP^A ⊆ IP^A` holds unconditionally for every oracle `A`.
  np_subset_ip_all_oracles :
    ∀ (A : Oracle) (L : Word → Prop), InOracleNP A L → InOracleIP A L
  -- Concrete `NP^A ∩ IP^A` witness `UnaryLang A`.
  unary_in_np_inter_ip :
    ∀ A : Oracle, InOracleNP A (UnaryLang A) ∧ InOracleIP A (UnaryLang A)
  -- Kernel-checked `n = 3` (`q = 2`, `3*2 < 8`) and `n = 4` (`q = 4`, `3*4 < 16`) witnesses.
  finite_witnesses_n3_n4 :
    (hitProb witnessVerifier3 witnessHonestProver emptyOracle (unaryWord 3) witnessWord3 = 1 / 4 ∧
      acceptProb witnessVerifier3 witnessHonestProver
        (insertOracle emptyOracle witnessWord3) (unaryWord 3) = 3 / 4) ∧
    (hitProb witnessVerifier4 witnessHonestProver emptyOracle (unaryWord 4) witnessWord4 = 1 / 4 ∧
      acceptProb witnessVerifier4 witnessHonestProver
        (insertOracle emptyOracle witnessWord4) (unaryWord 4) = 3 / 4)
  -- Bridge 1 (`PNP.FiniteAutomata`): every compiled DFA language lies in `IP^A` for every `A`.
  bridge_finite_automata :
    ∀ (words : List Word) (A : Oracle),
      InOracleIP A (fun x => x ∈ (PNP.FiniteAutomata.compile words).accepts)
  -- Bridge 2 (`PNP.ComputablePeanoProof`): bounded Peano provability lies in `NP^A ∩ IP^A`.
  bridge_computable_peano :
    ∀ (a d b : ℕ) (A : Oracle),
      InOracleNP A (PeanoBoundedProvable a d b) ∧ InOracleIP A (PeanoBoundedProvable a d b)
  -- Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`): `PSPACE ⊆ NPSPACE` & complement-closed `APTIME`.
  bridge_cks_aptime_pspace :
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))
  -- Bridge 4 (`PNP.SelfReduciblePSPACE`): `bstarQBF` collapsing oracle & uniform refutation.
  bridge_self_reducible_pspace :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x))
  -- Bridge 5a (`PNP.GrandBarrierSynthesis` constructive choice-free core, clean projections):
  -- active-variable SAT equivalence and Shannon non-uniform lower bound `diagonalHardLang ∉ P/poly`.
  bridge_grand_constructive_core :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang
  -- Bridge 5b (`PNP.GrandBarrierSynthesis` four-barrier synthesis, relativization & natural proofs):
  bridge_grand_four_barriers :
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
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
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))

/-- **Master Theorem (`nonrelativizing_ip_fortnow_sipser_88_atlas`):**
Constructs the complete `NonrelativizingIPFortnowSipser88Atlas` uniting the Fortnow–Sipser
1988 non-relativization barrier for `IP = PSPACE` with all five public `PNP` bridges. -/
theorem nonrelativizing_ip_fortnow_sipser_88_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    NonrelativizingIPFortnowSipser88Atlas := by
  have hcons := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hcks := cks_aptime_pspace_vs_fortnow_sipser_barrier
  have hsr := self_reducible_qbf_vs_fortnow_sipser_oracle_barrier
  have hw3 := witness_n3_fortnow_sipser_decide
  have hw4 := witness_n4_fortnow_sipser_decide
  refine
    { conp_not_in_ip := fortnow_sipser_1988_coNP_not_in_IP
      ip_ne_pspace := hcks.2.2.2.2.2.2
      exp_query_sharpness := fun A => (exp_query_verifier_decides_coUnary A).2.2
      np_subset_ip_all_oracles := np_relativizes_inside_ip
      unary_in_np_inter_ip := unaryLang_mem_np_inter_ip
      finite_witnesses_n3_n4 :=
        ⟨⟨hw3.2.2.2.2.1, hw3.2.2.2.2.2.2.1⟩, ⟨hw4.2.2.2.2.1, hw4.2.2.2.2.2.2.1⟩⟩
      bridge_finite_automata := compiled_dfa_in_oracleIP
      bridge_computable_peano := fun a d b A =>
        let h := peano_bounded_provable_in_np_and_ip a d b A
        ⟨h.1, h.2.1⟩
      bridge_cks_aptime_pspace := ⟨hcks.1, hcks.2.1⟩
      bridge_self_reducible_pspace := ⟨hsr.1, hsr.2.1⟩
      bridge_grand_constructive_core := ⟨hcons.1, hcons.2.1⟩
      bridge_grand_four_barriers :=
        ⟨⟨hfour.1.1.1, hfour.1.1.2.1, hfour.1.1.2.2.1, hfour.1.1.2.2.2.1,
          hfour.1.1.2.2.2.2.1⟩, hfour.2.1.1⟩ }

end PNP.FS88
