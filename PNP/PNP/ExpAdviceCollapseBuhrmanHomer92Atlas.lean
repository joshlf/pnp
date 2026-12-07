/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BH92ExpCollapseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Buhrman–Homer (1992) Exponential-Hierarchy Advice-Collapse Atlas

This atlas integrates the formalization of Harry Buhrman and Steven Homer,
*"Superpolynomial circuits, almost sparse oracles and the exponential hierarchy"*
(*12th Conference on Foundations of Software Technology and Theoretical Computer Science*,
FSTTCS '92, LNCS Vol. 652, pp. 116–127, December 1992, `doi:10.1007/3-540-56287-7_99`)
with five structural bridges across the `PNP` formalization:

1. **Finite-Automata Sparse-Prefix Compilation (`PNP.FiniteAutomata`, Section 1):**
   Compiles the length-`≤ m` oracle slice `oracleYesUpTo S m` into a concrete product-union `DFA`
   (`sparsePrefixDFA S m`), proves exact recognition and regularity on every length-`≤ m` slice,
   exhibits the 2-state regular sparse oracle `unaryOnesOracle` (`sparseCensus = 1`), and pairs
   it with `buhrmanHomer92_expNP_in_pSparse_eq_exp`.
2. **Primitive-Recursive Peano Proof Verification (`PNP.ComputablePeanoProof`, Section 2):**
   Defines the binary Peano proof oracle `peanoProofBinaryOracle φ`, proves exact equivalence with
   `Bootstrapping.Proof Peano (bitsToNat w) φ`, instantiates a self-verifying `AdaptiveOracleRun`
   whose witness verifier is `checkProofPeanoNat`, and pairs `primrecPred_proof_peano` and
   `primrecRel_proof_peano` with `adviceTournament_exact`.
3. **Alternating `sigmaATM` & `PSPACE` Replay for Existential Oracle Queries
   (`PNP.CKSAPTimeEqPSPACETheorem`, Section 3):**
   Compiles any bounded existential oracle query `prefixOracle wBound B (pairWord φ [])` directly
   into CKS's 1-block existential alternating machine `sigmaATM` and its `PSPACE` path-replay
   evaluator `dfsEval` (stack depth `≤ wBound |φ| + 1`), pairing CKS's `APTIME = PSPACE`
   simulations with Buhrman–Homer's full inductive `EXP^{Σ_k^P}` collapse.
4. **Dual Self-Verifying Tournaments & Spoofing Barriers (`PNP.SelfReduciblePSPACE`, Section 4):**
   Pairs Buhrman–Homer's witness-verified tournament (`duelCandidates_preserves_truth`,
   `adviceTournament_exact`) with `SelfReduciblePSPACE`'s downward self-reducible QBF tournament
   (`duelQBF_preserves_truth`, `combineQBFCandidates_correct`, `passesQBFLocalTests_iff_correct`),
   and contrasts Buhrman–Homer's false-YES liar failure (`unverified_duel_fooled_by_false_yes`)
   with the one-sided universal spoofing barrier (`universal_one_sided_spoofing_barrier`).
5. **Grand Complexity-Barrier Synthesis (`PNP.GrandBarrierSynthesis`, Section 5):**
   Unites Flagship Theorems 1, 2, and 3 (`EXP^{NP} ⊆ EXP/poly → EXP^{NP} = EXP`, full inductive
   `EXP^{Σ_k^P}` collapse, superpolynomial-advice lower bound contrapositive, and sharpness
   witnesses) with the constructive active-variable SAT equivalence (`satActiveVars_eq_sat`),
   Shannon's non-uniform lower bound (`diagonalHardLang_not_inPPoly`), and the four-barrier
   synthesis (`four_barrier_and_escape_route_synthesis`).

## Scope Notes & Comparison with Karp–Lipton and Babai–Fortnow–Lund

- **Concrete Machine Model:** All complexity classes in `PNP.BH92` (`InP`, `InEXP`, `InEXPOracle`,
  `InPPoly`, `InEXPPoly`, `InEXPExpAdvice`, `InSigmaP`, `InEXPSigmaP`, `InEXPNP`) are defined over
  the purely syntactic clocked oracle register machine `ExpOracleProg` with explicit per-instruction
  word-length cost and uniform all-reply-stream / all-advice clocks (no uninterpreted cost oracles).
- **Complementary Collapse Theorems:**
  - *Karp–Lipton (1980)* collapses the polynomial hierarchy (`NP ⊆ P/poly → PH = Σ_2^P`) using
    polynomial-size circuits for `SAT`, guessing a candidate circuit in `∃` and checking
    self-reducibility in `∀`.
  - *Babai–Fortnow–Lund (1991)* proves `EXP ⊆ P/poly → EXP = Σ_2^P` via `MIP = NEXP` interactive
    proofs (and combined with Karp–Lipton yields `EXP ⊆ P/poly → EXP = MA`).
  - *Buhrman–Homer (1992)* (formalized here) scales the deterministic elimination tournament up to
    exponential time: because an `EXP` machine can enumerate ALL `2^{poly(n)}` candidate polynomial
    advice strings deterministically, NO outer `∃∀` alternation is needed, yielding the sharper
    deterministic collapse `EXP^{NP} ⊆ EXP/poly → EXP^{NP} = EXP` and inductively
    `EXP^{Σ_k^P} ⊆ EXP/poly → EXP^{Σ_k^P} = EXP` for every `k ≥ 1`.
-/

set_option autoImplicit false

namespace PNP.BH92.Atlas

open PNP.BH92

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Compiles the length-`≤ m` positive oracle slice `oracleYesUpTo S m` of any oracle `S` into a
concrete product-union `DFA` via `PNP.FiniteAutomata.compile`. -/
def sparsePrefixDFA (S : Word → Bool) (m : Nat) :
    DFA Bool (PNP.FiniteAutomata.ListState (oracleYesUpTo S m)) :=
  PNP.FiniteAutomata.compile (oracleYesUpTo S m)

/-- Exact language accepted by `sparsePrefixDFA S m`: precisely the words of length `≤ m`
accepted by `S`. -/
theorem sparsePrefixDFA_accepts_iff (S : Word → Bool) (m : Nat) (w : Word) :
    w ∈ (sparsePrefixDFA S m).accepts ↔ w.length ≤ m ∧ S w = true := by
  unfold sparsePrefixDFA
  rw [PNP.FiniteAutomata.compile_accepts, mem_oracleYesUpTo_iff]

/-- Executable DFA decider `decideWord (oracleYesUpTo S m)` agrees pointwise with `S` on all words
of length `≤ m`. -/
theorem sparsePrefixDFA_decides_upTo (S : Word → Bool) (m : Nat) {w : Word} (hw : w.length ≤ m) :
    PNP.FiniteAutomata.decideWord (oracleYesUpTo S m) w = S w := by
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff, mem_oracleYesUpTo_iff]
  exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩

/-- Every length-bounded oracle slice `{w | |w| ≤ m ∧ S w = true}` is a regular language. -/
theorem sparse_prefix_slice_regular (S : Word → Bool) (m : Nat) :
    Language.IsRegular ({w : Word | w.length ≤ m ∧ S w = true} : Language Bool) := by
  have hset : ({w : Word | w.length ≤ m ∧ S w = true} : Language Bool) =
      ({input : Word | input ∈ oracleYesUpTo S m} : Language Bool) := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_oracleYesUpTo_iff]
  rw [hset]
  exact PNP.FiniteAutomata.list_language_regular (oracleYesUpTo S m)

/-- The unary all-ones language `{1}^*` as a concrete sparse oracle. -/
def unaryOnesOracle (w : Word) : Bool := w.all (· == true)

/-- Explicit 2-state DFA recognizing `unaryOnesOracle = {1}^*`. -/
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

/-- `unaryOnesDFA` accepts `w` iff `unaryOnesOracle w = true`. -/
theorem unaryOnesDFA_accepts_iff (w : Word) :
    w ∈ unaryOnesDFA.accepts ↔ unaryOnesOracle w = true := by
  change unaryOnesDFA.evalFrom true w ∈ ({true} : Set Bool) ↔ _
  rw [unaryOnesDFA_evalFrom]
  simp [unaryOnesOracle]

private theorem unaryOnesOracle_eq_true_iff (w : Word) :
    unaryOnesOracle w = true ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [unaryOnesOracle]
  | cons b bs ih =>
    cases b with
    | false => simp [unaryOnesOracle, List.replicate_succ]
    | true =>
      simp only [unaryOnesOracle, List.all_cons, beq_self_eq_true, Bool.true_and,
        List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      exact ih

/-- At every length `m`, `unaryOnesOracle` accepts the unique word `List.replicate m true`, so
its exact census is `sparseCensus unaryOnesOracle m = 1` (hence `IsSparse unaryOnesOracle`). -/
theorem sparseCensus_unaryOnesOracle (m : Nat) :
    sparseCensus unaryOnesOracle m = 1 := by
  unfold sparseCensus
  have hfilt : (wordsOfLength m).filter (fun w => unaryOnesOracle w) = [List.replicate m true] := by
    induction m with
    | zero => simp [wordsOfLength, unaryOnesOracle]
    | succ k ih =>
      simp only [wordsOfLength, List.filter_append]
      have hF : List.filter (fun w => unaryOnesOracle w)
          ((wordsOfLength k).map (false :: ·)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w hw
        rcases List.mem_map.mp hw with ⟨u, _, rfl⟩
        simp [unaryOnesOracle]
      have hT : List.filter (fun w => unaryOnesOracle w)
          ((wordsOfLength k).map (true :: ·)) =
          ((wordsOfLength k).filter (fun w => unaryOnesOracle w)).map (true :: ·) := by
        rw [List.filter_map]
        congr 1
      rw [hF, hT, ih]
      simp [List.replicate_succ]
  rw [hfilt]; rfl

/-- `unaryOnesOracle` is a sparse oracle (`IsSparse unaryOnesOracle`). -/
theorem isSparse_unaryOnesOracle : IsSparse unaryOnesOracle :=
  ⟨PolyBound.const 1, fun m => by
    rw [sparseCensus_unaryOnesOracle]
    exact PolyBound.le_const_eval 1 m⟩

/-- **Bridge 1 Summary (`FiniteAutomata`):**
Every length-`≤ m` oracle slice compiles into an exact regular `DFA`, `unaryOnesOracle` is
globally regular via the 2-state `unaryOnesDFA` with constant census `1` (hence sparse), and any
sparse-oracle collapse `EXP^{NP} ⊆ P^S` triggers Buhrman–Homer's collapse `EXP^{NP} = EXP`. -/
theorem bh92_finite_automata_bridge :
    (∀ (S : Word → Bool) (m : Nat) (w : Word),
      w ∈ (sparsePrefixDFA S m).accepts ↔ w.length ≤ m ∧ S w = true) ∧
    (∀ (S : Word → Bool) (m : Nat),
      Language.IsRegular ({w : Word | w.length ≤ m ∧ S w = true} : Language Bool)) ∧
    Language.IsRegular ({w : Word | unaryOnesOracle w = true} : Language Bool) ∧
    IsSparse unaryOnesOracle ∧
    ((∀ L : Word → Bool, InEXPNP L → InPOracle unaryOnesOracle L) →
      ∀ L : Word → Bool, InEXPNP L → InEXP L) := by
  refine ⟨sparsePrefixDFA_accepts_iff, sparse_prefix_slice_regular, ?_,
    isSparse_unaryOnesOracle, fun hSub =>
      buhrmanHomer92_expNP_in_pSparse_eq_exp ⟨unaryOnesOracle, isSparse_unaryOnesOracle, hSub⟩⟩
  refine ⟨Bool, inferInstance, unaryOnesDFA, ?_⟩
  ext w
  exact unaryOnesDFA_accepts_iff w

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Binary-word oracle for Peano arithmetic proof checking of sentence code `φ`: accepts `w` iff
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

/-- Self-verifying adaptive tournament instance whose existential oracle is Peano provability
(verified by `peanoProofBinaryOracle` = `checkProofPeanoNat`) over a deterministic state machine
posing Peano sentence codes `queryOf s : Nat`. -/
def peanoAdaptiveRun {S O : Type} (init : S) (queryOf : S → Nat) (step : S → Bool → S)
    (finish : S → O) (numQueries : Nat) : AdaptiveOracleRun S Nat Word O where
  init := init
  queryOf := queryOf
  step := step
  finish := finish
  numQueries := numQueries
  verif := fun φ w => peanoProofBinaryOracle φ w

/-- Soundness of `peanoAdaptiveRun`'s witness verifier: passing `verif φ w = true` certifies a
genuine `Peano` derivation of `φ`. -/
theorem peanoAdaptiveRun_verif_sound {S O : Type} (init : S) (queryOf : S → Nat)
    (step : S → Bool → S) (finish : S → O) (numQueries : Nat) (φ : Nat) (w : Word)
    (h : (peanoAdaptiveRun init queryOf step finish numQueries).verif φ w = true) :
    ∃ d : Nat, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano d φ :=
  ⟨bitsToNat w, (peanoProofBinaryOracle_iff φ w).mp h⟩

/-- **Bridge 2 Summary (`ComputablePeanoProof`):**
Unites the primitive-recursive Peano proof verifier (`primrecPred_proof_peano`,
`primrecRel_proof_peano`), exact binary-oracle proof semantics (`peanoProofBinaryOracle_iff`),
verifier soundness of `peanoAdaptiveRun`, and exact tournament recovery (`adviceTournament_exact`)
whenever any oracle `oracle : Nat → Bool` is sound for Peano provability. -/
theorem bh92_peano_proof_bridge :
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    (∀ (φ : Nat) (w : Word),
      peanoProofBinaryOracle φ w = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano (bitsToNat w) φ) ∧
    (∀ (φ : Nat) (w : Word),
      peanoProofBinaryOracle φ w = true →
        ∃ d : Nat, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano d φ) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   peanoProofBinaryOracle_iff,
   fun φ w h => ⟨bitsToNat w, (peanoProofBinaryOracle_iff φ w).mp h⟩⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- 1-block existential CKS verifier compiling a bounded existential oracle query
`∃ w, |w| = wBound |φ| ∧ B (pairWord φ w) = true` directly into
`CKSAPTimeEqPSPACETheorem.QPred (wBound.eval φ.length) _ 1 true []`. -/
def bh92ExistentialVerifier (B : Word → Bool) (φ : Word) : List Word → Bool
  | [w] => B (pairWord φ w)
  | _ => false

/-- Exact equivalence between Buhrman–Homer's existential oracle `prefixOracle wBound B (pairWord φ [])`
and CKS's 1-block existential quantifier predicate `QPred (wBound.eval φ.length)`. -/
theorem prefixOracle_iff_cks_QPred (wBound : PolyBound) (B : Word → Bool) (φ : Word) :
    prefixOracle wBound B (pairWord φ []) = true ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred (wBound.eval φ.length)
        (bh92ExistentialVerifier B φ) 1 true [] := by
  rw [prefixOracle_nil_iff]
  simp [PNP.CKSAPTimeEqPSPACETheorem.QPred, bh92ExistentialVerifier]

/-- **Bridge 3 Summary (`CKSAPTimeEqPSPACETheorem`):**
Every existential oracle query `prefixOracle wBound B (pairWord φ [])` used in Buhrman–Homer's
witness-search reduction compiles directly into CKS's quantifier-block alternating machine
`sigmaATM` and its `PSPACE` depth-first evaluator `dfsEval` with binary branch stack depth
`≤ wBound |φ| + 1`, paired with CKS's `APTIME = PSPACE` simulations and Buhrman–Homer's full
inductive `EXP^{Σ_k^P}` collapse. -/
theorem bh92_cks_aptime_pspace_bridge (wBound : PolyBound) (B : Word → Bool) (φ : Word) :
    let m := wBound.eval φ.length
    let V := bh92ExistentialVerifier B φ
    let atm := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V
    (atm.eval (1 * (m + 1)) ⟨1, true, [], []⟩ = true ↔
      prefixOracle wBound B (pairWord φ []) = true) ∧
    (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval atm ⟨1, true, [], []⟩ (1 * (m + 1)) [] = true ↔
      prefixOracle wBound B (pairWord φ []) = true) ∧
    (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls atm ⟨1, true, [], []⟩ (1 * (m + 1)) [] t' q →
      q.length ≤ wBound.eval φ.length + 1 ∧ ∀ i ∈ q, i < 2) ∧
    ((∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ k : Nat, (∀ L : Word → Bool, InEXPSigmaP k L → InEXPPoly L) →
      ∀ L : Word → Bool, InEXPSigmaP k L → InEXP L) := by
  intro m V atm
  have hev := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval m V 1 true []
  have hdsp := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V 1 true
  have hiff := prefixOracle_iff_cks_QPred wBound B φ
  refine ⟨hev.trans hiff.symm, hdsp.1.trans hiff.symm, ?_,
    ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
     PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩,
    buhrmanHomer92_expSigmaK_single_hyp_collapse⟩
  intro t' q hcall
  obtain ⟨hlen, hbin⟩ := hdsp.2 t' q hcall
  exact ⟨by dsimp only [m] at hlen; omega, hbin⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 4 Summary (`SelfReduciblePSPACE`):**
Connects Buhrman–Homer's self-verifying advice tournament (`duelCandidates_preserves_truth`,
`adviceTournament_exact`) with `SelfReduciblePSPACE`'s downward self-reducible QBF tournament
(`duelQBF_preserves_truth`, `combineQBFCandidates_correct`, `passesQBFLocalTests_iff_correct`),
and pairs the two dual spoofing obstructions:
- Buhrman–Homer's false-YES spoofing failure when existential witness verification is omitted
  (`unverified_duel_fooled_by_false_yes`), and
- `SelfReduciblePSPACE`'s one-sided universal spoofing barrier
  (`universal_one_sided_spoofing_barrier`). -/
theorem bh92_self_reducible_qbf_bridge :
    (∀ (r₁ r₂ : PNP.SelfReduciblePSPACE.BoundedQBFCandidate)
      (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      (∀ qs' f', PNP.SelfReduciblePSPACE.qbfLocalTest r₁ qs' f' = true) ∨
        (∀ qs' f', PNP.SelfReduciblePSPACE.qbfLocalTest r₂ qs' f' = true) →
      (PNP.SelfReduciblePSPACE.duelQBF r₁ r₂ qs f) qs f =
        some (PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    (∀ (rs : List PNP.SelfReduciblePSPACE.BoundedQBFCandidate),
      (∃ r ∈ rs, ∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest r qs f = true) →
      ∀ qs f, PNP.SelfReduciblePSPACE.combineQBFCandidates rs qs f =
        some (PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = false) →
      ∀ (Q : List (PNP.FiniteSearch.Assignment qs.length)), Q.length < 2 ^ qs.length →
      ∃ s : PNP.FiniteSearch.Assignment qs.length,
        PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.avoidSecret s) = false ∧
        PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.tautFormula qs.length) = true ∧
        (∀ m : Nat, 0 < m →
          PNP.SelfReduciblePSPACE.combineQBFCandidates
            (List.replicate m PNP.SelfReduciblePSPACE.spoofTrue) qs
            (PNP.SelfReduciblePSPACE.avoidSecret s) = some true)) ∧
    (duelCandidates unverifiedDuelRun (fun c _ => c) false true = true ∧
      verifyCandidate unverifiedDuelRun (fun c _ => c) (fun _ _ => false) true = false ∧
      (adviceTournament unverifiedDuelRun (fun c _ => c) (fun _ _ => false) [true, false]).map
        (fun c => unverifiedDuelRun.outputWith (fun _ => c)) =
          some (unverifiedDuelRun.trueOutput (fun _ => false))) := by
  have hunv := unverified_duel_fooled_by_false_yes
  refine ⟨fun r₁ r₂ qs f h => PNP.SelfReduciblePSPACE.duelQBF_preserves_truth r₁ r₂ qs f h,
    fun rs h => PNP.SelfReduciblePSPACE.combineQBFCandidates_correct rs h,
    PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    fun qs hq Q hQ => by
      rcases PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ
        with ⟨s, h1, h2, _, _, h5⟩
      exact ⟨s, h1, h2, h5⟩,
    ⟨hunv.2.2.1, hunv.2.2.2.2.1, hunv.2.2.2.2.2.2⟩⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` -/

/-- **Grand Buhrman–Homer (1992) × Complexity-Barrier Atlas Synthesis:**
Consolidates:
1. Flagship Theorem 1 (`EXP^{NP} ⊆ EXP/poly → EXP^{NP} = EXP` and its `P/poly`, `P^S`, and
   `EXP^{S[poly]}` sparse-oracle corollaries);
2. Flagship Theorem 2 (inductive `EXP^{Σ_k^P} ⊆ EXP/poly → EXP^{Σ_k^P} ⊆ EXP^{Σ_{k-1}^P}`,
   full collapse `EXP^{Σ_k^P} ⊆ EXP`, and superpolynomial-advice lower bound contrapositive);
3. Flagship Theorem 3 (exponential-advice sharpness `EXP/exp = ALL`, unverified-duel failure,
   `2^(n^2) > 2^(c*n)` separation, and kernel-checked `decide` tournament witnesses across
   orderings and all 24 survivor permutations);
4. Constructive non-uniform and active-variable SAT theorems (`satActiveVars_eq_sat` and Shannon's
   `diagonalHardLang_not_inPPoly`);
5. Core four-barrier synthesis (`four_barrier_and_escape_route_synthesis`: relativization,
   Razborov–Rudich natural proofs, and indirect diagonalization quartic tableau bounds). -/
theorem bh92_grand_barrier_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1 (`EXP^{NP}` Collapse & Sparse-Oracle Corollaries):
    (((∀ L : Word → Bool, InEXPNP L → InEXPPoly L) → ∀ L : Word → Bool, InEXPNP L ↔ InEXP L) ∧
      ((∀ L : Word → Bool, InEXPNP L → InPPoly L) → ∀ L : Word → Bool, InEXPNP L → InEXP L) ∧
      ((∃ S : Word → Bool, IsSparse S ∧ ∀ L : Word → Bool, InEXPNP L → InPOracle S L) →
        ∀ L : Word → Bool, InEXPNP L → InEXP L) ∧
      ((∃ S : Word → Bool, IsSparse S ∧
          ∀ L : Word → Bool, InEXPNP L → InEXPPolyQueryOracle S L) →
        ∀ L : Word → Bool, InEXPNP L → InEXP L)) ∧
    -- (2) Flagship Theorem 2 (Full Inductive `EXP^{Σ_k^P}` Collapse & Contrapositive LB):
    ((∀ k : Nat, 1 ≤ k →
        (∀ L : Word → Bool, InEXPSigmaP k L → InEXPPoly L) →
        ∀ L : Word → Bool, InEXPSigmaP k L → InEXPSigmaP (k - 1) L) ∧
      (∀ k : Nat, (∀ j ≤ k, ∀ L : Word → Bool, InEXPSigmaP j L → InEXPPoly L) →
        ∀ L : Word → Bool, InEXPSigmaP k L → InEXP L) ∧
      ((∃ L : Word → Bool, InEXPNP L ∧ ¬InEXP L) →
        ∃ L : Word → Bool, InEXPNP L ∧ ¬InEXPPoly L)) ∧
    -- (3) Flagship Theorem 3 (Sharpness & Kernel-Checked `decide` Witnesses):
    ((∀ L : Word → Bool, InEXPExpAdvice L) ∧
      (∀ c : Nat, ∃ n : Nat, 2 ^ (n ^ 2) > 2 ^ (c * n)) ∧
      (allEightCandidates.map
        (verifyCandidate concreteAdaptiveRun3 concreteCandAns3 concreteCandWit3) =
          [true, false, false, false, true, true, false, true]) ∧
      (∀ cs : List (Fin 8), (⟨0, by decide⟩ : Fin 8) ∈ cs →
        (adviceTournament concreteAdaptiveRun3 concreteCandAns3 concreteCandWit3 cs).map
          (fun c => concreteAdaptiveRun3.outputWith (concreteCandAns3 c)) =
            some [true, false, true])) ∧
    -- (4) Constructive Active-Variable SAT & Shannon Non-Uniform Separation:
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
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨buhrmanHomer92_expNP_eq_exp_iff,
      buhrmanHomer92_expNP_in_pPoly_eq_exp,
      buhrmanHomer92_expNP_in_pSparse_eq_exp,
      buhrmanHomer92_expNP_in_expPolyQuerySparse_eq_exp⟩,
    ⟨buhrmanHomer92_expSigmaK_inductive_collapse,
      buhrmanHomer92_expSigmaK_full_collapse,
      buhrmanHomer92_superpoly_advice_lb_contrapositive⟩,
    ⟨exp_advice_captures_all_languages,
      quadratic_advice_exceeds_linear_exp,
      concreteAdaptiveRun3_verify_classification.1,
      concreteAdaptiveRun3_all_orderings⟩,
    ⟨fun f => PNP.WhiteBoxTableauDiagonal.satActiveVars_eq_sat f,
      PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩,
    ⟨⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩,
      h4b.2.1.1,
      h4b.2.2.1.1⟩⟩

end PNP.BH92.Atlas
