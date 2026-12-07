/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ko88ExactKLevelHierarchyTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Ko (1988) Exact `k`-Level Relativized Polynomial Hierarchy Atlas

This atlas integrates the formalization of Ker-I Ko,
*"Relativized polynomial time hierarchies having exactly `k` levels"*
(*Proceedings of the 20th Annual ACM Symposium on Theory of Computing (STOC '88)*, pp. 245–253,
`doi:10.1145/62212.62235`) with five live structural bridges across the `PNP` library:

1. **Finite-Automata Prefix Compilation (`PNP.FiniteAutomata`, Section 1):**
   Compiles every length-`≤ m` prefix slice of any oracle `A` — in particular Ko's exact-depth
   limit oracles `koOracle hk` and alternating-tree test languages `koDiagLang k (koOracle hk)` —
   into a concrete product-union `DFA` (`koPrefixDFA A m`), proving exact prefix recognition and
   regularity of every finite slice in contrast with the asymptotic `Σ_k \ Π_k` separation.
2. **Primitive-Recursive Peano Proof Verification (`PNP.ComputablePeanoProof`, Section 2):**
   Defines the binary Peano proof oracle `peanoProofBinaryOracle φ`, proves exact equivalence with
   `Bootstrapping.Proof Peano (bitsToNat w) φ` via `checkProofPeanoNat_iff`, certifies bounded-length
   proofs via `koPrefixDFA`, and pairs `primrecPred_proof_peano` / `primrecRel_proof_peano` with
   Ko's exact-depth relativized hierarchy family.
3. **Bounded-Alternation `sigmaATM` & `PSPACE` Path-Replay (`PNP.CKSAPTimeEqPSPACETheorem`,
   Section 3):**
   Proves the exact quantifier equivalence `evalQuant_iff_cks_QPred` for every depth `k`, width `w`,
   and polarity `pol`, compiling every `OracleMachine.acceptsAlt k pol A x` (including `koDiagLang`)
   directly into CKS's `sigmaATM` and polynomial-stack binary path-replay evaluator `dfsEval`
   (stack depth `≤ k * (M.bound.eval |x| + 1)`), uniting CKS `APTIME = PSPACE` with Ko's
   `HasExactPHDepth` and `PSPACE^A = Σ_{k+1}^{P,A}` theorems.
4. **Self-Reducible `QBF` Bellman Local Consistency (`PNP.SelfReduciblePSPACE`, Section 4):**
   Compiles bounded-length `SelfReduciblePSPACE.qbfWord` slices via `koPrefixDFA` into a
   `BoundedQBFCandidate` that agrees with `evalQBF` and passes the 3-call Bellman local test
   `qbfLocalTest` on every quantified formula of encoded length `≤ m` (via
   `encodeQBF_restrict_length_lt`), paired with `passesQBFLocalTests_iff_correct` and Ko's
   `PSPACE^A = Σ_K^{P,A}` collapse oracles.
5. **Grand Complexity-Barrier Synthesis (`PNP.GrandBarrierSynthesis`, Section 5):**
   Unites Ko's Flagship Theorem 1 (exact collapse depth `K` for every `K : Nat`, plus all-levels
   relativization independence) and Flagship Theorem 2 (coding-depth sharpness, CNF width
   sharpness, exponential query-budget sharpness, and kernel-checked `decide` witnesses) with the
   choice-free constructive separations (active-variable SAT equivalence and Shannon's
   `¬ InPPoly diagonalHardLang`) and the four-barrier synthesis of `PNP.GrandBarrierSynthesis`
   (projecting strictly non-wrapper conjuncts).

## Scope Notes
- **Relativized machine model:** `P^A`, `Σ_k^{P,A}`, `Π_k^{P,A}`, `PH^A`, and `PSPACE^A` are
  formalized over explicit polynomial-clocked `WordProg` oracle programs (`OracleMachine`) with
  fixed-width alternating witness blocks (`evalQuant`) and alternating bit-quantifier DFS
  (`evalAltBits`, corresponding to `APTIME^A = PSPACE^A`).
- **Unconditional arbitrary-`k` switching engine:** The level-`k` separation and simultaneous
  `PSPACE` coding preservation (`ko88_exact_k_level_hierarchy`, `ko88_all_exact_depths`) hold
  unconditionally for every `k ≥ 1` (and every collapse depth `K : Nat`) via a self-contained
  finite-counting heterogeneous block Razborov Switching Lemma (`Omega`, `ExtOmega`,
  `het_block_switching_dnf`, `het_block_switching`) and `(k - 1)`-round simultaneous depth
  reduction (`iterate_simultaneous_reduction`).
- **Relativization scope:** All separations and collapses proved here are relativized oracle
  constructions demonstrating relativization independence of exact `PH` collapse at every level
  `K : Nat`; no unrelativized complexity separation is claimed.
-/

set_option autoImplicit false

namespace PNP.Ko88.Atlas

open PNP.Ko88

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Exact list of accepted words of length `≤ m` for an oracle `A`. -/
def koOraclePrefixList (A : Oracle) (m : Nat) : List Word :=
  (wordsUpTo m).filter (fun w => A w)

/-- Membership characterization of `koOraclePrefixList A m`. -/
theorem mem_koOraclePrefixList_iff (A : Oracle) (m : Nat) (w : Word) :
    w ∈ koOraclePrefixList A m ↔ w.length ≤ m ∧ A w = true := by
  simp [koOraclePrefixList, mem_wordsUpTo_iff]

/-- Compiles the length-`≤ m` accepted slice of any oracle `A` into a concrete product-union `DFA`
via `PNP.FiniteAutomata.compile`. -/
def koPrefixDFA (A : Oracle) (m : Nat) :
    DFA Bool (PNP.FiniteAutomata.ListState (koOraclePrefixList A m)) :=
  PNP.FiniteAutomata.compile (koOraclePrefixList A m)

/-- Exact language accepted by `koPrefixDFA A m`: precisely the words of length `≤ m`
accepted by `A`. -/
theorem koPrefixDFA_accepts_iff (A : Oracle) (m : Nat) (w : Word) :
    w ∈ (koPrefixDFA A m).accepts ↔ w.length ≤ m ∧ A w = true := by
  unfold koPrefixDFA
  rw [PNP.FiniteAutomata.compile_accepts, mem_koOraclePrefixList_iff]

/-- Executable DFA decider `decideWord (koOraclePrefixList A m)` agrees pointwise with `A` on all
words of length `≤ m`. -/
theorem koPrefixDFA_decides_upTo (A : Oracle) (m : Nat) {w : Word} (hw : w.length ≤ m) :
    PNP.FiniteAutomata.decideWord (koOraclePrefixList A m) w = A w := by
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff, mem_koOraclePrefixList_iff]
  exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩

/-- Every length-bounded slice `{w | |w| ≤ m ∧ A w = true}` of any oracle `A` is regular. -/
theorem koPrefix_slice_regular (A : Oracle) (m : Nat) :
    Language.IsRegular ({w : Word | w.length ≤ m ∧ A w = true} : Language Bool) := by
  have hset : ({w : Word | w.length ≤ m ∧ A w = true} : Language Bool) =
      ({input : Word | input ∈ koOraclePrefixList A m} : Language Bool) := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_koOraclePrefixList_iff]
  rw [hset]
  exact PNP.FiniteAutomata.list_language_regular (koOraclePrefixList A m)

/-- **Bridge 1 Summary (`FiniteAutomata`):**
Every finite length-`≤ m` prefix slice of Ko's exact-depth oracle `koOracle hk` and of its
separating language `koDiagLang k (koOracle hk)` compiles into an exact finite-state `DFA` and is
regular, contrasting finite-prefix regularity with the asymptotic `Σ_k \ Π_k` non-membership of
`koDiagLang k (koOracle hk)`. -/
theorem ko88_finite_automata_bridge {k : Nat} (hk : 1 ≤ k) :
    (∀ (m : Nat) (w : Word),
      w ∈ (koPrefixDFA (koOracle hk) m).accepts ↔ w.length ≤ m ∧ koOracle hk w = true) ∧
    (∀ (m : Nat) (w : Word),
      w ∈ (koPrefixDFA (koDiagLang k (koOracle hk)) m).accepts ↔
        w.length ≤ m ∧ koDiagLang k (koOracle hk) w = true) ∧
    (∀ m : Nat,
      Language.IsRegular
        ({w : Word | w.length ≤ m ∧ koDiagLang k (koOracle hk) w = true} : Language Bool)) ∧
    (InSigmaP k (koOracle hk) (koDiagLang k (koOracle hk)) ∧
      ¬ InPiP k (koOracle hk) (koDiagLang k (koOracle hk))) :=
  ⟨fun m w => koPrefixDFA_accepts_iff (koOracle hk) m w,
   fun m w => koPrefixDFA_accepts_iff (koDiagLang k (koOracle hk)) m w,
   fun m => koPrefix_slice_regular (koDiagLang k (koOracle hk)) m,
   ⟨koDiagLang_mem_sigmaP k (koOracle hk), koDiagLang_not_inPiP hk⟩⟩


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

/-- Prefix `DFA` certification of bounded-length Peano proofs: `koPrefixDFA` on
`peanoProofBinaryOracle φ` accepts `w` iff `w.length ≤ m` and `bitsToNat w` codes a `Peano`
proof of `φ`. -/
theorem peanoProof_prefix_dfa_certifies (φ m : Nat) (w : Word) :
    w ∈ (koPrefixDFA (peanoProofBinaryOracle φ) m).accepts ↔
      w.length ≤ m ∧
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano (bitsToNat w) φ := by
  rw [koPrefixDFA_accepts_iff, peanoProofBinaryOracle_iff]

/-- **Bridge 2 Summary (`ComputablePeanoProof`):**
Unites the primitive-recursive Peano proof verifier (`primrecPred_proof_peano`,
`primrecRel_proof_peano`), binary-word Peano proof semantics (`peanoProofBinaryOracle_iff`),
prefix-`DFA` proof certification (`peanoProof_prefix_dfa_certifies`), and Ko's complete
exact-depth relativized hierarchy family (`ko88_all_exact_depths`). -/
theorem ko88_peano_proof_bridge :
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    (∀ (φ : Nat) (w : Word),
      peanoProofBinaryOracle φ w = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano (bitsToNat w) φ) ∧
    (∀ (φ m : Nat) (w : Word),
      w ∈ (koPrefixDFA (peanoProofBinaryOracle φ) m).accepts ↔
        w.length ≤ m ∧
          FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
            FFL.FirstOrder.Arithmetic.Peano (bitsToNat w) φ) ∧
    (∀ K : Nat, ∃ A : Oracle,
      HasExactPHDepth A K ∧ (∀ L : Word → Bool, InPSPACE A L ↔ InSigmaP K A L)) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   peanoProofBinaryOracle_iff,
   peanoProof_prefix_dfa_certifies,
   ko88_all_exact_depths⟩


/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- Exact quantifier equivalence between Ko's alternating fixed-width quantifier evaluator
`evalQuant` and CKS's `CKSAPTimeEqPSPACETheorem.QPred` at every depth `k`, width `w`, and
leading polarity `pol`. -/
theorem evalQuant_iff_cks_QPred (w : Nat) (pred : List Word → Bool) :
    ∀ (k : Nat) (pol : Bool) (acc : List Word),
      evalQuant w pred k pol acc ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred w pred k pol acc
  | 0, _, _ => Iff.rfl
  | k + 1, true, acc => by
    simp only [evalQuant, PNP.CKSAPTimeEqPSPACETheorem.QPred]
    exact exists_congr (fun y => and_congr_right (fun _ =>
      evalQuant_iff_cks_QPred w pred k false (acc ++ [y])))
  | k + 1, false, acc => by
    simp only [evalQuant, PNP.CKSAPTimeEqPSPACETheorem.QPred]
    exact forall_congr' (fun y => imp_congr_right (fun _ =>
      evalQuant_iff_cks_QPred w pred k true (acc ++ [y])))

/-- Direct compilation of any `OracleMachine` at alternation depth `k`, leading polarity `pol`,
oracle `A`, and input `x` into CKS's quantifier-block alternating machine `sigmaATM` and its
polynomial-space binary path-replay evaluator `dfsEval`. -/
theorem oracleMachine_cks_sigmaATM_bridge (M : OracleMachine) (k : Nat) (pol : Bool)
    (A : Oracle) (x : Word) :
    let t := M.bound.eval x.length
    let V : List Word → Bool := fun ys => evalProgBool A t t M.prog (x :: ys)
    let atm := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM t V
    (atm.eval (k * (t + 1)) ⟨k, pol, [], []⟩ = true ↔ M.acceptsAlt k pol A x) ∧
    (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval atm ⟨k, pol, [], []⟩ (k * (t + 1)) [] = true ↔
      M.acceptsAlt k pol A x) ∧
    (∀ t' q,
      PNP.CKSAlternatingTimeVsSpaceCore.Calls atm ⟨k, pol, [], []⟩ (k * (t + 1)) [] t' q →
        q.length ≤ k * (t + 1) ∧ ∀ i ∈ q, i < 2) := by
  intro t V atm
  have hev := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval t V k pol []
  have hdsp := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace t V k pol
  have hiff : M.acceptsAlt k pol A x ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred t V k pol [] :=
    evalQuant_iff_cks_QPred t V k pol []
  exact ⟨hev.trans hiff.symm, hdsp.1.trans hiff.symm, hdsp.2⟩

/-- **Bridge 3 Summary (`CKSAPTimeEqPSPACETheorem`):**
Every `Σ_k^{P,A}` and `Π_k^{P,A}` oracle computation in Ko's hierarchy — including the canonical
separating language `koDiagLang k (koOracle hk)` — compiles directly into CKS's `sigmaATM` and
`dfsEval` with binary stack bound `≤ k * (M.bound.eval |x| + 1)`, while `koOracle hk` realizes
exact collapse depth `k + 1` with `PSPACE^{koOracle hk} = Σ_{k+1}^{P, koOracle hk}`. -/
theorem ko88_cks_aptime_pspace_bridge {k : Nat} (hk : 1 ≤ k) :
    (∀ (M : OracleMachine) (pol : Bool) (A : Oracle) (x : Word),
      let t := M.bound.eval x.length
      let V : List Word → Bool := fun ys => evalProgBool A t t M.prog (x :: ys)
      let atm := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM t V
      (atm.eval (k * (t + 1)) ⟨k, pol, [], []⟩ = true ↔ M.acceptsAlt k pol A x) ∧
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval atm ⟨k, pol, [], []⟩ (k * (t + 1)) [] = true ↔
        M.acceptsAlt k pol A x) ∧
      (∀ t' q,
        PNP.CKSAlternatingTimeVsSpaceCore.Calls atm ⟨k, pol, [], []⟩ (k * (t + 1)) [] t' q →
          q.length ≤ k * (t + 1) ∧ ∀ i ∈ q, i < 2)) ∧
    (∃ M : OracleMachine, ∀ x : Word,
      let t := M.bound.eval x.length
      let V : List Word → Bool := fun ys => evalProgBool (koOracle hk) t t M.prog (x :: ys)
      let atm := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM t V
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval atm ⟨k, true, [], []⟩ (k * (t + 1)) [] = true ↔
        koDiagLang k (koOracle hk) x = true) ∧
    HasExactPHDepth (koOracle hk) (k + 1) := by
  obtain ⟨M, hM⟩ := koDiagLang_mem_sigmaP k (koOracle hk)
  have hfront := hasExactPHDepth_of_frontier hk (koOracle hk)
    ⟨koDiagLang k (koOracle hk), koDiagLang_mem_sigmaP k (koOracle hk), koDiagLang_not_inPiP hk⟩
    (codingConsistent_implies_pspace_subset_sigmaP_succ (koOracle_codingConsistent hk))
  refine ⟨fun M pol A x => oracleMachine_cks_sigmaATM_bridge M k pol A x, ⟨M, fun x => ?_⟩,
    hfront.1⟩
  exact (oracleMachine_cks_sigmaATM_bridge M k true (koOracle hk) x).2.1.trans (hM x).symm


/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- Local Bellman soundness of the prefix `DFA` compiled from `SelfReduciblePSPACE.qbfWord`:
for every length cutoff `m`, querying `decideWord (koOraclePrefixList qbfWord m)` on
`encodeQBF qs f` produces `some (evalQBF qs f)` AND passes the 3-call Bellman local test
`SelfReduciblePSPACE.qbfLocalTest` on every quantified formula of encoded length `≤ m`
(using strict bit-length shrinkage `encodeQBF_restrict_length_lt`). -/
theorem qbf_prefix_dfa_local_bellman (m : Nat) :
    let cand : PNP.SelfReduciblePSPACE.BoundedQBFCandidate :=
      fun qs f =>
        some (PNP.FiniteAutomata.decideWord
          (koOraclePrefixList PNP.SelfReduciblePSPACE.qbfWord m)
          (PNP.SelfReduciblePSPACE.encodeQBF qs f))
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      (PNP.SelfReduciblePSPACE.encodeQBF qs f).length ≤ m →
      cand qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      PNP.SelfReduciblePSPACE.qbfLocalTest cand qs f = true := by
  intro cand qs f hlen
  have hcand_eq : ∀ (qs' : List Bool) (f' : PNP.FiniteSearch.Formula qs'.length),
      (PNP.SelfReduciblePSPACE.encodeQBF qs' f').length ≤ m →
      cand qs' f' = some (PNP.SelfReduciblePSPACE.evalQBF qs' f') := by
    intro qs' f' hlen'
    dsimp only [cand]
    rw [koPrefixDFA_decides_upTo PNP.SelfReduciblePSPACE.qbfWord m hlen',
      PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF]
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
Unites prefix-`DFA` Bellman local consistency for `SelfReduciblePSPACE.qbfWord`
(`qbf_prefix_dfa_local_bellman`), the global Bellman characterization
`SelfReduciblePSPACE.passesQBFLocalTests_iff_correct`, and Ko's exact-depth `PSPACE^A = Σ_K^{P,A}`
collapse theorem across all `K : Nat`. -/
theorem ko88_self_reducible_qbf_bridge :
    (∀ (m : Nat) (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      (PNP.SelfReduciblePSPACE.encodeQBF qs f).length ≤ m →
      PNP.SelfReduciblePSPACE.qbfLocalTest
        (fun qs' f' =>
          some (PNP.FiniteAutomata.decideWord
            (koOraclePrefixList PNP.SelfReduciblePSPACE.qbfWord m)
            (PNP.SelfReduciblePSPACE.encodeQBF qs' f')))
        qs f = true) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ K : Nat, ∃ A : Oracle,
      HasExactPHDepth A K ∧ (∀ L : Word → Bool, InPSPACE A L ↔ InSigmaP K A L)) :=
  ⟨fun m qs f hlen => (qbf_prefix_dfa_local_bellman m qs f hlen).2,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   ko88_all_exact_depths⟩


/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` -/

/-- **Grand Ko (1988) × Complexity-Barrier Atlas Synthesis:**
Consolidates:
1. Ko's Flagship Theorem 1: exact collapse depth `k + 1` with `Σ_k ≠ Π_k` and
   `PSPACE = Σ_{k+1}` for every `k ≥ 1`, complete exact-depth family for every `K : Nat`, and
   all-levels relativization independence;
2. Ko's Flagship Theorem 2: coding-depth sharpness (`coding_too_shallow_collapses_level_k`),
   CNF width sharpness (`fullOrCNF_sharpness`), exponential query-budget sharpness
   (`exp_queries_break_fooling`), and kernel-checked `decide` witnesses;
3. Live `CKSAPTimeEqPSPACETheorem` (`sigmaATM` / `dfsEval`) and `SelfReduciblePSPACE`
   (`passesQBFLocalTests_iff_correct`) bridges;
4. Choice-free constructive separations from `GrandBarrierSynthesis` (active-variable SAT
   equivalence and Shannon's `¬ InPPoly diagonalHardLang`, strictly non-wrapper conjuncts);
5. Core four-barrier synthesis results from `GrandBarrierSynthesis` (relativization,
   Razborov–Rudich natural proofs, and indirect diagonalization quartic tableau bounds). -/
theorem ko88_grand_barrier_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Ko (1988) Flagship Theorem 1 & All-Levels Relativization Independence:
    ((∀ {k : Nat}, 1 ≤ k → ∃ A : Oracle,
        InSigmaP k A (koDiagLang k A) ∧
        ¬ InPiP k A (koDiagLang k A) ∧
        HasExactPHDepth A (k + 1) ∧
        (∀ L : Word → Bool, InPSPACE A L ↔ InSigmaP (k + 1) A L)) ∧
      (∀ K : Nat, ∃ A : Oracle,
        HasExactPHDepth A K ∧ (∀ L : Word → Bool, InPSPACE A L ↔ InSigmaP K A L)) ∧
      (∀ K : Nat, ∃ A_col A_sep : Oracle,
        HasExactPHDepth A_col K ∧
        (∀ L : Word → Bool, InPSPACE A_col L ↔ InSigmaP K A_col L) ∧
        HasExactPHDepth A_sep (K + 1) ∧
        (∃ L : Word → Bool, InSigmaP (K + 1) A_sep L ∧ ¬ InSigmaP K A_sep L) ∧
        (1 ≤ K → ∃ L : Word → Bool, InSigmaP K A_sep L ∧ ¬ InPiP K A_sep L))) ∧
    -- (2) Ko (1988) Flagship Theorem 2 (Sharpness & Kernel-Checked Witnesses):
    ((∀ {k : Nat}, 1 ≤ k → ∀ A : Oracle, CodingConsistent (k - 1) A →
        (∀ L, InPSPACE A L ↔ InSigmaP k A L) ∧
        (∀ L, InSigmaP k A L ↔ InPiP k A L) ∧
        (∀ L, InPH A L ↔ InSigmaP k A L)) ∧
      (∀ m : Nat, AltCircuit.maxWidth 0 false (fullOrCNF m) = m ∧
        ∀ α : Fin m → Bool, AltCircuit.eval α 0 false (fullOrCNF m) = (List.finRange m).any α) ∧
      (∀ (ws : List Nat) (pol : Bool) (addr : List Word → Word) (acc : List Word),
        (∀ A : Oracle, (koTreeDT ws pol addr acc).eval A =
          evalKoTree ws pol (fun ys => A (addr ys)) acc) ∧
        (koTreeDT ws pol addr acc).depth ≤ (ws.map (2 ^ ·)).prod)) ∧
    -- (3) CKS `sigmaATM` / `dfsEval` & Self-Reducible `QBF` Bridges:
    ((∀ (M : OracleMachine) (k : Nat) (pol : Bool) (A : Oracle) (x : Word),
        let t := M.bound.eval x.length
        let V : List Word → Bool := fun ys => evalProgBool A t t M.prog (x :: ys)
        let atm := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM t V
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval atm ⟨k, pol, [], []⟩ (k * (t + 1)) [] = true ↔
          M.acceptsAlt k pol A x) ∧
      (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f)))) ∧
    -- (4) GrandBarrierSynthesis Constructive Choice-Free Core (non-wrapper conjuncts):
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
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun hk => ko88_exact_k_level_hierarchy hk,
          ko88_all_exact_depths,
          ko88_relativization_independence_all_levels⟩,
    ko88_sharpness_and_witnesses,
    ⟨fun M k pol A x => (oracleMachine_cks_sigmaATM_bridge M k pol A x).2.1,
     PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct⟩,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩,
     h4b.2.1.1,
     h4b.2.2.1.1⟩⟩

end PNP.Ko88.Atlas
