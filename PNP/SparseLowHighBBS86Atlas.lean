/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBS86LownessHighnessAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Balcázar–Book–Schöning Sparse-Oracle, Lowness, and Highness Atlas

This atlas integrates the formalization of Balcázar, Book, and Schöning,
*"Sparse Sets, Lowness and Highness"*, *SIAM Journal on Computing* **15**(3):739–747 (1986),
`doi:10.1137/0215053`, with five structural bridges across the `PNP` formalization:

1. **Finite-Automata Prefix Compilation (`PNP.FiniteAutomata`, Section 1):**
   Compiles the length-bounded sparse table `sparseTableList S m` into a concrete product-union
   `DFA` (`sparsePrefixDFA S m`), proving exact recognition on all words of length `≤ m`,
   regularity of every finite prefix slice, global 2-state regularity of `TallyOnes`, and the
   sharp contrast with the non-uniform computable tally set `diagTally ∉ P`.
2. **Primitive-Recursive Peano Proof Verification (`PNP.ComputablePeanoProof`, Section 2):**
   Defines the bounded-proof-length tally language `peanoProofBoundedTally φ`, proves that its
   unary membership at `1^n` is equivalent to `∃ d ≤ n, Proof Peano d φ` via
   `ComputablePeanoProof.checkProofPeanoNat_iff`, places `peanoProofBoundedTally φ` in `EL_2`
   via `bbs86_tally_in_EL2`, and connects it to `primrecPred_proof_peano` and `bbs86_sparse_np_in_L2`.
3. **Bounded-Alternation `sigmaATM` & `PSPACE` Path-Replay (`PNP.CKSAPTimeEqPSPACETheorem`,
   Section 3):**
   Constructs the exact unary-delimited fixed-width block decoder `decodeFixedBlock`, proves
   the level-for-level equivalence `evalAlt_iff_cks_QPred`, and compiles every `OracleAltMachine`
   instance at length `n` into `CKSAPTimeEqPSPACETheorem.sigmaATM` and its `PSPACE` path-replay
   evaluator `dfsEval` with explicit alternation-count invariant `SigmaInv` and stack bound
   `k * (m + 2)`.
4. **Dual-Advice `QBF` Bellman Self-Consistency (`PNP.SelfReduciblePSPACE`, Section 4):**
   Transfers the dual `(Sa, Pa)` Bellman advice-soundness mechanism from `BBS86SparsePHCollapseCore`
   directly onto `SelfReduciblePSPACE.evalQBF` and `encodeQBF` (using
   `encodeQBF_restrict_length_lt`), and connects it to `passesQBFLocalTests_iff_correct`.
5. **Grand Complexity-Barrier Synthesis (`PNP.GrandBarrierSynthesis`, Section 5):**
   Unites all four BBS86 flagships (`bbs86_sparse_oracle_ph_collapse_iff`, `bbs86_sparse_np_in_L2`,
   `bbs86_tally_in_EL2`, `bbs86_sparse_in_EL3`, `bbs86_low_high_disjoint_iff_ph_collapse_at_k`,
   `bbs86_sparse_np_highk_implies_ph_sigmak`, `fullSet_not_isSparse`, `p_strict_subset_ppoly`)
   with `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.BBS86.Atlas

open PNP.OracleCircuit (Word)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord)
open PNP.ConstructiveKarpLipton (emptyOracle wordsUpTo mem_wordsUpTo_iff)
open PNP.BBS86

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Compiles the length-`≤ m` prefix slice of any oracle `S` into an explicit finite-state
product-union `DFA` using `PNP.FiniteAutomata.compile`. -/
def sparsePrefixDFA (S : Word → Bool) (m : Nat) :
    DFA Bool (PNP.FiniteAutomata.ListState (sparseTableList S m)) :=
  PNP.FiniteAutomata.compile (sparseTableList S m)

/-- Exact language accepted by `sparsePrefixDFA S m`: precisely the words of length `≤ m`
accepted by `S`. -/
theorem sparsePrefixDFA_accepts_iff (S : Word → Bool) (m : Nat) (w : Word) :
    w ∈ (sparsePrefixDFA S m).accepts ↔ w.length ≤ m ∧ S w = true := by
  unfold sparsePrefixDFA
  rw [PNP.FiniteAutomata.compile_accepts]
  simp only [sparseTableList, List.mem_filter, mem_wordsUpTo_iff]

/-- Executable DFA decision on every word of length `≤ m` agrees pointwise with `S`. -/
theorem sparsePrefixDFA_decides_upTo (S : Word → Bool) (m : Nat) {w : Word} (hw : w.length ≤ m) :
    PNP.FiniteAutomata.decideWord (sparseTableList S m) w = S w := by
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff]
  simp only [sparseTableList, List.mem_filter, mem_wordsUpTo_iff]
  exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩

/-- Every length-bounded prefix slice `{w | |w| ≤ m ∧ S w = true}` is a regular language. -/
theorem sparse_prefix_slice_regular (S : Word → Bool) (m : Nat) :
    Language.IsRegular ({w : Word | w.length ≤ m ∧ S w = true} : Language Bool) := by
  have hset : ({w : Word | w.length ≤ m ∧ S w = true} : Language Bool) =
      ({input : Word | input ∈ sparseTableList S m} : Language Bool) := by
    ext w
    simp only [Set.mem_ofPred_eq, sparseTableList, List.mem_filter, mem_wordsUpTo_iff]
  rw [hset]
  exact PNP.FiniteAutomata.list_language_regular (sparseTableList S m)

/-- Explicit 2-state DFA recognizing the global unary tally language `TallyOnes = {1}^*`. -/
def tallyOnesDFA : DFA Bool Bool where
  step s b := s && b
  start := true
  accept := {true}

private theorem tallyOnesDFA_evalFrom (s : Bool) (w : Word) :
    tallyOnesDFA.evalFrom s w = (s && w.all (· == true)) := by
  induction w generalizing s with
  | nil => simp [tallyOnesDFA]
  | cons b bs ih =>
    rw [DFA.evalFrom_cons, ih]
    cases s <;> cases b <;> simp [tallyOnesDFA]

/-- `tallyOnesDFA` accepts a binary word `w` iff `TallyOnes w = true`. -/
theorem tallyOnesDFA_accepts_iff (w : Word) :
    w ∈ tallyOnesDFA.accepts ↔ TallyOnes w = true := by
  change tallyOnesDFA.evalFrom true w ∈ ({true} : Set Bool) ↔ _
  rw [tallyOnesDFA_evalFrom]
  simp [TallyOnes]

/-- **Bridge 1 Summary (`FiniteAutomata`):**
Every finite length-`≤ m` slice of any oracle compiles to an exact `DFA`, `TallyOnes` is globally
regular via the 2-state `tallyOnesDFA`, and `diagTally` has regular finite slices and lies in
`P/poly` yet outside uniform `P`. -/
theorem bbs86_finite_automata_bridge :
    (∀ (S : Word → Bool) (m : Nat) (w : Word),
      w ∈ (sparsePrefixDFA S m).accepts ↔ w.length ≤ m ∧ S w = true) ∧
    Language.IsRegular ({w : Word | TallyOnes w = true} : Language Bool) ∧
    (∀ m : Nat, Language.IsRegular ({w : Word | w.length ≤ m ∧ diagTally w = true} : Language Bool)) ∧
    (IsTally diagTally ∧ InPPolyAdvice diagTally ∧ ¬ InSigmaP 0 emptyOracle diagTally) := by
  refine ⟨sparsePrefixDFA_accepts_iff, ?_, fun m => sparse_prefix_slice_regular diagTally m,
    isTally_diagTally, diagTally_in_PPoly, diagTally_not_in_P⟩
  refine ⟨Bool, inferInstance, tallyOnesDFA, ?_⟩
  ext w
  exact tallyOnesDFA_accepts_iff w

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Bounded-proof-length tally encoding of a Peano arithmetic sentence code `φ`: accepts `1^n`
iff there exists a `Peano` derivation code `d ≤ n` recognized by `checkProofPeanoNat d φ`. -/
def peanoProofBoundedTally (φ : Nat) (w : Word) : Bool :=
  w.all (· == true) &&
    (List.range (w.length + 1)).any fun d => PNP.ComputablePeanoProof.checkProofPeanoNat d φ

/-- `peanoProofBoundedTally φ` is a tally language for every sentence code `φ`. -/
theorem isTally_peanoProofBoundedTally (φ : Nat) : IsTally (peanoProofBoundedTally φ) := by
  intro w hw
  simp only [peanoProofBoundedTally, Bool.and_eq_true] at hw
  exact hw.1

/-- `peanoProofBoundedTally φ` is sparse for every sentence code `φ`. -/
theorem isSparse_peanoProofBoundedTally (φ : Nat) : IsSparse (peanoProofBoundedTally φ) :=
  isTally_to_isSparse (isTally_peanoProofBoundedTally φ)

/-- Exact arithmetic semantics: `peanoProofBoundedTally φ` accepts `1^n` iff `φ` has a Peano
proof of Gödel code `d ≤ n`. -/
theorem peanoProofBoundedTally_iff_exists_proof (φ n : Nat) :
    peanoProofBoundedTally φ (List.replicate n true) = true ↔
      ∃ d : Nat, d ≤ n ∧
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano d φ := by
  simp only [peanoProofBoundedTally, all_true_replicate, Bool.true_and, List.length_replicate,
    List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨d, hd, hchk⟩
    exact ⟨d, by omega, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mp hchk⟩
  · rintro ⟨d, hd, hprf⟩
    exact ⟨d, by omega, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mpr hprf⟩

/-- Every bounded-proof-length Peano tally language belongs unconditionally to `EL_2`
(`Σ_2^P(T) ⊆ Σ_1^P(T ⊕ SAT)`). -/
theorem peanoProofBoundedTally_in_EL2 (φ : Nat) : InExtLow 2 (peanoProofBoundedTally φ) :=
  bbs86_tally_in_EL2 (isTally_peanoProofBoundedTally φ)

/-- **Bridge 2 Summary (`ComputablePeanoProof`):**
Unites the primitive-recursive Peano proof verifier (`primrecPred_proof_peano`,
`primrecRel_proof_peano`), the exact bounded-proof-length tally encoding
(`peanoProofBoundedTally_iff_exists_proof`, `peanoProofBoundedTally_in_EL2`), and the
sparse-`NP` lowness theorem (`bbs86_sparse_np_in_L2`). -/
theorem bbs86_peano_proof_bridge :
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    (∀ φ n : Nat, peanoProofBoundedTally φ (List.replicate n true) = true ↔
      ∃ d : Nat, d ≤ n ∧
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    (∀ φ : Nat, InExtLow 2 (peanoProofBoundedTally φ)) ∧
    (∀ S : Word → Bool, IsSparse S → InSigmaP 1 emptyOracle S → InLow 2 S) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   peanoProofBoundedTally_iff_exists_proof,
   peanoProofBoundedTally_in_EL2,
   fun _ hS hNP => bbs86_sparse_np_in_L2 hS hNP⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- Decodes a fixed-width `(m + 1)`-bit block `y` into a variable-length witness of length `≤ m`
by stripping leading `false` padding bits and the single leading `true` sentinel bit. -/
def decodeFixedBlock (y : Word) : Word :=
  (y.dropWhile (· == false)).tail

/-- Encodes any witness `w` of length `≤ m` into a fixed-width `(m + 1)`-bit block. -/
def encodeFixedBlock (m : Nat) (w : Word) : Word :=
  List.replicate (m - w.length) false ++ true :: w

private theorem dropWhile_length_le (p : Bool → Bool) :
    ∀ xs : Word, (xs.dropWhile p).length ≤ xs.length
  | [] => Nat.le_refl 0
  | b :: bs => by
    simp only [List.dropWhile_cons]
    split_ifs
    · exact Nat.le_trans (dropWhile_length_le p bs) (Nat.le_succ _)
    · exact Nat.le_refl _

/-- Decoding any `(m + 1)`-bit block produces a word of length at most `m`. -/
theorem decodeFixedBlock_length_le {m : Nat} {y : Word} (hy : y.length = m + 1) :
    (decodeFixedBlock y).length ≤ m := by
  unfold decodeFixedBlock
  have hsub : (y.dropWhile (· == false)).length ≤ y.length := dropWhile_length_le _ y
  cases h : y.dropWhile (· == false) with
  | nil => simp
  | cons b rest =>
    rw [h, List.length_cons] at hsub
    simp only [List.tail_cons]
    omega

/-- `encodeFixedBlock m w` has exact length `m + 1` whenever `w.length ≤ m`. -/
theorem encodeFixedBlock_length {m : Nat} {w : Word} (hw : w.length ≤ m) :
    (encodeFixedBlock m w).length = m + 1 := by
  simp only [encodeFixedBlock, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- Exact round-trip `decodeFixedBlock (encodeFixedBlock m w) = w`. -/
theorem decodeFixedBlock_encodeFixedBlock (m : Nat) (w : Word) :
    decodeFixedBlock (encodeFixedBlock m w) = w := by
  unfold decodeFixedBlock encodeFixedBlock
  have hrep : ∀ k : Nat, (List.replicate k false ++ true :: w).dropWhile (· == false) = true :: w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, List.dropWhile_cons, beq_self_eq_true,
        ↓reduceIte, ih]
  rw [hrep (m - w.length)]
  rfl

/-- Verifier adapter turning an `OracleBoolOp` verifier `V` at fixed oracle `A` and base input `x`
into a `CKSAPTimeEqPSPACETheorem.QPred` verifier over fixed-width `(m + 1)`-bit witness blocks. -/
def cksVerifier (A : Word → Bool) (V : OracleBoolOp) (x : Word) (ys : List Word) : Bool :=
  evalB A V (nestBlocks x (ys.map decodeFixedBlock))

/-- **Exact Level-for-Level Equivalence (`evalAlt` ↔ `CKS.QPred`):**
Our variable-length alternating quantifier predicate `evalAlt A V m k ex` coincides identically
with Chandra–Kozen–Stockmeyer's fixed-width block predicate `QPred (m + 1) (cksVerifier A V x) k ex`. -/
theorem evalAlt_iff_cks_QPred (A : Word → Bool) (V : OracleBoolOp) (m : Nat) (x : Word) :
    ∀ (k : Nat) (ex : Bool) (ys : List Word),
      evalAlt A V m k ex (nestBlocks x (ys.map decodeFixedBlock)) ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred (m + 1) (cksVerifier A V x) k ex ys
  | 0, _, ys => by
    simp [evalAlt, PNP.CKSAPTimeEqPSPACETheorem.QPred, cksVerifier]
  | k + 1, true, ys => by
    simp only [evalAlt, PNP.CKSAPTimeEqPSPACETheorem.QPred]
    constructor
    · rintro ⟨w, hw, hrest⟩
      refine ⟨encodeFixedBlock m w, encodeFixedBlock_length hw, ?_⟩
      have hnest : nestBlocks x ((ys ++ [encodeFixedBlock m w]).map decodeFixedBlock) =
          pairWord (nestBlocks x (ys.map decodeFixedBlock)) w := by
        rw [List.map_append, List.map_singleton, decodeFixedBlock_encodeFixedBlock,
          nestBlocks_append_singleton]
      exact (evalAlt_iff_cks_QPred A V m x k false (ys ++ [encodeFixedBlock m w])).mp
        (hnest.symm ▸ hrest)
    · rintro ⟨y, hy, hrest⟩
      refine ⟨decodeFixedBlock y, decodeFixedBlock_length_le hy, ?_⟩
      have hnest : nestBlocks x ((ys ++ [y]).map decodeFixedBlock) =
          pairWord (nestBlocks x (ys.map decodeFixedBlock)) (decodeFixedBlock y) := by
        rw [List.map_append, List.map_singleton, nestBlocks_append_singleton]
      have h := (evalAlt_iff_cks_QPred A V m x k false (ys ++ [y])).mpr hrest
      rwa [hnest] at h
  | k + 1, false, ys => by
    simp only [evalAlt, PNP.CKSAPTimeEqPSPACETheorem.QPred]
    constructor
    · intro hall y hy
      have hnest : nestBlocks x ((ys ++ [y]).map decodeFixedBlock) =
          pairWord (nestBlocks x (ys.map decodeFixedBlock)) (decodeFixedBlock y) := by
        rw [List.map_append, List.map_singleton, nestBlocks_append_singleton]
      exact (evalAlt_iff_cks_QPred A V m x k true (ys ++ [y])).mp
        (hnest.symm ▸ hall (decodeFixedBlock y) (decodeFixedBlock_length_le hy))
    · intro hall w hw
      have hnest : nestBlocks x ((ys ++ [encodeFixedBlock m w]).map decodeFixedBlock) =
          pairWord (nestBlocks x (ys.map decodeFixedBlock)) w := by
        rw [List.map_append, List.map_singleton, decodeFixedBlock_encodeFixedBlock,
          nestBlocks_append_singleton]
      have h := (evalAlt_iff_cks_QPred A V m x k true (ys ++ [encodeFixedBlock m w])).mpr
        (hall (encodeFixedBlock m w) (encodeFixedBlock_length hw))
      rwa [hnest] at h

/-- **Bridge 3 Summary (`CKSAPTimeEqPSPACETheorem`):**
Every `OracleAltMachine` instance `(A, M, x)` at level `k = M.levels`, polarity `ex = M.startExist`,
and block bound `m = M.wConst * (x.length + 1) ^ M.wDeg` compiles identically to CKS's bounded-
alternation machine `sigmaATM (m + 1) (cksVerifier A M.verifier x)` at depth `k * (m + 2)`,
satisfying `SigmaInv k ex` (at most `k - 1` alternations) and decided by `dfsEval` with binary
path-replay stack length at most `k * (m + 2)` (`PH(A) ⊆ APTIME(A) ⊆ PSPACE(A)`). -/
theorem bbs86_cks_sigmaATM_and_dspace_bridge (A : Word → Bool) (M : OracleAltMachine) (x : Word) :
    let m := M.wConst * (x.length + 1) ^ M.wDeg
    let k := M.levels
    let ex := M.startExist
    let V_cks := cksVerifier A M.verifier x
    let atm := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m + 1) V_cks
    (M.accepts A x ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred (m + 1) V_cks k ex []) ∧
    (M.accepts A x ↔ atm.eval (k * (m + 2)) ⟨k, ex, [], []⟩ = true) ∧
    (M.accepts A x ↔
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval atm ⟨k, ex, [], []⟩ (k * (m + 2)) [] = true) ∧
    (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls atm ⟨k, ex, [], []⟩ (k * (m + 2)) [] t' q →
      q.length ≤ k * (m + 2) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ {n : Nat} {c : PNP.CKSAPTimeEqPSPACETheorem.QCfg},
      atm.Reach n ⟨k, ex, [], []⟩ c →
      PNP.CKSAPTimeEqPSPACETheorem.SigmaInv k ex c ∧
      ((atm.mode c).IsActive →
        k - c.k < k ∧ atm.mode c = (if c.ex then .exist else .univ))) := by
  intro m k ex V_cks atm
  have hQ : M.accepts A x ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred (m + 1) V_cks k ex [] :=
    evalAlt_iff_cks_QPred A M.verifier m x k ex []
  have hE := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval (m + 1) V_cks k ex []
  have hD := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace (m + 1) V_cks k ex
  refine ⟨hQ, hQ.trans hE.symm, hQ.trans hD.1.symm, hD.2,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_levels (m + 1) V_cks k ex [] h⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- **Dual-Class `QBF` Bellman Advice Soundness Theorem:**
Adapts the dual `(Sa, Pa)` Bellman self-consistency technique of `BBS86SparsePHCollapseCore`
directly to prenex `QBF` formulas encoded by `SelfReduciblePSPACE.encodeQBF` up to length `N`.
Using strict length shrinkage `encodeQBF_restrict_length_lt`, any pair `(Sa, Pa)` that agrees and
satisfies the local `∃`/`∀` Bellman equations on all encoded formulas of length `≤ N` must agree
identically with `SelfReduciblePSPACE.evalQBF` and `qbfWord` throughout `{|encodeQBF qs f| ≤ N}`. -/
theorem qbf_dual_bellman_advice_sound (N : Nat) (Sa Pa : Word → Bool)
    (hAgree : ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      (PNP.SelfReduciblePSPACE.encodeQBF qs f).length ≤ N →
      Sa (PNP.SelfReduciblePSPACE.encodeQBF qs f) = Pa (PNP.SelfReduciblePSPACE.encodeQBF qs f))
    (hBase : ∀ (f : PNP.FiniteSearch.Formula 0),
      (PNP.SelfReduciblePSPACE.encodeQBF [] f).length ≤ N →
      Sa (PNP.SelfReduciblePSPACE.encodeQBF [] f) = f.eval Fin.elim0)
    (hEx : ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula (true :: qs).length),
      (PNP.SelfReduciblePSPACE.encodeQBF (true :: qs) f).length ≤ N →
      (Pa (PNP.SelfReduciblePSPACE.encodeQBF (true :: qs) f) = true →
        Sa (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict false)) = true ∨
        Sa (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict true)) = true) ∧
      ((Pa (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict false)) = true ∨
        Pa (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict true)) = true) →
        Sa (PNP.SelfReduciblePSPACE.encodeQBF (true :: qs) f) = true))
    (hAll : ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula (false :: qs).length),
      (PNP.SelfReduciblePSPACE.encodeQBF (false :: qs) f).length ≤ N →
      (Pa (PNP.SelfReduciblePSPACE.encodeQBF (false :: qs) f) = true →
        Sa (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict false)) = true ∧
        Sa (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict true)) = true) ∧
      ((Pa (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict false)) = true ∧
        Pa (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict true)) = true) →
        Sa (PNP.SelfReduciblePSPACE.encodeQBF (false :: qs) f) = true)) :
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      (PNP.SelfReduciblePSPACE.encodeQBF qs f).length ≤ N →
      Sa (PNP.SelfReduciblePSPACE.encodeQBF qs f) = PNP.SelfReduciblePSPACE.evalQBF qs f ∧
      Sa (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
        PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) := by
  have hMain : ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      (PNP.SelfReduciblePSPACE.encodeQBF qs f).length ≤ N →
      Sa (PNP.SelfReduciblePSPACE.encodeQBF qs f) = PNP.SelfReduciblePSPACE.evalQBF qs f := by
    intro qs
    induction qs with
    | nil =>
      intro f hlen
      exact hBase f hlen
    | cons q qs ih =>
      intro f hlen
      have hlt0 : (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict false)).length ≤ N :=
        Nat.le_trans (Nat.le_of_lt (PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt q qs f false))
          hlen
      have hlt1 : (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict true)).length ≤ N :=
        Nat.le_trans (Nat.le_of_lt (PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt q qs f true))
          hlen
      have ih0 := ih (f.restrict false) hlt0
      have ih1 := ih (f.restrict true) hlt1
      have hag := hAgree (q :: qs) f hlen
      have hag0 := hAgree qs (f.restrict false) hlt0
      have hag1 := hAgree qs (f.restrict true) hlt1
      cases q with
      | true =>
        obtain ⟨h1, h2⟩ := hEx qs f hlen
        apply Bool.eq_iff_iff.mpr
        simp only [PNP.SelfReduciblePSPACE.evalQBF, Bool.or_eq_true, ← ih0, ← ih1]
        exact ⟨fun h => h1 (hag ▸ h), fun h => h2 (hag0 ▸ hag1 ▸ h)⟩
      | false =>
        obtain ⟨h1, h2⟩ := hAll qs f hlen
        apply Bool.eq_iff_iff.mpr
        simp only [PNP.SelfReduciblePSPACE.evalQBF, Bool.and_eq_true, ← ih0, ← ih1]
        exact ⟨fun h => h1 (hag ▸ h), fun h => h2 (hag0 ▸ hag1 ▸ h)⟩
  intro qs f hlen
  have h := hMain qs f hlen
  exact ⟨h, by simpa [PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF] using h⟩

/-- **Bridge 4 Summary (`SelfReduciblePSPACE`):**
Unites `qbf_dual_bellman_advice_sound` with `SelfReduciblePSPACE.passesQBFLocalTests_iff_correct`:
a total Boolean predicate `Sa` on `encodeQBF` passes `qbfLocalTest` everywhere iff it equals
`evalQBF` everywhere, mirroring the bounded-length dual Bellman verification used in
`generalized_karp_lipton_advice_collapse`. -/
theorem bbs86_self_reducible_qbf_bridge (Sa : Word → Bool) :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfLocalTest
        (fun qs' f' => some (Sa (PNP.SelfReduciblePSPACE.encodeQBF qs' f'))) qs f = true) ↔
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        Sa (PNP.SelfReduciblePSPACE.encodeQBF qs f) = PNP.SelfReduciblePSPACE.evalQBF qs f) := by
  rw [PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct]
  constructor
  · intro h qs f; exact Option.some.inj (h qs f)
  · intro h qs f; exact congrArg some (h qs f)

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` -/

/-- **Grand BBS86 × Complexity-Barrier Atlas Synthesis:**
Consolidates all four flagship BBS86 results (sparse-oracle `PH` collapse iff, `SPARSE ∩ NP ⊆ L_2`,
`TALLY ⊆ EL_2`, `SPARSE ⊆ EL_3`, low–high disjointness ↔ `PH` collapse, sparse-highness collapse,
`FullSet ∉ SPARSE`, and `P ⊊ P/poly` via `diagTally`) together with the unconditional constructive
separations and four-barrier synthesis of `PNP.GrandBarrierSynthesis`. -/
theorem bbs86_grand_barrier_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) BBS86 Sparse-Oracle `PH` Collapse Criterion (Flagship 1):
    ((PHCollapses ↔ ∃ S : Word → Bool, IsSparse S ∧ ∃ k : Nat, PHInSigmaP k S) ∧
      (PHCollapses ↔ ∃ k : Nat, PHInSigmaPAdvice k) ∧
      ((∀ L : Word → Bool, InSigmaP 1 emptyOracle L → InPPolyAdvice L) → PHCollapsesTo 2)) ∧
    -- (2) BBS86 Lowness & Extended Lowness (Flagship 2):
    ((∀ S : Word → Bool, IsSparse S → InSigmaP 1 emptyOracle S → InLow 2 S) ∧
      (∀ T : Word → Bool, IsTally T → InExtLow 2 T) ∧
      (∀ S : Word → Bool, IsSparse S → InExtLow 3 S)) ∧
    -- (3) BBS86 Low–High Disjointness & Sparse-Highness Collapse (Flagship 3):
    ((∀ k : Nat, (∃ A : Word → Bool, InLow k A ∧ InHigh k A) ↔ PHCollapsesTo k) ∧
      (∀ k : Nat, 2 ≤ k → ∀ S : Word → Bool, IsSparse S → InHigh k S → PHCollapsesTo k)) ∧
    -- (4) BBS86 Sharpness & Genuine Uniformity `P ⊊ P/poly` (Flagship 4):
    (¬ IsSparse FullSet ∧
      IsTally diagTally ∧ IsSparse diagTally ∧ InPPolyAdvice diagTally ∧
      ¬ InSigmaP 0 emptyOracle diagTally) ∧
    -- (5) GrandBarrierSynthesis Choice-Free Unconditional Separations & Four-Barrier Core:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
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
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have h1 := bbs86_sparse_oracle_ph_collapse_iff
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨h1.2.1, h1.2.2, fun h => (karp_lipton_np_in_ppoly_implies_ph_sigma2 h).2⟩,
    ⟨fun _ hS hNP => bbs86_sparse_np_in_L2 hS hNP,
     fun _ hT => bbs86_tally_in_EL2 hT,
     fun _ hS => bbs86_sparse_in_EL3 hS⟩,
    ⟨bbs86_low_high_disjoint_iff_ph_collapse_at_k,
     fun _ hk _ hS hH => (bbs86_sparse_np_highk_implies_ph_sigmak hk hS hH).2.2⟩,
    ⟨fullSet_not_isSparse, isTally_diagTally, isSparse_diagTally, diagTally_in_PPoly,
     diagTally_not_in_P⟩,
    ⟨hcf.2.1,
     ⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩,
     h4b.2.1.1⟩⟩

end PNP.BBS86.Atlas
