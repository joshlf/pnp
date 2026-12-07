/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AH92RelativizedLowLowerBoundsAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Allender–Hemachandra (1992) Lower Bounds for the Low Hierarchy — Public `PNP` Atlas

This atlas integrates the formalization of Eric Allender and Lane A. Hemachandra,
*"Lower bounds for the low hierarchy"*, *Journal of the ACM* **39**(1):234–251 (January 1992),
`doi:10.1145/147508.147546`, with five structural bridges across the public `PNP`
formalization:

1. **Finite-automata table compilation (`PNP.FiniteAutomata`, Section 1).** The table guessed
   in the `SPARSE ⊆ EL_3` upper bound is a finite word list (`sliceList`) that compiles to an
   exact product-union `DFA` (`sliceDFA`); lookup in the packed table `sparseTable S m` is
   automaton acceptance, and for the diagonal sets the automaton has at most `m + 1` words.
2. **Peano proof tally sets (`PNP.ComputablePeanoProof`, Section 2).** The tally language
   `peanoProofTally φ` of bounded Peano proofs and the tally language `peanoTheoremTally` of all
   Peano theorems lie in `EL_1 ⊆ EL_2` by the tally upper bound, although the latter is not
   decidable.
3. **Quantifier-block machines (`PNP.CKSAPTimeEqPSPACETheorem`, Section 3).** The test
   languages `coUnarySlice S` and `U(A)` at `1^n` are single-block quantified predicates
   (`QPred`), decided by the alternating machine `sigmaATM` in a single mode at depth `n + 1`
   and by the `PSPACE` path-replay evaluator `dfsEval`.
4. **Fixed `QBF` oracle (`PNP.SelfReduciblePSPACE`, Section 4).** The absolute lower bound
   survives replacing `SAT` by the `PSPACE`-complete language `qbfWord`, and by any fixed
   oracle; only an oracle depending on `S` defeats it.
5. **Barrier synthesis (`PNP.GrandBarrierSynthesis`, Section 5).** The grand atlas theorem
   `ah92_grand_atlas_synthesis` joins all flagship theorems with the relativization and
   natural-proofs barrier conjuncts.

## Attribution and Scope Notes

- **Concrete machine model.** All classes (`P^A`, `NP^A`, `co-NP^A`, `Σ_k^{P,A}`, `RP^A`,
  `BPP^A`, `EL_k`, `L_k^A`) are grounded on the total clocked `OracleProg` language of
  `PNP.AH92ExtendedLowHierarchyCore`, with exact step counts and query traces; all theorems
  are statements about this model.
- **Absolute versus relativized.** The lower bounds for the extended low hierarchy
  (`SPARSE ⊄ EL_2`, `EL_2 ⊊ EL_3`) are absolute: they hold without any hypothesis, because the
  oracle `SAT` in `A ⊕ SAT` is fixed while the set `A` is diagonalized. The lower bounds for
  Schöning's low hierarchy (`BPP^A ∩ NP^A ⊄ L_1^A`, `TALLY ∩ NP^A ⊄ L_1^A`) are relativized:
  they exhibit oracles and say nothing about the unrelativized classes, where
  `BPP ∩ NP ⊆ L_1` would follow from `BPP ⊆ co-NP`.
- **Prior results.** The extended low hierarchy and `SPARSE ⊆ EL_3` are due to Balcázar, Book,
  and Schöning (1986), and the low hierarchy is due to Schöning (1983). The upper bounds
  `BPP ∩ NP ⊆ L_2` and `TALLY ∩ NP ⊆ L_2`, whose optimality under relativization is the subject
  of the relativized lower bounds, are earlier results on the low hierarchy and are not
  re-proved here. The lower bounds are due to Allender and Hemachandra (1992).
- **Consistency hypothesis.** The instance hypothesis of `ah92_grand_atlas_synthesis`
  (consistency of Peano arithmetic) is required only by the barrier conjuncts imported from
  `PNP.GrandBarrierSynthesis`; conjuncts (1)–(4) do not depend on it.
- **Open problems remain open.** Nothing here bears on unrelativized `P` versus `NP`.
-/

set_option autoImplicit false

namespace PNP.AH92.Atlas

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- The finite list of all members of `S` of length at most `m`: the content of the table
guessed by the `NP` machine in the `SPARSE ⊆ EL_3` upper bound. -/
def sliceList (S : Lang) (m : Nat) : List Word := (allWordsLe m).filter S

/-- The canonical sparse table is the packed slice list. -/
theorem sparseTable_eq_packTable (S : Lang) (m : Nat) :
    sparseTable S m = packTable (sliceList S m) := rfl

/-- The number of listed words is the census of `S` up to length `m`. -/
theorem sliceList_length (S : Lang) (m : Nat) : (sliceList S m).length = censusLe S m := rfl

/-- Compiles the slice list of any language into an explicit product-union `DFA` using
`PNP.FiniteAutomata.compile`. -/
def sliceDFA (S : Lang) (m : Nat) :
    DFA Bool (PNP.FiniteAutomata.ListState (sliceList S m)) :=
  PNP.FiniteAutomata.compile (sliceList S m)

/-- The slice automaton accepts exactly the members of `S` of length at most `m`. -/
theorem sliceDFA_accepts_iff (S : Lang) (m : Nat) (w : Word) :
    w ∈ (sliceDFA S m).accepts ↔ w.length ≤ m ∧ S w = true := by
  unfold sliceDFA
  rw [PNP.FiniteAutomata.compile_accepts]
  simp only [sliceList, List.mem_filter, mem_allWordsLe]

/-- Lookup in the canonical sparse table coincides with acceptance by the slice automaton. -/
theorem tableMem_sparseTable_iff_dfa (S : Lang) (m : Nat) (w : Word) :
    tableMem (sparseTable S m) w = true ↔ w ∈ (sliceDFA S m).accepts := by
  rw [sliceDFA_accepts_iff, tableMem_sparseTable]
  simp

/-- The executable automaton run agrees pointwise with lookup in the canonical sparse table. -/
theorem decideWord_sliceList (S : Lang) (m : Nat) (w : Word) :
    PNP.FiniteAutomata.decideWord (sliceList S m) w = tableMem (sparseTable S m) w := by
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff, tableMem_sparseTable]
  simp [sliceList, List.mem_filter, mem_allWordsLe]

/-- Every length-bounded slice `{w | |w| ≤ m ∧ S w = true}` is a regular language. -/
theorem slice_isRegular (S : Lang) (m : Nat) :
    Language.IsRegular ({w : Word | w.length ≤ m ∧ S w = true} : Language Bool) := by
  have hset : ({w : Word | w.length ≤ m ∧ S w = true} : Language Bool) =
      ({input : Word | input ∈ sliceList S m} : Language Bool) := by
    ext w
    simp only [Set.mem_ofPred_eq, sliceList, List.mem_filter, mem_allWordsLe]
  rw [hset]
  exact PNP.FiniteAutomata.list_language_regular (sliceList S m)

/-- **Bridge 1 Summary (`PNP.FiniteAutomata`).** The table guessed in the `SPARSE ⊆ EL_3` upper
bound is a finite word list that compiles to an exact `DFA`: table lookup is automaton
acceptance, the executable automaton run agrees with it, every bounded slice is regular, and for
the diagonal sets `S_diag` and `A_tally` the automaton is compiled from at most `m + 1` words. -/
theorem ah92_finite_automata_bridge :
    (∀ (S : Lang) (m : Nat) (w : Word),
      w ∈ (sliceDFA S m).accepts ↔ w.length ≤ m ∧ S w = true) ∧
    (∀ (S : Lang) (m : Nat) (w : Word),
      tableMem (sparseTable S m) w = true ↔ w ∈ (sliceDFA S m).accepts) ∧
    (∀ (S : Lang) (m : Nat) (w : Word),
      PNP.FiniteAutomata.decideWord (sliceList S m) w = tableMem (sparseTable S m) w) ∧
    (∀ (S : Lang) (m : Nat),
      Language.IsRegular ({w : Word | w.length ≤ m ∧ S w = true} : Language Bool)) ∧
    (∀ m : Nat, (sliceList sDiag m).length ≤ m + 1) ∧
    (∀ m : Nat, (sliceList aTally m).length ≤ m + 1) :=
  ⟨sliceDFA_accepts_iff, tableMem_sparseTable_iff_dfa, decideWord_sliceList, slice_isRegular,
    fun m => censusLe_le_of_slices sDiag_slice_le_one m,
    fun m => censusLe_le_of_slices aTally_slice_le_one m⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- A language all of whose members are unary words is a tally set. -/
theorem isTally_of_all {T : Lang} (h : ∀ w : Word, T w = true → w.all id = true) : IsTally T :=
  fun w hw b hb => by simpa using List.all_eq_true.mp (h w hw) b hb

/-- Tally language of bounded Peano proofs of the sentence with Gödel code `φ`:
`{1^n | ∃ d ≤ n, Proof Peano d φ}`, decided by `ComputablePeanoProof.checkProofPeanoNat`. -/
def peanoProofTally (φ : Nat) : Lang :=
  fun w => w.all id &&
    (List.range (w.length + 1)).any (fun d => PNP.ComputablePeanoProof.checkProofPeanoNat d φ)

/-- Membership in `peanoProofTally φ`. -/
theorem peanoProofTally_iff (φ : Nat) (w : Word) :
    peanoProofTally φ w = true ↔ w.all id = true ∧ ∃ d ≤ w.length,
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ := by
  simp only [peanoProofTally, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    Nat.lt_succ_iff, PNP.ComputablePeanoProof.checkProofPeanoNat_iff]

open Classical in
/-- Tally language of Peano theorems: `{1^φ | Peano proves the sentence with Gödel code φ}`.
This set is not decidable; it is defined through classical case distinction. -/
noncomputable def peanoTheoremTally : Lang :=
  fun w => w.all id && decide (∃ d : Nat,
    FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d w.length)

/-- Membership in `peanoTheoremTally`. -/
theorem peanoTheoremTally_iff (w : Word) :
    peanoTheoremTally w = true ↔ w.all id = true ∧ ∃ d : Nat,
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d
        w.length := by
  simp only [peanoTheoremTally, Bool.and_eq_true, decide_eq_true_eq]

/-- **Bridge 2 Summary (`PNP.ComputablePeanoProof`).** The tally languages of bounded Peano
proofs, and the tally language of all Peano theorems, lie in `EL_1 ⊆ EL_2` by the tally upper
bound — although the latter is not even decidable. The extended low hierarchy measures the
information content of a set relative to `SAT`, not its computational complexity. -/
theorem ah92_peano_tally_bridge :
    (∀ (φ : Nat) (w : Word),
      peanoProofTally φ w = true ↔ w.all id = true ∧ ∃ d ≤ w.length,
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    (∀ φ : Nat, IsTally (peanoProofTally φ) ∧ InEL 1 (peanoProofTally φ) ∧
      InEL 2 (peanoProofTally φ)) ∧
    (∀ w : Word,
      peanoTheoremTally w = true ↔ w.all id = true ∧ ∃ d : Nat,
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d
          w.length) ∧
    (IsTally peanoTheoremTally ∧ InEL 1 peanoTheoremTally ∧ InEL 2 peanoTheoremTally) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) := by
  have h1 : ∀ φ : Nat, IsTally (peanoProofTally φ) :=
    fun φ => isTally_of_all (fun w hw => ((peanoProofTally_iff φ w).mp hw).1)
  have h2 : IsTally peanoTheoremTally :=
    isTally_of_all (fun w hw => ((peanoTheoremTally_iff w).mp hw).1)
  exact ⟨peanoProofTally_iff,
    fun φ => ⟨h1 φ, (ah92_tally_subset_EL1_and_EL2 (h1 φ)).1,
      (ah92_tally_subset_EL1_and_EL2 (h1 φ)).2⟩,
    peanoTheoremTally_iff,
    ⟨h2, (ah92_tally_subset_EL1_and_EL2 h2).1, (ah92_tally_subset_EL1_and_EL2 h2).2⟩,
    PNP.ComputablePeanoProof.primrecPred_proof_peano⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- One-block verifier of the universal slice test: accepts the single block `[w]` iff
`S w = false`. -/
def coSliceBlock (S : Lang) : List Word → Bool
  | [w] => !S w
  | _ => false

/-- One-block verifier of the existential slice test: accepts the single block `[w]` iff
`A w = true`. -/
def sliceBlock (A : Lang) : List Word → Bool
  | [w] => A w
  | _ => false

/-- `coUnarySlice S` at `1^n` is the one-block universal quantified predicate over `n`-bit
blocks of `CKSAPTimeEqPSPACETheorem.QPred`. -/
theorem coUnarySlice_iff_QPred (S : Lang) (n : Nat) :
    coUnarySlice S (unary n) = true ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred n (coSliceBlock S) 1 false [] := by
  rw [coUnarySlice_unary]
  simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, coSliceBlock,
    Bool.not_eq_true']

/-- `U(A)` at `1^n` is the one-block existential quantified predicate over `n`-bit blocks of
`CKSAPTimeEqPSPACETheorem.QPred`. -/
theorem unarySlice_iff_QPred (A : Lang) (n : Nat) :
    unarySlice A (unary n) = true ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred n (sliceBlock A) 1 true [] := by
  rw [unarySlice_iff]
  simp only [unary_all, unary_length, true_and, PNP.CKSAPTimeEqPSPACETheorem.QPred,
    List.nil_append, sliceBlock]

/-- **Bridge 3 Summary (`PNP.CKSAPTimeEqPSPACETheorem`).** The two test languages of the lower
bounds are single-block quantified predicates: `coUnarySlice S` at `1^n` is decided by the
quantifier-block alternating machine `sigmaATM` in purely universal mode at depth `n + 1`, and
by the `PSPACE` path-replay evaluator `dfsEval` with a stack of at most `n + 1` binary branch
indices; `U(A)` at `1^n` is decided by the same machine in purely existential mode. -/
theorem ah92_cks_sigmaATM_bridge (S : Lang) (n : Nat) :
    (coUnarySlice S (unary n) = true ↔
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM n (coSliceBlock S)).eval (1 * (n + 1))
        ⟨1, false, [], []⟩ = true) ∧
    (coUnarySlice S (unary n) = true ↔
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM n (coSliceBlock S)) ⟨1, false, [], []⟩
        (1 * (n + 1)) [] = true) ∧
    (∀ t' q,
      PNP.CKSAlternatingTimeVsSpaceCore.Calls
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM n (coSliceBlock S)) ⟨1, false, [], []⟩
        (1 * (n + 1)) [] t' q → q.length ≤ 1 * (n + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (unarySlice S (unary n) = true ↔
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM n (sliceBlock S)).eval (1 * (n + 1))
        ⟨1, true, [], []⟩ = true) := by
  have hQ := coUnarySlice_iff_QPred S n
  have hATM := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval n (coSliceBlock S) 1 false []
  have hDS := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace n (coSliceBlock S) 1 false
  exact ⟨hQ.trans hATM.symm, hQ.trans hDS.1.symm, hDS.2,
    (unarySlice_iff_QPred S n).trans
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval n (sliceBlock S) 1 true []).symm⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 4 Summary (`PNP.SelfReduciblePSPACE`).** The absolute lower bound is robust under
strengthening the fixed oracle from `SAT` to the `PSPACE`-complete language
`SelfReduciblePSPACE.qbfWord` of true quantified Boolean formulas — characterized among all
languages by `passesQBFLocalTests_iff_correct` on encodings — and indeed to any fixed oracle
`U`: some set `S` with at most one word per length has `coUnarySlice S ∈ Π_1^{P,S}` outside
`NP^{S ⊕ U}`. Only an oracle that depends on `S`, such as `univNPRel S`, defeats the
diagonalization. -/
theorem ah92_qbf_fixed_oracle_bridge :
    (∀ A : Lang,
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.SelfReduciblePSPACE.qbfLocalTest
          (fun qs' f' => some (A (PNP.SelfReduciblePSPACE.encodeQBF qs' f'))) qs f = true) ↔
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        A (PNP.SelfReduciblePSPACE.encodeQBF qs f) = PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∃ S : Lang, (∀ m : Nat, ((allWords m).filter S).length ≤ 1) ∧ IsSparse S ∧ InEL 3 S ∧
      InPiP 1 S (coUnarySlice S) ∧
      ¬ InNP (join S PNP.SelfReduciblePSPACE.qbfWord) (coUnarySlice S)) ∧
    (∀ U : Oracle, ∃ S : Lang, IsSparse S ∧ InPiP 1 S (coUnarySlice S) ∧
      ¬ InNP (join S U) (coUnarySlice S)) ∧
    (∀ S : Lang, InP (join S (univNPRel S)) (coUnarySlice S)) := by
  refine ⟨fun A => ?_, PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF,
    sparse_fools_fixed_oracle PNP.SelfReduciblePSPACE.qbfWord, fun U => ?_,
    fun S => coUnarySlice_inP_of_hard (fun _ h => univNPRel_hard S h)⟩
  · rw [PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct]
    exact ⟨fun h qs f => Option.some.inj (h qs f), fun h qs f => congrArg some (h qs f)⟩
  · obtain ⟨S, _, hS, _, hPi, hN⟩ := sparse_fools_fixed_oracle U
    exact ⟨S, hS, hPi, hN⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Grand Atlas Theorem -/

/-- **Grand Allender–Hemachandra (1992) Atlas Theorem.** Consolidates
1. the upper bounds and structure of the extended low hierarchy (`TALLY ⊆ EL_1 ⊆ EL_2`,
   `SPARSE ⊆ EL_3`, monotonicity, `P ⊆ EL_1`, `EL_k ∩ NP = L_k` for `k ≥ 2`, and the
   `NP`-completeness of `univNP`);
2. the absolute lower bound `SPARSE ⊄ EL_2`, the strictness `EL_2 ⊊ EL_3`, and the separation
   of `TALLY` from `SPARSE` inside the extended low hierarchy;
3. the relativized lower bounds `RP^A ⊆ BPP^A ∩ NP^A ⊄ L_1^A` and `TALLY ∩ NP^A ⊄ L_1^A`,
   with the characterization `L_1^A = NP^A ∩ co-NP^A`;
4. the sharpness theorems and kernel-checked `n = 3` witnesses; and
5. the relativization and natural-proofs barrier conjuncts of `PNP.GrandBarrierSynthesis`,
   which place these relativized lower bounds next to an oracle relative to which the
   relativized `P` versus `NP` questions fail. -/
theorem ah92_grand_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Upper bounds and structure of the extended low hierarchy:
    ((∀ T : Lang, IsTally T → InEL 1 T ∧ InEL 2 T) ∧
      (∀ S : Lang, IsSparse S → InEL 3 S) ∧
      (∀ (k₁ k₂ : Nat) (A : Oracle), 1 ≤ k₁ → k₁ ≤ k₂ → InEL k₁ A → InEL k₂ A) ∧
      (∀ A : Oracle, InP emptyOracle A → InEL 1 A) ∧
      (∀ (k : Nat) (A : Oracle), 2 ≤ k → InNP emptyOracle A →
        (InEL k A ↔ InLowRel emptyOracle k A)) ∧
      (InNP emptyOracle univNP ∧ ∀ L : Lang, InNP emptyOracle L → PolyManyOneRed L univNP)) ∧
    -- (2) Flagship Theorem 1: absolute lower bound `SPARSE ⊄ EL_2` and `EL_2 ⊊ EL_3`:
    ((∃ S : Lang, (∀ m : Nat, ((allWords m).filter S).length ≤ 1) ∧ IsSparse S ∧ InEL 3 S ∧
        ¬ InEL 2 S ∧ InPiP 1 S (coUnarySlice S) ∧ InSigmaP 2 S (coUnarySlice S) ∧
        ¬ InNP (join S univNP) (coUnarySlice S)) ∧
      ((∀ A : Oracle, InEL 2 A → InEL 3 A) ∧ ∃ S : Lang, InEL 3 S ∧ ¬ InEL 2 S) ∧
      ((∀ T : Lang, IsTally T → InEL 2 T) ∧ ∃ S : Lang, IsSparse S ∧ ¬ InEL 2 S)) ∧
    -- (3) Flagship Theorem 2: relativized lower bounds for the low hierarchy:
    ((∃ (A : Oracle) (L : Lang), InRP A L ∧ InBPP A L ∧ InNP A L ∧ ¬ InCoNP A L ∧
        ¬ InLowRel A 1 L) ∧
      (∃ A : Oracle, IsSparse A ∧ IsTally (unarySlice A) ∧ InNP A (unarySlice A) ∧
        ¬ InCoNP A (unarySlice A) ∧ ¬ InLowRel A 1 (unarySlice A)) ∧
      (∀ (A : Oracle) (L : Lang), InRP A L → InBPP A L ∧ InNP A L) ∧
      (∀ (A : Oracle) (B : Lang), InLowRel A 1 B ↔ InNP A B ∧ InCoNP A B)) ∧
    -- (4) Flagship Theorem 3: sharpness and kernel-checked witnesses:
    ((∀ S : Lang, InNP S (univNPRel S) ∧ InNP (join S (univNPRel S)) (coUnarySlice S)) ∧
      (∀ (n : Nat) (Q : List Word), 0 < n → Q.length ≤ 2 ^ (n - 1) →
        2 ^ (n - 1) ≤ unqueriedCount n Q) ∧
      (∀ n : Nat, 0 < n → ∃ Q : List Word, Q.length = 2 ^ (n - 1) + 1 ∧
        unqueriedCount n Q < 2 ^ (n - 1)) ∧
      firstUnqueried 3 q3 = some [false, true, true] ∧ unqueriedCount 3 q3 = 5) ∧
    -- (5) `GrandBarrierSynthesis` separations and barrier core:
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
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun _ hT => ah92_tally_subset_EL1_and_EL2 hT,
      fun _ hS => ah92_sparse_subset_EL3 hS,
      fun _ _ _ h1 hk h => inEL_mono h1 hk h,
      fun _ h => inP_sub_EL1 h,
      fun _ _ hk hA => inEL_inter_NP_eq_lowLevel hk hA,
      ⟨univNP_inNP, fun _ h => univNP_hard h⟩⟩,
    ⟨ah92_sparse_not_subset_EL2, ah92_EL2_strict_subset_EL3,
      ah92_tally_vs_sparse_EL2_separation⟩,
    ⟨ah92_rel_bpp_inter_np_not_L1, ah92_rel_tally_inter_np_not_L1,
      fun _ _ h => inRP_sub_inBPP_inter_inNP h, inLowRel_one_iff⟩,
    ⟨fun S => ⟨univNPRel_inNP S, (sat_query_invariance_sharpness.2.1 S).2.1⟩,
      rp_density_half_sharpness.1, rp_density_half_sharpness.2,
      n3_sparse_fooling_witness.2.2.1, n3_rp_flip_witness.1⟩,
    ⟨hcf.2.1,
      ⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩,
      h4b.2.1.1⟩⟩

end PNP.AH92.Atlas
