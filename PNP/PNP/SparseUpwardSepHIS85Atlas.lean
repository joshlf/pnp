/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.HIS85SparseNPvsExpAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Hartmanis–Immerman–Sewelson (1985) Sparse Upward Separation Atlas

This module integrates the Hartmanis–Immerman–Sewelson (1985) sparse upward separation theorem
(`doi:10.1016/s0019-9958(85)80004-8`), its `P`-printability collapse, and its sparsity sharpness
boundary from `PNP.HIS85SparseNPvsExpAndSharpnessTheorem` into the public `PNP` complexity-theory
atlas via five structural bridges:

1. **Finite Automata (`PNP.FiniteAutomata`):** Every finite-list DFA language
   `FiniteAutomata.decideWord ws` is regular, polynomially sparse (`census ≤ ws.length`), and in
   `ConcreteP`. Conversely, every length-`n` slice `sliceOf S n` of any sparse language `S` is
   recognized by the explicit compiled DFA `FiniteAutomata.compile (sliceOf S n)` with polynomially
   many accepted words; under `E = NE`, every sparse `S ∈ NP` has its length-`n` slice both
   `P`-printable and recognized by that finite-state DFA.
2. **Computable Peano Proof Checking (`PNP.ComputablePeanoProof`):** Pairs effective bit-by-bit
   sparse slice reconstruction (`reconstructSliceExec_eq_sliceOf`) and `E = NE` `P`-printability
   with primitive-recursive Peano proof checking (`checkProofPeanoNat_iff`,
   `primrecPred_proof_peano`, `checkProofBlueprint_eval_nat`).
3. **Alternating Time/Space Hierarchy (`PNP.CKSAPTimeEqPSPACETheorem`):** Places the
   `P/NP` ↔ `E/NE` sparse upward-separation axis alongside Chandra–Kozen–Stockmeyer alternating
   complexity simulations (`APTIME`–`PSPACE`, `APSPACE`–`EXPTIME`, `ALOGSPACE`–`P`, and bounded
   alternation `Σ_k` in deterministic space).
4. **Prefix-Tree Pruning vs. `TQBF` Self-Reducibility (`PNP.SelfReduciblePSPACE`):** Contrasts the
   HIS 1985 polynomial-width prefix-tree pruning (`prefixTreeEnum_eq_sliceOf`,
   `prefixWithCensus_exact`, `prefixWithCensus_mem_NP`) with `TQBF` local downward
   self-reducibility (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`,
   `decodeQBF_encodeQBF`).
5. **Grand Barrier & Constructive Separation Synthesis (`PNP.GrandBarrierSynthesis`):** Unites
   HIS 1985 upward separation, `P`-printability collapse, physical `BinaryMachine` equivalence, and
   sparsity sharpness with active-variable SAT equivalence, constructive Shannon non-uniform circuit
   lower bounds, and the four-barrier synthesis (relativization, natural proofs, indirect
   diagonalization, and Williams/meta-complexity frontiers).

## Scope Note

This atlas proves exact equivalence theorems and structural bridges; unrelativized `P =? NP` and
`E =? NE` remain open, and no claim is made that either separation follows from these bridges.
-/

namespace PNP.SparseUpwardSepHIS85Atlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore
open PNP.HeytingFPBinaryBridge
open PNP.HIS85SparseCensusPrefixCore
open PNP.HIS85SparseToTallyUpwardCore hiding Word
open PNP.HIS85SparseNPvsExpAndSharpnessTheorem hiding Word

/-! ## Bridge 1: Finite Automata and Sparse Slice Languages (`PNP.FiniteAutomata`) -/

/-- Every finite-list DFA language `FiniteAutomata.decideWord ws` has slice census at most
`ws.length` at every input length `n`. -/
theorem census_decideWord_le (ws : List Word) (n : Nat) :
    census (PNP.FiniteAutomata.decideWord ws) n ≤ ws.length := by
  have hsub : ∀ w ∈ sliceOf (PNP.FiniteAutomata.decideWord ws) n, w ∈ ws := by
    intro w hw
    have hacc := ((mem_sliceOf_iff (PNP.FiniteAutomata.decideWord ws) n w).mp hw).2
    exact (PNP.FiniteAutomata.decideWord_iff ws w).mp hacc
  have hnd : (sliceOf (PNP.FiniteAutomata.decideWord ws) n).Nodup :=
    sliceOf_nodup (PNP.FiniteAutomata.decideWord ws) n
  have hcard :
      (sliceOf (PNP.FiniteAutomata.decideWord ws) n).toFinset.card ≤ ws.toFinset.card := by
    apply Finset.card_le_card
    intro w hw
    exact List.mem_toFinset.mpr (hsub w (List.mem_toFinset.mp hw))
  rw [List.toFinset_card_of_nodup hnd] at hcard
  exact le_trans hcard (List.toFinset_card_le ws)

/-- Every finite-list DFA language `FiniteAutomata.decideWord ws` is polynomially sparse
(in fact bounded by the constant `ws.length` at every length `n`). -/
theorem finite_list_language_isSparse (ws : List Word) :
    IsSparseSlice (PNP.FiniteAutomata.decideWord ws) :=
  ⟨ws.length, 0, fun n => by
    have h := census_decideWord_le ws n
    simpa only [Nat.pow_zero, Nat.mul_one] using le_trans h (Nat.le_add_right _ _)⟩

/-- Every finite-list DFA language `FiniteAutomata.decideWord ws` lies in `ConcreteP`. -/
theorem finite_list_language_inConcreteP (ws : List Word) :
    ConcreteP (PNP.FiniteAutomata.decideWord ws) := by
  have hcore : CorePolyTimeFn (fun x : Word => [PNP.FiniteAutomata.decideWord ws x]) := by
    induction ws with
    | nil =>
        refine (core_const [false]).of_eq fun x => ?_
        have hf : PNP.FiniteAutomata.decideWord ([] : List Word) x = false := by
          cases h : PNP.FiniteAutomata.decideWord ([] : List Word) x with
          | false => rfl
          | true =>
              have hm := (PNP.FiniteAutomata.decideWord_iff ([] : List Word) x).mp h
              cases hm
        rw [hf]
    | cons w rest ih =>
        refine (core_orBool (core_eq core_id (core_const w)) ih).of_eq fun x => ?_
        congr 1
        cases h : PNP.FiniteAutomata.decideWord (w :: rest) x with
        | true =>
            have hm := (PNP.FiniteAutomata.decideWord_iff (w :: rest) x).mp h
            rcases List.mem_cons.mp hm with rfl | hrest
            · simp
            · have hr := (PNP.FiniteAutomata.decideWord_iff rest x).mpr hrest
              simp [hr]
        | false =>
            have hnot : x ∉ w :: rest := fun hm => by
              have ht := (PNP.FiniteAutomata.decideWord_iff (w :: rest) x).mpr hm
              rw [h] at ht; cases ht
            have hne : (x == w) = false := by
              cases heq : (x == w) with
              | false => rfl
              | true =>
                  exfalso
                  exact hnot (List.mem_cons.mpr (Or.inl (eq_of_beq heq)))
            have hr : PNP.FiniteAutomata.decideWord rest x = false := by
              cases hrest : PNP.FiniteAutomata.decideWord rest x with
              | false => rfl
              | true =>
                  exfalso
                  exact hnot (List.mem_cons.mpr
                    (Or.inr ((PNP.FiniteAutomata.decideWord_iff rest x).mp hrest)))
            simp [hne, hr]
  exact (concreteP_iff_corePolyTimeFn (PNP.FiniteAutomata.decideWord ws)).mpr hcore

/-- **Bridge 1 — Finite Automata & Sparse Slice Languages (`PNP.FiniteAutomata`):**
1. Every finite word list `ws` defines a regular, polynomially sparse language in `ConcreteP`,
   decided by the compiled DFA `FiniteAutomata.compile ws`.
2. For any language `S` and length `n`, the compiled DFA `FiniteAutomata.compile (sliceOf S n)`
   recognizes the exact length-`n` slice `sliceOf S n`.
3. Under `E = NE`, every sparse `S ∈ ConcreteNP` is both `P`-printable and has each length-`n`
   slice recognized by `FiniteAutomata.compile (sliceOf S n)` with polynomially bounded census. -/
theorem his85_finite_automata_sparse_slice_bridge :
    (∀ ws : List Word,
      Language.IsRegular ({w | w ∈ ws} : Language Bool) ∧
      IsSparseSlice (PNP.FiniteAutomata.decideWord ws) ∧
      ConcreteP (PNP.FiniteAutomata.decideWord ws) ∧
      (∀ w : Word, PNP.FiniteAutomata.decideWord ws w = true ↔ w ∈ ws)) ∧
    (∀ (S : Word → Bool) (n : Nat) (w : Word),
      w ∈ (PNP.FiniteAutomata.compile (sliceOf S n)).accepts ↔
        w.length = n ∧ S w = true) ∧
    ((∀ L : Word → Bool, ConcreteNE L → ConcreteE L) →
      ∀ S : Word → Bool, IsSparseSlice S → ConcreteNP S →
        IsPPrintable S ∧
        ∃ c d : Nat, ∀ n : Nat,
          (sliceOf S n).length ≤ c * n ^ d + c ∧
          ∀ w : Word,
            PNP.FiniteAutomata.decideWord (sliceOf S n) w = true ↔
              w.length = n ∧ S w = true) := by
  refine ⟨fun ws => ⟨PNP.FiniteAutomata.list_language_regular ws,
      finite_list_language_isSparse ws, finite_list_language_inConcreteP ws,
      PNP.FiniteAutomata.decideWord_iff ws⟩,
    fun S n w => (PNP.FiniteAutomata.compile_accepts (sliceOf S n) w).trans
      (mem_sliceOf_iff S n w),
    fun hENE S hSp hNP => ?_⟩
  refine ⟨his85_E_eq_NE_implies_sparse_NP_pPrintable hENE S hSp hNP, ?_⟩
  rcases hSp with ⟨c, d, hbound⟩
  refine ⟨c, d, fun n => ⟨hbound n, fun w =>
    (PNP.FiniteAutomata.decideWord_iff (sliceOf S n) w).trans (mem_sliceOf_iff S n w)⟩⟩

/-! ## Bridge 2: Computable Peano Proof Checking (`PNP.ComputablePeanoProof`) -/

/-- **Bridge 2 — Effective Sparse Reconstruction & Primitive-Recursive Peano Proof Checking:**
Combines HIS 1985 effective bit-by-bit slice reconstruction (`reconstructSliceExec_eq_sliceOf`)
and `E = NE` `P`-printability collapse with the primitive-recursive Peano proof checker
`ComputablePeanoProof.checkProofPeanoNat`, `primrecPred_proof_peano`, and its arithmetic
blueprint evaluation equivalence `checkProofBlueprint_eval_nat`. -/
theorem his85_effective_reconstruction_and_peano_proof_bridge :
    (∀ (S : Word → Bool) (n cap : Nat), census S n ≤ cap →
      reconstructSliceExec (censusLang S) (tallyBitLang S) n cap = sliceOf S n) ∧
    ((∀ L : Word → Bool, ConcreteNE L → ConcreteE L) →
      ∀ S : Word → Bool, IsSparseSlice S → ConcreteNP S → IsPPrintable S) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔ Proof Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
        Proof Peano d φ) :=
  ⟨reconstructSliceExec_eq_sliceOf,
   his85_E_eq_NE_implies_sparse_NP_pPrintable,
   PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat⟩

/-! ## Bridge 3: Alternating Time/Space Hierarchy (`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- **Bridge 3 — HIS 1985 Upward Separation & CKS Alternating Complexity Hierarchy:**
Unites the HIS 1985 upward-separation equivalence (`E = NE ↔` no sparse set in `NP \ P`,
`∃ sparse ∈ NP \ P ↔ E ≠ NE`, and `P = NP → E = NE`) with the Chandra–Kozen–Stockmeyer
alternation-vs.-space/time simulations (`APTIME`–`PSPACE`, `APSPACE`–`EXPTIME`, `ALOGSPACE`–`P`,
and bounded quantifier alternation `Σ_k` in deterministic space). -/
theorem his85_upward_sep_and_cks_alternation_bridge :
    ((∀ L : Word → Bool, ConcreteNE L → ConcreteE L) ↔
      (∀ S : Word → Bool, IsSparseSlice S → ConcreteNP S → ConcreteP S)) ∧
    ((∃ S : Word → Bool, IsSparseSlice S ∧ ConcreteNP S ∧ ¬ConcreteP S) ↔
      (∃ L : Word → Bool, ConcreteNE L ∧ ¬ConcreteE L)) ∧
    ((∀ L : Word → Bool, ConcreteNP L → ConcreteP L) →
      (∀ L : Word → Bool, ConcreteNE L → ConcreteE L)) ∧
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
  exact ⟨his85_E_eq_NE_iff_no_sparse_in_NP_diff_P,
    his85_exists_sparse_in_NP_diff_P_iff_E_ne_NE,
    his85_P_eq_NP_implies_E_eq_NE,
    hcks.2.1,
    hcks.2.2,
    PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-- Companion bridge pairing HIS 1985 upward separation directly with the full
`CKSAPTimeEqPSPACETheorem.apspace_exptime_simulations` (`APSPACE` ↔ `EXPTIME`) and
`alogspace_p_simulations` (`ALOGSPACE` ↔ `P`) simulation witnesses. -/
theorem his85_apspace_exptime_and_alogspace_p_bridge :
    ((∀ L : Word → Bool, ConcreteNE L → ConcreteE L) ↔
      (∀ S : Word → Bool, IsSparseSlice S → ConcreteNP S → ConcreteP S)) ∧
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
  ⟨his85_E_eq_NE_iff_no_sparse_in_NP_diff_P,
   PNP.CKSAPTimeEqPSPACETheorem.apspace_exptime_simulations.1,
   PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.1⟩

/-! ## Bridge 4: Prefix-Tree Pruning vs. `TQBF` Self-Reducibility (`PNP.SelfReduciblePSPACE`) -/

/-- **Bridge 4 — HIS 1985 Prefix-Tree Pruning & `TQBF` Downward Self-Reducibility:**
Pairs the HIS 1985 census-pruned prefix-tree enumeration (`prefixTreeEnum_eq_sliceOf`,
`prefixWithCensus_exact`, and `prefixWithCensus_mem_NP`) with `TQBF` local downward
self-reducibility (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`, and
`decodeQBF_encodeQBF`). -/
theorem his85_prefix_tree_and_tqbf_self_reducibility_bridge :
    (∀ (S : Word → Bool) (n : Nat),
      prefixTreeLevel (hasPrefixExt S n) n = sliceOf S n ∧
      (∀ d ≤ n, (prefixTreeLevel (hasPrefixExt S n) d).length ≤ census S n) ∧
      prefixTreeTotalNodes (hasPrefixExt S n) n ≤ (n + 1) * census S n) ∧
    (∀ (S : Word → Bool) (n : Nat) (u : Word),
      (PrefixWithCensus S n (census S n) u ↔ hasPrefixExt S n u = true) ∧
      (¬PrefixWithCensus S n (census S n) u ↔
        NotPrefixWithCensusWitness S n (census S n) u)) ∧
    (∀ (S : Word → Bool), ConcreteNP S → ConcreteNP (prefixLang S)) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.decodeQBF (PNP.SelfReduciblePSPACE.encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨prefixTreeEnum_eq_sliceOf,
   fun S n u => ⟨(prefixWithCensus_exact S n u).1.trans (hasPrefixExt_iff S n u).symm,
     (prefixWithCensus_exact S n u).2⟩,
   fun _ hNP => (prefixWithCensus_mem_NP hNP).1,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.decodeQBF_encodeQBF⟩

/-! ## Bridge 5: Grand Barrier & Constructive Separation Synthesis (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 — HIS 1985 Grand Barrier & Constructive Separation Atlas Synthesis:**
Unites:
1. Hartmanis–Immerman–Sewelson (1985) Upward Separation (`E = NE ↔` no sparse set in `NP \ P`,
   exact existential form `∃ S sparse ∈ NP \ P ↔ E ≠ NE`, `E = NE →` sparse `NP` is `P`-printable,
   and the physical `BinaryMachine` characterization);
2. Sparsity sharpness (`non_sparse_census_blowup_sharpness`: `allWordsLang ∈ P` and `halfDenseLang`
   fail polynomial sparsity and blow up the census/tally-bit encodings superpolynomially);
3. Choice-free constructive separations from `GrandBarrierSynthesis` (active-variable SAT
   equivalence and the constructive Shannon non-uniform lower bound `¬InPPoly diagonalHardLang`);
4. The four-barrier and escape-route synthesis from `GrandBarrierSynthesis` (relativization vs.
   white-box non-extensionality, Razborov–Rudich natural proofs vs. `firstHardTable` anti-largeness,
   indirect-diagonalization quartic tableau ceiling, and Williams/meta-complexity frontiers). -/
theorem his85_grand_barrier_atlas_synthesis [Entailment.Consistent Peano] :
    -- (1) HIS 1985 Upward Separation, `P`-printability collapse, and `BinaryMachine` bridge:
    (((∀ L : Word → Bool, ConcreteNE L → ConcreteE L) ↔
        (∀ S : Word → Bool, IsSparseSlice S → ConcreteNP S → ConcreteP S)) ∧
      ((∃ S : Word → Bool, IsSparseSlice S ∧ ConcreteNP S ∧ ¬ConcreteP S) ↔
        (∃ L : Word → Bool, ConcreteNE L ∧ ¬ConcreteE L)) ∧
      ((∀ L : Word → Bool, ConcreteNE L → ConcreteE L) →
        (∀ S : Word → Bool, IsSparseSlice S → ConcreteNP S → IsPPrintable S)) ∧
      ((∀ L : Word → Bool, ConcreteNE L → ConcreteE L) ↔
        (∀ S : Word → Bool, IsSparseSlice S →
          PNP.UniversalMachineNKt.InBM_NP S → PNP.SecondOrderBoundedArith.InBM_P S))) ∧
    -- (2) Sparsity sharpness boundary (`allWordsLang` & `halfDenseLang`):
    (ConcreteP allWordsLang ∧
      ¬IsSparseSlice allWordsLang ∧
      ¬IsSparseSlice halfDenseLang ∧
      (∀ c d : Nat, ∃ n : Nat,
        c * (n + 1) ^ d < natPair2 n (census allWordsLang n) ∧
        c * (n + 1) ^ d < natPair4 n (census allWordsLang n) 0 0) ∧
      (∀ c d : Nat, ∃ n : Nat,
        c * (n + 1) ^ d < natPair2 n (census halfDenseLang n))) ∧
    -- (3) Choice-free active-variable SAT equivalence & Shannon non-uniform lower bound:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Four-barrier & escape-route synthesis (relativization, natural proofs, indirect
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
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) :=
  ⟨⟨his85_E_eq_NE_iff_no_sparse_in_NP_diff_P,
    his85_exists_sparse_in_NP_diff_P_iff_E_ne_NE,
    his85_E_eq_NE_implies_sparse_NP_pPrintable,
    his85_E_eq_NE_iff_no_sparse_inBM_NP_diff_P⟩,
   non_sparse_census_blowup_sharpness,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.SparseUpwardSepHIS85Atlas
