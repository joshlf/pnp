/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BCO93RelativizedCollapseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Beigel–Chang–Ogiwara (1993) Grand Atlas: Difference Hierarchies, Relativized `PH`, and Bridges

This atlas connects the three flagship Beigel–Chang–Ogiwara (1993, *Mathematical Systems Theory*
26(3):293–310, `doi:10.1007/bf01371729`) theorems proved in
`PNP.BCO93RelativizedCollapseAndSharpnessTheorem` to five live formalizations across the `PNP`
library:

1. **Finite-State Automata Bridge (`PNP.FiniteAutomata`):** Constructs an explicit two-state
   `parityDFA : DFA Bool Bool` proving that `altDiff` on any descending Boolean chain agrees with
   DFA parity acceptance, and compiles every finite word list `ws` (decided by
   `PNP.FiniteAutomata.decideWord ws`) into `InPA A`, hence into `InSigmaP A j`, `InPiP A j`, and
   `InDiffK (InSigmaP A j) k` across every oracle `A`, `j`, and `k ≥ 1`.
2. **Computable Peano Proof-Complexity Bridge (`PNP.ComputablePeanoProof`):** Lifts bounded
   Peano Arithmetic proof existence (`checkProofPeanoNat d φ` for `d ≤ B`) into `MonoClass`,
   connecting `checkProofPeanoNat_iff`, `checkProofPeanoNat_thirteen_iff`, and
   `primrecPred_proof_peano` with BCO's unconditional `MonoClass` difference-hierarchy strictness
   and `bcoChainBits` evaluation.
3. **Alternating Time/Space Bridge (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs BCO's relativized
   `DIFF_k(Σ_j^{P,A})` collapse (`PH^A = Σ_{j+2}^{P,A} = DIFF_{2k-1}(Σ_{j+1}^{P,A}) =
   P^{Σ_{j+1}^{P,A}[⌈log₂ k⌉ + 1]}`) and contrapositive infinite-hierarchy barrier with
   Chandra–Kozen–Stockmeyer alternating time/space simulations (`aptime_pspace_simulations` and
   `sigma_in_dspace`).
4. **Downward Self-Reducibility Bridge (`PNP.SelfReduciblePSPACE`):** Pairs BCO's `k`-level
   difference-hierarchy collapse, unconditional monotone strictness, clocked-model non-vacuity, and
   `k = 1` vs. `k = 2` sharpness with `TQBF` downward self-reducibility
   (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`, `decodeQBF_encodeQBF`).
5. **Grand Barrier & Unconditional Separation Atlas (`PNP.GrandBarrierSynthesis`):** Unifies all
   three BCO flagship theorems and kernel-checked `k = 2, 3` `decide` witnesses with the
   constructive `diagonalHardLang ∉ P/poly` separation and the four-barrier synthesis
   (relativization, natural proofs, algebrization/tableau width, and easy-witness lower bounds).

## Scope Note

- **Machine model:** Our `P^A`, `Σ_j^{P,A}`, `Π_j^{P,A}`, `Δ_{j+1}^{P,A}`, `PH^A`, and
  `DIFF_k(Σ_j^{P,A})` classes are formalized over the concrete clocked oracle expression language
  `OExpr` (`Val` binary trees with explicit step-budget execution `execFuel` and a verified
  self-interpretable CEK simulator `univEvalVal`). This model is polynomially equivalent to
  standard multi-tape oracle Turing machines up to polynomial clock overhead, though a formal
  bi-simulation against a multi-tape Turing machine definition is not included in this module.
- **Open status of collapses:** All `DIFF_k(Σ_j^{P,A}) = co-DIFF_k(Σ_j^{P,A}) → PH^A` collapse
  results are conditional structural-complexity implications (and their contrapositive barriers).
  Whether the unrelativized Boolean Hierarchy `BH_k` or Polynomial Hierarchy `PH` collapses remains
  a major open problem in complexity theory.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DiffHierarchyPHCollapseBCO93Atlas

open PNP.BCO93DiffHierarchyOverPHCore
open PNP.BCO93HardStringInductionCore
open PNP.BCO93RelativizedCollapseAndSharpnessTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` — Parity DFA for `altDiff` & Finite DFA Languages in `P^A` -/

/-- Two-state deterministic finite automaton over `Bool` tracking the parity of `true` symbols. -/
def parityDFA : DFA Bool Bool where
  step := fun s b => if b then !s else s
  start := false
  accept := {s | s = true}

/-- Multi-step transition invariant of `parityDFA`: processing `bs` from state `s` flips `s` iff
`bs` contains an odd number of `true` bits. -/
theorem parityDFA_evalFrom (s : Bool) (bs : List Bool) :
    parityDFA.evalFrom s bs = xor s (decide (bs.count true % 2 = 1)) := by
  induction bs generalizing s with
  | nil => simp [parityDFA]
  | cons b rest ih =>
    rw [DFA.evalFrom_cons, ih]
    cases b <;> cases s <;> simp only [parityDFA, List.count_cons, beq_self_eq_true, ↓reduceIte,
      Bool.false_eq_true, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
    · rfl
    · rfl
    · cases h : rest.count true % 2 with
      | zero => simp [Nat.add_mod, h]
      | succ r =>
        have hr : r = 0 := by omega
        subst hr; simp [Nat.add_mod, h]
    · cases h : rest.count true % 2 with
      | zero => simp [Nat.add_mod, h]
      | succ r =>
        have hr : r = 0 := by omega
        subst hr; simp [Nat.add_mod, h]

/-- `parityDFA` accepts a Boolean list `bs` iff `bs` has odd Hamming weight. -/
theorem parityDFA_accepts_iff (bs : List Bool) :
    bs ∈ parityDFA.accepts ↔ bs.count true % 2 = 1 := by
  change parityDFA.evalFrom false bs = true ↔ _
  rw [parityDFA_evalFrom]
  simp [Bool.false_xor]

/-- On every descending Boolean chain `replicate a true ++ replicate b false`, `parityDFA`
acceptance agrees identically with BCO's alternating difference `altDiff`. -/
theorem parityDFA_agrees_with_altDiff_chain (a b : ℕ) :
    ((List.replicate a true ++ List.replicate b false) ∈ parityDFA.accepts) ↔
      altDiff (List.replicate a true ++ List.replicate b false) = true := by
  rw [parityDFA_accepts_iff, altDiff_replicate_true_append_false, decide_eq_true_eq]
  simp [List.count_append, List.count_replicate]

/-- Lift a finite word list `ws : List (List Bool)` to a `Val` language matching exact canonical
`wordToVal` encodings of words in `ws`. -/
def finiteWordListLang (ws : List (List Bool)) (x : Val) : Bool :=
  ws.any fun w => decide (x = wordToVal w)

/-- On every canonical word encoding `wordToVal w`, `finiteWordListLang ws` agrees identically with
the compiled DFA decider `PNP.FiniteAutomata.decideWord ws`. -/
theorem finiteWordListLang_eq_decideWord (ws : List (List Bool)) (w : List Bool) :
    finiteWordListLang ws (wordToVal w) = PNP.FiniteAutomata.decideWord ws w := by
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff]
  simp only [finiteWordListLang, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w', hw', heq⟩
    have hww : w = w' := by
      have h1 := congrArg valToWord heq
      simpa [valToWord_wordToVal] using h1
    rwa [hww]
  · intro hw
    exact ⟨w, hw, rfl⟩

/-- Every finite word-list language `finiteWordListLang ws` is computable in `InPA A` (hence lies in
`InSigmaP A j`, `InPiP A j`, and `InDiffK (InSigmaP A j) k` for every oracle `A`, `j`, `k ≥ 1`). -/
theorem finiteWordListLang_in_diff_hierarchy (A : Oracle) (ws : List (List Bool)) (j k : ℕ)
    (hk : 1 ≤ k) :
    InPA A (finiteWordListLang ws) ∧
    InSigmaP A j (finiteWordListLang ws) ∧
    InPiP A j (finiteWordListLang ws) ∧
    InDiffK (InSigmaP A j) k (finiteWordListLang ws) := by
  have hPA : InPA A (finiteWordListLang ws) := by
    induction ws with
    | nil => exact inPA_const A false
    | cons w rest ih =>
      have heq : InPA A (fun x => decide (x = wordToVal w)) := by
        refine (PolyPureFn.toPolyOProg
          (polyPureFn_eqVal.comp (polyPureFn_id.pair (polyPureFn_const (wordToVal w)))) A).of_eq
          fun x => ?_
        simp [evalEqVal]
      exact inPA_of_eq (inPA_or heq ih) fun x => by simp [finiteWordListLang]
  have hSig : InSigmaP A j (finiteWordListLang ws) := inPA_subset_inSigmaP j hPA
  have hPi : InPiP A j (finiteWordListLang ws) := inPA_subset_inSigmaP j (inPA_not hPA)
  have hDiff : InDiffK (InSigmaP A j) k (finiteWordListLang ws) := by
    have h1 : InDiffK (InSigmaP A j) 1 (finiteWordListLang ws) :=
      (inDiffK_one_iff (InSigmaP A j) _).mpr hSig
    have hmono : ∀ m : ℕ, 1 ≤ m → InDiffK (InSigmaP A j) m (finiteWordListLang ws) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => exact h1
        | succ m =>
          exact (diff_hierarchy_inclusion_chain A j (m + 1) _ (Or.inl (ih (by omega)))).1.1
    exact hmono k hk
  exact ⟨hPA, hSig, hPi, hDiff⟩

/-- Bridge 1 Theorem (`bridge_finiteAutomata_parity_and_bco`): unites the `parityDFA`/`altDiff`
chain correspondence, the compiled-DFA-to-`InPA`/`DIFF_k` embedding, and a kernel-checked `decide`
witness on concrete words and descending chains. -/
theorem bridge_finiteAutomata_parity_and_bco (A : Oracle) (ws : List (List Bool)) (j k : ℕ)
    (hk : 1 ≤ k) :
    (∀ a b : ℕ,
      ((List.replicate a true ++ List.replicate b false) ∈ parityDFA.accepts) ↔
        altDiff (List.replicate a true ++ List.replicate b false) = true) ∧
    (∀ w : List Bool,
      finiteWordListLang ws (wordToVal w) = PNP.FiniteAutomata.decideWord ws w) ∧
    InDiffK (InSigmaP A j) k (finiteWordListLang ws) ∧
    (PNP.FiniteAutomata.decideWord [[true], [true, false]] [true, false] = true ∧
      parityDFA.eval [true, true, true, false] = altDiff [true, true, true, false]) :=
  ⟨parityDFA_agrees_with_altDiff_chain,
    finiteWordListLang_eq_decideWord ws,
    (finiteWordListLang_in_diff_hierarchy A ws j k hk).2.2.2,
    by decide⟩

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Monotone Peano Proof-Length Thresholds -/

/-- Executable check for whether Peano Arithmetic proves formula code `φ` via some proof code
`d ≤ B`, built directly on `PNP.ComputablePeanoProof.checkProofPeanoNat`. -/
def peanoHasProofLe (φ B : ℕ) : Bool :=
  (List.range (B + 1)).any fun d => PNP.ComputablePeanoProof.checkProofPeanoNat d φ

/-- `peanoHasProofLe φ B = true` iff there exists a PA proof `d ≤ B` of `φ`. -/
theorem peanoHasProofLe_iff (φ B : ℕ) :
    peanoHasProofLe φ B = true ↔
      ∃ d ≤ B, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof 𝗣𝗔 d φ := by
  simp only [peanoHasProofLe, List.any_eq_true, List.mem_range,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff]
  constructor
  · rintro ⟨d, hd, hpf⟩; exact ⟨d, by omega, hpf⟩
  · rintro ⟨d, hd, hpf⟩; exact ⟨d, by omega, hpf⟩

/-- Language-level Peano proof-length threshold predicate on unary `Val` bounds. -/
def peanoProofThresholdLang (φ : ℕ) (x : Val) : Bool :=
  peanoHasProofLe φ (valToNat x)

/-- For EVERY formula code `φ`, `peanoProofThresholdLang φ` belongs to `MonoClass`. -/
theorem peanoProofThresholdLang_mem_monoClass (φ : ℕ) :
    MonoClass (peanoProofThresholdLang φ) := by
  intro n₁ n₂ hle h1
  simp only [peanoProofThresholdLang, valToNat_natToVal, peanoHasProofLe_iff] at h1 ⊢
  rcases h1 with ⟨d, hd, hpf⟩
  exact ⟨d, le_trans hd hle, hpf⟩

/-- Bridge 2 Theorem (`bridge_computablePeanoProof_mono_diff`): pairs the monotone Peano
proof-length threshold class, the exact `checkProofPeanoNat` / `badCode` / primitive-recursiveness
theorems from `PNP.ComputablePeanoProof`, and BCO's unconditional `MonoClass` strictness. -/
theorem bridge_computablePeanoProof_mono_diff (φ : ℕ) (k : ℕ) :
    MonoClass (peanoProofThresholdLang φ) ∧
    (∀ B : ℕ, peanoHasProofLe φ B = true ↔
      ∃ d ≤ B, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof 𝗣𝗔 d φ) ∧
    (∀ m : ℕ, PNP.ComputablePeanoProof.checkProofPeanoNat m 13 = true ↔
      PNP.FiniteObstruction.badCode m) ∧
    PrimrecPred (fun p : ℕ × ℕ => FFL.FirstOrder.Arithmetic.Bootstrapping.Proof 𝗣𝗔 p.1 p.2) ∧
    (∃ M : Lang, InDiffK MonoClass (k + 1) M ∧ ¬ InDiffK MonoClass k M) :=
  ⟨peanoProofThresholdLang_mem_monoClass φ,
    peanoHasProofLe_iff φ,
    PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff,
    PNP.ComputablePeanoProof.primrecPred_proof_peano,
    (monotone_diff_hierarchy_strict k).1⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Alternating Time/Space vs. BCO `PH^A` Collapse -/

/-- Bridge 3 Theorem (`bridge_cks_aptime_pspace_and_bco93`): pairs BCO's sharp relativized
`DIFF_k(Σ_j^{P,A})` collapse and infinite-difference-hierarchy contrapositive barrier with
Chandra–Kozen–Stockmeyer's `APTIME`/`PSPACE` alternating simulations (`PSPACE ⊆ NPSPACE`, `APTIME`
complement closure, and `sigma_in_dspace`). -/
theorem bridge_cks_aptime_pspace_and_bco93 (A : Oracle) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ((∀ L : Lang, InDiffK (InSigmaP A j) k L ↔ InCoDiffK (InSigmaP A j) k L) →
      (∀ L : Lang, InPH A L ↔ InSigmaP A (j + 2) L) ∧
      (∀ L : Lang, InPH A L ↔ InDiffK (InSigmaP A (j + 1)) (2 * k - 1) L) ∧
      (∀ L : Lang, InPH A L ↔ InPQueryConst A (InSigmaP A (j + 1)) (Nat.clog 2 k + 1) L)) ∧
    ((∃ L : Lang, InSigmaP A (j + 2) L ∧ ¬ InPiP A (j + 2) L) →
      ∀ m : ℕ, 1 ≤ m →
        ¬ (∀ L : Lang, InDiffK (InSigmaP A j) m L ↔ InCoDiffK (InSigmaP A j) m L)) ∧
    (∀ L : List Bool → Bool,
      PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L : List Bool → Bool,
      PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME fun x => !L x) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (r : ℕ) (ex : Bool),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          { k := r, ex := ex, ys := [], w := [] } (r * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V r ex []) :=
  ⟨fun hcol =>
      let h := bco93_diff_collapse_implies_ph_collapse A hj hk hcol
      ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩,
    fun hsep m hm => (relativized_ph_sep_implies_infinite_diff_hierarchy A hj hsep m hm).1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
    fun m V r ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V r ex).1⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — `TQBF` Downward Self-Reducibility vs. BCO Sharpness -/

/-- Bridge 4 Theorem (`bridge_selfReduciblePSPACE_and_bco93`): pairs BCO's `k = 1` vs. `k = 2`
sharpness, clocked-transducer non-vacuity (`no_oexpr_exp_output`), and `MonoClass` strictness with
`TQBF` downward self-reducibility (`passesQBFLocalTests_iff_correct`, strictly shrinking encoded
restrictions, and `decodeQBF_encodeQBF`). -/
theorem bridge_selfReduciblePSPACE_and_bco93 (A : Oracle) {j : ℕ} (hj : 1 ≤ j) :
    ((∀ L : Lang, InDiffK (InSigmaP A j) 1 L ↔ InCoDiffK (InSigmaP A j) 1 L) →
      ∀ L : Lang, InPH A L ↔ InSigmaP A j L) ∧
    (∀ pure : Bool, ¬ PolyFn pure A (fun x => natToVal (2 ^ x.size))) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
          PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
          run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      List.length (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)) <
        List.length (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.decodeQBF (PNP.SelfReduciblePSPACE.encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨fun hcol => (bco93_k_eq_1_collapse_to_sigma_j A hj hcol).2,
    fun pure => no_oexpr_exp_output pure A,
    PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
    PNP.SelfReduciblePSPACE.decodeQBF_encodeQBF⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` & Grand BCO (1993) Atlas Theorem -/

/-- **Grand BCO (1993) Atlas Theorem (`bco93_grand_atlas_theorem`):**
synthesizes all three Beigel–Chang–Ogiwara (1993) flagship theorems, the kernel-checked `k = 2`
and interior `k = 3` (`ℓ* = 1`) reduction witnesses, the finite-automata and Peano-proof bridges,
and the strictly non-wrapper unconditional separation (`diagonalHardLang ∉ P/poly`, active-variable
SAT fidelity) plus the four-barrier synthesis (`PNP.GrandBarrierSynthesis`). -/
theorem bco93_grand_atlas_theorem [FFL.Entailment.Consistent 𝗣𝗔] :
    -- 1. BCO Flagship Theorem 1 (universal over all oracles `A`, `j ≥ 1`, `k ≥ 1`):
    (∀ (A : Oracle) (j k : ℕ), 1 ≤ j → 1 ≤ k →
      (∀ L : Lang, InDiffK (InSigmaP A j) k L ↔ InCoDiffK (InSigmaP A j) k L) →
      (∀ L : Lang, InSigmaP A (j + 2) L ↔ InPiP A (j + 2) L) ∧
      (∀ L : Lang, InPH A L ↔ InSigmaP A (j + 2) L) ∧
      (∀ L : Lang, InPH A L ↔ InDiffK (InSigmaP A (j + 1)) (2 * k - 1) L) ∧
      (∀ L : Lang, InPH A L ↔ InPQueryConst A (InSigmaP A (j + 1)) (Nat.clog 2 k + 1) L) ∧
      (∀ L : Lang, InPH A L → InDeltaP A (j + 2) L) ∧
      (∀ L : Lang, InPiP A j L → InSigmaPAdvice A j L)) ∧
    -- 2. BCO Flagship Theorem 2 (contrapositive infinite `DIFF` barrier & inter-level trade-off):
    (∀ (A : Oracle) (j : ℕ), 1 ≤ j →
      (∃ L : Lang, InSigmaP A (j + 2) L ∧ ¬ InPiP A (j + 2) L) →
      ∀ k : ℕ, 1 ≤ k →
        ¬ (∀ L : Lang, InDiffK (InSigmaP A j) k L ↔ InCoDiffK (InSigmaP A j) k L) ∧
        ∃ L : Lang, InDiffK (InSigmaP A j) (k + 1) L ∧ ¬ InDiffK (InSigmaP A j) k L) ∧
    (∀ (A : Oracle) (j k : ℕ), 1 ≤ j → 1 ≤ k →
      ¬ (∀ L : Lang,
        InDiffK (InSigmaP A (j + 1)) (2 * k - 1) L ↔
          InCoDiffK (InSigmaP A (j + 1)) (2 * k - 1) L) →
      ¬ (∀ L : Lang, InDiffK (InSigmaP A j) k L ↔ InCoDiffK (InSigmaP A j) k L) ∧
      ∃ L : Lang, InDiffK (InSigmaP A j) (k + 1) L ∧ ¬ InDiffK (InSigmaP A j) k L) ∧
    -- 3. BCO Flagship Theorem 3 (monotone strictness, non-vacuity, and `k = 2, 3` witnesses):
    (∀ k : ℕ,
      (∃ M : Lang, InDiffK MonoClass (k + 1) M ∧ ¬ InDiffK MonoClass k M) ∧
      (∃ M : Lang, InCoDiffK MonoClass k M ∧ ¬ InDiffK MonoClass k M)) ∧
    (∀ (pure : Bool) (A : Oracle), ¬ PolyFn pure A (fun x => natToVal (2 ^ x.size))) ∧
    (IsMaxHardSeq toyU toyH2 2 1 [.bit false] ∧
      IsMaxHardSeq toyU toyH3 3 1 [.bit false] ∧
      ¬ ExistsHardSeq toyU toyH3 3 1 2) ∧
    -- 4. Choice-free constructive separations (strictly non-wrapper conjuncts):
    (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    -- 5. Four-barrier & escape-route synthesis (relativization, natural proofs, tableau, Williams):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
                PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
                PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ}
        (_a : PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast),
        False) ∧
      ((PNP.SATCertificate.InNP fun x => !PNP.SATCertificate.satWord x) ↔
        (FFL.FirstOrder.Semiformula.Evalb (M := ℕ) ![]) PNP.CoNPQuestionsAndKPT.coSatExists)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hsep := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨fun A j k hj hk hcol => ?_,
    fun A j hj h => relativized_ph_sep_implies_infinite_diff_hierarchy A hj h,
    fun A j k hj hk h => bco93_diff_level_tradeoff A hj hk h,
    monotone_diff_hierarchy_strict,
    no_oexpr_exp_output,
    ⟨toyH2_maxHardSeq_and_recovery.1,
      toyH3_interior_maxHardSeq_and_recovery.2.2.1,
      toyH3_interior_maxHardSeq_and_recovery.2.1⟩,
    hsep.1,
    hsep.2.1,
    ⟨⟨hbar.1.1.1, hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩,
      hbar.2.1.1,
      hbar.2.2.2.1,
      hbar.2.2.2.2.2.2⟩⟩
  have h := bco93_diff_collapse_implies_ph_collapse A hj hk hcol
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

end PNP.DiffHierarchyPHCollapseBCO93Atlas
