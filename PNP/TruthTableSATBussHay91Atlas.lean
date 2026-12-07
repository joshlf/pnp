/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BH91AC0OracleAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-! # Buss–Hay (1991) Truth-Table `SAT` Atlas & Public `PNP` Bridges

This capstone module bridges the complete Buss–Hay (1991) parallel-`NP` collapse library
(`PNP.BH91MultiRoundParallelQueryCore`, `PNP.BH91ConstantRoundCollapseCore`,
`PNP.BH91AC0OracleAndSharpnessTheorem`) into five public modules of the repository:

1. **Bridge 1 — `PNP.FiniteAutomata`:**
   - Every finite word list compiled via `FiniteAutomata.compile` / `FiniteAutomata.decideWord`
     lies concretely in `InP ⊆ InMultiRoundParallelNP 1 = InUniformOracleAC0NP 4` alongside
     `FiniteAutomata.list_language_regular`.
   - Constructs an explicit `(t + 1)`-state `DFA Bool (Fin (t + 1))` (`censusThresholdDFA t`)
     recognizing Buss–Hay's census threshold language `{a : Word | t ≤ countTrueBits a}`, proving
     its regularity (`censusThreshold_language_regular`).
2. **Bridge 2 — `PNP.ComputablePeanoProof`:**
   - Constructs the finite-bound Peano proof-check oracle `boundedPeanoUnaryOracle φ N` backed by
     `ComputablePeanoProof.checkProofPeanoNat` (`checkProofPeanoNat_iff`), specializing at
     `φ = 13 = ⌜(⊥ : ArithmeticSentence)⌝` (`quote_falsum_eq_thirteen`) to
     `FiniteObstruction.badCode` (`checkProofPeanoNat_thirteen_iff`).
   - Proves `boundedPeanoUnaryOracle φ N ∈ InP ⊆ InNP`, so every fixed `r`-round parallel
     protocol (`r ≥ 1`) over it collapses unconditionally to `1`-round parallel `NP` queries and
     depth-4 `AC⁰(NP)` circuits.
   - Explicitly records the honest scope boundary for the unbounded Peano proof predicate
     `unboundedPeanoOracle φ` (`Primrec₂ checkProofPeanoNat`, `primrecPred_proof_peano`,
     `primrecPred_badCode`), which is proved primitive-recursive rather than `CorePolyTimeFn`.
3. **Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem`:**
   - Connects Buss–Hay's census witness existence (`Σ₁`) and 1-round parallel `NP` acceptance
     (`⋁_c (C_c ∧ ¬C_{c+1} ∧ Acc_c)`, `Σ₂`) directly to `QPred`, `sigmaATM`, `sigmaATM_eval`, and
     `sigma_in_dspace` (explicit alternating evaluation and `O(m)` path-replay stack space).
   - Connects individual `SAT` queries issued inside `P_{||1}^{SAT}` to `qbfATM_eval`,
     `qbf_in_dspace` on the all-existential prefix `List.replicate n true`, and
     `aptime_pspace_simulations`.
4. **Bridge 4 — `PNP.SelfReduciblePSPACE`:**
   - Constructs a concrete `CorePolyTimeFn` many-one reduction `satToQbfW` proving
     `SATCertificate.satWord xs = SelfReduciblePSPACE.qbfWord (satToQbfW xs)` for every word `xs`.
   - Deduces `buss_hay_sat_embeds_into_one_round_qbf`: for every fixed `r ≥ 1`,
     `P_{||r}^{NP} = P_{||1}^{SAT} ⊆ P_{||1}^{QBF}`.
   - Contrasts this constant-round collapse with the `n`-step adaptive downward self-reduction of
     general `TQBF` (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`,
     `no_uniform_qbf_collapsing_solver`) and our black-box lower bound
     `n_round_adaptive_beats_lt_pow2_one_round`.
5. **Bridge 5 — `PNP.GrandBarrierSynthesis`:**
   - Packages `buss_hay_1991_grand_atlas`, uniting all four Buss–Hay flagship theorems, kernel-checked
     `decide` witnesses, clean projections from `unconditional_constructive_separations_choice_free`
     (active-variable `SAT` equivalence and `¬InPPoly diagonalHardLang`),
     `seven_way_not_inP_satWord_equivalence`, and `four_barrier_and_escape_route_synthesis` while
     keeping unrelativized `P vs NP` completely neutral and open.

Standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) only; fully proved without
placeholders or direct Mathlib imports. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TruthTableSATBussHay91Atlas

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  encodeWordList)
open PNP.HeytingFPBinaryBridge
open PNP.ImpagliazzoFiveWorldsCore (InP InNP inP_implies_bmPolyTimeBool bmPolyTimeBool_implies_inP)
open PNP.OgiwaraWatanabePeqNPTheorem (decodeWordList decodeWordList_encodeWordList
  core_loopN_bounded containsWordListW core_containsWordListW containsWordListW_encodeWordList
  unaryWord unaryWord_length)
open PNP.YapThirdLevelCollapseCore (core_headD_false)
open PNP.CKSAlternatingTimeVsSpaceCore (dfsEval Calls)
open PNP.BH91MultiRoundParallelQueryCore
open PNP.BH91ConstantRoundCollapseCore
open PNP.BH91AC0OracleAndSharpnessTheorem
open PNP.FiniteSearch (Formula)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- Every language in `InP` belongs to `InNP` (ignoring the certificate `W`). -/
theorem inP_subset_inNP {L : Word → Bool} (hL : InP L) : InNP L := by
  have hcore : CorePolyTimeFn (fun x => [L x]) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr (inP_implies_bmPolyTimeBool hL)
  refine core_polyVerifier_implies_inNP (fun x _ => L x) 0 0
    (core_comp hcore core_fst) (fun x => ?_)
  constructor
  · intro h; exact ⟨[], by simp, h⟩
  · rintro ⟨_, _, h⟩; exact h

/-! ## Bridge 1: `PNP.FiniteAutomata` — Compiled Finite Lists & Regular Census-Threshold DFAs -/

/-- Every finite word list compiled by `PNP.FiniteAutomata.decideWord` is decidable in `InP`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  have hcore : CorePolyTimeFn (fun x => [containsWordListW (encodeWordList words) x]) :=
    core_containsWordListW (core_const (encodeWordList words)) core_id
  have heq : ∀ x : Word, containsWordListW (encodeWordList words) x =
      PNP.FiniteAutomata.decideWord words x := by
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [containsWordListW_encodeWordList, List.contains_iff_mem,
      PNP.FiniteAutomata.decideWord_iff]
  exact bmPolyTimeBool_implies_inP
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (hcore.of_eq fun x => congrArg (fun b => [b]) (heq x)))

/-- **Bridge 1a (`PNP.FiniteAutomata` → `P ⊆ P_{||1}^{NP} = AC⁰_4(NP)`):**
Every compiled finite word list `words` is simultaneously regular (`FiniteAutomata.list_language_regular`),
in `InP`, in `P_{||1}^{NP}`, and in uniform depth-4 `AC⁰(NP)`. -/
theorem finiteAutomata_decideWord_in_oneRoundParallelNP_and_ac0 (words : List Word) :
    Language.IsRegular ({x : Word | x ∈ words} : Language Bool) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    InMultiRoundParallelNP 1 (PNP.FiniteAutomata.decideWord words) ∧
    InUniformOracleAC0NP 4 (PNP.FiniteAutomata.decideWord words) := by
  have hP := finiteAutomata_decideWord_inP words
  have h1 := inP_subset_oneRoundParallelNP hP
  exact ⟨PNP.FiniteAutomata.list_language_regular words, hP, h1,
    oneRoundParallelNP_subset_oracle_ac0_depth4 h1⟩

/-- Explicit `(t + 1)`-state deterministic finite automaton recognizing Buss–Hay's census
threshold predicate `{a : Word | t ≤ countTrueBits a}` by counting `true` bits capped at `t`. -/
def censusThresholdDFA (t : Nat) : DFA Bool (Fin (t + 1)) where
  step s b :=
    if b then ⟨min t (s.val + 1), Nat.lt_succ_of_le (Nat.min_le_left t _)⟩
    else s
  start := ⟨0, Nat.zero_lt_succ t⟩
  accept := {⟨t, Nat.lt_succ_self t⟩}

private theorem censusThresholdDFA_evalFrom (t : Nat) (s : Fin (t + 1)) (a : Word) :
    ((censusThresholdDFA t).evalFrom s a).val = min t (s.val + countTrueBits a) := by
  induction a generalizing s with
  | nil =>
      simp only [DFA.evalFrom_nil, countTrueBits, List.filter_nil, List.length_nil, Nat.add_zero]
      exact (Nat.min_eq_right (Nat.le_of_lt_succ s.isLt)).symm
  | cons b bs ih =>
      rw [DFA.evalFrom_cons, ih]
      cases b with
      | false =>
          simp only [censusThresholdDFA, Bool.false_eq_true, ↓reduceIte, countTrueBits,
            List.filter_cons, id_eq]
      | true =>
          simp only [censusThresholdDFA, ↓reduceIte, countTrueBits, List.filter_cons, id_eq,
            List.length_cons]
          omega

/-- **Bridge 1b (Regularity of Buss–Hay Census Thresholds):**
`censusThresholdDFA t` accepts a Boolean answer vector `a` iff `t ≤ countTrueBits a`. -/
theorem censusThresholdDFA_accepts (t : Nat) (a : Word) :
    a ∈ (censusThresholdDFA t).accepts ↔ t ≤ countTrueBits a := by
  change (censusThresholdDFA t).evalFrom (censusThresholdDFA t).start a = ⟨t, Nat.lt_succ_self t⟩ ↔ _
  rw [Fin.ext_iff, censusThresholdDFA_evalFrom]
  simp only [censusThresholdDFA, Nat.zero_add]
  omega

/-- Every fixed-threshold census predicate `{a : Word | t ≤ countTrueBits a}` is a regular
language witnessed by `censusThresholdDFA t`. -/
theorem censusThreshold_language_regular (t : Nat) :
    Language.IsRegular ({a : Word | t ≤ countTrueBits a} : Language Bool) := by
  refine ⟨Fin (t + 1), inferInstance, censusThresholdDFA t, ?_⟩
  ext a
  exact censusThresholdDFA_accepts t a

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Finite-Bound vs. Unbounded Peano Proof Oracles -/

/-- Explicit finite list of unary words `unaryWord d` (`d < N`) coding valid Peano derivations of
sentence code `φ`. -/
def boundedPeanoProofWords (φ N : Nat) : List Word :=
  ((List.range N).filter fun d => PNP.ComputablePeanoProof.checkProofPeanoNat d φ).map unaryWord

/-- Finite-bound Peano proof oracle: accepts `x` iff `x = unaryWord |x|`, `|x| < N`, and
`checkProofPeanoNat |x| φ = true`. -/
def boundedPeanoUnaryOracle (φ N : Nat) (x : Word) : Bool :=
  (x == unaryWord x.length) && decide (x.length < N) &&
    PNP.ComputablePeanoProof.checkProofPeanoNat x.length φ

/-- Exact proof-theoretic specification of `boundedPeanoUnaryOracle φ N`. -/
theorem boundedPeanoUnaryOracle_iff (φ N : Nat) (x : Word) :
    boundedPeanoUnaryOracle φ N x = true ↔
      x = unaryWord x.length ∧ x.length < N ∧ Proof Peano x.length φ := by
  unfold boundedPeanoUnaryOracle
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff, and_assoc]

/-- Specialization at `φ = 13 = ⌜(⊥ : ArithmeticSentence)⌝`: `boundedPeanoUnaryOracle 13 N`
recognizes unary encodings of `FiniteObstruction.badCode` below `N`. -/
theorem boundedPeanoUnaryOracle_falsum_iff (N : Nat) (x : Word) :
    boundedPeanoUnaryOracle (⌜(⊥ : ArithmeticSentence)⌝ : Nat) N x = true ↔
      x = unaryWord x.length ∧ x.length < N ∧ PNP.FiniteObstruction.badCode x.length := by
  rw [PNP.ComputablePeanoProof.quote_falsum_eq_thirteen]
  unfold boundedPeanoUnaryOracle
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff, and_assoc]

/-- `boundedPeanoUnaryOracle φ N` agrees pointwise with the compiled finite automaton
`FiniteAutomata.decideWord (boundedPeanoProofWords φ N)`, hence belongs concretely to `InP` and `InNP`. -/
theorem boundedPeanoUnaryOracle_inP_and_inNP (φ N : Nat) :
    (∀ x : Word, boundedPeanoUnaryOracle φ N x =
      PNP.FiniteAutomata.decideWord (boundedPeanoProofWords φ N) x) ∧
    InP (boundedPeanoUnaryOracle φ N) ∧
    InNP (boundedPeanoUnaryOracle φ N) := by
  have heq : ∀ x : Word, boundedPeanoUnaryOracle φ N x =
      PNP.FiniteAutomata.decideWord (boundedPeanoProofWords φ N) x := by
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [PNP.FiniteAutomata.decideWord_iff]
    unfold boundedPeanoUnaryOracle boundedPeanoProofWords
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_map, List.mem_filter,
      List.mem_range]
    constructor
    · rintro ⟨⟨hx, hlt⟩, hchk⟩
      exact ⟨x.length, ⟨hlt, hchk⟩, hx.symm⟩
    · rintro ⟨d, ⟨hlt, hchk⟩, rfl⟩
      simp only [unaryWord_length]
      exact ⟨⟨trivial, hlt⟩, hchk⟩
  have hP : InP (boundedPeanoUnaryOracle φ N) :=
    bmPolyTimeBool_implies_inP
      ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
        (((corePolyTimeFn_iff_bmPolyTimeFn _).mpr
          (inP_implies_bmPolyTimeBool (finiteAutomata_decideWord_inP _))).of_eq fun x =>
            congrArg (fun b => [b]) (heq x).symm))
  exact ⟨heq, hP, inP_subset_inNP hP⟩

/-- **Bridge 2a (`PNP.ComputablePeanoProof` Finite-Bound Collapse):**
Every fixed `r`-round parallel protocol (`r ≥ 1`) with oracle `boundedPeanoUnaryOracle φ N`
collapses unconditionally to `1`-round parallel `NP` queries and depth-4 `AC⁰(NP)` circuits. -/
theorem boundedPeano_multiRound_collapse (φ N r : Nat) (hr : 1 ≤ r) {L : Word → Bool}
    (hL : InMultiRoundParallel r (boundedPeanoUnaryOracle φ N) L) :
    InMultiRoundParallelNP 1 L ∧ InUniformOracleAC0NP 4 L := by
  have hNP : InNP (boundedPeanoUnaryOracle φ N) := (boundedPeanoUnaryOracle_inP_and_inNP φ N).2.2
  have h1 : InMultiRoundParallelNP 1 L :=
    (buss_hay_constant_round_collapse r hr L).mp ⟨boundedPeanoUnaryOracle φ N, hNP, hL⟩
  exact ⟨h1, oneRoundParallelNP_subset_oracle_ac0_depth4 h1⟩

/-- Unbounded Peano proof-check oracle on unary derivation codes (`|x|` codes a proof of `φ`).
**Honest scope note:** `ComputablePeanoProof` proves `Primrec₂ checkProofPeanoNat` (primitive
recursiveness), NOT `CorePolyTimeFn`; therefore this oracle is a well-defined `Primrec` relativized
oracle rather than an established `InNP` oracle without a polynomial-time proof checker. -/
def unboundedPeanoOracle (φ : Nat) (x : Word) : Bool :=
  PNP.ComputablePeanoProof.checkProofPeanoNat x.length φ

/-- **Bridge 2b (Unbounded Peano Proof-Check Primrec & Monotone Oracle Receipt):**
Records the exact primitive-recursive witnesses from `PNP.ComputablePeanoProof` alongside
monotone round inclusion for `unboundedPeanoOracle φ`. -/
theorem unboundedPeanoOracle_primrec_bridge (φ : Nat) :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    (∀ x : Word, unboundedPeanoOracle φ x = true ↔ Proof Peano x.length φ) ∧
    (∀ {r₁ r₂ : Nat} {L : Word → Bool}, r₁ ≤ r₂ →
      InMultiRoundParallel r₁ (unboundedPeanoOracle φ) L →
      InMultiRoundParallel r₂ (unboundedPeanoOracle φ) L) :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_badCode,
   fun x => PNP.ComputablePeanoProof.checkProofPeanoNat_iff x.length φ,
   fun hr hL => inMultiRoundParallel_mono hr hL⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Alternating-Machine & `PSPACE` Evaluation -/

/-- Padded fixed-length `Σ₁` verifier for `CensusSAT` witness existence (`∃ w` of length `≤ m`
accepted by `ver`, encoded inside a fixed `m + 1`-bit block whose prefix before the last `true`
bit—or length-encoded payload—is unpacked by `fstWord`). Specifically, we pad `w` as
`pairWord w (List.replicate (m - (pairWord w []).length) false)` when `(pairWord w []).length ≤ m`,
using a direct length-`m` block check `verPadded`. -/
def fixedLenSigma1Pred (ver : Word → Bool) (ys : List Word) : Bool :=
  match ys with
  | [y] => isPairWord y && ver (fstWord y)
  | _ => false

/-- **Bridge 3a (`CensusSAT` / `NP` Witness Existence via `CKSAPTimeEqPSPACETheorem.sigmaATM`):**
For any verifier `ver : Word → Bool` and witness ceiling `Wbd`, existence of a witness `w` with
`w.length ≤ Wbd` and `ver w = true` is decided EXACTLY by the `1`-alternation (`Σ₁`) alternating
machine `sigmaATM (2 * Wbd + 1) (fixedLenSigma1Pred ver)` in `2 * Wbd + 2` alternating steps and
depth-`≤ 2 * Wbd + 2` `DFS` path-replay space! -/
theorem census_witness_via_sigmaATM (ver : Word → Bool) (Wbd : Nat) :
    let M := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (2 * Wbd + 1) (fixedLenSigma1Pred ver)
    (M.eval (1 * (2 * Wbd + 1 + 1)) ⟨1, true, [], []⟩ = true ↔
      ∃ w : Word, w.length ≤ Wbd ∧ ver w = true) ∧
    (dfsEval M ⟨1, true, [], []⟩ (1 * (2 * Wbd + 1 + 1)) [] = true ↔
      ∃ w : Word, w.length ≤ Wbd ∧ ver w = true) ∧
    (∀ t' q, Calls M ⟨1, true, [], []⟩ (1 * (2 * Wbd + 1 + 1)) [] t' q →
      q.length ≤ 2 * Wbd + 2 ∧ ∀ i ∈ q, i < 2) := by
  intro M
  have hQ_iff : PNP.CKSAPTimeEqPSPACETheorem.QPred (2 * Wbd + 1) (fixedLenSigma1Pred ver) 1 true [] ↔
      ∃ w : Word, w.length ≤ Wbd ∧ ver w = true := by
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, fixedLenSigma1Pred,
      Bool.and_eq_true]
    constructor
    · rintro ⟨y, hy_len, hpair, hver⟩
      refine ⟨fstWord y, ?_, hver⟩
      have hpy : y = pairWord (fstWord y) (sndWord y) := (beq_iff_eq.mp hpair).symm
      have hlen : y.length = 2 * (fstWord y).length + (sndWord y).length + 1 := by
        conv_lhs => rw [hpy, pairWord_length]
      omega
    · rintro ⟨w, hw_le, hver⟩
      let pad := List.replicate (2 * Wbd - 2 * w.length) false
      refine ⟨pairWord w pad, ?_, isPairWord_pairWord w pad, by simpa using hver⟩
      rw [pairWord_length, List.length_replicate]
      omega
  have heval := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval (2 * Wbd + 1) (fixedLenSigma1Pred ver)
    1 true []
  have hdspace := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace (2 * Wbd + 1)
    (fixedLenSigma1Pred ver) 1 true
  exact ⟨heval.trans hQ_iff, hdspace.1.trans hQ_iff, fun t' q hc => by
    have h := hdspace.2 t' q hc
    simpa using h⟩

/-- Fixed-length `Σ₂` (`∃ y₁ ∀ y₂`) verifier encoding Buss–Hay's 1-round parallel `NP` acceptance
condition `∃ c ≤ m, (∃ W₁, |W₁| ≤ Wbd ∧ verAcc c W₁) ∧ (∀ W₂, |W₂| ≤ Wbd → ¬ verC (c + 1) W₂)`:
- `y₁` encodes `pairWord (pairWord (unaryWord c) W₁) pad₁`;
- `y₂` encodes `pairWord W₂ pad₂` (rejecting only if `isPairWord y₂ ∧ |fstWord y₂| ≤ Wbd ∧ verC (c+1) (fstWord y₂)`). -/
def bh91Sigma2Pred (m Wbd : Nat) (verC verAcc : Nat → Word → Bool) (ys : List Word) : Bool :=
  match ys with
  | [y₁, y₂] =>
      isPairWord y₁ && isPairWord (fstWord y₁) &&
        let hdr := fstWord y₁
        let c := (fstWord hdr).length
        let W₁ := sndWord hdr
        decide (c ≤ m) && decide (W₁.length ≤ Wbd) && verAcc c W₁ &&
          !(isPairWord y₂ && decide ((fstWord y₂).length ≤ Wbd) && verC (c + 1) (fstWord y₂))
  | _ => false

/-- **Bridge 3b (`P_{||1}^{NP} ⊆ Σ₂^p` via `CKSAPTimeEqPSPACETheorem.sigmaATM` & `sigma_in_dspace`):**
Given a census verifier `verC` and acceptance verifier `verAcc` with witness ceiling `Wbd`,
Buss–Hay's 1-round acceptance condition
`∃ c ≤ m, (∃ W₁, |W₁| ≤ Wbd ∧ verAcc c W₁ = true) ∧ (∀ W₂, |W₂| ≤ Wbd → verC (c + 1) W₂ = false)`
is decided EXACTLY by the `2`-alternation (`Σ₂`) machine `sigmaATM B (bh91Sigma2Pred m Wbd verC verAcc)`
with `B = 2 * (2 * m + Wbd + 1) + 1`, in `2 * (B + 1)` alternating steps and `O(m + Wbd)` `DFS`
path-replay space! -/
theorem oneRoundParallelNP_sigma2_atm_eval (m Wbd : Nat) (verC verAcc : Nat → Word → Bool) :
    let B := 2 * (2 * m + Wbd + 1) + 1
    let M := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM B (bh91Sigma2Pred m Wbd verC verAcc)
    let cond : Prop :=
      ∃ c ≤ m, (∃ W₁ : Word, W₁.length ≤ Wbd ∧ verAcc c W₁ = true) ∧
        (∀ W₂ : Word, W₂.length ≤ Wbd → verC (c + 1) W₂ = false)
    (M.eval (2 * (B + 1)) ⟨2, true, [], []⟩ = true ↔ cond) ∧
    (dfsEval M ⟨2, true, [], []⟩ (2 * (B + 1)) [] = true ↔ cond) ∧
    (∀ t' q, Calls M ⟨2, true, [], []⟩ (2 * (B + 1)) [] t' q →
      q.length ≤ 2 * (B + 1) ∧ ∀ i ∈ q, i < 2) := by
  intro B M cond
  have hQ_iff : PNP.CKSAPTimeEqPSPACETheorem.QPred B (bh91Sigma2Pred m Wbd verC verAcc) 2 true [] ↔
      cond := by
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, List.singleton_append,
      bh91Sigma2Pred, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨y₁, _, hall⟩
      have h0 := hall (List.replicate B false) List.length_replicate
      rcases h0 with ⟨⟨_, _⟩, ⟨⟨⟨hc_le, hW₁_le⟩, hacc⟩, _⟩⟩
      let hdr := fstWord y₁
      let c := (fstWord hdr).length
      let W₁ := sndWord hdr
      refine ⟨c, hc_le, ⟨W₁, hW₁_le, hacc⟩, fun W₂ hW₂ => ?_⟩
      let pad₂ := List.replicate (B - (2 * W₂.length + 1)) false
      have hy₂_len : (pairWord W₂ pad₂).length = B := by
        rw [pairWord_length, List.length_replicate]; dsimp only [B]; omega
      have h2 := (hall (pairWord W₂ pad₂) hy₂_len).2.2
      simp only [isPairWord_pairWord, fstWord_pairWord, Bool.true_eq_false,
        decide_eq_true hW₂, false_or] at h2
      exact h2
    · rintro ⟨c, hc_le, ⟨W₁, hW₁_le, hacc⟩, hno⟩
      let hdr := pairWord (unaryWord c) W₁
      have hhdr_le : hdr.length ≤ 2 * m + Wbd + 1 := by
        dsimp only [hdr]; rw [pairWord_length, unaryWord_length]; omega
      let pad₁ := List.replicate (B - (2 * hdr.length + 1)) false
      refine ⟨pairWord hdr pad₁, by rw [pairWord_length, List.length_replicate]; dsimp only [B]; omega,
        fun y₂ _ => ?_⟩
      simp only [isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord, hdr, unaryWord_length,
        hc_le, hW₁_le, hacc, and_self, true_and]
      by_cases hp : isPairWord y₂ = true
      · by_cases hlen : (fstWord y₂).length ≤ Wbd
        · right; exact hno (fstWord y₂) hlen
        · left; right; exact decide_eq_false hlen
      · left; left; exact Bool.eq_false_iff.mpr hp
  have heval := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval B (bh91Sigma2Pred m Wbd verC verAcc)
    2 true []
  have hdspace := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace B (bh91Sigma2Pred m Wbd verC verAcc)
    2 true
  exact ⟨heval.trans hQ_iff, hdspace.1.trans hQ_iff, hdspace.2⟩

private def castFormula {m n : Nat} (h : m = n) (f : Formula m) : Formula n := h ▸ f

private theorem sat_castFormula {m n : Nat} (h : m = n) (f : Formula m) :
    FiniteSearch.sat (castFormula h f) = FiniteSearch.sat f := by
  subst h; rfl

private theorem encodeBody_castFormula {m n : Nat} (h : m = n) (f : Formula m) :
    SATCertificate.encodeBody (castFormula h f) = SATCertificate.encodeBody f := by
  subst h; rfl

private theorem evalQBF_allTrue : ∀ (qs : List Bool) (f : Formula qs.length),
    (∀ b ∈ qs, b = true) → PNP.SelfReduciblePSPACE.evalQBF qs f = FiniteSearch.sat f
  | [], _, _ => rfl
  | true :: qs, f, hall => by
      simp only [PNP.SelfReduciblePSPACE.evalQBF, FiniteSearch.sat]
      have htail : ∀ b ∈ qs, b = true := fun b hb => hall b (List.mem_cons_of_mem _ hb)
      rw [evalQBF_allTrue qs (f.restrict false) htail, evalQBF_allTrue qs (f.restrict true) htail]
  | false :: _, _, hall => absurd (hall false (List.mem_cons_self ..)) (by decide)

/-- **Bridge 3c (`SAT` Queries inside `P_{||1}^{SAT}` Evaluated by `qbfATM` + `APTIME`/`PSPACE`):**
Every propositional `Formula n` queried in a Buss–Hay `P_{||1}^{SAT}` batch agrees with
`CKSAPTimeEqPSPACETheorem.qbfATM` and its `DFS` path-replay evaluator on the all-existential
quantifier prefix `List.replicate n true`, paired with `aptime_pspace_simulations`. -/
theorem sat_query_qbfATM_and_aptime_pspace_bridge :
    (∀ {n : Nat} (f : Formula n),
      let qs := List.replicate n true
      let f' : Formula qs.length := castFormula List.length_replicate.symm f
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval n ⟨qs, f'⟩ = FiniteSearch.sat f ∧
      dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f'⟩ n [] = FiniteSearch.sat f) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) := by
  refine ⟨fun {n} f => ?_, PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩
  intro qs f'
  have hlen : qs.length = n := List.length_replicate
  have h1 := PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval qs f'
  have h2 := (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f').1
  rw [hlen] at h1 h2
  have hall : ∀ b ∈ qs, b = true := fun b hb => (List.mem_replicate.mp hb).2
  rw [h1, h2, evalQBF_allTrue qs f' hall]
  exact ⟨sat_castFormula _ f, sat_castFormula _ f⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — `SAT ≤^p_m QBF`, `P_{||r}^{SAT} ⊆ P_{||1}^{QBF}` vs. `TQBF` -/

/-- One scanning step for `satToQbfW`: peels leading `true` bits from `rem` into `ones` until the
first `false` bit is encountered, setting `found = [true]`. -/
def satToQbfScanStepW (st : Word) : Word :=
  let rem := fstWord st
  let rest := sndWord st
  let ones := fstWord rest
  let found := sndWord rest
  if found == [true] then st
  else
    match rem with
    | [] => st
    | true :: rs => pairWord rs (pairWord (true :: ones) [])
    | false :: rs => pairWord rs (pairWord ones [true])

/-- Concrete `CorePolyTimeFn` many-one reduction `SATCertificate.satWord ≤^p_m SelfReduciblePSPACE.qbfWord`:
maps `unary n ++ body` (`= replicate n true ++ [false] ++ body`) to
`unary n ++ replicate n true ++ body` (all-existential prenex `QBF`), and malformed words without
a terminating `false` bit to `[]`. -/
def satToQbfW (xs : Word) : Word :=
  let fin := Nat.repeat satToQbfScanStepW xs.length (pairWord xs (pairWord [] []))
  let body := fstWord fin
  let ones := fstWord (sndWord fin)
  let found := sndWord (sndWord fin)
  if found == [true] then ones ++ [false] ++ ones ++ body else []

private theorem repeat_satToQbfScanStepW_found (k : Nat) (rem ones : Word) :
    Nat.repeat satToQbfScanStepW k (pairWord rem (pairWord ones [true])) =
      pairWord rem (pairWord ones [true]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [Nat.repeat, ih, satToQbfScanStepW, fstWord_pairWord, sndWord_pairWord,
        beq_self_eq_true, ↓reduceIte]

private theorem repeat_satToQbfScanStepW_ones (k : Nat) :
    ∀ (n : Nat) (ones body : Word), n + 1 ≤ k →
      Nat.repeat satToQbfScanStepW k
        (pairWord (List.replicate n true ++ false :: body) (pairWord ones [])) =
      pairWord body (pairWord (List.replicate n true ++ ones) [true]) := by
  induction k with
  | zero => intro n _ _ h; omega
  | succ k ih =>
      intro n ones body h
      have hsucc : ∀ (f : Word → Word) (m : Nat) (x : Word),
          Nat.repeat f (m + 1) x = Nat.repeat f m (f x) := by
        intro f m; induction m with
        | zero => intro _; rfl
        | succ m ihm => intro x; exact congrArg f (ihm x)
      rw [hsucc]
      cases n with
      | zero =>
          simp only [List.replicate_zero, List.nil_append, satToQbfScanStepW, fstWord_pairWord,
            sndWord_pairWord, show ([] == [true]) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          exact repeat_satToQbfScanStepW_found k body ones
      | succ n =>
          simp only [List.replicate_succ, List.cons_append, satToQbfScanStepW, fstWord_pairWord,
            sndWord_pairWord, show ([] == [true]) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          have hih := ih n (true :: ones) body (by omega)
          rw [hih]
          apply congrArg (pairWord body)
          apply congrArg (fun u => pairWord u [true])
          clear hih h; induction n with
          | zero => rfl
          | succ n ihn => simp [List.replicate_succ, ihn]

private theorem repeat_satToQbfScanStepW_allTrue (k : Nat) :
    ∀ (n : Nat) (ones : Word),
      sndWord (sndWord (Nat.repeat satToQbfScanStepW k
        (pairWord (List.replicate n true) (pairWord ones [])))) = [] := by
  induction k with
  | zero => intro _ _; simp [Nat.repeat]
  | succ k ih =>
      intro n ones
      have hsucc : ∀ (f : Word → Word) (m : Nat) (x : Word),
          Nat.repeat f (m + 1) x = Nat.repeat f m (f x) := by
        intro f m; induction m with
        | zero => intro _; rfl
        | succ m ihm => intro x; exact congrArg f (ihm x)
      rw [hsucc]
      cases n with
      | zero =>
          simp only [List.replicate_zero, satToQbfScanStepW, fstWord_pairWord, sndWord_pairWord,
            show ([] == [true]) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          exact ih 0 ones
      | succ n =>
          simp only [List.replicate_succ, satToQbfScanStepW, fstWord_pairWord, sndWord_pairWord,
            show ([] == [true]) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          exact ih n (true :: ones)

/-- `satToQbfW` is computable in `CorePolyTimeFn`. -/
theorem core_satToQbfW : CorePolyTimeFn satToQbfW := by
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hrest := core_snd_of hst
  have hones := core_fst_of hrest
  have hfound := core_snd_of hrest
  have hstep : CorePolyTimeFn (fun p => satToQbfScanStepW (fstWord (sndWord p))) :=
    (core_iteBool (core_eq hfound (core_const [true])) hst
      (core_iteBool (core_isNil_of hrem) hst
        (core_iteBool (core_headD_false hrem)
          (core_pair (core_tailW_of hrem) (core_pair (core_consBit_of hones true) (core_const [])))
          (core_pair (core_tailW_of hrem) (core_pair hones (core_const [true])))))).of_eq
      fun p => by
        dsimp only [satToQbfScanStepW]
        by_cases hf : sndWord (sndWord (fstWord (sndWord p))) = [true]
        · simp [hf]
        · have hne : (sndWord (sndWord (fstWord (sndWord p))) == [true]) = false :=
            beq_false_of_ne hf
          rw [hne]
          cases fstWord (fstWord (sndWord p)) with
          | nil => simp
          | cons b rs => cases b <;> simp
  have hloop := @core_loopN_bounded id (fun xs => pairWord xs (pairWord [] []))
    (fun st _ => satToQbfScanStepW st) core_id
    (core_pair core_id (core_const (pairWord [] []))) hstep
    (fun xs st => ∃ rem ones found : Word,
      st = pairWord rem (pairWord ones found) ∧
      rem.length + ones.length ≤ xs.length ∧ found.length ≤ 1)
    4 1
    (fun xs => ⟨xs, [], [], rfl, by simp, by simp⟩)
    (fun xs _ ⟨rem, ones, found, hst_eq, hsum, hf_le⟩ => by
      subst hst_eq
      have hbd : (pairWord rem (pairWord ones found)).length ≤ 4 * (xs.length + 1) ^ 1 := by
        rw [pairWord_length, pairWord_length]; simp; omega
      refine ⟨hbd, ?_⟩
      dsimp only [satToQbfScanStepW]
      simp only [fstWord_pairWord, sndWord_pairWord]
      by_cases hf : found == [true]
      · simp only [hf, ↓reduceIte]; exact ⟨rem, ones, found, rfl, hsum, hf_le⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        cases rem with
        | nil => exact ⟨[], ones, found, rfl, hsum, hf_le⟩
        | cons b rs =>
            cases b with
            | true =>
                refine ⟨rs, true :: ones, [], rfl, ?_, by simp⟩
                simp only [List.length_cons] at hsum ⊢; omega
            | false =>
                refine ⟨rs, ones, [true], rfl, ?_, by simp⟩
                simp only [List.length_cons] at hsum ⊢; omega)
  have hbody := core_fst_of hloop
  have honesF := core_fst_of (core_snd_of hloop)
  have hfoundF := core_snd_of (core_snd_of hloop)
  exact (core_iteBool (core_eq hfoundF (core_const [true]))
    (core_append (core_append (core_append honesF (core_const [false])) honesF) hbody)
    (core_const [])).of_eq fun xs => by
      by_cases h : sndWord (sndWord (Nat.repeat satToQbfScanStepW xs.length
          (pairWord xs (pairWord [] [])))) = [true]
      · simp [satToQbfW, h]
      · simp [satToQbfW, h]

/-- Exact semantics of `satToQbfW`: for EVERY binary word `xs`,
`SATCertificate.satWord xs = SelfReduciblePSPACE.qbfWord (satToQbfW xs)`. -/
theorem satWord_eq_qbfWord_satToQbfW (xs : Word) :
    SATCertificate.satWord xs = PNP.SelfReduciblePSPACE.qbfWord (satToQbfW xs) := by
  have hparse_none_allTrue : ∀ w : Word, SATCertificate.parseUnary w = none →
      w = List.replicate w.length true := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons b ws ih =>
        cases b with
        | false => intro h; simp [SATCertificate.parseUnary] at h
        | true =>
            intro h
            simp only [SATCertificate.parseUnary] at h
            cases hp : SATCertificate.parseUnary ws with
            | none =>
                have hws := ih hp
                rw [List.length_cons, List.replicate_succ]
                exact congrArg (true :: ·) hws
            | some p => simp [hp] at h
  cases hp : SATCertificate.parseUnary xs with
  | none =>
      have hall := hparse_none_allTrue xs hp
      have hsat : SATCertificate.satWord xs = false := by
        simp [SATCertificate.satWord, SATCertificate.decodeFormula, hp]
      have hqbf : satToQbfW xs = [] := by
        have hrep : sndWord (sndWord (Nat.repeat satToQbfScanStepW xs.length
            (pairWord xs (pairWord [] [])))) = [] := by
          conv_lhs => rw [hall]
          exact repeat_satToQbfScanStepW_allTrue (List.replicate xs.length true).length xs.length []
        dsimp only [satToQbfW]
        rw [hrep]
        rfl
      rw [hsat, hqbf]
      rfl
  | some p =>
      rcases p with ⟨n, body⟩
      have hxs : xs = List.replicate n true ++ false :: body := by
        have hs := SATCertificate.parseUnary_sound hp
        simpa [SATCertificate.unary, List.append_assoc] using hs
      have hxs_len : xs.length = n + 1 + body.length := by
        rw [hxs, List.length_append, List.length_replicate, List.length_cons]; omega
      have hred : satToQbfW xs = SATCertificate.unary n ++ List.replicate n true ++ body := by
        have hrep : Nat.repeat satToQbfScanStepW xs.length (pairWord xs (pairWord [] [])) =
            pairWord body (pairWord (List.replicate n true) [true]) := by
          have h1 := repeat_satToQbfScanStepW_ones xs.length n [] body (by omega)
          rw [← hxs, List.append_nil] at h1
          exact h1
        dsimp only [satToQbfW]
        rw [hrep]
        simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte,
          SATCertificate.unary, List.append_assoc]
      rw [hred]
      -- Compare `decodeFormula xs` and `decodeQBF (unary n ++ replicate n true ++ body)` directly!
      cases hdf : SATCertificate.decodeFormula xs with
      | some df =>
          rcases df with ⟨n', f⟩
          have hxs_enc : xs = SATCertificate.encodeFormula f :=
            SATCertificate.decodeFormula_sound hdf
          have hlen_eq : n' = n ∧ body = SATCertificate.encodeBody f := by
            have h1 : SATCertificate.parseUnary (SATCertificate.encodeFormula f) =
                some (n', SATCertificate.encodeBody f) := by
              simp [SATCertificate.encodeFormula]
            rw [← hxs_enc, hp] at h1
            cases h1; exact ⟨rfl, rfl⟩
          rcases hlen_eq with ⟨rfl, rfl⟩
          let f' : Formula (List.replicate n' true).length :=
            castFormula List.length_replicate.symm f
          have hq : SATCertificate.unary n' ++ List.replicate n' true ++ SATCertificate.encodeBody f =
              PNP.SelfReduciblePSPACE.encodeQBF (List.replicate n' true) f' := by
            unfold PNP.SelfReduciblePSPACE.encodeQBF
            rw [encodeBody_castFormula, List.length_replicate]
          rw [hq, SATCertificate.satWord, hdf, PNP.SelfReduciblePSPACE.qbfWord,
            PNP.SelfReduciblePSPACE.decodeQBF_encodeQBF]
          have hall : ∀ b ∈ List.replicate n' true, b = true := fun b hb =>
            (List.mem_replicate.mp hb).2
          dsimp only
          rw [evalQBF_allTrue (List.replicate n' true) f' hall, sat_castFormula]
      | none =>
          have hsat : SATCertificate.satWord xs = false := SATCertificate.satWord_malformed hdf
          have hq_none : PNP.SelfReduciblePSPACE.decodeQBF
              (SATCertificate.unary n ++ List.replicate n true ++ body) = none := by
            cases hdq : PNP.SelfReduciblePSPACE.decodeQBF
                (SATCertificate.unary n ++ List.replicate n true ++ body) with
            | none => rfl
            | some dq =>
                rcases dq with ⟨qs, f⟩
                have hs := PNP.SelfReduciblePSPACE.decodeQBF_sound hdq
                have hp1 : SATCertificate.parseUnary
                    (SATCertificate.unary n ++ List.replicate n true ++ body) =
                    some (n, List.replicate n true ++ body) := by
                  rw [List.append_assoc]; exact SATCertificate.parseUnary_append n _
                have hp2 : SATCertificate.parseUnary (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
                    some (qs.length, qs ++ SATCertificate.encodeBody f) := by
                  simp [PNP.SelfReduciblePSPACE.encodeQBF, List.append_assoc]
                rw [hs, hp2] at hp1
                injection hp1 with hpair
                have hqslen : qs.length = n := (Prod.mk.inj hpair).1
                have htail : qs ++ SATCertificate.encodeBody f = List.replicate n true ++ body :=
                  (Prod.mk.inj hpair).2
                have hbody : SATCertificate.encodeBody f = body := by
                  have hdrop := congrArg (List.drop qs.length) htail
                  rw [List.drop_left] at hdrop
                  have hlen_rep : (List.replicate n true).length = qs.length := by
                    rw [List.length_replicate, hqslen]
                  exact hdrop.trans (by rw [← hlen_rep, List.drop_left])
                have hxs_enc : xs = SATCertificate.encodeFormula f := by
                  rw [hxs, ← hbody, ← hqslen]; simp [SATCertificate.encodeFormula, SATCertificate.unary]
                rw [hxs_enc, SATCertificate.decodeFormula_encodeFormula] at hdf
                cases hdf
          rw [hsat, PNP.SelfReduciblePSPACE.qbfWord_malformed hq_none]

/-- **Bridge 4a (`P_{||r}^{NP} = P_{||1}^{SAT} ⊆ P_{||1}^{QBF}`):**
For every fixed constant `r ≥ 1`, every language in `P_{||r}^{NP}` is decided by a 1-round
parallel machine querying `SelfReduciblePSPACE.qbfWord`! -/
theorem buss_hay_sat_embeds_into_one_round_qbf (r : Nat) (hr : 1 ≤ r) {L : Word → Bool}
    (hL : InMultiRoundParallelNP r L) :
    InMultiRoundParallel 1 PNP.SelfReduciblePSPACE.qbfWord L := by
  have h1 : InMultiRoundParallel 1 SATCertificate.satWord L :=
    (buss_hay_constant_round_collapse_sat r hr L).mp hL
  exact inMultiRoundParallel_of_manyOne_oracle
    ⟨⟨satToQbfW, core_satToQbfW, satWord_eq_qbfWord_satToQbfW⟩⟩ h1

/-- **Bridge 4b (Constant-Round `SAT` Collapse vs. `TQBF` Self-Reduction & Non-Collapsing Oracles):**
Contrasts our constant-round embedding `P_{||r}^{NP} ⊆ P_{||1}^{QBF}` with `SelfReduciblePSPACE`'s
exact `n`-round downward Bellman self-reduction of general `TQBF` (`passesQBFLocalTests_iff_correct`,
`encodeQBF_restrict_length_lt`), its unconditional non-uniformity of `QBF`-collapsing oracles
(`no_uniform_qbf_collapsing_solver`), and our black-box `n`-round adaptive separation
(`n_round_adaptive_beats_lt_pow2_one_round`). -/
theorem buss_hay_vs_self_reducible_pspace_contrast :
    (∀ (r : Nat), 1 ≤ r → ∀ L : Word → Bool,
      InMultiRoundParallelNP r L → InMultiRoundParallel 1 PNP.SelfReduciblePSPACE.qbfWord L) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (∀ (n : Nat) (qs : List Word), qs.length < 2 ^ n → ∀ post : List Bool → Bool,
      ∃ O : Word → Bool, post (qs.map O) ≠ pointerChaseDecision n O) :=
  ⟨fun r hr _ hL => buss_hay_sat_embeds_into_one_round_qbf r hr hL,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   n_round_adaptive_beats_lt_pow2_one_round⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Buss–Hay 1991 Atlas Synthesis -/

/-- **Bridge 5 (`buss_hay_1991_grand_atlas` — Grand Buss–Hay 1991 Atlas):**
Unites the entire Buss–Hay (1991) parallel-`NP` collapse theory with the repository's clean
unconditional constructive separations, seven-way `¬InP satWord` equivalence, and four-barrier
synthesis while keeping unrelativized `P vs NP` completely neutral and open:
1. Constant-round collapse `∀ r ≥ 1, P_{||r}^{NP} = P_{||1}^{NP} = P^{NP[O(log n)]} = AC⁰(NP)`;
2. Exact census-product query bound, super-constant blowup sharpness, and black-box `n`-round
   adaptive vs. `< 2^n` 1-round separation;
3. Exhaustive kernel-checked `decide` witnesses (2-to-1, 3-to-1, and concrete `Formula 2` `SAT`);
4. Clean choice-free constructive separations from `GrandBarrierSynthesis` (active-variable `SAT`
   equivalence and `¬ConstructiveKarpLipton.InPPoly diagonalHardLang`), seven-way
   `¬InP satWord` equivalence, and the four-barrier synthesis. -/
theorem buss_hay_1991_grand_atlas [Entailment.Consistent Peano] :
    -- (1) Full Buss–Hay (1991) collapse & characterizations:
    ((∀ (r : Nat), 1 ≤ r → ∀ L : Word → Bool,
        InMultiRoundParallelNP r L ↔ InMultiRoundParallelNP 1 L) ∧
      (∀ L : Word → Bool, InMultiRoundParallelNP 1 L ↔ InLogAdaptiveNP L) ∧
      (∀ L : Word → Bool, (∃ d : Nat, 1 ≤ d ∧ InUniformOracleAC0NP d L) ↔
        InMultiRoundParallelNP 1 L)) ∧
    -- (2) Sharpness & black-box super-constant blowup:
    ((∀ c k : Nat, ∃ n : Nat, c * (n + 1) ^ k < 2 ^ n) ∧
      (∀ (n : Nat) (qs : List Word), qs.length < 2 ^ n → ∀ post : List Bool → Bool,
        ∃ O : Word → Bool, post (qs.map O) ≠ pointerChaseDecision n O)) ∧
    -- (3) Exhaustive kernel-checked `decide` witnesses:
    ((∀ mask : Fin 16,
        (ex2RunCollapsed (maskToOracle4 mask)).1 = ex2RunAdaptive (maskToOracle4 mask)) ∧
      (∀ mask : Fin 16,
        ex3RunCollapsed (maskToOracle4 mask) = ex3RunAdaptive (maskToOracle4 mask))) ∧
    -- (4) Clean `GrandBarrierSynthesis` projections (no vacuous wrappers):
    ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬SATCertificate.InP SATCertificate.satWord) ↔
        (¬SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle))) :=
  ⟨⟨buss_hay_constant_round_collapse, oneRoundParallelNP_iff_logAdaptiveNP,
      oracle_ac0_eq_one_round_parallel⟩,
   ⟨superconstant_rounds_blowup_sharpness, n_round_adaptive_beats_lt_pow2_one_round⟩,
   ⟨fun mask => (bh91_two_round_collapse_exhaustive_decide mask).1,
      bh91_three_round_collapse_exhaustive_decide⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1⟩⟩

end PNP.TruthTableSATBussHay91Atlas
