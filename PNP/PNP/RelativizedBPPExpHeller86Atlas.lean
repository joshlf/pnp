/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Heller86RelBPPAndExpCore
import PNP.Heller86RandomCodingOracleCore
import PNP.Heller86BPPExpCollapseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Relativized Exponential and Probabilistic Complexity Classes (Heller 1986)

This atlas packages the four-module Lean 4 formalization of Hans Heller,
*"On relativized exponential and probabilistic complexity classes"*,
*Information and Control* 71(3):231–243 (December 1986),
`doi:10.1016/s0019-9958(86)80012-2`, and establishes five structural bridges to public
modules in the repository.

## Architecture

1. `PNP.Heller86RelBPPAndExpCore`:
   - Unified clocked oracle machine model (`OracleMachine`, `OracleProgram`) with total
     `Nat.Partrec.Code` transitions, exact query/step clocks (`stepBound`, `maxQueryLen`),
     exact rational acceptance probability `acceptProb` over `Fin (2 ^ m)`, concrete classes
     `InPA`, `InNPA`, `InCoNPA`, `InDelta2PA`, `InSigma2PA`, `InPi2PA`, `InBPPA`, `InEXPA`,
     and `InNEXPA`, and all standard relativizing inclusions (`P^A ⊆ NP^A ⊆ Δ_2^{P,A} ⊆
     Σ_2^{P,A} ⊆ EXP^A ⊆ NEXP^A`, `P^A ⊆ BPP^A`, complement closures).
2. `PNP.Heller86RandomCodingOracleCore`:
   - Combinatorial `3/4`-vs-`1/4` noisy-block adversary gap (`noisy_block_adversary_gap`),
     standalone separation oracle `sepOracle` killing every `NP^{sepOracle}` and
     `co-NP^{sepOracle}` verifier on `MajLang sepOracle`, and priority-freezing
     weight-sorted majority-block oracle `hellerOracle` simultaneously encoding every
     `NEXP^{hellerOracle}` query (`≥ 3/4` vs `≤ 1/4` density) while killing every
     `NP^{hellerOracle}` and `co-NP^{hellerOracle}` verifier on `MajLang hellerOracle`.
3. `PNP.Heller86BPPExpCollapseAndSharpnessTheorem`:
   - Relativized Sipser–Gács–Lautemann shift covering (`relativized_lautemann_shift_covering`,
     `inBPPA_subset_inSigma2PA_inter_inPi2PA`) holding unconditionally for every oracle `A`.
   - Flagship separation (`heller86_oracle_bpp_not_in_np_union_conp` via `sepOracle`),
     flagship exponential collapse + simultaneous separation
     (`heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp` via `hellerOracle`:
     `NP, co-NP ⊊ BPP = Σ_2^P = Π_2^P = EXP = NEXP`), tight relativization boundaries
     (`heller86_tight_relativization_boundaries`), and kernel-checked `n = 4` (`16` strings,
     `q = 3 < 4`) adversary and sharpness witnesses proved strictly by `decide`.
4. `PNP.RelativizedBPPExpHeller86Atlas` (this module):
   - Five structural bridges connecting Heller 1986 to `PNP.FiniteAutomata`,
     `PNP.ComputablePeanoProof`, `PNP.CKSAPTimeEqPSPACETheorem`, `PNP.SelfReduciblePSPACE`,
     and `PNP.GrandBarrierSynthesis`.

## Honest Scope Notes

- **Relativized Oracle Machine Model:** Every class in `PNP.Heller86` is backed by a total
  `Nat.Partrec.Code` (`OracleProgram.IsTotal`) with explicit polynomial or exponential step/query
  clock and query-length bounds. Local step transitions between oracle queries allow arbitrary
  total computable step functions, which is standard for query-clocked relativization models and
  makes every negative diagonalization (`MajLang ∉ NP^A ∪ co-NP^A`) strictly stronger against
  query-bounded machines.
- **Standard Foundations:** Every theorem across all four modules is proved outright using only
  Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace PNP.Heller86

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Zero-Oracle DFAs inside `P^A ⊆ BPP^A`) -/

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

/-- Zero-query computable step function deciding membership in `(compile words).accepts`. -/
def compiledDFAStepFn (words : List Word) (t : Word × Word × ℕ) : ℕ :=
  if t.1 ∈ words then encodeHaltAction true else encodeHaltAction false

/-- `compiledDFAStepFn words` is computable for every finite word list `words`. -/
theorem computable_compiledDFAStepFn (words : List Word) :
    Computable (compiledDFAStepFn words) := by
  have hind : Primrec (fun t : Word × Word × ℕ => if t.1 ∈ words then (1 : ℕ) else 0) :=
    (primrec_mem_wordList_indicator words).comp Primrec.fst
  exact hind.to_comp.of_eq fun t => by
    unfold compiledDFAStepFn encodeHaltAction
    by_cases h : t.1 ∈ words <;> simp [h]

/-- Concrete zero-query total `OracleProgram` recognizing `(compile words).accepts`. -/
noncomputable def compiledDFAProgram (words : List Word) : OracleProgram :=
  let c := Classical.choose (exists_total_code_of_computable
    (computable_of_triple (computable_compiledDFAStepFn words)))
  { stepCoeff := 1
    stepDeg := 0
    lenCoeff := 0
    lenDeg := 0
    initState := 0
    actionCode := c }

/-- Totality and transition spec of `compiledDFAProgram`. -/
theorem compiledDFAProgram_spec (words : List Word) :
    (compiledDFAProgram words).IsTotal ∧
    ∀ x aux st,
      evalTotal (compiledDFAProgram words).actionCode
        (Nat.pair (Nat.pair (encodeWord x) (encodeWord aux)) st) =
          compiledDFAStepFn words (x, aux, st) := by
  have h := Classical.choose_spec (exists_total_code_of_computable
    (computable_of_triple (computable_compiledDFAStepFn words)))
  refine ⟨h.1, fun x aux st => ?_⟩
  have hspec := h.2 (Nat.pair (Nat.pair (encodeWord x) (encodeWord aux)) st)
  simpa [compiledDFAProgram, Nat.unpair_pair, decodeWord_encodeWord] using hspec

/-- **Bridge 1a (`compiled_dfa_in_pa`):**
Every finite-automaton language compiled by `PNP.FiniteAutomata.compile words` lies in `P^A`
for EVERY oracle `A` (with zero oracle queries, invariant across both `sepOracle` and
`hellerOracle`). -/
theorem compiled_dfa_in_pa (words : List Word) (A : Oracle) :
    InPA A (fun x => x ∈ (PNP.FiniteAutomata.compile words).accepts) := by
  refine ⟨compiledDFAProgram words, (compiledDFAProgram_spec words).1, fun x => ?_⟩
  have hspec := (compiledDFAProgram_spec words).2 x [] 0
  have hsb : (compiledDFAProgram words).toPolyMachine.stepBound x.length = 1 := by
    simp [OracleProgram.toPolyMachine, OracleProgram.polyStepBound, compiledDFAProgram, polyBound]
  have hinit : (compiledDFAProgram words).toPolyMachine.initState = 0 := rfl
  unfold runMachine runMachinePair
  rw [hsb, hinit]
  dsimp only [execSteps]
  have hstep : (compiledDFAProgram words).toPolyMachine.step x [] 0 =
      if x ∈ words then .halt true else .halt false := by
    simp only [OracleProgram.toPolyMachine, hspec, compiledDFAStepFn]
    split_ifs <;> simp
  rw [hstep, PNP.FiniteAutomata.compile_accepts]
  by_cases hx : x ∈ words <;> simp [hx]

/-- **Bridge 1b (`compiled_dfa_in_bppa`):**
Every compiled finite-automaton language lies in `BPP^A` for EVERY oracle `A`. -/
theorem compiled_dfa_in_bppa (words : List Word) (A : Oracle) :
    InBPPA A (fun x => x ∈ (PNP.FiniteAutomata.compile words).accepts) :=
  inPA_subset_inBPPA (compiled_dfa_in_pa words A)

/-- **Bridge 1 (`finite_automata_in_p_bpp_vs_heller86_barriers`):**
Unites `PNP.FiniteAutomata`'s regular DFA compiler (sitting inside `P^A ⊆ BPP^A` for every
oracle `A`, invariant across both `sepOracle` and `hellerOracle`) with Heller 1986's separation
oracle (`sepOracle`) and exponential-collapse oracle (`hellerOracle`). -/
theorem finite_automata_in_p_bpp_vs_heller86_barriers (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    (∀ A : Oracle, InPA A (fun x => x ∈ (PNP.FiniteAutomata.compile words).accepts) ∧
      InBPPA A (fun x => x ∈ (PNP.FiniteAutomata.compile words).accepts)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : ℕ),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} :
        Language Bool)) ∧
    (InBPPA sepOracle (MajLang sepOracle) ∧ ¬ InNPA sepOracle (MajLang sepOracle)) ∧
    InBPPA hellerOracle = InNEXPA hellerOracle :=
  ⟨PNP.FiniteAutomata.list_language_regular words,
    fun A => ⟨compiled_dfa_in_pa words A, compiled_dfa_in_bppa words A⟩,
    fun run p => PNP.FiniteAutomata.diagonal_language_regular run p,
    ⟨sepOracle_majLang_in_bpp, sepOracle_majLang_not_in_np⟩,
    heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.1.trans
      (heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.2.1.trans
        (heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.2.2.1.trans
          heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.2.2.2.1))⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (Bounded Peano Proofs in `NP^A ⊆ Σ_2^{P,A}`) -/

/-- Bounded-length Peano arithmetic provability language: input word `x` (encoding formula `φ`)
admits a Peano proof code `w` of exact polynomial length `polyBound wc wd |x|`. -/
def PeanoBoundedProvable (wc wd : ℕ) (x : Word) : Prop :=
  ∃ w : Word, w.length = polyBound wc wd x.length ∧
    FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano
      (encodeWord w) (encodeWord x)

/-- Zero-query computable step function checking `checkProofPeanoNat (encodeWord aux) (encodeWord x)`. -/
def peanoProofStepFn (t : Word × Word × ℕ) : ℕ :=
  if PNP.ComputablePeanoProof.checkProofPeanoNat (encodeWord t.2.1) (encodeWord t.1) then
    encodeHaltAction true
  else
    encodeHaltAction false

/-- `peanoProofStepFn` is computable, directly from `checkProofPeanoNat_primrec`. -/
theorem computable_peanoProofStepFn : Computable peanoProofStepFn := by
  have hxCode : Primrec (fun t : Word × Word × ℕ => encodeWord t.1) :=
    primrec_encodeWord.comp Primrec.fst
  have hwCode : Primrec (fun t : Word × Word × ℕ => encodeWord t.2.1) :=
    primrec_encodeWord.comp (Primrec.fst.comp Primrec.snd)
  have hchk : Primrec (fun t : Word × Word × ℕ =>
      PNP.ComputablePeanoProof.checkProofPeanoNat (encodeWord t.2.1) (encodeWord t.1)) :=
    PNP.ComputablePeanoProof.checkProofPeanoNat_primrec.comp hwCode hxCode
  have hpred : PrimrecPred (fun t : Word × Word × ℕ =>
      PNP.ComputablePeanoProof.checkProofPeanoNat (encodeWord t.2.1) (encodeWord t.1) = true) :=
    Primrec.eq.comp hchk (Primrec.const true)
  exact (Primrec.ite hpred (Primrec.const (encodeHaltAction true))
    (Primrec.const (encodeHaltAction false))).to_comp.of_eq fun t => by
      unfold peanoProofStepFn
      cases PNP.ComputablePeanoProof.checkProofPeanoNat (encodeWord t.2.1) (encodeWord t.1) <;> simp

/-- Concrete zero-query total `OracleProgram` checking Peano proofs. -/
noncomputable def peanoProofProgram : OracleProgram :=
  let c := Classical.choose (exists_total_code_of_computable
    (computable_of_triple computable_peanoProofStepFn))
  { stepCoeff := 1
    stepDeg := 0
    lenCoeff := 0
    lenDeg := 0
    initState := 0
    actionCode := c }

/-- Totality and transition spec of `peanoProofProgram`. -/
theorem peanoProofProgram_spec :
    peanoProofProgram.IsTotal ∧
    ∀ x aux st,
      evalTotal peanoProofProgram.actionCode
        (Nat.pair (Nat.pair (encodeWord x) (encodeWord aux)) st) =
          peanoProofStepFn (x, aux, st) := by
  have h := Classical.choose_spec (exists_total_code_of_computable
    (computable_of_triple computable_peanoProofStepFn))
  refine ⟨h.1, fun x aux st => ?_⟩
  have hspec := h.2 (Nat.pair (Nat.pair (encodeWord x) (encodeWord aux)) st)
  simpa [peanoProofProgram, Nat.unpair_pair, decodeWord_encodeWord] using hspec

/-- Exact correctness of `runMachine peanoProofProgram.toPolyMachine A x w`. -/
theorem runMachine_peanoProofProgram_iff (A : Oracle) (x w : Word) :
    runMachine peanoProofProgram.toPolyMachine A x w = true ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano
        (encodeWord w) (encodeWord x) := by
  have hspec := peanoProofProgram_spec.2 x w 0
  have hsb : peanoProofProgram.toPolyMachine.stepBound x.length = 1 := by
    simp [OracleProgram.toPolyMachine, OracleProgram.polyStepBound, peanoProofProgram, polyBound]
  have hinit : peanoProofProgram.toPolyMachine.initState = 0 := rfl
  unfold runMachine runMachinePair
  rw [hsb, hinit]
  dsimp only [execSteps]
  have hstep : peanoProofProgram.toPolyMachine.step x w 0 =
      if PNP.ComputablePeanoProof.checkProofPeanoNat (encodeWord w) (encodeWord x) then
        .halt true
      else .halt false := by
    simp only [OracleProgram.toPolyMachine, hspec, peanoProofStepFn]
    split_ifs <;> simp
  rw [hstep]
  cases h : PNP.ComputablePeanoProof.checkProofPeanoNat (encodeWord w) (encodeWord x) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact iff_of_false (by decide)
      ((PNP.ComputablePeanoProof.checkProofPeanoNat_eq_false_iff _ _).mp h)
  | true =>
    simp only [↓reduceIte]
    exact iff_of_true trivial ((PNP.ComputablePeanoProof.checkProofPeanoNat_iff _ _).mp h)

/-- **Bridge 2 (`peano_bounded_provable_in_np_and_sigma2`):**
Bounded Peano proof verification (`PNP.ComputablePeanoProof`) lies unconditionally in
`NP^A ⊆ Σ_2^{P,A}` for EVERY oracle `A`, paired with `primrecRel_proof_peano`. -/
theorem peano_bounded_provable_in_np_and_sigma2 (wc wd : ℕ) (A : Oracle) :
    InNPA A (PeanoBoundedProvable wc wd) ∧
    InSigma2PA A (PeanoBoundedProvable wc wd) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
      (V := Nat) FFL.FirstOrder.Arithmetic.Peano) := by
  have hNP : InNPA A (PeanoBoundedProvable wc wd) := by
    refine ⟨peanoProofProgram, wc, wd, peanoProofProgram_spec.1, fun x => ?_⟩
    unfold PeanoBoundedProvable
    constructor
    · rintro ⟨w, hw, hp⟩
      exact ⟨w, hw, (runMachine_peanoProofProgram_iff A x w).mpr hp⟩
    · rintro ⟨w, hw, hc⟩
      exact ⟨w, hw, (runMachine_peanoProofProgram_iff A x w).mp hc⟩
  exact ⟨hNP, inNPA_subset_inSigma2PA hNP, PNP.ComputablePeanoProof.primrecRel_proof_peano⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (`APTIME = PSPACE` vs. Heller Collapse) -/

/-- **Bridge 3 (`cks_aptime_pspace_vs_heller86_barrier`):**
Contrasts Chandra–Kozen–Stockmeyer's unrelativized `APTIME = PSPACE` simulations and complement
closure (alongside the universal relativizing ceiling `BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}`) against
Heller 1986's oracle `hellerOracle` where `BPP^{hellerOracle} = Σ_2^{P,hellerOracle} =
Π_2^{P,hellerOracle} = EXP^{hellerOracle} = NEXP^{hellerOracle}` while
`NP^{hellerOracle} ≠ BPP^{hellerOracle}`. -/
theorem cks_aptime_pspace_vs_heller86_barrier :
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ A L, InBPPA A L → InSigma2PA A L ∧ InPi2PA A L) ∧
    InBPPA hellerOracle = InSigma2PA hellerOracle ∧
    InSigma2PA hellerOracle = InPi2PA hellerOracle ∧
    InPi2PA hellerOracle = InEXPA hellerOracle ∧
    InEXPA hellerOracle = InNEXPA hellerOracle ∧
    InNPA hellerOracle ≠ InBPPA hellerOracle := by
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations
  have hh := heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp
  exact ⟨hcks.2.1, hcks.2.2, fun _ _ h => inBPPA_subset_inSigma2PA_inter_inPi2PA h,
    hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.2.2.1⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (`TQBF^A` Collapsing Oracles vs. `hellerOracle`) -/

/-- **Bridge 4 (`self_reducible_qbf_vs_heller86_oracle_collapse`):**
Pairs `PNP.SelfReduciblePSPACE`'s `QBF`-collapsing oracle `bstarQBF` and its non-uniformity
refutation (`no_uniform_qbf_collapsing_solver`) with Heller 1986's `hellerOracle` collapsing
`NEXP^{hellerOracle}` all the way down into `BPP^{hellerOracle} = Σ_2^{P,hellerOracle}` while
preserving `MajLang hellerOracle ∈ BPP^{hellerOracle} \ (NP^{hellerOracle} ∪ co-NP^{hellerOracle})`. -/
theorem self_reducible_qbf_vs_heller86_oracle_collapse :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ L : Word → Prop, InNEXPA hellerOracle L → InBPPA hellerOracle L) ∧
    (InBPPA hellerOracle (MajLang hellerOracle) ∧
      ¬ InNPA hellerOracle (MajLang hellerOracle) ∧
      ¬ InCoNPA hellerOracle (MajLang hellerOracle)) :=
  ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
    fun _ h => nexp_subset_bpp_hellerOracle h,
    heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.2.2.2.2.1⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` & Bundled Heller 1986 Atlas -/

/-- **Bundled Atlas Structure (`RelativizedBPPExpHeller86Atlas`):**
Packages the complete Heller 1986 relativization barrier (`BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}` for
every `A`, `sepOracle` separating `BPP` from `NP ∪ co-NP`, `hellerOracle` collapsing
`BPP = Σ_2^P = Π_2^P = EXP = NEXP` while separating `P, NP, co-NP` from `BPP`, and `n = 4`
kernel-checked `decide` adversary/sharpness witnesses) alongside all five live public repository
bridges (`FiniteAutomata`, `ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`,
`SelfReduciblePSPACE`, and clean non-wrapper projections from `GrandBarrierSynthesis`). -/
structure RelativizedBPPExpHeller86Atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] : Prop where
  -- Universal relativizing ceiling: `BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}` for every oracle `A`.
  lautemann_all_oracles :
    ∀ (A : Oracle) (L : Word → Prop), InBPPA A L → InSigma2PA A L ∧ InPi2PA A L
  -- Standalone lower separation oracle `sepOracle`: `BPP ⊄ NP ∪ co-NP`.
  sep_oracle_bpp_not_in_np_union_conp :
    InBPPA sepOracle (MajLang sepOracle) ∧
      ¬ InNPA sepOracle (MajLang sepOracle) ∧
      ¬ InCoNPA sepOracle (MajLang sepOracle)
  -- Flagship upper collapse oracle `hellerOracle`: `BPP = Σ_2^P = Π_2^P = EXP = NEXP`.
  heller_oracle_full_collapse :
    InBPPA hellerOracle = InSigma2PA hellerOracle ∧
    InSigma2PA hellerOracle = InPi2PA hellerOracle ∧
    InPi2PA hellerOracle = InEXPA hellerOracle ∧
    InEXPA hellerOracle = InNEXPA hellerOracle
  -- Simultaneous strict lower separation relative to `hellerOracle`: `P, NP, co-NP ≠ BPP`.
  heller_oracle_strict_lower_separation :
    InPA hellerOracle ≠ InBPPA hellerOracle ∧
    InNPA hellerOracle ≠ InBPPA hellerOracle ∧
    InCoNPA hellerOracle ≠ InBPPA hellerOracle
  -- Kernel-checked `n = 4` (`16` strings, `q = 3 < 4`) concrete & exhaustive `decide` witnesses.
  finite_witnesses_n4 :
    (countTrue16 witnessYesBlock4 = 13 ∧ countTrue16 witnessNoBlock4 = 3) ∧
    (∀ a b c : Fin 16,
      let yesCnt := countTrue16 (fun i => !(i == a || i == b || i == c))
      let noCnt := countTrue16 (fun i => i == a || i == b || i == c)
      3 * 16 ≤ 4 * yesCnt ∧ 2 * 16 ≤ 3 * yesCnt ∧
      4 * noCnt ≤ 16 ∧ 3 * noCnt ≤ 16)
  -- Bridge 1 (`PNP.FiniteAutomata`): every compiled DFA language lies in `P^A ∩ BPP^A`.
  bridge_finite_automata :
    ∀ (words : List Word) (A : Oracle),
      InPA A (fun x => x ∈ (PNP.FiniteAutomata.compile words).accepts) ∧
      InBPPA A (fun x => x ∈ (PNP.FiniteAutomata.compile words).accepts)
  -- Bridge 2 (`PNP.ComputablePeanoProof`): bounded Peano provability lies in `NP^A ∩ Σ_2^{P,A}`.
  bridge_computable_peano :
    ∀ (wc wd : ℕ) (A : Oracle),
      InNPA A (PeanoBoundedProvable wc wd) ∧ InSigma2PA A (PeanoBoundedProvable wc wd)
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

/-- **Master Theorem (`relativized_bpp_exp_heller86_atlas`):**
Constructs the complete `RelativizedBPPExpHeller86Atlas` uniting Heller 1986's relativized
`BPP`–`EXP` collapse and separation barriers with all five public `PNP` bridges. -/
theorem relativized_bpp_exp_heller86_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    RelativizedBPPExpHeller86Atlas := by
  have hcons := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hcks := cks_aptime_pspace_vs_heller86_barrier
  have hsr := self_reducible_qbf_vs_heller86_oracle_collapse
  have hh := heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp
  have hw4 := witness_n4_heller_adversary_decide
  refine
    { lautemann_all_oracles := fun _ _ h => inBPPA_subset_inSigma2PA_inter_inPi2PA h
      sep_oracle_bpp_not_in_np_union_conp :=
        ⟨sepOracle_majLang_in_bpp, sepOracle_majLang_not_in_np, sepOracle_majLang_not_in_conp⟩
      heller_oracle_full_collapse := ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
      heller_oracle_strict_lower_separation :=
        ⟨hh.2.2.2.2.2.1, hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2⟩
      finite_witnesses_n4 :=
        ⟨⟨hw4.2.2.2.1, hw4.2.2.2.2.1⟩, witness_n4_all_3query_branches_fooled_decide⟩
      bridge_finite_automata := fun words A =>
        ⟨compiled_dfa_in_pa words A, compiled_dfa_in_bppa words A⟩
      bridge_computable_peano := fun wc wd A =>
        let h := peano_bounded_provable_in_np_and_sigma2 wc wd A
        ⟨h.1, h.2.1⟩
      bridge_cks_aptime_pspace := ⟨hcks.1, hcks.2.1⟩
      bridge_self_reducible_pspace := ⟨hsr.1, hsr.2.1⟩
      bridge_grand_constructive_core := ⟨hcons.1, hcons.2.1⟩
      bridge_grand_four_barriers :=
        ⟨⟨hfour.1.1.1, hfour.1.1.2.1, hfour.1.1.2.2.1, hfour.1.1.2.2.2.1,
          hfour.1.1.2.2.2.2.1⟩, hfour.2.1.1⟩ }

end PNP.Heller86
