/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PNP.AlternationCKS81Atlas
import PNP.GrandBarrierSynthesis
import PNP.Papa85PSPACECompletenessTheorem
import PNP.SATCertificate
import PNP.SATTimeSpaceTradeoff
import PNP.SelfReduciblePSPACE

/-!
# Games Against Nature (Papadimitriou 1985): Cross-Module Atlas (`PNP.GamesAgainstNaturePapadimitriou85Atlas`)

This capstone bundles the formalization of Christos H. Papadimitriou, *Games against nature*
(*Journal of Computer and System Sciences* 31(2):288–301, October 1985,
`doi:10.1016/0022-0000(85)90045-5`), developed in `PNP.Papa85StochasticGameCore`,
`PNP.Papa85ProbabilisticSpaceSimCore`, and `PNP.Papa85PSPACECompletenessTheorem`, and connects it
to five published modules of this repository:

1. **Bridge 1 (`PNP.SelfReduciblePSPACE`):**
   - Self-delimiting raw-word binary codec `encodeSSAT` / `decodeSSAT` and raw-word decision
     language `ssatHalfWord : Word → Bool` for `SSAT_{> 1/2}`.
   - Constructive raw-word reduction `qbfWord_eq_ssatHalfWord_reduce` identifying
     `qbfWord (encodeQBF qs f)` with `ssatHalfWord (encodeSSAT out.1 out.2)`.
   - Generalizes `SelfReduciblePSPACE.qbfLocalTest` to exact rational Bellman local consistency
     `ssatLocalTest` (`passesSSATLocalTests_iff_correct`).
2. **Bridge 2 (`PNP.AlternationCKS81Atlas` & `PNP.CKSAPTimeEqPSPACETheorem`):**
   - Connects the live alternating `QBF` evaluator `qbfATM` directly to `SSAT_{> 1/2}`
     (`qbfATM_iff_ssatHalf`) and to the quadratic-depth binary alternating machine `ssatATM`
     (`qbfATM_eq_ssatATM`), plus CKS duality (`qbfATM_dual_iff_ssat_lt_half`).
3. **Bridge 3 (`PNP.SATCertificate`):**
   - Connects `∃`-only `SSAT` directly to `satWord (encodeFormula f)`
     (`satWord_encodeFormula_iff_allExist_ssat`), and connects `R`-only `SSAT` to both `satWord`
     (strictly positive probability `↔ satisfiable`) and exact `#SAT` / `MAJ-SAT` (`PP` threshold).
4. **Bridge 4 (`PNP.SATTimeSpaceTradeoff`):**
   - Embeds concrete deterministic `BinaryMachine.Program` runs (and `SpaceBounded` runs via
     `AlternationCKS81Atlas.bmDTM` and `reach_of_stepNSpace`) into `StochasticGame Config`
     (`bmStochasticGame`), proving winning probability `∈ {0, 1}` agrees identically with
     `(bmDTM p).run T c`.
   - Contrasts naive `2^{|qs|}` game-tree leaf unfolding against the `O(|qs| · (randCount qs + 2))`
     stack-bit bound of `runSSATStack` (`ssat_stack_space_bound`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
   - Grand atlas theorem `papa85_games_against_nature_atlas` uniting Games Against Nature,
     `NP ⊆ PP ⊆ PSPACE` syntactic fragments, explicit-graph MDP polynomial-time DP vs. blind
     policy gap, CKS alternation, and `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`.

**Scope caveats.**
* As in `PNP.AlternationCKS81Atlas`, the polynomial-space evaluators (`evalSSATSpace`,
  `runSSATStack`, `evalGameSpace`) and the quadratic-depth alternating simulator (`ssatATM`) are
  explicit functional evaluators and configuration-graph machines with measured stack-bit and depth
  bounds; compiling them to single-tape `BinaryMachine` transition tables is not formalized here.
* Contextual contrast with interactive proofs (`IP = PSPACE`, Shamir 1992) and `P` vs. `NP` vs.
  `PP` vs. `PSPACE` separations: unrelativized class separations remain open and are recorded only
  as unasserted propositions (`PNeqPP`, `PPNeqPSPACE`, `NPNeqPSPACE`).
-/

namespace PNP.GamesAgainstNaturePapadimitriou85Atlas

open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.SelfReduciblePSPACE
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.AlternationCKS81Atlas
open PNP.SATTimeSpaceTradeoff
open PNP.GrandBarrierSynthesis
open PNP.Papa85StochasticGameCore
open PNP.Papa85ProbabilisticSpaceSimCore
open PNP.Papa85PSPACECompletenessTheorem

/-! ## Section 1: Bridge to `PNP.SelfReduciblePSPACE` (Raw-Word `SSAT_{> 1/2}` & Bellman Local Test) -/

/-- Converts a list of `SSAT` quantifiers into raw bits (`true` = `∃`, `false` = `R`). -/
def encodeSQuants : List SQuant → List Bool
  | [] => []
  | .exist :: qs => true :: encodeSQuants qs
  | .rand :: qs => false :: encodeSQuants qs

/-- Converts raw bits back into a list of `SSAT` quantifiers (`true` = `∃`, `false` = `R`). -/
def decodeSQuants : List Bool → List SQuant
  | [] => []
  | true :: bs => .exist :: decodeSQuants bs
  | false :: bs => .rand :: decodeSQuants bs

/-- `encodeSQuants` preserves list length. -/
@[simp] theorem encodeSQuants_length (qs : List SQuant) : (encodeSQuants qs).length = qs.length := by
  induction qs with
  | nil => rfl
  | cons q tl ih => cases q <;> simp [encodeSQuants, ih]

/-- `decodeSQuants` preserves list length. -/
@[simp] theorem decodeSQuants_length (bs : List Bool) : (decodeSQuants bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b tl ih => cases b <;> simp [decodeSQuants, ih]

/-- `decodeSQuants` is a left inverse to `encodeSQuants`. -/
@[simp] theorem decodeSQuants_encodeSQuants (qs : List SQuant) :
    decodeSQuants (encodeSQuants qs) = qs := by
  induction qs with
  | nil => rfl
  | cons q tl ih => cases q <;> simp [encodeSQuants, decodeSQuants, ih]

/-- Monotone self-delimiting binary encoding of a prenex `SSAT` instance:
`unary |qs| ++ encodeSQuants qs ++ encodeBody f`. -/
def encodeSSAT (qs : List SQuant) (f : Formula qs.length) : SATCertificate.Word :=
  unary qs.length ++ encodeSQuants qs ++ encodeBody f

private def decodeSSATBody (bs body : SATCertificate.Word) :
    Option ((qs : List SQuant) × Formula qs.length) :=
  let qs := decodeSQuants bs
  (decodeBody qs.length body.length body).bind fun p =>
    if p.2.isEmpty then some ⟨qs, p.1⟩ else none

/-- Exact inverse decoder for `encodeSSAT`; rejects malformed prefixes, bodies, or trailing bits. -/
def decodeSSAT (xs : SATCertificate.Word) : Option ((qs : List SQuant) × Formula qs.length) :=
  (parseUnary xs).bind fun p =>
    if p.1 ≤ p.2.length then decodeSSATBody (p.2.take p.1) (p.2.drop p.1) else none

/-- `decodeSSAT` is a left inverse to `encodeSSAT`. -/
@[simp] theorem decodeSSAT_encodeSSAT (qs : List SQuant) (f : Formula qs.length) :
    decodeSSAT (encodeSSAT qs f) = some ⟨qs, f⟩ := by
  have h1 : parseUnary (encodeSSAT qs f) = some (qs.length, encodeSQuants qs ++ encodeBody f) := by
    simp [encodeSSAT, List.append_assoc]
  have htake : (encodeSQuants qs ++ encodeBody f).take qs.length = encodeSQuants qs :=
    List.take_left' (encodeSQuants_length qs)
  have hdrop : (encodeSQuants qs ++ encodeBody f).drop qs.length = encodeBody f :=
    List.drop_left' (encodeSQuants_length qs)
  have hlenle : qs.length ≤ (encodeSQuants qs ++ encodeBody f).length := by
    simp [encodeSQuants_length]
  have h2 : decodeBody qs.length (encodeBody f).length (encodeBody f) = some (f, []) := by
    simpa using decodeBody_encodeBody f [] (le_refl _)
  unfold decodeSSAT
  rw [h1]
  simp only [Option.bind_some, hlenle, ↓reduceIte, htake, hdrop]
  unfold decodeSSATBody
  generalize hq : decodeSQuants (encodeSQuants qs) = qs'
  have hqq : qs' = qs := by rw [← hq, decodeSQuants_encodeSQuants]
  subst hqq
  simp [h2]

/-- Total raw-word `SSAT_{> 1/2}` language: accepts canonical encodings with `ssatValue > 1/2`
and rejects malformed words. -/
def ssatHalfWord (xs : SATCertificate.Word) : Bool :=
  match decodeSSAT xs with
  | some ⟨qs, f⟩ => decide (2 * ssatScaledVal qs f > 2 ^ randCount qs)
  | none => false

/-- Raw-word `ssatHalfWord` on canonical encodings agrees with `ssatValue qs f > 1 / 2`. -/
theorem ssatHalfWord_encode_iff (qs : List SQuant) (f : Formula qs.length) :
    ssatHalfWord (encodeSSAT qs f) = true ↔ ssatValue qs f > 1 / 2 := by
  simp only [ssatHalfWord, decodeSSAT_encodeSSAT, decide_eq_true_eq, ssatValue_gt_half_iff]

/-- **Bridge 1a (Raw-word `TQBF ≤_p SSAT_{> 1/2}`):**
The published raw-word `TQBF` language `SelfReduciblePSPACE.qbfWord` agrees on every canonical
encoding with `ssatHalfWord` applied to `reduceQBFToSSAT`. -/
theorem qbfWord_eq_ssatHalfWord_reduce (qs : List Bool) (f : Formula qs.length) :
    qbfWord (encodeQBF qs f) =
      ssatHalfWord (encodeSSAT (reduceQBFToSSAT qs f).1 (reduceQBFToSSAT qs f).2) := by
  apply Bool.eq_iff_iff.mpr
  rw [qbfWord_encode_eq_evalQBF, ssatHalfWord_encode_iff]
  exact (papa85_qbf_to_ssat_threshold_half qs f).1

/-- A clocked/partial `SSAT` value candidate returning an optional exact rational value. -/
abbrev BoundedSSATCandidate := (qs : List SQuant) → Formula qs.length → Option ℚ

/-- 3-call rational Bellman local consistency test generalizing `SelfReduciblePSPACE.qbfLocalTest`:
checks terminal agreement at `[]` and exact `max` / average `(v₀ + v₁) / 2` consistency at
`.exist` and `.rand` nodes. -/
def ssatLocalTest (run : BoundedSSATCandidate) : (qs : List SQuant) → Formula qs.length → Bool
  | [], f =>
      match run [] f with
      | none => false
      | some v => decide (v = if f.eval Fin.elim0 then 1 else 0)
  | q :: qs, f =>
      match run (q :: qs) f, run qs (f.restrict false), run qs (f.restrict true) with
      | some v, some v₀, some v₁ =>
          match q with
          | .exist => decide (v = max v₀ v₁)
          | .rand => decide (v = (v₀ + v₁) / 2)
      | _, _, _ => false

/-- **Bridge 1b (Self-Reducible Bellman Characterization of `SSAT`):**
Passing `ssatLocalTest` everywhere is equivalent to computing `some (ssatValue qs f)` everywhere. -/
theorem passesSSATLocalTests_iff_correct (run : BoundedSSATCandidate) :
    (∀ qs f, ssatLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (ssatValue qs f)) := by
  refine ⟨fun h qs f => ?_, fun h qs f => ?_⟩
  · induction qs with
    | nil =>
        have h0 := h [] f
        rcases hr : run [] f with _ | v
        · simp [ssatLocalTest, hr] at h0
        · simp only [ssatLocalTest, hr, decide_eq_true_eq] at h0
          simpa [ssatValue] using congrArg some h0
    | cons q qs ih =>
        have hq := h (q :: qs) f
        dsimp only [ssatLocalTest] at hq
        rw [ih (f.restrict false), ih (f.restrict true)] at hq
        rcases hr : run (q :: qs) f with _ | v
        · rw [hr] at hq; cases hq
        · rw [hr] at hq
          cases q with
          | exist =>
              simp only [decide_eq_true_eq] at hq
              simpa [ssatValue] using congrArg some hq
          | rand =>
              simp only [decide_eq_true_eq] at hq
              simpa [ssatValue] using congrArg some hq
  · rcases qs with _ | ⟨q, qs⟩
    · simp [ssatLocalTest, h, ssatValue]
    · cases q <;> simp [ssatLocalTest, h, ssatValue]

/-! ## Section 2: Bridge to `PNP.AlternationCKS81Atlas` (`APTIME = PSPACE = GamesAgainstNature`) -/

/-- **Bridge 2a (`qbfATM` ↔ `SSAT_{> 1/2}`):**
The live alternating `TQBF` machine `qbfATM` accepts `⟨qs, f⟩` iff `reduceQBFToSSAT qs f`
achieves winning probability strictly exceeding `1 / 2`. -/
theorem qbfATM_iff_ssatHalf (qs : List Bool) (f : Formula qs.length) :
    qbfATM.eval qs.length ⟨qs, f⟩ = true ↔
      ssatValue (reduceQBFToSSAT qs f).1 (reduceQBFToSSAT qs f).2 > 1 / 2 := by
  rw [qbfATM_eval]
  exact (papa85_qbf_to_ssat_threshold_half qs f).1

/-- **Bridge 2b (`qbfATM` = `ssatATM` via reduction):**
The alternating `TQBF` machine `qbfATM` agrees pointwise with `ssatATM` on the reduced `SSAT`
instance at quadratic depth `ssatDepth out.1`. -/
theorem qbfATM_eq_ssatATM (qs : List Bool) (f : Formula qs.length) :
    let out := reduceQBFToSSAT qs f
    qbfATM.eval qs.length ⟨qs, f⟩ =
      ssatATM.eval (ssatDepth out.1) (.eval out.1 out.2 (2 ^ randCount out.1 / 2 + 1)) := by
  intro out
  apply Bool.eq_iff_iff.mpr
  rw [qbfATM_iff_ssatHalf, ssatATM_decides_gt_half]

/-- **Bridge 2c (CKS duality meets Papadimitriou's strict two-sided gap):**
The dual alternating machine `qbfATM.dual` accepts `⟨qs, f⟩` iff `reduceQBFToSSAT qs f` has
winning probability strictly below `1 / 2`. -/
theorem qbfATM_dual_iff_ssat_lt_half (qs : List Bool) (f : Formula qs.length) :
    qbfATM.dual.eval qs.length ⟨qs, f⟩ = true ↔
      ssatValue (reduceQBFToSSAT qs f).1 (reduceQBFToSSAT qs f).2 < 1 / 2 := by
  rw [qbfATM_dual_eval, Bool.not_eq_true']
  constructor
  · intro hf
    exact (reduceQBFToSSAT_of_false qs f hf).2
  · intro hlt
    by_contra hnf
    have ht : evalQBF qs f = true := Bool.eq_true_of_not_eq_false hnf
    have hgt := (reduceQBFToSSAT_of_true qs f ht).2
    linarith

/-! ## Section 3: Bridge to `PNP.SATCertificate` (`NP` & `PP` Syntactic Fragments) -/

/-- **Bridge 3a (`∃`-only `SSAT` = `SATCertificate.satWord`):**
For every formula `f`, `satWord (encodeFormula f) = true` holds iff the purely existential
`SSAT` instance `(allExist n, f)` has winning probability `> 1 / 2` (equivalently `> 0`, `= 1`). -/
theorem satWord_encodeFormula_iff_allExist_ssat (n : ℕ) (f : Formula (allExist n).length) :
    (satWord (encodeFormula f) = true ↔ ssatValue (allExist n) f > 1 / 2) ∧
    (satWord (encodeFormula f) = true ↔ ssatValue (allExist n) f > 0) ∧
    (satWord (encodeFormula f) = true ↔ ssatValue (allExist n) f = 1) := by
  rw [satWord_encodeFormula_iff]
  have h := allExist_ssat_iff_sat n f
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩

/-- **Bridge 3b (`R`-only `SSAT` = exact `#SAT` / `MAJ-SAT`, with strict positivity = `satWord`):**
For every formula `f`, `allRand n` achieves positive winning probability iff `satWord (encodeFormula f) = true`,
and achieves winning probability `> 1 / 2` iff strictly more than half of all `2^n` assignments
satisfy `f`. -/
theorem satWord_and_majsat_allRand_ssat (n : ℕ) (f : Formula (allRand n).length) :
    (satWord (encodeFormula f) = true ↔ ssatValue (allRand n) f > 0) ∧
    (ssatValue (allRand n) f > 1 / 2 ↔
      2 * (Finset.univ.filter fun a : Assignment (allRand n).length => f.eval a = true).card >
        2 ^ n) := by
  refine ⟨?_, allRand_ssat_gt_half_iff_majsat n f⟩
  rw [satWord_encodeFormula_iff, ssatValue_pos_iff, ssatScaledVal_allRand, satCount_eq_card,
    Finset.card_pos]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (Finset.mem_filter.mp ha).2⟩

/-! ## Section 4: Bridge to `PNP.SATTimeSpaceTradeoff` (`BinaryMachine` & Space vs. Tree Size) -/

/-- Embeds a deterministic `BinaryMachine.Program` into `StochasticGame BinaryMachine.Config`
by mapping halting configurations to `.win`/`.lose` and active steps to singleton `.exist` nodes. -/
def bmStochasticGame (p : BinaryMachine.Program) : StochasticGame BinaryMachine.Config where
  mode c :=
    match (bmDTM p).halt c with
    | some true => .win
    | some false => .lose
    | none => .exist
  next c :=
    match (bmDTM p).halt c with
    | some _ => []
    | none => [(bmDTM p).step c]

/-- **Bridge 4a (Deterministic `BinaryMachine` runs are `{0, 1}`-valued Games Against Nature):**
At any horizon `T`, `(bmStochasticGame p).val T c` equals `1` if `(bmDTM p).run T c = true` and
`0` otherwise, and `evalGameSpace` evaluates it with singleton branch indices `0`. -/
theorem bmStochasticGame_val_eq_run (p : BinaryMachine.Program) :
    ∀ (T : ℕ) (c : BinaryMachine.Config),
      (bmStochasticGame p).val T c = (if (bmDTM p).run T c then 1 else 0) ∧
      evalGameSpace (bmStochasticGame p) c T [] = (if (bmDTM p).run T c then 1 else 0)
  | 0, c => by
      have hv : (bmStochasticGame p).val 0 c = if (bmDTM p).run 0 c then 1 else 0 := by
        rcases hh : (bmDTM p).halt c with _ | b
        · have hm : (bmStochasticGame p).mode c = .exist := by simp [bmStochasticGame, hh]
          have hr : (bmDTM p).run 0 c = false := by simp [DTM.run, hh]
          simp [StochasticGame.val, hm, hr]
        · cases b with
          | false =>
              have hm : (bmStochasticGame p).mode c = .lose := by simp [bmStochasticGame, hh]
              have hr : (bmDTM p).run 0 c = false := by simp [DTM.run, hh]
              simp [StochasticGame.val, hm, hr]
          | true =>
              have hm : (bmStochasticGame p).mode c = .win := by simp [bmStochasticGame, hh]
              have hr : (bmDTM p).run 0 c = true := by simp [DTM.run, hh]
              simp [StochasticGame.val, hm, hr]
      exact ⟨hv, by rw [evalGameSpace_eq_val, hv]⟩
  | T + 1, c => by
      have hv : (bmStochasticGame p).val (T + 1) c = if (bmDTM p).run (T + 1) c then 1 else 0 := by
        rcases hh : (bmDTM p).halt c with _ | b
        · have hm : (bmStochasticGame p).mode c = .exist := by simp [bmStochasticGame, hh]
          have hn : (bmStochasticGame p).next c = [(bmDTM p).step c] := by
            simp [bmStochasticGame, hh]
          have hr : (bmDTM p).run (T + 1) c = (bmDTM p).run T ((bmDTM p).step c) := by
            simp [DTM.run, hh]
          simp only [StochasticGame.val, hm, hn, List.map_cons, List.map_nil, listMaxQ, hr]
          exact (bmStochasticGame_val_eq_run p T ((bmDTM p).step c)).1
        · cases b with
          | false =>
              have hm : (bmStochasticGame p).mode c = .lose := by simp [bmStochasticGame, hh]
              have hr : (bmDTM p).run (T + 1) c = false := by simp [DTM.run, hh]
              simp [StochasticGame.val, hm, hr]
          | true =>
              have hm : (bmStochasticGame p).mode c = .win := by simp [bmStochasticGame, hh]
              have hr : (bmDTM p).run (T + 1) c = true := by simp [DTM.run, hh]
              simp [StochasticGame.val, hm, hr]
      exact ⟨hv, by rw [evalGameSpace_eq_val, hv]⟩

/-- **Bridge 4b (Space-Bounded Runs & Quadratic Stack Space vs. Exponential Game Tree):**
Combines `reach_of_stepNSpace` (every `SpaceBounded S` `BinaryMachine` run stays in space `S`)
with the `O(|qs|²)` stack-bit bound of `runSSATStack` (`subtreeSteps d ≥ 2^d` operations over
only `d * (r + 2)` bits of working stack space). -/
theorem space_bounded_and_ssat_stack_tradeoff :
    (∀ (p : BinaryMachine.Program) (S t : ℕ) (c d : BinaryMachine.Config),
      stepNSpace p S t c = some d →
        (bmDTM p).toATM.Reach t c d ∧ SpaceBounded S c ∧ SpaceBounded S d) ∧
    (∀ d : ℕ, 2 ^ d ≤ subtreeSteps d) ∧
    (∀ (qs : List SQuant) (stack : List DFSFrame),
      stack.length ≤ qs.length →
      (∀ q v, .waitRight q v ∈ stack → v ≤ 2 ^ randCount qs) →
        stackBitCost stack ≤ qs.length * (qs.length + 2)) := by
  refine ⟨fun p S t c d h => ?_, ?_, fun qs stack hlen hvals => ?_⟩
  · obtain ⟨hr, h1, h2⟩ := reach_of_stepNSpace p S t h
    exact ⟨hr, (spaceBounded_iff S c).mpr h1, (spaceBounded_iff S d).mpr h2⟩
  · intro d
    induction d with
    | zero => decide
    | succ k ih =>
        simp only [subtreeSteps, pow_succ]
        omega
  · exact le_trans (ssat_stack_space_bound qs stack hlen hvals).1
      (ssat_stack_space_bound qs stack hlen hvals).2

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` & Open Separations -/

/-- Open proposition `NP ≠ PSPACE` on raw words: `qbfWord` is not polynomial-time reducible to
`satWord` (equivalently `ssatHalfWord` is not in `InNP`). Recorded as a proposition, not asserted. -/
def NPNeqPSPACE : Prop := ¬ InNP qbfWord

/-- Open proposition `P ≠ PSPACE` on raw words (`¬ InP ssatHalfWord`). Recorded as a proposition,
not asserted. -/
def PNeqPSPACEWords : Prop := ¬ InP ssatHalfWord

/-- **Grand Atlas Capstone (`papa85_games_against_nature_atlas`):**
Unifies the complete Papadimitriou (1985) *Games against nature* formalization with all five
published cross-module bridges (`SelfReduciblePSPACE`, `AlternationCKS81Atlas`, `SATCertificate`,
`SATTimeSpaceTradeoff`, and `GrandBarrierSynthesis`):
1. exact Bellman strategy optimality & uniform-to-weighted embedding;
2. exact dyadic scaling (`ssatValue_eq_scaled`);
3. Papadimitriou Theorem 1 (`QBF ≤_p SSAT_{> 1/2}` with strict gap, polynomial size, and raw-word
   `qbfWord = ssatHalfWord ∘ reduceQBFToSSAT`);
4. `SSAT_{> 1/2} ∈ PSPACE` (`runSSATStack` in `O(|qs|²)` stack bits) and `SSAT_{> 1/2} ∈ APTIME`
   (`ssatATM` in `O(|qs|²)` depth, matching `qbfATM`);
5. explicit-graph `ExplicitMDP` polynomial-time backward induction vs. blind-policy `1 > 1/2` gap;
6. syntactic collapse (`∃`-only `SSAT` = `satWord` / `NP`, `R`-only `SSAT` = `MAJ-SAT` / `PP`),
   minimax inequality & `2^k`-factor round contrast, and `∀` vs. `R` unpadded counterexample;
7. live `GrandBarrierSynthesis` constructive `[propext, Quot.sound]` lower-bound core. -/
theorem papa85_games_against_nature_atlas :
    -- (1) Bellman strategy optimality on general StochasticGames:
    (∀ (C : Type) (G : StochasticGame C) (t : ℕ) (c : C),
      (∀ σ, G.evalStrategy σ t c ≤ G.val t c) ∧
      ∃ σ, G.evalStrategy σ t c = G.val t c) ∧
    -- (2) Exact dyadic scaling:
    (∀ (qs : List SQuant) (f : Formula qs.length),
      ssatValue qs f = (ssatScaledVal qs f : ℚ) / (2 : ℚ) ^ randCount qs) ∧
    -- (3) Papadimitriou Theorem 1 (QBF ≤_p SSAT_{> 1/2}, raw-word & polynomial size):
    (∀ (qs : List Bool) (f : Formula qs.length),
      let out := reduceQBFToSSAT qs f
      qbfWord (encodeQBF qs f) = ssatHalfWord (encodeSSAT out.1 out.2) ∧
      (evalQBF qs f = true ↔ ssatValue out.1 out.2 > 1 / 2) ∧
      out.1.length ≤ 2 * qs.length + 2) ∧
    -- (4) PSPACE / APTIME upper bounds & CKS qbfATM bridge:
    (∀ (qs : List Bool) (f : Formula qs.length),
      let out := reduceQBFToSSAT qs f
      qbfATM.eval qs.length ⟨qs, f⟩ =
        ssatATM.eval (ssatDepth out.1) (.eval out.1 out.2 (2 ^ randCount out.1 / 2 + 1)) ∧
      runSSATStack out.2 (subtreeSteps out.1.length + 1) (.down [] out.1 []) =
        .done (ssatScaledVal out.1 out.2)) ∧
    -- (5) Explicit-graph MDP DP optimality vs. blind-policy gap:
    ((∀ {n m : ℕ} (hm : 0 < m) (M : ExplicitMDP n m) (t : ℕ) (s : Fin n),
        mdpPolicyVal M (mdpGreedyPolicy hm M) t s = mdpBackInd M t s) ∧
      mdpBackInd coinMatchMDP 2 ⟨0, by decide⟩ = 1 ∧
      ∀ β : ℕ → Fin 2, mdpPolicyVal coinMatchMDP (blindPolicy β) 2 ⟨0, by decide⟩ = 1 / 2) ∧
    -- (6) Syntactic fragments (SAT / MAJ-SAT) & sharpness witnesses:
    ((∀ (n : ℕ) (f : Formula (allExist n).length),
        satWord (encodeFormula f) = true ↔ ssatValue (allExist n) f > 1 / 2) ∧
     (∀ (n : ℕ) (f : Formula (allRand n).length),
        ssatValue (allRand n) f > 1 / 2 ↔
          2 * (Finset.univ.filter fun a : Assignment (allRand n).length => f.eval a = true).card >
            2 ^ n) ∧
     (∀ k : ℕ,
        ssatValue (altER k) (matchPairsFormulaER k) = (1 : ℚ) / (2 : ℚ) ^ k ∧
        ssatValue (altRE k) (matchPairsFormula k) = 1)) ∧
    -- (7) Live GrandBarrierSynthesis constructive core (P vs NP remains open):
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  refine ⟨fun _ G t c => G.val_eq_max_strategy t c,
    fun qs f => ssatValue_eq_scaled qs f,
    fun qs f => ⟨qbfWord_eq_ssatHalfWord_reduce qs f,
      (papa85_qbf_to_ssat_threshold_half qs f).1,
      (papa85_qbf_to_ssat_threshold_half qs f).2.2.1⟩,
    fun qs f => ⟨qbfATM_eq_ssatATM qs f, runSSATStack_sound _ _⟩,
    ⟨fun hm M t s => mdpPolicyVal_greedy hm M t s, blind_vs_full_info_mdp_gap⟩,
    ⟨fun n f => (satWord_encodeFormula_iff_allExist_ssat n f).1,
     fun n f => allRand_ssat_gt_half_iff_majsat n f,
     fun k => ⟨(ssatValue_altER_matchPairs k).2, (ssatValue_altRE_matchPairs k).2⟩⟩,
    unconditional_constructive_separations_choice_free.2.1⟩

end PNP.GamesAgainstNaturePapadimitriou85Atlas
