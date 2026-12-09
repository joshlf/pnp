/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFNWPublishableProofsCollapse
import PNP.ClockedAlternationCore
import PNP.HeytingFPBinaryBridge
import PNP.OracleTapeMachine

/-!
# Clocked BFNW Publishable Proofs, Instance Checkers, and Dichotomy Repair

This module repairs the unclocked complexity-class collapse in
`PNP.BFNWPublishableProofsCollapse` additively without modifying any upstream file,
grounding Babai, Fortnow, Nisan, and Wigderson (*Computational Complexity* 3(4):307–318,
1993, `doi:10.1007/BF01275486`) on concrete polynomial-time clocked `BinaryMachine` and
two-tape `OracleTapeMachine` verifiers:

1. **Section 1 — Formal Refutations of Unclocked BFNW Predicates:**
   - Proves `bfnw_inCircuitMA_universal : ∀ L, InCircuitMA L` and
     `bfnw_not_ma_hypothesis_false`, certifying that the unclocked premise of
     `not_ma_implies_io_subexp` is provably false.
   - Proves `bfnw_instanceChecker_poly_universal`, `bfnw_lengthRegularReduction_universal`,
     and `bfnw_hasExpCompleteChecker_of_nonconst`, certifying that unclocked
     `InstanceChecker`, `LengthRegularReduction`, and `HasExpCompleteChecker` also
     collapse unconditionally.
2. **Section 2 — Clocked `BinaryMachine` & Two-Tape `OracleTapeMachine` Primitives:**
   - Defines `writeFalseProgram` inline alongside `BinaryMachine.writeTrueProgram`,
     dedicated 9-column two-tape `OracleTapeMachine.Program` witnesses
     (`otmWriteTrueProgram`, `otmWriteFalseProgram`), and the general 3-to-9-column
     embedding `liftBMToOTM`.
   - Proves the exact `InBM_P ↔ BMPolyTimeFn (fun x => [L x])` bridge and automatic
     charged locality for `OracleTapeMachine.run` from `OracleTapeMachine.machine_resources`.
3. **Section 3 — Canonical `B2Circuit` List Encoding & `CorePolyTimeFn` Simulation:**
   - Defines self-delimiting unary-framed `encodeB2Circuit` and `encodeB2CircuitList`,
     proves polynomial bit-length bounds on well-formed publishable proofs, and constructs
     a pure functional `CorePolyTimeFn` evaluator for patched circuit oracles and fixed
     two-tape `OracleTapeMachine.Program`s (`core_otmSimPatchedCircuitOracle`).
4. **Section 4 — Clocked Carriers, Constructive Inhabitedness, & Unconditional Anti-Collapse:**
   - Defines `ClockedCircuitMA`, `ClockedInCircuitMA`, `ClockedInstanceChecker`,
     `ClockedLengthRegularReduction`, and `ClockedHasExpCompleteChecker`.
   - Proves constructive inhabitedness (`inBM_P_subset_clockedInCircuitMA`,
     `constTrue_clockedInCircuitMA`, `constFalse_clockedInCircuitMA`,
     `inBM_P_subset_clockedInstanceChecker`, `constTrue_clockedInstanceChecker`,
     `constFalse_clockedInstanceChecker`, `clockedLengthRegularReduction_refl`).
   - Proves uniqueness of accepted languages and explicit Cantor diagonalization
     anti-collapse witnesses (`bfnw_clockedCircuitMA_anticollapse`,
     `bfnw_clockedInstanceChecker_anticollapse`,
     `bfnw_clockedLengthRegularReduction_anticollapse`,
     `bfnw_clocked_not_ma_premise_inhabited`).
5. **Section 5 — Re-Anchored Clocked Publishable Proofs & BFNW Dichotomy:**
   - Proves `clocked_instanceChecker_and_polySize_implies_ma`,
     `ClockedCircuitMA.ofClockedReduction`,
     `clocked_complete_in_ppoly_implies_class_in_ma`,
     `clocked_exp_in_ppoly_implies_exp_in_ma`, `clocked_bfnw_main_dichotomy`,
     `clocked_bfnw_main_dichotomy_all_roots`, and the genuinely non-vacuous contrapositive
     `clocked_not_ma_implies_io_subexp`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ClockedBFNWPublishableProofsRepairCore

open PNP.BFNWPublishableProofsCollapse
open PNP.BFNWSubexpDerandomizationCore
open PNP.ClockedAlternationCore
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
open PNP.NearMaxCircuitAndLinearBounds
  (B2Op B2Gate B2Out B2Circuit evalB2Gates padInput HasB2Size ComputesB2Slice)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff)

/-- Binary word alias (`List Bool`). -/
abbrev Word := PNP.OracleCircuit.Word

@[simp] private theorem bmTuple2_eq_pairWord (x u : Word) : bmTuple2 x u = pairWord x u := rfl

@[simp] private theorem bmTuple3_eq_pairWord (x u v : Word) :
    bmTuple3 x u v = pairWord x (pairWord u v) := rfl

/-! ## Section 1: Formal Refutations of Unclocked BFNW Predicates -/

section UnclockedRefutations

/-- Every Boolean language `L : Word → Bool` unconditionally satisfies the unclocked
`BFNWPublishableProofsCollapse.InCircuitMA` predicate with `0` coins and `0` proof size. -/
theorem bfnw_inCircuitMA_universal (L : Word → Bool) : InCircuitMA L := by
  refine ⟨{
    coins := fun _ => 0
    proofSize := fun _ => 0
    verify := fun x _ _ => L x
    complete := fun x hx => ⟨[], Nat.le_refl 0, by
      have hc : coinCount 0 (fun _ => L x) = 1 := by
        simpa [hx] using coinCount_of_forall 0 (P := fun _ => true) (fun _ => rfl)
      simp only [hc]; decide⟩
    sound := fun x hx _ => by
      have hc : coinCount 0 (fun _ => L x) = 0 := by
        simp [coinCount, hx, wordsOfLen]
      simp only [hc]; decide },
    ⟨⟨0, 0, fun _ => Nat.le_refl 0⟩, ⟨0, 0, fun _ => Nat.le_refl 0⟩⟩⟩

/-- The contrapositive hypothesis `¬ ∀ K, EXP K → InCircuitMA K` of
`BFNWPublishableProofsCollapse.not_ma_implies_io_subexp` is provably false for every class
`EXP`. -/
theorem bfnw_not_ma_hypothesis_false (EXP : (Word → Bool) → Prop) :
    ¬ (¬ ∀ K : Word → Bool, EXP K → InCircuitMA K) :=
  fun h => h fun K _ => bfnw_inCircuitMA_universal K

/-- Every Boolean language `L` unconditionally possesses a polynomially bounded unclocked
`BFNWPublishableProofsCollapse.InstanceChecker` via `InstanceChecker.ofDecider`. -/
theorem bfnw_instanceChecker_poly_universal (L : Word → Bool) :
    ∃ IC : InstanceChecker L, IC.IsPolyBounded :=
  ⟨InstanceChecker.ofDecider L,
    ⟨⟨0, 0, fun _ => Nat.le_refl 0⟩, ⟨0, 0, fun _ => Nat.le_refl 0⟩⟩⟩

/-- For any target `L` taking both truth values at some common word length, every language `K`
possesses a constant-length unclocked `LengthRegularReduction K L`. -/
theorem bfnw_lengthRegularReduction_universal (K L : Word → Bool) (w₁ w₀ : Word)
    (hlen : w₁.length = w₀.length) (h₁ : L w₁ = true) (h₀ : L w₀ = false) :
    ∃ R : LengthRegularReduction K L, PolyBounded R.lenMap := by
  refine ⟨{
    red := fun x => if K x then w₁ else w₀
    lenMap := fun _ => w₀.length
    len_eq := fun x => by cases K x <;> simp [hlen]
    correct := fun x => by cases hx : K x <;> simp [h₁, h₀] },
    ⟨w₀.length, 0, fun _ => by simp⟩⟩

/-- Every class `EXP` containing at least one language `L` that is non-constant on some word
length unconditionally inhabits the unclocked `HasExpCompleteChecker EXP`. -/
theorem bfnw_hasExpCompleteChecker_of_nonconst (EXP : (Word → Bool) → Prop)
    (L : Word → Bool) (hmem : EXP L)
    (hnc : ∃ w₁ w₀ : Word, w₁.length = w₀.length ∧ L w₁ = true ∧ L w₀ = false) :
    Nonempty (HasExpCompleteChecker EXP) := by
  rcases hnc with ⟨w₁, w₀, hlen, h₁, h₀⟩
  obtain ⟨IC, hIC⟩ := bfnw_instanceChecker_poly_universal L
  exact ⟨{
    L := L
    mem := hmem
    checker := IC
    checker_poly := hIC
    hard := fun K _ => bfnw_lengthRegularReduction_universal K L w₁ w₀ hlen h₁ h₀ }⟩

end UnclockedRefutations

/-! ## Section 2: Clocked `BinaryMachine` & Two-Tape `OracleTapeMachine` Primitives -/

section MachinePrimitives

/-- Inline minimal 2-state `BinaryMachine.Program` writing `false` in state `0` and halting
in state `1` on every symbol (complementing `BinaryMachine.writeTrueProgram`). -/
def writeFalseProgram : BinaryMachine.Program :=
  [[(1, 4), (1, 4), (1, 4)], [(0, 0), (0, 0), (0, 0)]]

/-- Evaluating `BinaryMachine.writeTrueProgram` with `fuel ≥ 1` always returns `some true`. -/
theorem evaluate_writeTrueProgram (x : Word) (fuel : Nat) (hf : 1 ≤ fuel) :
    BinaryMachine.evaluate BinaryMachine.writeTrueProgram x fuel = some true := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  apply (BinaryMachine.evaluate_spec ..).mpr
  let init := BinaryMachine.initial x
  let fin : BinaryMachine.Config := (1, BinaryMachine.write (some true) init.2)
  have hstep : BinaryMachine.step BinaryMachine.writeTrueProgram init = some fin := by
    unfold BinaryMachine.step BinaryMachine.lookup BinaryMachine.writeTrueProgram
    cases h : init.2.2.1 with
    | none => rfl
    | some b => cases b <;> rfl
  have hhalt : BinaryMachine.haltOutput BinaryMachine.writeTrueProgram fin = some true := rfl
  exact ⟨1, by omega, fin,
    PNP.ClockedSearch.Executes.next hstep (PNP.ClockedSearch.Executes.refl fin), hhalt⟩

/-- Evaluating `writeFalseProgram` with `fuel ≥ 1` always returns `some false`. -/
theorem evaluate_writeFalseProgram (x : Word) (fuel : Nat) (hf : 1 ≤ fuel) :
    BinaryMachine.evaluate writeFalseProgram x fuel = some false := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  apply (BinaryMachine.evaluate_spec ..).mpr
  let init := BinaryMachine.initial x
  let fin : BinaryMachine.Config := (1, BinaryMachine.write (some false) init.2)
  have hstep : BinaryMachine.step writeFalseProgram init = some fin := by
    unfold BinaryMachine.step BinaryMachine.lookup writeFalseProgram
    cases h : init.2.2.1 with
    | none => rfl
    | some b => cases b <;> rfl
  have hhalt : BinaryMachine.haltOutput writeFalseProgram fin = some false := rfl
  exact ⟨1, by omega, fin,
    PNP.ClockedSearch.Executes.next hstep (PNP.ClockedSearch.Executes.refl fin), hhalt⟩

/-- Dedicated 2-state 9-column two-tape `OracleTapeMachine.Program` writing `true` on the
work tape and halting without querying the oracle. -/
def otmWriteTrueProgram : OracleTapeMachine.Program :=
  [List.replicate 9 (1, 1, 5), List.replicate 9 (0, 0, 0)]

/-- Dedicated 2-state 9-column two-tape `OracleTapeMachine.Program` writing `false` on the
work tape and halting without querying the oracle. -/
def otmWriteFalseProgram : OracleTapeMachine.Program :=
  [List.replicate 9 (1, 1, 4), List.replicate 9 (0, 0, 0)]

private theorem sym_encode_lt_three (a : BinaryMachine.Symbol) : Encodable.encode a < 3 := by
  cases a with
  | none => decide
  | some b => cases b <;> decide

private theorem otm_lookup_replicate_9 (p : OracleTapeMachine.Program)
    (s : OracleTapeMachine.Config) (ins : OracleTapeMachine.Instruction)
    (hq : p[s.1]? = some (List.replicate 9 ins)) :
    OracleTapeMachine.lookup p s = some ins := by
  unfold OracleTapeMachine.lookup
  rw [hq, Option.bind_some]
  have h1 := sym_encode_lt_three s.2.1.2.1
  have h2 := sym_encode_lt_three s.2.2.2.1
  rw [List.getElem?_replicate]
  have hlt : 3 * Encodable.encode s.2.1.2.1 + Encodable.encode s.2.2.2.1 < 9 := by omega
  simp [hlt]

/-- `otmWriteTrueProgram` evaluates to `some true` against every oracle for any `fuel ≥ 1`. -/
theorem evaluate_otmWriteTrueProgram (O : Word → Bool) (xs : Word) (fuel : Nat) (hf : 1 ≤ fuel) :
    OracleTapeMachine.evaluate otmWriteTrueProgram O xs fuel = some true := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  unfold OracleTapeMachine.evaluate
  have hstep0 : OracleTapeMachine.machine otmWriteTrueProgram (OracleTapeMachine.initial xs) =
      .step (1, (BinaryMachine.write (some true) (BinaryMachine.initial xs).2,
        OracleTapeMachine.blank)) := by
    unfold OracleTapeMachine.machine
    have hl := otm_lookup_replicate_9 otmWriteTrueProgram (OracleTapeMachine.initial xs)
      (1, 1, 5) rfl
    rw [hl]
    rfl
  set s1 : OracleTapeMachine.Config :=
    (1, (BinaryMachine.write (some true) (BinaryMachine.initial xs).2, OracleTapeMachine.blank))
  have hhalt1 : OracleTapeMachine.machine otmWriteTrueProgram s1 = .halt (some true) := by
    unfold OracleTapeMachine.machine
    have hl := otm_lookup_replicate_9 otmWriteTrueProgram s1 (0, 0, 0) rfl
    rw [hl]
    rfl
  have hrun_s1 : ∀ m, OracleTapeMachine.run otmWriteTrueProgram O m s1 = s1 := by
    intro m; cases m with
    | zero => rfl
    | succ m' => simp [OracleTapeMachine.run, hhalt1]
  simp only [OracleTapeMachine.run, hstep0, hrun_s1, OracleFuel.output, hhalt1]

/-- `otmWriteFalseProgram` evaluates to `some false` against every oracle for any `fuel ≥ 1`. -/
theorem evaluate_otmWriteFalseProgram (O : Word → Bool) (xs : Word) (fuel : Nat) (hf : 1 ≤ fuel) :
    OracleTapeMachine.evaluate otmWriteFalseProgram O xs fuel = some false := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  unfold OracleTapeMachine.evaluate
  have hstep0 : OracleTapeMachine.machine otmWriteFalseProgram (OracleTapeMachine.initial xs) =
      .step (1, (BinaryMachine.write (some false) (BinaryMachine.initial xs).2,
        OracleTapeMachine.blank)) := by
    unfold OracleTapeMachine.machine
    have hl := otm_lookup_replicate_9 otmWriteFalseProgram (OracleTapeMachine.initial xs)
      (1, 1, 4) rfl
    rw [hl]
    rfl
  set s1 : OracleTapeMachine.Config :=
    (1, (BinaryMachine.write (some false) (BinaryMachine.initial xs).2, OracleTapeMachine.blank))
  have hhalt1 : OracleTapeMachine.machine otmWriteFalseProgram s1 = .halt (some false) := by
    unfold OracleTapeMachine.machine
    have hl := otm_lookup_replicate_9 otmWriteFalseProgram s1 (0, 0, 0) rfl
    rw [hl]
    rfl
  have hrun_s1 : ∀ m, OracleTapeMachine.run otmWriteFalseProgram O m s1 = s1 := by
    intro m; cases m with
    | zero => rfl
    | succ m' => simp [OracleTapeMachine.run, hhalt1]
  simp only [OracleTapeMachine.run, hstep0, hrun_s1, OracleFuel.output, hhalt1]

/-- Translate a single `BinaryMachine` instruction `(q', op)` into an `OracleTapeMachine`
instruction `(q', q', op)` clamped to work-tape opcodes `0..5`. -/
def liftBMInstr (ins : BinaryMachine.Instruction) : OracleTapeMachine.Instruction :=
  if ins.2 ≤ 5 then (ins.1, ins.1, ins.2) else (ins.1, ins.1, 99)

/-- Expand a 3-entry `BinaryMachine` state row into a 9-entry `OracleTapeMachine` state row
independent of the query-tape head symbol. -/
def liftBMRow (row : List BinaryMachine.Instruction) : List OracleTapeMachine.Instruction :=
  let c0 := match row[0]? with | some i => liftBMInstr i | none => (0, 0, 99)
  let c1 := match row[1]? with | some i => liftBMInstr i | none => (0, 0, 99)
  let c2 := match row[2]? with | some i => liftBMInstr i | none => (0, 0, 99)
  [c0, c0, c0, c1, c1, c1, c2, c2, c2]

/-- Embed any 1-tape `BinaryMachine.Program` into a 9-column two-tape `OracleTapeMachine.Program`
ignoring the oracle and query tape. -/
def liftBMToOTM (p : BinaryMachine.Program) : OracleTapeMachine.Program :=
  p.map liftBMRow

private theorem liftBMToOTM_lookup (p : BinaryMachine.Program) (q : Nat)
    (w qT : OracleTapeMachine.Tape) :
    OracleTapeMachine.lookup (liftBMToOTM p) (q, (w, qT)) =
      match p[q]? with
      | none => none
      | some row =>
          some (match row[Encodable.encode w.2.1]? with
            | some ins => liftBMInstr ins
            | none => (0, 0, 99)) := by
  unfold OracleTapeMachine.lookup liftBMToOTM
  rw [List.getElem?_map]
  cases hq : p[q]? with
  | none => rfl
  | some row =>
      simp only [Option.map_some, Option.bind_some, liftBMRow]
      cases hw : w.2.1 with
      | none =>
          cases hqH : qT.2.1 with
          | none => rfl
          | some b => cases b <;> rfl
      | some b =>
          cases b <;> cases hqH : qT.2.1 with
          | none => rfl
          | some b' => cases b' <;> rfl

private theorem liftBMToOTM_machine_step (p : BinaryMachine.Program) (c : BinaryMachine.Config)
    (qT : OracleTapeMachine.Tape) :
    match BinaryMachine.step p c with
    | some d =>
        OracleTapeMachine.machine (liftBMToOTM p) (c.1, (c.2, qT)) = .step (d.1, (d.2, qT))
    | none =>
        OracleTapeMachine.machine (liftBMToOTM p) (c.1, (c.2, qT)) =
          .halt (BinaryMachine.haltOutput p c) := by
  unfold BinaryMachine.step BinaryMachine.haltOutput BinaryMachine.lookup OracleTapeMachine.machine
  rw [liftBMToOTM_lookup]
  cases hq : p[c.1]? with
  | none => simp
  | some row =>
      simp only [Option.bind_some]
      cases hr : row[Encodable.encode c.2.2.1]? with
      | none =>
          simp only [Option.bind_none, show (99 : Nat) ≠ 0 by decide,
            show (99 : Nat) ≠ 11 by decide, ↓reduceIte]
          split_ifs with hlt
          · simp [OracleTapeMachine.ordinary, BinaryMachine.action]
          · rfl
      | some ins =>
          simp only [Option.bind_some, liftBMInstr]
          by_cases hle5 : ins.2 ≤ 5
          · simp only [hle5, ↓reduceIte]
            by_cases h0 : ins.2 = 0
            · simp [h0, BinaryMachine.action]
            · have hne11 : ins.2 ≠ 11 := by omega
              simp only [h0, hne11, ↓reduceIte, liftBMToOTM, List.length_map]
              by_cases hlt : ins.1 < p.length
              · simp only [hlt, ↓reduceIte, OracleTapeMachine.ordinary, hle5]
                cases ha : BinaryMachine.action ins.2 c.2 with
                | none => simp
                | some t' => simp
              · simp [hlt]
          · have hact : BinaryMachine.action ins.2 c.2 = none := by
              unfold BinaryMachine.action; split_ifs <;> first | omega | rfl
            have h0 : ins.2 ≠ 0 := by omega
            simp only [hle5, ↓reduceIte, hact, h0, Option.map_none, ite_self,
              show (99 : Nat) ≠ 0 by decide, show (99 : Nat) ≠ 11 by decide]
            split_ifs
            · simp [OracleTapeMachine.ordinary, BinaryMachine.action]
            · rfl

/-- `liftBMToOTM p` matches `BinaryMachine.evaluate p` identically against every oracle `O`. -/
theorem evaluate_liftBMToOTM (p : BinaryMachine.Program) (O : Word → Bool) (x : Word)
    (fuel : Nat) :
    OracleTapeMachine.evaluate (liftBMToOTM p) O x fuel = BinaryMachine.evaluate p x fuel := by
  have hgen : ∀ (t : Nat) (c : BinaryMachine.Config) (qT : OracleTapeMachine.Tape),
      OracleFuel.output (OracleTapeMachine.machine (liftBMToOTM p))
        (OracleTapeMachine.run (liftBMToOTM p) O t (c.1, (c.2, qT))) =
      BinaryMachine.haltOutput p (PNP.ClockedSearch.run (BinaryMachine.step p) t c).1 := by
    intro t
    induction t with
    | zero =>
        intro c qT
        have hm := liftBMToOTM_machine_step p c qT
        cases hs : BinaryMachine.step p c with
        | none =>
            rw [hs] at hm
            simp only [OracleTapeMachine.run, PNP.ClockedSearch.run, OracleFuel.output, hm]
        | some d =>
            rw [hs] at hm
            have hnone : BinaryMachine.haltOutput p c = none := by
              cases hh : BinaryMachine.haltOutput p c with
              | none => rfl
              | some b => exact absurd (BinaryMachine.haltOutput_halts p c hh) (by simp [hs])
            simp only [OracleTapeMachine.run, PNP.ClockedSearch.run, OracleFuel.output, hm, hnone]
    | succ t ih =>
        intro c qT
        have hm := liftBMToOTM_machine_step p c qT
        cases hs : BinaryMachine.step p c with
        | none =>
            rw [hs] at hm
            simp only [OracleTapeMachine.run, PNP.ClockedSearch.run, hs, hm, OracleFuel.output]
        | some d =>
            rw [hs] at hm
            simp only [OracleTapeMachine.run, PNP.ClockedSearch.run, hs, hm]
            exact ih d qT
  unfold OracleTapeMachine.evaluate BinaryMachine.evaluate OracleTapeMachine.initial
  rw [BinaryMachine.boundedRun_eq]
  exact hgen fuel (BinaryMachine.initial x) OracleTapeMachine.blank

/-- **Automatic Charged Locality of `OracleTapeMachine.run`:** if two oracles agree on every
word of length strictly less than `weight s.2.2 + t`, then `run` produces the identical final
configuration. -/
theorem otm_run_congr_of_lt (p : OracleTapeMachine.Program) (O₁ O₂ : Word → Bool)
    (t : Nat) (s : OracleTapeMachine.Config)
    (hagree : ∀ w : Word, w.length < OracleTapeMachine.weight s.2.2 + t → O₁ w = O₂ w) :
    OracleTapeMachine.run p O₁ t s = OracleTapeMachine.run p O₂ t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
      have hr := OracleTapeMachine.machine_resources p s
      cases hm : OracleTapeMachine.machine p s with
      | halt _ => simp [OracleTapeMachine.run, hm]
      | step d =>
          simp only [hm] at hr
          simp only [OracleTapeMachine.run, hm]
          exact ih d fun w hw => hagree w (by omega)
      | query q next =>
          simp only [hm] at hr
          simp only [OracleTapeMachine.run, hm]
          have hq : O₁ q = O₂ q := hagree q (by omega)
          rw [hq]
          exact ih (next (O₂ q)) fun w hw => hagree w (by rw [hr.2] at hw; omega)

/-- Starting from the blank query tape (`OracleTapeMachine.initial xs`), `OracleTapeMachine.evaluate`
depends only on oracle answers at query lengths strictly less than `fuel`. -/
theorem otm_evaluate_local (p : OracleTapeMachine.Program) (O₁ O₂ : Word → Bool)
    (xs : Word) (fuel : Nat)
    (hagree : ∀ w : Word, w.length < fuel → O₁ w = O₂ w) :
    OracleTapeMachine.evaluate p O₁ xs fuel = OracleTapeMachine.evaluate p O₂ xs fuel := by
  unfold OracleTapeMachine.evaluate
  rw [otm_run_congr_of_lt p O₁ O₂ fuel (OracleTapeMachine.initial xs)]
  intro w hw
  have hw0 : OracleTapeMachine.weight (OracleTapeMachine.initial xs).2.2 = 0 := rfl
  rw [hw0, Nat.zero_add] at hw
  exact hagree w hw

/-- Converting a singleton-bit `evalTransducer` success into `BinaryMachine.evaluate`. -/
theorem evaluate_of_evalTransducer_singleton {p : BinaryMachine.Program} {x : Word} {fuel : Nat}
    {b : Bool} (h : evalTransducer p x fuel = some [b]) :
    BinaryMachine.evaluate p x fuel = some b := by
  unfold evalTransducer haltWordOutput isHaltConfig at h
  unfold BinaryMachine.evaluate BinaryMachine.haltOutput
  set c := (BinaryMachine.boundedRun p fuel (BinaryMachine.initial x)).1
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      simp only [hl] at h
      by_cases h0 : ins.2 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        have hhead : c.2.2.1 = some b := by
          unfold tapeWord at h
          cases hh : c.2.2.1 with
          | none => simp [hh, readTapePrefix] at h
          | some b' =>
              simp only [hh, readTapePrefix, List.cons.injEq] at h
              rw [h.1]
        simp [h0, hhead]
      · simp [h0] at h

/-- Every single-bit `BMPolyTimeFn (fun x => [f x])` compiles directly into a physical
`BinaryMachine.Program` deciding `f` in `c * (|x| + 2) ^ k` transitions (`InBM_P f`). -/
theorem bmPolyTimeFn_bool_to_inBM_P {f : Word → Bool}
    (hf : BMPolyTimeFn (fun x => [f x])) : InBM_P f := by
  rcases hf with ⟨w⟩
  refine ⟨w.prog, w.coeff, w.deg, fun x => ?_⟩
  rw [bmEvaluate_eq_evaluate]
  have hev := evaluate_of_evalTransducer_singleton (w.spec x)
  rw [← bmEvaluate_eq_evaluate] at hev ⊢
  exact bmEvaluate_mono_fuel
    (Nat.mul_le_mul_left w.coeff (Nat.pow_le_pow_left (Nat.le_succ _) w.deg)) hev

/-- Every language in `InBM_P` is computable as a single-bit `BMPolyTimeFn`. -/
theorem inBM_P_to_bmPolyTimeFn_bool {L : Word → Bool} (hL : InBM_P L) :
    BMPolyTimeFn (fun x => [L x]) := by
  rcases hL with ⟨p, ct, kt, hspec⟩
  have hdec : BMDecidableInP L := by
    refine ⟨⟨p, ct * 2 ^ kt, kt, fun x => ?_⟩⟩
    rw [← bmEvaluate_eq_evaluate]
    refine bmEvaluate_mono_fuel ?_ (hspec x)
    have hbase : x.length + 2 ≤ 2 * (x.length + 1) := by omega
    have hpow : (x.length + 2) ^ kt ≤ 2 ^ kt * (x.length + 1) ^ kt := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hbase kt
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left ct hpow
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp (bmDecider_to_coreWordExpr_polyTimeFn hdec)

end MachinePrimitives

/-! ## Section 3: Canonical `B2Circuit` List Encoding & `CorePolyTimeFn` Simulation -/

section CircuitEncodingAndSim

/-- Encode a 4-entry `B2Op` truth table as a 4-bit word. -/
def encodeB2Op (op : B2Op) : Word :=
  [op.f00, op.f01, op.f10, op.f11]

/-- Encode a `B2Gate` with unary wire indices `(lhs, rhs)`. -/
def encodeB2Gate (g : B2Gate) : Word :=
  pairWord (encodeB2Op g.op) (pairWord (List.replicate g.lhs true) (List.replicate g.rhs true))

/-- Encode a `B2Out` (`const b` tagged `[]`; `wire idx neg` tagged `[true]`). -/
def encodeB2Out : B2Out → Word
  | .const b => pairWord [] [b]
  | .wire idx neg => pairWord [true] (pairWord (List.replicate idx true) [neg])

/-- Canonical self-delimiting word encoding of a `B2Circuit`. -/
def encodeB2Circuit (C : B2Circuit) : Word :=
  pairWord (List.replicate C.varCount true)
    (pairWord (encodeWordList (C.gates.map encodeB2Gate)) (encodeB2Out C.out))

/-- Canonical self-delimiting word encoding of a list of published `B2Circuit`s. -/
def encodeB2CircuitList (π : List B2Circuit) : Word :=
  encodeWordList (π.map encodeB2Circuit)

/-- Polynomial length upper bound for encoding a well-formed `B2Circuit`. -/
theorem encodeB2Circuit_length_le {C : B2Circuit} (hwf : C.WellFormed) :
    (encodeB2Circuit C).length ≤ 20 * (C.varCount + C.size + 3) ^ 2 := by
  have hgate_le : ∀ w ∈ C.gates.map encodeB2Gate, w.length ≤ 3 * (C.varCount + C.size) + 10 := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨g, hg, rfl⟩
    obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hg
    have hwf_i := hwf.2 ⟨i, hi⟩
    rw [hgi] at hwf_i
    have hlhs : g.lhs ≤ C.varCount + C.size := by dsimp [B2Circuit.size]; omega
    have hrhs : g.rhs ≤ C.varCount + C.size := by dsimp [B2Circuit.size]; omega
    simp only [encodeB2Gate, encodeB2Op, pairWord_length, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  have hgates := encodeWordList_length_le (3 * (C.varCount + C.size) + 10)
    (C.gates.map encodeB2Gate) hgate_le
  rw [List.length_map] at hgates
  have hout : (encodeB2Out C.out).length ≤ 2 * (C.varCount + C.size) + 6 := by
    cases ho : C.out with
    | const b => simp [encodeB2Out, pairWord_length]
    | wire idx neg =>
        have hv := hwf.1
        rw [ho, B2Out.valid, decide_eq_true_eq] at hv
        simp only [encodeB2Out, pairWord_length, List.length_replicate,
          List.length_cons, List.length_nil]
        dsimp [B2Circuit.size] at hv ⊢
        omega
  have hsz : C.gates.length = C.size := rfl
  rw [hsz] at hgates
  simp only [encodeB2Circuit, pairWord_length, List.length_replicate]
  nlinarith

/-- Polynomial length upper bound for `encodeB2CircuitList π` when every circuit in `π` is
well-formed with `varCount ≤ N` and `size ≤ S`. -/
theorem encodeB2CircuitList_length_le {π : List B2Circuit} {N S : Nat}
    (hπ : ∀ C ∈ π, C.WellFormed ∧ C.varCount ≤ N ∧ C.size ≤ S) :
    (encodeB2CircuitList π).length ≤ π.length * (40 * (N + S + 3) ^ 2 + 1) := by
  refine (encodeWordList_length_le (20 * (N + S + 3) ^ 2) (π.map encodeB2Circuit) ?_).trans ?_
  · intro w hw
    rcases List.mem_map.mp hw with ⟨C, hC, rfl⟩
    obtain ⟨hwf, hvc, hsz⟩ := hπ C hC
    have h1 := encodeB2Circuit_length_le hwf
    have h2 : (C.varCount + C.size + 3) ^ 2 ≤ (N + S + 3) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  · rw [List.length_map]
    exact Nat.mul_le_mul_left π.length (by omega)

private theorem core_headBit_of' {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  core_comp core_headBit hf

private theorem core_reverse' : CorePolyTimeFn (fun x : Word => x.reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_headBit_of' hrem) (core_consBit_of hout true)
        (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with | nil => rfl | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hl⟩
      | cons b rs =>
          exact ⟨rs, b :: out, by simp [step], by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord [] (rem.reverse ++ out) := by
    intro xs; induction xs with
    | nil =>
        intro rem out u h
        cases rem with
        | nil => rfl
        | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem out u h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rs (b :: out) u (Nat.succ.inj h)]
            simp [List.reverse_cons, List.append_assoc]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa [List.append_nil] using congrArg sndWord (hfold x x [] x rfl)

/-- Look up bit `idxU.length` in `vals` by dropping `idxU.length` heads. -/
def lookupBitW (vals idxU : Word) : Bool :=
  (idxU.foldl (fun rem _ => rem.tail) vals).headD false

private theorem foldl_tail_eq_drop : ∀ (u w : Word),
    u.foldl (fun rem _ => rem.tail) w = w.drop u.length
  | [], w => by simp
  | _ :: u, w => by
      simp only [List.foldl_cons, List.length_cons, foldl_tail_eq_drop u w.tail]
      cases w <;> simp

/-- `lookupBitW vals (List.replicate k true)` equals `OracleCircuit.lookup vals k`. -/
theorem lookupBitW_replicate (vals : Word) (k : Nat) :
    lookupBitW vals (List.replicate k true) = OracleCircuit.lookup vals k := by
  unfold lookupBitW OracleCircuit.lookup
  rw [foldl_tail_eq_drop, List.length_replicate]
  induction vals generalizing k with
  | nil => simp
  | cons b bs ih =>
      cases k with
      | zero => simp
      | succ k' => simp [ih k']

/-- `lookupBitW` lies in `CorePolyTimeFn`. -/
theorem core_lookupBitW :
    CorePolyTimeFn (fun z => [lookupBitW (fstWord z) (sndWord z)]) := by
  have hloop := core_loopBits_bounded (stepFn := fun _ acc _ => acc.tail) core_snd core_fst
    (core_tailW_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (fstWord u).length) 1 1
    (fun _ => le_rfl)
    (fun u _ acc hle =>
      ⟨le_trans hle (le_trans (fstWord_length_le u) (by rw [Nat.one_mul, Nat.pow_one]; omega)),
       le_trans (by cases acc <;> simp) hle⟩)
  exact (core_ite (core_headBit_of' hloop) (core_const [true]) (core_const [false])).of_eq fun z => by
    unfold lookupBitW
    cases (sndWord z).foldl (fun rem _ => rem.tail) (fstWord z) with
    | nil => rfl
    | cons b _ => cases b <;> rfl

/-- Evaluate a 4-bit encoded `B2Op` word on Boolean inputs `(a, b)`. -/
def evalB2OpW (opW : Word) (a b : Bool) : Bool :=
  let b00 := opW.headD false
  let t1 := opW.tail
  let b01 := t1.headD false
  let t2 := t1.tail
  let b10 := t2.headD false
  let b11 := t2.tail.headD false
  if a then (if b then b11 else b10) else (if b then b01 else b00)

/-- `evalB2OpW (encodeB2Op op) a b = op.eval a b`. -/
@[simp] theorem evalB2OpW_encode (op : B2Op) (a b : Bool) :
    evalB2OpW (encodeB2Op op) a b = op.eval a b := by
  cases a <;> cases b <;> rfl

/-- Evaluate an encoded `B2Gate` against wire-value table `vals`. -/
def evalB2GateW (gW vals : Word) : Bool :=
  let opW := fstWord gW
  let lrW := sndWord gW
  evalB2OpW opW (lookupBitW vals (fstWord lrW)) (lookupBitW vals (sndWord lrW))

/-- `evalB2GateW (encodeB2Gate g) vals` matches `g.op.eval`. -/
@[simp] theorem evalB2GateW_encode (g : B2Gate) (vals : Word) :
    evalB2GateW (encodeB2Gate g) vals =
      g.op.eval (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs) := by
  simp [evalB2GateW, encodeB2Gate, lookupBitW_replicate]

private theorem core_evalB2GateW :
    CorePolyTimeFn (fun z => [evalB2GateW (fstWord z) (sndWord z)]) := by
  have hg := core_fst
  have hvals := core_snd
  have hop := core_fst_of hg
  have hlr := core_snd_of hg
  have ha : CorePolyTimeFn (fun z => [lookupBitW (sndWord z) (fstWord (sndWord (fstWord z)))]) :=
    (core_comp core_lookupBitW (core_pair hvals (core_fst_of hlr))).of_eq fun _ => by simp
  have hb : CorePolyTimeFn (fun z => [lookupBitW (sndWord z) (sndWord (sndWord (fstWord z)))]) :=
    (core_comp core_lookupBitW (core_pair hvals (core_snd_of hlr))).of_eq fun _ => by simp
  have hhd_core : ∀ (f : Word → Word), CorePolyTimeFn f → CorePolyTimeFn (fun x => [(f x).headD false]) :=
    fun f hf => (core_ite (core_headBit_of' hf) (core_const [true]) (core_const [false])).of_eq fun x => by
      cases f x with | nil => rfl | cons b _ => cases b <;> rfl
  have hb00 := hhd_core _ hop
  have ht1 := core_tailW_of hop
  have hb01 := hhd_core _ ht1
  have ht2 := core_tailW_of ht1
  have hb10 := hhd_core _ ht2
  have ht3 := core_tailW_of ht2
  have hb11 := hhd_core _ ht3
  exact (core_iteBool ha (core_iteBool hb hb11 hb10) (core_iteBool hb hb01 hb00)).of_eq fun z => by
    unfold evalB2GateW evalB2OpW
    dsimp only
    cases lookupBitW (sndWord z) (fstWord (sndWord (fstWord z))) <;>
      cases lookupBitW (sndWord z) (sndWord (sndWord (fstWord z))) <;> rfl

private def padInputStep (_ : Bool) (acc _ : Word) : Word :=
  let cnt := fstWord acc
  let body := sndWord acc
  let rem := fstWord body
  let out := sndWord body
  if cnt.isEmpty then acc else pairWord cnt.tail (pairWord rem.tail (rem.headD false :: out))

/-- Pure word-level implementation of `padInput vcU.length z`. -/
def padInputW (vcU z : Word) : Word :=
  (sndWord (sndWord (vcU.foldl (fun acc b => padInputStep b acc z)
    (pairWord vcU (pairWord z []))))).reverse

private theorem padInputW_foldl :
    ∀ (k : Nat) (rem out u : Word),
      (List.replicate k true).foldl (fun acc b => padInputStep b acc u)
          (pairWord (List.replicate k true) (pairWord rem out)) =
        pairWord [] (pairWord (rem.drop k)
          (((List.range k).map (OracleCircuit.lookup rem)).reverse ++ out))
  | 0, rem, out, _ => by simp
  | k + 1, rem, out, u => by
      have hstep : padInputStep true (pairWord (true :: List.replicate k true) (pairWord rem out)) u =
          pairWord (List.replicate k true) (pairWord rem.tail (rem.headD false :: out)) := by
        simp [padInputStep]
      rw [List.replicate_succ, List.foldl_cons, hstep,
        padInputW_foldl k rem.tail (rem.headD false :: out) u]
      have hdrop : rem.tail.drop k = rem.drop (k + 1) := by cases rem <;> simp
      have hmap : ((List.range k).map (OracleCircuit.lookup rem.tail)).reverse ++
          rem.headD false :: out =
          ((List.range (k + 1)).map (OracleCircuit.lookup rem)).reverse ++ out := by
        have hr : List.range (k + 1) = 0 :: (List.range k).map (· + 1) :=
          List.range_succ_eq_map (n := k)
        rw [hr, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        congr 1
        · congr 1
          rw [List.map_map]
          refine List.map_congr_left fun i _ => ?_
          cases rem <;> rfl
        · congr 1
          cases rem <;> rfl
      rw [hdrop, hmap]

/-- `padInputW (List.replicate n true) z = padInput n z`. -/
theorem padInputW_replicate (n : Nat) (z : Word) :
    padInputW (List.replicate n true) z = padInput n z := by
  unfold padInputW padInput
  rw [padInputW_foldl n z [] z, sndWord_pairWord, sndWord_pairWord,
    List.append_nil, List.reverse_reverse]

private theorem core_padInputW :
    CorePolyTimeFn (fun p => padInputW (fstWord p) (sndWord p)) := by
  have hacc := core_fst_of core_snd
  have hcnt := core_fst_of hacc
  have hbody := core_snd_of hacc
  have hrem := core_fst_of hbody
  have hout := core_snd_of hbody
  have hstep : CorePolyTimeFn (fun q =>
      padInputStep ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_isNil_of hcnt) hacc
      (core_pair (core_tailW_of hcnt)
        (core_pair (core_tailW_of hrem)
          (core_ite (core_headBit_of' hrem) (core_consBit_of hout true)
            (core_consBit_of hout false))))).of_eq fun q => by
      dsimp only [padInputStep]
      cases fstWord (fstWord (sndWord q)) with
      | nil => rfl
      | cons _ _ =>
          cases fstWord (sndWord (fstWord (sndWord q))) with
          | nil => rfl
          | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_fst
    (core_pair core_fst (core_pair core_snd (core_const []))) hstep
    (fun u acc => ∃ cnt rem out, acc = pairWord cnt (pairWord rem out) ∧
      cnt.length + out.length = (fstWord u).length ∧ rem.length ≤ (sndWord u).length) 5 1
    (fun u => ⟨fstWord u, sndWord u, [], rfl, Nat.add_zero _, le_rfl⟩)
    (fun u _ acc ⟨cnt, rem, out, hacc, hco, hrl⟩ => by
      subst hacc
      have hf := fstWord_length_le u
      have hs := sndWord_length_le u
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases cnt with
      | nil => exact ⟨[], rem, out, by simp [padInputStep], hco, hrl⟩
      | cons _ cs =>
          refine ⟨cs, rem.tail, rem.headD false :: out, by simp [padInputStep],
            by simp only [List.length_cons] at hco ⊢; omega,
            le_trans (by cases rem <;> simp) hrl⟩)
  exact core_comp core_reverse' (core_snd_of (core_snd_of hloop))

private def evalB2GatesStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let cur := sndWord acc
  if rem.isEmpty then acc
  else pairWord (sndWord rem) (cur ++ [evalB2GateW (fstWord rem) cur])

/-- Pure word-level implementation of `evalB2Gates` over an `encodeWordList`-encoded gate list. -/
def evalB2GatesW (gatesW vals : Word) : Word :=
  sndWord (gatesW.foldl (fun acc b => evalB2GatesStep b acc gatesW) (pairWord gatesW vals))

private theorem sndWord_length_lt_of_ne_nil {w : Word} (h : w ≠ []) :
    (sndWord w).length < w.length := by
  unfold sndWord
  cases hu : unpairWord w with
  | none =>
      simp only [Option.getD_none, List.length_nil]
      exact List.length_pos_iff.mpr h
  | some p =>
      rcases p with ⟨a, b⟩
      have heq : w = pairWord a b := by
        unfold unpairWord at hu
        cases hp : PNP.SATCertificate.parseUnary w with
        | none => simp [hp] at hu
        | some q =>
            rcases q with ⟨n, rest⟩
            simp only [hp] at hu
            split_ifs at hu with hle
            simp only [Option.some.injEq, Prod.mk.injEq] at hu
            rcases hu with ⟨rfl, rfl⟩
            rw [pairWord, List.length_take_of_le hle, List.append_assoc, List.take_append_drop,
              ← PNP.SATCertificate.parseUnary_sound hp]
      simp only [Option.getD_some]
      rw [heq, pairWord_length]
      omega

private theorem evalB2GatesW_foldl :
    ∀ (gs : List B2Gate) (xs vals u : Word),
      gs.length ≤ xs.length →
      xs.foldl (fun acc b => evalB2GatesStep b acc u)
          (pairWord (encodeWordList (gs.map encodeB2Gate)) vals) =
        pairWord [] (evalB2Gates gs vals)
  | [], xs, vals, u, _ => by
      induction xs with
      | nil => rfl
      | cons c xs ih =>
          have hst : evalB2GatesStep c (pairWord (encodeWordList (List.map encodeB2Gate [])) vals) u =
              pairWord (encodeWordList (List.map encodeB2Gate [])) vals := by
            simp [evalB2GatesStep, encodeWordList]
          rw [List.foldl_cons, hst]
          exact ih (Nat.zero_le _)
  | g :: gs, [], vals, u, hlen => by simp at hlen
  | g :: gs, c :: xs, vals, u, hlen => by
      have hne : (pairWord (encodeB2Gate g) (encodeWordList (gs.map encodeB2Gate))).isEmpty =
          false := by
        have hpos : 0 < (pairWord (encodeB2Gate g) (encodeWordList (gs.map encodeB2Gate))).length := by
          rw [pairWord_length]; omega
        cases hp : pairWord (encodeB2Gate g) (encodeWordList (gs.map encodeB2Gate)) with
        | nil => rw [hp] at hpos; cases hpos
        | cons _ _ => rfl
      have hst : evalB2GatesStep c
            (pairWord (encodeWordList ((g :: gs).map encodeB2Gate)) vals) u =
          pairWord (encodeWordList (gs.map encodeB2Gate))
            (vals ++ [g.op.eval (OracleCircuit.lookup vals g.lhs)
              (OracleCircuit.lookup vals g.rhs)]) := by
        simp [evalB2GatesStep, encodeWordList, hne, evalB2GateW_encode]
      rw [List.foldl_cons, hst]
      exact evalB2GatesW_foldl gs xs _ u (by simp only [List.length_cons] at hlen; omega)

/-- `evalB2GatesW (encodeWordList (gs.map encodeB2Gate)) vals = evalB2Gates gs vals`. -/
theorem evalB2GatesW_encode (gs : List B2Gate) (vals : Word) :
    evalB2GatesW (encodeWordList (gs.map encodeB2Gate)) vals = evalB2Gates gs vals := by
  unfold evalB2GatesW
  have hlen : gs.length ≤ (encodeWordList (gs.map encodeB2Gate)).length := by
    simpa only [List.length_map] using length_le_encodeWordList (gs.map encodeB2Gate)
  rw [evalB2GatesW_foldl gs _ vals _ hlen, sndWord_pairWord]

private theorem core_evalB2GatesW :
    CorePolyTimeFn (fun z => evalB2GatesW (fstWord z) (sndWord z)) := by
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hcur := core_snd_of hacc
  have hgate := core_comp core_evalB2GateW (core_pair (core_fst_of hrem) hcur)
  have hstep : CorePolyTimeFn (fun q =>
      evalB2GatesStep ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_snd_of hrem) (core_append hcur hgate))).of_eq fun q => by
      dsimp only [evalB2GatesStep]
      cases h : fstWord (fstWord (sndWord q)) with
      | nil => simp [h]
      | cons _ _ => simp [h]
  have hloop := core_loopBits_bounded core_fst (core_pair core_fst core_snd) hstep
    (fun u acc => ∃ rem cur, acc = pairWord rem cur ∧
      rem.length + cur.length ≤ (fstWord u).length + (sndWord u).length) 5 1
    (fun u => ⟨fstWord u, sndWord u, rfl, le_rfl⟩)
    (fun u _ acc ⟨rem, cur, hacc, hsum⟩ => by
      subst hacc
      have hf := fstWord_length_le u
      have hs := sndWord_length_le u
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], cur, by simp [evalB2GatesStep], hsum⟩
      | cons b bs =>
          have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
          have hlt := sndWord_length_lt_of_ne_nil hne
          refine ⟨sndWord (b :: bs), cur ++ [evalB2GateW (fstWord (b :: bs)) cur],
            by simp [evalB2GatesStep], ?_⟩
          simp only [List.length_append, List.length_singleton]
          omega)
  exact core_snd_of hloop

/-- Evaluate an encoded `B2Out` word against wire-value table `vals`. -/
def evalB2OutW (outW vals : Word) : Bool :=
  if (fstWord outW).isEmpty then (sndWord outW).headD false
  else
    let body := sndWord outW
    xor (lookupBitW vals (fstWord body)) ((sndWord body).headD false)

/-- `evalB2OutW (encodeB2Out o) vals = o.eval vals`. -/
@[simp] theorem evalB2OutW_encode (o : B2Out) (vals : Word) :
    evalB2OutW (encodeB2Out o) vals = o.eval vals := by
  cases o with
  | const b => simp [evalB2OutW, encodeB2Out, B2Out.eval]
  | wire idx neg => simp [evalB2OutW, encodeB2Out, B2Out.eval, lookupBitW_replicate]

private theorem core_evalB2OutW :
    CorePolyTimeFn (fun z => [evalB2OutW (fstWord z) (sndWord z)]) := by
  have hout := core_fst
  have hvals := core_snd
  have hbody := core_snd_of hout
  have hhd : ∀ w : Word, (if (match w with | [] => [] | b :: _ => [b]).head? == some true
      then [true] else [false]) = [w.headD false] := by
    intro w; cases w with | nil => rfl | cons b _ => cases b <;> rfl
  have hconst : CorePolyTimeFn (fun z => [(sndWord (fstWord z)).headD false]) :=
    (core_ite (core_headBit_of' hbody) (core_const [true]) (core_const [false])).of_eq fun z =>
      hhd (sndWord (fstWord z))
  have hbit : CorePolyTimeFn (fun z => [lookupBitW (sndWord z) (fstWord (sndWord (fstWord z)))]) :=
    (core_comp core_lookupBitW (core_pair hvals (core_fst_of hbody))).of_eq fun _ => by simp
  have hneg : CorePolyTimeFn (fun z => [(sndWord (sndWord (fstWord z))).headD false]) :=
    (core_ite (core_headBit_of' (core_snd_of hbody)) (core_const [true])
      (core_const [false])).of_eq fun z => hhd (sndWord (sndWord (fstWord z)))
  have hxor := core_iteBool hbit
    (core_iteBool hneg (core_const [false]) (core_const [true]))
    (core_iteBool hneg (core_const [true]) (core_const [false]))
  exact (core_iteBool (core_isNil_of (core_fst_of hout)) hconst hxor).of_eq fun z => by
    unfold evalB2OutW
    by_cases he : (fstWord (fstWord z)).isEmpty = true
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      cases lookupBitW (sndWord z) (fstWord (sndWord (fstWord z))) <;>
        cases (sndWord (sndWord (fstWord z))).headD false <;> rfl

/-- Pure word-level evaluation of an encoded `B2Circuit` on input word `z`. -/
def evalB2CircuitW (cW z : Word) : Bool :=
  let vcU := fstWord cW
  let rest := sndWord cW
  let gatesW := fstWord rest
  let outW := sndWord rest
  evalB2OutW outW (evalB2GatesW gatesW (padInputW vcU z))

/-- `evalB2CircuitW (encodeB2Circuit C) z = C.eval z`. -/
theorem evalB2CircuitW_encode (C : B2Circuit) (z : Word) :
    evalB2CircuitW (encodeB2Circuit C) z = C.eval z := by
  simp [evalB2CircuitW, encodeB2Circuit, padInputW_replicate, evalB2GatesW_encode, B2Circuit.eval]

private theorem core_evalB2CircuitW :
    CorePolyTimeFn (fun p => [evalB2CircuitW (fstWord p) (sndWord p)]) := by
  have hc := core_fst
  have hz := core_snd
  have hvc := core_fst_of hc
  have hrest := core_snd_of hc
  have hgates := core_fst_of hrest
  have hout := core_snd_of hrest
  have hpad : CorePolyTimeFn (fun p => padInputW (fstWord (fstWord p)) (sndWord p)) :=
    (core_comp core_padInputW (core_pair hvc hz)).of_eq fun _ => by simp
  have hvals : CorePolyTimeFn (fun p =>
      evalB2GatesW (fstWord (sndWord (fstWord p))) (padInputW (fstWord (fstWord p)) (sndWord p))) :=
    (core_comp core_evalB2GatesW (core_pair hgates hpad)).of_eq fun _ => by simp
  exact (core_comp core_evalB2OutW (core_pair hout hvals)).of_eq fun _ => by
    simp [evalB2CircuitW]

/-- Pure word-level circuit-list oracle evaluator corresponding to `circuitOracle`. -/
def evalCircuitListOracleW (πW w : Word) : Bool :=
  let rem := w.foldl (fun acc _ => sndWord acc) πW
  if rem.isEmpty then false else evalB2CircuitW (fstWord rem) w

private theorem foldl_sndWord_encodeWordList_bfnw :
    ∀ (k : Nat) (u : Word) (ws : List Word), u.length = k →
      u.foldl (fun acc _ => sndWord acc) (encodeWordList ws) = encodeWordList (ws.drop k)
  | 0, [], ws, _ => by simp
  | 0, _ :: _, _, h => by simp at h
  | k + 1, [], _, h => by simp at h
  | k + 1, _ :: u, [], h => by
      simp only [List.foldl_cons, encodeWordList, show sndWord [] = [] from rfl, List.drop_nil]
      simpa only [encodeWordList, List.drop_nil] using
        foldl_sndWord_encodeWordList_bfnw k u [] (Nat.succ.inj h)
  | k + 1, _ :: u, w :: ws, h => by
      simp only [List.foldl_cons, encodeWordList, sndWord_pairWord, List.drop_succ_cons]
      exact foldl_sndWord_encodeWordList_bfnw k u ws (Nat.succ.inj h)

/-- `evalCircuitListOracleW (encodeB2CircuitList π) w = circuitOracle π w`. -/
theorem evalCircuitListOracleW_encode (π : List B2Circuit) (w : Word) :
    evalCircuitListOracleW (encodeB2CircuitList π) w = circuitOracle π w := by
  unfold evalCircuitListOracleW encodeB2CircuitList circuitOracle
  rw [foldl_sndWord_encodeWordList_bfnw w.length w (π.map encodeB2Circuit) rfl, ← List.map_drop]
  cases hd : π.drop w.length with
  | nil =>
      have hge : π.length ≤ w.length := List.drop_eq_nil_iff.mp hd
      simp [List.getElem?_eq_none hge, encodeWordList]
  | cons C rest =>
      have hlt : w.length < π.length := by
        by_contra hn
        have := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hn)
        rw [this] at hd; cases hd
      have hget : π[w.length]? = some C := by
        have := List.drop_eq_getElem_cons hlt
        rw [this] at hd; injection hd with heq
        rw [List.getElem?_eq_getElem hlt, heq]
      have hne : (pairWord (encodeB2Circuit C) (encodeWordList (rest.map encodeB2Circuit))).isEmpty =
          false := by
        have hpos : 0 < (pairWord (encodeB2Circuit C)
            (encodeWordList (rest.map encodeB2Circuit))).length := by
          rw [pairWord_length]; omega
        cases hp : pairWord (encodeB2Circuit C) (encodeWordList (rest.map encodeB2Circuit)) with
        | nil => rw [hp] at hpos; cases hpos
        | cons _ _ => rfl
      simp [hget, encodeWordList, hne, evalB2CircuitW_encode]

private theorem core_evalCircuitListOracleW :
    CorePolyTimeFn (fun z => [evalCircuitListOracleW (fstWord z) (sndWord z)]) := by
  have hloop := core_loopBits_bounded (stepFn := fun _ acc _ => sndWord acc) core_snd core_fst
    (core_snd_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (fstWord u).length) 1 1
    (fun _ => le_rfl)
    (fun u _ acc hle =>
      ⟨le_trans hle (le_trans (fstWord_length_le u) (by rw [Nat.one_mul, Nat.pow_one]; omega)),
       le_trans (sndWord_length_le acc) hle⟩)
  have hev := core_comp core_evalB2CircuitW (core_pair (core_fst_of hloop) core_snd)
  exact (core_iteBool (core_isNil_of hloop) (core_const [false]) hev).of_eq fun z => by
    unfold evalCircuitListOracleW
    simp only [fstWord_pairWord, sndWord_pairWord]
    cases ((sndWord z).foldl (fun a _ => sndWord a) (fstWord z)).isEmpty <;> rfl

/-- All binary words of length strictly less than `n₀`. -/
def allShortWords (n₀ : Nat) : List Word :=
  (List.range n₀).flatMap wordsOfLen

/-- Fixed-list membership check for patching a finite table below `n₀`. -/
def memFixedList : List Word → Word → Bool
  | [], _ => false
  | c :: cs, w => (w == c) || memFixedList cs w

private theorem memFixedList_eq_true_iff (ws : List Word) (w : Word) :
    memFixedList ws w = true ↔ w ∈ ws := by
  induction ws with
  | nil => simp [memFixedList]
  | cons c cs ih => simp [memFixedList, ih]

/-- Length check `w.length < n₀` by peeling at most `n₀` heads. -/
def isLenLt : Nat → Word → Bool
  | 0, _ => false
  | k + 1, w => w.isEmpty || isLenLt k w.tail

private theorem isLenLt_eq_decide : ∀ (n₀ : Nat) (w : Word),
    isLenLt n₀ w = decide (w.length < n₀)
  | 0, w => by simp [isLenLt]
  | k + 1, [] => by simp [isLenLt]
  | k + 1, _ :: ws => by
      simp only [isLenLt, List.isEmpty_cons, Bool.false_or, List.tail_cons, List.length_cons,
        isLenLt_eq_decide k ws]
      exact Bool.eq_iff_iff.mpr (by simp)

private theorem core_memFixedList (ws : List Word) :
    CorePolyTimeFn (fun w => [memFixedList ws w]) := by
  induction ws with
  | nil => exact core_const [false]
  | cons c cs ih =>
      exact (core_iteBool (core_eq core_id (core_const c)) (core_const [true]) ih).of_eq fun w => by
        simp only [memFixedList]
        cases w == c <;> rfl

private theorem core_isLenLt (n₀ : Nat) :
    CorePolyTimeFn (fun w => [isLenLt n₀ w]) := by
  induction n₀ with
  | zero => exact core_const [false]
  | succ k ih =>
      exact (core_iteBool core_isNil (core_const [true]) (core_comp ih core_tailW)).of_eq fun w => by
        simp only [isLenLt]
        cases w <;> rfl

/-- Pure word-level patched circuit oracle matching `patchOracle n₀ L (circuitOracle π)`. -/
def patchOracleW (L : Word → Bool) (n₀ : Nat) (πW w : Word) : Bool :=
  if isLenLt n₀ w then memFixedList ((allShortWords n₀).filter L) w
  else evalCircuitListOracleW πW w

/-- `patchOracleW L n₀ (encodeB2CircuitList π) w = patchOracle n₀ L (circuitOracle π) w`. -/
theorem patchOracleW_encode (L : Word → Bool) (n₀ : Nat) (π : List B2Circuit) (w : Word) :
    patchOracleW L n₀ (encodeB2CircuitList π) w = patchOracle n₀ L (circuitOracle π) w := by
  unfold patchOracleW patchOracle
  rw [isLenLt_eq_decide]
  by_cases hlt : w.length < n₀
  · simp only [hlt, decide_true, ↓reduceIte]
    have hmem : w ∈ allShortWords n₀ := by
      unfold allShortWords
      rw [List.mem_flatMap]
      exact ⟨w.length, List.mem_range.mpr hlt, (mem_wordsOfLen_iff w.length w).mpr rfl⟩
    exact Bool.eq_iff_iff.mpr (by
      rw [memFixedList_eq_true_iff, List.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hmem, h⟩⟩)
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, evalCircuitListOracleW_encode]

private theorem core_patchOracleW (L : Word → Bool) (n₀ : Nat) :
    CorePolyTimeFn (fun z => [patchOracleW L n₀ (fstWord z) (sndWord z)]) := by
  have hlt : CorePolyTimeFn (fun z => [isLenLt n₀ (sndWord z)]) :=
    core_comp (core_isLenLt n₀) core_snd
  have hmem : CorePolyTimeFn (fun z => [memFixedList ((allShortWords n₀).filter L) (sndWord z)]) :=
    core_comp (core_memFixedList ((allShortWords n₀).filter L)) core_snd
  exact (core_iteBool hlt hmem core_evalCircuitListOracleW).of_eq fun z => by
    unfold patchOracleW
    cases isLenLt n₀ (sndWord z) <;> rfl

/-- Canonical word encoding of one tape `(L, h, R)` reusing `HeytingFPBinaryBridge` symbols. -/
def encTapeW (t : BinaryMachine.TapeData) : Word :=
  pairWord (encSymList t.1) (pairWord (encSym t.2.1) (encSymList t.2.2))

/-- Canonical word encoding of a two-tape `OracleTapeMachine.Config`. -/
def encOTMCfg (c : OracleTapeMachine.Config) : Word :=
  pairWord (List.replicate c.1 true) (pairWord (encTapeW c.2.1) (encTapeW c.2.2))

/-- Extract the query word from an encoded tape `tW = encTapeW t`. -/
def extractTapeWordW (tW : Word) : Word :=
  let hr := fstWord (sndWord tW) ++ sndWord (sndWord tW)
  (sndWord (hr.foldl (fun a b => readPrefixStep b a hr) (pairWord hr []))).reverse

private theorem foldl_readPrefixStep_nil_bfnw (xs revOut u : Word) :
    xs.foldl (fun a b => readPrefixStep b a u) (pairWord [] revOut) = pairWord [] revOut := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
      simp only [List.foldl_cons, readPrefixStep, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
      exact ih

private theorem foldl_readPrefixStep_enc_bfnw :
    ∀ (s0 : List BinaryMachine.Symbol) (xs0 revOut0 u0 : Word),
      s0.length ≤ xs0.length →
      xs0.foldl (fun a b => readPrefixStep b a u0) (pairWord (encSymList s0) revOut0) =
        pairWord [] ((readTapePrefix s0).reverse ++ revOut0) := by
  intro s0
  induction s0 with
  | nil =>
      intro xs0 revOut0 u0 _
      simpa [encSymList, readTapePrefix] using foldl_readPrefixStep_nil_bfnw xs0 revOut0 u0
  | cons a ss ih =>
      intro xs0 revOut0 u0 hlen
      cases xs0 with
      | nil => simp at hlen
      | cons _ xs =>
          cases a with
          | none =>
              have hst : ∀ c, readPrefixStep c (pairWord (encSymList (none :: ss)) revOut0) u0 =
                  pairWord [] revOut0 := fun _ => by simp [encSymList, encSym, readPrefixStep]
              rw [List.foldl_cons, hst]
              simpa [readTapePrefix] using foldl_readPrefixStep_nil_bfnw xs revOut0 u0
          | some b =>
              have hstep' : ∀ c, readPrefixStep c (pairWord (encSymList (some b :: ss)) revOut0) u0 =
                  pairWord (encSymList ss) (b :: revOut0) := by
                intro c; cases b <;> simp [encSymList, encSym, readPrefixStep]
              rw [List.foldl_cons, hstep']
              rw [ih xs (b :: revOut0) u0 (by simp only [List.length_cons] at hlen; omega)]
              simp [readTapePrefix, List.reverse_cons, List.append_assoc]

private theorem readTapePrefix_eq_readQuery :
    ∀ ss : List BinaryMachine.Symbol, readTapePrefix ss = OracleTapeMachine.readQuery ss
  | [] => rfl
  | none :: _ => rfl
  | some b :: ss => congrArg (b :: ·) (readTapePrefix_eq_readQuery ss)

private theorem extractTapeWordW_enc (t : BinaryMachine.TapeData) :
    extractTapeWordW (encTapeW t) = OracleTapeMachine.queryWord t := by
  unfold extractTapeWordW encTapeW OracleTapeMachine.queryWord
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hst : encSym t.2.1 ++ encSymList t.2.2 = encSymList (t.2.1 :: t.2.2) := rfl
  rw [hst]
  have hlen : (t.2.1 :: t.2.2).length ≤ (encSymList (t.2.1 :: t.2.2)).length := by
    rw [encSymList_length]; omega
  rw [foldl_readPrefixStep_enc_bfnw
    (t.2.1 :: t.2.2) (encSymList (t.2.1 :: t.2.2)) [] (encSymList (t.2.1 :: t.2.2)) hlen]
  simp [readTapePrefix_eq_readQuery]

/-- Execute one instruction of a fixed `OracleTapeMachine.Program` on encoded config `cfgW`. -/
def otmApplyInstrW (progLen : Nat) (ins : OracleTapeMachine.Instruction)
    (O : Word → Word → Bool) (πW cfgW : Word) : Word :=
  let tapesW := sndWord cfgW
  let wTapeW := fstWord tapesW
  let qTapeW := sndWord tapesW
  if ins.2.2 = 0 then cfgW
  else if ins.2.2 = 11 then
    if ins.1 < progLen ∧ ins.2.1 < progLen then
      let qWord := extractTapeWordW qTapeW
      pairWord (if O πW qWord then List.replicate ins.2.1 true else List.replicate ins.1 true) tapesW
    else cfgW
  else if ins.1 < progLen then
    let q' := List.replicate ins.1 true
    if ins.2.2 = 1 then pairWord q' (pairWord (leftTapeW wTapeW) qTapeW)
    else if ins.2.2 = 2 then pairWord q' (pairWord (rightTapeW wTapeW) qTapeW)
    else if ins.2.2 = 3 then pairWord q' (pairWord (writeTapeW none wTapeW) qTapeW)
    else if ins.2.2 = 4 then pairWord q' (pairWord (writeTapeW (some false) wTapeW) qTapeW)
    else if ins.2.2 = 5 then pairWord q' (pairWord (writeTapeW (some true) wTapeW) qTapeW)
    else if ins.2.2 = 6 then pairWord q' (pairWord wTapeW (leftTapeW qTapeW))
    else if ins.2.2 = 7 then pairWord q' (pairWord wTapeW (rightTapeW qTapeW))
    else if ins.2.2 = 8 then pairWord q' (pairWord wTapeW (writeTapeW none qTapeW))
    else if ins.2.2 = 9 then pairWord q' (pairWord wTapeW (writeTapeW (some false) qTapeW))
    else if ins.2.2 = 10 then pairWord q' (pairWord wTapeW (writeTapeW (some true) qTapeW))
    else cfgW
  else cfgW

/-- Dispatch one 9-column state row of a fixed `OracleTapeMachine.Program` on `(wHead, qHead)`. -/
def otmDispatchRowW (progLen : Nat) (row : List OracleTapeMachine.Instruction)
    (O : Word → Word → Bool) (πW cfgW : Word) : Word :=
  let tapesW := sndWord cfgW
  let wHead := fstWord (sndWord (fstWord tapesW))
  let qHead := fstWord (sndWord (sndWord tapesW))
  let applyIdx (idx : Nat) : Word :=
    match row[idx]? with
    | none => cfgW
    | some ins => otmApplyInstrW progLen ins O πW cfgW
  if wHead == encSym none then
    if qHead == encSym none then applyIdx 0
    else if qHead == encSym (some false) then applyIdx 1
    else if qHead == encSym (some true) then applyIdx 2
    else cfgW
  else if wHead == encSym (some false) then
    if qHead == encSym none then applyIdx 3
    else if qHead == encSym (some false) then applyIdx 4
    else if qHead == encSym (some true) then applyIdx 5
    else cfgW
  else if wHead == encSym (some true) then
    if qHead == encSym none then applyIdx 6
    else if qHead == encSym (some false) then applyIdx 7
    else if qHead == encSym (some true) then applyIdx 8
    else cfgW
  else cfgW

/-- Dispatch all rows of a fixed `OracleTapeMachine.Program` by finite case split on state `q`. -/
def otmStepRowsW (progLen : Nat) :
    Nat → List (List OracleTapeMachine.Instruction) → (Word → Word → Bool) → Word → Word → Word
  | _, [], _, _, cfgW => cfgW
  | q, row :: rows, O, πW, cfgW =>
      if fstWord cfgW == List.replicate q true then otmDispatchRowW progLen row O πW cfgW
      else otmStepRowsW progLen (q + 1) rows O πW cfgW

/-- One absorbing simulation step of a fixed `OracleTapeMachine.Program` on encoded config `cfgW`. -/
def otmStepW (prog : OracleTapeMachine.Program) (O : Word → Word → Bool) (πW cfgW : Word) : Word :=
  otmStepRowsW prog.length 0 prog O πW cfgW

private theorem otmApplyInstrW_enc (prog : OracleTapeMachine.Program)
    (ins : OracleTapeMachine.Instruction) (O : Word → Word → Bool) (πW : Word)
    (c : OracleTapeMachine.Config) (hl : OracleTapeMachine.lookup prog c = some ins) :
    otmApplyInstrW prog.length ins O πW (encOTMCfg c) =
      match OracleTapeMachine.machine prog c with
      | .halt _ => encOTMCfg c
      | .step d => encOTMCfg d
      | .query q next => encOTMCfg (next (O πW q)) := by
  unfold otmApplyInstrW OracleTapeMachine.machine
  rw [hl]
  simp only [encOTMCfg, sndWord_pairWord, fstWord_pairWord]
  by_cases h0 : ins.2.2 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases h11 : ins.2.2 = 11
    · simp only [h11, ↓reduceIte]
      by_cases hv : ins.1 < prog.length ∧ ins.2.1 < prog.length
      · simp only [hv, and_self, ↓reduceIte, extractTapeWordW_enc]
        cases O πW (OracleTapeMachine.queryWord c.2.2) <;> rfl
      · simp [hv]
    · simp only [h11, ↓reduceIte]
      by_cases hlt : ins.1 < prog.length
      · simp only [hlt, ↓reduceIte]
        have hcases : ins.2.2 = 1 ∨ ins.2.2 = 2 ∨ ins.2.2 = 3 ∨ ins.2.2 = 4 ∨ ins.2.2 = 5 ∨
            ins.2.2 = 6 ∨ ins.2.2 = 7 ∨ ins.2.2 = 8 ∨ ins.2.2 = 9 ∨ ins.2.2 = 10 ∨
            (ins.2.2 ≠ 1 ∧ ins.2.2 ≠ 2 ∧ ins.2.2 ≠ 3 ∧ ins.2.2 ≠ 4 ∧ ins.2.2 ≠ 5 ∧
             ins.2.2 ≠ 6 ∧ ins.2.2 ≠ 7 ∧ ins.2.2 ≠ 8 ∧ ins.2.2 ≠ 9 ∧ ins.2.2 ≠ 10) := by omega
        rcases hcases with h | h | h | h | h | h | h | h | h | h | h
        · simp [h, OracleTapeMachine.ordinary, BinaryMachine.action, encTapeW, leftTapeW_enc]
        · simp [h, OracleTapeMachine.ordinary, BinaryMachine.action, encTapeW, rightTapeW_enc]
        · simp [h, OracleTapeMachine.ordinary, BinaryMachine.action, encTapeW, writeTapeW_enc]
        · simp [h, OracleTapeMachine.ordinary, BinaryMachine.action, encTapeW, writeTapeW_enc]
        · simp [h, OracleTapeMachine.ordinary, BinaryMachine.action, encTapeW, writeTapeW_enc]
        · simp [h, OracleTapeMachine.ordinary, BinaryMachine.action, encTapeW, leftTapeW_enc]
        · simp [h, OracleTapeMachine.ordinary, BinaryMachine.action, encTapeW, rightTapeW_enc]
        · simp [h, OracleTapeMachine.ordinary, BinaryMachine.action, encTapeW, writeTapeW_enc]
        · simp [h, OracleTapeMachine.ordinary, BinaryMachine.action, encTapeW, writeTapeW_enc]
        · simp [h, OracleTapeMachine.ordinary, BinaryMachine.action, encTapeW, writeTapeW_enc]
        · have hord : OracleTapeMachine.ordinary ins.2.2 c.2 = none := by
            unfold OracleTapeMachine.ordinary
            split_ifs with hle5
            · have ha : BinaryMachine.action ins.2.2 c.2.1 = none := by
                unfold BinaryMachine.action; split_ifs <;> omega
              simp [ha]
            · have ha : BinaryMachine.action (ins.2.2 - 5) c.2.2 = none := by
                unfold BinaryMachine.action; split_ifs <;> first | omega | rfl
              simp [ha]
          simp [h, hord]
      · simp [hlt]

private theorem otmDispatchCell_enc (prog : OracleTapeMachine.Program)
    (row : List OracleTapeMachine.Instruction) (O : Word → Word → Bool) (πW : Word)
    (c : OracleTapeMachine.Config) (idx : Nat)
    (hl_eq : OracleTapeMachine.lookup prog c = row[idx]?) :
    (match row[idx]? with
      | none => encOTMCfg c
      | some ins => otmApplyInstrW prog.length ins O πW (encOTMCfg c)) =
      match OracleTapeMachine.machine prog c with
      | .halt _ => encOTMCfg c
      | .step d => encOTMCfg d
      | .query q next => encOTMCfg (next (O πW q)) := by
  cases hcell : row[idx]? with
  | none =>
      have hl : OracleTapeMachine.lookup prog c = none := by simpa [hcell] using hl_eq
      simp [OracleTapeMachine.machine, hl]
  | some ins =>
      have hl : OracleTapeMachine.lookup prog c = some ins := by simpa [hcell] using hl_eq
      exact otmApplyInstrW_enc prog ins O πW c hl

private theorem otmStepRowsW_enc (prog : OracleTapeMachine.Program) (O : Word → Word → Bool)
    (πW : Word) (c : OracleTapeMachine.Config) :
    ∀ (base : Nat) (rows : List (List OracleTapeMachine.Instruction)),
      (∀ i, rows[i]? = prog[base + i]?) →
      base ≤ c.1 →
      otmStepRowsW prog.length base rows O πW (encOTMCfg c) =
        match OracleTapeMachine.machine prog c with
        | .halt _ => encOTMCfg c
        | .step d => encOTMCfg d
        | .query q next => encOTMCfg (next (O πW q)) := by
  intro base rows
  induction rows generalizing base with
  | nil =>
      intro hget hle
      have hnone : prog[c.1]? = none := by
        have h := hget (c.1 - base)
        rw [Nat.add_sub_cancel' hle] at h
        simpa using h.symm
      have hl : OracleTapeMachine.lookup prog c = none := by
        unfold OracleTapeMachine.lookup; rw [hnone]; rfl
      simp [otmStepRowsW, OracleTapeMachine.machine, hl]
  | cons row rows ih =>
      intro hget hle
      unfold otmStepRowsW
      have hfst : fstWord (encOTMCfg c) = List.replicate c.1 true := fstWord_pairWord _ _
      rw [hfst]
      by_cases heq : c.1 = base
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        have hrow : prog[c.1]? = some row := by
          have h := hget 0
          simpa using h.symm
        have hl_eq : OracleTapeMachine.lookup prog c =
            row[3 * Encodable.encode c.2.1.2.1 + Encodable.encode c.2.2.2.1]? := by
          unfold OracleTapeMachine.lookup; rw [hrow]; rfl
        have hrow_disp : otmDispatchRowW prog.length row O πW (encOTMCfg c) =
            match row[3 * Encodable.encode c.2.1.2.1 + Encodable.encode c.2.2.2.1]? with
            | none => encOTMCfg c
            | some ins => otmApplyInstrW prog.length ins O πW (encOTMCfg c) := by
          unfold otmDispatchRowW
          simp only [encOTMCfg, sndWord_pairWord, fstWord_pairWord, encTapeW]
          cases c.2.1.2.1 with
          | none =>
              cases c.2.2.2.1 with
              | none => rfl
              | some b => cases b <;> rfl
          | some b₁ =>
              cases b₁ <;> cases c.2.2.2.1 with
              | none => rfl
              | some b₂ => cases b₂ <;> rfl
        rw [hrow_disp]
        exact otmDispatchCell_enc prog row O πW c _ hl_eq
      · have hne : (List.replicate c.1 true == List.replicate base true) = false := by
          rw [beq_eq_false_iff_ne]
          intro he
          have := congrArg List.length he
          simp only [List.length_replicate] at this
          exact heq this
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ih (base + 1) (fun i => by
          have := hget (i + 1)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this) (by omega)

/-- `otmStepW` commutes identically with one step of `OracleTapeMachine.run`. -/
theorem otmStepW_enc (prog : OracleTapeMachine.Program) (O : Word → Word → Bool) (πW : Word)
    (c : OracleTapeMachine.Config) :
    otmStepW prog O πW (encOTMCfg c) = encOTMCfg (OracleTapeMachine.run prog (O πW) 1 c) := by
  unfold otmStepW
  rw [otmStepRowsW_enc prog O πW c 0 prog (fun i => by simp) (Nat.zero_le _)]
  simp only [OracleTapeMachine.run]
  cases OracleTapeMachine.machine prog c <;> rfl

/-- Check whether an encoded `OracleTapeMachine.Config` is in an explicit halt state (`op = 0`)
with `some true` under the work-tape head. -/
def otmHaltedTrueRowW (row : List OracleTapeMachine.Instruction) (cfgW : Word) : Bool :=
  let tapesW := sndWord cfgW
  let wHead := fstWord (sndWord (fstWord tapesW))
  let qHead := fstWord (sndWord (sndWord tapesW))
  let isHalt (idx : Nat) : Bool :=
    match row[idx]? with
    | some ins => ins.2.2 == 0
    | none => false
  if wHead == encSym (some true) then
    if qHead == encSym none then isHalt 6
    else if qHead == encSym (some false) then isHalt 7
    else if qHead == encSym (some true) then isHalt 8
    else false
  else false

/-- Check whether an encoded `OracleTapeMachine.Config` halts with `some true` for fixed `prog`. -/
def otmHaltedTrueRowsW : Nat → List (List OracleTapeMachine.Instruction) → Word → Bool
  | _, [], _ => false
  | q, row :: rows, cfgW =>
      if fstWord cfgW == List.replicate q true then otmHaltedTrueRowW row cfgW
      else otmHaltedTrueRowsW (q + 1) rows cfgW

/-- Pure word-level halting-acceptance check matching `OracleFuel.output == some true`. -/
def otmHaltedTrueW (prog : OracleTapeMachine.Program) (cfgW : Word) : Bool :=
  otmHaltedTrueRowsW 0 prog cfgW

private theorem otmHaltedTrueRowsW_enc (prog : OracleTapeMachine.Program)
    (c : OracleTapeMachine.Config) :
    ∀ (base : Nat) (rows : List (List OracleTapeMachine.Instruction)),
      (∀ i, rows[i]? = prog[base + i]?) →
      base ≤ c.1 →
      otmHaltedTrueRowsW base rows (encOTMCfg c) =
        (OracleFuel.output (OracleTapeMachine.machine prog) c == some true) := by
  intro base rows
  induction rows generalizing base with
  | nil =>
      intro hget hle
      have hnone : prog[c.1]? = none := by
        have h := hget (c.1 - base)
        rw [Nat.add_sub_cancel' hle] at h
        simpa using h.symm
      have hl : OracleTapeMachine.lookup prog c = none := by
        unfold OracleTapeMachine.lookup; rw [hnone]; rfl
      simp [otmHaltedTrueRowsW, OracleFuel.output, OracleTapeMachine.machine, hl]
  | cons row rows ih =>
      intro hget hle
      unfold otmHaltedTrueRowsW
      have hfst : fstWord (encOTMCfg c) = List.replicate c.1 true := fstWord_pairWord _ _
      rw [hfst]
      by_cases heq : c.1 = base
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        have hrow : prog[c.1]? = some row := by
          have h := hget 0; simpa using h.symm
        have hrow_eq : otmHaltedTrueRowW row (encOTMCfg c) =
            if c.2.1.2.1 = some true then
              match row[3 * Encodable.encode c.2.1.2.1 + Encodable.encode c.2.2.2.1]? with
              | some ins => ins.2.2 == 0
              | none => false
            else false := by
          unfold otmHaltedTrueRowW
          simp only [encOTMCfg, sndWord_pairWord, fstWord_pairWord, encTapeW]
          cases c.2.1.2.1 with
          | none => rfl
          | some b₁ =>
              cases b₁ with
              | false => rfl
              | true =>
                  cases c.2.2.2.1 with
                  | none => rfl
                  | some b₂ => cases b₂ <;> rfl
        rw [hrow_eq]
        unfold OracleFuel.output OracleTapeMachine.machine OracleTapeMachine.lookup
        rw [hrow]
        simp only [Option.bind_some]
        cases hcell : row[3 * Encodable.encode c.2.1.2.1 + Encodable.encode c.2.2.2.1]? with
        | none => cases c.2.1.2.1 <;> simp
        | some ins =>
            by_cases h0 : ins.2.2 = 0
            · simp only [h0, beq_self_eq_true, ↓reduceIte]
              cases c.2.1.2.1 with
              | none => rfl
              | some b => cases b <;> rfl
            · simp only [h0, beq_false_of_ne h0, ↓reduceIte, ite_self]
              split_ifs
              · rfl
              · rfl
              · cases OracleTapeMachine.ordinary ins.2.2 c.2 <;> rfl
              · rfl
      · have hne : (List.replicate c.1 true == List.replicate base true) = false := by
          rw [beq_eq_false_iff_ne]
          intro he
          have := congrArg List.length he
          simp only [List.length_replicate] at this
          exact heq this
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ih (base + 1) (fun i => by
          have := hget (i + 1)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this) (by omega)

/-- `otmHaltedTrueW prog (encOTMCfg c)` matches `OracleFuel.output (machine prog) c == some true`. -/
theorem otmHaltedTrueW_enc (prog : OracleTapeMachine.Program) (c : OracleTapeMachine.Config) :
    otmHaltedTrueW prog (encOTMCfg c) =
      (OracleFuel.output (OracleTapeMachine.machine prog) c == some true) :=
  otmHaltedTrueRowsW_enc prog c 0 prog (fun _ => by simp) (Nat.zero_le _)

private theorem core_otmApplyInstrW (progLen : Nat) (ins : OracleTapeMachine.Instruction)
    {O : Word → Word → Bool}
    (hO : CorePolyTimeFn (fun z => [O (fstWord z) (sndWord z)])) :
    CorePolyTimeFn (fun z => otmApplyInstrW progLen ins O (fstWord z) (sndWord z)) := by
  have hπ := core_fst
  have hcfg := core_snd
  have htapes := core_snd_of hcfg
  have hw := core_fst_of htapes
  have hq := core_snd_of htapes
  by_cases h0 : ins.2.2 = 0
  · exact hcfg.of_eq fun z => by simp [otmApplyInstrW, h0]
  · by_cases h11 : ins.2.2 = 11
    · by_cases hv : ins.1 < progLen ∧ ins.2.1 < progLen
      · have hqhr := core_append (core_fst_of (core_snd_of hq)) (core_snd_of (core_snd_of hq))
        have hqword := core_comp core_extractTapeWord hqhr
        have hans : CorePolyTimeFn (fun z =>
            [O (fstWord z) (extractTapeWordW (sndWord (sndWord (sndWord z))))]) :=
          (core_comp hO (core_pair hπ hqword)).of_eq fun z => by
            simp [extractTapeWordW]
        exact (core_pair
          (core_iteBool hans (core_const (List.replicate ins.2.1 true))
            (core_const (List.replicate ins.1 true)))
          htapes).of_eq fun z => by
            simp only [otmApplyInstrW, h0, h11, hv, and_self, ↓reduceIte]
            cases O (fstWord z) (extractTapeWordW (sndWord (sndWord (sndWord z)))) <;> rfl
      · exact hcfg.of_eq fun z => by simp [otmApplyInstrW, h0, h11, hv]
    · by_cases hlt : ins.1 < progLen
      · have hcases : ins.2.2 = 1 ∨ ins.2.2 = 2 ∨ ins.2.2 = 3 ∨ ins.2.2 = 4 ∨ ins.2.2 = 5 ∨
            ins.2.2 = 6 ∨ ins.2.2 = 7 ∨ ins.2.2 = 8 ∨ ins.2.2 = 9 ∨ ins.2.2 = 10 ∨
            (ins.2.2 ≠ 1 ∧ ins.2.2 ≠ 2 ∧ ins.2.2 ≠ 3 ∧ ins.2.2 ≠ 4 ∧ ins.2.2 ≠ 5 ∧
             ins.2.2 ≠ 6 ∧ ins.2.2 ≠ 7 ∧ ins.2.2 ≠ 8 ∧ ins.2.2 ≠ 9 ∧ ins.2.2 ≠ 10) := by omega
        rcases hcases with h | h | h | h | h | h | h | h | h | h | h
        · exact (core_pair (core_const (List.replicate ins.1 true))
            (core_pair (core_comp core_leftTapeW hw) hq)).of_eq fun _ => by
              simp [otmApplyInstrW, h0, h11, hlt, h]
        · exact (core_pair (core_const (List.replicate ins.1 true))
            (core_pair (core_comp core_rightTapeW hw) hq)).of_eq fun _ => by
              simp [otmApplyInstrW, h0, h11, hlt, h]
        · exact (core_pair (core_const (List.replicate ins.1 true))
            (core_pair (core_comp (core_writeTapeW none) hw) hq)).of_eq fun _ => by
              simp [otmApplyInstrW, h0, h11, hlt, h]
        · exact (core_pair (core_const (List.replicate ins.1 true))
            (core_pair (core_comp (core_writeTapeW (some false)) hw) hq)).of_eq fun _ => by
              simp [otmApplyInstrW, h0, h11, hlt, h]
        · exact (core_pair (core_const (List.replicate ins.1 true))
            (core_pair (core_comp (core_writeTapeW (some true)) hw) hq)).of_eq fun _ => by
              simp [otmApplyInstrW, h0, h11, hlt, h]
        · exact (core_pair (core_const (List.replicate ins.1 true))
            (core_pair hw (core_comp core_leftTapeW hq))).of_eq fun _ => by
              simp [otmApplyInstrW, h0, h11, hlt, h]
        · exact (core_pair (core_const (List.replicate ins.1 true))
            (core_pair hw (core_comp core_rightTapeW hq))).of_eq fun _ => by
              simp [otmApplyInstrW, h0, h11, hlt, h]
        · exact (core_pair (core_const (List.replicate ins.1 true))
            (core_pair hw (core_comp (core_writeTapeW none) hq))).of_eq fun _ => by
              simp [otmApplyInstrW, h0, h11, hlt, h]
        · exact (core_pair (core_const (List.replicate ins.1 true))
            (core_pair hw (core_comp (core_writeTapeW (some false)) hq))).of_eq fun _ => by
              simp [otmApplyInstrW, h0, h11, hlt, h]
        · exact (core_pair (core_const (List.replicate ins.1 true))
            (core_pair hw (core_comp (core_writeTapeW (some true)) hq))).of_eq fun _ => by
              simp [otmApplyInstrW, h0, h11, hlt, h]
        · exact hcfg.of_eq fun _ => by simp [otmApplyInstrW, h0, h11, hlt, h]
      · exact hcfg.of_eq fun _ => by simp [otmApplyInstrW, h0, h11, hlt]

private theorem core_otmDispatchRowW (progLen : Nat) (row : List OracleTapeMachine.Instruction)
    {O : Word → Word → Bool}
    (hO : CorePolyTimeFn (fun z => [O (fstWord z) (sndWord z)])) :
    CorePolyTimeFn (fun z => otmDispatchRowW progLen row O (fstWord z) (sndWord z)) := by
  have htapes := core_snd_of core_snd
  have hwH := core_fst_of (core_snd_of (core_fst_of htapes))
  have hqH := core_fst_of (core_snd_of (core_snd_of htapes))
  have hcell : ∀ idx : Nat, CorePolyTimeFn (fun z =>
      match row[idx]? with | none => sndWord z | some ins => otmApplyInstrW progLen ins O (fstWord z) (sndWord z)) := by
    intro idx
    cases h : row[idx]? with
    | none => exact core_snd
    | some ins => exact core_otmApplyInstrW progLen ins hO
  have branch : ∀ i0 i1 i2 : Nat, CorePolyTimeFn (fun z =>
      if fstWord (sndWord (sndWord (sndWord (sndWord z)))) == encSym none then
        match row[i0]? with | none => sndWord z | some ins => otmApplyInstrW progLen ins O (fstWord z) (sndWord z)
      else if fstWord (sndWord (sndWord (sndWord (sndWord z)))) == encSym (some false) then
        match row[i1]? with | none => sndWord z | some ins => otmApplyInstrW progLen ins O (fstWord z) (sndWord z)
      else if fstWord (sndWord (sndWord (sndWord (sndWord z)))) == encSym (some true) then
        match row[i2]? with | none => sndWord z | some ins => otmApplyInstrW progLen ins O (fstWord z) (sndWord z)
      else sndWord z) := fun i0 i1 i2 =>
    core_iteBool (core_eq hqH (core_const (encSym none))) (hcell i0)
      (core_iteBool (core_eq hqH (core_const (encSym (some false)))) (hcell i1)
        (core_iteBool (core_eq hqH (core_const (encSym (some true)))) (hcell i2) core_snd))
  exact (core_iteBool (core_eq hwH (core_const (encSym none))) (branch 0 1 2)
    (core_iteBool (core_eq hwH (core_const (encSym (some false)))) (branch 3 4 5)
      (core_iteBool (core_eq hwH (core_const (encSym (some true)))) (branch 6 7 8)
        core_snd))).of_eq fun _ => rfl

private theorem core_otmStepW (prog : OracleTapeMachine.Program) {O : Word → Word → Bool}
    (hO : CorePolyTimeFn (fun z => [O (fstWord z) (sndWord z)])) :
    CorePolyTimeFn (fun z => otmStepW prog O (fstWord z) (sndWord z)) := by
  have haux : ∀ (base : Nat) (rows : List (List OracleTapeMachine.Instruction)),
      CorePolyTimeFn (fun z => otmStepRowsW prog.length base rows O (fstWord z) (sndWord z)) := by
    intro base rows
    induction rows generalizing base with
    | nil => exact core_snd
    | cons row rows ih =>
        exact (core_iteBool (core_eq (core_fst_of core_snd) (core_const (List.replicate base true)))
          (core_otmDispatchRowW prog.length row hO) (ih (base + 1))).of_eq fun _ => rfl
  exact haux 0 prog

private theorem core_otmHaltedTrueW (prog : OracleTapeMachine.Program) :
    CorePolyTimeFn (fun cfgW => [otmHaltedTrueW prog cfgW]) := by
  have hrow : ∀ (row : List OracleTapeMachine.Instruction),
      CorePolyTimeFn (fun cfgW => [otmHaltedTrueRowW row cfgW]) := by
    intro row
    have htapes := core_snd
    have hwH := core_fst_of (core_snd_of (core_fst_of htapes))
    have hqH := core_fst_of (core_snd_of (core_snd_of htapes))
    let isH (idx : Nat) : Bool := match row[idx]? with | some ins => ins.2.2 == 0 | none => false
    exact (core_iteBool (core_eq hwH (core_const (encSym (some true))))
      (core_iteBool (core_eq hqH (core_const (encSym none))) (core_const [isH 6])
        (core_iteBool (core_eq hqH (core_const (encSym (some false)))) (core_const [isH 7])
          (core_iteBool (core_eq hqH (core_const (encSym (some true)))) (core_const [isH 8])
            (core_const [false]))))
      (core_const [false])).of_eq fun cfgW => by
        unfold otmHaltedTrueRowW; dsimp only [isH]; split_ifs <;> rfl
  have haux : ∀ (base : Nat) (rows : List (List OracleTapeMachine.Instruction)),
      CorePolyTimeFn (fun cfgW => [otmHaltedTrueRowsW base rows cfgW]) := by
    intro base rows
    induction rows generalizing base with
    | nil => exact core_const [false]
    | cons row rows ih =>
        exact (core_iteBool (core_eq core_fst (core_const (List.replicate base true)))
          (hrow row) (ih (base + 1))).of_eq fun cfgW => by
            dsimp only [otmHaltedTrueRowsW]
            cases (fstWord cfgW == List.replicate base true) <;> rfl
  exact haux 0 prog

private theorem otm_run_add (prog : OracleTapeMachine.Program) (O : Word → Bool) :
    ∀ (m k : Nat) (c : OracleTapeMachine.Config),
      OracleTapeMachine.run prog O (m + k) c =
        OracleTapeMachine.run prog O k (OracleTapeMachine.run prog O m c)
  | 0, k, c => by simp [OracleTapeMachine.run]
  | m + 1, k, c => by
      rw [show m + 1 + k = (m + k) + 1 by omega]
      cases hm : OracleTapeMachine.machine prog c with
      | halt _ =>
          have hst : ∀ j, OracleTapeMachine.run prog O j c = c := by
            intro j; cases j with | zero => rfl | succ j' => simp [OracleTapeMachine.run, hm]
          simp only [OracleTapeMachine.run, hm, hst k]
      | step d =>
          simp only [OracleTapeMachine.run, hm]
          exact otm_run_add prog O m k d
      | query q next =>
          simp only [OracleTapeMachine.run, hm]
          exact otm_run_add prog O m k (next (O q))

private def tapeCellTotal (t : BinaryMachine.TapeData) : Nat :=
  t.1.length + t.2.2.length

private theorem tapeCellTotal_action {op : Nat} {t u : BinaryMachine.TapeData}
    (h : BinaryMachine.action op t = some u) : tapeCellTotal u ≤ tapeCellTotal t + 1 := by
  unfold BinaryMachine.action at h
  split_ifs at h
  · cases Option.some.inj h
    rcases t with ⟨l, hd, r⟩; cases l <;> (simp [tapeCellTotal, BinaryMachine.left]; try omega)
  · cases Option.some.inj h
    rcases t with ⟨l, hd, r⟩; cases r <;> (simp [tapeCellTotal, BinaryMachine.right]; try omega)
  · cases Option.some.inj h; simp [tapeCellTotal, BinaryMachine.write]
  · cases Option.some.inj h; simp [tapeCellTotal, BinaryMachine.write]
  · cases Option.some.inj h; simp [tapeCellTotal, BinaryMachine.write]

private theorem otm_run_state_and_size (prog : OracleTapeMachine.Program) (O : Word → Bool)
    (c : OracleTapeMachine.Config) (hc : c.1 ≤ prog.length) :
    ∀ m : Nat,
      let d := OracleTapeMachine.run prog O m c
      d.1 ≤ prog.length ∧
      tapeCellTotal d.2.1 + tapeCellTotal d.2.2 ≤ tapeCellTotal c.2.1 + tapeCellTotal c.2.2 + m := by
  intro m
  induction m generalizing c with
  | zero => exact ⟨hc, Nat.le_refl _⟩
  | succ m ih =>
      dsimp only [OracleTapeMachine.run]
      have hfc := OracleTapeMachine.machine_finite_control prog c
      cases hm : OracleTapeMachine.machine prog c with
      | halt _ => exact ⟨hc, Nat.le_add_right _ _⟩
      | step d =>
          simp only [hm] at hfc
          have hsz : tapeCellTotal d.2.1 + tapeCellTotal d.2.2 ≤
              tapeCellTotal c.2.1 + tapeCellTotal c.2.2 + 1 := by
            unfold OracleTapeMachine.machine at hm
            cases hl : OracleTapeMachine.lookup prog c with
            | none => simp [hl] at hm
            | some ins =>
                simp only [hl] at hm
                split_ifs at hm with h0 h11 hv hlt
                cases hord : OracleTapeMachine.ordinary ins.2.2 c.2 with
                | none => simp [hord] at hm
                | some t' =>
                    simp only [hord] at hm
                    injection hm with hd_eq
                    subst hd_eq
                    unfold OracleTapeMachine.ordinary at hord
                    split_ifs at hord with hle5
                    · obtain ⟨u, hu, heq⟩ := Option.map_eq_some_iff.mp hord
                      cases heq; have hact := tapeCellTotal_action hu; dsimp only; omega
                    · obtain ⟨u, hu, heq⟩ := Option.map_eq_some_iff.mp hord
                      cases heq; have hact := tapeCellTotal_action hu; dsimp only; omega
          have ⟨h1, h2⟩ := ih d (Nat.le_of_lt hfc)
          dsimp only at h1 h2 ⊢
          exact ⟨h1, by omega⟩
      | query q next =>
          simp only [hm] at hfc
          have hsame : (next (O q)).2 = c.2 := by
            unfold OracleTapeMachine.machine at hm
            cases hl : OracleTapeMachine.lookup prog c with
            | none => simp [hl] at hm
            | some ins =>
                simp only [hl] at hm
                split_ifs at hm with h0 h11 hv
                · injection hm with _ hnx; subst hnx; rfl
                · cases hord : OracleTapeMachine.ordinary ins.2.2 c.2 <;> simp [hord] at hm
          have ⟨h1, h2⟩ := ih (next (O q)) (Nat.le_of_lt (hfc (O q)))
          dsimp only at h1 h2 ⊢
          rw [hsame] at h2
          exact ⟨h1, by omega⟩

private theorem encOTMCfg_length_le (c : OracleTapeMachine.Config) :
    (encOTMCfg c).length ≤
      2 * c.1 + 8 * (tapeCellTotal c.2.1 + tapeCellTotal c.2.2) + 40 := by
  simp only [encOTMCfg, encTapeW, tapeCellTotal, pairWord_length, List.length_replicate,
    encSymList_length, encSym_length]
  omega

/-- Pure functional `CorePolyTimeFn` simulation of a fixed two-tape `OracleTapeMachine.Program`
running for `ct * (|bmTuple2 x r| + 2) ^ kt` transitions against `patchOracleW L n₀ πW`, on
3-tuple input `pkt = bmTuple3 x πW r`. -/
theorem core_otmSimPatchedCircuitOracle (prog : OracleTapeMachine.Program)
    (L : Word → Bool) (n₀ ct kt : Nat) :
    CorePolyTimeFn (fun pkt =>
      let x := fstWord pkt
      let πW := fstWord (sndWord pkt)
      let r := sndWord (sndWord pkt)
      let xr := bmTuple2 x r
      [OracleTapeMachine.evaluate prog (patchOracleW L n₀ πW) xr
        (ct * (xr.length + 2) ^ kt) == some true]) := by
  let O := patchOracleW L n₀
  have hO := core_patchOracleW L n₀
  have hx := core_fst
  have hπ := core_fst_of core_snd
  have hr := core_snd_of core_snd
  have hxr : CorePolyTimeFn (fun pkt => bmTuple2 (fstWord pkt) (sndWord (sndWord pkt))) :=
    core_pair hx hr
  have hxr2 : CorePolyTimeFn (fun pkt => true :: bmTuple2 (fstWord pkt) (sndWord (sndWord pkt))) :=
    core_consBit_of hxr true
  have hbud_raw := core_polyBudget_of (core_const (List.replicate (ct * 2 ^ kt) true)) hxr kt
  -- Exact budget `ct * (|xr| + 2) ^ kt` via `core_polyBudget_of` on `true :: xr` (length `|xr| + 1`):
  -- note `((true :: xr).length + 1) = xr.length + 2`!
  have hbud_exact : CorePolyTimeFn (fun pkt =>
      List.replicate (ct * ((bmTuple2 (fstWord pkt) (sndWord (sndWord pkt))).length + 2) ^ kt) true) := by
    cases ct with
    | zero => exact (core_const []).of_eq fun _ => by simp
    | succ ct' =>
        exact (core_polyBudget_of (core_const (List.replicate ct' true)) hxr2 kt).of_eq fun pkt => by
          simp only [List.length_replicate, List.length_cons]
  have hinitOTM : CorePolyTimeFn (fun pkt =>
      encOTMCfg (OracleTapeMachine.initial (bmTuple2 (fstWord pkt) (sndWord (sndWord pkt))))) :=
    (core_pair (core_const [])
      (core_pair (core_snd_of (core_comp core_initCfgW hxr))
        (core_const (encTapeW OracleTapeMachine.blank)))).of_eq fun pkt => by
      simp [encOTMCfg, encTapeW, encCfg, OracleTapeMachine.initial]
  let T (pkt : Word) : Nat := ct * ((bmTuple2 (fstWord pkt) (sndWord (sndWord pkt))).length + 2) ^ kt
  have hxr_le : ∀ pkt : Word, (bmTuple2 (fstWord pkt) (sndWord (sndWord pkt))).length ≤ 3 * pkt.length + 1 := by
    intro pkt
    have h1 := fstWord_length_le pkt
    have h2 := le_trans (sndWord_length_le (sndWord pkt)) (sndWord_length_le pkt)
    rw [bmTuple2_eq_pairWord, pairWord_length]
    omega
  have hT_le : ∀ pkt : Word, T pkt ≤ ct * 5 ^ kt * (pkt.length + 1) ^ kt := by
    intro pkt
    have hbase : (bmTuple2 (fstWord pkt) (sndWord (sndWord pkt))).length + 2 ≤ 5 * (pkt.length + 1) := by
      have := hxr_le pkt; omega
    have hpow : ((bmTuple2 (fstWord pkt) (sndWord (sndWord pkt))).length + 2) ^ kt ≤
        5 ^ kt * (pkt.length + 1) ^ kt := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hbase kt
    dsimp only [T]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left ct hpow
  let kB := max kt 1
  let cB := 2 * prog.length + 8 * ct * 5 ^ kt + 32 + 40
  let runStepC : Bool → Word → Word → Word := fun _ acc pkt =>
    let cnt := fstWord acc
    let cfgW := sndWord acc
    if cnt.isEmpty then acc else pairWord cnt.tail (otmStepW prog O (fstWord (sndWord pkt)) cfgW)
  have hstepC : CorePolyTimeFn (fun q =>
      runStepC ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_isNil_of (core_fst_of (core_fst_of core_snd))) (core_fst_of core_snd)
      (core_pair (core_tailW_of (core_fst_of (core_fst_of core_snd)))
        (core_comp (core_otmStepW prog hO)
          (core_pair (core_fst_of (core_snd_of (core_snd_of core_snd)))
            (core_snd_of (core_fst_of core_snd)))))).of_eq fun q => by
      dsimp only [runStepC]
      cases h : fstWord (fstWord (sndWord q)) with
      | nil => simp [h]
      | cons _ _ => simp [h, fstWord_pairWord, sndWord_pairWord]; rfl
  let cB' := 2 * ct * 5 ^ kt + cB + 4
  let InvC : Word → Word → Prop := fun pkt acc =>
    ∃ m : Nat, m ≤ T pkt ∧
      acc = pairWord (List.replicate (T pkt - m) true)
        (encOTMCfg (OracleTapeMachine.run prog (O (fstWord (sndWord pkt))) m
          (OracleTapeMachine.initial (bmTuple2 (fstWord pkt) (sndWord (sndWord pkt))))))
  have hloop := core_loopBits_bounded (stepFn := runStepC) hbud_exact
    (core_pair hbud_exact hinitOTM) hstepC InvC cB' kB
    (fun pkt => ⟨0, Nat.zero_le _, by simp [T, OracleTapeMachine.run]⟩)
    (fun pkt _ acc ⟨m, hm, hacc⟩ => by
      subst hacc
      have hn1 : 1 ≤ pkt.length + 1 := Nat.succ_pos _
      have h1k : 1 ≤ (pkt.length + 1) ^ kB := Nat.one_le_pow kB _ hn1
      have hTpow : T pkt ≤ ct * 5 ^ kt * (pkt.length + 1) ^ kB :=
        le_trans (hT_le pkt) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left _ _)))
      have hpkt_pow : pkt.length + 1 ≤ (pkt.length + 1) ^ kB :=
        Nat.le_self_pow (by omega) _
      have hinit_sz : tapeCellTotal (OracleTapeMachine.initial
          (bmTuple2 (fstWord pkt) (sndWord (sndWord pkt)))).2.1 +
          tapeCellTotal (OracleTapeMachine.initial
          (bmTuple2 (fstWord pkt) (sndWord (sndWord pkt)))).2.2 ≤ 3 * pkt.length + 1 := by
        have hxrl := hxr_le pkt
        simp only [OracleTapeMachine.initial, OracleTapeMachine.blank, BinaryMachine.initial,
          tapeCellTotal, List.length_nil, Nat.zero_add, Nat.add_zero]
        cases hxr_eq : bmTuple2 (fstWord pkt) (sndWord (sndWord pkt)) with
        | nil => simp
        | cons _ tl =>
            rw [hxr_eq] at hxrl
            simp only [List.map_cons, List.tail_cons, List.length_map]
            simp only [List.length_cons] at hxrl
            omega
      have hrun_sz := otm_run_state_and_size prog (O (fstWord (sndWord pkt)))
        (OracleTapeMachine.initial (bmTuple2 (fstWord pkt) (sndWord (sndWord pkt))))
        (Nat.zero_le _) m
      have hcfg_len := encOTMCfg_length_le
        (OracleTapeMachine.run prog (O (fstWord (sndWord pkt))) m
          (OracleTapeMachine.initial (bmTuple2 (fstWord pkt) (sndWord (sndWord pkt)))))
      constructor
      · simp only [pairWord_length, List.length_replicate]
        have hlen_le : (encOTMCfg (OracleTapeMachine.run prog (O (fstWord (sndWord pkt))) m
            (OracleTapeMachine.initial (bmTuple2 (fstWord pkt) (sndWord (sndWord pkt)))))).length ≤
            cB * (pkt.length + 1) ^ kB := by
          dsimp only [cB]
          have h1 : 2 * prog.length ≤ (2 * prog.length) * (pkt.length + 1) ^ kB :=
            Nat.le_mul_of_pos_right _ h1k
          have h2 : 8 * m ≤ (8 * ct * 5 ^ kt) * (pkt.length + 1) ^ kB := by
            have := Nat.mul_le_mul_left 8 (le_trans hm hTpow)
            simpa [Nat.mul_assoc] using this
          have h3 : 8 * (3 * pkt.length + 1) ≤ 32 * (pkt.length + 1) ^ kB := by omega
          have h4 : 40 ≤ 40 * (pkt.length + 1) ^ kB := Nat.le_mul_of_pos_right _ h1k
          simp only [Nat.add_mul]
          omega
        have h2T : 2 * (T pkt - m) ≤ (2 * ct * 5 ^ kt) * (pkt.length + 1) ^ kB := by
          have := Nat.mul_le_mul_left 2 (le_trans (Nat.sub_le (T pkt) m) hTpow)
          simpa [Nat.mul_assoc] using this
        have h4k : 1 ≤ 4 * (pkt.length + 1) ^ kB := by omega
        dsimp only [cB']
        simp only [Nat.add_mul]
        omega
      · cases hsub : T pkt - m with
        | zero =>
            refine ⟨m, hm, ?_⟩
            simp [runStepC, hsub]
        | succ d' =>
            refine ⟨m + 1, by omega, ?_⟩
            simp only [runStepC, fstWord_pairWord, sndWord_pairWord, List.replicate_succ,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
              otmStepW_enc, show T pkt - (m + 1) = d' by omega]
            rw [← otm_run_add])
  have hfold_final : ∀ (pkt : Word) (k m : Nat),
      (List.replicate k true).foldl (fun acc b => runStepC b acc pkt)
          (pairWord (List.replicate k true)
            (encOTMCfg (OracleTapeMachine.run prog (O (fstWord (sndWord pkt))) m
              (OracleTapeMachine.initial (bmTuple2 (fstWord pkt) (sndWord (sndWord pkt))))))) =
        pairWord [] (encOTMCfg (OracleTapeMachine.run prog (O (fstWord (sndWord pkt))) (m + k)
          (OracleTapeMachine.initial (bmTuple2 (fstWord pkt) (sndWord (sndWord pkt)))))) := by
    intro pkt k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
        intro m
        have hst : runStepC true
            (pairWord (true :: List.replicate k true)
              (encOTMCfg (OracleTapeMachine.run prog (O (fstWord (sndWord pkt))) m
                (OracleTapeMachine.initial (bmTuple2 (fstWord pkt) (sndWord (sndWord pkt)))))))
            pkt =
          pairWord (List.replicate k true)
            (encOTMCfg (OracleTapeMachine.run prog (O (fstWord (sndWord pkt))) (m + 1)
              (OracleTapeMachine.initial (bmTuple2 (fstWord pkt) (sndWord (sndWord pkt)))))) := by
          simp only [runStepC, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, otmStepW_enc]
          rw [← otm_run_add]
        rw [List.replicate_succ, List.foldl_cons, hst]
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih (m + 1)
  exact (core_comp (core_otmHaltedTrueW prog) (core_snd_of hloop)).of_eq fun pkt => by
    have hf := hfold_final pkt (T pkt) 0
    simp only [Nat.zero_add, OracleTapeMachine.run] at hf
    change [otmHaltedTrueW prog (sndWord ((List.replicate (T pkt) true).foldl
      (fun acc b => runStepC b acc pkt)
      (pairWord (List.replicate (T pkt) true)
        (encOTMCfg (OracleTapeMachine.initial (bmTuple2 (fstWord pkt) (sndWord (sndWord pkt))))))))] = _
    rw [hf, sndWord_pairWord, otmHaltedTrueW_enc]
    rfl

end CircuitEncodingAndSim

/-! ## Section 4: Clocked BFNW Carriers, Inhabitedness, & Unconditional Anti-Collapse -/

section ClockedCarriers

/-- **Clocked Circuit Merlin–Arthur Protocol (`ClockedCircuitMA L`):**
Arthur's verifier is a concrete polynomial-time clocked `BinaryMachine.Program` running on
the self-delimiting 3-tuple packet `bmTuple3 x (encodeB2CircuitList π) r` with standard
MA soundness (`∀ π, Pr_r[accept] ≤ 1/3`) and completeness (`∃ π` of polynomial gate size
and encoded bit-length with `Pr_r[accept] ≥ 2/3`). -/
structure ClockedCircuitMA (L : Word → Bool) where
  -- Arthur's physical `BinaryMachine` verifier program.
  prog : BinaryMachine.Program
  -- Coin-count polynomial coefficient.
  cr : Nat
  -- Coin-count polynomial degree.
  kr : Nat
  -- Proof-size and encoded-bit-length polynomial coefficient.
  cw : Nat
  -- Proof-size and encoded-bit-length polynomial degree.
  kw : Nat
  -- Verifier transition-clock coefficient.
  ct : Nat
  -- Verifier transition-clock degree.
  kt : Nat
  -- Verifier halts with a Boolean verdict on every input packet within its polynomial clock.
  total : ∀ z : Word, ∃ b : Bool, bmEvaluate prog z (ct * (z.length + 2) ^ kt) = some b
  -- Completeness (`≥ 2/3`) for a size- and bit-length-bounded list of circuits.
  complete : ∀ x : Word, L x = true →
    ∃ π : List B2Circuit,
      totalSize π ≤ cw * (x.length + 1) ^ kw ∧
      (encodeB2CircuitList π).length ≤ cw * (x.length + 1) ^ kw ∧
      2 * 2 ^ (cr * (x.length + 1) ^ kr) ≤
        3 * coinCount (cr * (x.length + 1) ^ kr) (fun r =>
          let pkt := bmTuple3 x (encodeB2CircuitList π) r
          bmEvaluate prog pkt (ct * (pkt.length + 2) ^ kt) == some true)
  -- Standard MA soundness (`≤ 1/3`) against every circuit list `π`.
  sound : ∀ x : Word, L x = false → ∀ π : List B2Circuit,
    3 * coinCount (cr * (x.length + 1) ^ kr) (fun r =>
      let pkt := bmTuple3 x (encodeB2CircuitList π) r
      bmEvaluate prog pkt (ct * (pkt.length + 2) ^ kt) == some true) ≤
    2 ^ (cr * (x.length + 1) ^ kr)

/-- `L` belongs to the genuinely clocked circuit Merlin–Arthur class (`ClockedInCircuitMA`). -/
def ClockedInCircuitMA (L : Word → Bool) : Prop :=
  Nonempty (ClockedCircuitMA L)

/-- **Clocked Instance Checker (`ClockedInstanceChecker L`):**
A concrete polynomial-time clocked two-tape `OracleTapeMachine.Program` running on
`bmTuple2 x r`. Query locality is proved automatically from `OracleTapeMachine.machine_resources`
rather than assumed as an ungrounded axiom. -/
structure ClockedInstanceChecker (L : Word → Bool) where
  -- Concrete 9-column two-tape oracle machine program.
  prog : OracleTapeMachine.Program
  -- Coin-count polynomial coefficient.
  cr : Nat
  -- Coin-count polynomial degree.
  kr : Nat
  -- Step-budget polynomial coefficient.
  ct : Nat
  -- Step-budget polynomial degree.
  kt : Nat
  -- Completeness against the true oracle `L` on every coin string of length `cr * (|x| + 1) ^ kr`.
  complete : ∀ (x r : Word), r.length = cr * (x.length + 1) ^ kr →
    let pkt := bmTuple2 x r
    OracleTapeMachine.evaluate prog L pkt (ct * (pkt.length + 2) ^ kt) = some (L x)
  -- Soundness error `≤ 1/3` against every oracle `O`.
  sound : ∀ (O : Word → Bool) (x : Word),
    3 * coinCount (cr * (x.length + 1) ^ kr) (fun r =>
      let pkt := bmTuple2 x r
      OracleTapeMachine.evaluate prog O pkt (ct * (pkt.length + 2) ^ kt) == some (!L x)) ≤
    2 ^ (cr * (x.length + 1) ^ kr)

/-- Explicit polynomial query-length upper bound `clockedQueryBound IC n` derived automatically
from the two-tape transition clock `ct * (2 * n + cr * (n + 1) ^ kr + 3) ^ kt`. -/
def ClockedInstanceChecker.queryBound {L : Word → Bool} (IC : ClockedInstanceChecker L) (n : Nat) :
    Nat :=
  IC.ct * (2 * n + IC.cr * (n + 1) ^ IC.kr + 3) ^ IC.kt

/-- Automatic charged locality of every `ClockedInstanceChecker`: changing `O` outside lengths
`< IC.queryBound |x|` leaves `OracleTapeMachine.evaluate` completely unchanged. -/
theorem clockedInstanceChecker_isLocal {L : Word → Bool} (IC : ClockedInstanceChecker L)
    (O₁ O₂ : Word → Bool) (x r : Word) (hr : r.length = IC.cr * (x.length + 1) ^ IC.kr)
    (hagree : ∀ w : Word, w.length < IC.queryBound x.length → O₁ w = O₂ w) :
    let pkt := bmTuple2 x r
    OracleTapeMachine.evaluate IC.prog O₁ pkt (IC.ct * (pkt.length + 2) ^ IC.kt) =
      OracleTapeMachine.evaluate IC.prog O₂ pkt (IC.ct * (pkt.length + 2) ^ IC.kt) := by
  refine otm_evaluate_local IC.prog O₁ O₂ (bmTuple2 x r) _ fun w hw => hagree w ?_
  have hlen : (bmTuple2 x r).length + 2 = 2 * x.length + IC.cr * (x.length + 1) ^ IC.kr + 3 := by
    simp only [bmTuple2_length, hr]
  simpa only [ClockedInstanceChecker.queryBound, hlen] using hw

/-- `IC.queryBound` is polynomially bounded (`PolyBounded IC.queryBound`). -/
theorem ClockedInstanceChecker.queryBound_polyBounded {L : Word → Bool}
    (IC : ClockedInstanceChecker L) : PolyBounded IC.queryBound := by
  refine ⟨IC.ct * (IC.cr + 5) ^ IC.kt, max IC.kr 1 * IC.kt, fun n => ?_⟩
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have h1 : (n + 1) ^ IC.kr ≤ (n + 1) ^ max IC.kr 1 :=
    Nat.pow_le_pow_right hn1 (le_max_left _ _)
  have h2 : n + 1 ≤ (n + 1) ^ max IC.kr 1 :=
    Nat.le_self_pow (by omega) (n + 1)
  have h3 : 1 ≤ (n + 1) ^ max IC.kr 1 := Nat.one_le_pow _ _ hn1
  have hbase : 2 * n + IC.cr * (n + 1) ^ IC.kr + 3 ≤ (IC.cr + 5) * (n + 1) ^ max IC.kr 1 := by
    have hmul : IC.cr * (n + 1) ^ IC.kr ≤ IC.cr * (n + 1) ^ max IC.kr 1 :=
      Nat.mul_le_mul_left _ h1
    rw [Nat.add_mul]
    omega
  have hpow := Nat.pow_le_pow_left hbase IC.kt
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  unfold ClockedInstanceChecker.queryBound
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left IC.ct hpow

/-- **Clocked Length-Regular Many-One Reduction (`ClockedLengthRegularReduction K L`):**
extends `LengthRegularReduction K L` with a physical polynomial-time `BinaryMachine` transducer
`BMPolyTimeFn red` and polynomially bounded output length `PolyBounded lenMap`. -/
structure ClockedLengthRegularReduction (K L : Word → Bool) extends
    LengthRegularReduction K L where
  -- Physical polynomial-time `BinaryMachine` computability of `red`.
  hbm : BMPolyTimeFn red
  -- Polynomial bound on the output length map.
  hpoly : PolyBounded lenMap

/-- **Clocked `EXP`-Complete Checkable Language (`ClockedHasExpCompleteChecker EXP`):**
replaces unclocked `HasExpCompleteChecker` with a `ClockedInstanceChecker` and clocked
`ClockedLengthRegularReduction`s. -/
structure ClockedHasExpCompleteChecker (EXP : (Word → Bool) → Prop) where
  -- The complete language.
  L : Word → Bool
  -- Membership in `EXP`.
  mem : EXP L
  -- Clocked two-tape instance checker for `L`.
  checker : ClockedInstanceChecker L
  -- Clocked length-regular reduction from every `K ∈ EXP` to `L`.
  hard : ∀ K : Word → Bool, EXP K → Nonempty (ClockedLengthRegularReduction K L)

/-! ### Constructive Inhabitedness -/

/-- Every language in `InBM_P` constructively inhabits `ClockedInCircuitMA` with `0` coins
and `0` proof size (using `fstWord` extraction + `InBM_P`). -/
theorem inBM_P_subset_clockedInCircuitMA {L : Word → Bool} (hL : InBM_P L) :
    ClockedInCircuitMA L := by
  have hfn : BMPolyTimeFn (fun pkt => [L (fstWord pkt)]) :=
    bmPolyTimeFn_comp (inBM_P_to_bmPolyTimeFn_bool hL) bmPolyTimeFn_fst
  obtain ⟨prog, ct, kt, hspec⟩ := bmPolyTimeFn_bool_to_inBM_P hfn
  refine ⟨{
    prog := prog
    cr := 0
    kr := 0
    cw := 0
    kw := 0
    ct := ct
    kt := kt
    total := fun z => ⟨L (fstWord z), hspec z⟩
    complete := fun x hx => ⟨[], Nat.le_refl 0, by simp [encodeB2CircuitList, encodeWordList], by
      have hc : coinCount 0 (fun r =>
          let pkt := bmTuple3 x (encodeB2CircuitList []) r
          bmEvaluate prog pkt (ct * (pkt.length + 2) ^ kt) == some true) = 1 := by
        refine coinCount_of_forall 0 fun r => ?_
        have hfst : fstWord (bmTuple3 x (encodeB2CircuitList []) r) = x := fstWord_pairWord _ _
        simp only [hspec, hfst, hx, beq_self_eq_true]
      simp only [Nat.zero_mul, hc]; decide⟩
    sound := fun x hx π => by
      have hc : coinCount 0 (fun r =>
          let pkt := bmTuple3 x (encodeB2CircuitList π) r
          bmEvaluate prog pkt (ct * (pkt.length + 2) ^ kt) == some true) = 0 := by
        have hfalse : ∀ r, (let pkt := bmTuple3 x (encodeB2CircuitList π) r
            bmEvaluate prog pkt (ct * (pkt.length + 2) ^ kt) == some true) = false := fun r => by
          dsimp only
          have hfst : fstWord (bmTuple3 x (encodeB2CircuitList π) r) = x := fstWord_pairWord _ _
          simp only [hspec, hfst, hx]; rfl
        unfold coinCount
        simp only [wordsOfLen, List.filter_cons, List.filter_nil, hfalse,
          Bool.false_eq_true, ↓reduceIte, List.length_nil]
      simp only [Nat.zero_mul, hc]; decide }⟩

/-- Constant-true constructively inhabits `ClockedInCircuitMA` via `BinaryMachine.writeTrueProgram`. -/
theorem constTrue_clockedInCircuitMA : ClockedInCircuitMA (fun _ => true) := by
  refine ⟨{
    prog := BinaryMachine.writeTrueProgram
    cr := 0, kr := 0, cw := 0, kw := 0, ct := 1, kt := 0
    total := fun z => ⟨true, by
      rw [bmEvaluate_eq_evaluate]; exact evaluate_writeTrueProgram z 1 (Nat.le_refl 1)⟩
    complete := fun x _ => ⟨[], Nat.le_refl 0, by simp [encodeB2CircuitList, encodeWordList], by
      have hc : coinCount 0 (fun r =>
          let pkt := bmTuple3 x (encodeB2CircuitList []) r
          bmEvaluate BinaryMachine.writeTrueProgram pkt (1 * (pkt.length + 2) ^ 0) == some true) =
          1 := by
        refine coinCount_of_forall 0 fun r => ?_
        dsimp only
        rw [bmEvaluate_eq_evaluate, Nat.pow_zero, Nat.mul_one,
          evaluate_writeTrueProgram _ 1 (Nat.le_refl 1)]
        rfl
      simp only [Nat.zero_mul, hc]; decide⟩
    sound := fun _ hx => by cases hx }⟩

/-- Constant-false constructively inhabits `ClockedInCircuitMA` via inline `writeFalseProgram`. -/
theorem constFalse_clockedInCircuitMA : ClockedInCircuitMA (fun _ => false) := by
  refine ⟨{
    prog := writeFalseProgram
    cr := 0, kr := 0, cw := 0, kw := 0, ct := 1, kt := 0
    total := fun z => ⟨false, by
      rw [bmEvaluate_eq_evaluate]; exact evaluate_writeFalseProgram z 1 (Nat.le_refl 1)⟩
    complete := fun _ hx => by cases hx
    sound := fun x _ π => by
      have hc : coinCount 0 (fun r =>
          let pkt := bmTuple3 x (encodeB2CircuitList π) r
          bmEvaluate writeFalseProgram pkt (1 * (pkt.length + 2) ^ 0) == some true) = 0 := by
        have hfalse : ∀ r, (let pkt := bmTuple3 x (encodeB2CircuitList π) r
            bmEvaluate writeFalseProgram pkt (1 * (pkt.length + 2) ^ 0) == some true) = false :=
          fun r => by
            dsimp only
            rw [bmEvaluate_eq_evaluate, Nat.pow_zero, Nat.mul_one,
              evaluate_writeFalseProgram _ 1 (Nat.le_refl 1)]
            rfl
        unfold coinCount
        simp only [wordsOfLen, List.filter_cons, List.filter_nil, hfalse,
          Bool.false_eq_true, ↓reduceIte, List.length_nil]
      simp only [Nat.zero_mul, hc]; decide }⟩

/-- Direct 2-state 9-column `ClockedInstanceChecker` witness for constant-true (`otmWriteTrueProgram`). -/
def constTrue_clockedInstanceChecker : ClockedInstanceChecker (fun _ => true) where
  prog := otmWriteTrueProgram
  cr := 0
  kr := 0
  ct := 1
  kt := 0
  complete := fun x r _ => by
    dsimp only
    simp only [Nat.pow_zero, Nat.mul_one]
    exact evaluate_otmWriteTrueProgram _ _ 1 (Nat.le_refl 1)
  sound := fun O x => by
    have hfalse : ∀ r, (let pkt := bmTuple2 x r
        OracleTapeMachine.evaluate otmWriteTrueProgram O pkt (1 * (pkt.length + 2) ^ 0) ==
          some (!true)) = false := fun r => by
      dsimp only
      simp only [Nat.pow_zero, Nat.mul_one, evaluate_otmWriteTrueProgram O _ 1 (Nat.le_refl 1)]
      rfl
    have hc : coinCount 0 (fun r =>
        let pkt := bmTuple2 x r
        OracleTapeMachine.evaluate otmWriteTrueProgram O pkt (1 * (pkt.length + 2) ^ 0) ==
          some (!true)) = 0 := by
      unfold coinCount
      simp only [wordsOfLen, List.filter_cons, List.filter_nil, hfalse,
        Bool.false_eq_true, ↓reduceIte, List.length_nil]
    simp only [Nat.zero_mul, hc]; decide

/-- Direct 2-state 9-column `ClockedInstanceChecker` witness for constant-false (`otmWriteFalseProgram`). -/
def constFalse_clockedInstanceChecker : ClockedInstanceChecker (fun _ => false) where
  prog := otmWriteFalseProgram
  cr := 0
  kr := 0
  ct := 1
  kt := 0
  complete := fun x r _ => by
    dsimp only
    simp only [Nat.pow_zero, Nat.mul_one]
    exact evaluate_otmWriteFalseProgram _ _ 1 (Nat.le_refl 1)
  sound := fun O x => by
    have hfalse : ∀ r, (let pkt := bmTuple2 x r
        OracleTapeMachine.evaluate otmWriteFalseProgram O pkt (1 * (pkt.length + 2) ^ 0) ==
          some (!false)) = false := fun r => by
      dsimp only
      simp only [Nat.pow_zero, Nat.mul_one, evaluate_otmWriteFalseProgram O _ 1 (Nat.le_refl 1)]
      rfl
    have hc : coinCount 0 (fun r =>
        let pkt := bmTuple2 x r
        OracleTapeMachine.evaluate otmWriteFalseProgram O pkt (1 * (pkt.length + 2) ^ 0) ==
          some (!false)) = 0 := by
      unfold coinCount
      simp only [wordsOfLen, List.filter_cons, List.filter_nil, hfalse,
        Bool.false_eq_true, ↓reduceIte, List.length_nil]
    simp only [Nat.zero_mul, hc]; decide

/-- Every language in `InBM_P` constructively inhabits `ClockedInstanceChecker` via `liftBMToOTM`. -/
theorem inBM_P_subset_clockedInstanceChecker {L : Word → Bool} (hL : InBM_P L) :
    Nonempty (ClockedInstanceChecker L) := by
  have hfn : BMPolyTimeFn (fun pkt => [L (fstWord pkt)]) :=
    bmPolyTimeFn_comp (inBM_P_to_bmPolyTimeFn_bool hL) bmPolyTimeFn_fst
  obtain ⟨prog, ct, kt, hspec⟩ := bmPolyTimeFn_bool_to_inBM_P hfn
  refine ⟨{
    prog := liftBMToOTM prog
    cr := 0
    kr := 0
    ct := ct
    kt := kt
    complete := fun x r _ => by
      dsimp only
      rw [evaluate_liftBMToOTM, ← bmEvaluate_eq_evaluate, hspec]
      simp [fstWord_pairWord]
    sound := fun O x => by
      have hfalse : ∀ r, (let pkt := bmTuple2 x r
          OracleTapeMachine.evaluate (liftBMToOTM prog) O pkt (ct * (pkt.length + 2) ^ kt) ==
            some (!L x)) = false := fun r => by
        dsimp only
        rw [evaluate_liftBMToOTM, ← bmEvaluate_eq_evaluate, hspec]
        dsimp only
        have hfst : fstWord (bmTuple2 x r) = x := fstWord_pairWord _ _
        rw [hfst]
        cases L x <;> rfl
      have hc : coinCount 0 (fun r =>
          let pkt := bmTuple2 x r
          OracleTapeMachine.evaluate (liftBMToOTM prog) O pkt (ct * (pkt.length + 2) ^ kt) ==
            some (!L x)) = 0 := by
        unfold coinCount
        simp only [wordsOfLen, List.filter_cons, List.filter_nil, hfalse,
          Bool.false_eq_true, ↓reduceIte, List.length_nil]
      simp only [Nat.zero_mul, hc]; decide }⟩

/-- Reflexive identity reduction inhabits `ClockedLengthRegularReduction L L`. -/
def clockedLengthRegularReduction_refl (L : Word → Bool) :
    ClockedLengthRegularReduction L L where
  red := fun x => x
  lenMap := fun n => n
  len_eq := fun _ => rfl
  correct := fun _ => rfl
  hbm := bmPolyTimeFn_id
  hpoly := ⟨1, 1, fun n => by simp⟩

/-! ### Uniqueness & Unconditional Cantor Anti-Collapse -/

/-- Any fixed `(prog, cr, kr, ct, kt)` tuple determines at most one `ClockedCircuitMA` language. -/
theorem clockedCircuitMA_unique_lang {L₁ L₂ : Word → Bool}
    (M₁ : ClockedCircuitMA L₁) (M₂ : ClockedCircuitMA L₂)
    (hp : M₁.prog = M₂.prog) (hcr : M₁.cr = M₂.cr) (hkr : M₁.kr = M₂.kr)
    (hct : M₁.ct = M₂.ct) (hkt : M₁.kt = M₂.kt) : L₁ = L₂ := by
  funext x
  by_contra hne
  have hcases : (L₁ x = true ∧ L₂ x = false) ∨ (L₁ x = false ∧ L₂ x = true) := by
    cases h1 : L₁ x <;> cases h2 : L₂ x <;> simp_all
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨π, _, _, hcomp⟩ := M₁.complete x h1
    have hsnd := M₂.sound x h2 π
    rw [hp, hcr, hkr, hct, hkt] at hcomp
    have hpos : 1 ≤ 2 ^ (M₂.cr * (x.length + 1) ^ M₂.kr) := Nat.one_le_two_pow
    omega
  · obtain ⟨π, _, _, hcomp⟩ := M₂.complete x h2
    have hsnd := M₁.sound x h1 π
    rw [hp, hcr, hkr, hct, hkt] at hsnd
    have hpos : 1 ≤ 2 ^ (M₂.cr * (x.length + 1) ^ M₂.kr) := Nat.one_le_two_pow
    omega

/-- Any fixed `(prog, cr, kr, ct, kt)` tuple determines at most one `ClockedInstanceChecker`
language (contradicting `3 * 2^m ≤ 2^m` on the disagreeing input). -/
theorem clockedInstanceChecker_unique_lang {L₁ L₂ : Word → Bool}
    (IC₁ : ClockedInstanceChecker L₁) (IC₂ : ClockedInstanceChecker L₂)
    (hp : IC₁.prog = IC₂.prog) (hcr : IC₁.cr = IC₂.cr) (hkr : IC₁.kr = IC₂.kr)
    (hct : IC₁.ct = IC₂.ct) (hkt : IC₁.kt = IC₂.kt) : L₁ = L₂ := by
  funext x
  by_contra hne
  have hnot : L₁ x = !L₂ x := by
    cases h1 : L₁ x <;> cases h2 : L₂ x <;> simp_all
  have hsnd := IC₂.sound L₁ x
  have hall : ∀ r ∈ wordsOfLen (IC₂.cr * (x.length + 1) ^ IC₂.kr),
      (let pkt := bmTuple2 x r
       OracleTapeMachine.evaluate IC₂.prog L₁ pkt (IC₂.ct * (pkt.length + 2) ^ IC₂.kt) ==
         some (!L₂ x)) = true := by
    intro r hr
    have hlen : r.length = IC₁.cr * (x.length + 1) ^ IC₁.kr := by
      rw [hcr, hkr]; exact (mem_wordsOfLen_iff _ _).mp hr
    have hc := IC₁.complete x r hlen
    rw [hp, hct, hkt, hnot] at hc
    simp only [hc, beq_self_eq_true]
  have hcnt : coinCount (IC₂.cr * (x.length + 1) ^ IC₂.kr) (fun r =>
      let pkt := bmTuple2 x r
      OracleTapeMachine.evaluate IC₂.prog L₁ pkt (IC₂.ct * (pkt.length + 2) ^ IC₂.kt) ==
        some (!L₂ x)) = 2 ^ (IC₂.cr * (x.length + 1) ^ IC₂.kr) := by
    unfold coinCount
    rw [List.filter_eq_self.mpr hall, wordsOfLen_length]
  rw [hcnt] at hsnd
  have hpos : 1 ≤ 2 ^ (IC₂.cr * (x.length + 1) ^ IC₂.kr) := Nat.one_le_two_pow
  omega

/-- Explicit Cantor diagonal language lying outside `ClockedInCircuitMA`. -/
noncomputable def diagNotClockedMA (x : Word) : Bool := by
  classical
  exact match Encodable.decode
      (α := BinaryMachine.Program × Nat × Nat × Nat × Nat) x.length with
    | none => false
    | some (p, cr, kr, ct, kt) =>
        !decide (∃ L : Word → Bool, ∃ M : ClockedCircuitMA L,
          M.prog = p ∧ M.cr = cr ∧ M.kr = kr ∧ M.ct = ct ∧ M.kt = kt ∧
          L (List.replicate x.length true) = true)

/-- **Unconditional Anti-Collapse for `ClockedInCircuitMA`:**
`diagNotClockedMA` lies in unclocked `InCircuitMA` yet NOT in `ClockedInCircuitMA`. -/
theorem bfnw_clockedCircuitMA_anticollapse :
    InCircuitMA diagNotClockedMA ∧ ¬ ClockedInCircuitMA diagNotClockedMA := by
  refine ⟨bfnw_inCircuitMA_universal diagNotClockedMA, ?_⟩
  rintro ⟨M⟩
  classical
  let code : Nat := Encodable.encode (M.prog, M.cr, M.kr, M.ct, M.kt)
  let x : Word := List.replicate code true
  have hlen : x.length = code := List.length_replicate
  have hdec : Encodable.decode
      (α := BinaryMachine.Program × Nat × Nat × Nat × Nat) x.length =
      some (M.prog, M.cr, M.kr, M.ct, M.kt) := by
    rw [hlen]; exact Encodable.encodek _
  have hdef : diagNotClockedMA x =
      !decide (∃ L : Word → Bool, ∃ M' : ClockedCircuitMA L,
        M'.prog = M.prog ∧ M'.cr = M.cr ∧ M'.kr = M.kr ∧ M'.ct = M.ct ∧ M'.kt = M.kt ∧
        L x = true) := by
    unfold diagNotClockedMA
    rw [hdec]
    simp only [hlen]
    rfl
  cases hx : diagNotClockedMA x with
  | true =>
      have hex : ∃ L : Word → Bool, ∃ M' : ClockedCircuitMA L,
          M'.prog = M.prog ∧ M'.cr = M.cr ∧ M'.kr = M.kr ∧ M'.ct = M.ct ∧ M'.kt = M.kt ∧
          L x = true := ⟨diagNotClockedMA, M, rfl, rfl, rfl, rfl, rfl, hx⟩
      rw [hx, decide_eq_true hex] at hdef
      cases hdef
  | false =>
      rw [hx] at hdef
      have hex : ∃ L : Word → Bool, ∃ M' : ClockedCircuitMA L,
          M'.prog = M.prog ∧ M'.cr = M.cr ∧ M'.kr = M.kr ∧ M'.ct = M.ct ∧ M'.kt = M.kt ∧
          L x = true := by
        by_contra hno
        rw [decide_eq_false hno] at hdef
        cases hdef
      obtain ⟨L', M', hp, hcr, hkr, hct, hkt, hLx⟩ := hex
      have hEq := clockedCircuitMA_unique_lang M' M hp hcr hkr hct hkt
      rw [hEq] at hLx
      rw [hx] at hLx
      cases hLx

/-- Explicit Cantor diagonal language lying outside `ClockedInstanceChecker`. -/
noncomputable def diagNotClockedIC (x : Word) : Bool := by
  classical
  exact match Encodable.decode
      (α := OracleTapeMachine.Program × Nat × Nat × Nat × Nat) x.length with
    | none => false
    | some (p, cr, kr, ct, kt) =>
        !decide (∃ L : Word → Bool, ∃ IC : ClockedInstanceChecker L,
          IC.prog = p ∧ IC.cr = cr ∧ IC.kr = kr ∧ IC.ct = ct ∧ IC.kt = kt ∧
          L (List.replicate x.length true) = true)

/-- **Unconditional Anti-Collapse for `ClockedInstanceChecker`:**
`diagNotClockedIC` possesses a polynomially bounded unclocked `InstanceChecker` yet has NO
`ClockedInstanceChecker`. -/
theorem bfnw_clockedInstanceChecker_anticollapse :
    (∃ IC : InstanceChecker diagNotClockedIC, IC.IsPolyBounded) ∧
    ¬ Nonempty (ClockedInstanceChecker diagNotClockedIC) := by
  refine ⟨bfnw_instanceChecker_poly_universal diagNotClockedIC, ?_⟩
  rintro ⟨IC⟩
  classical
  let code : Nat := Encodable.encode (IC.prog, IC.cr, IC.kr, IC.ct, IC.kt)
  let x : Word := List.replicate code true
  have hlen : x.length = code := List.length_replicate
  have hdec : Encodable.decode
      (α := OracleTapeMachine.Program × Nat × Nat × Nat × Nat) x.length =
      some (IC.prog, IC.cr, IC.kr, IC.ct, IC.kt) := by
    rw [hlen]; exact Encodable.encodek _
  have hdef : diagNotClockedIC x =
      !decide (∃ L : Word → Bool, ∃ IC' : ClockedInstanceChecker L,
        IC'.prog = IC.prog ∧ IC'.cr = IC.cr ∧ IC'.kr = IC.kr ∧ IC'.ct = IC.ct ∧ IC'.kt = IC.kt ∧
        L x = true) := by
    unfold diagNotClockedIC
    rw [hdec]
    simp only [hlen]
    rfl
  cases hx : diagNotClockedIC x with
  | true =>
      have hex : ∃ L : Word → Bool, ∃ IC' : ClockedInstanceChecker L,
          IC'.prog = IC.prog ∧ IC'.cr = IC.cr ∧ IC'.kr = IC.kr ∧ IC'.ct = IC.ct ∧
          IC'.kt = IC.kt ∧ L x = true :=
        ⟨diagNotClockedIC, IC, rfl, rfl, rfl, rfl, rfl, hx⟩
      rw [hx, decide_eq_true hex] at hdef
      cases hdef
  | false =>
      rw [hx] at hdef
      have hex : ∃ L : Word → Bool, ∃ IC' : ClockedInstanceChecker L,
          IC'.prog = IC.prog ∧ IC'.cr = IC.cr ∧ IC'.kr = IC.kr ∧ IC'.ct = IC.ct ∧
          IC'.kt = IC.kt ∧ L x = true := by
        by_contra hno
        rw [decide_eq_false hno] at hdef
        cases hdef
      obtain ⟨L', IC', hp, hcr, hkr, hct, hkt, hLx⟩ := hex
      have hEq := clockedInstanceChecker_unique_lang IC' IC hp hcr hkr hct hkt
      rw [hEq] at hLx
      rw [hx] at hLx
      cases hLx

/-- Non-constant polynomial-time target language `headBitLang`: returns the leading bit of `x`. -/
def headBitLang (x : Word) : Bool := x.headD false

/-- `headBitLang` lies in `InBM_P`. -/
theorem headBitLang_inBM_P : InBM_P headBitLang :=
  bmPolyTimeFn_bool_to_inBM_P
    ((bmPolyTimeFn_ite bmPolyTimeFn_headBit (bmPolyTimeFn_const [true])
      (bmPolyTimeFn_const [false])).of_eq fun x => by
        cases x with
        | nil => rfl
        | cons b _ => cases b <;> rfl)

/-- **Unconditional Anti-Collapse for `ClockedLengthRegularReduction`:**
`diagNotClockedMA` reduces to `headBitLang` via a constant-length unclocked
`LengthRegularReduction`, yet has NO `ClockedLengthRegularReduction` to `headBitLang`
(otherwise `headBitLang ∈ InBM_P` would pull back into `InBM_P ⊆ ClockedInCircuitMA`). -/
theorem bfnw_clockedLengthRegularReduction_anticollapse :
    (∃ R : LengthRegularReduction diagNotClockedMA headBitLang, PolyBounded R.lenMap) ∧
    ¬ Nonempty (ClockedLengthRegularReduction diagNotClockedMA headBitLang) := by
  refine ⟨bfnw_lengthRegularReduction_universal diagNotClockedMA headBitLang [true] [false]
    rfl rfl rfl, ?_⟩
  rintro ⟨R⟩
  have hP : InBM_P diagNotClockedMA :=
    bmPolyTimeFn_bool_to_inBM_P
      ((bmPolyTimeFn_comp (inBM_P_to_bmPolyTimeFn_bool headBitLang_inBM_P) R.hbm).of_eq fun x => by
        rw [R.correct x])
  exact bfnw_clockedCircuitMA_anticollapse.2 (inBM_P_subset_clockedInCircuitMA hP)

/-- **Non-Vacuity of the Clocked BFNW Contrapositive Premise:**
There exists an explicit class `EXP` (namely `{diagNotClockedMA}`) that is NOT contained in
`ClockedInCircuitMA`, proving the contrapositive hypothesis of `clocked_not_ma_implies_io_subexp`
is genuinely satisfiable (unlike unclocked `not_ma_implies_io_subexp`). -/
theorem bfnw_clocked_not_ma_premise_inhabited :
    ∃ EXP : (Word → Bool) → Prop, ¬ ∀ K : Word → Bool, EXP K → ClockedInCircuitMA K :=
  ⟨fun K => K = diagNotClockedMA,
    fun h => bfnw_clockedCircuitMA_anticollapse.2 (h diagNotClockedMA rfl)⟩

end ClockedCarriers

/-! ## Section 5: Re-Anchored Clocked Publishable Proofs & BFNW Dichotomy -/

section ReAnchoredBFNW

private theorem exists_wellFormed_publishable_proof {L : Word → Bool} {S : Nat → Nat} {n₀ : Nat}
    (hS : ∀ m : Nat, n₀ ≤ m → HasB2Size L m (S m)) (N : Nat) :
    ∃ π : List B2Circuit, π.length = N ∧ totalSize π ≤ ∑ m ∈ Finset.range N, S m ∧
      (∀ (m : Nat) (hm : m < π.length),
        π[m].WellFormed ∧ π[m].varCount = m ∧ π[m].size ≤ S m ∧
        (n₀ ≤ m → ComputesB2Slice π[m] L m)) := by
  have hpick : ∀ m : Fin N, ∃ C : B2Circuit,
      C.WellFormed ∧ C.varCount = m.val ∧ C.size ≤ S m.val ∧
      (n₀ ≤ m.val → ComputesB2Slice C L m.val) := by
    intro m
    by_cases hm : n₀ ≤ (m : Nat)
    · obtain ⟨C, hCsz, hC⟩ := hS m hm
      exact ⟨C, hC.1, hC.2.1, hCsz, fun _ => hC⟩
    · refine ⟨placeholderCircuit m.val, ?_, rfl, Nat.zero_le _, fun h => absurd h hm⟩
      exact ⟨rfl, fun i => Fin.elim0 i⟩
  choose Cs hCs using hpick
  refine ⟨List.ofFn Cs, List.length_ofFn, ?_, fun m hm => ?_⟩
  · rw [totalSize, List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun m _ => (hCs m).2.2.1
  · rw [List.length_ofFn] at hm
    simp only [List.getElem_ofFn]
    exact hCs ⟨m, hm⟩

private theorem coinCount_padInput_eq {m₁ m₂ : Nat} (hle : m₁ ≤ m₂) (P : Word → Bool) :
    coinCount m₂ (fun r => P (padInput m₁ r)) = 2 ^ (m₂ - m₁) * coinCount m₁ P := by
  have hpad : ∀ (k : Nat) (a b : Word), a.length = k → padInput k (a ++ b) = a := by
    intro k a b ha
    refine List.ext_getElem (by simp [padInput, ha]) fun i hi1 hi2 => ?_
    simp only [padInput, List.getElem_map, List.getElem_range, OracleCircuit.lookup,
      List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2, Option.getD_some]
  have hwords_add : ∀ a b : Nat,
      wordsOfLen (a + b) = (wordsOfLen a).flatMap (fun u => (wordsOfLen b).map (u ++ ·)) := by
    intro a
    induction a with
    | zero =>
        intro b
        simp [wordsOfLen]
    | succ a ih =>
        intro b
        have hstep : a + 1 + b = (a + b) + 1 := by omega
        rw [hstep]
        simp only [wordsOfLen, ih b, List.flatMap_append, List.flatMap_map, List.map_flatMap,
          List.map_map]
        rfl
  have hsplit : m₂ = m₁ + (m₂ - m₁) := (Nat.add_sub_cancel' hle).symm
  conv_lhs => rw [hsplit]
  unfold coinCount
  rw [hwords_add m₁ (m₂ - m₁), List.filter_flatMap]
  have hinner : ∀ u ∈ wordsOfLen m₁,
      (((wordsOfLen (m₂ - m₁)).map (u ++ ·)).filter (fun r => P (padInput m₁ r))).length =
        if P u then 2 ^ (m₂ - m₁) else 0 := by
    intro u hu
    have hulen : u.length = m₁ := (mem_wordsOfLen_iff m₁ u).mp hu
    rw [List.filter_map, List.length_map]
    have hcongr : (wordsOfLen (m₂ - m₁)).filter ((fun r => P (padInput m₁ r)) ∘ (u ++ ·)) =
        (wordsOfLen (m₂ - m₁)).filter (fun _ => P u) := by
      refine List.filter_congr fun v _ => ?_
      change P (padInput m₁ (u ++ v)) = P u
      rw [hpad m₁ u v hulen]
    rw [hcongr]
    cases P u
    · simp
    · simp [wordsOfLen_length]
  have hflat : ∀ (l : List Word), (∀ u ∈ l, u.length = m₁) →
      (l.flatMap fun u => ((wordsOfLen (m₂ - m₁)).map (u ++ ·)).filter
          (fun r => P (padInput m₁ r))).length =
        2 ^ (m₂ - m₁) * (l.filter P).length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons u us ih =>
        intro hlen
        have hu : u ∈ wordsOfLen m₁ := (mem_wordsOfLen_iff m₁ u).mpr (hlen u (List.mem_cons_self ..))
        simp only [List.flatMap_cons, List.length_append, hinner u hu,
          ih fun v hv => hlen v (List.mem_cons_of_mem u hv)]
        cases hPu : P u
        · simp [List.filter_cons, hPu]
        · simp only [↓reduceIte, List.filter_cons, hPu, List.length_cons, Nat.mul_succ,
            Nat.add_comm]
  exact hflat (wordsOfLen m₁) fun u hu => (mem_wordsOfLen_iff m₁ u).mp hu

/-- **Clocked Publishable Proofs (`clocked_instanceChecker_and_polySize_implies_ma`):**
If `L` has a `ClockedInstanceChecker` and polynomial-size `B2Circuit`s at every length `m ≥ n₀`,
then `L` belongs to `ClockedInCircuitMA` via physical `BinaryMachine` simulation of the two-tape
checker with oracle queries answered by Merlin's encoded `B2Circuit` list (and finite table below
`n₀`). -/
theorem clocked_instanceChecker_and_polySize_implies_ma {L : Word → Bool}
    (IC : ClockedInstanceChecker L) {c k : Nat} (hS : SizeAE L (fun m => c * (m + 1) ^ k)) :
    ClockedInCircuitMA L := by
  obtain ⟨n₀, hS⟩ := hS
  have hcore := core_otmSimPatchedCircuitOracle IC.prog L n₀ IC.ct IC.kt
  obtain ⟨vprog, vct, vkt, hvspec⟩ :=
    bmPolyTimeFn_bool_to_inBM_P ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore)
  obtain ⟨cq, kq, hq⟩ := IC.queryBound_polyBounded
  have hsum_poly : PolyBounded (fun n => ∑ m ∈ Finset.range (IC.queryBound n + 1), c * (m + 1) ^ k) :=
    IC.queryBound_polyBounded.sum_range c k
  obtain ⟨cs, ks, hs_bd⟩ := hsum_poly
  let Kmax := max ks (3 * kq + 2 * k * kq)
  let Cmax := cs + (cq + 2) * (40 * ((cq + 1) + c * (cq + 2) ^ k + 3) ^ 2 + 1)
  have hcw_spec : ∀ n : Nat,
      (∑ m ∈ Finset.range (IC.queryBound n + 1), c * (m + 1) ^ k) ≤ Cmax * (n + 1) ^ Kmax ∧
      (IC.queryBound n + 1) * (40 * ((IC.queryBound n + 1) +
        c * (IC.queryBound n + 1) ^ k + 3) ^ 2 + 1) ≤ Cmax * (n + 1) ^ Kmax := by
    intro n
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    constructor
    · refine le_trans (hs_bd n) ?_
      have hp := Nat.pow_le_pow_right hn1 (le_max_left ks (3 * kq + 2 * k * kq))
      have hc1 : cs ≤ Cmax := Nat.le_add_right _ _
      exact Nat.mul_le_mul hc1 hp
    · have h1kq : 1 ≤ (n + 1) ^ kq := Nat.one_le_pow kq (n + 1) hn1
      have hQ1 : IC.queryBound n + 1 ≤ (cq + 1) * (n + 1) ^ kq := by
        have := hq n; rw [Nat.add_mul, Nat.one_mul]; omega
      have hQ1_pow : c * (IC.queryBound n + 1) ^ k ≤
          c * (cq + 2) ^ k * (n + 1) ^ (k * kq) := by
        have hle : IC.queryBound n + 1 ≤ (cq + 2) * (n + 1) ^ kq := by
          have := hq n; rw [Nat.add_mul]; omega
        have hp := Nat.pow_le_pow_left hle k
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kq k] at hp
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left c hp
      have hinner : (IC.queryBound n + 1) + c * (IC.queryBound n + 1) ^ k + 3 ≤
          ((cq + 1) + c * (cq + 2) ^ k + 3) * (n + 1) ^ (kq + k * kq) := by
        have h1a : (n + 1) ^ kq ≤ (n + 1) ^ (kq + k * kq) :=
          Nat.pow_le_pow_right hn1 (Nat.le_add_right _ _)
        have h1b : (n + 1) ^ (k * kq) ≤ (n + 1) ^ (kq + k * kq) :=
          Nat.pow_le_pow_right hn1 (Nat.le_add_left _ _)
        have h1c : 1 ≤ (n + 1) ^ (kq + k * kq) := Nat.one_le_pow _ _ hn1
        have ha : IC.queryBound n + 1 ≤ (cq + 1) * (n + 1) ^ (kq + k * kq) :=
          le_trans hQ1 (Nat.mul_le_mul_left _ h1a)
        have hb : c * (IC.queryBound n + 1) ^ k ≤ c * (cq + 2) ^ k * (n + 1) ^ (kq + k * kq) :=
          le_trans hQ1_pow (Nat.mul_le_mul_left _ h1b)
        have h3 : 3 ≤ 3 * (n + 1) ^ (kq + k * kq) := by omega
        rw [Nat.add_mul, Nat.add_mul]; omega
      have hsq := Nat.pow_le_pow_left hinner 2
      rw [Nat.mul_pow, ← Nat.pow_mul] at hsq
      have h1sq : 1 ≤ (n + 1) ^ ((kq + k * kq) * 2) := Nat.one_le_pow _ _ hn1
      have hmid : 40 * ((IC.queryBound n + 1) + c * (IC.queryBound n + 1) ^ k + 3) ^ 2 + 1 ≤
          (40 * ((cq + 1) + c * (cq + 2) ^ k + 3) ^ 2 + 1) * (n + 1) ^ ((kq + k * kq) * 2) := by
        have h40 := Nat.mul_le_mul_left 40 hsq
        rw [← Nat.mul_assoc] at h40
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have hQ1' : IC.queryBound n + 1 ≤ (cq + 2) * (n + 1) ^ kq := by
        have := hq n; rw [Nat.add_mul]; omega
      have hprod := Nat.mul_le_mul hQ1' hmid
      have heq_pow : (cq + 2) * (n + 1) ^ kq *
          ((40 * ((cq + 1) + c * (cq + 2) ^ k + 3) ^ 2 + 1) * (n + 1) ^ ((kq + k * kq) * 2)) =
          ((cq + 2) * (40 * ((cq + 1) + c * (cq + 2) ^ k + 3) ^ 2 + 1)) *
            (n + 1) ^ (3 * kq + 2 * k * kq) := by
        have hexp : kq + (kq + k * kq) * 2 = 3 * kq + 2 * k * kq := by ring
        calc (cq + 2) * (n + 1) ^ kq *
              ((40 * ((cq + 1) + c * (cq + 2) ^ k + 3) ^ 2 + 1) *
                (n + 1) ^ ((kq + k * kq) * 2))
            = ((cq + 2) * (40 * ((cq + 1) + c * (cq + 2) ^ k + 3) ^ 2 + 1)) *
                ((n + 1) ^ kq * (n + 1) ^ ((kq + k * kq) * 2)) := by ring
          _ = _ := by rw [← Nat.pow_add, hexp]
      rw [heq_pow] at hprod
      refine le_trans hprod ?_
      have hp := Nat.pow_le_pow_right hn1 (le_max_right ks (3 * kq + 2 * k * kq))
      have hc2 : (cq + 2) * (40 * ((cq + 1) + c * (cq + 2) ^ k + 3) ^ 2 + 1) ≤ Cmax :=
        Nat.le_add_left _ _
      exact Nat.mul_le_mul hc2 hp
  refine ⟨{
    prog := vprog
    cr := IC.cr
    kr := IC.kr
    cw := Cmax
    kw := Kmax
    ct := vct
    kt := vkt
    total := fun z => ⟨_, hvspec z⟩
    complete := fun x hx => by
      obtain ⟨π, hlen, hsize, hπ⟩ :=
        exists_wellFormed_publishable_proof hS (IC.queryBound x.length + 1)
      have henc_le : (encodeB2CircuitList π).length ≤ Cmax * (x.length + 1) ^ Kmax := by
        have hmem_bd : ∀ C ∈ π, C.WellFormed ∧ C.varCount ≤ IC.queryBound x.length + 1 ∧
            C.size ≤ c * (IC.queryBound x.length + 1) ^ k := by
          intro C hC
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hC
          have ⟨hwf, hvc, hsz, _⟩ := hπ m hm
          have hmlt : m < IC.queryBound x.length + 1 := by omega
          refine ⟨hwf, by omega, le_trans hsz (Nat.mul_le_mul_left c
            (Nat.pow_le_pow_left (by omega) k))⟩
        have h1 := encodeB2CircuitList_length_le hmem_bd
        rw [hlen] at h1
        exact le_trans h1 (hcw_spec x.length).2
      refine ⟨π, le_trans hsize (hcw_spec x.length).1, henc_le, ?_⟩
      have hall : ∀ r ∈ wordsOfLen (IC.cr * (x.length + 1) ^ IC.kr),
          (let pkt := bmTuple3 x (encodeB2CircuitList π) r
           bmEvaluate vprog pkt (vct * (pkt.length + 2) ^ vkt) == some true) = true := by
        intro r hr
        dsimp only
        have hrlen : r.length = IC.cr * (x.length + 1) ^ IC.kr := (mem_wordsOfLen_iff _ _).mp hr
        have hsp := hvspec (bmTuple3 x (encodeB2CircuitList π) r)
        simp only [bmTuple3_eq_pairWord, fstWord_pairWord, sndWord_pairWord] at hsp ⊢
        rw [hsp]
        have hpo : patchOracleW L n₀ (encodeB2CircuitList π) =
            patchOracle n₀ L (circuitOracle π) :=
          funext fun w => patchOracleW_encode L n₀ π w
        rw [hpo]
        have hloc := clockedInstanceChecker_isLocal IC (patchOracle n₀ L (circuitOracle π)) L
          x r hrlen fun w hw => patchOracle_circuitOracle_eq
            (fun m hm hm₀ => (hπ m hm).2.2.2 hm₀) (by omega)
        dsimp only at hloc
        rw [hloc, IC.complete x r hrlen, hx]
        rfl
      have hcnt : coinCount (IC.cr * (x.length + 1) ^ IC.kr) (fun r =>
          let pkt := bmTuple3 x (encodeB2CircuitList π) r
          bmEvaluate vprog pkt (vct * (pkt.length + 2) ^ vkt) == some true) =
          2 ^ (IC.cr * (x.length + 1) ^ IC.kr) := by
        unfold coinCount
        rw [List.filter_eq_self.mpr hall, wordsOfLen_length]
      rw [hcnt]
      omega
    sound := fun x hx π => by
      have hsnd := IC.sound (patchOracle n₀ L (circuitOracle π)) x
      refine le_trans (le_of_eq ?_) hsnd
      congr 1
      refine coinCount_congr _ fun r => ?_
      dsimp only
      have hsp := hvspec (bmTuple3 x (encodeB2CircuitList π) r)
      simp only [bmTuple3_eq_pairWord, fstWord_pairWord, sndWord_pairWord] at hsp ⊢
      rw [hsp]
      have hpo : patchOracleW L n₀ (encodeB2CircuitList π) =
          patchOracle n₀ L (circuitOracle π) :=
        funext fun w => patchOracleW_encode L n₀ π w
      rw [hpo, hx]
      cases OracleTapeMachine.evaluate IC.prog (patchOracle n₀ L (circuitOracle π))
        (bmTuple2 x r) (IC.ct * ((bmTuple2 x r).length + 2) ^ IC.kt) with
      | none => rfl
      | some b => cases b <;> rfl }⟩

/-- **Downward Closure of `ClockedCircuitMA` along `ClockedLengthRegularReduction`:**
Pulls back a clocked `BinaryMachine` circuit MA protocol for `L` along a clocked length-regular
reduction `R : ClockedLengthRegularReduction K L` by running `R.red` on `x`, slicing Arthur's
coins to `M.cr * (|R.red x| + 1) ^ M.kr` via `padInputW`, and composing with `M.prog`. -/
theorem ClockedCircuitMA.ofClockedReduction {K L : Word → Bool}
    (M : ClockedCircuitMA L) (R : ClockedLengthRegularReduction K L) :
    ClockedInCircuitMA K := by
  let Mfn (z : Word) : Bool := (bmEvaluate M.prog z (M.ct * (z.length + 2) ^ M.kt)).getD false
  have hMfn_inP : InBM_P Mfn := by
    refine ⟨M.prog, M.ct, M.kt, fun z => ?_⟩
    obtain ⟨b, hb⟩ := M.total z
    simp [Mfn, hb]
  have hMfn_core : CorePolyTimeFn (fun z => [Mfn z]) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr (inBM_P_to_bmPolyTimeFn_bool hMfn_inP)
  have hR_core : CorePolyTimeFn R.red := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr R.hbm
  have hRx : CorePolyTimeFn (fun pkt => R.red (fstWord pkt)) := core_comp hR_core core_fst
  have hCoinBud : CorePolyTimeFn (fun pkt =>
      List.replicate (M.cr * ((R.red (fstWord pkt)).length + 1) ^ M.kr) true) := by
    cases hcr : M.cr with
    | zero => exact (core_const []).of_eq fun _ => by simp
    | succ cr' =>
        exact (core_polyBudget_of (core_const (List.replicate cr' true)) hRx M.kr).of_eq fun _ => by
          simp
  have hSliceR : CorePolyTimeFn (fun pkt =>
      padInput (M.cr * ((R.red (fstWord pkt)).length + 1) ^ M.kr) (sndWord (sndWord pkt))) :=
    (core_comp core_padInputW (core_pair hCoinBud (core_snd_of core_snd))).of_eq fun pkt => by
      simp [padInputW_replicate]
  have hTrans : CorePolyTimeFn (fun pkt =>
      bmTuple3 (R.red (fstWord pkt)) (fstWord (sndWord pkt))
        (padInput (M.cr * ((R.red (fstWord pkt)).length + 1) ^ M.kr) (sndWord (sndWord pkt)))) :=
    core_pair hRx (core_pair (core_fst_of core_snd) hSliceR)
  have hComp := core_comp hMfn_core hTrans
  obtain ⟨vprog, vct, vkt, hvspec⟩ :=
    bmPolyTimeFn_bool_to_inBM_P ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hComp)
  obtain ⟨cL, kL, hlen_bd⟩ := R.hpoly
  let cr' := M.cr * (cL + 1) ^ M.kr
  let kr' := kL * M.kr
  let cw' := M.cw * (cL + 1) ^ M.kw
  let kw' := kL * M.kw
  have hcoin_le : ∀ n : Nat, M.cr * (R.lenMap n + 1) ^ M.kr ≤ cr' * (n + 1) ^ kr' := by
    intro n
    have h1 := succ_le_of_polyBound hlen_bd n
    have h2 := Nat.pow_le_pow_left h1 M.kr
    rw [Nat.mul_pow, ← Nat.pow_mul] at h2
    dsimp only [cr', kr']
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left M.cr h2
  have hwit_le : ∀ n : Nat, M.cw * (R.lenMap n + 1) ^ M.kw ≤ cw' * (n + 1) ^ kw' := by
    intro n
    have h1 := succ_le_of_polyBound hlen_bd n
    have h2 := Nat.pow_le_pow_left h1 M.kw
    rw [Nat.mul_pow, ← Nat.pow_mul] at h2
    dsimp only [cw', kw']
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left M.cw h2
  have hEvalEq : ∀ (x : Word) (π : List B2Circuit) (r : Word),
      (let pkt := bmTuple3 x (encodeB2CircuitList π) r
       bmEvaluate vprog pkt (vct * (pkt.length + 2) ^ vkt) == some true) =
      (let r' := padInput (M.cr * ((R.red x).length + 1) ^ M.kr) r
       let pkt' := bmTuple3 (R.red x) (encodeB2CircuitList π) r'
       bmEvaluate M.prog pkt' (M.ct * (pkt'.length + 2) ^ M.kt) == some true) := by
    intro x π r
    dsimp only
    have hsp := hvspec (bmTuple3 x (encodeB2CircuitList π) r)
    simp only [bmTuple3_eq_pairWord, fstWord_pairWord, sndWord_pairWord] at hsp
    simp only [bmTuple3_eq_pairWord]
    rw [hsp]
    obtain ⟨b, hb⟩ := M.total (bmTuple3 (R.red x) (encodeB2CircuitList π)
      (padInput (M.cr * ((R.red x).length + 1) ^ M.kr) r))
    rw [bmTuple3_eq_pairWord] at hb
    simp only [Mfn, hb, Option.getD_some]
  refine ⟨{
    prog := vprog
    cr := cr'
    kr := kr'
    cw := cw'
    kw := kw'
    ct := vct
    kt := vkt
    total := fun z => ⟨_, hvspec z⟩
    complete := fun x hx => by
      rw [R.correct x] at hx
      obtain ⟨π, hsz, henc, hacc⟩ := M.complete (R.red x) hx
      rw [R.len_eq x] at hsz henc hacc
      refine ⟨π, le_trans hsz (hwit_le x.length), le_trans henc (hwit_le x.length), ?_⟩
      let Pinner : Word → Bool := fun r' =>
        let pkt' := bmTuple3 (R.red x) (encodeB2CircuitList π) r'
        bmEvaluate M.prog pkt' (M.ct * (pkt'.length + 2) ^ M.kt) == some true
      have hcongr : coinCount (cr' * (x.length + 1) ^ kr') (fun r =>
          let pkt := bmTuple3 x (encodeB2CircuitList π) r
          bmEvaluate vprog pkt (vct * (pkt.length + 2) ^ vkt) == some true) =
          coinCount (cr' * (x.length + 1) ^ kr')
            (fun r => Pinner (padInput (M.cr * (R.lenMap x.length + 1) ^ M.kr) r)) := by
        refine coinCount_congr _ fun r => ?_
        dsimp only [Pinner]
        rw [hEvalEq x π r, R.len_eq x]
      rw [hcongr, coinCount_padInput_eq (hcoin_le x.length) Pinner]
      have hpow : 2 ^ (cr' * (x.length + 1) ^ kr') =
          2 ^ (cr' * (x.length + 1) ^ kr' - M.cr * (R.lenMap x.length + 1) ^ M.kr) *
          2 ^ (M.cr * (R.lenMap x.length + 1) ^ M.kr) := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (hcoin_le x.length)]
      rw [hpow]
      have hmul := Nat.mul_le_mul_left
        (2 ^ (cr' * (x.length + 1) ^ kr' - M.cr * (R.lenMap x.length + 1) ^ M.kr)) hacc
      linarith
    sound := fun x hx π => by
      rw [R.correct x] at hx
      have hsnd := M.sound (R.red x) hx π
      rw [R.len_eq x] at hsnd
      let Pinner : Word → Bool := fun r' =>
        let pkt' := bmTuple3 (R.red x) (encodeB2CircuitList π) r'
        bmEvaluate M.prog pkt' (M.ct * (pkt'.length + 2) ^ M.kt) == some true
      have hcongr : coinCount (cr' * (x.length + 1) ^ kr') (fun r =>
          let pkt := bmTuple3 x (encodeB2CircuitList π) r
          bmEvaluate vprog pkt (vct * (pkt.length + 2) ^ vkt) == some true) =
          coinCount (cr' * (x.length + 1) ^ kr')
            (fun r => Pinner (padInput (M.cr * (R.lenMap x.length + 1) ^ M.kr) r)) := by
        refine coinCount_congr _ fun r => ?_
        dsimp only [Pinner]
        rw [hEvalEq x π r, R.len_eq x]
      rw [hcongr, coinCount_padInput_eq (hcoin_le x.length) Pinner]
      have hpow : 2 ^ (cr' * (x.length + 1) ^ kr') =
          2 ^ (cr' * (x.length + 1) ^ kr' - M.cr * (R.lenMap x.length + 1) ^ M.kr) *
          2 ^ (M.cr * (R.lenMap x.length + 1) ^ M.kr) := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (hcoin_le x.length)]
      rw [hpow]
      have hmul := Nat.mul_le_mul_left
        (2 ^ (cr' * (x.length + 1) ^ kr' - M.cr * (R.lenMap x.length + 1) ^ M.kr)) hsnd
      linarith }⟩

/-- **Re-Anchored BFNW Collapse from the Complete Language:**
If the clocked checkable `EXP`-complete language has polynomial-size `B2Circuit`s almost
everywhere, then every language in `EXP` belongs to `ClockedInCircuitMA`. -/
theorem clocked_complete_in_ppoly_implies_class_in_ma {EXP : (Word → Bool) → Prop}
    (H : ClockedHasExpCompleteChecker EXP) {c k : Nat}
    (hL : SizeAE H.L (fun m => c * (m + 1) ^ k)) :
    ∀ K : Word → Bool, EXP K → ClockedInCircuitMA K := by
  intro K hK
  obtain ⟨M⟩ := clocked_instanceChecker_and_polySize_implies_ma H.checker hL
  obtain ⟨R⟩ := H.hard K hK
  exact M.ofClockedReduction R

/-- **Re-Anchored `EXP ⊆ P/poly ⇒ EXP ⊆ ClockedInCircuitMA`:**
Babai–Fortnow–Nisan–Wigderson (1993) publishable-proofs collapse on genuinely clocked
`BinaryMachine` / `OracleTapeMachine` verifiers. -/
theorem clocked_exp_in_ppoly_implies_exp_in_ma {EXP : (Word → Bool) → Prop}
    (H : ClockedHasExpCompleteChecker EXP) (hP : ClassInPPolyAE EXP) :
    ∀ K : Word → Bool, EXP K → ClockedInCircuitMA K := by
  obtain ⟨c, k, hL⟩ := hP H.L H.mem
  exact clocked_complete_in_ppoly_implies_class_in_ma H hL

/-- **Re-Anchored BFNW Main Dichotomy (Single Root):**
Either every language in `EXP` has clocked publishable proofs (`ClockedInCircuitMA`), or
infinitely-often subexponential derandomization with root parameter `k` holds. -/
theorem clocked_bfnw_main_dichotomy {EXP : (Word → Bool) → Prop}
    (H : ClockedHasExpCompleteChecker EXP) {k : Nat} (hk : 1 ≤ k) {sz : Nat → Nat}
    {c e : Nat} (A : BFNWAmplifier H.L k sz (fun m => c * (m + 1) ^ e)) :
    (∀ K : Word → Bool, EXP K → ClockedInCircuitMA K) ∨ IoSubexpDerandomizes k sz := by
  rcases bfnw_dichotomy hk A with hS | hD
  · exact Or.inl (clocked_complete_in_ppoly_implies_class_in_ma H hS)
  · exact Or.inr hD

/-- **Re-Anchored BFNW Main Dichotomy (All Roots):**
Either `EXP ⊆ ClockedInCircuitMA`, or for every `k ≥ 1` randomized circuits yield
infinitely-often simulations with seed length `m^{1/k}`. -/
theorem clocked_bfnw_main_dichotomy_all_roots {EXP : (Word → Bool) → Prop}
    (H : ClockedHasExpCompleteChecker EXP) (sz : Nat → Nat → Nat) (c e : Nat → Nat)
    (A : ∀ k, 1 ≤ k → BFNWAmplifier H.L k (sz k) (fun m => c k * (m + 1) ^ e k)) :
    (∀ K : Word → Bool, EXP K → ClockedInCircuitMA K) ∨
      ∀ k, 1 ≤ k → IoSubexpDerandomizes k (sz k) := by
  by_cases hMA : ∀ K : Word → Bool, EXP K → ClockedInCircuitMA K
  · exact Or.inl hMA
  · refine Or.inr fun k hk => ?_
    rcases clocked_bfnw_main_dichotomy H hk (A k hk) with h | h
    · exact absurd h hMA
    · exact h

/-- **Genuinely Non-Vacuous Clocked Contrapositive (`clocked_not_ma_implies_io_subexp`):**
If `EXP ⊄ ClockedInCircuitMA` (a satisfiable premise witnessed by
`bfnw_clocked_not_ma_premise_inhabited`), then for every `k ≥ 1` infinitely-often
subexponential derandomization holds. -/
theorem clocked_not_ma_implies_io_subexp {EXP : (Word → Bool) → Prop}
    (H : ClockedHasExpCompleteChecker EXP) (sz : Nat → Nat → Nat) (c e : Nat → Nat)
    (A : ∀ k, 1 ≤ k → BFNWAmplifier H.L k (sz k) (fun m => c k * (m + 1) ^ e k))
    (hnot : ¬ ∀ K : Word → Bool, EXP K → ClockedInCircuitMA K) :
    ∀ k, 1 ≤ k → IoSubexpDerandomizes k (sz k) := by
  rcases clocked_bfnw_main_dichotomy_all_roots H sz c e A with h | h
  · exact absurd h hnot
  · exact h

end ReAnchoredBFNW

end PNP.ClockedBFNWPublishableProofsRepairCore

