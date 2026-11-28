/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TFNPUniversalQ4
import PNP.OracleComplexityClasses
import PNP.ArithmeticOracleCore
import PNP.ArithmeticOracleSchedule

/-! # Bit-Length-Clocked `TFNP` Universal `Q4` and Switched `PPP^O` Separation

In `PNP.TFNPUniversalQ4`, the polynomial runtime of an `OracleRAM` solver or verifier on
input `x` is clocked by `c * (x + 1)^k` in the *numeric* value of `x`. When `x` encodes
a binary string `w ∈ {0, 1}^n` (for example via dyadic ranking `wordRank w ≈ 2^n` or HFS
word coding), numeric `(x + 1)^k` is exponential `2^{Ω(n)}` in the bit-length `n = |w|`.
By contrast, `PNP.OracleTapeMachine`, `PNP.OracleComplexityClasses`, and
`PNP.ArithmeticOracleCore` measure runtime in actual transitions bounded by `c * (|x| + 2)^k`.

This module bridges both models to genuine **bit-length** polynomial complexity `c * (|x| + 2)^k`:

1. **Section 1 — Physical `OracleTapeMachine` Bit-Length `TFNP^A` (`ℕ`):**
   - Extends `OracleTapeMachine.evalCode` with `evalWordCode` (reading the contiguous binary
     output word on the halted work tape) and proves physical work-tape length conservation
     (`|y| ≤ |x| + fuel`).
   - Defines `BitLengthTFNPVerifier`, `BitLengthTFNPSolver`, bounded-witness totality
     `∀ x, ∃ y, |y| ≤ B(|x|) ∧ Verifies A x y`, and the two-sided bit-length Levin
     universal search solver `levinBitLengthSolve`, proving unconditionally in `ℕ` that
     it always finds a verified witness when total and simulates any bit-length-polynomial
     solver in genuine bit-length polynomial cost `O((|x| + 2)^{k'})`
     (`nat_bitLength_tfnp_q4_unconditional`).
   - Instantiates a bit-length `PPP^A` collision search problem on `{0, 1}^{|x|+1} → {0, 1}^{|x|}`
     and proves its totality by finite pigeonhole (`nat_bitLength_ppp_total`).

2. **Section 2 — `𝗜𝚺₁` / `Peano` Bit-Length Bridge (`ArithmeticOracleCore` & `HFSWordTable`):**
   - Arithmetizes `evalWordCodeV` over `ArithmeticOracleCore.execOracle` + `queryWordHFS` with
     exact standard-model correspondence (`evalWordCodeV_nat`).
   - Defines the `𝚺ᴬ₁` dyadic bit-length function `bitLen x := length (wordUnrankHFS x)`
     satisfying `2^{bitLen x} ≤ x + 1 < 2^{bitLen x + 1}` in every `𝗜𝚺₁` model, so
     `bitLen (wordRank w) = |w|` and `bitLen (2^n - 1) = n`.
   - Packages bounded-length `Π₂^0` `OracleTapeMachine` totality (`tmBitLengthSearchTotal`)
     and `PrenexBounded` solver certification (`tmBitLengthCert`).

3. **Section 3 — Arithmetized Bit-Length `TFNP_Q1`–`TFNP_Q4` & Universal `Q4` (`Peano`):**
   - Defines `BitLengthTFNP_Q1`–`BitLengthTFNP_Q4` using bit-length clocks `c * (bitLen x + 2)^k`
     and explicit witness-length bounds `bitLen y ≤ cV * (bitLen x + 2)^kV` over `OracleRAM`.
   - Proves `bitLength_tfnp_q4_unconditional` (relativized to any `Peano`-provably functional
     `𝚺ᴬ₁` oracle `ODef` and witnessed by `uTFNPCode vCode`) and the exact equivalence
     `bitLength_tfnp_q1_iff_uTFNP_clock_extraction`.

4. **Section 4 — Switched Bit-Length `PPP^O` Separation (`bitLength_ppp_switched_separation`):**
   - Constructs `vProgBitLenPPP`, a concrete `OracleRAM` verifier that computes `n = bitLen x`
     and `P = 2^n` by iterative doubling in `O(|x|)` steps and verifies a collision
     `π₁ y < π₂ y ≤ 2^n ∧ O n (π₁ y) = O n (π₂ y)` using `≤ 2` oracle queries in
     `≤ 13 * (bitLen x + 2)` steps (`vProgBitLenPPP_execV`), with witness bit-length
     `bitLen y ≤ 2 * bitLen x + 2`.
   - Constructs the consistency-switched oracle `switchedBLOracleDef` (using
     `ArithmeticPowerLaws.explicit_domination` at bit-length clock `c * (n + 2)^k`) and proves
     under `[Entailment.Consistent Peano]` the full bit-length structural separation
     `BitLengthTFNP_Q4 ∧ ¬BitLengthTFNP_Q1 ∧ ¬BitLengthTFNP_Q2 ∧ ¬BitLengthTFNP_Q3`,
     together with `Peano` unprovability of every standard polynomial clock for `uTFNPCode`
     and the corresponding `Heyting` double-negation, unprovability, and instability results.

**Scope boundary:** All theorems in Sections 1–4 are verified constructively inside Lean 4 with
only the three standard axioms `[propext, Quot.sound, Classical.choice]`. In `OracleRAM`, unit-cost
register arithmetic (`+`, `-`, `unpair`) is the base instruction set shared with
`PNP.TFNPUniversalQ4`, while Section 1 and Section 2 explicitly establish physical
`OracleTapeMachine` step bounds and `ArithmeticOracleCore` correspondence.
-/



namespace PNP.BitLengthTFNPBridge

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.OracleCircuit PNP.OracleTapeMachine PNP.CircuitClosureOracle PNP.OracleComplexityClasses
open PNP.HFSWordTable PNP.WordNormalization PNP.ArithmeticCoding
open PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws PNP.ArithmeticOracleCore
open PNP.ArithmeticRegisterExecution (pair_natCast)
open PNP.TFNPUniversalQ4
open PNP.FiniteObstruction PNP.ConstructivePrenex PNP.BoundedTranslation
open PNP.StandardRoot PNP.ReadingTranslation PNP.TranslationErasure PNP.SlowProgram

/-! ## Section 1: Physical `OracleTapeMachine` Bit-Length `TFNP^A` in `ℕ` -/

section PhysicalOracleTapeMachine

/-- Read the output binary word of a physical `OracleTapeMachine` after `fuel` steps:
returns `some (readQuery cfg.2.1.2.2)` when the machine has halted with `some true` under
the work-tape head (signaling a valid witness word written immediately to the right of the
head), and `none` otherwise. -/
def evalWordCode (e : Nat) (A : Word → Bool) (xs : Word) (fuel : Nat) : Option Word :=
  let p := decodeProgram e
  let cfg := OracleTapeMachine.run p A fuel (OracleTapeMachine.initial xs)
  match OracleFuel.output (OracleTapeMachine.machine p) cfg with
  | some true => some (OracleTapeMachine.readQuery cfg.2.1.2.2)
  | _ => none

/-- Helper: `cells` of a mapped Boolean word equals its length. -/
private theorem cells_map_some (xs : Word) :
    OracleTapeMachine.cells (xs.map some) = xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [OracleTapeMachine.cells, ih]

/-- Helper: initial work-tape weight equals `xs.length`. -/
private theorem weight_initial_work (xs : Word) :
    OracleTapeMachine.weight (OracleTapeMachine.initial xs).2.1 = xs.length := by
  cases xs with
  | nil => rfl
  | cons b xs =>
      simp [OracleTapeMachine.initial, BinaryMachine.initial, OracleTapeMachine.weight,
        OracleTapeMachine.cells, cells_map_some]

/-- Helper: ordinary actions increase the work-tape weight by at most `1`. -/
private theorem ordinary_work_weight (op : Nat) (s t : OracleTapeMachine.Tapes)
    (h : OracleTapeMachine.ordinary op s = some t) :
    OracleTapeMachine.weight t.1 ≤ OracleTapeMachine.weight s.1 + 1 := by
  unfold OracleTapeMachine.ordinary at h
  split at h
  · obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact OracleTapeMachine.action_weight op s.1 u hu
  · obtain ⟨u, _, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    change OracleTapeMachine.weight s.1 ≤ OracleTapeMachine.weight s.1 + 1
    omega

/-- Work-tape weight increases by at most `1` per transition of `OracleTapeMachine.run`. -/
private theorem run_work_weight_le (p : OracleTapeMachine.Program) (A : Word → Bool) :
    ∀ (t : Nat) (s : OracleTapeMachine.Config),
      OracleTapeMachine.weight (OracleTapeMachine.run p A t s).2.1 ≤
        OracleTapeMachine.weight s.2.1 + t := by
  intro t
  induction t with
  | zero => intro s; simp only [OracleTapeMachine.run, Nat.add_zero, le_refl]
  | succ t ih =>
      intro s
      unfold OracleTapeMachine.run
      cases hm : OracleTapeMachine.machine p s with
      | halt _ => exact Nat.le_add_right _ _
      | step d =>
          have hstep : OracleTapeMachine.weight d.2.1 ≤ OracleTapeMachine.weight s.2.1 + 1 := by
            unfold OracleTapeMachine.machine at hm
            cases hl : OracleTapeMachine.lookup p s with
            | none => simp only [hl] at hm; cases hm
            | some ins =>
                simp only [hl] at hm
                by_cases h0 : ins.2.2 = 0
                · simp only [h0, ↓reduceIte] at hm; cases hm
                · by_cases h11 : ins.2.2 = 11
                  · simp only [h11, ↓reduceIte] at hm; split_ifs at hm
                  · simp only [h0, h11, ite_false] at hm
                    split_ifs at hm
                    cases ho : OracleTapeMachine.ordinary ins.2.2 s.2 with
                    | none => simp only [ho] at hm; cases hm
                    | some tp =>
                        simp only [ho] at hm; cases hm
                        exact ordinary_work_weight ins.2.2 s.2 tp ho
          exact (ih d).trans (by clear * - hstep; omega)
      | query q next =>
          have hq : OracleTapeMachine.weight (next (A q)).2.1 = OracleTapeMachine.weight s.2.1 := by
            unfold OracleTapeMachine.machine at hm
            cases hl : OracleTapeMachine.lookup p s with
            | none => simp only [hl] at hm; cases hm
            | some ins =>
                simp only [hl] at hm
                by_cases h0 : ins.2.2 = 0
                · simp only [h0, ↓reduceIte] at hm; cases hm
                · by_cases h11 : ins.2.2 = 11
                  · simp only [h11, ↓reduceIte] at hm
                    split_ifs at hm
                    · obtain ⟨_, hfn⟩ := OracleFuel.Instruction.query.inj hm
                      exact congrArg (fun cfg => OracleTapeMachine.weight cfg.2.1) (congrFun hfn (A q)).symm
                    · cases hm; rfl
                  · simp only [h0, h11, ite_false] at hm
                    split_ifs at hm
                    cases ho : OracleTapeMachine.ordinary ins.2.2 s.2 <;> simp only [ho] at hm <;> cases hm
          have hrec := ih (next (A q))
          rw [hq] at hrec
          exact hrec.trans (Nat.le_add_right _ 1)

/-- Monotonicity of `evalWordCode` with respect to fuel: once halted with `some true`,
increasing the step budget preserves the exact output word. -/
theorem evalWordCode_mono {e : Nat} {A : Word → Bool} {xs y : Word} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : evalWordCode e A xs t₁ = some y) :
    evalWordCode e A xs t₂ = some y := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold evalWordCode at h ⊢
  dsimp only at h ⊢
  set p := decodeProgram e
  set c₁ := OracleTapeMachine.run p A t₁ (OracleTapeMachine.initial xs)
  rw [CircuitClosureOracle.run_add p A t₁ u (OracleTapeMachine.initial xs)]
  cases hm : OracleTapeMachine.machine p c₁ with
  | halt ob =>
      have hout : OracleFuel.output (OracleTapeMachine.machine p) c₁ = ob := by
        simp [OracleFuel.output, hm]
      rw [hout] at h
      cases ob with
      | none => simp at h
      | some b =>
          cases b with
          | false => simp at h
          | true =>
              rw [CircuitClosureOracle.run_halted p A u c₁ (some true) hm, hout]
              exact h
  | step _ | query _ _ =>
      have hout : OracleFuel.output (OracleTapeMachine.machine p) c₁ = none := by
        simp [OracleFuel.output, hm]
      rw [hout] at h
      simp at h

/-- Physical tape-cell conservation for `evalWordCode`: any output word `y` produced
within `fuel` steps has bit-length `|y| ≤ |xs| + fuel`. -/
theorem evalWordCode_length_le {e : Nat} {A : Word → Bool} {xs y : Word} {fuel : Nat}
    (h : evalWordCode e A xs fuel = some y) :
    y.length ≤ xs.length + fuel := by
  unfold evalWordCode at h
  dsimp only at h
  set p := decodeProgram e
  set cfg := OracleTapeMachine.run p A fuel (OracleTapeMachine.initial xs)
  cases ho : OracleFuel.output (OracleTapeMachine.machine p) cfg with
  | none => simp [ho] at h
  | some b =>
      cases b with
      | false => simp [ho] at h
      | true =>
          simp only [ho] at h
          obtain rfl := Option.some.inj h
          have h1 := OracleTapeMachine.readQuery_length_le cfg.2.1.2.2
          have h2 : OracleTapeMachine.cells cfg.2.1.2.2 ≤ OracleTapeMachine.weight cfg.2.1 := by
            simp [OracleTapeMachine.weight]
            cases cfg.2.1.2.1 <;> simp [OracleTapeMachine.cells]
            omega
          have h3 := run_work_weight_le p A fuel (OracleTapeMachine.initial xs)
          rw [weight_initial_work] at h3
          exact h1.trans (h2.trans h3)

/-- A bit-length-clocked `TFNP^A` verifier over physical `OracleTapeMachine`s.
`vCode` encodes the verifier machine; on `(x, y)` encoded via `pairWord x y`, it is clocked
at `cV * (|pairWord x y| + 2)^kV` steps and enforces witness bit-length `|y| ≤ cV * (|x| + 2)^kV`. -/
structure BitLengthTFNPVerifier where
  vCode : Nat
  cV : Nat
  kV : Nat

namespace BitLengthTFNPVerifier

/-- Polynomial witness bit-length bound `B(|x|) = cV * (|x| + 2)^kV`. -/
def witnessBound (V : BitLengthTFNPVerifier) (x : Word) : Nat :=
  V.cV * (x.length + 2) ^ V.kV

/-- Physical verifier step budget `cV * (|pairWord x y| + 2)^kV` on `(x, y)`. -/
def verifierFuel (V : BitLengthTFNPVerifier) (x y : Word) : Nat :=
  V.cV * ((pairWord x y).length + 2) ^ V.kV

/-- Uniform polynomial bound in `|x| + 2` covering `verifierFuel` for all witnesses
within `witnessBound V x`. -/
def verifierFuelInX (V : BitLengthTFNPVerifier) (x : Word) : Nat :=
  V.cV * (V.cV + 3) ^ V.kV * (x.length + 2) ^ (V.kV * V.kV + V.kV)

/-- Whenever `|y| ≤ V.witnessBound x`, the verifier step budget `V.verifierFuel x y`
is bounded by a polynomial in `|x| + 2` alone. -/
theorem verifierFuel_le_verifierFuelInX (V : BitLengthTFNPVerifier) {x y : Word}
    (hy : y.length ≤ V.witnessBound x) :
    V.verifierFuel x y ≤ V.verifierFuelInX x := by
  unfold verifierFuel verifierFuelInX witnessBound at *
  by_cases hk : V.kV = 0
  · simp [hk]
  · have h1 : 1 ≤ (x.length + 2) ^ V.kV := Nat.one_le_pow V.kV (x.length + 2) (by omega)
    have hpair : (pairWord x y).length + 2 ≤ (V.cV + 3) * (x.length + 2) ^ V.kV := by
      rw [pairWord_length]
      have hp : x.length + 2 ≤ (x.length + 2) ^ V.kV := Nat.le_self_pow hk (x.length + 2)
      calc 2 * x.length + y.length + 1 + 2
          = (2 * x.length + 3) + y.length := by omega
        _ ≤ 3 * (x.length + 2) + V.cV * (x.length + 2) ^ V.kV :=
            Nat.add_le_add (by omega) hy
        _ ≤ 3 * (x.length + 2) ^ V.kV + V.cV * (x.length + 2) ^ V.kV :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 3 hp) _
        _ = (V.cV + 3) * (x.length + 2) ^ V.kV := by ring
    have hpow : ((pairWord x y).length + 2) ^ V.kV ≤
        (V.cV + 3) ^ V.kV * ((x.length + 2) ^ V.kV) ^ V.kV := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left hpair V.kV
    have hmul : ((x.length + 2) ^ V.kV) ^ V.kV ≤ (x.length + 2) ^ (V.kV * V.kV + V.kV) := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    calc V.cV * ((pairWord x y).length + 2) ^ V.kV
        ≤ V.cV * ((V.cV + 3) ^ V.kV * ((x.length + 2) ^ V.kV) ^ V.kV) := Nat.mul_le_mul_left _ hpow
      _ ≤ V.cV * ((V.cV + 3) ^ V.kV * (x.length + 2) ^ (V.kV * V.kV + V.kV)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmul)
      _ = V.cV * (V.cV + 3) ^ V.kV * (x.length + 2) ^ (V.kV * V.kV + V.kV) := by ring

/-- Boolean acceptance predicate for `V` relative to `A`: `y` satisfies the bit-length
bound `|y| ≤ V.witnessBound x` and `evalCode V.vCode A (pairWord x y) (V.verifierFuel x y) = some true`. -/
def verifies (V : BitLengthTFNPVerifier) (A : Word → Bool) (x y : Word) : Bool :=
  decide (y.length ≤ V.witnessBound x) &&
    (evalCode V.vCode A (pairWord x y) (V.verifierFuel x y) == some true)

/-- Unpacked correctness criterion characterizing `verifies V A x y = true`. -/
theorem verifies_iff (V : BitLengthTFNPVerifier) (A : Word → Bool) (x y : Word) :
    V.verifies A x y = true ↔
      y.length ≤ V.witnessBound x ∧
      evalCode V.vCode A (pairWord x y) (V.verifierFuel x y) = some true := by
  simp [verifies]

/-- Clocked halting of `V` on all bounded-length candidate witnesses. -/
def isClocked (V : BitLengthTFNPVerifier) (A : Word → Bool) : Prop :=
  ∀ x y : Word, y.length ≤ V.witnessBound x →
    (evalCode V.vCode A (pairWord x y) (V.verifierFuel x y)).isSome = true

/-- Bounded-length `Π₂^0` totality specification for `V` relative to `A`. -/
def isTotal (V : BitLengthTFNPVerifier) (A : Word → Bool) : Prop :=
  ∀ x : Word, ∃ y : Word, y.length ≤ V.witnessBound x ∧ V.verifies A x y = true

end BitLengthTFNPVerifier

/-- A bit-length-clocked `OracleTapeMachine` solver `(e, c, k)` running in
`c * (|x| + 2)^k` physical tape transitions. -/
structure BitLengthTFNPSolver where
  e : Nat
  c : Nat
  k : Nat

/-- `S` solves `V` relative to `A` in genuine bit-length polynomial time `S.c * (|x| + 2)^S.k`. -/
def BitLengthTFNPSolver.solves (S : BitLengthTFNPSolver) (V : BitLengthTFNPVerifier)
    (A : Word → Bool) : Prop :=
  ∀ x : Word, ∃ y : Word,
    evalWordCode S.e A x (S.c * (x.length + 2) ^ S.k) = some y ∧
    V.verifies A x y = true

/-- Check candidate machine `e` with fuel `s` and brute-force witness `wordUnrank s` at stage `s`:
Side 1 runs `evalWordCode e A x s` for every `e ≤ s` and verifies the output;
Side 2 tests the `s`-th binary string `wordUnrank s` directly against `V`. -/
def levinBitLengthStage (V : BitLengthTFNPVerifier) (A : Word → Bool) (x : Word)
    (s : Nat) : Option Word :=
  let simHit := (List.range (s + 1)).findSome? fun e =>
    match evalWordCode e A x s with
    | some y => if V.verifies A x y then some y else none
    | none => none
  match simHit with
  | some y => some y
  | none =>
      let y := wordUnrank s
      if V.verifies A x y then some y else none

/-- Physical `OracleTapeMachine` step cost charged at a single stage `s`:
simulating `s + 1` candidate machines for `s` steps each, running up to `s + 2` verifier calls
each bounded by `V.verifierFuelInX x`, plus decoding overhead bounded by `(s + 1)`. -/
def levinStageStepCost (V : BitLengthTFNPVerifier) (x : Word) (s : Nat) : Nat :=
  (s + 1) * (s + V.verifierFuelInX x + 1) + V.verifierFuelInX x + 1

/-- Two-sided bit-length Levin universal search bounded by `limit` stages, returning
`(witness, totalSimulatedSteps)`. -/
def levinBitLengthSearchBounded (V : BitLengthTFNPVerifier) (A : Word → Bool) (x : Word) :
    Nat → Option Word × Nat
  | 0 => (none, 0)
  | s + 1 =>
      match levinBitLengthSearchBounded V A x s with
      | (some y, cost) => (some y, cost)
      | (none, cost) =>
          let stepCost := levinStageStepCost V x s
          match levinBitLengthStage V A x s with
          | some y => (some y, cost + stepCost)
          | none => (none, cost + stepCost)

/-- Total fallback stage cap `2^(V.witnessBound x + 1)` covering all binary strings
up to length `V.witnessBound x`. -/
def levinFallbackCap (V : BitLengthTFNPVerifier) (x : Word) : Nat :=
  2 ^ (V.witnessBound x + 1)

/-- Canonical two-sided bit-length Levin universal search solver for `(V, A, x)`. -/
def levinBitLengthSolve (V : BitLengthTFNPVerifier) (A : Word → Bool) (x : Word) :
    Option Word × Nat :=
  levinBitLengthSearchBounded V A x (levinFallbackCap V x)

private theorem levinBitLengthSearchBounded_sound {V : BitLengthTFNPVerifier} {A : Word → Bool}
    {x y : Word} :
    ∀ {limit cost : Nat},
      levinBitLengthSearchBounded V A x limit = (some y, cost) →
      V.verifies A x y = true := by
  intro limit
  induction limit with
  | zero => simp [levinBitLengthSearchBounded]
  | succ s ih =>
      intro cost h
      unfold levinBitLengthSearchBounded at h
      cases hprev : levinBitLengthSearchBounded V A x s with
      | mk oy cprev =>
          rw [hprev] at h
          cases oy with
          | some y0 =>
              simp only [Prod.mk.injEq, Option.some.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact ih hprev
          | none =>
              dsimp only at h
              cases hst : levinBitLengthStage V A x s with
              | none => simp [hst] at h
              | some y1 =>
                  simp only [hst, Prod.mk.injEq, Option.some.injEq] at h
                  rcases h with ⟨rfl, _⟩
                  unfold levinBitLengthStage at hst
                  cases hsim : (List.range (s + 1)).findSome?
                      (fun e => match evalWordCode e A x s with
                        | some y => if V.verifies A x y = true then some y else none
                        | none => none) with
                  | some y2 =>
                      rw [hsim] at hst
                      simp only [Option.some.injEq] at hst
                      subst y2
                      obtain ⟨e, _, he⟩ := List.exists_of_findSome?_eq_some hsim
                      cases hev : evalWordCode e A x s with
                      | none => simp [hev] at he
                      | some y3 =>
                          simp only [hev] at he
                          split_ifs at he with hv
                          cases he
                          exact hv
                  | none =>
                      rw [hsim] at hst
                      dsimp only at hst
                      split_ifs at hst with hv
                      cases hst
                      exact hv

private theorem levinBitLengthSearchBounded_cost_le {V : BitLengthTFNPVerifier} {A : Word → Bool}
    {x : Word} :
    ∀ (s : Nat) (oy : Option Word) (cost : Nat),
      levinBitLengthSearchBounded V A x s = (oy, cost) →
      cost ≤ ∑ i ∈ Finset.range s, levinStageStepCost V x i := by
  intro s
  induction s with
  | zero =>
      intro oy cost h
      simp [levinBitLengthSearchBounded] at h
      omega
  | succ k ih =>
      intro oy cost h
      unfold levinBitLengthSearchBounded at h
      cases hk : levinBitLengthSearchBounded V A x k with
      | mk oyk ck =>
          rw [hk] at h
          have hck := ih oyk ck hk
          cases oyk with
          | some yk =>
              simp only [Prod.mk.injEq] at h
              rw [← h.2]
              exact hck.trans (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ k)))
          | none =>
              dsimp only at h
              cases hst : levinBitLengthStage V A x k with
              | some _ =>
                  simp only [hst, Prod.mk.injEq] at h
                  rw [← h.2, Finset.sum_range_succ]
                  omega
              | none =>
                  simp only [hst, Prod.mk.injEq] at h
                  rw [← h.2, Finset.sum_range_succ]
                  omega

private theorem levinBitLengthSearchBounded_complete {V : BitLengthTFNPVerifier} {A : Word → Bool}
    {x : Word} {s limit : Nat} (hs : s < limit)
    (hhit : (levinBitLengthStage V A x s).isSome = true) :
    ∃ y cost,
      levinBitLengthSearchBounded V A x limit = (some y, cost) ∧
      cost ≤ ∑ i ∈ Finset.range (s + 1), levinStageStepCost V x i := by
  induction limit with
  | zero => omega
  | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
      · obtain ⟨y, c, hy, hc⟩ := ih hlt
        refine ⟨y, c, ?_, hc⟩
        simp [levinBitLengthSearchBounded, hy]
      · cases hprev : levinBitLengthSearchBounded V A x s with
        | mk oy cost0 =>
            have hcost0 := levinBitLengthSearchBounded_cost_le s oy cost0 hprev
            cases oy with
            | some y0 =>
                refine ⟨y0, cost0, ?_, hcost0.trans (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ s)))⟩
                simp [levinBitLengthSearchBounded, hprev]
            | none =>
                obtain ⟨y1, hy1⟩ := Option.isSome_iff_exists.mp hhit
                refine ⟨y1, cost0 + levinStageStepCost V x s, ?_, ?_⟩
                · simp [levinBitLengthSearchBounded, hprev, hy1]
                · rw [Finset.sum_range_succ]
                  omega

/-- **Unconditional Bit-Length Universal `Q4` in `ℕ` (Physical `OracleTapeMachine`):**
1. *(Unconditional Totality & Soundness)* Whenever `V` is bit-length total relative to `A`,
   `levinBitLengthSolve V A x` always halts with a verified witness `y` (`|y| ≤ V.witnessBound x`).
2. *(Unconditional Bit-Length Polynomial Simulation)* Whenever ANY bit-length-polynomial
   `OracleTapeMachine` solver `S = (e₀, c₀, k₀)` exists for `(V, A)`, `levinBitLengthSolve V A x`
   succeeds within explicit bit-length polynomial simulation step cost `C' * (|x| + 2)^{K'}`! -/
theorem nat_bitLength_tfnp_q4_unconditional (V : BitLengthTFNPVerifier) (A : Word → Bool) :
    (V.isTotal A → ∀ x : Word, ∃ y cost,
      levinBitLengthSolve V A x = (some y, cost) ∧ V.verifies A x y = true) ∧
    (∀ S : BitLengthTFNPSolver, S.solves V A →
      ∃ C K : Nat, ∀ x : Word, ∃ y cost,
        levinBitLengthSolve V A x = (some y, cost) ∧
        V.verifies A x y = true ∧
        cost ≤ C * (x.length + 2) ^ K) := by
  have hlt_fallback : ∀ {y : Word} (x : Word), y.length ≤ V.witnessBound x →
      wordRank y < levinFallbackCap V x := fun {y} x hy => by
    have hwb := (wordRank_bounds y).2
    have hpow : 2 ^ (y.length + 1) ≤ 2 ^ (V.witnessBound x + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.succ_le_succ hy)
    unfold levinFallbackCap; omega
  have hstage_fb : ∀ (x : Word) {y : Word}, V.verifies A x y = true →
      (levinBitLengthStage V A x (wordRank y)).isSome = true := fun x {y} hy => by
    unfold levinBitLengthStage
    cases hsim : (List.range (wordRank y + 1)).findSome?
        (fun e => match evalWordCode e A x (wordRank y) with
          | some y => if V.verifies A x y = true then some y else none
          | none => none) with
    | some _ => rfl
    | none => simp only [wordUnrank_wordRank, hy, ↓reduceIte, Option.isSome_some]
  constructor
  · intro hTot x
    obtain ⟨yStar, hyLen, hyVer⟩ := hTot x
    obtain ⟨y, cost, hy, _⟩ := levinBitLengthSearchBounded_complete (hlt_fallback x hyLen) (hstage_fb x hyVer)
    exact ⟨y, cost, hy, levinBitLengthSearchBounded_sound hy⟩
  · intro S hS
    let M0 := S.e + S.c + V.cV + 2
    let KV := V.kV * V.kV + V.kV
    let K := 3 * S.k + KV
    let C := 2 * M0 ^ 3 * (V.cV * (V.cV + 3) ^ V.kV + 2)
    refine ⟨C, K, fun x => ?_⟩
    obtain ⟨y0, he0, hv0⟩ := hS x
    let s0 := max S.e (S.c * (x.length + 2) ^ S.k)
    have hy0Len : y0.length ≤ V.witnessBound x := ((V.verifies_iff A x y0).mp hv0).1
    have hEvalS0 : evalWordCode S.e A x s0 = some y0 := evalWordCode_mono (le_max_right _ _) he0
    have hsFallback : ∃ sHit ≤ s0, (levinBitLengthStage V A x sHit).isSome = true ∧
        sHit < levinFallbackCap V x := by
      by_cases hlt : s0 < levinFallbackCap V x
      · have hhitS0 : (levinBitLengthStage V A x s0).isSome = true := by
          unfold levinBitLengthStage
          cases hsim : (List.range (s0 + 1)).findSome?
              (fun e => match evalWordCode e A x s0 with
                | some y => if V.verifies A x y = true then some y else none
                | none => none) with
          | some _ => rfl
          | none =>
              have hsome := List.findSome?_eq_none_iff.mp hsim S.e
                (List.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _)))
              simp only [hEvalS0, hv0, ↓reduceIte] at hsome; cases hsome
        exact ⟨s0, le_refl _, hhitS0, hlt⟩
      · have hwrLt := hlt_fallback x hy0Len
        exact ⟨wordRank y0, le_of_lt (lt_of_lt_of_le hwrLt (Nat.not_lt.mp hlt)), hstage_fb x hv0, hwrLt⟩
    obtain ⟨sHit, hsHit_le, hhit, hsLt⟩ := hsFallback
    obtain ⟨y, cost, hy, hcost⟩ := levinBitLengthSearchBounded_complete hsLt hhit
    refine ⟨y, cost, hy, levinBitLengthSearchBounded_sound hy, ?_⟩
    set L := x.length + 2
    have hLpos : 0 < L := Nat.succ_pos _
    have hL2 : 2 ≤ L := by dsimp only [L]; omega
    have hpowS : 1 ≤ L ^ S.k := Nat.one_le_pow S.k L hLpos
    have hpowKV : 1 ≤ L ^ KV := Nat.one_le_pow KV L hLpos
    have hM0ge1 : 1 ≤ M0 := by dsimp only [M0]; omega
    have hs0_bound : s0 + 1 ≤ M0 * L ^ S.k := by
      have h1 : S.e + 1 ≤ M0 * L ^ S.k :=
        (by dsimp only [M0]; clear * -; omega : S.e + 1 ≤ M0 * 1).trans (Nat.mul_le_mul_left _ hpowS)
      have h2 : S.c * L ^ S.k + 1 ≤ M0 * L ^ S.k := by
        have h' : S.c * L ^ S.k + 1 ≤ (S.c + 1) * L ^ S.k := by
          rw [Nat.add_mul, Nat.one_mul]; clear * - hpowS; omega
        exact h'.trans (Nat.mul_le_mul_right _ (by dsimp only [M0]; clear * -; omega))
      exact Nat.succ_le_of_lt (Nat.max_lt.mpr ⟨Nat.lt_of_succ_le h1, Nat.lt_of_succ_le h2⟩)
    set CV := V.cV * (V.cV + 3) ^ V.kV
    have hFuel_bound : V.verifierFuelInX x ≤ CV * L ^ KV :=
      le_of_eq (by dsimp only [BitLengthTFNPVerifier.verifierFuelInX, L, KV, CV])
    have hstage_le : ∀ i ∈ Finset.range (sHit + 1),
        levinStageStepCost V x i ≤ 2 * (M0 ^ 2 * (CV + 2)) * L ^ (2 * S.k + KV) := fun i hi => by
      have hi1 : i + 1 ≤ M0 * L ^ S.k :=
        (Nat.succ_le_succ ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hsHit_le)).trans hs0_bound
      have hi2 : i + V.verifierFuelInX x + 1 ≤ (M0 * (CV + 2)) * L ^ (S.k + KV) := by
        have hpow_sk : L ^ S.k ≤ L ^ (S.k + KV) := Nat.pow_le_pow_right hLpos (Nat.le_add_right _ _)
        have hpow_kv : L ^ KV ≤ L ^ (S.k + KV) := Nat.pow_le_pow_right hLpos (Nat.le_add_left _ _)
        have hsum : i + V.verifierFuelInX x + 1 ≤ M0 * L ^ (S.k + KV) + (M0 * CV) * L ^ (S.k + KV) := by
          have h12 := Nat.add_le_add hi1 hFuel_bound
          have hm1 := Nat.mul_le_mul_left M0 hpow_sk
          have hm2 := Nat.mul_le_mul (Nat.le_mul_of_pos_left CV hM0ge1) hpow_kv
          clear * - h12 hm1 hm2; omega
        have hmul : M0 * L ^ (S.k + KV) + (M0 * CV) * L ^ (S.k + KV) ≤ (M0 * (CV + 2)) * L ^ (S.k + KV) := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (by rw [Nat.mul_add]; clear * -; omega)
        exact hsum.trans hmul
      have hfv : V.verifierFuelInX x + 1 ≤ (CV + 2) * L ^ KV := by
        have h' := Nat.add_le_add hFuel_bound hpowKV
        rw [Nat.add_mul]; clear * - h' hpowKV; omega
      have hpow_tot : L ^ KV ≤ L ^ (2 * S.k + KV) := Nat.pow_le_pow_right hLpos (Nat.le_add_left _ _)
      have hM02 : 1 ≤ M0 ^ 2 := Nat.one_le_pow 2 M0 hM0ge1
      have hexp : L ^ S.k * L ^ (S.k + KV) = L ^ (2 * S.k + KV) := by
        rw [← Nat.pow_add, show S.k + (S.k + KV) = 2 * S.k + KV by clear * -; omega]
      have hprod : (M0 * L ^ S.k) * (M0 * (CV + 2) * L ^ (S.k + KV)) =
          M0 ^ 2 * (CV + 2) * L ^ (2 * S.k + KV) := by
        calc (M0 * L ^ S.k) * (M0 * (CV + 2) * L ^ (S.k + KV))
            = (M0 * M0) * (CV + 2) * (L ^ S.k * L ^ (S.k + KV)) := by ac_rfl
          _ = M0 ^ 2 * (CV + 2) * L ^ (2 * S.k + KV) := by rw [← Nat.pow_two, hexp]
      have hsec : (CV + 2) * L ^ KV ≤ M0 ^ 2 * (CV + 2) * L ^ (2 * S.k + KV) :=
        Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hM02) hpow_tot
      have hsc : levinStageStepCost V x i = (i + 1) * (i + V.verifierFuelInX x + 1) + (V.verifierFuelInX x + 1) := by
        dsimp only [levinStageStepCost]; clear * -; omega
      have hle_m : levinStageStepCost V x i ≤ M0 ^ 2 * (CV + 2) * L ^ (2 * S.k + KV) + (CV + 2) * L ^ KV := by
        rw [hsc, ← hprod]; exact Nat.add_le_add (Nat.mul_le_mul hi1 hi2) hfv
      rw [Nat.mul_assoc 2, Nat.two_mul]; clear * - hle_m hsec; omega
    have hsHit1 : sHit + 1 ≤ M0 * L ^ S.k := (Nat.succ_le_succ hsHit_le).trans hs0_bound
    have hexpK : L ^ S.k * L ^ (2 * S.k + KV) = L ^ K := by
      rw [← Nat.pow_add, show S.k + (2 * S.k + KV) = K by clear * -; omega]
    have hsum_le : cost ≤ (sHit + 1) * (2 * (M0 ^ 2 * (CV + 2)) * L ^ (2 * S.k + KV)) :=
      (hcost.trans (Finset.sum_le_sum hstage_le)).trans_eq
        ((Finset.sum_const_nat fun _ _ => rfl).trans (by rw [Finset.card_range]))
    refine (hsum_le.trans (Nat.mul_le_mul_right _ hsHit1)).trans_eq ?_
    calc (M0 * L ^ S.k) * (2 * (M0 ^ 2 * (CV + 2)) * L ^ (2 * S.k + KV))
        = 2 * (M0 * M0 ^ 2) * (CV + 2) * (L ^ S.k * L ^ (2 * S.k + KV)) := by ac_rfl
      _ = C * L ^ K := by rw [← Nat.pow_succ', hexpK]

/-! ### Bit-Length `PPP^A` Collision Problem in `ℕ` -/

/-- Extract an `n`-bit string `f_A(u) ∈ {0, 1}^n` from a Boolean oracle `A : Word → Bool`. -/
def bitLenOracleMap (A : Word → Bool) (n : Nat) (u : Word) : Word :=
  (List.range n).map fun i => A (pairWord u (OracleCircuit.unary i))

/-- Length conservation: `bitLenOracleMap A n u` always has exact length `n`. -/
theorem bitLenOracleMap_length (A : Word → Bool) (n : Nat) (u : Word) :
    (bitLenOracleMap A n u).length = n := by
  simp [bitLenOracleMap]

/-- Binary representation of `k : Nat` padded to exact bit-length `m`. -/
def natToWordPadded : Nat → Nat → Word
  | 0, _ => []
  | m + 1, k => (k % 2 == 1) :: natToWordPadded m (k / 2)

/-- `natToWordPadded m k` always produces a word of exact bit-length `m`. -/
theorem natToWordPadded_length (m k : Nat) : (natToWordPadded m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [natToWordPadded, ih]

/-- Injectivity of `natToWordPadded m` on `{0, ..., 2^m - 1}`. -/
theorem natToWordPadded_injective_lt {m a b : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (heq : natToWordPadded m a = natToWordPadded m b) : a = b := by
  induction m generalizing a b with
  | zero => simp at ha hb; omega
  | succ m ih =>
      simp only [natToWordPadded, List.cons.injEq] at heq
      have ha' : a / 2 < 2 ^ m := by rw [Nat.pow_succ] at ha; omega
      have hb' : b / 2 < 2 ^ m := by rw [Nat.pow_succ] at hb; omega
      have hdiv := ih ha' hb' heq.2
      have hmod : a % 2 = b % 2 := by
        have hm := heq.1
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha0 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb0 <;>
          simp [ha0, hb0] at hm ⊢
      omega

/-- Inverse of `natToWordPadded` on `Word`. -/
def wordToNat : Word → Nat
  | [] => 0
  | b :: xs => (if b then 1 else 0) + 2 * wordToNat xs

private theorem natToWordPadded_wordToNat (w : Word) :
    natToWordPadded w.length (wordToNat w) = w ∧ wordToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [natToWordPadded, wordToNat]
  | cons b xs ih =>
      simp only [List.length_cons, natToWordPadded, wordToNat, Nat.pow_succ]
      cases b <;> simp [Nat.add_mod, Nat.mul_mod_right, Nat.add_div, ih.1] <;> omega

/-- Concrete bit-length `PPP^A` collision relation on binary inputs `x : Word`:
valid witnesses `y = pairWord u v` satisfy `|u| = |v| = |x| + 1`, `u ≠ v`, and
`bitLenOracleMap A |x| u = bitLenOracleMap A |x| v`. Witness bit-length is `|y| = 3*|x| + 4`. -/
def natBitLenPPPRel (A : Word → Bool) (x y : Word) : Prop :=
  ∃ u v : Word, y = pairWord u v ∧
    u.length = x.length + 1 ∧ v.length = x.length + 1 ∧ u ≠ v ∧
    bitLenOracleMap A x.length u = bitLenOracleMap A x.length v

/-- Pigeonhole totality of the bit-length `PPP^A` collision problem in `ℕ`:
for every oracle `A : Word → Bool` and every input `x : Word`, there exists a collision
witness `y` of bit-length `3 * |x| + 4 = O(|x|)`. -/
theorem nat_bitLength_ppp_total (A : Word → Bool) (x : Word) :
    ∃ y : Word, y.length = 3 * x.length + 4 ∧ natBitLenPPPRel A x y := by
  let n := x.length
  let dom := (Finset.range (2 ^ (n + 1))).image (natToWordPadded (n + 1))
  let cod := (Finset.range (2 ^ n)).image (natToWordPadded n)
  let f : Word → Word := bitLenOracleMap A n
  have hDomCard : dom.card = 2 ^ (n + 1) := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb heq
      exact natToWordPadded_injective_lt (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) heq
  have hCodCard : cod.card ≤ 2 ^ n :=
    (Finset.card_image_le).trans (by simp)
  have hlt : cod.card < dom.card := by
    rw [hDomCard, Nat.pow_succ]
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
    omega
  have hMaps : ∀ u ∈ dom, f u ∈ cod := fun u _ => by
    have hlen : (f u).length = n := bitLenOracleMap_length A n u
    obtain ⟨hpad, hlt2⟩ := natToWordPadded_wordToNat (f u)
    rw [hlen] at hpad hlt2
    exact Finset.mem_image.mpr ⟨wordToNat (f u), Finset.mem_range.mpr hlt2, hpad⟩
  obtain ⟨u, hu, v, hv, huv, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hMaps
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
  have hlen1 : (natToWordPadded (n + 1) a).length = n + 1 := natToWordPadded_length _ _
  have hlen2 : (natToWordPadded (n + 1) b).length = n + 1 := natToWordPadded_length _ _
  refine ⟨pairWord (natToWordPadded (n + 1) a) (natToWordPadded (n + 1) b), ?_, ?_⟩
  · rw [pairWord_length, hlen1, hlen2]; omega
  · exact ⟨_, _, rfl, hlen1, hlen2, huv, hfeq⟩

end PhysicalOracleTapeMachine

/-! ## Section 2: `𝗜𝚺₁` / `Peano` Bit-Length Bridge (`ArithmeticOracleCore` & `HFSWordTable`) -/

section ArithmeticBitLengthBridge

open PNP.ArithmeticCircuitClosure (concatWord concatWordDef concatWord_word concatWord_lh
  concatWord_znth_left concatWord_znth_right)

section BitLenISigma1
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Dyadic bit-length of `x : V` via `HFSWordTable.wordUnrankHFS`:
`bitLen x = |wordUnrankHFS x| = ⌊log₂(x + 1)⌋`, so `2^{bitLen x} ≤ x + 1 < 2^{bitLen x + 1}`
holds uniformly in every `𝗜𝚺₁` model `V` and agrees with `w.length` on `wordRank w`. -/
noncomputable def bitLen (x : V) : V :=
  WordNormalization.length (wordUnrankHFS x)

/-- `𝚺ᴬ₁` graph definition for `bitLen`. -/
def bitLenDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “b x. ∃ w, !wordUnrankHFSDef.val w x ∧ !WordNormalization.lengthDef.val b w”

/-- Graph correspondence for `bitLenDef`. -/
@[simp] theorem bitLenDef_eval (b x : V) :
    bitLenDef.val.Evalb ![b, x] ↔ b = bitLen x := by
  simp [bitLenDef, bitLen]

instance bitLen_defined : 𝚺ᴬ₁-Function₁[V] bitLen via bitLenDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_two v]
  exact bitLenDef_eval _ _

instance bitLen_definable : 𝚺ᴬ₁-Function₁[V] bitLen := bitLen_defined.to_definable

/-- Exact exponential bracket for `bitLen x`: `power 2 (bitLen x) ≤ x + 1 < power 2 (bitLen x + 1)`. -/
theorem bitLen_bounds (x : V) :
    power 2 (bitLen x) ≤ x + 1 ∧ x + 1 < power 2 (bitLen x + 1) := by
  have hb := wordRankHFS_bounds (wordUnrankHFS x)
  rw [wordRankHFS_wordUnrankHFS] at hb
  rw [PNP.ArithmeticOracleSchedule.power_two_eq_exp, PNP.ArithmeticOracleSchedule.power_two_eq_exp]
  exact hb

/-- Any `b` satisfying `2^b ≤ x + 1 < 2^(b + 1)` equals `bitLen x`. -/
theorem bitLen_eq_of_bracket {x b : V} (hlo : power 2 b ≤ x + 1) (hhi : x + 1 < power 2 (b + 1)) :
    bitLen x = b := by
  have hb := bitLen_bounds x
  rcases lt_trichotomy (bitLen x) b with hlt | heq | hgt
  · have hle : bitLen x + 1 ≤ b := lt_iff_succ_le.mp hlt
    have hpow : power 2 (bitLen x + 1) ≤ power 2 b := power_exp_mono (by norm_num) hle
    exact False.elim (not_lt_of_ge (hpow.trans hlo) hb.2)
  · exact heq
  · have hle : b + 1 ≤ bitLen x := lt_iff_succ_le.mp hgt
    have hpow : power 2 (b + 1) ≤ power 2 (bitLen x) := power_exp_mono (by norm_num) hle
    exact False.elim (not_lt_of_ge (hpow.trans hb.1) hhi)

/-- `bitLen x ≤ x` in every `𝗜𝚺₁` model, since `bitLen x < power 2 (bitLen x) ≤ x + 1`. -/
theorem bitLen_le_self (x : V) : bitLen x ≤ x := by
  have hlt : bitLen x < power 2 (bitLen x) := self_lt_two_power (bitLen x)
  have hle : bitLen x + 1 ≤ x + 1 := (lt_iff_succ_le.mp hlt).trans (bitLen_bounds x).1
  exact (add_le_add_iff_right 1).mp hle

/-- Monotonicity of `bitLen`: `x ≤ y → bitLen x ≤ bitLen y`. -/
theorem bitLen_mono {x y : V} (h : x ≤ y) : bitLen x ≤ bitLen y := by
  by_contra hlt
  have hgt : bitLen y + 1 ≤ bitLen x := lt_iff_succ_le.mp (not_le.mp hlt)
  have h1 : power 2 (bitLen y + 1) ≤ power 2 (bitLen x) := power_exp_mono (by norm_num) hgt
  have h2 : power 2 (bitLen x) ≤ x + 1 := (bitLen_bounds x).1
  have h3 : x + 1 ≤ y + 1 := add_le_add_left h 1
  have h4 : y + 1 < power 2 (bitLen y + 1) := (bitLen_bounds y).2
  exact not_lt_of_ge (h1.trans (h2.trans h3)) h4

/-- `bitLen (power 2 n - 1) = n` in every `𝗜𝚺₁` model `V`. -/
theorem bitLen_pow2_sub_one (n : V) : bitLen (power 2 n - 1) = n := by
  have hpos : (1 : V) ≤ power 2 n := one_le_power (by norm_num) n
  have heq : (power 2 n - 1) + 1 = power 2 n := sub_add_self_of_le hpos
  apply bitLen_eq_of_bracket
  · rw [heq]
  · rw [heq]; exact power_two_strict (lt_add_one n)

/-- On dyadic ranks `wordRank w`, `bitLen (wordRank w) = |w|`. -/
theorem bitLen_wordRank (w : Word) : bitLen (wordRank w : V) = (w.length : V) := by
  unfold bitLen
  rw [wordUnrankHFS_natCast, wordUnrank_wordRank,
    WordNormalization.length_of_word (encodeWord_word w), encodeWord_length]

/-- Witness-pair bit-length bound: if `u < v ≤ 2^n`, then `bitLen ⟪u, v⟫ ≤ 2 * n + 2`. -/
theorem bitLen_pair_le {u v n : V} (hu : u < v) (hv : v ≤ power 2 n) :
    bitLen ⟪u, v⟫ ≤ 2 * n + 2 := by
  have h1p : (1 : V) ≤ power 2 n := one_le_power (by norm_num) n
  have hpair : ⟪u, v⟫ + 1 < power 2 (2 * n + 3) := by
    have hlt1 : ⟪u, v⟫ + 1 ≤ v * v + v := by
      have hp : (⟪u, v⟫ : V) = v * v + u := by
        simp [FFL.FirstOrder.Arithmetic.pair, hu]
      rw [hp, add_assoc]
      exact add_le_add_right (lt_iff_succ_le.mp hu) (v * v)
    have hlt2 : v * v + v < (v + 1) * (v + 1) := by
      calc v * v + v < v * v + v + (v + 1) :=
            lt_add_of_pos_right _ (add_pos (lt_of_le_of_lt (Arithmetic.zero_le u) hu) Arithmetic.zero_lt_one)
        _ = (v + 1) * (v + 1) := by rw [mul_add, add_mul, mul_one, one_mul, add_assoc]
    have hv1 : v + 1 ≤ power 2 (n + 1) := by
      rw [power_succ, mul_two]
      exact add_le_add hv h1p
    have hsq : (v + 1) * (v + 1) ≤ power 2 (2 * n + 2) := by
      calc (v + 1) * (v + 1) ≤ power 2 (n + 1) * power 2 (n + 1) :=
            _root_.mul_le_mul hv1 hv1 (Arithmetic.zero_le _) (Arithmetic.zero_le _)
        _ = power 2 ((n + 1) + (n + 1)) := (power_add 2 (n + 1) (n + 1)).symm
        _ = power 2 (2 * n + 2) := by rw [show (n + 1) + (n + 1) = 2 * n + 2 by ring]
    have hpow : power 2 (2 * n + 2) < power 2 (2 * n + 3) :=
      power_two_strict (by rw [show 2 * n + 3 = (2 * n + 2) + 1 by ring]; exact lt_add_one _)
    exact lt_of_le_of_lt (hlt1.trans_lt hlt2 |>.le) (hsq.trans_lt hpow)
  by_contra hgt
  have hge : 2 * n + 3 ≤ bitLen ⟪u, v⟫ := by
    rw [show 2 * n + 3 = (2 * n + 2) + 1 by ring]
    exact lt_iff_succ_le.mp (not_le.mp hgt)
  have hpow : power 2 (2 * n + 3) ≤ power 2 (bitLen ⟪u, v⟫) := power_exp_mono (by norm_num) hge
  exact not_lt_of_ge (hpow.trans (bitLen_bounds ⟪u, v⟫).1) hpair

/-- Arithmetized reading of the contiguous nonblank binary word starting immediately to the
right of the halted work-tape head in an `OracleTapeMachine` configuration `cfg`. -/
noncomputable def readWorkWord (cfg : V) : V :=
  queryWordHFS (fstIdx (exponent (coefficient cfg))) (sndIdx (exponent (coefficient cfg)))

/-- `𝚺ᴬ₁` graph definition for `readWorkWord`. -/
def readWorkWordDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “w cfg. ∃ wt qR qH qT,
    !coefficientDef.val wt cfg ∧ !exponentDef.val qR wt ∧
    !fstIdxDef.val qH qR ∧ !sndIdxDef.val qT qR ∧ !queryWordHFSDef.val w qH qT”

/-- Graph correspondence for `readWorkWordDef`. -/
@[simp] theorem readWorkWordDef_eval (w cfg : V) :
    readWorkWordDef.val.Evalb ![w, cfg] ↔ w = readWorkWord cfg := by
  simp [readWorkWordDef, readWorkWord]

instance readWorkWord_defined : 𝚺ᴬ₁-Function₁[V] readWorkWord via readWorkWordDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_two v]
  exact readWorkWordDef_eval _ _

instance readWorkWord_definable : 𝚺ᴬ₁-Function₁[V] readWorkWord := readWorkWord_defined.to_definable

/-- `readWorkWord cfg` always yields a normalized HFS binary word. -/
theorem readWorkWord_word (cfg : V) : Word (readWorkWord cfg) :=
  queryWordHFS_word _ _

end BitLenISigma1

section ReadWorkWordNat
open PNP.OracleTapeMachine

private theorem fstIdx_encode_syms (xs : List OracleTapeMachine.Symbol) :
    fstIdx (Encodable.encode xs : Nat) = Encodable.encode (xs.head?.getD none) := by
  cases xs <;> simp [fstIdx, pi_one_nat]

private theorem sndIdx_encode_syms (xs : List OracleTapeMachine.Symbol) :
    sndIdx (Encodable.encode xs : Nat) = Encodable.encode xs.tail := by
  cases xs <;> simp [sndIdx, pi_two_nat]

/-- Standard-model correspondence between `readWorkWord (Encodable.encode s)` and `OracleTapeMachine.readQuery s.2.1.2.2`. -/
theorem readWorkWord_encode (s : OracleTapeMachine.Config) :
    (readWorkWord (Encodable.encode s) : Nat) = encodeWordNat (OracleTapeMachine.readQuery s.2.1.2.2) := by
  unfold readWorkWord
  rw [coefficient_encode_config, exponent_encode_tape, fstIdx_encode_syms, sndIdx_encode_syms]
  rcases hq : s.2.1.2.2 with _ | ⟨a, rest⟩
  · simp [OracleTapeMachine.readQuery]
    have h0 := queryWordHFS_encode (([], none, []) : OracleTapeMachine.Tape)
    simpa [OracleTapeMachine.queryWord, OracleTapeMachine.readQuery, encodeWordNat_eq] using h0
  · have h1 := queryWordHFS_encode (([], a, rest) : OracleTapeMachine.Tape)
    simpa [OracleTapeMachine.queryWord, OracleTapeMachine.readQuery] using h1

end ReadWorkWordNat

/-- `𝚺ᴬ₁` graph definition for `evalWordCodeV`. -/
def evalWordCodeDef (OValDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “z param e x t. ∃ ex cfg obs w,
    !(execOracleBlueprint OValDef).resultDef ex t e x param ∧
    !pi₁Def cfg ex ∧ !observeOracleDef.val obs e cfg ∧ !readWorkWordDef.val w cfg ∧
    ((obs = 2 ∧ z = w + 1) ∨ (obs ≠ 2 ∧ z = 0))”

/-- `𝚺ᴬ₁` graph definition for `pairWordHFS`. -/
def pairWordHFSDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “w x y. ∃ l tw tx, !WordNormalization.lengthDef.val l x ∧ !testWordDef.val tw l 0 ∧
    !concatWordDef.val tx tw x ∧ !concatWordDef.val w tx y”

section ArithmetizedTMOutput
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Arithmetized `OracleTapeMachine` word-output evaluator over `ArithmeticOracleCore.execOracle`:
returns `y + 1` when `evalOracle = 2` (halted with `some true`) and `readWorkWord = y`,
or `0` otherwise. -/
noncomputable def evalWordCodeV (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x t : V) : V :=
  let ex := execOracle OVal hO param e x t
  if observeOracle e (π₁ ex) = 2 then readWorkWord (π₁ ex) + 1 else 0

/-- Graph correspondence for `evalWordCodeDef`. -/
@[simp] theorem evalWordCodeDef_eval (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (z param e x t : V) :
    (evalWordCodeDef OValDef).val.Evalb ![z, param, e, x, t] ↔
      z = evalWordCodeV OVal hO param e x t := by
  have hx : (evalWordCodeDef OValDef).val.Evalb ![z, param, e, x, t] ↔
      ((observeOracle e (π₁ (execOracle OVal hO param e x t)) = 2 ∧
        z = readWorkWord (π₁ (execOracle OVal hO param e x t)) + 1) ∨
       (observeOracle e (π₁ (execOracle OVal hO param e x t)) ≠ 2 ∧ z = 0)) := by
    simp [evalWordCodeDef, execOracle,
      (execOracleConstruction OVal OValDef hO).result_defined_iff, Matrix.fun_eq_vec_three]
  rw [hx]
  unfold evalWordCodeV
  by_cases h2 : observeOracle e (π₁ (execOracle OVal hO param e x t)) = 2 <;> simp [h2]

/-- Exact standard-model correspondence between `evalWordCodeV` and physical `OracleTapeMachine` `evalWordCode`. -/
theorem evalWordCodeV_nat (OVal : Nat → Nat → Nat) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂ OVal via OValDef) (param e : Nat) (A : Word → Bool)
    (hA : ∀ q : Word, OVal param (encodeWordNat q) = if A q then 1 else 0)
    (xs : Word) (t : Nat) :
    evalWordCodeV OVal hO param e (encodeWordNat xs) t =
      match evalWordCode e A xs t with
      | none => 0
      | some y => encodeWordNat y + 1 := by
  unfold evalWordCodeV evalWordCode
  dsimp only
  rw [execOracle_nat OVal hO param e A hA xs t, pi₁_pair, observeOracle_decodeProgram, readWorkWord_encode]
  cases ho : OracleFuel.output (OracleTapeMachine.machine (decodeProgram e))
      (OracleTapeMachine.run (decodeProgram e) A t (OracleTapeMachine.initial xs)) with
  | none => simp [outputTag]
  | some b => cases b <;> simp [outputTag]

/-- HFS binary-word self-delimiting pairing `pairWordHFS x y = 1^{|x|} 0 ++ x ++ y`,
matching `OracleComplexityClasses.pairWord` on standard words. -/
noncomputable def pairWordHFS (x y : V) : V :=
  concatWord (concatWord (testWord (WordNormalization.length x) 0) x) y

/-- Graph correspondence for `pairWordHFSDef`. -/
@[simp] theorem pairWordHFSDef_eval (w x y : V) :
    pairWordHFSDef.val.Evalb ![w, x, y] ↔ w = pairWordHFS x y := by
  simp [pairWordHFSDef, pairWordHFS]

/-- Self-delimiting pairing `pairWordHFS x y` produces a normalized HFS binary word. -/
theorem pairWordHFS_word (x y : V) : Word (pairWordHFS x y) :=
  concatWord_word _ _

end ArithmetizedTMOutput

/-- `𝚷ᴬ₁` certificate formula asserting that coded `OracleTapeMachine` `(e, c, k) = w`
solves physical verifier `(vCode, cV, kV)` on all normalized binary inputs `x` in
`c * (|x| + 2)^k` transitions with witness length `|y| ≤ cV * (|x| + 2)^kV`. -/
def tmBitLengthCertPi (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) :
    𝚷ᴬ₁.Semisentence 1 := .mkPi
  “w. ∀ x e c k lx p q r1,
    !programDef.val e w → !coefficientDef.val c w → !exponentDef.val k w →
    !WordNormalization.wordDef.val x → !WordNormalization.lengthDef.val lx x →
    !powerDef.val p k (lx + 2) → !powerDef.val q ↑kV (lx + 2) →
    !(evalWordCodeDef OValDef).val r1 0 e x (c * p) →
    (r1 ≠ 0 ∧ ∀ y ly xy lxy qxy r2,
      r1 = y + 1 → !WordNormalization.lengthDef.val ly y →
      !pairWordHFSDef.val xy x y → !WordNormalization.lengthDef.val lxy xy →
      !powerDef.val qxy ↑kV (lxy + 2) →
      !(evalOracleDef OValDef).val r2 0 ↑vCode xy (↑cV * qxy) →
      ly ≤ ↑cV * q ∧ r2 = 2)”

/-- Constructive `PrenexBounded` certification formula for physical `OracleTapeMachine` `BitLengthTFNP`. -/
def tmBitLengthCert (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) :
    ArithmeticSemisentence 1 :=
  ∀¹ (collectPi1 (tmBitLengthCertPi OValDef vCode cV kV).val)

/-- Constructive boundedness proof (`PrenexBounded`) for `tmBitLengthCert`. -/
theorem tmBitLengthCert_supported (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) :
    PrenexBounded (tmBitLengthCert OValDef vCode cV kV) :=
  collectPi1_prenexBounded (tmBitLengthCertPi OValDef vCode cV kV).pi_prop

/-- Bounded-length `Π₂^0` specification of physical `OracleTapeMachine` `BitLengthTFNP` totality:
every normalized binary word `x` has a witness `y` of bit-length `|y| ≤ cV * (|x| + 2)^kV`
accepted by `vCode` within `cV * (|pairWord x y| + 2)^kV` transitions. -/
def tmBitLengthSearchTotal (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) :
    ArithmeticSentence :=
  “∀ x, !WordNormalization.wordDef.val x →
    ∃ y lx ly q xy lxy qxy,
      !WordNormalization.wordDef.val y ∧ !WordNormalization.lengthDef.val lx x ∧
      !WordNormalization.lengthDef.val ly y ∧ !powerDef.val q ↑kV (lx + 2) ∧
      ly ≤ ↑cV * q ∧ !pairWordHFSDef.val xy x y ∧ !WordNormalization.lengthDef.val lxy xy ∧
      !powerDef.val qxy ↑kV (lxy + 2) ∧ !(evalOracleDef OValDef).val 2 0 ↑vCode xy (↑cV * qxy)”

end ArithmeticBitLengthBridge

/-! ## Section 3: Arithmetized Bit-Length `TFNP_Q1`–`TFNP_Q4` & Universal `Q4` in `Peano` -/

open PNP.ExistentialClockErasure (rawCert)
open PNP.ReadingTranslation (reading_rew)
open PNP.SlowProgram (heyting_rawCert_instance_has_pa_clock
  rawCert_instance_faithful_consequences)

private theorem bl_fin_succ_3 {n : Nat} : (Fin.succ (3 : Fin (n + 4))) = 4 := rfl
private theorem bl_fin_succ_4 {n : Nat} : (Fin.succ (4 : Fin (n + 5))) = 5 := rfl
private theorem bl_fin_succ_5 {n : Nat} : (Fin.succ (5 : Fin (n + 6))) = 6 := rfl
private theorem bl_fin_succ_6 {n : Nat} : (Fin.succ (6 : Fin (n + 7))) = 7 := rfl
private theorem bl_fin_succ_7 {n : Nat} : (Fin.succ (7 : Fin (n + 8))) = 8 := rfl
private theorem bl_fin_succ_8 {n : Nat} : (Fin.succ (8 : Fin (n + 9))) = 9 := rfl
private theorem bl_fin_succ_9 {n : Nat} : (Fin.succ (9 : Fin (n + 10))) = 10 := rfl
private theorem bl_fin_succ_10 {n : Nat} : (Fin.succ (10 : Fin (n + 11))) = 11 := rfl
private theorem bl_fin_succ_11 {n : Nat} : (Fin.succ (11 : Fin (n + 12))) = 12 := rfl
private theorem bl_fin_succ_12 {n : Nat} : (Fin.succ (12 : Fin (n + 13))) = 13 := rfl
private theorem bl_fin_succ_13 {n : Nat} : (Fin.succ (13 : Fin (n + 14))) = 14 := rfl
private theorem bl_fin_succ_14 {n : Nat} : (Fin.succ (14 : Fin (n + 15))) = 15 := rfl
private theorem bl_fin_succ_15 {n : Nat} : (Fin.succ (15 : Fin (n + 16))) = 16 := rfl
private theorem bl_fin_succ_16 {n : Nat} : (Fin.succ (16 : Fin (n + 17))) = 17 := rfl
private theorem bl_fin_succ_17 {n : Nat} : (Fin.succ (17 : Fin (n + 18))) = 18 := rfl
private theorem bl_fin_succ_18 {n : Nat} : (Fin.succ (18 : Fin (n + 19))) = 19 := rfl
private theorem bl_fin_succ_19 {n : Nat} : (Fin.succ (19 : Fin (n + 20))) = 20 := rfl
private theorem bl_cons_app_10 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 10) → α) : Matrix.vecCons a v 10 = v 9 := rfl
private theorem bl_cons_app_11 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 11) → α) : Matrix.vecCons a v 11 = v 10 := rfl
private theorem bl_cons_app_12 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 12) → α) : Matrix.vecCons a v 12 = v 11 := rfl
private theorem bl_cons_app_13 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 13) → α) : Matrix.vecCons a v 13 = v 12 := rfl
private theorem bl_cons_app_14 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 14) → α) : Matrix.vecCons a v 14 = v 13 := rfl
private theorem bl_cons_app_15 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 15) → α) : Matrix.vecCons a v 15 = v 14 := rfl
private theorem bl_cons_app_16 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 16) → α) : Matrix.vecCons a v 16 = v 15 := rfl
private theorem bl_cons_app_17 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 17) → α) : Matrix.vecCons a v 17 = v 16 := rfl
private theorem bl_cons_app_18 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 18) → α) : Matrix.vecCons a v 18 = v 17 := rfl
private theorem bl_cons_app_19 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 19) → α) : Matrix.vecCons a v 19 = v 18 := rfl
private theorem bl_cons_app_20 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 20) → α) : Matrix.vecCons a v 20 = v 19 := rfl
private theorem bl_cons_app_21 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 21) → α) : Matrix.vecCons a v 21 = v 20 := rfl
private theorem bl_cons_app_22 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 22) → α) : Matrix.vecCons a v 22 = v 21 := rfl
private theorem bl_op_num_val {α : Type*} [ORingStructure α] (n : Nat) (v : Fin 0 → α) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val v = ORingStructure.numeral n := by
  rw [show v = ![] from funext fun i => Fin.elim0 i]; simp
private theorem bl_op_add_val {α : Type*} [ORingStructure α] (v : Fin 2 → α) :
    (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val v = v 0 + v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp
private theorem bl_op_mul_val {α : Type*} [ORingStructure α] (v : Fin 2 → α) :
    (Semiterm.Operator.Mul.mul (L := ℒₒᵣ)).val v = v 0 * v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp

local syntax "bl_evalb_simp" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| bl_evalb_simp [$ts,*] $[$loc]?) => `(tactic| simp only [
      $ts,*, Semiformula.Evalb, Function.comp_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.Fin1.eq_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succ_two_eq_three, bl_fin_succ_3, bl_fin_succ_4,
      bl_fin_succ_5, bl_fin_succ_6, bl_fin_succ_7, bl_fin_succ_8, bl_fin_succ_9, bl_fin_succ_10, bl_fin_succ_11,
      bl_fin_succ_12, bl_fin_succ_13, bl_fin_succ_14, bl_fin_succ_15, bl_fin_succ_16, bl_fin_succ_17,
      bl_fin_succ_18, bl_fin_succ_19,
      Bounding.HierarchySymbol.Semiformula.val_mkSigma, Bounding.HierarchySymbol.Semiformula.val_mkPi,
      Bounding.HierarchySymbol.Semiformula.val_sigma, Bounding.HierarchySymbol.Defined.iff,
      Semiformula.eval_ex, Semiformula.eval_all, Semiformula.eval_ballLT, Semiformula.eval_bexsLT,
      Semiformula.eval_ballLE, eval_bexsLTSucc', eval_ballLTSucc',
      Semiformula.eval_substs, Semiformula.eval_operator, Semiformula.eval_rel, Rewriting.subst1_bvar0_eq,
      LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg,
      LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_iff,
      LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq, LogicalConnective.Prop.neg_eq,
      LogicalConnective.Prop.arrow_eq, LogicalConnective.Prop.iff_eq,
      Semiterm.val_bvar, Semiterm.val_operator, bl_op_num_val, bl_op_add_val, bl_op_mul_val,
      Matrix.comp₀, Matrix.comp₁, Matrix.comp₂, Matrix.comp₃, Matrix.comp₄,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_app_two,
      Matrix.cons_app_three, Matrix.cons_app_four, Matrix.cons_app_five, Matrix.cons_app_six,
      Matrix.cons_app_seven, Matrix.cons_app_eight, Language.TermRec.Construction.cons_app_9,
      bl_cons_app_10, bl_cons_app_11, bl_cons_app_12, bl_cons_app_13, bl_cons_app_14, bl_cons_app_15,
      bl_cons_app_16, bl_cons_app_17, bl_cons_app_18, bl_cons_app_19, bl_cons_app_20, bl_cons_app_21,
      bl_cons_app_22,
      Tarski.Structure.Mul.mul, Tarski.Structure.LE.le,
      Tarski.Structure.eq_iff_eq, Tarski.Structure.lt_iff_lt,
      ORingStructure.zero_eq_zero, ORingStructure.one_eq_one, numeral_two_eq_two, numeral_three_eq_three,
      numeral_eq_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, pi₁_pair, pi₂_pair,
      ↓existsAndEq, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_right_right,
      exists_eq_left', exists_eq_right', forall_eq, forall_eq', true_and, and_true, ne_eq] $[$loc]?)

section ArithmetizedBitLengthTFNP

/-- `E2`-abstracted `𝚷ᴬ₁` certificate asserting solver-clock code `w = ⟪e, ⟪c, k⟫⟫` solves
`vCode` on every input `x` within `c * (bitLen x + 2)^k` steps, producing a witness `y` of
bit-length `bitLen y ≤ cV * (bitLen x + 2)^kV` verified by `vCode` within `cV * (bitLen x + 2)^kV` steps. -/
def blTfnpCertPiOf (E2 : 𝚺ᴬ₁.Semisentence 5) (vCode cV kV : Nat) : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “w. ∀ x e c k bx p q r1,
    !programDef.val e w → !coefficientDef.val c w → !exponentDef.val k w →
    !bitLenDef.val bx x → !powerDef.val p k (bx + 2) → !powerDef.val q ↑kV (bx + 2) →
    !E2.val r1 e x 0 (c * p) →
    (r1 ≠ 0 ∧ ∀ y bly r2, r1 = y + 1 → !bitLenDef.val bly y →
      !E2.val r2 ↑vCode x y (↑cV * q) → bly ≤ ↑cV * q ∧ r2 = 2)”

/-- `E2`-abstracted `𝚷ᴬ₁` bit-length polynomial-clock halting predicate (`#0 = k, #1 = c, #2 = e`). -/
def blTfnpRunsWithinPiOf (E2 : 𝚺ᴬ₁.Semisentence 5) : 𝚷ᴬ₁.Semisentence 3 := .mkPi
  “k c e. ∀ x bx p, !bitLenDef.val bx x → !powerDef.val p k (bx + 2) → ¬!E2.val 0 e x 0 (c * p)”

/-- `E2`-abstracted `𝚷ᴬ₁` combined bit-length solver+clock predicate (`#0 = k, #1 = c, #2 = e`). -/
def blTfnpPsiPiOf (E2 : 𝚺ᴬ₁.Semisentence 5) (vCode cV kV : Nat) : 𝚷ᴬ₁.Semisentence 3 := .mkPi
  “k c e. ∀ x bx p q r1,
    !bitLenDef.val bx x → !powerDef.val p k (bx + 2) → !powerDef.val q ↑kV (bx + 2) →
    !E2.val r1 e x 0 (c * p) →
    (r1 ≠ 0 ∧ ∀ y bly r2, r1 = y + 1 → !bitLenDef.val bly y →
      !E2.val r2 ↑vCode x y (↑cV * q) → bly ≤ ↑cV * q ∧ r2 = 2)”

/-- `E2`-abstracted correctness of a solver `e` (unclocked totality + soundness against `(vCode, cV, kV)`
at bit-length clock `cV * (bitLen x + 2)^kV` and witness bound `bitLen y ≤ cV * (bitLen x + 2)^kV`). -/
def blTfnpCorrectOf (E2 : 𝚺ᴬ₁.Semisentence 5) (vCode cV kV : Nat) : ArithmeticSemisentence 1 :=
  “e. ∀ x bx q, !bitLenDef.val bx x → !powerDef.val q ↑kV (bx + 2) →
    ((∃ t y bly, !E2.val (y + 1) e x 0 t ∧ bly ≤ ↑cV * q ∧ !bitLenDef.val bly y ∧ !E2.val 2 ↑vCode x y (↑cV * q)) ∧
     ∀ t y bly r2, !E2.val (y + 1) e x 0 t → !bitLenDef.val bly y → !E2.val r2 ↑vCode x y (↑cV * q) →
       bly ≤ ↑cV * q ∧ r2 = 2)”

/-- `E2`-abstracted bit-length verifier clock and witness-length soundness: `vCode` halts on
every `(x, y)` within `cV * (bitLen x + 2)^kV` steps and only accepts witnesses of bit-length
`bitLen y ≤ cV * (bitLen x + 2)^kV`. -/
def blTfnpVerifierClockedOf (E2 : 𝚺ᴬ₁.Semisentence 5) (vCode cV kV : Nat) : ArithmeticSentence :=
  “∀ x y bx bly q, !bitLenDef.val bx x → !bitLenDef.val bly y → !powerDef.val q ↑kV (bx + 2) →
    (¬!E2.val 0 ↑vCode x y (↑cV * q) ∧ (!E2.val 2 ↑vCode x y (↑cV * q) → bly ≤ ↑cV * q))”

/-- `E2`-abstracted bounded-length `Π₂^0` `TFNP` totality: every `x` admits a witness `y`
with `bitLen y ≤ cV * (bitLen x + 2)^kV` accepted by `vCode` within `cV * (bitLen x + 2)^kV` steps. -/
def blTfnpSearchTotalOf (E2 : 𝚺ᴬ₁.Semisentence 5) (vCode cV kV : Nat) : ArithmeticSentence :=
  “∀ x bx q, !bitLenDef.val bx x → !powerDef.val q ↑kV (bx + 2) →
    ∃ y bly, !bitLenDef.val bly y ∧ bly ≤ ↑cV * q ∧ !E2.val 2 ↑vCode x y (↑cV * q)”

section BLAbstractEval
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem blTfnpCertPiOf_eval (E2 : 𝚺ᴬ₁.Semisentence 5) (g : V → V → V → V → V)
    (hE2 : ∀ v : Fin 5 → V, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (vCode cV kV : Nat) (w : V) :
    (blTfnpCertPiOf E2 vCode cV kV).val.Evalb ![w] ↔
      ∀ x : V, ∃ y : V,
        g (program w) x 0 (coefficient w * power (bitLen x + 2) (exponent w)) = y + 1 ∧
        bitLen y ≤ (cV : V) * power (bitLen x + 2) (kV : V) ∧
        g (vCode : V) x y ((cV : V) * power (bitLen x + 2) (kV : V)) = 2 := by
  have hev : (blTfnpCertPiOf E2 vCode cV kV).val.Evalb ![w] ↔
      ∀ x e c k bx p q r1 : V, e = program w → c = coefficient w → k = exponent w →
        bx = bitLen x → p = power (bx + 2) k → q = power (bx + 2) (kV : V) → r1 = g e x 0 (c * p) →
        r1 ≠ 0 ∧ ∀ y by_ r2 : V, r1 = y + 1 → by_ = bitLen y →
          r2 = g (vCode : V) x y ((cV : V) * q) → by_ ≤ (cV : V) * q ∧ r2 = 2 := by
    bl_evalb_simp [blTfnpCertPiOf, hE2]
  rw [hev]
  constructor
  · intro h x
    obtain ⟨hne, hv⟩ := h x _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
    rcases zero_or_succ (g (program w) x 0 (coefficient w * power (bitLen x + 2) (exponent w))) with h0 | ⟨y, hy⟩
    · exact absurd h0 hne
    · obtain ⟨hlen, hr2⟩ := hv y (bitLen y) _ hy rfl rfl
      exact ⟨y, hy, hlen, hr2⟩
  · rintro h x _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
    obtain ⟨y, hy, hlen, hv⟩ := h x
    refine ⟨by rw [hy]; exact ne_of_gt (add_pos_of_nonneg_of_pos (Arithmetic.zero_le y) Arithmetic.zero_lt_one), fun y' by' r2 hy' hby' hr2 => ?_⟩
    have hyEq : y' = y := (add_left_inj 1).mp (hy'.symm.trans hy)
    rw [hby', hr2, hyEq]
    exact ⟨hlen, hv⟩

private theorem blTfnpRunsWithinPiOf_eval (E2 : 𝚺ᴬ₁.Semisentence 5) (g : V → V → V → V → V)
    (hE2 : ∀ v : Fin 5 → V, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (k c e : V) :
    (blTfnpRunsWithinPiOf E2).val.Evalb ![k, c, e] ↔
      ∀ x : V, g e x 0 (c * power (bitLen x + 2) k) ≠ 0 := by
  have hev : (blTfnpRunsWithinPiOf E2).val.Evalb ![k, c, e] ↔
      ∀ x bx p : V, bx = bitLen x → p = power (bx + 2) k → (0 : V) ≠ g e x 0 (c * p) := by
    bl_evalb_simp [blTfnpRunsWithinPiOf, hE2]
  rw [hev]
  constructor
  · intro h x h0
    exact h x (bitLen x) (power (bitLen x + 2) k) rfl rfl h0.symm
  · intro h x bx p hbx hp h0
    subst hbx; subst hp
    exact h x h0.symm

private theorem blTfnpPsiPiOf_eval (E2 : 𝚺ᴬ₁.Semisentence 5) (g : V → V → V → V → V)
    (hE2 : ∀ v : Fin 5 → V, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (vCode cV kV : Nat) (k c e : V) :
    (blTfnpPsiPiOf E2 vCode cV kV).val.Evalb ![k, c, e] ↔
      ∀ x : V, ∃ y : V,
        g e x 0 (c * power (bitLen x + 2) k) = y + 1 ∧
        bitLen y ≤ (cV : V) * power (bitLen x + 2) (kV : V) ∧
        g (vCode : V) x y ((cV : V) * power (bitLen x + 2) (kV : V)) = 2 := by
  have hev : (blTfnpPsiPiOf E2 vCode cV kV).val.Evalb ![k, c, e] ↔
      ∀ x bx p q r1 : V, bx = bitLen x → p = power (bx + 2) k → q = power (bx + 2) (kV : V) →
        r1 = g e x 0 (c * p) →
        r1 ≠ 0 ∧ ∀ y by_ r2 : V, r1 = y + 1 → by_ = bitLen y →
          r2 = g (vCode : V) x y ((cV : V) * q) → by_ ≤ (cV : V) * q ∧ r2 = 2 := by
    bl_evalb_simp [blTfnpPsiPiOf, hE2]
  rw [hev]
  constructor
  · intro h x
    obtain ⟨hne, hv⟩ := h x _ _ _ _ rfl rfl rfl rfl
    rcases zero_or_succ (g e x 0 (c * power (bitLen x + 2) k)) with h0 | ⟨y, hy⟩
    · exact absurd h0 hne
    · obtain ⟨hlen, hr2⟩ := hv y (bitLen y) _ hy rfl rfl
      exact ⟨y, hy, hlen, hr2⟩
  · rintro h x _ _ _ _ rfl rfl rfl rfl
    obtain ⟨y, hy, hlen, hv⟩ := h x
    refine ⟨by rw [hy]; exact ne_of_gt (add_pos_of_nonneg_of_pos (Arithmetic.zero_le y) Arithmetic.zero_lt_one), fun y' by' r2 hy' hby' hr2 => ?_⟩
    have hyEq : y' = y := (add_left_inj 1).mp (hy'.symm.trans hy)
    rw [hby', hr2, hyEq]
    exact ⟨hlen, hv⟩

private theorem blTfnpCorrectOf_eval (E2 : 𝚺ᴬ₁.Semisentence 5) (g : V → V → V → V → V)
    (hE2 : ∀ v : Fin 5 → V, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (vCode cV kV : Nat) (e : V) :
    (blTfnpCorrectOf E2 vCode cV kV).Evalb ![e] ↔
      ∀ x : V,
        (∃ t y : V, g e x 0 t = y + 1 ∧
          bitLen y ≤ (cV : V) * power (bitLen x + 2) (kV : V) ∧
          g (vCode : V) x y ((cV : V) * power (bitLen x + 2) (kV : V)) = 2) ∧
        ∀ t y : V, g e x 0 t = y + 1 →
          bitLen y ≤ (cV : V) * power (bitLen x + 2) (kV : V) ∧
          g (vCode : V) x y ((cV : V) * power (bitLen x + 2) (kV : V)) = 2 := by
  have hev : (blTfnpCorrectOf E2 vCode cV kV).Evalb ![e] ↔
      ∀ x bx q : V, bx = bitLen x → q = power (bx + 2) (kV : V) →
        (∃ t y by_ : V, y + 1 = g e x 0 t ∧ by_ ≤ (cV : V) * q ∧ by_ = bitLen y ∧
          (2 : V) = g (vCode : V) x y ((cV : V) * q)) ∧
        ∀ t y by_ r2 : V, y + 1 = g e x 0 t → by_ = bitLen y →
          r2 = g (vCode : V) x y ((cV : V) * q) → by_ ≤ (cV : V) * q ∧ r2 = 2 := by
    bl_evalb_simp [blTfnpCorrectOf, hE2]
  rw [hev]
  constructor
  · intro h x
    obtain ⟨⟨t, y, by_, h1, hlen, hby, h2⟩, hsound⟩ := h x _ _ rfl rfl
    rw [hby] at hlen
    exact ⟨⟨t, y, h1.symm, hlen, h2.symm⟩, fun t' y' hy' => hsound t' y' (bitLen y') _ hy'.symm rfl rfl⟩
  · rintro h x _ _ rfl rfl
    obtain ⟨⟨t, y, h1, hlen, h2⟩, hsound⟩ := h x
    exact ⟨⟨t, y, bitLen y, h1.symm, hlen, rfl, h2.symm⟩,
      fun t' y' by' r2 hy' hby' hr2 => by rw [hby', hr2]; exact hsound t' y' hy'.symm⟩

private theorem blTfnpVerifierClockedOf_eval (E2 : 𝚺ᴬ₁.Semisentence 5) (g : V → V → V → V → V)
    (hE2 : ∀ v : Fin 5 → V, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (vCode cV kV : Nat) :
    (blTfnpVerifierClockedOf E2 vCode cV kV).Evalb (M := V) ![] ↔
      ∀ x y : V,
        g (vCode : V) x y ((cV : V) * power (bitLen x + 2) (kV : V)) ≠ 0 ∧
        (g (vCode : V) x y ((cV : V) * power (bitLen x + 2) (kV : V)) = 2 →
          bitLen y ≤ (cV : V) * power (bitLen x + 2) (kV : V)) := by
  have hev : (blTfnpVerifierClockedOf E2 vCode cV kV).Evalb (M := V) ![] ↔
      ∀ x y bx by_ q : V, bx = bitLen x → by_ = bitLen y → q = power (bx + 2) (kV : V) →
        (0 : V) ≠ g (vCode : V) x y ((cV : V) * q) ∧
        ((2 : V) = g (vCode : V) x y ((cV : V) * q) → by_ ≤ (cV : V) * q) := by
    bl_evalb_simp [blTfnpVerifierClockedOf, hE2]
  rw [hev]
  constructor
  · intro h x y
    obtain ⟨hne, hlen⟩ := h x y (bitLen x) (bitLen y) _ rfl rfl rfl
    exact ⟨hne.symm, fun h2 => hlen h2.symm⟩
  · rintro h x y _ _ _ rfl rfl rfl
    obtain ⟨hne, hlen⟩ := h x y
    exact ⟨hne.symm, fun h2 => hlen h2.symm⟩

private theorem blTfnpSearchTotalOf_eval (E2 : 𝚺ᴬ₁.Semisentence 5) (g : V → V → V → V → V)
    (hE2 : ∀ v : Fin 5 → V, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (vCode cV kV : Nat) :
    (blTfnpSearchTotalOf E2 vCode cV kV).Evalb (M := V) ![] ↔
      ∀ x : V, ∃ y : V,
        bitLen y ≤ (cV : V) * power (bitLen x + 2) (kV : V) ∧
        g (vCode : V) x y ((cV : V) * power (bitLen x + 2) (kV : V)) = 2 := by
  have hev : (blTfnpSearchTotalOf E2 vCode cV kV).Evalb (M := V) ![] ↔
      ∀ x bx q : V, bx = bitLen x → q = power (bx + 2) (kV : V) →
        ∃ y by_ : V, by_ = bitLen y ∧ by_ ≤ (cV : V) * q ∧ (2 : V) = g (vCode : V) x y ((cV : V) * q) := by
    bl_evalb_simp [blTfnpSearchTotalOf, hE2]
  rw [hev]
  constructor
  · intro h x
    obtain ⟨y, _, hby, hlen, h2⟩ := h x (bitLen x) _ rfl rfl
    rw [hby] at hlen
    exact ⟨y, hlen, h2.symm⟩
  · rintro h x _ _ rfl rfl
    obtain ⟨y, hlen, h2⟩ := h x
    exact ⟨y, bitLen y, rfl, hlen, h2.symm⟩

end BLAbstractEval

/-- Constructive `PrenexBounded` Π₁ certificate formula for bit-length-clocked `TFNP` relative to `ODef`. -/
def blTfnpCert (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSemisentence 1 :=
  ∀¹ (collectPi1 (blTfnpCertPiOf (evalRAM2Def ODef) vCode cV kV).val)

/-- Constructive boundedness proof (`PrenexBounded`) for `blTfnpCert`. -/
theorem blTfnpCert_supported (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) :
    PrenexBounded (blTfnpCert ODef vCode cV kV) :=
  collectPi1_prenexBounded (blTfnpCertPiOf (evalRAM2Def ODef) vCode cV kV).pi_prop

/-- Existential assertion that bit-length `TFNP` instance `(ODef, vCode, cV, kV)` is in `FP^O`. -/
def blTfnpExists (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSentence :=
  ∃¹ (blTfnpCert ODef vCode cV kV)

/-- Arithmetic predicate asserting solver `e` is total and sound for `(ODef, vCode, cV, kV)`. -/
def blTfnpCorrect (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSemisentence 1 :=
  blTfnpCorrectOf (evalRAM2Def ODef) vCode cV kV

/-- `PrenexBounded` matrix asserting solver `e` halts on all inputs `x` within `c * (bitLen x + 2)^k` steps. -/
def blTfnpRunsWithinMatrix (ODef : 𝚺ᴬ₁.Semisentence 3) : ArithmeticSemisentence 3 :=
  ∀¹ (collectPi1 (blTfnpRunsWithinPiOf (evalRAM2Def ODef)).val)

/-- Constructive boundedness proof (`PrenexBounded`) for `blTfnpRunsWithinMatrix`. -/
theorem blTfnpRunsWithinMatrix_supported (ODef : 𝚺ᴬ₁.Semisentence 3) :
    PrenexBounded (blTfnpRunsWithinMatrix ODef) :=
  collectPi1_prenexBounded (blTfnpRunsWithinPiOf (evalRAM2Def ODef)).pi_prop

/-- `∃ c k, ∀ x, ...` polynomial-time runtime formula in bit-length `bitLen x + 2`. -/
def blTfnpPolytime (ODef : 𝚺ᴬ₁.Semisentence 3) : ArithmeticSemisentence 1 :=
  rawCert (blTfnpRunsWithinMatrix ODef)

/-- `PrenexBounded` matrix combining solver correctness, witness-length bound, and bit-length clock `(c, k)`. -/
def blTfnpPsiMatrix (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSemisentence 3 :=
  ∀¹ (collectPi1 (blTfnpPsiPiOf (evalRAM2Def ODef) vCode cV kV).val)

/-- Constructive boundedness proof (`PrenexBounded`) for `blTfnpPsiMatrix`. -/
theorem blTfnpPsiMatrix_supported (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) :
    PrenexBounded (blTfnpPsiMatrix ODef vCode cV kV) :=
  collectPi1_prenexBounded (blTfnpPsiPiOf (evalRAM2Def ODef) vCode cV kV).pi_prop

/-- `rawCert`-packaged combined specification `(correctness ∧ bit-length polynomial clock)` for a solver `e`. -/
def blTfnpPsi (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSemisentence 1 :=
  rawCert (blTfnpPsiMatrix ODef vCode cV kV)

/-- Arithmetic sentence asserting verifier `vCode` halts within `cV * (bitLen x + 2)^kV` steps and
only accepts witnesses of bit-length `bitLen y ≤ cV * (bitLen x + 2)^kV`. -/
def blTfnpVerifierClocked (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSentence :=
  blTfnpVerifierClockedOf (evalRAM2Def ODef) vCode cV kV

/-- Bounded-length `Π₂^0` search totality sentence for bit-length `TFNP` instance `(ODef, vCode, cV, kV)`. -/
def blTfnpSearchTotal (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSentence :=
  blTfnpSearchTotalOf (evalRAM2Def ODef) vCode cV kV

/-! ### Bit-Length `BitLengthTFNP_Q1`–`BitLengthTFNP_Q4` Questions -/

/-- `BitLengthTFNP_Q1`: whenever `Peano ⊢ blTfnpExists`, `Heyting` proves the existential certificate. -/
def BitLengthTFNP_Q1 (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : Prop :=
  (Peano ⊢ blTfnpExists ODef vCode cV kV) →
    (StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading (blTfnpCert ODef vCode cV kV))

/-- `BitLengthTFNP_Q2`: Markov stability in `Heyting` for the existential bit-length `TFNP` certificate. -/
def BitLengthTFNP_Q2 (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : Prop :=
  StandardRoot.Heyting ⊢
    (∼∼(∃¹ intuitionisticReading (blTfnpCert ODef vCode cV kV)) 🡒
      ∃¹ intuitionisticReading (blTfnpCert ODef vCode cV kV))

/-- `BitLengthTFNP_Q3`: soundness-reflection extraction of a standard `Peano`-provable certificate from `ℕ`. -/
def BitLengthTFNP_Q3 (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : Prop :=
  (blTfnpExists ODef vCode cV kV).Evalb (M := Nat) ![] →
    ∃ w : Nat, Peano ⊢ (blTfnpCert ODef vCode cV kV)/[(↑w : ClosedTerm ℒₒᵣ)]

/-- `BitLengthTFNP_Q4`: existence of a uniform solver `U : Nat` that `Peano` proves correct and
conditionally bit-length polynomial-time whenever `blTfnpExists` holds. -/
def BitLengthTFNP_Q4 (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : Prop :=
  ∃ U : Nat,
    (Peano ⊢ (blTfnpCorrect ODef vCode cV kV)/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
    (Peano ⊢ (blTfnpExists ODef vCode cV kV 🡒 (blTfnpPolytime ODef)/[(↑U : ClosedTerm ℒₒᵣ)]))

private theorem bl_collectPi1_eval_iff {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    {n : Nat} (P : 𝚷ᴬ₁.Semisentence n) (v : Fin n → V) :
    (∀¹ (collectPi1 P.val)).Evalb v ↔ P.val.Evalb v := by
  have hs := Theory.Proof.sound (collectPi1_provable P.pi_prop) (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at hs
  simpa [Semiformula.Evalb] using (hs v).symm

private theorem bl_models_subst1_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (φ : ArithmeticSemisentence 1) (e : Nat) :
    (V↓[ℒₒᵣ] ⊧ φ/[(↑e : ClosedTerm ℒₒᵣ)]) ↔ φ.Evalb ![(e : V)] := by
  simp [models_iff, Semiformula.eval_substs, Semiformula.Evalb, numeral_eq_natCast]

private theorem bl_models_subst3_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (φ : ArithmeticSemisentence 3) (a b c : Nat) :
    (V↓[ℒₒᵣ] ⊧ φ/[(↑a : ClosedTerm ℒₒᵣ), ↑b, ↑c]) ↔ φ.Evalb ![(a : V), (b : V), (c : V)] := by
  have hv : (Semiterm.val (M := V) ![] Empty.elim ∘ ⇑(Rew.subst ![(↑a : ClosedTerm ℒₒᵣ), ↑b, ↑c]) ∘ Semiterm.bvar) =
      ![(a : V), (b : V), (c : V)] := by
    funext j
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Function.comp_def, numeral_eq_natCast]
    | ⟨_ + 3, hj⟩ => exact absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 _))
  simp only [models_iff, Rewriting.subst, Semiformula.eval_rew, hv, Empty.eq_elim, Semiformula.Evalb]

private theorem bl_models_rawCert_subst {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (M : ArithmeticSemisentence 3) (e : Nat) :
    (V↓[ℒₒᵣ] ⊧ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) ↔ ∃ c k : V, M.Evalb ![k, c, (e : V)] := by
  simp only [models_iff, rawCert, Rewriting.subst, Semiformula.eval_ex, Semiformula.eval_rew, Empty.eq_elim]
  refine exists_congr fun c => exists_congr fun k =>
    iff_of_eq (congrArg₂ (Semiformula.Eval · · M) ?_ (funext fun x => Empty.elim x))
  funext j
  match j with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Function.comp_def, numeral_eq_natCast]
  | ⟨_ + 3, hj⟩ => exact absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 _))

private theorem blTfnpCert_evalV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [𝚺ᴬ₁-Function₂[V] O via ODef]
    (vCode cV kV : Nat) (w : V) :
    (blTfnpCert ODef vCode cV kV).Evalb ![w] ↔
      ∀ x : V, ∃ y : V,
        evalRAM2V ODef O (program w) x 0 (coefficient w * power (bitLen x + 2) (exponent w)) = y + 1 ∧
        bitLen y ≤ (cV : V) * power (bitLen x + 2) (kV : V) ∧
        evalRAM2V ODef O (vCode : V) x y ((cV : V) * power (bitLen x + 2) (kV : V)) = 2 := by
  rw [blTfnpCert, bl_collectPi1_eval_iff]
  exact blTfnpCertPiOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) vCode cV kV w

private theorem blTfnpRunsWithinMatrix_evalV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [𝚺ᴬ₁-Function₂[V] O via ODef]
    (k c e : V) :
    (blTfnpRunsWithinMatrix ODef).Evalb ![k, c, e] ↔
      ∀ x : V, evalRAM2V ODef O e x 0 (c * power (bitLen x + 2) k) ≠ 0 := by
  rw [blTfnpRunsWithinMatrix, bl_collectPi1_eval_iff]
  exact blTfnpRunsWithinPiOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) k c e

private theorem blTfnpPsiMatrix_evalV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [𝚺ᴬ₁-Function₂[V] O via ODef]
    (vCode cV kV : Nat) (k c e : V) :
    (blTfnpPsiMatrix ODef vCode cV kV).Evalb ![k, c, e] ↔
      ∀ x : V, ∃ y : V,
        evalRAM2V ODef O e x 0 (c * power (bitLen x + 2) k) = y + 1 ∧
        bitLen y ≤ (cV : V) * power (bitLen x + 2) (kV : V) ∧
        evalRAM2V ODef O (vCode : V) x y ((cV : V) * power (bitLen x + 2) (kV : V)) = 2 := by
  rw [blTfnpPsiMatrix, bl_collectPi1_eval_iff]
  exact blTfnpPsiPiOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) vCode cV kV k c e

attribute [irreducible] blTfnpCert blTfnpRunsWithinMatrix blTfnpPsiMatrix

private theorem bl_verifier_output_eq_of_clocked {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [𝚺ᴬ₁-Function₂[V] O via ODef]
    {vCode cV kV : Nat} {x y s : V}
    (hClk : evalRAM2V ODef O (vCode : V) x y ((cV : V) * power (bitLen x + 2) (kV : V)) ≠ 0)
    (hAcc : evalRAM2V ODef O (vCode : V) x y s = 2) :
    evalRAM2V ODef O (vCode : V) x y ((cV : V) * power (bitLen x + 2) (kV : V)) = 2 := by
  rcases zero_or_succ (evalRAM2V ODef O (vCode : V) x y ((cV : V) * power (bitLen x + 2) (kV : V))) with h0 | ⟨r, hr⟩
  · exact absurd h0 hClk
  · have hAcc' : evalRAM2V ODef O (vCode : V) x y s = (1 : V) + 1 := by rw [hAcc]; norm_num
    rcases le_total s ((cV : V) * power (bitLen x + 2) (kV : V)) with hle | hle
    · have h1 := evalRAM2V_mono ODef O hle hAcc'
      simpa [show (1 : V) + 1 = 2 by norm_num] using h1
    · have h1 := evalRAM2V_mono ODef O hle hr
      rw [hAcc] at h1; rw [hr, h1]

private theorem bl_levin_clock_bound {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (vCode cV kV : Nat) (e₀ c₀ k₀ x : V) :
    660 * power ((vCode : V) + (e₀ + c₀ * power (bitLen x + 2) k₀ + (cV : V) * power (bitLen x + 2) (kV : V)) + 2) 4 ≤
      (660 * power ((vCode : V) + e₀ + c₀ + (cV : V) + 2) 4) * power (bitLen x + 2) ((k₀ + (kV : V)) * 4) := by
  let kM := k₀ + (kV : V)
  let A := (vCode : V) + e₀ + c₀ + (cV : V) + 2
  have hx1 : (1 : V) ≤ bitLen x + 2 := le_trans (by norm_num) le_add_self
  have hp1 : (1 : V) ≤ power (bitLen x + 2) kM := one_le_power hx1 kM
  have hp0 : power (bitLen x + 2) k₀ ≤ power (bitLen x + 2) kM := power_exp_mono hx1 le_self_add
  have hpV : power (bitLen x + 2) (kV : V) ≤ power (bitLen x + 2) kM := power_exp_mono hx1 le_add_self
  have hbase : (vCode : V) + (e₀ + c₀ * power (bitLen x + 2) k₀ + (cV : V) * power (bitLen x + 2) (kV : V)) + 2 ≤
      A * power (bitLen x + 2) kM := by
    have hconst : ((vCode : V) + e₀ + 2) * 1 ≤ ((vCode : V) + e₀ + 2) * power (bitLen x + 2) kM :=
      Arithmetic.mul_le_mul_left hp1
    calc (vCode : V) + (e₀ + c₀ * power (bitLen x + 2) k₀ + (cV : V) * power (bitLen x + 2) (kV : V)) + 2
        = ((vCode : V) + e₀ + 2) * 1 + c₀ * power (bitLen x + 2) k₀ + (cV : V) * power (bitLen x + 2) (kV : V) := by
            rw [mul_one]; ac_rfl
      _ ≤ ((vCode : V) + e₀ + 2) * power (bitLen x + 2) kM + c₀ * power (bitLen x + 2) kM +
            (cV : V) * power (bitLen x + 2) kM :=
          add_le_add (add_le_add hconst (Arithmetic.mul_le_mul_left hp0)) (Arithmetic.mul_le_mul_left hpV)
      _ = A * power (bitLen x + 2) kM := by rw [← add_mul, ← add_mul]; congr 1; dsimp only [A]; ac_rfl
  have hpow := power_base_mono hbase 4
  rw [mul_power, ← power_mul] at hpow
  calc 660 * power ((vCode : V) + (e₀ + c₀ * power (bitLen x + 2) k₀ + (cV : V) * power (bitLen x + 2) (kV : V)) + 2) 4
      ≤ 660 * (power A 4 * power (bitLen x + 2) (kM * 4)) := Arithmetic.mul_le_mul_left hpow
    _ = (660 * power A 4) * power (bitLen x + 2) (kM * 4) := (mul_assoc _ _ _).symm

/-- Unconditional `Peano` correctness of `uTFNPCode vCode` under bit-length clocks and witness bounds. -/
theorem pa_bl_tfnp_uTFNP_correct (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ O : M → M → M, 𝚺ᴬ₁-Function₂ O via ODef)
    (vCode cV kV : Nat)
    (hClk : Peano ⊢ blTfnpVerifierClocked ODef vCode cV kV)
    (hTot : Peano ⊢ blTfnpSearchTotal ODef vCode cV kV) :
    Peano ⊢ (blTfnpCorrect ODef vCode cV kV)/[(↑(uTFNPCode vCode) : ClosedTerm ℒₒᵣ)] := by
  apply complete.{0} Peano _; intro M _ _
  obtain ⟨O, _⟩ := hO M
  have hClkM : ∀ x y : M,
      evalRAM2V ODef O (vCode : M) x y ((cV : M) * power (bitLen x + 2) (kV : M)) ≠ 0 ∧
      (evalRAM2V ODef O (vCode : M) x y ((cV : M) * power (bitLen x + 2) (kV : M)) = 2 →
        bitLen y ≤ (cV : M) * power (bitLen x + 2) (kV : M)) :=
    (blTfnpVerifierClockedOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) vCode cV kV).mp
      (by simpa [models_iff, blTfnpVerifierClocked] using Theory.Proof.sound hClk (inferInstance : M↓[ℒₒᵣ] ⊧* Peano))
  have hTotM : ∀ x : M, ∃ y : M,
      bitLen y ≤ (cV : M) * power (bitLen x + 2) (kV : M) ∧
      evalRAM2V ODef O (vCode : M) x y ((cV : M) * power (bitLen x + 2) (kV : M)) = 2 :=
    (blTfnpSearchTotalOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) vCode cV kV).mp
      (by simpa [models_iff, blTfnpSearchTotal] using Theory.Proof.sound hTot (inferInstance : M↓[ℒₒᵣ] ⊧* Peano))
  rw [bl_models_subst1_eval, blTfnpCorrect, blTfnpCorrectOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O)]
  intro x; constructor
  · obtain ⟨yStar, _, hyStar⟩ := hTotM x
    obtain ⟨t, y, s, hEval, hVer⟩ := uTFNP_halts_of_witnessV (ODef := ODef) (O := O) vCode hyStar
    have hv2 := bl_verifier_output_eq_of_clocked (hClkM x y).1 hVer
    exact ⟨t, y, hEval, (hClkM x y).2 hv2, hv2⟩
  · intro t y hEval
    obtain ⟨s, _, hVer⟩ := uTFNP_soundV (ODef := ODef) (O := O) vCode hEval
    have hv2 := bl_verifier_output_eq_of_clocked (hClkM x y).1 hVer
    exact ⟨(hClkM x y).2 hv2, hv2⟩

/-- Unconditional `Peano` conditional bit-length polynomial-time theorem for `uTFNPCode vCode`:
in every model of `Peano` where ANY bit-length-polynomial solver exists, `uTFNPCode vCode`
runs in model bit-length polynomial time `C' * (bitLen x + 2)^{K'}`. -/
theorem pa_bl_tfnp_uTFNP_conditional_polytime (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ O : M → M → M, 𝚺ᴬ₁-Function₂ O via ODef)
    (vCode cV kV : Nat) :
    Peano ⊢ blTfnpExists ODef vCode cV kV 🡒 (blTfnpPolytime ODef)/[(↑(uTFNPCode vCode) : ClosedTerm ℒₒᵣ)] := by
  apply complete.{0} Peano _; intro M _ _
  obtain ⟨O, _⟩ := hO M
  simp only [models_iff, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
  intro hEx
  simp only [blTfnpExists, Semiformula.eval_ex] at hEx
  obtain ⟨w, hw⟩ := hEx
  rw [← models_iff]
  have hw' := (blTfnpCert_evalV (ODef := ODef) (O := O) vCode cV kV w).mp hw
  let e₀ := program w; let c₀ := coefficient w; let k₀ := exponent w
  rw [blTfnpPolytime, bl_models_rawCert_subst]
  refine ⟨660 * power ((vCode : M) + e₀ + c₀ + (cV : M) + 2) 4, (k₀ + (kV : M)) * 4,
    (blTfnpRunsWithinMatrix_evalV (ODef := ODef) (O := O) _ _ _).mpr fun x => ?_⟩
  obtain ⟨y₀, he₀, _, hv₀⟩ := hw' x
  obtain ⟨t, ht, y, _, hEval, _⟩ := uTFNP_halts_of_solverV (ODef := ODef) (O := O) vCode he₀ hv₀
  have hle : t ≤ (660 * power ((vCode : M) + e₀ + c₀ + (cV : M) + 2) 4) *
      power (bitLen x + 2) ((k₀ + (kV : M)) * 4) :=
    ht.trans (bl_levin_clock_bound vCode cV kV e₀ c₀ k₀ x)
  have hmono := evalRAM2V_mono ODef O hle hEval
  rw [hmono]; simp

/-- **Unconditional Bit-Length Universal `Q4` Theorem (`bitLength_tfnp_q4_unconditional`):**
For ANY bit-length-clocked `TFNP` specification `(ODef, vCode, cV, kV)` whose verifier clock,
witness-length bound, and bounded-length totality are provable in `Peano`, `BitLengthTFNP_Q4`
holds unconditionally via `uTFNPCode vCode` (no consistency assumption required!). -/
theorem bitLength_tfnp_q4_unconditional (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ O : M → M → M, 𝚺ᴬ₁-Function₂ O via ODef)
    (vCode cV kV : Nat)
    (hClk : Peano ⊢ blTfnpVerifierClocked ODef vCode cV kV)
    (hTot : Peano ⊢ blTfnpSearchTotal ODef vCode cV kV) :
    BitLengthTFNP_Q4 ODef vCode cV kV :=
  ⟨uTFNPCode vCode,
    pa_bl_tfnp_uTFNP_correct ODef hO vCode cV kV hClk hTot,
    pa_bl_tfnp_uTFNP_conditional_polytime ODef hO vCode cV kV⟩

/-- Exact equivalence `(blTfnpCorrect ∧ blTfnpPolytime) ↔ blTfnpPsi` for any program `U : Nat`. -/
theorem pa_bl_tfnp_correct_and_polytime_iff_psi (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ O : M → M → M, 𝚺ᴬ₁-Function₂ O via ODef)
    (vCode cV kV U : Nat) :
    Peano ⊢ (((blTfnpCorrect ODef vCode cV kV)/[(↑U : ClosedTerm ℒₒᵣ)] ⋏
      (blTfnpPolytime ODef)/[(↑U : ClosedTerm ℒₒᵣ)]) 🡘
      (blTfnpPsi ODef vCode cV kV)/[(↑U : ClosedTerm ℒₒᵣ)]) := by
  apply complete.{0} Peano _; intro M _ _
  obtain ⟨O, _⟩ := hO M
  simp only [models_iff, LogicalConnective.HomClass.map_iff, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.iff_eq, LogicalConnective.Prop.and_eq]
  simp only [← models_iff]
  rw [bl_models_subst1_eval, blTfnpCorrect, blTfnpCorrectOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O),
    blTfnpPolytime, bl_models_rawCert_subst, blTfnpPsi, bl_models_rawCert_subst]
  constructor
  · rintro ⟨hCorr, c, k, hRun⟩
    have hRun' := (blTfnpRunsWithinMatrix_evalV (ODef := ODef) (O := O) k c (U : M)).mp hRun
    refine ⟨c, k, (blTfnpPsiMatrix_evalV (ODef := ODef) (O := O) vCode cV kV k c (U : M)).mpr fun x => ?_⟩
    rcases zero_or_succ (evalRAM2V ODef O (U : M) x 0 (c * power (bitLen x + 2) k)) with h0 | ⟨y, hy⟩
    · exact absurd h0 (hRun' x)
    · obtain ⟨hlen, hv⟩ := (hCorr x).2 _ y hy
      exact ⟨y, hy, hlen, hv⟩
  · rintro ⟨c, k, hPsi⟩
    have hPsi' := (blTfnpPsiMatrix_evalV (ODef := ODef) (O := O) vCode cV kV k c (U : M)).mp hPsi
    refine ⟨fun x => ?_, c, k, (blTfnpRunsWithinMatrix_evalV (ODef := ODef) (O := O) k c (U : M)).mpr fun x => ?_⟩
    · obtain ⟨y, hy, hlen, hv⟩ := hPsi' x
      refine ⟨⟨c * power (bitLen x + 2) k, y, hy, hlen, hv⟩, fun t y' hy' => ?_⟩
      have hEq : y' + 1 = y + 1 := by
        rcases le_total t (c * power (bitLen x + 2) k) with hle | hle
        · have h1 := evalRAM2V_mono ODef O hle hy'; rw [hy] at h1; exact h1.symm
        · have h1 := evalRAM2V_mono ODef O hle hy; rw [hy'] at h1; exact h1
      rw [(add_left_inj 1).mp hEq]; exact ⟨hlen, hv⟩
    · obtain ⟨y, hy, _, _⟩ := hPsi' x; rw [hy]; simp

/-- Combined `Peano` implication from `blTfnpExists` to `blTfnpPsi/[↑(uTFNPCode vCode)]`. -/
theorem pa_bl_tfnp_uTFNP_conditional_psi (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ O : M → M → M, 𝚺ᴬ₁-Function₂ O via ODef)
    (vCode cV kV : Nat)
    (hClk : Peano ⊢ blTfnpVerifierClocked ODef vCode cV kV)
    (hTot : Peano ⊢ blTfnpSearchTotal ODef vCode cV kV) :
    Peano ⊢ blTfnpExists ODef vCode cV kV 🡒 (blTfnpPsi ODef vCode cV kV)/[(↑(uTFNPCode vCode) : ClosedTerm ℒₒᵣ)] :=
  Entailment.C_trans
    (Entailment.CK_of_C_of_C
      (Entailment.C_of_conseq (pa_bl_tfnp_uTFNP_correct ODef hO vCode cV kV hClk hTot))
      (pa_bl_tfnp_uTFNP_conditional_polytime ODef hO vCode cV kV))
    (Entailment.C_of_E_mp (pa_bl_tfnp_correct_and_polytime_iff_psi ODef hO vCode cV kV (uTFNPCode vCode)))

private theorem bl_heyting_rawCert_instance_of_pa_clock (M : ArithmeticSemisentence 3) (hM : PrenexBounded M)
    (e c k : Nat) (hp : Peano ⊢ M/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e]) :
    StandardRoot.Heyting ⊢ intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) := by
  have hcl (ω : Rew ℒₒᵣ Empty 0 Empty 0) (u : ClosedTerm ℒₒᵣ) : ω u = u := by
    rw [show ω = Rew.id by ext x; exact Fin.elim0 x; exact Empty.elim x]; simp
  have hrew : Rew.subst ![(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e] =
      (Rew.subst ![(↑k : ClosedTerm ℒₒᵣ)]).comp ((Rew.subst ![(↑c : ClosedTerm ℒₒᵣ)]).q.comp (Rew.subst ![(↑e : ClosedTerm ℒₒᵣ)]).q.q) := by
    ext j
    · rcases j with ⟨_ | _ | _ | _, hj⟩
      · rfl
      · exact (hcl ((Rew.subst ![(↑k : ClosedTerm ℒₒᵣ)]).comp Rew.bShift) ↑c).symm
      · exact (hcl (((Rew.subst ![(↑k : ClosedTerm ℒₒᵣ)]).comp (Rew.subst ![(↑c : ClosedTerm ℒₒᵣ)]).q).comp
          (Rew.bShift.comp Rew.bShift)) ↑e).symm
      · omega
    · exact Empty.elim j
  obtain ⟨d⟩ : StandardRoot.Heyting ⊢ (intuitionisticReading M ⇜ ![(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e]) := by
    simpa only [Rewriting.subst, reading_rew] using (reading_provable_iff_pa _ (hM.rew _)).mpr hp
  let N : Semisentenceᵢ ℒₒᵣ 2 := (Rew.subst ![(↑e : ClosedTerm ℒₒᵣ)]).q.q ▹ intuitionisticReading M
  let N1 : Semisentenceᵢ ℒₒᵣ 1 := (Rew.subst ![(↑c : ClosedTerm ℒₒᵣ)]).q ▹ N
  have d1 : StandardRoot.Heyting.Proof (N1/[(↑k : ClosedTerm ℒₒᵣ)]) := by
    simpa only [N1, N, Rewriting.subst, ← TransitiveRewriting.comp_app, ← hrew] using d
  have d2 : StandardRoot.Heyting.Proof ((∃¹ N)/[(↑c : ClosedTerm ℒₒᵣ)]) := by
    simpa only [N1, Rewriting.subst, Rewriting.app_exs] using PNP.NegativeCertificates.existsIntro N1 (↑k : ClosedTerm ℒₒᵣ) d1
  have d3 : StandardRoot.Heyting.Proof (∃¹ (∃¹ N)) := PNP.NegativeCertificates.existsIntro (∃¹ N) (↑c : ClosedTerm ℒₒᵣ) d2
  exact ⟨by simpa only [N, rawCert, Rewriting.subst, Rewriting.app_exs,
    reading_rew, intuitionisticReading] using d3⟩

/-- **Bit-Length `BitLengthTFNP_Q1` Clock-Extraction Equivalence:**
Whenever `Peano ⊢ blTfnpExists`, `BitLengthTFNP_Q1` holds iff `Peano` certifies some standard
bit-length polynomial clock `(c, k) : Nat` for `uTFNPCode vCode`, iff `Heyting` proves
`intuitionisticReading (blTfnpPsi/[↑(uTFNPCode vCode)])`. -/
theorem bitLength_tfnp_q1_iff_uTFNP_clock_extraction (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ O : M → M → M, 𝚺ᴬ₁-Function₂ O via ODef)
    (vCode cV kV : Nat)
    (hClk : Peano ⊢ blTfnpVerifierClocked ODef vCode cV kV)
    (hTot : Peano ⊢ blTfnpSearchTotal ODef vCode cV kV)
    (hEx : Peano ⊢ blTfnpExists ODef vCode cV kV) :
    (BitLengthTFNP_Q1 ODef vCode cV kV ↔
      ∃ c k : Nat, Peano ⊢ (blTfnpRunsWithinMatrix ODef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)]) ∧
    (BitLengthTFNP_Q1 ODef vCode cV kV ↔
      ∃ c k : Nat, Peano ⊢ (blTfnpPsiMatrix ODef vCode cV kV)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)]) ∧
    (BitLengthTFNP_Q1 ODef vCode cV kV ↔
      StandardRoot.Heyting ⊢ intuitionisticReading ((blTfnpPsi ODef vCode cV kV)/[(↑(uTFNPCode vCode) : ClosedTerm ℒₒᵣ)])) := by
  have hQ1Cert : BitLengthTFNP_Q1 ODef vCode cV kV ↔
      ∃ w : Nat, Peano ⊢ (blTfnpCert ODef vCode cV kV)/[(↑w : ClosedTerm ℒₒᵣ)] :=
    ⟨fun h1 => (existential_iff_pa_certificate _ (blTfnpCert_supported ODef vCode cV kV)).mp (h1 hEx),
     fun hw _ => (existential_iff_pa_certificate _ (blTfnpCert_supported ODef vCode cV kV)).mpr hw⟩
  have hCorr := pa_bl_tfnp_uTFNP_correct ODef hO vCode cV kV hClk hTot
  have hClockToPsi : ∀ c k : Nat,
      (Peano ⊢ (blTfnpRunsWithinMatrix ODef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)]) →
      Peano ⊢ (blTfnpPsiMatrix ODef vCode cV kV)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)] := by
    intro c k hRun
    apply complete.{0} Peano _; intro M _ _
    obtain ⟨O, _⟩ := hO M
    have hRunM := (blTfnpRunsWithinMatrix_evalV (ODef := ODef) (O := O) (k : M) (c : M) (uTFNPCode vCode : M)).mp
      ((bl_models_subst3_eval _ k c (uTFNPCode vCode)).mp (Theory.Proof.sound hRun (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)))
    have hCorrM := (blTfnpCorrectOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) vCode cV kV (uTFNPCode vCode : M)).mp
      ((bl_models_subst1_eval _ (uTFNPCode vCode)).mp (Theory.Proof.sound hCorr (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)))
    rw [bl_models_subst3_eval, blTfnpPsiMatrix_evalV (ODef := ODef) (O := O)]
    intro x
    rcases zero_or_succ (evalRAM2V ODef O (uTFNPCode vCode : M) x 0 ((c : M) * power (bitLen x + 2) (k : M))) with h0 | ⟨y, hy⟩
    · exact absurd h0 (hRunM x)
    · obtain ⟨hlen, hv⟩ := (hCorrM x).2 _ y hy
      exact ⟨y, hy, hlen, hv⟩
  have hPsiToCert : ∀ c k : Nat,
      (Peano ⊢ (blTfnpPsiMatrix ODef vCode cV kV)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)]) →
      ∃ w : Nat, Peano ⊢ (blTfnpCert ODef vCode cV kV)/[(↑w : ClosedTerm ℒₒᵣ)] := by
    intro c k hPsi
    let w := PNP.CodedClockedFamily.index (uTFNPCode vCode) c k
    refine ⟨w, complete.{0} Peano _ fun M _ _ => ?_⟩
    obtain ⟨O, _⟩ := hO M
    have hPsiM := (blTfnpPsiMatrix_evalV (ODef := ODef) (O := O) vCode cV kV (k : M) (c : M) (uTFNPCode vCode : M)).mp
      ((bl_models_subst3_eval _ k c (uTFNPCode vCode)).mp (Theory.Proof.sound hPsi (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)))
    have hwEq : (w : M) = pack (uTFNPCode vCode : M) (c : M) (k : M) := by
      simp [w, PNP.CodedClockedFamily.index, pack, pair_natCast]
    rw [bl_models_subst1_eval, blTfnpCert_evalV (ODef := ODef) (O := O), hwEq]
    simpa using hPsiM
  have hCertToClock : (∃ w : Nat, Peano ⊢ (blTfnpCert ODef vCode cV kV)/[(↑w : ClosedTerm ℒₒᵣ)]) →
      ∃ c k : Nat, Peano ⊢ (blTfnpRunsWithinMatrix ODef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)] := by
    rintro ⟨w, hw⟩
    let e₀ := w.unpair.1; let c₀ := w.unpair.2.unpair.1; let k₀ := w.unpair.2.unpair.2
    let C := 660 * (vCode + e₀ + c₀ + cV + 2) ^ 4
    let K := (k₀ + kV) * 4
    refine ⟨C, K, complete.{0} Peano _ fun M _ _ => ?_⟩
    obtain ⟨O, _⟩ := hO M
    have hwM := (blTfnpCert_evalV (ODef := ODef) (O := O) vCode cV kV (w : M)).mp
      ((bl_models_subst1_eval _ w).mp (Theory.Proof.sound hw (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)))
    have hwEq : (w : M) = pack (e₀ : M) (c₀ : M) (k₀ : M) := by
      have hn : w = Nat.pair e₀ (Nat.pair c₀ k₀) := by
        dsimp only [e₀, c₀, k₀]; rw [Nat.pair_unpair (w.unpair.2), Nat.pair_unpair w]
      rw [hn, pack, pair_natCast, pair_natCast]
    rw [hwEq, program_pack, coefficient_pack, exponent_pack] at hwM
    rw [bl_models_subst3_eval, blTfnpRunsWithinMatrix_evalV (ODef := ODef) (O := O)]
    intro x
    obtain ⟨y₀, he₀, _, hv₀⟩ := hwM x
    obtain ⟨t, ht, y, _, hEval, _⟩ := uTFNP_halts_of_solverV (ODef := ODef) (O := O) vCode he₀ hv₀
    have hCeq : (C : M) = 660 * power ((vCode : M) + (e₀ : M) + (c₀ : M) + (cV : M) + 2) 4 := by
      have hn4 : (4 : M) = (((0 + 1) + 1) + 1) + 1 := by
        rw [(Nat.cast_ofNat (n := 4)).symm, show (4 : Nat) = (((0 + 1) + 1) + 1) + 1 from rfl]
        simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one]
      rw [hn4, power_succ, power_succ, power_succ, power_succ, power_zero, one_mul]
      simp only [C, Nat.pow_succ, Nat.pow_zero, one_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    have hKeq : (K : M) = ((k₀ : M) + (kV : M)) * 4 := by
      simp only [K, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    rw [hCeq, hKeq]
    have hmono := evalRAM2V_mono ODef O (ht.trans (bl_levin_clock_bound vCode cV kV (e₀ : M) (c₀ : M) (k₀ : M) x)) hEval
    rw [hmono]; exact ne_of_gt (add_pos_of_nonneg_of_pos (Arithmetic.zero_le y) Arithmetic.zero_lt_one)
  have h1 : BitLengthTFNP_Q1 ODef vCode cV kV ↔
      ∃ c k : Nat, Peano ⊢ (blTfnpRunsWithinMatrix ODef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)] :=
    hQ1Cert.trans ⟨hCertToClock, fun ⟨c, k, h⟩ => hPsiToCert c k (hClockToPsi c k h)⟩
  have h2 : BitLengthTFNP_Q1 ODef vCode cV kV ↔
      ∃ c k : Nat, Peano ⊢ (blTfnpPsiMatrix ODef vCode cV kV)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)] :=
    hQ1Cert.trans ⟨fun h => let ⟨c, k, hc⟩ := hCertToClock h; ⟨c, k, hClockToPsi c k hc⟩,
      fun ⟨c, k, h⟩ => hPsiToCert c k h⟩
  have h3 : BitLengthTFNP_Q1 ODef vCode cV kV ↔
      StandardRoot.Heyting ⊢ intuitionisticReading ((blTfnpPsi ODef vCode cV kV)/[(↑(uTFNPCode vCode) : ClosedTerm ℒₒᵣ)]) :=
    h2.trans ⟨fun ⟨c, k, hp⟩ => bl_heyting_rawCert_instance_of_pa_clock _ (blTfnpPsiMatrix_supported ODef vCode cV kV) _ c k hp,
      fun hh => heyting_rawCert_instance_has_pa_clock _ (uTFNPCode vCode) hh⟩
  exact ⟨h1, h2, h3⟩

end ArithmetizedBitLengthTFNP

/-! ## Section 4: Switched Bit-Length `PPP^O` Separation (`BitLengthTFNP_Q4 ∧ ¬Q1 ∧ ¬Q2 ∧ ¬Q3`) -/

section SwitchedBitLengthPPP

open PNP.PrimitiveProofPredicate (leastProofSigmaComp leastProofPiComp
  leastProofSigmaComp_eval leastProofPiComp_eval leastProofBool leastProofBool_iff)

local macro "bl_fast_pa" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := FastORing.instISigma1OfPeano;
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := FastORing.instPAminusOfPeano;
  have : CharZero $v := FastORingSimp.instCharZeroORing))

local macro "bl_fast_is1" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := FastORing.instPAminusOfISigma1;
  have : CharZero $v := FastORingSimp.instCharZeroORing))

section BLHelpers
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem bl_subDef_spec (a b : V) :
    (b ≤ a → a = b + (a - b)) ∧ (a < b → a - b = 0) := by
  have hsub : subDef.val.Evalb ![a - b, a, b] := by simp
  bl_evalb_simp [subDef] at hsub; exact hsub

private theorem bl_one_add_sub_one {x : V} (h : (1 : V) ≤ x) :
    x = (x - 1) + 1 := by
  rw [add_comm]; exact (bl_subDef_spec x 1).1 h

private theorem bl_one_sub_sub_eq (a b : V) :
    (1 : V) - (b - a) = by classical exact if b ≤ a then 1 else 0 := by
  bl_fast_is1 V; classical
  by_cases h : b ≤ a
  · have hz : b - a = 0 := by simp [h]
    simp [h, hz]
  · have hlt : a < b := lt_of_not_ge h
    have hneq : b - a ≠ 0 := by
      intro hz
      have heq := (bl_subDef_spec b a).1 (le_of_lt hlt)
      rw [hz, add_zero] at heq
      exact ne_of_lt hlt heq.symm
    have h1 : (1 : V) ≤ b - a := pos_iff_one_le.mp (pos_iff_ne_zero.mpr hneq)
    simp [h, h1]

private theorem bl_memRead_write_eq {m : V} (hm : FFL.FirstOrder.Arithmetic.Seq m)
    (a v : V) : memRead (memWrite m a v) a = v := by
  rw [memRead_memWrite hm]; simp only [eq_self, ↓reduceIte]

private theorem bl_memRead_write_ne {m : V} (hm : FFL.FirstOrder.Arithmetic.Seq m)
    {a a' : V} (v : V) (h : a ≠ a') : memRead (memWrite m a v) a' = memRead m a' := by
  rw [memRead_memWrite hm]; simp only [h, ↓reduceIte]

private theorem bl_memWrite_step {m : V} (hm : FFL.FirstOrder.Arithmetic.Seq m)
    (a v : V) :
    ∃ m', memWrite m a v = m' ∧ FFL.FirstOrder.Arithmetic.Seq m' ∧ memRead m' a = v ∧
      ∀ k : V, k ≠ a → memRead m' k = memRead m k :=
  ⟨memWrite m a v, rfl, seq_memWrite hm a v, bl_memRead_write_eq hm a v,
    fun _ hk => bl_memRead_write_ne hm v hk.symm⟩

private theorem bl_mr {m : V} (n : Nat) [Nat.AtLeastTwo n] {v : V}
    (h : memRead m (n : V) = v) : memRead m (OfNat.ofNat n) = v := by
  have : ((OfNat.ofNat n : Nat) : V) = OfNat.ofNat n := Nat.cast_ofNat
  exact this ▸ h

private theorem bl_memWrite_nat_step [CharZero V] {m : V} (hm : FFL.FirstOrder.Arithmetic.Seq m)
    (a : Nat) (v : V) :
    ∃ m', memWrite m (a : V) v = m' ∧ FFL.FirstOrder.Arithmetic.Seq m' ∧ memRead m' (a : V) = v ∧
      ∀ k : Nat, k ≠ a → memRead m' (k : V) = memRead m (k : V) :=
  ⟨memWrite m (a : V) v, rfl, seq_memWrite hm (a : V) v, bl_memRead_write_eq hm (a : V) v,
    fun _ hk => bl_memRead_write_ne hm v (Nat.cast_injective.ne hk).symm⟩

private theorem bl_reg_eq {m : V} {n : Nat} [Nat.AtLeastTwo n] {v : V}
    (h : memRead m (OfNat.ofNat n) = v) : memRead m (n : V) = v := by
  have : ((OfNat.ofNat n : Nat) : V) = OfNat.ofNat n := Nat.cast_ofNat
  exact this.symm ▸ h

private theorem bl_add_le_l [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {a b c : V} (h : b ≤ c) : a + b ≤ a + c :=
  add_le_add_right h a

private theorem bl_add_le_r [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {a b c : V} (h : a ≤ b) : a + c ≤ b + c :=
  add_le_add_left h c

private theorem bl_mul_le_mul_v [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {a b c d : V} (h1 : a ≤ b) (h2 : c ≤ d) :
    a * c ≤ b * d :=
  _root_.mul_le_mul h1 h2 (Arithmetic.zero_le _) (Arithmetic.zero_le _)

private theorem bl_execOpV_0 (O : V → V → V) (pc m a b c : V) :
    execOpV O pc m ⟪0, ⟪a, ⟪b, c⟫⟫⟫ = ⟪pc + 1, memWrite m a b⟫ := by
  bl_fast_is1 V
  unfold execOpV; simp only [pi₁_pair, pi₂_pair, ↓reduceIte]

private theorem bl_sub_eq_zero_iff (a b : V) : a - b = 0 ↔ a ≤ b := by
  bl_fast_is1 V
  constructor
  · intro hz
    by_contra hlt
    have hgt : b < a := lt_of_not_ge hlt
    have hadd := (bl_subDef_spec a b).1 (le_of_lt hgt)
    rw [hz, add_zero] at hadd
    exact ne_of_lt hgt hadd.symm
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact (bl_subDef_spec a b).2 hlt
    · simp

private theorem bl_execOpV_1 (O : V → V → V) (pc m a b c : V) :
    execOpV O pc m ⟪1, ⟪a, ⟪b, c⟫⟫⟫ = ⟪pc + 1, memWrite m a (memRead m b + memRead m c)⟫ := by
  bl_fast_is1 V
  unfold execOpV; simp only [pi₁_pair, pi₂_pair, _root_.one_ne_zero, ↓reduceIte]

private theorem bl_execOpV_2 (O : V → V → V) (pc m a b c : V) :
    execOpV O pc m ⟪2, ⟪a, ⟪b, c⟫⟫⟫ = ⟪pc + 1, memWrite m a (memRead m b - memRead m c)⟫ := by
  bl_fast_is1 V
  unfold execOpV; simp only [pi₁_pair, pi₂_pair, show (2 : V) ≠ 0 by norm_num,
    show (2 : V) ≠ 1 by norm_num, ↓reduceIte]

private theorem bl_execOpV_5 (O : V → V → V) (pc m a b c : V) :
    execOpV O pc m ⟪5, ⟪a, ⟪b, c⟫⟫⟫ = ⟪by classical exact if memRead m a = 0 then b else pc + 1, m⟫ := by
  bl_fast_is1 V; classical
  unfold execOpV; simp only [pi₁_pair, pi₂_pair, show (5 : V) ≠ 0 by norm_num,
    show (5 : V) ≠ 1 by norm_num, show (5 : V) ≠ 2 by norm_num,
    show (5 : V) ≠ 3 by norm_num, show (5 : V) ≠ 4 by norm_num, ↓reduceIte]

end BLHelpers

section BLHelpersPeano
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

private theorem bl_execInstrLine_const (O : V → V → V) (d v : Nat) (m : V) :
    execInstrLine O (mkConst d v) m = memWrite m (d : V) (v : V) := by
  dsimp only [execInstrLine, mkConst]; simp only [↓reduceIte]

private theorem bl_execInstrLine_add (O : V → V → V) (d a b : Nat) (m : V) :
    execInstrLine O (mkAdd d a b) m = memWrite m (d : V) (memRead m (a : V) + memRead m (b : V)) := by
  dsimp only [execInstrLine, mkAdd]; simp only [Nat.reduceEqDiff, ↓reduceIte]

private theorem bl_execInstrLine_sub (O : V → V → V) (d a b : Nat) (m : V) :
    execInstrLine O (mkSub d a b) m = memWrite m (d : V) (memRead m (a : V) - memRead m (b : V)) := by
  dsimp only [execInstrLine, mkSub]; simp only [Nat.reduceEqDiff, ↓reduceIte]

private theorem bl_execInstrLine_mov (O : V → V → V) (d s : Nat) {m : V}
    (hz : memRead m 15 = 0) :
    execInstrLine O (mkMov d s) m = memWrite m (d : V) (memRead m (s : V)) := by
  bl_fast_pa V
  dsimp only [mkMov]; rw [bl_execInstrLine_add]; simp only [rZero, Nat.cast_ofNat, hz, add_zero]

private theorem bl_execInstrLine_unpair (O : V → V → V) (d1 d2 a : Nat) (m : V) :
    execInstrLine O (mkUnpair d1 d2 a) m =
      memWrite (memWrite m (d1 : V) (π₁ (memRead m (a : V)))) (d2 : V) (π₂ (memRead m (a : V))) := by
  dsimp only [execInstrLine, mkUnpair]; simp only [Nat.reduceEqDiff, ↓reduceIte]

private theorem bl_execInstrLine_oracle (O : V → V → V) (d a b : Nat) (m : V) :
    execInstrLine O (mkOracle d a b) m = memWrite m (d : V) (O (memRead m (a : V)) (memRead m (b : V))) := by
  dsimp only [execInstrLine, mkOracle]; simp only [Nat.reduceEqDiff, ↓reduceIte]

end BLHelpersPeano

/-! ### Part 4A: Concrete Bit-Length `PPP` Collision Verifier `vProgBitLenPPP` (`cV = 13, kV = 1`) -/

/-- Straight-line preamble initializing the bit-length doubling loop on `r0 = x` (`r1 = y` preserved):
sets `r15 = 0`, `r6 = 1`, `r10 = x + 1`, `r4 = 1`, `r5 = 0`, `r7 = 2`, `r8 = 2 - (x + 1)`,
and `r11 = 1 - (2 - (x + 1))` (`1` iff `0 < bitLen x`). -/
def bitLenPre : Prog :=
  [mkConst rZero 0, mkConst 6 1, mkAdd 10 0 6,
   mkConst 4 1, mkConst 5 0, mkAdd 7 4 4,
   mkSub 8 7 10, mkConst 11 1, mkSub 11 11 8]

/-- Straight-line body of the bit-length doubling loop: advances `r4 := 2^(k+1)`, `r5 := k + 1`,
`r7 := 2^(k+2)`, `r8 := 2^(k+2) - (x + 1)`, and `r11 := 1 - r8` (`1` iff `k + 1 < bitLen x`). -/
def bitLenBody : Prog :=
  [mkAdd 4 4 4, mkAdd 5 5 6, mkAdd 7 4 4,
   mkSub 8 7 10, mkConst 11 1, mkSub 11 11 8]

/-- Combined bit-length computation prefix (`17` instructions): computes `r4 = 2^{bitLen x}` and
`r5 = bitLen x` from `r0 = x` while preserving `r1 = y`, `r6 = 1`, `r15 = 0`. -/
def bitLenPrefixProg : Prog :=
  seqB bitLenPre (whileNZ 11 bitLenBody)

/-- Concrete `#[]`-axiom `OracleRAM` verifier for the bit-length Pigeonhole Principle (`PPP^O`):
on input `(x, y)`, computes `n = bitLen x` and `P = 2^n` in `O(bitLen x)` steps, then queries
`O n (π₁ y)` and `O n (π₂ y)` (`2` oracle queries) and accepts (`output = 1`, tag `= 2`) iff
`π₁ y < π₂ y ≤ 2^{bitLen x} ∧ O (bitLen x) (π₁ y) = O (bitLen x) (π₂ y)`, all within
`13 * (bitLen x + 2)` steps. -/
def vProgBitLenPPP : Prog :=
  seqB bitLenPrefixProg (
  seqB [mkMov 0 5] (
  seqB vPPPCheck (
  seqB (ifZero 9 [mkConst 0 1] [mkConst 0 0]) [mkHalt])))

/-- Gödel code of `vProgBitLenPPP`. -/
def vCodeBitLenPPP : Nat := Encodable.encode vProgBitLenPPP

/-- `vProgBitLenPPP` performs exactly `2` oracle queries (`mkOracle 7 0 2` and `mkOracle 8 0 3`). -/
theorem vProgBitLenPPP_oracleQueryCount :
    (vProgBitLenPPP.filter (fun ins => ins.1 == 7)).length = 2 := by
  decide

private def bitLenInvDef : ArithmeticSemisentence 3 :=
  “k m p. :Seq m ∧ ∃ x y bx p2, !pi₁Def x p ∧ !pi₂Def y p ∧ !bitLenDef.val bx x ∧
    !memReadDef y m 1 ∧ !powerDef.val p2 k 2 ∧ !memReadDef p2 m 4 ∧ !memReadDef k m 5 ∧
    !memReadDef 1 m 6 ∧ !memReadDef (x + 1) m 10 ∧ !memReadDef 0 m 15 ∧
    ((k < bx ∧ !memReadDef 1 m 11) ∨ (bx ≤ k ∧ !memReadDef 0 m 11))”

section BitLenPPPPeano
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

private theorem bl_bitLenPre_execLine {O : V → V → V} (x y : V) :
    ∃ m1, execLine O bitLenPre (initMem x y) = m1 ∧ FFL.FirstOrder.Arithmetic.Seq m1 ∧
      memRead m1 1 = y ∧ memRead m1 4 = 1 ∧ memRead m1 5 = 0 ∧
      memRead m1 6 = 1 ∧ memRead m1 10 = x + 1 ∧ memRead m1 15 = 0 ∧
      memRead m1 11 = (by classical exact if (0 : V) < bitLen x then 1 else 0) := by
  bl_fast_pa V; classical
  have hm0 : FFL.FirstOrder.Arithmetic.Seq (initMem x y) := seq_initMem x y
  have hm0_0 : memRead (initMem x y) (0 : Nat) = x := by simp only [Nat.cast_zero, memRead_initMem_zero]
  have hm0_1 : memRead (initMem x y) (1 : Nat) = y := by simp only [Nat.cast_one, memRead_initMem_one]
  obtain ⟨q1, hq1Eq, hq1Seq, hq1_15, hq1Pres⟩ := bl_memWrite_nat_step hm0 15 0
  obtain ⟨q2, hq2Eq, hq2Seq, hq2_6, hq2Pres⟩ := bl_memWrite_nat_step hq1Seq 6 1
  have hq2_0 : memRead q2 (0 : Nat) = x := by rw [hq2Pres 0 (by decide), hq1Pres 0 (by decide), hm0_0]
  obtain ⟨q3, hq3Eq, hq3Seq, hq3_10, hq3Pres⟩ := bl_memWrite_nat_step hq2Seq 10 (x + 1)
  obtain ⟨q4, hq4Eq, hq4Seq, hq4_4, hq4Pres⟩ := bl_memWrite_nat_step hq3Seq 4 1
  obtain ⟨q5, hq5Eq, hq5Seq, hq5_5, hq5Pres⟩ := bl_memWrite_nat_step hq4Seq 5 0
  have hq5_4 : memRead q5 (4 : Nat) = 1 := by rw [hq5Pres 4 (by decide), hq4_4]
  obtain ⟨q6, hq6Eq, hq6Seq, hq6_7, hq6Pres⟩ := bl_memWrite_nat_step hq5Seq 7 (1 + 1)
  have hq6_10 : memRead q6 (10 : Nat) = x + 1 := by
    rw [hq6Pres 10 (by decide), hq5Pres 10 (by decide), hq4Pres 10 (by decide), hq3_10]
  obtain ⟨q7, hq7Eq, hq7Seq, hq7_8, hq7Pres⟩ := bl_memWrite_nat_step hq6Seq 8 ((1 + 1) - (x + 1))
  obtain ⟨q8, hq8Eq, hq8Seq, hq8_11, hq8Pres⟩ := bl_memWrite_nat_step hq7Seq 11 1
  have hq8_8 : memRead q8 (8 : Nat) = (1 + 1) - (x + 1) := by rw [hq8Pres 8 (by decide), hq7_8]
  obtain ⟨m1, hm1Eq, hm1Seq, hm1_11, hm1Pres⟩ := bl_memWrite_nat_step hq8Seq 11 (1 - ((1 + 1) - (x + 1)))
  have h2le : (2 : V) ≤ x + 1 ↔ (0 : V) < bitLen x := by
    constructor
    · intro hle
      by_contra hnz
      have hz : bitLen x = 0 := le_antisymm (not_lt.mp hnz) (Arithmetic.zero_le _)
      have hb := (bitLen_bounds x).2
      rw [hz, zero_add, power_one] at hb
      exact not_lt_of_ge hle hb
    · intro hpos
      have hp := power_exp_mono (show (1 : V) ≤ 2 from one_le_two) (pos_iff_one_le.mp hpos)
      rw [power_one] at hp
      exact hp.trans (bitLen_bounds x).1
  refine ⟨m1, ?_, hm1Seq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bitLenPre, rZero,
      execLine_cons, bl_execInstrLine_const, Nat.cast_zero (R := V), hq1Eq,
      execLine_cons, bl_execInstrLine_const, Nat.cast_one (R := V), hq2Eq,
      execLine_cons, bl_execInstrLine_add, hq2_0, hq2_6, hq3Eq,
      execLine_cons, bl_execInstrLine_const, Nat.cast_one (R := V), hq4Eq,
      execLine_cons, bl_execInstrLine_const, Nat.cast_zero (R := V), hq5Eq,
      execLine_cons, bl_execInstrLine_add, hq5_4, hq6Eq,
      execLine_cons, bl_execInstrLine_sub, hq6_7, hq6_10, hq7Eq,
      execLine_cons, bl_execInstrLine_const, Nat.cast_one (R := V), hq8Eq,
      execLine_cons, bl_execInstrLine_sub, hq8_11, hq8_8, hm1Eq, execLine_nil]
  · rw [← Nat.cast_one (R := V), hm1Pres 1 (by decide), hq8Pres 1 (by decide), hq7Pres 1 (by decide),
      hq6Pres 1 (by decide), hq5Pres 1 (by decide), hq4Pres 1 (by decide),
      hq3Pres 1 (by decide), hq2Pres 1 (by decide), hq1Pres 1 (by decide), hm0_1]
  · exact bl_mr 4 (by rw [hm1Pres 4 (by decide), hq8Pres 4 (by decide), hq7Pres 4 (by decide),
      hq6Pres 4 (by decide), hq5_4])
  · exact bl_mr 5 (by rw [hm1Pres 5 (by decide), hq8Pres 5 (by decide), hq7Pres 5 (by decide),
      hq6Pres 5 (by decide), hq5_5])
  · exact bl_mr 6 (by rw [hm1Pres 6 (by decide), hq8Pres 6 (by decide), hq7Pres 6 (by decide),
      hq6Pres 6 (by decide), hq5Pres 6 (by decide), hq4Pres 6 (by decide),
      hq3Pres 6 (by decide), hq2_6])
  · exact bl_mr 10 (by rw [hm1Pres 10 (by decide), hq8Pres 10 (by decide), hq7Pres 10 (by decide), hq6_10])
  · exact bl_mr 15 (by rw [hm1Pres 15 (by decide), hq8Pres 15 (by decide), hq7Pres 15 (by decide),
      hq6Pres 15 (by decide), hq5Pres 15 (by decide), hq4Pres 15 (by decide),
      hq3Pres 15 (by decide), hq2Pres 15 (by decide), hq1_15])
  · exact bl_mr 11 (by
      rw [hm1_11, one_add_one_eq_two, bl_one_sub_sub_eq]
      by_cases h0 : (0 : V) < bitLen x
      · simp only [h0, h2le.mpr h0, ↓reduceIte]
      · simp only [h0, mt h2le.mp h0, ↓reduceIte])

private theorem bl_pow2_add_two (i : V) :
    (power 2 i + power 2 i) + (power 2 i + power 2 i) = power 2 (i + 2) := by
  bl_fast_pa V
  have h1 : power 2 i + power 2 i = power 2 (i + 1) := by rw [power_succ, mul_two]
  have h2 : power 2 (i + 1) + power 2 (i + 1) = power 2 ((i + 1) + 1) := by
    conv_rhs => rw [power_succ, mul_two]
  rw [h1, h2, add_assoc, one_add_one_eq_two]

private theorem bl_bitLenPrefix_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V}
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] {e : V} {base : Nat}
    (hInst : InstalledAt e base bitLenPrefixProg) (x y : V) :
    ∃ t m, t ≤ 8 * bitLen x + 10 ∧ FFL.FirstOrder.Arithmetic.Seq m ∧
      RunsB ODef O e (base : V) ((base + bitLenPrefixProg.length : Nat) : V) (initMem x y) m t ∧
      memRead m 1 = y ∧ memRead m 4 = power 2 (bitLen x) ∧ memRead m 5 = bitLen x ∧
      memRead m 6 = 1 ∧ memRead m 15 = 0 := by
  bl_fast_pa V; classical
  have hPreInst := installedAt_seqB_left hInst
  have hLoopInst := installedAt_seqB_right hInst
  have hPreRun := RunsB.straight (ODef := ODef) (O := O) bitLenPre hPreInst (by decide) (initMem x y)
  obtain ⟨m1, hm1Eq, hm1Seq, hm1_1, hm1_4, hm1_5, hm1_6, hm1_10, hm1_15, hm1_11⟩ :=
    bl_bitLenPre_execLine (O := O) x y
  rw [hm1Eq] at hPreRun
  let Inv : V → V → Prop := fun k mk =>
    FFL.FirstOrder.Arithmetic.Seq mk ∧ memRead mk 1 = y ∧ memRead mk 4 = power 2 k ∧
    memRead mk 5 = k ∧ memRead mk 6 = 1 ∧ memRead mk 10 = x + 1 ∧ memRead mk 15 = 0 ∧
    ((k < bitLen x ∧ memRead mk 11 = 1) ∨ (bitLen x ≤ k ∧ memRead mk 11 = 0))
  have hInvDef : ∀ k mk : V, Inv k mk ↔ bitLenInvDef.Evalb ![k, mk, ⟪x, y⟫] := fun k mk => by
    bl_evalb_simp [bitLenInvDef, Inv]
    constructor
    · rintro ⟨hseq, h1, h4, h5, h6, h10, h15, h11⟩
      exact ⟨hseq, h1.symm, h4.symm, h5.symm, h6.symm, h10.symm, h15.symm,
        h11.imp (fun ⟨hlt, he⟩ => ⟨hlt, he.symm⟩) (fun ⟨hle, he⟩ => ⟨hle, he.symm⟩)⟩
    · rintro ⟨hseq, h1, h4, h5, h6, h10, h15, h11⟩
      exact ⟨hseq, h1.symm, h4.symm, h5.symm, h6.symm, h10.symm, h15.symm,
        h11.imp (fun ⟨hlt, he⟩ => ⟨hlt, he.symm⟩) (fun ⟨hle, he⟩ => ⟨hle, he.symm⟩)⟩
  have hInv0 : Inv 0 m1 := by
    refine ⟨hm1Seq, hm1_1, by rw [power_zero]; exact hm1_4, hm1_5, hm1_6, hm1_10, hm1_15, ?_⟩
    by_cases h0 : (0 : V) < bitLen x
    · exact Or.inl ⟨h0, by simp only [h0, ↓reduceIte] at hm1_11; exact hm1_11⟩
    · exact Or.inr ⟨not_lt.mp h0, by simp only [h0, ↓reduceIte] at hm1_11; exact hm1_11⟩
  have hBodyInst := installedAt_whileNZ_body hLoopInst
  obtain ⟨tL, m2, htL, _, hLRun0, hm2Seq, hm2_1, hm2_4, hm2_5, hm2_6, hm2_10, hm2_15, hm2_11⟩ :=
    whileNZ_iterate (ODef := ODef) (O := O) hLoopInst bitLenInvDef ⟪x, y⟫ Inv hInvDef (bitLen x) 6 m1 hInv0
      (fun i mk hi ⟨hmkSeq, hmk1, hmk4, hmk5, hmk6, hmk10, hmk15, hmk11⟩ => by
        have h11nz : memRead mk 11 ≠ 0 := by
          rcases hmk11 with ⟨_, h1⟩ | ⟨hle, _⟩
          · rw [h1]; exact Arithmetic.one_ne_zero
          · exact False.elim (not_lt_of_ge hle hi)
        have hBRun := RunsB.straight (ODef := ODef) (O := O) bitLenBody hBodyInst (by decide) mk
        obtain ⟨q1, hq1Eq, hq1Seq, hq1_4, hq1Pres⟩ :=
          bl_memWrite_nat_step hmkSeq 4 (power 2 i + power 2 i)
        have hq1_5 : memRead q1 (5 : Nat) = i := by rw [hq1Pres 5 (by decide), Nat.cast_ofNat, hmk5]
        have hq1_6 : memRead q1 (6 : Nat) = 1 := by rw [hq1Pres 6 (by decide), Nat.cast_ofNat, hmk6]
        obtain ⟨q2, hq2Eq, hq2Seq, hq2_5, hq2Pres⟩ := bl_memWrite_nat_step hq1Seq 5 (i + 1)
        have hq2_4 : memRead q2 (4 : Nat) = power 2 i + power 2 i := by rw [hq2Pres 4 (by decide), hq1_4]
        obtain ⟨q3, hq3Eq, hq3Seq, hq3_7, hq3Pres⟩ :=
          bl_memWrite_nat_step hq2Seq 7 ((power 2 i + power 2 i) + (power 2 i + power 2 i))
        have hq3_10 : memRead q3 (10 : Nat) = x + 1 := by
          rw [hq3Pres 10 (by decide), hq2Pres 10 (by decide), hq1Pres 10 (by decide), Nat.cast_ofNat, hmk10]
        obtain ⟨q4, hq4Eq, hq4Seq, hq4_8, hq4Pres⟩ :=
          bl_memWrite_nat_step hq3Seq 8 (memRead q3 (7 : Nat) - (x + 1))
        obtain ⟨q5, hq5Eq, hq5Seq, hq5_11, hq5Pres⟩ := bl_memWrite_nat_step hq4Seq 11 1
        have hq5_8 : memRead q5 (8 : Nat) = memRead q3 (7 : Nat) - (x + 1) := by rw [hq5Pres 8 (by decide), hq4_8]
        obtain ⟨mk', hmk'Eq, hmk'Seq, hmk'11, hmk'Pres⟩ :=
          bl_memWrite_nat_step hq5Seq 11 (1 - (memRead q3 (7 : Nat) - (x + 1)))
        have hBEq : execLine O bitLenBody mk = mk' := by
          have hmk4' : memRead mk (4 : Nat) = power 2 i := by rw [Nat.cast_ofNat]; exact hmk4
          rw [bitLenBody,
            execLine_cons, bl_execInstrLine_add, hmk4', hq1Eq,
            execLine_cons, bl_execInstrLine_add, hq1_5, hq1_6, hq2Eq,
            execLine_cons, bl_execInstrLine_add, hq2_4, hq3Eq,
            execLine_cons, bl_execInstrLine_sub, hq3_10, hq4Eq,
            execLine_cons, bl_execInstrLine_const, Nat.cast_one (R := V), hq5Eq,
            execLine_cons, bl_execInstrLine_sub, hq5_11, hq5_8, hmk'Eq, execLine_nil]
        rw [hBEq] at hBRun
        have hpow1 : power 2 i + power 2 i = power 2 (i + 1) := by rw [power_succ, mul_two]
        have hpow2 : memRead q3 (7 : Nat) = power 2 (i + 2) := hq3_7.trans (bl_pow2_add_two i)
        have hmk'15 : memRead mk' 15 = 0 := by
          rw [(Nat.cast_ofNat (n := 15)).symm] at hmk15 ⊢
          rw [hmk'Pres 15 (by decide), hq5Pres 15 (by decide), hq4Pres 15 (by decide),
            hq3Pres 15 (by decide), hq2Pres 15 (by decide), hq1Pres 15 (by decide), hmk15]
        have hi2_eq : i + 2 = (i + 1) + 1 := by rw [← one_add_one_eq_two, add_assoc]
        have hbr : (i + 1 < bitLen x ∧ memRead mk' 11 = 1) ∨
            (bitLen x ≤ i + 1 ∧ memRead mk' 11 = 0) := by
          rw [(Nat.cast_ofNat (n := 11)).symm, hmk'11, hpow2, bl_one_sub_sub_eq]
          by_cases hlt : i + 1 < bitLen x
          · have hle : power 2 (i + 2) ≤ x + 1 := by
              rw [hi2_eq]
              exact (power_exp_mono one_le_two (lt_iff_succ_le.mp hlt)).trans (bitLen_bounds x).1
            exact Or.inl ⟨hlt, by simp only [hle, ↓reduceIte]⟩
          · have heq : i + 1 = bitLen x := le_antisymm (lt_iff_succ_le.mp hi) (not_lt.mp hlt)
            have hlt2 : x + 1 < power 2 (i + 2) := by rw [hi2_eq, heq]; exact (bitLen_bounds x).2
            exact Or.inr ⟨le_of_eq heq.symm, by simp only [not_le_of_gt hlt2, ↓reduceIte]⟩
        refine ⟨by simpa only [Nat.cast_ofNat] using h11nz, (bitLenBody.length : V), mk',
          by simp only [bitLenBody, List.length_cons, List.length_nil, Nat.reduceAdd]; exact le_refl _,
          by simpa only [rZero, Nat.cast_ofNat] using hmk'15, hBRun, hmk'Seq,
          by rw [← Nat.cast_one (R := V)] at hmk1 ⊢; rw [hmk'Pres 1 (by decide), hq5Pres 1 (by decide),
            hq4Pres 1 (by decide), hq3Pres 1 (by decide), hq2Pres 1 (by decide), hq1Pres 1 (by decide), hmk1],
          bl_mr 4 (by rw [hmk'Pres 4 (by decide), hq5Pres 4 (by decide),
            hq4Pres 4 (by decide), hq3Pres 4 (by decide), hq2_4, hpow1]),
          bl_mr 5 (by rw [hmk'Pres 5 (by decide), hq5Pres 5 (by decide),
            hq4Pres 5 (by decide), hq3Pres 5 (by decide), hq2_5]),
          bl_mr 6 (by rw [hmk'Pres 6 (by decide), hq5Pres 6 (by decide),
            hq4Pres 6 (by decide), hq3Pres 6 (by decide), hq2Pres 6 (by decide), hq1_6]),
          bl_mr 10 (by rw [hmk'Pres 10 (by decide), hq5Pres 10 (by decide),
            hq4Pres 10 (by decide), hq3_10]),
          hmk'15, hbr⟩)
  have hm2_11z : memRead m2 11 = 0 := by
    rcases hm2_11 with ⟨hlt, _⟩ | ⟨_, hz⟩
    · exact False.elim (_root_.lt_irrefl (bitLen x) hlt)
    · exact hz
  have hLRun := hLRun0.trans (RunsB.whileNZ_stop (ODef := ODef) (O := O) (m := m2)
    hLoopInst (by simpa using hm2_11z))
  have hRun := RunsB.comp hPreRun hLRun
  have hEndPC : ((base + (seqB bitLenPre (whileNZ 11 bitLenBody)).length : Nat) : V) =
      ((base + bitLenPrefixProg.length : Nat) : V) := rfl
  rw [hEndPC] at hRun
  refine ⟨(bitLenPre.length : V) + (tL + 1), m2, ?_, hm2Seq, hRun, hm2_1, hm2_4, hm2_5, hm2_6, hm2_15⟩
  have hlenPre : (bitLenPre.length : V) = 9 := rfl
  rw [hlenPre]
  calc (9 : V) + (tL + 1) ≤ 9 + (bitLen x * (6 + 2) + 1) :=
        bl_add_le_l (bl_add_le_r htL)
    _ = 8 * bitLen x + 10 := by
        rw [show (6 : V) + 2 = 8 from by rw [show (6 : V) = ((6 : Nat) : V) from rfl,
          show (2 : V) = ((2 : Nat) : V) from rfl, ← Nat.cast_add]; rfl,
          mul_comm (bitLen x) 8, add_left_comm (9 : V) (8 * bitLen x) 1,
          show (9 : V) + 1 = 10 from by rw [show (9 : V) = ((9 : Nat) : V) from rfl, ← Nat.cast_add_one]; rfl]

private theorem bl_vPPPCheck_execLine {O : V → V → V} {m : V} (hm : FFL.FirstOrder.Arithmetic.Seq m)
    {n y P : V} (h0 : memRead m 0 = n) (h1 : memRead m 1 = y) (h4 : memRead m 4 = P)
    (h6 : memRead m 6 = 1) (h15 : memRead m 15 = 0) :
    ∃ m', execLine O vPPPCheck m = m' ∧ FFL.FirstOrder.Arithmetic.Seq m' ∧ memRead m' 15 = 0 ∧
      (memRead m' 9 = 0 ↔ π₁ y < π₂ y ∧ π₂ y ≤ P ∧ O n (π₁ y) = O n (π₂ y)) := by
  bl_fast_pa V
  let u := π₁ y; let v := π₂ y; let ou := O n u; let ov := O n v
  obtain ⟨q1, hq1Eq, hq1Seq, hq1_2, hq1Pres⟩ := bl_memWrite_nat_step hm 2 u
  obtain ⟨q2, hq2Eq, hq2Seq, hq2_3, hq2Pres⟩ := bl_memWrite_nat_step hq1Seq 3 v
  have hq2_2 : memRead q2 (2 : Nat) = u := by rw [hq2Pres 2 (by decide), hq1_2]
  have hq2_6 : memRead q2 (6 : Nat) = 1 := by rw [hq2Pres 6 (by decide), hq1Pres 6 (by decide), Nat.cast_ofNat, h6]
  have hq2_4 : memRead q2 (4 : Nat) = P := by rw [hq2Pres 4 (by decide), hq1Pres 4 (by decide), Nat.cast_ofNat, h4]
  have hq2_0 : memRead q2 (0 : Nat) = n := by rw [hq2Pres 0 (by decide), hq1Pres 0 (by decide), Nat.cast_zero, h0]
  have hq2_15 : memRead q2 (15 : Nat) = 0 := by rw [hq2Pres 15 (by decide), hq1Pres 15 (by decide), Nat.cast_ofNat, h15]
  obtain ⟨q3, hq3Eq, hq3Seq, hq3_7, hq3Pres⟩ := bl_memWrite_nat_step hq2Seq 7 (u + 1)
  have hq3_3 : memRead q3 (3 : Nat) = v := by rw [hq3Pres 3 (by decide), hq2_3]
  obtain ⟨q4, hq4Eq, hq4Seq, hq4_9, hq4Pres⟩ := bl_memWrite_nat_step hq3Seq 9 ((u + 1) - v)
  have hq4_3 : memRead q4 (3 : Nat) = v := by rw [hq4Pres 3 (by decide), hq3_3]
  have hq4_4 : memRead q4 (4 : Nat) = P := by rw [hq4Pres 4 (by decide), hq3Pres 4 (by decide), hq2_4]
  obtain ⟨q5, hq5Eq, hq5Seq, hq5_7, hq5Pres⟩ := bl_memWrite_nat_step hq4Seq 7 (v - P)
  have hq5_9 : memRead q5 (9 : Nat) = (u + 1) - v := by rw [hq5Pres 9 (by decide), hq4_9]
  obtain ⟨q6, hq6Eq, hq6Seq, hq6_9, hq6Pres⟩ := bl_memWrite_nat_step hq5Seq 9 (((u + 1) - v) + (v - P))
  have hq6_0 : memRead q6 (0 : Nat) = n := by
    rw [hq6Pres 0 (by decide), hq5Pres 0 (by decide), hq4Pres 0 (by decide), hq3Pres 0 (by decide), hq2_0]
  have hq6_2 : memRead q6 (2 : Nat) = u := by
    rw [hq6Pres 2 (by decide), hq5Pres 2 (by decide), hq4Pres 2 (by decide), hq3Pres 2 (by decide), hq2_2]
  have hq6_3 : memRead q6 (3 : Nat) = v := by rw [hq6Pres 3 (by decide), hq5Pres 3 (by decide), hq4_3]
  obtain ⟨q7, hq7Eq, hq7Seq, hq7_7, hq7Pres⟩ := bl_memWrite_nat_step hq6Seq 7 ou
  have hq7_0 : memRead q7 (0 : Nat) = n := by rw [hq7Pres 0 (by decide), hq6_0]
  have hq7_3 : memRead q7 (3 : Nat) = v := by rw [hq7Pres 3 (by decide), hq6_3]
  obtain ⟨q8, hq8Eq, hq8Seq, hq8_8, hq8Pres⟩ := bl_memWrite_nat_step hq7Seq 8 ov
  have hq8_7 : memRead q8 (7 : Nat) = ou := by rw [hq8Pres 7 (by decide), hq7_7]
  have hq8_9 : memRead q8 (9 : Nat) = ((u + 1) - v) + (v - P) := by
    rw [hq8Pres 9 (by decide), hq7Pres 9 (by decide), hq6_9]
  obtain ⟨q9, hq9Eq, hq9Seq, hq9_5, hq9Pres⟩ := bl_memWrite_nat_step hq8Seq 5 (ou - ov)
  have hq9_9 : memRead q9 (9 : Nat) = ((u + 1) - v) + (v - P) := by rw [hq9Pres 9 (by decide), hq8_9]
  obtain ⟨q10, hq10Eq, hq10Seq, hq10_9, hq10Pres⟩ :=
    bl_memWrite_nat_step hq9Seq 9 ((((u + 1) - v) + (v - P)) + (ou - ov))
  have hq10_8 : memRead q10 (8 : Nat) = ov := by rw [hq10Pres 8 (by decide), hq9Pres 8 (by decide), hq8_8]
  have hq10_7 : memRead q10 (7 : Nat) = ou := by rw [hq10Pres 7 (by decide), hq9Pres 7 (by decide), hq8_7]
  obtain ⟨q11, hq11Eq, hq11Seq, hq11_5, hq11Pres⟩ := bl_memWrite_nat_step hq10Seq 5 (ov - ou)
  have hq11_9 : memRead q11 (9 : Nat) = (((u + 1) - v) + (v - P)) + (ou - ov) := by
    rw [hq11Pres 9 (by decide), hq10_9]
  obtain ⟨q12, hq12Eq, hq12Seq, hq12_9, hq12Pres⟩ :=
    bl_memWrite_nat_step hq11Seq 9 (((((u + 1) - v) + (v - P)) + (ou - ov)) + (ov - ou))
  have hq12_15 : memRead q12 15 = 0 := by
    rw [← Nat.cast_ofNat (n := 15), hq12Pres 15 (by decide), hq11Pres 15 (by decide),
      hq10Pres 15 (by decide), hq9Pres 15 (by decide), hq8Pres 15 (by decide),
      hq7Pres 15 (by decide), hq6Pres 15 (by decide), hq5Pres 15 (by decide),
      hq4Pres 15 (by decide), hq3Pres 15 (by decide), hq2_15]
  refine ⟨q12, ?_, hq12Seq, hq12_15, ?_⟩
  · rw [vPPPCheck,
      execLine_cons, bl_execInstrLine_unpair, Nat.cast_one, h1, hq1Eq, hq2Eq,
      execLine_cons, bl_execInstrLine_add, hq2_2, hq2_6, hq3Eq,
      execLine_cons, bl_execInstrLine_sub, hq3_7, hq3_3, hq4Eq,
      execLine_cons, bl_execInstrLine_sub, hq4_3, hq4_4, hq5Eq,
      execLine_cons, bl_execInstrLine_add, hq5_9, hq5_7, hq6Eq,
      execLine_cons, bl_execInstrLine_oracle, hq6_0, hq6_2, hq7Eq,
      execLine_cons, bl_execInstrLine_oracle, hq7_0, hq7_3, hq8Eq,
      execLine_cons, bl_execInstrLine_sub, hq8_7, hq8_8, hq9Eq,
      execLine_cons, bl_execInstrLine_add, hq9_9, hq9_5, hq10Eq,
      execLine_cons, bl_execInstrLine_sub, hq10_8, hq10_7, hq11Eq,
      execLine_cons, bl_execInstrLine_add, hq11_9, hq11_5, hq12Eq, execLine_nil]
  · rw [← Nat.cast_ofNat (n := 9), hq12_9]
    simp only [add_eq_zero, bl_sub_eq_zero_iff, ← lt_iff_succ_le]
    exact ⟨fun ⟨⟨⟨huv, hvP⟩, hle1⟩, hle2⟩ => ⟨huv, hvP, le_antisymm hle1 hle2⟩,
      fun ⟨huv, hvP, heq⟩ => ⟨⟨⟨huv, hvP⟩, le_of_eq heq⟩, le_of_eq heq.symm⟩⟩

private theorem bl_eight_add_25_le_thirteen {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (n : V) : 8 * n + (10 + (1 + (11 + 3))) ≤ (13 : V) * power (n + 2) 1 := by
  bl_fast_pa V
  rw [power_one, mul_add]
  exact add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)

/-- Exact `Peano` execution theorem for `vCodeBitLenPPP`: always halts within
`13 * power (bitLen x + 2) 1` (`= 13 * (bitLen x + 2)`) steps, returning `2` iff
`y` encodes a valid collision `π₁ y < π₂ y ≤ 2^{bitLen x} ∧ O (bitLen x) (π₁ y) = O (bitLen x) (π₂ y)`
and `1` otherwise. -/
theorem vProgBitLenPPP_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V}
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (x y : V) :
    evalRAM2V ODef O (vCodeBitLenPPP : V) x y ((13 : V) * power (bitLen x + 2) 1) ≠ 0 ∧
    (evalRAM2V ODef O (vCodeBitLenPPP : V) x y ((13 : V) * power (bitLen x + 2) 1) = 2 ↔
      π₁ y < π₂ y ∧ π₂ y ≤ power 2 (bitLen x) ∧ O (bitLen x) (π₁ y) = O (bitLen x) (π₂ y)) := by
  bl_fast_pa V
  have hInst : InstalledAt (vCodeBitLenPPP : V) 0 vProgBitLenPPP := installedAt_self vProgBitLenPPP
  have hBitInst := installedAt_seqB_left hInst
  have hR1 := installedAt_seqB_right hInst
  have hMovInst := installedAt_seqB_left hR1
  have hR2 := installedAt_seqB_right hR1
  have hChkInst := installedAt_seqB_left hR2
  have hR3 := installedAt_seqB_right hR2
  have hIfInst := installedAt_seqB_left hR3
  have hHaltInst := installedAt_seqB_right hR3
  obtain ⟨tB, m2, htB, hm2Seq, hBitRun, hm2_1, hm2_4, hm2_5, hm2_6, hm2_15⟩ :=
    bl_bitLenPrefix_execV (ODef := ODef) (O := O) hBitInst x y
  have hMovRun := RunsB.straight (ODef := ODef) (O := O) [mkMov 0 5] hMovInst (by decide) m2
  obtain ⟨m2a, hm2aEq, hm2aSeq, hm2a_0_nat, hm2aPres⟩ := bl_memWrite_nat_step hm2Seq 0 (bitLen x)
  have hm2a_0 : memRead m2a 0 = bitLen x := by rw [← Nat.cast_zero, hm2a_0_nat]
  have hMovEq : execLine O [mkMov 0 5] m2 = m2a := by
    rw [execLine_cons, bl_execInstrLine_mov O 0 5 hm2_15, Nat.cast_zero (R := V), Nat.cast_ofNat, hm2_5,
      ← Nat.cast_zero (R := V), hm2aEq, execLine_nil]
  rw [hMovEq] at hMovRun
  have hm2a_1 : memRead m2a 1 = y := by rw [← Nat.cast_one (R := V), hm2aPres 1 (by decide), Nat.cast_one, hm2_1]
  have hm2a_4 : memRead m2a 4 = power 2 (bitLen x) := bl_mr 4 (by rw [hm2aPres 4 (by decide), Nat.cast_ofNat, hm2_4])
  have hm2a_6 : memRead m2a 6 = 1 := bl_mr 6 (by rw [hm2aPres 6 (by decide), Nat.cast_ofNat, hm2_6])
  have hm2a_15 : memRead m2a 15 = 0 := bl_mr 15 (by rw [hm2aPres 15 (by decide), Nat.cast_ofNat, hm2_15])
  have hChkRun := RunsB.straight (ODef := ODef) (O := O) vPPPCheck hChkInst (by decide) m2a
  obtain ⟨m3, hm3Eq, hm3Seq, hm3_15, hm3_9⟩ :=
    bl_vPPPCheck_execLine (O := O) hm2aSeq hm2a_0 hm2a_1 hm2a_4 hm2a_6 hm2a_15
  rw [hm3Eq] at hChkRun
  let valid : Prop := π₁ y < π₂ y ∧ π₂ y ≤ power 2 (bitLen x) ∧ O (bitLen x) (π₁ y) = O (bitLen x) (π₂ y)
  have hIfExec : ∃ tI m4, tI ≤ 3 ∧
      RunsB ODef O (vCodeBitLenPPP : V)
        ((0 + bitLenPrefixProg.length + ([mkMov 0 5] : Prog).length + vPPPCheck.length : Nat) : V)
        ((0 + bitLenPrefixProg.length + ([mkMov 0 5] : Prog).length + vPPPCheck.length +
          (ifZero 9 [mkConst 0 1] [mkConst 0 0]).length : Nat) : V) m3 m4 tI ∧
      (valid → memRead m4 0 = 1) ∧ (¬valid → memRead m4 0 = 0) := by
    by_cases hval : valid
    · have h9z : memRead m3 9 = 0 := hm3_9.mpr hval
      have hTInst := installedAt_ifZero_T hIfInst
      have hTRun := RunsB.straight (ODef := ODef) (O := O) [mkConst 0 1] hTInst (by decide) m3
      obtain ⟨m4, hm4Eq, _, hm4_0, _⟩ := bl_memWrite_step hm3Seq 0 1
      have hTEq : execLine O [mkConst 0 1] m3 = m4 := by
        rw [execLine_cons, bl_execInstrLine_const, Nat.cast_zero, Nat.cast_one, hm4Eq, execLine_nil]
      rw [hTEq] at hTRun
      have hTRun' : RunsB ODef O (vCodeBitLenPPP : V)
          ((0 + bitLenPrefixProg.length + ([mkMov 0 5] : Prog).length + vPPPCheck.length +
            ([mkConst 0 0] : Prog).length + 2 : Nat) : V)
          ((0 + bitLenPrefixProg.length + ([mkMov 0 5] : Prog).length + vPPPCheck.length +
            (ifZero 9 [mkConst 0 1] [mkConst 0 0]).length : Nat) : V) m3 m4 1 := by
        have hlen : (0 + bitLenPrefixProg.length + ([mkMov 0 5] : Prog).length + vPPPCheck.length +
            ([mkConst 0 0] : Prog).length + 2 + ([mkConst 0 1] : Prog).length) =
            (0 + bitLenPrefixProg.length + ([mkMov 0 5] : Prog).length + vPPPCheck.length +
            (ifZero 9 [mkConst 0 1] [mkConst 0 0]).length) := by
          simp only [ifZero_length, List.length_singleton]
        rw [hlen] at hTRun
        simpa only [List.length_singleton, Nat.cast_one] using hTRun
      exact ⟨1 + 1, m4, by rw [one_add_one_eq_two, (Nat.cast_ofNat (n := 2)).symm, (Nat.cast_ofNat (n := 3)).symm]; exact Nat.cast_le.mpr (by decide),
        RunsB.ifZero_true (m := m3) hIfInst h9z hTRun',
        fun _ => hm4_0, fun hn => absurd hval hn⟩
    · have h9nz : memRead m3 9 ≠ 0 := fun hz => hval (hm3_9.mp hz)
      have hFInst := installedAt_ifZero_F hIfInst
      have hFRun := RunsB.straight (ODef := ODef) (O := O) [mkConst 0 0] hFInst (by decide) m3
      obtain ⟨m4, hm4Eq, _, hm4_0_nat, hm4Pres⟩ := bl_memWrite_nat_step hm3Seq 0 0
      have hm4_0 : memRead m4 0 = 0 := by rw [Nat.cast_zero (R := V)] at hm4_0_nat; exact hm4_0_nat
      have hFEq : execLine O [mkConst 0 0] m3 = m4 := by
        rw [Nat.cast_zero (R := V)] at hm4Eq
        rw [execLine_cons, bl_execInstrLine_const, Nat.cast_zero (R := V), hm4Eq, execLine_nil]
      rw [hFEq] at hFRun
      have hm4_15 : memRead m4 (rZero : V) = 0 := by
        simp only [rZero]; rw [hm4Pres 15 (by decide), Nat.cast_ofNat, hm3_15]
      exact ⟨1 + 1 + 1, m4, by rw [one_add_one_eq_two]; exact le_refl _,
        RunsB.ifZero_false (m := m3) hIfInst h9nz hm4_15
          (by simpa only [List.length_singleton, Nat.cast_one] using hFRun),
        fun hv => absurd hv hval, fun _ => hm4_0⟩
  obtain ⟨tI, m4, htI, hIfRun, hm4T, hm4F⟩ := hIfExec
  have hTotRun := RunsB.comp hBitRun (RunsB.comp hMovRun (RunsB.comp hChkRun hIfRun))
  let endPC : Nat := 0 + bitLenPrefixProg.length + ([mkMov 0 5] : Prog).length + vPPPCheck.length +
    (ifZero 9 [mkConst 0 1] [mkConst 0 0]).length
  have hEndEq : ((0 + (bitLenPrefixProg.length + (([mkMov 0 5] : Prog).length +
      (vPPPCheck.length + (ifZero 9 [mkConst 0 1] [mkConst 0 0]).length))) : Nat) : V) = (endPC : V) := by
    simp only [endPC, Nat.add_assoc]
  have hRunAt : runRAMV ODef O (vCodeBitLenPPP : V) ⟪0, initMem x y⟫
      (tB + ((([mkMov 0 5] : Prog).length : V) + ((vPPPCheck.length : V) + tI))) = ⟪(endPC : V), m4⟫ := by
    simpa only [RunsB, Nat.cast_zero, seqB_length, hEndEq] using hTotRun.1
  have hHaltAt : haltedV (vCodeBitLenPPP : V) ⟪(endPC : V), m4⟫ := by
    have hpc0 := hHaltInst.2 0 (by simp)
    have heqH : nth (vCodeBitLenPPP : V) (endPC : V) = ⟪(8 : V), ⟪0, ⟪0, 0⟫⟫⟫ := by
      simpa only [Nat.add_zero, List.getElem_cons_zero, encodeInstr_natCast, mkHalt, shiftInstr,
        Nat.cast_ofNat, Nat.cast_zero, endPC, seqB_length, List.length_singleton] using hpc0
    right; simp [heqH]
  let tTot : V := tB + ((([mkMov 0 5] : Prog).length : V) + ((vPPPCheck.length : V) + tI))
  have htTot_le : tTot ≤ (13 : V) * power (bitLen x + 2) 1 := by
    have hlen1 : (([mkMov 0 5] : Prog).length : V) = 1 := Nat.cast_one
    have hlen2 : (vPPPCheck.length : V) = 11 := rfl
    dsimp only [tTot]; rw [hlen1, hlen2]
    exact (add_le_add htB (bl_add_le_l (bl_add_le_l htI))).trans
      (by simp only [add_assoc]; exact bl_eight_add_25_le_thirteen (bitLen x))
  have hevTot : evalRAM2V ODef O (vCodeBitLenPPP : V) x y tTot = memRead m4 0 + 1 := by
    classical
    unfold evalRAM2V
    rw [show tTot = tB + ((([mkMov 0 5] : Prog).length : V) + ((vPPPCheck.length : V) + tI)) from rfl, hRunAt]
    simp only [hHaltAt, ↓reduceIte, pi₂_pair]
  have hev13 : evalRAM2V ODef O (vCodeBitLenPPP : V) x y ((13 : V) * power (bitLen x + 2) 1) =
      memRead m4 0 + 1 :=
    evalRAM2V_mono ODef O htTot_le hevTot
  rw [hev13]
  refine ⟨ne_of_gt (add_pos_of_nonneg_of_pos (Arithmetic.zero_le _) Arithmetic.zero_lt_one), ?_⟩
  by_cases hval : valid
  · rw [hm4T hval, one_add_one_eq_two]; exact iff_of_true rfl hval
  · rw [hm4F hval, zero_add]
    exact ⟨fun h => absurd h (ne_of_lt (by rw [← one_add_one_eq_two]; exact lt_add_one 1)), fun h => absurd h hval⟩

end BitLenPPPPeano

private theorem bl_two_mul_add_two_le_thirteen {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (n : V) : 2 * n + 2 ≤ ((13 : Nat) : V) * power (n + 2) ((1 : Nat) : V) := by
  bl_fast_pa V
  rw [Nat.cast_one, power_one, Nat.cast_ofNat, mul_add]
  have h13 : (2 : V) * n ≤ 13 * n := Arithmetic.mul_le_mul_right (by norm_num)
  have h26 : (2 : V) ≤ 13 * 2 := by norm_num
  exact add_le_add h13 h26

/-- For any `Peano`-provably functional `𝚺ᴬ₁` oracle `ODef`, `vCodeBitLenPPP` halts within
`13 * (bitLen x + 2)` steps and only accepts witnesses of bit-length `bitLen y ≤ 13 * (bitLen x + 2)`. -/
theorem pa_vCodeBitLenPPP_clocked (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ O : M → M → M, 𝚺ᴬ₁-Function₂ O via ODef) :
    Peano ⊢ blTfnpVerifierClocked ODef vCodeBitLenPPP 13 1 := by
  apply complete.{0} Peano _; intro M _ _
  bl_fast_pa M
  obtain ⟨O, _⟩ := hO M
  rw [show (M↓[ℒₒᵣ] ⊧ blTfnpVerifierClocked ODef vCodeBitLenPPP 13 1) ↔
      (blTfnpVerifierClockedOf (evalRAM2Def ODef) vCodeBitLenPPP 13 1).Evalb (M := M) ![] by
        simp [models_iff, blTfnpVerifierClocked]]
  rw [blTfnpVerifierClockedOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O)]
  intro x y
  have hex := vProgBitLenPPP_execV (ODef := ODef) (O := O) x y
  refine ⟨by simpa using hex.1, fun h2 => ?_⟩
  obtain ⟨huv, hv, _⟩ := hex.2.mp (by simpa using h2)
  have hlen : bitLen y ≤ 2 * bitLen x + 2 := by
    have hp : ⟪π₁ y, π₂ y⟫ = y := pair_unpair y
    rw [← hp]
    exact bitLen_pair_le huv hv
  exact hlen.trans (bl_two_mul_add_two_le_thirteen (bitLen x))

/-- For any `Peano`-provably bounded oracle (`∀ n u, O n u < 2^n`), `vCodeBitLenPPP` is
`Peano`-provably bit-length total (`blTfnpSearchTotal`). -/
theorem pa_vCodeBitLenPPP_total (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
      ∃ O : M → M → M, (𝚺ᴬ₁-Function₂ O via ODef) ∧ ∀ n u : M, O n u < power 2 n) :
    Peano ⊢ blTfnpSearchTotal ODef vCodeBitLenPPP 13 1 := by
  apply complete.{0} Peano _; intro M _ _
  bl_fast_pa M
  obtain ⟨O, _, hBnd⟩ := hO M
  rw [show (M↓[ℒₒᵣ] ⊧ blTfnpSearchTotal ODef vCodeBitLenPPP 13 1) ↔
      (blTfnpSearchTotalOf (evalRAM2Def ODef) vCodeBitLenPPP 13 1).Evalb (M := M) ![] by
        simp [models_iff, blTfnpSearchTotal]]
  rw [blTfnpSearchTotalOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O)]
  intro x
  obtain ⟨u, v, huv, hv, heq⟩ :=
    pigeonhole_pa (ODef := ODef) (O := O) (n := bitLen x) (m := power 2 (bitLen x))
      fun u _ => hBnd (bitLen x) u
  have hlen : bitLen ⟪u, v⟫ ≤ ((13 : Nat) : M) * power (bitLen x + 2) ((1 : Nat) : M) :=
    (bitLen_pair_le huv hv).trans (bl_two_mul_add_two_le_thirteen (bitLen x))
  have hver : evalRAM2V ODef O (vCodeBitLenPPP : M) x ⟪u, v⟫ ((13 : M) * power (bitLen x + 2) 1) = 2 :=
    (vProgBitLenPPP_execV (ODef := ODef) (O := O) x ⟪u, v⟫).2.mpr
      ⟨by simpa using huv, by simpa using hv, by simpa using heq⟩
  exact ⟨⟪u, v⟫, hlen, by simpa using hver⟩

/-! ### Part 4B: Bit-Length Lazy Injective Switched Oracle (`switchedBLOracleDef` & `switchedBLOracleV`) -/

/-- `RunDef`/`InsDef`-abstracted `𝚺ᴬ₁` single-candidate lazy diagonalization step at bit-length `n`:
simulates `program w` on input `x_n = 2^n - 1` (which satisfies `bitLen x_n = n`) for
`T = coefficient w * (n + 2)^{exponent w}` steps while lazily recording oracle answers on `n`,
then inserts both `π₁ y` and `π₂ y` into the injective lookup table if the machine halted. -/
def blDefeatOneDefOf (RunDef : 𝚺ᴬ₁.Semisentence 5) (InsDef : 𝚺ᴬ₁.Semisentence 3) :
    𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “r w n L. ∃ e pck c k pw T pn xN m0 c0 st0 st cf L1,
    !pi₁Def e w ∧ !pi₂Def pck w ∧ !pi₁Def c pck ∧ !pi₂Def k pck ∧
    !powerDef.val pw k (n + 2) ∧ T = c * pw ∧
    !powerDef.val pn n 2 ∧ !subDef.val xN pn 1 ∧
    !initMemDef m0 xN 0 ∧ !pairDef c0 0 m0 ∧ !pairDef st0 c0 L ∧
    !RunDef.val st T e n st0 ∧ !pi₁Def cf st ∧ !pi₂Def L1 st ∧
    ((!haltedDef e cf ∧ ∃ m y y1 y2 L2, !pi₂Def m cf ∧ !memReadDef y m 0 ∧
        !pi₁Def y1 y ∧ !pi₂Def y2 y ∧ !InsDef.val L2 L1 y1 ∧ !InsDef.val r L2 y2) ∨
     (!notHaltedDef e cf ∧ r = L1))”

/-- Concrete `𝚺ᴬ₁` bit-length diagonalization step against candidate `w`. -/
def blDefeatOneDef : 𝚺ᴬ₁.Semisentence 4 := blDefeatOneDefOf lazyRunDef insertKeyDef

/-- Primitive-recursive blueprint accumulating diagonalization tables for `0 ≤ w < d`. -/
def blAdvTableBlueprint : PR.Blueprint 1 := advTableBlueprintOf blDefeatOneDef

/-- `𝚺ᴬ₁` graph definition for the accumulated bit-length adversarial lookup table `blAdvTableV`. -/
def blAdvTableDef : 𝚺ᴬ₁.Semisentence 3 := blAdvTableBlueprint.resultDef

/-- `𝚺ᴬ₁` definition of `triggerNBL d := dominationWitness (((d + 2)^2 + 4) * 2^d) d d`. -/
def triggerNBLDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “n d. ∃ pd, !powerDef.val pd d 2 ∧
    !powerDef.val n (2 * (((d + 2) * (d + 2) + 4) * pd + d + d + 2)) 2”

/-- Concrete `#[]`-axiom `𝚺ᴬ₁` definition of the bit-length consistency-switched `PPP^O` oracle:
returns `0` everywhere unless a least `Peano` contradiction proof `d` exists and `n = triggerNBL d`,
in which case it answers via the injective lookup table `blAdvTableV n d` defeating all
bit-length-clocked candidates `w < d`. -/
def switchedBLOracleDef : 𝚺ᴬ₁.Semisentence 3 :=
  switchedOracleDefOf leastProofSigmaComp leastProofPiComp triggerNBLDef blAdvTableDef lookup1Def

section SwitchedBLOracleISigma1
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Single-candidate bit-length lazy diagonalization step in any `𝗜𝚺₁` model `V`. -/
noncomputable def blDefeatOneV (w n L : V) : V := by
  classical
  let e := program w; let c := coefficient w; let k := exponent w
  let T := c * power (n + 2) k
  let xN := power 2 n - 1
  let st := lazyRunV e n ⟪⟪0, initMem xN 0⟫, L⟫ T
  let cf := π₁ st; let L1 := π₂ st
  exact if haltedV e cf then
    let y := memRead (π₂ cf) 0
    insertKeyV (insertKeyV L1 (π₁ y)) (π₂ y)
  else L1

private theorem blDefeatOneDefOf_eval (RunDef : 𝚺ᴬ₁.Semisentence 5) (InsDef : 𝚺ᴬ₁.Semisentence 3)
    (hRun : 𝚺ᴬ₁-Function₄[V] (fun t e n st0 => lazyRunV e n st0 t) via RunDef)
    (hIns : 𝚺ᴬ₁-Function₂[V] insertKeyV via InsDef) (r w n L : V) :
    (blDefeatOneDefOf RunDef InsDef).val.Evalb ![r, w, n, L] ↔ r = blDefeatOneV w n L := by
  classical
  let e := π₁ w; let c := π₁ (π₂ w); let k := π₂ (π₂ w)
  let T := c * power (n + 2) k
  let xN := power 2 n - 1
  let st := lazyRunV e n ⟪⟪0, initMem xN 0⟫, L⟫ T
  have h1 : (blDefeatOneDefOf RunDef InsDef).val.Evalb ![r, w, n, L] ↔
      (haltedV e (π₁ st) ∧
        r = insertKeyV (insertKeyV (π₂ st) (π₁ (memRead (π₂ (π₁ st)) 0))) (π₂ (memRead (π₂ (π₁ st)) 0))) ∨
      (¬haltedV e (π₁ st) ∧ r = π₂ st) := by
    bl_evalb_simp [blDefeatOneDefOf, hRun.iff, hIns.iff, haltedDef_eval, notHaltedDef_eval,
      e, c, k, T, xN, st]
  rw [h1]; unfold blDefeatOneV; dsimp only [program, coefficient, exponent]
  by_cases hh : haltedV e (π₁ st) <;> simp [hh, e, c, k, T, xN, st]

/-- Graph correspondence for `blDefeatOneDef`. -/
@[simp] theorem blDefeatOneDef_eval (r w n L : V) :
    blDefeatOneDef.val.Evalb ![r, w, n, L] ↔ r = blDefeatOneV w n L :=
  blDefeatOneDefOf_eval lazyRunDef insertKeyDef lazyRun_defined insertKey_defined r w n L

instance blDefeatOne_defined : 𝚺ᴬ₁-Function₃[V] blDefeatOneV via blDefeatOneDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_four v]; exact blDefeatOneDef_eval _ _ _ _

attribute [irreducible] blDefeatOneDef

private noncomputable def blAdvTableConstructionOf (DefDef : 𝚺ᴬ₁.Semisentence 4)
    (hD : 𝚺ᴬ₁-Function₃[V] blDefeatOneV via DefDef) :
    PR.Construction V (advTableBlueprintOf DefDef) where
  zero _ := 0
  succ v w L := blDefeatOneV w (v 0) L
  zero_defined := .mk fun _ => by simp [advTableBlueprintOf]
  succ_defined := .mk fun _ => by simp [advTableBlueprintOf, hD.iff]

/-- Primitive-recursive construction for `blAdvTableV`. -/
noncomputable def blAdvTableConstruction : PR.Construction V blAdvTableBlueprint :=
  blAdvTableConstructionOf blDefeatOneDef blDefeatOne_defined

/-- Accumulated bit-length adversarial table `blAdvTableV n d` defeating candidates `w < d` on `n`. -/
noncomputable def blAdvTableV (n d : V) : V := blAdvTableConstruction.result ![n] d

/-- Graph correspondence for `blAdvTableDef`. -/
@[simp] theorem blAdvTableDef_eval (L d n : V) :
    blAdvTableDef.val.Evalb ![L, d, n] ↔ L = blAdvTableV n d := by
  have hv1 : (fun _ : Fin 1 => n) = ![n] := funext fun j => j.cases rfl fun j => Fin.elim0 j
  simpa [blAdvTableDef, blAdvTableV, hv1] using blAdvTableConstruction.result_defined_iff ![L, d, n]

instance blAdvTable_defined : 𝚺ᴬ₁-Function₂[V] (fun d n => blAdvTableV n d) via blAdvTableDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact blAdvTableDef_eval _ _ _

attribute [irreducible] blAdvTableDef

/-- Base case of the accumulated adversarial table: empty sequence at step `0`. -/
@[simp] theorem blAdvTableV_zero (n : V) : blAdvTableV n 0 = 0 :=
  blAdvTableConstruction.result_zero ![n]

/-- Inductive step of the accumulated adversarial table: defeats candidate `d` on top of `blAdvTableV n d`. -/
@[simp] theorem blAdvTableV_succ (n d : V) :
    blAdvTableV n (d + 1) = blDefeatOneV d n (blAdvTableV n d) :=
  blAdvTableConstruction.result_succ ![n] d

/-- Trigger bit-length `triggerNBL d` chosen large enough to dominate `lh (blAdvTableV N d)`
for every candidate `w < d` clocked by `c * (N + 2)^k`. -/
noncomputable def triggerNBL (d : V) : V :=
  dominationWitness (((d + 2) * (d + 2) + 4) * power 2 d) d d

/-- Graph correspondence for `triggerNBLDef`. -/
@[simp] theorem triggerNBLDef_eval (n d : V) :
    triggerNBLDef.val.Evalb ![n, d] ↔ n = triggerNBL d := by
  bl_evalb_simp [triggerNBLDef, triggerNBL, dominationWitness, dominationExponent]

instance triggerNBL_defined : 𝚺ᴬ₁-Function₁[V] triggerNBL via triggerNBLDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_two v]; exact triggerNBLDef_eval _ _

attribute [irreducible] triggerNBLDef

private theorem bl_leastProof_unique_V {d₁ d₂ : V}
    (h1 : leastProof.val.Evalb ![d₁]) (h2 : leastProof.val.Evalb ![d₂]) : d₁ = d₂ := by
  rw [leastProof_eval] at h1 h2
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · exact False.elim (h2.2 d₁ hlt h1.1)
  · rfl
  · exact False.elim (h1.2 d₂ hgt h2.1)

private theorem switchedBLOracleDef_eval_iff (r n u : V) :
    switchedBLOracleDef.val.Evalb ![r, n, u] ↔
      (∃ d ≤ n, leastProof.val.Evalb ![d] ∧ n = triggerNBL d ∧
        r = lookup1V (blAdvTableV n d) u) ∨
      ((∀ d ≤ n, ¬leastProof.val.Evalb ![d] ∨ triggerNBL d ≠ n) ∧ r = 0) := by
  bl_evalb_simp [switchedBLOracleDef, switchedOracleDefOf, leastProofSigmaComp_eval,
    leastProofPiComp_eval, triggerNBL_defined.iff, blAdvTable_defined.iff, lookup1_defined.iff]

private theorem switchedBLOracle_exists_unique (n u : V) :
    ∃! r : V, switchedBLOracleDef.val.Evalb ![r, n, u] := by
  have hev := fun r => switchedBLOracleDef_eval_iff r n u
  by_cases hex : ∃ d ≤ n, leastProof.val.Evalb ![d] ∧ n = triggerNBL d
  · obtain ⟨d, hdn, hdL, hnd⟩ := hex
    refine ⟨lookup1V (blAdvTableV n d) u, (hev _).mpr (Or.inl ⟨d, hdn, hdL, hnd, rfl⟩), fun r' hr' => ?_⟩
    dsimp only at hr'; rw [hev] at hr'
    rcases hr' with ⟨d', _, hd'L, _, rfl⟩ | ⟨hno, _⟩
    · rw [bl_leastProof_unique_V hd'L hdL]
    · rcases hno d hdn with hnot | hne
      · exact False.elim (hnot hdL)
      · exact False.elim (hne hnd.symm)
  · push Not at hex
    refine ⟨0, (hev 0).mpr (Or.inr ⟨fun d hdn => by
        by_cases hdL : leastProof.val.Evalb ![d]
        · exact Or.inr (Ne.symm (hex d hdn hdL))
        · exact Or.inl hdL, rfl⟩), fun r' hr' => ?_⟩
    dsimp only at hr'; rw [hev] at hr'
    rcases hr' with ⟨d, hdn, hdL, hnd, _⟩ | ⟨_, rfl⟩
    · exact False.elim (hex d hdn hdL hnd)
    · rfl

/-- Bit-length consistency-switched `PPP^O` oracle function in any `𝗜𝚺₁` model `V`. -/
noncomputable def switchedBLOracleV (n u : V) : V :=
  Classical.choose (switchedBLOracle_exists_unique n u)

/-- Graph correspondence for `switchedBLOracleDef`. -/
@[simp] theorem switchedBLOracleDef_eval (r n u : V) :
    switchedBLOracleDef.val.Evalb ![r, n, u] ↔ r = switchedBLOracleV n u :=
  let h := Classical.choose_spec (switchedBLOracle_exists_unique n u)
  ⟨fun hr => h.2 r hr, fun heq => heq ▸ h.1⟩

instance switchedBLOracle_defined : 𝚺ᴬ₁-Function₂[V] switchedBLOracleV via switchedBLOracleDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact switchedBLOracleDef_eval _ _ _

/-- When no contradiction proof of `Peano` exists in `V`, `switchedBLOracleV` vanishes identically. -/
theorem switchedBLOracleV_eq_zero_of_no_proof (hNo : ∀ d : V, ¬leastProof.val.Evalb ![d])
    (n u : V) : switchedBLOracleV n u = 0 := by
  rw [eq_comm, ← switchedBLOracleDef_eval, switchedBLOracleDef_eval_iff]
  right; exact ⟨fun d _ => Or.inl (hNo d), rfl⟩

/-- When a least contradiction proof `d₀` of `Peano` exists in `V`, `switchedBLOracleV` acts as
the injective lookup table `blAdvTableV (triggerNBL d₀) d₀` on `n = triggerNBL d₀` and `0` elsewhere. -/
theorem switchedBLOracleV_at_trigger {d₀ : V} (hd₀ : leastProof.val.Evalb ![d₀])
    (n' u : V) :
    switchedBLOracleV n' u = by
      classical exact if n' = triggerNBL d₀ then lookup1V (blAdvTableV (triggerNBL d₀) d₀) u else 0 := by
  classical
  rw [eq_comm, ← switchedBLOracleDef_eval, switchedBLOracleDef_eval_iff]
  by_cases hn : n' = triggerNBL d₀
  · subst hn; simp only [↓reduceIte]
    have hdle : d₀ ≤ triggerNBL d₀ :=
      (explicit_domination (((d₀ + 2) * (d₀ + 2) + 4) * power 2 d₀) d₀ d₀).1
    left; exact ⟨d₀, hdle, hd₀, rfl, rfl⟩
  · simp only [hn, ↓reduceIte]
    right; refine ⟨fun d _ => ?_, trivial⟩
    by_cases hd : leastProof.val.Evalb ![d]
    · right; rw [bl_leastProof_unique_V hd hd₀]; exact Ne.symm hn
    · exact Or.inl hd

attribute [irreducible] switchedBLOracleDef

end SwitchedBLOracleISigma1

/-! ### Part 4C: `Peano` Domination, Injective Defeat & Nonstandard `patchBitLenCode` -/

/-- Baseline constant `⟪0, 1⟫` solver for the trivial `O = 0` phase of `switchedBLOracleV`. -/
def blConst01Prog : Prog := [mkConst 0 (Nat.pair 0 1), mkHalt]

/-- Gödel code of `blConst01Prog`. -/
def blConst01Code : Nat := Encodable.encode blConst01Prog

/-- Prepend a concrete `Prog` onto an HFS instruction sequence `tail : V`. -/
noncomputable def hfsAppendProg {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prog → V → V
  | [], tail => tail
  | ins :: rest, tail => ((Encodable.encode ins : Nat) : V) ∷ hfsAppendProg rest tail

/-- Unshifted 9-instruction patch tail branching on `r5 = N` (using `r5 = bitLen x` set by
`bitLenPrefixProg`), returning `yStar` when `bitLen x = N` and `⟪0, 1⟫` otherwise. -/
noncomputable def patchBitLenTail {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (base : Nat) (N yStar : V) : V :=
  ⟪0, ⟪2, ⟪N, 0⟫⟫⟫ ∷
  ⟪2, ⟪3, ⟪5, 2⟫⟫⟫ ∷
  ⟪2, ⟪4, ⟪2, 5⟫⟫⟫ ∷
  ⟪1, ⟪3, ⟪3, 4⟫⟫⟫ ∷
  ⟪5, ⟪3, ⟪((base + 7 : Nat) : V), 0⟫⟫⟫ ∷
  ⟪0, ⟪0, ⟪⟪0, 1⟫, 0⟫⟫⟫ ∷
  ⟪8, ⟪0, ⟪0, 0⟫⟫⟫ ∷
  ⟪0, ⟪0, ⟪yStar, 0⟫⟫⟫ ∷
  ⟪8, ⟪0, ⟪0, 0⟫⟫⟫ ∷ 0

/-- Nonstandard patched bit-length `OracleRAM` program code inside `V`: computes `bitLen x`
in `bitLenPrefixProg`, then outputs `yStar` if `bitLen x = N` and `⟪0, 1⟫` otherwise,
halting in `≤ 8 * (bitLen x + 2)` steps. -/
noncomputable def patchBitLenCode {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (N yStar : V) : V :=
  hfsAppendProg bitLenPrefixProg (patchBitLenTail bitLenPrefixProg.length N yStar)

section SwitchedBLOraclePeano
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

private def blNoDupSeqDef : ArithmeticSemisentence 1 :=
  “L. :Seq L ∧ ∃ l, !lhDef l L ∧ ∀ i < l, ∀ j < l, ∀ a, !znthDef a L i → !znthDef a L j → i = j”

private theorem blNoDupSeqDef_eval (L : V) : blNoDupSeqDef.Evalb ![L] ↔ NoDupSeq L := by
  bl_evalb_simp [blNoDupSeqDef, NoDupSeq]

private def blPrefixSeqDef : ArithmeticSemisentence 2 :=
  “L1 L2. :Seq L1 ∧ :Seq L2 ∧ ∃ l1 l2, !lhDef l1 L1 ∧ !lhDef l2 L2 ∧ l1 ≤ l2 ∧
    ∀ i < l1, ∃ a, !znthDef a L1 i ∧ !znthDef a L2 i”

private theorem blPrefixSeqDef_eval (L₁ L₂ : V) : blPrefixSeqDef.Evalb ![L₁, L₂] ↔ PrefixSeq L₁ L₂ := by
  bl_evalb_simp [blPrefixSeqDef, PrefixSeq]

private def blLazyRunAddDef : ArithmeticSemisentence 5 :=
  “t2 t1 e n st0. ∃ s1 s2, !lazyRunDef.val s1 t1 e n st0 ∧
    !lazyRunDef.val s2 (t1 + t2) e n st0 ∧ !lazyRunDef.val s2 t2 e n s1”

private theorem bl_lazyRunV_add (e n st0 t₁ t₂ : V) :
    lazyRunV e n st0 (t₁ + t₂) = lazyRunV e n (lazyRunV e n st0 t₁) t₂ := by
  refine pa_ind_param blLazyRunAddDef ![t₁, e, n, st0]
    (fun k => lazyRunV e n st0 (t₁ + k) = lazyRunV e n (lazyRunV e n st0 t₁) k)
    (fun k => by bl_evalb_simp [blLazyRunAddDef, lazyRun_defined.iff])
    (by simp) (fun k ih => by rw [← add_assoc, lazyRunV_succ, lazyRunV_succ, ih]) t₂

private def blLazyRunPropsDef : ArithmeticSemisentence 4 :=
  “t e n st0. ∃ L0 st L l0 l, !pi₂Def L0 st0 ∧ !lazyRunDef.val st t e n st0 ∧ !pi₂Def L st ∧
    !lhDef l0 L0 ∧ !lhDef l L ∧ (!blNoDupSeqDef L0 → !blNoDupSeqDef L ∧ !blPrefixSeqDef L0 L ∧ l ≤ l0 + t)”

private theorem bl_lazyRunV_props (e n st0 t : V) (hND : NoDupSeq (π₂ st0)) :
    NoDupSeq (π₂ (lazyRunV e n st0 t)) ∧ PrefixSeq (π₂ st0) (π₂ (lazyRunV e n st0 t)) ∧
    lh (π₂ (lazyRunV e n st0 t)) ≤ lh (π₂ st0) + t := by
  refine (pa_ind_param blLazyRunPropsDef ![e, n, st0]
    (fun k => NoDupSeq (π₂ st0) → NoDupSeq (π₂ (lazyRunV e n st0 k)) ∧
      PrefixSeq (π₂ st0) (π₂ (lazyRunV e n st0 k)) ∧ lh (π₂ (lazyRunV e n st0 k)) ≤ lh (π₂ st0) + k)
    (fun k => by bl_evalb_simp [blLazyRunPropsDef, lazyRun_defined.iff,
      blNoDupSeqDef_eval, blPrefixSeqDef_eval])
    (fun h => by rw [lazyRunV_zero]; exact ⟨h, prefixSeq_refl h.1, by simp⟩)
    (fun k ih h => by
      obtain ⟨hNDk, hPrek, hLhk⟩ := ih h
      have hst := lazyStepV_props e n (π₁ (lazyRunV e n st0 k)) (π₂ (lazyRunV e n st0 k)) hNDk
      simp only [pair_unpair] at hst
      rw [lazyRunV_succ]
      exact ⟨hst.1, prefixSeq_trans hPrek hst.2.1,
        hst.2.2.trans (by rw [← add_assoc]; exact bl_add_le_r hLhk)⟩) t) hND

private def blLazyAgreeDefOf (R : 𝚺ᴬ₁.Semisentence 4) : ArithmeticSemisentence 6 :=
  “k t e n c0 L0. k ≤ t → ∃ st0 st cf r, !pairDef st0 c0 L0 ∧ !lazyRunDef.val st k e n st0 ∧
    !pi₁Def cf st ∧ !R.val r k e c0 ∧ cf = r”

private theorem bl_lazyRunV_agrees_with_oracle {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V}
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] {e n c0 L0 t LFinal : V}
    (hOeq : ∀ n' u : V, O n' u = by classical exact if n' = n then lookup1V LFinal u else 0)
    (hND : NoDupSeq L0) (hPre : PrefixSeq (π₂ (lazyRunV e n ⟪c0, L0⟫ t)) LFinal) :
    π₁ (lazyRunV e n ⟪c0, L0⟫ t) = runRAMV ODef O e c0 t := by
  have hall : ∀ k : V, k ≤ t → π₁ (lazyRunV e n ⟪c0, L0⟫ k) = runRAMV ODef O e c0 k := fun k => by
    refine pa_ind_param (blLazyAgreeDefOf (runRAMDef ODef)) ![t, e, n, c0, L0]
      (fun k => k ≤ t → π₁ (lazyRunV e n ⟪c0, L0⟫ k) = runRAMV ODef O e c0 k)
      (fun k => by bl_evalb_simp [blLazyAgreeDefOf, lazyRun_defined.iff, runRAMDef_eval_vec ODef O])
      (fun _ => by rw [lazyRunV_zero, runRAMV_zero]; simp) (fun k ih hk1 => by
        have hk : k ≤ t := le_trans le_self_add hk1
        have hEqK := ih hk
        obtain ⟨hNDk, _, _⟩ := bl_lazyRunV_props e n ⟪c0, L0⟫ k (by simpa using hND)
        obtain ⟨d, hd⟩ := le_iff_exists_add.mp hk1
        have hPreK1 : PrefixSeq (π₂ (lazyRunV e n ⟪c0, L0⟫ (k + 1))) LFinal := by
          have hNDk1 : NoDupSeq (π₂ (lazyRunV e n ⟪c0, L0⟫ (k + 1))) :=
            (bl_lazyRunV_props e n ⟪c0, L0⟫ (k + 1) (by simpa using hND)).1
          have hRem := (bl_lazyRunV_props e n (lazyRunV e n ⟪c0, L0⟫ (k + 1)) d hNDk1).2.1
          rw [← bl_lazyRunV_add, ← hd] at hRem
          exact prefixSeq_trans hRem hPre
        have hStep := lazyStepV_agrees_with_oracle
          (cf := π₁ (lazyRunV e n ⟪c0, L0⟫ k)) (L := π₂ (lazyRunV e n ⟪c0, L0⟫ k))
          hOeq hNDk (by rw [pair_unpair, ← lazyRunV_succ]; exact hPreK1)
        rw [pair_unpair, ← lazyRunV_succ] at hStep
        rw [hStep, runRAMV_succ, hEqK]) k
  exact hall t (le_refl t)

private theorem blDefeatOneV_props {w n L : V} (hND : NoDupSeq L) :
    NoDupSeq (blDefeatOneV w n L) ∧ PrefixSeq L (blDefeatOneV w n L) ∧
    lh (blDefeatOneV w n L) ≤ lh L + coefficient w * power (n + 2) (exponent w) + 2 := by
  classical
  let e := program w; let c := coefficient w; let k := exponent w
  let T := c * power (n + 2) k
  let xN := power 2 n - 1
  let st := lazyRunV e n ⟪⟪0, initMem xN 0⟫, L⟫ T
  obtain ⟨hND1, hPre1, hLh1⟩ := bl_lazyRunV_props e n ⟪⟪0, initMem xN 0⟫, L⟫ T (by simpa using hND)
  simp only [pi₂_pair] at hPre1 hLh1
  unfold blDefeatOneV; dsimp only
  by_cases hh : haltedV e (π₁ st)
  · simp only [hh, ↓reduceIte, e, c, k, T, xN, st]
    let y := memRead (π₂ (π₁ st)) 0
    obtain ⟨hND2, hPre2, hLh2, _⟩ := insertKeyV_props hND1 (π₁ y)
    obtain ⟨hND3, hPre3, hLh3, _⟩ := insertKeyV_props hND2 (π₂ y)
    refine ⟨hND3, prefixSeq_trans hPre1 (prefixSeq_trans hPre2 hPre3), ?_⟩
    calc lh (insertKeyV (insertKeyV (π₂ st) (π₁ y)) (π₂ y))
        ≤ lh (insertKeyV (π₂ st) (π₁ y)) + 1 := hLh3
      _ ≤ (lh (π₂ st) + 1) + 1 := bl_add_le_r hLh2
      _ ≤ ((lh L + T) + 1) + 1 := bl_add_le_r (bl_add_le_r hLh1)
      _ = lh L + T + 2 := by rw [add_assoc (lh L + T), one_add_one_eq_two]
  · simp only [hh, ↓reduceIte, e, c, k, T, xN, st]
    exact ⟨hND1, hPre1, hLh1.trans le_self_add⟩

private def blAdvPropsDef : ArithmeticSemisentence 2 :=
  “d n. ∃ L l p, !blAdvTableDef.val L d n ∧ !lhDef l L ∧ !powerDef.val p d (n + 2) ∧
    !blNoDupSeqDef L ∧ l ≤ d * (d * p + 2) ∧ ∀ w ≤ d, ∃ Lw, !blAdvTableDef.val Lw w n ∧ !blPrefixSeqDef Lw L”

private theorem blAdvTableV_props (n d : V) :
    NoDupSeq (blAdvTableV n d) ∧ lh (blAdvTableV n d) ≤ d * (d * power (n + 2) d + 2) ∧
    ∀ w ≤ d, PrefixSeq (blAdvTableV n w) (blAdvTableV n d) := by
  refine pa_ind_param blAdvPropsDef ![n]
    (fun k => NoDupSeq (blAdvTableV n k) ∧ lh (blAdvTableV n k) ≤ k * (k * power (n + 2) k + 2) ∧
      ∀ w ≤ k, PrefixSeq (blAdvTableV n w) (blAdvTableV n k))
    (fun k => by bl_evalb_simp [blAdvPropsDef, blAdvTable_defined.iff, blNoDupSeqDef_eval, blPrefixSeqDef_eval])
    ⟨by simpa using noDupSeq_zero, by simp, fun w hw => by
      have hw0 : w = 0 := le_antisymm hw (Arithmetic.zero_le w)
      subst hw0; exact prefixSeq_refl (by simpa using sequence_zero)⟩
    (fun k ih => by
      obtain ⟨hNDk, hLhk, hPrek⟩ := ih
      obtain ⟨hND1, hPre1, hLh1⟩ := blDefeatOneV_props (w := k) (n := n) hNDk
      rw [blAdvTableV_succ]
      have hck : coefficient k ≤ k := le_trans (pi₁_le_self _) (pi₂_le_self _)
      have hkk : exponent k ≤ k := le_trans (pi₂_le_self _) (pi₂_le_self _)
      have hpow_le : power (n + 2) (exponent k) ≤ power (n + 2) k :=
        power_exp_mono (le_trans (by norm_num) (le_add_self : (2 : V) ≤ n + 2)) hkk
      have hpow_mono : power (n + 2) k ≤ power (n + 2) (k + 1) :=
        power_exp_mono (le_trans (by norm_num) (le_add_self : (2 : V) ≤ n + 2)) le_self_add
      have hTle : coefficient k * power (n + 2) (exponent k) ≤ k * power (n + 2) k :=
        bl_mul_le_mul_v hck hpow_le
      refine ⟨hND1, ?_, fun w hw => ?_⟩
      · calc lh (blDefeatOneV k n (blAdvTableV n k))
            ≤ lh (blAdvTableV n k) + coefficient k * power (n + 2) (exponent k) + 2 := hLh1
          _ ≤ k * (k * power (n + 2) k + 2) + k * power (n + 2) k + 2 :=
              bl_add_le_r (add_le_add hLhk hTle)
          _ = (k + 1) * (k * power (n + 2) k + 2) := by rw [add_mul, one_mul, add_assoc]
          _ ≤ (k + 1) * ((k + 1) * power (n + 2) (k + 1) + 2) :=
              Arithmetic.mul_le_mul_left (add_le_add
                (bl_mul_le_mul_v le_self_add hpow_mono) (le_refl 2))
      · rcases lt_or_eq_of_le hw with hlt | rfl
        · exact prefixSeq_trans (hPrek w (Arithmetic.lt_succ_iff_le.mp hlt)) hPre1
        · rw [blAdvTableV_succ]; exact prefixSeq_refl hND1.1) d

/-- The bit-length switched oracle strictly maps into `{0, ..., 2^n - 1}` in every `Peano` model. -/
theorem switchedBLOracleV_lt_pow2 (n u : V) : switchedBLOracleV n u < power 2 n := by
  bl_fast_pa V
  have hdef : switchedBLOracleDef.val.Evalb ![switchedBLOracleV n u, n, u] :=
    (switchedBLOracleDef_eval _ n u).mpr rfl
  rw [switchedBLOracleDef_eval_iff] at hdef
  rcases hdef with ⟨d, _, _, rfl, heq⟩ | ⟨_, h0⟩
  · rw [heq]
    let N := triggerNBL d
    have hlh := (blAdvTableV_props N d).2.1
    have hdom := (explicit_domination (((d + 2) * (d + 2) + 4) * power 2 d) d d).2
    have h1pow : (1 : V) ≤ power (N + 2) d :=
      one_le_power (le_trans (by norm_num) (le_add_self : (2 : V) ≤ N + 2)) d
    have hmul : d * (d * power (N + 2) d + 2) ≤ ((d + 2) * (d + 2) + 4) * power (N + 2) d := by
      calc d * (d * power (N + 2) d + 2)
          = d * d * power (N + 2) d + (2 * d) * 1 := by rw [mul_add, mul_assoc, mul_comm d 2, mul_one]
        _ ≤ d * d * power (N + 2) d + (2 * d) * power (N + 2) d :=
            bl_add_le_l (Arithmetic.mul_le_mul_left h1pow)
        _ ≤ ((d + 2) * (d + 2) + 4) * power (N + 2) d := by
            rw [← add_mul]; refine Arithmetic.mul_le_mul_right ?_
            rw [mul_add, add_mul, add_mul, mul_comm d 2]
            calc d * d + 2 * d ≤ d * d + 2 * d + (2 * d + (2 * 2 + 4)) := le_self_add
              _ = d * d + 2 * d + (2 * d + 2 * 2) + 4 := by simp only [add_assoc]
    have hN2 : N + 2 ≤ 2 * (N + 1) := by
      rw [two_mul]
      calc N + 2 = N + (1 + 1) := by rw [show (2 : V) = 1 + 1 by norm_num]
        _ = (N + 1) + 1 := (add_assoc N 1 1).symm
        _ ≤ (N + 1) + (N + 1) := bl_add_le_l le_add_self
    have hpow2 : ((d + 2) * (d + 2) + 4) * power (N + 2) d ≤
        (((d + 2) * (d + 2) + 4) * power 2 d) * power (N + 1) d := by
      calc ((d + 2) * (d + 2) + 4) * power (N + 2) d
          ≤ ((d + 2) * (d + 2) + 4) * power (2 * (N + 1)) d :=
            Arithmetic.mul_le_mul_left (power_base_mono hN2 d)
        _ = (((d + 2) * (d + 2) + 4) * power 2 d) * power (N + 1) d := by
            rw [mul_power, mul_assoc]
    exact lt_of_le_of_lt ((lookup1V_le_lh _ _).trans (hlh.trans (hmul.trans hpow2))) hdom
  · rw [h0]; exact power_pos (by norm_num) n

/-- Every bit-length-clocked candidate `w < d₀` fails against `vCodeBitLenPPP` on the trigger
input `xN = 2^{triggerNBL d₀} - 1` (which satisfies `bitLen xN = triggerNBL d₀`). -/
theorem switchedBLOracleV_defeats_lt {d₀ w : V} (hd₀ : leastProof.val.Evalb ![d₀]) (hw : w < d₀) :
    let N := triggerNBL d₀
    let xN := power 2 N - 1
    ¬∃ y : V,
      evalRAM2V switchedBLOracleDef switchedBLOracleV (program w) xN 0
        (coefficient w * power (bitLen xN + 2) (exponent w)) = y + 1 ∧
      evalRAM2V switchedBLOracleDef switchedBLOracleV (vCodeBitLenPPP : V) xN y
        ((13 : V) * power (bitLen xN + 2) 1) = 2 := by
  classical
  intro N xN ⟨y, heval, hver⟩; bl_fast_pa V
  have hbitN : bitLen xN = N := bitLen_pow2_sub_one N
  rw [hbitN] at heval hver
  obtain ⟨huv, _, hOeq⟩ :=
    (vProgBitLenPPP_execV (ODef := switchedBLOracleDef) (O := switchedBLOracleV) xN y).2.mp
      (by simpa [hbitN] using hver)
  rw [hbitN] at hOeq
  let LFinal := blAdvTableV N d₀
  have hOspec : ∀ n' u : V, switchedBLOracleV n' u = if n' = N then lookup1V LFinal u else 0 :=
    switchedBLOracleV_at_trigger hd₀
  have hNDw : NoDupSeq (blAdvTableV N w) := (blAdvTableV_props N w).1
  have hPreW1 : PrefixSeq (blAdvTableV N (w + 1)) LFinal :=
    (blAdvTableV_props N d₀).2.2 (w + 1) (lt_iff_succ_le.mp hw)
  rw [blAdvTableV_succ] at hPreW1
  let e := program w; let T := coefficient w * power (N + 2) (exponent w)
  let st := lazyRunV e N ⟪⟪0, initMem xN 0⟫, blAdvTableV N w⟫ T
  obtain ⟨hND1, _, _⟩ := bl_lazyRunV_props e N ⟪⟪0, initMem xN 0⟫, blAdvTableV N w⟫ T (by simpa using hNDw)
  have hPreL1 : PrefixSeq (π₂ st) (blDefeatOneV w N (blAdvTableV N w)) := by
    unfold blDefeatOneV; dsimp only
    by_cases hh : haltedV e (π₁ st)
    · simp only [hh, ↓reduceIte, e, T, xN, st]
      let y' := memRead (π₂ (π₁ st)) 0
      obtain ⟨hND2, hPre2, _, _⟩ := insertKeyV_props hND1 (π₁ y')
      exact prefixSeq_trans hPre2 (insertKeyV_props hND2 (π₂ y')).2.1
    · simp only [hh, ↓reduceIte, e, T, xN, st]; exact prefixSeq_refl hND1.1
  have hCfEq : π₁ st = runRAMV switchedBLOracleDef switchedBLOracleV e ⟪0, initMem xN 0⟫ T :=
    bl_lazyRunV_agrees_with_oracle hOspec hNDw (prefixSeq_trans hPreL1 hPreW1)
  unfold evalRAM2V at heval
  by_cases hh : haltedV e (runRAMV switchedBLOracleDef switchedBLOracleV e ⟪0, initMem xN 0⟫ T)
  · simp only [hh, ↓reduceIte, e, T] at heval
    have hyEq : memRead (π₂ (π₁ st)) 0 = y := by rw [hCfEq]; exact (add_left_inj 1).mp heval
    have hhSt : haltedV e (π₁ st) := hCfEq ▸ hh
    have hDefEq : blDefeatOneV w N (blAdvTableV N w) =
        insertKeyV (insertKeyV (π₂ st) (π₁ y)) (π₂ y) := by
      unfold blDefeatOneV; dsimp only; simp only [hhSt, ↓reduceIte, e, T, st, xN, hyEq]
    rw [hDefEq] at hPreW1
    obtain ⟨hND2, _, _, hNZ1⟩ := insertKeyV_props hND1 (π₁ y)
    obtain ⟨_, hPre3, _, _⟩ := insertKeyV_props hND2 (π₂ y)
    have hPre1F : PrefixSeq (insertKeyV (π₂ st) (π₁ y)) LFinal := prefixSeq_trans hPre3 hPreW1
    have hLF1NZ : lookup1V LFinal (π₁ y) ≠ 0 := by rw [lookup1V_mono_prefix hPre1F hNZ1]; exact hNZ1
    have hLFeq : lookup1V LFinal (π₁ y) = lookup1V LFinal (π₂ y) := by
      simpa [hOspec] using hOeq
    exact ne_of_lt huv (lookup1V_inj_of_noDup hLF1NZ hLFeq)
  · simp [hh, e, T] at heval

/-- Baseline `blConst01Code` always outputs `⟪0, 1⟫` within `2 * power (bitLen x + 2) 0` (`= 2`) steps. -/
theorem blConst01_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V}
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (x : V) :
    evalRAM2V ODef O (blConst01Code : V) x 0 ((2 : V) * power (bitLen x + 2) 0) = ⟪0, 1⟫ + 1 := by
  bl_fast_pa V; classical
  have hlen : len (blConst01Code : V) = 2 := by
    rw [blConst01Code, len_encodeProg_natCast]; rfl
  have hnth0 : nth (blConst01Code : V) 0 = ⟪(0 : V), ⟪0, ⟪⟪0, 1⟫, 0⟫⟫⟫ := by
    have h0 := nth_encodeProg_natCast (V := V) blConst01Prog 0 (by decide)
    simpa only [blConst01Code, blConst01Prog, encodeInstr_natCast, mkConst, pair_natCast,
      List.getElem_cons_zero, Nat.cast_zero, Nat.cast_one] using h0
  have hnth1 : nth (blConst01Code : V) 1 = ⟪(8 : V), ⟪0, ⟪0, 0⟫⟫⟫ := by
    have h1 := nth_encodeProg_natCast (V := V) blConst01Prog 1 (by decide)
    simpa only [blConst01Code, blConst01Prog, encodeInstr_natCast, mkHalt,
      List.getElem_cons_succ, List.getElem_cons_zero, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using h1
  have hstep1 : runRAMV ODef O (blConst01Code : V) ⟪0, initMem x 0⟫ 1 =
      ⟪1, memWrite (initMem x 0) 0 ⟪0, 1⟫⟫ := by
    rw [← zero_add (1 : V), runRAMV_succ, runRAMV_zero]
    unfold stepRAMV
    have hnot : ¬((2 : V) ≤ 0) := not_le.mpr (by rw [← one_add_one_eq_two]; exact add_pos Arithmetic.zero_lt_one Arithmetic.zero_lt_one)
    simp only [pi₁_pair, pi₂_pair, hlen, hnot, ↓reduceIte, hnth0, bl_execOpV_0, zero_add]
  have hHalt1 : haltedV (blConst01Code : V) ⟪1, memWrite (initMem x 0) 0 ⟪0, 1⟫⟫ := by
    right; simp [hnth1]
  have hstep2 : runRAMV ODef O (blConst01Code : V) ⟪0, initMem x 0⟫ 2 =
      ⟪1, memWrite (initMem x 0) 0 ⟪0, 1⟫⟫ := by
    rw [← one_add_one_eq_two, runRAMV_succ, hstep1, stepRAMV_of_halted O hHalt1]
  rw [power_zero, mul_one]; unfold evalRAM2V
  rw [hstep2]; simp only [hHalt1, ↓reduceIte, pi₂_pair, bl_memRead_write_eq (seq_initMem x 0)]

private theorem len_hfsAppendProg (p : Prog) (tail : V) :
    len (hfsAppendProg p tail) = (p.length : V) + len tail := by
  induction p with
  | nil => simp [hfsAppendProg]
  | cons a rest ih =>
      simp only [hfsAppendProg, len_adjoin, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
      ac_rfl

private theorem nth_hfsAppendProg_lt (p : Prog) (tail : V) (i : Nat) (hi : i < p.length) :
    nth (hfsAppendProg p tail) (i : V) = ((Encodable.encode p[i] : Nat) : V) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
      cases i with
      | zero => simp [hfsAppendProg, nth_adjoin_zero]
      | succ j =>
          simp only [hfsAppendProg, Nat.cast_add, Nat.cast_one, List.getElem_cons_succ]
          rw [nth_adjoin_succ]
          exact ih j (by simp only [List.length_cons] at hi; omega)

private theorem nth_hfsAppendProg_add (p : Prog) (tail j : V) :
    nth (hfsAppendProg p tail) ((p.length : V) + j) = nth tail j := by
  bl_fast_pa V
  induction p with
  | nil => simp [hfsAppendProg]
  | cons a rest ih =>
      simp only [hfsAppendProg, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [show (rest.length : V) + 1 + j = ((rest.length : V) + j) + 1 by ac_rfl, nth_adjoin_succ, ih]

private theorem installedAt_hfsAppendProg (p : Prog) (tail : V) :
    InstalledAt (hfsAppendProg p tail) 0 p := by
  refine ⟨by rw [Nat.zero_add, len_hfsAppendProg]; exact le_self_add, fun i hi => ?_⟩
  rw [Nat.zero_add, shiftInstr_zero]
  exact nth_hfsAppendProg_lt p tail i hi

private theorem patchBitLenTail_len (base : Nat) (N yStar : V) :
    len (patchBitLenTail base N yStar) = 9 := by
  unfold patchBitLenTail
  simp only [len_adjoin]
  simp only [show len (0 : V) = 0 by simp]
  norm_num

private theorem patchBitLenTail_nth (base : Nat) (N yStar : V) :
    nth (patchBitLenTail base N yStar) 0 = ⟪0, ⟪2, ⟪N, 0⟫⟫⟫ ∧
    nth (patchBitLenTail base N yStar) 1 = ⟪2, ⟪3, ⟪5, 2⟫⟫⟫ ∧
    nth (patchBitLenTail base N yStar) 2 = ⟪2, ⟪4, ⟪2, 5⟫⟫⟫ ∧
    nth (patchBitLenTail base N yStar) 3 = ⟪1, ⟪3, ⟪3, 4⟫⟫⟫ ∧
    nth (patchBitLenTail base N yStar) 4 = ⟪5, ⟪3, ⟪((base + 7 : Nat) : V), 0⟫⟫⟫ ∧
    nth (patchBitLenTail base N yStar) 5 = ⟪0, ⟪0, ⟪⟪0, 1⟫, 0⟫⟫⟫ ∧
    nth (patchBitLenTail base N yStar) 6 = ⟪8, ⟪0, ⟪0, 0⟫⟫⟫ ∧
    nth (patchBitLenTail base N yStar) 7 = ⟪0, ⟪0, ⟪yStar, 0⟫⟫⟫ ∧
    nth (patchBitLenTail base N yStar) 8 = ⟪8, ⟪0, ⟪0, 0⟫⟫⟫ := by
  have s1 {a t : V} : nth (adjoin a t) 1 = nth t 0 := by rw [← zero_add (1 : V), nth_adjoin_succ]
  have s2 {a t : V} : nth (adjoin a t) 2 = nth t 1 := by rw [← one_add_one_eq_two, nth_adjoin_succ]
  have s3 {a t : V} : nth (adjoin a t) 3 = nth t 2 := by rw [show (3 : V) = 2 + 1 by norm_num, nth_adjoin_succ]
  have s4 {a t : V} : nth (adjoin a t) 4 = nth t 3 := by rw [show (4 : V) = 3 + 1 by norm_num, nth_adjoin_succ]
  have s5 {a t : V} : nth (adjoin a t) 5 = nth t 4 := by rw [show (5 : V) = 4 + 1 by norm_num, nth_adjoin_succ]
  have s6 {a t : V} : nth (adjoin a t) 6 = nth t 5 := by rw [show (6 : V) = 5 + 1 by norm_num, nth_adjoin_succ]
  have s7 {a t : V} : nth (adjoin a t) 7 = nth t 6 := by rw [show (7 : V) = 6 + 1 by norm_num, nth_adjoin_succ]
  have s8 {a t : V} : nth (adjoin a t) 8 = nth t 7 := by rw [show (8 : V) = 7 + 1 by norm_num, nth_adjoin_succ]
  simp only [patchBitLenTail, s8, s7, s6, s5, s4, s3, s2, s1, nth_adjoin_zero, and_self]

/-- Nonstandard patched program `patchBitLenCode N yStar` halts on every `x : V` within
`8 * power (bitLen x + 2) 1` (`= 8 * (bitLen x + 2)`) steps, outputting `yStar` if
`bitLen x = N` and `⟪0, 1⟫` otherwise. -/
theorem patchBitLenCode_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V}
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (N yStar x : V) :
    evalRAM2V ODef O (patchBitLenCode N yStar) x 0 ((8 : V) * power (bitLen x + 2) 1) =
      (by classical exact if bitLen x = N then yStar else ⟪0, 1⟫) + 1 := by
  bl_fast_pa V; classical
  let e := patchBitLenCode N yStar
  let B := bitLenPrefixProg.length
  have hlen : len e = (B : V) + 9 := by
    simp [e, B, patchBitLenCode, len_hfsAppendProg, patchBitLenTail_len]
  have hInst : InstalledAt e 0 bitLenPrefixProg :=
    installedAt_hfsAppendProg bitLenPrefixProg _
  obtain ⟨tB, m2, htB, hm2Seq, hBitRun, _, _, hm2_5, _, _⟩ :=
    bl_bitLenPrefix_execV (ODef := ODef) (O := O) hInst x 0
  obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8⟩ := patchBitLenTail_nth B N yStar
  have hnth (j : V) : nth e ((B : V) + j) = nth (patchBitLenTail B N yStar) j :=
    nth_hfsAppendProg_add bitLenPrefixProg _ j
  have stepTail {t pc m : V} (hr : runRAMV ODef O e ⟪0, initMem x 0⟫ t = ⟪pc, m⟫)
      (hlt : ¬((B : V) + 9 ≤ pc)) :
      runRAMV ODef O e ⟪0, initMem x 0⟫ (t + 1) = execOpV O pc m (nth e pc) := by
    rw [runRAMV_succ, hr]; unfold stepRAMV; simp only [pi₁_pair, pi₂_pair, hlen, hlt, ↓reduceIte]
  have hlt_b : ∀ {k : Nat}, k < 9 → ¬((B : V) + 9 ≤ (B : V) + (k : V)) := fun hk =>
    not_le.mpr ((add_lt_add_iff_left (B : V)).mpr (by simpa only [Nat.cast_ofNat] using (Nat.cast_lt (α := V)).mpr hk))
  have hcast_succ (a : V) (k : Nat) : a + (k : V) + 1 = a + ((k + 1 : Nat) : V) := by
    rw [add_assoc, ← Nat.cast_add_one]
  obtain ⟨m3, hm3Eq, hm3Seq, hm3_2_nat, hm3Pres⟩ := bl_memWrite_nat_step hm2Seq 2 N
  have hm3_2 : memRead m3 2 = N := bl_mr 2 hm3_2_nat
  have hm3_5 : memRead m3 5 = bitLen x := bl_mr 5 (by rw [hm3Pres 5 (by decide), Nat.cast_ofNat, hm2_5])
  obtain ⟨m4, hm4Eq, hm4Seq, hm4_3_nat, hm4Pres⟩ := bl_memWrite_nat_step hm3Seq 3 (bitLen x - N)
  have hm4_3 : memRead m4 3 = bitLen x - N := bl_mr 3 hm4_3_nat
  have hm4_2 : memRead m4 2 = N := bl_mr 2 (by rw [hm4Pres 2 (by decide), Nat.cast_ofNat, hm3_2])
  have hm4_5 : memRead m4 5 = bitLen x := bl_mr 5 (by rw [hm4Pres 5 (by decide), Nat.cast_ofNat, hm3_5])
  obtain ⟨m5, hm5Eq, hm5Seq, hm5_4_nat, hm5Pres⟩ := bl_memWrite_nat_step hm4Seq 4 (N - bitLen x)
  have hm5_4 : memRead m5 4 = N - bitLen x := bl_mr 4 hm5_4_nat
  have hm5_3 : memRead m5 3 = bitLen x - N := bl_mr 3 (by rw [hm5Pres 3 (by decide), Nat.cast_ofNat, hm4_3])
  obtain ⟨m6, hm6Eq, hm6Seq, hm6_3, _⟩ :=
    bl_memWrite_nat_step hm5Seq 3 ((bitLen x - N) + (N - bitLen x))
  have hr0 : runRAMV ODef O e ⟪0, initMem x 0⟫ tB = ⟪(B : V), m2⟫ := by
    simpa only [B, Nat.cast_zero, zero_add] using hBitRun.1
  have hr1 : runRAMV ODef O e ⟪0, initMem x 0⟫ (tB + 1) = ⟪(B : V) + 1, m3⟫ := by
    have hlt : ¬((B : V) + 9 ≤ (B : V)) := by simpa only [Nat.cast_zero, add_zero] using hlt_b (k := 0) (by decide)
    rw [stepTail hr0 hlt, ← add_zero (B : V), hnth 0, ht0, bl_execOpV_0, (Nat.cast_ofNat (n := 2)).symm, hm3Eq]
  have hr2 : runRAMV ODef O e ⟪0, initMem x 0⟫ (tB + 2) = ⟪(B : V) + 2, m4⟫ := by
    rw [(Nat.cast_ofNat (n := 2)).symm, ← hcast_succ tB 1, Nat.cast_one,
      stepTail hr1 (by simpa only [Nat.cast_one] using hlt_b (k := 1) (by decide)),
      hnth 1, ht1, bl_execOpV_2, hm3_5, hm3_2, (Nat.cast_ofNat (n := 3)).symm, hm4Eq,
      add_assoc (B : V) 1 1, one_add_one_eq_two, Nat.cast_ofNat]
  have hr3 : runRAMV ODef O e ⟪0, initMem x 0⟫ (tB + 3) = ⟪(B : V) + 3, m5⟫ := by
    rw [(Nat.cast_ofNat (n := 3)).symm, ← hcast_succ tB 2, Nat.cast_ofNat,
      stepTail hr2 (by simpa only [Nat.cast_ofNat] using hlt_b (k := 2) (by decide)),
      hnth 2, ht2, bl_execOpV_2, hm4_2, hm4_5, (Nat.cast_ofNat (n := 4)).symm, hm5Eq,
      ← hcast_succ (B : V) 2, Nat.cast_ofNat]
  have hr4 : runRAMV ODef O e ⟪0, initMem x 0⟫ (tB + 4) = ⟪(B : V) + 4, m6⟫ := by
    rw [(Nat.cast_ofNat (n := 4)).symm, ← hcast_succ tB 3, Nat.cast_ofNat,
      stepTail hr3 (by simpa only [Nat.cast_ofNat] using hlt_b (k := 3) (by decide)),
      hnth 3, ht3, bl_execOpV_1, hm5_3, hm5_4, (Nat.cast_ofNat (n := 3)).symm, hm6Eq,
      ← hcast_succ (B : V) 3, Nat.cast_ofNat]
  have hdiff : (bitLen x - N) + (N - bitLen x) = 0 ↔ bitLen x = N := by
    simp only [add_eq_zero, bl_sub_eq_zero_iff]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun heq => ⟨le_of_eq heq, le_of_eq heq.symm⟩⟩
  have ht6_le : tB + 6 ≤ (8 : V) * power (bitLen x + 2) 1 := by
    rw [power_one]
    calc tB + 6 ≤ (8 * bitLen x + 10) + 6 := bl_add_le_r htB
      _ = 8 * bitLen x + 16 := by simp only [add_assoc]; norm_num
      _ = 8 * (bitLen x + 2) := by rw [mul_add, show (8 : V) * 2 = 16 by norm_num]
  by_cases hxN : bitLen x = N
  · have hm6_3z : memRead m6 3 = 0 := by rw [(Nat.cast_ofNat (n := 3)).symm, hm6_3, hdiff]; exact hxN
    have hlt4 : ¬((B : V) + 9 ≤ (B : V) + 4) :=
      not_le.mpr ((add_lt_add_iff_left (B : V)).mpr (by norm_num))
    have hr5 : runRAMV ODef O e ⟪0, initMem x 0⟫ (tB + 5) = ⟪(B : V) + 7, m6⟫ := by
      rw [show tB + 5 = (tB + 4) + 1 by rw [add_assoc]; norm_num, stepTail hr4 hlt4, hnth 4, ht4, bl_execOpV_5]
      simp only [hm6_3z, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat]
    obtain ⟨m7, hm7Eq, _, hm7_0, _⟩ := bl_memWrite_step hm6Seq 0 yStar
    have hlt7 : ¬((B : V) + 9 ≤ (B : V) + 7) :=
      not_le.mpr ((add_lt_add_iff_left (B : V)).mpr (by norm_num))
    have hr6 : runRAMV ODef O e ⟪0, initMem x 0⟫ (tB + 6) = ⟪(B : V) + 8, m7⟫ := by
      rw [show tB + 6 = (tB + 5) + 1 by rw [add_assoc]; norm_num, stepTail hr5 hlt7, hnth 7, ht7, bl_execOpV_0,
        hm7Eq, add_assoc (B : V) 7 1, show (7 : V) + 1 = 8 by norm_num]
    have hHalt8 : haltedV e ⟪(B : V) + 8, m7⟫ := by
      right; simp [hnth 8, ht8]
    have hev6 : evalRAM2V ODef O e x 0 (tB + 6) = yStar + 1 := by
      unfold evalRAM2V; rw [hr6]; simp only [hHalt8, ↓reduceIte, pi₂_pair, hm7_0]
    simpa only [hxN, ↓reduceIte] using evalRAM2V_mono ODef O ht6_le hev6
  · have hm6_3nz : memRead m6 3 ≠ 0 := by rw [(Nat.cast_ofNat (n := 3)).symm, hm6_3]; exact mt hdiff.mp hxN
    have hlt4 : ¬((B : V) + 9 ≤ (B : V) + 4) :=
      not_le.mpr ((add_lt_add_iff_left (B : V)).mpr (by norm_num))
    have hr5 : runRAMV ODef O e ⟪0, initMem x 0⟫ (tB + 5) = ⟪(B : V) + 5, m6⟫ := by
      rw [show tB + 5 = (tB + 4) + 1 by rw [add_assoc]; norm_num, stepTail hr4 hlt4, hnth 4, ht4, bl_execOpV_5]
      simp only [hm6_3nz, ↓reduceIte, add_assoc (B : V) 4 1, show (4 : V) + 1 = 5 by norm_num]
    obtain ⟨m7, hm7Eq, _, hm7_0, _⟩ := bl_memWrite_step hm6Seq 0 ⟪0, 1⟫
    have hlt5 : ¬((B : V) + 9 ≤ (B : V) + 5) :=
      not_le.mpr ((add_lt_add_iff_left (B : V)).mpr (by norm_num))
    have hr6 : runRAMV ODef O e ⟪0, initMem x 0⟫ (tB + 6) = ⟪(B : V) + 6, m7⟫ := by
      rw [show tB + 6 = (tB + 5) + 1 by rw [add_assoc]; norm_num, stepTail hr5 hlt5, hnth 5, ht5, bl_execOpV_0,
        hm7Eq, add_assoc (B : V) 5 1, show (5 : V) + 1 = 6 by norm_num]
    have hHalt6 : haltedV e ⟪(B : V) + 6, m7⟫ := by
      right; simp [hnth 6, ht6]
    have hev6 : evalRAM2V ODef O e x 0 (tB + 6) = ⟪0, 1⟫ + 1 := by
      unfold evalRAM2V; rw [hr6]; simp only [hHalt6, ↓reduceIte, pi₂_pair, hm7_0]
    simpa only [hxN, ↓reduceIte] using evalRAM2V_mono ODef O ht6_le hev6

end SwitchedBLOraclePeano

/-! ### Part 4D: Computable `switchedBLOracleNat` & Headline Bit-Length Separation -/

/-- Standard-model natural trigger bit-length corresponding to `triggerNBL d`. -/
def triggerNBLNat (d : Nat) : Nat :=
  2 ^ (2 * (((d + 2) * (d + 2) + 4) * 2 ^ d + d + d + 2))

/-- Computable `#[]`-axiom standard-model oracle matching `switchedBLOracleV` under
`[Entailment.Consistent Peano]` (identically `0` when `Peano` is consistent). -/
def switchedBLOracleNat (n u : Nat) : Nat :=
  let _ := u
  if (List.range (n + 1)).any (fun d => leastProofBool d && (n == triggerNBLNat d)) then 1 else 0

/-- Under `[Entailment.Consistent Peano]`, `switchedBLOracleNat` vanishes everywhere in `ℕ`. -/
theorem switchedBLOracleNat_eq_zero_of_consistent [Entailment.Consistent Peano] (n u : Nat) :
    switchedBLOracleNat n u = 0 := by
  have hno : ∀ d : Nat, leastProofBool d = false := fun d => by
    cases h : leastProofBool d with
    | false => rfl
    | true =>
      have hp := (leastProof_eval (V := Nat) d).mp ((leastProofBool_iff d).mp h)
      exact False.elim (((standard_consistent Peano).mpr inferInstance) ⟨d, hp.1⟩)
  simp [switchedBLOracleNat, hno]

/-- Exact standard-model agreement between `switchedBLOracleNat` and `switchedBLOracleV` under
`[Entailment.Consistent Peano]`. -/
theorem switchedBLOracleNat_eq_switchedBLOracleV_of_consistent [Entailment.Consistent Peano]
    (n u : Nat) : switchedBLOracleNat n u = switchedBLOracleV (V := Nat) n u := by
  rw [switchedBLOracleNat_eq_zero_of_consistent n u]
  symm; apply switchedBLOracleV_eq_zero_of_no_proof
  intro d hd
  exact ((standard_consistent Peano).mpr inferInstance) ⟨d, (leastProof_eval (V := Nat) d).mp hd |>.1⟩

/-- Unconditional `Peano` provability that `vCodeBitLenPPP` is bit-length clocked at `(13, 1)`
relative to `switchedBLOracleDef`. -/
theorem bitLength_ppp_verifier_clocked :
    Peano ⊢ blTfnpVerifierClocked switchedBLOracleDef vCodeBitLenPPP 13 1 :=
  pa_vCodeBitLenPPP_clocked switchedBLOracleDef fun M _ _ => ⟨switchedBLOracleV (V := M), inferInstance⟩

/-- Unconditional `Peano` provability of bounded-length totality `blTfnpSearchTotal` for
`vCodeBitLenPPP` relative to `switchedBLOracleDef`. -/
theorem bitLength_ppp_search_total :
    Peano ⊢ blTfnpSearchTotal switchedBLOracleDef vCodeBitLenPPP 13 1 :=
  pa_vCodeBitLenPPP_total switchedBLOracleDef fun M _ _ =>
    ⟨switchedBLOracleV (V := M), inferInstance, switchedBLOracleV_lt_pow2 (V := M)⟩

/-- Unconditional `Peano` provability of `blTfnpExists` for the switched bit-length `PPP^O`
problem `(switchedBLOracleDef, vCodeBitLenPPP, 13, 1)` (using `blConst01Code` in consistent
models and `patchBitLenCode` in models containing a contradiction proof `d₀`). -/
theorem bitLength_ppp_pa_tfnpExists :
    Peano ⊢ blTfnpExists switchedBLOracleDef vCodeBitLenPPP 13 1 := by
  apply complete.{0} Peano _; intro M _ _
  bl_fast_pa M
  rw [models_iff, blTfnpExists, Semiformula.eval_ex]
  have h13 : ∀ x : M, ((13 : Nat) : M) * power (bitLen x + 2) ((1 : Nat) : M) = 13 * power (bitLen x + 2) 1 :=
    fun x => by rw [Nat.cast_ofNat, Nat.cast_one]
  by_cases hex : ∃ d : M, leastProof.val.Evalb ![d]
  · obtain ⟨d₀, hd₀⟩ := hex
    let N := triggerNBL d₀
    obtain ⟨u, v, huv, hv, hOuv⟩ :=
      pigeonhole_pa (ODef := switchedBLOracleDef) (O := switchedBLOracleV (V := M))
        (n := N) (m := power 2 N) fun a _ => switchedBLOracleV_lt_pow2 N a
    refine ⟨pack (patchBitLenCode N ⟪u, v⟫) 8 1,
      (blTfnpCert_evalV (ODef := switchedBLOracleDef) (O := switchedBLOracleV (V := M))
        vCodeBitLenPPP 13 1 _).mpr fun x => ?_⟩
    rw [program_pack, coefficient_pack, exponent_pack]
    classical
    refine ⟨if bitLen x = N then ⟪u, v⟫ else ⟪0, 1⟫, patchBitLenCode_execV N ⟪u, v⟫ x, ?_, ?_⟩
    · by_cases hxN : bitLen x = N
      · simp only [hxN, ↓reduceIte]
        exact (bitLen_pair_le huv hv).trans (bl_two_mul_add_two_le_thirteen N)
      · simp only [hxN, ↓reduceIte]
        exact (bitLen_pair_le zero_lt_one (one_le_power one_le_two (bitLen x))).trans
          (bl_two_mul_add_two_le_thirteen (bitLen x))
    · have hvEq := (vProgBitLenPPP_execV (ODef := switchedBLOracleDef) (O := switchedBLOracleV (V := M)) x
        (if bitLen x = N then ⟪u, v⟫ else ⟪0, 1⟫)).2
      rw [h13 x, hvEq]
      by_cases hxN : bitLen x = N
      · simp only [hxN, ↓reduceIte, pi₁_pair, pi₂_pair]
        exact ⟨huv, hv, hOuv⟩
      · simp only [hxN, ↓reduceIte, pi₁_pair, pi₂_pair]
        refine ⟨Arithmetic.zero_lt_one, one_le_power one_le_two (bitLen x), ?_⟩
        rw [switchedBLOracleV_at_trigger hd₀ (bitLen x) 0,
          switchedBLOracleV_at_trigger hd₀ (bitLen x) 1]
        simp [hxN, N]
  · push Not at hex
    refine ⟨pack (blConst01Code : M) 2 0,
      (blTfnpCert_evalV (ODef := switchedBLOracleDef) (O := switchedBLOracleV (V := M))
        vCodeBitLenPPP 13 1 _).mpr fun x => ?_⟩
    rw [program_pack, coefficient_pack, exponent_pack]
    refine ⟨⟪0, 1⟫, blConst01_execV x, ?_, ?_⟩
    · exact (bitLen_pair_le zero_lt_one (one_le_power one_le_two (bitLen x))).trans
        (bl_two_mul_add_two_le_thirteen (bitLen x))
    · rw [h13 x, (vProgBitLenPPP_execV (ODef := switchedBLOracleDef) (O := switchedBLOracleV (V := M)) x ⟪0, 1⟫).2]
      exact ⟨by simp only [pi₁_pair, pi₂_pair, Arithmetic.zero_lt_one],
        by simp only [pi₂_pair]; exact one_le_power one_le_two (bitLen x),
        by simp only [switchedBLOracleV_eq_zero_of_no_proof hex]⟩

/-- Unconditional `BitLengthTFNP_Q4` for the switched bit-length `PPP^O` instance (witnessed by
`uTFNPCode vCodeBitLenPPP`). -/
theorem bitLength_ppp_q4 :
    BitLengthTFNP_Q4 switchedBLOracleDef vCodeBitLenPPP 13 1 :=
  bitLength_tfnp_q4_unconditional switchedBLOracleDef
    (fun M _ _ => ⟨switchedBLOracleV (V := M), inferInstance⟩)
    vCodeBitLenPPP 13 1 bitLength_ppp_verifier_clocked bitLength_ppp_search_total

/-- Unconditional `Peano` provability of `blTfnpPsi/[↑(uTFNPCode vCodeBitLenPPP)]`. -/
theorem bitLength_ppp_uTFNP_psi :
    Peano ⊢ (blTfnpPsi switchedBLOracleDef vCodeBitLenPPP 13 1)/[(↑(uTFNPCode vCodeBitLenPPP) : ClosedTerm ℒₒᵣ)] :=
  Entailment.mdp
    (pa_bl_tfnp_uTFNP_conditional_psi switchedBLOracleDef
      (fun M _ _ => ⟨switchedBLOracleV (V := M), inferInstance⟩)
      vCodeBitLenPPP 13 1 bitLength_ppp_verifier_clocked bitLength_ppp_search_total)
    bitLength_ppp_pa_tfnpExists

/-- Every fixed standard certificate `w` forces the least contradiction proof `d₀` to satisfy `d₀ ≤ w`. -/
theorem bitLength_ppp_tfnpCert_forces_cutoff (w : Nat) :
    Peano ⊢ (blTfnpCert switchedBLOracleDef vCodeBitLenPPP 13 1)/[(↑w : ClosedTerm ℒₒᵣ)] 🡒
      firstProofAtMost w := by
  apply complete.{0} Peano _; intro M _ _
  bl_fast_pa M
  simp only [models_iff, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
  intro hw
  rw [← models_iff] at hw
  have hwM := (blTfnpCert_evalV (ODef := switchedBLOracleDef) (O := switchedBLOracleV (V := M))
    vCodeBitLenPPP 13 1 (w : M)).mp ((bl_models_subst1_eval _ w).mp hw)
  have hgoal : ∀ d₀ : M, leastProof.val.Evalb ![d₀] → d₀ ≤ (w : M) := by
    intro d₀ hd₀
    by_contra hgt
    have hlt : (w : M) < d₀ := lt_of_not_ge hgt
    obtain ⟨y, heval, _, hver⟩ := hwM (power 2 (triggerNBL d₀) - 1)
    have h13 : ((13 : Nat) : M) * power (bitLen (power 2 (triggerNBL d₀) - 1) + 2) ((1 : Nat) : M) =
        13 * power (bitLen (power 2 (triggerNBL d₀) - 1) + 2) 1 := by rw [Nat.cast_ofNat, Nat.cast_one]
    exact switchedBLOracleV_defeats_lt hd₀ hlt ⟨y, heval, h13 ▸ hver⟩
  bl_evalb_simp [firstProofAtMost]; exact hgoal

/-- Under `[Entailment.Consistent Peano]`, no standard certificate `w : Nat` can be proved in `Peano`. -/
theorem bitLength_ppp_no_pa_cert [Entailment.Consistent Peano] (w : Nat) :
    Peano ⊬ (blTfnpCert switchedBLOracleDef vCodeBitLenPPP 13 1)/[(↑w : ClosedTerm ℒₒᵣ)] :=
  least_proof_obstruction _ w (bitLength_ppp_tfnpCert_forces_cutoff w)

/-- Under `[Entailment.Consistent Peano]`, `¬BitLengthTFNP_Q1` holds for switched bit-length `PPP^O`. -/
theorem bitLength_ppp_not_q1 [Entailment.Consistent Peano] :
    ¬BitLengthTFNP_Q1 switchedBLOracleDef vCodeBitLenPPP 13 1 := by
  intro h1
  obtain ⟨w, hw⟩ := (existential_iff_pa_certificate _ (blTfnpCert_supported switchedBLOracleDef vCodeBitLenPPP 13 1)).mp
    (h1 bitLength_ppp_pa_tfnpExists)
  exact bitLength_ppp_no_pa_cert w hw

/-- Under `[Entailment.Consistent Peano]`, `¬BitLengthTFNP_Q2` holds for switched bit-length `PPP^O`. -/
theorem bitLength_ppp_not_q2 [Entailment.Consistent Peano] :
    ¬BitLengthTFNP_Q2 switchedBLOracleDef vCodeBitLenPPP 13 1 := by
  intro h2
  obtain ⟨w, hw⟩ :=
    (stability_iff_conditional_pa_certificate _ (blTfnpCert_supported switchedBLOracleDef vCodeBitLenPPP 13 1)).mp h2
  exact bitLength_ppp_no_pa_cert w (Entailment.mdp hw bitLength_ppp_pa_tfnpExists)

/-- Under `[Entailment.Consistent Peano]`, `¬BitLengthTFNP_Q3` holds for switched bit-length `PPP^O`. -/
theorem bitLength_ppp_not_q3 [Entailment.Consistent Peano] :
    ¬BitLengthTFNP_Q3 switchedBLOracleDef vCodeBitLenPPP 13 1 := by
  intro h3
  have hNat : (blTfnpExists switchedBLOracleDef vCodeBitLenPPP 13 1).Evalb (M := Nat) ![] := by
    simpa [models_iff] using Theory.Proof.sound bitLength_ppp_pa_tfnpExists (inferInstance : ℕ↓[ℒₒᵣ] ⊧* Peano)
  obtain ⟨w, hw⟩ := h3 hNat
  exact bitLength_ppp_no_pa_cert w hw

/-- Under `[Entailment.Consistent Peano]`, `Peano` certifies no standard bit-length polynomial clock
`(c, k)` for `uTFNPCode vCodeBitLenPPP`. -/
theorem bitLength_ppp_uTFNP_no_pa_clock [Entailment.Consistent Peano] (c k : Nat) :
    Peano ⊬ (blTfnpRunsWithinMatrix switchedBLOracleDef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCodeBitLenPPP)] := by
  intro hck
  have hiff := (bitLength_tfnp_q1_iff_uTFNP_clock_extraction switchedBLOracleDef
    (fun M _ _ => ⟨switchedBLOracleV (V := M), inferInstance⟩)
    vCodeBitLenPPP 13 1 bitLength_ppp_verifier_clocked bitLength_ppp_search_total bitLength_ppp_pa_tfnpExists).1
  exact bitLength_ppp_not_q1 (hiff.mpr ⟨c, k, hck⟩)

/-- Under `[Entailment.Consistent Peano]`, `Peano` certifies no standard bit-length polynomial clock
`(c, k)` for the combined specification `blTfnpPsiMatrix` of `uTFNPCode vCodeBitLenPPP`. -/
theorem bitLength_ppp_uTFNP_no_pa_psi_clock [Entailment.Consistent Peano] (c k : Nat) :
    Peano ⊬ (blTfnpPsiMatrix switchedBLOracleDef vCodeBitLenPPP 13 1)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCodeBitLenPPP)] := by
  intro hck
  have hiff := (bitLength_tfnp_q1_iff_uTFNP_clock_extraction switchedBLOracleDef
    (fun M _ _ => ⟨switchedBLOracleV (V := M), inferInstance⟩)
    vCodeBitLenPPP 13 1 bitLength_ppp_verifier_clocked bitLength_ppp_search_total bitLength_ppp_pa_tfnpExists).2.1
  exact bitLength_ppp_not_q1 (hiff.mpr ⟨c, k, hck⟩)

/-- `Heyting` double-negation, unprovability, and Markov-instability consequences for the
universal solver `uTFNPCode vCodeBitLenPPP` on the switched bit-length `PPP^O` problem. -/
theorem bitLength_ppp_heyting_consequences [Entailment.Consistent Peano] :
    (StandardRoot.Heyting ⊢ ∼∼(intuitionisticReading ((blTfnpPsi switchedBLOracleDef vCodeBitLenPPP 13 1)/[(↑(uTFNPCode vCodeBitLenPPP) : ClosedTerm ℒₒᵣ)]))) ∧
    (StandardRoot.Heyting ⊬ intuitionisticReading ((blTfnpPsi switchedBLOracleDef vCodeBitLenPPP 13 1)/[(↑(uTFNPCode vCodeBitLenPPP) : ClosedTerm ℒₒᵣ)])) ∧
    (StandardRoot.Heyting ⊬ (∼∼(intuitionisticReading ((blTfnpPsi switchedBLOracleDef vCodeBitLenPPP 13 1)/[(↑(uTFNPCode vCodeBitLenPPP) : ClosedTerm ℒₒᵣ)])) 🡒
      intuitionisticReading ((blTfnpPsi switchedBLOracleDef vCodeBitLenPPP 13 1)/[(↑(uTFNPCode vCodeBitLenPPP) : ClosedTerm ℒₒᵣ)]))) :=
  rawCert_instance_faithful_consequences
    (blTfnpPsiMatrix switchedBLOracleDef vCodeBitLenPPP 13 1)
    (blTfnpPsiMatrix_supported switchedBLOracleDef vCodeBitLenPPP 13 1)
    (uTFNPCode vCodeBitLenPPP)
    bitLength_ppp_uTFNP_psi
    bitLength_ppp_uTFNP_no_pa_psi_clock

/-- **Headline Bit-Length Structural Split (`BitLengthTFNP_Q4 ∧ ¬Q1 ∧ ¬Q2 ∧ ¬Q3`):**
For the concrete switched bit-length `PPP^O` problem `(switchedBLOracleDef, vCodeBitLenPPP, 13, 1)`
(whose verifier uses `2` oracle queries and runs in `≤ 13 * (bitLen x + 2)` steps with witness
bit-length `bitLen y ≤ 13 * (bitLen x + 2)`):
- Unconditionally in `Peano`: `vCodeBitLenPPP` is bit-length clocked and bounded-length total
  (by first-order Pigeonhole), `blTfnpExists` holds, **`BitLengthTFNP_Q4` holds** via
  `uTFNPCode vCodeBitLenPPP`, and `Peano ⊢ blTfnpPsi/[↑(uTFNPCode vCodeBitLenPPP)]`.
- Under `[Entailment.Consistent Peano]`: **`¬BitLengthTFNP_Q1 ∧ ¬BitLengthTFNP_Q2 ∧ ¬BitLengthTFNP_Q3`**,
  `Peano` certifies no standard bit-length polynomial clock `(c, k)` for `uTFNPCode vCodeBitLenPPP`,
  and in `Heyting`, `intuitionisticReading (blTfnpPsi/[↑(uTFNPCode vCodeBitLenPPP)])` is doubly
  negated (`HA ⊢ ∼∼φ`) yet unprovable (`HA ⊬ φ`) and unstable (`HA ⊬ ∼∼φ 🡒 φ`). -/
theorem bitLength_ppp_switched_separation [Entailment.Consistent Peano] :
    (Peano ⊢ blTfnpVerifierClocked switchedBLOracleDef vCodeBitLenPPP 13 1) ∧
    (Peano ⊢ blTfnpSearchTotal switchedBLOracleDef vCodeBitLenPPP 13 1) ∧
    (Peano ⊢ blTfnpExists switchedBLOracleDef vCodeBitLenPPP 13 1) ∧
    BitLengthTFNP_Q4 switchedBLOracleDef vCodeBitLenPPP 13 1 ∧
    (Peano ⊢ (blTfnpPsi switchedBLOracleDef vCodeBitLenPPP 13 1)/[(↑(uTFNPCode vCodeBitLenPPP) : ClosedTerm ℒₒᵣ)]) ∧
    ¬BitLengthTFNP_Q1 switchedBLOracleDef vCodeBitLenPPP 13 1 ∧
    ¬BitLengthTFNP_Q2 switchedBLOracleDef vCodeBitLenPPP 13 1 ∧
    ¬BitLengthTFNP_Q3 switchedBLOracleDef vCodeBitLenPPP 13 1 ∧
    (∀ c k : Nat, Peano ⊬ (blTfnpRunsWithinMatrix switchedBLOracleDef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCodeBitLenPPP)]) ∧
    (StandardRoot.Heyting ⊢ ∼∼(intuitionisticReading ((blTfnpPsi switchedBLOracleDef vCodeBitLenPPP 13 1)/[(↑(uTFNPCode vCodeBitLenPPP) : ClosedTerm ℒₒᵣ)]))) ∧
    (StandardRoot.Heyting ⊬ intuitionisticReading ((blTfnpPsi switchedBLOracleDef vCodeBitLenPPP 13 1)/[(↑(uTFNPCode vCodeBitLenPPP) : ClosedTerm ℒₒᵣ)])) ∧
    (StandardRoot.Heyting ⊬ (∼∼(intuitionisticReading ((blTfnpPsi switchedBLOracleDef vCodeBitLenPPP 13 1)/[(↑(uTFNPCode vCodeBitLenPPP) : ClosedTerm ℒₒᵣ)])) 🡒
      intuitionisticReading ((blTfnpPsi switchedBLOracleDef vCodeBitLenPPP 13 1)/[(↑(uTFNPCode vCodeBitLenPPP) : ClosedTerm ℒₒᵣ)]))) :=
  ⟨bitLength_ppp_verifier_clocked, bitLength_ppp_search_total, bitLength_ppp_pa_tfnpExists,
   bitLength_ppp_q4, bitLength_ppp_uTFNP_psi,
   bitLength_ppp_not_q1, bitLength_ppp_not_q2, bitLength_ppp_not_q3,
   bitLength_ppp_uTFNP_no_pa_clock,
   bitLength_ppp_heyting_consequences.1,
   bitLength_ppp_heyting_consequences.2.1,
   bitLength_ppp_heyting_consequences.2.2⟩

end SwitchedBitLengthPPP

end PNP.BitLengthTFNPBridge
