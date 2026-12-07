/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DT85SublinearPebbleStrategyCore
import PNP.HPV77TimeSpaceSimulationTheorem
import PNP.CKSAlternatingTMCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dymond–Tompa (1985) `DTIME(T) ⊆ ATIME(T / log T)` Speedup and Sharpness Theorems

This module proves the flagship alternating-time speedup theorem of Patrick W. Dymond and Martin
Tompa, *Speedups of deterministic machines by synchronous parallel machines*, *Journal of Computer
and System Sciences* **30**(2):149–161 (April 1985), `doi:10.1016/0022-0000(85)90011-x` (STOC '83,
pp. 336–343, `doi:10.1145/800061.808763`): every deterministic `k`-tape `BlockTM` running in time
`T` is simulated by an explicit binary-branching alternating machine (`PNP.CKSAlternatingTMCore.ATM`)
in strictly sublinear alternating time `O(T / log₂ T)`, together with exact sharpness lower bounds
and kernel-checked `decide` witnesses.

The module is organized into four sections:

1. **Binary Existential Bit-Guessing Gadget (Section 1):**
   Generic `W + 1`-step binary-branching (`branching ≤ 2`) existential gadget
   (`atm_eval_binary_guess`) and constructive `DecidableEq` for `PhaseSummary k b Q Γ`.
2. **Explicit Binary Alternating Simulator `dt85SimATM` (Section 2):**
   Setting block length `b = hpvBlockSize T = max 1 (Nat.log 2 T)` and phase count
   `B = hpvPhaseCount T = ⌈T / b⌉`:
   - Existentially guess `δ : RelativeShiftTable k B` in `2 * k * B = O(T / log₂ T)` binary steps.
   - Existentially guess the final output summary `S_fin` in `summaryBits k b Q Γ = O(log₂ T)`
     binary steps and check `S_fin.valid = true ∧ S_fin.state = target`.
   - Play `R = dt85VertexBudget (2 * k + 1) B = O(B / log₂ B) = O(T / (log₂ T)²)` rounds of the
     Dymond–Tompa two-player pebble game, each round spending `natBitWidth B + summaryBits + 4 =
     O(log₂ T)` binary alternating steps (1 universal Challenger branch per round).
   - At the leaf, verify `phaseGate` deterministically (`dt85LeafVerifySteps = O(T / log₂ T)`).
   We prove exact soundness and completeness (`dt85SimATM_eval_iff`:
   `(dt85SimATM ...).eval D init = true ↔ (M.run c₀ T).state = target`) and `branching ≤ 2`.
3. **Exact `O(T / log₂ T)` Parameter Balance, Strict Speedup, & Flagship Theorem (Section 3):**
   Proves `dt85TotalAltTime k Q Γ T ≤ dt85AltTimeConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1)`,
   unconditional strict speedup `dt85TotalAltTime k Q Γ T < T` for all sufficiently large `T`,
   and the flagship theorem `dymond_tompa_1985_dtime_subset_atime_speedup` (simultaneously
   recovering `DTIME(T) ⊆ DSPACE(T / log T)` via `HPV77TimeSpaceSimulationTheorem`).
4. **Sharpness Lower Bounds & Kernel-Checked `decide` Witnesses (Section 4):**
   - **Unbounded in-degree sharpness (`completeDAG_pebbleGame_lower_bound`):** On the complete DAG
     `K_N`, Pebbler requires at least `N - 1` rounds (`Ω(N)` vs. `O(N / log N)` for bounded `d`).
   - **Block-size `b = 1` address-overhead barrier (`blockSize_one_no_speedup`):** Without block
     compression (`b = 1`, `N = T`), addressing `R ≥ c · T / log₂ T` vertices costs `> c · T`
     address bits alone, explaining mathematically why `b = Θ(log T)` is essential.
   - **Kernel-checked `decide` witnesses (`N = 4, 8, 16`):** Executable binary-search Pebbler
     strategies verified by `decide` on `chainDAG 4` (`2` rounds), `chainDAG 8` (`3` rounds),
     `chainDAG 16` (`4` rounds), and the in-degree-`2` skip-chain `skipDAG 8` (`5` rounds `< 7`).
-/

namespace PNP.DT85AltSpeedupAndSharpnessTheorem

open PNP.HPV77ComputationDAGPebbleCore
open PNP.HPV77SublinearPebbleStrategyCore
open PNP.HPV77TimeSpaceSimulationTheorem
open PNP.DT85DAGPebbleGameCore
open PNP.DT85SublinearPebbleStrategyCore
open PNP.CKSAlternatingTMCore

/-! ## Section 1: Binary Existential Bit-Guessing Gadget and Decidable Summaries -/

/-- Constructive `DecidableEq` instance on `PhaseSummary k b Q Γ`. -/
instance instDecidableEqPhaseSummary {k b : ℕ} {Q Γ : Type}
    [DecidableEq Q] [DecidableEq Γ] : DecidableEq (PhaseSummary k b Q Γ) := by
  intro x y
  cases x with
  | mk vx sx hx cx =>
    cases y with
    | mk vy sy hy cy =>
      have hiff : (PhaseSummary.mk vx sx hx cx = PhaseSummary.mk vy sy hy cy) ↔
          (vx = vy ∧ sx = sy ∧ hx = hy ∧ cx = cy) := by
        constructor
        · intro h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl
      exact decidable_of_iff _ hiff.symm

/-- Generic `W + 1`-step binary-branching existential bit-guessing lemma for `CKSAlternatingTMCore.ATM`:
if `mk (r + 1) acc` existentially branches to `[mk r (2 * acc), mk r (2 * acc + 1)]` and
`mk 0 acc` steps existentially to `[cont acc]`, then `A.eval (D + W + 1) (mk W acc) = true`
iff there exists `idx < 2 ^ W` with `A.eval D (cont (acc * 2 ^ W + idx)) = true`. -/
theorem atm_eval_binary_guess {C : Type} (A : ATM C) (mk : ℕ → ℕ → C) (cont : ℕ → C)
    (hstep : ∀ r acc, A.mode (mk (r + 1) acc) = .exist ∧
      A.next (mk (r + 1) acc) = [mk r (2 * acc), mk r (2 * acc + 1)])
    (hbase : ∀ acc, A.mode (mk 0 acc) = .exist ∧ A.next (mk 0 acc) = [cont acc])
    (D : ℕ) :
    ∀ (W acc : ℕ),
      A.eval (D + W + 1) (mk W acc) = true ↔
        ∃ idx < 2 ^ W, A.eval D (cont (acc * 2 ^ W + idx)) = true
  | 0, acc => by
    have hb := hbase acc
    rw [Nat.add_zero, ATM.eval_succ_exist D hb.1, hb.2]
    simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_left, Nat.pow_zero,
      Nat.mul_one]
    constructor
    · intro h; exact ⟨0, by omega, by simpa using h⟩
    · rintro ⟨idx, hlt, h⟩
      have h0 : idx = 0 := by omega
      subst h0; simpa using h
  | W + 1, acc => by
    have hs := hstep W acc
    have hD : D + (W + 1) + 1 = (D + W + 1) + 1 := by omega
    rw [hD, ATM.eval_succ_exist (D + W + 1) hs.1, hs.2]
    simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left]
    rw [atm_eval_binary_guess A mk cont hstep hbase D W (2 * acc),
      atm_eval_binary_guess A mk cont hstep hbase D W (2 * acc + 1)]
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · refine ⟨j, by rw [Nat.pow_succ]; omega, ?_⟩
        have hEq : acc * 2 ^ (W + 1) + j = 2 * acc * 2 ^ W + j := by rw [Nat.pow_succ]; ring
        rwa [hEq]
      · refine ⟨2 ^ W + j, by rw [Nat.pow_succ]; omega, ?_⟩
        have hEq : acc * 2 ^ (W + 1) + (2 ^ W + j) = (2 * acc + 1) * 2 ^ W + j := by
          rw [Nat.pow_succ]; ring
        rwa [hEq]
    · rintro ⟨idx, hidx, h⟩
      by_cases hlt : idx < 2 ^ W
      · left
        refine ⟨idx, hlt, ?_⟩
        have hEq : 2 * acc * 2 ^ W + idx = acc * 2 ^ (W + 1) + idx := by rw [Nat.pow_succ]; ring
        rwa [hEq]
      · right
        refine ⟨idx - 2 ^ W, by rw [Nat.pow_succ] at hidx; omega, ?_⟩
        have hEq : (2 * acc + 1) * 2 ^ W + (idx - 2 ^ W) = acc * 2 ^ (W + 1) + idx := by
          rw [Nat.pow_succ]
          have h1 : (2 * acc + 1) * 2 ^ W = acc * (2 ^ W * 2) + 2 ^ W := by ring
          omega
        rwa [hEq]

/-- Specialization of `atm_eval_binary_guess` starting from `acc = 0`:
evaluating at depth `D + W + 1` ranges over all indices `idx < 2 ^ W`. -/
theorem atm_eval_binary_guess_zero {C : Type} (A : ATM C) (mk : ℕ → ℕ → C) (cont : ℕ → C)
    (hstep : ∀ r acc, A.mode (mk (r + 1) acc) = .exist ∧
      A.next (mk (r + 1) acc) = [mk r (2 * acc), mk r (2 * acc + 1)])
    (hbase : ∀ acc, A.mode (mk 0 acc) = .exist ∧ A.next (mk 0 acc) = [cont acc])
    (D W : ℕ) :
    A.eval (D + W + 1) (mk W 0) = true ↔ ∃ idx < 2 ^ W, A.eval D (cont idx) = true := by
  simpa using atm_eval_binary_guess A mk cont hstep hbase D W 0

/-- Decoding a finite type `α` (`[Fintype α]`) from a binary index `idx : ℕ` via `Finset.univ.toList`. -/
noncomputable def decodeFintype {α : Type} [Fintype α] (idx : ℕ) : Option α :=
  (Finset.univ : Finset α).toList[idx]?

/-- Whenever `Fintype.card α ≤ 2 ^ W`, every element `a : α` is hit by `decodeFintype idx` for
some `idx < 2 ^ W`. -/
theorem exists_idx_decodeFintype {α : Type} [Fintype α] {W : ℕ}
    (hcard : Fintype.card α ≤ 2 ^ W) (a : α) :
    ∃ idx < 2 ^ W, decodeFintype (α := α) idx = some a := by
  have hmem : a ∈ (Finset.univ : Finset α).toList := Finset.mem_toList.mpr (Finset.mem_univ a)
  obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hmem
  have hlen : (Finset.univ : Finset α).toList.length = Fintype.card α := by
    rw [Finset.length_toList, Finset.card_univ]
  refine ⟨idx, by omega, ?_⟩
  unfold decodeFintype
  rw [List.getElem?_eq_getElem hlt, hget]

/-! ## Section 2: Explicit Binary Alternating Simulator `dt85SimATM` for `BlockTM` -/

/-- The `EvalDAG` induced by a `BlockTM` run and a candidate `RelativeShiftTable k B`. -/
def blockEvalDAG {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ) (c₀ : TMConfig k Q Γ)
    (T : ℕ) {b : ℕ} (hb : 0 < b) {B : ℕ} (δ : RelativeShiftTable k B) :
    EvalDAG B (2 * k + 1) (PhaseSummary k b Q Γ) where
  dag := compDAGOfShift δ
  localFn := phaseGate M c₀ T hb δ

/-- Configuration of the binary-branching Dymond–Tompa alternating simulator `dt85SimATM`.
Every configuration has at most `2` successors (`Mode.exist` guesses one bit at a time;
`Mode.univ` branches over Challenger's `stay` and `jump` choices). -/
inductive DT85SimCfg (k b B : ℕ) (Q Γ : Type) where
  -- Phase 1: Existentially guess `2 * k * B` bits encoding `δ : RelativeShiftTable k B`.
  | guessShift (rem acc : ℕ)
  -- Phase 2: Existentially guess `summaryBits k b Q Γ` bits encoding final summary `S_fin`.
  | guessFinal (δ : RelativeShiftTable k B) (rem acc : ℕ)
  -- Phase 3a: Start of a pebble-game round; accept immediately if `localCheckBool` holds.
  | roundStart (δ : RelativeShiftTable k B) (roundsLeft : ℕ)
      (st : LabeledGameState B (PhaseSummary k b Q Γ))
  -- Phase 3b: Existentially guess `natBitWidth B` bits encoding vertex `u : Fin B`.
  | guessVertex (δ : RelativeShiftTable k B) (roundsLeft : ℕ)
      (st : LabeledGameState B (PhaseSummary k b Q Γ)) (rem acc : ℕ)
  -- Phase 3c: Existentially guess `summaryBits k b Q Γ` bits encoding `val_u : PhaseSummary`.
  | guessVal (δ : RelativeShiftTable k B) (roundsLeft : ℕ)
      (st : LabeledGameState B (PhaseSummary k b Q Γ)) (u : Fin B) (rem acc : ℕ)
  -- Phase 3d: Universal Challenger branch (`stay` vs. `jump`).
  | challengerBranch (δ : RelativeShiftTable k B) (roundsLeft : ℕ)
      (st : LabeledGameState B (PhaseSummary k b Q Γ)) (u : Fin B) (a : PhaseSummary k b Q Γ)
  -- Rejecting sink for out-of-range bit codes or failed final-state checks.
  | reject

/-- Exact step depth of one Dymond–Tompa pebble-game round in `dt85SimATM`:
`1` (`roundStart`) + `(natBitWidth B + 1)` (`guessVertex`) + `(summaryBits + 1)` (`guessVal`) +
`1` (`challengerBranch`) = `natBitWidth B + summaryBits k b Q Γ + 4`. -/
def dt85RoundSteps (k b B : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] : ℕ :=
  natBitWidth B + summaryBits k b Q Γ + 4

/-- Exact `ATM.eval` game-tree depth of `dt85SimATM` with `R` pebble-game rounds:
`(2 * k * B + 1)` for guessing `δ`, `(summaryBits + 1)` for guessing `S_fin`, and
`R * dt85RoundSteps` for the `R` alternating pebble-game rounds. -/
def dt85SimATMDepth (k b B : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] (R : ℕ) : ℕ :=
  (shiftTableBits k B + 1) + (summaryBits k b Q Γ + 1) + R * dt85RoundSteps k b B Q Γ

/-- Binary-branching alternating machine (`PNP.CKSAlternatingTMCore.ATM`) simulating a
deterministic `k`-tape `BlockTM` via Dymond & Tompa's two-player DAG pebble game. -/
noncomputable def dt85SimATM {k : ℕ} {Q Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : BlockTM k Q Γ) (c₀ : TMConfig k Q Γ) (T : ℕ) {b : ℕ} (hb : 0 < b)
    {B : ℕ} (hB : 1 ≤ B) (R : ℕ) (target : Q) :
    ATM (DT85SimCfg k b B Q Γ) where
  mode
    | .guessShift _ _ => .exist
    | .guessFinal _ _ _ => .exist
    | .roundStart δ roundsLeft st =>
      if st.localCheckBool (blockEvalDAG M c₀ T hb δ) then .acc
      else if roundsLeft = 0 then .rej
      else .exist
    | .guessVertex _ _ _ _ _ => .exist
    | .guessVal _ _ _ _ _ _ => .exist
    | .challengerBranch _ _ _ _ _ => .univ
    | .reject => .rej
  next
    | .guessShift (r + 1) acc => [.guessShift r (2 * acc), .guessShift r (2 * acc + 1)]
    | .guessShift 0 acc =>
      match decodeFintype (α := RelativeShiftTable k B) acc with
      | some δ => [.guessFinal δ (summaryBits k b Q Γ) 0]
      | none => [.reject]
    | .guessFinal δ (r + 1) acc => [.guessFinal δ r (2 * acc), .guessFinal δ r (2 * acc + 1)]
    | .guessFinal δ 0 acc =>
      match decodeFintype (α := PhaseSummary k b Q Γ) acc with
      | some sfin =>
        if sfin.valid && decide (sfin.state = target) then
          [.roundStart δ R (LabeledGameState.init ⟨B - 1, by omega⟩ sfin)]
        else [.reject]
      | none => [.reject]
    | .roundStart δ roundsLeft st =>
      if st.localCheckBool (blockEvalDAG M c₀ T hb δ) then []
      else if roundsLeft = 0 then []
      else [.guessVertex δ (roundsLeft - 1) st (natBitWidth B) 0]
    | .guessVertex δ rL st (r + 1) acc =>
      [.guessVertex δ rL st r (2 * acc), .guessVertex δ rL st r (2 * acc + 1)]
    | .guessVertex δ rL st 0 acc =>
      if h : acc < B then [.guessVal δ rL st ⟨acc, h⟩ (summaryBits k b Q Γ) 0]
      else [.reject]
    | .guessVal δ rL st u (r + 1) acc =>
      [.guessVal δ rL st u r (2 * acc), .guessVal δ rL st u r (2 * acc + 1)]
    | .guessVal δ rL st u 0 acc =>
      match decodeFintype (α := PhaseSummary k b Q Γ) acc with
      | some a => [.challengerBranch δ rL st u a]
      | none => [.reject]
    | .challengerBranch δ rL st u a =>
      [.roundStart δ rL (st.step u a .stay), .roundStart δ rL (st.step u a .jump)]
    | .reject => []

/-- Every configuration of `dt85SimATM` has branching factor at most `2`. -/
theorem dt85SimATM_branching_le_two {k : ℕ} {Q Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : BlockTM k Q Γ) (c₀ : TMConfig k Q Γ) (T : ℕ) {b : ℕ} (hb : 0 < b)
    {B : ℕ} (hB : 1 ≤ B) (R : ℕ) (target : Q) (cfg : DT85SimCfg k b B Q Γ) :
    ((dt85SimATM M c₀ T hb hB R target).next cfg).length ≤ 2 := by
  cases cfg with
  | guessShift rem acc =>
    cases rem with
    | zero => dsimp only [dt85SimATM]; cases decodeFintype (α := RelativeShiftTable k B) acc <;> simp
    | succ r => simp [dt85SimATM]
  | guessFinal δ rem acc =>
    cases rem with
    | zero =>
      dsimp only [dt85SimATM]
      cases decodeFintype (α := PhaseSummary k b Q Γ) acc with
      | none => simp
      | some sfin => dsimp only; split_ifs <;> simp
    | succ r => simp [dt85SimATM]
  | roundStart δ rL st =>
    dsimp only [dt85SimATM]; split_ifs <;> simp
  | guessVertex δ rL st rem acc =>
    cases rem with
    | zero => dsimp only [dt85SimATM]; split_ifs <;> simp
    | succ r => simp [dt85SimATM]
  | guessVal δ rL st u rem acc =>
    cases rem with
    | zero => dsimp only [dt85SimATM]; cases decodeFintype (α := PhaseSummary k b Q Γ) acc <;> simp
    | succ r => simp [dt85SimATM]
  | challengerBranch _ _ _ _ _ => simp [dt85SimATM]
  | reject => simp [dt85SimATM]

/-- Helper: `.reject` evaluates to `false` at every depth. -/
private theorem dt85SimATM_eval_reject {k : ℕ} {Q Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : BlockTM k Q Γ) (c₀ : TMConfig k Q Γ) (T : ℕ) {b : ℕ} (hb : 0 < b)
    {B : ℕ} (hB : 1 ≤ B) (R : ℕ) (target : Q) (d : ℕ) :
    (dt85SimATM M c₀ T hb hB R target).eval d .reject = false := by
  cases d <;> rfl

/-- Helper: round-level equivalence between `dt85SimATM.eval` from `.roundStart δ r st` at depth
`r * dt85RoundSteps` and existence of an `r`-round `LabeledPebblerStrategy`. -/
theorem dt85SimATM_roundStart_eval_iff {k : ℕ} {Q Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : BlockTM k Q Γ) (c₀ : TMConfig k Q Γ) (T : ℕ) {b : ℕ} (hb : 0 < b)
    {B : ℕ} (hB : 1 ≤ B) (R : ℕ) (target : Q) (δ : RelativeShiftTable k B) :
    ∀ (r : ℕ) (st : LabeledGameState B (PhaseSummary k b Q Γ)),
      (dt85SimATM M c₀ T hb hB R target).eval (r * dt85RoundSteps k b B Q Γ)
          (.roundStart δ r st) = true ↔
        Nonempty (LabeledPebblerStrategy (blockEvalDAG M c₀ T hb δ) r st)
  | 0, st => by
    rw [Nat.zero_mul, ATM.eval_zero_iff]
    dsimp only [dt85SimATM]
    by_cases hok : st.localCheckBool (blockEvalDAG M c₀ T hb δ) = true
    · simp only [hok, ↓reduceIte, true_iff]
      exact ⟨.done ((st.localCheckBool_eq_true_iff _).mp hok)⟩
    · simp only [hok, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨σ⟩
      cases σ with
      | done hloc => exact hok ((st.localCheckBool_eq_true_iff _).mpr hloc)
  | r + 1, st => by
    let A := dt85SimATM M c₀ T hb hB R target
    let E := blockEvalDAG M c₀ T hb δ
    have hstepEq : (r + 1) * dt85RoundSteps k b B Q Γ =
        ((r * dt85RoundSteps k b B Q Γ + 1 + summaryBits k b Q Γ + 1) + natBitWidth B + 1) + 1 := by
      unfold dt85RoundSteps; ring
    by_cases hok : st.localCheckBool E = true
    · rw [hstepEq]
      have hmode : A.mode (.roundStart δ (r + 1) st) = .acc := by
        dsimp only [A, dt85SimATM]; simp only [E] at hok; simp only [hok, ↓reduceIte]
      rw [ATM.eval_succ_acc _ hmode]
      simp only [true_iff]
      exact ⟨.done ((st.localCheckBool_eq_true_iff E).mp hok)⟩
    · have hokf : st.localCheckBool E = false := Bool.eq_false_iff.mpr hok
      have hmode : A.mode (.roundStart δ (r + 1) st) = .exist := by
        dsimp only [A, dt85SimATM]; simp [E] at hokf; simp [hokf]
      have hnext : A.next (.roundStart δ (r + 1) st) =
          [.guessVertex δ r st (natBitWidth B) 0] := by
        dsimp only [A, dt85SimATM]; simp [E] at hokf; simp [hokf]
      rw [hstepEq, ATM.eval_succ_exist _ hmode, hnext]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_left]
      -- Unwind `guessVertex`:
      rw [atm_eval_binary_guess_zero A
        (fun rem acc => .guessVertex δ r st rem acc)
        (fun acc => if h : acc < B then .guessVal δ r st ⟨acc, h⟩ (summaryBits k b Q Γ) 0 else .reject)
        (fun _ _ => ⟨rfl, rfl⟩)
        (fun acc => ⟨rfl, by dsimp only [A, dt85SimATM]; split_ifs <;> rfl⟩)]
      constructor
      · rintro ⟨uIdx, _, hV⟩
        split_ifs at hV with huB
        · let u : Fin B := ⟨uIdx, huB⟩
          rw [atm_eval_binary_guess_zero A
            (fun rem acc => .guessVal δ r st u rem acc)
            (fun acc => match decodeFintype (α := PhaseSummary k b Q Γ) acc with
              | some a => .challengerBranch δ r st u a
              | none => .reject)
            (fun _ _ => ⟨rfl, rfl⟩)
            (fun acc => ⟨rfl, by
              dsimp only [A, dt85SimATM]
              cases decodeFintype (α := PhaseSummary k b Q Γ) acc <;> rfl⟩)] at hV
          rcases hV with ⟨aIdx, _, hA⟩
          rcases hdec : decodeFintype (α := PhaseSummary k b Q Γ) aIdx with _ | a
          · rw [hdec, dt85SimATM_eval_reject] at hA; cases hA
          · rw [hdec] at hA
            have huniv : A.mode (.challengerBranch δ r st u a) = .univ := rfl
            rw [ATM.eval_succ_univ _ huniv] at hA
            have hstay := hA (.roundStart δ r (st.step u a .stay)) (by simp [A, dt85SimATM])
            have hjump := hA (.roundStart δ r (st.step u a .jump)) (by simp [A, dt85SimATM])
            obtain ⟨σStay⟩ := (dt85SimATM_roundStart_eval_iff M c₀ T hb hB R target δ r _).mp hstay
            obtain ⟨σJump⟩ := (dt85SimATM_roundStart_eval_iff M c₀ T hb hB R target δ r _).mp hjump
            exact ⟨.move u a σStay σJump⟩
        · rw [dt85SimATM_eval_reject] at hV; cases hV
      · rintro ⟨σ⟩
        cases σ with
        | done hloc => exact absurd ((st.localCheckBool_eq_true_iff E).mpr hloc) hok
        | move u a onStay onJump =>
          have huPow : u.val < 2 ^ natBitWidth B :=
            Nat.lt_of_lt_of_le u.isLt (le_two_pow_natBitWidth B)
          refine ⟨u.val, huPow, ?_⟩
          simp only [u.isLt, ↓reduceDIte]
          rw [atm_eval_binary_guess_zero A
            (fun rem acc => .guessVal δ r st u rem acc)
            (fun acc => match decodeFintype (α := PhaseSummary k b Q Γ) acc with
              | some a' => .challengerBranch δ r st u a'
              | none => .reject)
            (fun _ _ => ⟨rfl, rfl⟩)
            (fun acc => ⟨rfl, by
              dsimp only [A, dt85SimATM]
              cases decodeFintype (α := PhaseSummary k b Q Γ) acc <;> rfl⟩)]
          obtain ⟨aIdx, haPow, haDec⟩ :=
            exists_idx_decodeFintype (card_phaseSummary_le k b Q Γ) a
          refine ⟨aIdx, haPow, ?_⟩
          rw [haDec]
          have huniv : A.mode (.challengerBranch δ r st u a) = .univ := rfl
          rw [ATM.eval_succ_univ _ huniv]
          intro cfg hcfg
          simp only [A, dt85SimATM, List.mem_cons, List.mem_nil_iff, or_false] at hcfg
          rcases hcfg with rfl | rfl
          · exact (dt85SimATM_roundStart_eval_iff M c₀ T hb hB R target δ r _).mpr ⟨onStay⟩
          · exact (dt85SimATM_roundStart_eval_iff M c₀ T hb hB R target δ r _).mpr ⟨onJump⟩

/-- **Exact Semantic Equivalence of `dt85SimATM` (`dt85SimATM_eval_iff`):**
For every `k ≥ 1`, `T ≥ 1`, `b > 0`, `B ≥ 1` with `T ≤ B * b`, initial configuration `c₀` with
heads at `0`, and round budget `R ≥ dt85VertexBudget (2 * k + 1) B`, the binary alternating
machine `dt85SimATM` accepts at depth `dt85SimATMDepth k b B Q Γ R` if and only if
`(M.run c₀ T).state = target`. -/
theorem dt85SimATM_eval_iff {k : ℕ} {Q Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : BlockTM k Q Γ) (hk : 1 ≤ k) (c₀ : TMConfig k Q Γ) (hc₀ : ∀ r, c₀.head r = 0)
    (T : ℕ) {b : ℕ} (hb : 0 < b) {B : ℕ} (hB : 1 ≤ B) (hTB : T ≤ B * b)
    {R : ℕ} (hR : dt85VertexBudget (2 * k + 1) B ≤ R) (target : Q) :
    (dt85SimATM M c₀ T hb hB R target).eval (dt85SimATMDepth k b B Q Γ R)
        (.guessShift (shiftTableBits k B) 0) = true ↔
      (M.run c₀ T).state = target := by
  let A := dt85SimATM M c₀ T hb hB R target
  have hdepthEq : dt85SimATMDepth k b B Q Γ R =
      ((R * dt85RoundSteps k b B Q Γ + summaryBits k b Q Γ + 1) + shiftTableBits k B + 1) := by
    unfold dt85SimATMDepth; ring
  rw [hdepthEq]
  -- Unwind `guessShift`:
  rw [atm_eval_binary_guess_zero A
    (fun rem acc => .guessShift rem acc)
    (fun acc => match decodeFintype (α := RelativeShiftTable k B) acc with
      | some δ => .guessFinal δ (summaryBits k b Q Γ) 0
      | none => .reject)
    (fun _ _ => ⟨rfl, rfl⟩)
    (fun acc => ⟨rfl, by
      dsimp only [A, dt85SimATM]
      cases decodeFintype (α := RelativeShiftTable k B) acc <;> rfl⟩)]
  have hdagWin : ∀ δ : RelativeShiftTable k B,
      PebblerWinsFrom (compDAGOfShift δ) R ⟨⟨B - 1, by omega⟩, ∅⟩ := fun δ => by
    obtain ⟨σ⟩ := dt85_vertex_pebble_game_ub (by omega : 2 ≤ 2 * k + 1) (compDAGOfShift δ)
      ⟨B - 1, by omega⟩
    exact ⟨PebblerStrategy.weakenRounds hR σ⟩
  constructor
  · rintro ⟨δIdx, _, hδ⟩
    rcases hdecδ : decodeFintype (α := RelativeShiftTable k B) δIdx with _ | δ
    · rw [hdecδ, dt85SimATM_eval_reject] at hδ; cases hδ
    · rw [hdecδ] at hδ
      -- Unwind `guessFinal`:
      rw [atm_eval_binary_guess_zero A
        (fun rem acc => .guessFinal δ rem acc)
        (fun acc => match decodeFintype (α := PhaseSummary k b Q Γ) acc with
          | some sfin =>
            if sfin.valid && decide (sfin.state = target) then
              .roundStart δ R (LabeledGameState.init ⟨B - 1, by omega⟩ sfin)
            else .reject
          | none => .reject)
        (fun _ _ => ⟨rfl, rfl⟩)
        (fun acc => ⟨rfl, by
          dsimp only [A, dt85SimATM]
          cases decodeFintype (α := PhaseSummary k b Q Γ) acc with
          | none => rfl
          | some sfin => dsimp only; split_ifs <;> rfl⟩)] at hδ
      rcases hδ with ⟨sIdx, _, hs⟩
      rcases hdecs : decodeFintype (α := PhaseSummary k b Q Γ) sIdx with _ | sfin
      · rw [hdecs, dt85SimATM_eval_reject] at hs; cases hs
      · rw [hdecs] at hs
        dsimp only at hs
        split_ifs at hs with hok
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          have hstrat := (dt85SimATM_roundStart_eval_iff M c₀ T hb hB R target δ R _).mp hs
          have heq : sfin = dagEval (compDAGOfShift δ) (phaseGate M c₀ T hb δ)
              ⟨B - 1, by omega⟩ :=
            (pebbleGame_eval_iff_win (blockEvalDAG M c₀ T hb δ) (hdagWin δ) sfin).mp hstrat
          have hvalid : (dagEval (compDAGOfShift δ) (phaseGate M c₀ T hb δ)
              ⟨B - 1, by omega⟩).valid = true := by
            rw [← heq]; exact hok.1
          have htrue := phaseGate_valid_implies_true_run M c₀ T hb hB hTB δ hvalid
          rw [← htrue, ← heq, hok.2]
        · rw [dt85SimATM_eval_reject] at hs; cases hs
  · intro htarget
    let δ := trueShiftTable M c₀ T b B
    obtain ⟨δIdx, hδPow, hδDec⟩ :=
      exists_idx_decodeFintype (card_relativeShiftTable_le k B hB) δ
    refine ⟨δIdx, hδPow, ?_⟩
    rw [hδDec]
    rw [atm_eval_binary_guess_zero A
      (fun rem acc => .guessFinal δ rem acc)
      (fun acc => match decodeFintype (α := PhaseSummary k b Q Γ) acc with
        | some sfin =>
          if sfin.valid && decide (sfin.state = target) then
            .roundStart δ R (LabeledGameState.init ⟨B - 1, by omega⟩ sfin)
          else .reject
        | none => .reject)
      (fun _ _ => ⟨rfl, rfl⟩)
      (fun acc => ⟨rfl, by
        dsimp only [A, dt85SimATM]
        cases decodeFintype (α := PhaseSummary k b Q Γ) acc with
        | none => rfl
        | some sfin => dsimp only; split_ifs <;> rfl⟩)]
    let sfin := (blockEvalDAG M c₀ T hb δ).eval ⟨B - 1, by omega⟩
    obtain ⟨sIdx, hsPow, hsDec⟩ :=
      exists_idx_decodeFintype (card_phaseSummary_le k b Q Γ) sfin
    refine ⟨sIdx, hsPow, ?_⟩
    rw [hsDec]
    dsimp only
    have htrue := phaseGate_trueShift_exact M c₀ T hb hc₀ hB hTB
    have hok : (sfin.valid && decide (sfin.state = target)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨htrue.1, htrue.2.trans htarget⟩
    simp only [hok, ↓reduceIte]
    exact (dt85SimATM_roundStart_eval_iff M c₀ T hb hB R target δ R _).mpr
      ((pebbleGame_eval_iff_win (blockEvalDAG M c₀ T hb δ) (hdagWin δ) sfin).mpr rfl)

/-! ## Section 3: Exact `O(T / log₂ T)` Parameter Balance, Strict Speedup, & Flagship Theorem -/

/-- Round budget selected for a `k`-tape `BlockTM` at time `T`:
`dt85RoundBudget k T = dt85VertexBudget (2 * k + 1) (hpvPhaseCount T)`. -/
def dt85RoundBudget (k T : ℕ) : ℕ :=
  dt85VertexBudget (2 * k + 1) (hpvPhaseCount T)

/-- Deterministic leaf-verification step budget at the end of the pebble game:
scanning `δ` (`2 * k * B + 1` steps) to locate the `≤ 2 * k + 1` predecessors of the final
challenge `c`, scanning the `≤ R` pebbled `(u, val_u)` records (`R * (natBitWidth B + summaryBits + 1)`
steps), and deterministically simulating `M` for `≤ b` steps (`b + 1` steps). -/
def dt85LeafVerifySteps (k b B : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] (R : ℕ) : ℕ :=
  (shiftTableBits k B + 1) + R * (natBitWidth B + summaryBits k b Q Γ + 1) + (b + 1)

/-- Total alternating time (game-tree depth plus deterministic leaf verification) of the
Dymond–Tompa (1985) simulator on a `k`-tape `BlockTM` running for time `T`. -/
def dt85TotalAltTime (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] (T : ℕ) : ℕ :=
  let b := hpvBlockSize T
  let B := hpvPhaseCount T
  let R := dt85RoundBudget k T
  dt85SimATMDepth k b B Q Γ R + dt85LeafVerifySteps k b B Q Γ R

/-- Explicit constant `dt85AltTimeConst k Q Γ` for the `O(T / log₂ T)` alternating-time bound. -/
def dt85AltTimeConst (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] : ℕ :=
  4 * k + 4 + 51 * (summaryLinearConst k Q Γ + 1) +
    51 * dt85VertexConst (2 * k + 1) * (2 * summaryLinearConst k Q Γ + 9)

/-- Helper: `hpvPhaseCount T ≤ T` for every `T ≥ 1`. -/
private theorem hpvPhaseCount_le_self {T : ℕ} (hT : 1 ≤ T) : hpvPhaseCount T ≤ T := by
  have h1 := hpvPhaseCount_le T
  by_cases hT1 : T = 1
  · subst hT1; simp [hpvPhaseCount, hpvBlockSize]
  · by_cases hb2 : 2 ≤ hpvBlockSize T
    · have hhalf : T / hpvBlockSize T ≤ T / 2 := Nat.div_le_div_left hb2 (by omega)
      omega
    · have hbpos := hpvBlockSize_pos T
      have hbeq1 : hpvBlockSize T = 1 := by omega
      unfold hpvPhaseCount; rw [hbeq1]; simp

/-- Helper: `natBitWidth (hpvPhaseCount T) ≤ 2 * hpvBlockSize T` for every `T ≥ 1`. -/
private theorem natBitWidth_phaseCount_le_two_blockSize {T : ℕ} (hT : 1 ≤ T) :
    natBitWidth (hpvPhaseCount T) ≤ 2 * hpvBlockSize T := by
  have hBle := hpvPhaseCount_le_self hT
  have hmax : max 1 (hpvPhaseCount T) ≤ T := by omega
  have hlog : Nat.log 2 (max 1 (hpvPhaseCount T)) ≤ Nat.log 2 T := Nat.log_mono_right hmax
  have hbl : Nat.log 2 T ≤ hpvBlockSize T := le_max_right _ _
  have hbpos := hpvBlockSize_pos T
  unfold natBitWidth
  omega

/-- **Unconditional `O(T / log₂ T)` Alternating-Time Upper Bound (`dt85TotalAltTime_le`):**
For every `k`, finite `Q, Γ`, and exact time `T ≥ 1`:
`dt85TotalAltTime k Q Γ T ≤ dt85AltTimeConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1)`. -/
theorem dt85TotalAltTime_le (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ]
    {T : ℕ} (hT : 1 ≤ T) :
    dt85TotalAltTime k Q Γ T ≤
      dt85AltTimeConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1) := by
  set b := hpvBlockSize T
  set B := hpvPhaseCount T
  set R := dt85RoundBudget k T
  set q := T / max 1 (Nat.log 2 T) + 1
  have hbpos : 1 ≤ b := hpvBlockSize_pos T
  have hBle : B ≤ q := hpvPhaseCount_le T
  have hsum : summaryBits k b Q Γ ≤ summaryLinearConst k Q Γ * b :=
    summaryBits_le_linear k hbpos Q Γ
  have hwid : natBitWidth B ≤ 2 * b := natBitWidth_phaseCount_le_two_blockSize hT
  have hbal : (B / max 1 (Nat.log 2 B) + 1) * b ≤ 51 * q := hpv_pebble_times_block_le T hT
  have hb_le : b ≤ 51 * q := by
    have h1 : 1 ≤ B / max 1 (Nat.log 2 B) + 1 := Nat.succ_pos _
    calc b = 1 * b := (Nat.one_mul b).symm
      _ ≤ (B / max 1 (Nat.log 2 B) + 1) * b := Nat.mul_le_mul_right b h1
      _ ≤ 51 * q := hbal
  have hsum_le : summaryBits k b Q Γ + b ≤ 51 * (summaryLinearConst k Q Γ + 1) * q := by
    calc summaryBits k b Q Γ + b
        ≤ summaryLinearConst k Q Γ * b + b := Nat.add_le_add_right hsum b
      _ = (summaryLinearConst k Q Γ + 1) * b := by ring
      _ ≤ (summaryLinearConst k Q Γ + 1) * (51 * q) := Nat.mul_le_mul_left _ hb_le
      _ = 51 * (summaryLinearConst k Q Γ + 1) * q := by ring
  have hround_unit : 2 * natBitWidth B + 2 * summaryBits k b Q Γ + 5 ≤
      (2 * summaryLinearConst k Q Γ + 9) * b := by
    have h5 : 5 ≤ 5 * b := Nat.le_mul_of_pos_right 5 hbpos
    have hring : (2 * summaryLinearConst k Q Γ + 9) * b =
        2 * (2 * b) + 2 * (summaryLinearConst k Q Γ * b) + 5 * b := by ring
    omega
  have hRb : R * b ≤ 51 * dt85VertexConst (2 * k + 1) * q := by
    calc R * b
        = dt85VertexConst (2 * k + 1) * ((B / max 1 (Nat.log 2 B) + 1) * b) := by
            unfold R dt85RoundBudget dt85VertexBudget; ring
      _ ≤ dt85VertexConst (2 * k + 1) * (51 * q) := Nat.mul_le_mul_left _ hbal
      _ = 51 * dt85VertexConst (2 * k + 1) * q := by ring
  have hRterm : R * (2 * natBitWidth B + 2 * summaryBits k b Q Γ + 5) ≤
      51 * dt85VertexConst (2 * k + 1) * (2 * summaryLinearConst k Q Γ + 9) * q := by
    calc R * (2 * natBitWidth B + 2 * summaryBits k b Q Γ + 5)
        ≤ R * ((2 * summaryLinearConst k Q Γ + 9) * b) := Nat.mul_le_mul_left R hround_unit
      _ = (2 * summaryLinearConst k Q Γ + 9) * (R * b) := by ring
      _ ≤ (2 * summaryLinearConst k Q Γ + 9) * (51 * dt85VertexConst (2 * k + 1) * q) :=
            Nat.mul_le_mul_left _ hRb
      _ = 51 * dt85VertexConst (2 * k + 1) * (2 * summaryLinearConst k Q Γ + 9) * q := by ring
  have h4kB : 4 * k * B ≤ 4 * k * q := Nat.mul_le_mul_left (4 * k) hBle
  have h4q : 4 ≤ 4 * q := Nat.le_mul_of_pos_right 4 (Nat.succ_pos _)
  have hexpand : dt85TotalAltTime k Q Γ T =
      4 * k * B + (summaryBits k b Q Γ + b) + 4 +
        R * (2 * natBitWidth B + 2 * summaryBits k b Q Γ + 5) := by
    unfold dt85TotalAltTime dt85SimATMDepth dt85LeafVerifySteps dt85RoundSteps shiftTableBits
    dsimp only
    ring
  rw [hexpand]
  unfold dt85AltTimeConst
  have hdist :
      (4 * k + 4 + 51 * (summaryLinearConst k Q Γ + 1) +
        51 * dt85VertexConst (2 * k + 1) * (2 * summaryLinearConst k Q Γ + 9)) * q =
      4 * k * q + 4 * q + 51 * (summaryLinearConst k Q Γ + 1) * q +
        51 * dt85VertexConst (2 * k + 1) * (2 * summaryLinearConst k Q Γ + 9) * q := by ring
  omega

/-- **Unconditional Strict Alternating Speedup (`dt85_strict_speedup`):**
For every `k`, finite `Q, Γ`, and every `T ≥ 2 ^ (2 * dt85AltTimeConst k Q Γ + 4)`, the total
alternating time of `dt85SimATM` (including all bit guesses and deterministic leaf verification)
is strictly less than `T`. -/
theorem dt85_strict_speedup (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ]
    {T : ℕ} (hT : 2 ^ (2 * dt85AltTimeConst k Q Γ + 4) ≤ T) :
    dt85TotalAltTime k Q Γ T < T := by
  set C := dt85AltTimeConst k Q Γ
  set L := Nat.log 2 T
  have hTpos : 1 ≤ T := le_trans (Nat.one_le_pow _ _ (by omega)) hT
  have hLge : 2 * C + 4 ≤ L := Nat.le_log_of_pow_le (by omega) hT
  have hbound : dt85TotalAltTime k Q Γ T ≤ C * (T / max 1 L + 1) :=
    dt85TotalAltTime_le k Q Γ hTpos
  have hmax : max 1 L = L := by omega
  rw [hmax] at hbound
  have hCpos : 1 ≤ C := by unfold C dt85AltTimeConst; omega
  have h2C_le_T : 2 * C < T := by
    have hpow : 2 * C + 4 < 2 ^ (2 * C + 4) := Nat.lt_two_pow_self
    omega
  have hmul : C * (T / L) * 2 ≤ T := by
    have h2C : 2 * C ≤ L := by omega
    calc C * (T / L) * 2 = (2 * C) * (T / L) := by ring
      _ ≤ L * (T / L) := Nat.mul_le_mul_right _ h2C
      _ ≤ T := Nat.mul_div_le T L
  have hstep : C * (T / L + 1) = C * (T / L) + C := by ring
  omega

/-- **Flagship Theorem 1 (Dymond & Tompa 1985, `DTIME(T) ⊆ ATIME(T / log T)`):**
Every deterministic `k`-tape `BlockTM` (`k ≥ 1`) with finite state set `Q` and tape alphabet `Γ`
running on input `x` for exact time `T ≥ 1` is simulated by the explicit binary-branching
alternating machine `dt85SimATM`:
1. **Exact alternating equivalence:** `dt85SimATM` accepts `(x, target)` at depth
   `dt85SimATMDepth` if and only if `M.evalTM x T = target`;
2. **Binary branching:** every configuration of `dt85SimATM` has at most `2` successors;
3. **`O(T / log₂ T)` alternating time:** both game-tree depth and total alternating time (including
   leaf verification) satisfy `≤ dt85AltTimeConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1)`;
4. **Simultaneous `O(T / log₂ T)` space corollary:** the same computation is simultaneously
   simulated in deterministic space `≤ hpvSpaceConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1)` via
   `HPV77TimeSpaceSimulationTheorem.hpv77_time_vs_space_simulation`;
5. **Strict sublinear speedup:** whenever `T ≥ 2 ^ (2 * dt85AltTimeConst k Q Γ + 4)`,
   `dt85TotalAltTime k Q Γ T < T`. -/
theorem dymond_tompa_1985_dtime_subset_atime_speedup {k : ℕ} {Q Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : BlockTM k Q Γ) (hk : 1 ≤ k) (x : List Γ) (T : ℕ) (hT : 1 ≤ T) (target : Q) :
    let b := hpvBlockSize T
    let hb := hpvBlockSize_pos T
    let B := hpvPhaseCount T
    let hB := hpvPhaseCount_pos hT
    let R := dt85RoundBudget k T
    let A := dt85SimATM M (M.initConfig x) T hb hB R target
    (A.eval (dt85SimATMDepth k b B Q Γ R) (.guessShift (shiftTableBits k B) 0) = true ↔
      M.evalTM x T = target) ∧
    (∀ cfg, (A.next cfg).length ≤ 2) ∧
    dt85SimATMDepth k b B Q Γ R ≤ dt85TotalAltTime k Q Γ T ∧
    dt85TotalAltTime k Q Γ T ≤
      dt85AltTimeConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1) ∧
    (simSpaceBounded M x T hT hk = M.evalTM x T ∧
      hpv77TotalSpaceBits k Q Γ T ≤
        hpvSpaceConst k Q Γ * (T / max 1 (Nat.log 2 T) + 1)) ∧
    (2 ^ (2 * dt85AltTimeConst k Q Γ + 4) ≤ T → dt85TotalAltTime k Q Γ T < T) := by
  intro b hb B hB R A
  have hhpv := hpv77_time_vs_space_simulation M hk x T hT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dt85SimATM_eval_iff M hk (M.initConfig x) (fun _ => rfl) T hb hB
      (time_le_phaseCount_mul_blockSize T) le_rfl target
  · exact dt85SimATM_branching_le_two M (M.initConfig x) T hb hB R target
  · unfold dt85TotalAltTime; exact Nat.le_add_right _ _
  · exact dt85TotalAltTime_le k Q Γ hT
  · exact ⟨hhpv.1, hhpv.2.2.2.2⟩
  · exact dt85_strict_speedup k Q Γ

/-! ## Section 4: Sharpness Theorems and Kernel-Checked `decide` Witnesses -/

/-- Complete directed acyclic graph `K_n` on `Fin n`: every vertex `v` has all earlier vertices
`u < v` as immediate predecessors (unbounded in-degree `n - 1`). -/
def completeDAG (n : ℕ) : CompDAG n n where
  preds v := Finset.univ.filter fun u => u.val < v.val
  acyclic _ _ hu := (Finset.mem_filter.mp hu).2
  indeg_le v := le_trans (Finset.card_filter_le _ _) (by simp)

/-- **Sharpness Theorem 1 (Unbounded In-Degree Lower Bound on `K_n`):**
On the complete DAG `completeDAG n` (`n ≥ 1`), any winning Pebbler strategy starting from the
sink `n - 1` with zero pebbles requires at least `n - 1` rounds (`Ω(n)` vs. `O(n / log n)` for
constant in-degree `d`), proving that bounded in-degree is strictly necessary. -/
theorem completeDAG_pebbleGame_lower_bound {n r : ℕ} (hn : 1 ≤ n)
    (hwin : PebblerWinsFrom (completeDAG n) r ⟨⟨n - 1, by omega⟩, ∅⟩) :
    n - 1 ≤ r := by
  rcases hwin with ⟨σ⟩
  have hlb : ((completeDAG n).preds ⟨n - 1, by omega⟩ \ ∅).card ≤ r := rounds_ge_missing_preds σ
  have hcard : ((completeDAG n).preds ⟨n - 1, by omega⟩ \ ∅).card = n - 1 := by
    rw [Finset.sdiff_empty]
    let f : Fin (n - 1) → Fin n := fun u => ⟨u.val, by omega⟩
    have hbij : (completeDAG n).preds ⟨n - 1, by omega⟩ =
        (Finset.univ : Finset (Fin (n - 1))).image f := by
      ext x
      simp only [completeDAG, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
      · rintro ⟨u, rfl⟩; exact u.isLt
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  omega

/-- Exact tightness of `completeDAG_pebbleGame_lower_bound`: Pebbler can win `completeDAG n`
from any challenge `c` in `n - 1` rounds (by pebbling vertices `0, 1, ..., n - 2` in order). -/
theorem completeDAG_pebbleGame_tight {n : ℕ} (hn : 1 ≤ n) :
    PebblerWins (completeDAG n) (n - 1) := by
  intro c
  let L : List (Fin n) := (List.finRange (n - 1)).map fun i => ⟨i.val, by omega⟩
  have hLlen : L.length = n - 1 := by simp [L]
  have hStay : (⟨c, ∅ ∪ L.toFinset⟩ : PebbleGameState n).isWon (completeDAG n) := by
    intro u hu
    have hlt : u.val < c.val := (Finset.mem_filter.mp hu).2
    have hult : u.val < n - 1 := by omega
    rw [Finset.empty_union, List.mem_toFinset]
    exact List.mem_map.mpr ⟨⟨u.val, hult⟩, List.mem_finRange _, Fin.ext rfl⟩
  have hJump : ∀ (i : ℕ) (hi : i < L.length),
      (⟨L[i], ∅ ∪ (L.take i).toFinset⟩ : PebbleGameState n).isWon (completeDAG n) := by
    intro i hi u hu
    have hLi : L[i].val = i := by simp [L]
    have hlt : u.val < i := by
      have h : u.val < L[i].val := (Finset.mem_filter.mp hu).2
      omega
    rw [Finset.empty_union, List.mem_toFinset]
    refine List.mem_iff_getElem.mpr ⟨u.val, by simp [List.length_take]; omega, ?_⟩
    simp [L]
  have hR : L.length + max 0 0 = n - 1 := by omega
  exact ⟨hR ▸ PebblerStrategy.pebbleListPrefix (completeDAG n) 0 0 c L ∅ (.done hStay)
    (fun i hi => .done (hJump i hi))⟩

/-- **Sharpness Theorem 2 (Block-Size `b = 1` Address-Overhead Barrier):**
If the pebble game is played directly on an unblocked `T`-vertex computation DAG (`b = 1`),
identifying one vertex takes `natBitWidth T = Nat.log 2 T + 1` address bits. Hence for ANY
`T ≥ 2`, `c ≥ 1`, and `R ≥ c * (T / Nat.log 2 T + 1)` rounds, the address-bit overhead alone
satisfies `c * T < R * natBitWidth T` (zero speedup over `DTIME(T)`!), proving why block-respecting
compression (`b = Θ(log T)`) is mathematically essential to achieve `O(T / log T)`. -/
theorem blockSize_one_no_speedup {T c R : ℕ} (hT : 2 ≤ T) (hR : c * (T / Nat.log 2 T + 1) ≤ R) :
    c * T < R * natBitWidth T ∨ c = 0 := by
  by_cases hc : c = 0
  · exact Or.inr hc
  · left
    have hLpos : 0 < Nat.log 2 T := by
      have h1 : 1 ≤ Nat.log 2 T := Nat.le_log_of_pow_le (by omega) (show 2 ^ 1 ≤ T by omega)
      omega
    have hdiv : T < (T / Nat.log 2 T + 1) * Nat.log 2 T := by
      have hdm := Nat.div_add_mod T (Nat.log 2 T)
      have hmod := Nat.mod_lt T hLpos
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (T / Nat.log 2 T)]
      omega
    have hwid : Nat.log 2 T < natBitWidth T := by
      unfold natBitWidth
      have hmax : max 1 T = T := by omega
      rw [hmax]; omega
    have hstep1 : c * T < c * ((T / Nat.log 2 T + 1) * Nat.log 2 T) :=
      Nat.mul_lt_mul_of_pos_left hdiv (by omega)
    have hstep2 : c * ((T / Nat.log 2 T + 1) * Nat.log 2 T) ≤ R * natBitWidth T := by
      calc c * ((T / Nat.log 2 T + 1) * Nat.log 2 T)
          = (c * (T / Nat.log 2 T + 1)) * Nat.log 2 T := by ring
        _ ≤ R * natBitWidth T := Nat.mul_le_mul hR (Nat.le_of_lt hwid)
    exact Nat.lt_of_lt_of_le hstep1 hstep2

/-- Executable binary-search Pebbler strategy for `chainDAG n`: finds the highest pebbled vertex
below `s.challenge` and pebbles the midpoint of the remaining unpebbled predecessor interval. -/
def binarySearchChainStrategy (n : ℕ) (hn : 0 < n) : ExecPebblerStrategy n :=
  fun _ s =>
    let below := s.pebbled.filter fun u => u.val < s.challenge.val
    let lo : ℕ := if h : below.Nonempty then (below.max' h).val + 1 else 0
    let mid : ℕ := (lo + s.challenge.val - 1) / 2
    if hm : mid < n then ⟨mid, hm⟩ else ⟨0, hn⟩

/-- **Kernel-Checked Witness 1 (`N = 4`):** `binarySearchChainStrategy` wins `chainDAG 4` from
sink `3` against all Challenger responses in `2` rounds (`2 < 3 = N - 1`), verified by `decide`. -/
theorem witness_chain4_decide :
    checkExecStrategy (chainDAG 4) (binarySearchChainStrategy 4 (by omega)) 2
      ⟨⟨3, by omega⟩, ∅⟩ = true := by
  decide

/-- Constructive `PebblerStrategy` on `chainDAG 4` in `2` rounds extracted from `witness_chain4_decide`. -/
def witness_chain4_strategy : PebblerStrategy (chainDAG 4) 2 ⟨⟨3, by omega⟩, ∅⟩ :=
  pebblerStrategyOfCheck (chainDAG 4) (binarySearchChainStrategy 4 (by omega)) 2
    ⟨⟨3, by omega⟩, ∅⟩ witness_chain4_decide

/-- **Kernel-Checked Witness 2 (`N = 8`):** `binarySearchChainStrategy` wins `chainDAG 8` from
sink `7` against all `2^3 = 8` Challenger branches in `3` rounds (`3 < 7 = N - 1`), verified by
`decide`. -/
theorem witness_chain8_decide :
    checkExecStrategy (chainDAG 8) (binarySearchChainStrategy 8 (by omega)) 3
      ⟨⟨7, by omega⟩, ∅⟩ = true := by
  decide

/-- Constructive `PebblerStrategy` on `chainDAG 8` in `3` rounds extracted from `witness_chain8_decide`. -/
def witness_chain8_strategy : PebblerStrategy (chainDAG 8) 3 ⟨⟨7, by omega⟩, ∅⟩ :=
  pebblerStrategyOfCheck (chainDAG 8) (binarySearchChainStrategy 8 (by omega)) 3
    ⟨⟨7, by omega⟩, ∅⟩ witness_chain8_decide

/-- **Kernel-Checked Witness 3 (`N = 16`):** `binarySearchChainStrategy` wins `chainDAG 16` from
sink `15` against all `2^4 = 16` Challenger branches in `4` rounds (`4 < 15 = N - 1`), verified by
`decide`. -/
theorem witness_chain16_decide :
    checkExecStrategy (chainDAG 16) (binarySearchChainStrategy 16 (by omega)) 4
      ⟨⟨15, by omega⟩, ∅⟩ = true := by
  decide

/-- Constructive `PebblerStrategy` on `chainDAG 16` in `4` rounds extracted from `witness_chain16_decide`. -/
def witness_chain16_strategy : PebblerStrategy (chainDAG 16) 4 ⟨⟨15, by omega⟩, ∅⟩ :=
  pebblerStrategyOfCheck (chainDAG 16) (binarySearchChainStrategy 16 (by omega)) 4
    ⟨⟨15, by omega⟩, ∅⟩ witness_chain16_decide

/-- In-degree-`2` skip-chain (Fibonacci) computation DAG on `Fin n`: vertex `v` depends on `v - 1`
(when `v ≥ 1`) and `v - 2` (when `v ≥ 2`). -/
def skipDAG (n : ℕ) : CompDAG n 2 where
  preds v :=
    (if h1 : 1 ≤ v.val then ({Fin.mk (v.val - 1) (by omega)} : Finset (Fin n)) else ∅) ∪
    (if h2 : 2 ≤ v.val then ({Fin.mk (v.val - 2) (by omega)} : Finset (Fin n)) else ∅)
  acyclic v u hu := by
    simp only [Finset.mem_union] at hu
    rcases hu with h1 | h2
    · split_ifs at h1 with hv
      · rw [Finset.mem_singleton] at h1; subst h1; simp only; omega
      · simp at h1
    · split_ifs at h2 with hv
      · rw [Finset.mem_singleton] at h2; subst h2; simp only; omega
      · simp at h2
  indeg_le v := by
    have h1 : (if h1 : 1 ≤ v.val then
        ({Fin.mk (v.val - 1) (by omega)} : Finset (Fin n)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if h2 : 2 ≤ v.val then
        ({Fin.mk (v.val - 2) (by omega)} : Finset (Fin n)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)

/-- Executable cut-pair Pebbler strategy for `skipDAG 8`: pebbles a cut pair `{3, 4}` to bisect
the in-degree-`2` DAG, then sweeps the remaining `≤ 3`-vertex half in topological order. -/
def skip8Strategy : ExecPebblerStrategy 8 := fun _ s =>
  if s.challenge.val = 7 then
    if (⟨3, by omega⟩ : Fin 8) ∉ s.pebbled then ⟨3, by omega⟩
    else if (⟨4, by omega⟩ : Fin 8) ∉ s.pebbled then ⟨4, by omega⟩
    else if (⟨5, by omega⟩ : Fin 8) ∉ s.pebbled then ⟨5, by omega⟩
    else ⟨6, by omega⟩
  else if s.challenge.val = 4 then
    if (⟨2, by omega⟩ : Fin 8) ∉ s.pebbled then ⟨2, by omega⟩
    else ⟨3, by omega⟩
  else if (⟨0, by omega⟩ : Fin 8) ∉ s.pebbled then ⟨0, by omega⟩
  else if (⟨1, by omega⟩ : Fin 8) ∉ s.pebbled then ⟨1, by omega⟩
  else ⟨2, by omega⟩

/-- **Kernel-Checked Witness 4 (In-Degree-`2` `skipDAG 8` in `5` Rounds):**
`skip8Strategy` wins the in-degree-`2` Fibonacci DAG `skipDAG 8` from sink `7` against all `2^5`
Challenger branches in `5` rounds (strictly beating `K_8`'s lower bound `7`), verified by `decide`. -/
theorem witness_skip8_decide :
    checkExecStrategy (skipDAG 8) skip8Strategy 5 ⟨⟨7, by omega⟩, ∅⟩ = true := by
  decide

/-- Constructive `PebblerStrategy` on `skipDAG 8` in `5` rounds extracted from `witness_skip8_decide`. -/
def witness_skip8_strategy : PebblerStrategy (skipDAG 8) 5 ⟨⟨7, by omega⟩, ∅⟩ :=
  pebblerStrategyOfCheck (skipDAG 8) skip8Strategy 5 ⟨⟨7, by omega⟩, ∅⟩ witness_skip8_decide

end PNP.DT85AltSpeedupAndSharpnessTheorem
