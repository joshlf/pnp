/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PippengerFischerBlockShiftSimulation

/-!
# `TIME(T) ⊆ SIZE(O(T log T))` (Pippenger–Fischer 1979, Part III)

This module composes the two earlier parts of the formalization of Nicholas Pippenger and
Michael J. Fischer, *Relations Among Complexity Measures*, J. ACM **26**(2):361–381 (1979),
`doi:10.1145/322123.322138`:

* `PNP.PippengerFischerObliviousTMCore` compiles any oblivious cell program of length `L` into a
  well-formed Boolean circuit with `O(L)` gates (`compileOCP_spec`);
* `PNP.PippengerFischerBlockShiftSimulation` simulates any `k`-tape Turing machine for `T` steps
  by an oblivious cell program of length `≤ (103 k + 2) · T · (⌊log₂ T⌋ + 1)` (`pfProg`).

1. **Section 1 (oblivious simulation):** `pippenger_fischer_oblivious_program_sim` packages the
   simulation: the program depends only on the machine and `T` (never on the input), its length
   is `O(T log T)`, and it tracks the machine state on every input.
2. **Section 2 (circuits):** `pippenger_fischer_time_to_circuit_size` proves that the acceptance
   bit of any `k`-tape machine after `T` steps is computed, on all inputs of any fixed length, by
   a well-formed circuit with at most `C(M) · (T · (⌊log₂ T⌋ + 1) + 1)` gates, where `C(M)`
   depends only on `k`, `|Q|`, and `|Γ|`. The family form `pippenger_fischer_time_family`
   restates this for a time bound `T(n)`.
3. **Section 3 (comparison):** `tlogt_lt_sq` shows `T · (⌊log₂ T⌋ + 1) < T²` for `T ≥ 3`, the
   quantitative gap to the quadratic size of the classical tableau construction.
4. **Section 4 (converse):** every oracle-free evaluation of a circuit with `G` gates is an
   oblivious cell program of length `G` (`circProg_correct`), so circuit size and oblivious
   program length agree up to constant factors (`circuit_oblivious_roundtrip`).
-/

namespace PNP.PippengerFischerTLogTCircuitTheorem

open PNP.OracleCircuit
open PNP.PippengerFischerObliviousTMCore
open PNP.PippengerFischerObliviousTMCore.MultiTapeTM
open PNP.PippengerFischerBlockShiftSimulation

variable {k : ℕ} {Q Γ : Type}

/-! ## Section 1: The Oblivious `O(T log T)` Simulation -/

/-- **Pippenger–Fischer oblivious simulation.** For every `k`-tape machine and every `T` there is
an oblivious cell program (fixed addresses, fixed instruction sequence, depending only on `M` and
`T`) with at most `(103 k + 2) · T · (⌊log₂ T⌋ + 1)` instructions whose state register holds the
machine state after `T` steps, on every input word. -/
theorem pippenger_fischer_oblivious_program_sim (M : MultiTapeTM k Q Γ) (T : ℕ) :
    ∃ P : List (PInstr k Q Γ), P.length ≤ (103 * k + 2) * T * (Nat.log 2 T + 1) ∧
      ∀ x : Word, (runProg P (initMem (pfInit M x.length) x) .st).1 = (M.run x T).state :=
  ⟨pfProg M T, pfProg_length_le M T, pfProg_correct M T⟩

/-! ## Section 2: `TIME(T) ⊆ SIZE(O(T log T))` -/

/-- The gate constant `C(M)` of the time-to-size theorem; it depends only on `k`, `|Q|`, `|Γ|`. -/
def pfCircuitConst (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] : ℕ :=
  ocpConst (Fintype.card (PCell Q Γ)) (k + 6) * (103 * k + 2)

/-- **Pippenger–Fischer time-to-size theorem.** For every `k`-tape machine `M`, input length `n`,
and step count `T`, a well-formed `n`-input circuit with at most
`pfCircuitConst k Q Γ · (T · (⌊log₂ T⌋ + 1) + 1)` gates computes the acceptance bit of `M` after
`T` steps on every input of length `n`. -/
theorem pippenger_fischer_time_to_circuit_size [Fintype Q] [DecidableEq Q] [Fintype Γ]
    [DecidableEq Γ] (M : MultiTapeTM k Q Γ) (n T : ℕ) :
    ∃ C : Circuit, C.WellFormed ∧ C.varCount = n ∧
      C.gates.length ≤ pfCircuitConst k Q Γ * (T * (Nat.log 2 T + 1) + 1) ∧
      ∀ (Or : Word → Bool) (x : Word), x.length = n → evaluate Or C x = M.accepts x T := by
  obtain ⟨hwf, hvc, hsz, hev⟩ := compileOCP_spec n (pfInit M n) (pfInit_valid M n) (pfProg M T)
    PAddr.st (fun c => M.accept c.1)
  refine ⟨_, hwf, hvc, ?_, fun Or x hx => ?_⟩
  · refine hsz.trans ?_
    have hl := pfProg_length_le M T
    unfold pfCircuitConst
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have : (103 * k + 2) * T * (Nat.log 2 T + 1) + 1 ≤
        (103 * k + 2) * (T * (Nat.log 2 T + 1) + 1) := by nlinarith
    omega
  · rw [hev, accepts]
    have := pfProg_correct M T x
    rw [hx] at this
    rw [this]

/-- **Family form.** A language decided by a `k`-tape machine that runs exactly `T(n)` steps on
inputs of length `n` has circuits of size `O(T(n) log T(n))` at every input length. -/
theorem pippenger_fischer_time_family [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : MultiTapeTM k Q Γ) (T : ℕ → ℕ) (L : Word → Bool)
    (hL : ∀ x, L x = M.accepts x (T x.length)) (n : ℕ) :
    ∃ C : Circuit, C.WellFormed ∧ C.varCount = n ∧
      C.gates.length ≤ pfCircuitConst k Q Γ * (T n * (Nat.log 2 (T n) + 1) + 1) ∧
      ∀ (Or : Word → Bool) (x : Word), x.length = n → evaluate Or C x = L x := by
  obtain ⟨C, h1, h2, h3, h4⟩ := pippenger_fischer_time_to_circuit_size M n (T n)
  exact ⟨C, h1, h2, h3, fun Or x hx => by rw [h4 Or x hx, hL, hx]⟩

/-! ## Section 3: Comparison with the Quadratic Tableau Bound -/

/-- `T < 2^(T - 1)` for `T ≥ 3`. -/
theorem lt_two_pow_pred : ∀ T, 3 ≤ T → T < 2 ^ (T - 1)
  | 0, h | 1, h | 2, h => absurd h (by omega)
  | 3, _ => by norm_num
  | T + 4, _ => by
      have ih := lt_two_pow_pred (T + 3) (by omega)
      rw [show T + 4 - 1 = (T + 3 - 1) + 1 by omega, pow_succ]
      omega

/-- **`T log T` beats `T²`.** For `T ≥ 3`, `T · (⌊log₂ T⌋ + 1) < T · T`: the Pippenger–Fischer gate
count is strictly below the quadratic size of the naive tableau simulation. -/
theorem tlogt_lt_sq (T : ℕ) (hT : 3 ≤ T) : T * (Nat.log 2 T + 1) < T * T := by
  have hlog : Nat.log 2 T < T - 1 := Nat.log_lt_of_lt_pow (by omega) (lt_two_pow_pred T hT)
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-! ## Section 4: Converse — Circuits Are Oblivious Programs -/

/-- Addresses of the program evaluating a circuit: input bits and wires. -/
inductive CAddr where
  -- Input bit `i`.
  | inp (i : ℕ)
  -- Wire `p` of the circuit.
  | wire (p : ℕ)
  deriving DecidableEq

/-- Initial memory: input bits from the input word, all wires `false`. -/
def cInit : CAddr → InitVal Bool
  | .inp i => .bit i id
  | .wire _ => .const false

/-- The instruction evaluating gate `g` placed at position `p` (oracle gates evaluate to `false`,
as under the empty oracle). -/
def gateInstr (p : ℕ) : Gate → Instr CAddr Bool 2
  | .falsum => ⟨.wire p, fun _ => .wire p, fun _ => false⟩
  | .verum => ⟨.wire p, fun _ => .wire p, fun _ => true⟩
  | .input i => ⟨.wire p, fun _ => .inp i, fun v => v 0⟩
  | .neg a => ⟨.wire p, fun _ => .wire a, fun v => !v 0⟩
  | .conj a b => ⟨.wire p, fun i => if i.val = 0 then .wire a else .wire b, fun v => v 0 && v 1⟩
  | .oracle _ => ⟨.wire p, fun _ => .wire p, fun _ => false⟩

/-- The oblivious program evaluating a gate list placed from position `p`. -/
def circProg : ℕ → List Gate → List (Instr CAddr Bool 2)
  | _, [] => []
  | p, g :: gs => gateInstr p g :: circProg (p + 1) gs

/-- One instruction per gate. -/
theorem circProg_length : ∀ (p : ℕ) (gs : List Gate), (circProg p gs).length = gs.length
  | _, [] => rfl
  | p, g :: gs => by simp [circProg, circProg_length (p + 1) gs]

/-- Evaluation invariant: memory wires agree with the wire-value history. -/
theorem circProg_sim (z : Word) : ∀ (gs : List Gate) (vs : List Bool) (m : CAddr → Bool),
    (∀ i, m (.inp i) = lookup z i) → (∀ q, m (.wire q) = lookup vs q) →
      (∀ q, runProg (circProg vs.length gs) m (.wire q) =
        lookup (evalGates (fun _ => false) z gs vs) q) ∧
      ∀ i, runProg (circProg vs.length gs) m (.inp i) = lookup z i
  | [], vs, m, hi, hw => ⟨hw, hi⟩
  | g :: gs, vs, m, hi, hw => by
      set b := g.eval (fun _ => false) z vs with hb
      have hval : (gateInstr vs.length g).val m = b := by
        cases g <;> simp [gateInstr, Instr.val, hb, Gate.eval, hi, hw]
      have hdst : (gateInstr vs.length g).dst = .wire vs.length := by cases g <;> rfl
      have hi' : ∀ i, (gateInstr vs.length g).exec m (.inp i) = lookup z i := by
        intro i; simp only [Instr.exec, hdst]; rw [Function.update_of_ne (by simp)]; exact hi i
      have hw' : ∀ q, (gateInstr vs.length g).exec m (.wire q) = lookup (vs ++ [b]) q := by
        intro q
        simp only [Instr.exec, hdst]
        rcases Nat.lt_trichotomy q vs.length with hq | rfl | hq
        · rw [Function.update_of_ne (by simp; omega), lookup_append_left _ _ _ hq, hw]
        · rw [Function.update_self, hval, (wireIs_last vs b).2]
        · rw [Function.update_of_ne (by simp; omega), hw]
          simp [lookup, List.getElem?_eq_none (by omega : vs.length ≤ q),
            List.getElem?_eq_none (by simp; omega : (vs ++ [b]).length ≤ q)]
      have ih := circProg_sim z gs (vs ++ [b]) _ hi' hw'
      rw [List.length_append, List.length_singleton] at ih
      exact ih

/-- **Circuits are oblivious programs.** Evaluating a circuit (with every oracle query answered
`false`) is exactly running the oblivious program `circProg 0 C.gates`, which has one instruction
per gate. -/
theorem circProg_correct (C : Circuit) (z : Word) :
    runProg (circProg 0 C.gates) (initMem cInit z) (.wire C.output) =
      evaluate (fun _ => false) C z := by
  have := (circProg_sim z C.gates [] (initMem cInit z) (fun i => rfl) (fun q => by
    simp [initMem, cInit, InitVal.eval, lookup])).1 C.output
  simpa [evaluate] using this

/-- **Round trip.** Every circuit with `G` gates is evaluated (with oracle queries answered
`false`) by an oblivious cell program with exactly `G` instructions; together with
`compileOCP_spec`, circuit size and oblivious program length agree up to constant factors. -/
theorem circuit_oblivious_roundtrip (C : Circuit) :
    ∃ P : List (Instr CAddr Bool 2), P.length = C.gates.length ∧
      ∀ z : Word, runProg P (initMem cInit z) (.wire C.output) = evaluate (fun _ => false) C z :=
  ⟨circProg 0 C.gates, circProg_length 0 C.gates, circProg_correct C⟩

end PNP.PippengerFischerTLogTCircuitTheorem
