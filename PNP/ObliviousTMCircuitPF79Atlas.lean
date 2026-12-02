/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PippengerFischerTLogTCircuitTheorem
import PNP.ConstructiveKarpLipton

/-!
# Oblivious Computation and Circuit Size: Pippenger–Fischer 1979 Atlas (Part IV)

This module collects the results of the formalization of Nicholas Pippenger and Michael J.
Fischer, *Relations Among Complexity Measures*, J. ACM **26**(2):361–381 (1979),
`doi:10.1145/322123.322138`, and connects them to the non-uniform circuit class `P/poly` of
`PNP.ConstructiveKarpLipton` (`InPPoly`, measured in encoded circuit bit-length).

1. **Section 1 (oracle-free circuits):** `purify` replaces oracle gates by `falsum`, preserving
   well-formedness, gate count, and pure evaluation (`evalPure`). For oracle-free well-formed
   circuits the binary encoding has length at most `4 · (n + G + 1)^2` (`encode_length_le`).
2. **Section 2 (`P ⊆ P/poly` for multi-tape machines):** `multitape_polytime_in_ppoly` shows
   that every language decided by a `k`-tape Turing machine running exactly `T(n) ≤ c (n+1)^e`
   steps lies in `InPPoly`, via the `O(T log T)` circuits of
   `PNP.PippengerFischerTLogTCircuitTheorem`.
3. **Section 3 (atlas):** `pippenger_fischer_atlas` bundles the five pillars: the linear-size
   compiler for oblivious machines, the oblivious `O(T log T)` simulation, the time-to-size
   theorem, the comparison with `T²`, and the circuit-to-oblivious-program converse.
-/

namespace PNP.ObliviousTMCircuitPF79Atlas

open PNP.OracleCircuit
open PNP.PippengerFischerObliviousTMCore
open PNP.PippengerFischerObliviousTMCore.MultiTapeTM
open PNP.PippengerFischerBlockShiftSimulation
open PNP.PippengerFischerTLogTCircuitTheorem
open PNP.ConstructiveKarpLipton

/-! ## Section 1: Oracle-Free Circuits and Their Encoding Length -/

/-- Replace oracle gates by `falsum` (they evaluate to `false` under the empty oracle anyway). -/
def purify : Gate → Gate
  | .oracle _ => .falsum
  | g => g

/-- Purify every gate of a circuit. -/
def purifyC (C : Circuit) : Circuit := ⟨C.varCount, C.gates.map purify, C.output⟩

/-- Purification preserves single-gate evaluation under the empty oracle. -/
theorem purify_eval (z vs : List Bool) (g : Gate) :
    (purify g).eval emptyOracle z vs = g.eval emptyOracle z vs := by
  cases g <;> rfl

/-- Purification preserves evaluation of gate lists under the empty oracle. -/
theorem purify_evalGates (z : List Bool) :
    ∀ (gs : List Gate) (vs : List Bool),
      evalGates emptyOracle z (gs.map purify) vs = evalGates emptyOracle z gs vs
  | [], _ => rfl
  | g :: gs, vs => by
      simp only [List.map_cons, evalGates, purify_eval]
      exact purify_evalGates z gs _

/-- Purification preserves pure evaluation. -/
theorem evalPure_purifyC (C : Circuit) (z : OracleCircuit.Word) : evalPure (purifyC C) z = evalPure C z := by
  simp only [evalPure, evaluate, purifyC, purify_evalGates]

/-- Purification preserves well-formedness. -/
theorem purifyC_wellFormed (C : Circuit) (h : C.WellFormed) : (purifyC C).WellFormed := by
  refine ⟨by simpa [purifyC] using h.1, fun i => ?_⟩
  have hi : i.val < C.gates.length := by simpa [purifyC] using i.isLt
  have := h.2 ⟨i.val, hi⟩
  simp only [purifyC, List.getElem_map]
  cases hg : C.gates[i.val] <;> simp_all [purify, Gate.valid]

/-- Purified circuits contain no oracle gate. -/
theorem purifyC_pure (C : Circuit) : ∀ g ∈ (purifyC C).gates, ∀ l, g ≠ .oracle l := by
  intro g hg l
  simp only [purifyC, List.mem_map] at hg
  obtain ⟨g', _, rfl⟩ := hg
  cases g' <;> simp [purify]

/-- A valid non-oracle gate at position `p` encodes in at most `2 (n + p) + 5` bits. -/
theorem encodeGate_length_le (n p : ℕ) (g : Gate) (hv : g.valid n p = true)
    (hpure : ∀ l, g ≠ .oracle l) : (encodeGate g).length ≤ 2 * (n + p) + 5 := by
  cases g with
  | falsum => simp [encodeGate]
  | verum => simp [encodeGate]
  | input i => simp [Gate.valid] at hv; simp [encodeGate, unary]; omega
  | neg i => simp [Gate.valid] at hv; simp [encodeGate, unary]; omega
  | conj i j => simp [Gate.valid] at hv; simp [encodeGate, unary]; omega
  | oracle l => exact absurd rfl (hpure l)

/-- **Encoding length of oracle-free circuits.** -/
theorem encode_length_le (C : Circuit) (hC : C.WellFormed)
    (hpure : ∀ g ∈ C.gates, ∀ l, g ≠ .oracle l) :
    (encode C).length ≤ 4 * (C.varCount + C.gates.length + 1) ^ 2 := by
  have hgates : (encodeGates C.gates).length ≤
      C.gates.length * (2 * (C.varCount + C.gates.length) + 5) := by
    unfold encodeGates
    rw [List.length_flatMap]
    have hb : ∀ x ∈ C.gates.map (fun g => (encodeGate g).length),
        x ≤ 2 * (C.varCount + C.gates.length) + 5 := by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨g, hg, rfl⟩ := hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
      have h1 := encodeGate_length_le C.varCount i _ (hC.2 ⟨i, hi⟩) (hpure _ hg)
      have h2 : 2 * (C.varCount + i) + 5 ≤ 2 * (C.varCount + C.gates.length) + 5 := by omega
      exact le_trans h1 h2
    have := List.sum_le_length_nsmul _ _ hb
    simpa using this
  have hout : C.output < C.gates.length := hC.1
  simp only [encode, List.length_append, unary, List.length_replicate, List.length_cons,
    List.length_nil]
  nlinarith

/-! ## Section 2: Polynomial-Time Multi-Tape Machines Have Polynomial-Size Circuits -/

/-- Arithmetic helper: `Nat.log 2 T ≤ T`. -/
theorem log_le_self (T : ℕ) : Nat.log 2 T ≤ T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · exact (Nat.log_lt_of_lt_pow (by omega) (Nat.lt_two_pow_self)).le

/-- **`P ⊆ P/poly` for multi-tape machines, via Pippenger–Fischer circuits.** If a `k`-tape
machine decides `L` by running exactly `T(n) ≤ c (n + 1)^e` steps on inputs of length `n`, then
`L ∈ InPPoly`. -/
theorem multitape_polytime_in_ppoly {k : ℕ} {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ]
    [DecidableEq Γ] (M : MultiTapeTM k Q Γ) (T : ℕ → ℕ) (L : OracleCircuit.Word → Bool) (c e : ℕ)
    (hT : ∀ n, T n ≤ c * (n + 1) ^ e) (hL : ∀ x, L x = M.accepts x (T x.length)) : InPPoly L := by
  set K := pfCircuitConst k Q Γ
  refine ⟨4 * (3 * K + 1) ^ 2 * (c + 1) ^ 4, 4 * e + 2, fun n => ?_⟩
  obtain ⟨C, hwf, hvc, hsz, hev⟩ := pippenger_fischer_time_family M T L hL n
  refine ⟨purifyC C, ?_, purifyC_wellFormed C hwf, by simpa [purifyC] using hvc, fun z hz => ?_⟩
  · have henc : (encode (purifyC C)).length ≤ 4 * (n + C.gates.length + 1) ^ 2 := by
      have := encode_length_le (purifyC C) (purifyC_wellFormed C hwf) (purifyC_pure C)
      simpa [purifyC, hvc] using this
    obtain ⟨A, hAdef⟩ : ∃ A, A = (c + 1) * (n + 1) ^ e := ⟨_, rfl⟩
    have hNe : 1 ≤ (n + 1) ^ e := Nat.one_le_pow _ _ (by omega)
    have hA : 1 ≤ A := by rw [hAdef]; nlinarith
    have hTA : T n ≤ A := by
      rw [hAdef]; exact le_trans (hT n) (Nat.mul_le_mul_right _ (Nat.le_succ c))
    have hlog := log_le_self (T n)
    have hmul : T n * (Nat.log 2 (T n) + 1) ≤ A * (A + 1) := Nat.mul_le_mul hTA (by omega)
    have hAA : A ≤ A * A := Nat.le_mul_of_pos_left A (by omega)
    have h1 : T n * (Nat.log 2 (T n) + 1) + 1 ≤ 3 * (A * A) := by
      have : A * (A + 1) = A * A + A := by ring
      omega
    have hG : C.gates.length ≤ 3 * K * (A * A) := by
      calc C.gates.length ≤ K * (T n * (Nat.log 2 (T n) + 1) + 1) := hsz
        _ ≤ K * (3 * (A * A)) := Nat.mul_le_mul_left _ h1
        _ = 3 * K * (A * A) := by ring
    have hX : n + 1 ≤ (n + 1) * (A * A) := Nat.le_mul_of_pos_right _ (by nlinarith)
    have hY : 3 * K * (A * A) ≤ 3 * K * (A * A) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hsum : n + C.gates.length + 1 ≤ (3 * K + 1) * (A * A) * (n + 1) := by
      have : (3 * K + 1) * (A * A) * (n + 1) = (n + 1) * (A * A) + 3 * K * (A * A) * (n + 1) := by
        ring
      omega
    have hpow : ((3 * K + 1) * (A * A) * (n + 1)) ^ 2 =
        (3 * K + 1) ^ 2 * (c + 1) ^ 4 * (n + 1) ^ (4 * e + 2) := by
      rw [hAdef]; ring
    calc (encode (purifyC C)).length ≤ 4 * (n + C.gates.length + 1) ^ 2 := henc
      _ ≤ 4 * ((3 * K + 1) * (A * A) * (n + 1)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum 2)
      _ = 4 * (3 * K + 1) ^ 2 * (c + 1) ^ 4 * (n + 1) ^ (4 * e + 2) := by rw [hpow]; ring
  · rw [evalPure_purifyC]
    exact hev emptyOracle z hz

/-! ## Section 3: The Atlas -/

/-- **Pippenger–Fischer 1979 atlas.** For every `k`-tape machine `M` with finite state set and
alphabet:
1. if `M` is oblivious on length-`n` inputs, `S` steps compile into `O(S)` gates;
2. `T` steps are simulated by an input-independent cell program of length `O(T log T)`;
3. `T` steps compile into a well-formed circuit with `O(T log T)` gates;
4. `T log T < T²` for `T ≥ 3`;
5. conversely, every circuit is an oblivious program with one instruction per gate. -/
theorem pippenger_fischer_atlas {k : ℕ} {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ]
    [DecidableEq Γ] (M : MultiTapeTM k Q Γ) :
    (∀ n S pos, M.IsOblivious n pos → ∃ C : Circuit, C.WellFormed ∧ C.varCount = n ∧
      C.gates.length ≤ tmCircuitConst k (Fintype.card Q) (Fintype.card Γ) * (S + 1) ∧
      ∀ (Or : OracleCircuit.Word → Bool) (x : OracleCircuit.Word), x.length = n → evaluate Or C x = M.accepts x S) ∧
    (∀ T, ∃ P : List (PInstr k Q Γ), P.length ≤ (103 * k + 2) * T * (Nat.log 2 T + 1) ∧
      ∀ x : OracleCircuit.Word, (runProg P (initMem (pfInit M x.length) x) .st).1 = (M.run x T).state) ∧
    (∀ n T, ∃ C : Circuit, C.WellFormed ∧ C.varCount = n ∧
      C.gates.length ≤ pfCircuitConst k Q Γ * (T * (Nat.log 2 T + 1) + 1) ∧
      ∀ (Or : OracleCircuit.Word → Bool) (x : OracleCircuit.Word), x.length = n → evaluate Or C x = M.accepts x T) ∧
    (∀ T, 3 ≤ T → T * (Nat.log 2 T + 1) < T * T) ∧
    (∀ C : Circuit, ∃ P : List (Instr CAddr Bool 2), P.length = C.gates.length ∧
      ∀ z : OracleCircuit.Word, runProg P (initMem cInit z) (.wire C.output) = evaluate (fun _ => false) C z) :=
  ⟨fun n S pos h => obliviousTM_to_linear_size_circuit M n S pos h,
    pippenger_fischer_oblivious_program_sim M,
    pippenger_fischer_time_to_circuit_size M,
    tlogt_lt_sq,
    fun C => circuit_oblivious_roundtrip C⟩

end PNP.ObliviousTMCircuitPF79Atlas
