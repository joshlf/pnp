/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.MW18EasyWitnessForNPAndNQPCore
import PNP.MW18NQPNotInACC0AndCircuitSATCore

/-!
# Murray–Williams (`2018`/`2020`) Sharpness, Hierarchy Scale Jumps, and Executable Witnesses

This module is the third of four modules formalizing Cody D. Murray and R. Ryan Williams,
*Circuit Lower Bounds for Nondeterministic Quasi-polytime from an Easy Witness Lemma for NP*,
*SIAM Journal on Computing* **49**(5):STOC18-300–STOC18-322, 2020
(`doi:10.1137/18m1195887`; STOC '18, pp. 890–901, `doi:10.1145/3188745.3188910`).

It proves sharpness and scale-separation theorems quantifying both the `NEXP → NQP` leap achieved
by Murray–Williams and the exact necessity of super-quasipolynomial `CAPP` savings, followed by
four executable `decide`-verified finite witnesses:

1. **Exact Scale Jump (`NP ⊆ NQP ⊆ NEXP` & Strict Hierarchy Chain, `Section 1`):**
   - Proves `np_subset_nqp_subset_nexp` (`NP ⊆ NQP ⊆ NEXP`),
     `strict_quasipoly_hierarchy_chain` (`NTIME(2^{(log n)^c}) ⊊ NTIME(2^{(log n)^{c+1}}) ⊊ NEXP`
     given `NTimeHierarchyGap` witnesses), and quantitative super-polynomial separation theorems
     `quasipoly_pow_lt_exp_eventually` (`(quasipolyBound c n) ^ r < expBound 1 n` eventually) and
     `poly_lt_quasipoly_eventually` (`polyBound c k n < quasipolyBound 2 n` eventually).
2. **Sharpness of Non-Trivial `CAPP` Savings & Error Margins (`Section 2`):**
   - Proves `brute_force_capp_fails_quasipoly_savings`: brute-force `2^m` evaluation fails
     `BeatsBruteForceQuasipoly` for every exponent `w`.
   - Proves `poly_savings_insufficient_for_quasipoly_gap`: even polynomial savings
     `2^m / (m + 1)^k` fail `BeatsBruteForceQuasipoly` at `w = 2` (showing super-polynomial /
     quasi-polynomial savings are genuinely required at the `NQP` scale!).
   - Proves `zero_speedup_no_hierarchy_contradiction` (`NTimeHierarchyGap T T → False`),
     confirming that recovering only `NTIME(T) ⊆ NTIME(T)` yields no Žák contradiction.
   - Proves `capp_errDenom_four_not_strict`: additive error `1/4` (`errDenom = 4`) is sharp and
     cannot strictly separate tautologies (`1`) from half-density circuits (`1/2`) at threshold
     `3/4`, whereas `errDenom ≥ 5` succeeds (`nontrivialCAPP_decides_gapSAT`).
3. **Executable `decide` Witnesses (`Section 3`, `≥ 4` `decide`-checked theorems):**
   - **Witness 1 (`witness1_circuit_compression_decide`):** Explicit `2`-gate `B2Circuit`
     computing a `4`-bit truth table (`[false, true, false, false]`, size `2 < 4`), proving
     `HasWitnessCircuitOfSize 2 [false, true, false, false]`.
   - **Witness 2 (`witness2_acc0_mod6_and_thr_decide`):** Concrete `MOD_6` `ACC0Circuit 6` gate,
     concrete linear threshold gate `THR` (`[2, 1, 1] ≥ 3`), and combined `ACC0ThrCircuit 6`
     evaluated across `{0, 1}³`, all verified by `decide`.
   - **Witness 3 (`witness3_zak_interval_telescoping_decide`):** Concrete Žák interval chain
     `t_0 = 1 < t_1 = 4 < t_2 = 13 < t_3 = 40` (`zakChain`) and concrete finite telescoping
     instance contradicting agreement on `[1, 4]`, proved by `decide`.
   - **Witness 4 (`witness4_quasipoly_vs_exp_separation_decide`):** Concrete quasi-polynomial vs.
     exponential growth separation at `n = 16, 32, 64` (`(log₂ 16)^2 = 16`, `2^16 = 16^4`,
     `(log₂ 32)^2 = 25 < 32`, `(log₂ 64)^2 = 36 < 64`, `quasipolyBound 2 62 < expBound 1 62`),
     proved by `decide`.
-/

set_option autoImplicit false

namespace PNP.MW18SharpnessHierarchyAndWitnessTheorem

open PNP.MW18EasyWitnessForNPAndNQPCore
open PNP.MW18NQPNotInACC0AndCircuitSATCore
open PNP.NearMaxCircuitAndLinearBounds
open PNP.WilliamsACC0Bridge

/-- Binary input word (`List Bool`), aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Exact Scale Jump (`NP ⊆ NQP ⊆ NEXP`) & Strict Hierarchy Separation -/

section ScaleJumpAndHierarchy

/-- **Class Inclusion Chain (`np_subset_nqp_subset_nexp`):**
Every language in `NP` lies in `NQP`, and every language in `NQP` lies in `NEXP`. -/
theorem np_subset_nqp_subset_nexp (L : Word → Bool) :
    (InNP L → InNQP L) ∧ (InNQP L → InNEXP L) :=
  ⟨inNP_subset_inNQP, inNQP_subset_inNEXP⟩

/-- **Strict Polynomial-vs-Quasipolynomial Growth Separation (`poly_lt_quasipoly_eventually`):**
For every polynomial `polyBound c k`, eventually `polyBound c k n < quasipolyBound 2 n`. -/
theorem poly_lt_quasipoly_eventually (c k : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, polyBound c k n < quasipolyBound 2 n := by
  obtain ⟨n₀, hn₀⟩ := polyBound_le_quasipolyBound_eventually (c + 1) k
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := hn₀ n hn
  unfold polyBound at h1 ⊢
  have hpos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos n)
  have hmul : (c + 1) * (n + 1) ^ k = c * (n + 1) ^ k + (n + 1) ^ k := by ring
  omega

/-- **Super-Polynomial Gap Between `NQP` and `NEXP` (`quasipoly_pow_lt_exp_eventually`):**
For every quasi-polynomial exponent `c` and every polynomial power `r`, eventually
`(quasipolyBound c n) ^ r < expBound 1 n = 2 ^ (n + 1)`, quantifying the exponential scale jump
closed by Murray–Williams from `NEXP` (`2^{n^c}`) down to `NQP` (`2^{(log n)^c}`). -/
theorem quasipoly_pow_lt_exp_eventually (c r : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, (quasipolyBound c n) ^ r < expBound 1 n := by
  obtain ⟨n₁, hn₁⟩ := log2Shift_pow_le_linear_eventually (c + 1)
  refine ⟨max n₁ (2 ^ (r + 2)), fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hnr : 2 ^ (r + 2) ≤ n := le_trans (le_max_right _ _) hn
  have hlog_ge : r + 2 ≤ log2Shift n := by
    unfold log2Shift
    exact (Nat.le_log2 (by omega)).mpr (by omega)
  have hpow_le := hn₁ n hn1
  have hr_mul : (r + 2) * (log2Shift n) ^ c ≤ (log2Shift n) ^ (c + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm (r + 2)]
    exact Nat.mul_le_mul_left _ hlog_ge
  have hpos : 1 ≤ (log2Shift n) ^ c := Nat.one_le_pow c _ (one_le_log2Shift n)
  have hexp_lt : (log2Shift n) ^ c * r < n + 1 := by
    have h1 : (log2Shift n) ^ c * r + 2 * (log2Shift n) ^ c = (r + 2) * (log2Shift n) ^ c := by
      ring
    omega
  unfold quasipolyBound expBound
  rw [← Nat.pow_mul, Nat.pow_one]
  exact Nat.pow_lt_pow_right (by decide) hexp_lt

/-- **Strict Quasi-Polynomial-to-Exponential Hierarchy Chain (`strict_quasipoly_hierarchy_chain`):**
Given Žák hierarchy gaps separating `quasipolyBound c` from `quasipolyBound (c + 1)` and
`quasipolyBound (c + 1)` from `expBound 1`, establishes the strict chain of inclusions
`NTIME(2^{(log n)^c}) ⊊ NTIME(2^{(log n)^{c+1}}) ⊊ NEXP`:
1. Every `InNTIME (quasipolyBound c)` language belongs to `InNTIME (quasipolyBound (c + 1))`;
2. Every `InNTIME (quasipolyBound (c + 1))` language belongs to `InNEXP`;
3. `hierQP.sepLang` witnesses strictness of the first inclusion;
4. `hierExp.sepLang` witnesses strictness of the second inclusion (`InNEXP \ NTIME(2^{(log n)^{c+1}})`). -/
theorem strict_quasipoly_hierarchy_chain (c : Nat)
    (hierQP : NTimeHierarchyGap (quasipolyBound c) (quasipolyBound (c + 1)))
    (hierExp : NTimeHierarchyGap (quasipolyBound (c + 1)) (expBound 1)) :
    (∀ L : Word → Bool, InNTIME (quasipolyBound c) L → InNTIME (quasipolyBound (c + 1)) L) ∧
    (∀ L : Word → Bool, InNTIME (quasipolyBound (c + 1)) L → InNEXP L) ∧
    (∃ L₁ : Word → Bool, InNTIME (quasipolyBound (c + 1)) L₁ ∧ ¬ InNTIME (quasipolyBound c) L₁) ∧
    (∃ L₂ : Word → Bool, InNEXP L₂ ∧ ¬ InNTIME (quasipolyBound (c + 1)) L₂) := by
  refine ⟨fun L hL => inNTIME_mono_eventually
      ⟨0, fun n _ => quasipolyBound_mono_exp (Nat.le_succ c) n⟩ hL,
    fun L hL => inNQP_subset_inNEXP ⟨c + 1, hL⟩,
    ⟨hierQP.sepLang, hierQP.in_big, hierQP.not_in_small⟩,
    ⟨hierExp.sepLang, ⟨1, hierExp.in_big⟩, hierExp.not_in_small⟩⟩

end ScaleJumpAndHierarchy

/-! ## Section 2: Sharpness of Non-Trivial `CAPP` Savings & Error Margins -/

section CAPPSharpness

/-- **Brute-Force `2^m` Verification Fails `BeatsBruteForceQuasipoly`
(`brute_force_capp_fails_quasipoly_savings`):**
For every quasi-polynomial exponent `w`, brute-force `2^m` counting can NEVER satisfy
`BeatsBruteForceQuasipoly (fun m => 2 ^ m) w`. -/
theorem brute_force_capp_fails_quasipoly_savings (w : Nat) :
    ¬ BeatsBruteForceQuasipoly (fun m => 2 ^ m) w := by
  rintro ⟨m₀, hm₀⟩
  have h := hm₀ m₀ (le_refl m₀)
  dsimp only at h
  have h2 : 2 ≤ quasipolyBound w m₀ := two_le_quasipolyBound w m₀
  have hpos : 1 ≤ 2 ^ m₀ := Nat.one_le_two_pow
  have hmul : 2 ^ m₀ * 2 ≤ 2 ^ m₀ * quasipolyBound w m₀ := Nat.mul_le_mul_left _ h2
  omega

/-- **Polynomial Savings Are Insufficient at Quasi-Polynomial Scale
(`poly_savings_insufficient_for_quasipoly_gap`):**
Even an algorithm saving an arbitrary polynomial factor `(m + 1) ^ k` over brute force
(`timeBound m = 2 ^ m / (m + 1) ^ k`) fails `BeatsBruteForceQuasipoly timeBound 2`:
super-polynomial (specifically super-quasipolynomial) savings are strictly necessary! -/
theorem poly_savings_insufficient_for_quasipoly_gap (k : Nat) :
    ¬ BeatsBruteForceQuasipoly (fun m => 2 ^ m / (m + 1) ^ k) 2 := by
  rintro ⟨m₀, hm₀⟩
  obtain ⟨m₁, hm₁⟩ := polyBound_le_quasipolyBound_eventually 2 k
  obtain ⟨m₂, hm₂⟩ := log2Shift_pow_le_linear_eventually 2
  -- Pick `m` large enough that `2 * (m + 1)^k ≤ quasipolyBound 2 m` and `2 * (m + 1)^k ≤ 2^m`.
  obtain ⟨m₃, hm₃⟩ := pow_add_one_le_two_pow_eventually (k + 1)
  let m := max (max m₀ m₁) (max m₃ 4)
  have hm_m0 : m₀ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm_m1 : m₁ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm_m3 : m₃ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_4 : 4 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlt := hm₀ m hm_m0
  dsimp only at hlt
  have hqp : 2 * (m + 1) ^ k ≤ quasipolyBound 2 m := by
    have h := hm₁ m hm_m1
    unfold polyBound at h
    omega
  have hd_pos : 0 < (m + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos m)
  have hd_le_pow : 2 * (m + 1) ^ k ≤ 2 ^ m := by
    have h3 := hm₃ (m + 1) (by omega)
    have hpow_m : (m + 1) ^ (k + 1) = (m + 1) * (m + 1) ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h4mul : 4 * (m + 1) ^ k ≤ (m + 1) * (m + 1) ^ k := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.pow_succ 2 m, Nat.mul_two] at h3
    omega
  set d := (m + 1) ^ k
  set q := 2 ^ m / d
  have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
  have hdiv_mod := Nat.div_add_mod (2 ^ m) d
  have hmod_lt : 2 ^ m % d < d := Nat.mod_lt (2 ^ m) hd_pos
  have h2qd : 2 ^ m ≤ 2 * (q * d) := by
    have h1 : d ≤ q * d := by
      calc d = 1 * d := (Nat.one_mul d).symm
        _ ≤ q * d := Nat.mul_le_mul_right d hq_ge1
    have hdm : q * d + 2 ^ m % d = 2 ^ m := by
      rw [Nat.mul_comm]; exact hdiv_mod
    omega
  have hge : 2 ^ m ≤ q * quasipolyBound 2 m := by
    calc 2 ^ m ≤ 2 * (q * d) := h2qd
      _ = q * (2 * d) := by ring
      _ ≤ q * quasipolyBound 2 m := Nat.mul_le_mul_left q hqp
  change q * quasipolyBound 2 m < 2 ^ m at hlt
  omega

/-- **Zero-Speedup Impossibility (`zero_speedup_no_hierarchy_contradiction`):**
Without a strict time speedup (`tSmall = tBig`), no `NTimeHierarchyGap T T` can exist:
brute-force verification recovering only `NTIME(T) ⊆ NTIME(T)` cannot contradict the
Nondeterministic Time Hierarchy. -/
theorem zero_speedup_no_hierarchy_contradiction (T : Nat → Nat) :
    IsEmpty (NTimeHierarchyGap T T) :=
  ⟨fun g => g.not_in_small g.in_big⟩

/-- **Sharpness of `errDenom ≥ 5` for `CAPP` Tautology-vs-Half-Density Separation
(`capp_errDenom_four_not_strict`):**
At arity `m = 2` (`2^m = 4`), an estimator returning `est = 3` satisfies the `errDenom = 4`
additive bound (`± 1`) simultaneously for BOTH a tautology (`acc = 4`) AND a half-density
circuit (`acc = 2`), proving that `errDenom ≥ 5` (error `< 1/4`) in `NonTrivialCAPP` is sharp. -/
theorem capp_errDenom_four_not_strict :
    let m := 2
    let errDenom := 4
    let est := 3
    let accTaut := 2 ^ m
    let accHalf := 2 ^ (m - 1)
    (errDenom * accTaut ≤ errDenom * est + 2 ^ m ∧
      errDenom * est ≤ errDenom * accTaut + 2 ^ m) ∧
    (errDenom * accHalf ≤ errDenom * est + 2 ^ m ∧
      errDenom * est ≤ errDenom * accHalf + 2 ^ m) ∧
    2 * accHalf ≤ 2 ^ m ∧
    3 * 2 ^ m ≤ 4 * est := by
  decide

end CAPPSharpness

/-! ## Section 3: Four Executable `decide`-Verified Finite Witnesses -/

section ExecutableWitnesses

/-! ### Witness 1: Small Witness-Circuit Compression (`2`-Gate `B2Circuit` vs `4`-Bit String) -/

/-- Binary AND operation in `B2Op`. -/
def mw18B2And : B2Op := ⟨false, false, false, true⟩

/-- Binary XOR operation in `B2Op`. -/
def mw18B2Xor : B2Op := ⟨false, true, true, false⟩

/-- Concrete `2`-input, `2`-gate `B2Circuit` computing `x₀ ⊕ (x₀ ∧ x₁) = x₀ ∧ ¬x₁`, whose `4`-bit
truth table is `[false, true, false, false]`. -/
def witness1Circuit : B2Circuit where
  varCount := 2
  gates := [
    -- Gate 0 (wire 2): `x₀ ∧ x₁`
    ⟨mw18B2And, 0, 1⟩,
    -- Gate 1 (wire 3): `x₀ ⊕ (x₀ ∧ x₁)`
    ⟨mw18B2Xor, 0, 2⟩
  ]
  out := .wire 3 false

/-- Target `4`-bit witness string compressed by `witness1Circuit`. -/
def witness1Target : Word := [false, true, false, false]

/-- **Executable Witness 1 (`witness1_circuit_compression_decide`):**
Decides by kernel reduction that `witness1Circuit` has `varCount = 2`, gate count `2 < 4`,
and `ttOfB2Circuit 2 witness1Circuit = [false, true, false, false]`. -/
theorem witness1_circuit_compression_decide :
    witness1Circuit.varCount = 2 ∧
    witness1Circuit.size = 2 ∧
    witness1Target.length = 4 ∧
    witness1Circuit.size < witness1Target.length ∧
    ttOfB2Circuit 2 witness1Circuit = witness1Target ∧
    (ttOfB2Circuit 2 witness1Circuit).take witness1Target.length = witness1Target := by
  decide

/-- Lifts Witness 1 to the `HasWitnessCircuitOfSize` predicate: `witness1Target` (4 bits) has a
valid `2`-gate `B2Circuit` description. -/
theorem witness1_hasWitnessCircuitOfSize :
    HasWitnessCircuitOfSize 2 witness1Target := by
  refine ⟨2, witness1Circuit, by decide, by decide, ?_, by decide, by decide, by decide⟩
  apply B2Circuit.wellFormed_of_forall (by decide)
  intro i hi
  have hi2 : i = 0 ∨ i = 1 := by
    simp only [witness1Circuit, List.length_cons, List.length_nil] at hi
    omega
  rcases hi2 with rfl | rfl <;> simp [witness1Circuit]

/-! ### Witness 2: Concrete `MOD_6` `ACC⁰` Gate & `THR` Linear Threshold Gate on `{0, 1}³` -/

/-- Concrete `ACC0Circuit 6` on `3` variables computing `MOD_6(x₀, x₁, x₂, x₀, x₁, x₂)` (so it
outputs `false` iff the `3` input bits sum to `0` or `3`, i.e., `0` or `6` mod `6`, and `true`
on Hamming weights `1` and `2`). -/
def witness2Mod6Circuit : ACC0Circuit 6 where
  varCount := 3
  gates := [
    .input 0,
    .input 1,
    .input 2,
    .modGate [0, 1, 2, 0, 1, 2]
  ]
  output := 3

/-- Concrete weighted linear threshold gate `2·x₀ + x₁ + x₂ ≥ 3` on `{0, 1}³`. -/
def witness2ThrGate : LinearThresholdGate where
  weights := [2, 1, 1]
  threshold := 3

/-- Concrete `ACC0ThrCircuit 6` on `{0, 1}³` whose bottom layer consists of `witness2ThrGate` and
two unit input projections feeding into a `MOD_6` top gate. -/
def witness2ACC0ThrCircuit : ACC0ThrCircuit 6 where
  varCount := 3
  thrLayer := [witness2ThrGate, unitThrGate 3 1, unitThrGate 3 2]
  top := witness2Mod6Circuit

/-- Explicit list of all `8` input words in `{0, 1}³`. -/
def all3BitWords : List Word :=
  [ [false, false, false], [false, false, true], [false, true, false], [false, true, true],
    [true, false, false],  [true, false, true],  [true, true, false],  [true, true, true] ]

/-- **Executable Witness 2 (`witness2_acc0_mod6_and_thr_decide`):**
Verifies by `decide` on `{0, 1}³`:
1. `witness2Mod6Circuit` evaluates to `false` on `[false, false, false]` (sum `0 ≡ 0 mod 6`) and
   `[true, true, true]` (sum `6 ≡ 0 mod 6`), and `true` on `[true, false, false]` (sum `2 ≢ 0 mod 6`)
   and `[true, true, false]` (sum `4 ≢ 0 mod 6`), with depth `1` and `6` satisfying inputs out of `8`;
2. `witness2ThrGate` (`2·x₀ + x₁ + x₂ ≥ 3`) accepts exactly `3` of the `8` inputs (`[1,0,1]`,
   `[1,1,0]`, `[1,1,1]`);
3. `witness2ACC0ThrCircuit` has depth `2`, size `7`, and accepts `5` of the `8` inputs in `{0, 1}³`. -/
theorem witness2_acc0_mod6_and_thr_decide :
    witness2Mod6Circuit.depth = 1 ∧
    witness2Mod6Circuit.eval [false, false, false] = false ∧
    witness2Mod6Circuit.eval [true, false, false] = true ∧
    witness2Mod6Circuit.eval [true, true, false] = true ∧
    witness2Mod6Circuit.eval [true, true, true] = false ∧
    (all3BitWords.filter witness2Mod6Circuit.eval).length = 6 ∧
    witness2ThrGate.eval [true, false, false] = false ∧
    witness2ThrGate.eval [true, true, false] = true ∧
    witness2ThrGate.eval [true, false, true] = true ∧
    witness2ThrGate.eval [true, true, true] = true ∧
    (all3BitWords.filter witness2ThrGate.eval).length = 3 ∧
    witness2ACC0ThrCircuit.depth = 2 ∧
    witness2ACC0ThrCircuit.size = 7 ∧
    (all3BitWords.filter witness2ACC0ThrCircuit.eval).length = 5 := by
  decide

/-! ### Witness 3: Concrete Žák Delayed-Diagonalization Interval Telescoping (`t₀ < t₁ < t₂`) -/

/-- Concrete Žák step function `g(n) = 2 * n` starting at `base = 1` (giving `3 * n + 1` steps). -/
def witness3ZakEndpoint (k : Nat) : Nat :=
  zakChain (fun n => 2 * n) 1 k

/-- Concrete finite Boolean simulator candidate on `[1, 4]` for telescoping witness. -/
def witness3Sim (m : Nat) : Bool :=
  decide (m % 2 = 1)

/-- Concrete Žák delayed-diagonalization language on `[1, 4]` shifting `witness3Sim` forward on
`m ∈ {1, 2, 3}` and complementing `witness3Sim 1` at the top boundary `m = 4`. -/
def witness3DiagLang (m : Nat) : Bool :=
  if m < 4 then witness3Sim (m + 1) else !(witness3Sim 1)

/-- **Executable Witness 3 (`witness3_zak_interval_telescoping_decide`):**
Verifies by `decide` the concrete Žák interval chain `t₀ = 1 < t₁ = 4 < t₂ = 13 < t₃ = 40` and
explicitly confirms that `witness3DiagLang` satisfies the shift and boundary-complement laws on
`[1, 4]` while disagreeing with `witness3Sim` inside `[1, 4]` (at `m = 1`). -/
theorem witness3_zak_interval_telescoping_decide :
    witness3ZakEndpoint 0 = 1 ∧
    witness3ZakEndpoint 1 = 4 ∧
    witness3ZakEndpoint 2 = 13 ∧
    witness3ZakEndpoint 3 = 40 ∧
    witness3ZakEndpoint 0 < witness3ZakEndpoint 1 ∧
    witness3ZakEndpoint 1 < witness3ZakEndpoint 2 ∧
    witness3ZakEndpoint 2 < witness3ZakEndpoint 3 ∧
    (∀ m ∈ [1, 2, 3], witness3DiagLang m = witness3Sim (m + 1)) ∧
    witness3DiagLang 4 = !(witness3Sim 1) ∧
    witness3Sim 1 ≠ witness3DiagLang 1 := by
  decide

/-! ### Witness 4: Concrete Quasi-Polynomial vs. Exponential Growth Separation (`n = 16, 32, 64`) -/

/-- **Executable Witness 4 (`witness4_quasipoly_vs_exp_separation_decide`):**
Verifies by `decide` exact numeric separation between quasi-polynomial and exponential growth:
- At `n = 16`: `Nat.log2 16 = 4`, `(Nat.log2 16) ^ 2 = 16`, and `2 ^ 16 = 16 ^ 4 = 65536`;
- At `n = 32`: `Nat.log2 32 = 5`, `(Nat.log2 32) ^ 2 = 25 < 32`, and `2 ^ 25 < 2 ^ 32`;
- At `n = 64`: `Nat.log2 64 = 6`, `(Nat.log2 64) ^ 2 = 36 < 64`, `2 ^ 36 < 2 ^ 64`, and
  `quasipolyBound 2 62 < expBound 1 62` (`2 ^ 36 < 2 ^ 63`), whereas `polyBound 1 4 62 < quasipolyBound 2 62`. -/
theorem witness4_quasipoly_vs_exp_separation_decide :
    Nat.log2 16 = 4 ∧
    (Nat.log2 16) ^ 2 = 16 ∧
    2 ^ 16 = 16 ^ 4 ∧
    Nat.log2 32 = 5 ∧
    (Nat.log2 32) ^ 2 < 32 ∧
    2 ^ ((Nat.log2 32) ^ 2) < 2 ^ 32 ∧
    Nat.log2 64 = 6 ∧
    (Nat.log2 64) ^ 2 < 64 ∧
    2 ^ ((Nat.log2 64) ^ 2) < 2 ^ 64 ∧
    quasipolyBound 2 62 < expBound 1 62 ∧
    polyBound 1 4 62 < quasipolyBound 2 62 := by
  decide

end ExecutableWitnesses

end PNP.MW18SharpnessHierarchyAndWitnessTheorem
