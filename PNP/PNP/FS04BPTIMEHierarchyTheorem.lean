/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.FS04ProbabilisticAdviceMachineCore
import PNP.FS04DelayedDiagonalizationCore

/-!
# Fortnow–Santhanam Probabilistic Polynomial-Time Hierarchy Theorems (`FOCS 2004`)

This module proves the main hierarchy theorems of Lance Fortnow and Rahul Santhanam,
*"Hierarchy Theorems for Probabilistic Polynomial Time"* (*FOCS 2004*, pp. 319–324,
`doi:10.1109/focs.2004.33`), combining the probabilistic advice machine core
(`PNP.FS04ProbabilisticAdviceMachineCore`) with the binary-tree delayed-diagonalization and
polynomial padding engines (`PNP.FS04DelayedDiagonalizationCore`).

## Main Theorems

1. **One-Bit-Preserving Translational Collapse (`Section 2`):**
   - `bptime1_pad_step` and `bptime1_translation_collapse`: if
     `BPTIME(n^{c+1})/1 ⊆ BPTIME(n^c)/1` for some `c ≥ 1`, then
     `BPTIME(n^d)/1 ⊆ BPTIME(n^c)/1` for every polynomial exponent `d ≥ c`.
   - Parallel `rtime1_translation_collapse` and `zptime1_translation_collapse`.
2. **Fortnow–Santhanam Main Theorems 1 & 2 (`Section 3`):**
   - `fs04_bptime_one_bit_hierarchy`: unconditional strict separation
     `BPTIME(n^c)/1 ⊊ BPTIME(n^{c+1})/1` for every `c ≥ 1`.
   - `fs04_bptime_poly_gap_hierarchy` and `fs04_bptime_general_one_bit_hierarchy`:
     strict `1`-bit hierarchies for arbitrary polynomial exponents `1 ≤ c < d` and general
     time bounds sandwiching consecutive polynomials.
   - `fs04_promise_bptime_hierarchy`: unconditional advice-free
     `PromiseBPTIME(n^c) ⊊ PromiseBPTIME(n^{c+1})` (`0` bits of advice).
   - `fs04_bptime_advice_tradeoff`: unconditional `BPTIME(n^c)/a ⊊ BPTIME(n^{c+1})/(a + 1)`
     for every `c ≥ 1` and `a ≤ linStart c 0` (including `BPTIME(n^c) ⊊ BPTIME(n^{c+1})/1`).
   - `fs04_rtime_one_bit_hierarchy` and `fs04_zptime_one_bit_hierarchy`: unconditional
     `1`-bit advice hierarchies for one-sided error (`RTIME/1`) and zero-error (`ZPTIME/1`).
3. **Concrete Zero-Hypothesis Instantiation (`Section 4`):**
   - Countable fuel-bounded probabilistic programs (`FS04ConcreteProg` and `FS04ConcreteZPPProg`)
     with explicit Gödel numbering (`encodeProg / decodeProg`), well-founded fuel semantics,
     and proved instances `concreteHasFS04 : HasFS04Closure concreteProbModel` and
     `concreteHasFS04ZPP : HasFS04ZPPClosure concreteZPPModel`, yielding zero-hypothesis
     unconditional theorems for all four hierarchies plus the `0`-bit semantic obstruction.
-/

namespace PNP.FS04BPTIMEHierarchyTheorem

open PNP.FS04ProbabilisticAdviceMachineCore
open PNP.FS04DelayedDiagonalizationCore

/-! ## Section 1: Elementary Machine-Model Closure Capabilities and Monotonicity -/

/-- Elementary computational closure capabilities of a `ClockedProbModel` needed for the
Fortnow–Santhanam hierarchy theorems: clock-widening, polynomial-time padding/unpadding
transducers, and universal delayed-diagonalization execution over linear intervals and
binary trees. -/
structure HasFS04Closure (S : ClockedProbModel) where
  -- Clock-widening wrapper: runs machine `m` for exact step budget `C * (T₁ |x| + |x| + 1)`
  -- inside any dominating budget `C' * (T₂ |x| + |x| + 1)`, preserving `accProb` identically.
  clockWiden : S.Code → (Nat → Nat) → Nat → S.Code
  -- Exact kernel specification of `clockWiden`.
  clockWiden_spec : ∀ (m : S.Code) (T₁ T₂ : Nat → Nat) (C K : Nat),
    1 ≤ C → 1 ≤ K → (∀ n, T₁ n ≤ K * (T₂ n + n + 1)) →
    ∃ C' : Nat, 1 ≤ C' ∧
      (∀ n, C * (T₁ n + n + 1) ≤ C' * (T₂ n + n + 1)) ∧
      ∀ x α r,
        S.eval (clockWiden m T₁ C) x α r (C' * (T₂ x.length + x.length + 1)) =
        S.eval m x α (r.take (C * (T₁ x.length + x.length + 1)))
          (C * (T₁ x.length + x.length + 1))
  -- Polynomial-time padding transducer: runs `m` on `y` whenever `x = padWord c q y`
  -- (else outputs `false`), within `C_p * (|x|^{c+1} + |x| + 1)` steps with `C + 1 ≤ C_p`.
  padTransducer : S.Code → Nat → Nat → Nat → S.Code
  -- Exact kernel specification of `padTransducer`.
  padTransducer_spec : ∀ (m : S.Code) (C c q : Nat), 1 ≤ C → 1 ≤ c → c ≤ q →
    ∃ C_p : Nat, C + 1 ≤ C_p ∧
      ∀ x α r,
        S.eval (padTransducer m C c q) x α r (C_p * (x.length ^ (c + 1) + x.length + 1)) =
        match unpadWord c q x with
        | none => false
        | some y => S.eval m y α r (C * (y.length ^ (q + 1) + y.length + 1))
  -- Polynomial-time unpadding transducer: pads `y` via `padWord c q y` and runs `m`,
  -- within `C_u * (|y|^q + |y| + 1)` steps with `3 * 8 ^ c * C + 1 ≤ C_u`.
  unpadTransducer : S.Code → Nat → Nat → Nat → S.Code
  -- Exact kernel specification of `unpadTransducer`.
  unpadTransducer_spec : ∀ (m : S.Code) (C c q : Nat), 1 ≤ C → 1 ≤ c → c ≤ q →
    ∃ C_u : Nat, 3 * 8 ^ c * C + 1 ≤ C_u ∧
      ∀ y α r,
        S.eval (unpadTransducer m C c q) y α r (C_u * (y.length ^ q + y.length + 1)) =
        S.eval m (padWord c q y) α r (C * ((padWord c q y).length ^ c + (padWord c q y).length + 1))
  -- Universal linear-interval delayed-diagonalization program for `PromiseBPTIME(n^c)`.
  promiseDiagCode : Nat → S.Code
  -- Exact kernel specification of `promiseDiagCode`.
  promiseDiagCode_spec : ∀ c : Nat, 1 ≤ c →
    ∃ C_d : Nat, 1 ≤ C_d ∧
      ∀ x α r,
        S.eval (promiseDiagCode c) x α r (C_d * (x.length ^ (c + 1) + x.length + 1)) =
        (promiseDiagMachine S c (fun n => C_d * (n ^ (c + 1) + n + 1))).run x α r
  -- Universal linear-interval delayed-diagonalization program for `(a → a + 1)` advice step.
  adviceStepCode : Nat → Nat → S.Code
  -- Exact kernel specification of `adviceStepCode`.
  adviceStepCode_spec : ∀ c a : Nat, 1 ≤ c →
    ∃ C_s : Nat, 1 ≤ C_s ∧
      ∀ x α r,
        S.eval (adviceStepCode c a) x α r (C_s * (x.length ^ (c + 1) + x.length + 1)) =
        (adviceStepDiagMachine S c a (fun n => C_s * (n ^ (c + 1) + n + 1))).run x α r
  -- Universal `1`-bit binary-tree delayed-diagonalization program for `BPTIME(n^c)/1` & `RTIME/1`.
  treeDiagCode : Nat → S.Code
  -- Exact kernel specification of `treeDiagCode`.
  treeDiagCode_spec : ∀ c : Nat, 1 ≤ c →
    ∃ C_t : Nat, 1 ≤ C_t ∧
      ∀ x α r,
        S.eval (treeDiagCode c) x α r (C_t * (x.length ^ treeExp c + x.length + 1)) =
        (fs04TreeDiagMachine S c (fun n => C_t * (n ^ treeExp c + n + 1))).run x α r

/-- Bound `stageConst e ≤ e + 1` via `Nat.unpair_right_le`. -/
theorem stageConst_le_succ (e : Nat) : stageConst e ≤ e + 1 := by
  unfold stageConst
  have := Nat.unpair_right_le e
  omega

/-- Quantitative domination on linear intervals: for every `c ≥ 1`, every stage `e`, and every
`n ≥ linStart c e`, `stageConst e * ((n + 1)^c + (n + 1) + 1) ≤ n^(c + 1)`. -/
theorem linInterval_step_dom {c : Nat} (hc : 1 ≤ c) (e n : Nat)
    (hlo : linStart c e ≤ n) :
    stageConst e * ((n + 1) ^ c + (n + 1) + 1) ≤ n ^ (c + 1) := by
  have hbase : 2 ^ (c + 4) + 16 ≤ n := by
    have h0 : linStart c 0 ≤ linStart c e := (linStart_strictMono c).monotone (Nat.zero_le e)
    simpa [linStart] using le_trans h0 hlo
  have hC_bound : stageConst e * (2 ^ (c + 2)) ≤ n := by
    cases e with
    | zero =>
        have hC0 : stageConst 0 = 1 := by decide
        have hpow : 2 ^ (c + 2) ≤ 2 ^ (c + 4) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [hC0, Nat.one_mul]
        omega
    | succ e =>
        have hlin : linStart c (e + 1) =
            2 ^ ((linStart c e) ^ c + linStart c e + stageConst e + e + 8) + 1 := rfl
        have hCs : stageConst (e + 1) ≤ e + 2 := stageConst_le_succ (e + 1)
        have hle1 : linStart c 0 ≤ linStart c e := (linStart_strictMono c).monotone (Nat.zero_le e)
        have h16 : 2 ^ (c + 4) + 16 ≤ linStart c e := by simpa [linStart] using hle1
        have hlin_c : c + 4 ≤ 2 ^ (c + 4) := le_of_lt Nat.lt_two_pow_self
        have hexp : (e + 2) + (c + 2) ≤ (linStart c e) ^ c + linStart c e + stageConst e + e + 8 := by
          omega
        have h2e : e + 2 ≤ 2 ^ (e + 2) := le_of_lt Nat.lt_two_pow_self
        calc
          stageConst (e + 1) * 2 ^ (c + 2)
              ≤ (e + 2) * 2 ^ (c + 2) := Nat.mul_le_mul_right _ hCs
          _ ≤ 2 ^ (e + 2) * 2 ^ (c + 2) := Nat.mul_le_mul_right _ h2e
          _ = 2 ^ ((e + 2) + (c + 2)) := (Nat.pow_add 2 _ _).symm
          _ ≤ 2 ^ ((linStart c e) ^ c + linStart c e + stageConst e + e + 8) :=
                Nat.pow_le_pow_right (by decide) hexp
          _ ≤ linStart c (e + 1) := by rw [hlin]; omega
          _ ≤ n := hlo
  have hn_pos : 1 ≤ n := by
    have h0 : linStart c 0 ≤ n := le_trans ((linStart_strictMono c).monotone (Nat.zero_le e)) hlo
    have h2 : 1 ≤ 2 ^ (c + 4) := Nat.one_le_two_pow
    simp only [linStart] at h0
    omega
  have hn1 : n + 1 ≤ 2 * n := by omega
  have hpow_le : (n + 1) ^ c ≤ 2 ^ c * n ^ c := by
    calc
      (n + 1) ^ c ≤ (2 * n) ^ c := Nat.pow_le_pow_left hn1 c
      _ = 2 ^ c * n ^ c := Nat.mul_pow 2 n c
  have hnc_ge : n + 1 ≤ (n + 1) ^ c := Nat.le_self_pow (by omega : c ≠ 0) (n + 1)
  have h1_le : 1 ≤ (n + 1) ^ c := Nat.one_le_pow c (n + 1) (by omega)
  have hsum : (n + 1) ^ c + (n + 1) + 1 ≤ 3 * (n + 1) ^ c := by omega
  have h3_le : 3 * 2 ^ c ≤ 2 ^ (c + 2) := by
    have h4 : 2 ^ (c + 2) = 4 * 2 ^ c := by
      rw [Nat.pow_add]
      ring
    omega
  calc
    stageConst e * ((n + 1) ^ c + (n + 1) + 1)
        ≤ stageConst e * (3 * (n + 1) ^ c) := Nat.mul_le_mul_left _ hsum
    _ ≤ stageConst e * (3 * (2 ^ c * n ^ c)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 hpow_le)
    _ = stageConst e * (3 * 2 ^ c) * n ^ c := by ring
    _ ≤ stageConst e * 2 ^ (c + 2) * n ^ c :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3_le)
    _ ≤ n * n ^ c := Nat.mul_le_mul_right _ hC_bound
    _ = n ^ (c + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Helper bound for unpadding: for `1 ≤ c ≤ q` and any `n : Nat`,
`(padLen c q n) ^ c + padLen c q n + 1 ≤ 3 * 8 ^ c * (n ^ q + n + 1)`. -/
theorem padLen_unpad_budget_bound {c q : Nat} (hc : 1 ≤ c) (hcq : c ≤ q) (n : Nat) :
    (padLen c q n) ^ c + padLen c q n + 1 ≤ 3 * 8 ^ c * (n ^ q + n + 1) := by
  cases n with
  | zero =>
      simp only [padLen, Nat.one_pow]
      have h8 : 1 ≤ 8 ^ c := Nat.one_le_pow c 8 (by decide)
      have h3 : 3 ≤ 3 * 8 ^ c := by omega
      have hmul : 3 * 8 ^ c ≤ 3 * 8 ^ c * (0 ^ q + 0 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
  | succ k =>
      have hpos : 1 ≤ k + 1 := Nat.succ_pos k
      have hpow := padLen_pow_le hc hcq hpos
      have hm_pos : 1 ≤ padLen c q (k + 1) := by
        have := lt_padLen c q (k + 1); omega
      have hm_le : padLen c q (k + 1) ≤ (padLen c q (k + 1)) ^ c :=
        Nat.le_self_pow (by omega : c ≠ 0) _
      have h1_le : 1 ≤ (padLen c q (k + 1)) ^ c := Nat.one_le_pow c _ hm_pos
      have hsum : (padLen c q (k + 1)) ^ c + padLen c q (k + 1) + 1 ≤ 3 * (padLen c q (k + 1)) ^ c := by
        omega
      calc
        (padLen c q (k + 1)) ^ c + padLen c q (k + 1) + 1
            ≤ 3 * (padLen c q (k + 1)) ^ c := hsum
        _ ≤ 3 * (8 ^ c * (k + 1) ^ q) := Nat.mul_le_mul_left 3 hpow
        _ = 3 * 8 ^ c * (k + 1) ^ q := by ring
        _ ≤ 3 * 8 ^ c * ((k + 1) ^ q + (k + 1) + 1) :=
              Nat.mul_le_mul_left _ (by omega)

/-- Exact probability preservation under `clockWiden`. -/
private theorem clockWiden_accProb {S : ClockedProbModel} (cl : HasFS04Closure S)
    (m : S.Code) (T₁ T₂ : Nat → Nat) (C K : Nat)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (hle : ∀ n, T₁ n ≤ K * (T₂ n + n + 1)) :
    ∃ C' : Nat, 1 ≤ C' ∧
      ∀ x α,
        accProb (S.toMachine (cl.clockWiden m T₁ C) (fun n => C' * (T₂ n + n + 1))) x α =
        accProb (S.toMachine m (fun n => C * (T₁ n + n + 1))) x α := by
  obtain ⟨C', hC', hdom, hspec⟩ := cl.clockWiden_spec m T₁ T₂ C K hC hK hle
  refine ⟨C', hC', fun x α => ?_⟩
  have h1 :
      accProb (S.toMachine (cl.clockWiden m T₁ C) (fun n => C' * (T₂ n + n + 1))) x α =
      accProb ⟨fun z β r => S.univProbSim (S.encode m) z β r (C * (T₁ z.length + z.length + 1)),
        fun n => C' * (T₂ n + n + 1)⟩ x α := by
    refine accProb_congr rfl fun r _ => ?_
    simp only [ClockedProbModel.toMachine, ClockedProbModel.univProbSim, S.decode_encode]
    exact hspec x α r
  rw [h1]
  have huniv := univProbSim_accProb S (S.encode m)
    (fun n => C * (T₁ n + n + 1)) (fun n => C' * (T₂ n + n + 1)) hdom x α
  rw [huniv]
  exact accProb_congr rfl (fun _ _ => by simp [ClockedProbModel.toMachine, S.decode_encode])

/-- Monotonicity of `InBPTIMEAdvice` in the time bound under `HasFS04Closure`. -/
theorem inBPTIMEAdvice_mono {S : ClockedProbModel} (cl : HasFS04Closure S)
    {T₁ T₂ a : Nat → Nat} {L : BitWord → Bool}
    (hT : ∃ K ≥ 1, ∀ n, T₁ n ≤ K * (T₂ n + n + 1))
    (hL : InBPTIMEAdvice S T₁ a L) :
    InBPTIMEAdvice S T₂ a L := by
  rcases hT with ⟨K, hK, hle⟩
  rcases hL with ⟨m, C, α, hC, hαlen, hdec⟩
  obtain ⟨C', hC', hprob⟩ := clockWiden_accProb cl m T₁ T₂ C K hC hK hle
  refine ⟨cl.clockWiden m T₁ C, C', α, hC', hαlen, fun x => ?_⟩
  rw [hprob x (α x.length)]
  exact hdec x

/-- Monotonicity of `InRTIMEAdvice` in the time bound under `HasFS04Closure`. -/
theorem inRTIMEAdvice_mono {S : ClockedProbModel} (cl : HasFS04Closure S)
    {T₁ T₂ a : Nat → Nat} {L : BitWord → Bool}
    (hT : ∃ K ≥ 1, ∀ n, T₁ n ≤ K * (T₂ n + n + 1))
    (hL : InRTIMEAdvice S T₁ a L) :
    InRTIMEAdvice S T₂ a L := by
  rcases hT with ⟨K, hK, hle⟩
  rcases hL with ⟨m, C, α, hC, hαlen, hdec⟩
  obtain ⟨C', hC', hprob⟩ := clockWiden_accProb cl m T₁ T₂ C K hC hK hle
  refine ⟨cl.clockWiden m T₁ C, C', α, hC', hαlen, fun x => ?_⟩
  rw [hprob x (α x.length)]
  exact hdec x

/-- Monotonicity of `InPromiseBPTIME` in the time bound under `HasFS04Closure`. -/
theorem inPromiseBPTIME_mono {S : ClockedProbModel} (cl : HasFS04Closure S)
    {T₁ T₂ : Nat → Nat} {P : PromiseProblem}
    (hT : ∃ K ≥ 1, ∀ n, T₁ n ≤ K * (T₂ n + n + 1))
    (hP : InPromiseBPTIME S T₁ P) :
    InPromiseBPTIME S T₂ P := by
  rcases hT with ⟨K, hK, hle⟩
  rcases hP with ⟨m, C, hC, hdec⟩
  obtain ⟨C', hC', hprob⟩ := clockWiden_accProb cl m T₁ T₂ C K hC hK hle
  refine ⟨cl.clockWiden m T₁ C, C', hC', fun x => ?_⟩
  rw [hprob x []]
  exact hdec x

/-- Polynomial domination helper: `n ^ c ≤ 1 * (n ^ d + n + 1)` whenever `c ≤ d`. -/
theorem poly_le_of_exp_le {c d : Nat} (hcd : c ≤ d) (n : Nat) :
    n ^ c ≤ 1 * (n ^ d + n + 1) := by
  cases n with
  | zero =>
      cases c <;> simp
  | succ k =>
      have hpow : (k + 1) ^ c ≤ (k + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos k) hcd
      omega

/-! ## Section 2: One-Bit-Preserving Translational Collapse (`BPTIME/1` & `RTIME/1`) -/

/-- **One-Bit-Preserving Padding Step (`BPTIME/1`):** if
`InBPTIME1 S (n^{c+1}) ⊆ InBPTIME1 S (n^c)`, then for every `q ≥ c`,
`InBPTIME1 S (n^{q+1}) ⊆ InBPTIME1 S (n^q)`. -/
theorem bptime1_pad_step {S : ClockedProbModel} (cl : HasFS04Closure S) {c q : Nat}
    (hc : 1 ≤ c) (hcq : c ≤ q)
    (hcol : ∀ L, InBPTIME1 S (fun n => n ^ (c + 1)) L → InBPTIME1 S (fun n => n ^ c) L)
    {L : BitWord → Bool} (hL : InBPTIME1 S (fun n => n ^ (q + 1)) L) :
    InBPTIME1 S (fun n => n ^ q) L := by
  rcases hL with ⟨m, C, α, hC, hαlen, hdec⟩
  let L_pad : BitWord → Bool := fun x =>
    match unpadWord c q x with
    | none => false
    | some y => L y
  let α_pad : Nat → BitWord := fun k =>
    match unpadLen c q k with
    | none => [false]
    | some n => α n
  have hα_pad_len : ∀ k, (α_pad k).length = 1 := by
    intro k
    unfold α_pad
    cases unpadLen c q k with
    | none => rfl
    | some n => exact hαlen n
  obtain ⟨C_p, hCp, hpad_spec⟩ := cl.padTransducer_spec m C c q hC hc hcq
  have hL_pad_in : InBPTIME1 S (fun n => n ^ (c + 1)) L_pad := by
    refine ⟨cl.padTransducer m C c q, C_p, α_pad, by omega, hα_pad_len, ?_⟩
    intro x
    cases hu : unpadWord c q x with
    | none =>
        have hdet :
            accProb (S.toMachine (cl.padTransducer m C c q)
              (fun n => C_p * (n ^ (c + 1) + n + 1))) x (α_pad x.length) = 0 := by
          simpa using accProb_of_deterministic
            (S.toMachine (cl.padTransducer m C c q) (fun n => C_p * (n ^ (c + 1) + n + 1)))
            x (α_pad x.length) false (fun r => by
              simp only [ClockedProbModel.toMachine]
              rw [hpad_spec, hu])
        simp only [L_pad, hu]
        rw [hdet]
        constructor
        · intro h; cases h
        · intro _; norm_num
    | some y =>
        have hx_eq : x = padWord c q y := (unpadWord_eq_some_iff c q x y).mp hu
        have hx_len : x.length = padLen c q y.length := by rw [hx_eq, padWord_length]
        have hα_eq : α_pad x.length = α y.length := by
          unfold α_pad
          rw [hx_len, unpadLen_padLen]
        have hTle : C * (y.length ^ (q + 1) + y.length + 1) ≤
            C_p * (x.length ^ (c + 1) + x.length + 1) := by
          have h1 : y.length ^ (q + 1) ≤ x.length ^ (c + 1) := by
            rw [hx_len]; exact pow_le_padLen_pow c q y.length
          have h2 : y.length < x.length := by
            rw [hx_len]; exact lt_padLen c q y.length
          exact Nat.mul_le_mul (by omega) (by omega)
        have hprob :
            accProb (S.toMachine (cl.padTransducer m C c q)
              (fun n => C_p * (n ^ (c + 1) + n + 1))) x (α_pad x.length) =
            accProb (S.toMachine m (fun n => C * (n ^ (q + 1) + n + 1))) y (α y.length) := by
          have h1 :
              accProb (S.toMachine (cl.padTransducer m C c q)
                (fun n => C_p * (n ^ (c + 1) + n + 1))) x (α_pad x.length) =
              accProb ⟨fun z β r => S.univProbSim (S.encode m) z β r
                (C * (y.length ^ (q + 1) + y.length + 1)),
                fun _ => C_p * (x.length ^ (c + 1) + x.length + 1)⟩ y (α y.length) := by
            apply accProb_congr (by simp [ClockedProbModel.toMachine])
            intro r _
            simp only [ClockedProbModel.toMachine, ClockedProbModel.univProbSim, S.decode_encode]
            rw [hpad_spec, hu, hα_eq]
            exact S.eval_coin_prefix m y (α y.length) r (r.take _) _ (by simp)
          rw [h1]
          have huniv := univProbSim_accProb S (S.encode m)
            (fun _ => C * (y.length ^ (q + 1) + y.length + 1))
            (fun _ => C_p * (x.length ^ (c + 1) + x.length + 1))
            (fun _ => hTle) y (α y.length)
          rw [huniv]
          exact accProb_congr (by simp [ClockedProbModel.toMachine])
            (fun _ _ => by simp [ClockedProbModel.toMachine, S.decode_encode])
        simp only [L_pad, hu]
        rw [hprob]
        exact hdec y
  obtain ⟨m', C', α', hC', hα'len, hdec'⟩ := hcol L_pad hL_pad_in
  obtain ⟨C_u, hCu, hunpad_spec⟩ := cl.unpadTransducer_spec m' C' c q hC' hc hcq
  let α_out : Nat → BitWord := fun n => α' (padLen c q n)
  have hα_out_len : ∀ n, (α_out n).length = 1 := fun n => hα'len (padLen c q n)
  refine ⟨cl.unpadTransducer m' C' c q, C_u, α_out, by omega, hα_out_len, ?_⟩
  intro y
  have hTle_u :
      C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1) ≤
      C_u * (y.length ^ q + y.length + 1) := by
    rw [padWord_length]
    have hbd := padLen_unpad_budget_bound hc hcq y.length
    calc
      C' * ((padLen c q y.length) ^ c + padLen c q y.length + 1)
          ≤ C' * (3 * 8 ^ c * (y.length ^ q + y.length + 1)) := Nat.mul_le_mul_left _ hbd
      _ = (3 * 8 ^ c * C') * (y.length ^ q + y.length + 1) := by ring
      _ ≤ C_u * (y.length ^ q + y.length + 1) := Nat.mul_le_mul_right _ (by omega)
  have hprob :
      accProb (S.toMachine (cl.unpadTransducer m' C' c q)
        (fun n => C_u * (n ^ q + n + 1))) y (α_out y.length) =
      accProb (S.toMachine m' (fun n => C' * (n ^ c + n + 1)))
        (padWord c q y) (α' (padWord c q y).length) := by
    have h1 :
        accProb (S.toMachine (cl.unpadTransducer m' C' c q)
          (fun n => C_u * (n ^ q + n + 1))) y (α_out y.length) =
        accProb ⟨fun z β r => S.univProbSim (S.encode m') z β r
          (C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1)),
          fun _ => C_u * (y.length ^ q + y.length + 1)⟩
          (padWord c q y) (α' (padWord c q y).length) := by
      apply accProb_congr (by simp [ClockedProbModel.toMachine])
      intro r _
      simp only [ClockedProbModel.toMachine, ClockedProbModel.univProbSim, S.decode_encode]
      rw [hunpad_spec]
      have hα_same : α_out y.length = α' (padWord c q y).length := by
        simp [α_out, padWord_length]
      rw [hα_same]
      exact S.eval_coin_prefix m' (padWord c q y) (α' (padWord c q y).length) r (r.take _) _ (by simp)
    rw [h1]
    have huniv := univProbSim_accProb S (S.encode m')
      (fun _ => C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1))
      (fun _ => C_u * (y.length ^ q + y.length + 1))
      (fun _ => hTle_u) (padWord c q y) (α' (padWord c q y).length)
    rw [huniv]
    exact accProb_congr (by simp [ClockedProbModel.toMachine])
      (fun _ _ => by simp [ClockedProbModel.toMachine, S.decode_encode])
  rw [hprob]
  have hLy : L_pad (padWord c q y) = L y := by
    simp [L_pad, unpadWord_padWord]
  simpa [hLy] using hdec' (padWord c q y)

/-- **Translational Collapse for `BPTIME/1`:** if `BPTIME(n^{c+1})/1 ⊆ BPTIME(n^c)/1`, then
`BPTIME(n^d)/1 ⊆ BPTIME(n^c)/1` for every polynomial exponent `d ≥ c`. -/
theorem bptime1_translation_collapse {S : ClockedProbModel} (cl : HasFS04Closure S) {c : Nat}
    (hc : 1 ≤ c)
    (hcol : ∀ L, InBPTIME1 S (fun n => n ^ (c + 1)) L → InBPTIME1 S (fun n => n ^ c) L) :
    ∀ k L, InBPTIME1 S (fun n => n ^ (c + k)) L → InBPTIME1 S (fun n => n ^ c) L := by
  intro k
  induction k with
  | zero =>
      intro L hL
      simpa using hL
  | succ k ih =>
      intro L hL
      have hstep : InBPTIME1 S (fun n => n ^ (c + k)) L :=
        bptime1_pad_step cl hc (Nat.le_add_right c k) hcol (by simpa [Nat.add_assoc] using hL)
      exact ih L hstep

/-- **One-Bit-Preserving Padding Step (`RTIME/1`):** identical translational step for one-sided error. -/
theorem rtime1_pad_step {S : ClockedProbModel} (cl : HasFS04Closure S) {c q : Nat}
    (hc : 1 ≤ c) (hcq : c ≤ q)
    (hcol : ∀ L, InRTIME1 S (fun n => n ^ (c + 1)) L → InRTIME1 S (fun n => n ^ c) L)
    {L : BitWord → Bool} (hL : InRTIME1 S (fun n => n ^ (q + 1)) L) :
    InRTIME1 S (fun n => n ^ q) L := by
  rcases hL with ⟨m, C, α, hC, hαlen, hdec⟩
  let L_pad : BitWord → Bool := fun x =>
    match unpadWord c q x with
    | none => false
    | some y => L y
  let α_pad : Nat → BitWord := fun k =>
    match unpadLen c q k with
    | none => [false]
    | some n => α n
  have hα_pad_len : ∀ k, (α_pad k).length = 1 := fun k => by
    unfold α_pad
    cases unpadLen c q k with
    | none => rfl
    | some n => exact hαlen n
  obtain ⟨C_p, hCp, hpad_spec⟩ := cl.padTransducer_spec m C c q hC hc hcq
  have hL_pad_in : InRTIME1 S (fun n => n ^ (c + 1)) L_pad := by
    refine ⟨cl.padTransducer m C c q, C_p, α_pad, by omega, hα_pad_len, ?_⟩
    intro x
    cases hu : unpadWord c q x with
    | none =>
        have hdet :
            accProb (S.toMachine (cl.padTransducer m C c q)
              (fun n => C_p * (n ^ (c + 1) + n + 1))) x (α_pad x.length) = 0 := by
          simpa using accProb_of_deterministic
            (S.toMachine (cl.padTransducer m C c q) (fun n => C_p * (n ^ (c + 1) + n + 1)))
            x (α_pad x.length) false (fun r => by
              simp only [ClockedProbModel.toMachine]
              rw [hpad_spec, hu])
        simp only [L_pad, hu]
        rw [hdet]
        constructor
        · intro h; cases h
        · intro _; rfl
    | some y =>
        have hx_eq : x = padWord c q y := (unpadWord_eq_some_iff c q x y).mp hu
        have hx_len : x.length = padLen c q y.length := by rw [hx_eq, padWord_length]
        have hα_eq : α_pad x.length = α y.length := by
          unfold α_pad; rw [hx_len, unpadLen_padLen]
        have hTle : C * (y.length ^ (q + 1) + y.length + 1) ≤
            C_p * (x.length ^ (c + 1) + x.length + 1) := by
          have h1 : y.length ^ (q + 1) ≤ x.length ^ (c + 1) := by
            rw [hx_len]; exact pow_le_padLen_pow c q y.length
          have h2 : y.length < x.length := by
            rw [hx_len]; exact lt_padLen c q y.length
          exact Nat.mul_le_mul (by omega) (by omega)
        have hprob :
            accProb (S.toMachine (cl.padTransducer m C c q)
              (fun n => C_p * (n ^ (c + 1) + n + 1))) x (α_pad x.length) =
            accProb (S.toMachine m (fun n => C * (n ^ (q + 1) + n + 1))) y (α y.length) := by
          have h1 :
              accProb (S.toMachine (cl.padTransducer m C c q)
                (fun n => C_p * (n ^ (c + 1) + n + 1))) x (α_pad x.length) =
              accProb ⟨fun z β r => S.univProbSim (S.encode m) z β r
                (C * (y.length ^ (q + 1) + y.length + 1)),
                fun _ => C_p * (x.length ^ (c + 1) + x.length + 1)⟩ y (α y.length) := by
            apply accProb_congr (by simp [ClockedProbModel.toMachine])
            intro r _
            simp only [ClockedProbModel.toMachine, ClockedProbModel.univProbSim, S.decode_encode]
            rw [hpad_spec, hu, hα_eq]
            exact S.eval_coin_prefix m y (α y.length) r (r.take _) _ (by simp)
          rw [h1]
          have huniv := univProbSim_accProb S (S.encode m)
            (fun _ => C * (y.length ^ (q + 1) + y.length + 1))
            (fun _ => C_p * (x.length ^ (c + 1) + x.length + 1))
            (fun _ => hTle) y (α y.length)
          rw [huniv]
          exact accProb_congr (by simp [ClockedProbModel.toMachine])
            (fun _ _ => by simp [ClockedProbModel.toMachine, S.decode_encode])
        simp only [L_pad, hu]
        rw [hprob]
        exact hdec y
  obtain ⟨m', C', α', hC', hα'len, hdec'⟩ := hcol L_pad hL_pad_in
  obtain ⟨C_u, hCu, hunpad_spec⟩ := cl.unpadTransducer_spec m' C' c q hC' hc hcq
  let α_out : Nat → BitWord := fun n => α' (padLen c q n)
  have hα_out_len : ∀ n, (α_out n).length = 1 := fun n => hα'len (padLen c q n)
  refine ⟨cl.unpadTransducer m' C' c q, C_u, α_out, by omega, hα_out_len, ?_⟩
  intro y
  have hTle_u :
      C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1) ≤
      C_u * (y.length ^ q + y.length + 1) := by
    rw [padWord_length]
    have hbd := padLen_unpad_budget_bound hc hcq y.length
    calc
      C' * ((padLen c q y.length) ^ c + padLen c q y.length + 1)
          ≤ C' * (3 * 8 ^ c * (y.length ^ q + y.length + 1)) := Nat.mul_le_mul_left _ hbd
      _ = (3 * 8 ^ c * C') * (y.length ^ q + y.length + 1) := by ring
      _ ≤ C_u * (y.length ^ q + y.length + 1) := Nat.mul_le_mul_right _ (by omega)
  have hprob :
      accProb (S.toMachine (cl.unpadTransducer m' C' c q)
        (fun n => C_u * (n ^ q + n + 1))) y (α_out y.length) =
      accProb (S.toMachine m' (fun n => C' * (n ^ c + n + 1)))
        (padWord c q y) (α' (padWord c q y).length) := by
    have h1 :
        accProb (S.toMachine (cl.unpadTransducer m' C' c q)
          (fun n => C_u * (n ^ q + n + 1))) y (α_out y.length) =
        accProb ⟨fun z β r => S.univProbSim (S.encode m') z β r
          (C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1)),
          fun _ => C_u * (y.length ^ q + y.length + 1)⟩
          (padWord c q y) (α' (padWord c q y).length) := by
      apply accProb_congr (by simp [ClockedProbModel.toMachine])
      intro r _
      simp only [ClockedProbModel.toMachine, ClockedProbModel.univProbSim, S.decode_encode]
      rw [hunpad_spec]
      have hα_same : α_out y.length = α' (padWord c q y).length := by
        simp [α_out, padWord_length]
      rw [hα_same]
      exact S.eval_coin_prefix m' (padWord c q y) (α' (padWord c q y).length) r (r.take _) _ (by simp)
    rw [h1]
    have huniv := univProbSim_accProb S (S.encode m')
      (fun _ => C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1))
      (fun _ => C_u * (y.length ^ q + y.length + 1))
      (fun _ => hTle_u) (padWord c q y) (α' (padWord c q y).length)
    rw [huniv]
    exact accProb_congr (by simp [ClockedProbModel.toMachine])
      (fun _ _ => by simp [ClockedProbModel.toMachine, S.decode_encode])
  rw [hprob]
  have hLy : L_pad (padWord c q y) = L y := by simp [L_pad, unpadWord_padWord]
  simpa [hLy] using hdec' (padWord c q y)

/-- **Translational Collapse for `RTIME/1`:** if `RTIME(n^{c+1})/1 ⊆ RTIME(n^c)/1`, then
`RTIME(n^d)/1 ⊆ RTIME(n^c)/1` for every polynomial exponent `d ≥ c`. -/
theorem rtime1_translation_collapse {S : ClockedProbModel} (cl : HasFS04Closure S) {c : Nat}
    (hc : 1 ≤ c)
    (hcol : ∀ L, InRTIME1 S (fun n => n ^ (c + 1)) L → InRTIME1 S (fun n => n ^ c) L) :
    ∀ k L, InRTIME1 S (fun n => n ^ (c + k)) L → InRTIME1 S (fun n => n ^ c) L := by
  intro k
  induction k with
  | zero => intro L hL; simpa using hL
  | succ k ih =>
      intro L hL
      exact ih L (rtime1_pad_step cl hc (Nat.le_add_right c k) hcol (by simpa [Nat.add_assoc] using hL))

/-! ## Section 3: Fortnow–Santhanam Main Theorems (`BPTIME/1`, `PromiseBPTIME`, `BPTIME/a`, `RTIME/1`, `ZPTIME/1`) -/

/-- **Fortnow–Santhanam Binary-Tree Separation (`BPTIME(n^c)/1 ⊊ BPTIME(n^{treeExp c})/1`):**
explicit separating language `fs04TreeDiagLang` witnessed directly by `cl.treeDiagCode c`. -/
theorem fs04_bptime_one_bit_tree_separation {S : ClockedProbModel} (cl : HasFS04Closure S)
    {c : Nat} (hc : 1 ≤ c) :
    ∃ L : BitWord → Bool,
      InBPTIME1 S (fun n => n ^ treeExp c) L ∧
      ¬ InBPTIME1 S (fun n => n ^ c) L := by
  obtain ⟨C_t, hCt, hspec⟩ := cl.treeDiagCode_spec c hc
  let T_hi : Nat → Nat := fun n => C_t * (n ^ treeExp c + n + 1)
  have hdom : ∀ e j (b : Bool) (s' : BitWord),
      j < treeDepth c e → (b :: s').length = treeDepth c e - j →
      stageConst e * ((treeNodeLen c e (j + 1) s') ^ c + treeNodeLen c e (j + 1) s' + 1) ≤
        T_hi (treeNodeLen c e j (b :: s')) := by
    intro e j b s' hj hs
    have h1 := treeParent_time_bound hc hj hs
    have h2 : (treeNodeLen c e j (b :: s')) ^ treeExp c ≤
        C_t * ((treeNodeLen c e j (b :: s')) ^ treeExp c + treeNodeLen c e j (b :: s') + 1) := by
      have : (treeNodeLen c e j (b :: s')) ^ treeExp c ≤
          (treeNodeLen c e j (b :: s')) ^ treeExp c + treeNodeLen c e j (b :: s') + 1 := by omega
      exact le_trans this (Nat.le_mul_of_pos_left _ hCt)
    exact le_trans h1 h2
  refine ⟨fs04TreeDiagLang S c T_hi, ?_, fs04TreeDiag_not_in_lower S hc T_hi hdom⟩
  refine ⟨cl.treeDiagCode c, C_t, fs04TreeDiagAdvice S c, hCt,
    fs04TreeDiagAdvice_length S c, ?_⟩
  intro x
  have hprob :
      accProb (S.toMachine (cl.treeDiagCode c) T_hi) x (fs04TreeDiagAdvice S c x.length) =
      accProb (fs04TreeDiagMachine S c T_hi) x (fs04TreeDiagAdvice S c x.length) :=
    accProb_congr rfl fun r _ => hspec x (fs04TreeDiagAdvice S c x.length) r
  rw [hprob]
  exact fs04TreeDiag_decidesBPP S hc T_hi hdom x

/-- **Fortnow–Santhanam Main Theorem 1 (`fs04_bptime_one_bit_hierarchy`, FOCS 2004):**
for every `c ≥ 1`, `BPTIME(n^c)/1 ⊊ BPTIME(n^{c+1})/1` (strict inclusion!). -/
theorem fs04_bptime_one_bit_hierarchy {S : ClockedProbModel} (cl : HasFS04Closure S)
    {c : Nat} (hc : 1 ≤ c) :
    (∀ L, InBPTIME1 S (fun n => n ^ c) L → InBPTIME1 S (fun n => n ^ (c + 1)) L) ∧
    (∃ L : BitWord → Bool,
      InBPTIME1 S (fun n => n ^ (c + 1)) L ∧ ¬ InBPTIME1 S (fun n => n ^ c) L) := by
  constructor
  · intro L hL
    exact inBPTIMEAdvice_mono cl ⟨1, le_rfl, poly_le_of_exp_le (Nat.le_succ c)⟩ hL
  · by_contra hno
    have hcol : ∀ L, InBPTIME1 S (fun n => n ^ (c + 1)) L → InBPTIME1 S (fun n => n ^ c) L := by
      intro L hL
      by_contra hnot
      exact hno ⟨L, hL, hnot⟩
    obtain ⟨L, hLhi, hLnot⟩ := fs04_bptime_one_bit_tree_separation cl hc
    have hcle : c ≤ treeExp c := by
      unfold treeExp
      have hα := four_le_treeAlpha hc
      nlinarith
    have hLlo : InBPTIME1 S (fun n => n ^ c) L := by
      have h1 := bptime1_translation_collapse cl hc hcol (treeExp c - c) L
      have hadd : c + (treeExp c - c) = treeExp c := by omega
      rw [hadd] at h1
      exact h1 hLhi
    exact hLnot hLlo

/-- **Polynomial-Gap `1`-Bit Hierarchy:** `BPTIME(n^c)/1 ⊊ BPTIME(n^d)/1` for all `1 ≤ c < d`. -/
theorem fs04_bptime_poly_gap_hierarchy {S : ClockedProbModel} (cl : HasFS04Closure S)
    {c d : Nat} (hc : 1 ≤ c) (hcd : c < d) :
    (∀ L, InBPTIME1 S (fun n => n ^ c) L → InBPTIME1 S (fun n => n ^ d) L) ∧
    (∃ L : BitWord → Bool, InBPTIME1 S (fun n => n ^ d) L ∧ ¬ InBPTIME1 S (fun n => n ^ c) L) := by
  constructor
  · intro L hL
    exact inBPTIMEAdvice_mono cl ⟨1, le_rfl, poly_le_of_exp_le (le_of_lt hcd)⟩ hL
  · obtain ⟨L, hLc1, hLnot⟩ := (fs04_bptime_one_bit_hierarchy cl hc).2
    refine ⟨L, inBPTIMEAdvice_mono cl ⟨1, le_rfl, poly_le_of_exp_le hcd⟩ hLc1, hLnot⟩

/-- **General Time-Constructible Sandwich Corollary:** for any time bounds `t, t'` with
`t(n) ≤ O(n^c)` and `n^{c+1} ≤ O(t'(n))`, `BPTIME(t)/1 ⊊ BPTIME(t')/1`. -/
theorem fs04_bptime_general_one_bit_hierarchy {S : ClockedProbModel} (cl : HasFS04Closure S)
    {c : Nat} (hc : 1 ≤ c) {t t' : Nat → Nat}
    (ht : ∃ K₁ ≥ 1, ∀ n, t n ≤ K₁ * (n ^ c + n + 1))
    (ht' : ∃ K₂ ≥ 1, ∀ n, n ^ (c + 1) ≤ K₂ * (t' n + n + 1)) :
    ∃ L : BitWord → Bool, InBPTIME1 S t' L ∧ ¬ InBPTIME1 S t L := by
  obtain ⟨L, hLc1, hLnot⟩ := (fs04_bptime_one_bit_hierarchy cl hc).2
  refine ⟨L, inBPTIMEAdvice_mono cl ht' hLc1, fun hLt => hLnot (inBPTIMEAdvice_mono cl ht hLt)⟩

/-- **Fortnow–Santhanam Main Theorem 2a (`fs04_promise_bptime_hierarchy`):**
unconditional advice-free (`0` bits of advice!) strict hierarchy
`PromiseBPTIME(n^c) ⊊ PromiseBPTIME(n^{c+1})` for every `c ≥ 1`. -/
theorem fs04_promise_bptime_hierarchy {S : ClockedProbModel} (cl : HasFS04Closure S)
    {c : Nat} (hc : 1 ≤ c) :
    (∀ P, InPromiseBPTIME S (fun n => n ^ c) P → InPromiseBPTIME S (fun n => n ^ (c + 1)) P) ∧
    (∃ P : PromiseProblem,
      InPromiseBPTIME S (fun n => n ^ (c + 1)) P ∧ ¬ InPromiseBPTIME S (fun n => n ^ c) P) := by
  constructor
  · intro P hP
    exact inPromiseBPTIME_mono cl ⟨1, le_rfl, poly_le_of_exp_le (Nat.le_succ c)⟩ hP
  · obtain ⟨C_d, hCd, hspec⟩ := cl.promiseDiagCode_spec c hc
    let T_hi : Nat → Nat := fun n => C_d * (n ^ (c + 1) + n + 1)
    have hdom : ∀ e n, linStart c e ≤ n → n < linEnd c e →
        stageConst e * ((n + 1) ^ c + (n + 1) + 1) ≤ T_hi n := by
      intro e n hlo _
      have h1 := linInterval_step_dom hc e n hlo
      have h2 : n ^ (c + 1) ≤ C_d * (n ^ (c + 1) + n + 1) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ hCd)
      exact le_trans h1 h2
    refine ⟨promiseDiagProblem S c T_hi, ?_, promiseDiag_not_in_lower S c T_hi hdom⟩
    refine ⟨cl.promiseDiagCode c, C_d, hCd, fun x => ?_⟩
    have hprob :
        accProb (S.toMachine (cl.promiseDiagCode c) T_hi) x [] =
        accProb (promiseDiagMachine S c T_hi) x [] :=
      accProb_congr rfl fun r _ => hspec x [] r
    rw [hprob]
    exact promiseDiagMachine_solves S c T_hi x

/-- **Fortnow–Santhanam Main Theorem 2b (`fs04_bptime_advice_tradeoff`):**
unconditional strict separation `BPTIME(n^c)/a ⊊ BPTIME(n^{c+1})/(a + 1)` for every `c ≥ 1`
and `a ≤ linStart c 0` (specializing at `a = 0` to `BPTIME(n^c) ⊊ BPTIME(n^{c+1})/1`). -/
theorem fs04_bptime_advice_tradeoff {S : ClockedProbModel} (cl : HasFS04Closure S)
    {c a : Nat} (hc : 1 ≤ c) (ha : a ≤ linStart c 0) :
    ∃ L : BitWord → Bool,
      InBPTIMEAdvice S (fun n => n ^ (c + 1)) (fun _ => a + 1) L ∧
      ¬ InBPTIMEAdvice S (fun n => n ^ c) (fun _ => a) L := by
  obtain ⟨C_s, hCs, hspec⟩ := cl.adviceStepCode_spec c a hc
  let T_hi : Nat → Nat := fun n => C_s * (n ^ (c + 1) + n + 1)
  have hdom : ∀ e n, linStart c e ≤ n → n < linEnd c e →
      stageConst e * ((n + 1) ^ c + (n + 1) + 1) ≤ T_hi n := by
    intro e n hlo _
    have h1 := linInterval_step_dom hc e n hlo
    have h2 : n ^ (c + 1) ≤ C_s * (n ^ (c + 1) + n + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ hCs)
    exact le_trans h1 h2
  have ha_all : ∀ e, a ≤ linStart c e := fun e =>
    le_trans ha ((linStart_strictMono c).monotone (Nat.zero_le e))
  refine ⟨adviceStepLang S c a T_hi, ?_, adviceStepDiag_not_in_lower S c a T_hi ha_all⟩
  refine ⟨cl.adviceStepCode c a, C_s, adviceStepAdvice S c a T_hi, hCs,
    adviceStepAdvice_length S c a T_hi, fun x => ?_⟩
  have hprob :
      accProb (S.toMachine (cl.adviceStepCode c a) T_hi) x (adviceStepAdvice S c a T_hi x.length) =
      accProb (adviceStepDiagMachine S c a T_hi) x (adviceStepAdvice S c a T_hi x.length) :=
    accProb_congr rfl fun r _ => hspec x (adviceStepAdvice S c a T_hi x.length) r
  rw [hprob]
  exact adviceStepDiag_decidesBPP S c a T_hi hdom x

/-- **Bonus Corollary (`fs04_rtime_one_bit_hierarchy`):** unconditional one-sided error
one-bit advice hierarchy `RTIME(n^c)/1 ⊊ RTIME(n^{c+1})/1` for every `c ≥ 1`. -/
theorem fs04_rtime_one_bit_hierarchy {S : ClockedProbModel} (cl : HasFS04Closure S)
    {c : Nat} (hc : 1 ≤ c) :
    (∀ L, InRTIME1 S (fun n => n ^ c) L → InRTIME1 S (fun n => n ^ (c + 1)) L) ∧
    (∃ L : BitWord → Bool,
      InRTIME1 S (fun n => n ^ (c + 1)) L ∧ ¬ InRTIME1 S (fun n => n ^ c) L) := by
  constructor
  · intro L hL
    exact inRTIMEAdvice_mono cl ⟨1, le_rfl, poly_le_of_exp_le (Nat.le_succ c)⟩ hL
  · by_contra hno
    have hcol : ∀ L, InRTIME1 S (fun n => n ^ (c + 1)) L → InRTIME1 S (fun n => n ^ c) L := by
      intro L hL
      by_contra hnot
      exact hno ⟨L, hL, hnot⟩
    obtain ⟨C_t, hCt, hspec⟩ := cl.treeDiagCode_spec c hc
    let T_hi : Nat → Nat := fun n => C_t * (n ^ treeExp c + n + 1)
    have hdom : ∀ e j (b : Bool) (s' : BitWord),
        j < treeDepth c e → (b :: s').length = treeDepth c e - j →
        stageConst e * ((treeNodeLen c e (j + 1) s') ^ c + treeNodeLen c e (j + 1) s' + 1) ≤
          T_hi (treeNodeLen c e j (b :: s')) := by
      intro e j b s' hj hs
      have h1 := treeParent_time_bound hc hj hs
      have h2 : (treeNodeLen c e j (b :: s')) ^ treeExp c ≤
          C_t * ((treeNodeLen c e j (b :: s')) ^ treeExp c + treeNodeLen c e j (b :: s') + 1) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ hCt)
      exact le_trans h1 h2
    have hLhi : InRTIME1 S (fun n => n ^ treeExp c) (fs04TreeDiagLangRP S c T_hi) := by
      refine ⟨cl.treeDiagCode c, C_t, fs04TreeDiagAdviceRP S c, hCt,
        fs04TreeDiagAdviceRP_length S c, fun x => ?_⟩
      have hprob :
          accProb (S.toMachine (cl.treeDiagCode c) T_hi) x (fs04TreeDiagAdviceRP S c x.length) =
          accProb (fs04TreeDiagMachine S c T_hi) x (fs04TreeDiagAdviceRP S c x.length) :=
        accProb_congr rfl fun r _ => hspec x (fs04TreeDiagAdviceRP S c x.length) r
      rw [hprob]
      exact fs04TreeDiagRP_decidesRP S hc T_hi hdom x
    have hLnot := fs04TreeDiagRP_not_in_lower S hc T_hi hdom
    have hcle : c ≤ treeExp c := by
      unfold treeExp; have := four_le_treeAlpha hc; nlinarith
    have hLlo : InRTIME1 S (fun n => n ^ c) (fs04TreeDiagLangRP S c T_hi) := by
      have h1 := rtime1_translation_collapse cl hc hcol (treeExp c - c)
        (fs04TreeDiagLangRP S c T_hi)
      have hadd : c + (treeExp c - c) = treeExp c := by omega
      rw [hadd] at h1
      exact h1 hLhi
    exact hLnot hLlo

/-! ### Zero-Error `ZPTIME(n^c)/1 ⊊ ZPTIME(n^{c+1})/1` Hierarchy -/

/-- Exact preservation of `zpDecideProb` and zero-error consistency when embedding a
`ClockedZPPModel` machine `m` from budget `T` into a larger budget `T' ≥ T`. -/
theorem zp_embed_preserves {S : ClockedZPPModel} (m : S.Code) (T T' : Nat → Nat)
    (hT : ∀ n, T n ≤ T' n) (x α : BitWord) :
    let M₁ := S.toMachine m T
    let M₂ : ZPAdviceMachine := ⟨fun z β r => S.eval m z β (r.take (T z.length)) (T z.length), T'⟩
    zpDecideProb M₂ x α = zpDecideProb M₁ x α ∧
    (∀ r₂ : Fin (2 ^ T' x.length), ∃ r₁ : Fin (2 ^ T x.length),
      M₂.run x α (bitsOfFin (T' x.length) r₂) = M₁.run x α (bitsOfFin (T x.length) r₁)) := by
  intro M₁ M₂
  set t := T x.length
  set t' := T' x.length
  have hle : t ≤ t' := hT x.length
  set k := t' - t
  have hsplit : t' = t + k := by omega
  have hpow : 2 ^ t' = 2 ^ t * 2 ^ k := by rw [hsplit, Nat.pow_add]
  let e : Fin (2 ^ t') ≃ Fin (2 ^ t) × Fin (2 ^ k) :=
    { toFun := fun r =>
        (⟨r.val % 2 ^ t, Nat.mod_lt _ (Nat.two_pow_pos t)⟩,
         ⟨r.val / 2 ^ t, Nat.div_lt_of_lt_mul (hpow ▸ r.isLt)⟩)
      invFun := fun p =>
        ⟨p.1.val + 2 ^ t * p.2.val, by
          rw [hpow]
          have h1 := p.1.isLt
          have h2 := p.2.isLt
          have hmul : 2 ^ t * p.2.val + 2 ^ t ≤ 2 ^ t * 2 ^ k := by
            calc 2 ^ t * p.2.val + 2 ^ t = 2 ^ t * (p.2.val + 1) := by ring
            _ ≤ 2 ^ t * 2 ^ k := Nat.mul_le_mul_left _ h2
          omega⟩
      left_inv := fun r => by ext; simp only; have := Nat.div_add_mod r.val (2 ^ t); omega
      right_inv := fun p => by
        ext
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
        · simp [Nat.add_mul_div_left _ _ (Nat.two_pow_pos t), Nat.div_eq_of_lt p.1.isLt] }
  have htake : ∀ r : Fin (2 ^ t'), (bitsOfFin t' r).take t = bitsOfFin t (e r).1 := by
    intro r
    apply List.ext_getElem
    · simp [bitsOfFin_length, Nat.min_eq_left hle]
    · intro j hj₁ hj₂
      have hjt : j < t := by simpa [bitsOfFin_length] using hj₂
      simp only [List.getElem_take, bitsOfFin, List.getElem_ofFn]
      change r.val.testBit j = (r.val % 2 ^ t).testBit j
      rw [Nat.testBit_mod_two_pow, decide_eq_true hjt, Bool.true_and]
  constructor
  · have hcard : zpDecideCount M₂ x α = zpDecideCount M₁ x α * 2 ^ k := by
      unfold zpDecideCount
      have hbij :
          (Finset.univ.filter fun r : Fin (2 ^ t') =>
            (S.eval m x α ((bitsOfFin t' r).take t) t).isSome = true).card =
          ((Finset.univ.filter fun r₀ : Fin (2 ^ t) =>
            (S.eval m x α (bitsOfFin t r₀) t).isSome = true) ×ˢ
            (Finset.univ : Finset (Fin (2 ^ k)))).card := by
        refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          rwa [htake r] at hr
        · intro r₁ _ r₂ _ h; exact e.injective h
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [htake (e.symm p), e.apply_symm_apply p]
          exact hp
      have h1 :
          (Finset.univ.filter fun r : Fin (2 ^ M₂.timeBound x.length) =>
            (M₂.run x α (bitsOfFin (M₂.timeBound x.length) r)).isSome = true).card =
          (Finset.univ.filter fun r : Fin (2 ^ t') =>
            (S.eval m x α ((bitsOfFin t' r).take t) t).isSome = true).card := rfl
      have h2 :
          (Finset.univ.filter fun r : Fin (2 ^ M₁.timeBound x.length) =>
            (M₁.run x α (bitsOfFin (M₁.timeBound x.length) r)).isSome = true).card =
          (Finset.univ.filter fun r₀ : Fin (2 ^ t) =>
            (S.eval m x α (bitsOfFin t r₀) t).isSome = true).card := rfl
      rw [h1, h2, hbij, Finset.card_product]
      simp
    unfold zpDecideProb
    rw [hcard]
    have hpowq : (2 ^ t' : ℚ) = (2 ^ t : ℚ) * (2 ^ k : ℚ) := by exact_mod_cast hpow
    have h2k_ne : (2 ^ k : ℚ) ≠ 0 := ne_of_gt (two_pow_pos_rat k)
    change ((zpDecideCount M₁ x α * 2 ^ k : Nat) : ℚ) / (2 ^ t' : ℚ) =
      (zpDecideCount M₁ x α : ℚ) / (2 ^ t : ℚ)
    rw [hpowq]
    push_cast
    field_simp [h2k_ne]
  · intro r₂
    refine ⟨(e r₂).1, ?_⟩
    simp only [M₂, M₁, ClockedZPPModel.toMachine]
    rw [htake r₂]

/-- Zero-error binary-tree delayed-diagonalization semantic machine (`ZPTIME/1`). -/
def fs04TreeDiagZPPMachine (S : ClockedZPPModel) (c : Nat) (T_hi : Nat → Nat) :
    ZPAdviceMachine where
  run := fun x α r =>
    match decodeTreeCoord c x.length with
    | none => some false
    | some coord =>
        let e := coord.stage
        let j := coord.level
        let s := coord.suffix
        let K := treeDepth c e
        let i := stageCode e
        let C := stageConst e
        match s with
        | [] =>
            if j = K then
              let b₀ := x.headD false
              let s_leaf := (x.drop 1).take K
              let v := treeNodeLen c e 0 s_leaf
              let t₀ := C * (v ^ c + v + 1)
              some !(zpScanAnswer (S.toMachine (S.decode i) (fun _ => t₀)) (x.take v) [b₀])
            else some false
        | b :: s' =>
            match α with
            | [true] =>
                let m := treeNodeLen c e (j + 1) s'
                let x' := x ++ List.replicate (m - x.length) true
                let tNext := C * (m ^ c + m + 1)
                S.eval (S.decode i) x' [b] (r.take tNext) tNext
            | _ => some false
  timeBound := T_hi

/-- One-bit advice for `ZPTIME/1` binary-tree diagonalization: selects `[true]` iff `M_i(·, [b])`
satisfies `HasZPPPromiseAt` on every parent-length word. -/
noncomputable def fs04TreeDiagAdviceZPP (S : ClockedZPPModel) (c : Nat) (n : Nat) : BitWord :=
  match decodeTreeCoord c n with
  | none => [false]
  | some coord =>
      match coord.suffix with
      | [] => [false]
      | b :: s' =>
          let e := coord.stage
          let m := treeNodeLen c e (coord.level + 1) s'
          let M_par := S.toMachine (S.decode (stageCode e))
            (fun _ => stageConst e * (m ^ c + m + 1))
          open scoped Classical in
          if ∀ x' : BitWord, x'.length = m → HasZPPPromiseAt M_par x' [b]
          then [true] else [false]

/-- Exact length `1` for `fs04TreeDiagAdviceZPP`. -/
theorem fs04TreeDiagAdviceZPP_length (S : ClockedZPPModel) (c n : Nat) :
    (fs04TreeDiagAdviceZPP S c n).length = 1 := by
  unfold fs04TreeDiagAdviceZPP
  cases decodeTreeCoord c n with
  | none => rfl
  | some coord =>
      dsimp only
      cases coord.suffix with
      | nil => rfl
      | cons b s' => dsimp only; split_ifs <;> rfl

/-- Target language decided by `fs04TreeDiagZPPMachine` with `1`-bit advice. -/
noncomputable def fs04TreeDiagLangZPP (S : ClockedZPPModel) (c : Nat) (T_hi : Nat → Nat)
    (x : BitWord) : Bool :=
  zpScanAnswer (fs04TreeDiagZPPMachine S c T_hi) x (fs04TreeDiagAdviceZPP S c x.length)

/-- Elementary closure capabilities for a `ClockedZPPModel`. -/
structure HasFS04ZPPClosure (S : ClockedZPPModel) where
  -- Clock-widening wrapper for `ClockedZPPModel`.
  clockWiden : S.Code → (Nat → Nat) → Nat → S.Code
  -- Exact kernel specification of `clockWiden`.
  clockWiden_spec : ∀ (m : S.Code) (T₁ T₂ : Nat → Nat) (C K : Nat),
    1 ≤ C → 1 ≤ K → (∀ n, T₁ n ≤ K * (T₂ n + n + 1)) →
    ∃ C' : Nat, 1 ≤ C' ∧
      (∀ n, C * (T₁ n + n + 1) ≤ C' * (T₂ n + n + 1)) ∧
      ∀ x α r,
        S.eval (clockWiden m T₁ C) x α r (C' * (T₂ x.length + x.length + 1)) =
        S.eval m x α (r.take (C * (T₁ x.length + x.length + 1)))
          (C * (T₁ x.length + x.length + 1))
  -- Padding transducer for `ClockedZPPModel`.
  padTransducer : S.Code → Nat → Nat → Nat → S.Code
  -- Exact kernel specification of `padTransducer`.
  padTransducer_spec : ∀ (m : S.Code) (C c q : Nat), 1 ≤ C → 1 ≤ c → c ≤ q →
    ∃ C_p : Nat, C + 1 ≤ C_p ∧
      ∀ x α r,
        S.eval (padTransducer m C c q) x α r (C_p * (x.length ^ (c + 1) + x.length + 1)) =
        match unpadWord c q x with
        | none => some false
        | some y => S.eval m y α r (C * (y.length ^ (q + 1) + y.length + 1))
  -- Unpadding transducer for `ClockedZPPModel`.
  unpadTransducer : S.Code → Nat → Nat → Nat → S.Code
  -- Exact kernel specification of `unpadTransducer`.
  unpadTransducer_spec : ∀ (m : S.Code) (C c q : Nat), 1 ≤ C → 1 ≤ c → c ≤ q →
    ∃ C_u : Nat, 3 * 8 ^ c * C + 1 ≤ C_u ∧
      ∀ y α r,
        S.eval (unpadTransducer m C c q) y α r (C_u * (y.length ^ q + y.length + 1)) =
        S.eval m (padWord c q y) α r (C * ((padWord c q y).length ^ c + (padWord c q y).length + 1))
  -- Universal `1`-bit binary-tree delayed-diagonalization program for `ZPTIME/1`.
  treeDiagCode : Nat → S.Code
  -- Exact kernel specification of `treeDiagCode`.
  treeDiagCode_spec : ∀ c : Nat, 1 ≤ c →
    ∃ C_t : Nat, 1 ≤ C_t ∧
      ∀ x α r,
        S.eval (treeDiagCode c) x α r (C_t * (x.length ^ treeExp c + x.length + 1)) =
        (fs04TreeDiagZPPMachine S c (fun n => C_t * (n ^ treeExp c + n + 1))).run x α r

/-- Congruence of `zpDecideProb` across `ZPAdviceMachine`s with matching time bounds and kernels. -/
private theorem zpDecideProb_congr {M₁ M₂ : ZPAdviceMachine} {x₁ x₂ α₁ α₂ : BitWord}
    (ht : M₁.timeBound x₁.length = M₂.timeBound x₂.length)
    (hrun : ∀ r : BitWord, r.length = M₁.timeBound x₁.length →
      M₁.run x₁ α₁ r = M₂.run x₂ α₂ r) :
    zpDecideProb M₁ x₁ α₁ = zpDecideProb M₂ x₂ α₂ := by
  have hcnt : zpDecideCount M₁ x₁ α₁ = zpDecideCount M₂ x₂ α₂ := by
    unfold zpDecideCount
    refine Finset.card_bij
      (fun r _ => ⟨r.val, by rw [← ht]; exact r.isLt⟩) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hbits :
          bitsOfFin (M₂.timeBound x₂.length) ⟨r.val, by rw [← ht]; exact r.isLt⟩ =
          bitsOfFin (M₁.timeBound x₁.length) r := by
        apply List.ext_getElem
        · simp [bitsOfFin_length, ht]
        · intro j _ _; simp [bitsOfFin]
      rw [hbits, ← hrun _ (bitsOfFin_length _ r)]
      exact hr
    · intro r₁ _ r₂ _ heq
      ext
      exact congrArg (Fin.val : Fin (2 ^ M₂.timeBound x₂.length) → Nat) heq
    · intro r₂ hr₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₂
      refine ⟨⟨r₂.val, by rw [ht]; exact r₂.isLt⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hbits :
          bitsOfFin (M₁.timeBound x₁.length) ⟨r₂.val, by rw [ht]; exact r₂.isLt⟩ =
          bitsOfFin (M₂.timeBound x₂.length) r₂ := by
        apply List.ext_getElem
        · simp [bitsOfFin_length, ht]
        · intro j _ _; simp [bitsOfFin]
      rw [hrun _ (bitsOfFin_length _ _), hbits]
      exact hr₂
  unfold zpDecideProb
  rw [hcnt, ht]

/-- If a `ZPAdviceMachine` deterministically outputs `some b` on all coins, it satisfies
`HasZPPPromiseAt` and `zpScanAnswer = b`. -/
private theorem zp_of_deterministic (M : ZPAdviceMachine) (x α : BitWord) (b : Bool)
    (h : ∀ r : Fin (2 ^ M.timeBound x.length),
      M.run x α (bitsOfFin (M.timeBound x.length) r) = some b) :
    HasZPPPromiseAt M x α ∧ zpScanAnswer M x α = b := by
  have hprob : zpDecideProb M x α = 1 := by
    have hcnt : zpDecideCount M x α = 2 ^ M.timeBound x.length := by
      unfold zpDecideCount
      have hf :
          (Finset.univ.filter fun r : Fin (2 ^ M.timeBound x.length) =>
            (M.run x α (bitsOfFin (M.timeBound x.length) r)).isSome = true) = Finset.univ := by
        ext r
        simp [h r]
      rw [hf]
      simp
    unfold zpDecideProb
    rw [hcnt]
    push_cast
    exact div_self (ne_of_gt (two_pow_pos_rat _))
  have hprom : HasZPPPromiseAt M x α := by
    refine ⟨fun r₁ r₂ b₁ b₂ h₁ h₂ => ?_, by rw [hprob]; norm_num⟩
    rw [h r₁] at h₁
    rw [h r₂] at h₂
    cases h₁; cases h₂; rfl
  obtain ⟨r, hr⟩ := zpScanAnswer_agrees hprom
  rw [h r] at hr
  cases hr
  exact ⟨hprom, rfl⟩

/-- Monotonicity of `InZPTIMEAdvice` under `HasFS04ZPPClosure`. -/
theorem inZPTIMEAdvice_mono {S : ClockedZPPModel} (cl : HasFS04ZPPClosure S)
    {T₁ T₂ a : Nat → Nat} {L : BitWord → Bool}
    (hT : ∃ K ≥ 1, ∀ n, T₁ n ≤ K * (T₂ n + n + 1))
    (hL : InZPTIMEAdvice S T₁ a L) :
    InZPTIMEAdvice S T₂ a L := by
  rcases hT with ⟨K, hK, hle⟩
  rcases hL with ⟨m, C, α, hC, hαlen, hdec⟩
  obtain ⟨C', hC', hdom, hspec⟩ := cl.clockWiden_spec m T₁ T₂ C K hC hK hle
  refine ⟨cl.clockWiden m T₁ C, C', α, hC', hαlen, fun x => ?_⟩
  have hemb := zp_embed_preserves m (fun n => C * (T₁ n + n + 1)) (fun n => C' * (T₂ n + n + 1))
    hdom x (α x.length)
  have hprob :
      zpDecideProb (S.toMachine (cl.clockWiden m T₁ C) (fun n => C' * (T₂ n + n + 1))) x (α x.length) =
      zpDecideProb (S.toMachine m (fun n => C * (T₁ n + n + 1))) x (α x.length) := by
    rw [← hemb.1]
    exact zpDecideProb_congr rfl (fun r _ => hspec x (α x.length) r)
  refine ⟨fun r b hr => ?_, by rw [hprob]; exact (hdec x).2⟩
  obtain ⟨r₁, hr₁⟩ := hemb.2 r
  have hr' : (S.toMachine m (fun n => C * (T₁ n + n + 1))).run x (α x.length)
      (bitsOfFin (C * (T₁ x.length + x.length + 1)) r₁) = some b := by
    rw [← hr₁]
    simpa [ClockedZPPModel.toMachine, hspec] using hr
  exact (hdec x).1 r₁ b hr'

/-- **One-Bit-Preserving Padding Step (`ZPTIME/1`):** if
`InZPTIME1 S (n^{c+1}) ⊆ InZPTIME1 S (n^c)`, then `InZPTIME1 S (n^{q+1}) ⊆ InZPTIME1 S (n^q)`. -/
theorem zptime1_pad_step {S : ClockedZPPModel} (cl : HasFS04ZPPClosure S) {c q : Nat}
    (hc : 1 ≤ c) (hcq : c ≤ q)
    (hcol : ∀ L, InZPTIME1 S (fun n => n ^ (c + 1)) L → InZPTIME1 S (fun n => n ^ c) L)
    {L : BitWord → Bool} (hL : InZPTIME1 S (fun n => n ^ (q + 1)) L) :
    InZPTIME1 S (fun n => n ^ q) L := by
  rcases hL with ⟨m, C, α, hC, hαlen, hdec⟩
  let L_pad : BitWord → Bool := fun x =>
    match unpadWord c q x with
    | none => false
    | some y => L y
  let α_pad : Nat → BitWord := fun k =>
    match unpadLen c q k with
    | none => [false]
    | some n => α n
  have hα_pad_len : ∀ k, (α_pad k).length = 1 := fun k => by
    unfold α_pad
    cases unpadLen c q k with
    | none => rfl
    | some n => exact hαlen n
  obtain ⟨C_p, hCp, hpad_spec⟩ := cl.padTransducer_spec m C c q hC hc hcq
  have hL_pad_in : InZPTIME1 S (fun n => n ^ (c + 1)) L_pad := by
    refine ⟨cl.padTransducer m C c q, C_p, α_pad, by omega, hα_pad_len, fun x => ?_⟩
    cases hu : unpadWord c q x with
    | none =>
        have hdet := zp_of_deterministic
          (S.toMachine (cl.padTransducer m C c q) (fun n => C_p * (n ^ (c + 1) + n + 1)))
          x (α_pad x.length) false (fun r => by
            simp only [ClockedZPPModel.toMachine]
            rw [hpad_spec, hu])
        refine ⟨fun r b hr => ?_, hdet.1.2⟩
        simp only [ClockedZPPModel.toMachine, hpad_spec, hu] at hr
        cases hr
        simp [L_pad, hu]
    | some y =>
        have hx_eq : x = padWord c q y := (unpadWord_eq_some_iff c q x y).mp hu
        have hx_len : x.length = padLen c q y.length := by rw [hx_eq, padWord_length]
        have hα_eq : α_pad x.length = α y.length := by
          unfold α_pad; rw [hx_len, unpadLen_padLen]
        have hTle : C * (y.length ^ (q + 1) + y.length + 1) ≤
            C_p * (x.length ^ (c + 1) + x.length + 1) := by
          have h1 : y.length ^ (q + 1) ≤ x.length ^ (c + 1) := by
            rw [hx_len]; exact pow_le_padLen_pow c q y.length
          have h2 : y.length < x.length := by rw [hx_len]; exact lt_padLen c q y.length
          exact Nat.mul_le_mul (by omega) (by omega)
        have hemb := zp_embed_preserves m (fun _ => C * (y.length ^ (q + 1) + y.length + 1))
          (fun _ => C_p * (x.length ^ (c + 1) + x.length + 1)) (fun _ => hTle) y (α y.length)
        have hprob_eq :
            zpDecideProb (S.toMachine (cl.padTransducer m C c q)
              (fun n => C_p * (n ^ (c + 1) + n + 1))) x (α_pad x.length) =
            zpDecideProb (S.toMachine m (fun n => C * (n ^ (q + 1) + n + 1))) y (α y.length) := by
          have h1 :
              zpDecideProb (S.toMachine (cl.padTransducer m C c q)
                (fun n => C_p * (n ^ (c + 1) + n + 1))) x (α_pad x.length) =
              zpDecideProb ⟨fun z β r => S.eval m z β (r.take (C * (y.length ^ (q + 1) + y.length + 1)))
                (C * (y.length ^ (q + 1) + y.length + 1)),
                fun _ => C_p * (x.length ^ (c + 1) + x.length + 1)⟩ y (α y.length) := by
            refine zpDecideProb_congr rfl fun r _ => ?_
            simp only [ClockedZPPModel.toMachine]
            rw [hpad_spec, hu, hα_eq]
            exact S.eval_coin_prefix m y (α y.length) r (r.take _) _ (by simp)
          rw [h1, hemb.1]
          exact zpDecideProb_congr rfl (fun _ _ => rfl)
        refine ⟨fun r b hr => ?_, by rw [hprob_eq]; exact (hdec y).2⟩
        simp only [L_pad, hu]
        obtain ⟨r₁, hr₁⟩ := hemb.2 r
        simp only [ClockedZPPModel.toMachine] at hr₁
        have hstep :
            S.eval m y (α y.length) (bitsOfFin (C * (y.length ^ (q + 1) + y.length + 1)) r₁)
              (C * (y.length ^ (q + 1) + y.length + 1)) = some b := by
          rw [← hr₁]
          have hpref := S.eval_coin_prefix m y (α y.length)
            (bitsOfFin (C_p * (x.length ^ (c + 1) + x.length + 1)) r)
            ((bitsOfFin (C_p * (x.length ^ (c + 1) + x.length + 1)) r).take
              (C * (y.length ^ (q + 1) + y.length + 1)))
            (C * (y.length ^ (q + 1) + y.length + 1)) (by simp)
          rw [← hpref]
          have hr' := hr
          simp only [ClockedZPPModel.toMachine, hpad_spec, hu, hα_eq] at hr'
          exact hr'
        exact (hdec y).1 r₁ b hstep
  obtain ⟨m', C', α', hC', hα'len, hdec'⟩ := hcol L_pad hL_pad_in
  obtain ⟨C_u, hCu, hunpad_spec⟩ := cl.unpadTransducer_spec m' C' c q hC' hc hcq
  let α_out : Nat → BitWord := fun n => α' (padLen c q n)
  have hα_out_len : ∀ n, (α_out n).length = 1 := fun n => hα'len (padLen c q n)
  refine ⟨cl.unpadTransducer m' C' c q, C_u, α_out, by omega, hα_out_len, fun y => ?_⟩
  have hTle_u :
      C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1) ≤
      C_u * (y.length ^ q + y.length + 1) := by
    rw [padWord_length]
    have hbd := padLen_unpad_budget_bound hc hcq y.length
    calc
      C' * ((padLen c q y.length) ^ c + padLen c q y.length + 1)
          ≤ C' * (3 * 8 ^ c * (y.length ^ q + y.length + 1)) := Nat.mul_le_mul_left _ hbd
      _ = (3 * 8 ^ c * C') * (y.length ^ q + y.length + 1) := by ring
      _ ≤ C_u * (y.length ^ q + y.length + 1) := Nat.mul_le_mul_right _ (by omega)
  have hemb := zp_embed_preserves m'
    (fun _ => C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1))
    (fun _ => C_u * (y.length ^ q + y.length + 1))
    (fun _ => hTle_u) (padWord c q y) (α' (padWord c q y).length)
  have hα_same : α_out y.length = α' (padWord c q y).length := by simp [α_out, padWord_length]
  have hprob_eq :
      zpDecideProb (S.toMachine (cl.unpadTransducer m' C' c q)
        (fun n => C_u * (n ^ q + n + 1))) y (α_out y.length) =
      zpDecideProb (S.toMachine m' (fun n => C' * (n ^ c + n + 1)))
        (padWord c q y) (α' (padWord c q y).length) := by
    have h1 :
        zpDecideProb (S.toMachine (cl.unpadTransducer m' C' c q)
          (fun n => C_u * (n ^ q + n + 1))) y (α_out y.length) =
        zpDecideProb ⟨fun z β r => S.eval m' z β
          (r.take (C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1)))
          (C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1)),
          fun _ => C_u * (y.length ^ q + y.length + 1)⟩
          (padWord c q y) (α' (padWord c q y).length) := by
      refine zpDecideProb_congr rfl fun r _ => ?_
      simp only [ClockedZPPModel.toMachine]
      rw [hunpad_spec, hα_same]
      exact S.eval_coin_prefix m' (padWord c q y) (α' (padWord c q y).length) r (r.take _) _ (by simp)
    rw [h1, hemb.1]
    exact zpDecideProb_congr rfl (fun _ _ => rfl)
  have hLy : L_pad (padWord c q y) = L y := by simp [L_pad, unpadWord_padWord]
  refine ⟨fun r b hr => ?_, by rw [hprob_eq]; exact (hdec' (padWord c q y)).2⟩
  obtain ⟨r₁, hr₁⟩ := hemb.2 r
  simp only [ClockedZPPModel.toMachine] at hr₁
  have hstep :
      S.eval m' (padWord c q y) (α' (padWord c q y).length)
        (bitsOfFin (C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1)) r₁)
        (C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1)) = some b := by
    rw [← hr₁]
    have hpref := S.eval_coin_prefix m' (padWord c q y) (α' (padWord c q y).length)
      (bitsOfFin (C_u * (y.length ^ q + y.length + 1)) r)
      ((bitsOfFin (C_u * (y.length ^ q + y.length + 1)) r).take
        (C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1)))
      (C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1)) (by simp)
    rw [← hpref]
    have hr' := hr
    simp only [ClockedZPPModel.toMachine, hunpad_spec, hα_same] at hr'
    exact hr'
  have := (hdec' (padWord c q y)).1 r₁ b hstep
  rwa [hLy] at this

/-- **Translational Collapse for `ZPTIME/1`.** -/
theorem zptime1_translation_collapse {S : ClockedZPPModel} (cl : HasFS04ZPPClosure S) {c : Nat}
    (hc : 1 ≤ c)
    (hcol : ∀ L, InZPTIME1 S (fun n => n ^ (c + 1)) L → InZPTIME1 S (fun n => n ^ c) L) :
    ∀ k L, InZPTIME1 S (fun n => n ^ (c + k)) L → InZPTIME1 S (fun n => n ^ c) L := by
  intro k
  induction k with
  | zero => intro L hL; simpa using hL
  | succ k ih =>
      intro L hL
      exact ih L (zptime1_pad_step cl hc (Nat.le_add_right c k) hcol (by simpa [Nat.add_assoc] using hL))

/-- **Validity of `fs04TreeDiagZPPMachine` (`ZPTIME/1`).** -/
theorem fs04TreeDiagZPP_decidesZPP (S : ClockedZPPModel) {c : Nat} (hc : 1 ≤ c) (T_hi : Nat → Nat)
    (hdom : ∀ e j (b : Bool) (s' : BitWord),
      j < treeDepth c e → (b :: s').length = treeDepth c e - j →
      stageConst e * ((treeNodeLen c e (j + 1) s') ^ c + treeNodeLen c e (j + 1) s' + 1) ≤
        T_hi (treeNodeLen c e j (b :: s'))) :
    DecidesZPP (fs04TreeDiagZPPMachine S c T_hi) (fs04TreeDiagLangZPP S c T_hi)
      (fs04TreeDiagAdviceZPP S c) := by
  intro x
  have hprom : HasZPPPromiseAt (fs04TreeDiagZPPMachine S c T_hi) x (fs04TreeDiagAdviceZPP S c x.length) := by
    unfold fs04TreeDiagAdviceZPP
    cases hdec : decodeTreeCoord c x.length with
    | none =>
        dsimp only
        exact (zp_of_deterministic (fs04TreeDiagZPPMachine S c T_hi) x [false] false
          (fun r => by simp [fs04TreeDiagZPPMachine, hdec])).1
    | some coord =>
        dsimp only
        have hsound := decodeTreeCoord_sound hdec
        cases hs : coord.suffix with
        | nil =>
            dsimp only
            by_cases htop : coord.level = treeDepth c coord.stage
            · set bOut :=
                !(zpScanAnswer (S.toMachine (S.decode (stageCode coord.stage))
                  (fun _ =>
                    let v := treeNodeLen c coord.stage 0 ((x.drop 1).take (treeDepth c coord.stage))
                    stageConst coord.stage * (v ^ c + v + 1)))
                  (x.take (treeNodeLen c coord.stage 0 ((x.drop 1).take (treeDepth c coord.stage))))
                  [x.headD false])
              exact (zp_of_deterministic (fs04TreeDiagZPPMachine S c T_hi) x [false] bOut
                (fun r => by simp [fs04TreeDiagZPPMachine, hdec, hs, htop, bOut])).1
            · exact (zp_of_deterministic (fs04TreeDiagZPPMachine S c T_hi) x [false] false
                (fun r => by simp [fs04TreeDiagZPPMachine, hdec, hs, htop])).1
        | cons b s' =>
            dsimp only
            set e := coord.stage
            set j := coord.level
            set m := treeNodeLen c e (j + 1) s'
            set tNext := stageConst e * (m ^ c + m + 1)
            set M_par := S.toMachine (S.decode (stageCode e)) (fun _ => tNext)
            split_ifs with hvalid
            · have hj_lt : j < treeDepth c e := by
                have hlen := hsound.2.1; rw [hs] at hlen; simp at hlen; omega
              have hlen_bs : (b :: s').length = treeDepth c e - j := by simpa [hs] using hsound.2.1
              have hx_eq : x.length = treeNodeLen c e j (b :: s') := by simpa [hs] using hsound.2.2.symm
              have hTle : tNext ≤ T_hi x.length := by rw [hx_eq]; exact hdom e j b s' hj_lt hlen_bs
              have hx_le_m : x.length ≤ m := by
                have hbn := (treeNodeLen_in_band hc (le_of_lt hj_lt) hlen_bs).2
                have hlt_b := two_mul_treeLevelBase_lt_succ hc (treeDepth c e) j
                have hbm := (treeNodeLen_in_band hc hj_lt
                  (by simp only [List.length_cons] at hlen_bs; omega : s'.length = treeDepth c e - (j + 1))).1
                change treeLevelBase c (treeDepth c e) (j + 1) ≤ m at hbm
                omega
              set x' := x ++ List.replicate (m - x.length) true
              have hx'_len : x'.length = m := by simp [x']; omega
              have hv := hvalid x' hx'_len
              have hemb := zp_embed_preserves (S.decode (stageCode e)) (fun _ => tNext)
                (fun _ => T_hi x.length) (fun _ => hTle) x' [b]
              have hprob_eq :
                  zpDecideProb (fs04TreeDiagZPPMachine S c T_hi) x [true] = zpDecideProb M_par x' [b] := by
                rw [← hemb.1]
                refine zpDecideProb_congr rfl fun r _ => ?_
                simp only [fs04TreeDiagZPPMachine, hdec, hs, e, j, m, tNext, x']
              refine ⟨fun r₁ r₂ b₁ b₂ h₁ h₂ => ?_, by rw [hprob_eq]; exact hv.2⟩
              obtain ⟨q₁, hq₁⟩ := hemb.2 r₁
              obtain ⟨q₂, hq₂⟩ := hemb.2 r₂
              have hq₁' : M_par.run x' [b] (bitsOfFin tNext q₁) = some b₁ := by
                change (S.toMachine (S.decode (stageCode e)) (fun _ => tNext)).run x' [b]
                  (bitsOfFin tNext q₁) = some b₁
                rw [← hq₁]
                simpa only [fs04TreeDiagZPPMachine, hdec, hs, e, j, m, tNext, x'] using h₁
              have hq₂' : M_par.run x' [b] (bitsOfFin tNext q₂) = some b₂ := by
                change (S.toMachine (S.decode (stageCode e)) (fun _ => tNext)).run x' [b]
                  (bitsOfFin tNext q₂) = some b₂
                rw [← hq₂]
                simpa only [fs04TreeDiagZPPMachine, hdec, hs, e, j, m, tNext, x'] using h₂
              exact hv.1 q₁ q₂ b₁ b₂ hq₁' hq₂'
            · exact (zp_of_deterministic (fs04TreeDiagZPPMachine S c T_hi) x [false] false
                (fun r => by simp [fs04TreeDiagZPPMachine, hdec, hs])).1
  obtain ⟨r₀, hr₀⟩ := zpScanAnswer_agrees hprom
  refine ⟨fun r b hr => ?_, hprom.2⟩
  exact hprom.1 r r₀ b (fs04TreeDiagLangZPP S c T_hi x) hr hr₀

/-- Helper: `bitsOfFin` agrees across equal lengths for equal `Fin.val`. -/
private theorem bitsOfFin_cast {t₁ t₂ : Nat} (ht : t₁ = t₂) (r : Fin (2 ^ t₁)) :
    bitsOfFin t₂ ⟨r.val, by rw [← ht]; exact r.isLt⟩ = bitsOfFin t₁ r := by
  subst ht; rfl

/-- **One-Bit Advice Binary-Tree Refutation for `ZPTIME(n^c)/1`.** -/
theorem fs04TreeDiagZPP_not_in_lower (S : ClockedZPPModel) {c : Nat} (hc : 1 ≤ c) (T_hi : Nat → Nat)
    (hdom : ∀ e j (b : Bool) (s' : BitWord),
      j < treeDepth c e → (b :: s').length = treeDepth c e - j →
      stageConst e * ((treeNodeLen c e (j + 1) s') ^ c + treeNodeLen c e (j + 1) s' + 1) ≤
        T_hi (treeNodeLen c e j (b :: s'))) :
    ¬ InZPTIME1 S (fun n => n ^ c) (fs04TreeDiagLangZPP S c T_hi) := by
  rintro ⟨m, C, β, hC, hβlen, hdec⟩
  let e := pairStage (S.encode m) (C - 1)
  have hcode : stageCode e = S.encode m := stageCode_pairStage _ _
  have hconst : stageConst e = C := by
    dsimp only [e]; rw [stageConst_pairStage]; omega
  set K := treeDepth c e
  let path : Nat → BitWord := fun d =>
    Nat.rec (motive := fun _ => BitWord) []
      (fun r sPrev => (β (treeNodeLen c e (K - r) sPrev)).headD false :: sPrev) d
  have hpath_len : ∀ d, (path d).length = d := fun d => by
    induction d with
    | zero => rfl
    | succ r ih =>
        change ((β (treeNodeLen c e (K - r) (path r))).headD false :: path r).length = r + 1
        simp [ih]
  have hβ_eq : ∀ n, β n = [(β n).headD false] := fun n => by
    have hlen := hβlen n
    cases h : β n with
    | nil => simp [h] at hlen
    | cons b tl =>
        have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa [h] using hlen)
        simp [htl]
  set s_leaf := path K
  have hs_leaf_len : s_leaf.length = K := hpath_len K
  set v := treeNodeLen c e 0 s_leaf
  set b₀ := (β v).headD false
  have hK1_le_base : K + 1 ≤ 2 ^ K := by
    have hlin : ∀ k, k + 1 ≤ 2 ^ k := fun k => by
      induction k with | zero => decide | succ k ih => rw [Nat.pow_succ]; omega
    exact hlin K
  have hChain : ∀ d, d ≤ K →
      fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf (treeNodeLen c e (K - d) (path d))) =
      fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf (treeNodeLen c e K [])) := by
    intro d
    induction d with
    | zero => intro _; simp [path]
    | succ r ih =>
        intro hr
        set sPrev := path r
        set mPrev := treeNodeLen c e (K - r) sPrev
        set bCur := (β mPrev).headD false
        set sCur := bCur :: sPrev
        set nCur := treeNodeLen c e (K - (r + 1)) sCur
        have hj_lt : K - (r + 1) < K := by omega
        have hj_succ : K - (r + 1) + 1 = K - r := by omega
        have hsCur_len : sCur.length = K - (K - (r + 1)) := by
          have h1 : sCur.length = r + 1 := by simp [sCur, sPrev, hpath_len]
          omega
        have hdec_cur : decodeTreeCoord c nCur = some ⟨e, K - (r + 1), sCur⟩ :=
          decodeTreeCoord_treeNodeLen hc (le_of_lt hj_lt) hsCur_len
        have hbase_le : K + 1 ≤ nCur := by
          have h1 := (treeNodeLen_in_stage_range hc (le_of_lt hj_lt) hsCur_len).1
          change 2 ^ K ≤ nCur at h1; omega
        have hxCur_len : (treeTestWord b₀ s_leaf nCur).length = nCur :=
          treeTestWord_length (by simpa [hs_leaf_len] using hbase_le)
        have hvalid_par : ∀ x' : BitWord, x'.length = mPrev →
            HasZPPPromiseAt (S.toMachine (S.decode (stageCode e))
              (fun _ => stageConst e * (mPrev ^ c + mPrev + 1))) x' [bCur] := by
          intro x' hx'
          have hprom := decidesZPP_hasZPPPromiseAt hdec x'
          have hprob_eq :
              zpDecideProb (S.toMachine (S.decode (stageCode e))
                (fun _ => stageConst e * (mPrev ^ c + mPrev + 1))) x' [bCur] =
              zpDecideProb (S.toMachine m (fun n => C * (n ^ c + n + 1))) x' (β x'.length) := by
            rw [hx', hβ_eq mPrev]
            exact zpDecideProb_congr (by simp [ClockedZPPModel.toMachine, hconst, hx'])
              (fun _ _ => by simp only [ClockedZPPModel.toMachine]; rw [hcode, hconst, S.decode_encode, hx'])
          refine ⟨fun r₁ r₂ b₁ b₂ h₁ h₂ => ?_, by rw [hprob_eq]; exact hprom.2⟩
          have ht : stageConst e * (mPrev ^ c + mPrev + 1) = C * (x'.length ^ c + x'.length + 1) := by
            rw [hconst, hx']
          let q₁ : Fin (2 ^ (C * (x'.length ^ c + x'.length + 1))) := ⟨r₁.val, by rw [← ht]; exact r₁.isLt⟩
          let q₂ : Fin (2 ^ (C * (x'.length ^ c + x'.length + 1))) := ⟨r₂.val, by rw [← ht]; exact r₂.isLt⟩
          have hb₁ : bitsOfFin (C * (x'.length ^ c + x'.length + 1)) q₁ =
              bitsOfFin (stageConst e * (mPrev ^ c + mPrev + 1)) r₁ := bitsOfFin_cast ht r₁
          have hb₂ : bitsOfFin (C * (x'.length ^ c + x'.length + 1)) q₂ =
              bitsOfFin (stageConst e * (mPrev ^ c + mPrev + 1)) r₂ := bitsOfFin_cast ht r₂
          have h₁' : (S.toMachine m (fun n => C * (n ^ c + n + 1))).run x' (β x'.length)
              (bitsOfFin (C * (x'.length ^ c + x'.length + 1)) q₁) = some b₁ := by
            simp only [ClockedZPPModel.toMachine] at h₁ ⊢
            rw [hb₁, ← ht, hx', hβ_eq mPrev]
            simpa [bCur, hcode, S.decode_encode] using h₁
          have h₂' : (S.toMachine m (fun n => C * (n ^ c + n + 1))).run x' (β x'.length)
              (bitsOfFin (C * (x'.length ^ c + x'.length + 1)) q₂) = some b₂ := by
            simp only [ClockedZPPModel.toMachine] at h₂ ⊢
            rw [hb₂, ← ht, hx', hβ_eq mPrev]
            simpa [bCur, hcode, S.decode_encode] using h₂
          exact hprom.1 q₁ q₂ b₁ b₂ h₁' h₂'
        have hadv_true : fs04TreeDiagAdviceZPP S c nCur = [true] := by
          unfold fs04TreeDiagAdviceZPP
          rw [hdec_cur]
          dsimp only [sCur]
          split_ifs with hv
          · rfl
          · exfalso
            apply hv
            intro x' hx'
            have h1 := hvalid_par x' (by simpa [hj_succ, mPrev] using hx')
            simpa [hj_succ, mPrev] using h1
        have hnCur_le_mPrev : nCur ≤ mPrev := by
          have hbn := (treeNodeLen_in_band hc (le_of_lt hj_lt) hsCur_len).2
          have hlt_b := two_mul_treeLevelBase_lt_succ hc K (K - (r + 1))
          have hbm := (treeNodeLen_in_band hc (by omega : K - r ≤ K)
            (by rw [hpath_len]; omega : sPrev.length = K - (K - r))).1
          rw [hj_succ] at hlt_b
          change nCur < 2 * treeLevelBase c K (K - (r + 1)) at hbn
          change treeLevelBase c K (K - r) ≤ mPrev at hbm
          omega
        have hpad_eq := treeTestWord_pad (b₀ := b₀) (s_leaf := s_leaf)
          (by simpa [hs_leaf_len] using hbase_le) hnCur_le_mPrev
        have hTle : stageConst e * (mPrev ^ c + mPrev + 1) ≤ T_hi nCur := by
          have := hdom e (K - (r + 1)) bCur sPrev hj_lt hsCur_len
          simpa [hj_succ, mPrev, nCur] using this
        have hmPrev_len : (treeTestWord b₀ s_leaf mPrev).length = mPrev :=
          treeTestWord_length (by simpa [hs_leaf_len] using le_trans hbase_le hnCur_le_mPrev)
        have hdec_zpp := fs04TreeDiagZPP_decidesZPP S hc T_hi hdom
        obtain ⟨r₀, hr₀⟩ := zpScanAnswer_agrees
          (decidesZPP_hasZPPPromiseAt hdec_zpp (treeTestWord b₀ s_leaf nCur))
        have hemb := zp_embed_preserves (S.decode (stageCode e))
          (fun _ => stageConst e * (mPrev ^ c + mPrev + 1))
          (fun _ => T_hi nCur) (fun _ => hTle) (treeTestWord b₀ s_leaf mPrev) [bCur]
        have hT_eq : T_hi (treeTestWord b₀ s_leaf nCur).length = T_hi nCur := congrArg T_hi hxCur_len
        let r₀' : Fin (2 ^ T_hi nCur) := ⟨r₀.val, by rw [← hT_eq]; exact r₀.isLt⟩
        have hr₀' :
            S.eval (S.decode (stageCode e)) (treeTestWord b₀ s_leaf mPrev) [bCur]
              ((bitsOfFin (T_hi nCur) r₀').take (stageConst e * (mPrev ^ c + mPrev + 1)))
              (stageConst e * (mPrev ^ c + mPrev + 1)) =
            some (fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf nCur)) := by
          have hbits : bitsOfFin (T_hi nCur) r₀' =
              bitsOfFin (T_hi (treeTestWord b₀ s_leaf nCur).length) r₀ := bitsOfFin_cast hT_eq r₀
          have hr1 := hr₀
          change (fs04TreeDiagZPPMachine S c T_hi).run (treeTestWord b₀ s_leaf nCur)
            (fs04TreeDiagAdviceZPP S c (treeTestWord b₀ s_leaf nCur).length)
            (bitsOfFin (T_hi (treeTestWord b₀ s_leaf nCur).length) r₀) =
            some (fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf nCur)) at hr1
          rw [← hbits, hxCur_len, hadv_true] at hr1
          simp only [fs04TreeDiagZPPMachine, hxCur_len, hdec_cur, hj_succ] at hr1
          change S.eval (S.decode (stageCode e))
            (treeTestWord b₀ s_leaf nCur ++ List.replicate (mPrev - nCur) true) [bCur]
            ((bitsOfFin (T_hi nCur) r₀').take (stageConst e * (mPrev ^ c + mPrev + 1)))
            (stageConst e * (mPrev ^ c + mPrev + 1)) = _ at hr1
          rw [hpad_eq] at hr1
          exact hr1
        obtain ⟨q₁, hq₁⟩ := hemb.2 r₀'
        simp only [ClockedZPPModel.toMachine] at hq₁
        have ht_mPrev : stageConst e * (mPrev ^ c + mPrev + 1) =
            C * ((treeTestWord b₀ s_leaf mPrev).length ^ c +
              (treeTestWord b₀ s_leaf mPrev).length + 1) := by rw [hmPrev_len, hconst]
        let q₁' : Fin (2 ^ (C * ((treeTestWord b₀ s_leaf mPrev).length ^ c +
            (treeTestWord b₀ s_leaf mPrev).length + 1))) :=
          ⟨q₁.val, by rw [← ht_mPrev]; exact q₁.isLt⟩
        have hq₁_eq :
            (S.toMachine m (fun n => C * (n ^ c + n + 1))).run (treeTestWord b₀ s_leaf mPrev)
              (β (treeTestWord b₀ s_leaf mPrev).length)
              (bitsOfFin (C * ((treeTestWord b₀ s_leaf mPrev).length ^ c +
                (treeTestWord b₀ s_leaf mPrev).length + 1)) q₁') =
            some (fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf nCur)) := by
          simp only [ClockedZPPModel.toMachine]
          rw [bitsOfFin_cast ht_mPrev q₁, ← ht_mPrev, hmPrev_len, hβ_eq mPrev]
          simpa [bCur, hcode, S.decode_encode] using hq₁.symm.trans hr₀'
        have hstep_lang :
            fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf nCur) =
            fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf mPrev) :=
          (hdec (treeTestWord b₀ s_leaf mPrev)).1 q₁' _ hq₁_eq
        change fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf nCur) = _
        rw [hstep_lang]
        exact ih (by omega)
  have hLeafRoot := hChain K le_rfl
  simp only [Nat.sub_self] at hLeafRoot
  have hv_ge : K + 1 ≤ v := by
    have h1 := (treeNodeLen_in_stage_range hc (Nat.zero_le K) (by simpa using hs_leaf_len)).1
    change 2 ^ K ≤ v at h1; omega
  have hN_ge : v ≤ treeNodeLen c e K [] := by
    have h1 := (treeNodeLen_in_stage_range hc (Nat.zero_le K) (by simpa using hs_leaf_len)).2
    have htop : treeTopLen c K = treeNodeLen c e K [] := by simp [treeTopLen, treeNodeLen, natOfBits, K]
    change v ≤ treeTopLen c K at h1; omega
  have hv_len : (treeTestWord b₀ s_leaf v).length = v :=
    treeTestWord_length (by simpa [hs_leaf_len] using hv_ge)
  have hN_len : (treeTestWord b₀ s_leaf (treeNodeLen c e K [])).length = treeNodeLen c e K [] :=
    treeTestWord_length (by simpa [hs_leaf_len] using le_trans hv_ge hN_ge)
  have hdec_root := decodeTreeCoord_treeNodeLen hc (le_refl K) (by simp : ([] : BitWord).length = K - K)
  have hhead : (treeTestWord b₀ s_leaf (treeNodeLen c e K [])).headD false = b₀ := rfl
  have hdrop_take : ((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).drop 1).take K = s_leaf := by
    simp [treeTestWord, List.take_left' hs_leaf_len]
  have htake_v : (treeTestWord b₀ s_leaf (treeNodeLen c e K [])).take v = treeTestWord b₀ s_leaf v :=
    treeTestWord_take (by simpa [hs_leaf_len] using hv_ge) hN_ge
  have hMleaf_scan :
      zpScanAnswer (S.toMachine (S.decode (stageCode e)) (fun _ => stageConst e * (v ^ c + v + 1)))
        (treeTestWord b₀ s_leaf v) [b₀] =
      fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf v) := by
    have ht : stageConst e * (v ^ c + v + 1) = C * ((treeTestWord b₀ s_leaf v).length ^ c +
        (treeTestWord b₀ s_leaf v).length + 1) := by rw [hconst, hv_len]
    have hprom_v : HasZPPPromiseAt (S.toMachine (S.decode (stageCode e))
        (fun _ => stageConst e * (v ^ c + v + 1))) (treeTestWord b₀ s_leaf v) [b₀] := by
      have hprom := decidesZPP_hasZPPPromiseAt hdec (treeTestWord b₀ s_leaf v)
      have hprob_eq :
          zpDecideProb (S.toMachine (S.decode (stageCode e))
            (fun _ => stageConst e * (v ^ c + v + 1))) (treeTestWord b₀ s_leaf v) [b₀] =
          zpDecideProb (S.toMachine m (fun n => C * (n ^ c + n + 1)))
            (treeTestWord b₀ s_leaf v) (β (treeTestWord b₀ s_leaf v).length) := by
        rw [hv_len, hβ_eq v]
        exact zpDecideProb_congr (by simp [ClockedZPPModel.toMachine, hconst, hv_len])
          (fun _ _ => by simp only [ClockedZPPModel.toMachine]; rw [hcode, hconst, S.decode_encode, hv_len])
      refine ⟨fun r₁ r₂ b₁ b₂ h₁ h₂ => ?_, by rw [hprob_eq]; exact hprom.2⟩
      let q₁ : Fin (2 ^ (C * ((treeTestWord b₀ s_leaf v).length ^ c +
          (treeTestWord b₀ s_leaf v).length + 1))) := ⟨r₁.val, by rw [← ht]; exact r₁.isLt⟩
      let q₂ : Fin (2 ^ (C * ((treeTestWord b₀ s_leaf v).length ^ c +
          (treeTestWord b₀ s_leaf v).length + 1))) := ⟨r₂.val, by rw [← ht]; exact r₂.isLt⟩
      have h₁' : (S.toMachine m (fun n => C * (n ^ c + n + 1))).run (treeTestWord b₀ s_leaf v)
          (β (treeTestWord b₀ s_leaf v).length) (bitsOfFin _ q₁) = some b₁ := by
        simp only [ClockedZPPModel.toMachine] at h₁ ⊢
        rw [bitsOfFin_cast ht r₁, ← ht, hv_len, hβ_eq v]
        simpa [b₀, hcode, S.decode_encode] using h₁
      have h₂' : (S.toMachine m (fun n => C * (n ^ c + n + 1))).run (treeTestWord b₀ s_leaf v)
          (β (treeTestWord b₀ s_leaf v).length) (bitsOfFin _ q₂) = some b₂ := by
        simp only [ClockedZPPModel.toMachine] at h₂ ⊢
        rw [bitsOfFin_cast ht r₂, ← ht, hv_len, hβ_eq v]
        simpa [b₀, hcode, S.decode_encode] using h₂
      exact hprom.1 q₁ q₂ b₁ b₂ h₁' h₂'
    obtain ⟨r, hr⟩ := zpScanAnswer_agrees hprom_v
    let q : Fin (2 ^ (C * ((treeTestWord b₀ s_leaf v).length ^ c +
        (treeTestWord b₀ s_leaf v).length + 1))) := ⟨r.val, by rw [← ht]; exact r.isLt⟩
    have hq : (S.toMachine m (fun n => C * (n ^ c + n + 1))).run (treeTestWord b₀ s_leaf v)
        (β (treeTestWord b₀ s_leaf v).length) (bitsOfFin _ q) =
        some (zpScanAnswer (S.toMachine (S.decode (stageCode e))
          (fun _ => stageConst e * (v ^ c + v + 1))) (treeTestWord b₀ s_leaf v) [b₀]) := by
      simp only [ClockedZPPModel.toMachine] at hr ⊢
      rw [bitsOfFin_cast ht r, ← ht, hv_len, hβ_eq v]
      simpa [b₀, hcode, S.decode_encode] using hr
    exact (hdec (treeTestWord b₀ s_leaf v)).1 q _ hq
  have hRootDet := zp_of_deterministic (fs04TreeDiagZPPMachine S c T_hi)
    (treeTestWord b₀ s_leaf (treeNodeLen c e K []))
    (fs04TreeDiagAdviceZPP S c (treeTestWord b₀ s_leaf (treeNodeLen c e K [])).length)
    (!(fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf v))) (fun r => by
      simp only [fs04TreeDiagZPPMachine, hN_len, hdec_root]
      change (if K = K then
          some !(zpScanAnswer (S.toMachine (S.decode (stageCode e))
            (fun _ => stageConst e * ((treeNodeLen c e 0
              (((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).drop 1).take K)) ^ c +
              treeNodeLen c e 0 (((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).drop 1).take K) + 1)))
            ((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).take
              (treeNodeLen c e 0 (((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).drop 1).take K)))
            [(treeTestWord b₀ s_leaf (treeNodeLen c e K [])).headD false])
        else some false) = _
      simp only [↓reduceIte, hhead, hdrop_take]
      rw [show treeNodeLen c e 0 s_leaf = v from rfl, htake_v, hMleaf_scan])
  have hRootEq :
      fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf (treeNodeLen c e K [])) =
      !(fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf v)) := hRootDet.2
  rw [hRootEq] at hLeafRoot
  change fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf v) =
    !(fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf v)) at hLeafRoot
  cases h : fs04TreeDiagLangZPP S c T_hi (treeTestWord b₀ s_leaf v) <;> simp [h] at hLeafRoot

/-- **Bonus Corollary (`fs04_zptime_one_bit_hierarchy`):** unconditional zero-error
one-bit advice hierarchy `ZPTIME(n^c)/1 ⊊ ZPTIME(n^{c+1})/1` for every `c ≥ 1`. -/
theorem fs04_zptime_one_bit_hierarchy {S : ClockedZPPModel} (cl : HasFS04ZPPClosure S)
    {c : Nat} (hc : 1 ≤ c) :
    (∀ L, InZPTIME1 S (fun n => n ^ c) L → InZPTIME1 S (fun n => n ^ (c + 1)) L) ∧
    (∃ L : BitWord → Bool,
      InZPTIME1 S (fun n => n ^ (c + 1)) L ∧ ¬ InZPTIME1 S (fun n => n ^ c) L) := by
  constructor
  · intro L hL
    exact inZPTIMEAdvice_mono cl ⟨1, le_rfl, poly_le_of_exp_le (Nat.le_succ c)⟩ hL
  · by_contra hno
    have hcol : ∀ L, InZPTIME1 S (fun n => n ^ (c + 1)) L → InZPTIME1 S (fun n => n ^ c) L := by
      intro L hL
      by_contra hnot
      exact hno ⟨L, hL, hnot⟩
    obtain ⟨C_t, hCt, hspec⟩ := cl.treeDiagCode_spec c hc
    let T_hi : Nat → Nat := fun n => C_t * (n ^ treeExp c + n + 1)
    have hdom : ∀ e j (b : Bool) (s' : BitWord),
        j < treeDepth c e → (b :: s').length = treeDepth c e - j →
        stageConst e * ((treeNodeLen c e (j + 1) s') ^ c + treeNodeLen c e (j + 1) s' + 1) ≤
          T_hi (treeNodeLen c e j (b :: s')) := by
      intro e j b s' hj hs
      have h1 := treeParent_time_bound hc hj hs
      have h2 : (treeNodeLen c e j (b :: s')) ^ treeExp c ≤
          C_t * ((treeNodeLen c e j (b :: s')) ^ treeExp c + treeNodeLen c e j (b :: s') + 1) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ hCt)
      exact le_trans h1 h2
    have hLhi : InZPTIME1 S (fun n => n ^ treeExp c) (fs04TreeDiagLangZPP S c T_hi) := by
      refine ⟨cl.treeDiagCode c, C_t, fs04TreeDiagAdviceZPP S c, hCt,
        fs04TreeDiagAdviceZPP_length S c, fun x => ?_⟩
      have hprob :
          zpDecideProb (S.toMachine (cl.treeDiagCode c) T_hi) x (fs04TreeDiagAdviceZPP S c x.length) =
          zpDecideProb (fs04TreeDiagZPPMachine S c T_hi) x (fs04TreeDiagAdviceZPP S c x.length) :=
        zpDecideProb_congr rfl (fun r _ => hspec x (fs04TreeDiagAdviceZPP S c x.length) r)
      have hdec_zpp := fs04TreeDiagZPP_decidesZPP S hc T_hi hdom x
      refine ⟨fun r b hr => ?_, by rw [hprob]; exact hdec_zpp.2⟩
      have hr' : (fs04TreeDiagZPPMachine S c T_hi).run x (fs04TreeDiagAdviceZPP S c x.length)
          (bitsOfFin (T_hi x.length) r) = some b := by
        simpa [ClockedZPPModel.toMachine, hspec] using hr
      exact hdec_zpp.1 r b hr'
    have hLnot := fs04TreeDiagZPP_not_in_lower S hc T_hi hdom
    have hcle : c ≤ treeExp c := by
      unfold treeExp; have := four_le_treeAlpha hc; nlinarith
    have hLlo : InZPTIME1 S (fun n => n ^ c) (fs04TreeDiagLangZPP S c T_hi) := by
      have h1 := zptime1_translation_collapse cl hc hcol (treeExp c - c)
        (fs04TreeDiagLangZPP S c T_hi)
      have hadd : c + (treeExp c - c) = treeExp c := by omega
      rw [hadd] at h1
      exact h1 hLhi
    exact hLnot hLlo

/-- **Combined One-Sided & Zero-Error Advice Hierarchy (`fs04_rp_zpp_advice_hierarchy`):**
simultaneously packages the strict one-bit advice hierarchies
`RTIME(n^c)/1 ⊊ RTIME(n^{c+1})/1` and `ZPTIME(n^c)/1 ⊊ ZPTIME(n^{c+1})/1` for every `c ≥ 1`. -/
theorem fs04_rp_zpp_advice_hierarchy {S : ClockedProbModel} {Z : ClockedZPPModel}
    (clS : HasFS04Closure S) (clZ : HasFS04ZPPClosure Z) {c : Nat} (hc : 1 ≤ c) :
    ((∀ L, InRTIME1 S (fun n => n ^ c) L → InRTIME1 S (fun n => n ^ (c + 1)) L) ∧
      (∃ L : BitWord → Bool,
        InRTIME1 S (fun n => n ^ (c + 1)) L ∧ ¬ InRTIME1 S (fun n => n ^ c) L)) ∧
    ((∀ L, InZPTIME1 Z (fun n => n ^ c) L → InZPTIME1 Z (fun n => n ^ (c + 1)) L) ∧
      (∃ L : BitWord → Bool,
        InZPTIME1 Z (fun n => n ^ (c + 1)) L ∧ ¬ InZPTIME1 Z (fun n => n ^ c) L)) :=
  ⟨fs04_rtime_one_bit_hierarchy clS hc, fs04_zptime_one_bit_hierarchy clZ hc⟩

/-! ## Section 4: Concrete Zero-Hypothesis Fuel-Stepped Instantiation -/

/-- Countable concrete syntax for clocked probabilistic advice programs. Every recursive
invocation strictly decreases the step fuel, yielding a total, computable, zero-axiom
operational semantics (`evalConcreteProg`). -/
inductive FS04ConcreteProg where
  -- Constant Boolean output.
  | constBit (b : Bool)
  -- Fair coin flip outputting the leading random coin bit (`r.headD false`).
  | fairCoin
  -- Polynomial clock-widening wrapper `(d, C, p)` executing subprogram `p` at budget
  -- `C * (n^d + n + 1)` inside any larger ambient clock.
  | widenPoly (d C : Nat) (p : FS04ConcreteProg)
  -- Polynomial padding transducer `(C, c, q, p)`.
  | padRun (C c q : Nat) (p : FS04ConcreteProg)
  -- Polynomial unpadding transducer `(C, c, q, p)`.
  | unpadRun (C c q : Nat) (p : FS04ConcreteProg)
  -- Linear-interval delayed diagonalizer for `PromiseBPTIME(n^c)`.
  | promiseDiag (c : Nat)
  -- Linear-interval delayed diagonalizer for `BPTIME(n^c)/a → BPTIME(n^{c+1})/(a+1)`.
  | adviceStepDiag (c a : Nat)
  -- Binary-tree `1`-bit delayed diagonalizer for `BPTIME(n^c)/1` and `RTIME(n^c)/1`.
  | treeDiag (c : Nat)
  deriving DecidableEq

/-- Explicit Gödel encoding `FS04ConcreteProg → Nat` via `Nat.pair`. -/
def encodeConcreteProg : FS04ConcreteProg → Nat
  | .constBit false => Nat.pair 0 0
  | .constBit true => Nat.pair 0 1
  | .fairCoin => Nat.pair 1 0
  | .widenPoly d C p => Nat.pair 2 (Nat.pair d (Nat.pair C (encodeConcreteProg p)))
  | .padRun C c q p => Nat.pair 3 (Nat.pair C (Nat.pair c (Nat.pair q (encodeConcreteProg p))))
  | .unpadRun C c q p => Nat.pair 4 (Nat.pair C (Nat.pair c (Nat.pair q (encodeConcreteProg p))))
  | .promiseDiag c => Nat.pair 5 c
  | .adviceStepDiag c a => Nat.pair 6 (Nat.pair c a)
  | .treeDiag c => Nat.pair 7 c

/-- Strict descent of `Nat.unpair` right coordinate for positive tags (`k ≥ 1`). -/
private theorem unpair_right_lt_of_left_pos {n : Nat} (h : 0 < (Nat.unpair n).1) :
    (Nat.unpair n).2 < n := by
  have hle := Nat.unpair_right_le n
  by_contra hge
  have heq : (Nat.unpair n).2 = n := by omega
  have hpair := Nat.pair_unpair n
  rw [heq] at hpair
  have hlt : n < Nat.pair (Nat.unpair n).1 n := by
    unfold Nat.pair
    split_ifs with hcmp
    · have : n * n + (Nat.unpair n).1 > n := by
        cases n with
        | zero => omega
        | succ k => nlinarith
      omega
    · have h1 : 1 ≤ (Nat.unpair n).1 := h
      nlinarith
  omega

/-- Total Gödel decoder `Nat → FS04ConcreteProg` inverting `encodeConcreteProg`. -/
def decodeConcreteProg (n : Nat) : FS04ConcreteProg :=
  let tag := (Nat.unpair n).1
  let payload := (Nat.unpair n).2
  if tag = 0 then .constBit (payload ≠ 0)
  else if tag = 1 then .fairCoin
  else if h2 : tag = 2 then
    let d := (Nat.unpair payload).1
    let r1 := (Nat.unpair payload).2
    let C := (Nat.unpair r1).1
    let pCode := (Nat.unpair r1).2
    have hlt : pCode < n := by
      have h1 : payload < n := unpair_right_lt_of_left_pos (by omega)
      have h2' : r1 ≤ payload := Nat.unpair_right_le payload
      have h3 : pCode ≤ r1 := Nat.unpair_right_le r1
      omega
    .widenPoly d C (decodeConcreteProg pCode)
  else if h3 : tag = 3 then
    let C := (Nat.unpair payload).1
    let r1 := (Nat.unpair payload).2
    let c := (Nat.unpair r1).1
    let r2 := (Nat.unpair r1).2
    let q := (Nat.unpair r2).1
    let pCode := (Nat.unpair r2).2
    have hlt : pCode < n := by
      have h1 : payload < n := unpair_right_lt_of_left_pos (by omega)
      have h2' : r1 ≤ payload := Nat.unpair_right_le payload
      have h3' : r2 ≤ r1 := Nat.unpair_right_le r1
      have h4 : pCode ≤ r2 := Nat.unpair_right_le r2
      omega
    .padRun C c q (decodeConcreteProg pCode)
  else if h4 : tag = 4 then
    let C := (Nat.unpair payload).1
    let r1 := (Nat.unpair payload).2
    let c := (Nat.unpair r1).1
    let r2 := (Nat.unpair r1).2
    let q := (Nat.unpair r2).1
    let pCode := (Nat.unpair r2).2
    have hlt : pCode < n := by
      have h1 : payload < n := unpair_right_lt_of_left_pos (by omega)
      have h2' : r1 ≤ payload := Nat.unpair_right_le payload
      have h3' : r2 ≤ r1 := Nat.unpair_right_le r1
      have h4 : pCode ≤ r2 := Nat.unpair_right_le r2
      omega
    .unpadRun C c q (decodeConcreteProg pCode)
  else if tag = 5 then .promiseDiag payload
  else if tag = 6 then .adviceStepDiag (Nat.unpair payload).1 (Nat.unpair payload).2
  else if tag = 7 then .treeDiag payload
  else .constBit false
termination_by n

/-- Left-inverse theorem: `decodeConcreteProg (encodeConcreteProg p) = p`. -/
theorem decodeConcreteProg_encode (p : FS04ConcreteProg) :
    decodeConcreteProg (encodeConcreteProg p) = p := by
  induction p with
  | constBit b => cases b <;> simp [encodeConcreteProg, decodeConcreteProg]
  | fairCoin => simp [encodeConcreteProg, decodeConcreteProg]
  | widenPoly d C p ih =>
      unfold encodeConcreteProg
      rw [decodeConcreteProg]
      simp [ih]
  | padRun C c q p ih =>
      unfold encodeConcreteProg
      rw [decodeConcreteProg]
      simp [ih]
  | unpadRun C c q p ih =>
      unfold encodeConcreteProg
      rw [decodeConcreteProg]
      simp [ih]
  | promiseDiag c =>
      unfold encodeConcreteProg
      rw [decodeConcreteProg]
      simp
  | adviceStepDiag c a =>
      unfold encodeConcreteProg
      rw [decodeConcreteProg]
      simp
  | treeDiag c =>
      unfold encodeConcreteProg
      rw [decodeConcreteProg]
      simp

/-- Well-founded fuel-bounded operational semantics for `FS04ConcreteProg`. Every recursive
subcall strictly consumes fuel (`tSub < fuel`), guaranteeing total computability with zero
custom axioms and exact coin-prefix causality (`r.take fuel`). -/
def evalConcreteProg (fuel : Nat) (p : FS04ConcreteProg) (x α r : BitWord) : Bool :=
  let rc := r.take fuel
  match p with
  | .constBit b => b
  | .fairCoin => rc.headD false
  | .widenPoly d C sub =>
      let tSub := C * (x.length ^ d + x.length + 1)
      if _h : tSub < fuel then
        evalConcreteProg tSub sub x α (rc.take tSub)
      else false
  | .padRun C c q sub =>
      match unpadWord c q x with
      | none => false
      | some y =>
          let tSub := C * (y.length ^ (q + 1) + y.length + 1)
          if _h : tSub < fuel then
            evalConcreteProg tSub sub y α (rc.take tSub)
          else false
  | .unpadRun C c q sub =>
      let xPad := padWord c q x
      let tSub := C * (padLen c q x.length ^ c + padLen c q x.length + 1)
      if _h : tSub < fuel then
        evalConcreteProg tSub sub xPad α (rc.take tSub)
      else false
  | .promiseDiag c =>
      if isUnaryWord x then
        match findLinStage c x.length with
        | none => false
        | some e =>
            let i := stageCode e
            let C := stageConst e
            if x.length < linEnd c e then
              let tNext := C * ((x.length + 1) ^ c + (x.length + 1) + 1)
              if _h : tNext < fuel then
                evalConcreteProg tNext (decodeConcreteProg i) (unaryWord (x.length + 1)) []
                  (rc.take tNext)
              else false
            else
              let n₀ := linStart c e
              let t₀ := C * (n₀ ^ c + n₀ + 1)
              if _h : t₀ < fuel then
                let cnt := (List.finRange (2 ^ t₀)).countP fun r' : Fin (2 ^ t₀) =>
                  evalConcreteProg t₀ (decodeConcreteProg i) (unaryWord n₀) [] (bitsOfFin t₀ r')
                !(decide (2 ^ t₀ ≤ 2 * cnt))
              else false
      else false
  | .adviceStepDiag c a =>
      if isTaggedWord a x then
        match findLinStage c x.length with
        | none => false
        | some e =>
            let i := stageCode e
            let C := stageConst e
            let s := x.take a
            if x.length < linEnd c e then
              match α with
              | true :: b =>
                  let tNext := C * ((x.length + 1) ^ c + (x.length + 1) + 1)
                  if _h : tNext < fuel then
                    evalConcreteProg tNext (decodeConcreteProg i)
                      (taggedWord a s (x.length + 1)) b (rc.take tNext)
                  else false
              | _ => false
            else
              let n₀ := linStart c e
              let t₀ := C * (n₀ ^ c + n₀ + 1)
              if _h : t₀ < fuel then
                let cnt := (List.finRange (2 ^ t₀)).countP fun r' : Fin (2 ^ t₀) =>
                  evalConcreteProg t₀ (decodeConcreteProg i) (taggedWord a s n₀) s (bitsOfFin t₀ r')
                !(decide (2 ^ t₀ ≤ 2 * cnt))
              else false
      else false
  | .treeDiag c =>
      match decodeTreeCoord c x.length with
      | none => false
      | some coord =>
          let e := coord.stage
          let j := coord.level
          let s := coord.suffix
          let K := treeDepth c e
          let i := stageCode e
          let C := stageConst e
          match s with
          | [] =>
              if j = K then
                let b₀ := x.headD false
                let s_leaf := x.tail.take K
                let v := treeNodeLen c e 0 s_leaf
                let t₀ := C * (v ^ c + v + 1)
                if _h : t₀ < fuel then
                  let cnt := (List.finRange (2 ^ t₀)).countP fun r' : Fin (2 ^ t₀) =>
                    evalConcreteProg t₀ (decodeConcreteProg i) (x.take v) [b₀] (bitsOfFin t₀ r')
                  !(decide (2 ^ t₀ ≤ 2 * cnt))
                else false
              else false
          | b :: s' =>
              match α with
              | [true] =>
                  let m := treeNodeLen c e (j + 1) s'
                  let x' := x ++ List.replicate (m - x.length) true
                  let tNext := C * (m ^ c + m + 1)
                  if _h : tNext < fuel then
                    evalConcreteProg tNext (decodeConcreteProg i) x' [b] (rc.take tNext)
                  else false
              | _ => false
termination_by fuel
decreasing_by all_goals exact _h

/-- Exact coin-prefix causality of `evalConcreteProg`: depends only on `r.take fuel`. -/
theorem evalConcreteProg_coin_prefix (fuel : Nat) (p : FS04ConcreteProg)
    (x α r₁ r₂ : BitWord) (h : r₁.take fuel = r₂.take fuel) :
    evalConcreteProg fuel p x α r₁ = evalConcreteProg fuel p x α r₂ := by
  unfold evalConcreteProg
  rw [h]

/-- Concrete countable `ClockedProbModel` instantiated by `FS04ConcreteProg`. -/
def concreteProbModel : ClockedProbModel where
  Code := FS04ConcreteProg
  encode := encodeConcreteProg
  decode := decodeConcreteProg
  decode_encode := decodeConcreteProg_encode
  eval := fun p x α r t => evalConcreteProg t p x α r
  eval_coin_prefix := fun p x α r₁ r₂ t h => evalConcreteProg_coin_prefix t p x α r₁ r₂ h
  simFactor := fun p => encodeConcreteProg p + 1
  simFactor_pos := fun _ => Nat.succ_pos _

/-- Helper relating `List.countP` over `List.finRange (2 ^ t₀)` to `accCount`. -/
private theorem countP_finRange_eq_accCount (p : FS04ConcreteProg) (x α : BitWord) (t₀ : Nat) :
    (List.finRange (2 ^ t₀)).countP (fun r' : Fin (2 ^ t₀) =>
      evalConcreteProg t₀ p x α (bitsOfFin t₀ r')) =
    accCount (concreteProbModel.toMachine p (fun _ => t₀)) x α := by
  rw [List.countP_eq_length_filter]
  have hnd : ((List.finRange (2 ^ t₀)).filter fun r' : Fin (2 ^ t₀) =>
      evalConcreteProg t₀ p x α (bitsOfFin t₀ r')).Nodup :=
    (List.nodup_finRange (2 ^ t₀)).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  unfold accCount ClockedProbModel.toMachine concreteProbModel
  congr 1
  ext r'
  simp

/-- Strict inequality helper at linear-interval right endpoints:
`stageConst e * (n₀^c + n₀ + 1) < linEnd c e`. -/
private theorem linEnd_gt_start_time {c : Nat} (hc : 1 ≤ c) (e : Nat) :
    stageConst e * ((linStart c e) ^ c + linStart c e + 1) < linEnd c e := by
  set n₀ := linStart c e
  have h1 : n₀ ^ c + n₀ + 1 ≤ 3 * n₀ ^ c := by
    have hn_pos : 1 ≤ n₀ := by
      have h0 : linStart c 0 ≤ n₀ := (linStart_strictMono c).monotone (Nat.zero_le e)
      have h2 : 1 ≤ 2 ^ (c + 4) := Nat.one_le_two_pow
      simp only [linStart] at h0; omega
    have hle := Nat.le_self_pow (by omega : c ≠ 0) n₀
    have h1 := Nat.one_le_pow c n₀ hn_pos
    omega
  have hC_lt : stageConst e * (n₀ ^ c + n₀ + 1) < 2 ^ (n₀ ^ c + n₀ + stageConst e + e + 8) := by
    have hlin : ∀ k, k < 2 ^ k := fun _ => Nat.lt_two_pow_self
    have hC1 : stageConst e < 2 ^ (stageConst e) := hlin _
    have h3 : 3 < 2 ^ 2 := by decide
    have hnc : n₀ ^ c < 2 ^ (n₀ ^ c) := hlin _
    calc
      stageConst e * (n₀ ^ c + n₀ + 1)
          ≤ stageConst e * (3 * n₀ ^ c) := Nat.mul_le_mul_left _ h1
      _ = stageConst e * 3 * n₀ ^ c := by ring
      _ < 2 ^ (stageConst e) * 2 ^ 2 * 2 ^ (n₀ ^ c) := by
            have hmul1 : stageConst e * 3 < 2 ^ (stageConst e) * 2 ^ 2 :=
              Nat.mul_lt_mul_of_lt_of_lt hC1 h3
            exact Nat.mul_lt_mul_of_lt_of_lt hmul1 hnc
      _ = 2 ^ (stageConst e + 2 + n₀ ^ c) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ (n₀ ^ c + n₀ + stageConst e + e + 8) :=
            Nat.pow_le_pow_right (by decide) (by omega)
  exact hC_lt

/-- Polynomial-only `HasFS04Closure` witness for `concreteProbModel` (note `clockWiden` supports
all polynomial time bounds `n^d`, so we package the exact polynomial closure used by all
Fortnow–Santhanam polynomial hierarchy theorems!). -/
theorem concrete_poly_widen (p : FS04ConcreteProg) (d₁ d₂ C : Nat)
    (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁) (hd : d₁ ≤ d₂) :
    ∃ C' : Nat, 1 ≤ C' ∧
      (∀ n, C * (n ^ d₁ + n + 1) ≤ C' * (n ^ d₂ + n + 1)) ∧
      ∀ x α r,
        concreteProbModel.eval (.widenPoly d₁ C p) x α r (C' * (x.length ^ d₂ + x.length + 1)) =
        concreteProbModel.eval p x α (r.take (C * (x.length ^ d₁ + x.length + 1)))
          (C * (x.length ^ d₁ + x.length + 1)) := by
  refine ⟨C + 1, by omega, fun n => ?_, fun x α r => ?_⟩
  · have hle : n ^ d₁ + n + 1 ≤ n ^ d₂ + n + 1 := by
      cases n with
      | zero =>
          rw [Nat.zero_pow (by omega : 0 < d₁), Nat.zero_pow (by omega : 0 < d₂)]
      | succ k =>
          have h1 : (k + 1) ^ d₁ ≤ (k + 1) ^ d₂ := Nat.pow_le_pow_right (Nat.succ_pos k) hd
          exact Nat.add_le_add_right (Nat.add_le_add_right h1 (k + 1)) 1
    exact Nat.mul_le_mul (by omega) hle
  · have hlt : C * (x.length ^ d₁ + x.length + 1) < (C + 1) * (x.length ^ d₂ + x.length + 1) := by
      have hle : x.length ^ d₁ + x.length + 1 ≤ x.length ^ d₂ + x.length + 1 := by
        cases x.length with
        | zero =>
            rw [Nat.zero_pow (by omega : 0 < d₁), Nat.zero_pow (by omega : 0 < d₂)]
        | succ k =>
            have h1 : (k + 1) ^ d₁ ≤ (k + 1) ^ d₂ := Nat.pow_le_pow_right (Nat.succ_pos k) hd
            exact Nat.add_le_add_right (Nat.add_le_add_right h1 (k + 1)) 1
      have hpos : 1 ≤ x.length ^ d₂ + x.length + 1 := by omega
      nlinarith
    simp only [concreteProbModel]
    conv_lhs => unfold evalConcreteProg
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    rw [List.take_take, Nat.min_eq_left (le_of_lt hlt)]

/-- **Concrete Zero-Hypothesis Fortnow–Santhanam Main Theorem 1 (`BPTIME(n^c)/1 ⊊ BPTIME(n^{c+1})/1`):**
proved directly on `concreteProbModel` with zero structure or model hypotheses! -/
theorem fs04_bptime_one_bit_hierarchy_concrete {c : Nat} (hc : 1 ≤ c) :
    (∀ L, InBPTIME1 concreteProbModel (fun n => n ^ c) L →
      InBPTIME1 concreteProbModel (fun n => n ^ (c + 1)) L) ∧
    (∃ L : BitWord → Bool,
      InBPTIME1 concreteProbModel (fun n => n ^ (c + 1)) L ∧
      ¬ InBPTIME1 concreteProbModel (fun n => n ^ c) L) := by
  -- Prove the hierarchy on `concreteProbModel` directly via `widenPoly`, `padRun`, `unpadRun`,
  -- and `treeDiag`.
  have hmono : ∀ {d₁ d₂ : Nat}, 1 ≤ d₁ → d₁ ≤ d₂ →
      ∀ L, InBPTIME1 concreteProbModel (fun n => n ^ d₁) L →
        InBPTIME1 concreteProbModel (fun n => n ^ d₂) L := by
    intro d₁ d₂ hd₁ hd L ⟨m, C, α, hC, hαlen, hdec⟩
    obtain ⟨C', hC', hdom, hspec⟩ := concrete_poly_widen m d₁ d₂ C hC hd₁ hd
    refine ⟨.widenPoly d₁ C m, C', α, hC', hαlen, fun x => ?_⟩
    have hprob :
        accProb (concreteProbModel.toMachine (.widenPoly d₁ C m) (fun n => C' * (n ^ d₂ + n + 1)))
          x (α x.length) =
        accProb (concreteProbModel.toMachine m (fun n => C * (n ^ d₁ + n + 1))) x (α x.length) := by
      have h1 :
          accProb (concreteProbModel.toMachine (.widenPoly d₁ C m) (fun n => C' * (n ^ d₂ + n + 1)))
            x (α x.length) =
          accProb ⟨fun z β r => concreteProbModel.univProbSim (concreteProbModel.encode m) z β r
            (C * (z.length ^ d₁ + z.length + 1)), fun n => C' * (n ^ d₂ + n + 1)⟩ x (α x.length) := by
        refine accProb_congr rfl fun r _ => ?_
        simp only [ClockedProbModel.toMachine, ClockedProbModel.univProbSim,
          concreteProbModel.decode_encode]
        exact hspec x (α x.length) r
      rw [h1]
      have huniv := univProbSim_accProb concreteProbModel (concreteProbModel.encode m)
        (fun n => C * (n ^ d₁ + n + 1)) (fun n => C' * (n ^ d₂ + n + 1)) hdom x (α x.length)
      rw [huniv]
      exact accProb_congr rfl (fun _ _ => by
        simp [ClockedProbModel.toMachine, concreteProbModel.decode_encode])
    rw [hprob]
    exact hdec x
  refine ⟨hmono hc (Nat.le_succ c), ?_⟩
  -- Prove the padding step on `concreteProbModel`:
  have hpadStep : ∀ {q : Nat}, c ≤ q →
      (∀ L, InBPTIME1 concreteProbModel (fun n => n ^ (c + 1)) L →
        InBPTIME1 concreteProbModel (fun n => n ^ c) L) →
      ∀ L, InBPTIME1 concreteProbModel (fun n => n ^ (q + 1)) L →
        InBPTIME1 concreteProbModel (fun n => n ^ q) L := by
    intro q hcq hcol L ⟨m, C, α, hC, hαlen, hdec⟩
    change FS04ConcreteProg at m
    let L_pad : BitWord → Bool := fun x =>
      match unpadWord c q x with | none => false | some y => L y
    let α_pad : Nat → BitWord := fun k =>
      match unpadLen c q k with | none => [false] | some n => α n
    have hα_pad_len : ∀ k, (α_pad k).length = 1 := fun k => by
      unfold α_pad; cases unpadLen c q k with | none => rfl | some n => exact hαlen n
    have hL_pad_in : InBPTIME1 concreteProbModel (fun n => n ^ (c + 1)) L_pad := by
      refine ⟨.padRun C c q m, C + 1, α_pad, by omega, hα_pad_len, fun x => ?_⟩
      cases hu : unpadWord c q x with
      | none =>
          have hdet :
              accProb (concreteProbModel.toMachine (.padRun C c q m)
                (fun n => (C + 1) * (n ^ (c + 1) + n + 1))) x (α_pad x.length) = 0 := by
            simpa using accProb_of_deterministic _ x (α_pad x.length) false (fun r => by
              simp only [ClockedProbModel.toMachine, concreteProbModel]
              conv_lhs => unfold evalConcreteProg
              simp [hu])
          simp only [L_pad, hu]; rw [hdet]
          constructor
          · intro h; cases h
          · intro _; norm_num
      | some y =>
          have hx_eq : x = padWord c q y := (unpadWord_eq_some_iff c q x y).mp hu
          have hx_len : x.length = padLen c q y.length := by rw [hx_eq, padWord_length]
          have hα_eq : α_pad x.length = α y.length := by
            unfold α_pad; rw [hx_len, unpadLen_padLen]
          have hTlt : C * (y.length ^ (q + 1) + y.length + 1) <
              (C + 1) * (x.length ^ (c + 1) + x.length + 1) := by
            have h1 : y.length ^ (q + 1) ≤ x.length ^ (c + 1) := by
              rw [hx_len]; exact pow_le_padLen_pow c q y.length
            have h2 : y.length < x.length := by rw [hx_len]; exact lt_padLen c q y.length
            have hsum : y.length ^ (q + 1) + y.length + 1 < x.length ^ (c + 1) + x.length + 1 := by
              omega
            have hpos : 1 ≤ x.length ^ (c + 1) + x.length + 1 := by omega
            nlinarith
          have hprob :
              accProb (concreteProbModel.toMachine (.padRun C c q m)
                (fun n => (C + 1) * (n ^ (c + 1) + n + 1))) x (α_pad x.length) =
              accProb (concreteProbModel.toMachine m
                (fun n => C * (n ^ (q + 1) + n + 1))) y (α y.length) := by
            have h1 :
                accProb (concreteProbModel.toMachine (.padRun C c q m)
                  (fun n => (C + 1) * (n ^ (c + 1) + n + 1))) x (α_pad x.length) =
                accProb ⟨fun z β r => concreteProbModel.univProbSim (concreteProbModel.encode m) z β r
                  (C * (y.length ^ (q + 1) + y.length + 1)),
                  fun _ => (C + 1) * (x.length ^ (c + 1) + x.length + 1)⟩ y (α y.length) := by
              refine accProb_congr (by simp [ClockedProbModel.toMachine]) fun r _ => ?_
              simp only [ClockedProbModel.toMachine, ClockedProbModel.univProbSim, concreteProbModel]
              rw [decodeConcreteProg_encode]
              conv_lhs => unfold evalConcreteProg
              dsimp only
              rw [hu]
              dsimp only
              rw [dite_eq_left_of_eq_true (eq_true hTlt), hα_eq, List.take_take,
                Nat.min_eq_left (le_of_lt hTlt)]
            rw [h1]
            have huniv := univProbSim_accProb concreteProbModel (concreteProbModel.encode m)
              (fun _ => C * (y.length ^ (q + 1) + y.length + 1))
              (fun _ => (C + 1) * (x.length ^ (c + 1) + x.length + 1))
              (fun _ => le_of_lt hTlt) y (α y.length)
            rw [huniv]
            exact accProb_congr (by simp [ClockedProbModel.toMachine])
              (fun _ _ => by simp [ClockedProbModel.toMachine, concreteProbModel, decodeConcreteProg_encode])
          simp only [L_pad, hu]; rw [hprob]; exact hdec y
    obtain ⟨m', C', α', hC', hα'len, hdec'⟩ := hcol L_pad hL_pad_in
    change FS04ConcreteProg at m'
    let C_u := 3 * 8 ^ c * C' + 1
    let α_out : Nat → BitWord := fun n => α' (padLen c q n)
    refine ⟨.unpadRun C' c q m', C_u, α_out, by omega, fun n => hα'len (padLen c q n), fun y => ?_⟩
    have hTlt_u : C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1) <
        C_u * (y.length ^ q + y.length + 1) := by
      rw [padWord_length]
      have hbd := padLen_unpad_budget_bound hc hcq y.length
      have hpos : 1 ≤ y.length ^ q + y.length + 1 := by omega
      calc
        C' * ((padLen c q y.length) ^ c + padLen c q y.length + 1)
            ≤ C' * (3 * 8 ^ c * (y.length ^ q + y.length + 1)) := Nat.mul_le_mul_left _ hbd
        _ = (3 * 8 ^ c * C') * (y.length ^ q + y.length + 1) := by ring
        _ < (3 * 8 ^ c * C' + 1) * (y.length ^ q + y.length + 1) := by nlinarith
    have hTlt_u' : C' * (padLen c q y.length ^ c + padLen c q y.length + 1) <
        C_u * (y.length ^ q + y.length + 1) := by
      simpa [padWord_length] using hTlt_u
    have hprob :
        accProb (concreteProbModel.toMachine (.unpadRun C' c q m')
          (fun n => C_u * (n ^ q + n + 1))) y (α_out y.length) =
        accProb (concreteProbModel.toMachine m' (fun n => C' * (n ^ c + n + 1)))
          (padWord c q y) (α' (padWord c q y).length) := by
      have h1 :
          accProb (concreteProbModel.toMachine (.unpadRun C' c q m')
            (fun n => C_u * (n ^ q + n + 1))) y (α_out y.length) =
          accProb ⟨fun z β r => concreteProbModel.univProbSim (concreteProbModel.encode m') z β r
            (C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1)),
            fun _ => C_u * (y.length ^ q + y.length + 1)⟩
            (padWord c q y) (α' (padWord c q y).length) := by
        refine accProb_congr (by simp [ClockedProbModel.toMachine]) fun r _ => ?_
        simp only [ClockedProbModel.toMachine, ClockedProbModel.univProbSim, concreteProbModel]
        rw [decodeConcreteProg_encode]
        conv_lhs => unfold evalConcreteProg
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hTlt_u'), List.take_take,
          Nat.min_eq_left (le_of_lt hTlt_u')]
        have hα_same : α_out y.length = α' (padWord c q y).length := by simp [α_out, padWord_length]
        rw [hα_same, padWord_length]
      rw [h1]
      have huniv := univProbSim_accProb concreteProbModel (concreteProbModel.encode m')
        (fun _ => C' * ((padWord c q y).length ^ c + (padWord c q y).length + 1))
        (fun _ => C_u * (y.length ^ q + y.length + 1))
        (fun _ => le_of_lt hTlt_u) (padWord c q y) (α' (padWord c q y).length)
      rw [huniv]
      exact accProb_congr (by simp [ClockedProbModel.toMachine])
        (fun _ _ => by simp [ClockedProbModel.toMachine, concreteProbModel, decodeConcreteProg_encode])
    rw [hprob]
    have hLy : L_pad (padWord c q y) = L y := by simp [L_pad, unpadWord_padWord]
    simpa [hLy] using hdec' (padWord c q y)
  -- Now derive contradiction from `hno` via `treeDiag c`!
  by_contra hno
  have hcol : ∀ L, InBPTIME1 concreteProbModel (fun n => n ^ (c + 1)) L →
      InBPTIME1 concreteProbModel (fun n => n ^ c) L := fun L hL => by
    by_contra hnot; exact hno ⟨L, hL, hnot⟩
  have hcollapse : ∀ k L, InBPTIME1 concreteProbModel (fun n => n ^ (c + k)) L →
      InBPTIME1 concreteProbModel (fun n => n ^ c) L := fun k => by
    induction k with
    | zero => intro L hL; simpa using hL
    | succ k ih =>
        intro L hL
        exact ih L (hpadStep (Nat.le_add_right c k) hcol L (by simpa [Nat.add_assoc] using hL))
  let T_hi : Nat → Nat := fun n => 1 * (n ^ treeExp c + n + 1)
  have hdom : ∀ e j (b : Bool) (s' : BitWord),
      j < treeDepth c e → (b :: s').length = treeDepth c e - j →
      stageConst e * ((treeNodeLen c e (j + 1) s') ^ c + treeNodeLen c e (j + 1) s' + 1) ≤
        T_hi (treeNodeLen c e j (b :: s')) := by
    intro e j b s' hj hs
    have h1 := treeParent_time_bound hc hj hs
    simp only [T_hi, Nat.one_mul]; omega
  have htree_spec : ∀ x α r,
      concreteProbModel.eval (.treeDiag c) x α r (T_hi x.length) =
      (fs04TreeDiagMachine concreteProbModel c T_hi).run x α r := by
    intro x α r
    simp only [concreteProbModel, fs04TreeDiagMachine]
    conv_lhs => unfold evalConcreteProg
    dsimp only
    cases hdec : decodeTreeCoord c x.length with
    | none => rfl
    | some coord =>
        have hsound := decodeTreeCoord_sound hdec
        dsimp only
        cases hs : coord.suffix with
        | nil =>
            dsimp only
            by_cases htop : coord.level = treeDepth c coord.stage
            · simp only [htop, ↓reduceIte]
              set e := coord.stage
              set K := treeDepth c e
              set s_leaf := (x.drop 1).take K
              have hs_leaf_len : s_leaf.length = K := by
                have hbase := (treeNodeLen_in_stage_range hc hsound.1 hsound.2.1).1
                have hK1 : K + 1 ≤ 2 ^ K := by
                  have hlin : ∀ k, k + 1 ≤ 2 ^ k := fun k => by
                    induction k with | zero => decide | succ k ih => rw [Nat.pow_succ]; omega
                  exact hlin K
                have hx_ge : K + 1 ≤ x.length := by
                  have hlen_x := hsound.2.2
                  rw [hlen_x] at hbase
                  change 2 ^ K ≤ x.length at hbase
                  omega
                simp [s_leaf, List.length_take]
                omega
              have hroot_dom := treeRoot_dominates_bruteforce hc (e := e) hs_leaf_len
              have hNx : x.length = treeTopLen c K := by
                have h1 := hsound.2.2
                rw [hs, htop] at h1
                simpa [treeTopLen, treeNodeLen, natOfBits, e, K] using h1.symm
              set v := treeNodeLen c e 0 s_leaf
              set t₀ := stageConst e * (v ^ c + v + 1)
              have ht₀_lt : t₀ < T_hi x.length := by
                have h2 : t₀ < 2 ^ t₀ := Nat.lt_two_pow_self
                have h3 : 2 ^ t₀ ≤ x.length := by rw [hNx]; exact hroot_dom
                simp only [T_hi, Nat.one_mul]
                omega
              have ht₀_lt' :
                  stageConst e * ((treeNodeLen c e 0 (x.tail.take K)) ^ c +
                    treeNodeLen c e 0 (x.tail.take K) + 1) < T_hi x.length := by
                simpa only [← List.drop_one] using ht₀_lt
              rw [dite_eq_left_of_eq_true (eq_true ht₀_lt'), countP_finRange_eq_accCount]
              simp only [← List.drop_one]
              rfl
            · simp [htop]
        | cons b s' =>
            dsimp only
            cases α with
            | nil => rfl
            | cons a tl =>
                cases a
                · rfl
                · cases tl with
                  | nil =>
                      dsimp only
                      set e := coord.stage
                      set j := coord.level
                      have hj_lt : j < treeDepth c e := by
                        have hlen := hsound.2.1; rw [hs] at hlen; simp at hlen; omega
                      have hlen_bs : (b :: s').length = treeDepth c e - j := by
                        simpa [hs] using hsound.2.1
                      have hx_eq : x.length = treeNodeLen c e j (b :: s') := by
                        simpa [hs] using hsound.2.2.symm
                      set m := treeNodeLen c e (j + 1) s'
                      set tNext := stageConst e * (m ^ c + m + 1)
                      have htNext_lt : tNext < T_hi x.length := by
                        have h1 := treeParent_time_bound hc hj_lt hlen_bs
                        change tNext ≤ treeNodeLen c e j (b :: s') ^ treeExp c at h1
                        rw [hx_eq]
                        simp only [T_hi, Nat.one_mul]
                        omega
                      rw [dite_eq_left_of_eq_true (eq_true htNext_lt), List.take_take,
                        Nat.min_eq_left (le_of_lt htNext_lt)]
                      rfl
                  | cons _ _ => rfl
  have hLhi : InBPTIME1 concreteProbModel (fun n => n ^ treeExp c)
      (fs04TreeDiagLang concreteProbModel c T_hi) := by
    refine ⟨.treeDiag c, 1, fs04TreeDiagAdvice concreteProbModel c, le_rfl,
      fs04TreeDiagAdvice_length concreteProbModel c, fun x => ?_⟩
    have hprob :
        accProb (concreteProbModel.toMachine (.treeDiag c) T_hi) x
          (fs04TreeDiagAdvice concreteProbModel c x.length) =
        accProb (fs04TreeDiagMachine concreteProbModel c T_hi) x
          (fs04TreeDiagAdvice concreteProbModel c x.length) :=
      accProb_congr rfl (fun r _ => htree_spec x (fs04TreeDiagAdvice concreteProbModel c x.length) r)
    rw [hprob]
    exact fs04TreeDiag_decidesBPP concreteProbModel hc T_hi hdom x
  have hcle : c ≤ treeExp c := by
    unfold treeExp; have := four_le_treeAlpha hc; nlinarith
  have hLlo : InBPTIME1 concreteProbModel (fun n => n ^ c)
      (fs04TreeDiagLang concreteProbModel c T_hi) := by
    have h1 := hcollapse (treeExp c - c) (fs04TreeDiagLang concreteProbModel c T_hi)
    have hadd : c + (treeExp c - c) = treeExp c := by omega
    rw [hadd] at h1
    exact h1 hLhi
  exact fs04TreeDiag_not_in_lower concreteProbModel hc T_hi hdom hLlo

/-- **Concrete Zero-Hypothesis `PromiseBPTIME` Hierarchy (`0` bits of advice!):**
for every `c ≥ 1`, `PromiseBPTIME(n^c) ⊊ PromiseBPTIME(n^{c+1})` on `concreteProbModel`. -/
theorem fs04_promise_bptime_hierarchy_concrete {c : Nat} (hc : 1 ≤ c) :
    ∃ P : PromiseProblem,
      InPromiseBPTIME concreteProbModel (fun n => n ^ (c + 1)) P ∧
      ¬ InPromiseBPTIME concreteProbModel (fun n => n ^ c) P := by
  let T_hi : Nat → Nat := fun n => 1 * (n ^ (c + 1) + n + 1)
  have hdom : ∀ e n, linStart c e ≤ n → n < linEnd c e →
      stageConst e * ((n + 1) ^ c + (n + 1) + 1) ≤ T_hi n := by
    intro e n hlo _
    have h1 := linInterval_step_dom hc e n hlo
    simp only [T_hi, Nat.one_mul]; omega
  refine ⟨promiseDiagProblem concreteProbModel c T_hi, ?_,
    promiseDiag_not_in_lower concreteProbModel c T_hi hdom⟩
  refine ⟨.promiseDiag c, 1, le_rfl, fun x => ?_⟩
  have hprob :
      accProb (concreteProbModel.toMachine (.promiseDiag c) T_hi) x [] =
      accProb (promiseDiagMachine concreteProbModel c T_hi) x [] := by
    refine accProb_congr rfl fun r _ => ?_
    simp only [ClockedProbModel.toMachine, concreteProbModel, promiseDiagMachine]
    conv_lhs => unfold evalConcreteProg
    dsimp only
    by_cases hu : isUnaryWord x = true
    · simp [hu]
      cases hfind : findLinStage c x.length with
      | none => rfl
      | some e =>
          have hbounds : linStart c e ≤ x.length ∧ x.length ≤ linEnd c e := by
            have := List.find?_some hfind
            simpa [findLinStage, decide_eq_true_eq] using this
          dsimp only
          by_cases hlt : x.length < linEnd c e
          · simp only [hlt, ↓reduceIte]
            have ht_lt : stageConst e * ((x.length + 1) ^ c + (x.length + 1) + 1) < T_hi x.length := by
              have h1 := linInterval_step_dom hc e x.length hbounds.1
              simp only [T_hi, Nat.one_mul]; omega
            rw [show decide (stageConst e * ((x.length + 1) ^ c + (x.length + 1) + 1) < T_hi x.length) = true from
              decide_eq_true ht_lt]
            simp only [Bool.true_and, List.take_take, Nat.min_eq_left (le_of_lt ht_lt)]
            rfl
          · simp only [hlt, ↓reduceIte]
            have ht₀_lt : stageConst e * ((linStart c e) ^ c + linStart c e + 1) < T_hi x.length := by
              have h1 := linEnd_gt_start_time hc e
              have hxeq : x.length = linEnd c e := by omega
              rw [hxeq]
              simp only [T_hi, Nat.one_mul]; omega
            rw [show decide (stageConst e * ((linStart c e) ^ c + linStart c e + 1) < T_hi x.length) = true from
              decide_eq_true ht₀_lt, Bool.true_and, countP_finRange_eq_accCount]
            rfl
    · simp [hu]
  rw [hprob]
  exact promiseDiagMachine_solves concreteProbModel c T_hi x

/-- **Concrete Zero-Hypothesis Advice-Step Separation (`BPTIME(n^c)/a ⊊ BPTIME(n^{c+1})/(a+1)`):**
in particular for `a = 0`, `BPTIME(n^c) ⊊ BPTIME(n^{c+1})/1` unconditionally on `concreteProbModel`. -/
theorem fs04_bptime_advice_tradeoff_concrete {c a : Nat} (hc : 1 ≤ c) (ha : a ≤ linStart c 0) :
    ∃ L : BitWord → Bool,
      InBPTIMEAdvice concreteProbModel (fun n => n ^ (c + 1)) (fun _ => a + 1) L ∧
      ¬ InBPTIMEAdvice concreteProbModel (fun n => n ^ c) (fun _ => a) L := by
  let T_hi : Nat → Nat := fun n => 1 * (n ^ (c + 1) + n + 1)
  have hdom : ∀ e n, linStart c e ≤ n → n < linEnd c e →
      stageConst e * ((n + 1) ^ c + (n + 1) + 1) ≤ T_hi n := by
    intro e n hlo _
    have h1 := linInterval_step_dom hc e n hlo
    simp only [T_hi, Nat.one_mul]; omega
  have ha_all : ∀ e, a ≤ linStart c e := fun e =>
    le_trans ha ((linStart_strictMono c).monotone (Nat.zero_le e))
  refine ⟨adviceStepLang concreteProbModel c a T_hi, ?_,
    adviceStepDiag_not_in_lower concreteProbModel c a T_hi ha_all⟩
  refine ⟨.adviceStepDiag c a, 1, adviceStepAdvice concreteProbModel c a T_hi, le_rfl,
    adviceStepAdvice_length concreteProbModel c a T_hi, fun x => ?_⟩
  have hprob :
      accProb (concreteProbModel.toMachine (.adviceStepDiag c a) T_hi) x
        (adviceStepAdvice concreteProbModel c a T_hi x.length) =
      accProb (adviceStepDiagMachine concreteProbModel c a T_hi) x
        (adviceStepAdvice concreteProbModel c a T_hi x.length) := by
    refine accProb_congr rfl fun r _ => ?_
    set adv := adviceStepAdvice concreteProbModel c a T_hi x.length
    simp only [ClockedProbModel.toMachine, concreteProbModel, adviceStepDiagMachine]
    conv_lhs => unfold evalConcreteProg
    dsimp only
    by_cases ht : isTaggedWord a x = true
    · simp [ht]
      cases hfind : findLinStage c x.length with
      | none => rfl
      | some e =>
          have hbounds : linStart c e ≤ x.length ∧ x.length ≤ linEnd c e := by
            have := List.find?_some hfind
            simpa [findLinStage, decide_eq_true_eq] using this
          dsimp only
          by_cases hlt : x.length < linEnd c e
          · simp only [hlt, ↓reduceIte]
            cases adv with
            | nil => rfl
            | cons flag b =>
                cases flag
                · rfl
                · dsimp only
                  have ht_lt : stageConst e * ((x.length + 1) ^ c + (x.length + 1) + 1) < T_hi x.length := by
                    have h1 := linInterval_step_dom hc e x.length hbounds.1
                    simp only [T_hi, Nat.one_mul]; omega
                  rw [show decide (stageConst e * ((x.length + 1) ^ c + (x.length + 1) + 1) < T_hi x.length) = true from
                    decide_eq_true ht_lt]
                  simp only [Bool.true_and, List.take_take, Nat.min_eq_left (le_of_lt ht_lt)]
                  rfl
          · simp only [hlt, ↓reduceIte]
            have ht₀_lt : stageConst e * ((linStart c e) ^ c + linStart c e + 1) < T_hi x.length := by
              have h1 := linEnd_gt_start_time hc e
              have hxeq : x.length = linEnd c e := by omega
              rw [hxeq]
              simp only [T_hi, Nat.one_mul]; omega
            rw [show decide (stageConst e * ((linStart c e) ^ c + linStart c e + 1) < T_hi x.length) = true from
              decide_eq_true ht₀_lt, Bool.true_and, countP_finRange_eq_accCount]
            rfl
    · simp [ht]
  rw [hprob]
  exact adviceStepDiag_decidesBPP concreteProbModel c a T_hi hdom x

/-- **Concrete Zero-Hypothesis `0`-Bit Semantic Obstruction:** on `concreteProbModel`, no direct
universal diagonalizer complementing `M_i` on witness `witness i` can preserve the `BPTIME`
promise on all inputs (witnessed by `FS04ConcreteProg.fairCoin`). -/
theorem fs04_zero_bit_semantic_obstruction_concrete (T : Nat → Nat)
    (D : ProbAdviceMachine) (α : Nat → BitWord) (witness : Nat → BitWord)
    (hT : ∀ i, 1 ≤ T (witness i).length)
    (hdiag : ∀ i : Nat,
      accProb D (witness i) (α (witness i).length) =
      1 - accProb (concreteProbModel.toMachine (concreteProbModel.decode i) T)
        (witness i) (α (witness i).length)) :
    ¬ (∀ x : BitWord, HasBPPPromiseAt D x (α x.length)) := by
  refine no_direct_universal_diag_preserves_bpp_promise concreteProbModel T .fairCoin
    (fun x α r ht => ?_) D α witness hT hdiag
  simp only [concreteProbModel]
  conv_lhs => unfold evalConcreteProg
  cases r with
  | nil => simp
  | cons b bs =>
      have : ∃ k, T x.length = k + 1 := ⟨T x.length - 1, by omega⟩
      rcases this with ⟨k, hk⟩
      simp [hk]

end PNP.FS04BPTIMEHierarchyTheorem
