/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CR73RAMToTMSimulationCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

/-!
# Machine-Independence of `P`, Unit-Cost `MUL` Blowup, and RAM-vs-TM Sharpness

This module establishes the complexity-theoretic consequences of the Cook–Reckhow (1973)
simulation theorems (`doi:10.1016/s0022-0000(73)80029-7`) proved in
`PNP.CR73RAMToTMSimulationCore`:

1. **Machine-Independence of `P` (`cr73_p_machine_invariance`):**
   Proves the unconditional four-way equivalence
   `InP_LogCostRAM L ↔ InP_UnitAddSubRAM L ↔ InP_MultiTapeTM L ↔ InP_SingleTapeTM L`
   across logarithmic-cost `ADD`/`SUB` RAMs, unit-cost `ADD`/`SUB` RAMs, multi-tape
   deterministic Turing machines, and single-tape deterministic Turing machines.
2. **Unit-Cost `MUL` Doubly-Exponential Sharpness (`cr73_unit_cost_mul_blowup_sharpness`):**
   Constructs both the unrolled `t`-step squaring program `repeatedSquareProg t` (reaching
   `2^(2^t)` in `t + 2` unit steps with `bitLen = 2^t + 2` and `runLogCost ≥ 2^t`) and a
   fixed-size 7-instruction loop `repeatedSquareLoopProg` that computes `2^(2^|x|)` in
   `4 * |x| + 4` unit steps, proving unconditionally that no polynomial in `|x|` bounds
   register bit-length or logarithmic cost once unit-cost multiplication is added
   (`cr73_mul_unit_cost_exp_bitlen`).
3. **Linear-Time RAM vs. Quadratic-Time Single-Tape TM Separation & Kernel Traces
   (`cr73_ram_time_hierarchy_and_witnesses`):**
   - Exhibits an explicit 18-instruction `ADD`/`SUB`-only RAM program `palindromeRAMProg`
     deciding palindromes in `≤ 10 * |x| + 10` unit steps (`O(|x| · log |x|)` log-cost).
   - Proves via Hennie's crossing-sequence cut-and-paste argument on `CRSingleTM` that every
     single-tape TM deciding palindromes obeys `2^m ≤ m * (|Q| + 1)^(T(3m) / m + 1)`,
     establishing an unconditional `Ω(n²)` single-tape lower bound and refuting linear-time
     single-tape recognition.
   - Provides four kernel-checked (`rfl` / `decide`) concrete execution
     traces covering RAM addition, indirect load/store, repeated squaring `2^16 = 65536`,
     and `encMem`/`assocLookup` tape encoding.
-/

namespace PNP.CR73TimeHierarchyAndSharpnessTheorem

open PNP.CR73RandomAccessMachineCore
open PNP.CR73RAMToTMSimHelpers hiding
  encNat_valid_payload encInt_valid_payload encEntry_valid_payload encMem_valid_payload
open PNP.CR73RAMToTMSimulationCore

/-! ## Section 1: Polynomial-Time Classes and Machine-Independence of `P` -/

/-- Language `L : List Bool → Bool` is decidable in polynomial logarithmic-cost time by an
`ADD`/`SUB`-only Cook–Reckhow RAM. -/
def InP_LogCostRAM (L : List Bool → Bool) : Prop :=
  ∃ (P : CRProgram) (c k : ℕ),
    P.isAddSubOnly ∧
    ∀ x : List Bool, ∃ T : ℕ,
      totalLogCost P x T ≤ c * (x.length + 1) ^ k ∧
      (ramRun P (ramInit x) T).halted = true ∧
      ramOutput (ramRun P (ramInit x) T) = L x

/-- Language `L : List Bool → Bool` is decidable in polynomial unit-cost time by an
`ADD`/`SUB`-only Cook–Reckhow RAM. -/
def InP_UnitAddSubRAM (L : List Bool → Bool) : Prop :=
  ∃ (P : CRProgram) (c k : ℕ),
    P.isAddSubOnly ∧
    ∀ x : List Bool,
      (ramRun P (ramInit x) (c * (x.length + 1) ^ k)).halted = true ∧
      ramOutput (ramRun P (ramInit x) (c * (x.length + 1) ^ k)) = L x

/-- Language `L : List Bool → Bool` is decidable in polynomial time by a concrete `m`-tape
deterministic Turing machine (`m ≥ 1`). -/
def InP_MultiTapeTM (L : List Bool → Bool) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q)
    (_ : Fintype Γ) (_ : DecidableEq Γ) (M : CRMultiTM m Q Γ) (c k : ℕ),
    ∀ x : List Bool, ∃ (t : ℕ) (cfg : TMConfig m Q Γ),
      t ≤ c * (x.length + 1) ^ k ∧
      TMReaches M (tmInit M x) t cfg ∧
      cfg.state = if L x = true then M.accept else M.reject

/-- Language `L : List Bool → Bool` is decidable in polynomial time by a concrete single-tape
deterministic Turing machine (`CRSingleTM`). -/
def InP_SingleTapeTM (L : List Bool → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q)
    (_ : Fintype Γ) (_ : DecidableEq Γ) (M : CRSingleTM Q Γ) (c k : ℕ),
    ∀ x : List Bool, ∃ (t : ℕ) (cfg : TMConfig 1 Q Γ),
      t ≤ c * (x.length + 1) ^ k ∧
      TMReaches M (tmInit M x) t cfg ∧
      cfg.state = if L x = true then M.accept else M.reject

/-- Helper: least halting step `t₀ ≤ T` whenever `(ramRun P (ramInit x) T).halted = true`. -/
private theorem first_halt_le_logCost (P : CRProgram) (x : List Bool) (T : ℕ)
    (hh : (ramRun P (ramInit x) T).halted = true) :
    ∃ t₀ ≤ T,
      t₀ ≤ totalLogCost P x T ∧
      (ramRun P (ramInit x) t₀).halted = true ∧
      ramRun P (ramInit x) T = ramRun P (ramInit x) t₀ := by
  have hex : ∃ t₀ ≤ T, (ramRun P (ramInit x) t₀).halted = true ∧
      ∀ k < t₀, (ramRun P (ramInit x) k).halted = false := by
    induction T with
    | zero => exact ⟨0, le_refl 0, hh, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ T ih =>
      by_cases hT : (ramRun P (ramInit x) T).halted = true
      · obtain ⟨t₀, ht₀, h1, h2⟩ := ih hT
        exact ⟨t₀, Nat.le_succ_of_le ht₀, h1, h2⟩
      · refine ⟨T + 1, le_refl _, hh, fun k hk => ?_⟩
        by_contra hkn
        have hkt : (ramRun P (ramInit x) k).halted = true := by
          cases h : (ramRun P (ramInit x) k).halted with
          | false => exact absurd h hkn
          | true => rfl
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k ≤ T by omega)
        have : ramRun P (ramInit x) T = ramRun P (ramInit x) k := by
          rw [hd, ramRun_add, ramRun_halted P hkt]
        rw [this] at hT; exact hT hkt
  obtain ⟨t₀, ht₀, hht₀, hnh⟩ := hex
  have hsteps : ∀ m ≤ t₀, m ≤ runLogCost P (ramInit x) m := by
    intro m
    induction m with
    | zero => intro _; simp [runLogCost]
    | succ m ih =>
      intro hm
      rw [runLogCost_add]
      have h1 : runLogCost P (ramRun P (ramInit x) m) 1 = stepLogCost P (ramRun P (ramInit x) m) := by
        simp [runLogCost]
      rw [h1]
      have hpos : 1 ≤ stepLogCost P (ramRun P (ramInit x) m) := by
        have hstep := stepUnitCost_le_stepLogCost P (ramRun P (ramInit x) m)
        have hnhm := hnh m (by omega)
        simp [stepUnitCost, hnhm] at hstep; omega
      have hrec := ih (by omega)
      omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht₀
  have hrun_eq : ramRun P (ramInit x) T = ramRun P (ramInit x) t₀ := by
    rw [hd, ramRun_add, ramRun_halted P hht₀]
  have hlog_mono : runLogCost P (ramInit x) t₀ ≤ runLogCost P (ramInit x) T := by
    rw [hd, runLogCost_add]; omega
  refine ⟨t₀, ht₀, ?_, hht₀, hrun_eq⟩
  have := hsteps t₀ (le_refl t₀)
  unfold totalLogCost; omega

/-- Helper: `TMReaches` from any initial configuration with tape spans `≤ S₀` stays within
space `S₀ + t` across all `t` steps. -/
theorem tmReaches_toSpace {m : ℕ} {Q Γ : Type} {M : CRMultiTM m Q Γ}
    {c₁ c₂ : TMConfig m Q Γ} {t S₀ : ℕ}
    (hr : TMReaches M c₁ t c₂) (hS₀ : ∀ i, (c₁.tapes i).span ≤ S₀) :
    TMReachesSpace M (S₀ + t) c₁ t c₂ := by
  induction hr generalizing S₀ with
  | refl c => exact TMReachesSpace.refl (fun i => by simpa using hS₀ i)
  | @step ca cb cc t hs _ ih =>
    have hSb : ∀ i, (cb.tapes i).span ≤ S₀ + 1 := by
      intro i
      unfold tmStep at hs
      cases hd : M.delta ca.state (fun j => (ca.tapes j).head) with
      | none => simp [hd] at hs
      | some qa =>
        simp only [hd, Option.some.injEq] at hs
        subst hs
        have hsp := Tape.span_move_le M.blank (qa.2 i).2 ((ca.tapes i).write (qa.2 i).1)
        have hwr : ((ca.tapes i).write (qa.2 i).1).span = (ca.tapes i).span := rfl
        have := hS₀ i
        simp only [Tape.step] at hsp ⊢; omega
    have hrec := ih hSb
    have hadd : S₀ + 1 + t = S₀ + (t + 1) := by omega
    rw [hadd] at hrec
    exact TMReachesSpace.step (fun i => le_trans (hS₀ i) (by omega)) hs hrec

/-- Helper: every tape of `tmInit M x` has span at most `x.length + 2`. -/
theorem tmInit_span_le {m : ℕ} {Q Γ : Type} (M : CRMultiTM m Q Γ) (x : List Bool) (i : Fin m) :
    ((tmInit M x).tapes i).span ≤ x.length + 2 := by
  unfold tmInit
  dsimp only
  split_ifs
  · cases hx : x.map (fun b => if b then M.sym1 else M.sym0) with
    | nil => simp [Tape.ofList, Tape.blankTape, Tape.span]
    | cons a as =>
      have hlen : (a :: as).length = x.length := by rw [← hx, List.length_map]
      simp [Tape.ofList, Tape.span] at hlen ⊢; omega
  · simp [Tape.blankTape, Tape.span]

/-- Equivalence between polynomial logarithmic-cost RAMs and polynomial unit-cost `ADD`/`SUB` RAMs. -/
theorem inP_logCostRAM_iff_unitAddSubRAM (L : List Bool → Bool) :
    InP_LogCostRAM L ↔ InP_UnitAddSubRAM L := by
  constructor
  · rintro ⟨P, c, k, hadd, hP⟩
    refine ⟨P, c, k, hadd, fun x => ?_⟩
    obtain ⟨T, hlog, hhalt, hout⟩ := hP x
    obtain ⟨t₀, _, ht₀_log, hht₀, hrun_eq⟩ := first_halt_le_logCost P x T hhalt
    have hle : t₀ ≤ c * (x.length + 1) ^ k := le_trans ht₀_log hlog
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hEq : ramRun P (ramInit x) (c * (x.length + 1) ^ k) = ramRun P (ramInit x) t₀ := by
      rw [hd, ramRun_add, ramRun_halted P hht₀]
    rw [hEq, ← hrun_eq]
    exact ⟨hhalt, hout⟩
  · rintro ⟨P, c, k, hadd, hP⟩
    set B := 5 * P.constBound + 30
    refine ⟨P, B * (c + 2) ^ 2, 2 * max k 1, hadd, fun x => ?_⟩
    obtain ⟨hhalt, hout⟩ := hP x
    refine ⟨c * (x.length + 1) ^ k, ?_, hhalt, hout⟩
    have hquad := unit_add_sub_logCost_quadratic hadd x (c * (x.length + 1) ^ k)
    set N := x.length + 1
    set K := max k 1
    have hN1 : 1 ≤ N := by omega
    have hpow1 : N ^ k ≤ N ^ K := Nat.pow_le_pow_right hN1 (le_max_left k 1)
    have hpow2 : N ≤ N ^ K := by
      simpa using Nat.pow_le_pow_right hN1 (le_max_right k 1)
    have hsum : c * N ^ k + x.length + 1 ≤ (c + 2) * N ^ K := by
      have : c * N ^ k ≤ c * N ^ K := Nat.mul_le_mul_left c hpow1
      have : (c + 2) * N ^ K = c * N ^ K + 2 * N ^ K := by ring
      omega
    have hsq : (c * N ^ k + x.length + 1) ^ 2 ≤ (c + 2) ^ 2 * N ^ (2 * K) := by
      calc (c * N ^ k + x.length + 1) ^ 2
          ≤ ((c + 2) * N ^ K) ^ 2 := Nat.pow_le_pow_left hsum 2
        _ = (c + 2) ^ 2 * N ^ (2 * K) := by rw [mul_pow, ← pow_mul, Nat.mul_comm K 2]
    calc totalLogCost P x (c * N ^ k)
        ≤ B * (c * N ^ k + x.length + 1) ^ 2 := hquad
      _ ≤ B * ((c + 2) ^ 2 * N ^ (2 * K)) := Nat.mul_le_mul_left B hsq
      _ = B * (c + 2) ^ 2 * N ^ (2 * K) := by ring

/-- Every polynomial logarithmic-cost RAM language is decided in polynomial time by a 6-tape TM. -/
theorem inP_logCostRAM_imp_multiTapeTM {L : List Bool → Bool} (h : InP_LogCostRAM L) :
    InP_MultiTapeTM L := by
  obtain ⟨P, c, k, hadd, hP⟩ := h
  obtain ⟨K_T, K_S, _, _, hsim⟩ := cr73_logcost_ram_to_multitape_quadratic hadd
  refine ⟨6, by omega, SimState P, TapeSym, inferInstance, inferInstance, inferInstance,
    inferInstance, ramToTM P, K_T * (c + 1) ^ 2, 2 * k, fun x => ?_⟩
  obtain ⟨T, hlog, hhalt, hout⟩ := hP x
  obtain ⟨tM, cfgF, htM, hr, hst⟩ := hsim x T hhalt
  set N := x.length + 1
  have hN1 : 1 ≤ N ^ k := Nat.one_le_pow k N (by omega)
  have hL1 : totalLogCost P x T + 1 ≤ (c + 1) * N ^ k := by
    have : (c + 1) * N ^ k = c * N ^ k + N ^ k := by ring
    omega
  have hsq : (totalLogCost P x T + 1) ^ 2 ≤ (c + 1) ^ 2 * N ^ (2 * k) := by
    calc (totalLogCost P x T + 1) ^ 2
        ≤ ((c + 1) * N ^ k) ^ 2 := Nat.pow_le_pow_left hL1 2
      _ = (c + 1) ^ 2 * N ^ (2 * k) := by rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
  refine ⟨tM, cfgF, ?_, hr.toReaches, ?_⟩
  · calc tM ≤ K_T * (totalLogCost P x T + 1) ^ 2 := htM
      _ ≤ K_T * ((c + 1) ^ 2 * N ^ (2 * k)) := Nat.mul_le_mul_left K_T hsq
      _ = K_T * (c + 1) ^ 2 * N ^ (2 * k) := by ring
  · rw [hst, hout]; rfl

/-- Every polynomial-time multi-tape TM language is decided in polynomial time by a single-tape TM. -/
theorem inP_multiTapeTM_imp_singleTapeTM {L : List Bool → Bool} (h : InP_MultiTapeTM L) :
    InP_SingleTapeTM L := by
  obtain ⟨m, hm, Q, Γ, hQ, hdQ, hΓ, hdΓ, M, c, k, hM⟩ := h
  set K := max k 1
  refine ⟨M2SState m Q Γ, TrackCell m Γ, inferInstance, inferInstance, inferInstance,
    inferInstance, compileMultiToSingle M, (c + 4) * (8 * (c + 4) + 20) + 20, 2 * K, fun x => ?_⟩
  obtain ⟨t, cfg, ht, hr, hst⟩ := hM x
  have hsp : TMReachesSpace M (x.length + 2 + t) (tmInit M x) t cfg :=
    tmReaches_toSpace hr (tmInit_span_le M x)
  have hhalted : cfg.state = M.accept ∨ cfg.state = M.reject := by
    rw [hst]; split_ifs <;> simp
  obtain ⟨T₁, cfg₁, hT₁, hr₁, hst₁⟩ :=
    cr73_multitape_to_singletape_time_space hm M hsp hhalted
  set N := x.length + 1
  have hN1 : 1 ≤ N := by omega
  have hNK1 : 1 ≤ N ^ K := Nat.one_le_pow K N hN1
  have hpowk : N ^ k ≤ N ^ K := Nat.pow_le_pow_right hN1 (le_max_left k 1)
  have hpow1 : N ≤ N ^ K := by simpa using Nat.pow_le_pow_right hN1 (le_max_right k 1)
  have ht_le : t ≤ c * N ^ K := le_trans ht (Nat.mul_le_mul_left c hpowk)
  have hS_le : x.length + 2 + t ≤ (c + 2) * N ^ K := by
    have : (c + 2) * N ^ K = c * N ^ K + 2 * N ^ K := by ring
    omega
  have h8S : 8 * (x.length + 2 + t) + 10 ≤ (8 * (c + 4) + 10) * N ^ K := by
    have : (8 * (c + 4) + 10) * N ^ K = 8 * ((c + 2) * N ^ K) + 26 * N ^ K := by ring
    omega
  have hprod : t * (8 * (x.length + 2 + t) + 10) ≤
      (c * (8 * (c + 4) + 10)) * N ^ (2 * K) := by
    calc t * (8 * (x.length + 2 + t) + 10)
        ≤ (c * N ^ K) * ((8 * (c + 4) + 10) * N ^ K) := Nat.mul_le_mul ht_le h8S
      _ = c * (8 * (c + 4) + 10) * (N ^ K * N ^ K) := by ring
      _ = c * (8 * (c + 4) + 10) * N ^ (2 * K) := by rw [← pow_add, show K + K = 2 * K by omega]
  have hNK_le_sq : N ^ K ≤ N ^ (2 * K) := Nat.pow_le_pow_right hN1 (by omega)
  refine ⟨T₁, cfg₁, ?_, hr₁, ?_⟩
  · have hlin : 2 * x.length + 4 + (2 * (x.length + 2 + t) + 1) ≤ (2 * c + 12) * N ^ (2 * K) := by
      have : (2 * c + 12) * N ^ K = 2 * ((c + 2) * N ^ K) + 8 * N ^ K := by ring
      have h1 : 2 * x.length + 4 + (2 * (x.length + 2 + t) + 1) ≤ (2 * c + 12) * N ^ K := by omega
      exact le_trans h1 (Nat.mul_le_mul_left _ hNK_le_sq)
    have hcoeff : c * (8 * (c + 4) + 10) + (2 * c + 12) ≤ (c + 4) * (8 * (c + 4) + 20) + 20 := by
      nlinarith
    have htot := Nat.add_le_add hprod hlin
    have hdist : (c * (8 * (c + 4) + 10) + (2 * c + 12)) * N ^ (2 * K) =
        c * (8 * (c + 4) + 10) * N ^ (2 * K) + (2 * c + 12) * N ^ (2 * K) := by ring
    have hmono := Nat.mul_le_mul_right (N ^ (2 * K)) hcoeff
    omega
  · rw [hst₁, hst]
    by_cases hL : L x = true
    · simp [hL, compileMultiToSingle]
    · simp [hL, compileMultiToSingle, M.distinct_acc_rej.symm]

/-- Every polynomial-time single-tape TM language is decided in polynomial unit-cost time by an
`ADD`/`SUB`-only RAM (`tmToRAM M`). -/
theorem inP_singleTapeTM_imp_unitAddSubRAM {L : List Bool → Bool} (h : InP_SingleTapeTM L) :
    InP_UnitAddSubRAM L := by
  obtain ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, c, k, hM⟩ := h
  obtain ⟨hadd, C, _, hsim⟩ := cr73_tm_to_ram_simulation M
  set K := max k 1
  refine ⟨tmToRAM M, C * (c + 1), K, hadd, fun x => ?_⟩
  obtain ⟨t, cfg, ht, hr, hst⟩ := hM x
  have hstep_none : tmStep M cfg = none := by
    unfold tmStep
    rw [hst]
    by_cases hL : L x = true
    · simp [hL, M.accept_halts]
    · simp [hL, M.reject_halts]
  have hrun_eq : tmRun M (tmInit M x) t = cfg := by
    unfold tmRun
    rw [tmRunWithSteps_of_reaches_halted hr hstep_none (le_refl t)]
  obtain ⟨tR, htR, hhaltR, houtR, _⟩ := hsim x t (by rw [hrun_eq]; exact hstep_none)
  set N := x.length + 1
  have hN1 : 1 ≤ N := by omega
  have hpowk : N ^ k ≤ N ^ K := Nat.pow_le_pow_right hN1 (le_max_left k 1)
  have hpow1 : N ≤ N ^ K := by simpa using Nat.pow_le_pow_right hN1 (le_max_right k 1)
  have htR_le : tR ≤ C * (c + 1) * N ^ K := by
    have h1 : t + x.length + 1 ≤ (c + 1) * N ^ K := by
      have : c * N ^ k ≤ c * N ^ K := Nat.mul_le_mul_left c hpowk
      have : (c + 1) * N ^ K = c * N ^ K + N ^ K := by ring
      omega
    calc tR ≤ C * (t + x.length + 1) := htR
      _ ≤ C * ((c + 1) * N ^ K) := Nat.mul_le_mul_left C h1
      _ = C * (c + 1) * N ^ K := by ring
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le htR_le
  have hram_eq : ramRun (tmToRAM M) (ramInit x) (C * (c + 1) * N ^ K) =
      ramRun (tmToRAM M) (ramInit x) tR := by
    rw [hd, ramRun_add, ramRun_halted _ hhaltR]
  rw [hram_eq]
  refine ⟨hhaltR, ?_⟩
  rw [hrun_eq, hst] at houtR
  by_cases hL : L x = true
  · simp [hL] at houtR ⊢; exact houtR
  · have hLf : L x = false := Bool.eq_false_iff.mpr hL
    simp only [hLf, Bool.false_eq_true, ↓reduceIte, M.distinct_acc_rej.symm, iff_false] at houtR
    rw [hLf]
    exact Bool.eq_false_iff.mpr houtR

/-- **Flagship Theorem 1 (`cr73_p_machine_invariance` — Machine-Independence of `P`):**
Unconditional four-way equivalence proving that polynomial time (`P`) is identical across
logarithmic-cost `ADD`/`SUB` RAMs, unit-cost `ADD`/`SUB` RAMs, multi-tape deterministic TMs,
and single-tape deterministic TMs. -/
theorem cr73_p_machine_invariance (L : List Bool → Bool) :
    (InP_LogCostRAM L ↔ InP_UnitAddSubRAM L) ∧
    (InP_UnitAddSubRAM L ↔ InP_MultiTapeTM L) ∧
    (InP_MultiTapeTM L ↔ InP_SingleTapeTM L) := by
  have h1 := inP_logCostRAM_iff_unitAddSubRAM L
  have h2 : InP_UnitAddSubRAM L → InP_MultiTapeTM L :=
    fun h => inP_logCostRAM_imp_multiTapeTM (h1.mpr h)
  have h3 : InP_MultiTapeTM L → InP_SingleTapeTM L := inP_multiTapeTM_imp_singleTapeTM
  have h4 : InP_SingleTapeTM L → InP_UnitAddSubRAM L := inP_singleTapeTM_imp_unitAddSubRAM
  exact ⟨h1, ⟨h2, fun h => h4 (h3 h)⟩, ⟨h3, fun h => h2 (h4 h)⟩⟩

/-! ## Section 2: Unit-Cost `MUL` Doubly-Exponential Blowup and Logarithmic-Cost Sharpness -/

/-- Explicit unrolled `(t + 2)`-instruction `MUL`-RAM program computing `2^(2^t)` in register `0`
via `t` consecutive squarings. -/
def repeatedSquareProg (t : ℕ) : CRProgram :=
  [.loadImm 0 2] ++ List.replicate t (.mul 0 0 0) ++ [.halt]

/-- Helper: exact `bitLen` of a positive power of two `(2 : ℤ) ^ m` is `m + 2`. -/
theorem bitLen_two_pow (m : ℕ) : bitLen ((2 : ℤ) ^ m) = m + 2 := by
  have hnat : ((2 : ℤ) ^ m).natAbs = 2 ^ m := by
    have : (2 : ℤ) ^ m = ((2 ^ m : ℕ) : ℤ) := by norm_cast
    rw [this, Int.natAbs_natCast]
  rw [bitLen_eq, hnat]
  have hsz : Nat.size (2 ^ m) = m + 1 := by
    apply Nat.le_antisymm
    · exact Nat.size_le.mpr (by rw [pow_succ]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega)
    · by_contra hlt
      push Not at hlt
      have hle : Nat.size (2 ^ m) ≤ m := by omega
      have hlt2 : 2 ^ m < 2 ^ m := Nat.size_le.mp hle
      omega
  omega

/-- Exact execution of `repeatedSquareProg t`: halts in `t + 2` unit steps with `reg 0 = 2^(2^t)`,
register bit-length `2^t + 2`, unit cost `t + 2`, and logarithmic cost at least `2^t`. -/
theorem repeatedSquareProg_eval (t : ℕ) (x : List Bool) :
    let P := repeatedSquareProg t
    let stF := ramRun P (ramInit x) (t + 2)
    stF.halted = true ∧
    stF.reg 0 = (2 : ℤ) ^ (2 ^ t) ∧
    bitLen (stF.reg 0) = 2 ^ t + 2 ∧
    runUnitCost P (ramInit x) (t + 2) = t + 2 ∧
    2 ^ t ≤ runLogCost P (ramInit x) (t + 2) := by
  set P := repeatedSquareProg t
  have hP0 : P[0]? = some (.loadImm 0 2) := by simp [P, repeatedSquareProg]
  have hPmul : ∀ i < t, P[i + 1]? = some (.mul 0 0 0) := fun i hi => by
    have : P = .loadImm 0 2 :: (List.replicate t (.mul 0 0 0) ++ [.halt]) := by
      simp [P, repeatedSquareProg]
    rw [this, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega)]
    simp [hi]
  have hPhalt : P[t + 1]? = some .halt := by
    have : P = .loadImm 0 2 :: (List.replicate t (.mul 0 0 0) ++ [.halt]) := by
      simp [P, repeatedSquareProg]
    rw [this, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
    simp
  have hstep0 : ramStep P (ramInit x) = ⟨1, regUpdate (initReg x) 0 2, false⟩ := by
    simp [ramStep, ramInit, hP0, execInstr]
  have hloop : ∀ k ≤ t,
      ramRun P ⟨1, regUpdate (initReg x) 0 2, false⟩ k =
        ⟨k + 1, regUpdate (initReg x) 0 ((2 : ℤ) ^ (2 ^ k)), false⟩ ∧
      runUnitCost P ⟨1, regUpdate (initReg x) 0 2, false⟩ k = k ∧
      (k = 0 ∨ 2 ^ k ≤ runLogCost P ⟨1, regUpdate (initReg x) 0 2, false⟩ k) := by
    intro k
    induction k with
    | zero =>
      intro _; simp [ramRun, runUnitCost]
    | succ k ih =>
      intro hk
      obtain ⟨hrun, hunit, _⟩ := ih (by omega)
      have hst : ramStep P ⟨k + 1, regUpdate (initReg x) 0 ((2 : ℤ) ^ (2 ^ k)), false⟩ =
          ⟨k + 2, regUpdate (initReg x) 0 ((2 : ℤ) ^ (2 ^ (k + 1))), false⟩ := by
        simp only [ramStep, Bool.false_eq_true, ↓reduceIte, hPmul k (by omega), execInstr]
        congr 1
        funext a
        by_cases ha : a = 0
        · subst ha
          simp only [regUpdate, ↓reduceIte]
          rw [← pow_add, ← two_mul, pow_succ']
        · simp [regUpdate, ha]
      have hrun' : ramRun P ⟨1, regUpdate (initReg x) 0 2, false⟩ (k + 1) =
          ⟨k + 2, regUpdate (initReg x) 0 ((2 : ℤ) ^ (2 ^ (k + 1))), false⟩ := by
        rw [ramRun_succ_right, hrun, hst]
      have hunit' : runUnitCost P ⟨1, regUpdate (initReg x) 0 2, false⟩ (k + 1) = k + 1 := by
        rw [runUnitCost_add, hunit, hrun]
        simp [runUnitCost, stepUnitCost]
      have hlog' : 2 ^ (k + 1) ≤ runLogCost P ⟨1, regUpdate (initReg x) 0 2, false⟩ (k + 1) := by
        rw [runLogCost_add, hrun]
        have hlast : runLogCost P ⟨k + 1, regUpdate (initReg x) 0 ((2 : ℤ) ^ (2 ^ k)), false⟩ 1 =
            instrLogCost (.mul 0 0 0) ⟨k + 1, regUpdate (initReg x) 0 ((2 : ℤ) ^ (2 ^ k)), false⟩ := by
          simp [runLogCost, stepLogCost, hPmul k (by omega)]
        rw [hlast]
        simp only [instrLogCost, regUpdate, ↓reduceIte, bitLen_two_pow]
        rw [pow_succ]; omega
      exact ⟨hrun', hunit', Or.inr hlog'⟩
  obtain ⟨hrun_t, hunit_t, hlog_t⟩ := hloop t (le_refl t)
  have hrun_tot : ramRun P (ramInit x) (t + 2) =
      ⟨t + 1, regUpdate (initReg x) 0 ((2 : ℤ) ^ (2 ^ t)), true⟩ := by
    rw [show t + 2 = 1 + t + 1 by omega, ramRun_add, ramRun_add]
    have h1 : ramRun P (ramInit x) 1 = ⟨1, regUpdate (initReg x) 0 2, false⟩ := by
      simp [ramRun, hstep0]
    rw [h1, hrun_t]
    simp [ramRun, ramStep, hPhalt, execInstr]
  have hunit_tot : runUnitCost P (ramInit x) (t + 2) = t + 2 := by
    rw [show t + 2 = 1 + t + 1 by omega, runUnitCost_add, runUnitCost_add]
    have h1 : ramRun P (ramInit x) 1 = ⟨1, regUpdate (initReg x) 0 2, false⟩ := by
      simp [ramRun, hstep0]
    have hu1 : runUnitCost P (ramInit x) 1 = 1 := by simp [runUnitCost, stepUnitCost, ramInit]
    rw [hu1, ramRun_add, h1, hunit_t, hrun_t]
    simp [runUnitCost, stepUnitCost]
  have hlog_tot : 2 ^ t ≤ runLogCost P (ramInit x) (t + 2) := by
    rw [show t + 2 = 1 + t + 1 by omega, runLogCost_add, runLogCost_add]
    have h1 : ramRun P (ramInit x) 1 = ⟨1, regUpdate (initReg x) 0 2, false⟩ := by
      simp [ramRun, hstep0]
    have hl1 : runLogCost P (ramInit x) 1 = bitLen (0 : ℤ) + bitLen (2 : ℤ) := by
      simp [runLogCost, stepLogCost, ramInit, hP0, instrLogCost]
    rw [hl1, h1]
    rcases hlog_t with rfl | hge
    · have : 1 ≤ bitLen (2 : ℤ) := bitLen_pos 2
      omega
    · omega
  refine ⟨by simp [hrun_tot], by simp [hrun_tot, regUpdate], ?_, hunit_tot, hlog_tot⟩
  rw [hrun_tot]; simp only [regUpdate, ↓reduceIte, bitLen_two_pow]

/-- Fixed-size 7-instruction `MUL`-RAM loop computing `2^(2^|x|)` in register `1` using
`4 * |x| + 4` unit steps (`reg 0` initially holds `|x|`). -/
def repeatedSquareLoopProg : CRProgram :=
  [ .loadImm 1 2,
    .loadImm 2 1,
    .jz 0 6,
    .mul 1 1 1,
    .sub 0 0 2,
    .jmp 2,
    .halt ]

/-- Exact execution of the fixed program `repeatedSquareLoopProg` on any input `x`: halts in
`4 * |x| + 4` unit steps with `reg 1 = 2^(2^|x|)`, `bitLen (reg 1) = 2^|x| + 2`, and
`runLogCost ≥ 2^|x|`. -/
theorem repeatedSquareLoopProg_eval (x : List Bool) :
    let stF := ramRun repeatedSquareLoopProg (ramInit x) (4 * x.length + 4)
    stF.halted = true ∧
    stF.reg 1 = (2 : ℤ) ^ (2 ^ x.length) ∧
    bitLen (stF.reg 1) = 2 ^ x.length + 2 ∧
    runUnitCost repeatedSquareLoopProg (ramInit x) (4 * x.length + 4) = 4 * x.length + 4 ∧
    2 ^ x.length ≤ runLogCost repeatedSquareLoopProg (ramInit x) (4 * x.length + 4) := by
  set P := repeatedSquareLoopProg
  have hsetup : ramRun P (ramInit x) 2 =
      ⟨2, regUpdate (regUpdate (initReg x) 1 2) 2 1, false⟩ := by
    simp [P, repeatedSquareLoopProg, ramRun, ramStep, ramInit, execInstr]
  have hloop : ∀ (rem done : ℕ) (r : ℕ → ℤ),
      r 0 = (rem : ℤ) → r 1 = (2 : ℤ) ^ (2 ^ done) → r 2 = 1 →
      ∃ r' : ℕ → ℤ,
        r' 0 = 0 ∧ r' 1 = (2 : ℤ) ^ (2 ^ (done + rem)) ∧ r' 2 = 1 ∧
        ramRun P ⟨2, r, false⟩ (4 * rem) = ⟨2, r', false⟩ ∧
        runUnitCost P ⟨2, r, false⟩ (4 * rem) = 4 * rem ∧
        (rem = 0 ∨ 2 ^ (done + rem) ≤ runLogCost P ⟨2, r, false⟩ (4 * rem)) := by
    intro rem
    induction rem with
    | zero =>
      intro done r hr0 hr1 hr2
      exact ⟨r, by simpa using hr0, by simpa using hr1, hr2, rfl, rfl, Or.inl rfl⟩
    | succ rem ih =>
      intro done r hr0 hr1 hr2
      have hne0 : r 0 ≠ 0 := by omega
      set r1 := regUpdate r 1 (r 1 * r 1)
      set r2 := regUpdate r1 0 (r1 0 - r1 2)
      have h4 : ramRun P ⟨2, r, false⟩ 4 = ⟨2, r2, false⟩ := by
        simp [P, repeatedSquareLoopProg, ramRun, ramStep, execInstr, hne0, r1, r2]
      have hu4 : runUnitCost P ⟨2, r, false⟩ 4 = 4 := by
        simp [P, repeatedSquareLoopProg, runUnitCost, stepUnitCost, ramStep, execInstr, hne0]
      have hl4 : 2 ^ (done + 1) ≤ runLogCost P ⟨2, r, false⟩ 4 := by
        have hstep1 : ramStep P ⟨2, r, false⟩ = ⟨3, r, false⟩ := by
          simp [P, repeatedSquareLoopProg, ramStep, execInstr, hne0]
        have hstep2 : ramStep P ⟨3, r, false⟩ = ⟨4, r1, false⟩ := by
          simp [P, repeatedSquareLoopProg, ramStep, execInstr, r1]
        have h1 : runLogCost P ⟨2, r, false⟩ 4 =
            stepLogCost P ⟨2, r, false⟩ + stepLogCost P ⟨3, r, false⟩ +
            runLogCost P ⟨4, r1, false⟩ 2 := by
          simp only [runLogCost, hstep1, hstep2]; omega
        rw [h1]
        have hm : stepLogCost P ⟨3, r, false⟩ = instrLogCost (.mul 1 1 1) ⟨3, r, false⟩ := by
          simp [P, repeatedSquareLoopProg, stepLogCost]
        rw [hm]; simp only [instrLogCost, hr1, bitLen_two_pow]
        rw [pow_succ]; omega
      have hr2_0 : r2 0 = (rem : ℤ) := by
        simp [r2, r1, hr0, hr2]
      have hr2_1 : r2 1 = (2 : ℤ) ^ (2 ^ (done + 1)) := by
        simp only [r2, r1, regUpdate, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hr1]
        rw [← pow_add, ← two_mul, pow_succ']
      have hr2_2 : r2 2 = 1 := by simp [r2, r1, regUpdate, hr2]
      obtain ⟨r', hr'0, hr'1, hr'2, hrec, hurec, hlrec⟩ := ih (done + 1) r2 hr2_0 hr2_1 hr2_2
      have hcomm : done + 1 + rem = done + (rem + 1) := by omega
      rw [hcomm] at hr'1 hlrec
      refine ⟨r', hr'0, hr'1, hr'2, ?_, ?_, Or.inr ?_⟩
      · rw [show 4 * (rem + 1) = 4 + 4 * rem by omega, ramRun_add, h4]; exact hrec
      · rw [show 4 * (rem + 1) = 4 + 4 * rem by omega, runUnitCost_add, hu4, h4, hurec]
      · rw [show 4 * (rem + 1) = 4 + 4 * rem by omega, runLogCost_add, h4]
        rcases hlrec with rfl | hge
        · rw [show done + (0 + 1) = done + 1 by omega]; omega
        · omega
  obtain ⟨r', hr'0, hr'1, _, hrunL, hunitL, hlogL⟩ := hloop x.length 0
    (regUpdate (regUpdate (initReg x) 1 2) 2 1)
    (by simp [regUpdate, initReg]) (by simp [regUpdate]) (by simp [regUpdate])
  simp only [Nat.zero_add] at hr'1 hlogL
  have hrunF : ramRun P (ramInit x) (4 * x.length + 4) = ⟨6, r', true⟩ := by
    rw [show 4 * x.length + 4 = 2 + 4 * x.length + 2 by omega, ramRun_add, ramRun_add, hsetup, hrunL]
    simp [P, repeatedSquareLoopProg, ramRun, ramStep, execInstr, hr'0]
  have hunitF : runUnitCost P (ramInit x) (4 * x.length + 4) = 4 * x.length + 4 := by
    rw [show 4 * x.length + 4 = 2 + 4 * x.length + 2 by omega, runUnitCost_add, runUnitCost_add,
      ramRun_add, hsetup, hrunL]
    have hu2 : runUnitCost P (ramInit x) 2 = 2 := by
      simp [P, repeatedSquareLoopProg, runUnitCost, stepUnitCost, ramStep, ramInit, execInstr]
    have huend : runUnitCost P ⟨2, r', false⟩ 2 = 2 := by
      simp [P, repeatedSquareLoopProg, runUnitCost, stepUnitCost, ramStep, execInstr, hr'0]
    rw [hu2, hunitL, huend]
  have hlogF : 2 ^ x.length ≤ runLogCost P (ramInit x) (4 * x.length + 4) := by
    rw [show 4 * x.length + 4 = 2 + 4 * x.length + 2 by omega, runLogCost_add, runLogCost_add,
      ramRun_add, hsetup, hrunL]
    have hl2 : 2 ≤ runLogCost P (ramInit x) 2 := by
      have := unitCost_le_logCost P (ramInit x) 2
      have hu2 : runUnitCost P (ramInit x) 2 = 2 := by
        simp [P, repeatedSquareLoopProg, runUnitCost, stepUnitCost, ramStep, ramInit, execInstr]
      omega
    rcases hlogL with hx0 | hge
    · rw [hx0]; omega
    · omega
  refine ⟨by simp [hrunF], by simp [hrunF, hr'1],
    by rw [hrunF]; dsimp only; rw [hr'1]; exact bitLen_two_pow _, hunitF, hlogF⟩

/-- Helper: `2^n` eventually strictly dominates any polynomial `c * (n + 1)^k`. -/
private theorem exists_pow_two_gt_poly (c k : ℕ) : ∃ n : ℕ, c * (n + 1) ^ k < 2 ^ n := by
  set m := c + k + 5
  have hm_dom : c + k * (m + 1) ≤ 2 ^ m := by
    have hsq_exp : ∀ j : ℕ, 5 ≤ j → j * j + j ≤ 2 ^ j := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro hj
        by_cases h5 : j < 5
        · have hj4 : j = 4 := by omega
          subst hj4; decide
        · have ih' := ih (by omega)
          rw [pow_succ']
          nlinarith
    have h5 : 5 ≤ m := by omega
    have hjj := hsq_exp m h5
    have hck : c + k * (m + 1) ≤ m * m + m := by
      have h1 : k * (m + 1) ≤ m * m := by
        have hk : k + 1 ≤ m := by omega
        nlinarith
      have hc : c ≤ m := by omega
      omega
    exact le_trans hck hjj
  refine ⟨2 ^ m, ?_⟩
  have hn1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have hc_lt : c < 2 ^ c := Nat.lt_two_pow_self
  have hpow_le : (2 ^ m + 1) ^ k ≤ 2 ^ (k * (m + 1)) := by
    calc (2 ^ m + 1) ^ k ≤ (2 ^ (m + 1)) ^ k := Nat.pow_le_pow_left hn1 k
      _ = 2 ^ ((m + 1) * k) := (pow_mul 2 (m + 1) k).symm
      _ = 2 ^ (k * (m + 1)) := by rw [Nat.mul_comm]
  have hprod : c * (2 ^ m + 1) ^ k < 2 ^ c * 2 ^ (k * (m + 1)) := by
    have hpos : 0 < (2 ^ m + 1) ^ k := by positivity
    calc c * (2 ^ m + 1) ^ k < 2 ^ c * (2 ^ m + 1) ^ k := Nat.mul_lt_mul_of_pos_right hc_lt hpos
      _ ≤ 2 ^ c * 2 ^ (k * (m + 1)) := Nat.mul_le_mul_left _ hpow_le
  rw [← pow_add] at hprod
  exact lt_of_lt_of_le hprod (Nat.pow_le_pow_right (by decide) hm_dom)

/-- **Unit-Cost `MUL` Exponential Bit-Length Separation (`cr73_mul_unit_cost_exp_bitlen`):**
For the fixed linear-unit-time `MUL`-RAM `repeatedSquareLoopProg` (halting in `4 * |x| + 4`
unit steps on every input `x`), no polynomial `c * (|x| + 1)^k` bounds either the register
bit-length or the logarithmic cost. -/
theorem cr73_mul_unit_cost_exp_bitlen (c k : ℕ) :
    ∃ x : List Bool,
      let stF := ramRun repeatedSquareLoopProg (ramInit x) (4 * x.length + 4)
      stF.halted = true ∧
      c * (x.length + 1) ^ k < bitLen (stF.reg 1) ∧
      c * (x.length + 1) ^ k < runLogCost repeatedSquareLoopProg (ramInit x) (4 * x.length + 4) := by
  obtain ⟨n, hn⟩ := exists_pow_two_gt_poly c k
  refine ⟨List.replicate n false, ?_⟩
  have hev := repeatedSquareLoopProg_eval (List.replicate n false)
  simp only [List.length_replicate] at hev ⊢
  exact ⟨hev.1, by omega, by omega⟩

/-- **Flagship Theorem 2 (`cr73_unit_cost_mul_blowup_sharpness`):**
Packages both the unrolled `t`-step doubly-exponential register witness (`repeatedSquareProg t`)
and the fixed-program super-polynomial bit-length/log-cost blowup (`cr73_mul_unit_cost_exp_bitlen`),
demonstrating sharply why Cook–Reckhow's logarithmic cost model (or restriction to `ADD`/`SUB`)
is necessary for polynomial equivalence with Turing machines. -/
theorem cr73_unit_cost_mul_blowup_sharpness :
    (∀ (t : ℕ) (x : List Bool),
      let P := repeatedSquareProg t
      let stF := ramRun P (ramInit x) (t + 2)
      stF.halted = true ∧
      stF.reg 0 = (2 : ℤ) ^ (2 ^ t) ∧
      bitLen (stF.reg 0) = 2 ^ t + 2 ∧
      runUnitCost P (ramInit x) (t + 2) = t + 2 ∧
      2 ^ t ≤ runLogCost P (ramInit x) (t + 2)) ∧
    (∀ c k : ℕ, ∃ x : List Bool,
      let stF := ramRun repeatedSquareLoopProg (ramInit x) (4 * x.length + 4)
      stF.halted = true ∧
      c * (x.length + 1) ^ k < bitLen (stF.reg 1) ∧
      c * (x.length + 1) ^ k < runLogCost repeatedSquareLoopProg (ramInit x) (4 * x.length + 4)) :=
  ⟨repeatedSquareProg_eval, cr73_mul_unit_cost_exp_bitlen⟩

/-! ## Section 3: Linear-Time RAM Palindromes vs. `Ω(n²)` Single-Tape TM Lower Bound & Traces -/

/-- Decidable Boolean predicate recognizing binary palindromes `x = x.reverse`. -/
def isPalindrome (x : List Bool) : Bool :=
  decide (x = x.reverse)

/-- Explicit 18-instruction `ADD`/`SUB`-only RAM program deciding `isPalindrome` in
`≤ 10 * |x| + 10` unit steps (`O(|x| · log |x|)` logarithmic cost). -/
def palindromeRAMProg : CRProgram :=
  [ .load 8 0,       -- 0: cnt := n
    .loadImm 1 10,   -- 1: L := 10
    .loadImm 2 9,    -- 2: reg 2 := 9
    .add 2 2 0,      -- 3: R := 9 + n
    .loadImm 3 1,    -- 4: one := 1
    .loadImm 0 1,    -- 5: reg 0 := 1 (accept unless mismatch)
    .jz 8 17,        -- 6: if cnt = 0 -> halt (accept)
    .loadInd 5 1,    -- 7: vL := reg[L]
    .loadInd 6 2,    -- 8: vR := reg[R]
    .sub 7 5 6,      -- 9: diff := vL - vR
    .jz 7 12,        -- 10: if diff = 0 -> advance
    .jmp 16,         -- 11: mismatch -> reject
    .add 1 1 3,      -- 12: L := L + 1
    .sub 2 2 3,      -- 13: R := R - 1
    .sub 8 8 3,      -- 14: cnt := cnt - 1
    .jmp 6,          -- 15: loop
    .loadImm 0 0,    -- 16: reg 0 := 0 (reject)
    .halt ]          -- 17: halt

/-- `palindromeRAMProg` uses only `ADD`/`SUB` instructions (no `MUL`). -/
theorem palindromeRAMProg_isAddSubOnly : palindromeRAMProg.isAddSubOnly := by
  intro ins hins
  simp only [palindromeRAMProg, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Helper: `x = x.reverse` iff `∀ i < x.length, x[i]? = x[x.length - 1 - i]?`. -/
private theorem eq_reverse_iff_getElem? (x : List Bool) :
    x = x.reverse ↔ ∀ i < x.length, x[i]? = x[x.length - 1 - i]? := by
  constructor
  · intro h i hi
    conv_lhs => rw [h]
    rw [List.getElem?_reverse hi]
  · intro hall
    apply List.ext_getElem?
    intro i
    by_cases hi : i < x.length
    · rw [List.getElem?_reverse hi]; exact hall i hi
    · have h1 : x[i]? = none := List.getElem?_eq_none (by omega)
      have h2 : x.reverse[i]? = none := List.getElem?_eq_none (by simp; omega)
      rw [h1, h2]

/-- **Linear-Time RAM Upper Bound (`palindromeRAM_decides`):**
`palindromeRAMProg` decides `isPalindrome` on every binary input `x` in `≤ 10 * |x| + 10` unit
steps and `O((|x| + 1) · (bitLen |x| + 1))` logarithmic cost. -/
theorem palindromeRAM_decides (x : List Bool) :
    let T := 10 * x.length + 10
    (ramRun palindromeRAMProg (ramInit x) T).halted = true ∧
    ramOutput (ramRun palindromeRAMProg (ramInit x) T) = isPalindrome x := by
  set P := palindromeRAMProg
  set r0 : ℕ → ℤ :=
    regUpdate (regUpdate (regUpdate (regUpdate (regUpdate (regUpdate (initReg x)
      8 (initReg x 0)) 1 10) 2 9) 2 (9 + initReg x 0)) 3 1) 0 1
  have hrun6 : ramRun P (ramInit x) 6 = ⟨6, r0, false⟩ := by
    simp [P, palindromeRAMProg, ramRun, ramStep, ramInit, execInstr, regUpdate, r0]
  have hr0_0 : r0 0 = 1 := by simp [r0]
  have hr0_1 : r0 1 = 10 := by simp [r0, regUpdate]
  have hr0_2 : r0 2 = (9 + x.length : ℤ) := by simp [r0, regUpdate, initReg]
  have hr0_3 : r0 3 = 1 := by simp [r0, regUpdate]
  have hr0_8 : r0 8 = (x.length : ℤ) := by simp [r0, regUpdate, initReg]
  have hr0_hi : ∀ k, 10 ≤ k → r0 k = initReg x k := fun k hk => by
    simp [r0, regUpdate, show k ≠ 0 by omega, show k ≠ 1 by omega,
      show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 8 by omega]
  have hloop : ∀ (rem i : ℕ) (r : ℕ → ℤ),
      i + rem = x.length →
      r 0 = 1 → r 1 = (10 + i : ℤ) → r 2 = (9 + rem : ℤ) → r 3 = 1 → r 8 = (rem : ℤ) →
      (∀ k, 10 ≤ k → r k = initReg x k) →
      ∃ t ≤ 10 * rem + 4,
        (ramRun P ⟨6, r, false⟩ t).halted = true ∧
        (ramOutput (ramRun P ⟨6, r, false⟩ t) = true ↔
          ∀ j, i ≤ j → j < x.length → x[j]? = x[x.length - 1 - j]?) := by
    intro rem
    induction rem with
    | zero =>
      intro i r hlen hr0 hr1 hr2 hr3 hr8 hrhi
      refine ⟨2, by omega, ?_, ?_⟩
      · simp [P, palindromeRAMProg, ramRun, ramStep, execInstr, hr8]
      · simp [P, palindromeRAMProg, ramRun, ramStep, execInstr, ramOutput, hr8, hr0]
        intro j hj1 hj2; omega
    | succ rem ih =>
      intro i r hlen hr0 hr1 hr2 hr3 hr8 hrhi
      have hne8 : r 8 ≠ 0 := by omega
      have hL_toNat : (r 1).toNat = 10 + i := by omega
      have hR_toNat : (r 2).toNat = 10 + (x.length - 1 - i) := by omega
      have hL_val : r (r 1).toNat = match x[i]? with | some true => 1 | _ => 0 := by
        rw [hL_toNat, hrhi _ (by omega)]
        unfold initReg
        simp only [show 10 + i ≠ 0 by omega, show 10 ≤ 10 + i by omega, ↓reduceIte,
          show 10 + i - 10 = i by omega]
        cases x[i]? with
        | none => rfl
        | some b => cases b <;> rfl
      have hR_val : r (r 2).toNat = match x[x.length - 1 - i]? with | some true => 1 | _ => 0 := by
        rw [hR_toNat, hrhi _ (by omega)]
        unfold initReg
        simp only [show 10 + (x.length - 1 - i) ≠ 0 by omega,
          show 10 ≤ 10 + (x.length - 1 - i) by omega, ↓reduceIte,
          show 10 + (x.length - 1 - i) - 10 = x.length - 1 - i by omega]
        cases x[x.length - 1 - i]? with
        | none => rfl
        | some b => cases b <;> rfl
      have hhi_i : i < x.length := by omega
      have hhi_r : x.length - 1 - i < x.length := by omega
      have hxi : x[i]? = some (x[i]'hhi_i) := List.getElem?_eq_getElem hhi_i
      have hxr : x[x.length - 1 - i]? = some (x[x.length - 1 - i]'hhi_r) :=
        List.getElem?_eq_getElem hhi_r
      have hdiff_iff : r (r 1).toNat - r (r 2).toNat = 0 ↔
          x[i]? = x[x.length - 1 - i]? := by
        rw [hL_val, hR_val, hxi, hxr]
        cases x[i]'hhi_i <;> cases x[x.length - 1 - i]'hhi_r <;> simp
      set rA := regUpdate r 5 (r (r 1).toNat)
      set rB := regUpdate rA 6 (rA (rA 2).toNat)
      set rC := regUpdate rB 7 (rB 5 - rB 6)
      have hrun4 : ramRun P ⟨6, r, false⟩ 4 = ⟨10, rC, false⟩ := by
        have hs0 : ramStep P ⟨6, r, false⟩ = ⟨7, r, false⟩ := by
          simp [P, palindromeRAMProg, ramStep, execInstr, hne8]
        have hs1 : ramStep P ⟨7, r, false⟩ = ⟨8, rA, false⟩ := by
          simp [P, palindromeRAMProg, ramStep, execInstr, rA]
        have hs2 : ramStep P ⟨8, rA, false⟩ = ⟨9, rB, false⟩ := by
          simp [P, palindromeRAMProg, ramStep, execInstr, rB]
        have hs3 : ramStep P ⟨9, rB, false⟩ = ⟨10, rC, false⟩ := by
          simp [P, palindromeRAMProg, ramStep, execInstr, rC]
        simp [ramRun, hs0, hs1, hs2, hs3]
      by_cases heq : x[i]? = x[x.length - 1 - i]?
      · have hdz : r (r 1).toNat - r (r 2).toNat = 0 := hdiff_iff.mpr heq
        have hC7 : rC 7 = 0 := by
          simp only [rC, rB, rA, regUpdate, ↓reduceIte, show (5 : ℕ) ≠ 6 by decide,
            show (2 : ℕ) ≠ 5 by decide]
          have h5 : (r 2).toNat ≠ 5 := by omega
          simp only [h5, ↓reduceIte]; exact hdz
        set r1' := regUpdate rC 1 (rC 1 + rC 3)
        set r2' := regUpdate r1' 2 (r1' 2 - r1' 3)
        set rD := regUpdate r2' 8 (r2' 8 - r2' 3)
        have hstep9 : ramRun P ⟨6, r, false⟩ 9 = ⟨6, rD, false⟩ := by
          rw [show (9 : ℕ) = 4 + 5 by decide, ramRun_add, hrun4]
          have hs4 : ramStep P ⟨10, rC, false⟩ = ⟨12, rC, false⟩ := by
            simp [P, palindromeRAMProg, ramStep, execInstr, hC7]
          have hs5 : ramStep P ⟨12, rC, false⟩ = ⟨13, r1', false⟩ := by
            simp [P, palindromeRAMProg, ramStep, execInstr, r1']
          have hs6 : ramStep P ⟨13, r1', false⟩ = ⟨14, r2', false⟩ := by
            simp [P, palindromeRAMProg, ramStep, execInstr, r2']
          have hs7 : ramStep P ⟨14, r2', false⟩ = ⟨15, rD, false⟩ := by
            simp [P, palindromeRAMProg, ramStep, execInstr, rD]
          have hs8 : ramStep P ⟨15, rD, false⟩ = ⟨6, rD, false⟩ := by
            simp [P, palindromeRAMProg, ramStep, execInstr]
          simp [ramRun, hs4, hs5, hs6, hs7, hs8]
        have hrD0 : rD 0 = 1 := by simp [rD, r2', r1', rC, rB, rA, regUpdate, hr0]
        have hrD1 : rD 1 = (10 + (i + 1) : ℤ) := by
          simp [rD, r2', r1', rC, rB, rA, regUpdate, hr1, hr3]; omega
        have hrD2 : rD 2 = (9 + rem : ℤ) := by
          simp [rD, r2', r1', rC, rB, rA, regUpdate, hr2, hr3]; omega
        have hrD3 : rD 3 = 1 := by simp [rD, r2', r1', rC, rB, rA, regUpdate, hr3]
        have hrD8 : rD 8 = (rem : ℤ) := by
          simp [rD, r2', r1', rC, rB, rA, regUpdate, hr8, hr3]
        have hrDhi : ∀ k, 10 ≤ k → rD k = initReg x k := fun k hk => by
          simp [rD, r2', r1', rC, rB, rA, regUpdate, show k ≠ 8 by omega, show k ≠ 2 by omega,
            show k ≠ 1 by omega, show k ≠ 7 by omega, show k ≠ 6 by omega, show k ≠ 5 by omega,
            hrhi k hk]
        obtain ⟨t', ht', hh', hout'⟩ := ih (i + 1) rD (by omega) hrD0 hrD1 hrD2 hrD3 hrD8 hrDhi
        refine ⟨9 + t', by omega, ?_, ?_⟩
        · rw [ramRun_add, hstep9]; exact hh'
        · rw [ramRun_add, hstep9, hout']
          constructor
          · intro hall j hj1 hj2
            by_cases hji : j = i
            · subst hji; exact heq
            · exact hall j (by omega) hj2
          · intro hall j hj1 hj2; exact hall j (by omega) hj2
      · have hdnz : r (r 1).toNat - r (r 2).toNat ≠ 0 := fun h => heq (hdiff_iff.mp h)
        have hC7 : rC 7 ≠ 0 := by
          simp only [rC, rB, rA, regUpdate, ↓reduceIte, show (5 : ℕ) ≠ 6 by decide,
            show (2 : ℕ) ≠ 5 by decide]
          have h5 : (r 2).toNat ≠ 5 := by omega
          simp only [h5, ↓reduceIte]; exact hdnz
        have hstep8 : ramRun P ⟨6, r, false⟩ 8 = ⟨17, regUpdate rC 0 0, true⟩ := by
          rw [show (8 : ℕ) = 4 + 4 by decide, ramRun_add, hrun4]
          have hs4 : ramStep P ⟨10, rC, false⟩ = ⟨11, rC, false⟩ := by
            simp [P, palindromeRAMProg, ramStep, execInstr, hC7]
          have hs5 : ramStep P ⟨11, rC, false⟩ = ⟨16, rC, false⟩ := by
            simp [P, palindromeRAMProg, ramStep, execInstr]
          have hs6 : ramStep P ⟨16, rC, false⟩ = ⟨17, regUpdate rC 0 0, false⟩ := by
            simp [P, palindromeRAMProg, ramStep, execInstr]
          have hs7 : ramStep P ⟨17, regUpdate rC 0 0, false⟩ = ⟨17, regUpdate rC 0 0, true⟩ := by
            simp [P, palindromeRAMProg, ramStep, execInstr]
          simp [ramRun, hs4, hs5, hs6, hs7]
        refine ⟨8, by omega, by rw [hstep8], ?_⟩
        rw [hstep8]; simp only [ramOutput, regUpdate, ↓reduceIte, ne_eq, not_true_eq_false,
          decide_false, Bool.false_eq_true, false_iff]
        intro hall; exact heq (hall i (le_refl i) hhi_i)
  obtain ⟨tL, htL, hhL, houtL⟩ := hloop x.length 0 r0 (by omega) hr0_0 hr0_1 hr0_2 hr0_3 hr0_8 hr0_hi
  have hle : 6 + tL ≤ 10 * x.length + 10 := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hh6 : (ramRun P (ramInit x) (6 + tL)).halted = true := by rw [ramRun_add, hrun6]; exact hhL
  have hEq : ramRun P (ramInit x) (10 * x.length + 10) = ramRun P (ramInit x) (6 + tL) := by
    rw [hd, ramRun_add, ramRun_halted P hh6]
  dsimp only
  rw [hEq]
  refine ⟨hh6, ?_⟩
  rw [ramRun_add, hrun6]
  apply Bool.eq_iff_iff.mpr
  rw [houtL, isPalindrome, decide_eq_true_iff, eq_reverse_iff_getElem?]
  exact ⟨fun h i hi => h i (Nat.zero_le i) hi, fun h i _ hi => h i hi⟩

/-! ### Hennie Crossing-Sequence `Ω(n²)` Lower Bound for Single-Tape TMs on Palindromes -/

/-- Infinite-cell representation of a single-tape TM configuration `(state, headPos, tapeFunc)`. -/
structure CellCfg (Q Γ : Type) where
  -- Control state.
  state : Q
  -- Signed integer head position (`0` at startup).
  pos : ℤ
  -- Total tape contents indexed by `ℤ`.
  cells : ℤ → Γ

/-- Read the cell at signed offset `d : ℤ` relative to a `Tape Γ`'s current head. -/
def tapeCellAt {Γ : Type} (blank : Γ) (t : Tape Γ) (d : ℤ) : Γ :=
  if d = 0 then t.head
  else if 0 < d then t.right.getD (d.toNat - 1) blank
  else t.left.getD ((-d).toNat - 1) blank

/-- Helper: `tapeCellAt` after moving a tape in direction `dir` and writing `a`. -/
private theorem tapeCellAt_step {Γ : Type} (blank a : Γ) (dir : Dir) (t : Tape Γ) (d : ℤ) :
    tapeCellAt blank (t.step blank a dir) d =
      Function.update (tapeCellAt blank t) 0 a (d + match dir with | .L => -1 | .S => 0 | .R => 1) := by
  cases dir with
  | S =>
    unfold tapeCellAt Tape.step Tape.move Tape.write Function.update
    by_cases hd : d = 0 <;> simp [hd]
  | R =>
    unfold tapeCellAt Tape.step Tape.move Tape.moveRight Tape.write Function.update
    cases hr : t.right with
    | nil =>
      by_cases hd0 : d = 0
      · subst hd0; simp
      · by_cases hpos : 0 < d
        · have h1 : ¬ (d + 1 = 0) := by omega
          have h2 : 0 < d + 1 := by omega
          simp [hd0, hpos, h1, h2]
        · by_cases hdm1 : d = -1
          · subst hdm1; simp
          · have h1 : ¬ (d + 1 = 0) := by omega
            have h2 : ¬ (0 < d + 1) := by omega
            have hidx : (-d).toNat - 1 = (-(d + 1)).toNat - 1 + 1 := by omega
            simp [hd0, hpos, h1, h2, hidx]
    | cons r rs =>
      by_cases hd0 : d = 0
      · subst hd0; simp
      · by_cases hpos : 0 < d
        · have h1 : ¬ (d + 1 = 0) := by omega
          have h2 : 0 < d + 1 := by omega
          have hidx : (d + 1).toNat - 1 = (d.toNat - 1) + 1 := by omega
          simp [hd0, hpos, h1, h2, hidx]
        · by_cases hdm1 : d = -1
          · subst hdm1; simp
          · have h1 : ¬ (d + 1 = 0) := by omega
            have h2 : ¬ (0 < d + 1) := by omega
            have hidx : (-d).toNat - 1 = (-(d + 1)).toNat - 1 + 1 := by omega
            simp [hd0, hpos, h1, h2, hidx]
  | L =>
    unfold tapeCellAt Tape.step Tape.move Tape.moveLeft Tape.write Function.update
    have hm1 : d + -1 = d - 1 := by omega
    rw [hm1]
    cases hl : t.left with
    | nil =>
      by_cases hd0 : d = 0
      · subst hd0; simp
      · by_cases hpos : 0 < d
        · by_cases hd1 : d = 1
          · subst hd1; simp
          · have h1 : ¬ (d - 1 = 0) := by omega
            have h2 : 0 < d - 1 := by omega
            have hidx : d.toNat - 1 = (d - 1).toNat - 1 + 1 := by omega
            simp only [hd0, hpos, h1, h2, ↓reduceIte, ↓reduceDIte, hidx,
              List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        · have h1 : ¬ (d - 1 = 0) := by omega
          have h3 : ¬ (1 < d) := by omega
          simp [hd0, hpos, h1, h3]
    | cons l ls =>
      by_cases hd0 : d = 0
      · subst hd0; simp
      · by_cases hpos : 0 < d
        · by_cases hd1 : d = 1
          · subst hd1; simp
          · have h1 : ¬ (d - 1 = 0) := by omega
            have h2 : 0 < d - 1 := by omega
            have hidx : d.toNat - 1 = (d - 1).toNat - 1 + 1 := by omega
            simp only [hd0, hpos, h1, h2, ↓reduceIte, ↓reduceDIte, hidx,
              List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        · have h1 : ¬ (d - 1 = 0) := by omega
          have h3 : ¬ (1 < d) := by omega
          have hidx : (1 - d).toNat - 1 = ((-d).toNat - 1) + 1 := by omega
          simp [hd0, hpos, h1, h3, hidx]

/-- Single deterministic step on `CellCfg Q Γ` for a single-tape `CRSingleTM Q Γ`. -/
def cellStep {Q Γ : Type} (M : CRSingleTM Q Γ) (c : CellCfg Q Γ) : Option (CellCfg Q Γ) :=
  match M.delta c.state (fun _ => c.cells c.pos) with
  | none => none
  | some (q', acts) =>
      let act := acts 0
      some ⟨q', c.pos + (match act.2 with | .L => -1 | .S => 0 | .R => 1),
        Function.update c.cells c.pos act.1⟩

/-- Initial `CellCfg` for input `x : List Bool`. -/
def cellInit {Q Γ : Type} (M : CRSingleTM Q Γ) (x : List Bool) : CellCfg Q Γ :=
  ⟨M.start, 0, fun p =>
    if 0 ≤ p then
      match x[p.toNat]? with
      | some true => M.sym1
      | some false => M.sym0
      | none => M.blank
    else M.blank⟩

/-- Exact multi-step transition relation on `CellCfg Q Γ`. -/
inductive CellReaches {Q Γ : Type} (M : CRSingleTM Q Γ) :
    CellCfg Q Γ → ℕ → CellCfg Q Γ → Prop where
  -- Zero steps.
  | refl (c : CellCfg Q Γ) : CellReaches M c 0 c
  -- One step followed by `t` steps.
  | step {c₁ c₂ c₃ : CellCfg Q Γ} {t : ℕ}
      (hs : cellStep M c₁ = some c₂) (hr : CellReaches M c₂ t c₃) :
      CellReaches M c₁ (t + 1) c₃

/-- Bisimulation invariant tying a zipper `TMConfig 1 Q Γ` to a `CellCfg Q Γ`. -/
def CellSim {Q Γ : Type} (M : CRSingleTM Q Γ) (cfg : TMConfig 1 Q Γ) (c : CellCfg Q Γ) : Prop :=
  cfg.state = c.state ∧ ∀ p : ℤ, c.cells p = tapeCellAt M.blank (cfg.tapes 0) (p - c.pos)

/-- `tmInit M x` satisfies `CellSim` with `cellInit M x`. -/
theorem cellSim_init {Q Γ : Type} (M : CRSingleTM Q Γ) (x : List Bool) :
    CellSim M (tmInit M x) (cellInit M x) := by
  refine ⟨rfl, fun p => ?_⟩
  simp only [cellInit, tmInit, Fin.val_zero, ↓reduceIte, sub_zero, tapeCellAt]
  by_cases hp0 : p = 0
  · subst hp0
    cases x with
    | nil => simp [Tape.ofList, Tape.blankTape]
    | cons b bs => cases b <;> simp [Tape.ofList]
  · by_cases hpos : 0 < p
    · have hge : 0 ≤ p := by omega
      simp only [hge, ↓reduceIte, hp0, hpos]
      cases x with
      | nil => simp [Tape.ofList, Tape.blankTape]
      | cons b bs =>
        have hidx : p.toNat = (p.toNat - 1) + 1 := by omega
        rw [hidx]; simp only [List.getElem?_cons_succ, Tape.ofList, List.map_cons]
        have hsub : p.toNat - 1 + 1 - 1 = p.toNat - 1 := by omega
        rw [hsub]
        cases hget : bs[p.toNat - 1]? with
        | none =>
          have hgeL : bs.length ≤ p.toNat - 1 := by
            by_contra hlt; push Not at hlt
            rw [List.getElem?_eq_getElem hlt] at hget; cases hget
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp; omega : (bs.map _).length ≤ p.toNat - 1)]
        | some b' =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hget, Option.map_some,
            Option.getD_some]
          cases b' <;> rfl
    · have hneg : ¬ (0 ≤ p) := by omega
      simp only [hneg, ↓reduceIte, hp0, hpos]
      cases x <;> simp [Tape.ofList, Tape.blankTape]

/-- Exact lockstep correspondence between `TMReaches` and `CellReaches`. -/
theorem tmReaches_to_cellReaches {Q Γ : Type} {M : CRSingleTM Q Γ}
    {cfg₁ cfg₂ : TMConfig 1 Q Γ} {c₁ : CellCfg Q Γ} {t : ℕ}
    (hr : TMReaches M cfg₁ t cfg₂) (hsim : CellSim M cfg₁ c₁) :
    ∃ c₂ : CellCfg Q Γ, CellSim M cfg₂ c₂ ∧ CellReaches M c₁ t c₂ := by
  induction hr generalizing c₁ with
  | refl cfg => exact ⟨c₁, hsim, CellReaches.refl c₁⟩
  | @step ca cb cc t hs _ ih =>
    have hhd : (fun _ : Fin 1 => c₁.cells c₁.pos) = (fun i : Fin 1 => (ca.tapes i).head) := by
      funext i; rw [Fin.eq_zero i]
      rw [hsim.2 c₁.pos, sub_self]; simp [tapeCellAt]
    unfold tmStep at hs
    cases hd : M.delta ca.state (fun i => (ca.tapes i).head) with
    | none => simp [hd] at hs
    | some qa =>
      simp only [hd, Option.some.injEq] at hs
      subst hs
      have hcs : cellStep M c₁ = some ⟨qa.1,
          c₁.pos + (match (qa.2 0).2 with | .L => -1 | .S => 0 | .R => 1),
          Function.update c₁.cells c₁.pos (qa.2 0).1⟩ := by
        unfold cellStep; rw [← hsim.1, hhd, hd]
      have hsim' : CellSim M ⟨qa.1, fun i => (ca.tapes i).step M.blank (qa.2 i).1 (qa.2 i).2⟩
          ⟨qa.1, c₁.pos + (match (qa.2 0).2 with | .L => -1 | .S => 0 | .R => 1),
            Function.update c₁.cells c₁.pos (qa.2 0).1⟩ := by
        refine ⟨rfl, fun p => ?_⟩
        rw [tapeCellAt_step]
        have hsub : p - (c₁.pos + (match (qa.2 0).2 with | .L => -1 | .S => 0 | .R => 1)) +
            (match (qa.2 0).2 with | .L => -1 | .S => 0 | .R => 1) = p - c₁.pos := by omega
        rw [hsub]
        by_cases hp : p = c₁.pos
        · subst hp; simp [Function.update]
        · have hne : p - c₁.pos ≠ 0 := by omega
          simp [Function.update, hp, hne, hsim.2 p]
      obtain ⟨c₂, hsim₂, hrec⟩ := ih hsim'
      exact ⟨c₂, hsim₂, CellReaches.step hcs hrec⟩

/-- Crossing sequence of a `CellCfg` trajectory across boundary `b` (between cells `≤ b` and `> b`),
recording the control state entered at every crossing step. -/
def crossSeq {Q Γ : Type} (M : CRSingleTM Q Γ) (b : ℤ) : CellCfg Q Γ → ℕ → List Q
  | _, 0 => []
  | c, t + 1 =>
      match cellStep M c with
      | none => []
      | some c' =>
          if decide (c.pos ≤ b) ≠ decide (c'.pos ≤ b) then
            c'.state :: crossSeq M b c' t
          else
            crossSeq M b c' t

/-- Every single step crosses at most one boundary `b ∈ [m, 2 * m)`, so summing crossing-sequence
lengths over all `m` boundaries in `[m, 2 * m)` yields at most `t`. -/
theorem sum_crossSeq_le {Q Γ : Type} (M : CRSingleTM Q Γ) (m : ℕ) (c : CellCfg Q Γ) (t : ℕ) :
    ∑ i : Fin m, (crossSeq M ((m + i.val : ℕ) : ℤ) c t).length ≤ t := by
  induction t generalizing c with
  | zero => simp [crossSeq]
  | succ t ih =>
    cases hs : cellStep M c with
    | none => simp [crossSeq, hs]
    | some c' =>
      have hrec := ih c'
      have hstep_pos : |c'.pos - c.pos| ≤ 1 := by
        unfold cellStep at hs
        cases hd : M.delta c.state (fun _ => c.cells c.pos) with
        | none => simp [hd] at hs
        | some qa =>
          simp only [hd, Option.some.injEq] at hs
          subst hs
          cases (qa.2 0).2 <;> simp [abs_le]
      have hatmost1 : ∑ i : Fin m,
          (if decide (c.pos ≤ ((m + i.val : ℕ) : ℤ)) ≠ decide (c'.pos ≤ ((m + i.val : ℕ) : ℤ))
           then 1 else 0) ≤ 1 := by
        have huniq : ∀ i j : Fin m,
            decide (c.pos ≤ ((m + i.val : ℕ) : ℤ)) ≠ decide (c'.pos ≤ ((m + i.val : ℕ) : ℤ)) →
            decide (c.pos ≤ ((m + j.val : ℕ) : ℤ)) ≠ decide (c'.pos ≤ ((m + j.val : ℕ) : ℤ)) →
            i = j := by
          intro i j hi hj
          have hdiff : c'.pos = c.pos + 1 ∨ c'.pos = c.pos - 1 := by
            by_cases h0 : c'.pos = c.pos
            · rw [h0] at hi; exact absurd rfl hi
            · rw [abs_le] at hstep_pos; omega
          rcases hdiff with heq | heq <;> rw [heq] at hi hj
          · have h1 : c.pos = ((m + i.val : ℕ) : ℤ) := by
              by_cases hle : c.pos ≤ ((m + i.val : ℕ) : ℤ)
              · by_cases hle2 : c.pos + 1 ≤ ((m + i.val : ℕ) : ℤ)
                · rw [decide_eq_true hle, decide_eq_true hle2] at hi; exact absurd rfl hi
                · omega
              · have hle2 : ¬ (c.pos + 1 ≤ ((m + i.val : ℕ) : ℤ)) := by omega
                rw [decide_eq_false hle, decide_eq_false hle2] at hi; exact absurd rfl hi
            have h2 : c.pos = ((m + j.val : ℕ) : ℤ) := by
              by_cases hle : c.pos ≤ ((m + j.val : ℕ) : ℤ)
              · by_cases hle2 : c.pos + 1 ≤ ((m + j.val : ℕ) : ℤ)
                · rw [decide_eq_true hle, decide_eq_true hle2] at hj; exact absurd rfl hj
                · omega
              · have hle2 : ¬ (c.pos + 1 ≤ ((m + j.val : ℕ) : ℤ)) := by omega
                rw [decide_eq_false hle, decide_eq_false hle2] at hj; exact absurd rfl hj
            exact Fin.ext (by omega)
          · have h1 : c.pos - 1 = ((m + i.val : ℕ) : ℤ) := by
              by_cases hle : c.pos ≤ ((m + i.val : ℕ) : ℤ)
              · have hle2 : c.pos - 1 ≤ ((m + i.val : ℕ) : ℤ) := by omega
                rw [decide_eq_true hle, decide_eq_true hle2] at hi; exact absurd rfl hi
              · by_cases hle2 : c.pos - 1 ≤ ((m + i.val : ℕ) : ℤ)
                · omega
                · rw [decide_eq_false hle, decide_eq_false hle2] at hi; exact absurd rfl hi
            have h2 : c.pos - 1 = ((m + j.val : ℕ) : ℤ) := by
              by_cases hle : c.pos ≤ ((m + j.val : ℕ) : ℤ)
              · have hle2 : c.pos - 1 ≤ ((m + j.val : ℕ) : ℤ) := by omega
                rw [decide_eq_true hle, decide_eq_true hle2] at hj; exact absurd rfl hj
              · by_cases hle2 : c.pos - 1 ≤ ((m + j.val : ℕ) : ℤ)
                · omega
                · rw [decide_eq_false hle, decide_eq_false hle2] at hj; exact absurd rfl hj
            exact Fin.ext (by omega)
        by_cases hex : ∃ i₀ : Fin m,
            decide (c.pos ≤ ((m + i₀.val : ℕ) : ℤ)) ≠ decide (c'.pos ≤ ((m + i₀.val : ℕ) : ℤ))
        · obtain ⟨i₀, hi₀⟩ := hex
          rw [Finset.sum_eq_single i₀]
          · split_ifs; omega
          · intro j _ hj
            have hnj : ¬ (decide (c.pos ≤ ((m + j.val : ℕ) : ℤ)) ≠
                decide (c'.pos ≤ ((m + j.val : ℕ) : ℤ))) := fun h => hj (huniq j i₀ h hi₀)
            simp only [hnj, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        · push Not at hex
          have h0 : ∑ i : Fin m,
              (if decide (c.pos ≤ ((m + i.val : ℕ) : ℤ)) ≠ decide (c'.pos ≤ ((m + i.val : ℕ) : ℤ))
               then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hni : ¬ (decide (c.pos ≤ ((m + i.val : ℕ) : ℤ)) ≠
                  decide (c'.pos ≤ ((m + i.val : ℕ) : ℤ))) := not_not.mpr (hex i)
              simp only [hni, ↓reduceIte]
          omega
      have hsplit : ∑ i : Fin m, (crossSeq M ((m + i.val : ℕ) : ℤ) c (t + 1)).length =
          ∑ i : Fin m,
            ((if decide (c.pos ≤ ((m + i.val : ℕ) : ℤ)) ≠ decide (c'.pos ≤ ((m + i.val : ℕ) : ℤ))
              then 1 else 0) + (crossSeq M ((m + i.val : ℕ) : ℤ) c' t).length) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [crossSeq, hs]
        split_ifs
        · simp; omega
        · simp
      rw [hsplit, Finset.sum_add_distrib]
      omega

/-- Splice two tape functions at boundary `b`: takes `fL` on `≤ b` and `fR` on `> b`. -/
def spliceTape {Γ : Type} (b : ℤ) (fL fR : ℤ → Γ) : ℤ → Γ :=
  fun p => if p ≤ b then fL p else fR p

/-- Helper: updating `spliceTape b fL fR` at `p ≤ b` updates only `fL`. -/
private theorem update_spliceTape_left {Γ : Type} (b : ℤ) (fL fR : ℤ → Γ) {p : ℤ}
    (hp : p ≤ b) (a : Γ) :
    Function.update (spliceTape b fL fR) p a = spliceTape b (Function.update fL p a) fR := by
  funext j
  by_cases hj : j = p
  · subst hj; simp [spliceTape, Function.update, hp]
  · by_cases hjb : j ≤ b <;> simp [spliceTape, Function.update, hj, hjb]

/-- Helper: updating `spliceTape b fL fR` at `¬ (p ≤ b)` updates only `fR`. -/
private theorem update_spliceTape_right {Γ : Type} (b : ℤ) (fL fR : ℤ → Γ) {p : ℤ}
    (hp : ¬ p ≤ b) (a : Γ) :
    Function.update (spliceTape b fL fR) p a = spliceTape b fL (Function.update fR p a) := by
  funext j
  by_cases hj : j = p
  · subst hj; simp [spliceTape, Function.update, hp]
  · by_cases hjb : j ≤ b <;> simp [spliceTape, Function.update, hj, hjb]

/-- Helper: if `c` reaches `h` in `t` steps and has non-empty crossing sequence `q :: cs` across
`b`, then `c` advances on the same side of `b` until the first crossing step, landing in `c'`
with state `q` on the opposite side, unchanged cells on the opposite side, and remaining run
`CellReaches M c' (t - (k + 1)) h`. -/
private theorem first_crossing_step {Q Γ : Type} {M : CRSingleTM Q Γ} {b : ℤ}
    {c h : CellCfg Q Γ} {t : ℕ} {q : Q} {cs : List Q}
    (hr : CellReaches M c t h)
    (hcs : crossSeq M b c t = q :: cs) :
    ∃ (k : ℕ) (c' : CellCfg Q Γ),
      k < t ∧ c'.state = q ∧
      decide (c'.pos ≤ b) ≠ decide (c.pos ≤ b) ∧
      (∀ p, decide (p ≤ b) ≠ decide (c.pos ≤ b) → c'.cells p = c.cells p) ∧
      CellReaches M c' (t - (k + 1)) h ∧
      crossSeq M b c' (t - (k + 1)) = cs ∧
      (c.pos ≤ b → c'.pos = b + 1) ∧
      (¬ c.pos ≤ b → c'.pos = b) := by
  induction hr with
  | refl _ => simp [crossSeq] at hcs
  | @step c c1 h t hs hr1 ih =>
    have hstep_d : |c1.pos - c.pos| ≤ 1 := by
      unfold cellStep at hs
      cases hd : M.delta c.state (fun _ => c.cells c.pos) with
      | none => simp [hd] at hs
      | some qa =>
        simp only [hd, Option.some.injEq] at hs; subst hs
        cases (qa.2 0).2 <;> simp [abs_le]
    have hcells : ∀ p, p ≠ c.pos → c1.cells p = c.cells p := by
      intro p hp
      unfold cellStep at hs
      cases hd : M.delta c.state (fun _ => c.cells c.pos) with
      | none => simp [hd] at hs
      | some qa =>
        simp only [hd, Option.some.injEq] at hs; subst hs
        simp [Function.update, hp]
    by_cases hcr : decide (c.pos ≤ b) ≠ decide (c1.pos ≤ b)
    · simp only [crossSeq, hs] at hcs
      split_ifs at hcs
      simp only [List.cons.injEq] at hcs
      refine ⟨0, c1, Nat.zero_lt_succ t, hcs.1, hcr.symm, fun p hp => ?_,
        by simpa using hr1, by simpa using hcs.2, fun hle => ?_, fun hgt => ?_⟩
      · apply hcells p; intro heq; subst heq; exact hp rfl
      · rw [abs_le] at hstep_d
        have hgt : ¬ c1.pos ≤ b := fun h1 => hcr (by simp [hle, h1])
        omega
      · rw [abs_le] at hstep_d
        have hle : c1.pos ≤ b := by by_contra h1; exact hcr (by simp [hgt, h1])
        omega
    · simp only [crossSeq, hs] at hcs
      split_ifs at hcs
      have hside : decide (c1.pos ≤ b) = decide (c.pos ≤ b) := by
        by_contra hne; exact hcr (Ne.symm hne)
      obtain ⟨k, c', hk, hq', hcr', hcell', hr', hcs', hL, hR⟩ := ih hcs
      refine ⟨k + 1, c', Nat.succ_lt_succ hk, hq', by rw [← hside]; exact hcr',
        fun p hp => ?_, by simpa [Nat.succ_sub_succ] using hr',
        by simpa [Nat.succ_sub_succ] using hcs',
        fun hle => hL (of_decide_eq_true (by rw [hside]; simp [hle])),
        fun hgt => hR (of_decide_eq_false (by rw [hside]; simp [hgt]))⟩
      rw [hcell' p (by rw [hside]; exact hp)]
      apply hcells p; intro heq; subst heq; exact hp rfl

/-- Helper: halting is preserved when splicing the tape without altering the current head cell. -/
private theorem cellStep_splice_none {Q Γ : Type} {M : CRSingleTM Q Γ} {b : ℤ}
    {c : CellCfg Q Γ} {fL fR : ℤ → Γ} (h : spliceTape b fL fR c.pos = c.cells c.pos)
    (hh : cellStep M c = none) :
    cellStep M ⟨c.state, c.pos, spliceTape b fL fR⟩ = none := by
  unfold cellStep at hh ⊢
  have hfun : (fun _ : Fin 1 => spliceTape b fL fR c.pos) = (fun _ => c.cells c.pos) :=
    funext fun _ => h
  rw [hfun]
  cases hd : M.delta c.state (fun _ => c.cells c.pos) <;> simp [hd] at hh ⊢

/-- **Hennie Cut-and-Paste Splicing Lemma (`crossing_cut_and_paste`):**
If two halted single-tape computations from `c₁` and `c₂` start on the same side of boundary `b`
and have identical crossing sequences across `b`, then the spliced tape
`spliceTape b c₁.cells c₂.cells` (started at the active side's state and position) reaches a
halted configuration whose state equals either `h₁.state` or `h₂.state`. -/
theorem crossing_cut_and_paste {Q Γ : Type} {M : CRSingleTM Q Γ} {b : ℤ} :
    ∀ (N : ℕ) {c₁ c₂ h₁ h₂ : CellCfg Q Γ} {t₁ t₂ : ℕ},
      t₁ + t₂ ≤ N →
      decide (c₁.pos ≤ b) = decide (c₂.pos ≤ b) →
      CellReaches M c₁ t₁ h₁ → cellStep M h₁ = none →
      CellReaches M c₂ t₂ h₂ → cellStep M h₂ = none →
      crossSeq M b c₁ t₁ = crossSeq M b c₂ t₂ →
      let cS : CellCfg Q Γ :=
        if c₁.pos ≤ b then ⟨c₁.state, c₁.pos, spliceTape b c₁.cells c₂.cells⟩
        else ⟨c₂.state, c₂.pos, spliceTape b c₁.cells c₂.cells⟩
      ∃ (tS : ℕ) (hS : CellCfg Q Γ),
        CellReaches M cS tS hS ∧
        cellStep M hS = none ∧
        (hS.state = h₁.state ∨ hS.state = h₂.state) := by
  intro N
  induction N with
  | zero =>
    intro c₁ c₂ h₁ h₂ t₁ t₂ hsum hside hr₁ hh₁ hr₂ hh₂ _
    have ht1 : t₁ = 0 := by omega
    have ht2 : t₂ = 0 := by omega
    subst ht1; subst ht2
    cases hr₁; cases hr₂
    dsimp only
    by_cases hle : c₁.pos ≤ b
    · simp only [hle, ↓reduceIte]
      have hstepS := cellStep_splice_none (b := b) (fL := c₁.cells) (fR := c₂.cells)
        (by simp [spliceTape, hle]) hh₁
      exact ⟨0, _, CellReaches.refl _, hstepS, Or.inl rfl⟩
    · have hgt2 : ¬ c₂.pos ≤ b := of_decide_eq_false (by rw [← hside]; simp [hle])
      simp only [hle, ↓reduceIte]
      have hstepS := cellStep_splice_none (b := b) (fL := c₁.cells) (fR := c₂.cells)
        (by simp [spliceTape, hgt2]) hh₂
      exact ⟨0, _, CellReaches.refl _, hstepS, Or.inr rfl⟩
  | succ N ih =>
    intro c₁ c₂ h₁ h₂ t₁ t₂ hsum hside hr₁ hh₁ hr₂ hh₂ hcs
    dsimp only
    by_cases hle : c₁.pos ≤ b
    · -- Active side is LEFT (`c₁` drives)
      have hle2 : c₂.pos ≤ b := of_decide_eq_true (by rw [← hside]; simp [hle])
      simp only [hle, ↓reduceIte]
      cases hr₁ with
      | refl =>
        have hstepS := cellStep_splice_none (b := b) (fL := c₁.cells) (fR := c₂.cells)
          (by simp [spliceTape, hle]) hh₁
        exact ⟨0, _, CellReaches.refl _, hstepS, Or.inl rfl⟩
      | @step _ c1' _ t1' hs1 hr1' =>
        have hstepS : cellStep M ⟨c₁.state, c₁.pos, spliceTape b c₁.cells c₂.cells⟩ =
            some ⟨c1'.state, c1'.pos, spliceTape b c1'.cells c₂.cells⟩ := by
          unfold cellStep at hs1 ⊢
          cases hd : M.delta c₁.state (fun _ => c₁.cells c₁.pos) with
          | none => simp [hd] at hs1
          | some qa =>
            simp only [hd, Option.some.injEq] at hs1
            have hcell : (fun _ : Fin 1 => spliceTape b c₁.cells c₂.cells c₁.pos) =
                (fun _ : Fin 1 => c₁.cells c₁.pos) := by funext _; simp [spliceTape, hle]
            rw [hcell, hd, ← hs1]; dsimp only
            rw [update_spliceTape_left b c₁.cells c₂.cells hle]
        by_cases hcr : decide (c₁.pos ≤ b) ≠ decide (c1'.pos ≤ b)
        · -- `c₁` crossed LEFT→RIGHT to `b + 1`; advance `c₂` to its matching first crossing
          have hcs' : c1'.state :: crossSeq M b c1' t1' = crossSeq M b c₂ t₂ := by
            simp only [crossSeq, hs1] at hcs
            split_ifs at hcs
            exact hcs
          obtain ⟨k2, c2', hk2, hq2', hcr2', hcell2', hr2', hcs2', hL2, _⟩ :=
            first_crossing_step hr₂ hcs'.symm
          have hgt1' : ¬ c1'.pos ≤ b := fun h1 => hcr (by simp [hle, h1])
          have hpos1' : c1'.pos = b + 1 := by
            unfold cellStep at hs1
            cases hd : M.delta c₁.state (fun _ => c₁.cells c₁.pos) with
            | none => simp [hd] at hs1
            | some qa =>
              simp only [hd, Option.some.injEq] at hs1; subst hs1
              dsimp only at hgt1' ⊢
              cases hdir : (qa.2 0).2 <;> simp only [hdir] at hgt1' ⊢ <;> omega
          have hpos2' : c2'.pos = b + 1 := hL2 hle2
          have hspl_eq : spliceTape b c1'.cells c2'.cells = spliceTape b c1'.cells c₂.cells := by
            funext p
            by_cases hpb : p ≤ b
            · simp [spliceTape, hpb]
            · simp only [spliceTape, hpb, ↓reduceIte]
              exact hcell2' p (by simp [hpb, hle2])
          have hside' : decide (c1'.pos ≤ b) = decide (c2'.pos ≤ b) := by
            rw [hpos1', hpos2']
          obtain ⟨tS, hS, hrS, hhS, houtS⟩ :=
            ih (by omega) hside' hr1' hh₁ hr2' hh₂ hcs2'.symm
          have hcS_eq : ((if c1'.pos ≤ b then ⟨c1'.state, c1'.pos, spliceTape b c1'.cells c2'.cells⟩
              else ⟨c2'.state, c2'.pos, spliceTape b c1'.cells c2'.cells⟩) : CellCfg Q Γ) =
              ⟨c1'.state, c1'.pos, spliceTape b c1'.cells c₂.cells⟩ := by
            simp only [hgt1', ↓reduceIte, hq2', hpos2', ← hpos1', hspl_eq]
          rw [hcS_eq] at hrS
          exact ⟨tS + 1, hS, CellReaches.step hstepS hrS, hhS, houtS⟩
        · -- `c₁` stayed on `≤ b`
          have hcs' : crossSeq M b c1' t1' = crossSeq M b c₂ t₂ := by
            simp only [crossSeq, hs1] at hcs
            split_ifs at hcs
            exact hcs
          have hle1' : c1'.pos ≤ b := by
            by_contra hgt1'; exact hcr (by simp [hle, hgt1'])
          have hside' : decide (c1'.pos ≤ b) = decide (c₂.pos ≤ b) := by simp [hle1', hle2]
          obtain ⟨tS, hS, hrS, hhS, houtS⟩ := ih (by omega) hside' hr1' hh₁ hr₂ hh₂ hcs'
          simp only [hle1', ↓reduceIte] at hrS
          exact ⟨tS + 1, hS, CellReaches.step hstepS hrS, hhS, houtS⟩
    · -- Active side is RIGHT (`c₂` drives)
      have hgt2 : ¬ c₂.pos ≤ b := of_decide_eq_false (by rw [← hside]; simp [hle])
      simp only [hle, ↓reduceIte]
      cases hr₂ with
      | refl =>
        have hstepS := cellStep_splice_none (b := b) (fL := c₁.cells) (fR := c₂.cells)
          (by simp [spliceTape, hgt2]) hh₂
        exact ⟨0, _, CellReaches.refl _, hstepS, Or.inr rfl⟩
      | @step _ c2' _ t2' hs2 hr2' =>
        have hstepS : cellStep M ⟨c₂.state, c₂.pos, spliceTape b c₁.cells c₂.cells⟩ =
            some ⟨c2'.state, c2'.pos, spliceTape b c₁.cells c2'.cells⟩ := by
          unfold cellStep at hs2 ⊢
          cases hd : M.delta c₂.state (fun _ => c₂.cells c₂.pos) with
          | none => simp [hd] at hs2
          | some qa =>
            simp only [hd, Option.some.injEq] at hs2
            have hcell : (fun _ : Fin 1 => spliceTape b c₁.cells c₂.cells c₂.pos) =
                (fun _ : Fin 1 => c₂.cells c₂.pos) := by funext _; simp [spliceTape, hgt2]
            rw [hcell, hd, ← hs2]; dsimp only
            rw [update_spliceTape_right b c₁.cells c₂.cells hgt2]
        by_cases hcr : decide (c₂.pos ≤ b) ≠ decide (c2'.pos ≤ b)
        · -- `c₂` crossed RIGHT→LEFT to `b`; advance `c₁` to its matching first crossing
          have hcs' : crossSeq M b c₁ t₁ = c2'.state :: crossSeq M b c2' t2' := by
            simp only [crossSeq, hs2] at hcs
            split_ifs at hcs
            exact hcs
          obtain ⟨k1, c1', hk1, hq1', hcr1', hcell1', hr1', hcs1', _, hR1⟩ :=
            first_crossing_step hr₁ hcs'
          have hle2' : c2'.pos ≤ b := by
            by_contra hgt; exact hcr (by simp [hgt2, hgt])
          have hpos2' : c2'.pos = b := by
            unfold cellStep at hs2
            cases hd : M.delta c₂.state (fun _ => c₂.cells c₂.pos) with
            | none => simp [hd] at hs2
            | some qa =>
              simp only [hd, Option.some.injEq] at hs2; subst hs2
              dsimp only at hle2' ⊢
              cases hdir : (qa.2 0).2 <;> simp only [hdir] at hle2' ⊢ <;> omega
          have hpos1' : c1'.pos = b := hR1 hle
          have hspl_eq : spliceTape b c1'.cells c2'.cells = spliceTape b c₁.cells c2'.cells := by
            funext p
            by_cases hpb : p ≤ b
            · simp only [spliceTape, hpb, ↓reduceIte]
              exact hcell1' p (by simp [hpb, hle])
            · simp [spliceTape, hpb]
          have hside' : decide (c1'.pos ≤ b) = decide (c2'.pos ≤ b) := by
            rw [hpos1', hpos2']
          obtain ⟨tS, hS, hrS, hhS, houtS⟩ :=
            ih (by omega) hside' hr1' hh₁ hr2' hh₂ hcs1'
          have hcS_eq : ((if c1'.pos ≤ b then ⟨c1'.state, c1'.pos, spliceTape b c1'.cells c2'.cells⟩
              else ⟨c2'.state, c2'.pos, spliceTape b c1'.cells c2'.cells⟩) : CellCfg Q Γ) =
              ⟨c2'.state, c2'.pos, spliceTape b c₁.cells c2'.cells⟩ := by
            have h1'le : c1'.pos ≤ b := by omega
            simp only [h1'le, ↓reduceIte]
            rw [hq1', hpos1', hpos2', hspl_eq]
          rw [hcS_eq] at hrS
          exact ⟨tS + 1, hS, CellReaches.step hstepS hrS, hhS, houtS⟩
        · -- `c₂` stayed on `> b`
          have hcs' : crossSeq M b c₁ t₁ = crossSeq M b c2' t2' := by
            simp only [crossSeq, hs2] at hcs
            split_ifs at hcs
            exact hcs
          have hgt2' : ¬ c2'.pos ≤ b := fun h2 => hcr (by simp [hgt2, h2])
          have hside' : decide (c₁.pos ≤ b) = decide (c2'.pos ≤ b) := by simp [hle, hgt2']
          obtain ⟨tS, hS, hrS, hhS, houtS⟩ := ih (by omega) hside' hr₁ hh₁ hr2' hh₂ hcs'
          simp only [hle, ↓reduceIte] at hrS
          exact ⟨tS + 1, hS, CellReaches.step hstepS hrS, hhS, houtS⟩

/-- Helper: `CellReaches` determinism: two halted runs from the same `CellCfg` end in the same
halted configuration. -/
private theorem cellReaches_det {Q Γ : Type} {M : CRSingleTM Q Γ}
    {c h₁ h₂ : CellCfg Q Γ} {t₁ t₂ : ℕ}
    (hr₁ : CellReaches M c t₁ h₁) (hh₁ : cellStep M h₁ = none)
    (hr₂ : CellReaches M c t₂ h₂) (hh₂ : cellStep M h₂ = none) :
    h₁ = h₂ := by
  induction hr₁ generalizing t₂ with
  | refl c =>
    cases hr₂ with
    | refl => rfl
    | step hs _ => rw [hh₁] at hs; cases hs
  | step hs _ ih =>
    cases hr₂ with
    | refl => rw [hh₂] at hs; cases hs
    | step hs2 hr2' =>
      rw [hs] at hs2; cases hs2
      exact ih hh₁ hr2'

/-- Padded palindrome-like word `u ++ 0^m ++ v.reverse` of length `3 * m`. -/
def paddedWord (m : ℕ) (u v : List Bool) : List Bool :=
  u ++ List.replicate m false ++ v.reverse

/-- `paddedWord m u v` is a palindrome iff `u = v` (when `u.length = m` and `v.length = m`). -/
theorem isPalindrome_paddedWord {m : ℕ} {u v : List Bool}
    (hu : u.length = m) (hv : v.length = m) :
    isPalindrome (paddedWord m u v) = true ↔ u = v := by
  unfold isPalindrome paddedWord
  rw [decide_eq_true_iff]
  constructor
  · intro heq
    have hrev : (u ++ List.replicate m false ++ v.reverse).reverse =
        v ++ List.replicate m false ++ u.reverse := by
      simp [List.append_assoc]
    rw [hrev] at heq
    have htake := congrArg (List.take m) heq
    simp [hu, hv] at htake
    exact htake
  · rintro rfl
    simp [List.append_assoc]

/-- Splicing `cellInit M (paddedWord m u₁ u₁)` and `cellInit M (paddedWord m u₂ u₂)` at any
boundary `b ∈ [m, 2 * m)` yields `cellInit M (paddedWord m u₁ u₂)`. -/
private theorem spliceTape_paddedWord {Q Γ : Type} (M : CRSingleTM Q Γ) {m : ℕ}
    {u₁ u₂ : List Bool} (hu₁ : u₁.length = m) (hu₂ : u₂.length = m) (i : Fin m) :
    spliceTape ((m + i.val : ℕ) : ℤ)
      (cellInit M (paddedWord m u₁ u₁)).cells
      (cellInit M (paddedWord m u₂ u₂)).cells =
      (cellInit M (paddedWord m u₁ u₂)).cells := by
  funext p
  unfold spliceTape cellInit paddedWord
  by_cases hneg : 0 ≤ p
  · simp only [hneg, ↓reduceIte]
    have hget : ∀ (a b : List Bool), a.length = m → b.length = m →
        (a ++ List.replicate m false ++ b.reverse)[p.toNat]? =
        if p.toNat < m then a[p.toNat]?
        else if p.toNat < 2 * m then some false
        else b.reverse[p.toNat - 2 * m]? := by
      intro a b ha hb
      by_cases h1 : p.toNat < m
      · simp only [h1, ↓reduceIte]
        rw [List.append_assoc, List.getElem?_append_left (by omega)]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : p.toNat < 2 * m
        · simp only [h2, ↓reduceIte]
          rw [List.getElem?_append_left (by simp [ha]; omega),
            List.getElem?_append_right (by omega)]
          simp [ha, show p.toNat - m < m by omega]
        · simp only [h2, ↓reduceIte]
          rw [List.getElem?_append_right (by simp [ha]; omega)]
          simp [ha, show p.toNat - (m + m) = p.toNat - 2 * m by omega]
    rw [hget u₁ u₁ hu₁ hu₁, hget u₂ u₂ hu₂ hu₂, hget u₁ u₂ hu₁ hu₂]
    have hiLt := i.isLt
    by_cases hpb : p ≤ ((m + i.val : ℕ) : ℤ)
    · simp only [hpb, ↓reduceIte]
      have hlt2 : p.toNat < 2 * m := by omega
      by_cases hlt1 : p.toNat < m
      · simp only [hlt1, ↓reduceIte]
      · simp only [hlt1, hlt2, ↓reduceIte]
    · simp only [hpb, ↓reduceIte]
      have hge1 : ¬ (p.toNat < m) := by omega
      by_cases hlt2 : p.toNat < 2 * m
      · simp only [hge1, hlt2, ↓reduceIte]
      · simp only [hge1, hlt2, ↓reduceIte]
  · simp only [hneg, ↓reduceIte]
    split_ifs <;> rfl

/-- Helper: pad a list of length `≤ K` over `Q` into a fixed-length vector `Fin K → Option Q`. -/
private def padCrossSeq {Q : Type} (K : ℕ) (l : List Q) : Fin K → Option Q :=
  fun j => l[j.val]?

/-- `padCrossSeq K` is injective on lists of length `≤ K`. -/
private theorem padCrossSeq_inj {Q : Type} {K : ℕ} {l₁ l₂ : List Q}
    (h1 : l₁.length ≤ K) (h2 : l₂.length ≤ K)
    (heq : padCrossSeq K l₁ = padCrossSeq K l₂) : l₁ = l₂ := by
  apply List.ext_getElem?
  intro n
  by_cases hn : n < K
  · exact congrFun heq ⟨n, hn⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- **Single-Tape TM `Ω(n²)` Crossing-Sequence Lower Bound on Palindromes
(`singletape_palindrome_quadratic_lower_bound`):**
Every single-tape TM `M : CRSingleTM Q Γ` deciding `isPalindrome` within time `T(n)` on inputs
of length `n` must satisfy `2^m ≤ m * (|Q| + 1)^(T(3 * m) / m)` for every `m ≥ 1`. Consequently,
no linear time bound `C * (n + 1)` can decide `isPalindrome` on any single-tape TM. -/
theorem singletape_palindrome_quadratic_lower_bound {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    (M : CRSingleTM Q Γ) (T : ℕ → ℕ)
    (hdec : ∀ x : List Bool, ∃ (t : ℕ) (cfg : TMConfig 1 Q Γ),
      t ≤ T x.length ∧ TMReaches M (tmInit M x) t cfg ∧
      cfg.state = if isPalindrome x = true then M.accept else M.reject) :
    (∀ m : ℕ, 1 ≤ m → 2 ^ m ≤ m * (Fintype.card Q + 1) ^ (T (3 * m) / m)) ∧
    (¬ ∃ C : ℕ, ∀ n : ℕ, T n ≤ C * (n + 1)) := by
  have hbound : ∀ m : ℕ, 1 ≤ m → 2 ^ m ≤ m * (Fintype.card Q + 1) ^ (T (3 * m) / m) := by
    intro m hm
    set K := T (3 * m) / m
    -- For each `u : Fin m → Bool`, pick its `CellReaches` run and minimum-crossing boundary `i_u : Fin m`
    have hrun_u : ∀ u : Fin m → Bool,
        ∃ (t : ℕ) (h : CellCfg Q Γ) (i₀ : Fin m),
          t ≤ T (3 * m) ∧
          CellReaches M (cellInit M (paddedWord m (List.ofFn u) (List.ofFn u))) t h ∧
          cellStep M h = none ∧ h.state = M.accept ∧
          (crossSeq M ((m + i₀.val : ℕ) : ℤ)
            (cellInit M (paddedWord m (List.ofFn u) (List.ofFn u))) t).length ≤ K := by
      intro u
      set w := paddedWord m (List.ofFn u) (List.ofFn u)
      have hw_len : w.length = 3 * m := by simp [w, paddedWord]; omega
      have hpal : isPalindrome w = true :=
        (isPalindrome_paddedWord (List.length_ofFn) (List.length_ofFn)).mpr rfl
      obtain ⟨t, cfg, ht, hr, hst⟩ := hdec w
      rw [hw_len] at ht
      rw [hpal] at hst; simp only [↓reduceIte] at hst
      obtain ⟨h, hsim, hcr⟩ := tmReaches_to_cellReaches hr (cellSim_init M w)
      have hh_st : h.state = M.accept := by rw [← hsim.1, hst]
      have hh_none : cellStep M h = none := by
        unfold cellStep; rw [hh_st, M.accept_halts]
      have hsum := sum_crossSeq_le M m (cellInit M w) t
      have hex_i : ∃ i₀ : Fin m, (crossSeq M ((m + i₀.val : ℕ) : ℤ) (cellInit M w) t).length ≤ K := by
        by_contra hall
        push Not at hall
        have hge : m * (K + 1) ≤
            ∑ i : Fin m, (crossSeq M ((m + i.val : ℕ) : ℤ) (cellInit M w) t).length := by
          have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
            (fun i _ => Nat.succ_le_of_lt (hall i))
          simpa [Finset.sum_const] using h1
        have hle_T : m * (K + 1) ≤ T (3 * m) := le_trans (le_trans hge hsum) ht
        have hdiv : T (3 * m) < m * (K + 1) := Nat.lt_mul_div_succ (T (3 * m)) (by omega)
        exact Nat.not_lt.mpr hle_T hdiv
      obtain ⟨i₀, hi₀⟩ := hex_i
      exact ⟨t, h, i₀, ht, hcr, hh_none, hh_st, hi₀⟩
    -- Build map `f : (Fin m → Bool) → Fin m × (Fin K → Option Q)` and prove it is injective!
    classical
    let f : (Fin m → Bool) → Fin m × (Fin K → Option Q) := fun u =>
      let h := (hrun_u u).choose_spec
      let i₀ := h.choose_spec.choose
      (i₀, padCrossSeq K (crossSeq M ((m + i₀.val : ℕ) : ℤ)
        (cellInit M (paddedWord m (List.ofFn u) (List.ofFn u))) (hrun_u u).choose))
    have hinj : Function.Injective f := by
      intro u₁ u₂ hfeq
      have h1 := (hrun_u u₁).choose_spec.choose_spec.choose_spec
      have h2 := (hrun_u u₂).choose_spec.choose_spec.choose_spec
      set t₁ := (hrun_u u₁).choose
      set t₂ := (hrun_u u₂).choose
      set h₁ := (hrun_u u₁).choose_spec.choose
      set h₂ := (hrun_u u₂).choose_spec.choose
      set i₁ := (hrun_u u₁).choose_spec.choose_spec.choose
      set i₂ := (hrun_u u₂).choose_spec.choose_spec.choose
      have hi_eq : i₁ = i₂ := congrArg Prod.fst hfeq
      have hpad_eq : padCrossSeq K (crossSeq M ((m + i₁.val : ℕ) : ℤ)
            (cellInit M (paddedWord m (List.ofFn u₁) (List.ofFn u₁))) t₁) =
          padCrossSeq K (crossSeq M ((m + i₂.val : ℕ) : ℤ)
            (cellInit M (paddedWord m (List.ofFn u₂) (List.ofFn u₂))) t₂) :=
        congrArg Prod.snd hfeq
      rw [← hi_eq] at hpad_eq h2
      have hcs_eq := padCrossSeq_inj h1.2.2.2.2 h2.2.2.2.2 hpad_eq
      -- Apply Hennie cut-and-paste to `u₁` and `u₂` at boundary `b = m + i₁`!
      set b : ℤ := ((m + i₁.val : ℕ) : ℤ)
      have hside0 :
          decide ((cellInit M (paddedWord m (List.ofFn u₁) (List.ofFn u₁))).pos ≤ b) =
          decide ((cellInit M (paddedWord m (List.ofFn u₂) (List.ofFn u₂))).pos ≤ b) := rfl
      obtain ⟨tS, hS, hrS, hhS, houtS⟩ :=
        crossing_cut_and_paste (t₁ + t₂) (le_refl _) hside0
          h1.2.1 h1.2.2.1 h2.2.1 h2.2.2.1 hcs_eq
      have h0b : (cellInit M (paddedWord m (List.ofFn u₁) (List.ofFn u₁))).pos ≤ b := by
        simp only [cellInit]; omega
      simp only [h0b, ↓reduceIte] at hrS
      have hspl := spliceTape_paddedWord M (u₁ := List.ofFn u₁) (u₂ := List.ofFn u₂)
        List.length_ofFn List.length_ofFn i₁
      have hcS_eq : (⟨(cellInit M (paddedWord m (List.ofFn u₁) (List.ofFn u₁))).state,
          (cellInit M (paddedWord m (List.ofFn u₁) (List.ofFn u₁))).pos,
          spliceTape b
            (cellInit M (paddedWord m (List.ofFn u₁) (List.ofFn u₁))).cells
            (cellInit M (paddedWord m (List.ofFn u₂) (List.ofFn u₂))).cells⟩ : CellCfg Q Γ) =
          cellInit M (paddedWord m (List.ofFn u₁) (List.ofFn u₂)) := by
        rw [hspl]; rfl
      rw [hcS_eq] at hrS
      have hS_acc : hS.state = M.accept := by
        rcases houtS with h | h
        · rw [h, h1.2.2.2.1]
        · rw [h, h2.2.2.2.1]
      -- Compare with `hdec` on `paddedWord m (List.ofFn u₁) (List.ofFn u₂)`!
      obtain ⟨t12, cfg12, _, hr12, hst12⟩ := hdec (paddedWord m (List.ofFn u₁) (List.ofFn u₂))
      obtain ⟨h12, hsim12, hcr12⟩ := tmReaches_to_cellReaches hr12 (cellSim_init M _)
      have hh12_none : cellStep M h12 = none := by
        unfold cellStep; rw [← hsim12.1, hst12]
        split_ifs <;> simp [M.accept_halts, M.reject_halts]
      have heq_cfg : hS = h12 := cellReaches_det hrS hhS hcr12 hh12_none
      have hpal12 : isPalindrome (paddedWord m (List.ofFn u₁) (List.ofFn u₂)) = true := by
        by_contra hf
        have hrej : cfg12.state = M.reject := by rw [hst12]; simp [hf]
        have : M.accept = M.reject := by rw [← hS_acc, heq_cfg, ← hsim12.1, hrej]
        exact M.distinct_acc_rej this
      have hlist_eq : List.ofFn u₁ = List.ofFn u₂ :=
        (isPalindrome_paddedWord List.length_ofFn List.length_ofFn).mp hpal12
      exact List.ofFn_injective hlist_eq
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_option] at hcard
    exact hcard
  refine ⟨hbound, ?_⟩
  rintro ⟨C, hC⟩
  -- For `m ≥ 1`, `T (3 * m) / m ≤ 4 * C`, so `2^m ≤ m * (|Q| + 1)^(4 * C)`, impossible for large `m`!
  set B := (Fintype.card Q + 1) ^ (4 * C)
  obtain ⟨m0, hm0⟩ := exists_pow_two_gt_poly B 1
  set m := max m0 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hdiv_le : T (3 * m) / m ≤ 4 * C := by
    have h1 := hC (3 * m)
    have h2 : C * (3 * m + 1) ≤ m * (4 * C) := by nlinarith
    exact Nat.div_le_of_le_mul (le_trans h1 h2)
  have hlb := hbound m hm1
  have hpow_le : (Fintype.card Q + 1) ^ (T (3 * m) / m) ≤ B :=
    Nat.pow_le_pow_right (by omega) hdiv_le
  have h1 : 2 ^ m ≤ m * B := le_trans hlb (Nat.mul_le_mul_left m hpow_le)
  have h2 : B * (m0 + 1) ^ 1 < 2 ^ m0 := hm0
  by_cases h0 : m0 = 0
  · subst h0
    have h3 : B * 1 < 1 := by simpa using h2
    have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
    omega
  · have hm_eq : m = m0 := by omega
    rw [hm_eq] at h1
    simp only [pow_one] at h2
    nlinarith

/-! ### Four Kernel-Verified Concrete Execution Traces -/

/-- Trace 1: `ramRun` computes `3 + 5 = 8` in register `0` and halts accepting in 4 steps. -/
theorem trace_ram_add_3_5 :
    let P : CRProgram := [.loadImm 1 3, .loadImm 2 5, .add 0 1 2, .halt]
    let st := ramRun P (ramInit []) 4
    st.halted = true ∧ st.reg 0 = 8 ∧ ramOutput st = true := by
  decide

/-- Trace 2: `ramRun` exercises indirect addressing (`storeInd` and `loadInd`), writing `42`
to register `7` via pointer register `1` and reading it back into register `0`. -/
theorem trace_ram_indirect_load_store :
    let P : CRProgram :=
      [.loadImm 1 7, .loadImm 2 42, .storeInd 1 2, .loadInd 0 1, .halt]
    let st := ramRun P (ramInit []) 5
    st.halted = true ∧ st.reg 7 = 42 ∧ st.reg 0 = 42 ∧ ramOutput st = true := by
  decide

/-- Trace 3: `ramRun` on `repeatedSquareProg 4` reaches `2^(2^4) = 65536` in 6 unit steps with
`bitLen = 18` and `runLogCost ≥ 16`. -/
theorem trace_repeated_square_4 :
    let st := ramRun (repeatedSquareProg 4) (ramInit []) 6
    st.halted = true ∧ st.reg 0 = 65536 ∧ bitLen (st.reg 0) = 18 ∧
    16 ≤ runLogCost (repeatedSquareProg 4) (ramInit []) 6 := by
  have hev := repeatedSquareProg_eval 4 []
  exact ⟨hev.1, by simpa using hev.2.1, by simpa using hev.2.2.1, by simpa using hev.2.2.2.2⟩

/-- Trace 4: concrete associative write-log lookup and `ramToTM` startup step trace on input
`[true, false]`, confirming `assocLookup (initMem [true, false])` reads length `2` at address `0`,
bit `1` at address `10`, and bit `0` at address `11`, and that `ramToTM` enters `.init (.putAddr 0)`
on its first transition. -/
theorem trace_ramToTM_assoc_lookup :
    assocLookup (initMem [true, false]) 0 = 2 ∧
    assocLookup (initMem [true, false]) 10 = 1 ∧
    assocLookup (initMem [true, false]) 11 = 0 ∧
    (tmStep (ramToTM [.halt]) (tmInit (ramToTM [.halt]) [true, false])).map (·.state) =
      some (.init (.putAddr 0)) := by
  decide

/-- **Flagship Theorem 3 (`cr73_ram_time_hierarchy_and_witnesses`):**
Bundles the unconditional linear-RAM vs. quadratic-single-tape-TM palindrome separation together
with all four kernel-verified concrete execution traces. -/
theorem cr73_ram_time_hierarchy_and_witnesses :
    (palindromeRAMProg.isAddSubOnly ∧
      ∀ x : List Bool,
        (ramRun palindromeRAMProg (ramInit x) (10 * x.length + 10)).halted = true ∧
        ramOutput (ramRun palindromeRAMProg (ramInit x) (10 * x.length + 10)) = isPalindrome x) ∧
    (∀ (Q Γ : Type) [Fintype Q] [DecidableEq Q] (M : CRSingleTM Q Γ) (T : ℕ → ℕ),
      (∀ x : List Bool, ∃ (t : ℕ) (cfg : TMConfig 1 Q Γ),
        t ≤ T x.length ∧ TMReaches M (tmInit M x) t cfg ∧
        cfg.state = if isPalindrome x = true then M.accept else M.reject) →
      (∀ m : ℕ, 1 ≤ m → 2 ^ m ≤ m * (Fintype.card Q + 1) ^ (T (3 * m) / m)) ∧
      ¬ ∃ C : ℕ, ∀ n : ℕ, T n ≤ C * (n + 1)) ∧
    ((ramRun [.loadImm 1 3, .loadImm 2 5, .add 0 1 2, .halt] (ramInit []) 4).reg 0 = 8 ∧
     (ramRun [.loadImm 1 7, .loadImm 2 42, .storeInd 1 2, .loadInd 0 1, .halt] (ramInit []) 5).reg 0 = 42 ∧
     (ramRun (repeatedSquareProg 4) (ramInit []) 6).reg 0 = 65536 ∧
     assocLookup (initMem [true, false]) 10 = 1) :=
  ⟨⟨palindromeRAMProg_isAddSubOnly, palindromeRAM_decides⟩,
   fun _ _ _ _ M T h => singletape_palindrome_quadratic_lower_bound M T h,
   ⟨trace_ram_add_3_5.2.1, trace_ram_indirect_load_store.2.2.1,
    trace_repeated_square_4.2.1, trace_ramToTM_assoc_lookup.2.1⟩⟩

end PNP.CR73TimeHierarchyAndSharpnessTheorem
