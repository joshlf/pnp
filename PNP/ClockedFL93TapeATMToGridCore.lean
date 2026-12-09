/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedFL93GridCompilerBody
import PNP.UniformCircuitComplexityRuzzo81Atlas

/-!
# Clocked Fortnow-Lund (1993) Shared `ATISP` Helpers and ATM-to-Grid Cores

This module provides shared register-preserving `WProg` combinators (including constant
division/multiplication/addition, mixed-radix `wUnpackList` / `wPackList`, and generic
`UniformGridSpec` asymptotic `ATISP` and `poly(n)`-time / `O(log n)`-space `IP` lifts),
the two-stack `TapeATM` grid simulation (`tapeATMGrid`, `tapeATMGrid_eval_eq`), and the
random-access bit-register `RuzzoATM` grid simulation (`ruzzoATMGrid`, `ruzzoATMGrid_eval_eq`)
used by `PNP.ClockedFL93ATISPToIPTheorem`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedFL93TapeATMToGridCore

open scoped BigOperators
open PNP.HeytingRefutationLattice (Word)
open PNP.CKSAlternatingTMCore
  (ATM Mode Dir Dir.move TapeATM TCfg TCfg.size writeAt writeAt_length)
open PNP.Ruzzo81UniformCircuitCore
  (bitWidth bitWidth_pos lt_two_pow_bitWidth Instr StepKind Cfg updateReg updateReg_same updateReg_ne
    RuzzoATM RuzzoATM.stepNext RuzzoATM.eval RuzzoATM.HaltsIn RuzzoATM.SpaceBoundedRun initWordCfg
    RuzzoATM.haltsIn_mono RuzzoATM.eval_eq_of_haltsIn RuzzoATM.spaceBoundedRun_mono_space InATISP)
open PNP.FL93PublicCoinInteractiveCore (AltMode AltGridMachine)
open PNP.FL93InteractiveAlternationTheorem
  (logLen logLen_ge_two clog_two_mono clog_two_mul_le clog_two_pow_le clog_two_le_self)
open PNP.ClockedFL93InteractiveAndATISPRepair
  (WProg WRes maxRegVal regs_le_maxRegVal maxRegVal_le_iff
    ClockedTapeATM ClockedTapeATM.DecidesInATISP InClockedATISP InClockedNC InClockedRuzzoNCk)
open PNP.ClockedFL93LogSpaceArithCore
  (uL sL WRuns WRuns.mono WRuns.seq_true WRuns.seq_true_k WRuns.seq_step WRuns.seq_sub
    NoHighScratch NoHighScratch.mono NoHighScratch.seq UserUpd UserPreserved
    wConstU wConstU_wf wConstU_nhs wConstU_runs
    wCopyU wCopyU_wf wCopyU_nhs wCopyU_runs
    wAddU wAddU_wf wAddU_nhs wAddU_runs
    wSubU wSubU_wf wSubU_nhs wSubU_runs
    wMulU wMulU_wf wMulU_nhs wMulU_runs
    wDivModU wDivModU_wf wDivModU_nhs wDivModU_runs
    wClog2U wClog2U_wf wClog2U_nhs wClog2U_runs
    wIfZeroU wIfZeroU_wf wIfZeroU_nhs wIfZeroU_runs
    wIfLtU wIfLtU_wf wIfLtU_nhs wIfLtU_runs
    wIfEqU wIfEqU_wf wIfEqU_nhs wIfEqU_runs
    wSwitchU wSwitchU_wf wSwitchU_nhs wSwitchU_runs
    encInputPrefix encInputPrefix_length optBoolCode
    wReadInputBitU wReadInputBitU_wf wReadInputBitU_nhs wReadInputBitU_runs)
open PNP.ClockedFL93PublicCoinIPTheorem
  (uL_ne_sL sL_ne_uL uL_injective userUpd_self userUpd_ne userUpd_val_ne
    ParamExpr ParamExpr.eval ParamExpr.peakBound ParamExpr.stepBound
    logLenExpr logLenExpr_eval chunkBits
    wPowU wPowU_wf wPowU_nhs wPowU_runs
    InClockedPublicCoinIP InClockedPublicCoinIP_Perfect inClockedPublicCoinIP_mono)
open PNP.ClockedFL93GridVerifierCore
  (UniformGridSpec UniformGridSpec.Valid fl93PrimeExpr fl93PrimeExpr_spec)
open PNP.ClockedFL93GridCompilerBody
  (gridPeakBase gridDirPeak gridMinSpace gridStepCoeff gridMinTime compilerPrimeExpr
    compileGridToClockedIP_inClockedIP)
open PNP.UniformCircuitComplexityRuzzo81Atlas (uniform_nck_uEStar_subset_atisp)


/-! ## Section 1: Register Macros, Logarithmic Bounds, and Shared IP Asymptotics -/

section SharedATISPHelpers

/-- Access user register `⟨k, hk⟩` in `Fin (7 + A)` without `by decide`. -/
def rU {A : ℕ} (k : ℕ) (hk : k < 7 + A := by omega) : Fin (7 + A) := ⟨k, hk⟩

/-- Helper `rU_val` for `ATISP` and `TapeATM` grid compilation. -/
@[simp] theorem rU_val {A : ℕ} (k : ℕ) (hk : k < 7 + A) : (rU k hk).val = k := rfl

/-- Helper `rU_ne` for `ATISP` and `TapeATM` grid compilation. -/
theorem rU_ne {A : ℕ} {j k : ℕ} {hj : j < 7 + A} {hk : k < 7 + A} (hjk : j ≠ k) :
    rU j hj ≠ rU k hk := by
  intro h; exact hjk (congrArg Fin.val h)

/-- Combined `WRuns` weakening for postcondition preservation, step bound, and peak bound. -/
theorem WRuns.monoSB {R : ℕ} {p : WProg R} {w : List Bool} {ip ip' : ℕ}
    {regs : Fin R → ℕ} {ok' : Bool} {P : (Fin R → ℕ) → Prop} {S₁ S₂ K₁ K₂ : ℕ}
    (h : WRuns p w ip regs ok' ip' P S₁ K₁) (hS : S₁ ≤ S₂) (hK : K₁ ≤ K₂) :
    WRuns p w ip regs ok' ip' P S₂ K₂ :=
  h.mono (fun _ hP => hP) hS hK

/-- Predicate asserting that all user registers with index `< cut` are preserved. -/
def PresBelow {U : ℕ} (cut : ℕ) (regs r' : Fin (U + 12) → ℕ) : Prop :=
  ∀ u : Fin U, u.val < cut → r' (uL u) = regs (uL u)

/-- Helper `presBelow_refl` for `ATISP` and `TapeATM` grid compilation. -/
theorem presBelow_refl {U : ℕ} (cut : ℕ) (regs : Fin (U + 12) → ℕ) :
    PresBelow cut regs regs := fun _ _ => rfl

/-- Helper `presBelow_trans` for `ATISP` and `TapeATM` grid compilation. -/
theorem presBelow_trans {U : ℕ} {cut : ℕ} {r0 r1 r2 : Fin (U + 12) → ℕ}
    (h12 : PresBelow cut r1 r2) (h01 : PresBelow cut r0 r1) : PresBelow cut r0 r2 :=
  fun u hu => (h12 u hu).trans (h01 u hu)

/-- Helper `presBelow_mono` for `ATISP` and `TapeATM` grid compilation. -/
theorem presBelow_mono {U : ℕ} {c1 c2 : ℕ} (hc : c1 ≤ c2) {r0 r1 : Fin (U + 12) → ℕ}
    (h : PresBelow c2 r0 r1) : PresBelow c1 r0 r1 :=
  fun u hu => h u (lt_of_lt_of_le hu hc)

/-- Helper `presBelow_of_userUpd` for `ATISP` and `TapeATM` grid compilation. -/
theorem presBelow_of_userUpd {U : ℕ} {cut : ℕ} {regs r' : Fin (U + 12) → ℕ}
    {dst : Fin U} {val : ℕ} (h : UserUpd regs dst val r') (hcut : cut ≤ dst.val) :
    PresBelow cut regs r' :=
  fun u hu => userUpd_val_ne h (by omega)

/-- Helper `presBelow_of_userPreserved` for `ATISP` and `TapeATM` grid compilation. -/
theorem presBelow_of_userPreserved {U : ℕ} (cut : ℕ) {r0 r1 : Fin (U + 12) → ℕ}
    (h : UserPreserved r0 r1) : PresBelow cut r0 r1 :=
  fun u _ => h u

/-- Helper `presBelow_eq` for `ATISP` and `TapeATM` grid compilation. -/
theorem presBelow_eq {U : ℕ} {cut : ℕ} {r0 r1 : Fin (U + 12) → ℕ}
    (h : PresBelow cut r0 r1) (u : Fin U) (hu : u.val < cut := by omega) :
    r1 (uL u) = r0 (uL u) :=
  h u hu

/-- Load a constant into `r` and compose preservation of `< cut`. -/
theorem wConstU_below {U : ℕ} (cut : ℕ) (dst : Fin U) (hd : cut ≤ dst.val)
    (c : ℕ) (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ) :
    WRuns (wConstU dst c) w ip regs true ip
      (fun r' => r' (uL dst) = c ∧ PresBelow cut regs r')
      (c + 1) (max (maxRegVal regs) c) :=
  (wConstU_runs dst c w ip regs).mono
    (fun _ h => ⟨userUpd_self h, presBelow_of_userUpd h hd⟩) le_rfl le_rfl

/-- Copy `a` into `dst` and compose preservation of `< cut`. -/
theorem wCopyU_below {U : ℕ} (cut : ℕ) (dst a : Fin U) (hd : cut ≤ dst.val)
    (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ) :
    WRuns (wCopyU dst a) w ip regs true ip
      (fun r' => r' (uL dst) = regs (uL a) ∧ PresBelow cut regs r')
      (14 * regs (uL a) + 10) (maxRegVal regs) :=
  (wCopyU_runs dst a w ip regs).mono
    (fun _ h => ⟨userUpd_self h, presBelow_of_userUpd h hd⟩) le_rfl le_rfl

/-- Add `a + b` into `dst` and compose preservation of `< cut`. -/
theorem wAddU_below {U : ℕ} (cut : ℕ) (dst a b : Fin U) (hd : cut ≤ dst.val)
    (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ) :
    WRuns (wAddU dst a b) w ip regs true ip
      (fun r' => r' (uL dst) = regs (uL a) + regs (uL b) ∧ PresBelow cut regs r')
      (14 * (regs (uL a) + regs (uL b)) + 14) (max (maxRegVal regs) (regs (uL a) + regs (uL b))) :=
  (wAddU_runs dst a b w ip regs).mono
    (fun _ h => ⟨userUpd_self h, presBelow_of_userUpd h hd⟩) le_rfl le_rfl

/-- Subtract `a - b` into `dst` and compose preservation of `< cut`. -/
theorem wSubU_below {U : ℕ} (cut : ℕ) (dst a b : Fin U) (hd : cut ≤ dst.val)
    (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ) :
    WRuns (wSubU dst a b) w ip regs true ip
      (fun r' => r' (uL dst) = regs (uL a) - regs (uL b) ∧ PresBelow cut regs r')
      (14 * regs (uL a) + 8 * regs (uL b) + 14) (maxRegVal regs) :=
  (wSubU_runs dst a b w ip regs).mono
    (fun _ h => ⟨userUpd_self h, presBelow_of_userUpd h hd⟩) le_rfl le_rfl

/-- Multiply `a * b` into `dst` and compose preservation of `< cut`. -/
theorem wMulU_below {U : ℕ} (cut : ℕ) (dst a b : Fin U) (hd : cut ≤ dst.val)
    (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ) :
    let va := regs (uL a); let vb := regs (uL b)
    WRuns (wMulU dst a b) w ip regs true ip
      (fun r' => r' (uL dst) = va * vb ∧ PresBelow cut regs r')
      (22 * (va + 1) * (vb + 1) + 16) (max (maxRegVal regs) (va * vb)) :=
  (wMulU_runs dst a b w ip regs).mono
    (fun _ h => ⟨userUpd_self h, presBelow_of_userUpd h hd⟩) le_rfl le_rfl

/-- Compute `a / b` or `a % b` into `dst` and compose preservation of `< cut`. -/
theorem wDivModU_below {U : ℕ} (wantMod : Bool) (cut : ℕ) (dst a b : Fin U)
    (hd : cut ≤ dst.val) (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ) :
    let va := regs (uL a); let vb := regs (uL b)
    let out := if wantMod then va % vb else va / vb
    WRuns (wDivModU wantMod dst a b) w ip regs true ip
      (fun r' => r' (uL dst) = out ∧ PresBelow cut regs r')
      (40 * (va + 1) * (va + vb + 1) + 20) (maxRegVal regs) :=
  (wDivModU_runs wantMod dst a b w ip regs).mono
    (fun _ h => ⟨userUpd_self h, presBelow_of_userUpd h hd⟩) le_rfl le_rfl

/-- Compute `Nat.clog 2 a` into `dst` and compose preservation of `< cut`. -/
theorem wClog2U_below {U : ℕ} (cut : ℕ) (dst a : Fin U) (hd : cut ≤ dst.val)
    (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ) :
    let va := regs (uL a)
    WRuns (wClog2U dst a) w ip regs true ip
      (fun r' => r' (uL dst) = Nat.clog 2 va ∧ PresBelow cut regs r')
      (70 * (va + 1) ^ 2 + 30) (max (maxRegVal regs) (2 * va + 1)) :=
  (wClog2U_runs dst a w ip regs).mono
    (fun _ h => ⟨userUpd_self h, presBelow_of_userUpd h hd⟩) le_rfl le_rfl

/-- Well-typed constant-division/modulo macro `dst := a (/% ) c` using temporary `tmp` (`NoHighScratch 6`). -/
def wDivModConstU {U : ℕ} (wantMod : Bool) (dst a tmp : Fin U) (c : ℕ) : WProg (U + 12) :=
  wConstU tmp c ;; wDivModU wantMod dst a tmp

/-- Helper `wDivModConstU_wf` for `ATISP` and `TapeATM` grid compilation. -/
theorem wDivModConstU_wf {U : ℕ} (wantMod : Bool) (dst a tmp : Fin U) (c : ℕ) :
    (wDivModConstU wantMod dst a tmp c).WF = true := by
  simp [wDivModConstU, WProg.WF, wConstU_wf, wDivModU_wf]

/-- Helper `wDivModConstU_nhs` for `ATISP` and `TapeATM` grid compilation. -/
theorem wDivModConstU_nhs {U k : ℕ} (hk : 6 ≤ k) (wantMod : Bool) (dst a tmp : Fin U) (c : ℕ) :
    NoHighScratch k (wDivModConstU wantMod dst a tmp c) :=
  NoHighScratch.seq ((wConstU_nhs tmp c).mono (by omega)) ((wDivModU_nhs wantMod dst a tmp).mono hk)

/-- Helper `wDivModConstU_runs` for `ATISP` and `TapeATM` grid compilation. -/
theorem wDivModConstU_runs {U : ℕ} (wantMod : Bool) (cut : ℕ) (dst a tmp : Fin U)
    (hd : cut ≤ dst.val) (ht : cut ≤ tmp.val) (hat : a ≠ tmp) (c : ℕ)
    (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    {K : ℕ} (hK : maxRegVal regs ≤ K) (hcK : c ≤ K) :
    WRuns (wDivModConstU wantMod dst a tmp c) w ip regs true ip
      (fun r' =>
        r' (uL dst) = (if wantMod then regs (uL a) % c else regs (uL a) / c) ∧
        PresBelow cut regs r')
      (41 * (regs (uL a) + c + 2) ^ 2) K := by
  have s1 : WRuns (wConstU tmp c) w ip regs true ip
      (fun r' => UserUpd regs tmp c r' ∧ PresBelow cut regs r') (c + 1) K :=
    ((wConstU_runs tmp c w ip regs).mono
      (fun _ h => ⟨h, presBelow_of_userUpd h ht⟩) le_rfl (max_le hK hcK))
  have hBnd : (c + 1) + (40 * (regs (uL a) + 1) * (regs (uL a) + c + 1) + 20) ≤
      41 * (regs (uL a) + c + 2) ^ 2 := by
    have hc1 : c + 1 ≤ regs (uL a) + c + 2 := by omega
    have hc2 : c + 1 ≤ (regs (uL a) + c + 2) ^ 2 := by nlinarith
    have h40 : 40 * (regs (uL a) + 1) * (regs (uL a) + c + 1) + 20 ≤
        40 * (regs (uL a) + c + 2) ^ 2 := by nlinarith
    nlinarith
  refine WRuns.seq_step s1
    (S₂ := 40 * (regs (uL a) + 1) * (regs (uL a) + c + 1) + 20)
    (fun r1 ⟨h1u, h1p⟩ h1K => ?_) hBnd
  have h1t : r1 (uL tmp) = c := userUpd_self h1u
  have h1a : r1 (uL a) = regs (uL a) := userUpd_ne h1u hat
  exact (wDivModU_below wantMod cut dst a tmp hd w ip r1).mono
    (fun r2 ⟨h2d, h2p⟩ => ⟨by rw [h2d, h1a, h1t], presBelow_trans h2p h1p⟩)
    (by rw [h1a, h1t]) h1K

/-- Multiply `a * c` into `dst` using temporary `tmp` (`NoHighScratch 4`). -/
def wMulConstU {U : ℕ} (dst a tmp : Fin U) (c : ℕ) : WProg (U + 12) :=
  wConstU tmp c ;; wMulU dst a tmp

/-- Helper `wMulConstU_wf` for `ATISP` and `TapeATM` grid compilation. -/
theorem wMulConstU_wf {U : ℕ} (dst a tmp : Fin U) (c : ℕ) :
    (wMulConstU dst a tmp c).WF = true := by
  simp [wMulConstU, WProg.WF, wConstU_wf, wMulU_wf]

/-- Helper `wMulConstU_nhs` for `ATISP` and `TapeATM` grid compilation. -/
theorem wMulConstU_nhs {U k : ℕ} (hk : 4 ≤ k) (dst a tmp : Fin U) (c : ℕ) :
    NoHighScratch k (wMulConstU dst a tmp c) :=
  NoHighScratch.seq ((wConstU_nhs tmp c).mono (by omega)) ((wMulU_nhs dst a tmp).mono hk)

/-- Helper `wMulConstU_runs` for `ATISP` and `TapeATM` grid compilation. -/
theorem wMulConstU_runs {U : ℕ} (cut : ℕ) (dst a tmp : Fin U)
    (hd : cut ≤ dst.val) (ht : cut ≤ tmp.val) (hat : a ≠ tmp) (c : ℕ)
    (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    {K : ℕ} (hK : maxRegVal regs ≤ K) (hcK : c ≤ K) (hpK : regs (uL a) * c ≤ K) :
    WRuns (wMulConstU dst a tmp c) w ip regs true ip
      (fun r' => r' (uL dst) = regs (uL a) * c ∧ PresBelow cut regs r')
      (23 * (regs (uL a) + c + 2) ^ 2) K := by
  have s1 : WRuns (wConstU tmp c) w ip regs true ip
      (fun r' => UserUpd regs tmp c r' ∧ PresBelow cut regs r') (c + 1) K :=
    (wConstU_runs tmp c w ip regs).mono
      (fun _ h => ⟨h, presBelow_of_userUpd h ht⟩) le_rfl (max_le hK hcK)
  have hBnd : (c + 1) + (22 * (regs (uL a) + 1) * (c + 1) + 16) ≤
      23 * (regs (uL a) + c + 2) ^ 2 := by nlinarith
  refine WRuns.seq_step s1 (S₂ := 22 * (regs (uL a) + 1) * (c + 1) + 16)
    (fun r1 ⟨h1u, h1p⟩ h1K => ?_) hBnd
  have h1t : r1 (uL tmp) = c := userUpd_self h1u
  have h1a : r1 (uL a) = regs (uL a) := userUpd_ne h1u hat
  exact (wMulU_below cut dst a tmp hd w ip r1).mono
    (fun r2 ⟨h2d, h2p⟩ => ⟨by rw [h2d, h1a, h1t], presBelow_trans h2p h1p⟩)
    (by rw [h1a, h1t]) (max_le h1K (by rw [h1a, h1t]; exact hpK))

/-- Add `a + c` into `dst` using temporary `tmp` (`NoHighScratch 2`). -/
def wAddConstU {U : ℕ} (dst a tmp : Fin U) (c : ℕ) : WProg (U + 12) :=
  wConstU tmp c ;; wAddU dst a tmp

/-- Helper `wAddConstU_wf` for `ATISP` and `TapeATM` grid compilation. -/
theorem wAddConstU_wf {U : ℕ} (dst a tmp : Fin U) (c : ℕ) :
    (wAddConstU dst a tmp c).WF = true := by
  simp [wAddConstU, WProg.WF, wConstU_wf, wAddU_wf]

/-- Helper `wAddConstU_nhs` for `ATISP` and `TapeATM` grid compilation. -/
theorem wAddConstU_nhs {U k : ℕ} (hk : 2 ≤ k) (dst a tmp : Fin U) (c : ℕ) :
    NoHighScratch k (wAddConstU dst a tmp c) :=
  NoHighScratch.seq ((wConstU_nhs tmp c).mono (by omega)) ((wAddU_nhs dst a tmp).mono hk)

/-- Helper `wAddConstU_runs` for `ATISP` and `TapeATM` grid compilation. -/
theorem wAddConstU_runs {U : ℕ} (cut : ℕ) (dst a tmp : Fin U)
    (hd : cut ≤ dst.val) (ht : cut ≤ tmp.val) (hat : a ≠ tmp) (c : ℕ)
    (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    {K : ℕ} (hK : maxRegVal regs ≤ K) (hcK : c ≤ K) (hsK : regs (uL a) + c ≤ K) :
    WRuns (wAddConstU dst a tmp c) w ip regs true ip
      (fun r' => r' (uL dst) = regs (uL a) + c ∧ PresBelow cut regs r')
      (15 * (regs (uL a) + c + 2)) K := by
  have s1 : WRuns (wConstU tmp c) w ip regs true ip
      (fun r' => UserUpd regs tmp c r' ∧ PresBelow cut regs r') (c + 1) K :=
    (wConstU_runs tmp c w ip regs).mono
      (fun _ h => ⟨h, presBelow_of_userUpd h ht⟩) le_rfl (max_le hK hcK)
  have hBnd : (c + 1) + (14 * (regs (uL a) + c) + 14) ≤ 15 * (regs (uL a) + c + 2) := by omega
  refine WRuns.seq_step s1 (S₂ := 14 * (regs (uL a) + c) + 14)
    (fun r1 ⟨h1u, h1p⟩ h1K => ?_) hBnd
  have h1t : r1 (uL tmp) = c := userUpd_self h1u
  have h1a : r1 (uL a) = regs (uL a) := userUpd_ne h1u hat
  exact (wAddU_below cut dst a tmp hd w ip r1).mono
    (fun r2 ⟨h2d, h2p⟩ => ⟨by rw [h2d, h1a, h1t], presBelow_trans h2p h1p⟩)
    (by rw [h1a, h1t]) (max_le h1K (by rw [h1a, h1t]; exact hsK))

/-- Compute `2 ^ regs e` into `dst` using temporaries `baseTmp` and `iTmp` (`NoHighScratch 10`). -/
def wPow2U {U : ℕ} (dst e baseTmp iTmp : Fin U) : WProg (U + 12) :=
  wConstU baseTmp 2 ;; wPowU dst baseTmp e iTmp

/-- Helper `wPow2U_wf` for `ATISP` and `TapeATM` grid compilation. -/
theorem wPow2U_wf {U : ℕ} (dst e baseTmp iTmp : Fin U) :
    (wPow2U dst e baseTmp iTmp).WF = true := by
  simp [wPow2U, WProg.WF, wConstU_wf, wPowU_wf]

/-- Helper `wPow2U_nhs` for `ATISP` and `TapeATM` grid compilation. -/
theorem wPow2U_nhs {U k : ℕ} (hk : 10 ≤ k) (dst e baseTmp iTmp : Fin U) :
    NoHighScratch k (wPow2U dst e baseTmp iTmp) :=
  NoHighScratch.seq ((wConstU_nhs baseTmp 2).mono (by omega)) ((wPowU_nhs dst baseTmp e iTmp).mono hk)

/-- Helper `wPow2U_runs` for `ATISP` and `TapeATM` grid compilation. -/
theorem wPow2U_runs {U : ℕ} (cut : ℕ) (dst e baseTmp iTmp : Fin U)
    (hcut_d : cut ≤ dst.val) (hcut_b : cut ≤ baseTmp.val) (hcut_i : cut ≤ iTmp.val)
    (hdb : dst ≠ baseTmp) (hde : dst ≠ e) (hib : iTmp ≠ baseTmp) (hid : iTmp ≠ dst)
    (heb : e ≠ baseTmp)
    (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    {K : ℕ} (hK : maxRegVal regs ≤ K)
    (hpK : 2 ^ regs (uL e) + regs (uL e) + 3 ≤ K) :
    WRuns (wPow2U dst e baseTmp iTmp) w ip regs true ip
      (fun r' => r' (uL dst) = 2 ^ regs (uL e) ∧ PresBelow cut regs r')
      (regs (uL e) * (66 * (2 ^ regs (uL e) + 1) + 30) + 18) K := by
  have h2K : 2 ≤ K := by
    have hpow1 : 1 ≤ 2 ^ regs (uL e) := Nat.one_le_two_pow
    omega
  have s1 : WRuns (wConstU baseTmp 2) w ip regs true ip
      (fun r' => UserUpd regs baseTmp 2 r' ∧ PresBelow cut regs r') 3 K :=
    (wConstU_runs baseTmp 2 w ip regs).mono
      (fun _ h => ⟨h, presBelow_of_userUpd h hcut_b⟩) le_rfl (max_le hK h2K)
  have hpow_ge1 : 1 ≤ 2 ^ regs (uL e) := Nat.one_le_two_pow
  have hBnd : 3 + (regs (uL e) * (22 * (max 1 (2 ^ regs (uL e)) + 1) * (2 + 1) + 30) + 15) ≤
      regs (uL e) * (66 * (2 ^ regs (uL e) + 1) + 30) + 18 := by
    have hmax : max 1 (2 ^ regs (uL e)) = 2 ^ regs (uL e) := max_eq_right hpow_ge1
    rw [hmax]; nlinarith
  refine WRuns.seq_step s1
    (S₂ := regs (uL e) * (22 * (max 1 (2 ^ regs (uL e)) + 1) * (2 + 1) + 30) + 15)
    (fun r1 ⟨h1u, h1p⟩ h1K => ?_) hBnd
  have h1b : r1 (uL baseTmp) = 2 := userUpd_self h1u
  have h1e : r1 (uL e) = regs (uL e) := userUpd_ne h1u heb
  refine (wPowU_runs hdb hde hib hid w ip r1).mono ?_ (by rw [h1b, h1e]) ?_
  · intro r2 hr2
    refine ⟨?_, fun u hu => ?_⟩
    · have hdi : dst ≠ iTmp := hid.symm
      simpa [hdi, h1b, h1e] using hr2 dst hdi
    · have hui : u ≠ iTmp := fun h => by subst h; omega
      have hud : u ≠ dst := fun h => by subst h; omega
      rw [hr2 u hui]
      simp only [hud, ↓reduceIte]
      exact h1p u hu
  · apply max_le h1K
    rw [h1b, h1e, max_eq_right hpow_ge1]
    omega


/-- Helper `wDivModConstU_runs_keep` for `ATISP` and `TapeATM` grid compilation. -/
theorem wDivModConstU_runs_keep {U : ℕ} (wantMod : Bool) (dst a tmp : Fin U)
    (_hdt : dst ≠ tmp) (hat : a ≠ tmp) (c : ℕ) (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    {K : ℕ} (hK : maxRegVal regs ≤ K) (hcK : c ≤ K) :
    WRuns (wDivModConstU wantMod dst a tmp c) w ip regs true ip
      (fun r' => r' (uL dst) = (if wantMod then regs (uL a) % c else regs (uL a) / c) ∧
        ∀ u : Fin U, u ≠ dst → u ≠ tmp → r' (uL u) = regs (uL u))
      (41 * (regs (uL a) + c + 2) ^ 2) K := by
  have s1 := (wConstU_runs tmp c w ip regs).mono (fun _ h => h) le_rfl (max_le hK hcK)
  have hBnd : (c + 1) + (40 * (regs (uL a) + 1) * (regs (uL a) + c + 1) + 20) ≤
      41 * (regs (uL a) + c + 2) ^ 2 := by nlinarith
  refine WRuns.seq_step s1 (S₂ := 40 * (regs (uL a) + 1) * (regs (uL a) + c + 1) + 20)
    (fun r1 h1 h1K => ?_) hBnd
  have h1t : r1 (uL tmp) = c := userUpd_self h1
  have h1a : r1 (uL a) = regs (uL a) := userUpd_ne h1 hat
  exact (wDivModU_runs wantMod dst a tmp w ip r1).mono
    (fun r2 h2 => ⟨by rw [userUpd_self h2, h1a, h1t],
      fun u hud hut => (userUpd_ne h2 hud).trans (userUpd_ne h1 hut)⟩)
    (by rw [h1a, h1t]) h1K

/-- Helper `wMulConstU_runs_keep` for `ATISP` and `TapeATM` grid compilation. -/
theorem wMulConstU_runs_keep {U : ℕ} (dst a tmp : Fin U)
    (_hdt : dst ≠ tmp) (hat : a ≠ tmp) (c : ℕ) (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    {K : ℕ} (hK : maxRegVal regs ≤ K) (hcK : c ≤ K) (hpK : regs (uL a) * c ≤ K) :
    WRuns (wMulConstU dst a tmp c) w ip regs true ip
      (fun r' => r' (uL dst) = regs (uL a) * c ∧
        ∀ u : Fin U, u ≠ dst → u ≠ tmp → r' (uL u) = regs (uL u))
      (23 * (regs (uL a) + c + 2) ^ 2) K := by
  have s1 := (wConstU_runs tmp c w ip regs).mono (fun _ h => h) le_rfl (max_le hK hcK)
  have hBnd : (c + 1) + (22 * (regs (uL a) + 1) * (c + 1) + 16) ≤
      23 * (regs (uL a) + c + 2) ^ 2 := by nlinarith
  refine WRuns.seq_step s1 (S₂ := 22 * (regs (uL a) + 1) * (c + 1) + 16)
    (fun r1 h1 h1K => ?_) hBnd
  have h1t : r1 (uL tmp) = c := userUpd_self h1
  have h1a : r1 (uL a) = regs (uL a) := userUpd_ne h1 hat
  exact (wMulU_runs dst a tmp w ip r1).mono
    (fun r2 h2 => ⟨by rw [userUpd_self h2, h1a, h1t],
      fun u hud hut => (userUpd_ne h2 hud).trans (userUpd_ne h1 hut)⟩)
    (by rw [h1a, h1t]) (max_le h1K (by rw [h1a, h1t]; exact hpK))


/-- Mixed-radix divisor specifier: either a register `reg r` or a compile-time constant `const c`. -/
inductive RadixSpec (U : ℕ) where
  | reg (r : Fin U)
  | const (c : ℕ)

/-- Helper `RadixSpec.val` for `ATISP` and `TapeATM` grid compilation. -/
def RadixSpec.val {U : ℕ} (rg : Fin (U + 12) → ℕ) : RadixSpec U → ℕ
  | .reg r => rg (uL r)
  | .const c => c

/-- Helper `wUnpackList` for `ATISP` and `TapeATM` grid compilation. -/
def wUnpackList {U : ℕ} (acc tmp : Fin U) : List (Fin U × RadixSpec U) → WProg (U + 12)
  | [] => wConstU tmp 0
  | (dst, .reg r) :: rest =>
    wDivModU true dst acc r ;; wDivModU false acc acc r ;; wUnpackList acc tmp rest
  | (dst, .const c) :: rest =>
    wConstU tmp c ;; wDivModU true dst acc tmp ;; wDivModU false acc acc tmp ;; wUnpackList acc tmp rest

/-- Helper `wUnpackList_wf` for `ATISP` and `TapeATM` grid compilation. -/
theorem wUnpackList_wf {U : ℕ} (acc tmp : Fin U) (items : List (Fin U × RadixSpec U)) :
    (wUnpackList acc tmp items).WF = true := by
  induction items with
  | nil => exact wConstU_wf tmp 0
  | cons p rest ih =>
    rcases p with ⟨dst, d⟩; cases d
    · simp [wUnpackList, WProg.WF, wDivModU_wf, ih]
    · simp [wUnpackList, WProg.WF, wConstU_wf, wDivModU_wf, ih]

/-- Helper `wUnpackList_nhs` for `ATISP` and `TapeATM` grid compilation. -/
theorem wUnpackList_nhs {U k : ℕ} (hk : 6 ≤ k) (acc tmp : Fin U)
    (items : List (Fin U × RadixSpec U)) :
    NoHighScratch k (wUnpackList acc tmp items) := by
  induction items with
  | nil => exact (wConstU_nhs tmp 0).mono (by omega)
  | cons p rest ih =>
    rcases p with ⟨dst, d⟩; cases d
    · exact NoHighScratch.seq ((wDivModU_nhs _ _ _ _).mono hk)
        (NoHighScratch.seq ((wDivModU_nhs _ _ _ _).mono hk) ih)
    · exact NoHighScratch.seq ((wConstU_nhs _ _).mono (by omega))
        (NoHighScratch.seq ((wDivModU_nhs _ _ _ _).mono hk)
          (NoHighScratch.seq ((wDivModU_nhs _ _ _ _).mono hk) ih))

/-- Helper `unpackVals` for `ATISP` and `TapeATM` grid compilation. -/
def unpackVals {U : ℕ} (rg : Fin (U + 12) → ℕ) : ℕ → List (Fin U × RadixSpec U) → List (Fin U × ℕ)
  | _, [] => []
  | v, (dst, d) :: rest => (dst, v % d.val rg) :: unpackVals rg (v / d.val rg) rest

/-- Helper `wUnpackList_runs` for `ATISP` and `TapeATM` grid compilation. -/
theorem wUnpackList_runs {U : ℕ} (acc tmp : Fin U) (hat : acc ≠ tmp) :
    ∀ (items : List (Fin U × RadixSpec U)) (w : List Bool) (ip : ℕ) (rg : Fin (U + 12) → ℕ)
      {Pcap K : ℕ} (_hK : maxRegVal rg ≤ K) (_hAcc : rg (uL acc) ≤ Pcap) (_hPK : Pcap ≤ K)
      (_hNodup : (items.map Prod.fst).Nodup)
      (_hDisj : ∀ p ∈ items, p.1 ≠ acc ∧ p.1 ≠ tmp ∧
        (∀ r, p.2 = .reg r → r ≠ acc ∧ r ≠ tmp ∧ rg (uL r) ≤ Pcap ∧ ∀ q ∈ items, q.1 ≠ r))
      (_hCnst : ∀ p ∈ items, ∀ c, p.2 = .const c → c ≤ Pcap),
      WRuns (wUnpackList acc tmp items) w ip rg true ip
        (fun r' => (∀ d ∈ unpackVals rg (rg (uL acc)) items, r' (uL d.1) = d.2) ∧
          (∀ u : Fin U, u ≠ acc → u ≠ tmp → (∀ p ∈ items, u ≠ p.1) → r' (uL u) = rg (uL u)))
        ((items.length + 1) * 170 * (Pcap + 5) ^ 2) K := by
  intro items; induction items with
  | nil =>
    intro w ip rg Pcap K hK _ _ _ _ _
    exact (wConstU_runs tmp 0 w ip rg).mono
      (fun r' hr' => ⟨fun _ h => (by cases h), fun u _ hut _ => userUpd_ne hr' hut⟩)
      (by have : 1 ≤ (Pcap + 5) ^ 2 := by nlinarith
          simp; omega)
      (max_le hK (Nat.zero_le _))
  | cons p rest ih =>
    intro w ip rg Pcap K hK hAcc hPK hNodup hDisj hCnst
    rcases p with ⟨dst, d⟩
    obtain ⟨h_da, h_dt, h_reg⟩ := hDisj (dst, d) (List.mem_cons_self ..)
    have hNodup' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hNodup).2
    have hNotIn : dst ∉ rest.map Prod.fst := (List.nodup_cons.mp hNodup).1
    have hDisj' : ∀ q ∈ rest, q.1 ≠ acc ∧ q.1 ≠ tmp ∧
        (∀ r, q.2 = .reg r → r ≠ acc ∧ r ≠ tmp ∧ rg (uL r) ≤ Pcap ∧ ∀ s ∈ rest, s.1 ≠ r) := by
      intro q hq; obtain ⟨h1, h2, h3⟩ := hDisj q (List.mem_cons_of_mem _ hq)
      exact ⟨h1, h2, fun r hr => ⟨(h3 r hr).1, (h3 r hr).2.1, (h3 r hr).2.2.1,
        fun s hs => (h3 r hr).2.2.2 s (List.mem_cons_of_mem _ hs)⟩⟩
    have hCnst' : ∀ q ∈ rest, ∀ c, q.2 = .const c → c ≤ Pcap := fun q hq => hCnst q (List.mem_cons_of_mem _ hq)
    have hLen : (rest.length + 1) * 170 * (Pcap + 5) ^ 2 + 170 * (Pcap + 5) ^ 2 =
        (((dst, d) :: rest).length + 1) * 170 * (Pcap + 5) ^ 2 := by
      simp only [List.length_cons]; ring
    have hRest_run : ∀ (rMid : Fin (U + 12) → ℕ),
        maxRegVal rMid ≤ K → rMid (uL acc) = rg (uL acc) / d.val rg →
        rMid (uL dst) = rg (uL acc) % d.val rg →
        (∀ u : Fin U, u ≠ acc → u ≠ tmp → u ≠ dst → rMid (uL u) = rg (uL u)) →
        WRuns (wUnpackList acc tmp rest) w ip rMid true ip
          (fun r' => (∀ q ∈ unpackVals rg (rg (uL acc)) ((dst, d) :: rest), r' (uL q.1) = q.2) ∧
            (∀ u : Fin U, u ≠ acc → u ≠ tmp → (∀ q ∈ (dst, d) :: rest, u ≠ q.1) → r' (uL u) = rg (uL u)))
          ((rest.length + 1) * 170 * (Pcap + 5) ^ 2) K := by
      intro rMid hmK hm_acc hm_dst hm_pres
      have hcongr : ∀ v (xs : List (Fin U × RadixSpec U)),
          (∀ q ∈ xs, q ∈ rest) → unpackVals rMid v xs = unpackVals rg v xs := by
        intro v xs hxs; induction xs generalizing v with
        | nil => rfl
        | cons q qs ihq =>
          have hq := hxs q (List.mem_cons_self ..)
          have hd_eq : q.2.val rMid = q.2.val rg := by
            cases hq2 : q.2 with
            | const _ => rfl
            | reg r =>
              have hr := (hDisj q (List.mem_cons_of_mem _ hq)).2.2 r hq2
              exact hm_pres r hr.1 hr.2.1 (fun he => by
                have hne := hr.2.2.2 (dst, d) (List.mem_cons_self ..)
                exact hne he.symm)
          simp only [unpackVals, hd_eq]; congr 1
          exact ihq (v / q.2.val rg) (fun s hs => hxs s (List.mem_cons_of_mem _ hs))
      have heq_list : unpackVals rMid (rMid (uL acc)) rest = unpackVals rg (rg (uL acc) / d.val rg) rest := by
        rw [hm_acc]; exact hcongr _ rest (fun _ h => h)
      have h_acc_P : rMid (uL acc) ≤ Pcap := by rw [hm_acc]; exact le_trans (Nat.div_le_self _ _) hAcc
      have hDisj'_mid : ∀ q ∈ rest, q.1 ≠ acc ∧ q.1 ≠ tmp ∧
          (∀ r, q.2 = .reg r → r ≠ acc ∧ r ≠ tmp ∧ rMid (uL r) ≤ Pcap ∧ ∀ s ∈ rest, s.1 ≠ r) := by
        intro q hq; obtain ⟨h1, h2, h3⟩ := hDisj' q hq
        refine ⟨h1, h2, fun r hr => ⟨(h3 r hr).1, (h3 r hr).2.1, ?_, (h3 r hr).2.2.2⟩⟩
        have hne_dst : dst ≠ r :=
          ((hDisj q (List.mem_cons_of_mem _ hq)).2.2 r hr).2.2.2 (dst, d) (List.mem_cons_self ..)
        rw [hm_pres r (h3 r hr).1 (h3 r hr).2.1 hne_dst.symm]; exact (h3 r hr).2.2.1
      refine (ih w ip rMid hmK h_acc_P hPK hNodup' hDisj'_mid hCnst').mono ?_ le_rfl le_rfl
      intro r' ⟨h_rest, h_pres⟩
      rw [heq_list] at h_rest
      refine ⟨fun q hq => ?_, fun u hua hut hnot => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact (h_pres dst h_da h_dt (fun p hp he => hNotIn (he ▸ List.mem_map_of_mem hp))).trans hm_dst
        · exact h_rest q hq'
      · exact (h_pres u hua hut (fun q hq => hnot q (List.mem_cons_of_mem _ hq))).trans
          (hm_pres u hua hut (fun he => hnot (dst, d) (List.mem_cons_self ..) he))
    cases hd : d with
    | reg r =>
      have hr := h_reg r hd
      have s1 := (wDivModU_runs true dst acc r w ip rg).mono (fun _ h => h) le_rfl hK
      have h1_bnd : 40 * (rg (uL acc) + 1) * (rg (uL acc) + rg (uL r) + 1) + 20 ≤ 85 * (Pcap + 5) ^ 2 := by
        nlinarith only [hAcc, hr.2.2.1]
      have h1_out : 40 * (rg (uL acc) + 1) * (rg (uL acc) + rg (uL r) + 1) + 20 +
          ((rest.length + 1) * 170 * (Pcap + 5) ^ 2 + 85 * (Pcap + 5) ^ 2) ≤
          (((dst, .reg r) :: rest).length + 1) * 170 * (Pcap + 5) ^ 2 := by
        simp only [List.length_cons]
        have hrhs : (rest.length + 1 + 1) * 170 * (Pcap + 5) ^ 2 =
            (rest.length + 1) * 170 * (Pcap + 5) ^ 2 + (85 * (Pcap + 5) ^ 2 + 85 * (Pcap + 5) ^ 2) := by ring
        rw [hrhs]; omega
      refine WRuns.seq_step s1 (S₂ := (rest.length + 1) * 170 * (Pcap + 5) ^ 2 + 85 * (Pcap + 5) ^ 2)
        (fun r1 hr1 h1K => ?_) h1_out
      have h1a : r1 (uL acc) = rg (uL acc) := userUpd_ne hr1 h_da.symm
      have h1r : r1 (uL r) = rg (uL r) :=
        userUpd_ne hr1 (hr.2.2.2 (dst, d) (List.mem_cons_self ..)).symm
      have h1d : r1 (uL dst) = rg (uL acc) % rg (uL r) := userUpd_self hr1
      have s2 := (wDivModU_runs false acc acc r w ip r1).mono (fun _ h => h) le_rfl h1K
      have h2_bnd : 40 * (r1 (uL acc) + 1) * (r1 (uL acc) + r1 (uL r) + 1) + 20 ≤ 85 * (Pcap + 5) ^ 2 := by
        rw [h1a, h1r]; exact h1_bnd
      exact (WRuns.seq_step s2 (S₂ := (rest.length + 1) * 170 * (Pcap + 5) ^ 2)
        (S_tot := (rest.length + 1) * 170 * (Pcap + 5) ^ 2 + 85 * (Pcap + 5) ^ 2)
        (fun r2 hr2 h2K => hRest_run r2 h2K
          (by simp only [hd, RadixSpec.val, userUpd_self hr2, h1a, h1r, Bool.false_eq_true, ↓reduceIte])
          (by simp only [hd, RadixSpec.val, userUpd_ne hr2 h_da, h1d])
          (fun u hua hut hud => (userUpd_ne hr2 hua).trans (userUpd_ne hr1 hud)))
        (by have := h2_bnd; omega)).mono (fun _ h => by simpa [hd] using h) le_rfl le_rfl
    | const c =>
      have hcP := hCnst (dst, d) (List.mem_cons_self ..) c hd
      have s1 := (wConstU_runs tmp c w ip rg).mono (fun _ h => h) le_rfl (max_le hK (le_trans hcP hPK))
      have h1_bnd : c + 1 ≤ 4 * (Pcap + 5) ^ 2 := by nlinarith only [hcP]
      have h1_out : c + 1 + ((rest.length + 1) * 170 * (Pcap + 5) ^ 2 + 166 * (Pcap + 5) ^ 2) ≤
          (((dst, .const c) :: rest).length + 1) * 170 * (Pcap + 5) ^ 2 := by
        simp only [List.length_cons]
        have hrhs : (rest.length + 1 + 1) * 170 * (Pcap + 5) ^ 2 =
            (rest.length + 1) * 170 * (Pcap + 5) ^ 2 + (4 * (Pcap + 5) ^ 2 + 166 * (Pcap + 5) ^ 2) := by ring
        rw [hrhs]; omega
      refine WRuns.seq_step s1 (S₂ := (rest.length + 1) * 170 * (Pcap + 5) ^ 2 + 166 * (Pcap + 5) ^ 2)
        (fun r1 hr1 h1K => ?_) h1_out
      have h1t : r1 (uL tmp) = c := userUpd_self hr1
      have h1a : r1 (uL acc) = rg (uL acc) := userUpd_ne hr1 hat
      have s2 := (wDivModU_runs true dst acc tmp w ip r1).mono (fun _ h => h) le_rfl h1K
      have h2_bnd : 40 * (r1 (uL acc) + 1) * (r1 (uL acc) + r1 (uL tmp) + 1) + 20 ≤ 81 * (Pcap + 5) ^ 2 := by
        rw [h1a, h1t]; nlinarith only [hAcc, hcP]
      refine WRuns.seq_step s2 (S₂ := (rest.length + 1) * 170 * (Pcap + 5) ^ 2 + 85 * (Pcap + 5) ^ 2)
        (fun r2 hr2 h2K => ?_) (by omega)
      have h2t : r2 (uL tmp) = c := (userUpd_ne hr2 h_dt.symm).trans h1t
      have h2a : r2 (uL acc) = rg (uL acc) := (userUpd_ne hr2 h_da.symm).trans h1a
      have h2d : r2 (uL dst) = rg (uL acc) % c := by rw [userUpd_self hr2, h1a, h1t]; rfl
      have s3 := (wDivModU_runs false acc acc tmp w ip r2).mono (fun _ h => h) le_rfl h2K
      have h3_bnd : 40 * (r2 (uL acc) + 1) * (r2 (uL acc) + r2 (uL tmp) + 1) + 20 ≤ 85 * (Pcap + 5) ^ 2 := by
        rw [h2a, h2t]; nlinarith only [hAcc, hcP]
      exact (WRuns.seq_step s3 (S₂ := (rest.length + 1) * 170 * (Pcap + 5) ^ 2)
        (S_tot := (rest.length + 1) * 170 * (Pcap + 5) ^ 2 + 85 * (Pcap + 5) ^ 2)
        (fun r3 hr3 h3K => hRest_run r3 h3K
          (by simp only [hd, RadixSpec.val, userUpd_self hr3, h2a, h2t, Bool.false_eq_true, ↓reduceIte])
          (by simp only [hd, RadixSpec.val, userUpd_ne hr3 h_da, h2d])
          (fun u hua hut hud => (userUpd_ne hr3 hua).trans ((userUpd_ne hr2 hud).trans (userUpd_ne hr1 hut))))
        (by have := h3_bnd; omega)).mono (fun _ h => by simpa [hd] using h) le_rfl le_rfl

/-- Helper `wPackList` for `ATISP` and `TapeATM` grid compilation. -/
def wPackList {U : ℕ} (acc tmp : Fin U) : List (RadixSpec U × Fin U) → WProg (U + 12)
  | [] => wConstU tmp 0
  | (.reg f, addend) :: rest => wMulU acc acc f ;; wAddU acc acc addend ;; wPackList acc tmp rest
  | (.const c, addend) :: rest =>
    wConstU tmp c ;; wMulU acc acc tmp ;; wAddU acc acc addend ;; wPackList acc tmp rest

/-- Helper `wPackList_wf` for `ATISP` and `TapeATM` grid compilation. -/
theorem wPackList_wf {U : ℕ} (acc tmp : Fin U) (items : List (RadixSpec U × Fin U)) :
    (wPackList acc tmp items).WF = true := by
  induction items with
  | nil => exact wConstU_wf tmp 0
  | cons p rest ih =>
    rcases p with ⟨f, a⟩; cases f
    · simp [wPackList, WProg.WF, wMulU_wf, wAddU_wf, ih]
    · simp [wPackList, WProg.WF, wConstU_wf, wMulU_wf, wAddU_wf, ih]

/-- Helper `wPackList_nhs` for `ATISP` and `TapeATM` grid compilation. -/
theorem wPackList_nhs {U k : ℕ} (hk : 4 ≤ k) (acc tmp : Fin U) (items : List (RadixSpec U × Fin U)) :
    NoHighScratch k (wPackList acc tmp items) := by
  induction items with
  | nil => exact (wConstU_nhs tmp 0).mono (by omega)
  | cons p rest ih =>
    rcases p with ⟨f, a⟩; cases f
    · exact NoHighScratch.seq ((wMulU_nhs _ _ _).mono hk) (NoHighScratch.seq ((wAddU_nhs _ _ _).mono (by omega)) ih)
    · exact NoHighScratch.seq ((wConstU_nhs _ _).mono (by omega))
        (NoHighScratch.seq ((wMulU_nhs _ _ _).mono hk) (NoHighScratch.seq ((wAddU_nhs _ _ _).mono (by omega)) ih))

/-- Helper `packFoldVal` for `ATISP` and `TapeATM` grid compilation. -/
def packFoldVal {U : ℕ} (rg : Fin (U + 12) → ℕ) : ℕ → List (RadixSpec U × Fin U) → ℕ
  | v, [] => v
  | v, (f, a) :: rest => packFoldVal rg (v * f.val rg + rg (uL a)) rest

/-- Helper `packFoldVal_pos_mono` for `ATISP` and `TapeATM` grid compilation. -/
theorem packFoldVal_pos_mono {U : ℕ} (rg : Fin (U + 12) → ℕ) :
    ∀ (items : List (RadixSpec U × Fin U)) (v : ℕ),
      (∀ p ∈ items, 1 ≤ p.1.val rg) → v ≤ packFoldVal rg v items := by
  intro items; induction items with
  | nil => exact fun _ _ => le_rfl
  | cons p rest ih =>
    intro v hp
    have hv1 : v ≤ v * p.1.val rg + rg (uL p.2) :=
      le_trans (Nat.le_mul_of_pos_right v (hp p (List.mem_cons_self ..))) (Nat.le_add_right _ _)
    exact le_trans hv1 (ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

/-- Helper `wPackList_runs` for `ATISP` and `TapeATM` grid compilation. -/
theorem wPackList_runs {U : ℕ} (acc tmp : Fin U) (hat : acc ≠ tmp) :
    ∀ (items : List (RadixSpec U × Fin U)) (w : List Bool) (ip : ℕ) (rg : Fin (U + 12) → ℕ)
      {Pcap K : ℕ} (_hK : maxRegVal rg ≤ K) (_hPK : Pcap ≤ K)
      (_hPos : ∀ p ∈ items, 1 ≤ p.1.val rg)
      (_hDisj : ∀ p ∈ items, p.2 ≠ acc ∧ p.2 ≠ tmp ∧ rg (uL p.2) ≤ Pcap ∧
        (∀ r, p.1 = .reg r → r ≠ acc ∧ r ≠ tmp ∧ rg (uL r) ≤ Pcap))
      (_hCnst : ∀ p ∈ items, ∀ c, p.1 = .const c → c ≤ Pcap)
      (_hFin : packFoldVal rg (rg (uL acc)) items ≤ Pcap),
      WRuns (wPackList acc tmp items) w ip rg true ip
        (fun r' => r' (uL acc) = packFoldVal rg (rg (uL acc)) items ∧
          (∀ u : Fin U, u ≠ acc → u ≠ tmp → r' (uL u) = rg (uL u)))
        ((items.length + 1) * 70 * (Pcap + 5) ^ 2) K := by
  intro items; induction items with
  | nil =>
    intro w ip rg Pcap K hK _ _ _ _ _
    exact (wConstU_runs tmp 0 w ip rg).mono
      (fun r' hr' => ⟨userUpd_ne hr' hat, fun u _ hut => userUpd_ne hr' hut⟩)
      (by have : 1 ≤ (Pcap + 5) ^ 2 := by nlinarith
          simp; omega)
      (max_le hK (Nat.zero_le _))
  | cons p rest ih =>
    intro w ip rg Pcap K hK hPK hPos hDisj hCnst hFin
    rcases p with ⟨f, a⟩
    obtain ⟨haa, hat', haP, hf_disj⟩ := hDisj (f, a) (List.mem_cons_self ..)
    have hPos' : ∀ q ∈ rest, 1 ≤ q.1.val rg := fun q hq => hPos q (List.mem_cons_of_mem _ hq)
    have h1 : 1 ≤ f.val rg := hPos (f, a) (List.mem_cons_self ..)
    have hstepP : rg (uL acc) * f.val rg + rg (uL a) ≤ Pcap :=
      le_trans (packFoldVal_pos_mono rg rest _ hPos') hFin
    have hmP : rg (uL acc) * f.val rg ≤ Pcap := le_trans (Nat.le_add_right _ _) hstepP
    have hAccP : rg (uL acc) ≤ Pcap := le_trans (Nat.le_mul_of_pos_right _ h1) hmP
    have hStepAfter : ∀ (rMid : Fin (U + 12) → ℕ),
        maxRegVal rMid ≤ K → rMid (uL acc) = rg (uL acc) * f.val rg + rg (uL a) →
        (∀ u : Fin U, u ≠ acc → u ≠ tmp → rMid (uL u) = rg (uL u)) →
        WRuns (wPackList acc tmp rest) w ip rMid true ip
          (fun r' => r' (uL acc) = packFoldVal rg (rg (uL acc)) ((f, a) :: rest) ∧
            (∀ u : Fin U, u ≠ acc → u ≠ tmp → r' (uL u) = rg (uL u)))
          ((rest.length + 1) * 70 * (Pcap + 5) ^ 2) K := by
      intro rMid hmK hm_acc hm_pres
      have hcongr : ∀ v (xs : List (RadixSpec U × Fin U)), (∀ q ∈ xs, q ∈ rest) →
          packFoldVal rMid v xs = packFoldVal rg v xs := by
        intro v xs hxs; induction xs generalizing v with
        | nil => rfl
        | cons q qs ihq =>
          have hq := hxs q (List.mem_cons_self ..)
          obtain ⟨hq1, hq2, _, hqr⟩ := hDisj q (List.mem_cons_of_mem _ hq)
          have hf_eq : q.1.val rMid = q.1.val rg := by
            cases hq1f : q.1 with | const _ => rfl | reg r => exact hm_pres r (hqr r hq1f).1 (hqr r hq1f).2.1
          simp only [packFoldVal, hf_eq, hm_pres q.2 hq1 hq2]
          exact ihq _ (fun s hs => hxs s (List.mem_cons_of_mem _ hs))
      have heq_f : packFoldVal rMid (rMid (uL acc)) rest = packFoldVal rg (rg (uL acc)) ((f, a) :: rest) := by
        rw [hm_acc]; exact hcongr _ rest (fun _ h => h)
      have hPos_mid : ∀ q ∈ rest, 1 ≤ q.1.val rMid := fun q hq => by
        obtain ⟨_, _, _, hqr⟩ := hDisj q (List.mem_cons_of_mem _ hq)
        cases hq1f : q.1 with
        | const c => simpa [hq1f, RadixSpec.val] using hPos' q hq
        | reg r =>
          have hqp := hPos' q hq
          simp only [hq1f, RadixSpec.val] at hqp ⊢
          rw [hm_pres r (hqr r hq1f).1 (hqr r hq1f).2.1]
          exact hqp
      have hDisj_mid : ∀ q ∈ rest, q.2 ≠ acc ∧ q.2 ≠ tmp ∧ rMid (uL q.2) ≤ Pcap ∧
          (∀ r, q.1 = .reg r → r ≠ acc ∧ r ≠ tmp ∧ rMid (uL r) ≤ Pcap) := fun q hq => by
        obtain ⟨h1, h2, h3, h4⟩ := hDisj q (List.mem_cons_of_mem _ hq)
        refine ⟨h1, h2, by rw [hm_pres q.2 h1 h2]; exact h3, fun r hr =>
          ⟨(h4 r hr).1, (h4 r hr).2.1, by rw [hm_pres r (h4 r hr).1 (h4 r hr).2.1]; exact (h4 r hr).2.2⟩⟩
      have hCnst' : ∀ q ∈ rest, ∀ c, q.1 = .const c → c ≤ Pcap := fun q hq => hCnst q (List.mem_cons_of_mem _ hq)
      refine (ih w ip rMid hmK hPK hPos_mid hDisj_mid hCnst' (by rw [heq_f]; exact hFin)).mono
        (fun r' ⟨h1', h2'⟩ => ⟨by rw [h1', heq_f], fun u hua hut => (h2' u hua hut).trans (hm_pres u hua hut)⟩)
        le_rfl le_rfl
    have hLen : (rest.length + 1) * 70 * (Pcap + 5) ^ 2 + 70 * (Pcap + 5) ^ 2 =
        (((f, a) :: rest).length + 1) * 70 * (Pcap + 5) ^ 2 := by
      simp only [List.length_cons]; ring
    cases hf : f with
    | reg r =>
      have hr := hf_disj r hf
      have hmP' : rg (uL acc) * rg (uL r) ≤ Pcap := by
        simpa [hf, RadixSpec.val] using hmP
      have hstepP' : rg (uL acc) * rg (uL r) + rg (uL a) ≤ Pcap := by
        simpa [hf, RadixSpec.val] using hstepP
      have s1 := (wMulU_runs acc acc r w ip rg).mono (fun _ h => h) le_rfl (max_le hK (le_trans hmP' hPK))
      have h1_bnd : 22 * (rg (uL acc) + 1) * (rg (uL r) + 1) + 16 ≤ 30 * (Pcap + 5) ^ 2 := by
        nlinarith only [hAccP, hr.2.2]
      have h1_out : 22 * (rg (uL acc) + 1) * (rg (uL r) + 1) + 16 +
          ((rest.length + 1) * 70 * (Pcap + 5) ^ 2 + 40 * (Pcap + 5) ^ 2) ≤
          (((RadixSpec.reg r, a) :: rest).length + 1) * 70 * (Pcap + 5) ^ 2 := by
        simp only [List.length_cons]
        have hrhs : (rest.length + 1 + 1) * 70 * (Pcap + 5) ^ 2 =
            (rest.length + 1) * 70 * (Pcap + 5) ^ 2 + (30 * (Pcap + 5) ^ 2 + 40 * (Pcap + 5) ^ 2) := by ring
        rw [hrhs]; omega
      refine WRuns.seq_step s1 (S₂ := (rest.length + 1) * 70 * (Pcap + 5) ^ 2 + 40 * (Pcap + 5) ^ 2)
        (fun r1 hr1 h1K => ?_) h1_out
      have h1_acc : r1 (uL acc) = rg (uL acc) * rg (uL r) := userUpd_self hr1
      have h1_a : r1 (uL a) = rg (uL a) := userUpd_ne hr1 haa
      have s2 := (wAddU_runs acc acc a w ip r1).mono (fun _ h => h) le_rfl
        (max_le h1K (by rw [h1_acc, h1_a]; exact le_trans hstepP' hPK))
      have h2_bnd : 14 * (r1 (uL acc) + r1 (uL a)) + 14 ≤ 40 * (Pcap + 5) ^ 2 := by
        rw [h1_acc, h1_a]; nlinarith only [hmP', haP]
      exact (WRuns.seq_step s2 (S₂ := (rest.length + 1) * 70 * (Pcap + 5) ^ 2)
        (S_tot := (rest.length + 1) * 70 * (Pcap + 5) ^ 2 + 40 * (Pcap + 5) ^ 2)
        (fun r2 hr2 h2K => hStepAfter r2 h2K
          (by simp only [hf, RadixSpec.val, userUpd_self hr2, h1_acc, h1_a])
          (fun u hua hut => (userUpd_ne hr2 hua).trans (userUpd_ne hr1 hua)))
        (by have := h2_bnd; omega)).mono (fun _ h => by simpa [hf] using h) le_rfl le_rfl
    | const c =>
      have hcP := hCnst (f, a) (List.mem_cons_self ..) c hf
      have hmP' : rg (uL acc) * c ≤ Pcap := by
        simpa [hf, RadixSpec.val] using hmP
      have hstepP' : rg (uL acc) * c + rg (uL a) ≤ Pcap := by
        simpa [hf, RadixSpec.val] using hstepP
      have s1 := (wConstU_runs tmp c w ip rg).mono (fun _ h => h) le_rfl (max_le hK (le_trans hcP hPK))
      have h1_bnd : c + 1 ≤ 5 * (Pcap + 5) ^ 2 := by nlinarith only [hcP]
      have h1_out : c + 1 + ((rest.length + 1) * 70 * (Pcap + 5) ^ 2 + 65 * (Pcap + 5) ^ 2) ≤
          (((RadixSpec.const c, a) :: rest).length + 1) * 70 * (Pcap + 5) ^ 2 := by
        simp only [List.length_cons]
        have hrhs : (rest.length + 1 + 1) * 70 * (Pcap + 5) ^ 2 =
            (rest.length + 1) * 70 * (Pcap + 5) ^ 2 + (5 * (Pcap + 5) ^ 2 + 65 * (Pcap + 5) ^ 2) := by ring
        rw [hrhs]; omega
      refine WRuns.seq_step s1 (S₂ := (rest.length + 1) * 70 * (Pcap + 5) ^ 2 + 65 * (Pcap + 5) ^ 2)
        (fun r1 hr1 h1K => ?_) h1_out
      have h1_t : r1 (uL tmp) = c := userUpd_self hr1
      have h1_acc : r1 (uL acc) = rg (uL acc) := userUpd_ne hr1 hat
      have h1_a : r1 (uL a) = rg (uL a) := userUpd_ne hr1 hat'
      have s2 := (wMulU_runs acc acc tmp w ip r1).mono (fun _ h => h) le_rfl
        (max_le h1K (by rw [h1_acc, h1_t]; exact le_trans hmP' hPK))
      have h2_bnd : 22 * (r1 (uL acc) + 1) * (r1 (uL tmp) + 1) + 16 ≤ 25 * (Pcap + 5) ^ 2 := by
        rw [h1_acc, h1_t]; nlinarith only [hAccP, hcP]
      refine WRuns.seq_step s2 (S₂ := (rest.length + 1) * 70 * (Pcap + 5) ^ 2 + 40 * (Pcap + 5) ^ 2)
        (fun r2 hr2 h2K => ?_) (by omega)
      have h2_acc : r2 (uL acc) = rg (uL acc) * c := by rw [userUpd_self hr2, h1_acc, h1_t]
      have h2_a : r2 (uL a) = rg (uL a) := (userUpd_ne hr2 haa).trans h1_a
      have s3 := (wAddU_runs acc acc a w ip r2).mono (fun _ h => h) le_rfl
        (max_le h2K (by rw [h2_acc, h2_a]; exact le_trans hstepP' hPK))
      have h3_bnd : 14 * (r2 (uL acc) + r2 (uL a)) + 14 ≤ 40 * (Pcap + 5) ^ 2 := by
        rw [h2_acc, h2_a]; nlinarith only [hmP', haP]
      exact (WRuns.seq_step s3 (S₂ := (rest.length + 1) * 70 * (Pcap + 5) ^ 2)
        (S_tot := (rest.length + 1) * 70 * (Pcap + 5) ^ 2 + 40 * (Pcap + 5) ^ 2)
        (fun r3 hr3 h3K => hStepAfter r3 h3K
          (by simp only [hf, RadixSpec.val, userUpd_self hr3, h2_acc, h2_a])
          (fun u hua hut => (userUpd_ne hr3 hua).trans ((userUpd_ne hr2 hua).trans (userUpd_ne hr1 hut))))
        (by have := h3_bnd; omega)).mono (fun _ h => by simpa [hf] using h) le_rfl le_rfl


/-! ### Logarithmic and `ParamExpr` Polynomial Bounds -/

/-- Exact base-`2` ceiling logarithm of `2 ^ k`. -/
theorem clog2_two_pow (k : ℕ) : Nat.clog 2 (2 ^ k) = k :=
  Nat.clog_pow 2 k (by decide)

/-- `logLen n ≤ n + 2` for every `n : ℕ`. -/
theorem logLen_le (n : ℕ) : logLen n ≤ n + 2 := by
  unfold logLen
  have hpow : n + 2 ≤ 2 ^ (n + 1) := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hcl : Nat.clog 2 (n + 2) ≤ n + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hpow
  omega

/-- Exponential bound `2 ^ logLen n ≤ 4 * (n + 2)`. -/
theorem two_pow_logLen_le (n : ℕ) : 2 ^ logLen n ≤ 4 * (n + 2) := by
  unfold logLen
  have h1 : 1 ≤ Nat.clog 2 (n + 2) := by
    by_contra h
    have h0 : Nat.clog 2 (n + 2) = 0 := by omega
    have hle := Nat.le_pow_clog Nat.one_lt_two (n + 2)
    rw [h0, pow_zero] at hle
    omega
  have hpow : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 := by
    by_contra h
    push Not at h
    have hcl : Nat.clog 2 (n + 2) ≤ Nat.clog 2 (n + 2) - 1 :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr h
    omega
  have hsplit : 2 ^ (Nat.clog 2 (n + 2) + 1) = 4 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
    rw [show Nat.clog 2 (n + 2) + 1 = (Nat.clog 2 (n + 2) - 1) + 2 by omega, pow_add]
    ring
  rw [hsplit]
  omega

/-- `Ruzzo81UniformCircuitCore.bitWidth n ≤ logLen n` for all `n : ℕ`. -/
theorem bitWidth_le_logLen (n : ℕ) : bitWidth n ≤ logLen n := by
  unfold bitWidth logLen
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : 2 ^ Nat.log2 n ≤ n := (Nat.le_log2 hn).1 le_rfl
    have h2 : 2 ^ Nat.log2 n < 2 ^ Nat.clog 2 (n + 2) :=
      lt_of_le_of_lt h1 (lt_of_lt_of_le (by omega) (Nat.le_pow_clog Nat.one_lt_two (n + 2)))
    have h3 : Nat.log2 n < Nat.clog 2 (n + 2) :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
    omega

/-- Upper bound `Nat.clog 2 v ≤ c * logLen n` whenever `v ≤ c * (n + 2) ^ d`. -/
theorem clog2_poly_le_logLen {v c d n : ℕ} (_hc : 1 ≤ c) (hv : v ≤ c * (n + 2) ^ d) :
    Nat.clog 2 v ≤ (c + 2 * d) * logLen n := by
  have hc2c : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  have hlog2 : 2 ≤ logLen n := logLen_ge_two n
  have hpow1 : (n + 2) ^ d ≤ 2 ^ (2 * logLen n * d) := by
    have h2l : n + 2 ≤ 2 ^ (2 * logLen n) := by
      have h1 : n + 2 ≤ 2 ^ logLen n := by
        unfold logLen
        exact le_trans (Nat.le_pow_clog Nat.one_lt_two (n + 2))
          (Nat.pow_le_pow_right (by decide) (by omega))
      exact le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))
    calc (n + 2) ^ d ≤ (2 ^ (2 * logLen n)) ^ d := Nat.pow_le_pow_left h2l d
      _ = 2 ^ (2 * logLen n * d) := (pow_mul 2 _ d).symm
  have hprod : v ≤ 2 ^ ((c + 2 * d) * logLen n) := by
    have hv' : v ≤ 2 ^ c * 2 ^ (2 * logLen n * d) :=
      le_trans hv (Nat.mul_le_mul hc2c hpow1)
    rw [← pow_add] at hv'
    refine le_trans hv' (Nat.pow_le_pow_right (by decide) ?_)
    have hc1 : c ≤ c * logLen n := Nat.le_mul_of_pos_right c (by omega)
    have hd1 : 2 * logLen n * d = 2 * d * logLen n := by ring
    rw [hd1, Nat.add_mul]
    exact Nat.add_le_add hc1 le_rfl
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr hprod

/-- Polynomial upper bounds on `logLenExpr.peakBound` and `logLenExpr.stepBound`. -/
theorem logLenExpr_bounds (n : ℕ) :
    logLenExpr.eval n = logLen n ∧
    logLenExpr.peakBound n ≤ 4 * (n + 2) ∧
    logLenExpr.stepBound n ≤ 1000 * (n + 2) ^ 2 := by
  refine ⟨logLenExpr_eval n, ?_, ?_⟩
  · dsimp only [logLenExpr, ParamExpr.peakBound, ParamExpr.eval]
    have hl : Nat.clog 2 (n + 2) ≤ n + 1 := by
      rw [Nat.clog_le_iff_le_pow (by decide)]
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ]; omega
    omega
  · dsimp only [logLenExpr, ParamExpr.stepBound, ParamExpr.eval]
    have hl : Nat.clog 2 (n + 2) ≤ n + 2 := clog_two_le_self (n + 2)
    have hn3 : (n + 3) ^ 2 ≤ 4 * (n + 2) ^ 2 := by nlinarith
    have hn2 : n + 2 ≤ (n + 2) ^ 2 := by nlinarith
    nlinarith only [hl, hn3, hn2]

/-- Polynomial upper bounds on `(.mul (.const c) logLenExpr)`. -/
theorem mul_logLenExpr_bounds (c n : ℕ) :
    let e := ParamExpr.mul (.const c) logLenExpr
    e.eval n = c * logLen n ∧
    e.peakBound n ≤ (c + 10) * (n + 2) ∧
    e.stepBound n ≤ (50 * c + 1200) * (n + 2) ^ 2 := by
  intro e
  obtain ⟨_, hpk, hst⟩ := logLenExpr_bounds n
  have hl : logLen n ≤ n + 2 := logLen_le n
  have h1 : 1 ≤ n + 2 := by omega
  have h2 : 1 ≤ (n + 2) ^ 2 := by nlinarith
  refine ⟨rfl, ?_, ?_⟩
  · dsimp only [e, ParamExpr.peakBound, ParamExpr.eval]; rw [logLenExpr_eval]
    have hmul : c * logLen n ≤ c * (n + 2) := Nat.mul_le_mul_left c hl
    have hnc : n + 1 ≤ (c + 10) * (n + 2) := by nlinarith only [h1]
    have hcc : c + 1 ≤ (c + 10) * (n + 2) := by nlinarith only [h1]
    have hnc1 : max n c + 1 ≤ (c + 10) * (n + 2) := by omega
    have hcm : c * logLen n + 1 ≤ (c + 10) * (n + 2) := by nlinarith only [hmul, h1]
    have hpk_u : logLenExpr.peakBound n ≤ (c + 10) * (n + 2) := by nlinarith only [hpk, h1]
    exact max_le (max_le hnc1 hpk_u) hcm
  · dsimp only [e, ParamExpr.stepBound, ParamExpr.eval]; rw [logLenExpr_eval]
    have hmul : 22 * (c + 1) * (logLen n + 1) ≤ 44 * (c + 1) * (n + 2) ^ 2 := by
      have hl2 : logLen n + 1 ≤ 2 * (n + 2) ^ 2 := by nlinarith only [hl, h1]
      calc 22 * (c + 1) * (logLen n + 1) ≤ 22 * (c + 1) * (2 * (n + 2) ^ 2) :=
          Nat.mul_le_mul_left _ hl2
        _ = 44 * (c + 1) * (n + 2) ^ 2 := by ring
    nlinarith only [hst, h2, hmul]

/-- Polynomial upper bounds on `(.mul (.const c) (.powE logLenExpr (.const k)))`. -/
theorem mul_pow_logLenExpr_bounds (c k n : ℕ) :
    let e := ParamExpr.mul (.const c) (.powE logLenExpr (.const k))
    e.eval n = c * (logLen n) ^ k ∧
    e.peakBound n ≤ (c + 10) * (n + 2) ^ (k + 1) ∧
    e.stepBound n ≤ (100 * c + 200 * (k + 1) + 1500) * (n + 2) ^ (k + 2) := by
  intro e; obtain ⟨_, hpk, hst⟩ := logLenExpr_bounds n
  have hl := logLen_le n; have h1n : 1 ≤ n + 2 := by omega
  have hpow : (logLen n) ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left hl k
  have hpow_le1 : (n + 2) ^ k ≤ (n + 2) ^ (k + 1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ h1n
  have hpow_le2 : (n + 2) ^ (k + 1) ≤ (n + 2) ^ (k + 2) := by
    rw [pow_succ _ (k + 1)]; exact Nat.le_mul_of_pos_right _ h1n
  have hn_le1 : n + 2 ≤ (n + 2) ^ (k + 1) := by
    have : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ h1n
    rw [pow_succ]; nlinarith only [this, h1n]
  have hn2_le2 : (n + 2) ^ 2 ≤ (n + 2) ^ (k + 2) := by
    rw [show k + 2 = 2 + k by omega, pow_add]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ h1n)
  have hk_pow1 : k + 1 ≤ (n + 2) ^ (k + 1) :=
    le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega) (k + 1))
  have hc_pow : c * (logLen n) ^ k ≤ c * (n + 2) ^ (k + 1) := Nat.mul_le_mul_left c (le_trans hpow hpow_le1)
  have h1k1 : 1 ≤ (n + 2) ^ (k + 1) := Nat.one_le_pow _ _ h1n
  have h1k2 : 1 ≤ (n + 2) ^ (k + 2) := Nat.one_le_pow _ _ h1n
  have h1logk : 1 ≤ (logLen n) ^ k := Nat.one_le_pow _ _ (by have := logLen_ge_two n; omega)
  refine ⟨rfl, ?_, ?_⟩
  · dsimp only [e, ParamExpr.peakBound, ParamExpr.eval]; rw [logLenExpr_eval]
    have hnc : max n c + 1 ≤ (c + 10) * (n + 2) ^ (k + 1) := by
      have h1 : n + 1 ≤ (c + 10) * (n + 2) ^ (k + 1) := by nlinarith only [hn_le1, h1k1]
      have h2 : c + 1 ≤ (c + 10) * (n + 2) ^ (k + 1) := by nlinarith only [h1k1]
      omega
    have hnk : max n k + 1 ≤ (c + 10) * (n + 2) ^ (k + 1) := by
      have h1 : n + 1 ≤ (c + 10) * (n + 2) ^ (k + 1) := by nlinarith only [hn_le1, h1k1]
      have h2 : k + 1 ≤ (c + 10) * (n + 2) ^ (k + 1) := by nlinarith only [hk_pow1, h1k1]
      omega
    have hpow2 : max 1 ((logLen n) ^ k) + logLen n + k + 1 ≤ (c + 10) * (n + 2) ^ (k + 1) := by
      have hmx1 : max 1 ((logLen n) ^ k) ≤ (n + 2) ^ (k + 1) := max_le h1k1 (le_trans hpow hpow_le1)
      nlinarith only [hmx1, hl, hn_le1, hk_pow1, h1k1]
    exact max_le (max_le hnc (max_le (max_le (by nlinarith only [hpk, hn_le1, h1k1]) hnk) hpow2))
      (by nlinarith only [hc_pow, h1k1])
  · dsimp only [e, ParamExpr.stepBound, ParamExpr.eval]; rw [logLenExpr_eval, max_eq_right h1logk]
    have hpr : ((logLen n) ^ k + 1) * (logLen n + 1) ≤ 4 * (n + 2) ^ (k + 1) := by
      have h1' : (logLen n) ^ k + 1 ≤ 2 * (n + 2) ^ k := by have := Nat.one_le_pow k (n + 2) h1n; omega
      have h2' : logLen n + 1 ≤ 2 * (n + 2) := by omega
      calc ((logLen n) ^ k + 1) * (logLen n + 1) ≤ (2 * (n + 2) ^ k) * (2 * (n + 2)) := Nat.mul_le_mul h1' h2'
        _ = 4 * ((n + 2) ^ k * (n + 2)) := by ring
        _ = 4 * (n + 2) ^ (k + 1) := by rw [← pow_succ]
    have hterm : k * (22 * ((logLen n) ^ k + 1) * (logLen n + 1) + 30) ≤ 120 * (k + 1) * (n + 2) ^ (k + 2) := by
      have ht1 : 22 * ((logLen n) ^ k + 1) * (logLen n + 1) + 30 ≤ 120 * (n + 2) ^ (k + 1) := by
        nlinarith only [hpr, h1k1]
      calc k * (22 * ((logLen n) ^ k + 1) * (logLen n + 1) + 30)
          ≤ (k + 1) * (120 * (n + 2) ^ (k + 2)) := Nat.mul_le_mul (Nat.le_succ k) (by nlinarith only [ht1, hpow_le2])
        _ = 120 * (k + 1) * (n + 2) ^ (k + 2) := by ring
    have hmulc : 22 * (c + 1) * ((logLen n) ^ k + 1) ≤ 44 * (c + 1) * (n + 2) ^ (k + 2) := by
      have : (logLen n) ^ k + 1 ≤ 2 * (n + 2) ^ (k + 2) := by have := le_trans hpow_le1 hpow_le2; omega
      nlinarith only [this]
    have hl_le2 : logLen n ≤ (n + 2) ^ (k + 2) := le_trans hl (le_trans hn_le1 hpow_le2)
    have hk1_le2 : k + 1 ≤ (n + 2) ^ (k + 2) := le_trans hk_pow1 hpow_le2
    nlinarith only [hst, hn2_le2, hk1_le2, h1k2, hterm, hmulc, hl_le2]

/-- Explicit upper bounds on `(fl93PrimeExpr BExpr TExpr).eval`, `.peakBound`, and `.stepBound`. -/
theorem fl93PrimeExpr_eval_peak_step_bounds (BExpr TExpr : ParamExpr) (n : ℕ) :
    let B := BExpr.eval n; let T := TExpr.eval n; let fp := fl93PrimeExpr BExpr TExpr
    fp.eval n ≤ 30 * (B + 2) * (T + 2) ∧
    fp.peakBound n ≤ max (BExpr.peakBound n) (max (TExpr.peakBound n) (2 * n + 60 * (B + 2) * (T + 2) + 80)) ∧
    fp.stepBound n ≤ 2 * BExpr.stepBound n + TExpr.stepBound n + 2 * 10 ^ 8 * (B + 2) ^ 4 * (T + 2) ^ 4 := by
  intro B T fp
  set sub := ParamExpr.sub BExpr (.const 1); set mul1 := ParamExpr.mul TExpr sub
  set mul2 := ParamExpr.mul (.const 15) mul1; set add1 := ParamExpr.add mul2 (.const 1)
  set inner := ParamExpr.maxE BExpr add1
  have hSub_ev : sub.eval n ≤ B := by dsimp [sub, ParamExpr.eval]; omega
  have hM1_ev : mul1.eval n ≤ T * B := by dsimp [mul1, ParamExpr.eval]; exact Nat.mul_le_mul_left _ hSub_ev
  have hM2_ev : mul2.eval n ≤ 15 * (T * B) := by dsimp [mul2, ParamExpr.eval]; omega
  have hAdd_ev : add1.eval n ≤ 15 * (T * B) + 1 := by dsimp [add1, ParamExpr.eval]; omega
  have hBT_le : T * B ≤ (B + 1) * (T + 1) := by nlinarith only []
  have hB_prod : B ≤ (B + 2) * (T + 2) := by nlinarith only []
  have hIn_ev : inner.eval n ≤ 15 * (B + 1) * (T + 1) + 1 :=
    max_le (by nlinarith only []) (by nlinarith only [hAdd_ev, hBT_le])
  have hfp_ev : fp.eval n ≤ 30 * (B + 2) * (T + 2) := by
    have hp_le : fp.eval n ≤ 2 * max 2 (max B (15 * T * (B - 1) + 1)) := (fl93PrimeExpr_spec BExpr TExpr n).2.2.2.2.1
    have h15 : 15 * T * (B - 1) + 1 ≤ 15 * (B + 2) * (T + 2) := by
      have := Nat.mul_le_mul_left (15 * T) (Nat.sub_le B 1); nlinarith only [this]
    have hmax : max 2 (max B (15 * T * (B - 1) + 1)) ≤ 15 * (B + 2) * (T + 2) :=
      max_le (by nlinarith only []) (max_le (by nlinarith only [hB_prod]) h15)
    nlinarith only [hp_le, hmax]
  have hSub_pk : sub.peakBound n ≤ max (BExpr.peakBound n) (n + 2) := by
    dsimp [sub, ParamExpr.peakBound]; exact max_le (le_max_left _ _) (by omega)
  have hM1_pk : mul1.peakBound n ≤ max (BExpr.peakBound n) (max (TExpr.peakBound n) (n + 2 + T * B)) := by
    dsimp [mul1, ParamExpr.peakBound]
    have hm1p : TExpr.eval n * sub.eval n + 1 ≤ n + 2 + T * B := by nlinarith only [hSub_ev]
    exact max_le (max_le (le_max_of_le_right (le_max_left _ _)) (le_trans hSub_pk
      (max_le (le_max_left _ _) (le_max_of_le_right (le_max_of_le_right (Nat.le_add_right _ _))))))
      (le_max_of_le_right (le_max_of_le_right hm1p))
  have hM2_pk : mul2.peakBound n ≤
      max (BExpr.peakBound n) (max (TExpr.peakBound n) (n + 20 + 15 * (B + 2) * (T + 2))) := by
    dsimp [mul2, ParamExpr.peakBound, ParamExpr.eval]
    have h15tb : n + 2 + T * B ≤ n + 20 + 15 * (B + 2) * (T + 2) := by nlinarith only [hBT_le]
    have h15ev : 15 * mul1.eval n + 1 ≤ n + 20 + 15 * (B + 2) * (T + 2) := by nlinarith only [hM1_ev, hBT_le]
    exact max_le (max_le (le_max_of_le_right (le_max_of_le_right (by omega)))
      (le_trans hM1_pk (max_le (le_max_left _ _)
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_of_le_right h15tb))))))
      (le_max_of_le_right (le_max_of_le_right h15ev))
  have hAdd_pk : add1.peakBound n ≤
      max (BExpr.peakBound n) (max (TExpr.peakBound n) (n + 22 + 15 * (B + 2) * (T + 2))) := by
    dsimp [add1, ParamExpr.peakBound, ParamExpr.eval]
    have hev : mul2.eval n + 1 + 1 ≤ n + 22 + 15 * (B + 2) * (T + 2) := by nlinarith only [hM2_ev, hBT_le]
    exact max_le (max_le (le_trans hM2_pk (max_le (le_max_left _ _)
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_of_le_right (by omega))))))
      (le_max_of_le_right (le_max_of_le_right (by omega)))) (le_max_of_le_right (le_max_of_le_right hev))
  have hfp_pk : fp.peakBound n ≤
      max (BExpr.peakBound n) (max (TExpr.peakBound n) (2 * n + 60 * (B + 2) * (T + 2) + 80)) := by
    change (ParamExpr.firstPrimeGe inner).peakBound n ≤ _; dsimp only [ParamExpr.peakBound]
    have h2m : 2 * max 2 (inner.eval n) + 2 ≤ 2 * n + 60 * (B + 2) * (T + 2) + 80 := by
      have hm : max 2 (inner.eval n) ≤ 15 * (B + 1) * (T + 1) + 2 := max_le (by nlinarith only []) (by omega)
      nlinarith only [hm]
    exact max_le (le_trans (max_le (le_max_left _ _) hAdd_pk) (max_le (le_max_left _ _)
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_of_le_right (by nlinarith only []))))))
      (le_max_of_le_right (le_max_of_le_right h2m))
  have hfp_st : fp.stepBound n ≤
      2 * BExpr.stepBound n + TExpr.stepBound n + 2 * 10 ^ 8 * (B + 2) ^ 4 * (T + 2) ^ 4 := by
    have hSub_st : sub.stepBound n ≤ BExpr.stepBound n + 14 * B + 30 := by
      dsimp [sub, ParamExpr.stepBound, ParamExpr.eval]; omega
    have hM1_st : mul1.stepBound n ≤ TExpr.stepBound n + BExpr.stepBound n + 36 * (T + 1) * (B + 1) + 50 := by
      dsimp [mul1, ParamExpr.stepBound, ParamExpr.eval]; nlinarith only [hSub_ev, hSub_st]
    have hM2_st : mul2.stepBound n ≤ TExpr.stepBound n + BExpr.stepBound n + 400 * (T + 1) * (B + 1) + 100 := by
      dsimp [mul2, ParamExpr.stepBound, ParamExpr.eval]; nlinarith only [hM1_ev, hM1_st, hBT_le]
    have hAdd_st : add1.stepBound n ≤ TExpr.stepBound n + BExpr.stepBound n + 650 * (T + 1) * (B + 1) + 150 := by
      dsimp [add1, ParamExpr.stepBound, ParamExpr.eval]; nlinarith only [hM2_ev, hM2_st, hBT_le]
    have hIn_st : inner.stepBound n ≤ 2 * BExpr.stepBound n + TExpr.stepBound n + 1000 * (B + 2) * (T + 2) := by
      dsimp [inner, ParamExpr.stepBound]; nlinarith only [hAdd_ev, hAdd_st, hBT_le, hB_prod]
    change (ParamExpr.firstPrimeGe inner).stepBound n ≤ _; dsimp only [ParamExpr.stepBound]
    have hM : 2 * max 2 (inner.eval n) + 3 ≤ 31 * (B + 2) * (T + 2) := by
      have hm : max 2 (inner.eval n) ≤ 15 * (B + 1) * (T + 1) + 1 := max_le (by nlinarith only []) hIn_ev
      nlinarith only [hm]
    have hM4 : (2 * max 2 (inner.eval n) + 3) ^ 4 ≤ 923521 * (B + 2) ^ 4 * (T + 2) ^ 4 :=
      le_trans (Nat.pow_le_pow_left hM 4) (le_of_eq (by ring))
    have hBT4 : (B + 2) * (T + 2) ≤ (B + 2) ^ 4 * (T + 2) ^ 4 :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
    nlinarith only [hIn_st, hM4, hBT4]
  exact ⟨hfp_ev, hfp_pk, hfp_st⟩

/-- Pointwise monotonicity for `InClockedPublicCoinIP_Perfect`. -/
theorem inClockedPublicCoinIP_Perfect_mono {T T' S S' R R' bM bM' bC bC' : ℕ → ℕ}
    {L : Word → Bool} (h : InClockedPublicCoinIP_Perfect T S R bM bC L)
    (hT : ∀ n, T n ≤ T' n) (hS : ∀ n, S n ≤ S' n)
    (hR : ∀ n, R n ≤ R' n) (hbM : ∀ n, bM n ≤ bM' n) (hbC : ∀ n, bC n ≤ bC' n) :
    InClockedPublicCoinIP_Perfect T' S' R' bM' bC' L :=
  inClockedPublicCoinIP_mono h hT hS hR hbM hbC le_rfl le_rfl

private theorem gridCompiler_pointwise_dir_bounds (spec : UniformGridSpec) {subPeak : ℕ → ℕ}
    (n : ℕ) {B' T' Pk' : ℕ} (hB1 : 1 ≤ B') (hT1 : 1 ≤ T') (hPk1 : 1 ≤ Pk')
    (hB : spec.sizeExpr.eval n + 2 ≤ B') (hT : spec.depthExpr.eval n + 2 ≤ T')
    (hBpk : spec.sizeExpr.peakBound n ≤ Pk') (hTpk : spec.depthExpr.peakBound n ≤ Pk')
    (hSpk : subPeak n ≤ Pk') (hnPk : n + 2 ≤ Pk') :
    let Q := B' ^ 2 * T' ^ 3 + Pk'
    (compilerPrimeExpr spec).eval n + 2 ≤ 32 * B' * T' ∧
    gridPeakBase spec subPeak n + 2 ≤ 4100 * Q ∧
    gridDirPeak spec subPeak n + 2 ≤ 9500 * Q := by
  intro Q
  have hfp := fl93PrimeExpr_eval_peak_step_bounds spec.sizeExpr spec.depthExpr n
  have hBT1 : 1 ≤ B' * T' := Nat.mul_pos hB1 hT1
  have hp_ev : (compilerPrimeExpr spec).eval n ≤ 30 * B' * T' := by
    have hp := hfp.1; change (fl93PrimeExpr spec.sizeExpr spec.depthExpr).eval n ≤ _ at hp ⊢
    exact le_trans hp (le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 30 hB) hT)
      (le_of_eq (by ring)))
  have hp2 : (compilerPrimeExpr spec).eval n + 2 ≤ 32 * B' * T' := by nlinarith only [hp_ev, hBT1]
  have hp4 : 4 * ((compilerPrimeExpr spec).eval n + 2) ^ 2 ≤ 4096 * B' ^ 2 * T' ^ 2 := by
    have hsq := Nat.pow_le_pow_left hp2 2
    have hr : (32 * B' * T') ^ 2 = 1024 * B' ^ 2 * T' ^ 2 := by ring
    nlinarith only [hsq, hr]
  have hB'2 : B' ≤ B' ^ 2 := by nlinarith only [hB1]
  have hT'2 : T' ≤ T' ^ 2 := by nlinarith only [hT1]
  have hT23 : T' ^ 2 ≤ T' ^ 3 := by nlinarith only [hT1]
  have hBT_sq : B' * T' ≤ B' ^ 2 * T' ^ 2 := Nat.mul_le_mul hB'2 hT'2
  have hBsq_T3 : B' ^ 2 * T' ^ 2 ≤ B' ^ 2 * T' ^ 3 := Nat.mul_le_mul_left _ hT23
  have hfp_pk : (compilerPrimeExpr spec).peakBound n ≤ 60 * B' ^ 2 * T' ^ 2 + 40 * Pk' := by
    change (fl93PrimeExpr spec.sizeExpr spec.depthExpr).peakBound n ≤ _
    have hBT_eval : (spec.sizeExpr.eval n + 2) * (spec.depthExpr.eval n + 2) ≤ B' ^ 2 * T' ^ 2 :=
      le_trans (Nat.mul_le_mul hB hT) hBT_sq
    refine le_trans hfp.2.1 (max_le (by omega) (max_le (by omega) ?_)); nlinarith only [hnPk, hBT_eval]
  have hPK_bnd : gridPeakBase spec subPeak n ≤ 4096 * B' ^ 2 * T' ^ 2 + 40 * Pk' := by
    have hBT1' : 1 ≤ B' ^ 2 * T' ^ 2 := Nat.mul_pos (Nat.one_le_pow _ _ hB1) (Nat.one_le_pow _ _ hT1)
    have hTev : spec.depthExpr.eval n ≤ B' ^ 2 * T' ^ 2 := by
      have : T' ≤ B' ^ 2 * T' ^ 2 := by nlinarith only [hBT_sq, hB1]
      omega
    have hT3 : 3 * spec.depthExpr.eval n + 2 ≤ 4096 * B' ^ 2 * T' ^ 2 + 40 * Pk' := by
      nlinarith only [hTev, hBT1']
    have hfp_pk2 : (compilerPrimeExpr spec).peakBound n ≤ 4096 * B' ^ 2 * T' ^ 2 + 40 * Pk' := by
      nlinarith only [hfp_pk, hBT1']
    have hp4_2 : 4 * ((compilerPrimeExpr spec).eval n + 2) ^ 2 ≤ 4096 * B' ^ 2 * T' ^ 2 + 40 * Pk' :=
      le_trans hp4 (Nat.le_add_right _ _)
    unfold gridPeakBase
    exact max_le (by omega) (max_le (by omega) (max_le hfp_pk2 (max_le hp4_2
      (max_le (by omega) (max_le (by omega) (max_le hT3 (by omega)))))))
  have hPK_Q : gridPeakBase spec subPeak n + 2 ≤ 4100 * Q := by
    dsimp only [Q]; nlinarith only [hPK_bnd, hBsq_T3, hPk1]
  have hDir : gridDirPeak spec subPeak n + 2 ≤ 9500 * Q := by
    have h6Tp2 : 6 * spec.depthExpr.eval n * ((compilerPrimeExpr spec).eval n) ^ 2 ≤ 5400 * B' ^ 2 * T' ^ 3 := by
      have hp_sq : ((compilerPrimeExpr spec).eval n) ^ 2 ≤ 900 * B' ^ 2 * T' ^ 2 := by
        have := Nat.pow_le_pow_left hp_ev 2
        have hr : (30 * B' * T') ^ 2 = 900 * B' ^ 2 * T' ^ 2 := by ring
        nlinarith only [this, hr]
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 6 (show spec.depthExpr.eval n ≤ T' by omega)) hp_sq
      have hr : 6 * T' * (900 * B' ^ 2 * T' ^ 2) = 5400 * B' ^ 2 * T' ^ 3 := by ring
      nlinarith only [hm, hr]
    have hT_cub : spec.depthExpr.eval n ≤ B' ^ 2 * T' ^ 3 := by
      have : T' ≤ B' ^ 2 * T' ^ 3 := by nlinarith only [hBT_sq, hBsq_T3, hB1]
      omega
    unfold gridDirPeak; dsimp only [Q]; nlinarith only [hPK_bnd, hBsq_T3, h6Tp2, hT_cub, hnPk, hPk1]
  exact ⟨hp2, hPK_Q, hDir⟩

private theorem gridStepCoeff_rearrange (bs ts fs St T B subS p PK c8 : ℕ)
    (hfs : fs ≤ 2 * St + St + c8) :
    bs + ts + fs + T * (B * subS + 8 * B * (PK + 1) + 6000 * (p + 2) ^ 7 + 20) +
      2 * B * subS + 500 * (p + 2) ^ 7 + 1500 * (PK + 2) ^ 2 + 500 ≤
    (bs + ts + (2 * St + St) + T * (B * subS) + 2 * B * subS) +
      (c8 + T * (6000 * (p + 2) ^ 7 + 20) + 500 * (p + 2) ^ 7) +
      (T * (8 * B * (PK + 1)) + 1500 * (PK + 2) ^ 2 + 500) := by
  calc bs + ts + fs + T * (B * subS + 8 * B * (PK + 1) + 6000 * (p + 2) ^ 7 + 20) +
        2 * B * subS + 500 * (p + 2) ^ 7 + 1500 * (PK + 2) ^ 2 + 500
      ≤ bs + ts + (2 * St + St + c8) +
          T * (B * subS + 8 * B * (PK + 1) + 6000 * (p + 2) ^ 7 + 20) +
          2 * B * subS + 500 * (p + 2) ^ 7 + 1500 * (PK + 2) ^ 2 + 500 := by
          refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hfs _) _) _) _) _) _
    _ = (bs + ts + (2 * St + St) + T * (B * subS) + 2 * B * subS) +
          (c8 + T * (6000 * (p + 2) ^ 7 + 20) + 500 * (p + 2) ^ 7) +
          (T * (8 * B * (PK + 1)) + 1500 * (PK + 2) ^ 2 + 500) := by ring

private theorem gridCompiler_stepCoeff_bound (spec : UniformGridSpec) {subSteps subPeak : ℕ → ℕ}
    (n : ℕ) {B' T' Pk' St' : ℕ}
    (hB1 : 1 ≤ B') (hT1 : 1 ≤ T') (hPk1 : 1 ≤ Pk') (hSt1 : 1 ≤ St')
    (hB : spec.sizeExpr.eval n + 2 ≤ B') (hT : spec.depthExpr.eval n + 2 ≤ T')
    (hBst : spec.sizeExpr.stepBound n ≤ St') (hTst : spec.depthExpr.stepBound n ≤ St')
    (hSst : subSteps n ≤ St')
    (hp2 : (compilerPrimeExpr spec).eval n + 2 ≤ 32 * B' * T')
    (hPK_Q : gridPeakBase spec subPeak n + 2 ≤ 4100 * (B' ^ 2 * T' ^ 3 + Pk')) :
    let Q := B' ^ 2 * T' ^ 3 + Pk'
    gridStepCoeff spec subSteps subPeak n ≤ 10 ^ 15 * (T' * B' * St' + B' ^ 7 * T' ^ 8 + Q ^ 2) := by
  intro Q
  have hfp := fl93PrimeExpr_eval_peak_step_bounds spec.sizeExpr spec.depthExpr n
  have hB'2 : B' ≤ B' ^ 2 := by nlinarith only [hB1]
  have hT'2 : T' ≤ T' ^ 2 := by nlinarith only [hT1]
  have hT23 : T' ^ 2 ≤ T' ^ 3 := by nlinarith only [hT1]
  have hBT_sq : B' * T' ≤ B' ^ 2 * T' ^ 2 := Nat.mul_le_mul hB'2 hT'2
  have hBsq_T3 : B' ^ 2 * T' ^ 2 ≤ B' ^ 2 * T' ^ 3 := Nat.mul_le_mul_left _ hT23
  have h1Q : 1 ≤ Q := by dsimp only [Q]; exact Nat.le_add_left_of_le hPk1
  have hB4_7 : B' ^ 4 ≤ B' ^ 7 := Nat.pow_le_pow_right hB1 (by decide)
  have hT4_8 : T' ^ 4 ≤ T' ^ 8 := Nat.pow_le_pow_right hT1 (by decide)
  have hT_78 : T' ≤ B' ^ 7 * T' ^ 8 := by
    have : 1 ≤ B' ^ 7 * T' ^ 7 := Nat.mul_pos (Nat.one_le_pow _ _ hB1) (Nat.one_le_pow _ _ hT1)
    calc T' ≤ (B' ^ 7 * T' ^ 7) * T' := Nat.le_mul_of_pos_left T' this
      _ = B' ^ 7 * T' ^ 8 := by ring
  have hTB_Q : T' * B' ≤ Q := by
    rw [mul_comm]; exact le_trans (le_trans hBT_sq hBsq_T3) (Nat.le_add_right _ _)
  have hp7 : ((compilerPrimeExpr spec).eval n + 2) ^ 7 ≤ 32 ^ 7 * B' ^ 7 * T' ^ 7 :=
    le_trans (Nat.pow_le_pow_left hp2 7) (le_of_eq (by ring))
  have hTp7 : spec.depthExpr.eval n * ((compilerPrimeExpr spec).eval n + 2) ^ 7 ≤
      32 ^ 7 * B' ^ 7 * T' ^ 8 := by
    have hm := Nat.mul_le_mul (show spec.depthExpr.eval n ≤ T' by omega) hp7
    have hr : T' * (32 ^ 7 * B' ^ 7 * T' ^ 7) = 32 ^ 7 * B' ^ 7 * T' ^ 8 := by ring
    nlinarith only [hm, hr]
  have hp7_8 : ((compilerPrimeExpr spec).eval n + 2) ^ 7 ≤ 32 ^ 7 * B' ^ 7 * T' ^ 8 := by
    have := Nat.mul_le_mul_left (B' ^ 7) (Nat.pow_le_pow_right hT1 (by decide : 7 ≤ 8))
    nlinarith only [hp7, this]
  have hfp_st : (compilerPrimeExpr spec).stepBound n ≤ 2 * St' + St' + 2 * 10 ^ 8 * B' ^ 7 * T' ^ 8 := by
    have h2 := hfp.2.2; change (fl93PrimeExpr spec.sizeExpr spec.depthExpr).stepBound n ≤ _ at h2 ⊢
    have hpow4 : (spec.sizeExpr.eval n + 2) ^ 4 * (spec.depthExpr.eval n + 2) ^ 4 ≤ B' ^ 7 * T' ^ 8 :=
      le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hB 4) (Nat.pow_le_pow_left hT 4))
        (Nat.mul_le_mul hB4_7 hT4_8)
    nlinarith only [h2, hBst, hTst, hpow4]
  have hTB_PK : spec.depthExpr.eval n * spec.sizeExpr.eval n * (gridPeakBase spec subPeak n + 1) ≤
      4100 * Q ^ 2 := by
    have hm2 := Nat.mul_le_mul (Nat.mul_le_mul (show spec.depthExpr.eval n ≤ T' by omega)
      (show spec.sizeExpr.eval n ≤ B' by omega)) (show gridPeakBase spec subPeak n + 1 ≤ 4100 * Q by omega)
    have hTQ : T' * B' * (4100 * Q) ≤ 4100 * Q ^ 2 := by nlinarith only [hTB_Q]
    exact le_trans hm2 hTQ
  have hPK2 : (gridPeakBase spec subPeak n + 2) ^ 2 ≤ 4100 ^ 2 * Q ^ 2 :=
    le_trans (Nat.pow_le_pow_left hPK_Q 2) (le_of_eq (by ring))
  have hTBS : spec.depthExpr.eval n * (spec.sizeExpr.eval n * subSteps n) ≤ T' * B' * St' := by
    have hm := Nat.mul_le_mul (show spec.depthExpr.eval n ≤ T' by omega)
      (Nat.mul_le_mul (show spec.sizeExpr.eval n ≤ B' by omega) hSst)
    nlinarith only [hm]
  have hBS2 : spec.sizeExpr.eval n * subSteps n ≤ T' * B' * St' := by
    have h1 := Nat.mul_le_mul (show spec.sizeExpr.eval n ≤ B' by omega) hSst
    have h2 : B' * St' ≤ T' * (B' * St') := Nat.le_mul_of_pos_left _ hT1
    nlinarith only [h1, h2]
  have hSt_TB : St' ≤ T' * B' * St' := by
    have := Nat.le_mul_of_pos_left St' (Nat.mul_pos hT1 hB1); nlinarith only [this]
  have hpow10 : ∀ {a b : ℕ}, a ≤ b → 10 ^ a ≤ 10 ^ b := fun h => Nat.pow_le_pow_right (by decide) h
  have h32_3 : 32 ^ 3 ≤ 4 * 10 ^ 4 := by decide
  have h32_7 : 32 ^ 7 ≤ 6 * 10 ^ 10 := by
    have h600 : 600 = 6 * 10 ^ 2 := by decide
    calc 32 ^ 7 = 32 ^ 3 * 32 ^ 3 * 32 := by ring
      _ ≤ (4 * 10 ^ 4) * (4 * 10 ^ 4) * 32 := Nat.mul_le_mul (Nat.mul_le_mul h32_3 h32_3) (by decide)
      _ = 512 * (10 ^ 4 * 10 ^ 4) := by ring
      _ = 512 * 10 ^ 8 := by rw [← pow_add]
      _ ≤ 600 * 10 ^ 8 := Nat.mul_le_mul_right _ (by decide)
      _ = 6 * (10 ^ 2 * 10 ^ 8) := by rw [h600, mul_assoc]
      _ = 6 * 10 ^ 10 := by rw [← pow_add]
  have hcoef1 : 6000 * 32 ^ 7 + 500 * 32 ^ 7 + 2 * 10 ^ 8 + 20 ≤ 10 ^ 15 := by
    have h20 : 20 ≤ 10 ^ 8 := le_trans (by decide : 20 ≤ 10 ^ 2) (hpow10 (by decide))
    have h8_10 : 2 * 10 ^ 8 + 20 ≤ 10 ^ 10 := by
      have h3_100 : 3 ≤ 10 ^ 2 := by decide
      have h3 : 2 * 10 ^ 8 + 20 ≤ 3 * 10 ^ 8 := by omega
      calc 2 * 10 ^ 8 + 20 ≤ 3 * 10 ^ 8 := h3
        _ ≤ 10 ^ 2 * 10 ^ 8 := Nat.mul_le_mul_right _ h3_100
        _ = 10 ^ 10 := by rw [← pow_add]
    have h6500 : (6000 + 500) * 32 ^ 7 ≤ 39000 * 10 ^ 10 := by
      calc (6000 + 500) * 32 ^ 7 ≤ 6500 * (6 * 10 ^ 10) := Nat.mul_le_mul_left _ h32_7
        _ = 39000 * 10 ^ 10 := by ring
    calc 6000 * 32 ^ 7 + 500 * 32 ^ 7 + 2 * 10 ^ 8 + 20
        = (6000 + 500) * 32 ^ 7 + (2 * 10 ^ 8 + 20) := by ring
      _ ≤ 39000 * 10 ^ 10 + 1 * 10 ^ 10 := by
          refine Nat.add_le_add h6500 ?_; rw [one_mul]; exact h8_10
      _ = 39001 * 10 ^ 10 := by ring
      _ ≤ 10 ^ 5 * 10 ^ 10 := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ 15 := by rw [← pow_add]
  have hcoef2 : 8 * 4100 + 1500 * 4100 ^ 2 + 500 ≤ 10 ^ 15 := by
    have h41_1 : 41 ^ 2 ≤ 2000 := by decide
    have h41_2 : 4100 ^ 2 ≤ 2 * 10 ^ 7 := by
      have h2k : 2000 = 2 * 10 ^ 3 := by decide
      calc 4100 ^ 2 = 41 ^ 2 * 10 ^ 4 := by ring
        _ ≤ 2000 * 10 ^ 4 := Nat.mul_le_mul_right _ h41_1
        _ = 2 * (10 ^ 3 * 10 ^ 4) := by rw [h2k, mul_assoc]
        _ = 2 * 10 ^ 7 := by rw [← pow_add]
    have h_rem : 8 * 4100 + 500 ≤ 10 ^ 7 :=
      le_trans (by decide : 8 * 4100 + 500 ≤ 10 ^ 5) (hpow10 (by decide))
    calc 8 * 4100 + 1500 * 4100 ^ 2 + 500
        = 1500 * 4100 ^ 2 + (8 * 4100 + 500) := by ring
      _ ≤ 1500 * (2 * 10 ^ 7) + 1 * 10 ^ 7 := by
          refine Nat.add_le_add (Nat.mul_le_mul_left _ h41_2) ?_; rw [one_mul]; exact h_rem
      _ = 3001 * 10 ^ 7 := by ring
      _ ≤ 10 ^ 4 * 10 ^ 7 := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ 11 := by rw [← pow_add]
      _ ≤ 10 ^ 15 := hpow10 (by decide)
  have h1Q2 : 1 ≤ Q ^ 2 := Nat.one_le_pow _ _ h1Q
  have h1TB : 1 ≤ T' * B' * St' := Nat.mul_pos (Nat.mul_pos hT1 hB1) hSt1
  have h10_15 : 10 ≤ 10 ^ 15 := by
    have : (10 : ℕ) = 10 ^ 1 := (pow_one 10).symm
    exact this ▸ hpow10 (by decide)
  have hTermSt : spec.sizeExpr.stepBound n + spec.depthExpr.stepBound n +
      (2 * St' + St') + spec.depthExpr.eval n * (spec.sizeExpr.eval n * subSteps n) +
      2 * spec.sizeExpr.eval n * subSteps n ≤ 10 ^ 15 * (T' * B' * St') := by
    have h9 : spec.sizeExpr.stepBound n + spec.depthExpr.stepBound n +
        (2 * St' + St') + spec.depthExpr.eval n * (spec.sizeExpr.eval n * subSteps n) +
        2 * spec.sizeExpr.eval n * subSteps n ≤ 10 * (T' * B' * St') := by
      nlinarith only [hBst, hTst, hTBS, hBS2, hSt_TB, h1TB]
    exact le_trans h9 (Nat.mul_le_mul_right _ h10_15)
  have hTermBT : 2 * 10 ^ 8 * B' ^ 7 * T' ^ 8 +
      spec.depthExpr.eval n * (6000 * ((compilerPrimeExpr spec).eval n + 2) ^ 7 + 20) +
      500 * ((compilerPrimeExpr spec).eval n + 2) ^ 7 ≤ 10 ^ 15 * (B' ^ 7 * T' ^ 8) := by
    have hTe : spec.depthExpr.eval n ≤ B' ^ 7 * T' ^ 8 := le_trans (by omega) hT_78
    have hTp7' : spec.depthExpr.eval n * ((compilerPrimeExpr spec).eval n + 2) ^ 7 ≤
        32 ^ 7 * (B' ^ 7 * T' ^ 8) := by simpa [mul_assoc] using hTp7
    have hp7_8' : ((compilerPrimeExpr spec).eval n + 2) ^ 7 ≤
        32 ^ 7 * (B' ^ 7 * T' ^ 8) := by simpa [mul_assoc] using hp7_8
    have hLHS : 2 * 10 ^ 8 * B' ^ 7 * T' ^ 8 +
        spec.depthExpr.eval n * (6000 * ((compilerPrimeExpr spec).eval n + 2) ^ 7 + 20) +
        500 * ((compilerPrimeExpr spec).eval n + 2) ^ 7 ≤
        (6000 * 32 ^ 7 + 500 * 32 ^ 7 + 2 * 10 ^ 8 + 20) * (B' ^ 7 * T' ^ 8) := by
      calc 2 * 10 ^ 8 * B' ^ 7 * T' ^ 8 +
            spec.depthExpr.eval n * (6000 * ((compilerPrimeExpr spec).eval n + 2) ^ 7 + 20) +
            500 * ((compilerPrimeExpr spec).eval n + 2) ^ 7
          = 2 * 10 ^ 8 * (B' ^ 7 * T' ^ 8) +
            6000 * (spec.depthExpr.eval n * ((compilerPrimeExpr spec).eval n + 2) ^ 7) +
            20 * spec.depthExpr.eval n +
            500 * ((compilerPrimeExpr spec).eval n + 2) ^ 7 := by ring
        _ ≤ 2 * 10 ^ 8 * (B' ^ 7 * T' ^ 8) + 6000 * (32 ^ 7 * (B' ^ 7 * T' ^ 8)) +
            20 * (B' ^ 7 * T' ^ 8) + 500 * (32 ^ 7 * (B' ^ 7 * T' ^ 8)) :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
              (Nat.mul_le_mul_left 6000 hTp7')) (Nat.mul_le_mul_left 20 hTe))
              (Nat.mul_le_mul_left 500 hp7_8')
        _ = (6000 * 32 ^ 7 + 500 * 32 ^ 7 + 2 * 10 ^ 8 + 20) * (B' ^ 7 * T' ^ 8) := by ring
    exact le_trans hLHS (Nat.mul_le_mul_right _ hcoef1)
  have hTermQ : spec.depthExpr.eval n * (8 * spec.sizeExpr.eval n * (gridPeakBase spec subPeak n + 1)) +
      1500 * (gridPeakBase spec subPeak n + 2) ^ 2 + 500 ≤ 10 ^ 15 * Q ^ 2 := by
    have hLHS : spec.depthExpr.eval n * (8 * spec.sizeExpr.eval n * (gridPeakBase spec subPeak n + 1)) +
        1500 * (gridPeakBase spec subPeak n + 2) ^ 2 + 500 ≤
        (8 * 4100 + 1500 * 4100 ^ 2 + 500) * Q ^ 2 := by
      calc spec.depthExpr.eval n * (8 * spec.sizeExpr.eval n * (gridPeakBase spec subPeak n + 1)) +
            1500 * (gridPeakBase spec subPeak n + 2) ^ 2 + 500
          = 8 * (spec.depthExpr.eval n * spec.sizeExpr.eval n * (gridPeakBase spec subPeak n + 1)) +
            1500 * (gridPeakBase spec subPeak n + 2) ^ 2 + 500 * 1 := by ring
        _ ≤ 8 * (4100 * Q ^ 2) + 1500 * (4100 ^ 2 * Q ^ 2) + 500 * Q ^ 2 :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 hTB_PK) (Nat.mul_le_mul_left 1500 hPK2))
              (Nat.mul_le_mul_left 500 h1Q2)
        _ = (8 * 4100 + 1500 * 4100 ^ 2 + 500) * Q ^ 2 := by ring
    exact le_trans hLHS (Nat.mul_le_mul_right _ hcoef2)
  have hSum' : gridStepCoeff spec subSteps subPeak n ≤
      10 ^ 15 * (T' * B' * St') + 10 ^ 15 * (B' ^ 7 * T' ^ 8) + 10 ^ 15 * Q ^ 2 := by
    unfold gridStepCoeff; dsimp only
    exact le_trans (gridStepCoeff_rearrange _ _ _ St' _ _ _ _ _ _ hfp_st)
      (Nat.add_le_add (Nat.add_le_add hTermSt hTermBT) hTermQ)
  calc gridStepCoeff spec subSteps subPeak n
      ≤ 10 ^ 15 * (T' * B' * St') + 10 ^ 15 * (B' ^ 7 * T' ^ 8) + 10 ^ 15 * Q ^ 2 := hSum'
    _ = 10 ^ 15 * (T' * B' * St' + B' ^ 7 * T' ^ 8 + Q ^ 2) := by rw [← Nat.mul_add, ← Nat.mul_add]

/-- Pointwise polynomial bound on the FL93 grid compiler outputs (`compilerPrimeExpr`,
`gridDirPeak`, and `gridMinTime`) at input length `n` from abstract per-point caps
`(B', T', Pk', St')`. -/
theorem gridCompiler_pointwise_bounds (spec : UniformGridSpec) {subSteps subPeak : ℕ → ℕ}
    (n : ℕ) {B' T' Pk' St' : ℕ}
    (hB1 : 1 ≤ B') (hT1 : 1 ≤ T') (hPk1 : 1 ≤ Pk') (hSt1 : 1 ≤ St')
    (hB : spec.sizeExpr.eval n + 2 ≤ B') (hT : spec.depthExpr.eval n + 2 ≤ T')
    (hBpk : spec.sizeExpr.peakBound n ≤ Pk') (hTpk : spec.depthExpr.peakBound n ≤ Pk')
    (hSpk : subPeak n ≤ Pk') (hnPk : n + 2 ≤ Pk')
    (hBst : spec.sizeExpr.stepBound n ≤ St') (hTst : spec.depthExpr.stepBound n ≤ St')
    (hSst : subSteps n ≤ St') :
    let Q := B' ^ 2 * T' ^ 3 + Pk'
    (compilerPrimeExpr spec).eval n + 2 ≤ 32 * B' * T' ∧
    gridDirPeak spec subPeak n + 2 ≤ 9500 * Q ∧
    gridMinTime spec subSteps subPeak n ≤
      10 ^ 24 * (T' * B' * St' + B' ^ 7 * T' ^ 8 + Q ^ 2) * Q ^ 2 *
        (gridMinSpace spec subPeak n + 1) := by
  intro Q
  obtain ⟨hp2, hPK_Q, hDir⟩ := gridCompiler_pointwise_dir_bounds spec n hB1 hT1 hPk1
    hB hT hBpk hTpk hSpk hnPk
  have hSC := gridCompiler_stepCoeff_bound spec n hB1 hT1 hPk1 hSt1 hB hT hBst hTst hSst hp2 hPK_Q
  have hpow10 : ∀ {a b : ℕ}, a ≤ b → 10 ^ a ≤ 10 ^ b := fun h => Nat.pow_le_pow_right (by decide) h
  have h1Q : 1 ≤ Q := by dsimp only [Q]; exact Nat.le_add_left_of_le hPk1
  have hB'2 : B' ≤ B' ^ 2 := by nlinarith only [hB1]
  have hT'2 : T' ≤ T' ^ 2 := by nlinarith only [hT1]
  have hT23 : T' ^ 2 ≤ T' ^ 3 := by nlinarith only [hT1]
  have hBT_sq : B' * T' ≤ B' ^ 2 * T' ^ 2 := Nat.mul_le_mul hB'2 hT'2
  have hBsq_T3 : B' ^ 2 * T' ^ 2 ≤ B' ^ 2 * T' ^ 3 := Nat.mul_le_mul_left _ hT23
  have hWdir2 : (3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2) ^ 2 ≤ 10 ^ 8 * Q ^ 2 := by
    have hT_Q : spec.depthExpr.eval n ≤ Q := by
      have : spec.depthExpr.eval n ≤ B' * T' := by nlinarith only [hT, hB1]
      exact le_trans (le_trans this (le_trans hBT_sq hBsq_T3)) (Nat.le_add_right _ _)
    have hWdir : 3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2 ≤ 9504 * Q := by
      calc 3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2
          = 3 * spec.depthExpr.eval n + (gridDirPeak spec subPeak n + 2) + 1 := by ring
        _ ≤ 3 * Q + 9500 * Q + Q :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 hT_Q) hDir) h1Q
        _ = 9504 * Q := by ring
    have h9 : 9504 ^ 2 ≤ 10 ^ 8 := by
      calc 9504 ^ 2 ≤ (10 ^ 4) ^ 2 := Nat.pow_le_pow_left (by decide) 2
        _ = 10 ^ 8 := by rw [← pow_mul]
    have hsq : (9504 * Q) ^ 2 ≤ 10 ^ 8 * Q ^ 2 := by
      rw [mul_pow]; exact Nat.mul_le_mul_right _ h9
    exact le_trans (Nat.pow_le_pow_left hWdir 2) hsq
  let R := T' * B' * St' + B' ^ 7 * T' ^ 8 + Q ^ 2
  have h1Q2 : 1 ≤ Q ^ 2 := Nat.one_le_pow _ _ h1Q
  have h1R : 1 ≤ R := by dsimp only [R]; exact Nat.le_add_left_of_le h1Q2
  have h5n : 5 * n + 6 ≤ 5 * (R * Q ^ 2) := by
    have h1 : 5 * n + 6 ≤ 5 * Pk' := by nlinarith only [hnPk]
    have hQ2_ge : Q ≤ Q ^ 2 := by nlinarith only [h1Q]
    have h2 : Pk' ≤ Q ^ 2 := le_trans (by dsimp only [Q]; omega) hQ2_ge
    have h3 : Q ^ 2 ≤ R * Q ^ 2 := Nat.le_mul_of_pos_left _ h1R
    exact le_trans h1 (le_trans (Nat.mul_le_mul_left 5 h2) (Nat.mul_le_mul_left 5 h3))
  have hProd : gridStepCoeff spec subSteps subPeak n *
      (3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2) ^ 2 ≤ 10 ^ 23 * (R * Q ^ 2) := by
    have hpow_mul_assoc : ∀ a b r q : ℕ, (a * r) * (b * q) = (a * b) * (r * q) := fun _ _ _ _ => by ring
    have hm := Nat.mul_le_mul hSC hWdir2
    rw [hpow_mul_assoc, ← pow_add] at hm
    exact hm
  have hSp : 2 * (gridMinSpace spec subPeak n - 1) + 5 ≤ 5 * (gridMinSpace spec subPeak n + 1) := by omega
  have hFinMul : (5 * n + 6 + gridStepCoeff spec subSteps subPeak n *
      (3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2) ^ 2) *
      (2 * (gridMinSpace spec subPeak n - 1) + 5) ≤
      (10 ^ 23 + 5) * (R * Q ^ 2) * (5 * (gridMinSpace spec subPeak n + 1)) := by
    have hsum : 5 * n + 6 + gridStepCoeff spec subSteps subPeak n *
        (3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2) ^ 2 ≤
        (10 ^ 23 + 5) * (R * Q ^ 2) := by
      have ha := Nat.add_le_add h5n hProd
      have h5a : ∀ a x : ℕ, 5 * x + a * x = (a + 5) * x := fun _ _ => by ring
      rwa [h5a] at ha
    exact Nat.mul_le_mul hsum hSp
  refine ⟨hp2, hDir, ?_⟩
  unfold gridMinTime; dsimp only
  let S := R * Q ^ 2 * (gridMinSpace spec subPeak n + 1)
  have hC1 : 5 * (10 ^ 23 + 5) + 2 ≤ 10 ^ 24 := by
    have h27 : 27 ≤ 10 ^ 23 := le_trans (by decide : 27 ≤ 10 ^ 2) (hpow10 (by decide))
    calc 5 * (10 ^ 23 + 5) + 2 = 5 * 10 ^ 23 + 27 := by ring
      _ ≤ 5 * 10 ^ 23 + 10 ^ 23 := Nat.add_le_add_left h27 _
      _ = 6 * 10 ^ 23 := by ring
      _ ≤ 10 * 10 ^ 23 := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ 24 := by
        calc 10 * 10 ^ 23 = 10 ^ 1 * 10 ^ 23 := by simp
          _ = 10 ^ 24 := by rw [← pow_add]
  have h1All : 1 ≤ S := Nat.mul_pos (Nat.mul_pos h1R h1Q2) (by omega)
  have hFinS : (5 * n + 6 + gridStepCoeff spec subSteps subPeak n *
      (3 * spec.depthExpr.eval n + 1 + gridDirPeak spec subPeak n + 2) ^ 2) *
      (2 * (gridMinSpace spec subPeak n - 1) + 5) ≤ (5 * (10 ^ 23 + 5)) * S := by
    have hMul5 : ∀ c x y : ℕ, (c + 5) * x * (5 * y) = 5 * (c + 5) * (x * y) := fun _ _ _ => by ring
    exact le_trans hFinMul (le_of_eq (hMul5 _ _ _))
  have h2S : 2 ≤ 2 * S := by nlinarith only [h1All]
  have hSc : 5 * (10 ^ 23 + 5) * S + 2 * S ≤ 10 ^ 24 * S := by
    have hadd : ∀ a b x : ℕ, a * x + b * x = (a + b) * x := fun _ _ _ => by ring
    rw [hadd]
    exact Nat.mul_le_mul_right S hC1
  have hAssocS : 10 ^ 24 * S = 10 ^ 24 * (T' * B' * St' + B' ^ 7 * T' ^ 8 + Q ^ 2) * Q ^ 2 *
      (gridMinSpace spec subPeak n + 1) := by
    dsimp only [S, R]; simp only [mul_assoc]
  exact le_trans (Nat.add_le_add hFinS h2S) (le_trans hSc (le_of_eq hAssocS))

/-- Shared `UniformGridSpec` lift into polynomial-time, `O(log n)`-space, `O((log n)^k)`-round
`InClockedPublicCoinIP_Perfect`. -/
theorem uniformGridSpec_poly_logspace_ip (spec : UniformGridSpec) {L : Word → Bool}
    {gridOf : (x : Word) → AltGridMachine 1 (spec.sizeExpr.eval x.length)}
    {subSteps subPeak : ℕ → ℕ} (hValid : spec.Valid L gridOf subSteps subPeak)
    {k C_B D_B C_T C_T2 D_T2 C_sub D_sub : ℕ} (hCB : 1 ≤ C_B) (_hCT : 1 ≤ C_T)
    (hT_eval : ∀ n, spec.depthExpr.eval n ≤ C_T * (logLen n) ^ k)
    (hB_eval : ∀ n, spec.sizeExpr.eval n ≤ C_B * (n + 2) ^ D_B)
    (hB_pk : ∀ n, spec.sizeExpr.peakBound n ≤ C_B * (n + 2) ^ D_B)
    (hB_st : ∀ n, spec.sizeExpr.stepBound n ≤ C_B * (n + 2) ^ D_B)
    (hT_pk : ∀ n, spec.depthExpr.peakBound n ≤ C_T2 * (n + 2) ^ D_T2)
    (hT_st : ∀ n, spec.depthExpr.stepBound n ≤ C_T2 * (n + 2) ^ D_T2)
    (hSub_st : ∀ n, subSteps n ≤ C_sub * (n + 2) ^ D_sub)
    (hSub_pk : ∀ n, subPeak n ≤ C_sub * (n + 2) ^ D_sub) :
    ∃ cT dT cS cR cM dM cC : ℕ,
      InClockedPublicCoinIP_Perfect (fun n => cT * (n + 2) ^ dT) (fun n => cS * logLen n)
        (fun n => cR * (logLen n) ^ k) (fun n => cM * (n + 2) ^ dM) (fun n => cC * logLen n) L := by
  let D₀ := max D_B (max k (max D_T2 (max D_sub 2)))
  let C₀ := max (C_B + 1) (max (C_T + 1) (max (C_T2 + 1) (C_sub + 1)))
  let U : ℕ → ℕ := fun n => (C₀ + 2) * (n + 2) ^ D₀
  have hPow : ∀ {D n : ℕ}, D ≤ D₀ → (n + 2) ^ D ≤ (n + 2) ^ D₀ := fun h => Nat.pow_le_pow_right (by omega) h
  have hU_pt : ∀ n,
      1 ≤ U n ∧ spec.sizeExpr.eval n + 2 ≤ U n ∧ spec.depthExpr.eval n + 2 ≤ U n ∧
      spec.sizeExpr.peakBound n ≤ U n ∧ spec.depthExpr.peakBound n ≤ U n ∧ subPeak n ≤ U n ∧
      n + 2 ≤ U n ∧ spec.sizeExpr.stepBound n ≤ U n ∧ spec.depthExpr.stepBound n ≤ U n ∧ subSteps n ≤ U n := by
    intro n
    have h1D : 1 ≤ (n + 2) ^ D₀ := Nat.one_le_pow _ _ (by omega)
    have hn_le : n + 2 ≤ (n + 2) ^ D₀ := Nat.le_self_pow (by dsimp [D₀]; omega) _
    have hC02 : 2 ≤ C₀ := by dsimp [C₀]; omega
    have hBe : spec.sizeExpr.eval n ≤ C₀ * (n + 2) ^ D₀ :=
      le_trans (hB_eval n) (Nat.mul_le_mul (show C_B ≤ C₀ by dsimp [C₀]; omega) (hPow (le_max_left _ _)))
    have hTe : spec.depthExpr.eval n ≤ C₀ * (n + 2) ^ D₀ :=
      le_trans (hT_eval n) (Nat.mul_le_mul (show C_T ≤ C₀ by dsimp [C₀]; omega)
        (le_trans (Nat.pow_le_pow_left (logLen_le n) k) (hPow (le_trans (le_max_left _ _) (le_max_right _ _)))))
    have hD2 : D_T2 ≤ D₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hDs : D_sub ≤ D₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hBp := le_trans (hB_pk n) (Nat.mul_le_mul (show C_B ≤ C₀ + 2 by dsimp [C₀]; omega) (hPow (le_max_left _ _)))
    have hTp := le_trans (hT_pk n) (Nat.mul_le_mul (show C_T2 ≤ C₀ + 2 by dsimp [C₀]; omega) (hPow hD2))
    have hSp := le_trans (hSub_pk n) (Nat.mul_le_mul (show C_sub ≤ C₀ + 2 by dsimp [C₀]; omega) (hPow hDs))
    have hBs := le_trans (hB_st n) (Nat.mul_le_mul (show C_B ≤ C₀ + 2 by dsimp [C₀]; omega) (hPow (le_max_left _ _)))
    have hTs := le_trans (hT_st n) (Nat.mul_le_mul (show C_T2 ≤ C₀ + 2 by dsimp [C₀]; omega) (hPow hD2))
    have hSs := le_trans (hSub_st n) (Nat.mul_le_mul (show C_sub ≤ C₀ + 2 by dsimp [C₀]; omega) (hPow hDs))
    have hUdef : U n = C₀ * (n + 2) ^ D₀ + 2 * (n + 2) ^ D₀ := by dsimp [U]; ring
    have h1U : 1 ≤ U n := by nlinarith only [h1D, hC02, hUdef]
    have hnU : n + 2 ≤ U n := le_trans hn_le (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ C₀ + 2))
    refine ⟨h1U, by omega, by omega, hBp, hTp, hSp, hnU, hBs, hTs, hSs⟩
  let cChunk := 32 * (C₀ + 2) ^ 2 + 4 * D₀ + 3
  let cSpace := 19000 * (C₀ + 2) ^ 5 + 10 * D₀ + 3
  have hChunk_le : ∀ n, chunkBits ((compilerPrimeExpr spec).eval n) ≤ cChunk * logLen n := fun n => by
    obtain ⟨h1U, hB, hT, hBp, hTp, hSp, hnU, hBs, hTs, hSs⟩ := hU_pt n
    have hp := (gridCompiler_pointwise_bounds spec n h1U h1U h1U h1U hB hT hBp hTp hSp hnU hBs hTs hSs).1
    have hp_le : (compilerPrimeExpr spec).eval n ≤ (32 * (C₀ + 2) ^ 2 + 1) * (n + 2) ^ (2 * D₀) := by
      have hr : 32 * U n * U n = 32 * (C₀ + 2) ^ 2 * (n + 2) ^ (2 * D₀) := by
        dsimp [U]; rw [show 2 * D₀ = D₀ + D₀ by ring, pow_add]; ring
      nlinarith only [hp, hr, Nat.one_le_pow (2 * D₀) (n + 2) (by omega)]
    have hcl := clog2_poly_le_logLen (c := 32 * (C₀ + 2) ^ 2 + 1) (by omega) hp_le
    rw [show 2 * (2 * D₀) = 4 * D₀ by ring] at hcl
    have hl2 := logLen_ge_two n
    have hc2 : 2 ≤ cChunk := by dsimp [cChunk]; omega
    unfold chunkBits; refine max_le (by nlinarith only [hl2, hc2]) ?_
    have hm := Nat.mul_le_mul_right (logLen n) (show 32 * (C₀ + 2) ^ 2 + 1 + 4 * D₀ ≤
      32 * (C₀ + 2) ^ 2 + 4 * D₀ + 2 by omega)
    dsimp [cChunk]; nlinarith only [hcl, hm, hl2]
  have hSpace_le : ∀ n, gridMinSpace spec subPeak n ≤ cSpace * logLen n := fun n => by
    obtain ⟨h1U, hB, hT, hBp, hTp, hSp, hnU, hBs, hTs, hSs⟩ := hU_pt n
    have hDir := (gridCompiler_pointwise_bounds spec n h1U h1U h1U h1U hB hT hBp hTp hSp hnU hBs hTs hSs).2.1
    have hU5 : U n ≤ U n ^ 5 := Nat.le_self_pow (by decide) _
    have hU23 : U n ^ 2 * U n ^ 3 = (C₀ + 2) ^ 5 * (n + 2) ^ (5 * D₀) := by
      dsimp [U]; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
    have hd1 : gridDirPeak spec subPeak n + 1 ≤ (19000 * (C₀ + 2) ^ 5 + 1) * (n + 2) ^ (5 * D₀) := by
      nlinarith only [hDir, hU5, hU23, Nat.one_le_pow (5 * D₀) (n + 2) (by omega)]
    have hcl := clog2_poly_le_logLen (c := 19000 * (C₀ + 2) ^ 5 + 1) (by omega) hd1
    rw [show 2 * (5 * D₀) = 10 * D₀ by ring] at hcl
    have hl2 := logLen_ge_two n
    have hc2 : 2 ≤ cSpace := by dsimp [cSpace]; omega
    unfold gridMinSpace; refine max_le (by nlinarith only [hl2, hc2]) ?_
    have hm := Nat.mul_le_mul_right (logLen n) (show 19000 * (C₀ + 2) ^ 5 + 1 + 10 * D₀ ≤
      19000 * (C₀ + 2) ^ 5 + 10 * D₀ + 2 by omega)
    dsimp [cSpace]; nlinarith only [hcl, hm, hl2]
  have hTime_fin : ∀ n, gridMinTime spec subSteps subPeak n ≤
      (24 * 10 ^ 24 * (C₀ + 2) ^ 25 * (cSpace + 1)) * (n + 2) ^ (25 * D₀ + 1) := fun n => by
    obtain ⟨h1U, hB, hT, hBp, hTp, hSp, hnU, hBs, hTs, hSs⟩ := hU_pt n
    have hGt := (gridCompiler_pointwise_bounds spec n h1U h1U h1U h1U hB hT hBp hTp hSp hnU hBs hTs hSs).2.2
    have hU5 : U n ≤ U n ^ 5 := Nat.le_self_pow (by decide) _
    have hQ1_le : U n ^ 2 * U n ^ 3 + U n ≤ 2 * U n ^ 5 := by
      have hU23' : U n ^ 2 * U n ^ 3 = U n ^ 5 := by ring
      nlinarith only [hU5, hU23']
    have hQ2_le : (U n ^ 2 * U n ^ 3 + U n) ^ 2 ≤ 4 * U n ^ 10 :=
      le_trans (Nat.pow_le_pow_left hQ1_le 2) (le_of_eq (by ring))
    have hR_le : U n * U n * U n + U n ^ 7 * U n ^ 8 + (U n ^ 2 * U n ^ 3 + U n) ^ 2 ≤ 6 * U n ^ 15 := by
      have hU3 := Nat.pow_le_pow_right h1U (by decide : 3 ≤ 15)
      have hU10 := Nat.pow_le_pow_right h1U (by decide : 10 ≤ 15)
      have hr3 : U n * U n * U n = U n ^ 3 := by ring
      have hr15 : U n ^ 7 * U n ^ 8 = U n ^ 15 := by ring
      nlinarith only [hU3, hU10, hQ2_le, hr3, hr15]
    have hSp1 : gridMinSpace spec subPeak n + 1 ≤ (cSpace + 1) * (n + 2) := by
      have h1 := hSpace_le n; have h2 := logLen_le n; nlinarith only [h1, h2]
    have hU25 : U n ^ 15 * U n ^ 10 = (C₀ + 2) ^ 25 * (n + 2) ^ (25 * D₀) := by
      dsimp [U]; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
    have hRQ_le : 10 ^ 24 * (U n * U n * U n + U n ^ 7 * U n ^ 8 + (U n ^ 2 * U n ^ 3 + U n) ^ 2) *
        (U n ^ 2 * U n ^ 3 + U n) ^ 2 ≤ 24 * 10 ^ 24 * (C₀ + 2) ^ 25 * (n + 2) ^ (25 * D₀) := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (10 ^ 24) hR_le) hQ2_le
      exact le_trans hm (le_of_eq (by rw [show 10 ^ 24 * (6 * U n ^ 15) * (4 * U n ^ 10) =
        24 * 10 ^ 24 * (U n ^ 15 * U n ^ 10) by ring, hU25]; ring))
    have hrFin : 24 * 10 ^ 24 * (C₀ + 2) ^ 25 * (n + 2) ^ (25 * D₀) * ((cSpace + 1) * (n + 2)) =
        (24 * 10 ^ 24 * (C₀ + 2) ^ 25 * (cSpace + 1)) * (n + 2) ^ (25 * D₀ + 1) := by rw [pow_succ]; ring
    exact le_trans hGt (le_trans (Nat.mul_le_mul hRQ_le hSp1) (le_of_eq hrFin))
  have hR_fin : ∀ n, 3 * spec.depthExpr.eval n ≤ 3 * C_T * (logLen n) ^ k := fun n => by
    have := Nat.mul_le_mul_left 3 (hT_eval n); simpa [Nat.mul_assoc] using this
  have hbM_fin : ∀ n, (2 * (spec.sizeExpr.eval n - 1) + 1) * chunkBits ((compilerPrimeExpr spec).eval n) ≤
      2 * (C₀ + 2) * cChunk * (n + 2) ^ (D₀ + 1) := fun n => by
    have hC1 : 2 * (spec.sizeExpr.eval n - 1) + 1 ≤ 2 * U n := by have := (hU_pt n).2.1; omega
    have hCh := le_trans (hChunk_le n) (Nat.mul_le_mul_left _ (logLen_le n))
    exact le_trans (Nat.mul_le_mul hC1 hCh) (le_of_eq (by dsimp [U]; rw [pow_succ]; ring))
  exact ⟨_, 25 * D₀ + 1, cSpace, 3 * C_T, 2 * (C₀ + 2) * cChunk, D₀ + 1, cChunk,
    inClockedPublicCoinIP_Perfect_mono (compileGridToClockedIP_inClockedIP spec hValid)
      hTime_fin hSpace_le hR_fin hbM_fin hChunk_le⟩

/-- Canonical exponential `ParamExpr` factor `2 ^ (d * max 1 (sExpr.eval n))`. -/
def atispPowExpr (d : ℕ) (sExpr : ParamExpr) : ParamExpr :=
  .powE (.const 2) (.mul (.const d) (.maxE (.const 1) sExpr))

/-- Helper `atispPowExpr_bounds` for `ATISP` and `TapeATM` grid compilation. -/
theorem atispPowExpr_bounds {d : ℕ} (hd : 1 ≤ d) (sExpr : ParamExpr) (n : ℕ) :
    let e := atispPowExpr d sExpr; let powVal := 2 ^ (d * (sExpr.eval n + 1))
    e.eval n = 2 ^ (d * max 1 (sExpr.eval n)) ∧ e.eval n ≤ powVal ∧
    e.peakBound n ≤ sExpr.peakBound n + 4 * powVal + n + 20 ∧
    e.stepBound n ≤ sExpr.stepBound n + 500 * powVal ^ 2 := by
  intro e powVal
  have hmax : max 1 (sExpr.eval n) ≤ sExpr.eval n + 1 := max_le (by omega) (by omega)
  have hev : e.eval n ≤ powVal := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left d hmax)
  have h1p : 1 ≤ powVal := Nat.one_le_two_pow
  have hd_mul : d * (sExpr.eval n + 1) ≤ powVal := Nat.lt_two_pow_self.le
  have hdp_le : d * max 1 (sExpr.eval n) ≤ powVal := le_trans (Nat.mul_le_mul_left d hmax) hd_mul
  have hd_p : d ≤ powVal := le_trans (Nat.le_mul_of_pos_right d (by omega : 1 ≤ sExpr.eval n + 1)) hd_mul
  have hse_le : sExpr.eval n ≤ powVal := by
    have := Nat.le_mul_of_pos_left (sExpr.eval n + 1) hd; exact le_trans (by omega) hd_mul
  refine ⟨rfl, hev, ?_, ?_⟩
  · dsimp only [e, atispPowExpr, ParamExpr.peakBound, ParamExpr.eval]
    have hnd : max n d + 1 ≤ sExpr.peakBound n + 4 * powVal + n + 20 := by
      have : d + 1 ≤ sExpr.peakBound n + 4 * powVal + n + 20 := by nlinarith only [hd_p, h1p]
      omega
    have hdm : d * max 1 (sExpr.eval n) + 1 ≤ sExpr.peakBound n + 4 * powVal + n + 20 := by
      nlinarith only [hdp_le, h1p]
    have hmxp : max 1 (2 ^ (d * max 1 (sExpr.eval n))) ≤ powVal :=
      max_le h1p (by simpa [e, atispPowExpr, ParamExpr.eval] using hev)
    have hp2 : max 1 (2 ^ (d * max 1 (sExpr.eval n))) + 2 + d * max 1 (sExpr.eval n) + 1 ≤
        sExpr.peakBound n + 4 * powVal + n + 20 := by
      nlinarith only [hmxp, hdp_le, h1p]
    exact max_le (max_le (by omega) (max_le (max_le hnd (max_le (by omega) (by omega))) hdm)) hp2
  · dsimp only [e, atispPowExpr, ParamExpr.stepBound, ParamExpr.eval]
    have hmul1 : 22 * (d + 1) * (max 1 (sExpr.eval n) + 1) ≤ 88 * powVal := by
      have h12 : (d + 1) * (max 1 (sExpr.eval n) + 1) ≤ 2 * d * (2 * (sExpr.eval n + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith only [Nat.mul_le_mul_left 22 h12, hd_mul]
    have hmul2 : d * max 1 (sExpr.eval n) * (22 * (max 1 (2 ^ (d * max 1 (sExpr.eval n))) + 1) * 3 + 30) ≤
        200 * powVal ^ 2 := by
      have h1 : max 1 (2 ^ (d * max 1 (sExpr.eval n))) ≤ powVal := max_le h1p hev
      have h2 : 22 * (max 1 (2 ^ (d * max 1 (sExpr.eval n))) + 1) * 3 + 30 ≤ 200 * powVal := by nlinarith only [h1, h1p]
      exact le_trans (Nat.mul_le_mul hdp_le h2) (le_of_eq (by ring))
    have hp_sq : powVal ≤ powVal ^ 2 := by nlinarith only [h1p]
    have h1_sq : 1 ≤ powVal ^ 2 := Nat.one_le_pow _ _ h1p
    nlinarith only [hmul1, hmul2, hd_p, hse_le, hp_sq, h1_sq]

/-- Canonical grid-size `ParamExpr`: `C_M * ((n + 1) * (2 ^ (d * max 1 (sExpr.eval n))) ^ m)`. -/
def atispSizeExpr (C_M d m : ℕ) (sExpr : ParamExpr) : ParamExpr :=
  .mul (.const C_M) (.mul (.add .nVar (.const 1)) (.powE (atispPowExpr d sExpr) (.const m)))

/-- Helper `atispSizeExpr_bounds` for `ATISP` and `TapeATM` grid compilation. -/
theorem atispSizeExpr_bounds {C_M d m : ℕ} (hCM : 1 ≤ C_M) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (sExpr : ParamExpr) (n : ℕ) :
    let e := atispSizeExpr C_M d m sExpr; let D := m * d; let Pm := 2 ^ (D * (sExpr.eval n + 1))
    e.eval n = C_M * ((n + 1) * (2 ^ (d * max 1 (sExpr.eval n))) ^ m) ∧
    e.eval n ≤ C_M * (n + 2) * Pm ∧
    e.peakBound n ≤ 40 * (C_M + 2) * (m + 2) * (sExpr.peakBound n + (n + 2) * Pm) ∧
    e.stepBound n ≤
      1200 * (C_M + 2) * (m + 2) * (sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * D * (sExpr.eval n + 1))) := by
  intro e D Pm
  obtain ⟨he_eq, he_le, he_pk, he_st⟩ := atispPowExpr_bounds hd sExpr n
  set ePow := atispPowExpr d sExpr; set P := 2 ^ (d * (sExpr.eval n + 1))
  set pw := ParamExpr.powE ePow (.const m); set n1 := ParamExpr.add .nVar (.const 1)
  set inner := ParamExpr.mul n1 pw
  have h1P : 1 ≤ P := Nat.one_le_two_pow
  have hPm_eq : P ^ m = Pm := by dsimp [P, Pm, D]; rw [← pow_mul]; congr 1; ring
  have hPm2_eq : Pm ^ 2 = 2 ^ (2 * D * (sExpr.eval n + 1)) := by dsimp [Pm]; rw [← pow_mul]; congr 1; ring
  have h1Pm : 1 ≤ Pm := Nat.one_le_two_pow
  have hPPm : P ≤ Pm := by rw [← hPm_eq]; exact Nat.le_self_pow (by omega) P
  have hP2_Pm2 : P ^ 2 ≤ Pm ^ 2 := Nat.pow_le_pow_left hPPm 2
  have hpw_le : pw.eval n ≤ Pm := by
    dsimp [pw, ParamExpr.eval]; rw [← hPm_eq]; exact Nat.pow_le_pow_left he_le m
  have hn_le : n + 2 ≤ (n + 2) * Pm := Nat.le_mul_of_pos_right _ h1Pm
  have hPm_le : Pm ≤ (n + 2) * Pm := Nat.le_mul_of_pos_left _ (by omega)
  have hpw_pk : pw.peakBound n ≤ (m + 20) * (sExpr.peakBound n + (n + 2) * Pm) := by
    dsimp only [pw, ParamExpr.peakBound, ParamExpr.eval]
    have hE := sExpr.peakBound n + (n + 2) * Pm
    have h1E : 1 ≤ sExpr.peakBound n + (n + 2) * Pm := by nlinarith only [hPm_le, h1Pm]
    have hmx1 : max 1 (ePow.eval n ^ m) ≤ Pm := max_le h1Pm (by simpa [pw, ParamExpr.eval] using hpw_le)
    have hp1 : ePow.peakBound n ≤ (m + 20) * (sExpr.peakBound n + (n + 2) * Pm) := by
      have : ePow.peakBound n ≤ sExpr.peakBound n + 4 * Pm + n + 20 := by nlinarith only [he_pk, hPPm]
      nlinarith only [this, hn_le, hPm_le, h1E]
    have hp2 : max n m + 1 ≤ (m + 20) * (sExpr.peakBound n + (n + 2) * Pm) := by
      have hm1 : m + 1 ≤ (m + 20) * (sExpr.peakBound n + (n + 2) * Pm) := by nlinarith only [h1E]
      have hn1 : n + 1 ≤ (m + 20) * (sExpr.peakBound n + (n + 2) * Pm) := by nlinarith only [hn_le]
      omega
    have hp3 : max 1 (ePow.eval n ^ m) + ePow.eval n + m + 1 ≤
        (m + 20) * (sExpr.peakBound n + (n + 2) * Pm) := by
      have : ePow.eval n ≤ Pm := le_trans he_le hPPm
      nlinarith only [hmx1, this, hPm_le, h1E]
    exact max_le (max_le hp1 hp2) hp3
  have hn1_pk : n1.peakBound n ≤ 2 * (n + 2) := by
    dsimp [n1, ParamExpr.peakBound, ParamExpr.eval]; omega
  have hin_pk : inner.peakBound n ≤ (m + 25) * (sExpr.peakBound n + (n + 2) * Pm) := by
    dsimp only [inner, ParamExpr.peakBound]
    have h1E : 1 ≤ sExpr.peakBound n + (n + 2) * Pm := by nlinarith only [hPm_le, h1Pm]
    have hmul : n1.eval n * pw.eval n + 1 ≤ (n + 2) * Pm + 1 := by
      dsimp [n1, ParamExpr.eval]; nlinarith only [hpw_le]
    exact max_le (max_le (by nlinarith only [hn1_pk, hn_le]) (by nlinarith only [hpw_pk, h1E]))
      (by nlinarith only [hmul, h1E])
  have hn2_pos : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow 2 (n + 2) (by omega)
  have hn2_sq' : n + 2 ≤ (n + 2) ^ 2 := by
    calc n + 2 ≤ (n + 2) * (n + 2) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (n + 2) ^ 2 := by ring
  have hn2_sq : (n + 2) ≤ (n + 2) ^ 2 * Pm ^ 2 := by
    have h1 : 1 ≤ Pm ^ 2 := Nat.one_le_pow _ _ h1Pm
    nlinarith only [h1, hn2_sq']
  have h1S : 1 ≤ sExpr.stepBound n + (n + 2) ^ 2 * Pm ^ 2 := by
    have : 1 ≤ (n + 2) ^ 2 * Pm ^ 2 := Nat.mul_pos hn2_pos (Nat.one_le_pow _ _ h1Pm)
    omega
  have hpw_st : pw.stepBound n ≤ (500 * m + 600) * (sExpr.stepBound n + (n + 2) ^ 2 * Pm ^ 2) := by
    dsimp only [pw, ParamExpr.stepBound, ParamExpr.eval]
    have hmx1 : max 1 (ePow.eval n ^ m) ≤ Pm := max_le h1Pm (by simpa [pw, ParamExpr.eval] using hpw_le)
    have hmx1' : max 1 (ePow.eval n ^ m) + 1 ≤ 2 * Pm := by nlinarith only [hmx1, h1Pm]
    have he1' : ePow.eval n + 1 ≤ 2 * Pm := by have := le_trans he_le hPPm; nlinarith only [this, h1Pm]
    have h1 : (max 1 (ePow.eval n ^ m) + 1) * (ePow.eval n + 1) ≤ 4 * Pm ^ 2 := by
      have hm_le := Nat.mul_le_mul hmx1' he1'
      nlinarith only [hm_le]
    have h2 : m * (22 * (max 1 (ePow.eval n ^ m) + 1) * (ePow.eval n + 1) + 30) ≤
        120 * m * (sExpr.stepBound n + (n + 2) ^ 2 * Pm ^ 2) := by
      have hPm2 : Pm ^ 2 ≤ (n + 2) ^ 2 * Pm ^ 2 := Nat.le_mul_of_pos_left _ hn2_pos
      have hsub : 22 * (max 1 (ePow.eval n ^ m) + 1) * (ePow.eval n + 1) + 30 ≤
          120 * (sExpr.stepBound n + (n + 2) ^ 2 * Pm ^ 2) := by nlinarith only [h1, hPm2, h1S]
      exact le_trans (Nat.mul_le_mul_left m hsub) (le_of_eq (by ring))
    have hPm1 : Pm ≤ Pm ^ 2 := by nlinarith only [h1Pm]
    have he_st2 : ePow.stepBound n ≤ sExpr.stepBound n + 500 * (n + 2) ^ 2 * Pm ^ 2 := by
      have h500 : 500 * P ^ 2 ≤ 500 * (n + 2) ^ 2 * Pm ^ 2 := by nlinarith only [hP2_Pm2, hn2_pos]
      nlinarith only [he_st, h500]
    have hev2 : ePow.eval n ≤ Pm ^ 2 := le_trans (le_trans he_le hPPm) hPm1
    have hm2 : m + 1 ≤ 2 * m * (sExpr.stepBound n + (n + 2) ^ 2 * Pm ^ 2) := by nlinarith only [hm, h1S]
    have hPm2' : Pm ^ 2 ≤ sExpr.stepBound n + (n + 2) ^ 2 * Pm ^ 2 := by nlinarith only [hn2_pos]
    nlinarith only [he_st2, hm2, hev2, h2, hPm2', h1S]
  have hn1_st : n1.stepBound n ≤ 40 * (n + 2) ^ 2 := by
    dsimp [n1, ParamExpr.stepBound, ParamExpr.eval]
    have : 2 ≤ n + 2 := by omega
    nlinarith only [hn2_sq', hn2_pos, this]
  have hin_st : inner.stepBound n ≤ (500 * m + 800) * (sExpr.stepBound n + (n + 2) ^ 2 * Pm ^ 2) := by
    dsimp only [inner, ParamExpr.stepBound]
    have hmul : 22 * (n1.eval n + 1) * (pw.eval n + 1) ≤ 88 * (n + 2) ^ 2 * Pm ^ 2 := by
      have hn1e : n1.eval n + 1 ≤ 2 * (n + 2) := by dsimp [n1, ParamExpr.eval]; omega
      have hp1 : pw.eval n + 1 ≤ 2 * Pm := by nlinarith only [hpw_le, h1Pm]
      have hpm : Pm ≤ Pm ^ 2 := by nlinarith only [h1Pm]
      have hpr := Nat.mul_le_mul hn1e hp1
      nlinarith only [hpr, hn2_sq', hpm]
    have hPm2 : Pm ^ 2 ≤ (n + 2) ^ 2 * Pm ^ 2 := Nat.le_mul_of_pos_left _ hn2_pos
    have hn2' : 40 * (n + 2) ^ 2 ≤ 40 * (n + 2) ^ 2 * Pm ^ 2 := by
      have := Nat.one_le_pow 2 Pm h1Pm; nlinarith only [this]
    nlinarith only [hn1_st, hpw_st, hmul, hPm2, hn2', h1S]
  refine ⟨by dsimp only [e, atispSizeExpr, ParamExpr.eval]; rw [he_eq], ?_, ?_, ?_⟩
  · have hev : e.eval n = C_M * ((n + 1) * pw.eval n) := rfl
    rw [hev]
    have := Nat.mul_le_mul_left C_M (Nat.mul_le_mul (by omega : n + 1 ≤ n + 2) hpw_le)
    nlinarith only [this]
  · dsimp only [e, atispSizeExpr, ParamExpr.peakBound]
    change max (max (max n C_M + 1) (inner.peakBound n)) (C_M * inner.eval n + 1) ≤ _
    have hin_ev : inner.eval n ≤ (n + 2) * Pm := by
      change (n + 1) * pw.eval n ≤ _; exact Nat.mul_le_mul (by omega) hpw_le
    have h1E : 1 ≤ sExpr.peakBound n + (n + 2) * Pm := by nlinarith only [hPm_le, h1Pm]
    have hc1 : C_M + 1 ≤ 40 * (C_M + 2) * (m + 2) * (sExpr.peakBound n + (n + 2) * Pm) := by
      have hcm' : C_M + 1 ≤ 40 * (C_M + 2) * (m + 2) := by nlinarith only [hCM, hm]
      nlinarith only [hcm', h1E]
    have hn1 : n + 1 ≤ 40 * (C_M + 2) * (m + 2) * (sExpr.peakBound n + (n + 2) * Pm) := by
      have : 1 ≤ 40 * (C_M + 2) * (m + 2) := by nlinarith only [hCM, hm]
      nlinarith only [hn_le, this]
    have hm1 : max n C_M + 1 ≤ 40 * (C_M + 2) * (m + 2) * (sExpr.peakBound n + (n + 2) * Pm) := by
      have hmx : max n C_M + 1 ≤ max (n + 1) (C_M + 1) := by omega
      exact le_trans hmx (max_le hn1 hc1)
    have hpk1 : inner.peakBound n ≤ 40 * (C_M + 2) * (m + 2) * (sExpr.peakBound n + (n + 2) * Pm) := by
      have hc' : m + 25 ≤ 40 * (C_M + 2) * (m + 2) := by nlinarith only [hCM, hm]
      have hm' := Nat.mul_le_mul_right (sExpr.peakBound n + (n + 2) * Pm) hc'
      exact le_trans hin_pk (le_trans hm' (le_of_eq (by ring)))
    have hp2' : C_M * inner.eval n + 1 ≤ 40 * (C_M + 2) * (m + 2) * (sExpr.peakBound n + (n + 2) * Pm) := by
      have hcm'' : C_M + 1 ≤ 40 * (C_M + 2) * (m + 2) := by nlinarith only [hCM, hm]
      have hm1 : C_M * inner.eval n ≤ C_M * (sExpr.peakBound n + (n + 2) * Pm) :=
        Nat.mul_le_mul_left C_M (le_trans hin_ev (Nat.le_add_left _ _))
      have hm2 : C_M * inner.eval n + 1 ≤ (C_M + 1) * (sExpr.peakBound n + (n + 2) * Pm) := by
        nlinarith only [hm1, h1E]
      exact le_trans hm2 (Nat.mul_le_mul_right _ hcm'')
    exact max_le (max_le hm1 hpk1) hp2'
  · dsimp only [e, atispSizeExpr, ParamExpr.stepBound]
    change (C_M + 1) + inner.stepBound n + 22 * (C_M + 1) * (inner.eval n + 1) + 16 ≤ _
    rw [← hPm2_eq]
    have hin_ev : inner.eval n ≤ (n + 2) ^ 2 * Pm ^ 2 := by
      have hn1 : n + 1 ≤ (n + 2) ^ 2 := le_trans (by omega) hn2_sq'
      have hp1 : pw.eval n ≤ Pm ^ 2 := le_trans hpw_le (by nlinarith only [h1Pm])
      change (n + 1) * pw.eval n ≤ _; exact Nat.mul_le_mul hn1 hp1
    have h22 : 22 * (C_M + 1) * (inner.eval n + 1) ≤
        44 * (C_M + 2) * (sExpr.stepBound n + (n + 2) ^ 2 * Pm ^ 2) := by
      nlinarith only [hin_ev, h1S, hCM]
    have hcm1 : (C_M + 1) + 16 ≤ 20 * (C_M + 2) * (sExpr.stepBound n + (n + 2) ^ 2 * Pm ^ 2) := by
      nlinarith only [h1S, hCM]
    have hm2 : 500 * m + 800 ≤ 800 * (m + 2) := by omega
    have hin2 : inner.stepBound n ≤ 800 * (m + 2) * (sExpr.stepBound n + (n + 2) ^ 2 * Pm ^ 2) :=
      le_trans hin_st (Nat.mul_le_mul_right _ hm2)
    have hsum1 : 20 * (C_M + 2) + 44 * (C_M + 2) ≤ 64 * (C_M + 2) * (m + 2) := by nlinarith only [hm]
    have hsum2 : 800 * (m + 2) ≤ 800 * (C_M + 2) * (m + 2) := by nlinarith only [hCM, hm]
    nlinarith only [hcm1, h22, hin2, hsum1, hsum2]

/-- Upper bounds on `.mul (.const k) e` evaluation, peak, and step expressions. -/
theorem mulConstExpr_bounds (k : ℕ) (e : ParamExpr) (n : ℕ) :
    let m := ParamExpr.mul (.const k) e
    m.eval n = k * e.eval n ∧
    m.peakBound n ≤ (k + 4) * (e.peakBound n + e.eval n + n + 4) ∧
    m.stepBound n ≤ 30 * (k + 4) * (e.stepBound n + e.eval n + n + 4) := by
  intro m; refine ⟨rfl, ?_, ?_⟩
  · dsimp only [m, ParamExpr.peakBound, ParamExpr.eval]
    have h1 : 1 ≤ e.peakBound n + e.eval n + n + 4 := by omega
    have hk1 : k + 1 ≤ (k + 4) * (e.peakBound n + e.eval n + n + 4) := by nlinarith only [h1]
    have hn1 : n + 1 ≤ (k + 4) * (e.peakBound n + e.eval n + n + 4) := by nlinarith only [h1]
    have hm1 : max n k + 1 ≤ (k + 4) * (e.peakBound n + e.eval n + n + 4) :=
      le_trans (by omega : max n k + 1 ≤ max (n + 1) (k + 1)) (max_le hn1 hk1)
    have hpk1 : e.peakBound n ≤ (k + 4) * (e.peakBound n + e.eval n + n + 4) := by nlinarith only [h1]
    have hev1 : k * e.eval n + 1 ≤ (k + 4) * (e.peakBound n + e.eval n + n + 4) := by nlinarith only [h1]
    exact max_le (max_le hm1 hpk1) hev1
  · dsimp only [m, ParamExpr.stepBound, ParamExpr.eval]
    have h1 : 1 ≤ e.stepBound n + e.eval n + n + 4 := by omega
    have hk1 : (k + 1) + 16 ≤ 18 * (k + 4) * (e.stepBound n + e.eval n + n + 4) := by nlinarith only [h1]
    have hst : e.stepBound n ≤ (k + 4) * (e.stepBound n + e.eval n + n + 4) := by nlinarith only [h1]
    have hmul : 22 * (k + 1) * (e.eval n + 1) ≤ 11 * (k + 4) * (e.stepBound n + e.eval n + n + 4) * 2 := by
      have : 22 * (k + 1) * (e.eval n + 1) ≤ 22 * (k + 4) * (e.stepBound n + e.eval n + n + 4) := by
        have ha : e.eval n + 1 ≤ e.stepBound n + e.eval n + n + 4 := by omega
        nlinarith only [ha, h1]
      nlinarith only [this]
    have hsum : (k + 1) + e.stepBound n + 22 * (k + 1) * (e.eval n + 1) + 16 ≤
        41 * (k + 4) * (e.stepBound n + e.eval n + n + 4) := by
      nlinarith only [hk1, hst, hmul]
    nlinarith only [hsum]

/-- Helper 1 for `uniformGridSpec_atisp_ip`: pointwise bounds on `B'`, `T'`, `Pk'`, `St'`, and `Q`. -/
theorem atisp_pointwise_caps (spec : UniformGridSpec) {subSteps subPeak : ℕ → ℕ}
    (tExpr sExpr : ParamExpr) {C_0 D_exp D_T : ℕ}
    (hC0 : 1 ≤ C_0) (_hDe : 1 ≤ D_exp) (hDT : 1 ≤ D_T)
    (hT_ev : ∀ n, spec.depthExpr.eval n ≤ D_T * (tExpr.eval n + 1))
    (hT_pk : ∀ n, spec.depthExpr.peakBound n ≤ D_T * (tExpr.peakBound n + tExpr.eval n + n + 4))
    (hT_st : ∀ n, spec.depthExpr.stepBound n ≤ D_T * (tExpr.stepBound n + tExpr.eval n + n + 4))
    (hB_ev : ∀ n, spec.sizeExpr.eval n ≤ C_0 * (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)))
    (hB_pk : ∀ n, spec.sizeExpr.peakBound n ≤
      C_0 * (sExpr.peakBound n + (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1))))
    (hB_st : ∀ n, spec.sizeExpr.stepBound n ≤
      C_0 * (sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))))
    (hSub_pk : ∀ n, subPeak n ≤ C_0 * (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)))
    (hSub_st : ∀ n, subSteps n ≤ C_0 * (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) (n : ℕ) :
    let M₀ := max (C_0 + 2) (D_T + 2); let E := tExpr.peakBound n + sExpr.peakBound n + 2
    let E_tot := tExpr.stepBound n + sExpr.stepBound n + E; let P := 2 ^ (D_exp * (sExpr.eval n + 1))
    let B' := 2 * M₀ * (n + 2) * P; let T' := 4 * M₀ * (tExpr.eval n + 1)
    let Pk' := 4 * M₀ * E * (n + 2) * (tExpr.eval n + 1) * P
    let St' := 4 * M₀ * E_tot * (n + 2) ^ 2 * (tExpr.eval n + 1) * P ^ 2
    1 ≤ B' ∧ 1 ≤ T' ∧ 1 ≤ Pk' ∧ 1 ≤ St' ∧
    spec.sizeExpr.eval n + 2 ≤ B' ∧ spec.depthExpr.eval n + 2 ≤ T' ∧
    spec.sizeExpr.peakBound n ≤ Pk' ∧ spec.depthExpr.peakBound n ≤ Pk' ∧
    subPeak n ≤ Pk' ∧ n + 2 ≤ Pk' ∧
    spec.sizeExpr.stepBound n ≤ St' ∧ spec.depthExpr.stepBound n ≤ St' ∧ subSteps n ≤ St' ∧
    B' ^ 2 * T' ^ 3 + Pk' ≤ 260 * M₀ ^ 5 * E * (n + 2) ^ 2 * (tExpr.eval n + 1) ^ 3 * P ^ 2 := by
  intro M₀ E E_tot P B' T' Pk' St'
  have hM3 : 3 ≤ M₀ := by dsimp [M₀]; omega
  have hC0M : C_0 ≤ M₀ := by dsimp [M₀]; omega
  have hDTM : D_T ≤ M₀ := by dsimp [M₀]; omega
  have h1E : 1 ≤ E := by dsimp [E]; omega
  have hE_Et : E ≤ E_tot := by dsimp [E_tot]; omega
  have h1Et : 1 ≤ E_tot := by omega
  have h1N : 1 ≤ n + 2 := by omega
  have h1T : 1 ≤ tExpr.eval n + 1 := by omega
  have h1P : 1 ≤ P := Nat.one_le_two_pow
  have h1P2 : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ h1P
  have h1N2 : 1 ≤ (n + 2) ^ 2 := by nlinarith only [h1N]
  have hN_N2 : n + 2 ≤ (n + 2) ^ 2 := by nlinarith only [h1N]
  have hP2_eq : P ^ 2 = 2 ^ (2 * D_exp * (sExpr.eval n + 1)) := by dsimp [P]; rw [← pow_mul]; congr 1; ring
  have hB1 : 1 ≤ B' := Nat.mul_pos (Nat.mul_pos (by omega) h1N) h1P
  have hT1 : 1 ≤ T' := Nat.mul_pos (by omega) h1T
  have hPk1 : 1 ≤ Pk' := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) h1E) h1N) h1T) h1P
  have hSt1 : 1 ≤ St' := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) h1Et) h1N2) h1T) h1P2
  have hBe : spec.sizeExpr.eval n + 2 ≤ B' := by
    have h1 := le_trans (hB_ev n) (Nat.mul_le_mul_right P (Nat.mul_le_mul_right (n + 2) hC0M))
    have h2 : 2 ≤ M₀ * (n + 2) * P := by nlinarith only [Nat.mul_pos h1N h1P, hM3]
    dsimp only [B']; nlinarith only [h1, h2]
  have hTe : spec.depthExpr.eval n + 2 ≤ T' := by
    have h1 := le_trans (hT_ev n) (Nat.mul_le_mul_right (tExpr.eval n + 1) hDTM)
    have h2 : 2 ≤ M₀ * (tExpr.eval n + 1) := by nlinarith only [h1T, hM3]
    dsimp only [T']; nlinarith only [h1, h2]
  have hprod4 : ∀ {x A B C D : ℕ}, 1 ≤ A → 1 ≤ B → 1 ≤ C → 1 ≤ D →
      (x ≤ A → x ≤ A * B * C * D) ∧ (x ≤ B → x ≤ A * B * C * D) ∧
      (x ≤ C → x ≤ A * B * C * D) ∧ (x * D ≤ B * D → x * D ≤ A * B * C * D) := by
    intro x A B C D hA hB hC hD
    refine ⟨fun hx => le_trans hx (Nat.le_mul_of_pos_right _ hD |>.trans'
        (Nat.le_mul_of_pos_right _ hC |>.trans' (Nat.le_mul_of_pos_right A hB))),
      fun hx => le_trans hx (Nat.le_mul_of_pos_right _ hD |>.trans'
        (Nat.le_mul_of_pos_right _ hC |>.trans' (Nat.le_mul_of_pos_left B hA))),
      fun hx => le_trans hx (Nat.le_mul_of_pos_right _ hD |>.trans'
        (Nat.le_mul_of_pos_left C (Nat.mul_pos hA hB))),
      fun hx => le_trans hx (Nat.mul_le_mul_right D
        (Nat.le_mul_of_pos_right _ hC |>.trans' (Nat.le_mul_of_pos_left B hA)))⟩
  have hp4 := fun x => hprod4 (x := x) h1E h1N h1T h1P
  have hE_p := (hp4 E).1 le_rfl
  have hNP_p := (hp4 (n + 2)).2.2.2 le_rfl
  have hN_p := (hp4 (n + 2)).2.1 le_rfl
  have hT_p := (hp4 (tExpr.eval n + 1)).2.2.1 le_rfl
  have h2E : 2 ≤ E := by dsimp [E]; omega
  have h2Z_p : 2 ≤ E * (n + 2) * (tExpr.eval n + 1) * P := le_trans h2E hE_p
  have hBp : spec.sizeExpr.peakBound n ≤ Pk' := by
    have hsp : sExpr.peakBound n ≤ E := by dsimp [E]; omega
    have hE_sum : sExpr.peakBound n + (n + 2) * P ≤ 4 * (E * (n + 2) * (tExpr.eval n + 1) * P) := by omega
    exact le_trans (hB_pk n) (le_trans (Nat.mul_le_mul hC0M hE_sum) (le_of_eq (by dsimp [Pk']; ring)))
  have hTp : spec.depthExpr.peakBound n ≤ Pk' := by
    have htp : tExpr.peakBound n ≤ E := by dsimp [E]; omega
    have hE_sum : tExpr.peakBound n + tExpr.eval n + n + 4 ≤
        4 * (E * (n + 2) * (tExpr.eval n + 1) * P) := by omega
    exact le_trans (hT_pk n) (le_trans (Nat.mul_le_mul hDTM hE_sum) (le_of_eq (by dsimp [Pk']; ring)))
  have hSp : subPeak n ≤ Pk' := by
    have h1 : C_0 * ((n + 2) * P) ≤ M₀ * (E * (n + 2) * (tExpr.eval n + 1) * P) :=
      Nat.mul_le_mul hC0M hNP_p
    have h2 : M₀ * (E * (n + 2) * (tExpr.eval n + 1) * P) ≤ Pk' := by
      dsimp [Pk']
      rw [show 4 * M₀ * E * (n + 2) * (tExpr.eval n + 1) * P =
        4 * (M₀ * (E * (n + 2) * (tExpr.eval n + 1) * P)) by ring]
      exact Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans (by simpa [mul_assoc] using hSub_pk n) (le_trans h1 h2)
  have hnPk : n + 2 ≤ Pk' := by
    have h1 : n + 2 ≤ M₀ * (E * (n + 2) * (tExpr.eval n + 1) * P) := by
      simpa using Nat.mul_le_mul (by omega : 1 ≤ M₀) hN_p
    dsimp [Pk']; nlinarith only [h1]
  have hs4 := fun x => hprod4 (x := x) h1Et h1N2 h1T h1P2
  have hEt_st := (hs4 E_tot).1 le_rfl
  have hNP_st := (hs4 ((n + 2) ^ 2)).2.2.2 le_rfl
  have hT_st_e := (hs4 (tExpr.eval n + 1)).2.2.1 le_rfl
  have hN_st_e := (hs4 (n + 2)).2.1 hN_N2
  have h2Z_st : 2 ≤ E_tot * (n + 2) ^ 2 * (tExpr.eval n + 1) * P ^ 2 :=
    le_trans (by dsimp [E_tot, E]; omega) hEt_st
  have hBs : spec.sizeExpr.stepBound n ≤ St' := by
    have h1 := hB_st n; rw [← hP2_eq] at h1
    have hse : sExpr.stepBound n ≤ E_tot := by dsimp [E_tot]; omega
    have hE_sum : sExpr.stepBound n + (n + 2) ^ 2 * P ^ 2 ≤
        4 * (E_tot * (n + 2) ^ 2 * (tExpr.eval n + 1) * P ^ 2) := by omega
    exact le_trans h1 (le_trans (Nat.mul_le_mul hC0M hE_sum) (le_of_eq (by dsimp [St']; ring)))
  have hTs : spec.depthExpr.stepBound n ≤ St' := by
    have hte : tExpr.stepBound n ≤ E_tot := by dsimp [E_tot]; omega
    have hE_sum : tExpr.stepBound n + tExpr.eval n + n + 4 ≤
        4 * (E_tot * (n + 2) ^ 2 * (tExpr.eval n + 1) * P ^ 2) := by omega
    exact le_trans (hT_st n) (le_trans (Nat.mul_le_mul hDTM hE_sum) (le_of_eq (by dsimp [St']; ring)))
  have hSs : subSteps n ≤ St' := by
    have h1 : subSteps n ≤ M₀ * (E_tot * (n + 2) ^ 2 * (tExpr.eval n + 1) * P ^ 2) :=
      le_trans (by simpa [hP2_eq, mul_assoc] using hSub_st n) (Nat.mul_le_mul hC0M hNP_st)
    dsimp [St']; nlinarith only [h1]
  have hBT3_E : B' ^ 2 * T' ^ 3 ≤ 256 * M₀ ^ 5 * E * (n + 2) ^ 2 * (tExpr.eval n + 1) ^ 3 * P ^ 2 := by
    rw [show B' ^ 2 * T' ^ 3 =
      256 * M₀ ^ 5 * (n + 2) ^ 2 * (tExpr.eval n + 1) ^ 3 * P ^ 2 by dsimp [B', T']; ring]
    have hmul := Nat.mul_le_mul_right ((n + 2) ^ 2 * (tExpr.eval n + 1) ^ 3 * P ^ 2)
      (Nat.mul_le_mul_left (256 * M₀ ^ 5) h1E)
    exact le_trans (le_of_eq (by ring)) (le_trans hmul (le_of_eq (by ring)))
  have hPk_E : Pk' ≤ 4 * M₀ ^ 5 * E * (n + 2) ^ 2 * (tExpr.eval n + 1) ^ 3 * P ^ 2 :=
    le_trans (le_of_eq rfl) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.le_self_pow (by decide) _)))
      hN_N2) (Nat.le_self_pow (by decide) _)) (by nlinarith only [h1P]))
  exact ⟨hB1, hT1, hPk1, hSt1, hBe, hTe, hBp, hTp, hSp, hnPk, hBs, hTs, hSs, by nlinarith only [hBT3_E, hPk_E]⟩

/-- Helper 2 for `uniformGridSpec_atisp_ip`: chunk-bit and `gridMinSpace` bounds. -/
theorem atisp_space_chunk_bounds (spec : UniformGridSpec) {subSteps subPeak : ℕ → ℕ}
    (tExpr sExpr : ParamExpr) {C_0 D_exp D_T : ℕ}
    (hC0 : 1 ≤ C_0) (hDe : 1 ≤ D_exp) (hDT : 1 ≤ D_T)
    (hT_ev : ∀ n, spec.depthExpr.eval n ≤ D_T * (tExpr.eval n + 1))
    (hT_pk : ∀ n, spec.depthExpr.peakBound n ≤ D_T * (tExpr.peakBound n + tExpr.eval n + n + 4))
    (hT_st : ∀ n, spec.depthExpr.stepBound n ≤ D_T * (tExpr.stepBound n + tExpr.eval n + n + 4))
    (hB_ev : ∀ n, spec.sizeExpr.eval n ≤ C_0 * (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)))
    (hB_pk : ∀ n, spec.sizeExpr.peakBound n ≤
      C_0 * (sExpr.peakBound n + (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1))))
    (hB_st : ∀ n, spec.sizeExpr.stepBound n ≤
      C_0 * (sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))))
    (hSub_pk : ∀ n, subPeak n ≤ C_0 * (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)))
    (hSub_st : ∀ n, subSteps n ≤ C_0 * (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) :
    let M₀ := max (C_0 + 2) (D_T + 2); let C_ch := 256 * M₀ ^ 2 + D_exp + 10; let C_sp := 9500 * 260 * M₀ ^ 5
    (∀ n, chunkBits ((compilerPrimeExpr spec).eval n) ≤
      C_ch * (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) + Nat.clog 2 (n + 2) + 1)) ∧
    (∀ n, gridMinSpace spec subPeak n ≤
      (2 * C_sp + 4 * D_exp + 20) * (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) +
        Nat.clog 2 (tExpr.peakBound n + sExpr.peakBound n + 2) + Nat.clog 2 (n + 2) + 1)) := by
  intro M₀ C_ch C_sp; refine ⟨fun n => ?_, fun n => ?_⟩
  · obtain ⟨hB1, hT1, hPk1, hSt1, hBe, hTe, hBp, hTp, hSp, hnPk, hBs, hTs, hSs, _⟩ :=
      atisp_pointwise_caps spec tExpr sExpr hC0 hDe hDT hT_ev hT_pk hT_st hB_ev hB_pk hB_st hSub_pk hSub_st n
    have hp := (gridCompiler_pointwise_bounds spec n hB1 hT1 hPk1 hSt1 hBe hTe hBp hTp hSp hnPk hBs hTs hSs).1
    have hp_le : (compilerPrimeExpr spec).eval n ≤
        256 * M₀ ^ 2 * (n + 2) * (tExpr.eval n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)) := by
      have hr : 32 * (2 * M₀ * (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1))) * (4 * M₀ * (tExpr.eval n + 1)) =
          256 * M₀ ^ 2 * (n + 2) * (tExpr.eval n + 1) * 2 ^ (D_exp * (sExpr.eval n + 1)) := by ring
      rw [hr] at hp; have := Nat.mul_le_mul_right (2 ^ (D_exp * (sExpr.eval n + 1)))
        (Nat.mul_le_mul_left (256 * M₀ ^ 2 * (n + 2)) (show tExpr.eval n + 1 ≤ tExpr.eval n + 2 by omega)); omega
    have hcl := clog_two_mono hp_le
    have h1 := clog_two_mul_le (256 * M₀ ^ 2 * (n + 2) * (tExpr.eval n + 2)) (2 ^ (D_exp * (sExpr.eval n + 1)))
    have h2 := clog_two_mul_le (256 * M₀ ^ 2 * (n + 2)) (tExpr.eval n + 2)
    have h3 := clog_two_mul_le (256 * M₀ ^ 2) (n + 2)
    have h4 := clog_two_le_self (256 * M₀ ^ 2); have h5 := clog2_two_pow (D_exp * (sExpr.eval n + 1))
    have hs_pos : 1 ≤ sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) + Nat.clog 2 (n + 2) + 1 := by omega
    have hse := Nat.le_mul_of_pos_left (sExpr.eval n) hDe
    have hds : D_exp * (sExpr.eval n + 1) = D_exp * sExpr.eval n + D_exp := by ring
    unfold chunkBits; have hM1 : 1 ≤ M₀ ^ 2 := Nat.one_le_pow _ _ (by dsimp [M₀]; omega)
    refine max_le (by dsimp [C_ch]; nlinarith only [hs_pos, hM1]) ?_
    dsimp [C_ch]; nlinarith only [hcl, h1, h2, h3, h4, h5, hds, hse, hs_pos]
  · obtain ⟨hB1, hT1, hPk1, hSt1, hBe, hTe, hBp, hTp, hSp, hnPk, hBs, hTs, hSs, hQ⟩ :=
      atisp_pointwise_caps spec tExpr sExpr hC0 hDe hDT hT_ev hT_pk hT_st hB_ev hB_pk hB_st hSub_pk hSub_st n
    have hDir := (gridCompiler_pointwise_bounds spec n hB1 hT1 hPk1 hSt1 hBe hTe hBp hTp hSp hnPk hBs hTs hSs).2.1
    let E := tExpr.peakBound n + sExpr.peakBound n + 2; let P := 2 ^ (D_exp * (sExpr.eval n + 1))
    have hd1 : gridDirPeak spec subPeak n + 1 ≤ (C_sp * E * (n + 2) ^ 2 * (tExpr.eval n + 2) ^ 3) * (P ^ 2) := by
      have hm := Nat.mul_le_mul_left 9500 hQ
      rw [show 9500 * (260 * M₀ ^ 5 * E * (n + 2) ^ 2 * (tExpr.eval n + 1) ^ 3 * P ^ 2) =
        C_sp * E * (n + 2) ^ 2 * (tExpr.eval n + 1) ^ 3 * P ^ 2 by dsimp [C_sp]; ring] at hm
      have hle := Nat.mul_le_mul_right (P ^ 2) (Nat.mul_le_mul_left (C_sp * E * (n + 2) ^ 2)
        (Nat.pow_le_pow_left (show tExpr.eval n + 1 ≤ tExpr.eval n + 2 by omega) 3))
      have h1 := le_trans hDir (le_trans hm hle); omega
    have hcl := clog_two_mono hd1
    have h1 := clog_two_mul_le (C_sp * E * (n + 2) ^ 2 * (tExpr.eval n + 2) ^ 3) (P ^ 2)
    have h2 := clog_two_mul_le (C_sp * E * (n + 2) ^ 2) ((tExpr.eval n + 2) ^ 3)
    have h3 := clog_two_mul_le (C_sp * E) ((n + 2) ^ 2)
    have h4 := clog_two_mul_le C_sp E; have h5 := clog_two_le_self C_sp
    have h6 : Nat.clog 2 (P ^ 2) = 2 * D_exp * (sExpr.eval n + 1) := by
      rw [show P ^ 2 = 2 ^ (2 * D_exp * (sExpr.eval n + 1)) by dsimp [P]; rw [← pow_mul]; congr 1; ring]
      exact clog2_two_pow _
    have h7 := clog_two_pow_le (tExpr.eval n + 2) 3; have h8 := clog_two_pow_le (n + 2) 2
    have hs_pos : 1 ≤ sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) + Nat.clog 2 E + Nat.clog 2 (n + 2) + 1 := by omega
    have hse := Nat.le_mul_of_pos_left (sExpr.eval n) hDe
    have hds : 2 * D_exp * (sExpr.eval n + 1) = 2 * D_exp * sExpr.eval n + 2 * D_exp := by ring
    unfold gridMinSpace; refine max_le ?_ ?_
    · have hM1 : 1 ≤ M₀ ^ 5 := Nat.one_le_pow _ _ (by dsimp [M₀]; omega)
      dsimp [C_sp]; nlinarith only [hM1, hs_pos]
    · dsimp only [E] at hcl h1 h2 h3 h4 ⊢; nlinarith only [hcl, h1, h2, h3, h4, h5, h6, h7, h8, hds, hse, hs_pos]

/-- Pure `ℕ`-variable helper for `uniformGridSpec_atisp_ip` (zero `ParamExpr` / nested `let` unfolding). -/
theorem atisp_time_bound_core (gT gS sE E E_st n2 t1 P D_exp M₀ : ℕ)
    (h1E : 2 ≤ E) (h1N : 1 ≤ n2) (h1T : 1 ≤ t1) (h1P : 1 ≤ P)
    (hM3 : 3 ≤ M₀) (hsP : sE ≤ P) (hP12 : P ^ 12 ≤ 2 ^ (14 * D_exp * (sE + 1)))
    (hGt : gT ≤ 10 ^ 24 *
        ((4 * M₀ * t1) * (2 * M₀ * n2 * P) * (4 * M₀ * (E_st + E) * n2 ^ 2 * t1 * P ^ 2) +
          (2 * M₀ * n2 * P) ^ 7 * (4 * M₀ * t1) ^ 8 +
          ((2 * M₀ * n2 * P) ^ 2 * (4 * M₀ * t1) ^ 3 + 4 * M₀ * E * n2 * t1 * P) ^ 2) *
        ((2 * M₀ * n2 * P) ^ 2 * (4 * M₀ * t1) ^ 3 + 4 * M₀ * E * n2 * t1 * P) ^ 2 * (gS + 1))
    (hQ : (2 * M₀ * n2 * P) ^ 2 * (4 * M₀ * t1) ^ 3 + 4 * M₀ * E * n2 * t1 * P ≤
      260 * M₀ ^ 5 * E * n2 ^ 2 * t1 ^ 3 * P ^ 2)
    (hSpB : gS ≤ (2 * (9500 * 260 * M₀ ^ 5) + 4 * D_exp + 20) *
      (sE + Nat.clog 2 (t1 + 1) + Nat.clog 2 E + Nat.clog 2 n2 + 1)) :
    gT ≤ (10 ^ 40 * M₀ ^ 25 * (2 * (9500 * 260 * M₀ ^ 5) + 4 * D_exp + 22)) *
      (E_st + E) ^ 5 * n2 ^ 13 * t1 ^ 16 * 2 ^ (14 * D_exp * (sE + 1)) := by
  let E_tot := E_st + E
  have hE_Et : E ≤ E_tot := Nat.le_add_left E E_st
  have h1Et : 1 ≤ E_tot := le_trans (by omega : 1 ≤ E) hE_Et
  have hQ_et : (2 * M₀ * n2 * P) ^ 2 * (4 * M₀ * t1) ^ 3 + 4 * M₀ * E * n2 * t1 * P ≤
      260 * M₀ ^ 5 * E_tot * n2 ^ 2 * t1 ^ 3 * P ^ 2 := by
    have hmul := Nat.mul_le_mul_right (n2 ^ 2 * t1 ^ 3 * P ^ 2) (Nat.mul_le_mul_left (260 * M₀ ^ 5) hE_Et)
    exact le_trans hQ (le_trans (le_of_eq (by ring)) (le_trans hmul (le_of_eq (by ring))))
  have hQ2 : ((2 * M₀ * n2 * P) ^ 2 * (4 * M₀ * t1) ^ 3 + 4 * M₀ * E * n2 * t1 * P) ^ 2 ≤
      260 ^ 2 * M₀ ^ 10 * E_tot ^ 2 * n2 ^ 4 * t1 ^ 6 * P ^ 4 :=
    le_trans (Nat.pow_le_pow_left hQ_et 2) (le_of_eq (by ring))
  have hU47 : E_tot ^ 2 * n2 ^ 4 * t1 ^ 6 * P ^ 4 ≤ E_tot ^ 2 * n2 ^ 7 * t1 ^ 8 * P ^ 7 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1N (by decide)))
      (Nat.pow_le_pow_right h1T (by decide))) (Nat.pow_le_pow_right h1P (by decide))
  have hTBSt_U : (4 * M₀ * t1) * (2 * M₀ * n2 * P) * (4 * M₀ * E_tot * n2 ^ 2 * t1 * P ^ 2) ≤
      32 * M₀ ^ 3 * (E_tot ^ 2 * n2 ^ 7 * t1 ^ 8 * P ^ 7) := by
    rw [show (4 * M₀ * t1) * (2 * M₀ * n2 * P) * (4 * M₀ * E_tot * n2 ^ 2 * t1 * P ^ 2) =
      32 * M₀ ^ 3 * (E_tot * n2 ^ 3 * t1 ^ 2 * P ^ 3) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.le_self_pow (by decide) _) (Nat.pow_le_pow_right h1N (by decide)))
      (Nat.pow_le_pow_right h1T (by decide))) (Nat.pow_le_pow_right h1P (by decide)))
  have hBT78_U : (2 * M₀ * n2 * P) ^ 7 * (4 * M₀ * t1) ^ 8 ≤
      2 ^ 23 * M₀ ^ 15 * (E_tot ^ 2 * n2 ^ 7 * t1 ^ 8 * P ^ 7) := by
    rw [show (2 * M₀ * n2 * P) ^ 7 * (4 * M₀ * t1) ^ 8 = 2 ^ 23 * M₀ ^ 15 * (n2 ^ 7 * t1 ^ 8 * P ^ 7) by ring]
    have h1 : n2 ^ 7 * t1 ^ 8 * P ^ 7 ≤ E_tot ^ 2 * (n2 ^ 7 * t1 ^ 8 * P ^ 7) :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow 2 E_tot h1Et)
    rw [show E_tot ^ 2 * n2 ^ 7 * t1 ^ 8 * P ^ 7 = E_tot ^ 2 * (n2 ^ 7 * t1 ^ 8 * P ^ 7) by ring]
    exact Nat.mul_le_mul_left _ h1
  have hR_U : (4 * M₀ * t1) * (2 * M₀ * n2 * P) * (4 * M₀ * E_tot * n2 ^ 2 * t1 * P ^ 2) +
        (2 * M₀ * n2 * P) ^ 7 * (4 * M₀ * t1) ^ 8 +
        ((2 * M₀ * n2 * P) ^ 2 * (4 * M₀ * t1) ^ 3 + 4 * M₀ * E * n2 * t1 * P) ^ 2 ≤
      10 ^ 7 * M₀ ^ 15 * (E_tot ^ 2 * n2 ^ 7 * t1 ^ 8 * P ^ 7) := by
    have hM3_15 := Nat.pow_le_pow_right (by omega : 1 ≤ M₀) (by decide : 3 ≤ 15)
    have hM10_15 := Nat.pow_le_pow_right (by omega : 1 ≤ M₀) (by decide : 10 ≤ 15)
    have hcoef : 32 + 2 ^ 23 + 260 ^ 2 ≤ 10 ^ 7 := by decide
    have hm1 : (4 * M₀ * t1) * (2 * M₀ * n2 * P) * (4 * M₀ * E_tot * n2 ^ 2 * t1 * P ^ 2) ≤
        32 * M₀ ^ 15 * (E_tot ^ 2 * n2 ^ 7 * t1 ^ 8 * P ^ 7) :=
      le_trans hTBSt_U
        (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hM3_15)) (le_of_eq (by ring)))
    have hm3 : ((2 * M₀ * n2 * P) ^ 2 * (4 * M₀ * t1) ^ 3 + 4 * M₀ * E * n2 * t1 * P) ^ 2 ≤
        260 ^ 2 * M₀ ^ 15 * (E_tot ^ 2 * n2 ^ 7 * t1 ^ 8 * P ^ 7) :=
      le_trans (le_trans hQ2 (le_trans (le_of_eq (by ring))
        (Nat.mul_le_mul_left (260 ^ 2 * M₀ ^ 10) hU47))) (le_trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left (260 ^ 2) hM10_15)) (le_of_eq (by ring)))
    have hsum := Nat.add_le_add (Nat.add_le_add hm1 hBT78_U) hm3
    have hmul := Nat.mul_le_mul_right (M₀ ^ 15 * (E_tot ^ 2 * n2 ^ 7 * t1 ^ 8 * P ^ 7)) hcoef
    exact le_trans hsum (le_trans (le_of_eq (by ring)) (le_trans hmul (le_of_eq (by ring))))
  have hSp1 : gS + 1 ≤ 6 * (2 * (9500 * 260 * M₀ ^ 5) + 4 * D_exp + 22) * (E_tot * n2 * t1 * P) := by
    have hcl_t : Nat.clog 2 (t1 + 1) ≤ 2 * t1 := le_trans (clog_two_le_self _) (by omega)
    have hcl_E : Nat.clog 2 E ≤ E_tot := le_trans (clog_two_le_self _) hE_Et
    have hcl_n : Nat.clog 2 n2 ≤ n2 := clog_two_le_self _
    have hW_p : P ≤ E_tot * n2 * t1 * P := le_trans (Nat.le_mul_of_pos_left P (Nat.mul_pos (Nat.mul_pos h1Et h1N) h1T))
      (le_of_eq (by ring))
    have hW_t : t1 ≤ E_tot * n2 * t1 * P := le_trans
      (Nat.le_mul_of_pos_left t1 (Nat.mul_pos (Nat.mul_pos h1Et h1N) h1P))
      (le_of_eq (by ring))
    have hW_E : E_tot ≤ E_tot * n2 * t1 * P := le_trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos h1N h1T) h1P))
      (le_of_eq (by ring))
    have hW_n : n2 ≤ E_tot * n2 * t1 * P := le_trans
      (Nat.le_mul_of_pos_left n2 (Nat.mul_pos (Nat.mul_pos h1Et h1T) h1P))
      (le_of_eq (by ring))
    have h1W : 1 ≤ 6 * (E_tot * n2 * t1 * P) := by
      nlinarith only [Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1Et h1N) h1T) h1P]
    have hSpW := le_trans hSpB (Nat.mul_le_mul_left _ (by omega : sE + Nat.clog 2 (t1 + 1) + Nat.clog 2 E +
      Nat.clog 2 n2 + 1 ≤ 6 * (E_tot * n2 * t1 * P)))
    nlinarith only [hSpW, h1W]
  have hMul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (10 ^ 24) hR_U) hQ2) hSp1
  rw [show (10 ^ 24 * (10 ^ 7 * M₀ ^ 15 * (E_tot ^ 2 * n2 ^ 7 * t1 ^ 8 * P ^ 7))) *
      (260 ^ 2 * M₀ ^ 10 * E_tot ^ 2 * n2 ^ 4 * t1 ^ 6 * P ^ 4) *
      (6 * (2 * (9500 * 260 * M₀ ^ 5) + 4 * D_exp + 22) * (E_tot * n2 * t1 * P)) =
    (10 ^ 24 * 10 ^ 7 * (260 ^ 2 * 6)) *
      (M₀ ^ 25 * (2 * (9500 * 260 * M₀ ^ 5) + 4 * D_exp + 22) * E_tot ^ 5 * n2 ^ 12 * t1 ^ 15 * P ^ 12) by ring] at hMul
  have hCoef : 10 ^ 24 * 10 ^ 7 * (260 ^ 2 * 6) ≤ 10 ^ 40 := by
    have h1 : 260 ^ 2 * 6 ≤ 10 ^ 6 := by decide
    have h2 : 10 ^ 24 * 10 ^ 7 * 10 ^ 6 ≤ 10 ^ 40 := by
      rw [show 10 ^ 24 * 10 ^ 7 * 10 ^ 6 = 10 ^ (24 + 7 + 6) by simp [pow_add]]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    exact le_trans (Nat.mul_le_mul_left _ h1) h2
  have hStep2 : gT ≤ (10 ^ 40 * M₀ ^ 25 * (2 * (9500 * 260 * M₀ ^ 5) + 4 * D_exp + 22)) *
      E_tot ^ 5 * n2 ^ 12 * t1 ^ 15 * P ^ 12 :=
    le_trans hGt (le_trans hMul (le_trans (Nat.mul_le_mul_right _ hCoef) (le_of_eq (by ring))))
  exact le_trans hStep2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right h1N (by decide))) (Nat.pow_le_pow_right h1T (by decide))) hP12)

/-- Shared `UniformGridSpec` lift into general `ATISP` `InClockedPublicCoinIP_Perfect`. -/
theorem uniformGridSpec_atisp_ip (spec : UniformGridSpec) {L : Word → Bool}
    {gridOf : (x : Word) → AltGridMachine 1 (spec.sizeExpr.eval x.length)}
    {subSteps subPeak : ℕ → ℕ} (hValid : spec.Valid L gridOf subSteps subPeak)
    (tExpr sExpr : ParamExpr) {C_0 D_exp D_T : ℕ}
    (hC0 : 1 ≤ C_0) (hDe : 1 ≤ D_exp) (hDT : 1 ≤ D_T)
    (hT_ev : ∀ n, spec.depthExpr.eval n ≤ D_T * (tExpr.eval n + 1))
    (hT_pk : ∀ n, spec.depthExpr.peakBound n ≤ D_T * (tExpr.peakBound n + tExpr.eval n + n + 4))
    (hT_st : ∀ n, spec.depthExpr.stepBound n ≤ D_T * (tExpr.stepBound n + tExpr.eval n + n + 4))
    (hB_ev : ∀ n, spec.sizeExpr.eval n ≤ C_0 * (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)))
    (hB_pk : ∀ n, spec.sizeExpr.peakBound n ≤
      C_0 * (sExpr.peakBound n + (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1))))
    (hB_st : ∀ n, spec.sizeExpr.stepBound n ≤
      C_0 * (sExpr.stepBound n + (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))))
    (hSub_pk : ∀ n, subPeak n ≤ C_0 * (n + 2) * 2 ^ (D_exp * (sExpr.eval n + 1)))
    (hSub_st : ∀ n, subSteps n ≤ C_0 * (n + 2) ^ 2 * 2 ^ (2 * D_exp * (sExpr.eval n + 1))) :
    ∃ c d : ℕ,
      InClockedPublicCoinIP_Perfect
        (fun n => c * (tExpr.stepBound n + sExpr.stepBound n + tExpr.peakBound n + sExpr.peakBound n + 2) ^ 5 *
          (n + 2) ^ 13 * (tExpr.eval n + 1) ^ 16 * 2 ^ (d * (sExpr.eval n + 1)))
        (fun n => c * (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) +
          Nat.clog 2 (tExpr.peakBound n + sExpr.peakBound n + 2) + Nat.clog 2 (n + 2) + 1))
        (fun n => c * (tExpr.eval n + 1))
        (fun n => c * (n + 2) * 2 ^ (d * (sExpr.eval n + 1)) *
          (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) + Nat.clog 2 (n + 2) + 1))
        (fun n => c * (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) + Nat.clog 2 (n + 2) + 1)) L := by
  let M₀ := max (C_0 + 2) (D_T + 2); let C_ch := 256 * M₀ ^ 2 + D_exp + 10
  let C_sp := 9500 * 260 * M₀ ^ 5; let C_tm := 10 ^ 40 * M₀ ^ 25 * (2 * C_sp + 4 * D_exp + 22)
  let C_fin := max C_tm (max (2 * C_sp + 4 * D_exp + 20) (max (3 * M₀) (max (6 * M₀ * C_ch) C_ch)))
  obtain ⟨hChunk_le, hSpace_le⟩ := atisp_space_chunk_bounds spec tExpr sExpr hC0 hDe hDT
    hT_ev hT_pk hT_st hB_ev hB_pk hB_st hSub_pk hSub_st
  have hT_fin : ∀ n, gridMinTime spec subSteps subPeak n ≤
      C_fin * (tExpr.stepBound n + sExpr.stepBound n + tExpr.peakBound n + sExpr.peakBound n + 2) ^ 5 *
        (n + 2) ^ 13 * (tExpr.eval n + 1) ^ 16 * 2 ^ (14 * D_exp * (sExpr.eval n + 1)) := fun n => by
    obtain ⟨hB1, hT1, hPk1, hSt1, hBe, hTe, hBp, hTp, hSp, hnPk, hBs, hTs, hSs, hQ⟩ :=
      atisp_pointwise_caps spec tExpr sExpr hC0 hDe hDT hT_ev hT_pk hT_st hB_ev hB_pk hB_st hSub_pk hSub_st n
    have hGt := (gridCompiler_pointwise_bounds spec n hB1 hT1 hPk1 hSt1 hBe hTe hBp hTp hSp hnPk hBs hTs hSs).2.2
    have hM3 : 3 ≤ M₀ := by dsimp [M₀]; omega
    have hsP : sExpr.eval n ≤ 2 ^ (D_exp * (sExpr.eval n + 1)) := by
      have := Nat.le_mul_of_pos_left (sExpr.eval n + 1) hDe; exact le_trans (by omega) Nat.lt_two_pow_self.le
    have hP12 : (2 ^ (D_exp * (sExpr.eval n + 1))) ^ 12 ≤ 2 ^ (14 * D_exp * (sExpr.eval n + 1)) := by
      rw [← pow_mul]
      have hexp : D_exp * (sExpr.eval n + 1) * 12 ≤ 14 * D_exp * (sExpr.eval n + 1) := by
        rw [show D_exp * (sExpr.eval n + 1) * 12 = 12 * (D_exp * (sExpr.eval n + 1)) by ring,
            show 14 * D_exp * (sExpr.eval n + 1) = 14 * (D_exp * (sExpr.eval n + 1)) by ring]
        exact Nat.mul_le_mul_right _ (by decide)
      exact Nat.pow_le_pow_right (by decide) hexp
    have hTime := atisp_time_bound_core (gridMinTime spec subSteps subPeak n) (gridMinSpace spec subPeak n)
      (sExpr.eval n) (tExpr.peakBound n + sExpr.peakBound n + 2) (tExpr.stepBound n + sExpr.stepBound n)
      (n + 2) (tExpr.eval n + 1) (2 ^ (D_exp * (sExpr.eval n + 1))) D_exp M₀
      (by omega) (by omega) (by omega) Nat.one_le_two_pow hM3 hsP hP12 hGt hQ (hSpace_le n)
    rw [show tExpr.stepBound n + sExpr.stepBound n + (tExpr.peakBound n + sExpr.peakBound n + 2) =
      tExpr.stepBound n + sExpr.stepBound n + tExpr.peakBound n + sExpr.peakBound n + 2 by ring] at hTime
    exact le_trans hTime (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (le_max_left _ _)))))
  have hS_fin : ∀ n, gridMinSpace spec subPeak n ≤ C_fin * (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) +
      Nat.clog 2 (tExpr.peakBound n + sExpr.peakBound n + 2) + Nat.clog 2 (n + 2) + 1) := fun n =>
    le_trans (hSpace_le n) (Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hR_fin : ∀ n, 3 * spec.depthExpr.eval n ≤ C_fin * (tExpr.eval n + 1) := fun n => by
    have hC : 3 * M₀ ≤ C_fin := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hDTM : D_T ≤ M₀ := by dsimp [M₀]; omega
    exact le_trans (Nat.mul_le_mul_left 3 (hT_ev n)) (by nlinarith only [hDTM, hC])
  have hbM_fin : ∀ n, (2 * (spec.sizeExpr.eval n - 1) + 1) * chunkBits ((compilerPrimeExpr spec).eval n) ≤
      C_fin * (n + 2) * 2 ^ (14 * D_exp * (sExpr.eval n + 1)) *
        (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) + Nat.clog 2 (n + 2) + 1) := fun n => by
    have hC : 6 * M₀ * C_ch ≤ C_fin :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hB1 : 2 * (spec.sizeExpr.eval n - 1) + 1 ≤ 6 * M₀ * (n + 2) * 2 ^ (14 * D_exp * (sExpr.eval n + 1)) := by
      have hP14 : 2 ^ (D_exp * (sExpr.eval n + 1)) ≤ 2 ^ (14 * D_exp * (sExpr.eval n + 1)) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith only [])
      have hB2 : spec.sizeExpr.eval n ≤ M₀ * (n + 2) * 2 ^ (14 * D_exp * (sExpr.eval n + 1)) :=
        le_trans (hB_ev n) (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by dsimp [M₀]; omega)) hP14)
      have h1u : 1 ≤ M₀ * (n + 2) * 2 ^ (14 * D_exp * (sExpr.eval n + 1)) :=
        Nat.mul_pos (Nat.mul_pos (by dsimp [M₀]; omega) (by omega)) Nat.one_le_two_pow
      have h2B2 : 2 * spec.sizeExpr.eval n ≤ 2 * (M₀ * (n + 2) * 2 ^ (14 * D_exp * (sExpr.eval n + 1))) :=
        Nat.mul_le_mul_left 2 hB2
      have h62 : 2 * (M₀ * (n + 2) * 2 ^ (14 * D_exp * (sExpr.eval n + 1))) ≤
          6 * M₀ * (n + 2) * 2 ^ (14 * D_exp * (sExpr.eval n + 1)) := by
        rw [show 6 * M₀ * (n + 2) * 2 ^ (14 * D_exp * (sExpr.eval n + 1)) =
          3 * (2 * (M₀ * (n + 2) * 2 ^ (14 * D_exp * (sExpr.eval n + 1)))) by ring]
        exact Nat.le_mul_of_pos_left _ (by omega)
      have hfin := le_trans h2B2 h62; omega
    exact le_trans (Nat.mul_le_mul hB1 (hChunk_le n)) (le_trans (le_of_eq (by ring))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC))))
  have hbC_fin : ∀ n, chunkBits ((compilerPrimeExpr spec).eval n) ≤
      C_fin * (sExpr.eval n + Nat.clog 2 (tExpr.eval n + 2) + Nat.clog 2 (n + 2) + 1) := fun n =>
    le_trans (hChunk_le n) (Nat.mul_le_mul_right _
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  exact ⟨C_fin, 14 * D_exp,
    inClockedPublicCoinIP_Perfect_mono (compileGridToClockedIP_inClockedIP spec hValid)
      hT_fin hS_fin hR_fin hbM_fin hbC_fin⟩

end SharedATISPHelpers


/-! ## Section 2: Blank-Zero Swapping, Stack Polynomials, and `TapeATM` State Packing -/

section TapeATMPackingCore

/-- Peel one mixed-radix `(a + B * b)` layer under modulo and integer division. -/
theorem div_mod_pack_step {a B b : ℕ} (hB : 0 < B) (ha : a < B) :
    (a + B * b) % B = a ∧ (a + B * b) / B = b :=
  ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],
   by rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha, Nat.zero_add]⟩

/-- Helper `swapNat` for `ATISP` and `TapeATM` grid compilation. -/
def swapNat (b v : ℕ) : ℕ :=
  if v = 0 then b else if v = b then 0 else v

/-- Helper `swapNat_invol` for `ATISP` and `TapeATM` grid compilation. -/
theorem swapNat_invol (b v : ℕ) : swapNat b (swapNat b v) = v := by
  unfold swapNat; split_ifs <;> omega

/-- Helper `swapNat_lt` for `ATISP` and `TapeATM` grid compilation. -/
theorem swapNat_lt {b v B : ℕ} (hb : b < B) (hv : v < B) : swapNat b v < B := by
  unfold swapNat; split_ifs <;> omega

/-- Helper `getD_writeAt` for `ATISP` and `TapeATM` grid compilation. -/
theorem getD_writeAt {Γ : Type} (blank : Γ) (l : List Γ) (i j : ℕ) (a : Γ) :
    (writeAt blank l i a).getD j blank = if j = i then a else l.getD j blank := by
  have hlen := writeAt_length blank l i a
  by_cases hj : j < max l.length (i + 1)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    by_cases hji : j = i
    · subst hji; simp [writeAt]
    · simp only [hji, ↓reduceIte, writeAt, List.getElem_set_ne (Ne.symm hji), Option.getD_some]
      by_cases hjl : j < l.length
      · rw [List.getElem_append_left hjl, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hjl, Option.getD_some]
      · rw [List.getElem_append_right (Nat.not_lt.mp hjl), List.getElem_replicate,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hjl), Option.getD_none]
  · have hj_gt : max l.length (i + 1) ≤ j := Nat.not_lt.mp hj
    have hji : j ≠ i := by omega
    have hjl : l.length ≤ j := by omega
    have hwr : (writeAt blank l i a).length ≤ j := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hwr, List.getElem?_eq_none hjl, hji]

/-- Helper `tapePowVal` for `ATISP` and `TapeATM` grid compilation. -/
def tapePowVal (f : ℕ → ℕ) (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => f 0 + B * tapePowVal (fun j => f (j + 1)) B k

/-- Helper `tapePowVal_zero` for `ATISP` and `TapeATM` grid compilation. -/
@[simp] theorem tapePowVal_zero (f : ℕ → ℕ) (B : ℕ) : tapePowVal f B 0 = 0 := rfl

/-- Helper `tapePowVal_succ` for `ATISP` and `TapeATM` grid compilation. -/
theorem tapePowVal_succ (f : ℕ → ℕ) (B k : ℕ) :
    tapePowVal f B (k + 1) = f 0 + B * tapePowVal (fun j => f (j + 1)) B k := rfl

/-- Helper `tapePowVal_congr` for `ATISP` and `TapeATM` grid compilation. -/
theorem tapePowVal_congr {f g : ℕ → ℕ} {B k : ℕ} (h : ∀ j < k, f j = g j) :
    tapePowVal f B k = tapePowVal g B k := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [tapePowVal_succ]
    rw [h 0 (Nat.succ_pos _), ih (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))]

/-- Helper `tapePowVal_lt` for `ATISP` and `TapeATM` grid compilation. -/
theorem tapePowVal_lt {f : ℕ → ℕ} {B k : ℕ} (hB : 1 ≤ B) (hf : ∀ j < k, f j < B) :
    tapePowVal f B k < B ^ k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have h0 := hf 0 (Nat.succ_pos _)
    have htl := ih (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj))
    have hk1 : 1 ≤ B ^ k := Nat.one_le_pow k B hB
    rw [tapePowVal_succ, pow_succ, mul_comm]; nlinarith only [h0, htl, hk1]

/-- Helper `tapePowVal_mod` for `ATISP` and `TapeATM` grid compilation. -/
theorem tapePowVal_mod {f : ℕ → ℕ} {B k : ℕ} (hk : 0 < k) (h0 : f 0 < B) :
    tapePowVal f B k % B = f 0 := by
  cases k with | zero => omega | succ _ => rw [tapePowVal_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]

/-- Helper `tapePowVal_div` for `ATISP` and `TapeATM` grid compilation. -/
theorem tapePowVal_div {f : ℕ → ℕ} {B k : ℕ} (hk : 0 < k) (h0 : f 0 < B) :
    tapePowVal f B k / B = tapePowVal (fun j => f (j + 1)) B (k - 1) := by
  cases k with
  | zero => omega
  | succ _ =>
    rw [tapePowVal_succ, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h0, Nat.zero_add]; rfl

/-- Helper `atmSymExp` for `ATISP` and `TapeATM` grid compilation. -/
def atmSymExp (M : ClockedTapeATM) : ℕ := max 1 (Nat.clog 2 (M.γ + 1))

/-- Helper `atmSymExp_pos` for `ATISP` and `TapeATM` grid compilation. -/
theorem atmSymExp_pos (M : ClockedTapeATM) : 1 ≤ atmSymExp M := le_max_left _ _

/-- Helper `atmGamma_le_symBase` for `ATISP` and `TapeATM` grid compilation. -/
theorem atmGamma_le_symBase (M : ClockedTapeATM) : M.γ + 1 ≤ 2 ^ atmSymExp M :=
  le_trans (Nat.le_pow_clog Nat.one_lt_two (M.γ + 1)) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

/-- Helper `atmDeltaAt` for `ATISP` and `TapeATM` grid compilation. -/
def atmDeltaAt (M : ClockedTapeATM) (q aCode g : ℕ) :
    List (Fin (M.q + 1) × Fin (M.γ + 1) × Dir × Dir) :=
  let aOpt : Option Bool := if aCode = 0 then some false else if aCode = 1 then some true else none
  if hq : q < M.q + 1 then if hg : g < M.γ + 1 then M.tm.delta ⟨q, hq⟩ aOpt ⟨g, hg⟩ else [] else []

/-- Helper `atmDeltaAt_optBoolCode` for `ATISP` and `TapeATM` grid compilation. -/
theorem atmDeltaAt_optBoolCode (M : ClockedTapeATM) {q g : ℕ}
    (hq : q < M.q + 1) (hg : g < M.γ + 1) (a : Option Bool) :
    atmDeltaAt M q (optBoolCode a) g = M.tm.delta ⟨q, hq⟩ a ⟨g, hg⟩ := by
  cases a with
  | none => simp [atmDeltaAt, optBoolCode, hq, hg]
  | some b => cases b <;> simp [atmDeltaAt, optBoolCode, hq, hg]

/-- Helper `listMaxNat` for `ATISP` and `TapeATM` grid compilation. -/
def listMaxNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

/-- Helper `le_listMaxNat` for `ATISP` and `TapeATM` grid compilation. -/
theorem le_listMaxNat {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → x ≤ listMaxNat l
  | [], h => by cases h
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact le_trans (le_listMaxNat h') (le_max_right _ _)

/-- Helper `atmMaxLen` for `ATISP` and `TapeATM` grid compilation. -/
def atmMaxLen (M : ClockedTapeATM) : ℕ :=
  listMaxNat ((List.range (M.q + 1)).map fun q =>
    listMaxNat ([0, 1, 2].map fun a =>
      listMaxNat ((List.range (M.γ + 1)).map fun g => (atmDeltaAt M q a g).length)))

/-- Helper `atmDeltaAt_length_le_maxLen` for `ATISP` and `TapeATM` grid compilation. -/
theorem atmDeltaAt_length_le_maxLen (M : ClockedTapeATM) {q a g : ℕ}
    (hq : q < M.q + 1) (ha : a < 3) (hg : g < M.γ + 1) :
    (atmDeltaAt M q a g).length ≤ atmMaxLen M := by
  have ha_mem : a ∈ [0, 1, 2] := by
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;> simp
  let fG : ℕ → ℕ := fun g' => (atmDeltaAt M q a g').length
  let fA : ℕ → ℕ := fun a' => listMaxNat ((List.range (M.γ + 1)).map fun g' => (atmDeltaAt M q a' g').length)
  let fQ : ℕ → ℕ := fun q' => listMaxNat ([0, 1, 2].map fun a' =>
    listMaxNat ((List.range (M.γ + 1)).map fun g' => (atmDeltaAt M q' a' g').length))
  have h1 := le_listMaxNat (l := (List.range (M.γ + 1)).map fG)
    (List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩)
  have h2 := le_listMaxNat (l := [0, 1, 2].map fA) (List.mem_map.mpr ⟨a, ha_mem, rfl⟩)
  have h3 := le_listMaxNat (l := (List.range (M.q + 1)).map fQ)
    (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)
  exact le_trans h1 (le_trans h2 h3)

/-- Helper `atmBranchDepth` for `ATISP` and `TapeATM` grid compilation. -/
def atmBranchDepth (M : ClockedTapeATM) : ℕ := max 1 (Nat.clog 2 (atmMaxLen M))

/-- Helper `atmBranchDepth_pos` for `ATISP` and `TapeATM` grid compilation. -/
theorem atmBranchDepth_pos (M : ClockedTapeATM) : 1 ≤ atmBranchDepth M := le_max_left _ _

/-- Helper `atmDeltaAt_length_le_pow` for `ATISP` and `TapeATM` grid compilation. -/
theorem atmDeltaAt_length_le_pow (M : ClockedTapeATM) {q a g : ℕ}
    (hq : q < M.q + 1) (ha : a < 3) (hg : g < M.γ + 1) :
    (atmDeltaAt M q a g).length ≤ 2 ^ atmBranchDepth M :=
  le_trans (atmDeltaAt_length_le_maxLen M hq ha hg)
    (le_trans (Nat.le_pow_clog Nat.one_lt_two _) (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

/-- Helper `atmSizeCoeff` for `ATISP` and `TapeATM` grid compilation. -/
def atmSizeCoeff (M : ClockedTapeATM) : ℕ :=
  3 * 2 ^ atmBranchDepth M * atmBranchDepth M * (M.q + 1)

/-- Helper `atmSizeCoeff_pos` for `ATISP` and `TapeATM` grid compilation. -/
theorem atmSizeCoeff_pos (M : ClockedTapeATM) : 6 ≤ atmSizeCoeff M := by
  have h1 : 2 ≤ 2 ^ atmBranchDepth M := Nat.pow_le_pow_right (by decide : 0 < 2) (atmBranchDepth_pos M)
  have h2 : 1 ≤ atmBranchDepth M := atmBranchDepth_pos M
  have h3 : 1 ≤ M.q + 1 := Nat.succ_pos _
  have h12 : 2 ≤ 2 ^ atmBranchDepth M * atmBranchDepth M := by nlinarith only [h1, h2]
  have h123 : 6 ≤ 3 * (2 ^ atmBranchDepth M * atmBranchDepth M) * (M.q + 1) := by nlinarith only [h12, h3]
  dsimp [atmSizeCoeff]; linarith [h123]

/-- Helper `tapePackState` for `ATISP` and `TapeATM` grid compilation. -/
def tapePackState (M : ClockedTapeATM) (n B_s r l wh ih q ph b hf : ℕ) : ℕ :=
  r + B_s * (l + B_s * (wh + B_s * (ih + (n + 1) * (q + (M.q + 1) *
    (ph + atmBranchDepth M * (b + 2 ^ atmBranchDepth M * hf))))))

/-- Helper `TapeGState` for `ATISP` and `TapeATM` grid compilation. -/
structure TapeGState where
  r : ℕ
  l : ℕ
  wh : ℕ
  ih : ℕ
  q : ℕ
  ph : ℕ
  b : ℕ
  hf : ℕ

/-- Helper `tapeUnpackState` for `ATISP` and `TapeATM` grid compilation. -/
def tapeUnpackState (M : ClockedTapeATM) (n B_s u : ℕ) : TapeGState :=
  let r := u % B_s; let u1 := u / B_s
  let l := u1 % B_s; let u2 := u1 / B_s
  let wh := u2 % B_s; let u3 := u2 / B_s
  let ih := u3 % (n + 1); let u4 := u3 / (n + 1)
  let q := u4 % (M.q + 1); let u5 := u4 / (M.q + 1)
  let ph := u5 % atmBranchDepth M; let u6 := u5 / atmBranchDepth M
  ⟨r, l, wh, ih, q, ph, u6 % 2 ^ atmBranchDepth M, u6 / 2 ^ atmBranchDepth M⟩

/-- Helper `tapePackState_lt` for `ATISP` and `TapeATM` grid compilation. -/
theorem tapePackState_lt (M : ClockedTapeATM) {n B_s r l wh ih q ph b hf : ℕ}
    (hr : r < B_s) (hl : l < B_s) (hwh : wh < B_s) (hih : ih < n + 1)
    (hq : q < M.q + 1) (hph : ph < atmBranchDepth M) (hb : b < 2 ^ atmBranchDepth M) (hhf : hf < 3) :
    tapePackState M n B_s r l wh ih q ph b hf < atmSizeCoeff M * ((n + 1) * B_s ^ 3) := by
  have h1 : b + 2 ^ atmBranchDepth M * hf < 2 ^ atmBranchDepth M * 3 := by nlinarith
  have h2 : ph + atmBranchDepth M * (b + 2 ^ atmBranchDepth M * hf) <
      atmBranchDepth M * (2 ^ atmBranchDepth M * 3) := by nlinarith
  have h3 : q + (M.q + 1) * (ph + atmBranchDepth M * (b + 2 ^ atmBranchDepth M * hf)) <
      (M.q + 1) * (atmBranchDepth M * (2 ^ atmBranchDepth M * 3)) := by nlinarith
  have h4 : ih + (n + 1) * (q + (M.q + 1) * (ph + atmBranchDepth M * (b + 2 ^ atmBranchDepth M * hf))) <
      (n + 1) * ((M.q + 1) * (atmBranchDepth M * (2 ^ atmBranchDepth M * 3))) := by nlinarith
  have h5 : wh + B_s * (ih + (n + 1) * (q + (M.q + 1) * (ph + atmBranchDepth M * (b + 2 ^ atmBranchDepth M * hf)))) <
      B_s * ((n + 1) * ((M.q + 1) * (atmBranchDepth M * (2 ^ atmBranchDepth M * 3)))) := by nlinarith
  have h6 : l + B_s * (wh + B_s * (ih + (n + 1) * (q + (M.q + 1) *
      (ph + atmBranchDepth M * (b + 2 ^ atmBranchDepth M * hf))))) <
      B_s * (B_s * ((n + 1) * ((M.q + 1) * (atmBranchDepth M * (2 ^ atmBranchDepth M * 3))))) := by nlinarith
  have h7 : tapePackState M n B_s r l wh ih q ph b hf <
      B_s * (B_s * (B_s * ((n + 1) * ((M.q + 1) * (atmBranchDepth M * (2 ^ atmBranchDepth M * 3)))))) := by
    dsimp [tapePackState]; nlinarith
  rw [show B_s * (B_s * (B_s * ((n + 1) * ((M.q + 1) * (atmBranchDepth M * (2 ^ atmBranchDepth M * 3)))))) =
    atmSizeCoeff M * ((n + 1) * B_s ^ 3) by dsimp [atmSizeCoeff]; ring] at h7
  exact h7

/-- Helper `tapeUnpack_pack` for `ATISP` and `TapeATM` grid compilation. -/
theorem tapeUnpack_pack (M : ClockedTapeATM) {n B_s r l wh ih q ph b hf : ℕ}
    (hr : r < B_s) (hl : l < B_s) (hwh : wh < B_s) (hih : ih < n + 1)
    (hq : q < M.q + 1) (hph : ph < atmBranchDepth M) (hb : b < 2 ^ atmBranchDepth M) :
    tapeUnpackState M n B_s (tapePackState M n B_s r l wh ih q ph b hf) =
      ⟨r, l, wh, ih, q, ph, b, hf⟩ := by
  have hBp : 0 < B_s := by omega
  have hDp : 0 < atmBranchDepth M := atmBranchDepth_pos M
  have hBbp := Nat.two_pow_pos (atmBranchDepth M)
  let t6 := b + 2 ^ atmBranchDepth M * hf
  let t5 := ph + atmBranchDepth M * t6
  let t4 := q + (M.q + 1) * t5
  let t3 := ih + (n + 1) * t4
  let t2 := wh + B_s * t3
  let t1 := l + B_s * t2
  have s0 := div_mod_pack_step (b := t1) hBp hr
  have s1 := div_mod_pack_step (b := t2) hBp hl
  have s2 := div_mod_pack_step (b := t3) hBp hwh
  have s3 := div_mod_pack_step (b := t4) (Nat.succ_pos n) hih
  have s4 := div_mod_pack_step (b := t5) (Nat.succ_pos M.q) hq
  have s5 := div_mod_pack_step (b := t6) hDp hph
  have s6 := div_mod_pack_step (b := hf) hBbp hb
  dsimp [tapeUnpackState, tapePackState]
  rw [s0.1, s0.2, s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2, s5.1, s5.2, s6.1, s6.2]

/-- Helper `tapeUnpack_bounds` for `ATISP` and `TapeATM` grid compilation. -/
theorem tapeUnpack_bounds (M : ClockedTapeATM) {n B_s u : ℕ} (hBs : 0 < B_s)
    (hu : u < atmSizeCoeff M * ((n + 1) * B_s ^ 3)) :
    let st := tapeUnpackState M n B_s u
    st.r < B_s ∧ st.l < B_s ∧ st.wh < B_s ∧ st.ih < n + 1 ∧
    st.q < M.q + 1 ∧ st.ph < atmBranchDepth M ∧ st.b < 2 ^ atmBranchDepth M ∧ st.hf < 3 ∧
    tapePackState M n B_s st.r st.l st.wh st.ih st.q st.ph st.b st.hf = u := by
  have hDp := atmBranchDepth_pos M
  have hBbp := Nat.two_pow_pos (atmBranchDepth M)
  dsimp only [tapeUnpackState, tapePackState]
  have hu0 : u < B_s * (B_s * (B_s * ((n + 1) * ((M.q + 1) * (atmBranchDepth M * (2 ^ atmBranchDepth M * 3)))))) := by
    rwa [show B_s * (B_s * (B_s * ((n + 1) * ((M.q + 1) * (atmBranchDepth M * (2 ^ atmBranchDepth M * 3)))))) =
      atmSizeCoeff M * ((n + 1) * B_s ^ 3) by dsimp [atmSizeCoeff]; ring]
  have hu1 := Nat.div_lt_of_lt_mul hu0
  have hu2 := Nat.div_lt_of_lt_mul hu1
  have hu3 := Nat.div_lt_of_lt_mul hu2
  have hu4 := Nat.div_lt_of_lt_mul hu3
  have hu5 := Nat.div_lt_of_lt_mul hu4
  have hu6 := Nat.div_lt_of_lt_mul hu5
  have hf_lt : ((((((u / B_s) / B_s) / B_s) / (n + 1)) / (M.q + 1)) / atmBranchDepth M) /
      2 ^ atmBranchDepth M < 3 := Nat.div_lt_of_lt_mul hu6
  refine ⟨Nat.mod_lt _ hBs, Nat.mod_lt _ hBs, Nat.mod_lt _ hBs, Nat.mod_lt _ (Nat.succ_pos n),
    Nat.mod_lt _ (Nat.succ_pos M.q), Nat.mod_lt _ hDp, Nat.mod_lt _ hBbp, hf_lt, ?_⟩
  rw [Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div,
      Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div]


end TapeATMPackingCore


/-! ## Section 3: Pure `TapeATM` Transition Step and `tapeATMGrid` Correspondence -/

section TapeATMGridPure

/-- Encode TM tape/input head direction `Dir` as `{0, 1, 2}` (`left ↦ 0`, `stay ↦ 1`, `right ↦ 2`). -/
def dirCode : Dir → ℕ | .left => 0 | .stay => 1 | .right => 2

/-- Apply an encoded head direction `dCode` to head position `pos`. -/
def applyDirMove (dCode pos : ℕ) : ℕ :=
  if dCode = 0 then pos - 1 else if dCode = 2 then pos + 1 else pos

/-- Agreement between `applyDirMove (dirCode d)` and `Dir.move`. -/
@[simp] theorem applyDirMove_dirCode (d : Dir) (pos : ℕ) :
    applyDirMove (dirCode d) pos = d.move pos := by cases d <;> rfl

/-- Decode child transition parameters `(hOut, qOut, vOut, di, dw)` for active branching step. -/
def tapeChildParams (M : ClockedTapeATM) (q aCode g idx : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let ds := atmDeltaAt M q aCode g
  if h0 : ds.length = 0 then
    let isUniv := if hq : q < M.q + 1 then M.tm.mode ⟨q, hq⟩ == .univ else false
    (if isUniv then 1 else 2, 0, 0, 1, 1)
  else
    let tr := ds[min idx (ds.length - 1)]'(by omega)
    (0, tr.1.val, swapNat M.tm.blank.val tr.2.1.val, dirCode tr.2.2.1, dirCode tr.2.2.2)

/-- Pure integer update for a single `TapeATM` transition step on packed two-stack state. -/
def tapeApplyAction (M : ClockedTapeATM) (n B_s r l wh ih B_sym : ℕ)
    (prm : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let (hOut, qOut, vOut, di, dw) := prm
  if hOut = 0 then
    let tailR := r / B_sym
    let newI := min n (applyDirMove di ih)
    let newW := (applyDirMove dw wh) % B_s
    let newL := (if dw = 0 then (if wh = 0 then 0 else l / B_sym)
                 else if dw = 2 then l * B_sym + vOut else l) % B_s
    let newR := (if dw = 0 then (if wh = 0 then tailR * B_sym + vOut
                                 else (tailR * B_sym + vOut) * B_sym + (l % B_sym))
                 else if dw = 2 then tailR else tailR * B_sym + vOut) % B_s
    tapePackState M n B_s newR newL newW newI (qOut % (M.q + 1)) 0 0 0
  else
    tapePackState M n B_s 0 0 0 0 0 0 0 (min hOut 2)

/-- One alternating-grid transition step of `tapeATMGrid` on packed state `u`. -/
def tapeStepPure (M : ClockedTapeATM) (x : Word) (B_s u : ℕ) : Bool × ℕ × ℕ :=
  let st := tapeUnpackState M x.length B_s u
  let B_sym := 2 ^ atmSymExp M; let D_M := atmBranchDepth M; let B_b := 2 ^ D_M
  if st.hf = 1 ∨ st.hf = 2 then (false, u, u)
  else if hq : st.q < M.q + 1 then
    match M.tm.mode ⟨st.q, hq⟩ with
    | .acc | .rej => (false, u, u)
    | .exist | .univ =>
      let isUniv := M.tm.mode ⟨st.q, hq⟩ == .univ
      if st.ph + 1 = D_M then
        let aCode := optBoolCode x[st.ih]?
        let gCode := swapNat M.tm.blank.val (st.r % B_sym)
        (isUniv,
          tapeApplyAction M x.length B_s st.r st.l st.wh st.ih B_sym
            (tapeChildParams M st.q aCode gCode ((2 * st.b) % B_b)),
          tapeApplyAction M x.length B_s st.r st.l st.wh st.ih B_sym
            (tapeChildParams M st.q aCode gCode ((2 * st.b + 1) % B_b)))
      else
        (isUniv,
          tapePackState M x.length B_s st.r st.l st.wh st.ih st.q (st.ph + 1) ((2 * st.b) % B_b) 0,
          tapePackState M x.length B_s st.r st.l st.wh st.ih st.q (st.ph + 1) ((2 * st.b + 1) % B_b) 0)
  else (false, u, u)

/-- Leaf acceptance predicate of `tapeATMGrid` on packed state `u`. -/
def tapeLeafPure (M : ClockedTapeATM) (n B_s u : ℕ) : Bool :=
  let st := tapeUnpackState M n B_s u
  if st.hf = 1 then true
  else if st.hf = 2 then false
  else if hq : st.q < M.q + 1 then M.tm.mode ⟨st.q, hq⟩ == .acc
  else false

/-- `tapeApplyAction` always produces a packed integer strictly below the grid bound. -/
theorem tapeApplyAction_lt (M : ClockedTapeATM) {n B_s r l wh ih : ℕ}
    (hBs : 0 < B_s) (prm : ℕ × ℕ × ℕ × ℕ × ℕ) :
    tapeApplyAction M n B_s r l wh ih (2 ^ atmSymExp M) prm <
      atmSizeCoeff M * ((n + 1) * B_s ^ 3) := by
  rcases prm with ⟨hOut, qOut, vOut, di, dw⟩
  unfold tapeApplyAction
  by_cases h0 : hOut = 0
  · simp only [h0, ↓reduceIte]
    exact tapePackState_lt M (Nat.mod_lt _ hBs) (Nat.mod_lt _ hBs) (Nat.mod_lt _ hBs)
      (Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.lt_succ_self _))
      (Nat.mod_lt _ (Nat.succ_pos _)) (atmBranchDepth_pos M) (Nat.two_pow_pos _) (by decide)
  · simp only [h0, ↓reduceIte]
    exact tapePackState_lt M hBs hBs hBs (Nat.succ_pos n) (Nat.succ_pos M.q)
      (atmBranchDepth_pos M) (Nat.two_pow_pos _) (by omega)

/-- `tapeStepPure` outputs left and right child indices strictly below the grid bound. -/
theorem tapeStepPure_lt (M : ClockedTapeATM) (x : Word) {B_s u : ℕ} (hBs : 2 ≤ B_s)
    (hu : u < atmSizeCoeff M * ((x.length + 1) * B_s ^ 3)) :
    (tapeStepPure M x B_s u).2.1 < atmSizeCoeff M * ((x.length + 1) * B_s ^ 3) ∧
    (tapeStepPure M x B_s u).2.2 < atmSizeCoeff M * ((x.length + 1) * B_s ^ 3) := by
  have hBsp : 0 < B_s := by omega
  have hB := tapeUnpack_bounds M hBsp hu
  dsimp only at hB
  set st := tapeUnpackState M x.length B_s u
  have hApply_lt : ∀ prm, tapeApplyAction M x.length B_s st.r st.l st.wh st.ih (2 ^ atmSymExp M) prm <
      atmSizeCoeff M * ((x.length + 1) * B_s ^ 3) :=
    fun prm => tapeApplyAction_lt M hBsp prm
  have hBranch_lt : ∀ {b' : ℕ}, st.ph + 1 ≠ atmBranchDepth M → b' < 2 ^ atmBranchDepth M →
      tapePackState M x.length B_s st.r st.l st.wh st.ih st.q (st.ph + 1) b' 0 <
      atmSizeCoeff M * ((x.length + 1) * B_s ^ 3) := fun hph hb' =>
    tapePackState_lt M hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2.1
      (by have := hB.2.2.2.2.2.1; omega) hb' (by decide : 0 < 3)
  unfold tapeStepPure; dsimp only
  by_cases hf : (tapeUnpackState M x.length B_s u).hf = 1 ∨ (tapeUnpackState M x.length B_s u).hf = 2
  · simp only [hf, ↓reduceIte]; exact ⟨hu, hu⟩
  · simp only [hf, ↓reduceIte]
    by_cases hq : (tapeUnpackState M x.length B_s u).q < M.q + 1
    · simp only [hq, ↓reduceDIte]
      cases hmod : M.tm.mode ⟨(tapeUnpackState M x.length B_s u).q, hq⟩
      · simp only [hmod]
        by_cases hph : (tapeUnpackState M x.length B_s u).ph + 1 = atmBranchDepth M
        · simp only [hph, ↓reduceIte]; exact ⟨hApply_lt _, hApply_lt _⟩
        · simp only [hph, ↓reduceIte]
          exact ⟨hBranch_lt hph (Nat.mod_lt _ (Nat.two_pow_pos _)),
            hBranch_lt hph (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
      · simp only [hmod]
        by_cases hph : (tapeUnpackState M x.length B_s u).ph + 1 = atmBranchDepth M
        · simp only [hph, ↓reduceIte]; exact ⟨hApply_lt _, hApply_lt _⟩
        · simp only [hph, ↓reduceIte]
          exact ⟨hBranch_lt hph (Nat.mod_lt _ (Nat.two_pow_pos _)),
            hBranch_lt hph (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
      · simp only [hmod]; exact ⟨hu, hu⟩
      · simp only [hmod]; exact ⟨hu, hu⟩
    · simp only [hq, ↓reduceDIte]; exact ⟨hu, hu⟩

/-- Concrete `AltGridMachine 1 (atmSizeCoeff M * ((x.length + 1) * B_s ^ 3))` simulating `M` on `x`
with `atmBranchDepth M` alternating layers per TM transition (`tapeATMGrid`). -/
noncomputable def tapeATMGrid (M : ClockedTapeATM) (T_eff S_eff : ℕ) (x : Word) :
    AltGridMachine 1 (atmSizeCoeff M * ((x.length + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3)) :=
  let B_s := 2 ^ (atmSymExp M * max 1 S_eff)
  let hB2 : 2 ≤ B_s :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_pos (atmSymExp_pos M) (le_max_left 1 S_eff))
  { timeBound := atmBranchDepth M * T_eff
    startCfg := fun _ =>
      ⟨tapePackState M x.length B_s 0 0 0 0 M.tm.start.val 0 0 0,
       tapePackState_lt M (by omega) (by omega) (by omega) (Nat.succ_pos _) M.tm.start.isLt
         (atmBranchDepth_pos M) (Nat.two_pow_pos _) (by decide : 0 < 3)⟩
    mode := fun _ cfg => if (tapeStepPure M x B_s (cfg 0).val).1 then .forallMode else .existsMode
    leftNext := fun _ cfg _ => ⟨(tapeStepPure M x B_s (cfg 0).val).2.1, (tapeStepPure_lt M x hB2 (cfg 0).isLt).1⟩
    rightNext := fun _ cfg _ => ⟨(tapeStepPure M x B_s (cfg 0).val).2.2, (tapeStepPure_lt M x hB2 (cfg 0).isLt).2⟩
    leafVal := fun cfg => tapeLeafPure M x.length B_s (cfg 0).val }

/-- Swapped-blank tape cell encoding at index `k`. -/
def tapeCell (M : ClockedTapeATM) (c : TCfg (Fin (M.q + 1)) (Fin (M.γ + 1))) (k : ℕ) : ℕ :=
  swapNat M.tm.blank.val (c.tape.getD k M.tm.blank).val

/-- Every encoded tape cell fits strictly below `2 ^ atmSymExp M`. -/
theorem tapeCell_lt (M : ClockedTapeATM) (c : TCfg (Fin (M.q + 1)) (Fin (M.γ + 1))) (k : ℕ) :
    tapeCell M c k < 2 ^ atmSymExp M :=
  swapNat_lt (lt_of_lt_of_le M.tm.blank.isLt (atmGamma_le_symBase M))
    (lt_of_lt_of_le (c.tape.getD k M.tm.blank).isLt (atmGamma_le_symBase M))

/-- Base-`2 ^ atmSymExp M` polynomial value of work-tape cells strictly left of `c.whead`. -/
def leftNatOf (M : ClockedTapeATM) (c : TCfg (Fin (M.q + 1)) (Fin (M.γ + 1))) : ℕ :=
  tapePowVal (fun j => tapeCell M c (c.whead - 1 - j)) (2 ^ atmSymExp M) c.whead

/-- Base-`2 ^ atmSymExp M` polynomial value of work-tape cells from `c.whead` through `S - 1`. -/
def rightNatOf (M : ClockedTapeATM) (S : ℕ) (c : TCfg (Fin (M.q + 1)) (Fin (M.γ + 1))) : ℕ :=
  tapePowVal (fun j => tapeCell M c (c.whead + j)) (2 ^ atmSymExp M) (S - c.whead)

/-- Bound `leftNatOf M c < 2 ^ (atmSymExp M * S)` when `c.size ≤ S`. -/
theorem leftNatOf_lt (M : ClockedTapeATM) (S : ℕ) (c : TCfg (Fin (M.q + 1)) (Fin (M.γ + 1)))
    (hc : c.size ≤ S) : leftNatOf M c < 2 ^ (atmSymExp M * S) := by
  have hw : c.whead < S := by unfold TCfg.size at hc; omega
  have hpow : (2 ^ atmSymExp M) ^ c.whead ≤ 2 ^ (atmSymExp M * S) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hw.le)
  exact lt_of_lt_of_le (tapePowVal_lt Nat.one_le_two_pow fun j _ => tapeCell_lt M c _) hpow

/-- Bound `rightNatOf M S c < 2 ^ (atmSymExp M * S)`. -/
theorem rightNatOf_lt (M : ClockedTapeATM) (S : ℕ) (c : TCfg (Fin (M.q + 1)) (Fin (M.γ + 1)))
    (_hc : c.size ≤ S) : rightNatOf M S c < 2 ^ (atmSymExp M * S) := by
  have hpow : (2 ^ atmSymExp M) ^ (S - c.whead) ≤ 2 ^ (atmSymExp M * S) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  exact lt_of_lt_of_le (tapePowVal_lt Nat.one_le_two_pow fun j _ => tapeCell_lt M c _) hpow

/-- Work-tape head position `w < S` fits below `2 ^ (atmSymExp M * S)`. -/
theorem whead_lt_B_s (M : ClockedTapeATM) {S w : ℕ} (hw : w < S) :
    w < 2 ^ (atmSymExp M * S) :=
  lt_of_lt_of_le (lt_of_lt_of_le hw Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left S (atmSymExp_pos M)))

private theorem tapeApplyAction_matches_applyTr (M : ClockedTapeATM) {n S : ℕ}
    (c : TCfg (Fin (M.q + 1)) (Fin (M.γ + 1))) (tr : Fin (M.q + 1) × Fin (M.γ + 1) × Dir × Dir)
    (hc : c.size ≤ S) (hc' : (M.tm.applyTr n c tr).size ≤ S) :
    let B_s := 2 ^ (atmSymExp M * S); let c' := M.tm.applyTr n c tr
    tapeApplyAction M n B_s (rightNatOf M S c) (leftNatOf M c) c.whead c.ihead (2 ^ atmSymExp M)
      (0, tr.1.val, swapNat M.tm.blank.val tr.2.1.val, dirCode tr.2.2.1, dirCode tr.2.2.2) =
      tapePackState M n B_s (rightNatOf M S c') (leftNatOf M c') c'.whead c'.ihead tr.1.val 0 0 0 := by
  intro B_s c'
  set B_sym := 2 ^ atmSymExp M; set v' := swapNat M.tm.blank.val tr.2.1.val
  have hcW : c.whead < S := by unfold TCfg.size at hc; omega
  have hc'W : c'.whead < S := by dsimp only [c', TCfg.size] at hc' ⊢; omega
  have hcell_ne : ∀ k ≠ c.whead, tapeCell M c' k = tapeCell M c k := fun k hne => by
    unfold tapeCell; dsimp only [c', TapeATM.applyTr]; rw [getD_writeAt]; simp [hne]
  have hcell_eq : tapeCell M c' c.whead = v' := by
    unfold tapeCell; dsimp only [c', TapeATM.applyTr]; rw [getD_writeAt]; simp [v']
  have htailR : rightNatOf M S c / B_sym =
      tapePowVal (fun j => tapeCell M c (c.whead + 1 + j)) B_sym (S - (c.whead + 1)) := by
    unfold rightNatOf
    rw [tapePowVal_div (f := fun j => tapeCell M c (c.whead + j)) (B := B_sym) (k := S - c.whead)
        (by omega) (tapeCell_lt M c _),
      show S - c.whead - 1 = S - (c.whead + 1) by omega]
    exact tapePowVal_congr fun j _ => by simp only [Nat.add_assoc, Nat.add_comm j 1]
  have hrStay : ∀ (_hwh : c'.whead = c.whead), rightNatOf M S c / B_sym * B_sym + v' = rightNatOf M S c' :=
    fun hwh => by
      have hr_rhs : rightNatOf M S c' = v' + B_sym * (rightNatOf M S c / B_sym) := by
        conv_lhs => unfold rightNatOf
        rw [hwh, show S - c.whead = (S - (c.whead + 1)) + 1 by omega, tapePowVal_succ, Nat.add_zero,
          hcell_eq, htailR]
        congr 2
        exact tapePowVal_congr fun j _ => by
          rw [show c.whead + (j + 1) = c.whead + 1 + j by omega]
          exact hcell_ne _ (by omega)
      rw [hr_rhs]; ring
  have hNewL : (if dirCode tr.2.2.2 = 0 then (if c.whead = 0 then 0 else leftNatOf M c / B_sym)
      else if dirCode tr.2.2.2 = 2 then leftNatOf M c * B_sym + v' else leftNatOf M c) % B_s = leftNatOf M c' := by
    have hl' := leftNatOf_lt M S c' hc'
    cases hdw : tr.2.2.2 with
    | stay =>
      have hcwh : c'.whead = c.whead := by simp [c', TapeATM.applyTr, hdw, Dir.move]
      have hleq : leftNatOf M c' = leftNatOf M c := by
        unfold leftNatOf; rw [hcwh]
        exact tapePowVal_congr fun j _ => hcell_ne _ (by omega)
      simp only [dirCode]
      rw [← hleq]
      exact Nat.mod_eq_of_lt hl'
    | right =>
      have hcwh : c'.whead = c.whead + 1 := by simp [c', TapeATM.applyTr, hdw, Dir.move]
      have hpush : leftNatOf M c * B_sym + v' = leftNatOf M c' := by
        have hr_rhs : leftNatOf M c' = v' + B_sym * leftNatOf M c := by
          unfold leftNatOf; rw [hcwh, tapePowVal_succ]
          rw [show c.whead + 1 - 1 - 0 = c.whead by omega, hcell_eq]
          congr 1; congr 1
          exact tapePowVal_congr fun j _ => by
            rw [show c.whead + 1 - 1 - (j + 1) = c.whead - 1 - j by omega]
            exact hcell_ne _ (by omega)
        rw [hr_rhs]; ring
      simpa [dirCode, hpush] using Nat.mod_eq_of_lt hl'
    | left =>
      simp only [dirCode]
      by_cases hw0 : c.whead = 0
      · have hzero : leftNatOf M c' = 0 := by
          unfold leftNatOf
          rw [show c'.whead = 0 by simp [c', TapeATM.applyTr, hdw, Dir.move, hw0]]
          rfl
        simp [hw0, hzero, Nat.mod_eq_of_lt (Nat.pow_pos (by decide) : 0 < B_s)]
      · have hcwh : c'.whead = c.whead - 1 := by simp [c', TapeATM.applyTr, hdw, Dir.move, hw0]
        have hl_div : leftNatOf M c / B_sym =
            tapePowVal (fun j => tapeCell M c ((c.whead - 1) + 1 - 1 - (j + 1))) B_sym (c.whead - 1) := by
          unfold leftNatOf
          rw [show c.whead = (c.whead - 1) + 1 by omega,
            tapePowVal_div (f := fun j => tapeCell M c ((c.whead - 1) + 1 - 1 - j))
              (B := B_sym) (k := (c.whead - 1) + 1) (Nat.succ_pos _) (tapeCell_lt M c _)]
          rfl
        have hpop : leftNatOf M c / B_sym = leftNatOf M c' := by
          rw [hl_div]; unfold leftNatOf; rw [hcwh]
          exact tapePowVal_congr fun j _ => by
            rw [show (c.whead - 1) + 1 - 1 - (j + 1) = c.whead - 1 - 1 - j by omega]
            exact (hcell_ne _ (by omega)).symm
        simpa [hw0, hpop] using Nat.mod_eq_of_lt hl'
  have hNewR : (if dirCode tr.2.2.2 = 0 then
      (if c.whead = 0 then rightNatOf M S c / B_sym * B_sym + v'
       else (rightNatOf M S c / B_sym * B_sym + v') * B_sym + leftNatOf M c % B_sym)
      else if dirCode tr.2.2.2 = 2 then rightNatOf M S c / B_sym
      else rightNatOf M S c / B_sym * B_sym + v') % B_s = rightNatOf M S c' := by
    have hr' := rightNatOf_lt M S c' hc'
    cases hdw : tr.2.2.2 with
    | stay =>
      have hcwh : c'.whead = c.whead := by simp [c', TapeATM.applyTr, hdw, Dir.move]
      simp only [dirCode]; rw [hrStay hcwh]; exact Nat.mod_eq_of_lt hr'
    | right =>
      have hcwh : c'.whead = c.whead + 1 := by simp [c', TapeATM.applyTr, hdw, Dir.move]
      have hpop : rightNatOf M S c / B_sym = rightNatOf M S c' := by
        rw [htailR]; unfold rightNatOf; rw [hcwh]
        exact tapePowVal_congr fun j _ => (hcell_ne _ (by omega)).symm
      simpa [dirCode, hpop] using Nat.mod_eq_of_lt hr'
    | left =>
      simp only [dirCode]
      by_cases hw0 : c.whead = 0
      · simp only [hw0, ↓reduceIte]
        rw [hrStay (by simp [c', TapeATM.applyTr, hdw, Dir.move, hw0])]
        exact Nat.mod_eq_of_lt hr'
      · simp only [hw0, ↓reduceIte]
        have hcwh : c'.whead = c.whead - 1 := by simp [c', TapeATM.applyTr, hdw, Dir.move, hw0]
        have hlmod : leftNatOf M c % B_sym = tapeCell M c (c.whead - 1) := by
          unfold leftNatOf
          rw [show c.whead = (c.whead - 1) + 1 by omega,
            tapePowVal_mod (f := fun j => tapeCell M c ((c.whead - 1) + 1 - 1 - j))
              (B := B_sym) (k := (c.whead - 1) + 1) (Nat.succ_pos _) (tapeCell_lt M c _)]
          simp
        have hpush : (rightNatOf M S c / B_sym * B_sym + v') * B_sym + leftNatOf M c % B_sym =
            rightNatOf M S c' := by
          have hr_rhs : rightNatOf M S c' =
              tapeCell M c (c.whead - 1) + B_sym * (v' + B_sym * (rightNatOf M S c / B_sym)) := by
            conv_lhs => unfold rightNatOf
            rw [hcwh, show S - (c.whead - 1) = (S - c.whead) + 1 by omega, tapePowVal_succ,
              show c.whead - 1 + 0 = c.whead - 1 by omega, hcell_ne _ (by omega),
              show S - c.whead = (S - (c.whead + 1)) + 1 by omega, tapePowVal_succ,
              show c.whead - 1 + (0 + 1) = c.whead by omega, hcell_eq, htailR]
            congr 2; congr 2
            exact tapePowVal_congr fun j _ => by
              rw [show c.whead - 1 + (j + 1 + 1) = c.whead + 1 + j by omega]
              exact hcell_ne _ (by omega)
          rw [hr_rhs, hlmod]; ring
        rw [hpush]; exact Nat.mod_eq_of_lt hr'
  have hcwh_lt : tr.2.2.2.move c.whead < B_s := whead_lt_B_s M (S := S) (w := c'.whead) hc'W
  unfold tapeApplyAction
  simp only [↓reduceIte, applyDirMove_dirCode, Nat.mod_eq_of_lt hcwh_lt,
    Nat.mod_eq_of_lt tr.1.isLt, hNewL, hNewR]
  dsimp only [c', TapeATM.applyTr]; try rfl

private theorem tapeGrid_haltLoop (M : ClockedTapeATM) (T_eff S_eff : ℕ) (x : Word) :
    ∀ (t u : ℕ) (hu : u < atmSizeCoeff M * ((x.length + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3)),
      (tapeUnpackState M x.length (2 ^ (atmSymExp M * max 1 S_eff)) u).hf = 1 ∨
        (tapeUnpackState M x.length (2 ^ (atmSymExp M * max 1 S_eff)) u).hf = 2 →
      (tapeATMGrid M T_eff S_eff x).eval t (fun _ => ⟨u, hu⟩) =
        decide ((tapeUnpackState M x.length (2 ^ (atmSymExp M * max 1 S_eff)) u).hf = 1) := by
  intro t; induction t with
  | zero =>
    intro u hu hhf; simp only [AltGridMachine.eval, tapeATMGrid, tapeLeafPure]
    rcases hhf with h1 | h2
    · simp [h1]
    · have hne1 : (tapeUnpackState M x.length (2 ^ (atmSymExp M * max 1 S_eff)) u).hf ≠ 1 := by omega
      simp [h2, hne1]
  | succ t ih =>
    intro u hu hhf
    have hs : tapeStepPure M x (2 ^ (atmSymExp M * max 1 S_eff)) u = (false, u, u) := by
      unfold tapeStepPure
      rcases hhf with h1 | h2
      · simp [h1]
      · simp [h2]
    have hl : (tapeATMGrid M T_eff S_eff x).mode t (fun _ => ⟨u, hu⟩) = .existsMode := by
      dsimp [tapeATMGrid]; rw [hs]; simp
    have hL : (tapeATMGrid M T_eff S_eff x).leftNext t (fun _ => ⟨u, hu⟩) = fun _ => ⟨u, hu⟩ := by
      funext _; ext; dsimp [tapeATMGrid]; rw [hs]
    have hR : (tapeATMGrid M T_eff S_eff x).rightNext t (fun _ => ⟨u, hu⟩) = fun _ => ⟨u, hu⟩ := by
      funext _; ext; dsimp [tapeATMGrid]; rw [hs]
    simp only [AltGridMachine.eval, hl, hL, hR]; rw [ih u hu hhf, Bool.or_self]

private theorem tapeGrid_accRejLoop (M : ClockedTapeATM) (T_eff S_eff : ℕ) (x : Word)
    {c : TCfg (Fin (M.q + 1)) (Fin (M.γ + 1))} (hc : c.size ≤ max 1 S_eff) (hih : c.ihead ≤ x.length)
    (hmode : M.tm.mode c.state = .acc ∨ M.tm.mode c.state = .rej) :
    ∀ t : ℕ,
      let B_s := 2 ^ (atmSymExp M * max 1 S_eff)
      let u := tapePackState M x.length B_s (rightNatOf M (max 1 S_eff) c) (leftNatOf M c)
        c.whead c.ihead c.state.val 0 0 0
      (tapeATMGrid M T_eff S_eff x).eval t (fun _ => ⟨u,
        tapePackState_lt M (rightNatOf_lt M _ c hc) (leftNatOf_lt M _ c hc)
          (whead_lt_B_s M (S := max 1 S_eff) (w := c.whead) (by unfold TCfg.size at hc; omega))
          (Nat.lt_succ_of_le hih) c.state.isLt (atmBranchDepth_pos M) (Nat.two_pow_pos _) (by decide)⟩) =
        decide (M.tm.mode c.state = .acc) := by
  intro t; induction t with
  | zero =>
    intro B_s u
    have hup := tapeUnpack_pack M (rightNatOf_lt M _ c hc) (leftNatOf_lt M (max 1 S_eff) c hc)
      (whead_lt_B_s M (S := max 1 S_eff) (w := c.whead) (by unfold TCfg.size at hc; omega))
      (Nat.lt_succ_of_le hih) c.state.isLt (atmBranchDepth_pos M) (Nat.two_pow_pos _) (hf := 0)
    simp only [AltGridMachine.eval, tapeATMGrid, tapeLeafPure]; rw [hup]
    rcases hmode with ha | hr
    · simp [ha, c.state.isLt]
    · simp [hr, c.state.isLt]
  | succ t ih =>
    intro B_s u
    have hup := tapeUnpack_pack M (rightNatOf_lt M _ c hc) (leftNatOf_lt M (max 1 S_eff) c hc)
      (whead_lt_B_s M (S := max 1 S_eff) (w := c.whead) (by unfold TCfg.size at hc; omega))
      (Nat.lt_succ_of_le hih) c.state.isLt (atmBranchDepth_pos M) (Nat.two_pow_pos _) (hf := 0)
    have hs : tapeStepPure M x B_s u = (false, u, u) := by
      unfold tapeStepPure; rw [hup]
      rcases hmode with ha | hr
      · simp [ha, c.state.isLt]
      · simp [hr, c.state.isLt]
    have hu : u < atmSizeCoeff M * ((x.length + 1) * B_s ^ 3) :=
      tapePackState_lt M (rightNatOf_lt M _ c hc) (leftNatOf_lt M _ c hc)
        (whead_lt_B_s M (S := max 1 S_eff) (w := c.whead) (by unfold TCfg.size at hc; omega))
        (Nat.lt_succ_of_le hih) c.state.isLt (atmBranchDepth_pos M) (Nat.two_pow_pos _) (by decide)
    have hl : (tapeATMGrid M T_eff S_eff x).mode t (fun _ => ⟨u, hu⟩) = .existsMode := by
      dsimp [tapeATMGrid]; rw [hs]; simp
    have hL : (tapeATMGrid M T_eff S_eff x).leftNext t (fun _ => ⟨u, hu⟩) = fun _ => ⟨u, hu⟩ := by
      funext _; ext; dsimp [tapeATMGrid]; rw [hs]
    have hR : (tapeATMGrid M T_eff S_eff x).rightNext t (fun _ => ⟨u, hu⟩) = fun _ => ⟨u, hu⟩ := by
      funext _; ext; dsimp [tapeATMGrid]; rw [hs]
    simp only [AltGridMachine.eval, hl, hL, hR]; rw [ih, Bool.or_self]

private theorem tapeGrid_branchTree (M : ClockedTapeATM) (T_eff S_eff : ℕ) (x : Word)
    {c : TCfg (Fin (M.q + 1)) (Fin (M.γ + 1))} (hc : c.size ≤ max 1 S_eff) (hih : c.ihead ≤ x.length)
    (hact : M.tm.mode c.state = .exist ∨ M.tm.mode c.state = .univ) {tRest : ℕ} :
    ∀ (rem : ℕ) (_hrem1 : 1 ≤ rem) (hremB : rem ≤ atmBranchDepth M)
      (b : ℕ) (hb : b < 2 ^ (atmBranchDepth M - rem)),
      let B_s := 2 ^ (atmSymExp M * max 1 S_eff); let ph := atmBranchDepth M - rem
      let u := tapePackState M x.length B_s (rightNatOf M (max 1 S_eff) c) (leftNatOf M c)
        c.whead c.ihead c.state.val ph b 0
      let hu := tapePackState_lt M (rightNatOf_lt M _ c hc) (leftNatOf_lt M _ c hc)
        (whead_lt_B_s M (S := max 1 S_eff) (w := c.whead) (by unfold TCfg.size at hc; omega))
        (Nat.lt_succ_of_le hih) c.state.isLt (ph := atmBranchDepth M - rem) (by omega)
        (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))) (hf := 0) (by decide)
      let childVal (idx : ℕ) : Bool :=
        let gCode := swapNat M.tm.blank.val (rightNatOf M (max 1 S_eff) c % 2 ^ atmSymExp M)
        let pr := tapeChildParams M c.state.val (optBoolCode x[c.ihead]?) gCode idx
        let u' := tapeApplyAction M x.length B_s (rightNatOf M (max 1 S_eff) c) (leftNatOf M c)
          c.whead c.ihead (2 ^ atmSymExp M) pr
        (tapeATMGrid M T_eff S_eff x).eval tRest (fun _ => ⟨u',
          tapeApplyAction_lt M (Nat.two_pow_pos _) _⟩)
      (tapeATMGrid M T_eff S_eff x).eval (tRest + rem) (fun _ => ⟨u, hu⟩) = true ↔
        if M.tm.mode c.state = .univ then ∀ j < 2 ^ rem, childVal (2 ^ rem * b + j) = true
        else ∃ j < 2 ^ rem, childVal (2 ^ rem * b + j) = true := by
  intro rem; induction rem with
  | zero => intro h; omega
  | succ rem' ih =>
    intro _ hbound b hb B_s ph u hu childVal
    have hup := tapeUnpack_pack M (rightNatOf_lt M _ c hc) (leftNatOf_lt M (max 1 S_eff) c hc)
      (whead_lt_B_s M (S := max 1 S_eff) (w := c.whead) (by unfold TCfg.size at hc; omega))
      (Nat.lt_succ_of_le hih) c.state.isLt (show ph < atmBranchDepth M by omega)
      (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))) (hf := 0)
    have hb2_0 : 2 * b < 2 ^ (atmBranchDepth M - rem') := by
      rw [show atmBranchDepth M - rem' = (atmBranchDepth M - (rem' + 1)) + 1 by omega, pow_succ]; omega
    have hb2_1 : 2 * b + 1 < 2 ^ (atmBranchDepth M - rem') := by
      rw [show atmBranchDepth M - rem' = (atmBranchDepth M - (rem' + 1)) + 1 by omega, pow_succ]; omega
    have hmode_eq : (tapeATMGrid M T_eff S_eff x).mode (tRest + rem') (fun _ => ⟨u, hu⟩) =
        if M.tm.mode c.state = .univ then .forallMode else .existsMode := by
      dsimp [tapeATMGrid]; unfold tapeStepPure; rw [hup]
      rcases hact with he | hu'
      · by_cases hph1 : ph + 1 = atmBranchDepth M <;> simp [he, c.state.isLt, hph1]
      · by_cases hph1 : ph + 1 = atmBranchDepth M <;> simp [hu', c.state.isLt, hph1]
    have heval_step : (tapeATMGrid M T_eff S_eff x).eval (tRest + (rem' + 1)) (fun _ => ⟨u, hu⟩) =
        if M.tm.mode c.state = .univ then
          (tapeATMGrid M T_eff S_eff x).eval (tRest + rem')
            ((tapeATMGrid M T_eff S_eff x).leftNext (tRest + rem') (fun _ => ⟨u, hu⟩)) &&
          (tapeATMGrid M T_eff S_eff x).eval (tRest + rem')
            ((tapeATMGrid M T_eff S_eff x).rightNext (tRest + rem') (fun _ => ⟨u, hu⟩))
        else
          (tapeATMGrid M T_eff S_eff x).eval (tRest + rem')
            ((tapeATMGrid M T_eff S_eff x).leftNext (tRest + rem') (fun _ => ⟨u, hu⟩)) ||
          (tapeATMGrid M T_eff S_eff x).eval (tRest + rem')
            ((tapeATMGrid M T_eff S_eff x).rightNext (tRest + rem') (fun _ => ⟨u, hu⟩)) := by
      rw [show tRest + (rem' + 1) = (tRest + rem') + 1 by ring, AltGridMachine.eval, hmode_eq]
      by_cases hu' : M.tm.mode c.state = .univ <;> simp [hu']
    have hbool_iff : ∀ (l r : Bool) (A B : ℕ → Bool) (k : ℕ),
        (l = true ↔ (if M.tm.mode c.state = .univ then ∀ j < 2 ^ k, A j = true else ∃ j < 2 ^ k, A j = true)) →
        (r = true ↔ (if M.tm.mode c.state = .univ then ∀ j < 2 ^ k, B j = true else ∃ j < 2 ^ k, B j = true)) →
        ((if M.tm.mode c.state = .univ then l && r else l || r) = true ↔
          if M.tm.mode c.state = .univ then
            ∀ j < 2 ^ (k + 1), (if j < 2 ^ k then A j else B (j - 2 ^ k)) = true
          else ∃ j < 2 ^ (k + 1), (if j < 2 ^ k then A j else B (j - 2 ^ k)) = true) := by
      intro l r A B k hl hr
      have hex : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      by_cases hu' : M.tm.mode c.state = .univ
      · simp only [hu', ↓reduceIte, Bool.and_eq_true] at hl hr ⊢; rw [hl, hr]
        exact ⟨fun ⟨hA, hB⟩ j hj => by
            split_ifs with h
            · exact hA j h
            · exact hB (j - 2 ^ k) (by rw [hex] at hj; omega),
               fun hall => ⟨fun j hj => by simpa [hj] using hall j (by rw [hex]; omega),
                            fun j hj => by simpa [show ¬ (2 ^ k + j < 2 ^ k) by omega,
                              show 2 ^ k + j - 2 ^ k = j by omega] using hall (2 ^ k + j) (by rw [hex]; omega)⟩⟩
      · simp only [hu', ↓reduceIte, Bool.or_eq_true] at hl hr ⊢; rw [hl, hr]
        exact ⟨by rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
                  · exact ⟨j, by rw [hex]; omega, by simpa [hj] using h⟩
                  · exact ⟨2 ^ k + j, by rw [hex]; omega, by simpa [show ¬ (2 ^ k + j < 2 ^ k) by omega] using h⟩,
               by rintro ⟨j, hj, h⟩; by_cases hj' : j < 2 ^ k
                  · exact Or.inl ⟨j, hj', by simpa [hj'] using h⟩
                  · exact Or.inr ⟨j - 2 ^ k, by rw [hex] at hj; omega, by simpa [hj'] using h⟩⟩
    cases rem' with
    | zero =>
      have hph_last : ph + 1 = atmBranchDepth M := by omega
      have hb0m : (2 * b) % 2 ^ atmBranchDepth M = 2 * b := Nat.mod_eq_of_lt (by simpa using hb2_0)
      have hb1m : (2 * b + 1) % 2 ^ atmBranchDepth M = 2 * b + 1 := Nat.mod_eq_of_lt (by simpa using hb2_1)
      have hl_fn : (tapeATMGrid M T_eff S_eff x).leftNext tRest (fun _ => ⟨u, hu⟩) = fun _ =>
          ⟨tapeApplyAction M x.length B_s (rightNatOf M (max 1 S_eff) c) (leftNatOf M c)
            c.whead c.ihead (2 ^ atmSymExp M) (tapeChildParams M c.state.val (optBoolCode x[c.ihead]?)
              (swapNat M.tm.blank.val (rightNatOf M (max 1 S_eff) c % 2 ^ atmSymExp M)) (2 * b)),
           tapeApplyAction_lt M (Nat.two_pow_pos _) _⟩ := by
        funext _; ext; dsimp [tapeATMGrid, B_s]; unfold tapeStepPure; rw [hup]
        rcases hact with he | hu'
        · simp [he, c.state.isLt, hph_last, hb0m]
        · simp [hu', c.state.isLt, hph_last, hb0m]
      have hr_fn : (tapeATMGrid M T_eff S_eff x).rightNext tRest (fun _ => ⟨u, hu⟩) = fun _ =>
          ⟨tapeApplyAction M x.length B_s (rightNatOf M (max 1 S_eff) c) (leftNatOf M c)
            c.whead c.ihead (2 ^ atmSymExp M) (tapeChildParams M c.state.val (optBoolCode x[c.ihead]?)
              (swapNat M.tm.blank.val (rightNatOf M (max 1 S_eff) c % 2 ^ atmSymExp M)) (2 * b + 1)),
           tapeApplyAction_lt M (Nat.two_pow_pos _) _⟩ := by
        funext _; ext; dsimp [tapeATMGrid, B_s]; unfold tapeStepPure; rw [hup]
        rcases hact with he | hu'
        · simp [he, c.state.isLt, hph_last, hb1m]
        · simp [hu', c.state.isLt, hph_last, hb1m]
      rw [heval_step, show tRest + 0 = tRest by omega, hl_fn, hr_fn]
      have hjoin := hbool_iff (childVal (2 * b)) (childVal (2 * b + 1)) (fun _ => childVal (2 * b))
        (fun _ => childVal (2 * b + 1)) 0 (by simp) (by simp)
      refine hjoin.trans ?_
      have heq : ∀ j < 2 ^ 1, (if j < 2 ^ 0 then childVal (2 * b) else childVal (2 * b + 1)) =
          childVal (2 ^ 1 * b + j) := fun j hj => by
        have hj2 : j = 0 ∨ j = 1 := by omega
        rcases hj2 with rfl | rfl <;> simp [show 2 * b + 1 = 2 ^ 1 * b + 1 by omega]
      by_cases hu' : M.tm.mode c.state = .univ
      · simp only [hu', ↓reduceIte]
        exact ⟨fun h j hj => heq j hj ▸ h j hj, fun h j hj => heq j hj ▸ h j hj⟩
      · simp only [hu', ↓reduceIte, Bool.false_eq_true]
        exact ⟨fun ⟨j, hj, hv⟩ => ⟨j, hj, heq j hj ▸ hv⟩,
          fun ⟨j, hj, hv⟩ => ⟨j, hj, (heq j hj).symm ▸ hv⟩⟩
    | succ rem'' =>
      have hph1 : ph + 1 = atmBranchDepth M - (rem'' + 1) := by omega
      have hph1_ne : atmBranchDepth M - (rem'' + 1) ≠ atmBranchDepth M := by omega
      have hb0m : (2 * b) % 2 ^ atmBranchDepth M = 2 * b :=
        Nat.mod_eq_of_lt (lt_of_lt_of_le hb2_0 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)))
      have hb1m : (2 * b + 1) % 2 ^ atmBranchDepth M = 2 * b + 1 :=
        Nat.mod_eq_of_lt (lt_of_lt_of_le hb2_1 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)))
      have hl_fn : (tapeATMGrid M T_eff S_eff x).leftNext (tRest + (rem'' + 1)) (fun _ => ⟨u, hu⟩) =
          fun _ => ⟨tapePackState M x.length B_s (rightNatOf M (max 1 S_eff) c) (leftNatOf M c)
            c.whead c.ihead c.state.val (atmBranchDepth M - (rem'' + 1)) (2 * b) 0,
            tapePackState_lt M (rightNatOf_lt M _ c hc) (leftNatOf_lt M _ c hc)
              (whead_lt_B_s M (S := max 1 S_eff) (w := c.whead) (by unfold TCfg.size at hc; omega))
              (Nat.lt_succ_of_le hih) c.state.isLt (ph := atmBranchDepth M - (rem'' + 1))
              (by omega)
              (lt_of_lt_of_le hb2_0 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)))
              (hf := 0) (by decide)⟩ := by
        funext _; ext; dsimp [tapeATMGrid, B_s]; unfold tapeStepPure; rw [hup]
        rcases hact with he | hu'
        · simp [he, c.state.isLt, hph1, hph1_ne, hb0m]
        · simp [hu', c.state.isLt, hph1, hph1_ne, hb0m]
      have hr_fn : (tapeATMGrid M T_eff S_eff x).rightNext (tRest + (rem'' + 1)) (fun _ => ⟨u, hu⟩) =
          fun _ => ⟨tapePackState M x.length B_s (rightNatOf M (max 1 S_eff) c) (leftNatOf M c)
            c.whead c.ihead c.state.val (atmBranchDepth M - (rem'' + 1)) (2 * b + 1) 0,
            tapePackState_lt M (rightNatOf_lt M _ c hc) (leftNatOf_lt M _ c hc)
              (whead_lt_B_s M (S := max 1 S_eff) (w := c.whead) (by unfold TCfg.size at hc; omega))
              (Nat.lt_succ_of_le hih) c.state.isLt (ph := atmBranchDepth M - (rem'' + 1))
              (by omega)
              (lt_of_lt_of_le hb2_1 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)))
              (hf := 0) (by decide)⟩ := by
        funext _; ext; dsimp [tapeATMGrid, B_s]; unfold tapeStepPure; rw [hup]
        rcases hact with he | hu'
        · simp [he, c.state.isLt, hph1, hph1_ne, hb1m]
        · simp [hu', c.state.isLt, hph1, hph1_ne, hb1m]
      rw [heval_step, hl_fn, hr_fn]
      have hjoin := hbool_iff _ _
        (fun j => childVal (2 ^ (rem'' + 1) * (2 * b) + j))
        (fun j => childVal (2 ^ (rem'' + 1) * (2 * b + 1) + j))
        (rem'' + 1) (ih (by omega) (by omega) (2 * b) hb2_0) (ih (by omega) (by omega) (2 * b + 1) hb2_1)
      refine hjoin.trans ?_
      have hex : 2 ^ (rem'' + 2) = 2 * 2 ^ (rem'' + 1) := by rw [pow_succ, mul_comm]
      have heq : ∀ j < 2 ^ (rem'' + 2),
          (if j < 2 ^ (rem'' + 1) then childVal (2 ^ (rem'' + 1) * (2 * b) + j)
           else childVal (2 ^ (rem'' + 1) * (2 * b + 1) + (j - 2 ^ (rem'' + 1)))) =
          childVal (2 ^ (rem'' + 2) * b + j) := fun j hj => by
        by_cases hj' : j < 2 ^ (rem'' + 1)
        · simp only [hj', ↓reduceIte]; congr 1; rw [hex]; ring
        · simp only [hj', ↓reduceIte]; congr 1
          have hle : 2 ^ (rem'' + 1) ≤ j := Nat.le_of_not_lt hj'
          calc 2 ^ (rem'' + 1) * (2 * b + 1) + (j - 2 ^ (rem'' + 1))
              = 2 * 2 ^ (rem'' + 1) * b + 2 ^ (rem'' + 1) + (j - 2 ^ (rem'' + 1)) := by ring
            _ = 2 ^ (rem'' + 2) * b + j := by rw [hex]; omega
      by_cases hu' : M.tm.mode c.state = .univ
      · simp only [hu', ↓reduceIte]
        exact ⟨fun h j hj => heq j hj ▸ h j hj, fun h j hj => (heq j hj).symm ▸ h j hj⟩
      · simp only [hu', ↓reduceIte, Bool.false_eq_true]
        exact ⟨fun ⟨j, hj, hv⟩ => ⟨j, hj, heq j hj ▸ hv⟩,
          fun ⟨j, hj, hv⟩ => ⟨j, hj, (heq j hj).symm ▸ hv⟩⟩

/-- Exact simulation correspondence between `(tapeATMGrid M T_eff S_eff x).eval` and `(M.tm.toATM x).eval`. -/
theorem tapeATMGrid_eval_eq (M : ClockedTapeATM) (T_eff S_eff : ℕ) (x : Word)
    (hSpace : (M.tm.toATM x).SpaceBound TCfg.size (max 1 S_eff) M.tm.init) :
    ∀ (t k : ℕ) (c : TCfg (Fin (M.q + 1)) (Fin (M.γ + 1)))
      (hr : (M.tm.toATM x).Reach k M.tm.init c) (hih : c.ihead ≤ x.length)
      (_hH : (M.tm.toATM x).HaltsIn t c),
      let B_s := 2 ^ (atmSymExp M * max 1 S_eff); let hc := hSpace k c hr
      let u := tapePackState M x.length B_s (rightNatOf M (max 1 S_eff) c) (leftNatOf M c)
        c.whead c.ihead c.state.val 0 0 0
      (tapeATMGrid M T_eff S_eff x).eval (atmBranchDepth M * t) (fun _ => ⟨u,
        tapePackState_lt M (rightNatOf_lt M _ c hc) (leftNatOf_lt M _ c hc)
          (whead_lt_B_s M (S := max 1 S_eff) (w := c.whead) (by unfold TCfg.size at hc; omega))
          (Nat.lt_succ_of_le hih) c.state.isLt (atmBranchDepth_pos M) (Nat.two_pow_pos _) (by decide)⟩) =
        (M.tm.toATM x).eval t c := by
  intro t; induction t with
  | zero =>
    intro k c hr hih _ B_s hc u
    rw [Nat.mul_zero, AltGridMachine.eval, ATM.eval]
    have hup := tapeUnpack_pack M (rightNatOf_lt M _ c hc) (leftNatOf_lt M (max 1 S_eff) c hc)
      (whead_lt_B_s M (S := max 1 S_eff) (w := c.whead) (by unfold TCfg.size at hc; omega))
      (Nat.lt_succ_of_le hih) c.state.isLt (atmBranchDepth_pos M) (Nat.two_pow_pos _) (hf := 0)
    dsimp only [tapeATMGrid, tapeLeafPure]; rw [hup]
    cases hm : M.tm.mode c.state <;> simp [TapeATM.toATM, hm, c.state.isLt]
  | succ t ih =>
    intro k c hr hih hH B_s hc u
    by_cases hm_ar : M.tm.mode c.state = .acc ∨ M.tm.mode c.state = .rej
    · rw [tapeGrid_accRejLoop M T_eff S_eff x hc hih hm_ar]
      rcases hm_ar with ha | hrej
      · simp [ATM.eval, TapeATM.toATM, ha]
      · simp [ATM.eval, TapeATM.toATM, hrej]
    · have hact : M.tm.mode c.state = .exist ∨ M.tm.mode c.state = .univ := by
        cases h : M.tm.mode c.state <;> simp_all
      have hHsub : ∀ d ∈ (M.tm.toATM x).next c, (M.tm.toATM x).HaltsIn t d := by
        unfold ATM.HaltsIn at hH
        rcases hH with ha | hrej | hrest
        · exfalso; exact hm_ar (Or.inl (by simpa [TapeATM.toATM] using ha))
        · exfalso; exact hm_ar (Or.inr (by simpa [TapeATM.toATM] using hrej))
        · exact hrest
      have hcW : c.whead < max 1 S_eff := by unfold TCfg.size at hc; omega
      have hg_code : swapNat M.tm.blank.val (rightNatOf M (max 1 S_eff) c % 2 ^ atmSymExp M) =
          (c.tape.getD c.whead M.tm.blank).val := by
        have hrm : rightNatOf M (max 1 S_eff) c % 2 ^ atmSymExp M = tapeCell M c c.whead := by
          unfold rightNatOf; rw [tapePowVal_mod (by omega) (tapeCell_lt M c c.whead)]; simp
        rw [hrm, tapeCell, swapNat_invol]
      have hds_eq : atmDeltaAt M c.state.val (optBoolCode x[c.ihead]?)
          (swapNat M.tm.blank.val (rightNatOf M (max 1 S_eff) c % 2 ^ atmSymExp M)) =
          M.tm.delta c.state x[c.ihead]? (c.tape.getD c.whead M.tm.blank) := by
        rw [atmDeltaAt_optBoolCode M c.state.isLt (by rw [hg_code]; exact (c.tape.getD _ _).isLt)]
        congr 1; ext; exact hg_code
      have htree := tapeGrid_branchTree M T_eff S_eff x hc hih hact (tRest := atmBranchDepth M * t)
        (atmBranchDepth M) (atmBranchDepth_pos M) le_rfl 0 (Nat.two_pow_pos _)
      have ht_eq : atmBranchDepth M * (t + 1) = atmBranchDepth M * t + atmBranchDepth M := by ring
      have hcfg_eq :
          (fun _ : Fin 1 =>
            (⟨u, tapePackState_lt M (rightNatOf_lt M _ c hc) (leftNatOf_lt M _ c hc)
              (whead_lt_B_s M (S := max 1 S_eff) (w := c.whead) (by unfold TCfg.size at hc; omega))
              (Nat.lt_succ_of_le hih) c.state.isLt (atmBranchDepth_pos M) (Nat.two_pow_pos _) (by decide)⟩ :
              Fin (atmSizeCoeff M * ((x.length + 1) * (2 ^ (atmSymExp M * max 1 S_eff)) ^ 3)))) =
          (fun _ : Fin 1 =>
            ⟨tapePackState M x.length B_s (rightNatOf M (max 1 S_eff) c) (leftNatOf M c)
              c.whead c.ihead c.state.val (atmBranchDepth M - atmBranchDepth M) 0 0,
              tapePackState_lt M (rightNatOf_lt M _ c hc) (leftNatOf_lt M _ c hc)
                (whead_lt_B_s M (S := max 1 S_eff) (w := c.whead) (by unfold TCfg.size at hc; omega))
                (Nat.lt_succ_of_le hih) c.state.isLt (ph := atmBranchDepth M - atmBranchDepth M)
                (by rw [Nat.sub_self]; exact atmBranchDepth_pos M)
                (Nat.two_pow_pos (atmBranchDepth M))
                (by decide)⟩) := by
        funext _; apply Fin.ext; simp only [u, Nat.sub_self]
      have hLHS_eq :
          (tapeATMGrid M T_eff S_eff x).eval (atmBranchDepth M * (t + 1)) (fun _ => ⟨u,
            tapePackState_lt M (rightNatOf_lt M _ c hc) (leftNatOf_lt M _ c hc)
              (whead_lt_B_s M (S := max 1 S_eff) (w := c.whead) (by unfold TCfg.size at hc; omega))
              (Nat.lt_succ_of_le hih) c.state.isLt (atmBranchDepth_pos M) (Nat.two_pow_pos _) (by decide)⟩) =
          (tapeATMGrid M T_eff S_eff x).eval (atmBranchDepth M * t + atmBranchDepth M) (fun _ =>
            ⟨tapePackState M x.length B_s (rightNatOf M (max 1 S_eff) c) (leftNatOf M c)
              c.whead c.ihead c.state.val (atmBranchDepth M - atmBranchDepth M) 0 0,
              tapePackState_lt M (rightNatOf_lt M _ c hc) (leftNatOf_lt M _ c hc)
                (whead_lt_B_s M (S := max 1 S_eff) (w := c.whead) (by unfold TCfg.size at hc; omega))
                (Nat.lt_succ_of_le hih) c.state.isLt (ph := atmBranchDepth M - atmBranchDepth M)
                (by rw [Nat.sub_self]; exact atmBranchDepth_pos M)
                (Nat.two_pow_pos (atmBranchDepth M))
                (by decide)⟩) := congrArg₂ (tapeATMGrid M T_eff S_eff x).eval ht_eq hcfg_eq
      rw [hLHS_eq, Bool.eq_iff_iff]
      refine htree.trans ?_
      have hsimp_mul : ∀ j : ℕ, 2 ^ atmBranchDepth M * 0 + j = j := fun j => by omega
      simp_rw [hsimp_mul]
      set ds := M.tm.delta c.state x[c.ihead]? (c.tape.getD c.whead M.tm.blank)
      have hact_tm : (M.tm.toATM x).mode c = M.tm.mode c.state := rfl
      have hIsAct : ((M.tm.toATM x).mode c).IsActive := by rw [hact_tm]; exact hact
      have hChild_eval : ∀ (j : ℕ) (hlen0 : ds.length ≠ 0),
          let tr := ds[min j (ds.length - 1)]'(by omega)
          let pr := tapeChildParams M c.state.val (optBoolCode x[c.ihead]?)
            (swapNat M.tm.blank.val (rightNatOf M (max 1 S_eff) c % 2 ^ atmSymExp M)) j
          let u' := tapeApplyAction M x.length B_s (rightNatOf M (max 1 S_eff) c) (leftNatOf M c)
            c.whead c.ihead (2 ^ atmSymExp M) pr
          (tapeATMGrid M T_eff S_eff x).eval (atmBranchDepth M * t)
            (fun _ => ⟨u', tapeApplyAction_lt M (Nat.two_pow_pos _) _⟩) =
            (M.tm.toATM x).eval t (M.tm.applyTr x.length c tr) := by
        intro j hlen0 tr pr u'
        have htr_mem : tr ∈ ds := List.getElem_mem (by omega)
        have hnxt : M.tm.applyTr x.length c tr ∈ (M.tm.toATM x).next c := by
          dsimp [TapeATM.toATM]; exact List.mem_map_of_mem htr_mem
        have hr' := (M.tm.toATM x).reach_snoc hr hIsAct hnxt
        have hpr : pr = (0, tr.1.val, swapNat M.tm.blank.val tr.2.1.val, dirCode tr.2.2.1, dirCode tr.2.2.2) := by
          dsimp only [pr]; unfold tapeChildParams; simp only [hds_eq, hlen0, ↓reduceDIte]; rfl
        have hact_eq := tapeApplyAction_matches_applyTr M c tr hc (hSpace (k + 1) _ hr')
        have hih_rec := ih (k + 1) _ hr' (M.tm.ihead_succ_le x hnxt) (hHsub _ hnxt)
        have hf : u' = tapePackState M x.length B_s
            (rightNatOf M (max 1 S_eff) (M.tm.applyTr x.length c tr))
            (leftNatOf M (M.tm.applyTr x.length c tr))
            (M.tm.applyTr x.length c tr).whead
            (M.tm.applyTr x.length c tr).ihead tr.1.val 0 0 0 := by
          dsimp [u']; rw [hpr, hact_eq]
        simp_rw [hf]; exact hih_rec
      by_cases hlen0 : ds.length = 0
      · have hnil : ds = [] := List.length_eq_zero_iff.mp hlen0
        have hds_len0 : (atmDeltaAt M c.state.val (optBoolCode x[c.ihead]?)
            (swapNat M.tm.blank.val (rightNatOf M (max 1 S_eff) c % 2 ^ atmSymExp M))).length = 0 := by
          rw [hds_eq]; exact hlen0
        have hloop := fun (hv : ℕ) (hv1 : hv = 1 ∨ hv = 2) =>
          tapeGrid_haltLoop M T_eff S_eff x (atmBranchDepth M * t)
            (tapePackState M x.length B_s 0 0 0 0 0 0 0 hv)
            (tapePackState_lt M (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
              (Nat.succ_pos _) (Nat.succ_pos _) (atmBranchDepth_pos M) (Nat.two_pow_pos _) (by omega))
            (by rw [tapeUnpack_pack M (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
              (Nat.succ_pos _) (Nat.succ_pos _) (atmBranchDepth_pos M) (Nat.two_pow_pos _)]; exact hv1)
        rcases hact with he | hu'
        · simp only [he, Nat.zero_add, Bool.false_eq_true, ↓reduceIte, ATM.eval, TapeATM.toATM,
            List.any_map, List.any_eq_true]
          refine ⟨fun ⟨j, _, hcv⟩ => ?_, fun ⟨tr, htr, _⟩ => by
            have htr' : tr ∈ ds := htr
            rw [hnil] at htr'; cases htr'⟩
          have hpr : tapeChildParams M c.state.val (optBoolCode x[c.ihead]?)
              (swapNat M.tm.blank.val (rightNatOf M (max 1 S_eff) c % 2 ^ atmSymExp M)) j = (2, 0, 0, 1, 1) := by
            unfold tapeChildParams; simp [hds_len0, he]
          have heq := hloop 2 (Or.inr rfl)
          rw [tapeUnpack_pack M (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
            (Nat.succ_pos _) (Nat.succ_pos _) (atmBranchDepth_pos M) (Nat.two_pow_pos _)] at heq
          have hfn : (fun _ : Fin 1 => (⟨tapeApplyAction M x.length B_s (rightNatOf M (max 1 S_eff) c)
              (leftNatOf M c) c.whead c.ihead (2 ^ atmSymExp M)
              (tapeChildParams M c.state.val (optBoolCode x[c.ihead]?)
                (swapNat M.tm.blank.val (rightNatOf M (max 1 S_eff) c % 2 ^ atmSymExp M)) j),
              tapeApplyAction_lt M (Nat.two_pow_pos _) _⟩ : Fin _)) =
              (fun _ : Fin 1 => ⟨tapePackState M x.length B_s 0 0 0 0 0 0 0 2,
                tapePackState_lt M (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
                  (Nat.succ_pos _) (Nat.succ_pos _) (atmBranchDepth_pos M) (Nat.two_pow_pos _)
                  (by omega)⟩) := by
            funext _; apply Fin.ext; rw [hpr]; simp [tapeApplyAction]
          rw [hfn, heq] at hcv; simp at hcv
        · simp only [hu', Nat.zero_add, ↓reduceIte, ATM.eval, TapeATM.toATM,
            List.all_map, List.all_eq_true]
          refine iff_of_true (fun j _ => ?_) (fun tr htr => by
            have htr' : tr ∈ ds := htr
            rw [hnil] at htr'; cases htr')
          have hpr : tapeChildParams M c.state.val (optBoolCode x[c.ihead]?)
              (swapNat M.tm.blank.val (rightNatOf M (max 1 S_eff) c % 2 ^ atmSymExp M)) j = (1, 0, 0, 1, 1) := by
            unfold tapeChildParams; simp [hds_len0, hu', c.state.isLt]
          have heq := hloop 1 (Or.inl rfl)
          rw [tapeUnpack_pack M (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
            (Nat.succ_pos _) (Nat.succ_pos _) (atmBranchDepth_pos M) (Nat.two_pow_pos _)] at heq
          have hfn : (fun _ : Fin 1 => (⟨tapeApplyAction M x.length B_s (rightNatOf M (max 1 S_eff) c)
              (leftNatOf M c) c.whead c.ihead (2 ^ atmSymExp M)
              (tapeChildParams M c.state.val (optBoolCode x[c.ihead]?)
                (swapNat M.tm.blank.val (rightNatOf M (max 1 S_eff) c % 2 ^ atmSymExp M)) j),
              tapeApplyAction_lt M (Nat.two_pow_pos _) _⟩ : Fin _)) =
              (fun _ : Fin 1 => ⟨tapePackState M x.length B_s 0 0 0 0 0 0 0 1,
                tapePackState_lt M (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
                  (Nat.succ_pos _) (Nat.succ_pos _) (atmBranchDepth_pos M) (Nat.two_pow_pos _)
                  (by omega)⟩) := by
            funext _; apply Fin.ext; rw [hpr]; simp [tapeApplyAction]
          rw [hfn, heq]; decide
      · have hlen_max : ds.length ≤ 2 ^ atmBranchDepth M := by
          rw [← hds_eq]; exact atmDeltaAt_length_le_pow M c.state.isLt
            (by cases hx : x[c.ihead]? with | none => simp [optBoolCode] | some b => cases b <;> simp [optBoolCode])
            (by rw [hg_code]; exact (c.tape.getD _ _).isLt)
        have hds_pos : 0 < ds.length := Nat.pos_of_ne_zero hlen0
        have hmin : ∀ j, min j (ds.length - 1) < ds.length := fun j =>
          lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hds_pos Nat.zero_lt_one)
        rcases hact with he | hu'
        · simp only [he, Nat.zero_add, Bool.false_eq_true, ↓reduceIte, ATM.eval, TapeATM.toATM,
            List.any_map, List.any_eq_true]
          refine ⟨fun ⟨j, _, hcv⟩ => ?_, fun ⟨tr, htr_mem, hev⟩ => ?_⟩
          · have hmem : ds[min j (ds.length - 1)]'(hmin j) ∈ ds := List.getElem_mem (hmin j)
            exact ⟨_, hmem, (hChild_eval j hlen0).symm.trans hcv⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htr_mem
            have hj' : j < ds.length := hj
            refine ⟨j, lt_of_lt_of_le hj' hlen_max, ?_⟩
            have hc_eq := hChild_eval j hlen0
            have hfin : (⟨min j (ds.length - 1), hmin j⟩ : Fin ds.length) = ⟨j, hj'⟩ :=
              Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt hj'))
            have htr_eq : ds[min j (ds.length - 1)]'(hmin j) = ds[j]'hj' :=
              congrArg (fun p : Fin ds.length => ds[p.1]'p.2) hfin
            rw [htr_eq] at hc_eq; exact hc_eq.trans hev
        · simp only [hu', Nat.zero_add, ↓reduceIte, ATM.eval, TapeATM.toATM,
            List.all_map, List.all_eq_true]
          refine ⟨fun hall tr htr_mem => ?_, fun hall j _ => ?_⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htr_mem
            have hj' : j < ds.length := hj
            have hc_eq := hChild_eval j hlen0
            have hfin : (⟨min j (ds.length - 1), hmin j⟩ : Fin ds.length) = ⟨j, hj'⟩ :=
              Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt hj'))
            have htr_eq : ds[min j (ds.length - 1)]'(hmin j) = ds[j]'hj' :=
              congrArg (fun p : Fin ds.length => ds[p.1]'p.2) hfin
            rw [htr_eq] at hc_eq
            exact hc_eq.symm.trans (hall j (lt_of_lt_of_le hj' hlen_max))
          · have hmem : ds[min j (ds.length - 1)]'(hmin j) ∈ ds := List.getElem_mem (hmin j)
            exact (hChild_eval j hlen0).trans (hall _ hmem)

end TapeATMGridPure

end PNP.ClockedFL93TapeATMToGridCore
