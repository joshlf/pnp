/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedFL93TapeATMToGridCore

/-!
# Clocked Fortnow-Lund (1993) Pure `RuzzoATM` Register Packing and Alternating Grid

This module packs every configuration of a random-access alternating bit-register machine
(`RuzzoATM`) into a single natural number below `ruzzoSizeCoeff M * ((n + 1) * B_s ^ m)` and
builds the width-`1` alternating grid machine `ruzzoATMGrid` whose evaluation agrees exactly with
`RuzzoATM.eval` (`ruzzoATMGrid_eval_eq`). The log-space compilation of this grid into a
`UniformGridSpec` lives in `PNP.ClockedFL93RuzzoATISPToIPCore`.

Primary archival references:
- Lance Fortnow and Carsten Lund, *"Interactive proof systems and alternating time-space
  complexity"*, *Theoret. Comput. Sci.* **113**(1):55-73 (1993),
  `doi:10.1016/0304-3975(93)90210-k`.
- Walter L. Ruzzo, *"On uniform circuit complexity"*, *J. Comput. System Sci.* **22**(3):365-383
  (1981), `doi:10.1016/0022-0000(81)90038-6`.

## Main Results

- Radix packing `packListNat` / `unpackListNat` with exact round-trip and bound lemmas.
- `ruzzoPackState`, `ruzzoUnpackState`, `ruzzoUnpack_pack`, and `ruzzoPackState_lt`.
- The pure transition `ruzzoStepPure`, leaf predicate `ruzzoLeafPure`, and grid `ruzzoATMGrid`.
- `ruzzoATMGrid_eval_eq`: exact simulation correspondence with `RuzzoATM.eval`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedFL93RuzzoATMGridCore

open scoped BigOperators
open PNP.HeytingRefutationLattice (Word)
open PNP.Ruzzo81UniformCircuitCore
  (bitWidth bitWidth_pos lt_two_pow_bitWidth Instr StepKind Cfg updateReg updateReg_same updateReg_ne
    RuzzoATM RuzzoATM.stepNext RuzzoATM.eval RuzzoATM.HaltsIn RuzzoATM.SpaceBoundedRun initWordCfg
    RuzzoATM.haltsIn_mono RuzzoATM.eval_eq_of_haltsIn RuzzoATM.spaceBoundedRun_mono_space
    RuzzoATM.spaceBoundedRun_mono_fuel_of_haltsIn InATISP)
open PNP.FL93PublicCoinInteractiveCore (AltMode AltGridMachine)
open PNP.FL93InteractiveAlternationTheorem
  (logLen logLen_ge_two clog_two_mono clog_two_mul_le clog_two_pow_le clog_two_le_self)
open PNP.ClockedFL93InteractiveAndATISPRepair
  (WProg WRes maxRegVal regs_le_maxRegVal maxRegVal_le_iff InClockedRuzzoNCk)
open PNP.ClockedFL93LogSpaceArithCore
  (uL sL WRuns WRuns.mono WRuns.seq_step NoHighScratch NoHighScratch.mono NoHighScratch.seq
    UserUpd UserPreserved
    wConstU wConstU_wf wConstU_nhs wConstU_runs
    wCopyU wCopyU_wf wCopyU_nhs wCopyU_runs
    wAddU wAddU_wf wAddU_nhs wAddU_runs
    wSubU wSubU_wf wSubU_nhs wSubU_runs
    wMulU wMulU_wf wMulU_nhs wMulU_runs
    wDivModU wDivModU_wf wDivModU_nhs wDivModU_runs
    wClog2U wClog2U_wf wClog2U_nhs wClog2U_runs
    wIfZeroU wIfZeroU_wf wIfZeroU_nhs wIfZeroU_runs
    wIfEqU wIfEqU_wf wIfEqU_nhs wIfEqU_runs
    wSwitchU wSwitchU_wf wSwitchU_nhs wSwitchU_runs
    encInputPrefix encInputPrefix_length optBoolCode
    wReadInputBitU wReadInputBitU_wf wReadInputBitU_nhs wReadInputBitU_runs)
open PNP.ClockedFL93PublicCoinIPTheorem
  (uL_ne_sL sL_ne_uL uL_injective userUpd_self userUpd_ne userUpd_val_ne
    ParamExpr ParamExpr.eval ParamExpr.peakBound ParamExpr.stepBound
    logLenExpr logLenExpr_eval chunkBits
    InClockedPublicCoinIP InClockedPublicCoinIP_Perfect inClockedPublicCoinIP_mono)
open PNP.ClockedFL93GridVerifierCore (UniformGridSpec UniformGridSpec.Valid)
open PNP.UniformCircuitComplexityRuzzo81Atlas (uniform_nck_uEStar_subset_atisp)
open PNP.ClockedFL93TapeATMToGridCore
  (WRuns.monoSB PresBelow presBelow_refl presBelow_trans presBelow_mono
    presBelow_of_userUpd presBelow_of_userPreserved presBelow_eq
    wConstU_below wCopyU_below wAddU_below wSubU_below wMulU_below wDivModU_below wClog2U_below
    wDivModConstU wDivModConstU_wf wDivModConstU_nhs wDivModConstU_runs wDivModConstU_runs_keep
    wMulConstU wMulConstU_wf wMulConstU_nhs wMulConstU_runs wMulConstU_runs_keep
    wAddConstU wAddConstU_wf wAddConstU_nhs wAddConstU_runs
    wPow2U wPow2U_wf wPow2U_nhs wPow2U_runs
    RadixSpec RadixSpec.val wUnpackList wUnpackList_wf wUnpackList_nhs wUnpackList_runs unpackVals
    wPackList wPackList_wf wPackList_nhs wPackList_runs packFoldVal packFoldVal_pos_mono
    clog2_two_pow logLen_le two_pow_logLen_le bitWidth_le_logLen clog2_poly_le_logLen
    logLenExpr_bounds mul_logLenExpr_bounds mul_pow_logLenExpr_bounds
    uniformGridSpec_poly_logspace_ip atispPowExpr atispPowExpr_bounds
    atispSizeExpr atispSizeExpr_bounds mulConstExpr_bounds uniformGridSpec_atisp_ip
    div_mod_pack_step)

/-! ## Section 1: Pure `RuzzoATM` Register Packing and `ruzzoATMGrid` Correspondence -/

/-- Pointwise description of `List.getD` after `List.set` on natural-number lists. -/
theorem getD_set_nat (v dflt : ℕ) :
    ∀ (ds : List ℕ) (k i : ℕ),
      (ds.set k v).getD i dflt = if i = k ∧ i < ds.length then v else ds.getD i dflt
  | [], _, _ => by simp
  | _ :: ds, 0, 0 => by simp
  | _ :: ds, 0, i + 1 => by simp [List.getD_eq_getElem?_getD]
  | _ :: ds, k + 1, 0 => by simp
  | _ :: ds, k + 1, i + 1 => by
    simpa [List.set_cons_succ, List.getD_eq_getElem?_getD, Nat.succ_eq_add_one] using
      getD_set_nat v dflt ds k i

section RuzzoATMGridPure

/-- Clamp a `RuzzoATM` program counter into `{0, ..., M.prog.length}`. -/
def clampPC (M : RuzzoATM) (q : ℕ) : ℕ := min q M.prog.length

/-- Constant multiplier ensuring `ruzzoSizeCoeff M` bounds `3 * (M.prog.length + 1)`,
`max 1 M.numRegs`, `2 ^ M.constBound`, and `6`. -/
def ruzzoSizeCoeff (M : RuzzoATM) : ℕ :=
  3 * (M.prog.length + max 1 M.numRegs + 2 ^ M.constBound + 2)

/-- Lower bound `6 ≤ ruzzoSizeCoeff M`. -/
theorem ruzzoSizeCoeff_pos (M : RuzzoATM) : 6 ≤ ruzzoSizeCoeff M := by
  have h1 : 1 ≤ 2 ^ M.constBound := Nat.one_le_two_pow
  dsimp [ruzzoSizeCoeff]; omega

/-- Pack a register list `ds` in base `B_s` over inner payload `base`. -/
def packListNat (B_s base : ℕ) : List ℕ → ℕ
  | [] => base
  | d :: ds => d + B_s * packListNat B_s base ds

/-- Unpack `m` base-`B_s` register digits (lowest digit first) and inner quotient from `u`. -/
def unpackListNat (B_s : ℕ) : ℕ → ℕ → List ℕ × ℕ
  | 0, u => ([], u)
  | m + 1, u =>
    let tl := unpackListNat B_s m (u / B_s)
    (u % B_s :: tl.1, tl.2)

/-- Length invariant `(unpackListNat B_s m u).1.length = m`. -/
@[simp] theorem unpackListNat_len (B_s m u : ℕ) : (unpackListNat B_s m u).1.length = m := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih => simp [unpackListNat, ih]

/-- Packed list bound `packListNat B_s base ds < K * B_s ^ ds.length`. -/
theorem packListNat_lt (B_s base K : ℕ) :
    ∀ ds : List ℕ, (∀ d ∈ ds, d < B_s) → base < K → packListNat B_s base ds < K * B_s ^ ds.length
  | [], _, hbase => by simpa [packListNat] using hbase
  | d :: ds, hd, hbase => by
    have h1 := hd d (List.mem_cons_self ..)
    have h2 := packListNat_lt B_s base K ds (fun x hx => hd x (List.mem_cons_of_mem _ hx)) hbase
    dsimp [packListNat, List.length_cons]
    rw [pow_succ, show K * (B_s ^ ds.length * B_s) = B_s * (K * B_s ^ ds.length) by ring]
    nlinarith only [h1, h2]

/-- Exact round-trip `unpackListNat B_s ds.length (packListNat B_s base ds) = (ds, base)`. -/
theorem unpackListNat_pack {B_s : ℕ} (hBs : 0 < B_s) (base : ℕ) :
    ∀ ds : List ℕ, (∀ d ∈ ds, d < B_s) →
      unpackListNat B_s ds.length (packListNat B_s base ds) = (ds, base)
  | [], _ => rfl
  | d :: ds, hd => by
    have h1 := div_mod_pack_step (b := packListNat B_s base ds) hBs (hd d (List.mem_cons_self ..))
    have h2 := unpackListNat_pack hBs base ds (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    dsimp [List.length_cons, unpackListNat, packListNat]
    rw [h1.1, h1.2, h2]

/-- Boundedness and invertibility of `unpackListNat B_s m u` for any `u < K * B_s ^ m`. -/
theorem unpackListNat_bounds {B_s : ℕ} (hBs : 0 < B_s) :
    ∀ (m u K : ℕ), u < K * B_s ^ m →
      (∀ d ∈ (unpackListNat B_s m u).1, d < B_s) ∧
      (unpackListNat B_s m u).2 < K ∧
      packListNat B_s (unpackListNat B_s m u).2 (unpackListNat B_s m u).1 = u := by
  intro m
  induction m with
  | zero =>
    intro u K hu
    exact ⟨(fun _ h => nomatch h), by simpa [unpackListNat] using hu, rfl⟩
  | succ m ih =>
    intro u K hu
    have hu' : u < (K * B_s ^ m) * B_s := by
      rwa [pow_succ, show K * (B_s ^ m * B_s) = (K * B_s ^ m) * B_s by ring] at hu
    have hdiv : u / B_s < K * B_s ^ m :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    obtain ⟨hds, hk, hrec⟩ := ih (u / B_s) K hdiv
    dsimp only [unpackListNat, packListNat]
    refine ⟨fun x hx => ?_, hk, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.mod_lt u hBs
      · exact hds x hx'
    · rw [hrec, Nat.mod_add_div]

/-- Packing `m` zeros gives `B_s ^ m * base`. -/
theorem packListNat_replicate_zero (B_s base m : ℕ) :
    packListNat B_s base (List.replicate m 0) = B_s ^ m * base := by
  induction m with
  | zero => simp [packListNat]
  | succ m ih => simp [List.replicate_succ, packListNat, ih, pow_succ]; ring

/-- Membership of each digit of `unpackListNat` in `unpackVals` over uniform register divisors. -/
theorem mem_unpackVals_constReg {U : ℕ} {α : Type} (rg : Fin (U + 12) → ℕ) (rBs : Fin U)
    (f : α → Fin U) :
    ∀ (xs : List α) (u : ℕ) (i : Fin xs.length),
      (f xs[i], (unpackListNat (rg (uL rBs)) xs.length u).1.getD i.val 0) ∈
        unpackVals rg u (xs.map fun x => (f x, RadixSpec.reg rBs))
  | [], _, i => i.elim0
  | x :: xs, u, ⟨0, _⟩ => by
    simp [List.map, unpackVals, unpackListNat, RadixSpec.val]
  | x :: xs, u, ⟨j + 1, hj⟩ => by
    simp only [List.map_cons, unpackVals, unpackListNat, RadixSpec.val, List.mem_cons]
    exact Or.inr (mem_unpackVals_constReg rg rBs f xs (u / rg (uL rBs)) ⟨j, Nat.lt_of_succ_lt_succ hj⟩)

private theorem packFoldVal_append {U : ℕ} (rg : Fin (U + 12) → ℕ) (v : ℕ)
    (xs ys : List (RadixSpec U × Fin U)) :
    packFoldVal rg v (xs ++ ys) = packFoldVal rg (packFoldVal rg v xs) ys := by
  induction xs generalizing v with | nil => rfl | cons _ _ ih => exact ih _

/-- Equality between `packFoldVal` over reversed items and `packListNat`. -/
theorem packFoldVal_constReg_reverse {U : ℕ} {α : Type} (rg : Fin (U + 12) → ℕ) (rBs : Fin U)
    (f : α → Fin U) :
    ∀ (xs : List α) (base : ℕ),
      packFoldVal rg base (xs.reverse.map fun x => (RadixSpec.reg rBs, f x)) =
        packListNat (rg (uL rBs)) base (xs.map fun x => rg (uL (f x)))
  | [], _ => rfl
  | x :: xs, base => by
    rw [List.reverse_cons, List.map_append, packFoldVal_append,
      packFoldVal_constReg_reverse rg rBs f xs base]
    simp only [List.map_cons, List.map_nil, packFoldVal, RadixSpec.val, packListNat]; ring

/-- Unpacked `RuzzoATM` state triple: register digits `ds`, program counter `pc`, halt flag `hf`. -/
structure RuzzoGState where
  ds : List ℕ
  pc : ℕ
  hf : ℕ

/-- Pack `ds`, `pc`, and `hf` into a single `ℕ` below `ruzzoSizeCoeff M * ((n + 1) * B_s ^ m)`. -/
def ruzzoPackState (M : RuzzoATM) (n B_s : ℕ) (ds : List ℕ) (pc hf : ℕ) : ℕ :=
  packListNat B_s ((n + 1) * (pc + (M.prog.length + 1) * hf))
    ((List.finRange (max 1 M.numRegs)).map fun i => ds.getD i.val 0)

/-- Unpack `u` into its register list `ds`, program counter `pc`, and halt flag `hf`. -/
def ruzzoUnpackState (M : RuzzoATM) (n B_s u : ℕ) : RuzzoGState :=
  let (ds, qhi) := unpackListNat B_s (max 1 M.numRegs) u
  let qpc := qhi / (n + 1)
  ⟨ds, qpc % (M.prog.length + 1), qpc / (M.prog.length + 1)⟩

/-- Strict upper bound on `ruzzoPackState` when digits `< B_s`, `pc < M.prog.length + 1`, `hf < 3`. -/
theorem ruzzoPackState_lt (M : RuzzoATM) {n B_s : ℕ} {ds : List ℕ} {pc hf : ℕ}
    (hds : ∀ i < max 1 M.numRegs, ds.getD i 0 < B_s)
    (hpc : pc < M.prog.length + 1) (hhf : hf < 3) :
    ruzzoPackState M n B_s ds pc hf <
      ruzzoSizeCoeff M * ((n + 1) * B_s ^ (max 1 M.numRegs)) := by
  have h1 : (n + 1) * (pc + (M.prog.length + 1) * hf) < (n + 1) * ruzzoSizeCoeff M := by
    have h3 : pc + (M.prog.length + 1) * hf < 3 * (M.prog.length + 1) := by nlinarith only [hpc, hhf]
    have h2p : 1 ≤ 2 ^ M.constBound := Nat.one_le_two_pow
    have hm1 : 1 ≤ max 1 M.numRegs := le_max_left _ _
    have hcm : 3 * (M.prog.length + 1) ≤ ruzzoSizeCoeff M := by unfold ruzzoSizeCoeff; omega
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h3 hcm) (Nat.succ_pos n)
  have hlt := packListNat_lt B_s ((n + 1) * (pc + (M.prog.length + 1) * hf))
    ((n + 1) * ruzzoSizeCoeff M)
    ((List.finRange (max 1 M.numRegs)).map fun i => ds.getD i.val 0)
    (fun d hd => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
      exact hds i.val i.isLt)
    h1
  simpa [ruzzoPackState, List.length_map, List.length_finRange, mul_assoc, mul_left_comm, mul_comm] using hlt

/-- Exact round-trip `ruzzoUnpackState` after `ruzzoPackState`. -/
theorem ruzzoUnpack_pack (M : RuzzoATM) {n B_s : ℕ} (hBs : 0 < B_s)
    {ds : List ℕ} {pc hf : ℕ}
    (hds : ∀ i < max 1 M.numRegs, ds.getD i 0 < B_s) (hpc : pc < M.prog.length + 1) :
    ruzzoUnpackState M n B_s (ruzzoPackState M n B_s ds pc hf) =
      ⟨(List.finRange (max 1 M.numRegs)).map fun i => ds.getD i.val 0, pc, hf⟩ := by
  have hup := unpackListNat_pack hBs ((n + 1) * (pc + (M.prog.length + 1) * hf))
    ((List.finRange (max 1 M.numRegs)).map fun i => ds.getD i.val 0)
    (fun d hd => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; exact hds i.val i.isLt)
  rw [List.length_map, List.length_finRange] at hup
  have hs := div_mod_pack_step (b := hf) (Nat.succ_pos M.prog.length) hpc
  dsimp [ruzzoUnpackState, ruzzoPackState]
  rw [hup]
  simp only [Nat.mul_div_right _ (Nat.succ_pos n), hs.1, hs.2]

/-- Canonical unpacked bounds and re-packing identity for `u < ruzzoSizeCoeff M * ((n + 1) * B_s ^ m)`. -/
theorem ruzzoUnpack_bounds (M : RuzzoATM) {n B_s u : ℕ} (hBs : 0 < B_s)
    (hu : u < ruzzoSizeCoeff M * ((n + 1) * B_s ^ (max 1 M.numRegs))) :
    let st := ruzzoUnpackState M n B_s u
    st.ds.length = max 1 M.numRegs ∧
    (∀ d ∈ st.ds, d < B_s) ∧
    (∀ i < max 1 M.numRegs, st.ds.getD i 0 < B_s) ∧
    st.pc < M.prog.length + 1 ∧
    st.hf < ruzzoSizeCoeff M := by
  have hu' : u < (ruzzoSizeCoeff M * (n + 1)) * B_s ^ (max 1 M.numRegs) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hu
  obtain ⟨hds, hq, _⟩ := unpackListNat_bounds hBs (max 1 M.numRegs) u _ hu'
  have hlen : (unpackListNat B_s (max 1 M.numRegs) u).1.length = max 1 M.numRegs :=
    unpackListNat_len B_s _ u
  have hqpc : (unpackListNat B_s (max 1 M.numRegs) u).2 / (n + 1) < ruzzoSizeCoeff M :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr (by simpa [mul_comm] using hq)
  refine ⟨hlen, hds, fun i hi => ?_, Nat.mod_lt _ (Nat.succ_pos _),
    lt_of_le_of_lt (Nat.div_le_self _ _) hqpc⟩
  have hi' : i < (unpackListNat B_s (max 1 M.numRegs) u).1.length := hlen.symm ▸ hi
  dsimp only [ruzzoUnpackState]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact hds _ (List.getElem_mem hi')

/-- Empty register list packs as `((n + 1) * B_s ^ max 1 M.numRegs) * ((M.prog.length + 1) * hf)`. -/
theorem ruzzoPackState_nil (M : RuzzoATM) (n B_s hf : ℕ) :
    ruzzoPackState M n B_s [] 0 hf =
      ((n + 1) * B_s ^ (max 1 M.numRegs)) * ((M.prog.length + 1) * hf) := by
  have hm : ((List.finRange (max 1 M.numRegs)).map fun _ : Fin (max 1 M.numRegs) => 0) =
      List.replicate (max 1 M.numRegs) 0 := by
    apply List.ext_getElem
    · simp
    · intro i _ _; simp
  dsimp [ruzzoPackState]; rw [hm, packListNat_replicate_zero]; ring

/-- Decode `checkInputBit` boolean result from `optBoolCode x[idx]? ∈ {0, 1, 2}`. -/
def checkInputBitBool (expBit oob : Bool) (aCode : ℕ) : Bool :=
  if aCode = 0 then !expBit else if aCode = 1 then expBit else oob

/-- Exact equivalence between `checkInputBitBool` on `optBoolCode x[idx]?` and `x[idx] == expBit`. -/
@[simp] theorem checkInputBitBool_optBoolCode (expBit oob : Bool) (x : Word) (idx : ℕ) :
    checkInputBitBool expBit oob (optBoolCode x[idx]?) =
      (if h : idx < x.length then x[idx] == expBit else oob) := by
  by_cases h : idx < x.length
  · simp only [h, ↓reduceDIte, List.getElem?_eq_getElem h]
    cases x[idx] <;> cases expBit <;> cases oob <;> decide
  · simp [h, List.getElem?_eq_none (Nat.not_lt.mp h), optBoolCode, checkInputBitBool]

/-- Deterministic transition update `(nextDs, nextPC)` for non-halting, non-branching `Instr`. -/
def ruzzoApplyDet (M : RuzzoATM) (n B_s : ℕ) (ds : List ℕ) (pc : ℕ) :
    Instr M.numRegs → List ℕ × ℕ
  | .goto q => (ds, clampPC M q)
  | .branchZero r qZ qP => (ds, clampPC M (if ds.getD r.val 0 == 0 then qZ else qP))
  | .branchOdd r qE qO => (ds, clampPC M (if ds.getD r.val 0 % 2 == 1 then qO else qE))
  | .setConst dst v q => (ds.set dst.val (v % B_s), clampPC M q)
  | .copy dst src q => (ds.set dst.val (ds.getD src.val 0 % B_s), clampPC M q)
  | .loadLen dst q => (ds.set dst.val (n % B_s), clampPC M q)
  | .shlBit dst b q => (ds.set dst.val ((2 * ds.getD dst.val 0 + b.toNat) % B_s), clampPC M q)
  | .shr dst q => (ds.set dst.val ((ds.getD dst.val 0 / 2) % B_s), clampPC M q)
  | .inc dst q => (ds.set dst.val ((ds.getD dst.val 0 + 1) % B_s), clampPC M q)
  | .dec dst q => (ds.set dst.val ((ds.getD dst.val 0 - 1) % B_s), clampPC M q)
  | _ => (ds, clampPC M pc)

/-- Pure alternating-grid transition step of `ruzzoATMGrid` on packed state `u`. -/
def ruzzoStepPure (M : RuzzoATM) (x : Word) (B_s u : ℕ) : Bool × ℕ × ℕ :=
  let st := ruzzoUnpackState M x.length B_s u
  if st.hf = 1 ∨ st.hf = 2 then (false, u, u)
  else match M.prog[st.pc]? with
  | none | some .reject =>
    let u2 := ruzzoPackState M x.length B_s [] 0 2
    (false, u2, u2)
  | some .accept =>
    let u1 := ruzzoPackState M x.length B_s [] 0 1
    (false, u1, u1)
  | some (.checkInputBit idxReg expBit oob) =>
    let idx := st.ds.getD idxReg.val 0
    let ok := checkInputBitBool expBit oob (optBoolCode x[idx]?)
    let uOut := ruzzoPackState M x.length B_s [] 0 (if ok then 1 else 2)
    (false, uOut, uOut)
  | some (.branchExist q₀ q₁) =>
    (false, ruzzoPackState M x.length B_s st.ds (clampPC M q₀) 0,
            ruzzoPackState M x.length B_s st.ds (clampPC M q₁) 0)
  | some (.branchUniv q₀ q₁) =>
    (true, ruzzoPackState M x.length B_s st.ds (clampPC M q₀) 0,
           ruzzoPackState M x.length B_s st.ds (clampPC M q₁) 0)
  | some ins =>
    let res := ruzzoApplyDet M x.length B_s st.ds st.pc ins
    let u' := ruzzoPackState M x.length B_s res.1 res.2 0
    (false, u', u')

/-- Leaf acceptance predicate of `ruzzoATMGrid`: true iff `st.hf = 1`. -/
def ruzzoLeafPure (M : RuzzoATM) (n B_s u : ℕ) : Bool :=
  (ruzzoUnpackState M n B_s u).hf == 1

private theorem ruzzoApplyDet_digits_lt (M : RuzzoATM) {n B_s : ℕ} (hBs : 0 < B_s)
    {ds : List ℕ} (hds : ∀ i < max 1 M.numRegs, ds.getD i 0 < B_s) (pc : ℕ) (ins : Instr M.numRegs) :
    ∀ i < max 1 M.numRegs, (ruzzoApplyDet M n B_s ds pc ins).1.getD i 0 < B_s := by
  intro i hi
  have hset : ∀ (k v : ℕ), v < B_s → (ds.set k v).getD i 0 < B_s := fun k v hv => by
    rw [getD_set_nat]
    split_ifs
    · exact hv
    · exact hds i hi
  cases ins with
  | accept | reject | checkInputBit _ _ _ | branchExist _ _ | branchUniv _ _
  | goto _ | branchZero _ _ _ | branchOdd _ _ _ => exact hds i hi
  | setConst dst v _ => exact hset dst.val (v % B_s) (Nat.mod_lt _ hBs)
  | copy dst _ _ => exact hset dst.val _ (Nat.mod_lt _ hBs)
  | loadLen dst _ => exact hset dst.val _ (Nat.mod_lt _ hBs)
  | shlBit dst _ _ => exact hset dst.val _ (Nat.mod_lt _ hBs)
  | shr dst _ => exact hset dst.val _ (Nat.mod_lt _ hBs)
  | inc dst _ => exact hset dst.val _ (Nat.mod_lt _ hBs)
  | dec dst _ => exact hset dst.val _ (Nat.mod_lt _ hBs)

private theorem ruzzoApplyDet_pc_lt (M : RuzzoATM) (n B_s : ℕ) (ds : List ℕ) (pc : ℕ)
    (ins : Instr M.numRegs) : (ruzzoApplyDet M n B_s ds pc ins).2 < M.prog.length + 1 := by
  have hc : ∀ q, clampPC M q < M.prog.length + 1 := fun q => by dsimp [clampPC]; omega
  cases ins <;> exact hc _

/-- Every configuration on a space-bounded run keeps all registers below `2 ^ S`. -/
theorem spaceBoundedRun_inSpace {M : RuzzoATM} {x : Word} {S t : ℕ}
    {c : Cfg M.numRegs} (h : M.SpaceBoundedRun x S t c) : ∀ r, c.2 r < 2 ^ S := by
  cases t with
  | zero => exact h
  | succ _ => exact h.1

/-- `ruzzoStepPure` outputs child indices strictly below the grid bound. -/
theorem ruzzoStepPure_lt (M : RuzzoATM) (x : Word) {B_s u : ℕ} (hBs : 2 ≤ B_s)
    (hu : u < ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ (max 1 M.numRegs))) :
    (ruzzoStepPure M x B_s u).2.1 <
      ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ (max 1 M.numRegs)) ∧
    (ruzzoStepPure M x B_s u).2.2 <
      ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ (max 1 M.numRegs)) := by
  have hBsp : 0 < B_s := by omega
  obtain ⟨_, _, hds, _, _⟩ := ruzzoUnpack_bounds M hBsp hu
  set st := ruzzoUnpackState M x.length B_s u
  have hNilLt : ∀ hf < 3, ruzzoPackState M x.length B_s [] 0 hf <
      ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ (max 1 M.numRegs)) := fun hf hhf =>
    ruzzoPackState_lt M (fun _ _ => hBsp) (Nat.succ_pos _) hhf
  have hClamp : ∀ q, clampPC M q < M.prog.length + 1 := fun q => by dsimp [clampPC]; omega
  have hDetLt : ∀ ins' : Instr M.numRegs,
      ruzzoPackState M x.length B_s
        (ruzzoApplyDet M x.length B_s st.ds st.pc ins').1
        (ruzzoApplyDet M x.length B_s st.ds st.pc ins').2 0 <
        ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ (max 1 M.numRegs)) := fun ins' =>
    ruzzoPackState_lt M (ruzzoApplyDet_digits_lt M hBsp hds st.pc ins')
      (ruzzoApplyDet_pc_lt M x.length B_s st.ds st.pc ins') (by decide : 0 < 3)
  unfold ruzzoStepPure; dsimp only
  by_cases hf : st.hf = 1 ∨ st.hf = 2
  · have hf' := hf; dsimp only [st] at hf'; simp only [hf', ↓reduceIte]; exact ⟨hu, hu⟩
  · have hf' := hf; dsimp only [st] at hf'; simp only [hf', ↓reduceIte]
    cases hp : M.prog[st.pc]? with
    | none => simp [hNilLt 2 (by omega)]
    | some ins =>
      cases ins with
      | accept => simp [hNilLt 1 (by omega)]
      | reject => simp [hNilLt 2 (by omega)]
      | checkInputBit idx expBit oob =>
        simp; split_ifs <;> exact hNilLt _ (by omega)
      | branchExist q₀ q₁ =>
        exact ⟨ruzzoPackState_lt M hds (hClamp q₀) (by decide),
          ruzzoPackState_lt M hds (hClamp q₁) (by decide)⟩
      | branchUniv q₀ q₁ =>
        exact ⟨ruzzoPackState_lt M hds (hClamp q₀) (by decide),
          ruzzoPackState_lt M hds (hClamp q₁) (by decide)⟩
      | goto _ | branchZero _ _ _ | branchOdd _ _ _ | setConst _ _ _ | copy _ _ _
      | loadLen _ _ | shlBit _ _ _ | shr _ _ | inc _ _ | dec _ _ =>
        exact ⟨hDetLt _, hDetLt _⟩

/-- Concrete `AltGridMachine 1 (ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ max 1 M.numRegs))`
simulating `RuzzoATM` `M` on `x` with depth `T_eff`. -/
noncomputable def ruzzoATMGrid (M : RuzzoATM) (T_eff S_eff : ℕ) (x : Word) :
    AltGridMachine 1 (ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)) :=
  let B_s := 2 ^ max 1 S_eff
  let hB2 : 2 ≤ B_s := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left 1 S_eff)
  { timeBound := T_eff
    startCfg := fun _ =>
      ⟨ruzzoPackState M x.length B_s [] 0 0,
       ruzzoPackState_lt M (fun _ _ => by simp; omega) (Nat.succ_pos _) (by decide : 0 < 3)⟩
    mode := fun _ cfg => if (ruzzoStepPure M x B_s (cfg 0).val).1 then .forallMode else .existsMode
    leftNext := fun _ cfg _ => ⟨(ruzzoStepPure M x B_s (cfg 0).val).2.1, (ruzzoStepPure_lt M x hB2 (cfg 0).isLt).1⟩
    rightNext := fun _ cfg _ => ⟨(ruzzoStepPure M x B_s (cfg 0).val).2.2, (ruzzoStepPure_lt M x hB2 (cfg 0).isLt).2⟩
    leafVal := fun cfg => ruzzoLeafPure M x.length B_s (cfg 0).val }

private theorem ruzzoGrid_haltLoop (M : RuzzoATM) (T_eff S_eff : ℕ) (x : Word) :
    ∀ (t u : ℕ)
      (hu : u < ruzzoSizeCoeff M * ((x.length + 1) * (2 ^ max 1 S_eff) ^ max 1 M.numRegs)),
      (ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).hf = 1 ∨
        (ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).hf = 2 →
      (ruzzoATMGrid M T_eff S_eff x).eval t (fun _ => ⟨u, hu⟩) =
        decide ((ruzzoUnpackState M x.length (2 ^ max 1 S_eff) u).hf = 1) := by
  intro t; induction t with
  | zero =>
    intro u hu hhf; simp only [AltGridMachine.eval, ruzzoATMGrid, ruzzoLeafPure]
    rcases hhf with h1 | h1 <;> simp [h1]
  | succ t ih =>
    intro u hu hhf
    have hs : ruzzoStepPure M x (2 ^ max 1 S_eff) u = (false, u, u) := by
      unfold ruzzoStepPure; rcases hhf with h1 | h1 <;> simp [h1]
    have hl : (ruzzoATMGrid M T_eff S_eff x).mode t (fun _ => ⟨u, hu⟩) = .existsMode := by
      dsimp [ruzzoATMGrid]; rw [hs]; simp
    have hL : (ruzzoATMGrid M T_eff S_eff x).leftNext t (fun _ => ⟨u, hu⟩) = fun _ => ⟨u, hu⟩ := by
      funext _; ext; dsimp [ruzzoATMGrid]; rw [hs]
    have hR : (ruzzoATMGrid M T_eff S_eff x).rightNext t (fun _ => ⟨u, hu⟩) = fun _ => ⟨u, hu⟩ := by
      funext _; ext; dsimp [ruzzoATMGrid]; rw [hs]
    simp only [AltGridMachine.eval, hl, hL, hR]; rw [ih u hu hhf, Bool.or_self]

private theorem ruzzo_ds_set_eq_updateReg (M : RuzzoATM) {B_s : ℕ} (regs : Fin M.numRegs → ℕ)
    (dst : Fin M.numRegs) (v : ℕ) (hv : v < B_s) :
    let ds := (List.finRange (max 1 M.numRegs)).map fun i => if h : i.val < M.numRegs then regs ⟨i.val, h⟩ else 0
    (List.finRange (max 1 M.numRegs)).map (fun i => (ds.set dst.val (v % B_s)).getD i.val 0) =
      (List.finRange (max 1 M.numRegs)).map fun i =>
        if h : i.val < M.numRegs then updateReg regs dst v ⟨i.val, h⟩ else 0 := by
  intro ds
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_finRange] at hi
  have hiR : i < M.numRegs := by have := dst.isLt; omega
  have hdsLen : ds.length = max 1 M.numRegs := by simp [ds]
  have hid : i < ds.length := by omega
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, Fin.val_mk,
    hiR, ↓reduceDIte]
  rw [getD_set_nat]
  by_cases hEq : i = dst.val
  · have hfd : (⟨i, hiR⟩ : Fin M.numRegs) = dst := Fin.ext hEq
    have hdstLen : dst.val < ds.length := by omega
    simp only [hEq, hdstLen, true_and, ↓reduceIte, Nat.mod_eq_of_lt hv, hfd, updateReg_same]
  · have hfd : (⟨i, hiR⟩ : Fin M.numRegs) ≠ dst := fun h => hEq (congrArg Fin.val h)
    simp only [hEq, false_and, ↓reduceIte, updateReg_ne _ hfd]
    dsimp only [ds]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simpa only [List.length_finRange] using hi), List.getElem_finRange]
    simp only [Option.map_some, Option.getD_some, Fin.val_cast, Fin.val_mk, hiR, ↓reduceDIte]

private theorem map_getD_finRange {m : ℕ} (g : Fin m → ℕ) :
    (List.finRange m).map (fun i => ((List.finRange m).map g).getD i.val 0) = (List.finRange m).map g := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_finRange] at hi
  simp [List.getD_eq_getElem?_getD, hi]

/-- Exact simulation correspondence between `(ruzzoATMGrid M T_eff S_eff x).eval` and `M.eval x`. -/
theorem ruzzoATMGrid_eval_eq (M : RuzzoATM) (T_eff S_eff : ℕ) (x : Word) :
    ∀ (t : ℕ) (c : Cfg M.numRegs) (_hH : M.HaltsIn x t c)
      (hSp : M.SpaceBoundedRun x (max 1 S_eff) t c),
      let B_s := 2 ^ max 1 S_eff
      let ds := (List.finRange (max 1 M.numRegs)).map fun i =>
        if h : i.val < M.numRegs then c.2 ⟨i.val, h⟩ else 0
      let u := ruzzoPackState M x.length B_s ds (clampPC M c.1) 0
      (ruzzoATMGrid M T_eff S_eff x).eval t (fun _ => ⟨u,
        ruzzoPackState_lt M (fun i hi => by
            dsimp only [ds]
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem (by simpa only [List.length_finRange] using hi),
              List.getElem_finRange]
            simp only [Option.map_some, Option.getD_some, Fin.val_cast, Fin.val_mk]
            split_ifs with hr
            · exact spaceBoundedRun_inSpace hSp ⟨i, hr⟩
            · exact Nat.two_pow_pos _)
          (by dsimp [clampPC]; omega) (by decide : 0 < 3)⟩) =
        M.eval x t c := by
  intro t; induction t with
  | zero => intro c hH _; cases hH
  | succ t ih =>
    intro c hH hSp B_s ds u
    have hds_lt : ∀ i < max 1 M.numRegs, ds.getD i 0 < B_s := fun i hi => by
      dsimp only [ds]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simpa only [List.length_finRange] using hi),
        List.getElem_finRange]
      simp only [Option.map_some, Option.getD_some, Fin.val_cast, Fin.val_mk]
      split_ifs with hr
      · exact spaceBoundedRun_inSpace hSp ⟨i, hr⟩
      · exact Nat.two_pow_pos _
    have hc_pc : clampPC M c.1 < M.prog.length + 1 := by dsimp [clampPC]; omega
    have hup := ruzzoUnpack_pack M (n := x.length) (Nat.two_pow_pos (max 1 S_eff)) hds_lt hc_pc (hf := 0)
    have hu_lt : u < ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ (max 1 M.numRegs)) :=
      ruzzoPackState_lt M hds_lt hc_pc (by decide : 0 < 3)
    have hds_map : ((List.finRange (max 1 M.numRegs)).map fun i => ds.getD i.val 0) = ds := by
      apply List.ext_getElem (by simp [ds])
      intro i hi _
      have him : i < max 1 M.numRegs := by simpa only [List.length_map, List.length_finRange] using hi
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, Fin.val_mk]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp only [ds, List.length_map, List.length_finRange]; exact him)]
      simp only [Option.getD_some]
    rw [hds_map] at hup
    have hds_get : ∀ r : Fin M.numRegs, ds.getD r.val 0 = c.2 r := fun r => by
      have hr : r.val < max 1 M.numRegs := by omega
      simp [ds, List.getD_eq_getElem?_getD, hr, r.isLt]
    have hhf0 : ¬ ((0 : ℕ) = 1 ∨ (0 : ℕ) = 2) := by decide
    have hds_get' : ∀ r : Fin M.numRegs, ds[r.val]?.getD 0 = c.2 r := fun r => by
      simpa only [List.getD_eq_getElem?_getD] using hds_get r
    cases hpc : M.prog[c.1]? with
    | none =>
      have hge : M.prog.length ≤ c.1 := List.getElem?_eq_none_iff.mp hpc
      have hcl : clampPC M c.1 = M.prog.length := Nat.min_eq_right hge
      have hpc2 : M.prog[clampPC M c.1]? = none := List.getElem?_eq_none (by omega)
      have hstp : ruzzoStepPure M x B_s u =
          (false, ruzzoPackState M x.length B_s [] 0 2, ruzzoPackState M x.length B_s [] 0 2) := by
        unfold ruzzoStepPure; rw [hup]; simp [hpc2]
      have hlt2 : ruzzoPackState M x.length B_s [] 0 2 <
          ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ (max 1 M.numRegs)) :=
        ruzzoPackState_lt M (fun _ _ => Nat.two_pow_pos _) (Nat.succ_pos _) (by omega)
      have hhf2 : (ruzzoUnpackState M x.length B_s (ruzzoPackState M x.length B_s [] 0 2)).hf = 2 := by
        rw [ruzzoUnpack_pack M (Nat.two_pow_pos _) (fun _ _ => Nat.two_pow_pos _) (Nat.succ_pos _)]
      have hl : (ruzzoATMGrid M T_eff S_eff x).mode t (fun _ => ⟨u, hu_lt⟩) = .existsMode := by
        dsimp [ruzzoATMGrid]; rw [hstp]; simp
      have hL : (ruzzoATMGrid M T_eff S_eff x).leftNext t (fun _ => ⟨u, hu_lt⟩) =
          fun _ => ⟨ruzzoPackState M x.length B_s [] 0 2, hlt2⟩ := by
        funext _; ext; dsimp [ruzzoATMGrid, B_s]; rw [hstp]
      have hR : (ruzzoATMGrid M T_eff S_eff x).rightNext t (fun _ => ⟨u, hu_lt⟩) =
          fun _ => ⟨ruzzoPackState M x.length B_s [] 0 2, hlt2⟩ := by
        funext _; ext; dsimp [ruzzoATMGrid, B_s]; rw [hstp]
      rw [AltGridMachine.eval, hl, hL, hR, ruzzoGrid_haltLoop M T_eff S_eff x t _ hlt2 (Or.inr hhf2), hhf2]
      simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc]
    | some ins =>
      have hclt : c.1 < M.prog.length := by
        by_contra h
        rw [List.getElem?_eq_none (Nat.not_lt.mp h)] at hpc
        cases hpc
      have hcl : clampPC M c.1 = c.1 := Nat.min_eq_left hclt.le
      have hpc2 : M.prog[clampPC M c.1]? = some ins := by rw [hcl]; exact hpc
      have hstep_det : ∀ (c' : Cfg M.numRegs) (hH' : M.HaltsIn x t c')
          (hSp' : M.SpaceBoundedRun x (max 1 S_eff) t c'),
          ruzzoStepPure M x B_s u =
            (false,
              ruzzoPackState M x.length B_s
                ((List.finRange (max 1 M.numRegs)).map fun i =>
                  if h : i.val < M.numRegs then c'.2 ⟨i.val, h⟩ else 0)
                (clampPC M c'.1) 0,
              ruzzoPackState M x.length B_s
                ((List.finRange (max 1 M.numRegs)).map fun i =>
                  if h : i.val < M.numRegs then c'.2 ⟨i.val, h⟩ else 0)
                (clampPC M c'.1) 0) →
          M.eval x (t + 1) c = M.eval x t c' →
          (ruzzoATMGrid M T_eff S_eff x).eval (t + 1) (fun _ => ⟨u, hu_lt⟩) = M.eval x (t + 1) c := by
        intro c' hH' hSp' hstp hev
        set ds' := (List.finRange (max 1 M.numRegs)).map fun i =>
          if h : i.val < M.numRegs then c'.2 ⟨i.val, h⟩ else 0
        have hlt' : ruzzoPackState M x.length B_s ds' (clampPC M c'.1) 0 <
            ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ (max 1 M.numRegs)) :=
          ruzzoPackState_lt M (fun i hi => by
              dsimp only [ds']
              rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem (by simpa only [List.length_finRange] using hi),
                List.getElem_finRange]
              simp only [Option.map_some, Option.getD_some, Fin.val_cast, Fin.val_mk]
              split_ifs with hr
              · exact spaceBoundedRun_inSpace hSp' ⟨i, hr⟩
              · exact Nat.two_pow_pos _)
            (by dsimp [clampPC]; omega) (by decide : 0 < 3)
        have hl : (ruzzoATMGrid M T_eff S_eff x).mode t (fun _ => ⟨u, hu_lt⟩) = .existsMode := by
          dsimp [ruzzoATMGrid]; rw [hstp]; simp
        have hL : (ruzzoATMGrid M T_eff S_eff x).leftNext t (fun _ => ⟨u, hu_lt⟩) =
            fun _ => ⟨ruzzoPackState M x.length B_s ds' (clampPC M c'.1) 0, hlt'⟩ := by
          funext _; ext; dsimp [ruzzoATMGrid, B_s]; rw [hstp]
        have hR : (ruzzoATMGrid M T_eff S_eff x).rightNext t (fun _ => ⟨u, hu_lt⟩) =
            fun _ => ⟨ruzzoPackState M x.length B_s ds' (clampPC M c'.1) 0, hlt'⟩ := by
          funext _; ext; dsimp [ruzzoATMGrid, B_s]; rw [hstp]
        rw [AltGridMachine.eval, hl, hL, hR, ih c' hH' hSp', Bool.or_self, ← hev]
      cases ins with
      | accept =>
        have hstp : ruzzoStepPure M x B_s u =
            (false, ruzzoPackState M x.length B_s [] 0 1, ruzzoPackState M x.length B_s [] 0 1) := by
          unfold ruzzoStepPure; rw [hup]; simp [hpc2]
        have hlt1 : ruzzoPackState M x.length B_s [] 0 1 <
            ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ (max 1 M.numRegs)) :=
          ruzzoPackState_lt M (fun _ _ => Nat.two_pow_pos _) (Nat.succ_pos _) (by omega)
        have hhf1 : (ruzzoUnpackState M x.length B_s (ruzzoPackState M x.length B_s [] 0 1)).hf = 1 := by
          rw [ruzzoUnpack_pack M (Nat.two_pow_pos _) (fun _ _ => Nat.two_pow_pos _) (Nat.succ_pos _)]
        have hl : (ruzzoATMGrid M T_eff S_eff x).mode t (fun _ => ⟨u, hu_lt⟩) = .existsMode := by
          dsimp [ruzzoATMGrid]; rw [hstp]; simp
        have hL : (ruzzoATMGrid M T_eff S_eff x).leftNext t (fun _ => ⟨u, hu_lt⟩) =
            fun _ => ⟨ruzzoPackState M x.length B_s [] 0 1, hlt1⟩ := by
          funext _; ext; dsimp [ruzzoATMGrid, B_s]; rw [hstp]
        have hR : (ruzzoATMGrid M T_eff S_eff x).rightNext t (fun _ => ⟨u, hu_lt⟩) =
            fun _ => ⟨ruzzoPackState M x.length B_s [] 0 1, hlt1⟩ := by
          funext _; ext; dsimp [ruzzoATMGrid, B_s]; rw [hstp]
        rw [AltGridMachine.eval, hl, hL, hR, ruzzoGrid_haltLoop M T_eff S_eff x t _ hlt1 (Or.inl hhf1), hhf1]
        simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc]
      | reject =>
        have hstp : ruzzoStepPure M x B_s u =
            (false, ruzzoPackState M x.length B_s [] 0 2, ruzzoPackState M x.length B_s [] 0 2) := by
          unfold ruzzoStepPure; rw [hup]; simp [hpc2]
        have hlt2 : ruzzoPackState M x.length B_s [] 0 2 <
            ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ (max 1 M.numRegs)) :=
          ruzzoPackState_lt M (fun _ _ => Nat.two_pow_pos _) (Nat.succ_pos _) (by omega)
        have hhf2 : (ruzzoUnpackState M x.length B_s (ruzzoPackState M x.length B_s [] 0 2)).hf = 2 := by
          rw [ruzzoUnpack_pack M (Nat.two_pow_pos _) (fun _ _ => Nat.two_pow_pos _) (Nat.succ_pos _)]
        have hl : (ruzzoATMGrid M T_eff S_eff x).mode t (fun _ => ⟨u, hu_lt⟩) = .existsMode := by
          dsimp [ruzzoATMGrid]; rw [hstp]; simp
        have hL : (ruzzoATMGrid M T_eff S_eff x).leftNext t (fun _ => ⟨u, hu_lt⟩) =
            fun _ => ⟨ruzzoPackState M x.length B_s [] 0 2, hlt2⟩ := by
          funext _; ext; dsimp [ruzzoATMGrid, B_s]; rw [hstp]
        have hR : (ruzzoATMGrid M T_eff S_eff x).rightNext t (fun _ => ⟨u, hu_lt⟩) =
            fun _ => ⟨ruzzoPackState M x.length B_s [] 0 2, hlt2⟩ := by
          funext _; ext; dsimp [ruzzoATMGrid, B_s]; rw [hstp]
        rw [AltGridMachine.eval, hl, hL, hR, ruzzoGrid_haltLoop M T_eff S_eff x t _ hlt2 (Or.inr hhf2), hhf2]
        simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc]
      | checkInputBit idxReg expBit oob =>
        set ok := checkInputBitBool expBit oob (optBoolCode x[c.2 idxReg]?)
        have hstp : ruzzoStepPure M x B_s u =
            (false, ruzzoPackState M x.length B_s [] 0 (if ok then 1 else 2),
              ruzzoPackState M x.length B_s [] 0 (if ok then 1 else 2)) := by
          unfold ruzzoStepPure; rw [hup]; simp [hpc2, hds_get' idxReg, ok]
        have hltO : ruzzoPackState M x.length B_s [] 0 (if ok then 1 else 2) <
            ruzzoSizeCoeff M * ((x.length + 1) * B_s ^ (max 1 M.numRegs)) :=
          ruzzoPackState_lt M (fun _ _ => Nat.two_pow_pos _) (Nat.succ_pos _) (by split_ifs <;> omega)
        have hhfO : (ruzzoUnpackState M x.length B_s
            (ruzzoPackState M x.length B_s [] 0 (if ok then 1 else 2))).hf = (if ok then 1 else 2) := by
          rw [ruzzoUnpack_pack M (Nat.two_pow_pos _) (fun _ _ => Nat.two_pow_pos _) (Nat.succ_pos _)]
        have hhfOr : (ruzzoUnpackState M x.length B_s
            (ruzzoPackState M x.length B_s [] 0 (if ok then 1 else 2))).hf = 1 ∨
            (ruzzoUnpackState M x.length B_s
            (ruzzoPackState M x.length B_s [] 0 (if ok then 1 else 2))).hf = 2 := by
          rw [hhfO]; split_ifs <;> simp
        have hl : (ruzzoATMGrid M T_eff S_eff x).mode t (fun _ => ⟨u, hu_lt⟩) = .existsMode := by
          dsimp [ruzzoATMGrid]; rw [hstp]; simp
        have hL : (ruzzoATMGrid M T_eff S_eff x).leftNext t (fun _ => ⟨u, hu_lt⟩) =
            fun _ => ⟨ruzzoPackState M x.length B_s [] 0 (if ok then 1 else 2), hltO⟩ := by
          funext _; ext; dsimp [ruzzoATMGrid, B_s]; rw [hstp]
        have hR : (ruzzoATMGrid M T_eff S_eff x).rightNext t (fun _ => ⟨u, hu_lt⟩) =
            fun _ => ⟨ruzzoPackState M x.length B_s [] 0 (if ok then 1 else 2), hltO⟩ := by
          funext _; ext; dsimp [ruzzoATMGrid, B_s]; rw [hstp]
        rw [AltGridMachine.eval, hl, hL, hR, ruzzoGrid_haltLoop M T_eff S_eff x t _ hltO hhfOr, hhfO]
        have hEv : M.eval x (t + 1) c = ok := by
          dsimp [RuzzoATM.eval, RuzzoATM.stepNext, ok]; rw [hpc]; simp [checkInputBitBool_optBoolCode]
        rw [hEv]; cases ok <;> decide
      | branchExist q₀ q₁ =>
        simp only [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hpc] at hH hSp
        have hstp : ruzzoStepPure M x B_s u =
            (false, ruzzoPackState M x.length B_s ds (clampPC M q₀) 0,
              ruzzoPackState M x.length B_s ds (clampPC M q₁) 0) := by
          unfold ruzzoStepPure; rw [hup]; simp [hpc2]
        have hlt0 := ruzzoPackState_lt M (n := x.length) hds_lt
          (by dsimp [clampPC]; omega : clampPC M q₀ < M.prog.length + 1) (by decide : 0 < 3)
        have hlt1 := ruzzoPackState_lt M (n := x.length) hds_lt
          (by dsimp [clampPC]; omega : clampPC M q₁ < M.prog.length + 1) (by decide : 0 < 3)
        have hl : (ruzzoATMGrid M T_eff S_eff x).mode t (fun _ => ⟨u, hu_lt⟩) = .existsMode := by
          dsimp [ruzzoATMGrid]; rw [hstp]; simp
        have hL : (ruzzoATMGrid M T_eff S_eff x).leftNext t (fun _ => ⟨u, hu_lt⟩) =
            fun _ => ⟨ruzzoPackState M x.length B_s ds (clampPC M q₀) 0, hlt0⟩ := by
          funext _; ext; dsimp [ruzzoATMGrid, B_s]; rw [hstp]
        have hR : (ruzzoATMGrid M T_eff S_eff x).rightNext t (fun _ => ⟨u, hu_lt⟩) =
            fun _ => ⟨ruzzoPackState M x.length B_s ds (clampPC M q₁) 0, hlt1⟩ := by
          funext _; ext; dsimp [ruzzoATMGrid, B_s]; rw [hstp]
        rw [AltGridMachine.eval, hl, hL, hR, ih (q₀, c.2) hH.1 hSp.2.1, ih (q₁, c.2) hH.2 hSp.2.2]
        simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc]
      | branchUniv q₀ q₁ =>
        simp only [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hpc] at hH hSp
        have hstp : ruzzoStepPure M x B_s u =
            (true, ruzzoPackState M x.length B_s ds (clampPC M q₀) 0,
              ruzzoPackState M x.length B_s ds (clampPC M q₁) 0) := by
          unfold ruzzoStepPure; rw [hup]; simp [hpc2]
        have hlt0 := ruzzoPackState_lt M (n := x.length) hds_lt
          (by dsimp [clampPC]; omega : clampPC M q₀ < M.prog.length + 1) (by decide : 0 < 3)
        have hlt1 := ruzzoPackState_lt M (n := x.length) hds_lt
          (by dsimp [clampPC]; omega : clampPC M q₁ < M.prog.length + 1) (by decide : 0 < 3)
        have hl : (ruzzoATMGrid M T_eff S_eff x).mode t (fun _ => ⟨u, hu_lt⟩) = .forallMode := by
          dsimp [ruzzoATMGrid]; rw [hstp]; simp
        have hL : (ruzzoATMGrid M T_eff S_eff x).leftNext t (fun _ => ⟨u, hu_lt⟩) =
            fun _ => ⟨ruzzoPackState M x.length B_s ds (clampPC M q₀) 0, hlt0⟩ := by
          funext _; ext; dsimp [ruzzoATMGrid, B_s]; rw [hstp]
        have hR : (ruzzoATMGrid M T_eff S_eff x).rightNext t (fun _ => ⟨u, hu_lt⟩) =
            fun _ => ⟨ruzzoPackState M x.length B_s ds (clampPC M q₁) 0, hlt1⟩ := by
          funext _; ext; dsimp [ruzzoATMGrid, B_s]; rw [hstp]
        rw [AltGridMachine.eval, hl, hL, hR, ih (q₀, c.2) hH.1 hSp.2.1, ih (q₁, c.2) hH.2 hSp.2.2]
        simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc]
      | goto q =>
        simp only [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hpc] at hH hSp
        refine hstep_det (q, c.2) hH hSp.2 ?_ (by simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc])
        unfold ruzzoStepPure; rw [hup]; dsimp only; simp only [hhf0, ↓reduceIte, hpc2, ruzzoApplyDet]; rfl
      | branchZero r qZ qP =>
        simp only [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hpc] at hH hSp
        refine hstep_det _ hH hSp.2 ?_ (by simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc])
        unfold ruzzoStepPure; rw [hup]; dsimp only; simp only [hhf0, ↓reduceIte, hpc2, ruzzoApplyDet, hds_get r]; rfl
      | branchOdd r qE qO =>
        simp only [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hpc] at hH hSp
        refine hstep_det _ hH hSp.2 ?_ (by simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc])
        unfold ruzzoStepPure; rw [hup]; dsimp only; simp only [hhf0, ↓reduceIte, hpc2, ruzzoApplyDet, hds_get r]; rfl
      | setConst dst v q =>
        simp only [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hpc] at hH hSp
        have hv : v < B_s := by simpa using spaceBoundedRun_inSpace hSp.2 dst
        refine hstep_det _ hH hSp.2 ?_ (by simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc])
        unfold ruzzoStepPure; rw [hup]; dsimp only; simp only [hhf0, ↓reduceIte, hpc2, ruzzoApplyDet, ruzzoPackState]
        rw [ruzzo_ds_set_eq_updateReg M c.2 dst v hv, map_getD_finRange]
      | copy dst src q =>
        simp only [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hpc] at hH hSp
        have hv : c.2 src < B_s := hSp.1 src
        refine hstep_det _ hH hSp.2 ?_ (by simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc])
        unfold ruzzoStepPure; rw [hup]; dsimp only
        simp only [hhf0, ↓reduceIte, hpc2, ruzzoApplyDet, hds_get src, ruzzoPackState]
        rw [ruzzo_ds_set_eq_updateReg M c.2 dst (c.2 src) hv, map_getD_finRange]
      | loadLen dst q =>
        simp only [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hpc] at hH hSp
        have hv : x.length < B_s := by simpa using spaceBoundedRun_inSpace hSp.2 dst
        refine hstep_det _ hH hSp.2 ?_ (by simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc])
        unfold ruzzoStepPure; rw [hup]; dsimp only; simp only [hhf0, ↓reduceIte, hpc2, ruzzoApplyDet, ruzzoPackState]
        rw [ruzzo_ds_set_eq_updateReg M c.2 dst x.length hv, map_getD_finRange]
      | shlBit dst b q =>
        simp only [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hpc] at hH hSp
        have hv : 2 * c.2 dst + b.toNat < B_s := by simpa using spaceBoundedRun_inSpace hSp.2 dst
        refine hstep_det _ hH hSp.2 ?_ (by simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc])
        unfold ruzzoStepPure; rw [hup]; dsimp only
        simp only [hhf0, ↓reduceIte, hpc2, ruzzoApplyDet, hds_get dst, ruzzoPackState]
        rw [ruzzo_ds_set_eq_updateReg M c.2 dst (2 * c.2 dst + b.toNat) hv, map_getD_finRange]
      | shr dst q =>
        simp only [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hpc] at hH hSp
        have hv : c.2 dst / 2 < B_s := by simpa using spaceBoundedRun_inSpace hSp.2 dst
        refine hstep_det _ hH hSp.2 ?_ (by simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc])
        unfold ruzzoStepPure; rw [hup]; dsimp only
        simp only [hhf0, ↓reduceIte, hpc2, ruzzoApplyDet, hds_get dst, ruzzoPackState]
        rw [ruzzo_ds_set_eq_updateReg M c.2 dst (c.2 dst / 2) hv, map_getD_finRange]
      | inc dst q =>
        simp only [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hpc] at hH hSp
        have hv : c.2 dst + 1 < B_s := by simpa using spaceBoundedRun_inSpace hSp.2 dst
        refine hstep_det _ hH hSp.2 ?_ (by simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc])
        unfold ruzzoStepPure; rw [hup]; dsimp only
        simp only [hhf0, ↓reduceIte, hpc2, ruzzoApplyDet, hds_get dst, ruzzoPackState]
        rw [ruzzo_ds_set_eq_updateReg M c.2 dst (c.2 dst + 1) hv, map_getD_finRange]
      | dec dst q =>
        simp only [RuzzoATM.HaltsIn, RuzzoATM.SpaceBoundedRun, RuzzoATM.stepNext, hpc] at hH hSp
        have hv : c.2 dst - 1 < B_s := by simpa using spaceBoundedRun_inSpace hSp.2 dst
        refine hstep_det _ hH hSp.2 ?_ (by simp [RuzzoATM.eval, RuzzoATM.stepNext, hpc])
        unfold ruzzoStepPure; rw [hup]; dsimp only
        simp only [hhf0, ↓reduceIte, hpc2, ruzzoApplyDet, hds_get dst, ruzzoPackState]
        rw [ruzzo_ds_set_eq_updateReg M c.2 dst (c.2 dst - 1) hv, map_getD_finRange]

end RuzzoATMGridPure

end PNP.ClockedFL93RuzzoATMGridCore
