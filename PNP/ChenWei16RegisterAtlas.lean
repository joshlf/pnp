/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ChenWei16RegisterModelCore
import PNP.ChenWei16TreeCounterAndAtomicRegCore
import PNP.ChenWei16BufferHelpAndStepOptTheorem
import PNP.EGWZ19SignalDetectionCore
import PNP.IRT22AnonElectionModelCore
import PNP.GM07SuccinctCellProbeCore

/-!
# Step Optimal Implementations of Large Single-Writer Registers — Atlas (Chen & Wei 2016)

Unified `0`-Mathlib atlas packaging the formalization of Tian Ze Chen and Yuanhao Wei,
*Step Optimal Implementations of Large Single-Writer Registers*, *OPODIS 2016*
(`https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.OPODIS.2016.32`) and
*Theor. Comput. Sci.* (`10.1016/j.tcs.2020.04.008`), linking it to `EGWZ19SignalDetectionCore`,
`IRT22AnonElectionModelCore`, and `GM07SuccinctCellProbeCore`:

1. **Asynchronous Register & Cross-Module Bridges (`Section 1`):** SWMR process bijection with
   `EGWZ19` (`swmrProcEquivProc`, `count_swmrProc_eq_countSteps`), base-step equivalence with
   `IRT22` (`baseAtomicStep`, `applyRMW_toRMWOp`), and the atomic-to-regular trace reduction
   (`IsAtomicRegTrace.toRegular`, `validBaseReg_atomic_toRegular`).
2. **Algorithms 1–3, Modulo Counter, and Combined Step-Optimal Bounds (`Section 2`):** regular
   tree switches (`alg1_isRegular` plus flickering witness `alg1_flicker_not_atomic`), height-1
   atomic switches (`alg2_isAtomic`), wait-free bounded counter (`modCounter_isAtomic` with
   overlapping-block refutation `naive_modCounter_fails_k2_m4`), guarded `ReadCounter`
   helping (`alg3_isAtomic` repairing guarded line 15 and Lemma 3 line 13 `FM_i = 1`, plus
   out-of-bounds refutation `alg3_unguarded_bitrace_oob`), and the combined optimal register
   (`combined_step_optimal_register`).
3. **Pure-`ℕ` Lower Bounds & Refutation Checks (`Section 3`):** cell-probe read depth lower bound
   (`read_tree_depth_lower_bound`), pure-`ℕ` Theorem 12 write-step lower bound
   (`thm12_write_step_lower_bound`) via `Nat.choose_mul` and `(u + 1)^u ≤ 3 * u^u`, binomial
   monotonicity refutation (`thm12_naive_choose_monotone_refuted`), and concrete kernel checks
   (`chenWei16_concrete_checks`).
4. **Master Theorem (`Section 4`):** `ChenWei16RegisterPackage` and `chenWei16_register_atlas`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.ChenWei16RegisterAtlas

open PNP.ChenWei16RegisterModelCore
open PNP.ChenWei16TreeCounterAndAtomicRegCore
open PNP.ChenWei16BufferHelpAndStepOptTheorem
open PNP.EGWZ19SignalDetectionCore
open PNP.IRT22AnonElectionModelCore
open PNP.GM07SuccinctCellProbeCore

/-! ## Section 1: Cross-Module Register, Process, and Operation Bridges -/

/-- The single-writer / `n`-reader process bijection `swmrProcEquivProc` maps `.writer` to `.sig`
and `.reader i` to `.reader i`, preserving schedule step counts (`countSteps`), and `applyRMW`
on an embedded `RWOp` reproduces `baseAtomicStep`. -/
theorem swmr_process_and_step_bridge {n : ℕ} {V : Type} [DecidableEq V]
    (p : SWMRProc n) (l : List (SWMRProc n)) (cur : V) (op : RWOp V) :
    (swmrProcEquivProc n).symm (swmrProcEquivProc n p) = p ∧
    countSteps (swmrProcEquivProc n p) (l.map (swmrProcEquivProc n)) = l.count p ∧
    applyRMW cur op.toRMWOp =
      ((baseAtomicStep cur op).1, (baseAtomicStep cur op).2.toRMWOutcome) := by
  refine ⟨(swmrProcEquivProc n).left_inv p, (count_swmrProc_eq_countSteps p l).symm, ?_⟩
  exact applyRMW_toRMWOp cur op

/-- Bridge to `EGWZ19SignalDetectionCore`: a writer-free schedule leaves the signaler's state
invariant along reachable executions, and atomic high-level traces are always regular. -/
theorem atomic_and_signal_bridge {n : ℕ} {V S_s S_r : Type}
    (sys : SignalDetectionSys n V S_s S_r) (α : Schedule n)
    (initVal : V) (writes reads : List (RegOpRecord n V))
    (hat : IsAtomicRegTrace initVal writes reads) :
    (ReaderOnly α ↔ Proc.sig ∉ α) ∧
    (ReaderOnly α → (sys.exec sys.initConfig α).sigState = sys.initConfig.sigState) ∧
    IsRegularRegTrace initVal writes reads := by
  refine ⟨readerOnly_iff_sig_not_mem α, fun hro => ?_, hat.toRegular⟩
  exact SignalDetectionSys.sigState_exec_of_not_mem sys sys.initConfig
    ((readerOnly_iff_sig_not_mem α).1 hro)

/-! ## Section 2: Concrete Arithmetic and Defect Checks (Kernel `decide`) -/

/-- Kernel-verified checks for `alg3AnnChunks`, `modCounterBlocks`, `Alg 3` unguarded bit-race
OOB witness (`n = 3, k = 1`), naive `choose` monotonicity refutation (`10.choose 5 > 10.choose 9`),
naive `ModCounter` refutation (`m = 4, k = 2`), and Stirling inequality `(u + 1)^u ≤ 3 * u^u`
for `u ∈ {0..6}` plus Theorem 12 constant `2 * Nat.clog 2 (3 * α) + 5` for `α ∈ {1, 2, 4}`. -/
theorem chenWei16_concrete_checks :
    (alg3AnnChunks 3 1 = 4 ∧ ceilLog2 3 = 2 ∧ ceilLog2 (4 * 3) = 4) ∧
    (ceilDiv 4 (2 ^ 2) * (2 ^ 2 - 1) = 3 ∧ modCounterBlocks 4 2 = 2) ∧
    (Nat.choose 10 5 = 252 ∧ Nat.choose 10 9 = 10 ∧ Nat.choose 10 9 < Nat.choose 10 5) ∧
    (algOptUsesAlg2 16 2 = true ∧ algOptUsesAlg2 15 2 = false) ∧
    ((∀ u : Fin 7, (u.1 + 1) ^ u.1 ≤ 3 * u.1 ^ u.1 ∧
      u.1 ^ u.1 ≤ 3 ^ u.1 * Nat.factorial u.1) ∧
      2 * Nat.clog 2 (3 * 1) + 5 = 9 ∧
      2 * Nat.clog 2 (3 * 2) + 5 = 11 ∧
      2 * Nat.clog 2 (3 * 4) + 5 = 13) := by
  refine ⟨by decide, by decide, by decide, by decide, ⟨?_, by decide, by decide, by decide⟩⟩
  decide

/-! ## Section 3: Unified Package and Master Atlas Theorem -/

/-- Master conjunction bundling all main theorems, space/step complexity bounds, cross-domain
bridges (`EGWZ19`, `IRT22`, `GM07`), and negative refutation witnesses (`NC-01`..`NC-04`) of
Chen & Wei (OPODIS 2016 / TCS 2020). -/
structure ChenWei16RegisterPackage : Prop where
  -- Atomic-to-regular reduction and atomic base-register step reduction.
  atomic_to_regular :
    ∀ {n : ℕ} {V : Type} (initVal : V) (writes reads : List (RegOpRecord n V)),
      IsAtomicRegTrace initVal writes reads → IsRegularRegTrace initVal writes reads
  -- Base atomic read/write transition matches `IRT22.applyRMW` on embedded `RWOp`.
  base_rw_matches_rmw :
    ∀ {V : Type} [DecidableEq V] (cur : V) (op : RWOp V),
      applyRMW cur op.toRMWOp =
        ((baseAtomicStep cur op).1, (baseAtomicStep cur op).2.toRMWOutcome)
  -- SWMR process schedule count matches `EGWZ19.countSteps`.
  swmr_count_matches_egwz19 :
    ∀ {n : ℕ} (p : SWMRProc n) (l : List (SWMRProc n)),
      countSteps (swmrProcEquivProc n p) (l.map (swmrProcEquivProc n)) = l.count p
  -- Algorithm 1 regularity and space/step bounds (`O((log m)/k)` steps, `O(m / 2^k)` space).
  alg1_regular_bounds :
    ∀ {n m k : ℕ} (A : Alg1Trace n m k),
      IsRegularRegTrace ⟨0, A.hm⟩ A.writes A.reads ∧
      A.layout.totalNodes ≤ 4 * ceilDiv m (2 ^ k) ∧
      A.layout.height = max 1 (ceilDiv (ceilLog2 m) k)
  -- Refutation `NC-01`: Algorithm 1 can flicker (regular, not atomic).
  alg1_not_atomic_witness :
    IsRegularRegTrace ⟨0, alg1FlickerTrace.hm⟩ alg1FlickerTrace.writes alg1FlickerTrace.reads ∧
    ¬ IsAtomicRegTrace ⟨0, alg1FlickerTrace.hm⟩
        alg1FlickerTrace.writes alg1FlickerTrace.reads
  -- Algorithm 2 atomicity and space/step bounds (`Theorem 1`).
  alg2_atomic_bounds :
    ∀ {n m k : ℕ} (A : Alg2Trace n m k),
      IsAtomicRegTrace ⟨0, A.hm⟩ A.atomic.writes A.atomic.reads ∧
      A.layout.totalNodes ≤ 4 * (ceilDiv (2 * m) (2 ^ k)) ^ 2 ∧
      A.layout.height ≤ 2 * ceilDiv (ceilLog2 m) k + 1
  -- Wait-free bounded modulo-`m` counter atomicity and space/step bounds.
  modCounter_atomic_bounds :
    ∀ {n m k : ℕ} (M : ModCounterTrace n m k),
      IsAtomicModCounterTrace M.hm M.incs M.reads ∧
      M.layout.totalNodes ≤ 4 * ceilDiv (2 * m) (2 ^ k) ∧
      M.layout.height ≤ ceilDiv (ceilLog2 m) k + 1
  -- Refutation `NC-04`: `ceilDiv m (2^k)` overlapping blocks fail for `k = 2, m = 4`.
  modCounter_naive_blocks_refuted :
    ceilDiv 4 (2 ^ 2) * (2 ^ 2 - 1) < 4 ∧
    modCounterBlocks 4 2 = 2 ∧
    4 ≤ modCounterBlocks 4 2 * (2 ^ 2 - 1)
  -- Algorithm 3 atomicity (`Theorem 11`) and space/step bounds (with `[CW16-E1]..[CW16-E3]`).
  alg3_atomic_bounds :
    ∀ {n k l : ℕ} (A : Alg3Trace n k l),
      IsAtomicRegTrace (⟨0, Nat.one_le_two_pow⟩ : Fin (2 ^ l)) A.writes A.reads ∧
      alg3ReadSteps A ≤ 4 * ceilDiv l k + 4 * alg3AnnChunks n k + 14 ∧
      alg3WriteSteps A ≤ 4 * ceilDiv l k + 4 * alg3AnnChunks n k + 14 ∧
      alg3TotalSpace A ≤ 6 * n * ceilDiv l k + n * alg3AnnChunks n k + 21 * n
  -- Refutation `NC-02` (`[CW16-E1]`): unguarded `readarray(A_i)` can decode `rversion ≥ 4 * n`.
  alg3_unguarded_oob_witness :
    alg3AnnChunks 3 1 = 4 ∧
    decodeChunks 4 1 (encodeChunks 4 1 7) = 7 ∧
    decodeChunks 4 1 (encodeChunks 4 1 8) = 8 ∧
    (let rversion := decodeChunks 4 1 (fun j =>
       if j.1 = 0 then encodeChunks 4 1 8 j else encodeChunks 4 1 7 j)
     rversion = 15 ∧ 4 * 3 ≤ rversion)
  -- Combined step-optimal register across `2^(2l) ≤ n` and `n < 2^(2l)` regimes.
  combined_step_optimal :
    ∀ {n k l : ℕ} (R : StepOptRegTrace n k l),
      IsAtomicRegTrace (⟨0, Nat.one_le_two_pow⟩ : Fin (2 ^ l)) R.writes R.reads ∧
      R.maxOpSteps ≤ 12 * ceilDiv l k + 22 ∧
      R.totalSpace ≤ 31 * n * ceilDiv l k
  -- Information-theoretic `GM07` cell-probe read depth lower bound: `⌈l / k⌉ ≤ r`.
  read_depth_lower_bound :
    ∀ {s k l r : ℕ} (_hk : 1 ≤ k) (tree : CellProbeTree s (Fin (2 ^ k)) (Fin (2 ^ l))),
      tree.HasDepthLe r →
      (∀ v : Fin (2 ^ l), ∃ mem : Fin s → Fin (2 ^ k), tree.eval mem = v) →
      ceilDiv l k ≤ r ∧ (k = 1 → l ≤ r)
  -- Pure-`ℕ` write-step lower bound (`Theorem 12`): `l / k ≤ (2 * Nat.clog 2 (3 * α) + 5) * u`.
  write_step_lower_bound :
    ∀ {D k l u α : ℕ} (_R : Regular1R1WImpl D k l u) (_hα : 1 ≤ α) (_hD : D ≤ α * (l / k)),
      l / k ≤ (2 * Nat.clog 2 (3 * α) + 5) * u ∧
      (k = 1 → l ≤ (2 * Nat.clog 2 (3 * α) + 5) * u)
  -- Refutation `NC-03`: naive `D.choose j ≤ D.choose u` fails at `(10, 5, 9)`, replaced by
  -- `Nat.choose_mul` (`D.choose j ≤ D.choose u * u.choose j`).
  choose_monotone_refuted :
    Nat.choose 10 5 = 252 ∧ Nat.choose 10 9 = 10 ∧ Nat.choose 10 9 < Nat.choose 10 5 ∧
    ∀ m j u : ℕ, j ≤ u → u ≤ m → m.choose j ≤ m.choose u * u.choose j

/-- **Master Atlas Theorem (`ChenWei16`):** Complete formalized package of Chen & Wei (2016). -/
theorem chenWei16_register_atlas : ChenWei16RegisterPackage where
  atomic_to_regular := fun _initVal _writes _reads h => h.toRegular
  base_rw_matches_rmw := fun cur op => applyRMW_toRMWOp cur op
  swmr_count_matches_egwz19 := fun p l => (count_swmrProc_eq_countSteps p l).symm
  alg1_regular_bounds := fun A => ⟨alg1_isRegular A, alg1_space_bound A, alg1_step_bound A⟩
  alg1_not_atomic_witness := alg1_flicker_not_atomic
  alg2_atomic_bounds := fun A => ⟨alg2_isAtomic A, alg2_space_bound A, alg2_step_bound A⟩
  modCounter_atomic_bounds := fun M =>
    ⟨modCounter_isAtomic M, modCounter_space_bound M, modCounter_step_bound M⟩
  modCounter_naive_blocks_refuted :=
    ⟨naive_modCounter_fails_k2_m4.1, naive_modCounter_fails_k2_m4.2.1,
      naive_modCounter_fails_k2_m4.2.2.1⟩
  alg3_atomic_bounds := fun A =>
    ⟨alg3_isAtomic A, (alg3_step_bound A).1, (alg3_step_bound A).2, (alg3_space_bound A).2⟩
  alg3_unguarded_oob_witness := alg3_unguarded_bitrace_oob
  combined_step_optimal := fun R => combined_step_optimal_register R
  read_depth_lower_bound := fun hk tree hdepth hsurj =>
    read_tree_depth_lower_bound hk tree hdepth hsurj
  write_step_lower_bound := fun R hα hD => thm12_write_step_lower_bound R hα hD
  choose_monotone_refuted := thm12_naive_choose_monotone_refuted

end PNP.ChenWei16RegisterAtlas
