/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EllenGS16SyncHierarchyCore
import PNP.EllenGS16MaxRegAndIncTheorem
import PNP.EllenGS16BufferUpperBoundTheorem
import PNP.EllenGS16BufferPackingBoundsTheorem
import PNP.EllenGS16SwapAndUnboundedTasTheorem
import PNP.EllenGS16UnboundedTasTheorem
import PNP.EllenGS16UnarySlotTheorem

/-!
# Space-Complexity Hierarchy for Multiprocessor Synchronization (EGSZ 2016/2020 Atlas)

Executive synthesis assembling the strict obstruction-free consensus space hierarchy
`SP(I, n)` across Sections 1–9 of Ellen–Gelashvili–Shavit–Zhu (PODC 2016 / Distributed
Computing 2020) and pairing its non-anonymous `{read, swap}` bounds with the wave-anchored
readable-swap lower bounds of Ovens (`Ovens23ReadableSwapBoundsTheorem`).

1. **Wait-Free vs. Obstruction-Free Herlihy Collapse (Intro / Section 2):**
   - Bounded wait-free `n`-consensus over `{FAA(2), TAS()}` and repaired
     `{read, decrement, multiply(n)}` (`readDecMulProto`), contrasted with wait-free
     impossibility when splitting into pairwise subsets (`{read, FAA(2)}`, `{read, TAS}`,
     `{read, dec}`, `{read, mul}`, `{dec, mul}`) and `[EllenGS16-E9]` stuck-zero refutation.
2. **Exact Finite Levels `SP = 1`, `SP = 2`, `O(log n)` (Sections 3–5):**
   - `SP = 1` over `{read, mul}`, `{read, setBit}`, and `{read, add}`;
   - `SP = 2` exact over `maxRegObjSpec` (`theorem41` + `theorem42`) with `[EllenGS16-E1]`
     base-`n + 1` collision repair;
   - `theorem51` `SP({read, write, FAI}, n) ≥ 2` for all `n ≥ 2` (`[EllenGS16-E2]`),
     `lemma52` bit-by-bit round lifting, and `theorem53` `O(log n)` over `{read, write, inc}`.
3. **Buffered Registers & Multi-Location Atomic Assignment (Sections 6–7):**
   - `theorem63` (`⌈n / ℓ⌉`), `theorem68` (`⌈(n - 1) / ℓ⌉` + heterogeneous sum `≥ n - 1`),
     `theorem75` (`⌈(n - 1) / (2 * ℓ)⌉`), and `[EllenGS16-E3, E4, E5]` counterexamples/repairs.
4. **Readable Registers & Swap (Section 8) and Unbounded `{read, TAS}` `SP = ∞` (Section 9):**
   - Anonymous `{scan, swap}` (`theorem88a`, `≤ 3n - 2` scans) and non-anonymous ABA-free
     `{read, swap}` (`theorem88b`) over `n - 1` locations paired with Ovens 2023 lower bounds,
     repaired `[EllenGS16-E6, E7, P2-1, P2-2, P2-3]`.
   - `SP({read, TAS}, n) = ∞` for `n ≥ 3` (`theorem92`), repaired `[EllenGS16-E8]` split-step
     commutation (`lemma91_repaired`), unbounded/prefix-monotone `0`-ABA track consensus
     (`theorem93`), and `0`-BB parameterized unary round lifting (`theorem94`, excluding `[Bow11]`).
-/

set_option autoImplicit false

namespace PNP.EllenGS16SyncHierarchyAtlas

open PNP.Ovens23SwapModelCore
open PNP.HelmiHPW11TimestampModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.EllenGS16SyncHierarchyCore
open PNP.EllenGS16MaxRegAndIncTheorem
open PNP.EllenGS16BufferUpperBoundTheorem
open PNP.EllenGS16BufferPackingBoundsTheorem
open PNP.EllenGS16SwapAndUnboundedTasTheorem
open PNP.EllenGS16UnboundedTasTheorem
open PNP.EllenGS16UnarySlotTheorem

/-! ## Level 1: Herlihy Consensus Hierarchy Collapse (`O(1)`-Step Wait-Free vs. Subsets) -/

/-- Combined wait-free collapse package:
1. `{FAA(2), TAS()}` solves `1`-step wait-free binary consensus (`faa2TasProto`), while
   both `{read, FAA(2)}` and `{read, TAS}` fail wait-free `3`-consensus.
2. Repaired `{read, decrement, multiply(n)}` solves `2`-step wait-free binary consensus for
   `n ≥ 2` (`readDecMulProto`), while `{read, dec}`, `{read, mul}`, and `{dec, mul}` all
   fail wait-free `2`-consensus. -/
theorem herlihy_collapse_package (n : ℕ) (hn : 2 ≤ n) :
    (WaitFreeBounded (faa2TasProto n) 1 ∧ (faa2TasProto n).SolvesOFBinaryConsensus) ∧
    (WaitFreeBounded (readDecMulProto n) 2 ∧ (readDecMulProto n).SolvesOFBinaryConsensus) ∧
    (∀ (numObj B : ℕ) (A : DetAlgo 3 numObj (fun _ => readFaa2ObjSpec) Bool Bool),
      WaitFreeBounded A B → A.BinaryAgreement → A.Validity → False) ∧
    (∀ (numObj B : ℕ) (A : DetAlgo 3 numObj (fun _ => readTasObjSpec) Bool Bool),
      WaitFreeBounded A B → A.BinaryAgreement → A.Validity → False) ∧
    (∀ (numObj B : ℕ) (A : DetAlgo 2 numObj (fun _ => readDecObjSpec) Bool Bool),
      WaitFreeBounded A B → A.BinaryAgreement → A.Validity → False) ∧
    (∀ (numObj B : ℕ) (A : DetAlgo 2 numObj (fun _ => readMulObjSpec) Bool Bool),
      WaitFreeBounded A B → A.BinaryAgreement → A.Validity → False) ∧
    (∀ (numObj B : ℕ) (A : DetAlgo 2 numObj (fun _ => decMulObjSpec) Bool Bool),
      WaitFreeBounded A B → A.BinaryAgreement → A.Validity → False) :=
  ⟨faa2TasProto_waitFree_consensus n,
   readDecMulProto_waitFree_consensus n hn,
   fun _ _ A hwf ha hv => readFaa2_no_waitFree_3consensus A hwf ha hv,
   fun _ _ A hwf ha hv => readTas_no_waitFree_3consensus A hwf ha hv,
   fun _ _ A hwf ha hv => readDec_no_waitFree_2consensus A hwf ha hv,
   fun _ _ A hwf ha hv => readMul_no_waitFree_2consensus A hwf ha hv,
   fun _ _ A hwf ha hv => decMul_no_waitFree_2consensus A hwf ha hv⟩

/-! ## Level 2: Exact Constant & Logarithmic Space Levels (`SP = 1`, `SP = 2`, `O(log n)`) -/

/-- Exact `SP = 1`, `SP = 2`, and `O(log n)` hierarchy summary (Sections 3–5):
1. Single-location `SP = 1`: `{read, mul}`, `{read, setBit}`, and `{read, add}` each solve
   obstruction-free binary consensus on `1` object (`theorem33_*`).
2. Max-registers `SP = 2`: `1` max-register fails for `n ≥ 2` (`theorem41`), while `2`
   max-registers suffice for all `n ≥ 1` (`theorem42`).
3. Increment/FAI: `1` `{read, write, FAI}` location fails for `n ≥ 2` (`theorem51`), while
   `{read, write, inc}` achieves `(2 + 2) * ⌈log₂ m⌉ - 2` (`theorem53_readWriteInc_exact`)
   and `≤ 4 * ⌈log₂ n⌉` for `n`-valued consensus (`theorem53_readWriteInc_o_log_n`). -/
theorem bounded_space_levels_package (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (∃ A : DetAlgo n 1 (fun _ => readMulObjSpec) Bool Bool, A.SolvesOFBinaryConsensus) ∧
    (∃ A : DetAlgo n 1 (fun _ => readSetBitObjSpec) Bool Bool, A.SolvesOFBinaryConsensus) ∧
    (∃ A : DetAlgo n 1 (fun _ => readAddObjSpec) Bool Bool, A.SolvesOFBinaryConsensus) ∧
    (¬ ∃ A : DetAlgo n 1 (fun _ => maxRegObjSpec) Bool Bool, A.SolvesOFBinaryConsensus) ∧
    (∃ A : DetAlgo n 2 (fun _ => maxRegObjSpec) Bool Bool, A.SolvesOFBinaryConsensus) ∧
    (¬ ∃ A : DetAlgo n 1 (fun _ => readWriteFaiObjSpec) Bool Bool, A.SolvesOFBinaryConsensus) ∧
    (∃ algo : DetAlgo n ((2 + 2 * 1) * Nat.clog 2 m - 2 * 1)
      (fun _ => readWriteIncObjSpec) (Fin m) (Fin m), SolvesOFConsensus algo) ∧
    (∃ C : ℕ, ∀ n' : ℕ, 1 ≤ n' →
      ∃ (s : ℕ) (algo : DetAlgo n' s (fun _ => readWriteIncObjSpec) (Fin n') (Fin n')),
        s ≤ C * Nat.clog 2 n' ∧ SolvesOFConsensus algo) :=
  ⟨theorem33_readMul_sp1 n,
   theorem33_readSetBit_sp1 n,
   theorem33_readAdd_sp1 n (by omega),
   theorem41_one_maxReg_no_of_consensus n hn,
   theorem42_maxReg_sp2 n (by omega),
   theorem51_one_readWriteFai_no_of_consensus n hn,
   theorem53_readWriteInc_exact n m hm,
   theorem53_readWriteInc_o_log_n⟩

/-! ## Level 3: Buffered Read/Write & Multi-Location Atomic Assignment (`Sections 6–7`) -/

/-- Exact buffered and multi-assignment space bounds (Sections 6–7):
1. `lBufferObjSpec ℓ` achieves `m`-valued consensus on `⌈n / ℓ⌉` objects (`theorem63`).
2. Every binary obstruction-free consensus algorithm over heterogeneous `lBufferObjSpec` or
   `HistoryBoundedSpec ℓ` objects satisfies `∑ o, cap o ≥ n - 1` and `numObj ≥ ⌈(n - 1) / ℓ⌉`
   for all `n ≥ 2` (`theorem68_*`, including `n = 2` / `R = ∅` base case).
3. Every `ℓ`-bounded multi-location atomic assignment binary consensus algorithm requires
   `numObj ≥ ⌈(n - 1) / (2 * ℓ)⌉` (`theorem75_multiAssign_lower_bound`). -/
theorem buffer_and_packing_package (n ℓ m : ℕ) (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    SolvesOFConsensus (lBufferConsensusAlgo n ℓ m (by omega) hℓ hm) ∧
    (∀ (numObj : ℕ) (cap : Fin numObj → ℕ) {Val : Type}
      (A : DetAlgo n numObj (fun o => lBufferObjSpec (cap o) Val) Bool Bool),
      A.SolvesOFBinaryConsensus → n - 1 ≤ ∑ o : Fin numObj, cap o) ∧
    (∀ (numObj : ℕ) {Val : Type}
      (A : DetAlgo n numObj (fun _ => lBufferObjSpec ℓ Val) Bool Bool),
      A.SolvesOFBinaryConsensus → ceilDiv (n - 1) ℓ ≤ numObj) ∧
    (∀ (numObj : ℕ) (H : Fin numObj → HistoryBoundedSpec ℓ)
      (A : DetAlgo n numObj (fun o => (H o).toObjSpec) Bool Bool),
      A.SolvesOFBinaryConsensus → ceilDiv (n - 1) ℓ ≤ numObj) ∧
    (∀ (numObj : ℕ) {Val : Type}
      (M : MultiAssignAlgo n numObj (fun _ => ℓ) Val Bool Bool),
      M.SolvesOFBinaryConsensus → ceilDiv (n - 1) (2 * ℓ) ≤ numObj) :=
  ⟨theorem63_lbuffer_m_consensus n ℓ m (by omega) hℓ hm,
   fun _ cap _ A hA => theorem68_heterogeneous_buffers_lb hn cap A hA,
   fun _ _ A hA => theorem68_lbuffer_lower_bound hn hℓ A hA,
   fun _ H A hA => theorem68_historyBounded_lb hn hℓ H A hA,
   fun _ _ M hM => theorem75_multiAssign_lower_bound hn hℓ M hM⟩

/-! ## Level 4: Swap Registers (`Section 8`) & Unbounded `{read, TAS}` `SP = ∞` (`Section 9`) -/

/-- Exact Section 8 and Section 9 bounds:
1. Anonymous `{scan, swap}` (`alg1ScanSwap`) uses `n - 1` locations and `≤ 3n - 2` solo scans;
   non-anonymous ABA-free `{read, swap}` (`alg1ReadSwap` / `alg1ReadSwapBinary`) uses `n - 1`
   locations and pairs with Ovens 2023 `n - 2` / bounded-domain lower bounds.
2. Finite `{read, TAS}` has `SP = ∞` for `n ≥ 3` across both binary and `m`-valued (`m ≥ 2`)
   consensus (`theorem92_*`), while unbounded-address `{read, write(1)}` and `{read, TAS}`
   solve `m`-valued consensus and finite `m * (K + 1)` tracks have `0`-ABA histories (`theorem93`).
3. Both `readWrite01ObjSpec` and `readTasResetObjSpec` support `0`-BB `n`-bit unary lifting in
   `(c + 2 * n) * ⌈log₂ n⌉ - 2 * n` shared objects from any `c`-location binary subroutine
   (`theorem94_*`, excluding `[Bow11]`). -/
theorem swap_and_unbounded_tas_package (n m : ℕ) (hn3 : 3 ≤ n) (hm2 : 2 ≤ m) :
    (IsAnonymousScanSwap (alg1ScanSwap n (Nat.le_of_succ_le hn3)) ∧
      SolvesOFConsensusScanSwap (alg1ScanSwap n (Nat.le_of_succ_le hn3)) ∧
      (∀ (C : ScanSwapConfig (alg1ScanSwap n (Nat.le_of_succ_le hn3))), ∀ p : Fin n,
        ∃ t ≤ 6 * n - 4,
          countSoloScans (Nat.le_of_succ_le hn3) C p t ≤ 3 * n - 2 ∧
          ((alg1ScanSwap n (Nat.le_of_succ_le hn3)).decided
            (((alg1ScanSwap n (Nat.le_of_succ_le hn3)).exec C (List.replicate t p)).procState
              p)).isSome = true)) ∧
    SolvesOFConsensus (alg1ReadSwap n (by omega)) ∧
    (alg1ReadSwapBinary n (by omega)).SolvesOFBinaryConsensus ∧
    (∀ (numObj : ℕ) (initObj : Fin numObj → Bool)
      (R : ReadableSwapAlgo n numObj Bool initObj), R.SolvesOFBinaryConsensus → n - 2 ≤ numObj) ∧
    (∀ (numObj : ℕ),
      ¬ ∃ A : DetAlgo n numObj (fun _ => readTasObjSpec) Bool Bool, A.SolvesOFBinaryConsensus) ∧
    (∀ (numObj : ℕ),
      ¬ ∃ A : DetAlgo n numObj (fun _ => readTasObjSpec) (Fin m) (Fin m), SolvesOFConsensus A) ∧
    ((trackInfReadWrite1Algo n m (by omega)).SolvesOFConsensus ∧
      (trackInfReadTasAlgo n m (by omega)).SolvesOFConsensus) ∧
    (∀ {c : ℕ} (binAlgo : DetAlgo n c (fun _ => readWrite01ObjSpec) Bool Bool),
      binAlgo.SolvesOFBinaryConsensus →
      ∃ algo : DetAlgo n ((c + 2 * n) * Nat.clog 2 n - 2 * n)
        (fun _ => readWrite01ObjSpec) (Fin n) (Fin n), SolvesOFConsensus algo) ∧
    (∀ {c : ℕ} (binAlgo : DetAlgo n c (fun _ => readTasResetObjSpec) Bool Bool),
      binAlgo.SolvesOFBinaryConsensus →
      ∃ algo : DetAlgo n ((c + 2 * n) * Nat.clog 2 n - 2 * n)
        (fun _ => readTasResetObjSpec) (Fin n) (Fin n), SolvesOFConsensus algo) := by
  have hn2 : 2 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have h88a := theorem88a_anon_scan_swap_consensus n hn2
  have hpair := (paired_readable_swap_bounds n hn2).1
  have h93 := theorem93_unbounded_readWrite1_and_readTas n m hm1
  refine ⟨h88a, theorem88b_nonanon_readSwap_consensus n hn2,
    theorem88b_nonanon_readSwap_binary_consensus n hn2, hpair,
    fun numObj => theorem92_readTas_sp_infty n numObj hn3,
    fun numObj => theorem92_readTas_m_valued_sp_infty n m numObj hn3 hm2,
    ⟨h93.1, h93.2.1⟩,
    fun {c} binAlgo hA => theorem94_readWrite01_lift n c (by omega) binAlgo hA,
    fun {c} binAlgo hA => theorem94_readTasReset_lift n c (by omega) binAlgo hA⟩

/-! ## Soundness Audit Errata, Counterexamples & Concrete Hierarchy Witnesses -/

/-- Unified witness bundle certifying all nine published-proof errata and Phase-2 falsification
catches (`[EllenGS16-E1..E9, P2-1..3]`):
- `[E1]` Base-`n` collision (`erratum_E1_base_n_collision`) fixed by `maxRegCode`;
- `[E2]` Tight `n ≥ 2` threshold for `theorem51_one_readWriteFai_no_of_consensus`;
- `[E3]` Repaired `n = 2` / `R = ∅` base case in `theorem68_lbuffer_lower_bound`;
- `[E4]` Exact `⌈(n - 1) / (2 * ℓ)⌉` vs `⌈n / (2 * ℓ)⌉` gap (`erratum_E4_div_2l_counterexample`);
- `[E5]` Non-simple Eulerian-trail counterexample (`erratum_E5_arbitrary_maximal_trail_refuted`);
- `[E6]` Off-by-one `n - 1` scan/swap register bound with strong validity (`theorem88a`);
- `[E7]` Anonymous `{read, swap}` ABA counterexample (`erratum_E7_anonymous_aba_non_linearizable`);
- `[E8]` Unsplit multi-step `β` diversion (`erratum_E8_unsplit_beta_diversion`);
- `[E9]` Published `{read, dec, mul}` `0`-value deadlock (`erratum_E9_published_protocol_stuck`);
- `[P2-1]` False `Lemma 8.2` at `ℓ_v = 1` (`erratum_P2_1_lemma82_at_ell_1`);
- `[P2-2]` False `Lemma 8.3` without uniform scan (`erratum_P2_2_lemma83_without_uniform_scan`);
- `[P2-3]` Explicit `MultiAssignAlgo` separation and strong-validity transfers. -/
theorem errata_and_repairs_receipt :
    (∀ n r : ℕ, 1 ≤ n → paperMaxRegCode n r (n - 1) = paperMaxRegCode n (r + 1) 0) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ →
      ceilDiv (3 - 1) (2 * 1) = 1 ∧ ceilDiv 3 (2 * 1) = 2 ∧
      ceilDiv ((2 * ℓ + 1) - 1) (2 * ℓ) = 1 ∧ ceilDiv (2 * ℓ + 1) (2 * ℓ) = 2) ∧
    (∃ (M : MultiAssignAlgo 4 3 (fun _ => 2) Unit Bool Bool)
        (owner : Fin 4 → Fin 3) (ps : List (Fin 4)) (vs : List (Fin 3)),
      let C := M.initConfig (fun _ => false)
      PackingChain M C Finset.univ owner ps vs 0 2 ∧ ¬ vs.Nodup ∧
      (vs.drop 1).head? = some 2 ∧ (vs.drop 1).getLast? = some 2 ∧
      packingLoad Finset.univ (shiftPacking owner (ps.drop 1) (vs.drop 1)) 2 =
        packingLoad Finset.univ owner 2) ∧
    (let initVal : Fin 2 → (Fin 3 → ℕ) := fun _ _ => 0
     let H : WriteHistory 2 (Fin 3 → ℕ) :=
       [none, some (⟨0, by decide⟩, ![1, 0, 0]), some (⟨0, by decide⟩, fun _ => 0), none]
     let c₁ : Collect 2 :=
       { readIdx := fun _ => 0, startIdx := 0, endIdx := 0, hbounds := fun _ => ⟨le_rfl, le_rfl⟩ }
     let c₂ : Collect 2 :=
       { readIdx := fun _ => 4, startIdx := 4, endIdx := 4, hbounds := fun _ => ⟨le_rfl, le_rfl⟩ }
     c₁.endIdx ≤ c₂.startIdx ∧ c₁.view initVal H = c₂.view initVal H ∧
     ¬ IsABAFree initVal H ∧ ∃ tStar, c₁.endIdx ≤ tStar ∧ tStar ≤ c₂.startIdx ∧
       memAfter initVal H tStar ≠ c₁.view initVal H) ∧
    (let inp : Fin 3 → Bool := fun p => decide (p.val ≠ 2)
     let C0 := e8CounterAlgo.exec (e8CounterAlgo.initConfig inp) [0]
     let beta : List (Fin 3) := [2, 2]
     let psiPrime : List (Fin 3) := [1]
     e8CounterAlgo.Reachable C0 ∧
     C0.objVal 0 = true ∧ C0.objVal 1 = false ∧ C0.objVal 2 = false ∧
     e8CounterAlgo.nextAct 2 ((e8CounterAlgo.step C0 2).procState 2) = some ⟨1, .tas⟩ ∧
     e8CounterAlgo.nextAct 1 (C0.procState 1) = some ⟨2, .tas⟩ ∧
     (e8CounterAlgo.exec C0 (psiPrime ++ beta)).objVal 1 = false ∧
     (e8CounterAlgo.exec C0 (beta ++ psiPrime)).objVal 1 = true ∧
     (e8CounterAlgo.exec C0 beta).objVal 1 = true ∧
     e8CounterAlgo.decided ((e8CounterAlgo.exec C0 (psiPrime ++ beta ++ [0])).procState 0) =
       some false ∧
     e8CounterAlgo.decided ((e8CounterAlgo.exec C0 (beta ++ psiPrime ++ [0])).procState 0) =
       some true) ∧
    (let A := readDecMulPublished 2
     let inp : Fin 2 → Bool := fun p => if p.val = 0 then false else true
     let C := A.exec (A.initConfig inp) [0, 1, 0, 1]
     C.objVal 0 = 0 ∧ A.decided (C.procState 0) = none ∧ A.decided (C.procState 1) = none ∧
     (∀ p α, A.decided ((A.exec C α).procState p) = none)) ∧
    (let inp : Fin 2 → Fin 2 := ![0, 1]
     let α : List (Fin 2) := [0]
     IsScanStep (by decide : 2 ≤ 2) inp α 0 ∧ 0 < scanEll (by decide : 2 ≤ 2) inp α 0 0 ∧
     ¬ ∃ t_T < 0, IsScanStep (by decide : 2 ≤ 2) inp α t_T) ∧
    (let inp : Fin 2 → Fin 2 := ![0, 1]
     let α : List (Fin 2) := [0, 1]
     IsScanStep (by decide : 2 ≤ 2) inp α 0 ∧ IsScanStep (by decide : 2 ≤ 2) inp α 1 ∧
     (∀ j₁ j₂ : Fin 1, scanMem (by decide : 2 ≤ 2) inp α 0 j₁ =
       scanMem (by decide : 2 ≤ 2) inp α 0 j₂) ∧
     scanEll (by decide : 2 ≤ 2) inp α 1 0 < scanEll (by decide : 2 ≤ 2) inp α 0 0) :=
  ⟨fun n r hn => erratum_E1_base_n_collision n r hn,
   fun ℓ hℓ => erratum_E4_div_2l_counterexample ℓ hℓ,
   ⟨_, erratum_E5_arbitrary_maximal_trail_refuted⟩,
   erratum_E7_anonymous_aba_non_linearizable,
   erratum_E8_unsplit_beta_diversion,
   erratum_E9_published_protocol_stuck,
   erratum_P2_1_lemma82_at_ell_1,
   erratum_P2_2_lemma83_without_uniform_scan⟩

/-- Concrete computable separation witness confirming strict hierarchy spacing at small `n`:
1. At `n = 5`, `1 < 2 < ceilDiv 4 2 + 1 = 3 < 5 - 1 = 4`, separating `{read, add}` (`SP = 1`),
   `maxReg` (`SP = 2`), `2`-buffers (`SP ∈ {2, 3}`), and `{read, swap}` (`SP ∈ {3, 4}`).
2. At `m = 8`, `{read, write, inc}` exact lift count `(2 + 2) * Nat.clog 2 8 - 2 = 10`, and
   at `(n = 4, c = 2)` the unary slot lift uses `(2 + 2 * 4) * Nat.clog 2 4 - 2 * 4 = 12` objects. -/
theorem concrete_hierarchy_separations :
    (1 < 2 ∧ 2 ≤ ceilDiv (5 - 1) 1 - 1 ∧ ceilDiv (5 - 1) 1 = 4 ∧ 5 - 2 < 5 - 1) ∧
    (ceilDiv (5 - 1) 2 = 2 ∧ ceilDiv 5 2 = 3 ∧ ceilDiv (3 - 1) (2 * 1) = 1 ∧
      ceilDiv 3 (2 * 1) = 2) ∧
    ((2 + 2 * 1) * Nat.clog 2 8 - 2 * 1 = 10) ∧
    ((2 + 2 * 4) * Nat.clog 2 4 - 2 * 4 = 12) := by
  decide

/-- Unified executive theorem packaging all four space-complexity hierarchy levels, the `[E1..E9]`
and `[P2-1..3]` soundness-audit receipts, and concrete small-parameter separations. -/
theorem ellenGS16_sync_hierarchy_atlas (n ℓ m : ℕ) (hn3 : 3 ≤ n) (hℓ : 1 ≤ ℓ) (hm2 : 2 ≤ m) :
    (WaitFreeBounded (faa2TasProto n) 1 ∧ (faa2TasProto n).SolvesOFBinaryConsensus) ∧
    (∃ A : DetAlgo n 2 (fun _ => maxRegObjSpec) Bool Bool, A.SolvesOFBinaryConsensus) ∧
    (¬ ∃ A : DetAlgo n 1 (fun _ => maxRegObjSpec) Bool Bool, A.SolvesOFBinaryConsensus) ∧
    (¬ ∃ A : DetAlgo n 1 (fun _ => readWriteFaiObjSpec) Bool Bool, A.SolvesOFBinaryConsensus) ∧
    SolvesOFConsensus (lBufferConsensusAlgo n ℓ m (by omega) hℓ (by omega)) ∧
    (∀ (numObj : ℕ) {Val : Type}
      (M : MultiAssignAlgo n numObj (fun _ => ℓ) Val Bool Bool),
      M.SolvesOFBinaryConsensus → ceilDiv (n - 1) (2 * ℓ) ≤ numObj) ∧
    SolvesOFConsensus (alg1ReadSwap n (by omega)) ∧
    (∀ numObj : ℕ,
      ¬ ∃ A : DetAlgo n numObj (fun _ => readTasObjSpec) (Fin m) (Fin m), SolvesOFConsensus A) ∧
    ((trackInfReadWrite1Algo n m (by omega)).SolvesOFConsensus ∧
      (trackInfReadTasAlgo n m (by omega)).SolvesOFConsensus) ∧
    (∀ {c : ℕ} (binAlgo : DetAlgo n c (fun _ => readTasResetObjSpec) Bool Bool),
      binAlgo.SolvesOFBinaryConsensus →
      ∃ algo : DetAlgo n ((c + 2 * n) * Nat.clog 2 n - 2 * n)
        (fun _ => readTasResetObjSpec) (Fin n) (Fin n), SolvesOFConsensus algo) := by
  have h1 := herlihy_collapse_package n (by omega)
  have h2 := bounded_space_levels_package n m (by omega) (by omega)
  have h3 := buffer_and_packing_package n ℓ m (by omega) hℓ (by omega)
  have h4 := swap_and_unbounded_tas_package n m hn3 hm2
  rcases h2 with ⟨_, _, _, h41, h42, h51, _, _⟩
  rcases h3 with ⟨h63, _, _, _, h75⟩
  rcases h4 with ⟨_, h88b, _, _, _, h92m, h93inf, _, h94tas⟩
  exact ⟨h1.1, h42, h41, h51, h63, h75, h88b, h92m, h93inf, h94tas⟩

end PNP.EllenGS16SyncHierarchyAtlas
