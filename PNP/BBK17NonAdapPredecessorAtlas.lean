/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GM07SuccinctCellProbeCore
import PNP.BBK17NonAdapCellProbeCore
import PNP.BBK17DynamicPredLowerBound
import PNP.BBK17RangeTreeAndMemorylessTheorem

/-!
# Boninger–Brody–Kephart (2017) Non-Adaptive Dynamic Predecessor Atlas

Unified theorem package and kernel-checked executable witnesses for:
- Joseph Boninger, Joshua Brody, and Owen Kephart, *Non-Adaptive Data Structure Bounds for Dynamic
  Predecessor Search*, FSTTCS 2017, LIPIcs Vol. 93, Art. 20, pp. 20:1–20:12 (2018),
  `doi:10.4230/LIPIcs.FSTTCS.2017.20`.

This atlas carries zero direct `Mathlib` imports, anchoring solely on `PNP.GM07SuccinctCellProbeCore`
and the three `BBK17` modules. All theorems are proved purely in `ℕ` with zero real numbers, zero
rationals, zero measure theory, and zero black-box assumptions.

## Contents

1. **Unified Theorem Package (`Section 1`):**
   `BBK17NonAdapPredecessorPackage` and `bbk17_nonadap_predecessor_atlas` assemble all numbered
   results of the paper: `Definition 5` & `Fact 6` (with `GM07SuccinctCellProbeCore` bridge),
   wrap-around reduction, `Claim 11` (order-embedding direct standard-`Pred` spread-out family),
   `Lemma 9` (exact `ℕ` coding guard and `5w`-cap wrapper), `Claim 10` (iterative pigeonhole
   induction and `w * t_u ≥ 6` threshold), `Theorems 1 & 7`, `Corollaries 2 & 8`, `Theorem 3`
   (executable height-`h` packed non-adaptive binary range tree and optimal word packing),
   `Theorem 4` (memoryless `Max()` and `Predecessor` lower bounds plus capacity-`n` binomial
   strengthening), and all formal counterexamples for subtle paper boundary cases.
2. **Kernel-Checked Executable Witnesses (`Section 2`):**
   - `packedRangeTree_m8_h2_decide_witness`: live `decide`-verified execution trace of the
     height-`2` packed non-adaptive range tree (`m = 8, k = 3, h = 2, w = 12`, `3` nodes/cell,
     `5` cells total) across insertions, predecessor queries (including `none`), deletions, and
     exact probe-count checks.
   - `memorylessMax_m4_w2_decide_witness`: live `decide`-verified execution of the memoryless
     `Max()` encoder and iterated-`Delete(Max())` decoder on a `3`-cell (`m = 4, w = 2, t_q = 2`)
     bitmask data structure with adversarial background junk outside `C_Max`.
   - `spreadSubset_direct_predStd_witness`: concrete order-embedding spread-out subset inside
     sparse `A = {1, 20, 40, 60, 80, 99} ⊆ Fin 100` delivering at least `b + 1 = 4` standard
     predecessor queries.
   - `bbk17_errata_decide_witness`: combined `decide`-verified numerical witness bundle for every
     audited boundary counterexample.
-/

set_option autoImplicit false

namespace PNP.BBK17NonAdapPredecessorAtlas

open PNP.GM07SuccinctCellProbeCore
open PNP.BBK17NonAdapCellProbeCore
open PNP.BBK17DynamicPredLowerBound
open PNP.BBK17RangeTreeAndMemorylessTheorem

/-! ### Section 1: Unified Theorem Package for Boninger–Brody–Kephart (2017) -/

/-- Unified theorem package bundling 100% of Boninger–Brody–Kephart (FSTTCS 2017):
Definition 5 & Fact 6, wrap-around reduction, Claim 11, Lemma 9, Claim 10, Theorems 1 & 7,
Corollaries 2 & 8, Theorem 3 (packed non-adaptive range tree), Theorem 4 (memoryless `Max()` &
`Predecessor` lower bounds with capacity-`n` binomial strengthening), the `GM07SuccinctCellProbeCore`
bridge, and all formal boundary counterexamples. -/
structure BBK17NonAdapPredecessorPackage : Prop where
  -- Fact 6 (Coding Lower Bound) and its direct derivation via `GM07SuccinctCellProbeCore`.
  fact6_coding :
    ∀ (S : Type) [Fintype S] (k : ℕ), CodingProcedure S k →
      Fintype.card S ≤ 2 ^ k ∧ Nat.clog 2 (Fintype.card S) ≤ k
  -- Factor-2 non-adaptive wrap-around predecessor reduction (`predStd → predWrap`).
  wrap_around_reduction :
    ∀ (m s w t_u t_q n : ℕ) (hm : 0 < m)
      (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q),
      ds.SolvesPredecessor n → (ds.toWrapAround hm).SolvesWrapPredecessor n
  -- Claim 11 (repaired order-embedding spread-out family with `b + 1` standard `Pred` queries
  -- and unconditional `(b + 1) - E > E` decoding separation).
  claim11_spread_family :
    (∀ (m : ℕ) (A : Finset (Fin m)) (w α : ℕ) (hα : 2 * α ≤ w),
      (spreadFamily A w α hα).card = (A.card / w) ^ α ∧
        (∀ T ∈ spreadFamily A w α hα, T ⊆ A ∧ T.card = α) ∧
        (∀ (x : Fin α → Fin (A.card / w)) (j : Fin m),
          j ∈ spreadSubset A w α hα x →
            A.card / w + 1 ≤
              (A.filter (fun i => predStd (spreadSubset A w α hα x) i = some j)).card)) ∧
    (∀ (A_card w E : ℕ), 0 < w → 2 * w * E < A_card →
      E < A_card / w + 1 ∧
        E < (A_card / w + 1) - E ∧
        A_card + 3 ≤ 2 * w * ((A_card / w + 1) - E))
  -- Lemma 9 (Main Technical Lemma under exact `ℕ` coding guard `2 ^ (w * |C|) < (|A| / w) ^ α`
  -- and paper-style `m ≤ (|A| / w) ^ 4` / `5w`-cap corollary).
  lemma9_main :
    (∀ (m s w t_u t_q n : ℕ)
      (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q),
      ds.SolvesInsertOnlyPredecessor n →
      ∀ (C : Finset (Fin s)) (A : Finset (Fin m)),
        2 ^ (w * C.card) < (A.card / w) ^ (alphaParam n w) →
        ∃ j ∈ A, ∃ A' ⊆ A,
          A.card ≤ w ^ 2 * A'.card ∧
          ∀ i ∈ A', ¬ ds.CellSetSatisfies C (.insert j) i) ∧
    (∀ (m s w t_u t_q n : ℕ)
      (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q),
      ds.SolvesInsertOnlyPredecessor n →
      ∀ (C : Finset (Fin s)) (A : Finset (Fin m)),
        2 ≤ m → 1 ≤ alphaParam n w →
        m ≤ (A.card / w) ^ 4 → 2 ^ (5 * w * C.card) ≤ m ^ alphaParam n w →
        ∃ j ∈ A, ∃ A' ⊆ A,
          A.card ≤ w ^ 2 * A'.card ∧
          ∀ i ∈ A', ¬ ds.CellSetSatisfies C (.insert j) i)
  -- Claim 10 (iterative pigeonhole induction and `w * t_u ≥ 6` bridge to the `5w` cap).
  claim10_induction :
    (∀ (m s w t_u t_q n : ℕ)
      (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q),
      ds.SolvesInsertOnlyPredecessor n → 1 ≤ m → 1 ≤ n → 2 ≤ w →
      ∀ k : ℕ, 1 ≤ k → (w * t_u) ^ (2 * w * (k - 1)) ≤ m ^ (alphaParam n w) →
        ∃ (C : Finset (Fin s)) (A : Finset (Fin m)),
          C.card = k ∧
          m ≤ w ^ (2 * (k - 1)) * t_u ^ k * A.card ∧
          ∀ i ∈ A, C ⊆ ds.queryCells i) ∧
    (∀ (m w t_u α k : ℕ), 6 ≤ w * t_u → (w * t_u) ^ (2 * w * k) ≤ m ^ α →
      2 ^ (5 * w * k) ≤ m ^ α)
  -- Theorems 1 & 7 (non-adaptive dynamic predecessor lower bound, holding already for
  -- insert-only data structures directly on standard `predStd`).
  theorems1_and_7 :
    ∀ (m s w t_u t_q n : ℕ)
      (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q),
      ds.SolvesInsertOnlyPredecessor n → 1 ≤ m → 1 ≤ n → 2 ≤ w →
      m ^ (alphaParam n w) < (w * t_u) ^ (2 * w * t_q) ∧
        alphaParam n w * Nat.log 2 m < 2 * w * t_q * Nat.clog 2 (w * t_u) ∧
        (alphaParam n w * Nat.log 2 m) / (2 * w * Nat.clog 2 (w * t_u)) < t_q
  -- Corollaries 2 & 8 (`max(t_q, t_u)` tradeoffs for `n ≥ w / 2` and `n < w / 2`).
  corollaries2_and_8 :
    ∀ (m s w t_u t_q n : ℕ)
      (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q),
      ds.SolvesPredecessor n → 1 ≤ m → 1 ≤ n → 2 ≤ w → Nat.log 2 m ≤ w →
      (w / 2 ≤ n → Nat.log 2 m ≤ 12 * max t_q t_u * Nat.clog 2 w) ∧
        (n < w / 2 → n * Nat.log 2 m ≤ 4 * w * max t_q t_u * Nat.clog 2 w)
  -- Theorem 3 (executable height-`h` packed non-adaptive range tree and optimal word packing).
  theorem3_range_tree :
    (∀ (m k h w n : ℕ) (hk : m ≤ 2 ^ k) (hh : 1 ≤ h) (hw : (2 ^ h - 1) * nodeBits m ≤ w),
      (packedRangeTreeDS m k h w hk hh hw).SolvesPredecessor n ∧
        (∀ i : Fin m,
          ((packedRangeTreeDS m k h w hk hh hw).updateCells (.insert i)).card ≤ k / h + 1) ∧
        (∀ i : Fin m,
          ((packedRangeTreeDS m k h w hk hh hw).updateCells (.delete i)).card ≤ 2 * (k / h + 1)) ∧
        (∀ i : Fin m,
          ((packedRangeTreeDS m k h w hk hh hw).queryCells i).card ≤ 2 * (k / h + 1))) ∧
    (∀ (m w n : ℕ) (hm : 1 ≤ m) (hwm : nodeBits m ≤ w),
      let k := Nat.clog 2 m
      let h := Nat.log 2 (w / nodeBits m + 1)
      let t := 2 * (k / h + 1) - 1
      1 ≤ h ∧ (2 ^ h - 1) * nodeBits m ≤ w ∧
        ∃ (s : ℕ) (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t t),
          ds.SolvesPredecessor n ∧ t ≤ 2 * (k / h + 1))
  -- Theorem 4 (memoryless `Max()` & `Predecessor` lower bounds and capacity-`n` binomial
  -- strengthening).
  theorem4_memoryless :
    (∀ (m s w t_u t_q n : ℕ)
      (ds : MemorylessDynDS (UpdateOp m) Unit (Option (Fin m)) s w t_u t_q),
      ds.toNonAdapDynDS.SolvesMax n →
      (∑ r ∈ Finset.range (n + 1), m.choose r) ≤ 2 ^ (w * t_q) ∧
        (m ≤ n → m ≤ w * t_q ∧ m ≤ w * max t_q t_u)) ∧
    (∀ (m s w t_u t_q n : ℕ)
      (ds : MemorylessDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q),
      ds.toNonAdapDynDS.SolvesPredecessor n → m ≤ n →
      m ≤ w * t_q ∧ m ≤ w * max t_q t_u)
  -- Bridge to `PNP.GM07SuccinctCellProbeCore`: every non-adaptive query embeds faithfully into
  -- `CellProbeTree` and every dynamic snapshot embeds into `SuccinctDS`.
  gm07_bridge :
    ∀ (U Q A D : Type) (s w t_u t_q : ℕ)
      (ds : NonAdapDynDS U Q A s w t_u t_q) (opsOf : D → List U),
      (∀ q : Q, (ds.queryToGM07Tree q).HasDepthLe t_q) ∧
        (∀ (q : Q) (mem : Mem s w),
          (ds.queryToGM07Tree q).probedCells mem = ds.queryCells q ∧
          (ds.queryToGM07Tree q).eval mem = ds.evalQuery q mem) ∧
        (∀ (d : D) (q : Q),
          ((ds.toGM07SuccinctDS opsOf).query q).eval ((ds.toGM07SuccinctDS opsOf).encode d) =
            ds.evalQuery q (ds.runOps (opsOf d)))
  -- Formal counterexamples witnessing every audited proof boundary and parameter guard.
  boundary_counterexamples :
    (∀ A : Finset (Fin 100),
      A = {⟨1, by decide⟩, ⟨20, by decide⟩, ⟨40, by decide⟩,
           ⟨60, by decide⟩, ⟨80, by decide⟩, ⟨99, by decide⟩} →
      A.card = 6 ∧ (⟨4, by decide⟩ : Fin 100) ∉ A) ∧
    (2 * 2 * 2 < 9 ∧ 9 / 2 - 2 = 2 ∧ 2 < (9 / 2 + 1) - 2) ∧
    ((4 * 1) ^ 2 < 2 ^ 5 ∧ ∀ wt : ℕ, 6 ≤ wt → 2 ^ 5 < wt ^ 2) ∧
    (6 - ((2 * 0 + 1) * (6 / 2) + 2) < 6 / 2 + 1 ∧
      6 / 2 + 1 ≤ 6 - (2 * 0 * (6 / 2) + 2)) ∧
    (10 ^ 4 ≤ 10406 ∧ 10406 ≤ 103 ^ 2 ∧ (103 / 10) ^ 4 < 10406) ∧
    (2 ^ Nat.clog 2 8 < 8 + 1 ∧ 8 + 1 ≤ 2 ^ nodeBits 8) ∧
    (singletonMemlessMaxDS.toNonAdapDynDS.SolvesMax 1 ∧ 4 * max 1 1 < 8)

/-- Master certificate assembling all results of Boninger–Brody–Kephart (FSTTCS 2017) into
`BBK17NonAdapPredecessorPackage`. -/
theorem bbk17_nonadap_predecessor_atlas : BBK17NonAdapPredecessorPackage where
  fact6_coding _ _ _ cp := ⟨fact6_via_gm07 cp, fact6_coding_clog_le cp⟩
  wrap_around_reduction _ _ _ _ _ _ hm _ h := h.toWrapAround hm
  claim11_spread_family :=
    ⟨fun _ A w α hα =>
      ⟨(claim11_spread_family_card A w α hα).1,
       (claim11_spread_family_card A w α hα).2,
       fun x _ hj => card_predStd_eq_ge_blockSize_succ A w α hα x hj⟩,
     fun _ _ _ hw hE => decoding_threshold_separation hw hE⟩
  lemma9_main :=
    ⟨fun _ _ _ _ _ _ ds hsolve C A hguard => lemma9_main_technical ds hsolve C A hguard,
     fun _ _ _ _ _ _ ds hsolve C A hm hα hb4 hcap5 =>
       lemma9_of_b4_and_5w_cap ds hsolve C A hm hα hb4 hcap5⟩
  claim10_induction :=
    ⟨fun _ _ _ _ _ _ ds hsolve hm hn hw => claim10_iterated_pigeonhole ds hsolve hm hn hw,
     fun _ _ _ _ _ h6 hexp => five_w_cap_of_wtu_ge_six h6 hexp⟩
  theorems1_and_7 _ _ _ _ _ _ ds hsolve hm hn hw :=
    ⟨theorem1_nonadap_pred_exp ds hsolve hm hn hw,
     (theorem1_nonadap_pred_lower_bound ds hsolve hm hn hw).1,
     (theorem1_nonadap_pred_lower_bound ds hsolve hm hn hw).2⟩
  corollaries2_and_8 _ _ _ _ _ _ ds hsolve hm hn hw hwm :=
    corollary8_max_tradeoff ds hsolve hm hn hw hwm
  theorem3_range_tree :=
    ⟨fun m k h w n hk hh hw =>
      ⟨(theorem3_packed_range_tree m k h w n hk hh hw).1,
       (theorem3_packed_range_tree m k h w n hk hh hw).2.1,
       (theorem3_packed_range_tree m k h w n hk hh hw).2.2.1,
       (theorem3_packed_range_tree m k h w n hk hh hw).2.2.2.1⟩,
     fun m w n hm hwm => theorem3_optimal_word_packing m w n hm hwm⟩
  theorem4_memoryless :=
    ⟨fun _ _ _ _ _ _ ds hsolve =>
      ⟨theorem4_memoryless_max_binomial ds hsolve,
       fun hmn => theorem4_memoryless_max ds hsolve hmn⟩,
     fun _ _ _ _ _ _ ds hsolve hmn => theorem4_memoryless_predecessor ds hsolve hmn⟩
  gm07_bridge _ _ _ _ _ _ _ _ ds opsOf :=
    ⟨fun q => ds.queryToGM07Tree_hasDepthLe q,
     fun q mem => ⟨ds.queryToGM07Tree_probedCells q mem, ds.queryToGM07Tree_eval q mem⟩,
     fun d q => (ds.toGM07SuccinctDS opsOf).correct d q⟩
  boundary_counterexamples :=
    ⟨fun _ hA => hA ▸ ⟨counterexample_raw_value_outside_sparse_A.1,
        counterexample_raw_value_outside_sparse_A.2.2⟩,
     ⟨counterexample_floor_decoding_tie.1, counterexample_floor_decoding_tie.2.1,
      counterexample_floor_decoding_tie.2.2.1⟩,
     ⟨counterexample_five_w_cap_threshold.1.1, counterexample_five_w_cap_threshold.2⟩,
     counterexample_shifted_rank_std_shortfall,
     counterexample_floor_b4_lt_m,
     counterexample_node_bits_m8,
     counterexample_capacity_n_guard⟩

/-! ### Section 2: Kernel-Checked Executable Witnesses -/

/-- Concrete height-`2` packed range tree instance (`m = 8, k = 3, h = 2, w = 12`):
`3 = 2 ^ 2 - 1` nodes per `12`-bit cell (`4` bits/node via `Nat.clog 2 9 = 4`), `5` cells total,
`t_u = t_q = 3` probes worst-case (`≤ 2` probes for inserts). -/
def concretePackedTreeM8H2 :
    NonAdapDynDS (UpdateOp 8) (Fin 8) (Option (Fin 8))
      (treeNumCells 3 2) 12 (2 * superLevels 3 2 - 1) (2 * superLevels 3 2 - 1) :=
  packedRangeTreeDS 8 3 2 12 (by decide) (by decide) (by decide)

/-- Kernel-checked `decide` execution witness for `concretePackedTreeM8H2`: verifies cell counts,
static probe counts, insertions, standard predecessor queries (including `none`), deletions, and
complete emptying to `none`. -/
theorem packedRangeTree_m8_h2_decide_witness :
    let ds := concretePackedTreeM8H2
    let ops1 : List (UpdateOp 8) :=
      [.insert ⟨2, by decide⟩, .insert ⟨6, by decide⟩, .insert ⟨5, by decide⟩]
    let mem1 := ds.runOps ops1
    let ops2 : List (UpdateOp 8) := ops1 ++ [.delete ⟨6, by decide⟩, .delete ⟨2, by decide⟩]
    let mem2 := ds.runOps ops2
    let mem3 := ds.runOps (ops2 ++ [.delete ⟨5, by decide⟩])
    treeNumCells 3 2 = 5 ∧
      (ds.updateCells (.insert ⟨5, by decide⟩)).card = 2 ∧
      (ds.queryCells ⟨5, by decide⟩).card ≤ 3 ∧
      ds.evalQuery ⟨0, by decide⟩ mem1 = none ∧
      ds.evalQuery ⟨2, by decide⟩ mem1 = some ⟨2, by decide⟩ ∧
      ds.evalQuery ⟨4, by decide⟩ mem1 = some ⟨2, by decide⟩ ∧
      ds.evalQuery ⟨5, by decide⟩ mem1 = some ⟨5, by decide⟩ ∧
      ds.evalQuery ⟨7, by decide⟩ mem1 = some ⟨6, by decide⟩ ∧
      ds.evalQuery ⟨4, by decide⟩ mem2 = none ∧
      ds.evalQuery ⟨5, by decide⟩ mem2 = some ⟨5, by decide⟩ ∧
      ds.evalQuery ⟨7, by decide⟩ mem2 = some ⟨5, by decide⟩ ∧
      ds.evalQuery ⟨7, by decide⟩ mem3 = none := by
  decide

/-- Concrete `3`-cell memoryless `Max()` data structure (`m = 4, w = 2, t_q = 2`): cells `0` and `1`
store the 4-bit membership bitmask (2 bits each, forming `C_Max = {0, 1}`), while cell `2` is an
auxiliary cell outside `C_Max` mutated adversarially on every update. -/
def concreteMemlessMaxM4W2 : MemorylessDynDS (UpdateOp 4) Unit (Option (Fin 4)) 3 2 2 2 where
  initMem := fun _ => ⟨0, by decide⟩
  updateCells u :=
    match u with
    | .insert j | .delete j =>
        if j.1 < 2 then ({0, 2} : Finset (Fin 3))
        else ({1, 2} : Finset (Fin 3))
  updateCells_card_le u := by
    cases u with
    | insert j | delete j =>
        dsimp only
        split_ifs <;> decide
  cellUpdate u c oldVal :=
    have hlt : oldVal.1 < 4 := oldVal.2
    if c.1 = 2 then
      ⟨(oldVal.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
    else
      match u with
      | .insert j =>
          if j.1 % 2 = 0 then
            if h : oldVal.1 % 2 = 1 then oldVal
            else ⟨oldVal.1 + 1, by change oldVal.1 + 1 < 4; omega⟩
          else
            if h : oldVal.1 / 2 = 1 then oldVal
            else ⟨oldVal.1 + 2, by change oldVal.1 + 2 < 4; omega⟩
      | .delete j =>
          if j.1 % 2 = 0 then
            if h : oldVal.1 % 2 = 1 then ⟨oldVal.1 - 1, by change oldVal.1 - 1 < 4; omega⟩
            else oldVal
          else
            if h : oldVal.1 / 2 = 1 then ⟨oldVal.1 - 2, by change oldVal.1 - 2 < 4; omega⟩
            else oldVal
  queryCells _ := ({0, 1} : Finset (Fin 3))
  queryCells_card_le _ := by decide
  queryEval _ view :=
    let w0 := (view ⟨(0 : Fin 3), by decide⟩).1
    let w1 := (view ⟨(1 : Fin 3), by decide⟩).1
    if w1 / 2 = 1 then some ⟨3, by decide⟩
    else if w1 % 2 = 1 then some ⟨2, by decide⟩
    else if w0 / 2 = 1 then some ⟨1, by decide⟩
    else if w0 % 2 = 1 then some ⟨0, by decide⟩
    else none

/-- Kernel-checked `decide` execution witness for `memlessMaxDecode` on `concreteMemlessMaxM4W2`
with adversarial nonzero background memory `junk` outside `C_Max`: verifies exact recovery of
`∅`, `{1, 3}`, `{0, 2, 3}`, and `{0, 1, 2, 3}` from `C_Max` alone. -/
theorem memorylessMax_m4_w2_decide_witness :
    let ds := concreteMemlessMaxM4W2
    let junk : Mem 3 2 := fun _ => ⟨3, by decide⟩
    let decodeOps (ops : List (UpdateOp 4)) : Finset (Fin 4) :=
      memlessMaxDecode ds junk
        (restrictCells (ds.queryCells ()) (ds.toNonAdapDynDS.runOps ops))
    let ops1 : List (UpdateOp 4) := []
    let ops2 : List (UpdateOp 4) := [.insert ⟨1, by decide⟩, .insert ⟨3, by decide⟩]
    let ops3 : List (UpdateOp 4) :=
      [.insert ⟨0, by decide⟩, .insert ⟨2, by decide⟩, .insert ⟨3, by decide⟩]
    let ops4 : List (UpdateOp 4) :=
      [.insert ⟨0, by decide⟩, .insert ⟨1, by decide⟩,
       .insert ⟨2, by decide⟩, .insert ⟨3, by decide⟩]
    (∀ x : Fin 4, x ∈ decodeOps ops1 ↔ x ∈ applyOps ops1) ∧
      (∀ x : Fin 4, x ∈ decodeOps ops2 ↔ x ∈ applyOps ops2) ∧
      (∀ x : Fin 4, x ∈ decodeOps ops3 ↔ x ∈ applyOps ops3) ∧
      (∀ x : Fin 4, x ∈ decodeOps ops4 ↔ x ∈ applyOps ops4) := by
  decide

/-- Concrete sparse subset `A = {1, 20, 40, 60, 80, 99} ⊆ Fin 100` used to witness order-embedding
spread-out recovery and contrast against the printed raw-value formula. -/
def sparseSubsetA100 : Finset (Fin 100) :=
  {⟨1, by decide⟩, ⟨20, by decide⟩, ⟨40, by decide⟩,
   ⟨60, by decide⟩, ⟨80, by decide⟩, ⟨99, by decide⟩}

/-- Concrete witness verifying that `spreadSubset` inside `sparseSubsetA100`
(`w = 2, α = 1, b = 3, x₀ = 2`) stays inside `sparseSubsetA100`, has cardinality `1`, and delivers
at least `b + 1 = 4` distinct standard predecessor queries in `sparseSubsetA100`. -/
theorem spreadSubset_direct_predStd_witness :
    let T := spreadSubset sparseSubsetA100 2 1 (by decide) (fun _ => ⟨2, by decide⟩)
    sparseSubsetA100.card = 6 ∧
      T ⊆ sparseSubsetA100 ∧
      T.card = 1 ∧
      ∀ j ∈ T,
        4 ≤ (sparseSubsetA100.filter (fun i => predStd T i = some j)).card := by
  refine ⟨by decide, spreadSubset_subset _ _ _ _ _, spreadSubset_card _ _ _ _ _, fun j hj => ?_⟩
  have h := card_predStd_eq_ge_blockSize_succ sparseSubsetA100 2 1 (by decide)
    (fun _ => ⟨2, by decide⟩) hj
  have hb : sparseSubsetA100.card / 2 + 1 = 4 := by decide
  rwa [hb] at h

/-- Combined kernel-checked `decide` witness bundle covering the numerical boundary refutations
across `Claim 11`, `Lemma 9`, `Claim 10`, `Theorem 3`, and `Theorem 4`. -/
theorem bbk17_errata_decide_witness :
    let A : Finset (Fin 100) := {⟨1, by decide⟩, ⟨20, by decide⟩, ⟨40, by decide⟩,
      ⟨60, by decide⟩, ⟨80, by decide⟩, ⟨99, by decide⟩}
    ((⟨(2 * 1 - 1) * (A.card / 2) + 1, by decide⟩ : Fin 100) ∉ A) ∧
      (2 * 2 * 2 < 9 ∧ 9 / 2 - 2 = 2 ∧ 2 < (9 / 2 + 1) - 2 ∧ 9 + 3 ≤ 2 * 2 * ((9 / 2 + 1) - 2)) ∧
      ((4 * 1) ^ 2 < 2 ^ 5 ∧ 2 * 4 * Nat.log 2 (4 * 1) < 5 * 4 ∧ 2 ^ 5 < 6 ^ 2) ∧
      (6 - ((2 * 0 + 1) * 3 + 2) < 4 ∧ 4 ≤ 6 - (2 * 0 * 3 + 2)) ∧
      (10 ^ 4 ≤ 10406 ∧ 10406 ≤ 103 ^ 2 ∧ (103 / 10) ^ 4 < 10406) ∧
      (2 ^ Nat.clog 2 8 < 9 ∧ 9 ≤ 2 ^ nodeBits 8) ∧
      (4 * max 1 1 < 8) := by
  decide

end PNP.BBK17NonAdapPredecessorAtlas
