/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CCK10AugmentedIndexInfoCostCore
import PNP.CCK10MultiAIDirectSumCore
import PNP.CCK10DyckAndPriorityQueueStreamingTheorem
import PNP.CCK10PQStreamingCheckTheorem
import PNP.CCK10PQStreamingUpperBoundTheorem
import PNP.BCP83MarkovLogSpaceCore
import PNP.Borodin77DepthSpaceCore
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Information Cost Tradeoffs, Augmented Index, and Streaming Dyck(2) (`CCK10` + `MMN10` §4)

This unified zero-black-box atlas packages the complete formalization of Amit Chakrabarti,
Graham Cormode, Ranganath Kondapally, and Andrew McGregor, *"Information Cost Tradeoffs for
Augmented Index and Streaming Language Recognition"*, *FOCS 2010*
(`https://doi.org/10.1109/focs.2010.44`), *SICOMP 2013*
(`https://doi.org/10.1137/100816481`), `https://arxiv.org/abs/1004.3304v1`, together with the
inline Section 4 Dyck embedding of Frédéric Magniez, Claire Mathieu, and Ashwin Nayak,
*"Recognizing well-parenthesized expressions in the streaming model"*, *STOC 2010*
(`https://doi.org/10.1145/1806689.1806727`), *SICOMP* (`https://doi.org/10.1137/130926122`),
`https://arxiv.org/abs/0911.3291v1`.

It imports zero `Mathlib` modules directly (`PNP.*` only) and is organized into four sections:

1. **Section 1 — Unified `CCK10` + Inline `MMN10 §4` Theorem Atlas (`CCK10StreamingAndAugIndexPackage`):**
   - Bundles `CCK10AugmentedIndexInfoCostCore` (`Lemma 2.2`, `Lemma 2.5`, inverse binary entropy
     convexity, `Claims 2.7–2.8`, Fat Transcript `Lemma 2.6`, and `Theorem 2.3`),
     `CCK10MultiAIDirectSumCore` (`Lemma A.1` private-coin counterexample and `AliceDeterministic`
     repair, `Theorem 3.2` direct sum, and `Theorem 3.1` `p * s ≥ Ω(min m n)`),
     `CCK10DyckAndPriorityQueueStreamingTheorem` (segmented streaming reduction, `MMN10 §4`
     `Dyck 2` embedding, online `Dyck 2 → PQ` `Lemma 4.3` with explicit minimum repair,
     `Theorem 4.4` `p * s = Ω(√N)` for `DYCK(2)` and `PQ(N)`, and `Theorem 4.11` for `STACK(2)`),
     `CCK10PQStreamingCheckTheorem` (`PQ-CHECK` `Lemmas 4.6–4.7`, `Theorem 4.8`, and `SUB-CHECK`
     `Lemma 4.10`), and `CCK10PQStreamingUpperBoundTheorem` (`pqStreamBits_le` and
     `Theorem 4.5` randomized `ZMod p` priority-queue streaming upper bound).
2. **Section 2 — Operational Machine Bridges & Concrete `decide` Witnesses:**
   - Constructs deterministic single-pass `StreamAlg Bool 1 s → Borodin77DepthSpaceCore.SpaceMachine n`
     (`streamAlgDetToSpaceMachine`) and randomized single-pass `InputProbLogSpaceMachine`
     (`streamAlgToInputProbLogSpace`) bridges preserving acceptance and exact rational
     acceptance probabilities under `BCP83MarkovLogSpaceCore.freezeAtTime`, together with
     kernel-checked `decide` witnesses for `aiFn`, `mmn10Word`, `dyckToPQ`, `PQ-CHECK`, and
     `SUB-CHECK`.
3. **Section 3 — Constructive `Type 0` Clocked `BinaryMachine` Deciders & Peano-Free Barriers:**
   - Constructs clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` deciders (`ai2BitWord`,
     `dyck2PairWord4`) via `HeytingFPBinaryBridge.core_bitTreeEval` combinators with `decide`
     exactness and bridges them to `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`
     and all four Peano-free complexity barriers (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `PichVTC0AndVNC1Unprovability`, and choice-free separations in `GrandBarrierSynthesis`).
4. **Section 4 — Isolated Peano-Consistent Capstone (`cck10_grand_barrier_and_escape_capstone`):**
   - The **sole** theorem in this formalization assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.AugmentedIndexAndDyckStreamingAtlas

open PNP.IK10MomentMethodChernoffCore
open PNP.CCK10AugmentedIndexInfoCostCore
open PNP.CCK10MultiAIDirectSumCore
open PNP.CCK10DyckAndPriorityQueueStreamingTheorem
open PNP.CCK10PQStreamingCheckTheorem
open PNP.CCK10PQStreamingUpperBoundTheorem
open PNP.CS63DyckAndCFGCore
open PNP.Borodin77DepthSpaceCore
open PNP.BCP83MarkovLogSpaceCore

/-! ## Section 1: Unified `CCK10` + `MMN10 §4` Theorem Atlas -/

/-- Complete formalized theorem package for `CCK10` (`§§2–4` & Appendix `A.1`) and inline
`MMN10 §4` streaming language recognition. -/
structure CCK10StreamingAndAugIndexPackage : Prop where
  -- Lemma 2.2: multi-expectation simultaneous bound via finite nonnegative expectations.
  lem_2_2_multi_expect :
    type_of% @PNP.CCK10AugmentedIndexInfoCostCore.lem_2_2_multi_expect.{0}
  -- Lemma 2.5: shared-prefix transcript rectangle property.
  lem_2_5_shared_prefix_rect :
    type_of% @PNP.CCK10AugmentedIndexInfoCostCore.lem_2_5_shared_prefix_rect
  -- Inverse binary entropy convexity on `[0, 1]`.
  binEntropyInv_convexOn :
    type_of% @PNP.CCK10AugmentedIndexInfoCostCore.binEntropyInv_convexOn
  -- Claim 2.7: lower bound on conditional mutual information from Pinsker discrepancy.
  claim_2_7 :
    type_of% @PNP.CCK10AugmentedIndexInfoCostCore.claim_2_7
  -- Claim 2.8: convexity step combining binary entropy inverse bounds.
  claim_2_8 :
    type_of% @PNP.CCK10AugmentedIndexInfoCostCore.claim_2_8
  -- Lemma 2.6: Fat Transcript theorem isolating an informative prefix index.
  lem_2_6_fat_transcript :
    type_of% @PNP.CCK10AugmentedIndexInfoCostCore.lem_2_6_fat_transcript
  -- Theorem 2.3 (private coin, `3 / (log₂ n)²` error version).
  thm_2_3_ai_icost_tradeoff_priv_three :
    type_of% @PNP.CCK10AugmentedIndexInfoCostCore.thm_2_3_ai_icost_tradeoff_priv_three
  -- Theorem 2.3 (private coin, `1 / (log₂ n)²` error version).
  thm_2_3_ai_icost_tradeoff :
    type_of% @PNP.CCK10AugmentedIndexInfoCostCore.thm_2_3_ai_icost_tradeoff
  -- Theorem 2.3 (public coin under `μ`).
  thm_2_3_ai_icost_tradeoff_pub :
    type_of% @PNP.CCK10AugmentedIndexInfoCostCore.thm_2_3_ai_icost_tradeoff_pub
  -- Theorem 2.3 (public coin worst-case error corollary).
  thm_2_3_ai_icost_tradeoff_pub_worstCase :
    type_of% @PNP.CCK10AugmentedIndexInfoCostCore.thm_2_3_ai_icost_tradeoff_pub_worstCase
  -- Lemma A.1 counterexample: private-coin transcript does not universally reconstruct Alice.
  lem_a_1_private_coin_counterexample :
    type_of% @PNP.CCK10MultiAIDirectSumCore.lem_a_1_private_coin_counterexample
  -- Lemma A.1 repaired for Alice-deterministic private-coin protocols.
  lem_a_1_alice_det :
    type_of% @PNP.CCK10MultiAIDirectSumCore.lem_a_1_alice_det
  -- Lemma A.1 repaired for Alice-deterministic public-coin protocols.
  lem_a_1_pub_alice_det :
    type_of% @PNP.CCK10MultiAIDirectSumCore.lem_a_1_pub_alice_det
  -- Theorem 3.2: Multi-AI direct-sum embedding preserving worst-case error and `icost^B`.
  thm_3_2_direct_sum :
    type_of% @PNP.CCK10MultiAIDirectSumCore.thm_3_2_direct_sum
  -- Theorem 3.1: `MULTI-AI_{m,n}` `p * s ≥ (1 / 4800) * min m n` lower bound.
  thm_3_1_multi_ai_lb :
    type_of% @PNP.CCK10MultiAIDirectSumCore.thm_3_1_multi_ai_lb
  -- Exact pass-by-pass simulation of segmented streams as `MultiAIPubProto`.
  segmentedStreamToMultiAI_evalOut :
    type_of% @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.segmentedStreamToMultiAI_evalOut
  -- Generic streaming multi-pass space lower bound via segmented `MULTI-AI` embedding.
  segmentedStream_multiAI_lb :
    type_of% @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.segmentedStream_multiAI_lb
  -- Inline `MMN10 §4` word length `4 * m * n`.
  mmn10Word_length :
    type_of% @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.mmn10Word_length
  -- Exact equivalence `Dyck 2 (mmn10Word x k c) ↔ multiAIFn x k c = false`.
  dyck_mmn10Word_iff :
    type_of% @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.dyck_mmn10Word_iff
  -- Lemma 4.3: online equivalence between `Dyck 2` and `ValidPQBounded (4 * N)`.
  lem_4_3_dyck_to_pq :
    type_of% @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.lem_4_3_dyck_to_pq
  -- Theorem 4.4 (`DYCK(2)`): `p * s ≥ (1 / 9600) * √N`.
  thm_4_4_dyck2_lb :
    type_of% @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.thm_4_4_dyck2_lb
  -- Theorem 4.4 (`PQ(N)`): `p * s ≥ (1 / 14000) * √N`.
  thm_4_4_pq_lb :
    type_of% @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.thm_4_4_pq_lb
  -- Theorem 4.11 (`STACK(2)`): `p * s ≥ (1 / 9600) * √N`.
  thm_4_11_stack_lb :
    type_of% @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.thm_4_11_stack_lb
  -- Acceptance condition equivalence for `PQ-CHECK`.
  pqCheckAccepts_iff :
    type_of% @PNP.CCK10PQStreamingCheckTheorem.pqCheckAccepts_iff
  -- Lemma 4.6: `PQ-CHECK` `f k` equals running prefix extract maximum.
  lem_4_6_pq_check_f :
    type_of% @PNP.CCK10PQStreamingCheckTheorem.lem_4_6_pq_check_f
  -- Lemma 4.7: `PQ-CHECK` prefix invariants linking `X`, `Y`, `Z`, and `findMinEpoch`.
  lem_4_7_pq_check_inv :
    type_of% @PNP.CCK10PQStreamingCheckTheorem.lem_4_7_pq_check_inv
  -- Theorem 4.8: exact equivalence of `PQ-CHECK` acceptance and `ValidPQ (epochsToList)`.
  thm_4_8_pq_check_exact :
    type_of% @PNP.CCK10PQStreamingCheckTheorem.thm_4_8_pq_check_exact
  -- Lemma 4.10: `SUB-CHECK` exact local consistency and block-reordering equivalence.
  lem_4_10_sub_check_exact :
    type_of% @PNP.CCK10PQStreamingCheckTheorem.lem_4_10_sub_check_exact
  -- Streaming memory bound `pqStreamBits U N ≤ 36 * √N * (⌈log₂(U+2)⌉ + ⌈log₂(N+2)⌉ + 1)`.
  pqStreamBits_le :
    type_of% @PNP.CCK10PQStreamingUpperBoundTheorem.pqStreamBits_le
  -- Theorem 4.5: `1`-pass randomized streaming algorithm recognizing `ValidPQBounded U`.
  thm_4_5_pq_streaming_ub :
    type_of% @PNP.CCK10PQStreamingUpperBoundTheorem.thm_4_5_pq_streaming_ub

/-- Canonical witness of `CCK10StreamingAndAugIndexPackage` bundling every theorem of `CCK10`
(`§§2–4`, Appendix `A.1`) and inline `MMN10 §4` without black-box assumptions. -/
theorem cck10_augmented_index_and_dyck_atlas : CCK10StreamingAndAugIndexPackage :=
  { lem_2_2_multi_expect := @PNP.CCK10AugmentedIndexInfoCostCore.lem_2_2_multi_expect.{0}
    lem_2_5_shared_prefix_rect := @PNP.CCK10AugmentedIndexInfoCostCore.lem_2_5_shared_prefix_rect
    binEntropyInv_convexOn := @PNP.CCK10AugmentedIndexInfoCostCore.binEntropyInv_convexOn
    claim_2_7 := @PNP.CCK10AugmentedIndexInfoCostCore.claim_2_7
    claim_2_8 := @PNP.CCK10AugmentedIndexInfoCostCore.claim_2_8
    lem_2_6_fat_transcript := @PNP.CCK10AugmentedIndexInfoCostCore.lem_2_6_fat_transcript
    thm_2_3_ai_icost_tradeoff_priv_three :=
      @PNP.CCK10AugmentedIndexInfoCostCore.thm_2_3_ai_icost_tradeoff_priv_three
    thm_2_3_ai_icost_tradeoff :=
      @PNP.CCK10AugmentedIndexInfoCostCore.thm_2_3_ai_icost_tradeoff
    thm_2_3_ai_icost_tradeoff_pub :=
      @PNP.CCK10AugmentedIndexInfoCostCore.thm_2_3_ai_icost_tradeoff_pub
    thm_2_3_ai_icost_tradeoff_pub_worstCase :=
      @PNP.CCK10AugmentedIndexInfoCostCore.thm_2_3_ai_icost_tradeoff_pub_worstCase
    lem_a_1_private_coin_counterexample :=
      @PNP.CCK10MultiAIDirectSumCore.lem_a_1_private_coin_counterexample
    lem_a_1_alice_det := @PNP.CCK10MultiAIDirectSumCore.lem_a_1_alice_det
    lem_a_1_pub_alice_det := @PNP.CCK10MultiAIDirectSumCore.lem_a_1_pub_alice_det
    thm_3_2_direct_sum := @PNP.CCK10MultiAIDirectSumCore.thm_3_2_direct_sum
    thm_3_1_multi_ai_lb := @PNP.CCK10MultiAIDirectSumCore.thm_3_1_multi_ai_lb
    segmentedStreamToMultiAI_evalOut :=
      @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.segmentedStreamToMultiAI_evalOut
    segmentedStream_multiAI_lb :=
      @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.segmentedStream_multiAI_lb
    mmn10Word_length := @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.mmn10Word_length
    dyck_mmn10Word_iff := @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.dyck_mmn10Word_iff
    lem_4_3_dyck_to_pq := @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.lem_4_3_dyck_to_pq
    thm_4_4_dyck2_lb := @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.thm_4_4_dyck2_lb
    thm_4_4_pq_lb := @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.thm_4_4_pq_lb
    thm_4_11_stack_lb := @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.thm_4_11_stack_lb
    pqCheckAccepts_iff := @PNP.CCK10PQStreamingCheckTheorem.pqCheckAccepts_iff
    lem_4_6_pq_check_f := @PNP.CCK10PQStreamingCheckTheorem.lem_4_6_pq_check_f
    lem_4_7_pq_check_inv := @PNP.CCK10PQStreamingCheckTheorem.lem_4_7_pq_check_inv
    thm_4_8_pq_check_exact := @PNP.CCK10PQStreamingCheckTheorem.thm_4_8_pq_check_exact
    lem_4_10_sub_check_exact := @PNP.CCK10PQStreamingCheckTheorem.lem_4_10_sub_check_exact
    pqStreamBits_le := @PNP.CCK10PQStreamingUpperBoundTheorem.pqStreamBits_le
    thm_4_5_pq_streaming_ub := @PNP.CCK10PQStreamingUpperBoundTheorem.thm_4_5_pq_streaming_ub }

/-! ## Section 2: Operational Machine Bridges & Concrete `decide` Witnesses -/

section OperationalMachineBridges

private def boolFnToNat : ∀ {s : Nat}, (Fin s → Bool) → Nat
  | 0, _ => 0
  | s + 1, v => (if v ⟨0, Nat.zero_lt_succ s⟩ then 1 else 0) + 2 * boolFnToNat (fun j => v j.succ)

private theorem boolFnToNat_lt : ∀ {s : Nat} (v : Fin s → Bool), boolFnToNat v < 2 ^ s
  | 0, _ => by simp [boolFnToNat]
  | s + 1, v => by
    have ih := boolFnToNat_lt (fun j : Fin s => v j.succ)
    dsimp only [boolFnToNat]
    rw [pow_succ']
    cases v ⟨0, Nat.zero_lt_succ s⟩ <;> simp <;> omega

private theorem boolFnToNat_false : ∀ {s : Nat}, boolFnToNat (fun _ : Fin s => false) = 0
  | 0 => rfl
  | _ + 1 => by simp [boolFnToNat, boolFnToNat_false]

private def natToBoolFn : ∀ {s : Nat}, Nat → Fin s → Bool
  | 0, _, i => Fin.elim0 i
  | _ + 1, k, i => Fin.cases (decide (k % 2 = 1)) (fun j => natToBoolFn (k / 2) j) i

private theorem natToBoolFn_boolFnToNat :
    ∀ {s : Nat} (v : Fin s → Bool), natToBoolFn (boolFnToNat v) = v
  | 0, _ => funext fun i => Fin.elim0 i
  | s + 1, v => by
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · have h0 : (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)) = 0 := Fin.ext rfl
      simp only [natToBoolFn, boolFnToNat, Fin.cases_zero, h0]
      cases hb : v 0 <;> simp
    · simp only [natToBoolFn, boolFnToNat, Fin.cases_succ]
      have hdiv :
          ((if v ⟨0, Nat.zero_lt_succ s⟩ then 1 else 0) +
              2 * boolFnToNat (fun l : Fin s => v l.succ)) / 2 =
            boolFnToNat (fun l : Fin s => v l.succ) := by
        cases v ⟨0, Nat.zero_lt_succ s⟩ <;> simp [Nat.add_mul_div_left]
      rw [hdiv]
      exact congrFun (natToBoolFn_boolFnToNat (fun l : Fin s => v l.succ)) j

private def detCfg {n s : Nat} (step : Nat) (hstep : step ≤ n) (mem : Fin s → Bool) :
    Fin ((n + 1) * 2 ^ s + 2) :=
  ⟨step * 2 ^ s + boolFnToNat mem, by
    have hm := boolFnToNat_lt mem
    have hs : (step + 1) * 2 ^ s ≤ (n + 1) * 2 ^ s :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ hstep)
    rw [Nat.add_mul, one_mul] at hs
    omega⟩

private theorem detConfigs_le (n s : Nat) :
    (n + 1) * 2 ^ s + 2 ≤ 2 ^ (s + Nat.clog 2 (n + 3)) := by
  have hpow : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  have hle1 : (n + 1) * 2 ^ s + 2 ≤ (n + 3) * 2 ^ s := by
    rw [Nat.add_mul]
    nlinarith
  have hclog : n + 3 ≤ 2 ^ Nat.clog 2 (n + 3) := Nat.le_pow_clog (by decide) (n + 3)
  calc (n + 1) * 2 ^ s + 2 ≤ (n + 3) * 2 ^ s := hle1
    _ ≤ 2 ^ Nat.clog 2 (n + 3) * 2 ^ s := Nat.mul_le_mul_right _ hclog
    _ = 2 ^ (s + Nat.clog 2 (n + 3)) := by rw [← pow_add, Nat.add_comm]

/-- Compiles a `1`-pass `s`-bit streaming algorithm `A : StreamAlg Bool 1 s` under fixed
coin `coin : A.Coin` into a deterministic `Borodin77DepthSpaceCore.SpaceMachine n` using
`s + ⌈log₂(n + 3)⌉` space bits. -/
noncomputable def streamAlgDetToSpaceMachine {n s : Nat} (A : StreamAlg Bool 1 s)
    (coin : A.Coin) : SpaceMachine n where
  numConfigs := (n + 1) * 2 ^ s + 2
  space := s + Nat.clog 2 (n + 3)
  configs_le := detConfigs_le n s
  start := ⟨0, by positivity⟩
  accept := ⟨(n + 1) * 2 ^ s, by omega⟩
  trans idx :=
    if hlt : idx.1 < (n + 1) * 2 ^ s then
      let step := idx.1 / 2 ^ s
      let mem := idx.1 % 2 ^ s
      if hs : step < n then
        .branch ⟨step, hs⟩
          (detCfg (step + 1) (Nat.succ_le_of_lt hs) (A.step coin false (natToBoolFn mem)))
          (detCfg (step + 1) (Nat.succ_le_of_lt hs) (A.step coin true (natToBoolFn mem)))
      else
        .unconditional
          (if A.out coin (natToBoolFn mem) then ⟨(n + 1) * 2 ^ s, by omega⟩
            else ⟨(n + 1) * 2 ^ s + 1, by omega⟩)
    else
      .unconditional idx

private theorem streamAlgDetToSpaceMachine_step_cfg {n s : Nat} (A : StreamAlg Bool 1 s)
    (coin : A.Coin) (x : Fin n → Bool) (step : Nat) (hs : step < n) (mem : Fin s → Bool) :
    (streamAlgDetToSpaceMachine A coin).step x (detCfg step (le_of_lt hs) mem) =
      detCfg (step + 1) (Nat.succ_le_of_lt hs) (A.step coin (x ⟨step, hs⟩) mem) := by
  have hm_lt : boolFnToNat mem < 2 ^ s := boolFnToNat_lt mem
  have hpow : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hval_lt : (detCfg step (le_of_lt hs) mem).1 < (n + 1) * 2 ^ s := by
    have hs1 : (step + 1) * 2 ^ s ≤ n * 2 ^ s := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs)
    have hs2 : n * 2 ^ s < (n + 1) * 2 ^ s := by rw [Nat.add_mul, one_mul]; omega
    change step * 2 ^ s + boolFnToNat mem < (n + 1) * 2 ^ s
    rw [Nat.add_mul, one_mul] at hs1
    omega
  have hdiv : (detCfg step (le_of_lt hs) mem).1 / 2 ^ s = step := by
    change (step * 2 ^ s + boolFnToNat mem) / 2 ^ s = step
    rw [Nat.mul_comm step (2 ^ s), Nat.mul_add_div hpow, Nat.div_eq_of_lt hm_lt, Nat.add_zero]
  have hmod : (detCfg step (le_of_lt hs) mem).1 % 2 ^ s = boolFnToNat mem := by
    change (step * 2 ^ s + boolFnToNat mem) % 2 ^ s = boolFnToNat mem
    rw [Nat.mul_comm step (2 ^ s), Nat.mul_add_mod, Nat.mod_eq_of_lt hm_lt]
  unfold SpaceMachine.step streamAlgDetToSpaceMachine
  dsimp only
  simp only [hval_lt, ↓reduceDIte, hdiv, hs, DetTransition.step, hmod, natToBoolFn_boolFnToNat]
  cases x ⟨step, hs⟩ <;> rfl

private theorem streamAlgDetToSpaceMachine_run_prefix {n s : Nat} (A : StreamAlg Bool 1 s)
    (coin : A.Coin) (x : Fin n → Bool) :
    ∀ k (hk : k ≤ n),
      (streamAlgDetToSpaceMachine A coin).run x k =
        detCfg k hk (A.runWord coin (fun _ => false) ((List.ofFn x).take k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    apply Fin.ext
    simp [SpaceMachine.run, SpaceMachine.runFrom, streamAlgDetToSpaceMachine,
      detCfg, StreamAlg.runWord, boolFnToNat_false]
  | succ k ih =>
    intro hk
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    have hadd : (streamAlgDetToSpaceMachine A coin).run x (k + 1) =
        (streamAlgDetToSpaceMachine A coin).step x
          ((streamAlgDetToSpaceMachine A coin).run x k) :=
      (streamAlgDetToSpaceMachine A coin).runFrom_add x
        (streamAlgDetToSpaceMachine A coin).start k 1
    rw [hadd, ih (le_of_lt hk_lt), streamAlgDetToSpaceMachine_step_cfg A coin x k hk_lt]
    have htake : (List.ofFn x).take (k + 1) = (List.ofFn x).take k ++ [x ⟨k, hk_lt⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk_lt])]
      simp
    rw [htake, StreamAlg.runWord_append]
    rfl

private theorem streamAlgDetToSpaceMachine_halt_step {n s : Nat} (A : StreamAlg Bool 1 s)
    (coin : A.Coin) (x : Fin n → Bool) (mem : Fin s → Bool) :
    (streamAlgDetToSpaceMachine A coin).step x (detCfg n le_rfl mem) =
      if A.out coin mem then (streamAlgDetToSpaceMachine A coin).accept
      else ⟨(n + 1) * 2 ^ s + 1, by change _ < (n + 1) * 2 ^ s + 2; omega⟩ := by
  have hm_lt : boolFnToNat mem < 2 ^ s := boolFnToNat_lt mem
  have hpow : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hval_lt : (detCfg n le_rfl mem).1 < (n + 1) * 2 ^ s := by
    change n * 2 ^ s + boolFnToNat mem < (n + 1) * 2 ^ s
    rw [Nat.add_mul, one_mul]
    omega
  have hdiv : (detCfg n le_rfl mem).1 / 2 ^ s = n := by
    change (n * 2 ^ s + boolFnToNat mem) / 2 ^ s = n
    rw [Nat.mul_comm n (2 ^ s), Nat.mul_add_div hpow, Nat.div_eq_of_lt hm_lt, Nat.add_zero]
  have hmod : (detCfg n le_rfl mem).1 % 2 ^ s = boolFnToNat mem := by
    change (n * 2 ^ s + boolFnToNat mem) % 2 ^ s = boolFnToNat mem
    rw [Nat.mul_comm n (2 ^ s), Nat.mul_add_mod, Nat.mod_eq_of_lt hm_lt]
  unfold SpaceMachine.step streamAlgDetToSpaceMachine
  dsimp only
  simp only [hval_lt, ↓reduceDIte, hdiv, lt_irrefl, DetTransition.step, hmod,
    natToBoolFn_boolFnToNat]

private theorem streamAlgDetToSpaceMachine_absorbing {n s : Nat} (A : StreamAlg Bool 1 s)
    (coin : A.Coin) (x : Fin n → Bool)
    (idx : Fin (streamAlgDetToSpaceMachine (n := n) A coin).numConfigs)
    (hge : (n + 1) * 2 ^ s ≤ idx.1) :
    ∀ d, (streamAlgDetToSpaceMachine (n := n) A coin).runFrom x idx d = idx := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep : (streamAlgDetToSpaceMachine (n := n) A coin).step x idx = idx := by
      have hnlt : ¬ idx.1 < (n + 1) * 2 ^ s := Nat.not_lt.mpr hge
      unfold SpaceMachine.step streamAlgDetToSpaceMachine
      dsimp only
      simp only [hnlt, ↓reduceDIte]
      rfl
    have hrf : (streamAlgDetToSpaceMachine (n := n) A coin).runFrom x idx (d + 1) =
        (streamAlgDetToSpaceMachine (n := n) A coin).runFrom x
          ((streamAlgDetToSpaceMachine (n := n) A coin).step x idx) d := rfl
    rw [hrf, hstep, ih]

/-- **Deterministic Streaming-to-`SpaceMachine` Exact Simulation:**
For every `1`-pass `s`-bit streaming algorithm `A : StreamAlg Bool 1 s`, coin `coin : A.Coin`,
and input `x : Fin n → Bool`, `streamAlgDetToSpaceMachine A coin` uses space `s + ⌈log₂(n + 3)⌉`
and accepts `x` iff `A.evalOut (List.ofFn x) coin = true`. -/
theorem streamAlgDetToSpaceMachine_accepts_iff {n s : Nat} (A : StreamAlg Bool 1 s)
    (coin : A.Coin) (x : Fin n → Bool) :
    (streamAlgDetToSpaceMachine (n := n) A coin).space = s + Nat.clog 2 (n + 3) ∧
      ((streamAlgDetToSpaceMachine (n := n) A coin).accepts x ↔
        A.evalOut (List.ofFn x) coin = true) := by
  refine ⟨rfl, ?_⟩
  have hrun_halt : (streamAlgDetToSpaceMachine (n := n) A coin).run x (n + 1) =
      if A.evalOut (List.ofFn x) coin then (streamAlgDetToSpaceMachine (n := n) A coin).accept
      else ⟨(n + 1) * 2 ^ s + 1, by change _ < (n + 1) * 2 ^ s + 2; omega⟩ := by
    have hadd : (streamAlgDetToSpaceMachine (n := n) A coin).run x (n + 1) =
        (streamAlgDetToSpaceMachine (n := n) A coin).step x
          ((streamAlgDetToSpaceMachine (n := n) A coin).run x n) :=
      (streamAlgDetToSpaceMachine (n := n) A coin).runFrom_add x
        (streamAlgDetToSpaceMachine (n := n) A coin).start n 1
    rw [hadd, streamAlgDetToSpaceMachine_run_prefix A coin x n le_rfl]
    rw [List.take_of_length_le (by simp)]
    exact streamAlgDetToSpaceMachine_halt_step A coin x _
  constructor
  · rintro ⟨t, ht⟩
    by_cases htn : t ≤ n
    · rw [streamAlgDetToSpaceMachine_run_prefix A coin x t htn] at ht
      have hm := boolFnToNat_lt (A.runWord coin (fun _ => false) ((List.ofFn x).take t))
      have hval := congrArg Fin.val ht
      have hlt : t * 2 ^ s +
          boolFnToNat (A.runWord coin (fun _ => false) ((List.ofFn x).take t)) <
          (n + 1) * 2 ^ s := by
        have h1 : (t + 1) * 2 ^ s ≤ (n + 1) * 2 ^ s :=
          Nat.mul_le_mul_right _ (Nat.succ_le_succ htn)
        rw [Nat.add_mul, one_mul] at h1
        omega
      change t * 2 ^ s + _ = (n + 1) * 2 ^ s at hval
      omega
    · have hge : n + 1 ≤ t := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
      rw [hd] at ht
      have hfrom : (streamAlgDetToSpaceMachine (n := n) A coin).run x (n + 1 + d) =
          (streamAlgDetToSpaceMachine (n := n) A coin).runFrom x
            ((streamAlgDetToSpaceMachine (n := n) A coin).run x (n + 1)) d :=
        (streamAlgDetToSpaceMachine (n := n) A coin).runFrom_add x
          (streamAlgDetToSpaceMachine (n := n) A coin).start (n + 1) d
      rw [hfrom, hrun_halt] at ht
      cases hev : A.evalOut (List.ofFn x) coin
      · rw [hev] at ht
        simp only [Bool.false_eq_true, ↓reduceIte] at ht
        have habs := streamAlgDetToSpaceMachine_absorbing A coin x
          (⟨(n + 1) * 2 ^ s + 1, by change _ < (n + 1) * 2 ^ s + 2; omega⟩)
          (by change (n + 1) * 2 ^ s ≤ (n + 1) * 2 ^ s + 1; omega) d
        change (streamAlgDetToSpaceMachine (n := n) A coin).runFrom x
          ⟨(n + 1) * 2 ^ s + 1, by change _ < (n + 1) * 2 ^ s + 2; omega⟩ d = _ at ht
        rw [habs] at ht
        have hval := congrArg Fin.val ht
        change (n + 1) * 2 ^ s + 1 = (n + 1) * 2 ^ s at hval
        omega
      · rfl
  · intro hev
    refine ⟨n + 1, ?_⟩
    rw [hrun_halt, hev]
    rfl

/-- Constructs a `1`-pass streaming algorithm over `Bool` with explicit `r`-bit coin space
`Fin r → Bool` and uniform coin distribution `unifProbDist (Fin r → Bool)`. -/
@[reducible] noncomputable def streamAlgOfBitCoin (r s : Nat)
    (stepFn : (Fin r → Bool) → Bool → (Fin s → Bool) → (Fin s → Bool))
    (outFn : (Fin r → Bool) → (Fin s → Bool) → Bool) : StreamAlg Bool 1 s where
  Coin := Fin r → Bool
  coinDist := unifProbDist (Fin r → Bool)
  step := stepFn
  out := outFn

private def probNumConfigs (n r s : Nat) : Nat :=
  (r + n + 1) * (2 ^ r * 2 ^ s) + 2

private theorem probNumConfigs_pos (n r s : Nat) : 0 < probNumConfigs n r s := by
  unfold probNumConfigs
  omega

private def probCfg {n r s : Nat} (step : Nat) (hstep : step ≤ r + n)
    (coin : Fin r → Bool) (mem : Fin s → Bool) : Fin (probNumConfigs n r s) :=
  ⟨step * (2 ^ r * 2 ^ s) + (boolFnToNat coin * 2 ^ s + boolFnToNat mem), by
    have hc := boolFnToNat_lt coin
    have hm := boolFnToNat_lt mem
    have hpow : 0 < 2 ^ s := Nat.pow_pos (by decide)
    have hrem : boolFnToNat coin * 2 ^ s + boolFnToNat mem < 2 ^ r * 2 ^ s := by
      have h1 : (boolFnToNat coin + 1) * 2 ^ s ≤ 2 ^ r * 2 ^ s := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, one_mul] at h1
      omega
    have hs : (step + 1) * (2 ^ r * 2 ^ s) ≤ (r + n + 1) * (2 ^ r * 2 ^ s) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ hstep)
    rw [Nat.add_mul, one_mul] at hs
    unfold probNumConfigs
    omega⟩

private def probCoinStep {n r s : Nat} (step : Nat) (hs : step < r)
    (coin : Fin r → Bool) (mem : Fin s → Bool) (b : Bool) : Fin (probNumConfigs n r s) :=
  probCfg (step + 1) (by omega) (fun j => if j.1 = step then b else coin j) mem

private def probReadStep {n r s : Nat}
    (stepFn : (Fin r → Bool) → Bool → (Fin s → Bool) → (Fin s → Bool))
    (step : Nat) (hs : step < r + n) (coin : Fin r → Bool) (mem : Fin s → Bool) (bit : Bool) :
    Fin (probNumConfigs n r s) :=
  probCfg (step + 1) (by omega) coin (stepFn coin bit mem)

private def probHaltStep (n r s : Nat)
    (outFn : (Fin r → Bool) → (Fin s → Bool) → Bool)
    (coin : Fin r → Bool) (mem : Fin s → Bool) : Fin (probNumConfigs n r s) :=
  if outFn coin mem then ⟨(r + n + 1) * (2 ^ r * 2 ^ s), by unfold probNumConfigs; omega⟩
  else ⟨(r + n + 1) * (2 ^ r * 2 ^ s) + 1, by unfold probNumConfigs; omega⟩

/-- Compiles any `r`-bit-coin single-pass streaming algorithm `streamAlgOfBitCoin r s stepFn outFn`
into a read-only-input probabilistic log-space machine `InputProbLogSpaceMachine n (probNumConfigs n r s)`
that flips all `r` random coins in steps `0 .. r - 1`, scans `x 0 .. x (n - 1)` in steps
`r .. r + n - 1`, and halts in absorbing `accept`/`reject` at step `r + n`. -/
def streamAlgToInputProbLogSpace (n r s : Nat)
    (stepFn : (Fin r → Bool) → Bool → (Fin s → Bool) → (Fin s → Bool))
    (outFn : (Fin r → Bool) → (Fin s → Bool) → Bool) :
    InputProbLogSpaceMachine n (probNumConfigs n r s) where
  start := ⟨0, probNumConfigs_pos n r s⟩
  accept := ⟨(r + n + 1) * (2 ^ r * 2 ^ s), by unfold probNumConfigs; omega⟩
  reject := ⟨(r + n + 1) * (2 ^ r * 2 ^ s) + 1, by unfold probNumConfigs; omega⟩
  accept_ne_reject := by
    intro h
    have := congrArg Fin.val h
    simp at this
  headPos idx :=
    if idx.1 < (r + n + 1) * (2 ^ r * 2 ^ s) then
      let step := idx.1 / (2 ^ r * 2 ^ s)
      if _ : r ≤ step then
        if hsn : step < r + n then some ⟨step - r, by omega⟩ else none
      else none
    else none
  step0 idx bit :=
    if hlt : idx.1 < (r + n + 1) * (2 ^ r * 2 ^ s) then
      let B := 2 ^ r * 2 ^ s
      let step := idx.1 / B
      let rem := idx.1 % B
      let coin : Fin r → Bool := natToBoolFn (rem / 2 ^ s)
      let mem : Fin s → Bool := natToBoolFn (rem % 2 ^ s)
      if hsr : step < r then
        probCoinStep step hsr coin mem false
      else if hsn : step < r + n then
        probReadStep stepFn step hsn coin mem bit
      else
        probHaltStep n r s outFn coin mem
    else idx
  step1 idx bit :=
    if hlt : idx.1 < (r + n + 1) * (2 ^ r * 2 ^ s) then
      let B := 2 ^ r * 2 ^ s
      let step := idx.1 / B
      let rem := idx.1 % B
      let coin : Fin r → Bool := natToBoolFn (rem / 2 ^ s)
      let mem : Fin s → Bool := natToBoolFn (rem % 2 ^ s)
      if hsr : step < r then
        probCoinStep step hsr coin mem true
      else if hsn : step < r + n then
        probReadStep stepFn step hsn coin mem bit
      else
        probHaltStep n r s outFn coin mem
    else idx
  step0_none := by
    intro idx hnone
    dsimp only at hnone ⊢
    by_cases hlt : idx.1 < (r + n + 1) * (2 ^ r * 2 ^ s)
    · simp only [hlt, ↓reduceIte, ↓reduceDIte] at hnone ⊢
      by_cases hsr : idx.1 / (2 ^ r * 2 ^ s) < r
      · simp [hsr]
      · have hle : r ≤ idx.1 / (2 ^ r * 2 ^ s) := Nat.le_of_not_lt hsr
        simp only [hle] at hnone
        by_cases hsn : idx.1 / (2 ^ r * 2 ^ s) < r + n
        · simp [hsn] at hnone
        · simp [hsr, hsn]
    · simp [hlt]
  step1_none := by
    intro idx hnone
    dsimp only at hnone ⊢
    by_cases hlt : idx.1 < (r + n + 1) * (2 ^ r * 2 ^ s)
    · simp only [hlt, ↓reduceIte, ↓reduceDIte] at hnone ⊢
      by_cases hsr : idx.1 / (2 ^ r * 2 ^ s) < r
      · simp [hsr]
      · have hle : r ≤ idx.1 / (2 ^ r * 2 ^ s) := Nat.le_of_not_lt hsr
        simp only [hle] at hnone
        by_cases hsn : idx.1 / (2 ^ r * 2 ^ s) < r + n
        · simp [hsn] at hnone
        · simp [hsr, hsn]
    · simp [hlt]
  accept_absorbing0 := by intro b; simp
  accept_absorbing1 := by intro b; simp
  reject_absorbing0 := by intro b; simp
  reject_absorbing1 := by intro b; simp

private theorem probCfg_decode {n r s : Nat} (step : Nat) (hstep : step ≤ r + n)
    (coin : Fin r → Bool) (mem : Fin s → Bool) :
    (probCfg (n := n) step hstep coin mem).1 / (2 ^ r * 2 ^ s) = step ∧
      ((probCfg (n := n) step hstep coin mem).1 % (2 ^ r * 2 ^ s)) / 2 ^ s = boolFnToNat coin ∧
      ((probCfg (n := n) step hstep coin mem).1 % (2 ^ r * 2 ^ s)) % 2 ^ s = boolFnToNat mem ∧
      (probCfg (n := n) step hstep coin mem).1 < (r + n + 1) * (2 ^ r * 2 ^ s) := by
  have hc := boolFnToNat_lt coin
  have hm := boolFnToNat_lt mem
  have hs_pos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hr_pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hB_pos : 0 < 2 ^ r * 2 ^ s := Nat.mul_pos hr_pos hs_pos
  have hrem_lt : boolFnToNat coin * 2 ^ s + boolFnToNat mem < 2 ^ r * 2 ^ s := by
    have h1 : (boolFnToNat coin + 1) * 2 ^ s ≤ 2 ^ r * 2 ^ s := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hstep_lt : step * (2 ^ r * 2 ^ s) + (boolFnToNat coin * 2 ^ s + boolFnToNat mem) <
      (r + n + 1) * (2 ^ r * 2 ^ s) := by
    have h1 : (step + 1) * (2 ^ r * 2 ^ s) ≤ (r + n + 1) * (2 ^ r * 2 ^ s) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ hstep)
    rw [Nat.add_mul, one_mul] at h1
    omega
  refine ⟨?_, ?_, ?_, hstep_lt⟩
  · change (step * (2 ^ r * 2 ^ s) + (boolFnToNat coin * 2 ^ s + boolFnToNat mem)) / (2 ^ r * 2 ^ s) =
      step
    rw [Nat.mul_comm step _, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  · change ((step * (2 ^ r * 2 ^ s) + (boolFnToNat coin * 2 ^ s + boolFnToNat mem)) %
      (2 ^ r * 2 ^ s)) / 2 ^ s = boolFnToNat coin
    have hmodB : (step * (2 ^ r * 2 ^ s) + (boolFnToNat coin * 2 ^ s + boolFnToNat mem)) %
        (2 ^ r * 2 ^ s) = boolFnToNat coin * 2 ^ s + boolFnToNat mem := by
      rw [Nat.mul_comm step _, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    rw [hmodB, Nat.mul_comm (boolFnToNat coin) _, Nat.mul_add_div hs_pos,
      Nat.div_eq_of_lt hm, Nat.add_zero]
  · change ((step * (2 ^ r * 2 ^ s) + (boolFnToNat coin * 2 ^ s + boolFnToNat mem)) %
      (2 ^ r * 2 ^ s)) % 2 ^ s = boolFnToNat mem
    have hmodB : (step * (2 ^ r * 2 ^ s) + (boolFnToNat coin * 2 ^ s + boolFnToNat mem)) %
        (2 ^ r * 2 ^ s) = boolFnToNat coin * 2 ^ s + boolFnToNat mem := by
      rw [Nat.mul_comm step _, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    rw [hmodB, Nat.mul_comm (boolFnToNat coin) _, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

private def coinPrefix {r : Nat} (c : Fin r → Bool) (k : Nat) : Fin r → Bool :=
  fun j => if j.1 < k then c j else false

private def coinSlice {r : Nat} (c : Fin r → Bool) (k : Nat) : List Bool :=
  (List.finRange (r - k)).map fun i => c ⟨k + i.1, by omega⟩

private theorem probMachine_phase1 {n r s : Nat}
    (stepFn : (Fin r → Bool) → Bool → (Fin s → Bool) → (Fin s → Bool))
    (outFn : (Fin r → Bool) → (Fin s → Bool) → Bool)
    (x : Fin n → Bool) (c : Fin r → Bool) (tail : List Bool) :
    ∀ rem k (hkr : k + rem = r),
      runCoins ((streamAlgToInputProbLogSpace n r s stepFn outFn).instantiate x)
          (probCfg k (by omega) (coinPrefix c k) (fun _ => false)) (coinSlice c k ++ tail) =
        runCoins ((streamAlgToInputProbLogSpace n r s stepFn outFn).instantiate x)
          (probCfg r (by omega) c (fun _ => false)) tail := by
  intro rem
  induction rem with
  | zero =>
    intro k hkr
    have hk : k = r := by omega
    have hcs : coinSlice c k = [] := by simp [coinSlice, hk]
    have hpf : coinPrefix c k = c := funext fun j => by simp [coinPrefix, hk]
    have hcfg : probCfg (n := n) (r := r) (s := s) k (by omega) (coinPrefix c k) (fun _ => false) =
        probCfg (n := n) (r := r) (s := s) r (by omega) c (fun _ => false) :=
      Fin.ext (by dsimp [probCfg]; rw [hpf, hk])
    rw [hcs, List.nil_append, hcfg]
  | succ rem ih =>
    intro k hkr
    have hk_lt : k < r := by omega
    have hslice : coinSlice c k = c ⟨k, hk_lt⟩ :: coinSlice c (k + 1) := by
      refine List.ext_getElem (by simp [coinSlice]; omega) fun i hi1 hi2 => ?_
      cases i with
      | zero => simp [coinSlice]
      | succ i' =>
        simp only [coinSlice, List.getElem_cons_succ, List.getElem_map, List.getElem_finRange]
        congr 1; apply Fin.ext; simp; omega
    rw [hslice, List.cons_append]
    have hdec := probCfg_decode (n := n) (s := s) k (by omega : k ≤ r + n) (coinPrefix c k)
      (fun _ => false)
    have hstep0 :
        ((streamAlgToInputProbLogSpace n r s stepFn outFn).instantiate x).next0
            (probCfg k (by omega) (coinPrefix c k) (fun _ => false)) =
          probCfg (k + 1) (by omega)
            (fun j => if j.1 = k then false else coinPrefix c k j) (fun _ => false) := by
      simp only [InputProbLogSpaceMachine.instantiate, streamAlgToInputProbLogSpace]
      simp only [hdec.2.2.2, ↓reduceDIte, hdec.1, hdec.2.1, hdec.2.2.1,
        natToBoolFn_boolFnToNat, hk_lt]
      rfl
    have hstep1 :
        ((streamAlgToInputProbLogSpace n r s stepFn outFn).instantiate x).next1
            (probCfg k (by omega) (coinPrefix c k) (fun _ => false)) =
          probCfg (k + 1) (by omega)
            (fun j => if j.1 = k then true else coinPrefix c k j) (fun _ => false) := by
      simp only [InputProbLogSpaceMachine.instantiate, streamAlgToInputProbLogSpace]
      simp only [hdec.2.2.2, ↓reduceDIte, hdec.1, hdec.2.1, hdec.2.2.1,
        natToBoolFn_boolFnToNat, hk_lt]
      rfl
    have hnext :
        (fun j : Fin r => if j.1 = k then c ⟨k, hk_lt⟩ else coinPrefix c k j) =
          coinPrefix c (k + 1) := by
      funext j
      unfold coinPrefix
      by_cases hjk : j.1 = k
      · simp only [hjk, ↓reduceIte, Nat.lt_succ_self]; congr 1; exact Fin.ext hjk.symm
      · by_cases hlt : j.1 < k
        · have hlt1 : j.1 < k + 1 := Nat.lt_succ_of_lt hlt
          simp [hjk, hlt, hlt1]
        · have hnlt1 : ¬ j.1 < k + 1 := by omega
          simp [hjk, hlt, hnlt1]
    cases hcb : c ⟨k, hk_lt⟩
    · simp only [runCoins, hstep0]
      rw [show (fun j : Fin r => if j.1 = k then false else coinPrefix c k j) =
        coinPrefix c (k + 1) by simpa [hcb] using hnext]
      exact ih (k + 1) (by omega)
    · simp only [runCoins, hstep1]
      rw [show (fun j : Fin r => if j.1 = k then true else coinPrefix c k j) =
        coinPrefix c (k + 1) by simpa [hcb] using hnext]
      exact ih (k + 1) (by omega)

private theorem probMachine_phase2 {n r s : Nat}
    (stepFn : (Fin r → Bool) → Bool → (Fin s → Bool) → (Fin s → Bool))
    (outFn : (Fin r → Bool) → (Fin s → Bool) → Bool)
    (x : Fin n → Bool) (c : Fin r → Bool) (last : Bool) :
    ∀ (bTail : List Bool) (k : Nat) (hkn : k + bTail.length = n) (mem : Fin s → Bool),
      runCoins ((streamAlgToInputProbLogSpace n r s stepFn outFn).instantiate x)
          (probCfg (r + k) (by omega) c mem) (bTail ++ [last]) =
        runCoins ((streamAlgToInputProbLogSpace n r s stepFn outFn).instantiate x)
          (probCfg (r + n) le_rfl c
            ((streamAlgOfBitCoin r s stepFn outFn).runWord c mem ((List.ofFn x).drop k)))
          [last] := by
  intro bTail
  induction bTail with
  | nil =>
    intro k hkn mem
    have hk : k = n := by simpa using hkn
    have hdrop : (List.ofFn x).drop k = [] := List.drop_of_length_le (by simp [hk])
    have hcfg : probCfg (n := n) (r + k) (by omega) c mem =
        probCfg (n := n) (r + n) le_rfl c mem := by
      apply Fin.ext; simp [probCfg, hk]
    rw [hdrop, List.nil_append, hcfg]
    rfl
  | cons b rest ih =>
    intro k hkn mem
    have hkn_lt : k < n := by simp at hkn; omega
    have hdec := probCfg_decode (n := n) (r + k) (by omega : r + k ≤ r + n) c mem
    have hnot_lt_r : ¬ r + k < r := by omega
    have hlt_rn : r + k < r + n := by omega
    have hle_r : r ≤ r + k := Nat.le_add_right r k
    have hread : (streamAlgToInputProbLogSpace n r s stepFn outFn).readBit x
        (probCfg (r + k) (by omega) c mem) = x ⟨k, hkn_lt⟩ := by
      simp only [InputProbLogSpaceMachine.readBit, streamAlgToInputProbLogSpace]
      simp only [hdec.2.2.2, ↓reduceIte, hdec.1, hle_r, hlt_rn, ↓reduceDIte]
      simp
    have hstep0 :
        ((streamAlgToInputProbLogSpace n r s stepFn outFn).instantiate x).next0
            (probCfg (r + k) (by omega) c mem) =
          probCfg (r + (k + 1)) (by omega) c (stepFn c (x ⟨k, hkn_lt⟩) mem) := by
      simp only [InputProbLogSpaceMachine.instantiate, hread]
      simp only [streamAlgToInputProbLogSpace]
      simp only [hdec.2.2.2, ↓reduceDIte, hdec.1, hdec.2.1, hdec.2.2.1,
        natToBoolFn_boolFnToNat, hnot_lt_r, hlt_rn]
      rfl
    have hstep1 :
        ((streamAlgToInputProbLogSpace n r s stepFn outFn).instantiate x).next1
            (probCfg (r + k) (by omega) c mem) =
          probCfg (r + (k + 1)) (by omega) c (stepFn c (x ⟨k, hkn_lt⟩) mem) := by
      simp only [InputProbLogSpaceMachine.instantiate, hread]
      simp only [streamAlgToInputProbLogSpace]
      simp only [hdec.2.2.2, ↓reduceDIte, hdec.1, hdec.2.1, hdec.2.2.1,
        natToBoolFn_boolFnToNat, hnot_lt_r, hlt_rn]
      rfl
    have hdrop_cons : (List.ofFn x).drop k = x ⟨k, hkn_lt⟩ :: (List.ofFn x).drop (k + 1) := by
      have hl : k < (List.ofFn x).length := by simp [hkn_lt]
      rw [← List.getElem_cons_drop hl]
      simp
    rw [List.cons_append]
    have ih_k := ih (k + 1) (by simp at hkn; omega) (stepFn c (x ⟨k, hkn_lt⟩) mem)
    rw [hdrop_cons]
    have hrun_cons : (streamAlgOfBitCoin r s stepFn outFn).runWord c mem
        (x ⟨k, hkn_lt⟩ :: (List.ofFn x).drop (k + 1)) =
        (streamAlgOfBitCoin r s stepFn outFn).runWord c (stepFn c (x ⟨k, hkn_lt⟩) mem)
          ((List.ofFn x).drop (k + 1)) := rfl
    rw [hrun_cons]
    cases b
    · simp only [runCoins, hstep0]; exact ih_k
    · simp only [runCoins, hstep1]; exact ih_k

private theorem probMachine_runCoins_evalOut {n r s : Nat}
    (stepFn : (Fin r → Bool) → Bool → (Fin s → Bool) → (Fin s → Bool))
    (outFn : (Fin r → Bool) → (Fin s → Bool) → Bool)
    (x : Fin n → Bool) (bs : Fin (r + n + 1) → Bool) :
    (runCoins ((streamAlgToInputProbLogSpace n r s stepFn outFn).instantiate x)
        (streamAlgToInputProbLogSpace n r s stepFn outFn).start (List.ofFn bs) =
        (streamAlgToInputProbLogSpace n r s stepFn outFn).accept) ↔
      (streamAlgOfBitCoin r s stepFn outFn).evalOut (List.ofFn x)
        (fun j : Fin r => bs ⟨j.1, by omega⟩) = true := by
  let c : Fin r → Bool := fun j => bs ⟨j.1, by omega⟩
  let mid : List Bool := (List.finRange n).map fun j => bs ⟨r + j.1, by omega⟩
  let last : Bool := bs ⟨r + n, by omega⟩
  have hsplit : List.ofFn bs = coinSlice c 0 ++ (mid ++ [last]) := by
    refine List.ext_getElem (by simp [coinSlice, mid, Nat.add_assoc]) fun i hi1 hi2 => ?_
    simp only [List.length_ofFn] at hi1
    by_cases hir : i < r
    · rw [List.getElem_ofFn, List.getElem_append_left (by simp [coinSlice, hir])]
      simp [coinSlice, c]
    · have hlen_c : (coinSlice c 0).length = r := by simp [coinSlice]
      have hge : (coinSlice c 0).length ≤ i := by omega
      rw [List.getElem_ofFn, List.getElem_append_right hge]
      by_cases him : i - r < n
      · have him' : i - (coinSlice c 0).length < mid.length := by simp [mid, hlen_c, him]
        rw [List.getElem_append_left him']
        simp only [mid, List.getElem_map, List.getElem_finRange]
        congr 1; apply Fin.ext; simp [hlen_c]; omega
      · have hieq : i = r + n := by omega
        subst hieq
        simp [mid, last, hlen_c]
  have hpf0 : coinPrefix c 0 = fun _ => false := funext fun j => by simp [coinPrefix]
  have hstart : (streamAlgToInputProbLogSpace n r s stepFn outFn).start =
      probCfg 0 (Nat.zero_le _) (coinPrefix c 0) (fun _ => false) := by
    apply Fin.ext
    simp [streamAlgToInputProbLogSpace, probCfg, hpf0, boolFnToNat_false]
  rw [hsplit, hstart, probMachine_phase1 stepFn outFn x c (mid ++ [last]) r 0 (by omega)]
  have hp2 := probMachine_phase2 stepFn outFn x c last mid 0 (by simp [mid]) (fun _ => false)
  change runCoins ((streamAlgToInputProbLogSpace n r s stepFn outFn).instantiate x)
      (probCfg (r + 0) (by omega) c (fun _ => false)) (mid ++ [last]) = _ at hp2
  simp only [Nat.add_zero, List.drop_zero] at hp2
  rw [hp2]
  have hdec := probCfg_decode (n := n) (r + n) le_rfl c
    ((streamAlgOfBitCoin r s stepFn outFn).runWord c (fun _ => false) (List.ofFn x))
  have hnlt_r : ¬ r + n < r := by omega
  have hnlt_rn : ¬ r + n < r + n := lt_irrefl _
  have hstep3 :
      runCoins ((streamAlgToInputProbLogSpace n r s stepFn outFn).instantiate x)
          (probCfg (r + n) le_rfl c
            ((streamAlgOfBitCoin r s stepFn outFn).runWord c (fun _ => false) (List.ofFn x)))
          [last] =
        if outFn c ((streamAlgOfBitCoin r s stepFn outFn).runWord c (fun _ => false) (List.ofFn x))
        then (streamAlgToInputProbLogSpace n r s stepFn outFn).accept
        else (streamAlgToInputProbLogSpace n r s stepFn outFn).reject := by
    have hnext0 :
        ((streamAlgToInputProbLogSpace n r s stepFn outFn).instantiate x).next0
            (probCfg (r + n) le_rfl c
              ((streamAlgOfBitCoin r s stepFn outFn).runWord c (fun _ => false) (List.ofFn x))) =
          probHaltStep n r s outFn c
            ((streamAlgOfBitCoin r s stepFn outFn).runWord c (fun _ => false) (List.ofFn x)) := by
      simp only [InputProbLogSpaceMachine.instantiate, streamAlgToInputProbLogSpace]
      simp only [hdec.2.2.2, ↓reduceDIte, hdec.1, hdec.2.1, hdec.2.2.1,
        natToBoolFn_boolFnToNat, hnlt_r, hnlt_rn]
    have hnext1 :
        ((streamAlgToInputProbLogSpace n r s stepFn outFn).instantiate x).next1
            (probCfg (r + n) le_rfl c
              ((streamAlgOfBitCoin r s stepFn outFn).runWord c (fun _ => false) (List.ofFn x))) =
          probHaltStep n r s outFn c
            ((streamAlgOfBitCoin r s stepFn outFn).runWord c (fun _ => false) (List.ofFn x)) := by
      simp only [InputProbLogSpaceMachine.instantiate, streamAlgToInputProbLogSpace]
      simp only [hdec.2.2.2, ↓reduceDIte, hdec.1, hdec.2.1, hdec.2.2.1,
        natToBoolFn_boolFnToNat, hnlt_r, hnlt_rn]
    cases last
    · simp only [runCoins, hnext0]; rfl
    · simp only [runCoins, hnext1]; rfl
  rw [hstep3]
  have heval : (streamAlgOfBitCoin r s stepFn outFn).evalOut (List.ofFn x) c =
      outFn c ((streamAlgOfBitCoin r s stepFn outFn).runWord c (fun _ => false) (List.ofFn x)) :=
    rfl
  rw [heval]
  cases outFn c ((streamAlgOfBitCoin r s stepFn outFn).runWord c (fun _ => false) (List.ofFn x))
  · simp [(streamAlgToInputProbLogSpace n r s stepFn outFn).accept_ne_reject.symm]
  · simp

/-- **Probabilistic Streaming-to-`InputProbLogSpaceMachine` Acceptance-Probability Bridge:**
For every `r`-bit randomized single-pass streaming algorithm `streamAlgOfBitCoin r s stepFn outFn`,
its compiled `InputProbLogSpaceMachine` satisfies `freezeAtTime_acceptProb_eq` at every horizon
`T' ≥ r + n + 2`, with frozen rational acceptance probability identically equal to the exact
fraction of coins `c : Fin r → Bool` on which `evalOut (List.ofFn x) c = true`. -/
theorem streamAlgToInputProbLogSpace_acceptProb_eq (n r s : Nat)
    (stepFn : (Fin r → Bool) → Bool → (Fin s → Bool) → (Fin s → Bool))
    (outFn : (Fin r → Bool) → (Fin s → Bool) → Bool)
    (T' : Nat) (hT : r + n + 2 ≤ T') (x : Fin n → Bool) :
    let M := streamAlgToInputProbLogSpace n r s stepFn outFn
    acceptProb ((freezeAtTime M (probNumConfigs_pos n r s) (r + n + 1)).instantiate x) T' =
      ((Finset.univ.filter fun c : Fin r → Bool =>
        (streamAlgOfBitCoin r s stepFn outFn).evalOut (List.ofFn x) c = true).card : ℚ) /
        (2 : ℚ) ^ r := by
  dsimp only
  let M := streamAlgToInputProbLogSpace n r s stepFn outFn
  rw [freezeAtTime_acceptProb_eq M (probNumConfigs_pos n r s) (r + n + 1) T'
    (by omega) x]
  unfold acceptProb acceptProbFrom acceptCount
  rw [reachCount_eq_card_coins (M.instantiate x) (r + n + 1)
    ((M.instantiate x).start) ((M.instantiate x).accept)]
  let S := Finset.univ.filter fun bs : Fin (r + n + 1) → Bool =>
    runCoins (M.instantiate x) M.start (List.ofFn bs) = M.accept
  let C := Finset.univ.filter fun c : Fin r → Bool =>
    (streamAlgOfBitCoin r s stepFn outFn).evalOut (List.ofFn x) c = true
  have hcard : S.card = (C ×ˢ (Finset.univ : Finset (Fin (n + 1) → Bool))).card := by
    refine Finset.card_bij
      (fun bs _ => (fun j : Fin r => bs ⟨j.1, by omega⟩,
        fun j : Fin (n + 1) => bs ⟨r + j.1, by omega⟩)) ?_ ?_ ?_
    · intro bs hbs
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hbs
      simp only [C, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
      exact (probMachine_runCoins_evalOut stepFn outFn x bs).mp hbs
    · intro b₁ _ b₂ _ heq
      ext i
      by_cases hi : i.1 < r
      · have h1 := congrFun (congrArg Prod.fst heq) ⟨i.1, hi⟩
        simpa using h1
      · have h2 := congrFun (congrArg Prod.snd heq) ⟨i.1 - r, by omega⟩
        simp only [Nat.add_sub_cancel' (Nat.le_of_not_lt hi)] at h2
        exact h2
    · rintro ⟨c, tail⟩ hct
      simp only [C, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true,
        true_and] at hct
      refine ⟨fun i : Fin (r + n + 1) =>
        if hi : i.1 < r then c ⟨i.1, hi⟩ else tail ⟨i.1 - r, by omega⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [probMachine_runCoins_evalOut]
        have hce : (fun j : Fin r =>
            if h : j.1 < r then c ⟨j.1, h⟩ else tail ⟨j.1 - r, by omega⟩) = c :=
          funext fun j => by simp [j.isLt]
        simpa [hce] using hct
      · ext k
        · simp [k.isLt]
        · have hnlt : ¬ r + k.1 < r := by omega
          simp [hnlt]
  have hprod : (C ×ˢ (Finset.univ : Finset (Fin (n + 1) → Bool))).card =
      C.card * 2 ^ (n + 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  change (S.card : ℚ) / (2 : ℚ) ^ (r + n + 1) = (C.card : ℚ) / (2 : ℚ) ^ r
  rw [hcard, hprod, Nat.cast_mul,
    show (2 : ℚ) ^ (r + n + 1) = (2 : ℚ) ^ r * ((2 ^ (n + 1) : Nat) : ℚ) by
      push_cast; rw [← pow_add, Nat.add_assoc]]
  exact mul_div_mul_right _ _ (by positivity)

/-- **Concrete `decide` Witnesses for `AI_2`, `MMN10 §4`, `Lemma 4.3`, `PQ-CHECK`, and `SUB-CHECK`:**
Kernel-checked executable witness confirming exact Boolean evaluation on `aiFn` (`n = 2`),
membership separation on `mmn10Word` (`m = 1, n = 1`) via `dyck_mmn10Word_iff`, bounded
priority-queue correspondence via `lem_4_3_dyck_to_pq`, and acceptance vs. rejection traces for
both `PQ-CHECK` and `SUB-CHECK`. -/
theorem cck10_ai_and_mmn10_decide_witness :
    (aiFn (fun _ : Fin 2 => true) ⟨1, by decide⟩ false = true ∧
      aiFn (fun _ : Fin 2 => true) ⟨1, by decide⟩ true = false) ∧
    (Dyck 2 (mmn10Word (fun (_ : Fin 1) (_ : Fin 1) => false) (fun _ => 0) (fun _ => false)) ∧
      ¬ Dyck 2 (mmn10Word (fun (_ : Fin 1) (_ : Fin 1) => true) (fun _ => 0) (fun _ => false))) ∧
    (ValidPQBounded 8 (dyckToPQ 2 [openB 0, closeB 0]) ∧
      ¬ ValidPQBounded 8 (dyckToPQ 2 [openB 0, closeB 1])) ∧
    (pqCheckAccepts (pqCheckRun (pqCheckInit 3 2)
        (taggedOps (fun j : Fin 3 =>
          match j with
          | ⟨0, _⟩ => ([], [2])
          | ⟨1, _⟩ => ([2], [1])
          | ⟨2, _⟩ => ([1], [])))) = true ∧
      subCheckRun (some subCheckInit) [.ins 2, .ext 2, .ins 1] =
        some { f := 0, w := 2, E := [], I := [1] } ∧
      subCheckRun (some subCheckInit) [.ins 1, .ext 2] = none) := by
  refine ⟨⟨by decide, by decide⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨by decide, by decide, by decide⟩⟩
  · rw [dyck_mmn10Word_iff]; decide
  · rw [dyck_mmn10Word_iff]; decide
  · exact (lem_4_3_dyck_to_pq (by decide : 1 ≤ 2) [openB 0, closeB 0] (by decide)).mp
      (Dyck.wrap 0 Dyck.nil)
  · intro hbad
    have hd := (lem_4_3_dyck_to_pq (by decide : 1 ≤ 2) [openB 0, closeB 1] (by decide)).mpr hbad
    have hred := (dyck_grammar_iff_stack [openB 0, closeB 1]).mp hd
    revert hred
    decide

end OperationalMachineBridges

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` Witnesses & Peano-Free Barriers -/

section Type0AndBarriers

-- Extract the `k`-th bit window (`[]`, `[false]`, or `[true]`) using core combinators.
private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then bitTreeEval leaf (idx + 1) r (2 * acc + 1) w
      else bitTreeEval leaf (idx + 1) r (2 * acc) w

private theorem core_bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bitTreeEval leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [bitTreeEval]
          cases wordBitBool idx w <;> rfl

private def ai2LeafBool (acc : Nat) : Bool :=
  let x0 : Bool := decide ((acc / 8) % 2 = 1)
  let x1 : Bool := decide ((acc / 4) % 2 = 1)
  let k1 : Bool := decide ((acc / 2) % 2 = 1)
  let c : Bool := decide (acc % 2 = 1)
  xor (if k1 then x1 else x0) c

private def dyck2PairLeafBool (acc : Nat) : Bool :=
  let b0Close : Bool := decide ((acc / 8) % 2 = 1)
  let b0Typ : Bool := decide ((acc / 4) % 2 = 1)
  let b1Close : Bool := decide ((acc / 2) % 2 = 1)
  let b1Typ : Bool := decide (acc % 2 = 1)
  !b0Close && b1Close && (b0Typ == b1Typ)

/-- Constructive `Type 0` Boolean decider on `Word` computing `AI_2(x, k, c)` on 4-bit inputs
`[x₀, x₁, k, c]`. -/
def ai2BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval ai2LeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` computing length-2 `Dyck(2)` recognition on
4-bit bracket encodings `[b0Close, b0Typ, b1Close, b1Typ]`. -/
def dyck2PairWord4 (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval dyck2PairLeafBool 0 4 0 w

/-- Converts a 2-bit pair `(isClose, typeBit)` into a `CS63DyckAndCFGCore.Bracket 2`. -/
def decodeBracket2 (isClose typ : Bool) : Bracket 2 :=
  if isClose then closeB (if typ then 1 else 0) else openB (if typ then 1 else 0)

/-- Kernel-checked exact agreement of `ai2BitWord` with `aiFn` (`n = 2`) and `dyck2PairWord4`
with `dyckReduce` / `Dyck 2` across all 16 concrete 4-bit inputs. -/
theorem cck10_type0_words_exact :
    (∀ x0 x1 k1 c : Bool,
      ai2BitWord [x0, x1, k1, c] =
        aiFn (fun i : Fin 2 => if i.1 = 0 then x0 else x1) (if k1 then 1 else 0) c) ∧
    (∀ c0 t0 c1 t1 : Bool,
      (dyck2PairWord4 [c0, t0, c1, t1] = true) ↔
        Dyck 2 [decodeBracket2 c0 t0, decodeBracket2 c1 t1]) := by
  refine ⟨fun x0 x1 k1 c => ?_, fun c0 t0 c1 t1 => ?_⟩
  · cases x0 <;> cases x1 <;> cases k1 <;> cases c <;> decide
  · rw [dyck_grammar_iff_stack]
    cases c0 <;> cases t0 <;> cases c1 <;> cases t1 <;> decide

/-- Both `ai2BitWord` and `dyck2PairWord4` belong constructively to `CorePolyTimeFn`,
`BMPolyTimeFn`, and `PolyTimeFn` (zero `OracleRAM`). -/
theorem cck10_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ai2BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [ai2BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [ai2BitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [dyck2PairWord4 w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [dyck2PairWord4 w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [dyck2PairWord4 w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ai2BitWord w]) :=
    core_bitTreeEval ai2LeafBool 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [dyck2PairWord4 w]) :=
    core_bitTreeEval dyck2PairLeafBool 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `CCK10` + Machine Bridges + `Type 0` + Peano-Free Four-Barrier Synthesis:**
Combines `CCK10StreamingAndAugIndexPackage`, the `SpaceMachine` and `InputProbLogSpaceMachine`
bridges, `decide` witnesses, clocked `Type 0` witnesses, `HeytingFPBinaryBridge` synthesis,
algebrization (`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`),
Pich's `VTC⁰`/`VNC¹` unprovability (`PichVTC0AndVNC1Unprovability`), and choice-free constructive
separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`) without
assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem cck10_type0_and_peano_free_barriers_bridge :
    CCK10StreamingAndAugIndexPackage ∧
    type_of% @streamAlgDetToSpaceMachine_accepts_iff ∧
    type_of% @streamAlgToInputProbLogSpace_acceptProb_eq ∧
    type_of% @cck10_ai_and_mmn10_decide_witness ∧
    type_of% @cck10_type0_words_exact ∧
    type_of% @cck10_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨cck10_augmented_index_and_dyck_atlas,
   @streamAlgDetToSpaceMachine_accepts_iff,
   @streamAlgToInputProbLogSpace_acceptProb_eq,
   cck10_ai_and_mmn10_decide_witness,
   cck10_type0_words_exact,
   cck10_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`cck10_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the `CCK10` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`CCK10` + `MMN10 §4` atlas, operational space-machine bridges, `Type 0` clocked witnesses, and
Peano-free barriers with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem cck10_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    CCK10StreamingAndAugIndexPackage ∧
    type_of% @cck10_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨cck10_augmented_index_and_dyck_atlas,
   cck10_type0_and_peano_free_barriers_bridge,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.AugmentedIndexAndDyckStreamingAtlas
