/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24SymBcastAtlas
import PNP.FLP85ImpossibilityTheorem
import PNP.Ovens23SetAgreementAlgAndLBTheorem

/-!
# Consensus and Set Agreement Across Models: Symmetric Broadcast, FLP, and Swap Objects

Cross-paper bridge (no direct `Mathlib` imports) placing the formalization of Gay–Mostéfaoui–Perrin
(*28th OPODIS 2024*, LIPIcs Vol. 324, Art. 21, `doi:10.4230/LIPIcs.OPODIS.2024.21`) next to two
neighbouring results formalized elsewhere in this library:
- Fischer, Lynch, and Paterson (1985, `doi:10.1145/3149.214121`): no deterministic asynchronous
  message-passing consensus protocol tolerates one crash (`PNP.FLP85ImpossibilityTheorem`);
- Ovens (*Journal of the ACM* 2024, `doi:10.1145/3631390`): `n - k` swap objects suffice for
  obstruction-free `k`-set agreement among `n` processes, and at least `⌈n / k⌉ - 1` are necessary
  (`PNP.Ovens23SetAgreementAlgAndLBTheorem`).

## Contents

1. **Consensus (`consensus_across_models`):** consensus is impossible in the FLP model and over
   Send-To-All Broadcast, possible over Total Order Broadcast, and possible in the FLP model
   without crashes.
2. **Set agreement (`kSA_across_models`):** for `1 < k < n`, swap objects implement obstruction-free
   `k`-set agreement within explicit space bounds, whereas no symmetric broadcast abstraction is
   computationally equivalent to `k`-set agreement in `CAMP_n`, although `k`-BO Broadcast solves it.
3. **Swap space bounds (`swap_space_bounds_sandwich`, `swap_space_exact_at_succ`):** the lower
   bound never exceeds the upper bound, and both equal `1` on `n = k + 1` processes.

## Scope

The three models (Gay–Mostéfaoui–Perrin's `CAMP_n[B]` with wait-free strict `k`-set agreement,
FLP's `ConsensusProtocol` with one crash, and Ovens's obstruction-free shared memory) are formally
distinct. This module states the kernel-checked results side by side and proves the arithmetic
relating the swap bounds; it does not construct simulations between the models.
-/

set_option autoImplicit false

namespace PNP.GayMP24ConsensusAndSwapBridge

open PNP.GayMP24CAMPBroadcastCore
open PNP.GayMP24SoloTraceAndStrictCore
open PNP.GayMP24ImpossibilityAndKBOTheorem
open PNP.GayMP24SymBcastAtlas
open PNP.FLP85AsyncConsensusCore
open PNP.FLP85ImpossibilityTheorem
open PNP.ChenWei16RegisterModelCore
open PNP.Ovens23SwapModelCore
open PNP.Ovens23SetAgreementAlgAndLBTheorem

/-! ## Section 1: Consensus -/

section Consensus

/-- **Consensus across models.** For `n ≥ 2` processes:
1. (FLP) no deterministic asynchronous consensus protocol is partially correct and tolerates one
   crash;
2. no algorithm strictly solves consensus over Send-To-All Broadcast in `CAMP_n`;
3. Total Order Broadcast strictly solves consensus in `CAMP_n` (`kboToKSAImpl`);
4. (FLP, no crashes) the coordinator protocol `zeroFaultCoordProtocol` is a valid, agreeing,
   nontrivial consensus protocol that decides in every crash-free admissible run. -/
theorem consensus_across_models {n : Nat} (hn : 2 ≤ n) :
    (∀ (State Msg : Type) [DecidableEq Msg] (P : ConsensusProtocol n State Msg),
      ¬ (PartiallyCorrect P ∧ TotalCorrect P)) ∧
    (¬ ∃ A : KSAImpl n, SolvesKSAStrict (k := 1) (sendToAllSpec n BMsg) A) ∧
    SolvesKSAStrict (k := 1) (totalOrderSpec n BMsg) (kboToKSAImpl n) ∧
    (Agreement (zeroFaultCoordProtocol n) ∧ Valid (zeroFaultCoordProtocol n) ∧
      Nontrivial (zeroFaultCoordProtocol n) ∧ ZeroFaultTotalCorrect (zeroFaultCoordProtocol n)) :=
  ⟨fun _ _ _ P => flp85_impossibility_theorem hn P, no_sendToAll_solves_one_sa hn,
    totalOrder_solves_consensus n,
    let h := flp85_zero_fault_solvable (N := n) (by omega)
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩

/-- Both consensus impossibilities instantiated at `n = 2`. -/
theorem consensus_impossible_n2 :
    (∀ (State Msg : Type) [DecidableEq Msg] (P : ConsensusProtocol 2 State Msg),
      ¬ (Agreement P ∧ Valid P ∧ TotalCorrect P)) ∧
    (¬ ∃ A : KSAImpl 2, SolvesKSAStrict (k := 1) (sendToAllSpec 2 BMsg) A) :=
  ⟨fun _ _ _ P => flp85_impossibility_theorem_valid (by decide) P,
    no_sendToAll_solves_one_sa (by decide)⟩

end Consensus

/-! ## Section 2: Set Agreement -/

section SetAgreement

/-- **`k`-set agreement across models.** For `1 < k < n`:
1. (Ovens, Algorithm 1) for every value count `m ≥ 2`, `n - k` swap objects implement
   obstruction-free `k`-set agreement;
2. (Ovens, Theorem 10) every solo-terminating `k`-set agreement algorithm from swap objects uses
   at least `⌈n / k⌉ - 1` objects;
3. (Theorem 16) no symmetric broadcast abstraction is computationally equivalent to `k`-set
   agreement in `CAMP_n`;
4. (Corollary 17) `k`-BO Broadcast strictly solves `k`-set agreement in `CAMP_n` but is not
   implementable in `CAMP_n[k-SA]`. -/
theorem kSA_across_models {n k : Nat} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    (∀ m (hm2 : 2 ≤ m),
      (alg1DetAlgo (m := m) (k := k) (by omega : k < n) (Nat.le_of_succ_le hm2)).SolvesOFKSetAgreement
        k) ∧
    (∀ {numObj : Nat} {SwapDom : Type} {initObj : Fin numObj → SwapDom}
      (A : SwapNondetAlgo n numObj SwapDom (Fin (k + 1)) initObj),
      A.SolvesKSetAgreement k → ceilDiv n k - 1 ≤ numObj) ∧
    (¬ ∃ Spec : BroadcastSpec n BMsg, IsSymmetricBroadcast Spec ∧
      EquivalentBroadcastKSA n k Spec) ∧
    SolvesKSAStrict (k := k) (kboSpec n k BMsg) (kboToKSAImpl n) ∧
    (¬ ∃ B : BImpl n, ImplementsBroadcast (k := k) (kboSpec n k BMsg) B) :=
  ⟨fun _ hm2 => (alg1_solves_k_set_agreement (by omega) (by omega) hm2).1,
    fun A hsol => theorem10_swap_k_set_agreement_lb (by omega) (by omega) A hsol,
    no_symmetric_broadcast_characterizes_kSA hk hkn, kbo_solves_kSA_strict n k,
    kbo_no_bimpl hk hkn⟩

end SetAgreement

/-! ## Section 3: Swap Space Bounds -/

section SwapBounds

/-- The swap lower bound `⌈n / k⌉ - 1` never exceeds the upper bound `n - k` when `1 ≤ k ≤ n`,
since `n ≤ k * (n - k + 1)`. -/
theorem swap_space_bounds_sandwich {n k : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ceilDiv n k - 1 ≤ n - k := by
  have hle : ceilDiv n k ≤ n - k + 1 := by
    rw [ceilDiv_le_iff hk, Nat.mul_add, Nat.mul_one]
    have : n - k ≤ k * (n - k) := Nat.le_mul_of_pos_left _ hk
    omega
  omega

/-- On `n = k + 1` processes with `2 ≤ k`, Ovens's swap bounds coincide: exactly one swap object
is necessary and sufficient for obstruction-free `k`-set agreement, whereas by Theorem 16 no
symmetric broadcast abstraction is equivalent to `k`-set agreement in `CAMP_{k+1}`. -/
theorem swap_space_exact_at_succ {k : Nat} (hk : 2 ≤ k) :
    (k + 1) - k = 1 ∧ ceilDiv (k + 1) k - 1 = 1 ∧
      ¬ ∃ Spec : BroadcastSpec (k + 1) BMsg, IsSymmetricBroadcast Spec ∧
        EquivalentBroadcastKSA (k + 1) k Spec := by
  refine ⟨by omega, ?_, no_symmetric_broadcast_characterizes_kSA hk (Nat.le_refl _)⟩
  have h : ceilDiv (k + 1) k = 2 := by
    unfold ceilDiv
    rw [show k + 1 + k - 1 = 2 * k by omega, Nat.mul_div_cancel _ (by omega)]
  omega

end SwapBounds

end PNP.GayMP24ConsensusAndSwapBridge
