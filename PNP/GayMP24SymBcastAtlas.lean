/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24CAMPBroadcastCore
import PNP.GayMP24GammaPlusAdmissibleCore
import PNP.GayMP24NSoloLemma14Theorem
import PNP.GayMP24SoloTraceAndStrictCore
import PNP.GayMP24SyncWrapAndP2PFreeCore
import PNP.GayMP24ImpossibilityAndKBOTheorem

/-!
# No Symmetric Broadcast Abstraction Characterizes `k`-Set Agreement — Atlas

Top-level summary (no `Mathlib` imports) of the formalization of:
- Sylvain Gay, Achour Mostéfaoui, and Matthieu Perrin, *"No Symmetric Broadcast Abstraction
  Characterizes $k$-Set-Agreement in Message-Passing Systems"*, *28th OPODIS 2024*, LIPIcs
  Vol. 324, Art. 21 (`doi:10.4230/LIPIcs.OPODIS.2024.21`); PODC 2024 Brief Announcement
  (`doi:10.1145/3662158.3662818`).

A broadcast abstraction is *symmetric* (`IsSymmetricBroadcast`) when it is both compositional
(`Definition 2`: closed under restriction to a subset of messages) and content-neutral
(`Definition 3`: closed under injective renaming of messages).

## Contents

1. **Symmetry landscape (Section 3.2, `gaymp24_symmetry_landscape`):** Send-To-All, `k`-Bounded
   Order (`k`-BO), and Total Order Broadcast are symmetric; `1`-Stepped Broadcast is content-neutral
   but not compositional; `sa`-Tagged Broadcast is compositional but not content-neutral.
2. **Main impossibility (`gaymp24_main_impossibility`):** Lemma 14 (`N`-solo executions of any
   broadcast implementable from `k`-SA), Lemma 15 (truncated form), and Theorem 16: for
   `1 < k < n`, no symmetric broadcast abstraction is computationally equivalent to `k`-SA
   (`no_symmetric_broadcast_characterizes_kSA`).
3. **Tightness at `k = n` and `k = 1` (`gaymp24_endpoints`):** Send-To-All is strictly equivalent
   to `n`-SA but solves no `k`-SA with `k < n` (in particular no consensus); Total Order Broadcast
   solves consensus.
4. **Corollary 17 (`gaymp24_corollary17`):** `k`-BO Broadcast solves `k`-SA, yet for `1 < k < n` it
   is not equivalent to `k`-SA and cannot be implemented from `k`-SA.
5. **Model sanity (`gaymp24_model_sanity`):** strict vs. weak `k`-SA semantics, the faulty-sender
   counterexample to naive point-to-point elimination, non-vacuity of strict Send-To-All runs, and
   the synchronous-broadcast wrapper.
6. **Concrete instances (`gaymp24_instances_n3`)** at `n = 3`.

## Scope

Theorem 16 is stated for `EquivalentBroadcastKSA` and for the mixed form
`EquivalentBroadcastKSAMixed` (implementation under `ImplementsBroadcast`, solution under
`SolvesKSAStrict`). The standalone Lemma 15 consequences for abstractions that only admit
synchronous prefix `N`-solo executions are proved for crash-closed abstractions
(`..._crashClosed`), i.e. those whose admissibility survives declaring every process faulty.
-/

set_option autoImplicit false

namespace PNP.GayMP24SymBcastAtlas

open PNP.GayMP24CAMPBroadcastCore
open PNP.GayMP24GammaPlusAdmissibleCore
open PNP.GayMP24NSoloLemma14Theorem
open PNP.GayMP24SoloTraceAndStrictCore
open PNP.GayMP24SyncWrapAndP2PFreeCore
open PNP.GayMP24ImpossibilityAndKBOTheorem

/-! ## Section 1: Symmetric Broadcast Abstractions -/

section Symmetry

/-- A broadcast abstraction is symmetric when it is compositional and content-neutral. -/
def IsSymmetricBroadcast {n : Nat} {M : Type} (Spec : BroadcastSpec n M) : Prop :=
  Compositionality Spec ∧ ContentNeutrality Spec

/-- **Symmetry landscape (Section 3.2).** Send-To-All, `k`-BO, and Total Order Broadcast are
symmetric, while each of the two symmetry conditions fails for some broadcast abstraction
satisfying the other one. -/
theorem gaymp24_symmetry_landscape :
    (∀ n (M : Type), IsSymmetricBroadcast (sendToAllSpec n M)) ∧
    (∀ n k (M : Type), IsSymmetricBroadcast (kboSpec n k M)) ∧
    (∀ n (M : Type), IsSymmetricBroadcast (totalOrderSpec n M)) ∧
    (∀ n (M : Type), ContentNeutrality (oneSteppedSpec n M)) ∧
    ¬ Compositionality (oneSteppedSpec 2 Nat) ∧
    (∀ n k, Compositionality (saTaggedSpec n k)) ∧
    ¬ ContentNeutrality (saTaggedSpec 3 2) :=
  ⟨fun n M => ⟨sendToAll_compositional n M, sendToAll_contentNeutral n M⟩,
    fun n k M => ⟨kbo_compositional n k M, kbo_contentNeutral n k M⟩,
    fun n M => ⟨totalOrder_compositional n M, totalOrder_contentNeutral n M⟩,
    oneStepped_contentNeutral, oneStepped_not_compositional,
    saTagged_compositional, saTagged_not_contentNeutral⟩

/-- `k`-BO Broadcast with `k = 1` admits exactly the executions of Total Order Broadcast. -/
theorem kbo_one_eq_totalOrder_admissible (n : Nat) (M : Type) :
    (kboSpec n 1 M).Admissible = (totalOrderSpec n M).Admissible :=
  funext fun β => propext (kbo_one_iff_totalOrder n M β)

end Symmetry

/-! ## Section 2: Lemma 14, Lemma 15, and Theorem 16 -/

section MainImpossibility

/-- **Theorem 16 (paper title).** For `1 < k < n`, no symmetric broadcast abstraction is
computationally equivalent to `k`-set agreement in `CAMP_n`. -/
theorem no_symmetric_broadcast_characterizes_kSA {n k : Nat} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    ¬ ∃ Spec : BroadcastSpec n BMsg, IsSymmetricBroadcast Spec ∧ EquivalentBroadcastKSA n k Spec :=
  fun ⟨Spec, ⟨hcomp, hcn⟩, heq⟩ =>
    theorem16_no_symmetric_broadcast_char_kSA hk hkn Spec hcomp hcn heq

/-- **Theorem 16 (mixed form, paper title).** For `1 < k < n`, no symmetric broadcast abstraction
is both implementable in `CAMP_n[k-SA]` and strong enough to strictly solve `k`-set agreement. -/
theorem no_symmetric_broadcast_characterizes_kSA_mixed {n k : Nat} (hk : 2 ≤ k)
    (hkn : k + 1 ≤ n) :
    ¬ ∃ Spec : BroadcastSpec n BMsg, IsSymmetricBroadcast Spec ∧
      EquivalentBroadcastKSAMixed n k Spec :=
  fun ⟨Spec, ⟨hcomp, hcn⟩, heq⟩ =>
    theorem16_no_symmetric_broadcast_char_kSA_mixed hk hkn Spec hcomp hcn heq

/-- **Main impossibility bundle.** For `1 < k < n`:
1. (Lemma 14) every broadcast abstraction implementable in `CAMP_n[k-SA]` admits `(k + 1)`-prefix
   `N`-solo executions for every `N`;
2. (Lemma 15) every symmetric abstraction admitting solo lockstep traces over which some algorithm
   strictly solves `k`-SA has a bound `N ≥ 1` beyond which it admits no all-faulty lockstep
   `(k + 1)`-prefix `N`-solo trace;
3. (Theorem 16) no symmetric abstraction is equivalent to `k`-SA, in either form. -/
theorem gaymp24_main_impossibility {n k : Nat} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    (∀ (Spec : BroadcastSpec n BMsg) (B : BImpl n), ImplementsBroadcast (k := k) Spec B →
      ∀ N, AdmitsPrefixNSolo Spec (k + 1) N) ∧
    (∀ Spec : BroadcastSpec n BMsg, IsSymmetricBroadcast Spec → AdmitsSoloLockstep Spec →
      ∀ A : KSAImpl n, SolvesKSAStrict (k := k) Spec A →
        ∃ N, 1 ≤ N ∧ ∀ β : BTrace n BMsg, Spec.Admissible β → β.correct = (fun _ => False) →
          LockstepSelfDelivered β → ¬ IsPrefixNSoloTrace β (k + 1) N) ∧
    (∀ Spec : BroadcastSpec n BMsg, IsSymmetricBroadcast Spec →
      ¬ EquivalentBroadcastKSA n k Spec ∧ ¬ EquivalentBroadcastKSAMixed n k Spec) :=
  ⟨fun Spec B himpl N => admitsPrefixNSolo_of_implementsBroadcast hkn hk N Spec B himpl,
    fun _ ⟨hcomp, hcn⟩ hsl _ hA => lemma15_trunc_contradiction hkn hcomp hcn hsl hA,
    fun Spec ⟨hcomp, hcn⟩ =>
      ⟨theorem16_no_symmetric_broadcast_char_kSA hk hkn Spec hcomp hcn,
        theorem16_no_symmetric_broadcast_char_kSA_mixed hk hkn Spec hcomp hcn⟩⟩

/-- **Lemma 14 on `k + 1` processes.** For `2 ≤ k`, every broadcast abstraction on `k + 1`
processes implementable in `CAMP_{k+1}[k-SA]` admits `N`-solo executions for every `N`. -/
theorem lemma14_full_system {k : Nat} (hk : 2 ≤ k) (Spec : BroadcastSpec (k + 1) BMsg)
    (B : BImpl (k + 1)) (himpl : ImplementsBroadcast (k := k) Spec B) (N : Nat) :
    AdmitsNSolo Spec N :=
  admitsNSolo_of_implementsBroadcast hk N Spec B himpl

/-- **Lemma 15 for crash-closed abstractions.** A symmetric, crash-closed abstraction admitting
solo lockstep traces over which some algorithm strictly solves `k`-SA admits no synchronous
`(k + 1)`-prefix `N`-solo execution, for some `N ≥ 1`. -/
theorem lemma15_crashClosed {n k : Nat} (hkn : k + 1 ≤ n) {Spec : BroadcastSpec n BMsg}
    (hsym : IsSymmetricBroadcast Spec) (hsl : AdmitsSoloLockstep Spec)
    (hcc : ∀ β, Spec.Admissible β → Spec.Admissible { β with correct := fun _ => False })
    {A : KSAImpl n} (hA : SolvesKSAStrict (k := k) Spec A) :
    ∃ N, 1 ≤ N ∧ ¬ AdmitsSyncPrefixNSolo Spec (k + 1) N :=
  not_admitsSyncPrefixNSolo_of_solvesKSA_crashClosed hkn hsym.1 hsym.2 hsl hcc hA

end MainImpossibility

/-! ## Section 3: Tightness at `k = n` and `k = 1` -/

section Endpoints

/-- **Endpoints.**
1. (`k = n`) Send-To-All Broadcast is strictly equivalent to `n`-set agreement, so the bound
   `k < n` of Theorem 16 is tight;
2. Send-To-All Broadcast strictly solves no `k`-set agreement with `k < n`, in particular no
   consensus for `n ≥ 2`;
3. (`k = 1`) Total Order Broadcast strictly solves consensus via `kboToKSAImpl`. -/
theorem gaymp24_endpoints (n : Nat) :
    EquivalentBroadcastKSAStrict n n (sendToAllSpec n BMsg) ∧
    (∀ k, k + 1 ≤ n → ¬ ∃ A : KSAImpl n, SolvesKSAStrict (k := k) (sendToAllSpec n BMsg) A) ∧
    (2 ≤ n → ¬ ∃ A : KSAImpl n, SolvesKSAStrict (k := 1) (sendToAllSpec n BMsg) A) ∧
    SolvesKSAStrict (k := 1) (totalOrderSpec n BMsg) (kboToKSAImpl n) :=
  ⟨sendToAll_characterizes_nSA_strict n, fun _ hkn => no_sendToAll_solves_kSA hkn,
    no_sendToAll_solves_one_sa, totalOrder_solves_consensus n⟩

/-- The symmetric abstraction Send-To-All witnesses that Theorem 16 fails at `k = n`. -/
theorem symmetric_strict_characterization_at_n (n : Nat) :
    ∃ Spec : BroadcastSpec n BMsg, IsSymmetricBroadcast Spec ∧
      EquivalentBroadcastKSAStrict n n Spec :=
  ⟨sendToAllSpec n BMsg, ⟨sendToAll_compositional n BMsg, sendToAll_contentNeutral n BMsg⟩,
    sendToAll_characterizes_nSA_strict n⟩

end Endpoints

/-! ## Section 4: Corollary 17 (`k`-BO Broadcast) -/

section Corollary17

/-- **Corollary 17 bundle.** `k`-BO Broadcast strictly solves `k`-set agreement for every `k` and
admits solo lockstep traces for `1 ≤ k`; for `1 < k < n` it is not equivalent to `k`-set
agreement (in either form) and cannot be implemented in `CAMP_n[k-SA]`. -/
theorem gaymp24_corollary17 {n k : Nat} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    SolvesKSAStrict (k := k) (kboSpec n k BMsg) (kboToKSAImpl n) ∧
    AdmitsSoloLockstep (kboSpec n k BMsg) ∧
    ¬ EquivalentBroadcastKSA n k (kboSpec n k BMsg) ∧
    ¬ EquivalentBroadcastKSAMixed n k (kboSpec n k BMsg) ∧
    ¬ ∃ B : BImpl n, ImplementsBroadcast (k := k) (kboSpec n k BMsg) B :=
  ⟨kbo_solves_kSA_strict n k, kboSpec_admitsSoloLockstep (by omega),
    corollary17_kbo_not_equivalent hk hkn, corollary17_kbo_not_equivalent_mixed hk hkn,
    kbo_no_bimpl hk hkn⟩

/-- The `k`-BO hierarchy is upward closed in solvability: `kboToKSAImpl` strictly solves
`j`-set agreement over `kboSpec n k` for every `j ≥ k`. -/
theorem kbo_solves_weaker_kSA {n k j : Nat} (hkj : k ≤ j) :
    SolvesKSAStrict (k := j) (kboSpec n k BMsg) (kboToKSAImpl n) := by
  obtain ⟨hcs, hrun⟩ := kbo_solves_kSA_strict n k
  refine ⟨hcs, fun ρ hρ => ?_⟩
  obtain ⟨hval, hagr, hterm⟩ := hrun ρ hρ
  exact ⟨hval, fun ksa l hnd hl => Nat.le_trans (hagr ksa l hnd hl) hkj, hterm⟩

end Corollary17

/-! ## Section 5: Model Sanity -/

section ModelSanity

/-- **Model sanity bundle.**
1. Strict and weak `k`-SA semantics differ (`trivialNSAImpl 1` at `n = 1`);
2. naive point-to-point elimination `elimP2P` loses termination with a faulty sender, although it
   always yields a point-to-point-free algorithm;
3. strict Send-To-All runs are non-vacuous;
4. the synchronous-broadcast wrapper `syncWrap` preserves strict `k`-SA solutions whenever the
   abstraction admits the corresponding retiming. -/
theorem gaymp24_model_sanity :
    (SolvesKSAStrict (k := 1) (sendToAllSpec 1 BMsg) (trivialNSAImpl 1) ∧
      ¬ SolvesKSA (k := 1) (sendToAllSpec 1 BMsg) (trivialNSAImpl 1)) ∧
    (SolvesKSAStrict (k := 2) (sendToAllSpec 2 BMsg) p2pTestImpl ∧
      ¬ SolvesKSAStrict (k := 2) (sendToAllSpec 2 BMsg) (elimP2P p2pTestImpl)) ∧
    (∀ {n : Nat} (A : KSAImpl n), (elimP2P A).P2PFree) ∧
    (∀ k, AdmissibleBImplStrictRun (k := k) (sendToAllBImpl 1) sendToAllWitnessTrace1 ∧
      (sendToAllSpec 1 BMsg).Admissible (extractBTrace sendToAllWitnessTrace1)) ∧
    (∀ {n k : Nat} {Spec : BroadcastSpec n BMsg} {A : KSAImpl n} (deliverFirst : Bool),
      (deliverFirst = true →
        ∀ β, Spec.Admissible β → LockstepSelfDelivered β → Spec.Admissible (retimeSyncTrace β)) →
      SolvesKSAStrict (k := k) Spec A → SolvesKSAStrict (k := k) Spec (syncWrap deliverFirst A)) :=
  ⟨p2_ksa_strict_vs_weak, p2_elimP2P_faulty_sender_counterexample, elimP2P_p2pFree,
    fun k => ⟨(p2_2_sendToAll_strict_nonVacuous k).1, (p2_2_sendToAll_strict_nonVacuous k).2.1⟩,
    fun deliverFirst hsync hA => syncWrap_solvesKSAStrict deliverFirst hsync hA⟩

end ModelSanity

/-! ## Section 6: Concrete Instances at `n = 3` -/

section Instances

/-- **Instances at `n = 3`.** No symmetric abstraction is equivalent to `2`-set agreement on
`3` processes; `2`-BO Broadcast strictly solves `2`-set agreement but is not equivalent to it;
Send-To-All strictly solves neither consensus nor `2`-set agreement but is strictly equivalent to
`3`-set agreement; Total Order Broadcast strictly solves consensus. -/
theorem gaymp24_instances_n3 :
    (¬ ∃ Spec : BroadcastSpec 3 BMsg, IsSymmetricBroadcast Spec ∧
      EquivalentBroadcastKSA 3 2 Spec) ∧
    SolvesKSAStrict (k := 2) (kboSpec 3 2 BMsg) (kboToKSAImpl 3) ∧
    ¬ EquivalentBroadcastKSA 3 2 (kboSpec 3 2 BMsg) ∧
    (¬ ∃ A : KSAImpl 3, SolvesKSAStrict (k := 1) (sendToAllSpec 3 BMsg) A) ∧
    (¬ ∃ A : KSAImpl 3, SolvesKSAStrict (k := 2) (sendToAllSpec 3 BMsg) A) ∧
    EquivalentBroadcastKSAStrict 3 3 (sendToAllSpec 3 BMsg) ∧
    SolvesKSAStrict (k := 1) (totalOrderSpec 3 BMsg) (kboToKSAImpl 3) :=
  ⟨no_symmetric_broadcast_characterizes_kSA (by decide) (by decide), kbo_solves_kSA_strict 3 2,
    corollary17_kbo_not_equivalent (by decide) (by decide), no_sendToAll_solves_kSA (by decide),
    no_sendToAll_solves_kSA (by decide), sendToAll_characterizes_nSA_strict 3,
    totalOrder_solves_consensus 3⟩

end Instances

end PNP.GayMP24SymBcastAtlas
