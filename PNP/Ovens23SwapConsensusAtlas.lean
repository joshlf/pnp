/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ovens23SwapModelCore
import PNP.Ovens23SetAgreementAlgAndLBTheorem
import PNP.Ovens23ReadableSwapBoundsTheorem
import PNP.Ovens22ScannableSpaceCore
import PNP.ChenWei16RegisterModelCore
import PNP.AspnesHT18AbortableLockCore
import PNP.FLP85AsyncConsensusCore
import PNP.EGWZ19SignalDetectionCore

/-!
# The Space Complexity of Consensus from Swap — Unified Atlas (Ovens 2023)

Top-level synthesis module (zero direct `Mathlib` imports) unifying the upper bounds, lower bounds,
executable concrete witnesses, proof-repair / boundary bundles, and five-anchor cross-model bridges
for:
- Sean Ovens, *"The Space Complexity of Consensus from Swap"*, `arXiv:2305.06507v2` (Aug 2023) /
  *PODC 2022* (`https://doi.org/10.1145/3519270.3538420`) / *DISC 2023* Brief Announcement
  (`https://doi.org/10.4230/LIPIcs.DISC.2023.46`) / *Journal of the ACM* 2024
  (`https://doi.org/10.1145/3631390`).

## Contents

1. **Concrete Executable `Algorithm 1` Witnesses:**
   Kernel-verified (`rfl` / `decide`) executions of `Algorithm 1` for `(n = 2, k = 1, m = 2)`
   binary consensus (1 swap object, solo and interleaved schedules), `(n = 3, k = 2, m = 3)`
   2-set agreement (1 swap object), and `(n = 3, k = 1, m = 2)` binary consensus (2 swap objects),
   plus the `m = 1` `Observation 4` counterexample.
2. **Unified Space Complexity Theorem (`Ovens23ScopeRecord`, `ovens23_unified_atlas_theorem`):**
   - `Algorithm 1` (`1 ≤ k < n`, `2 ≤ m`): `n - k` swap objects, obstruction-free `k`-set
     agreement, solo step bound `≤ 8 * (n - k)`, allocate-on-use space `≤ n - k` (plus `0`-object
     `trivialZeroSwapAlgo` when `n ≤ k`).
   - `Theorem 10` & `Corollary 11`: `ceilDiv n k - 1 ≤ numObj` for nondeterministic
     solo-terminating `k`-set agreement from swap objects (and nontrivial-only historyless objects
     via inline simulation), tightening to exact `n - 1` at `k = 1`.
   - `Theorem 18` & `Corollary 19`: `n - 2 ≤ numObj` for obstruction-free binary consensus from
     readable binary swap objects and binary historyless objects (inline simulation).
   - `Theorem 22` & `Corollary 23`: `n - 2 ≤ (3 * b + 1) * numObj` and
     `ceilDiv (n - 2) (3 * b + 1) ≤ numObj` for obstruction-free binary consensus from
     bounded-domain (`2 ≤ b`) readable swap objects and historyless objects (inline simulation).
3. **Consolidated Boundary & Repair Bundle (`ovens23_repairs_e1_to_e5_witnessed`):**
   Packages formal witnesses for all five boundary/proof-repair items (`m = 1` guard, atomic
   decision bundling in `Lemma 6`, repaired `(Q ∪ P_i)`-only scope and `1 ≤ r` in `Lemma 14`,
   explicit Case 2 `Y_i`-modification split in `Lemma 16`, and `b = 1` impossibility for `n ≥ 2`).
4. **Five-Anchor Cross-Model Compatibility Bridge (`ovens23_five_anchor_bridges`):**
   Connects the swap and readable-swap hierarchy to `Ovens22ScannableSpaceCore`,
   `ChenWei16RegisterModelCore`, `AspnesHT18AbortableLockCore`, `FLP85AsyncConsensusCore`, and
   `EGWZ19SignalDetectionCore`.
-/

set_option autoImplicit false

namespace PNP.Ovens23SwapConsensusAtlas

open PNP.Ovens23SwapModelCore
open PNP.Ovens23SetAgreementAlgAndLBTheorem
open PNP.Ovens23ReadableSwapBoundsTheorem
open PNP.Ovens22ScannableSpaceCore
open PNP.ChenWei16RegisterModelCore
open PNP.AspnesHT18AbortableLockCore
open PNP.FLP85AsyncConsensusCore
open PNP.EGWZ19SignalDetectionCore

/-! ## Section 1: Concrete Executable `Algorithm 1` Witnesses -/

section ConcreteWitnesses

/-- Concrete `(n = 2, k = 1, m = 2)` binary consensus algorithm from `1` swap object. -/
def alg1Binary2 :
    DetAlgo 2 (2 - 1) (alg1Objs 2 1 2) (Fin 2) (Fin 2) :=
  alg1DetAlgo (n := 2) (k := 1) (m := 2) (by decide) (by decide)

/-- In `alg1Binary2`, process `0` with input `0` solo-decides `0` in `4` swap steps, and process
`1` with input `1` solo-decides `1` in `4` swap steps (both strictly within the `8 * (2 - 1) = 8`
solo step bound). -/
theorem alg1_witness_n2_k1_m2 :
    let inp : Fin 2 → Fin 2 := fun p => p
    let Csolo0 := alg1Binary2.exec (alg1Binary2.initConfig inp) [0, 0, 0, 0]
    let Csolo1 := alg1Binary2.exec (alg1Binary2.initConfig inp) [1, 1, 1, 1]
    alg1Binary2.decided (Csolo0.procState 0) = some 0 ∧
    alg1Binary2.decided (Csolo1.procState 1) = some 1 := by
  decide

/-- Concrete `(n = 3, k = 2, m = 3)` 2-set agreement algorithm from `1` swap object. -/
def alg1SetAgree32 :
    DetAlgo 3 (3 - 2) (alg1Objs 3 2 3) (Fin 3) (Fin 3) :=
  alg1DetAlgo (n := 3) (k := 2) (m := 3) (by decide) (by decide)

/-- In `alg1SetAgree32`, process `0` solo-decides its input `0` in `4` swap steps, and process `2`
solo-decides its input `2` in `4` swap steps. -/
theorem alg1_witness_n3_k2_m3 :
    let inp : Fin 3 → Fin 3 := fun p => p
    let C0 := alg1SetAgree32.exec (alg1SetAgree32.initConfig inp) [0, 0, 0, 0]
    let C2 := alg1SetAgree32.exec (alg1SetAgree32.initConfig inp) [2, 2, 2, 2]
    alg1SetAgree32.decided (C0.procState 0) = some 0 ∧
    alg1SetAgree32.decided (C2.procState 2) = some 2 := by
  decide

/-- Concrete `(n = 3, k = 1, m = 2)` binary consensus algorithm from `2` swap objects. -/
def alg1Binary3 :
    DetAlgo 3 (3 - 1) (alg1Objs 3 1 2) (Fin 2) (Fin 2) :=
  alg1DetAlgo (n := 3) (k := 1) (m := 2) (by decide) (by decide)

/-- In `alg1Binary3` (`2` swap objects), after `4` solo swap steps (`2` passes over `B_0, B_1`),
process `0` completes its first lap and advances its lap counter `U 0` from `1` to `2` at
`idx = 0, conflict = false`. -/
theorem alg1_witness_n3_k1_m2 :
    let inp : Fin 3 → Fin 2 := fun p => if p.val = 0 then 0 else 1
    let C4 := alg1Binary3.exec (alg1Binary3.initConfig inp) [0, 0, 0, 0]
    (C4.procState 0).U 0 = 2 ∧
    (C4.procState 0).idx.val = 0 ∧
    (C4.procState 0).conflict = false := by
  decide

/-- Numeric sanity check of the `Theorem 10` (`ceilDiv n k - 1`) and `Theorem 22`
(`ceilDiv (n - 2) (3 * b + 1)`) space bounds at small parameters. -/
theorem ovens23_small_numeric_bounds :
    ceilDiv 6 2 - 1 = 2 ∧
    ceilDiv 7 3 - 1 = 2 ∧
    ceilDiv (10 - 2) (3 * 2 + 1) = 2 ∧
    ceilDiv (10 - 2) (3 * 3 + 1) = 1 := by
  decide

end ConcreteWitnesses

/-! ## Section 2: Unified Scope Record & Master Synthesis Theorem -/

section MasterSynthesis

/-- Guarded parameter bundle for Ovens (2023):
- `n` processes with `1 ≤ k < n` (so `2 ≤ n`),
- `m ≥ 2` input values for `Algorithm 1`,
- `b ≥ 2` domain bound for `Theorem 22` / `Corollary 23`. -/
structure Ovens23ScopeRecord (n k m b : ℕ) where
  -- Set-agreement parameter guard (`1 ≤ k`).
  hk : 1 ≤ k
  -- Non-trivial process count (`k < n`, hence `2 ≤ n`).
  hkn : k < n
  -- Non-trivial input domain (`2 ≤ m`, matching `Observation 4`).
  hm2 : 2 ≤ m
  -- Non-trivial bounded-object domain (`2 ≤ b`, separating from `b = 1` impossibility).
  hb2 : 2 ≤ b

/-- Extract `2 ≤ n` from `Ovens23ScopeRecord`. -/
theorem Ovens23ScopeRecord.hn2 {n k m b : ℕ} (S : Ovens23ScopeRecord n k m b) : 2 ≤ n :=
  Nat.succ_le_of_lt (Nat.lt_of_le_of_lt S.hk S.hkn)

/-- **Unified Ovens (2023) Space Complexity of Consensus from Swap Theorem:**
Under a valid `Ovens23ScopeRecord n k m b`:
1. **Upper Bound (`Algorithm 1`, Section 3):** `alg1DetAlgo` solves obstruction-free `m`-valued
   `k`-set agreement using `n - k` swap-only objects (allocate-on-use space `≤ n - k`), with every
   process terminating solo in at most `8 * (n - k)` steps.
2. **Swap `k`-Set Agreement Lower Bound (`Theorem 10` & `Corollary 11`, Section 4):** Every
   nondeterministic solo-terminating (hence every obstruction-free) `n`-process `(k + 1)`-valued
   `k`-set agreement algorithm from swap objects — or from nontrivial-only historyless objects via
   inline simulation — requires at least `ceilDiv n k - 1` objects (tight `n - 1` at `k = 1`).
3. **Readable Binary Swap Lower Bound (`Theorem 18` & `Corollary 19`, Section 5.1):** Every
   `n`-process obstruction-free binary consensus algorithm from readable binary swap objects or
   binary historyless objects requires at least `n - 2` objects.
4. **Readable Bounded-Domain Swap Lower Bound (`Theorem 22` & `Corollary 23`, Section 5.2):** Every
   `n`-process obstruction-free binary consensus algorithm from readable swap objects or historyless
   objects of domain size `≤ b` requires `n - 2 ≤ (3 * b + 1) * numObj` and at least
   `ceilDiv (n - 2) (3 * b + 1)` objects. -/
theorem ovens23_unified_atlas_theorem {n k m b : ℕ} (S : Ovens23ScopeRecord n k m b) :
    -- (1) Algorithm 1 upper bound (`n - k` swap objects, `≤ 8 * (n - k)` solo steps)
    ((alg1DetAlgo S.hkn (Nat.le_of_succ_le S.hm2)).SolvesOFKSetAgreement k ∧
      (∀ (C : DetConfig (alg1DetAlgo S.hkn (Nat.le_of_succ_le S.hm2))) (p : Fin n),
        ∃ t ≤ 8 * (n - k),
          (((alg1DetAlgo S.hkn (Nat.le_of_succ_le S.hm2)).exec C
            (List.replicate t p)).procState p).decided.isSome) ∧
      (∀ (C : DetConfig (alg1DetAlgo S.hkn (Nat.le_of_succ_le S.hm2))) (α : List (Fin n)),
        allocateOnUseSpace
          ((alg1DetAlgo S.hkn (Nat.le_of_succ_le S.hm2)).execSharedSteps
            (fun _ _ => .update) C α) ≤ n - k)) ∧
    -- (2) Theorem 10 & nontrivial-only historyless `k`-set agreement lower bound
    ((∀ {numObj : ℕ} {SwapDom : Type} {initObj : Fin numObj → SwapDom}
        (A : SwapNondetAlgo n numObj SwapDom (Fin (k + 1)) initObj),
        A.SolvesKSetAgreement k → ceilDiv n k - 1 ≤ numObj) ∧
      (∀ {numObj : ℕ} {Dom : Type} (hObj : Fin numObj → HistorylessSpec Dom)
        (_hnt : ∀ o, (hObj o).NontrivialOnly)
        (A : NondetAlgo n numObj (fun o => (hObj o).toObjSpec) (Fin (k + 1)) (Fin (k + 1))),
        A.SolvesKSetAgreement k → ceilDiv n k - 1 ≤ numObj) ∧
      (∀ {numObj : ℕ} {SwapDom : Type} {initObj : Fin numObj → SwapDom}
        (A : SwapNondetAlgo n numObj SwapDom (Fin 2) initObj),
        A.SolvesKSetAgreement 1 → n - 1 ≤ numObj)) ∧
    -- (3) Theorem 18 & Corollary 19 (readable binary swap & binary historyless)
    ((∀ {numObj : ℕ} {initObj : Fin numObj → Bool}
        (R : ReadableSwapAlgo n numObj Bool initObj),
        R.SolvesOFBinaryConsensus → n - 2 ≤ numObj) ∧
      (∀ {numObj : ℕ} (hObj : Fin numObj → HistorylessSpec Bool)
        (A : DetAlgo n numObj (fun o => (hObj o).toObjSpec) Bool Bool),
        A.SolvesOFBinaryConsensus → n - 2 ≤ numObj)) ∧
    -- (4) Theorem 22 & Corollary 23 (bounded-domain `≤ b` readable swap & historyless)
    ((∀ {numObj : ℕ} {Dom : Type} [Fintype Dom] [DecidableEq Dom]
        (_hDom : Fintype.card Dom ≤ b) {initObj : Fin numObj → Dom}
        (R : ReadableSwapAlgo n numObj Dom initObj),
        R.SolvesOFBinaryConsensus →
          n - 2 ≤ (3 * b + 1) * numObj ∧ ceilDiv (n - 2) (3 * b + 1) ≤ numObj) ∧
      (∀ {numObj : ℕ} {Dom : Type} [Fintype Dom] [DecidableEq Dom]
        (_hDom : Fintype.card Dom ≤ b) (hObj : Fin numObj → HistorylessSpec Dom)
        (A : DetAlgo n numObj (fun o => (hObj o).toObjSpec) Bool Bool),
        A.SolvesOFBinaryConsensus →
          n - 2 ≤ (3 * b + 1) * numObj ∧ ceilDiv (n - 2) (3 * b + 1) ≤ numObj)) := by
  have hn2 := S.hn2
  refine ⟨alg1_solves_k_set_agreement S.hk S.hkn S.hm2, ?_, ?_, ?_⟩
  · exact ⟨fun A hsol => theorem10_swap_k_set_agreement_lb S.hk S.hkn A hsol,
      fun hObj hnt A hsol => corollary_nontrivial_historyless_k_set_agreement_lb
        S.hk S.hkn hObj hnt A hsol,
      fun A hsol => theorem10_swap_consensus_tight_lb hn2 A hsol⟩
  · exact ⟨fun R hsol => theorem18_readable_binary_swap_lb hn2 R hsol,
      fun hObj A hsol => corollary19_of_binary_historyless_lb hn2 hObj A hsol⟩
  · refine ⟨?_, ?_⟩
    · intro _ _ _ _ hDom _ R hsol
      exact theorem22_readable_bounded_swap_lb hn2 S.hb2 hDom R hsol
    · intro _ _ _ _ hDom hObj A hsol
      exact corollary23_of_bounded_historyless_lb hn2 S.hb2 hDom hObj A hsol

end MasterSynthesis

/-! ## Section 3: Consolidated Boundary & Proof-Repair Bundle (`E1–E5`) -/

section RepairsBundle

/-- **Consolidated Edge-Case and Proof-Repair Witness Bundle:**
Certifies all five boundary conditions and repaired proof steps in Ovens (2023):
1. **`Observation 4` `m = 1` boundary (`E1`):** At `m = 1`, `Algorithm 1` decides with lap counter
   `U 0 = 1 < 2` (so `2 ≤ m` is necessary and sufficient for `observation4_decide_ge_two`).
2. **`Lemma 6` atomic decision bundling (`E2`):** `alg1_decide_step_of_decided` pins each decision
   to the exact `B_{n-k}` swap step so every earlier decider is already decided strictly prior to
   subsequent deciding configurations, supporting `lemma6_alg1_k_agreement`.
3. **`Lemma 14` `(Q ∪ P_i)`-only scope & `1 ≤ r` guard (`E3`):** `lemma14_solo_steps_pos`
   establishes `1 ≤ r` from `Q`-bivalence and `lemma14_critical_prefix` restricts all prefixes
   strictly to `(Q ∪ P_i)`-only executions.
4. **`Lemma 16` Case 2 explicit `Y_i`-modification split (`E4`):** `observation15_contrapositive`
   closes the unmodified-`Y_i` subcase inside `lemma16_binary_induction`.
5. **Domain-1 impossibility (`E5`):** For every `n ≥ 2` and arbitrary `numObj`, binary consensus is
   impossible over `Fin 1` readable swap or arbitrary subsingleton objects (both obstruction-free
   and nondeterministic solo-terminating). -/
theorem ovens23_repairs_e1_to_e5_witnessed {n : ℕ} (hn2 : 2 ≤ n) :
    -- (E1) `m = 1` concrete counterexample to `U[x] ≥ 2` at decision
    (let A := alg1DetAlgo (n := 2) (k := 1) (m := 1) (by decide) (by decide)
     let C2 := A.exec (A.initConfig (fun _ => ⟨0, by decide⟩))
       [⟨0, by decide⟩, ⟨0, by decide⟩]
     (C2.procState ⟨0, by decide⟩).decided = some ⟨0, by decide⟩ ∧
     (C2.procState ⟨0, by decide⟩).U ⟨0, by decide⟩ = 1) ∧
    -- (E2) `Lemma 6` `k`-agreement for all `1 ≤ k < n`, `2 ≤ m`
    (∀ {k m : ℕ} (_hk : 1 ≤ k) (hkn : k < n) (hm2 : 2 ≤ m),
      (alg1DetAlgo hkn (Nat.le_of_succ_le hm2)).KAgreement k) ∧
    -- (E3) `Lemma 14` `1 ≤ r` positive solo-step guard from `Q`-bivalence
    (∀ {numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
        (R : ReadableSwapAlgo n numObj Dom initObj)
        (_hsol : R.SolvesOFBinaryConsensus)
        {C C' : DetConfig R} (_hC : R.Reachable C) (_hbiv : BivalentQ R C)
        {p : Fin n} (_hind : C.procState p = C'.procState p)
        {r : ℕ} (_hdec : (R.decided ((R.exec C' (List.replicate r p)).procState p)).isSome),
      1 ≤ r) ∧
    -- (E4) `Observation 15` contrapositive backing `Lemma 16` Case 2
    (∀ {numObj : ℕ} {Dom : Type} {initObj : Fin numObj → Dom}
        (R : ReadableSwapAlgo n numObj Dom initObj)
        {C : DetConfig R} {S : Finset (Fin n)} {B : Finset (Fin numObj)}
        (_hcov : Covers R C S B) {β : List (Fin n)} (_hβ : IsBlockSwap S β)
        (_huni : IsUnivalentQ R C) (_hunch : ∀ o ∈ B, C.objVal o = (R.exec C β).objVal o),
      IsUnivalentQ R (R.exec C β)) ∧
    -- (E5) Domain-1 (`Fin 1` / `Subsingleton`) binary consensus impossibility for any `numObj`
    ((∀ {numObj : ℕ} {initObj : Fin numObj → Fin 1}
        (R : ReadableSwapAlgo n numObj (Fin 1) initObj),
        ¬ R.SolvesOFBinaryConsensus) ∧
      (∀ {numObj : ℕ} {obj : Fin numObj → ObjSpec}
        (_hsub : ∀ o : Fin numObj, Subsingleton (obj o).Dom)
        (A : NondetAlgo n numObj obj Bool Bool),
        ¬ A.SolvesKSetAgreement 1)) := by
  refine ⟨erratum_E1_m1_obs4_counterexample, ?_, ?_, ?_, ?_⟩
  · intro _ _ hk hkn hm2
    exact lemma6_alg1_k_agreement hk hkn hm2
  · intro _ _ _ R hsol _ _ hC hbiv _ hind _ hdec
    exact lemma14_solo_steps_pos R hsol hC hbiv hind hdec
  · intro _ _ _ R _ _ _ hcov _ hβ huni hunch
    exact observation15_contrapositive R hcov hβ huni hunch
  · exact ⟨fun R hsol => erratum_E5_fin1_readable_swap_impossible hn2 R hsol,
      fun hsub A hsol => erratum_E5_nondet_domain_one_impossibility hn2 hsub A hsol⟩

end RepairsBundle

/-! ## Section 4: Five-Anchor Cross-Model Compatibility Bridge -/

section FiveAnchorBridges

/-- **Five-Anchor Compatibility Theorem:**
Certifies formal interoperability between the Ovens (2023) swap consensus framework and all five
shared-memory / consensus anchor modules:
1. `Ovens22ScannableSpaceCore`: `readableSwapBaseObj` and `binaryReadableSwapBaseObj` have exact
   `Fintype.card` equal to `b` and `2` respectively.
2. `ChenWei16RegisterModelCore`: exact pure-`ℕ` `ceilDiv` identities powering `Theorem 10`.
3. `AspnesHT18AbortableLockCore`: every execution of any `DetAlgo` over `numObj` objects has
   `allocateOnUseSpace ≤ numObj`.
4. `FLP85AsyncConsensusCore`: `writeOnceOpt` on `Option Bool` agrees identically with `writeOnce`.
5. `EGWZ19SignalDetectionCore`: `ProcOnly` and `List.count` agree identically with `OnlyFrom` and
   `countSteps` under `finSuccEquivProc`. -/
theorem ovens23_five_anchor_bridges :
    -- (1) `Ovens22ScannableSpaceCore.BaseObj` cardinalities
    ((∀ (b : ℕ) (init : Fin b), Fintype.card (readableSwapBaseObj b init).Dom = b) ∧
      (∀ (init : Bool), Fintype.card (binaryReadableSwapBaseObj init).Dom = 2)) ∧
    -- (2) `ChenWei16RegisterModelCore.ceilDiv` identities for `Theorem 10`
    ((∀ {n k : ℕ}, 2 ≤ k → ceilDiv (ceilDiv (n * (k - 1)) k) (k - 1) = ceilDiv n k) ∧
      (∀ {n k : ℕ}, 1 ≤ k → ceilDiv n k - 1 ≤ n - ceilDiv (n * (k - 1)) k)) ∧
    -- (3) `AspnesHT18AbortableLockCore.allocateOnUseSpace` bound
    (∀ {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
        (A : DetAlgo n numObj obj InVal OutVal)
        (kindOf : (o : Fin numObj) → (obj o).Op → OpKind)
        (C : DetConfig A) (α : List (Fin n)),
      allocateOnUseSpace (A.execSharedSteps kindOf C α) ≤ numObj) ∧
    -- (4) `FLP85AsyncConsensusCore.writeOnce` identity
    (∀ (old proposed : Option Bool), writeOnceOpt old proposed = writeOnce old proposed) ∧
    -- (5) `EGWZ19SignalDetectionCore.OnlyFrom` & `countSteps` bridges
    ((∀ {n : ℕ} (P : Fin (n + 1) → Prop) (α : List (Fin (n + 1))),
        ProcOnly P α ↔
          OnlyFrom (fun q => P ((finSuccEquivProc n).symm q))
            (α.map (finSuccEquivProc n))) ∧
      (∀ {n : ℕ} (p : Fin (n + 1)) (α : List (Fin (n + 1))),
        α.count p = countSteps (finSuccEquivProc n p) (α.map (finSuccEquivProc n)))) :=
  ⟨⟨card_readableSwapBaseObj, card_binaryReadableSwapBaseObj⟩,
   ⟨fun hk2 => ceilDiv_ceilDiv_mul_pred_eq hk2,
    fun hk => ceilDiv_sub_one_le_sub_ceilDiv_mul_pred hk⟩,
   fun A kindOf C α => A.allocateOnUseSpace_exec_le kindOf C α,
   writeOnceOpt_bool_eq_flp85,
   ⟨procOnly_iff_egwz_onlyFrom, count_eq_egwz_countSteps⟩⟩

end FiveAnchorBridges

end PNP.Ovens23SwapConsensusAtlas
