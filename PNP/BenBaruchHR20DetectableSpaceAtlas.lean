/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BenBaruchHR20RecoverableModelCore
import PNP.BenBaruchHR20DetectableRWTheorem
import PNP.BenBaruchHR20BoundedDetectableAlgsTheorem
import PNP.BenBaruchHR20SpaceLBTheorem
import PNP.BenBaruchHR20SpaceLBAndAuxStateTheorem
import PNP.BenBaruchHR20MaxRegisterTheorem
import PNP.IRT22AnonElectionModelCore
import PNP.ChenWei16RegisterModelCore
import PNP.Ovens22ScannableSpaceCore
import PNP.AspnesHT18AbortableLockCore

/-!
# Upper and Lower Bounds on the Space Complexity of Detectable Objects — Unified Atlas (BBHR 2020)

Top-level synthesis module (zero direct `Mathlib` imports) unifying the recoverable shared-memory
model, wait-free bounded-space algorithms, space lower bound, auxiliary-state necessity theorem,
doubly-perturbing classification, auxiliary-state-free Max-Register separation, boundary/repair
witnesses, and four-anchor cross-model bridges for:
- Ohad Ben-Baruch, Danny Hendler, and Matan Rusanovsky,
  *"Upper and Lower Bounds on the Space Complexity of Detectable Objects"*,
  `arXiv:2002.11378v1` (Feb 2020) / *PODC 2020* (`https://doi.org/10.1145/3382734.3405725`).

## Contents

1. **Concrete Executable & Numeric Witnesses (`ConcreteWitnesses`):**
   Kernel-verified (`rfl` / `decide`) cardinality and log bounds, sequential step checks across all
   six abstract object families, and solo / interleaved crash-recovery runs of repaired
   `alg1DetectableRW`, `alg2DetectableCAS`, and `alg3MaxReg`.
2. **Master Synthesis (`BenBaruchHR20ScopeRecord`, `benBaruchHR20_unified_atlas_theorem`):**
   - **Algorithm 1 (`alg1DetectableRW`, Section 3 & Lemma 1):** wait-free (`N + 14`),
     `DLinAndDetectable`, `1 + N * (N * 2)` objects, and `allocateOnUseSpace ≤ 1 + N * (N * 2)`.
   - **Algorithm 2 (`alg2DetectableCAS`, Section 4.1 & Lemma 2):** wait-free (`8`),
     `DLinAndDetectable`, `1` CAS object (`|Val| * 2 ^ N` states), and `allocateOnUseSpace ≤ 1`.
   - **Detectable `CAS` Space Lower Bound (`Theorem 1`, Section 4.2):** `2 ^ (N - 1)` pairwise
     non-memory-equivalent crash-free reachable states and `N - 1 ≤ ceilLog2 (Fintype.card Shared)`
     when `1 ≤ N ≤ Fintype.card Val`.
   - **Auxiliary-State Necessity & Classification (`Theorem 2` & `Lemmas 3–8`, Section 5):**
     `auxState_necessary_of_doublyPerturbing` plus positive `DoublyPerturbing` witnesses (`RW`,
     bounded counter `maxVal ≥ 2`, `CAS`, `FAA`, `Queue`) and negative witnesses (`Max-Register`,
     bounded counter `maxVal ≤ 1`).
   - **Algorithm 3 (`alg3MaxReg`, Section 5):** `UsesNoAuxState`, `ObstructionFree`,
     `DLinAndDetectable`, `allocateOnUseSpace ≤ N`, and `∀ B, ¬ BoundedWaitFree (alg3MaxReg 2) B`.
3. **Consolidated Boundary & Repair Bundle (`benBaruchHR20_repairs_witnessed`):**
   Packages formal witnesses covering `[BBHR20-E1]`, `[BBHR20-P2-2]`, `[BBHR20-P2-1]`,
   `[BBHR20-E2]`, `[BBHR20-P2-3]`, `[BBHR20-E4]`, `[BBHR20-E3]`, and `[BBHR20-P2-4]`.
4. **Four-Anchor Cross-Model Compatibility Bridge (`benBaruchHR20_four_anchor_bridges`):**
   Connects the recoverable framework directly to `IRT22AnonElectionModelCore`,
   `ChenWei16RegisterModelCore`, `Ovens22ScannableSpaceCore`, and `AspnesHT18AbortableLockCore`.
-/

set_option autoImplicit false

namespace PNP.BenBaruchHR20DetectableSpaceAtlas

open PNP.BenBaruchHR20RecoverableModelCore
open PNP.BenBaruchHR20DetectableRWTheorem
open PNP.BenBaruchHR20BoundedDetectableAlgsTheorem
open PNP.BenBaruchHR20SpaceLBTheorem
open PNP.BenBaruchHR20SpaceLBAndAuxStateTheorem
open PNP.BenBaruchHR20MaxRegisterTheorem
open PNP.IRT22AnonElectionModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.AspnesHT18AbortableLockCore

/-! ## Section 1: Concrete Executable and Numeric Witnesses -/

section ConcreteWitnesses

/-- Kernel-verified cardinality identities and `ceilLog2` space-lower-bound numerics for
Algorithms 1–3 and `Theorem 1` at small parameters. -/
theorem bbhr20_small_numeric_witnesses :
    Fintype.card (Alg1Obj 2) = 9 ∧
    Fintype.card (Alg1Shared 2 Bool) = 3072 ∧
    Fintype.card Alg2Obj = 1 ∧
    Fintype.card (Alg2Shared 3 Bool) = 16 ∧
    Fintype.card (Fin 4) = 4 ∧
    3 - 1 ≤ ceilLog2 4 ∧
    4 - 1 ≤ ceilLog2 8 ∧
    ceilLog2 8 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fintype_card_alg1Obj 2]
  · rw [fintype_card_alg1Shared 2 Bool, Fintype.card_bool]; decide
  · exact fintype_card_alg2Obj
  · rw [fintype_card_alg2Shared 3 Bool, Fintype.card_bool]; decide
  · rw [fintype_card_alg3Obj 4]
  · exact sub_one_le_ceilLog2_of_pow_le (by decide) (by decide)
  · exact sub_one_le_ceilLog2_of_pow_le (by decide) (by decide)
  · decide

/-- Concrete sequential transition witnesses for `rwAbsObj`, `casAbsObj`, `maxRegAbsObj`,
`boundedCounterAbsObj`, `faaAbsObj`, and `queueAbsObj`. -/
theorem bbhr20_abstract_object_step_witnesses :
    (rwAbsObj ℕ 0).step (0 : ℕ) (.write 5) = ((5 : ℕ), .writeAck) ∧
    (casAbsObj ℕ 0).step (0 : ℕ) (.cas 0 7) = ((7 : ℕ), .casRes true) ∧
    (casAbsObj ℕ 0).step (7 : ℕ) (.cas 0 9) = ((7 : ℕ), .casRes false) ∧
    maxRegAbsObj.step (5 : ℕ) (.writeMax 3) = ((5 : ℕ), .ack) ∧
    maxRegAbsObj.step (5 : ℕ) (.writeMax 9) = ((9 : ℕ), .ack) ∧
    (boundedCounterAbsObj 2).fold (0 : ℕ) [.inc, .inc, .inc] = (2 : ℕ) ∧
    faaAbsObj.step (4 : ℕ) (.faa 3) = ((7 : ℕ), .prevVal 4) ∧
    (queueAbsObj ℕ).fold ([] : List ℕ) [.enq 10, .enq 20, .deq] = ([20] : List ℕ) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- On the exact `N = 1` solo crash-recovery schedule that causes `alg1Published` to fail
(`bug_BBHR20_P2_2_alg1Published_solo_n1`), repaired `alg1DetectableRW 1 ℕ 0` recovers cleanly and
returns `.ok .writeAck`. -/
theorem alg1_repaired_solo_n1_witness :
    let A := alg1DetectableRW 1 ℕ 0
    let p0 : Fin 1 := 0
    let sched : List (SchedEvent 1 (RWOp ℕ) Unit) :=
      [.inv p0 (.write 0) ()] ++ List.replicate 7 (.step p0) ++
      [.crash, .recover p0] ++ List.replicate 9 (.step p0)
    ∃ st, runSched A (initExecState A) sched = some st ∧
      st.cfg.status p0 = .idle ∧
      (st.hist[0]?).bind OpHistEntry.outcome = some (.ok .writeAck) := by
  refine ⟨_, rfl, rfl, rfl⟩

/-- On the `N = 2` concurrent `cas(0, 1)` + `cas(0, 0)` race that breaks `alg2Published`,
repaired `alg2DetectableCAS 2 ℕ 0` completes both operations with `.ok (.casRes true)`. -/
theorem alg2_repaired_noop_race_witness :
    let A := alg2DetectableCAS 2 ℕ 0
    let s1 : List (SchedEvent 2 (CASObjOp ℕ) Unit) :=
      [.inv 0 (.cas 0 1) (), .step 0, .step 0, .step 0, .step 0]
    let s2 : List (SchedEvent 2 (CASObjOp ℕ) Unit) :=
      [.inv 1 (.cas 0 0) (), .step 1, .step 1, .step 1]
    let s3 : List (SchedEvent 2 (CASObjOp ℕ) Unit) := [.step 0, .step 0, .step 0]
    ∃ st, runSched A (initExecState A) (s1 ++ s2 ++ s3) = some st ∧
      st.cfg.status 0 = .idle ∧
      st.cfg.status 1 = .idle ∧
      (st.hist[0]?).bind OpHistEntry.outcome = some (.ok (.casRes true)) ∧
      (st.hist[1]?).bind OpHistEntry.outcome = some (.ok (.casRes true)) := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete `N = 2` execution of `alg3MaxReg 2`: process `0` writes `5`, crashes and recovers, and
process `1` reads `5` via double-collect scan. -/
theorem alg3_repaired_exec_witness :
    let A := alg3MaxReg 2
    let sched : List (SchedEvent 2 MaxRegOp Unit) :=
      [.inv 0 (.writeMax 5) (), .step 0, .step 0, .step 0, .crash,
       .inv 1 .read ()] ++ List.replicate 8 (.step 1)
    ∃ st, runSched A (initExecState A) sched = some st ∧
      st.cfg.status 1 = .idle ∧
      (st.hist[1]?).bind OpHistEntry.outcome = some (.ok (.readVal 5)) := by
  refine ⟨_, rfl, rfl, rfl⟩

end ConcreteWitnesses

/-! ## Section 2: Unified Scope Record and Master Synthesis Theorem -/

section MasterSynthesis

/-- Guarded parameter bundle for the Ben-Baruch, Hendler, and Rusanovsky (`2020`) detectable
shared-memory space hierarchy:
- `N ≥ 2` processes (giving `1 ≤ N` for `Theorem 1` and `2 ≤ N` for `DoublyPerturbing`),
- finite value domain `Val` with `N ≤ Fintype.card Val` and distinct `v₀ ≠ v₁`,
- bounded-counter saturation limit `maxVal ≥ 2` (domain `{0, ..., maxVal}` of size `≥ 3`). -/
structure BenBaruchHR20ScopeRecord (N : ℕ) (Val : Type) [Fintype Val] [DecidableEq Val]
    (v₀ v₁ : Val) (maxVal : ℕ) where
  -- At least two processes (`2 ≤ N`, supporting multi-process perturbation and `Theorem 1`).
  hN2 : 2 ≤ N
  -- Distinct initial/perturbing values (`v₀ ≠ v₁`, needed by `Lemmas 3` and `6`).
  hvne : v₀ ≠ v₁
  -- Sufficient domain cardinality (`N ≤ Fintype.card Val`, matching `Theorem 1` guard).
  hVal : N ≤ Fintype.card Val
  -- Bounded counter maximum (`2 ≤ maxVal`, matching `Lemma 5` vs `{0, 1}` sharpness).
  hmax2 : 2 ≤ maxVal

/-- Extract `1 ≤ N` from `BenBaruchHR20ScopeRecord`. -/
theorem BenBaruchHR20ScopeRecord.hN1 {N : ℕ} {Val : Type} [Fintype Val] [DecidableEq Val]
    {v₀ v₁ : Val} {maxVal : ℕ} (S : BenBaruchHR20ScopeRecord N Val v₀ v₁ maxVal) : 1 ≤ N :=
  Nat.le_trans (Nat.le_succ 1) S.hN2

/-- **Unified Ben-Baruch, Hendler, and Rusanovsky (`2020`) Detectable Space Atlas Theorem:**
Under a valid `BenBaruchHR20ScopeRecord N Val v₀ v₁ maxVal`:
1. **Algorithm 1 (`alg1DetectableRW`, Section 3 & `Lemma 1`):** wait-free (`N + 14`),
   `DLinAndDetectable`, uses `1 + N * (N * 2)` base objects (`O(log N + N^2)` metadata bits),
   and has `allocateOnUseSpace ≤ 1 + N * (N * 2)` on every execution.
2. **Algorithm 2 (`alg2DetectableCAS`, Section 4.1 & `Lemma 2`):** wait-free (`8`),
   `DLinAndDetectable`, uses `1` shared CAS register (`|Val| * 2 ^ N` states), and has
   `allocateOnUseSpace ≤ 1` on every execution.
3. **Detectable `CAS` Space Lower Bound (`Theorem 1`, Section 4.2):** every obstruction-free,
   durably linearizable, and detectable `N`-process `CAS` implementation with private invocation hooks
   and nonempty `Arg` reaches `2 ^ (N - 1)` pairwise non-memory-equivalent crash-free states and
   requires `N - 1 ≤ ceilLog2 (Fintype.card Shared)`.
4. **Auxiliary-State Necessity & Doubly-Perturbing Dichotomy (`Theorem 2` & `Lemmas 3–8`, Sec. 5):**
   no `WeakObstructionFree` + `UsesNoAuxState` implementation of any `DoublyPerturbing` object
   is `DLinAndDetectable`; `RW`, bounded counter (`maxVal ≥ 2`), `CAS`, `FAA`, and `Queue` are all
   `DoublyPerturbing`, whereas `Max-Register` and bounded counters with `maxVal ≤ 1` are not.
5. **Algorithm 3 (`alg3MaxReg`, Section 5):** uses `N` shared registers, satisfies `UsesNoAuxState`,
   `ObstructionFree`, `DLinAndDetectable`, and `allocateOnUseSpace ≤ N`, while failing
   `BoundedWaitFree` at `N = 2` for every bound `B`. -/
theorem benBaruchHR20_unified_atlas_theorem {N : ℕ} {Val : Type} [Fintype Val] [DecidableEq Val]
    {v₀ v₁ : Val} {maxVal : ℕ} (S : BenBaruchHR20ScopeRecord N Val v₀ v₁ maxVal) :
    -- (1) Algorithm 1 (wait-free bounded-space detectable RW)
    (BoundedWaitFree (alg1DetectableRW N Val v₀) (N + 14) ∧
      DLinAndDetectable (alg1DetectableRW N Val v₀) ∧
      Fintype.card (Alg1Obj N) = 1 + N * (N * 2) ∧
      Fintype.card (Alg1Shared N Val) = Fintype.card Val * ((N + 1) * 2) * 2 ^ (N * (N * 2)) ∧
      (∀ st s, allocateOnUseSpace
        (execSharedSteps (alg1DetectableRW N Val v₀) alg1ClassifyShared st s) ≤
          1 + N * (N * 2))) ∧
    -- (2) Algorithm 2 (wait-free bounded-space detectable CAS)
    (BoundedWaitFree (alg2DetectableCAS N Val v₀) 8 ∧
      DLinAndDetectable (alg2DetectableCAS N Val v₀) ∧
      Fintype.card Alg2Obj = 1 ∧
      Fintype.card (Alg2Shared N Val) = Fintype.card Val * 2 ^ N ∧
      (∀ st s, allocateOnUseSpace
        (execSharedSteps (alg2DetectableCAS N Val v₀) alg2ClassifyShared st s) ≤ 1)) ∧
    -- (3) Theorem 1 (detectable CAS space lower bound)
    (∀ (A : RecImpl N (casAbsObj Val v₀)) [Nonempty A.Arg],
      NoSharedOnInvoke A → ObstructionFree A → DLinAndDetectable A →
      (∃ L : List (ExecState A), L.length = 2 ^ (N - 1) ∧
        (∀ st ∈ L, CrashFreeReachable A st) ∧
        L.Pairwise (fun st₁ st₂ => ¬ MemEquiv st₁.cfg st₂.cfg)) ∧
      (∀ [Fintype A.Shared],
        2 ^ (N - 1) ≤ Fintype.card A.Shared ∧ N - 1 ≤ ceilLog2 (Fintype.card A.Shared))) ∧
    -- (4) Theorem 2 & Lemmas 3–8 (auxiliary-state necessity and doubly-perturbing classification)
    ((∀ {O : AbsObj} (A : RecImpl N O),
        UsesNoAuxState A → DoublyPerturbing N O → WeakObstructionFree A →
        DLinAndDetectable A → False) ∧
      DoublyPerturbing N (rwAbsObj Val v₀) ∧
      DoublyPerturbing N (boundedCounterAbsObj maxVal) ∧
      DoublyPerturbing N (casAbsObj Val v₀) ∧
      DoublyPerturbing N faaAbsObj ∧
      DoublyPerturbing N (queueAbsObj Val) ∧
      ¬ DoublyPerturbing N maxRegAbsObj ∧
      (∀ m ≤ 1, ¬ DoublyPerturbing N (boundedCounterAbsObj m))) ∧
    -- (5) Algorithm 3 (auxiliary-state-free obstruction-free detectable Max-Register)
    (UsesNoAuxState (alg3MaxReg N) ∧
      ObstructionFree (alg3MaxReg N) ∧
      DLinAndDetectable (alg3MaxReg N) ∧
      Fintype.card (Fin N) = N ∧
      (∀ st s, allocateOnUseSpace
        (execSharedSteps (alg3MaxReg N) (alg3ClassifyShared N) st s) ≤ N) ∧
      (∀ B : ℕ, ¬ BoundedWaitFree (alg3MaxReg 2) B)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨alg1_boundedWaitFree N Val v₀, alg1_dlin_and_detectable N Val v₀,
      fintype_card_alg1Obj N, fintype_card_alg1Shared N Val, alg1_allocateOnUseSpace_le v₀⟩
  · exact ⟨alg2_boundedWaitFree N Val v₀, alg2_dlin_and_detectable N Val v₀,
      fintype_card_alg2Obj, fintype_card_alg2Shared N Val, alg2_allocateOnUseSpace_le v₀⟩
  · intro A _ hnoSh hof hdlin
    exact cas_detectable_space_lb S.hN1 S.hVal v₀ A hnoSh hof hdlin
  · exact ⟨fun A hnoaux hdp hwof hdlin =>
        auxState_necessary_of_doublyPerturbing A hnoaux hdp hwof hdlin,
      rwAbsObj_doublyPerturbing S.hN2 v₀ v₁ S.hvne,
      boundedCounterAbsObj_doublyPerturbing S.hN2 S.hmax2,
      casAbsObj_doublyPerturbing S.hN2 v₀ v₁ S.hvne,
      faaAbsObj_doublyPerturbing S.hN2,
      queueAbsObj_doublyPerturbing S.hN2 v₀,
      maxRegAbsObj_not_doublyPerturbing N,
      fun m hm => boundedCounterAbsObj_le_one_not_doublyPerturbing N hm⟩
  · exact ⟨alg3_usesNoAuxState N, alg3_obstructionFree N, alg3_dlin_and_detectable N,
      fintype_card_alg3Obj N, alg3_allocateOnUseSpace_le N, alg3_not_boundedWaitFree⟩

end MasterSynthesis

/-! ## Section 3: Consolidated Boundary & Proof-Repair Bundle (`BBHR20`) -/

section RepairsBundle

/-- **Consolidated Boundary and Proof-Repair Witness Bundle:**
Certifies all eight boundary conditions, published-pseudocode counterexamples, and repairs in
Ben-Baruch, Hendler, and Rusanovsky (`2020`):
1. **`[BBHR20-P2-2]`:** `N = 1` solo crash-recovery failure of `alg1Published` alongside repaired
   `alg1DetectableRW 1 ℕ 0`.
2. **`[BBHR20-E1]`:** `N = 3` failure of `alg1Published` without `Option (Fin N)` sentinel alongside
   repaired `alg1DetectableRW 3 ℕ 0`.
3. **`[BBHR20-P2-1]`:** `N = 2` failure of `alg1AThenR` (reading `A` before `R` in Line 20 even
   with the sentinel) alongside repaired `wrReadR`-before-`wrReadA` `alg1DetectableRW 2 ℕ 0`.
4. **`[BBHR20-E2]`:** `N = 2` `cas(0, 0)` race failure of `alg2Published` alongside repaired
   `alg2DetectableCAS 2 ℕ 0` with `old = new` fast path.
5. **`[BBHR20-P2-3]`:** `|Val| = 1 < N = 2` singleton-domain `1`-state counterexample
   (`smallDomainCASImpl 2`) witnessing necessity of `N ≤ Fintype.card Val` in `Theorem 1`.
6. **`[BBHR20-E4]`:** `{0, 1}` bounded-counter sharpness (`maxVal = 0, 1` are not doubly-perturbing).
7. **`[BBHR20-E3]`:** auxiliary-state-free recovery from `.opEntry` in `alg3MaxReg N`.
8. **`[BBHR20-P2-4]`:** double-collect starvation refuting `BoundedWaitFree` for `alg3MaxReg 2`. -/
theorem benBaruchHR20_repairs_witnessed (N : ℕ) :
    -- [BBHR20-P2-2]: published Alg 1 N = 1 solo crash-recovery bug vs repaired Alg 1
    ((let A := alg1Published 1 (by decide) ℕ 0
      let p0 : Fin 1 := 0
      let sched : List (SchedEvent 1 (RWOp ℕ) Unit) :=
        [.inv p0 (.write 0) ()] ++ List.replicate 7 (.step p0) ++
        [.crash, .recover p0] ++ List.replicate 6 (.step p0)
      ∃ st, runSched A (initExecState A) sched = some st ∧
        st.cfg.status p0 = .idle ∧
        (st.hist[0]?).bind OpHistEntry.outcome = some .fail) ∧
      DLinAndDetectable (alg1DetectableRW 1 ℕ 0)) ∧
    -- [BBHR20-E1]: missing Option (Fin N) sentinel vs repaired Alg 1
    (¬ DLinAndDetectable (alg1Published 3 (by decide) ℕ 0) ∧
      DLinAndDetectable (alg1DetectableRW 3 ℕ 0)) ∧
    -- [BBHR20-P2-1]: Line 20 A-before-R evaluation-order bug vs R-before-A repair
    (¬ DLinAndDetectable (alg1AThenR 2 ℕ 0) ∧
      DLinAndDetectable (alg1DetectableRW 2 ℕ 0)) ∧
    -- [BBHR20-E2]: Alg 2 cas(0, 0) race bug vs old = new fast-path repair
    (¬ DLinAndDetectable (alg2Published 2 (by decide) ℕ 0) ∧
      DLinAndDetectable (alg2DetectableCAS 2 ℕ 0)) ∧
    -- [BBHR20-P2-3]: |V| < N singleton-domain 1-state counterexample guard
    (NoSharedOnInvoke (smallDomainCASImpl 2) ∧
      BoundedWaitFree (smallDomainCASImpl 2) 1 ∧
      ObstructionFree (smallDomainCASImpl 2) ∧
      DLinAndDetectable (smallDomainCASImpl 2) ∧
      Fintype.card (smallDomainCASImpl 2).Shared = 1 ∧
      Fintype.card (smallDomainCASImpl 2).Shared < 2 ^ (2 - 1) ∧
      ceilLog2 (Fintype.card (smallDomainCASImpl 2).Shared) < 2 - 1) ∧
    -- [BBHR20-E4]: {0, 1} bounded-counter sharpness
    (¬ DoublyPerturbing N (boundedCounterAbsObj 0) ∧
      ¬ DoublyPerturbing N (boundedCounterAbsObj 1)) ∧
    -- [BBHR20-E3]: aux-state-free opEntry recovery in Algorithm 3
    (UsesNoAuxState (alg3MaxReg N) ∧
      ObstructionFree (alg3MaxReg N) ∧
      DLinAndDetectable (alg3MaxReg N)) ∧
    -- [BBHR20-P2-4]: double-collect non-wait-freedom in Algorithm 3
    (∀ B : ℕ, ¬ BoundedWaitFree (alg3MaxReg 2) B) :=
  ⟨⟨bug_BBHR20_P2_2_alg1Published_solo_n1, alg1_dlin_and_detectable 1 ℕ 0⟩,
   ⟨bug_BBHR20_E1_alg1Published_not_dlin, alg1_dlin_and_detectable 3 ℕ 0⟩,
   ⟨bug_BBHR20_P2_1_alg1AThenR_not_dlin, alg1_dlin_and_detectable 2 ℕ 0⟩,
   ⟨bug_BBHR20_E2_alg2Published_not_dlin, alg2_dlin_and_detectable 2 ℕ 0⟩,
   cas_small_domain_guard,
   ⟨boundedCounterAbsObj_zero_not_doublyPerturbing N,
    boundedCounterAbsObj_one_not_doublyPerturbing N⟩,
   ⟨alg3_usesNoAuxState N, alg3_obstructionFree N, alg3_dlin_and_detectable N⟩,
   alg3_not_boundedWaitFree⟩

end RepairsBundle

/-! ## Section 4: Four-Anchor Cross-Model Compatibility Bridge -/

section FourAnchorBridges

/-- **Four-Anchor Cross-Model Compatibility Bridge:**
Certifies direct semantic, combinatorial, and space-complexity interoperability between the BBHR
(`2020`) recoverable shared-memory modules and all four core anchor frameworks:
1. `IRT22AnonElectionModelCore`: exact step equivalence between `rwAbsObj`/`casAbsObj` and
   `applyRW`/`applyRMW`, plus `m`-probe `anonScanTree` depth and memory recovery.
2. `ChenWei16RegisterModelCore`: exact equivalence between `rwAbsObj.step` and `baseAtomicStep`,
   together with `ceilLog2` / `sub_one_le_ceilLog2_of_pow_le` bit-lower-bound bounds.
3. `Ovens22ScannableSpaceCore`: `rwBaseObj`/`casBaseObj` domain cardinalities inside `BaseObj`,
   alongside `Ovens22ScannableSpaceCore.ovens22_covering_amgm_nat` and `cas_detectable_space_lb`.
4. `AspnesHT18AbortableLockCore`: `allocateOnUpdateSpace ≤ allocateOnUseSpace` and exact
   per-execution `SharedStep` bounds `1 + N * (N * 2)`, `1`, and `N` for Algorithms 1–3. -/
theorem benBaruchHR20_four_anchor_bridges :
    -- (1) IRT22AnonElectionModelCore: RW/RMW primitive steps & anonymous scan trees
    ((∀ {Val : Type} (vInit cur : Val) (op : RWOp Val),
        (rwAbsObj Val vInit).step cur op = applyRW cur op) ∧
      (∀ {Val : Type} [DecidableEq Val] (vInit cur : Val) (op : CASObjOp Val),
        let res := (casAbsObj Val vInit).step cur op
        applyRMW cur op.toRMWOp = (res.1, res.2.toRMWOutcome)) ∧
      (∀ (m : ℕ) {V : Type} (v₀ : V) (mem : Fin m → V),
        (anonScanTree m V v₀).HasDepthLe m ∧ (anonScanTree m V v₀).eval mem = mem)) ∧
    -- (2) ChenWei16RegisterModelCore: baseAtomicStep & ceilLog2 bit-lower-bound bridge
    ((∀ {Val : Type} (vInit cur : Val) (op : RWOp Val),
        (rwAbsObj Val vInit).step cur op = baseAtomicStep cur op) ∧
      (∀ {N M : ℕ}, 1 ≤ N → 2 ^ (N - 1) ≤ M → N - 1 ≤ ceilLog2 M) ∧
      (∀ m : ℕ, m ≤ 2 ^ ceilLog2 m)) ∧
    -- (3) Ovens22ScannableSpaceCore: BaseObj domain cardinalities & covering space bounds
    ((∀ (Val : Type) [Fintype Val] [DecidableEq Val] (vInit : Val),
        @Fintype.card (rwBaseObj Val vInit).Dom (rwBaseObj Val vInit).fintypeDom =
          Fintype.card Val ∧
        @Fintype.card (casBaseObj Val vInit).Dom (casBaseObj Val vInit).fintypeDom =
          Fintype.card Val) ∧
      (∀ {n k : ℕ} {c : Fin k → ℕ} (O : Ovens22ScannableSpaceCore.ScannableSpec k c),
        O.FullyReusable →
        ∀ {I : Ovens22ScannableSpaceCore.SharedMemImpl n O}
          {initC : Ovens22ScannableSpaceCore.Config I}
          (hn : 1 ≤ n) (_hk : 1 ≤ k), (∀ y : Fin k, 2 ≤ c y) →
        Ovens22ScannableSpaceCore.SingleUpdater I →
        Ovens22ScannableSpaceCore.ObstructionFree I initC →
        Ovens22ScannableSpaceCore.LinearizableFrom I initC
          (Ovens22ScannableSpaceCore.zeroVec O.c_pos) →
        Ovens22ScannableSpaceCore.SupportsAllApply I ⟨0, hn⟩ →
        Ovens22ScannableSpaceCore.SupportsAllScan I →
        (∀ i : Fin n, initC.procState i = none) →
        ∃ X : (x : Fin I.numBase) → Finset (I.base x).Dom,
          (Finset.univ.sum (fun x => (X x).card) =
            min (n - 1) (Ovens22ScannableSpaceCore.VSet k c).card) ∧
          Finset.univ.prod c - min (n - 1) (Ovens22ScannableSpaceCore.VSet k c).card ≤
            Finset.univ.prod (fun x : Fin I.numBase =>
              @Fintype.card (I.base x).Dom (I.base x).fintypeDom - (X x).card))) ∧
    -- (4) AspnesHT18AbortableLockCore: allocate-on-update <= allocate-on-use for RecImpl
    ((∀ {N : ℕ} {O : AbsObj} {Obj : Type} [DecidableEq Obj] [Fintype Obj] (A : RecImpl N O)
        (classify : Fin N → O.Op → A.Arg → Bool → A.PC → A.Local → Option (Obj × OpKind))
        (st : ExecState A) (s : List (SchedEvent N O.Op A.Arg)),
        allocateOnUpdateSpace (execSharedSteps A classify st s) ≤
          allocateOnUseSpace (execSharedSteps A classify st s) ∧
        allocateOnUseSpace (execSharedSteps A classify st s) ≤ Fintype.card Obj) ∧
      (∀ {N : ℕ} {Val : Type} [DecidableEq Val] (vInit : Val)
          (st1 : ExecState (alg1DetectableRW N Val vInit)) s1
          (st2 : ExecState (alg2DetectableCAS N Val vInit)) s2
          (st3 : ExecState (alg3MaxReg N)) s3,
        allocateOnUseSpace
          (execSharedSteps (alg1DetectableRW N Val vInit) alg1ClassifyShared st1 s1) ≤
            1 + N * (N * 2) ∧
        allocateOnUseSpace
          (execSharedSteps (alg2DetectableCAS N Val vInit) alg2ClassifyShared st2 s2) ≤ 1 ∧
        allocateOnUseSpace
          (execSharedSteps (alg3MaxReg N) (alg3ClassifyShared N) st3 s3) ≤ N)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ _ => rfl, fun vInit cur op => casAbsObj_step_toRMW vInit cur op,
      fun m _ v₀ mem => ⟨anonScanTree_hasDepthLe m _ v₀, anonScanTree_eval m _ v₀ mem⟩⟩
  · exact ⟨rwAbsObj_step_eq_baseAtomicStep, fun hN hpow => sub_one_le_ceilLog2_of_pow_le hN hpow,
      le_two_pow_ceilLog2⟩
  · refine ⟨fun Val _ _ vInit => ⟨card_rwBaseObj Val vInit, card_casBaseObj Val vInit⟩, ?_⟩
    intro n k c O hfr I initC hn hk hc hsu hof hlin happ hsall hidle
    exact Ovens22ScannableSpaceCore.lemma6_state_count O hfr hn hk hc hsu hof hlin happ hsall hidle
  · exact ⟨fun A classify st s =>
        ⟨allocateOnUpdateSpace_le_allocateOnUseSpace _,
         allocateOnUseSpace_execSharedSteps_le A classify st s⟩,
      fun vInit st1 s1 st2 s2 st3 s3 =>
        ⟨alg1_allocateOnUseSpace_le vInit st1 s1,
         alg2_allocateOnUseSpace_le vInit st2 s2,
         alg3_allocateOnUseSpace_le _ st3 s3⟩⟩

end FourAnchorBridges

end PNP.BenBaruchHR20DetectableSpaceAtlas
