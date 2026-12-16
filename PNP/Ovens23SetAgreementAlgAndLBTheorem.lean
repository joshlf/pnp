/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Ovens23SwapModelCore
import PNP.ChenWei16RegisterModelCore
import PNP.AspnesHT18AbortableLockCore

/-!
# Swap `k`-Set Agreement Upper and Lower Bounds (Ovens 2023, Sections 3–4)

Formalizes both the upper bound (`Algorithm 1`, `Observations 1–4`, `Lemmas 5–8`) and the matching
swap lower bound (`Lemma 9`, `Theorem 10`, `Corollary 11`, and the inline nontrivial-only
historyless corollary) from:
- Sean Ovens, *"The Space Complexity of Consensus from Swap"*, `arXiv:2305.06507v2` (Aug 2023);
  *PODC 2022* (`doi:10.1145/3519270.3538420`), *DISC 2023* Brief Announcement
  (`doi:10.4230/LIPIcs.DISC.2023.46`), and *Journal of the ACM* **71**(1), 2024
  (`doi:10.1145/3631390`).

## Contents

1. **Executable `Algorithm 1` (`n - k` Swap Objects, `Section 1`):**
   - `alg1DetAlgo`: obstruction-free `m`-valued `k`-set agreement using `n - k` swap-only objects
     (`1 ≤ k < n`, `1 ≤ m`), with atomic local decision bundling at the `B_{n-k}` swap step
     (`[Ovens23-E2]`), plus the trivial `0`-object algorithm for `n ≤ k`.
2. **Observations `1–4` and Lemmas `5–8` (`Section 2`):**
   - `observation1_increment_chain` (`Observation 1`), `observation2_lap_total` (`Observation 2`),
     `observation3_local_counter_mono` (`Observation 3`), guarded `observation4_decide_ge_two`
     (`2 ≤ m`, `[Ovens23-E1]`), and the concrete `m = 1` counterexample witness
     `erratum_E1_m1_obs4_counterexample`.
   - `lemma5_total_transition_swappers` (`Lemma 5`), `lemma6_alg1_k_agreement` (`Lemma 6`),
     `lemma7_alg1_validity` (`Lemma 7`), and `lemma8_alg1_solo_step_bound` (`Lemma 8`: exact
     `≤ 8 * (n - k)` solo-step termination bound).
3. **Swap `k`-Set Agreement Lower Bound (`Section 3`):**
   - `lemma9_swap_overwrite_lb` (`Lemma 9`: `|Q| ≤ numObj` via sequential overwrite).
   - Pure-`ℕ` ceiling-division identities over `ChenWei16RegisterModelCore.ceilDiv`.
   - `theorem10_swap_k_set_agreement_lb` (`Theorem 10`: `ceilDiv n k - 1 ≤ numObj` for every
     nondeterministic solo-terminating `n`-process `(k + 1)`-valued `k`-set agreement algorithm
     from swap objects, tight `n - 1` at `k = 1`).
   - `corollary11_of_swap_k_set_agreement_lb` (`Corollary 11`) and the inline `0`-BB
     nontrivial-only historyless corollary `corollary_nontrivial_historyless_k_set_agreement_lb`.
-/

set_option autoImplicit false

namespace PNP.Ovens23SetAgreementAlgAndLBTheorem

open PNP.Ovens23SwapModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.AspnesHT18AbortableLockCore

/-! ## Section 1: Executable `Algorithm 1` (`n - k` Swap Objects) -/

section Algorithm1Def

/-- Computable equality check on lap-counter vectors `Fin m → ℕ`. -/
def vecEqBool {m : ℕ} (U V : Fin m → ℕ) : Bool :=
  (List.finRange m).all (fun j => U j == V j)

/-- `vecEqBool U V = true` iff `U = V`. -/
theorem vecEqBool_eq_true_iff {m : ℕ} (U V : Fin m → ℕ) :
    vecEqBool U V = true ↔ U = V := by
  unfold vecEqBool
  rw [List.all_eq_true]
  constructor
  · intro h
    funext j
    have hj := h j (List.mem_finRange j)
    simpa [beq_iff_eq] using hj
  · intro h j _
    subst h
    simp

/-- Helper folding `List (Fin m)` to find the least index maximizing `U`. -/
def argmaxMinAux {m : ℕ} (U : Fin m → ℕ) : List (Fin m) → Fin m → Fin m
  | [], best => best
  | j :: js, best =>
    if U best < U j then argmaxMinAux U js j else argmaxMinAux U js best

/-- Least index `v : Fin m` achieving the maximum value of `U` (Algorithm 1 Lines 14–15). -/
def argmaxMin {m : ℕ} (hm : 1 ≤ m) (U : Fin m → ℕ) : Fin m :=
  argmaxMinAux U (List.finRange m) ⟨0, hm⟩

/-- `argmaxMinAux` never decreases the value of `U` at the accumulator. -/
private theorem argmaxMinAux_ge_best {m : ℕ} (U : Fin m → ℕ) (js : List (Fin m)) (best : Fin m) :
    U best ≤ U (argmaxMinAux U js best) := by
  induction js generalizing best with
  | nil => exact le_rfl
  | cons j js ih =>
    unfold argmaxMinAux
    split_ifs with hlt
    · exact le_trans (Nat.le_of_lt hlt) (ih j)
    · exact ih best

/-- `argmaxMinAux` dominates every element in the scanned list `js`. -/
private theorem argmaxMinAux_ge_mem {m : ℕ} (U : Fin m → ℕ) (js : List (Fin m)) (best : Fin m) :
    ∀ j ∈ js, U j ≤ U (argmaxMinAux U js best) := by
  induction js generalizing best with
  | nil => intro _ hj; cases hj
  | cons j js ih =>
    intro x hx
    unfold argmaxMinAux
    rcases List.mem_cons.1 hx with rfl | hmem
    · split_ifs with hlt
      · exact argmaxMinAux_ge_best U js x
      · exact le_trans (Nat.le_of_not_lt hlt) (argmaxMinAux_ge_best U js best)
    · split_ifs with hlt
      · exact ih j x hmem
      · exact ih best x hmem

/-- `argmaxMin` achieves the global maximum of `U` across all `j : Fin m`. -/
theorem argmaxMin_ge {m : ℕ} (hm : 1 ≤ m) (U : Fin m → ℕ) (j : Fin m) :
    U j ≤ U (argmaxMin hm U) :=
  argmaxMinAux_ge_mem U (List.finRange m) ⟨0, hm⟩ j (List.mem_finRange j)

/-- If `v` strictly dominates every other component of `U`, then `argmaxMin hm U = v`. -/
theorem argmaxMin_eq_of_strict_max {m : ℕ} (hm : 1 ≤ m) (U : Fin m → ℕ) (v : Fin m)
    (hstrict : ∀ j : Fin m, j ≠ v → U j < U v) :
    argmaxMin hm U = v := by
  by_contra hne
  have h1 := argmaxMin_ge hm U v
  have h2 := hstrict (argmaxMin hm U) hne
  omega

/-- Computable decision predicate (Algorithm 1 Line 16): `∀ j ≠ v, U j + 2 ≤ U v`. -/
def canDecideAt {m : ℕ} (U : Fin m → ℕ) (v : Fin m) : Bool :=
  (List.finRange m).all (fun j => decide (j = v) || decide (U j + 2 ≤ U v))

/-- `canDecideAt U v = true` iff `v` leads every other value by at least 2 laps. -/
theorem canDecideAt_eq_true_iff {m : ℕ} (U : Fin m → ℕ) (v : Fin m) :
    canDecideAt U v = true ↔ ∀ j : Fin m, j ≠ v → U j + 2 ≤ U v := by
  unfold canDecideAt
  rw [List.all_eq_true]
  constructor
  · intro h j hne
    have hj := h j (List.mem_finRange j)
    simp [hne] at hj
    exact hj
  · intro h j _
    by_cases hjeq : j = v
    · simp [hjeq]
    · simp [hjeq, h j hjeq]

/-- Value stored in each swap object `B_i` of Algorithm 1: a lap counter vector and an optional
process identifier (`none` represents `⊥`). -/
structure SwapVal (n m : ℕ) where
  -- Lap counter array `U[0, ..., m - 1]`.
  U : Fin m → ℕ
  -- Identifier of the process that last swapped this object (`none` initially).
  owner : Option (Fin n)

/-- Initial value `⟨[0, ..., 0], ⊥⟩` of every swap object in Algorithm 1. -/
def alg1InitObj (n m : ℕ) : SwapVal n m :=
  ⟨fun _ => 0, none⟩

/-- Local state of a process executing Algorithm 1 (with `n - k` swap objects, `k < n`). -/
structure Alg1State (n k m : ℕ) where
  -- Local lap counter `U[0, ..., m - 1]`.
  U : Fin m → ℕ
  -- Index `i ∈ {0, ..., n - k - 1}` of the next swap object `B_{i+1}` to access.
  idx : Fin (n - k)
  -- Whether any swap in the current pass returned a value different from `⟨U, some p⟩`.
  conflict : Bool
  -- Write-once decision output (`none` while running, `some v` upon returning).
  decided : Option (Fin m)

/-- Initial local state of process `p` with input `v : Fin m` (Algorithm 1 Lines 2–3, 5). -/
def alg1InitState {n k m : ℕ} (hkn : k < n) (v : Fin m) : Alg1State n k m where
  U := fun j => if j = v then 1 else 0
  idx := ⟨0, by omega⟩
  conflict := false
  decided := none

/-- Component-wise domination partial order `U ⪯ V` on lap counters. -/
def domLE {m : ℕ} (U V : Fin m → ℕ) : Prop :=
  ∀ j : Fin m, U j ≤ V j

/-- Reflexivity of `domLE`. -/
theorem domLE_refl {m : ℕ} (U : Fin m → ℕ) : domLE U U :=
  fun _ => le_rfl

/-- Transitivity of `domLE`. -/
theorem domLE_trans {m : ℕ} {U V W : Fin m → ℕ} (h1 : domLE U V) (h2 : domLE V W) :
    domLE U W :=
  fun j => le_trans (h1 j) (h2 j)

/-- Atomic local transition of Algorithm 1 upon receiving `resp` from `Swap(B_{st.idx}, ⟨st.U, p⟩)`
(Algorithm 1 Lines 8–20, atomically bundling Lines 13–20 with the `B_{n-k}` swap `[Ovens23-E2]`). -/
def alg1StepState {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m) (p : Fin n)
    (st : Alg1State n k m) (resp : SwapVal n m) : Alg1State n k m :=
  match st.decided with
  | some _ => st
  | none =>
    let hadDiff : Bool := !(vecEqBool resp.U st.U) || (resp.owner != some p)
    let conflict' : Bool := st.conflict || hadDiff
    let U1 : Fin m → ℕ := fun j => max (st.U j) (resp.U j)
    if hnext : st.idx.val + 1 < n - k then
      ⟨U1, ⟨st.idx.val + 1, hnext⟩, conflict', none⟩
    else if conflict' then
      ⟨U1, ⟨0, Nat.sub_pos_of_lt hkn⟩, false, none⟩
    else
      let v := argmaxMin hm U1
      if canDecideAt U1 v then
        ⟨U1, ⟨0, Nat.sub_pos_of_lt hkn⟩, false, some v⟩
      else
        ⟨Function.update U1 v (U1 v + 1), ⟨0, Nat.sub_pos_of_lt hkn⟩, false, none⟩

/-- Shared object array of Algorithm 1: `n - k` swap-only objects storing `SwapVal n m`. -/
def alg1Objs (n k m : ℕ) : Fin (n - k) → ObjSpec :=
  fun _ => swapObjSpec (SwapVal n m) (alg1InitObj n m)

/-- **Algorithm 1 (Ovens 2023, Section 3):** Obstruction-free `n`-process `m`-valued `k`-set
agreement algorithm from `n - k` swap-only objects (`k < n`, `1 ≤ m`). -/
def alg1DetAlgo {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m) :
    DetAlgo n (n - k) (alg1Objs n k m) (Fin m) (Fin m) where
  State := Alg1State n k m
  initState := fun _ v => alg1InitState hkn v
  decided := Alg1State.decided
  nextAct := fun p st => some ⟨st.idx, ⟨⟨st.U, some p⟩⟩⟩
  stepLocal := fun _ st => st
  stepObj := fun p st _ resp => alg1StepState hkn hm p st resp
  stepLocal_decided_mono := fun _ _ _ h => h
  stepObj_decided_mono := fun p st _ resp v h => by
    unfold alg1StepState
    rw [h]
    exact h

/-- Stepping an undecided process in Algorithm 1 updates its own state via `alg1StepState`. -/
private theorem alg1_step_procState_self {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (C : DetConfig (alg1DetAlgo hkn hm)) (p : Fin n) (hdec : (C.procState p).decided = none) :
    ((alg1DetAlgo hkn hm).step C p).procState p =
      alg1StepState hkn hm p (C.procState p) (C.objVal (C.procState p).idx) := by
  unfold DetAlgo.step alg1DetAlgo
  dsimp only
  rw [hdec]
  simp [alg1Objs, swapObjSpec]

/-- Stepping an already-decided process in Algorithm 1 leaves the configuration unchanged. -/
private theorem alg1_step_of_decided {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (C : DetConfig (alg1DetAlgo hkn hm)) (p : Fin n) {v : Fin m}
    (hdec : (C.procState p).decided = some v) :
    (alg1DetAlgo hkn hm).step C p = C := by
  unfold DetAlgo.step alg1DetAlgo
  dsimp only
  rw [hdec]

/-- Stepping an undecided process `p` updates only object `p.idx` to `⟨p.U, some p⟩`. -/
private theorem alg1_step_objVal_eq {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (C : DetConfig (alg1DetAlgo hkn hm)) (p : Fin n) (hdec : (C.procState p).decided = none)
    (i : Fin (n - k)) :
    ((alg1DetAlgo hkn hm).step C p).objVal i =
      if i = (C.procState p).idx then ⟨(C.procState p).U, some p⟩ else C.objVal i := by
  unfold DetAlgo.step alg1DetAlgo
  dsimp only
  rw [hdec]
  dsimp only
  by_cases hi : i = (C.procState p).idx
  · subst hi; simp [alg1Objs, swapObjSpec]
  · simp [hi]

/-- `⟨V, p⟩`-totality of an Algorithm 1 configuration: every swap object holds `⟨V, some p⟩` and
process `p`'s local lap counter is `V`. -/
def IsTotal {n k m : ℕ} {hkn : k < n} {hm : 1 ≤ m}
    (C : DetConfig (alg1DetAlgo hkn hm)) (V : Fin m → ℕ) (p : Fin n) : Prop :=
  (C.procState p).U = V ∧ ∀ i : Fin (n - k), C.objVal i = ⟨V, some p⟩

/-- Trivial `0`-swap-object algorithm when `n ≤ k`: each process immediately decides its own input
in a single local step (requiring `0` shared objects). -/
def trivialZeroSwapAlgo (n m : ℕ) :
    DetAlgo n 0 (fun o => Fin.elim0 o) (Fin m) (Fin m) where
  State := Fin m × Bool
  initState := fun _ v => (v, false)
  decided := fun st => if st.2 then some st.1 else none
  nextAct := fun _ _ => none
  stepLocal := fun _ st => (st.1, true)
  stepObj := fun _ st o _ => Fin.elim0 o
  stepLocal_decided_mono := fun _ st v h => by
    cases hb : st.2 <;> simp [hb] at h ⊢
    exact h
  stepObj_decided_mono := fun _ _ o _ _ _ => Fin.elim0 o

/-- When `n ≤ k`, `trivialZeroSwapAlgo` solves obstruction-free `k`-set agreement in `0` objects
and `1` local step (`0` shared-object steps). -/
theorem trivialZeroSwapAlgo_solves {n k m : ℕ} (hnk : n ≤ k) :
    (trivialZeroSwapAlgo n m).SolvesOFKSetAgreement k where
  agreement := fun inp α => by
    have hle : ((trivialZeroSwapAlgo n m).decidedSet
        ((trivialZeroSwapAlgo n m).exec ((trivialZeroSwapAlgo n m).initConfig inp) α)).card ≤ n := by
      unfold DetAlgo.decidedSet
      calc _ ≤ ∑ _p : Fin n, 1 := by
            refine le_trans Finset.card_biUnion_le ?_
            refine Finset.sum_le_sum fun p _ => ?_
            cases (trivialZeroSwapAlgo n m).decided
              (((trivialZeroSwapAlgo n m).exec ((trivialZeroSwapAlgo n m).initConfig inp) α).procState p) <;>
              simp
        _ = n := by simp
    exact le_trans hle hnk
  validity := fun inp α p v hdec => by
    have hfirst : ∀ (β : List (Fin n)) (C : DetConfig (trivialZeroSwapAlgo n m)),
        (∀ q, ∃ r, (C.procState q).1 = inp r) →
        ∀ q, ∃ r, (((trivialZeroSwapAlgo n m).exec C β).procState q).1 = inp r := by
      intro β
      induction β with
      | nil => intro C hC q; exact hC q
      | cons a β ih =>
        intro C hC q
        apply ih
        intro r
        by_cases hr : r = a
        · subst hr
          unfold DetAlgo.step trivialZeroSwapAlgo
          dsimp only
          cases h2 : (C.procState r).2 <;> simp <;> exact hC r
        · rw [(trivialZeroSwapAlgo n m).step_procState_ne C a hr]
          exact hC r
    have hinv := hfirst α ((trivialZeroSwapAlgo n m).initConfig inp) (fun q => ⟨q, rfl⟩) p
    unfold trivialZeroSwapAlgo at hdec
    dsimp only at hdec
    split_ifs at hdec with h2
    · cases hdec
      obtain ⟨r, hr⟩ := hinv
      exact ⟨r, hr.symm⟩
  obstructionFree := fun C _ p => by
    refine ⟨1, ?_⟩
    simp only [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]
    unfold DetAlgo.step trivialZeroSwapAlgo
    dsimp only
    cases h2 : (C.procState p).2 <;> simp [h2]

end Algorithm1Def

/-! ## Section 2: `Observations 1–4` and `Lemmas 5–8` for `Algorithm 1` -/

section Algorithm1Proofs

/-- Configuration at step index `t` along execution `α` of Algorithm 1 from input `inp`. -/
def alg1CfgAt {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) (t : ℕ) :
    DetConfig (alg1DetAlgo hkn hm) :=
  (alg1DetAlgo hkn hm).exec ((alg1DetAlgo hkn hm).initConfig inp) (α.take t)

/-- Stepping `alg1CfgAt` from `t` to `t + 1` applies `α[t]` when `t < α.length`. -/
theorem alg1CfgAt_succ {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) {t : ℕ} (ht : t < α.length) :
    alg1CfgAt hkn hm inp α (t + 1) =
      (alg1DetAlgo hkn hm).step (alg1CfgAt hkn hm inp α t) (α[t]'ht) := by
  unfold alg1CfgAt
  rw [List.take_succ_eq_append_getElem ht, DetAlgo.exec_append]
  rfl

/-- Active-step predicate at time `t`: stepping process `α[t]` is undecided immediately before `t`. -/
def Alg1ActiveAt {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) (t : ℕ) (ht : t < α.length) : Prop :=
  ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).decided = none

/-- Lap-completion predicate at time `t`: `α[t]` swaps the final object `B_{n-k}` with no conflict. -/
def Alg1LapCompleteAt {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) (t : ℕ) (ht : t < α.length) : Prop :=
  let C := alg1CfgAt hkn hm inp α t
  let p := α[t]'ht
  let st := C.procState p
  st.decided = none ∧
  st.idx.val + 1 = n - k ∧
  st.conflict = false ∧
  C.objVal st.idx = ⟨st.U, some p⟩

/-- Line 20 increment event at time `t`: `α[t]` completes a lap and increments component `j`
from `ℓ - 1` to `ℓ` (where `2 ≤ ℓ`). -/
def Alg1Line20IncrAt {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) (t : ℕ) (ht : t < α.length)
    (j : Fin m) (ℓ : ℕ) : Prop :=
  let C := alg1CfgAt hkn hm inp α t
  let p := α[t]'ht
  let st := C.procState p
  Alg1LapCompleteAt hkn hm inp α t ht ∧
  argmaxMin hm st.U = j ∧
  canDecideAt st.U j = false ∧
  st.U j + 1 = ℓ

/-- Atomic decision event at time `t`: `α[t]` completes a lap and atomically decides `x`. -/
def Alg1DecideAt {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) (t : ℕ) (ht : t < α.length) (x : Fin m) : Prop :=
  let C := alg1CfgAt hkn hm inp α t
  let p := α[t]'ht
  let st := C.procState p
  Alg1LapCompleteAt hkn hm inp α t ht ∧
  argmaxMin hm st.U = x ∧
  canDecideAt st.U x = true

/-- One-step monotonicity of `U` in `alg1StepState`. -/
private theorem alg1StepState_domLE {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (p : Fin n) (st : Alg1State n k m) (resp : SwapVal n m) :
    domLE st.U (alg1StepState hkn hm p st resp).U := by
  intro j
  unfold alg1StepState
  cases hdec : st.decided with
  | some _ => exact le_rfl
  | none =>
    dsimp only
    split_ifs with h1 h2 h3
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact le_max_left _ _
    · by_cases hjv : j = argmaxMin hm (fun j => max (st.U j) (resp.U j))
      · subst hjv
        simp only [Function.update_self]
        exact le_trans (le_max_left _ _) (Nat.le_succ _)
      · simp only [Function.update_of_ne hjv]
        exact le_max_left _ _

/-- One-step response domination: when `st.decided = none`, `resp.U ⪯ (alg1StepState ...).U`. -/
private theorem alg1StepState_resp_domLE {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (p : Fin n) (st : Alg1State n k m) (resp : SwapVal n m) (hdec : st.decided = none) :
    domLE resp.U (alg1StepState hkn hm p st resp).U := by
  intro j
  unfold alg1StepState
  rw [hdec]
  dsimp only
  split_ifs with h1 h2 h3
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact le_max_right _ _
  · by_cases hjv : j = argmaxMin hm (fun j => max (st.U j) (resp.U j))
    · subst hjv
      simp only [Function.update_self]
      exact le_trans (le_max_right _ _) (Nat.le_succ _)
    · simp only [Function.update_of_ne hjv]
      exact le_max_right _ _

/-- One-step monotonicity of every process's local lap counter in Algorithm 1. -/
theorem alg1_step_domLE {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (C : DetConfig (alg1DetAlgo hkn hm)) (q p : Fin n) :
    domLE (C.procState p).U (((alg1DetAlgo hkn hm).step C q).procState p).U := by
  by_cases hqp : p = q
  · subst hqp
    unfold DetAlgo.step alg1DetAlgo
    dsimp only
    cases hdec : (C.procState p).decided with
    | some _ => exact domLE_refl _
    | none =>
      simp only [Function.update_self]
      exact alg1StepState_domLE hkn hm p (C.procState p) (C.objVal (C.procState p).idx)
  · rw [(alg1DetAlgo hkn hm).step_procState_ne C q hqp]
    exact domLE_refl _

/-- **Observation 3 (Ovens 2023):** Local lap counters are monotonically non-decreasing across
every execution prefix of Algorithm 1. -/
theorem observation3_local_counter_mono {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) (p : Fin n)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ α.length) :
    domLE ((alg1CfgAt hkn hm inp α t₁).procState p).U
      ((alg1CfgAt hkn hm inp α t₂).procState p).U := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0
    exact domLE_refl _
  | succ t₂ ih =>
    by_cases hle : t₁ ≤ t₂
    · have hprev := ih hle (Nat.le_of_succ_le h2)
      rw [alg1CfgAt_succ hkn hm inp α (Nat.lt_of_succ_le h2)]
      exact domLE_trans hprev (alg1_step_domLE hkn hm _ _ p)
    · have heq : t₁ = t₂ + 1 := by omega
      subst heq
      exact domLE_refl _

/-- Once a process has decided in Algorithm 1, its entire local state (including `U`) is frozen. -/
theorem alg1_procState_frozen_of_decided {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) (p : Fin n) {x : Fin m}
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ α.length)
    (hdec : ((alg1CfgAt hkn hm inp α t₁).procState p).decided = some x) :
    (alg1CfgAt hkn hm inp α t₂).procState p = (alg1CfgAt hkn hm inp α t₁).procState p := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0; rfl
  | succ t₂ ih =>
    by_cases hle : t₁ ≤ t₂
    · have hprev := ih hle (Nat.le_of_succ_le h2)
      rw [alg1CfgAt_succ hkn hm inp α (Nat.lt_of_succ_le h2)]
      by_cases hp : p = α[t₂]'(Nat.lt_of_succ_le h2)
      · rw [hp] at hprev ⊢
        unfold DetAlgo.step alg1DetAlgo
        dsimp only
        have hdec2 : ((alg1CfgAt hkn hm inp α t₂).procState (α[t₂]'(Nat.lt_of_succ_le h2))).decided =
            some x := by rw [hprev, ← hp]; exact hdec
        rw [hdec2, hprev]
      · rw [(alg1DetAlgo hkn hm).step_procState_ne _ _ hp, hprev]
    · have heq : t₁ = t₂ + 1 := by omega
      subst heq; rfl

/-- Exact characterization of the single step at which a process becomes decided. -/
theorem alg1_decide_step_of_decided {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) {t : ℕ} (ht : t < α.length)
    {p : Fin n} {x : Fin m}
    (hpre : ((alg1CfgAt hkn hm inp α t).procState p).decided = none)
    (hpost : ((alg1CfgAt hkn hm inp α (t + 1)).procState p).decided = some x) :
    α[t]'ht = p ∧ Alg1DecideAt hkn hm inp α t ht x ∧
      ((alg1CfgAt hkn hm inp α (t + 1)).procState p).U =
        ((alg1CfgAt hkn hm inp α t).procState p).U := by
  rw [alg1CfgAt_succ hkn hm inp α ht] at hpost ⊢
  have hp : p = α[t]'ht := by
    by_contra hne
    rw [(alg1DetAlgo hkn hm).step_procState_ne _ _ hne] at hpost
    rw [hpre] at hpost
    cases hpost
  subst hp
  have hstep_st : (((alg1DetAlgo hkn hm).step (alg1CfgAt hkn hm inp α t) (α[t]'ht)).procState
      (α[t]'ht)) = alg1StepState hkn hm (α[t]'ht)
        ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht))
        ((alg1CfgAt hkn hm inp α t).objVal
          ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx) :=
    alg1_step_procState_self hkn hm _ _ hpre
  rw [hstep_st] at hpost ⊢
  unfold alg1StepState at hpost ⊢
  rw [hpre] at hpost ⊢
  dsimp only at hpost ⊢
  by_cases hnext : ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx.val + 1 < n - k
  · simp only [hnext, ↓reduceDIte] at hpost
    cases hpost
  · simp only [hnext, ↓reduceDIte] at hpost ⊢
    by_cases hconf :
        (((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).conflict ||
          (!vecEqBool ((alg1CfgAt hkn hm inp α t).objVal
                ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx).U
              ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).U ||
            ((alg1CfgAt hkn hm inp α t).objVal
                ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx).owner !=
              some (α[t]'ht))) = true
    · simp only [hconf, ↓reduceIte] at hpost
      cases hpost
    · rw [ite_eq_right hconf] at hpost ⊢
      by_cases hcan :
          canDecideAt
              (fun j => max (((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).U j)
                (((alg1CfgAt hkn hm inp α t).objVal
                  ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx).U j))
              (argmaxMin hm fun j => max (((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).U j)
                (((alg1CfgAt hkn hm inp α t).objVal
                  ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx).U j)) = true
      · rw [ite_eq_left hcan] at hpost ⊢
        have hx : argmaxMin hm (fun j => max (((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).U j)
            (((alg1CfgAt hkn hm inp α t).objVal
              ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx).U j)) = x :=
          Option.some.inj hpost
        have hconf_false : ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).conflict = false ∧
            vecEqBool (((alg1CfgAt hkn hm inp α t).objVal
              ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx).U)
              (((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).U) = true ∧
            (((alg1CfgAt hkn hm inp α t).objVal
              ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx).owner) = some (α[t]'ht) := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or,
            Bool.not_eq_false, not_not] at hconf
          exact ⟨Bool.eq_false_iff.2 hconf.1, hconf.2.1, hconf.2.2⟩
        have hUeq : (((alg1CfgAt hkn hm inp α t).objVal
            ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx).U) =
            (((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).U) :=
          (vecEqBool_eq_true_iff _ _).1 hconf_false.2.1
        have hmax_eq : (fun j => max (((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).U j)
            (((alg1CfgAt hkn hm inp α t).objVal
              ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx).U j)) =
            (((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).U) := by
          funext j; rw [hUeq, max_self]
        have hidx_last : ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx.val + 1 = n - k := by
          have hlt := ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx.isLt
          omega
        have hobj_eq : (alg1CfgAt hkn hm inp α t).objVal
            ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx =
            ⟨((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).U, some (α[t]'ht)⟩ := by
          cases hval : (alg1CfgAt hkn hm inp α t).objVal
              ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx with
          | mk Uo ow =>
            rw [hval] at hUeq hconf_false
            dsimp only at hUeq hconf_false
            rw [hUeq, hconf_false.2.2]
        refine ⟨trivial, ⟨⟨hpre, hidx_last, hconf_false.1, hobj_eq⟩, ?_, ?_⟩, hmax_eq⟩
        · rw [← hmax_eq]; exact hx
        · rw [← hmax_eq, ← hx]; exact hcan
      · rw [ite_eq_right hcan] at hpost
        cases hpost

/-- **Observation 1 (Ovens 2023):** If any process or swap object holds lap value `≥ ℓ'` (with
`2 ≤ ℓ'`) in component `j` at step `t`, then some process executed a Line 20 increment on `j`
from `ℓ' - 1` to `ℓ'` at some strictly earlier step `u < t`. -/
theorem observation1_increment_chain {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) (j : Fin m) {ℓ' : ℕ} (hℓ : 2 ≤ ℓ') :
    ∀ {t : ℕ}, t ≤ α.length →
      ((∃ p : Fin n, ℓ' ≤ ((alg1CfgAt hkn hm inp α t).procState p).U j) ∨
       (∃ i : Fin (n - k), ℓ' ≤ ((alg1CfgAt hkn hm inp α t).objVal i).U j)) →
      ∃ u : ℕ, ∃ hu : u < α.length, u < t ∧ Alg1Line20IncrAt hkn hm inp α u hu j ℓ' := by
  intro t
  induction t with
  | zero =>
    intro _ h
    rcases h with ⟨p, hp⟩ | ⟨i, hi⟩
    · simp only [alg1CfgAt, List.take_zero, DetAlgo.exec_nil, DetAlgo.initConfig,
        alg1DetAlgo, alg1InitState] at hp
      split_ifs at hp <;> omega
    · simp only [alg1CfgAt, List.take_zero, DetAlgo.exec_nil, DetAlgo.initConfig,
        alg1DetAlgo, alg1Objs, swapObjSpec, alg1InitObj] at hi
      omega
  | succ t ih =>
    intro ht h
    have htlt : t < α.length := Nat.lt_of_succ_le ht
    have htle : t ≤ α.length := Nat.le_of_lt htlt
    let p := α[t]'htlt
    let C := alg1CfgAt hkn hm inp α t
    have hsucc := alg1CfgAt_succ hkn hm inp α htlt
    rw [hsucc] at h
    rcases h with ⟨q, hq⟩ | ⟨i, hi⟩
    · by_cases hqp : q = p
      · rw [hqp] at hq
        cases hdec : (C.procState p).decided with
        | some _ =>
          rw [alg1_step_of_decided hkn hm C p hdec] at hq
          obtain ⟨u, hu, hut, hinc⟩ := ih htle (Or.inl ⟨p, hq⟩)
          exact ⟨u, hu, Nat.lt_succ_of_lt hut, hinc⟩
        | none =>
          rw [alg1_step_procState_self hkn hm C p hdec] at hq
          unfold alg1StepState at hq
          rw [hdec] at hq
          dsimp only at hq
          let U1 : Fin m → ℕ := fun x =>
            max ((C.procState p).U x) ((C.objVal (C.procState p).idx).U x)
          have hU1_prev : ℓ' ≤ U1 j →
              ∃ u : ℕ, ∃ hu : u < α.length, u < t + 1 ∧
                Alg1Line20IncrAt hkn hm inp α u hu j ℓ' := by
            intro hle
            have hdisj : ℓ' ≤ (C.procState p).U j ∨
                ℓ' ≤ (C.objVal (C.procState p).idx).U j := by
              unfold U1 at hle
              rcases le_total ((C.procState p).U j) ((C.objVal (C.procState p).idx).U j) with h | h
              · rw [max_eq_right h] at hle; exact Or.inr hle
              · rw [max_eq_left h] at hle; exact Or.inl hle
            rcases hdisj with h1 | h2
            · obtain ⟨u, hu, hut, hinc⟩ := ih htle (Or.inl ⟨p, h1⟩)
              exact ⟨u, hu, Nat.lt_succ_of_lt hut, hinc⟩
            · obtain ⟨u, hu, hut, hinc⟩ := ih htle (Or.inr ⟨(C.procState p).idx, h2⟩)
              exact ⟨u, hu, Nat.lt_succ_of_lt hut, hinc⟩
          split_ifs at hq with hnext hconf hcan
          · exact hU1_prev hq
          · exact hU1_prev hq
          · exact hU1_prev hq
          · dsimp only at hq
            by_cases hjv : j = argmaxMin hm U1
            · rw [hjv, Function.update_self] at hq
              have hq' : ℓ' ≤ U1 j + 1 := by rw [hjv]; exact hq
              by_cases hleU1 : ℓ' ≤ U1 j
              · exact hU1_prev hleU1
              · have heq : U1 j + 1 = ℓ' := by omega
                have hconf_false : (C.procState p).conflict = false ∧
                    vecEqBool ((C.objVal (C.procState p).idx).U) ((C.procState p).U) = true ∧
                    (C.objVal (C.procState p).idx).owner = some p := by
                  simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or,
                    Bool.not_eq_false, not_not] at hconf
                  exact ⟨Bool.eq_false_iff.2 hconf.1, hconf.2.1, hconf.2.2⟩
                have hUeq : (C.objVal (C.procState p).idx).U = (C.procState p).U :=
                  (vecEqBool_eq_true_iff _ _).1 hconf_false.2.1
                have hU1_eq : U1 = (C.procState p).U := by
                  funext x; unfold U1; rw [hUeq, max_self]
                have hobj_eq : C.objVal (C.procState p).idx = ⟨(C.procState p).U, some p⟩ := by
                  cases hv : C.objVal (C.procState p).idx with
                  | mk Uo ow =>
                    rw [hv] at hUeq hconf_false
                    dsimp only at hUeq hconf_false
                    rw [hUeq, hconf_false.2.2]
                have hidx_last : (C.procState p).idx.val + 1 = n - k := by
                  have := (C.procState p).idx.isLt; omega
                refine ⟨t, htlt, Nat.lt_succ_self t, ⟨hdec, hidx_last, hconf_false.1, hobj_eq⟩,
                  ?_, ?_, ?_⟩
                · rw [← hU1_eq]; exact hjv.symm
                · have hcan' : ¬ canDecideAt U1 j = true := by
                    rw [hjv]; exact hcan
                  rw [← hU1_eq]
                  exact Bool.eq_false_iff.2 hcan'
                · rw [← hU1_eq]; exact heq
            · rw [Function.update_of_ne hjv] at hq
              exact hU1_prev hq
      · rw [(alg1DetAlgo hkn hm).step_procState_ne C p hqp] at hq
        obtain ⟨u, hu, hut, hinc⟩ := ih htle (Or.inl ⟨q, hq⟩)
        exact ⟨u, hu, Nat.lt_succ_of_lt hut, hinc⟩
    · have hprev : (∃ r, ℓ' ≤ (C.procState r).U j) ∨ (∃ i', ℓ' ≤ (C.objVal i').U j) := by
        cases hdec : (C.procState p).decided with
        | some _ =>
          rw [alg1_step_of_decided hkn hm C p hdec] at hi
          exact Or.inr ⟨i, hi⟩
        | none =>
          rw [alg1_step_objVal_eq hkn hm C p hdec i] at hi
          by_cases hieq : i = (C.procState p).idx
          · simp only [hieq, ↓reduceIte] at hi
            exact Or.inl ⟨p, hi⟩
          · simp only [hieq, ↓reduceIte] at hi
            exact Or.inr ⟨i, hi⟩
      obtain ⟨u, hu, hut, hinc⟩ := ih htle hprev
      exact ⟨u, hu, Nat.lt_succ_of_lt hut, hinc⟩

/-- Helper: if step `t` is by some `q ≠ p` and `B_i` has `owner = some p` after step `t`, then
`q` did not swap `B_i` at step `t` (so `B_i` is completely unchanged across step `t`). -/
private theorem alg1_obj_unchanged_of_owner_ne {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (C : DetConfig (alg1DetAlgo hkn hm)) {p q : Fin n} (hqp : q ≠ p) (i : Fin (n - k))
    (how : (((alg1DetAlgo hkn hm).step C q).objVal i).owner = some p) :
    ((alg1DetAlgo hkn hm).step C q).objVal i = C.objVal i ∧
    ((C.procState q).decided = none → (C.procState q).idx ≠ i) := by
  cases hdec : (C.procState q).decided with
  | some _ =>
    rw [alg1_step_of_decided hkn hm C q hdec]
    exact ⟨rfl, fun h => by cases h⟩
  | none =>
    rw [alg1_step_objVal_eq hkn hm C q hdec i] at how ⊢
    by_cases hi : i = (C.procState q).idx
    · simp only [hi, ↓reduceIte] at how
      exact False.elim (hqp (Option.some.inj how))
    · simp only [hi, ↓reduceIte, true_and]
      exact fun _ h => hi h.symm

/-- Inductive pass-prefix invariant for `Observation 2`: whenever undecided `p` has `conflict = false`
at time `t`, there is a start time `s ≤ t` at which `p` was at `(U = st.U, idx = 0, conflict = false)`,
`p` accessed only `B_0, ..., B_{idx-1}` during `[s, t)`, and for every `i < idx`, `B_i` held
`⟨st.U, some p⟩` at `s`. -/
private theorem alg1_pass_prefix_inv {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) (p : Fin n) :
    ∀ {t : ℕ}, t ≤ α.length →
      ((alg1CfgAt hkn hm inp α t).procState p).decided = none →
      ((alg1CfgAt hkn hm inp α t).procState p).conflict = false →
      ∃ s ≤ t,
        (alg1CfgAt hkn hm inp α s).procState p =
          ⟨((alg1CfgAt hkn hm inp α t).procState p).U, ⟨0, by omega⟩, false, none⟩ ∧
        (∀ u : ℕ, ∀ hu : u < α.length, s ≤ u → u < t → α[u]'hu = p →
          ((alg1CfgAt hkn hm inp α u).procState p).idx.val <
            ((alg1CfgAt hkn hm inp α t).procState p).idx.val) ∧
        (∀ i : Fin (n - k), i.val < ((alg1CfgAt hkn hm inp α t).procState p).idx.val →
          (alg1CfgAt hkn hm inp α s).objVal i =
            ⟨((alg1CfgAt hkn hm inp α t).procState p).U, some p⟩) := by
  intro t
  induction t with
  | zero =>
    intro _ hdec hconf
    refine ⟨0, le_rfl, ?_, fun u _ hsu hut => False.elim (by omega), fun i hi => ?_⟩
    · simp only [alg1CfgAt, List.take_zero, DetAlgo.exec_nil, DetAlgo.initConfig,
        alg1DetAlgo, alg1InitState]
    · simp only [alg1CfgAt, List.take_zero, DetAlgo.exec_nil, DetAlgo.initConfig,
        alg1DetAlgo, alg1InitState] at hi
      omega
  | succ t ih =>
    intro ht hdec hconf
    have htlt : t < α.length := Nat.lt_of_succ_le ht
    have htle : t ≤ α.length := Nat.le_of_lt htlt
    by_cases hp : α[t]'htlt = p
    · -- Process `p` stepped at time `t`.
      have hdec_t : ((alg1CfgAt hkn hm inp α t).procState p).decided = none := by
        cases hd : ((alg1CfgAt hkn hm inp α t).procState p).decided with
        | none => rfl
        | some x =>
          have hf := alg1_procState_frozen_of_decided hkn hm inp α p (Nat.le_succ t) ht hd
          rw [hf, hd] at hdec
          cases hdec
      have hst_succ : (alg1CfgAt hkn hm inp α (t + 1)).procState p =
          alg1StepState hkn hm p ((alg1CfgAt hkn hm inp α t).procState p)
            ((alg1CfgAt hkn hm inp α t).objVal
              ((alg1CfgAt hkn hm inp α t).procState p).idx) := by
        rw [alg1CfgAt_succ hkn hm inp α htlt, hp]
        exact alg1_step_procState_self hkn hm _ _ hdec_t
      -- Case split on whether `p`'s idx wrapped around to `0` at step `t`!
      by_cases hidx0 : ((alg1CfgAt hkn hm inp α (t + 1)).procState p).idx.val = 0
      · -- Fresh pass starts right at `s = t + 1`!
        refine ⟨t + 1, le_rfl, ?_, fun u _ hsu hut => False.elim (by omega),
          fun i hi => False.elim (by omega)⟩
        cases hst : (alg1CfgAt hkn hm inp α (t + 1)).procState p with
        | mk U idx conf dec =>
          rw [hst] at hdec hconf hidx0
          dsimp only at hdec hconf hidx0
          subst hdec; subst hconf
          congr 1
          exact Fin.ext hidx0
      · -- `p` did NOT wrap around: `idx_t + 1 < n - k` and `conflict' = false`!
        rw [hst_succ] at hdec hconf hidx0
        unfold alg1StepState at hdec hconf hidx0
        rw [hdec_t] at hdec hconf hidx0
        dsimp only at hdec hconf hidx0
        split_ifs at hdec hconf hidx0 with hnext hconf' hcan
        · have hconf_false : ((alg1CfgAt hkn hm inp α t).procState p).conflict = false ∧
              vecEqBool (((alg1CfgAt hkn hm inp α t).objVal
                ((alg1CfgAt hkn hm inp α t).procState p).idx).U)
                (((alg1CfgAt hkn hm inp α t).procState p).U) = true ∧
              ((alg1CfgAt hkn hm inp α t).objVal
                ((alg1CfgAt hkn hm inp α t).procState p).idx).owner = some p := by
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at hconf
            exact ⟨hconf.1, hconf.2.1, hconf.2.2⟩
          have hUeq : ((alg1CfgAt hkn hm inp α t).objVal
              ((alg1CfgAt hkn hm inp α t).procState p).idx).U =
              ((alg1CfgAt hkn hm inp α t).procState p).U :=
            (vecEqBool_eq_true_iff _ _).1 hconf_false.2.1
          have hU1_eq : (fun j => max (((alg1CfgAt hkn hm inp α t).procState p).U j)
              (((alg1CfgAt hkn hm inp α t).objVal
                ((alg1CfgAt hkn hm inp α t).procState p).idx).U j)) =
              ((alg1CfgAt hkn hm inp α t).procState p).U := by
            funext j; rw [hUeq, max_self]
          have hobj_t : (alg1CfgAt hkn hm inp α t).objVal
              ((alg1CfgAt hkn hm inp α t).procState p).idx =
              ⟨((alg1CfgAt hkn hm inp α t).procState p).U, some p⟩ := by
            cases hv : (alg1CfgAt hkn hm inp α t).objVal
                ((alg1CfgAt hkn hm inp α t).procState p).idx with
            | mk Uo ow =>
              rw [hv] at hUeq hconf_false
              dsimp only at hUeq hconf_false
              rw [hUeq, hconf_false.2.2]
          obtain ⟨s, hst, hs_st, hs_idx, hs_obj⟩ := ih htle hdec_t hconf_false.1
          have hst_eq : (alg1CfgAt hkn hm inp α (t + 1)).procState p =
              ⟨((alg1CfgAt hkn hm inp α t).procState p).U,
                ⟨((alg1CfgAt hkn hm inp α t).procState p).idx.val + 1, hnext⟩, false, none⟩ := by
            rw [hst_succ]
            unfold alg1StepState
            rw [hdec_t]
            dsimp only
            rw [dite_eq_left hnext]
            exact congrArg₂ (fun u c => Alg1State.mk u ⟨_, hnext⟩ c none) hU1_eq hconf
          refine ⟨s, Nat.le_succ_of_le hst, ?_, ?_, ?_⟩
          · rw [hst_eq]; exact hs_st
          · intro u hu hsu hut hup
            rw [hst_eq]
            dsimp only
            by_cases hut' : u < t
            · exact Nat.lt_succ_of_lt (hs_idx u hu hsu hut' hup)
            · have hueq : u = t := by omega
              subst hueq
              exact Nat.lt_succ_self _
          · intro i hi
            rw [hst_eq] at hi ⊢
            dsimp only at hi ⊢
            by_cases hilt : i.val < ((alg1CfgAt hkn hm inp α t).procState p).idx.val
            · exact hs_obj i hilt
            · have hieq : i = ((alg1CfgAt hkn hm inp α t).procState p).idx := Fin.ext (by omega)
              subst hieq
              -- Backward induction from `t` down to `s`: no process touched `B_idx` in `[s, t)`!
              have hback : ∀ d : ℕ, d ≤ t - s →
                  (alg1CfgAt hkn hm inp α (t - d)).objVal
                    ((alg1CfgAt hkn hm inp α t).procState p).idx =
                    ⟨((alg1CfgAt hkn hm inp α t).procState p).U, some p⟩ := by
                intro d
                induction d with
                | zero => intro _; simpa using hobj_t
                | succ d ihd =>
                  intro hd
                  have hcur := ihd (Nat.le_of_succ_le hd)
                  set u := t - (d + 1)
                  have hu1 : u + 1 = t - d := by omega
                  have hult : u < α.length := by omega
                  have hsu : s ≤ u := by omega
                  have hut : u < t := by omega
                  rw [← hu1, alg1CfgAt_succ hkn hm inp α hult] at hcur
                  by_cases hup : α[u]'hult = p
                  · have hidx_lt := hs_idx u hult hsu hut hup
                    unfold DetAlgo.step alg1DetAlgo at hcur
                    dsimp only at hcur
                    rw [hup] at hcur
                    cases hdu : ((alg1CfgAt hkn hm inp α u).procState p).decided with
                    | some _ => rw [hdu] at hcur; exact hcur
                    | none =>
                      rw [hdu] at hcur
                      dsimp only at hcur
                      have hne : ((alg1CfgAt hkn hm inp α t).procState p).idx ≠
                          ((alg1CfgAt hkn hm inp α u).procState p).idx := by
                        intro heq; rw [← heq] at hidx_lt; omega
                      simp only [hne, ↓reduceDIte] at hcur
                      exact hcur
                  · have how : (((alg1DetAlgo hkn hm).step (alg1CfgAt hkn hm inp α u) (α[u]'hult)).objVal
                        ((alg1CfgAt hkn hm inp α t).procState p).idx).owner = some p := by
                      rw [hcur]
                    have hunch := (alg1_obj_unchanged_of_owner_ne hkn hm _ hup _ how).1
                    rw [← hunch]; exact hcur
              have hfin := hback (t - s) le_rfl
              have hsub : t - (t - s) = s := by omega
              rw [hsub] at hfin
              exact hfin
        · simp at hidx0
        · simp at hidx0
    · -- Another process `q ≠ p` stepped at time `t`: `p`'s local state is unchanged!
      have hst_eq : (alg1CfgAt hkn hm inp α (t + 1)).procState p =
          (alg1CfgAt hkn hm inp α t).procState p := by
        rw [alg1CfgAt_succ hkn hm inp α htlt]
        exact (alg1DetAlgo hkn hm).step_procState_ne _ _ (Ne.symm hp)
      rw [hst_eq] at hdec hconf ⊢
      obtain ⟨s, hst, hs_st, hs_idx, hs_obj⟩ := ih htle hdec hconf
      refine ⟨s, Nat.le_succ_of_le hst, hs_st, ?_, hs_obj⟩
      intro u hu hsu hut hup
      have hut' : u < t := by
        by_contra hge
        have heq : u = t := by omega
        subst heq
        exact hp hup
      exact hs_idx u hu hsu hut' hup

/-- **Observation 2 (Ovens 2023) + Last-Object Exclusivity:**
Whenever process `p` completes a lap at step `t` with local counter `V = (cfgAt t).procState p |>.U`,
there exists a start step `s ≤ t` such that:
1. `cfgAt s` is `⟨V, p⟩`-total (`IsTotal (alg1CfgAt hkn hm inp α s) V p`), and
2. No other process `q ≠ p` performs an active swap on `B_{n-k}` during `[s, t)` (so any earlier
   decision step `t' < t` by a distinct process `p' ≠ p` satisfies `t' < s`!). -/
theorem observation2_lap_total {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) {t : ℕ} (ht : t < α.length)
    (hlap : Alg1LapCompleteAt hkn hm inp α t ht) :
    let p := α[t]'ht
    let V := ((alg1CfgAt hkn hm inp α t).procState p).U
    ∃ s ≤ t,
      IsTotal (alg1CfgAt hkn hm inp α s) V p ∧
      ∀ (u : ℕ) (hu : u < α.length), s ≤ u → u < t → α[u]'hu ≠ p →
        ((alg1CfgAt hkn hm inp α u).procState (α[u]'hu)).decided = none →
        ((alg1CfgAt hkn hm inp α u).procState (α[u]'hu)).idx.val + 1 ≠ n - k := by
  intro p V
  rcases hlap with ⟨hdec, hidx_last, hconf, hobj_last⟩
  obtain ⟨s, hst, hs_st, hs_idx, hs_obj⟩ :=
    alg1_pass_prefix_inv hkn hm inp α p (Nat.le_of_lt ht) hdec hconf
  -- Backward induction from `t` down to `s` on the final object `B_{n-k}`:
  let lastIdx : Fin (n - k) := ((alg1CfgAt hkn hm inp α t).procState p).idx
  have hback : ∀ d : ℕ, d ≤ t - s →
      (alg1CfgAt hkn hm inp α (t - d)).objVal lastIdx = ⟨V, some p⟩ ∧
      ∀ (u : ℕ) (hu : u < α.length), t - d ≤ u → u < t → α[u]'hu ≠ p →
        ((alg1CfgAt hkn hm inp α u).procState (α[u]'hu)).decided = none →
        ((alg1CfgAt hkn hm inp α u).procState (α[u]'hu)).idx ≠ lastIdx := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨by simpa using hobj_last, fun u _ h1 h2 => False.elim (by omega)⟩
    | succ d ihd =>
      intro hd
      obtain ⟨hcur, hcur_ne⟩ := ihd (Nat.le_of_succ_le hd)
      set u := t - (d + 1)
      have hu1 : u + 1 = t - d := by omega
      have hult : u < α.length := by omega
      have hsu : s ≤ u := by omega
      have hut : u < t := by omega
      rw [← hu1, alg1CfgAt_succ hkn hm inp α hult] at hcur
      have hstep : (alg1CfgAt hkn hm inp α u).objVal lastIdx = ⟨V, some p⟩ ∧
          (α[u]'hult ≠ p → ((alg1CfgAt hkn hm inp α u).procState (α[u]'hult)).decided = none →
            ((alg1CfgAt hkn hm inp α u).procState (α[u]'hult)).idx ≠ lastIdx) := by
        by_cases hup : α[u]'hult = p
        · refine ⟨?_, fun hne => False.elim (hne hup)⟩
          have hidx_lt := hs_idx u hult hsu hut hup
          unfold DetAlgo.step alg1DetAlgo at hcur
          dsimp only at hcur
          rw [hup] at hcur
          cases hdu : ((alg1CfgAt hkn hm inp α u).procState p).decided with
          | some _ => rw [hdu] at hcur; exact hcur
          | none =>
            rw [hdu] at hcur
            dsimp only at hcur
            have hne : lastIdx ≠ ((alg1CfgAt hkn hm inp α u).procState p).idx := by
              intro heq; rw [← heq] at hidx_lt; omega
            simp only [hne, ↓reduceDIte] at hcur
            exact hcur
        · have how : (((alg1DetAlgo hkn hm).step (alg1CfgAt hkn hm inp α u) (α[u]'hult)).objVal
              lastIdx).owner = some p := by rw [hcur]
          have ⟨hunch, hidxne⟩ := alg1_obj_unchanged_of_owner_ne hkn hm _ hup lastIdx how
          exact ⟨by rw [← hunch]; exact hcur, fun _ => hidxne⟩
      refine ⟨hstep.1, ?_⟩
      intro u' hu' h1 h2 hne hdec'
      by_cases heq : u' = u
      · subst heq; exact hstep.2 hne hdec'
      · exact hcur_ne u' hu' (by omega) h2 hne hdec'
  obtain ⟨hlast_s, hno_touch⟩ := hback (t - s) le_rfl
  have hts : t - (t - s) = s := by omega
  rw [hts] at hlast_s hno_touch
  refine ⟨s, hst, ⟨by rw [hs_st], ?_⟩, ?_⟩
  · intro i
    by_cases hilt : i.val < lastIdx.val
    · exact hs_obj i hilt
    · have hieq : i = lastIdx := Fin.ext (by
        have h1 := i.isLt
        have h2 : lastIdx.val + 1 = n - k := hidx_last
        omega)
      rw [hieq]; exact hlast_s
  · intro u hu hsu hut hne hdec' heq
    apply hno_touch u hu hsu hut hne hdec'
    exact Fin.ext (by
      have h2 : lastIdx.val + 1 = n - k := hidx_last
      omega)

/-- **Observation 4 (Ovens 2023, guarded `2 ≤ m` `[Ovens23-E1]`):** If `m ≥ 2` and process `p`
decides value `x` at step `t` with local lap counter `V`, then `V x ≥ 2`. -/
theorem observation4_decide_ge_two {n k m : ℕ} (hkn : k < n) (hm2 : 2 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) {t : ℕ} (ht : t < α.length) {x : Fin m}
    (hdec : Alg1DecideAt hkn (by omega) inp α t ht x) :
    2 ≤ ((alg1CfgAt hkn (by omega) inp α t).procState (α[t]'ht)).U x := by
  have hcan := (canDecideAt_eq_true_iff _ _).1 hdec.2.2
  let j : Fin m := if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hjne : j ≠ x := by
    intro heq
    have hval := congrArg Fin.val heq
    by_cases h0 : x.val = 0
    · simp only [j, h0, ↓reduceIte] at hval; omega
    · simp only [j, h0, ↓reduceIte] at hval; omega
  have h2 := hcan j hjne
  omega

/-- **Erratum `[Ovens23-E1]` Witness (`m = 1` Counterexample to Unguarded Observation 4):**
When `m = 1` (`n = 2, k = 1`), process `0` decides `0` on its second step with `U 0 = 1 < 2`,
because `∀ j ≠ 0, U j + 2 ≤ U 0` is vacuously true on `Fin 1`. -/
theorem erratum_E1_m1_obs4_counterexample :
    let hkn : 1 < 2 := by omega
    let hm : 1 ≤ 1 := le_rfl
    let inp : Fin 2 → Fin 1 := fun _ => ⟨0, by omega⟩
    let α : List (Fin 2) := [⟨0, by omega⟩, ⟨0, by omega⟩]
    ((alg1CfgAt hkn hm inp α 2).procState ⟨0, by omega⟩).decided = some ⟨0, by omega⟩ ∧
    ((alg1CfgAt hkn hm inp α 2).procState ⟨0, by omega⟩).U ⟨0, by omega⟩ = 1 := by
  decide

/-- **Lemma 5 (Ovens 2023):** Between any `⟨V, p⟩`-total configuration at `s₁` and any later
`⟨V', p'⟩`-total configuration at `s₂` with `¬ domLE V V'`, there exist `n - k` distinct processes
`q : Fin (n - k) → Fin n` disjoint from `{p, p'}` that each take an active Swap step in `[s₁, s₂)`
and whose local lap counters at `s₂` dominate `V`. -/
theorem lemma5_total_transition_swappers {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (inp : Fin n → Fin m) (α : List (Fin n)) {s₁ s₂ : ℕ} (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ α.length)
    {V V' : Fin m → ℕ} {p p' : Fin n}
    (htot1 : IsTotal (alg1CfgAt hkn hm inp α s₁) V p)
    (htot2 : IsTotal (alg1CfgAt hkn hm inp α s₂) V' p')
    (hnot : ¬ domLE V V') :
    ∃ q : Fin (n - k) → Fin n,
      Function.Injective q ∧
      (∀ i : Fin (n - k), q i ≠ p ∧ q i ≠ p') ∧
      (∀ i : Fin (n - k), ∃ t : ℕ, ∃ ht : t < α.length,
        s₁ ≤ t ∧ t < s₂ ∧ α[t]'ht = q i ∧ Alg1ActiveAt hkn hm inp α t ht) ∧
      (∀ i : Fin (n - k), domLE V ((alg1CfgAt hkn hm inp α s₂).procState (q i)).U) := by
  classical
  -- For each object `i : Fin (n - k)`, define predicate `BadSwap i t`:
  -- `s₁ ≤ t < s₂`, `α[t]` is undecided, poised on `i`, with `¬ domLE V U`.
  let BadSwap (i : Fin (n - k)) (t : ℕ) : Prop :=
    ∃ ht : t < α.length, s₁ ≤ t ∧ t < s₂ ∧
      ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).decided = none ∧
      ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).idx = i ∧
      ¬ domLE V ((alg1CfgAt hkn hm inp α t).procState (α[t]'ht)).U
  have hexBad : ∀ i : Fin (n - k), ∃ t, BadSwap i t := by
    intro i
    by_contra hnone
    -- If no `BadSwap i t` occurs in `[s₁, s₂)`, then `domLE V ((cfgAt t).objVal i).U` holds up to `s₂`!
    have hdom : ∀ d : ℕ, d ≤ s₂ - s₁ →
        domLE V ((alg1CfgAt hkn hm inp α (s₁ + d)).objVal i).U := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [Nat.add_zero, htot1.2 i]
        exact domLE_refl V
      | succ d ihd =>
        intro hd
        have hprev := ihd (Nat.le_of_succ_le hd)
        have hult : s₁ + d < α.length := by omega
        rw [show s₁ + (d + 1) = (s₁ + d) + 1 by omega, alg1CfgAt_succ hkn hm inp α hult]
        unfold DetAlgo.step alg1DetAlgo
        dsimp only
        cases hdec : ((alg1CfgAt hkn hm inp α (s₁ + d)).procState (α[s₁ + d]'hult)).decided with
        | some _ => exact hprev
        | none =>
          dsimp only
          by_cases hi : i = ((alg1CfgAt hkn hm inp α (s₁ + d)).procState (α[s₁ + d]'hult)).idx
          · subst hi
            simp only [↓reduceDIte, alg1Objs, swapObjSpec]
            by_contra hnotV
            exact hnone ⟨s₁ + d, hult, by omega, by omega, hdec, rfl, hnotV⟩
          · simp only [hi, ↓reduceDIte]
            exact hprev
    have hfin := hdom (s₂ - s₁) le_rfl
    have hadd : s₁ + (s₂ - s₁) = s₂ := by omega
    rw [hadd, htot2.2 i] at hfin
    exact hnot hfin
  -- Pick the FIRST `t i := Nat.find (hexBad i)` for each object `i`!
  let tIdx (i : Fin (n - k)) : ℕ := Nat.find (hexBad i)
  have htSpec (i : Fin (n - k)) : BadSwap i (tIdx i) := Nat.find_spec (hexBad i)
  let q (i : Fin (n - k)) : Fin n := α[tIdx i]'(htSpec i).1
  -- Immediately before `tIdx i`, `B_i` still holds a lap counter dominating `V`!
  have hobj_dom (i : Fin (n - k)) :
      domLE V ((alg1CfgAt hkn hm inp α (tIdx i)).objVal i).U := by
    have hdom : ∀ d : ℕ, d ≤ tIdx i - s₁ →
        domLE V ((alg1CfgAt hkn hm inp α (s₁ + d)).objVal i).U := by
      intro d
      induction d with
      | zero =>
        intro _; simp only [Nat.add_zero, htot1.2 i]; exact domLE_refl V
      | succ d ihd =>
        intro hd
        have hprev := ihd (Nat.le_of_succ_le hd)
        have hult : s₁ + d < α.length := by have := (htSpec i).2.2.1; omega
        rw [show s₁ + (d + 1) = (s₁ + d) + 1 by omega, alg1CfgAt_succ hkn hm inp α hult]
        unfold DetAlgo.step alg1DetAlgo
        dsimp only
        cases hdec : ((alg1CfgAt hkn hm inp α (s₁ + d)).procState (α[s₁ + d]'hult)).decided with
        | some _ => exact hprev
        | none =>
          dsimp only
          by_cases hi : i = ((alg1CfgAt hkn hm inp α (s₁ + d)).procState (α[s₁ + d]'hult)).idx
          · rw [hi]
            simp only [↓reduceDIte, alg1Objs, swapObjSpec]
            by_contra hnotV
            exact Nat.find_min (hexBad i) (show s₁ + d < tIdx i by omega)
              ⟨hult, by omega, by have := (htSpec i).2.2.1; omega, hdec, hi.symm, hnotV⟩
          · simp only [hi, ↓reduceDIte]
            exact hprev
    have hfin := hdom (tIdx i - s₁) le_rfl
    have hadd : s₁ + (tIdx i - s₁) = tIdx i := by have := (htSpec i).2.1; omega
    rw [hadd] at hfin
    exact hfin
  -- Therefore immediately AFTER `tIdx i`, `q i` has local counter dominating `V`!
  have hq_dom_after (i : Fin (n - k)) :
      domLE V ((alg1CfgAt hkn hm inp α (tIdx i + 1)).procState (q i)).U := by
    rcases htSpec i with ⟨ht, _, _, hdec, hidx, _⟩
    rw [alg1CfgAt_succ hkn hm inp α ht]
    have hstep_st : (((alg1DetAlgo hkn hm).step (alg1CfgAt hkn hm inp α (tIdx i)) (q i)).procState
        (q i)) = alg1StepState hkn hm (q i)
          ((alg1CfgAt hkn hm inp α (tIdx i)).procState (q i))
          ((alg1CfgAt hkn hm inp α (tIdx i)).objVal i) := by
      have h1 := alg1_step_procState_self hkn hm (alg1CfgAt hkn hm inp α (tIdx i)) (q i) hdec
      rw [hidx] at h1
      exact h1
    rw [hstep_st]
    exact domLE_trans (hobj_dom i) (alg1StepState_resp_domLE hkn hm _ _ _ hdec)
  -- Hence at `s₂ ≥ tIdx i + 1`, `q i` dominates `V`!
  have hq_dom_s2 (i : Fin (n - k)) :
      domLE V ((alg1CfgAt hkn hm inp α s₂).procState (q i)).U := by
    have hle : tIdx i + 1 ≤ s₂ := by have := (htSpec i).2.2.1; omega
    exact domLE_trans (hq_dom_after i)
      (observation3_local_counter_mono hkn hm inp α (q i) hle h2)
  refine ⟨q, ?_, ?_, ?_, hq_dom_s2⟩
  · -- Injectivity of `q`: if `q i₁ = q i₂`, `tIdx i₁` cannot be `< tIdx i₂` nor `> tIdx i₂`.
    intro i₁ i₂ heq
    by_contra hne
    have ht_ne : tIdx i₁ ≠ tIdx i₂ := by
      intro hteq
      have h1 := (htSpec i₁).2.2.2.2.1
      have h2' := (htSpec i₂).2.2.2.2.1
      have hidx_eq : ((alg1CfgAt hkn hm inp α (tIdx i₁)).procState (α[tIdx i₁]'(htSpec i₁).1)).idx =
          ((alg1CfgAt hkn hm inp α (tIdx i₂)).procState (α[tIdx i₂]'(htSpec i₂).1)).idx := by
        simp [hteq]
      rw [h1, h2'] at hidx_eq
      exact hne hidx_eq
    rcases Nat.lt_or_gt_of_ne ht_ne with hlt | hgt
    · have hdom2 := domLE_trans (hq_dom_after i₁)
        (observation3_local_counter_mono hkn hm inp α (q i₁)
          (Nat.succ_le_of_lt hlt) (Nat.le_of_lt (htSpec i₂).1))
      rw [heq] at hdom2
      exact (htSpec i₂).2.2.2.2.2 hdom2
    · have hdom1 := domLE_trans (hq_dom_after i₂)
        (observation3_local_counter_mono hkn hm inp α (q i₂)
          (Nat.succ_le_of_lt hgt) (Nat.le_of_lt (htSpec i₁).1))
      rw [← heq] at hdom1
      exact (htSpec i₁).2.2.2.2.2 hdom1
  · -- `q i ≠ p` and `q i ≠ p'`
    intro i
    constructor
    · intro heqp
      have hmono := observation3_local_counter_mono hkn hm inp α p (htSpec i).2.1
        (Nat.le_of_lt (htSpec i).1)
      rw [htot1.1, ← heqp] at hmono
      exact (htSpec i).2.2.2.2.2 hmono
    · intro heqp'
      have hdom := hq_dom_s2 i
      rw [heqp', htot2.1] at hdom
      exact hnot hdom
  · -- Witness active step in `[s₁, s₂)`
    intro i
    rcases htSpec i with ⟨ht, hs1, hs2, hdec, _, _⟩
    exact ⟨tIdx i, ht, hs1, hs2, rfl, hdec⟩

/-- Pigeonhole helper: an injection `q : Fin (n - k) → Fin n` cannot miss a `(k + 1)`-element set. -/
private theorem pigeonhole_hits_k_plus_one {n k : ℕ} (hkn : k < n)
    (q : Fin (n - k) → Fin n) (hq : Function.Injective q)
    (S : Finset (Fin n)) (hS : S.card = k + 1) :
    ∃ i : Fin (n - k), q i ∈ S := by
  classical
  by_contra hnone
  push Not at hnone
  have hsub : Finset.univ.image q ⊆ Finset.univ \ S := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨i, _, rfl⟩
    exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnone i⟩
  have hc1 : (Finset.univ.image q).card = n - k := by
    rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_fin]
  have hc2 : (Finset.univ \ S).card + S.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hle := Finset.card_le_card hsub
  omega

/-- **Lemma 6 (Ovens 2023):** Algorithm 1 satisfies `k`-agreement for all `1 ≤ k < n` and `2 ≤ m`. -/
theorem lemma6_alg1_k_agreement {n k m : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hm2 : 2 ≤ m) :
    (alg1DetAlgo hkn (by omega : 1 ≤ m)).KAgreement k := by
  classical
  have hm : 1 ≤ m := by omega
  intro inp α
  by_contra hgt
  have hcard : k + 1 ≤ ((alg1DetAlgo hkn hm).decidedSet
      ((alg1DetAlgo hkn hm).exec ((alg1DetAlgo hkn hm).initConfig inp) α)).card := by omega
  -- Pick a `(k + 1)`-element subset of decided values `Dsub`.
  obtain ⟨Dsub, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hcard
  -- For each decided value `x ∈ Dsub`, find the earliest step `t_x < α.length` at which some
  -- process decides `x`.
  have hex_first : ∀ x ∈ Dsub, ∃ t < α.length, ∃ ht : t < α.length,
      Alg1DecideAt hkn hm inp α t ht x := by
    intro x hx
    have hmem := (DetAlgo.mem_decidedSet_iff _ _ x).1 (hDsub hx)
    obtain ⟨p, hp⟩ := hmem
    have hex_t : ∃ t, t ≤ α.length ∧
        ((alg1CfgAt hkn hm inp α t).procState p).decided = some x :=
      ⟨α.length, le_rfl, by
        unfold alg1CfgAt
        rw [List.take_length]
        exact hp⟩
    let t₀ := Nat.find hex_t
    have ht₀_spec := Nat.find_spec hex_t
    have ht₀_pos : 1 ≤ t₀ := by
      by_contra h0
      have hz : t₀ = 0 := by omega
      have h0d : ((alg1CfgAt hkn hm inp α t₀).procState p).decided = some x := ht₀_spec.2
      rw [hz] at h0d
      simp [alg1CfgAt, DetAlgo.initConfig, alg1DetAlgo, alg1InitState] at h0d
    have hlt : t₀ - 1 < α.length := by omega
    have hpre : ((alg1CfgAt hkn hm inp α (t₀ - 1)).procState p).decided = none := by
      cases hd : ((alg1CfgAt hkn hm inp α (t₀ - 1)).procState p).decided with
      | none => rfl
      | some y =>
        have hf := alg1_procState_frozen_of_decided hkn hm inp α p (by omega : t₀ - 1 ≤ t₀)
          ht₀_spec.1 hd
        rw [hf, hd] at ht₀_spec
        have hxy : y = x := Option.some.inj ht₀_spec.2
        exact False.elim (Nat.find_min hex_t (show t₀ - 1 < t₀ by omega) ⟨by omega, hxy ▸ hd⟩)
    have hpost : ((alg1CfgAt hkn hm inp α ((t₀ - 1) + 1)).procState p).decided = some x := by
      rw [Nat.sub_add_cancel ht₀_pos]; exact ht₀_spec.2
    obtain ⟨_, hdecAt, _⟩ := alg1_decide_step_of_decided hkn hm inp α hlt hpre hpost
    exact ⟨t₀ - 1, hlt, hlt, hdecAt⟩
  -- For each `x ∈ Dsub`, let `firstT x` be the minimum step time at which `x` is decided.
  let firstT (x : Fin m) : ℕ :=
    if hx : x ∈ Dsub then Nat.find (hex_first x hx) else 0
  have hfirstT_spec : ∀ x ∈ Dsub, ∃ ht : firstT x < α.length,
      Alg1DecideAt hkn hm inp α (firstT x) ht x := by
    intro x hx
    have hf : firstT x = Nat.find (hex_first x hx) := by simp [firstT, hx]
    rw [hf]
    exact (Nat.find_spec (hex_first x hx)).2
  -- `firstT` is injective on `Dsub` because at most one value is decided at any single step!
  have hfirstT_inj : Set.InjOn firstT Dsub := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨ht₁, hd₁⟩ := hfirstT_spec x₁ hx₁
    obtain ⟨ht₂, hd₂⟩ := hfirstT_spec x₂ hx₂
    have heq' : argmaxMin hm ((alg1CfgAt hkn hm inp α (firstT x₁)).procState
        (α[firstT x₁]'ht₁)).U = x₂ := by
      convert hd₂.2.1 using 1
      simp [heq]
    exact hd₁.2.1.symm.trans heq'
  -- Order the `k + 1` decision times strictly: `t 0 < t 1 < ... < t k`.
  let Tset : Finset ℕ := Dsub.image firstT
  have hTcard : Tset.card = k + 1 := by
    rw [Finset.card_image_of_injOn hfirstT_inj, hDcard]
  let tEmb : Fin (k + 1) ↪o ℕ := Tset.orderEmbOfFin hTcard
  have ht_lt : ∀ j : Fin (k + 1), tEmb j < α.length := by
    intro j
    have hmem : tEmb j ∈ Tset := Finset.orderEmbOfFin_mem Tset hTcard j
    rcases Finset.mem_image.1 hmem with ⟨x, hx, hfx⟩
    rw [← hfx]
    exact (hfirstT_spec x hx).1
  let p : Fin (k + 1) → Fin n := fun j => α[tEmb j]'(ht_lt j)
  let V : Fin (k + 1) → (Fin m → ℕ) := fun j => ((alg1CfgAt hkn hm inp α (tEmb j)).procState (p j)).U
  let x : Fin (k + 1) → Fin m := fun j => argmaxMin hm (V j)
  have hdecAt : ∀ j : Fin (k + 1), Alg1DecideAt hkn hm inp α (tEmb j) (ht_lt j) (x j) := by
    intro j
    have hmem : tEmb j ∈ Tset := Finset.orderEmbOfFin_mem Tset hTcard j
    rcases Finset.mem_image.1 hmem with ⟨x₀, hx₀, hfx⟩
    obtain ⟨ht₀, hd₀⟩ := hfirstT_spec x₀ hx₀
    have hxeq : x j = x₀ := by
      unfold x V p
      convert hd₀.2.1 using 1
      simp [hfx]
    rw [hxeq]
    convert hd₀ using 1
    simp [hfx]
  -- Distinct `j` yield distinct values `x j` and distinct processes `p j`!
  have hx_inj : Function.Injective x := by
    intro j₁ j₂ heq
    have hmem₁ : tEmb j₁ ∈ Tset := Finset.orderEmbOfFin_mem Tset hTcard j₁
    have hmem₂ : tEmb j₂ ∈ Tset := Finset.orderEmbOfFin_mem Tset hTcard j₂
    rcases Finset.mem_image.1 hmem₁ with ⟨x₁, hx₁, hfx₁⟩
    rcases Finset.mem_image.1 hmem₂ with ⟨x₂, hx₂, hfx₂⟩
    have h1 : x j₁ = x₁ := by
      obtain ⟨_, hd₁⟩ := hfirstT_spec x₁ hx₁
      unfold x V p; convert hd₁.2.1 using 1; simp [hfx₁]
    have h2 : x j₂ = x₂ := by
      obtain ⟨_, hd₂⟩ := hfirstT_spec x₂ hx₂
      unfold x V p; convert hd₂.2.1 using 1; simp [hfx₂]
    have hx12 : x₁ = x₂ := by rw [← h1, ← h2, heq]
    apply tEmb.injective
    rw [← hfx₁, ← hfx₂, hx12]
  have hp_decided_after : ∀ j : Fin (k + 1),
      ((alg1CfgAt hkn hm inp α (tEmb j + 1)).procState (p j)).decided = some (x j) ∧
      ((alg1CfgAt hkn hm inp α (tEmb j + 1)).procState (p j)).U = V j := by
    intro j
    rcases hdecAt j with ⟨⟨hdec, hidx_last, hconf, hobj⟩, harg, hcan⟩
    rw [alg1CfgAt_succ hkn hm inp α (ht_lt j)]
    have hstep : ((alg1DetAlgo hkn hm).step (alg1CfgAt hkn hm inp α (tEmb j)) (p j)).procState (p j) =
        alg1StepState hkn hm (p j) ((alg1CfgAt hkn hm inp α (tEmb j)).procState (p j))
          ⟨V j, some (p j)⟩ := by
      have h1 := alg1_step_procState_self hkn hm (alg1CfgAt hkn hm inp α (tEmb j)) (p j) hdec
      rw [hobj] at h1
      exact h1
    rw [hstep]
    unfold alg1StepState
    rw [hdec]
    have hnext : ¬ (((alg1CfgAt hkn hm inp α (tEmb j)).procState (p j)).idx.val + 1 < n - k) := by
      have : ((alg1CfgAt hkn hm inp α (tEmb j)).procState (p j)).idx.val + 1 = n - k := hidx_last
      omega
    have hveq : vecEqBool (V j) (V j) = true := (vecEqBool_eq_true_iff _ _).2 rfl
    have hmax : (fun r => max (V j r) (V j r)) = V j := funext fun r => max_self _
    have hconf_p : ((alg1CfgAt hkn hm inp α (tEmb j)).procState (p j)).conflict = false := hconf
    have harg_p : argmaxMin hm (V j) = x j := harg
    have hcan_p : canDecideAt (V j) (x j) = true := hcan
    have hU_p : ((alg1CfgAt hkn hm inp α (tEmb j)).procState (p j)).U = V j := rfl
    dsimp only
    rw [hU_p]
    simp only [hnext, ↓reduceDIte, hconf_p, hveq, Bool.not_true, bne_self_eq_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hmax, harg_p, hcan_p, and_self]
  have hp_inj : Function.Injective p := by
    intro j₁ j₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htle : tEmb j₁ + 1 ≤ tEmb j₂ := Nat.succ_le_of_lt (tEmb.strictMono hlt)
      have hf := alg1_procState_frozen_of_decided hkn hm inp α (p j₁) htle
        (Nat.le_of_lt (ht_lt j₂)) (hp_decided_after j₁).1
      have hnone : ((alg1CfgAt hkn hm inp α (tEmb j₂)).procState (p j₂)).decided = none :=
        (hdecAt j₂).1.1
      rw [← heq, hf, (hp_decided_after j₁).1] at hnone
      cases hnone
    · have htle : tEmb j₂ + 1 ≤ tEmb j₁ := Nat.succ_le_of_lt (tEmb.strictMono hgt)
      have hf := alg1_procState_frozen_of_decided hkn hm inp α (p j₂) htle
        (Nat.le_of_lt (ht_lt j₁)) (hp_decided_after j₂).1
      have hnone : ((alg1CfgAt hkn hm inp α (tEmb j₁)).procState (p j₁)).decided = none :=
        (hdecAt j₁).1.1
      rw [heq, hf, (hp_decided_after j₂).1] at hnone
      cases hnone
  -- Obtain total configurations `s j ≤ tEmb j` via `Observation 2`, and prove `tEmb j₁ < s j₂`
  -- whenever `j₁ < j₂`!
  have hs_ex : ∀ j : Fin (k + 1), ∃ s ≤ tEmb j,
      IsTotal (alg1CfgAt hkn hm inp α s) (V j) (p j) ∧
      ∀ (u : ℕ) (hu : u < α.length), s ≤ u → u < tEmb j → α[u]'hu ≠ p j →
        ((alg1CfgAt hkn hm inp α u).procState (α[u]'hu)).decided = none →
        ((alg1CfgAt hkn hm inp α u).procState (α[u]'hu)).idx.val + 1 ≠ n - k :=
    fun j => observation2_lap_total hkn hm inp α (ht_lt j) (hdecAt j).1
  let s : Fin (k + 1) → ℕ := fun j => Classical.choose (hs_ex j)
  have hs_le : ∀ j, s j ≤ tEmb j := fun j => (Classical.choose_spec (hs_ex j)).1
  have hs_tot : ∀ j, IsTotal (alg1CfgAt hkn hm inp α (s j)) (V j) (p j) :=
    fun j => (Classical.choose_spec (hs_ex j)).2.1
  have hs_excl : ∀ j (u : ℕ) (hu : u < α.length), s j ≤ u → u < tEmb j → α[u]'hu ≠ p j →
      ((alg1CfgAt hkn hm inp α u).procState (α[u]'hu)).decided = none →
      ((alg1CfgAt hkn hm inp α u).procState (α[u]'hu)).idx.val + 1 ≠ n - k :=
    fun j => (Classical.choose_spec (hs_ex j)).2.2
  -- Key ordering from `[Ovens23-E2]` atomic bundling + `Observation 2`: `j₁ < j₂ → tEmb j₁ < s j₂`.
  have ht_lt_s : ∀ {j₁ j₂ : Fin (k + 1)}, j₁ < j₂ → tEmb j₁ < s j₂ := by
    intro j₁ j₂ hlt
    by_contra hge
    have hsu : s j₂ ≤ tEmb j₁ := by omega
    have hut : tEmb j₁ < tEmb j₂ := tEmb.strictMono hlt
    have hpne : p j₁ ≠ p j₂ := fun h => ne_of_lt hlt (hp_inj h)
    exact hs_excl j₂ (tEmb j₁) (ht_lt j₁) hsu hut hpne (hdecAt j₁).1.1 (hdecAt j₁).1.2.1
  have hs_lt : ∀ {j₁ j₂ : Fin (k + 1)}, j₁ < j₂ → s j₁ < s j₂ :=
    fun hlt => lt_of_le_of_lt (hs_le _) (ht_lt_s hlt)
  -- Define `ℓ j := V j (x j)` and decision margin `V j (x i) + 2 ≤ ℓ j` for `i ≠ j`.
  let ℓ : Fin (k + 1) → ℕ := fun j => V j (x j)
  have hmargin : ∀ {j i : Fin (k + 1)}, i ≠ j → V j (x i) + 2 ≤ ℓ j := by
    intro j i hne
    exact (canDecideAt_eq_true_iff _ _).1 (hdecAt j).2.2 (x i) (fun h => hne (hx_inj h))
  -- Helper: at ANY step `u ≤ α.length`, `(cfgAt u).procState (p j) |>.U ⪯ V j`!
  have hU_le_V : ∀ (j : Fin (k + 1)) (u : ℕ), u ≤ α.length →
      domLE ((alg1CfgAt hkn hm inp α u).procState (p j)).U (V j) := by
    intro j u hu
    by_cases hle : u ≤ tEmb j
    · exact observation3_local_counter_mono hkn hm inp α (p j) hle (Nat.le_of_lt (ht_lt j))
    · have hge : tEmb j + 1 ≤ u := by omega
      have hf := alg1_procState_frozen_of_decided hkn hm inp α (p j) hge hu (hp_decided_after j).1
      rw [hf, (hp_decided_after j).2]
      exact domLE_refl _
  let lastJ : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  let Pset : Finset (Fin n) := Finset.univ.image p
  have hPcard : Pset.card = k + 1 := by
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  -- **Step 1 of Lemma 6:** `∀ j : Fin (k + 1), j < lastJ → ℓ j ≤ ℓ lastJ`.
  have hstep1 : ∀ j : Fin (k + 1), j < lastJ → ℓ j ≤ ℓ lastJ := by
    by_contra hbad
    push Not at hbad
    -- Pick the MAXIMUM `j < lastJ` with `ℓ lastJ < ℓ j`!
    let BadJ : Finset (Fin (k + 1)) := Finset.univ.filter (fun j => j < lastJ ∧ ℓ lastJ < ℓ j)
    have hBadNE : BadJ.Nonempty := by
      rcases hbad with ⟨j, hjl, hgtl⟩
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hjl, hgtl⟩⟩
    let j := BadJ.max' hBadNE
    have hj_mem := Finset.mem_filter.1 (Finset.max'_mem BadJ hBadNE)
    have hjl : j < lastJ := hj_mem.2.1
    have hgtl : ℓ lastJ < ℓ j := hj_mem.2.2
    have hnot_dom : ¬ domLE (V j) (V lastJ) := by
      intro hdom
      have h1 : ℓ j ≤ V lastJ (x j) := hdom (x j)
      have h2 := hmargin (j := lastJ) (i := j) (ne_of_lt hjl)
      omega
    obtain ⟨q, hq_inj, hq_ne, hq_act, hq_dom⟩ := lemma5_total_transition_swappers hkn hm inp α
      (le_of_lt (hs_lt hjl)) (le_trans (hs_le lastJ) (Nat.le_of_lt (ht_lt lastJ)))
      (hs_tot j) (hs_tot lastJ) hnot_dom
    obtain ⟨idx, hq_in⟩ := pigeonhole_hits_k_plus_one hkn q hq_inj Pset hPcard
    rcases Finset.mem_image.1 hq_in with ⟨j', _, hqj'⟩
    have hj'_ne_j : j' ≠ j := fun h => (hq_ne idx).1 (by rw [← hqj', h])
    have hj'_ne_last : j' ≠ lastJ := fun h => (hq_ne idx).2 (by rw [← hqj', h])
    have hj'_gt_j : j < j' := by
      by_contra hle
      have hj'_lt : j' < j := lt_of_le_of_ne (not_lt.1 hle) hj'_ne_j
      obtain ⟨t', ht', hs1t', _, hαt', hact'⟩ := hq_act idx
      have hfrozen := alg1_procState_frozen_of_decided hkn hm inp α (p j')
        (by have := ht_lt_s hj'_lt; omega : tEmb j' + 1 ≤ t')
        (Nat.le_of_lt ht') (hp_decided_after j').1
      have hact'' : ((alg1CfgAt hkn hm inp α t').procState (α[t']'ht')).decided = none := hact'
      rw [hαt', ← hqj', hfrozen, (hp_decided_after j').1] at hact''
      cases hact''
    have hj'_lt_last : j' < lastJ := by
      have := j'.isLt
      exact lt_of_le_of_ne (by show j'.val ≤ k; omega) hj'_ne_last
    have hdom_jj' : domLE (V j) (V j') := by
      have h1 := hq_dom idx
      rw [← hqj'] at h1
      exact domLE_trans h1 (hU_le_V j' (s lastJ)
        (le_trans (hs_le lastJ) (Nat.le_of_lt (ht_lt lastJ))))
    have hℓ_gt : ℓ j < ℓ j' := by
      have h1 : ℓ j ≤ V j' (x j) := hdom_jj' (x j)
      have h2 := hmargin (j := j') (i := j) (ne_of_lt hj'_gt_j)
      omega
    have hj'_in : j' ∈ BadJ := Finset.mem_filter.2 ⟨Finset.mem_univ j', hj'_lt_last, lt_trans hgtl hℓ_gt⟩
    have hle_max := Finset.le_max' BadJ j' hj'_in
    exact not_lt_of_ge hle_max hj'_gt_j
  -- **Step 2 of Lemma 6:** Let `t_max ∈ {0..k-1}` maximize `ℓ` among `{0..k-1}`.
  let FirstK : Finset (Fin (k + 1)) := Finset.univ.filter (fun j => j < lastJ)
  have hFirstK_ne : FirstK.Nonempty :=
    ⟨⟨0, Nat.zero_lt_succ k⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, show 0 < k by omega⟩⟩
  obtain ⟨j_t, hj_t_mem, hj_t_max⟩ := Finset.exists_max_image FirstK ℓ hFirstK_ne
  have hj_t_lt : j_t < lastJ := (Finset.mem_filter.1 hj_t_mem).2
  have hℓt_ge2 : 2 ≤ ℓ j_t := observation4_decide_ge_two hkn hm2 inp α (ht_lt j_t) (hdecAt j_t)
  have hℓt_le_last : ℓ j_t ≤ ℓ lastJ := hstep1 j_t hj_t_lt
  -- By Observation 1, some step `u < s lastJ` (in fact `u < tEmb lastJ`) increments `x lastJ`
  -- from `ℓ j_t - 1` to `ℓ j_t` on Line 20!
  have hobs1 := observation1_increment_chain hkn hm inp α (x lastJ) hℓt_ge2
    (le_trans (hs_le lastJ) (Nat.le_of_lt (ht_lt lastJ)))
    (Or.inl ⟨p lastJ, by rw [(hs_tot lastJ).1]; exact hℓt_le_last⟩)
  obtain ⟨u, hu, hu_lt_s, hinc⟩ := hobs1
  let q_u := α[u]'hu
  let V_u := ((alg1CfgAt hkn hm inp α u).procState q_u).U
  have hVu_xlast : V_u (x lastJ) + 1 = ℓ j_t := hinc.2.2.2
  -- Show `∀ j < lastJ, ¬ domLE V_u (V j)` and hence `q_u ∉ {p 0, ..., p (k-1)}`!
  have hnot_dom_Vu : ∀ j : Fin (k + 1), j < lastJ → ¬ domLE V_u (V j) := by
    intro j hjl hdom
    have h1 : V_u (x lastJ) ≤ V j (x lastJ) := hdom (x lastJ)
    have h2 := hmargin (j := j) (i := lastJ) (ne_of_gt hjl)
    have h3 : ℓ j ≤ ℓ j_t := hj_t_max j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjl⟩)
    omega
  have hqu_not_firstK : ∀ j : Fin (k + 1), j < lastJ → q_u ≠ p j := by
    intro j hjl heq
    have hdom := hU_le_V j u (Nat.le_of_lt hu)
    rw [← heq] at hdom
    exact hnot_dom_Vu j hjl hdom
  -- Obtain `⟨V_u, q_u⟩`-total configuration at `s_q ≤ u` via `Observation 2`!
  obtain ⟨s_q, hsq_le, hsq_tot, _⟩ := observation2_lap_total hkn hm inp α hu hinc.1
  -- Build the `(k + 1)`-element set `Qset := (FirstK.image p) ∪ {q_u}` of size `k + 1`!
  let Qset : Finset (Fin n) := insert q_u (FirstK.image p)
  have hFirstK_card : FirstK.card = k := by
    have hfeq : FirstK = Finset.univ.erase lastJ := by
      ext j
      simp only [FirstK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · exact ne_of_lt
      · intro hne
        have := j.isLt
        exact lt_of_le_of_ne (by show j.val ≤ k; omega) hne
    rw [hfeq, Finset.card_erase_of_mem (Finset.mem_univ lastJ), Finset.card_univ, Fintype.card_fin]
    omega
  have hqu_not_mem : q_u ∉ FirstK.image p := by
    rintro hmem
    rcases Finset.mem_image.1 hmem with ⟨j, hj, heq⟩
    exact hqu_not_firstK j (Finset.mem_filter.1 hj).2 heq.symm
  have hQcard : Qset.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hqu_not_mem,
        Finset.card_image_of_injOn (fun a _ b _ h => hp_inj h), hFirstK_card]
  -- Compare `s_q` vs `s j_t`:
  by_cases hcmp : s_q ≤ s j_t
  · -- Subcase A: `s_q ≤ s j_t`. Since `¬ domLE V_u (V j_t)`, apply `Lemma 5`!
    obtain ⟨r, hr_inj, hr_ne, _, hr_dom⟩ := lemma5_total_transition_swappers hkn hm inp α
      hcmp (le_trans (hs_le j_t) (Nat.le_of_lt (ht_lt j_t)))
      hsq_tot (hs_tot j_t) (hnot_dom_Vu j_t hj_t_lt)
    obtain ⟨idx, hr_in⟩ := pigeonhole_hits_k_plus_one hkn r hr_inj Qset hQcard
    rcases Finset.mem_insert.1 hr_in with hreq | hrmem
    · exact (hr_ne idx).1 hreq
    · rcases Finset.mem_image.1 hrmem with ⟨j', hj', hrj'⟩
      have hdom := domLE_trans (hrj' ▸ hr_dom idx)
        (hU_le_V j' (s j_t) (le_trans (hs_le j_t) (Nat.le_of_lt (ht_lt j_t))))
      exact hnot_dom_Vu j' (Finset.mem_filter.1 hj').2 hdom
  · -- Subcase B: `s j_t < s_q`. Since `V_u (x j_t) ≤ V_u (x lastJ) = ℓ j_t - 1 < ℓ j_t`,
    -- `¬ domLE (V j_t) V_u`, so apply `Lemma 5`!
    have hnot_dom_t : ¬ domLE (V j_t) V_u := by
      intro hdom
      have h1 : ℓ j_t ≤ V_u (x j_t) := hdom (x j_t)
      have h2 : V_u (x j_t) ≤ V_u (x lastJ) := by
        rw [← hinc.2.1]
        exact argmaxMin_ge hm V_u (x j_t)
      omega
    obtain ⟨r, hr_inj, hr_ne, _, hr_dom⟩ := lemma5_total_transition_swappers hkn hm inp α
      (by omega : s j_t ≤ s_q) (le_trans hsq_le (Nat.le_of_lt hu))
      (hs_tot j_t) hsq_tot hnot_dom_t
    obtain ⟨idx, hr_in⟩ := pigeonhole_hits_k_plus_one hkn r hr_inj Qset hQcard
    rcases Finset.mem_insert.1 hr_in with hreq | hrmem
    · exact (hr_ne idx).2 hreq
    · rcases Finset.mem_image.1 hrmem with ⟨j', hj', hrj'⟩
      have hj'_ne : j' ≠ j_t := fun heq => (hr_ne idx).1 (by rw [← hrj', heq])
      have hdom := domLE_trans (hrj' ▸ hr_dom idx)
        (hU_le_V j' s_q (le_trans hsq_le (Nat.le_of_lt hu)))
      have h1 : ℓ j_t ≤ V j' (x j_t) := hdom (x j_t)
      have h2 := hmargin (j := j') (i := j_t) hj'_ne.symm
      have h3 : ℓ j' ≤ ℓ j_t := hj_t_max j' hj'
      omega

/-- **Lemma 7 (Ovens 2023):** Algorithm 1 satisfies validity for all `1 ≤ m` and `k < n`. -/
theorem lemma7_alg1_validity {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m) :
    (alg1DetAlgo hkn hm).Validity := by
  intro inp α
  -- Strong inductive invariant: every nonzero counter entry and every recorded decision equals
  -- some process's input, and every process always holds at least one nonzero entry.
  have hinv : ∀ (β : List (Fin n)) (C : DetConfig (alg1DetAlgo hkn hm)),
      (∀ p j, 1 ≤ (C.procState p).U j → ∃ q, inp q = j) →
      (∀ i j, 1 ≤ (C.objVal i).U j → ∃ q, inp q = j) →
      (∀ p, ∃ j₀, 1 ≤ (C.procState p).U j₀) →
      (∀ p v, (C.procState p).decided = some v → ∃ q, inp q = v) →
      (∀ p v, (((alg1DetAlgo hkn hm).exec C β).procState p).decided = some v →
        ∃ q, inp q = v) := by
    intro β
    induction β with
    | nil => intro C _ _ _ hD; exact hD
    | cons a β ih =>
      intro C hP hO hPos hD
      apply ih ((alg1DetAlgo hkn hm).step C a)
      · -- Preserve `hP`
        intro p j hj
        by_cases hpa : p = a
        · subst hpa
          cases hdec : (C.procState p).decided with
          | some _ =>
            have hst : ((alg1DetAlgo hkn hm).step C p).procState p = C.procState p := by
              unfold DetAlgo.step alg1DetAlgo; dsimp only; rw [hdec]
            rw [hst] at hj; exact hP p j hj
          | none =>
            have hst := alg1_step_procState_self hkn hm C p hdec
            rw [hst] at hj
            unfold alg1StepState at hj
            rw [hdec] at hj
            dsimp only at hj
            let U1 : Fin m → ℕ := fun x =>
              max ((C.procState p).U x) ((C.objVal (C.procState p).idx).U x)
            have hU1_valid : ∀ x, 1 ≤ U1 x → ∃ q, inp q = x := by
              intro x hx
              unfold U1 at hx
              rcases le_total ((C.procState p).U x) ((C.objVal (C.procState p).idx).U x) with h | h
              · rw [max_eq_right h] at hx; exact hO _ x hx
              · rw [max_eq_left h] at hx; exact hP p x hx
            split_ifs at hj with h1 h2 h3
            · exact hU1_valid j hj
            · exact hU1_valid j hj
            · exact hU1_valid j hj
            · dsimp only at hj
              by_cases hjv : j = argmaxMin hm U1
              · subst hjv
                obtain ⟨j₀, hj₀⟩ := hPos p
                have hposMax : 1 ≤ U1 (argmaxMin hm U1) :=
                  le_trans (le_trans hj₀ (le_max_left _ _)) (argmaxMin_ge hm U1 j₀)
                exact hU1_valid _ hposMax
              · rw [Function.update_of_ne hjv] at hj
                exact hU1_valid j hj
        · rw [(alg1DetAlgo hkn hm).step_procState_ne C a hpa] at hj
          exact hP p j hj
      · -- Preserve `hO`
        intro i j hj
        cases hdec : (C.procState a).decided with
        | some _ =>
          rw [alg1_step_of_decided hkn hm C a hdec] at hj
          exact hO i j hj
        | none =>
          rw [alg1_step_objVal_eq hkn hm C a hdec i] at hj
          by_cases hieq : i = (C.procState a).idx
          · simp only [hieq, ↓reduceIte] at hj
            exact hP a j hj
          · simp only [hieq, ↓reduceIte] at hj
            exact hO i j hj
      · -- Preserve `hPos` via `alg1_step_domLE`
        intro p
        obtain ⟨j₀, hj₀⟩ := hPos p
        exact ⟨j₀, le_trans hj₀ (alg1_step_domLE hkn hm C a p j₀)⟩
      · -- Preserve `hD`
        intro p v hv
        by_cases hpa : p = a
        · subst hpa
          cases hdec : (C.procState p).decided with
          | some w =>
            rw [alg1_step_of_decided hkn hm C p hdec, hdec] at hv
            have hwv : w = v := Option.some.inj hv
            exact hD p v (hwv ▸ hdec)
          | none =>
            rw [alg1_step_procState_self hkn hm C p hdec] at hv
            unfold alg1StepState at hv
            rw [hdec] at hv
            dsimp only at hv
            let U1 : Fin m → ℕ := fun x =>
              max ((C.procState p).U x) ((C.objVal (C.procState p).idx).U x)
            by_cases h1 : (C.procState p).idx.val + 1 < n - k
            · simp only [h1, ↓reduceDIte] at hv; cases hv
            · simp only [h1, ↓reduceDIte] at hv
              by_cases h2 :
                  ((C.procState p).conflict ||
                    (!vecEqBool (C.objVal (C.procState p).idx).U (C.procState p).U ||
                      (C.objVal (C.procState p).idx).owner != some p)) = true
              · rw [ite_eq_left h2] at hv; cases hv
              · rw [ite_eq_right h2] at hv
                by_cases h3 : canDecideAt U1 (argmaxMin hm U1) = true
                · rw [ite_eq_left h3] at hv
                  have hv_eq : argmaxMin hm U1 = v := Option.some.inj hv
                  obtain ⟨j₀, hj₀⟩ := hPos p
                  have hposV : 1 ≤ U1 v := by
                    rw [← hv_eq]
                    exact le_trans (le_trans hj₀ (le_max_left _ _)) (argmaxMin_ge hm U1 j₀)
                  unfold U1 at hposV
                  rcases le_total ((C.procState p).U v) ((C.objVal (C.procState p).idx).U v) with h | h
                  · rw [max_eq_right h] at hposV; exact hO _ v hposV
                  · rw [max_eq_left h] at hposV; exact hP p v hposV
                · rw [ite_eq_right h3] at hv
                  cases hv
        · rw [(alg1DetAlgo hkn hm).step_procState_ne C a hpa] at hv
          exact hD p v hv
  apply hinv α ((alg1DetAlgo hkn hm).initConfig inp)
  · intro p j hj
    simp only [DetAlgo.initConfig, alg1DetAlgo, alg1InitState] at hj
    split_ifs at hj with heq
    · exact ⟨p, heq.symm⟩
    · omega
  · intro i j hj
    simp only [DetAlgo.initConfig, alg1DetAlgo, alg1Objs, swapObjSpec, alg1InitObj] at hj
    omega
  · intro p
    exact ⟨inp p, by simp [DetAlgo.initConfig, alg1DetAlgo, alg1InitState]⟩
  · intro p v hv
    simp [DetAlgo.initConfig, alg1DetAlgo, alg1InitState] at hv

/-- Solo execution helper: `p` runs `t` consecutive steps from `C`. -/
private def alg1SoloRun {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (C : DetConfig (alg1DetAlgo hkn hm)) (p : Fin n) (t : ℕ) :
    DetConfig (alg1DetAlgo hkn hm) :=
  (alg1DetAlgo hkn hm).exec C (List.replicate t p)

/-- Additivity of `alg1SoloRun` in step count. -/
private theorem alg1SoloRun_add {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (C : DetConfig (alg1DetAlgo hkn hm)) (p : Fin n) (t₁ t₂ : ℕ) :
    alg1SoloRun hkn hm C p (t₁ + t₂) = alg1SoloRun hkn hm (alg1SoloRun hkn hm C p t₁) p t₂ := by
  unfold alg1SoloRun
  rw [List.replicate_add, DetAlgo.exec_append]

/-- Once `p` has decided in `alg1SoloRun`, any additional solo steps keep `p` decided. -/
private theorem alg1SoloRun_decided_mono {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (C : DetConfig (alg1DetAlgo hkn hm)) (p : Fin n) (t : ℕ)
    (hdec : ((C.procState p).decided).isSome) :
    (((alg1SoloRun hkn hm C p t).procState p).decided).isSome := by
  cases hd : (C.procState p).decided with
  | none => simp [hd] at hdec
  | some v =>
    have h2 : (((alg1DetAlgo hkn hm).exec C (List.replicate t p)).procState p).decided = some v :=
      (alg1DetAlgo hkn hm).exec_decided_mono C (List.replicate t p) hd
    simp [alg1SoloRun, h2]

/-- Pass 1 (finishing the current partial loop): from ANY configuration `C`, in `d - idx ≤ n - k`
solo steps, `p` either decides or reaches `idx = 0, conflict = false`. -/
private theorem alg1_solo_finish_pass {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (p : Fin n) :
    ∀ (rem : ℕ) (C : DetConfig (alg1DetAlgo hkn hm)),
      (C.procState p).idx.val + rem = n - k →
      let C' := alg1SoloRun hkn hm C p rem
      ((C'.procState p).decided).isSome ∨
        ((C'.procState p).idx.val = 0 ∧ (C'.procState p).conflict = false) := by
  intro rem
  induction rem with
  | zero =>
    intro C hrem
    have := (C.procState p).idx.isLt
    omega
  | succ rem ih =>
    intro C hrem
    cases hdec : (C.procState p).decided with
    | some v =>
      left
      exact alg1SoloRun_decided_mono hkn hm C p (rem + 1) (by simp [hdec])
    | none =>
      have hstep_st := alg1_step_procState_self hkn hm C p hdec
      cases rem with
      | zero =>
        -- Last step of the pass: `idx.val + 1 = n - k`.
        have hstep_eq : alg1SoloRun hkn hm C p 1 = (alg1DetAlgo hkn hm).step C p := by
          simp [alg1SoloRun]
        dsimp only
        rw [hstep_eq, hstep_st]
        unfold alg1StepState
        rw [hdec]
        dsimp only
        have hnot : ¬ ((C.procState p).idx.val + 1 < n - k) := by omega
        rw [dite_eq_right hnot]
        by_cases h2 :
            ((C.procState p).conflict ||
              (!vecEqBool (C.objVal (C.procState p).idx).U (C.procState p).U ||
                (C.objVal (C.procState p).idx).owner != some p)) = true
        · rw [ite_eq_left h2]; right; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right h2]
          by_cases h3 :
              canDecideAt (fun j => max ((C.procState p).U j) ((C.objVal (C.procState p).idx).U j))
                (argmaxMin hm fun j => max ((C.procState p).U j) ((C.objVal (C.procState p).idx).U j)) = true
          · rw [ite_eq_left h3]; left; simp
          · rw [ite_eq_right h3]; right; exact ⟨rfl, rfl⟩
      | succ rem' =>
        have hlt : (C.procState p).idx.val + 1 < n - k := by omega
        have hnext_st : (((alg1DetAlgo hkn hm).step C p).procState p).idx.val =
            (C.procState p).idx.val + 1 := by
          rw [hstep_st]
          unfold alg1StepState
          rw [hdec]
          simp [hlt]
        have hrun : alg1SoloRun hkn hm C p (rem' + 2) =
            alg1SoloRun hkn hm ((alg1DetAlgo hkn hm).step C p) p (rem' + 1) := by
          simp [alg1SoloRun, List.replicate_succ]
        dsimp only
        rw [hrun]
        exact ih ((alg1DetAlgo hkn hm).step C p) (by omega)

/-- Pass 2 (full sweep from `idx = 0`): after `n - k` solo steps starting at `idx = 0`, `p` either
decides or returns to `idx = 0, conflict = false` with `p.U` dominating EVERY object `B_i`. -/
private theorem alg1_solo_sweep_domAll {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (p : Fin n) (C : DetConfig (alg1DetAlgo hkn hm))
    (hidx0 : (C.procState p).idx.val = 0) :
    let C' := alg1SoloRun hkn hm C p (n - k)
    ((C'.procState p).decided).isSome ∨
      ((C'.procState p).idx.val = 0 ∧ (C'.procState p).conflict = false ∧
       ∀ i : Fin (n - k), domLE (C'.objVal i).U (C'.procState p).U) := by
  -- Induct on prefix length `s < n - k` showing `p` reaches `idx = s` with `∀ i < s, obj_i.U ⪯ p.U`.
  have hpref : ∀ s : ℕ, s < n - k →
      let Cs := alg1SoloRun hkn hm C p s
      ((Cs.procState p).decided).isSome ∨
        ((Cs.procState p).idx.val = s ∧
         ∀ i : Fin (n - k), i.val < s → domLE (Cs.objVal i).U (Cs.procState p).U) := by
    intro s
    induction s with
    | zero =>
      intro _
      right
      exact ⟨hidx0, fun i hi => False.elim (by omega)⟩
    | succ s ih =>
      intro hs
      rcases ih (Nat.lt_of_succ_lt hs) with hdec | ⟨hidx_s, hdom_s⟩
      · left
        rw [alg1SoloRun_add]
        exact alg1SoloRun_decided_mono hkn hm _ p 1 hdec
      · set Cs := alg1SoloRun hkn hm C p s
        have hstep_run : alg1SoloRun hkn hm C p (s + 1) = (alg1DetAlgo hkn hm).step Cs p := by
          rw [alg1SoloRun_add]; simp [alg1SoloRun, Cs]
        dsimp only
        rw [hstep_run]
        cases hdec_s : (Cs.procState p).decided with
        | some v =>
          left
          rw [alg1_step_of_decided hkn hm Cs p hdec_s, hdec_s]; simp
        | none =>
          right
          have hst := alg1_step_procState_self hkn hm Cs p hdec_s
          have hdom_step : domLE (Cs.procState p).U (((alg1DetAlgo hkn hm).step Cs p).procState p).U :=
            alg1_step_domLE hkn hm Cs p p
          have hidx_lt : (Cs.procState p).idx.val + 1 < n - k := by omega
          refine ⟨?_, ?_⟩
          · rw [hst]; unfold alg1StepState; rw [hdec_s]; dsimp only; simp only [hidx_lt, ↓reduceDIte]; omega
          · intro i hi
            rw [alg1_step_objVal_eq hkn hm Cs p hdec_s i]
            by_cases hieq : i = (Cs.procState p).idx
            · simp only [hieq, ↓reduceIte]
              exact hdom_step
            · simp only [hieq, ↓reduceIte]
              have hilt : i.val < s := by
                have hne : i.val ≠ s := fun h => hieq (Fin.ext (by omega))
                omega
              exact domLE_trans (hdom_s i hilt) hdom_step
  -- Apply `hpref` at `s = n - k - 1`, then take the final `(n - k)`-th step!
  have hs_lt : n - k - 1 < n - k := by omega
  rcases hpref (n - k - 1) hs_lt with hdec | ⟨hidx_last, hdom_prev⟩
  · left
    have hsplit : alg1SoloRun hkn hm C p (n - k) =
        alg1SoloRun hkn hm (alg1SoloRun hkn hm C p (n - k - 1)) p 1 := by
      calc alg1SoloRun hkn hm C p (n - k)
          = alg1SoloRun hkn hm C p ((n - k - 1) + 1) :=
            congrArg (alg1SoloRun hkn hm C p) (by omega)
        _ = alg1SoloRun hkn hm (alg1SoloRun hkn hm C p (n - k - 1)) p 1 :=
            alg1SoloRun_add hkn hm C p (n - k - 1) 1
    rw [hsplit]
    exact alg1SoloRun_decided_mono hkn hm _ p 1 hdec
  · set Clast := alg1SoloRun hkn hm C p (n - k - 1)
    have hrun_last : alg1SoloRun hkn hm C p (n - k) = (alg1DetAlgo hkn hm).step Clast p := by
      calc alg1SoloRun hkn hm C p (n - k)
          = alg1SoloRun hkn hm C p ((n - k - 1) + 1) :=
            congrArg (alg1SoloRun hkn hm C p) (by omega)
        _ = alg1SoloRun hkn hm Clast p 1 := alg1SoloRun_add hkn hm C p (n - k - 1) 1
        _ = (alg1DetAlgo hkn hm).step Clast p := by simp [alg1SoloRun]
    dsimp only
    rw [hrun_last]
    cases hdec_l : (Clast.procState p).decided with
    | some v =>
      left
      rw [alg1_step_of_decided hkn hm Clast p hdec_l, hdec_l]; simp
    | none =>
      have hst := alg1_step_procState_self hkn hm Clast p hdec_l
      have hdom_step : domLE (Clast.procState p).U
          (((alg1DetAlgo hkn hm).step Clast p).procState p).U :=
        alg1_step_domLE hkn hm Clast p p
      have hall_dom : ∀ i : Fin (n - k),
          domLE (((alg1DetAlgo hkn hm).step Clast p).objVal i).U
            (((alg1DetAlgo hkn hm).step Clast p).procState p).U := by
        intro i
        rw [alg1_step_objVal_eq hkn hm Clast p hdec_l i]
        by_cases hieq : i = (Clast.procState p).idx
        · simp only [hieq, ↓reduceIte]; exact hdom_step
        · simp only [hieq, ↓reduceIte]
          have hilt : i.val < n - k - 1 := by
            have hne : i.val ≠ n - k - 1 := fun h => hieq (Fin.ext (by omega))
            have := i.isLt; omega
          exact domLE_trans (hdom_prev i hilt) hdom_step
      have hnot : ¬ ((Clast.procState p).idx.val + 1 < n - k) := by omega
      cases hd_after : (((alg1DetAlgo hkn hm).step Clast p).procState p).decided with
      | some v => left; rfl
      | none =>
        right
        refine ⟨?_, ?_, hall_dom⟩
        · rw [hst] at hd_after ⊢
          unfold alg1StepState at hd_after ⊢
          rw [hdec_l] at hd_after ⊢
          dsimp only at hd_after ⊢
          rw [dite_eq_right hnot] at hd_after ⊢
          by_cases h2 :
              ((Clast.procState p).conflict ||
                (!vecEqBool (Clast.objVal (Clast.procState p).idx).U (Clast.procState p).U ||
                  (Clast.objVal (Clast.procState p).idx).owner != some p)) = true
          · rw [ite_eq_left h2]
          · rw [ite_eq_right h2] at hd_after ⊢
            by_cases h3 :
                canDecideAt
                  (fun j => max ((Clast.procState p).U j) ((Clast.objVal (Clast.procState p).idx).U j))
                  (argmaxMin hm fun j =>
                    max ((Clast.procState p).U j) ((Clast.objVal (Clast.procState p).idx).U j)) = true
            · rw [ite_eq_left h3] at hd_after; cases hd_after
            · rw [ite_eq_right h3]
        · rw [hst] at hd_after ⊢
          unfold alg1StepState at hd_after ⊢
          rw [hdec_l] at hd_after ⊢
          dsimp only at hd_after ⊢
          rw [dite_eq_right hnot] at hd_after ⊢
          by_cases h2 :
              ((Clast.procState p).conflict ||
                (!vecEqBool (Clast.objVal (Clast.procState p).idx).U (Clast.procState p).U ||
                  (Clast.objVal (Clast.procState p).idx).owner != some p)) = true
          · rw [ite_eq_left h2]
          · rw [ite_eq_right h2] at hd_after ⊢
            by_cases h3 :
                canDecideAt
                  (fun j => max ((Clast.procState p).U j) ((Clast.objVal (Clast.procState p).idx).U j))
                  (argmaxMin hm fun j =>
                    max ((Clast.procState p).U j) ((Clast.objVal (Clast.procState p).idx).U j)) = true
            · rw [ite_eq_left h3] at hd_after; cases hd_after
            · rw [ite_eq_right h3]

/-- Helper: one full pass (`n - k` steps) from a `DomAll` state at `idx = 0, conflict = false`
either decides, completes a lap (incrementing `v = argmaxMin U` by 1 while preserving `DomAll`),
or leaves the configuration `⟨V, p⟩`-total at `idx = 0, conflict = false`. -/
private theorem alg1_solo_pass_from_domAll {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (p : Fin n) (C : DetConfig (alg1DetAlgo hkn hm))
    (hdec : (C.procState p).decided = none)
    (hidx0 : (C.procState p).idx.val = 0)
    (_hconf0 : (C.procState p).conflict = false)
    (hdom : ∀ i : Fin (n - k), domLE (C.objVal i).U (C.procState p).U) :
    let V := (C.procState p).U
    let v := argmaxMin hm V
    let C' := alg1SoloRun hkn hm C p (n - k)
    ((C'.procState p).decided).isSome ∨
      -- Case 1: became `⟨V, p⟩`-total at `idx = 0, conflict = false` (didn't complete a lap yet).
      ((C'.procState p).decided = none ∧ (C'.procState p).idx.val = 0 ∧
       (C'.procState p).conflict = false ∧ IsTotal C' V p) ∨
      -- Case 2: completed a lap and incremented `V[v]` by 1 while preserving `DomAll`!
      ((C'.procState p).decided = none ∧ (C'.procState p).idx.val = 0 ∧
       (C'.procState p).conflict = false ∧ canDecideAt V v = false ∧
       (C'.procState p).U = Function.update V v (V v + 1) ∧
       ∀ i : Fin (n - k), domLE (C'.objVal i).U (C'.procState p).U) := by
  intro V v
  -- Induct across `s < n - k`: `p` keeps `U = V`, writes `⟨V, some p⟩` into `B_0 .. B_{s-1}`,
  -- leaves `B_s .. B_{n-k-1}` untouched, and stays undecided with `idx = s`.
  have hpref : ∀ s : ℕ, s < n - k →
      let Cs := alg1SoloRun hkn hm C p s
      (Cs.procState p).decided = none ∧
      (Cs.procState p).U = V ∧
      (Cs.procState p).idx.val = s ∧
      (∀ i : Fin (n - k), i.val < s → Cs.objVal i = ⟨V, some p⟩) ∧
      (∀ i : Fin (n - k), s ≤ i.val → Cs.objVal i = C.objVal i) := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨hdec, rfl, hidx0, fun _ hi => False.elim (by omega), fun _ _ => rfl⟩
    | succ s ih =>
      intro hs
      obtain ⟨hd, hU, hidx, hlt_obj, hge_obj⟩ := ih (Nat.lt_of_succ_lt hs)
      set Cs := alg1SoloRun hkn hm C p s
      have hrun : alg1SoloRun hkn hm C p (s + 1) = (alg1DetAlgo hkn hm).step Cs p := by
        rw [alg1SoloRun_add]; simp [alg1SoloRun, Cs]
      dsimp only
      rw [hrun]
      have hst := alg1_step_procState_self hkn hm Cs p hd
      have hidx_lt : (Cs.procState p).idx.val + 1 < n - k := by omega
      have hU_max : (fun j => max ((Cs.procState p).U j)
          ((Cs.objVal (Cs.procState p).idx).U j)) = V := by
        funext j
        rw [hU, hge_obj (Cs.procState p).idx (by omega)]
        exact max_eq_left (hdom (Cs.procState p).idx j)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hst]; unfold alg1StepState; rw [hd]; dsimp only; simp [hidx_lt]
      · rw [hst]; unfold alg1StepState; rw [hd]; dsimp only; simp [hidx_lt, hU_max]
      · rw [hst]; unfold alg1StepState; rw [hd]; dsimp only; simp only [hidx_lt, ↓reduceDIte]; omega
      · intro i hi
        rw [alg1_step_objVal_eq hkn hm Cs p hd i]
        by_cases hieq : i = (Cs.procState p).idx
        · simp only [hieq, ↓reduceIte, hU]; rfl
        · simp only [hieq, ↓reduceIte]
          have hilt : i.val < s := by
            have hne : i.val ≠ s := fun h => hieq (Fin.ext (by omega))
            omega
          exact hlt_obj i hilt
      · intro i hi
        have hieq : i ≠ (Cs.procState p).idx := fun h => by
          have := congrArg Fin.val h; omega
        rw [alg1_step_objVal_eq hkn hm Cs p hd i]
        simp only [hieq, ↓reduceIte]
        exact hge_obj i (by omega)
  -- Take the final step from `s = n - k - 1` to `n - k`!
  obtain ⟨hd, hU, hidx, hlt_obj, hge_obj⟩ := hpref (n - k - 1) (by omega)
  set Clast := alg1SoloRun hkn hm C p (n - k - 1)
  have hrun : alg1SoloRun hkn hm C p (n - k) = (alg1DetAlgo hkn hm).step Clast p := by
    calc alg1SoloRun hkn hm C p (n - k)
        = alg1SoloRun hkn hm C p ((n - k - 1) + 1) :=
          congrArg (alg1SoloRun hkn hm C p) (by omega)
      _ = alg1SoloRun hkn hm Clast p 1 := alg1SoloRun_add hkn hm C p (n - k - 1) 1
      _ = (alg1DetAlgo hkn hm).step Clast p := by simp [alg1SoloRun]
  dsimp only
  rw [hrun]
  have hst := alg1_step_procState_self hkn hm Clast p hd
  have hU_max : (fun j => max ((Clast.procState p).U j)
      ((Clast.objVal (Clast.procState p).idx).U j)) = V := by
    funext j
    rw [hU, hge_obj (Clast.procState p).idx (by omega)]
    exact max_eq_left (hdom (Clast.procState p).idx j)
  have hU_max_app : ∀ j, max ((Clast.procState p).U j)
      ((Clast.objVal (Clast.procState p).idx).U j) = V j := congrFun hU_max
  have hall_obj : ∀ i : Fin (n - k),
      ((alg1DetAlgo hkn hm).step Clast p).objVal i = ⟨V, some p⟩ := by
    intro i
    rw [alg1_step_objVal_eq hkn hm Clast p hd i]
    by_cases hieq : i = (Clast.procState p).idx
    · simp only [hieq, ↓reduceIte, hU]; rfl
    · simp only [hieq, ↓reduceIte]
      have hilt : i.val < n - k - 1 := by
        have hne : i.val ≠ n - k - 1 := fun h => hieq (Fin.ext (by omega))
        have := i.isLt; omega
      exact hlt_obj i hilt
  have hnot : ¬ ((Clast.procState p).idx.val + 1 < n - k) := by omega
  unfold IsTotal
  rw [hst]
  unfold alg1StepState
  rw [hd]
  dsimp only
  simp only [hnot, ↓reduceDIte]
  split_ifs with h2 h3
  · right; left
    exact ⟨rfl, rfl, rfl, hU_max, hall_obj⟩
  · left; simp
  · right; right
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [hU_max] at h3
      cases hcv : canDecideAt V v <;> simp [v, hcv] at h3 ⊢
    · simp only [hU_max_app]; rfl
    · intro i
      rw [hall_obj i]
      intro j
      dsimp only
      rw [hU_max, hU_max_app]
      by_cases hj : j = v
      · subst hj; simp [v]
      · simp [hj, v]

/-- Helper: one full pass (`n - k` steps) from a `⟨V, p⟩`-total configuration at `idx = 0,
conflict = false` ALWAYS completes a lap (either decides or increments `V[v]` by 1). -/
private theorem alg1_solo_pass_from_total {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (p : Fin n) (C : DetConfig (alg1DetAlgo hkn hm)) (V : Fin m → ℕ)
    (hdec : (C.procState p).decided = none)
    (hidx0 : (C.procState p).idx.val = 0)
    (hconf0 : (C.procState p).conflict = false)
    (htot : IsTotal C V p) :
    let v := argmaxMin hm V
    let C' := alg1SoloRun hkn hm C p (n - k)
    ((C'.procState p).decided).isSome ∨
      ((C'.procState p).decided = none ∧ (C'.procState p).idx.val = 0 ∧
       (C'.procState p).conflict = false ∧ canDecideAt V v = false ∧
       (C'.procState p).U = Function.update V v (V v + 1) ∧
       ∀ i : Fin (n - k), domLE (C'.objVal i).U (C'.procState p).U) := by
  intro v
  have hpref : ∀ s : ℕ, s < n - k →
      let Cs := alg1SoloRun hkn hm C p s
      (Cs.procState p).decided = none ∧
      (Cs.procState p).U = V ∧
      (Cs.procState p).idx.val = s ∧
      (Cs.procState p).conflict = false ∧
      (∀ i : Fin (n - k), Cs.objVal i = ⟨V, some p⟩) := by
    intro s
    induction s with
    | zero => intro _; exact ⟨hdec, htot.1, hidx0, hconf0, htot.2⟩
    | succ s ih =>
      intro hs
      obtain ⟨hd, hU, hidx, hconf, hobj⟩ := ih (Nat.lt_of_succ_lt hs)
      set Cs := alg1SoloRun hkn hm C p s
      have hrun : alg1SoloRun hkn hm C p (s + 1) = (alg1DetAlgo hkn hm).step Cs p := by
        rw [alg1SoloRun_add]; simp [alg1SoloRun, Cs]
      dsimp only
      rw [hrun]
      have hst : ((alg1DetAlgo hkn hm).step Cs p).procState p =
          alg1StepState hkn hm p (Cs.procState p) ⟨V, some p⟩ := by
        have h1 := alg1_step_procState_self hkn hm Cs p hd
        rw [hobj] at h1
        exact h1
      have hidx_lt : (Cs.procState p).idx.val + 1 < n - k := by omega
      have hveq : vecEqBool V V = true := (vecEqBool_eq_true_iff V V).2 rfl
      have hmax : (fun j => max (V j) (V j)) = V := funext fun _ => max_self _
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hst]; unfold alg1StepState; rw [hd]; dsimp only; simp [hidx_lt]
      · rw [hst]; unfold alg1StepState; rw [hd]; dsimp only; simp [hidx_lt, hU]
      · rw [hst]; unfold alg1StepState; rw [hd]; dsimp only; simp only [hidx_lt, ↓reduceDIte]; omega
      · rw [hst]; unfold alg1StepState; rw [hd]; dsimp only; simp [hidx_lt, hconf, hU, hveq]
      · intro i
        rw [alg1_step_objVal_eq hkn hm Cs p hd i]
        by_cases hieq : i = (Cs.procState p).idx
        · simp only [hieq, ↓reduceIte, hU]; rfl
        · simp only [hieq, ↓reduceIte, hobj i]; rfl
  obtain ⟨hd, hU, hidx, hconf, hobj⟩ := hpref (n - k - 1) (by omega)
  set Clast := alg1SoloRun hkn hm C p (n - k - 1)
  have hrun : alg1SoloRun hkn hm C p (n - k) = (alg1DetAlgo hkn hm).step Clast p := by
    calc alg1SoloRun hkn hm C p (n - k)
        = alg1SoloRun hkn hm C p ((n - k - 1) + 1) :=
          congrArg (alg1SoloRun hkn hm C p) (by omega)
      _ = alg1SoloRun hkn hm Clast p 1 := alg1SoloRun_add hkn hm C p (n - k - 1) 1
      _ = (alg1DetAlgo hkn hm).step Clast p := by simp [alg1SoloRun]
  dsimp only
  rw [hrun]
  have hst : ((alg1DetAlgo hkn hm).step Clast p).procState p =
      alg1StepState hkn hm p (Clast.procState p) ⟨V, some p⟩ := by
    have h1 := alg1_step_procState_self hkn hm Clast p hd
    rw [hobj] at h1
    exact h1
  have hall_obj : ∀ i : Fin (n - k),
      ((alg1DetAlgo hkn hm).step Clast p).objVal i = ⟨V, some p⟩ := by
    intro i
    rw [alg1_step_objVal_eq hkn hm Clast p hd i]
    by_cases hieq : i = (Clast.procState p).idx
    · simp only [hieq, ↓reduceIte, hU]; rfl
    · simp only [hieq, ↓reduceIte, hobj i]; rfl
  have hnot : ¬ ((Clast.procState p).idx.val + 1 < n - k) := by omega
  have hveq : vecEqBool V V = true := (vecEqBool_eq_true_iff V V).2 rfl
  have hmax : (fun j => max (V j) (V j)) = V := funext fun _ => max_self _
  rw [hst]
  unfold alg1StepState
  rw [hd]
  dsimp only
  simp only [hnot, ↓reduceDIte, hconf, hU, hveq, Bool.not_true, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hmax]
  by_cases hcan : canDecideAt V (argmaxMin hm V) = true
  · rw [ite_eq_left hcan]; left; simp
  · rw [ite_eq_right hcan]; right
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · cases hcv : canDecideAt V v <;> simp [v, hcv] at hcan ⊢
    · simp only [max_self]; rfl
    · intro i
      rw [hall_obj i]
      intro j
      dsimp only
      simp only [max_self]
      by_cases hj : j = v
      · subst hj; simp [v]
      · simp [hj, v]

/-- Lap-lead potential `alg1Gap hm U ∈ {0, 1, 2}`:
- `0` if `argmaxMin U` leads all other values by `≥ 2` (decides on next completed lap);
- `1` if `argmaxMin U` strictly leads all other values by `≥ 1` (after 1 increment, gap becomes `0`);
- `2` otherwise (after 1 increment, gap becomes `1`). -/
private def alg1Gap {m : ℕ} (hm : 1 ≤ m) (U : Fin m → ℕ) : ℕ :=
  let v := argmaxMin hm U
  if canDecideAt U v then 0
  else if (List.finRange m).all (fun j => decide (j = v) || decide (U j + 1 ≤ U v)) then 1
  else 2

/-- Incrementing `v = argmaxMin U` by 1 strictly decreases `alg1Gap` when `canDecideAt U v = false`. -/
private theorem alg1Gap_incr_lt {m : ℕ} (hm : 1 ≤ m) (U : Fin m → ℕ)
    (hnot : canDecideAt U (argmaxMin hm U) = false) :
    alg1Gap hm (Function.update U (argmaxMin hm U) (U (argmaxMin hm U) + 1)) < alg1Gap hm U := by
  let v := argmaxMin hm U
  let U' := Function.update U v (U v + 1)
  have hstrict : ∀ j : Fin m, j ≠ v → U' j < U' v := by
    intro j hj
    simp only [U', Function.update_of_ne hj, Function.update_self]
    exact Nat.lt_succ_of_le (argmaxMin_ge hm U j)
  have harg' : argmaxMin hm U' = v := argmaxMin_eq_of_strict_max hm U' v hstrict
  have hlead1 : (List.finRange m).all (fun j => decide (j = v) || decide (U' j + 1 ≤ U' v)) = true := by
    rw [List.all_eq_true]
    intro j _
    by_cases hj : j = v
    · simp [hj]
    · have := hstrict j hj; simp [hj]; omega
  change alg1Gap hm U' < alg1Gap hm U
  unfold alg1Gap
  dsimp only
  simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (List.finRange m).all (fun j => decide (j = v) || decide (U j + 1 ≤ U v)) = true
  · have hcan' : canDecideAt U' (argmaxMin hm U') = true := by
      rw [harg', canDecideAt_eq_true_iff]
      intro j hj
      have hj1 := (List.all_eq_true.1 h1) j (List.mem_finRange j)
      simp only [hj, decide_false, Bool.false_or, decide_eq_true_eq] at hj1
      simp only [U', Function.update_of_ne hj, Function.update_self]
      omega
    rw [ite_eq_left hcan', ite_eq_left h1]
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : canDecideAt U' (argmaxMin hm U') = true
    · rw [ite_eq_left h2]; omega
    · rw [ite_eq_right h2, harg', ite_eq_left hlead1]
      omega

/-- From any `DomAll` state at `idx = 0, conflict = false` with `alg1Gap U ≤ g`, `p` decides in at
most `2 * (g + 1) * (n - k)` solo steps. -/
private theorem alg1_solo_from_domAll_bound {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m) (p : Fin n) :
    ∀ (g : ℕ) (C : DetConfig (alg1DetAlgo hkn hm)),
      (C.procState p).decided = none →
      (C.procState p).idx.val = 0 →
      (C.procState p).conflict = false →
      (∀ i : Fin (n - k), domLE (C.objVal i).U (C.procState p).U) →
      alg1Gap hm (C.procState p).U ≤ g →
      ∃ t ≤ 2 * (g + 1) * (n - k),
        (((alg1SoloRun hkn hm C p t).procState p).decided).isSome := by
  intro g
  induction g with
  | zero =>
    intro C hdec hidx0 hconf0 hdom hgap0
    have hcan : canDecideAt (C.procState p).U (argmaxMin hm (C.procState p).U) = true := by
      unfold alg1Gap at hgap0
      dsimp only at hgap0
      split_ifs at hgap0 with h1 h2
      · exact h1
      · omega
      · omega
    rcases alg1_solo_pass_from_domAll hkn hm p C hdec hidx0 hconf0 hdom with
        hdec1 | ⟨hdec1, hidx1, hconf1, htot1⟩ | ⟨_, _, _, hnot, _, _⟩
    · exact ⟨n - k, by nlinarith, hdec1⟩
    · rcases alg1_solo_pass_from_total hkn hm p (alg1SoloRun hkn hm C p (n - k))
          (C.procState p).U hdec1 hidx1 hconf1 htot1 with hdec2 | ⟨_, _, _, hnot, _, _⟩
      · refine ⟨(n - k) + (n - k), by nlinarith, ?_⟩
        rw [alg1SoloRun_add]; exact hdec2
      · rw [hcan] at hnot; cases hnot
    · rw [hcan] at hnot; cases hnot
  | succ g ih =>
    intro C hdec hidx0 hconf0 hdom hgap
    rcases alg1_solo_pass_from_domAll hkn hm p C hdec hidx0 hconf0 hdom with
        hdec1 | ⟨hdec1, hidx1, hconf1, htot1⟩ | ⟨hdec1, hidx1, hconf1, hnot, hU1, hdom1⟩
    · exact ⟨n - k, by nlinarith, hdec1⟩
    · rcases alg1_solo_pass_from_total hkn hm p (alg1SoloRun hkn hm C p (n - k))
          (C.procState p).U hdec1 hidx1 hconf1 htot1 with
          hdec2 | ⟨hdec2, hidx2, hconf2, hnot, hU2, hdom2⟩
      · refine ⟨(n - k) + (n - k), by nlinarith, ?_⟩
        rw [alg1SoloRun_add]; exact hdec2
      · have hlt := alg1Gap_incr_lt hm (C.procState p).U hnot
        rw [← hU2] at hlt
        obtain ⟨t', ht'le, ht'dec⟩ := ih _ hdec2 hidx2 hconf2 hdom2 (by omega)
        refine ⟨(n - k) + (n - k) + t', by nlinarith, ?_⟩
        rw [alg1SoloRun_add, alg1SoloRun_add]; exact ht'dec
    · have hlt := alg1Gap_incr_lt hm (C.procState p).U hnot
      rw [← hU1] at hlt
      obtain ⟨t', ht'le, ht'dec⟩ := ih _ hdec1 hidx1 hconf1 hdom1 (by omega)
      refine ⟨(n - k) + t', by nlinarith, ?_⟩
      rw [alg1SoloRun_add]; exact ht'dec

/-- `alg1Gap hm U ≤ 2` holds unconditionally for every lap counter `U`. -/
private theorem alg1Gap_le_two {m : ℕ} (hm : 1 ≤ m) (U : Fin m → ℕ) : alg1Gap hm U ≤ 2 := by
  unfold alg1Gap
  dsimp only
  split_ifs <;> omega

/-- **Lemma 8 (Ovens 2023):** From ANY configuration `C` and for any process `p`, a solo execution
by `p` of Algorithm 1 terminates in at most `8 * (n - k)` Swap steps! -/
theorem lemma8_alg1_solo_step_bound {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m)
    (C : DetConfig (alg1DetAlgo hkn hm)) (p : Fin n) :
    ∃ t ≤ 8 * (n - k),
      (((alg1DetAlgo hkn hm).exec C (List.replicate t p)).procState p).decided.isSome := by
  let rem := (n - k) - (C.procState p).idx.val
  have hrem_eq : (C.procState p).idx.val + rem = n - k := by
    have := (C.procState p).idx.isLt; omega
  have hrem_le : rem ≤ n - k := Nat.sub_le _ _
  rcases alg1_solo_finish_pass hkn hm p rem C hrem_eq with hdec1 | ⟨hidx1, _⟩
  · exact ⟨rem, by omega, hdec1⟩
  · let C1 := alg1SoloRun hkn hm C p rem
    rcases alg1_solo_sweep_domAll hkn hm p C1 hidx1 with hdec2 | ⟨hidx2, hconf2, hdom2⟩
    · refine ⟨rem + (n - k), by omega, ?_⟩
      change (((alg1SoloRun hkn hm C p (rem + (n - k))).procState p).decided).isSome
      rw [alg1SoloRun_add]; exact hdec2
    · let C2 := alg1SoloRun hkn hm C1 p (n - k)
      cases hdec_c2 : (C2.procState p).decided with
      | some v =>
        refine ⟨rem + (n - k), by omega, ?_⟩
        change (((alg1SoloRun hkn hm C p (rem + (n - k))).procState p).decided).isSome
        rw [alg1SoloRun_add]; simp [C1, C2, hdec_c2]
      | none =>
        obtain ⟨t', ht'le, ht'dec⟩ :=
          alg1_solo_from_domAll_bound hkn hm p 2 C2 hdec_c2 hidx2 hconf2 hdom2 (alg1Gap_le_two hm _)
        refine ⟨rem + (n - k) + t', by omega, ?_⟩
        change (((alg1SoloRun hkn hm C p (rem + (n - k) + t')).procState p).decided).isSome
        rw [alg1SoloRun_add, alg1SoloRun_add]; exact ht'dec

/-- Algorithm 1 is obstruction-free (`DetAlgo.ObstructionFree`). -/
theorem alg1_obstructionFree {n k m : ℕ} (hkn : k < n) (hm : 1 ≤ m) :
    (alg1DetAlgo hkn hm).ObstructionFree := by
  intro C _ p
  obtain ⟨t, _, ht⟩ := lemma8_alg1_solo_step_bound hkn hm C p
  exact ⟨t, ht⟩

/-- **Algorithm 1 Master Upper-Bound Theorem (Ovens 2023, Section 3):**
For all `1 ≤ k < n` and `2 ≤ m`, `alg1DetAlgo` solves obstruction-free `m`-valued `k`-set
agreement using `n - k` swap-only objects (allocate-on-use space `≤ n - k`) with solo step
complexity `≤ 8 * (n - k)`. -/
theorem alg1_solves_k_set_agreement {n k m : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hm2 : 2 ≤ m) :
    (alg1DetAlgo hkn (Nat.le_of_succ_le hm2)).SolvesOFKSetAgreement k ∧
    (∀ (C : DetConfig (alg1DetAlgo hkn (Nat.le_of_succ_le hm2))) (p : Fin n), ∃ t ≤ 8 * (n - k),
      (((alg1DetAlgo hkn (Nat.le_of_succ_le hm2)).exec C (List.replicate t p)).procState p).decided.isSome) ∧
    (∀ (C : DetConfig (alg1DetAlgo hkn (Nat.le_of_succ_le hm2))) (α : List (Fin n)),
      allocateOnUseSpace
        ((alg1DetAlgo hkn (Nat.le_of_succ_le hm2)).execSharedSteps (fun _ _ => .update) C α) ≤
          n - k) :=
  ⟨⟨lemma6_alg1_k_agreement hk hkn hm2, lemma7_alg1_validity hkn (Nat.le_of_succ_le hm2),
    alg1_obstructionFree hkn (Nat.le_of_succ_le hm2)⟩,
   fun C p => lemma8_alg1_solo_step_bound hkn (Nat.le_of_succ_le hm2) C p,
   fun C α => (alg1DetAlgo hkn (Nat.le_of_succ_le hm2)).allocateOnUseSpace_exec_le
     (fun _ _ => .update) C α⟩

end Algorithm1Proofs

/-! ## Section 3: Swap `k`-Set Agreement Lower Bound (`Lemma 9`, `Theorem 10`, `Corollary 11`) -/

section SwapLowerBound

/-- Shorthand for a nondeterministic `n`-process `Val`-valued algorithm over `numObj` swap-only
objects storing values in `SwapDom`. -/
abbrev SwapNondetAlgo (n numObj : ℕ) (SwapDom Val : Type) (initObj : Fin numObj → SwapDom) :
    Type 1 :=
  NondetAlgo n numObj (fun o => swapObjSpec SwapDom (initObj o)) Val Val

/-- **Lemma 9 (Ovens 2023):** Consider an initial configuration `C = initConfig inp` of a
nondeterministic solo-terminating `k`-set agreement algorithm from `numObj` swap objects in which
a process set `Q` all have input `v`. If there is a `(P \ Q)`-only execution `α` from `C` in which
at least `k` distinct values different from `v` are decided, then `Q.card ≤ numObj`. -/
theorem lemma9_swap_overwrite_lb {n numObj k : ℕ} {SwapDom Val : Type} [DecidableEq Val]
    {initObj : Fin numObj → SwapDom}
    (A : SwapNondetAlgo n numObj SwapDom Val initObj)
    (hsol : A.SolvesKSetAgreement k)
    (inp : Fin n → Val) (Q : Finset (Fin n)) (v : Val)
    (hQinp : ∀ q ∈ Q, inp q = v)
    (α : List (NondetStep n A.Coin))
    (hα_noQ : NondetOnlyFrom (fun p => p ∉ Q) α)
    (hk_dec : k ≤ (A.decidedSet (A.exec (A.initConfig inp) α) \ {v}).card) :
    Q.card ≤ numObj := by
  classical
  let qs : List (Fin n) := Q.toList
  have hqs_nodup : qs.Nodup := Q.nodup_toList
  have hqs_len : qs.length = Q.card := Q.length_toList
  have hqs_mem : ∀ p, p ∈ qs ↔ p ∈ Q := fun _ => Finset.mem_toList
  set Cα := A.exec (A.initConfig inp) α
  let D := A.initConfig (fun _ => v)
  -- Inductively build `(A_i, γ_i, δ_i)` for `0 ≤ i ≤ qs.length`.
  have hind : ∀ i ≤ qs.length,
      ∃ (Ai : Finset (Fin numObj)) (γ δ : List (NondetStep n A.Coin)),
        Ai.card = i ∧
        NondetOnlyFrom (fun p => p ∈ qs.take i) γ ∧
        NondetOnlyFrom (fun p => p ∈ qs.take i) δ ∧
        (∀ o ∈ Ai, (A.exec Cα γ).objVal o = (A.exec D δ).objVal o) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨∅, [], [], rfl, fun _ h => (by cases h), fun _ h => (by cases h),
        fun _ ho => (by cases ho)⟩
    | succ i ih =>
      intro hi
      obtain ⟨Ai, γ, δ, hAcard, hγOnly, hδOnly, hAgree⟩ := ih (Nat.le_of_succ_le hi)
      have hilt : i < qs.length := Nat.lt_of_succ_le hi
      let q : Fin n := qs[i]'hilt
      have hqQ : q ∈ Q := (hqs_mem q).1 (List.getElem_mem hilt)
      have hq_not_take : q ∉ qs.take i := by
        intro hmem
        rcases List.getElem_of_mem hmem with ⟨j, hj, hqj⟩
        rw [List.length_take, min_eq_left (Nat.le_of_lt hilt)] at hj
        rw [List.getElem_take] at hqj
        have heq := (List.Nodup.getElem_inj_iff hqs_nodup).1 hqj
        omega
      -- `q` never stepped in `α`, `γ`, or `δ`, so `q` has the SAME initial state in `Cα γ` and `D δ`!
      have hq_st_C : (A.exec Cα γ).procState q = A.initState q v := by
        rw [A.exec_procState_of_not_in Cα γ (fun e he (hEq : e.proc = q) =>
              hq_not_take (hEq ▸ hγOnly e he)),
            A.exec_procState_of_not_in (A.initConfig inp) α (fun e he (hEq : e.proc = q) =>
              hα_noQ e he (hEq ▸ hqQ))]
        simp [NondetAlgo.initConfig, hQinp q hqQ]
      have hq_st_D : (A.exec D δ).procState q = A.initState q v := by
        rw [A.exec_procState_of_not_in D δ (fun e he (hEq : e.proc = q) =>
              hq_not_take (hEq ▸ hδOnly e he))]
        simp [D, NondetAlgo.initConfig]
      have hq_st_eq : (A.exec Cα γ).procState q = (A.exec D δ).procState q :=
        hq_st_C.trans hq_st_D.symm
      -- Obtain `q`-only solo-terminating execution `σ` from `D δ`; by Validity `q` decides `v`!
      obtain ⟨σ, hσOnly, hσDec⟩ := hsol.soloTerm (fun _ => v) δ q
      have hq_dec_v : A.decided ((A.exec (A.exec D δ) σ).procState q) = some v := by
        cases hd : A.decided ((A.exec (A.exec D δ) σ).procState q) with
        | none =>
          rw [hd] at hσDec
          cases hσDec
        | some w =>
          have hd' : A.decided ((A.exec D (δ ++ σ)).procState q) = some w := by
            rw [A.exec_append]; exact hd
          obtain ⟨r, hr⟩ := hsol.validity (fun _ => v) (δ ++ σ) q w hd'
          rw [hr]
      -- Check whether some step of `σ` from `D δ` accesses an object outside `Ai`!
      let Escape (m : ℕ) : Prop :=
        ∃ hm : m < σ.length, ∃ o : Fin numObj, o ∉ Ai ∧
          A.accessedObj (A.exec (A.exec D δ) (σ.take m)) (σ[m]'hm) = some o
      have hex_esc : ∃ m, Escape m := by
        by_contra hno_esc
        -- Every step of `σ` accesses only objects in `Ai`, so replay `σ` onto `Cα γ`!
        have hσ_in_Ai : ∀ (m : ℕ) (hm : m < σ.length) (o : Fin numObj),
            A.accessedObj (A.exec (A.exec D δ) (σ.take m)) (σ[m]'hm) = some o → o ∈ Ai := by
          intro m hm o ho
          by_contra hnot
          exact hno_esc ⟨m, hm, o, hnot, ho⟩
        have hrep := A.exec_indist_replay (P := fun p => p = q) (O := fun o => o ∈ Ai)
          (A.exec D δ) (A.exec Cα γ) σ
          (fun p hp => by subst hp; exact hq_st_eq.symm)
          (fun o ho => (hAgree o ho).symm) hσOnly hσ_in_Ai
        -- In `Cα γ σ`, `q` decides `v` AND all `k` values in `decidedSet Cα \ {v}` are still decided!
        have hv_in : v ∈ A.decidedSet (A.exec (A.exec Cα γ) σ) := by
          rw [A.mem_decidedSet_iff]
          exact ⟨q, by rw [← hrep.1 q rfl]; exact hq_dec_v⟩
        have hsub : A.decidedSet Cα \ {v} ⊆ A.decidedSet (A.exec (A.exec Cα γ) σ) := by
          intro w hw
          have hwC : w ∈ A.decidedSet Cα := (Finset.mem_sdiff.1 hw).1
          rcases (A.mem_decidedSet_iff Cα w).1 hwC with ⟨r, hr⟩
          rw [A.mem_decidedSet_iff]
          exact ⟨r, A.exec_decided_mono (A.exec Cα γ) σ (A.exec_decided_mono Cα γ hr)⟩
        have hv_not : v ∉ A.decidedSet Cα \ {v} := fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_singleton_self v)
        have hsub_ins : insert v (A.decidedSet Cα \ {v}) ⊆ A.decidedSet (A.exec (A.exec Cα γ) σ) :=
          Finset.insert_subset_iff.2 ⟨hv_in, hsub⟩
        have hcard_big : k + 1 ≤ (A.decidedSet (A.exec (A.exec Cα γ) σ)).card := by
          have hc := Finset.card_le_card hsub_ins
          rw [Finset.card_insert_of_notMem hv_not] at hc
          omega
        have hcard_le : (A.decidedSet (A.exec (A.exec Cα γ) σ)).card ≤ k := by
          have heq : A.exec (A.exec Cα γ) σ = A.exec (A.initConfig inp) (α ++ γ ++ σ) := by
            simp [Cα, A.exec_append]
          rw [heq]
          exact hsol.agreement inp (α ++ γ ++ σ)
        omega
      -- Take the MINIMUM escape index `m := Nat.find hex_esc`!
      let m := Nat.find hex_esc
      obtain ⟨hm, Bstar, hBnot, hBacc⟩ := Nat.find_spec hex_esc
      set τ := σ.take m
      set s := σ[m]'hm
      have hτOnly : NondetOnlyFrom (fun p => p = q) τ :=
        fun e he => hσOnly e (List.mem_of_mem_take he)
      have hsProc : s.proc = q := hσOnly s (List.getElem_mem hm)
      have hτ_in_Ai : ∀ (t : ℕ) (ht : t < τ.length) (o : Fin numObj),
          A.accessedObj (A.exec (A.exec D δ) (τ.take t)) (τ[t]'ht) = some o → o ∈ Ai := by
        intro t ht o ho
        have ht_lt_m : t < m := by
          rw [List.length_take, min_eq_left (Nat.le_of_lt hm)] at ht; exact ht
        have ht_lt_σ : t < σ.length := lt_trans ht_lt_m hm
        have htake_eq : τ.take t = σ.take t := by
          simp [τ, List.take_take, Nat.le_of_lt ht_lt_m]
        have hget_eq : τ[t]'ht = σ[t]'ht_lt_σ := List.getElem_take
        rw [htake_eq, hget_eq] at ho
        by_contra hnot
        exact Nat.find_min hex_esc ht_lt_m ⟨ht_lt_σ, o, hnot, ho⟩
      -- Replay `τ` on `Cα γ` and `D δ`: `q`'s state and all objects in `Ai` match!
      have hrep := A.exec_indist_replay (P := fun p => p = q) (O := fun o => o ∈ Ai)
        (A.exec D δ) (A.exec Cα γ) τ
        (fun p hp => by subst hp; exact hq_st_eq.symm)
        (fun o ho => (hAgree o ho).symm) hτOnly hτ_in_Ai
      have hst_τ : (A.exec (A.exec Cα γ) τ).procState s.proc =
          (A.exec (A.exec D δ) τ).procState s.proc := (hrep.1 s.proc hsProc).symm
      -- Now apply the single swap step `s` to both `Cα γ τ` and `D δ τ`!
      have htake_succ : qs.take (i + 1) = qs.take i ++ [q] := List.take_succ_eq_append_getElem hilt
      have hmem_succ : ∀ p, p ∈ qs.take i ∨ p = q → p ∈ qs.take (i + 1) := by
        intro p hp
        rw [htake_succ, List.mem_append, List.mem_singleton]
        exact hp
      refine ⟨insert Bstar Ai, γ ++ τ ++ [s], δ ++ τ ++ [s], ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hBnot, hAcard]
      · intro e he
        rcases List.mem_append.1 he with he1 | he2
        · rcases List.mem_append.1 he1 with h1 | h2
          · exact hmem_succ _ (Or.inl (hγOnly e h1))
          · exact hmem_succ _ (Or.inr (hτOnly e h2))
        · have heq := List.mem_singleton.1 he2
          exact hmem_succ _ (Or.inr (heq ▸ hsProc))
      · intro e he
        rcases List.mem_append.1 he with he1 | he2
        · rcases List.mem_append.1 he1 with h1 | h2
          · exact hmem_succ _ (Or.inl (hδOnly e h1))
          · exact hmem_succ _ (Or.inr (hτOnly e h2))
        · have heq := List.mem_singleton.1 he2
          exact hmem_succ _ (Or.inr (heq ▸ hsProc))
      · intro o ho
        simp only [A.exec_append, NondetAlgo.exec_cons, NondetAlgo.exec_nil]
        rcases Finset.mem_insert.1 ho with rfl | hoAi
        · -- `o = Bstar`: both execute the EXACT SAME `Swap(Bstar, w)`, overwriting `Bstar` to `w`!
          unfold NondetAlgo.step
          rw [hst_τ]
          unfold NondetAlgo.accessedObj at hBacc
          cases hdec : A.decided ((A.exec (A.exec D δ) τ).procState s.proc) with
          | some _ => simp [hdec] at hBacc
          | none =>
            rw [hdec] at hBacc
            cases hact : A.nextAct s.proc ((A.exec (A.exec D δ) τ).procState s.proc) with
            | none => simp [hact] at hBacc
            | some act =>
              rcases act with ⟨o', op⟩
              simp only [hact, Option.map_some, Option.some.injEq] at hBacc
              subst hBacc
              simp [swapObjSpec]
        · -- `o ∈ Ai`: `o ≠ Bstar`, so step `s` leaves `o` unchanged on both sides!
          have hone : o ≠ Bstar := fun heq => hBnot (heq ▸ hoAi)
          have hacc_C : A.accessedObj (A.exec (A.exec Cα γ) τ) s = some Bstar := by
            unfold NondetAlgo.accessedObj at hBacc ⊢
            rw [hst_τ]; exact hBacc
          rw [A.step_objVal_ne _ s (by rw [hacc_C]; exact fun h => hone (Option.some.inj h).symm),
              A.step_objVal_ne _ s (by rw [hBacc]; exact fun h => hone (Option.some.inj h).symm)]
          exact (hrep.2 o hoAi).symm
  obtain ⟨Afinal, _, _, hcard, _, _, _⟩ := hind qs.length le_rfl
  calc Q.card = qs.length := hqs_len.symm
    _ = Afinal.card := hcard.symm
    _ ≤ numObj := by simpa [Fintype.card_fin] using Finset.card_le_univ Afinal

/-! ### Pure-`ℕ` Ceiling-Division Arithmetic Helpers for `Theorem 10` -/

/-- For `2 ≤ k < n`, `r := ceilDiv (n * (k - 1)) k` satisfies `k - 1 < r`. -/
theorem ceilDiv_mul_pred_gt {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    k - 1 < ceilDiv (n * (k - 1)) k := by
  have hle := le_mul_ceilDiv (n * (k - 1)) (by omega : 1 ≤ k)
  have hlt : k * (k - 1) < n * (k - 1) := Nat.mul_lt_mul_of_pos_right hkn (by omega)
  have hmul : k * (k - 1) < k * ceilDiv (n * (k - 1)) k := lt_of_lt_of_le hlt hle
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- For `1 ≤ k`, `ceilDiv (n * (k - 1)) k ≤ n`. -/
theorem ceilDiv_mul_pred_le {n k : ℕ} (hk : 1 ≤ k) :
    ceilDiv (n * (k - 1)) k ≤ n := by
  rw [ceilDiv_le_iff hk]
  have : k - 1 ≤ k := Nat.sub_le k 1
  calc n * (k - 1) ≤ n * k := Nat.mul_le_mul_left n this
    _ = k * n := Nat.mul_comm n k

/-- Exact ceiling identity for `2 ≤ k`: `ceilDiv (ceilDiv (n * (k - 1)) k) (k - 1) = ceilDiv n k`. -/
theorem ceilDiv_ceilDiv_mul_pred_eq {n k : ℕ} (hk2 : 2 ≤ k) :
    ceilDiv (ceilDiv (n * (k - 1)) k) (k - 1) = ceilDiv n k := by
  apply le_antisymm
  · rw [ceilDiv_le_iff (by omega : 1 ≤ k - 1), ceilDiv_le_iff (by omega : 1 ≤ k)]
    have h := le_mul_ceilDiv n (by omega : 1 ≤ k)
    calc n * (k - 1) ≤ (k * ceilDiv n k) * (k - 1) := Nat.mul_le_mul_right _ h
      _ = k * ((k - 1) * ceilDiv n k) := by ring
  · rw [ceilDiv_le_iff (by omega : 1 ≤ k)]
    have h1 := le_mul_ceilDiv (n * (k - 1)) (by omega : 1 ≤ k)
    have h2 := le_mul_ceilDiv (ceilDiv (n * (k - 1)) k) (by omega : 1 ≤ k - 1)
    have hmul : n * (k - 1) ≤ (k * ceilDiv (ceilDiv (n * (k - 1)) k) (k - 1)) * (k - 1) := by
      calc n * (k - 1) ≤ k * ceilDiv (n * (k - 1)) k := h1
        _ ≤ k * ((k - 1) * ceilDiv (ceilDiv (n * (k - 1)) k) (k - 1)) := Nat.mul_le_mul_left k h2
        _ = (k * ceilDiv (ceilDiv (n * (k - 1)) k) (k - 1)) * (k - 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- For `1 ≤ k`, `ceilDiv n k - 1 ≤ n - ceilDiv (n * (k - 1)) k`. -/
theorem ceilDiv_sub_one_le_sub_ceilDiv_mul_pred {n k : ℕ} (hk : 1 ≤ k) :
    ceilDiv n k - 1 ≤ n - ceilDiv (n * (k - 1)) k := by
  have h1 : ceilDiv n k - 1 ≤ n / k :=
    Nat.sub_le_of_le_add (ceilDiv_le_div_add_one n hk)
  have h2 : ceilDiv (n * (k - 1)) k ≤ n - n / k := by
    rw [ceilDiv_le_iff hk]
    have hdiv : k * (n / k) ≤ n := Nat.mul_div_le n k
    have hle : n / k ≤ n := Nat.div_le_self n k
    have hmul_sub : k * (n - n / k) = k * n - k * (n / k) := Nat.mul_sub_left_distrib k n (n / k)
    have hmul_k : n * (k - 1) = k * n - n := by
      rw [Nat.mul_sub_left_distrib n k 1, Nat.mul_one, Nat.mul_comm]
    rw [hmul_sub, hmul_k]
    omega
  have hle : n / k ≤ n := Nat.div_le_self n k
  omega

/-- Helper: restrict an `n`-process `(k + 1)`-valued swap algorithm to its first `r ≤ n` processes
with inputs in `Fin k` (padding outputs `≥ k` to `0`, unreachable by Validity). -/
private def restrictSwapAlgo {n r numObj k : ℕ} {SwapDom : Type}
    {initObj : Fin numObj → SwapDom} (hrn : r ≤ n) (hk : 1 ≤ k)
    (A : SwapNondetAlgo n numObj SwapDom (Fin (k + 1)) initObj) :
    SwapNondetAlgo r numObj SwapDom (Fin k) initObj where
  Coin := A.Coin
  nonemptyCoin := A.nonemptyCoin
  State := A.State
  initState := fun p v => A.initState ⟨p.val, lt_of_lt_of_le p.isLt hrn⟩ v.castSucc
  decided := fun s =>
    match A.decided s with
    | none => none
    | some w => if h : w.val < k then some ⟨w.val, h⟩ else some ⟨0, hk⟩
  nextAct := fun p s => A.nextAct ⟨p.val, lt_of_lt_of_le p.isLt hrn⟩ s
  stepLocal := fun p s c => A.stepLocal ⟨p.val, lt_of_lt_of_le p.isLt hrn⟩ s c
  stepObj := fun p s o resp c => A.stepObj ⟨p.val, lt_of_lt_of_le p.isLt hrn⟩ s o resp c
  stepLocal_decided_mono := fun p s c v h => by
    cases hd : A.decided s with
    | none => simp [hd] at h
    | some w =>
      rw [A.stepLocal_decided_mono _ s c w hd]
      simpa [hd] using h
  stepObj_decided_mono := fun p s o resp c v h => by
    cases hd : A.decided s with
    | none => simp [hd] at h
    | some w =>
      rw [A.stepObj_decided_mono _ s o resp c w hd]
      simpa [hd] using h

/-- Lift an `r`-process schedule into an `n`-process schedule via the canonical prefix embedding. -/
private def liftSteps {r n : ℕ} {Coin : Type} (hrn : r ≤ n)
    (α : List (NondetStep r Coin)) : List (NondetStep n Coin) :=
  α.map (fun e => ⟨⟨e.proc.val, lt_of_lt_of_le e.proc.isLt hrn⟩, e.coin⟩)

/-- Unfolding lemma for `(restrictSwapAlgo hrn hk A).decided` without unfolding `exec`. -/
private theorem restrictSwapAlgo_decided {n r numObj k : ℕ} {SwapDom : Type}
    {initObj : Fin numObj → SwapDom} (hrn : r ≤ n) (hk : 1 ≤ k)
    (A : SwapNondetAlgo n numObj SwapDom (Fin (k + 1)) initObj) (s : A.State) :
    (restrictSwapAlgo hrn hk A).decided s =
      match A.decided s with
      | none => none
      | some w => if h : w.val < k then some ⟨w.val, h⟩ else some ⟨0, hk⟩ := rfl

/-- Exact correspondence between executing `restrictSwapAlgo` and executing `A` on the lifted
schedule. -/
private theorem restrictSwapAlgo_exec {n r numObj k : ℕ} {SwapDom : Type}
    {initObj : Fin numObj → SwapDom} (hrn : r ≤ n) (hk : 1 ≤ k)
    (A : SwapNondetAlgo n numObj SwapDom (Fin (k + 1)) initObj)
    (CR : NondetConfig (restrictSwapAlgo hrn hk A)) (CA : NondetConfig A)
    (hO : CR.objVal = CA.objVal)
    (hP : ∀ p : Fin r, CR.procState p = CA.procState ⟨p.val, lt_of_lt_of_le p.isLt hrn⟩)
    (α : List (NondetStep r A.Coin)) :
    ((restrictSwapAlgo hrn hk A).exec CR α).objVal = (A.exec CA (liftSteps hrn α)).objVal ∧
    ∀ p : Fin r, ((restrictSwapAlgo hrn hk A).exec CR α).procState p =
      (A.exec CA (liftSteps hrn α)).procState ⟨p.val, lt_of_lt_of_le p.isLt hrn⟩ := by
  induction α generalizing CR CA with
  | nil => exact ⟨hO, hP⟩
  | cons e α ih =>
    let eA : NondetStep n A.Coin := ⟨⟨e.proc.val, lt_of_lt_of_le e.proc.isLt hrn⟩, e.coin⟩
    have hst_e : CR.procState e.proc = CA.procState eA.proc := hP e.proc
    have hO_step : ((restrictSwapAlgo hrn hk A).step CR e).objVal = (A.step CA eA).objVal := by
      unfold NondetAlgo.step restrictSwapAlgo
      dsimp only
      rw [hst_e, hO]
      cases hdec : A.decided (CA.procState eA.proc) with
      | some w =>
        by_cases hw : w.val < k <;> simp [hw, hO]
      | none =>
        cases A.nextAct eA.proc (CA.procState eA.proc) with
        | none => rfl
        | some act => rcases act with ⟨o, op⟩; rfl
    have hP_step : ∀ p : Fin r,
        ((restrictSwapAlgo hrn hk A).step CR e).procState p =
        (A.step CA eA).procState ⟨p.val, lt_of_lt_of_le p.isLt hrn⟩ := by
      intro p
      by_cases hpe : p = e.proc
      · subst hpe
        unfold NondetAlgo.step restrictSwapAlgo
        dsimp only
        rw [hst_e, hO]
        cases hdec : A.decided (CA.procState eA.proc) with
        | some w =>
          by_cases hw : w.val < k <;> simp [hw, hst_e, eA]
        | none =>
          cases hact : A.nextAct eA.proc (CA.procState eA.proc) with
          | none =>
            simp only [eA, Function.update_self]
          | some act =>
            rcases act with ⟨o, op⟩
            simp only [eA, Function.update_self]
      · have hneA : (⟨p.val, lt_of_lt_of_le p.isLt hrn⟩ : Fin n) ≠ eA.proc :=
          fun h => hpe (Fin.ext (congrArg (Fin.val (n := n)) h))
        rw [(restrictSwapAlgo hrn hk A).step_procState_ne CR e hpe,
            A.step_procState_ne CA eA hneA]
        exact hP p
    exact ih ((restrictSwapAlgo hrn hk A).step CR e) (A.step CA eA) hO_step hP_step

/-- **Theorem 10 (Ovens 2023):** For all `1 ≤ k < n`, every nondeterministic solo-terminating
`n`-process `(k + 1)`-valued `k`-set agreement algorithm from `numObj` swap objects satisfies
`ceilDiv n k - 1 ≤ numObj`. -/
theorem theorem10_swap_k_set_agreement_lb :
    ∀ {k n numObj : ℕ}, 1 ≤ k → k < n →
      ∀ {SwapDom : Type} {initObj : Fin numObj → SwapDom}
        (A : SwapNondetAlgo n numObj SwapDom (Fin (k + 1)) initObj),
        A.SolvesKSetAgreement k → ceilDiv n k - 1 ≤ numObj := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k' ih =>
    intro n numObj _ hkn SwapDom initObj A hsol
    cases k' with
    | zero =>
      -- **Base case `k = 1` (`2 ≤ n`):** tight `n - 1 ≤ numObj`!
      have hn2 : 2 ≤ n := by omega
      let p0 : Fin n := ⟨0, by omega⟩
      let v0 : Fin 2 := ⟨0, by omega⟩
      let v1 : Fin 2 := ⟨1, by omega⟩
      let inp : Fin n → Fin 2 := fun p => if p = p0 then v0 else v1
      obtain ⟨α, hαOnly, hαDec⟩ := hsol.soloTerm (fun _ => v0) [] p0
      have hp0_dec : A.decided ((A.exec (A.initConfig (fun _ => v0)) α).procState p0) = some v0 := by
        cases hd : A.decided ((A.exec (A.initConfig (fun _ => v0)) α).procState p0) with
        | none => simp [hd] at hαDec
        | some w =>
          obtain ⟨q, hq⟩ := hsol.validity (fun _ => v0) α p0 w hd
          exact hq ▸ rfl
      have hrep := A.exec_indist_replay (P := fun p => p = p0) (O := fun _ => True)
        (A.initConfig (fun _ => v0)) (A.initConfig inp) α
        (fun p hp => by subst hp; simp [NondetAlgo.initConfig, inp])
        (fun _ _ => rfl) hαOnly (fun _ _ _ _ => trivial)
      have hp0_dec_inp : A.decided ((A.exec (A.initConfig inp) α).procState p0) = some v0 := by
        rw [← hrep.1 p0 rfl]; exact hp0_dec
      let Q : Finset (Fin n) := Finset.univ.erase p0
      have hQcard : Q.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_univ, Fintype.card_fin]
      have hlb := lemma9_swap_overwrite_lb A hsol inp Q v1
        (fun q hq => by simp [inp, (Finset.mem_erase.1 hq).1])
        α (fun e he hmem => (Finset.mem_erase.1 hmem).1 (hαOnly e he))
        (by
          have hv0_mem : v0 ∈ A.decidedSet (A.exec (A.initConfig inp) α) \ {v1} := by
            rw [Finset.mem_sdiff, A.mem_decidedSet_iff, Finset.mem_singleton]
            refine ⟨⟨p0, hp0_dec_inp⟩, fun h => ?_⟩
            have := congrArg Fin.val h
            simp [v0, v1] at this
          exact Finset.one_le_card.2 ⟨v0, hv0_mem⟩)
      simpa [ceilDiv_one, hQcard] using hlb
    | succ k'' =>
      -- **Inductive step `k = k'' + 2 ≥ 2`:**
      let k := k'' + 2
      have hk2 : 2 ≤ k := by omega
      have hk1 : 1 ≤ k - 1 := by omega
      let r := ceilDiv (n * (k - 1)) k
      have hr_gt : k - 1 < r := ceilDiv_mul_pred_gt hk2 hkn
      have hr_le : r ≤ n := ceilDiv_mul_pred_le (by omega)
      have hr_pos : 1 ≤ r := by omega
      let Rset : Finset (Fin n) := Finset.univ.filter (fun p => p.val < r)
      let Q : Finset (Fin n) := Finset.univ \ Rset
      have hRcard : Rset.card = r := by
        have h1 : Rset.card = (Finset.univ : Finset (Fin r)).card :=
          Finset.card_bij (fun (p : Fin n) (hp : p ∈ Rset) =>
              (⟨p.val, (Finset.mem_filter.1 hp).2⟩ : Fin r))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ heq => Fin.ext (congrArg (Fin.val (n := r)) heq))
            (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        simpa [Fintype.card_fin] using h1
      have hQcard : Q.card = n - r := by
        have hsum : Q.card + Rset.card = n := by
          simpa [Q, Finset.card_univ, Fintype.card_fin] using
            Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Rset)
        omega
      let topV : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      -- Case split: can an `R`-only execution from inputs `< k` on `R` decide all `k` values `< k`?
      by_cases hfull : ∃ (inpR : Fin r → Fin k) (αR : List (NondetStep r A.Coin)),
          let inpFull : Fin n → Fin (k + 1) := fun p =>
            if h : p.val < r then (inpR ⟨p.val, h⟩).castSucc else topV
          k ≤ (A.decidedSet (A.exec (A.initConfig inpFull) (liftSteps hr_le αR)) \ {topV}).card
      · -- **Case 1:** All `k` values `≠ topV` are decided -> apply `Lemma 9` to `Q = P \ R`!
        obtain ⟨inpR, αR, hdecK⟩ := hfull
        let inpFull : Fin n → Fin (k + 1) := fun p =>
          if h : p.val < r then (inpR ⟨p.val, h⟩).castSucc else topV
        have hlb := lemma9_swap_overwrite_lb A hsol inpFull Q topV
          (fun q hq => by
            have hnotR : q ∉ Rset := (Finset.mem_sdiff.1 hq).2
            have hge : ¬ q.val < r := fun h => hnotR (Finset.mem_filter.2 ⟨Finset.mem_univ q, h⟩)
            simp [inpFull, hge])
          (liftSteps hr_le αR)
          (fun e he hq => by
            rcases List.mem_map.1 he with ⟨eR, _, rfl⟩
            have hnotR : (⟨eR.proc.val, lt_of_lt_of_le eR.proc.isLt hr_le⟩ : Fin n) ∉ Rset :=
              (Finset.mem_sdiff.1 hq).2
            exact hnotR (Finset.mem_filter.2 ⟨Finset.mem_univ _, eR.proc.isLt⟩))
          hdecK
        rw [hQcard] at hlb
        exact le_trans (ceilDiv_sub_one_le_sub_ceilDiv_mul_pred (by omega)) hlb
      · -- **Case 2:** No `R`-only run decides `k` values -> `restrictSwapAlgo` solves `(k - 1)`-set agreement!
        push Not at hfull
        have hk_pos : 1 ≤ k := by omega
        let AR := restrictSwapAlgo hr_le hk_pos A
        have hAR_dec : ∀ s : AR.State, AR.decided s =
            match A.decided s with
            | none => none
            | some w => if h : w.val < k then some ⟨w.val, h⟩ else some ⟨0, hk_pos⟩ := by
          intro s
          simp only [AR, restrictSwapAlgo]
          cases A.decided s with
          | none => rfl
          | some w => by_cases hw : w.val < k <;> simp [hw]
        have hAR_sol : AR.SolvesKSetAgreement (k - 1) := by
          refine ⟨?_, ?_, ?_⟩
          · -- `(k - 1)`-Agreement
            intro inpR αR
            let inpPad : Fin n → Fin (k + 1) := fun p =>
              if h : p.val < r then (inpR ⟨p.val, h⟩).castSucc else (inpR ⟨0, hr_pos⟩).castSucc
            let inpTop : Fin n → Fin (k + 1) := fun p =>
              if h : p.val < r then (inpR ⟨p.val, h⟩).castSucc else topV
            have hcorrPad := restrictSwapAlgo_exec hr_le (by omega) A
              (AR.initConfig inpR) (A.initConfig inpPad) rfl
              (fun p => by simp [AR, restrictSwapAlgo, NondetAlgo.initConfig, inpPad, p.isLt]) αR
            have hcorrTop := restrictSwapAlgo_exec hr_le (by omega) A
              (AR.initConfig inpR) (A.initConfig inpTop) rfl
              (fun p => by simp [AR, restrictSwapAlgo, NondetAlgo.initConfig, inpTop, p.isLt]) αR
            -- Every decided value in `A.exec (initConfig inpPad) (liftSteps αR)` is `< k` by Validity!
            let projK : Fin (k + 1) → Fin k :=
              fun w => if h : w.val < k then ⟨w.val, h⟩ else ⟨0, by omega⟩
            have hsub_img : AR.decidedSet (AR.exec (AR.initConfig inpR) αR) ⊆
                (A.decidedSet (A.exec (A.initConfig inpTop) (liftSteps hr_le αR)) \ {topV}).image
                  projK := by
              intro v hv
              rcases (AR.mem_decidedSet_iff _ v).1 hv with ⟨p, hp⟩
              have hst_pad := hcorrPad.2 p
              have hst_top := hcorrTop.2 p
              rw [hAR_dec] at hp
              cases hdec : A.decided ((AR.exec (AR.initConfig inpR) αR).procState p) with
              | none =>
                rw [hdec] at hp; cases hp
              | some w =>
                have hw_pad : A.decided ((A.exec (A.initConfig inpPad) (liftSteps hr_le αR)).procState
                    ⟨p.val, lt_of_lt_of_le p.isLt hr_le⟩) = some w := by
                  rw [← hst_pad]; exact hdec
                obtain ⟨q, hq⟩ := hsol.validity inpPad (liftSteps hr_le αR) _ w hw_pad
                have hw_lt : w.val < k := by
                  rw [← hq]; unfold inpPad
                  split_ifs <;> simp only [Fin.val_castSucc] <;> exact Fin.isLt _
                have hw_ne_top : w ≠ topV := fun heq => by
                  have := congrArg Fin.val heq; simp [topV] at this; omega
                have hw_top : A.decided ((A.exec (A.initConfig inpTop) (liftSteps hr_le αR)).procState
                    ⟨p.val, lt_of_lt_of_le p.isLt hr_le⟩) = some w := by
                  rw [← hst_top]; exact hdec
                rw [Finset.mem_image]
                refine ⟨w, Finset.mem_sdiff.2 ⟨(A.mem_decidedSet_iff _ w).2 ⟨_, hw_top⟩,
                  by simp [hw_ne_top]⟩, ?_⟩
                rw [hdec] at hp
                simp only [projK, hw_lt, ↓reduceDIte, Option.some.injEq] at hp ⊢
                exact hp
            have hlt_k : (A.decidedSet (A.exec (A.initConfig inpTop)
                (liftSteps hr_le αR)) \ {topV}).card < k :=
              Nat.lt_of_not_ge (hfull inpR αR)
            have hle1 := Finset.card_le_card hsub_img
            have hle2 := Finset.card_image_le (s := A.decidedSet
              (A.exec (A.initConfig inpTop) (liftSteps hr_le αR)) \ {topV}) (f := projK)
            omega
          · -- Validity
            intro inpR αR p v hv
            let inpPad : Fin n → Fin (k + 1) := fun q =>
              if h : q.val < r then (inpR ⟨q.val, h⟩).castSucc else (inpR ⟨0, hr_pos⟩).castSucc
            have hcorr := restrictSwapAlgo_exec hr_le (by omega) A
              (AR.initConfig inpR) (A.initConfig inpPad) rfl
              (fun q => by simp [AR, restrictSwapAlgo, NondetAlgo.initConfig, inpPad, q.isLt]) αR
            rw [hAR_dec] at hv
            cases hdec : A.decided ((AR.exec (AR.initConfig inpR) αR).procState p) with
            | none =>
              rw [hdec] at hv; cases hv
            | some w =>
              have hw_pad : A.decided ((A.exec (A.initConfig inpPad) (liftSteps hr_le αR)).procState
                  ⟨p.val, lt_of_lt_of_le p.isLt hr_le⟩) = some w := by
                rw [← hcorr.2 p]; exact hdec
              obtain ⟨q, hq⟩ := hsol.validity inpPad (liftSteps hr_le αR) _ w hw_pad
              have hw_lt : w.val < k := by
                rw [← hq]; unfold inpPad
                split_ifs <;> simp only [Fin.val_castSucc] <;> exact Fin.isLt _
              rw [hdec] at hv
              simp only [hw_lt, ↓reduceDIte, Option.some.injEq] at hv
              unfold inpPad at hq
              split_ifs at hq with hqr
              · refine ⟨⟨q.val, hqr⟩, ?_⟩
                apply Fin.ext
                have := congrArg Fin.val hq
                simp only [Fin.val_castSucc] at this
                rw [← hv]; exact this
              · refine ⟨⟨0, hr_pos⟩, ?_⟩
                apply Fin.ext
                have := congrArg Fin.val hq
                simp only [Fin.val_castSucc] at this
                rw [← hv]; exact this
          · -- NondetSoloTerm
            intro inpR αR p
            let inpPad : Fin n → Fin (k + 1) := fun q =>
              if h : q.val < r then (inpR ⟨q.val, h⟩).castSucc else (inpR ⟨0, hr_pos⟩).castSucc
            have hcorr1 := restrictSwapAlgo_exec hr_le (by omega) A
              (AR.initConfig inpR) (A.initConfig inpPad) rfl
              (fun q => by simp [AR, restrictSwapAlgo, NondetAlgo.initConfig, inpPad, q.isLt]) αR
            obtain ⟨σA, hσAOnly, hσADec⟩ :=
              hsol.soloTerm inpPad (liftSteps hr_le αR) ⟨p.val, lt_of_lt_of_le p.isLt hr_le⟩
            let σR : List (NondetStep r A.Coin) := σA.map (fun e => ⟨p, e.coin⟩)
            have hlift_eq : liftSteps hr_le σR = σA := by
              unfold liftSteps σR
              rw [List.map_map]
              rw [List.map_congr_left (g := id) fun e he => ?_]
              · exact List.map_id σA
              · have hp_eq := hσAOnly e he
                cases e
                simp only [Function.comp_apply, id_eq, NondetStep.mk.injEq, and_true]
                exact hp_eq.symm
            have hcorr2 := restrictSwapAlgo_exec hr_le hk_pos A
              (AR.exec (AR.initConfig inpR) αR)
              (A.exec (A.initConfig inpPad) (liftSteps hr_le αR))
              hcorr1.1 hcorr1.2 σR
            refine ⟨σR, fun e he => ?_, ?_⟩
            · rcases List.mem_map.1 he with ⟨_, _, rfl⟩; rfl
            · rw [hlift_eq] at hcorr2
              have hst : (AR.exec (AR.exec (AR.initConfig inpR) αR) σR).procState p =
                  (A.exec (A.exec (A.initConfig inpPad) (liftSteps hr_le αR)) σA).procState
                    ⟨p.val, lt_of_lt_of_le p.isLt hr_le⟩ := hcorr2.2 p
              rw [hAR_dec, hst]
              cases hd : A.decided ((A.exec (A.exec (A.initConfig inpPad) (liftSteps hr_le αR)) σA).procState
                  ⟨p.val, lt_of_lt_of_le p.isLt hr_le⟩) with
              | none =>
                rw [hd] at hσADec; cases hσADec
              | some w =>
                by_cases hw : w.val < k <;> simp [hw]
        -- Apply induction hypothesis to `AR` with `(k'' + 1, r)`:
        have hih := ih (n := r) (numObj := numObj) (by omega) hr_gt AR hAR_sol
        have hceil_eq : ceilDiv r (k'' + 1) = ceilDiv n (k'' + 2) :=
          ceilDiv_ceilDiv_mul_pred_eq (n := n) (k := k'' + 2) (by omega)
        rw [hceil_eq] at hih
        exact hih

/-- **Theorem 10 Specialization to `ℕ`-Valued Swap Objects:** Every nondeterministic
solo-terminating `n`-process `(k + 1)`-valued `k`-set agreement algorithm from `ℕ`-valued swap
objects (`1 ≤ k < n`) uses at least `ceilDiv n k - 1` objects. -/
theorem theorem10_nat_swap_k_set_agreement_lb {n k numObj : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {initObj : Fin numObj → ℕ}
    (A : SwapNondetAlgo n numObj ℕ (Fin (k + 1)) initObj)
    (hsol : A.SolvesKSetAgreement k) :
    ceilDiv n k - 1 ≤ numObj :=
  theorem10_swap_k_set_agreement_lb hk hkn A hsol

/-- **Tight Consensus Bound (`k = 1`, Ovens 2023 Theorem 10 matching Algorithm 1):**
For all `n ≥ 2`, every nondeterministic solo-terminating `n`-process binary (`Fin 2`) consensus
algorithm from swap objects uses at least `n - 1` swap objects, exactly matching `Algorithm 1`. -/
theorem theorem10_swap_consensus_tight_lb {n numObj : ℕ} (hn2 : 2 ≤ n)
    {SwapDom : Type} {initObj : Fin numObj → SwapDom}
    (A : SwapNondetAlgo n numObj SwapDom (Fin 2) initObj)
    (hsol : A.SolvesKSetAgreement 1) :
    n - 1 ≤ numObj := by
  have h := theorem10_swap_k_set_agreement_lb (k := 1) le_rfl (by omega : 1 < n) A hsol
  simpa [ceilDiv_one] using h

/-- **Corollary 11 (Ovens 2023):** Every obstruction-free `n`-process `(k + 1)`-valued `k`-set
agreement algorithm from swap objects (`1 ≤ k < n`) requires at least `ceilDiv n k - 1` objects. -/
theorem corollary11_of_swap_k_set_agreement_lb {n k numObj : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {SwapDom : Type} {initObj : Fin numObj → SwapDom}
    (A : DetAlgo n numObj (fun o => swapObjSpec SwapDom (initObj o)) (Fin (k + 1)) (Fin (k + 1)))
    (hsol : A.SolvesOFKSetAgreement k) :
    ceilDiv n k - 1 ≤ numObj :=
  theorem10_swap_k_set_agreement_lb hk hkn A.toNondet
    (DetAlgo.solvesOFKSetAgreement_toNondet hsol)

/-- **Inline `0`-BB Nontrivial-Only Historyless Corollary (Ovens 2023, Section 4):**
Using the inline Fich–Herlihy–Shavit / Ellen–Fatourou–Ruppert simulation (`0`-BB), every
nondeterministic solo-terminating `n`-process `(k + 1)`-valued `k`-set agreement algorithm from
nontrivial-only historyless objects (`1 ≤ k < n`) requires at least `ceilDiv n k - 1` objects. -/
theorem corollary_nontrivial_historyless_k_set_agreement_lb {n k numObj : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) {Dom : Type}
    (hObj : Fin numObj → HistorylessSpec Dom) (hnt : ∀ o, (hObj o).NontrivialOnly)
    (A : NondetAlgo n numObj (fun o => (hObj o).toObjSpec) (Fin (k + 1)) (Fin (k + 1)))
    (hsol : A.SolvesKSetAgreement k) :
    ceilDiv n k - 1 ≤ numObj :=
  theorem10_swap_k_set_agreement_lb hk hkn
    (simulateNondetNontrivialHistorylessBySwap hObj hnt A)
    (simulateNondetNontrivial_preserves_KSetAgreement hObj hnt A hsol)

end SwapLowerBound

end PNP.Ovens23SetAgreementAlgAndLBTheorem


