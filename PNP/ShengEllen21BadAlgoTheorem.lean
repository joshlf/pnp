/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ShengEllen21SyncMPCore
import PNP.ShengEllen21BinaryExtTheorem

/-!
# The Family of Bad Algorithms `B(m*)`, Properties, and Appendix A Violation (Sheng & Ellen 2021)

This module formalizes Section 5 (`Algorithm B(m*)`, Observations 4–6, and Lemma 7) and Appendix A
of Yilun Sheng and Faith Ellen, *"Extension-Based Proofs for Synchronous Message Passing"*,
*35th International Symposium on Distributed Computing (DISC 2021)*, LIPIcs Vol. 209,
Article No. 36, pp. 36:1–36:17, `doi:10.4230/LIPIcs.DISC.2021.36`.

## Main Components

1. **`Algorithm B(m*)` (`Section 5`):**
   - `recvSenders`, `recvMsgCount`, `recvValCount`, `seenCountOf`, `twiceSeenValues`,
     `seenValuesSet`: Strict separation between messages received from other processes (`j ≠ i`)
     and values seen (`self.adopt` together with received messages from `j ≠ i`).
   - `badAlgo`: The `(k + 1)`-member family `B(m*)` (`m* : Fin (k + 1)`).
   - `badAlgo_cases_disjoint` and `badAlgo_validity`: Mutual exclusivity of the two special
     output rules and proof that `B(m*)` satisfies validity on every valid execution.
2. **Round-`t` Decision Properties (`Section 5`):**
   - `badAlgo_obs4` (**Observation 4**): Seeing `≤ k` distinct values forces outputting `self.adopt`.
   - `badAlgo_obs5` (**Observation 5**): Seeing `self.adopt` at least twice forces `self.adopt`.
   - `badAlgo_obs6` (**Observation 6**): Never seeing `m` forbids outputting `m`.
   - `badAlgo_lemma7` (**Lemma 7**): Seeing `m` at most once, every other value at least once,
     and receiving `≥ k + 1` messages forbids outputting `m`.
3. **Appendix A Violation Construction (`k ≥ 2`, `t ≥ 2`, `n = k * (t + 1) + 1`):**
   - `badAlgoCeSched` and `badAlgo_violates_kAgreement`: Every `B(m*)` admits a valid `t`-round
     `k`-crash execution in which all `k + 1` values are output (including the `t = 2` base case
     and all boundary indices `2k + 1 ≤ i ≤ n - 1`).
-/

set_option autoImplicit false

namespace PNP.ShengEllen21BadAlgoTheorem

open PNP.ShengEllen21SyncMPCore

/-! ## Section 1: Message Counting, `Algorithm B(m*)`, Validity, Observations 4–6, Lemma 7 -/

/-- Set of other processes `j ≠ i` from which `i` received a message in `recv`. -/
def recvSenders {n k : ℕ} (i : Fin n)
    (recv : List (Option (FullView n (Fin (k + 1))))) : Finset (Fin n) :=
  (Finset.univ.erase i).filter fun j => (getRecv recv j).isSome

/-- Number of messages received by `i` from other processes `j ≠ i` in `recv`. -/
def recvMsgCount {n k : ℕ} (i : Fin n)
    (recv : List (Option (FullView n (Fin (k + 1))))) : ℕ :=
  (recvSenders i recv).card

/-- Number of messages with adopted value `m` received by `i` from other processes `j ≠ i`. -/
def recvValCount {n k : ℕ} (i : Fin n)
    (recv : List (Option (FullView n (Fin (k + 1))))) (m : Fin (k + 1)) : ℕ :=
  ((Finset.univ.erase i).filter fun j => (getRecv recv j).map FullView.adopt = some m).card

/-- Total number of times `i` saw value `m` during the round (`self.adopt` plus received messages
from `j ≠ i`). -/
def seenCountOf {n k : ℕ} (self : FullView n (Fin (k + 1))) (i : Fin n)
    (recv : List (Option (FullView n (Fin (k + 1))))) (m : Fin (k + 1)) : ℕ :=
  recvValCount i recv m + if self.adopt = m then 1 else 0

/-- Values seen at least twice by `i` during the round. -/
def twiceSeenValues {n k : ℕ} (self : FullView n (Fin (k + 1))) (i : Fin n)
    (recv : List (Option (FullView n (Fin (k + 1))))) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun m => 2 ≤ seenCountOf self i recv m

/-- Set of distinct values seen at least once by `i` during the round. -/
def seenValuesSet {n k : ℕ} (self : FullView n (Fin (k + 1))) (i : Fin n)
    (recv : List (Option (FullView n (Fin (k + 1))))) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun m => 1 ≤ seenCountOf self i recv m

/-- First special case of `B(m*)`: received `≥ k + 1` messages, `0` with `self.adopt`, and `≥ 1`
with every other value. -/
def BadAlgoCase1 {n k : ℕ} (self : FullView n (Fin (k + 1))) (i : Fin n)
    (recv : List (Option (FullView n (Fin (k + 1))))) : Prop :=
  k + 1 ≤ recvMsgCount i recv ∧
  recvValCount i recv self.adopt = 0 ∧
  ∀ m : Fin (k + 1), m ≠ self.adopt → 1 ≤ recvValCount i recv m

/-- Second special case of `B(m*)`: `self.adopt = m*` and every value in `Fin (k + 1)` was seen
exactly once. -/
def BadAlgoCase2 {n k : ℕ} (mStar : Fin (k + 1)) (self : FullView n (Fin (k + 1))) (i : Fin n)
    (recv : List (Option (FullView n (Fin (k + 1))))) : Prop :=
  self.adopt = mStar ∧ ∀ m : Fin (k + 1), seenCountOf self i recv m = 1

/-- Decidability instance for `BadAlgoCase1`. -/
instance instDecidableBadAlgoCase1 {n k : ℕ} (self : FullView n (Fin (k + 1))) (i : Fin n)
    (recv : List (Option (FullView n (Fin (k + 1))))) :
    Decidable (BadAlgoCase1 self i recv) := by
  unfold BadAlgoCase1
  infer_instance

/-- Decidability instance for `BadAlgoCase2`. -/
instance instDecidableBadAlgoCase2 {n k : ℕ} (mStar : Fin (k + 1))
    (self : FullView n (Fin (k + 1))) (i : Fin n)
    (recv : List (Option (FullView n (Fin (k + 1))))) :
    Decidable (BadAlgoCase2 mStar self i recv) := by
  unfold BadAlgoCase2
  infer_instance

/-- Pigeonhole lemma: receiving `≥ k + 1` messages with none matching `self.adopt` guarantees at
least one value was seen at least twice. -/
theorem twiceSeenValues_nonempty_of_count {n k : ℕ} {self : FullView n (Fin (k + 1))}
    {i : Fin n} {recv : List (Option (FullView n (Fin (k + 1))))}
    (hMsg : k + 1 ≤ recvMsgCount i recv) (hSelf : recvValCount i recv self.adopt = 0) :
    (twiceSeenValues self i recv).Nonempty := by
  have hNeSelf : ∀ j ∈ recvSenders i recv, ∀ w,
      getRecv recv j = some w → w.adopt ≠ self.adopt := by
    intro j hj w hw hEq
    have hjEr := (Finset.mem_filter.mp hj).1
    have hMem : j ∈ (Finset.univ.erase i).filter fun j' =>
        (getRecv recv j').map FullView.adopt = some self.adopt := by
      simp [Finset.mem_filter, hjEr, hw, hEq]
    have hEmp : ((Finset.univ.erase i).filter fun j' =>
        (getRecv recv j').map FullView.adopt = some self.adopt) = ∅ :=
      Finset.card_eq_zero.mp hSelf
    rw [hEmp] at hMem
    exact Finset.notMem_empty j hMem
  let f : recvSenders i recv → (Finset.univ.erase self.adopt : Finset (Fin (k + 1))) := fun j =>
    let w := (getRecv recv j.1).get (Finset.mem_filter.mp j.2).2
    ⟨w.adopt, Finset.mem_erase.mpr ⟨hNeSelf j.1 j.2 w (Option.some_get _).symm, Finset.mem_univ _⟩⟩
  have hCardLt : Fintype.card (Finset.univ.erase self.adopt : Finset (Fin (k + 1))) <
      Fintype.card (recvSenders i recv) := by
    simp only [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    change k < recvMsgCount i recv
    omega
  obtain ⟨j1, j2, hNe, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hCardLt
  let m : Fin (k + 1) := (f j1).1
  refine ⟨m, ?_⟩
  simp only [twiceSeenValues, Finset.mem_filter, Finset.mem_univ, true_and]
  have hj12 : j1.1 ≠ j2.1 := fun h => hNe (Subtype.ext h)
  have hSub : ({j1.1, j2.1} : Finset (Fin n)) ⊆ (Finset.univ.erase i).filter fun j =>
      (getRecv recv j).map FullView.adopt = some m := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · have hjGet := (Finset.mem_filter.mp j1.2).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp j1.2).1, ?_⟩
      cases h : getRecv recv j1.1 with
      | none => simp [h] at hjGet
      | some w => simp [f, m, h]
    · rw [Finset.mem_singleton] at hj'; subst hj'
      have hjGet := (Finset.mem_filter.mp j2.2).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp j2.2).1, ?_⟩
      cases h : getRecv recv j2.1 with
      | none => simp [h] at hjGet
      | some w =>
        have hVal := congrArg Subtype.val hEq.symm
        dsimp [f] at hVal
        simp only [h, Option.get_some] at hVal
        simp only [Option.map_some, Option.some.injEq]
        exact hVal
  have hCnt : 2 ≤ recvValCount i recv m := by
    calc 2 = ({j1.1, j2.1} : Finset (Fin n)).card := (Finset.card_pair hj12).symm
      _ ≤ recvValCount i recv m := Finset.card_le_card hSub
  simp only [seenCountOf]; omega

/-- Decision function for process `i` in `Algorithm B(m*)`. -/
def badAlgoDecide {n k : ℕ} (mStar : Fin (k + 1)) (i : Fin n) :
    FullView n (Fin (k + 1)) → Fin (k + 1)
  | .init v => v
  | .step self recv =>
    if h1 : BadAlgoCase1 self i recv then
      (twiceSeenValues self i recv).min' (twiceSeenValues_nonempty_of_count h1.1 h1.2.1)
    else if BadAlgoCase2 mStar self i recv then
      ⟨(mStar.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
    else
      self.adopt

/-- The bad full-information algorithm `B(m*)` parameterized by `m* : Fin (k + 1)`. -/
def badAlgo (n t k : ℕ) (mStar : Fin (k + 1)) : FullInfoAlgo n t (Fin (k + 1)) where
  decide := badAlgoDecide mStar

/-- In Case 2 of `B(m*)`, process `i` received exactly `k` messages. -/
theorem badAlgo_case2_recvMsgCount {n k : ℕ} {mStar : Fin (k + 1)}
    {self : FullView n (Fin (k + 1))} {i : Fin n}
    {recv : List (Option (FullView n (Fin (k + 1))))}
    (h2 : BadAlgoCase2 mStar self i recv) :
    recvMsgCount i recv = k := by
  have hSelf0 : recvValCount i recv self.adopt = 0 := by
    have := h2.2 self.adopt; simp [seenCountOf] at this; exact this
  have hOther1 : ∀ m : Fin (k + 1), m ≠ self.adopt → recvValCount i recv m = 1 := by
    intro m hne
    have := h2.2 m; simp [seenCountOf, hne.symm] at this; exact this
  have hNeSelf : ∀ j ∈ recvSenders i recv, ∀ w,
      getRecv recv j = some w → w.adopt ≠ self.adopt := by
    intro j hj w hw hEq
    have hMem : j ∈ (Finset.univ.erase i).filter fun j' =>
        (getRecv recv j').map FullView.adopt = some self.adopt := by
      simp [Finset.mem_filter, (Finset.mem_filter.mp hj).1, hw, hEq]
    have hEmp : ((Finset.univ.erase i).filter fun j' =>
        (getRecv recv j').map FullView.adopt = some self.adopt) = ∅ :=
      Finset.card_eq_zero.mp hSelf0
    rw [hEmp] at hMem
    exact Finset.notMem_empty j hMem
  let f : recvSenders i recv → (Finset.univ.erase self.adopt : Finset (Fin (k + 1))) := fun j =>
    let w := (getRecv recv j.1).get (Finset.mem_filter.mp j.2).2
    ⟨w.adopt, Finset.mem_erase.mpr ⟨hNeSelf j.1 j.2 w (Option.some_get _).symm, Finset.mem_univ _⟩⟩
  have hInjF : Function.Injective f := by
    intro j1 j2 hEq
    by_contra hNe
    have hj12 : j1.1 ≠ j2.1 := fun h => hNe (Subtype.ext h)
    let m : Fin (k + 1) := (f j1).1
    have hSub : ({j1.1, j2.1} : Finset (Fin n)) ⊆ (Finset.univ.erase i).filter fun j =>
        (getRecv recv j).map FullView.adopt = some m := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp j1.2).1, ?_⟩
        cases h : getRecv recv j1.1 with
        | none => have := (Finset.mem_filter.mp j1.2).2; simp [h] at this
        | some w => simp [f, m, h]
      · rw [Finset.mem_singleton] at hj'; subst hj'
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp j2.2).1, ?_⟩
        cases h : getRecv recv j2.1 with
        | none => have := (Finset.mem_filter.mp j2.2).2; simp [h] at this
        | some w =>
          have hVal := congrArg Subtype.val hEq.symm
          dsimp [f] at hVal
          simp only [h, Option.get_some] at hVal
          simp only [Option.map_some, Option.some.injEq]
          exact hVal
    have h2Le : 2 ≤ recvValCount i recv m := by
      calc 2 = ({j1.1, j2.1} : Finset (Fin n)).card := (Finset.card_pair hj12).symm
        _ ≤ recvValCount i recv m := Finset.card_le_card hSub
    have h1 := hOther1 m (Finset.mem_erase.mp (f j1).2).1
    omega
  have hLe : recvMsgCount i recv ≤ k := by
    have hc := Fintype.card_le_of_injective f hInjF
    simp only [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin] at hc
    exact hc
  let E : Finset (Fin (k + 1)) := Finset.univ.erase self.adopt
  let s (m : Fin (k + 1)) : Finset (Fin n) :=
    (Finset.univ.erase i).filter fun j => (getRecv recv j).map FullView.adopt = some m
  have hsNe : ∀ m : Fin (k + 1), m ≠ self.adopt → (s m).Nonempty := fun m hm =>
    Finset.card_pos.mp (by change 0 < recvValCount i recv m; rw [hOther1 m hm]; omega)
  let g : E → recvSenders i recv := fun m =>
    let j := (hsNe m.1 (Finset.mem_erase.mp m.2).1).choose
    have hjMem := (hsNe m.1 (Finset.mem_erase.mp m.2).1).choose_spec
    ⟨j, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjMem).1, by
      rcases Option.map_eq_some_iff.mp (Finset.mem_filter.mp hjMem).2 with ⟨_, hGet, _⟩
      rw [hGet]; rfl⟩⟩
  have hInjG : Function.Injective g := by
    intro m1 m2 hEq
    have hj1 := (Finset.mem_filter.mp (hsNe m1.1 (Finset.mem_erase.mp m1.2).1).choose_spec).2
    have hj2 := (Finset.mem_filter.mp (hsNe m2.1 (Finset.mem_erase.mp m2.2).1).choose_spec).2
    have hJ : (g m1).1 = (g m2).1 := congrArg Subtype.val hEq
    dsimp [g] at hJ
    rw [hJ] at hj1
    exact Subtype.ext (Option.some.inj (hj1.symm.trans hj2))
  have hGe : k ≤ recvMsgCount i recv := by
    have hc := Fintype.card_le_of_injective g hInjG
    simp only [E, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin] at hc
    exact hc
  omega

/-- Mutual exclusivity: Case 1 and Case 2 of `B(m*)` can never hold simultaneously. -/
theorem badAlgo_cases_disjoint {n k : ℕ} {mStar : Fin (k + 1)}
    {self : FullView n (Fin (k + 1))} {i : Fin n}
    {recv : List (Option (FullView n (Fin (k + 1))))} :
    ¬ (BadAlgoCase1 self i recv ∧ BadAlgoCase2 mStar self i recv) := by
  rintro ⟨h1, h2⟩
  have hk := badAlgo_case2_recvMsgCount h2
  have := h1.1
  omega

/-- Every decision of `badAlgoDecide mStar i (.step self recv)` equals `self.adopt` or the
adopted value of some received message in `recv`. -/
theorem badAlgoDecide_mem_self_or_recv {n k : ℕ} (mStar : Fin (k + 1)) (i : Fin n)
    (self : FullView n (Fin (k + 1))) (recv : List (Option (FullView n (Fin (k + 1))))) :
    badAlgoDecide mStar i (.step self recv) = self.adopt ∨
      ∃ j ∈ Finset.univ.erase i, ∃ w,
        getRecv recv j = some w ∧ badAlgoDecide mStar i (.step self recv) = w.adopt := by
  dsimp only [badAlgoDecide]
  split_ifs with h1 h2
  · let y := (twiceSeenValues self i recv).min' (twiceSeenValues_nonempty_of_count h1.1 h1.2.1)
    have hMin := Finset.min'_mem (twiceSeenValues self i recv)
      (twiceSeenValues_nonempty_of_count h1.1 h1.2.1)
    dsimp only [twiceSeenValues] at hMin
    rw [Finset.mem_filter] at hMin
    have hSeen : 2 ≤ seenCountOf self i recv y := hMin.2
    have hDef : seenCountOf self i recv y =
        recvValCount i recv y + if self.adopt = y then 1 else 0 := rfl
    have hPos : 1 ≤ recvValCount i recv y := by
      change 2 ≤ recvValCount i recv y + if self.adopt = y then 1 else 0 at hSeen
      by_cases hEq : self.adopt = y
      · simp only [hEq, ↓reduceIte] at hSeen; omega
      · simp only [hEq, ↓reduceIte, Nat.add_zero] at hSeen; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hPos
    rcases Finset.mem_filter.mp hj with ⟨hjEr, hjMap⟩
    cases hGet : getRecv recv j with
    | none => simp [hGet] at hjMap
    | some w =>
      rw [hGet, Option.map_some, Option.some.injEq] at hjMap
      exact .inr ⟨j, hjEr, w, hGet, hjMap.symm⟩
  · by_cases hk0 : k = 0
    · left; subst hk0
      exact Fin.ext (by have := self.adopt.isLt; omega)
    · let y : Fin (k + 1) := ⟨(mStar.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      have hyNe : self.adopt ≠ y := by
        rw [h2.1]
        intro hEq
        have hv := congrArg Fin.val hEq
        dsimp [y] at hv
        by_cases hmk : mStar.val = k
        · rw [hmk, Nat.mod_self] at hv; omega
        · have hmLt : mStar.val + 1 < k + 1 := by omega
          rw [Nat.mod_eq_of_lt hmLt] at hv; omega
      have hCnt := h2.2 y
      simp only [seenCountOf, hyNe, ↓reduceIte, Nat.add_zero] at hCnt
      have hPos : 1 ≤ recvValCount i recv y := by omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hPos
      rcases Finset.mem_filter.mp hj with ⟨hjEr, hjMap⟩
      cases hGet : getRecv recv j with
      | none => simp [hGet] at hjMap
      | some w =>
        rw [hGet, Option.map_some, Option.some.injEq] at hjMap
        exact .inr ⟨j, hjEr, w, hGet, hjMap.symm⟩
  · exact .inl rfl

/-- Validity of `badAlgo`: along any valid schedule from initial inputs `x`, every output of
`B(m*)` is some process's input value. -/
theorem badAlgo_validity (n t k : ℕ) (mStar : Fin (k + 1))
    (x : InitCfg n (Fin (k + 1))) (σs : List (OneRoundSched n)) :
    SatisfiesValidity (badAlgo n t k mStar) x (runSched (initSyncCfg x) σs) := by
  intro out hOut
  simp only [outputSet, badAlgo, Finset.mem_biUnion, Finset.mem_univ, true_and] at hOut
  rcases hOut with ⟨i, hi⟩
  cases hC : runSched (initSyncCfg x) σs i with
  | none => simp [hC] at hi
  | some v =>
    rw [hC, Finset.mem_singleton] at hi
    subst hi
    cases hRev : σs.reverse with
    | nil =>
      have hNil : σs = [] := List.reverse_eq_nil_iff.mp hRev
      subst hNil
      simp only [runSched_nil, initSyncCfg, Option.some.injEq] at hC
      subst hC
      simp only [badAlgoDecide, inputSet, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, rfl⟩
    | cons σLast revRest =>
      have hEq : σs = revRest.reverse ++ [σLast] := by
        simpa using congrArg List.reverse hRev
      let Cprev := runSched (initSyncCfg x) revRest.reverse
      have hStep : stepConfig Cprev σLast i = some v := by
        rwa [hEq, runSched_append, runSched_cons, runSched_nil] at hC
      cases hPrev : Cprev i with
      | none => simp [stepConfig, hPrev] at hStep
      | some si =>
        by_cases hσ : σLast i = Finset.univ
        · simp only [stepConfig, hPrev, hσ, ↓reduceIte, Option.some.injEq] at hStep
          subst hStep
          have hSub := adoptSet_runSched_subset (initSyncCfg x) revRest.reverse
          rw [adoptSet_initSyncCfg] at hSub
          change adoptSet Cprev ⊆ inputSet x at hSub
          rcases badAlgoDecide_mem_self_or_recv mStar i si (buildRecv Cprev σLast i) with
            hSelf | ⟨j, _, w, hGet, hEqW⟩
          · rw [hSelf]; apply hSub
            simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨i, by rw [hPrev]; exact Finset.mem_singleton_self _⟩
          · rw [hEqW]; apply hSub
            rw [getRecv_buildRecv] at hGet
            split_ifs at hGet
            · simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
              exact ⟨j, by rw [hGet]; exact Finset.mem_singleton_self _⟩
        · simp [stepConfig, hPrev, hσ] at hStep

/-- Helper extracting `self` and `buildRecv C σ i` from `stepConfig C σ i = some v`. -/
theorem stepConfig_some_eq_buildRecv {n : ℕ} {Val : Type}
    {C : SyncConfig n Val} {σ : OneRoundSched n} {i : Fin n} {si v : FullView n Val}
    (hCi : C i = some si) (hStep : stepConfig C σ i = some v) :
    v = .step si (buildRecv C σ i) := by
  by_cases hσ : σ i = Finset.univ
  · simp only [stepConfig, hCi, hσ, ↓reduceIte, Option.some.injEq] at hStep
    exact hStep.symm
  · simp [stepConfig, hCi, hσ] at hStep

private theorem seenCount_self_pos {n k : ℕ} (self : FullView n (Fin (k + 1))) (i : Fin n)
    (recv : List (Option (FullView n (Fin (k + 1))))) :
    1 ≤ seenCountOf self i recv self.adopt := by
  simp [seenCountOf]

/-- **Observation 4:** If active process `i` saw at most `k` distinct values during `σ`, then
`B(m*)` outputs `si.adopt`. -/
theorem badAlgo_obs4 {n t k : ℕ} (mStar : Fin (k + 1))
    {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n} {i : Fin n}
    {si vi' : FullView n (Fin (k + 1))}
    (hCi : C i = some si) (hStep : stepConfig C σ i = some vi')
    (hSeenLe : (seenValuesSet si i (buildRecv C σ i)).card ≤ k) :
    (badAlgo n t k mStar).decide i vi' = si.adopt := by
  rw [stepConfig_some_eq_buildRecv hCi hStep]
  dsimp only [badAlgo, badAlgoDecide]
  have hNotAll : seenValuesSet si i (buildRecv C σ i) ≠ Finset.univ := fun hUniv => by
    have := congrArg Finset.card hUniv
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hNot1 : ¬ BadAlgoCase1 si i (buildRecv C σ i) := fun h1 => by
    apply hNotAll
    ext m
    simp only [seenValuesSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hm : m = si.adopt
    · subst hm; exact seenCount_self_pos si i _
    · exact le_trans (h1.2.2 m hm) (Nat.le_add_right _ _)
  have hNot2 : ¬ BadAlgoCase2 mStar si i (buildRecv C σ i) := fun h2 => by
    apply hNotAll
    ext m
    simp [seenValuesSet, h2.2 m]
  simp [hNot1, hNot2]

/-- **Observation 5:** If active process `i` saw `si.adopt` at least twice during `σ`, then
`B(m*)` outputs `si.adopt`. -/
theorem badAlgo_obs5 {n t k : ℕ} (mStar : Fin (k + 1))
    {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n} {i : Fin n}
    {si vi' : FullView n (Fin (k + 1))}
    (hCi : C i = some si) (hStep : stepConfig C σ i = some vi')
    (hTwice : 2 ≤ seenCountOf si i (buildRecv C σ i) si.adopt) :
    (badAlgo n t k mStar).decide i vi' = si.adopt := by
  rw [stepConfig_some_eq_buildRecv hCi hStep]
  dsimp only [badAlgo, badAlgoDecide]
  have hNot1 : ¬ BadAlgoCase1 si i (buildRecv C σ i) := fun h1 => by
    have h0 := h1.2.1
    simp only [seenCountOf, ↓reduceIte] at hTwice
    omega
  have hNot2 : ¬ BadAlgoCase2 mStar si i (buildRecv C σ i) := fun h2 => by
    have h1 := h2.2 si.adopt
    omega
  simp [hNot1, hNot2]

/-- **Observation 6:** If active process `i` did not see `m` during `σ`, then `B(m*)` does not
output `m`. -/
theorem badAlgo_obs6 {n t k : ℕ} (mStar : Fin (k + 1))
    {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n} {i : Fin n}
    {si vi' : FullView n (Fin (k + 1))} {m : Fin (k + 1)}
    (hCi : C i = some si) (hStep : stepConfig C σ i = some vi')
    (hUnseen : seenCountOf si i (buildRecv C σ i) m = 0) :
    (badAlgo n t k mStar).decide i vi' ≠ m := by
  rw [stepConfig_some_eq_buildRecv hCi hStep]
  dsimp only [badAlgo, badAlgoDecide]
  have hmNe : si.adopt ≠ m := fun hEq => by
    have := seenCount_self_pos si i (buildRecv C σ i)
    rw [hEq, hUnseen] at this
    omega
  have hNot2 : ¬ BadAlgoCase2 mStar si i (buildRecv C σ i) := fun h2 => by
    have := h2.2 m; omega
  simp only [hNot2, ↓reduceIte]
  split_ifs with h1
  · intro hEq
    have hMem := Finset.min'_mem (twiceSeenValues si i (buildRecv C σ i))
      (twiceSeenValues_nonempty_of_count h1.1 h1.2.1)
    rw [hEq] at hMem
    simp only [twiceSeenValues, Finset.mem_filter, Finset.mem_univ, true_and] at hMem
    omega
  · exact hmNe

/-- **Lemma 7:** If process `i` saw `m` at most once, saw every other value at least once, and
received at least `k + 1` messages during `σ`, then `B(m*)` does not output `m`. -/
theorem badAlgo_lemma7 {n t k : ℕ} (mStar : Fin (k + 1))
    {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n} {i : Fin n}
    {si vi' : FullView n (Fin (k + 1))} {m : Fin (k + 1)}
    (hCi : C i = some si) (hStep : stepConfig C σ i = some vi')
    (hmLe1 : seenCountOf si i (buildRecv C σ i) m ≤ 1)
    (hOthers : ∀ m' : Fin (k + 1), m' ≠ m → 1 ≤ seenCountOf si i (buildRecv C σ i) m')
    (hMsg : k + 1 ≤ recvMsgCount i (buildRecv C σ i)) :
    (badAlgo n t k mStar).decide i vi' ≠ m := by
  rw [stepConfig_some_eq_buildRecv hCi hStep]
  dsimp only [badAlgo, badAlgoDecide]
  have hNot2 : ¬ BadAlgoCase2 mStar si i (buildRecv C σ i) := fun h2 => by
    have hk := badAlgo_case2_recvMsgCount h2; omega
  simp only [hNot2, ↓reduceIte]
  split_ifs with h1
  · intro hEq
    have hMem := Finset.min'_mem (twiceSeenValues si i (buildRecv C σ i))
      (twiceSeenValues_nonempty_of_count h1.1 h1.2.1)
    rw [hEq] at hMem
    simp only [twiceSeenValues, Finset.mem_filter, Finset.mem_univ, true_and] at hMem
    omega
  · intro hSelf
    apply h1
    refine ⟨hMsg, ?_, fun m' hm' => ?_⟩
    · rw [hSelf]; simp only [seenCountOf, hSelf, ↓reduceIte] at hmLe1; omega
    · have h1' := hOthers m' (hSelf ▸ hm')
      simp only [seenCountOf, hm'.symm, ↓reduceIte, Nat.add_zero] at h1'
      exact h1'

/-! ## Section 2: Appendix A Violation Execution (`k ≥ 2`, `t ≥ 2`, `n = k * (t + 1) + 1`) -/

private theorem adoptList_mem_local {n k : ℕ} (b : Fin (k + 1))
    (xs : List (Option (FullView n (Fin (k + 1))))) :
    adoptList b xs = b ∨ ∃ v, some v ∈ xs ∧ adoptList b xs = v.adopt := by
  induction xs generalizing b with
  | nil => exact .inl rfl
  | cons x xs ih =>
    cases x with
    | none =>
      rcases ih b with h | ⟨v, hv, heq⟩
      · exact .inl h
      · exact .inr ⟨v, by simp [hv], heq⟩
    | some w =>
      rcases ih (min b w.adopt) with h | ⟨v, hv, heq⟩
      · rw [adoptList, h]
        rcases le_total b w.adopt with hbw | hwb
        · exact .inl (min_eq_left hbw)
        · exact .inr ⟨w, by simp, min_eq_right hwb⟩
      · exact .inr ⟨v, by simp [hv], heq⟩

private theorem adopt_stepConfig_mem_src_local {n k : ℕ}
    {C : SyncConfig n (Fin (k + 1))} {σ : OneRoundSched n} {i : Fin n}
    {vi vi' : FullView n (Fin (k + 1))}
    (hCi : C i = some vi) (hStep : stepConfig C σ i = some vi') :
    vi'.adopt = vi.adopt ∨
      ∃ j vj, C j = some vj ∧ i ∈ σ j ∧ vj.adopt = vi'.adopt := by
  by_cases hσ : σ i = Finset.univ
  · simp only [stepConfig, hCi, hσ, ↓reduceIte, Option.some.injEq] at hStep
    subst hStep
    rcases adoptList_mem_local vi.adopt (buildRecv C σ i) with hbase | ⟨w, hw, heq⟩
    · exact .inl hbase
    · simp only [buildRecv, List.mem_map, List.mem_finRange] at hw
      rcases hw with ⟨j, _, hj⟩
      by_cases hrecv : j ≠ i ∧ i ∈ σ j
      · simp only [hrecv.1, hrecv.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hj
        exact .inr ⟨j, w, hj, hrecv.2, heq.symm⟩
      · simp only [hrecv, ↓reduceIte] at hj
        cases hj
  · simp [stepConfig, hCi, hσ] at hStep

private def BadAlgoCeInv (t k r : ℕ)
    (C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1))) : Prop :=
  ∀ i : Fin (k * (t + 1) + 1),
    (i.val ≤ k * (t - r) →
      ∃ v, C i = some v ∧ v.adopt = ⟨k, Nat.lt_succ_self k⟩) ∧
    (∀ h : k * (t - r) < i.val ∧ i.val ≤ k * (t + 1 - r),
      ∃ v, C i = some v ∧ v.adopt = ⟨k * (t + 1 - r) - i.val, by
        have h1 : k * (t - r) < i.val := h.1
        have h2 : i.val ≤ k * (t + 1 - r) := h.2
        have hle : k * (t + 1 - r) ≤ k * (t - r) + k := by
          calc k * (t + 1 - r) ≤ k * ((t - r) + 1) := Nat.mul_le_mul_left k (by omega)
            _ = k * (t - r) + k := by rw [mul_add, mul_one]
        omega⟩) ∧
    (k * (t + 1 - r) < i.val → C i = none)

private theorem badAlgoCe_step {t k r : ℕ} (hk : 1 ≤ k) (hr : r + 1 ≤ t)
    {C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1))} (hC : BadAlgoCeInv t k r C) :
    let σ := floodMinCeRound t k r
    σ.Applicable C ∧ (σ.crashesIn C).card ≤ k ∧ BadAlgoCeInv t k (r + 1) (stepConfig C σ) := by
  let n := k * (t + 1) + 1
  let σ := floodMinCeRound t k r
  have hSub1 : k * (t - (r + 1)) + k = k * (t - r) := by
    have : t - r = t - (r + 1) + 1 := by omega
    rw [this, mul_add, mul_one]
  have hSub2 : k * (t + 1 - (r + 1)) = k * (t - r) := by
    have : t + 1 - (r + 1) = t - r := by omega
    rw [this]
  have hSub3 : k * (t - r) + k = k * (t + 1 - r) := by
    have : t + 1 - r = t - r + 1 := by omega
    rw [this, mul_add, mul_one]
  have hLeN : k * (t + 1 - r) ≤ k * (t + 1) := Nat.mul_le_mul_left k (by omega)
  have hApp : σ.Applicable C := fun i => by
    constructor
    · intro hi
      by_cases h1 : i.val ≤ k * (t - r)
      · simp [σ, floodMinCeRound, h1]
      · by_cases h2 : i.val ≤ k * (t + 1 - r)
        · simp [σ, floodMinCeRound, h1, h2]
        · have hc := (hC i).2.2 (by omega); simp [hc] at hi
    · intro hi
      have hc1 : ¬ (i.val ≤ k * (t - r)) := fun hle => by
        rcases (hC i).1 hle with ⟨v, hv, _⟩; simp [hv] at hi
      have hc2 : ¬ (i.val ≤ k * (t + 1 - r)) := fun hle => by
        rcases (hC i).2.1 ⟨by omega, hle⟩ with ⟨v, hv, _⟩; simp [hv] at hi
      simp [σ, floodMinCeRound, hc1, hc2]
  have hCrashSub : σ.crashesIn C ⊆ Finset.univ.filter
      fun i : Fin n => k * (t - r) < i.val ∧ i.val ≤ k * (t + 1 - r) := by
    intro i hi
    simp only [OneRoundSched.crashesIn, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨his, hne⟩
    have h1 : ¬ (i.val ≤ k * (t - r)) := fun hle => hne (by simp [σ, floodMinCeRound, hle])
    have h2 : i.val ≤ k * (t + 1 - r) := by
      by_contra hgt; have hc := (hC i).2.2 (by omega); simp [hc] at his
    exact ⟨by omega, h2⟩
  have hCrashCard : (σ.crashesIn C).card ≤ k := by
    apply le_trans (Finset.card_le_card hCrashSub)
    let f : Fin k → Fin n := fun j => ⟨k * (t - r) + 1 + j.val, by omega⟩
    have hSubImg : (Finset.univ.filter fun i : Fin n =>
        k * (t - r) < i.val ∧ i.val ≤ k * (t + 1 - r)) ⊆ Finset.univ.image f := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hi ⊢
      exact ⟨⟨i.val - (k * (t - r) + 1), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    exact le_trans (Finset.card_le_card hSubImg) (le_trans Finset.card_image_le (by simp))
  refine ⟨hApp, hCrashCard, fun i => ⟨fun hi => ?_, fun ⟨h1, h2⟩ => ?_, fun hi => ?_⟩⟩
  · have hi' : i.val ≤ k * (t - r) := by omega
    rcases (hC i).1 hi' with ⟨vi, hCi, hAd⟩
    have hσi : σ i = Finset.univ := by simp [σ, floodMinCeRound, hi']
    have hStep : stepConfig C σ i = some (.step vi (buildRecv C σ i)) := by
      simp [stepConfig, hCi, hσi]
    refine ⟨_, hStep, le_antisymm (le_trans (adopt_stepConfig_le_self hCi hStep) (by simp [hAd])) ?_⟩
    by_contra hlt
    have hlt' : (FullView.step vi (buildRecv C σ i)).adopt < ⟨k, Nat.lt_succ_self k⟩ :=
      not_le.mp hlt
    rcases adopt_stepConfig_mem_src_local hCi hStep with hself | ⟨j, vj, hCj, hjSend, hjAd⟩
    · rw [hself, hAd] at hlt'; exact Nat.lt_irrefl k hlt'
    · by_cases hj1 : j.val ≤ k * (t - r)
      · rcases (hC j).1 hj1 with ⟨vj', hCj', hAdj'⟩
        rw [hCj] at hCj'; injection hCj' with heq; subst heq
        rw [← hjAd, hAdj'] at hlt'; exact Nat.lt_irrefl k hlt'
      · by_cases hj2 : j.val ≤ k * (t + 1 - r)
        · have hσj : σ j = {j, ⟨j.val - k, by omega⟩} := by simp [σ, floodMinCeRound, hj1, hj2]
          rw [hσj, Finset.mem_insert, Finset.mem_singleton] at hjSend
          rcases hjSend with hEq | him
          · rcases (hC j).2.1 ⟨by omega, hj2⟩ with ⟨vj', hCj', hAdj'⟩
            rw [hCj] at hCj'; injection hCj' with heq; subst heq
            rw [← hjAd, hAdj'] at hlt'; simp only [Fin.lt_def] at hlt'
            have hval := congrArg Fin.val hEq; omega
          · have hval := congrArg Fin.val him; dsimp at hval; omega
        · have hc := (hC j).2.2 (by omega); simp [hc] at hCj
  · have hi' : i.val ≤ k * (t - r) := by omega
    rcases (hC i).1 hi' with ⟨vi, hCi, hAd⟩
    have hσi : σ i = Finset.univ := by simp [σ, floodMinCeRound, hi']
    have hStep : stepConfig C σ i = some (.step vi (buildRecv C σ i)) := by
      simp [stepConfig, hCi, hσi]
    let src : Fin n := ⟨i.val + k, by omega⟩
    have hsrc1 : ¬ (src.val ≤ k * (t - r)) := by dsimp [src]; omega
    have hsrc2 : src.val ≤ k * (t + 1 - r) := by dsimp [src]; omega
    rcases (hC src).2.1 ⟨by dsimp [src]; omega, hsrc2⟩ with ⟨vsrc, hCsrc, hAdSrc⟩
    have hSendSrc : i ∈ σ src := by
      simp only [σ, floodMinCeRound, hsrc1, hsrc2, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton]
      right; exact Fin.ext (by dsimp [src]; omega)
    have hle : (FullView.step vi (buildRecv C σ i)).adopt ≤
        ⟨k * (t + 1 - (r + 1)) - i.val, by omega⟩ := by
      have h1' := adopt_stepConfig_le_sender hCi hCsrc hStep hSendSrc
      rw [hAdSrc] at h1'; exact le_trans h1' (Fin.le_def.mpr (by dsimp [src]; omega))
    refine ⟨_, hStep, le_antisymm hle ?_⟩
    by_contra hlt
    have hlt' : (FullView.step vi (buildRecv C σ i)).adopt <
        ⟨k * (t + 1 - (r + 1)) - i.val, by omega⟩ := not_le.mp hlt
    rcases adopt_stepConfig_mem_src_local hCi hStep with hself | ⟨j, vj, hCj, hjSend, hjAd⟩
    · rw [hself, hAd] at hlt'; simp only [Fin.lt_def] at hlt'; omega
    · by_cases hj1 : j.val ≤ k * (t - r)
      · rcases (hC j).1 hj1 with ⟨vj', hCj', hAdj'⟩
        rw [hCj] at hCj'; injection hCj' with heq; subst heq
        rw [← hjAd, hAdj'] at hlt'; simp only [Fin.lt_def] at hlt'; omega
      · by_cases hj2 : j.val ≤ k * (t + 1 - r)
        · have hσj : σ j = {j, ⟨j.val - k, by omega⟩} := by simp [σ, floodMinCeRound, hj1, hj2]
          rw [hσj, Finset.mem_insert, Finset.mem_singleton] at hjSend
          rcases (hC j).2.1 ⟨by omega, hj2⟩ with ⟨vj', hCj', hAdj'⟩
          rw [hCj] at hCj'; injection hCj' with heq; subst heq
          rcases hjSend with rfl | him
          · rw [← hjAd, hAdj'] at hlt'; simp only [Fin.lt_def] at hlt'; omega
          · have hval := congrArg Fin.val him; dsimp at hval
            rw [← hjAd, hAdj'] at hlt'; simp only [Fin.lt_def] at hlt'; omega
        · have hc := (hC j).2.2 (by omega); simp [hc] at hCj
  · by_cases hiPre : k * (t + 1 - r) < i.val
    · exact stepConfig_none ((hC i).2.2 hiPre)
    · have hi1 : ¬ (i.val ≤ k * (t - r)) := by omega
      have hi2 : i.val ≤ k * (t + 1 - r) := by omega
      have hne : σ i ≠ Finset.univ := by
        simp only [σ, floodMinCeRound, hi1, hi2, ↓reduceIte]
        intro hUniv
        have hZero : (⟨0, Nat.succ_pos _⟩ : Fin n) ∈
            ({i, ⟨i.val - k, by omega⟩} : Finset (Fin n)) := hUniv ▸ Finset.mem_univ _
        rw [Finset.mem_insert, Finset.mem_singleton] at hZero
        rcases hZero with hZ | hZ <;> (have := congrArg Fin.val hZ; dsimp at this; omega)
      cases hCi : C i with
      | none => simp [stepConfig, hCi]
      | some _ =>
        simp only [stepConfig, hCi]
        split_ifs with hU
        · exact absurd hU hne
        · rfl

private theorem badAlgoCe_prefix_inv {t k : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t) :
    let pref := (List.range (t - 2)).map (floodMinCeRound t k)
    ValidSched (initSyncCfg (floodMinCeInit t k)) k pref ∧
    BadAlgoCeInv t k (t - 2) (runSched (initSyncCfg (floodMinCeInit t k)) pref) := by
  have hGen : ∀ (r : ℕ), r ≤ t - 2 →
      ValidSched (initSyncCfg (floodMinCeInit t k)) k ((List.range r).map (floodMinCeRound t k)) ∧
      BadAlgoCeInv t k r (runSched (initSyncCfg (floodMinCeInit t k))
        ((List.range r).map (floodMinCeRound t k))) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨trivial, fun i => ?_⟩
      simp only [List.range_zero, List.map_nil, runSched_nil, Nat.sub_zero]
      have hmul : k * (t + 1) = k * t + k := by ring
      have := i.isLt
      refine ⟨fun hi => ⟨.init (floodMinCeInit t k i), rfl,
          by simp [floodMinCeInit, hi, FullView.adopt]⟩,
        fun ⟨h1, _⟩ => ⟨.init (floodMinCeInit t k i), rfl,
          by simp [floodMinCeInit, show ¬ (i.val ≤ k * t) from by omega, FullView.adopt]⟩,
        fun h => by omega⟩
    | succ r ih =>
      rcases ih (Nat.le_of_succ_le hr) with ⟨hValPre, hInvPre⟩
      rw [List.range_succ, List.map_append, List.map_singleton, validSched_append, runSched_append]
      rcases badAlgoCe_step hk (by omega : r + 1 ≤ t) hInvPre with ⟨hApp, hCrash, hInvNext⟩
      exact ⟨⟨hValPre, hApp, hCrash, trivial⟩, hInvNext⟩
  exact hGen (t - 2) le_rfl

/-- Appendix A round-`(t - 1)` one-round schedule `σ'_{t-1}` for `B(m*)`. -/
def badAlgoCeRoundTm1 (t k : ℕ) (mStar : Fin (k + 1)) :
    OneRoundSched (k * (t + 1) + 1) :=
  fun i =>
    if i.val ≤ 2 * k then
      Finset.univ
    else if i.val ≤ 3 * k then
      if mStar.val ≠ k ∧ i.val = 3 * k - mStar.val then
        {i, ⟨i.val - k, by have := i.isLt; omega⟩, ⟨0, Nat.succ_pos _⟩}
      else
        {i, ⟨i.val - k, by have := i.isLt; omega⟩}
    else
      ∅

/-- Appendix A round-`t` one-round schedule `σ'_t` for `B(m*)` (`2 ≤ t`). -/
def badAlgoCeRoundT (t k : ℕ) (ht : 2 ≤ t) (mStar : Fin (k + 1)) :
    OneRoundSched (k * (t + 1) + 1) :=
  fun i =>
    if i.val = 0 then
      {i, ⟨2 * k - mStar.val, by
        have hm := Nat.mul_le_mul_left k (show 2 ≤ t + 1 by omega)
        have := mStar.isLt; omega⟩}
    else if i.val < k then
      {i}
    else if i.val ≤ 2 * k then
      Finset.univ
    else
      ∅

/-- Complete Appendix A `t`-round adversarial schedule for `B(m*)` (`2 ≤ t`, `n = k * (t + 1) + 1`). -/
def badAlgoCeSched (t k : ℕ) (ht : 2 ≤ t) (mStar : Fin (k + 1)) :
    List (OneRoundSched (k * (t + 1) + 1)) :=
  (List.range (t - 2)).map (floodMinCeRound t k) ++
    [badAlgoCeRoundTm1 t k mStar, badAlgoCeRoundT t k ht mStar]

private def BadAlgoCeTm1Inv (t k : ℕ) (mStar : Fin (k + 1))
    (C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1))) : Prop :=
  (∃ v0, C ⟨0, Nat.succ_pos _⟩ = some v0 ∧ v0.adopt = mStar) ∧
  ∀ i : Fin (k * (t + 1) + 1),
    (1 ≤ i.val → i.val ≤ k → ∃ v, C i = some v ∧ v.adopt = ⟨k, Nat.lt_succ_self k⟩) ∧
    (∀ (_ : k < i.val) (_ : i.val ≤ 2 * k), ∃ v, C i = some v ∧ v.adopt = ⟨2 * k - i.val, by omega⟩) ∧
    (2 * k < i.val → C i = none)

private theorem badAlgoCe_tm1_step {t k : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (mStar : Fin (k + 1))
    {C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1))} (hC : BadAlgoCeInv t k (t - 2) C) :
    let σ := badAlgoCeRoundTm1 t k mStar
    σ.Applicable C ∧ (σ.crashesIn C).card ≤ k ∧ BadAlgoCeTm1Inv t k mStar (stepConfig C σ) := by
  let n := k * (t + 1) + 1
  let σ := badAlgoCeRoundTm1 t k mStar
  have hkt1 : k * (t - (t - 2)) = 2 * k := by
    have : t - (t - 2) = 2 := by omega
    rw [this, mul_comm]
  have hkt2 : k * (t + 1 - (t - 2)) = 3 * k := by
    have : t + 1 - (t - 2) = 3 := by omega
    rw [this, mul_comm]
  have h3kN : 3 * k ≤ k * (t + 1) := by
    calc 3 * k = k * 3 := by ring
      _ ≤ k * (t + 1) := Nat.mul_le_mul_left k (by omega)
  have h7N : 7 ≤ n := by
    have := Nat.mul_le_mul_left k (show 3 ≤ t + 1 by omega)
    dsimp [n]; omega
  have hNe3 : ∀ a b c : Fin n, ({a, b, c} : Finset (Fin n)) ≠ Finset.univ := fun a b c h => by
    have hc := congrArg Finset.card h
    have hLe : ({a, b, c} : Finset (Fin n)).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
        (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
    rw [Finset.card_univ, Fintype.card_fin] at hc; omega
  have hNe2 : ∀ a b : Fin n, ({a, b} : Finset (Fin n)) ≠ Finset.univ := fun a b h => by
    have hc := congrArg Finset.card h
    have hLe : ({a, b} : Finset (Fin n)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    rw [Finset.card_univ, Fintype.card_fin] at hc; omega
  have hC1 : ∀ i : Fin n, i.val ≤ 2 * k →
      ∃ v, C i = some v ∧ v.adopt = ⟨k, Nat.lt_succ_self k⟩ := fun i hi =>
    (hC i).1 (by rw [hkt1]; exact hi)
  have hC2 : ∀ (i : Fin n) (_ : 2 * k < i.val) (_ : i.val ≤ 3 * k),
      ∃ v, C i = some v ∧ v.adopt = ⟨3 * k - i.val, by omega⟩ := fun i h1 h2 => by
    rcases (hC i).2.1 ⟨by rw [hkt1]; exact h1, by rw [hkt2]; exact h2⟩ with ⟨v, hv, had⟩
    exact ⟨v, hv, by rw [had]; exact Fin.ext (by simp [hkt2])⟩
  have hC3 : ∀ i : Fin n, 3 * k < i.val → C i = none := fun i hi =>
    (hC i).2.2 (by rw [hkt2]; exact hi)
  have hApp : σ.Applicable C := fun i => by
    constructor
    · intro hi
      by_cases h1 : i.val ≤ 2 * k
      · simp [σ, badAlgoCeRoundTm1, h1]
      · by_cases h2 : i.val ≤ 3 * k
        · dsimp [σ, badAlgoCeRoundTm1]; simp only [h1, h2, ↓reduceIte]
          split_ifs <;> simp
        · rw [hC3 i (by omega)] at hi; simp at hi
    · intro hi
      have h1 : ¬ (i.val ≤ 2 * k) := fun h => by rcases hC1 i h with ⟨v, hv, _⟩; simp [hv] at hi
      have h2 : ¬ (i.val ≤ 3 * k) := fun h => by
        rcases hC2 i (by omega) h with ⟨v, hv, _⟩; simp [hv] at hi
      simp [σ, badAlgoCeRoundTm1, h1, h2]
  have hCrashSub : σ.crashesIn C ⊆
      Finset.univ.filter fun i : Fin n => 2 * k < i.val ∧ i.val ≤ 3 * k := by
    intro i hi
    simp only [OneRoundSched.crashesIn, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨his, hne⟩
    have h1 : ¬ (i.val ≤ 2 * k) := fun h => hne (by simp [σ, badAlgoCeRoundTm1, h])
    have h2 : i.val ≤ 3 * k := by by_contra hgt; rw [hC3 i (by omega)] at his; simp at his
    exact ⟨by omega, h2⟩
  have hCrashCard : (σ.crashesIn C).card ≤ k := by
    apply le_trans (Finset.card_le_card hCrashSub)
    let f : Fin k → Fin n := fun j => ⟨2 * k + 1 + j.val, by omega⟩
    have hImg : (Finset.univ.filter fun i : Fin n => 2 * k < i.val ∧ i.val ≤ 3 * k) ⊆
        Finset.univ.image f := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hi ⊢
      exact ⟨⟨i.val - (2 * k + 1), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    exact le_trans (Finset.card_le_card hImg) (le_trans Finset.card_image_le (by simp))
  refine ⟨hApp, hCrashCard, ?_, fun i => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun hi => ?_⟩⟩
  · let i0 : Fin n := ⟨0, Nat.succ_pos _⟩
    rcases hC1 i0 (by simp [i0]) with ⟨v0, hC0, hAd0⟩
    have hσ0 : σ i0 = Finset.univ := by simp [σ, badAlgoCeRoundTm1, i0]
    have hStep0 : stepConfig C σ i0 = some (.step v0 (buildRecv C σ i0)) := by
      simp [stepConfig, hC0, hσ0]
    have hLe : (FullView.step v0 (buildRecv C σ i0)).adopt ≤ mStar := by
      by_cases hmk : mStar.val = k
      · exact le_trans (adopt_stepConfig_le_self hC0 hStep0)
          (Fin.le_def.mpr (by simp [hAd0, hmk]))
      · let j0 : Fin n := ⟨3 * k - mStar.val, by have := mStar.isLt; omega⟩
        rcases hC2 j0 (by dsimp [j0]; omega) (by dsimp [j0]; omega) with ⟨vj0, hCj0, hAdj0⟩
        have hjSend : i0 ∈ σ j0 := by
          dsimp [σ, badAlgoCeRoundTm1]
          split_ifs with ha hb hc
          · exact Finset.mem_univ _
          · simp [i0]
          · exfalso; dsimp [j0] at ha hc; omega
          · exfalso; dsimp [j0] at ha hb; omega
        have h1' := adopt_stepConfig_le_sender hC0 hCj0 hStep0 hjSend
        exact le_trans h1' (Fin.le_def.mpr (by simp [hAdj0, j0]; omega))
    have hGe : mStar ≤ (FullView.step v0 (buildRecv C σ i0)).adopt := by
      by_contra hlt
      have hlt' : (FullView.step v0 (buildRecv C σ i0)).adopt < mStar := not_le.mp hlt
      rcases adopt_stepConfig_mem_src_local hC0 hStep0 with hself | ⟨j, vj, hCj, hjSend, hjAd⟩
      · rw [hself, hAd0] at hlt'; exact absurd hlt' (not_lt.mpr (Fin.is_le mStar))
      · by_cases hj1 : j.val ≤ 2 * k
        · rcases hC1 j hj1 with ⟨vj', hCj', hAdj'⟩
          rw [hCj] at hCj'; injection hCj' with heq; subst heq
          rw [← hjAd, hAdj'] at hlt'
          exact absurd hlt' (not_lt.mpr (Fin.is_le mStar))
        · by_cases hj2 : j.val ≤ 3 * k
          · rcases hC2 j (by omega) hj2 with ⟨vj', hCj', hAdj'⟩
            rw [hCj] at hCj'; injection hCj' with heq; subst heq
            dsimp [σ, badAlgoCeRoundTm1] at hjSend
            split_ifs at hjSend
            · contradiction
            · rw [← hjAd, hAdj'] at hlt'; simp only [Fin.lt_def] at hlt'; omega
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hjSend
              rcases hjSend with rfl | hEq
              · dsimp [i0] at *; omega
              · have := congrArg Fin.val hEq; simp [i0] at this; omega
          · rw [hC3 j (by omega)] at hCj; cases hCj
    exact ⟨_, hStep0, le_antisymm hLe hGe⟩
  · rcases hC1 i (by omega) with ⟨vi, hCi, hAd⟩
    have hσi : σ i = Finset.univ := by simp [σ, badAlgoCeRoundTm1, show i.val ≤ 2 * k by omega]
    have hStep : stepConfig C σ i = some (.step vi (buildRecv C σ i)) := by
      simp [stepConfig, hCi, hσi]
    refine ⟨_, hStep, le_antisymm (le_trans (adopt_stepConfig_le_self hCi hStep) (by simp [hAd])) ?_⟩
    by_contra hlt
    have hlt' : (FullView.step vi (buildRecv C σ i)).adopt < ⟨k, Nat.lt_succ_self k⟩ :=
      not_le.mp hlt
    rcases adopt_stepConfig_mem_src_local hCi hStep with hself | ⟨j, vj, hCj, hjSend, hjAd⟩
    · rw [hself, hAd] at hlt'; exact Nat.lt_irrefl k hlt'
    · by_cases hj1 : j.val ≤ 2 * k
      · rcases hC1 j hj1 with ⟨vj', hCj', hAdj'⟩
        rw [hCj] at hCj'; injection hCj' with heq; subst heq
        rw [← hjAd, hAdj'] at hlt'; exact Nat.lt_irrefl k hlt'
      · by_cases hj2 : j.val ≤ 3 * k
        · dsimp [σ, badAlgoCeRoundTm1] at hjSend
          simp only [hj1, hj2, ↓reduceIte] at hjSend
          split_ifs at hjSend with hCond
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hjSend
            rcases hjSend with rfl | hEq | hEq
            · omega
            · have := congrArg Fin.val hEq; dsimp at this; omega
            · have := congrArg Fin.val hEq; dsimp at this; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hjSend
            rcases hjSend with rfl | hEq
            · omega
            · have := congrArg Fin.val hEq; simp at this; omega
        · rw [hC3 j (by omega)] at hCj; cases hCj
  · rcases hC1 i h2 with ⟨vi, hCi, hAd⟩
    have hσi : σ i = Finset.univ := by simp [σ, badAlgoCeRoundTm1, h2]
    have hStep : stepConfig C σ i = some (.step vi (buildRecv C σ i)) := by
      simp [stepConfig, hCi, hσi]
    let src : Fin n := ⟨i.val + k, by omega⟩
    rcases hC2 src (by dsimp [src]; omega) (by dsimp [src]; omega) with ⟨vsrc, hCsrc, hAdSrc⟩
    have hjSend : i ∈ σ src := by
      dsimp [σ, badAlgoCeRoundTm1]
      have hs1 : ¬ (src.val ≤ 2 * k) := by dsimp [src]; omega
      have hs2 : src.val ≤ 3 * k := by dsimp [src]; omega
      simp only [hs1, hs2, ↓reduceIte]
      split_ifs
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        right; left; exact Fin.ext (by dsimp [src]; omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        right; exact Fin.ext (by dsimp [src]; omega)
    have hLe : (FullView.step vi (buildRecv C σ i)).adopt ≤ ⟨2 * k - i.val, by omega⟩ := by
      have h1' := adopt_stepConfig_le_sender hCi hCsrc hStep hjSend
      exact le_trans h1' (Fin.le_def.mpr (by simp [hAdSrc, src]; omega))
    refine ⟨_, hStep, le_antisymm hLe ?_⟩
    by_contra hlt
    have hlt' : (FullView.step vi (buildRecv C σ i)).adopt < ⟨2 * k - i.val, by omega⟩ :=
      not_le.mp hlt
    rcases adopt_stepConfig_mem_src_local hCi hStep with hself | ⟨j, vj, hCj, hjSend', hjAd⟩
    · rw [hself, hAd] at hlt'; simp only [Fin.lt_def] at hlt'; omega
    · by_cases hj1 : j.val ≤ 2 * k
      · rcases hC1 j hj1 with ⟨vj', hCj', hAdj'⟩
        rw [hCj] at hCj'; injection hCj' with heq; subst heq
        rw [← hjAd, hAdj'] at hlt'; simp only [Fin.lt_def] at hlt'; omega
      · by_cases hj2 : j.val ≤ 3 * k
        · rcases hC2 j (by omega) hj2 with ⟨vj', hCj', hAdj'⟩
          rw [hCj] at hCj'; injection hCj' with heq; subst heq
          dsimp [σ, badAlgoCeRoundTm1] at hjSend'
          simp only [hj1, hj2, ↓reduceIte] at hjSend'
          rw [← hjAd, hAdj'] at hlt'; simp only [Fin.lt_def] at hlt'
          split_ifs at hjSend'
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hjSend'
            rcases hjSend' with rfl | hEq | hEq
            · omega
            · have := congrArg Fin.val hEq; dsimp at this; omega
            · have := congrArg Fin.val hEq; dsimp at this; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hjSend'
            rcases hjSend' with rfl | hEq
            · omega
            · have := congrArg Fin.val hEq; simp at this; omega
        · rw [hC3 j (by omega)] at hCj; cases hCj
  · by_cases hi3 : 3 * k < i.val
    · exact stepConfig_none (hC3 i hi3)
    · have hi1 : ¬ (i.val ≤ 2 * k) := by omega
      have hi2 : i.val ≤ 3 * k := by omega
      have hne : σ i ≠ Finset.univ := by
        dsimp [σ, badAlgoCeRoundTm1]
        simp only [hi1, hi2, ↓reduceIte]
        split_ifs
        · exact hNe3 _ _ _
        · exact hNe2 _ _
      cases hCi : C i with
      | none => simp [stepConfig, hCi]
      | some _ =>
        simp only [stepConfig, hCi]
        split_ifs with hU
        · exact absurd hU hne
        · rfl

private theorem badAlgoCe_t_step {t k : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (mStar : Fin (k + 1))
    {C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1))} (hC : BadAlgoCeTm1Inv t k mStar C) :
    let n := k * (t + 1) + 1
    let σ := badAlgoCeRoundT t k ht mStar
    σ.Applicable C ∧ (σ.crashesIn C).card ≤ k ∧
    ∀ m : Fin (k + 1), ∃ i v, stepConfig C σ i = some v ∧ (badAlgo n t k mStar).decide i v = m := by
  let n := k * (t + 1) + 1
  let σ := badAlgoCeRoundT t k ht mStar
  have h7N : 7 ≤ n := by
    have := Nat.mul_le_mul_left k (show 3 ≤ t + 1 by omega)
    dsimp [n]; omega
  have hNe2 : ∀ a b : Fin n, ({a, b} : Finset (Fin n)) ≠ Finset.univ := fun a b h => by
    have hc := congrArg Finset.card h
    have hLe : ({a, b} : Finset (Fin n)).card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
    rw [Finset.card_univ, Fintype.card_fin] at hc; omega
  have hNe1 : ∀ a : Fin n, ({a} : Finset (Fin n)) ≠ Finset.univ := fun a h => by
    have hc := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc; omega
  have hC_geK : ∀ (j : Fin n) (_ : k ≤ j.val) (_ : j.val ≤ 2 * k),
      ∃ vj, C j = some vj ∧ vj.adopt = ⟨2 * k - j.val, by omega⟩ := fun j hj1 hj2 => by
    by_cases hjk : j.val = k
    · rcases (hC.2 j).1 (by omega) (by omega) with ⟨vj, hCj, hAdj⟩
      exact ⟨vj, hCj, hAdj.trans (Fin.ext (by simp [hjk]; omega))⟩
    · exact (hC.2 j).2.1 (by omega) hj2
  have hApp : σ.Applicable C := fun i => by
    constructor
    · intro hi
      by_cases h0 : i.val = 0
      · simp [σ, badAlgoCeRoundT, h0]
      · by_cases hk1 : i.val < k
        · simp [σ, badAlgoCeRoundT, h0, hk1]
        · by_cases hk2 : i.val ≤ 2 * k
          · simp [σ, badAlgoCeRoundT, h0, hk1, hk2]
          · rw [(hC.2 i).2.2 (by omega)] at hi; simp at hi
    · intro hi
      have h0 : i.val ≠ 0 := fun h => by
        rcases hC.1 with ⟨v0, hC0, _⟩
        have hEq0 : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext h
        rw [hEq0, hC0] at hi; simp at hi
      have hk1 : ¬ (i.val < k) := fun h => by
        rcases (hC.2 i).1 (by omega) (by omega) with ⟨v, hv, _⟩; simp [hv] at hi
      have hk2 : ¬ (i.val ≤ 2 * k) := fun h => by
        rcases hC_geK i (by omega) h with ⟨v, hv, _⟩; simp [hv] at hi
      simp [σ, badAlgoCeRoundT, h0, hk1, hk2]
  have hCrashSub : σ.crashesIn C ⊆ Finset.univ.filter fun i : Fin n => i.val < k := by
    intro i hi
    simp only [OneRoundSched.crashesIn, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨his, hne⟩
    by_contra hGe
    by_cases h2 : i.val ≤ 2 * k
    · have h0 : i.val ≠ 0 := by omega
      have h1 : ¬ (i.val < k) := by omega
      exact hne (by simp [σ, badAlgoCeRoundT, h0, h1, h2])
    · rw [(hC.2 i).2.2 (by omega)] at his; simp at his
  have hCrashCard : (σ.crashesIn C).card ≤ k := by
    apply le_trans (Finset.card_le_card hCrashSub)
    have hMul : k ≤ k * (t + 1) := Nat.le_mul_of_pos_right k (by omega)
    let f : Fin k → Fin n := fun j => ⟨j.val, by have := j.isLt; dsimp [n]; omega⟩
    have hImg : (Finset.univ.filter fun i : Fin n => i.val < k) ⊆ Finset.univ.image f := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hi ⊢
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    exact le_trans (Finset.card_le_card hImg) (le_trans Finset.card_image_le (by simp))
  refine ⟨hApp, hCrashCard, fun m => ?_⟩
  have h2kmLt : 2 * k - m.val < n := by
    have := Nat.mul_le_mul_left k (show 2 ≤ t + 1 by omega)
    dsimp [n]; omega
  let i : Fin n := ⟨2 * k - m.val, h2kmLt⟩
  have hiGe : k ≤ i.val := by dsimp [i]; have := m.isLt; omega
  have hiLe : i.val ≤ 2 * k := by dsimp [i]; omega
  rcases hC_geK i hiGe hiLe with ⟨si, hCi, hAdSi⟩
  have hAdEqM : si.adopt = m := hAdSi.trans (Fin.ext (by dsimp [i]; have := m.isLt; omega))
  have hσi : σ i = Finset.univ := by
    have hi0 : i.val ≠ 0 := by omega
    have hiK : ¬ (i.val < k) := by omega
    dsimp [σ, badAlgoCeRoundT]
    simp only [hi0, hiK, hiLe, ↓reduceIte]
  have hStep : stepConfig C σ i = some (.step si (buildRecv C σ i)) := by
    simp [stepConfig, hCi, hσi]
  refine ⟨i, .step si (buildRecv C σ i), hStep, ?_⟩
  have hOtherVal : ∀ m' : Fin (k + 1), m' ≠ m →
      recvValCount i (buildRecv C σ i) m' = 1 := fun m' hm' => by
    have h2km'Lt : 2 * k - m'.val < n := by
      have := Nat.mul_le_mul_left k (show 2 ≤ t + 1 by omega)
      dsimp [n]; omega
    let j0 : Fin n := ⟨2 * k - m'.val, h2km'Lt⟩
    have hj0Ge : k ≤ j0.val := by dsimp [j0]; have := m'.isLt; omega
    have hj0Le : j0.val ≤ 2 * k := by dsimp [j0]; omega
    have hj0Ne : j0 ≠ i := fun h => hm' (Fin.ext (by
      have hv := congrArg Fin.val h; dsimp [i, j0] at hv
      have := m.isLt; have := m'.isLt; omega))
    have hFilt : ((Finset.univ.erase i).filter fun j =>
        (getRecv (buildRecv C σ i) j).map FullView.adopt = some m') = {j0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_singleton, getRecv_buildRecv]
      constructor
      · rintro ⟨hji, hMap⟩
        split_ifs at hMap with hSend
        · by_cases hj0' : j.val = 0
          · have hEq0 : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj0'
            rcases hC.1 with ⟨v0, hC0, hAd0⟩
            rw [hEq0, hC0, Option.map_some, Option.some.injEq] at hMap
            have hiZero : i ∈ σ ⟨0, Nat.succ_pos _⟩ := hEq0 ▸ hSend.2
            simp only [σ, badAlgoCeRoundT, ↓reduceIte, Finset.mem_insert,
              Finset.mem_singleton] at hiZero
            rcases hiZero with hZ | hZ
            · have := congrArg Fin.val hZ; dsimp [i] at this; omega
            · have hv := congrArg Fin.val hZ; dsimp [i] at hv
              have hEm : m = mStar := Fin.ext (by have := m.isLt; have := mStar.isLt; omega)
              exact absurd (hAd0.symm.trans hMap) (hEm ▸ hm'.symm)
          · by_cases hjk : j.val < k
            · have hσj : σ j = {j} := by simp [σ, badAlgoCeRoundT, hj0', hjk]
              have hIn := hSend.2; rw [hσj, Finset.mem_singleton] at hIn
              exact absurd hIn.symm hji
            · by_cases hj2 : j.val ≤ 2 * k
              · rcases hC_geK j (by omega) hj2 with ⟨vj, hCj, hAdj⟩
                rw [hCj, Option.map_some, Option.some.injEq] at hMap
                have hmVal := congrArg Fin.val (hAdj.symm.trans hMap)
                dsimp at hmVal
                exact Fin.ext (by dsimp [j0]; have := m'.isLt; omega)
              · rw [(hC.2 j).2.2 (by omega)] at hMap; simp at hMap
        · simp at hMap
      · intro hEq; subst hEq
        refine ⟨hj0Ne, ?_⟩
        have hσj0 : σ j0 = Finset.univ := by
          simp [σ, badAlgoCeRoundT, show j0.val ≠ 0 by omega, show ¬ (j0.val < k) by omega, hj0Le]
        rcases hC_geK j0 hj0Ge hj0Le with ⟨vj0, hCj0, hAdj0⟩
        simp only [hj0Ne, ne_eq, not_false_eq_true, hσj0, Finset.mem_univ, and_self, ↓reduceIte,
          hCj0, Option.map_some, Option.some.injEq]
        exact hAdj0.trans (Fin.ext (by dsimp [j0]; have := m'.isLt; omega))
    rw [recvValCount, hFilt, Finset.card_singleton]
  by_cases hmEq : m = mStar
  · refine (badAlgo_obs5 (t := t) mStar hCi hStep ?_).trans hAdEqM
    have h0Ne : (⟨0, Nat.succ_pos _⟩ : Fin n) ≠ i := fun h => by
      have := congrArg Fin.val h; dsimp [i] at this; omega
    have hIn0 : i ∈ σ ⟨0, Nat.succ_pos _⟩ := by
      simp only [σ, badAlgoCeRoundT, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      right; exact Fin.ext (by dsimp [i]; rw [hmEq])
    rcases hC.1 with ⟨v0, hC0, hAd0⟩
    have hMem0 : (⟨0, Nat.succ_pos _⟩ : Fin n) ∈ (Finset.univ.erase i).filter fun j =>
        (getRecv (buildRecv C σ i) j).map FullView.adopt = some si.adopt := by
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, getRecv_buildRecv,
        h0Ne, ne_eq, not_false_eq_true, hIn0, and_self, ↓reduceIte, hC0, Option.map_some,
        Option.some.injEq]
      exact hAd0.trans (hmEq ▸ hAdEqM.symm)
    have hVal1 : 1 ≤ recvValCount i (buildRecv C σ i) si.adopt :=
      Finset.card_pos.mpr ⟨_, hMem0⟩
    simp only [seenCountOf, ↓reduceIte]; omega
  · have hMsgK : recvMsgCount i (buildRecv C σ i) ≤ k := by
      let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => k ≤ j.val ∧ j.val ≤ 2 * k
      have hSubS : recvSenders i (buildRecv C σ i) ⊆ S.erase i := by
        intro j hj
        rw [recvSenders, Finset.mem_filter, Finset.mem_erase] at hj
        rw [getRecv_buildRecv] at hj
        have hSend := hj.2
        split_ifs at hSend with hCond
        · refine Finset.mem_erase.mpr ⟨hj.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          by_cases hj0 : j.val = 0
          · have hEq0 : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj0
            have hiZero : i ∈ σ ⟨0, Nat.succ_pos _⟩ := hEq0 ▸ hCond.2
            simp only [σ, badAlgoCeRoundT, ↓reduceIte, Finset.mem_insert,
              Finset.mem_singleton] at hiZero
            rcases hiZero with hZ | hZ
            · have := congrArg Fin.val hZ; dsimp [i] at this; omega
            · have hv := congrArg Fin.val hZ; dsimp [i] at hv
              exact absurd (Fin.ext (by have := m.isLt; have := mStar.isLt; omega)) hmEq
          · by_cases hjk : j.val < k
            · have hσj : σ j = {j} := by simp [σ, badAlgoCeRoundT, hj0, hjk]
              have hIn := hCond.2; rw [hσj, Finset.mem_singleton] at hIn
              exact absurd hIn.symm hj.1.1
            · by_cases hj2 : j.val ≤ 2 * k
              · exact ⟨by omega, hj2⟩
              · rw [(hC.2 j).2.2 (by omega)] at hSend; simp at hSend
        · simp at hSend
      let g : S → Fin (k + 1) := fun j =>
        ⟨j.1.val - k, by have := (Finset.mem_filter.mp j.2).2; omega⟩
      have hInjG : Function.Injective g := fun j1 j2 h => Subtype.ext (Fin.ext (by
        have h1 := (Finset.mem_filter.mp j1.2).2
        have h2 := (Finset.mem_filter.mp j2.2).2
        have hv := congrArg Fin.val h; dsimp [g] at hv; omega))
      have hFiltLe : S.card ≤ k + 1 := by
        have hc := Fintype.card_le_of_injective g hInjG
        simpa only [Fintype.card_coe, Fintype.card_fin] using hc
      have hiMem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiGe, hiLe⟩
      calc recvMsgCount i (buildRecv C σ i)
          ≤ (S.erase i).card := Finset.card_le_card hSubS
        _ = S.card - 1 := Finset.card_erase_of_mem hiMem
        _ ≤ k := by omega
    have hNot1 : ¬ BadAlgoCase1 si i (buildRecv C σ i) := fun h1 => by have := h1.1; omega
    have hNot2 : ¬ BadAlgoCase2 mStar si i (buildRecv C σ i) := fun h2 => hmEq (hAdEqM ▸ h2.1)
    rw [stepConfig_some_eq_buildRecv hCi hStep]
    dsimp only [badAlgo, badAlgoDecide]
    simp only [hNot1, hNot2, ↓reduceDIte, ↓reduceIte]
    exact hAdEqM

/-- **Appendix A Theorem (`B(m*)` Violates `k`-Agreement):** For all `k ≥ 2`, `t ≥ 2`,
`n = k * (t + 1) + 1`, and `m* : Fin (k + 1)`, there is a valid `t`-round `k`-crash execution
of `B(m*)` in which all `k + 1` values in `Fin (k + 1)` are output. -/
theorem badAlgo_violates_kAgreement {t k : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (mStar : Fin (k + 1)) :
    let n := k * (t + 1) + 1
    let x := floodMinCeInit t k
    let σs := badAlgoCeSched t k ht mStar
    σs.length = t ∧
    ValidSched (initSyncCfg x) k σs ∧
    ¬ SatisfiesKAgreement k (badAlgo n t k mStar) (runSched (initSyncCfg x) σs) := by
  dsimp only
  let n := k * (t + 1) + 1
  let x := floodMinCeInit t k
  let σs := badAlgoCeSched t k ht mStar
  have hPre := badAlgoCe_prefix_inv (by omega : 1 ≤ k) ht
  rcases badAlgoCe_tm1_step hk ht mStar hPre.2 with ⟨hApp1, hCr1, hInv1⟩
  rcases badAlgoCe_t_step hk ht mStar hInv1 with ⟨hAppT, hCrT, hOutAll⟩
  have hLen : σs.length = t := by
    simp [σs, badAlgoCeSched]; omega
  have hVal : ValidSched (initSyncCfg x) k σs := by
    dsimp [σs, badAlgoCeSched]
    rw [validSched_append]
    exact ⟨hPre.1, hApp1, hCr1, hAppT, hCrT, trivial⟩
  have hEqUniv : outputSet (badAlgo n t k mStar) (runSched (initSyncCfg x) σs) = Finset.univ := by
    ext m
    simp only [Finset.mem_univ, iff_true, outputSet, Finset.mem_biUnion, true_and]
    rcases hOutAll m with ⟨i, v, hStep, hDec⟩
    have hRun : runSched (initSyncCfg x) σs i = some v := by
      simpa [σs, badAlgoCeSched, runSched_append] using hStep
    exact ⟨i, by rw [hRun, Finset.mem_singleton]; exact hDec.symm⟩
  refine ⟨hLen, hVal, ?_⟩
  rw [SatisfiesKAgreement, hEqUniv, Finset.card_univ, Fintype.card_fin]
  omega

end PNP.ShengEllen21BadAlgoTheorem
