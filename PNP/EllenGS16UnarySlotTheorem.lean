/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Ovens23SwapModelCore
import PNP.HelmiHPW11TimestampModelCore
import PNP.EllenGS16SyncHierarchyCore
import PNP.EllenGS16MaxRegAndIncTheorem
import PNP.EllenGS16SwapAndUnboundedTasTheorem
import PNP.EllenGS16UnboundedTasTheorem

/-!
# Finite Prefix-Monotone Track Consensus and Unary Round Lifting (EGSZ 2016/2020, Section 9)

This module complements `PNP.EllenGS16UnboundedTasTheorem` with:

1. **Finite `m * (K + 1)` Prefix-Monotone Track Consensus (`Theorem 9.3`):**
   - `trackFinReadWrite1Algo` and `trackFinReadTasAlgo` using `m * (K + 1)` shared objects,
     `effWriteHistory_abaFree`, unconditional `1`-agreement (`trackFinReadWrite1Algo_agreement`),
     unconditional strong validity, and horizon-bounded solo termination, bundled with the
     unbounded-address result in `theorem93_unbounded_readWrite1_and_readTas`.
2. **Unary Designated-Slot Round Lifting (`Theorem 9.4`, excluding `[Bow11]`):**
   - Parameterized `0`-BB `n`-bit unary `DesignatedSlotImpl n (Fin n) n` over `readWrite01ObjSpec`
     and `readTasResetObjSpec` plugged into `lemma52_binary_to_m_valued_lift`.
-/

set_option autoImplicit false

namespace PNP.EllenGS16UnarySlotTheorem

open PNP.Ovens23SwapModelCore
open PNP.HelmiHPW11TimestampModelCore
open PNP.EllenGS16SyncHierarchyCore
open PNP.EllenGS16MaxRegAndIncTheorem
open PNP.EllenGS16SwapAndUnboundedTasTheorem
open PNP.EllenGS16UnboundedTasTheorem

/-! ## Finite `m * (K + 1)` Prefix-Monotone Track Consensus (`Theorem 9.3`) -/

section FiniteTrackConsensus

/-- Shared-object index `(w, i) ↦ w * (K + 1) + i` for finite `m * (K + 1)` track consensus. -/
def finSlotIdx (m K : ℕ) (w : Fin m) (i : Fin (K + 1)) : Fin (m * (K + 1)) :=
  ⟨w.val * (K + 1) + i.val, by
    have h1 : w.val * (K + 1) + i.val < (w.val + 1) * (K + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right (K + 1) w.isLt)⟩

/-- Injectivity of `finSlotIdx` in `(w, i)`. -/
lemma finSlotIdx_inj {m K : ℕ} {w₁ w₂ : Fin m} {i₁ i₂ : Fin (K + 1)}
    (h : finSlotIdx m K w₁ i₁ = finSlotIdx m K w₂ i₂) : w₁ = w₂ ∧ i₁ = i₂ := by
  have hv := congrArg Fin.val h
  dsimp [finSlotIdx] at hv
  have hw : w₁.val = w₂.val := by
    have h1 := congrArg (· / (K + 1)) hv
    rw [Nat.mul_comm w₁.val, Nat.mul_comm w₂.val, Nat.mul_add_div (Nat.succ_pos K),
      Nat.mul_add_div (Nat.succ_pos K), Nat.div_eq_of_lt i₁.isLt, Nat.div_eq_of_lt i₂.isLt,
      Nat.add_zero, Nat.add_zero] at h1
    exact h1
  have hi : i₁.val = i₂.val := by
    have h2 := congrArg (· % (K + 1)) hv
    rw [Nat.mul_comm w₁.val, Nat.mul_comm w₂.val, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at h2
    exact h2
  exact ⟨Fin.ext hw, Fin.ext hi⟩

/-- Decode a shared-object index into its track coordinate `w : Fin m`. -/
def finSlotVal {m K : ℕ} (o : Fin (m * (K + 1))) : Fin m :=
  ⟨o.val / (K + 1), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq o.isLt (Nat.mul_comm m (K + 1)))⟩

/-- Decode a shared-object index into its slot coordinate `i : Fin (K + 1)`. -/
def finSlotPos {m K : ℕ} (o : Fin (m * (K + 1))) : Fin (K + 1) :=
  ⟨o.val % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩

/-- `finSlotIdx` inverts `(finSlotVal, finSlotPos)`. -/
lemma finSlotIdx_decode {m K : ℕ} (o : Fin (m * (K + 1))) :
    finSlotIdx m K (finSlotVal o) (finSlotPos o) = o := by
  apply Fin.ext; dsimp [finSlotIdx, finSlotVal, finSlotPos]
  rw [Nat.mul_comm (o.val / (K + 1)), Nat.div_add_mod]

/-- Computable prefix count on track `w` in `Fin (m * (K + 1)) → Bool`. -/
def finTrackCount {m K : ℕ} (mem : Fin (m * (K + 1)) → Bool) (w : Fin m) : ℕ :=
  match findFirstFin (fun i : Fin (K + 1) => !(mem (finSlotIdx m K w i))) with
  | some i => i.val
  | none => K + 1

private def IsExactFinCount {m K : ℕ} (mem : Fin (m * (K + 1)) → Bool) (c : Fin m → ℕ) : Prop :=
  ∀ w : Fin m, c w ≤ K + 1 ∧
    (∀ i : Fin (K + 1), i.val < c w → mem (finSlotIdx m K w i) = true) ∧
    (∀ h : c w < K + 1, mem (finSlotIdx m K w ⟨c w, h⟩) = false)

private lemma isExactFinCount_finTrackCount {m K : ℕ} (mem : Fin (m * (K + 1)) → Bool)
    (_hpm : ∀ w (i j : Fin (K + 1)), j.val < i.val →
      mem (finSlotIdx m K w i) = true → mem (finSlotIdx m K w j) = true) :
    IsExactFinCount mem (finTrackCount mem) := by
  intro w; unfold finTrackCount
  cases hj : findFirstFin (fun i : Fin (K + 1) => !(mem (finSlotIdx m K w i))) with
  | none =>
    refine ⟨le_rfl, fun i _ => ?_, fun h => False.elim (Nat.lt_irrefl _ h)⟩
    have hf := (findFirstFin_none (fun i : Fin (K + 1) => !(mem (finSlotIdx m K w i)))).mp hj i
    cases hval : mem (finSlotIdx m K w i)
    · rw [hval] at hf; simp at hf
    · rfl
  | some j =>
    refine ⟨Nat.le_of_lt j.isLt, fun i hi => ?_, fun _ => ?_⟩
    · have hm := findFirstFin_min (fun i : Fin (K + 1) => !(mem (finSlotIdx m K w i))) hj hi
      cases hval : mem (finSlotIdx m K w i)
      · rw [hval] at hm; simp at hm
      · rfl
    · have ht := findFirstFin_true (fun i : Fin (K + 1) => !(mem (finSlotIdx m K w i))) hj
      cases hval : mem (finSlotIdx m K w j)
      · exact hval ▸ by congr 1
      · rw [hval] at ht; simp at ht

/-- Local execution phase for the finite `m * (K + 1)` prefix-monotone track consensus algorithm. -/
inductive TrackFinPhase (m K : ℕ) where
  | collect1 (j : Fin (m * (K + 1))) (buf : Fin (m * (K + 1)) → Bool)
  | collect2 (j : Fin (m * (K + 1))) (buf : Fin (m * (K + 1)) → Bool)
  | poisedWrite (idx : Fin (K + 1))
  | saturated
  | done (out : Fin m)

/-- Local state for the finite `m * (K + 1)` prefix-monotone track consensus algorithm. -/
structure TrackFinState (m K : ℕ) where
  -- Current preferred track.
  pref : Fin m
  -- Current phase in the double-collect / write loop.
  phase : TrackFinPhase m K

/-- Finite `m * (K + 1)` prefix-monotone track consensus algorithm over `{read, write(1)}`
(`Theorem 9.3`). -/
def trackFinReadWrite1Algo (n m K : ℕ) (hm : 1 ≤ m) :
    DetAlgo n (m * (K + 1)) (fun _ => readWrite1ObjSpec) (Fin m) (Fin m) where
  State := TrackFinState m K
  initState := fun _ inp =>
    ⟨inp, .collect1 ⟨0, Nat.mul_pos hm (Nat.succ_pos K)⟩ (fun _ => false)⟩
  decided := fun s => match s.phase with | .done out => some out | _ => none
  nextAct := fun _ s =>
    match s.phase with
    | .collect1 j _ => some ⟨j, .read⟩
    | .collect2 j _ => some ⟨j, .read⟩
    | .poisedWrite idx => some ⟨finSlotIdx m K s.pref idx, .write1⟩
    | .saturated => none
    | .done _ => none
  stepLocal := fun _ s => s
  stepObj := fun _ s _ resp =>
    let hpos : 0 < m * (K + 1) := Nat.mul_pos hm (Nat.succ_pos K)
    match s.phase with
    | .done out => ⟨s.pref, .done out⟩
    | .saturated => ⟨s.pref, .saturated⟩
    | .poisedWrite _ => ⟨s.pref, .collect1 ⟨0, hpos⟩ (fun _ => false)⟩
    | .collect1 j buf =>
      let buf' := Function.update buf j resp
      if hj : j.val + 1 < m * (K + 1) then
        ⟨s.pref, .collect1 ⟨j.val + 1, hj⟩ buf'⟩
      else
        ⟨s.pref, .collect2 ⟨0, hpos⟩ buf'⟩
    | .collect2 j buf =>
      if resp != buf j then
        ⟨s.pref, .collect1 ⟨0, hpos⟩ (fun _ => false)⟩
      else if hj : j.val + 1 < m * (K + 1) then
        ⟨s.pref, .collect2 ⟨j.val + 1, hj⟩ buf⟩
      else
        let c := finTrackCount buf
        if hasLeadTwo c s.pref then
          ⟨s.pref, .done s.pref⟩
        else
          let newPref := if c s.pref = finMax c then s.pref else pickMaxIdx hm c
          if hcap : c newPref < K + 1 then
            ⟨newPref, .poisedWrite ⟨c newPref, hcap⟩⟩
          else
            ⟨newPref, .saturated⟩
  stepLocal_decided_mono := fun _ _ _ hv => hv
  stepObj_decided_mono := fun _ s _ _ _ hv => by
    cases hph : s.phase with
    | collect1 _ _ | collect2 _ _ | poisedWrite _ | saturated => simp [hph] at hv
    | done out => simp [hph] at hv ⊢; exact hv

/-- Finite `m * (K + 1)` prefix-monotone track consensus algorithm over `{read, TAS}`
(`Theorem 9.3`). -/
def trackFinReadTasAlgo (n m K : ℕ) (hm : 1 ≤ m) :
    DetAlgo n (m * (K + 1)) (fun _ => readTasObjSpec) (Fin m) (Fin m) :=
  readWrite1FinToTas (trackFinReadWrite1Algo n m K hm)

private def finCfg {n m : ℕ} (K : ℕ) (hm : 1 ≤ m) (inp : Fin n → Fin m) (α : List (Fin n)) (k : ℕ) :
    DetConfig (trackFinReadWrite1Algo n m K hm) :=
  (trackFinReadWrite1Algo n m K hm).exec ((trackFinReadWrite1Algo n m K hm).initConfig inp)
    (α.take k)

private lemma finCfg_succ {n m : ℕ} (K : ℕ) (hm : 1 ≤ m) (inp : Fin n → Fin m) (α : List (Fin n))
    {k : ℕ} (hk : k < α.length) :
    finCfg K hm inp α (k + 1) =
      (trackFinReadWrite1Algo n m K hm).step (finCfg K hm inp α k) (α[k]'hk) := by
  unfold finCfg
  rw [List.take_succ_eq_append_getElem hk, DetAlgo.exec_append, DetAlgo.exec_cons,
    DetAlgo.exec_nil]

private lemma finStep_objVal_cases {n m K : ℕ} (hm : 1 ≤ m)
    (C : DetConfig (trackFinReadWrite1Algo n m K hm)) (p : Fin n) :
    let C' := (trackFinReadWrite1Algo n m K hm).step C p
    (C'.objVal = C.objVal) ∨
    (∃ idx : Fin (K + 1), (C.procState p).phase = .poisedWrite idx ∧
      C'.objVal = Function.update C.objVal (finSlotIdx m K (C.procState p).pref idx) true) := by
  unfold DetAlgo.step; dsimp only [trackFinReadWrite1Algo]
  cases hph : (C.procState p).phase with
  | done _ | saturated => exact Or.inl rfl
  | collect1 j _ | collect2 j _ =>
    exact Or.inl (by
      ext o; by_cases h : o = j
      · subst h; simp [readWrite1ObjSpec]
      · simp [h])
  | poisedWrite idx =>
    right; refine ⟨idx, rfl, ?_⟩
    ext o; by_cases h : o = finSlotIdx m K (C.procState p).pref idx
    · subst h; simp [readWrite1ObjSpec]
    · simp [h]

private lemma finStep_objVal_mono {n m K : ℕ} (hm : 1 ≤ m)
    (C : DetConfig (trackFinReadWrite1Algo n m K hm)) (p : Fin n) (o : Fin (m * (K + 1)))
    (ho : C.objVal o = true) :
    ((trackFinReadWrite1Algo n m K hm).step C p).objVal o = true := by
  rcases finStep_objVal_cases hm C p with heq | ⟨idx, _, heq⟩
  · rw [heq]; exact ho
  · rw [heq]
    by_cases h : o = finSlotIdx m K (C.procState p).pref idx
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h]; exact ho

private lemma finCfg_objVal_mono {n m : ℕ} (K : ℕ) (hm : 1 ≤ m) (inp : Fin n → Fin m)
    (α : List (Fin n)) (k₁ k₂ : ℕ) (hle : k₁ ≤ k₂) (hk₂ : k₂ ≤ α.length)
    (o : Fin (m * (K + 1))) (ho : (finCfg K hm inp α k₁).objVal o = true) :
    (finCfg K hm inp α k₂).objVal o = true := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact ho
  | succ k₂ ih =>
    cases Nat.eq_or_lt_of_le hle with
    | inl heq => rw [← heq]; exact ho
    | inr hlt =>
      rw [finCfg_succ K hm inp α hk₂]
      exact finStep_objVal_mono hm _ _ o (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt hk₂))

/-- Effective-write history of a finite `trackFinReadWrite1Algo` execution, recording only the
first `false → true` transition on each shared object (`0` ABA writes). -/
def effWriteHistory {n m : ℕ} (K : ℕ) (hm : 1 ≤ m) (inp : Fin n → Fin m) (α : List (Fin n)) :
    WriteHistory (m * (K + 1)) Bool :=
  (List.range α.length).map fun t =>
    if h : t < α.length then
      let C := finCfg K hm inp α t
      let p := α[t]'h
      match (C.procState p).phase with
      | .poisedWrite idx =>
        let o := finSlotIdx m K (C.procState p).pref idx
        if C.objVal o = false then some (o, true) else none
      | _ => none
    else none

private lemma effWriteHistory_length {n m : ℕ} (K : ℕ) (hm : 1 ≤ m) (inp : Fin n → Fin m)
    (α : List (Fin n)) : (effWriteHistory K hm inp α).length = α.length := by
  simp [effWriteHistory]

private lemma memAfter_effWriteHistory {n m : ℕ} (K : ℕ) (hm : 1 ≤ m) (inp : Fin n → Fin m)
    (α : List (Fin n)) :
    ∀ t ≤ α.length, memAfter (fun _ => false) (effWriteHistory K hm inp α) t =
      (finCfg K hm inp α t).objVal := by
  intro t ht
  induction t with
  | zero =>
    ext o
    simp [memAfter, finCfg, DetAlgo.initConfig, trackFinReadWrite1Algo, readWrite1ObjSpec]
  | succ t ih =>
    have ht_lt : t < α.length := ht
    have ht_len : t < (effWriteHistory K hm inp α).length := by
      rw [effWriteHistory_length]; exact ht_lt
    have hget : (effWriteHistory K hm inp α)[t]? = some (effWriteHistory K hm inp α)[t] :=
      List.getElem?_eq_getElem ht_len
    have hentry : (effWriteHistory K hm inp α)[t] =
        match ((finCfg K hm inp α t).procState (α[t]'ht_lt)).phase with
        | .poisedWrite idx =>
          let o := finSlotIdx m K ((finCfg K hm inp α t).procState (α[t]'ht_lt)).pref idx
          if (finCfg K hm inp α t).objVal o = false then some (o, true) else none
        | _ => none := by
      simp [effWriteHistory, ht_lt]
    rw [finCfg_succ K hm inp α ht_lt]
    ext o; unfold memAfter
    rw [hget, hentry]
    have iho := congrFun (ih (Nat.le_of_lt ht_lt)) o
    cases hph : ((finCfg K hm inp α t).procState (α[t]'ht_lt)).phase with
    | done _ | saturated | collect1 _ _ | collect2 _ _ =>
      dsimp only
      rcases finStep_objVal_cases hm (finCfg K hm inp α t) (α[t]'ht_lt) with heq | ⟨_, hbad, _⟩
      · rw [heq]; exact iho
      · rw [hph] at hbad; cases hbad
    | poisedWrite idx =>
      dsimp only
      have hstep_eq : ((trackFinReadWrite1Algo n m K hm).step (finCfg K hm inp α t) (α[t]'ht_lt)).objVal =
          Function.update (finCfg K hm inp α t).objVal
            (finSlotIdx m K ((finCfg K hm inp α t).procState (α[t]'ht_lt)).pref idx) true := by
        rcases finStep_objVal_cases hm (finCfg K hm inp α t) (α[t]'ht_lt) with heq | ⟨idx', hph', heq⟩
        · have heq0 := heq
          unfold DetAlgo.step at heq; dsimp only [trackFinReadWrite1Algo] at heq
          rw [hph] at heq
          have hpt := congrFun heq
            (finSlotIdx m K ((finCfg K hm inp α t).procState (α[t]'ht_lt)).pref idx)
          simp only [readWrite1ObjSpec, ↓reduceDIte] at hpt
          ext x
          by_cases hx : x = finSlotIdx m K ((finCfg K hm inp α t).procState (α[t]'ht_lt)).pref idx
          · subst hx; rw [heq0, Function.update_self, ← hpt]
          · rw [heq0, Function.update_of_ne hx]
        · rw [hph] at hph'; cases hph'; exact heq
      rw [hstep_eq]
      dsimp only
      by_cases hfl :
          (finCfg K hm inp α t).objVal
            (finSlotIdx m K ((finCfg K hm inp α t).procState (α[t]'ht_lt)).pref idx) = false
      · simp only [hfl, ↓reduceIte]
        by_cases ho :
            o = finSlotIdx m K ((finCfg K hm inp α t).procState (α[t]'ht_lt)).pref idx
        · subst ho; simp [Function.update_self]
        · simp [ho, iho]
      · have htr :
            (finCfg K hm inp α t).objVal
              (finSlotIdx m K ((finCfg K hm inp α t).procState (α[t]'ht_lt)).pref idx) = true := by
          cases hv :
              (finCfg K hm inp α t).objVal
                (finSlotIdx m K ((finCfg K hm inp α t).procState (α[t]'ht_lt)).pref idx)
          · exact False.elim (hfl hv)
          · rfl
        simp only [htr, Bool.true_eq_false, ite_false]
        by_cases ho :
            o = finSlotIdx m K ((finCfg K hm inp α t).procState (α[t]'ht_lt)).pref idx
        · subst ho; rw [Function.update_self, iho, htr]
        · rw [Function.update_of_ne ho, iho]

/-- `effWriteHistory` is unconditionally ABA-free (`IsABAFree`): every effective write changes an
object from `false` to `true` at most once across the execution. -/
theorem effWriteHistory_abaFree {n m K : ℕ} (hm : 1 ≤ m) (inp : Fin n → Fin m)
    (α : List (Fin n)) :
    IsABAFree (fun _ => false) (effWriteHistory K hm inp α) := by
  refine ⟨?_, ?_⟩
  · intro t ht j v hget
    have ht_lt : t < α.length := by rwa [effWriteHistory_length] at ht
    simp only [effWriteHistory, List.getElem_map, List.getElem_range, ht_lt, ↓reduceDIte] at hget
    cases hph : ((finCfg K hm inp α t).procState (α[t]'ht_lt)).phase with
    | done _ | saturated | collect1 _ _ | collect2 _ _ => rw [hph] at hget; cases hget
    | poisedWrite idx =>
      rw [hph] at hget; dsimp only at hget
      split_ifs at hget with hfl
      cases hget; simp
  · intro t₁ t₂ ht₁ ht₂ j v₁ v₂ hlt hg₁ hg₂
    have ht1_lt : t₁ < α.length := by rwa [effWriteHistory_length] at ht₁
    have ht2_lt : t₂ < α.length := by rwa [effWriteHistory_length] at ht₂
    simp only [effWriteHistory, List.getElem_map, List.getElem_range, ht1_lt, ↓reduceDIte] at hg₁
    simp only [effWriteHistory, List.getElem_map, List.getElem_range, ht2_lt, ↓reduceDIte] at hg₂
    cases hph₁ : ((finCfg K hm inp α t₁).procState (α[t₁]'ht1_lt)).phase with
    | done _ | saturated | collect1 _ _ | collect2 _ _ => rw [hph₁] at hg₁; cases hg₁
    | poisedWrite idx₁ =>
      rw [hph₁] at hg₁; dsimp only at hg₁
      split_ifs at hg₁ with hfl₁
      injection hg₁ with hg1'; injection hg1' with hj1_eq _
      have hj1 : (finCfg K hm inp α (t₁ + 1)).objVal j = true := by
        rw [← hj1_eq, finCfg_succ K hm inp α ht1_lt]
        rcases finStep_objVal_cases hm (finCfg K hm inp α t₁) (α[t₁]'ht1_lt) with heq | ⟨idx', hph', heq⟩
        · have heq0 := heq
          unfold DetAlgo.step at heq; dsimp only [trackFinReadWrite1Algo] at heq
          rw [hph₁] at heq
          have hpt := congrFun heq
            (finSlotIdx m K ((finCfg K hm inp α t₁).procState (α[t₁]'ht1_lt)).pref idx₁)
          simp only [readWrite1ObjSpec, ↓reduceDIte] at hpt
          rw [heq0, ← hpt]
        · rw [hph₁] at hph'; cases hph'; rw [heq, Function.update_self]
      have hj2 : (finCfg K hm inp α t₂).objVal j = true :=
        finCfg_objVal_mono K hm inp α (t₁ + 1) t₂ hlt (Nat.le_of_lt ht2_lt) j hj1
      cases hph₂ : ((finCfg K hm inp α t₂).procState (α[t₂]'ht2_lt)).phase with
      | done _ | saturated | collect1 _ _ | collect2 _ _ => rw [hph₂] at hg₂; cases hg₂
      | poisedWrite idx₂ =>
        rw [hph₂] at hg₂; dsimp only at hg₂
        split_ifs at hg₂ with hfl₂
        injection hg₂ with hg2'; injection hg2' with hj2_eq _
        rw [hj2_eq, hj2] at hfl₂; cases hfl₂

private def TrackFinInv {n m : ℕ} (K : ℕ) (hm : 1 ≤ m) (inp : Fin n → Fin m) (α : List (Fin n))
    (k : ℕ) : Prop :=
  let C := finCfg K hm inp α k
  let H := effWriteHistory K hm inp α
  (∀ w (i j : Fin (K + 1)), j.val < i.val →
    C.objVal (finSlotIdx m K w i) = true → C.objVal (finSlotIdx m K w j) = true) ∧
  (∀ o : Fin (m * (K + 1)), C.objVal o = true → ∃ r : Fin n, finSlotVal o = inp r) ∧
  ∀ q : Fin n,
    let st := C.procState q
    (∃ r : Fin n, st.pref = inp r) ∧
    match st.phase with
    | .collect1 j buf =>
      ∃ (start1 : ℕ) (r1 : Fin (m * (K + 1)) → ℕ),
        start1 ≤ k ∧
        ∀ j' : Fin (m * (K + 1)), j'.val < j.val →
          start1 ≤ r1 j' ∧ r1 j' ≤ k ∧ buf j' = (finCfg K hm inp α (r1 j')).objVal j'
    | .collect2 j buf =>
      (∃ (c₁ : Collect (m * (K + 1))),
        c₁.endIdx ≤ k ∧
        c₁.view (fun _ => false) H = buf ∧
        ∃ (start2 : ℕ) (r2 : Fin (m * (K + 1)) → ℕ),
          c₁.endIdx ≤ start2 ∧ start2 ≤ k ∧
          ∀ j' : Fin (m * (K + 1)), j'.val < j.val →
            start2 ≤ r2 j' ∧ r2 j' ≤ k ∧ buf j' = (finCfg K hm inp α (r2 j')).objVal j')
    | .poisedWrite idx =>
      (∀ i : Fin (K + 1), i.val < idx.val → C.objVal (finSlotIdx m K st.pref i) = true) ∧
      ∃ t₁ < k, ∃ c, IsExactFinCount (finCfg K hm inp α t₁).objVal c ∧
        idx.val = c st.pref ∧ ∀ w : Fin m, c w ≤ c st.pref
    | .saturated =>
      ∃ t₁ ≤ k, ∃ c, IsExactFinCount (finCfg K hm inp α t₁).objVal c ∧ c st.pref = K + 1
    | .done out =>
      out = st.pref ∧
      ∃ t₁ ≤ k, ∃ c, IsExactFinCount (finCfg K hm inp α t₁).objVal c ∧
        ∀ w : Fin m, w ≠ out → c w + 2 ≤ c out

private lemma trackFinInv_all {n m : ℕ} (K : ℕ) (hm : 1 ≤ m) (inp : Fin n → Fin m) (α : List (Fin n)) :
    ∀ k ≤ α.length, TrackFinInv K hm inp α k := by
  intro k; induction k using Nat.strongRecOn with | ind k ih =>
  intro hk; cases k with
  | zero =>
    simp only [TrackFinInv, finCfg, List.take_zero, DetAlgo.exec_nil, DetAlgo.initConfig,
      trackFinReadWrite1Algo]
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ h; cases h
    · intro _ h; cases h
    · intro q
      exact ⟨⟨q, rfl⟩, 0, fun _ => 0, le_rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k =>
    have hk_lt : k < α.length := hk
    obtain ⟨hpm, hval_mem, hproc⟩ := ih k (Nat.lt_succ_self k) (Nat.le_of_lt hk_lt)
    let p := α[k]'hk_lt
    let C := finCfg K hm inp α k
    let C' := finCfg K hm inp α (k + 1)
    have hC' : C' = (trackFinReadWrite1Algo n m K hm).step C p := finCfg_succ K hm inp α hk_lt
    have hmono_step : ∀ o, C.objVal o = true → C'.objVal o = true :=
      fun o ho => finCfg_objVal_mono K hm inp α k (k + 1) (Nat.le_succ k) hk o ho
    rcases hproc p with ⟨hp_pref_val, hp_ph⟩
    have hC'_obj_cases : C'.objVal = C.objVal ∨
        ∃ idx : Fin (K + 1), (C.procState p).phase = .poisedWrite idx ∧
          C'.objVal = Function.update C.objVal (finSlotIdx m K (C.procState p).pref idx) true ∧
          ∀ i : Fin (K + 1), i.val < idx.val →
            C.objVal (finSlotIdx m K (C.procState p).pref i) = true := by
      rcases finStep_objVal_cases hm C p with heq | ⟨idx, hph, heq⟩
      · exact Or.inl (by rw [hC']; exact heq)
      · right; refine ⟨idx, hph, ?_, ?_⟩
        · rw [hC']; exact heq
        · rw [hph] at hp_ph; exact hp_ph.1
    have hpm' : ∀ w (i j : Fin (K + 1)), j.val < i.val →
        C'.objVal (finSlotIdx m K w i) = true → C'.objVal (finSlotIdx m K w j) = true := by
      intro w i j hji hi
      rcases hC'_obj_cases with heq | ⟨idx, _, heq, hidx⟩
      · rw [heq] at hi ⊢; exact hpm w i j hji hi
      · rw [heq] at hi ⊢
        by_cases hwi : finSlotIdx m K w i = finSlotIdx m K (C.procState p).pref idx
        · rcases finSlotIdx_inj hwi with ⟨rfl, rfl⟩
          rw [Function.update_of_ne (fun h => by
            have := (finSlotIdx_inj h).2; have := congrArg Fin.val this; omega)]
          exact hidx j hji
        · rw [Function.update_of_ne hwi] at hi
          by_cases hwj : finSlotIdx m K w j = finSlotIdx m K (C.procState p).pref idx
          · rw [hwj, Function.update_self]
          · rw [Function.update_of_ne hwj]; exact hpm w i j hji hi
    have hval_mem' : ∀ o, C'.objVal o = true → ∃ r : Fin n, finSlotVal o = inp r := by
      intro o ho
      rcases hC'_obj_cases with heq | ⟨idx, _, heq, _⟩
      · rw [heq] at ho; exact hval_mem o ho
      · rw [heq] at ho
        by_cases heq_o : o = finSlotIdx m K (C.procState p).pref idx
        · rw [heq_o]; dsimp [finSlotVal, finSlotIdx]
          have hd : ((C.procState p).pref.val * (K + 1) + idx.val) / (K + 1) =
              (C.procState p).pref.val := by
            rw [Nat.mul_comm _ (K + 1), Nat.mul_add_div (Nat.succ_pos K),
              Nat.div_eq_of_lt idx.isLt, Nat.add_zero]
          simpa [Fin.ext_iff, hd] using hp_pref_val
        · rw [Function.update_of_ne heq_o] at ho; exact hval_mem o ho
    refine ⟨hpm', hval_mem', fun q => ?_⟩
    by_cases hqp : q = p
    · rw [hqp]
      let hpos : 0 < m * (K + 1) := Nat.mul_pos hm (Nat.succ_pos K)
      have hstep_p : C'.procState p =
          let st := C.procState p
          match st.phase with
          | .done _ => st
          | .saturated => st
          | .poisedWrite _ => ⟨st.pref, .collect1 ⟨0, hpos⟩ (fun _ => false)⟩
          | .collect1 j buf =>
            let buf' := Function.update buf j (C.objVal j)
            if hj : j.val + 1 < m * (K + 1) then
              ⟨st.pref, .collect1 ⟨j.val + 1, hj⟩ buf'⟩
            else
              ⟨st.pref, .collect2 ⟨0, hpos⟩ buf'⟩
          | .collect2 j buf =>
            if C.objVal j != buf j then
              ⟨st.pref, .collect1 ⟨0, hpos⟩ (fun _ => false)⟩
            else if hj : j.val + 1 < m * (K + 1) then
              ⟨st.pref, .collect2 ⟨j.val + 1, hj⟩ buf⟩
            else
              let c := finTrackCount buf
              if hasLeadTwo c st.pref then
                ⟨st.pref, .done st.pref⟩
              else
                let newPref := if c st.pref = finMax c then st.pref else pickMaxIdx hm c
                if hcap : c newPref < K + 1 then
                  ⟨newPref, .poisedWrite ⟨c newPref, hcap⟩⟩
                else
                  ⟨newPref, .saturated⟩ := by
        rw [hC']; unfold DetAlgo.step; dsimp only [trackFinReadWrite1Algo]
        cases hph : (C.procState p).phase <;> simp [readWrite1ObjSpec, Function.update_self]
      rw [hstep_p]; dsimp only
      cases hph : (C.procState p).phase with
      | done out =>
        rw [hph] at hp_ph; simp only [hph]
        rcases hp_ph with ⟨hout, t₁, ht₁, c, hex, hlead⟩
        exact ⟨hp_pref_val, hout, t₁, Nat.le_succ_of_le ht₁, c, hex, hlead⟩
      | saturated =>
        rw [hph] at hp_ph; simp only [hph]
        rcases hp_ph with ⟨t₁, ht₁, c, hex, hsat⟩
        exact ⟨hp_pref_val, t₁, Nat.le_succ_of_le ht₁, c, hex, hsat⟩
      | poisedWrite _ =>
        refine ⟨hp_pref_val, k + 1, fun _ => 0, le_rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
      | collect1 j buf =>
        rw [hph] at hp_ph
        rcases hp_ph with ⟨start1, r1, hst1, hr1⟩
        by_cases hj : j.val + 1 < m * (K + 1)
        · simp only [hj, ↓reduceDIte]
          refine ⟨hp_pref_val, start1, fun j' => if j' = j then k else r1 j',
            Nat.le_succ_of_le hst1, fun j' hj' => ?_⟩
          by_cases heqj : j' = j
          · dsimp only; simp only [heqj, ↓reduceIte, Function.update_self]
            exact ⟨hst1, Nat.le_succ k, rfl⟩
          · dsimp only; simp only [heqj, ↓reduceIte, Function.update_of_ne heqj]
            have hlt' : j'.val < j.val := by
              have h1 := hj'; have h2 : j'.val ≠ j.val := fun h => heqj (Fin.ext h); omega
            rcases hr1 j' hlt' with ⟨h1, h2, h3⟩
            exact ⟨h1, Nat.le_succ_of_le h2, h3⟩
        · simp only [hj, ↓reduceDIte]
          let r1Full : Fin (m * (K + 1)) → ℕ := fun x => if x = j then k else r1 x
          have hr1_bnds : ∀ x : Fin (m * (K + 1)), start1 ≤ r1Full x ∧ r1Full x ≤ k := by
            intro x; dsimp only [r1Full]; by_cases hx : x = j
            · simp only [hx, ↓reduceIte]; exact ⟨hst1, le_rfl⟩
            · simp only [hx, ↓reduceIte]
              have hxlt : x.val < j.val := by
                have := x.isLt; have hne : x.val ≠ j.val := fun h => hx (Fin.ext h); omega
              have h := hr1 x hxlt
              exact ⟨h.1, h.2.1⟩
          let c₁ : Collect (m * (K + 1)) := ⟨r1Full, start1, k, hr1_bnds⟩
          refine ⟨hp_pref_val, c₁, Nat.le_succ k, ?_, k + 1, fun _ => 0,
            Nat.le_succ k, le_rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
          ext x
          have hmem := congrFun (memAfter_effWriteHistory K hm inp α (r1Full x)
            ((hr1_bnds x).2.trans (Nat.le_of_lt hk_lt))) x
          change memAfter (fun _ => false) (effWriteHistory K hm inp α) (r1Full x) x =
            Function.update buf j (C.objVal j) x
          rw [hmem]; dsimp only [r1Full]
          by_cases hx : x = j
          · simp only [hx, ↓reduceIte, Function.update_self]; rfl
          · simp only [hx, ↓reduceIte, Function.update_of_ne hx]
            have hxlt : x.val < j.val := by
              have := x.isLt; have hne : x.val ≠ j.val := fun h => hx (Fin.ext h); omega
            exact (hr1 x hxlt).2.2.symm
      | collect2 j buf =>
        rw [hph] at hp_ph
        rcases hp_ph with ⟨c₁, hc1_end, hc1_view, start2, r2, hc1_s2, hs2_k, hr2⟩
        by_cases hdiff : (C.objVal j != buf j) = true
        · simp only [hdiff, ↓reduceIte]
          exact ⟨hp_pref_val, k + 1, fun _ => 0, le_rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
        · simp only [hdiff, Bool.false_eq_true, ↓reduceIte]
          have hsame : C.objVal j = buf j := by
            cases h1 : C.objVal j <;> cases h2 : buf j <;> simp_all
          by_cases hj : j.val + 1 < m * (K + 1)
          · simp only [hj, ↓reduceDIte]
            refine ⟨hp_pref_val, c₁, Nat.le_succ_of_le hc1_end, hc1_view, start2,
              fun x => if x = j then k else r2 x, hc1_s2, Nat.le_succ_of_le hs2_k, fun j' hj' => ?_⟩
            by_cases heqj : j' = j
            · dsimp only; simp only [heqj, ↓reduceIte]; exact ⟨hs2_k, Nat.le_succ k, hsame.symm⟩
            · dsimp only; simp only [heqj, ↓reduceIte]
              have hlt' : j'.val < j.val := by
                have h2 : j'.val ≠ j.val := fun h => heqj (Fin.ext h); omega
              rcases hr2 j' hlt' with ⟨h1, h2, h3⟩
              exact ⟨h1, Nat.le_succ_of_le h2, h3⟩
          · simp only [hj, ↓reduceDIte]
            let r2Full : Fin (m * (K + 1)) → ℕ := fun x => if x = j then k else r2 x
            have hr2_bnds : ∀ x : Fin (m * (K + 1)), start2 ≤ r2Full x ∧ r2Full x ≤ k := by
              intro x; dsimp only [r2Full]; by_cases hx : x = j
              · simp only [hx, ↓reduceIte]; exact ⟨hs2_k, le_rfl⟩
              · simp only [hx, ↓reduceIte]
                have hxlt : x.val < j.val := by
                  have := x.isLt; have hne : x.val ≠ j.val := fun h => hx (Fin.ext h); omega
                have h := hr2 x hxlt
                exact ⟨h.1, h.2.1⟩
            let c₂ : Collect (m * (K + 1)) := ⟨r2Full, start2, k, hr2_bnds⟩
            have hc2_view : c₂.view (fun _ => false) (effWriteHistory K hm inp α) = buf := by
              ext x
              have hmem := congrFun (memAfter_effWriteHistory K hm inp α (r2Full x)
                ((hr2_bnds x).2.trans (Nat.le_of_lt hk_lt))) x
              change memAfter (fun _ => false) (effWriteHistory K hm inp α) (r2Full x) x = buf x
              rw [hmem]; dsimp only [r2Full]
              by_cases hx : x = j
              · simp only [hx, ↓reduceIte]; exact hsame
              · simp only [hx, ↓reduceIte]
                have hxlt : x.val < j.val := by
                  have := x.isLt; have hne : x.val ≠ j.val := fun h => hx (Fin.ext h); omega
                exact (hr2 x hxlt).2.2.symm
            have hlin := doubleCollect_linearizable (fun _ => false)
              (effWriteHistory K hm inp α) (effWriteHistory_abaFree hm inp α)
              c₁ c₂ hc1_s2 (hc1_view.trans hc2_view.symm) c₁.endIdx le_rfl hc1_s2
            have hsnap_obj : (finCfg K hm inp α c₁.endIdx).objVal = buf := by
              rw [← memAfter_effWriteHistory K hm inp α c₁.endIdx
                (hc1_end.trans (Nat.le_of_lt hk_lt)), hlin, hc1_view]
            have hinv_t1 := ih c₁.endIdx (Nat.lt_succ_of_le hc1_end)
              (hc1_end.trans (Nat.le_of_lt hk_lt))
            have hex_buf : IsExactFinCount buf (finTrackCount buf) := by
              rw [← hsnap_obj]
              exact isExactFinCount_finTrackCount _ hinv_t1.1
            have hex_snap : IsExactFinCount (finCfg K hm inp α c₁.endIdx).objVal
                (finTrackCount buf) := by
              rw [hsnap_obj]; exact hex_buf
            by_cases hlead : hasLeadTwo (finTrackCount buf) (C.procState p).pref = true
            · simp only [hlead, ↓reduceIte]
              exact ⟨hp_pref_val, trivial, c₁.endIdx, Nat.le_succ_of_le hc1_end,
                finTrackCount buf, hex_snap, (hasLeadTwo_iff _ _).mp hlead⟩
            · simp only [hlead, Bool.false_eq_true, ↓reduceIte]
              let newPref := if finTrackCount buf (C.procState p).pref =
                  finMax (finTrackCount buf) then (C.procState p).pref
                else pickMaxIdx hm (finTrackCount buf)
              have hnew_val : ∃ r : Fin n, newPref = inp r := by
                dsimp only [newPref]; split_ifs with hmax
                · exact hp_pref_val
                · have hpos_c : 0 < finTrackCount buf (pickMaxIdx hm (finTrackCount buf)) := by
                    have hle := le_finMax (finTrackCount buf) (C.procState p).pref
                    have heq := pickMaxIdx_eq hm (finTrackCount buf)
                    omega
                  have hlt_k : 0 < K + 1 := Nat.succ_pos K
                  have htr := (hex_buf (pickMaxIdx hm (finTrackCount buf))).2.1
                    ⟨0, hlt_k⟩ hpos_c
                  rw [← hsnap_obj] at htr
                  have hm_r := hinv_t1.2.1 _ htr
                  rw [hsnap_obj] at hm_r
                  dsimp [finSlotVal, finSlotIdx] at hm_r
                  have hd : ((pickMaxIdx hm (finTrackCount buf)).val * (K + 1) + 0) / (K + 1) =
                      (pickMaxIdx hm (finTrackCount buf)).val := by
                    rw [Nat.add_zero, Nat.mul_div_cancel _ (Nat.succ_pos K)]
                  simpa [Fin.ext_iff, hd] using hm_r
              have hnew_max : ∀ w : Fin m, finTrackCount buf w ≤ finTrackCount buf newPref := by
                intro w; have hle := le_finMax (finTrackCount buf) w
                dsimp only [newPref]; split_ifs with hmax
                · rwa [hmax]
                · rwa [pickMaxIdx_eq hm (finTrackCount buf)]
              by_cases hcap : finTrackCount buf newPref < K + 1
              · have hcap' : finTrackCount buf
                    (if finTrackCount buf (C.procState p).pref = finMax (finTrackCount buf)
                     then (C.procState p).pref else pickMaxIdx hm (finTrackCount buf)) < K + 1 :=
                    hcap
                simp only [hcap', ↓reduceDIte]
                refine ⟨hnew_val, fun i hi => ?_, c₁.endIdx, Nat.lt_succ_of_le hc1_end,
                  finTrackCount buf, hex_snap, rfl, hnew_max⟩
                have htr := (hex_buf newPref).2.1 i hi
                rw [← hsnap_obj] at htr
                exact finCfg_objVal_mono K hm inp α c₁.endIdx (k + 1)
                  (Nat.le_succ_of_le hc1_end) hk _ htr
              · have hcap' : ¬finTrackCount buf
                    (if finTrackCount buf (C.procState p).pref = finMax (finTrackCount buf)
                     then (C.procState p).pref else pickMaxIdx hm (finTrackCount buf)) < K + 1 :=
                    hcap
                simp only [hcap', ↓reduceDIte]
                have hsat_eq : finTrackCount buf newPref = K + 1 := by
                  have hle := (hex_buf newPref).1; omega
                exact ⟨hnew_val, c₁.endIdx, Nat.le_succ_of_le hc1_end, finTrackCount buf,
                  hex_snap, hsat_eq⟩
    · have hst_eq : C'.procState q = C.procState q := by
        rw [hC']; exact (trackFinReadWrite1Algo n m K hm).step_procState_ne C p hqp
      rw [hst_eq]
      rcases hproc q with ⟨hq_pref, hq_ph⟩
      refine ⟨hq_pref, ?_⟩
      cases hphq : (C.procState q).phase with
      | collect1 j buf =>
        rw [hphq] at hq_ph
        rcases hq_ph with ⟨s1, r1, hs1, hr1⟩
        exact ⟨s1, r1, Nat.le_succ_of_le hs1, fun j' hj' =>
          ⟨(hr1 j' hj').1, Nat.le_succ_of_le (hr1 j' hj').2.1, (hr1 j' hj').2.2⟩⟩
      | collect2 j buf =>
        rw [hphq] at hq_ph
        rcases hq_ph with ⟨c₁, hc1_e, hc1_v, s2, r2, hc1_s2, hs2, hr2⟩
        exact ⟨c₁, Nat.le_succ_of_le hc1_e, hc1_v, s2, r2, hc1_s2, Nat.le_succ_of_le hs2,
          fun j' hj' => ⟨(hr2 j' hj').1, Nat.le_succ_of_le (hr2 j' hj').2.1, (hr2 j' hj').2.2⟩⟩
      | poisedWrite idx =>
        rw [hphq] at hq_ph
        rcases hq_ph with ⟨hi, t₁, ht₁, c, hex, hid, hmax⟩
        exact ⟨fun i h => hmono_step _ (hi i h), t₁, Nat.lt_succ_of_lt ht₁, c, hex, hid, hmax⟩
      | saturated =>
        rw [hphq] at hq_ph
        rcases hq_ph with ⟨t₁, ht₁, c, hex, hsat⟩
        exact ⟨t₁, Nat.le_succ_of_le ht₁, c, hex, hsat⟩
      | done out =>
        rw [hphq] at hq_ph
        rcases hq_ph with ⟨hout, t₁, ht₁, c, hex, hlead⟩
        exact ⟨hout, t₁, Nat.le_succ_of_le ht₁, c, hex, hlead⟩

private lemma trackFin_lock {n m : ℕ} (K : ℕ) (hm : 1 ≤ m) (inp : Fin n → Fin m) (α : List (Fin n))
    {t₁ : ℕ} (ht₁ : t₁ ≤ α.length) {vStar : Fin m} {c1 : Fin m → ℕ}
    (hex : IsExactFinCount (finCfg K hm inp α t₁).objVal c1)
    (hlead : ∀ w : Fin m, w ≠ vStar → c1 w + 2 ≤ c1 vStar) :
    ∀ k, t₁ ≤ k → k ≤ α.length →
      (∀ (i : Fin (K + 1)), i.val < c1 vStar →
        (finCfg K hm inp α k).objVal (finSlotIdx m K vStar i) = true) ∧
      (∀ w : Fin m, w ≠ vStar → ∀ (hlt : c1 vStar - 1 < K + 1),
        (finCfg K hm inp α k).objVal (finSlotIdx m K w ⟨c1 vStar - 1, hlt⟩) = false) ∧
      (∀ (q : Fin n) (idx : Fin (K + 1)),
        ((finCfg K hm inp α k).procState q).phase = .poisedWrite idx →
        ((finCfg K hm inp α k).procState q).pref ≠ vStar → idx.val ≤ c1 vStar - 2) := by
  have hk_ge2 : ∀ w : Fin m, w ≠ vStar → 2 ≤ c1 vStar := fun w hw => by have := hlead w hw; omega
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro htk hk
    by_cases heq_t : k = t₁
    · subst heq_t
      have hinv := trackFinInv_all K hm inp α k hk
      refine ⟨(hex vStar).2.1, fun w hw hlt => ?_, fun q idx hph hne => ?_⟩
      · have hle : c1 w ≤ c1 vStar - 1 := by have := hlead w hw; omega
        by_contra htr
        have htr' : (finCfg K hm inp α k).objVal (finSlotIdx m K w ⟨c1 vStar - 1, hlt⟩) = true := by
          cases hv : (finCfg K hm inp α k).objVal (finSlotIdx m K w ⟨c1 vStar - 1, hlt⟩)
          · rw [hv] at htr; exact absurd rfl htr
          · rfl
        cases Nat.eq_or_lt_of_le hle with
        | inl heq =>
          have hltw : c1 w < K + 1 := by omega
          have hfl := (hex w).2.2 hltw
          have hidx_eq : (⟨c1 vStar - 1, hlt⟩ : Fin (K + 1)) = ⟨c1 w, hltw⟩ := Fin.ext heq.symm
          rw [hidx_eq, hfl] at htr'; cases htr'
        | inr hlt_cw =>
          have hltw : c1 w < K + 1 := by omega
          have hpm := hinv.1 w ⟨c1 vStar - 1, hlt⟩ ⟨c1 w, hltw⟩ hlt_cw htr'
          rw [(hex w).2.2 hltw] at hpm; cases hpm
      · have hq := (hinv.2.2 q).2; rw [hph] at hq
        rcases hq with ⟨hi_q, _, _, _, _, _, _⟩
        have h_ge2 := hk_ge2 _ hne
        have h_cw : c1 ((finCfg K hm inp α k).procState q).pref ≤ c1 vStar - 2 := by
          have := hlead _ hne; omega
        by_contra hgt
        have hlt_cw : c1 ((finCfg K hm inp α k).procState q).pref < K + 1 := by
          have := idx.isLt; omega
        have htr := hi_q ⟨c1 ((finCfg K hm inp α k).procState q).pref, hlt_cw⟩ (by dsimp; omega)
        rw [(hex _).2.2 hlt_cw] at htr; cases htr
    · obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
      have htk₀ : t₁ ≤ k₀ := by omega
      have hk₀_lt : k₀ < α.length := hk
      obtain ⟨ih1, ih2, ih3⟩ := ih k₀ (Nat.lt_succ_self k₀) htk₀ (Nat.le_of_lt hk₀_lt)
      have hinv_k1 := trackFinInv_all K hm inp α (k₀ + 1) hk
      let p := α[k₀]'hk₀_lt
      let C := finCfg K hm inp α k₀
      let C' := finCfg K hm inp α (k₀ + 1)
      have hC' : C' = (trackFinReadWrite1Algo n m K hm).step C p := finCfg_succ K hm inp α hk₀_lt
      refine ⟨fun i hi => finCfg_objVal_mono K hm inp α k₀ (k₀ + 1) (Nat.le_succ k₀) hk _ (ih1 i hi),
        fun w hw hlt => ?_, fun q idx hph hne => ?_⟩
      · rcases finStep_objVal_cases hm C p with heq | ⟨idx_p, hph_p, heq⟩
        · change C'.objVal _ = false; rw [hC', heq]; exact ih2 w hw hlt
        · change C'.objVal _ = false; rw [hC', heq]
          by_cases hwp : (C.procState p).pref = vStar
          · rw [Function.update_of_ne (fun h => hw ((finSlotIdx_inj h).1.trans hwp))]
            exact ih2 w hw hlt
          · have hle := ih3 p idx_p hph_p hwp
            have h_ge2 := hk_ge2 w hw
            rw [Function.update_of_ne (fun h => by
              have hidx := congrArg Fin.val (finSlotIdx_inj h).2; dsimp at hidx; omega)]
            exact ih2 w hw hlt
      · have hq := (hinv_k1.2.2 q).2; rw [hph] at hq
        rcases hq with ⟨_, t_q, ht_q, cq, hex_q, hid_q, hmax_q⟩
        rcases le_or_gt t_q t₁ with hq_le | hq_gt
        · have h_ge2 := hk_ge2 _ hne
          have h_cw : c1 ((finCfg K hm inp α (k₀ + 1)).procState q).pref ≤ c1 vStar - 2 := by
            have := hlead _ hne; omega
          by_contra hgt
          have hlt_cw : c1 ((finCfg K hm inp α (k₀ + 1)).procState q).pref < K + 1 := by
            have := idx.isLt; omega
          have ht1_true : (finCfg K hm inp α t₁).objVal
              (finSlotIdx m K ((finCfg K hm inp α (k₀ + 1)).procState q).pref
                ⟨c1 _, hlt_cw⟩) = true :=
            finCfg_objVal_mono K hm inp α t_q t₁ hq_le ht₁ _
              ((hex_q _).2.1 ⟨c1 _, hlt_cw⟩ (by dsimp; omega))
          rw [(hex _).2.2 hlt_cw] at ht1_true; cases ht1_true
        · obtain ⟨ihq1, ihq2, _⟩ := ih t_q (by omega) (Nat.le_of_lt hq_gt) (by omega)
          have hge_vStar : c1 vStar ≤ cq vStar := by
            by_contra hlt_c
            have hlt_cq : cq vStar < K + 1 := by
              have := (hex vStar).1; omega
            have htr := ihq1 ⟨cq vStar, hlt_cq⟩ (by dsimp; omega)
            rw [(hex_q vStar).2.2 hlt_cq] at htr; cases htr
          have hle_new : idx.val ≤ c1 vStar - 1 := by
            have h_ge2 := hk_ge2 _ hne
            by_contra hgt
            have hlt_v : c1 vStar - 1 < K + 1 := by
              have := idx.isLt; omega
            have hfl := ihq2 _ hne hlt_v
            have htr := (hex_q ((finCfg K hm inp α (k₀ + 1)).procState q).pref).2.1
              ⟨c1 vStar - 1, hlt_v⟩ (by dsimp; omega)
            rw [hfl] at htr; cases htr
          have hmv := hmax_q vStar
          omega

private lemma trackFin_pairwise_agreement {n m K : ℕ} (hm : 1 ≤ m) :
    ∀ (inp : Fin n → Fin m) (α : List (Fin n)) (p q : Fin n) (u v : Fin m),
      (trackFinReadWrite1Algo n m K hm).decided
        (((trackFinReadWrite1Algo n m K hm).exec
          ((trackFinReadWrite1Algo n m K hm).initConfig inp) α).procState p) = some u →
      (trackFinReadWrite1Algo n m K hm).decided
        (((trackFinReadWrite1Algo n m K hm).exec
          ((trackFinReadWrite1Algo n m K hm).initConfig inp) α).procState q) = some v →
      u = v := by
  intro inp α p q u v hp hq
  have hinv := trackFinInv_all K hm inp α α.length le_rfl
  have hp' : (match ((finCfg K hm inp α α.length).procState p).phase with
      | TrackFinPhase.done out => some out | _ => none) = some u := by
    simpa [trackFinReadWrite1Algo, finCfg, List.take_length] using hp
  have hq' : (match ((finCfg K hm inp α α.length).procState q).phase with
      | TrackFinPhase.done out => some out | _ => none) = some v := by
    simpa [trackFinReadWrite1Algo, finCfg, List.take_length] using hq
  cases hph_p : ((finCfg K hm inp α α.length).procState p).phase with
  | collect1 _ _ | collect2 _ _ | poisedWrite _ | saturated => rw [hph_p] at hp'; cases hp'
  | done out_p =>
    rw [hph_p] at hp'; injection hp' with hp_eq; subst hp_eq
    cases hph_q : ((finCfg K hm inp α α.length).procState q).phase with
    | collect1 _ _ | collect2 _ _ | poisedWrite _ | saturated => rw [hph_q] at hq'; cases hq'
    | done out_q =>
      rw [hph_q] at hq'; injection hq' with hq_eq; subst hq_eq
      have hp_inv := (hinv.2.2 p).2; rw [hph_p] at hp_inv
      have hq_inv := (hinv.2.2 q).2; rw [hph_q] at hq_inv
      rcases hp_inv with ⟨_, t₁, ht₁, c1, hex1, hlead1⟩
      rcases hq_inv with ⟨_, t₂, ht₂, c2, hex2, hlead2⟩
      by_contra hne
      have hpair : ∀ {a b : Fin m} {ta tb : ℕ} {ca cb : Fin m → ℕ},
          ta ≤ α.length → tb ≤ α.length → ta ≤ tb →
          IsExactFinCount (finCfg K hm inp α ta).objVal ca →
          IsExactFinCount (finCfg K hm inp α tb).objVal cb →
          (∀ w, w ≠ a → ca w + 2 ≤ ca a) → (∀ w, w ≠ b → cb w + 2 ≤ cb b) → a ≠ b → False := by
        intro a b ta tb ca cb hta htb htab hexa hexb ha hb hab
        obtain ⟨hl1, hl2, _⟩ := trackFin_lock K hm inp α hta hexa ha tb htab htb
        have h_ge : ca a ≤ cb a := by
          by_contra hlt_ca
          have hlt_cba : cb a < K + 1 := by have := (hexa a).1; omega
          have htr := hl1 ⟨cb a, hlt_cba⟩ (by dsimp; omega)
          rw [(hexb a).2.2 hlt_cba] at htr; cases htr
        have h_le : cb b ≤ ca a - 1 := by
          have hge2 : 2 ≤ ca a := by have := ha b (Ne.symm hab); omega
          by_contra hgt_cb
          have hlt_ca1 : ca a - 1 < K + 1 := by have := (hexb b).1; omega
          have hfl := hl2 b (Ne.symm hab) hlt_ca1
          have htr := (hexb b).2.1 ⟨ca a - 1, hlt_ca1⟩ (by dsimp; omega)
          rw [hfl] at htr; cases htr
        have := hb a hab; omega
      rcases le_total t₁ t₂ with h12 | h21
      · exact hpair ht₁ ht₂ h12 hex1 hex2 hlead1 hlead2 hne
      · exact hpair ht₂ ht₁ h21 hex2 hex1 hlead2 hlead1 (Ne.symm hne)

/-- `trackFinReadWrite1Algo` satisfies unconditional `1`-agreement (`KAgreement 1`) for every
finite capacity `K`. -/
theorem trackFinReadWrite1Algo_agreement (n m K : ℕ) (hm : 1 ≤ m) :
    (trackFinReadWrite1Algo n m K hm).KAgreement 1 := by
  intro inp α
  refine Finset.card_le_one.mpr fun u hu v hv => ?_
  rw [DetAlgo.mem_decidedSet_iff] at hu hv
  rcases hu with ⟨p, hp⟩; rcases hv with ⟨q, hq⟩
  exact trackFin_pairwise_agreement hm inp α p q u v hp hq

/-- `trackFinReadWrite1Algo` satisfies unconditional strong validity for every finite `K`. -/
theorem trackFinReadWrite1Algo_validity (n m K : ℕ) (hm : 1 ≤ m) :
    (trackFinReadWrite1Algo n m K hm).Validity := by
  intro inp α p v hv
  have hinv := trackFinInv_all K hm inp α α.length le_rfl
  have hv' : (match ((finCfg K hm inp α α.length).procState p).phase with
      | TrackFinPhase.done out => some out | _ => none) = some v := by
    simpa [trackFinReadWrite1Algo, finCfg, List.take_length] using hv
  cases hph : ((finCfg K hm inp α α.length).procState p).phase with
  | collect1 _ _ | collect2 _ _ | poisedWrite _ | saturated => rw [hph] at hv'; cases hv'
  | done out =>
    rw [hph] at hv'; injection hv' with heq; subst heq
    have hp_inv := (hinv.2.2 p).2; rw [hph] at hp_inv
    rw [hp_inv.1]
    obtain ⟨r, hr⟩ := (hinv.2.2 p).1
    exact ⟨r, hr.symm⟩

private lemma trackFin_solo_collect1_step_none {n m K : ℕ} (hm : 1 ≤ m)
    (C : DetConfig (trackFinReadWrite1Algo n m K hm)) (p : Fin n)
    (j : Fin (m * (K + 1))) (buf : Fin (m * (K + 1)) → Bool)
    (hph : (C.procState p).phase = .collect1 j buf) :
    let C' := (trackFinReadWrite1Algo n m K hm).step C p
    C'.objVal = C.objVal ∧ (C'.procState p).pref = (C.procState p).pref ∧
    (C'.procState p).phase =
      (let hpos : 0 < m * (K + 1) := Nat.mul_pos hm (Nat.succ_pos K)
       let buf' := Function.update buf j (C.objVal j)
       if hj : j.val + 1 < m * (K + 1) then .collect1 ⟨j.val + 1, hj⟩ buf'
       else .collect2 ⟨0, hpos⟩ buf') := by
  refine ⟨?_, ?_, ?_⟩
  · rcases finStep_objVal_cases hm C p with heq | ⟨_, hbad, _⟩
    · exact heq
    · rw [hph] at hbad; cases hbad
  · unfold DetAlgo.step; dsimp only [trackFinReadWrite1Algo]
    simp only [hph, readWrite1ObjSpec, Function.update_self]; split_ifs <;> rfl
  · unfold DetAlgo.step; dsimp only [trackFinReadWrite1Algo]
    simp only [hph, readWrite1ObjSpec, Function.update_self]; split_ifs <;> rfl

private lemma trackFin_solo_collect1_to_collect2 {n m K : ℕ} (hm : 1 ≤ m)
    (C : DetConfig (trackFinReadWrite1Algo n m K hm)) (p : Fin n) :
    ∀ (rem : ℕ) (j : Fin (m * (K + 1))) (buf : Fin (m * (K + 1)) → Bool),
      m * (K + 1) - j.val ≤ rem →
      (C.procState p).phase = .collect1 j buf →
      (∀ j' : Fin (m * (K + 1)), j'.val < j.val → buf j' = C.objVal j') →
      ∃ t : ℕ,
        let C' := (trackFinReadWrite1Algo n m K hm).exec C (List.replicate t p)
        C'.objVal = C.objVal ∧ (C'.procState p).pref = (C.procState p).pref ∧
        (C'.procState p).phase = .collect2 ⟨0, Nat.mul_pos hm (Nat.succ_pos K)⟩ C.objVal := by
  intro rem
  induction rem generalizing C with
  | zero => intro j _ hmv _ _; have := j.isLt; omega
  | succ rem ih =>
    intro j buf hmv hph hbuf
    obtain ⟨hC1_obj, hC1_pref, hC1_ph⟩ := trackFin_solo_collect1_step_none hm C p j buf hph
    let C1 := (trackFinReadWrite1Algo n m K hm).step C p
    by_cases hj : j.val + 1 < m * (K + 1)
    · simp only [hj, ↓reduceDIte] at hC1_ph
      let buf' := Function.update buf j (C.objVal j)
      have hbuf' : ∀ j' : Fin (m * (K + 1)), j'.val < j.val + 1 → buf' j' = C1.objVal j' := by
        intro j' hj'; rw [hC1_obj]; dsimp only [buf']
        by_cases heq : j' = j
        · rw [heq, Function.update_self]
        · rw [Function.update_of_ne heq]
          exact hbuf j' (by have : j'.val ≠ j.val := fun h => heq (Fin.ext h); omega)
      obtain ⟨t, ht1, ht2, ht3⟩ := ih C1 ⟨j.val + 1, hj⟩ buf' (by dsimp; omega) hC1_ph hbuf'
      refine ⟨t + 1, ?_, ?_, ?_⟩
      · rw [Nat.add_comm t 1, List.replicate_add, DetAlgo.exec_append, List.replicate_one,
          DetAlgo.exec_cons, DetAlgo.exec_nil]; exact ht1.trans hC1_obj
      · rw [Nat.add_comm t 1, List.replicate_add, DetAlgo.exec_append, List.replicate_one,
          DetAlgo.exec_cons, DetAlgo.exec_nil]; exact ht2.trans hC1_pref
      · rw [Nat.add_comm t 1, List.replicate_add, DetAlgo.exec_append, List.replicate_one,
          DetAlgo.exec_cons, DetAlgo.exec_nil]; rwa [hC1_obj] at ht3
    · simp only [hj, ↓reduceDIte] at hC1_ph
      have hbuf_eq : Function.update buf j (C.objVal j) = C.objVal := by
        ext x; by_cases hx : x = j
        · rw [hx, Function.update_self]
        · rw [Function.update_of_ne hx]
          have hlt : x.val < j.val := by
            have := x.isLt; have hne : x.val ≠ j.val := fun h => hx (Fin.ext h); omega
          exact hbuf x hlt
      rw [hbuf_eq] at hC1_ph
      refine ⟨1, ?_, ?_, ?_⟩
      · simpa [C1] using hC1_obj
      · simpa [C1] using hC1_pref
      · simpa [C1] using hC1_ph

private lemma finTrackCount_update_true {m K : ℕ} (mem : Fin (m * (K + 1)) → Bool)
    (hpm : ∀ w (i j : Fin (K + 1)), j.val < i.val →
      mem (finSlotIdx m K w i) = true → mem (finSlotIdx m K w j) = true)
    (w0 : Fin m) (idx : Fin (K + 1)) :
    let mem' := Function.update mem (finSlotIdx m K w0 idx) true
    (∀ w ≠ w0, finTrackCount mem' w = finTrackCount mem w) ∧
    finTrackCount mem' w0 ≤ finTrackCount mem w0 + 1 := by
  intro mem'
  refine ⟨fun w hw => ?_, ?_⟩
  · have heq : (fun i : Fin (K + 1) => !(mem' (finSlotIdx m K w i))) =
        (fun i : Fin (K + 1) => !(mem (finSlotIdx m K w i))) := by
      ext i; dsimp only [mem']
      rw [Function.update_of_ne (fun h => hw (finSlotIdx_inj h).1)]
    simp only [finTrackCount, heq]
  · have hex0 := isExactFinCount_finTrackCount mem hpm w0
    have hle' : finTrackCount mem' w0 ≤ K + 1 := by
      unfold finTrackCount
      cases findFirstFin (fun i : Fin (K + 1) => !(mem' (finSlotIdx m K w0 i))) with
      | none => exact le_rfl
      | some i => exact Nat.le_of_lt i.isLt
    by_contra hgt
    have hlt0 : finTrackCount mem w0 < K + 1 := by omega
    have hlt1 : finTrackCount mem w0 + 1 < K + 1 := by omega
    have hmem_true : ∀ i : Fin (K + 1), i.val < finTrackCount mem' w0 →
        mem' (finSlotIdx m K w0 i) = true := by
      intro i hi; unfold finTrackCount at hi
      cases hj : findFirstFin (fun i : Fin (K + 1) => !(mem' (finSlotIdx m K w0 i))) with
      | none =>
        have hf := (findFirstFin_none (fun i : Fin (K + 1) =>
          !(mem' (finSlotIdx m K w0 i)))).mp hj i
        cases hv : mem' (finSlotIdx m K w0 i)
        · rw [hv] at hf; simp at hf
        · rfl
      | some j =>
        rw [hj] at hi; dsimp at hi
        have hm := findFirstFin_min (fun i : Fin (K + 1) =>
          !(mem' (finSlotIdx m K w0 i))) hj hi
        cases hv : mem' (finSlotIdx m K w0 i)
        · rw [hv] at hm; simp at hm
        · rfl
    have h0 := hmem_true ⟨finTrackCount mem w0, hlt0⟩ (by dsimp; omega)
    have h1 := hmem_true ⟨finTrackCount mem w0 + 1, hlt1⟩ (by dsimp; omega)
    by_cases hne0 : (⟨finTrackCount mem w0, hlt0⟩ : Fin (K + 1)) = idx
    · have hne1 : (⟨finTrackCount mem w0 + 1, hlt1⟩ : Fin (K + 1)) ≠ idx := by
        intro h; have := congrArg Fin.val (h.trans hne0.symm); dsimp at this; omega
      dsimp only [mem'] at h1
      rw [Function.update_of_ne (fun h => hne1 (finSlotIdx_inj h).2)] at h1
      have hpm0 := hpm w0 ⟨finTrackCount mem w0 + 1, hlt1⟩ ⟨finTrackCount mem w0, hlt0⟩
        (Nat.lt_succ_self _) h1
      rw [hex0.2.2 hlt0] at hpm0; cases hpm0
    · dsimp only [mem'] at h0
      rw [Function.update_of_ne (fun h => hne0 (finSlotIdx_inj h).2)] at h0
      rw [hex0.2.2 hlt0] at h0; cases h0

private lemma finTrackCount_update_eq_add_one {m K : ℕ} (mem : Fin (m * (K + 1)) → Bool)
    (hpm : ∀ w (i j : Fin (K + 1)), j.val < i.val →
      mem (finSlotIdx m K w i) = true → mem (finSlotIdx m K w j) = true)
    (w0 : Fin m) (hcap : finTrackCount mem w0 < K + 1) :
    finTrackCount (Function.update mem (finSlotIdx m K w0 ⟨finTrackCount mem w0, hcap⟩) true) =
      Function.update (finTrackCount mem) w0 (finTrackCount mem w0 + 1) := by
  let idx : Fin (K + 1) := ⟨finTrackCount mem w0, hcap⟩
  let mem' := Function.update mem (finSlotIdx m K w0 idx) true
  have hex0 := isExactFinCount_finTrackCount mem hpm w0
  obtain ⟨hne, hle⟩ := finTrackCount_update_true mem hpm w0 idx
  ext w; by_cases hw : w = w0
  · rw [hw, Function.update_self]
    have hge : finTrackCount mem w0 + 1 ≤ finTrackCount mem' w0 := by
      unfold finTrackCount
      cases hj : findFirstFin (fun i : Fin (K + 1) => !(mem' (finSlotIdx m K w0 i))) with
      | none => exact Nat.succ_le_of_lt hcap
      | some j =>
        by_contra hlt
        have hlt' : ¬finTrackCount mem w0 + 1 ≤ j.val := by
          simpa [finTrackCount] using hlt
        have ht := findFirstFin_true (fun i : Fin (K + 1) => !(mem' (finSlotIdx m K w0 i))) hj
        have htr : mem' (finSlotIdx m K w0 j) = true := by
          dsimp only [mem']
          by_cases heq : j = idx
          · rw [heq, Function.update_self]
          · rw [Function.update_of_ne (fun h => heq (finSlotIdx_inj h).2)]
            exact hex0.2.1 j (by
              have : j.val ≠ idx.val := fun h => heq (Fin.ext h)
              dsimp [idx] at *; omega)
        rw [htr] at ht; cases ht
    have hle' : finTrackCount (Function.update mem
        (finSlotIdx m K w0 ⟨finTrackCount mem w0, hcap⟩) true) w0 ≤ finTrackCount mem w0 + 1 := hle
    dsimp only [mem', idx] at hge
    exact Nat.le_antisymm hle' hge
  · rw [Function.update_of_ne hw]; exact hne w hw

private lemma trackFin_solo_collect1_reach_collect2 {n m K : ℕ} (hm : 1 ≤ m)
    (C : DetConfig (trackFinReadWrite1Algo n m K hm)) (p : Fin n) :
    ∀ (rem : ℕ) (j : Fin (m * (K + 1))) (buf : Fin (m * (K + 1)) → Bool),
      m * (K + 1) - j.val ≤ rem →
      (C.procState p).phase = .collect1 j buf →
      ∃ t buf',
        let C' := (trackFinReadWrite1Algo n m K hm).exec C (List.replicate t p)
        C'.objVal = C.objVal ∧ (C'.procState p).pref = (C.procState p).pref ∧
        (C'.procState p).phase = .collect2 ⟨0, Nat.mul_pos hm (Nat.succ_pos K)⟩ buf' := by
  intro rem
  induction rem generalizing C with
  | zero => intro j _ hmv _; have := j.isLt; omega
  | succ rem ih =>
    intro j buf hmv hph
    obtain ⟨hC1_obj, hC1_pref, hC1_ph⟩ := trackFin_solo_collect1_step_none hm C p j buf hph
    let C1 := (trackFinReadWrite1Algo n m K hm).step C p
    by_cases hj : j.val + 1 < m * (K + 1)
    · simp only [hj, ↓reduceDIte] at hC1_ph
      obtain ⟨t, buf', ht1, ht2, ht3⟩ := ih C1 ⟨j.val + 1, hj⟩
        (Function.update buf j (C.objVal j)) (by dsimp; omega) hC1_ph
      refine ⟨t + 1, buf', ?_, ?_, ?_⟩
      · rw [Nat.add_comm t 1, List.replicate_add, DetAlgo.exec_append, List.replicate_one,
          DetAlgo.exec_cons, DetAlgo.exec_nil]; exact ht1.trans hC1_obj
      · rw [Nat.add_comm t 1, List.replicate_add, DetAlgo.exec_append, List.replicate_one,
          DetAlgo.exec_cons, DetAlgo.exec_nil]; exact ht2.trans hC1_pref
      · rw [Nat.add_comm t 1, List.replicate_add, DetAlgo.exec_append, List.replicate_one,
          DetAlgo.exec_cons, DetAlgo.exec_nil]; exact ht3
    · simp only [hj, ↓reduceDIte] at hC1_ph
      exact ⟨1, Function.update buf j (C.objVal j), by simpa [C1] using hC1_obj,
        by simpa [C1] using hC1_pref, by simpa [C1] using hC1_ph⟩

private lemma trackFin_solo_collect2_exact {n m K : ℕ} (hm : 1 ≤ m)
    (C : DetConfig (trackFinReadWrite1Algo n m K hm)) (p : Fin n)
    (hcap_or : (hasLeadTwo (finTrackCount C.objVal) (C.procState p).pref = true) ∨
      (∀ w : Fin m, finTrackCount C.objVal w ≤ K)) :
    ∀ (rem : ℕ) (j : Fin (m * (K + 1))), m * (K + 1) - j.val ≤ rem →
      (C.procState p).phase = .collect2 j C.objVal →
      ∃ t : ℕ,
        let C' := (trackFinReadWrite1Algo n m K hm).exec C (List.replicate t p)
        C'.objVal = C.objVal ∧
        (if hasLeadTwo (finTrackCount C.objVal) (C.procState p).pref then
          (C'.procState p).phase = .done (C.procState p).pref
        else
          let newPref := if finTrackCount C.objVal (C.procState p).pref =
              finMax (finTrackCount C.objVal) then (C.procState p).pref
            else pickMaxIdx hm (finTrackCount C.objVal)
          ∃ hcap : finTrackCount C.objVal newPref < K + 1,
            (C'.procState p).pref = newPref ∧
            (C'.procState p).phase = .poisedWrite ⟨finTrackCount C.objVal newPref, hcap⟩) := by
  intro rem
  induction rem generalizing C with
  | zero => intro j hmv _; have := j.isLt; omega
  | succ rem ih =>
    intro j hmv hph
    let C1 := (trackFinReadWrite1Algo n m K hm).step C p
    have hC1_obj : C1.objVal = C.objVal := by
      rcases finStep_objVal_cases hm C p with heq | ⟨_, hbad, _⟩
      · exact heq
      · rw [hph] at hbad; cases hbad
    have hC1_st : C1.procState p =
        (let st := C.procState p
         if hj : j.val + 1 < m * (K + 1) then ⟨st.pref, .collect2 ⟨j.val + 1, hj⟩ C.objVal⟩
         else
           let c := finTrackCount C.objVal
           if hasLeadTwo c st.pref then ⟨st.pref, .done st.pref⟩
           else
             let newPref := if c st.pref = finMax c then st.pref else pickMaxIdx hm c
             if hcap : c newPref < K + 1 then ⟨newPref, .poisedWrite ⟨c newPref, hcap⟩⟩
             else ⟨newPref, .saturated⟩) := by
      dsimp only [C1]; unfold DetAlgo.step; dsimp only [trackFinReadWrite1Algo]
      simp [hph, readWrite1ObjSpec, Function.update_self]
    by_cases hj : j.val + 1 < m * (K + 1)
    · have hC1_ph : (C1.procState p).phase = .collect2 ⟨j.val + 1, hj⟩ C1.objVal := by
        rw [hC1_st, hC1_obj]; simp only [hj, ↓reduceDIte]
      have hC1_pref : (C1.procState p).pref = (C.procState p).pref := by
        rw [hC1_st]; simp only [hj, ↓reduceDIte]
      obtain ⟨t, ht1, ht2⟩ := ih C1 (by rw [hC1_obj, hC1_pref]; exact hcap_or) ⟨j.val + 1, hj⟩
        (by dsimp; omega) hC1_ph
      rw [hC1_obj, hC1_pref] at ht2
      refine ⟨t + 1, ?_, ?_⟩
      · rw [Nat.add_comm t 1, List.replicate_add, DetAlgo.exec_append, List.replicate_one,
          DetAlgo.exec_cons, DetAlgo.exec_nil]; exact ht1.trans hC1_obj
      · rw [Nat.add_comm t 1, List.replicate_add, DetAlgo.exec_append, List.replicate_one,
          DetAlgo.exec_cons, DetAlgo.exec_nil]; exact ht2
    · refine ⟨1, ?_, ?_⟩
      · simpa [C1] using hC1_obj
      · rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]
        dsimp only; by_cases hlead : hasLeadTwo (finTrackCount C.objVal) (C.procState p).pref = true
        · simp only [hlead, ↓reduceIte]
          change (C1.procState p).phase = .done (C.procState p).pref
          rw [hC1_st]; simp only [hj, ↓reduceDIte, hlead, ↓reduceIte]
        · simp only [hlead, Bool.false_eq_true, ↓reduceIte]
          have hcap_all : ∀ w : Fin m, finTrackCount C.objVal w ≤ K := by
            rcases hcap_or with hbad | hok
            · exact absurd hbad hlead
            · exact hok
          let newPref := if finTrackCount C.objVal (C.procState p).pref =
              finMax (finTrackCount C.objVal) then (C.procState p).pref
            else pickMaxIdx hm (finTrackCount C.objVal)
          have hcap : finTrackCount C.objVal newPref < K + 1 := Nat.lt_succ_of_le (hcap_all newPref)
          have hst_res : (C1.procState p : TrackFinState m K) =
              ⟨newPref, .poisedWrite ⟨finTrackCount C.objVal newPref, hcap⟩⟩ := by
            dsimp only [C1]; unfold DetAlgo.step; dsimp only [trackFinReadWrite1Algo]
            simp only [hph, readWrite1ObjSpec, bne_self_eq_false, hj, ↓reduceDIte, hlead,
              Bool.false_eq_true, ↓reduceIte, Function.update_self]
            have hcap' : finTrackCount C.objVal
                (if finTrackCount C.objVal (C.procState p).pref = finMax (finTrackCount C.objVal)
                 then (C.procState p).pref else pickMaxIdx hm (finTrackCount C.objVal)) < K + 1 :=
                hcap
            simp only [hcap', ↓reduceDIte]; rfl
          refine ⟨hcap, congrArg TrackFinState.pref hst_res, congrArg TrackFinState.phase hst_res⟩

/-- Horizon-bounded solo termination for `trackFinReadWrite1Algo`: from any reachable
configuration `C` where every track still has at least two free suffix slots
(`finTrackCount C.objVal w + 2 ≤ K + 1`), any solo run of `p` decides in finite steps. -/
theorem trackFinReadWrite1Algo_horizon_solo (n m K : ℕ) (hm : 1 ≤ m)
    {C : DetConfig (trackFinReadWrite1Algo n m K hm)}
    (hreach : (trackFinReadWrite1Algo n m K hm).Reachable C)
    (hhor : ∀ w : Fin m, finTrackCount C.objVal w + 2 ≤ K + 1) (p : Fin n) :
    ∃ t : ℕ, ((trackFinReadWrite1Algo n m K hm).decided
      (((trackFinReadWrite1Algo n m K hm).exec C (List.replicate t p)).procState p)).isSome := by
  rcases hreach with ⟨inp, α, rfl⟩
  let hpos : 0 < m * (K + 1) := Nat.mul_pos hm (Nat.succ_pos K)
  let C0 := (trackFinReadWrite1Algo n m K hm).exec
    ((trackFinReadWrite1Algo n m K hm).initConfig inp) α
  have hhor0 : ∀ w : Fin m, finTrackCount C0.objVal w + 2 ≤ K + 1 := hhor
  have hinv0_top := trackFinInv_all K hm inp α α.length le_rfl
  have hC0_cfg : C0 = finCfg K hm inp α α.length := by
    dsimp only [C0, finCfg]; rw [List.take_length]
  have h_not_sat : ∀ (E : DetConfig (trackFinReadWrite1Algo n m K hm)) (β : List (Fin n)),
      E = (trackFinReadWrite1Algo n m K hm).exec
        ((trackFinReadWrite1Algo n m K hm).initConfig inp) β →
      (∀ w : Fin m, finTrackCount E.objVal w + 2 ≤ K + 1) →
      (E.procState p).phase ≠ .saturated := by
    intro E β hE hE_hor hsat
    have hinvE := trackFinInv_all K hm inp β β.length le_rfl
    have hE_cfg : E = finCfg K hm inp β β.length := by
      rw [hE]; unfold finCfg; rw [List.take_length]
    have hq := (hinvE.2.2 p).2; rw [← hE_cfg, hsat] at hq
    rcases hq with ⟨t₁, ht₁, c, hex, hc_sat⟩
    rw [hE_cfg] at hc_sat
    have hall : ∀ i : Fin (K + 1), E.objVal (finSlotIdx m K (E.procState p).pref i) = true := by
      intro i; rw [hE_cfg]
      exact finCfg_objVal_mono K hm inp β t₁ β.length ht₁ le_rfl _
        ((hex _).2.1 i (by rw [hc_sat]; exact i.isLt))
    have hcnt : finTrackCount E.objVal (E.procState p).pref = K + 1 := by
      unfold finTrackCount
      cases hj : findFirstFin (fun i : Fin (K + 1) =>
          !(E.objVal (finSlotIdx m K (E.procState p).pref i))) with
      | none => rfl
      | some j =>
        have ht := findFirstFin_true (fun i : Fin (K + 1) =>
          !(E.objVal (finSlotIdx m K (E.procState p).pref i))) hj
        rw [hall j] at ht; cases ht
    have := hE_hor (E.procState p).pref; omega
  have h_from_zero : ∀ (E : DetConfig (trackFinReadWrite1Algo n m K hm)) (β : List (Fin n)),
      E = (trackFinReadWrite1Algo n m K hm).exec
        ((trackFinReadWrite1Algo n m K hm).initConfig inp) β →
      (E.procState p).phase = .collect1 ⟨0, hpos⟩ (fun _ => false) →
      (∀ w : Fin m, finTrackCount E.objVal w ≤ K) →
      (∃ p_old : Fin m, ∀ w : Fin m, w ≠ p_old → finTrackCount E.objVal w + 2 ≤ K + 1) →
      ∃ t : ℕ, ((trackFinReadWrite1Algo n m K hm).decided
        (((trackFinReadWrite1Algo n m K hm).exec E (List.replicate t p)).procState p)).isSome := by
    have hround : ∀ (E0 : DetConfig (trackFinReadWrite1Algo n m K hm)) (β0 : List (Fin n)),
        E0 = (trackFinReadWrite1Algo n m K hm).exec
          ((trackFinReadWrite1Algo n m K hm).initConfig inp) β0 →
        (E0.procState p).phase = .collect1 ⟨0, hpos⟩ (fun _ => false) →
        (∀ w : Fin m, finTrackCount E0.objVal w ≤ K) →
        ∃ t : ℕ,
          let E1 := (trackFinReadWrite1Algo n m K hm).exec E0 (List.replicate t p)
          (∃ out, (E1.procState p).phase = .done out) ∨
          (∃ newPref,
            (E1.procState p).pref = newPref ∧
            (E1.procState p).phase = .collect1 ⟨0, hpos⟩ (fun _ => false) ∧
            finTrackCount E1.objVal =
              Function.update (finTrackCount E0.objVal) newPref (finTrackCount E0.objVal newPref + 1) ∧
            (finTrackCount E0.objVal newPref = finMax (finTrackCount E0.objVal)) ∧
            (∀ w ≠ newPref, finTrackCount E1.objVal w + 1 ≤ finTrackCount E1.objVal newPref) ∧
            ((∀ w ≠ newPref, finTrackCount E0.objVal w + 1 ≤ finTrackCount E0.objVal newPref) →
              ∀ w ≠ newPref, finTrackCount E1.objVal w + 2 ≤ finTrackCount E1.objVal newPref)) := by
      intro E0 β0 hE0 hph0 hcap0
      have hinv0 := trackFinInv_all K hm inp β0 β0.length le_rfl
      have hE0_cfg : E0 = finCfg K hm inp β0 β0.length := by
        rw [hE0]; unfold finCfg; rw [List.take_length]
      obtain ⟨t₁, ht1_obj, ht1_pref, ht1_ph⟩ := trackFin_solo_collect1_to_collect2 hm E0 p
        (m * (K + 1)) ⟨0, hpos⟩ (fun _ => false) (by dsimp; omega) hph0
        (fun _ h => False.elim (Nat.not_lt_zero _ h))
      let E1 := (trackFinReadWrite1Algo n m K hm).exec E0 (List.replicate t₁ p)
      obtain ⟨t₂, ht2_obj, ht2_res⟩ := trackFin_solo_collect2_exact hm E1 p
        (Or.inr (by rw [ht1_obj]; exact hcap0)) (m * (K + 1)) ⟨0, hpos⟩ (by dsimp; omega)
        (by rw [ht1_ph, ht1_obj])
      let E2 := (trackFinReadWrite1Algo n m K hm).exec E1 (List.replicate t₂ p)
      rw [ht1_obj, ht1_pref] at ht2_res
      by_cases hlead : hasLeadTwo (finTrackCount E0.objVal) (E0.procState p).pref = true
      · simp only [hlead, ↓reduceIte] at ht2_res
        refine ⟨t₁ + t₂, Or.inl ⟨(E0.procState p).pref, ?_⟩⟩
        rw [List.replicate_add, DetAlgo.exec_append]; exact ht2_res
      · simp only [hlead, Bool.false_eq_true, ↓reduceIte] at ht2_res
        rcases ht2_res with ⟨hcap, ht2_pref, ht2_ph⟩
        let newPref := if finTrackCount E0.objVal (E0.procState p).pref =
            finMax (finTrackCount E0.objVal) then (E0.procState p).pref
          else pickMaxIdx hm (finTrackCount E0.objVal)
        have hmax_new : finTrackCount E0.objVal newPref = finMax (finTrackCount E0.objVal) := by
          dsimp only [newPref]; split_ifs with hm_eq
          · exact hm_eq
          · exact pickMaxIdx_eq hm (finTrackCount E0.objVal)
        have hE2_ph : (E2.procState p).phase =
            .poisedWrite ⟨finTrackCount E0.objVal newPref, hcap⟩ := ht2_ph
        have hE2_pref : (E2.procState p).pref = newPref := ht2_pref
        have hE2_obj : E2.objVal = E0.objVal := ht2_obj.trans ht1_obj
        let E3 := (trackFinReadWrite1Algo n m K hm).step E2 p
        have hE3_obj : E3.objVal = Function.update E0.objVal
            (finSlotIdx m K newPref ⟨finTrackCount E0.objVal newPref, hcap⟩) true := by
          dsimp only [E3]; unfold DetAlgo.step; dsimp only [trackFinReadWrite1Algo]
          simp only [hE2_ph, hE2_pref, readWrite1ObjSpec, hE2_obj]
          ext o; by_cases h : o = finSlotIdx m K newPref ⟨finTrackCount E0.objVal newPref, hcap⟩ <;>
            simp [h]
        have hE3_st : E3.procState p = ⟨newPref, .collect1 ⟨0, hpos⟩ (fun _ => false)⟩ := by
          dsimp only [E3]; unfold DetAlgo.step; dsimp only [trackFinReadWrite1Algo]
          simp [hE2_ph, hE2_pref]
        have he0_pm : ∀ w (i j : Fin (K + 1)), j.val < i.val →
            E0.objVal (finSlotIdx m K w i) = true → E0.objVal (finSlotIdx m K w j) = true := by
          rw [hE0_cfg]; exact hinv0.1
        have hcnt3 : finTrackCount E3.objVal =
            Function.update (finTrackCount E0.objVal) newPref
              (finTrackCount E0.objVal newPref + 1) := by
          rw [hE3_obj]; exact finTrackCount_update_eq_add_one E0.objVal he0_pm newPref hcap
        have hE3_exec : (trackFinReadWrite1Algo n m K hm).exec E0 (List.replicate (t₁ + t₂ + 1) p) =
            E3 := by
          rw [List.replicate_add, List.replicate_add, DetAlgo.exec_append, DetAlgo.exec_append,
            List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]
        refine ⟨t₁ + t₂ + 1, Or.inr ⟨newPref, ?_, ?_, ?_, hmax_new, ?_, ?_⟩⟩
        · rw [hE3_exec, hE3_st]
        · rw [hE3_exec, hE3_st]
        · rw [hE3_exec]; exact hcnt3
        · intro w hw; rw [hE3_exec, hcnt3, Function.update_self, Function.update_of_ne hw]
          have := le_finMax (finTrackCount E0.objVal) w; omega
        · intro hstrict w hw; rw [hE3_exec, hcnt3, Function.update_self, Function.update_of_ne hw]
          have := hstrict w hw; omega
    let h_finish_lead : ∀ (E1 : DetConfig (trackFinReadWrite1Algo n m K hm)) (p1 : Fin m),
        (E1.procState p).pref = p1 →
        (E1.procState p).phase = .collect1 ⟨0, hpos⟩ (fun _ => false) →
        (∀ w ≠ p1, finTrackCount E1.objVal w + 2 ≤ finTrackCount E1.objVal p1) →
        ∃ t : ℕ, ((trackFinReadWrite1Algo n m K hm).decided
          (((trackFinReadWrite1Algo n m K hm).exec E1 (List.replicate t p)).procState p)).isSome := by
      intro E1 p1 hpref1 hph1 hlead_full
      obtain ⟨t₃a, ht3a_obj, ht3a_pref, ht3a_ph⟩ := trackFin_solo_collect1_to_collect2 hm E1 p
        (m * (K + 1)) ⟨0, hpos⟩ (fun _ => false) (by dsimp; omega) hph1
        (fun _ h => False.elim (Nat.not_lt_zero _ h))
      let E2 := (trackFinReadWrite1Algo n m K hm).exec E1 (List.replicate t₃a p)
      have hlead_E2 : hasLeadTwo (finTrackCount E2.objVal) (E2.procState p).pref = true :=
        (hasLeadTwo_iff _ _).mpr (fun w hw => by
          rw [ht3a_obj]; rw [ht3a_pref, hpref1] at hw ⊢; exact hlead_full w hw)
      obtain ⟨t₃b, _, ht3b_res⟩ := trackFin_solo_collect2_exact hm E2 p (Or.inl hlead_E2)
        (m * (K + 1)) ⟨0, hpos⟩ (by dsimp; omega) (by rw [ht3a_ph, ht3a_obj])
      dsimp only at ht3b_res; simp only [hlead_E2, ↓reduceIte] at ht3b_res
      refine ⟨t₃a + t₃b, ?_⟩
      rw [List.replicate_add, DetAlgo.exec_append]
      rw [show (trackFinReadWrite1Algo n m K hm).decided =
        fun s => match s.phase with | TrackFinPhase.done o => some o | _ => none from rfl]
      dsimp only [E2] at ht3b_res; dsimp only; rw [ht3b_res]; rfl
    intro E β hE hph hcap ⟨p_old, hle_old⟩
    obtain ⟨t₁, hres1⟩ := hround E β hE hph hcap
    rcases hres1 with ⟨out1, hd1⟩ | ⟨p1, hpref1, hph1, hcnt1, _, hlead1, _⟩
    · exact ⟨t₁, by
        rw [show (trackFinReadWrite1Algo n m K hm).decided =
          fun s => match s.phase with | TrackFinPhase.done o => some o | _ => none from rfl]
        dsimp only; rw [hd1]; rfl⟩
    · let E1 := (trackFinReadWrite1Algo n m K hm).exec E (List.replicate t₁ p)
      by_cases hfull : finTrackCount E.objVal p1 = K
      · have hp1_eq : p1 = p_old := by
          by_contra hne; have := hle_old p1 hne; omega
        subst hp1_eq
        have hlead1_full : ∀ w ≠ p1, finTrackCount E1.objVal w + 2 ≤ finTrackCount E1.objVal p1 := by
          intro w hw; rw [hcnt1, Function.update_of_ne hw, Function.update_self]
          have := hle_old w hw; omega
        obtain ⟨t₃, ht3⟩ := h_finish_lead E1 p1 hpref1 hph1 hlead1_full
        exact ⟨t₁ + t₃, by rw [List.replicate_add, DetAlgo.exec_append]; exact ht3⟩
      · have hcap1 : ∀ w, finTrackCount E1.objVal w ≤ K := by
          intro w; rw [hcnt1]; by_cases hw : w = p1
          · rw [hw, Function.update_self]; have := hcap p1; omega
          · rw [Function.update_of_ne hw]; exact hcap w
        have hE1_eq : E1 = (trackFinReadWrite1Algo n m K hm).exec
            ((trackFinReadWrite1Algo n m K hm).initConfig inp) (β ++ List.replicate t₁ p) := by
          rw [DetAlgo.exec_append, ← hE]
        obtain ⟨t₂, hres2⟩ := hround E1 (β ++ List.replicate t₁ p) hE1_eq hph1 hcap1
        rcases hres2 with ⟨out2, hd2⟩ | ⟨p2, hpref2, hph2, hcnt2, hmax2, _, hlead2⟩
        · exact ⟨t₁ + t₂, by
            rw [List.replicate_add, DetAlgo.exec_append]
            rw [show (trackFinReadWrite1Algo n m K hm).decided =
              fun s => match s.phase with | TrackFinPhase.done o => some o | _ => none from rfl]
            dsimp only [E1] at hd2; dsimp only; rw [hd2]; rfl⟩
        · let E2 := (trackFinReadWrite1Algo n m K hm).exec E1 (List.replicate t₂ p)
          have hp2_eq : p2 = p1 := by
            by_contra hne
            have h1 := hlead1 p2 hne
            have hmax := le_finMax (finTrackCount E1.objVal) p1
            dsimp only [E1] at hmax2 hmax
            omega
          subst hp2_eq
          have hlead2_full : ∀ w ≠ p2,
              finTrackCount E2.objVal w + 2 ≤ finTrackCount E2.objVal p2 := hlead2 hlead1
          obtain ⟨t₃, ht3⟩ := h_finish_lead E2 p2 hpref2 hph2 hlead2_full
          refine ⟨t₁ + t₂ + t₃, ?_⟩
          rw [List.replicate_add, List.replicate_add, DetAlgo.exec_append, DetAlgo.exec_append]
          exact ht3
  have hstep_pw_zero : ∀ (E : DetConfig (trackFinReadWrite1Algo n m K hm)) (β : List (Fin n))
      (idx : Fin (K + 1)),
      E = (trackFinReadWrite1Algo n m K hm).exec
        ((trackFinReadWrite1Algo n m K hm).initConfig inp) β →
      E.objVal = C0.objVal → (E.procState p).phase = .poisedWrite idx →
      ∃ t : ℕ, ((trackFinReadWrite1Algo n m K hm).decided
        (((trackFinReadWrite1Algo n m K hm).exec E (List.replicate t p)).procState p)).isSome := by
    intro E β idx hE hobj hpw
    let E1 := (trackFinReadWrite1Algo n m K hm).step E p
    have hE1_eq : E1 = (trackFinReadWrite1Algo n m K hm).exec
        ((trackFinReadWrite1Algo n m K hm).initConfig inp) (β ++ [p]) := by
      rw [DetAlgo.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil, ← hE]
    have hE1_obj : E1.objVal =
        Function.update C0.objVal (finSlotIdx m K (E.procState p).pref idx) true := by
      dsimp only [E1]; unfold DetAlgo.step; dsimp only [trackFinReadWrite1Algo]
      simp only [hpw, readWrite1ObjSpec, hobj]
      ext o'; by_cases ho : o' = finSlotIdx m K (E.procState p).pref idx <;> simp [ho]
    have hE1_ph : (E1.procState p).phase = .collect1 ⟨0, hpos⟩ (fun _ => false) := by
      dsimp only [E1]; unfold DetAlgo.step; dsimp only [trackFinReadWrite1Algo]
      simp [hpw, readWrite1ObjSpec, Function.update_self]
    have hc0_pm : ∀ w (i j : Fin (K + 1)), j.val < i.val →
        C0.objVal (finSlotIdx m K w i) = true → C0.objVal (finSlotIdx m K w j) = true := by
      rw [hC0_cfg]; exact hinv0_top.1
    obtain ⟨hne, hle⟩ := finTrackCount_update_true C0.objVal hc0_pm (E.procState p).pref idx
    have hE1_cap : ∀ w : Fin m, finTrackCount E1.objVal w ≤ K := by
      intro w; rw [hE1_obj]; by_cases hw : w = (E.procState p).pref
      · rw [hw]; have := hhor0 (E.procState p).pref; omega
      · rw [hne w hw]; have := hhor0 w; omega
    have hE1_old : ∃ p_old : Fin m,
        ∀ w ≠ p_old, finTrackCount E1.objVal w + 2 ≤ K + 1 := by
      refine ⟨(E.procState p).pref, fun w hw => ?_⟩
      rw [hE1_obj, hne w hw]; exact hhor0 w
    obtain ⟨t, ht⟩ := h_from_zero E1 (β ++ [p]) hE1_eq hE1_ph hE1_cap hE1_old
    exact ⟨1 + t, by rw [List.replicate_add, DetAlgo.exec_append, List.replicate_one,
      DetAlgo.exec_cons, DetAlgo.exec_nil]; exact ht⟩
  have h_collect2 : ∀ (rem : ℕ) (E0 : DetConfig (trackFinReadWrite1Algo n m K hm))
      (β : List (Fin n)) (j0 : Fin (m * (K + 1))) (buf0 : Fin (m * (K + 1)) → Bool),
      m * (K + 1) - j0.val ≤ rem →
      E0 = (trackFinReadWrite1Algo n m K hm).exec
        ((trackFinReadWrite1Algo n m K hm).initConfig inp) β →
      E0.objVal = C0.objVal → (E0.procState p).phase = .collect2 j0 buf0 →
      ∃ t : ℕ, ((trackFinReadWrite1Algo n m K hm).decided
        (((trackFinReadWrite1Algo n m K hm).exec E0 (List.replicate t p)).procState p)).isSome := by
    intro rem
    induction rem with
    | zero => intro _ _ j0 _ hmv _ _ _; have := j0.isLt; omega
    | succ rem ih =>
      intro E0 β j0 buf0 hmv hE0 hE0_obj hph0
      let E1 := (trackFinReadWrite1Algo n m K hm).step E0 p
      have hE1_eq : E1 = (trackFinReadWrite1Algo n m K hm).exec
          ((trackFinReadWrite1Algo n m K hm).initConfig inp) (β ++ [p]) := by
        rw [DetAlgo.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil, ← hE0]
      have hE1_obj : E1.objVal = C0.objVal := by
        rw [← hE0_obj]
        rcases finStep_objVal_cases hm E0 p with heq | ⟨_, hbad, _⟩
        · exact heq
        · rw [hph0] at hbad; cases hbad
      by_cases hdiff : (E0.objVal j0 != buf0 j0) = true
      · have hE1_ph : (E1.procState p).phase = .collect1 ⟨0, hpos⟩ (fun _ => false) := by
          dsimp only [E1]; unfold DetAlgo.step; dsimp only [trackFinReadWrite1Algo]
          simp [hph0, hdiff, readWrite1ObjSpec, Function.update_self]
        obtain ⟨t, ht⟩ := h_from_zero E1 (β ++ [p]) hE1_eq hE1_ph
          (fun w => by rw [hE1_obj]; have := hhor0 w; omega)
          ⟨⟨0, hm⟩, fun w _ => by rw [hE1_obj]; exact hhor0 w⟩
        exact ⟨1 + t, by rw [List.replicate_add, DetAlgo.exec_append, List.replicate_one,
          DetAlgo.exec_cons, DetAlgo.exec_nil]; exact ht⟩
      · by_cases hj : j0.val + 1 < m * (K + 1)
        · have hE1_ph : (E1.procState p).phase = .collect2 ⟨j0.val + 1, hj⟩ buf0 := by
            dsimp only [E1]; unfold DetAlgo.step; dsimp only [trackFinReadWrite1Algo]
            simp [hph0, hdiff, hj, readWrite1ObjSpec, Function.update_self]
          obtain ⟨t, ht⟩ := ih E1 (β ++ [p]) ⟨j0.val + 1, hj⟩ buf0 (by dsimp; omega)
            hE1_eq hE1_obj hE1_ph
          exact ⟨1 + t, by rw [List.replicate_add, DetAlgo.exec_append, List.replicate_one,
            DetAlgo.exec_cons, DetAlgo.exec_nil]; exact ht⟩
        · by_cases hlead : hasLeadTwo (finTrackCount buf0) (E0.procState p).pref = true
          · refine ⟨1, ?_⟩
            rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]
            rw [show (trackFinReadWrite1Algo n m K hm).decided =
              fun s => match s.phase with | TrackFinPhase.done o => some o | _ => none from rfl]
            dsimp only; change (match (E1.procState p).phase with
              | TrackFinPhase.done o => some o | _ => none).isSome = true
            dsimp only [E1]; unfold DetAlgo.step; dsimp only [trackFinReadWrite1Algo]
            simp [hph0, hdiff, hj, hlead, readWrite1ObjSpec, Function.update_self]
          · have hE1_nsat : (E1.procState p).phase ≠ .saturated :=
              h_not_sat E1 (β ++ [p]) hE1_eq (fun w => by rw [hE1_obj]; exact hhor w)
            have hE1_pw : ∃ idx : Fin (K + 1), (E1.procState p).phase = .poisedWrite idx := by
              have hst : (E1.procState p).phase =
                  let c := finTrackCount buf0
                  let newPref := if c (E0.procState p).pref = finMax c then
                    (E0.procState p).pref else pickMaxIdx hm c
                  if hcap : c newPref < K + 1 then TrackFinPhase.poisedWrite ⟨c newPref, hcap⟩
                  else TrackFinPhase.saturated := by
                dsimp only [E1]; unfold DetAlgo.step; dsimp only [trackFinReadWrite1Algo]
                simp [hph0, hdiff, hj, hlead, readWrite1ObjSpec, Function.update_self]
                split_ifs <;> rfl
              rw [hst] at hE1_nsat ⊢
              dsimp only at hE1_nsat ⊢
              split_ifs at hE1_nsat ⊢ with hcap
              · exact ⟨_, rfl⟩
              · exact absurd rfl hE1_nsat
              · exact ⟨_, rfl⟩
              · exact absurd rfl hE1_nsat
            rcases hE1_pw with ⟨idx, hE1_ph⟩
            obtain ⟨t, ht⟩ := hstep_pw_zero E1 (β ++ [p]) idx hE1_eq hE1_obj hE1_ph
            exact ⟨1 + t, by rw [List.replicate_add, DetAlgo.exec_append, List.replicate_one,
              DetAlgo.exec_cons, DetAlgo.exec_nil]; exact ht⟩
  cases hph : (C0.procState p).phase with
  | done out =>
    refine ⟨0, ?_⟩
    rw [List.replicate_zero, DetAlgo.exec_nil, show (trackFinReadWrite1Algo n m K hm).decided =
      fun s => match s.phase with | TrackFinPhase.done o => some o | _ => none from rfl]
    dsimp only; rw [hph]; rfl
  | saturated => exact absurd hph (h_not_sat C0 α rfl hhor)
  | poisedWrite idx => exact hstep_pw_zero C0 α idx rfl rfl hph
  | collect2 j buf => exact h_collect2 (m * (K + 1)) C0 α j buf (by omega) rfl rfl hph
  | collect1 j buf =>
    obtain ⟨t₁, buf', ht1_obj, _, ht1_ph⟩ := trackFin_solo_collect1_reach_collect2 hm C0 p
      (m * (K + 1)) j buf (by omega) hph
    let C1 := (trackFinReadWrite1Algo n m K hm).exec C0 (List.replicate t₁ p)
    have hC1_eq : C1 = (trackFinReadWrite1Algo n m K hm).exec
        ((trackFinReadWrite1Algo n m K hm).initConfig inp) (α ++ List.replicate t₁ p) := by
      rw [DetAlgo.exec_append]
    obtain ⟨t₂, ht2⟩ := h_collect2 (m * (K + 1)) C1 (α ++ List.replicate t₁ p) ⟨0, hpos⟩ buf'
      (by omega) hC1_eq ht1_obj ht1_ph
    exact ⟨t₁ + t₂, by rw [List.replicate_add, DetAlgo.exec_append]; exact ht2⟩

/-- `trackFinReadTasAlgo` satisfies unconditional `1`-agreement (`KAgreement 1`) for every
finite capacity `K`. -/
theorem trackFinReadTasAlgo_agreement (n m K : ℕ) (hm : 1 ≤ m) :
    (trackFinReadTasAlgo n m K hm).KAgreement 1 := by
  intro inp α
  have hsim := readWrite1FinToTas_exec (trackFinReadWrite1Algo n m K hm)
    ((trackFinReadWrite1Algo n m K hm).initConfig inp) α
  have hinit : (trackFinReadTasAlgo n m K hm).initConfig inp =
      ⟨((trackFinReadWrite1Algo n m K hm).initConfig inp).objVal,
       ((trackFinReadWrite1Algo n m K hm).initConfig inp).procState⟩ := rfl
  have hset : (trackFinReadTasAlgo n m K hm).decidedSet
      ((trackFinReadTasAlgo n m K hm).exec ((trackFinReadTasAlgo n m K hm).initConfig inp) α) =
      (trackFinReadWrite1Algo n m K hm).decidedSet
        ((trackFinReadWrite1Algo n m K hm).exec
          ((trackFinReadWrite1Algo n m K hm).initConfig inp) α) := by
    ext v; rw [DetAlgo.mem_decidedSet_iff, DetAlgo.mem_decidedSet_iff, hinit]
    change (∃ p, (trackFinReadWrite1Algo n m K hm).decided
      (((readWrite1FinToTas (trackFinReadWrite1Algo n m K hm)).exec
        ⟨((trackFinReadWrite1Algo n m K hm).initConfig inp).objVal,
         ((trackFinReadWrite1Algo n m K hm).initConfig inp).procState⟩ α).procState p) = some v) ↔ _
    rw [hsim]
  rw [hset]; exact trackFinReadWrite1Algo_agreement n m K hm inp α

/-- `trackFinReadTasAlgo` satisfies unconditional strong validity for every finite `K`. -/
theorem trackFinReadTasAlgo_validity (n m K : ℕ) (hm : 1 ≤ m) :
    (trackFinReadTasAlgo n m K hm).Validity := by
  intro inp α p v hv
  dsimp only [trackFinReadTasAlgo] at hv
  have hsim := readWrite1FinToTas_exec (trackFinReadWrite1Algo n m K hm)
    ((trackFinReadWrite1Algo n m K hm).initConfig inp) α
  have hinit : (readWrite1FinToTas (trackFinReadWrite1Algo n m K hm)).initConfig inp =
      ⟨((trackFinReadWrite1Algo n m K hm).initConfig inp).objVal,
       ((trackFinReadWrite1Algo n m K hm).initConfig inp).procState⟩ := rfl
  rw [hinit, hsim] at hv
  exact trackFinReadWrite1Algo_validity n m K hm inp α p v hv

/-- Horizon-bounded solo termination for `trackFinReadTasAlgo`. -/
theorem trackFinReadTasAlgo_horizon_solo (n m K : ℕ) (hm : 1 ≤ m)
    {C : DetConfig (trackFinReadTasAlgo n m K hm)}
    (hreach : (trackFinReadTasAlgo n m K hm).Reachable C)
    (hhor : ∀ w : Fin m, finTrackCount C.objVal w + 2 ≤ K + 1) (p : Fin n) :
    ∃ t : ℕ, ((trackFinReadTasAlgo n m K hm).decided
      (((trackFinReadTasAlgo n m K hm).exec C (List.replicate t p)).procState p)).isSome := by
  rcases hreach with ⟨inp, α, rfl⟩
  have hsim := readWrite1FinToTas_exec (trackFinReadWrite1Algo n m K hm)
    ((trackFinReadWrite1Algo n m K hm).initConfig inp) α
  let C0 := (trackFinReadWrite1Algo n m K hm).exec
    ((trackFinReadWrite1Algo n m K hm).initConfig inp) α
  have hinit : (readWrite1FinToTas (trackFinReadWrite1Algo n m K hm)).initConfig inp =
      ⟨((trackFinReadWrite1Algo n m K hm).initConfig inp).objVal,
       ((trackFinReadWrite1Algo n m K hm).initConfig inp).procState⟩ := rfl
  have hcfg : (trackFinReadTasAlgo n m K hm).exec
      ((trackFinReadTasAlgo n m K hm).initConfig inp) α = ⟨C0.objVal, C0.procState⟩ := by
    dsimp only [trackFinReadTasAlgo]; rw [hinit, hsim]
  have hhor0 : ∀ w : Fin m, finTrackCount C0.objVal w + 2 ≤ K + 1 := by
    intro w; have := hhor w; rwa [hcfg] at this
  obtain ⟨t, ht⟩ := trackFinReadWrite1Algo_horizon_solo n m K hm ⟨inp, α, rfl⟩ hhor0 p
  refine ⟨t, ?_⟩
  have hsim2 := readWrite1FinToTas_exec (trackFinReadWrite1Algo n m K hm) C0 (List.replicate t p)
  dsimp only [trackFinReadTasAlgo]
  rw [show (readWrite1FinToTas (trackFinReadWrite1Algo n m K hm)).exec
      ((readWrite1FinToTas (trackFinReadWrite1Algo n m K hm)).initConfig inp) α =
      ⟨C0.objVal, C0.procState⟩ from hcfg, hsim2]
  exact ht

/-- **Theorem 9.3 (EGSZ 2016/2020):**
1. Over unbounded addresses (`Fin m × ℕ`), obstruction-free `Fin m`-valued consensus is solvable
   for all `n ≥ 1, m ≥ 1` using either `{read, write(1)}` (`readWrite1ObjSpec`) or `{read, TAS}`
   (`readTasObjSpec`).
2. For every finite capacity `K`, `trackFinReadWrite1Algo n m K hm` and `trackFinReadTasAlgo n m K hm`
   use `m * (K + 1)` shared objects with an unconditionally ABA-free (`IsABAFree`) effective write
   history linearized via `HelmiHPW11TimestampModelCore.doubleCollect_linearizable`, satisfying
   unconditional `1`-agreement, unconditional strong validity, and solo termination from every
   reachable configuration satisfying the two-slot prefix horizon `finTrackCount C.objVal w + 2 ≤ K + 1`. -/
theorem theorem93_unbounded_readWrite1_and_readTas (n m : ℕ) (hm : 1 ≤ m) :
    (trackInfReadWrite1Algo n m hm).SolvesOFConsensus ∧
    (trackInfReadTasAlgo n m hm).SolvesOFConsensus ∧
    ∀ K : ℕ,
      (trackFinReadWrite1Algo n m K hm).KAgreement 1 ∧
      (trackFinReadWrite1Algo n m K hm).Validity ∧
      (trackFinReadTasAlgo n m K hm).KAgreement 1 ∧
      (trackFinReadTasAlgo n m K hm).Validity ∧
      (∀ (inp : Fin n → Fin m) (α : List (Fin n)),
        IsABAFree (fun _ => false) (effWriteHistory K hm inp α)) ∧
      (∀ C, (trackFinReadWrite1Algo n m K hm).Reachable C →
        (∀ w : Fin m, finTrackCount C.objVal w + 2 ≤ K + 1) →
        ∀ p : Fin n, ∃ t : ℕ, ((trackFinReadWrite1Algo n m K hm).decided
          (((trackFinReadWrite1Algo n m K hm).exec C (List.replicate t p)).procState p)).isSome) ∧
      (∀ C, (trackFinReadTasAlgo n m K hm).Reachable C →
        (∀ w : Fin m, finTrackCount C.objVal w + 2 ≤ K + 1) →
        ∀ p : Fin n, ∃ t : ℕ, ((trackFinReadTasAlgo n m K hm).decided
          (((trackFinReadTasAlgo n m K hm).exec C (List.replicate t p)).procState p)).isSome) :=
  ⟨trackInfReadWrite1Algo_solves n m hm, trackInfReadTasAlgo_solves n m hm, fun K =>
    ⟨trackFinReadWrite1Algo_agreement n m K hm, trackFinReadWrite1Algo_validity n m K hm,
     trackFinReadTasAlgo_agreement n m K hm, trackFinReadTasAlgo_validity n m K hm,
     fun inp α => effWriteHistory_abaFree hm inp α,
     fun _ hreach hhor p => trackFinReadWrite1Algo_horizon_solo n m K hm hreach hhor p,
     fun _ hreach hhor p => trackFinReadTasAlgo_horizon_solo n m K hm hreach hhor p⟩⟩

end FiniteTrackConsensus

/-! ## Unary Designated-Slot Round Lifting (`Theorem 9.4`, excluding `[Bow11]`) -/

section UnaryRoundLift

/-- Algebraic witness certifying that an `ObjSpec` supports a `0`-BB `n`-bit unary
designated slot: a Boolean-valued state predicate `isTrue` that starts `false`, a
state-preserving read `readOp`, and a write-`true` operation `setTrueOp`. -/
structure UnarySlotWitness (slotObj : ObjSpec) where
  isTrue : slotObj.Dom → Bool
  toBoolResp : slotObj.Resp → Bool
  readOp : slotObj.Op
  setTrueOp : slotObj.Op
  init_false : isTrue slotObj.init = false
  spec_read_dom : ∀ d : slotObj.Dom, (slotObj.spec d readOp).1 = d
  spec_read_resp : ∀ d : slotObj.Dom, toBoolResp (slotObj.spec d readOp).2 = isTrue d
  spec_setTrue : ∀ d : slotObj.Dom, isTrue (slotObj.spec d setTrueOp).1 = true

private structure UnarySlotWState (Val : Type) where
  val : Val
  done : Bool

private structure UnarySlotRState (n : ℕ) where
  idx : Fin n
  out : Option (Fin n)

/-- `n`-location unary designated-slot operations over any `UnarySlotWitness slotObj`
for `n ≥ 1` processes and `Val = Fin n`. -/
def unarySlotOps (n : ℕ) (hn : 1 ≤ n) {slotObj : ObjSpec}
    (w : UnarySlotWitness slotObj) : SlotOps n (Fin n) n slotObj where
  WState := UnarySlotWState (Fin n)
  RState := UnarySlotRState n
  initWrite := fun _ v => ⟨v, false⟩
  nextWriteAct := fun _ s => if s.done then none else some ⟨s.val, w.setTrueOp⟩
  stepWriteLocal := fun _ s => ⟨s.val, false⟩
  stepWriteObj := fun _ s _ _ => ⟨s.val, true⟩
  writeDone := fun s => s.done
  writeVal := fun s => s.val
  initRead := fun _ => ⟨⟨0, hn⟩, none⟩
  nextReadAct := fun _ s =>
    match s.out with
    | some _ => none
    | none => some ⟨s.idx, w.readOp⟩
  stepReadLocal := fun _ s => s
  stepReadObj := fun _ s j resp =>
    match s.out with
    | some v => ⟨s.idx, some v⟩
    | none =>
      if w.toBoolResp resp then ⟨s.idx, some j⟩
      else ⟨⟨(s.idx.val + 1) % n, Nat.mod_lt _ hn⟩, none⟩
  readOut := fun s => s.out

private def unaryDist {n : ℕ} (a b : Fin n) : ℕ :=
  if a.val ≤ b.val then b.val - a.val else n - a.val + b.val

private lemma unaryRead_step_const_mem {n : ℕ} (hn : 1 ≤ n) {slotObj : ObjSpec}
    (w : UnarySlotWitness slotObj) (p : Fin n) (s : UnarySlotRState n)
    (hs : s.out = none) (mem : Fin n → slotObj.Dom) :
    ((unarySlotOps n hn w).readStep p (s, mem)).2 = mem := by
  dsimp only [SlotOps.readStep, unarySlotOps]
  rw [hs]; dsimp only
  ext x; by_cases hx : x = s.idx
  · subst hx; rw [Function.update_self]; exact w.spec_read_dom _
  · rw [Function.update_of_ne hx]

private lemma unaryRead_solo_aux {n : ℕ} (hn : 1 ≤ n) {slotObj : ObjSpec}
    (w : UnarySlotWitness slotObj) (p : Fin n) (mem : Fin n → slotObj.Dom)
    (v : Fin n) (hv : w.isTrue (mem v) = true) :
    ∀ (k : ℕ) (s : UnarySlotRState n), unaryDist s.idx v ≤ k →
      ∃ t : ℕ,
        ((unarySlotOps n hn w).readOut
          (((unarySlotOps n hn w).readStep p)^[t] (s, mem)).1).isSome = true := by
  intro k
  induction k with
  | zero =>
    intro s hk
    cases hs : s.out with
    | some out => exact ⟨0, by simp [unarySlotOps, hs]⟩
    | none =>
      have hidx : s.idx = v := by
        dsimp only [unaryDist] at hk
        apply Fin.ext
        split_ifs at hk <;> omega
      refine ⟨1, ?_⟩
      simp only [Function.iterate_one, SlotOps.readStep, unarySlotOps, hs]
      have hhit : w.toBoolResp (slotObj.spec (mem s.idx) w.readOp).2 = true := by
        rw [w.spec_read_resp, hidx]; exact hv
      simp [hhit]
  | succ k ih =>
    intro s hk
    cases hs : s.out with
    | some out => exact ⟨0, by simp [unarySlotOps, hs]⟩
    | none =>
      by_cases hhit : w.toBoolResp (slotObj.spec (mem s.idx) w.readOp).2 = true
      · refine ⟨1, ?_⟩
        simp only [Function.iterate_one, SlotOps.readStep, unarySlotOps, hs]
        simp [hhit]
      · have hne : s.idx ≠ v := by
          intro heq
          rw [w.spec_read_resp, heq, hv] at hhit
          exact hhit rfl
        have hmem_eq : ((unarySlotOps n hn w).readStep p (s, mem)).2 = mem :=
          unaryRead_step_const_mem hn w p s hs mem
        let s1 : UnarySlotRState n := ⟨⟨(s.idx.val + 1) % n, Nat.mod_lt _ hn⟩, none⟩
        have hs1_eq : ((unarySlotOps n hn w).readStep p (s, mem)).1 = s1 := by
          dsimp only [SlotOps.readStep, unarySlotOps]
          rw [hs]; dsimp only
          simp only [hhit, Bool.false_eq_true, ↓reduceIte]; rfl
        have hdist : unaryDist s1.idx v ≤ k := by
          have hne_val : s.idx.val ≠ v.val := fun h => hne (Fin.ext h)
          have hlt1 := s.idx.isLt
          have hltv := v.isLt
          rcases Nat.lt_or_ge (s.idx.val + 1) n with hlt | hge
          · have hv1 : s1.idx.val = s.idx.val + 1 := Nat.mod_eq_of_lt hlt
            dsimp only [unaryDist] at hk ⊢; rw [hv1]
            split_ifs at hk ⊢ <;> omega
          · have hwrap : s.idx.val + 1 = n := by omega
            have hv1 : s1.idx.val = 0 := by dsimp only [s1]; rw [hwrap, Nat.mod_self]
            dsimp only [unaryDist] at hk ⊢; rw [hv1]
            split_ifs at hk ⊢ <;> omega
        obtain ⟨t, ht⟩ := ih s1 hdist
        refine ⟨t + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have hpair : (unarySlotOps n hn w).readStep p (s, mem) = (s1, mem) :=
          Prod.ext hs1_eq hmem_eq
        rw [hpair]; exact ht

/-- Verified `n`-bit unary designated-slot implementation over any `UnarySlotWitness slotObj`
for `n ≥ 1` processes and `Val = Fin n`. -/
def unarySlotImpl (n : ℕ) (hn : 1 ≤ n) {slotObj : ObjSpec}
    (w : UnarySlotWitness slotObj) : DesignatedSlotImpl n (Fin n) n slotObj where
  ops := unarySlotOps n hn w
  SlotInv := fun P mem hw =>
    if hw then
      (∃ v : Fin n, w.isTrue (mem v) = true) ∧
      (∀ j : Fin n, w.isTrue (mem j) = true → P j)
    else
      ∀ j : Fin n, w.isTrue (mem j) = false
  readOut_init := fun _ => rfl
  readOut_mono_local := fun _ _ _ h => h
  readOut_mono_obj := fun _ s _ _ _ h => by
    dsimp only [unarySlotOps] at h ⊢
    cases hs : s.out with
    | none => rw [hs] at h; cases h
    | some v => rw [hs] at h; exact h
  writeDone_init := fun _ _ => rfl
  writeVal_init := fun _ _ => rfl
  writeVal_local := fun _ _ => rfl
  writeVal_obj := fun _ _ _ _ => rfl
  slotInv_init := fun _ => by
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact fun _ => w.init_false
  slotInv_mono := fun {_ _ _ hw} hp hinv => by
    cases hw
    · exact hinv
    · exact ⟨hinv.1, fun j hj => hp j (hinv.2 j hj)⟩
  slotInv_write_local := fun {_ _ _ _ _} _ hinv => by
    simp only [unarySlotOps, Bool.or_false]; exact hinv
  slotInv_write_obj := fun {_ _ hw _ s _ _} hp hinv hact => by
    dsimp only [unarySlotOps] at hact ⊢
    split_ifs at hact
    injection hact with hsig; cases hsig
    simp only [Bool.or_true, ↓reduceIte]
    refine ⟨⟨s.val, by rw [Function.update_self]; exact w.spec_setTrue _⟩, fun j hj => ?_⟩
    by_cases hjs : j = s.val
    · subst hjs; exact hp
    · rw [Function.update_of_ne hjs] at hj
      cases hw
      · simp only [Bool.false_eq_true, ↓reduceIte] at hinv
        rw [hinv j] at hj; cases hj
      · simp only [↓reduceIte] at hinv
        exact hinv.2 j hj
  slotInv_read_obj := fun {_ mem _ s j op} hinv hact => by
    dsimp only [unarySlotOps] at hact ⊢
    cases hout : s.out with
    | some _ => rw [hout] at hact; cases hact
    | none =>
      rw [hout] at hact
      injection hact with hsig; cases hsig
      have hdom : (slotObj.spec (mem s.idx) w.readOp).1 = mem s.idx := w.spec_read_dom _
      have hupd : Function.update mem s.idx (slotObj.spec (mem s.idx) w.readOp).1 = mem := by
        ext x; by_cases hx : x = s.idx
        · subst hx; rw [Function.update_self, hdom]
        · rw [Function.update_of_ne hx]
      rw [hupd]
      refine ⟨hinv, fun u hu => ?_⟩
      simp only [↓reduceIte] at hinv hu
      by_cases hresp : w.toBoolResp (slotObj.spec (mem s.idx) w.readOp).2 = true
      · simp only [hresp, ↓reduceIte] at hu
        injection hu with hueq; subst hueq
        rw [w.spec_read_resp] at hresp
        exact hinv.2 s.idx hresp
      · simp only [hresp, Bool.false_eq_true, ↓reduceIte] at hu
        cases hu
  slotInv_read_local := fun {_ _ _ s} _ hnone u hu => by
    simp only [unarySlotOps] at hnone hu; rw [hnone] at hu; cases hu
  write_solo_term := fun _ _ s _ _ _ _ => by
    by_cases hd : s.done = true
    · exact ⟨0, by simpa [unarySlotOps] using hd⟩
    · exact ⟨1, by simp [SlotOps.writeStep, unarySlotOps, Bool.eq_false_of_not_eq_true hd]⟩
  read_solo_term := fun _ p s mem hinv => by
    simp only [↓reduceIte] at hinv
    rcases hinv.1 with ⟨v, hv⟩
    exact unaryRead_solo_aux hn w p mem v hv (unaryDist s.idx v) s le_rfl

/-- Canonical `UnarySlotWitness` for `{read, write(0), write(1)}` (`readWrite01ObjSpec`). -/
def readWrite01UnaryWitness : UnarySlotWitness readWrite01ObjSpec where
  isTrue := id
  toBoolResp := id
  readOp := .read
  setTrueOp := .write true
  init_false := rfl
  spec_read_dom := fun _ => rfl
  spec_read_resp := fun _ => rfl
  spec_setTrue := fun _ => rfl

/-- Canonical `UnarySlotWitness` for `{read, TAS, reset}` (`readTasResetObjSpec`). -/
def readTasResetUnaryWitness : UnarySlotWitness readTasResetObjSpec where
  isTrue := id
  toBoolResp := id
  readOp := .read
  setTrueOp := .tas
  init_false := rfl
  spec_read_dom := fun _ => rfl
  spec_read_resp := fun _ => rfl
  spec_setTrue := fun _ => rfl

/-- Verified `n`-bit unary designated slot over `{read, write(0), write(1)}`. -/
def readWrite01UnarySlot (n : ℕ) (hn : 1 ≤ n) :
    DesignatedSlotImpl n (Fin n) n readWrite01ObjSpec :=
  unarySlotImpl n hn readWrite01UnaryWitness

/-- Verified `n`-bit unary designated slot over `{read, TAS, reset}`. -/
def readTasResetUnarySlot (n : ℕ) (hn : 1 ≤ n) :
    DesignatedSlotImpl n (Fin n) n readTasResetObjSpec :=
  unarySlotImpl n hn readTasResetUnaryWitness

/-- **Theorem 9.4 (General unary designated-slot lift):** Any `n`-process obstruction-free
binary consensus algorithm over `c` objects (`binObj`) combined with a `UnarySlotWitness slotObj`
lifts to `n`-valued obstruction-free consensus over
`(c + 2 * n) * ⌈log₂ n⌉ - 2 * n` objects (`liftObjSpec (Nat.clog 2 n) c n binObj slotObj`). -/
theorem theorem94_unary_slot_lift_general (n c : ℕ) (hn : 1 ≤ n)
    {binObj : Fin c → ObjSpec} {slotObj : ObjSpec}
    (binAlgo : DetAlgo n c binObj Bool Bool) (hA : binAlgo.SolvesOFBinaryConsensus)
    (w : UnarySlotWitness slotObj) :
    ∃ algo : DetAlgo n ((c + 2 * n) * Nat.clog 2 n - 2 * n)
      (liftObjSpec (Nat.clog 2 n) c n binObj slotObj) (Fin n) (Fin n),
      SolvesOFConsensus algo :=
  lemma52_binary_to_m_valued_lift n n c n hn binAlgo (unarySlotImpl n hn w) hA

/-- **Theorem 9.4 (Homogeneous unary designated-slot lift, EGSZ 2016/2020, excluding `[Bow11]`):**
Given an `n`-process obstruction-free binary consensus algorithm over `c` copies of `slotObj`
and a `UnarySlotWitness slotObj`, `n` processes solve obstruction-free `n`-valued consensus
using `(c + 2 * n) * ⌈log₂ n⌉ - 2 * n` copies of `slotObj`. -/
theorem theorem94_unary_slot_lift (n c : ℕ) (hn : 1 ≤ n) {slotObj : ObjSpec}
    (binAlgo : DetAlgo n c (fun _ => slotObj) Bool Bool) (hA : binAlgo.SolvesOFBinaryConsensus)
    (w : UnarySlotWitness slotObj) :
    ∃ algo : DetAlgo n ((c + 2 * n) * Nat.clog 2 n - 2 * n)
      (fun _ => slotObj) (Fin n) (Fin n),
      SolvesOFConsensus algo := by
  obtain ⟨algo, hsol⟩ := theorem94_unary_slot_lift_general n c hn binAlgo hA w
  have hObj : liftObjSpec (Nat.clog 2 n) c n (fun _ => slotObj) slotObj =
      (fun _ => slotObj) := by
    ext i; dsimp [liftObjSpec]; split_ifs <;> rfl
  rw [← hObj]; exact ⟨algo, hsol⟩

/-- **Theorem 9.4 (`{read, write(0), write(1)}` lift, excluding `[Bow11]`):** Any `c`-object
binary obstruction-free consensus algorithm over `readWrite01ObjSpec` lifts to an `n`-valued
algorithm over `(c + 2 * n) * ⌈log₂ n⌉ - 2 * n` copies of `readWrite01ObjSpec`. -/
theorem theorem94_readWrite01_lift (n c : ℕ) (hn : 1 ≤ n)
    (binAlgo : DetAlgo n c (fun _ => readWrite01ObjSpec) Bool Bool)
    (hA : binAlgo.SolvesOFBinaryConsensus) :
    ∃ algo : DetAlgo n ((c + 2 * n) * Nat.clog 2 n - 2 * n)
      (fun _ => readWrite01ObjSpec) (Fin n) (Fin n),
      SolvesOFConsensus algo :=
  theorem94_unary_slot_lift n c hn binAlgo hA readWrite01UnaryWitness

/-- **Theorem 9.4 (`{read, TAS, reset}` lift, excluding `[Bow11]`):** Any `c`-object
binary obstruction-free consensus algorithm over `readTasResetObjSpec` lifts to an `n`-valued
algorithm over `(c + 2 * n) * ⌈log₂ n⌉ - 2 * n` copies of `readTasResetObjSpec`. -/
theorem theorem94_readTasReset_lift (n c : ℕ) (hn : 1 ≤ n)
    (binAlgo : DetAlgo n c (fun _ => readTasResetObjSpec) Bool Bool)
    (hA : binAlgo.SolvesOFBinaryConsensus) :
    ∃ algo : DetAlgo n ((c + 2 * n) * Nat.clog 2 n - 2 * n)
      (fun _ => readTasResetObjSpec) (Fin n) (Fin n),
      SolvesOFConsensus algo :=
  theorem94_unary_slot_lift n c hn binAlgo hA readTasResetUnaryWitness

end UnaryRoundLift

end PNP.EllenGS16UnarySlotTheorem
