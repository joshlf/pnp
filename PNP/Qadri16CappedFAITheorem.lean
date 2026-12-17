/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import PNP.Ovens23SwapModelCore
import PNP.Qadri16AsyncObjectModelCore
import PNP.Qadri16TraceExtractionCore
import PNP.Qadri16CompositionalCore
import PNP.Qadri16ConsensusReductionCore
import PNP.Qadri16QrTournamentTheorem

/-!
# Capped Fetch-and-Increment from `Q_0` (Qadri 2016, Section 3.1)

Wait-free linearizable implementation of capped fetch-and-increment (`cappedFAIObjSpec r`) from `r`
instances of `Q_0` (`qrObjSpec 0 n`), eliminating any external fetch-and-increment assumption for
Qadri's `Q_r` consensus-hierarchy construction:
- Ammar Qadri, *"m-Consensus Objects Are Pretty Powerful"*, OPODIS 2016, LIPIcs Vol. 70,
  Art. 27 (`https://doi.org/10.4230/LIPIcs.OPODIS.2016.27`);
- Journal version in *Theoretical Computer Science* 826–827 (2020), pp. 2–11
  (`https://doi.org/10.1016/j.tcs.2018.02.004`).

## Contents

- `CappedFAIState`, `cappedFAIImpl`, `cappedFAIImpl_boundedWaitFreeLinImpl` (`B = r + 1 ≤ r + 2`).
-/

set_option autoImplicit false

namespace PNP.Qadri16CappedFAITheorem

open PNP.Ovens23SwapModelCore
open PNP.Qadri16AsyncObjectModelCore
open PNP.Qadri16TraceExtractionCore
open PNP.Qadri16CompositionalCore
open PNP.Qadri16ConsensusReductionCore
open PNP.Qadri16QrTournamentTheorem

/-! ## Section 2: Capped Fetch-and-Increment from `Q_0` Objects -/

section CappedFetchAndIncrement

/-- Per-invocation local state of `cappedFAIImpl r n`. -/
inductive CappedFAIState (r : ℕ) where
  | run (idx : ℕ) : CappedFAIState r
  | done (val : ℕ) : CappedFAIState r
  deriving DecidableEq, Repr

/-- Wait-free linearizable implementation of `cappedFAIObjSpec r` on `n` processes from `r`
instances of `Q_0` (`qrObjSpec 0 n`). For `r = 0`, one local step returns `1`; for `r ≥ 1`, each
invocation sequentially calls `q[idx].compete p` for `0 ≤ idx < r`, returning `idx + 1` on `true`
or `r + 1` once all `r` `Q_0` objects have been lost. -/
def cappedFAIImpl (r n : ℕ) :
    ObjImpl n r (fun _ => qrObjSpec 0 n) (cappedFAIObjSpec r) where
  State := CappedFAIState r
  startOp := fun _ _ => .run 0
  result := fun st =>
    match st with
    | .run _ => none
    | .done v => some v
  nextAct := fun p st =>
    match st with
    | .run idx =>
      if h : idx < r then some ⟨⟨idx, h⟩, QrOp.compete p⟩ else none
    | .done _ => none
  stepLocal := fun _ st =>
    match st with
    | .run _ => .done (r + 1)
    | .done v => .done v
  stepObj := fun _ st _ resp =>
    match st with
    | .run idx =>
      match resp with
      | .compete true => .done (idx + 1)
      | .compete false => .run (idx + 1)
      | .query _ => .run (idx + 1)
    | .done v => .done v
  startOp_pending := fun _ _ => rfl

private def cfVal {r : ℕ} (v : (cappedFAIObjSpec r).Resp) : ℕ := v

@[simp] private theorem cfVal_eq (r : ℕ) (v : ℕ) : cfVal (r := r) v = v := rfl

private def cappedFAILpOfRec {r n : ℕ}
    (rec : OpRecord n (cappedFAIObjSpec r)) : Option (LPEntry (cappedFAIObjSpec r)) :=
  rec.retInfo.map fun (tRet, val) => ⟨tRet, ⟨rec.opId, (), val⟩⟩

private structure CappedFAIInv {r n : ℕ}
    (st : ImplTraceState (cappedFAIImpl r n)) (wonCount : ℕ) : Prop where
  trace : TraceInv (fun _ _ => True) st
  wonCount_le : wonCount ≤ r
  base_won_iff : ∀ j : Fin r, (st.baseVal j).winner.isSome ↔ j.val < wonCount
  proc_active : ∀ p inv, st.proc p = some inv →
    ∃ idx ≤ wonCount, inv.localSt = .run idx ∧ st.activeSteps p = idx
  ret_bounds : ∀ rec ∈ st.records, ∀ (t v : ℕ), rec.retInfo = some (t, v) →
    t < st.stepIdx ∧ 1 ≤ v ∧ v ≤ r + 1 ∧ (v ≤ r → v ≤ wonCount)
  ret_time_inj : ∀ rec1 ∈ st.records, ∀ rec2 ∈ st.records, ∀ (t v1 v2 : ℕ),
    rec1.retInfo = some (t, v1) → rec2.retInfo = some (t, v2) → rec1.opId = rec2.opId
  win_exists : ∀ v : ℕ, 1 ≤ v → v ≤ wonCount →
    ∃ rec ∈ st.records, ∃ t : ℕ, rec.retInfo = some (t, v)
  win_mono : ∀ rec1 ∈ st.records, ∀ rec2 ∈ st.records, ∀ (t1 t2 v1 v2 : ℕ),
    rec1.retInfo = some (t1, v1) → rec2.retInfo = some (t2, v2) →
    v1 ≤ r → v2 ≤ r → (v1 < v2 → t1 < t2) ∧ (v1 = v2 → rec1.opId = rec2.opId)
  overflow_after : ∀ rec ∈ st.records, ∀ t : ℕ, rec.retInfo = some (t, r + 1) →
    wonCount = r ∧ ∀ rec' ∈ st.records, ∀ (t' v' : ℕ),
      rec'.retInfo = some (t', v') → v' ≤ r → t' < t

private theorem cappedFAIInv_init (r n : ℕ) :
    CappedFAIInv (initTraceState (cappedFAIImpl r n)) 0 where
  trace := traceInv_init (cappedFAIImpl r n) (fun _ _ => True)
  wonCount_le := Nat.zero_le r
  base_won_iff := fun j => by simp [initTraceState, qrObjSpec]
  proc_active := fun _ _ h => by simp [initTraceState] at h
  ret_bounds := fun _ h => by simp [initTraceState] at h
  ret_time_inj := fun _ h => by simp [initTraceState] at h
  win_exists := fun _ h1 h2 => by omega
  win_mono := fun _ h => by simp [initTraceState] at h
  overflow_after := fun _ h => by simp [initTraceState] at h

private theorem cappedFAIInv_step {r n m : ℕ}
    {st : ImplTraceState (cappedFAIImpl r n)} (hinv : CappedFAIInv st m)
    {a : ImplAction n (cappedFAIObjSpec r)} (ha : ValidAction (fun _ _ => True) st a) :
    ∃ m' : ℕ, CappedFAIInv (stepTrace (cappedFAIImpl r n) st a) m' := by
  have htr' := traceInv_step hinv.trace ha
  rcases hinv with ⟨htr, hm, hwon, hproc, hretb, hinj, hex, hmono, hov⟩
  cases a with
  | invoke p op =>
    rcases ha with ⟨hp_none, _⟩
    rw [stepTrace_invoke_none (cappedFAIImpl r n) st p op hp_none]
    refine ⟨m, stepTrace_invoke_none (cappedFAIImpl r n) st p op hp_none ▸ htr',
      hm, hwon, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q inv hq
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
        subst hq; exact ⟨0, Nat.zero_le _, rfl, by simp [Function.update_self]⟩
      · simp only [Function.update_of_ne hqp] at hq ⊢; exact hproc q inv hq
    · intro rec hrec t v hrv
      rcases List.mem_append.1 hrec with hmem | hmem
      · obtain ⟨ht, h1, h2, h3⟩ := hretb rec hmem t v hrv
        exact ⟨Nat.lt_succ_of_lt ht, h1, h2, h3⟩
      · rcases List.mem_singleton.1 hmem with rfl; cases hrv
    · intro rec1 h1 rec2 h2 t v1 v2 hr1 hr2
      rcases List.mem_append.1 h1 with h1' | h1' <;> rcases List.mem_append.1 h2 with h2' | h2'
      · exact hinj rec1 h1' rec2 h2' t v1 v2 hr1 hr2
      · rcases List.mem_singleton.1 h2' with rfl; cases hr2
      · rcases List.mem_singleton.1 h1' with rfl; cases hr1
      · rcases List.mem_singleton.1 h1' with rfl; rcases List.mem_singleton.1 h2' with rfl; rfl
    · intro v hv1 hvm
      obtain ⟨rec, hrec, t, ht⟩ := hex v hv1 hvm
      exact ⟨rec, List.mem_append_left _ hrec, t, ht⟩
    · intro rec1 h1 rec2 h2 t1 t2 v1 v2 hr1 hr2 hv1 hv2
      rcases List.mem_append.1 h1 with h1' | h1' <;> rcases List.mem_append.1 h2 with h2' | h2'
      · exact hmono rec1 h1' rec2 h2' t1 t2 v1 v2 hr1 hr2 hv1 hv2
      · rcases List.mem_singleton.1 h2' with rfl; cases hr2
      · rcases List.mem_singleton.1 h1' with rfl; cases hr1
      · rcases List.mem_singleton.1 h1' with rfl; rcases List.mem_singleton.1 h2' with rfl; cases hr1
    · intro rec hrec t hr
      rcases List.mem_append.1 hrec with hmem | hmem
      · obtain ⟨hmr, hall⟩ := hov rec hmem t hr
        refine ⟨hmr, fun rec' hrec' t' v' hr' hv' => ?_⟩
        rcases List.mem_append.1 hrec' with hm' | hm'
        · exact hall rec' hm' t' v' hr' hv'
        · rcases List.mem_singleton.1 hm' with rfl; cases hr'
      · rcases List.mem_singleton.1 hmem with rfl; cases hr
  | step p =>
    have hpsome : (st.proc p).isSome = true := ha
    rw [Option.isSome_iff_exists] at hpsome
    rcases hpsome with ⟨inv, hpinv⟩
    obtain ⟨idx, hidx_le, hloc, hact⟩ := hproc p inv hpinv
    obtain ⟨_, rec0, hrec0, hrec0_id, hrec0_p, _, hrec0_ret⟩ := htr.proc_active p inv hpinv
    have heq_rec : ∀ rec ∈ st.records, rec.opId = inv.opId → rec = rec0 :=
      fun rec hrec hid => opRecord_eq_of_opId_eq htr.records_nodup hrec hrec0 (hid.trans hrec0_id.symm)
    by_cases hlt : idx < r
    · let j : Fin r := ⟨idx, hlt⟩
      have hna : (cappedFAIImpl r n).nextAct p inv.localSt = some ⟨j, QrOp.compete p⟩ := by
        simp [cappedFAIImpl, hloc, hlt, j]
      cases hwin : (st.baseVal j).winner with
      | none =>
        have hnotlt : ¬ j.val < m := by
          intro hj; have hs := (hwon j).2 hj; rw [hwin] at hs; simp at hs
        have hidx_eq : idx = m := by dsimp [j] at hnotlt; omega
        have hres_spec : ((qrObjSpec 0 n).spec (st.baseVal j) (QrOp.compete p)) =
            (⟨some p, (st.baseVal j).queriesUsed⟩, .compete true) := by
          simp [qrObjSpec, hwin]
        have hsAfter : (cappedFAIImpl r n).stepObj p inv.localSt j (QrResp.compete true) =
            .done (idx + 1) := by
          simp [cappedFAIImpl, hloc]
        let sAfter := (cappedFAIImpl r n).stepObj p inv.localSt j
          ((qrObjSpec 0 n).spec (st.baseVal j) (QrOp.compete p)).2
        have hsAfter' : sAfter = .done (idx + 1) := by
          dsimp [sAfter]; rw [hres_spec]; exact hsAfter
        have hstep_eq : stepTrace (cappedFAIImpl r n) st (.step p) =
            { stepIdx := st.stepIdx + 1
              baseVal := fun o' => if o' = j then
                (⟨some p, (st.baseVal j).queriesUsed⟩ : QrState n)
                else st.baseVal o'
              proc := Function.update st.proc p none
              activeSteps := Function.update st.activeSteps p 0
              records := st.records.map (completeRec inv.opId st.stepIdx ((idx + 1 : ℕ) : ℕ))
              log := st.log ++ [.objStep st.stepIdx inv.opId p j (QrOp.compete p) (.compete true)
                inv.localSt (.done (idx + 1)) (some (idx + 1))] } := by
          simp only [stepTrace, hpinv, hna]
          have h1 : ((qrObjSpec 0 n).spec (st.baseVal j) (QrOp.compete p)) =
              (⟨some p, (st.baseVal j).queriesUsed⟩, .compete true) := hres_spec
          rw [h1]
          simp only [cappedFAIImpl, hloc]
          congr 1
          funext o'
          by_cases ho : o' = j
          · subst ho; simp; rfl
          · simp [ho]
        rw [hstep_eq]
        refine ⟨m + 1, hstep_eq ▸ htr', by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j'
          dsimp only
          by_cases hj' : j' = j
          · subst hj'
            simp [j, hidx_eq]
          · simp only [hj', ↓reduceIte]
            rw [hwon j']; dsimp [j] at hj' ⊢
            have hne : j'.val ≠ idx := fun h => hj' (Fin.ext h)
            omega
        · intro q invq hq
          dsimp only at hq ⊢
          by_cases hqp : q = p
          · subst hqp; simp at hq
          · have h1 : Function.update st.proc p none q = st.proc q := by
              simp [Function.update, hqp]
            have h2 : Function.update st.activeSteps p 0 q = st.activeSteps q := by
              simp [Function.update, hqp]
            rw [h1] at hq
            obtain ⟨iq, hiq, hlocq, hactq⟩ := hproc q invq hq
            exact ⟨iq, Nat.le_succ_of_le hiq, hlocq, by simp [h2, hactq]⟩
        · intro rec hrec t v hrv
          dsimp only at hrec
          rw [List.mem_map] at hrec
          rcases hrec with ⟨recOld, hrecOld, rfl⟩
          by_cases hid : recOld.opId = inv.opId
          · simp only [completeRec, hid, ↓reduceIte] at hrv
            have h_eq := Option.some.inj hrv
            have ht : t = st.stepIdx := by cases h_eq; rfl
            have hv : v = idx + 1 := by cases h_eq; rfl
            subst ht; subst hv
            exact ⟨Nat.lt_succ_self _, by omega, by omega, fun _ => by omega⟩
          · simp only [completeRec, hid, ↓reduceIte] at hrv
            obtain ⟨ht, h1, h2, h3⟩ := hretb recOld hrecOld t v hrv
            exact ⟨Nat.lt_succ_of_lt ht, h1, h2, fun hvr => Nat.le_succ_of_le (h3 hvr)⟩
        · intro rec1 h1 rec2 h2 t v1 v2 hr1 hr2
          dsimp only at h1 h2
          rw [List.mem_map] at h1 h2
          rcases h1 with ⟨r1, hr1m, rfl⟩; rcases h2 with ⟨r2, hr2m, rfl⟩
          by_cases hid1 : r1.opId = inv.opId <;> by_cases hid2 : r2.opId = inv.opId
          · simp only [completeRec, hid1, hid2, ↓reduceIte]
          · simp only [completeRec, hid1, ↓reduceIte] at hr1
            simp only [completeRec, hid2, ↓reduceIte] at hr2
            have ht1 : t = st.stepIdx := by cases hr1; rfl
            have ht2 := (hretb r2 hr2m t v2 hr2).1
            omega
          · simp only [completeRec, hid1, ↓reduceIte] at hr1
            simp only [completeRec, hid2, ↓reduceIte] at hr2
            have ht2 : t = st.stepIdx := by cases hr2; rfl
            have ht1 := (hretb r1 hr1m t v1 hr1).1
            omega
          · simp only [completeRec, hid1, hid2, ↓reduceIte] at hr1 hr2 ⊢
            exact hinj r1 hr1m r2 hr2m t v1 v2 hr1 hr2
        · intro v hv1 hvm
          dsimp only
          by_cases hv : v = m + 1
          · subst hv
            refine ⟨completeRec inv.opId st.stepIdx ((idx + 1 : ℕ) : ℕ) rec0,
              List.mem_map_of_mem hrec0, st.stepIdx, ?_⟩
            simp only [completeRec, hrec0_id, ↓reduceIte, hidx_eq]; rfl
          · obtain ⟨recOld, hrecOld, tOld, hretOld⟩ := hex v hv1 (by omega)
            have hne : recOld.opId ≠ inv.opId := by
              intro hid; have heq := heq_rec recOld hrecOld hid
              rw [heq, hrec0_ret] at hretOld; cases hretOld
            refine ⟨completeRec inv.opId st.stepIdx ((idx + 1 : ℕ) : ℕ) recOld,
              List.mem_map_of_mem hrecOld, tOld, ?_⟩
            simp only [completeRec, hne, ↓reduceIte]; exact hretOld
        · intro rec1 h1 rec2 h2 t1 t2 v1 v2 hr1 hr2 hv1 hv2
          dsimp only at h1 h2
          rw [List.mem_map] at h1 h2
          rcases h1 with ⟨r1, hr1m, rfl⟩; rcases h2 with ⟨r2, hr2m, rfl⟩
          by_cases hid1 : r1.opId = inv.opId <;> by_cases hid2 : r2.opId = inv.opId
          · simp only [completeRec, hid1, ↓reduceIte] at hr1
            simp only [completeRec, hid2, ↓reduceIte] at hr2
            have h1e := Option.some.inj hr1
            have h2e := Option.some.inj hr2
            have hv1e : v1 = idx + 1 := by cases h1e; rfl
            have hv2e : v2 = idx + 1 := by cases h2e; rfl
            exact ⟨fun h => False.elim (by omega), fun _ => by
              simp only [completeRec, hid1, hid2, ↓reduceIte]⟩
          · simp only [completeRec, hid1, ↓reduceIte] at hr1
            simp only [completeRec, hid2, ↓reduceIte] at hr2
            have h1e := Option.some.inj hr1
            have ht1 : t1 = st.stepIdx := by cases h1e; rfl
            have hv1e : v1 = idx + 1 := by cases h1e; rfl
            have ⟨ht2, _, _, h3⟩ := hretb r2 hr2m t2 v2 hr2
            have hv2m := h3 hv2
            constructor <;> intro hc <;> omega
          · simp only [completeRec, hid1, ↓reduceIte] at hr1
            simp only [completeRec, hid2, ↓reduceIte] at hr2
            have h2e := Option.some.inj hr2
            have ht2 : t2 = st.stepIdx := by cases h2e; rfl
            have hv2e : v2 = idx + 1 := by cases h2e; rfl
            have ⟨ht1, _, _, h3⟩ := hretb r1 hr1m t1 v1 hr1
            have hv1m := h3 hv1
            constructor <;> intro hc <;> omega
          · simp only [completeRec, hid1, hid2, ↓reduceIte] at hr1 hr2 ⊢
            exact hmono r1 hr1m r2 hr2m t1 t2 v1 v2 hr1 hr2 hv1 hv2
        · intro rec hrec t hr
          dsimp only at hrec
          rw [List.mem_map] at hrec
          rcases hrec with ⟨recOld, hrecOld, rfl⟩
          by_cases hid : recOld.opId = inv.opId
          · simp only [completeRec, hid, ↓reduceIte] at hr
            have h_eq := Option.some.inj hr
            have hv_eq : r + 1 = idx + 1 := by cases h_eq; rfl
            omega
          · simp only [completeRec, hid, ↓reduceIte] at hr
            obtain ⟨hmr, _⟩ := hov recOld hrecOld t hr
            omega
      | some w =>
        have hidx_lt_m : idx < m := (hwon j).1 (by simp [hwin])
        have hres_spec : ((qrObjSpec 0 n).spec (st.baseVal j) (QrOp.compete p)) =
            (st.baseVal j, .compete false) := by
          simp [qrObjSpec, hwin]
        have hsAfter : (cappedFAIImpl r n).stepObj p inv.localSt j (QrResp.compete false) =
            .run (idx + 1) := by
          simp [cappedFAIImpl, hloc]
        have hstep_eq : stepTrace (cappedFAIImpl r n) st (.step p) =
            { stepIdx := st.stepIdx + 1
              baseVal := st.baseVal
              proc := Function.update st.proc p (some ⟨inv.opId, inv.op, .run (idx + 1)⟩)
              activeSteps := Function.update st.activeSteps p (st.activeSteps p + 1)
              records := st.records
              log := st.log ++ [.objStep st.stepIdx inv.opId p j (QrOp.compete p) (.compete false)
                inv.localSt (.run (idx + 1)) none] } := by
          simp only [stepTrace, hpinv, hna]
          have h1 : ((qrObjSpec 0 n).spec (st.baseVal j) (QrOp.compete p)) =
              (st.baseVal j, .compete false) := hres_spec
          rw [h1]
          simp only [cappedFAIImpl, hloc]
          congr 1
          funext o'
          by_cases ho : o' = j
          · subst ho; simp
          · simp [ho]
        rw [hstep_eq]
        refine ⟨m, hstep_eq ▸ htr', hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j'; exact hwon j'
        · intro q invq hq
          dsimp only at hq ⊢
          by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
            subst hq; exact ⟨idx + 1, by omega, rfl, by simp [hact]⟩
          · have h1 : Function.update st.proc p (some ⟨inv.opId, inv.op, .run (idx + 1)⟩) q =
                st.proc q := by simp [Function.update, hqp]
            have h2 : Function.update st.activeSteps p (st.activeSteps p + 1) q =
                st.activeSteps q := by simp [Function.update, hqp]
            rw [h1] at hq
            rw [h2]
            exact hproc q invq hq
        · intro rec hrec t v hrv
          dsimp only at hrec
          obtain ⟨ht, h1, h2, h3⟩ := hretb rec hrec t v hrv
          exact ⟨Nat.lt_succ_of_lt ht, h1, h2, h3⟩
        · intro rec1 h1 rec2 h2 t v1 v2 hr1 hr2
          exact hinj rec1 h1 rec2 h2 t v1 v2 hr1 hr2
        · intro v hv1 hvm
          exact hex v hv1 hvm
        · intro rec1 h1 rec2 h2 t1 t2 v1 v2 hr1 hr2 hv1 hv2
          exact hmono rec1 h1 rec2 h2 t1 t2 v1 v2 hr1 hr2 hv1 hv2
        · intro rec hrec t hr
          exact hov rec hrec t hr
    · have hidx_eq : idx = r := by omega
      have hm_eq : m = r := by omega
      have hna : (cappedFAIImpl r n).nextAct p inv.localSt = none := by
        simp [cappedFAIImpl, hloc, hlt]
      have hsAfter : (cappedFAIImpl r n).stepLocal p inv.localSt = .done (r + 1) := by
        simp [cappedFAIImpl, hloc]
      have hstep_eq : stepTrace (cappedFAIImpl r n) st (.step p) =
          { stepIdx := st.stepIdx + 1
            baseVal := st.baseVal
            proc := Function.update st.proc p none
            activeSteps := Function.update st.activeSteps p 0
            records := st.records.map (completeRec inv.opId st.stepIdx ((r + 1 : ℕ) : ℕ))
            log := st.log ++ [.localStep st.stepIdx inv.opId p inv.localSt (.done (r + 1))
              (some (r + 1))] } := by
        rw [stepTrace_step_none_act (cappedFAIImpl r n) st p inv hpinv hna]
        simp only [cappedFAIImpl, hloc]
      rw [hstep_eq]
      refine ⟨m, hstep_eq ▸ htr', hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; exact hwon j
      · intro q invq hq
        dsimp only at hq
        by_cases hqp : q = p
        · subst hqp; simp at hq
        · have h1 : Function.update st.proc p none q = st.proc q := by
            simp [Function.update, hqp]
          have h2 : Function.update st.activeSteps p 0 q = st.activeSteps q := by
            simp [Function.update, hqp]
          rw [h1] at hq
          obtain ⟨iq, hiq, hlocq, hactq⟩ := hproc q invq hq
          exact ⟨iq, hiq, hlocq, by simp [h2, hactq]⟩
      · intro rec hrec t v hrv
        dsimp only at hrec
        rw [List.mem_map] at hrec
        rcases hrec with ⟨recOld, hrecOld, rfl⟩
        by_cases hid : recOld.opId = inv.opId
        · simp only [completeRec, hid, ↓reduceIte] at hrv
          have h_eq := Option.some.inj hrv
          have ht : t = st.stepIdx := by cases h_eq; rfl
          have hv : v = r + 1 := by cases h_eq; rfl
          subst ht; subst hv
          exact ⟨Nat.lt_succ_self _, by omega, by omega, fun h => by omega⟩
        · simp only [completeRec, hid, ↓reduceIte] at hrv
          obtain ⟨ht, h1, h2, h3⟩ := hretb recOld hrecOld t v hrv
          exact ⟨Nat.lt_succ_of_lt ht, h1, h2, h3⟩
      · intro rec1 h1 rec2 h2 t v1 v2 hr1 hr2
        dsimp only at h1 h2
        rw [List.mem_map] at h1 h2
        rcases h1 with ⟨r1, hr1m, rfl⟩; rcases h2 with ⟨r2, hr2m, rfl⟩
        by_cases hid1 : r1.opId = inv.opId <;> by_cases hid2 : r2.opId = inv.opId
        · simp only [completeRec, hid1, hid2, ↓reduceIte]
        · simp only [completeRec, hid1, ↓reduceIte] at hr1
          simp only [completeRec, hid2, ↓reduceIte] at hr2
          have ht1 : t = st.stepIdx := by cases hr1; rfl
          have ht2 := (hretb r2 hr2m t v2 hr2).1
          omega
        · simp only [completeRec, hid1, ↓reduceIte] at hr1
          simp only [completeRec, hid2, ↓reduceIte] at hr2
          have ht2 : t = st.stepIdx := by cases hr2; rfl
          have ht1 := (hretb r1 hr1m t v1 hr1).1
          omega
        · simp only [completeRec, hid1, hid2, ↓reduceIte] at hr1 hr2 ⊢
          exact hinj r1 hr1m r2 hr2m t v1 v2 hr1 hr2
      · intro v hv1 hvm
        dsimp only
        obtain ⟨recOld, hrecOld, tOld, hretOld⟩ := hex v hv1 hvm
        have hne : recOld.opId ≠ inv.opId := by
          intro hid; have heq := heq_rec recOld hrecOld hid
          rw [heq, hrec0_ret] at hretOld; cases hretOld
        exact ⟨completeRec inv.opId st.stepIdx ((r + 1 : ℕ) : ℕ) recOld,
          List.mem_map_of_mem hrecOld, tOld,
          by simp only [completeRec, hne, ↓reduceIte]; exact hretOld⟩
      · intro rec1 h1 rec2 h2 t1 t2 v1 v2 hr1 hr2 hv1 hv2
        dsimp only at h1 h2
        rw [List.mem_map] at h1 h2
        rcases h1 with ⟨r1, hr1m, rfl⟩; rcases h2 with ⟨r2, hr2m, rfl⟩
        by_cases hid1 : r1.opId = inv.opId <;> by_cases hid2 : r2.opId = inv.opId
        · simp only [completeRec, hid1, ↓reduceIte] at hr1
          have hv1e : v1 = r + 1 := by cases hr1; rfl
          omega
        · simp only [completeRec, hid1, ↓reduceIte] at hr1
          have hv1e : v1 = r + 1 := by cases hr1; rfl
          omega
        · simp only [completeRec, hid2, ↓reduceIte] at hr2
          have hv2e : v2 = r + 1 := by cases hr2; rfl
          omega
        · simp only [completeRec, hid1, hid2, ↓reduceIte] at hr1 hr2 ⊢
          exact hmono r1 hr1m r2 hr2m t1 t2 v1 v2 hr1 hr2 hv1 hv2
      · intro rec hrec t hr
        dsimp only at hrec
        rw [List.mem_map] at hrec
        rcases hrec with ⟨recOld, hrecOld, rfl⟩
        by_cases hid : recOld.opId = inv.opId
        · simp only [completeRec, hid, ↓reduceIte] at hr
          have ht : t = st.stepIdx := by cases hr; rfl
          subst ht
          refine ⟨hm_eq, fun rec' hrec' t' v' hr' hv' => ?_⟩
          rw [List.mem_map] at hrec'
          rcases hrec' with ⟨r', hr'm, rfl⟩
          by_cases hid' : r'.opId = inv.opId
          · simp only [completeRec, hid', ↓reduceIte] at hr'
            have hv'e : v' = r + 1 := by cases hr'; rfl
            omega
          · simp only [completeRec, hid', ↓reduceIte] at hr'
            exact (hretb r' hr'm t' v' hr').1
        · simp only [completeRec, hid, ↓reduceIte] at hr
          obtain ⟨hmr, hall⟩ := hov recOld hrecOld t hr
          refine ⟨hmr, fun rec' hrec' t' v' hr' hv' => ?_⟩
          rw [List.mem_map] at hrec'
          rcases hrec' with ⟨r', hr'm, rfl⟩
          by_cases hid' : r'.opId = inv.opId
          · simp only [completeRec, hid', ↓reduceIte] at hr'
            have hv'e : v' = r + 1 := by cases hr'; rfl
            omega
          · simp only [completeRec, hid', ↓reduceIte] at hr'
            exact hall r' hr'm t' v' hr' hv'

private theorem cappedFAIInv_exec {r n : ℕ} (sched : List (ImplAction n (cappedFAIObjSpec r)))
    (hs : ValidSched (cappedFAIImpl r n) (fun _ _ => True) sched) :
    ∃ m : ℕ, CappedFAIInv (execTrace (cappedFAIImpl r n) sched) m := by
  suffices ∀ (sc : List (ImplAction n (cappedFAIObjSpec r)))
      (st : ImplTraceState (cappedFAIImpl r n)) (m : ℕ),
      CappedFAIInv st m → ValidScheduleFrom (cappedFAIImpl r n) (fun _ _ => True) st sc →
      ∃ m' : ℕ, CappedFAIInv (execTraceFrom (cappedFAIImpl r n) st sc) m' from
    this sched (initTraceState (cappedFAIImpl r n)) 0 (cappedFAIInv_init r n) hs
  intro sc
  induction sc with
  | nil => intro st m h _; exact ⟨m, h⟩
  | cons a rest ih =>
    intro st m h hv
    obtain ⟨m1, hm1⟩ := cappedFAIInv_step h hv.1
    exact ih (stepTrace (cappedFAIImpl r n) st a) m1 hm1 hv.2

private theorem validSeqHistory_cappedFAI_of_prefix_suffix (r m : ℕ) (hm : m ≤ r)
    (l1 l2 : List (LinEntry (cappedFAIObjSpec r)))
    (hl1 : l1.map (fun e => (e.resp : ℕ)) = List.ofFn (fun i : Fin m => i.val + 1))
    (hl2 : ∀ e ∈ l2, (e.resp : ℕ) = r + 1)
    (hl2_ne : l2 ≠ [] → m = r) :
    ValidSeqHistory (cappedFAIObjSpec r) (1 : ℕ) (l1 ++ l2) := by
  have hpref : ∀ (c : ℕ) (pref : List (LinEntry (cappedFAIObjSpec r))),
      c + pref.length - 1 ≤ r →
      pref.map (fun e => (e.resp : ℕ)) = List.ofFn (fun i : Fin pref.length => c + i.val) →
      ValidSeqHistory (cappedFAIObjSpec r) c pref ∧
      runSeqHistory (cappedFAIObjSpec r) c pref =
        ((c + pref.length : ℕ) : (cappedFAIObjSpec r).Dom) := by
    intro c pref
    induction pref generalizing c with
    | nil =>
      intro hc hmap
      exact ⟨trivial, rfl⟩
    | cons e es ih =>
      intro hc hmap
      simp only [List.length_cons] at hmap hc
      have hlen_eq : (List.ofFn fun i : Fin (es.length + 1) => c + i.val) =
          c :: List.ofFn (fun i : Fin es.length => (c + 1) + i.val) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          cases i with
          | zero => simp
          | succ j => simp; omega
      rw [hlen_eq] at hmap
      rcases List.cons.inj hmap with ⟨he_resp, hes_map⟩
      have hc_le : c ≤ r := by omega
      have hspec : (cappedFAIObjSpec r).spec c e.op = (((c + 1 : ℕ) : ℕ), (c : ℕ)) := by
        simp [cappedFAIObjSpec, hc_le]
      obtain ⟨ih_seq, ih_run⟩ := ih (c + 1) (by omega) hes_map
      refine ⟨?_, ?_⟩
      · simp only [ValidSeqHistory, hspec]
        exact ⟨he_resp, ih_seq⟩
      · simp only [runSeqHistory, hspec]
        rw [ih_run]; change ((c + 1 + es.length : ℕ) : ℕ) = c + (es.length + 1); omega
  have hlen_m : l1.length = m := by
    have hlen := congrArg List.length hl1
    rw [List.length_ofFn] at hlen
    have hlm : (l1.map (fun e => (e.resp : ℕ))).length = l1.length := by
      clear hlen hl1 hpref
      induction l1 with
      | nil => rfl
      | cons x xs ih =>
        change (x.resp :: xs.map _).length = xs.length + 1
        exact congrArg (· + 1) ih
    exact hlm.symm.trans hlen
  have h1 := hpref 1 l1 (by omega) (by
    rw [hl1]
    apply List.ext_getElem
    · simp [hlen_m]
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi1 hi2
      simp only [List.getElem_ofFn]
      omega)
  have hsuf : ∀ (rest : List (LinEntry (cappedFAIObjSpec r)))
      (hrest : ∀ e ∈ rest, (e.resp : ℕ) = r + 1),
      ValidSeqHistory (cappedFAIObjSpec r) ((r + 1 : ℕ) : (cappedFAIObjSpec r).Dom) rest := by
    intro rest hrest
    induction rest with
    | nil => trivial
    | cons e es ih =>
      have he := hrest e List.mem_cons_self
      have hspec : (cappedFAIObjSpec r).spec ((r + 1 : ℕ) : (cappedFAIObjSpec r).Dom) e.op =
          (((r + 1 : ℕ) : ℕ), ((r + 1 : ℕ) : ℕ)) := by
        simp [cappedFAIObjSpec]
      simp only [ValidSeqHistory, hspec]
      exact ⟨he, ih (fun x hx => hrest x (List.mem_cons_of_mem e hx))⟩
  have hmerge : ∀ (d : (cappedFAIObjSpec r).Dom) (a b : List (LinEntry (cappedFAIObjSpec r))),
      ValidSeqHistory (cappedFAIObjSpec r) d a →
      ValidSeqHistory (cappedFAIObjSpec r) (runSeqHistory (cappedFAIObjSpec r) d a) b →
      ValidSeqHistory (cappedFAIObjSpec r) d (a ++ b) := by
    intro d a
    induction a generalizing d with
    | nil => intro b _ hb; exact hb
    | cons x xs ih =>
      intro b ha hb
      dsimp only [ValidSeqHistory] at ha ⊢
      exact ⟨ha.1, ih _ b ha.2 hb⟩
  refine hmerge (1 : ℕ) l1 l2 h1.1 ?_
  rw [h1.2, hlen_m]
  cases l2 with
  | nil => trivial
  | cons x xs =>
    have hmr : m = r := hl2_ne (by simp)
    rw [hmr, Nat.add_comm 1 r]
    exact hsuf (x :: xs) hl2

/-- `cappedFAIImpl r n` is a bounded wait-free linearizable implementation of `cappedFAIObjSpec r`
for all `n` processes from `r` instances of `Q_0` (`qrObjSpec 0 n`). -/
theorem cappedFAIImpl_boundedWaitFreeLinImpl (r n : ℕ) :
    BoundedWaitFreeLinImpl (cappedFAIImpl r n) (fun _ _ => True) := by
  refine ⟨?_, ?_⟩
  · intro sched hs
    obtain ⟨m, hinv⟩ := cappedFAIInv_exec sched hs
    let st := execTrace (cappedFAIImpl r n) sched
    let lps := st.records.filterMap cappedFAILpOfRec
    have hlen : st.stepIdx = sched.length := by
      simpa [st, execTrace, initTraceState] using
        execTraceFrom_stepIdx (cappedFAIImpl r n) (initTraceState (cappedFAIImpl r n)) sched
    have hnd_id : (lps.map (fun x => x.entry.opId)).Nodup := by
      have hmap : lps.map (fun x => x.entry.opId) =
          (st.records.filter (fun r => r.retInfo.isSome)).map OpRecord.opId := by
        suffices ∀ recs : List (OpRecord n (cappedFAIObjSpec r)),
            (recs.filterMap cappedFAILpOfRec).map (fun x => x.entry.opId) =
            (recs.filter (fun r => r.retInfo.isSome)).map OpRecord.opId from this st.records
        intro recs
        induction recs with
        | nil => simp [cappedFAILpOfRec]
        | cons rec rs ih =>
          cases hri : rec.retInfo with
          | none => simp [cappedFAILpOfRec, hri] at ih ⊢; exact ih
          | some p => simp [cappedFAILpOfRec, hri] at ih ⊢; exact ih
      rw [hmap]
      exact (List.Sublist.nodup (List.filter_sublist.map OpRecord.opId) hinv.trace.records_nodup)
    have hnd_lp : (lps.map LPEntry.lp).Nodup := by
      have hinj : ∀ x ∈ lps, ∀ y ∈ lps, x.lp = y.lp → x = y := by
        intro x hx y hy hxy
        simp only [lps, List.mem_filterMap, cappedFAILpOfRec] at hx hy
        rcases hx with ⟨r1, hr1, hrx⟩; rcases hy with ⟨r2, hr2, hry⟩
        cases hri1 : r1.retInfo with
        | none => simp [hri1] at hrx
        | some p1 =>
          cases hri2 : r2.retInfo with
          | none => simp [hri2] at hry
          | some p2 =>
            simp [hri1] at hrx; simp [hri2] at hry
            subst hrx; subst hry
            dsimp only at hxy
            have hid := hinv.ret_time_inj r1 hr1 r2 hr2 p1.1 p1.2 p2.2 hri1 (hxy ▸ hri2)
            have hreq := opRecord_eq_of_opId_eq hinv.trace.records_nodup hr1 hr2 hid
            subst hreq; rw [hri1] at hri2; cases hri2; rfl
      have hpair : ∀ (a : LPEntry (cappedFAIObjSpec r)) (as : List (LPEntry (cappedFAIObjSpec r))),
          (∀ x ∈ a :: as, ∀ y ∈ a :: as, x.lp = y.lp → x = y) →
          (a :: as).Nodup → ((a :: as).map LPEntry.lp).Nodup := by
        intro a as hinj' hnd'
        clear hinv hlen hnd_id hinj lps st
        induction as generalizing a with
        | nil => simp
        | cons b bs ih =>
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, ?_⟩
          · rcases List.mem_map.1 hmem with ⟨y, hy, hyeq⟩
            have hy_in : y ∈ a :: b :: bs := List.mem_cons_of_mem a hy
            have heq := hinj' a List.mem_cons_self y hy_in hyeq.symm
            rw [← heq] at hy
            exact (List.nodup_cons.1 hnd').1 hy
          · exact ih b (fun x hx y hy => hinj' x (List.mem_cons_of_mem a hx)
                y (List.mem_cons_of_mem a hy)) (List.nodup_cons.1 hnd').2
      cases hls : lps with
      | nil => simp
      | cons a as =>
        have hnd_lps : lps.Nodup := by
          suffices ∀ (xs : List (LPEntry (cappedFAIObjSpec r))),
              (xs.map (fun x => x.entry.opId)).Nodup → xs.Nodup from this lps hnd_id
          intro xs hxs
          induction xs with
          | nil => exact List.nodup_nil
          | cons z zs ih =>
            rw [List.map_cons, List.nodup_cons] at hxs
            exact List.nodup_cons.2 ⟨fun hm => hxs.1 (List.mem_map_of_mem hm), ih hxs.2⟩
        have hnd_aa : (a :: as).Nodup := hls ▸ hnd_lps
        have hinj_aa : ∀ x ∈ a :: as, ∀ y ∈ a :: as, x.lp = y.lp → x = y :=
          fun x hx y hy => hinj x (hls ▸ hx) y (hls ▸ hy)
        exact hpair a as hinj_aa hnd_aa
    have hbounds : ∀ x ∈ lps, ∃ rec ∈ st.records,
        x.entry.opId = rec.opId ∧ x.entry.op = rec.op ∧
        (∀ t r', rec.retInfo = some (t, r') → x.entry.resp = r') ∧
        rec.startTime ≤ x.lp ∧ x.lp ≤ rec.endTime sched.length := by
      intro x hx
      simp only [lps, List.mem_filterMap, cappedFAILpOfRec] at hx
      rcases hx with ⟨rec, hrec, hfx⟩
      cases hri : rec.retInfo with
      | none => simp [hri] at hfx
      | some p =>
        simp [hri] at hfx; subst hfx
        have hrb := (hinv.trace.records_bounds rec hrec).2.2.2 p.1 p.2 hri
        refine ⟨rec, hrec, rfl, rfl, ?_, Nat.le_of_lt hrb.1, ?_⟩
        · intro t r' htr; rw [hri] at htr; cases htr; rfl
        · simp [OpRecord.endTime, hri]
    have hcompl : ∀ rec ∈ st.records, rec.retInfo.isSome →
        rec.opId ∈ lps.map (fun x => x.entry.opId) := by
      intro rec hrec hsome
      rw [Option.isSome_iff_exists] at hsome
      rcases hsome with ⟨⟨t, v⟩, hri⟩
      refine List.mem_map.2 ⟨⟨t, ⟨rec.opId, (), v⟩⟩, ?_, rfl⟩
      exact List.mem_filterMap.2 ⟨rec, hrec, by simp [cappedFAILpOfRec, hri]⟩
    let sorted := sortByKey LPEntry.lp lps
    have hpair_lp : List.Pairwise (fun a b : LPEntry (cappedFAIObjSpec r) => a.lp ≤ b.lp) sorted :=
      pairwise_sortByKey LPEntry.lp lps
    have hmem_s : ∀ x, x ∈ sorted ↔ x ∈ lps := fun x => mem_sortByKey LPEntry.lp x lps
    have hx_info : ∀ x ∈ sorted, ∃ rec ∈ st.records,
        rec.opId = x.entry.opId ∧ rec.retInfo = some (x.lp, x.entry.resp) ∧
        1 ≤ cfVal x.entry.resp ∧ cfVal x.entry.resp ≤ r + 1 ∧
        (cfVal x.entry.resp ≤ r → cfVal x.entry.resp ≤ m) := by
      intro x hx
      have hxlps := (hmem_s x).1 hx
      simp only [lps, List.mem_filterMap, cappedFAILpOfRec] at hxlps
      rcases hxlps with ⟨rec, hrec, hfx⟩
      cases hri : rec.retInfo with
      | none => simp [hri] at hfx
      | some p =>
        simp [hri] at hfx; subst hfx
        obtain ⟨_, h1, h2, h3⟩ := hinv.ret_bounds rec hrec p.1 p.2 hri
        exact ⟨rec, hrec, rfl, hri, h1, h2, h3⟩
    let l1 := sorted.filter (fun x => decide (cfVal x.entry.resp ≤ r))
    let l2 := sorted.filter (fun x => decide (r < cfVal x.entry.resp))
    have hsplit : sorted = l1 ++ l2 := by
      clear hbounds hcompl hnd_id hnd_lp hlen
      have hpart : ∀ (xs : List (LPEntry (cappedFAIObjSpec r))),
          List.Pairwise (fun a b => a.lp ≤ b.lp) xs →
          (∀ a ∈ xs, ∀ b ∈ xs, a.lp ≤ b.lp → r < cfVal a.entry.resp →
            cfVal b.entry.resp ≤ r → False) →
          xs = xs.filter (fun x => decide (cfVal x.entry.resp ≤ r)) ++
               xs.filter (fun x => decide (r < cfVal x.entry.resp)) := by
        intro xs hpx horder
        induction xs with
        | nil => simp
        | cons x xs ih =>
          rw [List.pairwise_cons] at hpx
          have hih := ih hpx.2 (fun a ha b hb =>
            horder a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
          by_cases hx : cfVal x.entry.resp ≤ r
          · have hxnot : ¬ r < cfVal x.entry.resp := by omega
            simp only [List.filter_cons, hx, decide_true, ↓reduceIte, hxnot, decide_false,
              Bool.false_eq_true, List.cons_append]
            exact congrArg (x :: ·) hih
          · have hxgt : r < cfVal x.entry.resp := by omega
            have hnil : xs.filter (fun y => decide (cfVal y.entry.resp ≤ r)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy
              have hle := hpx.1 y hy
              simp only [decide_eq_true_eq]
              intro hy_le
              exact horder x List.mem_cons_self y (List.mem_cons_of_mem x hy) hle hxgt hy_le
            have hkeep : xs.filter (fun y => decide (r < cfVal y.entry.resp)) = xs := by
              rw [List.filter_eq_self]
              intro y hy
              have hle := hpx.1 y hy
              simp only [decide_eq_true_eq]
              by_contra hnot
              exact horder x List.mem_cons_self y (List.mem_cons_of_mem x hy) hle hxgt (by omega)
            simp [hx, hxgt, hnil, hkeep]
      exact hpart sorted hpair_lp (fun a ha b hb hle ha_gt hb_le => by
        obtain ⟨r1, hr1, _, hri1, _, ha_le, _⟩ := hx_info a ha
        obtain ⟨r2, hr2, _, hri2, _, _, _⟩ := hx_info b hb
        have ha_eq : cfVal a.entry.resp = r + 1 := by omega
        have hri1' : r1.retInfo = some (a.lp, ((r + 1 : ℕ) : ℕ)) := by
          rw [hri1]; change some (a.lp, cfVal a.entry.resp) = _; rw [ha_eq]
        obtain ⟨_, hall⟩ := hinv.overflow_after r1 hr1 a.lp hri1'
        have hlt := hall r2 hr2 b.lp (cfVal b.entry.resp) hri2 hb_le
        omega)
    have hmap_l1 : (l1.map LPEntry.entry).map (fun e => (e.resp : ℕ)) =
        List.ofFn (fun i : Fin m => i.val + 1) := by
      have hl1_pair : List.Pairwise (fun a b => a.lp < b.lp) l1 := by
        apply pairwise_lt_of_pairwise_le_nodup LPEntry.lp
        · exact hpair_lp.filter _
        · exact (List.Sublist.nodup (List.filter_sublist.map LPEntry.lp)
            (nodup_map_sortByKey LPEntry.lp LPEntry.lp lps hnd_lp))
      have hl1_resp_pair : List.Pairwise (fun u v : ℕ => u < v)
          (l1.map (fun x => cfVal x.entry.resp)) := by
        have hfn : ∀ (xs : List (LPEntry (cappedFAIObjSpec r))),
            (∀ x ∈ xs, x ∈ l1) →
            List.Pairwise (fun a b => a.lp < b.lp) xs →
            List.Pairwise (fun u v : ℕ => u < v) (xs.map (fun x => cfVal x.entry.resp)) := by
          intro xs hsub hpx
          induction xs with
          | nil => exact List.Pairwise.nil
          | cons a as ih =>
            rw [List.pairwise_cons] at hpx
            change List.Pairwise (fun u v : ℕ => u < v)
              (cfVal a.entry.resp :: as.map (fun x => cfVal x.entry.resp))
            rw [List.pairwise_cons]
            refine ⟨fun v hv => ?_, ih (fun z hz => hsub z (List.mem_cons_of_mem a hz)) hpx.2⟩
            rcases List.mem_map.1 hv with ⟨b, hb, hvb⟩
            subst hvb
            have ha1 := List.mem_filter.1 (hsub a List.mem_cons_self)
            have hb1 := List.mem_filter.1 (hsub b (List.mem_cons_of_mem a hb))
            obtain ⟨r1, hr1, _, hri1, _, _, _⟩ := hx_info a ha1.1
            obtain ⟨r2, hr2, _, hri2, _, _, _⟩ := hx_info b hb1.1
            have hlt_lp := hpx.1 b hb
            have h1_le : cfVal a.entry.resp ≤ r := of_decide_eq_true ha1.2
            have h2_le : cfVal b.entry.resp ≤ r := of_decide_eq_true hb1.2
            by_contra hnot
            rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hnot) with hgt | heq
            · have := (hinv.win_mono r2 hr2 r1 hr1 b.lp a.lp
                (cfVal b.entry.resp) (cfVal a.entry.resp) hri2 hri1 h2_le h1_le).1 hgt
              omega
            · have hid := (hinv.win_mono r1 hr1 r2 hr2 a.lp b.lp
                (cfVal a.entry.resp) (cfVal b.entry.resp) hri1 hri2 h1_le h2_le).2 heq.symm
              have hreq := opRecord_eq_of_opId_eq hinv.trace.records_nodup hr1 hr2 hid
              subst hreq; rw [hri1] at hri2
              have hlp_eq : a.lp = b.lp := (Prod.ext_iff.1 (Option.some.inj hri2)).1
              omega
        exact hfn l1 (fun _ hx => hx) hl1_pair
      have hof_pair : List.Pairwise (fun u v : ℕ => u < v)
          (List.ofFn (fun i : Fin m => i.val + 1)) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp at hi hj ⊢
        omega
      have hmem_resp : ∀ v : ℕ, v ∈ l1.map (fun x => cfVal x.entry.resp) ↔
          v ∈ List.ofFn (fun i : Fin m => i.val + 1) := by
        intro v
        constructor
        · intro hv
          rcases List.mem_map.1 hv with ⟨x, hx, rfl⟩
          have hx1 := List.mem_filter.1 hx
          obtain ⟨_, _, _, _, h1, _, h3⟩ := hx_info x hx1.1
          have h1' : 1 ≤ cfVal x.entry.resp := h1
          have hle : cfVal x.entry.resp ≤ m := h3 (of_decide_eq_true hx1.2)
          exact List.mem_ofFn.2 ⟨⟨cfVal x.entry.resp - 1, by omega⟩, by dsimp; omega⟩
        · intro hv
          rcases List.mem_ofFn.1 hv with ⟨⟨i, hi⟩, rfl⟩
          obtain ⟨rec, hrec, t, hri⟩ := hinv.win_exists (i + 1) (by omega) (by omega)
          refine List.mem_map.2 ⟨⟨t, ⟨rec.opId, (), i + 1⟩⟩, List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩
          · rw [hmem_s]
            exact List.mem_filterMap.2 ⟨rec, hrec, by simp [cappedFAILpOfRec, hri]; rfl⟩
          · simp only [decide_eq_true_eq]; change i + 1 ≤ r
            exact Nat.le_trans (by omega) hinv.wonCount_le
      have hmap_eq : (l1.map LPEntry.entry).map (fun e => (e.resp : ℕ)) =
          l1.map (fun x => cfVal x.entry.resp) := by
        suffices ∀ xs : List (LPEntry (cappedFAIObjSpec r)),
            (xs.map LPEntry.entry).map (fun e => (e.resp : ℕ)) =
            xs.map (fun x => cfVal x.entry.resp) from this l1
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          change _ :: (xs.map LPEntry.entry).map (fun e => (e.resp : ℕ)) =
            _ :: xs.map (fun y => cfVal y.entry.resp)
          exact congrArg (_ :: ·) ih
      rw [hmap_eq]
      exact list_eq_of_pairwise_lt_of_mem_iff id hl1_resp_pair hof_pair hmem_resp
    have hl2_resp : ∀ e ∈ l2.map LPEntry.entry, (e.resp : ℕ) = r + 1 := by
      intro e he
      rcases List.mem_map.1 he with ⟨x, hx, rfl⟩
      have hx2 := List.mem_filter.1 hx
      obtain ⟨_, _, _, _, _, hle, _⟩ := hx_info x hx2.1
      have hgt : r < cfVal x.entry.resp := of_decide_eq_true hx2.2
      change cfVal x.entry.resp = r + 1
      omega
    have hl2_ne : l2.map LPEntry.entry ≠ [] → m = r := by
      intro hne
      cases hl2 : l2 with
      | nil => simp [hl2] at hne
      | cons x xs =>
        have hx2 : x ∈ l2 := by rw [hl2]; exact List.mem_cons_self
        have hxf := List.mem_filter.1 hx2
        obtain ⟨rec, hrec, _, hri, _, hle, _⟩ := hx_info x hxf.1
        have hgt : r < cfVal x.entry.resp := of_decide_eq_true hxf.2
        have hreq : cfVal x.entry.resp = r + 1 := by omega
        have hri' : rec.retInfo = some (x.lp, ((r + 1 : ℕ) : ℕ)) := by
          rw [hri]; change some (x.lp, cfVal x.entry.resp) = _; rw [hreq]
        exact (hinv.overflow_after rec hrec x.lp hri').1
    refine ⟨sorted.map LPEntry.entry, isLinearization_of_lp (cappedFAIObjSpec r) sched.length
      st.records lps hinv.trace.records_nodup hnd_id hnd_lp hbounds hcompl ?_⟩
    change ValidSeqHistory (cappedFAIObjSpec r) (1 : ℕ) (sorted.map LPEntry.entry)
    rw [hsplit, List.map_append]
    exact validSeqHistory_cappedFAI_of_prefix_suffix r m hinv.wonCount_le
      (l1.map LPEntry.entry) (l2.map LPEntry.entry) hmap_l1 hl2_resp hl2_ne
  · refine ⟨r + 1, fun sched hs p hsome => ?_⟩
    obtain ⟨m, hinv⟩ := cappedFAIInv_exec sched hs
    rw [Option.isSome_iff_exists] at hsome
    rcases hsome with ⟨inv, hpinv⟩
    obtain ⟨idx, hidx_le, _, hact⟩ := hinv.proc_active p inv hpinv
    have hm := hinv.wonCount_le
    omega

end CappedFetchAndIncrement

end PNP.Qadri16CappedFAITheorem
