/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ChenWei16RegisterModelCore
import PNP.IRT22AnonElectionModelCore
import PNP.AspnesHT18AbortableLockCore
import PNP.EGWZ19SignalDetectionCore
import PNP.ChocklerS17FaultProneModelCore
import PNP.ChocklerS17CoveringLowerBounds

/-!
# Upper Bounds, `2f + 1` Max-Register MW-ABD, and Tightness (Chockler & Spiegelman, PODC 2017)

Constructive read/write upper-bound formula (`rwUpperBound`), tightness characterizations, the
`143/108` strict gap witness, and the inline `2f + 1` max-register MW-ABD protocol (`Theorem 2`,
`[ChocklerS17-E3]`, `NC-16`) for Gregory Chockler & Alexander Spiegelman, *Space Complexity of Fault
Tolerant Register Emulations* (*PODC 2017*, `https://doi.org/10.1145/3087801.3087824`,
`arXiv:1705.07212`). (`Algorithm 2`, `Theorem 3`, `Theorem 8`, and `Table 1` are formalized in
`PNP.ChocklerS17Algorithm2Theorem`.)
-/

set_option autoImplicit false

namespace PNP.ChocklerS17UpperBoundsAndSeparation

open PNP.ChenWei16RegisterModelCore
open PNP.IRT22AnonElectionModelCore
open PNP.AspnesHT18AbortableLockCore
open PNP.EGWZ19SignalDetectionCore
open PNP.ChocklerS17FaultProneModelCore
open PNP.ChocklerS17CoveringLowerBounds

/-! ## Section 1: Upper-Bound Formula, Tightness, and Gap Witness -/

/-- The `Algorithm 2` upper-bound formula from Table 1 and Theorem 3:
`k * f + ⌈k / ⌊(n - (f + 1)) / f⌋⌉ * (f + 1)`. -/
def rwUpperBound (k f n : ℕ) : ℕ :=
  k * f + ceilDiv k ((n - (f + 1)) / f) * (f + 1)

/-- Scaling invariance of ceiling division: `⌈(a * c) / (b * c)⌉ = ⌈a / b⌉` for `b ≥ 1, c ≥ 1`. -/
theorem ceilDiv_mul_right {a b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ceilDiv (a * c) (b * c) = ceilDiv a b := by
  have hbc : 1 ≤ b * c := Nat.mul_le_mul hb hc
  apply Nat.le_antisymm
  · rw [ceilDiv_le_iff hbc]
    have h1 : a ≤ b * ceilDiv a b := le_mul_ceilDiv a hb
    have h2 : a * c ≤ (b * ceilDiv a b) * c := Nat.mul_le_mul_right c h1
    nlinarith
  · rw [ceilDiv_le_iff hb]
    have h1 : a * c ≤ (b * c) * ceilDiv (a * c) (b * c) := le_mul_ceilDiv (a * c) hbc
    have h2 : a * c ≤ (b * ceilDiv (a * c) (b * c)) * c := by nlinarith
    exact Nat.le_of_mul_le_mul_right h2 hc

/-- **Lower Bound ≤ Upper Bound:** For every `k ≥ 1, f ≥ 1, n ≥ 2f + 1`,
`rwLowerBound k f n ≤ rwUpperBound k f n`. -/
theorem rwLowerBound_le_rwUpperBound (k f n : ℕ) (_hk : 1 ≤ k) (hf : 1 ≤ f)
    (hn : 2 * f + 1 ≤ n) :
    rwLowerBound k f n ≤ rwUpperBound k f n := by
  unfold rwLowerBound rwUpperBound
  let z := (n - (f + 1)) / f
  have hz : 1 ≤ z := Nat.div_pos (by omega) hf
  have hnf : 1 ≤ n - (f + 1) := by omega
  have hce : ceilDiv (k * f) (n - (f + 1)) ≤ ceilDiv k z := by
    rw [ceilDiv_le_iff hnf]
    have hkz : k ≤ z * ceilDiv k z := le_mul_ceilDiv k hz
    have hfz : f * z ≤ n - (f + 1) := Nat.mul_div_le (n - (f + 1)) f
    have h1 : k * f ≤ (z * ceilDiv k z) * f := Nat.mul_le_mul_right f hkz
    have h2 : (f * z) * ceilDiv k z ≤ (n - (f + 1)) * ceilDiv k z :=
      Nat.mul_le_mul_right _ hfz
    nlinarith
  have hmul : ceilDiv (k * f) (n - (f + 1)) * (f + 1) ≤ ceilDiv k z * (f + 1) :=
    Nat.mul_le_mul_right (f + 1) hce
  dsimp only [z] at hmul; omega

/-- **Tightness at `n = 2f + 1`:** Both `rwLowerBound` and `rwUpperBound` equal `(2f + 1) * k`. -/
theorem rwBounds_tight_at_2f_plus_one (k f : ℕ) (hf : 1 ≤ f) :
    rwLowerBound k f (2 * f + 1) = (2 * f + 1) * k ∧
    rwUpperBound k f (2 * f + 1) = (2 * f + 1) * k := by
  have hsub : 2 * f + 1 - (f + 1) = f := by omega
  have hdiv : f / f = 1 := Nat.div_self hf
  have hcf : ceilDiv (k * f) f = k := by
    have h1 : ceilDiv (k * f) (1 * f) = ceilDiv k 1 := ceilDiv_mul_right (by omega) hf
    simpa [one_mul] using h1
  unfold rwLowerBound rwUpperBound
  rw [hsub, hdiv, hcf, ceilDiv_one]
  constructor <;> ring

/-- **Tightness at `n ≥ k * f + f + 1`:** Both `rwLowerBound` and `rwUpperBound` equal
`k * f + f + 1`. -/
theorem rwBounds_tight_at_kf_plus_f_plus_one (k f n : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f)
    (hn : k * f + f + 1 ≤ n) :
    rwLowerBound k f n = k * f + f + 1 ∧
    rwUpperBound k f n = k * f + f + 1 := by
  have hnf : k * f ≤ n - (f + 1) := by omega
  have hnfPos : 1 ≤ n - (f + 1) := by nlinarith
  have hlbCeil : ceilDiv (k * f) (n - (f + 1)) = 1 := by
    apply Nat.le_antisymm
    · rw [ceilDiv_le_iff hnfPos]; omega
    · exact one_le_ceilDiv (by nlinarith) hnfPos
  have hzGe : k ≤ (n - (f + 1)) / f := by
    have h1 : (k * f) / f ≤ (n - (f + 1)) / f := Nat.div_le_div_right hnf
    rwa [Nat.mul_div_cancel k hf] at h1
  have hzPos : 1 ≤ (n - (f + 1)) / f := le_trans hk hzGe
  have hubCeil : ceilDiv k ((n - (f + 1)) / f) = 1 := by
    apply Nat.le_antisymm
    · rw [ceilDiv_le_iff hzPos]; omega
    · exact one_le_ceilDiv hk hzPos
  unfold rwLowerBound rwUpperBound
  rw [hlbCeil, hubCeil]
  constructor <;> ring

/-- **Tightness Whenever `f ∣ (n - (f + 1))`:** Whenever `n - (f + 1)` is a multiple of `f`,
`rwLowerBound k f n = rwUpperBound k f n`. -/
theorem rwBounds_tight_when_f_dvd (k f n : ℕ) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (hdvd : f ∣ (n - (f + 1))) :
    rwLowerBound k f n = rwUpperBound k f n := by
  rcases hdvd with ⟨z, hzEq⟩
  have hzPos : 1 ≤ z := by
    by_contra h0; have hz0 : z = 0 := by omega
    rw [hz0, mul_zero] at hzEq; omega
  have hdiv : (n - (f + 1)) / f = z := by rw [hzEq, Nat.mul_div_right z hf]
  unfold rwLowerBound rwUpperBound
  rw [hdiv, hzEq, Nat.mul_comm f z, ceilDiv_mul_right hzPos hf]

/-- **Universal Floor (Section 1):** Regardless of the number of servers `n ≥ 2f + 1`,
`k * f + f + 1 ≤ rwLowerBound k f n`. -/
theorem rwLowerBound_ge_universal_floor (k f n : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f)
    (hn : 2 * f + 1 ≤ n) :
    k * f + f + 1 ≤ rwLowerBound k f n := by
  unfold rwLowerBound
  have hce : 1 ≤ ceilDiv (k * f) (n - (f + 1)) := one_le_ceilDiv (by nlinarith) (by omega)
  nlinarith

/-- **Strict Gap Witness (`143/108`):** At `(k = 11, f = 6, n = 18)`, the lower bound is `108`
and the `Algorithm 2` upper bound is `143` (ratio `143 / 108`). -/
theorem chocklerS17_gap_witness_143_108 :
    rwLowerBound 11 6 18 = 108 ∧ rwUpperBound 11 6 18 = 143 ∧ 108 < 143 := by
  decide

/-! ## Section 2: Inline `2f + 1` Max-Register MW-ABD Protocol and `Theorem 2` -/

/-- Phase of a client executing the inline `2f + 1` max-register MW-ABD protocol. -/
inductive MWAbdPhase (k : ℕ) where
  | idle | readPhase | writeRead (v : Fin (k + 1)) | writeWrite (raw : ℕ) (v : Fin (k + 1))
  | readyRead (v : Fin (k + 1)) | readyWrite
  deriving DecidableEq

/-- Per-client local state for the inline `2f + 1` max-register MW-ABD protocol. -/
structure MWAbdState (k f : ℕ) (LState : Type) where
  phase : MWAbdPhase k
  epoch : ℕ
  subState : Fin (2 * f + 1) → LState
  subActive : Fin (2 * f + 1) → Option (ActiveOp ℕ)
  subEpoch : Fin (2 * f + 1) → ℕ
  done : Finset (Fin (2 * f + 1))
  bestRaw : ℕ
  cursor : ℕ

/-- Initial client local state for `mwAbdFromMaxReg`. -/
def initMWAbdState {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k) : MWAbdState k f M.LState :=
  ⟨.idle, 0, fun _ => M.alg.initState c, fun _ => none, fun _ => 0, ∅, 0, 0⟩

/-- Complete a locally ready `M`-sub-operation (`returnRead` or `returnWrite`) on server `s`. -/
def completeMSubOp {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (s : Fin (2 * f + 1)) (st : MWAbdState k f M.LState) : MWAbdState k f M.LState :=
  match st.subActive s, M.alg.nextAction c (st.subState s) with
  | some .read, .returnRead raw subSt' =>
      let st1 : MWAbdState k f M.LState :=
        { st with subState := Function.update st.subState s subSt', subActive := Function.update st.subActive s none }
      match st.phase with
      | .readPhase | .writeRead _ =>
          if st.subEpoch s = st.epoch then { st1 with bestRaw := max st.bestRaw raw, done := insert s st.done } else st1
      | _ => st1
  | some (.write _), .returnWrite subSt' =>
      match c with
      | .writer _ =>
          let st1 : MWAbdState k f M.LState :=
            { st with subState := Function.update st.subState s subSt'
                      subActive := Function.update st.subActive s none }
          match st.phase with
          | .writeWrite _ _ => if st.subEpoch s = st.epoch then { st1 with done := insert s st.done } else st1
          | _ => st1
      | .reader _ => st
  | _, _ => st

/-- Invoke the current-epoch `M`-sub-operation on server `s` when `s` is idle and not yet done. -/
def invokeMSubOp {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (s : Fin (2 * f + 1)) (st : MWAbdState k f M.LState) : MWAbdState k f M.LState :=
  if st.subActive s = none ∧ s ∉ st.done then
    match M.alg.nextAction c (st.subState s) with
    | .idle => match st.phase with
        | .readPhase | .writeRead _ =>
            { st with
              subState := Function.update st.subState s (M.alg.onInvokeRead c (st.subState s))
              subActive := Function.update st.subActive s (some .read)
              subEpoch := Function.update st.subEpoch s st.epoch }
        | .writeWrite raw _ => match c with
            | .writer i =>
                { st with
                  subState := Function.update st.subState s (M.alg.onInvokeWrite i (st.subState s) raw)
                  subActive := Function.update st.subActive s (some (.write raw))
                  subEpoch := Function.update st.subEpoch s st.epoch }
            | .reader _ => st
        | _ => st
    | _ => st
  else st

/-- Synchronize server `s`: finish any ready sub-op, start the current-epoch sub-op if idle, and
finish it immediately if it returns in zero low-level steps. -/
def syncServer {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (s : Fin (2 * f + 1)) (st : MWAbdState k f M.LState) : MWAbdState k f M.LState :=
  completeMSubOp M f c s (invokeMSubOp M f c s (completeMSubOp M f c s st))

/-- Synchronize all `2f + 1` servers in fixed order. -/
def syncAllServers {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (st : MWAbdState k f M.LState) : MWAbdState k f M.LState :=
  (List.finRange (2 * f + 1)).foldl (fun acc s => syncServer M f c s acc) st

/-- Advance the high-level MW-ABD phase once a quorum of `f + 1` servers completes. -/
def checkQuorum {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (st : MWAbdState k f M.LState) : MWAbdState k f M.LState :=
  if f + 1 ≤ st.done.card then
    match st.phase with
    | .readPhase => { st with phase := .readyRead (decodeVal k st.bestRaw) }
    | .writeRead v =>
        { st with phase := .writeWrite (encodeTsVal k (decodeTs k st.bestRaw + 1) v) v
                  epoch := st.epoch + 1, done := ∅ }
    | .writeWrite _ _ => { st with phase := .readyWrite }
    | _ => st
  else st

/-- Two-pass synchronization and quorum advancement reaching a settled local fixed point. -/
def syncAndAdvance {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (st : MWAbdState k f M.LState) : MWAbdState k f M.LState :=
  checkQuorum M f (syncAllServers M f c (checkQuorum M f (syncAllServers M f c st)))

/-- Round-robin search over `Fin (2 * f + 1)` starting at `idx` for the first server whose `M`
copy wants to trigger a base-register operation. -/
def findTriggerServerAux {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (st : MWAbdState k f M.LState) : ℕ → ℕ → Option (Fin (2 * f + 1) × Fin ℓ × RWOp M.RegVal × M.LState)
  | _, 0 => none
  | idx, fuel + 1 =>
      let s : Fin (2 * f + 1) := ⟨idx % (2 * f + 1), Nat.mod_lt _ (by omega)⟩
      match M.alg.nextAction c (st.subState s) with
      | .trigger r op subSt' => some (s, r, op, subSt')
      | _ => findTriggerServerAux M f c st (idx + 1) fuel

/-- **Inline `2f + 1` Max-Register MW-ABD Emulation (`[ChocklerS17-E3]`):** Constructs an
`f`-tolerant wait-free `WS-Regular` `k`-writer register over `Fin (k + 1)` using `2f + 1`
servers and `(2f + 1) * ℓ` atomic MWMR base registers from `M : MaxRegImpl k ℓ`. -/
def mwAbdFromMaxReg {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) :
    FaultProneAlg k (Fin (2 * f + 1)) (Fin (2 * f + 1) × Fin ℓ) (Fin (k + 1)) M.RegVal (MWAbdState k f M.LState) where
  δ := Prod.fst
  initVal := ⟨0, Nat.succ_pos k⟩
  initReg := fun b => M.alg.initReg b.2
  initState := initMWAbdState M f
  onInvokeWrite := fun i st v =>
    syncAndAdvance M f (.writer i) { st with phase := .writeRead v, epoch := st.epoch + 1, done := ∅, bestRaw := 0 }
  onInvokeRead := fun c st =>
    syncAndAdvance M f c { st with phase := .readPhase, epoch := st.epoch + 1, done := ∅, bestRaw := 0 }
  onRespond := fun c st b out =>
    syncAndAdvance M f c
      { st with subState := Function.update st.subState b.1 (M.alg.onRespond c (st.subState b.1) b.2 out) }
  nextAction := fun c st => match st.phase with
    | .idle => .idle
    | .readyRead v => .returnRead v { st with phase := .idle, done := ∅, bestRaw := 0 }
    | .readyWrite => .returnWrite { st with phase := .idle, done := ∅, bestRaw := 0 }
    | .readPhase | .writeRead _ | .writeWrite _ _ =>
        match findTriggerServerAux M f c st st.cursor (2 * f + 1) with
        | some (s, r, op, subSt') =>
            let st1 : MWAbdState k f M.LState :=
              { st with subState := Function.update st.subState s subSt', cursor := (s.val + 1) % (2 * f + 1) }
            .trigger (s, r) op (syncAndAdvance M f c st1)
        | none => .idle

/-- Every client starts locally idle in `mwAbdFromMaxReg`. -/
theorem mwAbdFromMaxReg_initIdle {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k) :
    (mwAbdFromMaxReg M f).nextAction c ((mwAbdFromMaxReg M f).initState c) = .idle := rfl

/-- `findTriggerServerAux` returns the trigger-ready server at minimal cyclic distance from `idx`,
or `none` iff no server within `fuel` steps wants to trigger. -/
theorem findTriggerServerAux_spec {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (st : MWAbdState k f M.LState) :
    ∀ (fuel idx : ℕ),
      (∀ s r op subSt',
        findTriggerServerAux M f c st idx fuel = some (s, r, op, subSt') →
        M.alg.nextAction c (st.subState s) = .trigger r op subSt' ∧
        ∃ d < fuel, s.val = (idx + d) % (2 * f + 1) ∧
          ∀ d' < d, ∀ r' op' subSt'',
            M.alg.nextAction c (st.subState ⟨(idx + d') % (2 * f + 1), Nat.mod_lt _ (by omega)⟩) ≠
              .trigger r' op' subSt'') ∧
      (findTriggerServerAux M f c st idx fuel = none →
        ∀ d < fuel, ∀ r op subSt',
          M.alg.nextAction c (st.subState ⟨(idx + d) % (2 * f + 1), Nat.mod_lt _ (by omega)⟩) ≠
            .trigger r op subSt') := by
  intro fuel; induction fuel with
  | zero => intro idx; exact ⟨(fun _ _ _ _ h => by cases h), fun _ d hd => by omega⟩
  | succ n ih =>
    intro idx; refine ⟨fun s r op subSt' h => ?_, fun h d hd r op subSt' htr => ?_⟩
    · simp only [findTriggerServerAux] at h
      cases hna : M.alg.nextAction c (st.subState ⟨idx % (2 * f + 1), Nat.mod_lt _ (by omega)⟩) with
      | trigger r0 op0 st0 =>
        simp only [hna, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨hna, 0, Nat.succ_pos _, by simp, fun d' hd' => by omega⟩
      | idle | returnWrite _ | returnRead _ _ =>
        simp only [hna] at h; obtain ⟨htr, d, hd, hs, hmin⟩ := (ih (idx + 1)).1 s r op subSt' h
        refine ⟨htr, d + 1, Nat.succ_lt_succ hd, by rw [hs]; congr 1; omega, fun d' hd' => ?_⟩
        cases d' with
        | zero => simp [hna]
        | succ d'' => simpa [Nat.add_assoc, Nat.add_comm 1 d''] using hmin d'' (Nat.lt_of_succ_lt_succ hd')
    · simp only [findTriggerServerAux] at h
      cases hna : M.alg.nextAction c (st.subState ⟨idx % (2 * f + 1), Nat.mod_lt _ (by omega)⟩) with
      | trigger _ _ _ => simp [hna] at h
      | idle | returnWrite _ | returnRead _ _ =>
        simp only [hna] at h; cases d with
        | zero => simp [hna] at htr
        | succ d'' =>
          exact (ih (idx + 1)).2 h d'' (Nat.lt_of_succ_lt_succ hd) r op subSt'
            (by simpa [Nat.add_assoc, Nat.add_comm 1 d''] using htr)

/-- Pending-op coupling between a global `mwAbdFromMaxReg` pending op on server `s` and its
per-server `M` counterpart. -/
def PendingMatch {k ℓ f : ℕ} {RegVal : Type} (s : Fin (2 * f + 1))
    (pG : PendingOp k (Fin (2 * f + 1) × Fin ℓ) RegVal) (pM : PendingOp k (Fin ℓ) RegVal) : Prop :=
  pG.id.1 = pM.id.1 ∧ pG.reg = (s, pM.reg) ∧ pG.op = pM.op ∧ pG.linOutcome = pM.linOutcome

/-- `List.Forall₂ (PendingMatch s)` matches global ops on `s` to server ops and preserves
`setPendingLin` and `erasePending` in lockstep. -/
theorem forall₂_pending_match_ops {k ℓ f : ℕ} {RegVal : Type} {s : Fin (2 * f + 1)}
    {gs : List (PendingOp k (Fin (2 * f + 1) × Fin ℓ) RegVal)} {ms : List (PendingOp k (Fin ℓ) RegVal)}
    (hrel : List.Forall₂ (PendingMatch s) gs ms) (hndG : (gs.map PendingOp.id).Nodup)
    (hndM : (ms.map PendingOp.id).Nodup) {pG} (hpG : pG ∈ gs) :
    ∃ pM ∈ ms, PendingMatch s pG pM ∧
      (∀ out, List.Forall₂ (PendingMatch s) (setPendingLin pG.id out gs) (setPendingLin pM.id out ms)) ∧
      List.Forall₂ (PendingMatch s) (erasePending pG.id gs) (erasePending pM.id ms) := by
  induction hrel with
  | nil => cases hpG
  | @cons g m gs' ms' hgm hrest ih =>
    simp only [List.map_cons, List.nodup_cons] at hndG hndM
    rcases List.mem_cons.1 hpG with rfl | hmem
    · refine ⟨m, List.mem_cons_self, hgm, fun out => ?_, by simp [erasePending, hrest]⟩
      simp only [setPendingLin, ↓reduceIte]; exact List.Forall₂.cons ⟨hgm.1, hgm.2.1, hgm.2.2.1, rfl⟩ hrest
    · obtain ⟨pM, hpM, hmatch, hset, herase⟩ := ih hndG.2 hndM.2 hmem
      have hneG : g.id ≠ pG.id := fun h => hndG.1 (h ▸ List.mem_map_of_mem hmem)
      have hneM : m.id ≠ pM.id := fun h => hndM.1 (h ▸ List.mem_map_of_mem hpM)
      exact ⟨pM, List.mem_cons_of_mem m hpM, hmatch,
        fun out => by simp only [setPendingLin, hneG, hneM, ↓reduceIte]; exact List.Forall₂.cons hgm (hset out),
        by simp only [erasePending, hneG, hneM, ↓reduceIte]; exact List.Forall₂.cons hgm herase⟩

/-- Filter commutativity for `setPendingLin` and `erasePending` by server coordinate `p.reg.1 = s`. -/
theorem filter_setPendingLin_erasePending {k ℓ f : ℕ} {RegVal : Type}
    (s : Fin (2 * f + 1)) (opId : OpId k) (out : RWOutcome RegVal)
    {ps : List (PendingOp k (Fin (2 * f + 1) × Fin ℓ) RegVal)}
    (hnd : (ps.map PendingOp.id).Nodup) :
    (setPendingLin opId out ps).filter (fun p => decide (p.reg.1 = s)) =
      setPendingLin opId out (ps.filter (fun p => decide (p.reg.1 = s))) ∧
    (erasePending opId ps).filter (fun p => decide (p.reg.1 = s)) =
      erasePending opId (ps.filter (fun p => decide (p.reg.1 = s))) := by
  have hnoop : ∀ (l : List (PendingOp k (Fin (2 * f + 1) × Fin ℓ) RegVal)),
      (∀ q ∈ l, q.id ≠ opId) → setPendingLin opId out l = l ∧ erasePending opId l = l := by
    intro l; induction l with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons x xs ih =>
      intro hall; have h := ih (fun q hq => hall q (List.mem_cons_of_mem x hq))
      exact ⟨by simp [setPendingLin, hall x List.mem_cons_self, h.1],
        by simp [erasePending, hall x List.mem_cons_self, h.2]⟩
  induction ps with
  | nil => simp [setPendingLin, erasePending]
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih' := ih hnd.2
    have hno : ∀ q ∈ rest.filter (fun p => decide (p.reg.1 = s)), q.id ≠ p.id := fun q hq hEq =>
      hnd.1 (hEq ▸ List.mem_map_of_mem (List.mem_filter.1 hq).1)
    by_cases hid : p.id = opId
    · subst hid; have hn := hnoop _ hno
      by_cases hs : p.reg.1 = s <;> simp [setPendingLin, erasePending, hs, hn.1, hn.2]
    · by_cases hs : p.reg.1 = s <;> simp [setPendingLin, erasePending, hid, hs, ih'.1, ih'.2]

/-- Phase-to-active-operation consistency predicate for `mwAbdFromMaxReg`. -/
abbrev MWAbdPhaseAct {k : ℕ} (ph : MWAbdPhase k) (act : Option (ActiveOp (Fin (k + 1)))) : Prop :=
  (ph = .idle ↔ act = none) ∧ (ph = .readPhase ∨ (∃ v, ph = .readyRead v) ↔ act = some .read) ∧
  (∀ v, ph = .writeRead v → act = some (.write v)) ∧
  (∀ raw v, ph = .writeWrite raw v → act = some (.write v)) ∧
  (ph = .readyWrite → ∃ v, act = some (.write v))

/-- Structural simulation coupling between `mwAbdFromMaxReg` and `2f + 1` crash-free runs of `M`. -/
structure MWAbdCoupling {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ)
    (cfg : Cfg (mwAbdFromMaxReg M f))
    (mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ))
    (mcfg : Fin (2 * f + 1) → Cfg M.alg) : Prop where
  hmValid : ∀ s, ValidRun M.alg (mtr s) (mcfg s)
  hmNoCrash : ∀ s, (mcfg s).crashedServers = ∅
  hmem : ∀ s r, cfg.mem (s, r) = (mcfg s).mem r
  hstate : ∀ c s, (cfg.clientState c).subState s = (mcfg s).clientState c
  hsubAct : ∀ c s, (cfg.clientState c).subActive s = (mcfg s).activeOp c
  hsubIdle : ∀ c s, (cfg.clientState c).subActive s = none → M.alg.nextAction c ((cfg.clientState c).subState s) = .idle
  hsubEpochLe : ∀ c s, (cfg.clientState c).subEpoch s ≤ (cfg.clientState c).epoch
  hdoneNone : ∀ c s, s ∈ (cfg.clientState c).done → (cfg.clientState c).subActive s = none
  hphaseAct : ∀ c, MWAbdPhaseAct (cfg.clientState c).phase (cfg.activeOp c)
  hcrashedC : ∀ s, (mcfg s).crashedClients = cfg.crashedClients
  hpending : ∀ s, List.Forall₂ (PendingMatch s) (cfg.pending.filter (fun p => decide (p.reg.1 = s))) (mcfg s).pending
  hcfgPwf : PendingWellFormed cfg

/-- Client `c`'s active high-level operation in `log` started at step `tStart`. -/
def ClientActiveStart {k : ℕ} {Val : Type} (log : HLLog k Val) (c : Client k) (tStart : ℕ) : Prop :=
  (∃ r ∈ log.reads, r.client = c ∧ r.iv.endCfg = none ∧ r.iv.startCfg = tStart) ∨
  (∃ i, c = .writer i ∧ ∃ w ∈ log.writes, w.writer = i ∧ w.iv.endCfg = none ∧ w.iv.startCfg = tStart)

/-- Per-server scan invariant guaranteeing that a completed write's `raw` value is captured by
client `c`'s current read / write-read phase when server `s` completes. -/
def ScanSlotOk {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ)
    (mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ))
    (c : Client k) (st : MWAbdState k f M.LState) (raw : ℕ) (s : Fin (2 * f + 1)) : Prop :=
  (s ∈ st.done → raw ≤ st.bestRaw) ∧
  (s ∉ st.done → st.subActive s = some .read → st.subEpoch s = st.epoch →
    ∀ mr ∈ (extractHLLog M.alg (mtr s)).reads, mr.client = c → mr.iv.endCfg = none →
      ∃ mw ∈ (extractHLLog M.alg (mtr s)).writes, mw.iv.precedes mr.iv ∧ raw ≤ mw.val) ∧
  (s ∉ st.done → (st.subActive s ≠ some .read ∨ st.subEpoch s < st.epoch) →
    ∃ mw ∈ (extractHLLog M.alg (mtr s)).writes, mw.iv.endCfg.isSome ∧ raw ≤ mw.val)

/-- Active write-phase invariant for `mwAbdFromMaxReg` at write index `idx` and state `st`. -/
abbrev MWAbdWriteInv {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (log : HLLog k (Fin (k + 1)))
    (mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)) (wTs : Fin log.writes.length → ℕ)
    (idx : Fin log.writes.length) (st : MWAbdState k f M.LState) : Prop :=
  (∀ v, st.phase = .writeRead v → wTs idx = 0) ∧
  (∀ raw v, st.phase = .writeWrite raw v →
    0 < wTs idx ∧ raw = encodeTsVal k (wTs idx) v ∧
    (∀ s u, st.subActive s = some (.write u) → st.subEpoch s = st.epoch → u = raw) ∧
    (∀ s ∈ st.done, ∃ mw ∈ (extractHLLog M.alg (mtr s)).writes, mw.iv.endCfg.isSome ∧ raw ≤ mw.val)) ∧
  (st.phase = .readyWrite →
    0 < wTs idx ∧ ∃ Q : Finset (Fin (2 * f + 1)), f + 1 ≤ Q.card ∧
      ∀ s ∈ Q, ∃ mw ∈ (extractHLLog M.alg (mtr s)).writes,
        mw.iv.endCfg.isSome ∧ encodeTsVal k (wTs idx) (log.writes[idx]).val ≤ mw.val)

/-- Active read/scan-phase invariant for `mwAbdFromMaxReg` at client `c`, start `tStart`, state `st`. -/
abbrev MWAbdReadInv {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (log : HLLog k (Fin (k + 1)))
    (mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)) (wTs : Fin log.writes.length → ℕ)
    (c : Client k) (tStart : ℕ) (st : MWAbdState k f M.LState) : Prop :=
  ((st.phase = .readPhase ∨ ∃ v, st.phase = .writeRead v) →
    (∀ idx : Fin log.writes.length, ∀ e, (log.writes[idx]).iv.endCfg = some e → e < tStart →
      ∃ Q : Finset (Fin (2 * f + 1)), f + 1 ≤ Q.card ∧
        ∀ s ∈ Q, ScanSlotOk M f mtr c st (encodeTsVal k (wTs idx) (log.writes[idx]).val) s) ∧
    (st.bestRaw = 0 ∨ ∃ idx₀ : Fin log.writes.length, 0 < wTs idx₀ ∧
      st.bestRaw = encodeTsVal k (wTs idx₀) (log.writes[idx₀]).val)) ∧
  (∀ v, st.phase = .readyRead v →
    v = decodeVal k st.bestRaw ∧
    (∀ idx : Fin log.writes.length, ∀ e, (log.writes[idx]).iv.endCfg = some e → e < tStart →
      encodeTsVal k (wTs idx) (log.writes[idx]).val ≤ st.bestRaw) ∧
    (st.bestRaw = 0 ∨ ∃ idx₀ : Fin log.writes.length, 0 < wTs idx₀ ∧
      st.bestRaw = encodeTsVal k (wTs idx₀) (log.writes[idx₀]).val))

/-- Time-free simulation invariant for `mwAbdFromMaxReg` combining `MWAbdCoupling` with
timestamp monotonicity, quorum persistence, and `WS-Regular` read specifications. -/
structure MWAbdSim {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ)
    (cfg : Cfg (mwAbdFromMaxReg M f)) (log : HLLog k (Fin (k + 1)))
    (mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ))
    (mcfg : Fin (2 * f + 1) → Cfg M.alg) (wTs : Fin log.writes.length → ℕ) : Prop where
  hc : MWAbdCoupling M f cfg mtr mcfg
  hwf : HLLogWellFormed cfg log
  hmWriteOrigin : ∀ s, ∀ mw ∈ (extractHLLog M.alg (mtr s)).writes,
    ∃ idx : Fin log.writes.length, 0 < wTs idx ∧ mw.val = encodeTsVal k (wTs idx) (log.writes[idx]).val
  hwriteMono : ∀ idx₁ idx₂ : Fin log.writes.length,
    (log.writes[idx₁]).iv.precedes (log.writes[idx₂]).iv → 0 < wTs idx₂ → 0 < wTs idx₁ ∧ wTs idx₁ < wTs idx₂
  hcompWriteQuorum : ∀ idx : Fin log.writes.length, (log.writes[idx]).iv.endCfg.isSome →
    0 < wTs idx ∧ ∃ Q : Finset (Fin (2 * f + 1)), f + 1 ≤ Q.card ∧
      ∀ s ∈ Q, ∃ mw ∈ (extractHLLog M.alg (mtr s)).writes,
        mw.iv.endCfg.isSome ∧ encodeTsVal k (wTs idx) (log.writes[idx]).val ≤ mw.val
  hwritePhaseInv : ∀ (i : Fin k) (idx : Fin log.writes.length),
    (log.writes[idx]).writer = i → (log.writes[idx]).iv.endCfg = none →
    MWAbdWriteInv M f log mtr wTs idx (cfg.clientState (.writer i))
  hreadScanInv : ∀ (c : Client k) (tStart : ℕ), ClientActiveStart log c tStart →
    MWAbdReadInv M f log mtr wTs c tStart (cfg.clientState c)
  hcompReadSpec : ∀ rd ∈ log.reads, ∀ v e, rd.retVal = some v → rd.iv.endCfg = some e →
    ∃ rRaw : ℕ, v = decodeVal k rRaw ∧
      (∀ idx : Fin log.writes.length, (log.writes[idx]).iv.precedes rd.iv → wTs idx ≤ decodeTs k rRaw) ∧
      (rRaw = 0 ∨ ∃ idx₀ : Fin log.writes.length, 0 < wTs idx₀ ∧
        rRaw = encodeTsVal k (wTs idx₀) (log.writes[idx₀]).val ∧ ¬ rd.iv.precedes (log.writes[idx₀]).iv)

/-- Helper: preserve `ScanSlotOk` across a single-server step `aM` at `s₀` for any client `c`
whose local state is unchanged and for whom `aM` does not create a new incomplete read. -/
theorem scanSlotOk_lift_step {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {s₀ : Fin (2 * f + 1)} {aM : StepAct k Unit ℕ} {mcfgS' : Cfg M.alg}
    {c : Client k} {st : MWAbdState k f M.LState} {raw : ℕ} {s : Fin (2 * f + 1)}
    (hrun : ValidRun M.alg (mtr s₀) (mcfg s₀)) (hstep : stepCfg M.alg (mcfg s₀) aM = some mcfgS')
    (hmemR : ∀ mr ∈ (extractHLLog M.alg (mtr s₀ ++ [aM])).reads, mr.client = c → mr.iv.endCfg = none →
      mr ∈ (extractHLLog M.alg (mtr s₀)).reads)
    (hok : ScanSlotOk M f mtr c st raw s) :
    ScanSlotOk M f (Function.update mtr s₀ (mtr s₀ ++ [aM])) c st raw s := by
  refine ⟨hok.1, fun hnd ha heq mr hmr hmc hmn => ?_, fun hnd hdisj => ?_⟩
  · by_cases hs : s = s₀
    · subst hs; simp only [Function.update_self] at hmr ⊢
      obtain ⟨mw, hmw, hp, hle⟩ := hok.2.1 hnd ha heq mr (hmemR mr hmr hmc hmn) hmc hmn
      exact ⟨mw, stepHLLog_comp_write_mem hrun hstep hmw (by rcases hp with ⟨e, he, _⟩; simp [he]), hp, hle⟩
    · simp only [Function.update_of_ne hs] at hmr ⊢; exact hok.2.1 hnd ha heq mr hmr hmc hmn
  · by_cases hs : s = s₀
    · subst hs; simp only [Function.update_self]; obtain ⟨mw, hmw, hc, hle⟩ := hok.2.2 hnd hdisj
      exact ⟨mw, stepHLLog_comp_write_mem hrun hstep hmw hc, hc, hle⟩
    · simp only [Function.update_of_ne hs]; exact hok.2.2 hnd hdisj

/-- **Factored Single-Server Lifter (Time-Free):** Lifts `MWAbdSim` across any single-server
`M`-step `aM` at `s₀` when `log'.writes = log.writes` and `log'.reads = log.reads`. -/
theorem mwAbdSim_singleServer {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg cfg' : Cfg (mwAbdFromMaxReg M f)} {log log' : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ} {s₀ : Fin (2 * f + 1)} {aM : StepAct k Unit ℕ} {mcfgS' : Cfg M.alg}
    (hsim : MWAbdSim M f cfg log mtr mcfg wTs) (hwEq : log'.writes = log.writes) (hrEq : log'.reads = log.reads)
    (hstepM : stepCfg M.alg (mcfg s₀) aM = some mcfgS') (hmNoCrS : mcfgS'.crashedServers = ∅)
    (hmem' : ∀ s r, cfg'.mem (s, r) = (Function.update mcfg s₀ mcfgS' s).mem r)
    (hstate' : ∀ c s, (cfg'.clientState c).subState s = (Function.update mcfg s₀ mcfgS' s).clientState c)
    (hsubAct' : ∀ c s, (cfg'.clientState c).subActive s = (Function.update mcfg s₀ mcfgS' s).activeOp c)
    (hsubIdle' : ∀ c s, (cfg'.clientState c).subActive s = none →
      M.alg.nextAction c ((cfg'.clientState c).subState s) = .idle)
    (hsubEpochLe' : ∀ c s, (cfg'.clientState c).subEpoch s ≤ (cfg'.clientState c).epoch)
    (hdoneNone' : ∀ c s, s ∈ (cfg'.clientState c).done → (cfg'.clientState c).subActive s = none)
    (hphaseAct' : ∀ c, MWAbdPhaseAct (cfg'.clientState c).phase (cfg'.activeOp c))
    (hcrashedC' : mcfgS'.crashedClients = cfg'.crashedClients ∧ cfg'.crashedClients = cfg.crashedClients)
    (hpending' : ∀ s, List.Forall₂ (PendingMatch s)
      (cfg'.pending.filter (fun p => decide (p.reg.1 = s))) (Function.update mcfg s₀ mcfgS' s).pending)
    (hcfgPwf' : PendingWellFormed cfg') (hwf' : HLLogWellFormed cfg' log')
    (hmWriteOriginS : ∀ mw ∈ (extractHLLog M.alg (mtr s₀ ++ [aM])).writes,
      ∃ idx : Fin log.writes.length, 0 < wTs idx ∧ mw.val = encodeTsVal k (wTs idx) (log.writes[idx]).val)
    (hwritePhase' : ∀ (i : Fin k) (idx : Fin log.writes.length),
      (log.writes[idx]).writer = i → (log.writes[idx]).iv.endCfg = none →
      MWAbdWriteInv M f log (Function.update mtr s₀ (mtr s₀ ++ [aM])) wTs idx (cfg'.clientState (.writer i)))
    (hreadScan' : ∀ (c : Client k) (tStart : ℕ), ClientActiveStart log c tStart →
      MWAbdReadInv M f log (Function.update mtr s₀ (mtr s₀ ++ [aM])) wTs c tStart (cfg'.clientState c)) :
    MWAbdSim M f cfg' log' (Function.update mtr s₀ (mtr s₀ ++ [aM])) (Function.update mcfg s₀ mcfgS')
      (fun idx => wTs ⟨idx.val, by rw [← hwEq]; exact idx.isLt⟩) := by
  cases log'; cases log; dsimp only at hwEq hrEq hwf' hmWriteOriginS hwritePhase' hreadScan'
  subst hwEq; subst hrEq
  exact {
    hc := {
      hmValid := fun s => by
        by_cases hs : s = s₀
        · subst hs; simp only [Function.update_self]; unfold ValidRun
          rw [execTrace_append, hsim.hc.hmValid s]; simp [execTrace, hstepM]
        · simp [Function.update_of_ne hs, hsim.hc.hmValid s]
      hmNoCrash := fun s => by by_cases hs : s = s₀ <;> simp [hs, hmNoCrS, hsim.hc.hmNoCrash s]
      hmem := hmem', hstate := hstate', hsubAct := hsubAct', hsubIdle := hsubIdle', hsubEpochLe := hsubEpochLe'
      hdoneNone := hdoneNone', hphaseAct := hphaseAct', hpending := hpending', hcfgPwf := hcfgPwf'
      hcrashedC := fun s => by by_cases hs : s = s₀ <;> simp [hs, hcrashedC'.1, hcrashedC'.2, hsim.hc.hcrashedC s] }
    hwf := hwf'
    hmWriteOrigin := fun s mw hmw => by
      by_cases hs : s = s₀
      · subst hs; simp only [Function.update_self] at hmw; exact hmWriteOriginS mw hmw
      · simp only [Function.update_of_ne hs] at hmw; exact hsim.hmWriteOrigin s mw hmw
    hwriteMono := hsim.hwriteMono
    hcompWriteQuorum := fun idx hc => by
      obtain ⟨hp, Q, hQ, hQs⟩ := hsim.hcompWriteQuorum idx hc; refine ⟨hp, Q, hQ, fun s hs => ?_⟩
      obtain ⟨mw, hmw, hmc, hle⟩ := hQs s hs; by_cases heq : s = s₀
      · subst heq; exact ⟨mw, by simp [stepHLLog_comp_write_mem (hsim.hc.hmValid s) hstepM hmw hmc], hmc, hle⟩
      · exact ⟨mw, by simp [Function.update_of_ne heq, hmw], hmc, hle⟩
    hwritePhaseInv := hwritePhase', hreadScanInv := hreadScan', hcompReadSpec := hsim.hcompReadSpec }

/-- Lift `MWAbdWriteInv` across updates that preserve write-phase fields and extend completed sub-writes. -/
private theorem mwAbdWriteInv_lift_writes {k ℓ f : ℕ} {M : MaxRegImpl k ℓ}
    {log : HLLog k (Fin (k + 1))} {mtr mtr' : Fin (2 * f + 1) → List (StepAct k Unit ℕ)}
    {wTs : Fin log.writes.length → ℕ} {idx : Fin log.writes.length} {st st' : MWAbdState k f M.LState}
    (h : MWAbdWriteInv M f log mtr wTs idx st) (hph : st'.phase = st.phase) (hep : st'.epoch = st.epoch)
    (hsa : st'.subActive = st.subActive) (hse : st'.subEpoch = st.subEpoch) (hdn : st'.done = st.done)
    (hlw : ∀ s raw, (∃ mw ∈ (extractHLLog M.alg (mtr s)).writes, mw.iv.endCfg.isSome ∧ raw ≤ mw.val) →
      ∃ mw ∈ (extractHLLog M.alg (mtr' s)).writes, mw.iv.endCfg.isSome ∧ raw ≤ mw.val) :
    MWAbdWriteInv M f log mtr' wTs idx st' := by
  dsimp only [MWAbdWriteInv] at h ⊢; rw [hph, hep, hsa, hse, hdn]
  exact ⟨h.1, fun raw v hp => let ⟨a1, a2, a3, a4⟩ := h.2.1 raw v hp
      ⟨a1, a2, a3, fun s hs => hlw s raw (a4 s hs)⟩,
    fun hp => let ⟨a1, Q, hQ, hQs⟩ := h.2.2 hp; ⟨a1, Q, hQ, fun s hs => hlw s _ (hQs s hs)⟩⟩

/-- Specialized lifter for `completeMSubOp` and `invokeMSubOp`. -/
theorem mwAbdSim_serverClientOp {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ} {c : Client k} {s₀ : Fin (2 * f + 1)} {aM : StepAct k Unit ℕ}
    {subSt' : M.LState} {newSubAct : Option (ActiveOp ℕ)} {stNew : MWAbdState k f M.LState}
    (hsim : MWAbdSim M f cfg log mtr mcfg wTs)
    (hstepM : stepCfg M.alg (mcfg s₀) aM = some
      { mcfg s₀ with clientState := Function.update (mcfg s₀).clientState c subSt',
                     activeOp := Function.update (mcfg s₀).activeOp c newSubAct })
    (hph : stNew.phase = (cfg.clientState c).phase) (hep : stNew.epoch = (cfg.clientState c).epoch)
    (hsubSt : stNew.subState = Function.update (cfg.clientState c).subState s₀ subSt')
    (hsubAct : stNew.subActive = Function.update (cfg.clientState c).subActive s₀ newSubAct)
    (hsubEp : ∀ s, stNew.subEpoch s ≤ stNew.epoch)
    (hsubIdleS : newSubAct = none → M.alg.nextAction c subSt' = .idle)
    (hdoneS : ∀ s ∈ stNew.done, stNew.subActive s = none)
    (hmWriteOriginS : ∀ mw ∈ (extractHLLog M.alg (mtr s₀ ++ [aM])).writes,
      ∃ idx : Fin log.writes.length, 0 < wTs idx ∧ mw.val = encodeTsVal k (wTs idx) (log.writes[idx]).val)
    (hotherReads : ∀ cl ≠ c, ∀ mr ∈ (extractHLLog M.alg (mtr s₀ ++ [aM])).reads,
      mr.client = cl → mr.iv.endCfg = none → mr ∈ (extractHLLog M.alg (mtr s₀)).reads)
    (hwriteC : ∀ (i : Fin k) (idx : Fin log.writes.length),
      (Client.writer i : Client k) = c → (log.writes[idx]).writer = i → (log.writes[idx]).iv.endCfg = none →
      MWAbdWriteInv M f log (Function.update mtr s₀ (mtr s₀ ++ [aM])) wTs idx stNew)
    (hreadC : ∀ tStart : ℕ, ClientActiveStart log c tStart →
      MWAbdReadInv M f log (Function.update mtr s₀ (mtr s₀ ++ [aM])) wTs c tStart stNew) :
    ∃ mtr' mcfg', MWAbdSim M f { cfg with clientState := Function.update cfg.clientState c stNew } log mtr' mcfg' wTs ∧
      ∀ s, s ≠ s₀ → mtr' s = mtr s ∧ mcfg' s = mcfg s := by
  have hlw : ∀ s raw, (∃ mw ∈ (extractHLLog M.alg (mtr s)).writes, mw.iv.endCfg.isSome ∧ raw ≤ mw.val) →
      ∃ mw ∈ (extractHLLog M.alg (Function.update mtr s₀ (mtr s₀ ++ [aM]) s)).writes,
        mw.iv.endCfg.isSome ∧ raw ≤ mw.val := by
    rintro s raw ⟨mw, hmw, hc, hle⟩; by_cases hs : s = s₀
    · subst hs; exact ⟨mw, by simp [stepHLLog_comp_write_mem (hsim.hc.hmValid s) hstepM hmw hc], hc, hle⟩
    · exact ⟨mw, by simp [Function.update_of_ne hs, hmw], hc, hle⟩
  refine ⟨_, _, ⟨mwAbdSim_singleServer hsim rfl rfl hstepM (hsim.hc.hmNoCrash s₀)
    (fun s r => by by_cases hs : s = s₀ <;> simp [hs, hsim.hc.hmem, Function.update_of_ne])
    (fun cl s => by
      dsimp only; by_cases hcl : cl = c <;> by_cases hs : s = s₀ <;>
        simp [hcl, hs, hsubSt, Function.update_of_ne, hsim.hc.hstate])
    (fun cl s => by
      dsimp only; by_cases hcl : cl = c <;> by_cases hs : s = s₀ <;>
        simp [hcl, hs, hsubAct, Function.update_of_ne, hsim.hc.hsubAct])
    (fun cl s hn => by
      dsimp only at hn ⊢; by_cases hcl : cl = c
      · subst hcl; simp only [Function.update_self, hsubAct, hsubSt] at hn ⊢; by_cases hs : s = s₀
        · subst hs; simp only [Function.update_self] at hn ⊢; exact hsubIdleS hn
        · simp only [Function.update_of_ne hs] at hn ⊢; exact hsim.hc.hsubIdle cl s hn
      · simp only [Function.update_of_ne hcl] at hn ⊢; exact hsim.hc.hsubIdle cl s hn)
    (fun cl s => by by_cases hcl : cl = c <;> simp [hcl, hsubEp, Function.update_of_ne, hsim.hc.hsubEpochLe])
    (fun cl s hd => by
      dsimp only at hd ⊢; by_cases hcl : cl = c
      · subst hcl; simp only [Function.update_self] at hd ⊢; exact hdoneS s hd
      · simp only [Function.update_of_ne hcl] at hd ⊢; exact hsim.hc.hdoneNone cl s hd)
    (fun cl => by
      by_cases hcl : cl = c
      · subst hcl; simpa only [Function.update_self, hph] using hsim.hc.hphaseAct cl
      · simpa only [Function.update_of_ne hcl] using hsim.hc.hphaseAct cl)
    ⟨hsim.hc.hcrashedC s₀, rfl⟩
    (fun s => by by_cases hs : s = s₀ <;> simp [hs, Function.update_of_ne, hsim.hc.hpending])
    hsim.hc.hcfgPwf ⟨hsim.hwf.hwriteBounds, hsim.hwf.hreadBounds, hsim.hwf.hwriteActive,
      hsim.hwf.hreadActive, hsim.hwf.hreaderNoWrite⟩ hmWriteOriginS
    (fun i idx hi he => by
      dsimp only; by_cases hci : (Client.writer i : Client k) = c
      · rw [hci, Function.update_self]; exact hwriteC i idx hci hi he
      · rw [Function.update_of_ne hci]
        exact mwAbdWriteInv_lift_writes (hsim.hwritePhaseInv i idx hi he) rfl rfl rfl rfl rfl hlw)
    (fun cl tStart ht => by
      dsimp only; by_cases hcl : cl = c
      · subst hcl; rw [Function.update_self]; exact hreadC tStart ht
      · rw [Function.update_of_ne hcl]; have h := hsim.hreadScanInv cl tStart ht
        exact ⟨fun hp => let ⟨a1, a2⟩ := h.1 hp
            ⟨fun idx e he hlt => let ⟨Q, hQ, hQs⟩ := a1 idx e he hlt
              ⟨Q, hQ, fun s hs => scanSlotOk_lift_step (hsim.hc.hmValid s₀) hstepM
                (hotherReads cl hcl) (hQs s hs)⟩, a2⟩, h.2⟩),
    fun s hs => ⟨Function.update_of_ne hs _ _, Function.update_of_ne hs _ _⟩⟩⟩

/-- Preservation of `MWAbdSim` across `completeMSubOp`. -/
theorem mwAbdSim_completeMSubOp {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ}
    (hsim : MWAbdSim M f cfg log mtr mcfg wTs)
    (c : Client k) (hnc : c ∉ cfg.crashedClients) (s₀ : Fin (2 * f + 1)) :
    ∃ mtr' mcfg',
      MWAbdSim M f
        { cfg with clientState :=
            Function.update cfg.clientState c (completeMSubOp M f c s₀ (cfg.clientState c)) }
        log mtr' mcfg' wTs ∧
      ∀ s, s ≠ s₀ → mtr' s = mtr s ∧ mcfg' s = mcfg s := by
  let st := cfg.clientState c
  have hncM : c ∉ (mcfg s₀).crashedClients := by rw [hsim.hc.hcrashedC s₀]; exact hnc
  have hwfM := validRun_hlLogWellFormed (hsim.hc.hmValid s₀)
  cases hact : st.subActive s₀ with
  | none =>
    exact ⟨mtr, mcfg, by simpa [completeMSubOp, st, hact, Function.update_eq_self] using hsim,
      fun _ _ => ⟨rfl, rfl⟩⟩
  | some ao => cases ao with
    | read =>
      cases hna : M.alg.nextAction c (st.subState s₀) with
      | idle | trigger _ _ _ | returnWrite _ =>
        exact ⟨mtr, mcfg, by simpa [completeMSubOp, st, hact, hna, Function.update_eq_self] using hsim,
          fun _ _ => ⟨rfl, rfl⟩⟩
      | returnRead raw subSt' =>
        have hactM : (mcfg s₀).activeOp c = some .read := by rw [← hsim.hc.hsubAct c s₀]; exact hact
        have hnaM : M.alg.nextAction c ((mcfg s₀).clientState c) = .returnRead raw subSt' := by
          rw [← hsim.hc.hstate c s₀]; exact hna
        have hstepM : stepCfg M.alg (mcfg s₀) (.returnRead c) = some { mcfg s₀ with
            clientState := Function.update (mcfg s₀).clientState c subSt',
            activeOp := Function.update (mcfg s₀).activeOp c none } := by simp [stepCfg, hncM, hactM, hnaM]
        have hsnoc := extractHLLog_snoc M.alg (hsim.hc.hmValid s₀) hstepM
        have hvalS' : ValidRun M.alg (mtr s₀ ++ [.returnRead c]) { mcfg s₀ with
            clientState := Function.update (mcfg s₀).clientState c subSt',
            activeOp := Function.update (mcfg s₀).activeOp c none } := by
          unfold ValidRun; rw [execTrace_append, hsim.hc.hmValid s₀]; simp [execTrace, hstepM]
        obtain ⟨rIdx, hrC, hrN, hrU⟩ := (hwfM.hreadActive c).1 hactM
        have hbdR := (hwfM.hreadBounds _ (List.getElem_mem rIdx.isLt)).2.1
        have hbdR' : ((extractHLLog M.alg (mtr s₀)).reads[rIdx]).iv.startCfg ≤
            (extractHLLog M.alg (mtr s₀)).stepIdx + 1 := by simp only [Fin.getElem_fin]; omega
        obtain ⟨_, hrGet⟩ := finishLastRead_eq_set (v := raw)
          (t := (extractHLLog M.alg (mtr s₀)).stepIdx + 1) hrC hrN hbdR' hrU
        let mrDone : HLReadOp k ℕ := ⟨((extractHLLog M.alg (mtr s₀)).reads[rIdx]).client, some raw,
          ⟨((extractHLLog M.alg (mtr s₀)).reads[rIdx]).iv.startCfg,
            some ((extractHLLog M.alg (mtr s₀)).stepIdx + 1), fun _ he => by cases he; exact hbdR'⟩⟩
        have hmrDoneMem : mrDone ∈ (extractHLLog M.alg (mtr s₀ ++ [.returnRead c])).reads := by
          rw [hsnoc]; simp only [stepHLLog, hnaM]; have := hrGet rIdx; simp only [↓reduceIte] at this
          dsimp only [mrDone]; rw [← this]; exact List.getElem_mem _
        have hspecR := isAtomicMaxReg_read_spec M.hatomic hvalS' (hsim.hc.hmNoCrash s₀) hmrDoneMem rfl rfl
        have hwEq : (extractHLLog M.alg (mtr s₀ ++ [.returnRead c])).writes =
            (extractHLLog M.alg (mtr s₀)).writes := by rw [hsnoc]; simp only [stepHLLog, hnaM]
        let st1 : MWAbdState k f M.LState :=
          { st with
            subState := Function.update st.subState s₀ subSt',
            subActive := Function.update st.subActive s₀ none }
        let stNew := completeMSubOp M f c s₀ st
        have hstEq : stNew = (match st.phase with
            | .readPhase | .writeRead _ => if st.subEpoch s₀ = st.epoch then
                { st1 with bestRaw := max st.bestRaw raw, done := insert s₀ st.done } else st1
            | _ => st1) := by simp [stNew, completeMSubOp, hact, hna, st1]
        have hf : stNew.phase = st.phase ∧ stNew.epoch = st.epoch ∧
            stNew.subState = Function.update st.subState s₀ subSt' ∧
            stNew.subActive = Function.update st.subActive s₀ none ∧ stNew.subEpoch = st.subEpoch ∧
            (∀ s ∈ stNew.done, s ∈ st.done ∨ s = s₀) := by
          rw [hstEq]; dsimp only [st1]; cases st.phase with
          | readPhase | writeRead _ =>
            dsimp only; split_ifs
            · exact ⟨rfl, rfl, rfl, rfl, rfl, fun s h => (Finset.mem_insert.1 h).symm⟩
            · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩
          | _ => dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩
        refine mwAbdSim_serverClientOp (stNew := stNew) hsim hstepM hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1
          (fun s => by rw [hf.2.2.2.2.1, hf.2.1]; exact hsim.hc.hsubEpochLe c s)
          (fun _ => M.hretReadIdle c _ raw subSt' hna)
          (fun s hd => by
            rw [hf.2.2.2.1]; rcases hf.2.2.2.2.2 s hd with h | rfl
            · by_cases hs : s = s₀
              · subst hs; simp
              · simp [Function.update_of_ne hs]; exact hsim.hc.hdoneNone c s h
            · simp)
          (fun mw hmw => hsim.hmWriteOrigin s₀ mw (by rwa [hwEq] at hmw))
          (fun _ _ mr hmr _ hmn => by
            rw [hsnoc] at hmr; simp only [stepHLLog, hnaM] at hmr; obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hmr
            have hm' : m < (extractHLLog M.alg (mtr s₀)).reads.length := by omega
            have hg := hrGet ⟨m, hm'⟩; by_cases hmeq : (⟨m, hm'⟩ : Fin _) = rIdx
            · simp only [hmeq, ↓reduceIte] at hg; rw [hg] at hmn; simp at hmn
            · simp only [hmeq, ↓reduceIte, Fin.getElem_fin] at hg; rw [hg]; exact List.getElem_mem hm')
          (fun i idx hci hi he => by
            have hlwR : ∀ s raw, (∃ mw ∈ (extractHLLog M.alg (mtr s)).writes, mw.iv.endCfg.isSome ∧ raw ≤ mw.val) →
                ∃ mw ∈ (extractHLLog M.alg (Function.update mtr s₀ (mtr s₀ ++ [.returnRead c]) s)).writes,
                  mw.iv.endCfg.isSome ∧ raw ≤ mw.val := fun s _ ⟨mw, hmw, hc, hle⟩ => by
              by_cases hss : s = s₀
              · subst hss; exact ⟨mw, by rw [Function.update_self, hwEq]; exact hmw, hc, hle⟩
              · exact ⟨mw, by simp [Function.update_of_ne hss, hmw], hc, hle⟩
            have hold := hsim.hwritePhaseInv i idx hi he; rw [hci] at hold
            refine ⟨fun v hv => hold.1 v (by rwa [hf.1] at hv), fun raw' v hp => ?_, fun hp => ?_⟩
            · have hp0 : st.phase = .writeWrite raw' v := by rwa [hf.1] at hp
              obtain ⟨a1, a2, a3, a4⟩ := hold.2.1 raw' v hp0
              refine ⟨a1, a2, fun s u ha heq => ?_,
                fun s hs => hlwR s raw' (a4 s (by rwa [hstEq, hp0] at hs))⟩
              rw [hf.2.2.2.1] at ha; rw [hf.2.2.2.2.1, hf.2.1] at heq; by_cases hss : s = s₀
              · subst hss; simp at ha
              · rw [Function.update_of_ne hss] at ha; exact a3 s u ha heq
            · obtain ⟨a1, Q, hQ, hQs⟩ := hold.2.2 (by rwa [hf.1] at hp)
              exact ⟨a1, Q, hQ, fun s hs => hlwR s _ (hQs s hs)⟩)
          (fun tStart ht => by
            have hold := hsim.hreadScanInv c tStart ht
            refine ⟨fun hph => ?_, fun v hv => by
              have hv0 : st.phase = .readyRead v := by rwa [hf.1] at hv
              rw [show stNew.bestRaw = st.bestRaw by rw [hstEq, hv0]]; exact hold.2 v hv0⟩
            have hph0 : st.phase = .readPhase ∨ ∃ v, st.phase = .writeRead v := by rwa [hf.1] at hph
            obtain ⟨hscan, hbest⟩ := hold.1 hph0
            have hnewFields : stNew.bestRaw = (if st.subEpoch s₀ = st.epoch then max st.bestRaw raw else st.bestRaw) ∧
                (s₀ ∈ stNew.done ↔ st.subEpoch s₀ = st.epoch ∨ s₀ ∈ st.done) ∧
                (∀ s, s ≠ s₀ → (s ∈ stNew.done ↔ s ∈ st.done)) := by
              rcases hph0 with hp | ⟨v, hp⟩ <;> rw [hstEq, hp] <;> split_ifs with heq <;>
                (dsimp only [st1]; simp [heq, Finset.mem_insert]; try (intro s hs; simp [hs]))
            have hbestLe : st.bestRaw ≤ stNew.bestRaw := by
              rw [hnewFields.1]; split_ifs
              · exact le_max_left _ _
              · exact le_refl _
            refine ⟨fun idx e he hlt => ?_, ?_⟩
            · obtain ⟨Q, hQ, hQs⟩ := hscan idx e he hlt; refine ⟨Q, hQ, fun s hs => ?_⟩; have hs0 := hQs s hs
              by_cases hss : s = s₀
              · subst hss
                have hnd0 : s ∉ st.done := fun hd => by
                  have := hsim.hc.hdoneNone c s hd; rw [hact] at this; cases this
                refine ⟨fun hdNew => ?_, fun _ ha => by rw [hf.2.2.2.1] at ha; simp at ha, fun hdNew _ => ?_⟩
                · rw [hnewFields.2.1] at hdNew; rcases hdNew with heq | hd0
                  · obtain ⟨mw, hmw, hprec, hle⟩ := hs0.2.1 hnd0 hact heq _ (List.getElem_mem rIdx.isLt) hrC hrN
                    rw [hnewFields.1]; simp only [heq, ↓reduceIte]
                    exact le_trans hle (le_trans (hspecR.1 mw (by rwa [hwEq]) hprec) (le_max_right _ _))
                  · exact False.elim (hnd0 hd0)
                · rcases Nat.lt_or_eq_of_le (hsim.hc.hsubEpochLe c s) with hltE | heqE
                  · obtain ⟨mw, hmw, hc, hle⟩ := hs0.2.2 hnd0 (Or.inr hltE)
                    exact ⟨mw, by simp [hwEq, hmw], hc, hle⟩
                  · exact False.elim (hdNew (hnewFields.2.1.2 (Or.inl heqE)))
              · have hdoneIff := hnewFields.2.2 s hss
                refine ⟨fun hd => le_trans (hs0.1 (hdoneIff.1 hd)) hbestLe, fun hnd ha heq mr hmr hmc hmn => ?_,
                  fun hnd hdisj => ?_⟩
                · rw [hf.2.2.2.1, Function.update_of_ne hss] at ha; rw [hf.2.2.2.2.1, hf.2.1] at heq
                  simp only [Function.update_of_ne hss] at hmr ⊢
                  exact hs0.2.1 (mt hdoneIff.2 hnd) ha heq mr hmr hmc hmn
                · rw [hf.2.2.2.1, Function.update_of_ne hss, hf.2.2.2.2.1, hf.2.1] at hdisj
                  simp only [Function.update_of_ne hss]; exact hs0.2.2 (mt hdoneIff.2 hnd) hdisj
            · rw [hnewFields.1]; split_ifs with heq
              · rcases Nat.le_total raw st.bestRaw with hle | hle
                · rw [max_eq_left hle]; exact hbest
                · rw [max_eq_right hle]; rcases hspecR.2 with rfl | ⟨mw, hmw, rfl, _⟩
                  · exact Or.inl rfl
                  · rw [hwEq] at hmw; exact Or.inr (hsim.hmWriteOrigin s₀ mw hmw)
              · exact hbest)
    | write u0 =>
      cases hna : M.alg.nextAction c (st.subState s₀) with
      | idle | trigger _ _ _ | returnRead _ _ =>
        exact ⟨mtr, mcfg, by simpa [completeMSubOp, st, hact, hna, Function.update_eq_self] using hsim,
          fun _ _ => ⟨rfl, rfl⟩⟩
      | returnWrite subSt' =>
        cases c with
        | reader r =>
          exact ⟨mtr, mcfg, by simpa [completeMSubOp, st, hact, hna, Function.update_eq_self] using hsim,
            fun _ _ => ⟨rfl, rfl⟩⟩
        | writer i =>
          have hactM : (mcfg s₀).activeOp (.writer i) = some (.write u0) := by
            rw [← hsim.hc.hsubAct (.writer i) s₀]; exact hact
          have hnaM : M.alg.nextAction (.writer i) ((mcfg s₀).clientState (.writer i)) = .returnWrite subSt' := by
            rw [← hsim.hc.hstate (.writer i) s₀]; exact hna
          have hstepM : stepCfg M.alg (mcfg s₀) (.returnWrite i) = some { mcfg s₀ with
              clientState := Function.update (mcfg s₀).clientState (.writer i) subSt',
              activeOp := Function.update (mcfg s₀).activeOp (.writer i) none } := by simp [stepCfg, hncM, hactM, hnaM]
          have hsnoc := extractHLLog_snoc M.alg (hsim.hc.hmValid s₀) hstepM
          obtain ⟨wIdx, hwI, hwV, hwN, hwU⟩ := (hwfM.hwriteActive i).1 u0 hactM
          have hbdW' : ((extractHLLog M.alg (mtr s₀)).writes[wIdx]).iv.startCfg ≤
              (extractHLLog M.alg (mtr s₀)).stepIdx + 1 := by
            have := (hwfM.hwriteBounds _ (List.getElem_mem wIdx.isLt)).2.1; simp only [Fin.getElem_fin]; omega
          obtain ⟨_, hwGet⟩ := finishLastWrite_eq_set (t := (extractHLLog M.alg (mtr s₀)).stepIdx + 1) hwI hwN hbdW' hwU
          let mwNew : HLWriteOp k ℕ := ⟨((extractHLLog M.alg (mtr s₀)).writes[wIdx]).writer,
            ((extractHLLog M.alg (mtr s₀)).writes[wIdx]).val,
            ⟨((extractHLLog M.alg (mtr s₀)).writes[wIdx]).iv.startCfg,
              some ((extractHLLog M.alg (mtr s₀)).stepIdx + 1), fun _ he => by cases he; exact hbdW'⟩⟩
          have hmwNewMem : mwNew ∈ (extractHLLog M.alg (mtr s₀ ++ [.returnWrite i])).writes := by
            rw [hsnoc]; simp only [stepHLLog]; have := hwGet wIdx; simp only [↓reduceIte] at this
            dsimp only [mwNew]; rw [← this]; exact List.getElem_mem _
          let st1 : MWAbdState k f M.LState := { st with
            subState := Function.update st.subState s₀ subSt', subActive := Function.update st.subActive s₀ none }
          let stNew := completeMSubOp M f (.writer i) s₀ st
          have hstEq : stNew = (match st.phase with
              | .writeWrite _ _ => if st.subEpoch s₀ = st.epoch then { st1 with done := insert s₀ st.done } else st1
              | _ => st1) := by simp [stNew, completeMSubOp, hact, hna, st1]
          have hf : stNew.phase = st.phase ∧ stNew.epoch = st.epoch ∧
              stNew.subState = Function.update st.subState s₀ subSt' ∧
              stNew.subActive = Function.update st.subActive s₀ none ∧
              stNew.subEpoch = st.subEpoch ∧ stNew.bestRaw = st.bestRaw ∧
              (∀ s ∈ stNew.done, s ∈ st.done ∨ s = s₀) := by
            rw [hstEq]; dsimp only [st1]; cases st.phase with
            | writeWrite _ _ =>
              dsimp only; split_ifs
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun s h => (Finset.mem_insert.1 h).symm⟩
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩
            | _ => dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩
          refine mwAbdSim_serverClientOp (stNew := stNew) hsim hstepM hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1
            (fun s => by rw [hf.2.2.2.2.1, hf.2.1]; exact hsim.hc.hsubEpochLe (.writer i) s)
            (fun _ => M.hretWriteIdle i _ subSt' hna)
            (fun s hd => by
              rw [hf.2.2.2.1]; rcases hf.2.2.2.2.2.2 s hd with h | rfl
              · by_cases hs : s = s₀
                · subst hs; simp
                · simp [Function.update_of_ne hs]; exact hsim.hc.hdoneNone (.writer i) s h
              · simp)
            (fun mw hmw => by
              rw [hsnoc] at hmw; simp only [stepHLLog] at hmw; obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hmw
              have hm' : m < (extractHLLog M.alg (mtr s₀)).writes.length := by omega
              rw [hwGet ⟨m, hm'⟩]; split_ifs
              · dsimp only; exact hsim.hmWriteOrigin s₀ _ (List.getElem_mem wIdx.isLt)
              · exact hsim.hmWriteOrigin s₀ _ (List.getElem_mem hm'))
            (fun _ _ mr hmr _ _ => by rwa [hsnoc] at hmr)
            (fun j idx hji hj he => by
              have hlwW : ∀ s raw, (∃ mw ∈ (extractHLLog M.alg (mtr s)).writes, mw.iv.endCfg.isSome ∧ raw ≤ mw.val) →
                  ∃ mw ∈ (extractHLLog M.alg (Function.update mtr s₀ (mtr s₀ ++ [.returnWrite i]) s)).writes,
                    mw.iv.endCfg.isSome ∧ raw ≤ mw.val := fun s _ ⟨mw, hmw, hc, hle⟩ => by
                by_cases hss : s = s₀
                · subst hss; exact ⟨mw, by simp [stepHLLog_comp_write_mem (hsim.hc.hmValid s) hstepM hmw hc], hc, hle⟩
                · exact ⟨mw, by simp [Function.update_of_ne hss, hmw], hc, hle⟩
              have hje : j = i := by cases hji; rfl
              subst hje; have hold := hsim.hwritePhaseInv j idx hj he
              refine ⟨fun v hv => hold.1 v (by rwa [hf.1] at hv), fun raw v hp => ?_, fun hp => ?_⟩
              · have hp0 : st.phase = .writeWrite raw v := by rwa [hf.1] at hp
                obtain ⟨a1, a2, a3, a4⟩ := hold.2.1 raw v hp0
                refine ⟨a1, a2, fun s u ha heq => ?_, fun s hs => ?_⟩
                · rw [hf.2.2.2.1] at ha; rw [hf.2.2.2.2.1, hf.2.1] at heq; by_cases hss : s = s₀
                  · subst hss; simp at ha
                  · rw [Function.update_of_ne hss] at ha; exact a3 s u ha heq
                · rw [hstEq, hp0] at hs; split_ifs at hs with heq
                  · rcases Finset.mem_insert.1 hs with rfl | hmem
                    · exact ⟨mwNew, by simp [hmwNewMem], rfl, by dsimp only [mwNew]; rw [hwV, a3 s u0 hact heq]⟩
                    · exact hlwW s raw (a4 s hmem)
                  · exact hlwW s raw (a4 s hs)
              · obtain ⟨a1, Q, hQ, hQs⟩ := hold.2.2 (by rwa [hf.1] at hp)
                exact ⟨a1, Q, hQ, fun s hs => hlwW s _ (hQs s hs)⟩)
            (fun tStart ht => by
              have hold := hsim.hreadScanInv (.writer i) tStart ht
              refine ⟨fun hph => ?_, fun v hv => by rw [hf.2.2.2.2.2.1]; exact hold.2 v (by rwa [hf.1] at hv)⟩
              have hph0 : st.phase = .readPhase ∨ ∃ v, st.phase = .writeRead v := by rwa [hf.1] at hph
              have hdoneEq : stNew.done = st.done := by rw [hstEq]; rcases hph0 with hp | ⟨v, hp⟩ <;> rw [hp]
              obtain ⟨hscan, hbest⟩ := hold.1 hph0
              refine ⟨fun idx e he hlt => ?_, by rw [hf.2.2.2.2.2.1]; exact hbest⟩
              obtain ⟨Q, hQ, hQs⟩ := hscan idx e he hlt; refine ⟨Q, hQ, fun s hs => ?_⟩
              have hs0 := scanSlotOk_lift_step (hsim.hc.hmValid s₀) hstepM
                (fun mr hmr _ _ => by rwa [hsnoc] at hmr) (hQs s hs)
              refine ⟨by rw [hdoneEq, hf.2.2.2.2.2.1]; exact hs0.1, fun hnd ha heq => ?_, fun hnd hdisj => ?_⟩
              · rw [hf.2.2.2.1] at ha; rw [hf.2.2.2.2.1, hf.2.1] at heq; by_cases hss : s = s₀
                · subst hss; simp at ha
                · rw [Function.update_of_ne hss] at ha; exact hs0.2.1 (by rwa [hdoneEq] at hnd) ha heq
              · by_cases hss : s = s₀
                · subst hss; exact hs0.2.2 (by rwa [hdoneEq] at hnd) (Or.inl (by rw [hact]; simp))
                · rw [hf.2.2.2.1, Function.update_of_ne hss, hf.2.2.2.2.1, hf.2.1] at hdisj
                  exact hs0.2.2 (by rwa [hdoneEq] at hnd) hdisj)

/-- Preservation of `MWAbdSim` across `invokeMSubOp`. -/
theorem mwAbdSim_invokeMSubOp {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ}
    (hsim : MWAbdSim M f cfg log mtr mcfg wTs)
    (c : Client k) (hnc : c ∉ cfg.crashedClients) (s₀ : Fin (2 * f + 1)) :
    ∃ mtr' mcfg',
      MWAbdSim M f
        { cfg with clientState :=
            Function.update cfg.clientState c (invokeMSubOp M f c s₀ (cfg.clientState c)) }
        log mtr' mcfg' wTs ∧
      ∀ s, s ≠ s₀ → mtr' s = mtr s ∧ mcfg' s = mcfg s := by
  let st := cfg.clientState c
  have hncM : c ∉ (mcfg s₀).crashedClients := by rw [hsim.hc.hcrashedC s₀]; exact hnc
  have hwfM := validRun_hlLogWellFormed (hsim.hc.hmValid s₀)
  by_cases hcond : st.subActive s₀ = none ∧ s₀ ∉ st.done
  · cases hna : M.alg.nextAction c (st.subState s₀) with
    | trigger _ _ _ | returnWrite _ | returnRead _ _ =>
      exact ⟨mtr, mcfg, by simpa [invokeMSubOp, st, hcond, hna, Function.update_eq_self] using hsim,
        fun _ _ => ⟨rfl, rfl⟩⟩
    | idle =>
      have hactM : (mcfg s₀).activeOp c = none := by rw [← hsim.hc.hsubAct c s₀]; exact hcond.1
      have hnaM : M.alg.nextAction c ((mcfg s₀).clientState c) = .idle := by
        rw [← hsim.hc.hstate c s₀]; exact hna
      cases hph : st.phase with
      | idle | readyRead _ | readyWrite =>
        exact ⟨mtr, mcfg, by simpa [invokeMSubOp, st, hcond, hna, hph, Function.update_eq_self] using hsim,
          fun _ _ => ⟨rfl, rfl⟩⟩
      | readPhase | writeRead v =>
        have hstepM : stepCfg M.alg (mcfg s₀) (.invokeRead c) = some { mcfg s₀ with
            clientState := Function.update (mcfg s₀).clientState c (M.alg.onInvokeRead c (st.subState s₀)),
            activeOp := Function.update (mcfg s₀).activeOp c (some .read) } := by
          simp [stepCfg, hncM, hactM, hna, ← hsim.hc.hstate c s₀, st]
        have hsnoc := extractHLLog_snoc M.alg (hsim.hc.hmValid s₀) hstepM
        have hstEq : invokeMSubOp M f c s₀ (cfg.clientState c) = { st with
            subState := Function.update st.subState s₀ (M.alg.onInvokeRead c (st.subState s₀)),
            subActive := Function.update st.subActive s₀ (some .read),
            subEpoch := Function.update st.subEpoch s₀ st.epoch } := by simp [invokeMSubOp, st, hcond, hna, hph]
        rw [hstEq]
        refine mwAbdSim_serverClientOp hsim hstepM rfl rfl rfl rfl
          (fun s => by dsimp only; by_cases hs : s = s₀
                       · simp [hs]
                       · simp [Function.update_of_ne hs]; exact hsim.hc.hsubEpochLe c s)
          (fun h => by cases h)
          (fun s hd => by
            dsimp only at hd ⊢; rw [Function.update_of_ne (by rintro rfl; exact hcond.2 hd)]
            exact hsim.hc.hdoneNone c s hd)
          (fun mw hmw => hsim.hmWriteOrigin s₀ mw (by rwa [hsnoc] at hmw))
          (fun cl hcl mr hmr hmc _ => by
            rw [hsnoc] at hmr; simp only [stepHLLog] at hmr; rcases List.mem_append.1 hmr with h | h
            · exact h
            · simp only [List.mem_singleton] at h; subst h; exact False.elim (hcl hmc.symm))
          (fun i idx hci hi he => ⟨fun v' hv' => (hsim.hwritePhaseInv i idx hi he).1 v' (by rw [hci]; exact hv'),
            (fun _ _ hp => by rw [hph] at hp; cases hp), (fun hp => by rw [hph] at hp; cases hp)⟩)
          (fun tStart ht => by
            have hold := hsim.hreadScanInv c tStart ht; refine ⟨fun hph' => ?_, fun _ hv => by rw [hph] at hv; cases hv⟩
            obtain ⟨hscan, hbest⟩ := hold.1 hph'; refine ⟨fun idx e he hlt => ?_, hbest⟩
            obtain ⟨Q, hQ, hQs⟩ := hscan idx e he hlt; refine ⟨Q, hQ, fun s hs => ?_⟩; have hs0 := hQs s hs
            by_cases hss : s = s₀
            · subst hss; refine ⟨hs0.1, fun hnd _ _ mr hmr hmc hmn => ?_, fun _ hdisj => by simp at hdisj⟩
              simp only [Function.update_self, hsnoc, stepHLLog] at hmr ⊢; rcases List.mem_append.1 hmr with hmr | hmr
              · have hco := (hwfM.hreadActive c).2 (by rw [hactM]; simp) mr hmr hmc; simp [hmn] at hco
              · simp only [List.mem_singleton] at hmr; subst hmr
                obtain ⟨mw, hmw, hc, hle⟩ := hs0.2.2 hnd (Or.inl (by rw [hcond.1]; simp))
                cases hE : mw.iv.endCfg with
                | none => simp [hE] at hc
                | some b => exact ⟨mw, hmw, ⟨b, hE, Nat.lt_succ_of_le ((hwfM.hwriteBounds mw hmw).2.2 b hE)⟩, hle⟩
            · refine ⟨hs0.1, fun hnd ha heq mr hmr hmc hmn => ?_, fun hnd hdisj => ?_⟩
              · simp only [Function.update_of_ne hss] at ha heq hmr ⊢; exact hs0.2.1 hnd ha heq mr hmr hmc hmn
              · simp only [Function.update_of_ne hss] at hdisj ⊢; exact hs0.2.2 hnd hdisj)
      | writeWrite raw v =>
        cases c with
        | reader r =>
          exact ⟨mtr, mcfg, by simpa [invokeMSubOp, st, hcond, hna, hph, Function.update_eq_self] using hsim,
            fun _ _ => ⟨rfl, rfl⟩⟩
        | writer i =>
          have hactI := (hsim.hc.hphaseAct (.writer i)).2.2.2.1 raw v hph
          obtain ⟨wIdx, hwI, hwV, hwN, _⟩ := (hsim.hwf.hwriteActive i).1 v hactI
          have hwp := (hsim.hwritePhaseInv i wIdx hwI hwN).2.1 raw v hph
          have hstepM : stepCfg M.alg (mcfg s₀) (.invokeWrite i raw) = some { mcfg s₀ with
              clientState := Function.update (mcfg s₀).clientState (.writer i)
                (M.alg.onInvokeWrite i (st.subState s₀) raw),
              activeOp := Function.update (mcfg s₀).activeOp (.writer i) (some (.write raw)) } := by
            simp [stepCfg, hncM, hactM, hna, ← hsim.hc.hstate (.writer i) s₀, st]
          have hsnoc := extractHLLog_snoc M.alg (hsim.hc.hmValid s₀) hstepM
          have hstEq : invokeMSubOp M f (.writer i) s₀ (cfg.clientState (.writer i)) = { st with
              subState := Function.update st.subState s₀ (M.alg.onInvokeWrite i (st.subState s₀) raw),
              subActive := Function.update st.subActive s₀ (some (.write raw)),
              subEpoch := Function.update st.subEpoch s₀ st.epoch } := by simp [invokeMSubOp, st, hcond, hna, hph]
          rw [hstEq]
          refine mwAbdSim_serverClientOp hsim hstepM rfl rfl rfl rfl
            (fun s => by by_cases hs : s = s₀
                         · simp [hs]
                         · simp [Function.update_of_ne hs]; exact hsim.hc.hsubEpochLe (.writer i) s)
            (fun h => by cases h)
            (fun s hd => by
              dsimp only at hd ⊢; rw [Function.update_of_ne (by rintro rfl; exact hcond.2 hd)]
              exact hsim.hc.hdoneNone (.writer i) s hd)
            (fun mw hmw => by
              rw [hsnoc] at hmw; simp only [stepHLLog] at hmw; rcases List.mem_append.1 hmw with hmw | hmw
              · exact hsim.hmWriteOrigin s₀ mw hmw
              · simp only [List.mem_singleton] at hmw; subst hmw; exact ⟨wIdx, hwp.1, by rw [hwV]; exact hwp.2.1⟩)
            (fun _ _ mr hmr _ _ => by rwa [hsnoc] at hmr)
            (fun j idx hji hj he => by
              have hje : j = i := by cases hji; rfl
              subst hje; have hold := hsim.hwritePhaseInv j idx hj he
              refine ⟨(fun _ hv => by rw [hph] at hv; cases hv), fun raw' v' hp => ?_,
                (fun hp => by rw [hph] at hp; cases hp)⟩
              obtain ⟨a1, a2, a3, a4⟩ := hold.2.1 raw' v' hp; have heqR : raw' = raw := by rw [hph] at hp; cases hp; rfl
              refine ⟨a1, a2, fun s u ha heq => ?_, fun s hs => ?_⟩
              · by_cases hss : s = s₀
                · subst hss; simp only [Function.update_self, Option.some.injEq, ActiveOp.write.injEq] at ha; omega
                · simp only [Function.update_of_ne hss] at ha heq; exact a3 s u ha heq
              · obtain ⟨mw, hmw, hc, hle⟩ := a4 s hs; by_cases hss : s = s₀
                · subst hss; exact ⟨mw, by simp [stepHLLog_comp_write_mem (hsim.hc.hmValid s) hstepM hmw hc], hc, hle⟩
                · exact ⟨mw, by simp [Function.update_of_ne hss, hmw], hc, hle⟩)
            (fun _ _ => ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> rw [hph] at h <;> cases h),
              (fun _ h => by rw [hph] at h; cases h)⟩)
  · exact ⟨mtr, mcfg, by simpa [invokeMSubOp, st, hcond, Function.update_eq_self] using hsim, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Preservation of `MWAbdSim` across a single server's `syncServer`, leaving all other servers'
underlying `M` traces and configurations unchanged. -/
theorem mwAbdSim_syncServer {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ} (hsim : MWAbdSim M f cfg log mtr mcfg wTs)
    (c : Client k) (hnc : c ∉ cfg.crashedClients) (s₀ : Fin (2 * f + 1)) :
    ∃ mtr' mcfg', MWAbdSim M f
        { cfg with clientState := Function.update cfg.clientState c (syncServer M f c s₀ (cfg.clientState c)) }
        log mtr' mcfg' wTs ∧ ∀ s, s ≠ s₀ → mtr' s = mtr s ∧ mcfg' s = mcfg s := by
  obtain ⟨mtr1, mcfg1, h1, hk1⟩ := mwAbdSim_completeMSubOp hsim c hnc s₀
  obtain ⟨mtr2, mcfg2, h2, hk2⟩ := mwAbdSim_invokeMSubOp h1 c hnc s₀
  obtain ⟨mtr3, mcfg3, h3, hk3⟩ := mwAbdSim_completeMSubOp h2 c hnc s₀
  exact ⟨mtr3, mcfg3, by simpa [syncServer, Function.update_idem, Function.update_self] using h3,
    fun s hs => ⟨(hk3 s hs).1.trans ((hk2 s hs).1.trans (hk1 s hs).1),
      (hk3 s hs).2.trans ((hk2 s hs).2.trans (hk1 s hs).2)⟩⟩

/-- Preservation of `MWAbdSim` across `syncServer` and `syncAllServers`. -/
theorem mwAbdSim_syncAllServers {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ}
    (hsim : MWAbdSim M f cfg log mtr mcfg wTs) (c : Client k) (hnc : c ∉ cfg.crashedClients) :
    ∃ mtr' mcfg', MWAbdSim M f
        { cfg with clientState := Function.update cfg.clientState c (syncAllServers M f c (cfg.clientState c)) }
        log mtr' mcfg' wTs := by
  have hgen : ∀ (ss : List (Fin (2 * f + 1))) (st0 : MWAbdState k f M.LState) mtr0 mcfg0,
      MWAbdSim M f { cfg with clientState := Function.update cfg.clientState c st0 } log mtr0 mcfg0 wTs →
      ∃ mtr' mcfg', MWAbdSim M f { cfg with
        clientState := Function.update cfg.clientState c (ss.foldl (fun acc s => syncServer M f c s acc) st0) }
        log mtr' mcfg' wTs := fun ss => by
    induction ss with
    | nil => intro _ mtr0 mcfg0 h0; exact ⟨mtr0, mcfg0, h0⟩
    | cons s rest ih =>
      intro st0 mtr0 mcfg0 h0; obtain ⟨mtr1, mcfg1, h1, _⟩ := mwAbdSim_syncServer h0 c hnc s
      exact ih _ mtr1 mcfg1 (by simpa [Function.update_idem, Function.update_self] using h1)
  exact hgen (List.finRange (2 * f + 1)) (cfg.clientState c) mtr mcfg (by simpa [Function.update_eq_self] using hsim)

/-- Factored `MWAbdCoupling` updater when only one client's local state and `activeOp` change
(leaving `mtr`, `mcfg`, `mem`, `pending`, `crashedClients` untouched). -/
theorem mwAbdCoupling_clientOnly {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg : Cfg (mwAbdFromMaxReg M f)} {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)}
    {mcfg : Fin (2 * f + 1) → Cfg M.alg} (hc : MWAbdCoupling M f cfg mtr mcfg)
    (c : Client k) (stNew : MWAbdState k f M.LState) (actNew : Option (ActiveOp (Fin (k + 1))))
    (hss : stNew.subState = (cfg.clientState c).subState) (hsa : stNew.subActive = (cfg.clientState c).subActive)
    (hep : ∀ s, stNew.subEpoch s ≤ stNew.epoch) (hd : ∀ s ∈ stNew.done, stNew.subActive s = none)
    (hpa : MWAbdPhaseAct stNew.phase actNew) :
    MWAbdCoupling M f
      { cfg with clientState := Function.update cfg.clientState c stNew,
                 activeOp := Function.update cfg.activeOp c actNew } mtr mcfg := { hc with
  hstate := fun cl s => by
    dsimp only; by_cases hcl : cl = c
    · rw [hcl, Function.update_self, hss]; exact hc.hstate c s
    · rw [Function.update_of_ne hcl]; exact hc.hstate cl s
  hsubAct := fun cl s => by
    dsimp only; by_cases hcl : cl = c
    · rw [hcl, Function.update_self, hsa]; exact hc.hsubAct c s
    · rw [Function.update_of_ne hcl]; exact hc.hsubAct cl s
  hsubIdle := fun cl s hn => by
    dsimp only at hn ⊢; by_cases hcl : cl = c
    · rw [hcl, Function.update_self, hsa] at hn; rw [hcl, Function.update_self, hss]; exact hc.hsubIdle c s hn
    · rw [Function.update_of_ne hcl] at hn ⊢; exact hc.hsubIdle cl s hn
  hsubEpochLe := fun cl s => by
    dsimp only; by_cases hcl : cl = c
    · rw [hcl, Function.update_self]; exact hep s
    · rw [Function.update_of_ne hcl]; exact hc.hsubEpochLe cl s
  hdoneNone := fun cl s hs => by
    dsimp only at hs ⊢; by_cases hcl : cl = c
    · rw [hcl, Function.update_self] at hs ⊢; exact hd s hs
    · rw [Function.update_of_ne hcl] at hs ⊢; exact hc.hdoneNone cl s hs
  hphaseAct := fun cl => by
    dsimp only; by_cases hcl : cl = c
    · rw [hcl, Function.update_self, Function.update_self]; exact hpa
    · rw [Function.update_of_ne hcl, Function.update_of_ne hcl]; exact hc.hphaseAct cl }

private theorem bestRaw_lift_writes {k : ℕ} {ws ws' : List (HLWriteOp k (Fin (k + 1)))}
    {wTs : Fin ws.length → ℕ} {wTs' : Fin ws'.length → ℕ}
    (hmap : ∀ idx₀ : Fin ws.length, 0 < wTs idx₀ →
      ∃ j₀ : Fin ws'.length, wTs' j₀ = wTs idx₀ ∧ (ws'[j₀]).val = (ws[idx₀]).val) :
    ∀ best, (best = 0 ∨ ∃ idx₀ : Fin ws.length, 0 < wTs idx₀ ∧
        best = encodeTsVal k (wTs idx₀) (ws[idx₀]).val) →
      best = 0 ∨ ∃ j₀ : Fin ws'.length, 0 < wTs' j₀ ∧
        best = encodeTsVal k (wTs' j₀) (ws'[j₀]).val := fun best hb => by
  rcases hb with rfl | ⟨idx₀, hp0, hr0⟩
  · exact Or.inl rfl
  · obtain ⟨j₀, hj1, hj2⟩ := hmap idx₀ hp0; exact Or.inr ⟨j₀, by omega, by rw [hj1, hj2]; exact hr0⟩

/-- Preservation of `MWAbdSim` across `checkQuorum`. -/
theorem mwAbdSim_checkQuorum {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ} (hsim : MWAbdSim M f cfg log mtr mcfg wTs) (c : Client k) :
    ∃ wTs', MWAbdSim M f
        { cfg with clientState := Function.update cfg.clientState c (checkQuorum M f (cfg.clientState c)) }
        log mtr mcfg wTs' := by
  let st := cfg.clientState c; unfold checkQuorum; split_ifs with hq
  · have hwfBase : ∀ (st' : MWAbdState k f M.LState), HLLogWellFormed
        ({ cfg with clientState := Function.update cfg.clientState c st' } :
          Cfg (mwAbdFromMaxReg M f)) log := fun _ =>
      ⟨hsim.hwf.hwriteBounds, hsim.hwf.hreadBounds, hsim.hwf.hwriteActive,
        hsim.hwf.hreadActive, hsim.hwf.hreaderNoWrite⟩
    cases hph : st.phase with
    | idle | readyRead _ | readyWrite => exact ⟨wTs, by simpa [st, Function.update_eq_self] using hsim⟩
    | readPhase =>
      have hactR := (hsim.hc.hphaseAct c).2.1.1 (Or.inl hph)
      let st' : MWAbdState k f M.LState := { st with phase := .readyRead (decodeVal k st.bestRaw) }
      refine ⟨wTs, { hsim with
        hc := (by
          simpa only [Function.update_eq_self] using
            mwAbdCoupling_clientOnly hsim.hc c st' (cfg.activeOp c) rfl rfl (hsim.hc.hsubEpochLe c)
              (hsim.hc.hdoneNone c)
              ⟨⟨(fun h => by cases h), (fun h => by rw [hactR] at h; cases h)⟩,
               ⟨(fun _ => hactR), (fun _ => Or.inr ⟨decodeVal k st.bestRaw, rfl⟩)⟩,
               (fun _ h => by cases h), (fun _ _ h => by cases h), (fun h => by cases h)⟩)
        hwf := hwfBase st'
        hwritePhaseInv := fun i idx hi he => by
          dsimp only; by_cases hci : (Client.writer i : Client k) = c
          · rw [hci, Function.update_self]
            exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), (fun h => by cases h)⟩
          · rw [Function.update_of_ne hci]; exact hsim.hwritePhaseInv i idx hi he
        hreadScanInv := fun cl tStart ht => by
          have hold := hsim.hreadScanInv cl tStart ht; dsimp only at hold ⊢; by_cases hcl : cl = c
          · subst hcl; rw [Function.update_self]; obtain ⟨hscan, hbest⟩ := hold.1 (Or.inl hph)
            refine ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), fun v hv => ?_⟩
            cases hv; refine ⟨rfl, fun idx e he hlt => ?_, hbest⟩
            obtain ⟨Q, hQ, hQs⟩ := hscan idx e he hlt; obtain ⟨s, hsQ, hsD⟩ := quorum_inter_2f1 hQ hq
            exact (hQs s hsQ).1 hsD
          · rw [Function.update_of_ne hcl]; exact hold }⟩
    | writeWrite raw v =>
      have hactW := (hsim.hc.hphaseAct c).2.2.2.1 raw v hph
      let st' : MWAbdState k f M.LState := { st with phase := .readyWrite }
      refine ⟨wTs, { hsim with
        hc := (by
          simpa only [Function.update_eq_self] using
            mwAbdCoupling_clientOnly hsim.hc c st' (cfg.activeOp c) rfl rfl (hsim.hc.hsubEpochLe c)
              (hsim.hc.hdoneNone c)
              ⟨⟨(fun h => by cases h), (fun h => by rw [hactW] at h; cases h)⟩,
               ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), (fun h => by rw [hactW] at h; cases h)⟩,
               (fun _ h => by cases h), (fun _ _ h => by cases h), fun _ => ⟨v, hactW⟩⟩)
        hwf := hwfBase st'
        hwritePhaseInv := fun i idx hi he => by
          have hold := hsim.hwritePhaseInv i idx hi he; dsimp only at hold ⊢
          by_cases hci : (Client.writer i : Client k) = c
          · rw [hci, Function.update_self]
            obtain ⟨_, _, hv0, _, hu0⟩ := (hsim.hwf.hwriteActive i).1 v (by rw [hci]; exact hactW)
            have heqIdx := hu0 idx hi he; subst heqIdx
            obtain ⟨a1, a2, _, a4⟩ := hold.2.1 raw v (by rw [hci]; exact hph)
            exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h),
              fun _ => ⟨a1, st.done, hq, fun s hs => by rw [hv0, ← a2]; exact a4 s (by rw [hci]; exact hs)⟩⟩
          · rw [Function.update_of_ne hci]; exact hold
        hreadScanInv := fun cl tStart ht => by
          dsimp only; by_cases hcl : cl = c
          · subst hcl; rw [Function.update_self]
            exact ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), (fun _ h => by cases h)⟩
          · rw [Function.update_of_ne hcl]; exact hsim.hreadScanInv cl tStart ht }⟩
    | writeRead v =>
      have hactW := (hsim.hc.hphaseAct c).2.2.1 v hph
      have hcW : ∃ i : Fin k, c = .writer i := by
        cases c with | writer i => exact ⟨i, rfl⟩ | reader r => exact False.elim (hsim.hwf.hreaderNoWrite r v hactW)
      obtain ⟨i, rfl⟩ := hcW; obtain ⟨wIdx, hwI, _, hwN, hwU⟩ := (hsim.hwf.hwriteActive i).1 v hactW
      have hwTs0 : wTs wIdx = 0 := (hsim.hwritePhaseInv i wIdx hwI hwN).1 v hph
      let tsNew : ℕ := decodeTs k st.bestRaw + 1; let wTs' : Fin log.writes.length → ℕ := Function.update wTs wIdx tsNew
      let st' : MWAbdState k f M.LState :=
        { st with phase := .writeWrite (encodeTsVal k tsNew v) v, epoch := st.epoch + 1, done := ∅ }
      have hscan := (hsim.hreadScanInv (.writer i) (log.writes[wIdx]).iv.startCfg
        (Or.inr ⟨i, rfl, log.writes[wIdx], List.getElem_mem wIdx.isLt, hwI, hwN, rfl⟩)).1 (Or.inr ⟨v, hph⟩)
      have hliftB := bestRaw_lift_writes (ws := log.writes) (ws' := log.writes) (wTs := wTs) (wTs' := wTs')
        fun idx₀ hpos => ⟨idx₀, Function.update_of_ne (fun h => by subst h; rw [hwTs0] at hpos; omega) _ _, rfl⟩
      refine ⟨wTs', {
        hc := (by
          simpa only [Function.update_eq_self] using
            mwAbdCoupling_clientOnly hsim.hc (.writer i) st' (cfg.activeOp (.writer i)) rfl rfl
              (fun s => by dsimp only [st', st]; have := hsim.hc.hsubEpochLe (.writer i) s; omega)
              (fun _ h => by simp [st'] at h)
              ⟨⟨(fun h => by cases h), (fun h => by rw [hactW] at h; cases h)⟩,
               ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), (fun h => by rw [hactW] at h; cases h)⟩,
               (fun _ h => by cases h), (fun _ _ h => by cases h; exact hactW), (fun h => by cases h)⟩)
        hwf := hwfBase st'
        hmWriteOrigin := fun s mw hmw => by
          obtain ⟨idx, a1, a2⟩ := hsim.hmWriteOrigin s mw hmw
          have hne : idx ≠ wIdx := fun h => by subst h; rw [hwTs0] at a1; omega
          exact ⟨idx, by simp [wTs', Function.update_of_ne hne, a1], by simp [wTs', Function.update_of_ne hne, a2]⟩
        hwriteMono := fun idx₁ idx₂ hprec hp2 => by
          have hne1 : idx₁ ≠ wIdx := fun h => by subst h; rcases hprec with ⟨e, he, _⟩; rw [hwN] at he; cases he
          by_cases h2 : idx₂ = wIdx
          · subst h2; simp only [wTs', Function.update_of_ne hne1, Function.update_self]
            obtain ⟨e₁, he₁, hltE⟩ := hprec; obtain ⟨Q, hQ, hQs⟩ := hscan.1 idx₁ e₁ he₁ hltE
            obtain ⟨s, hsQ, hsD⟩ := quorum_inter_2f1 hQ hq
            have hle := decodeTs_mono k ((hQs s hsQ).1 hsD); rw [decodeTs_encodeTsVal] at hle
            exact ⟨(hsim.hcompWriteQuorum idx₁ (by rw [he₁]; rfl)).1, by dsimp only [tsNew, st]; omega⟩
          · simp only [wTs', Function.update_of_ne hne1, Function.update_of_ne h2] at hp2 ⊢
            exact hsim.hwriteMono idx₁ idx₂ hprec hp2
        hcompWriteQuorum := fun idx hc => by
          have hne : idx ≠ wIdx := fun h => by subst h; rw [hwN] at hc; cases hc
          simp only [wTs', Function.update_of_ne hne]; exact hsim.hcompWriteQuorum idx hc
        hwritePhaseInv := fun j idx hj he => by
          dsimp only; by_cases hji : j = i
          · subst hji; rw [Function.update_self]; have heq := hwU idx hj he; subst heq
            exact ⟨(fun _ h => by cases h), fun _ _ hp => by cases hp; exact ⟨by simp [wTs', tsNew],
              by simp [wTs', tsNew, st],
              fun s _ _ heq => by dsimp only [st', st] at heq; have := hsim.hc.hsubEpochLe (.writer j) s; omega,
              fun _ hs => by simp at hs⟩, fun h => by cases h⟩
          · rw [Function.update_of_ne (fun h => hji (by cases h; rfl))]
            have hne : idx ≠ wIdx := fun h => hji (by rw [h, hwI] at hj; exact hj.symm)
            simpa [MWAbdWriteInv, wTs', Function.update_of_ne hne] using hsim.hwritePhaseInv j idx hj he
        hreadScanInv := fun cl tStart ht => by
          dsimp only; by_cases hcl : cl = .writer i
          · subst hcl; rw [Function.update_self]
            exact ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), (fun _ h => by cases h)⟩
          · rw [Function.update_of_ne hcl]; have hold := hsim.hreadScanInv cl tStart ht
            refine ⟨fun hp => let ⟨a1, a2⟩ := hold.1 hp; ⟨fun idx e he hlt => ?_, hliftB _ a2⟩,
              fun v' hv' => let ⟨b1, b2, b3⟩ := hold.2 v' hv'; ⟨b1, fun idx e he hlt => ?_, hliftB _ b3⟩⟩
            · have hne : idx ≠ wIdx := fun h => by subst h; rw [hwN] at he; cases he
              simpa [wTs', Function.update_of_ne hne] using a1 idx e he hlt
            · have hne : idx ≠ wIdx := fun h => by subst h; rw [hwN] at he; cases he
              simpa [wTs', Function.update_of_ne hne] using b2 idx e he hlt
        hcompReadSpec := fun rd hrd v' e hv' he => by
          obtain ⟨rRaw, a1, a2, a3⟩ := hsim.hcompReadSpec rd hrd v' e hv' he; refine ⟨rRaw, a1, fun idx hprec => ?_, ?_⟩
          · have hne : idx ≠ wIdx := fun h => by subst h; rcases hprec with ⟨e0, he0, _⟩; rw [hwN] at he0; cases he0
            dsimp only [wTs']; rw [Function.update_of_ne hne]; exact a2 idx hprec
          · rcases a3 with rfl | ⟨idx₀, hp0, hr0, hna⟩; · exact Or.inl rfl
            · have hne : idx₀ ≠ wIdx := fun h => by subst h; omega
              exact Or.inr ⟨idx₀, by simp [wTs', Function.update_of_ne hne, hp0],
                by simp [wTs', Function.update_of_ne hne, hr0], hna⟩ }⟩
  · exact ⟨wTs, by simpa [st, Function.update_eq_self] using hsim⟩

/-- Preservation of `MWAbdSim` across `syncAndAdvance`. -/
theorem mwAbdSim_syncAndAdvance {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ}
    (hsim : MWAbdSim M f cfg log mtr mcfg wTs) (c : Client k) (hnc : c ∉ cfg.crashedClients) :
    ∃ mtr' mcfg' wTs',
      MWAbdSim M f
        { cfg with clientState :=
            Function.update cfg.clientState c (syncAndAdvance M f c (cfg.clientState c)) }
        log mtr' mcfg' wTs' := by
  obtain ⟨mtr1, mcfg1, h1⟩ := mwAbdSim_syncAllServers hsim c hnc
  obtain ⟨wTs2, h2⟩ := mwAbdSim_checkQuorum h1 c
  obtain ⟨mtr3, mcfg3, h3⟩ := mwAbdSim_syncAllServers h2 c hnc
  obtain ⟨wTs4, h4⟩ := mwAbdSim_checkQuorum h3 c
  exact ⟨mtr3, mcfg3, wTs4, by simpa [syncAndAdvance, Function.update_idem, Function.update_self] using h4⟩

/-- Factored `MWAbdSim` lifter for base-level steps (`trigger`, `linOp`, `respond`) where server
`s₀`'s `M`-writes and `M`-reads are unchanged and no client changes `(phase, epoch, subActive,
subEpoch, done, bestRaw)`. -/
theorem mwAbdSim_baseStep {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg cfg' : Cfg (mwAbdFromMaxReg M f)} {log log' : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ} {s₀ : Fin (2 * f + 1)} {aM : StepAct k Unit ℕ}
    {mcfgS' : Cfg M.alg}
    (hsim : MWAbdSim M f cfg log mtr mcfg wTs)
    (hwEq : log'.writes = log.writes) (hrEq : log'.reads = log.reads)
    (hstepM : stepCfg M.alg (mcfg s₀) aM = some mcfgS') (hmNoCrS : mcfgS'.crashedServers = ∅)
    (hmwEq : (extractHLLog M.alg (mtr s₀ ++ [aM])).writes = (extractHLLog M.alg (mtr s₀)).writes)
    (hmrEq : (extractHLLog M.alg (mtr s₀ ++ [aM])).reads = (extractHLLog M.alg (mtr s₀)).reads)
    (hactEq : cfg'.activeOp = cfg.activeOp)
    (hkeep : ∀ cl, (cfg'.clientState cl).phase = (cfg.clientState cl).phase ∧
      (cfg'.clientState cl).epoch = (cfg.clientState cl).epoch ∧
      (cfg'.clientState cl).subActive = (cfg.clientState cl).subActive ∧
      (cfg'.clientState cl).subEpoch = (cfg.clientState cl).subEpoch ∧
      (cfg'.clientState cl).done = (cfg.clientState cl).done ∧
      (cfg'.clientState cl).bestRaw = (cfg.clientState cl).bestRaw)
    (hmem' : ∀ s r, cfg'.mem (s, r) = (Function.update mcfg s₀ mcfgS' s).mem r)
    (hstate' : ∀ c s, (cfg'.clientState c).subState s = (Function.update mcfg s₀ mcfgS' s).clientState c)
    (hmSubAct : mcfgS'.activeOp = (mcfg s₀).activeOp)
    (hsubIdle' : ∀ c s, (cfg'.clientState c).subActive s = none →
      M.alg.nextAction c ((cfg'.clientState c).subState s) = .idle)
    (hcrashedC' : mcfgS'.crashedClients = cfg'.crashedClients ∧ cfg'.crashedClients = cfg.crashedClients)
    (hpending' : ∀ s, List.Forall₂ (PendingMatch s)
      (cfg'.pending.filter (fun p => decide (p.reg.1 = s))) (Function.update mcfg s₀ mcfgS' s).pending)
    (hcfgPwf' : PendingWellFormed cfg') (hwf' : HLLogWellFormed cfg' log') :
    MWAbdSim M f cfg' log' (Function.update mtr s₀ (mtr s₀ ++ [aM])) (Function.update mcfg s₀ mcfgS')
      (fun idx => wTs ⟨idx.val, by rw [← hwEq]; exact idx.isLt⟩) :=
  mwAbdSim_singleServer hsim hwEq hrEq hstepM hmNoCrS hmem' hstate'
    (fun c s => by
      rw [(hkeep c).2.2.1]; by_cases hs : s = s₀
      · subst hs; simp [hmSubAct, hsim.hc.hsubAct c s]
      · simp [Function.update_of_ne hs, hsim.hc.hsubAct c s])
    hsubIdle'
    (fun c s => by rw [(hkeep c).2.2.2.1, (hkeep c).2.1]; exact hsim.hc.hsubEpochLe c s)
    (fun c s hd => by rw [(hkeep c).2.2.1]; exact hsim.hc.hdoneNone c s (by rwa [← (hkeep c).2.2.2.2.1]))
    (fun c => by rw [(hkeep c).1, hactEq]; exact hsim.hc.hphaseAct c)
    hcrashedC' hpending' hcfgPwf' hwf'
    (fun mw hmw => hsim.hmWriteOrigin s₀ mw (by rwa [hmwEq] at hmw))
    (fun i idx hi he => by
      have hk := hkeep (.writer i)
      exact mwAbdWriteInv_lift_writes (hsim.hwritePhaseInv i idx hi he) hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2.1
        fun s _ ⟨mw, hmw, hc, hle⟩ => by
          by_cases hss : s = s₀
          · subst hss; exact ⟨mw, by simp [hmwEq, hmw], hc, hle⟩
          · exact ⟨mw, by simp [Function.update_of_ne hss, hmw], hc, hle⟩)
    (fun cl tS ht => by
      have h := hsim.hreadScanInv cl tS ht; dsimp only [MWAbdReadInv] at h ⊢
      have hk := hkeep cl; rw [hk.1, hk.2.2.2.2.2]
      refine ⟨fun hp => let ⟨a1, a2⟩ := h.1 hp; ⟨fun idx e he hlt => ?_, a2⟩, h.2⟩
      obtain ⟨Q, hQ, hQs⟩ := a1 idx e he hlt
      refine ⟨Q, hQ, fun s hs => ?_⟩
      have hs0 := scanSlotOk_lift_step (hsim.hc.hmValid s₀) hstepM (fun mr hmr _ _ => by rwa [hmrEq] at hmr) (hQs s hs)
      simpa [ScanSlotOk, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2] using hs0)

/-- Preservation of `MWAbdSim` across `.invokeWrite`. -/
private theorem mwAbdSim_invokeWrite {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg cfg' : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ} {i : Fin k} {v : Fin (k + 1)}
    (hsim : MWAbdSim M f cfg log mtr mcfg wTs)
    (hstep : stepCfg (mwAbdFromMaxReg M f) cfg (.invokeWrite i v) = some cfg') :
    ∃ mtr' mcfg' wTs',
      MWAbdSim M f cfg' (stepHLLog (mwAbdFromMaxReg M f) cfg log (.invokeWrite i v)) mtr' mcfg' wTs' := by
  have hwf' := stepCfg_preserves_hlLogWellFormed hsim.hwf hstep
  simp only [stepCfg] at hstep; split_ifs at hstep with hcond
  cases hna : (mwAbdFromMaxReg M f).nextAction (.writer i) (cfg.clientState (.writer i)) <;>
    simp [hna] at hstep
  subst hstep
  let st0 := cfg.clientState (.writer i)
  let stMid : MWAbdState k f M.LState :=
    { st0 with phase := .writeRead v, epoch := st0.epoch + 1, done := ∅, bestRaw := 0 }
  let cfgMid : Cfg (mwAbdFromMaxReg M f) :=
    { cfg with clientState := Function.update cfg.clientState (.writer i) stMid,
               activeOp := Function.update cfg.activeOp (.writer i) (some (.write v)) }
  let wNew : HLWriteOp k (Fin (k + 1)) := ⟨i, v, ⟨log.stepIdx + 1, none, fun _ h => by cases h⟩⟩
  let log' : HLLog k (Fin (k + 1)) :=
    ⟨log.stepIdx + 1, log.writes ++ [wNew], log.reads,
      max log.maxContention (activeCount ⟨log.stepIdx + 1, log.writes ++ [wNew], log.reads, log.maxContention⟩)⟩
  have hlogEq : stepHLLog (mwAbdFromMaxReg M f) cfg log (.invokeWrite i v) = log' := rfl
  rw [hlogEq]
  let wTs' : Fin log'.writes.length → ℕ :=
    fun idx => if h : idx.val < log.writes.length then wTs ⟨idx.val, h⟩ else 0
  have hgetL : ∀ (idx : Fin log'.writes.length) (hlt : idx.val < log.writes.length),
      log'.writes[idx] = log.writes[(⟨idx.val, hlt⟩ : Fin log.writes.length)] :=
    fun _ hlt => List.getElem_append_left hlt
  have hgetLast : ∀ (idx : Fin log'.writes.length), ¬ idx.val < log.writes.length →
      log'.writes[idx] = wNew := fun idx hge => by
    have hlt := idx.isLt; simp only [log', List.length_append, List.length_singleton] at hlt
    change (log.writes ++ [wNew])[idx.val]'(by simp; omega) = wNew
    rw [List.getElem_append_right (by omega)]; simp [show idx.val = log.writes.length by omega]
  have hltOfEnd : ∀ (idx : Fin log'.writes.length), (log'.writes[idx]).iv.endCfg.isSome →
      idx.val < log.writes.length := fun idx hc => by by_contra hge; rw [hgetLast idx hge] at hc; cases hc
  have hmid : MWAbdSim M f cfgMid log' mtr mcfg wTs' := {
    hc := mwAbdCoupling_clientOnly hsim.hc (.writer i) stMid (some (.write v)) rfl rfl
      (fun s => by dsimp only [stMid, st0]; have := hsim.hc.hsubEpochLe (.writer i) s; omega)
      (fun _ h => by simp [stMid] at h)
      ⟨⟨(fun h => by cases h), (fun h => by cases h)⟩,
       ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), (fun h => by cases h)⟩,
       (fun v' hv' => by cases hv'; rfl), (fun _ _ h => by cases h), (fun h => by cases h)⟩
    hwf := ⟨hwf'.hwriteBounds, hwf'.hreadBounds, hwf'.hwriteActive, hwf'.hreadActive, hwf'.hreaderNoWrite⟩
    hmWriteOrigin := fun s mw hmw => by
      obtain ⟨idx, a1, a2⟩ := hsim.hmWriteOrigin s mw hmw
      let j : Fin log'.writes.length := ⟨idx.val, by simp [log', Nat.lt_succ_of_lt idx.isLt]⟩
      refine ⟨j, by simp [wTs', j, idx.isLt, a1], ?_⟩; dsimp only [log']; rw [hgetL j idx.isLt]
      simpa [wTs', j, idx.isLt] using a2
    hwriteMono := fun idx₁ idx₂ hprec hp2 => by
      have h2lt : idx₂.val < log.writes.length := by by_contra hge; simp only [wTs', hge, ↓reduceDIte] at hp2; omega
      have h1lt : idx₁.val < log.writes.length := hltOfEnd idx₁ (by rcases hprec with ⟨e, he, _⟩; rw [he]; rfl)
      rw [hgetL idx₁ h1lt, hgetL idx₂ h2lt] at hprec; simp only [wTs', h1lt, h2lt, ↓reduceDIte] at hp2 ⊢
      exact hsim.hwriteMono ⟨idx₁.val, h1lt⟩ ⟨idx₂.val, h2lt⟩ hprec hp2
    hcompWriteQuorum := fun idx hc => by
      have hlt := hltOfEnd idx hc; rw [hgetL idx hlt] at hc ⊢
      simp only [wTs', hlt, ↓reduceDIte]; exact hsim.hcompWriteQuorum ⟨idx.val, hlt⟩ hc
    hwritePhaseInv := fun j idx hj he => by
      dsimp only [cfgMid]; by_cases hji : j = i
      · subst hji; rw [Function.update_self]
        have hge : ¬ idx.val < log.writes.length := fun hlt => by
          rw [hgetL idx hlt] at hj he
          obtain ⟨e, he'⟩ := Option.isSome_iff_exists.1
            ((hsim.hwf.hwriteActive j).2 (by rw [hcond.2]; simp) _ (List.getElem_mem hlt) hj)
          have he0 : (log.writes[idx.val]'hlt).iv.endCfg = none := he; rw [he'] at he0; cases he0
        exact ⟨fun _ _ => by simp [wTs', hge], (fun _ _ h => by cases h), (fun h => by cases h)⟩
      · rw [Function.update_of_ne (fun h => hji (by cases h; rfl))]
        have hlt : idx.val < log.writes.length := by by_contra hge; rw [hgetLast idx hge] at hj; exact hji hj.symm
        rw [hgetL idx hlt] at hj he
        simpa [MWAbdWriteInv, wTs', hlt, hgetL idx hlt] using hsim.hwritePhaseInv j ⟨idx.val, hlt⟩ hj he
    hreadScanInv := fun cl tS ht => by
      dsimp only [cfgMid]; by_cases hcl : cl = .writer i
      · rw [hcl, Function.update_self]; refine ⟨fun _ => ⟨fun idx e he _ => ?_, Or.inl rfl⟩, (fun _ h => by cases h)⟩
        have hlt := hltOfEnd idx (by rw [he]; rfl); rw [hgetL idx hlt] at he ⊢; simp only [wTs', hlt, ↓reduceDIte]
        obtain ⟨_, Q, hQ, hQs⟩ := hsim.hcompWriteQuorum ⟨idx.val, hlt⟩ (Option.isSome_iff_exists.2 ⟨e, he⟩)
        exact ⟨Q, hQ, fun s hs => ⟨(fun h => by simp [stMid] at h),
          fun _ _ heq => by dsimp only [stMid, st0] at heq; have := hsim.hc.hsubEpochLe (.writer i) s; omega,
          fun _ _ => hQs s hs⟩⟩
      · rw [Function.update_of_ne hcl]
        have ht0 : ClientActiveStart log cl tS := by
          rcases ht with h | ⟨j, rfl, w, hw, hj, he, hs⟩
          · exact Or.inl h
          · rcases List.mem_append.1 hw with hw | hw; · exact Or.inr ⟨j, rfl, w, hw, hj, he, hs⟩
            · simp only [List.mem_singleton] at hw; subst hw; exact False.elim (hcl (congrArg Client.writer hj.symm))
        have h := hsim.hreadScanInv cl tS ht0
        have hliftB := bestRaw_lift_writes (ws := log.writes) (ws' := log'.writes) (wTs := wTs) (wTs' := wTs')
          fun idx₀ _ => ⟨⟨idx₀.val, by simp [log', Nat.lt_succ_of_lt idx₀.isLt]⟩,
            by simp [wTs', idx₀.isLt], by rw [hgetL ⟨idx₀.val, _⟩ idx₀.isLt]⟩
        refine ⟨fun hp => let ⟨a1, a2⟩ := h.1 hp; ⟨fun idx e he hlt => ?_, hliftB _ a2⟩,
          fun v' hv' => let ⟨b1, b2, b3⟩ := h.2 v' hv'; ⟨b1, fun idx e he hlt => ?_, hliftB _ b3⟩⟩
        · have hli := hltOfEnd idx (by rw [he]; rfl); rw [hgetL idx hli] at he ⊢
          simp only [wTs', hli, ↓reduceDIte]; exact a1 ⟨idx.val, hli⟩ e he hlt
        · have hli := hltOfEnd idx (by rw [he]; rfl); rw [hgetL idx hli] at he ⊢
          simp only [wTs', hli, ↓reduceDIte]; exact b2 ⟨idx.val, hli⟩ e he hlt
    hcompReadSpec := fun rd hrd v' e hv' he => by
      obtain ⟨rRaw, a1, a2, a3⟩ := hsim.hcompReadSpec rd hrd v' e hv' he; refine ⟨rRaw, a1, fun idx hprec => ?_, ?_⟩
      · have hlt := hltOfEnd idx (by rcases hprec with ⟨e0, he0, _⟩; rw [he0]; rfl)
        rw [hgetL idx hlt] at hprec; simp only [wTs', hlt, ↓reduceDIte]; exact a2 ⟨idx.val, hlt⟩ hprec
      · rcases a3 with rfl | ⟨idx₀, hp0, hr0, hna⟩; · exact Or.inl rfl
        · let j₀ : Fin log'.writes.length := ⟨idx₀.val, by simp [log', Nat.lt_succ_of_lt idx₀.isLt]⟩
          refine Or.inr ⟨j₀, by simp [wTs', j₀, idx₀.isLt, hp0],
            by rw [hgetL j₀ idx₀.isLt]; simp only [wTs', j₀, idx₀.isLt, ↓reduceDIte]; exact hr0,
            by rw [hgetL j₀ idx₀.isLt]; exact hna⟩ }
  obtain ⟨mtr', mcfg', wTs'', hfinal⟩ := mwAbdSim_syncAndAdvance hmid (.writer i) hcond.1
  have hgoal : (mwAbdFromMaxReg M f).onInvokeWrite i (cfg.clientState (.writer i)) v =
      syncAndAdvance M f (.writer i) stMid := rfl
  rw [hgoal]
  exact ⟨mtr', mcfg', wTs'', by simpa only [cfgMid, Function.update_idem, Function.update_self] using hfinal⟩

/-- Preservation of `MWAbdSim` across `.invokeRead`. -/
private theorem mwAbdSim_invokeRead {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg cfg' : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ} {c : Client k}
    (hsim : MWAbdSim M f cfg log mtr mcfg wTs)
    (hstep : stepCfg (mwAbdFromMaxReg M f) cfg (.invokeRead c) = some cfg') :
    ∃ mtr' mcfg' wTs',
      MWAbdSim M f cfg' (stepHLLog (mwAbdFromMaxReg M f) cfg log (.invokeRead c)) mtr' mcfg' wTs' := by
  have hwf' := stepCfg_preserves_hlLogWellFormed hsim.hwf hstep
  simp only [stepCfg] at hstep; split_ifs at hstep with hcond
  cases hna : (mwAbdFromMaxReg M f).nextAction c (cfg.clientState c) <;> simp [hna] at hstep
  subst hstep
  let st0 := cfg.clientState c
  let stMid : MWAbdState k f M.LState :=
    { st0 with phase := .readPhase, epoch := st0.epoch + 1, done := ∅, bestRaw := 0 }
  let cfgMid : Cfg (mwAbdFromMaxReg M f) :=
    { cfg with clientState := Function.update cfg.clientState c stMid,
               activeOp := Function.update cfg.activeOp c (some .read) }
  have hmid : MWAbdSim M f cfgMid (stepHLLog (mwAbdFromMaxReg M f) cfg log (.invokeRead c)) mtr mcfg wTs := {
    hc := mwAbdCoupling_clientOnly hsim.hc c stMid (some .read) rfl rfl
      (fun s => by dsimp only [stMid, st0]; have := hsim.hc.hsubEpochLe c s; omega)
      (fun _ h => by simp [stMid] at h)
      ⟨⟨(fun h => by cases h), (fun h => by cases h)⟩,
       ⟨(fun _ => rfl), (fun _ => Or.inl rfl)⟩,
       (fun _ h => by cases h), (fun _ _ h => by cases h), (fun h => by cases h)⟩
    hwf := ⟨hwf'.hwriteBounds, hwf'.hreadBounds, hwf'.hwriteActive, hwf'.hreadActive, hwf'.hreaderNoWrite⟩
    hmWriteOrigin := hsim.hmWriteOrigin, hwriteMono := hsim.hwriteMono
    hcompWriteQuorum := hsim.hcompWriteQuorum
    hwritePhaseInv := fun i idx hi he => by
      dsimp only [cfgMid]; by_cases hci : (Client.writer i : Client k) = c
      · rw [hci, Function.update_self]
        exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), (fun h => by cases h)⟩
      · rw [Function.update_of_ne hci]; exact hsim.hwritePhaseInv i idx hi he
    hreadScanInv := fun cl tS ht => by
      dsimp only [cfgMid, stepHLLog] at ht ⊢; by_cases hcl : cl = c
      · rw [hcl, Function.update_self]
        refine ⟨fun _ => ⟨fun idx e he _ => ?_, Or.inl rfl⟩, (fun _ h => by cases h)⟩
        obtain ⟨_, Q, hQ, hQs⟩ := hsim.hcompWriteQuorum idx (Option.isSome_iff_exists.2 ⟨e, he⟩)
        exact ⟨Q, hQ, fun s hs => ⟨(fun h => by simp [stMid] at h),
          (fun _ _ heq => by dsimp only [stMid, st0] at heq; have := hsim.hc.hsubEpochLe c s; omega),
          fun _ _ => hQs s hs⟩⟩
      · rw [Function.update_of_ne hcl]
        have ht0 : ClientActiveStart log cl tS := by
          rcases ht with ⟨r, hr, hc, he, hs⟩ | h
          · rcases List.mem_append.1 hr with hr | hr
            · exact Or.inl ⟨r, hr, hc, he, hs⟩
            · simp only [List.mem_singleton] at hr; subst hr; exact False.elim (hcl hc.symm)
          · exact Or.inr h
        exact hsim.hreadScanInv cl tS ht0
    hcompReadSpec := fun rd hrd v e hv he => by
      rcases List.mem_append.1 hrd with hrd | hrd
      · exact hsim.hcompReadSpec rd hrd v e hv he
      · simp only [List.mem_singleton] at hrd; subst hrd; cases he }
  obtain ⟨mtr', mcfg', wTs', hfinal⟩ := mwAbdSim_syncAndAdvance hmid c hcond.1
  have hgoal : (mwAbdFromMaxReg M f).onInvokeRead c (cfg.clientState c) = syncAndAdvance M f c stMid := rfl
  rw [hgoal]
  exact ⟨mtr', mcfg', wTs', by simpa only [cfgMid, Function.update_idem, Function.update_self] using hfinal⟩

/-- Shared mid-step `MWAbdSim` lifter for `.trigger` before `syncAndAdvance`. -/
private theorem mwAbdSim_trigger_mid {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg cfgNext : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ} {c : Client k} {s₀ : Fin (2 * f + 1)} {r : Fin ℓ}
    {op : RWOp M.RegVal} {subSt' : M.LState} {mcfgS' : Cfg M.alg}
    (hsim : MWAbdSim M f cfg log mtr mcfg wTs) (hnc : c ∉ cfg.crashedClients)
    (hnaG : M.alg.nextAction c ((cfg.clientState c).subState s₀) = .trigger r op subSt')
    (hstepG : stepCfg (mwAbdFromMaxReg M f) cfg (.trigger c) = some cfgNext)
    (hstepM : stepCfg M.alg (mcfg s₀) (.trigger c) = some mcfgS')
    (hcfgN : cfgNext.pending = cfg.pending ++ [⟨(c, cfg.nextSeq c), (s₀, r), op, none⟩] ∧
      cfgNext.nextSeq = Function.update cfg.nextSeq c (cfg.nextSeq c + 1) ∧
      cfgNext.activeOp = cfg.activeOp ∧ cfgNext.mem = cfg.mem ∧
      cfgNext.crashedServers = cfg.crashedServers ∧ cfgNext.crashedClients = cfg.crashedClients) :
    let stMid : MWAbdState k f M.LState :=
      { cfg.clientState c with subState := Function.update (cfg.clientState c).subState s₀ subSt',
                               cursor := (s₀.val + 1) % (2 * f + 1) }
    let cfgMid : Cfg (mwAbdFromMaxReg M f) :=
      { cfg with clientState := Function.update cfg.clientState c stMid,
                 nextSeq := Function.update cfg.nextSeq c (cfg.nextSeq c + 1),
                 pending := cfg.pending ++ [⟨(c, cfg.nextSeq c), (s₀, r), op, none⟩] }
    MWAbdSim M f cfgMid (stepHLLog (mwAbdFromMaxReg M f) cfg log (.trigger c))
      (Function.update mtr s₀ (mtr s₀ ++ [.trigger c])) (Function.update mcfg s₀ mcfgS') wTs := by
  intro stMid cfgMid; have hwf' := stepCfg_preserves_hlLogWellFormed hsim.hwf hstepG
  have hpwf' := stepCfg_preserves_pendingWellFormed hsim.hc.hcfgPwf hstepG
  have hncM : c ∉ (mcfg s₀).crashedClients := by rw [hsim.hc.hcrashedC s₀]; exact hnc
  have hnaM : M.alg.nextAction c ((mcfg s₀).clientState c) = .trigger r op subSt' := by
    rw [← hsim.hc.hstate c s₀]; exact hnaG
  let m₀ := mcfg s₀
  have hmEq : mcfgS' = { m₀ with
      clientState := Function.update m₀.clientState c subSt',
      nextSeq := Function.update m₀.nextSeq c (m₀.nextSeq c + 1),
      pending := m₀.pending ++ [⟨(c, m₀.nextSeq c), r, op, none⟩] } := by
    simp [stepCfg, hncM, hnaM] at hstepM; exact hstepM.symm
  have hsnoc := extractHLLog_snoc M.alg (hsim.hc.hmValid s₀) hstepM
  have hsubSome : (cfg.clientState c).subActive s₀ ≠ none := fun hn => by
    rw [hsim.hc.hsubIdle c s₀ hn] at hnaG; cases hnaG
  have hfa : ∀ {α β} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β},
      List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) :=
    fun h1 h2 => by induction h1 with | nil => exact h2 | cons hr _ ih => exact List.Forall₂.cons hr ih
  refine mwAbdSim_baseStep (s₀ := s₀) (cfg' := cfgMid)
    (log' := stepHLLog (mwAbdFromMaxReg M f) cfg log (.trigger c)) (mcfgS' := mcfgS') hsim rfl rfl hstepM
    (by rw [hmEq]; exact hsim.hc.hmNoCrash s₀) (by rw [hsnoc]; rfl) (by rw [hsnoc]; rfl) rfl
    (fun cl => by by_cases hcl : cl = c <;> simp [hcl, cfgMid, stMid, Function.update_of_ne])
    (fun s r' => by by_cases hs : s = s₀ <;> simp [hs, cfgMid, hmEq, m₀, hsim.hc.hmem, Function.update_of_ne])
    (fun cl s => by
      dsimp only [cfgMid]; by_cases hcl : cl = c <;> by_cases hs : s = s₀
      · subst hcl; subst hs; simp [hmEq, stMid]
      · subst hcl; simp [hs, hmEq, stMid, hsim.hc.hstate]
      · subst hs; simp [Function.update_of_ne hcl, hmEq, m₀, hsim.hc.hstate]
      · simp [Function.update_of_ne hcl, Function.update_of_ne hs, hsim.hc.hstate])
    (by rw [hmEq])
    (fun cl s hn => by
      dsimp only [cfgMid] at hn ⊢; by_cases hcl : cl = c
      · rw [hcl, Function.update_self] at hn ⊢; dsimp only [stMid] at hn ⊢
        rw [Function.update_of_ne (fun h => hsubSome (by rw [← h]; exact hn))]; exact hsim.hc.hsubIdle c s hn
      · rw [Function.update_of_ne hcl] at hn ⊢; exact hsim.hc.hsubIdle cl s hn)
    ⟨by rw [hmEq]; exact hsim.hc.hcrashedC s₀, rfl⟩
    (fun s => by
      dsimp only [cfgMid]; by_cases hs : s = s₀
      · subst hs; simp only [Function.update_self, hmEq, m₀, List.filter_append, List.filter_cons,
          decide_true, List.filter_nil]
        exact hfa (hsim.hc.hpending s) (List.Forall₂.cons ⟨rfl, rfl, rfl, rfl⟩ List.Forall₂.nil)
      · simp [Function.update_of_ne hs, Ne.symm hs, hsim.hc.hpending s])
    ⟨by dsimp only [cfgMid]; rw [← hcfgN.1]; exact hpwf'.1, fun p hp => by
      dsimp only [cfgMid] at hp ⊢; rw [← hcfgN.1] at hp; rw [← hcfgN.2.1]; exact hpwf'.2 p hp⟩
    ⟨hwf'.hwriteBounds, hwf'.hreadBounds, by simpa [cfgMid, hcfgN.2.2.1] using hwf'.hwriteActive,
      by simpa [cfgMid, hcfgN.2.2.1] using hwf'.hreadActive, by simpa [cfgMid, hcfgN.2.2.1] using hwf'.hreaderNoWrite⟩

private theorem setPendingLin_eq_self_of_ne {k : ℕ} {B RegVal : Type} {opId : OpId k}
    {out : RWOutcome RegVal} {l : List (PendingOp k B RegVal)}
    (hne : ∀ q ∈ l, q.id ≠ opId) : setPendingLin opId out l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [setPendingLin, hne x List.mem_cons_self,
      ih (fun q hq => hne q (List.mem_cons_of_mem x hq))]

private theorem erasePending_eq_self_of_ne {k : ℕ} {B RegVal : Type} {opId : OpId k}
    {l : List (PendingOp k B RegVal)}
    (hne : ∀ q ∈ l, q.id ≠ opId) : erasePending opId l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [erasePending, hne x List.mem_cons_self,
      ih (fun q hq => hne q (List.mem_cons_of_mem x hq))]

/-- Shared `MWAbdSim` lifter for `.linOp` on paired pending ops `(pG, pM)`. -/
private theorem mwAbdSim_linOp_step {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg cfgLin : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ}
    {pG : PendingOp k (Fin (2 * f + 1) × Fin ℓ) M.RegVal} {pM : PendingOp k (Fin ℓ) M.RegVal}
    {mMid : Cfg M.alg} (hsim : MWAbdSim M f cfg log mtr mcfg wTs)
    (hfG : cfg.pending.find? (fun p => decide (p.id = pG.id)) = some pG)
    (hpMMem : pM ∈ (mcfg pG.reg.1).pending) (hpm : PendingMatch pG.reg.1 pG pM)
    (hsetRel : ∀ out, List.Forall₂ (PendingMatch pG.reg.1)
      (setPendingLin pG.id out (cfg.pending.filter (fun p => decide (p.reg.1 = pG.reg.1))))
      (setPendingLin pM.id out (mcfg pG.reg.1).pending))
    (hstepG : stepCfg (mwAbdFromMaxReg M f) cfg (.linOp pG.id) = some cfgLin)
    (hstepM : stepCfg M.alg (mcfg pG.reg.1) (.linOp pM.id) = some mMid) :
    MWAbdSim M f cfgLin (stepHLLog (mwAbdFromMaxReg M f) cfg log (.linOp pG.id))
      (Function.update mtr pG.reg.1 (mtr pG.reg.1 ++ [.linOp pM.id]))
      (Function.update mcfg pG.reg.1 mMid) wTs := by
  let s₀ := pG.reg.1
  have hwf' := stepCfg_preserves_hlLogWellFormed hsim.hwf hstepG
  have hpwf' := stepCfg_preserves_pendingWellFormed hsim.hc.hcfgPwf hstepG
  have hpwfS := validRun_pendingWellFormed (hsim.hc.hmValid s₀)
  have hfM := find?_pending_eq_some_of_mem hpwfS.1 hpMMem
  have hresEq : baseAtomicStep (cfg.mem pG.reg) pG.op = baseAtomicStep ((mcfg s₀).mem pM.reg) pM.op := by
    rw [hpm.2.1, hsim.hc.hmem s₀ pM.reg, hpm.2.2.1]
  have hcfgEq : cfgLin = { cfg with
      mem := Function.update cfg.mem pG.reg (baseAtomicStep ((mcfg s₀).mem pM.reg) pM.op).1,
      pending := setPendingLin pG.id (baseAtomicStep ((mcfg s₀).mem pM.reg) pM.op).2 cfg.pending } := by
    simp only [stepCfg, hfG] at hstepG; split_ifs at hstepG
    simp only [Option.some.injEq] at hstepG; rw [← hstepG, hresEq]
  let m₀ := mcfg s₀
  have hmEq : mMid = { m₀ with
      mem := Function.update m₀.mem pM.reg (baseAtomicStep (m₀.mem pM.reg) pM.op).1,
      pending := setPendingLin pM.id (baseAtomicStep (m₀.mem pM.reg) pM.op).2 m₀.pending } := by
    change stepCfg M.alg m₀ (.linOp pM.id) = some mMid at hstepM
    simp only [stepCfg, hfM, m₀] at hstepM; split_ifs at hstepM
    simp only [Option.some.injEq] at hstepM; exact hstepM.symm
  have hsnoc := extractHLLog_snoc M.alg (hsim.hc.hmValid s₀) hstepM
  refine mwAbdSim_baseStep (s₀ := s₀) (cfg' := cfgLin)
    (log' := stepHLLog (mwAbdFromMaxReg M f) cfg log (.linOp pG.id)) (mcfgS' := mMid) hsim rfl rfl hstepM
    (by rw [hmEq]; exact hsim.hc.hmNoCrash s₀) (by rw [hsnoc]; rfl) (by rw [hsnoc]; rfl) (by rw [hcfgEq])
    (fun _ => by rw [hcfgEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun s r' => by
      rw [hcfgEq]; dsimp only; by_cases hs : s = s₀
      · rw [hs]; simp only [Function.update_self, hmEq, m₀]; by_cases hr' : r' = pM.reg
        · rw [hr', hpm.2.1]; simp [s₀]
        · rw [Function.update_of_ne (by rw [hpm.2.1]; intro h; cases h; exact hr' rfl),
            Function.update_of_ne hr']; exact hsim.hc.hmem s₀ r'
      · rw [Function.update_of_ne (by rw [hpm.2.1]; intro h; cases h; exact hs rfl),
          Function.update_of_ne hs]; exact hsim.hc.hmem s r')
    (fun cl s => by rw [hcfgEq]; by_cases hs : s = s₀ <;> simp [hs, hmEq, m₀, Function.update_of_ne, hsim.hc.hstate])
    (by rw [hmEq]) (by rw [hcfgEq]; exact hsim.hc.hsubIdle)
    ⟨by simp only [hmEq, m₀, hcfgEq]; exact hsim.hc.hcrashedC s₀, by rw [hcfgEq]⟩
    (fun s => by
      rw [hcfgEq]; dsimp only; rw [(filter_setPendingLin_erasePending s pG.id _ hsim.hc.hcfgPwf.1).1]
      by_cases hs : s = s₀
      · rw [hs]; simp only [Function.update_self, hmEq, m₀]; exact hsetRel _
      · simp only [Function.update_of_ne hs]
        have hnotM : ∀ q ∈ cfg.pending.filter (fun p => decide (p.reg.1 = s)), q.id ≠ pG.id := fun q hq hqid => by
          have hf1 := find?_pending_eq_some_of_mem hsim.hc.hcfgPwf.1 (List.mem_filter.1 hq).1
          rw [hqid, hfG] at hf1; cases hf1; exact hs ((by simpa [s₀] using (List.mem_filter.1 hq).2 : s₀ = s)).symm
        rw [setPendingLin_eq_self_of_ne hnotM]; exact hsim.hc.hpending s) hpwf' hwf'

/-- Shared mid-step `MWAbdSim` lifter for `.respond` before `syncAndAdvance`. -/
private theorem mwAbdSim_respond_mid {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg cfgNext : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ}
    {pG : PendingOp k (Fin (2 * f + 1) × Fin ℓ) M.RegVal} {pM : PendingOp k (Fin ℓ) M.RegVal}
    {out : RWOutcome M.RegVal} {mNext : Cfg M.alg}
    (hsim : MWAbdSim M f cfg log mtr mcfg wTs)
    (hfG : cfg.pending.find? (fun p => decide (p.id = pG.id)) = some pG)
    (hoG : pG.linOutcome = some out) (hpMMem : pM ∈ (mcfg pG.reg.1).pending)
    (hpm : PendingMatch pG.reg.1 pG pM)
    (heraseRel : List.Forall₂ (PendingMatch pG.reg.1)
      (erasePending pG.id (cfg.pending.filter (fun p => decide (p.reg.1 = pG.reg.1))))
      (erasePending pM.id (mcfg pG.reg.1).pending))
    (hstepG : stepCfg (mwAbdFromMaxReg M f) cfg (.respond pG.id) = some cfgNext)
    (hstepM : stepCfg M.alg (mcfg pG.reg.1) (.respond pM.id) = some mNext) :
    let s₀ := pG.reg.1; let c := pG.id.1
    let subSt' := M.alg.onRespond c ((cfg.clientState c).subState s₀) pG.reg.2 out
    let stMid : MWAbdState k f M.LState :=
      { cfg.clientState c with subState := Function.update (cfg.clientState c).subState s₀ subSt' }
    let cfgMid : Cfg (mwAbdFromMaxReg M f) :=
      { cfg with clientState := Function.update cfg.clientState c stMid,
                 pending := erasePending pG.id cfg.pending }
    MWAbdSim M f cfgMid (stepHLLog (mwAbdFromMaxReg M f) cfg log (.respond pG.id))
      (Function.update mtr s₀ (mtr s₀ ++ [.respond pM.id]))
      (Function.update mcfg s₀ mNext) wTs := by
  intro s₀ c subSt' stMid cfgMid
  have hwf' := stepCfg_preserves_hlLogWellFormed hsim.hwf hstepG
  have hpwf' := stepCfg_preserves_pendingWellFormed hsim.hc.hcfgPwf hstepG
  have hpwfS := validRun_pendingWellFormed (hsim.hc.hmValid s₀)
  have hfM := find?_pending_eq_some_of_mem hpwfS.1 hpMMem
  have hoM : pM.linOutcome = some out := by rw [← hpm.2.2.2]; exact hoG
  have hsubStEq : M.alg.onRespond pM.id.1 ((mcfg s₀).clientState pM.id.1) pM.reg out = subSt' := by
    have hr : pG.reg.2 = pM.reg := by rw [hpm.2.1]
    rw [← hpm.1, ← hr, ← hsim.hc.hstate c s₀]
  let m₀ := mcfg s₀
  have hmEq : mNext =
      { m₀ with
        clientState := Function.update m₀.clientState c subSt',
        pending := erasePending pM.id m₀.pending } := by
    change stepCfg M.alg m₀ (.respond pM.id) = some mNext at hstepM
    simp only [stepCfg, hfM, hoM, hsubStEq, m₀] at hstepM; split_ifs at hstepM
    simp only [Option.some.injEq] at hstepM; rw [← hstepM, ← hpm.1]
  have hcfgEq : cfgNext.pending = erasePending pG.id cfg.pending ∧ cfgNext.nextSeq = cfg.nextSeq ∧
      cfgNext.activeOp = cfg.activeOp := by
    simp only [stepCfg, hfG, hoG] at hstepG; split_ifs at hstepG
    simp only [Option.some.injEq] at hstepG; subst hstepG; exact ⟨rfl, rfl, rfl⟩
  have hsnoc := extractHLLog_snoc M.alg (hsim.hc.hmValid s₀) hstepM
  refine mwAbdSim_baseStep (s₀ := s₀) (cfg' := cfgMid)
    (log' := stepHLLog (mwAbdFromMaxReg M f) cfg log (.respond pG.id)) (mcfgS' := mNext) hsim rfl rfl hstepM
    (by rw [hmEq]; exact hsim.hc.hmNoCrash s₀) (by rw [hsnoc]; rfl) (by rw [hsnoc]; rfl) rfl
    (fun cl => by by_cases hcl : cl = c <;> simp [hcl, cfgMid, stMid, Function.update_of_ne])
    (fun s r' => by by_cases hs : s = s₀ <;> simp [hs, cfgMid, hmEq, m₀, hsim.hc.hmem, Function.update_of_ne])
    (fun cl s => by
      dsimp only [cfgMid]; by_cases hcl : cl = c <;> by_cases hs : s = s₀ <;>
        simp [hcl, hs, hmEq, m₀, stMid, subSt', Function.update_of_ne, hsim.hc.hstate])
    (by rw [hmEq])
    (fun cl s hn => by
      dsimp only [cfgMid] at hn ⊢; by_cases hcl : cl = c
      · rw [hcl, Function.update_self] at hn ⊢; dsimp only [stMid] at hn ⊢; by_cases hs : s = s₀
        · rw [hs] at hn ⊢; simp only [Function.update_self, subSt']
          exact M.hidleResp c _ _ out (hsim.hc.hsubIdle c s₀ hn)
        · rw [Function.update_of_ne hs]; exact hsim.hc.hsubIdle c s hn
      · rw [Function.update_of_ne hcl] at hn ⊢; exact hsim.hc.hsubIdle cl s hn)
    ⟨by rw [hmEq]; exact hsim.hc.hcrashedC s₀, rfl⟩
    (fun s => by
      dsimp only [cfgMid]; rw [(filter_setPendingLin_erasePending s pG.id out hsim.hc.hcfgPwf.1).2]
      by_cases hs : s = s₀
      · rw [hs]; simp only [Function.update_self, hmEq, m₀]; exact heraseRel
      · simp only [Function.update_of_ne hs]
        have hnotM : ∀ q ∈ cfg.pending.filter (fun p => decide (p.reg.1 = s)), q.id ≠ pG.id := fun q hq hqid => by
          have hf1 := find?_pending_eq_some_of_mem hsim.hc.hcfgPwf.1 (List.mem_filter.1 hq).1
          rw [hqid, hfG] at hf1; cases hf1; exact hs ((by simpa [s₀] using (List.mem_filter.1 hq).2 : s₀ = s)).symm
        rw [erasePending_eq_self_of_ne hnotM]; exact hsim.hc.hpending s)
    ⟨by dsimp only [cfgMid]; rw [← hcfgEq.1]; exact hpwf'.1, fun p hp => by
      dsimp only [cfgMid] at hp ⊢; rw [← hcfgEq.1] at hp; rw [← hcfgEq.2.1]; exact hpwf'.2 p hp⟩
    ⟨hwf'.hwriteBounds, hwf'.hreadBounds, by simpa [cfgMid, hcfgEq.2.2] using hwf'.hwriteActive,
      by simpa [cfgMid, hcfgEq.2.2] using hwf'.hreadActive, by simpa [cfgMid, hcfgEq.2.2] using hwf'.hreaderNoWrite⟩

private theorem mwAbd_nextAction_returnWrite_eq {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {c : Client k} {st stRet : MWAbdState k f M.LState}
    (hna : (mwAbdFromMaxReg M f).nextAction c st = .returnWrite stRet) :
    st.phase = .readyWrite ∧ stRet = { st with phase := .idle, done := ∅, bestRaw := 0 } := by
  simp only [mwAbdFromMaxReg] at hna
  cases hph : st.phase with
  | idle | readyRead _ => simp [hph] at hna
  | readyWrite => simp only [hph, ClientAct.returnWrite.injEq] at hna; exact ⟨rfl, hna.symm⟩
  | readPhase | writeRead _ | writeWrite _ _ =>
    simp only [hph] at hna
    cases hf : findTriggerServerAux M f c st st.cursor (2 * f + 1) <;> simp [hf] at hna

private theorem mwAbd_nextAction_returnRead_eq {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {c : Client k} {st stRet : MWAbdState k f M.LState} {vRet : Fin (k + 1)}
    (hna : (mwAbdFromMaxReg M f).nextAction c st = .returnRead vRet stRet) :
    st.phase = .readyRead vRet ∧ stRet = { st with phase := .idle, done := ∅, bestRaw := 0 } := by
  simp only [mwAbdFromMaxReg] at hna
  cases hph : st.phase with
  | idle | readyWrite => simp [hph] at hna
  | readyRead _ =>
    simp only [hph, ClientAct.returnRead.injEq] at hna; exact ⟨congrArg _ hna.1, hna.2.symm⟩
  | readPhase | writeRead _ | writeWrite _ _ =>
    simp only [hph] at hna
    cases hf : findTriggerServerAux M f c st st.cursor (2 * f + 1) <;> simp [hf] at hna

private theorem mwAbd_nextAction_trigger_eq {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {c : Client k} {st stFinal : MWAbdState k f M.LState}
    {b : Fin (2 * f + 1) × Fin ℓ} {op : RWOp M.RegVal}
    (hna : (mwAbdFromMaxReg M f).nextAction c st = .trigger b op stFinal) :
    ∃ (s : Fin (2 * f + 1)) (r : Fin ℓ) (subSt' : M.LState),
      b = (s, r) ∧ findTriggerServerAux M f c st st.cursor (2 * f + 1) = some (s, r, op, subSt') ∧
      stFinal = syncAndAdvance M f c
        { st with subState := Function.update st.subState s subSt'
                  cursor := (s.val + 1) % (2 * f + 1) } := by
  simp only [mwAbdFromMaxReg] at hna
  cases hph : st.phase <;> simp only [hph] at hna <;> try cases hna
  all_goals (
    cases hf : findTriggerServerAux M f c st st.cursor (2 * f + 1) with
    | none => simp [hf] at hna
    | some q =>
      rcases q with ⟨s, r, op0, subSt'⟩; simp only [hf, ClientAct.trigger.injEq] at hna
      obtain ⟨rfl, rfl, rfl⟩ := hna; exact ⟨s, r, subSt', rfl, rfl, rfl⟩)

/-- Preservation of `MWAbdSim` across `.returnWrite`. -/
private theorem mwAbdSim_returnWrite {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg cfg' : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ} {i : Fin k}
    (hsim : MWAbdSim M f cfg log mtr mcfg wTs)
    (hstep : stepCfg (mwAbdFromMaxReg M f) cfg (.returnWrite i) = some cfg') :
    ∃ mtr' mcfg' wTs',
      MWAbdSim M f cfg' (stepHLLog (mwAbdFromMaxReg M f) cfg log (.returnWrite i)) mtr' mcfg' wTs' := by
  have hwf' := stepCfg_preserves_hlLogWellFormed hsim.hwf hstep
  simp only [stepCfg] at hstep; split_ifs at hstep with hnc
  cases hop : cfg.activeOp (.writer i) with
  | none => simp [hop] at hstep
  | some ao => cases ao with
    | read => simp [hop] at hstep
    | write v =>
      cases hna : (mwAbdFromMaxReg M f).nextAction (.writer i) (cfg.clientState (.writer i)) <;>
        simp [hop, hna] at hstep
      subst hstep; rename_i stRet
      obtain ⟨hphR, rfl⟩ := mwAbd_nextAction_returnWrite_eq hna
      obtain ⟨wIdx, hwI, hwV, hwN, hwU⟩ := (hsim.hwf.hwriteActive i).1 v hop
      have hbdW := (hsim.hwf.hwriteBounds _ (List.getElem_mem wIdx.isLt)).2.1
      obtain ⟨hlen, hget⟩ := finishLastWrite_eq_set (t := log.stepIdx + 1) hwI hwN (Nat.le_succ_of_le hbdW) hwU
      obtain ⟨hwPos, Qw, hQw, hQws⟩ := (hsim.hwritePhaseInv i wIdx hwI hwN).2.2 hphR
      let ws' := finishLastWrite i (log.stepIdx + 1) log.writes
      have hlen' : ws'.length = log.writes.length := hlen
      let log' : HLLog k (Fin (k + 1)) :=
        ⟨log.stepIdx + 1, ws', log.reads,
          max log.maxContention (activeCount ⟨log.stepIdx + 1, ws', log.reads, log.maxContention⟩)⟩
      have hlogEq : stepHLLog (mwAbdFromMaxReg M f) cfg log (.returnWrite i) = log' := rfl
      rw [hlogEq]
      let toOld : Fin ws'.length → Fin log.writes.length := fun j => ⟨j.val, by have := j.isLt; omega⟩
      let wTs' : Fin log'.writes.length → ℕ := fun j => wTs (toOld j)
      have hgetF : ∀ (idx : Fin ws'.length), ws'[idx] =
          if toOld idx = wIdx then
            ⟨(log.writes[wIdx]).writer, (log.writes[wIdx]).val,
              ⟨(log.writes[wIdx]).iv.startCfg, some (log.stepIdx + 1),
                fun _ h => by cases h; exact Nat.le_succ_of_le hbdW⟩⟩
          else log.writes[toOld idx] := fun idx => hget (toOld idx)
      refine ⟨mtr, mcfg, wTs', {
        hc := mwAbdCoupling_clientOnly hsim.hc (.writer i) _ none rfl rfl (hsim.hc.hsubEpochLe (.writer i))
          (fun _ h => by simp at h)
          ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), (fun h => by cases h)⟩,
           (fun _ h => by cases h), (fun _ _ h => by cases h), (fun h => by cases h)⟩
        hwf := by rw [← hlogEq]; exact hwf'
        hmWriteOrigin := fun s mw hmw => by
          obtain ⟨idx, a1, a2⟩ := hsim.hmWriteOrigin s mw hmw
          let j : Fin ws'.length := ⟨idx.val, by have := idx.isLt; omega⟩
          have hjOld : toOld j = idx := Fin.ext rfl
          refine ⟨j, by simpa only [wTs', hjOld] using a1, ?_⟩
          dsimp only [log', wTs']; rw [hgetF j]
          have hw1 : wTs (toOld j) = wTs idx := by rw [hjOld]
          rw [hw1]; split_ifs with hjeq
          · dsimp only; have hwi : wIdx = idx := hjeq.symm.trans hjOld; subst hwi; exact a2
          · simp only [hjOld]; exact a2
        hwriteMono := fun idx₁ idx₂ hprec hp2 => by
          dsimp only [log'] at hprec
          have hne1 : toOld idx₁ ≠ wIdx := fun h => by
            rw [hgetF idx₁, hgetF idx₂] at hprec; simp only [h, ↓reduceIte] at hprec
            rcases hprec with ⟨e, he, hlt⟩; cases he
            have h2bd := (hsim.hwf.hwriteBounds _ (List.getElem_mem (toOld idx₂).isLt)).2.1
            split_ifs at hlt <;> (simp only [Fin.getElem_fin] at hlt h2bd; omega)
          have hprec0 : (log.writes[toOld idx₁]).iv.precedes (log.writes[toOld idx₂]).iv := by
            rw [hgetF idx₁, hgetF idx₂] at hprec; simp only [hne1, ↓reduceIte] at hprec
            split_ifs at hprec with h2
            · rcases hprec with ⟨e, he, hlt⟩; exact ⟨e, he, by simp only [h2]; exact hlt⟩
            · exact hprec
          exact hsim.hwriteMono (toOld idx₁) (toOld idx₂) hprec0 hp2
        hcompWriteQuorum := fun idx hc => by
          dsimp only [log'] at hc ⊢; rw [hgetF idx] at hc ⊢; split_ifs at hc ⊢ with hjeq
          · simpa only [wTs', hjeq] using (⟨hwPos, Qw, hQw, hQws⟩ :
              0 < wTs wIdx ∧ ∃ Q, f + 1 ≤ Q.card ∧ ∀ s ∈ Q, ∃ mw ∈ (extractHLLog M.alg (mtr s)).writes,
                mw.iv.endCfg.isSome ∧ encodeTsVal k (wTs wIdx) (log.writes[wIdx]).val ≤ mw.val)
          · exact hsim.hcompWriteQuorum (toOld idx) hc
        hwritePhaseInv := fun j idx hj he => by
          dsimp only [log'] at hj he ⊢
          have hne : toOld idx ≠ wIdx := fun h => by rw [hgetF idx] at he; simp [h] at he
          have hj0 : (log.writes[toOld idx]).writer = j := by rw [hgetF idx] at hj; simpa [hne] using hj
          have he0 : (log.writes[toOld idx]).iv.endCfg = none := by rw [hgetF idx] at he; simpa [hne] using he
          have hji : j ≠ i := fun h => hne (hwU (toOld idx) (by rw [hj0, h]) he0)
          rw [Function.update_of_ne (fun h => hji (by cases h; rfl))]
          have hvalEq : (ws'[idx]).val = (log.writes[toOld idx]).val := by rw [hgetF idx]; simp [hne]
          simpa only [MWAbdWriteInv, wTs', hvalEq] using hsim.hwritePhaseInv j (toOld idx) hj0 he0
        hreadScanInv := fun cl tS ht => by
          dsimp only [log'] at ht ⊢; by_cases hcl : cl = .writer i
          · rw [hcl, Function.update_self]
            exact ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), (fun _ h => by cases h)⟩
          · rw [Function.update_of_ne hcl]
            have ht0 : ClientActiveStart log cl tS := by
              rcases ht with h | ⟨j, rfl, w, hw, hj, he, hs⟩; · exact Or.inl h
              · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hw
                have hm' : m < log.writes.length := by dsimp only at hm; omega
                have hg := hget ⟨m, hm'⟩; by_cases hmeq : (⟨m, hm'⟩ : Fin log.writes.length) = wIdx
                · simp only [hmeq, ↓reduceIte] at hg; rw [hg] at he; cases he
                · simp only [hmeq, ↓reduceIte] at hg; rw [hg] at hj he hs
                  exact Or.inr ⟨j, rfl, _, List.getElem_mem hm', hj, he, hs⟩
            have htLe : tS ≤ log.stepIdx := by
              rcases ht0 with ⟨r, hr, _, _, rfl⟩ | ⟨_, _, w, hw, _, _, rfl⟩
              · exact (hsim.hwf.hreadBounds r hr).2.1
              · exact (hsim.hwf.hwriteBounds w hw).2.1
            have h := hsim.hreadScanInv cl tS ht0
            have hliftB := bestRaw_lift_writes (ws := log.writes) (ws' := ws') (wTs := wTs) (wTs' := wTs')
              fun idx₀ _ => ⟨⟨idx₀.val, by have := idx₀.isLt; omega⟩, rfl, by
                rw [hgetF ⟨idx₀.val, _⟩]; split_ifs with heq
                · dsimp only; rw [(heq.symm.trans (Fin.ext rfl) : wIdx = idx₀)]
                · rfl⟩
            refine ⟨fun hp => let ⟨a1, a2⟩ := h.1 hp; ⟨fun idx e he hlt => ?_, hliftB _ a2⟩,
              fun v' hv' => let ⟨b1, b2, b3⟩ := h.2 v' hv'; ⟨b1, fun idx e he hlt => ?_, hliftB _ b3⟩⟩
            · have hne : toOld idx ≠ wIdx := fun hEq => by
                rw [hgetF idx] at he; simp only [hEq, ↓reduceIte, Option.some.injEq] at he; omega
              rw [hgetF idx] at he ⊢; simp only [hne, ↓reduceIte] at he ⊢; exact a1 (toOld idx) e he hlt
            · have hne : toOld idx ≠ wIdx := fun hEq => by
                rw [hgetF idx] at he; simp only [hEq, ↓reduceIte, Option.some.injEq] at he; omega
              rw [hgetF idx] at he ⊢; simp only [hne, ↓reduceIte] at he ⊢; exact b2 (toOld idx) e he hlt
        hcompReadSpec := fun rd hrd v' e hv' he => by
          obtain ⟨rRaw, a1, a2, a3⟩ := hsim.hcompReadSpec rd hrd v' e hv' he; refine ⟨rRaw, a1, fun idx hprec => ?_, ?_⟩
          · dsimp only [log'] at hprec
            have hne : toOld idx ≠ wIdx := fun h => by
              rw [hgetF idx] at hprec; simp only [h, ↓reduceIte] at hprec
              rcases hprec with ⟨ew, hew, hlt⟩; cases hew; have hrdBd := (hsim.hwf.hreadBounds rd hrd).2.1; omega
            rw [hgetF idx] at hprec; simp only [hne, ↓reduceIte] at hprec; exact a2 (toOld idx) hprec
          · rcases a3 with rfl | ⟨idx₀, hp0, hr0, hna⟩; · exact Or.inl rfl
            · let j₀ : Fin ws'.length := ⟨idx₀.val, by have := idx₀.isLt; omega⟩
              have hj0 : toOld j₀ = idx₀ := Fin.ext rfl
              refine Or.inr ⟨j₀, by simpa only [wTs', hj0] using hp0, ?_, ?_⟩
              · dsimp only [log']; rw [hgetF j₀]; split_ifs with heq
                · simp only [wTs', hj0, (heq.symm.trans hj0 : wIdx = idx₀)]; exact hr0
                · simp only [wTs', hj0]; exact hr0
              · dsimp only [log']; rw [hgetF j₀]; split_ifs with heq
                · intro ⟨er, her, hlt⟩
                  exact hna ⟨er, her, by simp only [← (heq.symm.trans hj0 : wIdx = idx₀)]; exact hlt⟩
                · simp only [hj0]; exact hna }⟩

/-- Preservation of `MWAbdSim` across `.returnRead`. -/
private theorem mwAbdSim_returnRead {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg cfg' : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ} {c : Client k}
    (hsim : MWAbdSim M f cfg log mtr mcfg wTs)
    (hstep : stepCfg (mwAbdFromMaxReg M f) cfg (.returnRead c) = some cfg') :
    ∃ mtr' mcfg' wTs',
      MWAbdSim M f cfg' (stepHLLog (mwAbdFromMaxReg M f) cfg log (.returnRead c)) mtr' mcfg' wTs' := by
  have hwf' := stepCfg_preserves_hlLogWellFormed hsim.hwf hstep
  simp only [stepCfg] at hstep; split_ifs at hstep with hnc
  cases hop : cfg.activeOp c with
  | none => simp [hop] at hstep
  | some ao => cases ao with
    | write _ => simp [hop] at hstep
    | read =>
      cases hna : (mwAbdFromMaxReg M f).nextAction c (cfg.clientState c) <;> simp [hop, hna] at hstep
      subst hstep; rename_i vRet stRet
      obtain ⟨hphR, rfl⟩ := mwAbd_nextAction_returnRead_eq hna
      obtain ⟨rIdx, hrC, hrN, hrU⟩ := (hsim.hwf.hreadActive c).1 hop
      have hbdR := (hsim.hwf.hreadBounds _ (List.getElem_mem rIdx.isLt)).2.1
      obtain ⟨hlen, hget⟩ := finishLastRead_eq_set (v := vRet) (t := log.stepIdx + 1) hrC hrN
        (Nat.le_succ_of_le hbdR) hrU
      have hlogEq : stepHLLog (mwAbdFromMaxReg M f) cfg log (.returnRead c) =
          ⟨log.stepIdx + 1, log.writes, finishLastRead c vRet (log.stepIdx + 1) log.reads,
            max log.maxContention (activeCount ⟨log.stepIdx + 1, log.writes,
              finishLastRead c vRet (log.stepIdx + 1) log.reads, log.maxContention⟩)⟩ := by simp [stepHLLog, hna]
      obtain ⟨hvDec, hprecRaw, hbestSrc⟩ :=
        (hsim.hreadScanInv c (log.reads[rIdx]).iv.startCfg
          (Or.inl ⟨_, List.getElem_mem rIdx.isLt, hrC, hrN, rfl⟩)).2 vRet hphR
      rw [hlogEq]; refine ⟨mtr, mcfg, wTs, {
        hc := mwAbdCoupling_clientOnly hsim.hc c _ none rfl rfl (hsim.hc.hsubEpochLe c)
          (fun _ h => by simp at h)
          ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), (fun h => by cases h)⟩,
           (fun _ h => by cases h), (fun _ _ h => by cases h), (fun h => by cases h)⟩
        hwf := by rw [← hlogEq]; exact hwf'
        hmWriteOrigin := hsim.hmWriteOrigin, hwriteMono := hsim.hwriteMono
        hcompWriteQuorum := hsim.hcompWriteQuorum
        hwritePhaseInv := fun i idx hi he => by
          dsimp only; by_cases hci : (Client.writer i : Client k) = c
          · rw [hci, Function.update_self]
            exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), (fun h => by cases h)⟩
          · rw [Function.update_of_ne hci]; exact hsim.hwritePhaseInv i idx hi he
        hreadScanInv := fun cl tS ht => by
          dsimp only at ht ⊢; by_cases hcl : cl = c
          · rw [hcl, Function.update_self]
            exact ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), (fun _ h => by cases h)⟩
          · rw [Function.update_of_ne hcl]; refine hsim.hreadScanInv cl tS ?_
            rcases ht with ⟨r, hr, hc, he, hs⟩ | h
            · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hr
              have hm' : m < log.reads.length := by dsimp only at hm; omega
              have hg := hget ⟨m, hm'⟩; by_cases hmeq : (⟨m, hm'⟩ : Fin log.reads.length) = rIdx
              · simp only [hmeq, ↓reduceIte] at hg; rw [hg] at he; cases he
              · simp only [hmeq, ↓reduceIte] at hg; rw [hg] at hc he hs
                exact Or.inl ⟨_, List.getElem_mem hm', hc, he, hs⟩
            · exact Or.inr h
        hcompReadSpec := fun rd hrd v' e hv' he => by
          dsimp only at hrd; obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hrd
          have hm' : m < log.reads.length := by omega
          have hg := hget ⟨m, hm'⟩; by_cases hmeq : (⟨m, hm'⟩ : Fin log.reads.length) = rIdx
          · simp only [hmeq, ↓reduceIte] at hg; rw [hg] at hv' he ⊢; cases hv'; cases he
            refine ⟨(cfg.clientState c).bestRaw, hvDec, fun idx ⟨ew, hew, hlt⟩ => ?_, ?_⟩
            · have hle := decodeTs_mono k (hprecRaw idx ew hew hlt); rw [decodeTs_encodeTsVal] at hle; exact hle
            · rcases hbestSrc with h0 | ⟨idx₀, hp0, hr0⟩; · exact Or.inl h0
              · refine Or.inr ⟨idx₀, hp0, hr0, fun ⟨er, her, hlt⟩ => ?_⟩; cases her
                have := (hsim.hwf.hwriteBounds _ (List.getElem_mem idx₀.isLt)).2.1
                simp only [Fin.getElem_fin] at hlt; omega
          · simp only [hmeq, ↓reduceIte] at hg; rw [hg] at hv' he ⊢
            exact hsim.hcompReadSpec _ (List.getElem_mem hm') v' e hv' he }⟩

private theorem mwAbdSim_pending_left {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ} (hsim : MWAbdSim M f cfg log mtr mcfg wTs)
    {pG : PendingOp k (Fin (2 * f + 1) × Fin ℓ) M.RegVal} {opId : OpId k}
    (hf : cfg.pending.find? (fun p => decide (p.id = opId)) = some pG) :
    ∃ pM ∈ (mcfg pG.reg.1).pending, PendingMatch pG.reg.1 pG pM ∧
      (mcfg pG.reg.1).pending.find? (fun p => decide (p.id = pM.id)) = some pM ∧
      (∀ out, List.Forall₂ (PendingMatch pG.reg.1)
        (setPendingLin pG.id out (cfg.pending.filter (fun p => decide (p.reg.1 = pG.reg.1))))
        (setPendingLin pM.id out (mcfg pG.reg.1).pending)) ∧
      List.Forall₂ (PendingMatch pG.reg.1)
        (erasePending pG.id (cfg.pending.filter (fun p => decide (p.reg.1 = pG.reg.1))))
        (erasePending pM.id (mcfg pG.reg.1).pending) := by
  have hndG : ((cfg.pending.filter (fun p => decide (p.reg.1 = pG.reg.1))).map PendingOp.id).Nodup :=
    (hsim.hc.hcfgPwf.1).sublist (List.Sublist.map _ List.filter_sublist)
  have hpwfS := validRun_pendingWellFormed (hsim.hc.hmValid pG.reg.1)
  obtain ⟨pM, hpMMem, hpm, hsetRel, heraseRel⟩ := forall₂_pending_match_ops (hsim.hc.hpending pG.reg.1)
    hndG hpwfS.1 (List.mem_filter.2 ⟨List.mem_of_find?_eq_some hf, by simp⟩)
  exact ⟨pM, hpMMem, hpm, find?_pending_eq_some_of_mem hpwfS.1 hpMMem, hsetRel, heraseRel⟩

/-- Single-step preservation of `MWAbdSim` across every atomic action of `mwAbdFromMaxReg`. -/
theorem stepCfg_preserves_mwAbdSim {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg cfg' : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ} {a : StepAct k (Fin (2 * f + 1)) (Fin (k + 1))}
    (hsim : MWAbdSim M f cfg log mtr mcfg wTs)
    (hstep : stepCfg (mwAbdFromMaxReg M f) cfg a = some cfg') :
    ∃ mtr' mcfg' wTs',
      MWAbdSim M f cfg' (stepHLLog (mwAbdFromMaxReg M f) cfg log a) mtr' mcfg' wTs' := by
  have hwf' := stepCfg_preserves_hlLogWellFormed hsim.hwf hstep
  have hpwf' := stepCfg_preserves_pendingWellFormed hsim.hc.hcfgPwf hstep
  cases a with
  | invokeWrite _ _ => exact mwAbdSim_invokeWrite hsim hstep
  | invokeRead _ => exact mwAbdSim_invokeRead hsim hstep
  | returnWrite _ => exact mwAbdSim_returnWrite hsim hstep
  | returnRead _ => exact mwAbdSim_returnRead hsim hstep
  | crashServer s =>
    simp only [stepCfg, Option.some.injEq] at hstep; subst hstep
    exact ⟨mtr, mcfg, wTs, { hsim with hc := { hsim.hc with hcfgPwf := hpwf' }, hwf := hwf' }⟩
  | crashClient c =>
    simp only [stepCfg, Option.some.injEq] at hstep; subst hstep
    let mcfg' : Fin (2 * f + 1) → Cfg M.alg :=
      fun s => { mcfg s with crashedClients := insert c (mcfg s).crashedClients }
    have hstepM : ∀ s, stepCfg M.alg (mcfg s) (.crashClient c) = some (mcfg' s) := fun s => by simp [stepCfg, mcfg']
    have hsnoc := fun s => extractHLLog_snoc M.alg (hsim.hc.hmValid s) (hstepM s)
    have hwEq : ∀ s, (extractHLLog M.alg (mtr s ++ [.crashClient c])).writes = (extractHLLog M.alg (mtr s)).writes :=
      fun s => by rw [hsnoc s]; rfl
    have hrEq : ∀ s, (extractHLLog M.alg (mtr s ++ [.crashClient c])).reads = (extractHLLog M.alg (mtr s)).reads :=
      fun s => by rw [hsnoc s]; rfl
    exact ⟨fun s => mtr s ++ [.crashClient c], mcfg', wTs, { hsim with
      hc := { hsim.hc with
        hmValid := fun s => by unfold ValidRun; rw [execTrace_append, hsim.hc.hmValid s]; simp [execTrace, hstepM s]
        hcrashedC := fun s => by simp [mcfg', hsim.hc.hcrashedC s], hcfgPwf := hpwf' }
      hwf := hwf', hmWriteOrigin := fun s mw hmw => hsim.hmWriteOrigin s mw (by rwa [hwEq s] at hmw)
      hcompWriteQuorum := fun idx hc => let ⟨hp, Q, hQ, hQs⟩ := hsim.hcompWriteQuorum idx hc
        ⟨hp, Q, hQ, fun s hs => by rw [hwEq s]; exact hQs s hs⟩
      hwritePhaseInv := fun i idx hi he => mwAbdWriteInv_lift_writes (hsim.hwritePhaseInv i idx hi he)
        rfl rfl rfl rfl rfl fun s _ ⟨mw, hmw, hc, hle⟩ => ⟨mw, by rw [hwEq s]; exact hmw, hc, hle⟩
      hreadScanInv := fun cl tS ht => by
        have h := hsim.hreadScanInv cl tS ht; dsimp only at h ⊢
        exact ⟨fun hp => let ⟨a1, a2⟩ := h.1 hp; ⟨fun idx e he hlt => let ⟨Q, hQ, hQs⟩ := a1 idx e he hlt
            ⟨Q, hQ, fun s hs => let hs0 := hQs s hs; ⟨hs0.1, fun hnd ha heq mr hmr hmc hmn => by
                rw [hrEq s] at hmr; rw [hwEq s]; exact hs0.2.1 hnd ha heq mr hmr hmc hmn,
              fun hnd hd => by rw [hwEq s]; exact hs0.2.2 hnd hd⟩⟩, a2⟩, h.2⟩ }⟩
  | trigger c =>
    have hstep0 := hstep; simp only [stepCfg] at hstep0; split_ifs at hstep0 with hnc
    cases hna : (mwAbdFromMaxReg M f).nextAction c (cfg.clientState c) with
    | idle | returnWrite _ | returnRead _ _ => simp [hna] at hstep0
    | trigger b op stFinal =>
      simp only [hna, Option.some.injEq] at hstep0; subst hstep0
      let st := cfg.clientState c
      obtain ⟨s₀, r, subSt', rfl, hft, rfl⟩ := mwAbd_nextAction_trigger_eq hna
      have hnaG := ((findTriggerServerAux_spec M f c st (2 * f + 1) st.cursor).1 s₀ r op subSt' hft).1
      have hstepM : stepCfg M.alg (mcfg s₀) (.trigger c) = some { mcfg s₀ with
          clientState := Function.update (mcfg s₀).clientState c subSt',
          nextSeq := Function.update (mcfg s₀).nextSeq c ((mcfg s₀).nextSeq c + 1),
          pending := (mcfg s₀).pending ++ [⟨(c, (mcfg s₀).nextSeq c), r, op, none⟩] } := by
        simp [stepCfg, hsim.hc.hcrashedC s₀, hnc, ← hsim.hc.hstate c s₀, st, hnaG]
      have hmid := mwAbdSim_trigger_mid hsim hnc hnaG hstep hstepM ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨mtr2, mcfg2, wTs2, hfinal⟩ := mwAbdSim_syncAndAdvance hmid c hnc
      exact ⟨mtr2, mcfg2, wTs2, by simpa only [st, Function.update_idem, Function.update_self] using hfinal⟩
  | linOp opId =>
    have hstep0 := hstep; simp only [stepCfg] at hstep0
    cases hf : cfg.pending.find? (fun p => decide (p.id = opId)) with
    | none => simp [hf] at hstep0
    | some pG =>
      simp only [hf] at hstep0; split_ifs at hstep0 with hcond
      have hpGId : pG.id = opId := by simpa using List.find?_some hf
      subst hpGId
      obtain ⟨pM, hpMMem, hpm, hfM, hsetRel, _⟩ := mwAbdSim_pending_left hsim hf
      have hstepM : stepCfg M.alg (mcfg pG.reg.1) (.linOp pM.id) = some { mcfg pG.reg.1 with
          mem := Function.update (mcfg pG.reg.1).mem pM.reg (baseAtomicStep ((mcfg pG.reg.1).mem pM.reg) pM.op).1,
          pending := setPendingLin pM.id (baseAtomicStep ((mcfg pG.reg.1).mem pM.reg) pM.op).2
            (mcfg pG.reg.1).pending } := by
        have hlinN : pM.linOutcome.isNone := by rw [← hpm.2.2.2]; exact hcond.1
        have hncS : M.alg.δ pM.reg ∉ (mcfg pG.reg.1).crashedServers := by rw [hsim.hc.hmNoCrash pG.reg.1]; simp
        simp [stepCfg, hfM, hlinN, hncS]
      exact ⟨_, _, wTs, mwAbdSim_linOp_step hsim hf hpMMem hpm hsetRel hstep hstepM⟩
  | respond opId =>
    have hstep0 := hstep; simp only [stepCfg] at hstep0
    cases hf : cfg.pending.find? (fun p => decide (p.id = opId)) with
    | none => simp [hf] at hstep0
    | some pG =>
      simp only [hf] at hstep0; cases ho : pG.linOutcome with
      | none => simp [ho] at hstep0
      | some out =>
        simp only [ho] at hstep0; split_ifs at hstep0 with hcond; simp only [Option.some.injEq] at hstep0
        have hpGId : pG.id = opId := by simpa using List.find?_some hf
        subst hpGId
        obtain ⟨pM, hpMMem, hpm, hfM, _, heraseRel⟩ := mwAbdSim_pending_left hsim hf
        have hstepM : stepCfg M.alg (mcfg pG.reg.1) (.respond pM.id) = some { mcfg pG.reg.1 with
            clientState := Function.update (mcfg pG.reg.1).clientState pM.id.1
              (M.alg.onRespond pM.id.1 ((mcfg pG.reg.1).clientState pM.id.1) pM.reg out),
            pending := erasePending pM.id (mcfg pG.reg.1).pending } := by
          have hoM : pM.linOutcome = some out := by rw [← hpm.2.2.2]; exact ho
          have hncM : pM.id.1 ∉ (mcfg pG.reg.1).crashedClients := by
            rw [hsim.hc.hcrashedC pG.reg.1, ← hpm.1]; exact hcond.2
          have hncS : M.alg.δ pM.reg ∉ (mcfg pG.reg.1).crashedServers := by rw [hsim.hc.hmNoCrash pG.reg.1]; simp
          simp [stepCfg, hfM, hoM, hncM, hncS]
        have hmid := mwAbdSim_respond_mid hsim hf ho hpMMem hpm heraseRel hstep hstepM
        obtain ⟨mtr2, mcfg2, wTs2, hfinal⟩ := mwAbdSim_syncAndAdvance hmid pG.id.1 hcond.2
        have hgoal : cfg' = { cfg with
            clientState := Function.update cfg.clientState pG.id.1
              (syncAndAdvance M f pG.id.1 { cfg.clientState pG.id.1 with
                subState := Function.update (cfg.clientState pG.id.1).subState pG.reg.1
                  (M.alg.onRespond pG.id.1 ((cfg.clientState pG.id.1).subState pG.reg.1) pG.reg.2 out) }),
            pending := erasePending pG.id cfg.pending } := hstep0.symm
        rw [hgoal]
        exact ⟨mtr2, mcfg2, wTs2, by simpa only [Function.update_idem, Function.update_self] using hfinal⟩

/-- Every valid run of `mwAbdFromMaxReg` satisfies `MWAbdSim`. -/
theorem validRun_mwAbdSim {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {tr : List (StepAct k (Fin (2 * f + 1)) (Fin (k + 1)))}
    {cfg : Cfg (mwAbdFromMaxReg M f)} (hrun : ValidRun (mwAbdFromMaxReg M f) tr cfg) :
    ∃ mtr mcfg wTs, MWAbdSim M f cfg (extractHLLog (mwAbdFromMaxReg M f) tr) mtr mcfg wTs := by
  have hgen : ∀ (c0 c1 : Cfg (mwAbdFromMaxReg M f)) (l0 : HLLog k (Fin (k + 1)))
      (t : List (StepAct k (Fin (2 * f + 1)) (Fin (k + 1)))) mtr0 mcfg0 wTs0,
      MWAbdSim M f c0 l0 mtr0 mcfg0 wTs0 → execTrace (mwAbdFromMaxReg M f) c0 t = some c1 →
      ∃ mtr1 mcfg1 wTs1, MWAbdSim M f c1 (extractHLLogAux (mwAbdFromMaxReg M f) c0 l0 t) mtr1 mcfg1 wTs1 := by
    intro c0 c1 l0 t; induction t generalizing c0 l0 with
    | nil =>
      intro mtr0 mcfg0 wTs0 hsim hex; simp only [execTrace, Option.some.injEq] at hex; subst hex
      exact ⟨mtr0, mcfg0, wTs0, hsim⟩
    | cons a rest ih =>
      intro mtr0 mcfg0 wTs0 hsim hex; simp only [execTrace] at hex
      cases hs : stepCfg (mwAbdFromMaxReg M f) c0 a with
      | none => simp [hs] at hex
      | some cm =>
        simp only [hs] at hex; rw [extractHLLogAux, hs]
        obtain ⟨mtr1, mcfg1, wTs1, hsim1⟩ := stepCfg_preserves_mwAbdSim hsim hs
        exact ih cm (stepHLLog (mwAbdFromMaxReg M f) c0 l0 a) mtr1 mcfg1 wTs1 hsim1 hex
  exact hgen (initCfg _) cfg (emptyHLLog k (Fin (k + 1))) tr
    (fun _ => []) (fun _ => initCfg M.alg) (fun idx => Fin.elim0 idx)
    { hc := {
        hmValid := fun _ => rfl, hmNoCrash := fun _ => rfl, hmem := fun _ _ => rfl
        hstate := fun _ _ => rfl, hsubAct := fun _ _ => rfl
        hsubIdle := fun c _ _ => M.hinitIdle c, hsubEpochLe := fun _ _ => le_refl 0
        hdoneNone := fun _ _ h => by cases h
        hphaseAct := fun _ => ⟨⟨fun _ => rfl, fun _ => rfl⟩,
          ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), (fun h => by cases h)⟩,
          (fun _ h => by cases h), (fun _ _ h => by cases h), (fun h => by cases h)⟩
        hcrashedC := fun _ => rfl, hpending := fun _ => List.Forall₂.nil
        hcfgPwf := (initCfg_pendingWellFormed _).1 }
      hwf := validRun_hlLogWellFormed (tr := []) rfl
      hmWriteOrigin := fun _ _ h => by cases h
      hwriteMono := fun idx => Fin.elim0 idx, hcompWriteQuorum := fun idx => Fin.elim0 idx
      hwritePhaseInv := fun _ idx => Fin.elim0 idx
      hreadScanInv := fun _ _ ht => by rcases ht with ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h
      hcompReadSpec := fun _ h => by cases h } hrun

/-- **`WS-Regular` Safety of `mwAbdFromMaxReg`:** Directly follows from `validRun_mwAbdSim` and
`hasReadLinearization_of_ts_spec`. -/
theorem mwAbdFromMaxReg_wsRegular {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) :
    IsWSRegular (mwAbdFromMaxReg M f) f := by
  intro tr cfg hrun _ hws log rd hrd v e hv he
  obtain ⟨mtr, mcfg, wTs, hsim⟩ := validRun_mwAbdSim hrun
  obtain ⟨rRaw, hvEq, hprecLe, hsrc⟩ := hsim.hcompReadSpec rd hrd v e hv he
  refine hasReadLinearization_of_ts_spec hws wTs (decodeTs k rRaw)
    (fun idx hc => (hsim.hcompWriteQuorum idx hc).1)
    (fun idx₁ idx₂ hlt hp2 => hsim.hwriteMono idx₁ idx₂ (hws idx₁.val idx₂.val hlt idx₂.isLt) hp2)
    hprecLe ?_
  rcases hsrc with rfl | ⟨idx₀, hp0, hr0, hna⟩
  · exact Or.inl ⟨(decode_zero k).1, by rw [hvEq, (decode_zero k).2]; rfl⟩
  · exact Or.inr ⟨idx₀, hp0, by rw [hr0, decodeTs_encodeTsVal], by rw [hvEq, hr0, decodeVal_encodeTsVal], hna⟩

/-- Active quorum-collecting phases of `mwAbdFromMaxReg`. -/
def IsActiveMWPhase {k : ℕ} : MWAbdPhase k → Prop
  | .readPhase | .writeRead _ | .writeWrite _ _ => True
  | .idle | .readyRead _ | .readyWrite => False

/-- Strict decreasing phase rank used in the wait-freedom measure of `mwAbdFromMaxReg`. -/
def mwAbdPhaseRank {k : ℕ} : MWAbdPhase k → ℕ
  | .idle => 0 | .readyRead _ | .readyWrite => 1
  | .readPhase | .writeWrite _ _ => 2 | .writeRead _ => 3

/-- Pure-`ℕ` lexicographic progress measure for client `c` against healthy servers `H`. -/
def mwAbdMeasure {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    (H : Finset (Fin (2 * f + 1))) (st : MWAbdState k f M.LState) : ℕ :=
  mwAbdPhaseRank st.phase * (4 * (2 * f + 1)) + 2 * (H \ st.done).card +
    (H.filter (fun s => s ∉ st.done ∧ st.subEpoch s < st.epoch)).card

/-- Per-server settledness: server `s` has no pending local return and (in active phases) has
either completed or currently runs an `M` sub-operation. -/
def ServerSettled {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (st : MWAbdState k f M.LState) (s : Fin (2 * f + 1)) : Prop :=
  (st.subActive s = some .read → ∀ raw subSt', M.alg.nextAction c (st.subState s) ≠ .returnRead raw subSt') ∧
  (∀ u, st.subActive s = some (.write u) → ∀ i, c = .writer i →
    ∀ subSt', M.alg.nextAction c (st.subState s) ≠ .returnWrite subSt') ∧
  (IsActiveMWPhase st.phase → (∀ raw v, st.phase = .writeWrite raw v → ∃ i, c = .writer i) →
    s ∉ st.done → st.subActive s ≠ none)

/-- Current-epoch sub-ops match the active phase kind (read vs. write). -/
def SubEpochMatch {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ} (st : MWAbdState k f M.LState) : Prop :=
  ∀ s, st.subEpoch s = st.epoch →
    ((st.phase = .readPhase ∨ ∃ v, st.phase = .writeRead v) →
      st.subActive s = some .read ∨ st.subActive s = none) ∧
    (∀ raw v, st.phase = .writeWrite raw v →
      (∃ u, st.subActive s = some (.write u)) ∨ st.subActive s = none)

/-- Client-wide settledness maintained after every `mwAbdFromMaxReg` step. -/
structure IsSettledClient {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (st : MWAbdState k f M.LState) : Prop where
  hserver : ∀ s, ServerSettled M f c st s
  hdoneLt : IsActiveMWPhase st.phase → st.done.card < f + 1
  hmatch : SubEpochMatch st

private structure CompleteMSubSpec {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (s₀ : Fin (2 * f + 1)) (st st' : MWAbdState k f M.LState) : Prop where
  ph : st'.phase = st.phase
  ep : st'.epoch = st.epoch
  cur : st'.cursor = st.cursor
  subEp : st'.subEpoch = st.subEpoch
  doneSub : st.done ⊆ st'.done
  doneMem : ∀ s ∈ st'.done, s ∈ st.done ∨ s = s₀
  other : ∀ s, s ≠ s₀ → st'.subState s = st.subState s ∧ st'.subActive s = st.subActive s
  idle : ∀ s, st'.subActive s = none → M.alg.nextAction c (st'.subState s) = .idle
  matchEp : SubEpochMatch st'
  noRetR : st'.subActive s₀ = some .read → ∀ raw subSt', M.alg.nextAction c (st'.subState s₀) ≠ .returnRead raw subSt'
  noRetW : ∀ u, st'.subActive s₀ = some (.write u) → ∀ i, c = .writer i →
    ∀ subSt', M.alg.nextAction c (st'.subState s₀) ≠ .returnWrite subSt'

private structure InvokeMSubSpec {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (s₀ : Fin (2 * f + 1)) (st st' : MWAbdState k f M.LState) : Prop where
  ph : st'.phase = st.phase
  ep : st'.epoch = st.epoch
  cur : st'.cursor = st.cursor
  done : st'.done = st.done
  other : ∀ s, s ≠ s₀ →
    st'.subState s = st.subState s ∧ st'.subActive s = st.subActive s ∧ st'.subEpoch s = st.subEpoch s
  epLe : ∀ s, st.subEpoch s ≤ st.epoch → st'.subEpoch s ≤ st'.epoch
  subEpMono : ∀ s, st.subEpoch s ≤ st'.subEpoch s ∨ st.subEpoch s > st.epoch
  idle : ∀ s, st'.subActive s = none → M.alg.nextAction c (st'.subState s) = .idle
  matchEp : SubEpochMatch st'

private structure SyncServerSpec {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (s₀ : Fin (2 * f + 1)) (st st' : MWAbdState k f M.LState) : Prop where
  idle : ∀ s, st'.subActive s = none → M.alg.nextAction c (st'.subState s) = .idle
  matchEp : SubEpochMatch st'
  epLe : ∀ s, st'.subEpoch s ≤ st'.epoch
  settled : ServerSettled M f c st' s₀
  ph : st'.phase = st.phase
  ep : st'.epoch = st.epoch
  cur : st'.cursor = st.cursor
  doneSub : st.done ⊆ st'.done
  doneMem : ∀ s ∈ st'.done, s ∈ st.done ∨ s = s₀
  other : ∀ s, s ≠ s₀ → st'.subState s = st.subState s ∧ st'.subActive s = st.subActive s ∧
    st'.subEpoch s = st.subEpoch s ∧ (ServerSettled M f c st s → ServerSettled M f c st' s)

private structure SyncAllSpec {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (st st' : MWAbdState k f M.LState) : Prop where
  idle : ∀ s, st'.subActive s = none → M.alg.nextAction c (st'.subState s) = .idle
  matchEp : SubEpochMatch st'
  epLe : ∀ s, st'.subEpoch s ≤ st'.epoch
  settled : ∀ s, ServerSettled M f c st' s
  ph : st'.phase = st.phase
  ep : st'.epoch = st.epoch
  cur : st'.cursor = st.cursor
  doneSub : st.done ⊆ st'.done

private structure CheckQuorumSpec {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (st st' : MWAbdState k f M.LState) : Prop where
  idle : ∀ s, st'.subActive s = none → M.alg.nextAction c (st'.subState s) = .idle
  matchEp : SubEpochMatch st'
  epLe : ∀ s, st'.subEpoch s ≤ st'.epoch
  cur : st'.cursor = st.cursor
  doneLt : IsActiveMWPhase st'.phase → st'.done.card < f + 1
  rankLe : st'.phase = st.phase ∨ mwAbdPhaseRank st'.phase < mwAbdPhaseRank st.phase

/-- Combined field-preservation and no-pending-return specification for `completeMSubOp`. -/
private theorem completeMSubOp_spec {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (s₀ : Fin (2 * f + 1)) (st : MWAbdState k f M.LState)
    (hidle : ∀ s, st.subActive s = none → M.alg.nextAction c (st.subState s) = .idle)
    (hmatch : SubEpochMatch st) :
    CompleteMSubSpec M f c s₀ st (completeMSubOp M f c s₀ st) := by
  have hmk : ∀ (subSt' : M.LState), M.alg.nextAction c subSt' = .idle →
      ∀ (st1 : MWAbdState k f M.LState), st1.phase = st.phase → st1.epoch = st.epoch →
        st1.cursor = st.cursor → st1.subState = Function.update st.subState s₀ subSt' →
        st1.subActive = Function.update st.subActive s₀ none → st1.subEpoch = st.subEpoch →
        st.done ⊆ st1.done → (∀ s ∈ st1.done, s ∈ st.done ∨ s = s₀) → CompleteMSubSpec M f c s₀ st st1 :=
    fun subSt' hret st1 hp he hc hss hsa hse hd1 hd2 => ⟨hp, he, hc, hse, hd1, hd2,
      fun s hs => by rw [hss, hsa]; exact ⟨Function.update_of_ne hs _ _, Function.update_of_ne hs _ _⟩,
      fun s hn => by
        rw [hsa] at hn; rw [hss]; by_cases h : s = s₀
        · subst h; simp [hret]
        · rw [Function.update_of_ne h] at hn ⊢; exact hidle s hn,
      fun s hs => by
        rw [hse, he] at hs; rw [hp, hsa]; by_cases h : s = s₀
        · subst h; exact ⟨fun _ => Or.inr (by simp), fun _ _ _ => Or.inr (by simp)⟩
        · rw [Function.update_of_ne h]; exact hmatch s hs,
      (fun h => by simp [hsa] at h), fun _ h => by simp [hsa] at h⟩
  cases hact : st.subActive s₀ with
  | none =>
    unfold completeMSubOp; rw [hact]; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, Finset.Subset.rfl, fun _ h => Or.inl h, fun _ _ => ⟨rfl, rfl⟩,
      hidle, hmatch, (fun h => by rw [hact] at h; cases h), (fun _ h => by rw [hact] at h; cases h)⟩
  | some ao => cases ao with
    | read => cases hna : M.alg.nextAction c (st.subState s₀) with
      | idle | trigger _ _ _ | returnWrite _ =>
        unfold completeMSubOp; rw [hact, hna]; dsimp only
        exact ⟨rfl, rfl, rfl, rfl, Finset.Subset.rfl, fun _ h => Or.inl h, fun _ _ => ⟨rfl, rfl⟩,
          hidle, hmatch, (fun _ _ _ h => by rw [hna] at h; cases h), (fun _ h => by rw [hact] at h; cases h)⟩
      | returnRead raw subSt' =>
        let st1 : MWAbdState k f M.LState := { st with
          subState := Function.update st.subState s₀ subSt', subActive := Function.update st.subActive s₀ none }
        have hstEq : completeMSubOp M f c s₀ st = (match st.phase with
            | .readPhase | .writeRead _ => if st.subEpoch s₀ = st.epoch then
                { st1 with bestRaw := max st.bestRaw raw, done := insert s₀ st.done } else st1
            | _ => st1) := by simp [completeMSubOp, hact, hna, st1]
        have hret := M.hretReadIdle c (st.subState s₀) raw subSt' hna
        rw [hstEq]; dsimp only [st1]; cases hph : st.phase with
        | readPhase | writeRead _ =>
          dsimp only; split_ifs
          · refine hmk subSt' hret _ hph.symm rfl rfl rfl rfl rfl (Finset.subset_insert _ _)
              (fun s h => (Finset.mem_insert.1 h).symm)
          · exact hmk subSt' hret _ hph.symm rfl rfl rfl rfl rfl (fun _ h => h) (fun _ h => Or.inl h)
        | _ => dsimp only; exact hmk subSt' hret _ hph.symm rfl rfl rfl rfl rfl (fun _ h => h) (fun _ h => Or.inl h)
    | write u0 => cases hna : M.alg.nextAction c (st.subState s₀) with
      | idle | trigger _ _ _ | returnRead _ _ =>
        unfold completeMSubOp; rw [hact, hna]; dsimp only
        exact ⟨rfl, rfl, rfl, rfl, Finset.Subset.rfl, fun _ h => Or.inl h, fun _ _ => ⟨rfl, rfl⟩,
          hidle, hmatch, (fun h => by rw [hact] at h; cases h), (fun _ _ _ _ _ h => by rw [hna] at h; cases h)⟩
      | returnWrite subSt' => cases hc : c with
        | reader _ =>
          subst hc; unfold completeMSubOp; rw [hact, hna]; dsimp only
          exact ⟨rfl, rfl, rfl, rfl, Finset.Subset.rfl, fun _ h => Or.inl h, fun _ _ => ⟨rfl, rfl⟩,
            hidle, hmatch, (fun h => by rw [hact] at h; cases h), (fun _ _ _ h => by cases h)⟩
        | writer i =>
          subst hc; let st1 : MWAbdState k f M.LState := { st with
            subState := Function.update st.subState s₀ subSt', subActive := Function.update st.subActive s₀ none }
          have hstEq : completeMSubOp M f (.writer i) s₀ st = (match st.phase with
              | .writeWrite _ _ => if st.subEpoch s₀ = st.epoch then { st1 with done := insert s₀ st.done } else st1
              | _ => st1) := by simp [completeMSubOp, hact, hna, st1]
          have hret := M.hretWriteIdle i (st.subState s₀) subSt' hna
          rw [hstEq]; dsimp only [st1]; cases hph : st.phase with
          | writeWrite _ _ =>
            dsimp only; split_ifs
            · refine hmk subSt' hret _ hph.symm rfl rfl rfl rfl rfl (Finset.subset_insert _ _)
                (fun s h => (Finset.mem_insert.1 h).symm)
            · exact hmk subSt' hret _ hph.symm rfl rfl rfl rfl rfl (fun _ h => h) (fun _ h => Or.inl h)
          | _ => dsimp only; exact hmk subSt' hret _ hph.symm rfl rfl rfl rfl rfl (fun _ h => h) (fun _ h => Or.inl h)

/-- Combined field-preservation, idle-subop, and `SubEpochMatch` specification for `invokeMSubOp`. -/
private theorem invokeMSubOp_spec {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (s₀ : Fin (2 * f + 1)) (st : MWAbdState k f M.LState)
    (hidle : ∀ s, st.subActive s = none → M.alg.nextAction c (st.subState s) = .idle)
    (hmatch : SubEpochMatch st) : InvokeMSubSpec M f c s₀ st (invokeMSubOp M f c s₀ st) := by
  have hnoop : InvokeMSubSpec M f c s₀ st st :=
    ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => h, fun _ => Or.inl (le_refl _), hidle, hmatch⟩
  have hmkUpd : ∀ subSt' act' (hmatch' : SubEpochMatch { st with
      subState := Function.update st.subState s₀ subSt',
      subActive := Function.update st.subActive s₀ (some act'),
      subEpoch := Function.update st.subEpoch s₀ st.epoch }),
      InvokeMSubSpec M f c s₀ st { st with
        subState := Function.update st.subState s₀ subSt',
        subActive := Function.update st.subActive s₀ (some act'),
        subEpoch := Function.update st.subEpoch s₀ st.epoch } := fun subSt' act' hmatch' =>
    ⟨rfl, rfl, rfl, rfl,
      fun s hs => ⟨Function.update_of_ne hs _ _, Function.update_of_ne hs _ _, Function.update_of_ne hs _ _⟩,
      fun s hs => by dsimp only; by_cases h : s = s₀ <;> simp [h, Function.update_of_ne, hs],
      fun s => by
        dsimp only; by_cases h : s = s₀
        · subst h; simp only [Function.update_self]; rcases Nat.lt_or_ge st.epoch (st.subEpoch s) with hlt | hge
          · exact Or.inr hlt
          · exact Or.inl hge
        · rw [Function.update_of_ne h]; exact Or.inl (le_refl _),
      fun s hn => by
        dsimp only at hn ⊢; by_cases h : s = s₀
        · subst h; simp at hn
        · rw [Function.update_of_ne h] at hn ⊢; exact hidle s hn, hmatch'⟩
  by_cases hcond : st.subActive s₀ = none ∧ s₀ ∉ st.done
  · cases hna : M.alg.nextAction c (st.subState s₀) with
    | trigger _ _ _ | returnWrite _ | returnRead _ _ => simpa [invokeMSubOp, hcond, hna] using hnoop
    | idle => cases hph : st.phase with
      | idle | readyRead _ | readyWrite => simpa [invokeMSubOp, hcond, hna, hph] using hnoop
      | readPhase | writeRead _ =>
        simpa [invokeMSubOp, hcond, hna, hph] using
          hmkUpd (M.alg.onInvokeRead c (st.subState s₀)) .read fun s hs => by
            dsimp only at hs ⊢; by_cases h : s = s₀
            · subst h; exact ⟨fun _ => Or.inl (by simp), (fun _ _ hp => by rw [hph] at hp; cases hp)⟩
            · rw [Function.update_of_ne h] at hs ⊢; exact hmatch s hs
      | writeWrite raw' v' => cases hc : c with
        | reader _ => subst hc; simpa [invokeMSubOp, hcond, hna, hph] using hnoop
        | writer i =>
          subst hc; simpa [invokeMSubOp, hcond, hna, hph] using
            hmkUpd (M.alg.onInvokeWrite i (st.subState s₀) raw') (.write raw') fun s hs => by
              dsimp only at hs ⊢; by_cases h : s = s₀
              · subst h; exact ⟨(fun hp => by rcases hp with hp | ⟨_, hp⟩ <;> rw [hph] at hp <;> cases hp),
                  fun _ _ _ => Or.inl ⟨raw', by simp⟩⟩
              · rw [Function.update_of_ne h] at hs ⊢; exact hmatch s hs
  · simpa [invokeMSubOp, hcond] using hnoop

private theorem syncServer_eq_self_of_settled {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ} {c : Client k}
    {st : MWAbdState k f M.LState} {s₀ : Fin (2 * f + 1)}
    (hs : ServerSettled M f c st s₀) (hwr : ∀ raw v, st.phase = .writeWrite raw v → ∃ i, c = .writer i) :
    syncServer M f c s₀ st = st := by
  have hc1 : completeMSubOp M f c s₀ st = st := by
    unfold completeMSubOp; cases hact : st.subActive s₀ with
    | none => rfl
    | some ao => cases ao with
      | read => cases hna : M.alg.nextAction c (st.subState s₀) with
        | returnRead raw subSt' => exact False.elim (hs.1 hact raw subSt' hna)
        | idle | trigger _ _ _ | returnWrite _ => rfl
      | write u => cases hna : M.alg.nextAction c (st.subState s₀) with
        | returnWrite subSt' => cases hc : c with
          | reader _ => rfl | writer i => exact False.elim (hs.2.1 u hact i hc subSt' (hc ▸ hna))
        | idle | trigger _ _ _ | returnRead _ _ => rfl
  have hi : invokeMSubOp M f c s₀ st = st := by
    unfold invokeMSubOp; split_ifs with hcond
    · cases hna : M.alg.nextAction c (st.subState s₀) with
      | trigger _ _ _ | returnWrite _ | returnRead _ _ => rfl
      | idle =>
        cases hph : st.phase with
        | idle | readyRead _ | readyWrite => rfl
        | readPhase | writeRead _ | writeWrite _ _ =>
          exact False.elim (hs.2.2 (by rw [hph]; trivial) hwr hcond.2 hcond.1)
    · rfl
  unfold syncServer; rw [hc1, hi, hc1]

private theorem syncServer_settled {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (s₀ : Fin (2 * f + 1)) (st : MWAbdState k f M.LState)
    (hidle : ∀ s, st.subActive s = none → M.alg.nextAction c (st.subState s) = .idle)
    (hmatch : SubEpochMatch st) (hep : ∀ s, st.subEpoch s ≤ st.epoch) :
    SyncServerSpec M f c s₀ st (syncServer M f c s₀ st) := by
  let st1 := completeMSubOp M f c s₀ st
  let st2 := invokeMSubOp M f c s₀ st1
  let st3 := completeMSubOp M f c s₀ st2
  have h1 := completeMSubOp_spec M f c s₀ st hidle hmatch
  have h2 := invokeMSubOp_spec M f c s₀ st1 h1.idle h1.matchEp
  have h3 := completeMSubOp_spec M f c s₀ st2 h2.idle h2.matchEp
  have hact3 : IsActiveMWPhase st3.phase → (∀ raw v, st3.phase = .writeWrite raw v → ∃ i, c = .writer i) →
      s₀ ∉ st3.done → st3.subActive s₀ ≠ none := by
    intro hact hwr hnd hnone
    have hnd2 : s₀ ∉ st2.done := fun h => hnd (h3.doneSub h)
    have hnd1 : s₀ ∉ st1.done := by rwa [← h2.done]
    have hact1 : IsActiveMWPhase st1.phase := by rwa [h3.ph, h2.ph] at hact
    have hwr1 : ∀ raw v, st1.phase = .writeWrite raw v → ∃ i, c = .writer i :=
      fun raw v hp => hwr raw v (by rw [h3.ph, h2.ph, hp])
    by_cases ha1 : st1.subActive s₀ = none
    · have hid1 : M.alg.nextAction c (st1.subState s₀) = .idle := h1.idle s₀ ha1
      cases hph : st1.phase with
      | idle | readyRead _ | readyWrite => simp [IsActiveMWPhase, hph] at hact1
      | readPhase | writeRead v =>
        have hst2 : st2.subActive s₀ = some .read ∧ st2.subEpoch s₀ = st2.epoch := by
          dsimp only [st2, invokeMSubOp]; simp [ha1, hnd1, hid1, hph]
        dsimp only [st3, completeMSubOp] at hnd hnone; rw [hst2.1] at hnd hnone
        cases hna2 : M.alg.nextAction c (st2.subState s₀) with
        | idle | trigger _ _ _ | returnWrite _ => simp [hna2, hst2.1] at hnone
        | returnRead _ _ =>
          rw [hna2] at hnd; dsimp only at hnd; rw [h2.ph, hph] at hnd; dsimp only at hnd
          simp only [hst2.2, ↓reduceIte] at hnd; exact hnd (Finset.mem_insert_self s₀ _)
      | writeWrite raw v =>
        obtain ⟨i, rfl⟩ := hwr1 raw v hph
        have hst2 : st2.subActive s₀ = some (.write raw) ∧ st2.subEpoch s₀ = st2.epoch := by
          dsimp only [st2, invokeMSubOp]; simp [ha1, hnd1, hid1, hph]
        dsimp only [st3, completeMSubOp] at hnd hnone; rw [hst2.1] at hnd hnone
        cases hna2 : M.alg.nextAction (.writer i) (st2.subState s₀) with
        | idle | trigger _ _ _ | returnRead _ _ => simp [hna2, hst2.1] at hnone
        | returnWrite _ =>
          rw [hna2] at hnd; dsimp only at hnd; rw [h2.ph, hph] at hnd; dsimp only at hnd
          simp only [hst2.2, ↓reduceIte] at hnd; exact hnd (Finset.mem_insert_self s₀ _)
    · have h2eq : st2 = st1 := by dsimp only [st2, invokeMSubOp]; simp [ha1]
      have h3eq : st3 = st1 := by
        dsimp only [st3]; rw [h2eq]; unfold completeMSubOp; cases ha : st1.subActive s₀ with
        | none => exact False.elim (ha1 ha)
        | some ao => cases ao with
          | read => cases hna : M.alg.nextAction c (st1.subState s₀) with
            | returnRead raw subSt' => exact False.elim (h1.noRetR ha raw subSt' hna)
            | idle | trigger _ _ _ | returnWrite _ => rfl
          | write u => cases hna : M.alg.nextAction c (st1.subState s₀) with
            | returnWrite subSt' => cases hc : c with
              | reader _ => rfl
              | writer i => exact False.elim (h1.noRetW u ha i hc subSt' hna)
            | idle | trigger _ _ _ | returnRead _ _ => rfl
      rw [h3eq] at hnone; exact ha1 hnone
  have hph : st3.phase = st.phase := h3.ph.trans (h2.ph.trans h1.ph)
  have hdn : st.done ⊆ st3.done := Finset.Subset.trans (by rw [h2.done]; exact h1.doneSub) h3.doneSub
  refine ⟨h3.idle, h3.matchEp, fun s => by
      change st3.subEpoch s ≤ st3.epoch; rw [h3.subEp, h3.ep]; exact h2.epLe s (by rw [h1.subEp, h1.ep]; exact hep s),
    ⟨h3.noRetR, h3.noRetW, hact3⟩, hph, h3.ep.trans (h2.ep.trans h1.ep), h3.cur.trans (h2.cur.trans h1.cur), hdn,
    fun s hs => by
      rcases h3.doneMem s hs with hs2 | rfl
      · rw [h2.done] at hs2; exact h1.doneMem s hs2
      · exact Or.inr rfl,
    fun s hne => ?_⟩
  have hss : st3.subState s = st.subState s := (h3.other s hne).1.trans ((h2.other s hne).1.trans (h1.other s hne).1)
  have hsa : st3.subActive s = st.subActive s :=
    (h3.other s hne).2.trans ((h2.other s hne).2.1.trans (h1.other s hne).2)
  have hse : st3.subEpoch s = st.subEpoch s := by rw [h3.subEp, (h2.other s hne).2.2, h1.subEp]
  exact ⟨hss, hsa, hse, fun hset => ⟨by rw [show syncServer M f c s₀ st = st3 from rfl, hsa, hss]; exact hset.1,
    by rw [show syncServer M f c s₀ st = st3 from rfl, hsa, hss]; exact hset.2.1,
    fun ha hwr hnd => by
      rw [show syncServer M f c s₀ st = st3 from rfl, hsa]
      exact hset.2.2 (by rwa [← hph]) (fun r v hp => hwr r v (hph.trans hp)) fun hd => hnd (hdn hd)⟩⟩

private theorem syncAllServers_settled {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (st : MWAbdState k f M.LState)
    (hidle : ∀ s, st.subActive s = none → M.alg.nextAction c (st.subState s) = .idle)
    (hmatch : SubEpochMatch st) (hep : ∀ s, st.subEpoch s ≤ st.epoch) :
    SyncAllSpec M f c st (syncAllServers M f c st) := by
  have hfold : ∀ (ss : List (Fin (2 * f + 1))) (acc : MWAbdState k f M.LState),
      (∀ s, acc.subActive s = none → M.alg.nextAction c (acc.subState s) = .idle) →
      SubEpochMatch acc → (∀ s, acc.subEpoch s ≤ acc.epoch) →
      ∀ (S : Finset (Fin (2 * f + 1))), (∀ s ∈ S, ServerSettled M f c acc s) →
      let out := ss.foldl (fun a s => syncServer M f c s a) acc
      (∀ s, out.subActive s = none → M.alg.nextAction c (out.subState s) = .idle) ∧
      SubEpochMatch out ∧ (∀ s, out.subEpoch s ≤ out.epoch) ∧
      (∀ s, (s ∈ S ∨ s ∈ ss) → ServerSettled M f c out s) ∧
      out.phase = acc.phase ∧ out.epoch = acc.epoch ∧ out.cursor = acc.cursor ∧ acc.done ⊆ out.done := by
    intro ss; induction ss with
    | nil =>
      intro acc hi hm he S hS
      exact ⟨hi, hm, he, fun s h => hS s (by simpa using h), rfl, rfl, rfl, Finset.Subset.rfl⟩
    | cons s0 rest ih =>
      intro acc hi hm he S hS; have h1 := syncServer_settled M f c s0 acc hi hm he
      have h2 := ih _ h1.idle h1.matchEp h1.epLe (insert s0 S) (fun s hs => by
        rcases Finset.mem_insert.1 hs with rfl | hs'
        · exact h1.settled
        · by_cases heq : s = s0
          · subst heq; exact h1.settled
          · exact (h1.other s heq).2.2.2 (hS s hs'))
      exact ⟨h2.1, h2.2.1, h2.2.2.1, fun s hs => h2.2.2.2.1 s (by
          rcases hs with h | h; exact Or.inl (Finset.mem_insert_of_mem h)
          rcases List.mem_cons.1 h with rfl | hr; exact Or.inl (Finset.mem_insert_self _ _); exact Or.inr hr),
        h2.2.2.2.2.1.trans h1.ph, h2.2.2.2.2.2.1.trans h1.ep,
        h2.2.2.2.2.2.2.1.trans h1.cur, Finset.Subset.trans h1.doneSub h2.2.2.2.2.2.2.2⟩
  have hr := hfold (List.finRange (2 * f + 1)) st hidle hmatch hep ∅ (fun _ h => by cases h)
  exact ⟨hr.1, hr.2.1, hr.2.2.1, fun s => hr.2.2.2.1 s (Or.inr (List.mem_finRange s)),
    hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩

private theorem syncAllServers_from_oneServer {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (s₀ : Fin (2 * f + 1)) (st : MWAbdState k f M.LState)
    (hwr : ∀ raw v, st.phase = .writeWrite raw v → ∃ i, c = .writer i)
    (hother : ∀ s, s ≠ s₀ → ServerSettled M f c st s)
    (hidle : ∀ s, st.subActive s = none → M.alg.nextAction c (st.subState s) = .idle)
    (hmatch : SubEpochMatch st) (hep : ∀ s, st.subEpoch s ≤ st.epoch) :
    syncAllServers M f c st = syncServer M f c s₀ st := by
  have hfold : ∀ (ss : List (Fin (2 * f + 1))) (acc : MWAbdState k f M.LState),
      ss.Nodup → (∀ raw v, acc.phase = .writeWrite raw v → ∃ i, c = .writer i) →
      (∀ s, s ≠ s₀ → ServerSettled M f c acc s) →
      (∀ s, acc.subActive s = none → M.alg.nextAction c (acc.subState s) = .idle) →
      SubEpochMatch acc → (∀ s, acc.subEpoch s ≤ acc.epoch) →
      ss.foldl (fun a s => syncServer M f c s a) acc = if s₀ ∈ ss then syncServer M f c s₀ acc else acc := by
    intro ss; induction ss with
    | nil => intro acc _ _ _ _ _ _; simp
    | cons s rest ih =>
      intro acc hnd hwrA hoth hi hm he; have hnd' := List.nodup_cons.1 hnd
      by_cases hs : s = s₀
      · subst hs; simp only [List.foldl_cons, List.mem_cons, true_or, ↓reduceIte]
        have h1 := syncServer_settled M f c s acc hi hm he
        simpa [hnd'.1] using ih _ hnd'.2 (fun r v hp => hwrA r v (by rw [← h1.ph, hp]))
          (fun s' hne => (h1.other s' hne).2.2.2 (hoth s' hne)) h1.idle h1.matchEp h1.epLe
      · simp only [List.foldl_cons, List.mem_cons, Ne.symm hs, false_or]
        rw [syncServer_eq_self_of_settled (hoth s hs) hwrA]; exact ih acc hnd'.2 hwrA hoth hi hm he
  simpa [syncAllServers, List.mem_finRange] using hfold (List.finRange (2 * f + 1)) st
    (List.nodup_finRange _) hwr hother hidle hmatch hep

private theorem checkQuorum_settled {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (st : MWAbdState k f M.LState)
    (hidle : ∀ s, st.subActive s = none → M.alg.nextAction c (st.subState s) = .idle)
    (hmatch : SubEpochMatch st) (hep : ∀ s, st.subEpoch s ≤ st.epoch) :
    CheckQuorumSpec M f c st (checkQuorum M f st) := by
  unfold checkQuorum; split_ifs with hq
  · cases hph : st.phase with
    | idle | readyRead _ | readyWrite =>
      exact ⟨hidle, hmatch, hep, rfl, (fun h => by rw [hph] at h; cases h), Or.inl rfl⟩
    | readPhase | writeWrite _ _ =>
      exact ⟨hidle, fun _ _ => ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), (fun _ _ h => by cases h)⟩,
        hep, rfl, (fun h => by cases h), Or.inr (by rw [hph]; simp [mwAbdPhaseRank])⟩
    | writeRead v =>
      exact ⟨hidle, (fun s hs => by dsimp only at hs; have := hep s; omega),
        (fun s => by dsimp only; have := hep s; omega), rfl, (fun _ => by simp),
        Or.inr (by rw [hph]; simp [mwAbdPhaseRank])⟩
  · exact ⟨hidle, hmatch, hep, rfl, (fun _ => by omega), Or.inl rfl⟩

/-- `syncAndAdvance` always produces a settled client state (`IsSettledClient`). -/
private theorem syncAndAdvance_settled {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (st : MWAbdState k f M.LState)
    (hidle : ∀ s, st.subActive s = none → M.alg.nextAction c (st.subState s) = .idle)
    (hmatch : SubEpochMatch st) (hep : ∀ s, st.subEpoch s ≤ st.epoch) :
    IsSettledClient M f c (syncAndAdvance M f c st) ∧ (syncAndAdvance M f c st).cursor = st.cursor ∧
    (∀ s, (syncAndAdvance M f c st).subActive s = none →
      M.alg.nextAction c ((syncAndAdvance M f c st).subState s) = .idle) ∧
    (∀ s, (syncAndAdvance M f c st).subEpoch s ≤ (syncAndAdvance M f c st).epoch) := by
  have h1 := syncAllServers_settled M f c st hidle hmatch hep
  have h2 := checkQuorum_settled M f c _ h1.idle h1.matchEp h1.epLe
  have h3 := syncAllServers_settled M f c _ h2.idle h2.matchEp h2.epLe
  have h4 := checkQuorum_settled M f c _ h3.idle h3.matchEp h3.epLe
  have hser4 : ∀ s, ServerSettled M f c (syncAndAdvance M f c st) s := by
    intro s; let stA := syncAllServers M f c (checkQuorum M f (syncAllServers M f c st))
    change ServerSettled M f c (checkQuorum M f stA) s; unfold checkQuorum; split_ifs with hq
    · cases hph : stA.phase with
      | idle | readyRead _ | readyWrite => exact h3.settled s
      | readPhase | writeWrite _ _ => exact ⟨(h3.settled s).1, (h3.settled s).2.1, fun h => by cases h⟩
      | writeRead v =>
        have hph2 : (checkQuorum M f (syncAllServers M f c st)).phase = .writeRead v := by rw [← h3.ph]; exact hph
        have hlt2 := h2.doneLt (by rw [hph2]; trivial)
        have hwr2 : ∀ raw v', (checkQuorum M f (syncAllServers M f c st)).phase = .writeWrite raw v' →
            ∃ i, c = .writer i := fun _ _ hp => by rw [hph2] at hp; cases hp
        have hser2 : ∀ s', ServerSettled M f c (checkQuorum M f (syncAllServers M f c st)) s' := fun s' => by
          dsimp only [checkQuorum] at hph2 ⊢; split_ifs at hph2 ⊢
          · cases hph1 : (syncAllServers M f c st).phase <;> simp [hph1] at hph2
          · exact h1.settled s'
        have hnoop : stA = checkQuorum M f (syncAllServers M f c st) := by
          change syncAllServers M f c (checkQuorum M f (syncAllServers M f c st)) = _
          rw [syncAllServers_from_oneServer M f c s _ hwr2 (fun s' _ => hser2 s') h2.idle h2.matchEp h2.epLe,
            syncServer_eq_self_of_settled (hser2 s) hwr2]
        rw [hnoop] at hq; omega
    · exact h3.settled s
  exact ⟨⟨hser4, h4.doneLt, h4.matchEp⟩, h4.cur.trans (h3.cur.trans (h2.cur.trans h1.cur)), h4.idle, h4.epLe⟩

private def AllSettled {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (cfg : Cfg (mwAbdFromMaxReg M f)) : Prop :=
  (∀ c s, (cfg.clientState c).subActive s = none → M.alg.nextAction c ((cfg.clientState c).subState s) = .idle) ∧
  (∀ c s, (cfg.clientState c).subEpoch s ≤ (cfg.clientState c).epoch) ∧ (∀ c, IsSettledClient M f c (cfg.clientState c))

private theorem allSettled_update {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {c0 cm : Cfg (mwAbdFromMaxReg M f)} (h0 : AllSettled M f c0) (cl : Client k) (stNew : MWAbdState k f M.LState)
    (hcm : cm.clientState = Function.update c0.clientState cl stNew)
    (hiN : ∀ s, stNew.subActive s = none → M.alg.nextAction cl (stNew.subState s) = .idle)
    (heN : ∀ s, stNew.subEpoch s ≤ stNew.epoch) (hsN : IsSettledClient M f cl stNew) : AllSettled M f cm := by
  rw [AllSettled, hcm]; refine ⟨fun c s hn => ?_, fun c s => ?_, fun c => ?_⟩
  · by_cases hc : c = cl
    · rw [hc, Function.update_self] at hn ⊢; exact hiN s hn
    · rw [Function.update_of_ne hc] at hn ⊢; exact h0.1 c s hn
  · by_cases hc : c = cl
    · rw [hc, Function.update_self]; exact heN s
    · rw [Function.update_of_ne hc]; exact h0.2.1 c s
  · by_cases hc : c = cl
    · rw [hc, Function.update_self]; exact hsN
    · rw [Function.update_of_ne hc]; exact h0.2.2 c

/-- Every valid run of `mwAbdFromMaxReg` keeps every client settled (`IsSettledClient`). -/
theorem validRun_mwAbdSettled {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {tr : List (StepAct k (Fin (2 * f + 1)) (Fin (k + 1)))}
    {cfg : Cfg (mwAbdFromMaxReg M f)} (hrun : ValidRun (mwAbdFromMaxReg M f) tr cfg) :
    ∀ c, IsSettledClient M f c (cfg.clientState c) := by
  have hgen : ∀ (c0 c1 : Cfg (mwAbdFromMaxReg M f))
      (t : List (StepAct k (Fin (2 * f + 1)) (Fin (k + 1)))),
      AllSettled M f c0 → execTrace (mwAbdFromMaxReg M f) c0 t = some c1 →
      AllSettled M f c1 := by
    intro c0 c1 t; induction t generalizing c0 with
    | nil => intro hs hex; simp only [execTrace, Option.some.injEq] at hex; subst hex; exact hs
    | cons a rest ih =>
      intro hs hex; simp only [execTrace] at hex
      cases hst : stepCfg (mwAbdFromMaxReg M f) c0 a with
      | none => simp [hst] at hex
      | some cm =>
        simp only [hst] at hex
        have hupdSync : ∀ {cl stMid}
            (hcm : cm.clientState =
              Function.update c0.clientState cl (syncAndAdvance M f cl stMid)),
            (∀ s, stMid.subActive s = none → M.alg.nextAction cl (stMid.subState s) = .idle) →
            SubEpochMatch stMid → (∀ s, stMid.subEpoch s ≤ stMid.epoch) → AllSettled M f cm := by
          intro cl stMid hcm hiM hmM heM
          have h := syncAndAdvance_settled M f cl stMid hiM hmM heM
          exact allSettled_update hs cl _ hcm h.2.2.1 h.2.2.2 h.1
        have hretIdle : ∀ (cl : Client k) (hcm : cm.clientState = Function.update c0.clientState cl
              { c0.clientState cl with phase := .idle, done := ∅, bestRaw := 0 }),
            AllSettled M f cm := fun cl hcm => allSettled_update hs cl _ hcm (hs.1 cl) (hs.2.1 cl)
          ⟨fun s => ⟨((hs.2.2 cl).hserver s).1, ((hs.2.2 cl).hserver s).2.1, (fun h => by simp [IsActiveMWPhase] at h)⟩,
           (fun h => by simp [IsActiveMWPhase] at h),
           fun _ _ => ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), (fun _ _ h => by cases h)⟩⟩
        have hstepS : AllSettled M f cm := by
          cases a with
          | crashServer _ | crashClient _ => simp only [stepCfg, Option.some.injEq] at hst; subst hst; exact hs
          | linOp opId =>
            simp only [stepCfg] at hst
            cases hf : c0.pending.find? (fun p => decide (p.id = opId)) with
            | none => simp [hf] at hst
            | some p =>
              simp only [hf] at hst; split_ifs at hst; simp only [Option.some.injEq] at hst; subst hst; exact hs
          | invokeWrite i _ =>
            simp only [stepCfg] at hst; split_ifs at hst
            cases hna : (mwAbdFromMaxReg M f).nextAction (.writer i) (c0.clientState (.writer i)) <;>
              simp [hna] at hst; subst hst
            exact hupdSync rfl (hs.1 (.writer i)) (fun s h => by dsimp only at h; have := hs.2.1 (.writer i) s; omega)
              (fun s => by dsimp only; have := hs.2.1 (.writer i) s; omega)
          | invokeRead cl =>
            simp only [stepCfg] at hst; split_ifs at hst
            cases hna : (mwAbdFromMaxReg M f).nextAction cl (c0.clientState cl) <;> simp [hna] at hst; subst hst
            exact hupdSync rfl (hs.1 cl) (fun s h => by dsimp only at h; have := hs.2.1 cl s; omega)
              (fun s => by dsimp only; have := hs.2.1 cl s; omega)
          | trigger cl =>
            simp only [stepCfg] at hst; split_ifs at hst
            cases hna : (mwAbdFromMaxReg M f).nextAction cl (c0.clientState cl) <;> simp [hna] at hst
            subst hst; rename_i b op stFin; let st := c0.clientState cl
            obtain ⟨s₀, r, subSt', rfl, hft, rfl⟩ := mwAbd_nextAction_trigger_eq hna
            have hnaM := ((findTriggerServerAux_spec M f cl st (2 * f + 1) st.cursor).1 s₀ r op subSt' hft).1
            have hsubSome : st.subActive s₀ ≠ none := fun hn => by rw [hs.1 cl s₀ hn] at hnaM; cases hnaM
            exact hupdSync rfl (fun s hn => by
              dsimp only; rw [Function.update_of_ne (fun h => hsubSome (by rw [← h]; exact hn))]
              exact hs.1 cl s hn) (hs.2.2 cl).hmatch (hs.2.1 cl)
          | respond opId =>
            simp only [stepCfg] at hst
            cases hf : c0.pending.find? (fun p => decide (p.id = opId)) with
            | none => simp [hf] at hst
            | some p =>
              simp only [hf] at hst; cases ho : p.linOutcome with
              | none => simp [ho] at hst
              | some out =>
                simp only [ho] at hst; split_ifs at hst; simp only [Option.some.injEq] at hst; subst hst
                exact hupdSync rfl (fun s hn => by
                  dsimp only at hn ⊢; by_cases h : s = p.reg.1
                  · rw [h, Function.update_self]; rw [h] at hn; exact M.hidleResp p.id.1 _ _ _ (hs.1 p.id.1 p.reg.1 hn)
                  · rw [Function.update_of_ne h]; exact hs.1 p.id.1 s hn) (hs.2.2 p.id.1).hmatch (hs.2.1 p.id.1)
          | returnWrite i =>
            simp only [stepCfg] at hst; split_ifs at hst
            cases hop : c0.activeOp (.writer i) with
            | none => simp [hop] at hst
            | some ao => cases ao with
              | read => simp [hop] at hst
              | write _ =>
                cases hna : (mwAbdFromMaxReg M f).nextAction (.writer i) (c0.clientState (.writer i)) <;>
                  simp [hop, hna] at hst
                subst hst; obtain ⟨_, rfl⟩ := mwAbd_nextAction_returnWrite_eq hna; exact hretIdle (.writer i) rfl
          | returnRead cl =>
            simp only [stepCfg] at hst; split_ifs at hst
            cases hop : c0.activeOp cl with
            | none => simp [hop] at hst
            | some ao => cases ao with
              | write _ => simp [hop] at hst
              | read =>
                cases hna : (mwAbdFromMaxReg M f).nextAction cl (c0.clientState cl) <;> simp [hop, hna] at hst
                subst hst; obtain ⟨_, rfl⟩ := mwAbd_nextAction_returnRead_eq hna; exact hretIdle cl rfl
        exact ih cm hstepS hex
  exact (hgen (initCfg _) cfg tr ⟨fun c _ _ => M.hinitIdle c, fun _ _ => le_refl 0, fun c =>
    ⟨fun _ => ⟨(fun h => by cases h), (fun _ h => by cases h),
      (fun h => by simp [initCfg, mwAbdFromMaxReg, initMWAbdState, IsActiveMWPhase] at h)⟩,
     (fun h => by simp [initCfg, mwAbdFromMaxReg, initMWAbdState, IsActiveMWPhase] at h),
     fun _ _ => ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> simp [initCfg, mwAbdFromMaxReg, initMWAbdState] at h),
       (fun _ _ h => by simp [initCfg, mwAbdFromMaxReg, initMWAbdState] at h)⟩⟩⟩ hrun).2.2

private theorem mwAbdMeasure_lt_of_phaseRank_lt {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    (H : Finset (Fin (2 * f + 1))) {st₁ st₂ : MWAbdState k f M.LState}
    (hlt : mwAbdPhaseRank st₂.phase < mwAbdPhaseRank st₁.phase) :
    mwAbdMeasure H st₂ < mwAbdMeasure H st₁ := by
  unfold mwAbdMeasure
  have h1 : (H \ st₂.done).card ≤ 2 * f + 1 := by simpa [Fintype.card_fin] using Finset.card_le_univ (H \ st₂.done)
  have h2 : (H.filter (fun s => s ∉ st₂.done ∧ st₂.subEpoch s < st₂.epoch)).card ≤ 2 * f + 1 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (H.filter (fun s => s ∉ st₂.done ∧ st₂.subEpoch s < st₂.epoch))
  have hmul := Nat.mul_le_mul_right (4 * (2 * f + 1)) hlt; rw [Nat.succ_mul] at hmul; omega

private theorem mwAbdMeasure_le_and_drop {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    (H : Finset (Fin (2 * f + 1))) {st₁ st₂ : MWAbdState k f M.LState}
    (hph : st₂.phase = st₁.phase) (hep : st₂.epoch = st₁.epoch)
    (hdone : st₁.done ⊆ st₂.done) (hsub : ∀ s, st₁.subEpoch s ≤ st₂.subEpoch s) :
    mwAbdMeasure H st₂ ≤ mwAbdMeasure H st₁ ∧
    (∀ s ∈ H, s ∉ st₁.done → (s ∈ st₂.done ∨ (st₁.subEpoch s < st₁.epoch ∧ st₁.epoch ≤ st₂.subEpoch s)) →
      mwAbdMeasure H st₂ < mwAbdMeasure H st₁) := by
  have hsub1 : H \ st₂.done ⊆ H \ st₁.done := Finset.sdiff_subset_sdiff Finset.Subset.rfl hdone
  have hsub2 : H.filter (fun s => s ∉ st₂.done ∧ st₂.subEpoch s < st₂.epoch) ⊆
      H.filter (fun s => s ∉ st₁.done ∧ st₁.subEpoch s < st₁.epoch) := fun s hs => by
    rw [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, fun hd => hs.2.1 (hdone hd), lt_of_le_of_lt (hsub s) (hep ▸ hs.2.2)⟩
  have hc1 := Finset.card_le_card hsub1; have hc2 := Finset.card_le_card hsub2
  refine ⟨by unfold mwAbdMeasure; rw [hph]; omega, fun s hsH hnd hprog => ?_⟩; unfold mwAbdMeasure; rw [hph]
  rcases hprog with hmem | ⟨hlt, hge⟩
  · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub1, fun heq => by
      have hm := Finset.mem_sdiff.2 ⟨hsH, hnd⟩; rw [← heq] at hm; exact (Finset.mem_sdiff.1 hm).2 hmem⟩); omega
  · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub2, fun heq => by
      have hm : s ∈ H.filter (fun s => s ∉ st₁.done ∧ st₁.subEpoch s < st₁.epoch) := Finset.mem_filter.2 ⟨hsH, hnd, hlt⟩
      rw [← heq] at hm; have := (Finset.mem_filter.1 hm).2.2; rw [hep] at this; omega⟩); omega

private structure DichotomySpec {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (H : Finset (Fin (2 * f + 1))) (s₀ : Fin (2 * f + 1)) (cur' : ℕ)
    (st stMid st1 : MWAbdState k f M.LState) : Prop where
  eqSync : st1 = syncServer M f c s₀ stMid
  ph : st1.phase = st.phase
  ep : st1.epoch = st.epoch
  cur : st1.cursor = cur'
  doneSub : st.done ⊆ st1.done
  doneMem : ∀ s ∈ st1.done, s ∈ st.done ∨ s = s₀
  subEpLe : ∀ s, st.subEpoch s ≤ st1.subEpoch s
  measLe : mwAbdMeasure H st1 ≤ mwAbdMeasure H st
  noop : s₀ ∉ st.done → completeMSubOp M f c s₀ stMid = stMid → st1 = stMid
  drop : s₀ ∈ H → s₀ ∉ st.done → completeMSubOp M f c s₀ stMid ≠ stMid → mwAbdMeasure H st1 < mwAbdMeasure H st

private theorem completeMSubOp_active_facts {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ} {c : Client k}
    {s₀ : Fin (2 * f + 1)} {st stMid : MWAbdState k f M.LState}
    (hset : IsSettledClient M f c st) (hact : IsActiveMWPhase st.phase)
    (hstMid : stMid.phase = st.phase ∧ stMid.epoch = st.epoch ∧ stMid.done = st.done ∧
      stMid.subActive = st.subActive ∧ stMid.subEpoch = st.subEpoch)
    (hne : completeMSubOp M f c s₀ stMid ≠ stMid) :
    (stMid.subEpoch s₀ ≠ stMid.epoch →
      (completeMSubOp M f c s₀ stMid).subActive s₀ = none ∧ (completeMSubOp M f c s₀ stMid).done = st.done) ∧
    (st.subEpoch s₀ = st.epoch → s₀ ∈ (completeMSubOp M f c s₀ stMid).done) := by
  have hmatch := hset.hmatch s₀; rcases hstMid with ⟨hphM, hepM, hdnM, hsaM, hseM⟩
  dsimp only [completeMSubOp] at hne ⊢
  cases hact0 : stMid.subActive s₀ with
  | none => exact False.elim (hne (by simp [hact0]))
  | some ao => cases ao with
    | read => cases hna0 : M.alg.nextAction c (stMid.subState s₀) with
      | idle | trigger _ _ _ | returnWrite _ => exact False.elim (hne (by simp [hact0, hna0]))
      | returnRead _ _ =>
        cases hph : st.phase <;> try (rw [hph] at hact; cases hact)
        · exact ⟨fun hn => by simp [hphM, hph, hn, hdnM], fun he => by simp [hphM, hph, hseM, hepM, he]⟩
        · exact ⟨fun hn => by simp [hphM, hph, hn, hdnM], fun he => by simp [hphM, hph, hseM, hepM, he]⟩
        · refine ⟨fun hn => by simp [hphM, hph, hdnM], fun he => False.elim ?_⟩
          rcases (hmatch he).2 _ _ hph with ⟨_, h⟩ | h <;> (rw [← hsaM, hact0] at h; cases h)
    | write _ => cases hna0 : M.alg.nextAction c (stMid.subState s₀) with
      | idle | trigger _ _ _ | returnRead _ _ => exact False.elim (hne (by simp [hact0, hna0]))
      | returnWrite _ => cases hc : c with
        | reader _ => exact False.elim (hne (by rw [hact0, hna0, hc]))
        | writer _ =>
          cases hph : st.phase <;> try (rw [hph] at hact; cases hact)
          · refine ⟨fun hn => by simp [hphM, hph, hdnM], fun he => False.elim ?_⟩
            rcases (hmatch he).1 (Or.inl hph) with h | h <;> (rw [← hsaM, hact0] at h; cases h)
          · refine ⟨fun hn => by simp [hphM, hph, hdnM], fun he => False.elim ?_⟩
            rcases (hmatch he).1 (Or.inr ⟨_, hph⟩) with h | h <;> (rw [← hsaM, hact0] at h; cases h)
          · exact ⟨fun hn => by simp [hphM, hph, hn, hdnM], fun he => by simp [hphM, hph, hseM, hepM, he]⟩

/-- One-server `syncAndAdvance` dichotomy from a settled active state. -/
private theorem syncAndAdvance_oneServer_dichotomy {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (H : Finset (Fin (2 * f + 1))) (s₀ : Fin (2 * f + 1)) (st : MWAbdState k f M.LState)
    (subSt' : M.LState) (cur' : ℕ)
    (hset : IsSettledClient M f c st) (hact : IsActiveMWPhase st.phase)
    (hwr : ∀ raw v, st.phase = .writeWrite raw v → ∃ i, c = .writer i)
    (hidle : ∀ s, st.subActive s = none → M.alg.nextAction c (st.subState s) = .idle)
    (hidleS0 : st.subActive s₀ = none → M.alg.nextAction c subSt' = .idle)
    (hep : ∀ s, st.subEpoch s ≤ st.epoch) :
    let stMid : MWAbdState k f M.LState :=
      { st with subState := Function.update st.subState s₀ subSt', cursor := cur' }
    let st1 := syncAndAdvance M f c stMid
    mwAbdPhaseRank st1.phase < mwAbdPhaseRank st.phase ∨
    DichotomySpec M f c H s₀ cur' st stMid st1 := by
  intro stMid st1
  have hiMid : ∀ s, stMid.subActive s = none → M.alg.nextAction c (stMid.subState s) = .idle := fun s hn => by
    dsimp only [stMid] at hn ⊢; by_cases h : s = s₀
    · subst h; simp [hidleS0 hn]
    · rw [Function.update_of_ne h]; exact hidle s hn
  have hothMid : ∀ s, s ≠ s₀ → ServerSettled M f c stMid s := fun s hne =>
    ⟨by simp [stMid, Function.update_of_ne hne]; exact (hset.hserver s).1,
     by simp [stMid, Function.update_of_ne hne]; exact (hset.hserver s).2.1, (hset.hserver s).2.2⟩
  have hall1 := syncAllServers_from_oneServer M f c s₀ stMid hwr hothMid hiMid hset.hmatch hep
  have hss1 := syncServer_settled M f c s₀ stMid hiMid hset.hmatch hep
  by_cases hq1 : f + 1 ≤ (syncServer M f c s₀ stMid).done.card
  · left
    have hcq1 : mwAbdPhaseRank (checkQuorum M f (syncServer M f c s₀ stMid)).phase < mwAbdPhaseRank st.phase := by
      unfold checkQuorum; simp only [hq1, ↓reduceIte, hss1.ph]
      cases hph : st.phase <;> simp [IsActiveMWPhase, mwAbdPhaseRank, hph] at hact ⊢
    have h2 := checkQuorum_settled M f c _ hss1.idle hss1.matchEp hss1.epLe
    have h3 := syncAllServers_settled M f c _ h2.idle h2.matchEp h2.epLe
    have h4 := checkQuorum_settled M f c _ h3.idle h3.matchEp h3.epLe
    have hle4 : mwAbdPhaseRank st1.phase ≤
        mwAbdPhaseRank (checkQuorum M f (syncServer M f c s₀ stMid)).phase := by
      dsimp only [st1, syncAndAdvance]; rw [hall1]; rcases h4.rankLe with hEq | hLt
      · rw [hEq, h3.ph]
      · rw [h3.ph] at hLt; exact le_of_lt hLt
    omega
  · right
    have hcq1 : checkQuorum M f (syncAllServers M f c stMid) = syncServer M f c s₀ stMid := by
      rw [hall1]; unfold checkQuorum; simp only [hq1, ↓reduceIte]
    have hwr1 : ∀ raw v, (syncServer M f c s₀ stMid).phase = .writeWrite raw v → ∃ i, c = .writer i :=
      fun raw v hp => hwr raw v (by rw [← hss1.ph, hp])
    have hall2 : syncAllServers M f c (syncServer M f c s₀ stMid) = syncServer M f c s₀ stMid := by
      rw [syncAllServers_from_oneServer M f c s₀ _ hwr1 (fun s hne => (hss1.other s hne).2.2.2 (hothMid s hne))
        hss1.idle hss1.matchEp hss1.epLe, syncServer_eq_self_of_settled hss1.settled hwr1]
    have hst1Eq : st1 = syncServer M f c s₀ stMid := by
      dsimp only [st1, syncAndAdvance]; rw [hcq1, hall2]; unfold checkQuorum; simp only [hq1, ↓reduceIte]
    have hf1 := completeMSubOp_spec M f c s₀ stMid hiMid hset.hmatch
    have hf2 := invokeMSubOp_spec M f c s₀ (completeMSubOp M f c s₀ stMid) hf1.idle hf1.matchEp
    have hf3 := completeMSubOp_spec M f c s₀ (invokeMSubOp M f c s₀ (completeMSubOp M f c s₀ stMid))
      hf2.idle hf2.matchEp
    have hsubEpGe : ∀ s, st.subEpoch s ≤ st1.subEpoch s := fun s => by
      rw [hst1Eq]; by_cases h : s = s₀
      · subst h; dsimp only [syncServer]; rw [hf3.subEp]; rcases hf2.subEpMono s with hle | hgt
        · rw [hf1.subEp] at hle; exact hle
        · rw [hf1.subEp, hf1.ep] at hgt; dsimp only [stMid] at hgt; have := hep s; omega
      · rw [(hss1.other s h).2.2.1]
    have hmeas := mwAbdMeasure_le_and_drop H (st₁ := st) (st₂ := st1) (by rw [hst1Eq, hss1.ph])
      (by rw [hst1Eq, hss1.ep]) (by rw [hst1Eq]; exact hss1.doneSub) hsubEpGe
    refine ⟨hst1Eq, by rw [hst1Eq, hss1.ph], by rw [hst1Eq, hss1.ep], by rw [hst1Eq, hss1.cur],
      by rw [hst1Eq]; exact hss1.doneSub, by rw [hst1Eq]; exact hss1.doneMem, hsubEpGe, hmeas.1, ?_, ?_⟩
    · intro hnd hcmId; have hinvId : invokeMSubOp M f c s₀ stMid = stMid := by
        unfold invokeMSubOp; simp [stMid, (hset.hserver s₀).2.2 hact hwr hnd]
      rw [hst1Eq]; unfold syncServer; rw [hcmId, hinvId, hcmId]
    · intro hsH hnd hcmNe; apply hmeas.2 s₀ hsH hnd
      have hfacts := completeMSubOp_active_facts (s₀ := s₀) (stMid := stMid) hset hact ⟨rfl, rfl, rfl, rfl, rfl⟩ hcmNe
      rcases Nat.lt_or_eq_of_le (hep s₀) with hltE | heqE
      · right; refine ⟨hltE, ?_⟩; let stC1 := completeMSubOp M f c s₀ stMid
        have hc1_none := hfacts.1 (by dsimp only [stMid]; omega)
        have hid1 : M.alg.nextAction c (stC1.subState s₀) = .idle := hf1.idle s₀ hc1_none.1
        have hndC1 : s₀ ∉ stC1.done := by rw [hc1_none.2]; exact hnd
        have hc1_sub : stC1.subActive s₀ = none := hc1_none.1
        rw [hst1Eq]; dsimp only [syncServer]; rw [hf3.subEp]
        change st.epoch ≤ (invokeMSubOp M f c s₀ stC1).subEpoch s₀
        unfold invokeMSubOp; simp only [hc1_sub, hndC1, not_false_eq_true, and_self, ↓reduceIte]; rw [hid1]
        cases hph : stC1.phase with
        | idle | readyRead _ | readyWrite => rw [hf1.ph] at hph; rw [hph] at hact; cases hact
        | readPhase | writeRead _ =>
          simp only [Function.update_self]; exact le_of_eq (show st.epoch = stC1.epoch from hf1.ep.symm)
        | writeWrite raw v =>
          obtain ⟨i, rfl⟩ := hwr raw v (by rw [← hf1.ph, hph])
          simp only [Function.update_self]; exact le_of_eq (show st.epoch = stC1.epoch from hf1.ep.symm)
      · left; rw [hst1Eq]; exact hf3.doneSub (by rw [hf2.done]; exact hfacts.2 heqE)

private theorem forall₂_pending_match_ops_right {k ℓ f : ℕ} {RegVal : Type}
    {s : Fin (2 * f + 1)} {gs : List (PendingOp k (Fin (2 * f + 1) × Fin ℓ) RegVal)}
    {ms : List (PendingOp k (Fin ℓ) RegVal)} (hfa : List.Forall₂ (PendingMatch s) gs ms)
    (hndG : (gs.map PendingOp.id).Nodup) (hndM : (ms.map PendingOp.id).Nodup)
    {pM : PendingOp k (Fin ℓ) RegVal} (hpM : pM ∈ ms) :
    ∃ pG ∈ gs, PendingMatch s pG pM ∧
      (∀ out, List.Forall₂ (PendingMatch s) (setPendingLin pG.id out gs) (setPendingLin pM.id out ms)) ∧
      List.Forall₂ (PendingMatch s) (erasePending pG.id gs) (erasePending pM.id ms) := by
  induction hfa with
  | nil => cases hpM
  | cons hr hrest ih =>
    rename_i x y xs ys; simp only [List.map_cons, List.nodup_cons, List.mem_map] at hndG hndM
    rcases List.mem_cons.1 hpM with rfl | hpM'
    · exact ⟨x, List.mem_cons_self, hr, fun out => by
        simp only [setPendingLin, ↓reduceIte]; exact List.Forall₂.cons ⟨hr.1, hr.2.1, hr.2.2.1, rfl⟩ hrest,
        by simp only [erasePending, ↓reduceIte]; exact hrest⟩
    · obtain ⟨pG, hpG, hpm, hset, her⟩ := ih hndG.2 hndM.2 hpM'
      have hneG : x.id ≠ pG.id := fun h => hndG.1 ⟨pG, hpG, h.symm⟩
      have hneM : y.id ≠ pM.id := fun h => hndM.1 ⟨pM, hpM', h.symm⟩
      exact ⟨pG, List.mem_cons_of_mem _ hpG, hpm,
        fun out => by simp only [setPendingLin, hneG, hneM, ↓reduceIte]; exact List.Forall₂.cons hr (hset out),
        by simp only [erasePending, hneG, hneM, ↓reduceIte]; exact List.Forall₂.cons hr her⟩

private theorem mwAbdSim_cast_log {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg : Cfg (mwAbdFromMaxReg M f)} {log₁ log₂ : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log₁.writes.length → ℕ}
    (hlog : log₁ = log₂) (hsim : MWAbdSim M f cfg log₁ mtr mcfg wTs) :
    ∃ wTs₂, MWAbdSim M f cfg log₂ mtr mcfg wTs₂ := by subst hlog; exact ⟨wTs, hsim⟩

private theorem mwAbd_writer_of_writeWrite {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {cfg : Cfg (mwAbdFromMaxReg M f)} {log : HLLog k (Fin (k + 1))}
    {mtr : Fin (2 * f + 1) → List (StepAct k Unit ℕ)} {mcfg : Fin (2 * f + 1) → Cfg M.alg}
    {wTs : Fin log.writes.length → ℕ} {c : Client k} (hsim : MWAbdSim M f cfg log mtr mcfg wTs) :
    ∀ raw v, (cfg.clientState c).phase = .writeWrite raw v → ∃ i, c = .writer i := fun raw v hp => by
  have hactW := (hsim.hc.hphaseAct c).2.2.2.1 raw v hp
  cases hc : c with
  | writer i => exact ⟨i, rfl⟩
  | reader r => exact False.elim (hsim.hwf.hreaderNoWrite r v (hc ▸ hactW))

private theorem mod_add_cycDist (n cur s : ℕ) (hs : s < n) : (cur + cycDist n cur s) % n = s := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hs; unfold cycDist
  have h1 := Nat.mod_lt cur hn; have h3 := Nat.div_add_mod cur n
  have hmul : n * (cur / n + 1) = n * (cur / n) + n := by ring
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show cur + (s + n - cur % n) = n * (cur / n + 1) + s by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

private abbrev MWAbdWFGoal {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) (c : Client k)
    (cfg : Cfg (mwAbdFromMaxReg M f)) : Prop :=
  ∃ (bs : List (SoloBlock k (Fin (2 * f + 1)) (Fin (k + 1)) c))
    (cfgF : Cfg (mwAbdFromMaxReg M f)),
    execTrace (mwAbdFromMaxReg M f) cfg (soloBlocksToTrace bs) = some cfgF ∧
    cfgF.activeOp c = none

private abbrev MWAbdWFStep {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ)
    (H : Finset (Fin (2 * f + 1))) (c : Client k) (N : ℕ) : Prop :=
  ∀ m < N, ∀ tr cfg mtr mcfg wTs,
    ValidRun (mwAbdFromMaxReg M f) tr cfg →
    MWAbdSim M f cfg (extractHLLog (mwAbdFromMaxReg M f) tr) mtr mcfg wTs →
    IsSettledClient M f c (cfg.clientState c) →
    Finset.univ \ cfg.crashedServers = H →
    PendingOpsUnlin cfg → c ∉ cfg.crashedClients → cfg.activeOp c ≠ none →
    mwAbdMeasure H (cfg.clientState c) ≤ m → MWAbdWFGoal M f c cfg

private theorem mwAbd_waitFree_drop {k ℓ : ℕ} {M : MaxRegImpl k ℓ} {f : ℕ}
    {H : Finset (Fin (2 * f + 1))} {c : Client k} {N : ℕ}
    (ihN : MWAbdWFStep M f H c N) {trN cfgN}
    {b : SoloBlock k (Fin (2 * f + 1)) (Fin (k + 1)) c}
    {cfg : Cfg (mwAbdFromMaxReg M f)}
    (hb : execTrace (mwAbdFromMaxReg M f) cfg b.toActs = some cfgN)
    (hrun : ValidRun (mwAbdFromMaxReg M f) trN cfgN)
    (hH : Finset.univ \ cfgN.crashedServers = H)
    (hunlin : PendingOpsUnlin cfgN) (hnc : c ∉ cfgN.crashedClients) (hact : cfgN.activeOp c ≠ none)
    (hlt : mwAbdMeasure H (cfgN.clientState c) < N) : MWAbdWFGoal M f c cfg := by
  obtain ⟨mtrN, mcfgN, wTsN, hsimN⟩ := validRun_mwAbdSim hrun
  obtain ⟨bsTail, cfgEnd, htail, hdoneEnd⟩ :=
    ihN _ hlt _ cfgN mtrN mcfgN wTsN hrun hsimN (validRun_mwAbdSettled hrun c) hH hunlin hnc hact
      (le_refl _)
  exact ⟨b :: bsTail, cfgEnd,
    by simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, execTrace_append, hb]
       exact htail, hdoneEnd⟩

private theorem mwAbd_waitFree_trigger {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ)
    (H : Finset (Fin (2 * f + 1))) (c : Client k) (N : ℕ) (sStar : Fin (2 * f + 1))
    (hsH : sStar ∈ H) (mcfgEnd : Cfg M.alg)
    (ihN : MWAbdWFStep M f H c N) (bsRest : List (SoloBlock k Unit ℕ c))
    (ihBs : ∀ tr1 cfg1 mtr1 mcfg1 wTs1, ValidRun (mwAbdFromMaxReg M f) tr1 cfg1 →
      MWAbdSim M f cfg1 (extractHLLog (mwAbdFromMaxReg M f) tr1) mtr1 mcfg1 wTs1 →
      IsSettledClient M f c (cfg1.clientState c) → Finset.univ \ cfg1.crashedServers = H →
      PendingOpsUnlin cfg1 → c ∉ cfg1.crashedClients → cfg1.activeOp c ≠ none →
      IsActiveMWPhase (cfg1.clientState c).phase → sStar ∉ (cfg1.clientState c).done →
      mwAbdMeasure H (cfg1.clientState c) ≤ N →
      execTrace M.alg (mcfg1 sStar) (soloBlocksToTrace bsRest) = some mcfgEnd → MWAbdWFGoal M f c cfg1) :
    ∀ (d : ℕ) tr2 cfg2 mtr2 mcfg2 wTs2, ValidRun (mwAbdFromMaxReg M f) tr2 cfg2 →
      MWAbdSim M f cfg2 (extractHLLog (mwAbdFromMaxReg M f) tr2) mtr2 mcfg2 wTs2 →
      IsSettledClient M f c (cfg2.clientState c) → Finset.univ \ cfg2.crashedServers = H →
      PendingOpsUnlin cfg2 → c ∉ cfg2.crashedClients → cfg2.activeOp c ≠ none →
      IsActiveMWPhase (cfg2.clientState c).phase → sStar ∉ (cfg2.clientState c).done →
      mwAbdMeasure H (cfg2.clientState c) ≤ N →
      execTrace M.alg (mcfg2 sStar) (soloBlocksToTrace (.trigger :: bsRest)) = some mcfgEnd →
      cycDist (2 * f + 1) (cfg2.clientState c).cursor sStar.val ≤ d → MWAbdWFGoal M f c cfg2 := by
  let A := mwAbdFromMaxReg M f
  intro d; induction d using Nat.strong_induction_on with
  | h d ihD =>
    intro tr2 cfg2 mtr2 mcfg2 wTs2 hrun2 hsim2 hset2 hH2 hunlin2 hnc2 hact2 hactPh2 hnd2 hmeas2
      hexM2 hdLe
    simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs, List.singleton_append,
      execTrace] at hexM2
    cases htrM : stepCfg M.alg (mcfg2 sStar) (.trigger c) <;> simp [htrM] at hexM2; rename_i mNext
    have htrM' := htrM; simp only [stepCfg] at htrM'; split_ifs at htrM'
    cases hnaStar : M.alg.nextAction c ((mcfg2 sStar).clientState c) <;> simp [hnaStar] at htrM'
    rename_i rStar opStar subStStar
    have hnaStarG : M.alg.nextAction c ((cfg2.clientState c).subState sStar) =
        .trigger rStar opStar subStStar := by rw [hsim2.hc.hstate c sStar]; exact hnaStar
    let st2 := cfg2.clientState c
    have hdistStarLt : cycDist (2 * f + 1) st2.cursor sStar.val < 2 * f + 1 := Nat.mod_lt _ (by omega)
    have hmodStar : (st2.cursor + cycDist (2 * f + 1) st2.cursor sStar.val) % (2 * f + 1) =
        sStar.val := mod_add_cycDist (2 * f + 1) st2.cursor sStar.val sStar.isLt
    cases hft : findTriggerServerAux M f c st2 st2.cursor (2 * f + 1) with
    | none =>
      have hno := (findTriggerServerAux_spec M f c st2 (2 * f + 1) st2.cursor).2 hft
        (cycDist (2 * f + 1) st2.cursor sStar.val) hdistStarLt rStar opStar subStStar
      rw [show (⟨(st2.cursor + cycDist (2 * f + 1) st2.cursor sStar.val) % (2 * f + 1),
        Nat.mod_lt _ (by omega)⟩ : Fin (2 * f + 1)) = sStar from Fin.ext hmodStar] at hno
      exact False.elim (hno hnaStarG)
    | some q =>
      rcases q with ⟨s₁, r₁, op₁, subSt₁⟩
      obtain ⟨hna1G, d₁, _, hs₁Val, hmin1⟩ :=
        (findTriggerServerAux_spec M f c st2 (2 * f + 1) st2.cursor).1 s₁ r₁ op₁ subSt₁ hft
      let stMid : MWAbdState k f M.LState :=
        { st2 with subState := Function.update st2.subState s₁ subSt₁, cursor := (s₁.val + 1) % (2 * f + 1) }
      have hnaG : A.nextAction c st2 = .trigger (s₁, r₁) op₁ (syncAndAdvance M f c stMid) := by
        simp only [A, mwAbdFromMaxReg]; cases hph2 : st2.phase with
        | idle | readyRead _ | readyWrite => rw [hph2] at hactPh2; cases hactPh2
        | readPhase | writeRead _ | writeWrite _ _ => simp [hph2, hft, stMid]
      let cfgMid : Cfg A := { cfg2 with
        clientState := Function.update cfg2.clientState c stMid,
        nextSeq := Function.update cfg2.nextSeq c (cfg2.nextSeq c + 1),
        pending := cfg2.pending ++ [⟨(c, cfg2.nextSeq c), (s₁, r₁), op₁, none⟩] }
      let cfgNext : Cfg A :=
        { cfgMid with clientState := Function.update cfg2.clientState c (syncAndAdvance M f c stMid) }
      have hstepG : stepCfg A cfg2 (.trigger c) = some cfgNext := by
        simp [stepCfg, hnc2, show cfg2.clientState c = st2 from rfl, hnaG, cfgNext, cfgMid]
      have hrunNext : ValidRun A (tr2 ++ [.trigger c]) cfgNext := by
        unfold ValidRun; rw [execTrace_append, hrun2]; simp [execTrace, hstepG]
      have hunlinNext := pendingOpsUnlin_trigger hunlin2 hstepG
      have hsubSome1 : st2.subActive s₁ ≠ none := fun hn => by rw [hsim2.hc.hsubIdle c s₁ hn] at hna1G; cases hna1G
      have hdich := syncAndAdvance_oneServer_dichotomy M f c H s₁ st2 subSt₁
        ((s₁.val + 1) % (2 * f + 1)) hset2 hactPh2 (mwAbd_writer_of_writeWrite hsim2)
        (hsim2.hc.hsubIdle c) (fun hn => False.elim (hsubSome1 hn)) (hsim2.hc.hsubEpochLe c)
      let mcfgS1' : Cfg M.alg := { mcfg2 s₁ with
        clientState := Function.update (mcfg2 s₁).clientState c subSt₁,
        nextSeq := Function.update (mcfg2 s₁).nextSeq c ((mcfg2 s₁).nextSeq c + 1),
        pending := (mcfg2 s₁).pending ++ [⟨(c, (mcfg2 s₁).nextSeq c), r₁, op₁, none⟩] }
      have hstepM1 : stepCfg M.alg (mcfg2 s₁) (.trigger c) = some mcfgS1' := by
        simp [stepCfg, hsim2.hc.hcrashedC s₁, hnc2, ← hsim2.hc.hstate c s₁, st2, hna1G, mcfgS1']
      have hsnocG := extractHLLog_snoc A hrun2 hstepG
      have hmid := mwAbdSim_trigger_mid hsim2 hnc2 hna1G hstepG hstepM1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hpairT : execTrace A cfg2 (SoloBlock.trigger (S := Fin (2 * f + 1))
          (Val := Fin (k + 1)) (c := c)).toActs = some cfgNext := by simp [SoloBlock.toActs, execTrace, hstepG]
      by_cases hsEq : s₁ = sStar
      · subst hsEq
        have hEqStar : r₁ = rStar ∧ op₁ = opStar ∧ subSt₁ = subStStar := by
          rw [hnaStarG] at hna1G; cases hna1G; exact ⟨rfl, rfl, rfl⟩
        have hmNextEq : mcfgS1' = mNext := by
          rw [← htrM']; dsimp only [mcfgS1']; rw [hEqStar.1, hEqStar.2.1, hEqStar.2.2]
        have hdropS : mwAbdMeasure H (cfgNext.clientState c) < mwAbdMeasure H st2 → MWAbdWFGoal M f c cfg2 := fun hlt =>
          mwAbd_waitFree_drop ihN hpairT hrunNext hH2 hunlinNext hnc2 hact2 (lt_of_lt_of_le hlt hmeas2)
        by_cases hcmEq : completeMSubOp M f c s₁ stMid = stMid
        · rcases hdich with hrankLt | ⟨_, _, _, _, _, _, _, _, hidMid, _⟩
          · exact hdropS (by
              dsimp only [cfgNext]; rw [Function.update_self]; exact mwAbdMeasure_lt_of_phaseRank_lt H hrankLt)
          · have hsyncId : syncAndAdvance M f c stMid = stMid := hidMid hnd2 hcmEq
            have hcfgNextEq : cfgNext = cfgMid := by dsimp only [cfgNext, cfgMid]; rw [hsyncId]
            rw [hcfgNextEq] at hrunNext hunlinNext; obtain ⟨wTsMid, hmidE⟩ := mwAbdSim_cast_log hsnocG.symm hmid
            obtain ⟨bsTail, cfgEnd, htail, hdoneEnd⟩ := ihBs _ cfgMid _ _ wTsMid hrunNext hmidE
              (validRun_mwAbdSettled hrunNext c) hH2 hunlinNext hnc2 hact2
              (by simpa [cfgMid, stMid, st2] using hactPh2) (by simpa [cfgMid, stMid, st2] using hnd2)
              (by dsimp only [cfgMid]; rw [Function.update_self]; exact hmeas2)
              (by simp only [Function.update_self, hmNextEq]; exact hexM2)
            refine ⟨.trigger :: bsTail, cfgEnd, ?_, hdoneEnd⟩
            dsimp only [A] at hpairT; simp only [soloBlocksToTrace, List.map_cons,
              List.flatten_cons, execTrace_append, hpairT]; rw [hcfgNextEq]; exact htail
        · rcases hdich with hrankLt | ⟨_, _, _, _, _, _, _, _, _, hdrop⟩
          · exact hdropS (by
              dsimp only [cfgNext]; rw [Function.update_self]; exact mwAbdMeasure_lt_of_phaseRank_lt H hrankLt)
          · exact hdropS (by dsimp only [cfgNext]; rw [Function.update_self]; exact hdrop hsH hnd2 hcmEq)
      · rcases hdich with hrankLt | ⟨hsyncS1, hphN, _, hcurN, _, hdoneMem, _, hmeasLe, _, _⟩
        · exact mwAbd_waitFree_drop ihN hpairT hrunNext hH2 hunlinNext hnc2 hact2
            (by dsimp only [cfgNext]; rw [Function.update_self]
                exact lt_of_lt_of_le (mwAbdMeasure_lt_of_phaseRank_lt H hrankLt) hmeas2)
        · obtain ⟨mtrN, mcfgN, hsimN', hkeepN⟩ := mwAbdSim_syncServer hmid c hnc2 s₁
          have hcfgEqN : cfgNext = { cfgMid with
              clientState := Function.update cfgMid.clientState c
                (syncServer M f c s₁ (cfgMid.clientState c)) } := by
            dsimp only [cfgNext, cfgMid]; congr 1; funext x
            by_cases hx : x = c <;> simp [hx, Function.update]; exact hsyncS1
          obtain ⟨wTsN, hsimN⟩ := mwAbdSim_cast_log hsnocG.symm (hcfgEqN.symm ▸ hsimN')
          have hmStarEq : mcfgN sStar = mcfg2 sStar := by
            rw [(hkeepN sStar (Ne.symm hsEq)).2, Function.update_of_ne (Ne.symm hsEq)]
          have hd1LtStar : d₁ < cycDist (2 * f + 1) st2.cursor sStar.val := by
            by_contra hge; rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
            · exact hsEq (Fin.ext (by rw [hs₁Val, ← heq, hmodStar]))
            · exact hmin1 (cycDist (2 * f + 1) st2.cursor sStar.val) hlt rStar opStar subStStar
                (by rw [show (⟨(st2.cursor + cycDist (2 * f + 1) st2.cursor sStar.val) % (2 * f + 1),
                      Nat.mod_lt _ (by omega)⟩ : Fin (2 * f + 1)) = sStar from Fin.ext hmodStar]; exact hnaStarG)
          have hdropD : cycDist (2 * f + 1) (cfgNext.clientState c).cursor sStar.val < d := by
            have hcd := cycDist_drop_of_lt (cur := st2.cursor) (by omega : 0 < 2 * f + 1) hd1LtStar hdistStarLt
            rw [hmodStar] at hcd
            have hcurEq : (cfgNext.clientState c).cursor = ((st2.cursor + d₁) % (2 * f + 1) + 1) % (2 * f + 1) := by
              dsimp only [cfgNext]; rw [Function.update_self, hcurN, hs₁Val]
            rw [hcurEq]; exact lt_of_lt_of_le hcd hdLe
          obtain ⟨bsTail, cfgEnd, htail, hdoneEnd⟩ := ihD _ hdropD _ cfgNext mtrN mcfgN wTsN hrunNext hsimN
            (validRun_mwAbdSettled hrunNext c) hH2 hunlinNext hnc2 hact2
            (by dsimp only [cfgNext]; rw [Function.update_self, hphN]; exact hactPh2)
            (by dsimp only [cfgNext]; rw [Function.update_self]
                intro hm; rcases hdoneMem sStar hm with h | h; exact hnd2 h; exact hsEq h.symm)
            (by dsimp only [cfgNext]; rw [Function.update_self]; exact le_trans hmeasLe hmeas2)
            (by simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
                  List.singleton_append, execTrace, hmStarEq, htrM]; exact hexM2) (le_refl _)
          refine ⟨.trigger :: bsTail, cfgEnd, ?_, hdoneEnd⟩
          dsimp only [A] at hpairT; simp only [soloBlocksToTrace, List.map_cons,
            List.flatten_cons, execTrace_append, hpairT]; exact htail

private theorem mwAbd_waitFree_inner {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ)
    (H : Finset (Fin (2 * f + 1))) (c : Client k) (N : ℕ) (sStar : Fin (2 * f + 1))
    (hsH : sStar ∈ H) (mcfgEnd : Cfg M.alg) (hdoneM : mcfgEnd.activeOp c = none)
    (ihN : MWAbdWFStep M f H c N) :
    ∀ (bs : List (SoloBlock k Unit ℕ c)) tr1 cfg1 mtr1 mcfg1 wTs1,
      ValidRun (mwAbdFromMaxReg M f) tr1 cfg1 →
      MWAbdSim M f cfg1 (extractHLLog (mwAbdFromMaxReg M f) tr1) mtr1 mcfg1 wTs1 →
      IsSettledClient M f c (cfg1.clientState c) → Finset.univ \ cfg1.crashedServers = H →
      PendingOpsUnlin cfg1 → c ∉ cfg1.crashedClients → cfg1.activeOp c ≠ none →
      IsActiveMWPhase (cfg1.clientState c).phase → sStar ∉ (cfg1.clientState c).done →
      mwAbdMeasure H (cfg1.clientState c) ≤ N →
      execTrace M.alg (mcfg1 sStar) (soloBlocksToTrace bs) = some mcfgEnd →
      MWAbdWFGoal M f c cfg1 := by
  let A := mwAbdFromMaxReg M f
  intro bs; induction bs with
  | nil =>
    intro tr1 cfg1 mtr1 mcfg1 wTs1 _ hsim1 hset1 _ _ _ _ hactPh1 hnd1 _ hexM
    simp only [soloBlocksToTrace, List.map_nil, List.flatten_nil, execTrace, Option.some.injEq] at hexM
    have hne := (hset1.hserver sStar).2.2 hactPh1 (mwAbd_writer_of_writeWrite hsim1) hnd1
    rw [hsim1.hc.hsubAct c sStar, hexM, hdoneM] at hne; exact False.elim (hne rfl)
  | cons b0 bsRest ihBs =>
    intro tr1 cfg1 mtr1 mcfg1 wTs1 hrun1 hsim1 hset1 hH1 hunlin1 hnc1 hact1 hactPh1 hnd1 hmeas1 hexM
    cases b0 with
    | returnRead =>
      simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
        List.singleton_append, execTrace] at hexM
      cases hsM : stepCfg M.alg (mcfg1 sStar) (.returnRead c) <;> simp [hsM] at hexM
      simp only [stepCfg] at hsM; split_ifs at hsM
      cases hopM : (mcfg1 sStar).activeOp c with
      | none => simp [hopM] at hsM
      | some ao => cases ao with
        | write _ => simp [hopM] at hsM
        | read =>
          cases hnaM : M.alg.nextAction c ((mcfg1 sStar).clientState c) <;> simp [hopM, hnaM] at hsM
          rw [← hsim1.hc.hsubAct c sStar] at hopM; rw [← hsim1.hc.hstate c sStar] at hnaM
          exact False.elim ((hset1.hserver sStar).1 hopM _ _ hnaM)
    | returnWrite i hci =>
      simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs,
        List.singleton_append, execTrace] at hexM
      cases hsM : stepCfg M.alg (mcfg1 sStar) (.returnWrite i) <;> simp [hsM] at hexM
      simp only [stepCfg] at hsM; split_ifs at hsM
      cases hopM : (mcfg1 sStar).activeOp (.writer i) with
      | none => simp [hopM] at hsM
      | some ao => cases ao with
        | read => simp [hopM] at hsM
        | write _ =>
          cases hnaM : M.alg.nextAction (.writer i) ((mcfg1 sStar).clientState (.writer i)) <;> simp [hopM, hnaM] at hsM
          rw [← hci, ← hsim1.hc.hsubAct c sStar] at hopM; rw [← hci, ← hsim1.hc.hstate c sStar] at hnaM
          exact False.elim ((hset1.hserver sStar).2.1 _ hopM i hci _ hnaM)
    | completeOp seq =>
      simp only [soloBlocksToTrace, List.map_cons, List.flatten_cons, SoloBlock.toActs, List.cons_append,
        List.nil_append, execTrace] at hexM
      cases hlinM : stepCfg M.alg (mcfg1 sStar) (.linOp (c, seq)) <;> simp [hlinM] at hexM; rename_i mMid
      cases hresM : stepCfg M.alg mMid (.respond (c, seq)) <;> simp [hresM] at hexM; rename_i mNext
      have hlinM' := hlinM; simp only [stepCfg] at hlinM'
      cases hfM : (mcfg1 sStar).pending.find? (fun p => decide (p.id = (c, seq))) with
      | none => simp [hfM] at hlinM'
      | some pM =>
        simp only [hfM] at hlinM'; split_ifs at hlinM' with hcM; simp only [Option.some.injEq] at hlinM'
        have hpMMem := List.mem_of_find?_eq_some hfM
        have hpMId : pM.id = (c, seq) := by simpa using List.find?_some hfM
        have hndG1 : ((cfg1.pending.filter (fun p => decide (p.reg.1 = sStar))).map PendingOp.id).Nodup :=
          (hsim1.hc.hcfgPwf.1).sublist (List.Sublist.map _ List.filter_sublist)
        have hpwfS := validRun_pendingWellFormed (hsim1.hc.hmValid sStar)
        obtain ⟨pG, hpGFilt, hpm, hsetRel, heraseRel⟩ :=
          forall₂_pending_match_ops_right (hsim1.hc.hpending sStar) hndG1 hpwfS.1 hpMMem
        have hpGMem := (List.mem_filter.1 hpGFilt).1; have hpGC : pG.id.1 = c := by rw [hpm.1, hpMId]
        have hpGS : pG.reg.1 = sStar := by simpa using (List.mem_filter.1 hpGFilt).2
        have hfG := find?_pending_eq_some_of_mem hsim1.hc.hcfgPwf.1 hpGMem
        have hsNotCr1 : A.δ pG.reg ∉ cfg1.crashedServers := by
          show pG.reg.1 ∉ cfg1.crashedServers; exact (Finset.mem_sdiff.1 (hH1 ▸ hpGS ▸ hsH)).2
        let resG := baseAtomicStep (cfg1.mem pG.reg) pG.op
        let cfgLin : Cfg A :=
          { cfg1 with mem := Function.update cfg1.mem pG.reg resG.1,
                      pending := setPendingLin pG.id resG.2 cfg1.pending }
        have hstepLinG : stepCfg A cfg1 (.linOp pG.id) = some cfgLin := by
          simp [stepCfg, hfG, hpm.2.2.2, hcM.1, hsNotCr1, cfgLin, resG]
        have hpwfLin := stepCfg_preserves_pendingWellFormed hsim1.hc.hcfgPwf hstepLinG
        have hpLinMem : { pG with linOutcome := some resG.2 } ∈ cfgLin.pending :=
          (mem_setPendingLin_iff hsim1.hc.hcfgPwf.1 _).2 (Or.inr ⟨pG, hpGMem, rfl, rfl⟩)
        have hfLinG := find?_pending_eq_some_of_mem hpwfLin.1 hpLinMem; dsimp only at hfLinG
        let subSt' := M.alg.onRespond c ((cfg1.clientState c).subState sStar) pG.reg.2 resG.2
        let stMid : MWAbdState k f M.LState :=
          { cfg1.clientState c with subState := Function.update (cfg1.clientState c).subState sStar subSt' }
        let cfgNext : Cfg A :=
          { cfgLin with clientState := Function.update cfgLin.clientState c (syncAndAdvance M f c stMid),
                        pending := erasePending pG.id cfgLin.pending }
        have hstepRespG : stepCfg A cfgLin (.respond pG.id) = some cfgNext := by
          simp [stepCfg, hfLinG, cfgLin, hpGC, hnc1, A, mwAbdFromMaxReg, stMid, hpGS, subSt', cfgNext]
          simpa [A, mwAbdFromMaxReg, hpGS] using hsNotCr1
        have hpairG : execTrace A cfg1 (SoloBlock.completeOp (S := Fin (2 * f + 1))
            (Val := Fin (k + 1)) (c := c) pG.id.2).toActs = some cfgNext := by
          simp [SoloBlock.toActs, execTrace, show (c, pG.id.2) = pG.id from Prod.ext hpGC.symm rfl,
            hstepLinG, hstepRespG]
        have hrunLin : ValidRun A (tr1 ++ [.linOp pG.id]) cfgLin := by
          unfold ValidRun; rw [execTrace_append, hrun1]; simp [execTrace, hstepLinG]
        have hrunNext : ValidRun A ((tr1 ++ [.linOp pG.id]) ++ [.respond pG.id]) cfgNext := by
          unfold ValidRun; rw [execTrace_append, hrunLin]; simp [execTrace, hstepRespG]
        have hunlinNext := pendingOpsUnlin_completePair hsim1.hc.hcfgPwf hunlin1 hstepLinG hstepRespG
        have hdich := syncAndAdvance_oneServer_dichotomy M f c H sStar (cfg1.clientState c) subSt'
          (cfg1.clientState c).cursor hset1 hactPh1 (mwAbd_writer_of_writeWrite hsim1)
          (hsim1.hc.hsubIdle c) (fun hn => M.hidleResp c _ _ resG.2 (hsim1.hc.hsubIdle c sStar hn))
          (hsim1.hc.hsubEpochLe c)
        by_cases hcmEq : completeMSubOp M f c sStar stMid = stMid
        · rcases hdich with hrankLt | ⟨_, _, _, _, _, _, _, _, hidMid, _⟩
          · exact mwAbd_waitFree_drop ihN hpairG hrunNext hH1 hunlinNext hnc1 hact1
              (by dsimp only [cfgNext]; rw [Function.update_self]
                  exact lt_of_lt_of_le (mwAbdMeasure_lt_of_phaseRank_lt H hrankLt) hmeas1)
          · have hsyncId : syncAndAdvance M f c stMid = stMid := hidMid hnd1 hcmEq
            have hsimLin := mwAbdSim_linOp_step hsim1 hfG (hpGS ▸ hpMMem) (hpGS ▸ hpm)
              (hpGS ▸ hsetRel) hstepLinG (by rw [hpGS, hpMId]; exact hlinM)
            have hresEq : resG = baseAtomicStep ((mcfg1 sStar).mem pM.reg) pM.op := by
              dsimp only [resG]; rw [hpm.2.1, hsim1.hc.hmem sStar pM.reg, hpm.2.2.1]
            let mStar := mcfg1 sStar
            have hlinMEq : mMid =
                { mStar with
                  mem := Function.update mStar.mem pM.reg resG.1,
                  pending := setPendingLin pM.id resG.2 mStar.pending } := by rw [← hlinM', hresEq, hpMId]
            have herLin : List.Forall₂ (PendingMatch pG.reg.1)
                (erasePending pG.id (cfgLin.pending.filter (fun p => decide (p.reg.1 = pG.reg.1))))
                (erasePending pM.id (Function.update mcfg1 pG.reg.1 mMid pG.reg.1).pending) := by
              dsimp only [cfgLin]
              rw [(filter_setPendingLin_erasePending pG.reg.1 pG.id resG.2 hsim1.hc.hcfgPwf.1).1,
                Function.update_self, hlinMEq, erasePending_setPendingLin_self,
                erasePending_setPendingLin_self, hpGS]; exact heraseRel
            have hsimMid := mwAbdSim_respond_mid (pG := { pG with linOutcome := some resG.2 })
              (pM := { pM with linOutcome := some resG.2 }) hsimLin hfLinG rfl
              (by rw [Function.update_self, hlinMEq]
                  exact (mem_setPendingLin_iff hpwfS.1 _).2 (Or.inr ⟨pM, hpMMem, rfl, rfl⟩))
              (by rw [hpGS]; exact ⟨hpm.1, hpm.2.1, hpm.2.2.1, rfl⟩) herLin hstepRespG
              (by rw [Function.update_self, hpMId]; exact hresM)
            have hcfgNextEq : cfgNext = { cfgLin with
                clientState := Function.update cfgLin.clientState pG.id.1 { cfgLin.clientState pG.id.1 with
                  subState := Function.update (cfgLin.clientState pG.id.1).subState pG.reg.1
                    (M.alg.onRespond pG.id.1 ((cfgLin.clientState pG.id.1).subState pG.reg.1) pG.reg.2 resG.2) },
                pending := erasePending pG.id cfgLin.pending } := by
              dsimp only [cfgNext]; rw [hsyncId, hpGC]; simp [cfgLin, stMid, subSt', hpGS]
            let mtrNext := Function.update (Function.update mtr1 pG.reg.1 (mtr1 pG.reg.1 ++ [.linOp pM.id]))
              pG.reg.1 (Function.update mtr1 pG.reg.1 (mtr1 pG.reg.1 ++ [.linOp pM.id]) pG.reg.1 ++ [.respond pM.id])
            let mcfgNext := Function.update (Function.update mcfg1 pG.reg.1 mMid) pG.reg.1 mNext
            have hlogNext := (extractHLLog_snoc _ hrunLin hstepRespG).trans
              (congrArg (stepHLLog A cfgLin · (.respond pG.id)) (extractHLLog_snoc _ hrun1 hstepLinG))
            obtain ⟨wTsNext, hsimNextE⟩ := mwAbdSim_cast_log hlogNext.symm
              (by dsimp only [mtrNext, mcfgNext] at hsimMid ⊢; rwa [← hcfgNextEq] at hsimMid)
            obtain ⟨bsTail, cfgEnd, htail, hdoneEnd⟩ :=
              ihBs ((tr1 ++ [.linOp pG.id]) ++ [.respond pG.id]) cfgNext mtrNext mcfgNext wTsNext hrunNext
                hsimNextE (validRun_mwAbdSettled hrunNext c) hH1 hunlinNext hnc1 hact1
                (by dsimp only [cfgNext]; rw [Function.update_self, hsyncId]; exact hactPh1)
                (by dsimp only [cfgNext]; rw [Function.update_self, hsyncId]; exact hnd1)
                (by dsimp only [cfgNext]; rw [Function.update_self, hsyncId]; exact hmeas1)
                (by simp only [mcfgNext, ← hpGS, Function.update_self]; exact hexM)
            refine ⟨.completeOp pG.id.2 :: bsTail, cfgEnd, ?_, hdoneEnd⟩
            dsimp only [A] at hpairG; simp only [soloBlocksToTrace, List.map_cons,
              List.flatten_cons, execTrace_append, hpairG]; exact htail
        · refine mwAbd_waitFree_drop ihN hpairG hrunNext hH1 hunlinNext hnc1 hact1 ?_
          dsimp only [cfgNext]; rw [Function.update_self]
          rcases hdich with hrankLt | ⟨_, _, _, _, _, _, _, _, _, hdrop⟩
          · exact lt_of_lt_of_le (mwAbdMeasure_lt_of_phaseRank_lt H hrankLt) hmeas1
          · exact lt_of_lt_of_le (hdrop hsH hnd1 hcmEq) hmeas1
    | trigger =>
      exact mwAbd_waitFree_trigger M f H c N sStar hsH mcfgEnd ihN bsRest ihBs
        (cycDist (2 * f + 1) (cfg1.clientState c).cursor sStar.val) tr1 cfg1 mtr1 mcfg1 wTs1
        hrun1 hsim1 hset1 hH1 hunlin1 hnc1 hact1 hactPh1 hnd1 hmeas1 hexM (le_refl _)

private theorem mwAbd_waitFree_aux {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ)
    (H : Finset (Fin (2 * f + 1))) (hHcard : f + 1 ≤ H.card) (c : Client k) :
    ∀ (N : ℕ) tr cfg mtr mcfg wTs,
      ValidRun (mwAbdFromMaxReg M f) tr cfg →
      MWAbdSim M f cfg (extractHLLog (mwAbdFromMaxReg M f) tr) mtr mcfg wTs →
      IsSettledClient M f c (cfg.clientState c) → Finset.univ \ cfg.crashedServers = H →
      PendingOpsUnlin cfg → c ∉ cfg.crashedClients → cfg.activeOp c ≠ none →
      mwAbdMeasure H (cfg.clientState c) ≤ N → MWAbdWFGoal M f c cfg := by
  intro N; induction N using Nat.strong_induction_on with
  | h N ihN =>
    intro tr cfg mtr mcfg wTs hrun hsim hset hH hunlin hnc hact hmeas
    let st := cfg.clientState c
    have hwr := mwAbd_writer_of_writeWrite (c := c) hsim
    cases hph : st.phase with
    | idle => exact False.elim (hact ((hsim.hc.hphaseAct c).1.1 hph))
    | readyRead v =>
      have hactR := (hsim.hc.hphaseAct c).2.1.1 (Or.inr ⟨v, hph⟩)
      let st0 : MWAbdState k f M.LState := { st with phase := .idle, done := ∅, bestRaw := 0 }
      exact ⟨[.returnRead], { cfg with
          clientState := Function.update cfg.clientState c st0, activeOp := Function.update cfg.activeOp c none },
        by simp [soloBlocksToTrace, SoloBlock.toActs, execTrace, stepCfg, hnc, hactR, mwAbdFromMaxReg, st, hph, st0],
        by simp⟩
    | readyWrite =>
      obtain ⟨v, hactW⟩ := (hsim.hc.hphaseAct c).2.2.2.2 hph
      cases hc : c with
      | reader r => exact False.elim (hsim.hwf.hreaderNoWrite r v (hc ▸ hactW))
      | writer i =>
        subst hc
        let st0 : MWAbdState k f M.LState := { st with phase := .idle, done := ∅, bestRaw := 0 }
        exact ⟨[.returnWrite i rfl], { cfg with
            clientState := Function.update cfg.clientState (.writer i) st0,
            activeOp := Function.update cfg.activeOp (.writer i) none },
          by simp [soloBlocksToTrace, SoloBlock.toActs, execTrace, stepCfg, hnc, hactW, mwAbdFromMaxReg, st, hph, st0],
          by simp⟩
    | readPhase | writeRead _ | writeWrite _ _ =>
      have hactPh : IsActiveMWPhase st.phase := by rw [hph]; trivial
      obtain ⟨sStar, hsStar⟩ := Finset.card_pos.1 (show 0 < (H \ st.done).card by
        have := hset.hdoneLt hactPh; have := Finset.card_sdiff_add_card_inter H st.done
        have := Finset.card_le_card (@Finset.inter_subset_right _ _ H st.done); dsimp only [st] at *; omega)
      have hsH := (Finset.mem_sdiff.1 hsStar).1; have hsNotDone := (Finset.mem_sdiff.1 hsStar).2
      have hactM : (mcfg sStar).activeOp c ≠ none := by
        rw [← hsim.hc.hsubAct c sStar]; exact (hset.hserver sStar).2.2 hactPh hwr hsNotDone
      have hunlinM : PendingOpsUnlin (mcfg sStar) := fun pM hpM => by
        obtain ⟨pG, hpG, hpm, _, _⟩ := forall₂_pending_match_ops_right (hsim.hc.hpending sStar)
          ((hsim.hc.hcfgPwf.1).sublist (List.Sublist.map _ List.filter_sublist))
          (validRun_pendingWellFormed (hsim.hc.hmValid sStar)).1 hpM
        rw [← hpm.2.2.2]; exact hunlin pG (List.mem_filter.1 hpG).1
      obtain ⟨bsM, mcfgEnd, hbsM, hdoneM⟩ := M.hwaitFree (mtr sStar) (mcfg sStar) c
        (hsim.hc.hmValid sStar) (by rw [hsim.hc.hmNoCrash sStar]; simp)
        hunlinM (by rw [hsim.hc.hcrashedC sStar]; exact hnc) hactM
      exact mwAbd_waitFree_inner M f H c N sStar hsH mcfgEnd hdoneM ihN bsM tr cfg mtr mcfg wTs
        hrun hsim hset hH hunlin hnc hact hactPh hsNotDone hmeas hbsM

/-- **Wait-Freedom of `mwAbdFromMaxReg` (`[ChocklerS17-E3]`):** Every non-crashed client with an
active high-level operation completes in finitely many solo Assumption-1 blocks whenever at most
`f` of the `2f + 1` servers have crashed. -/
theorem mwAbdFromMaxReg_waitFree {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) : IsWaitFree (mwAbdFromMaxReg M f) f := by
  intro tr0 cfg0 c hrun0 hcr0 hunlin0 hnc0 hact0; let H : Finset (Fin (2 * f + 1)) := Finset.univ \ cfg0.crashedServers
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ cfg0.crashedServers)
  have hHcard : f + 1 ≤ H.card := by rw [Finset.card_univ, Fintype.card_fin] at h1; dsimp only [H]; omega
  obtain ⟨mtr0, mcfg0, wTs0, hsim0⟩ := validRun_mwAbdSim hrun0
  exact mwAbd_waitFree_aux M f H hHcard c (mwAbdMeasure H (cfg0.clientState c))
    tr0 cfg0 mtr0 mcfg0 wTs0 hrun0 hsim0 (validRun_mwAbdSettled hrun0 c) rfl hunlin0 hnc0 hact0 (le_refl _)

/-- Bundled `f`-tolerant wait-free `WS-Regular` correctness of `mwAbdFromMaxReg`. -/
theorem mwAbdFromMaxReg_correct {k ℓ : ℕ} (M : MaxRegImpl k ℓ) (f : ℕ) : IsFTolerantWSRegWF (mwAbdFromMaxReg M f) f :=
  ⟨mwAbdFromMaxReg_wsRegular M f, mwAbdFromMaxReg_waitFree M f⟩

/-- **Theorem 2 (Section 3.2, `0`-BB via inline `mwAbdFromMaxReg`, `[ChocklerS17-E3]`):**
Any fault-free wait-free atomic `k`-writer `ℕ`-valued max-register (`k ≥ 1`) implemented from
`ℓ` atomic MWMR base registers uses at least `k` base registers (`k ≤ ℓ`). -/
theorem theorem2_maxReg_rw_space_lower_bound {k ℓ : ℕ} (hk : 1 ≤ k) (M : MaxRegImpl k ℓ) : k ≤ ℓ := by
  have h1 := theorem1_rw_space_lower_bound (A := mwAbdFromMaxReg M 1) (f := 1) hk (le_refl 1) (by simp)
    (isFTolerantWSRegWF_implies_WSSafeOF (mwAbdFromMaxReg_correct M 1)) (mwAbdFromMaxReg_initIdle M 1)
    id rfl Function.injective_id
  have hle : rwLowerBound k 1 (2 * 1 + 1) ≤ (2 * 1 + 1) * ℓ := by simpa [Fintype.card_fin] using h1.2
  rw [(rwBounds_tight_at_2f_plus_one k 1 (le_refl 1)).1] at hle; omega

/-- **Negative Control (`NC-16`):** No fault-free wait-free atomic `k`-writer max-register can be
implemented from strictly fewer than `k` MWMR atomic base registers (`ℓ < k` is impossible). -/
theorem chocklerS17_NC16_maxReg_lt_k_impossible {k ℓ : ℕ} (hk : 1 ≤ k) (hlt : ℓ < k) : IsEmpty (MaxRegImpl k ℓ) :=
  ⟨fun M => absurd (theorem2_maxReg_rw_space_lower_bound hk M) (by omega)⟩

end PNP.ChocklerS17UpperBoundsAndSeparation
