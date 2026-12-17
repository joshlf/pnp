/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import PNP.ImbsKR17ProgressSpaceCore

/-!
# Afek Wait-Free Read-Only Snapshot and Client Abstraction

Self-contained formalization of the standalone wait-free MWMR atomic snapshot
`afekSnapAlgo` (`Afek et al. 1993` style double-collect with `max(seq₁, seq₂)` helping),
its wait-freedom and strong-induction linearizability proofs, and the reusable `AfekClient`
abstraction supporting inline atomic snapshots inside composite SWMR algorithms.
-/

set_option autoImplicit false

namespace PNP.ImbsKR17AfekSnapshot

open PNP.IRT22AnonElectionModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.ImbsKR17ProgressSpaceCore

/-! ## Section 1: Standalone Afek Wait-Free Read-Only MWMR Snapshot Algorithm -/

/-- Phase of standalone `afekSnapAlgo` executing `Update(v)` (`Write(v)`) or `Snapshot()` (`Collect()`). -/
inductive AfekAlgoPhase (m : ℕ) (Val : Type)
  | idle | inUpdateSnap (v : Val) (snap : AfekSubState m Val) | inUpdateWrite (v : Val) (embSnap : Fin m → Option Val)
  | inUpdateRet | inCollectSnap (snap : AfekSubState m Val) | inCollectRet (vals : List Val)

/-- Local state of a process in the standalone wait-free Afek MWMR snapshot algorithm. -/
structure AfekAlgoState (m : ℕ) (Val : Type) where
  pid : ℕ
  writeSeq : ℕ
  phase : AfekAlgoPhase m Val

/-- Extract all present values across registers `0 .. m - 1` from a completed snapshot. -/
def afekExtractLatestVals {m : ℕ} {Val : Type} (snap : Fin m → Option Val) : List Val :=
  (List.finRange m).filterMap snap

-- Helper: `afekStep` commutes with injective identifier relabeling under any payload relabeler `rf`.
/-- Compatibility of `afekStep` with process-ID relabeling `rf`. -/
theorem afekStep_relabel_gen {m : ℕ} {Data : Type} (rf : (ℕ → ℕ) → Data → Data) {f : ℕ → ℕ}
    (hf : Function.Injective f) (sub : AfekSubState m Data) :
    match afekStep sub with
    | .readReg reg cont => ∃ cont', afekStep (sub.relabel rf f) = .readReg reg cont' ∧
        ∀ cell, cont' (cell.map (AfekRegEntry.relabel rf f)) = (cont cell).relabel rf f
    | .localStep next => afekStep (sub.relabel rf f) = .localStep (next.relabel rf f)
    | .done snapRes => afekStep (sub.relabel rf f) = .done (fun r => (snapRes r).map (rf f)) := by
  unfold afekStep AfekSubState.relabel; cases hsph : sub.phase with
  | collect1 idx c1 =>
      by_cases h : idx < m <;> simp only [h, ↓reduceDIte]
      · exact ⟨_, rfl, fun cell => by congr 2; funext r; by_cases hr : r = ⟨idx, h⟩ <;> simp [Function.update, hr]⟩
      · simp
  | collect2 idx c1 c2 =>
      by_cases h : idx < m <;> simp only [h, ↓reduceDIte]
      · exact ⟨_, rfl, fun cell => by congr 2; funext r; by_cases hr : r = ⟨idx, h⟩ <;> simp [Function.update, hr]⟩
      · have hsc := afekScan_relabel (rf := rf) hf sub.moved c1 c2
        cases hsc0 : afekScan m sub.moved c1 c2 <;> rw [hsc0] at hsc <;> dsimp only at hsc <;> rw [hsc]; simp

/-- Wait-free read-only MWMR snapshot + update `SWMRAlgo m Val` (`1 ≤ m`) based on Afek et al.
(1993) with `max(seq₁, seq₂)` second-move helping. `Write(v)` performs an embedded wait-free
snapshot followed by one atomic write to `MEM[writeSeq % m]`; `Collect()` performs a wait-free
read-only snapshot (`0` base writes). -/
def afekSnapAlgo (m : ℕ) (hm : 1 ≤ m) (Val : Type) :
    SWMRAlgo m Val (AfekAlgoState m Val) (Option (AfekRegEntry m Val)) where
  initVal _ := none; initState pid := ⟨pid, 0, .idle⟩
  opKind s := match s.phase with
    | .idle => none | .inUpdateSnap _ _ | .inUpdateWrite _ _ | .inUpdateRet => some true
    | .inCollectSnap _ | .inCollectRet _ => some false
  invoke s op := match op with
    | .write v => { s with phase := .inUpdateSnap v (afekInit m Val) }
    | .collect => { s with phase := .inCollectSnap (afekInit m Val) }
  step s := match s.phase with
    | .idle => .localStep s
    | .inUpdateSnap v sub => match afekStep sub with
        | .readReg reg cont =>
            .memOp reg .read (fun | .readVal cell => { s with phase := .inUpdateSnap v (cont cell) } | .writeAck => s)
        | .localStep next => .localStep { s with phase := .inUpdateSnap v next }
        | .done snapRes => .localStep { s with phase := .inUpdateWrite v snapRes }
    | .inUpdateWrite v embSnap =>
        .memOp ⟨s.writeSeq % m, Nat.mod_lt _ hm⟩ (.write (some ⟨v, s.pid, s.writeSeq + 1, embSnap⟩))
          (fun _ => { pid := s.pid, writeSeq := s.writeSeq + 1, phase := .inUpdateRet })
    | .inUpdateRet => .returnOp .writeDone { s with phase := .idle }
    | .inCollectSnap sub => match afekStep sub with
        | .readReg reg cont =>
            .memOp reg .read (fun | .readVal cell => { s with phase := .inCollectSnap (cont cell) } | .writeAck => s)
        | .localStep next => .localStep { s with phase := .inCollectSnap next }
        | .done snapRes => .localStep { s with phase := .inCollectRet (afekExtractLatestVals snapRes) }
    | .inCollectRet vals => .returnOp (.collectRes vals) { s with phase := .idle }
  init_idle _ := rfl; invoke_kind _ op _ := by cases op <;> rfl
  memOp_kind s _ _ _ out _ hst := by
    rcases s with ⟨_, _, phase⟩; cases phase with
    | idle | inUpdateRet | inCollectRet _ => cases hst
    | inUpdateWrite _ _ => dsimp at hst; cases hst; cases out <;> rfl
    | inUpdateSnap _ sub | inCollectSnap sub =>
        dsimp at hst; cases haf : afekStep sub <;> rw [haf] at hst <;> dsimp at hst <;> cases hst; cases out <;> rfl
  localStep_kind s _ hsome hst := by
    rcases s with ⟨_, _, phase⟩; cases phase with
    | idle => cases hsome | inUpdateWrite _ _ | inUpdateRet | inCollectRet _ => cases hst
    | inUpdateSnap _ sub | inCollectSnap sub =>
        dsimp at hst; cases haf : afekStep sub <;> rw [haf] at hst <;> dsimp at hst <;> cases hst <;> rfl
  return_kind s resp s' _ hst := by
    rcases s with ⟨_, _, phase⟩; cases phase with
    | idle | inUpdateWrite _ _ => cases hst
    | inUpdateSnap _ sub | inCollectSnap sub =>
        dsimp at hst; cases haf : afekStep sub <;> rw [haf] at hst <;> dsimp at hst <;> cases hst
    | inUpdateRet => dsimp at hst; cases hst; exact ⟨rfl, fun _ => rfl, fun h => by cases h⟩
    | inCollectRet _ => dsimp at hst; cases hst; exact ⟨rfl, fun h => (by cases h), fun _ => ⟨_, rfl⟩⟩

/-- Standalone `afekSnapAlgo` is comparison-based (`CompBased`). -/
def afekSnapAlgo_compBased (m : ℕ) (hm : 1 ≤ m) (Val : Type) : CompBased (afekSnapAlgo m hm Val) where
  relabelS f s := { pid := f s.pid, writeSeq := s.writeSeq, phase := match s.phase with
    | .idle => .idle | .inUpdateSnap v sub => .inUpdateSnap v (sub.relabel (fun _ x => x) f)
    | .inUpdateWrite v snap => .inUpdateWrite v snap | .inUpdateRet => .inUpdateRet
    | .inCollectSnap sub => .inCollectSnap (sub.relabel (fun _ x => x) f) | .inCollectRet vals => .inCollectRet vals }
  relabelV f := Option.map (AfekRegEntry.relabel (fun _ x => x) f)
  initVal_inv _ _ _ := rfl; initState_equiv _ _ _ := rfl
  opKind_equiv _ _ s := by rcases s with ⟨_, _, phase⟩; cases phase <;> rfl
  invoke_equiv _ _ s op := by cases op <;> rfl
  step_equiv f hf s := by
    rcases s with ⟨pid, writeSeq, phase⟩
    have hid_fn : ∀ g : Fin m → Option Val, (fun r => Option.map (fun x => x) (g r)) = g :=
      fun g => funext fun r => by cases g r <;> rfl
    cases phase with
    | idle | inUpdateRet | inCollectRet _ => rfl
    | inUpdateWrite v embSnap =>
        dsimp only [afekSnapAlgo]
        exact ⟨_, by congr 2; dsimp only [Option.map_some, AfekRegEntry.relabel]; rw [hid_fn embSnap], rfl⟩
    | inUpdateSnap _ sub | inCollectSnap sub =>
        dsimp only [afekSnapAlgo]; have hs := afekStep_relabel_gen (fun _ (x : Val) => x) hf.injective sub
        cases hsub : afekStep sub <;> rw [hsub] at hs <;> dsimp only at hs
        · rcases hs with ⟨cont', hsub', hcont'⟩; rw [hsub']; exact ⟨_, rfl, fun cell => by dsimp; rw [hcont' cell]⟩
        · rw [hs]
        · rw [hs]; rename_i snapRes; rw [hid_fn snapRes]

/-! ## Section 2: Generic Afek Snapshot Linearizability & Wait-Free Proofs -/

/-- Well-formed execution trace model for proving linearizability and bounded wait-freedom of
any algorithm running `AfekSubState` over `Fin m` MWMR registers (`m ≥ 1`, `n` processes). -/
structure AfekTraceModel (n m T : ℕ) (Data : Type) where
  hm : 1 ≤ m
  ids : Fin n → ℕ
  ids_inj : Function.Injective ids
  mem : ℕ → Fin m → Option (AfekRegEntry m Data)
  snapOf : ℕ → Fin n → Option (AfekSubState m Data)
  stepProc : ℕ → Fin n
  mem_zero : ∀ r, mem 0 r = none
  snap_zero : ∀ p, snapOf 0 p = none
  snap_ne : ∀ t p, p ≠ stepProc t → snapOf (t + 1) p = snapOf t p
  step_spec : ∀ t < T,
    (∃ (reg : Fin m) (cell : AfekRegEntry m Data) (embStart embEnd : ℕ),
      mem (t + 1) = Function.update (mem t) reg (some cell) ∧ cell.pid = ids (stepProc t) ∧
      snapOf t (stepProc t) = none ∧ snapOf (t + 1) (stepProc t) = none ∧ embStart < embEnd ∧ embEnd ≤ t ∧
      snapOf embStart (stepProc t) = some (afekInit m Data) ∧
      (∀ u, embStart ≤ u → u < embEnd → (snapOf u (stepProc t)).isSome) ∧
      (∃ stEnd, snapOf embEnd (stepProc t) = some stEnd ∧ afekStep stEnd = .done cell.embSnap) ∧
      (∀ w_prev < t, stepProc w_prev = stepProc t → mem (w_prev + 1) ≠ mem w_prev → w_prev < embStart) ∧
      (∀ t₁ < T, ∀ r₁ c₁, mem (t₁ + 1) r₁ = some c₁ → mem t₁ r₁ ≠ some c₁ →
        c₁.pid = cell.pid → (t₁ < t → c₁.seq < cell.seq) ∧ (t₁ = t → c₁.seq = cell.seq))) ∨
    (mem (t + 1) = mem t ∧ match snapOf t (stepProc t) with
      | none => snapOf (t + 1) (stepProc t) = none ∨ snapOf (t + 1) (stepProc t) = some (afekInit m Data)
      | some st => match afekStep st with
          | .readReg reg cont => snapOf (t + 1) (stepProc t) = some (cont (mem t reg))
          | .localStep next => snapOf (t + 1) (stepProc t) = some next
          | .done _ => snapOf (t + 1) (stepProc t) = none)

-- Monotonicity: once a base register is non-none in `AfekTraceModel`, it never reverts to `none`.
private theorem afekTrace_mem_stays_some {n m T : ℕ} {Data : Type} (M : AfekTraceModel n m T Data) {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (h2T : t₂ ≤ T) (r : Fin m) (hne : M.mem t₁ r ≠ none) : M.mem t₂ r ≠ none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12; clear h12
  induction k with | zero => exact hne | succ k ih =>
    rcases M.step_spec (t₁ + k) (by omega) with ⟨reg, _, _, _, hmem, _⟩ | ⟨hmem, _⟩ <;> rw [← Nat.add_assoc, hmem]
    · by_cases hr : r = reg <;> [simp [hr]; simpa [Function.update_of_ne hr] using ih (by omega)]
    · exact ih (by omega)

-- Find a step `w ∈ [s₁, s₂)` where `M.mem` transitions to `some cell` at register `r`.
private theorem afekTrace_last_change {n m T : ℕ} {Data : Type} (M : AfekTraceModel n m T Data) {s₁ s₂ : ℕ}
    (h12 : s₁ ≤ s₂) (r : Fin m) {cell : AfekRegEntry m Data} (h1 : M.mem s₁ r ≠ some cell)
    (h2 : M.mem s₂ r = some cell) : ∃ w, s₁ ≤ w ∧ w < s₂ ∧ M.mem (w + 1) r = some cell ∧ M.mem w r ≠ some cell := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12; clear h12
  induction k with | zero => exact absurd h2 h1 | succ k ih =>
    by_cases hp : M.mem (s₁ + k) r = some cell
    · obtain ⟨w, ha, hb, hc, hd⟩ := ih hp; exact ⟨w, ha, by omega, hc, hd⟩
    · exact ⟨s₁ + k, Nat.le_add_right s₁ k, Nat.lt_succ_self _, h2, hp⟩

-- Any non-none cell in `M.mem t r` was written at some change step `w < t`.
private theorem afekTrace_mem_some_written {n m T : ℕ} {Data : Type} (M : AfekTraceModel n m T Data)
    {t : ℕ} (_ : t ≤ T) (r : Fin m) {cell : AfekRegEntry m Data} (hsome : M.mem t r = some cell) :
    ∃ w < t, M.mem (w + 1) r = some cell ∧ M.mem w r ≠ some cell :=
  let ⟨w, _, hw, ha, hb⟩ := afekTrace_last_change M (Nat.zero_le t) r (by rw [M.mem_zero]; simp) hsome; ⟨w, hw, ha, hb⟩

-- Extract the unique write specification from `M.step_spec` when register `r` changes to `some cell`.
private theorem afekTrace_write_spec {n m T : ℕ} {Data : Type}
    (M : AfekTraceModel n m T Data) {w : ℕ} (hw : w < T) {r : Fin m} {cell : AfekRegEntry m Data}
    (ha : M.mem (w + 1) r = some cell) (hb : M.mem w r ≠ some cell) :
    ∃ embStart embEnd,
      M.mem (w + 1) = Function.update (M.mem w) r (some cell) ∧ cell.pid = M.ids (M.stepProc w) ∧
      embStart < embEnd ∧ embEnd ≤ w ∧ M.snapOf embStart (M.stepProc w) = some (afekInit m Data) ∧
      (∀ u, embStart ≤ u → u < embEnd → (M.snapOf u (M.stepProc w)).isSome) ∧
      (∃ stEnd, M.snapOf embEnd (M.stepProc w) = some stEnd ∧ afekStep stEnd = .done cell.embSnap) ∧
      (∀ w_prev < w, M.stepProc w_prev = M.stepProc w → M.mem (w_prev + 1) ≠ M.mem w_prev → w_prev < embStart) ∧
      (∀ t₁ < T, ∀ r₁ c₁, M.mem (t₁ + 1) r₁ = some c₁ → M.mem t₁ r₁ ≠ some c₁ →
        c₁.pid = cell.pid → (t₁ < w → c₁.seq < cell.seq) ∧ (t₁ = w → c₁.seq = cell.seq)) := by
  rcases M.step_spec w hw with ⟨reg, c', e1, e2, hm, hpid, _, _, hlt, hle, hinit, hsu, hend, hprev, hseq⟩ | ⟨hm, _⟩
  · by_cases hr : r = reg
    · subst hr; have hc : c' = cell := Option.some.inj (by have := hm ▸ ha; simpa [Function.update_self] using this)
      subst hc; exact ⟨e1, e2, hm, hpid, hlt, hle, hinit, hsu, hend, hprev, hseq⟩
    · exact absurd (by have := hm ▸ ha; simpa [Function.update_of_ne hr] using this) hb
  · rw [hm] at ha; exact absurd ha hb

-- Distinct write steps with equal `(pid, seq)` force same step, register, and cell.
private theorem afekTrace_unique_tag {n m T : ℕ} {Data : Type} (M : AfekTraceModel n m T Data) {w₁ w₂ : ℕ}
    (hw₁ : w₁ < T) (hw₂ : w₂ < T) {r₁ r₂ : Fin m} {c₁ c₂ : AfekRegEntry m Data} (h1a : M.mem (w₁ + 1) r₁ = some c₁)
    (h1b : M.mem w₁ r₁ ≠ some c₁) (h2a : M.mem (w₂ + 1) r₂ = some c₂) (h2b : M.mem w₂ r₂ ≠ some c₂)
    (hpid : c₁.pid = c₂.pid) (hseq : c₁.seq = c₂.seq) : w₁ = w₂ ∧ r₁ = r₂ ∧ c₁ = c₂ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hseq1⟩ := afekTrace_write_spec M hw₁ h1a h1b
  obtain ⟨_, _, h2_upd, _, _, _, _, _, _, _, hseq2⟩ := afekTrace_write_spec M hw₂ h2a h2b
  have heqw : w₁ = w₂ := by_contra fun hne => (lt_or_gt_of_ne hne).elim
    (fun hlt => by have := (hseq2 w₁ hw₁ r₁ c₁ h1a h1b hpid).1 hlt; omega)
    (fun hlt => by have := (hseq1 w₂ hw₂ r₂ c₂ h2a h2b hpid.symm).1 hlt; omega)
  subst heqw
  have hr_eq : r₁ = r₂ := by_contra fun hrne =>
    h1b (by have := h2_upd ▸ h1a; simpa [Function.update_of_ne hrne] using this)
  subst hr_eq; exact ⟨rfl, rfl, Option.some.inj (h1a.symm.trans h2a)⟩
private theorem afekTrace_no_write_between_same_tag {n m T : ℕ} {Data : Type} (M : AfekTraceModel n m T Data)
    {s₁ s₂ : ℕ} (h12 : s₁ ≤ s₂) (h2T : s₂ ≤ T) (r : Fin m) (htag : afekTag (M.mem s₁ r) = afekTag (M.mem s₂ r)) : ∀
    t, s₁ ≤ t → t ≤ s₂ → M.mem t r = M.mem s₁ r := by
  cases h2 : M.mem s₂ r with
  | none => intro t _ ht2; have h1n : M.mem s₁ r = none := by_contra fun h => afekTrace_mem_stays_some M h12 h2T r h h2
            have htn : M.mem t r = none := by_contra fun h => afekTrace_mem_stays_some M ht2 h2T r h h2
            rw [h1n, htn]
  | some c₂ =>
      rw [h2] at htag; cases h1 : M.mem s₁ r with | none => rw [h1] at htag; cases htag | some c₁ =>
        rw [h1] at htag; simp only [afekTag, Option.map_some, Option.some.injEq, Prod.mk.injEq] at htag
        obtain ⟨w₁, hw₁, hw₁_a, hw₁_b⟩ := afekTrace_mem_some_written M (by omega) r h1
        obtain ⟨w₂, hw₂, hw₂_a, hw₂_b⟩ := afekTrace_mem_some_written M h2T r h2
        obtain ⟨rfl, _, rfl⟩ := afekTrace_unique_tag M (by omega) (by omega) hw₁_a hw₁_b hw₂_a hw₂_b htag.1 htag.2
        have hno_chg : ∀ t, s₁ ≤ t → t < s₂ → M.mem (t + 1) r = M.mem t r := fun t ht1 ht2 => by_contra fun hd => by
          rcases M.step_spec t (by omega) with ⟨reg, _, _, _, hm, _, _, _, _, _, _, _, _, _, hseq⟩ | ⟨hm, _⟩
          · by_cases hr : r = reg
            · subst hr; have hnot : M.mem (t + 1) r ≠ some c₁ := fun heq => by
                rw [hm, Function.update_self] at heq; cases Option.some.inj heq
                have := (hseq w₁ (by omega) r c₁ hw₁_a hw₁_b rfl).1 (by omega); omega
              obtain ⟨w', _, _, hwa, hwb⟩ := afekTrace_last_change M (by omega : t + 1 ≤ s₂) r hnot h2
              obtain ⟨_, _⟩ := afekTrace_unique_tag M (by omega) (by omega) hw₁_a hw₁_b hwa hwb rfl rfl; omega
            · exact hd (by rw [hm, Function.update_of_ne hr])
          · exact hd (by rw [hm])
        intro t ht1 _; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht1; clear ht1
        induction k with | zero => rw [Nat.add_zero, h1] | succ k ihk =>
          rw [show s₁ + (k + 1) = (s₁ + k) + 1 from rfl, hno_chg (s₁ + k) (by omega) (by omega)]; exact ihk (by omega)
private theorem afekTrace_last_write_of_diff {n m T : ℕ} {Data : Type} (M : AfekTraceModel n m T Data) {s₁ s₂ : ℕ}
    (h12 : s₁ < s₂) (h2T : s₂ ≤ T) (r : Fin m) (hdiff : afekTag (M.mem s₁ r) ≠ afekTag (M.mem s₂ r)) : ∃
    (cell : AfekRegEntry m Data) (w : ℕ), M.mem s₂ r = some cell ∧ s₁ ≤ w ∧ w < s₂ ∧ M.mem (w + 1) r = some cell ∧
    M.mem w r ≠ some cell := by
  cases h2 : M.mem s₂ r with
  | none => exact absurd (by rw [by_contra fun h => afekTrace_mem_stays_some M (le_of_lt h12) h2T r h h2, h2]) hdiff
  | some cell =>
      obtain ⟨w, hw1, hw2, hwa, hwb⟩ := afekTrace_last_change M (le_of_lt h12) r (fun heq => hdiff (by rw [heq, h2])) h2
      exact ⟨cell, w, rfl, hw1, hw2, hwa, hwb⟩

-- Per-step invariant of an active `AfekSubState` invocation starting at `t_start`.
private def AfekSubInv {n m T : ℕ} {Data : Type} (M : AfekTraceModel n m T Data)
    (t_start t : ℕ) (st : AfekSubState m Data) : Prop :=
  (st.moved.map Prod.fst).Nodup ∧ (∀ x ∈ st.moved, ∃ q : Fin n, x.1 = M.ids q) ∧
  ∃ t_round : ℕ, t_start ≤ t_round ∧ t_round ≤ t ∧
    (∀ x ∈ st.moved, ∃ (r : Fin m) (cell : AfekRegEntry m Data) (w : ℕ),
      t_start ≤ w ∧ w < t_round ∧ M.mem (w + 1) r = some cell ∧ M.mem w r ≠ some cell ∧
      x = (cell.pid, cell.seq, cell.embSnap)) ∧
    match st.phase with
    | .collect1 idx c1 => idx ≤ m ∧ (∀ i : Fin m, i.1 < idx → ∃ s1, t_round ≤ s1 ∧ s1 < t ∧ c1 i = M.mem s1 i)
    | .collect2 idx c1 c2 => idx ≤ m ∧ ∃ t_mid : ℕ, t_round ≤ t_mid ∧ t_mid < t ∧
        (∀ i : Fin m, ∃ s1, t_round ≤ s1 ∧ s1 < t_mid ∧ c1 i = M.mem s1 i) ∧
        (∀ j : Fin m, j.1 < idx → ∃ s2, t_mid < s2 ∧ s2 < t ∧ c2 j = M.mem s2 j)
private theorem afek_moved_length_le {n : ℕ} {α : Type} (ids : Fin n → ℕ) (l : List (ℕ × α))
    (hnodup : (l.map Prod.fst).Nodup) (hmem : ∀ x ∈ l, ∃ q : Fin n, x.1 = ids q) : l.length ≤ n := by
  classical
  let s : Finset ℕ := (l.map Prod.fst).toFinset
  have hsub : s ⊆ Finset.univ.image ids := fun _ hp => by
    rcases List.mem_map.1 (List.mem_toFinset.1 hp) with ⟨x, hx, rfl⟩
    obtain ⟨q, hq⟩ := hmem x hx; exact Finset.mem_image.2 ⟨q, Finset.mem_univ q, hq.symm⟩
  calc l.length = s.card := by rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    _ ≤ (Finset.univ.image ids).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := Finset.card_fin n
private theorem firstChangedReg_none_iff {m : ℕ} {Data : Type} {c1 c2 : Fin m → Option (AfekRegEntry m Data)}
    (h : firstChangedReg m c1 c2 = none) : ∀ r : Fin m, afekTag (c1 r) = afekTag (c2 r) := fun r => by
  unfold firstChangedReg at h; simpa using List.find?_eq_none.1 h r (List.mem_finRange r)
private theorem firstChangedReg_some_spec {m : ℕ} {Data : Type} {c1 c2 : Fin m → Option (AfekRegEntry m Data)}
    {r : Fin m} (h : firstChangedReg m c1 c2 = some r) : afekTag (c1 r) ≠ afekTag (c2 r) := by
  unfold firstChangedReg at h; simpa using List.find?_some h
private theorem findMoved_some_spec {m : ℕ} {Data : Type} {moved : List (ℕ × ℕ × (Fin m → Option Data))}
    {pid : ℕ} {x : ℕ × ℕ × (Fin m → Option Data)} (h : findMoved? moved pid = some x) : x ∈ moved ∧ x.1 = pid := by
  unfold findMoved? at h; exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
private theorem findMoved_none_spec {m : ℕ} {Data : Type} {moved : List (ℕ × ℕ × (Fin m → Option Data))} {pid : ℕ}
    (h : findMoved? moved pid = none) : ∀ x ∈ moved, x.1 ≠ pid := fun x hx => by
  unfold findMoved? at h; simpa using List.find?_eq_none.1 h x hx
private theorem afekTrace_seq_lt_of_write_lt {n m T : ℕ} {Data : Type}
    (M : AfekTraceModel n m T Data) {w₁ w₂ : ℕ} (hw₂ : w₂ < T) (hlt : w₁ < w₂) {r₁ r₂ : Fin m}
    {c₁ c₂ : AfekRegEntry m Data} (h1a : M.mem (w₁ + 1) r₁ = some c₁) (h1b : M.mem w₁ r₁ ≠ some c₁)
    (h2a : M.mem (w₂ + 1) r₂ = some c₂) (h2b : M.mem w₂ r₂ ≠ some c₂) (hpid : c₁.pid = c₂.pid) : c₁.seq < c₂.seq := by
  rcases M.step_spec w₂ hw₂ with ⟨reg, cell, _, _, hm, _, _, _, _, _, _, _, _, _, hseq⟩ | ⟨hm, _⟩
  · by_cases hr : r₂ = reg
    · subst hr; have hc : cell = c₂ := Option.some.inj (by have := hm ▸ h2a; simpa [Function.update_self] using this)
      subst hc; exact (hseq w₁ (by omega) r₁ c₁ h1a h1b hpid).1 hlt
    · exact absurd (by have := hm ▸ h2a; simpa [Function.update_of_ne hr] using this) h2b
  · rw [hm] at h2a; exact absurd h2a h2b
private theorem afekTrace_scan_grow {n m T : ℕ} {Data : Type} (M : AfekTraceModel n m T Data) {t_start t : ℕ}
    (ht : t ≤ T) {st : AfekSubState m Data} (hinv : AfekSubInv M t_start t st)
    {c1 c2 : Fin m → Option (AfekRegEntry m Data)} (hph : st.phase = .collect2 m c1 c2)
    {moved' : List (ℕ × ℕ × (Fin m → Option Data))} (hsc : afekScan m st.moved c1 c2 = .inr moved') : moved'.length
    = st.moved.length + 1 ∧ moved'.length ≤ n ∧ ∃ r cell' w, t_start ≤ w ∧ w < t ∧ M.mem (w + 1) r = some cell' ∧
    M.mem w r ≠ some cell' ∧ moved' = (cell'.pid, cell'.seq, cell'.embSnap) :: st.moved ∧
    (moved'.map Prod.fst).Nodup ∧ (∀ x ∈ moved', ∃ q : Fin n, x.1 = M.ids q) := by
  rcases hinv with ⟨hnd, hid_all, t_round, hr1, hr2, _, hph_inv⟩; rw [hph] at hph_inv
  obtain ⟨_, t_mid, hm1, hm2, hs1, hs2⟩ := hph_inv; unfold afekScan at hsc
  cases hfc : firstChangedReg m c1 c2 with | none => rw [hfc] at hsc; cases hsc | some r =>
    rw [hfc] at hsc; obtain ⟨s1, _, _, hs1c⟩ := hs1 r; obtain ⟨s2, _, _, hs2c⟩ := hs2 r (Fin.isLt r)
    have hdiff_mem : afekTag (M.mem s1 r) ≠ afekTag (M.mem s2 r) := by
      simpa [← hs1c, ← hs2c] using firstChangedReg_some_spec hfc
    obtain ⟨cell', w, hm_s2, _, _, hwa, hwb⟩ := afekTrace_last_write_of_diff M (by omega) (by omega) r hdiff_mem
    obtain ⟨_, _, _, hpid, _⟩ := afekTrace_write_spec M (by omega) hwa hwb
    dsimp only at hsc; rw [show c2 r = some cell' by rw [hs2c, hm_s2]] at hsc; dsimp only at hsc
    cases hfm : findMoved? st.moved cell'.pid with | some _ => rw [hfm] at hsc; cases hsc | none =>
      rw [hfm] at hsc; cases hsc
      have hnot_in : cell'.pid ∉ st.moved.map Prod.fst := fun hin => by
        rcases List.mem_map.1 hin with ⟨x, hx, heqx⟩; exact findMoved_none_spec hfm x hx heqx
      have hnd' : (((cell'.pid, cell'.seq, cell'.embSnap) :: st.moved).map Prod.fst).Nodup := by
        simp [List.nodup_cons, hnot_in, hnd]
      have hid' : ∀ x ∈ ((cell'.pid, cell'.seq, cell'.embSnap) :: st.moved), ∃ q : Fin n, x.1 = M.ids q :=
        fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ ⟨M.stepProc w, hpid⟩) (hid_all x)
      exact ⟨by simp, afek_moved_length_le M.ids _ hnd' hid',
        r, cell', w, by omega, by omega, hwa, hwb, rfl, hnd', hid'⟩
private theorem afekTrace_sub_inv {n m T : ℕ} {Data : Type} (M : AfekTraceModel n m T Data) (p : Fin n)
    {t_start t : ℕ} (ht : t ≤ T) (hs : t_start ≤ t) (hinit : M.snapOf t_start p = some (afekInit m Data))
    (hactive : ∀ u, t_start ≤ u → u ≤ t → (M.snapOf u p).isSome) : ∃ st, M.snapOf t p = some st ∧
    AfekSubInv M t_start t st := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs; clear hs; induction k with
  | zero => exact ⟨afekInit m Data, hinit, List.nodup_nil, (fun _ h => by cases h),
      t_start, le_rfl, le_rfl, (fun _ h => by cases h), Nat.zero_le m, fun _ h => by omega⟩
  | succ k ih =>
      obtain ⟨st, hst, hnd, hid_all, t_round, hr1, hr2, hmov, hph⟩ :=
        ih (by omega) fun u h1 _ => hactive u h1 (by omega)
      by_cases hproc : p = M.stepProc (t_start + k)
      · have hsome_next := hactive (t_start + k + 1) (by omega) (by omega)
        have hsp : M.stepProc (t_start + k) = p := hproc.symm
        rcases M.step_spec (t_start + k) (by omega) with ⟨_, _, _, _, _, _, hnone, _⟩ | ⟨_, hstep⟩
        · rw [hsp, hst] at hnone; cases hnone
        · rw [hsp, hst] at hstep; dsimp at hstep
          have hupd : ∀ (c : Fin m → Option (AfekRegEntry m Data)) (idx : ℕ) (P : ℕ → Prop) (hlt : idx < m),
              P (t_start + k) → (∀ i : Fin m, i.1 < idx → ∃ s, P s ∧ s < t_start + k ∧ c i = M.mem s i) →
              ∀ i : Fin m, i.1 < idx + 1 → ∃ s, P s ∧ s < t_start + k + 1 ∧
                Function.update c ⟨idx, hlt⟩ (M.mem (t_start + k) ⟨idx, hlt⟩) i = M.mem s i :=
            fun c idx P hlt hb hp i hi => by
              by_cases hieq : i.1 = idx
              · obtain rfl : i = ⟨idx, hlt⟩ := Fin.ext hieq; exact ⟨t_start + k, hb, Nat.lt_succ_self _, by simp⟩
              · obtain ⟨s, hsa, hsb, hsc⟩ := hp i (by omega)
                exact ⟨s, hsa, by omega, by rw [Function.update_of_ne (fun h => hieq (congrArg Fin.val h))]; exact hsc⟩
          cases hph_st : st.phase with
          | collect1 idx c1 =>
              have hph1 := hph; rw [hph_st] at hph1; rw [afekStep, hph_st] at hstep
              by_cases hlt : idx < m <;> simp only [hlt, ↓reduceDIte] at hstep
              · exact ⟨_, hstep, hnd, hid_all, t_round, hr1, by omega, hmov, by omega,
                  hupd c1 idx (fun s => t_round ≤ s) hlt hr2 hph1.2⟩
              · have hidx : idx = m := by omega
                subst idx
                exact ⟨_, hstep, hnd, hid_all, t_round, hr1, by omega, hmov, Nat.zero_le m, t_start + k, hr2,
                  Nat.lt_succ_self _, (fun i => hph1.2 i (Fin.isLt i)), fun _ hj => by omega⟩
          | collect2 idx c1 c2 =>
              have hph2 := hph; rw [hph_st] at hph2; rw [afekStep, hph_st] at hstep
              obtain ⟨_, t_mid, hm1, hm2, hs1, hs2⟩ := hph2
              by_cases hlt : idx < m <;> simp only [hlt, ↓reduceDIte] at hstep
              · exact ⟨_, hstep, hnd, hid_all, t_round, hr1, by omega, hmov, by omega, t_mid, hm1, by omega, hs1,
                  hupd c2 idx (fun s => t_mid < s) hlt hm2 hs2⟩
              · have hidx : idx = m := by omega
                subst idx
                cases hsc : afekScan m st.moved c1 c2 with
                | inl _ => rw [hsc] at hstep; dsimp at hstep; rw [hstep] at hsome_next; cases hsome_next
                | inr moved' =>
                    rw [hsc] at hstep; dsimp at hstep
                    obtain ⟨_, _, r, cell', w, hw1, hw2, hwa, hwb, hmov_eq, hnd', hid'⟩ :=
                      afekTrace_scan_grow M (by omega) ⟨hnd, hid_all, t_round, hr1, hr2, hmov, hph⟩ hph_st hsc
                    subst hmov_eq; refine ⟨_, hstep, hnd', hid', t_start + k + 1, by omega, le_rfl, fun x hx => ?_,
                      ⟨Nat.zero_le m, fun _ h => by omega⟩⟩
                    rcases List.mem_cons.1 hx with rfl | hx'
                    · exact ⟨r, cell', w, hw1, by omega, hwa, hwb, rfl⟩
                    · obtain ⟨r0, c0, w0, ha, hb, hc, hd, he⟩ := hmov x hx'
                      exact ⟨r0, c0, w0, ha, by omega, hc, hd, he⟩
      · refine ⟨st, (by rw [← Nat.add_assoc, M.snap_ne _ p hproc]; exact hst), hnd, hid_all,
          t_round, hr1, by omega, hmov, ?_⟩
        cases hsp : st.phase with
        | collect1 idx c1 =>
            rw [hsp] at hph; exact ⟨hph.1, fun i hi => let ⟨s1, a, _, c⟩ := hph.2 i hi; ⟨s1, a, by omega, c⟩⟩
        | collect2 idx c1 c2 =>
            rw [hsp] at hph; obtain ⟨hidx, t_mid, hm1, _, hs1, hs2⟩ := hph
            exact ⟨hidx, t_mid, hm1, by omega, hs1, fun j hj => let ⟨s2, a, _, c⟩ := hs2 j hj; ⟨s2, a, by omega, c⟩⟩
/-- Trace-level linearizability for any instance of `AfekTraceModel`. -/
theorem afekTrace_linearizable {n m T : ℕ} {Data : Type} (M : AfekTraceModel n m T Data) : ∀ t_end p
    t_start, t_end ≤ T → t_start ≤ t_end → M.snapOf t_start p = some (afekInit m Data) →
    (∀ u, t_start ≤ u → u ≤ t_end → (M.snapOf u p).isSome) → ∀ st snap, M.snapOf t_end p = some st → afekStep st =
    .done snap → ∃ τ, t_start ≤ τ ∧ τ ≤ t_end ∧ ∀ r : Fin m, snap r = (M.mem τ r).map AfekRegEntry.val := by
  intro t_end; induction t_end using Nat.strong_induction_on with | h t_end ih =>
    intro p t_start ht hs hinit hactive st snap hst hdone
    obtain ⟨st', hst', _, _, _, _, _, hmov, hph_inv⟩ := afekTrace_sub_inv M p ht hs hinit hactive
    rw [hst] at hst'; cases hst'; rw [afekStep] at hdone; cases hph : st.phase with
    | collect1 _ _ => rw [hph] at hdone; dsimp at hdone; split_ifs at hdone
    | collect2 idx c1 c2 =>
        rw [hph] at hdone hph_inv; by_cases hlt : idx < m
        · simp only [hlt, ↓reduceDIte] at hdone; cases hdone
        · simp only [hlt, ↓reduceDIte] at hdone; obtain ⟨_, t_mid, hm1, hm2, hs1, hs2⟩ := hph_inv
          have hidx : idx = m := by omega
          subst idx
          cases hsc : afekScan m st.moved c1 c2 with | inr _ => rw [hsc] at hdone; cases hdone | inl _ =>
            rw [hsc] at hdone; cases hdone; unfold afekScan at hsc; cases hfc : firstChangedReg m c1 c2 with
            | none =>
                rw [hfc] at hsc; cases hsc; refine ⟨t_mid, by omega, by omega, fun r => ?_⟩
                obtain ⟨s1, _, _, hs1c⟩ := hs1 r; obtain ⟨s2, _, _, hs2c⟩ := hs2 r (Fin.isLt r)
                have htag : afekTag (M.mem s1 r) = afekTag (M.mem s2 r) := by
                  simpa [← hs1c, ← hs2c] using firstChangedReg_none_iff hfc r
                dsimp; rw [hs1c,
                  afekTrace_no_write_between_same_tag M (by omega) (by omega) r htag t_mid (by omega) (by omega)]
            | some r =>
                rw [hfc] at hsc; obtain ⟨s1, _, _, hs1c⟩ := hs1 r; obtain ⟨s2, _, _, hs2c⟩ := hs2 r (Fin.isLt r)
                have hdiff : afekTag (M.mem s1 r) ≠ afekTag (M.mem s2 r) := by
                  simpa [← hs1c, ← hs2c] using firstChangedReg_some_spec hfc
                obtain ⟨cell, w₁, hm_s2, _, _, hw1_a, hw1_b⟩ :=
                  afekTrace_last_write_of_diff M (by omega) (by omega) r hdiff
                obtain ⟨embStart₁, embEnd₁, _, hpid1, _, _, hinit1, hsu1, hend1, hprev1, _⟩ :=
                  afekTrace_write_spec M (by omega) hw1_a hw1_b
                dsimp at hsc; rw [show c2 r = some cell by rw [hs2c, hm_s2]] at hsc; dsimp at hsc
                cases hfm : findMoved? st.moved cell.pid with | none => rw [hfm] at hsc; cases hsc | some entry =>
                  rw [hfm] at hsc; rcases entry with ⟨p0, seq0, snap0⟩; dsimp at hsc
                  have ⟨hmem0, hp0_eq⟩ := findMoved_some_spec hfm; cases hsc
                  obtain ⟨_, c0, w0, _, _, hw0_a, hw0_b, hx0⟩ := hmov (p0, seq0, snap0) hmem0
                  obtain ⟨_, _, _, hpid0, _⟩ := afekTrace_write_spec M (by omega) hw0_a hw0_b
                  have hemb_gt : w0 < embStart₁ := hprev1 w0 (by omega)
                    (M.ids_inj (hpid0.symm.trans (((congrArg Prod.fst hx0).symm.trans hp0_eq).trans hpid1)))
                    (fun h => hw0_b (by rw [← h, hw0_a]))
                  have hseq_lt : seq0 < cell.seq := by
                    rw [show seq0 = c0.seq from congrArg (fun z => z.2.1) hx0]
                    exact afekTrace_seq_lt_of_write_lt M (by omega) (by omega) hw0_a hw0_b hw1_a hw1_b
                      ((congrArg Prod.fst hx0).symm.trans hp0_eq)
                  simp only [hseq_lt, ↓reduceIte]; rcases hend1 with ⟨stEnd₁, hstEnd₁, hdone₁⟩
                  obtain ⟨τ, _, _, hτeq⟩ := ih embEnd₁ (by omega) (M.stepProc w₁) embStart₁ (by omega) (by omega)
                    hinit1 (fun u hu1 hu2 => (Nat.eq_or_lt_of_le hu2).elim
                      (fun heq => by simp [heq, hstEnd₁]) (hsu1 u hu1)) stEnd₁ cell.embSnap hstEnd₁ hdone₁
                  exact ⟨τ, by omega, by omega, hτeq⟩
private theorem afekTrace_waitFree_steps {n m T : ℕ} {Data : Type}
    (M : AfekTraceModel n m T Data) (p : Fin n) {t_start t_end : ℕ} (ht : t_end ≤ T) (hs : t_start ≤ t_end)
    (hinit : M.snapOf t_start p = some (afekInit m Data))
    (hactive : ∀ u, t_start ≤ u → u ≤ t_end → (M.snapOf u p).isSome) :
    (Finset.filter (fun u => M.stepProc u = p) (Finset.Ico t_start t_end)).card ≤ n * (2 * m + 2) + 2 * m + 1 := by
  classical
  have hinv_cnt : ∀ t, t_start ≤ t → t ≤ t_end → ∃ st, M.snapOf t p = some st ∧
      (Finset.filter (fun u => M.stepProc u = p) (Finset.Ico t_start t)).card + afekRank n m st ≤
        afekRank n m (afekInit m Data) := fun t hts _ => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts; clear hts; induction k with
    | zero => exact ⟨afekInit m Data, hinit, by simp⟩
    | succ k ih =>
        obtain ⟨st, hst, hle⟩ := ih (by omega)
        obtain ⟨st0, hst0, hsub⟩ := @afekTrace_sub_inv n m T Data M p t_start (t_start + k) (by omega) (by omega) hinit
          (fun u hu1 _ => hactive u hu1 (by omega))
        rw [hst] at hst0; cases hst0
        have hins : Finset.Ico t_start (t_start + (k + 1)) =
            insert (t_start + k) (Finset.Ico t_start (t_start + k)) := by
          ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        by_cases hproc : M.stepProc (t_start + k) = p
        · have hsome_next := hactive (t_start + k + 1) (by omega) (by omega)
          rcases M.step_spec (t_start + k) (by omega) with ⟨_, _, _, _, _, _, hnone, _⟩ | ⟨_, hstep⟩
          · rw [hproc, hst] at hnone; cases hnone
          · rw [hproc, hst] at hstep; dsimp at hstep
            have hidx : match st.phase with | .collect1 idx _ => idx ≤ m | .collect2 idx _ _ => idx ≤ m := by
              rcases hsub with ⟨_, _, _, _, _, _, hph⟩; cases hsp : st.phase <;> rw [hsp] at hph <;> exact hph.1
            have hrk := afekRank_step_lt st (afek_moved_length_le M.ids st.moved hsub.1 hsub.2.1) hidx
              fun _ _ _ hph_c2 hsc => let h := afekTrace_scan_grow M (by omega) hsub hph_c2 hsc; ⟨h.1, h.2.1⟩
            have hfin_eq : (Finset.filter (fun u => M.stepProc u = p) (Finset.Ico t_start (t_start + (k + 1)))).card =
                (Finset.filter (fun u => M.stepProc u = p) (Finset.Ico t_start (t_start + k))).card + 1 := by
              rw [hins, Finset.filter_insert]; simp [hproc]
            cases haf : afekStep st with
            | readReg reg _ =>
                rw [haf] at hstep hrk; exact ⟨_, hstep, by have := hrk (M.mem (t_start + k) reg); rw [hfin_eq]; omega⟩
            | localStep next => rw [haf] at hstep hrk; exact ⟨next, hstep, by dsimp at hrk; rw [hfin_eq]; omega⟩
            | done _ => rw [haf] at hstep; simp_all
        · refine ⟨st, (by
              rw [show t_start + (k + 1) = (t_start + k) + 1 from rfl, M.snap_ne _ p (Ne.symm hproc)]; exact hst),
            by rw [hins, Finset.filter_insert]; simp only [hproc, ↓reduceIte]; exact hle⟩
  obtain ⟨st, _, hle⟩ := hinv_cnt t_end hs le_rfl
  have hinit_rk : afekRank n m (afekInit m Data) = n * (2 * m + 2) + 2 * m + 1 := by
    simp [afekRank, afekPhaseRank, afekInit]; omega
  omega
/-- Reading a register with `applyRW` leaves the register map unchanged. -/
theorem update_applyRW_read {m : ℕ} {V : Type} (mem : Fin m → V) (reg : Fin m) :
    Function.update mem reg (applyRW (mem reg) .read).1 = mem := by
  funext r; by_cases hr : r = reg <;> [ (subst hr; simp [applyRW]); exact Function.update_of_ne hr _ _ ]
/-- Step `t` of a valid finite schedule satisfies `stepEnabled`. -/
theorem validSchedFrom_stepEnabled_at {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {C₀ : MWMRCfg n m S V} {α : List (SchedStep n Val)} (hv : ValidSchedFrom A C₀ α) {t : ℕ} (ht : t < α.length) :
    stepEnabled A (runMWMR A C₀ (α.take t)) (α[t]'ht) = true := by
  have hsplit : α = α.take t ++ (α[t]'ht :: α.drop (t + 1)) := by rw [List.getElem_cons_drop ht, List.take_append_drop]
  rw [hsplit, validSchedFrom_append] at hv; exact hv.2.1
/-- One-step recurrence for `runMWMR` along finite prefixes `α.take t`. -/
theorem runMWMR_take_succ {n m : ℕ} {Val S V : Type}
    {A : SWMRAlgo m Val S V} {C₀ : MWMRCfg n m S V} {α : List (SchedStep n Val)} {t : ℕ} (ht : t < α.length) :
    runMWMR A C₀ (α.take (t + 1)) = stepMWMR A (runMWMR A C₀ (α.take t)) (α[t]'ht) := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, runMWMR_append]; rfl
/-- A step taken by `act.proc` leaves every other process `p ≠ act.proc` unchanged. -/
theorem stepMWMR_proc_other {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (C : MWMRCfg n m S V)
    (act : SchedStep n Val) {p : Fin n} (hne : p ≠ act.proc) : (stepMWMR A C act).proc p = C.proc p :=
  stepMWMR_proc_ne A C act hne
private theorem infPrefix_succ_eq {n : ℕ} {Val : Type} (sched : ℕ → SchedStep n Val) (k : ℕ) :
    infPrefix sched (k + 1) = infPrefix sched k ++ [sched k] := rfl
/-- An invocation step (`op? = some op`) requires the acting process to be idle. -/
theorem stepEnabled_some_isIdle {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {C : MWMRCfg n m S V} {act : SchedStep n Val} {op : SWMROp Val}
    (hst : stepEnabled A C act = true) (hop : act.op? = some op) : A.isIdle (C.proc act.proc) = true := by
  unfold stepEnabled at hst; rw [hop] at hst; cases hid : A.isIdle (C.proc act.proc) <;> simp [hid] at hst ⊢
/-- An internal/return step (`op? = none`) requires the acting process to be non-idle. -/
theorem stepEnabled_none_not_isIdle {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {C : MWMRCfg n m S V} {act : SchedStep n Val}
    (hst : stepEnabled A C act = true) (hop : act.op? = none) : A.isIdle (C.proc act.proc) = false := by
  unfold stepEnabled at hst; rw [hop] at hst; cases hid : A.isIdle (C.proc act.proc) <;> simp [hid] at hst ⊢
/-- Length of `infPrefix sched T` equals `T`. -/
theorem infPrefix_length {n : ℕ} {Val : Type} (sched : ℕ → SchedStep n Val) (T : ℕ) :
    (infPrefix sched T).length = T := by
  induction T with | zero => rfl | succ k ih => change (infPrefix sched k ++ [sched k]).length = k + 1; simp [ih]
/-- Element `i < T` of `infPrefix sched T` equals `sched i`. -/
theorem infPrefix_getElem {n : ℕ} {Val : Type} (sched : ℕ → SchedStep n Val) {T i : ℕ} (hi : i < T) :
    (infPrefix sched T)[i]'(by rw [infPrefix_length]; exact hi) = sched i := by
  induction T with | zero => omega | succ k ih =>
    have hlen_k := infPrefix_length sched k
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hlt | rfl
    · simp only [infPrefix_succ_eq]; rw [List.getElem_append_left (by rw [hlen_k]; exact hlt)]; exact ih hlt
    · simp only [infPrefix_succ_eq]; rw [List.getElem_append_right (by rw [hlen_k])]; simp [hlen_k]
/-- Taking `u ≤ T` steps from `infPrefix sched T` equals `infPrefix sched u`. -/
theorem infPrefix_take_eq {n : ℕ} {Val : Type} (sched : ℕ → SchedStep n Val) {u T : ℕ} (hu : u ≤ T) :
    (infPrefix sched T).take u = infPrefix sched u := by
  apply List.ext_getElem
  · rw [List.length_take, infPrefix_length, infPrefix_length, Nat.min_eq_left hu]
  · intro i _ hi2; rw [infPrefix_length] at hi2
    rw [List.getElem_take, infPrefix_getElem sched (by omega), infPrefix_getElem sched hi2]
private noncomputable def nextStepSeq {n : ℕ} {Val : Type}
    (sched : ℕ → SchedStep n Val) (p : Fin n) (hcorr : IsCorrectProc sched p) (t0 : ℕ) : ℕ → ℕ
  | 0 => Nat.find (hcorr t0)
  | j + 1 => Nat.find (hcorr (nextStepSeq sched p hcorr t0 j + 1))
/-- Explicit update equation for `stepMWMR` on an invocation step. -/
theorem stepMWMR_invoke_eq {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (C : MWMRCfg n m S V) (act : SchedStep n Val) (q : Fin n) (op : SWMROp Val)
    (hq : act.proc = q) (hop : act.op? = some op) (hid : A.isIdle (C.proc q) = true) :
    stepMWMR A C act = ⟨C.mem, Function.update C.proc q (A.invoke (C.proc q) op)⟩ := by
  subst hq; simp [stepMWMR, hop, hid]
/-- Explicit update equation for `stepMWMR` on a non-idle internal/return step. -/
theorem stepMWMR_active_eq {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (C : MWMRCfg n m S V)
    (act : SchedStep n Val) (q : Fin n) (hq : act.proc = q) (hop : act.op? = none)
    (hid : A.isIdle (C.proc q) = false) :
    stepMWMR A C act = match A.step (C.proc q) with
      | .memOp reg op cont => ⟨Function.update C.mem reg (applyRW (C.mem reg) op).1,
          Function.update C.proc q (cont (applyRW (C.mem reg) op).2)⟩
      | .localStep next => ⟨C.mem, Function.update C.proc q next⟩
      | .returnOp _ nextIdle => ⟨C.mem, Function.update C.proc q nextIdle⟩ := by
  subst hq; simp only [stepMWMR, hop, hid]; cases A.step (C.proc act.proc) <;> rfl
/-- One-step recurrence for infinite executions `execInf`. -/
theorem execInf_succ {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V)
    (ids : Fin n → ℕ) (sched : ℕ → SchedStep n Val) (t : ℕ) :
    execInf A ids sched (t + 1) = stepMWMR A (execInf A ids sched t) (sched t) := rfl
/-- Every step `t` of an infinite valid schedule satisfies `stepEnabled`. -/
theorem validInf_stepEnabled_at {n m : ℕ} {Val S V : Type} {A : SWMRAlgo m Val S V}
    {ids : Fin n → ℕ} {sched : ℕ → SchedStep n Val} (hval : ValidInfSched A ids sched) (t : ℕ) :
    stepEnabled A (execInf A ids sched t) (sched t) = true := hval t

-- Phase classification shared by Afek snapshot clients (`afekSnapAlgo` and `alg1`).
/-- Abstract client phase interface bridging algorithms with inline `afekStep` snapshots. -/
inductive AfekClientPhase (m : ℕ) (Data : Type)
  | idle | inUpdateSnap (snap : AfekSubState m Data) | inUpdateWrite | inUpdateCheck | inUpdateRet
  | inCollectSnap (snap : AfekSubState m Data) | inCollectRet

-- Extract ongoing `AfekSubState` when a client is inside an Afek snapshot loop.
/-- Extract the embedded `AfekSubState` when a `AfekClientPhase` is executing a snapshot. -/
def afekClientSnap? {m : ℕ} {Data : Type} : AfekClientPhase m Data → Option (AfekSubState m Data)
  | .inUpdateSnap st | .inCollectSnap st => some st | _ => none

-- Unified client interface capturing shared snapshot/write/collect proofs for `afekSnapAlgo` & `alg1`.
/-- Client wrapper certifying phase compatibility and step transitions for inline Afek snapshots. -/
structure AfekClient (m : ℕ) (hm : 1 ≤ m) (Val Data S : Type) where
  algo : SWMRAlgo m Val S (Option (AfekRegEntry m Data))
  phase : S → AfekClientPhase m Data
  pid : S → ℕ
  writeSeq : S → ℕ
  writeData : S → Option Data
  writeSnap : S → (Fin m → Option Data)
  retVals : S → List Val
  extractVals : (Fin m → Option Data) → List Val
  initVal_none : ∀ r, algo.initVal r = none
  initState_pid : ∀ id, pid (algo.initState id) = id
  initState_seq : ∀ id, writeSeq (algo.initState id) = 0
  initState_phase : ∀ id, phase (algo.initState id) = .idle
  opKind_eq_none_iff : ∀ s, algo.opKind s = none ↔ phase s = .idle
  opKind_collect_iff : ∀ s, algo.opKind s = some false ↔ phase s = .inCollectRet ∨ ∃ st, phase s = .inCollectSnap st
  invoke_write : ∀ s v, phase s = .idle → let s' := algo.invoke s (.write v)
    pid s' = pid s ∧ writeSeq s' = writeSeq s ∧ phase s' = .inUpdateSnap (afekInit m Data)
  invoke_collect : ∀ s, phase s = .idle → let s' := algo.invoke s .collect
    pid s' = pid s ∧ writeSeq s' = writeSeq s ∧ phase s' = .inCollectSnap (afekInit m Data)
  step_inUpdateSnap : ∀ s st, phase s = .inUpdateSnap st → match afekStep st with
    | .readReg r cont => ∃ cfn, algo.step s = .memOp r .read cfn ∧
        ∀ cell, pid (cfn (.readVal cell)) = pid s ∧ writeSeq (cfn (.readVal cell)) = writeSeq s ∧
          phase (cfn (.readVal cell)) = .inUpdateSnap (cont cell)
    | .localStep next => ∃ s', algo.step s = .localStep s' ∧
        pid s' = pid s ∧ writeSeq s' = writeSeq s ∧ phase s' = .inUpdateSnap next
    | .done snapRes => ∃ s', algo.step s = .localStep s' ∧ pid s' = pid s ∧ writeSeq s' = writeSeq s ∧
        phase s' = .inUpdateWrite ∧ writeSnap s' = snapRes
  step_inUpdateWrite : ∀ s, phase s = .inUpdateWrite → ∃ d r s', writeData s = some d ∧
    algo.step s = .memOp r (.write (some { val := d, pid := pid s, seq := writeSeq s + 1, embSnap := writeSnap s }))
      (fun _ => s') ∧ pid s' = pid s ∧ writeSeq s' = writeSeq s + 1 ∧
    (phase s' = .inUpdateCheck ∨ phase s' = .inUpdateRet)
  step_inUpdateCheck : ∀ s, phase s = .inUpdateCheck → ∃ s', algo.step s = .localStep s' ∧
    pid s' = pid s ∧ writeSeq s' = writeSeq s ∧ (phase s' = .inUpdateSnap (afekInit m Data) ∨ phase s' = .inUpdateRet)
  step_inUpdateRet : ∀ s, phase s = .inUpdateRet → ∃ s', algo.step s = .returnOp .writeDone s' ∧
    pid s' = pid s ∧ writeSeq s' = writeSeq s ∧ phase s' = .idle
  step_inCollectSnap : ∀ s st, phase s = .inCollectSnap st → match afekStep st with
    | .readReg r cont => ∃ cfn, algo.step s = .memOp r .read cfn ∧
        ∀ cell, pid (cfn (.readVal cell)) = pid s ∧ writeSeq (cfn (.readVal cell)) = writeSeq s ∧
          phase (cfn (.readVal cell)) = .inCollectSnap (cont cell)
    | .localStep next => ∃ s', algo.step s = .localStep s' ∧
        pid s' = pid s ∧ writeSeq s' = writeSeq s ∧ phase s' = .inCollectSnap next
    | .done snapRes => ∃ s', algo.step s = .localStep s' ∧ pid s' = pid s ∧ writeSeq s' = writeSeq s ∧
        phase s' = .inCollectRet ∧ retVals s' = extractVals snapRes
  step_inCollectRet : ∀ s, phase s = .inCollectRet → ∃ s', algo.step s = .returnOp (.collectRes (retVals s)) s' ∧
    pid s' = pid s ∧ writeSeq s' = writeSeq s ∧ phase s' = .idle
/-- A client state is idle iff its abstract `AfekClientPhase` is `.idle`. -/
theorem afekClient_isIdle_iff {m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (s : S) : C.algo.isIdle s = true ↔ C.phase s = .idle := by
  simp [SWMRAlgo.isIdle, C.opKind_eq_none_iff]
private theorem afekStep_init_ne_done (m : ℕ) (Data : Type) (snapRes : Fin m → Option Data) :
    afekStep (afekInit m Data) ≠ .done snapRes := by
  intro h; simp only [afekStep, afekInit] at h; by_cases hm0 : 0 < m <;> simp [hm0] at h
private theorem afekClient_ret_step {m : ℕ} {hm : 1 ≤ m} {Val Data S : Type} (C : AfekClient m hm Val Data S)
    {s : S} (h : C.phase s = .inUpdateRet ∨ C.phase s = .inCollectRet) :
    ∃ resp s', C.algo.step s = .returnOp resp s' ∧ C.phase s' = .idle ∧
      ((C.phase s = .inUpdateRet ∧ resp = .writeDone) ∨
        (C.phase s = .inCollectRet ∧ resp = .collectRes (C.retVals s))) := by
  rcases h with h | h
  · obtain ⟨s', h1, _, _, h2⟩ := C.step_inUpdateRet s h; exact ⟨.writeDone, s', h1, h2, Or.inl ⟨h, rfl⟩⟩
  · obtain ⟨s', h1, _, _, h2⟩ := C.step_inCollectRet s h; exact ⟨.collectRes (C.retVals s), s', h1, h2, Or.inr ⟨h, rfl⟩⟩
private theorem afekClient_nonret_step {m : ℕ} {hm : 1 ≤ m} {Val Data S : Type} (C : AfekClient m hm Val Data S)
    {s : S} (h1 : C.phase s ≠ .idle) (h2 : C.phase s ≠ .inUpdateRet) (h3 : C.phase s ≠ .inCollectRet)
    {r ni} : C.algo.step s ≠ .returnOp r ni := by
  cases hph : C.phase s with
  | idle => exact absurd hph h1 | inUpdateRet => exact absurd hph h2 | inCollectRet => exact absurd hph h3
  | inUpdateSnap st =>
      have hs := C.step_inUpdateSnap s st hph; cases hsf : afekStep st <;> simp [hsf] at hs <;>
        obtain ⟨_, hst, _⟩ := hs <;> simp [hst]
  | inCollectSnap st =>
      have hs := C.step_inCollectSnap s st hph; cases hsf : afekStep st <;> simp [hsf] at hs <;>
        obtain ⟨_, hst, _⟩ := hs <;> simp [hst]
  | inUpdateWrite => obtain ⟨_, _, _, _, hst, _⟩ := C.step_inUpdateWrite s hph; simp [hst]
  | inUpdateCheck => obtain ⟨_, hst, _⟩ := C.step_inUpdateCheck s hph; simp [hst]
private theorem afekClient_step_pid_seq {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type} (C : AfekClient m hm Val Data S)
    (cfg : MWMRCfg n m S (Option (AfekRegEntry m Data))) (act : SchedStep n Val) (p : Fin n) : C.pid
    ((stepMWMR C.algo cfg act).proc p) = C.pid (cfg.proc p) ∧ C.writeSeq (cfg.proc p) ≤ C.writeSeq
    ((stepMWMR C.algo cfg act).proc p) := by
  by_cases hpa : act.proc = p
  · subst hpa; by_cases hen : stepEnabled C.algo cfg act = true
    · rcases hop : act.op? with _ | op
      · have hid := stepEnabled_none_not_isIdle hen hop
        rw [stepMWMR_active_eq C.algo cfg act act.proc rfl hop hid]
        cases hph : C.phase (cfg.proc act.proc) with
        | idle => rw [(afekClient_isIdle_iff C _).2 hph] at hid; cases hid
        | inUpdateSnap st =>
            have hs := C.step_inUpdateSnap _ _ hph; cases hst : afekStep st <;> rw [hst] at hs
            · obtain ⟨_, hs', h⟩ := hs; rw [hs']; simp [applyRW, Function.update_self, (h _).1, (h _).2.1]
            all_goals obtain ⟨_, hs', hp, hw, _⟩ := hs; rw [hs']; simp [Function.update_self, hp, hw]
        | inCollectSnap st =>
            have hs := C.step_inCollectSnap _ _ hph; cases hst : afekStep st <;> rw [hst] at hs
            · obtain ⟨_, hs', h⟩ := hs; rw [hs']; simp [applyRW, Function.update_self, (h _).1, (h _).2.1]
            all_goals obtain ⟨_, hs', hp, hw, _⟩ := hs; rw [hs']; simp [Function.update_self, hp, hw]
        | inUpdateWrite =>
            obtain ⟨_, _, _, _, hs', hp, hw, _⟩ := C.step_inUpdateWrite _ hph
            rw [hs']; simp [Function.update_self, hp, hw]
        | inUpdateCheck =>
            obtain ⟨_, hs', hp, hw, _⟩ := C.step_inUpdateCheck _ hph; rw [hs']; simp [Function.update_self, hp, hw]
        | inUpdateRet =>
            obtain ⟨_, hs', hp, hw, _⟩ := C.step_inUpdateRet _ hph; rw [hs']; simp [Function.update_self, hp, hw]
        | inCollectRet =>
            obtain ⟨_, hs', hp, hw, _⟩ := C.step_inCollectRet _ hph; rw [hs']; simp [Function.update_self, hp, hw]
      · have hid := stepEnabled_some_isIdle hen hop; have hph := (afekClient_isIdle_iff C _).1 hid
        rw [stepMWMR_invoke_eq C.algo cfg act act.proc op rfl hop hid]; dsimp; rw [Function.update_self]
        cases op with
        | write v => rcases C.invoke_write _ v hph with ⟨hp, hw, _⟩; exact ⟨hp, le_of_eq hw.symm⟩
        | collect => rcases C.invoke_collect _ hph with ⟨hp, hw, _⟩; exact ⟨hp, le_of_eq hw.symm⟩
    · cases hop : act.op? <;> cases hid : C.algo.isIdle (cfg.proc act.proc) <;> simp_all [stepEnabled, stepMWMR]
  · rw [stepMWMR_proc_other C.algo cfg act (Ne.symm hpa)]; exact ⟨rfl, le_rfl⟩
/-- Execute finite schedule prefix `α.take t` on `AfekClient` `C`. -/
abbrev clientRun {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (α : List (SchedStep n Val)) (t : ℕ) :=
  runMWMR C.algo (initMWMRCfg C.algo ids) (α.take t)
/-- Execute trace instrumentation across `α.take t` on `AfekClient` `C`. -/
abbrev clientTrace {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (α : List (SchedStep n Val)) (t : ℕ) :=
  runTrace C.algo (initTraceState C.algo ids) (α.take t)
private theorem afekClient_writeSeq_mono {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type} (C : AfekClient m hm Val Data S)
    (ids : Fin n → ℕ) (α : List (SchedStep n Val)) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ α.length) (p : Fin n) :
    C.writeSeq ((clientRun C ids α u).proc p) ≤ C.writeSeq ((clientRun C ids α v).proc p) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv; clear huv; revert hv
  induction d with | zero => intro _; simp | succ d ih =>
    intro hv; have h2 : u + d < α.length := by omega
    have hstep := (afekClient_step_pid_seq C (clientRun C ids α (u + d)) (α[u + d]'h2) p).2
    dsimp only [clientRun] at hstep ⊢
    rw [← runMWMR_take_succ h2, ← show u + (d + 1) = (u + d) + 1 by omega] at hstep
    exact le_trans (ih (by omega)) hstep
/-- Per-process snapshot window history used to establish `AfekClientPrefixInv`. -/
def ClientSnapHist {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (α : List (SchedStep n Val)) (t : ℕ) (p : Fin n) : Prop :=
  let run := clientRun C ids α; let snapOf u q := afekClientSnap? (C.phase ((run u).proc q))
  ∀ st, snapOf t p = some st → ∃ embStart ≤ t, snapOf embStart p = some (afekInit m Data) ∧
    (∀ u, embStart ≤ u → u ≤ t → (snapOf u p).isSome = true) ∧
    ∀ w < t, (hw : w < α.length) → (α[w]'hw).proc = p → (run (w + 1)).mem ≠ (run w).mem → w < embStart
/-- First-iteration `inUpdateWrite` tracking clause inside `AfekClientPrefixInv`. -/
def ClientUwHist {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (α : List (SchedStep n Val)) (t : ℕ) (p : Fin n) : Prop :=
  let run := clientRun C ids α; let snapOf u q := afekClientSnap? (C.phase ((run u).proc q))
  C.phase ((run t).proc p) = .inUpdateWrite → ∃ embStart embEnd, embStart < embEnd ∧ embEnd ≤ t ∧
    snapOf embStart p = some (afekInit m Data) ∧ (∀ u, embStart ≤ u → u < embEnd → (snapOf u p).isSome = true) ∧
    (∃ stEnd, snapOf embEnd p = some stEnd ∧ afekStep stEnd = .done (C.writeSnap ((run t).proc p))) ∧
    ∀ w < t, (hw : w < α.length) → (α[w]'hw).proc = p → (run (w + 1)).mem ≠ (run w).mem → w < embStart
/-- Prefix invariant relating client phases, `pid`, `afekSeq`, and embedded snapshots. -/
def AfekClientPrefixInv {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (α : List (SchedStep n Val)) (t : ℕ) : Prop :=
  let run := clientRun C ids α
  (∀ p : Fin n, C.pid ((run t).proc p) = ids p) ∧ (∀ p, ClientSnapHist C ids α t p) ∧
  (∀ p, ClientUwHist C ids α t p) ∧
  (∀ w < t, (hw : w < α.length) → (run (w + 1)).mem ≠ (run w).mem → ∃ r cell,
    (run (w + 1)).mem = Function.update (run w).mem r (some cell) ∧ cell.pid = ids (α[w]'hw).proc ∧
    cell.seq = C.writeSeq ((run (w + 1)).proc (α[w]'hw).proc) ∧ 0 < cell.seq ∧
    C.writeSeq ((run w).proc (α[w]'hw).proc) < cell.seq)
/-- Single-step transition lemma for an `AfekClient` inside a snapshot phase. -/
theorem afekClient_snap_step {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (cfg : MWMRCfg n m S (Option (AfekRegEntry m Data)))
    (act : SchedStep n Val) (q : Fin n) (hqa : act.proc = q) (hop : act.op? = none)
    (hid : C.algo.isIdle (cfg.proc q) = false) {st : AfekSubState m Data} {isUp : Bool}
    (hph : C.phase (cfg.proc q) = if isUp then .inUpdateSnap st else .inCollectSnap st) :
    (stepMWMR C.algo cfg act).mem = cfg.mem ∧ match afekStep st with
      | .readReg r cont => C.phase ((stepMWMR C.algo cfg act).proc q) =
          if isUp then .inUpdateSnap (cont (cfg.mem r)) else .inCollectSnap (cont (cfg.mem r))
      | .localStep next => C.phase ((stepMWMR C.algo cfg act).proc q) =
          if isUp then .inUpdateSnap next else .inCollectSnap next
      | .done snapRes => ∃ s', C.algo.step (cfg.proc q) = .localStep s' ∧
          (stepMWMR C.algo cfg act).proc q = s' ∧ if isUp then C.phase s' = .inUpdateWrite ∧ C.writeSnap s' = snapRes
          else C.phase s' = .inCollectRet ∧ C.retVals s' = C.extractVals snapRes := by
  rw [stepMWMR_active_eq C.algo cfg act q hqa hop hid]; cases isUp with
  | true =>
      have hs := C.step_inUpdateSnap _ _ hph; cases hst : afekStep st <;> rw [hst] at hs
      · obtain ⟨_, hq, hc⟩ := hs; rw [hq]
        exact ⟨update_applyRW_read _ _, by dsimp; rw [Function.update_self, applyRW]; exact (hc _).2.2⟩
      · obtain ⟨s', hq, _, _, hp⟩ := hs; rw [hq]; dsimp; rw [Function.update_self]; exact ⟨rfl, hp⟩
      · obtain ⟨s', hq, _, _, hp, hw⟩ := hs
        exact ⟨by rw [hq], s', hq, by rw [hq]; dsimp; rw [Function.update_self], hp, hw⟩
  | false =>
      have hs := C.step_inCollectSnap _ _ hph; cases hst : afekStep st <;> rw [hst] at hs
      · obtain ⟨_, hq, hc⟩ := hs; rw [hq]
        exact ⟨update_applyRW_read _ _, by dsimp; rw [Function.update_self, applyRW]; exact (hc _).2.2⟩
      · obtain ⟨s', hq, _, _, hp⟩ := hs; rw [hq]; dsimp; rw [Function.update_self]; exact ⟨rfl, hp⟩
      · obtain ⟨s', hq, _, _, hp, hr⟩ := hs
        exact ⟨by rw [hq], s', hq, by rw [hq]; dsimp; rw [Function.update_self], hp, hr⟩
/-- `AfekClientPrefixInv` holds across every prefix `t ≤ α.length` of a valid schedule. -/
theorem afekClient_prefix_inv {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (α : List (SchedStep n Val))
    (hval : ValidSchedFrom C.algo (initMWMRCfg C.algo ids) α) : ∀ t ≤ α.length, AfekClientPrefixInv C ids α t := by
  intro t; induction t with
  | zero => intro _; exact ⟨fun p => C.initState_pid (ids p),
      fun _ _ h => by simp [clientRun, runMWMR, initMWMRCfg, C.initState_phase, afekClientSnap?] at h,
      fun _ h => by simp [clientRun, runMWMR, initMWMRCfg, C.initState_phase] at h, fun _ hw => by omega⟩
  | succ t ih =>
      intro ht; have ht_lt : t < α.length := by omega
      rcases ih (by omega) with ⟨hpid, hsnap, huw, hwr⟩
      set run := clientRun C ids α; set snapOf := fun u p => afekClientSnap? (C.phase ((run u).proc p))
      have htake : run (t + 1) = stepMWMR C.algo (run t) (α[t]'ht_lt) := runMWMR_take_succ ht_lt
      have hen : stepEnabled C.algo (run t) (α[t]'ht_lt) = true := validSchedFrom_stepEnabled_at hval ht_lt
      set q := (α[t]'ht_lt).proc
      have hpr_other : ∀ {p}, p ≠ q → (run (t + 1)).proc p = (run t).proc p := fun hpq =>
        htake ▸ stepMWMR_proc_other C.algo _ _ hpq
      have hw_ext : ∀ {p} (P : ℕ → Prop), (p = q → (run (t + 1)).mem = (run t).mem) →
          (∀ w < t, (hw : w < α.length) → (α[w]'hw).proc = p → (run (w + 1)).mem ≠ (run w).mem → P w) →
          ∀ w < t + 1, (hw : w < α.length) → (α[w]'hw).proc = p → (run (w + 1)).mem ≠ (run w).mem → P w :=
        fun {p} _ hme hf w hw hwa hp hne => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hw)).elim (hf w · hwa hp hne)
          fun heq => by subst heq; by_cases hpq : p = q; exact absurd (hme hpq) hne; exact absurd hp.symm hpq
      have hpid' : ∀ p : Fin n, C.pid ((run (t + 1)).proc p) = ids p := fun p =>
        (htake ▸ (afekClient_step_pid_seq C (run t) (α[t]'ht_lt) p).1) ▸ hpid p
      have hstd : (∀ w < t + 1, (hw : w < α.length) → (run (w + 1)).mem ≠ (run w).mem → ∃ r cell,
            (run (w + 1)).mem = Function.update (run w).mem r (some cell) ∧ cell.pid = ids (α[w]'hw).proc ∧
            cell.seq = C.writeSeq ((run (w + 1)).proc (α[w]'hw).proc) ∧ 0 < cell.seq ∧
            C.writeSeq ((run w).proc (α[w]'hw).proc) < cell.seq) →
          ClientSnapHist C ids α (t + 1) q → ClientUwHist C ids α (t + 1) q → AfekClientPrefixInv C ids α (t + 1) :=
        fun hwr' hqs hqu => ⟨hpid', fun p => if hpq : p = q then hpq ▸ hqs else fun st' hp' => by
            dsimp [ClientSnapHist] at hp'; rw [hpr_other hpq] at hp'; obtain ⟨es, h1, h2, h3, h4⟩ := hsnap p st' hp'
            exact ⟨es, by omega, h2, (fun u hu1 hu2 => (Nat.lt_or_eq_of_le hu2).elim (fun _ => h3 u hu1 (by omega))
              fun heq => by subst heq; dsimp [snapOf, afekClientSnap?]; rw [hpr_other hpq]; exact h3 t h1 le_rfl),
              hw_ext _ (fun h => absurd h hpq) h4⟩,
          fun p => if hpq : p = q then hpq ▸ hqu else fun hp' => by
            dsimp [ClientUwHist] at *; rw [hpr_other hpq] at hp' ⊢; obtain ⟨es, ee, h1, _, h3, h4, h5, h6⟩ := huw p hp'
            exact ⟨es, ee, h1, by omega, h3, h4, h5, hw_ext _ (fun h => absurd h hpq) h6⟩, hwr'⟩
      have hstd_eq : (run (t + 1)).mem = (run t).mem → ClientSnapHist C ids α (t + 1) q →
          ClientUwHist C ids α (t + 1) q → AfekClientPrefixInv C ids α (t + 1) := fun hme => hstd fun w hw hwa hne =>
        (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hw)).elim (hwr w · hwa hne) (fun heq => absurd (heq ▸ hme) hne)
      have hfresh_snap : (run (t + 1)).mem = (run t).mem → snapOf (t + 1) q = some (afekInit m Data) →
          AfekClientPrefixInv C ids α (t + 1) := fun hme hsn => hstd_eq hme
        (fun _ _ => ⟨t + 1, le_rfl, hsn,
          (fun u _ _ => by dsimp [snapOf] at hsn ⊢; rw [show u = t + 1 by omega, hsn]; rfl),
          hw_ext _ (fun _ => hme) (fun _ _ _ _ _ => by omega)⟩)
        fun hx => by dsimp [snapOf] at hsn; rw [hx] at hsn; cases hsn
      have hno_snap : (run (t + 1)).mem = (run t).mem → afekClientSnap? (C.phase ((run (t + 1)).proc q)) = none →
          C.phase ((run (t + 1)).proc q) ≠ .inUpdateWrite → AfekClientPrefixInv C ids α (t + 1) := fun hme hns hnuw =>
        hstd_eq hme (fun _ h => by dsimp [snapOf] at h; rw [hns] at h; cases h) (fun h => absurd h hnuw)
      rcases hop : (α[t]'ht_lt).op? with _ | op
      · have hid := stepEnabled_none_not_isIdle hen hop
        have hstep_rw := stepMWMR_active_eq C.algo (run t) (α[t]'ht_lt) q rfl hop hid
        have hsnap_arm : ∀ {isUp : Bool} {st},
            C.phase ((run t).proc q) = (if isUp then .inUpdateSnap st else .inCollectSnap st) →
            AfekClientPrefixInv C ids α (t + 1) := fun {isUp st} hph_s => by
          have hsn_q : snapOf t q = some st := by dsimp [snapOf, afekClientSnap?]; rw [hph_s]; cases isUp <;> rfl
          have hss := afekClient_snap_step C (run t) (α[t]'ht_lt) q rfl hop hid hph_s; rw [← htake] at hss
          have hkeep : ∀ {st'}, C.phase ((run (t + 1)).proc q) =
              (if isUp then .inUpdateSnap st' else .inCollectSnap st') → AfekClientPrefixInv C ids α (t + 1) :=
            fun hhs => hstd_eq hss.1 (fun _ hsn_next => let ⟨es, hes_le, hes_init, hes_some, hes_w⟩ := hsnap q _ hsn_q
              ⟨es, by omega, hes_init, (fun u hu1 hu2 => (Nat.lt_or_eq_of_le hu2).elim
                (fun _ => hes_some u hu1 (by omega)) fun heq => by
                  subst heq; dsimp [snapOf] at hsn_next ⊢; rw [hsn_next]; rfl),
                hw_ext _ (fun _ => hss.1) hes_w⟩) fun h => by rw [h] at hhs; cases isUp <;> simp at hhs
          cases hst : afekStep st <;> rw [hst] at hss
          · exact hkeep hss.2
          · exact hkeep hss.2
          · obtain ⟨hme, s', _, hq', hph'⟩ := hss; cases isUp
            · simp only [Bool.false_eq_true, ↓reduceIte] at hph'
              exact hno_snap hme (by simp [hq', afekClientSnap?, hph'.1]) (by simp [hq', hph'.1])
            · simp only [↓reduceIte] at hph'; obtain ⟨es, hes_le, hes_init, hes_some, hes_w⟩ := hsnap q st hsn_q
              have hes_lt : es < t := (Nat.lt_or_eq_of_le hes_le).elim id fun heq => by
                dsimp [snapOf] at hes_init hsn_q; rw [heq] at hes_init; rw [hes_init] at hsn_q
                cases hsn_q; exact absurd hst (afekStep_init_ne_done m Data _)
              exact hstd_eq hme (fun _ hp' => by dsimp [snapOf, run] at hp'; rw [hq', hph'.1] at hp'; cases hp')
                fun _ => ⟨es, t, hes_lt, Nat.le_succ t, hes_init, (fun u hu1 hu2 => hes_some u hu1 (by omega)),
                  ⟨st, hsn_q, by rw [hq', hph'.2]; exact hst⟩, hw_ext _ (fun _ => hme) hes_w⟩
        cases hph : C.phase ((run t).proc q) with
        | idle => rw [(afekClient_isIdle_iff C _).2 hph] at hid; cases hid
        | inUpdateSnap _ => exact hsnap_arm (isUp := true) hph
        | inCollectSnap _ => exact hsnap_arm (isUp := false) hph
        | inUpdateWrite =>
            obtain ⟨d, r, s', _, hst_q, _, hseq_s', hph'⟩ := C.step_inUpdateWrite _ hph
            have hq' : (run (t + 1)).proc q = s' := by rw [htake, hstep_rw, hst_q]; dsimp; rw [Function.update_self]
            exact hstd (fun w hw hwa hne => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hw)).elim (hwr w · hwa hne)
                fun hwt => by subst hwt; exact ⟨r, _, by rw [htake, hstep_rw, hst_q]; rfl, hpid q,
                  (by change C.writeSeq ((run w).proc q) + 1 = C.writeSeq ((run (w + 1)).proc q); rw [hq', hseq_s']),
                  Nat.succ_pos _, by change C.writeSeq ((run w).proc q) < C.writeSeq ((run w).proc q) + 1; omega⟩)
              (fun _ hp' => by
                dsimp [snapOf] at hp'; rw [hq'] at hp'; rcases hph' with h | h <;> simp [afekClientSnap?, h] at hp')
              fun hp' => by rw [hq'] at hp'; rcases hph' with h | h <;> simp [h] at hp'
        | inUpdateCheck =>
            obtain ⟨s', hst_q, _, _, hph'⟩ := C.step_inUpdateCheck _ hph
            have hme : (run (t + 1)).mem = (run t).mem := by rw [htake, hstep_rw, hst_q]
            have hq' : (run (t + 1)).proc q = s' := by rw [htake, hstep_rw, hst_q]; simp [Function.update_self]
            exact hph'.elim (fun h => hfresh_snap hme (by simp [snapOf, afekClientSnap?, hq', h]))
              fun h => hno_snap hme (by simp [hq', afekClientSnap?, h]) (by simp [hq', h])
        | inUpdateRet | inCollectRet =>
            obtain ⟨_, s', hst_q, hph', _⟩ := afekClient_ret_step C (by first | exact Or.inl hph | exact Or.inr hph)
            exact hno_snap (by rw [htake, hstep_rw, hst_q])
              (by rw [htake, hstep_rw, hst_q]; simp [afekClientSnap?, Function.update_self, hph'])
              (by rw [htake, hstep_rw, hst_q]; simp [Function.update_self, hph'])
      · have hid := stepEnabled_some_isIdle hen hop; have hph := (afekClient_isIdle_iff C _).1 hid
        have hstep_rw := stepMWMR_invoke_eq C.algo (run t) (α[t]'ht_lt) q op rfl hop hid
        refine hfresh_snap (by rw [htake, hstep_rw]) ?_
        dsimp [snapOf]; rw [show (run (t + 1)).proc q = C.algo.invoke ((run t).proc q) op from by
          rw [htake, hstep_rw]; simp [Function.update_self]]
        cases op <;> simp [afekClientSnap?,
          (C.invoke_write ((run t).proc q) _ hph).2.2, (C.invoke_collect ((run t).proc q) hph).2.2]
/-- Package a valid `AfekClient` execution into an `AfekTraceModel` instance. -/
noncomputable def afekClient_toTraceModel {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (hids : Function.Injective ids)
    (α : List (SchedStep n Val)) (hval : ValidSchedFrom C.algo (initMWMRCfg C.algo ids) α)
    (hn : 0 < n) : AfekTraceModel n m α.length Data where
  hm := hm; ids := ids; ids_inj := hids; mem u := (clientRun C ids α u).mem
  snapOf u p := afekClientSnap? (C.phase ((clientRun C ids α u).proc p))
  stepProc u := if hu : u < α.length then (α[u]'hu).proc else ⟨0, hn⟩
  mem_zero r := by simp [clientRun, runMWMR, initMWMRCfg, C.initVal_none]
  snap_zero p := by simp [clientRun, runMWMR, initMWMRCfg, afekClientSnap?, C.initState_phase]
  snap_ne t p hp := by
    by_cases ht : t < α.length
    · dsimp only [clientRun]; rw [runMWMR_take_succ ht, stepMWMR_proc_other C.algo _ _ (by simpa [ht] using hp)]
    · dsimp only [clientRun]; rw [List.take_of_length_le (Nat.le_of_not_lt ht), List.take_of_length_le (by omega)]
  step_spec t ht := by
    obtain ⟨hpid_t, _, huw_t, _⟩ := afekClient_prefix_inv C ids α hval t (Nat.le_of_lt ht)
    obtain ⟨_, _, _, hwr_all⟩ := afekClient_prefix_inv C ids α hval α.length le_rfl
    set run := clientRun C ids α; set q := (α[t]'ht).proc
    have hsp : (if hu : t < α.length then (α[t]'hu).proc else ⟨0, hn⟩) = q := by simp [ht, q]
    have htake : run (t + 1) = stepMWMR C.algo (run t) (α[t]'ht) := runMWMR_take_succ ht
    have hen : stepEnabled C.algo (run t) (α[t]'ht) = true := validSchedFrom_stepEnabled_at hval ht
    rcases hop : (α[t]'ht).op? with _ | op
    · have hid := stepEnabled_none_not_isIdle hen hop
      have hstep_rw := stepMWMR_active_eq C.algo (run t) (α[t]'ht) q rfl hop hid
      have hsnap_case : ∀ {st : AfekSubState m Data} {isUp : Bool},
          C.phase ((run t).proc q) = (if isUp then .inUpdateSnap st else .inCollectSnap st) →
          (run (t + 1)).mem = (run t).mem ∧ match afekStep st with
            | .readReg r cont => afekClientSnap? (C.phase ((run (t + 1)).proc q)) = some (cont ((run t).mem r))
            | .localStep next => afekClientSnap? (C.phase ((run (t + 1)).proc q)) = some next
            | .done _ => afekClientSnap? (C.phase ((run (t + 1)).proc q)) = none := fun {st isUp} hph_s => by
        have hss := afekClient_snap_step C (run t) (α[t]'ht) q rfl hop hid hph_s; rw [← htake] at hss
        refine ⟨hss.1, ?_⟩; cases hst : afekStep st <;> rw [hst] at hss
        · rw [hss.2]; cases isUp <;> rfl
        · rw [hss.2]; cases isUp <;> rfl
        · cases isUp <;> [simp only [Bool.false_eq_true, ↓reduceIte] at hss; simp only [↓reduceIte] at hss] <;>
            obtain ⟨s', _, hq', hph', _⟩ := hss.2 <;> simp [hq', afekClientSnap?, hph']
      cases hph : C.phase ((run t).proc q) with
      | idle => rw [(afekClient_isIdle_iff C _).2 hph] at hid; cases hid
      | inUpdateSnap _ => right; have ⟨hm', hsn'⟩ := hsnap_case (isUp := true) hph; rw [hsp, hph]; exact ⟨hm', hsn'⟩
      | inCollectSnap _ => right; have ⟨hm', hsn'⟩ := hsnap_case (isUp := false) hph; rw [hsp, hph]; exact ⟨hm', hsn'⟩
      | inUpdateWrite =>
          left; obtain ⟨d, r, s', _, hst_q, _, hseq_s', hph'⟩ := C.step_inUpdateWrite _ hph
          obtain ⟨es, ee, hlt_ee, hee_le, hes_init, hes_some, ⟨stEnd, hee_sn, hdone⟩, hprev⟩ := huw_t q hph
          have hq'_eq : (run (t + 1)).proc q = s' := by rw [htake, hstep_rw, hst_q]; dsimp; rw [Function.update_self]
          refine ⟨r, ⟨d, C.pid ((run t).proc q), C.writeSeq ((run t).proc q) + 1, C.writeSnap ((run t).proc q)⟩,
            es, ee, (by rw [htake, hstep_rw, hst_q]; rfl), hsp ▸ hpid_t q, (by rw [hsp, hph]; rfl),
            hsp ▸ (by rw [hq'_eq]; rcases hph' with h | h <;> simp [afekClientSnap?, h]), hlt_ee, hee_le,
            hsp ▸ hes_init, (fun u hu1 hu2 => hsp ▸ hes_some u hu1 hu2), ⟨stEnd, hsp ▸ hee_sn, hdone⟩,
            (fun w hw hwp hne => have hwa : w < α.length := by omega
              hprev w hw hwa (by simpa [hsp, hwa] using hwp) hne), fun t₁ ht₁ r₁ c₁ hc1 hn1 hpid1 => ?_⟩
          obtain ⟨r₀, c₀, hupd₀, hpid₀, hseq₀, _⟩ := hwr_all t₁ ht₁ ht₁ (fun heq => hn1 (heq ▸ hc1))
          have hc1_eq : c₁ = c₀ := by
            rw [hupd₀] at hc1; by_cases hr10 : r₁ = r₀ <;>
              [(subst hr10; rw [Function.update_self] at hc1; exact (Option.some.inj hc1).symm);
               (rw [Function.update_of_ne hr10] at hc1; exact absurd hc1 hn1)]
          have hp1_eq : (α[t₁]'ht₁).proc = q := hids (by rw [← hpid₀, ← hc1_eq, hpid1]; exact hpid_t q)
          exact ⟨(fun ht1_lt => by
              dsimp; rw [hc1_eq, hseq₀, hp1_eq]
              exact Nat.lt_succ_of_le
                (afekClient_writeSeq_mono C ids α (Nat.succ_le_of_lt ht1_lt) (Nat.le_of_lt ht) q)),
            fun ht1_eq => by subst ht1_eq; dsimp; rw [hc1_eq, hseq₀, hp1_eq, hq'_eq, hseq_s']⟩
      | inUpdateCheck =>
          right; obtain ⟨_, hst_q, _, _, hph'⟩ := C.step_inUpdateCheck _ hph
          refine ⟨by rw [htake, hstep_rw, hst_q], ?_⟩; rw [hsp, hph]; dsimp [afekClientSnap?]
          rw [htake, hstep_rw, hst_q]; simp only [Function.update_self]; rcases hph' with h | h <;> simp [h]
      | inUpdateRet | inCollectRet =>
          right; obtain ⟨_, s', hst_q, hph', _⟩ :=
            afekClient_ret_step C (by first | exact Or.inl hph | exact Or.inr hph)
          exact ⟨by rw [htake, hstep_rw, hst_q],
            by rw [hsp, hph, htake, hstep_rw, hst_q]; simp [afekClientSnap?, Function.update_self, hph']⟩
    · right; have hid := stepEnabled_some_isIdle hen hop; have hph := (afekClient_isIdle_iff C _).1 hid
      have hstep_rw := stepMWMR_invoke_eq C.algo (run t) (α[t]'ht) q op rfl hop hid
      refine ⟨by rw [htake, hstep_rw], ?_⟩; rw [hsp, hph, htake, hstep_rw]; dsimp [afekClientSnap?]
      rw [Function.update_self]; cases op <;> [rw [(C.invoke_write ((run t).proc q) _ hph).2.2];
        rw [(C.invoke_collect ((run t).proc q) hph).2.2]] <;> simp
private theorem afekClient_snap_nonDone_step {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (sched : ℕ → SchedStep n Val)
    (hval : ValidInfSched C.algo ids sched) (p : Fin n) (u : ℕ) (hpa : (sched u).proc = p) (isUp : Bool)
    (st : AfekSubState m Data)
    (hph : C.phase ((execInf C.algo ids sched u).proc p) = if isUp then .inUpdateSnap st else .inCollectSnap st)
    (hnd : ∀ snapRes, afekStep st ≠ .done snapRes) : ∃ st', C.phase ((execInf C.algo ids sched (u + 1)).proc p) = if
    isUp then .inUpdateSnap st' else .inCollectSnap st' := by
  have hne : C.phase ((execInf C.algo ids sched u).proc p) ≠ .idle := by
    cases isUp <;> simp at hph <;> intro h <;> rw [h] at hph <;> cases hph
  have hop : (sched u).op? = none := by
    rcases hop' : (sched u).op? with _ | _; · rfl
    have := stepEnabled_some_isIdle (validInf_stepEnabled_at hval u) hop'
    rw [hpa, afekClient_isIdle_iff] at this; exact absurd this hne
  have hss := afekClient_snap_step C (execInf C.algo ids sched u) (sched u) p hpa hop
    (Bool.eq_false_iff.2 fun h => hne ((afekClient_isIdle_iff C _).1 h)) hph
  rw [← execInf_succ] at hss; cases hst : afekStep st <;> rw [hst] at hss
  · exact ⟨_, hss.2⟩
  · exact ⟨_, hss.2⟩
  · exact absurd hst (hnd _)
private theorem afekClient_snap_exits {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (hids : Function.Injective ids)
    (sched : ℕ → SchedStep n Val) (hval : ValidInfSched C.algo ids sched) (p : Fin n)
    (hcorr : IsCorrectProc sched p) (t0 : ℕ) (isUp : Bool)
    (hph0 : ∃ st, C.phase ((execInf C.algo ids sched t0).proc p) =
      if isUp then .inUpdateSnap st else .inCollectSnap st) :
    ∃ t ≥ t0, (sched t).proc = p ∧ (sched t).op? = none ∧
      ∃ st, C.phase ((execInf C.algo ids sched t).proc p) = (if isUp then .inUpdateSnap st else .inCollectSnap st) ∧
        ∃ snapRes, afekStep st = .done snapRes := by
  by_contra hno; push Not at hno
  set B := n * (2 * m + 2) + 2 * m + 1; set tSeq := nextStepSeq sched p hcorr t0; set T := tSeq (B + 1) + 1
  have hvalT := validSchedFrom_infPrefix hval T
  set M := afekClient_toTraceModel C ids hids (infPrefix sched T) hvalT (Fin.pos p)
  have htSeq_mono : ∀ j, tSeq j < tSeq (j + 1) := fun j =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.find_spec (hcorr (tSeq j + 1))).1
  have htSeq_le : ∀ {j₁ j₂}, j₁ ≤ j₂ → tSeq j₁ ≤ tSeq j₂ := fun hle => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with | zero => simp | succ d ih => exact le_trans (ih (by omega)) (Nat.le_of_lt (htSeq_mono _))
  have ht0_le : t0 ≤ tSeq 0 := (Nat.find_spec (hcorr t0)).1
  have ht0_b1 : t0 ≤ tSeq (B + 1) := le_trans ht0_le (htSeq_le (Nat.zero_le _))
  have hph_stay : ∀ u, t0 ≤ u → u ≤ tSeq (B + 1) → ∃ st, C.phase ((execInf C.algo ids sched u).proc p) =
      if isUp then .inUpdateSnap st else .inCollectSnap st := fun u hu1 hu2 => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu1; induction d with | zero => simpa using hph0 | succ d ih =>
      obtain ⟨st, hph_u⟩ := ih (by omega) (by omega); rw [← Nat.add_assoc]
      by_cases hpa : (sched (t0 + d)).proc = p
      · have hop : (sched (t0 + d)).op? = none := by
          rcases hop' : (sched (t0 + d)).op? with _ | _; · rfl
          have := stepEnabled_some_isIdle (validInf_stepEnabled_at hval (t0 + d)) hop'
          rw [hpa, afekClient_isIdle_iff] at this; cases isUp <;> simp_all
        exact afekClient_snap_nonDone_step C ids sched hval p (t0 + d) hpa isUp st hph_u
          (hno (t0 + d) (by omega) hpa hop st hph_u)
      · rw [execInf_succ, stepMWMR_proc_other C.algo _ _ (Ne.symm hpa)]; exact ⟨st, hph_u⟩
  obtain ⟨st0, hph0_st⟩ := hph0
  obtain ⟨es, hes_le, hes_init, hes_some, _⟩ := (afekClient_prefix_inv C ids (infPrefix sched T) hvalT t0
      (by rw [infPrefix_length]; omega)).2.1 p st0 (by
    dsimp [ClientSnapHist, clientRun]; rw [infPrefix_take_eq sched (by omega), ← execInf_eq_runMWMR]
    cases isUp <;> simp [hph0_st, afekClientSnap?])
  have hwf := afekTrace_waitFree_steps M p (t_start := es) (t_end := tSeq (B + 1))
    (by rw [infPrefix_length]; omega) (by omega) hes_init (fun u hu1 hu2 => by
      change (afekClientSnap? (C.phase
        ((runMWMR C.algo (initMWMRCfg C.algo ids) ((infPrefix sched T).take u)).proc p))).isSome = true
      rw [infPrefix_take_eq sched (by omega), ← execInf_eq_runMWMR]; by_cases hut0 : u ≤ t0
      · have h1 := hes_some u hu1 hut0; dsimp [clientRun] at h1
        rwa [infPrefix_take_eq sched (by omega), ← execInf_eq_runMWMR] at h1
      · obtain ⟨_, hph_u⟩ := hph_stay u (by omega) hu2; cases isUp <;> simp [hph_u, afekClientSnap?])
  have hsub : (Finset.range (B + 1)).image tSeq ⊆ {u ∈ Finset.Ico es (tSeq (B + 1)) | M.stepProc u = p} := by
    intro u hu; rcases Finset.mem_image.1 hu with ⟨j, hj, rfl⟩; rw [Finset.mem_range] at hj
    have h1 := htSeq_le (Nat.lt_succ_iff.1 hj); have h2 := htSeq_mono B; have h3 := htSeq_le (Nat.zero_le j)
    have hlt_inf : tSeq j < (infPrefix sched T).length := by rw [infPrefix_length]; omega
    refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
    rw [show M.stepProc (tSeq j) = ((infPrefix sched T)[tSeq j]'hlt_inf).proc by
        dsimp [M, afekClient_toTraceModel]; split_ifs; rfl, infPrefix_getElem sched (T := T) (by omega)]
    cases j with | zero => exact (Nat.find_spec (hcorr t0)).2 | succ j => exact (Nat.find_spec (hcorr (tSeq j + 1))).2
  have hle_fin := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun j₁ j₂ heq => by_contra fun hne => by
    rcases Nat.lt_or_gt_of_ne hne with h | h <;>
      [have _ := lt_of_lt_of_le (htSeq_mono j₁) (htSeq_le h);
       have _ := lt_of_lt_of_le (htSeq_mono j₂) (htSeq_le h)] <;> omega), Finset.card_range] at hle_fin; omega
/-- Process state remains constant until its next scheduled step in `sched`. -/
theorem afekClient_proc_until_next {n m : ℕ} {Val S V : Type} (A : SWMRAlgo m Val S V) (ids : Fin n → ℕ)
    (sched : ℕ → SchedStep n Val) (p : Fin n) (hcorr : IsCorrectProc sched p) (t1 : ℕ) :
    (execInf A ids sched (Nat.find (hcorr t1))).proc p = (execInf A ids sched t1).proc p := by
  set t2 := Nat.find (hcorr t1); obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.find_spec (hcorr t1)).1
  have hstay : ∀ k ≤ d, (execInf A ids sched (t1 + k)).proc p = (execInf A ids sched t1).proc p := fun k => by
    induction k with | zero => intro _; simp | succ k ih =>
      intro _; have hne : (sched (t1 + k)).proc ≠ p := fun hp => Nat.find_min (hcorr t1) (by omega) ⟨by omega, hp⟩
      rw [← Nat.add_assoc, execInf_succ, stepMWMR_proc_other A _ _ (Ne.symm hne)]; exact ih (by omega)
  change (execInf A ids sched t2).proc p = _; rw [show t2 = t1 + d from hd]; exact hstay d le_rfl
/-- A correct process in a non-idle phase eventually takes a `op? = none` step. -/
theorem afekClient_nextStep_active {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (sched : ℕ → SchedStep n Val)
    (hval : ValidInfSched C.algo ids sched) (p : Fin n) (hcorr : IsCorrectProc sched p) (t1 : ℕ)
    (hne : C.phase ((execInf C.algo ids sched t1).proc p) ≠ .idle) : ∃ t2 ≥ t1, (sched t2).proc = p ∧ (sched t2).op?
    = none ∧ C.algo.isIdle ((execInf C.algo ids sched t2).proc p) = false ∧ (execInf C.algo ids sched t2).proc p =
    (execInf C.algo ids sched t1).proc p := by
  set t2 := Nat.find (hcorr t1); have ht2_p := (Nat.find_spec (hcorr t1)).2
  have hproc2 := afekClient_proc_until_next C.algo ids sched p hcorr t1
  have hid2 : C.algo.isIdle ((execInf C.algo ids sched t2).proc p) = false := by
    rw [hproc2]; exact Bool.eq_false_iff.2 fun h => hne ((afekClient_isIdle_iff C _).1 h)
  have hop2 : (sched t2).op? = none := by
    rcases hop' : (sched t2).op? with _ | _; · rfl
    have h := stepEnabled_some_isIdle (validInf_stepEnabled_at hval t2) hop'; rw [ht2_p, hid2] at h; cases h
  exact ⟨t2, (Nat.find_spec (hcorr t1)).1, ht2_p, hop2, hid2, hproc2⟩
/-- A correct process executing an embedded `afekStep` snapshot eventually reaches `.done`. -/
theorem afekClient_snap_finishes {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type} (C : AfekClient m hm Val Data S)
    (ids : Fin n → ℕ) (hids : Function.Injective ids) (sched : ℕ → SchedStep n Val)
    (hval : ValidInfSched C.algo ids sched) (p : Fin n) (hcorr : IsCorrectProc sched p) (t0 : ℕ) (isUp : Bool)
    {st : AfekSubState m Data}
    (hph0 : C.phase ((execInf C.algo ids sched t0).proc p) = if isUp then .inUpdateSnap st else .inCollectSnap st) :
    ∃ t ≥ t0 + 1, C.phase ((execInf C.algo ids sched t).proc p) = if isUp then .inUpdateWrite else .inCollectRet
    := by
  obtain ⟨t1, ht1, ht1_p, ht1_op, st1, hph1, _, hdone⟩ :=
    afekClient_snap_exits C ids hids sched hval p hcorr t0 isUp ⟨st, hph0⟩
  have hid1 : C.algo.isIdle ((execInf C.algo ids sched t1).proc p) = false := Bool.eq_false_iff.2 fun h => by
    have hi := (afekClient_isIdle_iff C _).1 h; rw [hi] at hph1; cases isUp <;> cases hph1
  have hss := afekClient_snap_step C (execInf C.algo ids sched t1) (sched t1) p ht1_p ht1_op hid1 hph1
  rw [hdone, ← execInf_succ] at hss; obtain ⟨_, _, hq', hph'⟩ := hss.2; refine ⟨t1 + 1, by omega, ?_⟩
  cases isUp <;> [simp only [Bool.false_eq_true, ↓reduceIte] at hph' ⊢;
    simp only [↓reduceIte] at hph' ⊢] <;> rw [hq', hph'.1]
/-- A correct `AfekClient` inside `Collect()` eventually returns `.collectRes`. -/
theorem afekClient_inCollect_returns {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (hids : Function.Injective ids)
    (sched : ℕ → SchedStep n Val) (hval : ValidInfSched C.algo ids sched) (p : Fin n)
    (hcorr : IsCorrectProc sched p) (t0 : ℕ)
    (hcol : C.phase ((execInf C.algo ids sched t0).proc p) = .inCollectRet ∨
      ∃ st, C.phase ((execInf C.algo ids sched t0).proc p) = .inCollectSnap st) :
    ∃ t ≥ t0, (sched t).proc = p ∧ (sched t).op? = none ∧
      C.algo.isIdle ((execInf C.algo ids sched t).proc p) = false ∧
      ∃ vals nextIdle, C.algo.step ((execInf C.algo ids sched t).proc p) = .returnOp (.collectRes vals) nextIdle := by
  let G : Prop := ∃ t ≥ t0, (sched t).proc = p ∧ (sched t).op? = none ∧
    C.algo.isIdle ((execInf C.algo ids sched t).proc p) = false ∧
    ∃ vals nextIdle, C.algo.step ((execInf C.algo ids sched t).proc p) = .returnOp (.collectRes vals) nextIdle
  have ret_step : ∀ t1, t0 ≤ t1 → C.phase ((execInf C.algo ids sched t1).proc p) = .inCollectRet → G :=
    fun t1 ht1 hph1 => by
    obtain ⟨t2, _, ht2_p, hop2, hid2, hproc2⟩ :=
      afekClient_nextStep_active C ids sched hval p hcorr t1 (fun h => by rw [h] at hph1; cases hph1)
    obtain ⟨s', hstep2, _⟩ := C.step_inCollectRet ((execInf C.algo ids sched t2).proc p) (by rw [hproc2]; exact hph1)
    exact ⟨t2, by omega, ht2_p, hop2, hid2, _, s', hstep2⟩
  rcases hcol with hret | ⟨st, hsn⟩
  · exact ret_step t0 le_rfl hret
  · obtain ⟨t1, ht1, hph1⟩ := afekClient_snap_finishes C ids hids sched hval p hcorr t0 false hsn
    exact ret_step t1 (by omega) hph1
private theorem afekClient_oneShot_waitFree {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (hone : ∀ s, C.phase s ≠ .inUpdateCheck) : WaitFree n m C.algo := by
  intro ids hids sched hval p hcorr t0
  let G : Prop := ∃ t ≥ t0, (sched t).proc = p ∧ (sched t).op? = none ∧
    C.algo.isIdle ((execInf C.algo ids sched t).proc p) = false ∧
    ∃ resp nextIdle, C.algo.step ((execInf C.algo ids sched t).proc p) = .returnOp resp nextIdle
  have hfin : ∀ t1, t0 ≤ t1 → C.phase ((execInf C.algo ids sched t1).proc p) = .inUpdateRet → G := fun t1 ht1 hph1 => by
    obtain ⟨t2, _, ht2_p, hop2, hid2, hproc2⟩ :=
      afekClient_nextStep_active C ids sched hval p hcorr t1 (fun h => by rw [h] at hph1; cases hph1)
    obtain ⟨s', hst2, _⟩ := C.step_inUpdateRet ((execInf C.algo ids sched t2).proc p) (by rw [hproc2]; exact hph1)
    exact ⟨t2, by omega, ht2_p, hop2, hid2, _, s', hst2⟩
  have hwr : ∀ t1, t0 ≤ t1 → C.phase ((execInf C.algo ids sched t1).proc p) = .inUpdateWrite → G := fun t1 _ hph1 => by
    obtain ⟨t2, _, ht2_p, hop2, hid2, hproc2⟩ :=
      afekClient_nextStep_active C ids sched hval p hcorr t1 (fun h => by rw [h] at hph1; cases hph1)
    obtain ⟨_, _, s', _, hst2, _, _, hph'⟩ :=
      C.step_inUpdateWrite ((execInf C.algo ids sched t2).proc p) (by rw [hproc2]; exact hph1)
    exact hfin (t2 + 1) (by omega) (by
      rw [execInf_succ, stepMWMR_active_eq C.algo _ _ p ht2_p hop2 hid2, hst2]; dsimp; rw [Function.update_self]
      exact hph'.elim (fun h => absurd h (hone _)) id)
  have hcol : ∀ t1, t0 ≤ t1 → (C.phase ((execInf C.algo ids sched t1).proc p) = .inCollectRet ∨
      ∃ st, C.phase ((execInf C.algo ids sched t1).proc p) = .inCollectSnap st) → G := fun t1 ht1 h =>
    let ⟨t, _, hp, hop, hid, _, ni, hst⟩ := afekClient_inCollect_returns C ids hids sched hval p hcorr t1 h
    ⟨t, by omega, hp, hop, hid, _, ni, hst⟩
  cases hph0 : C.phase ((execInf C.algo ids sched t0).proc p) with
  | idle =>
      set ti := Nat.find (hcorr t0); have hti := Nat.find_spec (hcorr t0)
      have hph_ti : C.phase ((execInf C.algo ids sched ti).proc p) = .idle := by
        rw [afekClient_proc_until_next C.algo ids sched p hcorr t0]; exact hph0
      have hid_ti := (afekClient_isIdle_iff C _).2 hph_ti
      rcases hop_ti : (sched ti).op? with _ | op
      · have := stepEnabled_none_not_isIdle (validInf_stepEnabled_at hval ti) hop_ti
        rw [hti.2, hid_ti] at this; cases this
      · have hsucc : C.phase ((execInf C.algo ids sched (ti + 1)).proc p) =
            C.phase (C.algo.invoke ((execInf C.algo ids sched ti).proc p) op) := by
          rw [execInf_succ, stepMWMR_invoke_eq C.algo _ _ p op hti.2 hop_ti hid_ti]; dsimp; rw [Function.update_self]
        cases op with
        | write v => obtain ⟨t1, ht1, hph1⟩ := afekClient_snap_finishes C ids hids sched hval p hcorr (ti + 1) true
                       (by rw [hsucc]; exact (C.invoke_write _ v hph_ti).2.2); exact hwr t1 (by omega) hph1
        | collect => obtain ⟨t, _, hr⟩ := hcol (ti + 1) (by omega)
                       (Or.inr ⟨_, by rw [hsucc]; exact (C.invoke_collect _ hph_ti).2.2⟩); exact ⟨t, by omega, hr⟩
  | inUpdateSnap st => obtain ⟨t1, ht1, hph1⟩ := afekClient_snap_finishes C ids hids sched hval p hcorr t0 true hph0
                       exact hwr t1 (by omega) hph1
  | inUpdateWrite => exact hwr t0 le_rfl hph0 | inUpdateCheck => exact absurd hph0 (hone _)
  | inUpdateRet => exact hfin t0 le_rfl hph0
  | inCollectSnap st => exact hcol t0 le_rfl (Or.inr ⟨st, hph0⟩) | inCollectRet => exact hcol t0 le_rfl (Or.inl hph0)

-- In-flight collect tracking clause in `TraceClientCollectInv`.
/-- In-flight `Collect()` linearization tracking predicate inside `TraceClientCollectInv`. -/
def ClientCollectInflight {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (α : List (SchedStep n Val))
    (t : ℕ) (p : Fin n) (rec : HighOpRecord n Val) : Prop :=
  let s := (runTrace C.algo (initTraceState C.algo ids) (α.take t)).cfg.proc p
  rec.op = .collect → C.phase s = .inCollectRet →
    ∃ τ, rec.startStep ≤ τ ∧ τ ≤ t ∧
      C.retVals s = C.extractVals (fun r => Option.map AfekRegEntry.val
        ((runMWMR C.algo (initMWMRCfg C.algo ids) (α.take τ)).mem r))
/-- Completed `Collect()` linearization specification inside `TraceClientCollectInv`. -/
abbrev CollectCompletedSpec {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (α : List (SchedStep n Val))
    (t : ℕ) (c : HighOpRecord n Val) : Prop :=
  c.op = .collect → ∃ ec vals, c.endStep = some ec ∧ c.resp = some (.collectRes vals) ∧
    c.startStep ≤ ec ∧ ec < t ∧ ∃ τ, c.startStep ≤ τ ∧ τ ≤ ec ∧
      vals = C.extractVals (fun r => Option.map AfekRegEntry.val ((clientRun C ids α τ).mem r))
/-- Trace validity predicate linking `HighOpRecord` start/end steps to schedule steps. -/
abbrev TraceOpRecordValid {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (α : List (SchedStep n Val))
    (t : ℕ) (w : HighOpRecord n Val) : Prop :=
  ∃ hs : w.startStep < α.length, w.startStep < t ∧
    (α[w.startStep]'hs).proc = w.proc ∧ (α[w.startStep]'hs).op? = some w.op ∧
    ∀ ew, w.endStep = some ew → ∃ he : ew < α.length, w.startStep < ew ∧ ew < t ∧
      (α[ew]'he).proc = w.proc ∧ (α[ew]'he).op? = none ∧
      ∃ resp ni, C.algo.step ((clientRun C ids α ew).proc w.proc) = .returnOp resp ni

-- Invariant for proving linearizability of `Collect()` on any `AfekClient`.
/-- Trace invariant used to prove linearizability of `Collect()` on any `AfekClient`. -/
def TraceClientCollectInv {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (α : List (SchedStep n Val)) (t : ℕ) : Prop :=
  let tr := clientTrace C ids α t
  tr.stepIdx = t ∧ (∀ p : Fin n, C.algo.isIdle (tr.cfg.proc p) = true ↔ tr.inflight p = none) ∧
  (∀ p rec, tr.inflight p = some rec → rec.proc = p ∧ rec.endStep = none ∧ rec.resp = none ∧
    rec.startStep < t ∧ (rec.op = .collect ↔ C.algo.opKind (tr.cfg.proc p) = some false)) ∧
  (∀ p rec, tr.inflight p = some rec → ClientCollectInflight C ids α t p rec) ∧
  (∀ c ∈ tr.completed, CollectCompletedSpec C ids α t c) ∧
  (∀ t0 < t, ∀ (ht0 : t0 < α.length) v, (α[t0]'ht0).op? = some (.write v) → ∃ w,
    (w ∈ tr.completed ∨ tr.inflight w.proc = some w) ∧
    w.proc = (α[t0]'ht0).proc ∧ w.op = .write v ∧ w.startStep = t0) ∧
  (∀ w, (w ∈ tr.completed ∨ ∃ p, tr.inflight p = some w) → TraceOpRecordValid C ids α t w)

-- Proof that `TraceClientCollectInv` holds along all prefixes `t ≤ α.length`.
/-- `TraceClientCollectInv` holds at every prefix `t ≤ α.length` of a valid schedule. -/
theorem traceClientCollectInv_holds {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (hids : Function.Injective ids) (hn : 0 < n)
    (α : List (SchedStep n Val)) (hval : ValidSchedFrom C.algo (initMWMRCfg C.algo ids) α) :
    ∀ t ≤ α.length, TraceClientCollectInv C ids α t := by
  intro t; induction t with
  | zero => intro _; exact ⟨rfl,
      (by simp [clientTrace, runTrace, initTraceState, initMWMRCfg, afekClient_isIdle_iff, C.initState_phase]),
      (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by omega), fun _ hw => by rcases hw with h | ⟨_, h⟩ <;> cases h⟩
  | succ t ih =>
      intro ht; have ht_lt : t < α.length := by omega
      rcases ih (by omega) with ⟨hidx, hid_iff, hinf_base, hinf_col, hcomp, hwf_f, hwf_b⟩
      set tr := clientTrace C ids α t; set act := α[t]'ht_lt; set q := act.proc
      have htr_next : clientTrace C ids α (t + 1) = stepTrace C.algo tr act := by
        dsimp only [clientTrace]; rw [List.take_add_one, List.getElem?_eq_getElem ht_lt,
          Option.toList_some, runTrace_append]; rfl
      have hcfg_eq : tr.cfg = clientRun C ids α t := runTrace_cfg C.algo (initTraceState C.algo ids) (α.take t)
      have hen : stepEnabled C.algo tr.cfg act = true := hcfg_eq ▸ validSchedFrom_stepEnabled_at hval ht_lt
      have hcomp_stay : ∀ c ∈ tr.completed, CollectCompletedSpec C ids α (t + 1) c := fun c hc hcol =>
        let ⟨ec, vals, h1, h2, h3, _, τ, h5, h6, h7⟩ := hcomp c hc hcol; ⟨ec, vals, h1, h2, h3, by omega, τ, h5, h6, h7⟩
      have hwf_b_lift : ∀ {w}, (w ∈ tr.completed ∨ ∃ p, tr.inflight p = some w) →
          TraceOpRecordValid C ids α (t + 1) w := fun {w} hw => let ⟨hs, _, h2, h3, h4⟩ := hwf_b w hw
        ⟨hs, by omega, h2, h3, fun ew hew => let ⟨he, ha, _, hc, hd, hr⟩ := h4 ew hew; ⟨he, ha, by omega, hc, hd, hr⟩⟩
      have hbuild : ∀ (inf' : Fin n → Option (HighOpRecord n Val)) (comp' : List (HighOpRecord n Val)),
          stepTrace C.algo tr act = ⟨stepMWMR C.algo tr.cfg act, t + 1, inf', comp'⟩ →
          (∀ {p}, p ≠ q → inf' p = tr.inflight p) →
          (C.algo.isIdle ((stepMWMR C.algo tr.cfg act).proc q) = true ↔ inf' q = none) →
          (∀ rec, inf' q = some rec → rec.proc = q ∧ rec.endStep = none ∧ rec.resp = none ∧ rec.startStep < t + 1 ∧
            (rec.op = .collect ↔ C.algo.opKind ((stepMWMR C.algo tr.cfg act).proc q) = some false)) →
          (∀ rec, inf' q = some rec → ClientCollectInflight C ids α (t + 1) q rec) →
          (∀ c ∈ comp', CollectCompletedSpec C ids α (t + 1) c) →
          (∀ t0 < t + 1, ∀ (ht0 : t0 < α.length) v, (α[t0]'ht0).op? = some (.write v) → ∃ w,
            (w ∈ comp' ∨ inf' w.proc = some w) ∧ w.proc = (α[t0]'ht0).proc ∧ w.op = .write v ∧ w.startStep = t0) →
          (∀ w, (w ∈ comp' ∨ ∃ p, inf' p = some w) → TraceOpRecordValid C ids α (t + 1) w) →
          TraceClientCollectInv C ids α (t + 1) := fun inf' comp' hs hoth hqid hqb hqc hcomp' hfw' hbw' => by
        dsimp only [TraceClientCollectInv]; rw [htr_next, hs]; dsimp only
        refine ⟨rfl, (fun p => if hpq : p = q then hpq ▸ hqid else by
            rw [stepMWMR_proc_other C.algo tr.cfg act hpq, hoth hpq]; exact hid_iff p),
          (fun p rec h => if hpq : p = q then by subst hpq; exact hqb rec h else by
            rw [hoth hpq] at h; obtain ⟨h1, h2, h3, _, h5⟩ := hinf_base p rec h
            rw [stepMWMR_proc_other C.algo tr.cfg act hpq]; exact ⟨h1, h2, h3, by omega, h5⟩),
          (fun p rec h => if hpq : p = q then by subst hpq; exact hqc rec h else fun hcol hph => by
            rw [hoth hpq] at h; dsimp only [ClientCollectInflight] at *; rw [← htr_next] at *
            have hpr : (clientTrace C ids α (t + 1)).cfg.proc p = tr.cfg.proc p :=
              htr_next ▸ hs ▸ stepMWMR_proc_other C.algo tr.cfg act hpq
            rw [hpr] at hph ⊢; obtain ⟨τ, h1, h2, h3⟩ := hinf_col p rec h hcol hph; exact ⟨τ, h1, by omega, h3⟩),
          hcomp', hfw', hbw'⟩
      rcases hop : act.op? with _ | op
      · have hid_f : C.algo.isIdle (tr.cfg.proc q) = false := stepEnabled_none_not_isIdle hen hop
        have hstep_rw := stepMWMR_active_eq C.algo tr.cfg act q rfl hop hid_f
        have hsome_q : (C.algo.opKind (tr.cfg.proc q)).isSome := by
          cases hk : C.algo.opKind (tr.cfg.proc q) <;> simp [SWMRAlgo.isIdle, hk] at hid_f ⊢
        have hfw_stay : ∀ t0 < t + 1, ∀ (ht0 : t0 < α.length) v, (α[t0]'ht0).op? = some (.write v) → ∃ w,
            (w ∈ tr.completed ∨ tr.inflight w.proc = some w) ∧ w.proc = (α[t0]'ht0).proc ∧ w.op = .write v ∧
            w.startStep = t0 := fun t0 ht0 ht0' v hv => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 ht0)).elim
          (hwf_f t0 · ht0' v hv) fun heq => by subst heq; rw [hv] at hop; cases hop
        have hnonret : (∀ r ni, C.algo.step (tr.cfg.proc q) ≠ .returnOp r ni) →
            (∀ rec, tr.inflight q = some rec → ClientCollectInflight C ids α (t + 1) q rec) →
            TraceClientCollectInv C ids α (t + 1) := fun hnr hq_col => by
          have hs_tr : stepTrace C.algo tr act = ⟨stepMWMR C.algo tr.cfg act, t + 1, tr.inflight, tr.completed⟩ := by
            unfold stepTrace; rw [hop, hid_f, hidx]; dsimp; cases hst : C.algo.step (tr.cfg.proc q) with
            | memOp _ _ _ | localStep _ => rfl | returnOp r ni => exact absurd hst (hnr r ni)
          have hkind' : C.algo.opKind ((stepMWMR C.algo tr.cfg act).proc q) = C.algo.opKind (tr.cfg.proc q) := by
            rw [hstep_rw]; cases hst : C.algo.step (tr.cfg.proc q) with
            | memOp _ _ _ => dsimp; rw [Function.update_self]; exact C.algo.memOp_kind _ _ _ _ _ hsome_q hst
            | localStep _ => dsimp; rw [Function.update_self]; exact C.algo.localStep_kind _ _ hsome_q hst
            | returnOp r ni => exact absurd hst (hnr r ni)
          exact hbuild tr.inflight tr.completed hs_tr (fun _ => rfl)
            (by simp [show C.algo.isIdle ((stepMWMR C.algo tr.cfg act).proc q) = false by
              rw [SWMRAlgo.isIdle, hkind']; exact hid_f,
              show tr.inflight q ≠ none from fun hx => by have := (hid_iff q).2 hx; rw [hid_f] at this; cases this])
            (fun rec h =>
              let ⟨h1, h2, h3, _, h5⟩ := hinf_base q rec h; by rw [hkind']; exact ⟨h1, h2, h3, by omega, h5⟩)
            hq_col hcomp_stay hfw_stay fun _ hw => hwf_b_lift hw
        have hret_branch : (C.phase (tr.cfg.proc q) = .inUpdateRet ∨ C.phase (tr.cfg.proc q) = .inCollectRet) →
            TraceClientCollectInv C ids α (t + 1) := fun hret => by
          rcases hinf_q_some : tr.inflight q with _ | rec_q
          · exact False.elim (by have := (hid_iff q).2 hinf_q_some; rw [hid_f] at this; cases this)
          · obtain ⟨resp, nextIdle, hst_act, _, hr_kind⟩ := afekClient_ret_step C hret
            have hs_tr : stepTrace C.algo tr act = ⟨stepMWMR C.algo tr.cfg act, t + 1,
                Function.update tr.inflight q none,
                tr.completed ++ [⟨rec_q.proc, rec_q.op, rec_q.startStep, some t, some resp⟩]⟩ := by
              unfold stepTrace; rw [hop, hid_f, hst_act, hinf_q_some, hidx]
            have hk := C.algo.return_kind (tr.cfg.proc q) resp nextIdle hsome_q hst_act
            refine hbuild _ _ hs_tr (fun hpq => Function.update_of_ne hpq _ tr.inflight)
              (by rw [hstep_rw, hst_act]; dsimp
                  rw [Function.update_self, Function.update_self, SWMRAlgo.isIdle, hk.1]; simp)
              (fun _ h => by simp at h) (fun _ h => by simp at h)
              (fun c hc hcol => (List.mem_append.1 hc).elim (hcomp_stay c · hcol) fun h1 => by
                rcases List.mem_singleton.1 h1 with rfl; rcases hr_kind with ⟨hph, rfl⟩ | ⟨hph, rfl⟩
                · rcases (C.opKind_collect_iff _).1 (((hinf_base q rec_q hinf_q_some).2.2.2.2).1 hcol) with
                    he | ⟨_, he⟩ <;> rw [hph] at he <;> cases he
                · obtain ⟨τ, h1, h2, h3⟩ := hinf_col q rec_q hinf_q_some hcol hph
                  exact ⟨t, C.retVals (tr.cfg.proc q), rfl, rfl,
                    Nat.le_of_lt (hinf_base q rec_q hinf_q_some).2.2.2.1, Nat.lt_succ_self t, τ, h1, h2, h3⟩)
              (fun t0 ht0 ht0' v hv => let ⟨w, hw, h3, h4, h5⟩ := hfw_stay t0 ht0 ht0' v hv
                hw.elim (fun h => ⟨w, Or.inl (List.mem_append.2 (Or.inl h)), h3, h4, h5⟩) fun h =>
                  if hwp : w.proc = q then by rw [hwp, hinf_q_some] at h; cases h; exact ⟨_,
                    Or.inl (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))), h3, h4, h5⟩
                  else ⟨w, Or.inr (by rw [Function.update_of_ne hwp]; exact h), h3, h4, h5⟩)
              fun w hw => hw.elim
                (fun hwc => (List.mem_append.1 hwc).elim (fun h0 => hwf_b_lift (Or.inl h0)) fun h1 => by
                  rw [List.mem_singleton.1 h1]; obtain ⟨hs, h1, h2, h3, _⟩ := hwf_b rec_q (Or.inr ⟨q, hinf_q_some⟩)
                  exact ⟨hs, Nat.lt_trans h1 (Nat.lt_succ_self t), h2, h3, fun ew hew => by
                    cases hew; exact ⟨ht_lt, h1, Nat.lt_succ_self t, (hinf_base q rec_q hinf_q_some).1.symm, hop,
                      resp, nextIdle, by rw [← hcfg_eq, (hinf_base q rec_q hinf_q_some).1]; exact hst_act⟩⟩)
                fun ⟨p, hwi⟩ => if hpq : p = q then by subst hpq; simp at hwi
                  else by rw [Function.update_of_ne hpq] at hwi; exact hwf_b_lift (Or.inr ⟨p, hwi⟩)
        have hrun_t1 : (clientTrace C ids α (t + 1)).cfg = stepMWMR C.algo tr.cfg act := (runTrace_cfg C.algo _ _).trans
          (by rw [runMWMR_take_succ ht_lt]; exact congrArg (fun x => stepMWMR C.algo x act) hcfg_eq.symm)
        cases hph : C.phase (tr.cfg.proc q) with
        | idle => rw [(afekClient_isIdle_iff C _).2 hph] at hid_f; cases hid_f
        | inUpdateSnap _ | inUpdateWrite | inUpdateCheck =>
            exact hnonret (fun _ _ => afekClient_nonret_step C (by rw [hph]; simp) (by rw [hph]; simp)
                (by rw [hph]; simp)) fun rec h hr =>
              ((C.opKind_collect_iff _).1 (((hinf_base q rec h).2.2.2.2).1 hr)).elim
                (by rw [hph]; simp) fun ⟨_, e⟩ => by rw [hph] at e; cases e
        | inCollectSnap st =>
            have hss := afekClient_snap_step C tr.cfg act q rfl hop hid_f (isUp := false) hph
            exact hnonret (fun _ _ => afekClient_nonret_step C (by rw [hph]; simp) (by rw [hph]; simp)
                (by rw [hph]; simp)) fun rec h _ hph_ret => by
              cases hst_af : afekStep st <;> rw [hst_af] at hss <;>
                try (rw [hrun_t1, hss.2] at hph_ret; cases hph_ret)
              obtain ⟨_, s', _, hq'_cfg, _, hrv'⟩ := hss
              have hsn_t : afekClientSnap? (C.phase ((clientRun C ids α t).proc q)) = some st := by
                rw [← hcfg_eq]; simp [afekClientSnap?, hph]
              obtain ⟨es, hes_le, hes_init, hes_some, _⟩ :=
                (afekClient_prefix_inv C ids α hval t (by omega)).2.1 q st hsn_t
              obtain ⟨hs_len, _, hs_p, hs_op, _⟩ := hwf_b rec (Or.inr ⟨q, h⟩)
              have hlt_es : rec.startStep < es := by_contra fun hle => by
                push Not at hle; have hsm := hes_some rec.startStep (by omega) (by omega)
                have hid_s := stepEnabled_some_isIdle (validSchedFrom_stepEnabled_at hval hs_len) hs_op
                rw [hs_p, (hinf_base q rec h).1, afekClient_isIdle_iff] at hid_s
                dsimp only [clientRun] at hsm; simp [hid_s, afekClientSnap?] at hsm
              obtain ⟨τ, _, _, hτeq⟩ := afekTrace_linearizable (afekClient_toTraceModel C ids hids α hval hn)
                t q es (by omega) hes_le hes_init hes_some st _ hsn_t hst_af
              refine ⟨τ, by omega, by omega, ?_⟩
              rw [show (clientTrace C ids α (t + 1)).cfg.proc q = s' from by rw [hrun_t1, hq'_cfg], hrv']
              congr 1; funext r; exact hτeq r
        | inUpdateRet | inCollectRet => exact hret_branch (by first | exact Or.inl hph | exact Or.inr hph)
      · have hid_t := stepEnabled_some_isIdle hen hop; have hph := (afekClient_isIdle_iff C _).1 hid_t
        have hs_tr : stepTrace C.algo tr act = ⟨stepMWMR C.algo tr.cfg act, t + 1,
            Function.update tr.inflight q (some ⟨q, op, t, none, none⟩), tr.completed⟩ := by
          unfold stepTrace; rw [hop, hid_t, hidx]
        have hstep_rw := stepMWMR_invoke_eq C.algo tr.cfg act q op rfl hop hid_t
        have hid' : C.algo.isIdle ((stepMWMR C.algo tr.cfg act).proc q) = false := by
          rw [hstep_rw]; dsimp; rw [Function.update_self]; exact C.algo.invoke_not_idle _ op hid_t
        refine hbuild _ _ hs_tr (fun hpq => Function.update_of_ne hpq _ tr.inflight)
          (by simp [hid', Function.update_self]) (fun rec h => by
            rw [Function.update_self] at h; cases h; refine ⟨rfl, rfl, rfl, Nat.lt_succ_self t, ?_⟩
            rw [hstep_rw]; dsimp; rw [Function.update_self]
            have hk := C.algo.invoke_kind (tr.cfg.proc q) op ((C.opKind_eq_none_iff _).2 hph); cases op <;> simp [hk])
          (fun rec h hcol hph_r => by
            rw [Function.update_self] at h; cases h; have hcol_k : op = .collect := hcol; subst hcol_k
            dsimp only [clientTrace] at htr_next; rw [htr_next, hs_tr, hstep_rw] at hph_r
            dsimp at hph_r; rw [Function.update_self, (C.invoke_collect _ hph).2.2] at hph_r; cases hph_r)
          hcomp_stay (fun t0 ht0 ht0' v hv => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 ht0)).elim
            (fun h1 => let ⟨w, hw, h3, h4, h5⟩ := hwf_f t0 h1 ht0' v hv; hw.elim (fun h => ⟨w, Or.inl h, h3, h4, h5⟩)
              fun h => if hwp : w.proc = q then by rw [hwp, (hid_iff q).1 hid_t] at h; cases h
                else ⟨w, Or.inr (by rw [Function.update_of_ne hwp]; exact h), h3, h4, h5⟩)
            fun heq => by subst heq; rw [hop] at hv; cases hv; exact ⟨⟨q, .write v, t0, none, none⟩,
              Or.inr (by dsimp; rw [Function.update_self]), rfl, rfl, rfl⟩)
          fun w hw => hw.elim (fun hwc => hwf_b_lift (Or.inl hwc)) fun ⟨p, hwi⟩ =>
            if hpq : p = q then by subst hpq; rw [Function.update_self] at hwi; cases hwi; exact ⟨ht_lt,
              Nat.lt_succ_self t, rfl, hop, fun _ h => by cases h⟩
            else by rw [Function.update_of_ne hpq] at hwi; exact hwf_b_lift (Or.inr ⟨p, hwi⟩)

-- Linearizability of `Collect()` for any `AfekClient`.
/-- Any `AfekClient` produces linearizable `Collect()` responses inside `[startStep, endStep]`. -/
theorem afekClient_collect_linearizable {n m : ℕ} {hm : 1 ≤ m} {Val Data S : Type}
    (C : AfekClient m hm Val Data S) (ids : Fin n → ℕ) (hids : Function.Injective ids) (α : List (SchedStep n Val))
    (hval : ValidSchedFrom C.algo (initMWMRCfg C.algo ids) α) (c : HighOpRecord n Val)
    (hc : c ∈ extractOps C.algo ids α) (hcol : c.op = .collect) (ec : ℕ) (vals : List Val)
    (hec : c.endStep = some ec) (hrsp : c.resp = some (.collectRes vals)) : ∃ τ, c.startStep ≤ τ ∧ τ ≤ ec ∧ vals =
    C.extractVals (fun r => Option.map AfekRegEntry.val ((clientRun C ids α τ).mem r)) := by
  have hinv := traceClientCollectInv_holds C ids hids (Fin.pos c.proc) α hval α.length le_rfl
  dsimp only [TraceClientCollectInv, clientTrace] at hinv; rw [List.take_length] at hinv
  obtain ⟨_, _, hinf_base, _, hcomp, _, _⟩ := hinv; dsimp only [extractOps] at hc
  rcases List.mem_append.1 hc with hmem_c | hmem_i
  · obtain ⟨ec', vals', hec', hrsp', _, _, τ, hτ1, hτ2, hτeq⟩ := hcomp c hmem_c hcol
    rw [hec] at hec'; cases hec'; rw [hrsp] at hrsp'; cases hrsp'; exact ⟨τ, hτ1, hτ2, hτeq⟩
  · rw [List.mem_filterMap] at hmem_i; rcases hmem_i with ⟨rec?, hmem_ofFn, hid_rec⟩
    rw [List.mem_ofFn] at hmem_ofFn; rcases hmem_ofFn with ⟨p, rfl⟩
    have hend_none := (hinf_base p c hid_rec).2.1; rw [hec] at hend_none; cases hend_none
private def afekSnapAlgoPhaseToClient {m : ℕ} {Val : Type} : AfekAlgoPhase m Val → AfekClientPhase m Val
  | .idle => .idle | .inUpdateSnap _ st => .inUpdateSnap st | .inUpdateWrite _ _ => .inUpdateWrite
  | .inUpdateRet => .inUpdateRet | .inCollectSnap st => .inCollectSnap st | .inCollectRet _ => .inCollectRet
private def afekSnapAlgo_toClient (m : ℕ) (hm : 1 ≤ m) (Val : Type) :
    AfekClient m hm Val Val (AfekAlgoState m Val) where
  algo := afekSnapAlgo m hm Val; phase s := afekSnapAlgoPhaseToClient s.phase; pid s := s.pid
  writeSeq s := s.writeSeq; retVals s := match s.phase with | .inCollectRet vals => vals | _ => []
  writeData s := match s.phase with | .inUpdateWrite v _ => some v | _ => none
  writeSnap s := match s.phase with | .inUpdateWrite _ emb => emb | _ => fun _ => none
  extractVals := afekExtractLatestVals; initVal_none _ := rfl; initState_pid _ := rfl
  initState_seq _ := rfl; initState_phase _ := rfl
  opKind_eq_none_iff s := by cases hs : s.phase <;> simp [afekSnapAlgo, afekSnapAlgoPhaseToClient, hs]
  opKind_collect_iff s := by cases hs : s.phase <;> simp [afekSnapAlgo, afekSnapAlgoPhaseToClient, hs]
  invoke_write s v h := by
    cases hs : s.phase <;> simp [afekSnapAlgoPhaseToClient, hs] at h; simp [afekSnapAlgo, afekSnapAlgoPhaseToClient]
  invoke_collect s h := by
    cases hs : s.phase <;> simp [afekSnapAlgoPhaseToClient, hs] at h; simp [afekSnapAlgo, afekSnapAlgoPhaseToClient]
  step_inUpdateSnap s st h := by
    cases hs : s.phase <;> simp [afekSnapAlgoPhaseToClient, hs] at h; rename_i v _; cases h
    cases hst : afekStep st with
    | readReg _ cont => exact ⟨fun | .readVal cell => { s with phase := .inUpdateSnap v (cont cell) } | .writeAck => s,
        by simp [afekSnapAlgo, hs, hst], fun cell => by simp [afekSnapAlgoPhaseToClient]⟩
    | localStep next => exact ⟨{ s with phase := .inUpdateSnap v next }, by simp [afekSnapAlgo, hs, hst], rfl, rfl, rfl⟩
    | done sr => exact ⟨{ s with phase := .inUpdateWrite v sr }, by simp [afekSnapAlgo, hs, hst], rfl, rfl, rfl, rfl⟩
  step_inUpdateWrite s h := by
    cases hs : s.phase <;> simp [afekSnapAlgoPhaseToClient, hs] at h
    exact ⟨_, ⟨s.writeSeq % m, Nat.mod_lt _ hm⟩, { s with writeSeq := s.writeSeq + 1, phase := .inUpdateRet },
      rfl, by simp [afekSnapAlgo, hs], rfl, rfl, Or.inr rfl⟩
  step_inUpdateCheck s h := by cases hs : s.phase <;> simp [afekSnapAlgoPhaseToClient, hs] at h
  step_inUpdateRet s h := by
    cases hs : s.phase <;> simp [afekSnapAlgoPhaseToClient, hs] at h
    exact ⟨{ s with phase := .idle }, by simp [afekSnapAlgo, hs], rfl, rfl, rfl⟩
  step_inCollectSnap s st h := by
    cases hs : s.phase <;> simp [afekSnapAlgoPhaseToClient, hs] at h; cases h; cases hst : afekStep st with
    | readReg _ cont => exact ⟨fun | .readVal cell => { s with phase := .inCollectSnap (cont cell) } | .writeAck => s,
        by simp [afekSnapAlgo, hs, hst], fun cell => by simp [afekSnapAlgoPhaseToClient]⟩
    | localStep next => exact ⟨{ s with phase := .inCollectSnap next }, by simp [afekSnapAlgo, hs, hst], rfl, rfl, rfl⟩
    | done sr => exact ⟨{ s with phase := .inCollectRet (afekExtractLatestVals sr) },
        by simp [afekSnapAlgo, hs, hst], rfl, rfl, rfl, rfl⟩
  step_inCollectRet s h := by
    cases hs : s.phase <;> simp [afekSnapAlgoPhaseToClient, hs] at h
    exact ⟨{ s with phase := .idle }, by simp [afekSnapAlgo, hs], rfl, rfl, rfl⟩

/-- Wait-free guarantee for standalone `afekSnapAlgo`: every correct process makes progress. -/
theorem afekSnapAlgo_wait_free (n m : ℕ) (hm : 1 ≤ m) (Val : Type) : WaitFree n m (afekSnapAlgo m hm Val) :=
  afekClient_oneShot_waitFree (afekSnapAlgo_toClient m hm Val) fun s h => by
    cases hs : s.phase <;> simp [afekSnapAlgo_toClient, afekSnapAlgoPhaseToClient, hs] at h

/-- Linearizability of standalone `afekSnapAlgo`: every completed `Collect()` returning `vals`
possesses a linearization instant `τ ∈ [startStep, endStep]` whose register snapshot matches
`vals`. -/
theorem afekSnapAlgo_linearizable (n m : ℕ) (hm : 1 ≤ m) (Val : Type) (ids : Fin n → ℕ)
    (hids : Function.Injective ids) (α : List (SchedStep n Val))
    (hval : ValidSchedFrom (afekSnapAlgo m hm Val) (initMWMRCfg (afekSnapAlgo m hm Val) ids) α)
    (c : HighOpRecord n Val) (hc : c ∈ extractOps (afekSnapAlgo m hm Val) ids α) (hcol : c.op = .collect)
    (ec : ℕ) (vals : List Val) (hec : c.endStep = some ec) (hrsp : c.resp = some (.collectRes vals)) :
    ∃ τ, c.startStep ≤ τ ∧ τ ≤ ec ∧ vals = afekExtractLatestVals (fun r => Option.map AfekRegEntry.val
      ((runMWMR (afekSnapAlgo m hm Val) (initMWMRCfg (afekSnapAlgo m hm Val) ids) (α.take τ)).mem r)) :=
  afekClient_collect_linearizable (afekSnapAlgo_toClient m hm Val) ids hids α hval c hc hcol ec vals hec hrsp


end PNP.ImbsKR17AfekSnapshot
