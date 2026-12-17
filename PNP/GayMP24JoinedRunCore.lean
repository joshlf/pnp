/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24SoloRunEnvCore

/-!
# Joined Solo Runs and the Truncation Contradiction (Lemma 15)

Helper core for Lemma 15 of Gay–Mostéfaoui–Perrin (OPODIS 2024, LIPIcs Vol. 324 Art. 21,
`doi:10.4230/LIPIcs.OPODIS.2024.21`).

Fix a strict `k`-set-agreement algorithm `A` over a compositional, content-neutral broadcast
abstraction `Spec` that admits solo lockstep traces. Each of the first `k + 1` processes, run alone
on `soloATrace`, decides its own distinct proposal after finitely many broadcasts. Given any
admissible trace in which these processes first self-deliver enough of their own broadcasts, and
in which every process is faulty, this file:

1. restricts it to the broadcasts each solo run needs and renames them to the solo messages;
2. interleaves the `k + 1` solo runs along the restricted trace (`joinedRun`), placing each
   process's local steps in fixed-length slots around its broadcast events;
3. proves that `joinedRun` is an admissible strict run of `A` in which `k + 1` distinct values are
   decided, contradicting `k`-agreement (`lemma15_trunc_contradiction`).
-/

set_option autoImplicit false

namespace PNP.GayMP24JoinedRunCore

open PNP.GayMP24CAMPBroadcastCore
open PNP.GayMP24SoloTraceAndStrictCore
open PNP.GayMP24SoloLockstepReductionCore
open PNP.GayMP24SoloRunEnvCore

/-! ## Section 1: Generic Trace Lemmas -/

section GenericTraceLemmas

/-- In an admissible broadcast trace, a given interface step occurs at most once. -/
theorem admissible_step_unique {n : Nat} {Spec : BroadcastSpec n BMsg} {β : BTrace n BMsg}
    (hβ : Spec.Admissible β) {u v : Nat} {st : BStep n BMsg}
    (hu : β.steps u = some st) (hv : β.steps v = some st) : u = v := by
  obtain ⟨q, a⟩ := st
  cases a with
  | invoke m => exact (Spec.well_formed _ hβ).1 u v q q m hu hv
  | ret m => exact (Spec.well_formed _ hβ).2.1 u v q m hu hv
  | deliver f m => exact Spec.bc_no_duplication _ hβ u v q f f m hu hv

/-- No predicate with arbitrarily late witnesses can be mapped injectively into a finite list. -/
theorem not_unbounded_inj_into_list {α : Type} [DecidableEq α] (l : List α) (S : Nat → Prop)
    (hS : ∀ T, ∃ u, T ≤ u ∧ S u) (g : Nat → α) (hg : ∀ u, S u → g u ∈ l)
    (hinj : ∀ u v, S u → S v → g u = g v → u = v) : False := by
  have hbuild : ∀ m, ∃ ts : List Nat, ts.length = m ∧ ts.Nodup ∧ ∀ u ∈ ts, S u := by
    intro m
    induction m with
    | zero => exact ⟨[], rfl, List.nodup_nil, by simp⟩
    | succ m ih =>
      obtain ⟨ts, hlen, hnd, hS'⟩ := ih
      obtain ⟨u, hu, hSu⟩ := hS (listMax ts + 1)
      have hnot : u ∉ ts := fun hm => by have := le_listMax hm; omega
      refine ⟨u :: ts, by simp [hlen], List.nodup_cons.2 ⟨hnot, hnd⟩, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [hx]; exact hSu
      · exact hS' x hx
  obtain ⟨ts, hlen, hnd, hS'⟩ := hbuild (l.length + 1)
  have hnd' : (ts.map g).Nodup :=
    nodup_map_on hnd (fun a ha b hb h => hinj a b (hS' a ha) (hS' b hb) h)
  have hle := nodup_length_le_of_subset hnd' (fun x hx => by
    obtain ⟨u, hu, hux⟩ := List.mem_map.1 hx
    rw [← hux]; exact hg u (hS' u hu))
  simp only [List.length_map] at hle
  omega

/-- All steps of `ρ` strictly before tick `t`, in tick order. -/
def stepsBefore {n : Nat} (ρ : CAMPTrace n) (t : Nat) : List (CAMPStep n) :=
  (List.range t).filterMap ρ

/-- Splitting `stepsBefore` at an intermediate tick. -/
theorem stepsBefore_add {n : Nat} (ρ : CAMPTrace n) (a b : Nat) :
    stepsBefore ρ (a + b) =
      stepsBefore ρ a ++ (List.range b).filterMap (fun d => ρ (a + d)) := by
  simp only [stepsBefore, List.range_add, List.filterMap_append, List.filterMap_map]
  rfl

/-- Extending `stepsBefore` by one tick. -/
theorem stepsBefore_succ {n : Nat} (ρ : CAMPTrace n) (t : Nat) :
    stepsBefore ρ (t + 1) = stepsBefore ρ t ++ (ρ t).toList := by
  simp only [stepsBefore, List.range_succ, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil]
  cases ρ t <;> rfl

/-- Membership in `stepsBefore ρ t` means occurring at some tick before `t`. -/
theorem mem_stepsBefore {n : Nat} {ρ : CAMPTrace n} {t : Nat} {s : CAMPStep n} :
    s ∈ stepsBefore ρ t ↔ ∃ t' < t, ρ t' = some s := by
  simp [stepsBefore]

/-- `stepsBefore ρ (u + 1)` coincides with `filterStepsRange ρ 0 u`. -/
theorem stepsBefore_eq_filterStepsRange {n : Nat} (ρ : CAMPTrace n) (u : Nat) :
    stepsBefore ρ (u + 1) = filterStepsRange ρ 0 u := by
  simp [stepsBefore, filterStepsRange]

/-- Replay lemma: if the `p`-steps of `ρ` before tick `t` replay, in order and without gaps, the
first `τ` steps of a trace `σ` executed entirely by `p`, then filtering `stepsBefore ρ t` to `p`
yields `stepsBefore σ τ`. -/
theorem filter_stepsBefore_eq {n : Nat} (ρ σ : CAMPTrace n) (p : Fin n)
    (f : Nat → Option Nat)
    (hrep : ∀ t τ, f t = some τ → ρ t = σ τ)
    (hσp : ∀ τ s, σ τ = some s → s.proc = p)
    (hσsome : ∀ τ, σ τ ≠ none)
    (hmono : ∀ t t' τ τ', f t = some τ → f t' = some τ' → t < t' → τ < τ') :
    ∀ τ t, f t = some τ → (∀ τ' < τ, ∃ t', f t' = some τ') →
      (∀ t' < t, ∀ s, ρ t' = some s → s.proc = p → ∃ τ', f t' = some τ') →
      (stepsBefore ρ t).filter (fun s => decide (s.proc = p)) = stepsBefore σ τ := by
  have hfun : ∀ t τ τ', f t = some τ → f t = some τ' → τ = τ' := by
    intro t τ τ' h h'; rw [h] at h'; exact Option.some.inj h'
  intro τ
  induction τ with
  | zero =>
    intro t hft _ hpre
    simp only [stepsBefore, List.range_zero, List.filterMap_nil]
    rw [List.filter_eq_nil_iff]
    intro s hs hp
    simp only [decide_eq_true_eq] at hp
    obtain ⟨t', ht', hρ⟩ := (mem_stepsBefore (ρ := ρ)).1 hs
    obtain ⟨τ', hτ'⟩ := hpre t' ht' s hρ hp
    have := hmono t' t τ' 0 hτ' hft ht'
    omega
  | succ τ ih =>
    intro t hft hcov hpre
    obtain ⟨t₀, ht₀⟩ := hcov τ (Nat.lt_succ_self τ)
    have ht₀lt : t₀ < t := by
      by_cases hlt : t₀ < t
      · exact hlt
      · by_cases heq : t₀ = t
        · rw [heq] at ht₀; have := hfun t _ _ ht₀ hft; omega
        · have := hmono t t₀ (τ + 1) τ hft ht₀ (by omega); omega
    have hih := ih t₀ ht₀ (fun τ' hτ' => hcov τ' (by omega))
      (fun t' ht' s hs hp => hpre t' (by omega) s hs hp)
    obtain ⟨c, hc⟩ : ∃ c, t = t₀ + (1 + c) := ⟨t - t₀ - 1, by omega⟩
    rw [hc, stepsBefore_add, List.filter_append, hih, List.range_add, List.filterMap_append,
      List.filter_append, stepsBefore_succ]
    have hσ := hrep t₀ τ ht₀
    have hhead : (List.filterMap (fun d => ρ (t₀ + d)) (List.range 1)).filter
        (fun s => decide (s.proc = p)) = (σ τ).toList := by
      simp only [List.range_one, List.filterMap_cons, List.filterMap_nil, Nat.add_zero, hσ]
      cases hστ : σ τ with
      | none => exact absurd hστ (hσsome τ)
      | some s =>
        have hsp := hσp τ s hστ
        simp [hsp]
    have htail : (List.filterMap (fun d => ρ (t₀ + d))
        (List.map (fun x => 1 + x) (List.range c))).filter (fun s => decide (s.proc = p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s hs hp
      simp only [decide_eq_true_eq] at hp
      simp only [List.filterMap_map, List.mem_filterMap, List.mem_range, Function.comp] at hs
      obtain ⟨d, hd, hρd⟩ := hs
      obtain ⟨τ', hτ'⟩ := hpre (t₀ + (1 + d)) (by omega) s hρd hp
      have h1 := hmono t₀ (t₀ + (1 + d)) τ τ' ht₀ hτ' (by omega)
      have h2 := hmono (t₀ + (1 + d)) (t₀ + (1 + c)) τ' (τ + 1) hτ' (by rw [← hc]; exact hft)
        (by omega)
      omega
    rw [hhead, htail, List.append_nil]

end GenericTraceLemmas

/-! ## Section 2: Fold-Defined Local States -/

section FoldStates

/-- Local state and broadcast counter of `q` obtained by folding its steps before tick `t`. -/
def foldSt {n : Nat} (A : KSAImpl n) (ρ : CAMPTrace n) (t : Nat) (q : Fin n) : A.State × Nat :=
  ksaRunProcSteps A q (stepsBefore ρ t)

/-- Output-step enabledness of `s` against the local state and broadcast counter `sb` of
`s.proc`: the algorithm itself requests every send, broadcast, and decision, broadcasts are tagged
with the next sequence number, and only object `0` is used. -/
def KSAStepEnabled {n : Nat} (A : KSAImpl n) (sb : A.State × Nat) (s : CAMPStep n) : Prop :=
  match s.act with
  | .ksaPropose ksa _ => ksa = 0
  | .send to msg => ∃ nxt, A.nextStep s.proc sb.1 = .send to msg.payload nxt
  | .bcastInvoke msg =>
    msg.id = encodeProcSeq n s.proc sb.2 ∧
      ∃ nxt, A.nextStep s.proc sb.1 = .bcastInvoke msg.payload nxt
  | .ksaDecide ksa val => ksa = 0 ∧ ∃ nxt, A.nextStep s.proc sb.1 = .decide val nxt
  | _ => True

/-- One-tick unfolding of `foldSt`. -/
theorem foldSt_succ {n : Nat} (A : KSAImpl n) (ρ : CAMPTrace n) (t : Nat) (q : Fin n) :
    foldSt A ρ (t + 1) q =
      match ρ t with
      | none => foldSt A ρ t q
      | some s => ksaProcStep A q (foldSt A ρ t q) s := by
  simp only [foldSt, ksaRunProcSteps, stepsBefore_succ, List.foldl_append]
  cases ρ t <;> rfl

/-- Fold-defined states satisfy `KSAImplStrictEvol` as soon as every output step is enabled. -/
theorem foldSt_evol {n : Nat} (A : KSAImpl n) (ρ : CAMPTrace n)
    (hen : ∀ t s, ρ t = some s → KSAStepEnabled A (foldSt A ρ t s.proc) s) :
    KSAImplStrictEvol A ρ (fun t q => (foldSt A ρ t q).1) (fun t q => (foldSt A ρ t q).2) := by
  intro t
  have hsucc := foldSt_succ A ρ t
  dsimp only
  cases hρ : ρ t with
  | none =>
    simp only [hρ] at hsucc
    exact ⟨funext fun q => by rw [hsucc q], funext fun q => by rw [hsucc q]⟩
  | some s =>
    simp only [hρ] at hsucc
    have hE := hen t s hρ
    refine ⟨fun q hq => ?_, ?_⟩
    · rw [hsucc q]
      have hne : s.proc ≠ q := fun h => hq h.symm
      simp [ksaProcStep, hne]
    · rw [hsucc s.proc]
      obtain ⟨p, act⟩ := s
      dsimp only at hE ⊢
      cases act with
      | ksaPropose ksa val => exact ⟨hE, by simp [ksaProcStep], by simp [ksaProcStep]⟩
      | receive sender msg => exact ⟨by simp [ksaProcStep], by simp [ksaProcStep]⟩
      | bcastReturn msg => exact ⟨by simp [ksaProcStep], by simp [ksaProcStep]⟩
      | bcastDeliver sender msg => exact ⟨by simp [ksaProcStep], by simp [ksaProcStep]⟩
      | localStep =>
        refine ⟨?_, ?_⟩
        · simp only [ksaProcStep, ne_eq, not_true_eq_false, ↓reduceIte]
          split <;> rfl
        · simp only [ksaProcStep, ne_eq, not_true_eq_false, ↓reduceIte]
          split <;> simp_all
      | send to msg =>
        obtain ⟨nxt, hns⟩ := hE
        exact ⟨by simp [ksaProcStep, hns], nxt, hns, by simp [ksaProcStep, hns]⟩
      | bcastInvoke msg =>
        obtain ⟨hid, nxt, hns⟩ := hE
        exact ⟨hid, by simp [ksaProcStep, hns], nxt, hns, by simp [ksaProcStep, hns]⟩
      | ksaDecide ksa val =>
        obtain ⟨hk, nxt, hns⟩ := hE
        exact ⟨hk, by simp [ksaProcStep, hns], nxt, hns, by simp [ksaProcStep, hns]⟩

/-- Any strict evolution starting from the initial states agrees with `foldSt`. -/
theorem foldSt_of_evol {n : Nat} {A : KSAImpl n} {ρ : CAMPTrace n}
    {st : Nat → Fin n → A.State} {bseq : Nat → Fin n → Nat}
    (hst0 : st 0 = A.init) (hbseq0 : bseq 0 = fun _ => 0)
    (hevol : KSAImplStrictEvol A ρ st bseq) (t : Nat) (p : Fin n) :
    foldSt A ρ t p = (st t p, bseq t p) := by
  rw [ksaRunProcSteps_of_evol hst0 hbseq0 hevol p t]
  cases t with
  | zero => rfl
  | succ u => simp only [foldSt, stepsBefore_eq_filterStepsRange]

/-- Every step of a strictly evolving run is enabled against the evolving states. -/
theorem stepEnabled_of_evol {n : Nat} {A : KSAImpl n} {ρ : CAMPTrace n}
    {st : Nat → Fin n → A.State} {bseq : Nat → Fin n → Nat}
    (hevol : KSAImplStrictEvol A ρ st bseq) {t : Nat} {s : CAMPStep n} (hρ : ρ t = some s) :
    KSAStepEnabled A (st t s.proc, bseq t s.proc) s := by
  have h := hevol t
  rw [hρ] at h
  obtain ⟨p, act⟩ := s
  dsimp only at h ⊢
  cases act with
  | ksaPropose ksa val => exact h.2.1
  | send to msg => obtain ⟨_, nxt, hns, _⟩ := h.2; exact ⟨nxt, hns⟩
  | bcastInvoke msg => obtain ⟨hid, _, nxt, hns, _⟩ := h.2; exact ⟨hid, nxt, hns⟩
  | ksaDecide ksa val => obtain ⟨hk, _, nxt, hns, _⟩ := h.2; exact ⟨hk, nxt, hns⟩
  | receive _ _ | bcastReturn _ | bcastDeliver _ _ | localStep => trivial

end FoldStates

/-! ## Section 3: Retimed Witness Traces -/

section RetimedWitness

/-- `retimeSyncTrace` preserves `LockstepSelfDelivered`. -/
theorem lockstepSelfDelivered_retime {n : Nat} {M : Type} {β : BTrace n M}
    (hlock : LockstepSelfDelivered β) : LockstepSelfDelivered (retimeSyncTrace β) := by
  intro u₁ u₂ p m₁ m₂ hlt h₁ h₂
  obtain ⟨he₁, hi₁⟩ := retimeSyncTrace_invoke_iff.1 h₁
  obtain ⟨he₂, hi₂⟩ := retimeSyncTrace_invoke_iff.1 h₂
  obtain ⟨td, hlt₁, hlt₂, hd⟩ := hlock (u₁ / 2) (u₂ / 2) p m₁ m₂ (by omega) hi₁ hi₂
  exact ⟨2 * td, by omega, by omega,
    retimeSyncTrace_deliver_iff.2 ⟨by omega, by simpa using hd⟩⟩

/-- Every `ret` of `β` still occurs in `retimeSyncTrace β`. -/
theorem retime_ret_exists {n : Nat} {M : Type} {β : BTrace n M} {tr : Nat} {p : Fin n} {m : M}
    (hr : β.steps tr = some ⟨p, .ret m⟩) :
    ∃ u, (retimeSyncTrace β).steps u = some ⟨p, .ret m⟩ := by
  classical
  by_cases hex : ∃ td, tr < td ∧ β.steps td = some ⟨p, .deliver p m⟩
  · obtain ⟨td, htd, hd⟩ := hex
    refine ⟨2 * td + 1, ?_⟩
    have hodd : (2 * td + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * td + 1) / 2 = td := by omega
    simp [retimeSyncTrace, hdiv, hd]
    exact ⟨tr, htd, hr⟩
  · refine ⟨2 * tr, ?_⟩
    have hev : (2 * tr) % 2 = 0 := by omega
    have hdiv : (2 * tr) / 2 = tr := by omega
    simp [retimeSyncTrace, hev, hdiv, hr, hex]

/-- `retimeSyncTrace` preserves prefix `N`-solo traces. -/
theorem prefixNSolo_retime {n m N : Nat} {M : Type} {β : BTrace n M}
    (h : IsPrefixNSoloTrace β m N) : IsPrefixNSoloTrace (retimeSyncTrace β) m N := by
  obtain ⟨msg, hinj, hbc, hdel, hret, hbef⟩ := h
  refine ⟨msg, hinj, ?_, ?_, ?_, ?_⟩
  · intro i hi t
    obtain ⟨u, hu⟩ := hbc i hi t
    exact ⟨2 * u, retimeSyncTrace_invoke_iff.2 ⟨by omega, by simpa using hu⟩⟩
  · intro i hi t
    obtain ⟨u, hu⟩ := hdel i hi t
    exact ⟨2 * u, retimeSyncTrace_deliver_iff.2 ⟨by omega, by simpa using hu⟩⟩
  · intro i hi t
    obtain ⟨u, hu⟩ := hret i hi t
    exact retime_ret_exists hu
  · intro i j hi t₁ t₂ hne
    obtain ⟨u₁, f₁, hu₁, hlt⟩ := hbef i j hi t₁ t₂ hne
    refine ⟨2 * u₁, f₁, retimeSyncTrace_deliver_iff.2 ⟨by omega, by simpa using hu₁⟩, ?_⟩
    intro u₂ f₂ hu₂
    obtain ⟨he, hd⟩ := retimeSyncTrace_deliver_iff.1 hu₂
    have := hlt _ _ hd
    omega

/-- In `retimeSyncTrace β`, every `ret m` at `p` follows the self-delivery of `m` at `p`. -/
theorem retime_deliver_before_ret {n : Nat} {M : Type} {β : BTrace n M}
    (hnd : BCNoDuplication β) {ur ud : Nat} {p : Fin n} {m : M}
    (hr : (retimeSyncTrace β).steps ur = some ⟨p, .ret m⟩)
    (hd : (retimeSyncTrace β).steps ud = some ⟨p, .deliver p m⟩) : ud < ur := by
  obtain ⟨hev, hd'⟩ := retimeSyncTrace_deliver_iff.1 hd
  rcases retimeSyncTrace_ret_cases hr with ⟨_, hr', hno⟩ | ⟨hodd, hd'', _⟩
  · have hne : ud / 2 ≠ ur / 2 := fun h => by rw [h, hr'] at hd'; cases hd'
    have hle : ud / 2 < ur / 2 := by
      by_cases hlt : ud / 2 < ur / 2
      · exact hlt
      · exact absurd ⟨ud / 2, by omega, hd'⟩ hno
    omega
  · have := hnd _ _ p p p m hd' hd''
    omega

end RetimedWitness

/-! ## Section 4: Joined-Run Data, Hypotheses, and Invocation Order -/

section JoinData

/-- Data of the joined-run construction: the algorithm `A`, the lockstep order `df`, the witness
trace `β0` with its prefix-solo family `msg`, and the decision ticks `td` of the solo runs. -/
structure JoinData (n k : Nat) where
  -- `k + 1` participating processes fit in `n`.
  hkn : k + 1 ≤ n
  -- The `k`-set-agreement algorithm.
  A : KSAImpl n
  -- Lockstep order (`true`: self-delivery before return).
  df : Bool
  -- Number of solo broadcasts per participant in the witness.
  N : Nat
  -- Witness broadcast trace.
  β0 : BTrace n BMsg
  -- Prefix-solo message family of the witness.
  msg : Fin (k + 1) → Fin N → BMsg
  -- Decision tick of each participant's solo run.
  td : Fin (k + 1) → Nat

variable {n k : Nat}

/-- Participant `i` as a process of `CAMP_n`. -/
def JoinData.p (D : JoinData n k) (i : Fin (k + 1)) : Fin n := ⟨i.val, by have := D.hkn; omega⟩

/-- Solo run of participant `i` proposing `i`. -/
def JoinData.solo (D : JoinData n k) (i : Fin (k + 1)) : CAMPTrace n :=
  soloATrace D.A D.df (D.p i) i.val

/-- Solo-run state of participant `i`. -/
def JoinData.sRec (D : JoinData n k) (i : Fin (k + 1)) : Nat → SoloAState D.A.State :=
  soloARec D.A D.df (D.p i) i.val

/-- Number of broadcasts participant `i` completes before deciding in its solo run. -/
def JoinData.Nof (D : JoinData n k) (i : Fin (k + 1)) : Nat := (D.sRec i (D.td i)).bseq

/-- Invocation tick of participant `i`'s `s`-th solo broadcast. -/
noncomputable def JoinData.sTick (D : JoinData n k) (i : Fin (k + 1)) (s : Nat) : Nat :=
  soloInvTick D.A D.df (D.p i) i.val s

/-- Participant `i`'s `s`-th solo broadcast message. -/
noncomputable def JoinData.smsg (D : JoinData n k) (i : Fin (k + 1)) (s : Nat) : BMsg :=
  ⟨encodeProcSeq n (D.p i) s, soloPay D.A D.df (D.p i) i.val s⟩

/-- The `r`-th interface event (`r < 3`) of a lockstep broadcast of `m` by `p`: invocation, then
self-delivery and return in the order fixed by `df`. -/
def evStep (p : Fin n) (df : Bool) (m : BMsg) (r : Nat) : BStep n BMsg :=
  ⟨p, match r with
    | 0 => .invoke m
    | 1 => if df then .deliver p m else .ret m
    | _ => if df then .ret m else .deliver p m⟩

/-- The `r`-th interface event of participant `i`'s `s`-th solo broadcast. -/
noncomputable def JoinData.sb (D : JoinData n k) (i : Fin (k + 1)) (s r : Nat) : BStep n BMsg :=
  evStep (D.p i) D.df (D.smsg i s) r

/-- Hypotheses of the joined-run construction. -/
structure JoinHyp (Spec : BroadcastSpec n BMsg) (D : JoinData n k) : Prop where
  -- The witness is admitted.
  adm : Spec.Admissible D.β0
  -- Every process is faulty in the witness.
  corr : D.β0.correct = fun _ => False
  -- The witness is lockstep self-delivered.
  lock : LockstepSelfDelivered D.β0
  -- Order of return and self-delivery in the witness, matching `df`.
  pat : ∀ ur ud p m, D.β0.steps ur = some ⟨p, .ret m⟩ →
    D.β0.steps ud = some ⟨p, .deliver p m⟩ → if D.df then ud < ur else ur < ud
  -- The prefix-solo family is injective.
  minj : ∀ i₁ t₁ i₂ t₂, D.msg i₁ t₁ = D.msg i₂ t₂ → i₁ = i₂ ∧ t₁ = t₂
  -- Each family message is broadcast by its owner.
  minv : ∀ i t, ∃ u, D.β0.steps u = some ⟨D.p i, .invoke (D.msg i t)⟩
  -- Each family message is self-delivered by its owner.
  mdel : ∀ i t, ∃ u, D.β0.steps u = some ⟨D.p i, .deliver (D.p i) (D.msg i t)⟩
  -- Each family message returns at its owner.
  mret : ∀ i t, ∃ u, D.β0.steps u = some ⟨D.p i, .ret (D.msg i t)⟩
  -- Each participant self-delivers its family before any other participant's family message.
  mbef : ∀ i j t₁ t₂, j ≠ i → D.β0.DeliversBefore (D.p i) (D.msg i t₁) (D.msg j t₂)
  -- Decision ticks are positive.
  tdpos : ∀ i, 0 < D.td i
  -- Participant `i` decides `i` at `td i` in its solo run.
  tddec : ∀ i, D.solo i (D.td i) = some ⟨D.p i, .ksaDecide 0 i.val⟩
  -- No broadcast is open at the decision tick.
  tdph : ∀ i, (D.sRec i (D.td i)).bphase = 0
  -- The solo run decides only at `td i`.
  tduniq : ∀ i t q ksa w, D.solo i t = some ⟨q, .ksaDecide ksa w⟩ → t = D.td i
  -- The witness has strictly more solo broadcasts than each solo run needs.
  hN : ∀ i, D.Nof i < D.N

/-- Tick `u` of the witness invokes a family message of participant `i`. -/
def famInv (D : JoinData n k) (i : Fin (k + 1)) (u : Nat) : Prop :=
  ∃ t : Fin D.N, D.β0.steps u = some ⟨D.p i, .invoke (D.msg i t)⟩

open Classical in
/-- Number of family invocations of participant `i` strictly before tick `u`. -/
noncomputable def famCnt (D : JoinData n k) (i : Fin (k + 1)) : Nat → Nat
  | 0 => 0
  | u + 1 => famCnt D i u + if famInv D i u then 1 else 0

open Classical in
/-- Invocation tick of family message `msg i t`. -/
noncomputable def invT (D : JoinData n k) (i : Fin (k + 1)) (t : Fin D.N) : Nat :=
  if h : ∃ u, D.β0.steps u = some ⟨D.p i, .invoke (D.msg i t)⟩ then Classical.choose h else 0

/-- Invocation rank of family message `msg i t` among participant `i`'s family. -/
noncomputable def famIdx (D : JoinData n k) (i : Fin (k + 1)) (t : Fin D.N) : Nat :=
  famCnt D i (invT D i t)

open Classical in
/-- Participant `i`'s family message of invocation rank `s`. -/
noncomputable def ordM (D : JoinData n k) (i : Fin (k + 1)) (s : Nat) : BMsg :=
  if h : ∃ t, famIdx D i t = s then D.msg i (Classical.choose h) else ⟨0, 0⟩

variable {Spec : BroadcastSpec n BMsg} {D : JoinData n k}

private theorem famCnt_mono {i : Fin (k + 1)} {u v : Nat} (h : u ≤ v) : famCnt D i u ≤ famCnt D i v := by
  induction v with
  | zero => rw [show u = 0 by omega]; exact Nat.le_refl _
  | succ v ih =>
    by_cases huv : u ≤ v
    · have := ih huv; simp only [famCnt]; omega
    · rw [show u = v + 1 by omega]; exact Nat.le_refl _

private theorem famCnt_lt {i : Fin (k + 1)} {u v : Nat} (hf : famInv D i u) (h : u < v) :
    famCnt D i u < famCnt D i v := by
  have h1 : famCnt D i (u + 1) = famCnt D i u + 1 := by simp [famCnt, hf]
  have h2 := famCnt_mono (D := D) (i := i) (show u + 1 ≤ v by omega)
  omega

private theorem famCnt_down {i : Fin (k + 1)} :
    ∀ v c, famCnt D i v = c + 1 → ∃ u < v, famInv D i u ∧ famCnt D i u = c := by
  intro v
  induction v with
  | zero => intro c h; simp [famCnt] at h
  | succ v ih =>
    intro c h
    by_cases hf : famInv D i v
    · simp only [famCnt, hf, ↓reduceIte] at h
      exact ⟨v, by omega, hf, by omega⟩
    · simp only [famCnt, hf, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨u, hu, hfu, hcu⟩ := ih c h
      exact ⟨u, by omega, hfu, hcu⟩

private theorem invT_spec (H : JoinHyp Spec D) (i : Fin (k + 1)) (t : Fin D.N) :
    D.β0.steps (invT D i t) = some ⟨D.p i, .invoke (D.msg i t)⟩ := by
  have hex := H.minv i t
  simp only [invT, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private theorem invT_unique (H : JoinHyp Spec D) {i : Fin (k + 1)} {t : Fin D.N} {u : Nat} {q : Fin n}
    (h : D.β0.steps u = some ⟨q, .invoke (D.msg i t)⟩) : u = invT D i t :=
  (Spec.well_formed _ H.adm).1 _ _ _ _ _ h (invT_spec H i t)

private theorem invoke_owner (H : JoinHyp Spec D) {i : Fin (k + 1)} {t : Fin D.N} {u : Nat} {q : Fin n}
    (h : D.β0.steps u = some ⟨q, .invoke (D.msg i t)⟩) : q = D.p i := by
  have hu := invT_unique H h
  rw [hu, invT_spec H i t] at h
  injection h with hs
  exact (congrArg BStep.proc hs).symm

private theorem invT_inj (H : JoinHyp Spec D) {i : Fin (k + 1)} {t t' : Fin D.N}
    (h : invT D i t = invT D i t') : t = t' := by
  have h1 := invT_spec H i t
  rw [h, invT_spec H i t'] at h1
  injection h1 with hs
  have ha := congrArg BStep.act hs
  injection ha with hm
  exact (H.minj i t' i t hm).2.symm

private theorem famIdx_lt_of (H : JoinHyp Spec D) {i : Fin (k + 1)} {t t' : Fin D.N}
    (h : invT D i t < invT D i t') : famIdx D i t < famIdx D i t' :=
  famCnt_lt ⟨t, invT_spec H i t⟩ h

private theorem invT_lt_of (H : JoinHyp Spec D) {i : Fin (k + 1)} {t t' : Fin D.N}
    (h : famIdx D i t < famIdx D i t') : invT D i t < invT D i t' := by
  by_cases hlt : invT D i t < invT D i t'
  · exact hlt
  · by_cases heq : invT D i t = invT D i t'
    · rw [invT_inj H heq] at h; omega
    · have := famIdx_lt_of H (show invT D i t' < invT D i t by omega); omega

private theorem famIdx_inj (H : JoinHyp Spec D) {i : Fin (k + 1)} {t t' : Fin D.N}
    (h : famIdx D i t = famIdx D i t') : t = t' := by
  by_cases heq : invT D i t = invT D i t'
  · exact invT_inj H heq
  · by_cases hlt : invT D i t < invT D i t'
    · have := famIdx_lt_of H hlt; omega
    · have := famIdx_lt_of H (show invT D i t' < invT D i t by omega); omega

private theorem famIdx_down (H : JoinHyp Spec D) {i : Fin (k + 1)} {t : Fin D.N} {c : Nat}
    (h : famIdx D i t = c + 1) : ∃ t', famIdx D i t' = c := by
  obtain ⟨u, _, ⟨t', ht'⟩, hc⟩ := famCnt_down (D := D) (i := i) _ c h
  refine ⟨t', ?_⟩
  dsimp only [famIdx]
  rw [← invT_unique H ht']
  exact hc

private theorem famIdx_all (H : JoinHyp Spec D) (i : Fin (k + 1)) :
    ∀ s, s ≤ D.Nof i → ∃ t, famIdx D i t = s := by
  have hbig : ∃ t, D.Nof i ≤ famIdx D i t := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ t, famIdx D i t < D.Nof i := fun t =>
      Nat.lt_of_not_le (fun hle => hno ⟨t, hle⟩)
    have hnd : ((List.finRange D.N).map (famIdx D i)).Nodup :=
      nodup_map_on (List.nodup_finRange D.N) (fun a _ b _ h => famIdx_inj H h)
    have hle := nodup_nat_lt_length_le (D.Nof i) _ hnd (fun x hx => by
      obtain ⟨t, _, htx⟩ := List.mem_map.1 hx
      rw [← htx]; exact hall t)
    simp only [List.length_map, List.length_finRange] at hle
    have := H.hN i
    omega
  obtain ⟨t₀, ht₀⟩ := hbig
  have hdown : ∀ d, d ≤ famIdx D i t₀ → ∃ t, famIdx D i t = famIdx D i t₀ - d := by
    intro d
    induction d with
    | zero => intro _; exact ⟨t₀, rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨t, ht⟩ := ih (by omega)
      exact famIdx_down H (c := famIdx D i t₀ - (d + 1)) (by rw [ht]; omega)
  intro s hs
  obtain ⟨t, ht⟩ := hdown (famIdx D i t₀ - s) (by omega)
  exact ⟨t, by rw [ht]; omega⟩

private theorem ordM_spec (H : JoinHyp Spec D) {i : Fin (k + 1)} {s : Nat} (hs : s ≤ D.Nof i) :
    ∃ t, famIdx D i t = s ∧ ordM D i s = D.msg i t := by
  have hex := famIdx_all H i s hs
  refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
  simp only [ordM, hex, ↓reduceDIte]

private theorem ordM_inj (H : JoinHyp Spec D) {i i' : Fin (k + 1)} {s s' : Nat}
    (hs : s ≤ D.Nof i) (hs' : s' ≤ D.Nof i') (h : ordM D i s = ordM D i' s') :
    i = i' ∧ s = s' := by
  obtain ⟨t, ht, hm⟩ := ordM_spec H hs
  obtain ⟨t', ht', hm'⟩ := ordM_spec H hs'
  rw [hm, hm'] at h
  obtain ⟨hi, htt⟩ := H.minj _ _ _ _ h
  subst hi
  rw [← ht, ← ht', htt]
  exact ⟨rfl, rfl⟩

end JoinData

/-! ## Section 5: Event Ticks of the Ordered Family -/

section EventTicks

variable {n k : Nat} {Spec : BroadcastSpec n BMsg} {D : JoinData n k}

open Classical in
/- Invocation tick of `ordM D i s` in the witness. -/
private noncomputable def ivT (D : JoinData n k) (i : Fin (k + 1)) (s : Nat) : Nat :=
  if h : ∃ u, D.β0.steps u = some ⟨D.p i, .invoke (ordM D i s)⟩ then Classical.choose h else 0

open Classical in
/- Self-delivery tick of `ordM D i s` in the witness. -/
private noncomputable def dlT (D : JoinData n k) (i : Fin (k + 1)) (s : Nat) : Nat :=
  if h : ∃ u, D.β0.steps u = some ⟨D.p i, .deliver (D.p i) (ordM D i s)⟩ then
    Classical.choose h else 0

open Classical in
/- Return tick of `ordM D i s` in the witness. -/
private noncomputable def rtT (D : JoinData n k) (i : Fin (k + 1)) (s : Nat) : Nat :=
  if h : ∃ u, D.β0.steps u = some ⟨D.p i, .ret (ordM D i s)⟩ then Classical.choose h else 0

/- Tick of the `r`-th lockstep event of `ordM D i s` in the witness. -/
private noncomputable def vT (D : JoinData n k) (i : Fin (k + 1)) (s r : Nat) : Nat :=
  match r with
  | 0 => ivT D i s
  | 1 => if D.df then dlT D i s else rtT D i s
  | _ => if D.df then rtT D i s else dlT D i s

private theorem ivT_spec (H : JoinHyp Spec D) {i : Fin (k + 1)} {s : Nat} (hs : s ≤ D.Nof i) :
    D.β0.steps (ivT D i s) = some ⟨D.p i, .invoke (ordM D i s)⟩ := by
  have hex : ∃ u, D.β0.steps u = some ⟨D.p i, .invoke (ordM D i s)⟩ := by
    obtain ⟨t, _, hm⟩ := ordM_spec H hs; rw [hm]; exact H.minv i t
  simp only [ivT, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private theorem dlT_spec (H : JoinHyp Spec D) {i : Fin (k + 1)} {s : Nat} (hs : s ≤ D.Nof i) :
    D.β0.steps (dlT D i s) = some ⟨D.p i, .deliver (D.p i) (ordM D i s)⟩ := by
  have hex : ∃ u, D.β0.steps u = some ⟨D.p i, .deliver (D.p i) (ordM D i s)⟩ := by
    obtain ⟨t, _, hm⟩ := ordM_spec H hs; rw [hm]; exact H.mdel i t
  simp only [dlT, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private theorem rtT_spec (H : JoinHyp Spec D) {i : Fin (k + 1)} {s : Nat} (hs : s ≤ D.Nof i) :
    D.β0.steps (rtT D i s) = some ⟨D.p i, .ret (ordM D i s)⟩ := by
  have hex : ∃ u, D.β0.steps u = some ⟨D.p i, .ret (ordM D i s)⟩ := by
    obtain ⟨t, _, hm⟩ := ordM_spec H hs; rw [hm]; exact H.mret i t
  simp only [rtT, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private theorem vT_spec (H : JoinHyp Spec D) {i : Fin (k + 1)} {s r : Nat} (hs : s ≤ D.Nof i)
    (hr : r < 3) : D.β0.steps (vT D i s r) = some (evStep (D.p i) D.df (ordM D i s) r) := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · exact ivT_spec H hs
  · cases hdf : D.df <;> simp only [vT, evStep, hdf, Bool.false_eq_true, ↓reduceIte]
    · exact rtT_spec H hs
    · exact dlT_spec H hs
  · cases hdf : D.df <;> simp only [vT, evStep, hdf, Bool.false_eq_true, ↓reduceIte]
    · exact dlT_spec H hs
    · exact rtT_spec H hs

private theorem ivT_strict (H : JoinHyp Spec D) {i : Fin (k + 1)} {s s' : Nat} (hlt : s < s')
    (hs' : s' ≤ D.Nof i) : ivT D i s < ivT D i s' := by
  obtain ⟨t, ht, hm⟩ := ordM_spec H (show s ≤ D.Nof i by omega)
  obtain ⟨t', ht', hm'⟩ := ordM_spec H hs'
  have h1 := ivT_spec H (show s ≤ D.Nof i by omega)
  have h2 := ivT_spec H hs'
  rw [hm] at h1; rw [hm'] at h2
  rw [invT_unique H h1, invT_unique H h2]
  exact invT_lt_of H (by rw [ht, ht']; exact hlt)

private theorem ivT_lt_dlT (H : JoinHyp Spec D) {i : Fin (k + 1)} {s : Nat} (hs : s ≤ D.Nof i) :
    ivT D i s < dlT D i s := by
  obtain ⟨t', ht', hinv⟩ := Spec.bc_validity _ H.adm _ _ _ _ (dlT_spec H hs)
  have := (Spec.well_formed _ H.adm).1 _ _ _ _ _ hinv (ivT_spec H hs)
  omega

private theorem ivT_lt_rtT (H : JoinHyp Spec D) {i : Fin (k + 1)} {s : Nat} (hs : s ≤ D.Nof i) :
    ivT D i s < rtT D i s := by
  obtain ⟨t', ht', hinv⟩ := (Spec.well_formed _ H.adm).2.2.1 _ _ _ (rtT_spec H hs)
  have := (Spec.well_formed _ H.adm).1 _ _ _ _ _ hinv (ivT_spec H hs)
  omega

private theorem rtT_lt_next (H : JoinHyp Spec D) {i : Fin (k + 1)} {s : Nat}
    (hs : s + 1 ≤ D.Nof i) : rtT D i s < ivT D i (s + 1) := by
  obtain ⟨tr, h1, h2, hret⟩ := (Spec.well_formed _ H.adm).2.2.2 _ _ _ _ _
    (ivT_strict H (show s < s + 1 by omega) hs) (ivT_spec H (by omega)) (ivT_spec H hs)
  have := (Spec.well_formed _ H.adm).2.1 _ _ _ _ hret (rtT_spec H (by omega))
  omega

private theorem dlT_lt_next (H : JoinHyp Spec D) {i : Fin (k + 1)} {s : Nat}
    (hs : s + 1 ≤ D.Nof i) : dlT D i s < ivT D i (s + 1) := by
  obtain ⟨td, h1, h2, hdel⟩ := H.lock _ _ _ _ _
    (ivT_strict H (show s < s + 1 by omega) hs) (ivT_spec H (by omega)) (ivT_spec H hs)
  have := Spec.bc_no_duplication _ H.adm _ _ _ _ _ _ hdel (dlT_spec H (by omega))
  omega

private theorem pat_ticks (H : JoinHyp Spec D) {i : Fin (k + 1)} {s : Nat} (hs : s ≤ D.Nof i) :
    if D.df then dlT D i s < rtT D i s else rtT D i s < dlT D i s :=
  H.pat _ _ _ _ (rtT_spec H hs) (dlT_spec H hs)

private theorem vT_succ (H : JoinHyp Spec D) {i : Fin (k + 1)} (e : Nat)
    (he : e + 1 < 3 * D.Nof i) : vT D i (e / 3) (e % 3) < vT D i ((e + 1) / 3) ((e + 1) % 3) := by
  have hs : e / 3 < D.Nof i := by omega
  have hpat := pat_ticks H (show e / 3 ≤ D.Nof i by omega)
  rcases (by omega : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2) with h | h | h
  · have h1 : (e + 1) / 3 = e / 3 := by omega
    have h2 : (e + 1) % 3 = 1 := by omega
    rw [h, h1, h2]
    have := ivT_lt_dlT H (show e / 3 ≤ D.Nof i by omega)
    have := ivT_lt_rtT H (show e / 3 ≤ D.Nof i by omega)
    cases hdf : D.df <;> simp only [vT, hdf, Bool.false_eq_true, ↓reduceIte] <;> omega
  · have h1 : (e + 1) / 3 = e / 3 := by omega
    have h2 : (e + 1) % 3 = 2 := by omega
    rw [h, h1, h2]
    cases hdf : D.df <;> simp only [vT, hdf, Bool.false_eq_true, ↓reduceIte] at hpat ⊢ <;> omega
  · have h1 : (e + 1) / 3 = e / 3 + 1 := by omega
    have h2 : (e + 1) % 3 = 0 := by omega
    rw [h, h1, h2]
    have := rtT_lt_next H (show e / 3 + 1 ≤ D.Nof i by omega)
    have := dlT_lt_next H (show e / 3 + 1 ≤ D.Nof i by omega)
    cases hdf : D.df <;> simp only [vT, hdf, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem vT_strict (H : JoinHyp Spec D) {i : Fin (k + 1)} {e e' : Nat} (hlt : e < e')
    (he' : e' < 3 * D.Nof i) : vT D i (e / 3) (e % 3) < vT D i (e' / 3) (e' % 3) := by
  induction e' with
  | zero => omega
  | succ e' ih =>
    have hstep := vT_succ H e' he'
    by_cases heq : e = e'
    · rw [heq]; exact hstep
    · exact Nat.lt_trans (ih (by omega) (by omega)) hstep

/-- Lexicographic comparison of lockstep events of one participant. -/
private theorem vT_lt (H : JoinHyp Spec D) {i : Fin (k + 1)} {s r s' r' : Nat}
    (hr : r < 3) (hr' : r' < 3) (hs' : s' < D.Nof i) (hlt : 3 * s + r < 3 * s' + r') :
    vT D i s r < vT D i s' r' := by
  have h := vT_strict H (i := i) hlt (by omega)
  have e1 : (3 * s + r) / 3 = s := by omega
  have e2 : (3 * s + r) % 3 = r := by omega
  have e3 : (3 * s' + r') / 3 = s' := by omega
  have e4 : (3 * s' + r') % 3 = r' := by omega
  rw [e1, e2, e3, e4] at h
  exact h

/-- Every lockstep event of participant `i` precedes every delivery at `i` of another
participant's family message. -/
private theorem vT_lt_cross (H : JoinHyp Spec D) {i j : Fin (k + 1)} (hji : j ≠ i) {s r : Nat}
    (hs : s < D.Nof i) (hr : r < 3) {t₂ : Fin D.N} {u : Nat} {f : Fin n}
    (hu : D.β0.steps u = some ⟨D.p i, .deliver f (D.msg j t₂)⟩) : vT D i s r < u := by
  have hdl : ∀ s', s' ≤ D.Nof i → dlT D i s' < u := by
    intro s' hs'
    obtain ⟨t, _, hm⟩ := ordM_spec H hs'
    obtain ⟨t1, f1, h1, hlt⟩ := H.mbef i j t t₂ hji
    have := hlt u f hu
    have heq := Spec.bc_no_duplication _ H.adm _ _ _ _ _ _ h1 (by rw [← hm]; exact dlT_spec H hs')
    omega
  have h1 := hdl s (by omega)
  have h2 := hdl (s + 1) hs
  have h3 := ivT_lt_dlT H (show s + 1 ≤ D.Nof i by omega)
  have h4 := rtT_lt_next H (show s + 1 ≤ D.Nof i by omega)
  have h5 := ivT_lt_dlT H (show s ≤ D.Nof i by omega)
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
    cases hdf : D.df <;> simp only [vT, hdf, Bool.false_eq_true, ↓reduceIte] <;> omega

end EventTicks

/-! ## Section 6: Restriction, Renaming, and Classification of Witness Events -/

section Renaming

variable {n k : Nat} {Spec : BroadcastSpec n BMsg} {D : JoinData n k}

/-- Messages kept by the restriction: participant `i`'s family messages of rank `< Nof i`. -/
def Msub (D : JoinData n k) (m : BMsg) : Prop :=
  ∃ i : Fin (k + 1), ∃ s, s < D.Nof i ∧ m = ordM D i s

/-- Identifier offset moving every dropped message past all solo message identifiers. -/
def idOff (D : JoinData n k) : Nat := (listMax ((List.finRange (k + 1)).map D.Nof) + 1) * n

open Classical in
/-- Injective renaming sending kept family messages to the matching solo messages. -/
noncomputable def ren (D : JoinData n k) (m : BMsg) : BMsg :=
  if h : Msub D m then D.smsg (Classical.choose h) (Classical.choose (Classical.choose_spec h))
  else ⟨m.id + idOff D, m.payload⟩

open Classical in
/-- Witness restricted to kept messages and renamed to solo messages. -/
noncomputable def βr (D : JoinData n k) : BTrace n BMsg :=
  (D.β0.restrict (Msub D)).mapMsgs (ren D)

private theorem smsg_inj {i i' : Fin (k + 1)} {s s' : Nat} (h : D.smsg i s = D.smsg i' s') :
    i = i' ∧ s = s' := by
  have hid := congrArg TaggedMsg.id h
  obtain ⟨hp, hs⟩ := encodeProcSeq_inj hid
  refine ⟨Fin.ext ?_, hs⟩
  have := congrArg Fin.val hp
  simpa [JoinData.p] using this

private theorem smsg_id_lt {i : Fin (k + 1)} {s : Nat} (hs : s < D.Nof i) :
    (D.smsg i s).id < idOff D := by
  have hle : D.Nof i ≤ listMax ((List.finRange (k + 1)).map D.Nof) :=
    le_listMax (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  have hmul : (s + 1) * n ≤ (listMax ((List.finRange (k + 1)).map D.Nof) + 1) * n :=
    Nat.mul_le_mul_right n (by omega)
  have hi : i.val < n := by have := D.hkn; omega
  simp only [JoinData.smsg, encodeProcSeq, idOff, JoinData.p]
  rw [Nat.succ_mul] at hmul
  omega

private theorem ren_ordM (H : JoinHyp Spec D) {i : Fin (k + 1)} {s : Nat} (hs : s < D.Nof i) :
    ren D (ordM D i s) = D.smsg i s := by
  have h : Msub D (ordM D i s) := ⟨i, s, hs, rfl⟩
  simp only [ren, h, ↓reduceDIte]
  have hsp := Classical.choose_spec (Classical.choose_spec h)
  obtain ⟨hii, hss⟩ := ordM_inj H (Nat.le_of_lt hs) (Nat.le_of_lt hsp.1) hsp.2
  have e : ∀ a b c d, a = c → b = d → D.smsg a b = D.smsg c d := by
    intro a b c d h1 h2; rw [h1, h2]
  exact e _ _ _ _ hii.symm hss.symm

private theorem ren_inj : ∀ a b : BMsg, ren D a = ren D b → a = b := by
  intro a b hab
  by_cases ha : Msub D a <;> by_cases hb : Msub D b <;>
    simp only [ren, ha, hb, ↓reduceDIte] at hab
  · have hsa := Classical.choose_spec (Classical.choose_spec ha)
    have hsb := Classical.choose_spec (Classical.choose_spec hb)
    obtain ⟨hii, hss⟩ := smsg_inj hab
    have e : ∀ a b c d, a = c → b = d → ordM D a b = ordM D c d := by
      intro a b c d h1 h2; rw [h1, h2]
    rw [hsa.2, hsb.2]
    exact e _ _ _ _ hii hss
  · have hsa := Classical.choose_spec (Classical.choose_spec ha)
    have hlt := smsg_id_lt (D := D) hsa.1
    have := congrArg TaggedMsg.id hab
    simp only at this
    omega
  · have hsb := Classical.choose_spec (Classical.choose_spec hb)
    have hlt := smsg_id_lt (D := D) hsb.1
    have := congrArg TaggedMsg.id hab
    simp only at this
    omega
  · cases a; cases b
    simp only [TaggedMsg.mk.injEq] at hab ⊢
    exact ⟨by omega, hab.2⟩

/-- The restricted and renamed witness is admitted. -/
theorem βr_admissible (hcomp : Compositionality Spec) (hcn : ContentNeutrality Spec)
    (H : JoinHyp Spec D) : Spec.Admissible (βr D) := by
  classical
  exact hcn _ (ren D) ren_inj (hcomp _ (Msub D) H.adm)

private theorem βr_correct : (βr D).correct = D.β0.correct := rfl

private theorem βr_some {u : Nat} {st : BStep n BMsg} (h : (βr D).steps u = some st) :
    ∃ q a, D.β0.steps u = some ⟨q, a⟩ ∧ Msub D a.msg ∧ st = ⟨q, a.mapMsg (ren D)⟩ := by
  classical
  simp only [βr, BTrace.mapMsgs, BTrace.restrict, Option.map_eq_some_iff] at h
  obtain ⟨st0, h0, hst⟩ := h
  cases hb : D.β0.steps u with
  | none => rw [hb] at h0; cases h0
  | some s0 =>
    rw [hb] at h0
    by_cases hm : Msub D s0.act.msg
    · simp only [hm, ↓reduceIte, Option.some.injEq] at h0
      subst h0
      exact ⟨s0.proc, s0.act, rfl, hm, by rw [← hst]; rfl⟩
    · simp [hm] at h0

private theorem βr_of {u : Nat} {q : Fin n} {a : BAction n BMsg}
    (h : D.β0.steps u = some ⟨q, a⟩) (hm : Msub D a.msg) :
    (βr D).steps u = some ⟨q, a.mapMsg (ren D)⟩ := by
  classical
  simp only [βr, BTrace.mapMsgs, BTrace.restrict, h]
  simp only [hm, ↓reduceIte, Option.map_some]
  rfl

private theorem evStep_mapMsg (p : Fin n) (df : Bool) (m : BMsg) (r : Nat) (f : BMsg → BMsg) :
    (evStep p df m r).act.mapMsg f = (evStep p df (f m) r).act := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r) with rfl | rfl | rfl | hr
  · rfl
  · cases df <;> rfl
  · cases df <;> rfl
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 3 := ⟨r - 3, by omega⟩
    cases df <;> rfl

/-- Lockstep events of participant `i` survive in `βr` as the solo events. -/
private theorem βr_vT (H : JoinHyp Spec D) {i : Fin (k + 1)} {s r : Nat} (hs : s < D.Nof i)
    (hr : r < 3) : (βr D).steps (vT D i s r) = some (D.sb i s r) := by
  have h0 := vT_spec H (Nat.le_of_lt hs) hr
  have hm : Msub D (evStep (D.p i) D.df (ordM D i s) r).act.msg := by
    refine ⟨i, s, hs, ?_⟩
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · rfl
    · cases D.df <;> rfl
    · cases D.df <;> rfl
  rw [βr_of h0 hm]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
    cases hdf : D.df <;>
    simp only [evStep, JoinData.sb, hdf, Bool.false_eq_true, ↓reduceIte, BAction.mapMsg,
      ren_ordM H hs]

private theorem ordM_invoke_tick (H : JoinHyp Spec D) {j : Fin (k + 1)} {s : Nat}
    (hs : s ≤ D.Nof j) {u : Nat} {q : Fin n}
    (h : D.β0.steps u = some ⟨q, .invoke (ordM D j s)⟩) : u = ivT D j s ∧ q = D.p j := by
  have hu := (Spec.well_formed _ H.adm).1 _ _ _ _ _ h (ivT_spec H hs)
  refine ⟨hu, ?_⟩
  rw [hu, ivT_spec H hs] at h
  injection h with hst
  exact (congrArg BStep.proc hst).symm

/-- Every event of `βr` is either a solo lockstep event of a participant or a delivery of a
participant's solo message at another process. -/
private theorem βr_classify (H : JoinHyp Spec D) {u : Nat} {st : BStep n BMsg}
    (h : (βr D).steps u = some st) :
    (∃ i s r, s < D.Nof i ∧ r < 3 ∧ u = vT D i s r ∧ st = D.sb i s r) ∨
    (∃ j s q, s < D.Nof j ∧ q ≠ D.p j ∧ st = ⟨q, .deliver (D.p j) (D.smsg j s)⟩ ∧
      ∃ t₂, D.β0.steps u = some ⟨q, .deliver (D.p j) (D.msg j t₂)⟩) := by
  obtain ⟨q, a, h0, ⟨j, s, hs, hm⟩, hst⟩ := βr_some h
  have hwf := Spec.well_formed _ H.adm
  cases a with
  | invoke m =>
    simp only [BAction.msg] at hm
    rw [hm] at h0
    obtain ⟨hu, hq⟩ := ordM_invoke_tick H (Nat.le_of_lt hs) h0
    left
    refine ⟨j, s, 0, hs, by omega, hu, ?_⟩
    rw [hst, hq, hm]
    simp only [BAction.mapMsg, ren_ordM H hs]
    rfl
  | ret m =>
    simp only [BAction.msg] at hm
    rw [hm] at h0
    obtain ⟨t', _, hinv⟩ := hwf.2.2.1 _ _ _ h0
    obtain ⟨_, hq⟩ := ordM_invoke_tick H (Nat.le_of_lt hs) hinv
    rw [hq] at h0
    have hu := hwf.2.1 _ _ _ _ h0 (rtT_spec H (Nat.le_of_lt hs))
    left
    refine ⟨j, s, if D.df then 2 else 1, hs, by split <;> omega, ?_, ?_⟩
    · cases hdf : D.df <;> simp only [vT, hdf, Bool.false_eq_true, ↓reduceIte] <;> exact hu
    · rw [hst, hq, hm]
      simp only [BAction.mapMsg, ren_ordM H hs, JoinData.sb, evStep]
      cases D.df <;> rfl
  | deliver f m =>
    simp only [BAction.msg] at hm
    rw [hm] at h0
    obtain ⟨t', _, hinv⟩ := Spec.bc_validity _ H.adm _ _ _ _ h0
    obtain ⟨_, hf⟩ := ordM_invoke_tick H (Nat.le_of_lt hs) hinv
    rw [hf] at h0
    by_cases hq : q = D.p j
    · rw [hq] at h0
      have hu := Spec.bc_no_duplication _ H.adm _ _ _ _ _ _ h0 (dlT_spec H (Nat.le_of_lt hs))
      left
      refine ⟨j, s, if D.df then 1 else 2, hs, by split <;> omega, ?_, ?_⟩
      · cases hdf : D.df <;> simp only [vT, hdf, Bool.false_eq_true, ↓reduceIte] <;> exact hu
      · rw [hst, hq, hm, hf]
        simp only [BAction.mapMsg, ren_ordM H hs, JoinData.sb, evStep]
        cases D.df <;> rfl
    · right
      obtain ⟨t, _, hmt⟩ := ordM_spec H (Nat.le_of_lt hs)
      refine ⟨j, s, q, hs, hq, ?_, t, by rw [← hmt]; exact h0⟩
      rw [hst, hm, hf]
      simp only [BAction.mapMsg, ren_ordM H hs]

end Renaming

/-! ## Section 7: Broadcast Events of the Solo Runs -/

section SoloEvents

variable {n k : Nat} {Spec : BroadcastSpec n BMsg} {D : JoinData n k}

private theorem sTick_spec {i : Fin (k + 1)} {s : Nat} (hs : s < D.Nof i) :
    ∀ r, r < 3 → (D.solo i (D.sTick i s + r)).bind CAMPStep.toBStep = some (D.sb i s r) := by
  have hex : ∃ t, s < (D.sRec i t).bseq := ⟨D.td i, hs⟩
  have hsp := soloInvTick_spec D.A D.df (D.p i) i.val hex
  intro r hr
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · simp only [JoinData.solo, JoinData.sTick, Nat.add_zero, hsp.2.2.2.2.1]
    rfl
  · simp only [JoinData.solo, JoinData.sTick, hsp.2.2.2.2.2.1]
    cases hdf : D.df <;>
      simp [JoinData.sb, evStep, hdf, CAMPStep.toBStep, CAMPAction.toBAction, JoinData.smsg]
  · simp only [JoinData.solo, JoinData.sTick, hsp.2.2.2.2.2.2.1]
    cases hdf : D.df <;>
      simp [JoinData.sb, evStep, hdf, CAMPStep.toBStep, CAMPAction.toBAction, JoinData.smsg]

private theorem sTick_lt_td (H : JoinHyp Spec D) {i : Fin (k + 1)} {s : Nat}
    (hs : s < D.Nof i) : D.sTick i s + 2 < D.td i := by
  have hex : ∃ t, s < (D.sRec i t).bseq := ⟨D.td i, hs⟩
  have hsp := soloInvTick_spec D.A D.df (D.p i) i.val hex
  have hph := H.tdph i
  have hlt : D.sTick i s < D.td i := by
    by_cases hlt : D.sTick i s < D.td i
    · exact hlt
    · have hm : (D.sRec i (D.td i)).bseq ≤ (D.sRec i (D.sTick i s)).bseq :=
        soloA_bseq_mono D.A D.df (D.p i) i.val (by omega)
      have hb : (D.sRec i (D.sTick i s)).bseq = s := hsp.2.1
      have : (D.sRec i (D.td i)).bseq = D.Nof i := rfl
      omega
  have h1 : (D.sRec i (D.sTick i s + 1)).bphase = 1 := hsp.2.2.2.2.2.2.2.2.1
  have h2 : (D.sRec i (D.sTick i s + 2)).bphase = 2 := hsp.2.2.2.2.2.2.2.2.2.2.1
  by_cases e1 : D.td i = D.sTick i s + 1
  · rw [e1] at hph; rw [hph] at h1; cases h1
  · by_cases e2 : D.td i = D.sTick i s + 2
    · rw [e2] at hph; rw [hph] at h2; cases h2
    · omega

/-- A solo invocation at tick `t₀` is the `bseq`-th solo broadcast. -/
private theorem solo_invoke_tick {i : Fin (k + 1)} {t₀ : Nat} {m : BMsg}
    (h : D.solo i t₀ = some ⟨D.p i, .bcastInvoke m⟩) :
    t₀ = D.sTick i (D.sRec i t₀).bseq ∧
      (D.sRec i (t₀ + 1)).bseq = (D.sRec i t₀).bseq + 1 := by
  have hinv := soloA_step_invariants D.A D.df (D.p i) i.val
  have hb := hinv.2.2.2.2.2.2.2.2.1 t₀ m h
  have hb1 : (D.sRec i (t₀ + 1)).bseq = (D.sRec i t₀).bseq + 1 := hb.2.2.2.2.1
  have hex : ∃ t, (D.sRec i t₀).bseq < (D.sRec i t).bseq := ⟨t₀ + 1, by rw [hb1]; omega⟩
  have hsp := soloInvTick_spec D.A D.df (D.p i) i.val hex
  exact ⟨hsp.2.2.2.2.2.2.2.2.2.2.2.2.2 t₀ rfl hb1, hb1⟩

/-- Every broadcast event of a solo run up to its decision is a solo lockstep event. -/
private theorem soloB_classify (H : JoinHyp Spec D) {i : Fin (k + 1)} {b : Nat}
    {st : BStep n BMsg} (hb : b ≤ D.td i)
    (h : (D.solo i b).bind CAMPStep.toBStep = some st) :
    ∃ s r, s < D.Nof i ∧ r < 3 ∧ b = D.sTick i s + r ∧ st = D.sb i s r := by
  have hinv := soloA_step_invariants D.A D.df (D.p i) i.val
  have hNof : ∀ t, t ≤ D.td i → (D.sRec i t).bseq ≤ D.Nof i := fun t ht =>
    soloA_bseq_mono D.A D.df (D.p i) i.val ht
  have finish : ∀ t₀ m r, r < 3 → b = t₀ + r → t₀ + 1 ≤ D.td i →
      D.solo i t₀ = some ⟨D.p i, .bcastInvoke m⟩ →
      ∃ s r, s < D.Nof i ∧ r < 3 ∧ b = D.sTick i s + r ∧ st = D.sb i s r := by
    intro t₀ m r hr hbt ht₀ hinv0
    obtain ⟨htk, hb1⟩ := solo_invoke_tick hinv0
    have hlt : (D.sRec i t₀).bseq < D.Nof i := by have := hNof (t₀ + 1) ht₀; omega
    refine ⟨(D.sRec i t₀).bseq, r, hlt, hr, by rw [hbt, ← htk], ?_⟩
    have hsb := sTick_spec hlt r hr
    rw [← htk, ← hbt, h] at hsb
    exact Option.some.inj hsb
  have hdec := H.tddec i
  rcases soloA_branch D.A D.df (D.p i) i.val b with ⟨hb0, hρ, _⟩ | ⟨hpos, hb1, hρ, _⟩ |
      ⟨hpos, hb2, hρ, _⟩ | ⟨_, _, _, _, hρ, _⟩ | ⟨_, _, _, hns⟩
  · rw [hb0] at h; simp only [JoinData.solo] at h; rw [hρ] at h
    simp [CAMPStep.toBStep, CAMPAction.toBAction] at h
  · obtain ⟨_, m, hm, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.1 b hb1
    exact finish (b - 1) m 1 (by omega) (by omega) (by omega) hm
  · obtain ⟨_, m, hm, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2 b hb2
    exact finish (b - 2) m 2 (by omega) (by omega) (by omega) hm
  · simp only [JoinData.solo] at h; rw [hρ] at h
    simp [CAMPStep.toBStep, CAMPAction.toBAction] at h
  · rcases hns with ⟨_, hρ, _⟩ | ⟨_, _, hρ, _⟩ | ⟨_, _, _, _, hρ, _⟩ | ⟨pay, _, _, hρ, _⟩ |
        ⟨_, _, _, hρ, _⟩
    · simp only [JoinData.solo] at h; rw [hρ] at h
      simp [CAMPStep.toBStep, CAMPAction.toBAction] at h
    · simp only [JoinData.solo] at h; rw [hρ] at h
      simp [CAMPStep.toBStep, CAMPAction.toBAction] at h
    · simp only [JoinData.solo] at h; rw [hρ] at h
      simp [CAMPStep.toBStep, CAMPAction.toBAction] at h
    · have hne : b ≠ D.td i := by
        intro he
        have hρ' : D.solo i b = _ := hρ
        rw [he, hdec] at hρ'
        injection hρ' with hs
        injection hs with _ ha
        cases ha
      exact finish b _ 0 (by omega) (by omega) (by omega) hρ
    · simp only [JoinData.solo] at h; rw [hρ] at h
      simp [CAMPStep.toBStep, CAMPAction.toBAction] at h

end SoloEvents

/-! ## Section 8: The Joined Run -/

section JoinedRun

variable {n k : Nat} {Spec : BroadcastSpec n BMsg} {D : JoinData n k}

/-- Slot length of the joined run: longer than every solo run up to its decision. -/
private def slotLen (D : JoinData n k) : Nat := listMax ((List.finRange (k + 1)).map D.td) + 2

/-- Whether an optional step is a broadcast interface event. -/
private def isBEv (x : Option (CAMPStep n)) : Bool := (x.bind CAMPStep.toBStep).isSome

/-- Offset `j` lies in participant `i`'s initial segment (before its first broadcast event). -/
private def initOK (D : JoinData n k) (i : Fin (k + 1)) (j : Nat) : Prop :=
  j ≤ D.td i ∧ ∀ j', j' ≤ j → isBEv (D.solo i j') = false

/-- Offset `j` lies in the segment of participant `i`'s solo run starting at broadcast tick `b`. -/
private def segOK (D : JoinData n k) (i : Fin (k + 1)) (b j : Nat) : Prop :=
  b + j ≤ D.td i ∧ ∀ j', 0 < j' → j' ≤ j → isBEv (D.solo i (b + j')) = false

/-- Valid lockstep-event coordinates `(i, s, r)`. -/
private def ValidIx (D : JoinData n k) (x : Fin (k + 1) × Nat × Nat) : Prop :=
  x.2.1 < D.Nof x.1 ∧ x.2.2 < 3

open Classical in
/- Coordinates of the lockstep event at witness tick `u`, if any. -/
private noncomputable def selfIx (D : JoinData n k) (u : Nat) :
    Option (Fin (k + 1) × Nat × Nat) :=
  if h : ∃ x, ValidIx D x ∧ u = vT D x.1 x.2.1 x.2.2 then some (Classical.choose h) else none

/-- Embed a broadcast interface step as a `CAMP_n` step. -/
private def bToCAMP (st : BStep n BMsg) : CAMPStep n :=
  ⟨st.proc, match st.act with
    | .invoke m => .bcastInvoke m
    | .ret m => .bcastReturn m
    | .deliver f m => .bcastDeliver f m⟩

open Classical in
/- The joined run: slot `i < k + 1` holds participant `i`'s initial segment; slot `k + 1 + u` holds
the solo segment starting at the lockstep event at witness tick `u`, or the delivery at `u` when
that event is a delivery to another process. -/
private noncomputable def joinedRun (D : JoinData n k) (t : Nat) : Option (CAMPStep n) :=
  if h : t / slotLen D < k + 1 then
    if initOK D ⟨t / slotLen D, h⟩ (t % slotLen D) then
      D.solo ⟨t / slotLen D, h⟩ (t % slotLen D) else none
  else
    match selfIx D (t / slotLen D - (k + 1)) with
    | some (i, s, r) =>
      if segOK D i (D.sTick i s + r) (t % slotLen D) then
        D.solo i (D.sTick i s + r + t % slotLen D) else none
    | none =>
      if t % slotLen D = 0 then ((βr D).steps (t / slotLen D - (k + 1))).map bToCAMP else none

open Classical in
/- Solo tick of participant `i` replayed at tick `t` of the joined run, if any. -/
private noncomputable def soloTickOf (D : JoinData n k) (i : Fin (k + 1)) (t : Nat) :
    Option Nat :=
  if t / slotLen D < k + 1 then
    if t / slotLen D = i.val ∧ initOK D i (t % slotLen D) then some (t % slotLen D) else none
  else
    match selfIx D (t / slotLen D - (k + 1)) with
    | some (i', s, r) =>
      if i' = i ∧ segOK D i (D.sTick i s + r) (t % slotLen D) then
        some (D.sTick i s + r + t % slotLen D) else none
    | none => none

private theorem td_lt_slotLen (i : Fin (k + 1)) : D.td i + 2 ≤ slotLen D := by
  have := le_listMax (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩ :
    D.td i ∈ (List.finRange (k + 1)).map D.td)
  simp only [slotLen]; omega

private theorem slotLen_pos : 0 < slotLen D := by simp only [slotLen]; omega

private theorem slot_div_mod {L a j : Nat} (hL : 0 < L) (hj : j < L) :
    (L * a + j) / L = a ∧ (L * a + j) % L = j := by
  constructor
  · rw [Nat.mul_add_div hL, Nat.div_eq_of_lt hj, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

private theorem lt_of_div_lt {L t t' : Nat} (h : t / L < t' / L) : t < t' := by
  by_cases hle : t' ≤ t
  · have := Nat.div_le_div_right (c := L) hle; omega
  · omega

private theorem vT_inj (H : JoinHyp Spec D) {x y : Fin (k + 1) × Nat × Nat}
    (hx : ValidIx D x) (hy : ValidIx D y)
    (h : vT D x.1 x.2.1 x.2.2 = vT D y.1 y.2.1 y.2.2) : x = y := by
  obtain ⟨i, s, r⟩ := x
  obtain ⟨i', s', r'⟩ := y
  simp only [ValidIx] at hx hy h
  have h1 := vT_spec H (Nat.le_of_lt hx.1) hx.2
  have h2 := vT_spec H (Nat.le_of_lt hy.1) hy.2
  rw [h] at h1
  rw [h1] at h2
  injection h2 with hst
  have hp := congrArg BStep.proc hst
  simp only [evStep] at hp
  have hii : i = i' := Fin.ext (by have := congrArg Fin.val hp; simpa [JoinData.p] using this)
  subst hii
  have hcmp : 3 * s + r = 3 * s' + r' := by
    by_cases hlt : 3 * s + r < 3 * s' + r'
    · have := vT_lt H hx.2 hy.2 hy.1 hlt; omega
    · by_cases hgt : 3 * s' + r' < 3 * s + r
      · have := vT_lt H hy.2 hx.2 hx.1 hgt; omega
      · omega
  have hs : s = s' := by omega
  have hr : r = r' := by omega
  rw [hs, hr]

private theorem selfIx_spec {u : Nat} {x : Fin (k + 1) × Nat × Nat}
    (h : selfIx D u = some x) : ValidIx D x ∧ u = vT D x.1 x.2.1 x.2.2 := by
  simp only [selfIx] at h
  split at h
  · rename_i hex
    injection h with hx
    rw [← hx]
    exact Classical.choose_spec hex
  · cases h

private theorem selfIx_of (H : JoinHyp Spec D) {x : Fin (k + 1) × Nat × Nat}
    (hx : ValidIx D x) : selfIx D (vT D x.1 x.2.1 x.2.2) = some x := by
  have hex : ∃ y, ValidIx D y ∧ vT D x.1 x.2.1 x.2.2 = vT D y.1 y.2.1 y.2.2 := ⟨x, hx, rfl⟩
  simp only [selfIx, hex, ↓reduceDIte]
  have hsp := Classical.choose_spec hex
  exact congrArg some (vT_inj H hsp.1 hx hsp.2.symm)

private theorem isBEv_sTick {i : Fin (k + 1)} {s r : Nat} (hs : s < D.Nof i) (hr : r < 3) :
    isBEv (D.solo i (D.sTick i s + r)) = true := by
  simp only [isBEv, sTick_spec hs r hr, Option.isSome_some]

private theorem sTick_strict {i : Fin (k + 1)} {s s' : Nat} (hlt : s < s')
    (hs' : s' < D.Nof i) : D.sTick i s + 3 ≤ D.sTick i s' := by
  have hex : ∃ t, s < (D.sRec i t).bseq := ⟨D.td i, by show s < D.Nof i; omega⟩
  have hex' : ∃ t, s' < (D.sRec i t).bseq := ⟨D.td i, hs'⟩
  have hsp := soloInvTick_spec D.A D.df (D.p i) i.val hex
  have hsp' := soloInvTick_spec D.A D.df (D.p i) i.val hex'
  have hb' : (D.sRec i (D.sTick i s')).bseq = s' := hsp'.2.1
  have hp' : (D.sRec i (D.sTick i s')).bphase = 0 := hsp'.2.2.1
  have hb2 : (D.sRec i (D.sTick i s + 2)).bseq = s + 1 := hsp.2.2.2.2.2.2.2.2.2.1
  have hp1 : (D.sRec i (D.sTick i s + 1)).bphase = 1 := hsp.2.2.2.2.2.2.2.2.1
  have hp2 : (D.sRec i (D.sTick i s + 2)).bphase = 2 := hsp.2.2.2.2.2.2.2.2.2.2.1
  have hb0 : (D.sRec i (D.sTick i s)).bseq = s := hsp.2.1
  apply Classical.byContradiction
  intro hno
  have hle : D.sTick i s' ≤ D.sTick i s + 2 := by omega
  have hm : (D.sRec i (D.sTick i s')).bseq ≤ (D.sRec i (D.sTick i s + 2)).bseq :=
    soloA_bseq_mono D.A D.df (D.p i) i.val hle
  rw [hb', hb2] at hm
  have hs'eq : s' = s + 1 := by omega
  by_cases e0 : D.sTick i s' ≤ D.sTick i s
  · have hm0 : (D.sRec i (D.sTick i s')).bseq ≤ (D.sRec i (D.sTick i s)).bseq :=
      soloA_bseq_mono D.A D.df (D.p i) i.val e0
    rw [hb', hb0] at hm0; omega
  · by_cases e1 : D.sTick i s' = D.sTick i s + 1
    · rw [e1, hp1] at hp'; cases hp'
    · have e2 : D.sTick i s' = D.sTick i s + 2 := by omega
      rw [e2, hp2] at hp'; cases hp'

/-- Lockstep events of one participant appear in the witness in solo order. -/
private theorem sTick_lt_of_vT_lt (H : JoinHyp Spec D) {i : Fin (k + 1)} {s r s' r' : Nat}
    (hs : s < D.Nof i) (hr : r < 3) (hs' : s' < D.Nof i) (hr' : r' < 3)
    (hlt : vT D i s r < vT D i s' r') : D.sTick i s + r < D.sTick i s' + r' := by
  have hidx : 3 * s + r < 3 * s' + r' := by
    by_cases hle : 3 * s' + r' < 3 * s + r
    · have := vT_lt H hr' hr hs hle; omega
    · by_cases heq : 3 * s' + r' = 3 * s + r
      · have e1 : s' = s := by omega
        have e2 : r' = r := by omega
        rw [e1, e2] at hlt; omega
      · omega
  by_cases hss : s = s'
  · rw [hss]; omega
  · have := sTick_strict (show s < s' by omega) hs'; omega

private theorem soloTickOf_spec {i : Fin (k + 1)} {t σ : Nat} (h : soloTickOf D i t = some σ) :
    joinedRun D t = D.solo i σ ∧ σ ≤ D.td i := by
  simp only [soloTickOf] at h
  by_cases hsl : t / slotLen D < k + 1
  · simp only [hsl, ↓reduceIte] at h
    split at h
    · rename_i hc
      injection h with hσ
      obtain ⟨hsi, hok⟩ := hc
      have hi : (⟨t / slotLen D, hsl⟩ : Fin (k + 1)) = i := Fin.ext hsi
      refine ⟨?_, by rw [← hσ]; exact hok.1⟩
      have hok' : initOK D ⟨t / slotLen D, hsl⟩ (t % slotLen D) := by rw [hi]; exact hok
      simp only [joinedRun, hsl, ↓reduceDIte, hok', ↓reduceIte]
      rw [hi, hσ]
    · cases h
  · simp only [hsl, ↓reduceIte] at h
    cases hx : selfIx D (t / slotLen D - (k + 1)) with
    | none => rw [hx] at h; cases h
    | some x =>
      obtain ⟨i', s, r⟩ := x
      rw [hx] at h
      dsimp only at h
      split at h
      · rename_i hc
        injection h with hσ
        obtain ⟨hii, hok⟩ := hc
        rw [hii] at hx
        refine ⟨?_, by rw [← hσ]; exact hok.1⟩
        simp only [joinedRun, hsl, ↓reduceDIte, hx, hok, ↓reduceIte, hσ]
      · cases h

end JoinedRun

/-! ## Section 9: Replay Structure of the Joined Run -/

section JoinedReplay

variable {n k : Nat} {Spec : BroadcastSpec n BMsg} {D : JoinData n k}

private theorem solo_proc {i : Fin (k + 1)} {σ : Nat} {cs : CAMPStep n}
    (h : D.solo i σ = some cs) : cs.proc = D.p i := by
  obtain ⟨act, ha⟩ := (soloA_step_invariants D.A D.df (D.p i) i.val).1 σ
  have ha' : D.solo i σ = some ⟨D.p i, act⟩ := ha
  rw [ha'] at h
  injection h with he
  rw [← he]

private theorem solo_some (i : Fin (k + 1)) (σ : Nat) : D.solo i σ ≠ none := by
  obtain ⟨act, ha⟩ := (soloA_step_invariants D.A D.df (D.p i) i.val).1 σ
  have ha' : D.solo i σ = some ⟨D.p i, act⟩ := ha
  rw [ha']; simp

/-- Every step of the joined run replays a participant's solo step or is a delivery of a
participant's solo message to another process. -/
private theorem jr_cases (H : JoinHyp Spec D) {t : Nat} {cs : CAMPStep n}
    (h : joinedRun D t = some cs) :
    (∃ i σ, soloTickOf D i t = some σ ∧ cs.proc = D.p i) ∨
    (∃ j s t₂, s < D.Nof j ∧ cs.proc ≠ D.p j ∧ cs.act = .bcastDeliver (D.p j) (D.smsg j s) ∧
      k + 1 ≤ t / slotLen D ∧
      D.β0.steps (t / slotLen D - (k + 1)) = some ⟨cs.proc, .deliver (D.p j) (D.msg j t₂)⟩) := by
  by_cases hsl : t / slotLen D < k + 1
  · simp only [joinedRun, hsl, ↓reduceDIte] at h
    split at h
    · rename_i hok
      left
      refine ⟨⟨t / slotLen D, hsl⟩, t % slotLen D, ?_, solo_proc h⟩
      simp only [soloTickOf, hsl, ↓reduceIte, true_and, hok]
    · cases h
  · simp only [joinedRun, hsl, ↓reduceDIte] at h
    cases hx : selfIx D (t / slotLen D - (k + 1)) with
    | some x =>
      obtain ⟨i, s, r⟩ := x
      rw [hx] at h
      dsimp only at h
      split at h
      · rename_i hok
        left
        refine ⟨i, D.sTick i s + r + t % slotLen D, ?_, solo_proc h⟩
        simp only [soloTickOf, hsl, ↓reduceIte, hx, true_and, hok]
      · cases h
    | none =>
      rw [hx] at h
      dsimp only at h
      split at h
      · right
        cases hb : (βr D).steps (t / slotLen D - (k + 1)) with
        | none => rw [hb] at h; cases h
        | some st =>
          rw [hb] at h
          simp only [Option.map_some, Option.some.injEq] at h
          rcases βr_classify H hb with ⟨i, s, r, hs, hr, hu, _⟩ |
              ⟨j, s, q, hs, hq, hst, t₂, h0⟩
          · exfalso
            have hsx := selfIx_of H (x := (i, s, r)) ⟨hs, hr⟩
            dsimp only at hsx
            rw [← hu, hx] at hsx
            cases hsx
          · subst hst
            rw [← h]
            exact ⟨j, s, t₂, hs, hq, rfl, by omega, h0⟩
      · cases h

private theorem soloTickOf_cases {i : Fin (k + 1)} {t σ : Nat}
    (h : soloTickOf D i t = some σ) :
    (t / slotLen D = i.val ∧ σ = t % slotLen D ∧ initOK D i (t % slotLen D)) ∨
    (∃ s r, k + 1 ≤ t / slotLen D ∧ ValidIx D (i, s, r) ∧
      t / slotLen D - (k + 1) = vT D i s r ∧ σ = D.sTick i s + r + t % slotLen D ∧
      segOK D i (D.sTick i s + r) (t % slotLen D)) := by
  simp only [soloTickOf] at h
  by_cases hsl : t / slotLen D < k + 1
  · simp only [hsl, ↓reduceIte] at h
    split at h
    · rename_i hc
      injection h with hσ
      exact Or.inl ⟨hc.1, hσ.symm, hc.2⟩
    · cases h
  · simp only [hsl, ↓reduceIte] at h
    cases hx : selfIx D (t / slotLen D - (k + 1)) with
    | none => rw [hx] at h; cases h
    | some x =>
      obtain ⟨i', s, r⟩ := x
      rw [hx] at h
      dsimp only at h
      split at h
      · rename_i hc
        injection h with hσ
        obtain ⟨hii, hok⟩ := hc
        rw [hii] at hx
        obtain ⟨hv, hu⟩ := selfIx_spec hx
        exact Or.inr ⟨s, r, by omega, hv, hu, hσ.symm, hok⟩
      · cases h

private theorem div_mod_lt_of_eq {L t t' : Nat} (heq : t / L = t' / L) (hlt : t < t') :
    t % L < t' % L := by
  have h1 := Nat.div_add_mod t L
  have h2 := Nat.div_add_mod t' L
  rw [heq] at h1
  omega

private theorem lt_of_segOK {i : Fin (k + 1)} {b j s' r' : Nat} (hok : segOK D i b j)
    (hs' : s' < D.Nof i) (hr' : r' < 3) (hlt : b < D.sTick i s' + r') :
    b + j < D.sTick i s' + r' := by
  apply Classical.byContradiction
  intro hno
  have hB := hok.2 (D.sTick i s' + r' - b) (by omega) (by omega)
  rw [show b + (D.sTick i s' + r' - b) = D.sTick i s' + r' by omega, isBEv_sTick hs' hr'] at hB
  cases hB

/-- The joined run replays each participant's solo run in order. -/
private theorem soloTickOf_mono (H : JoinHyp Spec D) {i : Fin (k + 1)} {t t' σ σ' : Nat}
    (h : soloTickOf D i t = some σ) (h' : soloTickOf D i t' = some σ') (hlt : t < t') :
    σ < σ' := by
  have hdle : t / slotLen D ≤ t' / slotLen D := Nat.div_le_div_right (Nat.le_of_lt hlt)
  rcases soloTickOf_cases h with ⟨hd, hσ, hok⟩ | ⟨s, r, hk, hv, hu, hσ, hok⟩ <;>
    rcases soloTickOf_cases h' with ⟨hd', hσ', hok'⟩ | ⟨s', r', hk', hv', hu', hσ', hok'⟩
  · have := div_mod_lt_of_eq (hd.trans hd'.symm) hlt
    omega
  · apply Classical.byContradiction
    intro hno
    have hB := hok.2 (D.sTick i s' + r') (by omega)
    rw [isBEv_sTick hv'.1 hv'.2] at hB
    cases hB
  · omega
  · by_cases heq : t / slotLen D = t' / slotLen D
    · have hx := vT_inj H hv hv' (by simp only; rw [← hu, ← hu', heq])
      injection hx with _ hx2
      injection hx2 with hss hrr
      have := div_mod_lt_of_eq heq hlt
      rw [hσ, hσ', hss, hrr]
      omega
    · have hvlt : vT D i s r < vT D i s' r' := by rw [← hu, ← hu']; omega
      have hb := sTick_lt_of_vT_lt H hv.1 hv.2 hv'.1 hv'.2 hvlt
      have := lt_of_segOK hok hv'.1 hv'.2 hb
      dsimp only at this
      omega

/-- Every solo tick up to the decision is replayed somewhere in the joined run. -/
private theorem soloTickOf_cover (H : JoinHyp Spec D) {i : Fin (k + 1)} {σ : Nat}
    (hσ : σ ≤ D.td i) : ∃ t, soloTickOf D i t = some σ := by
  have hL := td_lt_slotLen (D := D) i
  by_cases hno : ∀ j', j' ≤ σ → isBEv (D.solo i j') = false
  · refine ⟨slotLen D * i.val + σ, ?_⟩
    obtain ⟨hd, hm⟩ := slot_div_mod (a := i.val) slotLen_pos (show σ < slotLen D by omega)
    have hik : i.val < k + 1 := i.isLt
    have hok : initOK D i σ := ⟨hσ, hno⟩
    unfold soloTickOf
    rw [hd, hm]
    simp only [hik, ↓reduceIte, true_and, hok]
  · have hex : ∃ x, x ≤ σ ∧ isBEv (D.solo i (σ - x)) = true := by
      apply Classical.byContradiction
      intro hne
      apply hno
      intro j' hj'
      cases hb : isBEv (D.solo i j') with
      | false => rfl
      | true => exact absurd ⟨σ - j', by omega, by rw [show σ - (σ - j') = j' by omega]; exact hb⟩ hne
    obtain ⟨x, ⟨hxσ, hxB⟩, hmin⟩ := nat_least_of_ex hex
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hxB
    obtain ⟨s, r, hs, hr, hb, _⟩ := soloB_classify H (show σ - x ≤ D.td i by omega) hst
    obtain ⟨u, hu⟩ : ∃ u, u = vT D i s r := ⟨_, rfl⟩
    refine ⟨slotLen D * (k + 1 + u) + x, ?_⟩
    obtain ⟨hd, hm⟩ := slot_div_mod (a := k + 1 + u) slotLen_pos (show x < slotLen D by omega)
    have hsx := selfIx_of H (x := (i, s, r)) ⟨hs, hr⟩
    have hok : segOK D i (D.sTick i s + r) x := by
      refine ⟨by omega, fun j' hj' hj'x => ?_⟩
      cases hbj : isBEv (D.solo i (D.sTick i s + r + j')) with
      | false => rfl
      | true =>
        exfalso
        have := hmin (x - j') (by omega)
        apply this
        refine ⟨by omega, ?_⟩
        rw [show σ - (x - j') = D.sTick i s + r + j' by omega]
        exact hbj
    have hnk : ¬ (k + 1 + u < k + 1) := by omega
    dsimp only at hsx
    rw [← hu] at hsx
    unfold soloTickOf
    rw [hd, hm, show k + 1 + u - (k + 1) = u by omega]
    simp only [hnk, ↓reduceIte]
    rw [hsx]
    simp only [true_and, hok, ↓reduceIte, Option.some.injEq]
    omega

/-- Deliveries of other participants' messages at participant `i` follow all of `i`'s replayed
solo steps. -/
private theorem soloTickOf_lt_cross (H : JoinHyp Spec D) {i j : Fin (k + 1)} (hji : j ≠ i)
    {t t' σ : Nat} {t₂ : Fin D.N} {f : Fin n} (hk : k + 1 ≤ t / slotLen D)
    (h0 : D.β0.steps (t / slotLen D - (k + 1)) = some ⟨D.p i, .deliver f (D.msg j t₂)⟩)
    (h' : soloTickOf D i t' = some σ) : t' < t := by
  apply lt_of_div_lt (L := slotLen D)
  rcases soloTickOf_cases h' with ⟨hd, _, _⟩ | ⟨s, r, hk', hv, hu, _, _⟩
  · have := i.isLt; omega
  · have := vT_lt_cross H hji hv.1 hv.2 h0
    dsimp only at this
    omega

end JoinedReplay

/-! ## Section 10: Admissibility of the Joined Run and the Contradiction -/

section JoinedAdmissible

variable {n k : Nat} {Spec : BroadcastSpec n BMsg} {D : JoinData n k}

private theorem p_inj {i i' : Fin (k + 1)} (h : D.p i = D.p i') : i = i' :=
  Fin.ext (by have := congrArg Fin.val h; simpa [JoinData.p] using this)

private theorem soloTickOf_inj (H : JoinHyp Spec D) {i : Fin (k + 1)} {t t' σ : Nat}
    (h : soloTickOf D i t = some σ) (h' : soloTickOf D i t' = some σ) : t = t' := by
  by_cases hlt : t < t'
  · have := soloTickOf_mono H h h' hlt; omega
  · by_cases hgt : t' < t
    · have := soloTickOf_mono H h' h hgt; omega
    · omega

/-- Replayed solo steps of participant `i` appear in the joined run before tick `t` exactly
when they appear in the solo run before `σ`. -/
private theorem soloTickOf_before (H : JoinHyp Spec D) {i : Fin (k + 1)} {t σ τ : Nat}
    (h : soloTickOf D i t = some σ) (hτ : τ < σ) :
    ∃ t', t' < t ∧ soloTickOf D i t' = some τ := by
  obtain ⟨t', ht'⟩ := soloTickOf_cover H (show τ ≤ D.td i by
    have := (soloTickOf_spec h).2; omega)
  refine ⟨t', ?_, ht'⟩
  by_cases hlt : t' < t
  · exact hlt
  · by_cases heq : t' = t
    · rw [heq, h] at ht'; injection ht' with he; omega
    · have := soloTickOf_mono H h ht' (by omega); omega

private theorem bToCAMP_toBStep (st : BStep n BMsg) : (bToCAMP st).toBStep = some st := by
  obtain ⟨q, a⟩ := st
  cases a <;> rfl

private theorem jr_slot_event (H : JoinHyp Spec D) {t : Nat} {cs : CAMPStep n}
    (hk : k + 1 ≤ t / slotLen D) (h : joinedRun D t = some cs) :
    ∃ st, (βr D).steps (t / slotLen D - (k + 1)) = some st ∧ st.proc = cs.proc := by
  have hnk : ¬ (t / slotLen D < k + 1) := by omega
  simp only [joinedRun, hnk, ↓reduceDIte] at h
  cases hx : selfIx D (t / slotLen D - (k + 1)) with
  | some x =>
    obtain ⟨i, s, r⟩ := x
    rw [hx] at h
    dsimp only at h
    split at h
    · obtain ⟨hv, hu⟩ := selfIx_spec hx
      refine ⟨D.sb i s r, by rw [hu]; exact βr_vT H hv.1 hv.2, ?_⟩
      rw [solo_proc h]
      rfl
    · cases h
  | none =>
    rw [hx] at h
    dsimp only at h
    split at h
    · cases hb : (βr D).steps (t / slotLen D - (k + 1)) with
      | none => rw [hb] at h; cases h
      | some st =>
        rw [hb] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact ⟨st, rfl, by rw [← h]; rfl⟩
    · cases h

/-- Every process is faulty in the joined run. -/
private theorem jr_not_nonFaulty (H : JoinHyp Spec D) (hβr : Spec.Admissible (βr D))
    (q : Fin n) : ¬ NonFaulty (joinedRun D) q := by
  intro hnf
  let Nm := listMax ((List.finRange (k + 1)).map D.Nof) + 1
  let l : List (Option (BStep n BMsg)) :=
    ((List.finRange (k + 1)).flatMap fun i => (List.range Nm).flatMap fun s =>
      (List.range 3).map fun r => some (D.sb i s r)) ++
    ((List.finRange n).flatMap fun q' => (List.finRange (k + 1)).flatMap fun j =>
      (List.range Nm).map fun s => some ⟨q', .deliver (D.p j) (D.smsg j s)⟩)
  have hNm : ∀ i, D.Nof i < Nm := fun i => by
    have := le_listMax (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩ :
      D.Nof i ∈ (List.finRange (k + 1)).map D.Nof)
    omega
  apply not_unbounded_inj_into_list l (fun u => ∃ st, (βr D).steps u = some st ∧ st.proc = q)
    ?_ (fun u => (βr D).steps u) ?_ ?_
  · intro T
    obtain ⟨t', ht', cs, hcs, hq⟩ := hnf (slotLen D * (k + 1 + T))
    have hdiv : k + 1 + T ≤ t' / slotLen D := by
      have := Nat.div_le_div_right (c := slotLen D) ht'
      rwa [Nat.mul_div_cancel_left _ slotLen_pos] at this
    obtain ⟨st, hst, hp⟩ := jr_slot_event H (by omega) hcs
    exact ⟨t' / slotLen D - (k + 1), by omega, st, hst, by rw [hp, hq]⟩
  · intro u hu
    obtain ⟨st, hst, _⟩ := hu
    rw [hst]
    rcases βr_classify H hst with ⟨i, s, r, hs, hr, _, rfl⟩ | ⟨j, s, q', hs, _, rfl, _⟩
    · apply List.mem_append_left
      exact List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_flatMap.2 ⟨s,
        List.mem_range.2 (hNm i |> Nat.lt_trans hs), List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩⟩
    · apply List.mem_append_right
      exact List.mem_flatMap.2 ⟨q', List.mem_finRange q', List.mem_flatMap.2 ⟨j,
        List.mem_finRange j, List.mem_map.2 ⟨s, List.mem_range.2 (hNm j |> Nat.lt_trans hs), rfl⟩⟩⟩
  · intro u v hu hv huv
    obtain ⟨st, hst, _⟩ := hu
    obtain ⟨st', hst', _⟩ := hv
    rw [hst, hst'] at huv
    rw [← huv] at hst'
    exact admissible_step_unique hβr hst hst'

/-- The broadcast trace of the joined run is admitted. -/
private theorem jr_btrace_admissible (H : JoinHyp Spec D) (hβr : Spec.Admissible (βr D)) :
    Spec.Admissible (extractBTrace (joinedRun D)) := by
  have hL := slotLen_pos (D := D)
  have hcorr : (βr D).correct = (extractBTrace (joinedRun D)).correct := by
    funext q
    apply propext
    change D.β0.correct q ↔ NonFaulty (joinedRun D) q
    rw [H.corr]
    exact ⟨False.elim, jr_not_nonFaulty H hβr q⟩
  refine Spec.stutter_inv _ _ (stutterEquivOfFwd _ _ hcorr (fun u => slotLen D * (k + 1 + u))
    (fun _ _ hlt => Nat.mul_lt_mul_of_pos_left (by omega) hL) ?_ ?_) hβr
  · intro u st hst
    obtain ⟨hd, hm⟩ := slot_div_mod (a := k + 1 + u) hL hL
    rw [Nat.add_zero] at hd hm
    have hnk : ¬ (k + 1 + u < k + 1) := by omega
    simp only [extractBTrace]
    unfold joinedRun
    rw [hd, hm, show k + 1 + u - (k + 1) = u by omega]
    simp only [hnk, ↓reduceDIte]
    cases hx : selfIx D u with
    | some x =>
      obtain ⟨i, s, r⟩ := x
      obtain ⟨hv, hu⟩ := selfIx_spec hx
      replace hv : s < D.Nof i ∧ r < 3 := hv
      replace hu : u = vT D i s r := hu
      have hsb := βr_vT H hv.1 hv.2
      rw [← hu, hst] at hsb
      injection hsb with hsb
      have hok : segOK D i (D.sTick i s + r) 0 :=
        ⟨by have := sTick_lt_td H hv.1; have := hv.2; omega, fun j' h1 h2 => by omega⟩
      simp only [hok, ↓reduceIte, Nat.add_zero]
      rw [sTick_spec hv.1 r hv.2, hsb]
    | none =>
      simp only [↓reduceIte, hst, Option.map_some, Option.bind_some]
      exact bToCAMP_toBStep st
  · intro t st hst
    simp only [extractBTrace, Option.bind_eq_some_iff] at hst
    obtain ⟨cs, hcs, hto⟩ := hst
    have hB : ∀ (i : Fin (k + 1)) σ, D.solo i σ = some cs → isBEv (D.solo i σ) = true := by
      intro i σ hσ
      simp only [isBEv, hσ, Option.bind_some, hto, Option.isSome_some]
    have hdm := Nat.div_add_mod t (slotLen D)
    by_cases hsl : t / slotLen D < k + 1
    · exfalso
      simp only [joinedRun, hsl, ↓reduceDIte] at hcs
      split at hcs
      · rename_i hok
        have := hok.2 (t % slotLen D) (Nat.le_refl _)
        rw [hB _ _ hcs] at this
        cases this
      · cases hcs
    · have hk : k + 1 ≤ t / slotLen D := by omega
      simp only [joinedRun, hsl, ↓reduceDIte] at hcs
      cases hx : selfIx D (t / slotLen D - (k + 1)) with
      | some x =>
        obtain ⟨i, s, r⟩ := x
        rw [hx] at hcs
        dsimp only at hcs
        split at hcs
        · rename_i hok
          obtain ⟨hv, hu⟩ := selfIx_spec hx
          replace hv : s < D.Nof i ∧ r < 3 := hv
          replace hu : t / slotLen D - (k + 1) = vT D i s r := hu
          have hj0 : t % slotLen D = 0 := by
            apply Classical.byContradiction
            intro hne
            have := hok.2 (t % slotLen D) (by omega) (Nat.le_refl _)
            rw [hB _ _ hcs] at this
            cases this
          rw [hj0, Nat.add_zero] at hcs
          have hsb := sTick_spec hv.1 r hv.2
          rw [hcs, Option.bind_some, hto] at hsb
          injection hsb with hsb
          refine ⟨t / slotLen D - (k + 1), ?_, ?_⟩
          · rw [hu, βr_vT H hv.1 hv.2, hsb]
          · rw [show k + 1 + (t / slotLen D - (k + 1)) = t / slotLen D by omega]
            omega
        · cases hcs
      | none =>
        rw [hx] at hcs
        dsimp only at hcs
        split at hcs
        · rename_i hj0
          cases hb : (βr D).steps (t / slotLen D - (k + 1)) with
          | none => rw [hb] at hcs; cases hcs
          | some st' =>
            rw [hb] at hcs
            simp only [Option.map_some, Option.some.injEq] at hcs
            rw [← hcs, bToCAMP_toBStep] at hto
            injection hto with hto
            refine ⟨t / slotLen D - (k + 1), by rw [hb, hto], ?_⟩
            rw [show k + 1 + (t / slotLen D - (k + 1)) = t / slotLen D by omega]
            omega
        · cases hcs

private theorem jr_foldSt (H : JoinHyp Spec D) {i : Fin (k + 1)} {t σ : Nat}
    (h : soloTickOf D i t = some σ) :
    foldSt D.A (joinedRun D) t (D.p i) = foldSt D.A (D.solo i) σ (D.p i) := by
  have hf := filter_stepsBefore_eq (joinedRun D) (D.solo i) (D.p i) (soloTickOf D i)
    (fun _ _ h => (soloTickOf_spec h).1) (fun _ _ h => solo_proc h) (solo_some i)
    (fun _ _ _ _ h h' hlt => soloTickOf_mono H h h' hlt) σ t h
    (fun τ hτ => let ⟨t', _, ht'⟩ := soloTickOf_before H h hτ; ⟨t', ht'⟩)
    (by
      intro t' ht' s hs hp
      rcases jr_cases H hs with ⟨i', σ', hσ', hp'⟩ | ⟨j, s', t₂, _, hq, _, hk, h0⟩
      · rw [hp] at hp'
        rw [← p_inj hp'] at hσ'
        exact ⟨σ', hσ'⟩
      · exfalso
        rw [hp] at hq h0
        have hji : j ≠ i := fun he => hq (by rw [he])
        have := soloTickOf_lt_cross H hji hk h0 h
        omega)
  simp only [foldSt, ksaRunProcSteps]
  rw [ksaRunProcSteps_filter_eq D.A (D.p i) (stepsBefore (joinedRun D) t), hf]

private theorem solo_init (i : Fin (k + 1)) :
    soloSt D.A D.df (D.p i) i.val 0 = D.A.init ∧
      soloBseq D.A D.df (D.p i) i.val 0 = fun _ => 0 := by
  constructor <;> funext q <;> by_cases hq : q = D.p i <;> simp [soloSt, soloBseq, soloARec, hq]

private theorem jr_enabled (H : JoinHyp Spec D) {t : Nat} {cs : CAMPStep n}
    (h : joinedRun D t = some cs) : KSAStepEnabled D.A (foldSt D.A (joinedRun D) t cs.proc) cs := by
  rcases jr_cases H h with ⟨i, σ, hσ, hp⟩ | ⟨j, s, t₂, _, _, hact, _, _⟩
  · have hev := soloA_evol D.A D.df (D.p i) i.val
    have hsolo : D.solo i σ = some cs := by rw [← (soloTickOf_spec hσ).1]; exact h
    have hen := stepEnabled_of_evol hev hsolo
    have hfe : foldSt D.A (D.solo i) σ (D.p i) = _ :=
      foldSt_of_evol (solo_init i).1 (solo_init i).2 hev σ (D.p i)
    rw [hp, jr_foldSt H hσ, hfe]
    rw [hp] at hen
    exact hen
  · simp only [KSAStepEnabled, hact]

private theorem jr_solo_of {t : Nat} {cs : CAMPStep n} (H : JoinHyp Spec D)
    (h : joinedRun D t = some cs)
    (hnd : ∀ f m, cs.act ≠ .bcastDeliver f m) :
    ∃ i σ, soloTickOf D i t = some σ ∧ cs.proc = D.p i ∧ D.solo i σ = some cs := by
  rcases jr_cases H h with ⟨i, σ, hσ, hp⟩ | ⟨j, s, _, _, _, hact, _, _⟩
  · exact ⟨i, σ, hσ, hp, by rw [← (soloTickOf_spec hσ).1]; exact h⟩
  · exact absurd hact (hnd _ _)

/-- The joined run is an admissible strict run of `A`. -/
private theorem jr_admissibleRun (H : JoinHyp Spec D) (hβr : Spec.Admissible (βr D)) :
    AdmissibleKSAImplStrictRun Spec D.A (joinedRun D) := by
  have hnf := jr_not_nonFaulty H hβr
  have hinvOf := fun (i : Fin (k + 1)) => soloA_step_invariants D.A D.df (D.p i) i.val
  have hsrOf := fun (i : Fin (k + 1)) => soloA_sr_and_oneProp D.A D.df (D.p i) i.val
  refine ⟨⟨?_, ?_, fun _ _ pr _ hpr _ => absurd hpr (hnf pr)⟩, jr_btrace_admissible H hβr,
    ⟨fun t q => (foldSt D.A (joinedRun D) t q).1, fun t q => (foldSt D.A (joinedRun D) t q).2,
      ?_, ?_, foldSt_evol D.A _ (fun _ _ h => jr_enabled H h),
      fun _ p hp _ => absurd hp (hnf p), ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · intro t pr ps m h
    obtain ⟨i, σ, hσ, hp, hs⟩ := jr_solo_of H h (fun _ _ he => by cases he)
    obtain ⟨σ', hσ'lt, hsend⟩ := (hsrOf i).1.1 σ pr ps m hs
    obtain ⟨t', ht', ht'σ⟩ := soloTickOf_before H hσ hσ'lt
    exact ⟨t', ht', by rw [(soloTickOf_spec ht'σ).1]; exact hsend⟩
  · intro t₁ t₂ pr ps₁ ps₂ m h₁ h₂
    obtain ⟨i₁, σ₁, hσ₁, hp₁, hs₁⟩ := jr_solo_of H h₁ (fun _ _ he => by cases he)
    obtain ⟨i₂, σ₂, hσ₂, hp₂, hs₂⟩ := jr_solo_of H h₂ (fun _ _ he => by cases he)
    have hii : i₁ = i₂ := p_inj (hp₁.symm.trans hp₂)
    subst hii
    have := (hsrOf i₁).1.2.1 σ₁ σ₂ pr ps₁ ps₂ m hs₁ hs₂
    subst this
    exact soloTickOf_inj H hσ₁ hσ₂
  · funext q; simp [foldSt, stepsBefore, ksaRunProcSteps]
  · funext q; simp [foldSt, stepsBefore, ksaRunProcSteps]
  · intro t₁ t₂ p ksa v₁ v₂ h₁ h₂
    obtain ⟨i₁, σ₁, hσ₁, hp₁, hs₁⟩ := jr_solo_of H h₁ (fun _ _ he => by cases he)
    obtain ⟨i₂, σ₂, hσ₂, hp₂, hs₂⟩ := jr_solo_of H h₂ (fun _ _ he => by cases he)
    have hii : i₁ = i₂ := p_inj (hp₁.symm.trans hp₂)
    subst hii
    have e₁ := ((hinvOf i₁).2.2.2.1 σ₁ _ _ _ hs₁).1
    have e₂ := ((hinvOf i₁).2.2.2.1 σ₂ _ _ _ hs₂).1
    rw [e₁] at hσ₁; rw [e₂] at hσ₂
    exact soloTickOf_inj H hσ₁ hσ₂
  · intro t₁ t₂ p ksa w₁ w₂ h₁ h₂
    obtain ⟨i₁, σ₁, hσ₁, hp₁, hs₁⟩ := jr_solo_of H h₁ (fun _ _ he => by cases he)
    obtain ⟨i₂, σ₂, hσ₂, hp₂, hs₂⟩ := jr_solo_of H h₂ (fun _ _ he => by cases he)
    have hii : i₁ = i₂ := p_inj (hp₁.symm.trans hp₂)
    subst hii
    rw [H.tduniq i₁ σ₁ _ _ _ hs₁] at hσ₁
    rw [H.tduniq i₁ σ₂ _ _ _ hs₂] at hσ₂
    exact soloTickOf_inj H hσ₁ hσ₂
  · intro t p ksa w h
    obtain ⟨i, σ, hσ, hp, hs⟩ := jr_solo_of H h (fun _ _ he => by cases he)
    have hσtd := H.tduniq i σ _ _ _ hs
    rw [hσtd, H.tddec i] at hs
    injection hs with hs
    have hksa : ksa = 0 := by
      have := congrArg CAMPStep.act hs
      injection this with h1
      exact h1.symm
    obtain ⟨t', ht', ht'σ⟩ := soloTickOf_before H hσ (show 0 < σ by rw [hσtd]; exact H.tdpos i)
    have hp' : p = D.p i := hp
    refine ⟨t', ht', i.val, ?_⟩
    rw [(soloTickOf_spec ht'σ).1, hp', hksa]
    exact (hinvOf i).2.2.2.2.1
  · intro t₁ t₂ p₁ p₂ to₁ to₂ m h₁ h₂
    obtain ⟨i₁, σ₁, hσ₁, hp₁, hs₁⟩ := jr_solo_of H h₁ (fun _ _ he => by cases he)
    obtain ⟨i₂, σ₂, hσ₂, hp₂, hs₂⟩ := jr_solo_of H h₂ (fun _ _ he => by cases he)
    have hp₁' : p₁ = D.p i₁ := hp₁
    have hp₂' : p₂ = D.p i₂ := hp₂
    have hid₁ := ((hinvOf i₁).2.2.2.2.2.2.1 σ₁ to₁ m (by have h := hs₁; rw [hp₁'] at h; exact h)).2.2.2.1
    have hid₂ := ((hinvOf i₂).2.2.2.2.2.2.1 σ₂ to₂ m (by have h := hs₂; rw [hp₂'] at h; exact h)).2.2.2.1
    have hii : i₁ = i₂ := p_inj (encodeProcSeq_inj (hid₁.symm.trans hid₂)).1
    subst hii
    have := soloA_send_id_uniq D.A D.df (D.p i₁) i₁.val σ₁ σ₂ _ _ _ _ m m hs₁ hs₂ rfl
    subst this
    exact soloTickOf_inj H hσ₁ hσ₂

/-- **Joined-run contradiction.** Under `JoinHyp`, the joined run is an admissible strict run of
`A` in which the `k + 1` participants decide their pairwise distinct proposals, so `A` cannot
solve `k`-set agreement over a compositional, content-neutral `Spec`. -/
theorem joinedRun_contradiction (hcomp : Compositionality Spec) (hcn : ContentNeutrality Spec)
    (H : JoinHyp Spec D) (hA : SolvesKSAStrict (k := k) Spec D.A) : False := by
  have hβr := βr_admissible hcomp hcn H
  have hagr := (hA.2 _ (jr_admissibleRun H hβr)).2.1 0
  refine not_distinctCountAtMost_of_witness (List.range (k + 1)) List.nodup_range ?_
    (by simp) hagr
  intro v hv
  have hvk : v < k + 1 := List.mem_range.1 hv
  obtain ⟨t, ht⟩ := soloTickOf_cover H (Nat.le_refl (D.td ⟨v, hvk⟩))
  refine ⟨t, D.p ⟨v, hvk⟩, ?_⟩
  rw [(soloTickOf_spec ht).1, H.tddec ⟨v, hvk⟩]

end JoinedAdmissible

end PNP.GayMP24JoinedRunCore
