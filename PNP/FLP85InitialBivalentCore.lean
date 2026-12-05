/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FLP85AsyncConsensusCore

/-!
# Configuration Valency & Existence of a Bivalent Initial Configuration (FLP Lemma 2)

This module develops the valency classification (`0`-valent, `1`-valent, univalent, and bivalent)
for reachable configurations of an asynchronous message-passing consensus protocol, constructs
single-process-avoiding fair admissible run extensions (capturing 1-crash resilience), and proves
**FLP Lemma 2** from Fischer, Lynch, and Paterson (1985, `doi:10.1145/3149.214121`): every
partially and totally correct `1`-crash-resilient consensus protocol on `N ≥ 2` processes possesses
a **bivalent initial configuration**.

## Main Definitions

- `ReachableVal P C b`: Configuration `C` can reach a configuration with decision value `b`.
- `IsValValent P C b`, `IsZeroValent P C`, `IsOneValent P C`, `IsUnivalent P C`, `IsBivalent P C`:
  Standard FLP valency predicates.
- `updateQueue`, `erasePref`: FIFO message-queue bookkeeping lemmas supporting both the
  `p`-free fair extension here and the infinite zero-faulty bivalent run in
  `PNP.FLP85ImpossibilityTheorem`.
- `procFreeStep`, `procFreeRun`: Explicit computable `p`-free fair scheduler ensuring every
  process `q ≠ p` executes infinitely often and every message addressed to `q ≠ p` is delivered.

## Main Theorems

- `exists_procFree_deciding_sched`: Under `2 ≤ N` and `TotalCorrect P`, from any reachable
  configuration `C` and any process `p : Fin N`, there exists a finite `p`-free applicable
  schedule `τ` reaching a deciding configuration.
- `valid_and_totalCorrect_implies_nontrivial`: Under `2 ≤ N`, `Valid P` and `TotalCorrect P`
  imply `Nontrivial P`.
- `exists_adjacent_switch`: Discrete intermediate value theorem on `Fin (n + 1) → Bool`.
- `flp85_exists_bivalent_initial` (**FLP Lemma 2**): Under `2 ≤ N`, `PartiallyCorrect P`, and
  `TotalCorrect P`, there exists an initial input assignment `inp : Fin N → Bool` whose initial
  configuration `initConfig P inp` is bivalent.
- `flp85_exists_bivalent_initial_of_valid`: Validity-hypothesis corollary of FLP Lemma 2.
-/

namespace PNP.FLP85InitialBivalentCore

open PNP.FLP85AsyncConsensusCore

/-! ## Section 1: Configuration Valency (`0`-Valent, `1`-Valent, Univalent, Bivalent) -/

/-- Configuration `C` can reach decision value `b` if some configuration reachable from `C` has
decision value `b`. -/
def ReachableVal {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) (b : Bool) : Prop :=
  ∃ C' : Config N State Msg, ReachableFrom P C C' ∧ HasDecision C' b

/-- Configuration `C` is `b`-valent (`0`-valent for `false`, `1`-valent for `true`) iff it can
reach decision `b` and cannot reach decision `!b`. -/
def IsValValent {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) (b : Bool) : Prop :=
  ReachableVal P C b ∧ ¬ ReachableVal P C (!b)

/-- Configuration `C` is `0`-valent (`false`-valent). -/
def IsZeroValent {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) : Prop :=
  IsValValent P C false

/-- Configuration `C` is `1`-valent (`true`-valent). -/
def IsOneValent {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) : Prop :=
  IsValValent P C true

/-- Configuration `C` is univalent iff it is either `0`-valent or `1`-valent. -/
def IsUnivalent {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) : Prop :=
  IsZeroValent P C ∨ IsOneValent P C

/-- Configuration `C` is bivalent iff both `false` and `true` are reachable decision values from
`C`. -/
def IsBivalent {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C : Config N State Msg) : Prop :=
  ReachableVal P C false ∧ ReachableVal P C true

/-- Reachable decision values propagate backward along reachability. -/
theorem reachableVal_of_reachableFrom {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} {C₁ C₂ : Config N State Msg} {b : Bool}
    (hreach : ReachableFrom P C₁ C₂) (hval : ReachableVal P C₂ b) :
    ReachableVal P C₁ b := by
  rcases hval with ⟨C₃, h₂₃, hdec⟩
  exact ⟨C₃, reachableFrom_trans P hreach h₂₃, hdec⟩

/-- Under `Agreement P`, any reachable configuration that already has decision `b` is `b`-valent. -/
theorem isValValent_of_hasDecision {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} (hagree : Agreement P)
    {C : Config N State Msg} (hC : Reachable P C) {b : Bool} (hdec : HasDecision C b) :
    IsValValent P C b := by
  refine ⟨⟨C, reachableFrom_refl P C, hdec⟩, ?_⟩
  rintro ⟨C', hreach, hdec'⟩
  have hC' : Reachable P C' := reachable_trans P hC hreach
  have hstill : HasDecision C' b := hasDecision_reachableFrom_mono P hreach hdec
  have heq : b = !b := hagree C' hC' b (!b) hstill hdec'
  cases b <;> cases heq

/-- Under `Agreement P`, no bivalent reachable configuration can already have a decision value. -/
theorem not_hasDecision_of_bivalent {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} (hagree : Agreement P)
    {C : Config N State Msg} (hC : Reachable P C) (hbiv : IsBivalent P C) (b : Bool) :
    ¬ HasDecision C b := by
  intro hdec
  have hv := isValValent_of_hasDecision hagree hC hdec
  cases b
  · exact hv.2 hbiv.2
  · exact hv.2 hbiv.1

/-- Valency is unique: a configuration cannot be both `0`-valent and `1`-valent. -/
theorem isValValent_unique {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} {C : Config N State Msg} {b₁ b₂ : Bool}
    (h₁ : IsValValent P C b₁) (h₂ : IsValValent P C b₂) :
    b₁ = b₂ := by
  cases b₁ <;> cases b₂
  · rfl
  · exact False.elim (h₁.2 h₂.1)
  · exact False.elim (h₂.2 h₁.1)
  · rfl

/-- A `b`-valent configuration is never bivalent. -/
theorem isValValent_not_bivalent {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} {C : Config N State Msg} {b : Bool}
    (hv : IsValValent P C b) :
    ¬ IsBivalent P C := by
  intro hbiv
  cases b
  · exact hv.2 hbiv.2
  · exact hv.2 hbiv.1

/-- Any configuration that can reach at least one decision value and is not bivalent is `b`-valent
for some `b : Bool`. -/
theorem exists_isValValent_of_not_bivalent {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} {C : Config N State Msg}
    (hsome : ∃ b : Bool, ReachableVal P C b) (hnbiv : ¬ IsBivalent P C) :
    ∃ b : Bool, IsValValent P C b := by
  rcases hsome with ⟨b, hb⟩
  refine ⟨b, hb, ?_⟩
  intro hnb
  apply hnbiv
  cases b
  · exact ⟨hb, hnb⟩
  · exact ⟨hnb, hb⟩

/-- Univalence is equivalent to existence of a unique valency bit `b`. -/
theorem isUnivalent_iff_exists_isValValent {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} {C : Config N State Msg} :
    IsUnivalent P C ↔ ∃ b : Bool, IsValValent P C b := by
  constructor
  · rintro (h0 | h1)
    · exact ⟨false, h0⟩
    · exact ⟨true, h1⟩
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb

/-! ## Section 2: FIFO Message Queue Bookkeeping & Prefix-Tracking Fairness Lemmas -/

/-- Update a FIFO queue `q` representing the message buffer after executing event `e` emitting
outgoing messages `out`. -/
def updateQueue {N : ℕ} {Msg : Type} [DecidableEq Msg]
    (q : List (Fin N × Msg)) (e : Event N Msg) (out : List (Fin N × Msg)) :
    List (Fin N × Msg) :=
  match e.msg with
  | none => q ++ out
  | some m => q.erase (e.proc, m) ++ out

/-- Helper: `Multiset.ofList (q.erase x)` matches `(Multiset.ofList q).erase x` for any
`LawfulBEq` instance on `α`. -/
private theorem ofList_erase_eq {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (q : List α) (x : α) :
    Multiset.ofList (q.erase x) = (Multiset.ofList q).erase x := by
  induction q with
  | nil => simp
  | cons a tl ih =>
    by_cases hax : a = x
    · subst hax
      simp
    · have hne : (a == x) = false := beq_false_of_ne hax
      rw [List.erase_cons, hne]
      change a ::ₘ Multiset.ofList (tl.erase x) = (a ::ₘ Multiset.ofList tl).erase x
      rw [Multiset.erase_cons_tail _ hax, ih]

/-- Applying `updateQueue` matches `consumeMsg _ e + Multiset.ofList out` as a multiset. -/
theorem ofList_updateQueue {N : ℕ} {Msg : Type} [DecidableEq Msg]
    (q : List (Fin N × Msg)) (e : Event N Msg) (out : List (Fin N × Msg)) :
    Multiset.ofList (updateQueue q e out) =
      consumeMsg (Multiset.ofList q) e + Multiset.ofList out := by
  cases e with
  | mk p m? =>
    cases m? with
    | none =>
      simp [updateQueue, consumeMsg]
    | some m =>
      simp only [updateQueue, consumeMsg]
      rw [← Multiset.coe_add, ofList_erase_eq]

/-- Advance a tracked prefix `pref` of the message queue across a single event `e` (without adding
newly emitted messages). -/
def erasePref {N : ℕ} {Msg : Type} [DecidableEq Msg]
    (pref : List (Fin N × Msg)) (e : Event N Msg) : List (Fin N × Msg) :=
  match e.msg with
  | none => pref
  | some m => pref.erase (e.proc, m)

/-- Erasing a message from a prefix preserves the prefix relation against `updateQueue`. -/
theorem isPrefix_erasePref_updateQueue {N : ℕ} {Msg : Type} [DecidableEq Msg]
    {pref q : List (Fin N × Msg)} (hpref : pref <+: q)
    (e : Event N Msg) (out : List (Fin N × Msg)) :
    erasePref pref e <+: updateQueue q e out := by
  rcases hpref with ⟨suf, rfl⟩
  cases e with
  | mk p m? =>
    cases m? with
    | none =>
      exact ⟨suf ++ out, by simp [erasePref, updateQueue, List.append_assoc]⟩
    | some m =>
      simp only [erasePref, updateQueue]
      by_cases hmem : (p, m) ∈ pref
      · rw [List.erase_append_left suf hmem]
        exact ⟨suf ++ out, by simp [List.append_assoc]⟩
      · rw [List.erase_append_right suf hmem, List.erase_of_not_mem hmem]
        exact ⟨suf.erase (p, m) ++ out, by simp [List.append_assoc]⟩

/-- `erasePref` never increases the length of the tracked prefix. -/
theorem length_erasePref_le {N : ℕ} {Msg : Type} [DecidableEq Msg]
    (pref : List (Fin N × Msg)) (e : Event N Msg) :
    (erasePref pref e).length ≤ pref.length := by
  cases e with
  | mk p m? =>
    cases m? with
    | none => exact Nat.le_refl _
    | some m => exact List.length_erase_le

/-- Receiving the head message of a non-empty tracked prefix strictly decreases its length. -/
theorem length_erasePref_lt_of_head {N : ℕ} {Msg : Type} [DecidableEq Msg]
    (x : Fin N × Msg) (tl : List (Fin N × Msg)) :
    (erasePref (x :: tl) ⟨x.1, some x.2⟩).length < (x :: tl).length := by
  simp [erasePref]

/-- Executing an event `e` different from `⟨x.1, some x.2⟩` preserves the head `x` of a tracked
prefix. -/
theorem erasePref_cons_of_ne {N : ℕ} {Msg : Type} [DecidableEq Msg]
    (x : Fin N × Msg) (tl : List (Fin N × Msg)) {e : Event N Msg}
    (hne : e ≠ ⟨x.1, some x.2⟩) :
    erasePref (x :: tl) e = x :: erasePref tl e := by
  cases e with
  | mk p m? =>
    cases m? with
    | none => rfl
    | some m =>
      have hpair : (p, m) ≠ x := by
        intro hEq
        apply hne
        cases x
        cases hEq
        rfl
      simp [erasePref, beq_false_of_ne (Ne.symm hpair)]

/-- Multiplicity accounting for a single `erasePref` step: the count of `(p, m)` in `pref` drops
by at most `1`, and only when `e = ⟨p, some m⟩`. -/
theorem count_erasePref_le {N : ℕ} {Msg : Type} [DecidableEq Msg]
    (pref : List (Fin N × Msg)) (e : Event N Msg) (p : Fin N) (m : Msg) :
    pref.count (p, m) ≤
      (erasePref pref e).count (p, m) + (if e = ⟨p, some m⟩ then 1 else 0) := by
  cases e with
  | mk q m? =>
    cases m? with
    | none =>
      simp [erasePref]
    | some m' =>
      by_cases hEq : (q, m') = (p, m)
      · cases hEq
        simp only [erasePref, ↓reduceIte]
        rw [List.count_erase_self]
        omega
      · have hene : (⟨q, some m'⟩ : Event N Msg) ≠ ⟨p, some m⟩ := by
          intro h
          apply hEq
          cases h
          rfl
        simp only [erasePref, hene, ↓reduceIte, Nat.add_zero]
        rw [List.count_erase_of_ne (Ne.symm hEq)]

/-- Track a prefix `pref₀` across `k` steps of an infinite run `ρ` starting at time `t`. -/
def prefAfter {N : ℕ} {Msg : Type} [DecidableEq Msg]
    (ρ : ℕ → Event N Msg) (t : ℕ) (pref₀ : List (Fin N × Msg)) : ℕ → List (Fin N × Msg)
  | 0 => pref₀
  | k + 1 => erasePref (prefAfter ρ t pref₀ k) (ρ (t + k))

/-- `prefAfter` has non-increasing length in `k`. -/
theorem length_prefAfter_mono {N : ℕ} {Msg : Type} [DecidableEq Msg]
    (ρ : ℕ → Event N Msg) (t : ℕ) (pref₀ : List (Fin N × Msg)) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
      (prefAfter ρ t pref₀ k₂).length ≤ (prefAfter ρ t pref₀ k₁).length := by
  intro k₁ k₂ hle
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    exact Nat.le_trans (length_erasePref_le (prefAfter ρ t pref₀ m) (ρ (t + m))) ih

/-- Multiplicity accounting across `k` steps of `prefAfter`: every copy of `(p, m)` missing from
`prefAfter ρ t pref₀ k` must have been delivered by an event `ρ (t + i) = ⟨p, some m⟩` with
`i < k`. -/
theorem count_prefAfter_le {N : ℕ} {Msg : Type} [DecidableEq Msg]
    (ρ : ℕ → Event N Msg) (t : ℕ) (pref₀ : List (Fin N × Msg))
    (p : Fin N) (m : Msg) (k : ℕ) :
    pref₀.count (p, m) ≤
      (prefAfter ρ t pref₀ k).count (p, m) +
        ((List.range k).filter (fun i => decide (ρ (t + i) = ⟨p, some m⟩))).length := by
  induction k with
  | zero => simp [prefAfter]
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, prefAfter]
    have hstep := count_erasePref_le (prefAfter ρ t pref₀ k) (ρ (t + k)) p m
    have hfilt :
        ((List.filter (fun i => decide (ρ (t + i) = ⟨p, some m⟩)) [k])).length =
          if ρ (t + k) = ⟨p, some m⟩ then 1 else 0 := by
      by_cases h : ρ (t + k) = ⟨p, some m⟩ <;> simp [h]
    rw [hfilt]
    omega

/-- Filtering a list by a predicate commutes with `List.erase` when the erased element satisfies
the predicate. -/
theorem filter_erase_of_pos {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (pred : α → Bool) {x : α} (hx : pred x = true) :
    (l.erase x).filter pred = (l.filter pred).erase x := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    by_cases hax : a = x
    · subst hax
      simp [hx]
    · have hne : (a == x) = false := beq_false_of_ne hax
      cases hpa : pred a
      · simp [hne, hpa, ih]
      · simp [hne, hpa, ih]

/-- Finding the first element satisfying `pred` returns the head of `l.filter pred`. -/
theorem find?_eq_head?_filter {α : Type} (l : List α) (pred : α → Bool) :
    l.find? pred = (l.filter pred).head? := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases hpa : pred a
    · rw [List.find?_cons, List.filter_cons, hpa]
      exact ih
    · rw [List.find?_cons, List.filter_cons, hpa]
      rfl

/-! ## Section 3: Constructive `p`-Free Admissible Run Extension -/

/-- For `2 ≤ N`, pick a deterministic process distinct from `p`. -/
def otherProc {N : ℕ} (hN : 2 ≤ N) (p : Fin N) : Fin N :=
  if p.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- `otherProc hN p` is strictly distinct from `p`. -/
theorem otherProc_ne {N : ℕ} (hN : 2 ≤ N) (p : Fin N) : otherProc hN p ≠ p := by
  unfold otherProc
  split_ifs with h0
  · intro hEq
    have hv : (1 : ℕ) = p.val := congrArg Fin.val hEq
    omega
  · intro hEq
    have hv : (0 : ℕ) = p.val := congrArg Fin.val hEq
    omega

/-- Event chosen at step `k` by the deterministic `p`-free fair scheduler given queue `q`. -/
def procFreeEvent {N : ℕ} {Msg : Type} (hN : 2 ≤ N) (p : Fin N)
    (k : ℕ) (q : List (Fin N × Msg)) : Event N Msg :=
  if k % 2 = 0 then
    let cand : Fin N := ⟨(k / 2) % N, Nat.mod_lt _ (by omega)⟩
    ⟨if cand = p then otherProc hN p else cand, none⟩
  else
    match q.find? (fun x => decide (x.1 ≠ p)) with
    | some xm => ⟨xm.1, some xm.2⟩
    | none => ⟨otherProc hN p, none⟩

/-- Every event chosen by `procFreeEvent` runs at a process strictly distinct from `p`. -/
theorem procFreeEvent_proc_ne {N : ℕ} {Msg : Type} (hN : 2 ≤ N) (p : Fin N)
    (k : ℕ) (q : List (Fin N × Msg)) :
    (procFreeEvent hN p k q).proc ≠ p := by
  unfold procFreeEvent
  split_ifs with heven
  · dsimp only
    split_ifs with hcand
    · exact otherProc_ne hN p
    · exact hcand
  · cases hfind : q.find? (fun x => decide (x.1 ≠ p)) with
    | none => exact otherProc_ne hN p
    | some xm =>
      have hpred : decide (xm.1 ≠ p) = true :=
        List.find?_some (p := fun x : Fin N × Msg => decide (x.1 ≠ p)) hfind
      exact of_decide_eq_true hpred

/-- Every event chosen by `procFreeEvent` is applicable whenever `Multiset.ofList q = C.buf`. -/
theorem procFreeEvent_applicable {N : ℕ} {State Msg : Type}
    (hN : 2 ≤ N) (p : Fin N) (k : ℕ)
    (C : Config N State Msg) (q : List (Fin N × Msg)) (hq : Multiset.ofList q = C.buf) :
    Applicable C (procFreeEvent hN p k q) := by
  unfold procFreeEvent
  split_ifs with heven
  · exact trivial
  · cases hfind : q.find? (fun x => decide (x.1 ≠ p)) with
    | none => exact trivial
    | some xm =>
      simp only [Applicable]
      rw [← hq, Multiset.mem_coe]
      exact List.mem_of_find?_eq_some hfind

/-- Simultaneous `(Config, Queue)` trajectory generated by `procFreeEvent`. -/
def procFreeState {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (hN : 2 ≤ N) (p : Fin N)
    (C₀ : Config N State Msg) (q₀ : List (Fin N × Msg)) :
    ℕ → Config N State Msg × List (Fin N × Msg)
  | 0 => (C₀, q₀)
  | k + 1 =>
    let st := procFreeState P hN p C₀ q₀ k
    let e := procFreeEvent hN p k st.2
    let out := (P.step e.proc (st.1.state e.proc) (st.1.decided e.proc) e.msg).2.2
    (stepConfig P st.1 e, updateQueue st.2 e out)

/-- The infinite `p`-free fair event stream starting from `(C₀, q₀)`. -/
def procFreeRun {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (hN : 2 ≤ N) (p : Fin N)
    (C₀ : Config N State Msg) (q₀ : List (Fin N × Msg)) (k : ℕ) : Event N Msg :=
  procFreeEvent hN p k (procFreeState P hN p C₀ q₀ k).2

/-- The configuration component of `procFreeState` agrees with `runConfig`. -/
theorem procFreeState_fst {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (hN : 2 ≤ N) (p : Fin N)
    (C₀ : Config N State Msg) (q₀ : List (Fin N × Msg)) (k : ℕ) :
    (procFreeState P hN p C₀ q₀ k).1 = runConfig P C₀ (procFreeRun P hN p C₀ q₀) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [procFreeState, runConfig, procFreeRun, ih]

/-- The queue invariant `Multiset.ofList q_k = C_k.buf` holds at every step `k` of `procFreeState`. -/
theorem procFreeState_queue_eq {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (hN : 2 ≤ N) (p : Fin N)
    (C₀ : Config N State Msg) (q₀ : List (Fin N × Msg)) (hq₀ : Multiset.ofList q₀ = C₀.buf)
    (k : ℕ) :
    Multiset.ofList (procFreeState P hN p C₀ q₀ k).2 = (procFreeState P hN p C₀ q₀ k).1.buf := by
  induction k with
  | zero => exact hq₀
  | succ k ih =>
    simp only [procFreeState, stepConfig]
    rw [ofList_updateQueue, ih]

/-- Every step of `procFreeRun` is valid (applicable). -/
theorem procFreeRun_valid {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (hN : 2 ≤ N) (p : Fin N)
    (C₀ : Config N State Msg) (q₀ : List (Fin N × Msg)) (hq₀ : Multiset.ofList q₀ = C₀.buf) :
    ValidRun P C₀ (procFreeRun P hN p C₀ q₀) := by
  intro k
  rw [← procFreeState_fst P hN p C₀ q₀ k]
  exact procFreeEvent_applicable hN p k _ _ (procFreeState_queue_eq P hN p C₀ q₀ hq₀ k)

/-- Every event in `procFreeRun` has process strictly distinct from `p`. -/
theorem procFreeRun_proc_ne {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (hN : 2 ≤ N) (p : Fin N)
    (C₀ : Config N State Msg) (q₀ : List (Fin N × Msg)) (k : ℕ) :
    (procFreeRun P hN p C₀ q₀ k).proc ≠ p :=
  procFreeEvent_proc_ne hN p k _

/-- Helper: splice a finite schedule `σ` before an infinite tail run `ρ_tail`. -/
def spliceRun {N : ℕ} {Msg : Type}
    (σ : Schedule N Msg) (ρ_tail : ℕ → Event N Msg) (t : ℕ) : Event N Msg :=
  if h : t < σ.length then σ[t] else ρ_tail (t - σ.length)

/-- For `t ≤ σ.length`, `runConfig` along `spliceRun σ ρ_tail` equals `applySched` on `σ.take t`. -/
theorem runConfig_spliceRun_le {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C_init : Config N State Msg)
    (σ : Schedule N Msg) (ρ_tail : ℕ → Event N Msg) :
    ∀ t ≤ σ.length,
      runConfig P C_init (spliceRun σ ρ_tail) t = applySched P C_init (σ.take t) := by
  intro t ht
  induction t with
  | zero => simp [runConfig]
  | succ t ih =>
    have hlt : t < σ.length := Nat.lt_of_succ_le ht
    rw [runConfig, ih (Nat.le_of_lt hlt), spliceRun, dite_eq_left_of_eq_true (eq_true hlt)]
    rw [List.take_succ_eq_append_getElem hlt, applySched_append]
    rfl

/-- At `t = σ.length + k`, `runConfig` along `spliceRun σ ρ_tail` equals `runConfig` of `ρ_tail`
starting from `applySched P C_init σ`. -/
theorem runConfig_spliceRun_add {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (C_init : Config N State Msg)
    (σ : Schedule N Msg) (ρ_tail : ℕ → Event N Msg) (k : ℕ) :
    runConfig P C_init (spliceRun σ ρ_tail) (σ.length + k) =
      runConfig P (applySched P C_init σ) ρ_tail k := by
  induction k with
  | zero =>
    rw [Nat.add_zero, runConfig_spliceRun_le P C_init σ ρ_tail σ.length (Nat.le_refl _),
      List.take_length]
    rfl
  | succ k ih =>
    rw [← Nat.add_assoc, runConfig, ih, spliceRun]
    have hnot : ¬ (σ.length + k < σ.length) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot), Nat.add_sub_cancel_left]
    rfl

/-- Splicing an applicable finite schedule `σ` with a valid tail run from `applySched P C_init σ`
produces a valid infinite run from `C_init`. -/
theorem validRun_spliceRun {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) {C_init : Config N State Msg}
    {σ : Schedule N Msg} {ρ_tail : ℕ → Event N Msg}
    (hσ : ApplicableSched P C_init σ)
    (htail : ValidRun P (applySched P C_init σ) ρ_tail) :
    ValidRun P C_init (spliceRun σ ρ_tail) := by
  intro t
  by_cases hlt : t < σ.length
  · rw [runConfig_spliceRun_le P C_init σ ρ_tail t (Nat.le_of_lt hlt), spliceRun,
      dite_eq_left_of_eq_true (eq_true hlt)]
    have hsplit : σ = σ.take t ++ σ[t] :: σ.drop (t + 1) := by
      have h1 := (List.take_append_drop t σ).symm
      rw [List.drop_eq_getElem_cons hlt] at h1
      exact h1
    rw [hsplit, applicableSched_append] at hσ
    exact hσ.2.1
  · have hge : σ.length ≤ t := Nat.le_of_not_lt hlt
    have hk : t = σ.length + (t - σ.length) := (Nat.add_sub_of_le hge).symm
    rw [hk, runConfig_spliceRun_add, spliceRun]
    have hnot : ¬ (σ.length + (t - σ.length) < σ.length) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot), Nat.add_sub_cancel_left]
    exact htail (t - σ.length)

/-- Every process `q ≠ p` executes infinitely often in `procFreeRun`. -/
theorem procFreeRun_nonFaulty {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (hN : 2 ≤ N) (p : Fin N)
    (C₀ : Config N State Msg) (q₀ : List (Fin N × Msg)) :
    ∀ q : Fin N, q ≠ p → NonFaulty (procFreeRun P hN p C₀ q₀) q := by
  intro q hqp t
  let r := t * N + q.val
  refine ⟨2 * r, ?_, ?_⟩
  · have htn : t ≤ t * N := Nat.le_mul_of_pos_right t (by omega)
    omega
  · unfold procFreeRun procFreeEvent
    have heven : (2 * r) % 2 = 0 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true heven)]
    have hdiv : (2 * r) / 2 = r := by omega
    have hmod : r % N = q.val := by
      dsimp only [r]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
    have hcand : (⟨(2 * r / 2) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = q := by
      apply Fin.ext
      simp only [hdiv, hmod]
    dsimp only
    rw [hcand, ite_eq_right_of_eq_false _ _ (eq_false hqp)]

/-- Filtered-queue prefix invariant along `procFreeRun`: starting at step `t₀` with
`pref₀ = q_{t₀}.filter (·.1 ≠ p)`, at every `k`, `prefAfter` remains a prefix of
`q_{t₀ + k}.filter (·.1 ≠ p)`. -/
private theorem prefAfter_isPrefix_procFreeFilter {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (hN : 2 ≤ N) (p : Fin N)
    (C₀ : Config N State Msg) (q₀ : List (Fin N × Msg)) (t₀ : ℕ) (k : ℕ) :
    prefAfter (procFreeRun P hN p C₀ q₀) t₀
      ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p))) k <+:
      (procFreeState P hN p C₀ q₀ (t₀ + k)).2.filter (fun x => decide (x.1 ≠ p)) := by
  induction k with
  | zero =>
    simp [prefAfter]
  | succ k ih =>
    rw [← Nat.add_assoc, prefAfter]
    simp only [procFreeState]
    set e := procFreeEvent hN p (t₀ + k) (procFreeState P hN p C₀ q₀ (t₀ + k)).2
    have hne : e.proc ≠ p := procFreeEvent_proc_ne hN p (t₀ + k) _
    have hq_filt :
        (updateQueue (procFreeState P hN p C₀ q₀ (t₀ + k)).2 e
          (P.step e.proc ((procFreeState P hN p C₀ q₀ (t₀ + k)).1.state e.proc)
            ((procFreeState P hN p C₀ q₀ (t₀ + k)).1.decided e.proc) e.msg).2.2).filter
            (fun x => decide (x.1 ≠ p)) =
        updateQueue
          ((procFreeState P hN p C₀ q₀ (t₀ + k)).2.filter (fun x => decide (x.1 ≠ p)))
          e
          ((P.step e.proc ((procFreeState P hN p C₀ q₀ (t₀ + k)).1.state e.proc)
            ((procFreeState P hN p C₀ q₀ (t₀ + k)).1.decided e.proc) e.msg).2.2.filter
              (fun x => decide (x.1 ≠ p))) := by
      cases he : e with
      | mk q m? =>
        cases m? with
        | none =>
          simp only [updateQueue, List.filter_append]
        | some m =>
          have hqp : decide ((q, m).1 ≠ p) = true := by
            rw [he] at hne
            exact decide_eq_true hne
          simp only [updateQueue, List.filter_append]
          rw [filter_erase_of_pos _ (fun x : Fin N × Msg => decide (x.1 ≠ p)) hqp]
    rw [hq_filt]
    exact isPrefix_erasePref_updateQueue ih e _

/-- Every odd step of `procFreeRun` strictly shrinks any non-empty tracked filtered prefix. -/
private theorem prefAfter_shrink_at_odd {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (hN : 2 ≤ N) (p : Fin N)
    (C₀ : Config N State Msg) (q₀ : List (Fin N × Msg)) (t₀ k : ℕ)
    (hodd : (t₀ + k) % 2 = 1)
    (hpos : 0 < (prefAfter (procFreeRun P hN p C₀ q₀) t₀
      ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p))) k).length) :
    (prefAfter (procFreeRun P hN p C₀ q₀) t₀
      ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p))) (k + 1)).length <
    (prefAfter (procFreeRun P hN p C₀ q₀) t₀
      ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p))) k).length := by
  have hpref := prefAfter_isPrefix_procFreeFilter P hN p C₀ q₀ t₀ k
  cases hcur : prefAfter (procFreeRun P hN p C₀ q₀) t₀
      ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p))) k with
  | nil =>
    rw [hcur] at hpos
    exact False.elim (Nat.lt_irrefl 0 hpos)
  | cons hd tl =>
    rw [hcur] at hpref
    rcases hpref with ⟨suf, hsuf⟩
    have hfind :
        (procFreeState P hN p C₀ q₀ (t₀ + k)).2.find? (fun x => decide (x.1 ≠ p)) = some hd := by
      rw [find?_eq_head?_filter, ← hsuf]
      rfl
    have hev : procFreeRun P hN p C₀ q₀ (t₀ + k) = ⟨hd.1, some hd.2⟩ := by
      dsimp only [procFreeRun, procFreeEvent]
      have hne0 : (t₀ + k) % 2 ≠ 0 := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne0), hfind]
    rw [prefAfter, hcur, hev]
    exact length_erasePref_lt_of_head hd tl

/-- Within `2 * m` steps, any filtered prefix of length `≤ m` shrinks to length `0` under
`procFreeRun`. -/
private theorem prefAfter_empty_within {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (hN : 2 ≤ N) (p : Fin N)
    (C₀ : Config N State Msg) (q₀ : List (Fin N × Msg)) (t₀ : ℕ) :
    ∀ (m k : ℕ),
      (prefAfter (procFreeRun P hN p C₀ q₀) t₀
        ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p))) k).length ≤ m →
      (prefAfter (procFreeRun P hN p C₀ q₀) t₀
        ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p))) (k + 2 * m)).length =
        0 := by
  intro m
  induction m with
  | zero =>
    intro k hk
    simpa using Nat.eq_zero_of_le_zero hk
  | succ m ih =>
    intro k hk
    have hle2 :
        (prefAfter (procFreeRun P hN p C₀ q₀) t₀
          ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p))) (k + 2)).length ≤
          m := by
      by_cases h0 :
          (prefAfter (procFreeRun P hN p C₀ q₀) t₀
            ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p))) k).length = 0
      · have hmono := length_prefAfter_mono (procFreeRun P hN p C₀ q₀) t₀
          ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p)))
          (k₁ := k) (k₂ := k + 2) (by omega)
        omega
      · have hpos :
            0 < (prefAfter (procFreeRun P hN p C₀ q₀) t₀
              ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p))) k).length :=
          Nat.pos_of_ne_zero h0
        by_cases hodd : (t₀ + k) % 2 = 1
        · have h1 := prefAfter_shrink_at_odd P hN p C₀ q₀ t₀ k hodd hpos
          have h2 := length_prefAfter_mono (procFreeRun P hN p C₀ q₀) t₀
            ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p)))
            (k₁ := k + 1) (k₂ := k + 2) (by omega)
          omega
        · have hodd1 : (t₀ + (k + 1)) % 2 = 1 := by omega
          by_cases h10 :
              (prefAfter (procFreeRun P hN p C₀ q₀) t₀
                ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p)))
                (k + 1)).length = 0
          · have h2 := length_prefAfter_mono (procFreeRun P hN p C₀ q₀) t₀
              ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p)))
              (k₁ := k + 1) (k₂ := k + 2) (by omega)
            omega
          · have hpos1 :
                0 < (prefAfter (procFreeRun P hN p C₀ q₀) t₀
                  ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p)))
                  (k + 1)).length := Nat.pos_of_ne_zero h10
            have h1 := length_prefAfter_mono (procFreeRun P hN p C₀ q₀) t₀
              ((procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p)))
              (k₁ := k) (k₂ := k + 1) (by omega)
            have h2 := prefAfter_shrink_at_odd P hN p C₀ q₀ t₀ (k + 1) hodd1 hpos1
            have hk2 : k + 1 + 1 = k + 2 := by omega
            rw [hk2] at h2
            omega
    have hstep := ih (k + 2) hle2
    have hidx : k + 2 + 2 * m = k + 2 * (m + 1) := by omega
    rw [hidx] at hstep
    exact hstep

/-- Every message addressed to `q ≠ p` in the buffer at step `t₀` of `procFreeRun` is eventually
delivered. -/
theorem procFreeRun_msgFair_ne {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (hN : 2 ≤ N) (p : Fin N)
    (C₀ : Config N State Msg) (q₀ : List (Fin N × Msg)) (hq₀ : Multiset.ofList q₀ = C₀.buf)
    (t₀ : ℕ) {q : Fin N} (hqp : q ≠ p) (m : Msg)
    (hmem : (q, m) ∈ (runConfig P C₀ (procFreeRun P hN p C₀ q₀) t₀).buf) :
    ∃ t' : ℕ, t₀ ≤ t' ∧ procFreeRun P hN p C₀ q₀ t' = ⟨q, some m⟩ := by
  set ρ := procFreeRun P hN p C₀ q₀
  set pref₀ := (procFreeState P hN p C₀ q₀ t₀).2.filter (fun x => decide (x.1 ≠ p))
  have hmem_q : (q, m) ∈ (procFreeState P hN p C₀ q₀ t₀).2 := by
    rw [← Multiset.mem_coe, procFreeState_queue_eq P hN p C₀ q₀ hq₀ t₀, procFreeState_fst]
    exact hmem
  have hmem_pref : (q, m) ∈ pref₀ := by
    exact List.mem_filter.mpr ⟨hmem_q, decide_eq_true hqp⟩
  have hpos_count : 0 < pref₀.count (q, m) := List.count_pos_iff.mpr hmem_pref
  let K := 2 * pref₀.length
  have hempty_len : (prefAfter ρ t₀ pref₀ K).length = 0 := by
    have h := prefAfter_empty_within P hN p C₀ q₀ t₀ pref₀.length 0 (Nat.le_refl _)
    rw [Nat.zero_add] at h
    exact h
  have hempty : prefAfter ρ t₀ pref₀ K = [] := List.eq_nil_of_length_eq_zero hempty_len
  have hcnt := count_prefAfter_le ρ t₀ pref₀ q m K
  rw [hempty, List.count_nil, Nat.zero_add] at hcnt
  have hfilt_pos :
      0 < ((List.range K).filter (fun i => decide (ρ (t₀ + i) = ⟨q, some m⟩))).length :=
    Nat.lt_of_lt_of_le hpos_count hcnt
  have hne : (List.range K).filter (fun i => decide (ρ (t₀ + i) = ⟨q, some m⟩)) ≠ [] :=
    List.ne_nil_of_length_pos hfilt_pos
  rcases List.exists_mem_of_ne_nil _ hne with ⟨i, hi⟩
  rw [List.mem_filter] at hi
  exact ⟨t₀ + i, Nat.le_add_right t₀ i, of_decide_eq_true hi.2⟩

/-- Splicing a finite applicable schedule `σ` with `procFreeRun` produces an admissible run with
at most one faulty process (`p`). -/
theorem spliceRun_procFree_admissible {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    (P : ConsensusProtocol N State Msg) (hN : 2 ≤ N) (p : Fin N)
    {C_init : Config N State Msg} {σ : Schedule N Msg} (hσ : ApplicableSched P C_init σ)
    (q₀ : List (Fin N × Msg)) (hq₀ : Multiset.ofList q₀ = (applySched P C_init σ).buf) :
    AdmissibleRun P C_init (spliceRun σ (procFreeRun P hN p (applySched P C_init σ) q₀)) := by
  set C := applySched P C_init σ
  set ρ_tail := procFreeRun P hN p C q₀
  set ρ := spliceRun σ ρ_tail
  have hvalid : ValidRun P C_init ρ :=
    validRun_spliceRun P hσ (procFreeRun_valid P hN p C q₀ hq₀)
  have hnf_ne : ∀ q : Fin N, q ≠ p → NonFaulty ρ q := by
    intro q hqp t
    rcases procFreeRun_nonFaulty P hN p C q₀ q hqp t with ⟨k, hkt, hproc⟩
    refine ⟨σ.length + k, by omega, ?_⟩
    dsimp only [ρ, spliceRun]
    have hnot : ¬ (σ.length + k < σ.length) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot), Nat.add_sub_cancel_left]
    exact hproc
  have hf_faulty : ¬ NonFaulty ρ p := by
    intro hnf
    rcases hnf σ.length with ⟨t', ht', hproc⟩
    dsimp only [ρ, spliceRun] at hproc
    have hnot : ¬ (t' < σ.length) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)] at hproc
    exact procFreeRun_proc_ne P hN p C q₀ (t' - σ.length) hproc
  refine ⟨hvalid, ⟨p, hnf_ne⟩, ?_⟩
  intro t q m hnf hmem
  have hqp : q ≠ p := fun hEq => hf_faulty (hEq ▸ hnf)
  by_cases hge : σ.length ≤ t
  · have ht : t = σ.length + (t - σ.length) := (Nat.add_sub_of_le hge).symm
    rw [ht, runConfig_spliceRun_add] at hmem
    rcases procFreeRun_msgFair_ne P hN p C q₀ hq₀ (t - σ.length) hqp m hmem with ⟨k', hk', hev⟩
    refine ⟨σ.length + k', by omega, ?_⟩
    dsimp only [ρ, spliceRun]
    have hnot : ¬ (σ.length + k' < σ.length) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot), Nat.add_sub_cancel_left]
    exact hev
  · -- Either `(q, m)` is delivered before `σ.length`, or it survives into `C.buf` at `σ.length`.
    by_cases hdeliv : ∃ u : ℕ, t ≤ u ∧ u < σ.length ∧ ρ u = ⟨q, some m⟩
    · rcases hdeliv with ⟨u, htu, _, hev⟩
      exact ⟨u, htu, hev⟩
    · have hsurv : ∀ u : ℕ, t ≤ u → u ≤ σ.length →
          (q, m) ∈ (runConfig P C_init ρ u).buf := by
        intro u htu hu
        induction u with
        | zero =>
          have ht0 : t = 0 := by omega
          subst ht0
          exact hmem
        | succ u ih =>
          by_cases htu' : t ≤ u
          · have hprev := ih htu' (Nat.le_of_succ_le hu)
            have hne_ev : ρ u ≠ ⟨q, some m⟩ := fun hev => hdeliv ⟨u, htu', by omega, hev⟩
            have happ_next : Applicable (stepConfig P (runConfig P C_init ρ u) (ρ u)) ⟨q, some m⟩ :=
              applicable_stepConfig_of_ne P _ hne_ev hprev
            exact happ_next
          · have htu_eq : u + 1 = t := by omega
            rw [htu_eq]
            exact hmem
      have hmemC : (q, m) ∈ (runConfig P C ρ_tail 0).buf := by
        have h1 := hsurv σ.length (by omega) (Nat.le_refl _)
        have h2 : runConfig P C_init ρ (σ.length + 0) = runConfig P C ρ_tail 0 :=
          runConfig_spliceRun_add P C_init σ ρ_tail 0
        rw [Nat.add_zero] at h2
        rw [← h2]
        exact h1
      rcases procFreeRun_msgFair_ne P hN p C q₀ hq₀ 0 hqp m hmemC with ⟨k', _, hev⟩
      refine ⟨σ.length + k', by omega, ?_⟩
      dsimp only [ρ, spliceRun]
      have hnot : ¬ (σ.length + k' < σ.length) := by omega
      rw [dite_eq_right_of_eq_false (eq_false hnot), Nat.add_sub_cancel_left]
      exact hev

/-- **1-Crash-Resilient `p`-Free Deciding Extension:** Under `2 ≤ N` and `TotalCorrect P`, from
any reachable configuration `C` and any single process `p : Fin N`, there exists a finite
`p`-free applicable schedule `τ` reaching a deciding configuration. -/
theorem exists_procFree_deciding_sched {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} (hN : 2 ≤ N) (htot : TotalCorrect P)
    {C : Config N State Msg} (hC : Reachable P C) (p : Fin N) :
    ∃ (τ : Schedule N Msg) (b : Bool),
      ApplicableSched P C τ ∧ ProcFree p τ ∧ HasDecision (applySched P C τ) b := by
  rcases hC with ⟨inp, σ, hσ, rfl⟩
  obtain ⟨q₀, hq₀⟩ := Quotient.exists_rep (applySched P (initConfig P inp) σ).buf
  have hq₀' : Multiset.ofList q₀ = (applySched P (initConfig P inp) σ).buf := hq₀
  set C := applySched P (initConfig P inp) σ
  set ρ_tail := procFreeRun P hN p C q₀
  set ρ := spliceRun σ ρ_tail
  have hadm : AdmissibleRun P (initConfig P inp) ρ :=
    spliceRun_procFree_admissible P hN p hσ q₀ hq₀'
  rcases htot inp ρ hadm with ⟨t, b, hdec⟩
  by_cases hle : t ≤ σ.length
  · -- Decision already occurred at or before `σ.length`, so `C` itself has decision `b`.
    have hcfg : runConfig P (initConfig P inp) ρ t = applySched P (initConfig P inp) (σ.take t) :=
      runConfig_spliceRun_le P (initConfig P inp) σ ρ_tail t hle
    rw [hcfg] at hdec
    have hsplit : σ = σ.take t ++ σ.drop t := (List.take_append_drop t σ).symm
    have hCdec : HasDecision C b := by
      dsimp only [C]
      rw [hsplit, applySched_append]
      exact hasDecision_applySched_mono P (σ.drop t) hdec
    exact ⟨[], b, trivial, fun _ hm => False.elim (List.not_mem_nil hm), hCdec⟩
  · let k := t - σ.length
    have ht : t = σ.length + k := by omega
    rw [ht, runConfig_spliceRun_add] at hdec
    have hvalid_tail : ValidRun P C ρ_tail := procFreeRun_valid P hN p C q₀ hq₀'
    refine ⟨runSched ρ_tail k, b, validRun_applicableSched P hvalid_tail k, ?_, ?_⟩
    · intro e he
      rw [runSched, List.mem_ofFn] at he
      rcases he with ⟨i, rfl⟩
      exact procFreeRun_proc_ne P hN p C q₀ i.val
    · rw [← runConfig_eq_applySched]
      exact hdec

/-- Every reachable configuration of a `TotalCorrect` protocol with `2 ≤ N` can reach at least one
decision value (`false` or `true`). -/
theorem reachable_exists_reachableVal {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} (hN : 2 ≤ N) (htot : TotalCorrect P)
    {C : Config N State Msg} (hC : Reachable P C) :
    ∃ b : Bool, ReachableVal P C b := by
  rcases exists_procFree_deciding_sched hN htot hC ⟨0, by omega⟩ with ⟨τ, b, hτ, _, hdec⟩
  exact ⟨b, applySched P C τ, ⟨τ, hτ, rfl⟩, hdec⟩

/-- Under `2 ≤ N`, `Valid P` and `TotalCorrect P` imply `Nontrivial P`. -/
theorem valid_and_totalCorrect_implies_nontrivial {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} (hN : 2 ≤ N)
    (hval : Valid P) (htot : TotalCorrect P) :
    Nontrivial P := by
  intro b
  have hinit : Reachable P (initConfig P (fun _ => b)) := reachable_init P (fun _ => b)
  rcases reachable_exists_reachableVal hN htot hinit with ⟨b', C', hreach, hdec⟩
  have heq : b' = b := hval b C' hreach b' hdec
  subst heq
  exact ⟨C', reachable_trans P hinit hreach, hdec⟩

/-! ## Section 4: Discrete Intermediate Value & FLP Lemma 2 (Bivalent Initial Configuration) -/

/-- **Discrete Intermediate Value Lemma:** Any Boolean function on `Fin (n + 1)` that is `false`
at `0` and `true` at `n` flips from `false` to `true` across some adjacent pair `(i, i + 1)`. -/
theorem exists_adjacent_switch :
    ∀ {n : ℕ} (f : Fin (n + 1) → Bool),
      f ⟨0, Nat.zero_lt_succ n⟩ = false →
      f ⟨n, Nat.lt_succ_self n⟩ = true →
      ∃ i : Fin n, f ⟨i.val, by omega⟩ = false ∧ f ⟨i.val + 1, by omega⟩ = true := by
  intro n
  induction n with
  | zero =>
    intro f h0 h1
    rw [h0] at h1
    cases h1
  | succ n ih =>
    intro f h0 h1
    by_cases hmid : f ⟨n, by omega⟩ = false
    · exact ⟨⟨n, Nat.lt_succ_self n⟩, hmid, h1⟩
    · have hmid_true : f ⟨n, by omega⟩ = true := by
        cases h : f ⟨n, by omega⟩
        · exact False.elim (hmid h)
        · rfl
      let g : Fin (n + 1) → Bool := fun j => f ⟨j.val, by omega⟩
      rcases ih g h0 hmid_true with ⟨i, hi0, hi1⟩
      exact ⟨⟨i.val, by omega⟩, hi0, hi1⟩

/-- Adjacent-coordinate input interpolation chain between `inp₀` and `inp₁`: at index `k`, the
first `k` processes take `inp₁` and the remaining processes take `inp₀`. -/
def inpChain {N : ℕ} (inp₀ inp₁ : Fin N → Bool) (k : Fin (N + 1)) : Fin N → Bool :=
  fun j => if j.val < k.val then inp₁ j else inp₀ j

/-- Consecutive initial configurations along `inpChain` agree at every process except `i`. -/
theorem initConfig_inpChain_agreeExcept {N : ℕ} {State Msg : Type}
    (P : ConsensusProtocol N State Msg) (inp₀ inp₁ : Fin N → Bool) (i : Fin N) :
    AgreeExcept i
      (initConfig P (inpChain inp₀ inp₁ ⟨i.val, by omega⟩))
      (initConfig P (inpChain inp₀ inp₁ ⟨i.val + 1, by omega⟩)) := by
  refine ⟨?_, ?_, rfl⟩
  · intro q hqi
    have hne : q.val ≠ i.val := fun h => hqi (Fin.ext h)
    have hiff : (q.val < i.val) ↔ (q.val < i.val + 1) := by omega
    simp only [initConfig, inpChain, hiff]
  · intro q _
    rfl

/-- **FLP Lemma 2 (Existence of a Bivalent Initial Configuration, Fischer–Lynch–Paterson 1985):**
Every deterministic asynchronous consensus protocol on `N ≥ 2` processes satisfying Partial
Correctness (`Agreement P ∧ Nontrivial P`) and `1`-crash-resilient termination (`TotalCorrect P`)
has at least one bivalent initial configuration. -/
theorem flp85_exists_bivalent_initial {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} (hN : 2 ≤ N)
    (hpc : PartiallyCorrect P) (htot : TotalCorrect P) :
    ∃ inp : Fin N → Bool, IsBivalent P (initConfig P inp) := by
  classical
  by_contra hno
  push Not at hno
  -- Every initial configuration is univalent (`0`-valent or `1`-valent).
  have hval_init : ∀ inp : Fin N → Bool, ∃ b : Bool, IsValValent P (initConfig P inp) b := by
    intro inp
    exact exists_isValValent_of_not_bivalent
      (reachable_exists_reachableVal hN htot (reachable_init P inp)) (hno inp)
  -- By Nontriviality, some initial configuration reaches `false` (hence is `0`-valent)
  -- and some initial configuration reaches `true` (hence is `1`-valent).
  rcases hpc.2 false with ⟨C₀, ⟨inp₀, hreach₀⟩, hdec₀⟩
  rcases hpc.2 true with ⟨C₁, ⟨inp₁, hreach₁⟩, hdec₁⟩
  have h0val : IsValValent P (initConfig P inp₀) false := by
    rcases hval_init inp₀ with ⟨b, hb⟩
    have hr0 : ReachableVal P (initConfig P inp₀) false := ⟨C₀, hreach₀, hdec₀⟩
    cases b
    · exact hb
    · exact False.elim (hb.2 hr0)
  have h1val : IsValValent P (initConfig P inp₁) true := by
    rcases hval_init inp₁ with ⟨b, hb⟩
    have hr1 : ReachableVal P (initConfig P inp₁) true := ⟨C₁, hreach₁, hdec₁⟩
    cases b
    · exact False.elim (hb.2 hr1)
    · exact hb
  -- Assign each configuration in the adjacent-input chain its unique valency bit.
  let valBit : Fin (N + 1) → Bool := fun k =>
    if IsValValent P (initConfig P (inpChain inp₀ inp₁ k)) true then true else false
  have hvalBit_spec : ∀ k : Fin (N + 1),
      IsValValent P (initConfig P (inpChain inp₀ inp₁ k)) (valBit k) := by
    intro k
    dsimp only [valBit]
    split_ifs with h1
    · exact h1
    · rcases hval_init (inpChain inp₀ inp₁ k) with ⟨b, hb⟩
      cases b
      · exact hb
      · exact False.elim (h1 hb)
  have hstart : valBit ⟨0, Nat.zero_lt_succ N⟩ = false := by
    have hch : inpChain inp₀ inp₁ ⟨0, Nat.zero_lt_succ N⟩ = inp₀ := by
      funext j
      simp [inpChain]
    have h0' : IsValValent P (initConfig P (inpChain inp₀ inp₁ ⟨0, Nat.zero_lt_succ N⟩)) false := by
      rw [hch]
      exact h0val
    have hspec := hvalBit_spec ⟨0, Nat.zero_lt_succ N⟩
    exact isValValent_unique hspec h0'
  have hend : valBit ⟨N, Nat.lt_succ_self N⟩ = true := by
    have hch : inpChain inp₀ inp₁ ⟨N, Nat.lt_succ_self N⟩ = inp₁ := by
      funext j
      simp [inpChain, j.isLt]
    have h1' : IsValValent P (initConfig P (inpChain inp₀ inp₁ ⟨N, Nat.lt_succ_self N⟩)) true := by
      rw [hch]
      exact h1val
    have hspec := hvalBit_spec ⟨N, Nat.lt_succ_self N⟩
    exact isValValent_unique hspec h1'
  -- Discrete intermediate value finds adjacent initial configs differing only at process `i`
  -- with opposite valencies (`0`-valent vs `1`-valent).
  rcases exists_adjacent_switch valBit hstart hend with ⟨i, hi0, hi1⟩
  set C_a := initConfig P (inpChain inp₀ inp₁ ⟨i.val, by omega⟩)
  set C_b := initConfig P (inpChain inp₀ inp₁ ⟨i.val + 1, by omega⟩)
  have hCa_zero : IsValValent P C_a false := by
    have h := hvalBit_spec ⟨i.val, by omega⟩
    rw [hi0] at h
    exact h
  have hCb_one : IsValValent P C_b true := by
    have h := hvalBit_spec ⟨i.val + 1, by omega⟩
    rw [hi1] at h
    exact h
  -- Run an `i`-free deciding schedule `τ` from `C_a` (since process `i` may crash).
  rcases exists_procFree_deciding_sched hN htot (reachable_init P _) i with
    ⟨τ, b_dec, hτ_app, hτ_free, q, hq_dec⟩
  -- Process `q` cannot be `i` because `C_a.decided i = none` and `τ` is `i`-free.
  have hqi : q ≠ i := by
    intro hEq
    subst hEq
    rw [applySched_decided_of_procFree P C_a τ hτ_free] at hq_dec
    simp [C_a, initConfig] at hq_dec
  -- Since `C_a` and `C_b` agree off `i`, `τ` is also applicable to `C_b` and decides `b_dec`.
  have hagree : AgreeExcept i C_a C_b := initConfig_inpChain_agreeExcept P inp₀ inp₁ i
  rcases applySched_agreeExcept P hagree τ hτ_free with ⟨happ_iff, hagree_after⟩
  have hτ_app_b : ApplicableSched P C_b τ := happ_iff.mp hτ_app
  have hq_dec_b : (applySched P C_b τ).decided q = some b_dec := by
    rw [← hagree_after.2.1 q hqi]
    exact hq_dec
  have hCa_reaches : ReachableVal P C_a b_dec :=
    ⟨applySched P C_a τ, ⟨τ, hτ_app, rfl⟩, ⟨q, hq_dec⟩⟩
  have hCb_reaches : ReachableVal P C_b b_dec :=
    ⟨applySched P C_b τ, ⟨τ, hτ_app_b, rfl⟩, ⟨q, hq_dec_b⟩⟩
  cases b_dec
  · exact hCb_one.2 hCb_reaches
  · exact hCa_zero.2 hCa_reaches

/-- **FLP Lemma 2 (Validity Form):** Under `2 ≤ N`, `Agreement P`, `Valid P`, and `TotalCorrect P`,
there exists a bivalent initial configuration. -/
theorem flp85_exists_bivalent_initial_of_valid {N : ℕ} {State Msg : Type} [DecidableEq Msg]
    {P : ConsensusProtocol N State Msg} (hN : 2 ≤ N)
    (hagree : Agreement P) (hval : Valid P) (htot : TotalCorrect P) :
    ∃ inp : Fin N → Bool, IsBivalent P (initConfig P inp) :=
  flp85_exists_bivalent_initial hN
    ⟨hagree, valid_and_totalCorrect_implies_nontrivial hN hval htot⟩ htot

end PNP.FLP85InitialBivalentCore
