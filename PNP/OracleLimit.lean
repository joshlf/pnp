import PNP.FiniteOracleStages
import Mathlib.Data.Fintype.Card
import Mathlib.Computability.Primrec.List

/-!
# Monotone Stabilization and Length-Guarded Oracle Limits (`PNP.OracleLimit`)

This module bridges finite-stage oracle constructions (`PNP.FiniteOracleStages`)
to a limit oracle defined by a bounded length cutoff, without searching for an
unbounded stabilization stage.

Main components:
- **Abstract stabilization:** `bounded_monotone_stabilizes` and
  `bounded_rank_stabilizes` show classically that any bounded nondecreasing rank
  that detects every state change forces eventual constancy of the full state.
- **No-repeat finite-label scheduler:** `MarkedState`, `Plan`, `update`, and
  `states` process at most one stage per label in `Fin p`, deriving stabilization
  (`states_stabilize`) and a `≤ p` insertion bound (`states_inserted_bound`) from
  the finite label type alone.
- **Length-guarded limit oracle:** Under `LengthGuard`, `finalOracle` evaluates
  only `size q + 1` stages to decide membership of `q`, yet agrees everywhere
  with the stabilized oracle (`finalOracle_eq_stable`), differs from the
  baseline on at most `p` strings (`finalOracle_finite_support`), preserves
  every frozen defeat (`finalOracle_preserves_defeat`,
  `finalOracle_defeats_event`), and preserves any protected prefix
  (`finalOracle_prefix`).
- **Coded primitive recursion (`CodedRecursion`):** `iterate_primrec` and
  `boundedMembership_primrec` give exact sufficient conditions for a coded
  length-cutoff membership algorithm to be jointly primitive recursive.

**Scope boundary:** Stabilization is proved classically with no computable bound
on the stabilization time. The primitive-recursion theorems apply to coded
states `[Primcodable C]` with explicit hypotheses and do not identify
function-valued oracles with machine codes or postulate an internal PA
construction.
-/

namespace PNP.OracleLimit

/-- Every sequence `a : Nat → Nat` that is nondecreasing and bounded above by
`p` eventually becomes constant. This classical proof supplies no computable
bound on the stabilization time `t`. -/
theorem bounded_monotone_stabilizes (a : Nat → Nat) (p : Nat)
    (hbound : ∀ s, a s ≤ p) (hstep : ∀ s, a s ≤ a (s + 1)) :
    ∃ t, ∀ s, t ≤ s → a s = a t := by
  classical
  have hmono : Monotone a := monotone_nat_of_le_succ hstep
  induction p with
  | zero =>
      refine ⟨0, ?_⟩
      intro s _
      have hs := hbound s
      have hz := hbound 0
      omega
  | succ p ih =>
      by_cases htop : ∃ t, a t = p + 1
      · obtain ⟨t, ht⟩ := htop
        refine ⟨t, ?_⟩
        intro s hts
        have hlo := hmono hts
        have hhi := hbound s
        omega
      · apply ih
        intro s
        have hs := hbound s
        have hn : a s ≠ p + 1 := fun heq => htop ⟨s, heq⟩
        omega

/-- If every genuine change in `state` strictly increases a bounded natural
rank (`hrigid`), then the full sequence `state` eventually becomes constant. -/
theorem bounded_rank_stabilizes {S : Type*} (state : Nat → S) (rank : S → Nat)
    (p : Nat) (hbound : ∀ s, rank (state s) ≤ p)
    (hstep : ∀ s, rank (state s) ≤ rank (state (s + 1)))
    (hrigid : ∀ s, rank (state (s + 1)) = rank (state s) → state (s + 1) = state s) :
    ∃ t, ∀ s, t ≤ s → state s = state t := by
  obtain ⟨t, ht⟩ := bounded_monotone_stabilizes (fun s => rank (state s)) p hbound hstep
  refine ⟨t, ?_⟩
  intro s hts
  induction s, hts using Nat.le_induction with
  | base => rfl
  | succ s hts ih =>
      exact (hrigid s ((ht (s + 1) (by omega)).trans (ht s hts).symm)).trans ih

open PNP.FiniteOracleStages PNP.OracleQueries

variable {α : Type} [DecidableEq α] {p : Nat}

/-- Scheduler state pairing an underlying finite-stage oracle `State` with the
list of program labels in `Fin p` that have already triggered a stage. -/
structure MarkedState (p : Nat) (α : Type) where
  -- Current oracle, frozen set, and inserted support list.
  current : State (α := α)
  -- Distinct program labels already processed by the scheduler.
  marked : List (Fin p)

/-- A stage schedule mapping each step index `s : Nat` to an optional
`(label, stage)` event with `label : Fin p`. -/
abbrev Plan (p : Nat) (α : Type) := Nat → Option (Fin p × Stage (α := α))

/-- Applies one optional scheduled event to `s`. Each label in `Fin p` triggers
at most one `advance`; `none` or an already-marked label leaves `s` unchanged. -/
def update (s : MarkedState p α) : Option (Fin p × Stage (α := α)) → MarkedState p α
  | none => s
  | some (e, r) => if e ∈ s.marked then s else ⟨advance s.current r, e :: s.marked⟩

/-- Sequence of marked scheduler states obtained by running `plan` from
`⟨initial, []⟩`. -/
def states (initial : State (α := α)) (plan : Plan p α) : Nat → MarkedState p α
  | 0 => ⟨initial, []⟩
  | s + 1 => update (states initial plan s) (plan s)

/-- A single `update` preserves duplicate-freeness of `s.marked`. -/
theorem update_nodup (s : MarkedState p α) (event : Option (Fin p × Stage (α := α)))
    (h : s.marked.Nodup) : (update s event).marked.Nodup := by
  cases event with
  | none => exact h
  | some event =>
      rcases event with ⟨e, r⟩
      by_cases he : e ∈ s.marked <;> simp [update, he, h]

/-- At every step `s`, the list of marked labels `(states initial plan s).marked`
contains no duplicates. -/
theorem states_marked_nodup (initial : State (α := α)) (plan : Plan p α) (s : Nat) :
    (states initial plan s).marked.Nodup := by
  induction s with
  | zero => simp [states]
  | succ s ih => exact update_nodup _ _ ih

/-- At every step `s`, at most `p` labels have been marked, since `Fin p` has
cardinality `p`. -/
theorem states_marked_bound (initial : State (α := α)) (plan : Plan p α) (s : Nat) :
    (states initial plan s).marked.length ≤ p := by
  simpa using (states_marked_nodup initial plan s).length_le_card

/-- The number of marked labels is nondecreasing under `update`. -/
theorem update_rank_mono (s : MarkedState p α) (event : Option (Fin p × Stage (α := α))) :
    s.marked.length ≤ (update s event).marked.length := by
  cases event with
  | none => exact Nat.le_refl _
  | some event =>
      rcases event with ⟨e, r⟩
      by_cases he : e ∈ s.marked <;> simp [update, he]

/-- Rank rigidity for `update`: if the marked-label count does not increase,
the entire `MarkedState` is unchanged. -/
theorem update_rank_rigid (s : MarkedState p α) (event : Option (Fin p × Stage (α := α)))
    (heq : (update s event).marked.length = s.marked.length) : update s event = s := by
  cases event with
  | none => rfl
  | some event =>
      rcases event with ⟨e, r⟩
      by_cases he : e ∈ s.marked
      · simp [update, he]
      · simp [update, he] at heq

/-- Eventual stabilization of `states initial plan`, derived solely from the
no-repeat label guard and the finiteness of `Fin p`. -/
theorem states_stabilize (initial : State (α := α)) (plan : Plan p α) :
    ∃ t, ∀ s, t ≤ s → states initial plan s = states initial plan t :=
  bounded_rank_stabilizes _ (fun s => s.marked.length) p
    (states_marked_bound initial plan)
    (fun _ => update_rank_mono _ _)
    (fun _ => update_rank_rigid _ _)

/-- Once `states initial plan` has stabilized at step `t`, any event scheduled
at step `s ≥ t` must carry a label that is already in `marked`. -/
theorem event_after_stability_marked (initial : State (α := α)) (plan : Plan p α)
    (t s : Nat) (hst : t ≤ s)
    (hstable : ∀ u, t ≤ u → states initial plan u = states initial plan t)
    (e : Fin p) (r : Stage (α := α)) (hevent : plan s = some (e, r)) :
    e ∈ (states initial plan t).marked := by
  have hnext := hstable (s + 1) (by omega)
  rw [states, hevent, hstable s hst] at hnext
  by_contra hn
  have hlen := congrArg (fun st => st.marked.length) hnext
  simp [update, hn] at hlen

/-- `advance s r` does not change the oracle value on any query `q ∉ r.block`. -/
theorem advance_agrees_off_block (s : State (α := α)) (r : Stage (α := α))
    (q : α) (hq : q ∉ r.block) : (advance s r).oracle q = s.oracle q := by
  cases hs : selected s r with
  | none => simp [advance, hs]
  | some x =>
      have hx := (selected_sound s r hs).1
      have hne : q ≠ x := fun heq => hq (heq ▸ hx)
      simp [advance, hs, insertBit, hne]

/-- `update s event` preserves the oracle value at `q` whenever `q` does not
belong to the block of `event`. -/
theorem update_agrees_off_block (s : MarkedState p α)
    (event : Option (Fin p × Stage (α := α))) (q : α)
    (hq : ∀ e r, event = some (e, r) → q ∉ r.block) :
    (update s event).current.oracle q = s.current.oracle q := by
  cases event with
  | none => rfl
  | some event =>
      rcases event with ⟨e, r⟩
      by_cases he : e ∈ s.marked
      · simp [update, he]
      · simpa [update, he] using advance_agrees_off_block s.current r q (hq e r rfl)

/-- Local length guard for a schedule `plan`: every candidate query in the
block scheduled at step `s` has `size q > s`. -/
def LengthGuard (size : α → Nat) (plan : Plan p α) : Prop :=
  ∀ s e r, plan s = some (e, r) → ∀ q ∈ r.block, s < size q

/-- Under `LengthGuard`, once `size q ≤ s`, step `s` cannot modify the oracle
value at `q`. -/
theorem states_small_input_step (initial : State (α := α)) (plan : Plan p α)
    (size : α → Nat) (hguard : LengthGuard size plan) (s : Nat) (q : α)
    (hq : size q ≤ s) :
    (states initial plan (s + 1)).current.oracle q =
      (states initial plan s).current.oracle q := by
  apply update_agrees_off_block
  intro e r hevent hmem
  have := hguard s e r hevent q hmem
  omega

/-- Under `LengthGuard`, the oracle value at `q` remains constant at every step
`s ≥ t` once `size q ≤ t`. -/
theorem states_small_input_fixed (initial : State (α := α)) (plan : Plan p α)
    (size : α → Nat) (hguard : LengthGuard size plan) (q : α)
    (t s : Nat) (hqt : size q ≤ t) (hts : t ≤ s) :
    (states initial plan s).current.oracle q =
      (states initial plan t).current.oracle q := by
  induction s, hts using Nat.le_induction with
  | base => rfl
  | succ s hts ih =>
      exact (states_small_input_step initial plan size hguard s q (by omega)).trans ih

/-- Bounded length-cutoff limit oracle: evaluates `q` by running only
`size q + 1` stages of `plan`, without searching for the stabilization time. -/
def finalOracle (initial : State (α := α)) (plan : Plan p α)
    (size : α → Nat) (q : α) : Bool :=
  (states initial plan (size q + 1)).current.oracle q

/-- Under `LengthGuard`, `finalOracle` agrees at `q` with every later stage
`s ≥ size q + 1`. -/
theorem finalOracle_eq_later (initial : State (α := α)) (plan : Plan p α)
    (size : α → Nat) (hguard : LengthGuard size plan) (q : α) (s : Nat)
    (hs : size q + 1 ≤ s) :
    finalOracle initial plan size q = (states initial plan s).current.oracle q :=
  (states_small_input_fixed initial plan size hguard q (size q + 1) s (by omega) hs).symm

/-- Under `LengthGuard`, the bounded-cutoff oracle `finalOracle` equals the
oracle of any stabilized state `t` simultaneously on all inputs. -/
theorem finalOracle_eq_stable (initial : State (α := α)) (plan : Plan p α)
    (size : α → Nat) (hguard : LengthGuard size plan) (t : Nat)
    (hstable : ∀ s, t ≤ s → states initial plan s = states initial plan t) :
    finalOracle initial plan size = (states initial plan t).current.oracle := by
  funext q
  rw [finalOracle_eq_later initial plan size hguard q (max t (size q + 1)) (by omega)]
  rw [hstable _ (by omega)]

/-- Step invariant relating inserted-list length to marked-label count: each
newly marked label adds at most one inserted query. -/
theorem update_inserted_rank_bound (s : MarkedState p α)
    (event : Option (Fin p × Stage (α := α))) (k : Nat)
    (h : s.current.inserted.length ≤ k + s.marked.length) :
    (update s event).current.inserted.length ≤ k + (update s event).marked.length := by
  cases event with
  | none => exact h
  | some event =>
      rcases event with ⟨e, r⟩
      by_cases he : e ∈ s.marked
      · simpa [update, he] using h
      · have hi := advance_inserted_length s.current r
        simp [update, he]
        omega

/-- Across all steps `s`, the scheduler inserts at most `p` queries beyond
`initial.inserted`. -/
theorem states_inserted_bound (initial : State (α := α)) (plan : Plan p α) (s : Nat) :
    (states initial plan s).current.inserted.length ≤ initial.inserted.length + p := by
  have hrank : ∀ t, (states initial plan t).current.inserted.length ≤
      initial.inserted.length + (states initial plan t).marked.length := by
    intro t
    induction t with
    | zero => simp [states]
    | succ t ih => exact update_inserted_rank_bound _ _ _ ih
  have := hrank s
  have := states_marked_bound initial plan s
  omega

/-- At every step `s`, any query outside `(states initial plan s).current.inserted`
retains its value from `initial.oracle`. -/
theorem states_outside_support (initial : State (α := α)) (plan : Plan p α)
    (s : Nat) (q : α) (hq : q ∉ (states initial plan s).current.inserted) :
    (states initial plan s).current.oracle q = initial.oracle q := by
  induction s with
  | zero => rfl
  | succ s ih =>
      cases hevent : plan s with
      | none => simpa [states, hevent, update] using ih (by simpa [states, hevent, update] using hq)
      | some event =>
          rcases event with ⟨e, r⟩
          by_cases he : e ∈ (states initial plan s).marked
          · simpa [states, hevent, update, he] using
              ih (by simpa [states, hevent, update, he] using hq)
          · have hnot : q ∉ (advance (states initial plan s).current r).inserted := by
              simpa [states, hevent, update, he] using hq
            have hprev : q ∉ (states initial plan s).current.inserted :=
              fun hm => hnot (advance_inserted_mono _ _ hm)
            simpa [states, hevent, update, he] using
              (advance_outside_support _ _ q hnot).trans (ih hprev)

/-- The length-cutoff oracle `finalOracle` differs from `baseline` on a finite
support of size at most `p`. The support list is obtained classically via
`states_stabilize`, not computed by an unbounded search. -/
theorem finalOracle_finite_support (baseline : α → Bool) (frozen : List α)
    (plan : Plan p α) (size : α → Nat) (hguard : LengthGuard size plan) :
    ∃ support : List α, support.length ≤ p ∧
      ∀ q, q ∉ support → finalOracle ⟨baseline, frozen, []⟩ plan size q = baseline q := by
  let initial : State (α := α) := ⟨baseline, frozen, []⟩
  obtain ⟨t, ht⟩ := states_stabilize initial plan
  refine ⟨(states initial plan t).current.inserted, ?_, ?_⟩
  · simpa [initial] using states_inserted_bound initial plan t
  · intro q hq
    rw [show (⟨baseline, frozen, []⟩ : State) = initial from rfl,
      finalOracle_eq_stable initial plan size hguard t ht]
    exact states_outside_support initial plan t q hq

/-- The frozen query set is monotone under a single scheduler `update`. -/
theorem update_frozen_mono (s : MarkedState p α)
    (event : Option (Fin p × Stage (α := α))) :
    s.current.frozen ⊆ (update s event).current.frozen := by
  cases event with
  | none => exact fun _ h => h
  | some event =>
      rcases event with ⟨e, r⟩
      by_cases he : e ∈ s.marked
      · simp [update, he]
      · simpa [update, he] using advance_frozen_mono s.current r

/-- A single scheduler `update` preserves the oracle value on every query
already in `s.current.frozen`. -/
theorem update_preserves_frozen (s : MarkedState p α)
    (event : Option (Fin p × Stage (α := α))) (q : α) (hq : q ∈ s.current.frozen) :
    (update s event).current.oracle q = s.current.oracle q := by
  cases event with
  | none => rfl
  | some event =>
      rcases event with ⟨e, r⟩
      by_cases he : e ∈ s.marked
      · simp [update, he]
      · simpa [update, he] using advance_preserves_frozen s.current r q hq

/-- The frozen query set grows monotonically across scheduler steps `t ≤ s`. -/
theorem states_frozen_mono (initial : State (α := α)) (plan : Plan p α)
    (t s : Nat) (hts : t ≤ s) :
    (states initial plan t).current.frozen ⊆ (states initial plan s).current.frozen := by
  induction s, hts using Nat.le_induction with
  | base => exact fun _ h => h
  | succ s _ ih => exact fun q hq => update_frozen_mono _ _ (ih hq)

/-- Every query frozen at step `t` keeps its step-`t` oracle value at all later
steps `s ≥ t`. -/
theorem states_preserves_frozen (initial : State (α := α)) (plan : Plan p α)
    (t s : Nat) (hts : t ≤ s) (q : α) (hq : q ∈ (states initial plan t).current.frozen) :
    (states initial plan s).current.oracle q = (states initial plan t).current.oracle q := by
  induction s, hts using Nat.le_induction with
  | base => rfl
  | succ s hts ih =>
      exact (update_preserves_frozen _ _ q (states_frozen_mono initial plan t s hts hq)).trans ih

/-- Under `LengthGuard`, `finalOracle` agrees with step `t` on every query
frozen at step `t`. -/
theorem finalOracle_agrees_frozen (initial : State (α := α)) (plan : Plan p α)
    (size : α → Nat) (hguard : LengthGuard size plan) (t : Nat)
    (q : α) (hq : q ∈ (states initial plan t).current.frozen) :
    finalOracle initial plan size q = (states initial plan t).current.oracle q := by
  rw [finalOracle_eq_later initial plan size hguard q (max t (size q + 1)) (by omega)]
  exact states_preserves_frozen initial plan t _ (by omega) q hq

/-- Transfers a stage defeat at step `t` to `finalOracle`, provided both the
entire candidate block `r.block` and the visited query transcript of `r.tree`
were frozen at step `t`. -/
theorem finalOracle_preserves_defeat (initial : State (α := α)) (plan : Plan p α)
    (size : α → Nat) (hguard : LengthGuard size plan) (t : Nat)
    (r : Stage (α := α)) (hd : Defeated (states initial plan t).current.oracle r)
    (hb : r.block ⊆ (states initial plan t).current.frozen)
    (hq : queries r.tree (states initial plan t).current.oracle ⊆
      (states initial plan t).current.frozen) :
    Defeated (finalOracle initial plan size) r := by
  have ha := answer_eq_of_agree r.tree (states initial plan t).current.oracle
    (finalOracle initial plan size)
    (fun q hmem => finalOracle_agrees_frozen initial plan size hguard t q (hq hmem))
  have hany : r.block.any (finalOracle initial plan size) =
      r.block.any (states initial plan t).current.oracle := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨q, hmem, ht⟩
      exact ⟨q, hmem, by rwa [finalOracle_agrees_frozen initial plan size hguard t q (hb hmem)] at ht⟩
    · rintro ⟨q, hmem, ht⟩
      exact ⟨q, hmem, by rwa [finalOracle_agrees_frozen initial plan size hguard t q (hb hmem)]⟩
  simpa only [Defeated, ha, hany] using hd

/-- Any ready stage scheduled at step `t` with an unmarked label `e` yields a
permanent defeat in `finalOracle`. -/
theorem finalOracle_defeats_event (initial : State (α := α)) (plan : Plan p α)
    (size : α → Nat) (hguard : LengthGuard size plan) (t : Nat)
    (e : Fin p) (r : Stage (α := α)) (hevent : plan t = some (e, r))
    (hfresh : e ∉ (states initial plan t).marked)
    (hready : Ready (states initial plan t).current r) :
    Defeated (finalOracle initial plan size) r := by
  apply finalOracle_preserves_defeat initial plan size hguard (t + 1) r
  · simpa [states, hevent, update, hfresh] using advance_defeats _ r hready
  · simpa [states, hevent, update, hfresh] using advance_freezes_block (states initial plan t).current r
  · simpa [states, hevent, update, hfresh] using advance_freezes_trace (states initial plan t).current r

/-- Prefix preservation: if every scheduled block lies at or above `cutoff`
under `size`, then `finalOracle` agrees with `initial.oracle` on all queries
with `size q < cutoff`. -/
theorem finalOracle_prefix (initial : State (α := α)) (plan : Plan p α)
    (size : α → Nat) (cutoff : Nat)
    (hblocks : ∀ s e r, plan s = some (e, r) → ∀ q ∈ r.block, cutoff ≤ size q)
    (q : α) (hq : size q < cutoff) :
    finalOracle initial plan size q = initial.oracle q := by
  have hinv : ∀ t, (states initial plan t).current.oracle q = initial.oracle q := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        apply Eq.trans (update_agrees_off_block _ _ q ?_) ih
        intro e r hevent hmem
        have := hblocks t e r hevent q hmem
        omega
  exact hinv _

section CodedRecursion

variable {P C X : Type}

/-- A coded stage recurrence over state type `C`, uniform in an external
parameter `a : P`. -/
def iterate (initial : P → C) (step : P → Nat → C → C) : P → Nat → C
  | a, 0 => initial a
  | a, s + 1 => step a s (iterate initial step a s)

/-- Bounded-cutoff membership evaluator on coded states: iterates `size x + 1`
stages from `initial a` and reads the Boolean answer for `x`. -/
def boundedMembership (initial : P → C) (step : P → Nat → C → C)
    (read : C → X → Bool) (size : X → Nat) (a : P) (x : X) : Bool :=
  read (iterate initial step a (size x + 1)) x

/-- Under a coded length guard (`hguard`), `boundedMembership` agrees with
reading `x` at any later step `s ≥ size x + 1`. -/
theorem boundedMembership_stable (initial : P → C) (step : P → Nat → C → C)
    (read : C → X → Bool) (size : X → Nat)
    (hguard : ∀ a s x, size x ≤ s →
      read (step a s (iterate initial step a s)) x =
        read (iterate initial step a s) x)
    (a : P) (x : X) (s : Nat) (hs : size x + 1 ≤ s) :
    boundedMembership initial step read size a x = read (iterate initial step a s) x := by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
      exact ih.trans (hguard a s x (by omega)).symm

variable [Primcodable P] [Primcodable C] [Primcodable X]

/-- If `initial` and `step` are primitive recursive on coded states `C`, then
`iterate initial step` is binary primitive recursive in `(a, s)`. -/
theorem iterate_primrec (initial : P → C) (step : P → Nat → C → C)
    (hi : Primrec initial)
    (hs : Primrec (fun v : P × (Nat × C) => step v.1 v.2.1 v.2.2)) :
    Primrec₂ (iterate initial step) := by
  exact (Primrec.nat_rec hi hs.to₂).of_eq (by
    intro a s
    induction s with
    | zero => rfl
    | succ s ih => simpa only [Nat.rec_add_one, ih] using
        (show step a s (iterate initial step a s) = iterate initial step a (s + 1) from rfl))

/-- Sufficient primitive-recursion conditions for the coded length-cutoff
construction: jointly primitive-recursive `initial`, `step`, `read`, and `size`
imply `boundedMembership` is primitive recursive, with no bound on stabilization. -/
theorem boundedMembership_primrec (initial : P → C) (step : P → Nat → C → C)
    (read : C → X → Bool) (size : X → Nat)
    (hi : Primrec initial)
    (hs : Primrec (fun v : P × (Nat × C) => step v.1 v.2.1 v.2.2))
    (hr : Primrec₂ read) (hz : Primrec size) :
    Primrec (fun v : P × X => boundedMembership initial step read size v.1 v.2) := by
  have htime : Primrec (fun v : P × X => size v.2 + 1) :=
    Primrec.succ.comp (hz.comp Primrec.snd)
  have heval := (iterate_primrec initial step hi hs).comp Primrec.fst htime
  exact hr.comp heval Primrec.snd

end CodedRecursion

end PNP.OracleLimit
