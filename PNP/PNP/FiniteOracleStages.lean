import PNP.OracleTrigger

/-!
# Executable finite-stage oracle diagonalization

Each stage uses an actual bounded `List.find?` to select an unqueried candidate.
It freezes both the complete candidate block and the previous computation's
query trace, so all earlier disagreements survive every later stage.

Fresh finite blocks and query-count inequalities are explicit hypotheses.
This module does not supply a machine-to-query-tree compiler, a collapsing
baseline oracle, a uniform PA proof, or an infinite-stage construction.
-/

namespace PNP.FiniteOracleStages

open PNP.OracleQueries

variable {α : Type} [DecidableEq α]

/-- Returns the first element of `candidates` that does not occur in `forbidden`, if one exists. -/
def freshChoice (candidates forbidden : List α) : Option α :=
  candidates.find? (fun x => !forbidden.contains x)

/-- Any witness `x` returned by `freshChoice candidates forbidden` lies in `candidates` and outside `forbidden`. -/
theorem freshChoice_sound (candidates forbidden : List α) {x : α}
    (h : freshChoice candidates forbidden = some x) :
    x ∈ candidates ∧ x ∉ forbidden := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

/-- Whenever `candidates` is duplicate-free and longer than `forbidden`, `freshChoice` succeeds with `some x`. -/
theorem freshChoice_exists (candidates forbidden : List α)
    (hd : candidates.Nodup) (hf : forbidden.length < candidates.length) :
    ∃ x, freshChoice candidates forbidden = some x := by
  obtain ⟨x, hx, hnot⟩ := exists_unqueried candidates forbidden hd hf
  cases h : freshChoice candidates forbidden with
  | some x => exact ⟨x, rfl⟩
  | none =>
      have hn := List.find?_eq_none.mp h x hx
      simp [hnot] at hn

omit [DecidableEq α] in
/-- If oracles `A` and `B` agree on every query made by `tree` against `A`, then `tree` makes the exact same query sequence against `B`. -/
theorem queries_eq_of_agree (tree : QueryTree α) (A B : α → Bool)
    (h : ∀ q ∈ queries tree A, B q = A q) : queries tree B = queries tree A := by
  induction tree with
  | halt b => rfl
  | query q next ih =>
      have hq : B q = A q := h q (by simp [queries])
      simp only [queries, hq]
      congr 1
      exact ih (A q) (fun r hr => h r (by simp [queries, hr]))

/-- One finite diagonalization stage consisting of a query tree `tree` and a candidate block `block` of fresh oracle locations. -/
structure Stage where
  tree : QueryTree α
  block : List α

/-- Running state of finite-stage diagonalization: current `oracle`, accumulated `frozen` locations, and `inserted` witness list. -/
structure State where
  oracle : α → Bool
  frozen : List α
  inserted : List α

/-- Chooses a fresh location in `r.block` to flip to `true` when `r.tree` currently answers `false`; returns `none` if `r.tree` already answers `true`. -/
def selected (s : State (α := α)) (r : Stage (α := α)) : Option α :=
  if answer r.tree s.oracle then none
  else freshChoice r.block (s.frozen ++ queries r.tree s.oracle)

/-- Executes one diagonalization stage `r` from state `s`, freezing `queries r.tree s.oracle` and `r.block` and inserting `selected s r` if any. -/
def advance (s : State (α := α)) (r : Stage (α := α)) : State (α := α) :=
  let frozen := s.frozen ++ queries r.tree s.oracle ++ r.block
  match selected s r with
  | none => ⟨s.oracle, frozen, s.inserted⟩
  | some x => ⟨insertBit s.oracle x, frozen, x :: s.inserted⟩

/-- Stage-readiness invariant: `r.block` is duplicate-free, initially all-`false` under `s.oracle`, and strictly larger than `s.frozen ++ queries r.tree s.oracle`. -/
def Ready (s : State (α := α)) (r : Stage (α := α)) : Prop :=
  r.block.Nodup ∧ (∀ x ∈ r.block, s.oracle x = false) ∧
    (s.frozen ++ queries r.tree s.oracle).length < r.block.length

/-- Stage `r` is defeated by oracle `A` when `r.tree` disagrees with `r.block.any A`. -/
def Defeated (A : α → Bool) (r : Stage (α := α)) : Prop :=
  answer r.tree A ≠ r.block.any A

/-- Any location `x` selected at stage `r` belongs to `r.block` and lies outside both `s.frozen` and `queries r.tree s.oracle`. -/
theorem selected_sound (s : State (α := α)) (r : Stage (α := α)) {x : α}
    (h : selected s r = some x) :
    x ∈ r.block ∧ x ∉ s.frozen ++ queries r.tree s.oracle := by
  unfold selected at h
  split at h
  · contradiction
  · exact freshChoice_sound _ _ h

/-- Advancing by stage `r` appends `queries r.tree s.oracle` and `r.block` to the frozen list. -/
theorem advance_frozen (s : State (α := α)) (r : Stage (α := α)) :
    (advance s r).frozen = s.frozen ++ queries r.tree s.oracle ++ r.block := by
  unfold advance
  cases selected s r <;> rfl

/-- Previously frozen locations remain frozen after `advance s r`. -/
theorem advance_frozen_mono (s : State (α := α)) (r : Stage (α := α)) :
    s.frozen ⊆ (advance s r).frozen := by
  intro x hx
  simp [advance_frozen, hx]

/-- All previously frozen bits and all currently queried bits are preserved.
This holds even if the stage's freshness precondition is not satisfied. -/
theorem advance_agrees (s : State (α := α)) (r : Stage (α := α)) :
    ∀ q ∈ s.frozen ++ queries r.tree s.oracle,
      (advance s r).oracle q = s.oracle q := by
  intro q hq
  cases hs : selected s r with
  | none => simp [advance, hs]
  | some x =>
      have hx := (selected_sound s r hs).2
      have hne : q ≠ x := by intro heq; subst q; exact hx hq
      simp [advance, hs, insertBit, hne]

/-- `advance s r` leaves the oracle unchanged on every location in `s.frozen`. -/
theorem advance_preserves_frozen (s : State (α := α)) (r : Stage (α := α)) :
    ∀ q ∈ s.frozen, (advance s r).oracle q = s.oracle q := by
  intro q hq
  exact advance_agrees s r q (by simp [hq])

/-- Because any newly inserted bit lies outside `queries r.tree s.oracle`, the query trace of `r.tree` is unchanged after `advance s r`. -/
theorem advance_preserves_queries (s : State (α := α)) (r : Stage (α := α)) :
    queries r.tree (advance s r).oracle = queries r.tree s.oracle := by
  apply queries_eq_of_agree
  intro q hq
  exact advance_agrees s r q (by simp [hq])

/-- Advancing a ready stage `r` produces an oracle that defeats `r`. -/
theorem advance_defeats (s : State (α := α)) (r : Stage (α := α))
    (hr : Ready s r) : Defeated (advance s r).oracle r := by
  obtain ⟨hd, hempty, hfew⟩ := hr
  cases ha : answer r.tree s.oracle with
  | true =>
      have hs : selected s r = none := by simp [selected, ha]
      have hb : r.block.any s.oracle = false := by
        apply List.any_eq_false.mpr
        intro x hx
        simp [hempty x hx]
      simp [Defeated, advance, hs, ha, hb]
  | false =>
      obtain ⟨x, hx⟩ := freshChoice_exists r.block (s.frozen ++ queries r.tree s.oracle) hd hfew
      have hs : selected s r = some x := by simp [selected, ha, hx]
      obtain ⟨hmem, hnot⟩ := selected_sound s r hs
      have hquery : x ∉ queries r.tree s.oracle := by
        intro hq
        exact hnot (by simp [hq])
      have hanswer := unqueried_insert_preserves_answer r.tree s.oracle x hquery
      have hb : r.block.any (insertBit s.oracle x) = true :=
        List.any_eq_true.mpr ⟨x, hmem, by simp [insertBit]⟩
      simp [Defeated, advance, hs, hanswer, ha, hb]

/-- Every location of `r.block` is frozen after `advance s r`. -/
theorem advance_freezes_block (s : State (α := α)) (r : Stage (α := α)) :
    r.block ⊆ (advance s r).frozen := by
  intro x hx
  simp [advance_frozen, hx]

/-- Every location queried by `r.tree` under the updated oracle is frozen after `advance s r`. -/
theorem advance_freezes_trace (s : State (α := α)) (r : Stage (α := α)) :
    queries r.tree (advance s r).oracle ⊆ (advance s r).frozen := by
  rw [advance_preserves_queries]
  intro x hx
  simp [advance_frozen, hx]

/-- Runs a finite list of diagonalization stages sequentially from initial state `s`. -/
def runStages : State (α := α) → List (Stage (α := α)) → State (α := α)
  | s, [] => s
  | s, r :: rs => runStages (advance s r) rs

/-- Sequential readiness predicate asserting that each stage in `rs` is `Ready` in the state produced by all earlier stages. -/
def ReadyStages : State (α := α) → List (Stage (α := α)) → Prop
  | _, [] => True
  | s, r :: rs => Ready s r ∧ ReadyStages (advance s r) rs

/-- Running any list of stages monotonically preserves all initially frozen locations. -/
theorem runStages_frozen_mono (s : State (α := α)) (rs : List (Stage (α := α))) :
    s.frozen ⊆ (runStages s rs).frozen := by
  induction rs generalizing s with
  | nil => exact fun _ h => h
  | cons r rs ih =>
      exact fun x hx => ih (advance s r) (advance_frozen_mono s r hx)

/-- Running any list of stages leaves the oracle unchanged on all initially frozen locations `s.frozen`. -/
theorem runStages_preserves_frozen (s : State (α := α))
    (rs : List (Stage (α := α))) :
    ∀ q ∈ s.frozen, (runStages s rs).oracle q = s.oracle q := by
  induction rs generalizing s with
  | nil => exact fun _ _ => rfl
  | cons r rs ih =>
      intro q hq
      exact (ih (advance s r) q (advance_frozen_mono s r hq)).trans
        (advance_preserves_frozen s r q hq)

/-- Freezing the full candidate block preserves its existential truth value;
freezing just the queries would be insufficient for this step. -/
theorem defeated_persists (s : State (α := α)) (rs : List (Stage (α := α)))
    (r : Stage (α := α)) (hd : Defeated s.oracle r)
    (hb : r.block ⊆ s.frozen) (hq : queries r.tree s.oracle ⊆ s.frozen) :
    Defeated (runStages s rs).oracle r := by
  have ha : answer r.tree (runStages s rs).oracle = answer r.tree s.oracle :=
    answer_eq_of_agree r.tree s.oracle (runStages s rs).oracle
      (fun q hmem => runStages_preserves_frozen s rs q (hq hmem))
  have hany : r.block.any (runStages s rs).oracle = r.block.any s.oracle := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨q, hmem, ht⟩
      exact ⟨q, hmem, by rwa [runStages_preserves_frozen s rs q (hb hmem)] at ht⟩
    · rintro ⟨q, hmem, ht⟩
      exact ⟨q, hmem, by rwa [runStages_preserves_frozen s rs q (hb hmem)]⟩
  simpa only [Defeated, ha, hany] using hd

/-- Every successful stage remains defeated in the final oracle. -/
theorem runStages_defeats_all (s : State (α := α)) (rs : List (Stage (α := α)))
    (hready : ReadyStages s rs) :
    ∀ r ∈ rs, Defeated (runStages s rs).oracle r := by
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih =>
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with heq | hq
      · subst q
        exact defeated_persists (advance s r) rs r (advance_defeats s r hready.1)
          (advance_freezes_block s r) (advance_freezes_trace s r)
      · exact ih (advance s r) hready.2 q hq

/-- Previously inserted witness locations remain in `inserted` after `advance s r`. -/
theorem advance_inserted_mono (s : State (α := α)) (r : Stage (α := α)) :
    s.inserted ⊆ (advance s r).inserted := by
  intro x hx
  cases hs : selected s r <;> simp [advance, hs, hx]

/-- Each stage inserts at most one new witness location into `inserted`. -/
theorem advance_inserted_length (s : State (α := α)) (r : Stage (α := α)) :
    (advance s r).inserted.length ≤ s.inserted.length + 1 := by
  cases hs : selected s r <;> simp [advance, hs]

/-- Running `rs` increases `inserted.length` by at most `rs.length`. -/
theorem runStages_inserted_length (s : State (α := α)) (rs : List (Stage (α := α))) :
    (runStages s rs).inserted.length ≤ s.inserted.length + rs.length := by
  induction rs generalizing s with
  | nil => simp [runStages]
  | cons r rs ih =>
      have h₁ := ih (advance s r)
      have h₂ := advance_inserted_length s r
      simp only [runStages, List.length_cons]
      omega

/-- `advance s r` leaves the oracle unchanged at every location outside `(advance s r).inserted`. -/
theorem advance_outside_support (s : State (α := α)) (r : Stage (α := α))
    (x : α) (hx : x ∉ (advance s r).inserted) :
    (advance s r).oracle x = s.oracle x := by
  cases hs : selected s r with
  | none => simp [advance, hs]
  | some y =>
      have hne : x ≠ y := by
        intro heq
        subst x
        simp [advance, hs] at hx
      simp [advance, hs, insertBit, hne]

/-- Previously inserted witness locations remain in `inserted` after running `rs`. -/
theorem runStages_inserted_mono (s : State (α := α)) (rs : List (Stage (α := α))) :
    s.inserted ⊆ (runStages s rs).inserted := by
  induction rs generalizing s with
  | nil => exact fun _ h => h
  | cons r rs ih =>
      exact fun x hx => ih (advance s r) (advance_inserted_mono s r hx)

/-- `runStages s rs` leaves the oracle unchanged at every location outside `(runStages s rs).inserted`. -/
theorem runStages_outside_support (s : State (α := α)) (rs : List (Stage (α := α)))
    (x : α) (hx : x ∉ (runStages s rs).inserted) :
    (runStages s rs).oracle x = s.oracle x := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
      have hnot : x ∉ (advance s r).inserted := by
        intro hmem
        exact hx (runStages_inserted_mono (advance s r) rs hmem)
      exact (ih (advance s r) hx).trans (advance_outside_support s r x hnot)

/-- Starting with no exceptions, a finite sequence changes at most one bit
per stage, and every change belongs to the explicitly returned support list. -/
theorem finite_support (baseline : α → Bool) (initialFrozen : List α)
    (rs : List (Stage (α := α))) :
    ∃ support : List α, support.length ≤ rs.length ∧
      ∀ x, x ∉ support →
        (runStages ⟨baseline, initialFrozen, []⟩ rs).oracle x = baseline x := by
  refine ⟨(runStages ⟨baseline, initialFrozen, []⟩ rs).inserted, ?_, ?_⟩
  · simpa using runStages_inserted_length (⟨baseline, initialFrozen, []⟩ : State) rs
  · exact fun x hx => runStages_outside_support _ rs x hx

/-- A finite protected prefix is unchanged in the resulting oracle. The
caller supplies the actual finite enumeration of the protected strings. -/
theorem protected_prefix (baseline : α → Bool) (initialFrozen : List α)
    (rs : List (Stage (α := α))) (size : α → Nat) (cutoff : Nat)
    (hprefix : ∀ x, size x < cutoff → x ∈ initialFrozen) :
    ∀ x, size x < cutoff →
      (runStages ⟨baseline, initialFrozen, []⟩ rs).oracle x = baseline x := by
  intro x hx
  exact runStages_preserves_frozen _ rs x (hprefix x hx)

/-! A checked two-stage execution. The second computation queries the bit
inserted by the first stage, and must preserve its value. -/

/-- Smoke-test initial state with the empty oracle and no frozen or inserted locations. -/
def sampleInitial : State (α := Nat) := ⟨fun _ => false, [], []⟩
/-- First smoke-test stage: constant-`false` tree with candidate block `[0]`. -/
def sampleFirst : Stage (α := Nat) := ⟨.halt false, [0]⟩
/-- Second smoke-test stage: queries location `0` and halts `false`, with candidate block `[1, 2, 3]`. -/
def sampleSecond : Stage (α := Nat) := ⟨.query 0 (fun _ => .halt false), [1, 2, 3]⟩

/-- Verifies that `[sampleFirst, sampleSecond]` satisfies `ReadyStages` from `sampleInitial`. -/
theorem sample_ready : ReadyStages sampleInitial [sampleFirst, sampleSecond] := by
  simp [ReadyStages, Ready, sampleInitial, sampleFirst, sampleSecond, advance,
    selected, freshChoice, answer, queries, insertBit]

example : (runStages sampleInitial [sampleFirst, sampleSecond]).inserted = [1, 0] := by decide

example : ∀ r ∈ [sampleFirst, sampleSecond],
    Defeated (runStages sampleInitial [sampleFirst, sampleSecond]).oracle r :=
  runStages_defeats_all sampleInitial _ sample_ready

end PNP.FiniteOracleStages
