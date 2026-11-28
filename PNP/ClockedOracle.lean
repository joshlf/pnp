import PNP.FiniteOracleStages

/-!
# Finite oracle diagonalization for clocked (optional-outcome) query trees

This module extends `PNP.FiniteOracleStages` from total Boolean query trees to
clocked interaction trees (`QueryTree α`) whose leaves carry `Option Bool`:
`some false` (reject), `some true` (accept), or `none` (timeout or invalid
output within the supplied clock).

To reuse the stage machinery in `PNP.FiniteOracleStages`, `project` maps `none`
to `true` so failed runs take the no-insertion branch while still freezing
their complete query trace and test block. Separate trace-preservation theorems
(`protected_outcome_persists`, `timeout_remains_defeated`) preserve the actual
`Option Bool` outcome so a timed-out run can never become a valid certificate
after later oracle extensions. The second half introduces a sharper freshness
condition (`FreshReady`) that requires block disjointness from prior frozen
bits and counts only the current stage's queries against the block size.

Scope note: these are abstract finite interaction trees. Compiling a concrete
step-counted oracle machine into a `QueryTree`, constructing fresh blocks from
a clock bound, and formalizing correctness inside PA remain separate obligations.
-/

namespace PNP.ClockedOracle

/-- Finite adaptive oracle interaction tree whose terminal leaves produce an
optional Boolean outcome (`none` denotes timeout or invalid output). -/
inductive QueryTree (α : Type) where
  -- Halts with optional Boolean result `b` (`none` = timeout/invalid).
  | halt : Option Bool → QueryTree α
  -- Queries oracle `A` at point `q` and branches on `A q : Bool`.
  | query : α → (Bool → QueryTree α) → QueryTree α

/-- Evaluates a clocked `QueryTree` against oracle `A`, returning the exact
`Option Bool` leaf outcome reached along `A`'s answers. -/
def outcome {α : Type} : QueryTree α → (α → Bool) → Option Bool
  | .halt b, _ => b
  | .query q next, A => outcome (next (A q)) A

/-- Records the ordered list of oracle points queried while evaluating `tree`
against oracle `A`. -/
def queries {α : Type} : QueryTree α → (α → Bool) → List α
  | .halt _, _ => []
  | .query q next, A => q :: queries (next (A q)) A

/-- Projects a clocked tree to a total `PNP.OracleQueries.QueryTree` by mapping
`none` to `true`, so failed runs take the no-insertion branch alongside
accepting runs. This is only the finite adversary's branch selector, not the
candidate's semantic output. -/
def project {α : Type} : QueryTree α → PNP.OracleQueries.QueryTree α
  | .halt b => .halt (b.getD true)
  | .query q next => .query q (fun b => project (next b))

/-- The projected total tree's Boolean answer equals `(outcome tree A).getD true`. -/
@[simp] theorem project_answer {α : Type} (tree : QueryTree α) (A : α → Bool) :
    PNP.OracleQueries.answer (project tree) A = (outcome tree A).getD true := by
  induction tree with
  | halt b => rfl
  | query q next ih => exact ih (A q)

/-- Projecting leaves the queried points unchanged under every oracle `A`. -/
@[simp] theorem project_queries {α : Type} (tree : QueryTree α) (A : α → Bool) :
    PNP.OracleQueries.queries (project tree) A = queries tree A := by
  induction tree with
  | halt b => rfl
  | query q next ih => exact congrArg (List.cons q) (ih (A q))

/-- If oracles `A` and `B` agree on every point queried during the run of `tree`
against `A`, then `tree` produces the exact same `Option Bool` outcome on `B`. -/
theorem outcome_eq_of_agree {α : Type} (tree : QueryTree α) (A B : α → Bool)
    (h : ∀ q ∈ queries tree A, B q = A q) : outcome tree B = outcome tree A := by
  induction tree with
  | halt b => rfl
  | query q next ih =>
      have hq : B q = A q := h q (by simp [queries])
      simp only [outcome, hq]
      exact ih (A q) (fun r hr => h r (by simp [queries, hr]))

/-- If `A` and `B` agree on `queries tree A`, then `tree` follows the exact
same query trace on `B`. -/
theorem queries_eq_of_agree {α : Type} (tree : QueryTree α) (A B : α → Bool)
    (h : ∀ q ∈ queries tree A, B q = A q) : queries tree B = queries tree A := by
  simpa using PNP.FiniteOracleStages.queries_eq_of_agree (project tree) A B
    (by simpa using h)

variable {α : Type} [DecidableEq α]

/-- One diagonalization stage pairing a clocked candidate's interaction `tree`
with its designated finite witness `block`. -/
structure Stage where
  -- Clocked adaptive query tree for the stage's candidate run.
  tree : QueryTree α
  -- Finite candidate witness block tested via `block.any A`.
  block : List α

/-- Reuses `PNP.FiniteOracleStages.State` (current oracle, frozen query/block
history, and inserted support points). -/
abbrev State := PNP.FiniteOracleStages.State (α := α)

/-- Projects a clocked `Stage` to a total `PNP.FiniteOracleStages.Stage`,
preserving `block` unchanged. -/
def projectStage (r : Stage (α := α)) : PNP.FiniteOracleStages.Stage (α := α) :=
  ⟨project r.tree, r.block⟩

/-- Advances the finite oracle construction by one clocked stage via the
projected total stage: inserts one fresh block point iff `outcome = some false`,
and always freezes both the run's queries and `r.block`. -/
def advance (s : State (α := α)) (r : Stage (α := α)) : State (α := α) :=
  PNP.FiniteOracleStages.advance s (projectStage r)

/-- Coarse readiness precondition inherited from `PNP.FiniteOracleStages.Ready`:
`r.block` has no duplicates, is currently all-`false`, and is strictly larger
than `s.frozen ++ queries r.tree s.oracle`. -/
def Ready (s : State (α := α)) (r : Stage (α := α)) : Prop :=
  PNP.FiniteOracleStages.Ready s (projectStage r)

/-- Stage `r` is defeated under oracle `A` when `outcome r.tree A` disagrees
with `some (r.block.any A)` — covering both wrong Boolean answers and `none`
(timeout/invalid output). -/
def Defeated (A : α → Bool) (r : Stage (α := α)) : Prop :=
  outcome r.tree A ≠ some (r.block.any A)

/-- Semantic certification predicate: requires a successful Boolean outcome
matching `r.block.any A`. Both an incorrect Boolean output and a timeout or
invalid output (`none`) fail certification. -/
def Certified (A : α → Bool) (r : Stage (α := α)) : Prop :=
  outcome r.tree A = some (r.block.any A)

/-- Advancing by stage `r` appends both `queries r.tree s.oracle` and `r.block`
to `s.frozen`, regardless of whether the run accepted, rejected, or timed out. -/
theorem advance_frozen (s : State (α := α)) (r : Stage (α := α)) :
    (advance s r).frozen = s.frozen ++ queries r.tree s.oracle ++ r.block := by
  simp [advance, PNP.FiniteOracleStages.advance_frozen, projectStage]

/-- Any insertion performed by `advance s r` avoids `queries r.tree s.oracle`,
so `r.tree` produces the same `Option Bool` outcome on the updated oracle. -/
theorem advance_preserves_outcome (s : State (α := α)) (r : Stage (α := α)) :
    outcome r.tree (advance s r).oracle = outcome r.tree s.oracle := by
  apply outcome_eq_of_agree
  intro q hq
  exact PNP.FiniteOracleStages.advance_agrees s (projectStage r) q
    (by simp [projectStage, hq])

/-- Advancing by stage `r` preserves the query trace `queries r.tree`. -/
theorem advance_preserves_queries (s : State (α := α)) (r : Stage (α := α)) :
    queries r.tree (advance s r).oracle = queries r.tree s.oracle := by
  simpa [advance, projectStage] using
    PNP.FiniteOracleStages.advance_preserves_queries s (projectStage r)

/-- A timed-out or invalid run (`outcome = none`) modifies neither the oracle
nor the inserted support list, while still freezing its query trace and block
via `advance_frozen`. -/
theorem timeout_no_insertion (s : State (α := α)) (r : Stage (α := α))
    (ht : outcome r.tree s.oracle = none) :
    (advance s r).oracle = s.oracle ∧ (advance s r).inserted = s.inserted := by
  have hs : PNP.FiniteOracleStages.selected s (projectStage r) = none := by
    simp [PNP.FiniteOracleStages.selected, projectStage, ht]
  simp [advance, PNP.FiniteOracleStages.advance, hs]

omit [DecidableEq α] in
/-- Defeat of the projected total stage implies semantic defeat of the clocked
stage `r` (since `outcome = some b` forces `answer (project r.tree) = b`). -/
theorem defeat_of_projection (A : α → Bool) (r : Stage (α := α))
    (h : PNP.FiniteOracleStages.Defeated A (projectStage r)) : Defeated A r := by
  intro heq
  apply h
  simp [projectStage, heq]

/-- Under the coarse readiness condition `Ready s r`, a single `advance s r`
step defeats stage `r`. -/
theorem advance_defeats (s : State (α := α)) (r : Stage (α := α)) (h : Ready s r) :
    Defeated (advance s r).oracle r :=
  defeat_of_projection _ r (PNP.FiniteOracleStages.advance_defeats s (projectStage r) h)

/-- Sequentially processes a finite list of clocked stages from state `s`. -/
def runStages (s : State (α := α)) (rs : List (Stage (α := α))) : State (α := α) :=
  PNP.FiniteOracleStages.runStages s (rs.map projectStage)

/-- Coarse readiness invariant threaded across every stage in `rs`. -/
def ReadyStages (s : State (α := α)) (rs : List (Stage (α := α))) : Prop :=
  PNP.FiniteOracleStages.ReadyStages s (rs.map projectStage)

/-- Later stages never alter any oracle bit already recorded in `s.frozen`. -/
theorem runStages_preserves_frozen (s : State (α := α)) (rs : List (Stage (α := α))) :
    ∀ q ∈ s.frozen, (runStages s rs).oracle q = s.oracle q :=
  PNP.FiniteOracleStages.runStages_preserves_frozen s (rs.map projectStage)

/-- Any query tree whose trace under `s.oracle` lies in `s.frozen` keeps its
exact `Option Bool` outcome across all subsequent stages `rs`. In particular, a
timed-out run cannot turn into a successful run later. -/
theorem protected_outcome_persists (s : State (α := α)) (rs : List (Stage (α := α)))
    (tree : QueryTree α) (htrace : queries tree s.oracle ⊆ s.frozen) :
    outcome tree (runStages s rs).oracle = outcome tree s.oracle :=
  outcome_eq_of_agree tree _ _
    (fun q hq => runStages_preserves_frozen s rs q (htrace hq))

/-- Once stage `r` times out (`none`) at state `s`, its outcome remains `none`
after `advance s r` and any further list of stages `rs`. -/
theorem advance_timeout_persists (s : State (α := α)) (r : Stage (α := α))
    (rs : List (Stage (α := α))) (ht : outcome r.tree s.oracle = none) :
    outcome r.tree (runStages (advance s r) rs).oracle = none := by
  rw [protected_outcome_persists (advance s r) rs r.tree, advance_preserves_outcome, ht]
  rw [advance_preserves_queries]
  intro q hq
  simp [advance_frozen, hq]

/-- A timed-out or invalid run stays permanently defeated across all subsequent
stages `rs`, without requiring any freshness or query-count hypothesis on `r`
or on later stages. -/
theorem timeout_remains_defeated (s : State (α := α)) (r : Stage (α := α))
    (rs : List (Stage (α := α))) (ht : outcome r.tree s.oracle = none) :
    Defeated (runStages (advance s r) rs).oracle r := by
  unfold Defeated
  rw [advance_timeout_persists s r rs ht]
  simp

/-- Under `ReadyStages s rs`, every stage in `rs` is defeated by the final
oracle `(runStages s rs).oracle`, whether it erred or timed out. -/
theorem runStages_defeats_all (s : State (α := α)) (rs : List (Stage (α := α)))
    (hr : ReadyStages s rs) : ∀ r ∈ rs, Defeated (runStages s rs).oracle r := by
  intro r hmem
  apply defeat_of_projection
  exact PNP.FiniteOracleStages.runStages_defeats_all s (rs.map projectStage) hr
    (projectStage r) (List.mem_map.mpr ⟨r, hmem, rfl⟩)

/-- Each stage inserts at most one oracle point, so the inserted list grows by
at most `rs.length`. -/
theorem runStages_inserted_length (s : State (α := α)) (rs : List (Stage (α := α))) :
    (runStages s rs).inserted.length ≤ s.inserted.length + rs.length := by
  simpa [runStages] using
    PNP.FiniteOracleStages.runStages_inserted_length s (rs.map projectStage)

/-- Starting from `baseline` and empty inserted list, `runStages` differs from
`baseline` on a finite support of size at most `rs.length`. -/
theorem finite_support (baseline : α → Bool) (initialFrozen : List α)
    (rs : List (Stage (α := α))) :
    ∃ support : List α, support.length ≤ rs.length ∧ ∀ q, q ∉ support →
      (runStages ⟨baseline, initialFrozen, []⟩ rs).oracle q = baseline q := by
  simpa [runStages] using
    PNP.FiniteOracleStages.finite_support baseline initialFrozen (rs.map projectStage)

/-- Sharper readiness condition for fresh blocks: requires `r.block` to be
duplicate-free, currently all-`false`, disjoint from all prior `s.frozen`
points, and strictly larger than just the current run's query count
`(queries r.tree s.oracle).length` (without recounting earlier frozen blocks). -/
def FreshReady (s : State (α := α)) (r : Stage (α := α)) : Prop :=
  r.block.Nodup ∧ (∀ q ∈ r.block, s.oracle q = false) ∧
    (∀ q ∈ r.block, q ∉ s.frozen) ∧ (queries r.tree s.oracle).length < r.block.length

/-- Under `FreshReady s r`, the existing bounded `freshChoice` (`List.find?`)
is guaranteed to locate an unqueried, unfrozen point in `r.block`. -/
theorem fresh_selection_exists (s : State (α := α)) (r : Stage (α := α))
    (h : FreshReady s r) : ∃ x,
      PNP.FiniteOracleStages.freshChoice r.block (s.frozen ++ queries r.tree s.oracle) = some x := by
  obtain ⟨x, hx, hn⟩ := PNP.OracleQueries.exists_unqueried r.block
    (queries r.tree s.oracle) h.1 h.2.2.2
  have hf : x ∉ s.frozen ++ queries r.tree s.oracle := by
    simp [h.2.2.1 x hx, hn]
  cases hc : PNP.FiniteOracleStages.freshChoice r.block
      (s.frozen ++ queries r.tree s.oracle) with
  | some y => exact ⟨y, rfl⟩
  | none =>
      have hh := List.find?_eq_none.mp hc x hx
      simp [hf] at hh

/-- Under `FreshReady s r`, one `advance s r` step defeats the projected total
stage `projectStage r`. -/
theorem advance_project_defeats_fresh (s : State (α := α)) (r : Stage (α := α))
    (h : FreshReady s r) :
    PNP.FiniteOracleStages.Defeated (advance s r).oracle (projectStage r) := by
  cases ha : PNP.OracleQueries.answer (project r.tree) s.oracle with
  | true =>
      have hs : PNP.FiniteOracleStages.selected s (projectStage r) = none := by
        simp [PNP.FiniteOracleStages.selected, projectStage, ha]
      have hb : r.block.any s.oracle = false := by
        apply List.any_eq_false.mpr
        intro x hx
        simp [h.2.1 x hx]
      have he : (advance s r).oracle = s.oracle := by
        simp only [advance, PNP.FiniteOracleStages.advance, hs]
      change PNP.OracleQueries.answer (project r.tree) (advance s r).oracle ≠
        r.block.any (advance s r).oracle
      rw [he, ha, hb]
      decide
  | false =>
      obtain ⟨x, hx⟩ := fresh_selection_exists s r h
      have hs : PNP.FiniteOracleStages.selected s (projectStage r) = some x := by
        simp [PNP.FiniteOracleStages.selected, projectStage, ha, hx]
      have hmem := (PNP.FiniteOracleStages.selected_sound s (projectStage r) hs).1
      have hb : r.block.any (PNP.OracleQueries.insertBit s.oracle x) = true :=
        List.any_eq_true.mpr ⟨x, hmem, by simp [PNP.OracleQueries.insertBit]⟩
      have hp := PNP.OracleQueries.answer_eq_of_agree (project r.tree) s.oracle
        (advance s r).oracle (fun q hq =>
          PNP.FiniteOracleStages.advance_agrees s (projectStage r) q (by
            simp only [project_queries] at hq
            simp [projectStage, hq]))
      change PNP.OracleQueries.answer (project r.tree) (advance s r).oracle ≠
        r.block.any (advance s r).oracle
      rw [hp, ha]
      simpa [advance, PNP.FiniteOracleStages.advance, hs] using
        (by simp [hb] : false ≠ r.block.any (PNP.OracleQueries.insertBit s.oracle x))

/-- Threads `FreshReady` sequentially across a list of clocked stages. -/
def FreshReadyStages : State (α := α) → List (Stage (α := α)) → Prop
  | _, [] => True
  | s, r :: rs => FreshReady s r ∧ FreshReadyStages (advance s r) rs

/-- Fresh-block finite diagonalization theorem: under `FreshReadyStages s rs`,
every stage in `rs` is defeated by `(runStages s rs).oracle`, protecting the
query traces of timeouts, rejections, and acceptances alike. -/
theorem runStages_defeats_all_fresh (s : State (α := α)) (rs : List (Stage (α := α)))
    (hr : FreshReadyStages s rs) : ∀ r ∈ rs, Defeated (runStages s rs).oracle r := by
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih =>
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with heq | hq
      · subst q
        apply defeat_of_projection
        exact PNP.FiniteOracleStages.defeated_persists (advance s r) (rs.map projectStage)
          (projectStage r) (advance_project_defeats_fresh s r hr.1)
          (PNP.FiniteOracleStages.advance_freezes_block s (projectStage r))
          (PNP.FiniteOracleStages.advance_freezes_trace s (projectStage r))
      · exact ih (advance s r) hr.2 q hq

/-- Small concrete test stage whose tree queries `0` and times out (`none`)
with candidate block `[1, 2, 3]`, used in the sanity checks below. -/
def sampleTimeout : Stage (α := Nat) :=
  ⟨.query 0 (fun _ => .halt none), [1, 2, 3]⟩

example : (advance ⟨fun _ => false, [], []⟩ sampleTimeout).frozen = [0, 1, 2, 3] := by decide
example : (advance ⟨fun _ => false, [], []⟩ sampleTimeout).inserted = [] := by decide

end PNP.ClockedOracle
