import PNP.FiniteOracleStages

/-!
Finite oracle adversaries whose bounded runs can reject, accept, or fail to
return a valid Boolean within their supplied clock. `none` covers timeout and
invalid output. Every outcome freezes the full query trace and candidate block.

These are finite interaction trees. A real-step machine-to-tree compiler,
fresh block construction from the clock, and PA-internal correctness remain
separate obligations. The existing finite-stage implementation is reused by
projecting failed runs to the no-insertion branch; a separate trace theorem
preserves the actual `Option Bool` outcome, including timeout.
-/

namespace PNP.ClockedOracle

inductive QueryTree (α : Type) where
  | halt : Option Bool → QueryTree α
  | query : α → (Bool → QueryTree α) → QueryTree α

def outcome {α : Type} : QueryTree α → (α → Bool) → Option Bool
  | .halt b, _ => b
  | .query q next, A => outcome (next (A q)) A

def queries {α : Type} : QueryTree α → (α → Bool) → List α
  | .halt _, _ => []
  | .query q next, A => q :: queries (next (A q)) A

/-- Failed runs take the no-insertion branch, like accepted runs. This is only
the finite adversary's branch selector, not the candidate's returned answer. -/
def project {α : Type} : QueryTree α → PNP.OracleQueries.QueryTree α
  | .halt b => .halt (b.getD true)
  | .query q next => .query q (fun b => project (next b))

@[simp] theorem project_answer {α : Type} (tree : QueryTree α) (A : α → Bool) :
    PNP.OracleQueries.answer (project tree) A = (outcome tree A).getD true := by
  induction tree with
  | halt b => rfl
  | query q next ih => exact ih (A q)

@[simp] theorem project_queries {α : Type} (tree : QueryTree α) (A : α → Bool) :
    PNP.OracleQueries.queries (project tree) A = queries tree A := by
  induction tree with
  | halt b => rfl
  | query q next ih => exact congrArg (List.cons q) (ih (A q))

theorem outcome_eq_of_agree {α : Type} (tree : QueryTree α) (A B : α → Bool)
    (h : ∀ q ∈ queries tree A, B q = A q) : outcome tree B = outcome tree A := by
  induction tree with
  | halt b => rfl
  | query q next ih =>
      have hq : B q = A q := h q (by simp [queries])
      simp only [outcome, hq]
      exact ih (A q) (fun r hr => h r (by simp [queries, hr]))

theorem queries_eq_of_agree {α : Type} (tree : QueryTree α) (A B : α → Bool)
    (h : ∀ q ∈ queries tree A, B q = A q) : queries tree B = queries tree A := by
  simpa using PNP.FiniteOracleStages.queries_eq_of_agree (project tree) A B
    (by simpa using h)

variable {α : Type} [DecidableEq α]

structure Stage where
  tree : QueryTree α
  block : List α

abbrev State := PNP.FiniteOracleStages.State (α := α)

def projectStage (r : Stage (α := α)) : PNP.FiniteOracleStages.Stage (α := α) :=
  ⟨project r.tree, r.block⟩

def advance (s : State (α := α)) (r : Stage (α := α)) : State (α := α) :=
  PNP.FiniteOracleStages.advance s (projectStage r)

def Ready (s : State (α := α)) (r : Stage (α := α)) : Prop :=
  PNP.FiniteOracleStages.Ready s (projectStage r)

def Defeated (A : α → Bool) (r : Stage (α := α)) : Prop :=
  outcome r.tree A ≠ some (r.block.any A)

/-- The semantic certification predicate requires a successful Boolean result;
therefore both incorrect output and timeout/invalid output defeat it. -/
def Certified (A : α → Bool) (r : Stage (α := α)) : Prop :=
  outcome r.tree A = some (r.block.any A)

theorem advance_frozen (s : State (α := α)) (r : Stage (α := α)) :
    (advance s r).frozen = s.frozen ++ queries r.tree s.oracle ++ r.block := by
  simp [advance, PNP.FiniteOracleStages.advance_frozen, projectStage]

theorem advance_preserves_outcome (s : State (α := α)) (r : Stage (α := α)) :
    outcome r.tree (advance s r).oracle = outcome r.tree s.oracle := by
  apply outcome_eq_of_agree
  intro q hq
  exact PNP.FiniteOracleStages.advance_agrees s (projectStage r) q
    (by simp [projectStage, hq])

theorem advance_preserves_queries (s : State (α := α)) (r : Stage (α := α)) :
    queries r.tree (advance s r).oracle = queries r.tree s.oracle := by
  simpa [advance, projectStage] using
    PNP.FiniteOracleStages.advance_preserves_queries s (projectStage r)

/-- A failed run changes no oracle bits, but still freezes its complete trace
and the whole test block via `advance_frozen`. -/
theorem timeout_no_insertion (s : State (α := α)) (r : Stage (α := α))
    (ht : outcome r.tree s.oracle = none) :
    (advance s r).oracle = s.oracle ∧ (advance s r).inserted = s.inserted := by
  have hs : PNP.FiniteOracleStages.selected s (projectStage r) = none := by
    simp [PNP.FiniteOracleStages.selected, projectStage, ht]
  simp [advance, PNP.FiniteOracleStages.advance, hs]

omit [DecidableEq α] in
theorem defeat_of_projection (A : α → Bool) (r : Stage (α := α))
    (h : PNP.FiniteOracleStages.Defeated A (projectStage r)) : Defeated A r := by
  intro heq
  apply h
  simp [projectStage, heq]

theorem advance_defeats (s : State (α := α)) (r : Stage (α := α)) (h : Ready s r) :
    Defeated (advance s r).oracle r :=
  defeat_of_projection _ r (PNP.FiniteOracleStages.advance_defeats s (projectStage r) h)

def runStages (s : State (α := α)) (rs : List (Stage (α := α))) : State (α := α) :=
  PNP.FiniteOracleStages.runStages s (rs.map projectStage)

def ReadyStages (s : State (α := α)) (rs : List (Stage (α := α))) : Prop :=
  PNP.FiniteOracleStages.ReadyStages s (rs.map projectStage)

theorem runStages_preserves_frozen (s : State (α := α)) (rs : List (Stage (α := α))) :
    ∀ q ∈ s.frozen, (runStages s rs).oracle q = s.oracle q :=
  PNP.FiniteOracleStages.runStages_preserves_frozen s (rs.map projectStage)

/-- Full trace protection preserves the exact optional result. In particular,
a timed-out run cannot become a successful run after later oracle changes. -/
theorem protected_outcome_persists (s : State (α := α)) (rs : List (Stage (α := α)))
    (tree : QueryTree α) (htrace : queries tree s.oracle ⊆ s.frozen) :
    outcome tree (runStages s rs).oracle = outcome tree s.oracle :=
  outcome_eq_of_agree tree _ _
    (fun q hq => runStages_preserves_frozen s rs q (htrace hq))

theorem advance_timeout_persists (s : State (α := α)) (r : Stage (α := α))
    (rs : List (Stage (α := α))) (ht : outcome r.tree s.oracle = none) :
    outcome r.tree (runStages (advance s r) rs).oracle = none := by
  rw [protected_outcome_persists (advance s r) rs r.tree, advance_preserves_outcome, ht]
  rw [advance_preserves_queries]
  intro q hq
  simp [advance_frozen, hq]

/-- A timed-out or invalid run is a permanent failed certificate even without
any freshness or query-count hypothesis on this stage or later stages. -/
theorem timeout_remains_defeated (s : State (α := α)) (r : Stage (α := α))
    (rs : List (Stage (α := α))) (ht : outcome r.tree s.oracle = none) :
    Defeated (runStages (advance s r) rs).oracle r := by
  unfold Defeated
  rw [advance_timeout_persists s r rs ht]
  simp

/-- Exactly the supplied finite list of clocked candidates is processed. Every
successful Boolean error and every clock failure survives in the final oracle. -/
theorem runStages_defeats_all (s : State (α := α)) (rs : List (Stage (α := α)))
    (hr : ReadyStages s rs) : ∀ r ∈ rs, Defeated (runStages s rs).oracle r := by
  intro r hmem
  apply defeat_of_projection
  exact PNP.FiniteOracleStages.runStages_defeats_all s (rs.map projectStage) hr
    (projectStage r) (List.mem_map.mpr ⟨r, hmem, rfl⟩)

theorem runStages_inserted_length (s : State (α := α)) (rs : List (Stage (α := α))) :
    (runStages s rs).inserted.length ≤ s.inserted.length + rs.length := by
  simpa [runStages] using
    PNP.FiniteOracleStages.runStages_inserted_length s (rs.map projectStage)

theorem finite_support (baseline : α → Bool) (initialFrozen : List α)
    (rs : List (Stage (α := α))) :
    ∃ support : List α, support.length ≤ rs.length ∧ ∀ q, q ∉ support →
      (runStages ⟨baseline, initialFrozen, []⟩ rs).oracle q = baseline q := by
  simpa [runStages] using
    PNP.FiniteOracleStages.finite_support baseline initialFrozen (rs.map projectStage)

/-- The source's sharper freshness condition only counts the new run's
queries: its entire candidate block is disjoint from prior frozen bits. -/
def FreshReady (s : State (α := α)) (r : Stage (α := α)) : Prop :=
  r.block.Nodup ∧ (∀ q ∈ r.block, s.oracle q = false) ∧
    (∀ q ∈ r.block, q ∉ s.frozen) ∧ (queries r.tree s.oracle).length < r.block.length

/-- The existing bounded `find?` succeeds from fresh-block disjointness and
fewer queries than candidates, without counting old frozen blocks again. -/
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

def FreshReadyStages : State (α := α) → List (Stage (α := α)) → Prop
  | _, [] => True
  | s, r :: rs => FreshReady s r ∧ FreshReadyStages (advance s r) rs

/-- Exact fresh-block form of the finite clocked construction. The counted
queries can come from a timeout, rejection, or acceptance; all are protected. -/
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

def sampleTimeout : Stage (α := Nat) :=
  ⟨.query 0 (fun _ => .halt none), [1, 2, 3]⟩

example : (advance ⟨fun _ => false, [], []⟩ sampleTimeout).frozen = [0, 1, 2, 3] := by decide
example : (advance ⟨fun _ => false, [], []⟩ sampleTimeout).inserted = [] := by decide

end PNP.ClockedOracle
