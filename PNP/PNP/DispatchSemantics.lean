import PNP.DispatchResult

/-! Exact connection of the dispatch tags to the original finite-control
machine. The dispatcher identifies an action; physically performing it remains
a separate counted operation. -/
namespace PNP.DispatchSemantics
open PNP.BinaryMachine PNP.SelectedListDecoder
open PNP.SelectedDispatchCandidate (result)

/-- The specification uses the unchanged original program enumeration. -/
theorem result_original (e q : Nat) (s : Symbol) :
    result e q s =
      match lookup (decodeProgram e) q s with
      | none => (0,0)
      | some (d,o) =>
        if o=0 then (PNP.DispatchResult.haltTag s,0)
        else if o≤5 ∧ d<(decodeProgram e).length then (o+2,d) else (0,0) := by
  unfold result
  rw [lookupCode_eq]
  cases h : lookup (decodeProgram e) q s with
  | none => rfl
  | some ins =>
    rcases ins with ⟨d,o⟩
    simp only [rowPresent_eq]
    by_cases ho : o=0
    · simp only [ho,ite_true]
      cases s with
      | none => rfl
      | some b => cases b <;> rfl
    · simp only [ho,ite_false]

/-- Interpret only the two successful halt tags as Boolean answers. -/
def observeTag (tag : Nat) : Option Bool :=
  if tag=1 then some false else if tag=2 then some true else none

/-- The numerical dispatch result observes exactly the original target halt,
including a halt whose unused successor is outside the program. -/
theorem observation (e q : Nat) (s : Symbol) (l R : List Symbol) :
    observeTag (result e q s).1 = haltOutput (decodeProgram e) (q,l,s,R) := by
  rw [result_original]
  unfold haltOutput
  cases h : lookup (decodeProgram e) q s with
  | none => simp [observeTag]
  | some ins =>
    rcases ins with ⟨d,o⟩
    simp only [Option.bind_some]
    by_cases ho : o=0
    · simp only [ho,ite_true]
      cases s with
      | none => rfl
      | some b => cases b <;> rfl
    · simp only [ho,ite_false]
      split
      · have h1 : o+2≠1 := by omega
        simp [observeTag,h1,ho]
      · rfl

/-- Reconstruct a target action from the active tag and returned label. This is
a specification-level operation, not an uncharged machine instruction. -/
def applyResult (out : Nat × Nat) (t : TapeData) : Option Config :=
  if 3≤out.1 then (action (out.1-2) t).map (out.2,·) else none

/-- Every active result contains exactly the original target step's action and
label; failure and successful halt have no active step. -/
theorem active_step (e : Nat) (c : Config) :
    applyResult (result e c.1 c.2.2.1) c.2 = step (decodeProgram e) c := by
  rcases c with ⟨q,l,s,R⟩
  rw [result_original]
  unfold step
  cases h : lookup (decodeProgram e) q s with
  | none => simp [applyResult]
  | some ins =>
    rcases ins with ⟨d,o⟩
    simp only [Option.bind_some]
    by_cases ho : o=0
    · subst o
      have ht : PNP.DispatchResult.haltTag s<3 := by
        cases s with
        | none => decide
        | some b => cases b <;> decide
      simp [applyResult,show ¬3≤PNP.DispatchResult.haltTag s by omega,action]
    · simp only [ho,ite_false]
      by_cases hd : d<(decodeProgram e).length
      · simp only [hd,ite_true,and_true]
        by_cases hfive : o≤5
        · simp [hfive,applyResult,show 3≤o+2 by omega]
        · have h1 : o≠1 := by omega
          have h2 : o≠2 := by omega
          have h3 : o≠3 := by omega
          have h4 : o≠4 := by omega
          have h5 : o≠5 := by omega
          simp [hfive,applyResult,action,h1,h2,h3,h4,h5]
      · simp [hd,applyResult]

end PNP.DispatchSemantics
