import PNP.MovingPacketLayout
import PNP.BinaryObservation

/-!
# Moving-Packet Target-Machine Semantic Case Split

Translates the eight dispatch tags of `PNP.SelectedDispatchCandidate.result`
into the exact `BinaryMachine.step`, `haltOutput`, and `boundedRun` semantics
of `decodeProgram e` needed by the moving-packet simulation cycle.

## Scope and modeling boundaries
- Preserves `BinaryMachine`'s exact observation-before-fuel-zero convention:
  non-active tags (`< 3`) determine `haltOutput` identically across every fuel
  budget `T` (`nonactive_all_budgets`), whereas active tags (`≥ 3`) correspond
  to an executable target step (`active_result`) that decrements positive fuel
  by `1` (`output_succ`).
-/
namespace PNP.MovingPacketSemantics
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.DispatchSemantics

/-- Shorthand for the dispatcher's `(tag, nextState)` result on code `e` and
simulated configuration `c`. -/
abbrev out (e : Nat) (c : Config) := PNP.SelectedDispatchCandidate.result e c.1 c.2.2.1

/-- Any non-active dispatch tag (`(out e c).1 < 3`) means `decodeProgram e`
halts immediately at `c`. -/
theorem nonactive_step (e : Nat) (c : Config) (h : (out e c).1<3) :
    step (decodeProgram e) c=none := by
  have hs := active_step e c
  rw [←hs]
  simp [applyResult,show ¬3≤(out e c).1 by omega]

/-- On any non-active tag (`< 3`), tag `0` produces `none` while tags `1` and
`2` produce the current head symbol `c.2.2.1`, matching `haltOutput (decodeProgram e) c`. -/
theorem nonactive_output (e : Nat) (c : Config) (h : (out e c).1<3) :
    (if (out e c).1=0 then none else c.2.2.1)=haltOutput (decodeProgram e) c := by
  have ho := observation e c.1 c.2.2.1 c.2.1 c.2.2.2
  have hcases : (out e c).1=0 ∨ (out e c).1=1 ∨ (out e c).1=2 := by omega
  rcases hcases with hz | hf | ht
  · simpa [out,show (PNP.SelectedDispatchCandidate.result e c.1 c.2.2.1).1=0 from hz,
      observeTag] using ho
  · have hob : haltOutput (decodeProgram e) c=some false := by
      simpa only [show (PNP.SelectedDispatchCandidate.result e c.1 c.2.2.1).1=1 from hf,
        observeTag,ite_true] using ho.symm
    have hh : c.2.2.1=some false := haltOutput_head _ _ hob
    simp [hf,hh,hob]
  · have hob : haltOutput (decodeProgram e) c=some true := by
      simpa only [show (PNP.SelectedDispatchCandidate.result e c.1 c.2.2.1).1=2 from ht,
        observeTag,show ¬(2:Nat)=1 by decide,ite_false,ite_true] using ho.symm
    have hh : c.2.2.1=some true := haltOutput_head _ _ hob
    simp [ht,hh,hob]

/-- Any active dispatch tag (`(out e c).1 ≥ 3`) yields an executable action
`1 ≤ tag - 2 ≤ 5`, the exact successor configuration `((out e c).2, t)` with
`(out e c).2 ≤ e`, and `haltOutput = none`. -/
theorem active_result (e : Nat) (c : Config) (h : 3≤(out e c).1) :
    ∃ t : TapeData,
      action ((out e c).1-2) c.2=some t ∧
      step (decodeProgram e) c=some ((out e c).2,t) ∧
      (out e c).2≤e ∧ 1≤(out e c).1-2 ∧ (out e c).1-2≤5 ∧
      haltOutput (decodeProgram e) c=none := by
  have htag : (out e c).1<8 := PNP.DispatchResult.tag_lt_eight e c.1 c.2.2.1
  have hop : 1≤(out e c).1-2 ∧ (out e c).1-2≤5 := by omega
  have ha := (PNP.BinaryObservation.action_success_iff ((out e c).1-2) c.2).mpr hop
  cases hx : action ((out e c).1-2) c.2 with
  | none => simp [hx] at ha
  | some t =>
    have hs : step (decodeProgram e) c=some ((out e c).2,t) := by
      have hh := active_step e c
      simpa only [applyResult,show 3≤(PNP.SelectedDispatchCandidate.result e c.1 c.2.2.1).1 from h,
        ite_true,hx,Option.map_some] using hh.symm
    have ho : haltOutput (decodeProgram e) c=none := by
      have h1 : ¬(out e c).1=1 := by omega
      have h2 : ¬(out e c).1=2 := by omega
      have hh := observation e c.1 c.2.2.1 c.2.1 c.2.2.2
      simpa only [observeTag,show ¬(PNP.SelectedDispatchCandidate.result e c.1 c.2.2.1).1=1 from h1,
        show ¬(PNP.SelectedDispatchCandidate.result e c.1 c.2.2.1).1=2 from h2,ite_false] using hh.symm
    exact ⟨t,rfl,hs,PNP.MovingPacketLayout.result_label_le e c.1 c.2.2.1,hop.1,hop.2,ho⟩

/-- A halted configuration `(step p c = none)` consumes zero steps in
`boundedRun p T c` for every budget `T`. -/
theorem boundedRun_halted (p : Program) (c : Config) (T : Nat) (h : step p c=none) :
    boundedRun p T c=(c,0) := by
  rw [boundedRun_eq]
  exact run_of_halted _ _ _ h

/-- For any non-active dispatch tag (`< 3`), `haltOutput` after `boundedRun` is
independent of the supplied fuel budget `T`. -/
theorem nonactive_all_budgets (e : Nat) (c : Config) (T : Nat) (h : (out e c).1<3) :
    haltOutput (decodeProgram e) (boundedRun (decodeProgram e) T c).1=
      if (out e c).1=0 then none else c.2.2.1 := by
  rw [boundedRun_halted _ c T (nonactive_step e c h)]
  exact (nonactive_output e c h).symm

/-- Stepping from `c` to `c'` advances `boundedRun p (T + 1) c` to
`boundedRun p T c'`, preserving the final `haltOutput`. -/
theorem output_succ (p : Program) (c c' : Config) (T : Nat) (h : step p c=some c') :
    haltOutput p (boundedRun p (T+1) c).1=haltOutput p (boundedRun p T c').1 := by
  simp only [boundedRun_eq,run,h]

end PNP.MovingPacketSemantics
