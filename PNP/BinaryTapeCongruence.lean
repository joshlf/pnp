import PNP.BinaryMachine

/-!
Congruence of `BinaryMachine` execution under finite-list blank padding.

Two finite `Config` values with the same image under `toConfig` represent the
same infinite `Turing.TM0` tape (differing only by trailing `none` cells in
their finite left/right lists). This module proves that single steps, exact
multi-step `Executes` counts, `boundedRun` step counts, and `haltOutput` are all
invariant under `toConfig`-equality, and gives helper lemmas for stripping or
appending trailing blanks.
-/
namespace PNP.BinaryTapeCongruence
open PNP.BinaryMachine PNP.ClockedSearch

/-- Equal `toConfig` images imply equal finite-control states. -/
theorem label_eq {c d : Config} (h : toConfig c=toConfig d) : c.1=d.1 :=
  congrArg Turing.TM0.Cfg.q h

/-- Equal `toConfig` images imply equal symbols under the tape head. -/
theorem head_eq {c d : Config} (h : toConfig c=toConfig d) : c.2.2.1=d.2.2.1 :=
  congrArg (fun z => z.Tape.head) h

/-- One `step p` transition respects `toConfig`-equivalence of finite tapes. -/
theorem step_congr (p : Program) {c d : Config} (h : toConfig c=toConfig d) :
    (step p c).map toConfig=(step p d).map toConfig := by
  rw [step_corresponds,step_corresponds,h]

/-- Two `toConfig`-equivalent configurations halt under `step p` simultaneously. -/
theorem step_none (p : Program) {c d : Config} (h : toConfig c=toConfig d) :
    step p c=none ↔ step p d=none := by
  have he := step_congr p h
  cases hc : step p c <;> cases hd : step p d <;> simp_all

/-- A successful `step p` from `c` transports to a successful step from any
`toConfig`-equivalent configuration `d`, yielding a `toConfig`-equivalent successor. -/
theorem step_exists (p : Program) {c c' d : Config} (h : toConfig c=toConfig d)
    (hs : step p c=some c') : ∃ d', step p d=some d' ∧ toConfig c'=toConfig d' := by
  have he := step_congr p h
  rw [hs] at he
  cases hd : step p d with
  | none => simp [hd] at he
  | some d' => exact ⟨d',rfl,Option.some.inj (by simpa only [hd,Option.map_some] using he)⟩

/-- Every finite execution trace transports across `toConfig`-equivalent starting
configurations with the exact same transition count `t`. -/
theorem executes (p : Program) {c c' d : Config} {t : Nat}
    (he : Executes (step p) c t c') (h : toConfig c=toConfig d) :
    ∃ d', Executes (step p) d t d' ∧ toConfig c'=toConfig d' := by
  induction he generalizing d with
  | refl c => exact ⟨d,Executes.refl _,h⟩
  | @next c c' final t hs he ih =>
    obtain ⟨d',hd',ht⟩ := step_exists p h hs
    obtain ⟨last,hl,hf⟩ := ih ht
    exact ⟨last,Executes.next hd' hl,hf⟩

/-- `haltOutput p` depends only on the represented state and head symbol, so
`toConfig`-equivalent configurations produce identical halt outputs. -/
theorem observation (p : Program) {c d : Config} (h : toConfig c=toConfig d) :
    haltOutput p c=haltOutput p d := by
  simp only [haltOutput,label_eq h,head_eq h]

/-- Running `run (step p) fuel` from `toConfig`-equivalent configurations yields
`toConfig`-equivalent final configurations and identical step counts. -/
theorem run_congr (p : Program) (fuel : Nat) {c d : Config} (h : toConfig c=toConfig d) :
    toConfig (run (step p) fuel c).1=toConfig (run (step p) fuel d).1 ∧
    (run (step p) fuel c).2=(run (step p) fuel d).2 := by
  induction fuel generalizing c d with
  | zero => exact ⟨h,rfl⟩
  | succ fuel ih =>
    cases hs : step p c with
    | none =>
      have hd := (step_none p h).mp hs
      simpa only [run,hs,hd] using And.intro h (rfl : (0:Nat)=0)
    | some c' =>
      obtain ⟨d',hd,ht⟩ := step_exists p h hs
      have hi := ih ht
      simpa only [run,hs,hd] using And.intro hi.1 (congrArg (·+1) hi.2)

/-- Congruence of `boundedRun p fuel` (both final represented tape and exact step
count) under `toConfig`-equivalence. -/
theorem boundedRun_congr (p : Program) (fuel : Nat) {c d : Config}
    (h : toConfig c=toConfig d) :
    toConfig (boundedRun p fuel c).1=toConfig (boundedRun p fuel d).1 ∧
    (boundedRun p fuel c).2=(boundedRun p fuel d).2 := by
  simpa only [boundedRun_eq] using run_congr p fuel h

/-- `haltOutput p` after `boundedRun p fuel` is invariant under trailing-blank
differences in the initial configuration. -/
theorem bounded_output (p : Program) (fuel : Nat) {c d : Config}
    (h : toConfig c=toConfig d) :
    haltOutput p (boundedRun p fuel c).1=haltOutput p (boundedRun p fuel d).1 :=
  observation p (boundedRun_congr p fuel h).1

/-- Appending `n` trailing blank cells (`none`) leaves the quotient half-tape
`Turing.ListBlank.mk` unchanged. -/
theorem listBlank_append (xs : List Symbol) (n : Nat) :
    Turing.ListBlank.mk (xs++List.replicate n none)=Turing.ListBlank.mk xs := by
  exact Quotient.sound (Or.inr ⟨n,rfl⟩)

/-- Appending arbitrary trailing blanks to the left and right finite tape lists
preserves the represented `TM0` configuration `toConfig`. -/
theorem padding (q : Nat) (l r : List Symbol) (a : Symbol) (nl nr : Nat) :
    toConfig (q,l++List.replicate nl none,a,r++List.replicate nr none)=toConfig (q,l,a,r) := by
  simp only [toConfig,toTape,listBlank_append]

/-- A left tape consisting solely of `n` blank cells represents the same `TM0`
configuration as an empty left tape list. -/
@[simp] theorem left_blanks (q n : Nat) (a : Symbol) (r : List Symbol) :
    toConfig (q,List.replicate n none,a,r)=toConfig (q,[],a,r) := by
  simpa only [List.nil_append,List.replicate_zero,List.append_nil] using padding q [] r a n 0

end PNP.BinaryTapeCongruence
