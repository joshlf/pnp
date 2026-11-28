import PNP.BinaryMachine

/-! Exact physical execution is independent of finite-list blank padding.
This identifies actual tapes, not arbitrary unequal represented contents. -/
namespace PNP.BinaryTapeCongruence
open PNP.BinaryMachine PNP.ClockedSearch

/-- The represented state and current head are observable from the actual tape. -/
theorem label_eq {c d : Config} (h : toConfig c=toConfig d) : c.1=d.1 :=
  congrArg Turing.TM0.Cfg.q h

theorem head_eq {c d : Config} (h : toConfig c=toConfig d) : c.2.2.1=d.2.2.1 :=
  congrArg (fun z => z.Tape.head) h

theorem step_congr (p : Program) {c d : Config} (h : toConfig c=toConfig d) :
    (step p c).map toConfig=(step p d).map toConfig := by
  rw [step_corresponds,step_corresponds,h]

theorem step_none (p : Program) {c d : Config} (h : toConfig c=toConfig d) :
    step p c=none ↔ step p d=none := by
  have he := step_congr p h
  cases hc : step p c <;> cases hd : step p d <;> simp_all

theorem step_exists (p : Program) {c c' d : Config} (h : toConfig c=toConfig d)
    (hs : step p c=some c') : ∃ d', step p d=some d' ∧ toConfig c'=toConfig d' := by
  have he := step_congr p h
  rw [hs] at he
  cases hd : step p d with
  | none => simp [hd] at he
  | some d' => exact ⟨d',rfl,Option.some.inj (by simpa only [hd,Option.map_some] using he)⟩

/-- Every actual source trace transports with exactly its original count. -/
theorem executes (p : Program) {c c' d : Config} {t : Nat}
    (he : Executes (step p) c t c') (h : toConfig c=toConfig d) :
    ∃ d', Executes (step p) d t d' ∧ toConfig c'=toConfig d' := by
  induction he generalizing d with
  | refl c => exact ⟨d,Executes.refl _,h⟩
  | @next c c' final t hs he ih =>
    obtain ⟨d',hd',ht⟩ := step_exists p h hs
    obtain ⟨last,hl,hf⟩ := ih ht
    exact ⟨last,Executes.next hd' hl,hf⟩

theorem observation (p : Program) {c d : Config} (h : toConfig c=toConfig d) :
    haltOutput p c=haltOutput p d := by
  simp only [haltOutput,label_eq h,head_eq h]

/-- The same external budget produces equal actual tapes and identical counts. -/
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

theorem boundedRun_congr (p : Program) (fuel : Nat) {c d : Config}
    (h : toConfig c=toConfig d) :
    toConfig (boundedRun p fuel c).1=toConfig (boundedRun p fuel d).1 ∧
    (boundedRun p fuel c).2=(boundedRun p fuel d).2 := by
  simpa only [boundedRun_eq] using run_congr p fuel h

theorem bounded_output (p : Program) (fuel : Nat) {c d : Config}
    (h : toConfig c=toConfig d) :
    haltOutput p (boundedRun p fuel c).1=haltOutput p (boundedRun p fuel d).1 :=
  observation p (boundedRun_congr p fuel h).1

/-- Adding only trailing blanks does not change a half-tape. -/
theorem listBlank_append (xs : List Symbol) (n : Nat) :
    Turing.ListBlank.mk (xs++List.replicate n none)=Turing.ListBlank.mk xs := by
  exact Quotient.sound (Or.inr ⟨n,rfl⟩)

theorem padding (q : Nat) (l r : List Symbol) (a : Symbol) (nl nr : Nat) :
    toConfig (q,l++List.replicate nl none,a,r++List.replicate nr none)=toConfig (q,l,a,r) := by
  simp only [toConfig,toTape,listBlank_append]

@[simp] theorem left_blanks (q n : Nat) (a : Symbol) (r : List Symbol) :
    toConfig (q,List.replicate n none,a,r)=toConfig (q,[],a,r) := by
  simpa only [List.nil_append,List.replicate_zero,List.append_nil] using padding q [] r a n 0

end PNP.BinaryTapeCongruence
