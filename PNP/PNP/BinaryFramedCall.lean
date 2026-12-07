import PNP.BinaryFramedEntry
import PNP.BinaryFramedSimulation
import PNP.BinaryFramedReturn

/-! The supplied returning-call compiler is correct on every prepared guarded
frame, for every source trace that actually halts inside its stated bound. -/
namespace PNP.BinaryFramedCall
open PNP.BinaryMachine PNP.ClockedSearch PNP.FramedCallCandidate PNP.FramedCallLayout
open PNP.BinaryCounter (executes_trans)

/-- Source terminal behavior depends on its actual head and label; the paired
physical tape is not passed off as the original source tape. -/
theorem terminal_entry (p : Program) (fr tr : Row) (c : Config) (lg rg : Nat)
    (old : Symbol) (L R : List Symbol) (hq : c.1<p.length) (hs : step p c=none) :
    step (compile p fr tr) (embed c lg rg old L R)=
      some (cleanup p (decide (haltOutput p c=some true)),right (embed c lg rg old L R).2) := by
  apply PNP.BinaryFramedCallSteps.step_of_lookup
  · exact (PNP.FramedCallTableFacts.lookup_source p fr tr c.1 c.2.2.1 hq).trans
      (congrArg some (PNP.BinaryFramedCallSteps.compile_terminal p c hs))
  · simpa only [Nat.add_zero] using PNP.FramedCallTableFacts.cleanup_lt p fr tr
      (decide (haltOutput p c=some true)) 0 (by decide)
  · rfl

/-- The original contract, including arbitrary caller rows and exterior frames.
The bound includes entry and cleanup; preparing the guarded input is a premise. -/
theorem intended_return : IntendedReturn := by
  intro p fr tr x H t c old L R hp ht he hs
  obtain ⟨k,lg,rg,hk,hlg,_,_,hrg,hw,hsize,hrun⟩ :=
    PNP.BinaryFramedSimulation.simulates p fr tr he H (H+1) old L R ht (by omega)
  have hq : c.1<p.length := PNP.BinaryBooleanize.final_label_lt p he hp
  have henter := PNP.BinaryFramedEntry.enters p fr tr H x old L R
  have hterm := terminal_entry p fr tr c lg rg old L R hq hs
  have hclean := PNP.BinaryFramedReturn.cleans p fr tr
    (decide (haltOutput p c=some true)) c lg rg old L R (by omega)
  have h := executes_trans henter (executes_trans hrun (Executes.next hterm hclean))
  let total := (2*H+4)+(k+(2*c.2.1.length+8*width c+2*lg+8+1))
  refine ⟨total,?_,?_⟩
  · rw [width_initial] at hw
    have hl : c.2.1.length+1≤width c := by unfold width; omega
    have hn : max x.length 1≤x.length+1 := by omega
    dsimp only [total]
    omega
  · rw [width_initial] at hsize
    have heq : width c+lg+rg=2*H+max x.length 1+1 := by omega
    simpa only [heq,finished,blanks,List.singleton_append,List.cons_append,List.nil_append,total] using h

/-- The same scratch-clearing return counts ordinary Mathlib TM0 transitions. -/
theorem actual_moves (p : Program) (fr tr : Row) (x : Word) (H t : Nat)
    (c : Config) (old : Symbol) (L R : List Symbol) (hp : 0<p.length) (ht : t≤H)
    (he : Executes (step p) (initial x) t c) (hs : step p c=none) :
    ∃ k≤20*(H+x.length+2), Executes (Turing.TM0.step (machine (compile p fr tr)))
      (toConfig (prepared H x old L R)) k
      (toConfig (finished p H x (decide (haltOutput p c=some true)) L R)) := by
  obtain ⟨k,hk,h⟩ := intended_return p fr tr x H t c old L R hp ht he hs
  exact ⟨k,hk,executes_toTM0 _ h⟩

end PNP.BinaryFramedCall
