import PNP.ExternalInitializerBlocks

/-! Counted continuation jumps after existing library calls in the initializer. -/
namespace PNP.BinaryExternalCalls
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate
open PNP.SelectedDispatchCandidate (block render)
open PNP.ExternalInitializerBlocks
open PNP.BinaryFinitePortAssembly (EmptyPorts)
open PNP.BinarySubroutineComposition (shiftConfig relocate)
open PNP.BinaryCounter (executes_trans)

/-- Executing the installed continuation costs one additional physical write. -/
theorem call_run (name : String) (p : Program) (port : Nat) (out : String)
    (hb : call name p port out∈blocks) (hp : p[port]?=some [])
    (ht : addr out<program.length) {c : Config} {t : Nat} {l r : List Symbol}
    (h : Executes (step p) c t (port,l,none,r)) :
    Executes (step program) (shiftConfig (addr name) c) (t+1) (addr out,l,none,r) := by
  have hq : port<p.length := List.getElem?_eq_some_iff.mp hp |>.1
  have hr := runs (call name p port out) hb (by simpa [EmptyPorts,call,block] using hp) h
  have hl := named_lookup (call name p port out) hb port none hq
  have hg : lookup (render blocks (call name p port out)) port none=some (addr out,3) := by
    unfold lookup
    change ((relocate (addr name) p).set port
      [(addr out,3),(addr out,3),(addr out,3)])[port]?.bind _=_
    rw [List.getElem?_set_self (by simpa using hq)]
    rfl
  rw [hg] at hl
  simp only [call,block] at hl
  have hj : step program (addr name+port,l,none,r)=some (addr out,l,none,r) := by
    simp only [step,hl,Option.bind_some,ht,↓reduceIte]
    rfl
  exact executes_trans hr (Executes.next hj (Executes.refl _))

/-- Every installed call continuation is range checked by the finite metadata. -/
theorem call_target_range (name : String) (p : Program) (port : Nat) (out : String)
    (hb : call name p port out∈blocks) : addr out<program.length := by
  obtain ⟨b,hm,he,hq⟩ := PNP.ExternalInitializerTableMetadata.references_valid _ hb
    (port,List.replicate 3 (ref out 3)) (by simp [call,block])
    (ref out 3) (by simp)
  have h := named_range b hm 0 hq
  simpa only [ref,Nat.add_zero,he] using h

theorem call_run_auto (name : String) (p : Program) (port : Nat) (out : String)
    (hb : call name p port out∈blocks) (hp : p[port]?=some [])
    {c : Config} {t : Nat} {l r : List Symbol}
    (h : Executes (step p) c t (port,l,none,r)) :
    Executes (step program) (shiftConfig (addr name) c) (t+1) (addr out,l,none,r) :=
  call_run name p port out hb hp (call_target_range name p port out hb) h

end PNP.BinaryExternalCalls
