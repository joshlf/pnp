import PNP.ExternalInitializerBlocks

/-!
# Installed Library-Call Continuation Lemmas (`PNP.BinaryExternalCalls`)

This module proves that any library subroutine block `call name p port out`
installed in `ExternalInitializerCandidate.blocks` (where `p[port]? = some []`
is an empty return port) executes inside `program` for `t + 1` steps: `t` steps
for the transported library trace plus `1` charged blank-preserving write step
for the installed continuation jump to `addr out` (`call_run`, `call_run_auto`),
with target range discharged automatically from static block metadata
(`call_target_range`).
-/
namespace PNP.BinaryExternalCalls
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate
open PNP.SelectedDispatchCandidate (block render)
open PNP.ExternalInitializerBlocks
open PNP.BinaryFinitePortAssembly (EmptyPorts)
open PNP.BinarySubroutineComposition (shiftConfig relocate)
open PNP.BinaryCounter (executes_trans)

/-- Runs an installed library call `call name p port out` inside `program`:
transports a `t`-step trace of `p` ending at empty port `port` with blank head,
then executes the 1-step blank-preserving jump to `addr out`. -/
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

/-- Discharges `addr out < program.length` for any installed `call` block from
`ExternalInitializerTableMetadata.references_valid`. -/
theorem call_target_range (name : String) (p : Program) (port : Nat) (out : String)
    (hb : call name p port out∈blocks) : addr out<program.length := by
  obtain ⟨b,hm,he,hq⟩ := PNP.ExternalInitializerTableMetadata.references_valid _ hb
    (port,List.replicate 3 (ref out 3)) (by simp [call,block])
    (ref out 3) (by simp)
  have h := named_range b hm 0 hq
  simpa only [ref,Nat.add_zero,he] using h

/-- Convenience wrapper around `call_run` that discharges `addr out <
program.length` automatically via `call_target_range`. -/
theorem call_run_auto (name : String) (p : Program) (port : Nat) (out : String)
    (hb : call name p port out∈blocks) (hp : p[port]?=some [])
    {c : Config} {t : Nat} {l r : List Symbol}
    (h : Executes (step p) c t (port,l,none,r)) :
    Executes (step program) (shiftConfig (addr name) c) (t+1) (addr out,l,none,r) :=
  call_run name p port out hb hp (call_target_range name p port out hb) h

end PNP.BinaryExternalCalls
