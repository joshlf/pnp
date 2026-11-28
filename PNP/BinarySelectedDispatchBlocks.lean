import PNP.BinarySelectedDispatchLayout
import PNP.DispatchTableFacts

/-! Execution of source blocks and the literal resolved bridge rows in the
candidate dispatcher. Every call continuation is an additional physical step. -/
namespace PNP.BinarySelectedDispatchBlocks
open PNP.BinaryMachine PNP.ClockedSearch PNP.SelectedDispatchCandidate
open PNP.BinarySubroutineComposition (shiftConfig relocate)
open PNP.BinaryFinitePortAssembly
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev addr (exits : Fin 8 → Row) (name : String) := address (blocks exits) name

variable (exits : Fin 8 → Row)

theorem named_lookup (b : Block) (hb : b∈blocks exits) (q : Nat) (a : Symbol)
    (hq : q<b.body.length) :
    lookup (programWithExits exits) (addr exits b.name+q) a=
      lookup (render (blocks exits) b) q a :=
  lookup_mem_table (blocks exits) b hb (PNP.DispatchTableFacts.names_nodup exits) q a hq

theorem named_range (b : Block) (hb : b∈blocks exits) (q : Nat) (hq : q<b.body.length) :
    addr exits b.name+q<(programWithExits exits).length :=
  address_local_lt (blocks exits) b hb (PNP.DispatchTableFacts.names_nodup exits) q hq

theorem runs (b : Block) (hb : b∈blocks exits) (hempty : EmptyPorts b)
    {c d : Config} {t : Nat} (h : Executes (step b.body) c t d) :
    Executes (step (programWithExits exits)) (shiftConfig (addr exits b.name) c) t
      (shiftConfig (addr exits b.name) d) :=
  executes_mem_table (blocks exits) b hb (PNP.DispatchTableFacts.names_nodup exits) hempty h

theorem jump (q target : Nat) (l r : List Symbol)
    (hl : lookup (programWithExits exits) q none=some (target,3))
    (ht : target<(programWithExits exits).length) :
    step (programWithExits exits) (q,l,none,r)=some (target,l,none,r) := by
  simp only [step,hl,Option.bind_some,ht,↓reduceIte]
  rfl

/-- A one-port call runs its library body, then executes its installed jump. -/
theorem call_run (name target : String) (p : Program) (port : Nat)
    (hb : call name p [(port,target)]∈blocks exits) (hp : p[port]?=some [])
    (ht : addr exits target<(programWithExits exits).length)
    {c : Config} {t : Nat} {l r : List Symbol}
    (h : Executes (step p) c t (port,l,none,r)) :
    Executes (step (programWithExits exits)) (shiftConfig (addr exits name) c)
      (t+1) (addr exits target,l,none,r) := by
  have hq : port<p.length := List.getElem?_eq_some_iff.mp hp |>.1
  have hr := runs exits (call name p [(port,target)]) hb
    (by simpa [EmptyPorts,call,block] using hp) h
  have hl := named_lookup exits (call name p [(port,target)]) hb port none hq
  have hg : lookup (render (blocks exits) (call name p [(port,target)])) port none=
      some (addr exits target,3) := by
    unfold lookup
    change ((relocate (addr exits name) p).set port
      [(addr exits target,3),(addr exits target,3),(addr exits target,3)])[port]?.bind _=_
    rw [List.getElem?_set_self (by simpa using hq)]
    rfl
  rw [hg] at hl
  have hj := jump exits (addr exits name+port) (addr exits target) l r hl ht
  exact executes_trans hr (Executes.next hj (Executes.refl _))

/-- A literal one-field right bridge, including its final blank write. -/
theorem cross_right (name target : String)
    (hb : cross name 2 target∈blocks exits)
    (ht : addr exits target<(programWithExits exits).length)
    (n : Nat) (l r : List Symbol) :
    Executes (step (programWithExits exits))
      (addr exits name,l,none,List.replicate n (some true)++none::r) (n+2)
      (addr exits target,List.replicate n (some true)++none::l,none,r) := by
  apply PNP.BinaryDispatchBridges.cross_right _ _ (addr exits name+1) _ _ _ _
  · simpa only [cross,block,Nat.add_zero] using (named_lookup exits (cross name 2 target) hb 0 none (by exact of_decide_eq_true rfl)).trans
      (show lookup (render (blocks exits) (cross name 2 target)) 0 none=some (addr exits name+1,2) from rfl)
  · exact (named_lookup exits (cross name 2 target) hb 1 (some true) (by exact of_decide_eq_true rfl)).trans rfl
  · exact (named_lookup exits (cross name 2 target) hb 1 none (by exact of_decide_eq_true rfl)).trans rfl
  · exact named_range exits (cross name 2 target) hb 1 (by exact of_decide_eq_true rfl)
  · exact ht

theorem cross_left (name target : String)
    (hb : cross name 1 target∈blocks exits)
    (ht : addr exits target<(programWithExits exits).length)
    (n : Nat) (l r : List Symbol) :
    Executes (step (programWithExits exits))
      (addr exits name,List.replicate n (some true)++none::l,none,r) (n+2)
      (addr exits target,l,none,List.replicate n (some true)++none::r) := by
  apply PNP.BinaryDispatchBridges.cross_left _ _ (addr exits name+1) _ _ _ _
  · simpa only [cross,block,Nat.add_zero] using (named_lookup exits (cross name 1 target) hb 0 none (by exact of_decide_eq_true rfl)).trans
      (show lookup (render (blocks exits) (cross name 1 target)) 0 none=some (addr exits name+1,1) from rfl)
  · exact (named_lookup exits (cross name 1 target) hb 1 (some true) (by exact of_decide_eq_true rfl)).trans rfl
  · exact (named_lookup exits (cross name 1 target) hb 1 none (by exact of_decide_eq_true rfl)).trans rfl
  · exact named_range exits (cross name 1 target) hb 1 (by exact of_decide_eq_true rfl)
  · exact ht

theorem cross_two_right (name target : String)
    (hb : crossTwo name 2 target∈blocks exits)
    (ht : addr exits target<(programWithExits exits).length)
    (n m : Nat) (l r : List Symbol) :
    Executes (step (programWithExits exits))
      (addr exits name,l,none,List.replicate n (some true)++none::(List.replicate m (some true)++none::r))
      (n+m+3)
      (addr exits target,List.replicate m (some true)++none::(List.replicate n (some true)++none::l),none,r) := by
  apply PNP.BinaryDispatchBridges.cross_two_right _ _ (addr exits name+1) (addr exits name+2) _ _ _ _ _
  · simpa only [crossTwo,block,Nat.add_zero] using (named_lookup exits (crossTwo name 2 target) hb 0 none (by exact of_decide_eq_true rfl)).trans
      (show lookup (render (blocks exits) (crossTwo name 2 target)) 0 none=some (addr exits name+1,2) from rfl)
  · exact (named_lookup exits (crossTwo name 2 target) hb 1 (some true) (by exact of_decide_eq_true rfl)).trans rfl
  · exact (named_lookup exits (crossTwo name 2 target) hb 1 none (by exact of_decide_eq_true rfl)).trans rfl
  · exact (named_lookup exits (crossTwo name 2 target) hb 2 (some true) (by exact of_decide_eq_true rfl)).trans rfl
  · exact (named_lookup exits (crossTwo name 2 target) hb 2 none (by exact of_decide_eq_true rfl)).trans rfl
  · exact named_range exits (crossTwo name 2 target) hb 1 (by exact of_decide_eq_true rfl)
  · exact named_range exits (crossTwo name 2 target) hb 2 (by exact of_decide_eq_true rfl)
  · exact ht

theorem cross_two_left (name target : String)
    (hb : crossTwo name 1 target∈blocks exits)
    (ht : addr exits target<(programWithExits exits).length)
    (n m : Nat) (l r : List Symbol) :
    Executes (step (programWithExits exits))
      (addr exits name,List.replicate n (some true)++none::(List.replicate m (some true)++none::l),none,r)
      (n+m+3)
      (addr exits target,l,none,List.replicate m (some true)++none::(List.replicate n (some true)++none::r)) := by
  apply PNP.BinaryDispatchBridges.cross_two_left _ _ (addr exits name+1) (addr exits name+2) _ _ _ _ _
  · simpa only [crossTwo,block,Nat.add_zero] using (named_lookup exits (crossTwo name 1 target) hb 0 none (by exact of_decide_eq_true rfl)).trans
      (show lookup (render (blocks exits) (crossTwo name 1 target)) 0 none=some (addr exits name+1,1) from rfl)
  · exact (named_lookup exits (crossTwo name 1 target) hb 1 (some true) (by exact of_decide_eq_true rfl)).trans rfl
  · exact (named_lookup exits (crossTwo name 1 target) hb 1 none (by exact of_decide_eq_true rfl)).trans rfl
  · exact (named_lookup exits (crossTwo name 1 target) hb 2 (some true) (by exact of_decide_eq_true rfl)).trans rfl
  · exact (named_lookup exits (crossTwo name 1 target) hb 2 none (by exact of_decide_eq_true rfl)).trans rfl
  · exact named_range exits (crossTwo name 1 target) hb 1 (by exact of_decide_eq_true rfl)
  · exact named_range exits (crossTwo name 1 target) hb 2 (by exact of_decide_eq_true rfl)
  · exact ht

theorem to_symbol (name target : String)
    (hb : toSymbol name target∈blocks exits)
    (ht : addr exits target<(programWithExits exits).length)
    (e : Nat) (s : Symbol) (l r : List Symbol) :
    Executes (step (programWithExits exits))
      (addr exits name,List.replicate e (some true)++none::s::l,none,r) (e+2)
      (addr exits target,l,s,none::(List.replicate e (some true)++none::r)) := by
  apply PNP.BinaryDispatchBridges.to_symbol _ _ (addr exits name+1) _ _ _ _ _
  · simpa only [toSymbol,block,Nat.add_zero] using (named_lookup exits (toSymbol name target) hb 0 none (by exact of_decide_eq_true rfl)).trans
      (show lookup (render (blocks exits) (toSymbol name target)) 0 none=some (addr exits name+1,1) from rfl)
  · exact (named_lookup exits (toSymbol name target) hb 1 (some true) (by exact of_decide_eq_true rfl)).trans rfl
  · exact (named_lookup exits (toSymbol name target) hb 1 none (by exact of_decide_eq_true rfl)).trans rfl
  · exact named_range exits (toSymbol name target) hb 1 (by exact of_decide_eq_true rfl)
  · exact ht

open PNP.BinarySelectedDispatchLayout

/-- Either optional selector port is followed by exactly one charged jump. -/
theorem select_call (name yes no : String)
    (hb : call name (PNP.PromotionSelectorCandidate.selector [] [])
      [(12,yes),(15,no)]∈blocks exits)
    (hy : addr exits yes<(programWithExits exits).length)
    (hn : addr exits no<(programWithExits exits).length)
    (I c M : Nat) (l R : List Symbol) (hC : 2*c≤M-I) :
    Executes (step (programWithExits exits)) (work (addr exits name) I c M l R)
      (PNP.SelectorCost.cost I I c+1)
      (work (addr exits (if PNP.SelectedListDecoder.select c I=0 then no else yes))
        I (PNP.SelectedListDecoder.select c I-1) M l R) := by
  let b := call name (PNP.PromotionSelectorCandidate.selector [] []) [(12,yes),(15,no)]
  have he : EmptyPorts b := by
    intro change hm
    simp only [b,call,block,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl <;> rfl
  have h := runs exits b hb he (PNP.BinarySelectedDispatchLayout.selects I c M l R hC)
  by_cases hz : PNP.SelectedListDecoder.select c I=0
  · simp only [hz,↓reduceIte] at h ⊢
    have hl := named_lookup exits b hb 15 none (by exact of_decide_eq_true rfl)
    have hl' : lookup (programWithExits exits) (addr exits name+15) none=some (addr exits no,3) :=
      hl.trans rfl
    have hj := jump exits (addr exits name+15) (addr exits no) l
      (ones I++none::PNP.BinarySelectorDriver.region (M-I) (0-1) R) hl' hn
    simpa only [shiftConfig,work,Nat.add_zero,b,call,block] using
      executes_trans h (Executes.next hj (Executes.refl _))
  · simp only [hz,↓reduceIte] at h ⊢
    have hl := named_lookup exits b hb 12 none (by exact of_decide_eq_true rfl)
    have hl' : lookup (programWithExits exits) (addr exits name+12) none=some (addr exits yes,3) :=
      hl.trans rfl
    have hj := jump exits (addr exits name+12) (addr exits yes) l
      (ones I++none::PNP.BinarySelectorDriver.region (M-I) (PNP.SelectedListDecoder.select c I-1) R) hl' hy
    simpa only [shiftConfig,work,Nat.add_zero,b,call,block] using
      executes_trans h (Executes.next hj (Executes.refl _))

end PNP.BinarySelectedDispatchBlocks
