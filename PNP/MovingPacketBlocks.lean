import PNP.MovingPacketTableFacts

/-! Efficient physical lookup and execution interfaces for moving-packet blocks.
Local renderer identities keep the global address environment abstract. -/
namespace PNP.MovingPacketBlocks
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryFinitePortAssembly
open PNP.SelectedDispatchCandidate (Block Ref address render)
open PNP.MovingPacketCandidate
open PNP.BinarySubroutineComposition (shiftConfig)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

abbrev addr (name : String) : Nat := address blocks name

@[simp] theorem dispatch_address : addr "dispatch"=0 := rfl

theorem named_lookup (b : Block) (hb : b∈blocks) (q : Nat) (a : Symbol) (hq : q<b.body.length) :
    lookup program (addr b.name+q) a=lookup (render blocks b) q a :=
  lookup_mem_table blocks b hb PNP.MovingPacketTableFacts.names_nodup q a hq

theorem named_range (b : Block) (hb : b∈blocks) (q : Nat) (hq : q<b.body.length) :
    addr b.name+q<program.length :=
  address_local_lt blocks b hb PNP.MovingPacketTableFacts.names_nodup q hq

theorem runs (b : Block) (hb : b∈blocks) (hempty : EmptyPorts b)
    {c d : Config} {t : Nat} (h : Executes (step b.body) c t d) :
    Executes (step program) (shiftConfig (addr b.name) c) t (shiftConfig (addr b.name) d) :=
  executes_mem_table blocks b hb PNP.MovingPacketTableFacts.names_nodup hempty h

theorem local_node_lookup (bs : List Block) (n : String) (row : List Ref) (a : Symbol) :
    lookup (render bs (node n row)) 0 a=
      (row[Encodable.encode a]?).map (fun r => (address bs r.1+r.2.1,r.2.2)) := by
  simp [lookup,render,node,PNP.SelectedDispatchCandidate.block,List.getElem?_map]

theorem node_lookup (n : String) (row : List Ref) (hb : node n row∈blocks) (a : Symbol) :
    lookup program (addr n) a=
      (row[Encodable.encode a]?).map (fun r => (addr r.1+r.2.1,r.2.2)) := by
  have h := named_lookup (node n row) hb 0 a (by change 0<1; decide)
  simpa only [node,PNP.SelectedDispatchCandidate.block,Nat.add_zero] using
    h.trans (local_node_lookup blocks n row a)

theorem node_range (n : String) (row : List Ref) (hb : node n row∈blocks) : addr n<program.length := by
  simpa only [node,PNP.SelectedDispatchCandidate.block,Nat.add_zero] using
    named_range (node n row) hb 0 (by change 0<1; decide)

theorem node_step (n target : String) (row : List Ref) (op : Nat)
    (hb : node n row∈blocks) (ht : addr target<program.length)
    {t t' : TapeData} (hr : row[Encodable.encode t.2.1]?=some (ref target op))
    (ha : action op t=some t') :
    step program (addr n,t)=some (addr target,t') := by
  have hl := node_lookup n row hb t.2.1
  rw [hr] at hl
  simp only [Option.map_some,ref,Nat.add_zero] at hl
  simp only [step,hl,Option.bind_some,ht,↓reduceIte,ha,Option.map_some]

theorem jump_lookup (n target : String) (op : Nat) (hb : jump n target op∈blocks) (a : Symbol) :
    lookup program (addr n) a=some (addr target,op) := by
  have h := node_lookup n (List.replicate 3 (ref target op)) hb a
  cases a with
  | none => exact h.trans rfl
  | some b => cases b <;> exact h.trans rfl

theorem jump_range (n target : String) (op : Nat) (hb : jump n target op∈blocks) :
    addr n<program.length := node_range n _ hb

theorem jump_step (n target : String) (op : Nat) (hb : jump n target op∈blocks)
    (ht : addr target<program.length) {t t' : TapeData} (ha : action op t=some t') :
    step program (addr n,t)=some (addr target,t') := by
  simp only [step,jump_lookup n target op hb t.2.1,Option.bind_some,ht,↓reduceIte,
    ha,Option.map_some]


/-- Every block of any of the five literal counter excursions is installed. -/
theorem fuel_mem (k : Nat) (hk : 1≤k ∧ k≤5) (b : Block)
    (hb : b∈fuelBlocks ("F"++toString k) (actionEntry k) "fail") : b∈blocks := by
  have hs : b∈(List.range 5).flatMap (fun i =>
      fuelBlocks ("F"++toString (i+1)) (actionEntry (i+1)) "fail") := by
    apply List.mem_flatMap.mpr
    refine ⟨k-1,List.mem_range.mpr (by omega),?_⟩
    simpa only [show k-1+1=k by omega] using hb
  simp only [blocks,List.mem_append,hs,or_true,true_or]

/-- Both full rotation sublists are installed verbatim. -/
theorem left_mem (b : Block) (hb : b∈leftBlocks "dispatch") : b∈blocks := by
  simp only [blocks,List.mem_append,hb,or_true,true_or]

theorem right_mem (b : Block) (hb : b∈rightBlocks "dispatch") : b∈blocks := by
  simp only [blocks,List.mem_append,hb,or_true,true_or]

theorem fail_range : addr "fail"<program.length := by
  have hb : PNP.SelectedDispatchCandidate.block "fail" [[]]∈blocks :=
    List.mem_of_getElem? (show blocks[269]?=some _ from rfl)
  simpa only [PNP.SelectedDispatchCandidate.block,Nat.add_zero] using named_range _ hb 0 (by decide)

end PNP.MovingPacketBlocks
