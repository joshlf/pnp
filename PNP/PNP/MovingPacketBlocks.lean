import PNP.MovingPacketTableFacts

/-!
# Moving-Packet Block Lookup and Execution Interfaces

Provides block-address resolution (`addr`), row lookup (`named_lookup`,
`node_lookup`, `jump_lookup`), single-step transitions (`node_step`,
`jump_step`), subroutine lifting (`runs`), and sublist membership facts
(`fuel_mem`, `left_mem`, `right_mem`, `fail_range`) for
`PNP.MovingPacketCandidate.program`.

## Scope and modeling boundaries
- Local renderer identities keep the global address table abstract so proofs
  avoid unfolding the full 2,900+ state transition table.
-/
namespace PNP.MovingPacketBlocks
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryFinitePortAssembly
open PNP.SelectedDispatchCandidate (Block Ref address render)
open PNP.MovingPacketCandidate
open PNP.BinarySubroutineComposition (shiftConfig)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- Global state address of named block `name` inside `MovingPacketCandidate.blocks`. -/
abbrev addr (name : String) : Nat := address blocks name

/-- The `"dispatch"` entry block resides at global address `0`. -/
@[simp] theorem dispatch_address : addr "dispatch"=0 := rfl

/-- Looking up local state `q` of a member block `b ∈ blocks` in `program`
agrees with looking up `q` in `render blocks b`. -/
theorem named_lookup (b : Block) (hb : b∈blocks) (q : Nat) (a : Symbol) (hq : q<b.body.length) :
    lookup program (addr b.name+q) a=lookup (render blocks b) q a :=
  lookup_mem_table blocks b hb PNP.MovingPacketTableFacts.names_nodup q a hq

/-- Every local state `q < b.body.length` of a member block `b ∈ blocks` maps
to an in-bounds state index `< program.length`. -/
theorem named_range (b : Block) (hb : b∈blocks) (q : Nat) (hq : q<b.body.length) :
    addr b.name+q<program.length :=
  address_local_lt blocks b hb PNP.MovingPacketTableFacts.names_nodup q hq

/-- Lifts any local execution inside `b.body` of a member block with empty
patched ports into `MovingPacketCandidate.program` at `addr b.name`. -/
theorem runs (b : Block) (hb : b∈blocks) (hempty : EmptyPorts b)
    {c d : Config} {t : Nat} (h : Executes (step b.body) c t d) :
    Executes (step program) (shiftConfig (addr b.name) c) t (shiftConfig (addr b.name) d) :=
  executes_mem_table blocks b hb PNP.MovingPacketTableFacts.names_nodup hempty h

/-- Local lookup inside a rendered one-row `node n row` resolves symbol `a`
by indexing `row` and resolving its block reference against `bs`. -/
theorem local_node_lookup (bs : List Block) (n : String) (row : List Ref) (a : Symbol) :
    lookup (render bs (node n row)) 0 a=
      (row[Encodable.encode a]?).map (fun r => (address bs r.1+r.2.1,r.2.2)) := by
  simp [lookup,render,node,PNP.SelectedDispatchCandidate.block,List.getElem?_map]

/-- Global lookup at `addr n` for a member `node n row ∈ blocks`. -/
theorem node_lookup (n : String) (row : List Ref) (hb : node n row∈blocks) (a : Symbol) :
    lookup program (addr n) a=
      (row[Encodable.encode a]?).map (fun r => (addr r.1+r.2.1,r.2.2)) := by
  have h := named_lookup (node n row) hb 0 a (by change 0<1; decide)
  simpa only [node,PNP.SelectedDispatchCandidate.block,Nat.add_zero] using
    h.trans (local_node_lookup blocks n row a)

/-- Any member `node n row ∈ blocks` has `addr n < program.length`. -/
theorem node_range (n : String) (row : List Ref) (hb : node n row∈blocks) : addr n<program.length := by
  simpa only [node,PNP.SelectedDispatchCandidate.block,Nat.add_zero] using
    named_range (node n row) hb 0 (by change 0<1; decide)

/-- Executes one transition of a member `node n row ∈ blocks` when symbol
`t.2.1` maps to `ref target op` and `action op t = some t'`. -/
theorem node_step (n target : String) (row : List Ref) (op : Nat)
    (hb : node n row∈blocks) (ht : addr target<program.length)
    {t t' : TapeData} (hr : row[Encodable.encode t.2.1]?=some (ref target op))
    (ha : action op t=some t') :
    step program (addr n,t)=some (addr target,t') := by
  have hl := node_lookup n row hb t.2.1
  rw [hr] at hl
  simp only [Option.map_some,ref,Nat.add_zero] at hl
  simp only [step,hl,Option.bind_some,ht,↓reduceIte,ha,Option.map_some]

/-- Global lookup at `addr n` for a uniform `jump n target op ∈ blocks` returns
`some (addr target, op)` on every symbol `a`. -/
theorem jump_lookup (n target : String) (op : Nat) (hb : jump n target op∈blocks) (a : Symbol) :
    lookup program (addr n) a=some (addr target,op) := by
  have h := node_lookup n (List.replicate 3 (ref target op)) hb a
  cases a with
  | none => exact h.trans rfl
  | some b => cases b <;> exact h.trans rfl

/-- Any member `jump n target op ∈ blocks` has `addr n < program.length`. -/
theorem jump_range (n target : String) (op : Nat) (hb : jump n target op∈blocks) :
    addr n<program.length := node_range n _ hb

/-- Executes one transition of a uniform `jump n target op ∈ blocks` whenever
`action op t = some t'`. -/
theorem jump_step (n target : String) (op : Nat) (hb : jump n target op∈blocks)
    (ht : addr target<program.length) {t t' : TapeData} (ha : action op t=some t') :
    step program (addr n,t)=some (addr target,t') := by
  simp only [step,jump_lookup n target op hb t.2.1,Option.bind_some,ht,↓reduceIte,
    ha,Option.map_some]


/-- Every block of any of the five literal fuel-excursion groups (`1 ≤ k ≤ 5`)
is installed in `blocks`. -/
theorem fuel_mem (k : Nat) (hk : 1≤k ∧ k≤5) (b : Block)
    (hb : b∈fuelBlocks ("F"++toString k) (actionEntry k) "fail") : b∈blocks := by
  have hs : b∈(List.range 5).flatMap (fun i =>
      fuelBlocks ("F"++toString (i+1)) (actionEntry (i+1)) "fail") := by
    apply List.mem_flatMap.mpr
    refine ⟨k-1,List.mem_range.mpr (by omega),?_⟩
    simpa only [show k-1+1=k by omega] using hb
  simp only [blocks,List.mem_append,hs,or_true,true_or]

/-- Every block of the left-rotation sublist `leftBlocks "dispatch"` is
installed verbatim in `blocks`. -/
theorem left_mem (b : Block) (hb : b∈leftBlocks "dispatch") : b∈blocks := by
  simp only [blocks,List.mem_append,hb,or_true,true_or]

/-- Every block of the right-rotation sublist `rightBlocks "dispatch"` is
installed verbatim in `blocks`. -/
theorem right_mem (b : Block) (hb : b∈rightBlocks "dispatch") : b∈blocks := by
  simp only [blocks,List.mem_append,hb,or_true,true_or]

/-- The `"fail"` terminal block resides within `program.length`. -/
theorem fail_range : addr "fail"<program.length := by
  have hb : PNP.SelectedDispatchCandidate.block "fail" [[]]∈blocks :=
    List.mem_of_getElem? (show blocks[269]?=some _ from rfl)
  simpa only [PNP.SelectedDispatchCandidate.block,Nat.add_zero] using named_range _ hb 0 (by decide)

end PNP.MovingPacketBlocks
