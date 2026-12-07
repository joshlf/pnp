import PNP.ExternalInitializerTableMetadata

/-!
Lookup, address-range, block-membership, and single-step execution helpers for
the moving-packet external initializer assembly (`ExternalInitializerCandidate`).

Local renderer identities keep the global block list abstract where possible,
and `node_target_range` / `node_step_auto` / `go_step_auto` discharge target
in-range obligations automatically from `ExternalInitializerTableMetadata.references_valid`.
-/
namespace PNP.ExternalInitializerBlocks
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryFinitePortAssembly
open PNP.SelectedDispatchCandidate (Block Ref address render)
open PNP.ExternalInitializerCandidate
open PNP.BinarySubroutineComposition (shiftConfig)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- Global starting row index of block `name` inside `ExternalInitializerCandidate.blocks`. -/
abbrev addr (name : String) : Nat := address blocks name

/-- The entry block `"enter"` begins at row `0`. -/
@[simp] theorem enter_address : addr "enter"=0 := rfl

/-- Global instruction lookup at row `addr b.name + q` (`q < b.body.length`)
agrees with local lookup inside `render blocks b`. -/
theorem named_lookup (b : Block) (hb : b∈blocks) (q : Nat) (a : Symbol) (hq : q<b.body.length) :
    lookup program (addr b.name+q) a=lookup (render blocks b) q a :=
  lookup_mem_table blocks b hb PNP.ExternalInitializerTableFacts.names_nodup q a hq

/-- Every local row `q < b.body.length` of any `b ∈ blocks` resolves to an
in-range row index `< program.length`. -/
theorem named_range (b : Block) (hb : b∈blocks) (q : Nat) (hq : q<b.body.length) :
    addr b.name+q<program.length :=
  address_local_lt blocks b hb PNP.ExternalInitializerTableFacts.names_nodup q hq

/-- Transport an exact `t`-step execution of a library block `b ∈ blocks` with
`EmptyPorts b` into the assembled `program` by shifting state labels by
`addr b.name`. -/
theorem runs (b : Block) (hb : b∈blocks) (hempty : EmptyPorts b)
    {c d : Config} {t : Nat} (h : Executes (step b.body) c t d) :
    Executes (step program) (shiftConfig (addr b.name) c) t (shiftConfig (addr b.name) d) :=
  executes_mem_table blocks b hb PNP.ExternalInitializerTableFacts.names_nodup hempty h

/-- Local lookup on a rendered single-row `node n row` block resolves the
symbol entry in `row` through `address bs` while keeping `bs` abstract. -/
theorem local_node_lookup (bs : List Block) (n : String) (row : List Ref) (a : Symbol) :
    lookup (render bs (node n row)) 0 a=
      (row[Encodable.encode a]?).map (fun r => (address bs r.1+r.2.1,r.2.2)) := by
  simp [lookup,render,node,PNP.SelectedDispatchCandidate.block,List.getElem?_map]

/-- Global lookup at `addr n` for a single-row `node n row ∈ blocks` maps the
symbol's `Ref` entry to its resolved `(address, op)` instruction. -/
theorem node_lookup (n : String) (row : List Ref) (hb : node n row∈blocks) (a : Symbol) :
    lookup program (addr n) a=
      (row[Encodable.encode a]?).map (fun r => (addr r.1+r.2.1,r.2.2)) := by
  have h := named_lookup (node n row) hb 0 a (by change 0<1; decide)
  simpa only [node,PNP.SelectedDispatchCandidate.block,Nat.add_zero] using
    h.trans (local_node_lookup blocks n row a)

/-- The global address `addr n` of any single-row `node n row ∈ blocks` lies
strictly below `program.length`. -/
theorem node_range (n : String) (row : List Ref) (hb : node n row∈blocks) : addr n<program.length := by
  simpa only [node,PNP.SelectedDispatchCandidate.block,Nat.add_zero] using
    named_range (node n row) hb 0 (by change 0<1; decide)

/-- Single-step execution of a `node n row ∈ blocks` given an explicit
target-range witness `ht`, matching symbol transition `hr`, and tape action `ha`. -/
theorem node_step (n target : String) (row : List Ref) (op : Nat)
    (hb : node n row∈blocks) (ht : addr target<program.length)
    {t t' : TapeData} (hr : row[Encodable.encode t.2.1]?=some (ref target op))
    (ha : action op t=some t') :
    step program (addr n,t)=some (addr target,t') := by
  have hl := node_lookup n row hb t.2.1
  rw [hr] at hl
  simp only [Option.map_some,ref,Nat.add_zero] at hl
  simp only [step,hl,Option.bind_some,ht,↓reduceIte,ha,Option.map_some]

/-- Global lookup at an unconditional jump node `go n target op ∈ blocks`
returns `some (addr target, op)` for every tape symbol `a`. -/
theorem jump_lookup (n target : String) (op : Nat) (hb : go n target op∈blocks) (a : Symbol) :
    lookup program (addr n) a=some (addr target,op) := by
  have h := node_lookup n (List.replicate 3 (ref target op)) hb a
  cases a with
  | none => exact h.trans rfl
  | some b => cases b <;> exact h.trans rfl

/-- The global address `addr n` of any unconditional jump node
`go n target op ∈ blocks` lies strictly below `program.length`. -/
theorem jump_range (n target : String) (op : Nat) (hb : go n target op∈blocks) :
    addr n<program.length := node_range n _ hb

/-- Single-step execution of an unconditional jump node `go n target op ∈ blocks`
given `ht : addr target < program.length` and tape action `ha`. -/
theorem jump_step (n target : String) (op : Nat) (hb : go n target op∈blocks)
    (ht : addr target<program.length) {t t' : TapeData} (ha : action op t=some t') :
    step program (addr n,t)=some (addr target,t') := by
  simp only [step,jump_lookup n target op hb t.2.1,Option.bind_some,ht,↓reduceIte,
    ha,Option.map_some]


/-- Lift block membership from `parserBlocks` into the full `blocks` table. -/
theorem parser_mem (b : Block) (hb : b∈parserBlocks) : b∈blocks := by
  simp only [blocks,List.mem_append,hb,true_or]

/-- Lift block membership from `allocationBlocks` into the full `blocks` table. -/
theorem allocation_mem (b : Block) (hb : b∈allocationBlocks) : b∈blocks := by
  simp only [blocks,List.mem_append,hb,or_true,true_or]

/-- Lift block membership from `packetBlocks` into the full `blocks` table. -/
theorem packet_mem (b : Block) (hb : b∈packetBlocks) : b∈blocks := by
  simp only [blocks,List.mem_append,hb,or_true,true_or]

/-- Lift block membership from `placementBlocks` into the full `blocks` table. -/
theorem placement_mem (b : Block) (hb : b∈placementBlocks) : b∈blocks := by
  simp only [blocks,List.mem_append,hb,or_true,true_or]

/-- Lift block membership from `MovingPacketCandidate.leftBlocks "rotate.back"`
into `blocks` via `placementBlocks`. -/
theorem left_mem (b : Block) (hb : b∈PNP.MovingPacketCandidate.leftBlocks "rotate.back") : b∈blocks := by
  apply placement_mem
  simp only [placementBlocks,List.mem_append,hb,or_true,true_or]

/-- Lift block membership from `MovingPacketCandidate.rightBlocks "ready"`
into `blocks` via `placementBlocks`. -/
theorem right_mem (b : Block) (hb : b∈PNP.MovingPacketCandidate.rightBlocks "ready") : b∈blocks := by
  apply placement_mem
  simp only [placementBlocks,List.mem_append,hb,or_true]

/-- Automatically derive `addr target < program.length` for any target
referenced in `row` of `node n row ∈ blocks`, using
`ExternalInitializerTableMetadata.references_valid`. -/
theorem node_target_range (n target : String) (row : List Ref) (op : Nat)
    (hb : node n row∈blocks) (a : Symbol)
    (hr : row[Encodable.encode a]?=some (ref target op)) : addr target<program.length := by
  have hm : ref target op∈row := List.mem_of_getElem? hr
  obtain ⟨b,hb',he,hq⟩ := PNP.ExternalInitializerTableMetadata.references_valid _ hb
    (0,row) (by simp [node,PNP.SelectedDispatchCandidate.block]) (ref target op) hm
  have h := named_range b hb' 0 hq
  simpa only [ref,Nat.add_zero,he] using h

/-- Single-step execution of `node n row ∈ blocks` without manually supplying a
target-range proof (discharged via `node_target_range`). -/
theorem node_step_auto (n target : String) (row : List Ref) (op : Nat)
    (hb : node n row∈blocks) {t t' : TapeData}
    (hr : row[Encodable.encode t.2.1]?=some (ref target op)) (ha : action op t=some t') :
    step program (addr n,t)=some (addr target,t') :=
  node_step n target row op hb (node_target_range n target row op hb t.2.1 hr) hr ha

/-- Single-step execution of an unconditional jump `go n target op ∈ blocks`
with automatic target-range discharge across all three tape symbols. -/
theorem go_step_auto (n target : String) (op : Nat) (hb : go n target op∈blocks)
    {t t' : TapeData} (ha : action op t=some t') :
    step program (addr n,t)=some (addr target,t') := by
  apply node_step_auto n target (List.replicate 3 (ref target op)) op hb _ ha
  rcases t with ⟨l,a,r⟩
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Alias for `go_step_auto`. -/
abbrev jump_step_auto := go_step_auto
/-- Alias for `jump_lookup`. -/
abbrev go_lookup := jump_lookup
/-- Alias for `jump_range`. -/
abbrev go_range := jump_range
/-- Alias for `jump_step`. -/
abbrev go_step := jump_step

end PNP.ExternalInitializerBlocks
