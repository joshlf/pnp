import PNP.DispatchTableFacts
import Mathlib.Tactic.IntervalCases

/-!
Resolved classifier return ports for the concrete dispatcher, proved against an
abstract block list `bs` so local patch evaluation never expands the entire
2610-row dispatcher table.
-/
namespace PNP.DispatchClassifierPorts
open PNP.BinaryMachine PNP.SelectedDispatchCandidate PNP.BinaryFinitePortAssembly
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The `"classify"` call block embedded in `SelectedDispatchCandidate.blocks`:
wraps `BinaryOpcodeClassifier.programWithExits` and wires its seven exit rows
`15 .. 21` to `"backRaw0" .. "backRaw6"`. -/
def sourceBlock : Block :=
  call "classify" (PNP.BinaryOpcodeClassifier.programWithExits (fun _=>[]))
    ((List.range 7).map fun k => (15+k,"backRaw"++toString k))

/-- Local port resolution on `render bs sourceBlock`: only the seven patch rows
`15 .. 21` are evaluated, keeping all block addresses in `bs` symbolic. -/
theorem rendered_port (bs : List Block) (k : Nat) (hk : k≤6) :
    lookup (render bs sourceBlock) (15+k) none=
      some (address bs ("backRaw"++toString k),3) := by
  interval_cases k <;> rfl

/-- Lifts `rendered_port` to the full assembled dispatcher table
`programWithExits exits`: row `address (blocks exits) "classify" + (15 + k)`
on blank (`none`) jumps to `"backRaw" ++ toString k` with action `3`. -/
theorem lookup_port (exits : Fin 8 → Row) (k : Nat) (hk : k≤6) :
    lookup (programWithExits exits) (address (blocks exits) "classify"+(15+k)) none=
      some (address (blocks exits) ("backRaw"++toString k),3) := by
  have hb : sourceBlock∈blocks exits :=
    List.mem_of_getElem? (show (blocks exits)[16]?=some sourceBlock from rfl)
  have h := lookup_mem_table (blocks exits) sourceBlock hb
    (PNP.DispatchTableFacts.names_nodup exits) (15+k) none (by
      change 15+k<22
      omega)
  exact h.trans (rendered_port (blocks exits) k hk)

end PNP.DispatchClassifierPorts
