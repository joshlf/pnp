import PNP.BinaryFinitePortAssembly
import Mathlib.Tactic.FinCases

/-!
Kernel-checked finite construction facts for the named dispatcher assembly.

Block names resolve solely while laying out this constant 88-block, 2610-row
table. These structural facts establish exact block counts, row offsets, name
uniqueness, and exit addresses; they do not supply the empty-port hypothesis
needed for library-call transport on bridge blocks.
-/
namespace PNP.DispatchTableFacts
open PNP.BinaryMachine PNP.SelectedDispatchCandidate PNP.BinaryFinitePortAssembly
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The dispatcher assembly consists of exactly 88 named blocks for any exit rows. -/
@[simp] theorem block_count (exits : Fin 8 → Row) : (blocks exits).length=88 := by rfl

/-- The sum of all source block lengths in `blocks exits` is exactly 2610 rows. -/
@[simp] theorem source_rows (exits : Fin 8 → Row) : offset (blocks exits)=2610 := by
  simp [offset,blocks,cleanupPath,List.range_succ,call,block,cross,crossTwo,toSymbol,
    copyAcross,PNP.PromotionSelectorCandidate.headPromotion,PNP.PromotionSelectorCandidate.unpairBlock,
    PNP.BinaryUnaryClear.First.programWithExit,PNP.BinaryUnaryClear.Second.programWithExit]

/-- The rendered dispatcher program has exactly 2610 rows, matching `source_rows`. -/
@[simp] theorem program_length (exits : Fin 8 → Row) : (programWithExits exits).length=2610 := by
  change ((blocks exits).flatMap (render (blocks exits))).length=_
  rw [rendered_length,source_rows]

/-- All 88 construction-time block names in `blocks exits` are pairwise distinct. -/
theorem names_nodup (exits : Fin 8 → Row) : ((blocks exits).map Block.name).Nodup := by
  change ((blocks (fun _ => [])).map Block.name).Nodup
  decide

/-- Compact checked table of `(blockName, rowCount)` pairs for all 88 blocks in
the dispatcher, used to compute block addresses without unfolding block bodies. -/
def layout : List (String × Nat) :=
  [("enter",1),
   ("copyInitial",13),
   ("toOuter",2),
   ("outer",265),
   ("readSymbol",2),
   ("chooseReset",1),
   ("fromSymbol0",2),
   ("reset0",39),
   ("fromSymbol1",2),
   ("reset1",39),
   ("fromSymbol2",2),
   ("reset2",39),
   ("inner",265),
   ("toInstruction",2),
   ("splitInstruction",101),
   ("toOpcode",3),
   ("classify",22),
   ("backRaw0",3),
   ("promoteRaw0",19),
   ("backIndex0",2),
   ("promoteIndex0",19),
   ("backRaw1",3),
   ("promoteRaw1",19),
   ("backIndex1",2),
   ("promoteIndex1",19),
   ("toSaved1",2),
   ("copySuccessor1",13),
   ("toSuccessor1",2),
   ("successor1",265),
   ("clearResult1",8),
   ("returnAct1",2),
   ("backRaw2",3),
   ("promoteRaw2",19),
   ("backIndex2",2),
   ("promoteIndex2",19),
   ("toSaved2",2),
   ("copySuccessor2",13),
   ("toSuccessor2",2),
   ("successor2",265),
   ("clearResult2",8),
   ("returnAct2",2),
   ("backRaw3",3),
   ("promoteRaw3",19),
   ("backIndex3",2),
   ("promoteIndex3",19),
   ("toSaved3",2),
   ("copySuccessor3",13),
   ("toSuccessor3",2),
   ("successor3",265),
   ("clearResult3",8),
   ("returnAct3",2),
   ("backRaw4",3),
   ("promoteRaw4",19),
   ("backIndex4",2),
   ("promoteIndex4",19),
   ("toSaved4",2),
   ("copySuccessor4",13),
   ("toSuccessor4",2),
   ("successor4",265),
   ("clearResult4",8),
   ("returnAct4",2),
   ("backRaw5",3),
   ("promoteRaw5",19),
   ("backIndex5",2),
   ("promoteIndex5",19),
   ("toSaved5",2),
   ("copySuccessor5",13),
   ("toSuccessor5",2),
   ("successor5",265),
   ("clearResult5",8),
   ("returnAct5",2),
   ("backRaw6",3),
   ("promoteRaw6",19),
   ("backIndex6",2),
   ("promoteIndex6",19),
   ("clearFail",18),
   ("returnFail",2),
   ("clearHalt",18),
   ("returnHalt",2),
   ("haltRead",1),
   ("fail",1),
   ("false",1),
   ("true",1),
   ("act1",1),
   ("act2",1),
   ("act3",1),
   ("act4",1),
   ("act5",1)]

/-- Every `blocks exits` assembly has the exact `(name, body.length)` profile
recorded in `layout`, independent of `exits`. -/
theorem layout_eq (exits : Fin 8 → Row) :
    (blocks exits).map (fun b => (b.name,b.body.length))=layout := by
  simp [layout,blocks,cleanupPath,List.range_succ,call,block,cross,crossTwo,toSymbol,
    copyAcross,PNP.PromotionSelectorCandidate.headPromotion,PNP.PromotionSelectorCandidate.unpairBlock,
    PNP.BinaryUnaryClear.First.programWithExit,PNP.BinaryUnaryClear.Second.programWithExit,
    List.ofFn_succ,exitName]
  repeat' apply And.intro
  all_goals decide

/-- Express `address bs name` purely in terms of the `(name, body.length)` list,
so address proofs can rewrite by `layout_eq` without expanding block bodies. -/
theorem address_layout (bs : List Block) (name : String) :
    address bs name=
      ((((bs.map fun b => (b.name,b.body.length)).takeWhile fun b => b.1 != name).map Prod.snd).sum) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b.name=name
    · simp [address,h]
    · simpa [address,h] using congrArg (b.body.length+·) ih

/-- The eight public exit rows occupy the last eight row indices `2602 .. 2609`. -/
theorem exit_addresses (exits : Fin 8 → Row) (i : Fin 8) :
    address (blocks exits) (exitName i.val)=2602+i.val := by
  rw [address_layout,layout_eq]
  fin_cases i <;> decide

end PNP.DispatchTableFacts
