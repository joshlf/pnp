import PNP.OracleOneQueryConstruction

/-! The literal one-query program physically prepares its bounded-acceptance
packet, asks exactly once, and returns that answer at the stated exact time. -/
namespace PNP.OracleOneQuery
open PNP.OneQueryCandidate PNP.OneQueryTableFacts
open PNP.OracleTapeMachine PNP.ClockedSearch
open PNP.OracleOneQueryCore PNP.OracleOneQueryStages PNP.OracleOneQueryConstruction
open PNP.BinaryCounter (executes_trans)

/-- The original candidate contract, with no machine-body or runtime premise. -/
theorem intended_query : OneQueryCandidate.IntendedQuery := by
  intro e a b A x
  dsimp only
  have hp := prepares e a b x
  have hf := query_finish e a b A (PNP.BoundedAcceptance.encode e x (a*x.length+b))
    ((x.map some).reverse++[none]) []
  have hc : cost e a b x.length-2+2=cost e a b x.length := by
    unfold cost
    omega
  refine ⟨_,?_,hf.2.1,?_⟩
  · simpa only [hc] using executes_trans (quiet_executes _ A hp) hf.1
  · rw [← hc,transcript_suffix _ A hp 2]
    exact hf.2.2

end PNP.OracleOneQuery
