import PNP.BinaryExternalParserPrefix
import PNP.BinaryTapeCongruence

/-!
# Valid Input Parsing into Four Initializer Fields (`PNP.BinaryExternalParser`)

This module completes the valid-input parser verification for
`ExternalInitializerCandidate.program`:

- `finish` scans the trailing unary exponent `1^s 0`, verifies that blank
  follows the terminator, clears the terminator to blank, and returns across
  all four fields to `"parsed"` (`parsed e x s L (none :: R)`).
- `raw_valid` composes `BinaryExternalParserPrefix.prepare_prefix`,
  `BinaryExternalParserLoop.consume`, and `finish` in exact cost
  `parserCost e x.length s = 3n^2 + 21n + 2e + 7s + 29`.
- `valid` lifts `raw_valid` through `BinaryTapeCongruence` to the exact initial
  tape of `BoundedAcceptance.encode e x s` without requiring pre-padded right
  blanks in the statement.
-/
namespace PNP.BinaryExternalParser
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate
open PNP.ExternalInitializerBlocks PNP.BinaryExternalHelpers PNP.BinaryMovingPacketFuelCore
open PNP.BinaryExternalParserLoop PNP.BinaryExternalCrossCore
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Parsed configuration at `"parsed"`: head on the left anchor `none`,
followed by the four blank-separated fields `[1^e, 0^|x|, x, 1^s]` and exterior
frames `L, R`. -/
 def parsed (e : Nat) (x : Word) (s : Nat) (L R : List Symbol) : Config :=
  (addr "parsed",L,none,List.replicate e (some true)++none::
    (List.replicate x.length (some false)++none::(x.map some++none::
      (List.replicate s (some true)++none::R))))

/-- Exact physical transition count of parsing a valid `BoundedAcceptance.encode
e x s` input (`n = x.length`): `3n^2 + 21n + 2e + 7s + 29`. -/
 def parserCost (e n s : Nat) : Nat := 3*n*n+21*n+2*e+7*s+29

/-- Suffix-validation and return phase: from the exhausted length loop, reads
`1^s 0`, checks end-of-input blank, clears the `0` terminator, and crosses all
four fields back to `parsed e x s L (none :: R)` in `e + 4 * x.length + 2s + 10`
steps. -/
 theorem finish (e : Nat) (x : Word) (s : Nat) (L R : List Symbol) :
    Executes (step program)
      (loop x.length 0 x (List.replicate s (some true)++some false::none::R)
        (List.replicate e (some true)++none::L))
      (e+4*x.length+2*s+10) (parsed e x s L (none::R)) := by
  have hs := mem_at 32 (row "readS" reject (ref "checkEnd" 2) (ref "readS" 2)) rfl
  have hc := mem_at 33 (row "checkEnd" (ref "clearTerm" 1) reject reject) rfl
  have ht := mem_at 34 (go "clearTerm" "parsedReturn" 3) rfl
  let before := none::((x.map some).reverse++none::(List.replicate x.length (some false)++none::
    (List.replicate e (some true)++none::L)))
  have h₀ := to_suffix x.length x (List.replicate s (some true)++some false::none::R)
    (List.replicate e (some true)++none::L) rfl
  have h₁ := scan_right program (addr "readS") (List.replicate s (some true)) before
    (some false::none::R) (node_range _ _ hs) (by
      intro a ha; have he := (List.mem_replicate.mp ha).2; subst a
      exact node_ref_lookup _ _ _ _ hs _ rfl)
  have h₂ : step program (addr "readS",List.replicate s (some true)++before,some false,none::R)=
      some (addr "checkEnd",some false::(List.replicate s (some true)++before),none,R) :=
    node_step_auto _ _ _ _ hs rfl rfl
  have h₃ : step program (addr "checkEnd",some false::(List.replicate s (some true)++before),none,R)=
      some (addr "clearTerm",List.replicate s (some true)++before,some false,none::R) :=
    node_step_auto _ _ _ _ hc rfl rfl
  have h₄ : step program (addr "clearTerm",List.replicate s (some true)++before,some false,none::R)=
      some (addr "parsedReturn",List.replicate s (some true)++before,none,none::R) :=
    go_step_auto _ _ _ ht rfl
  have h₅ := cross_left "parsedReturn" "parsed"
    [List.replicate s true,x.reverse,List.replicate x.length false,List.replicate e true]
    L (none::R) (by simp) (by
      intro b hb; simp only [List.length_cons,List.length_nil] at hb; apply parser_mem; simp only [parserBlocks,List.mem_append,hb,or_true])
  simp only [List.reverse_replicate,List.length_replicate] at h₁
  simp only [fieldChain,passed,total,List.flatMap_cons,List.flatMap_nil,List.map_replicate,
    List.reverse_replicate,List.foldl_cons,List.foldl_nil,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.length_replicate,
    List.append_nil,List.cons_append,List.nil_append,Nat.add_zero,List.append_assoc,List.map_reverse,
    List.reverse_reverse,List.length_reverse] at h₅
  dsimp only [before] at h₁ h₂ h₃ h₄
  have h := executes_trans h₀ (executes_trans h₁ (Executes.next h₂ (Executes.next h₃
    (Executes.next h₄ h₅))))
  convert h using 1
  · omega
  · rfl

/-- Full valid-input parsing on the explicitly padded `raw` tape with arbitrary
frames `L, R`, taking exact cost `parserCost e x.length s`. -/
 theorem raw_valid (e : Nat) (x : Word) (s : Nat) (L R : List Symbol) :
    Executes (step program) (PNP.BinaryExternalParserPrefix.raw e x.length
      (x++PNP.OracleCircuit.unary s) L R) (parserCost e x.length s)
      (parsed e x s L (none::R)) := by
  have hp := PNP.BinaryExternalParserPrefix.prepare_prefix e x.length (x++PNP.OracleCircuit.unary s) L R
  have hc := consume 0 0 [] x
    (List.replicate s (some true)++some false::none::R)
    (List.replicate e (some true)++none::L) rfl
  have hf := finish e x s L R
  simp only [List.map_append,PNP.OracleCircuit.unary,List.map_replicate,List.map_cons,
    List.map_nil,List.append_assoc,List.cons_append,List.nil_append,
    Nat.zero_add] at hp hc
  have h := executes_trans hp (executes_trans hc hf)
  convert h using 1 <;> simp [parserCost,consumeCost,PNP.OracleCircuit.unary]
  ring

/-- Top-level valid-input parser theorem from `initial (BoundedAcceptance.encode
e x s)`: reaches a configuration tape-congruent (`toConfig`) to `parsed e x s [] []`
in exact cost `parserCost e x.length s`. -/
 theorem valid (e : Nat) (x : Word) (s : Nat) :
    ∃ c, Executes (step program) (initial (PNP.BoundedAcceptance.encode e x s))
      (parserCost e x.length s) c ∧ toConfig c=toConfig (parsed e x s [] []) := by
  have h := raw_valid e x s [] []
  have hi : toConfig (PNP.BinaryExternalParserPrefix.raw e x.length
      (x++PNP.OracleCircuit.unary s) [] [])=
      toConfig (initial (PNP.BoundedAcceptance.encode e x s)) := by
    simpa [PNP.BinaryExternalParserPrefix.raw,PNP.BoundedAcceptance.encode,PNP.OracleCircuit.unary,
      initial,List.map_replicate,List.append_assoc] using
      PNP.BinaryTapeCongruence.padding 0 []
        (List.replicate e (some true)++some false::(List.replicate x.length (some true)++some false::
          ((x++PNP.OracleCircuit.unary s).map some))) (some false) 0 2
  obtain ⟨c,hc,he⟩ := PNP.BinaryTapeCongruence.executes program h hi
  refine ⟨c,hc,he.symm.trans ?_⟩
  have hp := PNP.BinaryTapeCongruence.padding (addr "parsed") []
    (List.replicate e (some true)++none::(List.replicate x.length (some false)++none::
      (x.map some++none::(List.replicate s (some true)++[none])))) none 0 1
  change toConfig (parsed e x s [] [none])=toConfig (parsed e x s [] [])
  have heq : ((List.replicate e (some true)++none::(List.replicate x.length (some false)++none::
      (x.map some++none::(List.replicate s (some true)++[none])))) ++ [none]) =
      List.replicate e (some true)++none::(List.replicate x.length (some false)++none::
      (x.map some++none::(List.replicate s (some true)++[none,none]))) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  simp only [List.replicate_zero,List.replicate_succ,List.append_nil,heq] at hp
  exact hp

end PNP.BinaryExternalParser
