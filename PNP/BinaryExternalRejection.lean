import PNP.BinaryExternalParserLoop
import PNP.BinaryTapeCongruence

/-!
# Parser Rejection Infrastructure and Local Rejection Lemmas (`PNP.BinaryExternalRejection`)

This module defines the `Rejected c t` predicate for
`ExternalInitializerCandidate.program` (halting at `addr "rejectHalt"` with
`some false` under the head in `t` steps) and proves:

- The shared `"reject"` → `"rejectHalt"` 2-step landing gadget (`at_reject`)
  and composition/congruence combinators (`prepend`, `congr`).
- Local rejection traces for mid-parse errors: hitting blank while expecting a
  payload bit (`missing_bit`), hitting blank before the exponent terminator
  (`missing_suffix`), and encountering a non-blank bit after the exponent
  terminator (`trailing_suffix`).
-/
namespace PNP.BinaryExternalRejection
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate
open PNP.ExternalInitializerBlocks PNP.BinaryExternalHelpers PNP.BinaryMovingPacketFuelCore
open PNP.BinaryExternalParserLoop
open PNP.SelectedDispatchCandidate (Block Ref block address render)
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Configuration `c` is rejected in `t` steps: `program` reaches a halting
configuration `d` at state `addr "rejectHalt"` with `some false` under the head. -/
 def Rejected (c : Config) (t : Nat) : Prop := ∃ d,
  Executes (step program) c t d ∧ d.1=addr "rejectHalt" ∧
    d.2.2.1=some false ∧ step program d=none

/-- The `"reject"` write-`false` node is installed in `blocks`. -/
 theorem rejects_mem : go "reject" "rejectHalt" 4∈blocks := by
  unfold blocks
  apply List.mem_append_right
  simp

/-- The `"rejectHalt"` explicit halt block is installed in `blocks`. -/
 theorem halt_mem : block "rejectHalt" [[(0,0),(0,0),(0,0)]]∈blocks := by
  unfold blocks
  apply List.mem_append_right
  simp
 private theorem halt_local (bs : List Block) :
    lookup (render bs (block "rejectHalt" [[(0,0),(0,0),(0,0)]])) 0 (some false)=
      some (address bs "rejectHalt",0) := rfl

/-- Looking up `some false` at `"rejectHalt"` returns explicit halt opcode `0`. -/
 theorem halt_lookup : lookup program (addr "rejectHalt") (some false)=some (addr "rejectHalt",0) := by
  have h := named_lookup _ halt_mem 0 (some false) (by decide)
  simpa only [block,Nat.add_zero] using h.trans (halt_local blocks)

/-- Any configuration at `"rejectHalt"` with `some false` under the head halts
immediately (`step = none`). -/
 theorem halt (L R : List Symbol) : step program (addr "rejectHalt",L,some false,R)=none := by
  simp [step,halt_lookup,action]

/-- Any configuration whose instruction jumps to `"reject"` with write-blank
(`3`) is rejected in 2 steps (jump to `"reject"`, write `false` and enter
`"rejectHalt"`). -/
 theorem at_reject (q : Nat) (L R : List Symbol) (s : Symbol)
    (hr : lookup program q s=some (addr "reject",3)) : Rejected (q,L,s,R) 2 := by
  have h₁ : step program (q,L,s,R)=some (addr "reject",L,none,R) :=
    step_instruction program q (addr "reject") 3 _ _ hr (go_range _ _ _ rejects_mem) rfl
  have h₂ : step program (addr "reject",L,none,R)=some (addr "rejectHalt",L,some false,R) :=
    go_step_auto _ _ _ rejects_mem rfl
  exact ⟨_,Executes.next h₁ (Executes.next h₂ (Executes.refl _)),rfl,rfl,halt L R⟩

/-- Prepends a `t`-step prefix `c →* d` onto a `u`-step rejection from `d`. -/
 theorem prepend {c d : Config} {t u : Nat} (h : Executes (step program) c t d)
    (hr : Rejected d u) : Rejected c (t+u) := by
  obtain ⟨z,hz,hq,hh,hs⟩ := hr
  exact ⟨z,executes_trans h hz,hq,hh,hs⟩

/-- Transfers `Rejected` across tape-congruent configurations
(`toConfig c = toConfig d`). -/
 theorem congr {c d : Config} {t : Nat} (h : Rejected c t) (he : toConfig c=toConfig d) :
    Rejected d t := by
  obtain ⟨z,hz,hq,hh,hs⟩ := h
  obtain ⟨w,hw,he'⟩ := PNP.BinaryTapeCongruence.executes program hz he
  refine ⟨w,hw,?_,?_,(PNP.BinaryTapeCongruence.step_none program he').mp hs⟩
  · exact (PNP.BinaryTapeCongruence.label_eq he').symm.trans hq
  · exact (PNP.BinaryTapeCongruence.head_eq he').symm.trans hh

/-- Rejects in `2j + k + 6` steps when the length loop still expects a payload
bit (`k + 1` remaining) but hits blank `none`. -/
 theorem missing_bit (j k : Nat) (x : Word) (L R : List Symbol) (hx : x.length=j) :
    Rejected (loop j (k+1) x (none::R) L) (2*j+k+6) := by
  have h := read_next j k x (none::R) L hx
  have hm := mem_at 23 (row "length.read" reject (ref "length.put0" 1) (ref "length.put1" 1)) rfl
  have hr := at_reject (addr "length.read")
    (none::((x.map some).reverse++none::((marked (j+1) k).map some).reverse++none::L)) R none
    (node_ref_lookup _ _ _ _ hm _ rfl)
  have hh := prepend h hr
  convert hh using 1

/-- Rejects in `s + 2` steps when `"readS"` reads `1^s` followed directly by
blank `none` instead of the `false` terminator. -/
 theorem missing_suffix (s : Nat) (L R : List Symbol) :
    Rejected (cursor (addr "readS") L (List.replicate s (some true)++none::R)) (s+2) := by
  have hm := mem_at 32 (row "readS" reject (ref "checkEnd" 2) (ref "readS" 2)) rfl
  have hs := scan_right program (addr "readS") (List.replicate s (some true)) L (none::R)
    (node_range _ _ hm) (by intro a ha; have he := (List.mem_replicate.mp ha).2; subst a
                            exact node_ref_lookup _ _ _ _ hm _ rfl)
  simp only [List.reverse_replicate,List.length_replicate] at hs
  exact prepend hs (at_reject _ _ _ _ (node_ref_lookup _ _ _ _ hm _ rfl))

/-- Rejects in `s + 3` steps when `"readS"` reads `1^s 0` followed by a
trailing non-blank bit `some b`. -/
 theorem trailing_suffix (s : Nat) (b : Bool) (L R : List Symbol) :
    Rejected (cursor (addr "readS") L (List.replicate s (some true)++some false::some b::R)) (s+3) := by
  have hm := mem_at 32 (row "readS" reject (ref "checkEnd" 2) (ref "readS" 2)) rfl
  have hc := mem_at 33 (row "checkEnd" (ref "clearTerm" 1) reject reject) rfl
  have hs := scan_right program (addr "readS") (List.replicate s (some true)) L (some false::some b::R)
    (node_range _ _ hm) (by intro a ha; have he := (List.mem_replicate.mp ha).2; subst a
                            exact node_ref_lookup _ _ _ _ hm _ rfl)
  have h₁ : step program (addr "readS",List.replicate s (some true)++L,some false,some b::R)=
      some (addr "checkEnd",some false::(List.replicate s (some true)++L),some b,R) :=
    node_step_auto _ _ _ _ hm rfl rfl
  have hr := at_reject (addr "checkEnd") (some false::(List.replicate s (some true)++L)) R (some b)
    (by cases b <;> exact node_ref_lookup _ _ _ _ hc _ rfl)
  simp only [List.reverse_replicate,List.length_replicate] at hs
  have hh := prepend (executes_trans hs (Executes.next h₁ (Executes.refl _))) hr
  convert hh using 1

end PNP.BinaryExternalRejection
