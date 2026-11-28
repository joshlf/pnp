import PNP.BinarySelectedDispatchBlocks
import PNP.DispatchResources
import PNP.DispatchClassifierPorts

/-!
Counted multi-block stages of the literal selected dispatcher
(`PNP.SelectedDispatchCandidate.programWithExits`).

This module composes the low-level block lemmas from `BinarySelectedDispatchBlocks`
and `BinarySelectedDispatchLayout` into four end-to-end physical stages of one
simulated `BinaryMachine` instruction lookup:
1. `outer`: copy the saved program code `e` into the working region and select
   row `q` (`select e q`), branching to `"readSymbol"` or `"clearFail"`.
2. `inner`: step back to the inspected tape symbol `s`, reset the index from `q`
   to `Encodable.encode s`, and select the cell entry `select r a`, branching to
   `"toInstruction"` or `"clearFail"`.
3. `cleanup`: unpair the raw instruction code `j` into `(d, o)`, classify
   `min o 6`, and run two promotions so successor state `d` becomes the new
   index before branching to `cleanupTarget (min o 6)`.
4. `active`: for active opcodes `1 ≤ k ≤ 5`, copy `e` across `d` and verify that
   successor row `d` exists (`select e d ≠ 0`), branching to `"clearResult" ++ k`
   or `"clearFail"`.

The saved program `1^e`, inspected symbol `s`, and exterior frames `l`, `R`
remain explicit physical parts of every invariant.
-/
namespace PNP.BinarySelectedDispatchStages
open PNP.BinaryMachine PNP.ClockedSearch PNP.SelectedDispatchCandidate
open PNP.BinarySelectedDispatchLayout PNP.BinarySelectedDispatchBlocks
open PNP.BinarySubroutineComposition (shiftConfig)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

-- Discharges `addr exits name < (programWithExits exits).length` using the
-- precomputed table-length and block-layout equalities in `DispatchTableFacts`.
macro "dispatch_bound" : tactic => `(tactic|
  (simp only [PNP.DispatchTableFacts.program_length]
   unfold addr
   rw [PNP.DispatchTableFacts.address_layout,PNP.DispatchTableFacts.layout_eq]
   decide))

variable (exits : Fin 8 → Row)

/-- Stage 1 (`outer`): steps off target symbol `s`, copies the saved program `e`
into the working code slot, crosses to the working packet, and selects state row
`q` (`select e q`) in `PNP.DispatchCost.outer e q` steps (requiring `2*e ≤ C`).
Routes to `"clearFail"` if row `q` is absent and `"readSymbol"` otherwise. -/
theorem outer (e q C : Nat) (s : Symbol) (l R : List Symbol) (hC : 2*e≤C) :
    Executes (step (programWithExits exits)) (initial e q C s l R)
      (PNP.DispatchCost.outer e q)
      (work (addr exits (if PNP.SelectedListDecoder.select e q=0 then "clearFail" else "readSymbol"))
        q (PNP.SelectedListDecoder.select e q-1) (C+q) (saved e s l) R) := by
  have he : step (programWithExits exits) (initial e q C s l R)=
      some (atSaved (addr exits "copyInitial") e q 0 (C+q) s l R) := by
    have hl : lookup (programWithExits exits) 0 s=some (addr exits "copyInitial",2) := by
      cases s with
      | none => rfl
      | some b => cases b <;> rfl
    have ht : addr exits "copyInitial"<(programWithExits exits).length := by
      dispatch_bound
    simp only [SelectedDispatchCandidate.initial,step,hl,Option.bind_some,ht,↓reduceIte,atSaved,
      store,List.singleton_append,List.nil_append,List.append_assoc,
      PNP.BinarySelectorDriver.region,List.replicate_zero,Nat.sub_zero,
      Nat.add_sub_cancel_right,action,right]
    congr 4
  have hc := call_run exits "copyInitial" "toOuter" (copyAcross []) 12
    (List.mem_of_getElem? (show (blocks exits)[1]?=some _ from rfl)) (by rfl)
    (by dispatch_bound)
    (PNP.BinarySelectedDispatchLayout.copies e q (C+q) s l R (by omega))
  have hb := cross_right exits "toOuter" "outer"
    (List.mem_of_getElem? (show (blocks exits)[2]?=some _ from rfl))
    (by dispatch_bound) e (s::l)
    (ones q++none::PNP.BinarySelectorDriver.region (C+q-q) e R)
  have hs := select_call exits "outer" "readSymbol" "clearFail"
    (List.mem_of_getElem? (show (blocks exits)[3]?=some _ from rfl))
    (by dispatch_bound) (by dispatch_bound)
    q e (C+q) (saved e s l) R (by omega)
  have h := Executes.next he (executes_trans hc (executes_trans hb hs))
  convert h using 1
  simp only [PNP.DispatchCost.outer]
  omega

private theorem choose_render (bs : List Block) (s : Symbol) :
    lookup (render bs
      (block "chooseReset" [[]] [(0,(List.range 3).map fun a => ("fromSymbol"++toString a,0,2))])) 0 s=
      some (address bs ("fromSymbol"++toString (Encodable.encode s)),2) := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

/-- Stage 2 (`inner`): returns leftward to the inspected symbol `s`, branches on
`a = Encodable.encode s` to reset the index from `q` to `a`, and selects cell `a`
from row code `r` (`select r a`). Requires `3*e + 2 ≤ C` and `r < e` so the
reset and inner selector fit within footprint `C + q`. -/
theorem inner (e q C r : Nat) (s : Symbol) (l R : List Symbol)
    (hC : 3*e+2≤C) (hr : r<e) :
    let a := Encodable.encode s
    Executes (step (programWithExits exits))
      (work (addr exits "readSymbol") q r (C+q) (saved e s l) R)
      (2*e+7+PNP.BinarySelectorIndexReset.cost a q r+PNP.SelectorCost.cost a a r)
      (work (addr exits (if PNP.SelectedListDecoder.select r a=0 then "clearFail" else "toInstruction"))
        a (PNP.SelectedListDecoder.select r a-1) (C+q) (saved e s l) R) := by
  let a := Encodable.encode s
  have ha : a≤2 := by cases s with
    | none => exact Nat.zero_le 2
    | some b => cases b <;> decide
  have ht := to_symbol exits "readSymbol" "chooseReset"
    (List.mem_of_getElem? (show (blocks exits)[4]?=some _ from rfl))
    (by dispatch_bound) e s l
    (ones q++none::PNP.BinarySelectorDriver.region (C+q-q) r R)
  have hfrom : addr exits ("fromSymbol"++toString a)<(programWithExits exits).length := by
    cases s with
    | none => dispatch_bound
    | some b => cases b <;> dispatch_bound
  have hchoose : step (programWithExits exits)
      (addr exits "chooseReset",l,s,none::(ones e++none::
        (ones q++none::PNP.BinarySelectorDriver.region (C+q-q) r R)))=
      some (atSaved (addr exits ("fromSymbol"++toString a)) e q r (C+q) s l R) := by
    have hl : lookup (programWithExits exits) (addr exits "chooseReset") s=
        some (addr exits ("fromSymbol"++toString a),2) := by
      have hh := named_lookup exits
        (block "chooseReset" [[]] [(0,(List.range 3).map fun a => ("fromSymbol"++toString a,0,2))])
        (List.mem_of_getElem? (show (blocks exits)[5]?=some _ from rfl)) 0 s (by decide)
      simp only [block,Nat.add_zero] at hh
      exact hh.trans (choose_render (blocks exits) s)
    simp only [step,hl,Option.bind_some,hfrom,↓reduceIte]
    rfl
  have hcross := cross_right exits ("fromSymbol"++toString a) ("reset"++toString a)
    (List.mem_of_getElem? (show (blocks exits)[6+2*a]?=some _ from by
      cases s with
      | none => rfl
      | some b => cases b <;> rfl))
    (by cases s with
        | none => dispatch_bound
        | some b => cases b <;> dispatch_bound)
    e (s::l) (ones q++none::PNP.BinarySelectorDriver.region (C+q-q) r R)
  have hreset := call_run exits ("reset"++toString a) "inner"
    (PNP.BinarySelectorIndexReset.programWithExit a []) 38
    (List.mem_of_getElem? (show (blocks exits)[7+2*a]?=some _ from by
      cases s with
      | none => rfl
      | some b => cases b <;> rfl))
    (by rfl) (by dispatch_bound)
    (PNP.BinarySelectedDispatchLayout.resets a q r (C+q) (saved e s l) R ha
      (by omega) (by omega) (by omega))
  have hs := select_call exits "inner" "toInstruction" "clearFail"
    (List.mem_of_getElem? (show (blocks exits)[12]?=some _ from rfl))
    (by dispatch_bound) (by dispatch_bound)
    a r (C+q) (saved e s l) R (by omega)
  have h := executes_trans ht (Executes.next hchoose
    (executes_trans hcross (executes_trans hreset hs)))
  convert h using 1 <;>
    dsimp only [work,saved,atSaved,shiftConfig,Nat.add_zero,a]
  omega

/-- Target block name after opcode classification (`k = min o 6`): `"clearHalt"`
for halt (`0`), `"clearFail"` for invalid opcodes (`≥ 6`), and `"toSaved" ++ k`
for active move/write opcodes (`1..5`). -/
def cleanupTarget (k : Nat) : String :=
  if k=0 then "clearHalt" else if k=6 then "clearFail" else "toSaved"++toString k

/-- Starting index in `blocks exits` of the cleanup-block sequence corresponding
to classified opcode `k = min o 6`. -/
def cleanupIndex (k : Nat) : Nat :=
  if k=0 then 17 else if k=6 then 71 else 21+10*(k-1)

private theorem classifies (I j d o M : Nat) (l R : List Symbol) :
    Executes (step (programWithExits exits))
      (atOpcode (addr exits "classify") I j d o M l R)
      (PNP.BinaryOpcodeClassifier.cost o+1)
      (atOpcode (addr exits ("backRaw"++toString (min o 6))) I j d o M l R) := by
  let b := call "classify" (PNP.BinaryOpcodeClassifier.programWithExits (fun _ => []))
    ((List.range 7).map fun k => (15+k,"backRaw"++toString k))
  have hb : b∈blocks exits := List.mem_of_getElem? (show (blocks exits)[16]?=some b from rfl)
  have hempty : PNP.BinaryFinitePortAssembly.EmptyPorts b := by
    intro change hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    have hk' := List.mem_range.mp hk
    interval_cases k <;> rfl
  have hc := runs exits b hb hempty
    (PNP.BinaryOpcodeClassifier.classifies (fun _ => []) o
      (ones d++none::(ones j++none::(ones I++none::l)))
      (blanks (M-I-j-d-o)++R))
  have hk : min o 6≤6 := Nat.min_le_right _ _
  have hl := PNP.DispatchClassifierPorts.lookup_port exits (min o 6) hk
  have ht : addr exits ("backRaw"++toString (min o 6))<(programWithExits exits).length := by
    generalize min o 6=k at *
    interval_cases k <;> dispatch_bound
  have hj := jump exits _ _ (ones d++none::(ones j++none::(ones I++none::l)))
    (ones o++none::(blanks (M-I-j-d-o)++R)) hl ht
  dsimp only [shiftConfig,b,call,block,PNP.BinaryOpcodeClassifier.field,
    PNP.BinaryOpcodeClassifier.enter,PNP.BinaryOpcodeClassifier.exit,
    PNP.BinaryOpcodeClassifier.classification,Nat.add_zero] at hc
  rw [Nat.add_comm (min o 6) 15] at hc
  exact executes_trans hc (Executes.next hj (Executes.refl _))


/-- Stage 3 (`cleanup`): unpairs raw instruction `j` into `(d, o)`, classifies
`min o 6`, promotes `d` over `(j, o)` (`promotes_raw`), and promotes `d` over
old index `I` (`promotes_index`) so the working packet holds `(d, 0)` at
`cleanupTarget (min o 6)`. Requires `I ≤ M` and `2*j + 1 ≤ M - I`. -/
theorem cleanup (I j M : Nat) (l R : List Symbol) (hI : I≤M) (hC : 2*j+1≤M-I) :
    let d := (Nat.unpair j).1
    let o := (Nat.unpair j).2
    Executes (step (programWithExits exits))
      (work (addr exits "toInstruction") I j M l R)
      (PNP.BinaryUnaryUnpair.cost j+PNP.BinaryOpcodeClassifier.cost o+
        PNP.PromotionSelectorCandidate.headCost j d o+
        PNP.PromotionSelectorCandidate.headCost I d 0+2*(I+j+d)+14)
      (work (addr exits (cleanupTarget (min o 6))) d 0 M l R) := by
  let d := (Nat.unpair j).1
  let o := (Nat.unpair j).2
  let k := min o 6
  have hk : k≤6 := Nat.min_le_right _ _
  have hsum : d+o≤j := PNP.SelectorCost.unpair_sum_le j
  have h₁ := cross_right exits "toInstruction" "splitInstruction"
    (List.mem_of_getElem? (show (blocks exits)[13]?=some _ from rfl))
    (by dispatch_bound) I l (PNP.BinarySelectorDriver.region (M-I) j R)
  have h₂ := call_run exits "splitInstruction" "toOpcode" PNP.PromotionSelectorCandidate.unpairBlock 8
    (List.mem_of_getElem? (show (blocks exits)[14]?=some _ from rfl)) (by rfl)
    (by dispatch_bound) (PNP.BinarySelectedDispatchLayout.unpairs I j M l R hC)
  have h₃ := cross_two_right exits "toOpcode" "classify"
    (List.mem_of_getElem? (show (blocks exits)[15]?=some _ from rfl))
    (by dispatch_bound) j d (ones I++none::l)
    (ones o++none::(blanks (M-I-j-d-o)++R))
  have h₄ := classifies exits I j d o M l R
  have h₅ := cross_two_left exits ("backRaw"++toString k) ("promoteRaw"++toString k)
    (List.mem_of_getElem? (show (blocks exits)[cleanupIndex k]?=some _ from by
      interval_cases k <;> rfl))
    (by interval_cases k <;> dispatch_bound)
    d j (ones I++none::l) (ones o++none::(blanks (M-I-j-d-o)++R))
  have h₆ := call_run exits ("promoteRaw"++toString k) ("backIndex"++toString k)
    (PNP.PromotionSelectorCandidate.headPromotion []) 18
    (List.mem_of_getElem? (show (blocks exits)[cleanupIndex k+1]?=some _ from by
      interval_cases k <;> rfl)) (by rfl)
    (by interval_cases k <;> dispatch_bound)
    (PNP.BinarySelectedDispatchLayout.promotes_raw I j d o M l R (by omega))
  have h₇ := cross_left exits ("backIndex"++toString k) ("promoteIndex"++toString k)
    (List.mem_of_getElem? (show (blocks exits)[cleanupIndex k+2]?=some _ from by
      interval_cases k <;> rfl))
    (by interval_cases k <;> dispatch_bound)
    I l (PNP.BinarySelectorDriver.region (M-I) d R)
  have h₈ := call_run exits ("promoteIndex"++toString k) (cleanupTarget k)
    (PNP.PromotionSelectorCandidate.headPromotion []) 18
    (List.mem_of_getElem? (show (blocks exits)[cleanupIndex k+3]?=some _ from by
      interval_cases k <;> rfl)) (by rfl)
    (by interval_cases k <;> dispatch_bound)
    (PNP.BinarySelectedDispatchLayout.promotes_index I d M l R (by omega))
  dsimp only [work,atCode,splitCode,atOpcode,shiftConfig,Nat.add_zero,
    PNP.BinarySelectorDecodeBlocks.codeState,PNP.BinarySelectorDecodeBlocks.triple,
    PNP.BinaryOpcodeClassifier.field,d,o,k] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have h := executes_trans h₁ (executes_trans h₂ (executes_trans h₃ (executes_trans h₄
    (executes_trans h₅ (executes_trans h₆ (executes_trans h₇ h₈))))))
  convert h using 1 <;> first | omega | rfl

/-- Stage 4 (`active`): for an active move/write opcode `1 ≤ k ≤ 5`, copies the
saved program `e` across successor index `d` and runs outer selection `select e d`
to check whether state `d` exists in `e` (even if its row is empty). Routes to
`"clearResult" ++ k` on presence and `"clearFail"` on absence (requiring `d ≤ M`
and `2*e ≤ M - d`). -/
theorem active (k e d M : Nat) (s : Symbol) (l R : List Symbol)
    (hk : 1≤k ∧ k≤5) (hd : d≤M) (hC : 2*e≤M-d) :
    Executes (step (programWithExits exits))
      (work (addr exits ("toSaved"++toString k)) d 0 M (saved e s l) R)
      (2*e+6+copyCost e d+PNP.SelectorCost.cost d d e)
      (work (addr exits (if PNP.SelectedListDecoder.select e d=0 then "clearFail"
        else "clearResult"++toString k)) d (PNP.SelectedListDecoder.select e d-1)
        M (saved e s l) R) := by
  obtain ⟨hk₁,hk₂⟩ := hk
  have h₁ := cross_left exits ("toSaved"++toString k) ("copySuccessor"++toString k)
    (List.mem_of_getElem? (show (blocks exits)[cleanupIndex k+4]?=some _ from by
      interval_cases k <;> rfl))
    (by interval_cases k <;> dispatch_bound)
    e (s::l) (ones d++none::PNP.BinarySelectorDriver.region (M-d) 0 R)
  have h₂ := call_run exits ("copySuccessor"++toString k) ("toSuccessor"++toString k)
    (copyAcross []) 12
    (List.mem_of_getElem? (show (blocks exits)[cleanupIndex k+5]?=some _ from by
      interval_cases k <;> rfl)) (by rfl)
    (by interval_cases k <;> dispatch_bound)
    (PNP.BinarySelectedDispatchLayout.copies e d M s l R (by omega))
  have h₃ := cross_right exits ("toSuccessor"++toString k) ("successor"++toString k)
    (List.mem_of_getElem? (show (blocks exits)[cleanupIndex k+6]?=some _ from by
      interval_cases k <;> rfl))
    (by interval_cases k <;> dispatch_bound)
    e (s::l) (ones d++none::PNP.BinarySelectorDriver.region (M-d) e R)
  have h₄ := select_call exits ("successor"++toString k) ("clearResult"++toString k) "clearFail"
    (List.mem_of_getElem? (show (blocks exits)[cleanupIndex k+7]?=some _ from by
      interval_cases k <;> rfl))
    (by interval_cases k <;> dispatch_bound) (by dispatch_bound)
    d e M (saved e s l) R hC
  dsimp only [work,saved,atSaved,shiftConfig,Nat.add_zero] at h₁ h₂ h₃ h₄
  have h := executes_trans h₁ (executes_trans h₂ (executes_trans h₃ h₄))
  convert h using 1 <;> first | omega | rfl

end PNP.BinarySelectedDispatchStages
