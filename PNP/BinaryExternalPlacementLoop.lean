import PNP.BinaryExternalRotationLeft
import PNP.BinaryExternalHelpers

/-! The original length field controls exactly one packet rotation per input bit.
The remaining prefix is parameterized in reverse order for structural induction. -/
namespace PNP.BinaryExternalPlacementLoop
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.ExternalInitializerCandidate PNP.ExternalInitializerBlocks
open PNP.SelectedDispatchCandidate (Block)
open PNP.BinaryUnaryRecord (cursor right_replicate)
open PNP.BinaryMovingPacketFuelCore (packet reverseCursor)
open PNP.BinaryExternalHelpers (bits_right bits_left)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private theorem member (i : Nat) (b : Block) (h : placementBlocks[i]?=some b) : b∈blocks :=
  placement_mem b (List.mem_of_getElem? h)

def waiting (j : Nat) (xs : Word) (K L R : List Symbol) : Config :=
  cursor (addr "rotate.scan") (none::L)
    (List.replicate j (some true)++List.replicate xs.length (some false)++
      none::(xs.reverse.map some++K++R))

def beforeMove (j : Nat) (xs : Word) (b : Bool) (K L R : List Symbol) : Config :=
  (addr "L.enter",xs.map some++none::(List.replicate xs.length (some false)++
    List.replicate (j+1) (some true)++none::L),some b,K++R)

/-- Mark one length bit and reach the final unprocessed input bit. -/
theorem forward (j : Nat) (xs : Word) (b : Bool) (D : List Symbol) (fuel : Word)
    (L R : List Symbol) :
    Executes (step program) (waiting j (b::xs) (packet D fuel) L R)
      (j+2*xs.length+5) (beforeMove j xs b (packet D fuel) L R) := by
  let tail := List.replicate xs.length (some false)++
    none::((xs.reverse++[b]).map some++packet D fuel++R)
  have hs := member 4 (row "rotate.scan" (ref "wipe.mark" 4) (ref "rotate.advance" 5)
    (ref "rotate.scan" 2)) rfl
  have ha := member 5 (go "rotate.advance" "rotate.rest" 2) rfl
  have hr := member 6 (row "rotate.rest" (ref "rotate.x" 2) (ref "rotate.rest" 2) bad) rfl
  have hx := member 7 (bits "rotate.x" 2 "L.enter" 1) rfl
  have h1 := right_replicate program (addr "rotate.scan") (some true) j (none::L)
    (some false::tail) (node_range _ _ hs) ((node_lookup _ _ hs _).trans rfl)
  have h2 := node_step_auto _ _ _ 5 hs
    (t:=(List.replicate j (some true)++none::L,some false,tail)) rfl (by rfl)
  have h3 := go_step_auto _ _ _ ha
    (t:=(List.replicate j (some true)++none::L,some true,tail)) (by rfl)
  have h4 := right_replicate program (addr "rotate.rest") (some false) xs.length
    (some true::(List.replicate j (some true)++none::L))
    (none::((xs.reverse++[b]).map some++packet D fuel++R))
    (node_range _ _ hr) ((node_lookup _ _ hr _).trans rfl)
  have h5 := node_step_auto _ _ _ 2 hr
    (t:=(List.replicate xs.length (some false)++some true::(List.replicate j (some true)++none::L),
      none,(xs.reverse++[b]).map some++packet D fuel++R)) rfl (by rfl)
  have h6 := bits_right "rotate.x" "L.enter" 1 (xs.reverse++[b])
    (none::(List.replicate xs.length (some false)++some true::(List.replicate j (some true)++none::L)))
    (packet D fuel++R) hx
  have h7 := node_step_auto _ _ _ 1 hx
    (t:=(((xs.reverse++[b]).map some).reverse++none::(List.replicate xs.length (some false)++
      some true::(List.replicate j (some true)++none::L)),none,(packet D fuel).tail++R)) rfl (by rfl)
  simp only [tail,List.append_assoc] at h1 h2 h3 h4 h5 h6 h7
  have h := executes_trans h1 (Executes.next h2 (Executes.next h3
    (executes_trans h4 (Executes.next h5 (executes_trans h6 (Executes.next h7 (Executes.refl _)))))))
  simpa [waiting,beforeMove,packet,cursor,write,right,left,List.map_append,
    List.reverse_cons,List.reverse_append,List.map_reverse,List.append_assoc,
    List.replicate_succ,Nat.mul_add,two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- Return left across the remaining prefix and the unchanged-width counter. -/
theorem returning (j : Nat) (xs : Word) (b : Bool) (K L R : List Symbol) :
    Executes (step program)
      (reverseCursor (addr "rotate.back")
        (xs.map some++none::(List.replicate xs.length (some false)++
          List.replicate (j+1) (some true)++none::L)) (K++some b::R))
      (j+2*xs.length+3) (waiting (j+1) xs K L (some b::R)) := by
  have hb := member 8 (bits "rotate.back" 1 "rotate.backN" 1) rfl
  have hn := member 9 (bits "rotate.backN" 1 "rotate.scan" 2) rfl
  let counter := List.replicate xs.length false++List.replicate (j+1) true
  have h1 := bits_left "rotate.back" "rotate.backN" 1 xs
    (none::(counter.map some++none::L)) (K++some b::R) hb
  have h2 := node_step_auto _ _ _ 1 hb
    (t:=(counter.map some++none::L,none,(xs.map some).reverse++K++some b::R)) rfl (by rfl)
  have h3 := bits_left "rotate.backN" "rotate.scan" 2 counter (none::L)
    (none::((xs.map some).reverse++K++some b::R)) hn
  have h4 := node_step_auto _ _ _ 2 hn
    (t:=(L,none,(counter.map some).reverse++none::((xs.map some).reverse++K++some b::R))) rfl (by rfl)
  simp only [List.append_assoc] at h1 h2 h3 h4
  have h := executes_trans h1 (Executes.next h2 (executes_trans h3 (Executes.next h4 (Executes.refl _))))
  simpa [waiting,counter,reverseCursor,cursor,left,right,List.map_append,List.map_replicate,
    List.reverse_append,List.reverse_replicate,List.map_reverse,List.append_assoc,
    Nat.mul_add,two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- One actual iteration rotates only the protected packet across one bit. -/
theorem iteration (j : Nat) (xs : Word) (b : Bool) (D : List Symbol) (fuel : Word)
    (L R : List Symbol) (hD : ∀a∈D,a=none ∨ a=some true) :
    Executes (step program) (waiting j (b::xs) (packet D fuel) L R)
      (2*j+4*xs.length+5*(packet D fuel).length+9)
      (waiting (j+1) xs (packet D fuel) L (some b::R)) := by
  have h1 := forward j xs b D fuel L R
  have h2 := PNP.BinaryExternalRotationLeft.packet_move_left D fuel
    (xs.map some++none::(List.replicate xs.length (some false)++List.replicate (j+1) (some true)++none::L))
    (some b) R hD
  have h3 := returning j xs b (packet D fuel) L R
  have h := executes_trans h1 (executes_trans h2 h3)
  convert h using 1
  omega

/-- Structural recursion on the reversed unprocessed prefix accounts for every
scan and rotation without assuming a high-level moving-block operation. -/
theorem rotates (j : Nat) (xs : Word) (D : List Symbol) (fuel : Word) (L R : List Symbol)
    (hD : ∀a∈D,a=none ∨ a=some true) :
    Executes (step program) (waiting j xs (packet D fuel) L R)
      (2*j*xs.length+3*xs.length*xs.length+6*xs.length+5*xs.length*(packet D fuel).length)
      (waiting (j+xs.length) [] (packet D fuel) L (xs.reverse.map some++R)) := by
  induction xs generalizing j R with
  | nil => simpa [waiting] using (Executes.refl (step := step program) (waiting j [] (packet D fuel) L R))
  | cons b xs ih =>
    have h := executes_trans (iteration j xs b D fuel L R hD) (ih (j+1) (some b::R))
    convert h using 1
    · simp only [List.length_cons]
      ring
    · simp [List.reverse_cons,List.map_append,List.append_assoc,Nat.add_comm,Nat.add_left_comm]

end PNP.BinaryExternalPlacementLoop
