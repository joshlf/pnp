import PNP.BinaryExternalPlacementLoop
import PNP.BinaryExternalRotationRight
import PNP.BinaryExternalWipe
import PNP.MovingPacketActions

/-!
# Packet Placement, Scratch Erasure, and Ready Positioning (`PNP.BinaryExternalPlacement`)

This module verifies the complete placement phase of
`ExternalInitializerCandidate.program`, from `"packet.done"` (immediately after
the moving packet is assembled to the right of `x`) to `"ready"` (with the head
resting on the first symbol of `x`, the packet sitting immediately to its
right, and all parser scratch erased to `e + |x| + 3` blanks on the left):

- `finish` wipes the parser scratch fields (`e` and `n`) to blank via
  `BinaryExternalWipe.wipe` and performs one final rightward packet rotation so
  the head lands on `R.head?.getD none`.
- `places` composes the initial return across `x` and `0^|x|`, the full
  rotation loop (`BinaryExternalPlacementLoop.rotates`), and `finish`.
- `initialized` specializes `places` to the concrete dispatcher payload
  `MovingPacketCandidate.payload e 0 (4 * e + 2) (fuel s)`, reaching
  `prepared (addr "ready") e x s` in exact cost `cost e x.length s`.
-/
namespace PNP.BinaryExternalPlacement
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.ExternalInitializerCandidate PNP.ExternalInitializerBlocks
open PNP.SelectedDispatchCandidate (Block)
open PNP.BinaryUnaryRecord (cursor right_replicate)
open PNP.BinaryMovingPacketFuelCore (packet)
open PNP.BinaryExternalPlacementLoop (waiting)
open PNP.BinaryExternalCrossCore (fieldChain passed total)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private theorem member (i : Nat) (b : Block) (h : placementBlocks[i]?=some b) : b∈blocks :=
  placement_mem b (List.mem_of_getElem? h)

/-- Post-rotation cleanup: once all `n` input bits sit behind `packet D fuel`,
scans past the marked length counter, wipes both parser fields (`e` and `n`) to
blank, and rotates the packet right by one cell so `"ready"` sits on
`R.head?.getD none`. -/
theorem finish (e n : Nat) (D : List Symbol) (fuel : Word) (L R : List Symbol)
    (hD : ∀a∈D,a=none ∨ a=some true) :
    Executes (step program)
      (waiting n [] (packet D fuel) (List.replicate e (some true)++none::L) R)
      (3*e+4*n+5*(packet D fuel).length+7)
      (addr "ready",List.replicate (e+n+3) none++L,R.head?.getD none,packet D fuel++R.tail) := by
  have hs := member 4 (row "rotate.scan" (ref "wipe.mark" 4) (ref "rotate.advance" 5)
    (ref "rotate.scan" 2)) rfl
  have h1 := right_replicate program (addr "rotate.scan") (some true) n
    (none::(List.replicate e (some true)++none::L)) (none::(packet D fuel++R))
    (node_range _ _ hs) ((node_lookup _ _ hs _).trans rfl)
  have h2 := node_step_auto _ _ _ 4 hs
    (t:=(List.replicate n (some true)++none::(List.replicate e (some true)++none::L),none,
      packet D fuel++R)) rfl (by rfl)
  have h3 := PNP.BinaryExternalWipe.wipe e n L (packet D fuel++R)
  have h4 := PNP.BinaryExternalRotationRight.packet_move_right D fuel
    (List.replicate (e+n+2) none++L) none R hD
  rw [←PNP.MovingPacketActions.core_packet_eq] at h4
  have h := executes_trans h1 (Executes.next h2 (executes_trans h3 h4))
  convert h using 1
  · simp [waiting]
  · omega
  · simp [List.replicate_succ,show e+n+3=(e+n+2)+1 by omega]

/-- Full placement phase from `"packet.done"` to `"ready"` for an arbitrary
valid packet `packet D fuel` and frames `L, R`. -/
theorem places (e : Nat) (x : Word) (D : List Symbol) (fuel : Word) (L R : List Symbol)
    (hD : ∀a∈D,a=none ∨ a=some true) :
    Executes (step program)
      (addr "packet.done",x.reverse.map some++none::(List.replicate x.length (some false)++
        none::(List.replicate e (some true)++none::L)),none,(packet D fuel).tail++R)
      (3*x.length*x.length+12*x.length+3*e+5*(x.length+1)*(packet D fuel).length+11)
      (addr "ready",List.replicate (e+x.length+3) none++L,
        (x.map some++R).head?.getD none,packet D fuel++(x.map some++R).tail) := by
  have hc := PNP.BinaryExternalHelpers.cross_left "packet.done" "rotate"
    [x.reverse,List.replicate x.length false] (List.replicate e (some true)++none::L)
    ((packet D fuel).tail++R) (by simp) (by
      intro b hb
      change b∈cross "packet.done" 1 "rotate" 2 at hb
      apply placement_mem
      simp only [placementBlocks,List.mem_append,hb,true_or])
  have he := go_step_auto "rotate" "rotate.scan" 2 (member 3 _ rfl)
    (t:=(List.replicate e (some true)++none::L,none,List.replicate x.length (some false)++
      none::(x.map some++packet D fuel++R))) (by rfl)
  have hl := PNP.BinaryExternalPlacementLoop.rotates 0 x.reverse D fuel
    (List.replicate e (some true)++none::L) R hD
  have hf := finish e x.length D fuel L (x.map some++R) hD
  have hc' : Executes (step program)
      (addr "packet.done",x.reverse.map some++none::(List.replicate x.length (some false)++
        none::(List.replicate e (some true)++none::L)),none,(packet D fuel).tail++R)
      (2*x.length+3)
      (addr "rotate",List.replicate e (some true)++none::L,none,
        List.replicate x.length (some false)++none::(x.map some++packet D fuel++R)) := by
    convert hc using 1 <;>
      simp [fieldChain,passed,total,packet,List.map_reverse,List.append_assoc]
    omega
  simp only [waiting,List.length_reverse,List.reverse_reverse,Nat.mul_zero,Nat.zero_mul,
    Nat.zero_add,List.replicate_zero,List.nil_append,List.length_nil,List.reverse_nil,List.map_nil,
    List.append_assoc] at hl
  simp only [waiting,List.length_nil,List.replicate_zero,List.reverse_nil,List.map_nil,
    List.nil_append,List.append_assoc] at hf
  simp only [List.append_assoc] at he hc'
  have h := executes_trans hc' (Executes.next he (executes_trans hl hf))
  convert h using 1
  ring

/-- Exact physical transition count of the initializer's placement phase as a
function of program code `e`, input length `n`, and fuel width parameter `s`. -/
def cost (e n s : Nat) := 3*n*n+25*e*n+5*n*s+77*n+28*e+5*s+76

/-- Specializes `places` to the concrete dispatcher payload
`MovingPacketCandidate.payload e 0 (4 * e + 2) (fuel s)` on empty frames,
reaching `prepared (addr "ready") e x s` in `cost e x.length s` steps. -/
theorem initialized (e : Nat) (x : Word) (s : Nat) :
    Executes (step program)
      (addr "packet.done",x.reverse.map some++none::(List.replicate x.length (some false)++
        none::(List.replicate e (some true)++[none])),none,
        (PNP.MovingPacketCandidate.payload e 0 (4*e+2) (ExternalInitializerCandidate.fuel s)).tail)
      (cost e x.length s) (prepared (addr "ready") e x s) := by
  have h := places e x (PNP.MovingPacketLayout.dataTail e 0 (4*e+2)) (ExternalInitializerCandidate.fuel s)
    [] [] (PNP.MovingPacketLayout.data_valid e 0 (4*e+2))
  rw [PNP.MovingPacketActions.core_packet_eq,←PNP.MovingPacketLayout.payload_packet] at h
  rw [PNP.MovingPacketLayout.payload_length _ _ _ _ (Nat.zero_le _)] at h
  rw [show (ExternalInitializerCandidate.fuel s).length=s+1 by simp [ExternalInitializerCandidate.fuel]] at h
  convert h using 1
  · simp
  · unfold cost
    ring
  · simp [prepared]

end PNP.BinaryExternalPlacement
