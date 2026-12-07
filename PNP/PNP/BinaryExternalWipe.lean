import PNP.ExternalInitializerBlocks
import PNP.BinaryMovingPacketFuelCore

/-! Physical removal of the parser's two unary counters. Every former nonblank
counter cell is written blank; the final blank padding is only representational. -/
namespace PNP.BinaryExternalWipe
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.ExternalInitializerCandidate PNP.ExternalInitializerBlocks
open PNP.SelectedDispatchCandidate (Block)
open PNP.BinaryUnaryRecord (leftAt cursor)
open PNP.BinaryMovingPacketFuelCore (step_instruction scan_right)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private theorem member (i : Nat) (b : Block) (h : placementBlocks[i]?=some b) : b∈blocks :=
  placement_mem b (List.mem_of_getElem? h)

/-- Two real transitions erase each unary cell while moving left. -/
theorem erase_ones (p : Program) (q back : Nat) (n : Nat) (L R : List Symbol)
    (hread : lookup p q (some true)=some (back,3))
    (hback : lookup p back none=some (q,1)) (hq : q<p.length) (hb : back<p.length) :
    Executes (step p) (leftAt q L (List.replicate n true) R) (2*n)
      (q,L,none,List.replicate n none++R) := by
  induction n generalizing R with
  | zero => exact Executes.refl _
  | succ n ih =>
    have h1 := step_instruction p q back 3
      (List.replicate n (some true)++none::L,some true,R)
      (List.replicate n (some true)++none::L,none,R) hread hb rfl
    have h2 := step_instruction p back q 1
      (List.replicate n (some true)++none::L,none,R)
      (left (List.replicate n (some true)++none::L,none,R)) hback hq rfl
    have he : (q,left (List.replicate n (some true)++none::L,none,R))=
        leftAt q L (List.replicate n true) (none::R) := by
      cases n <;> simp [leftAt,left,List.replicate_succ]
    rw [he] at h2
    have h := Executes.next h1 (Executes.next h2 (ih (none::R)))
    have hr : List.replicate n (none:Symbol)++none::R=List.replicate (n+1) none++R := by
      simp [List.replicate_succ',List.append_assoc]
    rw [hr] at h
    simpa [leftAt,List.replicate_succ,List.map_replicate,Nat.mul_add,Nat.add_assoc] using h

/-- Erase both original counters and restore the marker before the packet. -/
theorem wipe (e n : Nat) (L R : List Symbol) :
    Executes (step program)
      (addr "wipe.mark",List.replicate n (some true)++none::(List.replicate e (some true)++none::L),
        some false,R) (3*e+3*n+5)
      (addr "R.enter",List.replicate (e+n+2) none++L,none,R) := by
  have hm := member 10 (go "wipe.mark" "wipe.N" 1) rfl
  have hn := member 11 (row "wipe.N" (ref "wipe.E" 1) bad (ref "wipe.NL" 3)) rfl
  have hnl := member 12 (go "wipe.NL" "wipe.N" 1) rfl
  have he := member 13 (row "wipe.E" (ref "wipe.return" 2) bad (ref "wipe.EL" 3)) rfl
  have hel := member 14 (go "wipe.EL" "wipe.E" 1) rfl
  have hr := member 15 (row "wipe.return" (ref "wipe.return" 2) (ref "R.enter" 3) bad) rfl
  have hstart := go_step_auto _ _ _ hm
    (t:=(List.replicate n (some true)++none::(List.replicate e (some true)++none::L),some false,R))
    (t':=left (List.replicate n (some true)++none::(List.replicate e (some true)++none::L),some false,R)) rfl
  have hnread : lookup program (addr "wipe.N") (some true)=some (addr "wipe.NL",3) := by
    exact (node_lookup _ _ hn _).trans rfl
  have heread : lookup program (addr "wipe.E") (some true)=some (addr "wipe.EL",3) := by
    exact (node_lookup _ _ he _).trans rfl
  have hnrun := erase_ones program (addr "wipe.N") (addr "wipe.NL") n
    (List.replicate e (some true)++none::L) (some false::R) hnread
    (go_lookup _ _ _ hnl none) (node_range _ _ hn) (go_range _ _ _ hnl)
  have hnend := node_step_auto _ _ _ 1 hn (t:=(List.replicate e (some true)++none::L,none,
    List.replicate n none++some false::R)) rfl (by rfl)
  have herun := erase_ones program (addr "wipe.E") (addr "wipe.EL") e L
    (none::(List.replicate n none++some false::R)) heread
    (go_lookup _ _ _ hel none) (node_range _ _ he) (go_range _ _ _ hel)
  have heend := node_step_auto _ _ _ 2 he
    (t:=(L,none,List.replicate e none++none::(List.replicate n none++some false::R))) rfl (by rfl)
  have hrs := scan_right program (addr "wipe.return") (List.replicate (e+n+1) none)
    (none::L) (some false::R) (node_range _ _ hr) (by
      intro a ha
      simp only [List.mem_replicate] at ha
      obtain ⟨_,rfl⟩ := ha
      exact (node_lookup _ _ hr none).trans rfl)
  have hrend := node_step_auto _ _ _ 3 hr
    (t:=(List.replicate (e+n+1) none++none::L,some false,R)) rfl (by rfl)
  have hstart' : (addr "wipe.N",left
      (List.replicate n (some true)++none::(List.replicate e (some true)++none::L),some false,R))=
      leftAt (addr "wipe.N") (List.replicate e (some true)++none::L)
        (List.replicate n true) (some false::R) := by
    cases n <;> simp [leftAt,left,List.replicate_succ]
  have hnend' : (addr "wipe.E",left (List.replicate e (some true)++none::L,none,
      List.replicate n none++some false::R))=
      leftAt (addr "wipe.E") L (List.replicate e true) (none::(List.replicate n none++some false::R)) := by
    cases e <;> simp [leftAt,left,List.replicate_succ]
  rw [hstart'] at hstart
  change step program _=some (addr "wipe.E",left _) at hnend
  rw [hnend'] at hnend
  have heq : List.replicate e (none:Symbol)++none::(List.replicate n none++some false::R)=
      List.replicate (e+n+1) none++some false::R := by
    rw [show e+n+1=e+1+n by omega,List.replicate_add,List.replicate_succ']
    simp [List.append_assoc]
  rw [heq] at heend herun
  simp only [List.reverse_replicate,List.length_replicate] at hrs
  have h := Executes.next hstart (executes_trans hnrun (Executes.next hnend
    (executes_trans herun (Executes.next heend (executes_trans hrs
      (Executes.next hrend (Executes.refl _)))))))
  convert h using 1
  · omega
  · simp only [write]
    rw [show e+n+2=(e+n+1)+1 by omega,List.replicate_succ']
    simp [List.append_assoc]

end PNP.BinaryExternalWipe
