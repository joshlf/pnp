import PNP.BinaryMovingPacketRotationCore

/-!
# Generic Single-Blank Insertion Gadget (`PNP.BinaryExternalInsertCore`)

This module proves the generic execution lemma `inserts` for shifting a
blank-terminated Boolean word `w` one cell to the right into an explicitly
reserved trailing blank (`w ++ [none, none] ↦ [none] ++ w ++ [none]`). The
gadget scans forward across `w`, copies each cell one position rightward via
4-step backward moves (`copies_right`), and blanks the vacated first cell,
totalling `5 * w.length + 5` physical steps.
-/
namespace PNP.BinaryExternalInsertCore
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryMovingPacketFuelCore
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryCounter (executes_trans)
open PNP.BinaryMovingPacketRotationCore

/-- Generic blank-insertion execution: given states implementing the forward
scan, per-bit 4-step rightward copy (`wr`/`ret`/`skip`/`back`), and final blank
cleanup (`finishR`/`finishL`), shifts `w` right by one cell into the explicitly
reserved second blank in `5 * w.length + 5` steps while preserving frames `L`
and `R`. -/
 theorem inserts (p : Program) (entry scan back finishR finishL out skip : Nat)
    (wr ret : Bool → Nat) (w : Word) (L R : List Symbol)
    (he : lookup p entry none=some (scan,2))
    (hs : ∀ b,lookup p scan (some b)=some (scan,2))
    (hsb : lookup p scan none=some (back,1))
    (hb : ∀ b,lookup p back (some b)=some (wr b,2))
    (hw : ∀ b a,lookup p (wr b) a=some (ret b,Encodable.encode (some b : Symbol)+3))
    (hr : ∀ b,lookup p (ret b) (some b)=some (skip,1))
    (hk : ∀ b,lookup p skip (some b)=some (back,1))
    (hbb : lookup p back none=some (finishR,2))
    (hfr : ∀ a,lookup p finishR a=some (finishL,3))
    (hfl : lookup p finishL none=some (out,1))
    (hqs : scan<p.length) (hqb : back<p.length) (hqf : finishR<p.length)
    (hql : finishL<p.length) (hqo : out<p.length) (hqk : skip<p.length)
    (hqw : ∀ b,wr b<p.length) (hqr : ∀ b,ret b<p.length) :
    Executes (step p) (entry,L,none,w.map some++none::none::R) (5*w.length+5)
      (out,L,none,none::(w.map some++none::R)) := by
  have he' : step p (entry,L,none,w.map some++none::none::R)=
      some (cursor scan (none::L) (w.map some++none::none::R)) :=
    step_instruction p entry scan 2 _ _ he hqs rfl
  have hs' := scan_right p scan (w.map some) (none::L) (none::none::R) hqs (by
    intro a ha; obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha; exact hs b)
  have hb' : step p (scan,(w.map some).reverse++none::L,none,none::R)=
      some (reverseCursor back ((w.map some).reverse++none::L) (none::none::R)) :=
    step_instruction p scan back 1 _ _ hsb hqb rfl
  obtain ⟨g,hc⟩ := copies_right p back (w.map some).reverse L (none::R) none none (by
    intro a ha l r gap
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    simpa only [List.tail_cons] using copy_right p back (wr b) (ret b) skip back
      l (gap::r) (some b) (hb b) (hw b) (hr b) (hk b)
      (hqw b) (hqr b) hqk hqb)
  simp only [List.reverse_reverse,List.length_reverse,List.length_map] at hc
  have hf : step p (back,L,none,g::(w.map some++none::R))=
      some (finishR,none::L,g,w.map some++none::R) :=
    step_instruction p back finishR 2 _ _ hbb hqf rfl
  have hl : step p (finishR,none::L,g,w.map some++none::R)=
      some (finishL,none::L,none,w.map some++none::R) :=
    step_instruction p finishR finishL 3 _ _ (hfr g) hql rfl
  have ho : step p (finishL,none::L,none,w.map some++none::R)=
      some (out,L,none,none::(w.map some++none::R)) :=
    step_instruction p finishL out 1 _ _ hfl hqo rfl
  have h := Executes.next he' (executes_trans hs' (Executes.next hb'
    (executes_trans hc (Executes.next hf (Executes.next hl (Executes.next ho (Executes.refl _)))))))
  simp only [List.length_map] at h
  convert h using 1
  omega

end PNP.BinaryExternalInsertCore
