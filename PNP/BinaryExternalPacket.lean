import PNP.BinaryExternalCalls
import PNP.BinaryMovingPacketFuelCore

/-!
# Moving-Packet Assembly and Fuel Initialization (`PNP.BinaryExternalPacket`)

This module verifies the packet-assembly phase of
`ExternalInitializerCandidate.program` from `"packetMark"` to `"packet.done"`,
converting the allocated unary program `1^e`, unary reservoir `1^(4e+7)`, and
unary exponent `1^s` (plus two trailing blanks) into the exact moving-simulator
payload `MovingPacketCandidate.payload e 0 (4 * e + 2) (fuel s)`:

1. `build_data` (`mark_reserve`, `erase_reserve`) temporarily marks the packet
   delimiter as `false`, converts the nonempty reservoir `1^(h+1)` into `h`
   blank scratch cells followed by the internal `false` fence, and positions
   the head at `"fuel.termStart"`.
2. `fuel_terminator` and `fuel_initialize` append a `false` terminator to `1^s`
   and invoke `BinaryFuelInitialization.programWithExit` to construct the
   little-endian binary fuel word `fuel s = 0^s ++ [1]` representing `2^s`.
3. `finish_packet` writes the final `false` packet fence, returns across the
   fuel and data fields, and restores the leading temporary `false` marker back
   to blank `none` at `"packet.done"` (`constructs_general`, `constructs`,
   `actual_moves`).
-/
namespace PNP.BinaryExternalPacket
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate
open PNP.SelectedDispatchCandidate (Block)
open PNP.ExternalInitializerBlocks
open PNP.BinaryMovingPacketFuelCore (scan_right scan_left reverseCursor)
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Unary run of `n` `some true` symbols. -/
abbrev ones (n : Nat) : List Symbol := List.replicate n (some true)

/-- Unary run of `n` `some false` symbols (reservoir markers). -/
abbrev zeros (n : Nat) : List Symbol := List.replicate n (some false)

/-- Run of `n` blank (`none`) symbols. -/
abbrev blanks (n : Nat) : List Symbol := List.replicate n none

private theorem mem_at (i : Nat) (b : Block) (hi : packetBlocks[i]?=some b) : b∈blocks :=
  packet_mem b (List.mem_of_getElem? hi)

private theorem node_ref_lookup (n target : String) (r : List PNP.SelectedDispatchCandidate.Ref) (op : Nat)
    (hb : node n r∈blocks) (a : Symbol)
    (hr : r[Encodable.encode a]?=some (ref target op)) :
    lookup program (addr n) a=some (addr target,op) := by
  have h := node_lookup n r hb a
  rw [hr] at h
  simpa only [Option.map_some,ref,Nat.add_zero] using h

private theorem mark_mem : row "reserve.mark" (ref "reserve.keep" 1) bad (ref "reserve.markR" 4)∈blocks :=
  mem_at 3 _ rfl
private theorem markR_mem : go "reserve.markR" "reserve.mark" 2∈blocks := mem_at 4 _ rfl
private theorem erase_mem : row "reserve.erase" (ref "reserve.toFence" 2) (ref "reserve.eraseL" 3) bad∈blocks :=
  mem_at 6 _ rfl
private theorem eraseL_mem : go "reserve.eraseL" "reserve.erase" 1∈blocks := mem_at 7 _ rfl

/-- Overwrites `n` reservoir `true` cells with `false` markers (write + move
right per cell) in `2n` steps. -/
theorem mark_reserve (n : Nat) (L R : List Symbol) :
    Executes (step program) (cursor (addr "reserve.mark") L (ones n++none::R)) (2*n)
      (addr "reserve.mark",zeros n++L,none,R) := by
  induction n generalizing L with
  | zero => exact Executes.refl _
  | succ n ih =>
    have h₁ : step program (cursor (addr "reserve.mark") L (ones (n+1)++none::R))=
        some (addr "reserve.markR",L,some false,ones n++none::R) := by
      apply node_step_auto "reserve.mark" "reserve.markR" _ 4 mark_mem rfl
      rfl
    have h₂ : step program (addr "reserve.markR",L,some false,ones n++none::R)=
        some (cursor (addr "reserve.mark") (some false::L) (ones n++none::R)) := by
      exact go_step_auto _ _ _ markR_mem rfl
    have h := Executes.next h₁ (Executes.next h₂ (ih (some false::L)))
    have he : zeros n++some false::L=zeros (n+1)++L := by
      simp [zeros,List.replicate_succ',List.append_assoc]
    rw [he] at h
    convert h using 1

/-- Erases `n` marked `false` reservoir cells to blanks (`none`) while moving
left in `2n` steps; the final `false` cell kept to the right serves as the
internal packet fence. -/
theorem erase_reserve (n : Nat) (L R : List Symbol) :
    Executes (step program)
      (reverseCursor (addr "reserve.erase") (zeros n++none::L) R) (2*n)
      (addr "reserve.erase",L,none,blanks n++R) := by
  induction n generalizing R with
  | zero => exact Executes.refl _
  | succ n ih =>
    have h₁ : step program (reverseCursor (addr "reserve.erase") (zeros (n+1)++none::L) R)=
        some (addr "reserve.eraseL",zeros n++none::L,none,R) := by
      apply node_step_auto "reserve.erase" "reserve.eraseL" _ 3 erase_mem rfl
      rfl
    have h₂ : step program (addr "reserve.eraseL",zeros n++none::L,none,R)=
        some (reverseCursor (addr "reserve.erase") (zeros n++none::L) (none::R)) := by
      exact go_step_auto _ _ _ eraseL_mem rfl
    have h := Executes.next h₁ (Executes.next h₂ (ih (none::R)))
    have he : blanks n++none::R=blanks (n+1)++R := by
      simp [blanks,List.replicate_succ',List.append_assoc]
    rw [he] at h
    convert h using 1

/-- Converts a nonempty unary reservoir `1^(h+1)` into `h` blank scratch cells
followed by the internal `false` fence, temporarily marking the packet's left
delimiter as `false`, and reaches `"fuel.termStart"` in `e + 5h + 9` steps. -/
theorem build_data (e h : Nat) (L R : List Symbol) :
    Executes (step program)
      (addr "packetMark",L,none,ones e++none::(ones (h+1)++none::R))
      (e+5*h+9)
      (addr "fuel.termStart",some false::(blanks h++none::(ones e++some false::L)),none,R) := by
  have hmark := mem_at 0 (go "packetMark" "packetE" 4) rfl
  have he := mem_at 1 (go "packetE" "packet.scanE" 2) rfl
  have hscan := mem_at 2 (row "packet.scanE" (ref "reserve.mark" 2) bad (ref "packet.scanE" 2)) rfl
  have hkeep := mem_at 5 (row "reserve.keep" bad (ref "reserve.erase" 1) bad) rfl
  have hfence := mem_at 8 (row "reserve.toFence" (ref "reserve.toFence" 2) (ref "fuel.termStart" 2) bad) rfl
  have h₀ : step program (addr "packetMark",L,none,ones e++none::(ones (h+1)++none::R))=
      some (addr "packetE",L,some false,ones e++none::(ones (h+1)++none::R)) :=
    go_step_auto _ _ _ hmark rfl
  have h₁ : step program (addr "packetE",L,some false,ones e++none::(ones (h+1)++none::R))=
      some (cursor (addr "packet.scanE") (some false::L) (ones e++none::(ones (h+1)++none::R))) :=
    go_step_auto _ _ _ he rfl
  have h₂ := scan_right program (addr "packet.scanE") (ones e) (some false::L)
    (none::(ones (h+1)++none::R)) (node_range _ _ hscan) (by
      intro a ha; rcases List.mem_replicate.mp ha with ⟨_,rfl⟩
      exact node_ref_lookup _ _ _ _ hscan _ rfl)
  simp only [List.reverse_replicate,List.length_replicate] at h₂
  have h₃ : step program (addr "packet.scanE",ones e++some false::L,none,ones (h+1)++none::R)=
      some (cursor (addr "reserve.mark") (none::(ones e++some false::L)) (ones (h+1)++none::R)) := by
    apply node_step_auto "packet.scanE" "reserve.mark" _ 2 hscan rfl
    rfl
  have h₄ := mark_reserve (h+1) (none::(ones e++some false::L)) R
  have h₅ : step program (addr "reserve.mark",zeros (h+1)++none::(ones e++some false::L),none,R)=
      some (addr "reserve.keep",zeros h++none::(ones e++some false::L),some false,none::R) := by
    apply node_step_auto "reserve.mark" "reserve.keep" _ 1 mark_mem rfl
    rfl
  have h₆ : step program (addr "reserve.keep",zeros h++none::(ones e++some false::L),some false,none::R)=
      some (reverseCursor (addr "reserve.erase") (zeros h++none::(ones e++some false::L)) (some false::none::R)) := by
    apply node_step_auto "reserve.keep" "reserve.erase" _ 1 hkeep rfl
    rfl
  have h₇ := erase_reserve h (ones e++some false::L) (some false::none::R)
  have h₈ : step program (addr "reserve.erase",ones e++some false::L,none,blanks h++some false::none::R)=
      some (cursor (addr "reserve.toFence") (none::(ones e++some false::L)) (blanks h++some false::none::R)) := by
    apply node_step_auto "reserve.erase" "reserve.toFence" _ 2 erase_mem rfl
    rfl
  have h₉ := scan_right program (addr "reserve.toFence") (blanks h) (none::(ones e++some false::L))
    (some false::none::R) (node_range _ _ hfence) (by
      intro a ha; rcases List.mem_replicate.mp ha with ⟨_,rfl⟩
      exact node_ref_lookup _ _ _ _ hfence _ rfl)
  simp only [List.reverse_replicate,List.length_replicate] at h₉
  have h₁₀ : step program (addr "reserve.toFence",blanks h++none::(ones e++some false::L),some false,none::R)=
      some (addr "fuel.termStart",some false::(blanks h++none::(ones e++some false::L)),none,R) := by
    apply node_step_auto "reserve.toFence" "fuel.termStart" _ 2 hfence rfl
    rfl
  have hh := Executes.next h₀ (Executes.next h₁ (executes_trans h₂ (Executes.next h₃
    (executes_trans h₄ (Executes.next h₅ (Executes.next h₆ (executes_trans h₇
      (Executes.next h₈ (executes_trans h₉ (Executes.next h₁₀ (Executes.refl _)))))))))))
  convert hh using 1
  omega

/-- Appends a `false` terminator after the unary exponent `1^s` (consuming one
blank) and returns to `"fuel.init"` in `2s + 4` steps. -/
theorem fuel_terminator (s : Nat) (L R : List Symbol) :
    Executes (step program) (addr "fuel.termStart",L,none,ones s++none::none::R)
      (2*s+4)
      (PNP.BinaryFuelInitialization.field (addr "fuel.init") L
        (List.replicate s true++[false]) R) := by
  have hs := mem_at 9 (go "fuel.termStart" "fuel.termScan" 2) rfl
  have hscan := mem_at 10 (row "fuel.termScan" (ref "fuel.termBack" 4) bad (ref "fuel.termScan" 2)) rfl
  have hb := mem_at 11 (go "fuel.termBack" "fuel.termReturn" 1) rfl
  have hr := mem_at 12 (row "fuel.termReturn" (ref "fuel.init" 3) bad (ref "fuel.termReturn" 1)) rfl
  have h₀ : step program (addr "fuel.termStart",L,none,ones s++none::none::R)=
      some (cursor (addr "fuel.termScan") (none::L) (ones s++none::none::R)) :=
    go_step_auto _ _ _ hs rfl
  have h₁ := scan_right program (addr "fuel.termScan") (ones s) (none::L) (none::none::R)
    (node_range _ _ hscan) (by
      intro a ha
      rcases List.mem_replicate.mp ha with ⟨_,rfl⟩
      exact node_ref_lookup _ _ _ _ hscan _ rfl)
  simp only [List.reverse_replicate,List.length_replicate] at h₁
  have h₂ : step program (addr "fuel.termScan",ones s++none::L,none,none::R)=
      some (addr "fuel.termBack",ones s++none::L,some false,none::R) := by
    apply node_step_auto "fuel.termScan" "fuel.termBack" _ 4 hscan rfl
    rfl
  have h₃ : step program (addr "fuel.termBack",ones s++none::L,some false,none::R)=
      some (reverseCursor (addr "fuel.termReturn") (ones s++none::L) (some false::none::R)) :=
    go_step_auto _ _ _ hb rfl
  have h₄ := scan_left program (addr "fuel.termReturn") (ones s) (none::L) (some false::none::R)
    (node_range _ _ hr) (by
      intro a ha
      rcases List.mem_replicate.mp ha with ⟨_,rfl⟩
      exact node_ref_lookup _ _ _ _ hr _ rfl)
  simp only [List.reverse_replicate,List.length_replicate] at h₄
  have h₅ : step program (addr "fuel.termReturn",L,none,ones s++some false::none::R)=
      some (PNP.BinaryFuelInitialization.field (addr "fuel.init") L (List.replicate s true++[false]) R) := by
    apply node_step_auto "fuel.termReturn" "fuel.init" _ 3 hr rfl
    simp only [List.map_append,List.map_replicate,List.map_cons,
      List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  have h := Executes.next h₀ (executes_trans h₁ (Executes.next h₂ (Executes.next h₃
    (executes_trans h₄ (Executes.next h₅ (Executes.refl _))))))
  convert h using 1
  omega

/-- Invokes the installed `BinaryFuelInitialization` subroutine to rewrite
`1^s ++ [0]` into little-endian `fuel s = 0^s ++ [1]` (`2^s`) and exit to
`"fuel.append"` in `3s + 5` steps (including its port jump). -/
theorem fuel_initialize (s : Nat) (L R : List Symbol) :
    Executes (step program)
      (PNP.BinaryFuelInitialization.field (addr "fuel.init") L (List.replicate s true++[false]) R)
      (3*s+5)
      (PNP.BinaryFuelInitialization.field (addr "fuel.append") L (fuel s) R) := by
  have hb := mem_at 13 (call "fuel.init" (PNP.BinaryFuelInitialization.programWithExit []) 4 "fuel.append") rfl
  have ha := mem_at 14 (go "fuel.append" "fuel.toEnd" 2) rfl
  have h := PNP.BinaryExternalCalls.call_run "fuel.init" (PNP.BinaryFuelInitialization.programWithExit [])
    4 "fuel.append" hb rfl (go_range _ _ _ ha) (PNP.BinaryFuelInitialization.initializes [] s L R)
  simpa only [PNP.BinarySubroutineComposition.shiftConfig,PNP.BinaryFuelInitialization.field,
    PNP.BinaryFuelInitialization.enter,PNP.BinaryFuelInitialization.done,Nat.add_zero,Nat.add_assoc,fuel] using h

/-- Writes the trailing `false` packet fence (consuming one blank), scans left
across the fuel word and valid data region `D` (containing only `none` and
`some true`), and restores the temporary leading `false` marker back to `none`
at `"packet.done"` in `D.length + 2s + 10` steps. -/
theorem finish_packet (D : List Symbol) (hD : ∀ a∈D,a=none ∨ a=some true)
    (s : Nat) (L R : List Symbol) :
    Executes (step program)
      (PNP.BinaryFuelInitialization.field (addr "fuel.append")
        (some false::(D.reverse++some false::L)) (fuel s) (none::R))
      (D.length+2*s+10)
      (addr "packet.done",L,none,D++some false::none::((fuel s).map some++none::some false::R)) := by
  have happ := mem_at 14 (go "fuel.append" "fuel.toEnd" 2) rfl
  have hto := mem_at 15 (bits "fuel.toEnd" 2 "fuel.endR" 2) rfl
  have hend := mem_at 16 (go "fuel.endR" "fuel.backEnd" 4) rfl
  have hbe := mem_at 17 (go "fuel.backEnd" "fuel.backDelimiter" 1) rfl
  have hbd := mem_at 18 (row "fuel.backDelimiter" (ref "fuel.backBits" 1) bad bad) rfl
  have hbb := mem_at 19 (bits "fuel.backBits" 1 "fuel.backFence" 1) rfl
  have hbf := mem_at 20 (row "fuel.backFence" bad (ref "fuel.backData" 1) bad) rfl
  have hdata := mem_at 21 (row "fuel.backData" (ref "fuel.backData" 1) (ref "packet.done" 3) (ref "fuel.backData" 1)) rfl
  let F := (fuel s).map some
  let base := some false::(D.reverse++some false::L)
  have h₀ : step program (PNP.BinaryFuelInitialization.field (addr "fuel.append") base (fuel s) (none::R))=
      some (cursor (addr "fuel.toEnd") (none::base) (F++none::none::R)) :=
    go_step_auto _ _ _ happ rfl
  have h₁ := scan_right program (addr "fuel.toEnd") F (none::base) (none::none::R)
    (node_range _ _ hto) (by
      intro a ha; obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      cases b <;> exact node_ref_lookup _ _ _ _ hto _ rfl)
  have h₂ : step program (addr "fuel.toEnd",F.reverse++none::base,none,none::R)=
      some (addr "fuel.endR",none::(F.reverse++none::base),none,R) := by
    apply node_step_auto "fuel.toEnd" "fuel.endR" _ 2 hto rfl
    rfl
  have h₃ : step program (addr "fuel.endR",none::(F.reverse++none::base),none,R)=
      some (addr "fuel.backEnd",none::(F.reverse++none::base),some false,R) :=
    go_step_auto _ _ _ hend rfl
  have h₄ : step program (addr "fuel.backEnd",none::(F.reverse++none::base),some false,R)=
      some (addr "fuel.backDelimiter",F.reverse++none::base,none,some false::R) :=
    go_step_auto _ _ _ hbe rfl
  have h₅ : step program (addr "fuel.backDelimiter",F.reverse++none::base,none,some false::R)=
      some (reverseCursor (addr "fuel.backBits") (F.reverse++none::base) (none::some false::R)) := by
    apply node_step_auto "fuel.backDelimiter" "fuel.backBits" _ 1 hbd rfl
    rfl
  have h₆ := scan_left program (addr "fuel.backBits") F.reverse (none::base) (none::some false::R)
    (node_range _ _ hbb) (by
      intro a ha; obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
      cases b <;> exact node_ref_lookup _ _ _ _ hbb _ rfl)
  simp only [List.reverse_reverse,List.length_reverse] at h₆
  have h₇ : step program (addr "fuel.backBits",base,none,F++none::some false::R)=
      some (addr "fuel.backFence",D.reverse++some false::L,some false,none::(F++none::some false::R)) := by
    apply node_step_auto "fuel.backBits" "fuel.backFence" _ 1 hbb rfl
    rfl
  have h₈ : step program (addr "fuel.backFence",D.reverse++some false::L,some false,none::(F++none::some false::R))=
      some (reverseCursor (addr "fuel.backData") (D.reverse++some false::L) (some false::none::(F++none::some false::R))) := by
    apply node_step_auto "fuel.backFence" "fuel.backData" _ 1 hbf rfl
    rfl
  have h₉ := scan_left program (addr "fuel.backData") D.reverse (some false::L) (some false::none::(F++none::some false::R))
    (node_range _ _ hdata) (by
      intro a ha; rcases hD a (List.mem_reverse.mp ha) with rfl|rfl <;>
        exact node_ref_lookup _ _ _ _ hdata _ rfl)
  simp only [List.reverse_reverse,List.length_reverse] at h₉
  have h₁₀ : step program (addr "fuel.backData",L,some false,D++some false::none::(F++none::some false::R))=
      some (addr "packet.done",L,none,D++some false::none::(F++none::some false::R)) := by
    apply node_step_auto "fuel.backData" "packet.done" _ 3 hdata rfl
    rfl
  have h := Executes.next h₀ (executes_trans h₁ (Executes.next h₂ (Executes.next h₃
    (Executes.next h₄ (Executes.next h₅ (executes_trans h₆ (Executes.next h₇
      (Executes.next h₈ (executes_trans h₉ (Executes.next h₁₀ (Executes.refl _)))))))))))
  have hlen : F.length=s+1 := by simp [F,fuel]
  convert h using 1
  omega

/-- General packet-construction theorem for arbitrary program code `e`,
nonempty reservoir `h + 1`, and exponent `s`, consuming two extra blanks in
exact cost `2e + 6h + 7s + 29`. -/
theorem constructs_general (e h s : Nat) (L R : List Symbol) :
    Executes (step program)
      (addr "packetMark",L,none,ones e++none::(ones (h+1)++none::(ones s++none::none::none::R)))
      (2*e+6*h+7*s+29)
      (addr "packet.done",L,none,
        ones e++blanks (h+1)++some false::none::((fuel s).map some++none::some false::R)) := by
  let D := ones e++blanks (h+1)
  have hD : ∀ a∈D,a=none ∨ a=some true := by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact Or.inr (List.mem_replicate.mp ha).2
    · exact Or.inl (List.mem_replicate.mp ha).2
  let frame := some false::(blanks h++none::(ones e++some false::L))
  have hframe : frame=some false::(D.reverse++some false::L) := by
    simp only [frame,D,ones,blanks,List.reverse_append,List.reverse_replicate,List.append_assoc]
    rw [List.replicate_succ']
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have h₀ := build_data e h L (ones s++none::none::none::R)
  have h₁ := fuel_terminator s frame (none::R)
  have h₂ := fuel_initialize s frame (none::R)
  have h₃ := finish_packet D hD s L R
  rw [←hframe] at h₃
  have htrace := executes_trans h₀ (executes_trans h₁ (executes_trans h₂ h₃))
  have hlen : D.length=e+h+1 := by simp [D,ones,blanks]; omega
  convert htrace using 1
  omega

/-- Specializes `constructs_general` to reservoir `4e + 7` (`h = 4e + 6`),
producing the exact moving-simulator payload for program `e`, initial state
`q = 0`, capacity `4e + 2`, and little-endian fuel `2^s` in `26e + 7s + 65`
steps. -/
theorem constructs (e s : Nat) (L R : List Symbol) :
    Executes (step program)
      (addr "packetMark",L,none,ones e++none::(ones (4*e+7)++none::(ones s++none::none::none::R)))
      (26*e+7*s+65)
      (addr "packet.done",L,none,
        (PNP.MovingPacketCandidate.payload e 0 (4*e+2) (fuel s)).tail++R) := by
  have h := constructs_general e (4*e+6) s L R
  convert h using 1
  · omega
  · simp [PNP.MovingPacketCandidate.payload,PNP.SelectedDispatchCandidate.store,
      ones,blanks,List.append_assoc,←List.replicate_succ]

/-- Lifts `constructs` to physical transitions of Mathlib's `Turing.TM0.step`. -/
theorem actual_moves (e s : Nat) (L R : List Symbol) :
    Executes (Turing.TM0.step (machine program))
      (toConfig (addr "packetMark",L,none,ones e++none::(ones (4*e+7)++none::(ones s++none::none::none::R))))
      (26*e+7*s+65)
      (toConfig (addr "packet.done",L,none,
        (PNP.MovingPacketCandidate.payload e 0 (4*e+2) (fuel s)).tail++R)) :=
  executes_toTM0 program (constructs e s L R)

end PNP.BinaryExternalPacket
