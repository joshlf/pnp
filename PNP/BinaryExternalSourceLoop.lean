import PNP.BinaryExternalHelpers
import PNP.BinaryExternalCalls

/-! Actual source-marking allocation loops. Existing compact-field increments
consume explicitly supplied blanks; their continuations and all field travel
are included in the runtime. -/
namespace PNP.BinaryExternalSourceLoop
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate
open PNP.SelectedDispatchCandidate (Block)
open PNP.ExternalInitializerBlocks PNP.BinaryExternalCalls PNP.BinaryExternalHelpers
open PNP.BinaryExternalCrossCore
open PNP.BinaryMovingPacketFuelCore (scan_right scan_left reverseCursor)
open PNP.BinaryUnaryRecord (cursor record)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

abbrev ones (n : Nat) : List Symbol := List.replicate n (some true)
abbrev zeros (n : Nat) : List Symbol := List.replicate n (some false)
abbrev blanks (n : Nat) : List Symbol := List.replicate n none

private theorem replicate_push (n : Nat) (a : Symbol) (L : List Symbol) :
    List.replicate n a++a::L=a::(List.replicate n a++L) := by
  calc
    List.replicate n a++a::L=(List.replicate n a++[a])++L := by simp
    _=List.replicate (n+1) a++L := by rw [←List.replicate_succ']
    _=a::(List.replicate n a++L) := by rw [List.replicate_succ,List.cons_append]

def mirror (ws : List Word) : List Word := (ws.map List.reverse).reverse

@[simp] theorem mirror_mirror (ws : List Word) : mirror (mirror ws)=ws := by
  simp [mirror,List.map_reverse,List.map_map]

@[simp] theorem mirror_length (ws : List Word) : (mirror ws).length=ws.length := by simp [mirror]
@[simp] theorem total_mirror (ws : List Word) : total (mirror ws)=total ws := by
  simp [total,mirror,List.map_reverse,List.map_map,Function.comp_def]

@[simp] theorem fieldChain_append (ws vs : List Word) :
    fieldChain (ws++vs)=fieldChain ws++fieldChain vs := by simp [fieldChain]

theorem passed_eq (ws : List Word) (L : List Symbol) :
    passed ws L=fieldChain (mirror ws)++L := by
  induction ws generalizing L with
  | nil => rfl
  | cons w ws ih =>
    simp only [passed,List.foldl_cons] at ih ⊢
    rw [ih]
    simp [mirror,fieldChain,List.reverse_cons,List.append_assoc,List.map_reverse]

theorem passed_mirror (ws : List Word) (L : List Symbol) :
    passed (mirror ws) L=fieldChain ws++L := by rw [passed_eq,mirror_mirror]

def base (s : Nat) : Nat := if s=0 then 6 else 2*s+8
def incCost (a s c : Nat) : Nat := 2*c*a+c*c+c*base s

/-- A finite sequence of real first-field increments consumes exactly one
blank per call and charges each installed continuation separately. -/
theorem increments_many (names : Nat → String) (c a s : Nat) (L R : List Symbol)
    (hmem : ∀ j<c,call (names j) (PNP.BinaryUnaryIncrement.First.programWithExit []) 9 (names (j+1))∈blocks) :
    Executes (step program) (record (addr (names 0)) a s L (blanks c++R))
      (incCost a s c) (record (addr (names c)) (a+c) s L R) := by
  induction c generalizing names a with
  | zero => simpa [incCost,blanks] using (Executes.refl (step := step program) (record (addr (names 0)) a s L R))
  | succ c ih =>
    have hi := call_run_auto (names 0) (PNP.BinaryUnaryIncrement.First.programWithExit []) 9 (names 1)
      (hmem 0 (by omega)) rfl (PNP.BinaryUnaryIncrement.First.increments [] a s L (blanks c++R))
    simp only [PNP.BinarySubroutineComposition.shiftConfig,record,
      PNP.BinaryUnaryIncrement.First.enter,Nat.add_zero] at hi
    have hr := ih (fun j => names (j+1)) (a+1) (by intro j hj; exact hmem (j+1) (by omega))
    have ht := executes_trans hi hr
    simp only [PNP.BinaryUnaryIncrement.First.cost] at ht
    convert ht using 1
    · simp only [record,blanks,List.replicate_succ,List.cons_append]
    · dsimp [incCost,base]
      ring
    · congr 1; omega

private theorem mem_at (p out : String) (m c : Nat)
    (hsub : ∀ b∈sourceLoop p m c out,b∈blocks) (i : Nat) (b : Block)
    (hi : (sourceLoop p m c out)[i]?=some b) : b∈blocks :=
  hsub b (List.mem_of_getElem? hi)

private theorem entry_mem (p out : String) (m c : Nat)
    (hsub : ∀ b∈sourceLoop p m c out,b∈blocks) : go p (p++".scan") 2∈blocks :=
  mem_at p out m c hsub 0 _ rfl
private theorem scan_mem (p out : String) (m c : Nat)
    (hsub : ∀ b∈sourceLoop p m c out,b∈blocks) :
    row (p++".scan") (ref (p++".restore") 1) (ref (p++".scan") 2) (ref (p++".advance") 4)∈blocks :=
  mem_at p out m c hsub 1 _ rfl
private theorem advance_mem (p out : String) (m c : Nat)
    (hsub : ∀ b∈sourceLoop p m c out,b∈blocks) : go (p++".advance") (p++".remaining") 2∈blocks :=
  mem_at p out m c hsub 2 _ rfl
private theorem remaining_mem (p out : String) (m c : Nat)
    (hsub : ∀ b∈sourceLoop p m c out,b∈blocks) :
    row (p++".remaining") (ref (p++".over0") 2) bad (ref (p++".remaining") 2)∈blocks :=
  mem_at p out m c hsub 3 _ rfl

private theorem restore_mem (p out : String) (m c : Nat)
    (hsub : ∀ b∈sourceLoop p m c out,b∈blocks) :
    row (p++".restore") (ref out 3) (ref (p++".restoreL") 5) bad∈blocks := by
  apply hsub
  simp [sourceLoop]
private theorem restoreL_mem (p out : String) (m c : Nat)
    (hsub : ∀ b∈sourceLoop p m c out,b∈blocks) : go (p++".restoreL") (p++".restore") 1∈blocks := by
  apply hsub
  simp [sourceLoop]

/-- Restore every marked source bit by a write and a left move. -/
theorem restore_ones (p out : String) (m c n : Nat) (L R : List Symbol)
    (hsub : ∀ b∈sourceLoop p m c out,b∈blocks) :
    Executes (step program) (reverseCursor (addr (p++".restore")) (zeros n++none::L) R)
      (2*n) (addr (p++".restore"),L,none,ones n++R) := by
  induction n generalizing R with
  | zero => exact Executes.refl _
  | succ n ih =>
    have h₁ : step program (reverseCursor (addr (p++".restore")) (zeros (n+1)++none::L) R)=
        some (addr (p++".restoreL"),zeros n++none::L,some true,R) := by
      apply node_step_auto _ _ _ 5 (restore_mem p out m c hsub) rfl
      rfl
    have h₂ : step program (addr (p++".restoreL"),zeros n++none::L,some true,R)=
        some (reverseCursor (addr (p++".restore")) (zeros n++none::L) (some true::R)) :=
      go_step_auto _ _ _ (restoreL_mem p out m c hsub) rfl
    have ht := Executes.next h₁ (Executes.next h₂ (ih (some true::R)))
    have he : ones n++some true::R=ones (n+1)++R := by simp [ones,List.replicate_succ',List.append_assoc]
    rw [he] at ht
    convert ht using 1

/-- The exhausted loop scans all source marks and restores the original unary
field before taking its final installed exit. -/
theorem exhausted (p out : String) (m c n : Nat) (L R : List Symbol)
    (hsub : ∀ b∈sourceLoop p m c out,b∈blocks) :
    Executes (step program) (addr p,L,none,zeros n++none::R) (3*n+3)
      (addr out,L,none,ones n++none::R) := by
  have he := entry_mem p out m c hsub
  have hs := scan_mem p out m c hsub
  have hr := restore_mem p out m c hsub
  have h₀ : step program (addr p,L,none,zeros n++none::R)=
      some (cursor (addr (p++".scan")) (none::L) (zeros n++none::R)) := go_step_auto _ _ _ he rfl
  have h₁ := scan_right program (addr (p++".scan")) (zeros n) (none::L) (none::R)
    (node_range _ _ hs) (by
      intro a ha
      rcases List.mem_replicate.mp ha with ⟨_,rfl⟩
      exact node_ref_lookup _ _ _ _ hs _ rfl)
  simp only [List.reverse_replicate,List.length_replicate] at h₁
  have h₂ : step program (addr (p++".scan"),zeros n++none::L,none,R)=
      some (reverseCursor (addr (p++".restore")) (zeros n++none::L) (none::R)) := by
    apply node_step_auto _ _ _ 1 hs rfl
    rfl
  have h₃ := restore_ones p out m c n L (none::R) hsub
  have h₄ : step program (addr (p++".restore"),L,none,ones n++none::R)=
      some (addr out,L,none,ones n++none::R) := by
    apply node_step_auto _ _ _ 3 hr rfl
    rfl
  have ht := Executes.next h₀ (executes_trans h₁ (Executes.next h₂ (executes_trans h₃
    (Executes.next h₄ (Executes.refl _)))))
  convert ht using 1
  omega

private theorem over_mem (p out : String) (m c i : Nat) (hi : i<m)
    (hsub : ∀ b∈sourceLoop p m c out,b∈blocks) :
    bits (p++".over"++toString i) 2
      (if i+1=m then p++".inc0" else p++".over"++toString (i+1))
      (if i+1=m then 3 else 2)∈blocks := by
  apply hsub
  have hm : bits (p++".over"++toString i) 2
      (if i+1=m then p++".inc0" else p++".over"++toString (i+1))
      (if i+1=m then 3 else 2)∈(List.range m).map (fun j =>
        bits (p++".over"++toString j) 2
          (if j+1=m then p++".inc0" else p++".over"++toString (j+1))
          (if j+1=m then 3 else 2)) := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  simp only [sourceLoop,List.mem_append,hm,or_true,true_or]

private theorem inc_mem (p out : String) (m c i : Nat) (hi : i<c)
    (hsub : ∀ b∈sourceLoop p m c out,b∈blocks) :
    call (p++".inc"++toString i) (PNP.BinaryUnaryIncrement.First.programWithExit []) 9
      (if i+1=c then p++".back" else p++".inc"++toString (i+1))∈blocks := by
  apply hsub
  have hm : call (p++".inc"++toString i) (PNP.BinaryUnaryIncrement.First.programWithExit []) 9
      (if i+1=c then p++".back" else p++".inc"++toString (i+1))∈(List.range c).map (fun j =>
        call (p++".inc"++toString j) (PNP.BinaryUnaryIncrement.First.programWithExit []) 9
          (if j+1=c then p++".back" else p++".inc"++toString (j+1))) :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  simp only [sourceLoop,List.mem_append,hm,or_true,true_or]

private theorem back_mem (p out : String) (m c : Nat)
    (hsub : ∀ b∈sourceLoop p m c out,b∈blocks) (b : Block)
    (hb : b∈cross (p++".back") 1 p (m+1)) : b∈blocks := by
  apply hsub
  simp only [sourceLoop,List.mem_append,hb,or_true,true_or]

def marked (i k : Nat) : Word := List.replicate i false++List.replicate k true

/-- One real outward traversal marks the next source one and reaches the first
increment anchor after crossing every middle field. -/
theorem outward (p out : String) (ws : List Word) (c i k : Nat) (L R : List Symbol)
    (hne : ws≠[]) (hsub : ∀ b∈sourceLoop p ws.length c out,b∈blocks) :
    Executes (step program)
      (addr p,L,none,fieldChain (marked i (k+1)::ws)++R)
      (i+k+4+total ws+ws.length)
      (addr (p++".inc0"),passed (marked (i+1) k::ws) L,none,R) := by
  have he := entry_mem p out ws.length c hsub
  have hs := scan_mem p out ws.length c hsub
  have ha := advance_mem p out ws.length c hsub
  have hr := remaining_mem p out ws.length c hsub
  have hzero : 0<ws.length := by cases ws <;> simp_all
  have hl := over_mem p out ws.length c (ws.length-1) (by omega) hsub
  simp only [show ws.length-1+1=ws.length by omega,↓reduceIte] at hl
  let rest := fieldChain ws++R
  have h₀ : step program (addr p,L,none,zeros i++(ones (k+1)++none::rest))=
      some (cursor (addr (p++".scan")) (none::L) (zeros i++(ones (k+1)++none::rest))) :=
    go_step_auto _ _ _ he rfl
  have h₁ := scan_right program (addr (p++".scan")) (zeros i) (none::L) (ones (k+1)++none::rest)
    (node_range _ _ hs) (by
      intro a ha'; rcases List.mem_replicate.mp ha' with ⟨_,rfl⟩
      exact node_ref_lookup _ _ _ _ hs _ rfl)
  simp only [List.reverse_replicate,List.length_replicate] at h₁
  have h₂ : step program (cursor (addr (p++".scan")) (zeros i++none::L) (ones (k+1)++none::rest))=
      some (addr (p++".advance"),zeros i++none::L,some false,ones k++none::rest) := by
    apply node_step_auto _ _ _ 4 hs rfl
    rfl
  have h₃ : step program (addr (p++".advance"),zeros i++none::L,some false,ones k++none::rest)=
      some (cursor (addr (p++".remaining")) (some false::(zeros i++none::L)) (ones k++none::rest)) :=
    go_step_auto _ _ _ ha rfl
  have h₄ := scan_right program (addr (p++".remaining")) (ones k) (some false::(zeros i++none::L))
    (none::rest) (node_range _ _ hr) (by
      intro a ha'; rcases List.mem_replicate.mp ha' with ⟨_,rfl⟩
      exact node_ref_lookup _ _ _ _ hr _ rfl)
  simp only [List.reverse_replicate,List.length_replicate] at h₄
  let frame := ones k++some false::(zeros i++none::L)
  have h₅ : step program (addr (p++".remaining"),frame,none,rest)=
      some (cursor (addr (p++".over0")) (none::frame) rest) := by
    apply node_step_auto _ _ _ 2 hr rfl
    rfl
  have h₆ := scan_fields_right program (fun j => addr (p++".over"++toString j))
    (addr (p++".inc0")) ws frame R hne
    (by intro j hj; exact bits_range _ _ _ _ (over_mem p out ws.length c j hj hsub))
    (bits_target_range _ _ _ _ hl)
    (by intro j hj b; exact bits_bit _ _ _ _ (over_mem p out ws.length c j hj hsub) b)
    (by
      intro j hj
      have hd := bits_blank _ _ _ _ (over_mem p out ws.length c j hj hsub)
      split_ifs at hd ⊢ <;> exact hd)
  simp only [show p++".over"++toString (0 : Nat)=p++".over0" by rw [String.append_assoc]; rfl] at h₆
  have ht := Executes.next h₀ (executes_trans h₁ (Executes.next h₂ (Executes.next h₃
    (executes_trans h₄ (Executes.next h₅ h₆)))))
  convert ht using 1
  · simp [fieldChain,marked,ones,zeros,rest,List.append_assoc]
  · omega
  · simp [passed,marked,frame,ones,zeros,List.map_append,List.reverse_append,
      List.map_replicate,List.reverse_replicate,List.replicate_succ,List.append_assoc,replicate_push]

/-- The actual finite batch of c increment calls inside a source iteration. -/
theorem batch (p out : String) (m c a s : Nat) (L R : List Symbol)
    (hc : 0<c) (hsub : ∀ b∈sourceLoop p m c out,b∈blocks) :
    Executes (step program) (record (addr (p++".inc0")) a s L (blanks c++R))
      (incCost a s c) (record (addr (p++".back")) (a+c) s L R) := by
  let names := fun j => if j=c then p++".back" else p++".inc"++toString j
  have h := increments_many names c a s L R (by
    intro j hj
    have hm := inc_mem p out m c j hj hsub
    simpa only [names,show j≠c by omega,↓reduceIte] using hm)
  have hz : names 0=p++".inc0" := by
    simp only [names,show 0≠c by omega,↓reduceIte]
    rw [String.append_assoc]
    rfl
  have he : names c=p++".back" := by simp only [names,↓reduceIte]
  simpa only [hz,he] using h

def tail (a s : Nat) (R : List Symbol) : List Symbol :=
  ones a++none::(ones s++none::R)

def config (q i k : Nat) (ws : List Word) (a s : Nat) (L R : List Symbol) : Config :=
  (q,L,none,fieldChain (marked i k::ws)++tail a s R)

/-- A full source iteration includes forward travel, c actual increments,
and crossing every middle field and the marked source on the return. -/
theorem iteration (p out : String) (ws : List Word) (c i k a s : Nat) (L R : List Symbol)
    (hne : ws≠[]) (hc : 0<c) (hsub : ∀ b∈sourceLoop p ws.length c out,b∈blocks) :
    Executes (step program) (config (addr p) i (k+1) ws a s L (blanks c++R))
      (2*(i+k+1)+2*total ws+2*ws.length+5+incCost a s c)
      (config (addr p) (i+1) k ws (a+c) s L R) := by
  let full := marked (i+1) k::ws
  have ho := outward p out ws c i k L (tail a s (blanks c++R)) hne hsub
  have hi := batch p out ws.length c a s (passed full L) R hc hsub
  have hr := cross_left (p++".back") p (mirror full) L (tail (a+c) s R)
    (by simp [full,mirror]) (by
      intro b hb
      apply back_mem p out ws.length c hsub b
      simpa only [mirror_length,full,List.length_cons] using hb)
  rw [←passed_eq,passed_mirror] at hr
  have ht := executes_trans ho (executes_trans hi hr)
  have htotal : total (mirror full)=i+k+1+total ws := by
    rw [total_mirror]
    simp [full,total,marked]
    omega
  have hlen : (mirror full).length=ws.length+1 := by simp [full]
  convert ht using 1
  · rfl
  · omega
  · rfl

def loopCost (i k : Nat) (ws : List Word) (c a s : Nat) : Nat :=
  k*(2*(i+k)+2*total ws+2*ws.length+5)+incCost a s (c*k)+3*(i+k)+3

/-- All remaining marked-source iterations, with restored unary source and
an explicit blank budget covering each increment. -/
theorem completes (p out : String) (ws : List Word) (c i k a s : Nat) (L R : List Symbol)
    (hne : ws≠[]) (hc : 0<c) (hsub : ∀ b∈sourceLoop p ws.length c out,b∈blocks) :
    Executes (step program) (config (addr p) i k ws a s L (blanks (c*k)++R))
      (loopCost i k ws c a s)
      (config (addr out) 0 (i+k) ws (a+c*k) s L R) := by
  induction k generalizing i a with
  | zero =>
    simpa [config,loopCost,incCost,marked,fieldChain,tail,zeros,ones,blanks,List.append_assoc] using
      exhausted p out ws.length c i L (fieldChain ws++tail a s R) hsub
  | succ k ih =>
    have h₀ := iteration p out ws c i k a s L (blanks (c*k)++R) hne hc hsub
    have h₁ := ih (i+1) (a+c)
    have ht := executes_trans h₀ h₁
    have hpad : blanks (c*(k+1))++R=blanks c++(blanks (c*k)++R) := by
      simp only [blanks,Nat.mul_add,Nat.mul_one]
      rw [show c*k+c=c+c*k by omega,List.replicate_add,List.append_assoc]
    rw [hpad]
    have hsum : i+(k+1)=(i+1)+k := by omega
    have ha : a+c*(k+1)=(a+c)+c*k := by ring
    rw [hsum,ha]
    convert ht using 1
    dsimp [loopCost,incCost]
    ring

/-- Closed actual source-loop runtime from an unmarked unary source. -/
theorem source_loop (p out : String) (ws : List Word) (c e a s : Nat) (L R : List Symbol)
    (hne : ws≠[]) (hc : 0<c) (hsub : ∀ b∈sourceLoop p ws.length c out,b∈blocks) :
    Executes (step program) (config (addr p) 0 e ws a s L (blanks (c*e)++R))
      ((2+c*c)*e*e+(2*total ws+2*ws.length+8+2*c*a+c*base s)*e+3)
      (config (addr out) 0 e ws (a+c*e) s L R) := by
  have h := completes p out ws c 0 e a s L R hne hc hsub
  simp only [Nat.zero_add] at h
  convert h using 1
  dsimp [loopCost,incCost]
  ring

end PNP.BinaryExternalSourceLoop
