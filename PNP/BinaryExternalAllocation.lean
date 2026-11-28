import PNP.BinaryExternalSourceLoop
import PNP.BinaryExternalPacket

/-! The literal allocator copies the source program and builds its reserve via
physical compact-field increments, restoring every source bit before return. -/
namespace PNP.BinaryExternalAllocation
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate
open PNP.SelectedDispatchCandidate (Block)
open PNP.ExternalInitializerBlocks PNP.BinaryExternalHelpers
open PNP.BinaryExternalCrossCore PNP.BinaryExternalSourceLoop
open PNP.BinaryUnaryRecord (record)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private theorem part (b : Block) (hb : b∈allocationBlocks) : b∈blocks := allocation_mem b hb

private theorem return_across (n out : String) (ws : List Word) (L R : List Symbol)
    (hne : ws≠[]) (hsub : ∀ b∈cross n 1 out ws.length,b∈blocks) :
    Executes (step program) (addr n,passed ws L,none,R)
      (total ws+ws.length+1) (addr out,L,none,fieldChain ws++R) := by
  have h := cross_left n out (mirror ws) L R (by simpa [mirror] using hne) (by simpa using hsub)
  rw [←passed_eq,passed_mirror,total_mirror,mirror_length] at h
  exact h

/-- Seven installed library calls create the constant part of the reservoir. -/
theorem reserve_constants (s : Nat) (L R : List Symbol) :
    Executes (step program) (record (addr "reserveConst0") 0 s L (blanks 7++R))
      (49+7*base s) (record (addr "reserveReturn") 7 s L R) := by
  let names := fun j => if j=7 then "reserveReturn" else "reserveConst"++toString j
  have h := increments_many names 7 0 s L R (by
    intro j hj
    have hm : call ("reserveConst"++toString j) (PNP.BinaryUnaryIncrement.First.programWithExit []) 9
        (if j=6 then "reserveReturn" else "reserveConst"++toString (j+1))∈blocks := by
      apply part
      have hh : call ("reserveConst"++toString j) (PNP.BinaryUnaryIncrement.First.programWithExit []) 9
          (if j=6 then "reserveReturn" else "reserveConst"++toString (j+1))∈(List.range 7).map (fun i =>
            call ("reserveConst"++toString i) (PNP.BinaryUnaryIncrement.First.programWithExit []) 9
              (if i=6 then "reserveReturn" else "reserveConst"++toString (i+1))) :=
        List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
      simp only [allocationBlocks,List.mem_append,hh,or_true,true_or]
    by_cases he : j=6
    · subst j
      simpa only [names,show ¬(6:Nat)=7 by decide,↓reduceIte] using hm
    · simpa only [names,show j≠7 by omega,show j+1≠7 by omega,he,↓reduceIte] using hm)
  have hzero : names 0="reserveConst0" := by decide
  have hseven : names 7="reserveReturn" := by rfl
  simpa only [hzero,hseven,incCost,Nat.mul_zero,Nat.zero_add] using h

/-- Exact allocation cost, with the compact increment's empty/nonempty
second-field convention retained explicitly. -/
def cost (e n s : Nat) : Nat :=
  23*e*e+8*e*n+(89+5*base s)*e+10*n+10*s+87+7*base s

theorem cost_eq (e n s : Nat) : cost e n s=
    23*e*e+8*e*n+10*e*s+119*e+10*n+24*s+129+
      (if s=0 then 0 else 10*e+14) := by
  by_cases hs : s=0
  · subst s
    simp only [cost,base,↓reduceIte]
    ring
  · simp only [cost,base,hs,↓reduceIte]
    ring

/-- All allocation rows, from the parser's first anchor to the future packet
anchor. The supplied blank tail is consumed by actual insertions/increments. -/
theorem allocates (e : Nat) (x : Word) (s : Nat) (L R : List Symbol) :
    Executes (step program)
      (addr "parsed",L,none,
        fieldChain [List.replicate e true,List.replicate x.length false,x,List.replicate s true]++
          (blanks (5*e+9)++R))
      (cost e x.length s)
      (addr "packetMark",passed [List.replicate e true,List.replicate x.length false,x] L,none,
        fieldChain [List.replicate e true,List.replicate (4*e+7) true,List.replicate s true]++R) := by
  let E : Word := List.replicate e true
  let N : Word := List.replicate x.length false
  let S : Word := List.replicate s true
  let frontFields := [E,N,x]
  let copied := [E,N,x,E]
  let rest₀ := none::(blanks e++none::(blanks 7++(blanks (4*e)++R)))
  let rest₁ := blanks e++none::(blanks 7++(blanks (4*e)++R))
  let rest₂ := none::(blanks 7++(blanks (4*e)++R))
  let rest₃ := blanks 7++(blanks (4*e)++R)
  have h₀ := cross_right "parsed" "copySpace" frontFields L (fieldChain [S]++rest₀) (by simp [frontFields]) (by
    intro b hb
    change b∈cross "parsed" 2 "copySpace" 3 at hb
    apply part
    simp only [allocationBlocks,List.mem_append,hb,true_or])
  have h₁ := insert_blank "copySpace" "copyReturn" S (passed frontFields L) rest₁ (by
    intro b hb; apply part
    simp only [allocationBlocks,List.mem_append,hb,or_true,true_or])
  have h₂ := return_across "copyReturn" "copyE" frontFields L (none::(fieldChain [S]++rest₁)) (by simp [frontFields]) (by
    intro b hb
    change b∈cross "copyReturn" 1 "copyE" 3 at hb
    apply part
    simp only [allocationBlocks,List.mem_append,hb,or_true,true_or])
  have h₃ := source_loop "copyE" "copiedE" [N,x] 1 e 0 s L rest₂ (by simp) (by decide) (by
    intro b hb
    change b∈sourceLoop "copyE" 2 1 "copiedE" at hb
    apply part
    simp only [allocationBlocks,List.mem_append,hb,or_true,true_or])
  have h₄ := cross_right "copiedE" "reserveSpace" copied L (fieldChain [S]++rest₂) (by simp [copied]) (by
    intro b hb
    change b∈cross "copiedE" 2 "reserveSpace" 4 at hb
    apply part
    simp only [allocationBlocks,List.mem_append,hb,or_true,true_or])
  have h₅ := insert_blank "reserveSpace" "reserveConst0" S (passed copied L) rest₃ (by
    intro b hb; apply part
    simp only [allocationBlocks,List.mem_append,hb,or_true,true_or])
  have h₆ := reserve_constants s (passed copied L) (blanks (4*e)++R)
  have h₇ := return_across "reserveReturn" "reserveE" copied L (tail 7 s (blanks (4*e)++R)) (by simp [copied]) (by
    intro b hb
    change b∈cross "reserveReturn" 1 "reserveE" 4 at hb
    apply part
    simp only [allocationBlocks,List.mem_append,hb,or_true,true_or])
  have h₈ := source_loop "reserveE" "reserved" [N,x,E] 4 e 7 s L R (by simp) (by decide) (by
    intro b hb
    change b∈sourceLoop "reserveE" 3 4 "reserved" at hb
    apply part
    simp only [allocationBlocks,List.mem_append,hb,or_true,true_or])
  have h₉ := cross_right "reserved" "packetMark" frontFields L (fieldChain [E,List.replicate (4*e+7) true,S]++R)
    (by simp [frontFields]) (by
      intro b hb
      change b∈cross "reserved" 2 "packetMark" 3 at hb
      apply part
      simp only [allocationBlocks,List.mem_append,hb,or_true])
  simp only [frontFields,copied,E,N,S,rest₀,rest₁,rest₂,rest₃,config,marked,fieldChain,passed,tail,record,
    List.flatMap_cons,List.flatMap_nil,List.foldl_cons,List.foldl_nil,
    List.map_replicate,List.replicate_zero,List.nil_append,List.cons_append,List.append_nil,
    List.append_assoc,List.reverse_replicate,Nat.zero_add,Nat.one_mul,Nat.mul_zero,
    Nat.add_zero] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have he : 7+4*e=4*e+7 := by omega
  rw [he] at h₈
  have h := executes_trans h₀ (executes_trans h₁ (executes_trans h₂ (executes_trans h₃
    (executes_trans h₄ (executes_trans h₅ (executes_trans h₆ (executes_trans h₇
      (executes_trans h₈ h₉))))))))
  have hpad : blanks (5*e+9)++R=none::(blanks e++none::(blanks 7++(blanks (4*e)++R))) := by
    rw [show 5*e+9=1+e+1+7+4*e by omega]
    simp only [blanks,List.replicate_add,List.replicate_one,List.cons_append,List.nil_append,List.append_assoc]
  convert h using 1
  · simp only [fieldChain,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,
      List.nil_append,List.map_replicate,List.append_assoc,hpad]
  · simp only [cost,total,List.map_cons,List.map_nil,List.length_replicate,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil] at *
    ring
  · simp only [fieldChain,passed,List.flatMap_cons,List.flatMap_nil,List.foldl_cons,List.foldl_nil,
      List.append_nil,List.cons_append,List.nil_append,List.map_replicate,List.reverse_replicate,List.append_assoc]

end PNP.BinaryExternalAllocation
