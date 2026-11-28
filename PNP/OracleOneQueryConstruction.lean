import PNP.OracleOneQueryStages
import PNP.OracleOneQueryEmit

namespace PNP.OracleOneQueryConstruction
open PNP.OneQueryCandidate PNP.OneQueryTableFacts PNP.OracleOneQueryRows
open PNP.OracleTapeMachine PNP.ClockedSearch
open PNP.OracleOneQueryCore PNP.OracleOneQueryStages PNP.OracleOneQueryEmit
open PNP.BinaryMachine (Word)
open PNP.BinaryCounter (executes_trans)

def front (e : Nat) : Word := [false]++List.replicate e true++[false]
def body (e : Nat) (x : Word) : Word := front e++List.replicate x.length true++[false]++x

theorem through_copy (e a b : Nat) (x : Word) :
    Quiet (program e a b) (initial x) (2*e+8*x.length+10)
      (wc (addr e a b (if b=0 then "exp" else "beta0")) [none] (x.map some++[none])
        (((body e x).map some).reverse,none,[])) := by
  let F := ((front e).map some).reverse
  let V := some false::(List.replicate x.length (some true)++F)
  have h₁ := emits e a b "prefix" (front e) "count" (PNP.BinaryMachine.initial x).2 []
    (by intro z hz; simp only [nodes,List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hz))))
    (reg e a b "count" (by decide) (by decide))
  have h₁' : Quiet (program e a b) (initial x) (2*(e+2))
      (wc (addr e a b "count") [] (x.map some) (F,none,[])) := by
    simpa [front,initial,PNP.BinaryMachine.initial,blank,wc,entry,F] using h₁
  have h₂ := count_bits e a b x [] [] F
  have h₃ := count_end e a b ((x.map some).reverse) [] (List.replicate x.length (some true)++F)
  have h₄ := restore_first e a b x [] [] (V,none,[]) rfl
  have h₅ := copy_bits e a b x [none] [none] V
  have h₆ := restore_second e a b x [none] [] ((x.map some).reverse++V,none,[]) rfl
  simp only [wc,List.append_nil,List.head?_nil,Option.getD_none,List.tail_nil,
    List.head?_cons,Option.getD_some,List.tail_cons] at h₂ h₄ h₅ h₆
  have h := executes_trans h₁' (executes_trans h₂ (executes_trans h₃
    (executes_trans h₄ (executes_trans h₅ h₆))))
  convert h using 1
  · omega
  · simp [body,wc,V,F,List.map_append,List.reverse_append,List.append_assoc]

theorem through_beta (e a b : Nat) (x : Word) :
    Quiet (program e a b) (initial x) (2*e+8*x.length+2*b+10)
      (wc (addr e a b "exp") [none] (x.map some++[none])
        ((((body e x++List.replicate b true).map some).reverse),none,[])) := by
  have h₁ := through_copy e a b x
  have h₂ := emits e a b "beta" (List.replicate b true) "exp"
    ([none],(x.map some++[none]).head?.getD none,(x.map some++[none]).tail)
    ((body e x).map some).reverse
    (by intro z hz; simp only [nodes,List.mem_append]; exact Or.inl (Or.inl (Or.inr hz)))
    (reg e a b "exp" (by decide) (by decide))
  have h₂' : Quiet (program e a b)
      (wc (addr e a b (if b=0 then "exp" else "beta0")) [none] (x.map some++[none])
        (((body e x).map some).reverse,none,[])) (2*b)
      (wc (addr e a b "exp") [none] (x.map some++[none])
        ((((body e x++List.replicate b true).map some).reverse),none,[])) := by
    by_cases hb : b=0 <;>
      simpa [wc,hb,List.replicate_eq_nil_iff,List.map_append,List.reverse_append] using h₂
  convert executes_trans h₁ h₂' using 1
  omega

theorem packet_eq (e a b : Nat) (x : Word) :
    body e x++List.replicate b true++List.replicate (a*x.length) true++[false]=
      PNP.BoundedAcceptance.encode e x (a*x.length+b) := by
  simp only [body,front,PNP.BoundedAcceptance.encode,PNP.OracleCircuit.unary,
    List.append_assoc,List.cons_append,List.nil_append]
  rw [show List.replicate (a*x.length+b) true=
    List.replicate b true++List.replicate (a*x.length) true by rw [Nat.add_comm,List.replicate_add]]
  simp only [List.append_assoc]

 theorem packet_length (e a b : Nat) (x : Word) :
    (PNP.BoundedAcceptance.encode e x (a*x.length+b)).length=e+(a+2)*x.length+b+4 := by
  simp only [PNP.BoundedAcceptance.encode,PNP.OracleCircuit.unary,List.length_cons,
    List.length_append,List.length_replicate,List.length_nil]
  ring

/-- All query cells are prepared by actual one-cell operations, before the sole
oracle instruction is reached. -/
theorem prepares (e a b : Nat) (x : Word) :
    Quiet (program e a b) (initial x) (cost e a b x.length-2)
      (qc (addr e a b "ask") ((x.map some).reverse++[none],none,[]) [none]
        ((PNP.BoundedAcceptance.encode e x (a*x.length+b)).map some++[none])) := by
  let V := ((body e x++List.replicate b true).map some).reverse
  let Q := List.replicate (a*x.length) (some true)++V
  let packet := PNP.BoundedAcceptance.encode e x (a*x.length+b)
  have h₁ := through_beta e a b x
  have h₂ := exponent_scan e a b x [none] [none] V
  have h₃ := exp_end e a b ((x.map some).reverse++[none]) [] Q
  have hp : some false::Q=(packet.map some).reverse := by
    dsimp only [packet]
    rw [← packet_eq e a b x]
    simp [Q,V,List.map_append,List.reverse_append,List.append_assoc]
    rw [← List.append_assoc,List.replicate_append_replicate,Nat.add_comm]
  have h₄ := query_restore e a b packet ((x.map some).reverse++[none],none,[])
  have h₃' : Quiet (program e a b)
      (wc (addr e a b "exp") ((x.map some).reverse++[none]) [none] (Q,none,[])) 2
      (addr e a b "queryBack",((x.map some).reverse++[none],none,[]),((packet.map some).reverse,none,[])) := by
    simpa only [wc,List.head?_cons,Option.getD_some,List.tail_cons,hp] using h₃
  have h := executes_trans h₁ (executes_trans h₂ (executes_trans h₃' h₄))
  convert h using 1
  dsimp [packet]
  rw [packet_length]
  unfold cost
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

end PNP.OracleOneQueryConstruction
