import PNP.OracleOneQueryRows
import PNP.OracleOneQueryLoops

/-! Actual emitted constants and exponent multiplication by repeated charged
writes in the literal one-query constructor. -/
namespace PNP.OracleOneQueryEmit
open PNP.OneQueryCandidate PNP.OneQueryTableFacts PNP.OracleOneQueryRows
open PNP.OracleTapeMachine PNP.OracleOneQueryCore PNP.OracleOneQueryLoops
open PNP.BinaryMachine (Word)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Every installed emitter writes its exact word and advances over each bit.
The empty word performs no transitions and starts at its continuation. -/
theorem emits (e a b : Nat) (name : String) (xs : Word) (out : String) (W : Tape) (V : List Symbol)
    (hsub : ∀ z∈emit name xs out,z∈nodes e a b)
    (hout : addr e a b out<(program e a b).length) :
    Quiet (program e a b)
      ((if xs=[] then addr e a b out else addr e a b (name++"0")),W,(V,none,[]))
      (2*xs.length)
      (addr e a b out,W,((xs.map some).reverse++V,none,[])) := by
  apply emit_word (program e a b) (fun i => addr e a b (name++toString i))
    (fun i => addr e a b (name++toString i++"R")) (addr e a b out) xs W V
  · intro i hi l r
    exact jump_lookup e a b _ _ _ (hsub _ (emit_write_mem name xs out i hi)) W (l,none,r)
  · intro i hi l s r
    have h := jump_lookup e a b _ _ _ (hsub _ (emit_move_mem name xs out i hi)) W (l,s,r)
    by_cases he : i+1=xs.length <;> simpa only [he,↓reduceIte] using h
  · intro i hi
    exact jump_range e a b _ _ _ (hsub _ (emit_write_mem name xs out i hi))
  · intro i hi
    exact jump_range e a b _ _ _ (hsub _ (emit_move_mem name xs out i hi))
  · exact hout

@[simp] private theorem exp_zero : "exp"++Nat.repr 0++"R"="exp0R" := by decide
@[simp] private theorem exp_one : "exp"++Nat.repr 1="exp1" := by decide

private def wr (e a b i : Nat) : Nat :=
  addr e a b (if i=0 then "exp" else "exp"++toString i)
private def mv (e a b i : Nat) : Nat := addr e a b ("exp"++toString i++"R")

private theorem zero_move_mem (e a b : Nat) (ha : a≠0) :
    jump "exp0R" (if a=1 then "expWR" else "exp1") 7∈nodes e a b := by
  simp [nodes,ha]

private theorem write_mem (e a b i : Nat) (hpos : 0<i) (hi : i<a) :
    jump ("exp"++toString i) ("exp"++toString i++"R") 10∈nodes e a b :=
  exponent_pair_mem e a b i hpos hi _ List.mem_cons_self

private theorem move_mem (e a b i : Nat) (hpos : 0<i) (hi : i<a) :
    jump ("exp"++toString i++"R")
      (if i+1=a then "expWR" else "exp"++toString (i+1)) 7∈nodes e a b :=
  exponent_pair_mem e a b i hpos hi _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem write_lookup (e a b i : Nat) (ha : 0<a) (hi : i<a)
    (bit : Bool) (L R l r : List Symbol) :
    lookup (program e a b) (wr e a b i,(L,some bit,R),(l,none,r))=
      some (mv e a b i,mv e a b i,10) := by
  by_cases hz : i=0
  · subst i
    simpa [wr,mv,show a≠0 by omega] using lookup_exp e a b (L,some bit,R) (l,none,r)
  · simpa only [wr,mv,hz,↓reduceIte] using
      jump_lookup e a b _ _ _ (write_mem e a b i (by omega) hi) (L,some bit,R) (l,none,r)

private theorem move_lookup (e a b i : Nat) (ha : 0<a) (hi : i<a) (W : Tape) (l r : List Symbol) (s : Symbol) :
    lookup (program e a b) (mv e a b i,W,(l,s,r))=
      some ((if i+1=a then addr e a b "expWR" else wr e a b (i+1)),
        (if i+1=a then addr e a b "expWR" else wr e a b (i+1)),7) := by
  by_cases hz : i=0
  · subst i
    have h := jump_lookup e a b _ _ _ (zero_move_mem e a b (by omega)) W (l,s,r)
    by_cases he : a=1 <;> simpa [wr,mv,he,eq_comm] using h
  · have h := jump_lookup e a b _ _ _ (move_mem e a b i (by omega) hi) W (l,s,r)
    by_cases he : i+1=a <;> simpa [wr,mv,he] using h

private theorem write_range (e a b i : Nat) (hi : i<a) : wr e a b i<(program e a b).length := by
  by_cases hz : i=0
  · simp only [wr,hz,↓reduceIte]
    exact static_range e a b "exp" (by decide) (by simp)
  · simpa only [wr,hz,↓reduceIte] using jump_range e a b _ _ _ (write_mem e a b i (by omega) hi)

private theorem move_range (e a b i : Nat) (ha : 0<a) (hi : i<a) : mv e a b i<(program e a b).length := by
  by_cases hz : i=0
  · subst i
    exact jump_range e a b _ _ _ (zero_move_mem e a b (by omega))
  · exact jump_range e a b _ _ _ (move_mem e a b i (by omega) hi)

/-- One input bit causes exactly a unary exponent bits to be physically
written, followed by one charged input-head movement. -/
theorem exponent_bit (e a b : Nat) (ha : 0<a) (bit : Bool) (L R V : List Symbol) :
    Quiet (program e a b) (addr e a b "exp",(L,some bit,R),(V,none,[])) (2*a+1)
      (addr e a b "exp",PNP.BinaryMachine.right (L,some bit,R),
        (List.replicate a (some true)++V,none,[])) := by
  have h := emit_advance (program e a b) (addr e a b "exp") (wr e a b) (mv e a b)
    (addr e a b "expWR") a ha rfl bit L R V
    (fun i hi l r => write_lookup e a b i ha hi bit L R l r)
    (fun i hi l s r => move_lookup e a b i ha hi (L,some bit,R) l r s)
    (fun i hi => write_range e a b i hi) (fun i hi => move_range e a b i ha hi)
    (static_range e a b "expWR" (by decide) (by intro _; omega))
    (jump_lookup e a b "expWR" "exp" 2 (by simp [nodes,show a≠0 by omega]) _ _)
  simpa only [List.reverse_replicate] using h

/-- A complete physical input scan appends a·|x| ones. Multiplication is the
proved count of repeated fixed finite-control operations, not an instruction. -/
theorem exponent_scan (e a b : Nat) (xs : Word) (L R V : List Symbol) :
    Quiet (program e a b)
      (wc (addr e a b "exp") L (xs.map some++R) (V,none,[])) ((2*a+1)*xs.length)
      (wc (addr e a b "exp") ((xs.map some).reverse++L) R
        (List.replicate (a*xs.length) (some true)++V,none,[])) := by
  by_cases ha : a=0
  · subst a
    have h := skip_word (program e 0 b) (addr e 0 b "exp") xs L R V
      (by intro bit l r v; simpa using lookup_exp e 0 b (l,some bit,r) (v,none,[]))
      (static_range e 0 b "exp" (by decide) (by simp))
    simpa using h
  · exact process_repeated (program e a b) (addr e a b "exp") a xs L R V
      (fun bit l r v => exponent_bit e a b (by omega) bit l r v)

end PNP.OracleOneQueryEmit
