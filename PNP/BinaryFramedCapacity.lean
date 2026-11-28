import PNP.BinaryFramedUnion

/-! A fixed-capacity reusable call area for queries of bounded length. This is
literal frame-preserving cleanup of an already prepared layout, not a loader:
no physical query copying, workspace preparation, or long-distance travel is
supplied by choosing additional preserved blank cells in the right frame. -/
namespace PNP.BinaryFramedCapacity
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.FramedCallCandidate (Row compile unionProgram markedInput)
set_option maxHeartbeats 1000000

/-- The common source-time guard for all queries of length at most N. -/
def guard (N : Nat) : Nat := 2^(5*N+19)

/-- The region to the right of the result cell, including its true return marker.
Unused query capacity is part of the physical right blank guard. -/
def callRegion (H N : Nat) (x : Word) : List Symbol :=
  [some true]++List.replicate (2*H) none++markedInput x++
    List.replicate (2*(H+1+max N 1-max x.length 1)) none

/-- The cleared region depends only on H and the common length capacity N. -/
def clearedRegion (H N : Nat) : List Symbol :=
  [some true]++List.replicate (2*(2*H+max N 1+1)) none

def prepared (H N : Nat) (x : Word) (old : Symbol) (L R : List Symbol) : Config :=
  (0,L,old,callRegion H N x++R)

def finished (p : Program) (H N : Nat) (answer : Bool) (L R : List Symbol) : Config :=
  (PNP.FramedCallCandidate.exit p answer,L,some answer,clearedRegion H N++R)

/-- The empty query still occupies one marked blank data/marker pair. -/
theorem marked_length (x : Word) : (markedInput x).length=2*max x.length 1 := by
  rw [PNP.FramedCallLayout.marked_input,List.length_append,
    PNP.FramedCallLayout.pairs_length,PNP.FramedCallLayout.pairs_length]
  cases x with
  | nil => rfl
  | cons b xs => simp [initial]; omega

/-- Both the prepared and cleared workspace have this fixed physical capacity. -/
theorem callRegion_length (H N : Nat) (x : Word) (hx : x.length≤N) :
    (callRegion H N x).length=1+2*(2*H+max N 1+1) := by
  have hm : max x.length 1≤max N 1 := max_le_max hx le_rfl
  simp only [callRegion,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate,marked_length]
  omega

theorem clearedRegion_length (H N : Nat) :
    (clearedRegion H N).length=1+2*(2*H+max N 1+1) := by
  simp only [clearedRegion,List.length_append,List.length_cons,List.length_nil,List.length_replicate]

/-- Reframe only unused blank capacity. This is equality of finite lists,
without tape quotienting or a physical head movement. -/
theorem prepared_eq (H N : Nat) (x : Word) (hx : x.length≤N)
    (old : Symbol) (L R : List Symbol) :
    prepared H N x old L R=PNP.FramedCallCandidate.prepared H x old L
      (List.replicate (2*(max N 1-max x.length 1)) none++R) := by
  have hm : max x.length 1≤max N 1 := max_le_max hx le_rfl
  have he : 2*(H+1+max N 1-max x.length 1)=
      2*(H+1)+2*(max N 1-max x.length 1) := by omega
  simp only [prepared,callRegion,PNP.FramedCallCandidate.prepared,he,
    List.replicate_add,List.append_assoc]

/-- The returned blank area absorbs unused query capacity, yielding exactly
one fixed right region before the original arbitrary exterior frame. -/
theorem finished_eq (p : Program) (H N : Nat) (x : Word) (hx : x.length≤N)
    (answer : Bool) (L R : List Symbol) :
    PNP.FramedCallCandidate.finished p H x answer L
      (List.replicate (2*(max N 1-max x.length 1)) none++R)=finished p H N answer L R := by
  have hm : max x.length 1≤max N 1 := max_le_max hx le_rfl
  have he : 2*(2*H+max x.length 1+1)+2*(max N 1-max x.length 1)=
      2*(2*H+max N 1+1) := by omega
  have hp : List.replicate (2*(2*H+max x.length 1+1)) (none:Symbol)++
      (List.replicate (2*(max N 1-max x.length 1)) none++R)=
      List.replicate (2*(2*H+max N 1+1)) none++R := by
    rw [←List.append_assoc,←List.replicate_add,he]
  simp only [finished,clearedRegion,PNP.FramedCallCandidate.finished,List.append_assoc,hp]

/-- Every bounded-length query returns the union oracle answer, with its whole
fixed-capacity workspace cleared. Caller exit rows and both frames are literal;
the already prepared source area is the sole workspace precondition. -/
theorem fixed_capacity (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z)
    (fr tr : Row) (N : Nat) (x : Word) (hx : x.length≤N)
    (old : Symbol) (L R : List Symbol) :
    ∃ k≤20*(guard N+N+2),
      Executes (step (compile (unionProgram S) fr tr))
        (prepared (guard N) N x old L R) k
        (finished (unionProgram S) (guard N) N
          (PNP.OracleTapeMachine.finiteOracle PNP.BoundedAcceptance.baseline S x) L R) := by
  obtain ⟨k,hk,he⟩ := PNP.BinaryFramedUnion.common_guard S hS fr tr N x hx old L
    (List.replicate (2*(max N 1-max x.length 1)) none++R)
  refine ⟨k,?_,?_⟩
  · dsimp only [guard]
    exact hk.trans (Nat.mul_le_mul_left 20 (by omega))
  · rw [prepared_eq (guard N) N x hx old L R]
    rw [←finished_eq (unionProgram S) (guard N) N x hx]
    exact he

/-- The same literal fixed-capacity return in ordinary Mathlib TM0 semantics. -/
theorem actual_moves (S : List Word) (hS : ∀ q∈S,∃ z,q=true::z)
    (fr tr : Row) (N : Nat) (x : Word) (hx : x.length≤N)
    (old : Symbol) (L R : List Symbol) :
    ∃ k≤20*(guard N+N+2),
      Executes (Turing.TM0.step (machine (compile (unionProgram S) fr tr)))
        (toConfig (prepared (guard N) N x old L R)) k
        (toConfig (finished (unionProgram S) (guard N) N
          (PNP.OracleTapeMachine.finiteOracle PNP.BoundedAcceptance.baseline S x) L R)) := by
  obtain ⟨k,hk,he⟩ := fixed_capacity S hS fr tr N x hx old L R
  exact ⟨k,hk,executes_toTM0 _ he⟩

end PNP.BinaryFramedCapacity
