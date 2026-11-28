import PNP.BinaryFramedUnion

/-!
# Fixed-Capacity Reusable Framed-Call Workspace (`PNP.BinaryFramedCapacity`)

This module packages `BinaryFramedUnion.common_guard` into a fixed-width
reusable call region (`callRegion H N x` and `clearedRegion H N`, both of exact
length `1 + 2 * (2 * H + max N 1 + 1)`) for every query `x` of length `≤ N`:

- Unused query capacity `2 * (max N 1 - max x.length 1)` is absorbed literally
  as additional right-side blanks (`prepared_eq`, `finished_eq`, exact list
  equality without tape quotienting).
- `fixed_capacity` and `actual_moves` prove that for any finite override set
  `S` of `true`-prefixed words and any query `x` with `x.length ≤ N`, the
  compiled `unionProgram S` writes the oracle answer at the return anchor and
  clears the entire fixed-capacity region to `clearedRegion (guard N) N` within
  `20 * (guard N + N + 2)` physical `TM0` steps.

**Scope boundary:** This module proves frame-preserving execution and cleanup
from an *already prepared* layout `prepared (guard N) N x old L R`; it is not a
loader and does not supply physical query copying or workspace setup.
-/
namespace PNP.BinaryFramedCapacity
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.FramedCallCandidate (Row compile unionProgram markedInput)
set_option maxHeartbeats 1000000

/-- Common source-step guard `2^(5 * N + 19)` sufficient for `unionProgram S`
on every query of length at most `N`. -/
def guard (N : Nat) : Nat := 2^(5*N+19)

/-- Fixed-width right-of-anchor workspace for query `x` (`x.length ≤ N`):
return marker `some true`, `2 * H` left-guard blanks, `markedInput x`, and
right-guard blanks including the unused query capacity. -/
def callRegion (H N : Nat) (x : Word) : List Symbol :=
  [some true]++List.replicate (2*H) none++markedInput x++
    List.replicate (2*(H+1+max N 1-max x.length 1)) none

/-- Post-cleanup fixed-width workspace depending only on `H` and capacity `N`:
the preserved `some true` return marker followed by `2 * (2 * H + max N 1 + 1)`
blanks. -/
def clearedRegion (H N : Nat) : List Symbol :=
  [some true]++List.replicate (2*(2*H+max N 1+1)) none

/-- Entry configuration at state `0` with result cell `old`, exterior frames
`L, R`, and fixed-capacity workspace `callRegion H N x`. -/
def prepared (H N : Nat) (x : Word) (old : Symbol) (L R : List Symbol) : Config :=
  (0,L,old,callRegion H N x++R)

/-- Exit configuration at caller exit row `exit p answer` with result cell
overwritten by `some answer`, exterior frames `L, R` intact, and
`clearedRegion H N` on the right. -/
def finished (p : Program) (H N : Nat) (answer : Bool) (L R : List Symbol) : Config :=
  (PNP.FramedCallCandidate.exit p answer,L,some answer,clearedRegion H N++R)

/-- `markedInput x` occupies `2 * max x.length 1` cells (the empty query still
takes one marked blank data/marker pair). -/
theorem marked_length (x : Word) : (markedInput x).length=2*max x.length 1 := by
  rw [PNP.FramedCallLayout.marked_input,List.length_append,
    PNP.FramedCallLayout.pairs_length,PNP.FramedCallLayout.pairs_length]
  cases x with
  | nil => rfl
  | cons b xs => simp [initial]; omega

/-- For any `x.length ≤ N`, `callRegion H N x` has fixed length
`1 + 2 * (2 * H + max N 1 + 1)` independent of `x`. -/
theorem callRegion_length (H N : Nat) (x : Word) (hx : x.length≤N) :
    (callRegion H N x).length=1+2*(2*H+max N 1+1) := by
  have hm : max x.length 1≤max N 1 := max_le_max hx le_rfl
  simp only [callRegion,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate,marked_length]
  omega

/-- `clearedRegion H N` has the exact same fixed length
`1 + 2 * (2 * H + max N 1 + 1)` as `callRegion H N x`. -/
theorem clearedRegion_length (H N : Nat) :
    (clearedRegion H N).length=1+2*(2*H+max N 1+1) := by
  simp only [clearedRegion,List.length_append,List.length_cons,List.length_nil,List.length_replicate]

/-- Literal list-equality reframing moving unused query blanks between
`callRegion H N x` and the right frame `R` (no tape quotienting or head move). -/
theorem prepared_eq (H N : Nat) (x : Word) (hx : x.length≤N)
    (old : Symbol) (L R : List Symbol) :
    prepared H N x old L R=PNP.FramedCallCandidate.prepared H x old L
      (List.replicate (2*(max N 1-max x.length 1)) none++R) := by
  have hm : max x.length 1≤max N 1 := max_le_max hx le_rfl
  have he : 2*(H+1+max N 1-max x.length 1)=
      2*(H+1)+2*(max N 1-max x.length 1) := by omega
  simp only [prepared,callRegion,PNP.FramedCallCandidate.prepared,he,
    List.replicate_add,List.append_assoc]

/-- Absorbs the reframed unused query blanks back into `clearedRegion H N` upon
return. -/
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

/-- Fixed-capacity returning call theorem for `unionProgram S`: for every
query `x` with `x.length ≤ N`, returns the exact finite-oracle answer and
clears the entire `clearedRegion (guard N) N` within `20 * (guard N + N + 2)`
steps, with arbitrary caller exit rows `fr, tr` and exterior frames `L, R`. -/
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

/-- Lifts `fixed_capacity` directly to Mathlib's `Turing.TM0.step` semantics. -/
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
