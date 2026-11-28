import PNP.IndexedBoolReaderConfinement
import PNP.IndexedBoolReaderPosition

/-! Every visited head position in the literal reader, measured from its anchor.
The signed-coordinate semantics counts the direction of each actual instruction. -/
namespace PNP.IndexedBoolReaderPhysical
open PNP.BinaryMachine PNP.ClockedSearch PNP.IndexedBoolReaderCandidate
open PNP.BinaryTapePosition PNP.IndexedBoolReaderConfinementCore
open PNP.IndexedBoolReaderConfinement

/-- The complete reader physically returns to coordinate zero after its exact
number of moves/writes, with its entire prepared tape restored. -/
theorem returns_at_anchor (ar fr tr : Row) (i : Nat) (xs : Word) (L R : List Symbol) :
    Executes (motionStep (programWithExits ar fr tr))
      (IndexedBoolReaderCandidate.initial i xs L R,0) (cost i xs.length)
      (IndexedBoolReaderCandidate.final i xs L R,0) := by
  simpa only [IndexedBoolReaderCandidate.initial,IndexedBoolReaderCandidate.final,tapeData,
    Int.sub_self] using (intended_read_confined ar fr tr i xs L R).motion_trace L.length

/-- Every actual prefix, not merely the restored endpoint, stays in range and
preserves the explicit finite tape segment. -/
theorem prefix_bounds (ar fr tr : Row) (i : Nat) (xs : Word) (L R : List Symbol)
    {s : Nat} {c : Config} (hs : s≤cost i xs.length)
    (he : Executes (step (programWithExits ar fr tr))
      (IndexedBoolReaderCandidate.initial i xs L R) s c) :
    Bounds L.length (L.length+i+3+min i xs.length) c ∧
      PNP.BinaryTapeResources.span c.2=
        PNP.BinaryTapeResources.span (IndexedBoolReaderCandidate.initial i xs L R).2 :=
  (intended_read_confined ar fr tr i xs L R).prefix_bounds hs he

/-- Signed physical positions remain from zero through I+3+min(I,length),
including the empty-left-frame case where an illicit left move would be -1. -/
theorem physical_prefix (ar fr tr : Row) (i : Nat) (xs : Word) (L R : List Symbol)
    {s : Nat} {c : Config} {z : Int} (hs : s≤cost i xs.length)
    (he : Executes (motionStep (programWithExits ar fr tr))
      (IndexedBoolReaderCandidate.initial i xs L R,0) s (c,z)) :
    0≤z ∧ z≤(i+3+min i xs.length : Nat) := by
  have h := (intended_read_confined ar fr tr i xs L R).motion_prefix L.length hs
    (by simpa only [IndexedBoolReaderCandidate.initial,tapeData,Int.sub_self] using he)
  simp only [Nat.cast_add,Nat.cast_ofNat] at h ⊢
  omega

/-- The first right-frame cell has position I+length+4. Neither exterior frame
is visited before return; the designated result cell is the leftmost visit. -/
theorem exterior_not_visited (ar fr tr : Row) (i : Nat) (xs : Word) (L R : List Symbol)
    {s : Nat} {c : Config} {z : Int} (hs : s≤cost i xs.length)
    (he : Executes (motionStep (programWithExits ar fr tr))
      (IndexedBoolReaderCandidate.initial i xs L R,0) s (c,z)) :
    0≤z ∧ z<(i+xs.length+4 : Nat) := by
  obtain ⟨hl,hh⟩ := physical_prefix ar fr tr i xs L R hs he
  have hk := Nat.min_le_right i xs.length
  exact ⟨hl,by omega⟩

end PNP.IndexedBoolReaderPhysical
