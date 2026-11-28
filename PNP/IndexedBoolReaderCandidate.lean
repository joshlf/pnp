import PNP.BinaryMachine

/-!
UNVERIFIED CANDIDATE for joshlf/pnp
156403786a6b938344508a910db2643881448088.

This defines a 53-state physical reader and proposed execution contracts.
No execution theorem, axiom, or proof hole is asserted here.
-/
namespace PNP.IndexedBoolReaderCandidate
open PNP.BinaryMachine

/-- Single state row of a `BinaryMachine.Program` (three instructions indexed by `none`, `some false`, `some true`). -/
abbrev Row := List Instruction

/-- Sentinel instruction filling unreachable symbol entries in the indexed-reader state table. -/
def bad : Instruction := (52,6)
/-- Constant state row executing `(q, op)` regardless of the symbol under the tape head. -/
def same (q op : Nat) : Row := [(q,op),(q,op),(q,op)]

/-- From a moving-gap checkpoint, restore one index marker and move
one prefix bit back to the right. Base+11 is the caller-owned exit. -/
def restoreRows (base : Nat) (exitRow : Row) : Program :=
  [ [(base+1,1),bad,bad],
    [(base+2,1),(base+1,1),(base+1,1)],
    [(base+11,3),(base+3,5),(base+2,1)],
    same (base+4) 2,
    [(base+5,2),bad,(base+4,2)],
    [(base+6,1),(base+5,2),(base+5,2)],
    [bad,(base+7,2),(base+8,2)],
    [(base+9,4),bad,bad],
    [(base+9,5),bad,bad],
    same (base+10) 1,
    same base 3,
    exitRow ]

/-- The forward pass marks an index cell only after a bit was moved.
Thus an exhausted Boolean field never leaves an unmatched index marker. -/
def forwardRows : Program :=
  [ [(1,2),bad,bad],
    [(14,2),(1,2),(2,2)],
    [(3,2),bad,(2,2)],
    [(4,2),(3,2),(3,2)],
    [(16,1),(5,1),(6,1)],
    [(7,4),bad,bad],
    [(7,5),bad,bad],
    same 8 2,
    same 9 3,
    same 10 1,
    [(11,1),(10,1),(10,1)],
    [(12,2),(12,2),(11,1)],
    [bad,bad,(13,4)],
    [(1,2),(13,1),bad],
    [(15,2),(14,2),(14,2)],
    [(16,1),(28,1),(40,1)] ]

/-- Caller rows are reached but not executed by the intended trace.
27/39/51 mean absent/false/true. All standalone exits are empty. -/
def programWithExits (absentRow falseRow trueRow : Row) : Program :=
  forwardRows ++ restoreRows 16 absentRow ++ restoreRows 28 falseRow ++
    restoreRows 40 trueRow ++ [[]]

/-- Standalone indexed-reader `BinaryMachine.Program` with halting exit rows installed at all three outcome states. -/
def program : Program := programWithExits [] [] []
/-- Encodable natural-number program code for the standalone indexed reader `program`. -/
def code : Nat := Encodable.encode program

/-- Exit state index (`27`, `39`, or `51`) reached by the indexed reader for outcome `none`, `some false`, or `some true`. -/
def exit : Option Bool → Nat
  | none => 27
  | some false => 39
  | some true => 51

/-- Canonical tape layout holding unary `index`, double-blank separator, word `xs`, and exterior tape `(L, R)`. -/
def tapeData (index : Nat) (xs : Word) (L R : List Symbol) : TapeData :=
  (L,none,List.replicate index (some true) ++ [none,none] ++
    xs.map some ++ [none] ++ R)

/-- Initial configuration `(0, tapeData index xs L R)` starting the indexed Boolean reader. -/
def initial (index : Nat) (xs : Word) (L R : List Symbol) : Config :=
  (0,tapeData index xs L R)

/-- Final configuration after reading `xs[index]?`, leaving the entire tape restored and entering `exit (xs[index]?)`. -/
def final (index : Nat) (xs : Word) (L R : List Symbol) : Config :=
  (exit (xs[index]?),tapeData index xs L R)

/-- Exact step count of the indexed Boolean reader on index `index` and word length `length`. -/
def cost (index length : Nat) : Nat :=
  let k := min index length
  4*index*k+k*k+23*k+2*index+7

/-- Proposed exact physical execution, not a checked theorem. -/
def IntendedRead : Prop :=
  ∀ (absentRow falseRow trueRow : Row) (index : Nat) (xs : Word)
      (L R : List Symbol),
    PNP.ClockedSearch.Executes
      (step (programWithExits absentRow falseRow trueRow))
      (initial index xs L R) (cost index xs.length)
      (final index xs L R)

/-- Proposed physical bound, retaining the prepared unary-index cost. -/
def IntendedBound : Prop :=
  ∀ (index : Nat) (xs : Word),
    cost index xs.length ≤ 8*(index+2)^2

end PNP.IndexedBoolReaderCandidate
