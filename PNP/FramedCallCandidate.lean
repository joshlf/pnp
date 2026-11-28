import PNP.BinaryExternalDecider
import PNP.CodedTableMachine
import PNP.BinarySubroutineComposition

/-! UNVERIFIED CANDIDATE against joshlf/pnp
43fdd4b25c6793a6782b83df1d331c17a4668159.
No execution theorem is asserted. -/
namespace PNP.FramedCallCandidate
open PNP.BinaryMachine

/-- Single state row of a `BinaryMachine.Program` (three instructions indexed by `none`, `some false`, `some true`). -/
abbrev Row := List Instruction
/-- Constant state row executing `(q, op)` regardless of the symbol under the tape head. -/
def same (q op : Nat) : Row := [(q,op),(q,op),(q,op)]
/-- Unreachable placeholder halt instruction filling unused cells in helper rows. -/
def bad : Instruction := (0,0)

/-- State index of compiled source state `q` inside a framed call program (placed after the 4-state entry prefix). -/
def source (q : Nat) : Nat := 4+q
/-- State index of the `i`-th (`i < 4`) two-cell stride movement helper for source state `q` of `p`. -/
def helper (p : Program) (q i : Nat) : Nat :=
  4+p.length+4*q+i

/-- Starting state index of the 13-state frame cleanup block for return Boolean `b`. -/
def cleanup (p : Program) (b : Bool) : Nat :=
  4+5*p.length+13*(if b then 1 else 0)

/-- Final caller-installed exit state index reached after framed cleanup finishes with result `b`. -/
def exit (p : Program) (b : Bool) : Nat := cleanup p b+12

/-- Translates one `BinaryMachine` instruction of `p` at `(q, s)` into the double-spaced framed representation (routing halts to `cleanup` and moves through `helper`). -/
def compileInstruction (p : Program) (q : Nat)
    (s : Symbol) : Instruction :=
  match lookup p q s with
  | none => (cleanup p false,2)
  | some (next,op) =>
    if op=0 then (cleanup p (decide (s=some true)),2)
    else if next<p.length ∧ 1≤op ∧ op≤5 then
      if op=1 then (helper p next 0,1)
      else if op=2 then (helper p next 2,2)
      else (source next,op)
    else (cleanup p false,2)

/-- Locate the first marked input cell beyond the left guard. -/
def «prefix» : Program :=
  [same 1 2, [bad,bad,(2,2)], same 3 2,
   [(2,2),(4,1),bad]]

/-- Four-state helper gadget performing the second cell step of a double-spaced left or right move into `source q`. -/
def helperRows (p : Program) (q : Nat) : Program :=
  [[(helper p q 1,4),(helper p q 1,4),bad],
   same (source q) 1,
   same (helper p q 3) 2,
   same (helper p q 0) 2]

/-- Erase the visited interval and return to the caller marker. -/
def cleanupRows (p : Program) (b : Bool)
    (exitRow : Row) : Program :=
  let k := cleanup p b
  [[(k+2,2),(k+1,1),(k+2,2)],
   same k 1, same (k+3) 2,
   [(k+9,1),(k+4,3),bad],
   same (k+5) 1, same (k+6) 3,
   same (k+7) 2, same (k+8) 2, same (k+3) 2,
   same (k+10) 1,
   [(k+9,1),bad,(k+11,1)],
   same (k+12) (if b then 5 else 4),
   exitRow]

/-- Compiles `BinaryMachine.Program` `p` into a framed subroutine that preserves exterior tape contents and installs `falseRow`/`trueRow` at its two exit states. -/
def compile (p : Program) (falseRow trueRow : Row) : Program :=
  «prefix» ++
  (List.range p.length).map (fun q =>
    [compileInstruction p q none,
     compileInstruction p q (some false),
     compileInstruction p q (some true)]) ++
  (List.range p.length).flatMap (helperRows p) ++
  cleanupRows p false falseRow ++
  cleanupRows p true trueRow

/-- Encodes input word `x` in double-spaced framed format (`[a, some false]` per cell, or `[none, some false]` for `[]`). -/
def markedInput : Word → List Symbol
  | [] => [none,some false]
  | x@(_::_) => x.flatMap (fun b => [some b,some false])

/-- Entry tape configuration for a framed call with `H`-cell left/right blank padding, double-spaced `markedInput x`, and exterior tape `(L, old, R)`. -/
def prepared (H : Nat) (x : Word) (old : Symbol)
    (L R : List Symbol) : Config :=
  (0,L,old,[some true] ++ List.replicate (2*H) none ++
    markedInput x ++ List.replicate (2*(H+1)) none ++ R)

/-- Exit tape configuration after a framed call of `p` on `x` completes with result `b`, restoring `(L, R)` and blanking the scratch frame. -/
def finished (p : Program) (H : Nat) (x : Word) (b : Bool)
    (L R : List Symbol) : Config :=
  (exit p b,L,some b,[some true] ++
    List.replicate (2*(2*H+max x.length 1+1)) none ++ R)

/-- Proposed contract, not a theorem. The source run must halt within H. -/
def IntendedReturn : Prop :=
  ∀ (p : Program) (fr tr : Row) (x : Word) (H t : Nat)
      (c : Config) (old : Symbol) (L R : List Symbol),
    0<p.length → t≤H →
    PNP.ClockedSearch.Executes (step p) (initial x) t c →
    step p c=none →
    ∃ k, k≤20*(H+x.length+2) ∧
      PNP.ClockedSearch.Executes (step (compile p fr tr))
        (prepared H x old L R) k
        (finished p H x
          (decide (haltOutput p c=some true)) L R)

/-- Composed `BinaryMachine.Program` that runs the baseline decider and, on rejection, runs the finite-support table machine for `S` to decide their union. -/
noncomputable def unionProgram (S : List Word) : Program :=
  let b := PNP.ExternalInitializerCandidate.baselineProgram
  let f := decodeProgram (PNP.CodedTableMachine.tableCode S)
  [[(1,3),(1,4),(1+b.length,5)]] ++
  PNP.BinarySubroutineComposition.relocate 1 b ++
  PNP.BinarySubroutineComposition.relocate (1+b.length) f

end PNP.FramedCallCandidate
