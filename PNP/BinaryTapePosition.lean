import PNP.BinaryTapeResources

/-!
Signed physical head coordinates for `BinaryMachine` move/write semantics.

In `TapeData`, the left tape is stored as a finite list whose length saturates at
zero when a left move extends past an empty left side. Requiring equal finite
`span` before and after a transition rules out that hidden left-boundary extension,
so the change in `t.1.length` equals the exact signed head displacement (`-1`, `0`,
or `+1`). This module packages that invariant as `motionStep` for tracking signed
head positions relative to a fixed anchor.
-/
namespace PNP.BinaryTapePosition
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.BinaryTapeResources (span)

/-- Signed head displacement for a single `BinaryMachine` opcode: `-1` for move
left (opcode `1`), `+1` for move right (opcode `2`), and `0` for all other
opcodes (writes, halt, or invalid codes). -/
def direction (op : Nat) : Int := if op=1 then -1 else if op=2 then 1 else 0

/-- Signed head displacement of the instruction looked up at configuration `c`
in program `p`, defaulting to `0` when no instruction row/cell is present. -/
def displacement (p : Program) (c : Config) : Int :=
  ((lookup p c.1 c.2.2.1).map (fun ins => direction ins.2)).getD 0

/-- Advance a `(Config, Int)` pair by one `step p`, updating the signed head
coordinate by `displacement p c.1` without saturating at zero. -/
def motionStep (p : Program) (c : Config × Int) : Option (Config × Int) :=
  (step p c.1).map (fun d => (d,c.2+displacement p c.1))

/-- A span-preserving `action` changes the finite left-list length by exactly
`direction op`. The hypothesis `hspan : span u = span t` excludes a left move on
an empty left list (which would grow `span` by `1` while keeping `u.1.length = 0`). -/
theorem action_position (op : Nat) (t u : TapeData)
    (ha : action op t=some u) (hspan : span u=span t) :
    (u.1.length : Int)=(t.1.length : Int)+direction op := by
  unfold action at ha
  split at ha
  next hop =>
    cases Option.some.inj ha
    obtain ⟨l,a,r⟩ := t
    cases l with
    | nil => simp [span,left] at hspan
    | cons b l => simp [left,direction,hop]
  next hop =>
    split at ha
    next hop₂ =>
      cases Option.some.inj ha
      simp [right,direction,hop₂]
    next hop₂ =>
      split at ha
      next => cases Option.some.inj ha; simp [write,direction,hop,hop₂]
      next =>
        split at ha
        next => cases Option.some.inj ha; simp [write,direction,hop,hop₂]
        next =>
          split at ha
          next => cases Option.some.inj ha; simp [write,direction,hop,hop₂]
          next => simp at ha

/-- Lift `action_position` to one `step p` transition: equal finite spans rule
out hidden left underflow, so the change in left-list length equals the signed
head displacement `displacement p c`. -/
theorem step_position (p : Program) (c d : Config) (hs : step p c=some d)
    (hspan : span d.2=span c.2) :
    (d.2.1.length : Int)=(c.2.1.length : Int)+displacement p c := by
  unfold step at hs
  obtain ⟨ins,hl,hs⟩ := Option.bind_eq_some_iff.mp hs
  split at hs
  next =>
    obtain ⟨t,ht,he⟩ := Option.map_eq_some_iff.mp hs
    cases he
    simpa only [displacement,hl,Option.map_some,Option.getD_some] using
      action_position ins.2 c.2 t ht hspan
  next => simp at hs

/-- Express a span-preserving transition in `motionStep` coordinates anchored at
`anchor`: the signed offset `c.2.1.length - anchor` advances to
`d.2.1.length - anchor`. -/
theorem step_at (p : Program) (c d : Config) (anchor : Nat)
    (hs : step p c=some d) (hspan : span d.2=span c.2) :
    motionStep p (c,(c.2.1.length : Int)-anchor)=
      some (d,(d.2.1.length : Int)-anchor) := by
  have h := step_position p c d hs hspan
  simp only [motionStep,hs,Option.map_some]
  congr 2
  omega

end PNP.BinaryTapePosition
