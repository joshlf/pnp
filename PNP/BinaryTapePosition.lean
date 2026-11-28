import PNP.BinaryTapeResources

/-! Signed physical head coordinates for the existing move/write semantics.
A move beyond an empty finite zipper side cannot be hidden by its truncated
natural-number length: fixed span explicitly excludes that extension. -/
namespace PNP.BinaryTapePosition
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.BinaryTapeResources (span)

def direction (op : Nat) : Int := if op=1 then -1 else if op=2 then 1 else 0

def displacement (p : Program) (c : Config) : Int :=
  ((lookup p c.1 c.2.2.1).map (fun ins => direction ins.2)).getD 0

/-- Positions are updated by the actual instruction, without saturating at zero. -/
def motionStep (p : Program) (c : Config × Int) : Option (Config × Int) :=
  (step p c.1).map (fun d => (d,c.2+displacement p c.1))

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

/-- Equal finite spans rule out hidden left underflow, so the difference of
left-list lengths is exactly the signed physical head displacement. -/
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

theorem step_at (p : Program) (c d : Config) (anchor : Nat)
    (hs : step p c=some d) (hspan : span d.2=span c.2) :
    motionStep p (c,(c.2.1.length : Int)-anchor)=
      some (d,(d.2.1.length : Int)-anchor) := by
  have h := step_position p c d hs hspan
  simp only [motionStep,hs,Option.map_some]
  congr 2
  omega

end PNP.BinaryTapePosition
