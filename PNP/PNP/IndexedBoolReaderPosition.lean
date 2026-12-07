import PNP.IndexedBoolReaderConfinementCore
import PNP.BinaryTapePosition

/-! Interpretation of bounded finite-zipper traces in signed physical head
coordinates. Position zero can be the caller's anchor, including an empty L. -/
namespace PNP.IndexedBoolReaderConfinementCore.Confined
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryTapePosition
variable {p : Program} {lo hi : Nat} {c d : Config} {t : Nat}

/-- Every certified move/write has the same signed physical displacement. -/
theorem motion_trace (h : Confined p lo hi c t d) (anchor : Nat) :
    Executes (motionStep p) (c,(c.2.1.length : Int)-anchor) t
      (d,(d.2.1.length : Int)-anchor) := by
  induction h with
  | refl c _ => exact Executes.refl _
  | next _ hs he _ ih => exact Executes.next (step_at p _ _ anchor hs he) ih

/-- All genuine signed-position prefixes remain within the certified bounds.
A hypothetical move left of an empty left frame would have position -1 and
cannot satisfy this theorem's lower bound at anchor zero. -/
theorem motion_prefix (h : Confined p lo hi c t d) (anchor : Nat)
    {k : Nat} {v : Config × Int} (hk : k≤t)
    (hv : Executes (motionStep p) (c,(c.2.1.length : Int)-anchor) k v) :
    v.2=(v.1.2.1.length : Int)-anchor ∧
      (lo : Int)-anchor≤v.2 ∧ v.2≤(hi : Int)-anchor := by
  induction h generalizing k v with
  | refl c hc =>
    have he : k=0 := by omega
    subst k
    cases hv
    dsimp only [Bounds] at hc
    exact ⟨rfl,by omega,by omega⟩
  | @next c c' d t hc hs he hr ih =>
    cases hv with
    | refl =>
      dsimp only [Bounds] at hc
      exact ⟨rfl,by omega,by omega⟩
    | @next _ v' v k hm hv =>
      have hh := step_at p c c' anchor hs he
      have hv' := Option.some.inj (hm.symm.trans hh)
      subst v'
      exact ih (by omega) hv

end PNP.IndexedBoolReaderConfinementCore.Confined
