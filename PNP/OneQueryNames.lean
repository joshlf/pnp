import PNP.OneQueryCandidate
import Std.Data.String.ToNat

/-! Decimal-indexed labels used by the literal one-query constructor are
unambiguous, including their intermediate right-move labels. -/
namespace PNP.OneQueryNames
open PNP.OneQueryCandidate
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

inductive Family where
  | front | beta | exponent
  deriving DecidableEq

def stem : Family → String
  | .front => "prefix"
  | .beta => "beta"
  | .exponent => "exp"

def indexed (f : Family) (i : Nat) (r : Bool) : String :=
  stem f ++ toString i ++ if r then "R" else ""

theorem repr_ne_R (i j : Nat) : Nat.repr i≠Nat.repr j++"R" := by
  intro he
  have hn := (String.isNat_iff.mp (Nat.isNat_repr i)).2.1
  have hr : 'R'∈(Nat.repr i).toList := by rw [he]; simp
  have h := hn 'R' hr
  simp at h

theorem indexed_same (f : Family) (i j : Nat) (r s : Bool) :
    indexed f i r=indexed f j s ↔ i=j ∧ r=s := by
  cases r <;> cases s <;>
    simp [indexed,String.append_assoc,repr_ne_R,
      Ne.symm (repr_ne_R j i),Nat.repr_inj]

theorem indexed_family (f g : Family) (i j : Nat) (r s : Bool)
    (h : indexed f i r=indexed g j s) : f=g := by
  cases f <;> cases g <;> try rfl
  all_goals
    have hh := congrArg String.toList h
    simp [indexed,stem,String.toList_append,String.reduceToList] at hh

theorem indexed_injective : Function.Injective (fun z : Family×Nat×Bool => indexed z.1 z.2.1 z.2.2) := by
  rintro ⟨f,i,r⟩ ⟨g,j,s⟩ h
  have hf := indexed_family f g i j r s h
  subst g
  obtain ⟨rfl,rfl⟩ := (indexed_same f i j r s).mp h
  rfl

def fixed : List String :=
  ["count","countQR","countWR","countEndR","restore1","restore1Scan",
   "copy","copyQR","copyWR","restore2Scan","exp","expWR",
   "expEndR","queryBack","queryBackScan","ask","false","true","halt"]

theorem indexed_not_fixed (f : Family) (i : Nat) (r : Bool) : indexed f i r∉fixed := by
  intro h
  simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals
    have hh := congrArg String.toList h
    cases f <;> cases r <;>
      simp [indexed,stem,String.toList_append,String.reduceToList] at hh
  all_goals
    cases hdig : Nat.toDigits 10 i with
    | nil => exact False.elim (Nat.toDigits_ne_nil hdig)
    | cons c cs =>
      have hc : c.isDigit := Nat.isDigit_of_mem_toDigits (by decide : 0<10)
        (by decide : 10≤10) (by rw [hdig]; simp)
      simp only [hdig,List.cons_append,List.cons.injEq] at hh
      rcases hh with ⟨rfl,_⟩
      contradiction

 theorem fixed_nodup : fixed.Nodup := by decide

end PNP.OneQueryNames
