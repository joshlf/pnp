import PNP.BinaryCounter

/-! Compact two-field unary records and generic counted scans. No reserved
padding is confused with operands: every record has exactly three delimiters. -/
namespace PNP.BinaryUnaryRecord
open PNP.BinaryMachine PNP.ClockedSearch

def record (q a b : Nat) (l r : List Symbol) : Config :=
  (q,l,none,List.replicate a (some true)++none::(List.replicate b (some true)++none::r))

def cursor (q : Nat) (l suffix : List Symbol) : Config :=
  (q,l,suffix.head?.getD none,suffix.tail)

def leftAt (q : Nat) (l : List Symbol) (bits : Word) (r : List Symbol) : Config :=
  match bits with
  | [] => (q,l,none,r)
  | b::bs => (q,bs.map some++none::l,some b,r)

theorem right_step (p : Program) (q : Nat) (a : Symbol) (l r : List Symbol)
    (hq : q<p.length) (ha : lookup p q a=some (q,2)) :
    step p (cursor q l (a::r))=some (cursor q (a::l) r) := by
  cases r <;> simp [step,cursor,ha,hq,action,right]

theorem right_replicate (p : Program) (q : Nat) (a : Symbol) (n : Nat) (l r : List Symbol)
    (hq : q<p.length) (ha : lookup p q a=some (q,2)) :
    Executes (step p) (cursor q l (List.replicate n a++r)) n
      (cursor q (List.replicate n a++l) r) := by
  induction n generalizing l with
  | zero => simpa using (Executes.refl (step := step p) (cursor q l r))
  | succ n ih =>
    have h := Executes.next (right_step p q a l (List.replicate n a++r) hq ha) (ih (a::l))
    have hh : List.replicate n a++(a::l)=List.replicate (n+1) a++l := by
      simp [List.replicate_succ',List.append_assoc]
    rw [hh] at h
    simpa [List.replicate_succ] using h

theorem left_scan (p : Program) (q : Nat) (bits : Word) (l r : List Symbol)
    (hq : q<p.length) (hrows : ∀ b∈bits, lookup p q (some b)=some (q,1)) :
    Executes (step p) (leftAt q l bits r) bits.length
      (q,l,none,bits.reverse.map some++r) := by
  induction bits generalizing r with
  | nil => exact Executes.refl _
  | cons b bits ih =>
    have hm : step p (leftAt q l (b::bits) r)=some (leftAt q l bits (some b::r)) := by
      have hr := hrows b (by simp)
      cases bits <;> simp [step,leftAt,hr,hq,action,left]
    have h := Executes.next hm (ih (some b::r) (fun a ha => hrows a (by simp [ha])))
    simpa [List.reverse_cons,List.map_append,List.append_assoc] using h

end PNP.BinaryUnaryRecord
