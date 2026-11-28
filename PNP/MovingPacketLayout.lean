import PNP.MovingPacketCandidate

/-! Exact layout and capacity facts for the moving metadata packet. Packet
preparation is not inferred from these representation equalities. -/
namespace PNP.MovingPacketLayout
open PNP.BinaryMachine PNP.MovingPacketCandidate

/-- Dispatcher data beyond its first blank delimiter. -/
def dataTail (e q M : Nat) : List Symbol :=
  List.replicate e (some true) ++ none ::
    (List.replicate q (some true) ++ List.replicate (M-q+4) none)

/-- General rotation/fuel packet; its data tail contains only blank or true. -/
def packet (D : List Symbol) (fuel : Word) : List Symbol :=
  (none::D) ++ [some false,none] ++ fuel.map some ++ [none,some false]

def DataValid (D : List Symbol) : Prop := ∀ a∈D, a=none ∨ a=some true

@[simp] theorem store_dataTail (e q M : Nat) :
    PNP.SelectedDispatchCandidate.store e q (M-q) []=none::dataTail e q M := by
  simp [PNP.SelectedDispatchCandidate.store,dataTail,List.append_assoc]

@[simp] theorem payload_packet (e q M : Nat) (fuel : Word) :
    payload e q M fuel=packet (dataTail e q M) fuel := by
  simp only [payload,store_dataTail,packet]

theorem data_valid (e q M : Nat) : DataValid (dataTail e q M) := by
  intro a ha
  simp only [dataTail,List.mem_append,List.mem_cons,List.mem_replicate] at ha
  rcases ha with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp

@[simp] theorem data_length (e q M : Nat) (hq : q≤M) :
    (dataTail e q M).length=e+M+5 := by
  simp only [dataTail,List.length_append,List.length_replicate,List.length_cons]
  omega

@[simp] theorem packet_length (D : List Symbol) (fuel : Word) :
    (packet D fuel).length=D.length+fuel.length+5 := by
  simp [packet]
  omega

theorem payload_length (e q M : Nat) (fuel : Word) (hq : q≤M) :
    (payload e q M fuel).length=(e+M+6)+fuel.length+4 := by
  simp [payload_packet,packet_length,data_length e q M hq]
  omega

/-- Every live target state supplies the previously proved dispatcher reserve. -/
theorem dispatch_capacity (e q M : Nat) (hq : q≤e) (hM : 4*e+2≤M) :
    q≤M ∧ 3*e+2≤M-q := by omega

/-- Returned active labels fit the same fixed packet capacity. -/
theorem result_label_le (e q : Nat) (s : Symbol) :
    (PNP.SelectedDispatchCandidate.result e q s).2≤e := by
  have h := PNP.DispatchResult.label_zero_or_lt e q s
  omega

/-- Fences and fuel are part of the dispatcher's untouched right frame. -/
def fuelSuffix (fuel : Word) (R : List Symbol) : List Symbol :=
  [some false,none] ++ fuel.map some ++ [none,some false] ++ R

theorem embed_dispatch_initial (e q M : Nat) (fuel : Word) (l R : List Symbol) (s : Symbol) :
    embed 0 e M fuel (q,l,s,R)=
      PNP.SelectedDispatchCandidate.initial e q (M-q) s l (fuelSuffix fuel R) := by
  simp [embed,payload,PNP.SelectedDispatchCandidate.initial,PNP.SelectedDispatchCandidate.store,
    fuelSuffix,List.append_assoc]

/-- The consumed q field becomes the returned label while total capacity stays M. -/
theorem dispatch_final_embed (e q M : Nat) (fuel : Word) (l R : List Symbol)
    (s : Symbol) (hq : q≤M) :
    PNP.SelectedDispatchCandidate.final (fun _=>[]) e q (M-q) s l (fuelSuffix fuel R)=
      embed (PNP.SelectedDispatchCandidate.address (PNP.SelectedDispatchCandidate.blocks (fun _=>[]))
        (PNP.SelectedDispatchCandidate.exitName (PNP.SelectedDispatchCandidate.result e q s).1))
        e M fuel ((PNP.SelectedDispatchCandidate.result e q s).2,l,s,R) := by
  simp [PNP.SelectedDispatchCandidate.final,embed,payload,PNP.SelectedDispatchCandidate.store,
    fuelSuffix,List.append_assoc,Nat.sub_add_cancel hq]

end PNP.MovingPacketLayout
