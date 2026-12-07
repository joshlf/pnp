import PNP.MovingPacketCandidate

/-!
# Moving-Packet Tape Layout and Capacity Facts

Defines the exact tape decomposition of the moving metadata packet (`dataTail`,
`packet`, `fuelSuffix`), the `DataValid` invariant ensuring that data-prefix
cells are never `some false`, and the alignment lemmas connecting
`MovingPacketCandidate.embed` with `SelectedDispatchCandidate.initial` / `final`.

## Scope and modeling boundaries
- These lemmas establish representation equalities and capacity inequalities
  (`dispatch_capacity`, `result_label_le`) for an already formed packet; initial
  packet preparation from an external input is proved elsewhere.
-/
namespace PNP.MovingPacketLayout
open PNP.BinaryMachine PNP.MovingPacketCandidate

/-- Dispatcher data tail following the packet's leading blank delimiter:
program code `e`, separator blank, state `q`, and `M - q + 4` scratch blanks. -/
def dataTail (e q M : Nat) : List Symbol :=
  List.replicate e (some true) ++ none ::
    (List.replicate q (some true) ++ List.replicate (M-q+4) none)

/-- General moving packet layout combining a leading blank, data prefix `D`,
`[some false, none]` separator, binary `fuel` word, and closing
`[none, some false]` fence. -/
def packet (D : List Symbol) (fuel : Word) : List Symbol :=
  (none::D) ++ [some false,none] ++ fuel.map some ++ [none,some false]

/-- Invariant asserting that every cell in data prefix `D` is either blank
(`none`) or `some true`, so `some false` acts unambiguously as a packet fence. -/
def DataValid (D : List Symbol) : Prop := ∀ a∈D, a=none ∨ a=some true

/-- `SelectedDispatchCandidate.store e q (M - q) []` equals `none :: dataTail e q M`. -/
@[simp] theorem store_dataTail (e q M : Nat) :
    PNP.SelectedDispatchCandidate.store e q (M-q) []=none::dataTail e q M := by
  simp [PNP.SelectedDispatchCandidate.store,dataTail,List.append_assoc]

/-- Rewrites `MovingPacketCandidate.payload` into the generic `packet` layout
with data tail `dataTail e q M`. -/
@[simp] theorem payload_packet (e q M : Nat) (fuel : Word) :
    payload e q M fuel=packet (dataTail e q M) fuel := by
  simp only [payload,store_dataTail,packet]

/-- Every concrete dispatcher `dataTail e q M` satisfies `DataValid`. -/
theorem data_valid (e q M : Nat) : DataValid (dataTail e q M) := by
  intro a ha
  simp only [dataTail,List.mem_append,List.mem_cons,List.mem_replicate] at ha
  rcases ha with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp

/-- When `q ≤ M`, `dataTail e q M` has fixed length `e + M + 5`. -/
@[simp] theorem data_length (e q M : Nat) (hq : q≤M) :
    (dataTail e q M).length=e+M+5 := by
  simp only [dataTail,List.length_append,List.length_replicate,List.length_cons]
  omega

/-- Total length of `packet D fuel` is `D.length + fuel.length + 5`. -/
@[simp] theorem packet_length (D : List Symbol) (fuel : Word) :
    (packet D fuel).length=D.length+fuel.length+5 := by
  simp [packet]
  omega

/-- When `q ≤ M`, `payload e q M fuel` has fixed length
`(e + M + 6) + fuel.length + 4`. -/
theorem payload_length (e q M : Nat) (fuel : Word) (hq : q≤M) :
    (payload e q M fuel).length=(e+M+6)+fuel.length+4 := by
  simp [payload_packet,packet_length,data_length e q M hq]
  omega

/-- Any live target state `q ≤ e` under total packet capacity `M ≥ 4 * e + 2`
provides both `q ≤ M` and the dispatcher scratch reserve `3 * e + 2 ≤ M - q`. -/
theorem dispatch_capacity (e q M : Nat) (hq : q≤e) (hM : 4*e+2≤M) :
    q≤M ∧ 3*e+2≤M-q := by omega

/-- Every successor state label returned by `SelectedDispatchCandidate.result`
is bounded by `e`, fitting inside the same packet capacity. -/
theorem result_label_le (e q : Nat) (s : Symbol) :
    (PNP.SelectedDispatchCandidate.result e q s).2≤e := by
  have h := PNP.DispatchResult.label_zero_or_lt e q s
  omega

/-- Trailing fenced fuel suffix `[some false, none] ++ fuel ++ [none, some false] ++ R`
lying untouched inside the dispatcher's right exterior frame. -/
def fuelSuffix (fuel : Word) (R : List Symbol) : List Symbol :=
  [some false,none] ++ fuel.map some ++ [none,some false] ++ R

/-- Identifies an embedded configuration at state `0` with
`SelectedDispatchCandidate.initial` whose right frame is `fuelSuffix fuel R`. -/
theorem embed_dispatch_initial (e q M : Nat) (fuel : Word) (l R : List Symbol) (s : Symbol) :
    embed 0 e M fuel (q,l,s,R)=
      PNP.SelectedDispatchCandidate.initial e q (M-q) s l (fuelSuffix fuel R) := by
  simp [embed,payload,PNP.SelectedDispatchCandidate.initial,PNP.SelectedDispatchCandidate.store,
    fuelSuffix,List.append_assoc]

/-- Identifies `SelectedDispatchCandidate.final` with the embedded configuration
at the returned state label while preserving the fixed total capacity `M`. -/
theorem dispatch_final_embed (e q M : Nat) (fuel : Word) (l R : List Symbol)
    (s : Symbol) (hq : q≤M) :
    PNP.SelectedDispatchCandidate.final (fun _=>[]) e q (M-q) s l (fuelSuffix fuel R)=
      embed (PNP.SelectedDispatchCandidate.address (PNP.SelectedDispatchCandidate.blocks (fun _=>[]))
        (PNP.SelectedDispatchCandidate.exitName (PNP.SelectedDispatchCandidate.result e q s).1))
        e M fuel ((PNP.SelectedDispatchCandidate.result e q s).2,l,s,R) := by
  simp [PNP.SelectedDispatchCandidate.final,embed,payload,PNP.SelectedDispatchCandidate.store,
    fuelSuffix,List.append_assoc,Nat.sub_add_cancel hq]

end PNP.MovingPacketLayout
