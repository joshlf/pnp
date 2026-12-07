import PNP.BinaryMovingPacketFuelCore
import PNP.MovingPacketBlocks
import PNP.MovingPacketLayout
import PNP.MovingPacketReferences

/-!
# Moving-Packet Fuel Excursions

Verifies the five installed fuel-excursion branches (`"F1"` through `"F5"`)
inside `PNP.MovingPacketCandidate.program`. Each branch travels from the active
simulated cell across a valid data prefix `D` to the embedded binary fuel
counter, decrements the fixed-width fuel word (or restores an all-zero field and
routes to `"fail"`), and returns to the original cell while preserving the data
prefix and exterior tape frames.

## Scope and modeling boundaries
- Every runtime formula counts literal physical transitions in
  `MovingPacketCandidate.program`, including outbound travel, binary counter
  borrowing or zero-restoration, exit-port steps, and return travel.
- Both `BinaryMachine.step` and Mathlib's `Turing.TM0.step` contracts are
  provided (`call_spec`, `positive_actual_moves`, `zero_actual_moves`).
-/
namespace PNP.BinaryMovingPacketFuel
open PNP.BinaryMachine PNP.ClockedSearch PNP.MovingPacketCandidate
open PNP.SelectedDispatchCandidate (Block block render address)
open PNP.BinaryFinitePortAssembly (EmptyPorts)
open PNP.MovingPacketBlocks
open PNP.BinaryMovingPacketFuelCore
open PNP.BinaryCounter (executes_trans)
open PNP.BinarySubroutineComposition (shiftConfig)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

private def counterBlock (name : String) : Block :=
  block (name++".counter") (PNP.BinaryCounter.programWithExits [] [])
    [(6,List.replicate 3 (ref (name++".yesSep") 1)),
     (7,List.replicate 3 (ref (name++".noSep") 1))]

private theorem counter_empty (name : String) : EmptyPorts (counterBlock name) := by
  simp [EmptyPorts,counterBlock,block,PNP.BinaryCounter.programWithExits]

private theorem counter_local_lookup (bs : List Block) (name : String) (yes : Bool) :
    lookup (render bs (counterBlock name)) (if yes then 6 else 7) none=
      some (address bs (name++(if yes then ".yesSep" else ".noSep")),1) := by
  cases yes <;> rfl

private theorem mem_at (name pos zero : String)
    (hgroup : ∀ b∈fuelBlocks name pos zero,b∈blocks)
    (i : Nat) (b : Block) (hi : (fuelBlocks name pos zero)[i]?=some b) : b∈blocks :=
  hgroup b (List.mem_of_getElem? hi)

private theorem counter_mem (name pos zero : String)
    (hgroup : ∀ b∈fuelBlocks name pos zero,b∈blocks) : counterBlock name∈blocks :=
  mem_at name pos zero hgroup 4 _ rfl

/-- The literal four-row outbound adapter of any installed `fuelBlocks` group
travels from `name.enter` across a `DataValid` prefix `xs` to `name.counter` in
`xs.length + 4` steps. -/
theorem visit_global (name pos zero : String)
    (hgroup : ∀ b∈fuelBlocks name pos zero,b∈blocks)
    (xs : List Symbol) (bits : Word) (l : List Symbol) (s : Symbol) (r : List Symbol)
    (hxs : PNP.MovingPacketLayout.DataValid xs) :
    Executes (step program) (front (addr (name++".enter")) xs bits l s r) (xs.length+4)
      (PNP.BinaryCounter.field (addr (name++".counter")) (markedLeft xs l s) bits (some false::r)) := by
  have he := mem_at name pos zero hgroup 0 (jump (name++".enter") (name++".mark") 2) rfl
  have hm := mem_at name pos zero hgroup 1
    (node (name++".mark") [ref (name++".advance") 4,badRef,badRef]) rfl
  have ha := mem_at name pos zero hgroup 2 (jump (name++".advance") (name++".scan") 2) rfl
  have hs := mem_at name pos zero hgroup 3 (node (name++".scan")
    [ref (name++".scan") 2,ref (name++".counter") 2,ref (name++".scan") 2]) rfl
  apply visit program (addr (name++".enter")) (addr (name++".mark"))
    (addr (name++".advance")) (addr (name++".scan")) (addr (name++".counter")) xs bits l s r
  · exact jump_lookup _ _ _ he s
  · exact (node_lookup _ _ hm none).trans rfl
  · exact jump_lookup _ _ _ ha (some false)
  · intro a ha'
    rcases hxs a ha' with rfl|rfl
    · exact (node_lookup _ _ hs none).trans rfl
    · exact (node_lookup _ _ hs (some true)).trans rfl
  · exact (node_lookup _ _ hs (some false)).trans rfl
  · exact node_range _ _ hm
  · exact jump_range _ _ _ ha
  · exact node_range _ _ hs
  · simpa only [counterBlock,block,Nat.add_zero] using
      named_range _ (counter_mem name pos zero hgroup) 0 (by change 0<8; decide)

/-- Either patched counter exit (`yes = true` for positive, `yes = false` for
zero) executes its literal return rows back to `pos` or `zero` in `xs.length + 4`
steps. -/
theorem return_global (name pos zero : String)
    (hgroup : ∀ b∈fuelBlocks name pos zero,b∈blocks) (yes : Bool)
    (htarget : addr (if yes then pos else zero)<program.length)
    (xs : List Symbol) (bits : Word) (l : List Symbol) (s : Symbol) (r : List Symbol)
    (hxs : PNP.MovingPacketLayout.DataValid xs) :
    Executes (step program)
      (PNP.BinaryCounter.field (addr (name++".counter")+(if yes then 6 else 7))
        (markedLeft xs l s) bits (some false::r))
      (xs.length+4) (front (addr (if yes then pos else zero)) xs bits l s r) := by
  let branch := name++"."++(if yes then "yes" else "no")
  let sep := branch++"Sep"
  let data := branch++"Data"
  let finish := branch++"Head"
  have hs : node sep [badRef,ref data 1,badRef]∈blocks := by
    apply mem_at name pos zero hgroup (if yes then 5 else 8)
    cases yes <;> rfl
  have hd : node data [ref data 1,ref finish 3,ref data 1]∈blocks := by
    apply mem_at name pos zero hgroup (if yes then 6 else 9)
    cases yes <;> rfl
  have hf : jump finish (if yes then pos else zero) 1∈blocks := by
    apply mem_at name pos zero hgroup (if yes then 7 else 10)
    cases yes <;> rfl
  have hl := named_lookup (counterBlock name) (counter_mem name pos zero hgroup)
    (if yes then 6 else 7) none (by change (if yes then 6 else 7)<8; cases yes <;> decide)
  rw [counter_local_lookup] at hl
  simp only [counterBlock,block] at hl
  apply returning program _ (addr sep) (addr data) (addr finish) _ xs bits l s r
  · cases yes with
    | false => simpa only [sep,branch,String.append_assoc,Bool.false_eq_true,↓reduceIte,
        show "."++("no"++"Sep")=".noSep" from by decide] using hl
    | true => simpa only [sep,branch,String.append_assoc,↓reduceIte,
        show "."++("yes"++"Sep")=".yesSep" from by decide] using hl
  · exact (node_lookup _ _ hs (some false)).trans rfl
  · intro a ha
    rcases hxs a ha with rfl|rfl
    · exact (node_lookup _ _ hd none).trans rfl
    · exact (node_lookup _ _ hd (some true)).trans rfl
  · exact (node_lookup _ _ hd (some false)).trans rfl
  · exact jump_lookup _ _ _ hf none
  · exact node_range _ _ hs
  · exact node_range _ _ hd
  · exact jump_range _ _ _ hf
  · exact htarget

/-- Complete positive-fuel borrowing excursion for an installed `fuelBlocks`
group, counting outbound travel, binary borrow (`3 * j + 4`), exit port, and
return travel in `2 * (xs.length + 1) + 6 + (3 * j + 4)` steps. -/
theorem positive_global (name pos zero : String)
    (hgroup : ∀ b∈fuelBlocks name pos zero,b∈blocks) (htarget : addr pos<program.length)
    (xs : List Symbol) (j : Nat) (u : Word) (l : List Symbol) (s : Symbol) (r : List Symbol)
    (hxs : PNP.MovingPacketLayout.DataValid xs) :
    Executes (step program)
      (front (addr (name++".enter")) xs (List.replicate j false++true::u) l s r)
      (2*(xs.length+1)+6+(3*j+4))
      (front (addr pos) xs (List.replicate j true++false::u) l s r) := by
  have hv := visit_global name pos zero hgroup xs (List.replicate j false++true::u) l s r hxs
  have hc := runs (counterBlock name) (counter_mem name pos zero hgroup) (counter_empty name)
    (PNP.BinaryCounter.positive_executes [] [] j u (markedLeft xs l s) (some false::r))
  simp only [counterBlock,block,shiftConfig,PNP.BinaryCounter.field,PNP.BinaryCounter.enter,
    PNP.BinaryCounter.positive,Nat.add_zero] at hc
  have hr := return_global name pos zero hgroup true htarget xs (List.replicate j true++false::u) l s r hxs
  simp only [↓reduceIte] at hr
  have h := executes_trans hv (executes_trans hc hr)
  convert h using 1
  omega

/-- Complete zero-fuel excursion for an installed `fuelBlocks` group: restores
every binary bit (including width `n = 0`) and returns to `zero` in
`2 * (xs.length + 1) + 6 + (4 * n + 3)` steps. -/
theorem zero_global (name pos zero : String)
    (hgroup : ∀ b∈fuelBlocks name pos zero,b∈blocks) (htarget : addr zero<program.length)
    (xs : List Symbol) (n : Nat) (l : List Symbol) (s : Symbol) (r : List Symbol)
    (hxs : PNP.MovingPacketLayout.DataValid xs) :
    Executes (step program)
      (front (addr (name++".enter")) xs (List.replicate n false) l s r)
      (2*(xs.length+1)+6+(4*n+3))
      (front (addr zero) xs (List.replicate n false) l s r) := by
  have hv := visit_global name pos zero hgroup xs (List.replicate n false) l s r hxs
  have hc := runs (counterBlock name) (counter_mem name pos zero hgroup) (counter_empty name)
    (PNP.BinaryCounter.zero_executes [] [] n (markedLeft xs l s) (some false::r))
  simp only [counterBlock,block,shiftConfig,PNP.BinaryCounter.field,PNP.BinaryCounter.enter,
    PNP.BinaryCounter.zero,Nat.add_zero] at hc
  have hr := return_global name pos zero hgroup false htarget xs (List.replicate n false) l s r hxs
  simp only [Bool.false_eq_true,↓reduceIte] at hr
  have h := executes_trans hv (executes_trans hc hr)
  convert h using 1
  omega

/-- The scan helper's `front` configuration matches the shared protected packet
layout `MovingPacketLayout.packet D fuel ++ r`. -/
theorem front_eq (q : Nat) (D : List Symbol) (fuel : Word)
    (l : List Symbol) (s : Symbol) (r : List Symbol) :
    front q D fuel l s r=(q,l,s,PNP.MovingPacketLayout.packet D fuel++r) := by
  simp [front,PNP.BinaryMovingPacketFuelCore.packet,PNP.MovingPacketLayout.packet,List.append_assoc]

/-- Each of the five installed branches `1 ≤ k ≤ 5` decrements positive fuel
and returns to `actionEntry k` in `2 * (D.length + 1) + 6 + (3 * j + 4)` steps. -/
theorem positive (k : Nat) (hk : 1≤k ∧ k≤5) (D : List Symbol)
    (hD : PNP.MovingPacketLayout.DataValid D) (j : Nat) (u : Word)
    (l : List Symbol) (s : Symbol) (r : List Symbol) :
    Executes (step program)
      (addr ("F"++toString k++".enter"),l,s,
        PNP.MovingPacketLayout.packet D (List.replicate j false++true::u)++r)
      (2*(D.length+1)+6+(3*j+4))
      (addr (actionEntry k),l,s,
        PNP.MovingPacketLayout.packet D (List.replicate j true++false::u)++r) := by
  simpa only [front_eq] using positive_global ("F"++toString k) (actionEntry k) "fail"
    (fuel_mem k hk) (PNP.MovingPacketReferences.action_range k hk) D j u l s r hD

/-- Every installed zero-fuel path (`1 ≤ k ≤ 5`) restores the fuel field and
routes to `"fail"` without executing any target action, including at width zero. -/
theorem zero (k : Nat) (hk : 1≤k ∧ k≤5) (D : List Symbol)
    (hD : PNP.MovingPacketLayout.DataValid D) (n : Nat)
    (l : List Symbol) (s : Symbol) (r : List Symbol) :
    Executes (step program)
      (addr ("F"++toString k++".enter"),l,s,
        PNP.MovingPacketLayout.packet D (List.replicate n false)++r)
      (2*(D.length+1)+6+(4*n+3))
      (addr "fail",l,s,PNP.MovingPacketLayout.packet D (List.replicate n false)++r) := by
  simpa only [front_eq] using zero_global ("F"++toString k) (actionEntry k) "fail"
    (fuel_mem k hk) fail_range D n l s r hD

/-- Value-based zero-fuel theorem: whenever `value fuel = 0`, branch `k`
preserves the fixed-width `fuel` word and reaches `"fail"` in
`2 * (D.length + 1) + 6 + (4 * fuel.length + 3)` steps. -/
theorem zero_of_value (k : Nat) (hk : 1≤k ∧ k≤5) (D : List Symbol)
    (hD : PNP.MovingPacketLayout.DataValid D) (fuel : Word)
    (hz : PNP.BinaryCounter.value fuel=0) (l : List Symbol) (s : Symbol) (r : List Symbol) :
    Executes (step program)
      (addr ("F"++toString k++".enter"),l,s,PNP.MovingPacketLayout.packet D fuel++r)
      (2*(D.length+1)+6+(4*fuel.length+3))
      (addr "fail",l,s,PNP.MovingPacketLayout.packet D fuel++r) := by
  have he := (PNP.BinaryCounter.value_eq_zero_iff fuel).mp hz
  simpa only [←he] using zero k hk D hD fuel.length l s r

/-- Positive-value interface: establishes exact physical execution to
`actionEntry k`, unchanged fuel width, unit value decrement, and the linear
width bound `t ≤ 2 * (D.length + 1) + 6 + (4 * fuel.length + 3)`. -/
theorem positive_of_value (k : Nat) (hk : 1≤k ∧ k≤5) (D : List Symbol)
    (hD : PNP.MovingPacketLayout.DataValid D) (fuel : Word)
    (hp : 0<PNP.BinaryCounter.value fuel) (l : List Symbol) (s : Symbol) (r : List Symbol) :
    ∃ out t,
      Executes (step program)
        (addr ("F"++toString k++".enter"),l,s,PNP.MovingPacketLayout.packet D fuel++r) t
        (addr (actionEntry k),l,s,PNP.MovingPacketLayout.packet D out++r) ∧
      t≤2*(D.length+1)+6+(4*fuel.length+3) ∧ out.length=fuel.length ∧
      PNP.BinaryCounter.value out+1=PNP.BinaryCounter.value fuel := by
  obtain ⟨j,u,rfl⟩ := PNP.BinaryCounter.positive_shape fuel hp
  refine ⟨List.replicate j true++false::u,2*(D.length+1)+6+(3*j+4),
    positive k hk D hD j u l s r,?_,PNP.BinaryCounter.positive_width j u,
    PNP.BinaryCounter.positive_value j u⟩
  have h := PNP.BinaryCounter.positive_count_le j u
  omega

/-- Unified call contract for all five installed fuel branches (`1 ≤ k ≤ 5`) and
arbitrary fuel words, preserving the target cell, data prefix, and exterior
frames. -/
theorem call_spec (k : Nat) (hk : 1≤k ∧ k≤5) (D : List Symbol)
    (hD : PNP.MovingPacketLayout.DataValid D) (fuel : Word)
    (l : List Symbol) (s : Symbol) (r : List Symbol) :
    ∃ out t,
      Executes (step program)
        (addr ("F"++toString k++".enter"),l,s,PNP.MovingPacketLayout.packet D fuel++r) t
        (addr (if PNP.BinaryCounter.value fuel=0 then "fail" else actionEntry k),l,s,
          PNP.MovingPacketLayout.packet D out++r) ∧
      t≤2*(D.length+1)+6+(4*fuel.length+3) ∧ out.length=fuel.length ∧
      ((PNP.BinaryCounter.value fuel=0 ∧ out=fuel) ∨
       (0<PNP.BinaryCounter.value fuel ∧ PNP.BinaryCounter.value out+1=PNP.BinaryCounter.value fuel)) := by
  by_cases hz : PNP.BinaryCounter.value fuel=0
  · refine ⟨fuel,2*(D.length+1)+6+(4*fuel.length+3),?_,le_rfl,rfl,Or.inl ⟨hz,rfl⟩⟩
    simpa only [hz,↓reduceIte] using zero_of_value k hk D hD fuel hz l s r
  · obtain ⟨out,t,he,ht,hw,hv⟩ := positive_of_value k hk D hD fuel (by omega) l s r
    refine ⟨out,t,?_,ht,hw,Or.inr ⟨by omega,hv⟩⟩
    simpa only [hz,↓reduceIte] using he

/-- Positive-fuel excursions execute in the same exact step count under
Mathlib's ordinary three-symbol `Turing.TM0` semantics. -/
theorem positive_actual_moves (k : Nat) (hk : 1≤k ∧ k≤5) (D : List Symbol)
    (hD : PNP.MovingPacketLayout.DataValid D) (j : Nat) (u : Word)
    (l : List Symbol) (s : Symbol) (r : List Symbol) :
    Executes (Turing.TM0.step (machine program))
      (toConfig (addr ("F"++toString k++".enter"),l,s,
        PNP.MovingPacketLayout.packet D (List.replicate j false++true::u)++r))
      (2*(D.length+1)+6+(3*j+4))
      (toConfig (addr (actionEntry k),l,s,
        PNP.MovingPacketLayout.packet D (List.replicate j true++false::u)++r)) :=
  executes_toTM0 program (positive k hk D hD j u l s r)

/-- Zero-fuel excursions execute in the same exact step count under Mathlib's
ordinary three-symbol `Turing.TM0` semantics. -/
theorem zero_actual_moves (k : Nat) (hk : 1≤k ∧ k≤5) (D : List Symbol)
    (hD : PNP.MovingPacketLayout.DataValid D) (n : Nat)
    (l : List Symbol) (s : Symbol) (r : List Symbol) :
    Executes (Turing.TM0.step (machine program))
      (toConfig (addr ("F"++toString k++".enter"),l,s,
        PNP.MovingPacketLayout.packet D (List.replicate n false)++r))
      (2*(D.length+1)+6+(4*n+3))
      (toConfig (addr "fail",l,s,PNP.MovingPacketLayout.packet D (List.replicate n false)++r)) :=
  executes_toTM0 program (zero k hk D hD n l s r)

end PNP.BinaryMovingPacketFuel
