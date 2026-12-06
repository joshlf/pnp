/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CR73RandomAccessMachineCore
import PNP.CR73RAMToTMSimHelpers
import PNP.CR73RAMToTMSubroutines
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin

/-!
# Cook–Reckhow RAM-vs.-TM Polynomial Time Simulations (Part II)

This module proves both directions of the Cook–Reckhow (1973) polynomial-time equivalence between
Random Access Machines and Deterministic Turing Machines from Stephen A. Cook and Robert A.
Reckhow, *Time bounded random access machines*, Journal of Computer and System Sciences
**7**(4):354–375 (August 1973), `doi:10.1016/s0022-0000(73)80029-7`.

## Main Constructions and Theorems

1. **Direction 1 — `TM ≤ RAM` (`tmToRAM`, `cr73_tm_to_ram_simulation`):**
   Constructive compiler mapping any `CRSingleTM` running in time `T` on input `x` to an
   `ADD`/`SUB`-only `CRProgram` that stores the TM tape in consecutive interleaved RAM registers
   indexed by the head position `h`, executing in `O(T + |x|)` unit steps and
   `O((T + |x|) · log(T + |x|))` logarithmic cost (in particular `O(T · log T)` when `|x| ≤ T`).
2. **Direction 2 — `RAM ≤ TM` (`ramToTM`, Cook–Reckhow Theorem 1):**
   Constructive 6-tape deterministic Turing machine representing sparse active RAM memory as an
   encoded `(address, value)` associative list on Tape 1. Via an exact step-by-step bisimulation
   (`ramToTM_step_simulates`), simulating one instruction of bit-length `ℓ` over memory length `M`
   takes `O(M + ℓ)` multi-tape steps in space `O(M + ℓ)`. Summing over a computation of total
   logarithmic cost `L` yields:
   - `cr73_logcost_ram_to_multitape_quadratic`: `T_{multiTM} ≤ C · L²` (and space `O(L)`);
   - `cr73_logcost_ram_to_singletape_cubic`: `T_{singleTM} ≤ C · L³` via `compileMultiToSingle`;
   - `cr73_unit_add_sub_ram_to_multitape_quartic`: `T_{multiTM} ≤ C · (t + |x| + 1)⁴` for
     unit-cost `ADD`/`SUB`-only RAMs;
   - `cr73_unit_add_sub_ram_to_singletape_poly`: `T_{singleTM} ≤ C · (t + |x| + 1)⁶` on
     single-tape Turing machines.
-/

namespace PNP.CR73RAMToTMSimulationCore

open PNP.CR73RandomAccessMachineCore
open PNP.CR73RAMToTMSimHelpers hiding
  encNat_valid_payload encInt_valid_payload encEntry_valid_payload encMem_valid_payload
open PNP.CR73RAMToTMSubroutines

/-! ## Section 2: Direction 1 — `TM ≤ RAM` (`tmToRAM`, `O(T)` Unit / `O(T log T)` Log-Cost) -/

/-- Interleaved RAM register address for signed TM tape coordinate `h : ℤ`:
non-negative cells `h ≥ 0` occupy even registers `2 * h + 10`, while negative cells `h < 0`
occupy odd registers `2 * (-h) + 9`, leaving registers `0..9` free for fixed scratch storage. -/
def tmTapeAddr (h : ℤ) : ℕ :=
  if 0 ≤ h then 2 * h.toNat + 10 else 2 * h.natAbs + 9

/-- Every TM tape cell maps to a RAM register address `≥ 10`. -/
theorem ten_le_tmTapeAddr (h : ℤ) : 10 ≤ tmTapeAddr h := by
  unfold tmTapeAddr
  split_ifs with h0
  · omega
  · have hpos : 1 ≤ h.natAbs := by omega
    omega

/-- `tmTapeAddr` is injective on `ℤ`. -/
theorem tmTapeAddr_injective {h₁ h₂ : ℤ} (heq : tmTapeAddr h₁ = tmTapeAddr h₂) : h₁ = h₂ := by
  unfold tmTapeAddr at heq
  split_ifs at heq with h1 h2
  · omega
  · omega
  · omega
  · omega

/-- Upper bound on `tmTapeAddr h`: at most `2 * h.natAbs + 10`. -/
theorem tmTapeAddr_le (h : ℤ) : tmTapeAddr h ≤ 2 * h.natAbs + 10 := by
  unfold tmTapeAddr
  split_ifs with h0 <;> omega

/-- Code a symbol `a : Γ` into `0 .. Fintype.card Γ - 1` via `e : Γ ≃ Fin n`, swapping `0` with
`(e blank).val` so that `blank` always receives code `0` (matching uninitialized RAM registers). -/
def symCode {Γ : Type} {n : ℕ} (e : Γ ≃ Fin n) (blank : Γ) (a : Γ) : ℕ :=
  let b := (e blank).val
  let k := (e a).val
  if k = b then 0 else if k = 0 then b else k

/-- `symCode` maps `blank` to `0`. -/
@[simp] theorem symCode_blank {Γ : Type} {n : ℕ} (e : Γ ≃ Fin n) (blank : Γ) :
    symCode e blank blank = 0 := by
  simp [symCode]

/-- `symCode` is always strictly less than `n`. -/
theorem symCode_lt {Γ : Type} {n : ℕ} (e : Γ ≃ Fin n) (blank : Γ) (a : Γ) :
    symCode e blank a < n := by
  unfold symCode
  dsimp only
  have hb := (e blank).isLt
  have ha := (e a).isLt
  split_ifs <;> omega

/-- `symCode` is injective on `Γ`. -/
theorem symCode_injective {Γ : Type} {n : ℕ} (e : Γ ≃ Fin n) (blank : Γ)
    {a₁ a₂ : Γ} (h : symCode e blank a₁ = symCode e blank a₂) : a₁ = a₂ := by
  unfold symCode at h
  dsimp only at h
  apply e.injective
  apply Fin.ext
  split_ifs at h <;> omega

/-- Inverse decoding of `symCode`: recovers `a` from `symCode e blank a`. -/
def symDecode {Γ : Type} {n : ℕ} (e : Γ ≃ Fin n) (blank : Γ) (c : ℕ) : Γ :=
  let b := (e blank).val
  if c = 0 then blank
  else if h : c = b then e.symm ⟨0, by omega⟩
  else if hc : c < n then e.symm ⟨c, hc⟩
  else blank

/-- `symDecode` is a left inverse to `symCode`. -/
@[simp] theorem symDecode_symCode {Γ : Type} {n : ℕ} (e : Γ ≃ Fin n) (blank : Γ) (a : Γ) :
    symDecode e blank (symCode e blank a) = a := by
  unfold symDecode symCode
  dsimp only
  have hb := (e blank).isLt
  have ha := (e a).isLt
  by_cases hab : (e a).val = (e blank).val
  · have hEq : a = blank := e.injective (Fin.ext hab)
    simp only [↓reduceIte, hEq]
  · by_cases ha0 : (e a).val = 0
    · have h0b : (0 : ℕ) ≠ (e blank).val := by omega
      have hb0 : (e blank).val ≠ 0 := by omega
      simp only [ha0, h0b, hb0, ↓reduceIte, ↓reduceDIte]
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext ha0.symm
    · simp only [hab, ha0, ha, ↓reduceIte]
      exact e.symm_apply_apply a

/-- Fixed-size (18-instruction) RAM branch slot handling symbol code `c` in state `q` of a
single-tape TM `M`, offset after the fixed-length prologue `proLen`. -/
def tmBranchSlot {Q Γ : Type} [DecidableEq Q] {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn)
    (proLen : ℕ) (q : Q) (c : ℕ) (slotPC : ℕ) : CRProgram :=
  let blockStride := 1 + 18 * gn
  let statePC (q' : Q) : ℕ := proLen + (qE q').val * blockStride
  let a := symDecode gE M.blank c
  let hdr : CRProgram := [
    .loadImm 6 (c : ℤ),
    .sub 6 3 6,
    .jz 6 (slotPC + 4),
    .jmp (slotPC + 18)
  ]
  let body : CRProgram :=
    match M.delta q (fun _ => a) with
    | none =>
        let outVal : ℤ := if q = M.accept then 1 else 0
        [.loadImm 0 outVal, .halt, .halt, .halt, .halt, .halt, .halt,
         .halt, .halt, .halt, .halt, .halt, .halt, .halt]
    | some (q', acts) =>
        let wCode : ℤ := (symCode gE M.blank (acts 0).1 : ℤ)
        let nextPC := statePC q'
        match (acts 0).2 with
        | .S =>
            [.loadImm 6 wCode, .storeInd 1 6,
             .jmp (slotPC + 17), .jmp (slotPC + 17), .jmp (slotPC + 17), .jmp (slotPC + 17),
             .jmp (slotPC + 17), .jmp (slotPC + 17), .jmp (slotPC + 17), .jmp (slotPC + 17),
             .jmp (slotPC + 17), .jmp (slotPC + 17), .jmp (slotPC + 17), .jmp nextPC]
        | .R =>
            [.loadImm 6 wCode, .storeInd 1 6,
             .jz 2 (slotPC + 15),
             .sub 6 1 7, .sub 6 6 4, .jz 6 (slotPC + 12),
             .sub 1 1 5, .jmp (slotPC + 17),
             .loadImm 1 10, .loadImm 2 0, .jmp (slotPC + 17),
             .add 1 1 5, .jmp (slotPC + 17), .jmp nextPC]
        | .L =>
            [.loadImm 6 wCode, .storeInd 1 6,
             .jz 2 (slotPC + 9),
             .add 1 1 5, .jmp (slotPC + 17),
             .sub 6 1 7, .jz 6 (slotPC + 13),
             .sub 1 1 5, .jmp (slotPC + 17),
             .loadImm 1 11, .loadImm 2 1, .jmp (slotPC + 17),
             .jmp (slotPC + 17), .jmp nextPC]
  hdr ++ body

/-- Every `tmBranchSlot` has exact length `18`. -/
theorem tmBranchSlot_length {Q Γ : Type} [DecidableEq Q] {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn)
    (proLen : ℕ) (q : Q) (c slotPC : ℕ) :
    (tmBranchSlot M qE gE proLen q c slotPC).length = 18 := by
  unfold tmBranchSlot
  dsimp only
  cases M.delta q (fun _ => symDecode gE M.blank c) with
  | none => simp
  | some qa => cases hd : (qa.2 0).2 <;> simp [hd]

/-- Every instruction in `tmBranchSlot` is `ADD`/`SUB`-only (contains no `mul`). -/
theorem tmBranchSlot_isAddSubOnly {Q Γ : Type} [DecidableEq Q] {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn)
    (proLen : ℕ) (q : Q) (c slotPC : ℕ) :
    (tmBranchSlot M qE gE proLen q c slotPC).isAddSubOnly := by
  intro ins hins
  unfold tmBranchSlot at hins
  dsimp only at hins
  cases h : M.delta q (fun _ => symDecode gE M.blank c) with
  | none =>
    simp only [h, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl
  | some qa =>
    cases hd : (qa.2 0).2 <;>
    · simp only [h, hd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- Fixed-size RAM block for a single TM control state `q` (length `1 + 18 * gn`). -/
def tmStateBlock {Q Γ : Type} [DecidableEq Q] {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn)
    (proLen : ℕ) (q : Q) : CRProgram :=
  let blockStart := proLen + (qE q).val * (1 + 18 * gn)
  .loadInd 3 1 ::
    ((List.range gn).flatMap fun c => tmBranchSlot M qE gE proLen q c (blockStart + 1 + 18 * c))

/-- Length of `tmStateBlock` is identically `1 + 18 * gn`. -/
theorem tmStateBlock_length {Q Γ : Type} [DecidableEq Q] {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn)
    (proLen : ℕ) (q : Q) :
    (tmStateBlock M qE gE proLen q).length = 1 + 18 * gn := by
  unfold tmStateBlock
  dsimp only
  rw [List.length_cons, List.length_flatMap]
  have hmap : ((List.range gn).map fun c =>
      (tmBranchSlot M qE gE proLen q c (proLen + (qE q).val * (1 + 18 * gn) + 1 + 18 * c)).length) =
      List.replicate gn 18 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp [tmBranchSlot_length]
  have hsum : ∀ n, (List.replicate n 18).sum = 18 * n := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.sum_cons, ih]; omega
  rw [hmap, hsum gn]
  omega

/-- Exact length of the initialization prologue `tmInitPrologue`. -/
def tmProLen : ℕ := 22

/-- Compact 22-instruction initialization prologue of `tmToRAM M`:
Uses scratch registers `reg 1..9` (initially `0` under `initReg x`), runs a single backward loop
`m = n` down to `1` moving each input bit `reg[m + 9]` into `reg[2 * (m - 1) + 10]` (encoding
`0 ↦ sym0`, `1 ↦ sym1` and clearing `reg[m + 9]` so no stray non-blank symbols remain), then
sets `reg 1 := 10`, `reg 2 := 0` and jumps to `M.start`. -/
def tmInitPrologue {Q Γ : Type} {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn) : CRProgram :=
  let startPC := tmProLen + (qE M.start).val * (1 + 18 * gn)
  [ .loadImm 4 1,
    .loadImm 5 2,
    .loadImm 7 10,
    .loadImm 8 (symCode gE M.blank M.sym0 : ℤ),
    .loadImm 9 (symCode gE M.blank M.sym1 : ℤ),
    .jz 0 19,
    .sub 6 0 4,
    .add 1 6 7,
    .loadInd 3 1,
    .loadImm 2 0,
    .storeInd 1 2,
    .add 6 6 6,
    .add 6 6 7,
    .jz 3 16,
    .storeInd 6 9,
    .jmp 17,
    .storeInd 6 8,
    .sub 0 0 4,
    .jmp 5,
    .loadImm 1 10,
    .loadImm 2 0,
    .jmp startPC ]

/-- Exact length of `tmInitPrologue` is `22 = tmProLen`. -/
@[simp] theorem tmInitPrologue_length {Q Γ : Type} {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn) :
    (tmInitPrologue M qE gE).length = tmProLen := rfl

/-- Constructive compiler from any concrete finite-state `CRSingleTM Q Γ` (given explicit finite
enumerations `qE`, `gE`) to an `ADD`/`SUB`-only `CRProgram`. -/
def tmToRAMWith {Q Γ : Type} [DecidableEq Q] {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn) : CRProgram :=
  tmInitPrologue M qE gE ++
    ((List.finRange qn).flatMap fun qi => tmStateBlock M qE gE tmProLen (qE.symm qi))

/-- Constructive `CRSingleTM → CRProgram` compiler using `Fintype.equivFin`. -/
noncomputable def tmToRAM {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : CRSingleTM Q Γ) : CRProgram :=
  tmToRAMWith M (Fintype.equivFin Q) (Fintype.equivFin Γ)

/-- `tmToRAMWith` produces strictly `ADD`/`SUB`-only programs (zero `mul` instructions). -/
theorem tmToRAMWith_isAddSubOnly {Q Γ : Type} [DecidableEq Q] {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn) :
    (tmToRAMWith M qE gE).isAddSubOnly := by
  intro ins hins
  unfold tmToRAMWith at hins
  rw [List.mem_append] at hins
  rcases hins with hpro | hbody
  · unfold tmInitPrologue at hpro
    dsimp only at hpro
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpro
    rcases hpro with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [List.mem_flatMap] at hbody
    obtain ⟨qi, _, hblk⟩ := hbody
    unfold tmStateBlock at hblk
    dsimp only at hblk
    rw [List.mem_cons] at hblk
    rcases hblk with rfl | hslots
    · rfl
    · rw [List.mem_flatMap] at hslots
      obtain ⟨c, _, hslot⟩ := hslots
      exact tmBranchSlot_isAddSubOnly M qE gE tmProLen (qE.symm qi) c _ ins hslot

/-- Helper: indexing into a `flatMap` of fixed-length blocks `L` over `List.finRange n`. -/
private theorem getElem?_flatMap_finRange {α : Type} {n L : ℕ} (f : Fin n → List α)
    (hlen : ∀ i, (f i).length = L) (i : Fin n) {j : ℕ} (hj : j < L) :
    ((List.finRange n).flatMap f)[i.val * L + j]? = (f i)[j]? := by
  have hgen : ∀ (m : ℕ) (g : Fin m → List α), (∀ k, (g k).length = L) →
      ∀ (k : Fin m), ((List.finRange m).flatMap g)[k.val * L + j]? = (g k)[j]? := by
    intro m
    induction m with
    | zero => intro g _ k; exact Fin.elim0 k
    | succ m ih =>
      intro g hgl k
      rw [List.finRange_succ, List.flatMap_cons]
      cases k using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
        rw [List.getElem?_append_left (by rw [hgl 0]; exact hj)]
      | succ k' =>
        simp only [Fin.val_succ]
        have hpos : (g 0).length ≤ (k'.val + 1) * L + j := by rw [hgl 0]; nlinarith
        rw [List.getElem?_append_right hpos, hgl 0]
        have hsub : (k'.val + 1) * L + j - L = k'.val * L + j := by rw [Nat.succ_mul]; omega
        rw [hsub, List.flatMap_map]
        exact ih (fun r => g r.succ) (fun r => hgl r.succ) k'
  exact hgen n f hlen i

/-- Helper: indexing into a `flatMap` of fixed-length blocks `L` over `List.range n`. -/
private theorem getElem?_flatMap_range {α : Type} {n L : ℕ} (f : ℕ → List α)
    (hlen : ∀ i < n, (f i).length = L) {i j : ℕ} (hi : i < n) (hj : j < L) :
    ((List.range n).flatMap f)[i * L + j]? = (f i)[j]? := by
  have hrg : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [hrg, List.flatMap_map]
  exact getElem?_flatMap_finRange (fun k => f k.val) (fun k => hlen k.val k.isLt) ⟨i, hi⟩ hj

/-- Instruction lookup inside `tmToRAMWith` at a prologue index `k < tmProLen`. -/
private theorem tmToRAMWith_get_prologue {Q Γ : Type} [DecidableEq Q] {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn) {k : ℕ} (hk : k < tmProLen) :
    (tmToRAMWith M qE gE)[k]? = (tmInitPrologue M qE gE)[k]? := by
  unfold tmToRAMWith
  exact List.getElem?_append_left (by simpa using hk)

/-- Instruction lookup inside `tmToRAMWith` at the entry `loadInd 3 1` of state `q`. -/
private theorem tmToRAMWith_get_stateEntry {Q Γ : Type} [DecidableEq Q] {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn) (q : Q) :
    (tmToRAMWith M qE gE)[tmProLen + (qE q).val * (1 + 18 * gn)]? = some (.loadInd 3 1) := by
  unfold tmToRAMWith
  rw [List.getElem?_append_right (by simp)]
  simp only [tmInitPrologue_length, Nat.add_sub_cancel_left]
  have h := getElem?_flatMap_finRange (L := 1 + 18 * gn)
    (fun qi => tmStateBlock M qE gE tmProLen (qE.symm qi))
    (fun qi => tmStateBlock_length M qE gE tmProLen (qE.symm qi))
    (qE q) (j := 0) (by omega)
  simpa [tmStateBlock] using h

/-- Instruction lookup inside `tmToRAMWith` at offset `j < 18` of symbol slot `c < gn` for state `q`. -/
private theorem tmToRAMWith_get_slot {Q Γ : Type} [DecidableEq Q] {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn) (q : Q)
    {c j : ℕ} (hc : c < gn) (hj : j < 18) :
    (tmToRAMWith M qE gE)[tmProLen + (qE q).val * (1 + 18 * gn) + 1 + 18 * c + j]? =
      (tmBranchSlot M qE gE tmProLen q c (tmProLen + (qE q).val * (1 + 18 * gn) + 1 + 18 * c))[j]? := by
  unfold tmToRAMWith
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [tmInitPrologue_length]
  have hsub : tmProLen + (qE q).val * (1 + 18 * gn) + 1 + 18 * c + j - tmProLen =
      (qE q).val * (1 + 18 * gn) + (1 + (c * 18 + j)) := by omega
  rw [hsub]
  have hblk := getElem?_flatMap_finRange (L := 1 + 18 * gn)
    (fun qi => tmStateBlock M qE gE tmProLen (qE.symm qi))
    (fun qi => tmStateBlock_length M qE gE tmProLen (qE.symm qi))
    (qE q) (j := 1 + (c * 18 + j)) (by omega)
  rw [hblk]
  simp only [Equiv.symm_apply_apply, tmStateBlock]
  have h1 : 1 + (c * 18 + j) = (c * 18 + j) + 1 := by omega
  rw [h1, List.getElem?_cons_succ]
  have hslot := getElem?_flatMap_range (n := gn) (L := 18)
    (fun c' => tmBranchSlot M qE gE tmProLen q c'
      (tmProLen + (qE q).val * (1 + 18 * gn) + 1 + 18 * c'))
    (fun c' _ => tmBranchSlot_length M qE gE tmProLen q c' _) hc hj
  simpa [Nat.mul_comm] using hslot

/-- Runtime RAM invariant representing a single-tape TM configuration `(q, tape)` at signed head
position `h : ℤ`. -/
structure RAMSimTMInv {Q Γ : Type} {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn)
    (cfg : TMConfig 1 Q Γ) (h : ℤ) (st : CRState) : Prop where
  -- Not halted.
  not_halted : st.halted = false
  -- PC sits at the entry of `cfg.state`'s block.
  pc_eq : st.pc = tmProLen + (qE cfg.state).val * (1 + 18 * gn)
  -- `reg 1` holds `tmTapeAddr h`.
  head_addr : st.reg 1 = (tmTapeAddr h : ℤ)
  -- `reg 2` holds `0` iff `0 ≤ h` and `1` iff `h < 0`.
  is_neg : st.reg 2 = if 0 ≤ h then 0 else 1
  -- Fixed scratch constants `reg 4 = 1`, `reg 5 = 2`, `reg 7 = 10`.
  c1 : st.reg 4 = 1
  c2 : st.reg 5 = 2
  c10 : st.reg 7 = 10
  -- Every tape coordinate `z : ℤ` is faithfully stored at `reg (tmTapeAddr z)`.
  tape_eq : ∀ z : ℤ, st.reg (tmTapeAddr z) =
    (symCode gE M.blank ((cfg.tapes 0).readRel M.blank (z - h)) : ℤ)

/-- Helper: `readRel` after writing `a` and moving by `d` shifts coordinate by `dirDelta d`. -/
private theorem readRel_step {Γ : Type} (blank a : Γ) (d : Dir) (t : Tape Γ) (z : ℤ) :
    (t.step blank a d).readRel blank z =
      if z + dirDelta d = 0 then a else t.readRel blank (z + dirDelta d) := by
  by_cases hz0 : z + dirDelta d = 0
  · simp only [hz0, ↓reduceIte]
    cases d with
    | S =>
      have hz : z = 0 := by simp [dirDelta] at hz0; exact hz0
      subst hz; rfl
    | R =>
      have hz : z = Int.negSucc 0 := by simp [dirDelta] at hz0; omega
      subst hz; cases hr : t.right <;> simp [Tape.step, Tape.write, Tape.move, Tape.moveRight, hr, Tape.readRel]
    | L =>
      have hz : z = Int.ofNat 1 := by simp [dirDelta] at hz0; change z = (1 : ℤ); omega
      subst hz; cases hl : t.left <;> simp [Tape.step, Tape.write, Tape.move, Tape.moveLeft, hl, Tape.readRel]
  · simp only [hz0, ↓reduceIte]
    cases d with
    | S =>
      simp only [Tape.step, Tape.write, Tape.move, dirDelta, add_zero] at hz0 ⊢
      cases z with
      | ofNat k => cases k with | zero => exact absurd rfl hz0 | succ _ => rfl
      | negSucc _ => rfl
    | R =>
      simp only [Tape.step, Tape.write, Tape.move, Tape.moveRight, dirDelta] at hz0 ⊢
      cases hr : t.right with
      | nil =>
        cases z with
        | ofNat k =>
          have heq : Int.ofNat k + 1 = Int.ofNat (k + 1) := rfl
          rw [heq]; cases k <;> simp [Tape.readRel, hr]
        | negSucc k =>
          cases k with
          | zero => exact absurd (by decide : Int.negSucc 0 + 1 = 0) hz0
          | succ m =>
            have heq : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
            rw [heq]; rfl
      | cons r rs =>
        cases z with
        | ofNat k =>
          have heq : Int.ofNat k + 1 = Int.ofNat (k + 1) := rfl
          rw [heq]; cases k <;> simp [Tape.readRel, hr]
        | negSucc k =>
          cases k with
          | zero => exact absurd (by decide : Int.negSucc 0 + 1 = 0) hz0
          | succ m =>
            have heq : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
            rw [heq]; rfl
    | L =>
      simp only [Tape.step, Tape.write, Tape.move, Tape.moveLeft, dirDelta] at hz0 ⊢
      cases hl : t.left with
      | nil =>
        cases z with
        | ofNat k =>
          cases k with
          | zero =>
            have heq : Int.ofNat 0 + -1 = Int.negSucc 0 := rfl
            rw [heq]; simp [Tape.readRel, hl]
          | succ m =>
            cases m with
            | zero => exact absurd (by decide : Int.ofNat 1 + -1 = 0) hz0
            | succ m' =>
              have heq : Int.ofNat (m' + 2) + -1 = Int.ofNat (m' + 1) := by
                change ((m' + 2 : ℕ) : ℤ) + -1 = ((m' + 1 : ℕ) : ℤ); omega
              rw [heq]; rfl
        | negSucc k =>
          have heq : Int.negSucc k + -1 = Int.negSucc (k + 1) := by omega
          rw [heq]; simp [Tape.readRel, hl]
      | cons l ls =>
        cases z with
        | ofNat k =>
          cases k with
          | zero =>
            have heq : Int.ofNat 0 + -1 = Int.negSucc 0 := rfl
            rw [heq]; simp [Tape.readRel, hl]
          | succ m =>
            cases m with
            | zero => exact absurd (by decide : Int.ofNat 1 + -1 = 0) hz0
            | succ m' =>
              have heq : Int.ofNat (m' + 2) + -1 = Int.ofNat (m' + 1) := by
                change ((m' + 2 : ℕ) : ℤ) + -1 = ((m' + 1 : ℕ) : ℤ); omega
              rw [heq]; rfl
        | negSucc k =>
          have heq : Int.negSucc k + -1 = Int.negSucc (k + 1) := by omega
          rw [heq]; simp [Tape.readRel, hl]

/-- Helper: running `t` steps of `P` from `st` where every intermediate state has all registers
bounded in `bitLen` by `B` (with `P.constBound ≤ B`) incurs `runLogCost ≤ t * 5 * B`. -/
private theorem runLogCost_le_of_regBound {P : CRProgram} {B : ℕ}
    (hPB : P.constBound ≤ B) (hB1 : 1 ≤ B) :
    ∀ (t : ℕ) (st : CRState),
      (∀ k < t, ∀ i, bitLen ((ramRun P st k).reg i) ≤ B) →
      runLogCost P st t ≤ t * (5 * B)
  | 0, _, _ => by simp [runLogCost]
  | t + 1, st, h => by
    rw [runLogCost]
    have h0 : stepLogCost P st ≤ 5 * B :=
      stepLogCost_le_five_mul (h 0 (Nat.zero_lt_succ t)) hPB hB1
    have hrec : runLogCost P (ramStep P st) t ≤ t * (5 * B) :=
      runLogCost_le_of_regBound hPB hB1 t (ramStep P st) (fun k hk i => by
        simpa [ramRun] using h (k + 1) (Nat.succ_lt_succ hk) i)
    have hmul : (t + 1) * (5 * B) = 5 * B + t * (5 * B) := by ring
    omega

/-- Bounded-bitwidth RAM reachability: `RAMReach P B st t st'` asserts that `ramRun P st t = st'`
and every register at every intermediate step `k ≤ t` has `bitLen ≤ B`. -/
private def RAMReach (P : CRProgram) (B : ℕ) (st : CRState) (t : ℕ) (st' : CRState) : Prop :=
  ramRun P st t = st' ∧ ∀ k ≤ t, ∀ i, bitLen ((ramRun P st k).reg i) ≤ B

private theorem RAMReach.refl {P : CRProgram} {B : ℕ} {st : CRState}
    (h : ∀ i, bitLen (st.reg i) ≤ B) : RAMReach P B st 0 st :=
  ⟨rfl, fun k hk i => by
    have hk0 : k = 0 := by omega
    subst hk0
    exact h i⟩

private theorem RAMReach.end_bound {P : CRProgram} {B : ℕ} {st st' : CRState} {t : ℕ}
    (h : RAMReach P B st t st') : ∀ i, bitLen (st'.reg i) ≤ B := fun i => by
  simpa [h.1] using h.2 t (le_refl t) i

private theorem RAMReach.trans {P : CRProgram} {B : ℕ} {st st₁ st₂ : CRState} {t₁ t₂ : ℕ}
    (h₁ : RAMReach P B st t₁ st₁) (h₂ : RAMReach P B st₁ t₂ st₂) :
    RAMReach P B st (t₁ + t₂) st₂ := by
  refine ⟨by rw [ramRun_add, h₁.1, h₂.1], fun k hk i => ?_⟩
  by_cases hlt : k ≤ t₁
  · exact h₁.2 k hlt i
  · rw [show k = t₁ + (k - t₁) by omega, ramRun_add, h₁.1]
    exact h₂.2 (k - t₁) (by omega) i

private theorem RAMReach.one {P : CRProgram} {B : ℕ} {st : CRState} {ins : CRInstr}
    (hh : st.halted = false) (hg : P[st.pc]? = some ins)
    (h0 : ∀ i, bitLen (st.reg i) ≤ B)
    (h1 : ∀ i, bitLen ((execInstr ins st).reg i) ≤ B) :
    RAMReach P B st 1 (execInstr ins st) := by
  have hstep : ramStep P st = execInstr ins st := by simp [ramStep, hh, hg]
  refine ⟨by simpa [ramRun] using hstep, fun k hk i => ?_⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact h0 i
  · simpa [ramRun, hstep] using h1 i

private theorem bitLen_regUpdate_le {B : ℕ} {r : ℕ → ℤ} {d : ℕ} {v : ℤ}
    (hr : ∀ i, bitLen (r i) ≤ B) (hv : bitLen v ≤ B) :
    ∀ i, bitLen (regUpdate r d v i) ≤ B := fun i => by
  by_cases h : i = d
  · subst h; simpa using hv
  · simpa [regUpdate_ne _ h] using hr i

private theorem RAMReach.loadImm {P : CRProgram} {B t pc d : ℕ} {st : CRState}
    {r : ℕ → ℤ} {v : ℤ}
    (h : RAMReach P B st t ⟨pc, r, false⟩) (hg : P[pc]? = some (.loadImm d v)) (hv : bitLen v ≤ B) :
    RAMReach P B st (t + 1) ⟨pc + 1, regUpdate r d v, false⟩ := by
  simpa [execInstr] using h.trans (RAMReach.one rfl hg h.end_bound (bitLen_regUpdate_le h.end_bound hv))

private theorem RAMReach.loadInd {P : CRProgram} {B t pc d ptr idx : ℕ} {st : CRState}
    {r : ℕ → ℤ} {v : ℤ}
    (h : RAMReach P B st t ⟨pc, r, false⟩) (hg : P[pc]? = some (.loadInd d ptr))
    (hidx : (r ptr).toNat = idx) (hv : r idx = v) :
    RAMReach P B st (t + 1) ⟨pc + 1, regUpdate r d v, false⟩ := by
  have h1 := h.trans (RAMReach.one rfl hg h.end_bound (bitLen_regUpdate_le h.end_bound (h.end_bound _)))
  simpa [execInstr, hidx, hv] using h1

private theorem RAMReach.storeInd {P : CRProgram} {B t pc ptr src idx : ℕ} {st : CRState}
    {r : ℕ → ℤ} {v : ℤ}
    (h : RAMReach P B st t ⟨pc, r, false⟩) (hg : P[pc]? = some (.storeInd ptr src))
    (hidx : (r ptr).toNat = idx) (hv : r src = v) :
    RAMReach P B st (t + 1) ⟨pc + 1, regUpdate r idx v, false⟩ := by
  have h1 := h.trans (RAMReach.one rfl hg h.end_bound (bitLen_regUpdate_le h.end_bound (h.end_bound _)))
  simpa [execInstr, hidx, hv] using h1

private theorem RAMReach.add {P : CRProgram} {B t pc d a b : ℕ} {st : CRState}
    {r : ℕ → ℤ} {v : ℤ}
    (h : RAMReach P B st t ⟨pc, r, false⟩) (hg : P[pc]? = some (.add d a b))
    (hval : r a + r b = v) (hv : bitLen v ≤ B) :
    RAMReach P B st (t + 1) ⟨pc + 1, regUpdate r d v, false⟩ := by
  have h1 := h.trans (RAMReach.one rfl hg h.end_bound (by
    simpa [execInstr, hval] using bitLen_regUpdate_le h.end_bound hv))
  simpa [execInstr, hval] using h1

private theorem RAMReach.sub {P : CRProgram} {B t pc d a b : ℕ} {st : CRState}
    {r : ℕ → ℤ} {v : ℤ}
    (h : RAMReach P B st t ⟨pc, r, false⟩) (hg : P[pc]? = some (.sub d a b))
    (hval : r a - r b = v) (hv : bitLen v ≤ B) :
    RAMReach P B st (t + 1) ⟨pc + 1, regUpdate r d v, false⟩ := by
  have h1 := h.trans (RAMReach.one rfl hg h.end_bound (by
    simpa [execInstr, hval] using bitLen_regUpdate_le h.end_bound hv))
  simpa [execInstr, hval] using h1

private theorem RAMReach.jz_zero {P : CRProgram} {B t pc cond target : ℕ} {st : CRState}
    {r : ℕ → ℤ} (h : RAMReach P B st t ⟨pc, r, false⟩) (hg : P[pc]? = some (.jz cond target))
    (hz : r cond = 0) :
    RAMReach P B st (t + 1) ⟨target, r, false⟩ := by
  have h1 := h.trans (RAMReach.one rfl hg h.end_bound h.end_bound)
  simpa [execInstr, hz] using h1

private theorem RAMReach.jz_nz {P : CRProgram} {B t pc cond target : ℕ} {st : CRState}
    {r : ℕ → ℤ} (h : RAMReach P B st t ⟨pc, r, false⟩) (hg : P[pc]? = some (.jz cond target))
    (hnz : r cond ≠ 0) :
    RAMReach P B st (t + 1) ⟨pc + 1, r, false⟩ := by
  have h1 := h.trans (RAMReach.one rfl hg h.end_bound h.end_bound)
  simpa [execInstr, hnz] using h1

private theorem RAMReach.jmp {P : CRProgram} {B t pc target : ℕ} {st : CRState}
    {r : ℕ → ℤ} (h : RAMReach P B st t ⟨pc, r, false⟩) (hg : P[pc]? = some (.jmp target)) :
    RAMReach P B st (t + 1) ⟨target, r, false⟩ := by
  simpa [execInstr] using h.trans (RAMReach.one rfl hg h.end_bound h.end_bound)

private theorem RAMReach.halt {P : CRProgram} {B t pc : ℕ} {st : CRState}
    {r : ℕ → ℤ} (h : RAMReach P B st t ⟨pc, r, false⟩) (hg : P[pc]? = some .halt) :
    RAMReach P B st (t + 1) ⟨pc, r, true⟩ := by
  simpa [execInstr] using h.trans (RAMReach.one rfl hg h.end_bound h.end_bound)

/-- Helper: `initReg x (10 + m) = if x[m]?.getD false then 1 else 0`. -/
private theorem initReg_ten_add_eq (x : List Bool) (m : ℕ) :
    initReg x (10 + m) = if x[m]?.getD false then 1 else 0 := by
  unfold initReg
  have h0 : 10 + m ≠ 0 := by omega
  have h10 : 10 ≤ 10 + m := by omega
  have hsub : 10 + m - 10 = m := by omega
  simp only [h0, h10, hsub, ↓reduceIte]
  cases x[m]? with
  | none => rfl
  | some b => cases b <;> rfl

/-- Helper: reading `(tmInit M x).tapes 0` at signed coordinate `z : ℤ`. -/
private theorem tmInit_readRel {Q Γ : Type} (M : CRSingleTM Q Γ) (x : List Bool) (z : ℤ) :
    ((tmInit M x).tapes 0).readRel M.blank z =
      if 0 ≤ z ∧ z < (x.length : ℤ) then
        if x[z.toNat]?.getD false then M.sym1 else M.sym0
      else M.blank := by
  cases z with
  | negSucc k =>
    have hnot : ¬ (0 ≤ Int.negSucc k ∧ Int.negSucc k < (x.length : ℤ)) := by omega
    simp only [hnot, ↓reduceIte]
    cases x <;> simp [tmInit, Tape.ofList, Tape.blankTape, Tape.readRel]
  | ofNat k =>
    by_cases hk : k < x.length
    · have hcond : 0 ≤ (k : ℤ) ∧ (k : ℤ) < (x.length : ℤ) := by omega
      simp only [Int.ofNat_eq_natCast, hcond, and_self, ↓reduceIte, Int.toNat_natCast]
      cases x with
      | nil => simp at hk
      | cons b bs =>
        cases k with
        | zero => simp [tmInit, Tape.ofList, Tape.readRel]
        | succ k' =>
          have hlt : k' < bs.length := by simp only [List.length_cons] at hk; omega
          simp [tmInit, Tape.ofList, Tape.readRel, hlt]
    · have hnot : ¬ (0 ≤ (k : ℤ) ∧ (k : ℤ) < (x.length : ℤ)) := by omega
      simp only [Int.ofNat_eq_natCast, hnot, ↓reduceIte]
      cases x with
      | nil => cases k <;> simp [tmInit, Tape.ofList, Tape.blankTape, Tape.readRel]
      | cons b bs =>
        cases k with
        | zero => simp at hk
        | succ k' =>
          simp [tmInit, Tape.ofList, Tape.readRel,
            List.getElem?_eq_none (by simp at hk; omega : bs.length ≤ k')]

/-- Prologue simulation lemma: running the compact 22-instruction prologue of `tmToRAMWith M qE gE`
from `ramInit x` reaches `RAMSimTMInv M qE gE (tmInit M x) 0` in at most `14 * x.length + 10` unit
steps, keeping every register bit-length bounded by `max (bitLen (2 * x.length + 20)) P.constBound`. -/
private theorem tmToRAMWith_prologue_sim {Q Γ : Type} [DecidableEq Q] {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn) (x : List Bool) :
    ∃ (t₀ : ℕ),
      t₀ ≤ 14 * x.length + 10 ∧
      RAMSimTMInv M qE gE (tmInit M x) 0 (ramRun (tmToRAMWith M qE gE) (ramInit x) t₀) ∧
      (∀ k ≤ t₀, ∀ i, bitLen ((ramRun (tmToRAMWith M qE gE) (ramInit x) k).reg i) ≤
        max (bitLen ((2 * x.length + 20 : ℕ) : ℤ)) (tmToRAMWith M qE gE).constBound) := by
  set P := tmToRAMWith M qE gE
  set n := x.length
  set B := max (bitLen ((2 * n + 20 : ℕ) : ℤ)) P.constBound
  have hB_pb : P.constBound ≤ B := le_max_right _ _
  have hB2 : 2 ≤ B := le_trans P.two_le_constBound hB_pb
  have hB_nat : ∀ m ≤ 2 * n + 20, bitLen (m : ℤ) ≤ B := fun m hm =>
    le_trans (bitLen_mono_nat hm) (le_max_left _ _)
  have hB_int : ∀ (v : ℤ), 0 ≤ v → v ≤ ((2 * n + 20 : ℕ) : ℤ) → bitLen v ≤ B := fun v h0 hhi => by
    have : v = (v.toNat : ℤ) := by omega
    rw [this]; exact hB_nat v.toNat (by omega)
  have hget : ∀ k < tmProLen, P[k]? = (tmInitPrologue M qE gE)[k]? :=
    fun k hk => tmToRAMWith_get_prologue M qE gE hk
  have hsym0_le : bitLen (symCode gE M.blank M.sym0 : ℤ) ≤ B := by
    have hp := hget 3 (by decide); simp [tmInitPrologue] at hp
    have hc := P.constBound_le (List.mem_of_getElem? hp)
    simp only [CRInstr.constBound] at hc
    omega
  have hsym1_le : bitLen (symCode gE M.blank M.sym1 : ℤ) ≤ B := by
    have hp := hget 4 (by decide); simp [tmInitPrologue] at hp
    have hc := P.constBound_le (List.mem_of_getElem? hp)
    simp only [CRInstr.constBound] at hc
    omega
  have hinit_B : ∀ i, bitLen (initReg x i) ≤ B := fun i => by
    have h := bitLen_initReg_le x i; unfold maxInputBitLen at h
    have hbn : bitLen (x.length : ℤ) ≤ B := hB_nat x.length (by omega)
    omega
  -- Phase 1: Setup constants (pc 0 -> 5, 5 steps)
  have s0 : RAMReach P B (ramInit x) 0 ⟨0, initReg x, false⟩ := RAMReach.refl hinit_B
  have s1 := s0.loadImm (by rw [hget 0 (by decide)]; rfl) (hB_int 1 (by omega) (by omega))
  have s2 := s1.loadImm (by rw [hget 1 (by decide)]; rfl) (hB_int 2 (by omega) (by omega))
  have s3 := s2.loadImm (by rw [hget 2 (by decide)]; rfl) (hB_int 10 (by omega) (by omega))
  have s4 := s3.loadImm (by rw [hget 3 (by decide)]; rfl) hsym0_le
  have s5 := s4.loadImm (by rw [hget 4 (by decide)]; rfl) hsym1_le
  -- Loop invariant at pc = 5 for remaining count `m ≤ n`
  let loopInv (m : ℕ) (r : ℕ → ℤ) : Prop :=
    m ≤ n ∧ r 0 = (m : ℤ) ∧ r 4 = 1 ∧ r 5 = 2 ∧ r 7 = 10 ∧
    r 8 = (symCode gE M.blank M.sym0 : ℤ) ∧ r 9 = (symCode gE M.blank M.sym1 : ℤ) ∧
    (∀ j, 10 ≤ j → j < 10 + m → r j = initReg x j) ∧
    (∀ j, 10 + m ≤ j →
      r j = if 2 * m + 10 ≤ j ∧ j < 2 * n + 10 ∧ j % 2 = 0 then
              (symCode gE M.blank (if x[(j - 10) / 2]?.getD false then M.sym1 else M.sym0) : ℤ)
            else 0) ∧
    (∀ i, bitLen (r i) ≤ B)
  have hloop : ∀ (m : ℕ) (r : ℕ → ℤ), loopInv m r →
      ∃ (tl : ℕ) (r19 : ℕ → ℤ), tl ≤ 14 * m + 1 ∧
        RAMReach P B ⟨5, r, false⟩ tl ⟨19, r19, false⟩ ∧
        r19 4 = 1 ∧ r19 5 = 2 ∧ r19 7 = 10 ∧
        (∀ z : ℤ, r19 (tmTapeAddr z) =
          (symCode gE M.blank (((tmInit M x).tapes 0).readRel M.blank z) : ℤ)) := by
    intro m
    induction m with
    | zero =>
      intro r ⟨_, hr0, hr4, hr5, hr7, _, _, _, htap, hrb⟩
      have sj := (RAMReach.refl hrb).jz_zero (by rw [hget 5 (by decide)]; rfl) (by simpa using hr0)
      refine ⟨1, r, by omega, sj, hr4, hr5, hr7, fun z => ?_⟩
      rw [htap (tmTapeAddr z) (by have := ten_le_tmTapeAddr z; omega), tmInit_readRel]
      by_cases hz : 0 ≤ z ∧ z < (x.length : ℤ)
      · have hc : 2 * 0 + 10 ≤ tmTapeAddr z ∧ tmTapeAddr z < 2 * n + 10 ∧ tmTapeAddr z % 2 = 0 := by
          unfold tmTapeAddr; simp only [hz.1, ↓reduceIte]; omega
        have hdiv : (tmTapeAddr z - 10) / 2 = z.toNat := by unfold tmTapeAddr; simp only [hz.1, ↓reduceIte]; omega
        simp only [hz, and_self, hc, hdiv, ↓reduceIte]
      · have hnc : ¬ (2 * 0 + 10 ≤ tmTapeAddr z ∧ tmTapeAddr z < 2 * n + 10 ∧ tmTapeAddr z % 2 = 0) := by
          unfold tmTapeAddr; split_ifs <;> omega
        simp only [hz, hnc, ↓reduceIte, symCode_blank]; rfl
    | succ m' ih =>
      intro r ⟨hmn, hr0, hr4, hr5, hr7, hr8, hr9, hlow, htap, hrb⟩
      have hsrc : r (10 + m') = initReg x (10 + m') := hlow (10 + m') (by omega) (by omega)
      have t1 := (RAMReach.refl hrb).jz_nz (by rw [hget 5 (by decide)]; rfl) (by omega)
      have t2 := t1.sub (v := (m' : ℤ)) (by rw [hget 6 (by decide)]; rfl) (by omega) (hB_nat m' (by omega))
      have t3 := t2.add (v := ((10 + m' : ℕ) : ℤ)) (by rw [hget 7 (by decide)]; rfl)
        (by rw [regUpdate_same, regUpdate_ne _ (by omega : (7 : ℕ) ≠ 6), hr7]; omega)
        (hB_nat (10 + m') (by omega))
      have t4 := t3.loadInd (idx := 10 + m') (v := initReg x (10 + m'))
        (by rw [hget 8 (by decide)]; rfl) (by rw [regUpdate_same, Int.toNat_natCast])
        (by rw [regUpdate_ne _ (by omega : 10 + m' ≠ 1), regUpdate_ne _ (by omega : 10 + m' ≠ 6)]; exact hsrc)
      have t5 := t4.loadImm (by rw [hget 9 (by decide)]; rfl) (hB_int 0 (by omega) (by omega))
      have t6 := t5.storeInd (idx := 10 + m') (v := 0)
        (by rw [hget 10 (by decide)]; rfl)
        (by rw [regUpdate_ne _ (by omega : (1 : ℕ) ≠ 2), regUpdate_ne _ (by omega : (1 : ℕ) ≠ 3),
          regUpdate_same, Int.toNat_natCast])
        (by rw [regUpdate_same])
      have t7 := t6.add (v := ((2 * m' : ℕ) : ℤ)) (by rw [hget 11 (by decide)]; rfl)
        (by rw [regUpdate_ne _ (by omega : (6 : ℕ) ≠ 10 + m'), regUpdate_ne _ (by omega : (6 : ℕ) ≠ 2),
          regUpdate_ne _ (by omega : (6 : ℕ) ≠ 3), regUpdate_ne _ (by omega : (6 : ℕ) ≠ 1), regUpdate_same]; omega)
        (hB_nat (2 * m') (by omega))
      have t8 := t7.add (v := ((2 * m' + 10 : ℕ) : ℤ)) (by rw [hget 12 (by decide)]; rfl)
        (by rw [regUpdate_same, regUpdate_ne _ (by omega : (7 : ℕ) ≠ 6),
          regUpdate_ne _ (by omega : (7 : ℕ) ≠ 10 + m'), regUpdate_ne _ (by omega : (7 : ℕ) ≠ 2),
          regUpdate_ne _ (by omega : (7 : ℕ) ≠ 3), regUpdate_ne _ (by omega : (7 : ℕ) ≠ 1),
          regUpdate_ne _ (by omega : (7 : ℕ) ≠ 6), hr7]; omega)
        (hB_nat (2 * m' + 10) (by omega))
      -- Abbreviate the register file `r8` after step `t8` (at pc = 13)
      set r8 := regUpdate (regUpdate (regUpdate (regUpdate (regUpdate (regUpdate (regUpdate r
        6 (m' : ℤ)) 1 ((10 + m' : ℕ) : ℤ)) 3 (initReg x (10 + m'))) 2 0) (10 + m') 0)
        6 ((2 * m' : ℕ) : ℤ)) 6 ((2 * m' + 10 : ℕ) : ℤ)
      have hr8_eq : ∀ k, k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → k ≠ 10 + m' → r8 k = r k :=
        fun k h1 h2 h3 h6 hsrc' => by
          simp only [r8, regUpdate_ne _ h6, regUpdate_ne _ hsrc', regUpdate_ne _ h2,
            regUpdate_ne _ h3, regUpdate_ne _ h1]
      have hr8_3 : r8 3 = initReg x (10 + m') := by
        simp only [r8, regUpdate_ne _ (by omega : (3 : ℕ) ≠ 6),
          regUpdate_ne _ (by omega : (3 : ℕ) ≠ 10 + m'), regUpdate_ne _ (by omega : (3 : ℕ) ≠ 2),
          regUpdate_same]
      have hr8_6 : r8 6 = ((2 * m' + 10 : ℕ) : ℤ) := by simp only [r8, regUpdate_same]
      have hr8_src : r8 (10 + m') = 0 := by
        simp only [r8, regUpdate_ne _ (by omega : 10 + m' ≠ 6), regUpdate_same]
      have hfinish_iter : ∀ (b : Bool) (d : ℕ) (r' : ℕ → ℤ),
          x[m']?.getD false = b → d ≤ 14 →
          RAMReach P B ⟨5, r, false⟩ d ⟨5, r', false⟩ →
          r' 0 = (m' : ℤ) → r' 4 = 1 → r' 5 = 2 → r' 7 = 10 →
          r' 8 = (symCode gE M.blank M.sym0 : ℤ) → r' 9 = (symCode gE M.blank M.sym1 : ℤ) →
          r' (2 * m' + 10) = (symCode gE M.blank (if b then M.sym1 else M.sym0) : ℤ) →
          (∀ j ≥ 10, j ≠ 2 * m' + 10 → j ≠ 10 + m' → r' j = r j) →
          (2 * m' + 10 ≠ 10 + m' → r' (10 + m') = 0) →
          ∃ (tl : ℕ) (r19 : ℕ → ℤ), tl ≤ 14 * (m' + 1) + 1 ∧
            RAMReach P B ⟨5, r, false⟩ tl ⟨19, r19, false⟩ ∧
            r19 4 = 1 ∧ r19 5 = 2 ∧ r19 7 = 10 ∧
            (∀ z : ℤ, r19 (tmTapeAddr z) =
              (symCode gE M.blank (((tmInit M x).tapes 0).readRel M.blank z) : ℤ)) := by
        intro b d r' hb hd hrd e0 e4 e5 e7 e8 e9 edst eoth esrc
        have hinv' : loopInv m' r' := by
          refine ⟨by omega, e0, e4, e5, e7, e8, e9, ?_, ?_, hrd.end_bound⟩
          · intro j hj10 hjm
            rw [eoth j hj10 (by omega) (by omega)]; exact hlow j hj10 (by omega)
          · intro j hjm
            by_cases hjd : j = 2 * m' + 10
            · subst hjd
              have hc : 2 * m' + 10 ≤ 2 * m' + 10 ∧ 2 * m' + 10 < 2 * n + 10 ∧ (2 * m' + 10) % 2 = 0 := by omega
              have hdiv : (2 * m' + 10 - 10) / 2 = m' := by omega
              simp only [hc, and_self, ↓reduceIte, hdiv, hb, edst]
            · by_cases hjs : j = 10 + m'
              · subst hjs
                have hnc : ¬ (2 * m' + 10 ≤ 10 + m' ∧ 10 + m' < 2 * n + 10 ∧ (10 + m') % 2 = 0) := by omega
                simp only [hnc, ↓reduceIte]
                exact esrc (by omega)
              · rw [eoth j (by omega) hjd hjs, htap j (by omega)]
                have hiff : (2 * (m' + 1) + 10 ≤ j ∧ j < 2 * n + 10 ∧ j % 2 = 0) ↔
                    (2 * m' + 10 ≤ j ∧ j < 2 * n + 10 ∧ j % 2 = 0) := by omega
                simp only [hiff]
        obtain ⟨tl, r19, htl, hr19, h4, h5, h7, htap'⟩ := ih r' hinv'
        exact ⟨d + tl, r19, by omega, hrd.trans hr19, h4, h5, h7, htap'⟩
      cases hb : x[m']?.getD false
      · have hv0 : initReg x (10 + m') = 0 := by rw [initReg_ten_add_eq, hb]; rfl
        have t9 := t8.jz_zero (by rw [hget 13 (by decide)]; rfl) (by rw [hr8_3, hv0])
        have t10 := t9.storeInd (idx := 2 * m' + 10) (v := (symCode gE M.blank M.sym0 : ℤ))
          (by rw [hget 16 (by decide)]; rfl) (by rw [hr8_6, Int.toNat_natCast])
          (by rw [hr8_eq 8 (by omega) (by omega) (by omega) (by omega) (by omega), hr8])
        have t11 := t10.sub (v := (m' : ℤ)) (by rw [hget 17 (by decide)]; rfl)
          (by rw [regUpdate_ne _ (by omega : (0 : ℕ) ≠ 2 * m' + 10),
            regUpdate_ne _ (by omega : (4 : ℕ) ≠ 2 * m' + 10),
            hr8_eq 0 (by omega) (by omega) (by omega) (by omega) (by omega),
            hr8_eq 4 (by omega) (by omega) (by omega) (by omega) (by omega), hr0, hr4]; omega)
          (hB_nat m' (by omega))
        have t12 := t11.jmp (by rw [hget 18 (by decide)]; rfl)
        exact hfinish_iter false 12 _ hb (by omega) t12
          (regUpdate_same _ _ _)
          (by rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
            hr8_eq 4 (by omega) (by omega) (by omega) (by omega) (by omega), hr4])
          (by rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
            hr8_eq 5 (by omega) (by omega) (by omega) (by omega) (by omega), hr5])
          (by rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
            hr8_eq 7 (by omega) (by omega) (by omega) (by omega) (by omega), hr7])
          (by rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
            hr8_eq 8 (by omega) (by omega) (by omega) (by omega) (by omega), hr8])
          (by rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
            hr8_eq 9 (by omega) (by omega) (by omega) (by omega) (by omega), hr9])
          (by rw [regUpdate_ne _ (by omega : 2 * m' + 10 ≠ 0), regUpdate_same]; rfl)
          (fun j hj10 hjd hjs => by
            rw [regUpdate_ne _ (by omega : j ≠ 0), regUpdate_ne _ hjd,
              hr8_eq j (by omega) (by omega) (by omega) (by omega) hjs])
          (fun hne => by
            rw [regUpdate_ne _ (by omega : 10 + m' ≠ 0), regUpdate_ne _ (Ne.symm hne), hr8_src])
      · have hv1 : initReg x (10 + m') = 1 := by rw [initReg_ten_add_eq, hb]; rfl
        have t9 := t8.jz_nz (by rw [hget 13 (by decide)]; rfl) (by rw [hr8_3, hv1]; omega)
        have t10 := t9.storeInd (idx := 2 * m' + 10) (v := (symCode gE M.blank M.sym1 : ℤ))
          (by rw [hget 14 (by decide)]; rfl) (by rw [hr8_6, Int.toNat_natCast])
          (by rw [hr8_eq 9 (by omega) (by omega) (by omega) (by omega) (by omega), hr9])
        have t11 := t10.jmp (by rw [hget 15 (by decide)]; rfl)
        have t12 := t11.sub (v := (m' : ℤ)) (by rw [hget 17 (by decide)]; rfl)
          (by rw [regUpdate_ne _ (by omega : (0 : ℕ) ≠ 2 * m' + 10),
            regUpdate_ne _ (by omega : (4 : ℕ) ≠ 2 * m' + 10),
            hr8_eq 0 (by omega) (by omega) (by omega) (by omega) (by omega),
            hr8_eq 4 (by omega) (by omega) (by omega) (by omega) (by omega), hr0, hr4]; omega)
          (hB_nat m' (by omega))
        have t13 := t12.jmp (by rw [hget 18 (by decide)]; rfl)
        exact hfinish_iter true 13 _ hb (by omega) t13
          (regUpdate_same _ _ _)
          (by rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
            hr8_eq 4 (by omega) (by omega) (by omega) (by omega) (by omega), hr4])
          (by rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
            hr8_eq 5 (by omega) (by omega) (by omega) (by omega) (by omega), hr5])
          (by rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
            hr8_eq 7 (by omega) (by omega) (by omega) (by omega) (by omega), hr7])
          (by rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
            hr8_eq 8 (by omega) (by omega) (by omega) (by omega) (by omega), hr8])
          (by rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
            hr8_eq 9 (by omega) (by omega) (by omega) (by omega) (by omega), hr9])
          (by rw [regUpdate_ne _ (by omega : 2 * m' + 10 ≠ 0), regUpdate_same]; rfl)
          (fun j hj10 hjd hjs => by
            rw [regUpdate_ne _ (by omega : j ≠ 0), regUpdate_ne _ hjd,
              hr8_eq j (by omega) (by omega) (by omega) (by omega) hjs])
          (fun hne => by
            rw [regUpdate_ne _ (by omega : 10 + m' ≠ 0), regUpdate_ne _ (Ne.symm hne), hr8_src])
  -- Apply `hloop n` after `s5`
  let r5 := regUpdate (regUpdate (regUpdate (regUpdate (regUpdate (initReg x) 4 1) 5 2) 7 10)
    8 (symCode gE M.blank M.sym0 : ℤ)) 9 (symCode gE M.blank M.sym1 : ℤ)
  have hinv0 : loopInv n r5 := by
    refine ⟨le_refl n,
      by dsimp only [r5]; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
        regUpdate_ne _ (by omega), regUpdate_ne _ (by omega)]; rfl,
      by dsimp only [r5]; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
        regUpdate_ne _ (by omega), regUpdate_same],
      by dsimp only [r5]; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
        regUpdate_same],
      by dsimp only [r5]; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), regUpdate_same],
      by dsimp only [r5]; rw [regUpdate_ne _ (by omega), regUpdate_same],
      by dsimp only [r5]; exact regUpdate_same _ _ _, ?_, ?_, s5.end_bound⟩
    · intro j hj10 _
      dsimp only [r5]
      rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
        regUpdate_ne _ (by omega), regUpdate_ne _ (by omega)]
    · intro j hjn
      have hnex : ¬ (2 * n + 10 ≤ j ∧ j < 2 * n + 10 ∧ j % 2 = 0) := by omega
      simp only [hnex, ↓reduceIte]
      dsimp only [r5]
      rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
        regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), regUpdate_ne _ (by omega)]
      unfold initReg
      have h0 : j ≠ 0 := by omega
      have h10 : 10 ≤ j := by omega
      have hnone : x[j - 10]? = none := List.getElem?_eq_none (by omega)
      simp [h0, h10, hnone]
  obtain ⟨tl, r19, htl, hr19, h19_4, h19_5, h19_7, h19_tap⟩ := hloop n r5 hinv0
  -- Finish (pc 19 -> startPC, 3 steps)
  have sf1 := hr19.loadImm (by rw [hget 19 (by decide)]; rfl) (hB_int 10 (by omega) (by omega))
  have sf2 := sf1.loadImm (by rw [hget 20 (by decide)]; rfl) (hB_int 0 (by omega) (by omega))
  have sf3 := sf2.jmp (by rw [hget 21 (by decide)]; rfl)
  have htotal := s5.trans sf3
  refine ⟨_, by omega, ?_, htotal.2⟩
  rw [htotal.1]
  refine ⟨rfl, rfl,
    by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_same]; rfl,
    by dsimp only; exact regUpdate_same _ _ _,
    by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), h19_4],
    by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), h19_5],
    by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), h19_7], fun z => ?_⟩
  have hge10 := ten_le_tmTapeAddr z
  dsimp only
  rw [regUpdate_ne _ (by omega : tmTapeAddr z ≠ 2),
    regUpdate_ne _ (by omega : tmTapeAddr z ≠ 1), sub_zero]
  exact h19_tap z

/-- Step simulation lemma for `tmToRAMWith`: from any `RAMSimTMInv M qE gE cfg h st` with all
registers bounded in `bitLen` by `B` (where `bitLen (2 * (|h| + 1) + 20) ≤ B` and
`P.constBound ≤ B`), `tmToRAMWith` faithfully executes one TM step in at most `4 * gn + 14` unit
steps, either halting with `reg 0 = 1 ↔ cfg.state = M.accept` (when `tmStep M cfg = none`) or
reaching `RAMSimTMInv M qE gE cfg' (h + dirDelta d) st'` (when `tmStep M cfg = some cfg'`). -/
private theorem tmToRAMWith_step_sim {Q Γ : Type} [DecidableEq Q] {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn)
    {cfg : TMConfig 1 Q Γ} {h : ℤ} {st : CRState} {B : ℕ}
    (hinv : RAMSimTMInv M qE gE cfg h st)
    (hB_pb : (tmToRAMWith M qE gE).constBound ≤ B)
    (hB_addr : bitLen ((2 * (h.natAbs + 1) + 20 : ℕ) : ℤ) ≤ B)
    (hreg_B : ∀ i, bitLen (st.reg i) ≤ B) :
    match tmStep M cfg with
    | none =>
        ∃ (t : ℕ) (st' : CRState), t ≤ 4 * gn + 14 ∧
          RAMReach (tmToRAMWith M qE gE) B st t st' ∧
          st'.halted = true ∧
          (st'.reg 0 ≠ 0 ↔ cfg.state = M.accept)
    | some cfg' =>
        ∃ (t : ℕ) (h' : ℤ) (st' : CRState), t ≤ 4 * gn + 14 ∧
          h'.natAbs ≤ h.natAbs + 1 ∧
          RAMReach (tmToRAMWith M qE gE) B st t st' ∧
          RAMSimTMInv M qE gE cfg' h' st' := by
  set P := tmToRAMWith M qE gE
  have hB2 : 2 ≤ B := le_trans P.two_le_constBound hB_pb
  have hB_nat : ∀ m ≤ 2 * (h.natAbs + 1) + 20, bitLen (m : ℤ) ≤ B := fun m hm =>
    le_trans (bitLen_mono_nat hm) hB_addr
  have hB_int : ∀ (v : ℤ), 0 ≤ v → v ≤ ((2 * (h.natAbs + 1) + 20 : ℕ) : ℤ) → bitLen v ≤ B :=
    fun v h0 hhi => by
      have : v = (v.toNat : ℤ) := by omega
      rw [this]; exact hB_nat v.toNat (by omega)
  have hst_eq : st = ⟨tmProLen + (qE cfg.state).val * (1 + 18 * gn), st.reg, false⟩ := by
    cases st; simp only [CRState.mk.injEq]; exact ⟨hinv.pc_eq, trivial, hinv.not_halted⟩
  set base := tmProLen + (qE cfg.state).val * (1 + 18 * gn)
  set a := (cfg.tapes 0).head
  set c := symCode gE M.blank a
  have hc_lt : c < gn := symCode_lt gE M.blank a
  have hha_toNat : (st.reg 1).toNat = tmTapeAddr h := by rw [hinv.head_addr]; simp
  have hread_head : st.reg (tmTapeAddr h) = (c : ℤ) := by
    have ht := hinv.tape_eq h
    simp only [sub_self, Tape.readRel] at ht
    exact ht
  -- Step 1: `loadInd 3 1` at `base` reads `c` into `reg 3`
  have s_entry : RAMReach P B st 1 ⟨base + 1, regUpdate st.reg 3 (c : ℤ), false⟩ := by
    rw [hst_eq]
    have hreg_B' : ∀ i, bitLen ((⟨base, st.reg, false⟩ : CRState).reg i) ≤ B := hreg_B
    exact (RAMReach.refl hreg_B').loadInd (tmToRAMWith_get_stateEntry M qE gE cfg.state)
      hha_toNat hread_head
  -- Helper: scanning past `k ≤ c` mismatched slots takes `4 * k` steps, changing only `reg 6`
  have hscan : ∀ k ≤ c, ∃ r : ℕ → ℤ,
      RAMReach P B ⟨base + 1, regUpdate st.reg 3 (c : ℤ), false⟩ (4 * k)
        ⟨base + 1 + 18 * k, r, false⟩ ∧
      ∀ i ≠ 6, r i = regUpdate st.reg 3 (c : ℤ) i := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨_, RAMReach.refl s_entry.end_bound, fun _ _ => rfl⟩
    | succ k' ih =>
      intro hkc
      obtain ⟨r, hr, hro⟩ := ih (by omega)
      have hk_lt : k' < gn := by omega
      have hslot_c : bitLen (k' : ℤ) ≤ B := by
        have hg := tmToRAMWith_get_slot M qE gE cfg.state hk_lt (j := 0) (by omega)
        simp only [tmBranchSlot, List.cons_append, List.getElem?_cons_zero] at hg
        have hc' := P.constBound_le (List.mem_of_getElem? hg); simp only [CRInstr.constBound] at hc'; omega
      have hg0 := tmToRAMWith_get_slot M qE gE cfg.state hk_lt (j := 0) (by omega)
      have hg1 := tmToRAMWith_get_slot M qE gE cfg.state hk_lt (j := 1) (by omega)
      have hg2 := tmToRAMWith_get_slot M qE gE cfg.state hk_lt (j := 2) (by omega)
      have hg3 := tmToRAMWith_get_slot M qE gE cfg.state hk_lt (j := 3) (by omega)
      simp only [tmBranchSlot, List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ] at hg0 hg1 hg2 hg3
      have hr3 : r 3 = (c : ℤ) := by rw [hro 3 (by omega), regUpdate_same]
      have hdiff_B : bitLen ((c : ℤ) - (k' : ℤ)) ≤ B := by
        have hcc : bitLen (c : ℤ) ≤ B := by simpa using s_entry.end_bound 3
        rw [show ((c : ℤ) - (k' : ℤ)) = ((c - k' : ℕ) : ℤ) by omega]
        exact le_trans (bitLen_mono_nat (by omega : c - k' ≤ c)) hcc
      have s1 := hr.loadImm (by simpa using hg0) hslot_c
      have s2 := s1.sub (v := (c : ℤ) - (k' : ℤ)) (by simpa using hg1)
        (by rw [regUpdate_ne _ (by omega : (3 : ℕ) ≠ 6), regUpdate_same, hr3]) hdiff_B
      have s3 := s2.jz_nz (by rw [show base + 1 + 18 * k' + 1 + 1 = base + 1 + 18 * k' + 2 by omega]; exact hg2)
        (by simp only [regUpdate_same]; omega)
      have s4 := s3.jmp (by rw [show base + 1 + 18 * k' + 1 + 1 + 1 = base + 1 + 18 * k' + 3 by omega]; exact hg3)
      have hpc : base + 1 + 18 * k' + 18 = base + 1 + 18 * (k' + 1) := by omega
      rw [hpc] at s4
      refine ⟨_, by simpa [Nat.mul_succ] using s4, fun i hi => ?_⟩
      simp only [regUpdate_ne _ hi, hro i hi]
  obtain ⟨r_slot, hr_slot, hr_slot_o⟩ := hscan c (le_refl c)
  -- Match on slot `c`: 3 header steps reach `base + 1 + 18 * c + 4`
  have hslot_c_B : bitLen (c : ℤ) ≤ B := by simpa using s_entry.end_bound 3
  have hg0 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 0) (by omega)
  have hg1 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 1) (by omega)
  have hg2 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 2) (by omega)
  simp only [tmBranchSlot, List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ] at hg0 hg1 hg2
  have hr3_slot : r_slot 3 = (c : ℤ) := by rw [hr_slot_o 3 (by omega), regUpdate_same]
  have sm1 := hr_slot.loadImm (by simpa using hg0) hslot_c_B
  have sm2 := sm1.sub (v := 0) (by simpa using hg1)
    (by rw [regUpdate_ne _ (by omega : (3 : ℕ) ≠ 6), regUpdate_same, hr3_slot, sub_self])
    (hB_int 0 (by omega) (by omega))
  have sm3 := sm2.jz_zero (by rw [show base + 1 + 18 * c + 1 + 1 = base + 1 + 18 * c + 2 by omega]; exact hg2)
    (regUpdate_same _ _ _)
  have hpre := s_entry.trans sm3
  set r_body := regUpdate (regUpdate r_slot 6 (c : ℤ)) 6 0
  have hr_body_eq : ∀ i, i ≠ 3 → i ≠ 6 → r_body i = st.reg i := fun i h3 h6 => by
    simp only [r_body, regUpdate_ne _ h6, hr_slot_o i h6, regUpdate_ne _ h3]
  -- Now inspect `tmStep M cfg` via `M.delta cfg.state (fun _ => a)`
  have hhead_fn : (fun i : Fin 1 => (cfg.tapes i).head) = (fun _ => a) := by
    funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl
  have hdec : symDecode gE M.blank c = a := symDecode_symCode gE M.blank a
  unfold tmStep
  rw [hhead_fn]
  cases hdel : M.delta cfg.state (fun _ => a) with
  | none =>
    simp only
    have hg4 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 4) (by omega)
    have hg5 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 5) (by omega)
    simp only [tmBranchSlot, hdec, hdel, List.cons_append, List.getElem?_cons_succ] at hg4 hg5
    have sh1 := hpre.loadImm hg4 (by
      by_cases hacc : cfg.state = M.accept <;> simp only [hacc, ↓reduceIte] <;>
        exact hB_int _ (by omega) (by omega))
    have sh2 := sh1.halt (by rw [show base + 1 + 18 * c + 4 + 1 = base + 1 + 18 * c + 5 by omega]; exact hg5)
    refine ⟨_, _, by omega, sh2, rfl, ?_⟩
    simp only [regUpdate_same]
    split_ifs with hacc <;> simp [hacc]
  | some qa =>
    rcases qa with ⟨q', acts⟩
    simp only
    set w := (acts 0).1
    set d := (acts 0).2
    set wCode := (symCode gE M.blank w : ℤ)
    have hslot_get : ∀ j < 18,
        P[base + 1 + 18 * c + j]? =
          (tmBranchSlot M qE gE tmProLen cfg.state c (base + 1 + 18 * c))[j]? :=
      fun j hj => tmToRAMWith_get_slot M qE gE cfg.state hc_lt hj
    have hg4 : P[base + 1 + 18 * c + 4]? = some (.loadImm 6 wCode) := by
      rw [hslot_get 4 (by omega)]; unfold tmBranchSlot; dsimp only; simp only [hdec, hdel]
      cases (acts 0).2 <;> rfl
    have hg5 : P[base + 1 + 18 * c + 5]? = some (.storeInd 1 6) := by
      rw [hslot_get 5 (by omega)]; unfold tmBranchSlot; dsimp only; simp only [hdec, hdel]
      cases (acts 0).2 <;> rfl
    have hg17 : P[base + 1 + 18 * c + 17]? = some (.jmp (tmProLen + (qE q').val * (1 + 18 * gn))) := by
      rw [hslot_get 17 (by omega)]; unfold tmBranchSlot; dsimp only; simp only [hdec, hdel]
      cases (acts 0).2 <;> rfl
    have hwB : bitLen wCode ≤ B := by
      have hc' := P.constBound_le (List.mem_of_getElem? hg4)
      simp only [CRInstr.constBound] at hc'; omega
    have sw1 := hpre.loadImm hg4 hwB
    have sw2 := sw1.storeInd (idx := tmTapeAddr h) (v := wCode)
      (by rw [show base + 1 + 18 * c + 4 + 1 = base + 1 + 18 * c + 5 by omega]; exact hg5)
      (by simp only [regUpdate_ne _ (by omega : (1 : ℕ) ≠ 6), hr_body_eq 1 (by omega) (by omega), hha_toNat])
      (regUpdate_same _ _ _)
    rw [show base + 1 + 18 * c + 4 + 1 + 1 = base + 1 + 18 * c + 6 by omega] at sw2
    set r_w := regUpdate (regUpdate r_body 6 wCode) (tmTapeAddr h) wCode
    have hrw_1 : r_w 1 = (tmTapeAddr h : ℤ) := by
      have := ten_le_tmTapeAddr h
      simp only [r_w, regUpdate_ne _ (by omega : (1 : ℕ) ≠ tmTapeAddr h),
        regUpdate_ne _ (by omega : (1 : ℕ) ≠ 6), hr_body_eq 1 (by omega) (by omega), hinv.head_addr]
    have hrw_2 : r_w 2 = if 0 ≤ h then 0 else 1 := by
      have := ten_le_tmTapeAddr h
      simp only [r_w, regUpdate_ne _ (by omega : (2 : ℕ) ≠ tmTapeAddr h),
        regUpdate_ne _ (by omega : (2 : ℕ) ≠ 6), hr_body_eq 2 (by omega) (by omega), hinv.is_neg]
    have hrw_4 : r_w 4 = 1 := by
      have := ten_le_tmTapeAddr h
      simp only [r_w, regUpdate_ne _ (by omega : (4 : ℕ) ≠ tmTapeAddr h),
        regUpdate_ne _ (by omega : (4 : ℕ) ≠ 6), hr_body_eq 4 (by omega) (by omega), hinv.c1]
    have hrw_5 : r_w 5 = 2 := by
      have := ten_le_tmTapeAddr h
      simp only [r_w, regUpdate_ne _ (by omega : (5 : ℕ) ≠ tmTapeAddr h),
        regUpdate_ne _ (by omega : (5 : ℕ) ≠ 6), hr_body_eq 5 (by omega) (by omega), hinv.c2]
    have hrw_7 : r_w 7 = 10 := by
      have := ten_le_tmTapeAddr h
      simp only [r_w, regUpdate_ne _ (by omega : (7 : ℕ) ≠ tmTapeAddr h),
        regUpdate_ne _ (by omega : (7 : ℕ) ≠ 6), hr_body_eq 7 (by omega) (by omega), hinv.c10]
    have hrw_tape : ∀ z : ℤ, r_w (tmTapeAddr z) =
        (symCode gE M.blank (((cfg.tapes 0).step M.blank w d).readRel M.blank (z - (h + dirDelta d))) : ℤ) := by
      intro z
      rw [readRel_step]
      have hsub_eq : z - (h + dirDelta d) + dirDelta d = z - h := by ring
      rw [hsub_eq]
      by_cases hzh : z = h
      · subst hzh; simp [r_w, wCode]
      · have hne_addr : tmTapeAddr z ≠ tmTapeAddr h := fun heq => hzh (tmTapeAddr_injective heq)
        have hge10 := ten_le_tmTapeAddr z
        rw [show r_w (tmTapeAddr z) = st.reg (tmTapeAddr z) by
          unfold r_w
          rw [regUpdate_ne _ hne_addr, regUpdate_ne _ (by omega : tmTapeAddr z ≠ 6),
            hr_body_eq (tmTapeAddr z) (by omega) (by omega)]]
        have hzh' : z - h ≠ 0 := by omega
        simp only [hzh', ↓reduceIte]
        exact hinv.tape_eq z
    -- Dispatch on direction `(acts 0).2 ∈ {.S, .R, .L}`
    cases hd : (acts 0).2 with
    | S =>
      have hg6 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 6) (by omega)
      simp only [tmBranchSlot, hdec, hdel, hd, List.cons_append, List.getElem?_cons_succ] at hg6
      have sj1 := sw2.jmp hg6
      have sj2 := sj1.jmp hg17
      refine ⟨_, h, _, by omega, by omega, sj2, rfl, rfl, hrw_1, hrw_2, hrw_4, hrw_5, hrw_7, ?_⟩
      intro z; simpa [d, hd, dirDelta] using hrw_tape z
    | R =>
      have hge10 := ten_le_tmTapeAddr
      have hg6 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 6) (by omega)
      have hg7 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 7) (by omega)
      have hg8 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 8) (by omega)
      have hg9 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 9) (by omega)
      have hg10 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 10) (by omega)
      have hg11 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 11) (by omega)
      have hg12 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 12) (by omega)
      have hg13 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 13) (by omega)
      have hg14 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 14) (by omega)
      have hg15 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 15) (by omega)
      have hg16 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 16) (by omega)
      simp only [tmBranchSlot, hdec, hdel, hd, List.cons_append, List.getElem?_cons_succ] at hg6 hg7
      simp only [tmBranchSlot, hdec, hdel, hd, List.cons_append, List.getElem?_cons_succ] at hg8 hg9
      simp only [tmBranchSlot, hdec, hdel, hd, List.cons_append, List.getElem?_cons_succ] at hg10 hg11
      simp only [tmBranchSlot, hdec, hdel, hd, List.cons_append, List.getElem?_cons_succ] at hg12 hg13
      simp only [tmBranchSlot, hdec, hdel, hd, List.cons_append, List.getElem?_cons_succ] at hg14 hg15 hg16
      by_cases h0 : 0 ≤ h
      · have sj6 := sw2.jz_zero hg6 (by simp [hrw_2, h0])
        have sj15 := sj6.add (v := (tmTapeAddr (h + 1) : ℤ)) hg15
          (by simp only [hrw_1, hrw_5, tmTapeAddr, h0, show (0 : ℤ) ≤ h + 1 by omega, ↓reduceIte]; omega)
          (hB_int _ (by omega) (by unfold tmTapeAddr; simp only [show (0 : ℤ) ≤ h + 1 by omega, ↓reduceIte]; omega))
        have sj16 := sj15.jmp (by rw [show base + 1 + 18 * c + 15 + 1 = base + 1 + 18 * c + 16 by omega]; exact hg16)
        have sj17 := sj16.jmp hg17
        refine ⟨_, h + 1, _, by omega, by omega, sj17, rfl, rfl, by dsimp only; exact regUpdate_same _ _ _,
          by
            dsimp only; rw [regUpdate_ne _ (by omega : (2 : ℕ) ≠ 1), hrw_2]
            simp only [h0, show (0 : ℤ) ≤ h + 1 by omega, ↓reduceIte],
          by dsimp only; rw [regUpdate_ne _ (by omega : (4 : ℕ) ≠ 1), hrw_4],
          by dsimp only; rw [regUpdate_ne _ (by omega : (5 : ℕ) ≠ 1), hrw_5],
          by dsimp only; rw [regUpdate_ne _ (by omega : (7 : ℕ) ≠ 1), hrw_7], fun z => ?_⟩
        have hz10 := hge10 z
        dsimp only
        rw [regUpdate_ne _ (by omega : tmTapeAddr z ≠ 1)]
        simpa [d, hd, dirDelta] using hrw_tape z
      · have sj6 := sw2.jz_nz hg6 (by simp [hrw_2, h0])
        have sj7 := sj6.sub (v := (tmTapeAddr h : ℤ) - 10)
          (by rw [show base + 1 + 18 * c + 6 + 1 = base + 1 + 18 * c + 7 by omega]; exact hg7)
          (by simp [hrw_1, hrw_7])
          (hB_int _ (by have := hge10 h; omega) (by unfold tmTapeAddr; simp only [h0, ↓reduceIte]; omega))
        have sj8 := sj7.sub (v := (tmTapeAddr h : ℤ) - 11)
          (by rw [show base + 1 + 18 * c + 6 + 1 + 1 = base + 1 + 18 * c + 8 by omega]; exact hg8)
          (by rw [regUpdate_same, regUpdate_ne _ (by omega : (4 : ℕ) ≠ 6), hrw_4]; omega)
          (hB_int _ (by unfold tmTapeAddr; simp only [h0, ↓reduceIte]; omega)
            (by unfold tmTapeAddr; simp only [h0, ↓reduceIte]; omega))
        by_cases hm1 : h = -1
        · subst hm1
          have sj9 := sj8.jz_zero
            (by rw [show base + 1 + 18 * c + 6 + 1 + 1 + 1 = base + 1 + 18 * c + 9 by omega]; exact hg9)
            (by rw [regUpdate_same]; unfold tmTapeAddr; decide)
          have sj12 := sj9.loadImm hg12 (hB_int 10 (by omega) (by omega))
          have sj13 := sj12.loadImm
            (by rw [show base + 1 + 18 * c + 12 + 1 = base + 1 + 18 * c + 13 by omega]; exact hg13)
            (hB_int 0 (by omega) (by omega))
          have sj14 := sj13.jmp
            (by rw [show base + 1 + 18 * c + 12 + 1 + 1 = base + 1 + 18 * c + 14 by omega]; exact hg14)
          have sj17 := sj14.jmp hg17
          refine ⟨_, 0, _, by omega, by omega, sj17, rfl, rfl,
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_same]; rfl,
            by dsimp only; rw [regUpdate_same]; rfl,
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
              regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), hrw_4],
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
              regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), hrw_5],
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
              regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), hrw_7], fun z => ?_⟩
          have hz10 := hge10 z
          dsimp only
          rw [regUpdate_ne _ (by omega : tmTapeAddr z ≠ 2),
            regUpdate_ne _ (by omega : tmTapeAddr z ≠ 1),
            regUpdate_ne _ (by omega : tmTapeAddr z ≠ 6),
            regUpdate_ne _ (by omega : tmTapeAddr z ≠ 6)]
          simpa [d, hd, dirDelta] using hrw_tape z
        · have hne0 : (tmTapeAddr h : ℤ) - 11 ≠ 0 := by
            unfold tmTapeAddr; simp only [h0, ↓reduceIte]; omega
          have sj9 := sj8.jz_nz
            (by rw [show base + 1 + 18 * c + 6 + 1 + 1 + 1 = base + 1 + 18 * c + 9 by omega]; exact hg9)
            (by simpa [regUpdate_same] using hne0)
          have sj10 := sj9.sub (v := (tmTapeAddr (h + 1) : ℤ))
            (by rw [show base + 1 + 18 * c + 6 + 1 + 1 + 1 + 1 = base + 1 + 18 * c + 10 by omega]; exact hg10)
            (by
              rw [regUpdate_ne _ (by omega : (1 : ℕ) ≠ 6), regUpdate_ne _ (by omega : (1 : ℕ) ≠ 6),
                regUpdate_ne _ (by omega : (5 : ℕ) ≠ 6), regUpdate_ne _ (by omega : (5 : ℕ) ≠ 6),
                hrw_1, hrw_5]
              unfold tmTapeAddr
              simp only [h0, show ¬ (0 : ℤ) ≤ h + 1 by omega, ↓reduceIte]
              omega)
            (hB_int _ (by omega) (by unfold tmTapeAddr; simp only [show ¬ (0 : ℤ) ≤ h + 1 by omega, ↓reduceIte]; omega))
          have sj11 := sj10.jmp
            (by rw [show base + 1 + 18 * c + 6 + 1 + 1 + 1 + 1 + 1 = base + 1 + 18 * c + 11 by omega]; exact hg11)
          have sj17 := sj11.jmp hg17
          refine ⟨_, h + 1, _, by omega, by omega, sj17, rfl, rfl, by dsimp only; exact regUpdate_same _ _ _,
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
              regUpdate_ne _ (by omega), hrw_2]; simp only [h0, show ¬ (0 : ℤ) ≤ h + 1 by omega, ↓reduceIte],
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
              regUpdate_ne _ (by omega), hrw_4],
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
              regUpdate_ne _ (by omega), hrw_5],
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
              regUpdate_ne _ (by omega), hrw_7], fun z => ?_⟩
          have hz10 := hge10 z
          dsimp only
          rw [regUpdate_ne _ (by omega : tmTapeAddr z ≠ 1),
            regUpdate_ne _ (by omega : tmTapeAddr z ≠ 6),
            regUpdate_ne _ (by omega : tmTapeAddr z ≠ 6)]
          simpa [d, hd, dirDelta] using hrw_tape z
    | L =>
      have hge10 := ten_le_tmTapeAddr
      have hg6 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 6) (by omega)
      have hg7 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 7) (by omega)
      have hg8 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 8) (by omega)
      have hg9 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 9) (by omega)
      have hg10 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 10) (by omega)
      have hg11 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 11) (by omega)
      have hg12 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 12) (by omega)
      have hg13 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 13) (by omega)
      have hg14 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 14) (by omega)
      have hg15 := tmToRAMWith_get_slot M qE gE cfg.state hc_lt (j := 15) (by omega)
      simp only [tmBranchSlot, hdec, hdel, hd, List.cons_append, List.getElem?_cons_succ] at hg6 hg7
      simp only [tmBranchSlot, hdec, hdel, hd, List.cons_append, List.getElem?_cons_succ] at hg8 hg9
      simp only [tmBranchSlot, hdec, hdel, hd, List.cons_append, List.getElem?_cons_succ] at hg10 hg11
      simp only [tmBranchSlot, hdec, hdel, hd, List.cons_append, List.getElem?_cons_succ] at hg12 hg13
      simp only [tmBranchSlot, hdec, hdel, hd, List.cons_append, List.getElem?_cons_succ] at hg14 hg15
      by_cases h0 : 0 ≤ h
      · have sj6 := sw2.jz_zero hg6 (by simp [hrw_2, h0])
        have sj9 := sj6.sub (v := (tmTapeAddr h : ℤ) - 10) hg9 (by simp [hrw_1, hrw_7])
          (hB_int _ (by have := hge10 h; omega) (by unfold tmTapeAddr; simp only [h0, ↓reduceIte]; omega))
        by_cases hz0 : h = 0
        · subst hz0
          have sj10 := sj9.jz_zero
            (by rw [show base + 1 + 18 * c + 9 + 1 = base + 1 + 18 * c + 10 by omega]; exact hg10)
            (by rw [regUpdate_same]; unfold tmTapeAddr; decide)
          have sj13 := sj10.loadImm hg13 (hB_int 11 (by omega) (by omega))
          have sj14 := sj13.loadImm
            (by rw [show base + 1 + 18 * c + 13 + 1 = base + 1 + 18 * c + 14 by omega]; exact hg14)
            (hB_int 1 (by omega) (by omega))
          have sj15 := sj14.jmp
            (by rw [show base + 1 + 18 * c + 13 + 1 + 1 = base + 1 + 18 * c + 15 by omega]; exact hg15)
          have sj17 := sj15.jmp hg17
          refine ⟨_, -1, _, by omega, by omega, sj17, rfl, rfl,
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_same]; rfl,
            by dsimp only; rw [regUpdate_same]; rfl,
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
              regUpdate_ne _ (by omega), hrw_4],
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
              regUpdate_ne _ (by omega), hrw_5],
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
              regUpdate_ne _ (by omega), hrw_7], fun z => ?_⟩
          have hz10 := hge10 z
          dsimp only
          rw [regUpdate_ne _ (by omega : tmTapeAddr z ≠ 2),
            regUpdate_ne _ (by omega : tmTapeAddr z ≠ 1),
            regUpdate_ne _ (by omega : tmTapeAddr z ≠ 6)]
          simpa [d, hd, dirDelta] using hrw_tape z
        · have hne0 : (tmTapeAddr h : ℤ) - 10 ≠ 0 := by
            unfold tmTapeAddr; simp only [h0, ↓reduceIte]; omega
          have sj10 := sj9.jz_nz
            (by rw [show base + 1 + 18 * c + 9 + 1 = base + 1 + 18 * c + 10 by omega]; exact hg10)
            (by simpa [regUpdate_same] using hne0)
          have sj11 := sj10.sub (v := (tmTapeAddr (h - 1) : ℤ))
            (by rw [show base + 1 + 18 * c + 9 + 1 + 1 = base + 1 + 18 * c + 11 by omega]; exact hg11)
            (by
              rw [regUpdate_ne _ (by omega : (1 : ℕ) ≠ 6), regUpdate_ne _ (by omega : (5 : ℕ) ≠ 6),
                hrw_1, hrw_5]
              unfold tmTapeAddr
              simp only [h0, show (0 : ℤ) ≤ h - 1 by omega, ↓reduceIte]
              omega)
            (hB_int _ (by omega) (by unfold tmTapeAddr; simp only [show (0 : ℤ) ≤ h - 1 by omega, ↓reduceIte]; omega))
          have sj12 := sj11.jmp
            (by rw [show base + 1 + 18 * c + 9 + 1 + 1 + 1 = base + 1 + 18 * c + 12 by omega]; exact hg12)
          have sj17 := sj12.jmp hg17
          refine ⟨_, h - 1, _, by omega, by omega, sj17, rfl, rfl, by dsimp only; exact regUpdate_same _ _ _,
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega),
              hrw_2]; simp only [h0, show (0 : ℤ) ≤ h - 1 by omega, ↓reduceIte],
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), hrw_4],
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), hrw_5],
            by dsimp only; rw [regUpdate_ne _ (by omega), regUpdate_ne _ (by omega), hrw_7], fun z => ?_⟩
          have hz10 := hge10 z
          dsimp only
          rw [regUpdate_ne _ (by omega : tmTapeAddr z ≠ 1),
            regUpdate_ne _ (by omega : tmTapeAddr z ≠ 6)]
          simpa [d, hd, dirDelta, sub_eq_add_neg] using hrw_tape z
      · have sj6 := sw2.jz_nz hg6 (by simp [hrw_2, h0])
        have sj7 := sj6.add (v := (tmTapeAddr (h - 1) : ℤ))
          (by rw [show base + 1 + 18 * c + 6 + 1 = base + 1 + 18 * c + 7 by omega]; exact hg7)
          (by simp only [hrw_1, hrw_5, tmTapeAddr, h0, show ¬ (0 : ℤ) ≤ h - 1 by omega, ↓reduceIte]; omega)
          (hB_int _ (by omega) (by unfold tmTapeAddr; simp only [show ¬ (0 : ℤ) ≤ h - 1 by omega, ↓reduceIte]; omega))
        have sj8 := sj7.jmp
          (by rw [show base + 1 + 18 * c + 6 + 1 + 1 = base + 1 + 18 * c + 8 by omega]; exact hg8)
        have sj17 := sj8.jmp hg17
        refine ⟨_, h - 1, _, by omega, by omega, sj17, rfl, rfl, by dsimp only; exact regUpdate_same _ _ _,
          by dsimp only; rw [regUpdate_ne _ (by omega : (2 : ℕ) ≠ 1), hrw_2]
             simp only [h0, show ¬ (0 : ℤ) ≤ h - 1 by omega, ↓reduceIte],
          by dsimp only; rw [regUpdate_ne _ (by omega : (4 : ℕ) ≠ 1), hrw_4],
          by dsimp only; rw [regUpdate_ne _ (by omega : (5 : ℕ) ≠ 1), hrw_5],
          by dsimp only; rw [regUpdate_ne _ (by omega : (7 : ℕ) ≠ 1), hrw_7], fun z => ?_⟩
        have hz10 := hge10 z
        dsimp only
        rw [regUpdate_ne _ (by omega : tmTapeAddr z ≠ 1)]
        simpa [d, hd, dirDelta, sub_eq_add_neg] using hrw_tape z

/-- Helper: `tmRunWithSteps` yields a `TMReaches` derivation of length `tmSteps M cfg T ≤ T`. -/
private theorem tmRun_reaches {k : ℕ} {Q Γ : Type} (M : CRMultiTM k Q Γ) :
    ∀ (T : ℕ) (cfg : TMConfig k Q Γ),
      TMReaches M cfg (tmSteps M cfg T) (tmRun M cfg T)
  | 0, cfg => by simpa [tmSteps, tmRun, tmRunWithSteps] using TMReaches.refl (M := M) cfg
  | T + 1, cfg => by
    unfold tmSteps tmRun tmRunWithSteps
    cases h : tmStep M cfg with
    | none => simpa [h] using TMReaches.refl (M := M) cfg
    | some cfg' =>
      simpa [h, tmSteps, tmRun] using TMReaches.step h (tmRun_reaches M T cfg')

/-- Multi-step simulation lemma for `tmToRAMWith`: if `M` reaches a halting configuration from `cfg`
in `t` steps, then `tmToRAMWith M qE gE` reaches a halted state agreeing with `M`'s acceptance
within `(t + 1) * (4 * gn + 14)` unit steps while keeping every register's `bitLen ≤ B`. -/
private theorem tmToRAMWith_multi_sim {Q Γ : Type} [DecidableEq Q] {qn gn : ℕ}
    (M : CRSingleTM Q Γ) (qE : Q ≃ Fin qn) (gE : Γ ≃ Fin gn) {B : ℕ}
    (hB_pb : (tmToRAMWith M qE gE).constBound ≤ B) :
    ∀ (t : ℕ) (cfg : TMConfig 1 Q Γ) (h : ℤ) (st : CRState),
      RAMSimTMInv M qE gE cfg h st →
      bitLen ((2 * (h.natAbs + t + 1) + 20 : ℕ) : ℤ) ≤ B →
      (∀ i, bitLen (st.reg i) ≤ B) →
      ∀ (acc : Bool),
        (∃ cfgH, TMReaches M cfg t cfgH ∧ tmStep M cfgH = none ∧
          (cfgH.state = M.accept ↔ acc = true)) →
        ∃ (tR : ℕ) (st' : CRState),
          tR ≤ (t + 1) * (4 * gn + 14) ∧
          RAMReach (tmToRAMWith M qE gE) B st tR st' ∧
          st'.halted = true ∧
          (st'.reg 0 ≠ 0 ↔ acc = true) := by
  intro t
  induction t with
  | zero =>
    intro cfg h st hinv hB_addr hreg acc ⟨cfgH, hr0, hhalt, hacc⟩
    cases hr0
    have hstep := tmToRAMWith_step_sim M qE gE hinv hB_pb
      (le_trans (bitLen_mono_nat (by omega)) hB_addr) hreg
    rw [hhalt] at hstep
    obtain ⟨t₁, st', ht₁, hreach, hhl, hout⟩ := hstep
    exact ⟨t₁, st', by omega, hreach, hhl, hout.trans hacc⟩
  | succ t' ih =>
    intro cfg h st hinv hB_addr hreg acc ⟨cfgH, hrs, hhalt, hacc⟩
    cases hrs with
    | step hst1 hrest =>
      have hstep := tmToRAMWith_step_sim M qE gE hinv hB_pb
        (le_trans (bitLen_mono_nat (by omega)) hB_addr) hreg
      rw [hst1] at hstep
      obtain ⟨t₁, h₁, st₁, ht₁, hh₁, hreach₁, hinv₁⟩ := hstep
      have hB₁ : bitLen ((2 * (h₁.natAbs + t' + 1) + 20 : ℕ) : ℤ) ≤ B :=
        le_trans (bitLen_mono_nat (by omega)) hB_addr
      obtain ⟨t₂, st₂, ht₂, hreach₂, hhl, hout⟩ :=
        ih _ h₁ st₁ hinv₁ hB₁ hreach₁.end_bound acc ⟨cfgH, hrest, hhalt, hacc⟩
      refine ⟨t₁ + t₂, st₂, ?_, hreach₁.trans hreach₂, hhl, hout⟩
      have hmul : (t' + 1 + 1) * (4 * gn + 14) = (4 * gn + 14) + (t' + 1) * (4 * gn + 14) := by ring
      omega

/-- **Cook–Reckhow Direction 1 (`TM ≤ RAM`, Constructive Linear-Unit & Quasilinear-Log Simulation):**
Any single-tape deterministic Turing machine `M : CRSingleTM Q Γ` is simulated by the concrete
`ADD`/`SUB`-only RAM program `P = tmToRAM M` with:
- Unit-cost time `tR ≤ (4 * |Γ| + 28) * (T + |x| + 1) = O(T + |x|)`,
- Logarithmic-cost time `runLogCost P (ramInit x) tR ≤ 5 * tR * (bitLen (2*(|x|+T)+22) + P.constBound)
  = O((T + |x|) · log(T + |x|))`,
- Exact acceptance preservation (`ramOutput (ramRun P (ramInit x) tR) = true ↔
  (tmRun M (tmInit M x) T).state = M.accept`). -/
theorem cr73_tm_to_ram_simulation {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : CRSingleTM Q Γ) :
    let P := tmToRAM M
    P.isAddSubOnly ∧
    ∃ (C : ℕ), 1 ≤ C ∧ ∀ (x : List Bool) (T : ℕ),
      tmStep M (tmRun M (tmInit M x) T) = none →
      ∃ (tR : ℕ),
        tR ≤ C * (T + x.length + 1) ∧
        (ramRun P (ramInit x) tR).halted = true ∧
        (ramOutput (ramRun P (ramInit x) tR) = true ↔ (tmRun M (tmInit M x) T).state = M.accept) ∧
        runLogCost P (ramInit x) tR ≤
          5 * tR * (bitLen ((2 * (x.length + T) + 22 : ℕ) : ℤ) + P.constBound) := by
  let qE := Fintype.equivFin Q
  let gE := Fintype.equivFin Γ
  let P := tmToRAM M
  refine ⟨tmToRAMWith_isAddSubOnly M qE gE, 4 * Fintype.card Γ + 28, by omega, ?_⟩
  intro x T hhalt
  set B := max (bitLen ((2 * (x.length + T) + 22 : ℕ) : ℤ)) P.constBound
  have hB_pb : P.constBound ≤ B := le_max_right _ _
  have hB1 : 1 ≤ B := le_trans (by have := P.two_le_constBound; omega) hB_pb
  obtain ⟨t₀, ht₀, hinv₀, hbd₀⟩ := tmToRAMWith_prologue_sim M qE gE x
  have hreach₀ : RAMReach P B (ramInit x) t₀ (ramRun P (ramInit x) t₀) :=
    ⟨rfl, fun k hk i => le_trans (hbd₀ k hk i)
      (max_le_max (bitLen_mono_nat (by omega)) (le_refl _))⟩
  have hreaches := tmRun_reaches M T (tmInit M x)
  have ht_le := tmSteps_le_fuel M (tmInit M x) T
  have hB_addr : bitLen ((2 * ((0 : ℤ).natAbs + tmSteps M (tmInit M x) T + 1) + 20 : ℕ) : ℤ) ≤ B :=
    le_trans (bitLen_mono_nat (by omega)) (le_max_left _ _)
  let acc : Bool := decide ((tmRun M (tmInit M x) T).state = M.accept)
  have hacc_iff : (tmRun M (tmInit M x) T).state = M.accept ↔ acc = true := by simp [acc]
  obtain ⟨t₁, st', ht₁, hreach₁, hst_halt, hst_out⟩ :=
    tmToRAMWith_multi_sim M qE gE hB_pb (tmSteps M (tmInit M x) T) (tmInit M x) 0 _ hinv₀ hB_addr
      hreach₀.end_bound acc ⟨tmRun M (tmInit M x) T, hreaches, hhalt, hacc_iff⟩
  have htot := hreach₀.trans hreach₁
  refine ⟨t₀ + t₁, ?_, ?_, ?_, ?_⟩
  · have hmul1 : (tmSteps M (tmInit M x) T + 1) * (4 * Fintype.card Γ + 14) ≤
        (T + 1) * (4 * Fintype.card Γ + 14) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · rw [htot.1]; exact hst_halt
  · unfold ramOutput
    rw [htot.1, decide_eq_true_iff]
    exact hst_out.trans hacc_iff.symm
  · have hlog := runLogCost_le_of_regBound hB_pb hB1 (t₀ + t₁) (ramInit x)
      (fun k hk i => htot.2 k (Nat.le_of_lt hk) i)
    have hB_le : B ≤ bitLen ((2 * (x.length + T) + 22 : ℕ) : ℤ) + P.constBound := by omega
    calc runLogCost P (ramInit x) (t₀ + t₁)
        ≤ (t₀ + t₁) * (5 * B) := hlog
      _ = 5 * (t₀ + t₁) * B := by ring
      _ ≤ 5 * (t₀ + t₁) * (bitLen ((2 * (x.length + T) + 22 : ℕ) : ℤ) + P.constBound) :=
          Nat.mul_le_mul_left _ hB_le


/-! ## Section 3: Startup Input-to-Memory Initialization (`sim_init`) -/

/-- Helper: binary bit-increment loop (`inc2`/`inc3`) followed by rewind (`rew2Inc`/`rew3Inc`):
replaces `HasPayloadCap (encNat k) C (ts idx)` with `HasPayloadCap (encNat (k + 1)) C t'` in at
most `2 * (encNat k).length + 4` steps. -/
private theorem sim6_incTape {P : CRProgram} {C S : ℕ} (idx : Fin 6)
    (qInc qRew qNext : SimState P) (ts : Fin 6 → Tape TapeSym) (k : ℕ)
    (hkC : (encNat (k + 1)).length + 1 ≤ C) (hCS : C + 4 ≤ S)
    (hcap : HasPayloadCap (encNat k) C (ts idx))
    (hS_other : ∀ i ≠ idx, (ts i).span ≤ S)
    (hd_b1 : ∀ s : Fin 6 → TapeSym, s idx = .b1 →
      ramToTMDelta P qInc s = some (qInc, act1 s idx .b0 .R))
    (hd_other : ∀ s : Fin 6 → TapeSym, s idx ≠ .b1 →
      ramToTMDelta P qInc s = some (qRew, act1 s idx .b1 .L))
    (hdr_mark : ∀ s : Fin 6 → TapeSym, s idx = .mark →
      ramToTMDelta P qRew s = some (qNext, act1 s idx .mark .R))
    (hdr_other : ∀ s : Fin 6 → TapeSym, s idx ≠ .mark →
      ramToTMDelta P qRew s = some (qRew, act1 s idx (s idx) .L)) :
    ∃ (steps : ℕ) (t' : Tape TapeSym),
      steps ≤ 2 * (encNat k).length + 4 ∧
      HasPayloadCap (encNat (k + 1)) C t' ∧
      TMReachesSpace (ramToTM P) S ⟨qInc, ts⟩ steps ⟨qNext, setTape ts idx t'⟩ := by
  obtain ⟨_, rs, hrs, hlen, ht_eq⟩ := hcap
  have hloop : ∀ (bits pre : List TapeSym),
      (∀ c ∈ bits, c = .b0 ∨ c = .b1) → (∀ c ∈ pre, c = .b0) →
      pre.length + bits.length + rs.length ≤ C →
      pre.length + (incBits bits).length + 1 ≤ C →
      ∃ (d : ℕ) (t' : Tape TapeSym),
        d ≤ pre.length + 2 * bits.length + 3 ∧
        HasPayloadCap (pre.reverse ++ incBits bits) C t' ∧
        TMReachesSpace (ramToTM P) S
          ⟨qInc, setTape ts idx (tapeAt pre (bits ++ rs))⟩ d ⟨qNext, setTape ts idx t'⟩ := by
    intro bits
    induction bits with
    | nil =>
      intro pre _ hpre hlenC hincC
      simp only [List.nil_append, List.length_nil, add_zero, incBits, List.length_singleton] at hlenC hincC ⊢
      have hcap_rs : pre.length + 1 + rs.tail.length ≤ C := by
        cases rs <;> simp at hlenC hincC ⊢ <;> omega
      have hsp1 : ∀ i, (setTape ts idx (tapeAt pre rs) i).span ≤ S := fun i => by
        by_cases h : i = idx
        · subst h; simp only [setTape_same]; have := tapeAt_span_le pre rs; omega
        · simp only [setTape_ne _ h]; exact hS_other i h
      cases pre with
      | nil =>
        have hsp2 : ∀ i, (setTape ts idx (tapeOnMark (.b1 :: rs.tail)) i).span ≤ S := fun i => by
          by_cases h : i = idx
          · subst h; simp only [setTape_same]
            have := tapeOnMark_span_le (.b1 :: rs.tail); simp at this hcap_rs ⊢; omega
          · simp only [setTape_ne _ h]; exact hS_other i h
        have hst : tmStep (ramToTM P) ⟨qInc, setTape ts idx (tapeAt [] rs)⟩ =
            some ⟨qRew, setTape ts idx (tapeOnMark (.b1 :: rs.tail))⟩ := by
          rw [tmStep_ramToTM (hd_other _ (by rw [setTape_same, tapeAt_head_blanks _ rs hrs]; decide)),
            apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_L_nil]
        have hrew := sim6_rew_from_mark idx qRew qNext ts (.b1 :: rs.tail) hS_other
          (by simp at hcap_rs ⊢; omega) hdr_mark
        refine ⟨2, tapeAt [] (.b1 :: rs.tail), by omega, ?_, (sim6_step hsp1 hsp2 hst).trans hrew⟩
        exact ⟨by simp, rs.tail, allBlank_tail hrs, by simpa using hcap_rs, rfl⟩
      | cons p0 pre' =>
        have hp0 : p0 = .b0 := hpre p0 (by simp)
        subst hp0
        have hsp2 : ∀ i, (setTape ts idx (tapeAt pre' (.b0 :: .b1 :: rs.tail)) i).span ≤ S := fun i => by
          by_cases h : i = idx
          · subst h; simp only [setTape_same]
            have := tapeAt_span_le pre' (.b0 :: .b1 :: rs.tail); simp at this hcap_rs ⊢; omega
          · simp only [setTape_ne _ h]; exact hS_other i h
        have hst : tmStep (ramToTM P) ⟨qInc, setTape ts idx (tapeAt (.b0 :: pre') rs)⟩ =
            some ⟨qRew, setTape ts idx (tapeAt pre' (.b0 :: .b1 :: rs.tail))⟩ := by
          rw [tmStep_ramToTM (hd_other _ (by rw [setTape_same, tapeAt_head_blanks _ rs hrs]; decide)),
            apply_act1, setTape_setTape_same, setTape_same, tapeAt_step_L_cons]
        obtain ⟨ys', _, _, hy_ne, hrew⟩ := sim6_rew_loop idx qRew qNext ts hS_other hdr_mark hdr_other
          pre' (.b0 :: .b1 :: rs.tail)
          (fun c hc => by rw [hpre c (List.mem_cons_of_mem .b0 hc)]; decide)
          (by simp) (by simp at hcap_rs ⊢; omega)
        have hys'_eq : ys' = ((.b0 :: pre').reverse ++ [.b1]) ++ rs.tail := by
          rw [hy_ne (List.cons_ne_nil _ _)]; simp [List.append_assoc]
        refine ⟨1 + (pre'.length + 2), tapeAt [] ys', by simp; omega, ?_,
          (sim6_step hsp1 hsp2 hst).trans hrew⟩
        rw [hys'_eq]
        refine ⟨fun s hs => ?_, rs.tail, allBlank_tail hrs, by simp at hcap_rs ⊢; omega, rfl⟩
        rcases List.mem_append.mp hs with h1 | h2
        · rw [hpre s (List.mem_reverse.mp h1)]; simp
        · simp at h2; subst h2; simp
    | cons b bits' ih =>
      intro pre hbits hpre hlenC hincC
      have hb : b = .b0 ∨ b = .b1 := hbits b (by simp)
      have hsp1 : ∀ i, (setTape ts idx (tapeAt pre ((b :: bits') ++ rs)) i).span ≤ S := fun i => by
        by_cases h : i = idx
        · subst h; simp only [setTape_same]
          have := tapeAt_span_le pre ((b :: bits') ++ rs)
          simp only [List.length_append, List.length_cons] at this hlenC ⊢; omega
        · simp only [setTape_ne _ h]; exact hS_other i h
      rcases hb with rfl | rfl
      · -- `.b0`: write `.b1` `.L` and rewind!
        simp only [incBits, List.length_cons] at hincC ⊢
        cases pre with
        | nil =>
          have hsp2 : ∀ i, (setTape ts idx (tapeOnMark (.b1 :: (bits' ++ rs))) i).span ≤ S := fun i => by
            by_cases h : i = idx
            · subst h; simp only [setTape_same]
              have := tapeOnMark_span_le (.b1 :: (bits' ++ rs)); simp at this hlenC ⊢; omega
            · simp only [setTape_ne _ h]; exact hS_other i h
          have hst : tmStep (ramToTM P) ⟨qInc, setTape ts idx (tapeAt [] ((.b0 :: bits') ++ rs))⟩ =
              some ⟨qRew, setTape ts idx (tapeOnMark (.b1 :: (bits' ++ rs)))⟩ := by
            rw [tmStep_ramToTM (hd_other _ (by simp [tapeAt])),
              apply_act1, setTape_setTape_same, setTape_same, List.cons_append, tapeAt_step_L_nil]; rfl
          have hrew := sim6_rew_from_mark idx qRew qNext ts (.b1 :: (bits' ++ rs)) hS_other
            (by simp at hlenC ⊢; omega) hdr_mark
          refine ⟨2, tapeAt [] (.b1 :: (bits' ++ rs)), by omega, ?_, (sim6_step hsp1 hsp2 hst).trans hrew⟩
          refine ⟨fun s hs => ?_, rs, hrs, by simp at hlenC ⊢; omega, by simp⟩
          rcases List.mem_cons.mp hs with rfl | hs'
          · simp
          · rcases hbits s (List.mem_cons_of_mem .b0 hs') with rfl | rfl <;> simp
        | cons p0 pre' =>
          have hp0 : p0 = .b0 := hpre p0 (by simp)
          subst hp0
          have hsp2 : ∀ i, (setTape ts idx (tapeAt pre' (.b0 :: .b1 :: (bits' ++ rs))) i).span ≤ S := fun i => by
            by_cases h : i = idx
            · subst h; simp only [setTape_same]
              have := tapeAt_span_le pre' (.b0 :: .b1 :: (bits' ++ rs)); simp at this hlenC ⊢; omega
            · simp only [setTape_ne _ h]; exact hS_other i h
          have hst : tmStep (ramToTM P) ⟨qInc, setTape ts idx (tapeAt (.b0 :: pre') ((.b0 :: bits') ++ rs))⟩ =
              some ⟨qRew, setTape ts idx (tapeAt pre' (.b0 :: .b1 :: (bits' ++ rs)))⟩ := by
            rw [tmStep_ramToTM (hd_other _ (by simp [tapeAt])),
              apply_act1, setTape_setTape_same, setTape_same, List.cons_append, tapeAt_step_L_cons]; rfl
          obtain ⟨ys', _, _, hy_ne, hrew⟩ := sim6_rew_loop idx qRew qNext ts hS_other hdr_mark hdr_other
            pre' (.b0 :: .b1 :: (bits' ++ rs))
            (fun c hc => by rw [hpre c (List.mem_cons_of_mem .b0 hc)]; decide)
            (by simp) (by simp at hlenC ⊢; omega)
          have hys'_eq : ys' = ((.b0 :: pre').reverse ++ (.b1 :: bits')) ++ rs := by
            rw [hy_ne (List.cons_ne_nil _ _)]; simp [List.append_assoc]
          refine ⟨1 + (pre'.length + 2), tapeAt [] ys', by simp; omega, ?_,
            (sim6_step hsp1 hsp2 hst).trans hrew⟩
          rw [hys'_eq]
          refine ⟨fun s hs => ?_, rs, hrs, by simp at hlenC ⊢; omega, rfl⟩
          rcases List.mem_append.mp hs with h1 | h2
          · rw [hpre s (List.mem_reverse.mp h1)]; simp
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · simp
            · rcases hbits s (List.mem_cons_of_mem .b0 h2') with rfl | rfl <;> simp
      · -- `.b1`: write `.b0` `.R` and recurse on `bits'`!
        have hst : tmStep (ramToTM P) ⟨qInc, setTape ts idx (tapeAt pre ((.b1 :: bits') ++ rs))⟩ =
            some ⟨qInc, setTape ts idx (tapeAt (.b0 :: pre) (bits' ++ rs))⟩ := by
          rw [tmStep_ramToTM (hd_b1 _ (by simp [tapeAt])),
            apply_act1, setTape_setTape_same, setTape_same, List.cons_append, tapeAt_step_R_cons]
        obtain ⟨d', t', hd', hcap', hrec⟩ := ih (.b0 :: pre)
          (fun c hc => hbits c (List.mem_cons_of_mem .b1 hc))
          (fun c hc => by rcases List.mem_cons.mp hc with rfl | h'; rfl; exact hpre c h')
          (by simp at hlenC ⊢; omega)
          (by simp [incBits] at hincC ⊢; omega)
        have hrev_eq : (.b0 :: pre).reverse ++ incBits bits' = pre.reverse ++ incBits (.b1 :: bits') := by
          simp [incBits, List.append_assoc]
        rw [hrev_eq] at hcap'
        exact ⟨d' + 1, t', by simp at hd' ⊢; omega, hcap', TMReachesSpace.step hsp1 hst hrec⟩
  obtain ⟨d, t', hd, hcap', hreach⟩ := hloop (encNat k) [] (fun c hc => encNat_mem_bits hc)
    (fun _ h => nomatch h) (by simpa using hlen) (by simpa [incBits_encNat] using hkC)
  rw [List.reverse_nil, List.nil_append, incBits_encNat] at hcap'
  rw [show setTape ts idx (tapeAt [] (encNat k ++ rs)) = ts by rw [← ht_eq, setTape_eq_self]] at hreach
  simp only [List.length_nil] at hd
  exact ⟨d, t', by omega, hcap', hreach⟩

/-- Helper: `rew3Next` rewinds Tape 3 to `.mark` and simultaneously steps Tape 0 right onto the next
input bit (leaving Tape 3 at `HasPayloadCap (encNat k) C`). -/
private theorem sim6_rew3Next {P : CRProgram} {C S : ℕ}
    (ts : Fin 6 → Tape TapeSym) (k : ℕ) (t0 : Tape TapeSym)
    (h0_span : t0.span ≤ S) (h0'_span : (t0.step .blank t0.head .R).span ≤ S)
    (hCS : C + 4 ≤ S) (hS_other : ∀ i, i ≠ 0 → i ≠ 3 → (ts i).span ≤ S)
    (pre ys : List TapeSym) (hpre_nm : ∀ c ∈ pre, c ≠ .mark)
    (hy_nm : ys.head?.getD .blank ≠ .mark) (hlen : pre.length + max 1 ys.length ≤ C)
    (h3_eq : ∃ rs3', (∀ s ∈ rs3', s = .blank) ∧ (encNat k).length + rs3'.length ≤ C ∧
      pre.reverse ++ (if ys = [] then [.blank] else ys) = encNat k ++ rs3') :
    ∃ t3' : Tape TapeSym,
      HasPayloadCap (encNat k) C t3' ∧
      TMReachesSpace (ramToTM P) S
        ⟨.init .rew3Next, setTape (setTape ts 0 t0) 3 (tapeAt pre ys)⟩
        (pre.length + 2)
        ⟨.init .loopRead, setTape (setTape ts 0 (t0.step .blank t0.head .R)) 3 t3'⟩ := by
  have h03 : (0 : Fin 6) ≠ 3 := by decide
  have hloop : ∀ (p y : List TapeSym), (∀ c ∈ p, c ≠ .mark) → y.head?.getD .blank ≠ .mark →
      p.length + max 1 y.length ≤ C →
      TMReachesSpace (ramToTM P) S
        ⟨.init .rew3Next, setTape (setTape ts 0 t0) 3 (tapeAt p y)⟩
        (p.length + 1)
        ⟨.init .rew3Next, setTape (setTape ts 0 t0) 3
          (tapeOnMark (p.reverse ++ (if y = [] then [.blank] else y)))⟩ := by
    intro p
    induction p with
    | nil =>
      intro y _ hy hl
      have hsp1 : ∀ i, (setTape (setTape ts 0 t0) 3 (tapeAt [] y) i).span ≤ S := fun i => by
        by_cases h3 : i = 3
        · subst h3; simp only [setTape_same]; have := tapeAt_span_le [] y; simp at this hl; omega
        · simp only [setTape_ne _ h3]
          by_cases h0 : i = 0
          · subst h0; simp only [setTape_same]; exact h0_span
          · simp only [setTape_ne _ h0]; exact hS_other i h0 h3
      have hsp2 : ∀ i, (setTape (setTape ts 0 t0) 3
          (tapeOnMark (if y = [] then [.blank] else y)) i).span ≤ S := fun i => by
        by_cases h3 : i = 3
        · subst h3; simp only [setTape_same]
          cases y <;> (simp [tapeOnMark, Tape.span] at hl ⊢; omega)
        · simp only [setTape_ne _ h3]
          by_cases h0 : i = 0
          · subst h0; simp only [setTape_same]; exact h0_span
          · simp only [setTape_ne _ h0]; exact hS_other i h0 h3
      have hhd : (tapeAt [] y).head = y.head?.getD .blank := by cases y <;> rfl
      have hst : tmStep (ramToTM P) ⟨.init .rew3Next, setTape (setTape ts 0 t0) 3 (tapeAt [] y)⟩ =
          some ⟨.init .rew3Next, setTape (setTape ts 0 t0) 3
            (tapeOnMark (if y = [] then [.blank] else y))⟩ := by
        have hdel : ramToTMDelta P (.init .rew3Next)
            (fun j => (setTape (setTape ts 0 t0) 3 (tapeAt [] y) j).head) =
            some (.init .rew3Next, act1 (fun j => (setTape (setTape ts 0 t0) 3 (tapeAt [] y) j).head)
              3 (tapeAt [] y).head .L) := by
          unfold ramToTMDelta simInitDelta; dsimp only; simp only [setTape_same]
          cases hc : (tapeAt [] y).head <;> first | (rw [hhd] at hc; exact absurd hc hy) | rfl
        rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same, hhd, tapeAt_step_L_nil]
        cases y <;> rfl
      simpa using sim6_step hsp1 hsp2 hst
    | cons a p' ih =>
      intro y hp hy hl
      have ha : a ≠ .mark := hp a (by simp)
      let y1 := a :: y.head?.getD .blank :: y.tail
      have hsp1 : ∀ i, (setTape (setTape ts 0 t0) 3 (tapeAt (a :: p') y) i).span ≤ S := fun i => by
        by_cases h3 : i = 3
        · subst h3; simp only [setTape_same]; have := tapeAt_span_le (a :: p') y; simp at this hl; omega
        · simp only [setTape_ne _ h3]
          by_cases h0 : i = 0
          · subst h0; simp only [setTape_same]; exact h0_span
          · simp only [setTape_ne _ h0]; exact hS_other i h0 h3
      have hhd : (tapeAt (a :: p') y).head = y.head?.getD .blank := by cases y <;> rfl
      have hst : tmStep (ramToTM P) ⟨.init .rew3Next, setTape (setTape ts 0 t0) 3 (tapeAt (a :: p') y)⟩ =
          some ⟨.init .rew3Next, setTape (setTape ts 0 t0) 3 (tapeAt p' y1)⟩ := by
        have hdel : ramToTMDelta P (.init .rew3Next)
            (fun j => (setTape (setTape ts 0 t0) 3 (tapeAt (a :: p') y) j).head) =
            some (.init .rew3Next, act1 (fun j => (setTape (setTape ts 0 t0) 3 (tapeAt (a :: p') y) j).head)
              3 (tapeAt (a :: p') y).head .L) := by
          unfold ramToTMDelta simInitDelta; dsimp only; simp only [setTape_same]
          cases hc : (tapeAt (a :: p') y).head <;> first | (rw [hhd] at hc; exact absurd hc hy) | rfl
        rw [tmStep_ramToTM hdel, apply_act1, setTape_setTape_same, setTape_same, hhd, tapeAt_step_L_cons]
      have hrec := ih y1 (fun c hc => hp c (List.mem_cons_of_mem a hc)) (by simpa [y1] using ha)
        (by cases y with | nil => simp [y1] at hl ⊢; omega | cons _ _ => simp [y1] at hl ⊢; omega)
      have heq_y : p'.reverse ++ (if y1 = [] then [.blank] else y1) =
          (a :: p').reverse ++ (if y = [] then [.blank] else y) := by
        cases y <;> simp [y1, List.reverse_cons, List.append_assoc]
      rw [heq_y] at hrec
      exact TMReachesSpace.step hsp1 hst (by simpa [List.length_cons, Nat.add_assoc] using hrec)
  have h1 := hloop pre ys hpre_nm hy_nm hlen
  obtain ⟨rs3', hrs3', hlen3', h3e⟩ := h3_eq
  rw [h3e] at h1
  have hsp_m1 : ∀ i, (setTape (setTape ts 0 t0) 3 (tapeOnMark (encNat k ++ rs3')) i).span ≤ S := fun i => by
    by_cases h3 : i = 3
    · subst h3; simp only [setTape_same]; have := tapeOnMark_span_le (encNat k ++ rs3'); simp at this; omega
    · simp only [setTape_ne _ h3]
      by_cases h0 : i = 0
      · subst h0; simp only [setTape_same]; exact h0_span
      · simp only [setTape_ne _ h0]; exact hS_other i h0 h3
  have hsp_m2 : ∀ i, (setTape (setTape ts 0 (t0.step .blank t0.head .R)) 3
      (tapeAt [] (encNat k ++ rs3')) i).span ≤ S := fun i => by
    by_cases h3 : i = 3
    · subst h3; simp only [setTape_same]; have := tapeAt_span_le [] (encNat k ++ rs3'); simp at this; omega
    · simp only [setTape_ne _ h3]
      by_cases h0 : i = 0
      · subst h0; simp only [setTape_same]; exact h0'_span
      · simp only [setTape_ne _ h0]; exact hS_other i h0 h3
  have hst_m : tmStep (ramToTM P)
      ⟨.init .rew3Next, setTape (setTape ts 0 t0) 3 (tapeOnMark (encNat k ++ rs3'))⟩ =
      some ⟨.init .loopRead, setTape (setTape ts 0 (t0.step .blank t0.head .R)) 3
        (tapeAt [] (encNat k ++ rs3'))⟩ := by
    have hact_c : ∀ s : Fin 6 → TapeSym,
        act2 s 3 .mark .R 0 (s 0) .R = act2 s 0 (s 0) .R 3 .mark .R := fun s => by
      funext j; by_cases hj0 : j = 0 <;> by_cases hj3 : j = 3 <;> simp [act2, hj0, hj3, h03, h03.symm]
    have hdel : ramToTMDelta P (.init .rew3Next)
        (fun j => (setTape (setTape ts 0 t0) 3 (tapeOnMark (encNat k ++ rs3')) j).head) =
        some (.init .loopRead, act2 (fun j => (setTape (setTape ts 0 t0) 3 (tapeOnMark (encNat k ++ rs3')) j).head)
          0 t0.head .R 3 .mark .R) := by
      unfold ramToTMDelta simInitDelta; dsimp only; simp only [setTape_same, tapeOnMark]
      congr 1; rw [hact_c]; simp [setTape_same]
    rw [tmStep_ramToTM hdel, apply_act2 _ h03]
    simp only [setTape_same, setTape_ne _ h03, tapeOnMark_step_R, setTape_update2 _ h03]
  refine ⟨tapeAt [] (encNat k ++ rs3'), ⟨encNat_valid_payload k, rs3', hrs3', hlen3', rfl⟩,
    by simpa [Nat.add_assoc] using h1.trans (sim6_step hsp_m1 hsp_m2 hst_m)⟩

/-- Helper: `initInputEntriesAux idx (xs ++ [b])` appends `(idx + xs.length, if b then 1 else 0)`. -/
private theorem initInputEntriesAux_append_singleton (idx : ℕ) (xs : List Bool) (b : Bool) :
    initInputEntriesAux idx (xs ++ [b]) =
      initInputEntriesAux idx xs ++ [(idx + xs.length, if b then 1 else 0)] := by
  induction xs generalizing idx with
  | nil => simp [initInputEntriesAux]
  | cons a xs' ih =>
    simp only [List.cons_append, initInputEntriesAux, List.length_cons, ih (idx + 1)]
    rw [show idx + 1 + xs'.length = idx + (xs'.length + 1) by omega]

/-- Startup initialization correctness for `ramToTM P`: starting from `tmInit (ramToTM P) x`,
`ramToTM P` reaches `.exec (clampPC P 0) 0` in at most `20 * (encMem (initMem x)).length + 30`
steps and space `S`, with Tape 1 holding `HasPayloadCap (encMem (initMem x)) C` and Tapes 2..5
holding valid `HasPayloadCap` payloads. -/
theorem sim_init {P : CRProgram} {C S : ℕ} (x : List Bool)
    (hC_init : (encMem (initMem x)).length + 10 ≤ C) (hCS : C + 4 ≤ S)
    (hxS : x.length + 2 ≤ S) :
    ∃ (steps : ℕ) (ts : Fin 6 → Tape TapeSym) (w2 w3 w4 w5 : List TapeSym),
      steps ≤ 20 * (encMem (initMem x)).length + 30 ∧
      (ts 0).span ≤ S ∧
      HasPayloadCap (encMem (initMem x)) C (ts 1) ∧
      HasPayloadCap w2 C (ts 2) ∧ w2.length + 1 ≤ C ∧
      HasPayloadCap w3 C (ts 3) ∧ w3.length + 1 ≤ C ∧
      HasPayloadCap w4 C (ts 4) ∧ w4.length + 1 ≤ C ∧
      HasPayloadCap w5 C (ts 5) ∧ w5.length + 1 ≤ C ∧
      TMReachesSpace (ramToTM P) S
        (tmInit (ramToTM P) x) steps ⟨.exec (clampPC P 0) 0, ts⟩ := by
  let encBit : Bool → TapeSym := fun b => if b then .b1 else .b0
  let mkTs : Tape TapeSym → Tape TapeSym → Tape TapeSym → Tape TapeSym → Fin 6 → Tape TapeSym :=
    fun t0 t1 t2 t3 i =>
      match i.val with
      | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3 | _ => tapeAt [] []
  have hmk0 : ∀ t0 t1 t2 t3, mkTs t0 t1 t2 t3 0 = t0 := fun _ _ _ _ => rfl
  have hmk1 : ∀ t0 t1 t2 t3, mkTs t0 t1 t2 t3 1 = t1 := fun _ _ _ _ => rfl
  have hmk2 : ∀ t0 t1 t2 t3, mkTs t0 t1 t2 t3 2 = t2 := fun _ _ _ _ => rfl
  have hmk3 : ∀ t0 t1 t2 t3, mkTs t0 t1 t2 t3 3 = t3 := fun _ _ _ _ => rfl
  have hmk45 : ∀ t0 t1 t2 t3 (i : Fin 6), i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 →
      mkTs t0 t1 t2 t3 i = tapeAt [] [] := fun _ _ _ _ i h0 h1 h2 h3 => by
    rcases i with ⟨v, hv⟩; match v, hv with
    | 0, _ => exact absurd rfl h0 | 1, _ => exact absurd rfl h1
    | 2, _ => exact absurd rfl h2 | 3, _ => exact absurd rfl h3
    | 4, _ => rfl | 5, _ => rfl
  have hset0 : ∀ t0 t0' t1 t2 t3, setTape (mkTs t0 t1 t2 t3) 0 t0' = mkTs t0' t1 t2 t3 := fun _ _ _ _ _ => by
    funext i; rcases i with ⟨v, hv⟩; match v, hv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  have hset1 : ∀ t0 t1 t1' t2 t3, setTape (mkTs t0 t1 t2 t3) 1 t1' = mkTs t0 t1' t2 t3 := fun _ _ _ _ _ => by
    funext i; rcases i with ⟨v, hv⟩; match v, hv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  have hset2 : ∀ t0 t1 t2 t2' t3, setTape (mkTs t0 t1 t2 t3) 2 t2' = mkTs t0 t1 t2' t3 := fun _ _ _ _ _ => by
    funext i; rcases i with ⟨v, hv⟩; match v, hv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  have hset3 : ∀ t0 t1 t2 t3 t3', setTape (mkTs t0 t1 t2 t3) 3 t3' = mkTs t0 t1 t2 t3' := fun _ _ _ _ _ => by
    funext i; rcases i with ⟨v, hv⟩; match v, hv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  -- Step 0: `putMarks` + `putAddr 0..3` + `rew3Init` (10 explicit steps to `loopRead`!)
  let t0Init : Tape TapeSym := Tape.ofList .blank (x.map encBit)
  have ht0Init_span : t0Init.span ≤ S := by
    cases hx : x.map encBit with
    | nil => simp [t0Init, hx, Tape.ofList, Tape.blankTape, Tape.span]; omega
    | cons a as =>
      have hlen : (a :: as).length = x.length := by rw [← hx, List.length_map]
      simp [t0Init, hx, Tape.ofList, Tape.span] at hlen ⊢; omega
  have hstep_pm : tmStep (ramToTM P) (tmInit (ramToTM P) x) =
      some ⟨.init (.putAddr 0), mkTs t0Init (tapeAt [] []) (tapeAt [] []) (tapeAt [] [])⟩ := by
    unfold tmStep ramToTM tmInit; dsimp only
    simp only [ramToTMDelta, simInitDelta]
    congr 2; funext i; rcases i with ⟨v, hv⟩
    match v, hv with
    | 0, _ => simp [mkTs, t0Init, encBit, tape_step_stay]
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  have hsp_init : ∀ i, ((tmInit (ramToTM P) x).tapes i).span ≤ S := fun i => by
    rcases i with ⟨v, hv⟩; match v, hv with
    | 0, _ => simpa [tmInit, ramToTM, t0Init, encBit] using ht0Init_span
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [tmInit, ramToTM, Tape.blankTape, Tape.span]; omega
  have hsp_mk : ∀ t0 t1 t2 t3, t0.span ≤ S → t1.span ≤ S → t2.span ≤ S → t3.span ≤ S →
      ∀ i, (mkTs t0 t1 t2 t3 i).span ≤ S := fun t0 t1 t2 t3 h0 h1 h2 h3 i => by
    rcases i with ⟨v, hv⟩; match v, hv with
    | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
    | 4, _ | 5, _ => simp [mkTs, tapeAt, Tape.span]; omega
  have hstep_pa0 : tmStep (ramToTM P) ⟨.init (.putAddr 0), mkTs t0Init (tapeAt [] []) (tapeAt [] []) (tapeAt [] [])⟩ =
      some ⟨.init (.putAddr 1), mkTs t0Init (tapeAt [] []) (tapeAt [] []) (tapeAt [.b1] [])⟩ := by
    rw [tmStep_ramToTM (by rfl), apply_act1, hset3]; rfl
  have hstep_pa1 :
      tmStep (ramToTM P) ⟨.init (.putAddr 1), mkTs t0Init (tapeAt [] []) (tapeAt [] []) (tapeAt [.b1] [])⟩ =
      some ⟨.init (.putAddr 2), mkTs t0Init (tapeAt [] []) (tapeAt [] []) (tapeAt [.b0, .b1] [])⟩ := by
    rw [tmStep_ramToTM (by rfl), apply_act1, hset3]; rfl
  have hstep_pa2 :
      tmStep (ramToTM P) ⟨.init (.putAddr 2), mkTs t0Init (tapeAt [] []) (tapeAt [] []) (tapeAt [.b0, .b1] [])⟩ =
      some ⟨.init (.putAddr 3), mkTs t0Init (tapeAt [] []) (tapeAt [] []) (tapeAt [.b0, .b0, .b1] [])⟩ := by
    rw [tmStep_ramToTM (by rfl), apply_act1, hset3]; rfl
  have hstep_pa3 :
      tmStep (ramToTM P) ⟨.init (.putAddr 3), mkTs t0Init (tapeAt [] []) (tapeAt [] []) (tapeAt [.b0, .b0, .b1] [])⟩ =
      some ⟨.init .rew3Init, mkTs t0Init (tapeAt [] []) (tapeAt [] []) (tapeAt [.b0, .b1] [.b0, .b1])⟩ := by
    rw [tmStep_ramToTM (by rfl), apply_act1, hset3]; rfl
  have henc9 : encNat 9 = [.b1, .b0, .b0, .b1] := by
    rw [encNat]; rw [show (9 : ℕ) % 2 = 1 from rfl, show (9 : ℕ) / 2 = 4 from rfl]
    rw [encNat]; rw [show (4 : ℕ) % 2 = 0 from rfl, show (4 : ℕ) / 2 = 2 from rfl]
    rw [encNat]; rw [show (2 : ℕ) % 2 = 0 from rfl, show (2 : ℕ) / 2 = 1 from rfl]
    rw [encNat]; rw [show (1 : ℕ) % 2 = 1 from rfl, show (1 : ℕ) / 2 = 0 from rfl]
    rw [encNat]; rfl
  obtain ⟨ys9, _, _, hy9_ne, hrew9⟩ := sim6_rew_loop 3 (.init .rew3Init) (.init .loopRead)
    (mkTs t0Init (tapeAt [] []) (tapeAt [] []) (tapeAt [] []))
    (fun i hi3 => by
      rcases i with ⟨v, hv⟩; match v, hv with
      | 0, _ => exact ht0Init_span
      | 1, _ | 2, _ | 4, _ | 5, _ => simp [mkTs, tapeAt, Tape.span]; omega
      | 3, _ => exact absurd rfl hi3)
    (fun s hs => by simp [ramToTMDelta, simInitDelta, hs])
    (fun s hs => by cases h : s 3 <;> first | exact absurd h hs | simp [ramToTMDelta, simInitDelta, h])
    [.b0, .b1] [.b0, .b1] (by simp) (by simp) (by simp; omega)
  have hys9_eq : ys9 = encNat 9 := by rw [hy9_ne (by simp), henc9]; rfl
  rw [hset3, hset3, hys9_eq] at hrew9
  have hstart : TMReachesSpace (ramToTM P) S (tmInit (ramToTM P) x) 9
      ⟨.init .loopRead, mkTs t0Init (tapeAt [] []) (tapeAt [] []) (tapeAt [] (encNat 9))⟩ := by
    have h01 := sim6_step hsp_init (hsp_mk _ _ _ _ ht0Init_span (by simp [tapeAt, Tape.span]; omega)
      (by simp [tapeAt, Tape.span]; omega) (by simp [tapeAt, Tape.span]; omega)) hstep_pm
    have h12 := sim6_step (hsp_mk _ _ _ _ ht0Init_span (by simp [tapeAt, Tape.span]; omega)
      (by simp [tapeAt, Tape.span]; omega) (by simp [tapeAt, Tape.span]; omega))
      (hsp_mk _ _ _ _ ht0Init_span (by simp [tapeAt, Tape.span]; omega)
        (by simp [tapeAt, Tape.span]; omega) (by simp [tapeAt, Tape.span]; omega)) hstep_pa0
    have h23 := sim6_step (hsp_mk _ _ _ _ ht0Init_span (by simp [tapeAt, Tape.span]; omega)
      (by simp [tapeAt, Tape.span]; omega) (by simp [tapeAt, Tape.span]; omega))
      (hsp_mk _ _ _ _ ht0Init_span (by simp [tapeAt, Tape.span]; omega)
        (by simp [tapeAt, Tape.span]; omega) (by simp [tapeAt, Tape.span]; omega)) hstep_pa1
    have h34 := sim6_step (hsp_mk _ _ _ _ ht0Init_span (by simp [tapeAt, Tape.span]; omega)
      (by simp [tapeAt, Tape.span]; omega) (by simp [tapeAt, Tape.span]; omega))
      (hsp_mk _ _ _ _ ht0Init_span (by simp [tapeAt, Tape.span]; omega)
        (by simp [tapeAt, Tape.span]; omega) (by simp [tapeAt, Tape.span]; omega)) hstep_pa2
    have h45 := sim6_step (hsp_mk _ _ _ _ ht0Init_span (by simp [tapeAt, Tape.span]; omega)
      (by simp [tapeAt, Tape.span]; omega) (by simp [tapeAt, Tape.span]; omega))
      (hsp_mk _ _ _ _ ht0Init_span (by simp [tapeAt, Tape.span]; omega)
        (by simp [tapeAt, Tape.span]; omega) (by simp [tapeAt, Tape.span]; omega)) hstep_pa3
    exact ((((h01.trans h12).trans h23).trans h34).trans h45).trans hrew9
  -- Helper: `(encNat (10 + k)).length ≤ (encMem (initMem x)).length + 4` for all `k ≤ x.length`
  have hmem_init_split : encMem (initMem x) =
      encMem (initInputEntriesAux 10 x) ++ encEntry 0 (x.length : ℤ) := by
    simp [initMem, encMem]
  have hlen_x_le : (encNat x.length).length + 3 ≤ (encMem (initMem x)).length := by
    rw [hmem_init_split, List.length_append]
    simp [encEntry, encInt]; omega
  -- Main loop over remaining bits `rem` of `x = done ++ rem`
  have hloop : ∀ (rem done : List Bool) (rs1 : List TapeSym) (t2 t3 : Tape TapeSym),
      x = done ++ rem →
      (∀ s ∈ rs1, s = .blank) →
      (encMem (initInputEntriesAux 10 done)).length + rs1.length ≤ C →
      HasPayloadCap (encNat done.length) C t2 →
      HasPayloadCap (encNat (9 + done.length)) C t3 →
      ∃ (d : ℕ) (rs1F : List TapeSym) (t2F t3F : Tape TapeSym),
        d ≤ 14 * (encMem (initInputEntriesAux (10 + done.length) rem)).length ∧
        (∀ s ∈ rs1F, s = .blank) ∧
        (encMem (initInputEntriesAux 10 x)).length + rs1F.length ≤ C ∧
        HasPayloadCap (encNat x.length) C t2F ∧
        HasPayloadCap (encNat (9 + x.length)) C t3F ∧
        TMReachesSpace (ramToTM P) S
          ⟨.init .loopRead, mkTs
            ⟨(done.map encBit).reverse, (rem.map encBit).head?.getD .blank, (rem.map encBit).tail⟩
            (tapeAt (encMem (initInputEntriesAux 10 done)).reverse rs1) t2 t3⟩
          d
          ⟨.init .loopRead, mkTs ⟨(x.map encBit).reverse, .blank, []⟩
            (tapeAt (encMem (initInputEntriesAux 10 x)).reverse rs1F) t2F t3F⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro done rs1 t2 t3 hxeq hrs1 hlen1 hc2 hc3
      simp only [List.append_nil] at hxeq; subst hxeq
      have ht0_sp : (⟨(x.map encBit).reverse, TapeSym.blank, []⟩ : Tape TapeSym).span ≤ S := by
        simp [Tape.span]; omega
      have ht1_sp : (tapeAt (encMem (initInputEntriesAux 10 x)).reverse rs1).span ≤ S := by
        have := tapeAt_span_le (encMem (initInputEntriesAux 10 x)).reverse rs1
        simp only [List.length_reverse] at this; omega
      refine ⟨0, rs1, t2, t3, by simp [initInputEntriesAux, encMem], hrs1, hlen1, hc2, hc3,
        TMReachesSpace.refl (hsp_mk _ _ _ _ ht0_sp ht1_sp
          (by have := hc2.span_le; omega) (by have := hc3.span_le; omega))⟩
    | cons b rem' ih =>
      intro done rs1 t2 t3 hxeq hrs1 hlen1 hc2 hc3
      have haux_split : initInputEntriesAux 10 x =
          initInputEntriesAux 10 done ++ initInputEntriesAux (10 + done.length) (b :: rem') := by
        rw [hxeq]
        have hgen : ∀ (idx : ℕ) (l₁ l₂ : List Bool),
            initInputEntriesAux idx (l₁ ++ l₂) =
              initInputEntriesAux idx l₁ ++ initInputEntriesAux (idx + l₁.length) l₂ := by
          intro idx l₁; induction l₁ generalizing idx with
          | nil => intro l₂; simp [initInputEntriesAux]
          | cons a l₁' ihl =>
            intro l₂; simp only [List.cons_append, initInputEntriesAux, List.length_cons, ihl (idx + 1)]
            rw [show idx + 1 + l₁'.length = idx + (l₁'.length + 1) by omega]
        exact hgen 10 done (b :: rem')
      have hmem_done_le : (encMem (initInputEntriesAux 10 done)).length +
          (encEntry (10 + done.length) (if b then 1 else 0)).length ≤ (encMem (initMem x)).length := by
        rw [hmem_init_split, haux_split, encMem_append, List.length_append, List.length_append]
        simp only [initInputEntriesAux, encMem, List.flatMap_cons, List.length_append]; omega
      have hlen_entry : (encEntry (10 + done.length) (if b then 1 else 0)).length =
          (encNat (10 + done.length)).length + (if b then 2 else 1) + 2 := by
        cases b <;> simp [encEntry, encInt, encNat]
      have hk2_le : (encNat (done.length + 1)).length + 1 ≤ C := by
        have h1 : (encNat (done.length + 1)).length ≤ (encNat (10 + done.length)).length := by
          rw [encNat_length, encNat_length]; exact Nat.size_le_size (by omega)
        omega
      have hk3_le : (encNat (9 + done.length + 1)).length + 1 ≤ C := by
        have h1 : 9 + done.length + 1 = 10 + done.length := by omega
        rw [h1]; omega
      set t0_cur : Tape TapeSym := ⟨(done.map encBit).reverse, encBit b, rem'.map encBit⟩
      have ht0_sp : t0_cur.span ≤ S := by
        have hlx : done.length + (rem'.length + 1) = x.length := by rw [hxeq]; simp
        simp [t0_cur, Tape.span]; omega
      set pre1_d := (encMem (initInputEntriesAux 10 done)).reverse
      have ht1_sp : (tapeAt pre1_d rs1).span ≤ S := by
        have := tapeAt_span_le pre1_d rs1
        have hp : pre1_d.length = (encMem (initInputEntriesAux 10 done)).length := by simp [pre1_d]
        omega
      -- Step 1: `loopRead` → `inc2 b`
      have hsp_lr : ∀ i, (mkTs t0_cur (tapeAt pre1_d rs1) t2 t3 i).span ≤ S :=
        hsp_mk _ _ _ _ ht0_sp ht1_sp (by have := hc2.span_le; omega) (by have := hc3.span_le; omega)
      have hst_lr : tmStep (ramToTM P) ⟨.init .loopRead, mkTs t0_cur (tapeAt pre1_d rs1) t2 t3⟩ =
          some ⟨.init (.inc2 b), mkTs t0_cur (tapeAt pre1_d rs1) t2 t3⟩ := by
        have hdel : ramToTMDelta P (.init .loopRead) (fun j => (mkTs t0_cur (tapeAt pre1_d rs1) t2 t3 j).head) =
            some (.init (.inc2 b), stayAll6 (fun j => (mkTs t0_cur (tapeAt pre1_d rs1) t2 t3 j).head)) := by
          cases b <;> simp [ramToTMDelta, simInitDelta, mkTs, t0_cur, encBit]
        rw [tmStep_ramToTM hdel, apply_stayAll6]
      -- Step 2: `inc2 b → rew2Inc b → inc3 b`
      obtain ⟨d2, t2', hd2, hc2', hr_inc2⟩ := sim6_incTape (P := P) 2
        (.init (.inc2 b)) (.init (.rew2Inc b)) (.init (.inc3 b))
        (mkTs t0_cur (tapeAt pre1_d rs1) t2 t3) done.length hk2_le hCS hc2
        (fun i _ => hsp_lr i)
        (fun s hs => by simp [ramToTMDelta, simInitDelta, hs])
        (fun s hs => by cases h : s 2 <;> first | exact absurd h hs | simp [ramToTMDelta, simInitDelta, h])
        (fun s hs => by simp [ramToTMDelta, simInitDelta, hs])
        (fun s hs => by cases h : s 2 <;> first | exact absurd h hs | simp [ramToTMDelta, simInitDelta, h])
      rw [hset2] at hr_inc2
      -- Step 3: `inc3 b → rew3Inc b → copyKey b`
      obtain ⟨d3, t3a, hd3, hc3a, hr_inc3⟩ := sim6_incTape (P := P) 3
        (.init (.inc3 b)) (.init (.rew3Inc b)) (.init (.copyKey b))
        (mkTs t0_cur (tapeAt pre1_d rs1) t2' t3) (9 + done.length) hk3_le hCS hc3
        (fun i _ => hsp_mk _ _ _ _ ht0_sp ht1_sp (by have := hc2'.span_le; omega) (by have := hc3.span_le; omega) i)
        (fun s hs => by simp [ramToTMDelta, simInitDelta, hs])
        (fun s hs => by cases h : s 3 <;> first | exact absurd h hs | simp [ramToTMDelta, simInitDelta, h])
        (fun s hs => by simp [ramToTMDelta, simInitDelta, hs])
        (fun s hs => by cases h : s 3 <;> first | exact absurd h hs | simp [ramToTMDelta, simInitDelta, h])
      rw [hset3] at hr_inc3
      have h9eq : 9 + done.length + 1 = 10 + done.length := by omega
      rw [h9eq] at hc3a
      obtain ⟨_, rs3, hrs3, hlen3, ht3a_eq⟩ := hc3a
      -- Step 4: `copyKey b` copies `encNat (10 + done.length)` from Tape 3 onto Tape 1
      have h13 : (1 : Fin 6) ≠ 3 := by decide
      obtain ⟨rs1a, hrs1a, hle1a, hcopyK⟩ := sim6_copy_loop (P := P) 1 3 h13 .blank (.init (.copyKey b))
        (mkTs t0_cur (tapeAt [] []) t2' (tapeAt [] [])) hCS
        (fun i hi1 hi3 => by
          rcases i with ⟨v, hv⟩; match v, hv with
          | 0, _ => exact ht0_sp | 1, _ => exact absurd rfl hi1
          | 2, _ => have := hc2'.span_le; exact le_trans this (by omega)
          | 3, _ => exact absurd rfl hi3 | 4, _ | 5, _ => simp [mkTs, tapeAt, Tape.span]; omega)
        (fun s hs => by cases h : s 3 <;> first | exact absurd h hs | simp [ramToTMDelta, simInitDelta, h])
        pre1_d rs1 [] (encNat (10 + done.length)) rs3 hrs1
        (fun c hc => (encNat_valid_payload _ c hc).1)
        (by simp [pre1_d]; omega) (by simp [pre1_d]; omega) (by simp; omega)
      simp only [hset1, hset3, List.append_nil] at hcopyK
      rw [← ht3a_eq] at hcopyK
      -- Step 5: write `.sep`, `.pos`, (optional `.b1`), `.term` onto Tape 1 → `.rew3Next`
      set pre1k := (encNat (10 + done.length)).reverse ++ pre1_d
      have hpre1k_len :
          pre1k.length = (encNat (10 + done.length)).length + (encMem (initInputEntriesAux 10 done)).length := by
        simp [pre1k, pre1_d]
      have ht3_mid_sp : (tapeAt (encNat (10 + done.length)).reverse rs3).span ≤ S := by
        have := tapeAt_span_le (encNat (10 + done.length)).reverse rs3; simp at this; omega
      have hle1a' : pre1k.length + rs1a.length ≤ C := by simp [pre1k, pre1_d] at hle1a ⊢; omega
      have hstep_sep : tmStep (ramToTM P)
          ⟨.init (.copyKey b), mkTs t0_cur (tapeAt pre1k rs1a) t2' (tapeAt (encNat (10 + done.length)).reverse rs3)⟩ =
          some ⟨.init (.writeVal1 b), mkTs t0_cur (tapeAt (.sep :: pre1k) rs1a.tail) t2'
            (tapeAt (encNat (10 + done.length)).reverse rs3)⟩ := by
        have hdel : ramToTMDelta P (.init (.copyKey b))
            (fun j => (mkTs t0_cur (tapeAt pre1k rs1a) t2' (tapeAt (encNat (10 + done.length)).reverse rs3) j).head) =
            some (.init (.writeVal1 b), act1 (fun j => (mkTs t0_cur (tapeAt pre1k rs1a) t2'
              (tapeAt (encNat (10 + done.length)).reverse rs3) j).head) 1 .sep .R) := by
          simp [ramToTMDelta, simInitDelta, mkTs, tapeAt_head_blanks _ rs3 hrs3]
        rw [tmStep_ramToTM hdel, apply_act1, hset1, hmk1, tapeAt_step_R_blanks]
      have hstep_v1 : tmStep (ramToTM P)
          ⟨.init (.writeVal1 b), mkTs t0_cur (tapeAt (.sep :: pre1k) rs1a.tail) t2'
            (tapeAt (encNat (10 + done.length)).reverse rs3)⟩ =
          some ⟨.init (.writeVal2 b), mkTs t0_cur (tapeAt (.pos :: .sep :: pre1k) rs1a.tail.tail) t2'
            (tapeAt (encNat (10 + done.length)).reverse rs3)⟩ := by
        rw [tmStep_ramToTM (by rfl), apply_act1, hset1, hmk1, tapeAt_step_R_blanks]
      have hnext_pre : (encMem (initInputEntriesAux 10 (done ++ [b]))).reverse =
          (if b then [.term, .b1, .pos, .sep] else [.term, .pos, .sep]) ++ pre1k := by
        rw [initInputEntriesAux_append_singleton, encMem_append,
          show encMem [(10 + done.length, if b then 1 else 0)] =
            encEntry (10 + done.length) (if b then 1 else 0) by simp [encMem],
          List.reverse_append]
        cases b <;> simp [encEntry, encInt, encNat, pre1k, pre1_d, List.append_assoc]
      have hval_steps : ∃ (dv : ℕ) (rs1b : List TapeSym),
          dv ≤ 4 ∧ (∀ s ∈ rs1b, s = .blank) ∧
          (encMem (initInputEntriesAux 10 (done ++ [b]))).length + rs1b.length ≤ C ∧
          TMReachesSpace (ramToTM P) S
            ⟨.init (.copyKey b), mkTs t0_cur (tapeAt pre1k rs1a) t2' (tapeAt (encNat (10 + done.length)).reverse rs3)⟩
            dv
            ⟨.init .rew3Next, mkTs t0_cur (tapeAt (encMem (initInputEntriesAux 10 (done ++ [b]))).reverse rs1b) t2'
              (tapeAt (encNat (10 + done.length)).reverse rs3)⟩ := by
        have hlen_next : (encMem (initInputEntriesAux 10 (done ++ [b]))).length =
            (encMem (initInputEntriesAux 10 done)).length +
              (encEntry (10 + done.length) (if b then 1 else 0)).length := by
          rw [initInputEntriesAux_append_singleton, encMem_append, List.length_append]; simp [encMem]
        have hsp_a :
            ∀ i, (mkTs t0_cur (tapeAt pre1k rs1a) t2' (tapeAt (encNat (10 + done.length)).reverse rs3) i).span ≤ S :=
          hsp_mk _ _ _ _ ht0_sp (by have := tapeAt_span_le pre1k rs1a; omega)
            (by have := hc2'.span_le; omega) ht3_mid_sp
        have hsp_b : ∀ i, (mkTs t0_cur (tapeAt (.sep :: pre1k) rs1a.tail) t2'
            (tapeAt (encNat (10 + done.length)).reverse rs3) i).span ≤ S :=
          hsp_mk _ _ _ _ ht0_sp (by
            have := tapeAt_span_le (.sep :: pre1k) rs1a.tail
            cases rs1a <;> simp at this hle1a' ⊢ <;> omega)
            (by have := hc2'.span_le; omega) ht3_mid_sp
        have hsp_c : ∀ i, (mkTs t0_cur (tapeAt (.pos :: .sep :: pre1k) rs1a.tail.tail) t2'
            (tapeAt (encNat (10 + done.length)).reverse rs3) i).span ≤ S :=
          hsp_mk _ _ _ _ ht0_sp (by
            have := tapeAt_span_le (.pos :: .sep :: pre1k) rs1a.tail.tail
            have htl : rs1a.tail.tail.length ≤ rs1a.length := by simp only [List.length_tail]; omega
            simp at this; omega)
            (by have := hc2'.span_le; omega) ht3_mid_sp
        cases b with
        | false =>
          have hst_v2 : tmStep (ramToTM P)
              ⟨.init (.writeVal2 false), mkTs t0_cur (tapeAt (.pos :: .sep :: pre1k) rs1a.tail.tail) t2'
                (tapeAt (encNat (10 + done.length)).reverse rs3)⟩ =
              some ⟨.init .rew3Next, mkTs t0_cur (tapeAt (.term :: .pos :: .sep :: pre1k) rs1a.tail.tail.tail) t2'
                (tapeAt (encNat (10 + done.length)).reverse rs3)⟩ := by
            rw [tmStep_ramToTM (by rfl), apply_act1, hset1, hmk1, tapeAt_step_R_blanks]
          have hcap_f :
              (encMem (initInputEntriesAux 10 (done ++ [false]))).length + rs1a.tail.tail.tail.length ≤ C := by
            have htl : rs1a.tail.tail.tail.length + 3 ≤ rs1a.length + 3 := by
              cases rs1a with | nil => simp | cons _ r1 => cases r1 with | nil => simp | cons _ r2 => cases r2 <;> simp
            have htl2 : rs1a.tail.tail.tail.length ≤ rs1a.length - 3 := by
              cases rs1a with | nil => simp | cons _ r1 => cases r1 with | nil => simp | cons _ r2 => cases r2 <;> simp
            simp only [Bool.false_eq_true, ↓reduceIte] at hlen_entry hlen_next hmem_done_le
            omega
          have hsp_d : ∀ i, (mkTs t0_cur (tapeAt (.term :: .pos :: .sep :: pre1k) rs1a.tail.tail.tail) t2'
              (tapeAt (encNat (10 + done.length)).reverse rs3) i).span ≤ S :=
            hsp_mk _ _ _ _ ht0_sp (by
              have := tapeAt_span_le (.term :: .pos :: .sep :: pre1k) rs1a.tail.tail.tail
              simp only [List.length_cons] at this
              simp only [Bool.false_eq_true, ↓reduceIte] at hlen_entry hlen_next
              omega)
              (by have := hc2'.span_le; omega) ht3_mid_sp
          refine ⟨3, rs1a.tail.tail.tail, by omega, allBlank_tail (allBlank_tail (allBlank_tail hrs1a)), hcap_f, ?_⟩
          rw [hnext_pre]; simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
          exact ((sim6_step hsp_a hsp_b hstep_sep).trans (sim6_step hsp_b hsp_c hstep_v1)).trans
            (sim6_step hsp_c hsp_d hst_v2)
        | true =>
          have hst_v2 : tmStep (ramToTM P)
              ⟨.init (.writeVal2 true), mkTs t0_cur (tapeAt (.pos :: .sep :: pre1k) rs1a.tail.tail) t2'
                (tapeAt (encNat (10 + done.length)).reverse rs3)⟩ =
              some ⟨.init .writeVal3, mkTs t0_cur (tapeAt (.b1 :: .pos :: .sep :: pre1k) rs1a.tail.tail.tail) t2'
                (tapeAt (encNat (10 + done.length)).reverse rs3)⟩ := by
            rw [tmStep_ramToTM (by rfl), apply_act1, hset1, hmk1, tapeAt_step_R_blanks]
          have hst_v3 : tmStep (ramToTM P)
              ⟨.init .writeVal3, mkTs t0_cur (tapeAt (.b1 :: .pos :: .sep :: pre1k) rs1a.tail.tail.tail) t2'
                (tapeAt (encNat (10 + done.length)).reverse rs3)⟩ =
              some ⟨.init .rew3Next,
                mkTs t0_cur (tapeAt (.term :: .b1 :: .pos :: .sep :: pre1k) rs1a.tail.tail.tail.tail) t2'
                  (tapeAt (encNat (10 + done.length)).reverse rs3)⟩ := by
            rw [tmStep_ramToTM (by rfl), apply_act1, hset1, hmk1, tapeAt_step_R_blanks]
          have htl3 : rs1a.tail.tail.tail.length ≤ rs1a.length - 3 := by
            cases rs1a with | nil => simp | cons _ r1 => cases r1 with | nil => simp | cons _ r2 => cases r2 <;> simp
          have htl4 : rs1a.tail.tail.tail.tail.length ≤ rs1a.length - 4 := by
            cases rs1a with
            | nil => simp
            | cons _ r1 =>
              cases r1 with
              | nil => simp
              | cons _ r2 => cases r2 with | nil => simp | cons _ r3 => cases r3 <;> simp
          have hcap_t :
              (encMem (initInputEntriesAux 10 (done ++ [true]))).length + rs1a.tail.tail.tail.tail.length ≤ C := by
            simp only [↓reduceIte] at hlen_entry hlen_next hmem_done_le; omega
          have hsp_d : ∀ i, (mkTs t0_cur (tapeAt (.b1 :: .pos :: .sep :: pre1k) rs1a.tail.tail.tail) t2'
              (tapeAt (encNat (10 + done.length)).reverse rs3) i).span ≤ S :=
            hsp_mk _ _ _ _ ht0_sp (by
              have := tapeAt_span_le (.b1 :: .pos :: .sep :: pre1k) rs1a.tail.tail.tail
              simp only [List.length_cons] at this
              simp only [↓reduceIte] at hlen_entry hlen_next hmem_done_le; omega)
              (by have := hc2'.span_le; omega) ht3_mid_sp
          have hsp_e : ∀ i, (mkTs t0_cur (tapeAt (.term :: .b1 :: .pos :: .sep :: pre1k) rs1a.tail.tail.tail.tail) t2'
              (tapeAt (encNat (10 + done.length)).reverse rs3) i).span ≤ S :=
            hsp_mk _ _ _ _ ht0_sp (by
              have := tapeAt_span_le (.term :: .b1 :: .pos :: .sep :: pre1k) rs1a.tail.tail.tail.tail
              simp only [List.length_cons] at this
              simp only [↓reduceIte] at hlen_entry hlen_next; omega)
              (by have := hc2'.span_le; omega) ht3_mid_sp
          refine ⟨4, rs1a.tail.tail.tail.tail, by omega,
            allBlank_tail (allBlank_tail (allBlank_tail (allBlank_tail hrs1a))), hcap_t, ?_⟩
          rw [hnext_pre]; simp only [↓reduceIte, List.cons_append, List.nil_append]
          exact (((sim6_step hsp_a hsp_b hstep_sep).trans (sim6_step hsp_b hsp_c hstep_v1)).trans
            (sim6_step hsp_c hsp_d hst_v2)).trans (sim6_step hsp_d hsp_e hst_v3)
      obtain ⟨dv, rs1b, hdv, hrs1b, hlen1b, hval⟩ := hval_steps
      -- Step 6: `rew3Next` rewinds Tape 3 and advances Tape 0 to `done ++ [b]`
      have ht0_next : t0_cur.step .blank t0_cur.head .R =
          ⟨((done ++ [b]).map encBit).reverse, (rem'.map encBit).head?.getD .blank, (rem'.map encBit).tail⟩ := by
        cases rem' <;>
          simp [t0_cur, Tape.step, Tape.write, Tape.move, Tape.moveRight, List.map_append, List.reverse_append]
      have ht0_next_sp : (t0_cur.step .blank t0_cur.head .R).span ≤ S := by
        rw [ht0_next]
        have hlx : done.length + 1 + rem'.length = x.length := by rw [hxeq]; simp; omega
        cases rem' <;> simp [Tape.span, List.length_map, List.length_reverse] at hlx ⊢ <;> omega
      obtain ⟨t3', hc3', hrew3N⟩ := sim6_rew3Next
        (mkTs (tapeAt [] []) (tapeAt (encMem (initInputEntriesAux 10 (done ++ [b]))).reverse rs1b) t2' (tapeAt [] []))
        (10 + done.length) t0_cur ht0_sp ht0_next_sp hCS
        (fun i hi0 hi3 => by
          rcases i with ⟨v, hv⟩; match v, hv with
          | 0, _ => exact absurd rfl hi0
          | 1, _ => have := tapeAt_span_le (encMem (initInputEntriesAux 10 (done ++ [b]))).reverse rs1b
                    simp only [List.length_reverse, mkTs] at this ⊢; omega
          | 2, _ => have := hc2'.span_le; exact le_trans this (by omega)
          | 3, _ => exact absurd rfl hi3
          | 4, _ | 5, _ => simp [mkTs, tapeAt, Tape.span]; omega)
        (encNat (10 + done.length)).reverse rs3
        (fun c hc => (encNat_valid_payload _ c (List.mem_reverse.mp hc)).2)
        (by cases rs3 with | nil => simp | cons r rs' => simp [hrs3 r (by simp)])
        (by cases rs3 <;> simp at hlen3 hk3_le ⊢ <;> omega)
        ⟨if rs3 = [] then [.blank] else rs3,
          by split_ifs; simp; exact hrs3,
          by split_ifs <;> (try simp) <;> omega,
          by split_ifs <;> simp⟩
      simp only [hset0, hset3, ht0_next] at hrew3N
      -- Recurse on `rem'` with `done ++ [b]`
      have hc2'_done : HasPayloadCap (encNat (done ++ [b]).length) C t2' := by simpa using hc2'
      have hc3'_done : HasPayloadCap (encNat (9 + (done ++ [b]).length)) C t3' := by
        have : 9 + (done ++ [b]).length = 10 + done.length := by simp; omega
        rw [this]; exact hc3'
      obtain ⟨dRest, rs1F, t2F, t3F, hdRest, hrs1F, hlen1F, hc2F, hc3F, hrec⟩ :=
        ih (done ++ [b]) rs1b t2' t3' (by rw [hxeq]; simp) hrs1b hlen1b hc2'_done hc3'_done
      have htot := (((((sim6_step hsp_lr hsp_lr hst_lr).trans hr_inc2).trans hr_inc3).trans hcopyK).trans
        hval).trans (hrew3N.trans hrec)
      have hrem_len : (encMem (initInputEntriesAux (10 + done.length) (b :: rem'))).length =
          (encEntry (10 + done.length) (if b then 1 else 0)).length +
          (encMem (initInputEntriesAux (10 + (done ++ [b]).length) rem')).length := by
        simp only [initInputEntriesAux, encMem, List.flatMap_cons, List.length_append,
          List.length_singleton]
        rw [show 10 + done.length + 1 = 10 + (done.length + 1) by omega]
      have hk2_lt : (encNat done.length).length ≤ (encNat (10 + done.length)).length := by
        rw [encNat_length, encNat_length]; exact Nat.size_le_size (by omega)
      have hk3_lt : (encNat (9 + done.length)).length ≤ (encNat (10 + done.length)).length := by
        rw [encNat_length, encNat_length]; exact Nat.size_le_size (by omega)
      refine ⟨_, rs1F, t2F, t3F, ?_, hrs1F, hlen1F, hc2F, hc3F, htot⟩
      rw [hrem_len]; simp only [List.length_reverse] at hdRest ⊢; omega
  -- Apply `hloop` starting from `done = []`, `rem = x`
  obtain ⟨dLoop, rs1F, t2F, t3F, hdLoop, hrs1F, hlen1F, hc2F, hc3F, hreach_loop⟩ :=
    hloop x [] [] (tapeAt [] []) (tapeAt [] (encNat 9)) rfl (fun _ h => nomatch h)
      (by simp [initInputEntriesAux, encMem])
      ⟨by simp [encNat], [], by simp, by simp [encNat], by simp [encNat]⟩
      ⟨encNat_valid_payload _, [], by simp, by simp [henc9]; omega, by simp⟩
  have hloop_start_eq : mkTs ⟨([].map encBit).reverse, (x.map encBit).head?.getD .blank, (x.map encBit).tail⟩
      (tapeAt (encMem (initInputEntriesAux 10 [])).reverse []) (tapeAt [] []) (tapeAt [] (encNat 9)) =
      mkTs t0Init (tapeAt [] []) (tapeAt [] []) (tapeAt [] (encNat 9)) := by
    have ht0_eq : (⟨([].map encBit).reverse, (x.map encBit).head?.getD .blank, (x.map encBit).tail⟩ : Tape TapeSym) =
        t0Init := by cases hx : x.map encBit <;> simp [t0Init, hx, Tape.ofList, Tape.blankTape]
    rw [ht0_eq]; simp [initInputEntriesAux, encMem]
  rw [hloop_start_eq] at hreach_loop
  -- Final phase: `loopRead` (.blank) → `finalSep` → `finalSign` → `finalCopyLen`
  --   → `finalRew1` → `finalRew2` → `finalErase2` → `finalRew2End`
  set t0F : Tape TapeSym := ⟨(x.map encBit).reverse, .blank, []⟩
  have ht0F_sp : t0F.span ≤ S := by simp [t0F, Tape.span]; omega
  set pre1x := (encMem (initInputEntriesAux 10 x)).reverse
  have hpre1x_len : pre1x.length = (encMem (initInputEntriesAux 10 x)).length := by simp [pre1x]
  have hc2F_sp : t2F.span ≤ S := by have := hc2F.span_le; omega
  obtain ⟨_, rs2F, hrs2F, hlen2F, ht2F_eq⟩ := hc2F
  have hsp_f0 : ∀ i, (mkTs t0F (tapeAt pre1x rs1F) t2F t3F i).span ≤ S :=
    hsp_mk _ _ _ _ ht0F_sp (by have := tapeAt_span_le pre1x rs1F; omega)
      hc2F_sp (by have := hc3F.span_le; omega)
  have hst_f0 : tmStep (ramToTM P) ⟨.init .loopRead, mkTs t0F (tapeAt pre1x rs1F) t2F t3F⟩ =
      some ⟨.init .finalSep, mkTs t0F (tapeAt pre1x rs1F) t2F t3F⟩ := by
    have hdel : ramToTMDelta P (.init .loopRead) (fun j => (mkTs t0F (tapeAt pre1x rs1F) t2F t3F j).head) =
        some (.init .finalSep, stayAll6 (fun j => (mkTs t0F (tapeAt pre1x rs1F) t2F t3F j).head)) := by
      simp [ramToTMDelta, simInitDelta, mkTs, t0F]
    rw [tmStep_ramToTM hdel, apply_stayAll6]
  have hst_f1 : tmStep (ramToTM P) ⟨.init .finalSep, mkTs t0F (tapeAt pre1x rs1F) t2F t3F⟩ =
      some ⟨.init .finalSign, mkTs t0F (tapeAt (.sep :: pre1x) rs1F.tail) t2F t3F⟩ := by
    rw [tmStep_ramToTM (by rfl), apply_act1, hset1, hmk1, tapeAt_step_R_blanks]
  have hst_f2 : tmStep (ramToTM P) ⟨.init .finalSign, mkTs t0F (tapeAt (.sep :: pre1x) rs1F.tail) t2F t3F⟩ =
      some ⟨.init .finalCopyLen, mkTs t0F (tapeAt (.pos :: .sep :: pre1x) rs1F.tail.tail) t2F t3F⟩ := by
    rw [tmStep_ramToTM (by rfl), apply_act1, hset1, hmk1, tapeAt_step_R_blanks]
  have hpre1x_le : pre1x.length + (encNat x.length).length + 3 = (encMem (initMem x)).length := by
    rw [hmem_init_split, List.length_append]
    simp only [pre1x, List.length_reverse, encEntry, encInt, encNat, List.length_append,
      List.length_cons, List.length_nil, Int.natAbs_natCast]; omega
  have hsp_f1 : ∀ i, (mkTs t0F (tapeAt (.sep :: pre1x) rs1F.tail) t2F t3F i).span ≤ S :=
    hsp_mk _ _ _ _ ht0F_sp (by
      have := tapeAt_span_le (.sep :: pre1x) rs1F.tail
      cases rs1F <;> simp at this hlen1F ⊢ <;> omega)
      hc2F_sp (by have := hc3F.span_le; omega)
  have hsp_f2 : ∀ i, (mkTs t0F (tapeAt (.pos :: .sep :: pre1x) rs1F.tail.tail) t2F t3F i).span ≤ S :=
    hsp_mk _ _ _ _ ht0F_sp (by
      have := tapeAt_span_le (.pos :: .sep :: pre1x) rs1F.tail.tail
      have htl : rs1F.tail.tail.length ≤ rs1F.length - 2 := by
        cases rs1F with | nil => simp | cons _ r => cases r <;> simp
      simp at this; omega)
      hc2F_sp (by have := hc3F.span_le; omega)
  -- `finalCopyLen`: copy `encNat x.length` from Tape 2 onto Tape 1
  have h12 : (1 : Fin 6) ≠ 2 := by decide
  obtain ⟨rs1c, hrs1c, hle1c, hcopyL⟩ := sim6_copy_loop (P := P) 1 2 h12 .blank (.init .finalCopyLen)
    (mkTs t0F (tapeAt [] []) (tapeAt [] []) t3F) hCS
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; match v, hv with
      | 0, _ => exact ht0F_sp | 1, _ => exact absurd rfl hi1 | 2, _ => exact absurd rfl hi2
      | 3, _ => have := hc3F.span_le; exact le_trans this (by omega)
      | 4, _ | 5, _ => simp [mkTs, tapeAt, Tape.span]; omega)
    (fun s hs => by cases h : s 2 <;> first | exact absurd h hs | simp [ramToTMDelta, simInitDelta, h])
    (.pos :: .sep :: pre1x) rs1F.tail.tail [] (encNat x.length) rs2F (allBlank_tail (allBlank_tail hrs1F))
    (fun c hc => (encNat_valid_payload _ c hc).1)
    (by
      have htl : rs1F.tail.tail.length ≤ rs1F.length - 2 := by
        cases rs1F with | nil => simp | cons _ r => cases r <;> simp
      simp only [List.length_cons] at hlen1F ⊢; omega)
    (by simp; omega) (by simp; omega)
  simp only [hset1, hset2, List.append_nil] at hcopyL
  rw [← ht2F_eq] at hcopyL
  -- `.finalCopyLen` on `.blank` writes `.term` `.L` on Tape 1 into `.finalRew1`
  set pre1m := (encNat x.length).reverse ++ .pos :: .sep :: pre1x
  have hpre1m_ne : pre1m ≠ [] := by simp [pre1m]
  obtain ⟨mLast, mPre, hmrev⟩ := List.exists_cons_of_ne_nil hpre1m_ne
  have hmfull : encMem (initMem x) = (mPre.reverse ++ [mLast]) ++ [.term] := by
    have h1 : encMem (initMem x) = pre1m.reverse ++ [.term] := by
      rw [hmem_init_split]
      simp [pre1m, pre1x, encEntry, encInt, encNat, List.append_assoc]
    rw [h1, hmrev]; simp [List.append_assoc]
  have hmPre_len : mPre.length + 2 = (encMem (initMem x)).length := by
    have := congrArg List.length hmfull; simp at this; omega
  have hcap_rs1c : (encMem (initMem x)).length + rs1c.tail.length ≤ C := by
    cases rs1c <;> simp at hle1c ⊢ <;> omega
  have ht2_end_sp : (tapeAt (encNat x.length).reverse rs2F).span ≤ S := by
    have := tapeAt_span_le (encNat x.length).reverse rs2F; simp at this; omega
  have hsp_tm1 : ∀ i, (mkTs t0F (tapeAt pre1m rs1c) (tapeAt (encNat x.length).reverse rs2F) t3F i).span ≤ S :=
    hsp_mk _ _ _ _ ht0F_sp (by have := tapeAt_span_le pre1m rs1c; simp [pre1m] at this hle1c ⊢; omega)
      ht2_end_sp (by have := hc3F.span_le; omega)
  have hsp_tm2 : ∀ i, (mkTs t0F (tapeAt mPre (mLast :: .term :: rs1c.tail))
      (tapeAt (encNat x.length).reverse rs2F) t3F i).span ≤ S :=
    hsp_mk _ _ _ _ ht0F_sp (by
      have := tapeAt_span_le mPre (mLast :: .term :: rs1c.tail); simp at this hcap_rs1c ⊢; omega)
      ht2_end_sp (by have := hc3F.span_le; omega)
  have hst_tm : tmStep (ramToTM P)
      ⟨.init .finalCopyLen, mkTs t0F (tapeAt pre1m rs1c) (tapeAt (encNat x.length).reverse rs2F) t3F⟩ =
      some ⟨.init .finalRew1, mkTs t0F (tapeAt mPre (mLast :: .term :: rs1c.tail))
        (tapeAt (encNat x.length).reverse rs2F) t3F⟩ := by
    have hdel : ramToTMDelta P (.init .finalCopyLen)
        (fun j => (mkTs t0F (tapeAt pre1m rs1c) (tapeAt (encNat x.length).reverse rs2F) t3F j).head) =
        some (.init .finalRew1, act1 (fun j => (mkTs t0F (tapeAt pre1m rs1c)
          (tapeAt (encNat x.length).reverse rs2F) t3F j).head) 1 .term .L) := by
      simp [ramToTMDelta, simInitDelta, mkTs, tapeAt_head_blanks _ rs2F hrs2F]
    rw [tmStep_ramToTM hdel, apply_act1, hset1, hmk1, hmrev, tapeAt_step_L_cons]
  -- `finalRew1` rewinds Tape 1 to `HasPayloadCap (encMem (initMem x)) C`
  have hmLast_nm : mLast ≠ .mark := by
    have hm : mLast ∈ encMem (initMem x) := by rw [hmfull]; simp
    exact (encMem_valid_payload _ mLast hm).2
  have hmPre_nm : ∀ c ∈ mPre, c ≠ .mark := fun c hc => by
    have hm : c ∈ encMem (initMem x) := by
      rw [hmfull]; simp only [List.mem_append, List.mem_reverse]; left; left; exact hc
    exact (encMem_valid_payload _ c hm).2
  obtain ⟨ys1F, _, _, hy1F_ne, hrew1F⟩ := sim6_rew_loop 1 (.init .finalRew1) (.init .finalRew2)
    (mkTs t0F (tapeAt [] []) (tapeAt (encNat x.length).reverse rs2F) t3F)
    (fun i hi1 => by
      rcases i with ⟨v, hv⟩; match v, hv with
      | 0, _ => exact ht0F_sp | 1, _ => exact absurd rfl hi1 | 2, _ => exact ht2_end_sp
      | 3, _ => have := hc3F.span_le; exact le_trans this (by omega)
      | 4, _ | 5, _ => simp [mkTs, tapeAt, Tape.span]; omega)
    (fun s hs => by simp [ramToTMDelta, simInitDelta, hs])
    (fun s hs => by cases h : s 1 <;> first | exact absurd h hs | simp [ramToTMDelta, simInitDelta, h])
    mPre (mLast :: .term :: rs1c.tail) hmPre_nm (by simpa using hmLast_nm)
    (by simp at hcap_rs1c ⊢; omega)
  simp only [hset1] at hrew1F
  have hys1F_eq : ys1F = encMem (initMem x) ++ rs1c.tail := by
    rw [hy1F_ne (List.cons_ne_nil _ _), hmfull, List.append_assoc, List.append_assoc]; rfl
  have hcap1_final : HasPayloadCap (encMem (initMem x)) C (tapeAt [] ys1F) := by
    rw [hys1F_eq]; exact ⟨encMem_valid_payload _, rs1c.tail, allBlank_tail hrs1c, hcap_rs1c, rfl⟩
  -- `finalRew2` rewinds Tape 2, then `finalErase2 → finalRew2End` erases Tape 2 to `HasPayloadCap [] C`!
  obtain ⟨ys2F, _, hy2F_nil, hy2F_ne, hrew2F⟩ := sim6_rew_loop 2 (.init .finalRew2) (.init .finalErase2)
    (mkTs t0F (tapeAt [] ys1F) (tapeAt [] []) t3F)
    (fun i hi2 => by
      rcases i with ⟨v, hv⟩; match v, hv with
      | 0, _ => exact ht0F_sp | 1, _ => have := hcap1_final.span_le; exact le_trans this (by omega)
      | 2, _ => exact absurd rfl hi2 | 3, _ => have := hc3F.span_le; exact le_trans this (by omega)
      | 4, _ | 5, _ => simp [mkTs, tapeAt, Tape.span]; omega)
    (fun s hs => by simp [ramToTMDelta, simInitDelta, hs])
    (fun s hs => by cases h : s 2 <;> first | exact absurd h hs | simp [ramToTMDelta, simInitDelta, h])
    (encNat x.length).reverse rs2F
    (fun c hc => (encNat_valid_payload _ c (List.mem_reverse.mp hc)).2)
    (by cases rs2F with | nil => simp | cons r rs' => simp [hrs2F r (by simp)])
    (by cases rs2F <;> simp at hlen2F hlen_x_le ⊢ <;> omega)
  simp only [hset2] at hrew2F
  have hcap2_pre : HasPayloadCap (encNat x.length) C (tapeAt [] ys2F) := by
    cases rs2F with
    | nil => rw [hy2F_nil rfl, List.reverse_reverse]
             exact ⟨encNat_valid_payload _, [.blank], by simp, by simp; omega, rfl⟩
    | cons r rs' => rw [hy2F_ne (List.cons_ne_nil _ _), List.reverse_reverse]
                    exact ⟨encNat_valid_payload _, r :: rs', hrs2F, hlen2F, rfl⟩
  obtain ⟨t2Final, hcap2_final, herase2F⟩ := sim6_erase_rew 2
    (.init .finalErase2) (.init .finalRew2End) (.exec (clampPC P 0) 0)
    (mkTs t0F (tapeAt [] ys1F) (tapeAt [] ys2F) t3F) (encNat x.length) (by omega) (by omega) hCS
    hcap2_pre
    (fun i hi2 => by
      rcases i with ⟨v, hv⟩; match v, hv with
      | 0, _ => exact ht0F_sp | 1, _ => have := hcap1_final.span_le; exact le_trans this (by omega)
      | 2, _ => exact absurd rfl hi2 | 3, _ => have := hc3F.span_le; exact le_trans this (by omega)
      | 4, _ | 5, _ => simp [mkTs, tapeAt, Tape.span]; omega)
    (fun s hs => by simp [ramToTMDelta, simInitDelta, hs])
    (fun s hs => by cases h : s 2 <;> first | exact absurd h hs | simp [ramToTMDelta, simInitDelta, h])
    (fun s hs => by simp [ramToTMDelta, simInitDelta, hs])
    (fun s hs => by cases h : s 2 <;> first | exact absurd h hs | simp [ramToTMDelta, simInitDelta, h])
  rw [hset2] at herase2F
  have htot := (((((((hstart.trans hreach_loop).trans (sim6_step hsp_f0 hsp_f0 hst_f0)).trans
    (sim6_step hsp_f0 hsp_f1 hst_f1)).trans (sim6_step hsp_f1 hsp_f2 hst_f2)).trans hcopyL).trans
    (sim6_step hsp_tm1 hsp_tm2 hst_tm)).trans hrew1F).trans (hrew2F.trans herase2F)
  have haux_le : (encMem (initInputEntriesAux 10 x)).length ≤ (encMem (initMem x)).length := by
    rw [hmem_init_split, List.length_append]; omega
  have h9x_le : (encNat (9 + x.length)).length + 1 ≤ C := by
    cases hx : x with
    | nil => simp [henc9]; omega
    | cons b xs =>
      have hlen_x : (encNat (9 + (b :: xs).length)).length = (encNat (10 + xs.length)).length := by
        rw [show 9 + (b :: xs).length = 10 + xs.length by simp; omega]
      have hmem_last : (encNat (10 + xs.length)).length ≤ (encMem (initInputEntriesAux 10 (b :: xs))).length := by
        have hgen : ∀ (idx : ℕ) (l : List Bool), l ≠ [] →
            (encNat (idx + l.length - 1)).length ≤ (encMem (initInputEntriesAux idx l)).length := by
          intro idx l; induction l generalizing idx with
          | nil => intro h; exact absurd rfl h
          | cons a l' ihl =>
            intro _
            cases l' with
            | nil => simp [initInputEntriesAux, encMem, encEntry]
            | cons a2 l'' =>
              have hrec := ihl (idx + 1) (by simp)
              simp only [initInputEntriesAux, encMem, List.flatMap_cons, List.length_append, List.length_cons] at hrec ⊢
              have : idx + 1 + (l''.length + 1) - 1 = idx + (l''.length + 1 + 1) - 1 := by omega
              rw [← this]; omega
        have := hgen 10 (b :: xs) (by simp)
        simpa [Nat.add_sub_cancel] using this
      rw [hx] at haux_le hC_init; rw [hlen_x]; omega
  refine ⟨_, mkTs t0F (tapeAt [] ys1F) t2Final t3F, [], encNat (9 + x.length), [], [], ?_,
    ht0F_sp, hcap1_final, hcap2_final, by simp; omega, hc3F, h9x_le,
    ⟨(fun _ h => nomatch h), [], by simp, by simp, rfl⟩, by simp; omega,
    ⟨(fun _ h => nomatch h), [], by simp, by simp, rfl⟩, by simp; omega, htot⟩
  simp only [List.length_nil, List.length_reverse, Nat.add_zero] at hdLoop hmPre_len hlen_x_le ⊢; omega

/-! ## Section 4: Step-by-Step Bisimulation and Cook–Reckhow Theorem 1 (`RAM ≤ TM`) -/

/-- Simulation invariant between a RAM configuration `(mem, st)` and the 6 tapes `ts` of
`ramToTM P` at capacity `C` and space bound `S`. -/
structure RAMToTMInv (C S : ℕ) (mem : List (ℕ × ℤ)) (st : CRState)
    (ts : Fin 6 → Tape TapeSym) : Prop where
  -- Input tape 0 stays within space `S`.
  t0_span : (ts 0).span ≤ S
  -- Tape 1 holds the associative memory log `encMem mem`.
  t1_cap : HasPayloadCap (encMem mem) C (ts 1)
  -- Tape 1 payload fits strictly inside capacity `C`.
  t1_len : (encMem mem).length + 1 ≤ C
  -- Associative lookup agrees pointwise with `st.reg`.
  mem_eq : ∀ a, assocLookup mem a = st.reg a
  -- Tape 2 holds a valid bounded scratch payload.
  t2_cap : ∃ w2 : List TapeSym, HasPayloadCap w2 C (ts 2) ∧ w2.length + 1 ≤ C
  -- Tape 3 holds a valid bounded scratch payload.
  t3_cap : ∃ w3 : List TapeSym, HasPayloadCap w3 C (ts 3) ∧ w3.length + 1 ≤ C
  -- Tape 4 holds a valid bounded scratch payload.
  t4_cap : ∃ w4 : List TapeSym, HasPayloadCap w4 C (ts 4) ∧ w4.length + 1 ≤ C
  -- Tape 5 holds a valid bounded scratch payload.
  t5_cap : ∃ w5 : List TapeSym, HasPayloadCap w5 C (ts 5) ∧ w5.length + 1 ≤ C

/-- Helper: `HasPayloadCap` span bound specialized with `C + 4 ≤ S`. -/
private theorem cap_span_le_S {w : List TapeSym} {C S : ℕ} {t : Tape TapeSym}
    (hc : HasPayloadCap w C t) (hCS : C + 4 ≤ S) : t.span ≤ S :=
  le_trans hc.span_le (by omega)

/-- Helper: preserve `∀ i, (ts i).span ≤ S` across a single `setTape` update. -/
private theorem span_set1 {S : ℕ} {ts : Fin 6 → Tape TapeSym} {a : Fin 6} {ta : Tape TapeSym}
    (ha : ta.span ≤ S) (h : ∀ i, (ts i).span ≤ S) : ∀ i, (setTape ts a ta i).span ≤ S := fun i => by
  by_cases hi : i = a
  · subst hi; simpa [setTape] using ha
  · simpa [setTape_ne _ hi] using h i

/-- Every tape in a `RAMToTMInv` configuration has span at most `S` when `C + 4 ≤ S`. -/
theorem RAMToTMInv.span_le {C S : ℕ} {mem : List (ℕ × ℤ)} {st : CRState}
    {ts : Fin 6 → Tape TapeSym} (h : RAMToTMInv C S mem st ts) (hCS : C + 4 ≤ S) :
    ∀ i : Fin 6, (ts i).span ≤ S := by
  intro i
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h.t0_span
  | 1, _ => exact cap_span_le_S h.t1_cap hCS
  | 2, _ => obtain ⟨_, hc, _⟩ := h.t2_cap; exact cap_span_le_S hc hCS
  | 3, _ => obtain ⟨_, hc, _⟩ := h.t3_cap; exact cap_span_le_S hc hCS
  | 4, _ => obtain ⟨_, hc, _⟩ := h.t4_cap; exact cap_span_le_S hc hCS
  | 5, _ => obtain ⟨_, hc, _⟩ := h.t5_cap; exact cap_span_le_S hc hCS

/-- Helper: one stationary `.exec` dispatch step on `ramToTM P`. -/
private theorem sim6_exec_step {P : CRProgram} {S : ℕ} {pc : Fin (P.length + 1)} {k : Fin 8}
    {q' : SimState P} {ts : Fin 6 → Tape TapeSym}
    (hS : ∀ i, (ts i).span ≤ S)
    (hdel : ramToTMDelta P (.exec pc k) (fun j => (ts j).head) =
      some (q', stayAll6 (fun j => (ts j).head))) :
    TMReachesSpace (ramToTM P) S ⟨.exec pc k, ts⟩ 1 ⟨q', ts⟩ :=
  sim6_step hS hS (by rw [tmStep_ramToTM hdel, apply_stayAll6])

/-- Helper: `(encInt (assocLookup mem a)).length ≤ max 1 (encMem mem).length`. -/
private theorem encInt_assocLookup_length_le (mem : List (ℕ × ℤ)) (a : ℕ) :
    (encInt (assocLookup mem a)).length ≤ max 1 (encMem mem).length := by
  induction mem using List.reverseRecOn with
  | nil => simp [assocLookup, encInt_zero]
  | append_singleton m p ih =>
    rw [assocLookup_append_singleton, encMem_append, List.length_append]
    split_ifs
    · have : (encInt p.2).length ≤ (encMem [p]).length := by simp [encMem, encEntry]; omega
      omega
    · omega

/-- Helper: `(encNat z.toNat).length ≤ (encInt z).length`. -/
private theorem encNat_toNat_length_le (z : ℤ) :
    (encNat z.toNat).length ≤ (encInt z).length := by
  simp only [encNat_length, encInt_length, bitLen_eq]
  have hle : z.toNat ≤ z.natAbs := by omega
  have := Nat.size_le_size hle
  omega

/-- Helper: halt-output simulation from `.exec (clampPC P st.pc) 0` when `P[st.pc]?` is either
`none` (out-of-bounds implicit halt) or `some .halt`. Reaches `.accept` iff `ramOutput st = true`
and `.reject` iff `ramOutput st = false`, within `30 * C` steps and space `S`. -/
theorem ramToTM_halt_simulates {P : CRProgram} {C S : ℕ} {mem : List (ℕ × ℤ)} {st : CRState}
    {ts : Fin 6 → Tape TapeSym}
    (hC30 : 30 ≤ C) (hCP : P.constBound + 4 ≤ C) (hCS : C + 4 ≤ S)
    (hinv : RAMToTMInv C S mem st ts)
    (hhalt : P[st.pc]? = none ∨ P[st.pc]? = some .halt) :
    ∃ (steps : ℕ) (ts' : Fin 6 → Tape TapeSym),
      steps ≤ 30 * C ∧
      TMReachesSpace (ramToTM P) S
        ⟨.exec (clampPC P st.pc) 0, ts⟩ steps
        ⟨if ramOutput st = true then .accept else .reject, ts'⟩ := by
  set pc := clampPC P st.pc
  have hp_case : P[pc.val]? = none ∨ P[pc.val]? = some .halt := by
    rcases hhalt with hnone | hsome
    · left
      have hge : P.length ≤ st.pc := by
        by_contra hlt; push Not at hlt
        exact absurd hnone (by simp [List.getElem?_eq_getElem hlt])
      have hpc : pc.val = P.length := by simp [pc, clampPC, show ¬ st.pc < P.length by omega]
      rw [hpc]; exact List.getElem?_eq_none (le_refl _)
    · right
      have hlt : st.pc < P.length := by
        by_contra hge; push Not at hge
        have : P[st.pc]? = none := List.getElem?_eq_none hge
        rw [this] at hsome; cases hsome
      have hpc : pc.val = st.pc := by simp [pc, clampPC, hlt]
      rw [hpc]; exact hsome
  have hsp0 := hinv.span_le hCS
  obtain ⟨w2, hc2, hw2⟩ := hinv.t2_cap
  obtain ⟨w3, hc3, hw3⟩ := hinv.t3_cap
  -- Dispatch step 0 -> `litErase pc 1 false 2`
  have hd0 : TMReachesSpace (ramToTM P) S ⟨.exec pc 0, ts⟩ 1 ⟨.litErase pc 1 false 2, ts⟩ :=
    sim6_exec_step hsp0 (by rcases hp_case with h | h <;> simp [ramToTMDelta, h])
  obtain ⟨s1, t2a, hs1, hc2a, hr1⟩ := sim_lit (P := P) pc 1 false 2 ts w2 hCP hw2 hCS hc2
    (fun i _ => hsp0 i)
  have hlit_nil : (match P[pc.val]? with | none => [] | some ins => instrLit ins 2) = [] := by
    rcases hp_case with h | h <;> simp [h, instrLit]
  change s1 ≤ 2 * w2.length + 2 * (match P[pc.val]? with | none => [] | some ins => instrLit ins 2).length + 8 at hs1
  change HasPayloadCap (match P[pc.val]? with | none => [] | some ins => instrLit ins 2) C t2a at hc2a
  rw [hlit_nil] at hs1 hc2a
  have hsp1 : ∀ i, (setTape ts 2 t2a i).span ≤ S := fun i => by
    by_cases h : i = 2
    · subst h; simp only [setTape_same]; exact cap_span_le_S hc2a hCS
    · simp only [setTape_ne _ h]; exact hsp0 i
  -- Dispatch step 1 -> `lookup pc 2 false .eraseDst`
  have hd1 : TMReachesSpace (ramToTM P) S
      ⟨.exec pc 1, setTape ts 2 t2a⟩ 1 ⟨.lookup pc 2 false .eraseDst, setTape ts 2 t2a⟩ :=
    sim6_exec_step hsp1 (by rcases hp_case with h | h <;> simp [ramToTMDelta, h])
  obtain ⟨s2, t1b, t2b, t3b, hs2, hc1b, hc2b, hc3b, hr2⟩ := sim_lookup (P := P) pc 2 false
    (setTape ts 2 t2a) mem 0 w3 (by omega) hCS hinv.t1_len (by simp [encNat]; omega) hw3
    (by simpa [setTape] using hinv.t1_cap) (by simpa [encNat] using hc2a)
    (by simpa [setTape, valTape] using hc3) (fun i _ _ _ => hsp1 i)
  set ts2 := setTape (setTape (setTape (setTape ts 2 t2a) 1 t1b) 2 t2b) 3 t3b
  have hsp2 : ∀ i, (ts2 i).span ≤ S := fun i => by
    by_cases h3 : i = 3
    · subst h3; simp only [ts2, setTape_same]; exact cap_span_le_S hc3b hCS
    · by_cases h2 : i = 2
      · subst h2; simp only [ts2, setTape_ne _ h3, setTape_same]; exact cap_span_le_S hc2b hCS
      · by_cases h1 : i = 1
        · subst h1; simp only [ts2, setTape_ne _ h3, setTape_ne _ h2, setTape_same]
          exact cap_span_le_S hc1b hCS
        · simp only [ts2, setTape_ne _ h3, setTape_ne _ h2, setTape_ne _ h1]; exact hsp0 i
  -- Dispatch step 2 -> `chkZero1 pc true`
  have hd2 : TMReachesSpace (ramToTM P) S ⟨.exec pc 2, ts2⟩ 1 ⟨.chkZero1 pc true, ts2⟩ :=
    sim6_exec_step hsp2 (by rcases hp_case with h | h <;> simp [ramToTMDelta, h])
  have hreg0_len : (encInt (st.reg 0)).length + 1 ≤ C := by
    rw [← hinv.mem_eq 0]; have := encInt_assocLookup_length_le mem 0; have := hinv.t1_len; omega
  have hc3_reg0 : HasPayloadCap (encInt (st.reg 0)) C (ts2 3) := by
    simp only [ts2, setTape_same]; rw [← hinv.mem_eq 0]; exact hc3b
  obtain ⟨t3c, _, hr3⟩ := sim_chkZero (P := P) pc true ts2 (st.reg 0) hreg0_len hCS hc3_reg0
    (fun i _ => hsp2 i)
  have hst_eq : (if st.reg 0 = 0 then SimState.reject (P := P) else SimState.accept) =
      (if ramOutput st = true then SimState.accept else SimState.reject) := by
    unfold ramOutput; by_cases h0 : st.reg 0 = 0 <;> simp [h0]
  simp only [↓reduceIte, hst_eq] at hr3
  have htot := (((hd0.trans hr1).trans hd1).trans hr2).trans (hd2.trans hr3)
  refine ⟨_, setTape ts2 3 t3c, ?_, htot⟩
  have := hinv.t1_len
  simp only [List.length_nil] at hs1; omega

/-- Helper: construct updated `RAMToTMInv` after a non-writing or writing instruction step. -/
private theorem mk_inv {C S : ℕ} {mem' : List (ℕ × ℤ)} {st' : CRState}
    {ts' : Fin 6 → Tape TapeSym} {w2 w3 w4 w5 : List TapeSym}
    (h0 : (ts' 0).span ≤ S)
    (h1 : HasPayloadCap (encMem mem') C (ts' 1)) (h1l : (encMem mem').length + 1 ≤ C)
    (hmeq : ∀ a, assocLookup mem' a = st'.reg a)
    (h2 : HasPayloadCap w2 C (ts' 2)) (h2l : w2.length + 1 ≤ C)
    (h3 : HasPayloadCap w3 C (ts' 3)) (h3l : w3.length + 1 ≤ C)
    (h4 : HasPayloadCap w4 C (ts' 4)) (h4l : w4.length + 1 ≤ C)
    (h5 : HasPayloadCap w5 C (ts' 5)) (h5l : w5.length + 1 ≤ C) :
    RAMToTMInv C S mem' st' ts' :=
  ⟨h0, h1, h1l, hmeq, ⟨w2, h2, h2l⟩, ⟨w3, h3, h3l⟩, ⟨w4, h4, h4l⟩, ⟨w5, h5, h5l⟩⟩

/-- **Single-Step RAM-to-TM Bisimulation (`ramToTM_step_simulates`):**
For any non-halted state `st` executing a non-`halt`, non-`mul` instruction `P[st.pc]? = some ins`
of an `ADD`/`SUB`-only program `P`, `ramToTM P` advances from `.exec (clampPC P st.pc) 0` to
`.exec (clampPC P (ramStep P st).pc) 0` in at most `80 * C` multi-tape steps and space `S`,
updating the associative log `mem` by `stepWrite P st` and preserving `RAMToTMInv`. -/
theorem ramToTM_step_simulates {P : CRProgram} {C S : ℕ} {mem : List (ℕ × ℤ)} {st : CRState}
    {ts : Fin 6 → Tape TapeSym} {ins : CRInstr}
    (hadd : P.isAddSubOnly) (hnh : st.halted = false) (hp : P[st.pc]? = some ins)
    (hnot_halt : ins ≠ .halt)
    (hC30 : 30 ≤ C) (hCP : P.constBound + 4 ≤ C) (hCS : C + 4 ≤ S)
    (hinv : RAMToTMInv C S mem st ts)
    (hC_next : match stepWrite P st with
      | none => True
      | some kv => (encMem mem).length + (encEntry kv.1 kv.2).length + 1 ≤ C)
    (hC_cost : instrLogCost ins st + 4 ≤ C) :
    let mem' := match stepWrite P st with | none => mem | some kv => mem ++ [kv]
    ∃ (steps : ℕ) (ts' : Fin 6 → Tape TapeSym),
      steps ≤ 80 * C ∧
      RAMToTMInv C S mem' (ramStep P st) ts' ∧
      TMReachesSpace (ramToTM P) S
        ⟨.exec (clampPC P st.pc) 0, ts⟩ steps
        ⟨.exec (clampPC P (ramStep P st).pc) 0, ts'⟩ := by
  have hlt : st.pc < P.length := by
    by_contra hge; push Not at hge
    have : P[st.pc]? = none := List.getElem?_eq_none hge
    rw [this] at hp; cases hp
  set pc := clampPC P st.pc
  have hpc_val : pc.val = st.pc := by simp [pc, clampPC, hlt]
  have hpc_get : P[pc.val]? = some ins := by rw [hpc_val]; exact hp
  have hins_add : ins.isAddSubOnly = true := hadd ins (List.mem_of_getElem? hp)
  have hsp0 := hinv.span_le hCS
  obtain ⟨w2, hc2, hw2⟩ := hinv.t2_cap
  obtain ⟨w3, hc3, hw3⟩ := hinv.t3_cap
  obtain ⟨w4, hc4, hw4⟩ := hinv.t4_cap
  obtain ⟨w5, hc5, hw5⟩ := hinv.t5_cap
  have hmem_next_eq : ∀ a, assocLookup
      (match stepWrite P st with | none => mem | some kv => mem ++ [kv]) a =
      (ramStep P st).reg a :=
    assocLookup_stepWrite P st mem hinv.mem_eq
  have hcb_ins : ins.constBound ≤ P.constBound := P.constBound_le (List.mem_of_getElem? hp)
  have h1l := hinv.t1_len
  have hload_store : ∀ (dst src : ℕ),
      (ins = .load dst src ∨ ins = .store dst src) →
      let mem' := match stepWrite P st with | none => mem | some kv => mem ++ [kv]
      ∃ (steps : ℕ) (ts' : Fin 6 → Tape TapeSym),
        steps ≤ 80 * C ∧ RAMToTMInv C S mem' (ramStep P st) ts' ∧
        TMReachesSpace (ramToTM P) S ⟨.exec pc 0, ts⟩ steps ⟨.exec (clampPC P (ramStep P st).pc) 0, ts'⟩ := by
    intro dst src hls
    have hsw : stepWrite P st = some (dst, st.reg src) := by
      rcases hls with rfl | rfl <;> simp [stepWrite, hnh, hp, instrWrite]
    have hrs : ramStep P st = ⟨st.pc + 1, regUpdate st.reg dst (st.reg src), false⟩ := by
      rcases hls with rfl | rfl <;> simp [ramStep, hnh, hp, execInstr]
    have hC_n : (encMem mem).length + (encEntry dst (st.reg src)).length + 1 ≤ C := by
      rw [hsw] at hC_next; exact hC_next
    have hdst_l : (encNat dst).length + 1 ≤ C := by
      rcases hls with rfl | rfl <;> (simp [encNat_length, CRInstr.constBound, bitLen_eq] at hcb_ins ⊢; omega)
    have hsrc_l : (encNat src).length + 1 ≤ C := by
      rcases hls with rfl | rfl <;> (simp [encNat_length, CRInstr.constBound, bitLen_eq] at hcb_ins ⊢; omega)
    have hval_l : (encInt (st.reg src)).length + 1 ≤ C := by
      rcases hls with rfl | rfl <;> (simp [encInt_length, instrLogCost] at hC_cost ⊢; omega)
    have hlit1 : instrLit ins 1 = encNat src := by rcases hls with rfl | rfl <;> rfl
    have hlit0 : instrLit ins 0 = encNat dst := by rcases hls with rfl | rfl <;> rfl
    have hd0 := sim6_exec_step hsp0 (by rcases hls with rfl | rfl <;> simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 0) (fun j => (ts j).head) = some (.litErase pc 1 false 1, stayAll6 _))
    obtain ⟨s1, t2a, hs1, hc2a, hr1⟩ := sim_lit (P := P) pc 1 false 1 ts w2 hCP hw2 hCS hc2 (fun i _ => hsp0 i)
    simp only [hpc_get, hlit1] at hs1 hc2a
    set ts1 := setTape ts 2 t2a
    have hsp1 : ∀ i, (ts1 i).span ≤ S := span_set1 (cap_span_le_S hc2a hCS) hsp0
    have hd1 := sim6_exec_step hsp1 (by rcases hls with rfl | rfl <;> simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 1) (fun j => (ts1 j).head) = some (.lookup pc 2 false .eraseDst, stayAll6 _))
    obtain ⟨s2, t1b, t2b, t3b, hs2, hc1b, hc2b, hc3b, hr2⟩ := sim_lookup (P := P) pc 2 false ts1 mem src w3
      (by omega) hCS h1l hsrc_l hw3 (by simpa [ts1, setTape] using hinv.t1_cap)
      (by simpa [ts1] using hc2a) (by simpa [ts1, setTape, valTape] using hc3) (fun i _ _ _ => hsp1 i)
    rw [hinv.mem_eq src] at hc3b
    set ts2 := setTape (setTape (setTape ts1 1 t1b) 2 t2b) 3 t3b
    have hsp2 : ∀ i, (ts2 i).span ≤ S :=
      span_set1 (cap_span_le_S hc3b hCS) (span_set1 (cap_span_le_S hc2b hCS) (span_set1 (cap_span_le_S hc1b hCS) hsp1))
    have hd2 := sim6_exec_step hsp2 (by rcases hls with rfl | rfl <;> simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 2) (fun j => (ts2 j).head) = some (.litErase pc 3 false 0, stayAll6 _))
    obtain ⟨s3, t2c, hs3, hc2c, hr3⟩ := sim_lit (P := P) pc 3 false 0 ts2 (encNat src) hCP hsrc_l hCS
      (by simpa [ts2, setTape, litTape] using hc2b) (fun i _ => hsp2 i)
    simp only [hpc_get, hlit0] at hs3 hc2c
    set ts3 := setTape ts2 2 t2c
    have hsp3 : ∀ i, (ts3 i).span ≤ S := span_set1 (cap_span_le_S hc2c hCS) hsp2
    have hd3 := sim6_exec_step hsp3 (by rcases hls with rfl | rfl <;> simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 3) (fun j => (ts3 j).head) = some (.append pc 4 false .seekEnd, stayAll6 _))
    obtain ⟨s4, t1d, t2d, t3d, hs4, hc1d, hc2d, hc3d, hr4⟩ := sim_append (P := P) pc 4 false ts3 mem dst (st.reg src)
      hC_n hCS (by simpa [ts3, ts2, setTape] using hc1b) (by simpa [ts3] using hc2c)
      (by simpa [ts3, ts2, setTape, appSrcTape] using hc3b) (fun i _ _ _ => hsp3 i)
    set ts4 := setTape (setTape (setTape ts3 1 t1d) 2 t2d) 3 t3d
    have hsp4 : ∀ i, (ts4 i).span ≤ S :=
      span_set1 (cap_span_le_S hc3d hCS) (span_set1 (cap_span_le_S hc2d hCS) (span_set1 (cap_span_le_S hc1d hCS) hsp3))
    have hd4 := sim6_exec_step hsp4 (by rcases hls with rfl | rfl <;> simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 4) (fun j => (ts4 j).head) = some (.exec (clampPC P (pc.val + 1)) 0, stayAll6 _))
    have hlen_new : (encMem (mem ++ [(dst, st.reg src)])).length + 1 ≤ C := by
      rw [encMem_append, List.length_append]; simpa [encMem] using hC_n
    have htot := (((((((hd0.trans hr1).trans hd1).trans hr2).trans hd2).trans hr3).trans hd3).trans hr4).trans
      (by simpa [hrs, hpc_val, appSrcTape] using hd4)
    refine ⟨_, ts4, ?_, ?_, by rw [hrs]; exact htot⟩
    · omega
    · simp only [hsw]
      exact mk_inv (by simpa [ts4, ts3, ts2, ts1, setTape] using hinv.t0_span)
        (by simpa [ts4, setTape] using hc1d) hlen_new (by simpa [hsw] using hmem_next_eq)
        (by simpa [ts4, setTape] using hc2d) hdst_l (by simpa [ts4] using hc3d) hval_l
        (by simpa [ts4, ts3, ts2, ts1, setTape] using hc4) hw4 (by simpa [ts4, ts3, ts2, ts1, setTape] using hc5) hw5
  have harith_op : ∀ (isSub : Bool) (dst lhs rhs : ℕ),
      ins = (if isSub then .sub dst lhs rhs else .add dst lhs rhs) →
      let mem' := match stepWrite P st with | none => mem | some kv => mem ++ [kv]
      ∃ (steps : ℕ) (ts' : Fin 6 → Tape TapeSym),
        steps ≤ 80 * C ∧ RAMToTMInv C S mem' (ramStep P st) ts' ∧
        TMReachesSpace (ramToTM P) S ⟨.exec pc 0, ts⟩ steps ⟨.exec (clampPC P (ramStep P st).pc) 0, ts'⟩ := by
    intro isSub dst lhs rhs hins_eq
    set res := if isSub then st.reg lhs - st.reg rhs else st.reg lhs + st.reg rhs
    have hsw : stepWrite P st = some (dst, res) := by
      subst hins_eq; cases isSub <;> simp [stepWrite, hnh, hp, instrWrite, res]
    have hrs : ramStep P st = ⟨st.pc + 1, regUpdate st.reg dst res, false⟩ := by
      subst hins_eq; cases isSub <;> simp [ramStep, hnh, hp, execInstr, res]
    have hC_n : (encMem mem).length + (encEntry dst res).length + 1 ≤ C := by
      rw [hsw] at hC_next; exact hC_next
    have hdst_l : (encNat dst).length + 1 ≤ C := by
      subst hins_eq; cases isSub <;> (simp [encNat_length, CRInstr.constBound, bitLen_eq] at hcb_ins ⊢; omega)
    have hlhs_l : (encNat lhs).length + 1 ≤ C := by
      subst hins_eq; cases isSub <;> (simp [encNat_length, CRInstr.constBound, bitLen_eq] at hcb_ins ⊢; omega)
    have hrhs_l : (encNat rhs).length + 1 ≤ C := by
      subst hins_eq; cases isSub <;> (simp [encNat_length, CRInstr.constBound, bitLen_eq] at hcb_ins ⊢; omega)
    have hab_l : (encInt (st.reg lhs)).length + (encInt (st.reg rhs)).length + 4 ≤ C := by
      subst hins_eq; cases isSub <;> (simp [encInt_length, instrLogCost] at hC_cost ⊢; omega)
    have hres_l : (encInt res).length + 1 ≤ C := by
      have := encInt_add_sub_length_le isSub (st.reg lhs) (st.reg rhs); dsimp only [res]; omega
    have hlit0 : instrLit ins 0 = encNat dst := by subst hins_eq; cases isSub <;> rfl
    have hlit1 : instrLit ins 1 = encNat lhs := by subst hins_eq; cases isSub <;> rfl
    have hlit2 : instrLit ins 2 = encNat rhs := by subst hins_eq; cases isSub <;> rfl
    have hd0 := sim6_exec_step hsp0 (by subst hins_eq; cases isSub <;> simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 0) (fun j => (ts j).head) = some (.litErase pc 1 false 1, stayAll6 _))
    obtain ⟨s1, t2a, hs1, hc2a, hr1⟩ := sim_lit (P := P) pc 1 false 1 ts w2 hCP hw2 hCS hc2 (fun i _ => hsp0 i)
    simp only [hpc_get, hlit1] at hs1 hc2a
    set ts1 := setTape ts 2 t2a
    have hsp1 : ∀ i, (ts1 i).span ≤ S := span_set1 (cap_span_le_S hc2a hCS) hsp0
    have hd1 := sim6_exec_step hsp1 (by subst hins_eq; cases isSub <;> simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 1) (fun j => (ts1 j).head) = some (.lookup pc 2 false .eraseDst, stayAll6 _))
    obtain ⟨s2, t1b, t2b, t3b, hs2, hc1b, hc2b, hc3b, hr2⟩ := sim_lookup (P := P) pc 2 false ts1 mem lhs w3
      (by omega) hCS h1l hlhs_l hw3 (by simpa [ts1, setTape] using hinv.t1_cap)
      (by simpa [ts1] using hc2a) (by simpa [ts1, setTape, valTape] using hc3) (fun i _ _ _ => hsp1 i)
    rw [hinv.mem_eq lhs] at hc3b
    set ts2 := setTape (setTape (setTape ts1 1 t1b) 2 t2b) 3 t3b
    have hsp2 : ∀ i, (ts2 i).span ≤ S :=
      span_set1 (cap_span_le_S hc3b hCS) (span_set1 (cap_span_le_S hc2b hCS) (span_set1 (cap_span_le_S hc1b hCS) hsp1))
    have hd2 := sim6_exec_step hsp2 (by subst hins_eq; cases isSub <;> simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 2) (fun j => (ts2 j).head) = some (.litErase pc 3 false 2, stayAll6 _))
    obtain ⟨s3, t2c, hs3, hc2c, hr3⟩ := sim_lit (P := P) pc 3 false 2 ts2 (encNat lhs) hCP hlhs_l hCS
      (by simpa [ts2, setTape, litTape] using hc2b) (fun i _ => hsp2 i)
    simp only [hpc_get, hlit2] at hs3 hc2c
    set ts3 := setTape ts2 2 t2c
    have hsp3 : ∀ i, (ts3 i).span ≤ S := span_set1 (cap_span_le_S hc2c hCS) hsp2
    have hd3 := sim6_exec_step hsp3 (by subst hins_eq; cases isSub <;> simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 3) (fun j => (ts3 j).head) = some (.lookup pc 4 true .eraseDst, stayAll6 _))
    obtain ⟨s4, t1d, t2d, t4d, hs4, hc1d, hc2d, hc4d, hr4⟩ := sim_lookup (P := P) pc 4 true ts3 mem rhs w4
      (by omega) hCS h1l hrhs_l hw4 (by simpa [ts3, ts2, setTape] using hc1b) (by simpa [ts3] using hc2c)
      (by simpa [ts3, ts2, ts1, setTape, valTape] using hc4) (fun i _ _ _ => hsp3 i)
    rw [hinv.mem_eq rhs] at hc4d
    set ts4 := setTape (setTape (setTape ts3 1 t1d) 2 t2d) 4 t4d
    have hsp4 : ∀ i, (ts4 i).span ≤ S :=
      span_set1 (cap_span_le_S hc4d hCS) (span_set1 (cap_span_le_S hc2d hCS) (span_set1 (cap_span_le_S hc1d hCS) hsp3))
    have hd4 := sim6_exec_step hsp4 (by subst hins_eq; cases isSub <;> simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 4) (fun j => (ts4 j).head) = some (.arith pc 5 isSub .erase5, stayAll6 _))
    obtain ⟨s5, t3e, t4e, t5e, hs5, hc3e, hc4e, hc5e, hr5⟩ := sim_arith (P := P) pc 5 isSub ts4
      (st.reg lhs) (st.reg rhs) w5 hab_l hw5 hCS (by simpa [ts4, ts3, ts2, setTape] using hc3b)
      (by simpa [ts4] using hc4d) (by simpa [ts4, ts3, ts2, ts1, setTape] using hc5) (fun i _ _ _ => hsp4 i)
    set ts5 := setTape (setTape (setTape ts4 3 t3e) 4 t4e) 5 t5e
    have hsp5 : ∀ i, (ts5 i).span ≤ S :=
      span_set1 (cap_span_le_S hc5e hCS) (span_set1 (cap_span_le_S hc4e hCS) (span_set1 (cap_span_le_S hc3e hCS) hsp4))
    have hd5 := sim6_exec_step hsp5 (by subst hins_eq; cases isSub <;> simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 5) (fun j => (ts5 j).head) = some (.litErase pc 6 false 0, stayAll6 _))
    obtain ⟨s6, t2f, hs6, hc2f, hr6⟩ := sim_lit (P := P) pc 6 false 0 ts5 (encNat rhs) hCP hrhs_l hCS
      (by simpa [ts5, ts4, setTape, litTape] using hc2d) (fun i _ => hsp5 i)
    simp only [hpc_get, hlit0] at hs6 hc2f
    set ts6 := setTape ts5 2 t2f
    have hsp6 : ∀ i, (ts6 i).span ≤ S := span_set1 (cap_span_le_S hc2f hCS) hsp5
    have hd6 := sim6_exec_step hsp6 (by subst hins_eq; cases isSub <;> simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 6) (fun j => (ts6 j).head) = some (.append pc 7 true .seekEnd, stayAll6 _))
    obtain ⟨s7, t1g, t2g, t5g, hs7, hc1g, hc2g, hc5g, hr7⟩ := sim_append (P := P) pc 7 true ts6 mem dst res
      hC_n hCS (by simpa [ts6, ts5, ts4, setTape] using hc1d) (by simpa [ts6] using hc2f)
      (by simpa [ts6, ts5, setTape, appSrcTape] using hc5e) (fun i _ _ _ => hsp6 i)
    set ts7 := setTape (setTape (setTape ts6 1 t1g) 2 t2g) 5 t5g
    have hsp7 : ∀ i, (ts7 i).span ≤ S :=
      span_set1 (cap_span_le_S hc5g hCS) (span_set1 (cap_span_le_S hc2g hCS) (span_set1 (cap_span_le_S hc1g hCS) hsp6))
    have hd7 := sim6_exec_step hsp7 (by subst hins_eq; cases isSub <;> simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 7) (fun j => (ts7 j).head) = some (.exec (clampPC P (pc.val + 1)) 0, stayAll6 _))
    have hlen_new : (encMem (mem ++ [(dst, res)])).length + 1 ≤ C := by
      rw [encMem_append, List.length_append]; simpa [encMem] using hC_n
    have htot := (((((((((((((hd0.trans hr1).trans hd1).trans hr2).trans hd2).trans hr3).trans hd3).trans hr4).trans
      hd4).trans hr5).trans hd5).trans hr6).trans hd6).trans hr7).trans (by simpa [hrs, hpc_val, appSrcTape] using hd7)
    refine ⟨_, ts7, ?_, ?_, by rw [hrs]; exact htot⟩
    · omega
    · simp only [hsw]
      exact mk_inv (by simpa [ts7, ts6, ts5, ts4, ts3, ts2, ts1, setTape] using hinv.t0_span)
        (by simpa [ts7, setTape] using hc1g) hlen_new (by simpa [hsw] using hmem_next_eq)
        (by simpa [ts7, setTape] using hc2g) hdst_l (by simpa [ts7, ts6, ts5, setTape] using hc3e) (by omega)
        (by simpa [ts7, ts6, ts5, setTape] using hc4e) (by omega) (by simpa [ts7] using hc5g) hres_l
  cases ins with
  | mul _ _ _ => simp [CRInstr.isAddSubOnly] at hins_add
  | halt => exact absurd rfl hnot_halt
  | jmp target =>
    have hsw : stepWrite P st = none := by simp [stepWrite, hnh, hp, instrWrite]
    have hrs : ramStep P st = ⟨target, st.reg, false⟩ := by simp [ramStep, hnh, hp, execInstr]
    have hd0 : TMReachesSpace (ramToTM P) S ⟨.exec pc 0, ts⟩ 1 ⟨.exec (clampPC P target) 0, ts⟩ :=
      sim6_exec_step hsp0 (by simp [ramToTMDelta, hpc_get])
    refine ⟨1, ts, by omega, ?_, ?_⟩
    · simp only [hsw, hrs]; exact mk_inv hinv.t0_span hinv.t1_cap h1l hinv.mem_eq hc2 hw2 hc3 hw3 hc4 hw4 hc5 hw5
    · simpa [hrs] using hd0
  | jz cond target =>
    have hsw : stepWrite P st = none := by simp [stepWrite, hnh, hp, instrWrite]
    have hrs : ramStep P st = ⟨if st.reg cond = 0 then target else st.pc + 1, st.reg, false⟩ := by
      simp [ramStep, hnh, hp, execInstr]
    have hd0 := sim6_exec_step hsp0 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 0) (fun j => (ts j).head) = some (.litErase pc 1 false 0, stayAll6 _))
    obtain ⟨s1, t2a, hs1, hc2a, hr1⟩ := sim_lit (P := P) pc 1 false 0 ts w2 hCP hw2 hCS hc2 (fun i _ => hsp0 i)
    simp only [hpc_get, instrLit, Fin.val_zero] at hs1 hc2a
    have hcond_len : (encNat cond).length + 1 ≤ C := by
      simp [encNat_length, CRInstr.constBound, bitLen_eq] at hcb_ins ⊢; omega
    set ts1 := setTape ts 2 t2a
    have hsp1 : ∀ i, (ts1 i).span ≤ S := span_set1 (cap_span_le_S hc2a hCS) hsp0
    have hd1 := sim6_exec_step hsp1 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 1) (fun j => (ts1 j).head) = some (.lookup pc 2 false .eraseDst, stayAll6 _))
    obtain ⟨s2, t1b, t2b, t3b, hs2, hc1b, hc2b, hc3b, hr2⟩ := sim_lookup (P := P) pc 2 false ts1 mem cond w3
      (by omega) hCS h1l hcond_len hw3 (by simpa [ts1, setTape] using hinv.t1_cap)
      (by simpa [ts1] using hc2a) (by simpa [ts1, setTape, valTape] using hc3) (fun i _ _ _ => hsp1 i)
    set ts2 := setTape (setTape (setTape ts1 1 t1b) 2 t2b) 3 t3b
    have hsp2 : ∀ i, (ts2 i).span ≤ S :=
      span_set1 (cap_span_le_S hc3b hCS) (span_set1 (cap_span_le_S hc2b hCS) (span_set1 (cap_span_le_S hc1b hCS) hsp1))
    have hd2 := sim6_exec_step hsp2 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 2) (fun j => (ts2 j).head) = some (.chkZero1 pc false, stayAll6 _))
    have hval_len : (encInt (st.reg cond)).length + 1 ≤ C := by
      simp [encInt_length, instrLogCost] at hC_cost ⊢; omega
    have hc3_v : HasPayloadCap (encInt (st.reg cond)) C (ts2 3) := by
      simp only [ts2, setTape_same]; rw [← hinv.mem_eq cond]; exact hc3b
    obtain ⟨t3c, hc3c, hr3⟩ := sim_chkZero (P := P) pc false ts2 (st.reg cond) hval_len hCS hc3_v
      (fun i _ => hsp2 i)
    simp only [Bool.false_eq_true, ↓reduceIte, hpc_val, hp] at hr3
    have hnext_pc : (if st.reg cond = 0 then clampPC P target else clampPC P (st.pc + 1)) =
        clampPC P (ramStep P st).pc := by rw [hrs]; by_cases h0 : st.reg cond = 0 <;> simp [h0]
    rw [hnext_pc] at hr3
    have htot := (((hd0.trans hr1).trans hd1).trans hr2).trans (hd2.trans hr3)
    refine ⟨_, setTape ts2 3 t3c, ?_, ?_, htot⟩
    · omega
    · simp only [hsw]
      exact mk_inv (by simpa [ts2, ts1, setTape] using hinv.t0_span)
        (by simpa [ts2, ts1, setTape] using hc1b) h1l (by simpa [hsw] using hmem_next_eq)
        (by simpa [ts2, setTape] using hc2b) hcond_len (by simpa [setTape] using hc3c) hval_len
        (by simpa [ts2, ts1, setTape] using hc4) hw4 (by simpa [ts2, ts1, setTape] using hc5) hw5
  | loadImm dst val =>
    have hsw : stepWrite P st = some (dst, val) := by simp [stepWrite, hnh, hp, instrWrite]
    have hrs : ramStep P st = ⟨st.pc + 1, regUpdate st.reg dst val, false⟩ := by
      simp [ramStep, hnh, hp, execInstr]
    simp only [hsw] at hC_next
    have hdst_l : (encNat dst).length + 1 ≤ C := by
      simp [encNat_length, CRInstr.constBound, bitLen_eq] at hcb_ins ⊢; omega
    have hval_l : (encInt val).length + 1 ≤ C := by simp [encInt_length, CRInstr.constBound] at hcb_ins ⊢; omega
    have hd0 := sim6_exec_step hsp0 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 0) (fun j => (ts j).head) = some (.litErase pc 1 false 0, stayAll6 _))
    obtain ⟨s1, t2a, hs1, hc2a, hr1⟩ := sim_lit (P := P) pc 1 false 0 ts w2 hCP hw2 hCS hc2 (fun i _ => hsp0 i)
    simp only [hpc_get, instrLit, Fin.val_zero] at hs1 hc2a
    set ts1 := setTape ts 2 t2a
    have hsp1 : ∀ i, (ts1 i).span ≤ S := span_set1 (cap_span_le_S hc2a hCS) hsp0
    have hd1 := sim6_exec_step hsp1 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 1) (fun j => (ts1 j).head) = some (.litErase pc 2 true 1, stayAll6 _))
    obtain ⟨s2, t3a, hs2, hc3a, hr2⟩ := sim_lit (P := P) pc 2 true 1 ts1 w3 hCP hw3 hCS
      (by simpa [ts1, setTape, litTape] using hc3) (fun i _ => hsp1 i)
    simp only [hpc_get, instrLit, Fin.val_one] at hs2 hc3a
    set ts2 := setTape ts1 3 t3a
    have hsp2 : ∀ i, (ts2 i).span ≤ S := span_set1 (cap_span_le_S hc3a hCS) hsp1
    have hd2 := sim6_exec_step hsp2 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 2) (fun j => (ts2 j).head) = some (.append pc 3 false .seekEnd, stayAll6 _))
    obtain ⟨s3, t1b, t2b, t3b, hs3, hc1b, hc2b, hc3b, hr3⟩ := sim_append (P := P) pc 3 false ts2 mem dst val
      hC_next hCS (by simpa [ts2, ts1, setTape] using hinv.t1_cap) (by simpa [ts2, ts1, setTape] using hc2a)
      (by simpa [ts2, appSrcTape] using hc3a) (fun i _ _ _ => hsp2 i)
    set ts3 := setTape (setTape (setTape ts2 1 t1b) 2 t2b) 3 t3b
    have hsp3 : ∀ i, (ts3 i).span ≤ S :=
      span_set1 (cap_span_le_S hc3b hCS) (span_set1 (cap_span_le_S hc2b hCS) (span_set1 (cap_span_le_S hc1b hCS) hsp2))
    have hd3 := sim6_exec_step hsp3 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 3) (fun j => (ts3 j).head) = some (.exec (clampPC P (pc.val + 1)) 0, stayAll6 _))
    have hlen_new : (encMem (mem ++ [(dst, val)])).length + 1 ≤ C := by
      rw [encMem_append, List.length_append]; simpa [encMem] using hC_next
    have htot := (((((hd0.trans hr1).trans hd1).trans hr2).trans hd2).trans hr3).trans
      (by simpa [hrs, hpc_val, appSrcTape] using hd3)
    refine ⟨_, ts3, ?_, ?_, by rw [hrs]; exact htot⟩
    · omega
    · simp only [hsw]
      exact mk_inv (by simpa [ts3, ts2, ts1, setTape] using hinv.t0_span)
        (by simpa [ts3, setTape] using hc1b) hlen_new (by simpa [hsw] using hmem_next_eq)
        (by simpa [ts3, setTape] using hc2b) hdst_l (by simpa [ts3] using hc3b) hval_l
        (by simpa [ts3, ts2, ts1, setTape] using hc4) hw4 (by simpa [ts3, ts2, ts1, setTape] using hc5) hw5
  | load dst src => exact hload_store dst src (Or.inl rfl)
  | store dst src => exact hload_store dst src (Or.inr rfl)
  | loadInd dst addrReg =>
    set ptr := (st.reg addrReg).toNat
    have hsw : stepWrite P st = some (dst, st.reg ptr) := by simp [stepWrite, hnh, hp, instrWrite, ptr]
    have hrs : ramStep P st = ⟨st.pc + 1, regUpdate st.reg dst (st.reg ptr), false⟩ := by
      simp [ramStep, hnh, hp, execInstr, ptr]
    simp only [hsw] at hC_next
    have hdst_l : (encNat dst).length + 1 ≤ C := by
      simp [encNat_length, CRInstr.constBound, bitLen_eq] at hcb_ins ⊢; omega
    have hadr_l : (encNat addrReg).length + 1 ≤ C := by
      simp [encNat_length, CRInstr.constBound, bitLen_eq] at hcb_ins ⊢; omega
    have hptrV_l : (encInt (st.reg addrReg)).length + 1 ≤ C := by simp [encInt_length, instrLogCost] at hC_cost ⊢; omega
    have hptr_l : (encNat ptr).length + 1 ≤ C := by
      have := encNat_toNat_length_le (st.reg addrReg); dsimp only [ptr]; omega
    have hval_l : (encInt (st.reg ptr)).length + 1 ≤ C := by simp [encInt_length, instrLogCost, ptr] at hC_cost ⊢; omega
    have hd0 := sim6_exec_step hsp0 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 0) (fun j => (ts j).head) = some (.litErase pc 1 false 1, stayAll6 _))
    obtain ⟨s1, t2a, hs1, hc2a, hr1⟩ := sim_lit (P := P) pc 1 false 1 ts w2 hCP hw2 hCS hc2 (fun i _ => hsp0 i)
    simp only [hpc_get, instrLit, Fin.val_one] at hs1 hc2a
    set ts1 := setTape ts 2 t2a
    have hsp1 : ∀ i, (ts1 i).span ≤ S := span_set1 (cap_span_le_S hc2a hCS) hsp0
    have hd1 := sim6_exec_step hsp1 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 1) (fun j => (ts1 j).head) = some (.lookup pc 2 false .eraseDst, stayAll6 _))
    obtain ⟨s2, t1b, t2b, t3b, hs2, hc1b, hc2b, hc3b, hr2⟩ := sim_lookup (P := P) pc 2 false ts1 mem addrReg w3
      (by omega) hCS h1l hadr_l hw3 (by simpa [ts1, setTape] using hinv.t1_cap)
      (by simpa [ts1] using hc2a) (by simpa [ts1, setTape, valTape] using hc3) (fun i _ _ _ => hsp1 i)
    rw [hinv.mem_eq addrReg] at hc3b
    set ts2 := setTape (setTape (setTape ts1 1 t1b) 2 t2b) 3 t3b
    have hsp2 : ∀ i, (ts2 i).span ≤ S :=
      span_set1 (cap_span_le_S hc3b hCS) (span_set1 (cap_span_le_S hc2b hCS) (span_set1 (cap_span_le_S hc1b hCS) hsp1))
    have hd2 := sim6_exec_step hsp2 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 2) (fun j => (ts2 j).head) = some (.copyAddr pc 3 false .erase2, stayAll6 _))
    obtain ⟨s3, t2c, t3c, hs3, hc2c, hc3c, hr3⟩ := sim_copyAddr (P := P) pc 3 false ts2 (encNat addrReg)
      (st.reg addrReg) (by omega) hadr_l hptrV_l hCS (by simpa [ts2, setTape] using hc2b)
      (by simpa [ts2, valTape] using hc3b) (fun i _ _ => hsp2 i)
    set ts3 := setTape (setTape ts2 2 t2c) 3 t3c
    have hsp3 : ∀ i, (ts3 i).span ≤ S := span_set1 (cap_span_le_S hc3c hCS) (span_set1 (cap_span_le_S hc2c hCS) hsp2)
    have hd3 := sim6_exec_step hsp3 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 3) (fun j => (ts3 j).head) = some (.lookup pc 4 false .eraseDst, stayAll6 _))
    obtain ⟨s4, t1d, t2d, t3d, hs4, hc1d, hc2d, hc3d, hr4⟩ := sim_lookup (P := P) pc 4 false ts3 mem ptr
      (encInt (st.reg addrReg)) (by omega) hCS h1l hptr_l hptrV_l
      (by simpa [ts3, ts2, setTape] using hc1b) (by simpa [ts3, setTape] using hc2c)
      (by simpa [ts3, valTape] using hc3c) (fun i _ _ _ => hsp3 i)
    rw [hinv.mem_eq ptr] at hc3d
    set ts4 := setTape (setTape (setTape ts3 1 t1d) 2 t2d) 3 t3d
    have hsp4 : ∀ i, (ts4 i).span ≤ S :=
      span_set1 (cap_span_le_S hc3d hCS) (span_set1 (cap_span_le_S hc2d hCS) (span_set1 (cap_span_le_S hc1d hCS) hsp3))
    have hd4 := sim6_exec_step hsp4 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 4) (fun j => (ts4 j).head) = some (.litErase pc 5 false 0, stayAll6 _))
    obtain ⟨s5, t2e, hs5, hc2e, hr5⟩ := sim_lit (P := P) pc 5 false 0 ts4 (encNat ptr) hCP hptr_l hCS
      (by simpa [ts4, setTape, litTape] using hc2d) (fun i _ => hsp4 i)
    simp only [hpc_get, instrLit, Fin.val_zero] at hs5 hc2e
    set ts5 := setTape ts4 2 t2e
    have hsp5 : ∀ i, (ts5 i).span ≤ S := span_set1 (cap_span_le_S hc2e hCS) hsp4
    have hd5 := sim6_exec_step hsp5 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 5) (fun j => (ts5 j).head) = some (.append pc 6 false .seekEnd, stayAll6 _))
    obtain ⟨s6, t1f, t2f, t3f, hs6, hc1f, hc2f, hc3f, hr6⟩ := sim_append (P := P) pc 6 false ts5 mem dst (st.reg ptr)
      hC_next hCS (by simpa [ts5, ts4, setTape] using hc1d) (by simpa [ts5] using hc2e)
      (by simpa [ts5, ts4, setTape, appSrcTape] using hc3d) (fun i _ _ _ => hsp5 i)
    set ts6 := setTape (setTape (setTape ts5 1 t1f) 2 t2f) 3 t3f
    have hsp6 : ∀ i, (ts6 i).span ≤ S :=
      span_set1 (cap_span_le_S hc3f hCS) (span_set1 (cap_span_le_S hc2f hCS) (span_set1 (cap_span_le_S hc1f hCS) hsp5))
    have hd6 := sim6_exec_step hsp6 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 6) (fun j => (ts6 j).head) = some (.exec (clampPC P (pc.val + 1)) 0, stayAll6 _))
    have hlen_new : (encMem (mem ++ [(dst, st.reg ptr)])).length + 1 ≤ C := by
      rw [encMem_append, List.length_append]; simpa [encMem] using hC_next
    have htot := (((((((((((hd0.trans hr1).trans hd1).trans hr2).trans hd2).trans hr3).trans hd3).trans hr4).trans
      hd4).trans hr5).trans hd5).trans hr6).trans (by simpa [hrs, hpc_val, appSrcTape] using hd6)
    refine ⟨_, ts6, ?_, ?_, by rw [hrs]; exact htot⟩
    · omega
    · simp only [hsw]
      exact mk_inv (by simpa [ts6, ts5, ts4, ts3, ts2, ts1, setTape] using hinv.t0_span)
        (by simpa [ts6, setTape] using hc1f) hlen_new (by simpa [hsw] using hmem_next_eq)
        (by simpa [ts6, setTape] using hc2f) hdst_l (by simpa [ts6] using hc3f) hval_l
        (by simpa [ts6, ts5, ts4, ts3, ts2, ts1, setTape] using hc4) hw4
        (by simpa [ts6, ts5, ts4, ts3, ts2, ts1, setTape] using hc5) hw5
  | storeInd addrReg src =>
    set ptr := (st.reg addrReg).toNat
    have hsw : stepWrite P st = some (ptr, st.reg src) := by simp [stepWrite, hnh, hp, instrWrite, ptr]
    have hrs : ramStep P st = ⟨st.pc + 1, regUpdate st.reg ptr (st.reg src), false⟩ := by
      simp [ramStep, hnh, hp, execInstr, ptr]
    simp only [hsw] at hC_next
    have hadr_l : (encNat addrReg).length + 1 ≤ C := by
      simp [encNat_length, CRInstr.constBound, bitLen_eq] at hcb_ins ⊢; omega
    have hsrc_l : (encNat src).length + 1 ≤ C := by
      simp [encNat_length, CRInstr.constBound, bitLen_eq] at hcb_ins ⊢; omega
    have hptrV_l : (encInt (st.reg addrReg)).length + 1 ≤ C := by simp [encInt_length, instrLogCost] at hC_cost ⊢; omega
    have hptr_l : (encNat ptr).length + 1 ≤ C := by
      have := encNat_toNat_length_le (st.reg addrReg); dsimp only [ptr]; omega
    have hval_l : (encInt (st.reg src)).length + 1 ≤ C := by simp [encInt_length, instrLogCost] at hC_cost ⊢; omega
    have hd0 := sim6_exec_step hsp0 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 0) (fun j => (ts j).head) = some (.litErase pc 1 false 1, stayAll6 _))
    obtain ⟨s1, t2a, hs1, hc2a, hr1⟩ := sim_lit (P := P) pc 1 false 1 ts w2 hCP hw2 hCS hc2 (fun i _ => hsp0 i)
    simp only [hpc_get, instrLit, Fin.val_one] at hs1 hc2a
    set ts1 := setTape ts 2 t2a
    have hsp1 : ∀ i, (ts1 i).span ≤ S := span_set1 (cap_span_le_S hc2a hCS) hsp0
    have hd1 := sim6_exec_step hsp1 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 1) (fun j => (ts1 j).head) = some (.lookup pc 2 false .eraseDst, stayAll6 _))
    obtain ⟨s2, t1b, t2b, t3b, hs2, hc1b, hc2b, hc3b, hr2⟩ := sim_lookup (P := P) pc 2 false ts1 mem src w3
      (by omega) hCS h1l hsrc_l hw3 (by simpa [ts1, setTape] using hinv.t1_cap)
      (by simpa [ts1] using hc2a) (by simpa [ts1, setTape, valTape] using hc3) (fun i _ _ _ => hsp1 i)
    rw [hinv.mem_eq src] at hc3b
    set ts2 := setTape (setTape (setTape ts1 1 t1b) 2 t2b) 3 t3b
    have hsp2 : ∀ i, (ts2 i).span ≤ S :=
      span_set1 (cap_span_le_S hc3b hCS) (span_set1 (cap_span_le_S hc2b hCS) (span_set1 (cap_span_le_S hc1b hCS) hsp1))
    have hd2 := sim6_exec_step hsp2 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 2) (fun j => (ts2 j).head) = some (.litErase pc 3 false 0, stayAll6 _))
    obtain ⟨s3, t2c, hs3, hc2c, hr3⟩ := sim_lit (P := P) pc 3 false 0 ts2 (encNat src) hCP hsrc_l hCS
      (by simpa [ts2, setTape, litTape] using hc2b) (fun i _ => hsp2 i)
    simp only [hpc_get, instrLit, Fin.val_zero] at hs3 hc2c
    set ts3 := setTape ts2 2 t2c
    have hsp3 : ∀ i, (ts3 i).span ≤ S := span_set1 (cap_span_le_S hc2c hCS) hsp2
    have hd3 := sim6_exec_step hsp3 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 3) (fun j => (ts3 j).head) = some (.lookup pc 4 true .eraseDst, stayAll6 _))
    obtain ⟨s4, t1d, t2d, t4d, hs4, hc1d, hc2d, hc4d, hr4⟩ := sim_lookup (P := P) pc 4 true ts3 mem addrReg w4
      (by omega) hCS h1l hadr_l hw4 (by simpa [ts3, ts2, setTape] using hc1b) (by simpa [ts3] using hc2c)
      (by simpa [ts3, ts2, ts1, setTape, valTape] using hc4) (fun i _ _ _ => hsp3 i)
    rw [hinv.mem_eq addrReg] at hc4d
    set ts4 := setTape (setTape (setTape ts3 1 t1d) 2 t2d) 4 t4d
    have hsp4 : ∀ i, (ts4 i).span ≤ S :=
      span_set1 (cap_span_le_S hc4d hCS) (span_set1 (cap_span_le_S hc2d hCS) (span_set1 (cap_span_le_S hc1d hCS) hsp3))
    have hd4 := sim6_exec_step hsp4 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 4) (fun j => (ts4 j).head) = some (.copyAddr pc 5 true .erase2, stayAll6 _))
    obtain ⟨s5, t2e, t4e, hs5, hc2e, hc4e, hr5⟩ := sim_copyAddr (P := P) pc 5 true ts4 (encNat addrReg)
      (st.reg addrReg) (by omega) hadr_l hptrV_l hCS (by simpa [ts4, setTape] using hc2d)
      (by simpa [ts4, valTape] using hc4d) (fun i _ _ => hsp4 i)
    set ts5 := setTape (setTape ts4 2 t2e) 4 t4e
    have hsp5 : ∀ i, (ts5 i).span ≤ S := span_set1 (cap_span_le_S hc4e hCS) (span_set1 (cap_span_le_S hc2e hCS) hsp4)
    have hd5 := sim6_exec_step hsp5 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 5) (fun j => (ts5 j).head) = some (.append pc 6 false .seekEnd, stayAll6 _))
    obtain ⟨s6, t1f, t2f, t3f, hs6, hc1f, hc2f, hc3f, hr6⟩ := sim_append (P := P) pc 6 false ts5 mem ptr (st.reg src)
      hC_next hCS (by simpa [ts5, ts4, setTape] using hc1d) (by simpa [ts5, setTape] using hc2e)
      (by simpa [ts5, ts4, ts3, ts2, setTape, appSrcTape] using hc3b) (fun i _ _ _ => hsp5 i)
    set ts6 := setTape (setTape (setTape ts5 1 t1f) 2 t2f) 3 t3f
    have hsp6 : ∀ i, (ts6 i).span ≤ S :=
      span_set1 (cap_span_le_S hc3f hCS) (span_set1 (cap_span_le_S hc2f hCS) (span_set1 (cap_span_le_S hc1f hCS) hsp5))
    have hd6 := sim6_exec_step hsp6 (by simp [ramToTMDelta, hpc_get] :
      ramToTMDelta P (.exec pc 6) (fun j => (ts6 j).head) = some (.exec (clampPC P (pc.val + 1)) 0, stayAll6 _))
    have hlen_new : (encMem (mem ++ [(ptr, st.reg src)])).length + 1 ≤ C := by
      rw [encMem_append, List.length_append]; simpa [encMem] using hC_next
    have htot := (((((((((((hd0.trans hr1).trans hd1).trans hr2).trans hd2).trans hr3).trans hd3).trans hr4).trans
      hd4).trans hr5).trans hd5).trans hr6).trans (by simpa [hrs, hpc_val, appSrcTape] using hd6)
    refine ⟨_, ts6, ?_, ?_, by rw [hrs]; exact htot⟩
    · omega
    · simp only [hsw]
      exact mk_inv (by simpa [ts6, ts5, ts4, ts3, ts2, ts1, setTape] using hinv.t0_span)
        (by simpa [ts6, setTape] using hc1f) hlen_new (by simpa [hsw] using hmem_next_eq)
        (by simpa [ts6, setTape] using hc2f) hptr_l (by simpa [ts6] using hc3f) hval_l
        (by simpa [ts6, ts5, setTape] using hc4e) hptrV_l
        (by simpa [ts6, ts5, ts4, ts3, ts2, ts1, setTape] using hc5) hw5
  | add dst lhs rhs => exact harith_op false dst lhs rhs rfl
  | sub dst lhs rhs => exact harith_op true dst lhs rhs rfl

/-- Helper: `totalLogCost` is monotone in the step count `t`. -/
private theorem totalLogCost_mono (P : CRProgram) (x : List Bool) {a b : ℕ} (h : a ≤ b) :
    totalLogCost P x a ≤ totalLogCost P x b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold totalLogCost
  rw [runLogCost_add]; omega

/-- Helper: least halting step `t₀ ≤ T` whenever `(ramRun P (ramInit x) T).halted = true`. -/
private theorem exists_first_halt (P : CRProgram) (x : List Bool) (T : ℕ)
    (hh : (ramRun P (ramInit x) T).halted = true) :
    ∃ t₀ ≤ T,
      (ramRun P (ramInit x) t₀).halted = true ∧
      ∀ k < t₀, (ramRun P (ramInit x) k).halted = false := by
  induction T with
  | zero => exact ⟨0, le_refl 0, hh, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ T ih =>
    by_cases hT : (ramRun P (ramInit x) T).halted = true
    · obtain ⟨t₀, ht₀, h1, h2⟩ := ih hT
      exact ⟨t₀, Nat.le_succ_of_le ht₀, h1, h2⟩
    · refine ⟨T + 1, le_refl _, hh, fun k hk => ?_⟩
      by_contra hkn
      have hkt : (ramRun P (ramInit x) k).halted = true := by
        cases h : (ramRun P (ramInit x) k).halted with
        | false => exact absurd h hkn
        | true => rfl
      have hle : k ≤ T := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have : ramRun P (ramInit x) T = ramRun P (ramInit x) k := by
        rw [hd, ramRun_add, ramRun_halted P hkt]
      rw [this] at hT; exact hT hkt

/-- Helper: if `(ramRun P (ramInit x) k).halted = false` for all `k < t₀`, then
`t₀ ≤ runLogCost P (ramInit x) t₀`. -/
private theorem steps_le_runLogCost_before_halt (P : CRProgram) (x : List Bool) (t₀ : ℕ)
    (hnh : ∀ k < t₀, (ramRun P (ramInit x) k).halted = false) :
    t₀ ≤ runLogCost P (ramInit x) t₀ := by
  induction t₀ with
  | zero => simp [runLogCost]
  | succ m ih =>
    rw [runLogCost_add]
    have h1 : runLogCost P (ramRun P (ramInit x) m) 1 = stepLogCost P (ramRun P (ramInit x) m) := by
      simp [runLogCost]
    rw [h1]
    have hm : 1 ≤ stepLogCost P (ramRun P (ramInit x) m) := by
      have hstep := stepUnitCost_le_stepLogCost P (ramRun P (ramInit x) m)
      have hnhm := hnh m (Nat.lt_succ_self m)
      simp [stepUnitCost, hnhm] at hstep; omega
    have hrec := ih (fun k hk => hnh k (Nat.lt_succ_of_lt hk))
    omega

/-- **Multi-Step RAM-to-TM Simulation (`ramToTM_multi_sim`):**
Simulates any halted `ADD`/`SUB`-only RAM computation of `P` on `x` of total logarithmic cost
`L = totalLogCost P x T` on the concrete 6-tape TM `ramToTM P` using space
`S = 2 * L + 4 * P.constBound + x.length + 36` and at most
`(80 * L + 50) * (2 * L + 4 * P.constBound + 30) + 30` steps, reaching `.accept` iff
`ramOutput (ramRun P (ramInit x) T) = true` and `.reject` otherwise. -/
theorem ramToTM_multi_sim {P : CRProgram} (hadd : P.isAddSubOnly) (x : List Bool) (T : ℕ)
    (hhalt : (ramRun P (ramInit x) T).halted = true) :
    let L := totalLogCost P x T
    let C := 2 * L + 4 * P.constBound + 30
    let S := C + x.length + 6
    ∃ (steps : ℕ) (cfgF : TMConfig 6 (SimState P) TapeSym),
      steps ≤ (80 * L + 50) * C + 30 ∧
      TMReachesSpace (ramToTM P) S (tmInit (ramToTM P) x) steps cfgF ∧
      cfgF.state = if ramOutput (ramRun P (ramInit x) T) = true then .accept else .reject := by
  set L := totalLogCost P x T
  set C := 2 * L + 4 * P.constBound + 30
  set S := C + x.length + 6
  obtain ⟨t₀, ht₀_le, ht₀_halt, hnh_before⟩ := exists_first_halt P x T hhalt
  have ht₀_pos : 0 < t₀ := by
    by_contra h0
    have heq : t₀ = 0 := by omega
    rw [heq, ramRun, ramInit] at ht₀_halt; cases ht₀_halt
  have ht₀_le_L : t₀ ≤ L := by
    have h1 := steps_le_runLogCost_before_halt P x t₀ hnh_before
    have h2 : runLogCost P (ramInit x) t₀ ≤ runLogCost P (ramInit x) T := by
      have := totalLogCost_mono P x ht₀_le; unfold totalLogCost at this; omega
    unfold L totalLogCost; omega
  have hout_eq : ramRun P (ramInit x) T = ramRun P (ramInit x) t₀ := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht₀_le
    rw [hd, ramRun_add, ramRun_halted P ht₀_halt]
  -- Prefix induction up to `k ≤ t₀ - 1`
  have hinit_mem_len : (encMem (initMem x)).length ≤ 2 * L := by
    have h1 := encMem_length_le_two_mul_assocBits (initMem x)
    have h2 : assocBits (initMem x) ≤ L := by unfold L totalLogCost initMemBits; omega
    omega
  obtain ⟨sInit, ts0, w2_0, w3_0, w4_0, w5_0, hsInit, ht0_sp, hc1_0, hc2_0, hw2_0,
      hc3_0, hw3_0, hc4_0, hw4_0, hc5_0, hw5_0, hrInit⟩ :=
    sim_init (P := P) (C := C) (S := S) x (by omega) (by omega) (by omega)
  have hinv0 : RAMToTMInv C S (activeMem P x 0) (ramRun P (ramInit x) 0) ts0 := by
    refine mk_inv ht0_sp (by simpa [activeMem, writtenMem] using hc1_0)
      (by simp [activeMem, writtenMem]; omega) (assocLookup_activeMem P x 0)
      hc2_0 hw2_0 hc3_0 hw3_0 hc4_0 hw4_0 hc5_0 hw5_0
  have hprefix : ∀ k ≤ t₀ - 1,
      ∃ (d : ℕ) (tsk : Fin 6 → Tape TapeSym),
        d ≤ k * (80 * C) ∧
        RAMToTMInv C S (activeMem P x k) (ramRun P (ramInit x) k) tsk ∧
        TMReachesSpace (ramToTM P) S
          ⟨.exec (clampPC P 0) 0, ts0⟩ d
          ⟨.exec (clampPC P (ramRun P (ramInit x) k).pc) 0, tsk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, ts0, by simp, hinv0, ?_⟩
      simpa [ramRun, ramInit] using TMReachesSpace.refl (hinv0.span_le (by omega))
    | succ k ih =>
      intro hk
      obtain ⟨d1, tsk, hd1, hinvk, hrk⟩ := ih (by omega)
      set stk := ramRun P (ramInit x) k
      have hnhk : stk.halted = false := hnh_before k (by omega)
      have hnhk1 : (ramStep P stk).halted = false := by
        rw [← ramRun_succ_right]; exact hnh_before (k + 1) (by omega)
      have hget : ∃ ins, P[stk.pc]? = some ins ∧ ins ≠ .halt := by
        cases hp : P[stk.pc]? with
        | none =>
          simp [ramStep, hnhk, hp] at hnhk1
        | some ins =>
          refine ⟨ins, rfl, ?_⟩
          intro hh; subst hh; simp [ramStep, hnhk, hp, execInstr] at hnhk1
      obtain ⟨ins, hpins, hnot_h⟩ := hget
      have hact_succ : activeMem P x (k + 1) =
          match stepWrite P stk with | none => activeMem P x k | some kv => activeMem P x k ++ [kv] := by
        unfold activeMem
        rw [writtenMem_add, ← List.append_assoc]
        have hw1 : writtenMem P stk 1 = match stepWrite P stk with | none => [] | some kv => [kv] := by
          cases h : stepWrite P stk <;> simp [writtenMem, h]
        rw [hw1]; cases stepWrite P stk <;> simp
      have hC_next : match stepWrite P stk with
          | none => True
          | some kv => (encMem (activeMem P x k)).length + (encEntry kv.1 kv.2).length + 1 ≤ C := by
        cases hw : stepWrite P stk with
        | none => trivial
        | some kv =>
          have hmem_eq : activeMem P x (k + 1) = activeMem P x k ++ [kv] := by rw [hact_succ, hw]
          have hlen_le := encMem_length_le_two_mul_assocBits (activeMem P x (k + 1))
          have hbits_le := active_memory_bits_le_logCost P x (k + 1)
          have hmono := totalLogCost_mono P x (show k + 1 ≤ T by omega)
          have hkv : encMem [kv] = encEntry kv.1 kv.2 := by simp [encMem]
          rw [hmem_eq, encMem_append, List.length_append, hkv] at hlen_le
          rw [hmem_eq] at hbits_le
          dsimp only [C, L]; omega
      have hC_cost : instrLogCost ins stk + 4 ≤ C := by
        have hstep_le : stepLogCost P stk ≤ runLogCost P (ramInit x) (k + 1) := by
          rw [runLogCost_add]; simp [runLogCost, stk]
        have hmono := totalLogCost_mono P x (show k + 1 ≤ T by omega)
        have h1 : stepLogCost P stk = instrLogCost ins stk := by simp [stepLogCost, hnhk, hpins]
        unfold totalLogCost at hmono; dsimp only [C, L]; unfold totalLogCost; omega
      obtain ⟨dstep, tsnext, hdstep, hinv_next, hrstep⟩ := ramToTM_step_simulates hadd hnhk hpins hnot_h
        (by omega) (by omega) (by omega) hinvk hC_next hC_cost
      rw [← hact_succ, ← ramRun_succ_right] at hinv_next
      rw [← ramRun_succ_right] at hrstep
      refine ⟨d1 + dstep, tsnext, ?_, hinv_next, hrk.trans hrstep⟩
      have hmul : (k + 1) * (80 * C) = k * (80 * C) + 80 * C := by ring
      omega
  obtain ⟨dPre, tsPre, hdPre, hinvPre, hrPre⟩ := hprefix (t₀ - 1) (le_refl _)
  -- At step `t₀ - 1`, `ramStep` transitions to halted `t₀`, so `P[stPre.pc]?` is `none` or `some .halt`
  set stPre := ramRun P (ramInit x) (t₀ - 1)
  have hnhPre : stPre.halted = false := hnh_before (t₀ - 1) (by omega)
  have hstep_halts : (ramStep P stPre).halted = true := by
    have : t₀ - 1 + 1 = t₀ := by omega
    rw [← ramRun_succ_right, this]; exact ht₀_halt
  have hp_halt : P[stPre.pc]? = none ∨ P[stPre.pc]? = some .halt := by
    cases hp : P[stPre.pc]? with
    | none => exact Or.inl rfl
    | some ins =>
      cases ins with
      | halt => exact Or.inr rfl
      | loadImm _ _ | load _ _ | store _ _ | loadInd _ _ | storeInd _ _
      | add _ _ _ | sub _ _ _ | mul _ _ _ | jz _ _ | jmp _ =>
        simp [ramStep, hnhPre, hp, execInstr] at hstep_halts
  have hreg_pre_eq : ramOutput (ramRun P (ramInit x) T) = ramOutput stPre := by
    rw [hout_eq]
    have hstep_eq : ramRun P (ramInit x) t₀ = ramStep P stPre := by
      have : t₀ = t₀ - 1 + 1 := by omega
      conv_lhs => rw [this, ramRun_succ_right]
    rw [hstep_eq]
    rcases hp_halt with hp | hp <;> simp [ramOutput, ramStep, hnhPre, hp, execInstr]
  obtain ⟨dHalt, tsF, hdHalt, hrHalt⟩ := ramToTM_halt_simulates (by omega) (by omega) (by omega) hinvPre hp_halt
  rw [← hreg_pre_eq] at hrHalt
  have htot := (hrInit.trans hrPre).trans hrHalt
  refine ⟨_, ⟨if ramOutput (ramRun P (ramInit x) T) = true then .accept else .reject, tsF⟩, ?_, htot, rfl⟩
  have hmul : (t₀ - 1) * (80 * C) ≤ L * (80 * C) := Nat.mul_le_mul_right _ (by omega)
  have h80 : L * (80 * C) = 80 * L * C := by ring
  have hdist : (80 * L + 50) * C = 80 * L * C + 50 * C := by ring
  have hinit_le_C : (encMem (initMem x)).length ≤ C := by dsimp only [C]; omega
  change sInit + dPre + dHalt ≤ (80 * L + 50) * C + 30
  omega

/-- **Cook–Reckhow Theorem 1a (Logarithmic-Cost RAM → Multi-Tape TM, Quadratic Time & Linear Space):**
Any `ADD`/`SUB`-only RAM program `P` is simulated by the concrete 6-tape TM `ramToTM P` in time
`O((totalLogCost P x T + 1)²)` and space `O(totalLogCost P x T + 1)`. -/
theorem cr73_logcost_ram_to_multitape_quadratic {P : CRProgram} (hadd : P.isAddSubOnly) :
    ∃ (K_T K_S : ℕ), 1 ≤ K_T ∧ 1 ≤ K_S ∧
      ∀ (x : List Bool) (T : ℕ),
        (ramRun P (ramInit x) T).halted = true →
        let L := totalLogCost P x T
        ∃ (tM : ℕ) (cfgF : TMConfig 6 (SimState P) TapeSym),
          tM ≤ K_T * (L + 1) ^ 2 ∧
          TMReachesSpace (ramToTM P) (K_S * (L + 1)) (tmInit (ramToTM P) x) tM cfgF ∧
          cfgF.state = if ramOutput (ramRun P (ramInit x) T) = true then .accept else .reject := by
  refine ⟨130 * (4 * P.constBound + 33), 4 * P.constBound + 40, by omega, by omega, ?_⟩
  intro x T hhalt
  set L := totalLogCost P x T
  set C := 2 * L + 4 * P.constBound + 30
  set S := C + x.length + 6
  obtain ⟨tM, cfgF, htM, hr, hst⟩ := ramToTM_multi_sim hadd x T hhalt
  have hxL : x.length ≤ L := le_trans (length_le_initMemBits x) (by unfold L totalLogCost; omega)
  have hS_le : S ≤ (4 * P.constBound + 40) * (L + 1) := by
    have : (4 * P.constBound + 40) * (L + 1) = (4 * P.constBound + 40) * L + 4 * P.constBound + 40 := by ring
    dsimp only [S, C]; nlinarith
  have hC_le : C ≤ (4 * P.constBound + 32) * (L + 1) := by
    have : (4 * P.constBound + 32) * (L + 1) = (4 * P.constBound + 32) * L + 4 * P.constBound + 32 := by ring
    dsimp only [C]; nlinarith
  have h80_le : 80 * L + 50 ≤ 130 * (L + 1) := by omega
  have htM_le : tM ≤ 130 * (4 * P.constBound + 33) * (L + 1) ^ 2 := by
    have hmul : (80 * L + 50) * C ≤ (130 * (L + 1)) * ((4 * P.constBound + 32) * (L + 1)) :=
      Nat.mul_le_mul h80_le hC_le
    have hsq : (L + 1) ^ 2 = (L + 1) * (L + 1) := sq (L + 1)
    rw [hsq]; nlinarith
  exact ⟨tM, cfgF, htM_le, hr.mono hS_le, hst⟩

/-- **Cook–Reckhow Theorem 1b (Logarithmic-Cost RAM → Single-Tape TM, Cubic Time):**
Composing `ramToTM P` with `compileMultiToSingle` yields a concrete single-tape deterministic TM
simulating any `ADD`/`SUB`-only RAM program `P` in time `O((totalLogCost P x T + 1)³)`! -/
theorem cr73_logcost_ram_to_singletape_cubic {P : CRProgram} (hadd : P.isAddSubOnly) :
    let M1 := compileMultiToSingle (ramToTM P)
    ∃ (K : ℕ), 1 ≤ K ∧
      ∀ (x : List Bool) (T : ℕ),
        (ramRun P (ramInit x) T).halted = true →
        let L := totalLogCost P x T
        ∃ (t1 : ℕ) (cfg1 : TMConfig 1 (M2SState 6 (SimState P) TapeSym) (TrackCell 6 TapeSym)),
          t1 ≤ K * (L + 1) ^ 3 ∧
          TMReaches M1 (tmInit M1 x) t1 cfg1 ∧
          cfg1.state = if ramOutput (ramRun P (ramInit x) T) = true then .accept else .reject := by
  obtain ⟨K_T, K_S, hKT, hKS, hmulti⟩ := cr73_logcost_ram_to_multitape_quadratic hadd
  refine ⟨K_T * (8 * K_S + 10) + 2 * K_S + 10, by omega, ?_⟩
  intro x T hhalt
  set L := totalLogCost P x T
  obtain ⟨tM, cfgF, htM, hr, hst⟩ := hmulti x T hhalt
  have hhalted : cfgF.state = (ramToTM P).accept ∨ cfgF.state = (ramToTM P).reject := by
    rw [hst]; split_ifs <;> simp [ramToTM]
  obtain ⟨t1, cfg1, ht1, hr1, hst1⟩ :=
    cr73_multitape_to_singletape_time_space (by omega) (ramToTM P) hr hhalted
  have hst1' : cfg1.state = if ramOutput (ramRun P (ramInit x) T) = true then .accept else .reject := by
    rw [hst1, hst]; by_cases h : ramOutput (ramRun P (ramInit x) T) = true <;> simp [h, ramToTM]
  have hxL : x.length ≤ L := le_trans (length_le_initMemBits x) (by unfold L totalLogCost; omega)
  have hL1 : 1 ≤ L + 1 := by omega
  have hL2 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith
  have hL3 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hterm : tM * (8 * (K_S * (L + 1)) + 10) ≤
      (K_T * (L + 1) ^ 2) * ((8 * K_S + 10) * (L + 1)) := by
    apply Nat.mul_le_mul htM
    have : (8 * K_S + 10) * (L + 1) = 8 * (K_S * (L + 1)) + 10 * (L + 1) := by ring
    omega
  have hprod : (K_T * (L + 1) ^ 2) * ((8 * K_S + 10) * (L + 1)) =
      K_T * (8 * K_S + 10) * (L + 1) ^ 3 := by ring
  refine ⟨t1, cfg1, ?_, hr1, hst1'⟩
  nlinarith

/-- **Cook–Reckhow Theorem 1c (Unit-Cost `ADD`/`SUB` RAM → Multi-Tape TM, Quartic Time):**
Combining `cr73_logcost_ram_to_multitape_quadratic` with `unit_add_sub_logCost_quadratic`
proves that `ADD`/`SUB`-only RAMs running in `T` unit steps are simulated on 6-tape TMs in
`O((T + |x| + 1)⁴)` time. -/
theorem cr73_unit_add_sub_ram_to_multitape_quartic {P : CRProgram} (hadd : P.isAddSubOnly) :
    ∃ (K : ℕ), 1 ≤ K ∧
      ∀ (x : List Bool) (T : ℕ),
        (ramRun P (ramInit x) T).halted = true →
        ∃ (tM : ℕ) (cfgF : TMConfig 6 (SimState P) TapeSym),
          tM ≤ K * (T + x.length + 1) ^ 4 ∧
          TMReaches (ramToTM P) (tmInit (ramToTM P) x) tM cfgF ∧
          cfgF.state = if ramOutput (ramRun P (ramInit x) T) = true then .accept else .reject := by
  obtain ⟨K_T, K_S, hKT, _, hmulti⟩ := cr73_logcost_ram_to_multitape_quadratic hadd
  set B := 5 * P.constBound + 31
  refine ⟨K_T * B ^ 2, Nat.mul_pos hKT (Nat.pow_pos (by omega)), ?_⟩
  intro x T hhalt
  obtain ⟨tM, cfgF, htM, hr, hst⟩ := hmulti x T hhalt
  have hlog := unit_add_sub_logCost_quadratic hadd x T
  set N := T + x.length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : 1 ≤ N ^ 2 := by nlinarith
  have hL1 : totalLogCost P x T + 1 ≤ B * N ^ 2 := by
    have : B * N ^ 2 = (5 * P.constBound + 30) * N ^ 2 + N ^ 2 := by ring
    omega
  have hL2 : (totalLogCost P x T + 1) ^ 2 ≤ B ^ 2 * N ^ 4 := by
    calc (totalLogCost P x T + 1) ^ 2
        ≤ (B * N ^ 2) ^ 2 := Nat.pow_le_pow_left hL1 2
      _ = B ^ 2 * N ^ 4 := by ring
  refine ⟨tM, cfgF, ?_, hr.toReaches, hst⟩
  calc tM ≤ K_T * (totalLogCost P x T + 1) ^ 2 := htM
    _ ≤ K_T * (B ^ 2 * N ^ 4) := Nat.mul_le_mul_left K_T hL2
    _ = K_T * B ^ 2 * N ^ 4 := by ring

/-- **Cook–Reckhow Theorem 1d (Unit-Cost `ADD`/`SUB` RAM → Single-Tape TM, Degree-6 Time):**
Combining `cr73_logcost_ram_to_singletape_cubic` with `unit_add_sub_logCost_quadratic`
proves that `ADD`/`SUB`-only RAMs running in `T` unit steps are simulated on a concrete
single-tape TM in `O((T + |x| + 1)⁶)` time. -/
theorem cr73_unit_add_sub_ram_to_singletape_poly {P : CRProgram} (hadd : P.isAddSubOnly) :
    let M1 := compileMultiToSingle (ramToTM P)
    ∃ (K : ℕ), 1 ≤ K ∧
      ∀ (x : List Bool) (T : ℕ),
        (ramRun P (ramInit x) T).halted = true →
        ∃ (t1 : ℕ) (cfg1 : TMConfig 1 (M2SState 6 (SimState P) TapeSym) (TrackCell 6 TapeSym)),
          t1 ≤ K * (T + x.length + 1) ^ 6 ∧
          TMReaches M1 (tmInit M1 x) t1 cfg1 ∧
          cfg1.state = if ramOutput (ramRun P (ramInit x) T) = true then .accept else .reject := by
  obtain ⟨K, hK, hcubic⟩ := cr73_logcost_ram_to_singletape_cubic hadd
  set B := 5 * P.constBound + 31
  refine ⟨K * B ^ 3, Nat.mul_pos hK (Nat.pow_pos (by omega)), ?_⟩
  intro x T hhalt
  obtain ⟨t1, cfg1, ht1, hr1, hst1⟩ := hcubic x T hhalt
  have hlog := unit_add_sub_logCost_quadratic hadd x T
  set N := T + x.length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : 1 ≤ N ^ 2 := by nlinarith
  have hL1 : totalLogCost P x T + 1 ≤ B * N ^ 2 := by
    have : B * N ^ 2 = (5 * P.constBound + 30) * N ^ 2 + N ^ 2 := by ring
    omega
  have hL3 : (totalLogCost P x T + 1) ^ 3 ≤ B ^ 3 * N ^ 6 := by
    calc (totalLogCost P x T + 1) ^ 3
        ≤ (B * N ^ 2) ^ 3 := Nat.pow_le_pow_left hL1 3
      _ = B ^ 3 * N ^ 6 := by ring
  refine ⟨t1, cfg1, ?_, hr1, hst1⟩
  calc t1 ≤ K * (totalLogCost P x T + 1) ^ 3 := ht1
    _ ≤ K * (B ^ 3 * N ^ 6) := Nat.mul_le_mul_left K hL3
    _ = K * B ^ 3 * N ^ 6 := by ring

/-- **Cook–Reckhow Theorem 1 (Bundled `RAM ≤ TM` Export):**
For every `ADD`/`SUB`-only RAM program `P`, simultaneously packages:
1. Quadratic `O((L + 1)²)` multi-tape TM simulation with linear `O(L + 1)` space;
2. Cubic `O((L + 1)³)` single-tape TM simulation;
3. Quartic `O((T + |x| + 1)⁴)` unit-cost multi-tape TM simulation;
4. Degree-6 `O((T + |x| + 1)⁶)` unit-cost single-tape TM simulation. -/
theorem cr73_ram_to_tm_simulation {P : CRProgram} (hadd : P.isAddSubOnly) :
    (∃ (K_T K_S : ℕ), 1 ≤ K_T ∧ 1 ≤ K_S ∧
      ∀ (x : List Bool) (T : ℕ), (ramRun P (ramInit x) T).halted = true →
        let L := totalLogCost P x T
        ∃ (tM : ℕ) (cfgF : TMConfig 6 (SimState P) TapeSym),
          tM ≤ K_T * (L + 1) ^ 2 ∧
          TMReachesSpace (ramToTM P) (K_S * (L + 1)) (tmInit (ramToTM P) x) tM cfgF ∧
          cfgF.state = if ramOutput (ramRun P (ramInit x) T) = true then .accept else .reject) ∧
    (∃ (K : ℕ), 1 ≤ K ∧
      ∀ (x : List Bool) (T : ℕ), (ramRun P (ramInit x) T).halted = true →
        let L := totalLogCost P x T
        ∃ (t1 : ℕ) (cfg1 : TMConfig 1 (M2SState 6 (SimState P) TapeSym) (TrackCell 6 TapeSym)),
          t1 ≤ K * (L + 1) ^ 3 ∧
          TMReaches (compileMultiToSingle (ramToTM P))
            (tmInit (compileMultiToSingle (ramToTM P)) x) t1 cfg1 ∧
          cfg1.state = if ramOutput (ramRun P (ramInit x) T) = true then .accept else .reject) ∧
    (∃ (K : ℕ), 1 ≤ K ∧
      ∀ (x : List Bool) (T : ℕ), (ramRun P (ramInit x) T).halted = true →
        ∃ (tM : ℕ) (cfgF : TMConfig 6 (SimState P) TapeSym),
          tM ≤ K * (T + x.length + 1) ^ 4 ∧
          TMReaches (ramToTM P) (tmInit (ramToTM P) x) tM cfgF ∧
          cfgF.state = if ramOutput (ramRun P (ramInit x) T) = true then .accept else .reject) ∧
    (∃ (K : ℕ), 1 ≤ K ∧
      ∀ (x : List Bool) (T : ℕ), (ramRun P (ramInit x) T).halted = true →
        ∃ (t1 : ℕ) (cfg1 : TMConfig 1 (M2SState 6 (SimState P) TapeSym) (TrackCell 6 TapeSym)),
          t1 ≤ K * (T + x.length + 1) ^ 6 ∧
          TMReaches (compileMultiToSingle (ramToTM P))
            (tmInit (compileMultiToSingle (ramToTM P)) x) t1 cfg1 ∧
          cfg1.state = if ramOutput (ramRun P (ramInit x) T) = true then .accept else .reject) :=
  ⟨cr73_logcost_ram_to_multitape_quadratic hadd,
   cr73_logcost_ram_to_singletape_cubic hadd,
   cr73_unit_add_sub_ram_to_multitape_quartic hadd,
   cr73_unit_add_sub_ram_to_singletape_poly hadd⟩

end PNP.CR73RAMToTMSimulationCore
