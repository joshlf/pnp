/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ClockedFMST25LossyCompressionRepair

/-!
# Step-Local `[2^r - 1, 2^r - 1 - r, 3]` Hamming-Block Catalytic Compression (`FMST '25`)

This module supplies the genuine step-local Hamming-block compression construction from
Feshchenko–Mertz–Shen–Tsai (`FMST '25`) over the single-bit-head physical catalytic machine
`ClockedCatTM`:

1. **Block-wise Clean-Space Compression (`clocked_fmst25_hamming_block_compression`):**
   Given any exact single-bit-workhead catalytic machine `P : ClockedCatTM` deciding `L` with
   `S(n) = P.sBound n` clean work-tape bits and `C(n) = P.cBound n` catalytic bits, and any
   Hamming parity parameter `r ≥ 1` (`B = 2 ^ r - 1`), setting `e(n) = max 1 ((S(n) + r - 1) / r)`
   splits `P`'s clean work tape into `e(n)` blocks of `r` bits and stores each `r`-bit block as
   the Hamming syndrome inside a catalytic block of length `B = 2 ^ r - 1`. Each transition of
   `P` accesses at most ONE block `blk = workHead / r` via local single-bit catalytic-head
   sweeps and at most two single-bit syndrome updates, using only `O(log |Q| + log S + log C + r)`
   clean bits (saving the `(e - O(1)) * r` additive clean-space factor) while halting with at most
   `e(n)` catalytic bit flips (`hammingDist ≤ e(n)`).
2. **Constant-Block Logspace Round-Trip (`clocked_fmst25_const_block_hamming_roundtrip`):**
   Composes constant-error lossy Hamming compression with `clocked_fmst25_const_lossy_cl_equiv`
   to eliminate `≤ e₀` constant Hamming distortion back into exact zero-error `ClockedInCLSlice L`.
-/

set_option autoImplicit false

namespace PNP.ClockedFMST25HammingBlockRepair

open scoped BigOperators
open PNP.FMST25LossyCatalyticCompressionCore
open PNP.ClockedStage2eRefutationsAndCatalyticCore hiding Word
open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.ClockedFMST25LossyCompressionRepair

private abbrev Word := List Bool

/-! ## Section 1: Generic Local Tape, Syndrome Sweep, and Block Helpers -/

private theorem stepBoundedHead_right_val {L : Nat} (pos : Fin (max L 1))
    (h : pos.val + 1 < max L 1) :
    (stepBoundedHead L pos .right).val = pos.val + 1 := by
  simp [stepBoundedHead, h]

private theorem stepBoundedHead_left_val {L : Nat} (pos : Fin (max L 1)) :
    (stepBoundedHead L pos .left).val = pos.val - 1 := by
  simp [stepBoundedHead]

private theorem stepBoundedHead_stay_eq {L : Nat} (pos : Fin (max L 1)) :
    stepBoundedHead L pos .stay = pos := Fin.ext rfl

private theorem stepInputHead_stay_eq {len : Nat} (pos : Fin (len + 2)) :
    stepInputHead len pos .stay = pos := Fin.ext rfl

private theorem readTapeBit_eq {L : Nat} (t : Fin L → Bool) (pos : Fin (max L 1))
    (h : pos.val < L) :
    readTapeBit t pos = t ⟨pos.val, h⟩ := by
  simp [readTapeBit, h]

private theorem writeTapeBit_eq {L : Nat} (t : Fin L → Bool) (pos : Fin (max L 1)) (b : Bool) :
    writeTapeBit t pos b = fun i : Fin L => if i.val = pos.val then b else t i := rfl

private noncomputable def encHState {α : Type} [Fintype α] {s : Nat}
    (hcard : Fintype.card α ≤ 2 ^ s) (a : α) : Fin (2 ^ s) :=
  Fin.castLE hcard (Fintype.equivFin α a)

private noncomputable def decHState {α : Type} [Fintype α] {s : Nat} (q : Fin (2 ^ s)) : Option α :=
  if h : q.val < Fintype.card α then some ((Fintype.equivFin α).symm ⟨q.val, h⟩) else none

private theorem decHState_encHState {α : Type} [Fintype α] {s : Nat}
    (hcard : Fintype.card α ≤ 2 ^ s) (a : α) :
    decHState (encHState hcard a) = some a := by
  have hlt : (Fintype.equivFin α a).val < Fintype.card α := (Fintype.equivFin α a).isLt
  simp [decHState, encHState, hlt]

private noncomputable def mkHSliceTM {α : Type} [Fintype α] {s : Nat} (c : Nat)
    (hcard : Fintype.card α ≤ 2 ^ s) (initSt : α) (haltFn : α → Bool) (accFn : α → Bool)
    (transFn : α → TapeSym → Bool → α × HeadMove × Bool × HeadMove) : ClockedCatSliceTM s c where
  start := encHState hcard initSt
  halted q := match decHState q with | none => true | some st => haltFn st
  accept q := match decHState q with | none => false | some st => accFn st
  delta q sym bit :=
    match decHState q with
    | none => (q, .stay, bit, .stay)
    | some st =>
        let tr := transFn st sym bit
        (encHState hcard tr.1, tr.2.1, tr.2.2.1, tr.2.2.2)

private theorem mkHSliceTM_start {α : Type} [Fintype α] {s : Nat} (c : Nat)
    (hcard : Fintype.card α ≤ 2 ^ s) (initSt : α) (haltFn : α → Bool) (accFn : α → Bool)
    (transFn : α → TapeSym → Bool → α × HeadMove × Bool × HeadMove) :
    (mkHSliceTM c hcard initSt haltFn accFn transFn).start = encHState hcard initSt := rfl

private theorem mkHSliceTM_halted {α : Type} [Fintype α] {s : Nat} (c : Nat)
    (hcard : Fintype.card α ≤ 2 ^ s) (initSt : α) (haltFn : α → Bool) (accFn : α → Bool)
    (transFn : α → TapeSym → Bool → α × HeadMove × Bool × HeadMove) (st : α) :
    (mkHSliceTM c hcard initSt haltFn accFn transFn).halted (encHState hcard st) = haltFn st := by
  simp [mkHSliceTM, decHState_encHState]

private theorem mkHSliceTM_accept {α : Type} [Fintype α] {s : Nat} (c : Nat)
    (hcard : Fintype.card α ≤ 2 ^ s) (initSt : α) (haltFn : α → Bool) (accFn : α → Bool)
    (transFn : α → TapeSym → Bool → α × HeadMove × Bool × HeadMove) (st : α) :
    (mkHSliceTM c hcard initSt haltFn accFn transFn).accept (encHState hcard st) = accFn st := by
  simp [mkHSliceTM, decHState_encHState]

private theorem mkHSliceTM_step {α : Type} [Fintype α] {s : Nat} (c : Nat)
    (hcard : Fintype.card α ≤ 2 ^ s) (initSt : α) (haltFn : α → Bool) (accFn : α → Bool)
    (transFn : α → TapeSym → Bool → α × HeadMove × Bool × HeadMove)
    (x : Word) (st : α) (hst : haltFn st = false) (inH : Fin (x.length + 2))
    (catH : Fin (max c 1)) (τ : Fin c → Bool) :
    sliceStep (mkHSliceTM c hcard initSt haltFn accFn transFn) x
        ⟨encHState hcard st, inH, catH, τ⟩ =
      let tr := transFn st (readInput x inH.val) (readTapeBit τ catH)
      ⟨encHState hcard tr.1, stepInputHead x.length inH tr.2.1,
        stepBoundedHead c catH tr.2.2.2, writeTapeBit τ catH tr.2.2.1⟩ := by
  have hh : (mkHSliceTM c hcard initSt haltFn accFn transFn).halted (encHState hcard st) = false := by
    rw [mkHSliceTM_halted]; exact hst
  simp only [sliceStep, hh, Bool.false_eq_true, ↓reduceIte]
  simp only [mkHSliceTM, decHState_encHState]

private theorem hsliceExec_add {s c : Nat} (M : ClockedCatSliceTM s c) (x : Word) (t₁ t₂ : Nat)
    (cfg : SliceCatCfg x.length s c) :
    sliceExec M x (t₁ + t₂) cfg = sliceExec M x t₂ (sliceExec M x t₁ cfg) := by
  unfold sliceExec
  rw [Nat.add_comm t₁ t₂, Function.iterate_add_apply]

private theorem hsliceExec_one {s c : Nat} (M : ClockedCatSliceTM s c) (x : Word)
    (cfg : SliceCatCfg x.length s c) :
    sliceExec M x 1 cfg = sliceStep M x cfg := rfl

private theorem hsliceExec_succ {s c : Nat} (M : ClockedCatSliceTM s c) (x : Word) (t : Nat)
    (cfg : SliceCatCfg x.length s c) :
    sliceExec M x (t + 1) cfg = sliceStep M x (sliceExec M x t cfg) := by
  rw [hsliceExec_add, hsliceExec_one]

private def hXorList {α : Type} : List α → (α → Bool) → Bool
  | [], _ => false
  | x :: xs, f => Bool.xor (f x) (hXorList xs f)

private theorem hXorList_append {α : Type} :
    ∀ (l₁ l₂ : List α) (f : α → Bool),
      hXorList (l₁ ++ l₂) f = Bool.xor (hXorList l₁ f) (hXorList l₂ f)
  | [], _, _ => by simp [hXorList]
  | x :: xs, l₂, f => by
      simp only [List.cons_append, hXorList]
      rw [hXorList_append xs l₂ f, Bool.xor_assoc]

private theorem hXorList_false {α : Type} : ∀ (l : List α), hXorList l (fun _ => false) = false
  | [] => rfl
  | _ :: xs => by simp [hXorList, hXorList_false xs]

private theorem hXorList_xor {α : Type} :
    ∀ (l : List α) (f g : α → Bool),
      hXorList l (fun x => Bool.xor (f x) (g x)) = Bool.xor (hXorList l f) (hXorList l g)
  | [], _, _ => rfl
  | x :: xs, f, g => by
      simp only [hXorList, hXorList_xor xs f g]
      cases f x <;> cases g x <;> cases hXorList xs f <;> cases hXorList xs g <;> rfl

private theorem hXorList_single {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (a : α) (b : Bool),
      hXorList l (fun x => if x = a then b else false) = if a ∈ l then b else false
  | [], _, _, _ => by simp [hXorList]
  | x :: xs, hnd, a, b => by
      have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
      have ih := hXorList_single xs hxs_nd a b
      simp only [hXorList, ih]
      by_cases hxa : x = a
      · subst hxa; simp [hx_not]
      · simp [hxa, Ne.symm hxa]

private def hSynd (r : Nat) (v : Fin (2 ^ r - 1) → Bool) : Fin r → Bool :=
  fun k => hXorList (List.finRange (2 ^ r - 1)) (fun j => v j && Nat.testBit (j.val + 1) k.val)

private def hDec (r : Nat) (v : Fin (2 ^ r - 1) → Bool) : Fin (2 ^ r - 1) → Bool :=
  xorVec v (errVec r (hSynd r v))

private def partialHSynd (r : Nat) (v : Fin (2 ^ r - 1) → Bool) (m : Nat) : Fin r → Bool :=
  fun k => hXorList ((List.finRange (2 ^ r - 1)).take m)
    (fun j => v j && Nat.testBit (j.val + 1) k.val)

private theorem partialHSynd_zero (r : Nat) (v : Fin (2 ^ r - 1) → Bool) :
    partialHSynd r v 0 = fun _ => false := rfl

private theorem partialHSynd_succ {r : Nat} (v : Fin (2 ^ r - 1) → Bool)
    {m : Nat} (hm : m < 2 ^ r - 1) :
    partialHSynd r v (m + 1) = fun k =>
      Bool.xor (partialHSynd r v m k) (v ⟨m, hm⟩ && Nat.testBit (m + 1) k.val) := by
  ext k
  simp only [partialHSynd]
  have htake : (List.finRange (2 ^ r - 1)).take (m + 1) =
      (List.finRange (2 ^ r - 1)).take m ++ [⟨m, hm⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hm)]
    simp
  rw [htake, hXorList_append]
  simp [hXorList]

private theorem partialHSynd_full (r : Nat) (v : Fin (2 ^ r - 1) → Bool) :
    partialHSynd r v (2 ^ r - 1) = hSynd r v := by
  ext k
  simp only [partialHSynd, hSynd]
  rw [List.take_of_length_le (by simp)]

private theorem natOfBits_lt_two_pow : ∀ {r : Nat} (s : Fin r → Bool), natOfBits s < 2 ^ r
  | 0, _ => by simp [natOfBits]
  | r + 1, s => by
      have ih := natOfBits_lt_two_pow (fun i : Fin r => s i.succ)
      simp only [natOfBits, pow_succ']
      split_ifs <;> omega

private theorem testBit_natOfBits :
    ∀ {r : Nat} (s : Fin r → Bool) (k : Fin r), Nat.testBit (natOfBits s) k.val = s k
  | 0, _, k => Fin.elim0 k
  | r + 1, s, k => by
      cases k using Fin.cases with
      | zero =>
          simp only [natOfBits, Fin.val_zero, Nat.testBit_zero]
          cases s 0 <;> simp
      | succ j =>
          simp only [natOfBits, Fin.val_succ, Nat.testBit_succ]
          have hdiv : ((if s 0 then 1 else 0) + 2 * natOfBits (fun i : Fin r => s i.succ)) / 2 =
              natOfBits (fun i : Fin r => s i.succ) := by
            split_ifs <;> omega
          rw [hdiv, testBit_natOfBits]

private theorem hSynd_xorVec (r : Nat) (u v : Fin (2 ^ r - 1) → Bool) :
    hSynd r (xorVec u v) = xorVec (hSynd r u) (hSynd r v) := by
  ext k
  simp only [hSynd, xorVec]
  have hfn : (fun j : Fin (2 ^ r - 1) => Bool.xor (u j) (v j) && Nat.testBit (j.val + 1) k.val) =
      fun j => Bool.xor (u j && Nat.testBit (j.val + 1) k.val)
        (v j && Nat.testBit (j.val + 1) k.val) := by
    ext j
    cases u j <;> cases v j <;> cases Nat.testBit (j.val + 1) k.val <;> rfl
  rw [hfn, hXorList_xor]

private theorem hSynd_errVec (r : Nat) (s : Fin r → Bool) :
    hSynd r (errVec r s) = s := by
  ext k
  simp only [hSynd, errVec]
  by_cases hs0 : natOfBits s = 0
  · have hzero : (fun j : Fin (2 ^ r - 1) =>
        decide (j.val + 1 = natOfBits s) && Nat.testBit (j.val + 1) k.val) = fun _ => false := by
      ext j; simp [hs0]
    rw [hzero, hXorList_false, ← testBit_natOfBits s k, hs0]
    simp
  · have hlt : natOfBits s - 1 < 2 ^ r - 1 := by have := natOfBits_lt_two_pow s; omega
    let j₀ : Fin (2 ^ r - 1) := ⟨natOfBits s - 1, hlt⟩
    have hfun : (fun j : Fin (2 ^ r - 1) =>
        decide (j.val + 1 = natOfBits s) && Nat.testBit (j.val + 1) k.val) =
        fun j => if j = j₀ then Nat.testBit (natOfBits s) k.val else false := by
      ext j
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        have hjv : j₀.val + 1 = natOfBits s := by simp [j₀]; omega
        simp [hjv]
      · have hjne : j.val + 1 ≠ natOfBits s := by
          intro h; exact hjj₀ (Fin.ext (by simp [j₀]; omega))
        simp [hjj₀, hjne]
    rw [hfun, hXorList_single _ (List.nodup_finRange _)]
    simp [List.mem_finRange, testBit_natOfBits]

private theorem xorVec_self' {m : Nat} (a : Fin m → Bool) : xorVec a a = fun _ => false :=
  funext fun i => by simp [xorVec]

private theorem xorVec_xor_right' {m : Nat} (a b : Fin m → Bool) : xorVec (xorVec a b) b = a := by
  ext i
  simp only [xorVec]
  cases a i <;> cases b i <;> rfl

private theorem hSynd_hDec (r : Nat) (v : Fin (2 ^ r - 1) → Bool) :
    hSynd r (hDec r v) = fun _ => false := by
  rw [hDec, hSynd_xorVec, hSynd_errVec, xorVec_self']

private theorem hDec_xor_errVec (r : Nat) (v : Fin (2 ^ r - 1) → Bool) (s : Fin r → Bool) :
    let w := xorVec (hDec r v) (errVec r s)
    hSynd r w = s ∧ hDec r w = hDec r v := by
  dsimp only
  have hsyn : hSynd r (xorVec (hDec r v) (errVec r s)) = s := by
    rw [hSynd_xorVec, hSynd_hDec, hSynd_errVec]
    exact funext fun k => Bool.false_xor (s k)
  refine ⟨hsyn, ?_⟩
  rw [hDec, hsyn, xorVec_xor_right']

private def flipOneBit {m : Nat} (v : Fin m → Bool) (j₀ : Fin m) : Fin m → Bool :=
  fun j => if j = j₀ then !v j₀ else v j

private theorem flipOneBit_eq_xor_errVec {r : Nat} (v : Fin (2 ^ r - 1) → Bool)
    (s : Fin r → Bool) (hne : natOfBits s ≠ 0) :
    let j₀ : Fin (2 ^ r - 1) := ⟨natOfBits s - 1, by
      have hlt := natOfBits_lt_two_pow s; omega⟩
    xorVec v (errVec r s) = flipOneBit v j₀ := by
  intro j₀
  ext j
  simp only [xorVec, errVec, flipOneBit]
  by_cases hj : j = j₀
  · subst hj
    have hv : j₀.val + 1 = natOfBits s := by simp [j₀]; omega
    simp [hv]
  · have hne' : j.val + 1 ≠ natOfBits s := by
      intro h; exact hj (Fin.ext (by simp [j₀]; omega))
    simp [hj, hne']

private theorem xorVec_errVec_zero_eq {r : Nat} (v : Fin (2 ^ r - 1) → Bool)
    (s : Fin r → Bool) (h0 : natOfBits s = 0) :
    xorVec v (errVec r s) = v := by
  ext j
  simp [xorVec, errVec, h0]

private theorem xorVec_cancel_both {r : Nat} (u : Fin (2 ^ r - 1) → Bool) (s₁ s₂ : Fin r → Bool) :
    xorVec (xorVec (xorVec u (errVec r s₁)) (errVec r s₁)) (errVec r s₂) =
      xorVec u (errVec r s₂) := by
  ext j
  simp only [xorVec]
  cases u j <;> cases errVec r s₁ j <;> cases errVec r s₂ j <;> rfl

private theorem hammingDist_hDec_le_one (r : Nat) (v : Fin (2 ^ r - 1) → Bool) :
    hammingDist (hDec r v) v ≤ 1 := by
  by_cases hs0 : natOfBits (hSynd r v) = 0
  · rw [hDec, xorVec_errVec_zero_eq v _ hs0, hammingDist_self]
    exact Nat.zero_le 1
  · let j₀ : Fin (2 ^ r - 1) := ⟨natOfBits (hSynd r v) - 1, by
      have := natOfBits_lt_two_pow (hSynd r v); omega⟩
    have hfl : hDec r v = flipOneBit v j₀ :=
      flipOneBit_eq_xor_errVec v (hSynd r v) hs0
    have hsub : (Finset.univ.filter fun j : Fin (2 ^ r - 1) => hDec r v j ≠ v j) ⊆ {j₀} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfl, flipOneBit] at hj
      by_cases heq : j = j₀
      · exact Finset.mem_singleton.mpr heq
      · simp [heq] at hj
    exact le_trans (Finset.card_le_card hsub) (by simp)

/-! ## Section 2: Clean/Catalytic State Splitting for `ClockedCatTM` -/

private def hBase {C e r : Nat} (τ : Fin (C + e * (2 ^ r - 1)) → Bool) : Fin C → Bool :=
  fun i => τ ⟨i.val, by omega⟩

private def hBlk {C e r : Nat} (τ : Fin (C + e * (2 ^ r - 1)) → Bool) (blk : Fin e) :
    Fin (2 ^ r - 1) → Bool :=
  fun j => τ ⟨C + blk.val * (2 ^ r - 1) + j.val, by
    have hb := blk.isLt; have hj := j.isLt
    have hmul : blk.val * (2 ^ r - 1) + j.val < e * (2 ^ r - 1) := by
      calc blk.val * (2 ^ r - 1) + j.val < blk.val * (2 ^ r - 1) + (2 ^ r - 1) := by omega
        _ = (blk.val + 1) * (2 ^ r - 1) := by ring
        _ ≤ e * (2 ^ r - 1) := Nat.mul_le_mul_right _ hb
    omega⟩

private def hJoin {C e r : Nat} (σ_c : Fin C → Bool)
    (σ_b : Fin e → Fin (2 ^ r - 1) → Bool) : Fin (C + e * (2 ^ r - 1)) → Bool :=
  fun k =>
    if hk : k.val < C then σ_c ⟨k.val, hk⟩
    else if hB : 2 ^ r - 1 = 0 then false
    else
      let off := k.val - C
      have hlt : off / (2 ^ r - 1) < e :=
        (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hB)).mpr (by have := k.isLt; omega)
      σ_b ⟨off / (2 ^ r - 1), hlt⟩ ⟨off % (2 ^ r - 1), Nat.mod_lt _ (Nat.pos_of_ne_zero hB)⟩

private theorem hBase_hJoin {C e r : Nat} (σ_c : Fin C → Bool)
    (σ_b : Fin e → Fin (2 ^ r - 1) → Bool) : hBase (hJoin σ_c σ_b) = σ_c := by
  ext i; simp [hBase, hJoin, i.isLt]

private theorem hBlk_hJoin {C e r : Nat} (σ_c : Fin C → Bool)
    (σ_b : Fin e → Fin (2 ^ r - 1) → Bool) (blk : Fin e) :
    hBlk (hJoin σ_c σ_b) blk = σ_b blk := by
  ext j
  have hB : 2 ^ r - 1 ≠ 0 := by intro h; rw [h] at j; exact Fin.elim0 j
  have hge : ¬ (C + blk.val * (2 ^ r - 1) + j.val < C) := by omega
  have hsub : C + blk.val * (2 ^ r - 1) + j.val - C = j.val + (2 ^ r - 1) * blk.val := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring
  have hdiv : (C + blk.val * (2 ^ r - 1) + j.val - C) / (2 ^ r - 1) = blk.val := by
    rw [hsub, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hB), Nat.div_eq_of_lt j.isLt, zero_add]
  have hmod : (C + blk.val * (2 ^ r - 1) + j.val - C) % (2 ^ r - 1) = j.val := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  simp only [hBlk, hJoin, dite_eq_right hge, hB, ↓reduceDIte]
  exact congrArg₂ σ_b (Fin.ext hdiv) (Fin.ext hmod)

private theorem writeTapeBit_hJoin_base {C e r : Nat} (hcPos : 0 < C)
    (σ_c : Fin C → Bool) (σ_b : Fin e → Fin (2 ^ r - 1) → Bool)
    (cH : Fin (max C 1)) (b : Bool) :
    writeTapeBit (hJoin σ_c σ_b) ⟨cH.val, by have := cH.isLt; omega⟩ b =
      hJoin (writeTapeBit σ_c cH b) σ_b := by
  have hcLt : cH.val < C := by have := cH.isLt; omega
  have hcbLt : cH.val < C + e * (2 ^ r - 1) := by omega
  rw [writeTapeBit_eq, writeTapeBit_eq]
  ext k
  by_cases hk : k.val < C
  · simp [hJoin, hk]
  · have hne : k.val ≠ cH.val := by omega
    simp [hJoin, hk, hne]

private theorem writeTapeBit_hJoin_blk {C e r : Nat} (σ_c : Fin C → Bool)
    (σ_b : Fin e → Fin (2 ^ r - 1) → Bool) (blk : Fin e) (j : Fin (2 ^ r - 1)) (b : Bool) :
    let idx := C + blk.val * (2 ^ r - 1) + j.val
    have hidx : idx < C + e * (2 ^ r - 1) := by
      have hb := blk.isLt; have hj := j.isLt
      have hmul : blk.val * (2 ^ r - 1) + j.val < e * (2 ^ r - 1) := by
        calc blk.val * (2 ^ r - 1) + j.val < blk.val * (2 ^ r - 1) + (2 ^ r - 1) := by omega
          _ = (blk.val + 1) * (2 ^ r - 1) := by ring
          _ ≤ e * (2 ^ r - 1) := Nat.mul_le_mul_right _ hb
      omega
    writeTapeBit (hJoin σ_c σ_b) ⟨idx, by omega⟩ b =
      hJoin σ_c (fun blk' => if blk' = blk then
        fun j' => if j' = j then b else σ_b blk j' else σ_b blk') := by
  intro idx hidx
  have hB : 2 ^ r - 1 ≠ 0 := by intro h; rw [h] at j; exact Fin.elim0 j
  rw [writeTapeBit_eq]
  ext k
  by_cases hk : k.val < C
  · have hne : k.val ≠ idx := by dsimp only [idx]; omega
    simp [hJoin, hk, hne]
  · simp only [hJoin, dite_eq_right hk, hB, ↓reduceDIte]
    have hdiv_lt : (k.val - C) / (2 ^ r - 1) < e :=
      (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hB)).mpr (by have := k.isLt; omega)
    by_cases heq : k.val = idx
    · simp only [heq]
      have hsub : idx - C = j.val + (2 ^ r - 1) * blk.val := by
        dsimp only [idx]; rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring
      have hdv : (idx - C) / (2 ^ r - 1) = blk.val := by
        rw [hsub, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hB), Nat.div_eq_of_lt j.isLt, zero_add]
      have hmd : (idx - C) % (2 ^ r - 1) = j.val := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      have hdiv_lt' : (idx - C) / (2 ^ r - 1) < e := heq ▸ hdiv_lt
      have hblk_eq : (⟨(idx - C) / (2 ^ r - 1), hdiv_lt'⟩ : Fin e) = blk := Fin.ext hdv
      have hj_eq : (⟨(idx - C) % (2 ^ r - 1), Nat.mod_lt _ (Nat.pos_of_ne_zero hB)⟩ : Fin (2 ^ r - 1)) = j :=
        Fin.ext hmd
      simp [hblk_eq, hj_eq]
    · have hne_pair : ¬ ((k.val - C) / (2 ^ r - 1) = blk.val ∧ (k.val - C) % (2 ^ r - 1) = j.val) := by
        rintro ⟨hdv, hmd⟩
        have hdm := Nat.div_add_mod (k.val - C) (2 ^ r - 1)
        rw [hdv, hmd] at hdm
        apply heq
        dsimp only [idx]
        rw [mul_comm (2 ^ r - 1)] at hdm
        omega
      by_cases hblk_eq : (⟨(k.val - C) / (2 ^ r - 1), hdiv_lt⟩ : Fin e) = blk
      · have hmd_ne : (⟨(k.val - C) % (2 ^ r - 1), Nat.mod_lt _ (Nat.pos_of_ne_zero hB)⟩ : Fin (2 ^ r - 1)) ≠ j :=
          fun hj_eq => hne_pair ⟨congrArg Fin.val hblk_eq, congrArg Fin.val hj_eq⟩
        simp [heq, hblk_eq, hmd_ne]
      · simp [heq, hblk_eq]

private theorem hammingDist_hJoin_blocks_le_one {C e r : Nat}
    (τ : Fin (C + e * (2 ^ r - 1)) → Bool)
    (σ_b : Fin e → Fin (2 ^ r - 1) → Bool)
    (hblk : ∀ blk : Fin e, hammingDist (σ_b blk) (hBlk τ blk) ≤ 1) :
    hammingDist (hJoin (hBase τ) σ_b) τ ≤ e := by
  classical
  let diffBlk : Fin e → Finset (Fin (C + e * (2 ^ r - 1))) := fun blk =>
    Finset.univ.filter fun k =>
      C ≤ k.val ∧ (k.val - C) / (2 ^ r - 1) = blk.val ∧ hJoin (hBase τ) σ_b k ≠ τ k
  have hsub : (Finset.univ.filter fun k : Fin (C + e * (2 ^ r - 1)) =>
      hJoin (hBase τ) σ_b k ≠ τ k) ⊆ Finset.univ.biUnion diffBlk := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, diffBlk] at hk ⊢
    by_cases hkc : k.val < C
    · exact absurd (by simp [hJoin, hBase, hkc]) hk
    · have hB0 : 0 < 2 ^ r - 1 := by
        by_contra h0
        have hBz : 2 ^ r - 1 = 0 := by omega
        have hklt := k.isLt
        have hc : C + e * (2 ^ r - 1) = C := by rw [hBz, Nat.mul_zero, Nat.add_zero]
        omega
      have hdiv_lt : (k.val - C) / (2 ^ r - 1) < e :=
        (Nat.div_lt_iff_lt_mul hB0).mpr (by have := k.isLt; omega)
      exact ⟨⟨(k.val - C) / (2 ^ r - 1), hdiv_lt⟩, by omega, rfl, hk⟩
  have hcard : ∀ blk : Fin e, (diffBlk blk).card ≤ hammingDist (σ_b blk) (hBlk τ blk) := by
    intro blk
    by_cases hB : 2 ^ r - 1 = 0
    · have hempty : diffBlk blk = ∅ := by
        ext k
        simp only [diffBlk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hge _ _
        have hklt := k.isLt
        have hc : C + e * (2 ^ r - 1) = C := by rw [hB, Nat.mul_zero, Nat.add_zero]
        omega
      simp [hempty]
    · have hB0 : 0 < 2 ^ r - 1 := Nat.pos_of_ne_zero hB
      let emb : Fin (2 ^ r - 1) → Fin (C + e * (2 ^ r - 1)) := fun j =>
        ⟨C + blk.val * (2 ^ r - 1) + j.val, by
          have hb := blk.isLt; have hj := j.isLt
          have hmul : blk.val * (2 ^ r - 1) + j.val < e * (2 ^ r - 1) := by
            calc blk.val * (2 ^ r - 1) + j.val < blk.val * (2 ^ r - 1) + (2 ^ r - 1) := by omega
              _ = (blk.val + 1) * (2 ^ r - 1) := by ring
              _ ≤ e * (2 ^ r - 1) := Nat.mul_le_mul_right _ hb
          omega⟩
      have hsub_b : diffBlk blk ⊆
          (Finset.univ.filter fun j : Fin (2 ^ r - 1) => σ_b blk j ≠ hBlk τ blk j).image emb := by
        intro k hk
        simp only [diffBlk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb] at hk ⊢
        obtain ⟨hge, hdiv, hne⟩ := hk
        have hnc : ¬ (k.val < C) := by omega
        have hdiv_lt : (k.val - C) / (2 ^ r - 1) < e :=
          (Nat.div_lt_iff_lt_mul hB0).mpr (by have := k.isLt; omega)
        have hblk_eq : (⟨(k.val - C) / (2 ^ r - 1), hdiv_lt⟩ : Fin e) = blk := Fin.ext hdiv
        let j : Fin (2 ^ r - 1) := ⟨(k.val - C) % (2 ^ r - 1), Nat.mod_lt _ hB0⟩
        have hdm := Nat.div_add_mod (k.val - C) (2 ^ r - 1)
        have hdiv_add : C + blk.val * (2 ^ r - 1) + j.val = k.val := by
          dsimp only [j]
          rw [mul_comm (2 ^ r - 1), hdiv] at hdm
          omega
        refine ⟨j, ?_, Fin.ext hdiv_add⟩
        · simp only [hJoin, dite_eq_right hnc, hB, ↓reduceDIte] at hne
          rw [hblk_eq] at hne
          have hblk_eq_k : hBlk τ blk j = τ k := by
            simp only [hBlk]
            exact congrArg τ (Fin.ext hdiv_add)
          rw [← hblk_eq_k] at hne
          exact hne
      exact le_trans (Finset.card_le_card hsub_b) Finset.card_image_le
  calc hammingDist (hJoin (hBase τ) σ_b) τ
      ≤ (Finset.univ.biUnion diffBlk).card := Finset.card_le_card hsub
    _ ≤ ∑ blk : Fin e, (diffBlk blk).card := Finset.card_biUnion_le
    _ ≤ ∑ blk : Fin e, hammingDist (σ_b blk) (hBlk τ blk) := Finset.sum_le_sum fun blk _ => hcard blk
    _ ≤ ∑ _blk : Fin e, 1 := Finset.sum_le_sum fun blk _ => hblk blk
    _ = e := by simp

private def encodeWorkBlocks {S e r : Nat} (w : Fin S → Bool) : Fin e → Fin r → Bool :=
  fun blk off => if h : blk.val * r + off.val < S then w ⟨blk.val * r + off.val, h⟩ else false

private theorem encodeWorkBlocks_readTapeBit {S e r : Nat} (hr : 1 ≤ r) (hSe : S ≤ e * r)
    (w : Fin S → Bool) (wH : Fin (max S 1)) :
    readTapeBit w wH =
      if h : wH.val < S then
        encodeWorkBlocks (e := e) w
          ⟨wH.val / r, (Nat.div_lt_iff_lt_mul hr).mpr (lt_of_lt_of_le h hSe)⟩
          ⟨wH.val % r, Nat.mod_lt _ hr⟩
      else false := by
  by_cases h : wH.val < S
  · simp only [readTapeBit, h, ↓reduceDIte, encodeWorkBlocks]
    have hdm : wH.val / r * r + wH.val % r = wH.val := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    simp only [hdm, h, ↓reduceDIte]
  · simp [readTapeBit, h]

private theorem encodeWorkBlocks_writeTapeBit {S e r : Nat} (hr : 1 ≤ r) (hSe : S ≤ e * r)
    (w : Fin S → Bool) (wH : Fin (max S 1)) (b : Bool) (h : wH.val < S) :
    let blk₀ : Fin e :=
      ⟨wH.val / r, (Nat.div_lt_iff_lt_mul hr).mpr (lt_of_lt_of_le h hSe)⟩
    let off₀ : Fin r := ⟨wH.val % r, Nat.mod_lt _ hr⟩
    encodeWorkBlocks (e := e) (writeTapeBit w wH b) = fun blk =>
      if blk = blk₀ then fun off => if off = off₀ then b else encodeWorkBlocks w blk₀ off
      else encodeWorkBlocks w blk := by
  intro blk₀ off₀
  ext blk off
  by_cases hblk : blk = blk₀
  · subst hblk
    by_cases hoff : off = off₀
    · subst hoff
      have hdm : blk₀.val * r + off₀.val = wH.val := by
        dsimp only [blk₀, off₀]; rw [Nat.mul_comm, Nat.div_add_mod]
      simp [encodeWorkBlocks, hdm, h, writeTapeBit_eq]
    · have hdm_ne : blk₀.val * r + off.val ≠ wH.val := by
        intro heq
        have hdm : wH.val = blk₀.val * r + off.val := heq.symm
        apply hoff
        apply Fin.ext
        dsimp only [off₀]
        rw [hdm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt off.isLt]
      by_cases hlt : blk₀.val * r + off.val < S
      · simp [encodeWorkBlocks, hlt, writeTapeBit_eq, hdm_ne, hoff]
      · simp [encodeWorkBlocks, hlt, hoff]
  · by_cases hlt : blk.val * r + off.val < S
    · have hne : blk.val * r + off.val ≠ wH.val := by
        intro heq
        apply hblk
        apply Fin.ext
        dsimp only [blk₀]
        rw [← heq, add_comm (blk.val * r), mul_comm blk.val r, Nat.add_mul_div_left _ _ hr,
          Nat.div_eq_of_lt off.isLt, Nat.zero_add]
      simp [encodeWorkBlocks, hlt, writeTapeBit_eq, hne, hblk]
    · simp [encodeWorkBlocks, hlt, hblk]

/-! ## Section 3: Explicit Local `[2^r - 1, 2^r - 1 - r, 3]` Hamming-Block Simulator -/

private inductive HammingJob (Q S C e r : Nat) : Type where
  | initBlk (blk : Fin e)
  | initFlip (blk : Fin e) (tgt : Fin (2 ^ r - 1))
  | simRead (q : Fin Q) (wH : Fin (max S 1)) (cH : Fin (max C 1))
  | simAtCat (q : Fin Q) (wH : Fin (max S 1)) (cH : Fin (max C 1)) (s : Fin r → Bool)
  | simFlip1 (q : Fin Q) (wH : Fin (max S 1)) (cH : Fin (max C 1))
      (blk : Fin e) (sOld sNew : Fin r → Bool)
  | simFlip2 (q : Fin Q) (wH : Fin (max S 1)) (cH : Fin (max C 1))
      (blk : Fin e) (sNew : Fin r → Bool)
  | haltBlk (acc : Bool) (blk : Fin e)
  | haltFlip (acc : Bool) (blk : Fin e) (tgt : Fin (2 ^ r - 1))
  deriving DecidableEq

private inductive HammingPhase (Q S C e r : Nat) : Type where
  | seek (cur : Fin (C + e * (2 ^ r - 1))) (job : HammingJob Q S C e r)
  | initSweep (blk : Fin e) (j : Fin (2 ^ r - 1)) (s : Fin r → Bool)
  | simSweep (q : Fin Q) (wH : Fin (max S 1)) (cH : Fin (max C 1)) (j : Fin (2 ^ r - 1)) (s : Fin r → Bool)
  | simStep (q : Fin Q) (wH : Fin (max S 1)) (cH : Fin (max C 1)) (s : Fin r → Bool)
  | haltSweep (acc : Bool) (blk : Fin e) (j : Fin (2 ^ r - 1)) (s : Fin r → Bool)
  | done (acc : Bool)
  deriving DecidableEq

private def hammingJobEquiv (Q S C e r : Nat) :
    HammingJob Q S C e r ≃
      Fin e ⊕ (Fin e × Fin (2 ^ r - 1)) ⊕
      (Fin Q × Fin (max S 1) × Fin (max C 1)) ⊕
      (Fin Q × Fin (max S 1) × Fin (max C 1) × (Fin r → Bool)) ⊕
      (Fin Q × Fin (max S 1) × Fin (max C 1) × Fin e × (Fin r → Bool) × (Fin r → Bool)) ⊕
      (Fin Q × Fin (max S 1) × Fin (max C 1) × Fin e × (Fin r → Bool)) ⊕
      (Bool × Fin e) ⊕ (Bool × Fin e × Fin (2 ^ r - 1)) where
  toFun
    | .initBlk blk => .inl blk
    | .initFlip blk tgt => .inr (.inl (blk, tgt))
    | .simRead q wH cH => .inr (.inr (.inl (q, wH, cH)))
    | .simAtCat q wH cH s => .inr (.inr (.inr (.inl (q, wH, cH, s))))
    | .simFlip1 q wH cH blk s1 s2 => .inr (.inr (.inr (.inr (.inl (q, wH, cH, blk, s1, s2)))))
    | .simFlip2 q wH cH blk s2 => .inr (.inr (.inr (.inr (.inr (.inl (q, wH, cH, blk, s2))))))
    | .haltBlk acc blk => .inr (.inr (.inr (.inr (.inr (.inr (.inl (acc, blk)))))))
    | .haltFlip acc blk tgt => .inr (.inr (.inr (.inr (.inr (.inr (.inr (acc, blk, tgt)))))))
  invFun
    | .inl blk => .initBlk blk
    | .inr (.inl (blk, tgt)) => .initFlip blk tgt
    | .inr (.inr (.inl (q, wH, cH))) => .simRead q wH cH
    | .inr (.inr (.inr (.inl (q, wH, cH, s)))) => .simAtCat q wH cH s
    | .inr (.inr (.inr (.inr (.inl (q, wH, cH, blk, s1, s2))))) => .simFlip1 q wH cH blk s1 s2
    | .inr (.inr (.inr (.inr (.inr (.inl (q, wH, cH, blk, s2)))))) => .simFlip2 q wH cH blk s2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (acc, blk))))))) => .haltBlk acc blk
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (acc, blk, tgt))))))) => .haltFlip acc blk tgt
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

private noncomputable instance hammingJobFintype (Q S C e r : Nat) :
    Fintype (HammingJob Q S C e r) :=
  Fintype.ofEquiv _ (hammingJobEquiv Q S C e r).symm

private def hammingPhaseEquiv (Q S C e r : Nat) :
    HammingPhase Q S C e r ≃
      (Fin (C + e * (2 ^ r - 1)) × HammingJob Q S C e r) ⊕
      (Fin e × Fin (2 ^ r - 1) × (Fin r → Bool)) ⊕
      (Fin Q × Fin (max S 1) × Fin (max C 1) × Fin (2 ^ r - 1) × (Fin r → Bool)) ⊕
      (Fin Q × Fin (max S 1) × Fin (max C 1) × (Fin r → Bool)) ⊕
      (Bool × Fin e × Fin (2 ^ r - 1) × (Fin r → Bool)) ⊕ Bool where
  toFun
    | .seek cur job => .inl (cur, job)
    | .initSweep blk j s => .inr (.inl (blk, j, s))
    | .simSweep q wH cH j s => .inr (.inr (.inl (q, wH, cH, j, s)))
    | .simStep q wH cH s => .inr (.inr (.inr (.inl (q, wH, cH, s))))
    | .haltSweep acc blk j s => .inr (.inr (.inr (.inr (.inl (acc, blk, j, s)))))
    | .done acc => .inr (.inr (.inr (.inr (.inr acc))))
  invFun
    | .inl (cur, job) => .seek cur job
    | .inr (.inl (blk, j, s)) => .initSweep blk j s
    | .inr (.inr (.inl (q, wH, cH, j, s))) => .simSweep q wH cH j s
    | .inr (.inr (.inr (.inl (q, wH, cH, s)))) => .simStep q wH cH s
    | .inr (.inr (.inr (.inr (.inl (acc, blk, j, s))))) => .haltSweep acc blk j s
    | .inr (.inr (.inr (.inr (.inr acc)))) => .done acc
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | _ | _ <;> rfl

private noncomputable instance hammingPhaseFintype (Q S C e r : Nat) :
    Fintype (HammingPhase Q S C e r) :=
  Fintype.ofEquiv _ (hammingPhaseEquiv Q S C e r).symm

private theorem card_hammingPhase_le {Q S C e r : Nat} (hQ : 1 ≤ Q) (he : 1 ≤ e) (hr : 1 ≤ r) :
    let B := 2 ^ r - 1
    let cTot := C + e * B
    let s' := Nat.clog 2 Q + Nat.clog 2 (max S 1) + Nat.clog 2 (max C 1) +
      Nat.clog 2 e + Nat.clog 2 cTot + 3 * r + 5
    Fintype.card (HammingPhase Q S C e r) ≤ 2 ^ s' := by
  intro B cTot s'
  have hB_pos : 1 ≤ B := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    dsimp only [B]; omega
  have hB_le : B ≤ 2 ^ r := Nat.sub_le _ _
  have hcTot_pos : 1 ≤ cTot := by dsimp only [cTot]; nlinarith
  have hS_pos : 1 ≤ max S 1 := le_max_right _ _
  have hC_pos : 1 ≤ max C 1 := le_max_right _ _
  have hpow2 : ∀ m, 1 ≤ 2 ^ m := fun m => Nat.one_le_two_pow
  let A := Q * max S 1 * max C 1
  have hA_pos : 1 ≤ A := Nat.mul_pos (Nat.mul_pos hQ hS_pos) hC_pos
  have hP2r : 1 ≤ 2 ^ (2 * r) := hpow2 _
  have hPr : 1 ≤ 2 ^ r := hpow2 _
  have hAP_pos : 1 ≤ A * e * 2 ^ (2 * r) := Nat.mul_pos (Nat.mul_pos hA_pos he) hP2r
  let N := A * e * 2 ^ (2 * r) * 2 ^ r
  have hN_pos : 1 ≤ N := Nat.mul_pos hAP_pos hPr
  have h_e : e ≤ N := by
    calc e ≤ A * e := Nat.le_mul_of_pos_left _ hA_pos
      _ ≤ A * e * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ hP2r
      _ ≤ N := Nat.le_mul_of_pos_right _ hPr
  have h_A : A ≤ N := by
    calc A ≤ A * e := Nat.le_mul_of_pos_right _ he
      _ ≤ A * e * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ hP2r
      _ ≤ N := Nat.le_mul_of_pos_right _ hPr
  have h_Ar : A * 2 ^ r ≤ N := by
    calc A * 2 ^ r ≤ (A * e * 2 ^ (2 * r)) * 2 ^ r := by
          gcongr
          calc A ≤ A * e := Nat.le_mul_of_pos_right A he
            _ ≤ A * e * 2 ^ (2 * r) := Nat.le_mul_of_pos_right (A * e) hP2r
      _ = N := rfl
  have h_Aer : A * e * 2 ^ r ≤ N := by
    calc A * e * 2 ^ r ≤ (A * e * 2 ^ (2 * r)) * 2 ^ r :=
          Nat.mul_le_mul_right (2 ^ r) (Nat.le_mul_of_pos_right (A * e) hP2r)
      _ = N := rfl
  have h_Ae2r : A * e * 2 ^ (2 * r) ≤ N := Nat.le_mul_of_pos_right _ hPr
  have h_A2r : A * (2 ^ r * 2 ^ r) ≤ N := by
    have hsq : 2 ^ r * 2 ^ r = 2 ^ (2 * r) := by rw [← pow_add, Nat.two_mul]
    rw [hsq]
    calc A * 2 ^ (2 * r) ≤ (A * e) * 2 ^ (2 * r) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ he)
      _ ≤ N := Nat.le_mul_of_pos_right _ hPr
  have h_eB : e * B ≤ N := by
    calc e * B ≤ e * 2 ^ r := Nat.mul_le_mul_left _ hB_le
      _ ≤ (A * e * 2 ^ (2 * r)) * 2 ^ r := Nat.mul_le_mul_right _ (by
          calc e ≤ A * e := Nat.le_mul_of_pos_left _ hA_pos
            _ ≤ A * e * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ hP2r)
      _ = N := rfl
  have hJob : Fintype.card (HammingJob Q S C e r) ≤ 10 * N := by
    rw [Fintype.card_congr (hammingJobEquiv Q S C e r)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool]
    have hAe2r_eq : Q * (max S 1 * (max C 1 * (e * (2 ^ r * 2 ^ r)))) = A * e * 2 ^ (2 * r) := by
      have hsq : 2 ^ r * 2 ^ r = 2 ^ (2 * r) := by rw [← pow_add, Nat.two_mul]
      dsimp only [A]; rw [hsq]; ring
    have hAer_eq : Q * (max S 1 * (max C 1 * (e * 2 ^ r))) = A * e * 2 ^ r := by
      dsimp only [A]; ring
    have hAr_eq : Q * (max S 1 * (max C 1 * 2 ^ r)) = A * 2 ^ r := by dsimp only [A]; ring
    have hA_eq : Q * (max S 1 * max C 1) = A := by dsimp only [A]; ring
    dsimp only [B] at h_eB
    rw [hAe2r_eq, hAer_eq, hAr_eq, hA_eq]
    omega
  have hPhase : Fintype.card (HammingPhase Q S C e r) ≤ 32 * (cTot * N) := by
    rw [Fintype.card_congr (hammingPhaseEquiv Q S C e r)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool]
    have hA_Br_eq : Q * (max S 1 * (max C 1 * ((2 ^ r - 1) * 2 ^ r))) = A * (B * 2 ^ r) := by
      dsimp only [A, B]; ring
    have hAr_eq : Q * (max S 1 * (max C 1 * 2 ^ r)) = A * 2 ^ r := by dsimp only [A]; ring
    dsimp only [B, cTot] at hA_Br_eq ⊢
    rw [hA_Br_eq, hAr_eq]
    have hA : cTot * Fintype.card (HammingJob Q S C e r) ≤ 10 * (cTot * N) := by
      calc cTot * Fintype.card (HammingJob Q S C e r) ≤ cTot * (10 * N) := Nat.mul_le_mul_left _ hJob
        _ = 10 * (cTot * N) := by ring
    have heB_le : e * B ≤ cTot := by dsimp only [cTot]; omega
    have hB1 : e * (B * 2 ^ r) ≤ cTot * N := by
      have hrN : 2 ^ r ≤ N := by
        calc 2 ^ r = 1 * 2 ^ r := (one_mul _).symm
          _ ≤ (A * e * 2 ^ (2 * r)) * 2 ^ r := Nat.mul_le_mul_right _ hAP_pos
          _ = N := rfl
      calc e * (B * 2 ^ r) = (e * B) * 2 ^ r := by ring
        _ ≤ cTot * N := Nat.mul_le_mul heB_le hrN
    have hC1 : A * (B * 2 ^ r) ≤ cTot * N := by
      have hAB : A * (B * 2 ^ r) ≤ N := by
        calc A * (B * 2 ^ r) ≤ A * (2 ^ r * 2 ^ r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB_le)
          _ ≤ N := h_A2r
      exact le_trans hAB (Nat.le_mul_of_pos_left _ hcTot_pos)
    have hD1 : A * 2 ^ r ≤ cTot * N := le_trans h_Ar (Nat.le_mul_of_pos_left _ hcTot_pos)
    have hE1 : 2 * (e * (B * 2 ^ r)) ≤ 2 * (cTot * N) := Nat.mul_le_mul_left _ hB1
    have hF1 : 2 ≤ 2 * (cTot * N) := by
      have : 1 ≤ cTot * N := Nat.mul_pos hcTot_pos hN_pos
      omega
    dsimp only [B, cTot] at hA hB1 hC1 hD1 hE1 hF1
    omega
  have hQ_pow : Q ≤ 2 ^ Nat.clog 2 Q := Nat.le_pow_clog (by decide) Q
  have hS_pow : max S 1 ≤ 2 ^ Nat.clog 2 (max S 1) := Nat.le_pow_clog (by decide) _
  have hC_pow : max C 1 ≤ 2 ^ Nat.clog 2 (max C 1) := Nat.le_pow_clog (by decide) _
  have he_pow : e ≤ 2 ^ Nat.clog 2 e := Nat.le_pow_clog (by decide) e
  have hcT_pow : cTot ≤ 2 ^ Nat.clog 2 cTot := Nat.le_pow_clog (by decide) cTot
  have hN_le : cTot * N ≤
      2 ^ (Nat.clog 2 Q + Nat.clog 2 (max S 1) + Nat.clog 2 (max C 1) +
        Nat.clog 2 e + Nat.clog 2 cTot + 3 * r) := by
    dsimp only [N, A]
    calc cTot * (Q * max S 1 * max C 1 * e * 2 ^ (2 * r) * 2 ^ r)
        ≤ 2 ^ Nat.clog 2 cTot * (2 ^ Nat.clog 2 Q * 2 ^ Nat.clog 2 (max S 1) *
            2 ^ Nat.clog 2 (max C 1) * 2 ^ Nat.clog 2 e * 2 ^ (2 * r) * 2 ^ r) := by
          gcongr
      _ = 2 ^ (Nat.clog 2 Q + Nat.clog 2 (max S 1) + Nat.clog 2 (max C 1) +
            Nat.clog 2 e + Nat.clog 2 cTot + 3 * r) := by
          simp only [← pow_add]
          congr 1
          ring
  have h32 : (32 : Nat) ≤ 2 ^ 5 := by decide
  calc Fintype.card (HammingPhase Q S C e r)
      ≤ 32 * (cTot * N) := hPhase
    _ ≤ 2 ^ 5 * 2 ^ (Nat.clog 2 Q + Nat.clog 2 (max S 1) + Nat.clog 2 (max C 1) +
          Nat.clog 2 e + Nat.clog 2 cTot + 3 * r) := Nat.mul_le_mul h32 hN_le
    _ = 2 ^ s' := by rw [← pow_add]; congr 1; dsimp only [s']; ring

private def blkCoord {C e r : Nat} (blk : Fin e) (j : Fin (2 ^ r - 1)) :
    Fin (C + e * (2 ^ r - 1)) :=
  ⟨C + blk.val * (2 ^ r - 1) + j.val, by
    have hb := blk.isLt; have hj := j.isLt
    have hmul : blk.val * (2 ^ r - 1) + j.val < e * (2 ^ r - 1) := by
      calc blk.val * (2 ^ r - 1) + j.val < blk.val * (2 ^ r - 1) + (2 ^ r - 1) := by omega
        _ = (blk.val + 1) * (2 ^ r - 1) := by ring
        _ ≤ e * (2 ^ r - 1) := Nat.mul_le_mul_right _ hb
    omega⟩

private def wHBlock {S e r : Nat} (hr : 1 ≤ r) (hSe : S ≤ e * r)
    (he : 1 ≤ e) (wH : Fin (max S 1)) : Fin e :=
  if h : wH.val < S then
    ⟨wH.val / r, (Nat.div_lt_iff_lt_mul hr).mpr (lt_of_lt_of_le h hSe)⟩
  else ⟨0, he⟩

private theorem catTarget_lt {C e r : Nat} (he : 1 ≤ e) (hB : 0 < 2 ^ r - 1) (cH : Fin (max C 1)) :
    (if 0 < C then cH.val else 0) < C + e * (2 ^ r - 1) := by
  by_cases hC : 0 < C
  · have hlt := cH.isLt
    have hm : max C 1 = C := max_eq_left hC
    have : cH.val < C := by omega
    simp only [hC, ↓reduceIte]
    omega
  · simp only [hC, ↓reduceIte]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ C)

private def jobTarget {Q S C e r : Nat} (hr : 1 ≤ r) (hSe : S ≤ e * r) (he : 1 ≤ e) (hB : 0 < 2 ^ r - 1) :
    HammingJob Q S C e r → Fin (C + e * (2 ^ r - 1))
  | .initBlk blk => blkCoord blk ⟨0, hB⟩
  | .initFlip blk tgt => blkCoord blk tgt
  | .simRead _ wH cH =>
      if _ : 0 < S then blkCoord (wHBlock hr hSe he wH) ⟨0, hB⟩
      else ⟨if 0 < C then cH.val else 0, catTarget_lt he hB cH⟩
  | .simAtCat _ _ cH _ =>
      ⟨if 0 < C then cH.val else 0, catTarget_lt he hB cH⟩
  | .simFlip1 _ _ _ blk sOld _ =>
      if hne : natOfBits sOld ≠ 0 then
        blkCoord blk ⟨natOfBits sOld - 1, by have := natOfBits_lt_two_pow sOld; omega⟩
      else blkCoord blk ⟨0, hB⟩
  | .simFlip2 _ _ _ blk sNew =>
      if hne : natOfBits sNew ≠ 0 then
        blkCoord blk ⟨natOfBits sNew - 1, by have := natOfBits_lt_two_pow sNew; omega⟩
      else blkCoord blk ⟨0, hB⟩
  | .haltBlk _ blk => blkCoord blk ⟨0, hB⟩
  | .haltFlip _ blk tgt => blkCoord blk tgt

private def hJobArrival {Q S C e r : Nat} (P : ClockedCatTM)
    (hQ : P.numStates = Q) (hr : 1 ≤ r) (hSe : S ≤ e * r) (he : 1 ≤ e)
    (hB : 0 < 2 ^ r - 1) (job : HammingJob Q S C e r) (bit : Bool) :
    HammingPhase Q S C e r × Bool × HeadMove :=
  match job with
  | .initBlk blk => (.initSweep blk ⟨0, hB⟩ (fun _ => false), bit, .stay)
  | .initFlip blk tgt =>
      let b' := !bit
      if hnxt : blk.val + 1 < e then
        (.seek (blkCoord blk tgt) (.initBlk ⟨blk.val + 1, hnxt⟩), b', .stay)
      else
        let wH0 : Fin (max S 1) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
        let cH0 : Fin (max C 1) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
        (.seek (blkCoord blk tgt) (.simRead (hQ ▸ P.startState) wH0 cH0), b', .stay)
  | .simRead q wH cH =>
      if _ : 0 < S then (.simSweep q wH cH ⟨0, hB⟩ (fun _ => false), bit, .stay)
      else (.simStep q wH cH (fun _ => false), bit, .stay)
  | .simAtCat q wH cH s => (.simStep q wH cH s, bit, .stay)
  | .simFlip1 q wH cH blk sOld sNew =>
      let tgt := jobTarget hr hSe he hB (.simFlip1 q wH cH blk sOld sNew)
      let b' := if natOfBits sOld ≠ 0 then !bit else bit
      (.seek tgt (.simFlip2 q wH cH blk sNew), b', .stay)
  | .simFlip2 q wH cH blk sNew =>
      let tgt := jobTarget hr hSe he hB (.simFlip2 q wH cH blk sNew)
      let b' := if natOfBits sNew ≠ 0 then !bit else bit
      (.seek tgt (.simRead q wH cH), b', .stay)
  | .haltBlk acc blk => (.haltSweep acc blk ⟨0, hB⟩ (fun _ => false), bit, .stay)
  | .haltFlip acc blk tgt =>
      let b' := !bit
      if hnxt : blk.val + 1 < e then
        (.seek (blkCoord blk tgt) (.haltBlk acc ⟨blk.val + 1, hnxt⟩), b', .stay)
      else (.done acc, b', .stay)

private def hammingTrans {Q S C e r : Nat} (P : ClockedCatTM)
    (hQ : P.numStates = Q) (hr : 1 ≤ r) (hSe : S ≤ e * r) (he : 1 ≤ e) (hB : 0 < 2 ^ r - 1) :
    HammingPhase Q S C e r → TapeSym → Bool → HammingPhase Q S C e r × HeadMove × Bool × HeadMove
  | .seek cur job, _, bit =>
      let tgt := jobTarget hr hSe he hB job
      if hlt : cur.val < tgt.val then
        (.seek ⟨cur.val + 1, by have := tgt.isLt; omega⟩ job, .stay, bit, .right)
      else if hgt : tgt.val < cur.val then
        (.seek ⟨cur.val - 1, by have := cur.isLt; omega⟩ job, .stay, bit, .left)
      else
        let res := hJobArrival P hQ hr hSe he hB job bit
        (res.1, .stay, res.2.1, res.2.2)
  | .initSweep blk j s, _, bit =>
      let s' : Fin r → Bool := fun k => Bool.xor (s k) (bit && Nat.testBit (j.val + 1) k.val)
      if hj : j.val + 1 < 2 ^ r - 1 then
        (.initSweep blk ⟨j.val + 1, hj⟩ s', .stay, bit, .right)
      else if hne : natOfBits s' ≠ 0 then
        let tgt : Fin (2 ^ r - 1) := ⟨natOfBits s' - 1, by have := natOfBits_lt_two_pow s'; omega⟩
        (.seek (blkCoord blk j) (.initFlip blk tgt), .stay, bit, .stay)
      else if hnxt : blk.val + 1 < e then
        (.seek (blkCoord blk j) (.initBlk ⟨blk.val + 1, hnxt⟩), .stay, bit, .stay)
      else
        let wH0 : Fin (max S 1) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
        let cH0 : Fin (max C 1) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
        (.seek (blkCoord blk j) (.simRead (hQ ▸ P.startState) wH0 cH0), .stay, bit, .stay)
  | .simSweep q wH cH j s, _, bit =>
      let s' : Fin r → Bool := fun k => Bool.xor (s k) (bit && Nat.testBit (j.val + 1) k.val)
      if hj : j.val + 1 < 2 ^ r - 1 then
        (.simSweep q wH cH ⟨j.val + 1, hj⟩ s', .stay, bit, .right)
      else
        let blk := wHBlock hr hSe he wH
        (.seek (blkCoord blk j) (.simAtCat q wH cH s'), .stay, bit, .stay)
  | .simStep q wH cH s, sym, bit =>
      let qP := hQ.symm ▸ q
      if P.isHalted qP then
        (.seek ⟨if 0 < C then cH.val else 0, catTarget_lt he hB cH⟩
          (.haltBlk (P.isAccept qP) ⟨0, he⟩), .stay, bit, .stay)
      else
        let wBit := if h : wH.val < S then s ⟨wH.val % r, Nat.mod_lt _ hr⟩ else false
        let cBit := if 0 < C then bit else false
        let tr := P.delta qP sym wBit cBit
        let q' : Fin Q := hQ ▸ tr.nextState
        let wH' := stepBoundedHead S wH tr.workMove
        let cH' := stepBoundedHead C cH tr.catMove
        let catOut := if 0 < C then tr.writeCat else bit
        if hne : (wH.val < S ∧ tr.writeWork ≠ wBit) then
          let blk := wHBlock hr hSe he wH
          let sNew : Fin r → Bool := fun k =>
            if k.val = wH.val % r then tr.writeWork else s k
          let curC : Fin (C + e * (2 ^ r - 1)) :=
            ⟨if 0 < C then cH.val else 0, catTarget_lt he hB cH⟩
          (.seek curC (.simFlip1 q' wH' cH' blk s sNew), tr.inMove, catOut, .stay)
        else
          let curC : Fin (C + e * (2 ^ r - 1)) :=
            ⟨if 0 < C then cH.val else 0, catTarget_lt he hB cH⟩
          (.seek curC (.simRead q' wH' cH'), tr.inMove, catOut, .stay)
  | .haltSweep acc blk j s, _, bit =>
      let s' : Fin r → Bool := fun k => Bool.xor (s k) (bit && Nat.testBit (j.val + 1) k.val)
      if hj : j.val + 1 < 2 ^ r - 1 then
        (.haltSweep acc blk ⟨j.val + 1, hj⟩ s', .stay, bit, .right)
      else if hne : natOfBits s' ≠ 0 then
        let tgt : Fin (2 ^ r - 1) := ⟨natOfBits s' - 1, by have := natOfBits_lt_two_pow s'; omega⟩
        (.seek (blkCoord blk j) (.haltFlip acc blk tgt), .stay, bit, .stay)
      else if hnxt : blk.val + 1 < e then
        (.seek (blkCoord blk j) (.haltBlk acc ⟨blk.val + 1, hnxt⟩), .stay, bit, .stay)
      else
        (.done acc, .stay, bit, .stay)
  | .done acc, _, bit => (.done acc, .stay, bit, .stay)

private def hammingHalt {Q S C e r : Nat} : HammingPhase Q S C e r → Bool
  | .done _ => true
  | _ => false

private def hammingAcc {Q S C e r : Nat} : HammingPhase Q S C e r → Bool
  | .done acc => acc
  | _ => false

private theorem hamming_seek_reach {Q S C e r s' : Nat} [Fintype (HammingPhase Q S C e r)]
    (hcard : Fintype.card (HammingPhase Q S C e r) ≤ 2 ^ s') (P : ClockedCatTM)
    (hQ : P.numStates = Q) (hr : 1 ≤ r) (hSe : S ≤ e * r) (he : 1 ≤ e) (hB : 0 < 2 ^ r - 1)
    (initSt : HammingPhase Q S C e r) (x : Word) (inH : Fin (x.length + 2))
    (τ : Fin (C + e * (2 ^ r - 1)) → Bool) (job : HammingJob Q S C e r)
    (cur : Fin (C + e * (2 ^ r - 1))) :
    let cTot := C + e * (2 ^ r - 1)
    let simM := mkHSliceTM cTot hcard initSt hammingHalt hammingAcc
      (hammingTrans P hQ hr hSe he hB)
    let tgt := jobTarget hr hSe he hB job
    ∃ t : Nat,
      sliceExec simM x t ⟨encHState hcard (.seek cur job), inH,
        ⟨cur.val, Nat.lt_of_lt_of_le cur.isLt (le_max_left cTot 1)⟩, τ⟩ =
        ⟨encHState hcard (hJobArrival P hQ hr hSe he hB job (τ tgt)).1,
          inH, ⟨tgt.val, Nat.lt_of_lt_of_le tgt.isLt (le_max_left cTot 1)⟩,
          writeTapeBit τ ⟨tgt.val, Nat.lt_of_lt_of_le tgt.isLt (le_max_left cTot 1)⟩
            (hJobArrival P hQ hr hSe he hB job (τ tgt)).2.1⟩ := by
  intro cTot simM tgt
  have hcTot : 1 ≤ cTot := by have := cur.isLt; dsimp only [cTot] at *; omega
  have hmax : max cTot 1 = cTot := max_eq_left hcTot
  induction hd : (if cur.val ≤ tgt.val then tgt.val - cur.val else cur.val - tgt.val)
      generalizing cur with
  | zero =>
      have hcur_eq : cur = tgt := Fin.ext (by split_ifs at hd <;> omega)
      subst hcur_eq
      refine ⟨1, ?_⟩
      rw [hsliceExec_one, mkHSliceTM_step cTot hcard _ hammingHalt hammingAcc _ x _ rfl]
      have hlt : ¬ (tgt.val < tgt.val) := Nat.lt_irrefl _
      have hlt' : ¬ (tgt.val < (jobTarget hr hSe he hB job).val) := hlt
      have hgt' : ¬ ((jobTarget hr hSe he hB job).val < tgt.val) := hlt
      have hread : readTapeBit τ ⟨tgt.val, Nat.lt_of_lt_of_le tgt.isLt (le_max_left cTot 1)⟩ = τ tgt :=
        readTapeBit_eq τ _ tgt.isLt
      have hsub_stay : hJobArrival P hQ hr hSe he hB job (τ tgt) =
          ((hJobArrival P hQ hr hSe he hB job (τ tgt)).1,
           (hJobArrival P hQ hr hSe he hB job (τ tgt)).2.1, .stay) := by
        cases job <;> simp [hJobArrival] <;> split_ifs <;> rfl
      have hmov_stay : (hJobArrival P hQ hr hSe he hB job (τ tgt)).2.2 = .stay :=
        congrArg (fun p => p.2.2) hsub_stay
      simp only [hammingTrans, hlt', hgt', ↓reduceDIte, hread, stepInputHead_stay_eq, hmov_stay,
        stepBoundedHead]
  | succ d ih =>
      by_cases hlt : cur.val < tgt.val
      · have hlt' : cur.val < (jobTarget hr hSe he hB job).val := hlt
        have hdist : (if cur.val + 1 ≤ tgt.val then tgt.val - (cur.val + 1)
            else cur.val + 1 - tgt.val) = d := by
          split_ifs at hd ⊢ <;> omega
        let cur' : Fin cTot := ⟨cur.val + 1, by have := tgt.isLt; dsimp only [cTot] at *; omega⟩
        obtain ⟨t_rem, ht_rem⟩ := ih cur' hdist
        refine ⟨1 + t_rem, ?_⟩
        rw [hsliceExec_add, hsliceExec_one, mkHSliceTM_step cTot hcard _ hammingHalt hammingAcc _ x _ rfl]
        have hlt_max : cur.val + 1 < max cTot 1 := by
          rw [hmax]; have := tgt.isLt; dsimp only [cTot] at *; omega
        have hwb := writeTapeBit_readTapeBit τ
          ⟨cur.val, Nat.lt_of_lt_of_le cur.isLt (le_max_left cTot 1)⟩ cur.isLt
        have hstep_head : stepBoundedHead cTot
            ⟨cur.val, Nat.lt_of_lt_of_le cur.isLt (le_max_left cTot 1)⟩ .right =
            ⟨cur'.val, Nat.lt_of_lt_of_le cur'.isLt (le_max_left cTot 1)⟩ :=
          Fin.ext (stepBoundedHead_right_val _ hlt_max)
        simp only [hammingTrans, hlt', ↓reduceDIte]
        rw [stepInputHead_stay_eq, hwb, hstep_head]
        exact ht_rem
      · have hgt : tgt.val < cur.val := by split_ifs at hd <;> omega
        have hlt' : ¬ (cur.val < (jobTarget hr hSe he hB job).val) := hlt
        have hgt' : (jobTarget hr hSe he hB job).val < cur.val := hgt
        have hdist : (if cur.val - 1 ≤ tgt.val then tgt.val - (cur.val - 1)
            else cur.val - 1 - tgt.val) = d := by
          split_ifs at hd ⊢ <;> omega
        let cur' : Fin cTot := ⟨cur.val - 1, by have := cur.isLt; dsimp only [cTot] at *; omega⟩
        obtain ⟨t_rem, ht_rem⟩ := ih cur' hdist
        refine ⟨1 + t_rem, ?_⟩
        rw [hsliceExec_add, hsliceExec_one, mkHSliceTM_step cTot hcard _ hammingHalt hammingAcc _ x _ rfl]
        have hwb := writeTapeBit_readTapeBit τ
          ⟨cur.val, Nat.lt_of_lt_of_le cur.isLt (le_max_left cTot 1)⟩ cur.isLt
        have hstep_head : stepBoundedHead cTot
            ⟨cur.val, Nat.lt_of_lt_of_le cur.isLt (le_max_left cTot 1)⟩ .left =
            ⟨cur'.val, Nat.lt_of_lt_of_le cur'.isLt (le_max_left cTot 1)⟩ :=
          Fin.ext (stepBoundedHead_left_val _)
        simp only [hammingTrans, hlt', hgt', ↓reduceDIte]
        rw [stepInputHead_stay_eq, hwb, hstep_head]
        exact ht_rem

private theorem hamming_sweep_reach {Q S C e r s' : Nat} [Fintype (HammingPhase Q S C e r)]
    (hcard : Fintype.card (HammingPhase Q S C e r) ≤ 2 ^ s') (P : ClockedCatTM)
    (hQ : P.numStates = Q) (hr : 1 ≤ r) (hSe : S ≤ e * r) (he : 1 ≤ e) (hB : 0 < 2 ^ r - 1)
    (initSt : HammingPhase Q S C e r) (x : Word) (inH : Fin (x.length + 2))
    (τ : Fin (C + e * (2 ^ r - 1)) → Bool) (blk : Fin e)
    (mkPhase : Fin (2 ^ r - 1) → (Fin r → Bool) → HammingPhase Q S C e r)
    (donePhase : (Fin r → Bool) → HammingPhase Q S C e r)
    (hstep_lt : ∀ (j : Fin (2 ^ r - 1)) (hj : j.val + 1 < 2 ^ r - 1) (s : Fin r → Bool) sym bit,
      hammingHalt (mkPhase j s) = false ∧
      hammingTrans P hQ hr hSe he hB (mkPhase j s) sym bit =
        (mkPhase ⟨j.val + 1, hj⟩ (fun k => Bool.xor (s k) (bit && Nat.testBit (j.val + 1) k.val)),
          .stay, bit, .right))
    (hstep_end : ∀ (s : Fin r → Bool) sym bit,
      hammingHalt (mkPhase ⟨2 ^ r - 2, by omega⟩ s) = false ∧
      hammingTrans P hQ hr hSe he hB (mkPhase ⟨2 ^ r - 2, by omega⟩ s) sym bit =
        (donePhase (fun k => Bool.xor (s k) (bit && Nat.testBit (2 ^ r - 1) k.val)),
          .stay, bit, .stay)) :
    let cTot := C + e * (2 ^ r - 1)
    let simM := mkHSliceTM cTot hcard initSt hammingHalt hammingAcc
      (hammingTrans P hQ hr hSe he hB)
    let v := hBlk τ blk
    ∀ (k : Nat) (hk : k < 2 ^ r - 1),
      let j : Fin (2 ^ r - 1) := ⟨k, hk⟩
      let endCoord := blkCoord blk ⟨2 ^ r - 2, by omega⟩
      ∃ t : Nat,
        sliceExec simM x t ⟨encHState hcard (mkPhase j (partialHSynd r v k)), inH,
          ⟨(blkCoord blk j).val, Nat.lt_of_lt_of_le (blkCoord blk j).isLt (le_max_left cTot 1)⟩, τ⟩ =
          ⟨encHState hcard (donePhase (hSynd r v)), inH,
            ⟨endCoord.val, Nat.lt_of_lt_of_le endCoord.isLt (le_max_left cTot 1)⟩, τ⟩ := by
  intro cTot simM v k hk
  have hcTot : 1 ≤ cTot := by
    have hlt := (blkCoord (C := C) blk ⟨k, hk⟩).isLt
    dsimp only [cTot] at *
    omega
  have hmax : max cTot 1 = cTot := max_eq_left hcTot
  induction hd : (2 ^ r - 1) - 1 - k generalizing k with
  | zero =>
      have hklast : k = 2 ^ r - 2 := by omega
      subst hklast
      let jLast : Fin (2 ^ r - 1) := ⟨2 ^ r - 2, hk⟩
      have hend := hstep_end (partialHSynd r v (2 ^ r - 2)) (readInput x inH.val) (v jLast)
      refine ⟨1, ?_⟩
      rw [hsliceExec_one, mkHSliceTM_step cTot hcard _ hammingHalt hammingAcc _ x _ hend.1]
      have hread : readTapeBit τ ⟨(blkCoord blk jLast).val,
          Nat.lt_of_lt_of_le (blkCoord blk jLast).isLt (le_max_left cTot 1)⟩ = v jLast := by
        rw [readTapeBit_eq τ _ (blkCoord blk jLast).isLt]; rfl
      have hwb : writeTapeBit τ ⟨(blkCoord blk jLast).val,
          Nat.lt_of_lt_of_le (blkCoord blk jLast).isLt (le_max_left cTot 1)⟩ (v jLast) = τ := by
        rw [← hread]
        exact writeTapeBit_readTapeBit τ _ (blkCoord blk jLast).isLt
      have hsyn : (fun l : Fin r => Bool.xor (partialHSynd r v (2 ^ r - 2) l)
          (v jLast && Nat.testBit (2 ^ r - 1) l.val)) = hSynd r v := by
        rw [← partialHSynd_full r v, show (2 ^ r - 1) = (2 ^ r - 2) + 1 by omega]
        exact (partialHSynd_succ v hk).symm
      rw [hread, hend.2]
      dsimp only
      rw [hwb, hsyn, stepInputHead_stay_eq, stepBoundedHead]
  | succ d ih =>
      have hk1 : k + 1 < 2 ^ r - 1 := by omega
      obtain ⟨t_rem, ht_rem⟩ := ih (k + 1) hk1 (by omega)
      let jk : Fin (2 ^ r - 1) := ⟨k, hk⟩
      have hsp := hstep_lt jk hk1 (partialHSynd r v k) (readInput x inH.val) (v jk)
      refine ⟨1 + t_rem, ?_⟩
      rw [hsliceExec_add, hsliceExec_one, mkHSliceTM_step cTot hcard _ hammingHalt hammingAcc _ x _ hsp.1]
      have hread : readTapeBit τ ⟨(blkCoord blk jk).val,
          Nat.lt_of_lt_of_le (blkCoord blk jk).isLt (le_max_left cTot 1)⟩ = v jk := by
        rw [readTapeBit_eq τ _ (blkCoord blk jk).isLt]; rfl
      have hwb : writeTapeBit τ ⟨(blkCoord blk jk).val,
          Nat.lt_of_lt_of_le (blkCoord blk jk).isLt (le_max_left cTot 1)⟩ (v jk) = τ := by
        rw [← hread]
        exact writeTapeBit_readTapeBit τ _ (blkCoord blk jk).isLt
      have hsyn := partialHSynd_succ v hk
      have hlt_max : (blkCoord (C := C) blk jk).val + 1 < max cTot 1 := by
        rw [hmax]
        have hlt1 := (blkCoord (C := C) blk ⟨k + 1, hk1⟩).isLt
        dsimp only [blkCoord, jk] at hlt1 ⊢
        exact hlt1
      have hhead : stepBoundedHead cTot ⟨(blkCoord (C := C) blk jk).val,
          Nat.lt_of_lt_of_le (blkCoord (C := C) blk jk).isLt (le_max_left cTot 1)⟩ .right =
          ⟨(blkCoord (C := C) blk ⟨k + 1, hk1⟩).val,
            Nat.lt_of_lt_of_le (blkCoord (C := C) blk ⟨k + 1, hk1⟩).isLt (le_max_left cTot 1)⟩ := by
        apply Fin.ext
        rw [stepBoundedHead_right_val _ hlt_max]
        dsimp only [blkCoord, jk]
        omega
      rw [hread, hsp.2]
      dsimp only
      rw [hwb, stepInputHead_stay_eq, hhead, ← hsyn]
      exact ht_rem

private theorem hamming_initLoop {Q S C e r s' : Nat} [Fintype (HammingPhase Q S C e r)]
    (hcard : Fintype.card (HammingPhase Q S C e r) ≤ 2 ^ s') (P : ClockedCatTM)
    (hQ : P.numStates = Q) (hr : 1 ≤ r) (hSe : S ≤ e * r) (he : 1 ≤ e) (hB : 0 < 2 ^ r - 1)
    (x : Word) (τ₀ : Fin (C + e * (2 ^ r - 1)) → Bool) :
    let cTot := C + e * (2 ^ r - 1)
    let simM := mkHSliceTM cTot hcard
      (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ C)⟩ (.initBlk ⟨0, he⟩))
      hammingHalt hammingAcc (hammingTrans P hQ hr hSe he hB)
    let τ_init := hJoin (hBase τ₀) (fun blk => hDec r (hBlk τ₀ blk))
    let wH0 : Fin (max S 1) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
    let cH0 : Fin (max C 1) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
    ∀ (k : Nat), k ≤ e → ∀ (cur : Fin cTot)
      (σ_b : Fin e → Fin (2 ^ r - 1) → Bool),
      (∀ blk : Fin e, blk.val < k → σ_b blk = hDec r (hBlk τ₀ blk)) →
      (∀ blk : Fin e, k ≤ blk.val → σ_b blk = hBlk τ₀ blk) →
      ∃ (cur' : Fin cTot) (t : Nat),
        sliceExec simM x t ⟨encHState hcard (if hk' : k < e then .seek cur (.initBlk ⟨k, hk'⟩)
            else .seek cur (.simRead (hQ ▸ P.startState) wH0 cH0)),
          ⟨0, Nat.succ_pos _⟩, ⟨cur.val, Nat.lt_of_lt_of_le cur.isLt (le_max_left cTot 1)⟩,
          hJoin (hBase τ₀) σ_b⟩ =
        ⟨encHState hcard (.seek cur' (.simRead (hQ ▸ P.startState) wH0 cH0)),
          ⟨0, Nat.succ_pos _⟩, ⟨cur'.val, Nat.lt_of_lt_of_le cur'.isLt (le_max_left cTot 1)⟩,
          τ_init⟩ := by
  intro cTot simM τ_init wH0 cH0 k hk cur σ_b hbefore hafter
  induction hd : e - k generalizing k cur σ_b with
  | zero =>
      have hk_eq : k = e := by omega
      have hnot : ¬ (k < e) := by omega
      have hσ : σ_b = fun blk => hDec r (hBlk τ₀ blk) := by
        funext blk
        exact hbefore blk (by omega)
      have hτ : hJoin (hBase τ₀) σ_b = τ_init := by simp [τ_init, hσ]
      refine ⟨cur, 0, ?_⟩
      simp [sliceExec, hnot, hτ]
  | succ d ih =>
      have hk' : k < e := by omega
      let bk : Fin e := ⟨k, hk'⟩
      let τk := hJoin (hBase τ₀) σ_b
      have hblk_eq : hBlk τk bk = hBlk τ₀ bk := by
        dsimp only [τk]
        rw [hBlk_hJoin, hafter bk (le_refl _)]
      have h1 := hamming_seek_reach hcard P hQ hr hSe he hB
        (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ C)⟩ (.initBlk ⟨0, he⟩))
        x ⟨0, Nat.succ_pos _⟩ τk (.initBlk bk) cur
      obtain ⟨t1, ht1⟩ := h1
      have hwb1 : writeTapeBit τk ⟨(blkCoord (C := C) bk ⟨0, hB⟩).val,
          Nat.lt_of_lt_of_le (blkCoord (C := C) bk ⟨0, hB⟩).isLt (le_max_left cTot 1)⟩
          (τk (blkCoord (C := C) bk ⟨0, hB⟩)) = τk := by
        have hr1 : readTapeBit τk ⟨(blkCoord (C := C) bk ⟨0, hB⟩).val,
            Nat.lt_of_lt_of_le (blkCoord (C := C) bk ⟨0, hB⟩).isLt (le_max_left cTot 1)⟩ =
            τk (blkCoord (C := C) bk ⟨0, hB⟩) :=
          readTapeBit_eq τk _ (blkCoord (C := C) bk ⟨0, hB⟩).isLt
        rw [← hr1]
        exact writeTapeBit_readTapeBit τk _ (blkCoord (C := C) bk ⟨0, hB⟩).isLt
      have hj1 : hJobArrival P hQ hr hSe he hB (HammingJob.initBlk (C := C) bk)
          (τk (blkCoord (C := C) bk ⟨0, hB⟩)) =
          (.initSweep bk ⟨0, hB⟩ (fun _ => false), τk (blkCoord (C := C) bk ⟨0, hB⟩), .stay) := rfl
      dsimp only [jobTarget] at ht1
      rw [hj1, hwb1] at ht1
      let donePh : (Fin r → Bool) → HammingPhase Q S C e r := fun s' =>
        if hne : natOfBits s' ≠ 0 then
          .seek (blkCoord bk ⟨2 ^ r - 2, by omega⟩)
            (.initFlip bk ⟨natOfBits s' - 1, by have := natOfBits_lt_two_pow s'; omega⟩)
        else if hnxt : bk.val + 1 < e then
          .seek (blkCoord bk ⟨2 ^ r - 2, by omega⟩) (.initBlk ⟨bk.val + 1, hnxt⟩)
        else
          .seek (blkCoord bk ⟨2 ^ r - 2, by omega⟩) (.simRead (hQ ▸ P.startState) wH0 cH0)
      have h2 := hamming_sweep_reach hcard P hQ hr hSe he hB
        (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ C)⟩ (.initBlk ⟨0, he⟩))
        x ⟨0, Nat.succ_pos _⟩ τk bk
        (fun j s => .initSweep bk j s) donePh
        (fun j hj s sym bit => ⟨rfl, by simp [hammingTrans, hj]⟩)
        (fun s sym bit => ⟨rfl, by
          have heq : (2 ^ r - 2) + 1 = 2 ^ r - 1 := by omega
          have hlt_ir : ¬ (2 ^ r - 1 < 2 ^ r - 1) := Nat.lt_irrefl _
          dsimp only [donePh, wH0, cH0]
          simp only [hammingTrans, heq, hlt_ir, ↓reduceDIte]
          split_ifs <;> rfl⟩)
        0 hB
      obtain ⟨t2, ht2⟩ := h2
      rw [partialHSynd_zero, hblk_eq] at ht2
      by_cases hne : natOfBits (hSynd r (hBlk τ₀ bk)) ≠ 0
      · let tgt2 : Fin (2 ^ r - 1) :=
          ⟨natOfBits (hSynd r (hBlk τ₀ bk)) - 1,
            by have := natOfBits_lt_two_pow (hSynd r (hBlk τ₀ bk)); omega⟩
        have hdone_eq : donePh (hSynd r (hBlk τ₀ bk)) =
            .seek (blkCoord bk ⟨2 ^ r - 2, by omega⟩) (.initFlip bk tgt2) := by
          simp [donePh, hne, tgt2]
        rw [hdone_eq] at ht2
        have h3 := hamming_seek_reach hcard P hQ hr hSe he hB
          (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ C)⟩ (.initBlk ⟨0, he⟩))
          x ⟨0, Nat.succ_pos _⟩ τk
          (.initFlip bk tgt2) (blkCoord bk ⟨2 ^ r - 2, by omega⟩)
        obtain ⟨t3, ht3⟩ := h3
        let σ_b' : Fin e → Fin (2 ^ r - 1) → Bool := fun blk' =>
          if blk' = bk then fun j' => if j' = tgt2 then !τk (blkCoord bk tgt2) else σ_b bk j'
          else σ_b blk'
        have hwb3 : writeTapeBit τk ⟨(blkCoord (C := C) bk tgt2).val,
            Nat.lt_of_lt_of_le (blkCoord (C := C) bk tgt2).isLt (le_max_left cTot 1)⟩
            (hJobArrival P hQ hr hSe he hB (HammingJob.initFlip (C := C) bk tgt2)
              (τk (blkCoord (C := C) bk tgt2))).2.1 =
            hJoin (hBase τ₀) σ_b' := by
          have hjbit : (hJobArrival P hQ hr hSe he hB (HammingJob.initFlip (C := C) bk tgt2)
              (τk (blkCoord (C := C) bk tgt2))).2.1 = !τk (blkCoord (C := C) bk tgt2) := by
            dsimp only [hJobArrival]
            split_ifs <;> rfl
          rw [hjbit]
          dsimp only [σ_b', τk]
          exact writeTapeBit_hJoin_blk (hBase τ₀) σ_b bk tgt2 _
        have hbit_eq : τk (blkCoord (C := C) bk tgt2) = hBlk τ₀ bk tgt2 := by
          have : τk (blkCoord (C := C) bk tgt2) = hBlk τk bk tgt2 := rfl
          rw [this, hblk_eq]
        have hσ_bk : σ_b' bk = hDec r (hBlk τ₀ bk) := by
          simp only [σ_b', ↓reduceIte, hbit_eq]
          have hdec : hDec r (hBlk τ₀ bk) = flipOneBit (hBlk τ₀ bk) tgt2 := by
            unfold hDec
            exact flipOneBit_eq_xor_errVec (hBlk τ₀ bk) (hSynd r (hBlk τ₀ bk)) hne
          have hσ_eq : σ_b bk = hBlk τ₀ bk := by
            rw [← hblk_eq]
            exact (hBlk_hJoin (hBase τ₀) σ_b bk).symm
          rw [hdec]
          ext j'
          simp [flipOneBit, hσ_eq]
        obtain ⟨cur', t_rem, ht_rem⟩ := ih (k + 1) hk' (blkCoord bk tgt2) σ_b'
          (fun blk hlt => by
            by_cases heq : blk = bk
            · subst heq; exact hσ_bk
            · have hne_val : blk.val ≠ k := fun hv => heq (Fin.ext hv)
              have hlt' : blk.val < k := by omega
              simp only [σ_b', heq, ↓reduceIte]
              exact hbefore blk hlt')
          (fun blk hge => by
            have hne_bk : blk ≠ bk := fun heq => by subst heq; simp [bk] at hge
            simp [σ_b', hne_bk, hafter blk (by omega)])
          (by omega)
        refine ⟨cur', t1 + t2 + t3 + t_rem, ?_⟩
        rw [hsliceExec_add, hsliceExec_add, hsliceExec_add]
        simp only [hk', ↓reduceDIte]
        rw [ht1, ht2]
        dsimp only [jobTarget] at ht3
        rw [ht3]
        have hnxt_eq : (hJobArrival P hQ hr hSe he hB (HammingJob.initFlip (C := C) bk tgt2)
            (τk (blkCoord (C := C) bk tgt2))).1 =
            (if hk1 : k + 1 < e then .seek (blkCoord bk tgt2) (.initBlk ⟨k + 1, hk1⟩)
            else .seek (blkCoord bk tgt2) (.simRead (hQ ▸ P.startState) wH0 cH0)) := by
          dsimp only [hJobArrival]
          split_ifs <;> simp [bk, wH0, cH0]
        rw [hnxt_eq, hwb3]
        exact ht_rem
      · have h0 : natOfBits (hSynd r (hBlk τ₀ bk)) = 0 := Classical.not_not.mp hne
        have hdone_eq : donePh (hSynd r (hBlk τ₀ bk)) =
            (if hk1 : k + 1 < e then
              .seek (blkCoord bk ⟨2 ^ r - 2, by omega⟩) (.initBlk ⟨k + 1, hk1⟩)
            else
              .seek (blkCoord bk ⟨2 ^ r - 2, by omega⟩) (.simRead (hQ ▸ P.startState) wH0 cH0)) := by
          simp only [donePh, hne, ↓reduceDIte]
          split_ifs <;> simp [bk]
        rw [hdone_eq] at ht2
        have hdec0 : hDec r (hBlk τ₀ bk) = hBlk τ₀ bk :=
          xorVec_errVec_zero_eq _ _ h0
        obtain ⟨cur', t_rem, ht_rem⟩ := ih (k + 1) hk' (blkCoord bk ⟨2 ^ r - 2, by omega⟩) σ_b
          (fun blk hlt => by
            by_cases heq : blk = bk
            · subst heq; rw [hdec0]; exact hafter bk (le_refl _)
            · have hne_val : blk.val ≠ k := fun hv => heq (Fin.ext hv)
              exact hbefore blk (by omega))
          (fun blk hge => hafter blk (by omega))
          (by omega)
        refine ⟨cur', t1 + t2 + t_rem, ?_⟩
        rw [hsliceExec_add, hsliceExec_add]
        simp only [hk', ↓reduceDIte]
        rw [ht1, ht2]
        exact ht_rem

private def hTapeInv {Q n S C e r : Nat} (_hr : 1 ≤ r) (_hSe : S ≤ e * r) (_he : 1 ≤ e)
    (cfg : CatCfg Q n S C) (τ₀ : Fin (C + e * (2 ^ r - 1)) → Bool) :
    Fin (C + e * (2 ^ r - 1)) → Bool :=
  hJoin cfg.catTape
    (fun blk => xorVec (hDec r (hBlk τ₀ blk)) (errVec r (encodeWorkBlocks cfg.workTape blk)))

private theorem encodeWorkBlocks_zero {S e r : Nat} (blk : Fin e) :
    encodeWorkBlocks (S := S) (e := e) (r := r) (fun _ => false) blk = fun _ => false := by
  ext off
  simp [encodeWorkBlocks]

private theorem errVec_false (r : Nat) :
    errVec r (fun _ => false) = fun _ => false := by
  have hz : natOfBits (fun _ : Fin r => false) = 0 := by
    induction r with
    | zero => rfl
    | succ r' ih => simp [natOfBits, ih]
  ext j
  simp [errVec, hz]

private theorem hTapeInv_init {P : ClockedCatTM} {n e r : Nat} (hr : 1 ≤ r)
    (hSe : P.sBound n ≤ e * r) (he : 1 ≤ e)
    (τ₀ : Fin (P.cBound n + e * (2 ^ r - 1)) → Bool) :
    hTapeInv hr hSe he (initCatCfg P.numStates n (P.sBound n) (P.cBound n) P.startState (hBase τ₀)) τ₀ =
      hJoin (hBase τ₀) (fun blk => hDec r (hBlk τ₀ blk)) := by
  unfold hTapeInv initCatCfg
  congr 1
  funext blk
  rw [encodeWorkBlocks_zero, errVec_false]
  ext j
  simp [xorVec]

private theorem hamming_reach_simStep {e r s' : Nat} (P : ClockedCatTM)
    (x : Word) (hr : 1 ≤ r) (hSe : P.sBound x.length ≤ e * r) (he : 1 ≤ e) (hB : 0 < 2 ^ r - 1)
    [Fintype (HammingPhase P.numStates (P.sBound x.length) (P.cBound x.length) e r)]
    (hcard : Fintype.card (HammingPhase P.numStates (P.sBound x.length) (P.cBound x.length) e r) ≤ 2 ^ s')
    (cfg : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length))
    (τ₀ : Fin (P.cBound x.length + e * (2 ^ r - 1)) → Bool)
    (cur : Fin (P.cBound x.length + e * (2 ^ r - 1))) :
    let S := P.sBound x.length
    let C := P.cBound x.length
    let cTot := C + e * (2 ^ r - 1)
    let simM := mkHSliceTM cTot hcard
      (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ C)⟩ (.initBlk ⟨0, he⟩))
      hammingHalt hammingAcc (hammingTrans P rfl hr hSe he hB)
    let τ := hTapeInv hr hSe he cfg τ₀
    let curC : Fin cTot := ⟨if 0 < C then cfg.catHead.val else 0, catTarget_lt he hB cfg.catHead⟩
    let s₀ : Fin r → Bool :=
      if 0 < S then encodeWorkBlocks cfg.workTape (wHBlock hr hSe he cfg.workHead) else fun _ => false
    ∃ t : Nat,
      sliceExec simM x t ⟨encHState hcard (.seek cur (.simRead cfg.state cfg.workHead cfg.catHead)),
          cfg.inHead, ⟨cur.val, Nat.lt_of_lt_of_le cur.isLt (le_max_left cTot 1)⟩, τ⟩ =
        ⟨encHState hcard (.simStep cfg.state cfg.workHead cfg.catHead s₀), cfg.inHead,
          ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩, τ⟩ := by
  intro S C cTot simM τ curC s₀
  have h1 := hamming_seek_reach hcard P rfl hr hSe he hB
    (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ C)⟩ (.initBlk ⟨0, he⟩))
    x cfg.inHead τ (.simRead cfg.state cfg.workHead cfg.catHead) cur
  obtain ⟨t1, ht1⟩ := h1
  by_cases hS : 0 < S
  · have hS' : 0 < P.sBound x.length := hS
    let blk₀ := wHBlock hr hSe he cfg.workHead
    have hjt1 : jobTarget hr hSe he hB (.simRead cfg.state cfg.workHead cfg.catHead) =
        blkCoord blk₀ ⟨0, hB⟩ := by simp [jobTarget, hS', blk₀]
    have hj1 : hJobArrival P rfl hr hSe he hB (.simRead cfg.state cfg.workHead cfg.catHead)
        (τ (blkCoord blk₀ ⟨0, hB⟩)) =
        (.simSweep cfg.state cfg.workHead cfg.catHead ⟨0, hB⟩ (fun _ => false),
          τ (blkCoord blk₀ ⟨0, hB⟩), .stay) := by
      simp [hJobArrival, hS']
    have hwb1 : writeTapeBit τ ⟨(blkCoord (C := C) blk₀ ⟨0, hB⟩).val,
        Nat.lt_of_lt_of_le (blkCoord (C := C) blk₀ ⟨0, hB⟩).isLt (le_max_left cTot 1)⟩
        (τ (blkCoord (C := C) blk₀ ⟨0, hB⟩)) = τ := by
      have hr1 : readTapeBit τ ⟨(blkCoord (C := C) blk₀ ⟨0, hB⟩).val,
          Nat.lt_of_lt_of_le (blkCoord (C := C) blk₀ ⟨0, hB⟩).isLt (le_max_left cTot 1)⟩ =
          τ (blkCoord (C := C) blk₀ ⟨0, hB⟩) :=
        readTapeBit_eq τ _ (blkCoord (C := C) blk₀ ⟨0, hB⟩).isLt
      rw [← hr1]
      exact writeTapeBit_readTapeBit τ _ (blkCoord (C := C) blk₀ ⟨0, hB⟩).isLt
    rw [hjt1, hj1, hwb1] at ht1
    let donePh : (Fin r → Bool) → HammingPhase P.numStates S C e r := fun s' =>
      .seek (blkCoord blk₀ ⟨2 ^ r - 2, by omega⟩) (.simAtCat cfg.state cfg.workHead cfg.catHead s')
    have h2 := hamming_sweep_reach hcard P rfl hr hSe he hB
      (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ C)⟩ (.initBlk ⟨0, he⟩))
      x cfg.inHead τ blk₀
      (fun j s => .simSweep cfg.state cfg.workHead cfg.catHead j s) donePh
      (fun j hj s sym bit => ⟨rfl, by simp [hammingTrans, hj]⟩)
      (fun s sym bit => ⟨rfl, by
        have heq : (2 ^ r - 2) + 1 = 2 ^ r - 1 := by omega
        have hlt_ir : ¬ (2 ^ r - 1 < 2 ^ r - 1) := Nat.lt_irrefl _
        dsimp only [donePh]
        simp only [hammingTrans, heq, hlt_ir, ↓reduceDIte, blk₀]⟩)
      0 hB
    obtain ⟨t2, ht2⟩ := h2
    have hsyn_eq : hSynd r (hBlk τ blk₀) = s₀ := by
      dsimp only [τ, hTapeInv, s₀]
      simp only [hS, ↓reduceIte, hBlk_hJoin]
      exact (hDec_xor_errVec r (hBlk τ₀ blk₀) (encodeWorkBlocks cfg.workTape blk₀)).1
    rw [partialHSynd_zero, hsyn_eq] at ht2
    have h3 := hamming_seek_reach hcard P rfl hr hSe he hB
      (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ C)⟩ (.initBlk ⟨0, he⟩))
      x cfg.inHead τ (.simAtCat cfg.state cfg.workHead cfg.catHead s₀) (blkCoord blk₀ ⟨2 ^ r - 2, by omega⟩)
    obtain ⟨t3, ht3⟩ := h3
    have hjt3 : jobTarget hr hSe he hB (.simAtCat cfg.state cfg.workHead cfg.catHead s₀) = curC := rfl
    have hj3 : hJobArrival P rfl hr hSe he hB
        (.simAtCat cfg.state cfg.workHead cfg.catHead s₀) (τ curC) =
        (.simStep cfg.state cfg.workHead cfg.catHead s₀, τ curC, .stay) := rfl
    have hwb3 : writeTapeBit τ ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩
        (τ curC) = τ := by
      have hr3 : readTapeBit τ ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩ =
          τ curC := readTapeBit_eq τ _ curC.isLt
      rw [← hr3]
      exact writeTapeBit_readTapeBit τ _ curC.isLt
    rw [hjt3, hj3, hwb3] at ht3
    refine ⟨t1 + t2 + t3, ?_⟩
    rw [hsliceExec_add, hsliceExec_add, ht1, ht2]
    exact ht3
  · have hS' : ¬ 0 < P.sBound x.length := hS
    have hjt1 : jobTarget hr hSe he hB (.simRead cfg.state cfg.workHead cfg.catHead) = curC := by
      dsimp only [jobTarget, curC, C]
      simp [hS']
    have hj1 : hJobArrival P rfl hr hSe he hB
        (.simRead cfg.state cfg.workHead cfg.catHead) (τ curC) =
        (.simStep cfg.state cfg.workHead cfg.catHead s₀, τ curC, .stay) := by
      dsimp only [hJobArrival, s₀]
      simp [hS', hS]
    have hwb1 : writeTapeBit τ ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩
        (τ curC) = τ := by
      have hr1 : readTapeBit τ ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩ =
          τ curC := readTapeBit_eq τ _ curC.isLt
      rw [← hr1]
      exact writeTapeBit_readTapeBit τ _ curC.isLt
    rw [hjt1, hj1, hwb1] at ht1
    exact ⟨t1, ht1⟩

private theorem hamming_sim_one_step {e r s' : Nat} (P : ClockedCatTM)
    (x : Word) (hr : 1 ≤ r) (hSe : P.sBound x.length ≤ e * r) (he : 1 ≤ e) (hB : 0 < 2 ^ r - 1)
    [Fintype (HammingPhase P.numStates (P.sBound x.length) (P.cBound x.length) e r)]
    (hcard : Fintype.card (HammingPhase P.numStates (P.sBound x.length) (P.cBound x.length) e r) ≤ 2 ^ s')
    (cfg : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length))
    (hhalt : P.isHalted cfg.state = false)
    (τ₀ : Fin (P.cBound x.length + e * (2 ^ r - 1)) → Bool)
    (cur : Fin (P.cBound x.length + e * (2 ^ r - 1))) :
    let C := P.cBound x.length
    let cTot := C + e * (2 ^ r - 1)
    let simM := mkHSliceTM cTot hcard
      (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ C)⟩ (.initBlk ⟨0, he⟩))
      hammingHalt hammingAcc (hammingTrans P rfl hr hSe he hB)
    let cfg' := P.detStep x cfg
    ∃ (cur' : Fin cTot) (t : Nat),
      sliceExec simM x t ⟨encHState hcard (.seek cur (.simRead cfg.state cfg.workHead cfg.catHead)),
          cfg.inHead, ⟨cur.val, Nat.lt_of_lt_of_le cur.isLt (le_max_left cTot 1)⟩,
          hTapeInv hr hSe he cfg τ₀⟩ =
        ⟨encHState hcard (.seek cur' (.simRead cfg'.state cfg'.workHead cfg'.catHead)),
          cfg'.inHead, ⟨cur'.val, Nat.lt_of_lt_of_le cur'.isLt (le_max_left cTot 1)⟩,
          hTapeInv hr hSe he cfg' τ₀⟩ := by
  intro C cTot simM cfg'
  let S := P.sBound x.length
  let τ := hTapeInv hr hSe he cfg τ₀
  let curC : Fin cTot := ⟨if 0 < C then cfg.catHead.val else 0, catTarget_lt he hB cfg.catHead⟩
  let s₀ : Fin r → Bool :=
    if 0 < S then encodeWorkBlocks cfg.workTape (wHBlock hr hSe he cfg.workHead) else fun _ => false
  obtain ⟨t_pre, ht_pre⟩ := hamming_reach_simStep P x hr hSe he hB hcard cfg τ₀ cur
  have hwBit_eq : (if h : cfg.workHead.val < P.sBound x.length then
      s₀ ⟨cfg.workHead.val % r, Nat.mod_lt _ hr⟩ else false) =
      readTapeBit cfg.workTape cfg.workHead := by
    by_cases hw : cfg.workHead.val < P.sBound x.length
    · have hSpos : 0 < S := by dsimp [S]; omega
      have hs0_eq : s₀ = encodeWorkBlocks cfg.workTape (wHBlock hr hSe he cfg.workHead) := by
        simp [s₀, hSpos]
      rw [encodeWorkBlocks_readTapeBit hr hSe cfg.workTape cfg.workHead]
      simp [hw, hs0_eq, wHBlock]
    · simp [hw, readTapeBit]
  have hcBit_eq : (if 0 < P.cBound x.length then
      readTapeBit τ ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩ else false) =
      readTapeBit cfg.catTape cfg.catHead := by
    by_cases hC : 0 < P.cBound x.length
    · have hC' : 0 < C := hC
      have hlt : cfg.catHead.val < C := by
        have := cfg.catHead.isLt; have : max C 1 = C := max_eq_left hC; dsimp [C]; omega
      have hcur_eq : curC.val = cfg.catHead.val := by simp [curC, hC']
      have hrb : readTapeBit τ ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩ =
          τ ⟨cfg.catHead.val, by omega⟩ := by
        rw [readTapeBit_eq τ _ curC.isLt]
        exact congrArg τ (Fin.ext hcur_eq)
      have hbase_eq : τ ⟨cfg.catHead.val, by omega⟩ = cfg.catTape ⟨cfg.catHead.val, hlt⟩ := by
        dsimp only [τ, hTapeInv]
        have := congrFun (hBase_hJoin cfg.catTape
          (fun blk => xorVec (hDec r (hBlk τ₀ blk)) (errVec r (encodeWorkBlocks cfg.workTape blk))))
          ⟨cfg.catHead.val, hlt⟩
        exact this
      simp only [hC, ↓reduceIte]
      rw [hrb, hbase_eq, readTapeBit_eq cfg.catTape _ hlt]
    · simp [hC, readTapeBit]
      intro hlt; exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt) hC
  have hdet_eq : cfg' = applyCatDelta P.delta x cfg := by
    dsimp only [cfg', ClockedCatTM.detStep]
    simp [hhalt]
  let tr := P.delta cfg.state (readInput x cfg.inHead.val)
    (readTapeBit cfg.workTape cfg.workHead) (readTapeBit cfg.catTape cfg.catHead)
  have hcat_tape : writeTapeBit τ ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩
      (if 0 < P.cBound x.length then tr.writeCat else readTapeBit τ ⟨curC.val,
        Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩) =
      hJoin cfg'.catTape
        (fun blk => xorVec (hDec r (hBlk τ₀ blk)) (errVec r (encodeWorkBlocks cfg.workTape blk))) := by
    by_cases hC : 0 < P.cBound x.length
    · have hC' : 0 < C := hC
      have hcur_eq : curC = ⟨cfg.catHead.val, by
          have := cfg.catHead.isLt; have : max C 1 = C := max_eq_left hC'; dsimp [cTot, C] at *; omega⟩ := by
        apply Fin.ext; simp [curC, hC']
      rw [hcur_eq]
      simp only [hC, ↓reduceIte]
      dsimp only [τ, hTapeInv]
      rw [writeTapeBit_hJoin_base hC]
      congr 1
      have hcat' : cfg'.catTape = writeTapeBit cfg.catTape cfg.catHead tr.writeCat := by
        rw [hdet_eq]; rfl
      rw [hcat']
    · have hc0 : P.cBound x.length = 0 := by omega
      simp only [hC, ↓reduceIte]
      rw [writeTapeBit_readTapeBit τ _ curC.isLt]
      dsimp only [τ, hTapeInv]
      congr 1
      funext i
      exact absurd i.isLt (by omega)
  have h1step : sliceExec simM x 1
      ⟨encHState hcard (.simStep cfg.state cfg.workHead cfg.catHead s₀), cfg.inHead,
        ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩, τ⟩ =
      ⟨encHState hcard (hammingTrans P rfl hr hSe he hB
          (.simStep cfg.state cfg.workHead cfg.catHead s₀) (readInput x cfg.inHead.val)
          (readTapeBit τ ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩)).1,
        cfg'.inHead, ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩,
        hJoin cfg'.catTape
          (fun blk => xorVec (hDec r (hBlk τ₀ blk)) (errVec r (encodeWorkBlocks cfg.workTape blk)))⟩ := by
    rw [hsliceExec_one, mkHSliceTM_step cTot hcard _ hammingHalt hammingAcc _ x _ rfl]
    dsimp only
    have hin_eq : stepInputHead x.length cfg.inHead
        (hammingTrans P rfl hr hSe he hB (.simStep cfg.state cfg.workHead cfg.catHead s₀)
          (readInput x cfg.inHead.val)
          (readTapeBit τ ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩)).2.1 =
        cfg'.inHead := by
      simp only [hammingTrans, hhalt, Bool.false_eq_true, ↓reduceIte, hwBit_eq, hcBit_eq]
      split_ifs <;> simp [hdet_eq, applyCatDelta]
    have hcat_out : (hammingTrans P rfl hr hSe he hB (.simStep cfg.state cfg.workHead cfg.catHead s₀)
        (readInput x cfg.inHead.val)
        (readTapeBit τ ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩)).2.2.1 =
        if 0 < P.cBound x.length then tr.writeCat
        else readTapeBit τ ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩ := by
      simp only [hammingTrans, hhalt, Bool.false_eq_true, ↓reduceIte, hwBit_eq, hcBit_eq]
      split_ifs <;> rfl
    have hmv_stay : (hammingTrans P rfl hr hSe he hB
        (.simStep cfg.state cfg.workHead cfg.catHead s₀) (readInput x cfg.inHead.val)
        (readTapeBit τ ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩)).2.2.2 =
        .stay := by
      simp only [hammingTrans, hhalt, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> rfl
    rw [hmv_stay, stepBoundedHead_stay_eq, hin_eq, hcat_out, hcat_tape]
  by_cases hfl : cfg.workHead.val < P.sBound x.length ∧
      tr.writeWork ≠ readTapeBit cfg.workTape cfg.workHead
  · have hwLt : cfg.workHead.val < P.sBound x.length := hfl.1
    have hSpos : 0 < S := by dsimp [S]; omega
    let blk₀ := wHBlock hr hSe he cfg.workHead
    have hblk₀ : blk₀ = ⟨cfg.workHead.val / r,
        (Nat.div_lt_iff_lt_mul hr).mpr (lt_of_lt_of_le hwLt hSe)⟩ := by
      simp [blk₀, wHBlock, hwLt]
    let sNew : Fin r → Bool := fun k => if k.val = cfg.workHead.val % r then tr.writeWork else s₀ k
    have hsNew_eq : encodeWorkBlocks cfg'.workTape = fun blk =>
        if blk = blk₀ then sNew else encodeWorkBlocks cfg.workTape blk := by
      rw [hdet_eq, applyCatDelta]
      dsimp only
      rw [encodeWorkBlocks_writeTapeBit hr hSe cfg.workTape cfg.workHead tr.writeWork hwLt]
      ext blk off
      simp only [← hblk₀]
      by_cases hbe : blk = blk₀
      · subst hbe
        simp only [↓reduceIte, sNew, s₀, hSpos]
        by_cases ho : off = ⟨cfg.workHead.val % r, Nat.mod_lt _ hr⟩
        · subst ho; simp
        · have hv : off.val ≠ cfg.workHead.val % r := fun e => ho (Fin.ext e)
          have hwb_eq : wHBlock hr hSe he cfg.workHead =
              ⟨cfg.workHead.val / r, (Nat.div_lt_iff_lt_mul hr).mpr (lt_of_lt_of_le hwLt hSe)⟩ :=
            by simp [wHBlock, hwLt]
          simp [ho, hv, hwb_eq, hblk₀]
      · simp [hbe]
    have htr_eq : (hammingTrans P rfl hr hSe he hB
        (.simStep cfg.state cfg.workHead cfg.catHead s₀) (readInput x cfg.inHead.val)
        (readTapeBit τ ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩)).1 =
        .seek curC (.simFlip1 cfg'.state cfg'.workHead cfg'.catHead blk₀ s₀ sNew) := by
      have hcond_eq : (cfg.workHead.val < P.sBound x.length ∧
          tr.writeWork ≠ readTapeBit cfg.workTape cfg.workHead) ↔ True := iff_true_intro hfl
      simp only [hammingTrans, hhalt, Bool.false_eq_true, ↓reduceIte, hwBit_eq, hcBit_eq]
      simp only [hcond_eq, ↓reduceDIte, hdet_eq, applyCatDelta, tr, sNew, curC, blk₀]
      rfl
    rw [htr_eq] at h1step
    let σ_mid : Fin e → Fin (2 ^ r - 1) → Bool := fun blk =>
      xorVec (hDec r (hBlk τ₀ blk)) (errVec r (encodeWorkBlocks cfg.workTape blk))
    let τ_mid := hJoin cfg'.catTape σ_mid
    have hf1 := hamming_seek_reach hcard P rfl hr hSe he hB
      (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ C)⟩ (.initBlk ⟨0, he⟩))
      x cfg'.inHead τ_mid (.simFlip1 cfg'.state cfg'.workHead cfg'.catHead blk₀ s₀ sNew) curC
    obtain ⟨tf1, htf1⟩ := hf1
    let tgt1 := jobTarget hr hSe he hB (.simFlip1 cfg'.state cfg'.workHead cfg'.catHead blk₀ s₀ sNew)
    let σ_cleared : Fin e → Fin (2 ^ r - 1) → Bool := fun blk =>
      if blk = blk₀ then hDec r (hBlk τ₀ blk₀) else σ_mid blk
    have hcleared_tape : writeTapeBit τ_mid ⟨tgt1.val,
        Nat.lt_of_lt_of_le tgt1.isLt (le_max_left cTot 1)⟩
        (hJobArrival P rfl hr hSe he hB
          (.simFlip1 cfg'.state cfg'.workHead cfg'.catHead blk₀ s₀ sNew) (τ_mid tgt1)).2.1 =
        hJoin cfg'.catTape σ_cleared := by
      by_cases hne1 : natOfBits s₀ ≠ 0
      · let j1 : Fin (2 ^ r - 1) := ⟨natOfBits s₀ - 1, by have := natOfBits_lt_two_pow s₀; omega⟩
        have htgt1 : tgt1 = blkCoord blk₀ j1 := by simp [tgt1, jobTarget, hne1, j1]
        have hjv : (hJobArrival P rfl hr hSe he hB
            (.simFlip1 cfg'.state cfg'.workHead cfg'.catHead blk₀ s₀ sNew) (τ_mid tgt1)).2.1 =
            !(τ_mid (blkCoord blk₀ j1)) := by
          simp [hJobArrival, hne1, htgt1]
        rw [hjv, htgt1]
        have hwt := writeTapeBit_hJoin_blk cfg'.catTape σ_mid blk₀ j1
          (!(hJoin cfg'.catTape σ_mid (blkCoord blk₀ j1)))
        dsimp only [τ_mid]
        refine hwt.trans (congrArg (hJoin cfg'.catTape) ?_)
        funext blk
        by_cases hbe : blk = blk₀
        · subst hbe
          have hbit : hJoin cfg'.catTape σ_mid (blkCoord blk₀ j1) = σ_mid blk₀ j1 := by
            change hBlk (hJoin cfg'.catTape σ_mid) blk₀ j1 = σ_mid blk₀ j1
            rw [hBlk_hJoin]
          have hdec_b : xorVec (σ_mid blk₀) (errVec r s₀) = hDec r (hBlk τ₀ blk₀) := by
            dsimp only [σ_mid, s₀, blk₀]
            simp only [hSpos, ↓reduceIte, xorVec_xor_right']
          have hfl_b : xorVec (σ_mid blk₀) (errVec r s₀) = flipOneBit (σ_mid blk₀) j1 :=
            flipOneBit_eq_xor_errVec (σ_mid blk₀) s₀ hne1
          have hres : (fun j' => if j' = j1 then !(hJoin cfg'.catTape σ_mid (blkCoord blk₀ j1))
              else σ_mid blk₀ j') = hDec r (hBlk τ₀ blk₀) := by
            rw [← hdec_b, hfl_b, hbit]
            ext j
            simp [flipOneBit]
          simp [σ_cleared, hres]
        · simp [σ_cleared, hbe]
      · have h0 : natOfBits s₀ = 0 := Classical.not_not.mp hne1
        have hjv : (hJobArrival P rfl hr hSe he hB
            (.simFlip1 cfg'.state cfg'.workHead cfg'.catHead blk₀ s₀ sNew) (τ_mid tgt1)).2.1 =
            τ_mid tgt1 := by
          simp [hJobArrival, hne1]
        rw [hjv, ← readTapeBit_eq τ_mid ⟨tgt1.val, Nat.lt_of_lt_of_le tgt1.isLt (le_max_left cTot 1)⟩ tgt1.isLt,
          writeTapeBit_readTapeBit τ_mid _ tgt1.isLt]
        dsimp only [τ_mid]
        congr 1
        funext blk
        by_cases hbe : blk = blk₀
        · subst hbe
          have hs0_eq : s₀ = encodeWorkBlocks cfg.workTape blk₀ := by simp [s₀, hSpos, blk₀]
          simp [σ_cleared, σ_mid, ← hs0_eq, xorVec_errVec_zero_eq _ _ h0]
        · simp [σ_cleared, hbe]
    have hf2 := hamming_seek_reach hcard P rfl hr hSe he hB
      (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ C)⟩ (.initBlk ⟨0, he⟩))
      x cfg'.inHead (hJoin cfg'.catTape σ_cleared)
      (.simFlip2 cfg'.state cfg'.workHead cfg'.catHead blk₀ sNew) tgt1
    obtain ⟨tf2, htf2⟩ := hf2
    let tgt2 := jobTarget hr hSe he hB (.simFlip2 cfg'.state cfg'.workHead cfg'.catHead blk₀ sNew)
    have hfinal_tape : writeTapeBit (hJoin cfg'.catTape σ_cleared) ⟨tgt2.val,
        Nat.lt_of_lt_of_le tgt2.isLt (le_max_left cTot 1)⟩
        (hJobArrival P rfl hr hSe he hB
          (.simFlip2 cfg'.state cfg'.workHead cfg'.catHead blk₀ sNew)
          (hJoin cfg'.catTape σ_cleared tgt2)).2.1 =
        hTapeInv hr hSe he cfg' τ₀ := by
      by_cases hne2 : natOfBits sNew ≠ 0
      · let j2 : Fin (2 ^ r - 1) := ⟨natOfBits sNew - 1, by have := natOfBits_lt_two_pow sNew; omega⟩
        have htgt2 : tgt2 = blkCoord blk₀ j2 := by simp [tgt2, jobTarget, hne2, j2]
        have hjv : (hJobArrival P rfl hr hSe he hB
            (.simFlip2 cfg'.state cfg'.workHead cfg'.catHead blk₀ sNew)
            (hJoin cfg'.catTape σ_cleared tgt2)).2.1 =
            !(hJoin cfg'.catTape σ_cleared (blkCoord blk₀ j2)) := by
          simp [hJobArrival, hne2, htgt2]
        rw [hjv, htgt2]
        have hwt := writeTapeBit_hJoin_blk cfg'.catTape σ_cleared blk₀ j2
          (!(hJoin cfg'.catTape σ_cleared (blkCoord blk₀ j2)))
        refine hwt.trans (congrArg (hJoin cfg'.catTape) ?_)
        funext blk
        by_cases hbe : blk = blk₀
        · subst hbe
          have hbit : hJoin cfg'.catTape σ_cleared (blkCoord blk₀ j2) =
              hDec r (hBlk τ₀ blk₀) j2 := by
            change hBlk (hJoin cfg'.catTape σ_cleared) blk₀ j2 = hDec r (hBlk τ₀ blk₀) j2
            rw [hBlk_hJoin]
            simp [σ_cleared]
          have hfl2 : xorVec (hDec r (hBlk τ₀ blk₀)) (errVec r sNew) =
              flipOneBit (hDec r (hBlk τ₀ blk₀)) j2 :=
            flipOneBit_eq_xor_errVec (hDec r (hBlk τ₀ blk₀)) sNew hne2
          have hres : (fun j' => if j' = j2 then !(hJoin cfg'.catTape σ_cleared (blkCoord blk₀ j2))
              else σ_cleared blk₀ j') = xorVec (hDec r (hBlk τ₀ blk₀)) (errVec r sNew) := by
            rw [hfl2, hbit]
            ext j
            simp [σ_cleared, flipOneBit]
          simpa [hsNew_eq] using hres
        · simp [hsNew_eq, hbe, σ_cleared, σ_mid]
      · have h0 : natOfBits sNew = 0 := Classical.not_not.mp hne2
        have hjv : (hJobArrival P rfl hr hSe he hB
            (.simFlip2 cfg'.state cfg'.workHead cfg'.catHead blk₀ sNew)
            (hJoin cfg'.catTape σ_cleared tgt2)).2.1 =
            hJoin cfg'.catTape σ_cleared tgt2 := by
          simp [hJobArrival, hne2]
        rw [hjv, ← readTapeBit_eq (hJoin cfg'.catTape σ_cleared)
            ⟨tgt2.val, Nat.lt_of_lt_of_le tgt2.isLt (le_max_left cTot 1)⟩ tgt2.isLt,
          writeTapeBit_readTapeBit (hJoin cfg'.catTape σ_cleared) _ tgt2.isLt]
        dsimp only [hTapeInv]
        congr 1
        funext blk
        by_cases hbe : blk = blk₀
        · subst hbe
          simp only [hsNew_eq, ↓reduceIte]
          rw [xorVec_errVec_zero_eq _ _ h0]
          simp [σ_cleared]
        · simp [hsNew_eq, hbe, σ_cleared, σ_mid]
    refine ⟨tgt2, t_pre + 1 + tf1 + tf2, ?_⟩
    rw [hsliceExec_add, hsliceExec_add, hsliceExec_add, ht_pre, h1step, htf1]
    have hj1_st : (hJobArrival P rfl hr hSe he hB
        (.simFlip1 cfg'.state cfg'.workHead cfg'.catHead blk₀ s₀ sNew) (τ_mid tgt1)).1 =
        .seek tgt1 (.simFlip2 cfg'.state cfg'.workHead cfg'.catHead blk₀ sNew) := rfl
    rw [hj1_st, hcleared_tape]
    rw [htf2]
    have hj2_st : (hJobArrival P rfl hr hSe he hB
        (.simFlip2 cfg'.state cfg'.workHead cfg'.catHead blk₀ sNew)
        (hJoin cfg'.catTape σ_cleared tgt2)).1 =
        .seek tgt2 (.simRead cfg'.state cfg'.workHead cfg'.catHead) := rfl
    rw [hj2_st, hfinal_tape]
  · have hw_same : encodeWorkBlocks (e := e) (r := r) cfg'.workTape =
        encodeWorkBlocks (e := e) (r := r) cfg.workTape := by
      rw [hdet_eq, applyCatDelta]
      dsimp only
      congr 1
      ext i
      by_cases hw : cfg.workHead.val < S
      · have hw' : cfg.workHead.val < P.sBound x.length := hw
        have hwt : tr.writeWork = readTapeBit cfg.workTape cfg.workHead := by
          by_contra hne; exact hfl ⟨hw', hne⟩
        rw [hwt, writeTapeBit_readTapeBit cfg.workTape cfg.workHead hw']
      · have hw' : ¬ cfg.workHead.val < P.sBound x.length := hw
        simp [writeTapeBit]
        intro heq; exact absurd (heq ▸ i.isLt) hw'
    have htr_eq : (hammingTrans P rfl hr hSe he hB
        (.simStep cfg.state cfg.workHead cfg.catHead s₀) (readInput x cfg.inHead.val)
        (readTapeBit τ ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩)).1 =
        .seek curC (.simRead cfg'.state cfg'.workHead cfg'.catHead) := by
      have hcond_eq : (cfg.workHead.val < P.sBound x.length ∧
          tr.writeWork ≠ readTapeBit cfg.workTape cfg.workHead) ↔ False := iff_false_intro hfl
      simp only [hammingTrans, hhalt, Bool.false_eq_true, ↓reduceIte, hwBit_eq, hcBit_eq]
      simp only [hcond_eq, ↓reduceDIte, hdet_eq, applyCatDelta, tr, curC]
      rfl
    have hinv_eq : hJoin cfg'.catTape
        (fun blk => xorVec (hDec r (hBlk τ₀ blk)) (errVec r (encodeWorkBlocks cfg.workTape blk))) =
        hTapeInv hr hSe he cfg' τ₀ := by
      dsimp only [hTapeInv]
      rw [hw_same]
    refine ⟨curC, t_pre + 1, ?_⟩
    rw [hsliceExec_add, ht_pre, h1step, htr_eq, hinv_eq]

private theorem hamming_sim_steps {e r s' : Nat} (P : ClockedCatTM)
    (x : Word) (hr : 1 ≤ r) (hSe : P.sBound x.length ≤ e * r) (he : 1 ≤ e) (hB : 0 < 2 ^ r - 1)
    [Fintype (HammingPhase P.numStates (P.sBound x.length) (P.cBound x.length) e r)]
    (hcard : Fintype.card (HammingPhase P.numStates (P.sBound x.length) (P.cBound x.length) e r) ≤ 2 ^ s')
    (cfg₀ : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length))
    (τ₀ : Fin (P.cBound x.length + e * (2 ^ r - 1)) → Bool)
    (cur₀ : Fin (P.cBound x.length + e * (2 ^ r - 1))) :
    ∀ (t : Nat), (∀ u < t, P.isHalted (P.detExec x u cfg₀).state = false) →
      let cTot := P.cBound x.length + e * (2 ^ r - 1)
      let simM := mkHSliceTM cTot hcard
        (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ (P.cBound x.length))⟩
          (.initBlk ⟨0, he⟩))
        hammingHalt hammingAcc (hammingTrans P rfl hr hSe he hB)
      let cfgT := P.detExec x t cfg₀
      ∃ (cur' : Fin cTot) (t_sim : Nat),
        sliceExec simM x t_sim ⟨encHState hcard (.seek cur₀ (.simRead cfg₀.state cfg₀.workHead cfg₀.catHead)),
            cfg₀.inHead, ⟨cur₀.val, Nat.lt_of_lt_of_le cur₀.isLt (le_max_left cTot 1)⟩,
            hTapeInv hr hSe he cfg₀ τ₀⟩ =
          ⟨encHState hcard (.seek cur' (.simRead cfgT.state cfgT.workHead cfgT.catHead)),
            cfgT.inHead, ⟨cur'.val, Nat.lt_of_lt_of_le cur'.isLt (le_max_left cTot 1)⟩,
            hTapeInv hr hSe he cfgT τ₀⟩
  | 0, _ => ⟨cur₀, 0, rfl⟩
  | t + 1, hlt => by
      obtain ⟨cur₁, t_sim1, h1⟩ := hamming_sim_steps P x hr hSe he hB hcard cfg₀ τ₀ cur₀ t
        (fun u hu => hlt u (Nat.lt_succ_of_lt hu))
      have hnot_halt : P.isHalted (P.detExec x t cfg₀).state = false := hlt t (Nat.lt_succ_self t)
      obtain ⟨cur₂, t_sim2, h2⟩ :=
        hamming_sim_one_step P x hr hSe he hB hcard (P.detExec x t cfg₀) hnot_halt τ₀ cur₁
      refine ⟨cur₂, t_sim1 + t_sim2, ?_⟩
      rw [hsliceExec_add, h1]
      have hsucc : P.detExec x (t + 1) cfg₀ = P.detStep x (P.detExec x t cfg₀) :=
        Function.iterate_succ_apply' (P.detStep x) t cfg₀
      rw [hsucc]
      exact h2

private theorem hamming_haltLoop {e r s' : Nat} (P : ClockedCatTM)
    (x : Word) (hr : 1 ≤ r) (hSe : P.sBound x.length ≤ e * r) (he : 1 ≤ e) (hB : 0 < 2 ^ r - 1)
    [Fintype (HammingPhase P.numStates (P.sBound x.length) (P.cBound x.length) e r)]
    (hcard : Fintype.card (HammingPhase P.numStates (P.sBound x.length) (P.cBound x.length) e r) ≤ 2 ^ s')
    (cfgF : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length))
    (τ₀ : Fin (P.cBound x.length + e * (2 ^ r - 1)) → Bool)
    (acc : Bool) :
    let cTot := P.cBound x.length + e * (2 ^ r - 1)
    let simM := mkHSliceTM cTot hcard
      (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ (P.cBound x.length))⟩
        (.initBlk ⟨0, he⟩))
      hammingHalt hammingAcc (hammingTrans P rfl hr hSe he hB)
    let τ_done := hJoin cfgF.catTape (fun blk => hDec r (hBlk τ₀ blk))
    ∀ (k : Nat), k ≤ e → ∀ (cur : Fin cTot)
      (σ_b : Fin e → Fin (2 ^ r - 1) → Bool),
      (∀ blk : Fin e, blk.val < k → σ_b blk = hDec r (hBlk τ₀ blk)) →
      (∀ blk : Fin e, k ≤ blk.val →
        σ_b blk = xorVec (hDec r (hBlk τ₀ blk)) (errVec r (encodeWorkBlocks cfgF.workTape blk))) →
      ∃ (cur' : Fin cTot) (t : Nat),
        sliceExec simM x t ⟨encHState hcard (if hk' : k < e then .seek cur (.haltBlk acc ⟨k, hk'⟩)
            else .done acc),
          cfgF.inHead, ⟨cur.val, Nat.lt_of_lt_of_le cur.isLt (le_max_left cTot 1)⟩,
          hJoin cfgF.catTape σ_b⟩ =
        ⟨encHState hcard (.done acc), cfgF.inHead,
          ⟨cur'.val, Nat.lt_of_lt_of_le cur'.isLt (le_max_left cTot 1)⟩, τ_done⟩ := by
  intro cTot simM τ_done k hk cur σ_b hbefore hafter
  induction hd : e - k generalizing k cur σ_b with
  | zero =>
      have hk_eq : k = e := by omega
      have hnot : ¬ (k < e) := by omega
      have hσ : σ_b = fun blk => hDec r (hBlk τ₀ blk) := funext fun blk => hbefore blk (by omega)
      refine ⟨cur, 0, ?_⟩
      simp [sliceExec, hnot, τ_done, hσ]
  | succ d ih =>
      have hk' : k < e := by omega
      let bk : Fin e := ⟨k, hk'⟩
      let τk := hJoin cfgF.catTape σ_b
      have hblk_eq : hBlk τk bk =
          xorVec (hDec r (hBlk τ₀ bk)) (errVec r (encodeWorkBlocks cfgF.workTape bk)) := by
        dsimp only [τk]
        rw [hBlk_hJoin, hafter bk (le_refl _)]
      have hsyn_eq : hSynd r (hBlk τk bk) = encodeWorkBlocks cfgF.workTape bk := by
        rw [hblk_eq]
        exact (hDec_xor_errVec r (hBlk τ₀ bk) (encodeWorkBlocks cfgF.workTape bk)).1
      obtain ⟨t1, ht1⟩ := hamming_seek_reach hcard P rfl hr hSe he hB
        (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ (P.cBound x.length))⟩
          (.initBlk ⟨0, he⟩))
        x cfgF.inHead τk (.haltBlk acc bk) cur
      have hwb1 : writeTapeBit τk ⟨(blkCoord (C := P.cBound x.length) bk ⟨0, hB⟩).val,
          Nat.lt_of_lt_of_le (blkCoord (C := P.cBound x.length) bk ⟨0, hB⟩).isLt (le_max_left cTot 1)⟩
          (τk (blkCoord (C := P.cBound x.length) bk ⟨0, hB⟩)) = τk := by
        have hr1 : readTapeBit τk ⟨(blkCoord (C := P.cBound x.length) bk ⟨0, hB⟩).val,
            Nat.lt_of_lt_of_le (blkCoord (C := P.cBound x.length) bk ⟨0, hB⟩).isLt (le_max_left cTot 1)⟩ =
            τk (blkCoord (C := P.cBound x.length) bk ⟨0, hB⟩) :=
          readTapeBit_eq τk _ (blkCoord (C := P.cBound x.length) bk ⟨0, hB⟩).isLt
        rw [← hr1]
        exact writeTapeBit_readTapeBit τk _ (blkCoord (C := P.cBound x.length) bk ⟨0, hB⟩).isLt
      have hj1 : hJobArrival P rfl hr hSe he hB (HammingJob.haltBlk (C := P.cBound x.length) acc bk)
          (τk (blkCoord (C := P.cBound x.length) bk ⟨0, hB⟩)) =
          (.haltSweep acc bk ⟨0, hB⟩ (fun _ => false),
            τk (blkCoord (C := P.cBound x.length) bk ⟨0, hB⟩), .stay) := rfl
      dsimp only [jobTarget] at ht1
      rw [hj1, hwb1] at ht1
      let donePh : (Fin r → Bool) → HammingPhase P.numStates (P.sBound x.length) (P.cBound x.length) e r :=
        fun s' =>
          if hne : natOfBits s' ≠ 0 then
            .seek (blkCoord bk ⟨2 ^ r - 2, by omega⟩)
              (.haltFlip acc bk ⟨natOfBits s' - 1, by have := natOfBits_lt_two_pow s'; omega⟩)
          else if hnxt : bk.val + 1 < e then
            .seek (blkCoord bk ⟨2 ^ r - 2, by omega⟩) (.haltBlk acc ⟨bk.val + 1, hnxt⟩)
          else .done acc
      obtain ⟨t2, ht2⟩ := hamming_sweep_reach hcard P rfl hr hSe he hB
        (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ (P.cBound x.length))⟩
          (.initBlk ⟨0, he⟩))
        x cfgF.inHead τk bk
        (fun j s => .haltSweep acc bk j s) donePh
        (fun j hj s sym bit => ⟨rfl, by simp [hammingTrans, hj]⟩)
        (fun s sym bit => ⟨rfl, by
          have heq : (2 ^ r - 2) + 1 = 2 ^ r - 1 := by omega
          have hlt_ir : ¬ (2 ^ r - 1 < 2 ^ r - 1) := Nat.lt_irrefl _
          dsimp only [donePh]
          simp only [hammingTrans, heq, hlt_ir, ↓reduceDIte]
          split_ifs <;> rfl⟩)
        0 hB
      rw [partialHSynd_zero, hsyn_eq] at ht2
      by_cases hne : natOfBits (encodeWorkBlocks (e := e) (r := r) cfgF.workTape bk) ≠ 0
      · let tgt2 : Fin (2 ^ r - 1) :=
          ⟨natOfBits (encodeWorkBlocks (e := e) (r := r) cfgF.workTape bk) - 1,
            by
              have := natOfBits_lt_two_pow (encodeWorkBlocks (e := e) (r := r) cfgF.workTape bk)
              omega⟩
        have hdone_eq : donePh (encodeWorkBlocks (e := e) (r := r) cfgF.workTape bk) =
            .seek (blkCoord bk ⟨2 ^ r - 2, by omega⟩) (.haltFlip acc bk tgt2) := by
          simp [donePh, hne, tgt2]
        rw [hdone_eq] at ht2
        obtain ⟨t3, ht3⟩ := hamming_seek_reach hcard P rfl hr hSe he hB
          (.seek ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos he hB) (Nat.le_add_left _ (P.cBound x.length))⟩
            (.initBlk ⟨0, he⟩))
          x cfgF.inHead τk (.haltFlip acc bk tgt2) (blkCoord bk ⟨2 ^ r - 2, by omega⟩)
        let σ_b' : Fin e → Fin (2 ^ r - 1) → Bool := fun blk' =>
          if blk' = bk then fun j' => if j' = tgt2 then !τk (blkCoord bk tgt2) else σ_b bk j'
          else σ_b blk'
        have hwb3 : writeTapeBit τk ⟨(blkCoord (C := P.cBound x.length) bk tgt2).val,
            Nat.lt_of_lt_of_le (blkCoord (C := P.cBound x.length) bk tgt2).isLt (le_max_left cTot 1)⟩
            (hJobArrival P rfl hr hSe he hB
              (HammingJob.haltFlip (C := P.cBound x.length) acc bk tgt2)
              (τk (blkCoord (C := P.cBound x.length) bk tgt2))).2.1 =
            hJoin cfgF.catTape σ_b' := by
          have hjbit : (hJobArrival P rfl hr hSe he hB
              (HammingJob.haltFlip (C := P.cBound x.length) acc bk tgt2)
              (τk (blkCoord (C := P.cBound x.length) bk tgt2))).2.1 =
              !τk (blkCoord (C := P.cBound x.length) bk tgt2) := by
            dsimp only [hJobArrival]
            split_ifs <;> rfl
          rw [hjbit]
          dsimp only [σ_b', τk]
          exact writeTapeBit_hJoin_blk cfgF.catTape σ_b bk tgt2 _
        have hσ_bk : σ_b' bk = hDec r (hBlk τ₀ bk) := by
          have hbit : τk (blkCoord (C := P.cBound x.length) bk tgt2) = hBlk τk bk tgt2 := rfl
          have hσ_eq : σ_b bk = hBlk τk bk := (hBlk_hJoin cfgF.catTape σ_b bk).symm
          have hdec_back : xorVec (hBlk τk bk) (errVec r (encodeWorkBlocks cfgF.workTape bk)) =
              hDec r (hBlk τ₀ bk) := by
            rw [hblk_eq, xorVec_xor_right']
          have hfl : xorVec (hBlk τk bk) (errVec r (encodeWorkBlocks cfgF.workTape bk)) =
              flipOneBit (hBlk τk bk) tgt2 :=
            flipOneBit_eq_xor_errVec (hBlk τk bk) (encodeWorkBlocks cfgF.workTape bk) hne
          rw [← hdec_back, hfl]
          ext j'
          simp only [σ_b', ↓reduceIte, hbit, flipOneBit, hσ_eq]
        obtain ⟨cur', t_rem, ht_rem⟩ := ih (k + 1) hk' (blkCoord bk tgt2) σ_b'
          (fun blk hlt => by
            by_cases heq : blk = bk
            · subst heq; exact hσ_bk
            · have hne_val : blk.val ≠ k := fun hv => heq (Fin.ext hv)
              have hlt' : blk.val < k := by omega
              simp only [σ_b', heq, ↓reduceIte]
              exact hbefore blk hlt')
          (fun blk hge => by
            have hne_bk : blk ≠ bk := fun heq => by subst heq; simp [bk] at hge
            simp [σ_b', hne_bk, hafter blk (by omega)])
          (by omega)
        refine ⟨cur', t1 + t2 + t3 + t_rem, ?_⟩
        rw [hsliceExec_add, hsliceExec_add, hsliceExec_add]
        simp only [hk', ↓reduceDIte]
        rw [ht1, ht2]
        dsimp only [jobTarget] at ht3
        rw [ht3]
        have hnxt_eq : (hJobArrival P rfl hr hSe he hB
            (HammingJob.haltFlip (C := P.cBound x.length) acc bk tgt2)
            (τk (blkCoord (C := P.cBound x.length) bk tgt2))).1 =
            (if hk1 : k + 1 < e then .seek (blkCoord bk tgt2) (.haltBlk acc ⟨k + 1, hk1⟩)
            else .done acc) := by
          dsimp only [hJobArrival]
          split_ifs <;> simp [bk]
        rw [hnxt_eq, hwb3]
        exact ht_rem
      · have h0 : natOfBits (encodeWorkBlocks (e := e) (r := r) cfgF.workTape bk) = 0 :=
          Classical.not_not.mp hne
        have hdone_eq : donePh (encodeWorkBlocks (e := e) (r := r) cfgF.workTape bk) =
            (if hk1 : k + 1 < e then
              .seek (blkCoord bk ⟨2 ^ r - 2, by omega⟩) (.haltBlk acc ⟨k + 1, hk1⟩)
            else .done acc) := by
          simp only [donePh, hne, ↓reduceDIte]
          split_ifs <;> simp [bk]
        rw [hdone_eq] at ht2
        have hdec0 : hBlk τk bk = hDec r (hBlk τ₀ bk) := by
          rw [hblk_eq, xorVec_errVec_zero_eq _ _ h0]
        obtain ⟨cur', t_rem, ht_rem⟩ := ih (k + 1) hk' (blkCoord bk ⟨2 ^ r - 2, by omega⟩) σ_b
          (fun blk hlt => by
            by_cases heq : blk = bk
            · subst heq; rw [← hdec0]; exact (hBlk_hJoin cfgF.catTape σ_b bk).symm
            · have hne_val : blk.val ≠ k := fun hv => heq (Fin.ext hv)
              exact hbefore blk (by omega))
          (fun blk hge => hafter blk (by omega))
          (by omega)
        refine ⟨cur', t1 + t2 + t_rem, ?_⟩
        rw [hsliceExec_add, hsliceExec_add]
        simp only [hk', ↓reduceDIte]
        rw [ht1, ht2]
        exact ht_rem

/-! ## Section 4: `FMST '25` Hamming-Block Compression and Constant-Block Round-Trip -/

section ClockedFMST25HammingBlockCompression

private theorem first_halt_cat (P : ClockedCatTM) (x : Word)
    (cfg₀ : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)) :
    ∀ t : Nat, P.isHalted (P.detExec x t cfg₀).state = true →
      ∃ t0 : Nat, t0 ≤ t ∧
        P.isHalted (P.detExec x t0 cfg₀).state = true ∧
        ∀ u : Nat, u < t0 → P.isHalted (P.detExec x u cfg₀).state = false
  | 0, hh => ⟨0, le_refl _, hh, fun _ hu => by omega⟩
  | t + 1, hh => by
      by_cases hprev : P.isHalted (P.detExec x t cfg₀).state = true
      · obtain ⟨t0, hle, hh0, hmin⟩ := first_halt_cat P x cfg₀ t hprev
        exact ⟨t0, Nat.le_succ_of_le hle, hh0, hmin⟩
      · refine ⟨t + 1, le_refl _, hh, fun u hu => ?_⟩
        by_cases hlt : u < t
        · by_contra hne
          have hu_halt : P.isHalted (P.detExec x u cfg₀).state = true :=
            Bool.eq_true_of_not_eq_false hne
          have hst := P.detExec_halted_const x cfg₀ hu_halt (Nat.le_of_lt hlt)
          exact hprev (hst ▸ hu_halt)
        · have hu_eq : u = t := by omega
          subst hu_eq
          exact Bool.eq_false_iff.mpr hprev

private theorem hJoin_eq_blocks {C e r : Nat} (σ_c : Fin C → Bool) (σ_b : Fin e → Fin (2 ^ r - 1) → Bool)
    (τ : Fin (C + e * (2 ^ r - 1)) → Bool) (hbase : σ_c = hBase τ)
    (hblk : ∀ blk : Fin e, σ_b blk = hBlk τ blk) :
    hJoin σ_c σ_b = τ := by
  subst hbase
  ext k
  by_cases hkc : k.val < C
  · simp [hJoin, hBase, hkc]
  · have hB0 : 0 < 2 ^ r - 1 := by
      by_contra h0
      have hBz : 2 ^ r - 1 = 0 := by omega
      have hc : C + e * (2 ^ r - 1) = C := by rw [hBz, Nat.mul_zero, Nat.add_zero]
      omega
    have hBne : 2 ^ r - 1 ≠ 0 := Nat.ne_of_gt hB0
    have hdiv_lt : (k.val - C) / (2 ^ r - 1) < e :=
      (Nat.div_lt_iff_lt_mul hB0).mpr (by have := k.isLt; omega)
    let blk : Fin e := ⟨(k.val - C) / (2 ^ r - 1), hdiv_lt⟩
    let j : Fin (2 ^ r - 1) := ⟨(k.val - C) % (2 ^ r - 1), Nat.mod_lt _ hB0⟩
    simp only [hJoin, dite_eq_right hkc, hBne, ↓reduceDIte]
    rw [hblk blk]
    simp only [hBlk]
    congr 1
    apply Fin.ext
    have hdm := Nat.div_add_mod (k.val - C) (2 ^ r - 1)
    rw [mul_comm (2 ^ r - 1)] at hdm
    dsimp [blk, j]
    omega

private theorem hBase_restore_of_eq {C e r : Nat} (σ_c : Fin C → Bool)
    (σ_b : Fin e → Fin (2 ^ r - 1) → Bool)
    (τ₀ : Fin (C + e * (2 ^ r - 1)) → Bool) (hc : σ_c = hBase τ₀)
    (hblk : ∀ blk : Fin e, hammingDist (σ_b blk) (hBlk τ₀ blk) ≤ 1) :
    hammingDist (hJoin σ_c σ_b) τ₀ ≤ e := by
  subst hc
  exact hammingDist_hJoin_blocks_le_one τ₀ σ_b hblk

private theorem sBound_le_mul_ceil (S b : Nat) (hb : 1 ≤ b) :
    S ≤ b * max 1 ((S + b - 1) / b) := by
  by_cases hS : S = 0
  · subst hS; exact Nat.zero_le _
  · have h1 : S ≤ b * ((S + b - 1) / b) := by
      have hdiv := Nat.div_add_mod (S + b - 1) b
      have hmod : (S + b - 1) % b < b := Nat.mod_lt _ hb
      omega
    exact le_trans h1 (Nat.mul_le_mul_left _ (le_max_right _ _))

/-- **Step-Local `[2^r - 1, 2^r - 1 - r, 3]` Hamming-Block Catalytic Compression (`FMST '25`):**
Every uniform exact single-bit-head catalytic Turing machine `P : ClockedCatTM` deciding `L` with
`S(n) = P.sBound n` clean work bits and `C(n) = P.cBound n` catalytic bits can be compressed for
any per-slice Hamming parameter `r(n) ≥ 1` into a local single-bit-head `ClockedCatSliceTM` using:
- clean space `clog2 |Q| + clog2 (max S 1) + clog2 (max C 1) + clog2 e + clog2 cTot + 3r + 5` bits
  (replacing the `(e - O(1)) * r` clean-work-tape bits by syndrome indices),
- catalytic space `C(n) + e(n) * (2 ^ r(n) - 1)` bits where `e(n) = max 1 ((S(n) + r(n) - 1) / r(n))`,
- lossy catalytic distortion bound `e(n)` bits upon halt, with exact `M.accept res.state = L x`. -/
theorem clocked_fmst25_hamming_block_compression (P : ClockedCatTM) (L : Word → Bool)
    (hP : ClockedCatDecides P L) (rFn : Nat → Nat) (hrFn : ∀ n, 1 ≤ rFn n) :
    let eFn := fun n => max 1 ((P.sBound n + rFn n - 1) / rFn n)
    let cFn := fun n => P.cBound n + eFn n * (2 ^ rFn n - 1)
    let sFn := fun n =>
      Nat.clog 2 P.numStates + Nat.clog 2 (max (P.sBound n) 1) + Nat.clog 2 (max (P.cBound n) 1) +
        Nat.clog 2 (eFn n) + Nat.clog 2 (cFn n) + 3 * rFn n + 5
    ClockedInLCSPACE sFn cFn eFn L := by
  intro eFn cFn sFn n
  let r := rFn n
  have hr : 1 ≤ r := hrFn n
  let S := P.sBound n
  let C := P.cBound n
  let e := eFn n
  have he : 1 ≤ e := le_max_left _ _
  have hSe : S ≤ e * r := by
    have := sBound_le_mul_ceil S r hr
    dsimp only [e, eFn, r, S] at this ⊢
    rw [Nat.mul_comm] at this
    exact this
  have hB : 0 < 2 ^ r - 1 := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    omega
  have hcard : Fintype.card (HammingPhase P.numStates S C e r) ≤ 2 ^ sFn n :=
    card_hammingPhase_le P.states_pos he hr
  let cTot := C + e * (2 ^ r - 1)
  have hcTot_pos : 0 < cTot := by dsimp only [cTot]; nlinarith
  let simM : ClockedCatSliceTM (sFn n) cTot :=
    mkHSliceTM cTot hcard (.seek ⟨0, hcTot_pos⟩ (.initBlk ⟨0, he⟩))
      hammingHalt hammingAcc (hammingTrans P rfl hr hSe he hB)
  refine ⟨simM, fun x hx τ₀ => ?_⟩
  subst hx
  obtain ⟨t_p, ht_h, ht_c, ht_a⟩ := hP x (hBase τ₀)
  let cfg₀ := initCatCfg P.numStates x.length S C P.startState (hBase τ₀)
  obtain ⟨t0, hle0, ht0_h, ht0_min⟩ := first_halt_cat P x cfg₀ t_p ht_h
  have heq0 := P.detExec_halted_const x cfg₀ ht0_h hle0
  let cfgF := P.detExec x t0 cfg₀
  have hcfgF_cat : cfgF.catTape = hBase τ₀ := by dsimp only [cfgF]; rw [← heq0]; exact ht_c
  have hcfgF_acc : P.isAccept cfgF.state = L x := by dsimp only [cfgF]; rw [← heq0]; exact ht_a
  let σ₀_init : Fin e → Fin (2 ^ r - 1) → Bool := fun blk => hBlk τ₀ blk
  have hτ₀_join : hJoin (hBase τ₀) σ₀_init = τ₀ :=
    hJoin_eq_blocks (hBase τ₀) σ₀_init τ₀ rfl (fun _ => rfl)
  have he_pos : 0 < e := he
  have hphase0 : (.seek ⟨0, hcTot_pos⟩ (.initBlk ⟨0, he⟩) : HammingPhase P.numStates S C e r) =
      (if hk' : 0 < e then .seek ⟨0, hcTot_pos⟩ (.initBlk ⟨0, hk'⟩)
      else .seek ⟨0, hcTot_pos⟩ (.simRead P.startState
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩)) := by
    simp [he_pos]
  have h0_split : initSliceCfg x.length (sFn x.length) cTot simM τ₀ =
      ⟨encHState hcard (if hk' : 0 < e then .seek ⟨0, hcTot_pos⟩ (.initBlk ⟨0, hk'⟩)
          else .seek ⟨0, hcTot_pos⟩ (.simRead P.startState
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩)),
        ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.lt_of_lt_of_le hcTot_pos (le_max_left cTot 1)⟩,
        hJoin (hBase τ₀) σ₀_init⟩ := by
    dsimp only [simM]
    rw [initSliceCfg, mkHSliceTM_start, hphase0, hτ₀_join]
  obtain ⟨cur₁, t_init, ht_init⟩ := hamming_initLoop hcard P rfl hr hSe he hB x τ₀
    0 (Nat.zero_le e) ⟨0, hcTot_pos⟩ σ₀_init (fun blk hb => by omega) (fun _ _ => rfl)
  obtain ⟨cur₂, t_sim, ht_sim⟩ :=
    hamming_sim_steps P x hr hSe he hB hcard cfg₀ τ₀ cur₁ t0 ht0_min
  obtain ⟨t_reach, ht_reach⟩ :=
    hamming_reach_simStep P x hr hSe he hB hcard cfgF τ₀ cur₂
  let curC : Fin cTot := ⟨if 0 < C then cfgF.catHead.val else 0, catTarget_lt he hB cfgF.catHead⟩
  let s₀ : Fin r → Bool :=
    if 0 < S then encodeWorkBlocks (e := e) (r := r) cfgF.workTape (wHBlock hr hSe he cfgF.workHead)
    else fun _ => false
  have hhalt_step : sliceExec simM x 1
      ⟨encHState hcard (.simStep cfgF.state cfgF.workHead cfgF.catHead s₀), cfgF.inHead,
        ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩,
        hTapeInv hr hSe he cfgF τ₀⟩ =
      ⟨encHState hcard (.seek curC (.haltBlk (P.isAccept cfgF.state) ⟨0, he⟩)), cfgF.inHead,
        ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩,
        hTapeInv hr hSe he cfgF τ₀⟩ := by
    rw [hsliceExec_one, mkHSliceTM_step cTot hcard _ hammingHalt hammingAcc _ x _ rfl]
    have ht0_h' : P.isHalted cfgF.state = true := ht0_h
    have htr_st : (hammingTrans P rfl hr hSe he hB (.simStep cfgF.state cfgF.workHead cfgF.catHead s₀)
        (readInput x cfgF.inHead.val)
        (readTapeBit (hTapeInv hr hSe he cfgF τ₀)
          ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩)) =
        (.seek curC (.haltBlk (P.isAccept cfgF.state) ⟨0, he⟩), .stay,
          readTapeBit (hTapeInv hr hSe he cfgF τ₀)
            ⟨curC.val, Nat.lt_of_lt_of_le curC.isLt (le_max_left cTot 1)⟩, .stay) := by
      simp [hammingTrans, ht0_h', curC, C]
    rw [htr_st]
    dsimp only
    rw [stepInputHead_stay_eq, stepBoundedHead_stay_eq,
      writeTapeBit_readTapeBit (hTapeInv hr hSe he cfgF τ₀) _ curC.isLt]
  obtain ⟨cur₃, t_halt, ht_halt⟩ := hamming_haltLoop P x hr hSe he hB hcard cfgF τ₀
    (P.isAccept cfgF.state) 0 (Nat.zero_le e) curC
    (fun blk => xorVec (hDec r (hBlk τ₀ blk))
      (errVec r (encodeWorkBlocks (e := e) (r := r) cfgF.workTape blk)))
    (fun blk hb => by omega) (fun _ _ => rfl)
  have hhalt_ph : (.seek curC (.haltBlk (P.isAccept cfgF.state) ⟨0, he⟩) :
      HammingPhase P.numStates S C e r) =
      if hk' : 0 < e then .seek curC (.haltBlk (P.isAccept cfgF.state) ⟨0, hk'⟩)
      else .done (P.isAccept cfgF.state) := by
    simp [he_pos]
  have htot : sliceExec simM x (t_init + t_sim + t_reach + 1 + t_halt)
      (initSliceCfg x.length (sFn x.length) cTot simM τ₀) =
      ⟨encHState hcard (.done (P.isAccept cfgF.state)), cfgF.inHead,
        ⟨cur₃.val, Nat.lt_of_lt_of_le cur₃.isLt (le_max_left cTot 1)⟩,
        hJoin cfgF.catTape (fun blk => hDec r (hBlk τ₀ blk))⟩ := by
    dsimp only [cfg₀, initCatCfg, S, C] at ht_sim
    rw [h0_split, hsliceExec_add, hsliceExec_add, hsliceExec_add, hsliceExec_add]
    rw [ht_init, ← hTapeInv_init hr hSe he τ₀]
    dsimp only [initCatCfg]
    rw [ht_sim]
    change sliceExec simM x t_halt (sliceExec simM x 1 (sliceExec simM x t_reach
      ⟨encHState hcard (.seek cur₂ (.simRead cfgF.state cfgF.workHead cfgF.catHead)),
        cfgF.inHead, ⟨cur₂.val, Nat.lt_of_lt_of_le cur₂.isLt (le_max_left cTot 1)⟩,
        hTapeInv hr hSe he cfgF τ₀⟩)) = _
    rw [ht_reach, hhalt_step, hhalt_ph]
    exact ht_halt
  refine ⟨t_init + t_sim + t_reach + 1 + t_halt, ?_, ?_, ?_⟩
  · rw [htot, mkHSliceTM_halted]; rfl
  · rw [htot]
    exact hBase_restore_of_eq cfgF.catTape (fun blk => hDec r (hBlk τ₀ blk)) τ₀
      hcfgF_cat (fun blk => hammingDist_hDec_le_one r (hBlk τ₀ blk))
  · rw [htot, mkHSliceTM_accept]; exact hcfgF_acc

/-- **Hamming + Vandermonde Lossless Catalytic Compression (`FMST '25`):**
Composes Hamming-block compression (`clocked_fmst25_hamming_block_compression`) with step-local
Vandermonde moment recovery (`clocked_fmst25_lcspace_subset_cspace`) to obtain exact zero-error
`ClockedInCSPACE` for any `ClockedCatTM` deciding `L`. -/
theorem clocked_fmst25_hamming_plus_vandermonde_lossless (P : ClockedCatTM) (L : Word → Bool)
    (hP : ClockedCatDecides P L) (rFn : Nat → Nat) (hrFn : ∀ n, 1 ≤ rFn n) :
    let eFn := fun n => max 1 ((P.sBound n + rFn n - 1) / rFn n)
    let cFn := fun n => P.cBound n + eFn n * (2 ^ rFn n - 1)
    let sFn := fun n =>
      Nat.clog 2 P.numStates + Nat.clog 2 (max (P.sBound n) 1) + Nat.clog 2 (max (P.cBound n) 1) +
        Nat.clog 2 (eFn n) + Nat.clog 2 (cFn n) + 3 * rFn n + 5
    ClockedInCSPACE
      (fun n => sFn n + (5 * eFn n + 2) * Nat.clog 2 (2 * cFn n + 2) + 8) cFn L :=
  clocked_fmst25_lcspace_subset_cspace _ _ _ L
    (clocked_fmst25_hamming_block_compression P L hP rFn hrFn)

private theorem self_le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := self_le_two_pow n
      have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ']
      omega

private theorem clog2_le_self (m : Nat) : Nat.clog 2 m ≤ m := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  exact self_le_two_pow m

private theorem clog2_mono {a b : Nat} (h : a ≤ b) : Nat.clog 2 a ≤ Nat.clog 2 b := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  exact le_trans h (Nat.le_pow_clog (by decide) b)

private theorem two_pow_clog2_le (m : Nat) (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  by_cases h0 : Nat.clog 2 m = 0
  · simp [h0]; omega
  · have hk : 1 ≤ Nat.clog 2 m := Nat.pos_of_ne_zero h0
    have hnot : ¬ (Nat.clog 2 m ≤ Nat.clog 2 m - 1) := by omega
    rw [Nat.clog_le_iff_le_pow (by decide)] at hnot
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := Nat.lt_of_not_le hnot
    have hsplit : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add, pow_one, mul_comm]
    omega

/-- **Constant-Block Lossy Compression Round-Trip (`FMST '25`):**
For any uniform `ClockedCatTM` deciding `L` and any fixed block budget `e₀ ≥ 1`, choosing
`r(n) = max 1 ⌈P.sBound n / e₀⌉ = O(log n)` places `L` in constant-error lossy catalytic
logspace `ClockedInLossyCLSlice e₀ L` via Hamming compression and recovers exact zero-error
`ClockedInCLSlice L` via `clocked_fmst25_const_lossy_cl_equiv`. -/
theorem clocked_fmst25_const_block_hamming_roundtrip (P : ClockedCatTM) (L : Word → Bool)
    (hP : ClockedCatDecides P L) (e₀ : Nat) (he₀ : 1 ≤ e₀) :
    ClockedInLossyCLSlice e₀ L ∧ ClockedInCLSlice L := by
  let rFn : Nat → Nat := fun n => max 1 ((P.sBound n + e₀ - 1) / e₀)
  have hrFn : ∀ n, 1 ≤ rFn n := fun n => le_max_left _ _
  have hcomp := clocked_fmst25_hamming_block_compression P L hP rFn hrFn
  let eFn : Nat → Nat := fun n => max 1 ((P.sBound n + rFn n - 1) / rFn n)
  let cFn : Nat → Nat := fun n => P.cBound n + eFn n * (2 ^ rFn n - 1)
  let sFn : Nat → Nat := fun n =>
    Nat.clog 2 P.numStates + Nat.clog 2 (max (P.sBound n) 1) + Nat.clog 2 (max (P.cBound n) 1) +
      Nat.clog 2 (eFn n) + Nat.clog 2 (cFn n) + 3 * rFn n + 5
  have he_le : ∀ n, eFn n ≤ e₀ := by
    intro n
    dsimp only [eFn]
    apply max_le he₀
    have hmul : P.sBound n ≤ e₀ * rFn n := by
      have := sBound_le_mul_ceil (P.sBound n) e₀ he₀
      simpa [rFn] using this
    have h1 : P.sBound n + rFn n - 1 ≤ e₀ * rFn n + (rFn n - 1) := by omega
    have h2 : (e₀ * rFn n + (rFn n - 1)) / rFn n = e₀ := by
      rw [Nat.mul_comm, Nat.mul_add_div (hrFn n),
        Nat.div_eq_of_lt (by have := hrFn n; omega), Nat.add_zero]
    exact le_trans (Nat.div_le_div_right h1) (le_of_eq h2)
  have hr_le : ∀ n, rFn n ≤ P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd + 1 := by
    intro n
    dsimp only [rFn]
    apply max_le (by omega)
    have h1 : P.sBound n + e₀ - 1 ≤ P.sBound n + (e₀ - 1) := by omega
    have hdiv1 : (P.sBound n + e₀ - 1) / e₀ ≤ P.sBound n + 1 := by
      have hle_b : (P.sBound n + (e₀ - 1)) / e₀ ≤ P.sBound n / e₀ + 1 := by
        rw [Nat.div_le_iff_le_mul he₀, Nat.add_mul, one_mul, Nat.mul_comm _ e₀]
        have hdm := Nat.div_add_mod (P.sBound n) e₀
        have hm := Nat.mod_lt (P.sBound n) he₀
        omega
      have hdiv_le : P.sBound n / e₀ ≤ P.sBound n := Nat.div_le_self (P.sBound n) e₀
      have hsub1 : (P.sBound n + e₀ - 1) / e₀ ≤ (P.sBound n + (e₀ - 1)) / e₀ :=
        Nat.div_le_div_right h1
      omega
    have hsb_eq : P.sBound n = P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd := rfl
    omega
  have hpow_r : ∀ n, 2 ^ rFn n ≤ 2 ^ (P.sAdd + 1) * (n + 2) ^ (2 * P.sCoeff) := by
    intro n
    have h2n : 2 ^ Nat.clog 2 (n + 2) ≤ (n + 2) ^ 2 := by
      have hdiv := two_pow_clog2_le (n + 2) (by omega)
      have hsq : 2 * (n + 2) ≤ (n + 2) ^ 2 := by nlinarith
      exact le_trans hdiv hsq
    calc 2 ^ rFn n ≤ 2 ^ (P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd + 1) :=
          Nat.pow_le_pow_right (by decide) (hr_le n)
      _ = 2 ^ (P.sAdd + 1) * (2 ^ Nat.clog 2 (n + 2)) ^ P.sCoeff := by
          rw [Nat.add_assoc (P.sCoeff * Nat.clog 2 (n + 2)), pow_add,
            mul_comm (2 ^ (P.sCoeff * Nat.clog 2 (n + 2))), Nat.mul_comm P.sCoeff, pow_mul]
      _ ≤ 2 ^ (P.sAdd + 1) * ((n + 2) ^ 2) ^ P.sCoeff := by gcongr
      _ = 2 ^ (P.sAdd + 1) * (n + 2) ^ (2 * P.sCoeff) := by rw [← pow_mul, Nat.mul_comm 2 P.sCoeff]
  have hc_poly : ∃ Kc : Nat, ∀ n, cFn n ≤ (n + 2) ^ Kc := by
    let Kc := P.cCoeff + P.cDeg + e₀ + P.sAdd + 1 + 2 * P.sCoeff + 2
    refine ⟨Kc, fun n => ?_⟩
    have hn2 : 2 ≤ n + 2 := by omega
    have hcoeff : P.cCoeff ≤ 2 ^ P.cCoeff := self_le_two_pow P.cCoeff
    have hc1 : P.cBound n ≤ (n + 2) ^ (P.cCoeff + P.cDeg) := by
      calc P.cBound n = P.cCoeff * (n + 2) ^ P.cDeg := rfl
        _ ≤ 2 ^ P.cCoeff * (n + 2) ^ P.cDeg := Nat.mul_le_mul_right _ hcoeff
        _ ≤ (n + 2) ^ P.cCoeff * (n + 2) ^ P.cDeg := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn2 P.cCoeff)
        _ = (n + 2) ^ (P.cCoeff + P.cDeg) := by rw [← pow_add]
    have he0_pow : e₀ ≤ (n + 2) ^ e₀ := le_trans (self_le_two_pow e₀) (Nat.pow_le_pow_left hn2 e₀)
    have h2s : 2 ^ (P.sAdd + 1) ≤ (n + 2) ^ (P.sAdd + 1) := Nat.pow_le_pow_left hn2 (P.sAdd + 1)
    have hc2 : eFn n * (2 ^ rFn n - 1) ≤ (n + 2) ^ (e₀ + P.sAdd + 1 + 2 * P.sCoeff) := by
      calc eFn n * (2 ^ rFn n - 1) ≤ e₀ * 2 ^ rFn n := Nat.mul_le_mul (he_le n) (Nat.sub_le _ _)
        _ ≤ e₀ * (2 ^ (P.sAdd + 1) * (n + 2) ^ (2 * P.sCoeff)) := Nat.mul_le_mul_left _ (hpow_r n)
        _ ≤ (n + 2) ^ e₀ * ((n + 2) ^ (P.sAdd + 1) * (n + 2) ^ (2 * P.sCoeff)) := by gcongr
        _ = (n + 2) ^ (e₀ + P.sAdd + 1 + 2 * P.sCoeff) := by simp only [← pow_add, Nat.add_assoc]
    calc cFn n = P.cBound n + eFn n * (2 ^ rFn n - 1) := rfl
      _ ≤ (n + 2) ^ (P.cCoeff + P.cDeg) + (n + 2) ^ (e₀ + P.sAdd + 1 + 2 * P.sCoeff) := Nat.add_le_add hc1 hc2
      _ ≤ (n + 2) ^ (P.cCoeff + P.cDeg + e₀ + P.sAdd + 1 + 2 * P.sCoeff) +
          (n + 2) ^ (P.cCoeff + P.cDeg + e₀ + P.sAdd + 1 + 2 * P.sCoeff) := by
        apply Nat.add_le_add <;> exact Nat.pow_le_pow_right (by omega) (by omega)
      _ = 2 * (n + 2) ^ (P.cCoeff + P.cDeg + e₀ + P.sAdd + 1 + 2 * P.sCoeff) := by ring
      _ ≤ (n + 2) * (n + 2) ^ (P.cCoeff + P.cDeg + e₀ + P.sAdd + 1 + 2 * P.sCoeff) :=
        Nat.mul_le_mul_right _ hn2
      _ ≤ (n + 2) ^ Kc := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by omega) (by dsimp [Kc]; omega)
  obtain ⟨Kc, hc_le⟩ := hc_poly
  let Ks := P.numStates + P.sCoeff + P.sAdd + P.cCoeff + P.cDeg + e₀ + 2 * Kc +
    3 * P.sCoeff + 3 * P.sAdd + 12
  let K := max Ks Kc
  have hlossy : ClockedInLossyCLSlice e₀ L := by
    refine ⟨K, sFn, cFn, ?_, ?_, fun n => ?_⟩
    · intro n
      have hc_log : Nat.clog 2 (cFn n) ≤ Kc * Nat.clog 2 (n + 2) := by
        rw [Nat.clog_le_iff_le_pow (b := 2) (by decide), Nat.mul_comm Kc, pow_mul]
        exact le_trans (hc_le n) (Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) (n + 2)) Kc)
      have hc_b_log : Nat.clog 2 (max (P.cBound n) 1) ≤ Kc * Nat.clog 2 (n + 2) := by
        have hle : max (P.cBound n) 1 ≤ cFn n := by
          have h2p : 2 ^ 1 ≤ 2 ^ rFn n := Nat.pow_le_pow_right (by decide) (hrFn n)
          have hsub1 : 1 ≤ 2 ^ rFn n - 1 := by omega
          have hmul1 : 1 ≤ eFn n * (2 ^ rFn n - 1) := Nat.mul_pos (le_max_left 1 _) hsub1
          dsimp only [cFn]
          omega
        exact le_trans (clog2_mono hle) hc_log
      have hs_log : Nat.clog 2 (max (P.sBound n) 1) ≤ P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd + 1 := by
        have hle1 : Nat.clog 2 (max (P.sBound n) 1) ≤ max (P.sBound n) 1 := clog2_le_self _
        have hs_b : max (P.sBound n) 1 ≤ P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd + 1 := by
          apply max_le _ (by omega)
          have hsb_eq : P.sBound n = P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd := rfl
          omega
        exact le_trans hle1 hs_b
      have he_log : Nat.clog 2 (eFn n) ≤ e₀ :=
        le_trans (clog2_mono (he_le n)) (clog2_le_self e₀)
      have hQ_log : Nat.clog 2 P.numStates ≤ P.numStates := clog2_le_self _
      have hr3 := hr_le n
      have hs_n : sFn n ≤ K * Nat.clog 2 (n + 2) + K := by
        dsimp only [sFn]
        have hK1 : 2 * Kc + 4 * P.sCoeff ≤ K := by dsimp [K, Ks]; omega
        have hK2 : P.numStates + 4 * P.sAdd + e₀ + 9 ≤ K := by dsimp [K, Ks]; omega
        have hsum_le :
            Nat.clog 2 P.numStates + Nat.clog 2 (max (P.sBound n) 1) +
              Nat.clog 2 (max (P.cBound n) 1) + Nat.clog 2 (eFn n) + Nat.clog 2 (cFn n) +
              3 * rFn n + 5 ≤
            P.numStates + (P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd + 1) +
              (Kc * Nat.clog 2 (n + 2)) + e₀ + (Kc * Nat.clog 2 (n + 2)) +
              3 * (P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd + 1) + 5 := by
          have h3r : 3 * rFn n ≤ 3 * (P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd + 1) :=
            Nat.mul_le_mul_left 3 hr3
          omega
        calc Nat.clog 2 P.numStates + Nat.clog 2 (max (P.sBound n) 1) +
              Nat.clog 2 (max (P.cBound n) 1) + Nat.clog 2 (eFn n) + Nat.clog 2 (cFn n) +
              3 * rFn n + 5
            ≤ P.numStates + (P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd + 1) +
                (Kc * Nat.clog 2 (n + 2)) + e₀ + (Kc * Nat.clog 2 (n + 2)) +
                3 * (P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd + 1) + 5 := hsum_le
          _ = (2 * Kc + 4 * P.sCoeff) * Nat.clog 2 (n + 2) + (P.numStates + 4 * P.sAdd + e₀ + 9) := by ring
          _ ≤ K * Nat.clog 2 (n + 2) + K := by
            have := Nat.clog_pos (b := 2) (by decide : 1 < 2) (by omega : 1 < n + 2)
            nlinarith
      exact hs_n
    · intro n
      exact le_trans (hc_le n) (Nat.pow_le_pow_right (by omega) (le_max_right Ks Kc))
    · obtain ⟨M, hM⟩ := hcomp n
      refine ⟨M, fun x hx τ => ?_⟩
      obtain ⟨t, ht_h, ht_d, ht_a⟩ := hM x hx τ
      exact ⟨t, ht_h, le_trans ht_d (he_le n), ht_a⟩
  exact ⟨hlossy, (clocked_fmst25_const_lossy_cl_equiv e₀ L).mp hlossy⟩

end ClockedFMST25HammingBlockCompression

end PNP.ClockedFMST25HammingBlockRepair
