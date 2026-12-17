/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.DvorakKoucky21CardModelCore
import PNP.DvorakKoucky21BarringtonSimTheorem
import PNP.DvorakKoucky21TMSimAndEncodingsTheorem
import PNP.DvorakKoucky21SpaceAndRWTheorem
import PNP.DvorakKoucky21RWConstAuxTheorem
import PNP.DvorakKoucky21OneCardAndRefutationTheorem
import PNP.CF91A5CommutatorAndSafeStorageCore
/-!
# Dvořák–Koucký (STACS 2021): Theorem 11 — Read-Write 1-Card Constant-Auxiliary-Card Protocols

Formalizes **Theorem 11** from Section 5.1 of Pavel Dvořák and Michal Koucký, *"Barrington Plays
Cards: The Complexity of Card-Based Protocols"*, *STACS 2021*, LIPIcs Vol. 187, Art. 26,
pp. 26:1–26:17 (`doi:10.4230/LIPIcs.STACS.2021.26`, `arXiv:2010.08445v1`):

1. **Classes & Language:** `altZeroOneSuffix` (`0101...01` trailing `2 * B` bits), `thm11Lang`,
   `InRW1CardSPTime`, and `InRW1CardSPConst`.
2. **Generalized 16-Slot Arena & Blind Pair Primitives:** `genArena`, `pairSwap16SubProto`
   (`condSwapSubProto 2` on arbitrary suit pairs), `loadPair1Card`, `storePair1Card`,
   pure-action blind virtual-pair read/write (`readVirt1CardSubProto`, `condWriteVirt1CardSubProto`,
   enforcing `[DK21-E5]`), and 1-card extension read (`read1CardExtendSubProto`, reusing `rD` slots
   `46..47` and resetting `rD = true`).
3. **Theorem 11 Compilation & Main Result:** `oneCardOK`, `compile1CardOp`,
   `compile1CardProg`, `oneCardSuitState`, `eval1CardOp`, `eval1CardProg`, `notAltSuffixProg`,
   `thm11ExtendProto`, `thm11LenBound`, `thm11ExtendProto_spec`, and
   **`theorem11_oneCard_rw_sound_restoring_secure`** (strictly `24` auxiliary cards, `[DK21-E6]`
   budget, `[DK21-P2-2]` `c = 0` cleanup restoring `0101...01`, and exact `ℚ` `ExtendSecure`).
-/
set_option autoImplicit false
namespace PNP.DvorakKoucky21Theorem11RW1CardTheorem
open PNP.DvorakKoucky21CardModelCore PNP.DvorakKoucky21BarringtonSimTheorem
open PNP.DvorakKoucky21TMSimAndEncodingsTheorem PNP.DvorakKoucky21SpaceAndRWTheorem
open PNP.DvorakKoucky21RWConstAuxTheorem PNP.DvorakKoucky21OneCardAndRefutationTheorem
open PNP.CF91A5CommutatorAndSafeStorageCore
/-! ## Section 1: Theorem 11 Language, Classes, and Generalized 16-Slot Arena -/
/-- Suffix check for Theorem 11: `true` iff trailing `2 * B` bits equal `0101...01`. -/
def altZeroOneSuffix {n : ℕ} (B : ℕ) (hB : 2 * B ≤ n) (x : Fin n → Bool) : Bool :=
  decide (∀ j : Fin B, x ⟨n - 2 * B + 2 * j.val, by omega⟩ = false ∧
    x ⟨n - 2 * B + 2 * j.val + 1, by omega⟩ = true)
/-- Theorem 11 combined language: `g n x` when suffix `≠ 0101...01`, else `h (n - 2*B) prefix`. -/
def thm11Lang (B : ℕ → ℕ) (hB : ∀ n, 2 * B n ≤ n) (g h : BoolLang) : BoolLang :=
  fun n x =>
    if !(altZeroOneSuffix (B n) (hB n) x) then g n x
    else h (n - 2 * B n) (prefixBits (2 * B n) (hB n) x)
/-- Time-parameterized read-write 1-card-input secure restoring protocol class (`s n` aux cards). -/
def InRW1CardSPTime (s T : ℕ → ℕ) (L : BoolLang) : Prop :=
  ∀ (owner : ∀ n, Fin n → Player), ∃ (proto : ∀ n, ExtendProtocol n (2 * s n)),
    (∀ n, (proto n).steps ≤ T n) ∧ (∀ n, ExtendComputes (proto n) encodeInput1Card (L n)) ∧
    (∀ n, ExtendSecure (owner n) (proto n) encodeInput1Card) ∧
    (∀ n, ExtendInputRestoring (proto n) encodeInput1Card) ∧ (∀ n, ExtendWorkOutputOnly (proto n))
/-- Constant-auxiliary-card polynomial-length read-write 1-card protocol class. -/
def InRW1CardSPConst (L : BoolLang) : Prop :=
  ∃ s : ℕ, ∀ (owner : ∀ n, Fin n → Player), ∃ (proto : ∀ n, ExtendProtocol n (2 * s)),
    PolyBounded (fun n => (proto n).steps) ∧ (∀ n, ExtendComputes (proto n) encodeInput1Card (L n)) ∧
    (∀ n, ExtendSecure (owner n) (proto n) encodeInput1Card) ∧
    (∀ n, ExtendInputRestoring (proto n) encodeInput1Card) ∧ (∀ n, ExtendWorkOutputOnly (proto n))
/-- Generalized 16-slot scratch arena allowing arbitrary face-down suit pairs in `t1`, `t2`, `buf`. -/
def genArena (t0 : Bool) (p1 p2 : Fin 2 × Fin 2) (t3 : Bool) (ob : Option (Fin 2 × Fin 2)) :
    Fin 16 → Slot 2 := fun j => match j.val with
  | 0 => faceDownSlot (bitSuit t0) | 1 => faceDownSlot (bitSuit (!t0))
  | 2 => faceUpSlot heartSuit | 3 => faceUpSlot clubSuit
  | 4 => faceUpSlot heartSuit | 5 => faceUpSlot clubSuit
  | 6 => faceDownSlot p1.1 | 7 => faceDownSlot p1.2
  | 8 => faceDownSlot p2.1 | 9 => faceDownSlot p2.2
  | 10 => faceDownSlot (bitSuit t3) | 11 => faceDownSlot (bitSuit (!t3))
  | 12 => faceUpSlot clubSuit | 13 => faceUpSlot clubSuit
  | 14 => match ob with | none => none | some q => faceDownSlot q.1
  | _ => match ob with | none => none | some q => faceDownSlot q.2
private theorem genArena_eq_std (t0 t1 t2 t3 : Bool) :
    genArena t0 (bitToCards t1) (bitToCards t2) t3 none = stdArena t0 t1 t2 t3 none := by
  funext j; fin_cases j <;> rfl
private theorem genArena_vis (a0 b0 : Bool) (p1 q1 p2 q2 : Fin 2 × Fin 2) (a3 b3 : Bool)
    (o1 o2 : Option (Fin 2 × Fin 2)) (ho : o1.isSome = o2.isSome) (j : Fin 16) :
    (genArena a0 p1 p2 a3 o1 j).vis = (genArena b0 q1 q2 b3 o2 j).vis := by
  fin_cases j <;> first | rfl | (cases o1 <;> cases o2 <;> simp_all [genArena, Slot.vis, faceDownSlot])
private def pairPackF : ℕ → ℕ
  | 0 => 12 | 1 => 10 | 2 => 6 | 3 => 7 | 4 => 13 | 5 => 11 | 6 => 14 | 7 => 15
  | 8 => 2 | 9 => 3 | 10 => 1 | 11 => 5 | 12 => 0 | 13 => 4 | 14 => 8 | _ => 9
private def pairPackG : ℕ → ℕ
  | 12 => 0 | 10 => 1 | 6 => 2 | 7 => 3 | 13 => 4 | 11 => 5 | 14 => 6 | 15 => 7
  | 2 => 8 | 3 => 9 | 1 => 10 | 5 => 11 | 0 => 12 | 4 => 13 | 8 => 14 | _ => 15
private def pairSwapPack16Perm : Equiv.Perm (Fin 16) where
  toFun j := ⟨pairPackG j.val, by fin_cases j <;> decide⟩
  invFun j := ⟨pairPackF j.val, by fin_cases j <;> decide⟩
  left_inv j := by fin_cases j <;> decide
  right_inv j := by fin_cases j <;> decide
/-- 10-step oblivious conditional pair-swap on `genArena`, swapping `t1 (6..7)` and `buf (14..15)`
controlled by `t3 (10..11)` for arbitrary suit pairs `(p1, q) ∈ ({♡, ♣}²)²` via Theorem 4. -/
def pairSwap16SubProto : SubProto 2 0 16 :=
  (SubProto.single (.shuffle .alice (detPermSpec pairSwapPack16Perm))).seq
    ((liftSubProto (finCastEmb 8 16 (by decide)) (condSwapSubProto 2)).seq
      ((SubProto.single (.shuffle .alice (detPermSpec pairSwapPack16Perm⁻¹))).seq
        (liftSubProto (emb2 16 10 (by decide)) resetTC2SubProto)))
private theorem pairSwap16_stageOK :
    StageOK pairSwap16SubProto (fun _ => Fin.elim0)
      (fun a : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × Bool =>
        ⟨Fin.elim0, genArena true a.1 a.2.1 a.2.2.2 (some a.2.2.1)⟩)
      (fun a => ⟨Fin.elim0, genArena true (if a.2.2.2 then a.2.2.1 else a.1) a.2.1 true
          (some (if a.2.2.2 then a.1 else a.2.2.1))⟩) := by
  let Q := (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × Bool
  let S0 (a : Q) : TableState 2 0 16 := ⟨Fin.elim0, genArena true a.1 a.2.1 a.2.2.2 (some a.2.2.1)⟩
  let αF (a : Q) : Fin 2 → Fin 2 := fun k => if k.val = 0 then a.1.1 else a.1.2
  let βF (a : Q) : Fin 2 → Fin 2 := fun k => if k.val = 0 then a.2.2.1.1 else a.2.2.1.2
  let S1 (a : Q) := (S0 a).permWork pairSwapPack16Perm
  let S2 (a : Q) :=
    patchState (finCastEmb 8 16 (by decide)) (S1 a) (condSwapFinal 2 a.2.2.2 (αF a) (βF a))
  let S3 (a : Q) : TableState 2 0 16 := ⟨Fin.elim0, fun j => match j.val with
    | 10 => faceUpSlot clubSuit | 11 => faceUpSlot heartSuit
    | _ => genArena true (if a.2.2.2 then a.2.2.1 else a.1) a.2.1 true
        (some (if a.2.2.2 then a.1 else a.2.2.1)) j⟩
  have hv0 : ∀ s₁ s₂ : TableState 2 0 16, (∀ j, (s₁.work j).vis = (s₂.work j).vis) → s₁.vis = s₂.vis :=
    fun _ _ h => VisState.ext (funext fun i => Fin.elim0 i) (funext h)
  have hvisS1 : ∀ p q : Q, (S1 p).vis = (S1 q).vis := fun _ _ => hv0 _ _ fun j => by
    dsimp [S1, S0, TableState.permWork, pairSwapPack16Perm]
    fin_cases j <;> simp [pairPackF, genArena, faceDownSlot, Slot.vis]
  have h1 := stageOK_detSingle (.shuffle .alice (detPermSpec pairSwapPack16Perm))
    (fun _ _ h => by cases h; rfl) (enc := fun _ => Fin.elim0) S0 S1
    (fun _ => rfl) hvisS1 (fun _ _ => funext fun i => Fin.elim0 i)
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
  have h2 := stageOK_lift (finCastEmb 8 16 (by decide)) (condSwapSubProto 2) (enc := fun _ => Fin.elim0) S1
    (fun a => condSwapInit 2 a.2.2.2 (αF a) (βF a)) (fun a => condSwapFinal 2 a.2.2.2 (αF a) (βF a))
    (fun a loc hr => theorem4_condSwap_correct 2 (by decide) a.2.2.2 (αF a) (βF a) loc hr)
    (fun p q => theorem4_condSwap_secure 2 (by decide) p.2.2.2 q.2.2.2 (αF p) (βF p) (αF q) (βF q))
    hvisS1 (fun _ i => Fin.elim0 i)
  rw [show (fun a => patchState (finCastEmb 8 16 (by decide)) (S1 a)
        (condSwapInit 2 a.2.2.2 (αF a) (βF a))) = S1 from
    funext fun a => eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> simp [S1, S0,
      TableState.permWork, pairSwapPack16Perm, pairPackF, condSwapInit, genArena, αF, βF, finCastEmb])
      fun _ _ => rfl] at h2
  have hPatch : ∀ (st : TableState 2 0 16) (loc : TableState 2 0 8) (m : Fin 16),
      (patchState (finCastEmb 8 16 (by decide)) st loc).work m =
        if h : m.val < 8 then loc.work ⟨m.val, h⟩ else st.work m := fun st loc m => by
    by_cases h : m.val < 8
    · simp only [h, ↓reduceDIte]
      exact (congrArg (patchState (finCastEmb 8 16 (by decide)) st loc).work (Fin.ext rfl)).trans
        (patchState_work_emb (finCastEmb 8 16 (by decide)) st loc ⟨m.val, h⟩)
    · simp only [h, ↓reduceDIte]; exact patchState_work_of_not_range _ _ _ m fun k hk => h (by
        have := congrArg Fin.val hk; dsimp [finCastEmb] at this; rw [← this]; exact k.isLt)
  have h3 := stageOK_detSingle (.shuffle .alice (detPermSpec pairSwapPack16Perm⁻¹))
    (fun _ _ h => by cases h; rfl) (enc := fun _ => Fin.elim0) S2 S3
    (fun a => TableState.ext rfl (funext fun j => by
      dsimp [detStep, detPermSpec, TableState.permWork, S2]
      change (patchState (finCastEmb 8 16 (by decide)) (S1 a) _).work (pairSwapPack16Perm j) = _
      rw [hPatch]; rcases a with ⟨p1, p2, q, c⟩; cases c <;> fin_cases j <;> rfl))
    (fun _ _ => hv0 _ _ fun j => by fin_cases j <;> rfl)
    (fun _ _ => funext fun i => Fin.elim0 i) (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
  have h4 := stageOK_lift (emb2 16 10 (by decide)) resetTC2SubProto (enc := fun _ => Fin.elim0) S3
    (fun _ => chPairInit) (fun _ => bit2Init true) (fun _ loc hr => resetTC2_stageOK.final_eq () loc hr)
    (fun _ _ => .refl _) (fun _ _ => hv0 _ _ fun j => by fin_cases j <;> rfl) (fun _ i => Fin.elim0 i)
  have hne10 : ∀ j : Fin 16, 10 ≤ j.val → j.val ≤ 11 → (∀ k : Fin 2, emb2 16 10 (by decide) k ≠ j) → False :=
    fun j h1 h2 hj => hj ⟨j.val - 10, by omega⟩ (Fin.ext (by change 10 + (j.val - 10) = j.val; omega))
  rw [show (fun a => patchState (emb2 16 10 (by decide)) (S3 a) chPairInit) = S3 from funext fun _ =>
      eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl) (fun _ _ => rfl),
    show (fun a => patchState (emb2 16 10 (by decide)) (S3 a) (bit2Init true)) =
      (fun a => ⟨Fin.elim0, genArena true (if a.2.2.2 then a.2.2.1 else a.1) a.2.1 true
        (some (if a.2.2.2 then a.1 else a.2.2.1))⟩) from funext fun _ =>
      eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl)
        (fun j hj => by fin_cases j <;> first | rfl | exact False.elim (hne10 _ (by decide) (by decide) hj))] at h4
  exact stageOK_seq h1 (stageOK_seq h2 (stageOK_seq h3 h4))
private theorem swapReg0_gen_ok {i : ℕ} {α : Type} [Inhabited α] (r : Fin 16)
    (inpF : α → Fin i → Slot 2) (t0F : α → Bool) (p1F p2F : α → Fin 2 × Fin 2) (t3F : α → Bool)
    (obF : α → Option (Fin 2 × Fin 2)) (rF : α → Fin 16 → Bool)
    (hvis : ∀ p q k, (inpF p k).vis = (inpF q k).vis) (hob : ∀ p q, (obF p).isSome = (obF q).isSome) :
    RWStageOK (reg0SwapStep r)
      (fun a => ⟨inpF a, bankWorkState (genArena (t0F a) (p1F a) (p2F a) (t3F a) (obF a)) (rF a)⟩)
      (fun a => ⟨inpF a, bankWorkState (genArena (rF a r) (p1F a) (p2F a) (t3F a) (obF a))
        (fun u => if u = r then t0F a else rF a u)⟩) := by
  let a0 : Fin 48 := ⟨0, by decide⟩; let a1 : Fin 48 := ⟨1, by decide⟩
  let r0 : Fin 48 := ⟨16 + 2 * r.val, by have := r.isLt; omega⟩
  let r1 : Fin 48 := ⟨16 + 2 * r.val + 1, by have := r.isLt; omega⟩
  refine rwStageOK_detSingle (.shuffle .alice (detPermSpec (swapReg0Perm 16 r)))
    (fun _ _ h => by cases h; rfl) _ _ (fun a => TableState.ext rfl (funext fun j => ?_))
    (fun p q => bankWorkState_vis (hvis p q) (genArena_vis _ _ _ _ _ _ _ _ _ _ (hob p q)) _ _)
    (fun p q => funext (hvis p q))
  dsimp only [detStep, detPermSpec, TableState.permWork]; rw [List.head_cons]
  have hinv : (swapReg0Perm 16 r)⁻¹ j =
      if j = a0 then r0 else if j = r0 then a0 else if j = a1 then r1 else if j = r1 then a1 else j := by
    have h0r : a0 ≠ r0 := Fin.ne_of_val_ne (by dsimp [a0, r0]; omega)
    have h01 : a0 ≠ a1 := by decide
    have h0r1 : a0 ≠ r1 := Fin.ne_of_val_ne (by dsimp [a0, r1]; omega)
    have hr01 : r0 ≠ a1 := Fin.ne_of_val_ne (by dsimp [r0, a1]; omega)
    have hr01' : r0 ≠ r1 := Fin.ne_of_val_ne (by dsimp [r0, r1]; omega)
    have h1r1 : a1 ≠ r1 := Fin.ne_of_val_ne (by dsimp [a1, r1]; omega)
    simp only [swapReg0Perm, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply]
    by_cases h1 : j = a0
    · subst h1; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hr01 hr01']; simp
    by_cases h2 : j = r0
    · subst h2; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h0r1]; simp [h1]
    by_cases h3 : j = a1
    · subst h3; rw [Equiv.swap_apply_of_ne_of_ne h01.symm hr01.symm, Equiv.swap_apply_left]
      simp only [h1, h2, ↓reduceIte]; rfl
    by_cases h4 : j = r1
    · subst h4; rw [Equiv.swap_apply_of_ne_of_ne h0r1.symm hr01'.symm, Equiv.swap_apply_right]
      simp only [h1, h2, h3, ↓reduceIte]; rfl
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
    simp only [h1, h2, h3, h4, ↓reduceIte]
  rw [hinv]
  by_cases hj0 : j = a0
  · subst hj0; simp only [↓reduceIte]
    simp [bankWorkState, a0, r0, show ¬(16 + 2 * r.val < 16) by omega,
      show (2 * r.val) / 2 = r.val by omega, show (2 * r.val) % 2 = 0 by omega, genArena]
  by_cases hj1 : j = r0
  · subst hj1; simp only [hj0, ↓reduceIte]
    simp [bankWorkState, a0, r0, show ¬(16 + 2 * r.val < 16) by omega,
      show (2 * r.val) / 2 = r.val by omega, show (2 * r.val) % 2 = 0 by omega, genArena]
  by_cases hj2 : j = a1
  · subst hj2; simp only [hj0, hj1, ↓reduceIte]
    simp [bankWorkState, a1, r1, show ¬(16 + 2 * r.val + 1 < 16) by omega,
      show (16 + 2 * r.val - 15) / 2 = r.val by omega, show (16 + 2 * r.val - 15) % 2 = 1 by omega, genArena]
  by_cases hj3 : j = r1
  · subst hj3; simp only [hj0, hj1, hj2, ↓reduceIte]
    simp [bankWorkState, a1, r1, show ¬(16 + 2 * r.val + 1 < 16) by omega,
      show (16 + 2 * r.val - 15) / 2 = r.val by omega, show (16 + 2 * r.val - 15) % 2 = 1 by omega, genArena]
  simp only [hj0, hj1, hj2, hj3, ↓reduceIte]
  by_cases hlt : j.val < 16
  · simp only [bankWorkState, hlt, ↓reduceDIte]
    have h2 : 2 ≤ j.val := by
      have : j.val ≠ 0 := fun e => hj0 (Fin.ext e); have : j.val ≠ 1 := fun e => hj2 (Fin.ext e); omega
    exact (fun k hk => by fin_cases k <;> first | rfl | simp at hk :
      ∀ k : Fin 16, 2 ≤ k.val → genArena (t0F a) (p1F a) (p2F a) (t3F a) (obF a) k =
        genArena (rF a r) (p1F a) (p2F a) (t3F a) (obF a) k) ⟨j.val, hlt⟩ h2
  · have hnr : (⟨(j.val - 16) / 2, by have := j.isLt; omega⟩ : Fin 16) ≠ r := fun e => by
      have := congrArg Fin.val e; dsimp at this
      rcases (by omega : j.val = 16 + 2 * r.val ∨ j.val = 16 + 2 * r.val + 1) with hj | hj <;>
        [exact hj1 (Fin.ext hj); exact hj3 (Fin.ext hj)]
    simp [bankWorkState, hlt, hnr]
private theorem rwStageOK_congr_out {i w : ℕ} {α : Type} {P : SubProto 2 i w}
    {s₀ s₁ s₁' : α → TableState 2 i w} (h : RWStageOK P s₀ s₁) (heq : ∀ a, s₁ a = s₁' a) :
    RWStageOK P s₀ s₁' :=
  ⟨fun a st hr => (h.final_eq a st hr).trans (heq a), h.trace_equiv, h.sched⟩
private theorem arenaLift_gen_rw {i w : ℕ} {α : Type} [Inhabited α] (hw : w ≤ 16) (P : SubProto 2 0 w)
    (inpF : α → Fin i → Slot 2) (aIn aOut : α → Fin 16 → Slot 2) (rF : α → Fin 16 → Bool)
    (locIn locOut : α → TableState 2 0 w) (hP : StageOK P (fun _ => Fin.elim0) locIn locOut)
    (hIn : ∀ a, patchState (finCastEmb w 16 hw) ⟨Fin.elim0, aIn a⟩ (locIn a) = ⟨Fin.elim0, aIn a⟩)
    (hOut : ∀ a, patchState (finCastEmb w 16 hw) ⟨Fin.elim0, aIn a⟩ (locOut a) = ⟨Fin.elim0, aOut a⟩)
    (hvisI : ∀ p q k, (inpF p k).vis = (inpF q k).vis) (hvisA : ∀ p q j, (aIn p j).vis = (aIn q j).vis) :
    RWStageOK (arenaStep (inSlots := i) (R := 16) hw P)
      (fun a => ⟨inpF a, bankWorkState (aIn a) (rF a)⟩)
      (fun a => ⟨inpF a, bankWorkState (aOut a) (rF a)⟩) :=
  stageOK_toRW (arenaLift_stageOK hw P inpF inpF aIn aOut rF locIn locOut hP hIn hOut hvisI hvisA
    fun _ _ _ h => h)
private theorem arenaSwap_gen_rw {i : ℕ} {α : Type} [Inhabited α] (p q : ℕ) (hp : 2 * p + 1 < 16)
    (hq : 2 * q + 1 < 16) (inpF : α → Fin i → Slot 2) (aIn aOut : α → Fin 16 → Slot 2)
    (rF : α → Fin 16 → Bool) (hAct : ∀ a j, aIn a ((arenaSwapPerm p q hp hq)⁻¹ j) = aOut a j)
    (hv1 : ∀ x y j, (aIn x j).vis = (aIn y j).vis) (hv2 : ∀ x y j, (aOut x j).vis = (aOut y j).vis)
    (hvisI : ∀ x y k, (inpF x k).vis = (inpF y k).vis) :
    RWStageOK (arenaSwapStep (inSlots := i) (R := 16) (arenaSwapPerm p q hp hq))
      (fun a => ⟨inpF a, bankWorkState (aIn a) (rF a)⟩)
      (fun a => ⟨inpF a, bankWorkState (aOut a) (rF a)⟩) :=
  arenaLift_gen_rw (le_refl 16) (.single (.shuffle .alice (detPermSpec (arenaSwapPerm p q hp hq))))
    inpF aIn aOut rF (fun a => ⟨Fin.elim0, aIn a⟩) (fun a => ⟨Fin.elim0, aOut a⟩)
    (stageOK_detSingle _ (fun _ _ h => by cases h; rfl) (enc := fun _ => Fin.elim0) _ _
      (fun a => TableState.ext rfl (funext (hAct a)))
      (fun x y => VisState.ext (funext fun k => Fin.elim0 k) (funext (hv2 x y)))
      (fun _ _ => funext fun k => Fin.elim0 k) (fun _ k => Fin.elim0 k) (fun _ k => Fin.elim0 k))
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun _ => rfl) fun j hj => False.elim (hj j rfl))
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun _ => rfl) fun j hj => False.elim (hj j rfl)) hvisI hv1
private theorem copy0to1_gen_rw {i : ℕ} {α : Type} [Inhabited α] (inpF : α → Fin i → Slot 2)
    (t0F t1F : α → Bool) (p2F : α → Fin 2 × Fin 2) (t3F : α → Bool) (obF : α → Option (Fin 2 × Fin 2))
    (rF : α → Fin 16 → Bool) (hvis : ∀ p q k, (inpF p k).vis = (inpF q k).vis)
    (hob : ∀ p q, (obF p).isSome = (obF q).isSome) :
    RWStageOK (arenaStep (inSlots := i) (R := 16) (by decide : 8 ≤ 16) copy0to1SubProto)
      (fun a => ⟨inpF a, bankWorkState (genArena (t0F a) (bitToCards (t1F a)) (p2F a) (t3F a) (obF a)) (rF a)⟩)
      (fun a => ⟨inpF a, bankWorkState (genArena (t0F a) (bitToCards (t0F a)) (p2F a) (t3F a) (obF a)) (rF a)⟩) :=
  arenaLift_gen_rw (by decide : 8 ≤ 16) copy0to1SubProto inpF _ _ rF
    (fun a => copy0to1State (t0F a) (t1F a)) (fun a => copy0to1State (t0F a) (t0F a))
    (stageOK0_comap copy0to1_stageOK fun a => (t0F a, t1F a))
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl) fun _ _ => rfl)
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl) fun j hj => by
      fin_cases j <;> first | rfl | exact False.elim (hj ⟨_, by decide⟩ (Fin.ext rfl)))
    hvis fun p q => genArena_vis _ _ _ _ _ _ _ _ _ _ (hob p q)
private theorem copyRegTo1_gen_rw {i : ℕ} {α : Type} [Inhabited α] (r : Fin 16) (inpF : α → Fin i → Slot 2)
    (t1F : α → Bool) (p2F : α → Fin 2 × Fin 2) (t3F : α → Bool) (obF : α → Option (Fin 2 × Fin 2))
    (rF : α → Fin 16 → Bool) (hvis : ∀ p q k, (inpF p k).vis = (inpF q k).vis)
    (hob : ∀ p q, (obF p).isSome = (obF q).isSome) :
    RWStageOK (copyRegTo1 (inSlots := i) r)
      (fun a => ⟨inpF a, bankWorkState (genArena true (bitToCards (t1F a)) (p2F a) (t3F a) (obF a)) (rF a)⟩)
      (fun a => ⟨inpF a, bankWorkState (genArena true (bitToCards (rF a r)) (p2F a) (t3F a) (obF a)) (rF a)⟩) :=
  rwStageOK_seq (swapReg0_gen_ok r inpF (fun _ => true) (fun a => bitToCards (t1F a)) p2F t3F obF rF hvis hob)
    (rwStageOK_seq (copy0to1_gen_rw inpF (fun a => rF a r) t1F p2F t3F obF
        (fun a u => if u = r then true else rF a u) hvis hob)
      (rwStageOK_congr_out
        (s₁' := fun a => ⟨inpF a, bankWorkState (genArena true (bitToCards (rF a r)) (p2F a) (t3F a) (obF a))
          (rF a)⟩)
        (swapReg0_gen_ok r inpF (fun a => rF a r) (fun a => bitToCards (rF a r)) p2F t3F obF
          (fun a u => if u = r then true else rF a u) hvis hob)
        fun a => TableState.ext rfl (by
          simp only [↓reduceIte]; congr 1; funext u; by_cases h : u = r <;> simp [h])))
private theorem commitT1_gen_rw {i : ℕ} {α : Type} [Inhabited α] (dst : Fin 16) (inpF : α → Fin i → Slot 2)
    (vF : α → Bool) (p2F : α → Fin 2 × Fin 2) (t3F : α → Bool) (obF : α → Option (Fin 2 × Fin 2))
    (rF : α → Fin 16 → Bool) (hvis : ∀ p q k, (inpF p k).vis = (inpF q k).vis)
    (hob : ∀ p q, (obF p).isSome = (obF q).isSome) :
    RWStageOK (commitT1SubProto (inSlots := i) dst)
      (fun a => ⟨inpF a, bankWorkState (genArena true (bitToCards (vF a)) (p2F a) (t3F a) (obF a)) (rF a)⟩)
      (fun a => ⟨inpF a, bankWorkState (genArena true (bitToCards true) (p2F a) (t3F a) (obF a))
        (fun u => if u = dst then vF a else rF a u)⟩) :=
  rwStageOK_seq (arenaSwap_gen_rw 0 3 (by decide) (by decide) inpF _ _ rF
      (fun _ j => by rw [arenaSwapPerm_inv_apply 0 3 _ _ (by decide)]; fin_cases j <;> rfl)
      (fun p q => genArena_vis _ _ _ _ _ _ _ _ _ _ (hob p q))
      (fun p q => genArena_vis _ _ _ _ _ _ _ _ _ _ (hob p q)) hvis)
    (rwStageOK_seq (swapReg0_gen_ok dst inpF vF (fun _ => bitToCards true) p2F t3F obF rF hvis hob)
      (arenaLift_gen_rw (by decide : 2 ≤ 16) (const2SubProto true) inpF _ _
        (fun a u => if u = dst then vF a else rF a u) (fun a => bit2Init (rF a dst)) (fun _ => bit2Init true)
        (stageOK0_comap (const2_stageOK true) fun a => rF a dst)
        (fun _ => eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl) fun _ _ => rfl)
        (fun _ => eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl) fun j hj => by
          fin_cases j <;> first | rfl | exact False.elim (hj ⟨_, by decide⟩ (Fin.ext rfl)))
        hvis fun p q => genArena_vis _ _ _ _ _ _ _ _ _ _ (hob p q)))
/-! ## Section 2: Blind Virtual-Pair Read/Write and 1-Card Extension Read Subprotocols -/
/-- 2-step move loading 1-card input pair `(p0, p0 + 1)` into empty buffer `(14, 15)`. -/
def loadPair1Card {n : ℕ} (p0 : ℕ) (hp : p0 + 1 < n) : SubProto 2 n 48 :=
  (SubProto.single (.move .alice (.inl ⟨p0, by omega⟩) (.inr ⟨14, by decide⟩))).seq
    (SubProto.single (.move .alice (.inl ⟨p0 + 1, hp⟩) (.inr ⟨15, by decide⟩)))
/-- 2-step move storing buffer `(14, 15)` back to 1-card input pair `(p0, p0 + 1)`. -/
def storePair1Card {n : ℕ} (p0 : ℕ) (hp : p0 + 1 < n) : SubProto 2 n 48 :=
  (SubProto.single (.move .alice (.inr ⟨14, by decide⟩) (.inl ⟨p0, by omega⟩))).seq
    (SubProto.single (.move .alice (.inr ⟨15, by decide⟩) (.inl ⟨p0 + 1, hp⟩)))
/-- Pure-action blind virtual-pair read for Theorem 11 (`107` steps, `0` peeks). -/
def readVirt1CardSubProto {n : ℕ} (p0 : ℕ) (hp : p0 + 1 < n) (dst : Fin 16) : SubProto 2 n 48 :=
  (loadPair1Card p0 hp).seq ((copyRegTo1 rC).seq ((arenaSwapStep (arenaSwapPerm 3 5 (by decide) (by decide))).seq
    ((arenaStep (le_refl 16) pairSwap16SubProto).seq ((arenaSwapStep (arenaSwapPerm 3 4 (by decide) (by decide))).seq
      ((arenaSwapStep (arenaSwapPerm 0 7 (by decide) (by decide))).seq
        ((arenaStep (by decide : 8 ≤ 16) copy0to1SubProto).seq
          ((arenaSwapStep (arenaSwapPerm 0 7 (by decide) (by decide))).seq
            ((commitT1SubProto dst).seq ((copyRegTo1 rC).seq
              ((arenaSwapStep (arenaSwapPerm 3 5 (by decide) (by decide))).seq
                ((arenaSwapStep (arenaSwapPerm 3 4 (by decide) (by decide))).seq
                  ((arenaStep (le_refl 16) pairSwap16SubProto).seq (storePair1Card p0 hp)))))))))))))
/-- Pure-action blind conditional virtual-pair write for Theorem 11 (`[DK21-E5]`, `72` steps, `0` peeks). -/
def condWriteVirt1CardSubProto {n : ℕ} (p0 : ℕ) (hp : p0 + 1 < n) (cReg valR : Fin 16) : SubProto 2 n 48 :=
  (loadPair1Card p0 hp).seq ((copyRegTo1 cReg).seq ((arenaSwapStep (arenaSwapPerm 3 5 (by decide) (by decide))).seq
    ((copyRegTo1 valR).seq ((arenaStep (le_refl 16) pairSwap16SubProto).seq
      ((arenaSwapStep (arenaSwapPerm 3 7 (by decide) (by decide))).seq ((storePair1Card p0 hp).seq
        ((arenaSwapStep (inSlots := n) (R := 16) (arenaSwapPerm 0 3 (by decide) (by decide))).seq
          ((arenaStep (inSlots := n) (R := 16) (by decide : 2 ≤ 16) (const2SubProto true)).seq
            (arenaSwapStep (inSlots := n) (R := 16) (arenaSwapPerm 0 3 (by decide) (by decide)))))))))))
private theorem loadPair1Card_rw {n : ℕ} {α : Type} [Inhabited α] (p0 : ℕ) (hp : p0 + 1 < n)
    (suF : α → Fin n → Fin 2) (rF : α → Fin 16 → Bool) :
    RWStageOK (loadPair1Card p0 hp)
      (fun a => ⟨fun k => faceDownSlot (suF a k), regWorkState (rF a)⟩)
      (fun a => ⟨fun k => if k.val = p0 ∨ k.val = p0 + 1 then none else faceDownSlot (suF a k),
        bankWorkState (genArena true (bitToCards true) (bitToCards true) true
          (some (suF a ⟨p0, by omega⟩, suF a ⟨p0 + 1, hp⟩))) (rF a)⟩) := by
  let i0 : Fin n := ⟨p0, by omega⟩; let i1 : Fin n := ⟨p0 + 1, hp⟩
  let j0 : Fin 48 := ⟨14, by decide⟩; let j1 : Fin 48 := ⟨15, by decide⟩
  let S0 (a : α) : TableState 2 n 48 := ⟨fun k => faceDownSlot (suF a k), regWorkState (rF a)⟩
  let S1 (a : α) := (S0 a).moveSlot (.inl i0) (.inr j0)
  let S2 (a : α) : TableState 2 n 48 :=
    ⟨fun k => if k.val = p0 ∨ k.val = p0 + 1 then none else faceDownSlot (suF a k),
      bankWorkState (genArena true (bitToCards true) (bitToCards true) true (some (suF a i0, suF a i1))) (rF a)⟩
  have hS1 : ∀ a, S1 a = ⟨fun k => if k = i0 then none else faceDownSlot (suF a k),
      fun j => if j = j0 then faceDownSlot (suF a i0) else regWorkState (rF a) j⟩ := fun a =>
    moveSlot_inp_to_work (S0 a) i0 j0 (by simp [S0, regWorkState, bankWorkState, stdArena, j0])
  have hS12 : ∀ a, (S1 a).moveSlot (.inl i1) (.inr j1) = S2 a := fun a => by
    have h := moveSlot_inp_to_work (S1 a) i1 j1 (by rw [hS1]; simp [j0, j1, regWorkState, bankWorkState, stdArena])
    rw [hS1] at h ⊢; refine h.trans (TableState.ext (funext fun k => ?_) (funext fun j => ?_))
    · by_cases hk1 : k = i1; · subst hk1; simp [S2, i1]
      by_cases hk0 : k = i0; · subst hk0; simp [S2, i0]
      simp [S2, hk1, hk0, show ¬(k.val = p0 ∨ k.val = p0 + 1) from fun e =>
        e.elim (fun h' => hk0 (Fin.ext h')) (fun h' => hk1 (Fin.ext h'))]
    · by_cases hj1 : j = j1; · subst hj1; simp [S2, bankWorkState, genArena, i1, i0, j1,
        show i1 ≠ i0 from Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)]
      by_cases hj0 : j = j0; · subst hj0; simp only [hj1, ↓reduceIte]; simp [S2, bankWorkState, genArena, j0]
      by_cases hlt : j.val < 16
      · simp only [hj1, hj0, ↓reduceIte, S2, regWorkState, bankWorkState, hlt, ↓reduceDIte]
        have h14 : j.val ≠ 14 := fun e => hj0 (Fin.ext e); have h15 : j.val ≠ 15 := fun e => hj1 (Fin.ext e)
        exact (fun u hu => by fin_cases u <;> first | rfl | simp at hu :
          ∀ u : Fin 16, u.val < 14 → stdArena true true true true none u =
            genArena true (bitToCards true) (bitToCards true) true (some (suF a i0, suF a i1)) u)
          ⟨j.val, hlt⟩ (by dsimp; omega)
      · simp [hj1, hj0, S2, regWorkState, bankWorkState, hlt]
  have hv0 : ∀ p q, (S0 p).vis = (S0 q).vis :=
    fun p q => bankWorkState_vis (fun _ => rfl) (fun _ => rfl) (rF p) (rF q)
  have hv1 := fun p q => vis_moveSlot_congr (hv0 p q) (.inl i0) (.inr j0)
  exact rwStageOK_seq
    (rwStageOK_detSingle (.move .alice (.inl i0) (.inr j0)) (fun _ _ h => nomatch h) S0 S1 (fun _ => rfl) hv1
      fun p q => congrArg VisState.inpVis (hv0 p q))
    (rwStageOK_detSingle (.move .alice (.inl i1) (.inr j1)) (fun _ _ h => nomatch h) S1 S2 hS12
      (fun p q => by
        dsimp only [S2]
        refine bankWorkState_vis (fun k => ?_)
          (genArena_vis _ _ _ _ _ _ _ _ (some (suF p i0, suF p i1)) (some (suF q i0, suF q i1)) rfl) (rF p) (rF q)
        by_cases h : k.val = p0 ∨ k.val = p0 + 1 <;> simp [h, Slot.vis, faceDownSlot])
      fun p q => congrArg VisState.inpVis (hv1 p q))
private theorem storePair1Card_rw {n : ℕ} {α : Type} [Inhabited α] (p0 : ℕ) (hp : p0 + 1 < n)
    (suF : α → Fin n → Fin 2) (p1F : α → Fin 2 × Fin 2) (outPair : α → Fin 2 × Fin 2) (rF : α → Fin 16 → Bool) :
    RWStageOK (storePair1Card p0 hp)
      (fun a => ⟨fun k => if k.val = p0 ∨ k.val = p0 + 1 then none else faceDownSlot (suF a k),
        bankWorkState (genArena true (p1F a) (bitToCards true) true (some (outPair a))) (rF a)⟩)
      (fun a => ⟨fun k => faceDownSlot (if k.val = p0 then (outPair a).1
          else if k.val = p0 + 1 then (outPair a).2 else suF a k),
        bankWorkState (genArena true (p1F a) (bitToCards true) true none) (rF a)⟩) := by
  let i0 : Fin n := ⟨p0, by omega⟩; let i1 : Fin n := ⟨p0 + 1, hp⟩
  let j0 : Fin 48 := ⟨14, by decide⟩; let j1 : Fin 48 := ⟨15, by decide⟩
  let S0 (a : α) : TableState 2 n 48 :=
    ⟨fun k => if k.val = p0 ∨ k.val = p0 + 1 then none else faceDownSlot (suF a k),
      bankWorkState (genArena true (p1F a) (bitToCards true) true (some (outPair a))) (rF a)⟩
  let S1 (a : α) := (S0 a).moveSlot (.inr j0) (.inl i0)
  let S2 (a : α) : TableState 2 n 48 :=
    ⟨fun k => faceDownSlot (if k.val = p0 then (outPair a).1 else if k.val = p0 + 1 then (outPair a).2 else suF a k),
      bankWorkState (genArena true (p1F a) (bitToCards true) true none) (rF a)⟩
  have hS1 : ∀ a, S1 a = ⟨fun k => if k = i0 then faceDownSlot (outPair a).1 else (S0 a).inp k,
      fun j => if j = j0 then none else (S0 a).work j⟩ := fun a => by
    simpa [S1, S0, bankWorkState, genArena, j0, i0] using moveSlot_work_to_inp (S0 a) j0 i0 (by simp [S0, i0])
  have hS12 : ∀ a, (S1 a).moveSlot (.inr j1) (.inl i1) = S2 a := fun a => by
    have h := moveSlot_work_to_inp (S1 a) j1 i1 (by
      rw [hS1]; simp [S0, i0, i1, show i1 ≠ i0 from Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)])
    rw [hS1] at h ⊢; refine h.trans (TableState.ext (funext fun k => ?_) (funext fun j => ?_))
    · by_cases hk1 : k = i1; · subst hk1; simp [S2, S0, i1, j1, j0, bankWorkState, genArena]
      by_cases hk0 : k = i0; · subst hk0; simp [S2, i0, hk1]
      simp [S2, S0, hk1, hk0, show k.val ≠ p0 from fun e => hk0 (Fin.ext e),
        show k.val ≠ p0 + 1 from fun e => hk1 (Fin.ext e)]
    · by_cases hj1 : j = j1; · subst hj1; simp [S2, bankWorkState, genArena, j1]
      by_cases hj0 : j = j0; · subst hj0; simp [S2, bankWorkState, genArena, j0]
      by_cases hlt : j.val < 16
      · simp only [hj1, hj0, ↓reduceIte, S0, S2, bankWorkState, hlt, ↓reduceDIte]
        have h14 : j.val ≠ 14 := fun e => hj0 (Fin.ext e); have h15 : j.val ≠ 15 := fun e => hj1 (Fin.ext e)
        exact (fun u hu => by fin_cases u <;> first | rfl | simp at hu :
          ∀ u : Fin 16, u.val < 14 → genArena true (p1F a) (bitToCards true) true (some (outPair a)) u =
            genArena true (p1F a) (bitToCards true) true none u) ⟨j.val, hlt⟩ (by dsimp; omega)
      · simp [hj1, hj0, S0, S2, bankWorkState, hlt]
  have hv0 : ∀ p q, (S0 p).vis = (S0 q).vis := fun p q => by
    dsimp only [S0]
    refine bankWorkState_vis (fun k => ?_)
      (genArena_vis _ _ _ _ _ _ _ _ (some (outPair p)) (some (outPair q)) rfl) (rF p) (rF q)
    by_cases h : k.val = p0 ∨ k.val = p0 + 1 <;> simp [h, Slot.vis, faceDownSlot]
  have hv1 := fun p q => vis_moveSlot_congr (hv0 p q) (.inr j0) (.inl i0)
  exact rwStageOK_seq
    (rwStageOK_detSingle (.move .alice (.inr j0) (.inl i0)) (fun _ _ h => nomatch h) S0 S1 (fun _ => rfl) hv1
      fun p q => congrArg VisState.inpVis (hv0 p q))
    (rwStageOK_detSingle (.move .alice (.inr j1) (.inl i1)) (fun _ _ h => nomatch h) S1 S2 hS12
      (fun p q => bankWorkState_vis (fun _ => rfl) (genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) (rF p) (rF q))
      fun p q => congrArg VisState.inpVis (hv1 p q))
private theorem readVirt1Card_rw {n : ℕ} {α : Type} [Inhabited α] (p0 : ℕ) (hp : p0 + 1 < n) (dst : Fin 16)
    (hdst : dst ≠ rC) (suF : α → Fin n → Fin 2) (rF : α → Fin 16 → Bool) (vBit : α → Bool)
    (hvalid : ∀ a, rF a rC = false → (suF a ⟨p0, by omega⟩, suF a ⟨p0 + 1, hp⟩) = bitToCards (vBit a)) :
    RWStageOK (readVirt1CardSubProto p0 hp dst)
      (fun a => ⟨fun k => faceDownSlot (suF a k), regWorkState (rF a)⟩)
      (fun a => ⟨fun k => faceDownSlot (suF a k),
        regWorkState (fun u => if u = dst then (if rF a rC then true else vBit a) else rF a u)⟩) := by
  let inpM (a : α) : Fin n → Slot 2 :=
    fun k => if k.val = p0 ∨ k.val = p0 + 1 then none else faceDownSlot (suF a k)
  let qP (a : α) : Fin 2 × Fin 2 := (suF a ⟨p0, by omega⟩, suF a ⟨p0 + 1, hp⟩)
  let u1 (a : α) : Fin 2 × Fin 2 := if rF a rC then qP a else bitToCards true
  let vF (a : α) : Bool := if rF a rC then true else vBit a
  have hu2 : ∀ a, (if rF a rC then bitToCards true else qP a) = bitToCards (vF a) := fun a => by
    cases hc : rF a rC with | true => simp [vF, hc] | false => simp [vF, qP, hc, hvalid a hc]
  let r' (a : α) : Fin 16 → Bool := fun u => if u = dst then vF a else rF a u
  have hvisM : ∀ p q k, (inpM p k).vis = (inpM q k).vis := fun _ _ k => by
    dsimp [inpM]; by_cases h : k.val = p0 ∨ k.val = p0 + 1 <;> simp [h, Slot.vis, faceDownSlot]
  have h1 := loadPair1Card_rw p0 hp suF rF
  have h2 := copyRegTo1_gen_rw rC inpM (fun _ => true) (fun _ => bitToCards true) (fun _ => true)
    (fun a => some (qP a)) rF hvisM (fun _ _ => rfl)
  have h3 := arenaSwap_gen_rw 3 5 (by decide) (by decide) inpM
    (fun a => genArena true (bitToCards (rF a rC)) (bitToCards true) true (some (qP a)))
    (fun a => genArena true (bitToCards true) (bitToCards true) (rF a rC) (some (qP a))) rF
    (fun _ j => by rw [arenaSwapPerm_inv_apply 3 5 _ _ (by decide)]; fin_cases j <;> rfl)
    (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) hvisM
  have h4 := arenaLift_gen_rw (le_refl 16) pairSwap16SubProto inpM
    (fun a => genArena true (bitToCards true) (bitToCards true) (rF a rC) (some (qP a)))
    (fun a => genArena true (u1 a) (bitToCards true) true (some (bitToCards (vF a)))) rF
    (fun a => ⟨Fin.elim0, genArena true (bitToCards true) (bitToCards true) (rF a rC) (some (qP a))⟩)
    (fun a => ⟨Fin.elim0, genArena true (u1 a) (bitToCards true) true (some (bitToCards (vF a)))⟩)
    (by convert stageOK0_comap pairSwap16_stageOK (fun a => (bitToCards true, bitToCards true, qP a, rF a rC)) using 1
        funext a; rw [hu2 a])
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun _ => rfl) fun j hj => False.elim (hj j rfl))
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun _ => rfl) fun j hj => False.elim (hj j rfl))
    hvisM (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl)
  have h5 := arenaSwap_gen_rw 3 4 (by decide) (by decide) inpM
    (fun a => genArena true (u1 a) (bitToCards true) true (some (bitToCards (vF a))))
    (fun a => genArena true (bitToCards true) (u1 a) true (some (bitToCards (vF a)))) rF
    (fun _ j => by rw [arenaSwapPerm_inv_apply 3 4 _ _ (by decide)]; fin_cases j <;> rfl)
    (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) hvisM
  have h6 := arenaSwap_gen_rw 0 7 (by decide) (by decide) inpM
    (fun a => genArena true (bitToCards true) (u1 a) true (some (bitToCards (vF a))))
    (fun a => genArena (vF a) (bitToCards true) (u1 a) true (some (bitToCards true))) rF
    (fun _ j => by rw [arenaSwapPerm_inv_apply 0 7 _ _ (by decide)]; fin_cases j <;> rfl)
    (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) hvisM
  have h7 := copy0to1_gen_rw inpM vF (fun _ => true) u1 (fun _ => true) (fun _ => some (bitToCards true)) rF
    hvisM (fun _ _ => rfl)
  have h8 := arenaSwap_gen_rw 0 7 (by decide) (by decide) inpM
    (fun a => genArena (vF a) (bitToCards (vF a)) (u1 a) true (some (bitToCards true)))
    (fun a => genArena true (bitToCards (vF a)) (u1 a) true (some (bitToCards (vF a)))) rF
    (fun _ j => by rw [arenaSwapPerm_inv_apply 0 7 _ _ (by decide)]; fin_cases j <;> rfl)
    (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) hvisM
  have h9 := commitT1_gen_rw dst inpM vF u1 (fun _ => true) (fun a => some (bitToCards (vF a))) rF
    hvisM (fun _ _ => rfl)
  have h10 := rwStageOK_congr_out
    (s₁' := fun a => ⟨inpM a,
      bankWorkState (genArena true (bitToCards (rF a rC)) (u1 a) true (some (bitToCards (vF a)))) (r' a)⟩)
    (copyRegTo1_gen_rw rC inpM (fun _ => true) u1 (fun _ => true)
      (fun a => some (bitToCards (vF a))) r' hvisM (fun _ _ => rfl))
    (fun a => by simp [r', hdst.symm])
  have h11 := arenaSwap_gen_rw 3 5 (by decide) (by decide) inpM
    (fun a => genArena true (bitToCards (rF a rC)) (u1 a) true (some (bitToCards (vF a))))
    (fun a => genArena true (bitToCards true) (u1 a) (rF a rC) (some (bitToCards (vF a)))) r'
    (fun _ j => by rw [arenaSwapPerm_inv_apply 3 5 _ _ (by decide)]; fin_cases j <;> rfl)
    (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) hvisM
  have h12 := arenaSwap_gen_rw 3 4 (by decide) (by decide) inpM
    (fun a => genArena true (bitToCards true) (u1 a) (rF a rC) (some (bitToCards (vF a))))
    (fun a => genArena true (u1 a) (bitToCards true) (rF a rC) (some (bitToCards (vF a)))) r'
    (fun _ j => by rw [arenaSwapPerm_inv_apply 3 4 _ _ (by decide)]; fin_cases j <;> rfl)
    (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) hvisM
  have h13 := arenaLift_gen_rw (le_refl 16) pairSwap16SubProto inpM
    (fun a => genArena true (u1 a) (bitToCards true) (rF a rC) (some (bitToCards (vF a))))
    (fun a => genArena true (bitToCards true) (bitToCards true) true (some (qP a))) r'
    (fun a => ⟨Fin.elim0, genArena true (u1 a) (bitToCards true) (rF a rC) (some (bitToCards (vF a)))⟩)
    (fun a => ⟨Fin.elim0, genArena true (bitToCards true) (bitToCards true) true (some (qP a))⟩)
    (by convert stageOK0_comap pairSwap16_stageOK (fun a => (u1 a, bitToCards true, bitToCards (vF a), rF a rC)) using 1
        funext a; congr 1
        cases hc : rF a rC
        · simp [u1, vF, qP, hc, hvalid a hc]
        · simp [u1, vF, qP, hc])
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun _ => rfl) fun j hj => False.elim (hj j rfl))
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun _ => rfl) fun j hj => False.elim (hj j rfl))
    hvisM (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl)
  have h14 := rwStageOK_congr_out
    (s₁' := fun a => ⟨fun k => faceDownSlot (suF a k), regWorkState (r' a)⟩)
    (storePair1Card_rw p0 hp suF (fun _ => bitToCards true) qP r')
    fun a => TableState.ext (funext fun k => by
      dsimp only [qP]; split_ifs with h0 h1'
      · congr 1; exact congrArg (suF a) (Fin.ext h0.symm)
      · congr 1; exact congrArg (suF a) (Fin.ext h1'.symm)
      · rfl) (by rw [genArena_eq_std]; rfl)
  exact rwStageOK_seq h1 (rwStageOK_seq h2 (rwStageOK_seq h3 (rwStageOK_seq h4 (rwStageOK_seq h5 (rwStageOK_seq h6
    (rwStageOK_seq h7 (rwStageOK_seq h8 (rwStageOK_seq h9 (rwStageOK_seq h10 (rwStageOK_seq h11
      (rwStageOK_seq h12 (rwStageOK_seq h13 h14))))))))))))
private theorem condWriteVirt1Card_rw {n : ℕ} {α : Type} [Inhabited α] (p0 : ℕ) (hp : p0 + 1 < n)
    (cReg valR : Fin 16) (suF : α → Fin n → Fin 2) (rF : α → Fin 16 → Bool) (vBit : α → Bool)
    (hvalid : ∀ a, rF a cReg = false → (suF a ⟨p0, by omega⟩, suF a ⟨p0 + 1, hp⟩) = bitToCards (vBit a)) :
    RWStageOK (condWriteVirt1CardSubProto p0 hp cReg valR)
      (fun a => ⟨fun k => faceDownSlot (suF a k), regWorkState (rF a)⟩)
      (fun a => ⟨fun k => faceDownSlot (if rF a cReg then suF a k
          else if k.val = p0 then bitSuit (rF a valR)
          else if k.val = p0 + 1 then bitSuit (!(rF a valR)) else suF a k),
        regWorkState (rF a)⟩) := by
  let inpM (a : α) : Fin n → Slot 2 :=
    fun k => if k.val = p0 ∨ k.val = p0 + 1 then none else faceDownSlot (suF a k)
  let qP (a : α) : Fin 2 × Fin 2 := (suF a ⟨p0, by omega⟩, suF a ⟨p0 + 1, hp⟩)
  let wOut (a : α) : Fin 2 × Fin 2 := if rF a cReg then qP a else bitToCards (rF a valR)
  let dBit (a : α) : Bool := if rF a cReg then rF a valR else vBit a
  have hdisc : ∀ a, (if rF a cReg then bitToCards (rF a valR) else qP a) = bitToCards (dBit a) := fun a => by
    cases hc : rF a cReg with | true => simp [dBit, hc] | false => simp [dBit, qP, hc, hvalid a hc]
  let inpOut (a : α) : Fin n → Slot 2 := fun k => faceDownSlot (if k.val = p0 then (wOut a).1
    else if k.val = p0 + 1 then (wOut a).2 else suF a k)
  have hvisM : ∀ p q k, (inpM p k).vis = (inpM q k).vis := fun _ _ k => by
    dsimp [inpM]; by_cases h : k.val = p0 ∨ k.val = p0 + 1 <;> simp [h, Slot.vis, faceDownSlot]
  have hvisO : ∀ p q k, (inpOut p k).vis = (inpOut q k).vis := fun _ _ _ => rfl
  have h1 := loadPair1Card_rw p0 hp suF rF
  have h2 := copyRegTo1_gen_rw cReg inpM (fun _ => true) (fun _ => bitToCards true) (fun _ => true)
    (fun a => some (qP a)) rF hvisM (fun _ _ => rfl)
  have h3 := arenaSwap_gen_rw 3 5 (by decide) (by decide) inpM
    (fun a => genArena true (bitToCards (rF a cReg)) (bitToCards true) true (some (qP a)))
    (fun a => genArena true (bitToCards true) (bitToCards true) (rF a cReg) (some (qP a))) rF
    (fun _ j => by rw [arenaSwapPerm_inv_apply 3 5 _ _ (by decide)]; fin_cases j <;> rfl)
    (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) hvisM
  have h4 := copyRegTo1_gen_rw valR inpM (fun _ => true) (fun _ => bitToCards true) (fun a => rF a cReg)
    (fun a => some (qP a)) rF hvisM (fun _ _ => rfl)
  have h5 := arenaLift_gen_rw (le_refl 16) pairSwap16SubProto inpM
    (fun a => genArena true (bitToCards (rF a valR)) (bitToCards true) (rF a cReg) (some (qP a)))
    (fun a => genArena true (wOut a) (bitToCards true) true (some (bitToCards (dBit a)))) rF
    (fun a => ⟨Fin.elim0, genArena true (bitToCards (rF a valR)) (bitToCards true) (rF a cReg) (some (qP a))⟩)
    (fun a => ⟨Fin.elim0, genArena true (wOut a) (bitToCards true) true (some (bitToCards (dBit a)))⟩)
    (by convert stageOK0_comap pairSwap16_stageOK (fun a => (bitToCards (rF a valR), bitToCards true, qP a, rF a cReg))
          using 1; funext a; rw [hdisc a])
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun _ => rfl) fun j hj => False.elim (hj j rfl))
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun _ => rfl) fun j hj => False.elim (hj j rfl))
    hvisM (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl)
  have h6 := arenaSwap_gen_rw 3 7 (by decide) (by decide) inpM
    (fun a => genArena true (wOut a) (bitToCards true) true (some (bitToCards (dBit a))))
    (fun a => genArena true (bitToCards (dBit a)) (bitToCards true) true (some (wOut a))) rF
    (fun _ j => by rw [arenaSwapPerm_inv_apply 3 7 _ _ (by decide)]; fin_cases j <;> rfl)
    (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) hvisM
  have h7 := storePair1Card_rw p0 hp suF (fun a => bitToCards (dBit a)) wOut rF
  have h8 := arenaSwap_gen_rw 0 3 (by decide) (by decide) inpOut
    (fun a => genArena true (bitToCards (dBit a)) (bitToCards true) true none)
    (fun a => genArena (dBit a) (bitToCards true) (bitToCards true) true none) rF
    (fun _ j => by rw [arenaSwapPerm_inv_apply 0 3 _ _ (by decide)]; fin_cases j <;> rfl)
    (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) hvisO
  have h9 := arenaLift_gen_rw (by decide : 2 ≤ 16) (const2SubProto true) inpOut
    (fun a => genArena (dBit a) (bitToCards true) (bitToCards true) true none)
    (fun _ => genArena true (bitToCards true) (bitToCards true) true none) rF
    (fun a => bit2Init (dBit a)) (fun _ => bit2Init true) (stageOK0_comap (const2_stageOK true) dBit)
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl) fun _ _ => rfl)
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl) fun j hj => by
      fin_cases j <;> first | rfl | exact False.elim (hj ⟨_, by decide⟩ (Fin.ext rfl)))
    hvisO (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl)
  have h10 := rwStageOK_congr_out
    (s₁' := fun a => ⟨fun k => faceDownSlot (if rF a cReg then suF a k
        else if k.val = p0 then bitSuit (rF a valR)
        else if k.val = p0 + 1 then bitSuit (!(rF a valR)) else suF a k),
      regWorkState (rF a)⟩)
    (arenaSwap_gen_rw 0 3 (by decide) (by decide) inpOut
      (fun _ => genArena true (bitToCards true) (bitToCards true) true none)
      (fun _ => genArena true (bitToCards true) (bitToCards true) true none) rF
      (fun _ j => by rw [arenaSwapPerm_inv_apply 0 3 _ _ (by decide)]; fin_cases j <;> rfl)
      (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) (fun _ _ => genArena_vis _ _ _ _ _ _ _ _ _ _ rfl) hvisO)
    fun a => TableState.ext (funext fun k => by
      dsimp only [inpOut, wOut, qP]; cases hc : rF a cReg with
      | true =>
        simp only [↓reduceIte]; split_ifs with h0 h1'
        · congr 1; exact congrArg (suF a) (Fin.ext h0.symm)
        · congr 1; exact congrArg (suF a) (Fin.ext h1'.symm)
        · rfl
      | false => cases rF a valR <;> simp [bitToCards, bitSuit]) (by rw [genArena_eq_std]; rfl)
  exact rwStageOK_seq h1 (rwStageOK_seq h2 (rwStageOK_seq h3 (rwStageOK_seq h4 (rwStageOK_seq h5 (rwStageOK_seq h6
    (rwStageOK_seq h7 (rwStageOK_seq h8 (rwStageOK_seq h9 h10))))))))
/-- Pure-action 45-step suffix copying extended buffer `(14, 15)` into `dst`, restoring `inp i` and `rD`. -/
def read1CardTail {n : ℕ} (i : ℕ) (hi : i < n) (dst : Fin 16) : SubProto 2 n 48 :=
  (arenaSwapStep (arenaSwapPerm 0 7 (by decide) (by decide))).seq
    ((arenaStep (by decide : 8 ≤ 16) copy0to1SubProto).seq
      ((arenaSwapStep (arenaSwapPerm 0 7 (by decide) (by decide))).seq
        ((SubProto.single (.move .alice (.inr ⟨14, by decide⟩) (.inl ⟨i, hi⟩))).seq
          ((SubProto.single (.move .alice (.inr ⟨15, by decide⟩) (.inr ⟨47, by decide⟩))).seq
            ((commitT1SubProto dst).seq ((reg0SwapStep rD).seq
              ((arenaStep (by decide : 2 ≤ 16) (const2SubProto true)).seq (reg0SwapStep rD))))))))
/-- Complete 47-step Section 5.1 1-card read subprotocol restoring `inp i` and `rD = true`. -/
def read1CardExtendSubProto {n : ℕ} (p : Player) (i : ℕ) (hi : i < n) (dst : Fin 16) : ExtendSubProto n 48 :=
  (ExtendSubProto.single (.base (.move .alice (.inl ⟨i, hi⟩) (.inr ⟨14, by decide⟩)))).seq
    ((ExtendSubProto.single (.extend p (.inr ⟨14, by decide⟩) (.inr ⟨15, by decide⟩)
        ⟨46, by decide⟩ ⟨47, by decide⟩)).seq
      (ExtendSubProto.ofSubProto (read1CardTail i hi dst)))
private def workHalfExt (a : Fin 16 → Slot 2) (regs : Fin 16 → Bool) (s : Fin 2) : Fin 48 → Slot 2 := fun j =>
  if j.val = 46 then faceDownSlot s else if j.val = 47 then none else bankWorkState a regs j
private theorem workHalfExt_vis {n : ℕ} {i₁ i₂ : Fin n → Slot 2} (hi : ∀ k, (i₁ k).vis = (i₂ k).vis)
    {a₁ a₂ : Fin 16 → Slot 2} (ha : ∀ j, (a₁ j).vis = (a₂ j).vis) (r₁ r₂ : Fin 16 → Bool) (s₁ s₂ : Fin 2) :
    (⟨i₁, workHalfExt a₁ r₁ s₁⟩ : TableState 2 n 48).vis =
      (⟨i₂, workHalfExt a₂ r₂ s₂⟩ : TableState 2 n 48).vis :=
  VisState.ext (funext hi) (funext fun j => by
    simp only [TableState.vis, workHalfExt]; split_ifs
    · rfl
    · rfl
    · exact congrFun (congrArg VisState.workVis (bankWorkState_vis hi ha r₁ r₂)) j)
private theorem arenaLift_halfExt_rw {n w : ℕ} {α : Type} [Inhabited α] (hw : w ≤ 16) (P : SubProto 2 0 w)
    (inpF : α → Fin n → Slot 2) (aIn aOut : α → Fin 16 → Slot 2) (rF : α → Fin 16 → Bool) (sF : α → Fin 2)
    (locIn locOut : α → TableState 2 0 w) (hP : StageOK P (fun _ => Fin.elim0) locIn locOut)
    (hIn : ∀ a, patchState (finCastEmb w 16 hw) ⟨Fin.elim0, aIn a⟩ (locIn a) = ⟨Fin.elim0, aIn a⟩)
    (hOut : ∀ a, patchState (finCastEmb w 16 hw) ⟨Fin.elim0, aIn a⟩ (locOut a) = ⟨Fin.elim0, aOut a⟩)
    (hvisI : ∀ p q k, (inpF p k).vis = (inpF q k).vis) (hvisA : ∀ p q j, (aIn p j).vis = (aIn q j).vis) :
    RWStageOK (arenaStep (inSlots := n) (R := 16) hw P)
      (fun a => ⟨inpF a, workHalfExt (aIn a) (rF a) (sF a)⟩)
      (fun a => ⟨inpF a, workHalfExt (aOut a) (rF a) (sF a)⟩) := by
  have h := @stageOK_lift 2 n w 48 α _ (finCastEmb w 48 (by omega)) P inpF
    (fun a => ⟨inpF a, workHalfExt (aIn a) (rF a) (sF a)⟩) locIn locOut hP.final_eq hP.trace_equiv
    (fun p q => workHalfExt_vis (hvisI p q) (hvisA p q) (rF p) (rF q) (sF p) (sF q)) (fun _ _ _ h => h)
  have hL : ∀ a (loc : TableState 2 0 w) (aT : Fin 16 → Slot 2),
      patchState (finCastEmb w 16 hw) ⟨Fin.elim0, aIn a⟩ loc = ⟨Fin.elim0, aT⟩ →
      patchState (finCastEmb w 48 (by omega)) ⟨inpF a, workHalfExt (aIn a) (rF a) (sF a)⟩ loc =
        ⟨inpF a, workHalfExt aT (rF a) (sF a)⟩ := fun a loc aT hEq => TableState.ext rfl (funext fun j => by
    by_cases hwj : j.val < w
    · conv_lhs => rw [show j = finCastEmb w 48 (by omega) ⟨j.val, hwj⟩ from Fin.ext rfl, patchState_work_emb]
      have hwE := congrFun (congrArg TableState.work hEq) ⟨j.val, by omega⟩
      rw [show (⟨j.val, by omega⟩ : Fin 16) = finCastEmb w 16 hw ⟨j.val, hwj⟩ from Fin.ext rfl,
        patchState_work_emb] at hwE
      simp only [workHalfExt, show j.val ≠ 46 by omega, show j.val ≠ 47 by omega, ↓reduceIte,
        bankWorkState, show j.val < 16 by omega, ↓reduceDIte]; exact hwE
    · have hnr : ∀ M (hM : w ≤ M) (m : Fin M), m.val = j.val → ∀ k : Fin w, finCastEmb w M hM k ≠ m :=
        fun _ _ _ hm k hk => hwj (by have := congrArg Fin.val hk; dsimp [finCastEmb] at this; omega)
      rw [patchState_work_of_not_range _ _ _ j (hnr _ _ j rfl)]
      by_cases h16 : j.val < 16
      · have hwE := congrFun (congrArg TableState.work hEq) ⟨j.val, h16⟩
        rw [patchState_work_of_not_range _ _ _ ⟨j.val, h16⟩ (hnr _ _ _ rfl)] at hwE
        simp only [workHalfExt, show j.val ≠ 46 by omega, show j.val ≠ 47 by omega, ↓reduceIte,
          bankWorkState, h16, ↓reduceDIte]; exact hwE
      · simp only [workHalfExt, bankWorkState, h16, ↓reduceDIte])
  rw [show (fun a => patchState _ _ (locIn a)) = _ from funext fun a => hL a (locIn a) (aIn a) (hIn a),
      show (fun a => patchState _ _ (locOut a)) = _ from funext fun a => hL a (locOut a) (aOut a) (hOut a)] at h
  exact stageOK_toRW h
private theorem read1CardExtend_ok {n : ℕ} {α : Type} [Inhabited α] (owner : Fin n → Player)
    (i : ℕ) (hi : i < n) (dst : Fin 16) (hdst : dst ≠ rD)
    (xF : α → Fin n → Bool) (suF : α → Fin n → Fin 2) (rF : α → Fin 16 → Bool)
    (hsufI : ∀ a, suF a ⟨i, hi⟩ = bitSuit (xF a ⟨i, hi⟩)) (hrD : ∀ a, rF a rD = true) :
    ExtendStageOK (read1CardExtendSubProto (owner ⟨i, hi⟩) i hi dst)
      (fun a b => AgreeOn owner .alice (xF a) (xF b)) (fun a b => AgreeOn owner .bob (xF a) (xF b))
      (fun a => ⟨fun k => faceDownSlot (suF a k), regWorkState (rF a)⟩)
      (fun a => ⟨fun k => faceDownSlot (suF a k),
        regWorkState (fun u => if u = dst then xF a ⟨i, hi⟩ else rF a u)⟩) := by
  let iPos : Fin n := ⟨i, hi⟩
  let inpM (a : α) : Fin n → Slot 2 := fun k => if k = iPos then none else faceDownSlot (suF a k)
  let S0 (a : α) : TableState 2 n 48 := ⟨fun k => faceDownSlot (suF a k), regWorkState (rF a)⟩
  let S1 (a : α) := (S0 a).moveSlot (.inl iPos) (.inr ⟨14, by decide⟩)
  let SExt (a : α) : TableState 2 n 48 :=
    ⟨inpM a, workHalfExt (stdArena true true true true (some (xF a iPos))) (rF a) (bitSuit (xF a iPos))⟩
  have hvisM : ∀ a b k, (inpM a k).vis = (inpM b k).vis := fun _ _ k => by
    dsimp [inpM]; by_cases h : k = iPos <;> simp [h, Slot.vis, faceDownSlot]
  have hS1 : ∀ a, S1 a = ⟨inpM a, fun j => if j = ⟨14, by decide⟩ then faceDownSlot (bitSuit (xF a iPos))
      else regWorkState (rF a) j⟩ := fun a => by
    simpa [S1, S0, inpM, iPos, hsufI a] using moveSlot_inp_to_work (S0 a) iPos ⟨14, by decide⟩
      (by simp [S0, regWorkState, bankWorkState, stdArena])
  have hv0 : ∀ a b, (S0 a).vis = (S0 b).vis :=
    fun a b => bankWorkState_vis (fun _ => rfl) (fun _ => rfl) (rF a) (rF b)
  have hM1 : ExtendStageOK (ExtendSubProto.single (.base (.move .alice (.inl iPos) (.inr ⟨14, by decide⟩))))
      (fun a b => AgreeOn owner .alice (xF a) (xF b)) (fun a b => AgreeOn owner .bob (xF a) (xF b)) S0 S1 :=
    extendStageOK_ofRW (P := SubProto.single (.move .alice (.inl iPos) (.inr ⟨14, by decide⟩)))
      (rwStageOK_detSingle (.move .alice (.inl iPos) (.inr ⟨14, by decide⟩)) (fun _ _ h => nomatch h) S0 S1
        (fun _ => rfl)
        (fun a b => vis_moveSlot_congr (hv0 a b) (.inl iPos) (.inr ⟨14, by decide⟩))
        (fun _ _ => rfl))
  have hM2 := extendSingle_ok owner (owner iPos) (.inr ⟨14, by decide⟩) (.inr ⟨15, by decide⟩) ⟨46, by decide⟩
    ⟨47, by decide⟩ xF S1 SExt (fun a => bitSuit (xF a iPos)) (fun a b h => congrArg bitSuit (h iPos rfl))
    (fun a r => by
      rw [hS1 a]
      have h46 : regWorkState (rF a) ⟨46, by decide⟩ = faceDownSlot heartSuit := by
        simp [regWorkState, bankWorkState, hrD a, bitSuit]
      have h47 : regWorkState (rF a) ⟨47, by decide⟩ = faceDownSlot clubSuit := by
        simp [regWorkState, bankWorkState, hrD a, bitSuit]
      have h15 : regWorkState (rF a) ⟨15, by decide⟩ = none := by simp [regWorkState, bankWorkState, stdArena]
      simp only [applyExtend, TableState.get, ↓reduceIte,
        show (⟨15, by decide⟩ : Fin 48) ≠ ⟨14, by decide⟩ by decide,
        show (⟨46, by decide⟩ : Fin 48) ≠ ⟨14, by decide⟩ by decide,
        show (⟨47, by decide⟩ : Fin 48) ≠ ⟨14, by decide⟩ by decide, h15, h46, h47, faceDownSlot,
        show clubSuit = flipSuit heartSuit by decide, Prod.mk.injEq, and_true]
      refine TableState.ext rfl (funext fun j => ?_)
      simp only [TableState.set, SExt, workHalfExt]
      by_cases h47j : j = ⟨47, by decide⟩; · subst h47j; simp
      by_cases h46j : j = ⟨46, by decide⟩; · subst h46j; simp; rfl
      by_cases h15j : j = ⟨15, by decide⟩; · subst h15j; simp [bankWorkState, stdArena]; rfl
      by_cases h14j : j = ⟨14, by decide⟩; · subst h14j; simp [bankWorkState, stdArena]; rfl
      have hn46 : j.val ≠ 46 := fun e => h46j (Fin.ext e); have hn47 : j.val ≠ 47 := fun e => h47j (Fin.ext e)
      have hn14 : j.val ≠ 14 := fun e => h14j (Fin.ext e); have hn15 : j.val ≠ 15 := fun e => h15j (Fin.ext e)
      simp only [h47j, h46j, h15j, h14j, hn46, hn47, ↓reduceIte, regWorkState, bankWorkState]
      by_cases h16 : j.val < 16
      · simp only [h16, ↓reduceDIte]; exact stdArena_lt14 true true true true none _ ⟨j.val, h16⟩ (by dsimp; omega)
      · simp [h16])
    (fun a b => workHalfExt_vis (hvisM a b)
      (stdArena_vis _ _ _ _ _ _ _ _ (some (xF a iPos)) (some (xF b iPos)) rfl) (rF a) (rF b) _ _)
  have hSwap07 : ∀ (a0 a1 b : α → Bool), RWStageOK (arenaSwapStep (inSlots := n) (R := 16)
      (arenaSwapPerm 0 7 (by decide) (by decide)))
      (fun a => ⟨inpM a, workHalfExt (stdArena (a0 a) (a1 a) true true (some (b a))) (rF a) (bitSuit (xF a iPos))⟩)
      (fun a => ⟨inpM a, workHalfExt (stdArena (b a) (a1 a) true true (some (a0 a))) (rF a) (bitSuit (xF a iPos))⟩) :=
    fun a0 a1 b => arenaLift_halfExt_rw (le_refl 16)
      (.single (.shuffle .alice (detPermSpec (arenaSwapPerm 0 7 (by decide) (by decide))))) inpM _ _ rF
      (fun a => bitSuit (xF a iPos))
      (fun a => ⟨Fin.elim0, stdArena (a0 a) (a1 a) true true (some (b a))⟩)
      (fun a => ⟨Fin.elim0, stdArena (b a) (a1 a) true true (some (a0 a))⟩)
      (stageOK_detSingle _ (fun _ _ h => by cases h; rfl) (enc := fun _ => Fin.elim0) _ _
        (fun a => TableState.ext rfl (funext fun j => by
          dsimp only [detStep, detPermSpec, TableState.permWork]; rw [List.head_cons]
          rw [arenaSwapPerm_inv_apply 0 7 _ _ (by decide)]; fin_cases j <;> simp [stdArena]))
        (fun p q => VisState.ext (funext fun k => Fin.elim0 k)
          (funext (stdArena_vis _ _ _ _ _ _ _ _ (some (a0 p)) (some (a0 q)) rfl)))
        (fun _ _ => funext fun k => Fin.elim0 k) (fun _ k => Fin.elim0 k) (fun _ k => Fin.elim0 k))
      (fun _ => eq_patchState_split _ _ _ _ rfl (fun _ => rfl) fun j hj => False.elim (hj j rfl))
      (fun _ => eq_patchState_split _ _ _ _ rfl (fun _ => rfl) fun j hj => False.elim (hj j rfl))
      hvisM (fun _ _ => stdArena_vis _ _ _ _ _ _ _ _ _ _ rfl)
  have ht2 := arenaLift_halfExt_rw (by decide : 8 ≤ 16) copy0to1SubProto inpM
    (fun a => stdArena (xF a iPos) true true true (some true))
    (fun a => stdArena (xF a iPos) (xF a iPos) true true (some true)) rF (fun a => bitSuit (xF a iPos))
    (fun a => copy0to1State (xF a iPos) true) (fun a => copy0to1State (xF a iPos) (xF a iPos))
    (stageOK0_comap copy0to1_stageOK fun a => (xF a iPos, true))
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> simp [finCastEmb, copy0to1State, stdArena])
      fun _ _ => rfl)
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> simp [finCastEmb, copy0to1State, stdArena])
      fun j hj => by fin_cases j <;> first | rfl | exact False.elim (hj ⟨_, by decide⟩ (Fin.ext rfl)))
    hvisM (fun _ _ => stdArena_vis _ _ _ _ _ _ _ _ _ _ rfl)
  let ST4 (a : α) : TableState 2 n 48 :=
    ⟨fun k => faceDownSlot (suF a k),
      fun j => if j.val = 14 then none else workHalfExt (stdArena true (xF a iPos) true true (some (xF a iPos)))
        (rF a) (bitSuit (xF a iPos)) j⟩
  let rWithD (a : α) : Fin 16 → Bool := fun u => if u = rD then xF a iPos else rF a u
  let ST5 (a : α) : TableState 2 n 48 :=
    ⟨fun k => faceDownSlot (suF a k), bankWorkState (stdArena true (xF a iPos) true true none) (rWithD a)⟩
  have ht4 : RWStageOK (SubProto.single (.move .alice (.inr ⟨14, by decide⟩) (.inl iPos)))
      (fun a => ⟨inpM a, workHalfExt (stdArena true (xF a iPos) true true (some (xF a iPos)))
        (rF a) (bitSuit (xF a iPos))⟩)
      ST4 := rwStageOK_detSingle (.move .alice (.inr ⟨14, by decide⟩) (.inl iPos)) (fun _ _ h => nomatch h) _ _
      (fun a => by
      dsimp only [detStep]; rw [moveSlot_work_to_inp _ ⟨14, by decide⟩ iPos (by simp [inpM])]
      refine TableState.ext (funext fun k => ?_) (funext fun j => ?_)
      · by_cases hk : k = iPos; · subst hk; simp [ST4, workHalfExt, bankWorkState, stdArena, iPos, hsufI a]
        · simp [ST4, inpM, hk]
      · simp only [ST4]; by_cases hj : j = ⟨14, by decide⟩ <;> simp [hj, Fin.ext_iff])
      (fun a b => VisState.ext (funext fun _ => rfl) (funext fun j => by
        simp only [TableState.vis, ST4]; split_ifs
        · rfl
        · exact congrFun (congrArg VisState.workVis (workHalfExt_vis (i₁ := fun k => faceDownSlot (suF a k))
            (i₂ := fun k => faceDownSlot (suF b k)) (fun _ => rfl)
            (stdArena_vis _ _ _ _ _ _ _ _ (some (xF a iPos)) (some (xF b iPos)) rfl) (rF a) (rF b)
            (bitSuit (xF a iPos)) (bitSuit (xF b iPos)))) j)) (fun a b => funext (hvisM a b))
  have ht5 : RWStageOK (SubProto.single (.move .alice (.inr ⟨15, by decide⟩) (.inr ⟨47, by decide⟩))) ST4 ST5 :=
    rwStageOK_detSingle (.move .alice (.inr ⟨15, by decide⟩) (.inr ⟨47, by decide⟩)) (fun _ _ h => nomatch h)
      ST4 ST5 (fun a => by
      dsimp only [detStep, TableState.moveSlot, TableState.get, TableState.set]
      have h47n : (ST4 a).work ⟨47, by decide⟩ = none := by simp [ST4, workHalfExt]
      have hne15 : (Sum.inr ⟨15, by decide⟩ : Pos n 48) ≠ Sum.inr ⟨47, by decide⟩ := fun h => by cases h
      simp only [hne15, ↓reduceIte, h47n]
      refine TableState.ext rfl (funext fun j => ?_)
      by_cases h15 : j = ⟨15, by decide⟩; · subst h15; simp [ST5, bankWorkState, stdArena]
      by_cases h47 : j = ⟨47, by decide⟩; · subst h47; simp [ST5, ST4, workHalfExt, bankWorkState, stdArena, rWithD, rD]
      by_cases h46 : j = ⟨46, by decide⟩; · subst h46; simp [ST5, ST4, workHalfExt, bankWorkState, rWithD, rD]
      by_cases h14 : j = ⟨14, by decide⟩; · subst h14; simp [ST5, ST4, bankWorkState, stdArena]
      have hn14 : j.val ≠ 14 := fun e => h14 (Fin.ext e); have hn15 : j.val ≠ 15 := fun e => h15 (Fin.ext e)
      have hn46 : j.val ≠ 46 := fun e => h46 (Fin.ext e); have hn47 : j.val ≠ 47 := fun e => h47 (Fin.ext e)
      simp only [h15, h47, ↓reduceIte, ST4, ST5, hn14, workHalfExt, hn46, hn47, bankWorkState]
      by_cases h16 : j.val < 16
      · simp only [h16, ↓reduceDIte]
        exact stdArena_lt14 true (xF a iPos) true true _ _ ⟨j.val, h16⟩ (by dsimp; omega)
      · have hnr : (⟨(j.val - 16) / 2, by have := j.isLt; omega⟩ : Fin 16) ≠ rD := fun e => by
          have := congrArg Fin.val e; dsimp [rD] at this; omega
        simp [h16, rWithD, hnr])
      (fun a b => bankWorkState_vis (fun _ => rfl) (stdArena_vis _ _ _ _ _ _ _ _ none none rfl)
        (rWithD a) (rWithD b))
      (fun _ _ => rfl)
  have ht6 := stageOK_toRW (commitT1_stageOK dst (fun a k => faceDownSlot (suF a k))
    (fun a k => faceDownSlot (suF a k)) (fun a => xF a iPos) rWithD (fun _ _ _ => rfl) (fun _ _ _ h => h))
  have ht7 := rwStageOK_congr_out
    (s₁' := fun a => ⟨fun k => faceDownSlot (suF a k),
      regWorkState (fun u => if u = dst then xF a iPos else rF a u)⟩)
    (stageOK_toRW (mkOp2_stageOK rD (const2SubProto true) (fun _ => true)
      (fun a k => faceDownSlot (suF a k)) (fun a k => faceDownSlot (suF a k))
      (fun a u => if u = dst then xF a iPos else rWithD a u) (const2_stageOK true)
      (fun _ _ _ => rfl) (fun _ _ _ h => h)))
    fun a => TableState.ext rfl (by
      dsimp only; congr 1; funext u
      by_cases huD : u = rD
      · subst huD; simp [hdst.symm, hrD a]
      · by_cases huDst : u = dst
        · subst huDst; simp [hdst]
        · simp [huD, huDst, rWithD])
  exact extendStageOK_seq hM1 (extendStageOK_seq hM2 (extendStageOK_ofRW (rwStageOK_seq (hSwap07 _ _ _)
    (rwStageOK_seq ht2 (rwStageOK_seq (hSwap07 _ _ _) (rwStageOK_seq ht4 (rwStageOK_seq ht5
      (rwStageOK_seq ht6 ht7))))))))
/-! ## Section 3: 1-Card Compiler and Theorem 11 Main Proof -/
/-- Validity predicate for `CondRWOp m B 16` ops compiled onto 1-card inputs: avoids `rD`,
guards virtual reads away from `rC`, and guards virtual writes by `rC`. -/
def oneCardOK {m B : ℕ} : CondRWOp m B 16 → Bool
  | .const dst _ | .not dst | .readPrefix _ _ dst => decide (dst ≠ rD)
  | .copy src dst _ => decide (src ≠ rD ∧ dst ≠ rD)
  | .sel dst c t f => decide (dst ≠ rD ∧ c ≠ rD ∧ t ≠ rD ∧ f ≠ rD)
  | .readVirt _ _ dst => decide (dst ≠ rD ∧ dst ≠ rC)
  | .condWriteVirt _ _ cReg valReg => decide (cReg = rC ∧ valReg ≠ rD)
private theorem oneCardOK_of_clean {m B : ℕ} {op : CondRWOp m B 16} (h : op.isClean = true) :
    oneCardOK op = true := by
  cases op <;> simp only [CondRWOp.isClean, oneCardOK, decide_eq_true_eq] at h ⊢ <;> tauto
private theorem oneCardOK_of_prefixOnly {m B : ℕ} {op : CondRWOp m B 16}
    (ha : op.avoids rD = true) (hp : op.isPrefixOnly = true) : oneCardOK op = true := by
  cases op <;> simp only [CondRWOp.avoids, CondRWOp.isPrefixOnly, oneCardOK, decide_eq_true_eq] at ha hp ⊢
  all_goals first | exact ha | contradiction
/-- Compiles one `CondRWOp m B 16` into a Section 5.1 `ExtendSubProto n 48` (`m + 2 * B = n`). -/
def compile1CardOp {m B n : ℕ} (hmB : m + 2 * B = n) (owner : Fin n → Player) :
    CondRWOp m B 16 → ExtendSubProto n 48
  | .const dst b => ExtendSubProto.ofSubProto
      ((reg0SwapStep dst).seq ((arenaStep (by decide : 2 ≤ 16) (const2SubProto b)).seq (reg0SwapStep dst)))
  | .not r => ExtendSubProto.ofSubProto
      ((reg0SwapStep r).seq ((arenaStep (by decide : 2 ≤ 16) not2SubProto).seq (reg0SwapStep r)))
  | .copy src dst _ => ExtendSubProto.ofSubProto ((copyRegTo1 src).seq (commitT1SubProto dst))
  | .sel dst c t f => ExtendSubProto.ofSubProto
      ((copyRegTo1 c).seq ((arenaSwapStep (arenaSwapPerm 3 5 (by decide) (by decide))).seq
        ((copyRegTo1 t).seq ((arenaSwapStep (arenaSwapPerm 3 4 (by decide) (by decide))).seq
          ((copyRegTo1 f).seq ((arenaStep (le_refl 16) selArena16SubProto).seq (commitT1SubProto dst)))))))
  | .readPrefix i hi dst => read1CardExtendSubProto (owner ⟨i, by omega⟩) i (by omega) dst
  | .readVirt j hj dst => ExtendSubProto.ofSubProto (readVirt1CardSubProto (m + 2 * j) (by omega) dst)
  | .condWriteVirt j hj cReg valReg =>
      ExtendSubProto.ofSubProto (condWriteVirt1CardSubProto (m + 2 * j) (by omega) cReg valReg)
/-- Compiles a `CondRWOp m B 16` program into a single Section 5.1 `ExtendSubProto n 48`. -/
def compile1CardProg {m B n : ℕ} (hmB : m + 2 * B = n) (owner : Fin n → Player) :
    List (CondRWOp m B 16) → ExtendSubProto n 48
  | [] => ExtendSubProto.nil
  | op :: rest => (compile1CardOp hmB owner op).seq (compile1CardProg hmB owner rest)
private theorem compile1CardProg_steps_le {m B n : ℕ} (hmB : m + 2 * B = n) (owner : Fin n → Player)
    (prog : List (CondRWOp m B 16)) : (compile1CardProg hmB owner prog).steps ≤ 120 * prog.length := by
  have hseq : ∀ {c i w} (A B : SubProto c i w), (A.seq B).steps = A.steps + B.steps := fun _ _ => rfl
  have hsingle : ∀ {c i w} (a : Action i w), (SubProto.single (c := c) a).steps = 1 := fun _ => rfl
  have hlift : ∀ {c i w₁ w₂} (e : Fin w₁ ↪ Fin w₂) (A : SubProto c 0 w₁),
      (liftSubProto (inSlots := i) e A).steps = A.steps := fun _ _ => rfl
  have heseq : ∀ {i w} (A B : ExtendSubProto i w), (A.seq B).steps = A.steps + B.steps := fun _ _ => rfl
  have hesingle : ∀ {i w} (a : ExtendAction i w), (ExtendSubProto.single a).steps = 1 := fun _ => rfl
  have heof : ∀ {i w} (A : SubProto 2 i w), (ExtendSubProto.ofSubProto A).steps = A.steps := fun _ => rfl
  have hnot : not2SubProto.steps = 1 := rfl
  have hconst : ∀ b : Bool, (const2SubProto b).steps = 8 := fun b => by cases b <;> rfl
  have hpair : pairSwap16SubProto.steps = 10 := rfl
  induction prog with
  | nil => simp [compile1CardProg, ExtendSubProto.nil]
  | cons op rest ih =>
    have hop : (compile1CardOp hmB owner op).steps ≤ 120 := by
      cases op <;> simp only [compile1CardOp, read1CardExtendSubProto, read1CardTail,
        readVirt1CardSubProto, condWriteVirt1CardSubProto, loadPair1Card, storePair1Card, commitT1SubProto,
        copyRegTo1, arenaStep, arenaSwapStep, reg0SwapStep, heseq, hesingle, heof, hseq, hsingle, hlift,
        hnot, hconst, copy0to1_steps, selArena16_steps, hpair]
      all_goals omega
    simp only [compile1CardProg, heseq, List.length_cons]; omega
/-- Input-slot encoding for Theorem 11 virtual memory: prefix untouched, suffix untouched when
`c = true` or storing `vM : Fin B → Bool` as 2-card bits when `c = false`. -/
def oneCardSuitState {m B n : ℕ} (hmB : m + 2 * B = n) (x : Fin n → Bool) (vM : Fin B → Bool) (c : Bool) :
    Fin n → Fin 2 := fun k =>
  if hk : k.val < m then bitSuit (x k) else if c then bitSuit (x k)
  else let b := vM ⟨(k.val - m) / 2, by omega⟩; if (k.val - m) % 2 = 0 then bitSuit b else bitSuit (!b)
/-- Physical abstract step matching `compile1CardOp` (`c = false` agrees with `evalCondRWOp`). -/
def eval1CardOp {m B : ℕ} (c : Bool) (xP : Fin m → Bool) (op : CondRWOp m B 16)
    (st : (Fin B → Bool) × (Fin 16 → Bool)) : (Fin B → Bool) × (Fin 16 → Bool) :=
  match op with
  | .readVirt j hj dst => (st.1, fun r => if r = dst then (if c then true else st.1 ⟨j, hj⟩) else st.2 r)
  | _ => evalCondRWOp xP op st
/-- Physical abstract program evaluation matching `compile1CardProg`. -/
def eval1CardProg {m B : ℕ} (c : Bool) (xP : Fin m → Bool) :
    List (CondRWOp m B 16) → (Fin B → Bool) × (Fin 16 → Bool) → (Fin B → Bool) × (Fin 16 → Bool)
  | [], st => st
  | op :: rest, st => eval1CardProg c xP rest (eval1CardOp c xP op st)
private theorem eval1CardProg_false {m B : ℕ} (xP : Fin m → Bool) (prog : List (CondRWOp m B 16))
    (st : (Fin B → Bool) × (Fin 16 → Bool)) : eval1CardProg false xP prog st = evalCondRWProg xP prog st := by
  induction prog generalizing st with
  | nil => rfl
  | cons op rest ih =>
    have h1 : eval1CardOp false xP op st = evalCondRWOp xP op st := by cases op <;> simp [eval1CardOp, evalCondRWOp]
    simp only [eval1CardProg, evalCondRWProg, h1, ih]
private theorem eval1CardProg_clean_true {m B : ℕ} (xP : Fin m → Bool) (prog : List (CondRWOp m B 16))
    (hcl : prog.all CondRWOp.isClean = true) (vM : Fin B → Bool) (regs : Fin 16 → Bool) (hc : regs rC = true) :
    (eval1CardProg true xP prog (vM, regs)).1 = vM ∧ (eval1CardProg true xP prog (vM, regs)).2 rC = true ∧
    (eval1CardProg true xP prog (vM, regs)).2 rG = regs rG ∧
    (eval1CardProg true xP prog (vM, regs)).2 rD = regs rD := by
  induction prog generalizing vM regs with
  | nil => exact ⟨rfl, hc, rfl, rfl⟩
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hcl
    have h1 : (eval1CardOp true xP op (vM, regs)).1 = vM ∧ (eval1CardOp true xP op (vM, regs)).2 rC = true ∧
        (eval1CardOp true xP op (vM, regs)).2 rG = regs rG ∧
        (eval1CardOp true xP op (vM, regs)).2 rD = regs rD := by
      cases op with
      | const _ _ | not _ | readPrefix _ _ _ | readVirt _ _ _ =>
        simp only [CondRWOp.isClean, decide_eq_true_eq] at hcl; obtain ⟨a, b, c, _⟩ := hcl.1
        exact ⟨rfl, by simp [eval1CardOp, evalCondRWOp, b.symm, hc],
          by simp [eval1CardOp, evalCondRWOp, c.symm], by simp [eval1CardOp, evalCondRWOp, a.symm]⟩
      | copy _ _ _ =>
        simp only [CondRWOp.isClean, decide_eq_true_eq] at hcl; obtain ⟨_, b, c, d, _⟩ := hcl.1
        exact ⟨rfl, by simp [eval1CardOp, evalCondRWOp, c.symm, hc],
          by simp [eval1CardOp, evalCondRWOp, d.symm], by simp [eval1CardOp, evalCondRWOp, b.symm]⟩
      | sel _ _ _ _ =>
        simp only [CondRWOp.isClean, decide_eq_true_eq] at hcl; obtain ⟨a, _, _, _, e, f, _⟩ := hcl.1
        exact ⟨rfl, by simp [eval1CardOp, evalCondRWOp, e.symm, hc],
          by simp [eval1CardOp, evalCondRWOp, f.symm], by simp [eval1CardOp, evalCondRWOp, a.symm]⟩
      | condWriteVirt j hj _ _ =>
        simp only [CondRWOp.isClean, decide_eq_true_eq] at hcl; obtain ⟨rfl, _⟩ := hcl.1
        exact ⟨funext fun k => by by_cases hk : k = ⟨j, hj⟩ <;> simp [eval1CardOp, evalCondRWOp, hk, hc, selBool],
          hc, rfl, rfl⟩
    have h2 := ih hcl.2 (eval1CardOp true xP op (vM, regs)).1 (eval1CardOp true xP op (vM, regs)).2 h1.2.1
    exact ⟨h2.1.trans h1.1, h2.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
private theorem compile1CardProg_extendStageOK {m B n : ℕ} (hmB : m + 2 * B = n) (owner : Fin n → Player)
    (prog : List (CondRWOp m B 16)) (hok : prog.all oneCardOK = true)
    (xF : (Fin n → Bool) → Fin n → Bool) (cF : (Fin n → Bool) → Bool)
    (vMF : (Fin n → Bool) → Fin B → Bool) (rF : (Fin n → Bool) → Fin 16 → Bool) (hrD : ∀ x, rF x rD = true)
    (hguard : prog.all CondRWOp.isPrefixOnly = true ∨
      (prog.all (CondRWOp.guardedBy rC) = true ∧ ∀ x, rF x rC = cF x)) :
    ExtendStageOK (compile1CardProg hmB owner prog)
      (fun x y => AgreeOn owner .alice (xF x) (xF y)) (fun x y => AgreeOn owner .bob (xF x) (xF y))
      (fun x => ⟨fun k => faceDownSlot (oneCardSuitState hmB (xF x) (vMF x) (cF x) k), regWorkState (rF x)⟩)
      (fun x => let res := eval1CardProg (cF x) (fun i => xF x ⟨i.val, by omega⟩) prog (vMF x, rF x)
        ⟨fun k => faceDownSlot (oneCardSuitState hmB (xF x) res.1 (cF x) k), regWorkState res.2⟩) := by
  induction prog generalizing vMF rF with
  | nil => exact extendStageOK_nil
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok
    let vM1 (x : Fin n → Bool) := (eval1CardOp (cF x) (fun i => xF x ⟨i.val, by omega⟩) op (vMF x, rF x)).1
    let r1 (x : Fin n → Bool) := (eval1CardOp (cF x) (fun i => xF x ⟨i.val, by omega⟩) op (vMF x, rF x)).2
    have hD1 : ∀ x, r1 x rD = true := fun x => by
      cases op <;> simp only [oneCardOK, decide_eq_true_eq] at hok <;>
        simp only [r1, eval1CardOp, evalCondRWOp]
      · simp [hok.1.symm, hrD x]
      · simp [hok.1.symm, hrD x]
      · simp [hok.1.2.symm, hrD x]
      · simp [hok.1.1.symm, hrD x]
      · simp [hok.1.symm, hrD x]
      · simp [hok.1.1.symm, hrD x]
      · exact hrD x
    have hg1 : rest.all CondRWOp.isPrefixOnly = true ∨
        (rest.all (CondRWOp.guardedBy rC) = true ∧ ∀ x, r1 x rC = cF x) := by
      rcases hguard with hp | ⟨hg, hrc⟩
      · simp only [List.all_cons, Bool.and_eq_true] at hp; exact Or.inl hp.2
      · simp only [List.all_cons, Bool.and_eq_true] at hg; refine Or.inr ⟨hg.2, fun x => ?_⟩
        cases op <;> simp only [CondRWOp.guardedBy, decide_eq_true_eq] at hg
        all_goals simp [r1, eval1CardOp, evalCondRWOp, hrc x]
        all_goals simp [hg.1.symm]
    have hHead : ExtendStageOK (compile1CardOp hmB owner op)
        (fun x y => AgreeOn owner .alice (xF x) (xF y)) (fun x y => AgreeOn owner .bob (xF x) (xF y))
        (fun x => ⟨fun k => faceDownSlot (oneCardSuitState hmB (xF x) (vMF x) (cF x) k), regWorkState (rF x)⟩)
        (fun x => ⟨fun k => faceDownSlot (oneCardSuitState hmB (xF x) (vM1 x) (cF x) k), regWorkState (r1 x)⟩) := by
      cases op with
      | const dst b =>
        exact extendStageOK_ofRW (stageOK_toRW (mkOp2_stageOK dst (const2SubProto b) (fun _ => b)
          (fun x k => faceDownSlot (oneCardSuitState hmB (xF x) (vMF x) (cF x) k)) _ rF (const2_stageOK b)
          (fun _ _ _ => rfl) (fun _ _ _ h => h)))
      | not r =>
        exact extendStageOK_ofRW (stageOK_toRW (mkOp2_stageOK r not2SubProto Bool.not
          (fun x k => faceDownSlot (oneCardSuitState hmB (xF x) (vMF x) (cF x) k)) _ rF not2_stageOK
          (fun _ _ _ => rfl) (fun _ _ _ h => h)))
      | copy src dst _ =>
        exact extendStageOK_ofRW (stageOK_toRW (stageOK_seq
          (copyRegTo1_stageOK src (fun x k => faceDownSlot (oneCardSuitState hmB (xF x) (vMF x) (cF x) k)) _
            (fun _ => true) (fun _ => true) (fun _ => true) rF (fun _ _ _ => rfl) (fun _ _ _ h => h))
          (commitT1_stageOK dst (fun x k => faceDownSlot (oneCardSuitState hmB (xF x) (vMF x) (cF x) k)) _
            (fun x => rF x src) rF (fun _ _ _ => rfl) (fun _ _ _ h => h))))
      | sel dst c t f =>
        exact extendStageOK_ofRW (stageOK_toRW (selReg_stageOK dst c t f
          (fun x k => faceDownSlot (oneCardSuitState hmB (xF x) (vMF x) (cF x) k)) _ rF
          (fun _ _ _ => rfl) (fun _ _ _ h => h)))
      | readPrefix i hi dst =>
        simp only [oneCardOK, decide_eq_true_eq] at hok
        exact read1CardExtend_ok owner i (by omega) dst hok.1 xF
          (fun x => oneCardSuitState hmB (xF x) (vMF x) (cF x)) rF
          (fun x => by simp [oneCardSuitState, hi]) hrD
      | readVirt j hj dst =>
        simp only [oneCardOK, decide_eq_true_eq] at hok
        have hrc : ∀ x, rF x rC = cF x := hguard.elim (fun hp => by simp [CondRWOp.isPrefixOnly] at hp) And.right
        exact extendStageOK_ofRW (rwStageOK_congr_out
          (s₁' := fun x => ⟨fun k => faceDownSlot (oneCardSuitState hmB (xF x) (vM1 x) (cF x) k),
            regWorkState (r1 x)⟩)
          (readVirt1Card_rw (m + 2 * j) (by omega) dst hok.1.2
            (fun x => oneCardSuitState hmB (xF x) (vMF x) (cF x)) rF (fun x => vMF x ⟨j, hj⟩) (fun x hc => by
              have hcf : cF x = false := (hrc x).symm.trans hc
              simp [oneCardSuitState, hcf, show ¬(m + 2 * j < m) by omega, show ¬(m + 2 * j + 1 < m) by omega,
                show (2 * j) % 2 = 0 by omega, show (2 * j) / 2 = j by omega,
                show m + 2 * j + 1 - m = 2 * j + 1 by omega, show (2 * j + 1) % 2 = 1 by omega,
                show (2 * j + 1) / 2 = j by omega, bitToCards]))
          fun x => by simp only [vM1, r1, eval1CardOp, hrc x])
      | condWriteVirt j hj cReg valReg =>
        simp only [oneCardOK, decide_eq_true_eq] at hok; obtain ⟨rfl, _⟩ := hok.1
        have hrc : ∀ x, rF x rC = cF x := hguard.elim (fun hp => by simp [CondRWOp.isPrefixOnly] at hp) And.right
        exact extendStageOK_ofRW (rwStageOK_congr_out
          (s₁' := fun x => ⟨fun k => faceDownSlot (oneCardSuitState hmB (xF x) (vM1 x) (cF x) k),
            regWorkState (r1 x)⟩)
          (condWriteVirt1Card_rw (m + 2 * j) (by omega) rC valReg
            (fun x => oneCardSuitState hmB (xF x) (vMF x) (cF x)) rF (fun x => vMF x ⟨j, hj⟩) (fun x hc => by
              have hcf : cF x = false := (hrc x).symm.trans hc
              simp [oneCardSuitState, hcf, show ¬(m + 2 * j < m) by omega, show ¬(m + 2 * j + 1 < m) by omega,
                show (2 * j) % 2 = 0 by omega, show (2 * j) / 2 = j by omega,
                show m + 2 * j + 1 - m = 2 * j + 1 by omega, show (2 * j + 1) % 2 = 1 by omega,
                show (2 * j + 1) / 2 = j by omega, bitToCards]))
          fun x => TableState.ext (funext fun k => by
            dsimp only; congr 1; simp only [vM1, eval1CardOp, evalCondRWOp, hrc x]
            cases hc : cF x with
            | true => simp [oneCardSuitState]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, oneCardSuitState, selBool]
              by_cases hkm : k.val < m
              · simp [hkm, show k.val ≠ m + 2 * j by omega, show k.val ≠ m + 2 * j + 1 by omega]
              by_cases hk0 : k.val = m + 2 * j
              · simp [hk0, show (2 * j) / 2 = j by omega, show (2 * j) % 2 = 0 by omega]
              by_cases hk1 : k.val = m + 2 * j + 1
              · simp [hk1, show ¬(m + 2 * j + 1 < m) by omega,
                  show m + 2 * j + 1 - m = 2 * j + 1 by omega,
                  show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
              · have hne : (⟨(k.val - m) / 2, by omega⟩ : Fin B) ≠ ⟨j, hj⟩ := fun e => by
                  have := congrArg Fin.val e; dsimp at this; omega
                simp [hkm, hk0, hk1, hne]) rfl)
    exact extendStageOK_seq hHead (ih hok.2 vM1 r1 hD1 hg1)
/-- Prefix-only `CondRWOp n 0 16` program computing `!(altZeroOneSuffix B hB x)` into `rC`. -/
def notAltSuffixProg {n : ℕ} (B : ℕ) (hB : 2 * B ≤ n) : List (CondRWOp n 0 16) :=
  .const rC false :: flatRange B fun j hj =>
    [.readPrefix (n - 2 * B + 2 * j) (by omega) (4 : Fin 16), .const (5 : Fin 16) true,
     .sel rC (4 : Fin 16) (5 : Fin 16) rC, .readPrefix (n - 2 * B + 2 * j + 1) (by omega) (4 : Fin 16),
     .not (4 : Fin 16), .sel rC (4 : Fin 16) (5 : Fin 16) rC]
private theorem notAltSuffixProg_spec {n : ℕ} (B : ℕ) (hB : 2 * B ≤ n) (x : Fin n → Bool) (regs : Fin 16 → Bool) :
    (notAltSuffixProg B hB).length ≤ 6 * B + 1 ∧ (notAltSuffixProg B hB).all oneCardOK = true ∧
    (notAltSuffixProg B hB).all CondRWOp.isPrefixOnly = true ∧
    (evalCondRWProg x (notAltSuffixProg B hB) (Fin.elim0, regs)).2 rC = !(altZeroOneSuffix B hB x) ∧
    (evalCondRWProg x (notAltSuffixProg B hB) (Fin.elim0, regs)).2 rD = regs rD := by
  let stepN (k : ℕ) (hk : k ≤ B) : List (CondRWOp n 0 16) := .const rC false :: flatRange k fun j hj =>
    [.readPrefix (n - 2 * B + 2 * j) (by omega) (4 : Fin 16), .const (5 : Fin 16) true,
     .sel rC (4 : Fin 16) (5 : Fin 16) rC, .readPrefix (n - 2 * B + 2 * j + 1) (by omega) (4 : Fin 16),
     .not (4 : Fin 16), .sel rC (4 : Fin 16) (5 : Fin 16) rC]
  have hgen : ∀ (k : ℕ) (hk : k ≤ B),
      (evalCondRWProg x (stepN k hk) (Fin.elim0, regs)).2 rC =
        decide (∃ j : Fin k, x ⟨n - 2 * B + 2 * j.val, by omega⟩ = true ∨
          x ⟨n - 2 * B + 2 * j.val + 1, by omega⟩ = false) ∧
      (evalCondRWProg x (stepN k hk) (Fin.elim0, regs)).2 rD = regs rD := by
    intro k; induction k with
    | zero =>
      intro _; exact ⟨by simp [stepN, flatRange, evalCondRWProg, evalCondRWOp],
        by simp [stepN, flatRange, evalCondRWProg, evalCondRWOp, show rD ≠ rC by decide]⟩
    | succ k ih =>
      intro hk; obtain ⟨ihC, ihD⟩ := ih (by omega)
      rw [show stepN (k + 1) hk = stepN k (by omega) ++
        [.readPrefix (n - 2 * B + 2 * k) (by omega) (4 : Fin 16), .const (5 : Fin 16) true,
         .sel rC (4 : Fin 16) (5 : Fin 16) rC, .readPrefix (n - 2 * B + 2 * k + 1) (by omega) (4 : Fin 16),
         .not (4 : Fin 16), .sel rC (4 : Fin 16) (5 : Fin 16) rC] from rfl,
        evalCondRWProg_append_ro _ _ _ _ _ (funext fun i => Fin.elim0 i)]
      refine ⟨?_, by simp [evalCondRWProg, evalCondRWOp, show rD ≠ rC by decide,
        show rD ≠ (4 : Fin 16) by decide, show rD ≠ (5 : Fin 16) by decide, ihD]⟩
      simp only [evalCondRWProg, evalCondRWOp, ↓reduceIte, show (4 : Fin 16) ≠ (5 : Fin 16) by decide,
        show rC ≠ (5 : Fin 16) by decide, show rC ≠ (4 : Fin 16) by decide,
        show (5 : Fin 16) ≠ (4 : Fin 16) by decide, ihC]
      cases h0 : x ⟨n - 2 * B + 2 * k, by omega⟩ <;> cases h1 : x ⟨n - 2 * B + 2 * k + 1, by omega⟩
      · simp only [selBool, Bool.not_false, ↓reduceIte]
        exact (decide_eq_true ⟨⟨k, Nat.lt_succ_self k⟩, Or.inr h1⟩).symm
      · simp only [selBool, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_decide]
        exact ⟨fun ⟨j, hj⟩ => ⟨⟨j.val, by omega⟩, hj⟩, fun ⟨j, hj⟩ =>
          if hjk : j.val < k then ⟨⟨j.val, hjk⟩, hj⟩ else by
            have heq : j.val = k := by have := j.isLt; omega
            rcases hj with h | h <;> simp [heq, h0, h1] at h⟩
      · simp only [selBool, Bool.not_false, ↓reduceIte]
        exact (decide_eq_true ⟨⟨k, Nat.lt_succ_self k⟩, Or.inl h0⟩).symm
      · simp only [selBool, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact (decide_eq_true ⟨⟨k, Nat.lt_succ_self k⟩, Or.inl h0⟩).symm
  have hf := hgen B (le_refl B)
  have heqAlt : decide (∃ j : Fin B, x ⟨n - 2 * B + 2 * j.val, by omega⟩ = true ∨
      x ⟨n - 2 * B + 2 * j.val + 1, by omega⟩ = false) = !(altZeroOneSuffix B hB x) := by
    rw [Bool.eq_iff_iff]; simp only [altZeroOneSuffix, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_forall, not_and]
    refine ⟨fun ⟨j, h⟩ => h.elim (fun h0 => ⟨j, fun h' => by rw [h0] at h'; cases h'⟩)
      (fun h1 => ⟨j, fun _ h' => by rw [h1] at h'; cases h'⟩), fun ⟨j, hj⟩ => ?_⟩
    cases h0 : x ⟨n - 2 * B + 2 * j.val, by omega⟩
    · cases h1 : x ⟨n - 2 * B + 2 * j.val + 1, by omega⟩
      · exact ⟨j, Or.inr h1⟩
      · exact absurd h1 (hj h0)
    · exact ⟨j, Or.inl h0⟩
  exact ⟨by have := flatRange_length_le 6 B (fun j hj => [CondRWOp.readPrefix (m := n) (B := 0) (n - 2 * B + 2 * j)
              (by omega) (4 : Fin 16), .const (5 : Fin 16) true, .sel rC (4 : Fin 16) (5 : Fin 16) rC,
              .readPrefix (n - 2 * B + 2 * j + 1) (by omega) (4 : Fin 16), .not (4 : Fin 16),
              .sel rC (4 : Fin 16) (5 : Fin 16) rC]) (fun _ _ => le_refl 6)
            simp only [notAltSuffixProg, List.length_cons]; omega,
    by simp only [notAltSuffixProg, List.all_cons, Bool.and_eq_true]
       exact ⟨by simp [oneCardOK]; decide, flatRange_all _ B _ fun _ _ => by simp [oneCardOK]; decide⟩,
    by simp only [notAltSuffixProg, List.all_cons, CondRWOp.isPrefixOnly, Bool.true_and]
       exact flatRange_all _ B _ fun _ _ => rfl, hf.1.trans heqAlt, hf.2⟩
/-- Full Theorem 11 Section 5.1 `ExtendProtocol n 48` (`24` auxiliary cards) for `thm11Lang`. -/
def thm11ExtendProto {n B S : ℕ} (hB : 2 * B ≤ n) (owner : Fin n → Player) (P : RestrictedPBP n 5)
    (M : SpaceTM) (hBud : vTMMinSlots M (n - 2 * B) S ≤ B) (t : ℕ) : ExtendProtocol n 48 where
  toExtendSubProto :=
    (compile1CardProg (show n + 2 * 0 = n by omega) owner (notAltSuffixProg B hB ++ pbp5Prog P)).seq
      (compile1CardProg (Nat.sub_add_cancel hB) owner (vTMSimAndCleanProg M hBud t ++ [.sel rOut rC rG rH]))
  initDeck := regWorkState (fun _ : Fin 16 => true)
  outputOf st := decide (st.work ⟨16 + 2 * rOut.val, by decide⟩ = faceDownSlot heartSuit)
/-- Step-count upper bound for `thm11ExtendProto`. -/
def thm11LenBound {n : ℕ} (P : RestrictedPBP n 5) (M : SpaceTM) (B S t : ℕ) : ℕ :=
  120 * ((6 * B + 1) + (154 * P.len + 50) + vTMSimLenBound M (n - 2 * B) S B t + 1)
/-- **Theorem 11 (Non-Asymptotic Soundness, Restoration, and Security):**
For any `5-PBP` `P`, `SpaceTM` `M` satisfying `[DK21-E6]`, and arbitrary player ownership `owner`,
`thm11ExtendProto` uses strictly `24` aux cards, computes `thm11Lang`, restores `encodeInput1Card x`
(`c = 0` cleanup `[DK21-P2-2]`), and satisfies exact `ℚ` two-party `ExtendSecure`. -/
theorem thm11ExtendProto_spec {n B S : ℕ} (hB : 2 * B ≤ n) (hS : 1 ≤ S) (owner : Fin n → Player)
    (P : RestrictedPBP n 5) (M : SpaceTM) (hBud : vTMMinSlots M (n - 2 * B) S ≤ B) (t : ℕ) :
    let proto := thm11ExtendProto hB owner P M hBud t
    proto.steps ≤ thm11LenBound P M B S t ∧
    ExtendComputes proto encodeInput1Card (fun x =>
      if !(altZeroOneSuffix B hB x) then P.eval x else tmDecides hS M t (prefixBits (2 * B) hB x)) ∧
    ExtendSecure owner proto encodeInput1Card ∧
    ExtendInputRestoring proto encodeInput1Card ∧ ExtendWorkOutputOnly proto := by
  let cF (x : Fin n → Bool) : Bool := !(altZeroOneSuffix B hB x)
  let r0 : Fin 16 → Bool := fun _ => true
  let prog1 := notAltSuffixProg B hB ++ pbp5Prog P
  let prog2 := vTMSimAndCleanProg M hBud t ++ [.sel rOut rC rG rH]
  have h1S := fun x => notAltSuffixProg_spec B hB x r0
  have hPS := fun x => pbp5Prog_spec P x Fin.elim0 (evalCondRWProg x (notAltSuffixProg B hB) (Fin.elim0, r0)).2
  have h1OK : prog1.all oneCardOK = true := by
    simp only [prog1, List.all_append, (h1S (fun _ => false)).2.1, Bool.true_and, List.all_eq_true]
    intro op ho; exact oneCardOK_of_prefixOnly (List.all_eq_true.mp (hPS (fun _ => false)).2.1 op ho)
      (List.all_eq_true.mp (hPS (fun _ => false)).2.2.2.1 op ho)
  have h1Pre : prog1.all CondRWOp.isPrefixOnly = true := by
    simp only [prog1, List.all_append, (h1S (fun _ => false)).2.2.1, (hPS (fun _ => false)).2.2.2.1, Bool.and_self]
  have hStg1 := compile1CardProg_extendStageOK (show n + 2 * 0 = n by omega) owner prog1 h1OK (fun x => x)
    (fun _ => true) (fun _ => Fin.elim0) (fun _ => r0) (fun _ => rfl) (Or.inl h1Pre)
  let rMid (x : Fin n → Bool) := (eval1CardProg true x prog1 (Fin.elim0, r0)).2
  have hMidEq : ∀ x, rMid x = (evalCondRWProg x prog1 (Fin.elim0, r0)).2 := fun x => by
    have hpre : ∀ (p : List (CondRWOp n 0 16)) (rg : Fin 16 → Bool), p.all CondRWOp.isPrefixOnly = true →
        eval1CardProg true x p (Fin.elim0, rg) = evalCondRWProg x p (Fin.elim0, rg) := by
      intro p; induction p with | nil => intros; rfl | cons op rest ih =>
        intro rg hp; simp only [List.all_cons, Bool.and_eq_true] at hp
        have h1 : eval1CardOp true x op (Fin.elim0, rg) = evalCondRWOp x op (Fin.elim0, rg) := by
          cases op <;> simp [CondRWOp.isPrefixOnly] at hp <;> rfl
        have hst : evalCondRWOp x op (Fin.elim0, rg) = (Fin.elim0, (evalCondRWOp x op (Fin.elim0, rg)).2) :=
          Prod.ext (funext fun i => Fin.elim0 i) rfl
        rw [eval1CardProg, evalCondRWProg, h1, hst]; exact ih _ hp.2
    exact congrArg Prod.snd (hpre prog1 r0 h1Pre)
  have hMidC : ∀ x, rMid x rC = cF x := fun x => by
    rw [hMidEq x]; dsimp only [prog1]; rw [evalCondRWProg_append_ro _ _ _ _ _ (funext fun i => Fin.elim0 i)]
    exact (evalCondRWProg_guarded (hPS x).2.2.1 Fin.elim0 _).1.trans (h1S x).2.2.2.1
  have hMidG : ∀ x, rMid x rG = P.eval x := fun x => by
    rw [hMidEq x]; dsimp only [prog1]; rw [evalCondRWProg_append_ro _ _ _ _ _ (funext fun i => Fin.elim0 i)]
    exact (hPS x).2.2.2.2
  have hMidD : ∀ x, rMid x rD = true := fun x => by
    rw [hMidEq x]; dsimp only [prog1]; rw [evalCondRWProg_append_ro _ _ _ _ _ (funext fun i => Fin.elim0 i)]
    have hP : ∀ (p : List (CondRWOp n 0 16)) (rg : Fin 16 → Bool), p.all (CondRWOp.avoids rD) = true →
        (evalCondRWProg x p (Fin.elim0, rg)).2 rD = rg rD := by
      intro p; induction p with | nil => intros; rfl | cons op rest ih =>
        intro rg ha; simp only [List.all_cons, Bool.and_eq_true] at ha
        have h1 : (evalCondRWOp x op (Fin.elim0, rg)).2 rD = rg rD := by
          cases op <;> simp only [CondRWOp.avoids, decide_eq_true_eq] at ha <;> simp [evalCondRWOp]
          all_goals first | simp [ha.1.symm] | simp [ha.1.2.symm] | simp [ha.1.1.symm]
        have hst : evalCondRWOp x op (Fin.elim0, rg) = (Fin.elim0, (evalCondRWOp x op (Fin.elim0, rg)).2) :=
          Prod.ext (funext fun i => Fin.elim0 i) rfl
        rw [evalCondRWProg, hst, ih _ ha.2, h1]
    exact (hP (pbp5Prog P) _ (hPS x).2.1).trans (h1S x).2.2.2.2
  have hTMS := fun x => vTMSimAndCleanProg_spec M hS hBud t (prefixBits (2 * B) hB x) (fun _ => false) (rMid x)
  have h2OK : prog2.all oneCardOK = true := by
    simp only [prog2, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨List.all_eq_true.mpr fun op ho => oneCardOK_of_clean (List.all_eq_true.mp (hTMS (fun _ => false)).2.1 op ho),
      by simp [oneCardOK]; decide⟩
  have h2Guard : prog2.all (CondRWOp.guardedBy rC) = true := by
    simp only [prog2, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨(evalCondRWProg_clean (xP := prefixBits (2 * B) hB (fun _ => false))
      (hTMS (fun _ => false)).2.1 (fun _ => false) r0).2.1, by simp [CondRWOp.guardedBy]; decide⟩
  have hStg2 := compile1CardProg_extendStageOK (Nat.sub_add_cancel hB) owner prog2 h2OK (fun x => x) cF
    (fun _ => fun _ => false) rMid hMidD (Or.inr ⟨h2Guard, hMidC⟩)
  have hMidInp : ∀ x, (fun k => faceDownSlot (oneCardSuitState (Nat.sub_add_cancel hB) x (fun _ => false) (cF x) k)) =
      encodeInput1Card x := fun x => funext fun k => by
    simp only [oneCardSuitState, encodeInput1Card]; congr 1
    by_cases hkm : k.val < n - 2 * B; · simp [hkm]
    cases hc : cF x with
    | true => simp [hkm]
    | false =>
      simp only [hkm, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      have halt : altZeroOneSuffix B hB x = true := by simpa [cF] using hc
      simp only [altZeroOneSuffix, decide_eq_true_eq] at halt
      let j : Fin B := ⟨(k.val - (n - 2 * B)) / 2, by omega⟩; have hj := halt j
      by_cases hev : (k.val - (n - 2 * B)) % 2 = 0
      · simp only [hev, ↓reduceIte]; congr 1
        rw [show k = ⟨n - 2 * B + 2 * j.val, by omega⟩ from Fin.ext (by dsimp [j]; omega), hj.1]
      · simp only [hev, ↓reduceIte]; congr 1
        rw [show k = ⟨n - 2 * B + 2 * j.val + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega), hj.2]; rfl
  have hFullStg : ExtendStageOK (thm11ExtendProto hB owner P M hBud t).toExtendSubProto
      (AgreeOn owner .alice) (AgreeOn owner .bob) (fun x => ⟨encodeInput1Card x, regWorkState r0⟩)
      (fun x => let res := eval1CardProg (cF x) (prefixBits (2 * B) hB x) prog2 (fun _ => false, rMid x)
        ⟨fun k => faceDownSlot (oneCardSuitState (Nat.sub_add_cancel hB) x res.1 (cF x) k), regWorkState res.2⟩) := by
    have h1' : ExtendStageOK (compile1CardProg (show n + 2 * 0 = n by omega) owner prog1)
        (AgreeOn owner .alice) (AgreeOn owner .bob) (fun x => ⟨encodeInput1Card x, regWorkState r0⟩)
        (fun x => ⟨fun k => faceDownSlot (oneCardSuitState (Nat.sub_add_cancel hB) x (fun _ => false) (cF x) k),
          regWorkState (rMid x)⟩) := by
      rw [show (fun x => (⟨fun k => faceDownSlot (oneCardSuitState (show n + 2 * 0 = n by omega) x Fin.elim0 true k),
          regWorkState r0⟩ : TableState 2 n 48)) = fun x => ⟨encodeInput1Card x, regWorkState r0⟩ from
        funext fun x => TableState.ext (funext fun k => by simp [oneCardSuitState, encodeInput1Card, k.isLt]) rfl,
        show (fun x => (⟨fun k => faceDownSlot (oneCardSuitState (show n + 2 * 0 = n by omega) x
          (eval1CardProg true x prog1 (Fin.elim0, r0)).1 true k), regWorkState (rMid x)⟩ : TableState 2 n 48)) =
          fun x => ⟨fun k => faceDownSlot (oneCardSuitState (Nat.sub_add_cancel hB) x (fun _ => false) (cF x) k),
            regWorkState (rMid x)⟩ from funext fun x => TableState.ext (by
              rw [hMidInp x]; funext k; simp [oneCardSuitState, encodeInput1Card, k.isLt]) rfl] at hStg1
      exact hStg1
    exact extendStageOK_seq h1' hStg2
  have hFinEval : ∀ x, let res := eval1CardProg (cF x) (prefixBits (2 * B) hB x) prog2 (fun _ => false, rMid x)
      (fun k => faceDownSlot (oneCardSuitState (Nat.sub_add_cancel hB) x res.1 (cF x) k)) = encodeInput1Card x ∧
      res.2 rOut = if !(altZeroOneSuffix B hB x) then P.eval x else tmDecides hS M t (prefixBits (2 * B) hB x) := by
    intro x; dsimp only [prog2]
    have happ : ∀ (c : Bool) (p₁ p₂ : List (CondRWOp (n - 2 * B) B 16)) st,
        eval1CardProg c (prefixBits (2 * B) hB x) (p₁ ++ p₂) st =
        eval1CardProg c (prefixBits (2 * B) hB x) p₂
          (eval1CardProg c (prefixBits (2 * B) hB x) p₁ st) := by
      intro c p₁ p₂; induction p₁ with | nil => intros; rfl | cons _ _ ih => intro st; simp [eval1CardProg, ih]
    cases hc : cF x with
    | false =>
      rw [eval1CardProg_false, evalCondRWProg_append]
      have htm := (hTMS x).2.2 ((hMidC x).trans hc)
      have hCl := evalCondRWProg_clean (xP := prefixBits (2 * B) hB x) (hTMS x).2.1 (fun _ => false) (rMid x)
      refine ⟨by simp only [evalCondRWProg, evalCondRWOp, htm.1]; have hmi := hMidInp x; rw [hc] at hmi; exact hmi, ?_⟩
      simp only [evalCondRWProg, evalCondRWOp, ↓reduceIte, hCl.2.2.1.trans ((hMidC x).trans hc), selBool, htm.2]
      dsimp only [cF] at hc; simp [hc]
    | true =>
      rw [happ]
      have hct := eval1CardProg_clean_true (prefixBits (2 * B) hB x) (vTMSimAndCleanProg M hBud t) (hTMS x).2.1
        (fun _ => false) (rMid x) ((hMidC x).trans hc)
      refine ⟨by
        simp only [eval1CardProg, eval1CardOp, evalCondRWOp, hct.1]
        have hmi := hMidInp x; rw [hc] at hmi; exact hmi, ?_⟩
      simp only [eval1CardProg, eval1CardOp, evalCondRWOp, ↓reduceIte, hct.2.1, hct.2.2.1, hMidG x, selBool]
      dsimp only [cF] at hc; simp [hc]
  refine ⟨?_, ?_, ?_, fun x st hr => (hFullStg.final_eq x st hr).symm ▸ (hFinEval x).1,
    fun _ _ hw => by simp [thm11ExtendProto, hw]⟩
  · have hL1 := compile1CardProg_steps_le (show n + 2 * 0 = n by omega) owner prog1
    have hL2 := compile1CardProg_steps_le (Nat.sub_add_cancel hB) owner prog2
    have hL1a := (h1S (fun _ => false)).1; have hL1b := (hPS (fun _ => false)).1
    have hL2a := (hTMS (fun _ => false)).1
    change (compile1CardProg _ owner prog1).steps + (compile1CardProg _ owner prog2).steps ≤ _
    simp only [prog1, prog2, List.length_append, List.length_cons, List.length_nil] at hL1 hL2
    simp only [thm11LenBound, prog1, prog2]; omega
  · intro x st hr; rw [hFullStg.final_eq x st hr]
    have hres := (hFinEval x).2; dsimp only [thm11ExtendProto]; rw [← hres]
    cases hv : (eval1CardProg (cF x) (prefixBits (2 * B) hB x) prog2 (fun _ => false, rMid x)).2 rOut <;>
      simp [hv, regWorkState, bankWorkState, rOut, bitSuit, faceDownSlot, heartSuit, clubSuit]
  · intro pl x₁ x₂ hAg
    have hvis0 : (⟨encodeInput1Card x₁, regWorkState r0⟩ : TableState 2 n 48).vis =
        (⟨encodeInput1Card x₂, regWorkState r0⟩ : TableState 2 n 48).vis :=
      bankWorkState_vis (fun _ => rfl) (fun _ => rfl) r0 r0
    have hvf : ∀ y, ViewFrom pl (thm11ExtendProto hB owner P M hBud t) (encodeInput1Card y) =
        ((runExtendSubProto (thm11ExtendProto hB owner P M hBud t).toExtendSubProto
          ⟨encodeInput1Card y, regWorkState r0⟩).map fun q => viewOfTrace pl q.2).map
          fun v => ((⟨encodeInput1Card y, regWorkState r0⟩ : TableState 2 n 48).vis :: v.1, v.2) := fun y => by
      simp only [ViewFrom, runExtendProtocol, thm11ExtendProto, FinDist.map_map]; cases pl <;> rfl
    rw [hvf x₁, hvf x₂, hvis0]; apply FinDist.Equiv.pushforward
    cases pl; exact hFullStg.alice_equiv x₁ x₂ hAg; exact hFullStg.bob_equiv x₁ x₂ hAg
/-- **Theorem 11 (Constant-Aux Poly-Length Read-Write 1-Card Protocol):**
For `g ∈ NC¹` and `h ∈ SPACE-TIME(s, t)` with `PolyBounded s, t`, there exists `C` such that for
every budget `2 * B n ≤ n` satisfying `[DK21-E6]` (`3 * s (n - 2*B n) + 2 * Nat.clog 2 (n + 2) + C ≤ B n`),
`thm11Lang B hB g h` is in `InRW1CardSPConst` (`24` aux cards, `[DK21-P2-2]` restoring, `ExtendSecure`). -/
theorem theorem11_oneCard_rw_sound_restoring_secure {s t : ℕ → ℕ} {g h : BoolLang}
    (hg : InNC1 g) (hh : InSpaceTime s t h) (hsPoly : PolyBounded s) (htPoly : PolyBounded t) :
    ∃ C : ℕ, ∀ (B : ℕ → ℕ) (hB : ∀ n, 2 * B n ≤ n),
      (∀ n, 3 * s (n - 2 * B n) + 2 * Nat.clog 2 (n + 2) + C ≤ B n) →
      InRW1CardSPConst (thm11Lang B hB g h) := by
  obtain ⟨P, hPlen, _, hPeval⟩ := barrington_nc1_subset_5pbp hg; obtain ⟨M, hS, hdec⟩ := hh
  refine ⟨2 * Nat.clog 2 (M.states + 1), fun B hB hBud => ⟨24, fun owner => ?_⟩⟩
  have hMin : ∀ n, vTMMinSlots M (n - 2 * B n) (s (n - 2 * B n)) ≤ B n := fun n => by
    have := clog2_succ_le (hS (n - 2 * B n))
    have : Nat.clog 2 (n - 2 * B n + 2) ≤ Nat.clog 2 (n + 2) := clog2_mono (by omega)
    have := hBud n; unfold vTMMinSlots; omega
  let proto (n : ℕ) : ExtendProtocol n (2 * 24) :=
    thm11ExtendProto (hB n) (owner n) (P n) M (hMin n) (t (n - 2 * B n))
  have hsp := fun n => thm11ExtendProto_spec (hB n) (hS (n - 2 * B n)) (owner n) (P n) M
    (hMin n) (t (n - 2 * B n))
  have hLenPoly : PolyBounded (fun n => thm11LenBound (P n) M (B n) (s (n - 2 * B n)) (t (n - 2 * B n))) := by
    let pA := @polyBounded_add; let pC := @polyBounded_const; let pK := @polyBounded_const_mul
    have hBLe : ∀ n, B n ≤ n := fun n => by have := hB n; omega
    have hTM := polyBounded_vTMSimLen M (fun n => Nat.sub_le n (2 * B n)) hBLe hS hsPoly htPoly
    exact pK 120 (pA (pA (pA (pA (pK 6 (polyBounded_mono polyBounded_id hBLe)) (pC 1))
      (pA (pK 154 hPlen) (pC 50))) hTM) (pC 1))
  refine ⟨proto, polyBounded_mono hLenPoly fun n => (hsp n).1, fun n x st hr => ?_,
    fun n => (hsp n).2.2.1, fun n => (hsp n).2.2.2.1, fun n => (hsp n).2.2.2.2⟩
  rw [(hsp n).2.1 x st hr]; dsimp only
  rw [hPeval n x, hdec (n - 2 * B n) (prefixBits (2 * B n) (hB n) x)]; rfl
end PNP.DvorakKoucky21Theorem11RW1CardTheorem
