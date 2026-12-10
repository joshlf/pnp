/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedCook74PathSystemsCompletenessCore

/-!
# Clocked Cook (1974) Log-Space Closures and Bit-Sliced Tableau Spec

Establishes the uniform `Type 0` transducer-composition closure laws and the pure specification
for Stephen Cook's (1974) `P`-completeness reduction (`doi:10.1016/s0022-0000(74)80046-2`):

1. **Transducer Composition & `ClockedLogSpaceRed` Closures (`Section 1`):**
   Constructs `composeMT` and proves closure of `ClockedInDSPACEPolyLog k` (`1 ≤ k`),
   `ClockedInL`, `ClockedInSC`, and `ClockedInP_SpaceTime` under `ClockedLogSpaceRed`.
2. **Bit-Sliced Path-System Specification & Bit-Slice DFAs (`Section 2A`):**
   Defines `stToPathSystem`, proves `stToPathSystem_iff`, and verifies the LSB bit-slice
   predicates and counters shared by the log-space transducer.
-/

set_option autoImplicit false

namespace PNP.ClockedCook74ReductionBase

open PNP.ClockedCook74SpaceTimeTMRepairCore
open PNP.ClockedCook74PathSystemsCompletenessCore
open PNP.Cook74PathSystemCore
open PNP.Cook74PCompletenessAndTradeoffTheorem
open PNP.Hart78LogSpaceTransducerAndPadCore hiding Word LogSpaceFn InLogSpace LogSpaceRed
  pigeonhole_nat

/-- Left-move identity `applyWorkMove (h + 1) .left = h`. -/
theorem awm_l1 (h : Nat) : applyWorkMove (h + 1) .left = h := rfl
/-- Stay-move identity `applyWorkMove h .stay = h`. -/
theorem applyWorkMove_stay (h : Nat) : applyWorkMove h .stay = h := rfl
/-- Right-move identity `applyWorkMove h .right = h + 1`. -/
theorem applyWorkMove_right (h : Nat) : applyWorkMove h .right = h + 1 := rfl
private theorem applyWorkMove_left_pos {h : Nat} (_hh : 0 < h) : applyWorkMove h .left = h - 1 := rfl
/-- Input-head right-move from index `0` lands at index `1`. -/
theorem applyMove_zero_right (m : Nat) : applyMove m 0 .right = 1 := by dsimp only [applyMove]; simp
/-- Input-head right-move before `rightEnd` advances by `1`. -/
theorem applyMove_right_lt {m pos : Nat} (h : pos < m + 1) : applyMove m pos .right = pos + 1 := by
  dsimp only [applyMove]; simp [h]
/-- Input-head left-move from a positive head position decrements by `1`. -/
theorem applyMove_left_pos {m pos : Nat} (_h0 : 0 < pos) (_hm : pos ≤ m + 1) :
    applyMove m pos .left = pos - 1 := rfl
/-- Overwriting a tape cell with its existing value leaves the tape unchanged. -/
theorem setCell_self {g : Nat} (t : Nat → Fin g) (pos : Nat) :
    (fun j => if j = pos then t pos else t j) = t := by funext j; split_ifs with h <;> simp [h]
/-- Positive input-head positions never read `.leftEnd`. -/
theorem readInput_left_ne {x : List Bool} {pos : Nat} (hpos : 0 < pos) :
    readInput x pos ≠ .leftEnd := by
  cases pos with
  | zero => omega
  | succ k => dsimp only [readInput]; cases x[k]? with | none => decide | some b => cases b <;> decide
/-- Reading input at `k + 1` (`k < x.length`) returns `.bit x[k]`. -/
theorem readInput_succ_bit {x : List Bool} {k : Nat} (hk : k < x.length) :
    readInput x (k + 1) = .bit x[k] := by dsimp only [readInput]; rw [List.getElem?_eq_getElem hk]
/-- Reading input at `k + 1` (`x.length ≤ k`) returns `.rightEnd`. -/
theorem readInput_succ_rightEnd {x : List Bool} {k : Nat} (hk : x.length ≤ k) :
    readInput x (k + 1) = .rightEnd := by dsimp only [readInput]; rw [List.getElem?_eq_none hk]

/-! ## Section 1: Transducer Composition & `ClockedLogSpaceRed` Class Closures -/

section TransducerCompositionClosures

private abbrev cW2 : Fin 4 := 0
private abbrev cW1 : Fin 4 := 1
private abbrev cH : Fin 4 := 2
private abbrev cC : Fin 4 := 3

private def cmpAlpha (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM) : Nat :=
  max 4 (max F.numWorkSym M₂.numWorkSym) + 3

private theorem cmpAlpha_ge (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM) :
    4 ≤ cmpAlpha F M₂ ∧ F.numWorkSym + 2 < cmpAlpha F M₂ ∧ M₂.numWorkSym + 2 < cmpAlpha F M₂ := by
  dsimp only [cmpAlpha]; omega

private def cSymB {g : Nat} (hg : 4 ≤ g) : Fin g := ⟨0, by omega⟩
private def cSymL {g : Nat} (hg : 4 ≤ g) : Fin g := ⟨1, by omega⟩
private def cSym0 {g : Nat} (hg : 4 ≤ g) : Fin g := ⟨2, by omega⟩
private def cSym1 {g : Nat} (hg : 4 ≤ g) : Fin g := ⟨3, by omega⟩

private def cmpEncTapeSym : TapeSym → Fin 4
  | .leftEnd => ⟨0, by decide⟩ | .bit false => ⟨1, by decide⟩
  | .bit true => ⟨2, by decide⟩ | .rightEnd => ⟨3, by decide⟩

private def cmpDecTapeSym : Fin 4 → TapeSym
  | ⟨0, _⟩ => .leftEnd | ⟨1, _⟩ => .bit false | ⟨2, _⟩ => .bit true | ⟨3, _⟩ => .rightEnd

private theorem cmpDecTapeSym_enc (s : TapeSym) : cmpDecTapeSym (cmpEncTapeSym s) = s := by
  cases s with | leftEnd => rfl | rightEnd => rfl | bit b => cases b <;> rfl

private def cmpEncOptBool : Option Bool → Fin 4
  | none => ⟨0, by decide⟩ | some false => ⟨1, by decide⟩ | some true => ⟨2, by decide⟩

private def vec4 {α : Type} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3

@[simp] private theorem vec4_0 {α : Type} (a0 a1 a2 a3 : α) : vec4 a0 a1 a2 a3 cW2 = a0 := rfl
@[simp] private theorem vec4_1 {α : Type} (a0 a1 a2 a3 : α) : vec4 a0 a1 a2 a3 cW1 = a1 := rfl
@[simp] private theorem vec4_2 {α : Type} (a0 a1 a2 a3 : α) : vec4 a0 a1 a2 a3 cH = a2 := rfl
@[simp] private theorem vec4_3 {α : Type} (a0 a1 a2 a3 : α) : vec4 a0 a1 a2 a3 cC = a3 := rfl

private theorem vec4_ext {α : Type} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext ⟨i, hi⟩
  match i, hi with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3

private def mkCmpCfg {g : Nat} (q inH h0 : Nat) (t0 : Nat → Fin g) (h1 : Nat) (t1 : Nat → Fin g)
    (h2 : Nat) (t2 : Nat → Fin g) (h3 : Nat) (t3 : Nat → Fin g) : MultiTapeConfig 4 g where
  state := q; inHead := inH; workHeads := vec4 h0 h1 h2 h3; workTapes := vec4 t0 t1 t2 t3

private theorem mkCmp_heads_le {g q inH h0 : Nat} {t0 : Nat → Fin g} {h1 : Nat} {t1 : Nat → Fin g}
    {h2 : Nat} {t2 : Nat → Fin g} {h3 : Nat} {t3 : Nat → Fin g} {B : Nat}
    (hb0 : h0 ≤ B) (hb1 : h1 ≤ B) (hb2 : h2 ≤ B) (hb3 : h3 ≤ B) :
    ∀ i : Fin 4, (mkCmpCfg q inH h0 t0 h1 t1 h2 t2 h3 t3).workHeads i ≤ B := by
  intro ⟨i, hi⟩
  match i, hi with | 0, _ => exact hb0 | 1, _ => exact hb1 | 2, _ => exact hb2 | 3, _ => exact hb3

/-- Mixed-radix quotient and remainder identities for bounded packing. -/
theorem cmp_mul_add_div_mod {b k r : Nat} (hb : 0 < b) (hr : r < b) :
    (k * b + r) / b = k ∧ (k * b + r) % b = r :=
  ⟨by rw [Nat.mul_comm k b, Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.add_zero],
   by rw [Nat.mul_comm k b, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

/-- Decode an LSB-first bit list into a natural number. -/
def bitsVal : List Bool → Nat | [] => 0 | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs
private def CanonicalBits : List Bool → Prop | [] => True | b :: bs => CanonicalBits bs ∧ (bs = [] → b = true)

private theorem bitsVal_eq_zero_iff : ∀ bs : List Bool, CanonicalBits bs → (bitsVal bs = 0 ↔ bs = [])
  | [], _ => by simp [bitsVal]
  | b :: bs, hc => by
      dsimp only [CanonicalBits] at hc; dsimp only [bitsVal]
      cases bs with
      | nil => obtain ⟨_, hb⟩ := hc; simp [hb rfl]
      | cons c cs =>
          have := (bitsVal_eq_zero_iff (c :: cs) hc.1).not.mpr (by simp)
          constructor <;> intro h <;> [omega; cases h]

private theorem bitsLen_pos_le :
    ∀ bs : List Bool, CanonicalBits bs → bs ≠ [] → 2 ^ (bs.length - 1) ≤ bitsVal bs
  | [], _, hne => absurd rfl hne
  | [_], hc, _ => by obtain ⟨_, hb⟩ := hc; rw [hb rfl]; decide
  | b :: c :: cs, hc, _ => by
      have ih := bitsLen_pos_le (c :: cs) hc.1 (by simp)
      rw [List.length_cons, Nat.add_sub_cancel] at ih
      dsimp only [bitsVal, List.length_cons] at ih ⊢; rw [Nat.add_sub_cancel]
      cases c <;> cases b <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢; rw [Nat.pow_succ, Nat.mul_comm]; omega)

private theorem bitsLen_le (bs : List Bool) (hc : CanonicalBits bs) :
    bs.length ≤ Nat.log 2 (bitsVal bs + 1) + 1 := by
  by_cases hne : bs = []
  · subst hne; simp
  · have h1 : bs.length - 1 ≤ Nat.log 2 (bitsVal bs + 1) := by
      have hlog := Nat.log_mono_right (b := 2) (le_trans (bitsLen_pos_le bs hc hne) (Nat.le_succ _))
      rwa [Nat.log_pow (by decide)] at hlog
    omega

private def incBits : List Bool → List Bool
  | [] => [true] | false :: bs => true :: bs | true :: bs => false :: incBits bs

private theorem bitsVal_incBits (bs : List Bool) : bitsVal (incBits bs) = bitsVal bs + 1 := by
  induction bs with | nil => rfl | cons b bs ih => cases b <;> simp [incBits, bitsVal] <;> omega

private theorem incBits_length_le : ∀ bs : List Bool, (incBits bs).length ≤ bs.length + 1
  | [] => by decide | false :: _ => Nat.le_succ _ | true :: bs => Nat.succ_le_succ (incBits_length_le bs)

private theorem CanonicalBits_incBits : ∀ bs : List Bool, CanonicalBits bs → CanonicalBits (incBits bs)
  | [], _ => ⟨trivial, fun _ => rfl⟩
  | false :: _, hc => ⟨hc.1, fun _ => rfl⟩
  | true :: bs, hc => ⟨CanonicalBits_incBits bs hc.1, fun h => by
      cases bs with | nil => cases h | cons c _ => cases c <;> cases h⟩

private def decBits : List Bool → List Bool
  | [] => [] | [_] => [] | true :: c :: cs => false :: c :: cs | false :: c :: cs => true :: decBits (c :: cs)

private theorem decBits_length_le : ∀ bs : List Bool, (decBits bs).length ≤ bs.length
  | [] => le_rfl | [_] => Nat.zero_le _ | true :: _ :: _ => le_rfl
  | false :: c :: cs => Nat.succ_le_succ (decBits_length_le (c :: cs))

private theorem decBits_incBits : ∀ bs : List Bool, CanonicalBits bs → decBits (incBits bs) = bs
  | [], _ => rfl
  | false :: bs, hc => by cases bs with | nil => exact absurd (hc.2 rfl) (by decide) | cons _ _ => rfl
  | true :: bs, hc => by
      have ih := decBits_incBits bs hc.1; dsimp only [incBits]
      have hne : incBits bs ≠ [] := by
        cases bs with | nil => simp [incBits] | cons d _ => cases d <;> simp [incBits]
      cases hinc : incBits bs with | nil => exact absurd hinc hne | cons _ _ =>
        dsimp only [decBits]; rw [← hinc, ih]

private theorem CanonicalBits_decBits : ∀ bs : List Bool, CanonicalBits bs → CanonicalBits (decBits bs)
  | [], _ => trivial | [_], _ => trivial | true :: _ :: _, hc => ⟨hc.1, fun h => by cases h⟩
  | false :: c :: cs, hc => ⟨CanonicalBits_decBits (c :: cs) hc.1, fun _ => rfl⟩

private theorem bitsVal_decBits :
    ∀ bs : List Bool, CanonicalBits bs → bs ≠ [] → bitsVal (decBits bs) + 1 = bitsVal bs
  | [], _, h => absurd rfl h | [_], hc, _ => by obtain ⟨_, hb⟩ := hc; rw [hb rfl]; rfl
  | true :: _ :: _, _, _ => by dsimp only [decBits, bitsVal]; simp; omega
  | false :: c :: cs, hc, _ => by
      have ih := bitsVal_decBits (c :: cs) hc.1 (by simp); dsimp only [decBits, bitsVal] at ih ⊢; simp; omega

private def bitsTape {g : Nat} (hg : 4 ≤ g) (bs : List Bool) : Nat → Fin g
  | 0 => cSymL hg
  | j + 1 => match bs[j]? with | none => cSymB hg | some false => cSym0 hg | some true => cSym1 hg

private theorem bitsTape_ne_symL {g : Nat} (hg : 4 ≤ g) (bs : List Bool) (j : Nat) :
    bitsTape hg bs (j + 1) ≠ cSymL hg := by
  dsimp only [bitsTape]; cases bs[j]? with
  | none => intro h; cases Fin.val_eq_of_eq h
  | some b => cases b <;> intro h <;> cases Fin.val_eq_of_eq h

private theorem bitsTape_head1_symB_iff {g : Nat} (hg : 4 ≤ g) (bs : List Bool) :
    bitsTape hg bs 1 = cSymB hg ↔ bs = [] := by
  cases bs with | nil => simp [bitsTape] | cons b _ =>
    simp only [bitsTape, List.getElem?_cons_zero, reduceCtorEq, iff_false]
    cases b <;> intro h <;> cases Fin.val_eq_of_eq h

private def truePrefix : List Bool → Nat | true :: bs => truePrefix bs + 1 | _ => 0
private def falsePrefix : List Bool → Nat | false :: bs => falsePrefix bs + 1 | _ => 0

private theorem truePrefix_le : ∀ bs : List Bool, truePrefix bs ≤ bs.length
  | [] => by simp [truePrefix] | false :: _ => by simp [truePrefix]
  | true :: bs => Nat.succ_le_succ (truePrefix_le bs)

private theorem bitsTape_truePrefix_lt {g : Nat} (hg : 4 ≤ g) :
    ∀ bs : List Bool, ∀ j < truePrefix bs, bitsTape hg bs (j + 1) = cSym1 hg
  | [], _, hj => by cases hj | false :: _, _, hj => by cases hj | true :: _, 0, _ => rfl
  | true :: bs, j + 1, hj => bitsTape_truePrefix_lt hg bs j (Nat.lt_of_succ_lt_succ hj)

private theorem bitsTape_truePrefix_end {g : Nat} (hg : 4 ≤ g) :
    ∀ bs : List Bool, bitsTape hg bs (truePrefix bs + 1) ≠ cSym1 hg
  | [] => by intro h; cases Fin.val_eq_of_eq h | false :: _ => by intro h; cases Fin.val_eq_of_eq h
  | true :: bs => bitsTape_truePrefix_end hg bs

private theorem bitsTape_inc_aux {g : Nat} (hg : 4 ≤ g) :
    ∀ (bs : List Bool) (i : Nat),
      (if i + 1 = truePrefix bs + 1 then cSym1 hg
        else if 1 ≤ i + 1 ∧ i + 1 ≤ truePrefix bs then cSym0 hg else bitsTape hg bs (i + 1)) =
      bitsTape hg (incBits bs) (i + 1)
  | [], i => by cases i <;> rfl | false :: bs, i => by cases i <;> rfl | true :: _, 0 => rfl
  | true :: bs, i + 1 => by
      have ih := bitsTape_inc_aux hg bs i; dsimp only [truePrefix, incBits]
      simp only [show (i + 2 = truePrefix bs + 2) ↔ (i + 1 = truePrefix bs + 1) by omega,
        show (1 ≤ i + 2 ∧ i + 2 ≤ truePrefix bs + 1) ↔ (1 ≤ i + 1 ∧ i + 1 ≤ truePrefix bs) by omega]; exact ih

private theorem bitsTape_inc {g : Nat} (hg : 4 ≤ g) (bs : List Bool) :
    (fun j => if j = truePrefix bs + 1 then cSym1 hg
      else if 1 ≤ j ∧ j ≤ truePrefix bs then cSym0 hg else bitsTape hg bs j) = bitsTape hg (incBits bs) := by
  funext j; cases j with | zero => simp [bitsTape] | succ i => exact bitsTape_inc_aux hg bs i

private theorem falsePrefix_lt : ∀ bs : List Bool, CanonicalBits bs → bs ≠ [] → falsePrefix bs < bs.length
  | [], _, h => absurd rfl h | [_], hc, _ => by obtain ⟨_, hb⟩ := hc; rw [hb rfl]; decide
  | false :: c :: cs, hc, _ => by
      have ih := falsePrefix_lt (c :: cs) hc.1 (by simp); dsimp only [falsePrefix, List.length_cons] at ih ⊢; omega
  | true :: _ :: _, _, _ => by simp [falsePrefix]

private theorem bitsTape_falsePrefix_lt {g : Nat} (hg : 4 ≤ g) :
    ∀ bs : List Bool, ∀ j < falsePrefix bs, bitsTape hg bs (j + 1) = cSym0 hg
  | [], _, hj => by cases hj | true :: _, _, hj => by cases hj | false :: _, 0, _ => rfl
  | false :: bs, j + 1, hj => bitsTape_falsePrefix_lt hg bs j (Nat.lt_of_succ_lt_succ hj)

private theorem bitsTape_falsePrefix_end {g : Nat} (hg : 4 ≤ g) :
    ∀ bs : List Bool, CanonicalBits bs → bs ≠ [] → bitsTape hg bs (falsePrefix bs + 1) = cSym1 hg
  | [], _, h => absurd rfl h | [_], hc, _ => by obtain ⟨_, hb⟩ := hc; rw [hb rfl]; rfl
  | true :: _ :: _, _, _ => rfl | false :: c :: cs, hc, _ => bitsTape_falsePrefix_end hg (c :: cs) hc.1 (by simp)

private theorem bitsTape_dec_aux {g : Nat} (hg : 4 ≤ g) :
    ∀ (bs : List Bool), CanonicalBits bs → bs ≠ [] → ∀ i : Nat,
      (if i + 1 = falsePrefix bs + 1 then
        if bitsTape hg bs (falsePrefix bs + 2) = cSymB hg then cSymB hg else cSym0 hg
       else if 1 ≤ i + 1 ∧ i + 1 ≤ falsePrefix bs then cSym1 hg else bitsTape hg bs (i + 1)) =
      bitsTape hg (decBits bs) (i + 1)
  | [], _, h, _ => absurd rfl h | [_], hc, _, i => by obtain ⟨_, hb⟩ := hc; rw [hb rfl]; cases i <;> rfl
  | true :: c :: cs, _, _, 0 => by
      cases c <;>
        ( simp only [falsePrefix, decBits, bitsTape, List.getElem?_cons_succ, List.getElem?_cons_zero, ↓reduceIte]
          split_ifs with h
          · cases Fin.val_eq_of_eq h
          · rfl )
  | true :: _ :: _, _, _, _ + 1 => rfl
  | false :: _ :: _, _, _, 0 => rfl
  | false :: c :: cs, hc, _, i + 1 => by
      have ih := bitsTape_dec_aux hg (c :: cs) hc.1 (by simp) i; dsimp only [falsePrefix, decBits]
      simp only [show (i + 2 = falsePrefix (c :: cs) + 2) ↔ (i + 1 = falsePrefix (c :: cs) + 1) by omega,
        show (1 ≤ i + 2 ∧ i + 2 ≤ falsePrefix (c :: cs) + 1) ↔
          (1 ≤ i + 1 ∧ i + 1 ≤ falsePrefix (c :: cs)) by omega]; exact ih

private theorem bitsTape_dec {g : Nat} (hg : 4 ≤ g) (bs : List Bool) (hc : CanonicalBits bs) (hne : bs ≠ []) :
    (fun j => if j = falsePrefix bs + 1 then
      if bitsTape hg bs (falsePrefix bs + 2) = cSymB hg then cSymB hg else cSym0 hg
     else if 1 ≤ j ∧ j ≤ falsePrefix bs then cSym1 hg else bitsTape hg bs j) = bitsTape hg (decBits bs) := by
  funext j; cases j with | zero => simp [bitsTape] | succ i => exact bitsTape_dec_aux hg bs hc hne i

private def encSym {g : Nat} (N : Nat) (hN : N + 2 < g) (a : Fin N) : Fin g :=
  ⟨a.val + 2, lt_trans (Nat.add_lt_add_right a.isLt 2) hN⟩

private def decSym {g : Nat} (N : Nat) (blk : Fin N) (s : Fin g) : Fin N :=
  if h : 2 ≤ s.val ∧ s.val - 2 < N then ⟨s.val - 2, h.2⟩ else blk

private theorem decSym_enc {g : Nat} {N : Nat} (hN : N + 2 < g) (blk a : Fin N) :
    decSym N blk (encSym N hN a) = a := by
  dsimp only [decSym, encSym]
  split_ifs with h <;> [exact Fin.ext (by dsimp only; omega); exact absurd ⟨by omega, by omega⟩ h]

private theorem decSym_symB {g : Nat} (hg : 4 ≤ g) (N : Nat) (blk : Fin N) :
    decSym N blk (cSymB hg) = blk := by dsimp only [decSym, cSymB]; simp

private def w2Tape (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (t : Nat → Fin M₂.numWorkSym) : Nat → Fin (cmpAlpha F M₂)
  | 0 => cSymL (cmpAlpha_ge F M₂).1
  | j + 1 => if t j = M₂.blankSym then cSymB (cmpAlpha_ge F M₂).1 else encSym _ (cmpAlpha_ge F M₂).2.2 (t j)

private theorem decW2_w2Tape (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (t : Nat → Fin M₂.numWorkSym) (j : Nat) :
    decSym _ M₂.blankSym (w2Tape F M₂ t (j + 1)) = t j := by
  dsimp only [w2Tape]; split_ifs with h
  · rw [decSym_symB, h]
  · exact decSym_enc (cmpAlpha_ge F M₂).2.2 M₂.blankSym (t j)

private theorem w2Tape_ne_symL (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (t : Nat → Fin M₂.numWorkSym) (j : Nat) : w2Tape F M₂ t (j + 1) ≠ cSymL (cmpAlpha_ge F M₂).1 := by
  dsimp only [w2Tape]; split_ifs
  · intro h; cases Fin.val_eq_of_eq h
  · intro h; have := congrArg Fin.val h; dsimp only [encSym, cSymL] at this; omega

private def encW2Write (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (a : Fin M₂.numWorkSym) : Fin (cmpAlpha F M₂) :=
  if a == M₂.blankSym then cSymB (cmpAlpha_ge F M₂).1 else encSym _ (cmpAlpha_ge F M₂).2.2 a

private theorem w2Tape_set (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (t : Nat → Fin M₂.numWorkSym) (k : Nat) (a : Fin M₂.numWorkSym) :
    (fun j => if j = k + 1 then encW2Write F M₂ a else w2Tape F M₂ t j) =
      w2Tape F M₂ (fun i => if i = k then a else t i) := by
  funext j; cases j with | zero => rfl | succ i =>
    by_cases hi : i = k
    · subst hi; simp only [↓reduceIte, w2Tape, encW2Write]; by_cases hb : a = M₂.blankSym <;> simp [hb]
    · simp [hi, w2Tape]

private def w1Tape (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (m : Nat) (t : Nat → Fin F.numWorkSym) : Nat → Fin (cmpAlpha F M₂)
  | 0 => cSymL (cmpAlpha_ge F M₂).1
  | j + 1 => if j < m then encSym _ (cmpAlpha_ge F M₂).2.1 (t j) else cSymB (cmpAlpha_ge F M₂).1

private theorem decW1_w1Tape (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (m : Nat) (t : Nat → Fin F.numWorkSym) (hm : ∀ j, m ≤ j → t j = F.blankSym) (j : Nat) :
    decSym _ F.blankSym (w1Tape F M₂ m t (j + 1)) = t j := by
  dsimp only [w1Tape]; split_ifs with h
  · exact decSym_enc (cmpAlpha_ge F M₂).2.1 F.blankSym (t j)
  · rw [decSym_symB, hm j (by omega)]

private theorem w1Tape_ne_symL (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (m : Nat) (t : Nat → Fin F.numWorkSym) (j : Nat) : w1Tape F M₂ m t (j + 1) ≠ cSymL (cmpAlpha_ge F M₂).1 := by
  dsimp only [w1Tape]; split_ifs
  · intro h; have := congrArg Fin.val h; dsimp only [encSym, cSymL] at this; omega
  · intro h; cases Fin.val_eq_of_eq h

private theorem w1Tape_ne_symB_lt (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    {m j : Nat} (hj : j < m) (t : Nat → Fin F.numWorkSym) :
    w1Tape F M₂ m t (j + 1) ≠ cSymB (cmpAlpha_ge F M₂).1 := by
  dsimp only [w1Tape]; simp only [hj, ↓reduceIte]
  intro h; have := congrArg Fin.val h; dsimp only [encSym, cSymB] at this; omega

private theorem w1Tape_set (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (m : Nat) (t : Nat → Fin F.numWorkSym) (k : Nat) (hk : k ≤ m) (a : Fin F.numWorkSym) :
    (fun j => if j = k + 1 then encSym _ (cmpAlpha_ge F M₂).2.1 a else w1Tape F M₂ m t j) =
      w1Tape F M₂ (max m (k + 1)) (fun i => if i = k then a else t i) := by
  funext j; cases j with | zero => rfl | succ i =>
    by_cases hi : i = k
    · subst hi; simp only [↓reduceIte, w1Tape, show i < max m (i + 1) by omega]
    · simp only [show i + 1 ≠ k + 1 by omega, ↓reduceIte, w1Tape, hi]
      by_cases him : i < m <;>
        [simp [him, show i < max m (k + 1) by omega]; simp [him, show ¬ (i < max m (k + 1)) by omega]]

private theorem w1Tape_blank_reset (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (m : Nat) (t : Nat → Fin F.numWorkSym) :
    (fun j => if 1 ≤ j ∧ j ≤ m then cSymB (cmpAlpha_ge F M₂).1 else w1Tape F M₂ m t j) =
      w1Tape F M₂ 0 (fun _ => F.blankSym) := by
  funext j; cases j with | zero => simp [w1Tape] | succ i =>
    dsimp only [w1Tape]; by_cases hi : i < m <;> [simp [show 1 ≤ i + 1 ∧ i + 1 ≤ m by omega]; simp [hi]]

private def cmpQ (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM) : Nat :=
  3 + 22 * M₂.numStates * F.numStates * 4

private theorem cmpQ_ge3 (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM) : 3 ≤ cmpQ F M₂ := by
  dsimp only [cmpQ]; omega

private def cmpSt (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (ph : Fin 22) (q₂ : Fin M₂.numStates) (q₁ : Fin F.numStates) (b : Fin 4) : Fin (cmpQ F M₂) :=
  ⟨3 + ((ph.val * M₂.numStates + q₂.val) * F.numStates + q₁.val) * 4 + b.val, by
    have h1 := ph.isLt; have h2 := q₂.isLt; have h3 := q₁.isLt; have h4 := b.isLt
    have h5 : ph.val * M₂.numStates + q₂.val + 1 ≤ 22 * M₂.numStates := by
      have := Nat.mul_le_mul_right M₂.numStates h1; rw [Nat.succ_mul] at this; omega
    have h6 : (ph.val * M₂.numStates + q₂.val) * F.numStates + q₁.val + 1 ≤ 22 * M₂.numStates * F.numStates := by
      have := Nat.mul_le_mul_right F.numStates h5; rw [Nat.succ_mul] at this; omega
    have h7 : ((ph.val * M₂.numStates + q₂.val) * F.numStates + q₁.val) * 4 + b.val + 1 ≤
        22 * M₂.numStates * F.numStates * 4 := by
      have := Nat.mul_le_mul_right 4 h6; rw [Nat.succ_mul] at this; omega
    dsimp only [cmpQ]; omega⟩

private def cmpUnpack (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (k : Nat) (hk : 3 + k < cmpQ F M₂) : Fin 22 × Fin M₂.numStates × Fin F.numStates × Fin 4 :=
  have hk_lt : k < 22 * M₂.numStates * F.numStates * 4 := by dsimp only [cmpQ] at hk; omega
  let r1 := k / 4
  have hr1 : r1 < 22 * M₂.numStates * F.numStates := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hk_lt (Nat.mul_comm _ 4))
  let r2 := r1 / F.numStates
  have hr2 : r2 < 22 * M₂.numStates := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hr1 (Nat.mul_comm _ F.numStates))
  (⟨r2 / M₂.numStates, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hr2 (Nat.mul_comm _ M₂.numStates))⟩,
   ⟨r2 % M₂.numStates, Nat.mod_lt _ M₂.initState.pos⟩,
   ⟨r1 % F.numStates, Nat.mod_lt _ F.initState.pos⟩, ⟨k % 4, Nat.mod_lt _ (by decide)⟩)

private theorem cmpUnpack_pack (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (ph : Fin 22) (q₂ : Fin M₂.numStates) (q₁ : Fin F.numStates) (b : Fin 4)
    (hk : 3 + (((ph.val * M₂.numStates + q₂.val) * F.numStates + q₁.val) * 4 + b.val) < cmpQ F M₂) :
    cmpUnpack F M₂ (((ph.val * M₂.numStates + q₂.val) * F.numStates + q₁.val) * 4 + b.val) hk = (ph, q₂, q₁, b) := by
  have hp1 := cmp_mul_add_div_mod (by decide : 0 < 4) b.isLt
    (k := (ph.val * M₂.numStates + q₂.val) * F.numStates + q₁.val)
  have hp2 := cmp_mul_add_div_mod F.initState.pos q₁.isLt (k := ph.val * M₂.numStates + q₂.val)
  have hp3 := cmp_mul_add_div_mod M₂.initState.pos q₂.isLt (k := ph.val)
  dsimp only [cmpUnpack]; congr 1
  · exact Fin.ext (by dsimp only; rw [hp1.1, hp2.1, hp3.1])
  · congr 1
    · exact Fin.ext (by dsimp only; rw [hp1.1, hp2.1, hp3.2])
    · congr 1
      · exact Fin.ext (by dsimp only; rw [hp1.1, hp2.2])
      · exact Fin.ext hp1.2

private def cmpStayAll {g : Nat} (s : Fin 4 → Fin g) : Fin 4 → Fin g × HeadMove :=
  vec4 (s cW2, .stay) (s cW1, .stay) (s cH, .stay) (s cC, .stay)

private def cmpDecLogic {g : Nat} (hg : 4 ≤ g) (p0 p1 p2 p3 donePh : Fin 22) (sub : Nat) (sym : Fin g) :
    Fin 22 × Bool × Fin g × HeadMove :=
  let sB := cSymB hg; let sL := cSymL hg; let s0 := cSym0 hg; let s1 := cSym1 hg
  match sub with
  | 0 => if sym == s0 then (p0, false, s1, .right)
      else if sym == s1 then (p1, false, s0, .right) else (donePh, true, sym, .stay)
  | 1 => ((if sym == sB then p2 else p3), false, sym, .left)
  | 2 => (p3, false, sB, .left)
  | _ => if sym != sL then (p3, false, sym, .left) else (donePh, true, sym, .right)

private def cmpClrLogic {g : Nat} (hg : 4 ≤ g) (p0 p1 donePh : Fin 22) (sub : Nat) (sym : Fin g) :
    Fin 22 × Fin g × HeadMove :=
  let sB := cSymB hg; let sL := cSymL hg
  match sub with
  | 0 => if sym != sB then (p0, sym, .right) else (p1, sym, .left)
  | _ => if sym != sL then (p1, sB, .left) else (donePh, sym, .right)

private def cmpStepCore (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (ph : Fin 22) (q₂ : Fin M₂.numStates) (q₁ : Fin F.numStates) (b : Fin 4)
    (ins : TapeSym) (s : Fin 4 → Fin (cmpAlpha F M₂)) :
    Fin (cmpQ F M₂) × HeadMove × (Fin 4 → Fin (cmpAlpha F M₂) × HeadMove) × Option Bool :=
  have hg := (cmpAlpha_ge F M₂).1
  let sB := cSymB hg; let sL := cSymL hg; let s0 := cSym0 hg; let s1 := cSym1 hg
  let stay := cmpStayAll s; let st := cmpSt F M₂
  let setH (op) := vec4 (s cW2, .stay) (s cW1, .stay) op (s cC, .stay)
  let setC (op) := vec4 (s cW2, .stay) (s cW1, .stay) (s cH, .stay) op
  let setW1 (op) := vec4 (s cW2, .stay) op (s cH, .stay) (s cC, .stay)
  match ph.val with
  | 0 =>
      if M₂.haltedState q₂ then
        (⟨if q₂ == M₂.accState then 1 else 2, by split_ifs <;> exact lt_of_lt_of_le (by decide) (cmpQ_ge3 F M₂)⟩,
          .stay, stay, none)
      else if s cH == sB then (st ⟨14, by decide⟩ q₂ F.initState (cmpEncTapeSym .leftEnd), .stay, stay, none)
      else (st ⟨1, by decide⟩ q₂ F.initState 0, .stay, stay, none)
  | 1 =>
      if s cH != sB then (st ⟨1, by decide⟩ q₂ q₁ b, .stay,
        vec4 (s cW2, .stay) (s cW1, .stay) (s cH, .right) (s cH, .right), none)
      else (st ⟨2, by decide⟩ q₂ q₁ b, .stay,
        vec4 (s cW2, .stay) (s cW1, .stay) (s cH, .left) (s cC, .left), none)
  | 2 =>
      if s cH != sL then (st ⟨2, by decide⟩ q₂ q₁ b, .stay,
        vec4 (s cW2, .stay) (s cW1, .stay) (s cH, .left) (s cC, .left), none)
      else (st ⟨3, by decide⟩ q₂ q₁ b, .stay,
        vec4 (s cW2, .stay) (s cW1, .stay) (s cH, .right) (s cC, .right), none)
  | 3 | 4 | 5 | 6 =>
      let r := cmpDecLogic hg ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩
        ⟨7, by decide⟩ (ph.val - 3) (s cC)
      (st r.1 q₂ q₁ (if r.2.1 then 0 else b), .stay, setC r.2.2, none)
  | 7 =>
      if q₁ == F.haltState then (st ⟨9, by decide⟩ q₂ q₁ (cmpEncTapeSym .rightEnd), .stay, stay, none)
      else
        let res := F.delta q₁ ins (decSym _ F.blankSym (s cW1))
        (st ⟨8, by decide⟩ q₂ res.1 (cmpEncOptBool res.2.2.2.2), res.2.1,
          setW1 (encSym _ (cmpAlpha_ge F M₂).2.1 res.2.2.1, res.2.2.2.1), none)
  | 8 =>
      let w1Op := (s cW1, if s cW1 == sL then HeadMove.right else .stay)
      if b == 0 then (st ⟨7, by decide⟩ q₂ q₁ 0, .stay, setW1 w1Op, none)
      else if s cC == sB then (st ⟨9, by decide⟩ q₂ q₁ (cmpEncTapeSym (.bit (b.val == 2))), .stay, setW1 w1Op, none)
      else (st ⟨3, by decide⟩ q₂ q₁ 0, .stay, setW1 w1Op, none)
  | 9 | 10 =>
      let r := cmpClrLogic hg ⟨9, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩ (ph.val - 9) (s cW1)
      (st r.1 q₂ q₁ b, .stay, setW1 r.2, none)
  | 11 | 12 =>
      let r := cmpClrLogic hg ⟨11, by decide⟩ ⟨12, by decide⟩ ⟨13, by decide⟩ (ph.val - 11) (s cC)
      (st r.1 q₂ q₁ b, .stay, setC r.2, none)
  | 13 =>
      if ins != .leftEnd then (st ⟨13, by decide⟩ q₂ q₁ b, .left, stay, none)
      else (st ⟨14, by decide⟩ q₂ q₁ b, .stay, stay, none)
  | 14 =>
      let inSym := cmpDecTapeSym b; let res := M₂.delta q₂ inSym (decSym _ M₂.blankSym (s cW2))
      let hOp : Fin 4 := match res.2.1 with
        | .stay => ⟨1, by decide⟩
        | .left => if s cH == sB then ⟨1, by decide⟩ else ⟨0, by decide⟩
        | .right => if inSym == .rightEnd then ⟨1, by decide⟩ else ⟨2, by decide⟩
      (st ⟨15, by decide⟩ res.1 F.initState hOp, .stay,
        vec4 (encW2Write F M₂ res.2.2.1, res.2.2.2) (s cW1, .stay) (s cH, .stay) (s cC, .stay), none)
  | 15 =>
      let w2Op := (s cW2, if s cW2 == sL then HeadMove.right else .stay)
      let nextPh : Fin 22 := if b == 0 then ⟨18, by decide⟩ else if b == 2 then ⟨16, by decide⟩ else ⟨0, by decide⟩
      (st nextPh q₂ q₁ 0, .stay, vec4 w2Op (s cW1, .stay) (s cH, .stay) (s cC, .stay), none)
  | 16 =>
      if s cH == s1 then (st ⟨16, by decide⟩ q₂ q₁ b, .stay, setH (s0, .right), none)
      else (st ⟨17, by decide⟩ q₂ q₁ b, .stay, setH (s1, .left), none)
  | 17 =>
      if s cH != sL then (st ⟨17, by decide⟩ q₂ q₁ b, .stay, setH (s cH, .left), none)
      else (st ⟨0, by decide⟩ q₂ q₁ 0, .stay, setH (s cH, .right), none)
  | 18 | 19 | 20 | 21 =>
      let r := cmpDecLogic hg ⟨18, by decide⟩ ⟨19, by decide⟩ ⟨20, by decide⟩ ⟨21, by decide⟩
        ⟨0, by decide⟩ (ph.val - 18) (s cH)
      (st r.1 q₂ q₁ (if r.2.1 then 0 else b), .stay, setH r.2.2, none)
  | _ => (st ⟨0, by decide⟩ q₂ q₁ 0, .stay, stay, none)

private def cmpDelta (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (q : Fin (cmpQ F M₂)) (ins : TapeSym) (s : Fin 4 → Fin (cmpAlpha F M₂)) :
    Fin (cmpQ F M₂) × HeadMove × (Fin 4 → Fin (cmpAlpha F M₂) × HeadMove) × Option Bool :=
  have hg := (cmpAlpha_ge F M₂).1
  if h3 : q.val < 3 then
    match q.val with
    | 0 => (cmpSt F M₂ ⟨0, by decide⟩ M₂.initState F.initState 0, .stay,
        vec4 (cSymL hg, .right) (cSymL hg, .right) (cSymL hg, .right) (cSymL hg, .right), none)
    | 1 => (⟨1, lt_of_lt_of_le (by decide) (cmpQ_ge3 F M₂)⟩, .stay, cmpStayAll s, none)
    | _ => (⟨2, lt_of_lt_of_le (by decide) (cmpQ_ge3 F M₂)⟩, .stay, cmpStayAll s, none)
  else
    let u := cmpUnpack F M₂ (q.val - 3) (by have := q.isLt; omega)
    cmpStepCore F M₂ u.1 u.2.1 u.2.2.1 u.2.2.2 ins s

/-- Uniform Transducer–Decider Composition (`composeMT F M₂`):
Given any `ClockedSpaceTimeTransducer F` and `ClockedSpaceTimeTM M₂`, constructs a uniform
`4`-worktape machine simulating `M₂` on the virtual output `F(x)` on demand by storing `M₂`'s
work tape, `M₂`'s input head in binary, and re-running `F` up to the needed output bit. -/
def composeMT (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM) :
    MultiTapeMachine 4 (cmpAlpha F M₂) where
  hK := by decide
  hg := Nat.lt_of_lt_of_le (by decide) (cmpAlpha_ge F M₂).1
  numStates := cmpQ F M₂
  hQ := cmpQ_ge3 F M₂
  delta := cmpDelta F M₂

private theorem cmpDelta_zero (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (ins : TapeSym) (s : Fin 4 → Fin (cmpAlpha F M₂)) :
    (composeMT F M₂).delta ⟨0, Nat.lt_of_lt_of_le (by decide) (cmpQ_ge3 F M₂)⟩ ins s =
      (cmpSt F M₂ ⟨0, by decide⟩ M₂.initState F.initState 0, .stay,
        vec4 (cSymL (cmpAlpha_ge F M₂).1, .right) (cSymL (cmpAlpha_ge F M₂).1, .right)
          (cSymL (cmpAlpha_ge F M₂).1, .right) (cSymL (cmpAlpha_ge F M₂).1, .right), none) := rfl

private theorem cmpDelta_pack (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (ph : Fin 22) (q₂ : Fin M₂.numStates) (q₁ : Fin F.numStates) (b : Fin 4)
    (ins : TapeSym) (s : Fin 4 → Fin (cmpAlpha F M₂)) :
    (composeMT F M₂).delta (cmpSt F M₂ ph q₂ q₁ b) ins s = cmpStepCore F M₂ ph q₂ q₁ b ins s := by
  dsimp only [composeMT, cmpDelta]
  have hge : ¬ ((cmpSt F M₂ ph q₂ q₁ b).val < 3) := by dsimp only [cmpSt]; omega
  simp only [hge, ↓reduceDIte]
  have hsub : (cmpSt F M₂ ph q₂ q₁ b).val - 3 =
      ((ph.val * M₂.numStates + q₂.val) * F.numStates + q₁.val) * 4 + b.val := by
    dsimp only [cmpSt]; omega
  have h1 := cmpUnpack_pack F M₂ ph q₂ q₁ b
    (by have hlt := (cmpSt F M₂ ph q₂ q₁ b).isLt; dsimp only [cmpSt] at hlt; omega)
  simp only [hsub, h1]

private theorem cmp_st_ne12 (F : ClockedSpaceTimeTransducer) (M₂ : ClockedSpaceTimeTM)
    (ph : Fin 22) (q₂ : Fin M₂.numStates) (q₁ : Fin F.numStates) (b : Fin 4) :
    ¬ ((cmpSt F M₂ ph q₂ q₁ b).val = 1 ∨ (cmpSt F M₂ ph q₂ q₁ b).val = 2) := by
  dsimp only [cmpSt]; omega

private theorem cmp_one {F : ClockedSpaceTimeTransducer} {M₂ : ClockedSpaceTimeTM}
    {x : List Bool} {maxH : Nat} {ph ph' : Fin 22} {q₂ q₂' : Fin M₂.numStates}
    {q₁ q₁' : Fin F.numStates} {b b' : Fin 4} {inH inH' h0 h0' h1 h1' h2 h2' h3 h3' : Nat}
    {t0 t0' t1 t1' t2 t2' t3 t3' : Nat → Fin (cmpAlpha F M₂)}
    {inMv : HeadMove} {op0 op1 op2 op3 : Fin (cmpAlpha F M₂) × HeadMove}
    (hd : cmpStepCore F M₂ ph q₂ q₁ b (readInput x inH) (vec4 (t0 h0) (t1 h1) (t2 h2) (t3 h3)) =
      (cmpSt F M₂ ph' q₂' q₁' b', inMv, vec4 op0 op1 op2 op3, none))
    (hin : applyMove x.length inH inMv = inH')
    (hm : h0 ≤ maxH ∧ h1 ≤ maxH ∧ h2 ≤ maxH ∧ h3 ≤ maxH)
    (hm' : h0' ≤ maxH ∧ h1' ≤ maxH ∧ h2' ≤ maxH ∧ h3' ≤ maxH)
    (hh0 : applyWorkMove h0 op0.2 = h0') (ht0 : (fun j => if j = h0 then op0.1 else t0 j) = t0')
    (hh1 : applyWorkMove h1 op1.2 = h1') (ht1 : (fun j => if j = h1 then op1.1 else t1 j) = t1')
    (hh2 : applyWorkMove h2 op2.2 = h2') (ht2 : (fun j => if j = h2 then op2.1 else t2 j) = t2')
    (hh3 : applyWorkMove h3 op3.2 = h3') (ht3 : (fun j => if j = h3 then op3.1 else t3 j) = t3') :
    (∀ s ≤ 1, ∀ i, ((composeMT F M₂).runSteps x s
        (mkCmpCfg (cmpSt F M₂ ph q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2 h3 t3)).1.workHeads i ≤ maxH) ∧
      ((composeMT F M₂).runSteps x 1
        (mkCmpCfg (cmpSt F M₂ ph q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2 h3 t3)).1 =
      mkCmpCfg (cmpSt F M₂ ph' q₂' q₁' b').val inH' h0' t0' h1' t1' h2' t2' h3' t3' := by
  have hsVec : (fun i : Fin 4 =>
      (mkCmpCfg (cmpSt F M₂ ph q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2 h3 t3).workTapes i
        ((mkCmpCfg (cmpSt F M₂ ph q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2 h3 t3).workHeads i)) =
      vec4 (t0 h0) (t1 h1) (t2 h2) (t3 h3) := vec4_ext rfl rfl rfl rfl
  refine mt_step_run (composeMT F M₂) x _ _ maxH (cmpSt F M₂ ph' q₂' q₁' b') inMv (vec4 op0 op1 op2 op3)
    none (cmpSt F M₂ ph q₂ q₁ b).isLt (cmp_st_ne12 F M₂ ph q₂ q₁ b)
    (by change (composeMT F M₂).delta (cmpSt F M₂ ph q₂ q₁ b) _ _ = _; rw [hsVec, cmpDelta_pack]; exact hd)
    (mkCmp_heads_le hm.1 hm.2.1 hm.2.2.1 hm.2.2.2) (mkCmp_heads_le hm'.1 hm'.2.1 hm'.2.2.1 hm'.2.2.2) ?_
  have hwH : (fun i => applyWorkMove ((mkCmpCfg (cmpSt F M₂ ph q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2 h3 t3).workHeads i)
      (vec4 op0 op1 op2 op3 i).2) = vec4 h0' h1' h2' h3' := vec4_ext hh0 hh1 hh2 hh3
  have hwT : (fun i j => if j = (mkCmpCfg (cmpSt F M₂ ph q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2 h3 t3).workHeads i then
      (vec4 op0 op1 op2 op3 i).1 else
      (mkCmpCfg (cmpSt F M₂ ph q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2 h3 t3).workTapes i j) =
      vec4 t0' t1' t2' t3' := vec4_ext ht0 ht1 ht2 ht3
  change MultiTapeConfig.mk (cmpSt F M₂ ph' q₂' q₁' b').val (applyMove x.length inH inMv) _ _ =
    mkCmpCfg (cmpSt F M₂ ph' q₂' q₁' b').val inH' h0' t0' h1' t1' h2' t2' h3' t3'
  rw [hin, hwH, hwT]; rfl

private theorem cmp_iter_seq {F : ClockedSpaceTimeTransducer} {M₂ : ClockedSpaceTimeTM}
    {x : List Bool} {maxH : Nat} (cfg : Nat → MultiTapeConfig 4 (cmpAlpha F M₂)) :
    ∀ n : Nat, (∀ i, (cfg 0).workHeads i ≤ maxH) →
      (∀ j < n, (∀ s ≤ 1, ∀ i, ((composeMT F M₂).runSteps x s (cfg j)).1.workHeads i ≤ maxH) ∧
        ((composeMT F M₂).runSteps x 1 (cfg j)).1 = cfg (j + 1)) →
      (∀ s ≤ n, ∀ i, ((composeMT F M₂).runSteps x s (cfg 0)).1.workHeads i ≤ maxH) ∧
        ((composeMT F M₂).runSteps x n (cfg 0)).1 = cfg n
  | 0, hm0, _ => ⟨fun s hs i => by rw [Nat.le_zero.mp hs]; exact hm0 i, rfl⟩
  | n + 1, hm0, hs => mt_runSteps_seq (cmp_iter_seq cfg n hm0 fun j hj => hs j (Nat.lt_succ_of_lt hj))
      (hs n (Nat.lt_succ_self n))

private theorem cmp_copyHC {F : ClockedSpaceTimeTransducer} {M₂ : ClockedSpaceTimeTM}
    {x : List Bool} {maxH : Nat} {q₂ : Fin M₂.numStates} {q₁ : Fin F.numStates} {b : Fin 4}
    {inH h0 h1 : Nat} {t0 t1 : Nat → Fin (cmpAlpha F M₂)} {hs : List Bool}
    (hm0 : h0 ≤ maxH) (hm1 : h1 ≤ maxH) (hmH : hs.length + 1 ≤ maxH) :
    let hg := (cmpAlpha_ge F M₂).1
    (∀ s ≤ 2 * hs.length + 2, ∀ i, ((composeMT F M₂).runSteps x s (mkCmpCfg (cmpSt F M₂ ⟨1, by decide⟩ q₂ q₁ b).val
      inH h0 t0 h1 t1 1 (bitsTape hg hs) 1 (bitsTape hg []))).1.workHeads i ≤ maxH) ∧
    ((composeMT F M₂).runSteps x (2 * hs.length + 2) (mkCmpCfg (cmpSt F M₂ ⟨1, by decide⟩ q₂ q₁ b).val
      inH h0 t0 h1 t1 1 (bitsTape hg hs) 1 (bitsTape hg []))).1 =
      mkCmpCfg (cmpSt F M₂ ⟨3, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 1 (bitsTape hg hs) 1 (bitsTape hg hs) := by
  intro hg
  let cTape : Nat → Nat → Fin (cmpAlpha F M₂) := fun k j => if j ≤ k then bitsTape hg hs j else bitsTape hg [] j
  have hc0 : cTape 0 = bitsTape hg [] := by funext j; cases j <;> simp [cTape, bitsTape]
  have hcN : cTape hs.length = bitsTape hg hs := by
    funext j; cases j with | zero => simp [cTape] | succ i =>
      dsimp only [cTape, bitsTape]; by_cases hi : i + 1 ≤ hs.length <;>
        [simp [hi]; simp [hi, List.getElem?_eq_none (by omega : hs.length ≤ i)]]
  have hl1 := cmp_iter_seq (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
    (fun j => mkCmpCfg (cmpSt F M₂ ⟨1, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1
      (j + 1) (bitsTape hg hs) (j + 1) (cTape j)) hs.length
    (mkCmp_heads_le hm0 hm1 (by omega) (by omega)) (fun j hj => by
      have hne : bitsTape hg hs (j + 1) ≠ cSymB hg := by
        dsimp only [bitsTape]; rw [List.getElem?_eq_getElem hj]
        cases hs[j] <;> intro h <;> cases Fin.val_eq_of_eq h
      have hd : cmpStepCore F M₂ ⟨1, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (bitsTape hg hs (j + 1)) (cTape j (j + 1))) =
          (cmpSt F M₂ ⟨1, by decide⟩ q₂ q₁ b, .stay, vec4 (t0 h0, .stay) (t1 h1, .stay)
            (bitsTape hg hs (j + 1), .right) (bitsTape hg hs (j + 1), .right), none) := by
        dsimp only [cmpStepCore]; simp [bne_iff_ne.mpr hne]
      have htc : (fun idx => if idx = j + 1 then bitsTape hg hs (j + 1) else cTape j idx) = cTape (j + 1) := by
        funext idx; dsimp only [cTape]; by_cases hidx : idx = j + 1
        · subst hidx; simp
        · simp [hidx, show idx ≤ j + 1 ↔ idx ≤ j by omega]
      exact cmp_one hd (applyMove_stay_eq x inH) ⟨hm0, hm1, by omega, by omega⟩ ⟨hm0, hm1, by omega, by omega⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) rfl htc)
  rw [hc0] at hl1; rw [hcN] at hl1
  have hd12 : cmpStepCore F M₂ ⟨1, by decide⟩ q₂ q₁ b (readInput x inH)
      (vec4 (t0 h0) (t1 h1) (bitsTape hg hs (hs.length + 1)) (bitsTape hg hs (hs.length + 1))) =
      (cmpSt F M₂ ⟨2, by decide⟩ q₂ q₁ b, .stay, vec4 (t0 h0, .stay) (t1 h1, .stay)
        (bitsTape hg hs (hs.length + 1), .left) (bitsTape hg hs (hs.length + 1), .left), none) := by
    dsimp only [cmpStepCore, bitsTape]; simp
  have hs12 := cmp_one hd12 (applyMove_stay_eq x inH) ⟨hm0, hm1, hmH, hmH⟩
    ⟨hm0, hm1, by dsimp only [applyWorkMove]; omega, by dsimp only [applyWorkMove]; omega⟩
    rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _)
  have hl2 := cmp_iter_seq (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
    (fun j => mkCmpCfg (cmpSt F M₂ ⟨2, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1
      (hs.length - j) (bitsTape hg hs) (hs.length - j) (bitsTape hg hs)) hs.length
    (mkCmp_heads_le hm0 hm1 (by omega) (by omega)) (fun j hj => by
      have hcfg : mkCmpCfg (cmpSt F M₂ ⟨2, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1
          (hs.length - j) (bitsTape hg hs) (hs.length - j) (bitsTape hg hs) =
          mkCmpCfg (cmpSt F M₂ ⟨2, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1
            (hs.length - (j + 1) + 1) (bitsTape hg hs) (hs.length - (j + 1) + 1) (bitsTape hg hs) := by
        rw [show hs.length - j = hs.length - (j + 1) + 1 by omega]
      rw [hcfg]
      have hd : cmpStepCore F M₂ ⟨2, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (bitsTape hg hs (hs.length - (j + 1) + 1))
            (bitsTape hg hs (hs.length - (j + 1) + 1))) =
          (cmpSt F M₂ ⟨2, by decide⟩ q₂ q₁ b, .stay, vec4 (t0 h0, .stay) (t1 h1, .stay)
            (bitsTape hg hs (hs.length - (j + 1) + 1), .left)
            (bitsTape hg hs (hs.length - (j + 1) + 1), .left), none) := by
        dsimp only [cmpStepCore]; simp [bne_iff_ne.mpr (bitsTape_ne_symL hg hs _)]
      exact cmp_one hd (applyMove_stay_eq x inH) ⟨hm0, hm1, by omega, by omega⟩ ⟨hm0, hm1, by omega, by omega⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) (awm_l1 _) (setCell_self _ _) (awm_l1 _) (setCell_self _ _))
  simp only [Nat.sub_zero, Nat.sub_self] at hl2
  have hd23 : cmpStepCore F M₂ ⟨2, by decide⟩ q₂ q₁ b (readInput x inH)
      (vec4 (t0 h0) (t1 h1) (bitsTape hg hs 0) (bitsTape hg hs 0)) =
      (cmpSt F M₂ ⟨3, by decide⟩ q₂ q₁ b, .stay, vec4 (t0 h0, .stay) (t1 h1, .stay)
        (bitsTape hg hs 0, .right) (bitsTape hg hs 0, .right), none) := by
    dsimp only [cmpStepCore, bitsTape]; simp
  have hs23 := cmp_one hd23 (applyMove_stay_eq x inH) ⟨hm0, hm1, Nat.zero_le _, Nat.zero_le _⟩
    ⟨hm0, hm1, by dsimp only [applyWorkMove]; omega, by dsimp only [applyWorkMove]; omega⟩
    rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _)
  have hall := mt_runSteps_seq (mt_runSteps_seq (mt_runSteps_seq hl1 hs12) hl2) hs23
  rw [show hs.length + 1 + hs.length + 1 = 2 * hs.length + 2 by omega] at hall; exact hall

private theorem cmp_dec_C {F : ClockedSpaceTimeTransducer} {M₂ : ClockedSpaceTimeTM}
    {x : List Bool} {maxH : Nat} {q₂ : Fin M₂.numStates} {q₁ : Fin F.numStates} {b : Fin 4}
    {inH h0 h1 h2 : Nat} {t0 t1 t2 : Nat → Fin (cmpAlpha F M₂)} {cs : List Bool}
    (hc : CanonicalBits cs) (hne : cs ≠ []) (hm0 : h0 ≤ maxH) (hm1 : h1 ≤ maxH)
    (hm2 : h2 ≤ maxH) (hmC : cs.length + 1 ≤ maxH) :
    let hg := (cmpAlpha_ge F M₂).1
    ∃ t ≤ 2 * cs.length + 3,
      (∀ s ≤ t, ∀ i, ((composeMT F M₂).runSteps x s (mkCmpCfg (cmpSt F M₂ ⟨3, by decide⟩ q₂ q₁ b).val
        inH h0 t0 h1 t1 h2 t2 1 (bitsTape hg cs))).1.workHeads i ≤ maxH) ∧
      ((composeMT F M₂).runSteps x t (mkCmpCfg (cmpSt F M₂ ⟨3, by decide⟩ q₂ q₁ b).val
        inH h0 t0 h1 t1 h2 t2 1 (bitsTape hg cs))).1 =
        mkCmpCfg (cmpSt F M₂ ⟨7, by decide⟩ q₂ q₁ 0).val inH h0 t0 h1 t1 h2 t2 1 (bitsTape hg (decBits cs)) := by
  intro hg; let r := falsePrefix cs; have hr_lt := falsePrefix_lt cs hc hne
  let flipC : Nat → Nat → Fin (cmpAlpha F M₂) := fun k j => if 1 ≤ j ∧ j ≤ k then cSym1 hg else bitsTape hg cs j
  have hf0 : flipC 0 = bitsTape hg cs := by
    funext j; dsimp only [flipC]; rw [ite_eq_right_iff]; intro h; omega
  have hl1 := cmp_iter_seq (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
    (fun j => mkCmpCfg (cmpSt F M₂ ⟨3, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2 (j + 1) (flipC j)) r
    (mkCmp_heads_le hm0 hm1 hm2 (by omega)) (fun j hj => by
      have hj0 : flipC j (j + 1) = cSym0 hg := by
        dsimp only [flipC]; rw [ite_eq_right_iff.mpr (by intro h; omega)]; exact bitsTape_falsePrefix_lt hg cs j hj
      have hd : cmpStepCore F M₂ ⟨3, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (t2 h2) (flipC j (j + 1))) =
          (cmpSt F M₂ ⟨3, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (t1 h1, .stay) (t2 h2, .stay) (cSym1 hg, .right), none) := by
        dsimp only [cmpStepCore, cmpDecLogic]; simp [hj0]
      have htf : (fun idx => if idx = j + 1 then cSym1 hg else flipC j idx) = flipC (j + 1) := by
        funext idx; dsimp only [flipC]; split_ifs <;> first | rfl | omega
      exact cmp_one hd (applyMove_stay_eq x inH) ⟨hm0, hm1, hm2, by omega⟩ ⟨hm0, hm1, hm2, by omega⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) rfl htf)
  rw [hf0] at hl1
  have hfr1 : flipC r (r + 1) = cSym1 hg := by
    dsimp only [flipC]; rw [ite_eq_right_iff.mpr (by intro h; omega)]; exact bitsTape_falsePrefix_end hg cs hc hne
  have hne01 : cSym1 hg ≠ cSym0 hg := by intro h; cases Fin.val_eq_of_eq h
  have hd34 : cmpStepCore F M₂ ⟨3, by decide⟩ q₂ q₁ b (readInput x inH)
      (vec4 (t0 h0) (t1 h1) (t2 h2) (flipC r (r + 1))) =
      (cmpSt F M₂ ⟨4, by decide⟩ q₂ q₁ b, .stay,
        vec4 (t0 h0, .stay) (t1 h1, .stay) (t2 h2, .stay) (cSym0 hg, .right), none) := by
    dsimp only [cmpStepCore, cmpDecLogic]; simp [hfr1, hne01]
  let tape34 : Nat → Fin (cmpAlpha F M₂) := fun idx => if idx = r + 1 then cSym0 hg else flipC r idx
  have hs34 := cmp_one hd34 (applyMove_stay_eq x inH) ⟨hm0, hm1, hm2, by omega⟩
    ⟨hm0, hm1, hm2, by dsimp only [applyWorkMove]; omega⟩
    rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (rfl : tape34 = tape34)
  have ht34_r2 : tape34 (r + 2) = bitsTape hg cs (r + 2) := by dsimp only [tape34, flipC]; simp
  let finT := bitsTape hg (decBits cs)
  have h_fin : ∃ hMid ≤ cs.length, ∃ tM ≤ 2,
      (∀ s ≤ tM, ∀ i, ((composeMT F M₂).runSteps x s (mkCmpCfg (cmpSt F M₂ ⟨4, by decide⟩ q₂ q₁ b).val
        inH h0 t0 h1 t1 h2 t2 (r + 2) tape34)).1.workHeads i ≤ maxH) ∧
      ((composeMT F M₂).runSteps x tM (mkCmpCfg (cmpSt F M₂ ⟨4, by decide⟩ q₂ q₁ b).val
        inH h0 t0 h1 t1 h2 t2 (r + 2) tape34)).1 =
        mkCmpCfg (cmpSt F M₂ ⟨6, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2 hMid finT := by
    by_cases hB : bitsTape hg cs (r + 2) = cSymB hg
    · have h45 : cmpStepCore F M₂ ⟨4, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (t2 h2) (tape34 (r + 2))) =
          (cmpSt F M₂ ⟨5, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (t1 h1, .stay) (t2 h2, .stay) (tape34 (r + 2), .left), none) := by
        dsimp only [cmpStepCore, cmpDecLogic]; simp [ht34_r2, hB]
      have hs45 := cmp_one h45 (applyMove_stay_eq x inH) ⟨hm0, hm1, hm2, by omega⟩ ⟨hm0, hm1, hm2, by omega⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) (awm_l1 _) (setCell_self _ _)
      have h56 : cmpStepCore F M₂ ⟨5, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (t2 h2) (tape34 (r + 1))) =
          (cmpSt F M₂ ⟨6, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (t1 h1, .stay) (t2 h2, .stay) (cSymB hg, .left), none) := by
        dsimp only [cmpStepCore, cmpDecLogic]; simp
      have ht56 : (fun idx => if idx = r + 1 then cSymB hg else tape34 idx) = finT := by
        dsimp only [finT]; rw [← bitsTape_dec hg cs hc hne]; funext idx; dsimp only [tape34, flipC, r]
        split_ifs <;> first | contradiction | rfl
      have hs56 := cmp_one h56 (applyMove_stay_eq x inH) ⟨hm0, hm1, hm2, by omega⟩ ⟨hm0, hm1, hm2, by omega⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) (awm_l1 _) ht56
      have hs46 := mt_runSteps_seq hs45 hs56; exact ⟨r, by omega, 2, le_rfl, hs46.1, hs46.2⟩
    · have h46 : cmpStepCore F M₂ ⟨4, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (t2 h2) (tape34 (r + 2))) =
          (cmpSt F M₂ ⟨6, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (t1 h1, .stay) (t2 h2, .stay) (tape34 (r + 2), .left), none) := by
        dsimp only [cmpStepCore, cmpDecLogic]; simp [ht34_r2, hB]
      have ht46 : tape34 = finT := by
        dsimp only [finT]; rw [← bitsTape_dec hg cs hc hne]; funext idx; dsimp only [tape34, flipC, r]
        split_ifs <;> first | contradiction | rfl
      have hs46 := cmp_one h46 (applyMove_stay_eq x inH) ⟨hm0, hm1, hm2, by omega⟩ ⟨hm0, hm1, hm2, by omega⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) (awm_l1 _) ((setCell_self _ _).trans ht46)
      exact ⟨r + 1, by omega, 1, by omega, hs46.1, hs46.2⟩
  rcases h_fin with ⟨hMid, hhMid, tM, htM, hspM, heqM⟩
  have hl2 := cmp_iter_seq (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
    (fun j => mkCmpCfg (cmpSt F M₂ ⟨6, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2 (hMid - j) finT) hMid
    (mkCmp_heads_le hm0 hm1 hm2 (by omega)) (fun j hj => by
      have hcfg : mkCmpCfg (cmpSt F M₂ ⟨6, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2 (hMid - j) finT =
          mkCmpCfg (cmpSt F M₂ ⟨6, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2 (hMid - (j + 1) + 1) finT := by
        rw [show hMid - j = hMid - (j + 1) + 1 by omega]
      rw [hcfg]
      have hd : cmpStepCore F M₂ ⟨6, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (t2 h2) (finT (hMid - (j + 1) + 1))) =
          (cmpSt F M₂ ⟨6, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (t1 h1, .stay) (t2 h2, .stay) (finT (hMid - (j + 1) + 1), .left), none) := by
        dsimp only [cmpStepCore, cmpDecLogic, finT]; simp [bne_iff_ne.mpr (bitsTape_ne_symL hg (decBits cs) _)]
      exact cmp_one hd (applyMove_stay_eq x inH) ⟨hm0, hm1, hm2, by omega⟩ ⟨hm0, hm1, hm2, by omega⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) (awm_l1 _) (setCell_self _ _))
  simp only [Nat.sub_zero, Nat.sub_self] at hl2
  have h67 : cmpStepCore F M₂ ⟨6, by decide⟩ q₂ q₁ b (readInput x inH)
      (vec4 (t0 h0) (t1 h1) (t2 h2) (finT 0)) =
      (cmpSt F M₂ ⟨7, by decide⟩ q₂ q₁ 0, .stay,
        vec4 (t0 h0, .stay) (t1 h1, .stay) (t2 h2, .stay) (finT 0, .right), none) := by
    dsimp only [cmpStepCore, cmpDecLogic, finT, bitsTape]; simp
  have hs67 := cmp_one h67 (applyMove_stay_eq x inH) ⟨hm0, hm1, hm2, Nat.zero_le _⟩
    ⟨hm0, hm1, hm2, by dsimp only [applyWorkMove]; omega⟩
    rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _)
  have hall := mt_runSteps_seq (mt_runSteps_seq (mt_runSteps_seq (mt_runSteps_seq hl1 hs34) ⟨hspM, heqM⟩) hl2) hs67
  exact ⟨r + 1 + tM + hMid + 1, by omega, hall.1, hall.2⟩

private theorem cmp_dec_H {F : ClockedSpaceTimeTransducer} {M₂ : ClockedSpaceTimeTM}
    {x : List Bool} {maxH : Nat} {q₂ : Fin M₂.numStates} {q₁ : Fin F.numStates} {b : Fin 4}
    {inH h0 h1 h3 : Nat} {t0 t1 t3 : Nat → Fin (cmpAlpha F M₂)} {hs : List Bool}
    (hc : CanonicalBits hs) (hne : hs ≠ []) (hm0 : h0 ≤ maxH) (hm1 : h1 ≤ maxH)
    (hmH : hs.length + 1 ≤ maxH) (hm3 : h3 ≤ maxH) :
    let hg := (cmpAlpha_ge F M₂).1
    ∃ t ≤ 2 * hs.length + 3,
      (∀ s ≤ t, ∀ i, ((composeMT F M₂).runSteps x s (mkCmpCfg (cmpSt F M₂ ⟨18, by decide⟩ q₂ q₁ b).val
        inH h0 t0 h1 t1 1 (bitsTape hg hs) h3 t3)).1.workHeads i ≤ maxH) ∧
      ((composeMT F M₂).runSteps x t (mkCmpCfg (cmpSt F M₂ ⟨18, by decide⟩ q₂ q₁ b).val
        inH h0 t0 h1 t1 1 (bitsTape hg hs) h3 t3)).1 =
        mkCmpCfg (cmpSt F M₂ ⟨0, by decide⟩ q₂ q₁ 0).val inH h0 t0 h1 t1 1 (bitsTape hg (decBits hs)) h3 t3 := by
  intro hg; let r := falsePrefix hs; have hr_lt := falsePrefix_lt hs hc hne
  let flipH : Nat → Nat → Fin (cmpAlpha F M₂) := fun k j => if 1 ≤ j ∧ j ≤ k then cSym1 hg else bitsTape hg hs j
  have hf0 : flipH 0 = bitsTape hg hs := by
    funext j; dsimp only [flipH]; rw [ite_eq_right_iff]; intro h; omega
  have hl1 := cmp_iter_seq (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
    (fun j => mkCmpCfg (cmpSt F M₂ ⟨18, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 (j + 1) (flipH j) h3 t3) r
    (mkCmp_heads_le hm0 hm1 (by omega) hm3) (fun j hj => by
      have hj0 : flipH j (j + 1) = cSym0 hg := by
        dsimp only [flipH]; rw [ite_eq_right_iff.mpr (by intro h; omega)]; exact bitsTape_falsePrefix_lt hg hs j hj
      have hd : cmpStepCore F M₂ ⟨18, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (flipH j (j + 1)) (t3 h3)) =
          (cmpSt F M₂ ⟨18, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (t1 h1, .stay) (cSym1 hg, .right) (t3 h3, .stay), none) := by
        dsimp only [cmpStepCore, cmpDecLogic]; simp [hj0]
      have htf : (fun idx => if idx = j + 1 then cSym1 hg else flipH j idx) = flipH (j + 1) := by
        funext idx; dsimp only [flipH]; split_ifs <;> first | rfl | omega
      exact cmp_one hd (applyMove_stay_eq x inH) ⟨hm0, hm1, by omega, hm3⟩ ⟨hm0, hm1, by omega, hm3⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) rfl htf rfl (setCell_self _ _))
  rw [hf0] at hl1
  have hfr1 : flipH r (r + 1) = cSym1 hg := by
    dsimp only [flipH]; rw [ite_eq_right_iff.mpr (by intro h; omega)]; exact bitsTape_falsePrefix_end hg hs hc hne
  have hne01 : cSym1 hg ≠ cSym0 hg := by intro h; cases Fin.val_eq_of_eq h
  have hd34 : cmpStepCore F M₂ ⟨18, by decide⟩ q₂ q₁ b (readInput x inH)
      (vec4 (t0 h0) (t1 h1) (flipH r (r + 1)) (t3 h3)) =
      (cmpSt F M₂ ⟨19, by decide⟩ q₂ q₁ b, .stay,
        vec4 (t0 h0, .stay) (t1 h1, .stay) (cSym0 hg, .right) (t3 h3, .stay), none) := by
    dsimp only [cmpStepCore, cmpDecLogic]; simp [hfr1, hne01]
  let tape34 : Nat → Fin (cmpAlpha F M₂) := fun idx => if idx = r + 1 then cSym0 hg else flipH r idx
  have hs34 := cmp_one hd34 (applyMove_stay_eq x inH) ⟨hm0, hm1, by omega, hm3⟩
    ⟨hm0, hm1, by dsimp only [applyWorkMove]; omega, hm3⟩
    rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (rfl : tape34 = tape34) rfl (setCell_self _ _)
  have ht34_r2 : tape34 (r + 2) = bitsTape hg hs (r + 2) := by dsimp only [tape34, flipH]; simp
  let finT := bitsTape hg (decBits hs)
  have h_fin : ∃ hMid ≤ hs.length, ∃ tM ≤ 2,
      (∀ s ≤ tM, ∀ i, ((composeMT F M₂).runSteps x s (mkCmpCfg (cmpSt F M₂ ⟨19, by decide⟩ q₂ q₁ b).val
        inH h0 t0 h1 t1 (r + 2) tape34 h3 t3)).1.workHeads i ≤ maxH) ∧
      ((composeMT F M₂).runSteps x tM (mkCmpCfg (cmpSt F M₂ ⟨19, by decide⟩ q₂ q₁ b).val
        inH h0 t0 h1 t1 (r + 2) tape34 h3 t3)).1 =
        mkCmpCfg (cmpSt F M₂ ⟨21, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 hMid finT h3 t3 := by
    by_cases hB : bitsTape hg hs (r + 2) = cSymB hg
    · have h45 : cmpStepCore F M₂ ⟨19, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (tape34 (r + 2)) (t3 h3)) =
          (cmpSt F M₂ ⟨20, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (t1 h1, .stay) (tape34 (r + 2), .left) (t3 h3, .stay), none) := by
        dsimp only [cmpStepCore, cmpDecLogic]; simp [ht34_r2, hB]
      have hs45 := cmp_one h45 (applyMove_stay_eq x inH) ⟨hm0, hm1, by omega, hm3⟩ ⟨hm0, hm1, by omega, hm3⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) (awm_l1 _) (setCell_self _ _) rfl (setCell_self _ _)
      have h56 : cmpStepCore F M₂ ⟨20, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (tape34 (r + 1)) (t3 h3)) =
          (cmpSt F M₂ ⟨21, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (t1 h1, .stay) (cSymB hg, .left) (t3 h3, .stay), none) := by
        dsimp only [cmpStepCore, cmpDecLogic]; simp
      have ht56 : (fun idx => if idx = r + 1 then cSymB hg else tape34 idx) = finT := by
        dsimp only [finT]; rw [← bitsTape_dec hg hs hc hne]; funext idx; dsimp only [tape34, flipH, r]
        split_ifs <;> first | contradiction | rfl
      have hs56 := cmp_one h56 (applyMove_stay_eq x inH) ⟨hm0, hm1, by omega, hm3⟩ ⟨hm0, hm1, by omega, hm3⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) (awm_l1 _) ht56 rfl (setCell_self _ _)
      have hs46 := mt_runSteps_seq hs45 hs56; exact ⟨r, by omega, 2, le_rfl, hs46.1, hs46.2⟩
    · have h46 : cmpStepCore F M₂ ⟨19, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (tape34 (r + 2)) (t3 h3)) =
          (cmpSt F M₂ ⟨21, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (t1 h1, .stay) (tape34 (r + 2), .left) (t3 h3, .stay), none) := by
        dsimp only [cmpStepCore, cmpDecLogic]; simp [ht34_r2, hB]
      have ht46 : tape34 = finT := by
        dsimp only [finT]; rw [← bitsTape_dec hg hs hc hne]; funext idx; dsimp only [tape34, flipH, r]
        split_ifs <;> first | contradiction | rfl
      have hs46 := cmp_one h46 (applyMove_stay_eq x inH) ⟨hm0, hm1, by omega, hm3⟩ ⟨hm0, hm1, by omega, hm3⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) (awm_l1 _) ((setCell_self _ _).trans ht46) rfl (setCell_self _ _)
      exact ⟨r + 1, by omega, 1, by omega, hs46.1, hs46.2⟩
  rcases h_fin with ⟨hMid, hhMid, tM, htM, hspM, heqM⟩
  have hl2 := cmp_iter_seq (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
    (fun j => mkCmpCfg (cmpSt F M₂ ⟨21, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 (hMid - j) finT h3 t3) hMid
    (mkCmp_heads_le hm0 hm1 (by omega) hm3) (fun j hj => by
      have hcfg : mkCmpCfg (cmpSt F M₂ ⟨21, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 (hMid - j) finT h3 t3 =
          mkCmpCfg (cmpSt F M₂ ⟨21, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 (hMid - (j + 1) + 1) finT h3 t3 := by
        rw [show hMid - j = hMid - (j + 1) + 1 by omega]
      rw [hcfg]
      have hd : cmpStepCore F M₂ ⟨21, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (finT (hMid - (j + 1) + 1)) (t3 h3)) =
          (cmpSt F M₂ ⟨21, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (t1 h1, .stay) (finT (hMid - (j + 1) + 1), .left) (t3 h3, .stay), none) := by
        dsimp only [cmpStepCore, cmpDecLogic, finT]; simp [bne_iff_ne.mpr (bitsTape_ne_symL hg (decBits hs) _)]
      exact cmp_one hd (applyMove_stay_eq x inH) ⟨hm0, hm1, by omega, hm3⟩ ⟨hm0, hm1, by omega, hm3⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) (awm_l1 _) (setCell_self _ _) rfl (setCell_self _ _))
  simp only [Nat.sub_zero, Nat.sub_self] at hl2
  have h67 : cmpStepCore F M₂ ⟨21, by decide⟩ q₂ q₁ b (readInput x inH)
      (vec4 (t0 h0) (t1 h1) (finT 0) (t3 h3)) =
      (cmpSt F M₂ ⟨0, by decide⟩ q₂ q₁ 0, .stay,
        vec4 (t0 h0, .stay) (t1 h1, .stay) (finT 0, .right) (t3 h3, .stay), none) := by
    dsimp only [cmpStepCore, cmpDecLogic, finT, bitsTape]; simp
  have hs67 := cmp_one h67 (applyMove_stay_eq x inH) ⟨hm0, hm1, Nat.zero_le _, hm3⟩
    ⟨hm0, hm1, by dsimp only [applyWorkMove]; omega, hm3⟩
    rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _)
  have hall := mt_runSteps_seq (mt_runSteps_seq (mt_runSteps_seq (mt_runSteps_seq hl1 hs34) ⟨hspM, heqM⟩) hl2) hs67
  exact ⟨r + 1 + tM + hMid + 1, by omega, hall.1, hall.2⟩

private theorem cmp_inc_H {F : ClockedSpaceTimeTransducer} {M₂ : ClockedSpaceTimeTM}
    {x : List Bool} {maxH : Nat} {q₂ : Fin M₂.numStates} {q₁ : Fin F.numStates} {b : Fin 4}
    {inH h0 h1 h3 : Nat} {t0 t1 t3 : Nat → Fin (cmpAlpha F M₂)} {hs : List Bool}
    (hm0 : h0 ≤ maxH) (hm1 : h1 ≤ maxH) (hmH : hs.length + 1 ≤ maxH) (hm3 : h3 ≤ maxH) :
    let hg := (cmpAlpha_ge F M₂).1
    ∃ t ≤ 2 * hs.length + 2,
      (∀ s ≤ t, ∀ i, ((composeMT F M₂).runSteps x s (mkCmpCfg (cmpSt F M₂ ⟨16, by decide⟩ q₂ q₁ b).val
        inH h0 t0 h1 t1 1 (bitsTape hg hs) h3 t3)).1.workHeads i ≤ maxH) ∧
      ((composeMT F M₂).runSteps x t (mkCmpCfg (cmpSt F M₂ ⟨16, by decide⟩ q₂ q₁ b).val
        inH h0 t0 h1 t1 1 (bitsTape hg hs) h3 t3)).1 =
        mkCmpCfg (cmpSt F M₂ ⟨0, by decide⟩ q₂ q₁ 0).val inH h0 t0 h1 t1 1 (bitsTape hg (incBits hs)) h3 t3 := by
  intro hg; let r := truePrefix hs; have hr_le : r ≤ hs.length := truePrefix_le hs
  let flipH : Nat → Nat → Fin (cmpAlpha F M₂) := fun k j => if 1 ≤ j ∧ j ≤ k then cSym0 hg else bitsTape hg hs j
  have hf0 : flipH 0 = bitsTape hg hs := by
    funext j; dsimp only [flipH]; rw [ite_eq_right_iff]; intro h; omega
  have hl1 := cmp_iter_seq (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
    (fun j => mkCmpCfg (cmpSt F M₂ ⟨16, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 (j + 1) (flipH j) h3 t3) r
    (mkCmp_heads_le hm0 hm1 (by omega) hm3) (fun j hj => by
      have hj1 : flipH j (j + 1) = cSym1 hg := by
        dsimp only [flipH]; rw [ite_eq_right_iff.mpr (by intro h; omega)]; exact bitsTape_truePrefix_lt hg hs j hj
      have hd : cmpStepCore F M₂ ⟨16, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (flipH j (j + 1)) (t3 h3)) =
          (cmpSt F M₂ ⟨16, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (t1 h1, .stay) (cSym0 hg, .right) (t3 h3, .stay), none) := by
        dsimp only [cmpStepCore]; simp [hj1]
      have htf : (fun idx => if idx = j + 1 then cSym0 hg else flipH j idx) = flipH (j + 1) := by
        funext idx; dsimp only [flipH]; split_ifs <;> first | rfl | omega
      exact cmp_one hd (applyMove_stay_eq x inH) ⟨hm0, hm1, by omega, hm3⟩ ⟨hm0, hm1, by omega, hm3⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) rfl htf rfl (setCell_self _ _))
  rw [hf0] at hl1
  have hfr_ne : flipH r (r + 1) ≠ cSym1 hg := by
    dsimp only [flipH]; rw [ite_eq_right_iff.mpr (by intro h; omega)]; exact bitsTape_truePrefix_end hg hs
  have hd17 : cmpStepCore F M₂ ⟨16, by decide⟩ q₂ q₁ b (readInput x inH)
      (vec4 (t0 h0) (t1 h1) (flipH r (r + 1)) (t3 h3)) =
      (cmpSt F M₂ ⟨17, by decide⟩ q₂ q₁ b, .stay,
        vec4 (t0 h0, .stay) (t1 h1, .stay) (cSym1 hg, .left) (t3 h3, .stay), none) := by
    dsimp only [cmpStepCore]; simp [hfr_ne]
  have ht_inc : (fun idx => if idx = r + 1 then cSym1 hg else flipH r idx) = bitsTape hg (incBits hs) := by
    rw [← bitsTape_inc hg hs]
  have hs17 := cmp_one hd17 (applyMove_stay_eq x inH) ⟨hm0, hm1, by omega, hm3⟩ ⟨hm0, hm1, by omega, hm3⟩
    rfl (setCell_self _ _) rfl (setCell_self _ _) (awm_l1 _) ht_inc rfl (setCell_self _ _)
  have hl2 := cmp_iter_seq (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
    (fun j => mkCmpCfg (cmpSt F M₂ ⟨17, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1
      (r - j) (bitsTape hg (incBits hs)) h3 t3) r
    (mkCmp_heads_le hm0 hm1 (by omega) hm3) (fun j hj => by
      have hcfg : mkCmpCfg (cmpSt F M₂ ⟨17, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1
            (r - j) (bitsTape hg (incBits hs)) h3 t3 =
          mkCmpCfg (cmpSt F M₂ ⟨17, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1
            (r - (j + 1) + 1) (bitsTape hg (incBits hs)) h3 t3 := by
        rw [show r - j = r - (j + 1) + 1 by omega]
      rw [hcfg]
      have hd : cmpStepCore F M₂ ⟨17, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (bitsTape hg (incBits hs) (r - (j + 1) + 1)) (t3 h3)) =
          (cmpSt F M₂ ⟨17, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (t1 h1, .stay)
              (bitsTape hg (incBits hs) (r - (j + 1) + 1), .left) (t3 h3, .stay), none) := by
        dsimp only [cmpStepCore]; simp [bne_iff_ne.mpr (bitsTape_ne_symL hg (incBits hs) _)]
      exact cmp_one hd (applyMove_stay_eq x inH) ⟨hm0, hm1, by omega, hm3⟩ ⟨hm0, hm1, by omega, hm3⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) (awm_l1 _) (setCell_self _ _) rfl (setCell_self _ _))
  simp only [Nat.sub_zero, Nat.sub_self] at hl2
  have hd0 : cmpStepCore F M₂ ⟨17, by decide⟩ q₂ q₁ b (readInput x inH)
      (vec4 (t0 h0) (t1 h1) (bitsTape hg (incBits hs) 0) (t3 h3)) =
      (cmpSt F M₂ ⟨0, by decide⟩ q₂ q₁ 0, .stay,
        vec4 (t0 h0, .stay) (t1 h1, .stay) (bitsTape hg (incBits hs) 0, .right) (t3 h3, .stay), none) := by
    dsimp only [cmpStepCore, bitsTape]; simp
  have hs0 := cmp_one hd0 (applyMove_stay_eq x inH) ⟨hm0, hm1, Nat.zero_le _, hm3⟩
    ⟨hm0, hm1, by dsimp only [applyWorkMove]; omega, hm3⟩
    rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _)
  have hall := mt_runSteps_seq (mt_runSteps_seq (mt_runSteps_seq hl1 hs17) hl2) hs0
  exact ⟨r + 1 + r + 1, by omega, hall.1, hall.2⟩

private theorem cmp_clear_W1 {F : ClockedSpaceTimeTransducer} {M₂ : ClockedSpaceTimeTM}
    {x : List Bool} {maxH : Nat} {q₂ : Fin M₂.numStates} {q₁ : Fin F.numStates} {b : Fin 4}
    {inH h0 h1 m h2 h3 : Nat} {t0 t2 t3 : Nat → Fin (cmpAlpha F M₂)} {t1 : Nat → Fin F.numWorkSym}
    (hm0 : h0 ≤ maxH) (hh1 : h1 ≤ m) (hm1 : m + 1 ≤ maxH) (hm2 : h2 ≤ maxH) (hm3 : h3 ≤ maxH) :
    ∃ t ≤ 2 * maxH,
      (∀ s ≤ t, ∀ i, ((composeMT F M₂).runSteps x s (mkCmpCfg (cmpSt F M₂ ⟨9, by decide⟩ q₂ q₁ b).val
        inH h0 t0 (h1 + 1) (w1Tape F M₂ m t1) h2 t2 h3 t3)).1.workHeads i ≤ maxH) ∧
      ((composeMT F M₂).runSteps x t (mkCmpCfg (cmpSt F M₂ ⟨9, by decide⟩ q₂ q₁ b).val
        inH h0 t0 (h1 + 1) (w1Tape F M₂ m t1) h2 t2 h3 t3)).1 =
        mkCmpCfg (cmpSt F M₂ ⟨11, by decide⟩ q₂ q₁ b).val
          inH h0 t0 1 (w1Tape F M₂ 0 (fun _ => F.blankSym)) h2 t2 h3 t3 := by
  let hg := (cmpAlpha_ge F M₂).1
  have hl1 := cmp_iter_seq (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
    (fun j => mkCmpCfg (cmpSt F M₂ ⟨9, by decide⟩ q₂ q₁ b).val inH h0 t0 (h1 + j + 1) (w1Tape F M₂ m t1) h2 t2 h3 t3)
    (m - h1) (mkCmp_heads_le hm0 (by omega) hm2 hm3) (fun j hj => by
      have hne := w1Tape_ne_symB_lt F M₂ (show h1 + j < m by omega) t1
      have hd : cmpStepCore F M₂ ⟨9, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (w1Tape F M₂ m t1 (h1 + j + 1)) (t2 h2) (t3 h3)) =
          (cmpSt F M₂ ⟨9, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (w1Tape F M₂ m t1 (h1 + j + 1), .right) (t2 h2, .stay) (t3 h3, .stay), none) := by
        dsimp only [cmpStepCore, cmpClrLogic]; simp [bne_iff_ne.mpr hne]
      exact cmp_one hd (applyMove_stay_eq x inH) ⟨hm0, by omega, hm2, hm3⟩ ⟨hm0, by omega, hm2, hm3⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _))
  rw [show h1 + (m - h1) + 1 = m + 1 by omega] at hl1
  have hd910 : cmpStepCore F M₂ ⟨9, by decide⟩ q₂ q₁ b (readInput x inH)
      (vec4 (t0 h0) (w1Tape F M₂ m t1 (m + 1)) (t2 h2) (t3 h3)) =
      (cmpSt F M₂ ⟨10, by decide⟩ q₂ q₁ b, .stay,
        vec4 (t0 h0, .stay) (w1Tape F M₂ m t1 (m + 1), .left) (t2 h2, .stay) (t3 h3, .stay), none) := by
    dsimp only [cmpStepCore, cmpClrLogic, w1Tape]; simp
  have hs910 := cmp_one hd910 (applyMove_stay_eq x inH) ⟨hm0, hm1, hm2, hm3⟩ ⟨hm0, by omega, hm2, hm3⟩
    rfl (setCell_self _ _) (awm_l1 _) (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _)
  let clrT : Nat → Nat → Fin (cmpAlpha F M₂) := fun k j => if j ≤ k then w1Tape F M₂ m t1 j else cSymB hg
  have hcl0 : clrT m = w1Tape F M₂ m t1 := by
    funext j; cases j with | zero => simp [clrT, w1Tape] | succ i =>
      dsimp only [clrT, w1Tape]; by_cases hi : i + 1 ≤ m <;> [simp [hi]; simp [hi, show ¬ (i < m) by omega]]
  have hclN : clrT 0 = w1Tape F M₂ 0 (fun _ => F.blankSym) := by
    funext j; cases j with | zero => simp [clrT, w1Tape] | succ i => simp [clrT, w1Tape]
  have hl2 := cmp_iter_seq (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
    (fun j => mkCmpCfg (cmpSt F M₂ ⟨10, by decide⟩ q₂ q₁ b).val inH h0 t0 (m - j) (clrT (m - j)) h2 t2 h3 t3)
    m (mkCmp_heads_le hm0 (by omega) hm2 hm3) (fun j hj => by
      have hcfg : mkCmpCfg (cmpSt F M₂ ⟨10, by decide⟩ q₂ q₁ b).val inH h0 t0 (m - j) (clrT (m - j)) h2 t2 h3 t3 =
          mkCmpCfg (cmpSt F M₂ ⟨10, by decide⟩ q₂ q₁ b).val inH h0 t0 (m - (j + 1) + 1) (clrT (m - j)) h2 t2 h3 t3 := by
        rw [show m - j = m - (j + 1) + 1 by omega]
      rw [hcfg]
      have hneL : clrT (m - j) (m - (j + 1) + 1) ≠ cSymL hg := by
        dsimp only [clrT]; simp only [show m - (j + 1) + 1 ≤ m - j by omega, ↓reduceIte]
        exact w1Tape_ne_symL F M₂ m t1 _
      have hd : cmpStepCore F M₂ ⟨10, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (clrT (m - j) (m - (j + 1) + 1)) (t2 h2) (t3 h3)) =
          (cmpSt F M₂ ⟨10, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (cSymB hg, .left) (t2 h2, .stay) (t3 h3, .stay), none) := by
        dsimp only [cmpStepCore, cmpClrLogic]; simp [bne_iff_ne.mpr hneL]
      have htc : (fun idx => if idx = m - (j + 1) + 1 then cSymB hg else clrT (m - j) idx) = clrT (m - (j + 1)) := by
        funext idx; dsimp only [clrT]; by_cases hidx : idx = m - (j + 1) + 1
        · subst hidx; simp [show ¬ (m - (j + 1) + 1 ≤ m - (j + 1)) by omega]
        · by_cases hle : idx ≤ m - (j + 1) <;>
            simp [hidx, hle, show idx ≤ m - j ↔ idx ≤ m - (j + 1) by omega]
      exact cmp_one hd (applyMove_stay_eq x inH) ⟨hm0, by omega, hm2, hm3⟩ ⟨hm0, by omega, hm2, hm3⟩
        rfl (setCell_self _ _) (awm_l1 _) htc rfl (setCell_self _ _) rfl (setCell_self _ _))
  simp only [Nat.sub_zero, Nat.sub_self] at hl2; rw [hcl0, hclN] at hl2
  have hd11 : cmpStepCore F M₂ ⟨10, by decide⟩ q₂ q₁ b (readInput x inH)
      (vec4 (t0 h0) (w1Tape F M₂ 0 (fun _ => F.blankSym) 0) (t2 h2) (t3 h3)) =
      (cmpSt F M₂ ⟨11, by decide⟩ q₂ q₁ b, .stay,
        vec4 (t0 h0, .stay) (w1Tape F M₂ 0 (fun _ => F.blankSym) 0, .right) (t2 h2, .stay) (t3 h3, .stay), none) := by
    dsimp only [cmpStepCore, cmpClrLogic, w1Tape]; simp
  have hs11 := cmp_one hd11 (applyMove_stay_eq x inH) ⟨hm0, Nat.zero_le _, hm2, hm3⟩
    ⟨hm0, by dsimp only [applyWorkMove]; omega, hm2, hm3⟩
    rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _)
  have hall := mt_runSteps_seq (mt_runSteps_seq (mt_runSteps_seq hl1 hs910) hl2) hs11
  exact ⟨(m - h1) + 1 + m + 1, by omega, hall.1, hall.2⟩

private theorem bitsTape_ne_symB_lt {g : Nat} (hg : 4 ≤ g) {bs : List Bool} {j : Nat} (hj : j < bs.length) :
    bitsTape hg bs (j + 1) ≠ cSymB hg := by
  dsimp only [bitsTape]; rw [List.getElem?_eq_getElem hj]
  cases bs[j] <;> intro h <;> cases Fin.val_eq_of_eq h

private theorem cmp_clear_C {F : ClockedSpaceTimeTransducer} {M₂ : ClockedSpaceTimeTM}
    {x : List Bool} {maxH : Nat} {q₂ : Fin M₂.numStates} {q₁ : Fin F.numStates} {b : Fin 4}
    {inH h0 h1 h2 : Nat} {t0 t1 t2 : Nat → Fin (cmpAlpha F M₂)} {cs : List Bool}
    (hm0 : h0 ≤ maxH) (hm1 : h1 ≤ maxH) (hm2 : h2 ≤ maxH) (hmC : cs.length + 1 ≤ maxH) :
    let hg := (cmpAlpha_ge F M₂).1
    ∃ t ≤ 2 * maxH,
      (∀ s ≤ t, ∀ i, ((composeMT F M₂).runSteps x s (mkCmpCfg (cmpSt F M₂ ⟨11, by decide⟩ q₂ q₁ b).val
        inH h0 t0 h1 t1 h2 t2 1 (bitsTape hg cs))).1.workHeads i ≤ maxH) ∧
      ((composeMT F M₂).runSteps x t (mkCmpCfg (cmpSt F M₂ ⟨11, by decide⟩ q₂ q₁ b).val
        inH h0 t0 h1 t1 h2 t2 1 (bitsTape hg cs))).1 =
        mkCmpCfg (cmpSt F M₂ ⟨13, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2 1 (bitsTape hg []) := by
  intro hg
  have hl1 := cmp_iter_seq (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
    (fun j => mkCmpCfg (cmpSt F M₂ ⟨11, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2 (j + 1) (bitsTape hg cs))
    cs.length (mkCmp_heads_le hm0 hm1 hm2 (by omega)) (fun j hj => by
      have hne := bitsTape_ne_symB_lt hg hj
      have hd : cmpStepCore F M₂ ⟨11, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (t2 h2) (bitsTape hg cs (j + 1))) =
          (cmpSt F M₂ ⟨11, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (t1 h1, .stay) (t2 h2, .stay) (bitsTape hg cs (j + 1), .right), none) := by
        dsimp only [cmpStepCore, cmpClrLogic]; simp [bne_iff_ne.mpr hne]
      exact cmp_one hd (applyMove_stay_eq x inH) ⟨hm0, hm1, hm2, by omega⟩ ⟨hm0, hm1, hm2, by omega⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _))
  have hd1112 : cmpStepCore F M₂ ⟨11, by decide⟩ q₂ q₁ b (readInput x inH)
      (vec4 (t0 h0) (t1 h1) (t2 h2) (bitsTape hg cs (cs.length + 1))) =
      (cmpSt F M₂ ⟨12, by decide⟩ q₂ q₁ b, .stay,
        vec4 (t0 h0, .stay) (t1 h1, .stay) (t2 h2, .stay) (bitsTape hg cs (cs.length + 1), .left), none) := by
    dsimp only [cmpStepCore, cmpClrLogic, bitsTape]; simp
  have hs1112 := cmp_one hd1112 (applyMove_stay_eq x inH) ⟨hm0, hm1, hm2, hmC⟩ ⟨hm0, hm1, hm2, by omega⟩
    rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) (awm_l1 _) (setCell_self _ _)
  let clrC : Nat → Nat → Fin (cmpAlpha F M₂) := fun k j => if j ≤ k then bitsTape hg cs j else bitsTape hg [] j
  have hcl0 : clrC cs.length = bitsTape hg cs := by
    funext j; cases j with | zero => simp [clrC, bitsTape] | succ i =>
      dsimp only [clrC, bitsTape]; by_cases hi : i + 1 ≤ cs.length <;>
        [simp [hi]; simp [hi, List.getElem?_eq_none (by omega : cs.length ≤ i)]]
  have hclN : clrC 0 = bitsTape hg [] := by funext j; cases j <;> simp [clrC, bitsTape]
  have hl2 := cmp_iter_seq (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
    (fun j => mkCmpCfg (cmpSt F M₂ ⟨12, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2
      (cs.length - j) (clrC (cs.length - j)))
    cs.length (mkCmp_heads_le hm0 hm1 hm2 (by omega)) (fun j hj => by
      have hcfg : mkCmpCfg (cmpSt F M₂ ⟨12, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2
            (cs.length - j) (clrC (cs.length - j)) =
          mkCmpCfg (cmpSt F M₂ ⟨12, by decide⟩ q₂ q₁ b).val inH h0 t0 h1 t1 h2 t2
            (cs.length - (j + 1) + 1) (clrC (cs.length - j)) := by
        rw [show cs.length - j = cs.length - (j + 1) + 1 by omega]
      rw [hcfg]
      have hneL : clrC (cs.length - j) (cs.length - (j + 1) + 1) ≠ cSymL hg := by
        dsimp only [clrC]; simp only [show cs.length - (j + 1) + 1 ≤ cs.length - j by omega, ↓reduceIte]
        exact bitsTape_ne_symL hg cs _
      have hd : cmpStepCore F M₂ ⟨12, by decide⟩ q₂ q₁ b (readInput x inH)
          (vec4 (t0 h0) (t1 h1) (t2 h2) (clrC (cs.length - j) (cs.length - (j + 1) + 1))) =
          (cmpSt F M₂ ⟨12, by decide⟩ q₂ q₁ b, .stay,
            vec4 (t0 h0, .stay) (t1 h1, .stay) (t2 h2, .stay) (cSymB hg, .left), none) := by
        dsimp only [cmpStepCore, cmpClrLogic]; simp [bne_iff_ne.mpr hneL]
      have htc : (fun idx => if idx = cs.length - (j + 1) + 1 then cSymB hg else clrC (cs.length - j) idx) =
          clrC (cs.length - (j + 1)) := by
        funext idx; dsimp only [clrC]; by_cases hidx : idx = cs.length - (j + 1) + 1
        · subst hidx; simp [show ¬ (cs.length - (j + 1) + 1 ≤ cs.length - (j + 1)) by omega, bitsTape]
        · by_cases hle : idx ≤ cs.length - (j + 1) <;>
            simp [hidx, hle, show idx ≤ cs.length - j ↔ idx ≤ cs.length - (j + 1) by omega]
      exact cmp_one hd (applyMove_stay_eq x inH) ⟨hm0, hm1, hm2, by omega⟩ ⟨hm0, hm1, hm2, by omega⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) (awm_l1 _) htc)
  simp only [Nat.sub_zero, Nat.sub_self] at hl2; rw [hcl0, hclN] at hl2
  have hd13 : cmpStepCore F M₂ ⟨12, by decide⟩ q₂ q₁ b (readInput x inH)
      (vec4 (t0 h0) (t1 h1) (t2 h2) (bitsTape hg [] 0)) =
      (cmpSt F M₂ ⟨13, by decide⟩ q₂ q₁ b, .stay,
        vec4 (t0 h0, .stay) (t1 h1, .stay) (t2 h2, .stay) (bitsTape hg [] 0, .right), none) := by
    dsimp only [cmpStepCore, cmpClrLogic, bitsTape]; simp
  have hs13 := cmp_one hd13 (applyMove_stay_eq x inH) ⟨hm0, hm1, hm2, Nat.zero_le _⟩
    ⟨hm0, hm1, hm2, by dsimp only [applyWorkMove]; omega⟩
    rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _)
  have hall := mt_runSteps_seq (mt_runSteps_seq (mt_runSteps_seq hl1 hs1112) hl2) hs13
  exact ⟨cs.length + 1 + cs.length + 1, by omega, hall.1, hall.2⟩

private theorem cmp_reset_in {F : ClockedSpaceTimeTransducer} {M₂ : ClockedSpaceTimeTM}
    {x : List Bool} {maxH : Nat} {q₂ : Fin M₂.numStates} {q₁ : Fin F.numStates} {b : Fin 4}
    {inH h0 h1 h2 h3 : Nat} {t0 t1 t2 t3 : Nat → Fin (cmpAlpha F M₂)}
    (hin : inH ≤ x.length + 1) (hm0 : h0 ≤ maxH) (hm1 : h1 ≤ maxH) (hm2 : h2 ≤ maxH) (hm3 : h3 ≤ maxH) :
    (∀ s ≤ inH + 1, ∀ i, ((composeMT F M₂).runSteps x s (mkCmpCfg (cmpSt F M₂ ⟨13, by decide⟩ q₂ q₁ b).val
      inH h0 t0 h1 t1 h2 t2 h3 t3)).1.workHeads i ≤ maxH) ∧
    ((composeMT F M₂).runSteps x (inH + 1) (mkCmpCfg (cmpSt F M₂ ⟨13, by decide⟩ q₂ q₁ b).val
      inH h0 t0 h1 t1 h2 t2 h3 t3)).1 =
      mkCmpCfg (cmpSt F M₂ ⟨14, by decide⟩ q₂ q₁ b).val 0 h0 t0 h1 t1 h2 t2 h3 t3 := by
  have hl1 := cmp_iter_seq (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
    (fun j => mkCmpCfg (cmpSt F M₂ ⟨13, by decide⟩ q₂ q₁ b).val (inH - j) h0 t0 h1 t1 h2 t2 h3 t3)
    inH (mkCmp_heads_le hm0 hm1 hm2 hm3) (fun j hj => by
      rw [show inH - j = inH - (j + 1) + 1 by omega]
      have hne_in : readInput x (inH - (j + 1) + 1) ≠ .leftEnd := readInput_left_ne (by omega)
      have hm_in : inH - (j + 1) + 1 ≤ x.length + 1 := by omega
      have hd : cmpStepCore F M₂ ⟨13, by decide⟩ q₂ q₁ b (readInput x (inH - (j + 1) + 1))
          (vec4 (t0 h0) (t1 h1) (t2 h2) (t3 h3)) =
          (cmpSt F M₂ ⟨13, by decide⟩ q₂ q₁ b, .left, cmpStayAll (vec4 (t0 h0) (t1 h1) (t2 h2) (t3 h3)), none) := by
        dsimp only [cmpStepCore]; simp [hne_in]
      exact cmp_one hd ((applyMove_left_pos (by omega) hm_in).trans (Nat.add_sub_cancel _ 1))
        ⟨hm0, hm1, hm2, hm3⟩ ⟨hm0, hm1, hm2, hm3⟩
        rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _))
  simp only [Nat.sub_zero, Nat.sub_self] at hl1
  have hd14 : cmpStepCore F M₂ ⟨13, by decide⟩ q₂ q₁ b (readInput x 0)
      (vec4 (t0 h0) (t1 h1) (t2 h2) (t3 h3)) =
      (cmpSt F M₂ ⟨14, by decide⟩ q₂ q₁ b, .stay, cmpStayAll (vec4 (t0 h0) (t1 h1) (t2 h2) (t3 h3)), none) := by
    dsimp only [cmpStepCore, readInput]; simp
  have hs14 := cmp_one hd14 (applyMove_stay_eq x 0) ⟨hm0, hm1, hm2, hm3⟩ ⟨hm0, hm1, hm2, hm3⟩
    rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _) rfl (setCell_self _ _)
  exact mt_runSteps_seq hl1 hs14

private theorem cmp_w1_bounce_head {h₁ : Nat} (mv : HeadMove) :
    applyWorkMove (applyWorkMove (h₁ + 1) mv)
      (if applyWorkMove (h₁ + 1) mv = 0 then HeadMove.right else .stay) = applyWorkMove h₁ mv + 1 := by
  cases mv <;> [cases h₁ <;> rfl; rfl; rfl]

private theorem cmp_runF {F : ClockedSpaceTimeTransducer} {M₂ : ClockedSpaceTimeTM}
    {x : List Bool} {maxH S₁ : Nat} {q₂ : Fin M₂.numStates}
    {t₂ : Nat → Fin M₂.numWorkSym} {h₂w : Nat} {hs : List Bool}
    (hS₁ : S₁ + 2 ≤ maxH) (hm2 : h₂w ≤ maxH) (hmH : hs.length + 1 ≤ maxH) :
    ∀ (t m : Nat) (cfg₁ : STCfg F.numStates F.numWorkSym) (cs : List Bool),
      (∀ s ≤ t, (F.runSteps x s cfg₁).1.workHead ≤ S₁) →
      (F.runSteps x t cfg₁).1.state = F.haltState →
      cfg₁.inHead ≤ x.length + 1 → cfg₁.workHead ≤ m → m + 1 ≤ maxH →
      (∀ j, m ≤ j → cfg₁.workTape j = F.blankSym) →
      CanonicalBits cs → cs.length + 1 ≤ maxH →
      let hg := (cmpAlpha_ge F M₂).1
      ∃ T_F ≤ (t + 1) * (2 * maxH + 4) + 1,
      ∃ (q₁' : Fin F.numStates) (h₁' m' inH' : Nat) (t₁' : Nat → Fin F.numWorkSym) (cs' : List Bool),
        inH' ≤ x.length + 1 ∧ h₁' ≤ m' ∧ m' + 1 ≤ maxH ∧ CanonicalBits cs' ∧ cs'.length + 1 ≤ maxH ∧
        (∀ s ≤ T_F, ∀ i, ((composeMT F M₂).runSteps x s
          (mkCmpCfg (cmpSt F M₂ ⟨7, by decide⟩ q₂ cfg₁.state 0).val
            cfg₁.inHead h₂w (w2Tape F M₂ t₂) (cfg₁.workHead + 1) (w1Tape F M₂ m cfg₁.workTape)
            1 (bitsTape hg hs) 1 (bitsTape hg cs))).1.workHeads i ≤ maxH) ∧
        ((composeMT F M₂).runSteps x T_F
          (mkCmpCfg (cmpSt F M₂ ⟨7, by decide⟩ q₂ cfg₁.state 0).val
            cfg₁.inHead h₂w (w2Tape F M₂ t₂) (cfg₁.workHead + 1) (w1Tape F M₂ m cfg₁.workTape)
            1 (bitsTape hg hs) 1 (bitsTape hg cs))).1 =
          mkCmpCfg (cmpSt F M₂ ⟨9, by decide⟩ q₂ q₁'
              (cmpEncTapeSym (match (F.runSteps x t cfg₁).2[bitsVal cs]? with
                | none => .rightEnd | some bit => .bit bit))).val
            inH' h₂w (w2Tape F M₂ t₂) (h₁' + 1) (w1Tape F M₂ m' t₁')
            1 (bitsTape hg hs) 1 (bitsTape hg cs')
  | 0, m, cfg₁, cs, _, hhalt, hin, hh₁, hm₁, _, hc, hmC => by
      intro hg; have hq₁ : cfg₁.state = F.haltState := hhalt
      have hd : cmpStepCore F M₂ ⟨7, by decide⟩ q₂ cfg₁.state 0 (readInput x cfg₁.inHead)
          (vec4 (w2Tape F M₂ t₂ h₂w) (w1Tape F M₂ m cfg₁.workTape (cfg₁.workHead + 1))
            (bitsTape hg hs 1) (bitsTape hg cs 1)) =
          (cmpSt F M₂ ⟨9, by decide⟩ q₂ cfg₁.state (cmpEncTapeSym .rightEnd), .stay,
            cmpStayAll (vec4 (w2Tape F M₂ t₂ h₂w) (w1Tape F M₂ m cfg₁.workTape (cfg₁.workHead + 1))
              (bitsTape hg hs 1) (bitsTape hg cs 1)), none) := by
        dsimp only [cmpStepCore]; simp [hq₁]
      have hs1 := cmp_one hd (applyMove_stay_eq x cfg₁.inHead)
        ⟨hm2, by omega, by omega, by omega⟩ ⟨hm2, by omega, by omega, by omega⟩
        (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
        (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
      refine ⟨1, by omega, cfg₁.state, cfg₁.workHead, m, cfg₁.inHead, cfg₁.workTape, cs,
        hin, hh₁, hm₁, hc, hmC, hs1.1, ?_⟩
      simp only [ClockedSpaceTimeTransducer.runSteps]; exact hs1.2
  | t + 1, m, cfg₁, cs, hsp, hhalt, hin, hh₁, hm₁, hbl, hc, hmC => by
      intro hg
      by_cases hq₁ : cfg₁.state = F.haltState
      · have hd : cmpStepCore F M₂ ⟨7, by decide⟩ q₂ cfg₁.state 0 (readInput x cfg₁.inHead)
            (vec4 (w2Tape F M₂ t₂ h₂w) (w1Tape F M₂ m cfg₁.workTape (cfg₁.workHead + 1))
              (bitsTape hg hs 1) (bitsTape hg cs 1)) =
            (cmpSt F M₂ ⟨9, by decide⟩ q₂ cfg₁.state (cmpEncTapeSym .rightEnd), .stay,
              cmpStayAll (vec4 (w2Tape F M₂ t₂ h₂w) (w1Tape F M₂ m cfg₁.workTape (cfg₁.workHead + 1))
                (bitsTape hg hs 1) (bitsTape hg cs 1)), none) := by
          dsimp only [cmpStepCore]; simp [hq₁]
        have hs1 := cmp_one hd (applyMove_stay_eq x cfg₁.inHead)
          ⟨hm2, by omega, by omega, by omega⟩ ⟨hm2, by omega, by omega, by omega⟩
          (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
          (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
        refine ⟨1, by omega, cfg₁.state, cfg₁.workHead, m, cfg₁.inHead, cfg₁.workTape, cs,
          hin, hh₁, hm₁, hc, hmC, hs1.1, ?_⟩
        rw [st_trans_runSteps_halted hq₁ (t + 1)]; exact hs1.2
      · let res := F.delta cfg₁.state (readInput x cfg₁.inHead) (cfg₁.workTape cfg₁.workHead)
        let m' := max m (cfg₁.workHead + 1)
        let t₁' : Nat → Fin F.numWorkSym := fun j => if j = cfg₁.workHead then res.2.2.1 else cfg₁.workTape j
        let cfg₁' : STCfg F.numStates F.numWorkSym :=
          { state := res.1, inHead := applyMove x.length cfg₁.inHead res.2.1,
            workHead := applyWorkMove cfg₁.workHead res.2.2.2.1, workTape := t₁' }
        have hstep_eq : F.stepCfg x cfg₁ = (cfg₁', res.2.2.2.2) := by
          dsimp only [ClockedSpaceTimeTransducer.stepCfg]; simp only [hq₁, ↓reduceIte]; rfl
        have hS0 : cfg₁.workHead ≤ S₁ := hsp 0 (Nat.zero_le _)
        have hS1 : cfg₁'.workHead ≤ S₁ := by
          have := hsp 1 (by omega); dsimp only [ClockedSpaceTimeTransducer.runSteps] at this
          rw [hstep_eq] at this; dsimp only at this
          cases hob_s : res.2.2.2.2 <;> simp [hob_s] at this <;> exact this
        have hm' : m' + 1 ≤ maxH := by dsimp only [m']; omega
        have hh₁' : cfg₁'.workHead ≤ m' := by
          dsimp only [cfg₁', m']; cases res.2.2.2.1 <;> dsimp only [applyWorkMove] <;> omega
        have hin' : cfg₁'.inHead ≤ x.length + 1 := applyMove_le hin _
        have hbl' : ∀ j, m' ≤ j → cfg₁'.workTape j = F.blankSym := fun j hj => by
          dsimp only [cfg₁', t₁', m'] at hj ⊢; simp [show j ≠ cfg₁.workHead by omega, hbl j (by omega)]
        have hsp' : ∀ s ≤ t, (F.runSteps x s cfg₁').1.workHead ≤ S₁ := fun s hs' => by
          have := hsp (s + 1) (Nat.succ_le_succ hs')
          dsimp only [ClockedSpaceTimeTransducer.runSteps] at this
          rw [hstep_eq] at this; dsimp only at this
          cases hob_s : res.2.2.2.2 <;> simp [hob_s] at this <;> exact this
        have hhalt' : (F.runSteps x t cfg₁').1.state = F.haltState := by
          dsimp only [ClockedSpaceTimeTransducer.runSteps] at hhalt
          rw [hstep_eq] at hhalt; dsimp only at hhalt
          cases hob_s : res.2.2.2.2 <;> simp [hob_s] at hhalt <;> exact hhalt
        have hdecW : decSym _ F.blankSym (w1Tape F M₂ m cfg₁.workTape (cfg₁.workHead + 1)) =
            cfg₁.workTape cfg₁.workHead := decW1_w1Tape F M₂ m cfg₁.workTape hbl cfg₁.workHead
        have hw1t : (fun j => if j = cfg₁.workHead + 1 then encSym _ (cmpAlpha_ge F M₂).2.1 res.2.2.1 else
            w1Tape F M₂ m cfg₁.workTape j) = w1Tape F M₂ m' t₁' :=
          w1Tape_set F M₂ m cfg₁.workTape cfg₁.workHead hh₁ res.2.2.1
        have hd78 : cmpStepCore F M₂ ⟨7, by decide⟩ q₂ cfg₁.state 0 (readInput x cfg₁.inHead)
            (vec4 (w2Tape F M₂ t₂ h₂w) (w1Tape F M₂ m cfg₁.workTape (cfg₁.workHead + 1))
              (bitsTape hg hs 1) (bitsTape hg cs 1)) =
            (cmpSt F M₂ ⟨8, by decide⟩ q₂ res.1 (cmpEncOptBool res.2.2.2.2), res.2.1,
              vec4 (w2Tape F M₂ t₂ h₂w, .stay) (encSym _ (cmpAlpha_ge F M₂).2.1 res.2.2.1, res.2.2.2.1)
                (bitsTape hg hs 1, .stay) (bitsTape hg cs 1, .stay), none) := by
          dsimp only [cmpStepCore]; simp only [beq_iff_eq, hq₁, ↓reduceIte, vec4_1, hdecW]; rfl
        let w1H8 := applyWorkMove (cfg₁.workHead + 1) res.2.2.2.1
        have hw1H8_le : w1H8 ≤ maxH := by
          dsimp only [w1H8]; cases res.2.2.2.1 <;> dsimp only [applyWorkMove] <;> omega
        have hs78 := cmp_one hd78 (rfl : cfg₁'.inHead = _)
          ⟨hm2, by omega, by omega, by omega⟩ ⟨hm2, hw1H8_le, by omega, by omega⟩
          (applyWorkMove_stay _) (setCell_self _ _) (rfl : w1H8 = _) hw1t
          (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
        have hw1_bnc_sym : (if w1Tape F M₂ m' t₁' w1H8 = cSymL hg then HeadMove.right else .stay) =
            (if w1H8 = 0 then HeadMove.right else .stay) := by
          by_cases hw0 : w1H8 = 0
          · rw [hw0]; simp [w1Tape]
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hw0
            rw [hk]; simp [w1Tape_ne_symL F M₂ m' t₁' k]
        have hw1_bnc_hd : applyWorkMove w1H8 (if w1H8 = 0 then HeadMove.right else .stay) = cfg₁'.workHead + 1 := by
          dsimp only [w1H8, cfg₁']; exact cmp_w1_bounce_head res.2.2.2.1
        have hrun_tail : (F.runSteps x (t + 1) cfg₁).2 =
            match res.2.2.2.2 with | none => (F.runSteps x t cfg₁').2 | some b => b :: (F.runSteps x t cfg₁').2 := by
          dsimp only [ClockedSpaceTimeTransducer.runSteps]; rw [hstep_eq]; cases res.2.2.2.2 <;> rfl
        cases hob : res.2.2.2.2 with
        | none =>
            have hd87 : cmpStepCore F M₂ ⟨8, by decide⟩ q₂ res.1 (cmpEncOptBool none) (readInput x cfg₁'.inHead)
                (vec4 (w2Tape F M₂ t₂ h₂w) (w1Tape F M₂ m' t₁' w1H8) (bitsTape hg hs 1) (bitsTape hg cs 1)) =
                (cmpSt F M₂ ⟨7, by decide⟩ q₂ res.1 0, .stay,
                  vec4 (w2Tape F M₂ t₂ h₂w, .stay)
                    (w1Tape F M₂ m' t₁' w1H8, if w1H8 = 0 then HeadMove.right else .stay)
                    (bitsTape hg hs 1, .stay) (bitsTape hg cs 1, .stay), none) := by
              dsimp only [cmpStepCore, cmpEncOptBool]; simp [vec4_1, hw1_bnc_sym]
            have hs87 := cmp_one hd87 (applyMove_stay_eq x cfg₁'.inHead)
              ⟨hm2, hw1H8_le, by omega, by omega⟩ ⟨hm2, by omega, by omega, by omega⟩
              (applyWorkMove_stay _) (setCell_self _ _) hw1_bnc_hd (setCell_self _ _)
              (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
            rw [hob] at hs78
            obtain ⟨T_r, hT_r, q₁', h₁', m'', inH'', t₁'', cs', hin'', hh₁'', hm'', hc'', hmC'', hsp_r, heq_r⟩ :=
              cmp_runF hS₁ hm2 hmH t m' cfg₁' cs hsp' hhalt' hin' hh₁' hm' hbl' hc hmC
            have hall := mt_runSteps_seq (mt_runSteps_seq hs78 hs87) ⟨hsp_r, heq_r⟩
            rw [hob] at hrun_tail
            refine ⟨2 + T_r, ?_, q₁', h₁', m'', inH'', t₁'', cs', hin'', hh₁'', hm'', hc'', hmC'', hall.1, ?_⟩
            · have : 2 * maxH + 4 ≥ 2 := by omega
              nlinarith
            · rw [hrun_tail]; exact hall.2
        | some bit =>
            rw [hob] at hs78
            by_cases hcs : cs = []
            · subst hcs
              have hb_ne0 : cmpEncOptBool (some bit) ≠ 0 := by cases bit <;> decide
              have hb_bit : ((cmpEncOptBool (some bit)).val == 2) = bit := by cases bit <;> rfl
              have hd89 : cmpStepCore F M₂ ⟨8, by decide⟩ q₂ res.1 (cmpEncOptBool (some bit))
                  (readInput x cfg₁'.inHead) (vec4 (w2Tape F M₂ t₂ h₂w) (w1Tape F M₂ m' t₁' w1H8)
                    (bitsTape hg hs 1) (bitsTape hg [] 1)) =
                  (cmpSt F M₂ ⟨9, by decide⟩ q₂ res.1 (cmpEncTapeSym (.bit bit)), .stay,
                    vec4 (w2Tape F M₂ t₂ h₂w, .stay)
                      (w1Tape F M₂ m' t₁' w1H8, if w1H8 = 0 then HeadMove.right else .stay)
                      (bitsTape hg hs 1, .stay) (bitsTape hg [] 1, .stay), none) := by
                dsimp only [cmpStepCore]
                simp [hb_ne0, hb_bit, show bitsTape hg [] 1 = cSymB hg from rfl, vec4_1, hw1_bnc_sym]
              have hs89 := cmp_one hd89 (applyMove_stay_eq x cfg₁'.inHead)
                ⟨hm2, hw1H8_le, by omega, by omega⟩ ⟨hm2, by omega, by omega, by omega⟩
                (applyWorkMove_stay _) (setCell_self _ _) hw1_bnc_hd (setCell_self _ _)
                (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
              have hall := mt_runSteps_seq hs78 hs89
              rw [hob] at hrun_tail
              refine ⟨2, by nlinarith, res.1, cfg₁'.workHead, m', cfg₁'.inHead, t₁', [],
                hin', hh₁', hm', trivial, hmC, hall.1, ?_⟩
              rw [hrun_tail]; simpa [bitsVal] using hall.2
            · have hb_ne0 : cmpEncOptBool (some bit) ≠ 0 := by cases bit <;> decide
              have hC_neB : bitsTape hg cs 1 ≠ cSymB hg := by
                rw [ne_eq, bitsTape_head1_symB_iff hg cs]; exact hcs
              have hd83 : cmpStepCore F M₂ ⟨8, by decide⟩ q₂ res.1 (cmpEncOptBool (some bit))
                  (readInput x cfg₁'.inHead) (vec4 (w2Tape F M₂ t₂ h₂w) (w1Tape F M₂ m' t₁' w1H8)
                    (bitsTape hg hs 1) (bitsTape hg cs 1)) =
                  (cmpSt F M₂ ⟨3, by decide⟩ q₂ res.1 0, .stay,
                    vec4 (w2Tape F M₂ t₂ h₂w, .stay)
                      (w1Tape F M₂ m' t₁' w1H8, if w1H8 = 0 then HeadMove.right else .stay)
                      (bitsTape hg hs 1, .stay) (bitsTape hg cs 1, .stay), none) := by
                dsimp only [cmpStepCore]; simp [hb_ne0, hC_neB, vec4_1, hw1_bnc_sym]
              have hs83 := cmp_one hd83 (applyMove_stay_eq x cfg₁'.inHead)
                ⟨hm2, hw1H8_le, by omega, by omega⟩ ⟨hm2, by omega, by omega, by omega⟩
                (applyWorkMove_stay _) (setCell_self _ _) hw1_bnc_hd (setCell_self _ _)
                (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
              obtain ⟨tDec, htDec_le, hspDec, heqDec⟩ :=
                cmp_dec_C hc hcs hm2 (by omega) (by omega) hmC (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
                  (q₂ := q₂) (q₁ := res.1) (b := 0) (inH := cfg₁'.inHead) (h0 := h₂w)
                  (h1 := cfg₁'.workHead + 1) (h2 := 1)
                  (t0 := w2Tape F M₂ t₂) (t1 := w1Tape F M₂ m' t₁') (t2 := bitsTape hg hs)
              have hc' := CanonicalBits_decBits cs hc
              have hmC' : (decBits cs).length + 1 ≤ maxH := le_trans (Nat.succ_le_succ (decBits_length_le cs)) hmC
              obtain ⟨T_r, hT_r, q₁', h₁', m'', inH'', t₁'', cs', hin'', hh₁'', hm'', hc'', hmC'', hsp_r, heq_r⟩ :=
                cmp_runF hS₁ hm2 hmH t m' cfg₁' (decBits cs) hsp' hhalt' hin' hh₁' hm' hbl' hc' hmC'
              have hall := mt_runSteps_seq (mt_runSteps_seq (mt_runSteps_seq hs78 hs83) ⟨hspDec, heqDec⟩) ⟨hsp_r, heq_r⟩
              have hv_dec := bitsVal_decBits cs hc hcs
              have hbit_eq : (F.runSteps x (t + 1) cfg₁).2[bitsVal cs]? =
                  (F.runSteps x t cfg₁').2[bitsVal (decBits cs)]? := by
                rw [hrun_tail, hob, ← hv_dec]; simp
              refine ⟨2 + tDec + T_r, ?_, q₁', h₁', m'', inH'', t₁'', cs', hin'', hh₁'', hm'', hc'', hmC'', hall.1, ?_⟩
              · have : 2 + tDec ≤ 2 * maxH + 4 := by omega
                nlinarith
              · rw [hbit_eq]; exact hall.2

private theorem cmp_ph14_15 {F : ClockedSpaceTimeTransducer} {M₂ : ClockedSpaceTimeTM}
    {x : List Bool} {f : List Bool → List Bool} {maxH S₂_bd : Nat}
    {cfg₂ : STCfg M₂.numStates M₂.numWorkSym} {q₁ : Fin F.numStates}
    {hs : List Bool} (hh2 : cfg₂.workHead ≤ S₂_bd) (hS₂ : S₂_bd + 1 ≤ maxH)
    (hnext2 : (M₂.stepCfg (f x) cfg₂).workHead ≤ S₂_bd) (hmH : hs.length + 1 ≤ maxH)
    (hcH : CanonicalBits hs) (hin2 : bitsVal hs = cfg₂.inHead) (hin2_le : cfg₂.inHead ≤ (f x).length + 1)
    (hnotH : M₂.haltedState cfg₂.state = false) :
    let hg := (cmpAlpha_ge F M₂).1; let cfg₂' := M₂.stepCfg (f x) cfg₂
    ∃ t ≤ 2 * maxH + 3, ∃ hs' : List Bool,
      CanonicalBits hs' ∧ bitsVal hs' = cfg₂'.inHead ∧ hs'.length ≤ hs.length + 1 ∧
      (∀ s ≤ t, ∀ i, ((composeMT F M₂).runSteps x s
        (mkCmpCfg (cmpSt F M₂ ⟨14, by decide⟩ cfg₂.state q₁ (cmpEncTapeSym (readInput (f x) cfg₂.inHead))).val
          0 (cfg₂.workHead + 1) (w2Tape F M₂ cfg₂.workTape) 1 (w1Tape F M₂ 0 (fun _ => F.blankSym))
          1 (bitsTape hg hs) 1 (bitsTape hg []))).1.workHeads i ≤ maxH) ∧
      ((composeMT F M₂).runSteps x t
        (mkCmpCfg (cmpSt F M₂ ⟨14, by decide⟩ cfg₂.state q₁ (cmpEncTapeSym (readInput (f x) cfg₂.inHead))).val
          0 (cfg₂.workHead + 1) (w2Tape F M₂ cfg₂.workTape) 1 (w1Tape F M₂ 0 (fun _ => F.blankSym))
          1 (bitsTape hg hs) 1 (bitsTape hg []))).1 =
        mkCmpCfg (cmpSt F M₂ ⟨0, by decide⟩ cfg₂'.state F.initState 0).val
          0 (cfg₂'.workHead + 1) (w2Tape F M₂ cfg₂'.workTape) 1 (w1Tape F M₂ 0 (fun _ => F.blankSym))
          1 (bitsTape hg hs') 1 (bitsTape hg []) := by
  intro hg cfg₂'
  have hnext2_cfg : cfg₂'.workHead ≤ S₂_bd := hnext2
  let inSym := readInput (f x) cfg₂.inHead
  let res := M₂.delta cfg₂.state inSym (cfg₂.workTape cfg₂.workHead)
  have hstep2 : cfg₂' = ⟨res.1, applyMove (f x).length cfg₂.inHead res.2.1,
      applyWorkMove cfg₂.workHead res.2.2.2,
      fun i => if i = cfg₂.workHead then res.2.2.1 else cfg₂.workTape i⟩ := by
    dsimp only [cfg₂', ClockedSpaceTimeTM.stepCfg]; simp only [hnotH, Bool.false_eq_true, ↓reduceIte]; rfl
  let hOp : Fin 4 := match res.2.1 with
    | .stay => ⟨1, by decide⟩
    | .left => if bitsTape hg hs 1 == cSymB hg then ⟨1, by decide⟩ else ⟨0, by decide⟩
    | .right => if inSym == .rightEnd then ⟨1, by decide⟩ else ⟨2, by decide⟩
  have hdec2 : decSym _ M₂.blankSym (w2Tape F M₂ cfg₂.workTape (cfg₂.workHead + 1)) =
      cfg₂.workTape cfg₂.workHead := decW2_w2Tape F M₂ cfg₂.workTape cfg₂.workHead
  have hd14 : cmpStepCore F M₂ ⟨14, by decide⟩ cfg₂.state q₁ (cmpEncTapeSym inSym) (readInput x 0)
      (vec4 (w2Tape F M₂ cfg₂.workTape (cfg₂.workHead + 1)) (w1Tape F M₂ 0 (fun _ => F.blankSym) 1)
        (bitsTape hg hs 1) (bitsTape hg [] 1)) =
      (cmpSt F M₂ ⟨15, by decide⟩ res.1 F.initState hOp, .stay,
        vec4 (encW2Write F M₂ res.2.2.1, res.2.2.2) (w1Tape F M₂ 0 (fun _ => F.blankSym) 1, .stay)
          (bitsTape hg hs 1, .stay) (bitsTape hg [] 1, .stay), none) := by
    dsimp only [cmpStepCore]; simp only [cmpDecTapeSym_enc, vec4_0, hdec2]; rfl
  let w2H15 := applyWorkMove (cfg₂.workHead + 1) res.2.2.2
  have hw2H15_le : w2H15 ≤ maxH := by
    have hstep_mv : cfg₂'.workHead = applyWorkMove cfg₂.workHead res.2.2.2 := by rw [hstep2]
    have hnext2' : applyWorkMove cfg₂.workHead res.2.2.2 ≤ S₂_bd := by rw [← hstep_mv]; exact hnext2
    have hmv : applyWorkMove (cfg₂.workHead + 1) res.2.2.2 ≤ applyWorkMove cfg₂.workHead res.2.2.2 + 1 := by
      cases res.2.2.2 with
      | left => simp [applyWorkMove]; omega
      | stay => simp [applyWorkMove]
      | right => simp [applyWorkMove]
    dsimp only [w2H15]; omega
  have hw2t : (fun j => if j = cfg₂.workHead + 1 then encW2Write F M₂ res.2.2.1 else w2Tape F M₂ cfg₂.workTape j) =
      w2Tape F M₂ cfg₂'.workTape := by
    rw [hstep2]; exact w2Tape_set F M₂ cfg₂.workTape cfg₂.workHead res.2.2.1
  have hs14 := cmp_one hd14 (applyMove_stay_eq x 0) ⟨by omega, by omega, by omega, by omega⟩
    ⟨hw2H15_le, by omega, by omega, by omega⟩ (rfl : w2H15 = _) hw2t
    (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
    (applyWorkMove_stay _) (setCell_self _ _)
  have hw2_bnc_sym : (if w2Tape F M₂ cfg₂'.workTape w2H15 = cSymL hg then HeadMove.right else .stay) =
      (if w2H15 = 0 then HeadMove.right else .stay) := by
    by_cases hw0 : w2H15 = 0
    · rw [hw0]; simp [w2Tape]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hw0; rw [hk]; simp [w2Tape_ne_symL F M₂ cfg₂'.workTape k]
  have hw2_bnc_hd : applyWorkMove w2H15 (if w2H15 = 0 then HeadMove.right else .stay) = cfg₂'.workHead + 1 := by
    dsimp only [w2H15]; rw [hstep2]; exact cmp_w1_bounce_head res.2.2.2
  have hinSym_rEnd : (inSym == .rightEnd) = decide (cfg₂.inHead = (f x).length + 1) := by
    cases h0 : cfg₂.inHead with
    | zero => dsimp only [inSym]; rw [h0]; rfl
    | succ k =>
        dsimp only [inSym]; rw [h0]
        by_cases hk : k < (f x).length
        · rw [readInput_succ_bit hk]; exact Eq.symm (decide_eq_false (by omega))
        · have heq : k + 1 = (f x).length + 1 := by omega
          rw [readInput_succ_rightEnd (by omega : (f x).length ≤ k), heq]; simp
  cases hm_in : res.2.1 with
  | stay =>
      have hOp_eq : hOp = ⟨1, by decide⟩ := by dsimp only [hOp]; simp [hm_in]
      have hd15 : cmpStepCore F M₂ ⟨15, by decide⟩ res.1 F.initState hOp (readInput x 0)
          (vec4 (w2Tape F M₂ cfg₂'.workTape w2H15) (w1Tape F M₂ 0 (fun _ => F.blankSym) 1)
            (bitsTape hg hs 1) (bitsTape hg [] 1)) =
          (cmpSt F M₂ ⟨0, by decide⟩ res.1 F.initState 0, .stay,
            vec4 (w2Tape F M₂ cfg₂'.workTape w2H15, if w2H15 = 0 then HeadMove.right else .stay)
              (w1Tape F M₂ 0 (fun _ => F.blankSym) 1, .stay)
              (bitsTape hg hs 1, .stay) (bitsTape hg [] 1, .stay), none) := by
        dsimp only [cmpStepCore]; simp [hOp_eq, vec4_0, hw2_bnc_sym]
      have hs15 := cmp_one hd15 (applyMove_stay_eq x 0) ⟨hw2H15_le, by omega, by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩ hw2_bnc_hd (setCell_self _ _)
        (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
        (applyWorkMove_stay _) (setCell_self _ _)
      have hall := mt_runSteps_seq hs14 hs15
      refine ⟨2, by omega, hs, hcH, ?_, Nat.le_succ _, hall.1, ?_⟩
      · rw [hstep2, hm_in, hin2]; simp [applyMove]
      · rw [show cfg₂'.state = res.1 by rw [hstep2]]; exact hall.2
  | left =>
      by_cases hhs : hs = []
      · subst hhs
        have hOp_eq : hOp = ⟨1, by decide⟩ := by dsimp only [hOp]; simp [hm_in, bitsTape]
        have hd15 : cmpStepCore F M₂ ⟨15, by decide⟩ res.1 F.initState hOp (readInput x 0)
            (vec4 (w2Tape F M₂ cfg₂'.workTape w2H15) (w1Tape F M₂ 0 (fun _ => F.blankSym) 1)
              (bitsTape hg [] 1) (bitsTape hg [] 1)) =
            (cmpSt F M₂ ⟨0, by decide⟩ res.1 F.initState 0, .stay,
              vec4 (w2Tape F M₂ cfg₂'.workTape w2H15, if w2H15 = 0 then HeadMove.right else .stay)
                (w1Tape F M₂ 0 (fun _ => F.blankSym) 1, .stay)
                (bitsTape hg [] 1, .stay) (bitsTape hg [] 1, .stay), none) := by
          dsimp only [cmpStepCore]; simp [hOp_eq, vec4_0, hw2_bnc_sym]
        have hs15 := cmp_one hd15 (applyMove_stay_eq x 0) ⟨hw2H15_le, by omega, by omega, by omega⟩
          ⟨by omega, by omega, by omega, by omega⟩ hw2_bnc_hd (setCell_self _ _)
          (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
          (applyWorkMove_stay _) (setCell_self _ _)
        have hall := mt_runSteps_seq hs14 hs15
        have hin0 : cfg₂.inHead = 0 := by rw [← hin2]; rfl
        refine ⟨2, by omega, [], trivial, ?_, Nat.le_succ _, hall.1, ?_⟩
        · rw [hstep2, hm_in, hin0]; rfl
        · rw [show cfg₂'.state = res.1 by rw [hstep2]]; exact hall.2
      · have hB_ne : bitsTape hg hs 1 ≠ cSymB hg := by rw [ne_eq, bitsTape_head1_symB_iff]; exact hhs
        have hOp_eq : hOp = 0 := by dsimp only [hOp]; simp [hm_in, hB_ne]
        have hd15 : cmpStepCore F M₂ ⟨15, by decide⟩ res.1 F.initState hOp (readInput x 0)
            (vec4 (w2Tape F M₂ cfg₂'.workTape w2H15) (w1Tape F M₂ 0 (fun _ => F.blankSym) 1)
              (bitsTape hg hs 1) (bitsTape hg [] 1)) =
            (cmpSt F M₂ ⟨18, by decide⟩ res.1 F.initState 0, .stay,
              vec4 (w2Tape F M₂ cfg₂'.workTape w2H15, if w2H15 = 0 then HeadMove.right else .stay)
                (w1Tape F M₂ 0 (fun _ => F.blankSym) 1, .stay)
                (bitsTape hg hs 1, .stay) (bitsTape hg [] 1, .stay), none) := by
          dsimp only [cmpStepCore]; simp [hOp_eq, vec4_0, hw2_bnc_sym]
        have hs15 := cmp_one hd15 (applyMove_stay_eq x 0) ⟨hw2H15_le, by omega, by omega, by omega⟩
          ⟨by omega, by omega, by omega, by omega⟩ hw2_bnc_hd (setCell_self _ _)
          (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
          (applyWorkMove_stay _) (setCell_self _ _)
        obtain ⟨tD, htD, hspD, heqD⟩ :=
          cmp_dec_H hcH hhs (by omega) (by omega) hmH (by omega) (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
            (q₂ := res.1) (q₁ := F.initState) (b := 0) (inH := 0)
            (h0 := cfg₂'.workHead + 1) (h1 := 1) (h3 := 1)
            (t0 := w2Tape F M₂ cfg₂'.workTape) (t1 := w1Tape F M₂ 0 (fun _ => F.blankSym)) (t3 := bitsTape hg [])
        have hall := mt_runSteps_seq (mt_runSteps_seq hs14 hs15) ⟨hspD, heqD⟩
        have hpos : 0 < cfg₂.inHead := by
          rw [← hin2]; have hne0 := (bitsVal_eq_zero_iff hs hcH).not.mpr hhs; omega
        refine ⟨2 + tD, by omega, decBits hs, CanonicalBits_decBits hs hcH, ?_,
          le_trans (decBits_length_le hs) (Nat.le_succ _), hall.1, ?_⟩
        · have hv := bitsVal_decBits hs hcH hhs
          rw [hstep2, hm_in, applyMove_left_pos hpos hin2_le]; dsimp only; omega
        · rw [show cfg₂'.state = res.1 by rw [hstep2]]; exact hall.2
  | right =>
      by_cases hEnd : cfg₂.inHead = (f x).length + 1
      · have hOp_eq : hOp = ⟨1, by decide⟩ := by dsimp only [hOp]; simp [hm_in, hinSym_rEnd, hEnd]
        have hd15 : cmpStepCore F M₂ ⟨15, by decide⟩ res.1 F.initState hOp (readInput x 0)
            (vec4 (w2Tape F M₂ cfg₂'.workTape w2H15) (w1Tape F M₂ 0 (fun _ => F.blankSym) 1)
              (bitsTape hg hs 1) (bitsTape hg [] 1)) =
            (cmpSt F M₂ ⟨0, by decide⟩ res.1 F.initState 0, .stay,
              vec4 (w2Tape F M₂ cfg₂'.workTape w2H15, if w2H15 = 0 then HeadMove.right else .stay)
                (w1Tape F M₂ 0 (fun _ => F.blankSym) 1, .stay)
                (bitsTape hg hs 1, .stay) (bitsTape hg [] 1, .stay), none) := by
          dsimp only [cmpStepCore]; simp [hOp_eq, vec4_0, hw2_bnc_sym]
        have hs15 := cmp_one hd15 (applyMove_stay_eq x 0) ⟨hw2H15_le, by omega, by omega, by omega⟩
          ⟨by omega, by omega, by omega, by omega⟩ hw2_bnc_hd (setCell_self _ _)
          (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
          (applyWorkMove_stay _) (setCell_self _ _)
        have hall := mt_runSteps_seq hs14 hs15
        refine ⟨2, by omega, hs, hcH, ?_, Nat.le_succ _, hall.1, ?_⟩
        · rw [hstep2, hm_in, hEnd]; simp [applyMove, hin2, hEnd]
        · rw [show cfg₂'.state = res.1 by rw [hstep2]]; exact hall.2
      · have hOp_eq : hOp = ⟨2, by decide⟩ := by dsimp only [hOp]; simp [hm_in, hinSym_rEnd, hEnd]
        have hd15 : cmpStepCore F M₂ ⟨15, by decide⟩ res.1 F.initState hOp (readInput x 0)
            (vec4 (w2Tape F M₂ cfg₂'.workTape w2H15) (w1Tape F M₂ 0 (fun _ => F.blankSym) 1)
              (bitsTape hg hs 1) (bitsTape hg [] 1)) =
            (cmpSt F M₂ ⟨16, by decide⟩ res.1 F.initState 0, .stay,
              vec4 (w2Tape F M₂ cfg₂'.workTape w2H15, if w2H15 = 0 then HeadMove.right else .stay)
                (w1Tape F M₂ 0 (fun _ => F.blankSym) 1, .stay)
                (bitsTape hg hs 1, .stay) (bitsTape hg [] 1, .stay), none) := by
          dsimp only [cmpStepCore]; simp [hOp_eq, vec4_0, hw2_bnc_sym]
        have hs15 := cmp_one hd15 (applyMove_stay_eq x 0) ⟨hw2H15_le, by omega, by omega, by omega⟩
          ⟨by omega, by omega, by omega, by omega⟩ hw2_bnc_hd (setCell_self _ _)
          (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
          (applyWorkMove_stay _) (setCell_self _ _)
        obtain ⟨tI, htI, hspI, heqI⟩ :=
          cmp_inc_H (by omega) (by omega) hmH (by omega) (F := F) (M₂ := M₂) (x := x) (maxH := maxH)
            (q₂ := res.1) (q₁ := F.initState) (b := 0) (inH := 0)
            (h0 := cfg₂'.workHead + 1) (h1 := 1) (h3 := 1)
            (t0 := w2Tape F M₂ cfg₂'.workTape) (t1 := w1Tape F M₂ 0 (fun _ => F.blankSym)) (t3 := bitsTape hg [])
        have hall := mt_runSteps_seq (mt_runSteps_seq hs14 hs15) ⟨hspI, heqI⟩
        refine ⟨2 + tI, by omega, incBits hs, CanonicalBits_incBits hs hcH, ?_, ?_, hall.1, ?_⟩
        · rw [hstep2, hm_in, applyMove_right_lt (by omega : cfg₂.inHead < (f x).length + 1), bitsVal_incBits, hin2]
        · exact incBits_length_le hs
        · rw [show cfg₂'.state = res.1 by rw [hstep2]]; exact hall.2

private theorem cmp_macro_step {F : ClockedSpaceTimeTransducer} {M₂ : ClockedSpaceTimeTM}
    {x : List Bool} {f : List Bool → List Bool} {maxH S₁ S₂_bd tF : Nat}
    {cfg₂ : STCfg M₂.numStates M₂.numWorkSym} {hs : List Bool}
    (hFsp : ∀ s ≤ tF, (F.runSteps x s F.initCfg).1.workHead ≤ S₁)
    (hFh : (F.runSteps x tF F.initCfg).1.state = F.haltState) (hFo : (F.runSteps x tF F.initCfg).2 = f x)
    (hS₁ : S₁ + 2 ≤ maxH) (hh2 : cfg₂.workHead ≤ S₂_bd) (hS₂ : S₂_bd + 1 ≤ maxH)
    (hnext2 : (M₂.stepCfg (f x) cfg₂).workHead ≤ S₂_bd) (hmH : hs.length + 1 ≤ maxH)
    (hcH : CanonicalBits hs) (hin2 : bitsVal hs = cfg₂.inHead) (hin2_le : cfg₂.inHead ≤ (f x).length + 1)
    (hnotH : M₂.haltedState cfg₂.state = false) :
    let hg := (cmpAlpha_ge F M₂).1; let cfg₂' := M₂.stepCfg (f x) cfg₂
    ∃ t ≤ (tF + 1) * (2 * maxH + 4) + 12 * maxH + x.length + 10, ∃ hs' : List Bool,
      CanonicalBits hs' ∧ bitsVal hs' = cfg₂'.inHead ∧ hs'.length ≤ hs.length + 1 ∧
      (∀ s ≤ t, ∀ i, ((composeMT F M₂).runSteps x s
        (mkCmpCfg (cmpSt F M₂ ⟨0, by decide⟩ cfg₂.state F.initState 0).val
          0 (cfg₂.workHead + 1) (w2Tape F M₂ cfg₂.workTape) 1 (w1Tape F M₂ 0 (fun _ => F.blankSym))
          1 (bitsTape hg hs) 1 (bitsTape hg []))).1.workHeads i ≤ maxH) ∧
      ((composeMT F M₂).runSteps x t
        (mkCmpCfg (cmpSt F M₂ ⟨0, by decide⟩ cfg₂.state F.initState 0).val
          0 (cfg₂.workHead + 1) (w2Tape F M₂ cfg₂.workTape) 1 (w1Tape F M₂ 0 (fun _ => F.blankSym))
          1 (bitsTape hg hs) 1 (bitsTape hg []))).1 =
        mkCmpCfg (cmpSt F M₂ ⟨0, by decide⟩ cfg₂'.state F.initState 0).val
          0 (cfg₂'.workHead + 1) (w2Tape F M₂ cfg₂'.workTape) 1 (w1Tape F M₂ 0 (fun _ => F.blankSym))
          1 (bitsTape hg hs') 1 (bitsTape hg []) := by
  intro hg cfg₂'
  by_cases hhs : hs = []
  · subst hhs
    have hin0 : cfg₂.inHead = 0 := by rw [← hin2]; rfl
    have hread0 : readInput (f x) cfg₂.inHead = .leftEnd := by rw [hin0]; rfl
    have hd014 : cmpStepCore F M₂ ⟨0, by decide⟩ cfg₂.state F.initState 0 (readInput x 0)
        (vec4 (w2Tape F M₂ cfg₂.workTape (cfg₂.workHead + 1)) (w1Tape F M₂ 0 (fun _ => F.blankSym) 1)
          (bitsTape hg [] 1) (bitsTape hg [] 1)) =
        (cmpSt F M₂ ⟨14, by decide⟩ cfg₂.state F.initState (cmpEncTapeSym .leftEnd), .stay,
          cmpStayAll (vec4 (w2Tape F M₂ cfg₂.workTape (cfg₂.workHead + 1)) (w1Tape F M₂ 0 (fun _ => F.blankSym) 1)
            (bitsTape hg [] 1) (bitsTape hg [] 1)), none) := by
      dsimp only [cmpStepCore]; simp [hnotH, bitsTape]
    have hs014 := cmp_one (maxH := maxH) (inH := 0) (inH' := 0) (h0 := cfg₂.workHead + 1) (h1 := 1) (h2 := 1) (h3 := 1)
      (h0' := cfg₂.workHead + 1) (h1' := 1) (h2' := 1) (h3' := 1)
      hd014 (applyMove_stay_eq x 0)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
      (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
    obtain ⟨t14, ht14, hs', hc', hv', hl', hsp14, heq14⟩ :=
      cmp_ph14_15 hh2 hS₂ hnext2 hmH trivial hin2 hin2_le hnotH (F := F) (x := x) (q₁ := F.initState)
    rw [hread0] at hsp14 heq14; have hall := mt_runSteps_seq hs014 ⟨hsp14, heq14⟩
    exact ⟨1 + t14, by omega, hs', hc', hv', hl', hall.1, hall.2⟩
  · have hB_ne : bitsTape hg hs 1 ≠ cSymB hg := by rw [ne_eq, bitsTape_head1_symB_iff]; exact hhs
    have hd01 : cmpStepCore F M₂ ⟨0, by decide⟩ cfg₂.state F.initState 0 (readInput x 0)
        (vec4 (w2Tape F M₂ cfg₂.workTape (cfg₂.workHead + 1)) (w1Tape F M₂ 0 (fun _ => F.blankSym) 1)
          (bitsTape hg hs 1) (bitsTape hg [] 1)) =
        (cmpSt F M₂ ⟨1, by decide⟩ cfg₂.state F.initState 0, .stay,
          cmpStayAll (vec4 (w2Tape F M₂ cfg₂.workTape (cfg₂.workHead + 1)) (w1Tape F M₂ 0 (fun _ => F.blankSym) 1)
            (bitsTape hg hs 1) (bitsTape hg [] 1)), none) := by
      dsimp only [cmpStepCore]; simp [hnotH, hB_ne]
    have hs01 := cmp_one (maxH := maxH) (inH := 0) (inH' := 0) (h0 := cfg₂.workHead + 1) (h1 := 1) (h2 := 1) (h3 := 1)
      (h0' := cfg₂.workHead + 1) (h1' := 1) (h2' := 1) (h3' := 1)
      hd01 (applyMove_stay_eq x 0)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
      (applyWorkMove_stay _) (setCell_self _ _) (applyWorkMove_stay _) (setCell_self _ _)
    obtain ⟨hspCp, heqCp⟩ := cmp_copyHC (F := F) (M₂ := M₂) (x := x) (maxH := maxH) (q₂ := cfg₂.state)
      (q₁ := F.initState) (b := 0) (inH := 0) (h0 := cfg₂.workHead + 1) (h1 := 1)
      (t0 := w2Tape F M₂ cfg₂.workTape) (t1 := w1Tape F M₂ 0 (fun _ => F.blankSym)) (hs := hs)
      (by omega) (by omega) hmH
    obtain ⟨tD, htD, hspD, heqD⟩ := cmp_dec_C hcH hhs (by omega) (by omega) (by omega) hmH
      (F := F) (M₂ := M₂) (x := x) (maxH := maxH) (q₂ := cfg₂.state) (q₁ := F.initState) (b := 0) (inH := 0)
      (h0 := cfg₂.workHead + 1) (h1 := 1) (h2 := 1) (t0 := w2Tape F M₂ cfg₂.workTape)
      (t1 := w1Tape F M₂ 0 (fun _ => F.blankSym)) (t2 := bitsTape hg hs)
    have hc_dec := CanonicalBits_decBits hs hcH
    have hmC_dec : (decBits hs).length + 1 ≤ maxH := le_trans (Nat.succ_le_succ (decBits_length_le hs)) hmH
    obtain ⟨T_F, hTF, q₁', h₁', m', inH', t₁', cs', hin', hh₁', hm', hc', hmC', hspF, heqF⟩ :=
      cmp_runF (M₂ := M₂) (q₂ := cfg₂.state) (h₂w := cfg₂.workHead + 1) (t₂ := cfg₂.workTape)
        hS₁ (by omega) hmH tF 0 F.initCfg (decBits hs) hFsp hFh (Nat.zero_le _)
        (le_refl 0) (by omega) (fun _ _ => rfl) hc_dec hmC_dec
    have hbit_rd : (match (F.runSteps x tF F.initCfg).2[bitsVal (decBits hs)]? with
        | none => TapeSym.rightEnd | some bit => .bit bit) = readInput (f x) cfg₂.inHead := by
      rw [hFo]
      have hpos : 0 < cfg₂.inHead := by rw [← hin2]; have hne0 := (bitsVal_eq_zero_iff hs hcH).not.mpr hhs; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hk_eq : bitsVal (decBits hs) = k := by have := bitsVal_decBits hs hcH hhs; omega
      rw [hk_eq, hk]
      by_cases hklt : k < (f x).length
      · simp [readInput_succ_bit hklt, List.getElem?_eq_getElem hklt]
      · simp [readInput_succ_rightEnd (by omega : (f x).length ≤ k),
          List.getElem?_eq_none (by omega : (f x).length ≤ k)]
    rw [hbit_rd] at heqF
    obtain ⟨tW, htW, hspW, heqW⟩ := cmp_clear_W1 (by omega) hh₁' hm' (by omega) (by omega)
      (F := F) (M₂ := M₂) (x := x) (maxH := maxH) (q₂ := cfg₂.state) (q₁ := q₁')
      (b := cmpEncTapeSym (readInput (f x) cfg₂.inHead)) (inH := inH') (h0 := cfg₂.workHead + 1)
      (h2 := 1) (h3 := 1) (t0 := w2Tape F M₂ cfg₂.workTape) (t2 := bitsTape hg hs) (t3 := bitsTape hg cs')
    obtain ⟨tC, htC, hspC, heqC⟩ := cmp_clear_C (by omega) (by omega) (by omega) hmC'
      (F := F) (M₂ := M₂) (x := x) (maxH := maxH) (q₂ := cfg₂.state) (q₁ := q₁')
      (b := cmpEncTapeSym (readInput (f x) cfg₂.inHead)) (inH := inH') (h0 := cfg₂.workHead + 1)
      (h1 := 1) (h2 := 1) (t0 := w2Tape F M₂ cfg₂.workTape)
      (t1 := w1Tape F M₂ 0 (fun _ => F.blankSym)) (t2 := bitsTape hg hs)
    obtain ⟨hspI, heqI⟩ := cmp_reset_in hin' (by omega) (by omega) (by omega) (by omega)
      (F := F) (M₂ := M₂) (x := x) (maxH := maxH) (q₂ := cfg₂.state) (q₁ := q₁')
      (b := cmpEncTapeSym (readInput (f x) cfg₂.inHead)) (h0 := cfg₂.workHead + 1) (h1 := 1)
      (h2 := 1) (h3 := 1) (t0 := w2Tape F M₂ cfg₂.workTape)
      (t1 := w1Tape F M₂ 0 (fun _ => F.blankSym)) (t2 := bitsTape hg hs) (t3 := bitsTape hg [])
    obtain ⟨t14, ht14, hs', hc'', hv', hl', hsp14, heq14⟩ :=
      cmp_ph14_15 hh2 hS₂ hnext2 hmH hcH hin2 hin2_le hnotH (F := F) (x := x) (q₁ := q₁')
    have hall := mt_runSteps_seq (mt_runSteps_seq (mt_runSteps_seq (mt_runSteps_seq
      (mt_runSteps_seq (mt_runSteps_seq (mt_runSteps_seq hs01 ⟨hspCp, heqCp⟩) ⟨hspD, heqD⟩)
      ⟨hspF, heqF⟩) ⟨hspW, heqW⟩) ⟨hspC, heqC⟩) ⟨hspI, heqI⟩) ⟨hsp14, heq14⟩
    exact ⟨1 + (2 * hs.length + 2) + tD + T_F + tW + tC + (inH' + 1) + t14, by omega,
      hs', hc'', hv', hl', hall.1, hall.2⟩

private theorem cmp_sim {F : ClockedSpaceTimeTransducer} {M₂ : ClockedSpaceTimeTM}
    {x : List Bool} {f : List Bool → List Bool} {maxH S₁ S₂_bd tF : Nat}
    (hFsp : ∀ s ≤ tF, (F.runSteps x s F.initCfg).1.workHead ≤ S₁)
    (hFh : (F.runSteps x tF F.initCfg).1.state = F.haltState) (hFo : (F.runSteps x tF F.initCfg).2 = f x)
    (hS₁ : S₁ + 2 ≤ maxH) (hS₂ : S₂_bd + 1 ≤ maxH)
    (hLog : Nat.log 2 ((f x).length + 2) + 2 ≤ maxH) :
    ∀ (t : Nat) (cfg₂ : STCfg M₂.numStates M₂.numWorkSym) (hs : List Bool),
      (∀ s ≤ t, (M₂.runSteps (f x) s cfg₂).workHead ≤ S₂_bd) →
      M₂.haltedState (M₂.runSteps (f x) t cfg₂).state = true →
      CanonicalBits hs → bitsVal hs = cfg₂.inHead → cfg₂.inHead ≤ (f x).length + 1 →
      let hg := (cmpAlpha_ge F M₂).1
      ∃ T_fin ≤ (t + 1) * ((tF + 1) * (2 * maxH + 4) + 12 * maxH + x.length + 10),
        (∀ s ≤ T_fin, ∀ i, ((composeMT F M₂).runSteps x s
          (mkCmpCfg (cmpSt F M₂ ⟨0, by decide⟩ cfg₂.state F.initState 0).val
            0 (cfg₂.workHead + 1) (w2Tape F M₂ cfg₂.workTape) 1 (w1Tape F M₂ 0 (fun _ => F.blankSym))
            1 (bitsTape hg hs) 1 (bitsTape hg []))).1.workHeads i ≤ maxH) ∧
        let fin := ((composeMT F M₂).runSteps x T_fin
          (mkCmpCfg (cmpSt F M₂ ⟨0, by decide⟩ cfg₂.state F.initState 0).val
            0 (cfg₂.workHead + 1) (w2Tape F M₂ cfg₂.workTape) 1 (w1Tape F M₂ 0 (fun _ => F.blankSym))
            1 (bitsTape hg hs) 1 (bitsTape hg []))).1
        (fin.state = 1 ∨ fin.state = 2) ∧
        (fin.state == 1) = ((M₂.runSteps (f x) t cfg₂).state == M₂.accState)
  | t, cfg₂, hs, hsp2, hhalt2, hcH, hin2, hin2_le => by
      intro hg
      let stepBd := (tF + 1) * (2 * maxH + 4) + 12 * maxH + x.length + 10
      have hmH : hs.length + 1 ≤ maxH := by
        have := bitsLen_le hs hcH; rw [hin2] at this
        have := Nat.log_mono_right (b := 2) (by omega : cfg₂.inHead + 1 ≤ (f x).length + 2); omega
      have hh0 : cfg₂.workHead ≤ S₂_bd := hsp2 0 (Nat.zero_le _)
      by_cases hH : M₂.haltedState cfg₂.state = true
      · let stFin : Fin (composeMT F M₂).numStates :=
          ⟨if cfg₂.state == M₂.accState then 1 else 2,
            by split_ifs <;> exact lt_of_lt_of_le (by decide) (cmpQ_ge3 F M₂)⟩
        have hhd_in : cmpStepCore F M₂ ⟨0, by decide⟩ cfg₂.state F.initState 0 (readInput x 0)
            (vec4 (w2Tape F M₂ cfg₂.workTape (cfg₂.workHead + 1)) (w1Tape F M₂ 0 (fun _ => F.blankSym) 1)
              (bitsTape hg hs 1) (bitsTape hg [] 1)) =
            (stFin, .stay, cmpStayAll (vec4 (w2Tape F M₂ cfg₂.workTape (cfg₂.workHead + 1))
              (w1Tape F M₂ 0 (fun _ => F.blankSym) 1) (bitsTape hg hs 1) (bitsTape hg [] 1)), none) := by
          dsimp only [cmpStepCore]; simp only [hH, ↓reduceIte]; rfl
        let cfg0_H := mkCmpCfg (cmpSt F M₂ ⟨0, by decide⟩ cfg₂.state F.initState 0).val
          0 (cfg₂.workHead + 1) (w2Tape F M₂ cfg₂.workTape) 1 (w1Tape F M₂ 0 (fun _ => F.blankSym))
          1 (bitsTape hg hs) 1 (bitsTape hg [])
        let cfgF_H := mkCmpCfg stFin.val
          0 (cfg₂.workHead + 1) (w2Tape F M₂ cfg₂.workTape) 1 (w1Tape F M₂ 0 (fun _ => F.blankSym))
          1 (bitsTape hg hs) 1 (bitsTape hg [])
        have hsVec : (fun i : Fin 4 => cfg0_H.workTapes i (cfg0_H.workHeads i)) =
            vec4 (w2Tape F M₂ cfg₂.workTape (cfg₂.workHead + 1)) (w1Tape F M₂ 0 (fun _ => F.blankSym) 1)
              (bitsTape hg hs 1) (bitsTape hg [] 1) := vec4_ext rfl rfl rfl rfl
        have hsFin := mt_step_run (composeMT F M₂) x cfg0_H cfgF_H maxH stFin .stay
          (cmpStayAll (vec4 (w2Tape F M₂ cfg₂.workTape (cfg₂.workHead + 1))
            (w1Tape F M₂ 0 (fun _ => F.blankSym) 1) (bitsTape hg hs 1) (bitsTape hg [] 1)))
          none (cmpSt F M₂ ⟨0, by decide⟩ cfg₂.state F.initState 0).isLt
          (cmp_st_ne12 F M₂ ⟨0, by decide⟩ cfg₂.state F.initState 0)
          (by change (composeMT F M₂).delta (cmpSt F M₂ ⟨0, by decide⟩ cfg₂.state F.initState 0) _ _ = _
              rw [hsVec, cmpDelta_pack]; exact hhd_in)
          (mkCmp_heads_le (by omega) (by omega) (by omega) (by omega))
          (mkCmp_heads_le (by omega) (by omega) (by omega) (by omega))
          (congr (congr (congrArg (MultiTapeConfig.mk stFin.val) (applyMove_stay_eq x 0))
            (vec4_ext (applyWorkMove_stay _) (applyWorkMove_stay _) (applyWorkMove_stay _) (applyWorkMove_stay _)))
            (vec4_ext (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)))
        have hst_mono : M₂.runSteps (f x) t cfg₂ = cfg₂ := st_halted_mono (Nat.zero_le t) hH
        refine ⟨1, by exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
          hsFin.1, ?_, ?_⟩
        · rw [hsFin.2]; dsimp only [cfgF_H, mkCmpCfg, stFin]; split_ifs <;> [left; right] <;> rfl
        · rw [hsFin.2, hst_mono]; dsimp only [cfgF_H, mkCmpCfg, stFin]
          cases hacc : (cfg₂.state == M₂.accState) <;> simp
      · have hnotH : M₂.haltedState cfg₂.state = false := Bool.eq_false_iff.mpr hH
        cases t with
        | zero => dsimp only [ClockedSpaceTimeTM.runSteps] at hhalt2; rw [hnotH] at hhalt2; cases hhalt2
        | succ t =>
            let cfg₂' := M₂.stepCfg (f x) cfg₂
            have hh1 : cfg₂'.workHead ≤ S₂_bd := hsp2 1 (by omega)
            have hsp' : ∀ s ≤ t, (M₂.runSteps (f x) s cfg₂').workHead ≤ S₂_bd :=
              fun s hs' => hsp2 (s + 1) (Nat.succ_le_succ hs')
            have hhalt' : M₂.haltedState (M₂.runSteps (f x) t cfg₂').state = true := hhalt2
            obtain ⟨tM, htM, hs', hc', hv', hl', hspM, heqM⟩ :=
              cmp_macro_step hFsp hFh hFo hS₁ hh0 hS₂ hh1 hmH hcH hin2 hin2_le hnotH
            have hin2'_le : cfg₂'.inHead ≤ (f x).length + 1 := by
              dsimp only [cfg₂', ClockedSpaceTimeTM.stepCfg]; simp only [hnotH, Bool.false_eq_true, ↓reduceIte]
              exact applyMove_le hin2_le _
            obtain ⟨T_r, hT_r, hsp_r, hst_r, hacc_r⟩ :=
              cmp_sim hFsp hFh hFo hS₁ hS₂ hLog t cfg₂' hs' hsp' hhalt' hc' hv' hin2'_le
            have hall := mt_runSteps_seq ⟨hspM, heqM⟩ ⟨hsp_r, rfl⟩
            refine ⟨tM + T_r, ?_, hall.1, ?_, ?_⟩
            · have hmul : (t + 1 + 1) * stepBd = stepBd + (t + 1) * stepBd := by rw [Nat.succ_mul]; omega
              dsimp only [stepBd] at hmul; omega
            · rw [hall.2]; exact hst_r
            · rw [hall.2]; exact hacc_r

/-- **Transducer–Decider Composition Theorem (`composeMT_decides`):**
If `F` computes `f` in work-space `S₁`, `M₂` decides `L₂` in monotone time `T₂` and monotone
work-space `S₂`, and `|(f x)| ≤ L_out |x|`, then `composeMT F M₂` compiled to a single-tape
`ClockedSpaceTimeTM` decides `fun x => L₂ (f x)` in work-space
`max (S₂ (L_out n) + 1) (max (S₁ n + 2) (Nat.log 2 (L_out n + 2) + 2))` and time
`1 + (1 + (T₂ (L_out n) + 1) * ((tF + 1) * (2 * S(n) + 4) + 12 * S(n) + n + 10)) * (4 * S(n) + 4)`. -/
theorem composeMT_decides {F : ClockedSpaceTimeTransducer} {M₂ : ClockedSpaceTimeTM}
    {S₁ T₂ S₂ L_out T_F : Nat → Nat} {f : List Bool → List Bool} {L₂ : List Bool → Bool}
    (hF : F.Computes S₁ f)
    (hFt : ∀ x : List Bool, ∃ t ≤ T_F x.length,
      (∀ s ≤ t, (F.runSteps x s F.initCfg).1.workHead ≤ S₁ x.length) ∧
      (F.runSteps x t F.initCfg).1.state = F.haltState ∧ (F.runSteps x t F.initCfg).2 = f x)
    (hM₂ : M₂.Decides T₂ S₂ L₂) (hLen : ∀ x : List Bool, (f x).length ≤ L_out x.length)
    (hT₂_mono : Monotone T₂) (hS₂_mono : Monotone S₂) :
    let S := fun n => max (S₂ (L_out n) + 1) (max (S₁ n + 2) (Nat.log 2 (L_out n + 2) + 2))
    let T := fun n => 1 + (1 + (T₂ (L_out n) + 1) *
      ((T_F n + 1) * (2 * S n + 4) + 12 * S n + n + 10)) * (4 * S n + 4)
    ClockedDTIME_SPACE T S (fun x => L₂ (f x)) := by
  intro S T; have _ := hF
  apply compileMultiTape_decides (M := composeMT F M₂)
  intro x; let n := x.length; let maxH := S n; let hg := (cmpAlpha_ge F M₂).1
  obtain ⟨tF, htF_le, hFsp, hFh, hFo⟩ := hFt x
  rcases hM₂ (f x) with ⟨hsp2, hhalt2, hacc2⟩
  have hS₂_bd : ∀ s ≤ T₂ (L_out n), (M₂.runSteps (f x) s M₂.initCfg).workHead ≤ S₂ (L_out n) := by
    intro s hs; by_cases hs1 : s ≤ T₂ (f x).length
    · exact le_trans (hsp2 s hs1) (hS₂_mono (hLen x))
    · rw [st_halted_mono (by omega : T₂ (f x).length ≤ s) hhalt2]
      exact le_trans (hsp2 (T₂ (f x).length) le_rfl) (hS₂_mono (hLen x))
  have hhalt2_ext : M₂.haltedState (M₂.runSteps (f x) (T₂ (L_out n)) M₂.initCfg).state = true := by
    rw [st_halted_mono (hT₂_mono (hLen x)) hhalt2]; exact hhalt2
  have hacc2_ext : ((M₂.runSteps (f x) (T₂ (L_out n)) M₂.initCfg).state == M₂.accState) = L₂ (f x) := by
    rw [st_halted_mono (hT₂_mono (hLen x)) hhalt2]; exact hacc2
  have hS₁_le : S₁ n + 2 ≤ maxH := le_trans (le_max_left _ _) (le_max_right _ _)
  have hS₂_le : S₂ (L_out n) + 1 ≤ maxH := le_max_left _ _
  have hLog_le : Nat.log 2 ((f x).length + 2) + 2 ≤ maxH :=
    le_trans (Nat.add_le_add_right (Nat.log_mono_right (by dsimp only [n]; have := hLen x; omega)) 2)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨T_fin, hT_fin, hsp_fin, hst_fin, hacc_fin⟩ :=
    cmp_sim hFsp hFh hFo hS₁_le hS₂_le hLog_le (T₂ (L_out n)) M₂.initCfg [] hS₂_bd hhalt2_ext
      trivial rfl (Nat.zero_le _)
  have hinit0 : (composeMT F M₂).delta ⟨0, Nat.lt_of_lt_of_le (by decide) (cmpQ_ge3 F M₂)⟩
      (readInput x 0) (fun _ => ⟨0, (composeMT F M₂).hg⟩) =
      (cmpSt F M₂ ⟨0, by decide⟩ M₂.initState F.initState 0, .stay,
        vec4 (cSymL hg, .right) (cSymL hg, .right) (cSymL hg, .right) (cSymL hg, .right), none) :=
    cmpDelta_zero F M₂ _ _
  let cfg1_init := mkCmpCfg (cmpSt F M₂ ⟨0, by decide⟩ M₂.initState F.initState 0).val
    0 1 (w2Tape F M₂ M₂.initCfg.workTape) 1 (w1Tape F M₂ 0 (fun _ => F.blankSym))
    1 (bitsTape hg []) 1 (bitsTape hg [])
  have hcfg0 : MultiTapeConfig.mk (cmpSt F M₂ ⟨0, by decide⟩ M₂.initState F.initState 0).val
      (applyMove x.length (composeMT F M₂).initCfg.inHead HeadMove.stay)
      (fun i => applyWorkMove 0 (vec4 (cSymL hg, HeadMove.right) (cSymL hg, HeadMove.right)
        (cSymL hg, HeadMove.right) (cSymL hg, HeadMove.right) i).2)
      (fun i j => if j = 0 then (vec4 (cSymL hg, HeadMove.right) (cSymL hg, HeadMove.right)
        (cSymL hg, HeadMove.right) (cSymL hg, HeadMove.right) i).1
        else (composeMT F M₂).initCfg.workTapes i j) = cfg1_init := by
    have hwH : (fun i : Fin 4 => applyWorkMove 0 (vec4 (cSymL hg, HeadMove.right) (cSymL hg, HeadMove.right)
        (cSymL hg, HeadMove.right) (cSymL hg, HeadMove.right) i).2) = vec4 1 1 1 1 := vec4_ext rfl rfl rfl rfl
    have hwT : (fun (i : Fin 4) (j : Nat) => if j = 0 then (vec4 (cSymL hg, HeadMove.right) (cSymL hg, HeadMove.right)
        (cSymL hg, HeadMove.right) (cSymL hg, HeadMove.right) i).1
        else (composeMT F M₂).initCfg.workTapes i j) =
        vec4 (w2Tape F M₂ M₂.initCfg.workTape) (w1Tape F M₂ 0 (fun _ => F.blankSym))
          (bitsTape hg []) (bitsTape hg []) := by
      refine vec4_ext ?_ ?_ ?_ ?_ <;> funext j <;> cases j with
      | zero => rfl
      | succ m =>
          simp only [vec4_0, vec4_1, vec4_2, vec4_3, w2Tape, w1Tape, bitsTape,
            ClockedSpaceTimeTM.initCfg, List.getElem?_nil]
          try simp; rfl
          try rfl
    exact congr (congr (congrArg
      (MultiTapeConfig.mk (cmpSt F M₂ ⟨0, by decide⟩ M₂.initState F.initState 0).val)
      (applyMove_stay_eq x 0)) hwH) hwT
  have hprep := mt_step_run (composeMT F M₂) x (composeMT F M₂).initCfg cfg1_init maxH
    (cmpSt F M₂ ⟨0, by decide⟩ M₂.initState F.initState 0) .stay
    (vec4 (cSymL hg, .right) (cSymL hg, .right) (cSymL hg, .right) (cSymL hg, .right))
    none (Nat.lt_of_lt_of_le (by decide : 0 < 3) (cmpQ_ge3 F M₂)) (by simp [MultiTapeMachine.initCfg])
    hinit0 (fun _ => Nat.zero_le _) (mkCmp_heads_le (by omega) (by omega) (by omega) (by omega)) hcfg0
  have hrun1 := mt_runSteps_seq hprep ⟨hsp_fin, rfl⟩
  let T_b := 1 + (T₂ (L_out n) + 1) * ((T_F n + 1) * (2 * maxH + 4) + 12 * maxH + n + 10)
  have hle_b : 1 + T_fin ≤ T_b := by
    dsimp only [T_b, n]
    have h1 : (tF + 1) * (2 * maxH + 4) ≤ (T_F x.length + 1) * (2 * maxH + 4) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ htF_le)
    have h2 : (tF + 1) * (2 * maxH + 4) + 12 * maxH + x.length + 10 ≤
        (T_F x.length + 1) * (2 * maxH + 4) + 12 * maxH + x.length + 10 := by omega
    exact Nat.add_le_add_left (le_trans hT_fin (Nat.mul_le_mul_left _ h2)) 1
  have hst_fin' : ((composeMT F M₂).runSteps x T_fin cfg1_init).1.state = 1 ∨
      ((composeMT F M₂).runSteps x T_fin cfg1_init).1.state = 2 := hst_fin
  have hacc_fin' : (((composeMT F M₂).runSteps x T_fin cfg1_init).1.state == 1) =
      ((M₂.runSteps (f x) (T₂ (L_out n)) M₂.initCfg).state == M₂.accState) := hacc_fin
  have htail : (∀ s ≤ T_b - (1 + T_fin), ∀ i,
      ((composeMT F M₂).runSteps x s ((composeMT F M₂).runSteps x T_fin cfg1_init).1).1.workHeads i ≤ maxH) ∧
      ((composeMT F M₂).runSteps x (T_b - (1 + T_fin)) ((composeMT F M₂).runSteps x T_fin cfg1_init).1).1 =
        ((composeMT F M₂).runSteps x T_fin cfg1_init).1 :=
    ⟨fun s _ i => by
      rw [mt_runSteps_halted hst_fin', ← hrun1.2]
      exact hrun1.1 (1 + T_fin) le_rfl i,
     by rw [mt_runSteps_halted hst_fin']⟩
  have hfull := mt_runSteps_seq hrun1 htail
  have hTb_eq : 1 + T_fin + (T_b - (1 + T_fin)) = T_b := Nat.add_sub_of_le hle_b
  rw [hTb_eq] at hfull
  refine ⟨hfull.1, ?_, ?_⟩
  · rw [hfull.2]; exact hst_fin'
  · rw [hfull.2, hacc_fin', hacc2_ext]

private theorem log_poly_arg_bound (C D n : Nat) (hC : 1 ≤ C) :
    Nat.log 2 (C * (n + 2) ^ D + 2) + 1 ≤ (Nat.log 2 C + 4 + D) * (Nat.log 2 (n + 2) + 1) := by
  let L := Nat.log 2 (n + 2)
  have h1 : n + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) (n + 2)
  have h2 : (n + 2) ^ D ≤ 2 ^ ((L + 1) * D) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (le_of_lt h1) D
  have h3 : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by decide) C
  have h4 : 1 ≤ (n + 2) ^ D := Nat.one_le_pow D _ (by omega)
  have h5 : C * (n + 2) ^ D + 2 ≤ 3 * C * (n + 2) ^ D := by nlinarith
  have h6 : 3 * C * (n + 2) ^ D < 2 ^ (Nat.log 2 C + 3 + (L + 1) * D) := by
    rw [show Nat.log 2 C + 3 + (L + 1) * D = 2 + (Nat.log 2 C + 1) + (L + 1) * D by omega,
      Nat.pow_add, Nat.pow_add]
    have h4C : 4 * C < 4 * 2 ^ (Nat.log 2 C + 1) := Nat.mul_lt_mul_of_pos_left h3 (by decide)
    have hp : 3 * C * (n + 2) ^ D ≤ 4 * C * 2 ^ ((L + 1) * D) := by
      have : 3 * C ≤ 4 * C := by omega
      exact Nat.mul_le_mul this h2
    have hm : 4 * C * 2 ^ ((L + 1) * D) < 2 ^ 2 * 2 ^ (Nat.log 2 C + 1) * 2 ^ ((L + 1) * D) :=
      Nat.mul_lt_mul_of_pos_right h4C (Nat.one_le_two_pow)
    exact lt_of_le_of_lt hp hm
  have hlog := Nat.log_mono_right (b := 2) (le_of_lt (lt_of_le_of_lt h5 h6))
  rw [Nat.log_pow (by decide)] at hlog
  have hmul : Nat.log 2 C + 3 + (L + 1) * D + 1 ≤ (Nat.log 2 C + 4 + D) * (L + 1) := by
    have : Nat.log 2 C + 4 ≤ (Nat.log 2 C + 4) * (L + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
    nlinarith
  exact le_trans (Nat.succ_le_succ hlog) hmul

private theorem log_transducer_poly_time (Q G c n : Nat) (hG : 0 < G) :
    Q * (n + 2) * (c * (Nat.log 2 (n + 2) + 1) + 1) * G ^ (c * (Nat.log 2 (n + 2) + 1) + 1) ≤
      max c (Q * G * 2 ^ (G * (c + 1)) * (c + 2)) * (n + 2) ^ (G * c + 2) := by
  let C := max c (Q * G * 2 ^ (G * (c + 1)) * (c + 2)); let D := G * c + 2
  have hbase_log : Nat.log 2 (n + 2) + 1 ≤ n + 2 := by have := Nat.log_lt_self (b := 2) (x := n + 2) (by omega); omega
  have hpow2 : 2 ^ (Nat.log 2 (n + 2) + 1) ≤ 2 * (n + 2) := by
    have := Nat.pow_log_le_self 2 (show n + 2 ≠ 0 by omega); rw [Nat.pow_succ, Nat.mul_comm]; omega
  have hg_pow : G ≤ 2 ^ G := by
    have hpg : ∀ u : Nat, u ≤ 2 ^ u := fun u => by
      induction u with | zero => decide | succ u ih => have : 1 ≤ 2 ^ u := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
    exact hpg G
  have hws : G ^ (c * (Nat.log 2 (n + 2) + 1) + 1) ≤ 2 ^ G * 2 ^ (G * c) * (n + 2) ^ (G * c) := by
    have h1 := le_trans (Nat.pow_le_pow_left hg_pow _) (Nat.pow_mul 2 G (c * (Nat.log 2 (n + 2) + 1) + 1)).symm.le
    refine le_trans h1 ?_
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (G * (c * _))), Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [← Nat.mul_assoc, Nat.mul_comm (G * c) (Nat.log 2 (n + 2) + 1), Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hpow2 (G * c)
  have hSlin : c * (Nat.log 2 (n + 2) + 1) + 1 ≤ (c + 1) * (n + 2) := by
    have := Nat.mul_le_mul_left c hbase_log; nlinarith
  have hm1 : Q * (n + 2) * (c * (Nat.log 2 (n + 2) + 1) + 1) ≤ Q * ((c + 1) * (n + 2) ^ 2) :=
    le_trans (Nat.mul_le_mul_left _ hSlin) (le_of_eq (by ring))
  have hcoeff_le : Q * (c + 1) * (2 ^ G * 2 ^ (G * c)) ≤ C := by
    have hbd : 2 ^ G * 2 ^ (G * c) = 2 ^ (G * (c + 1)) := by rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have hc2 : c + 1 ≤ G * (c + 2) := by nlinarith
    have hp1 : Q * (c + 1) * 2 ^ (G * (c + 1)) ≤ Q * G * 2 ^ (G * (c + 1)) * (c + 2) :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Q hc2)) (le_of_eq (by ring))
    rw [hbd]; exact le_trans hp1 (le_max_right _ _)
  have hexp_eq : Q * ((c + 1) * (n + 2) ^ 2) * (2 ^ G * 2 ^ (G * c) * (n + 2) ^ (G * c)) =
      (Q * (c + 1) * (2 ^ G * 2 ^ (G * c))) * (n + 2) ^ D := by
    rw [show D = 2 + G * c by dsimp only [D]; omega, Nat.pow_add]; ring
  calc _ ≤ Q * ((c + 1) * (n + 2) ^ 2) * (2 ^ G * 2 ^ (G * c) * (n + 2) ^ (G * c)) := Nat.mul_le_mul hm1 hws
    _ = _ := hexp_eq
    _ ≤ C * (n + 2) ^ D := Nat.mul_le_mul_right _ hcoeff_le

private theorem cmp_polylog_space_bound {c₁ c₂ Cf Df k n : Nat} (hk : 1 ≤ k) (hCf : 1 ≤ Cf) :
    let Klog := Nat.log 2 Cf + 4 + Df
    let C_S := (c₂ * Klog ^ k + 1) + (c₁ + 2) + (Klog + 1)
    max (c₂ * (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 1) ^ k + 1)
      (max (c₁ * (Nat.log 2 (n + 2) + 1) + 2) (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 2)) ≤
      C_S * (Nat.log 2 (n + 2) + 1) ^ k := by
  intro Klog C_S
  have hlog_pow : (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 1) ^ k ≤ Klog ^ k * (Nat.log 2 (n + 2) + 1) ^ k := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (log_poly_arg_bound Cf Df n hCf) k
  have hpow_ge1 : 1 ≤ (Nat.log 2 (n + 2) + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos _)
  have hlog1 : Nat.log 2 (n + 2) + 1 ≤ (Nat.log 2 (n + 2) + 1) ^ k := Nat.le_self_pow (by omega : k ≠ 0) _
  have ha : c₂ * (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 1) ^ k + 1 ≤
      (c₂ * Klog ^ k + 1) * (Nat.log 2 (n + 2) + 1) ^ k := by
    have hm := Nat.mul_le_mul_left c₂ hlog_pow; nlinarith
  have hb : c₁ * (Nat.log 2 (n + 2) + 1) + 2 ≤ (c₁ + 2) * (Nat.log 2 (n + 2) + 1) ^ k := by
    have hm := Nat.mul_le_mul_left c₁ hlog1; nlinarith
  have hc : Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 2 ≤ (Klog + 1) * (Nat.log 2 (n + 2) + 1) ^ k := by
    have hl := le_trans (log_poly_arg_bound Cf Df n hCf) (Nat.mul_le_mul_left Klog hlog1); nlinarith
  exact max_le (le_trans ha (Nat.mul_le_mul_right _ (by dsimp only [C_S]; omega)))
    (max_le (le_trans hb (Nat.mul_le_mul_right _ (by dsimp only [C_S]; omega)))
      (le_trans hc (Nat.mul_le_mul_right _ (by dsimp only [C_S]; omega))))

/-- **Closure of `ClockedInDSPACEPolyLog k` (`1 ≤ k`) under `ClockedLogSpaceRed`:**
If `L₁ ≤_m^{log} L₂` and `L₂ ∈ DSPACE(log^k n)` for `1 ≤ k`, then `L₁ ∈ DSPACE(log^k n)`. -/
theorem clocked_logSpaceRed_closed_dspace_polylog {k : Nat} (hk : 1 ≤ k) {L₁ L₂ : List Bool → Bool}
    (hred : ClockedLogSpaceRed L₁ L₂) (hL₂ : ClockedInDSPACEPolyLog k L₂) :
    ClockedInDSPACEPolyLog k L₁ := by
  obtain ⟨f, ⟨F, c₁, hF⟩, heq⟩ := hred
  obtain ⟨c₂, M₂, hdec₂⟩ := hL₂
  obtain ⟨Cf, Df, hCf, hLen⟩ := clockedLogSpaceFn_poly_length ⟨F, c₁, hF⟩
  let S₂ := fun m => c₂ * (Nat.log 2 (m + 2) + 1) ^ k
  let T₂ := fun m => M₂.numStates * (m + 2) * (S₂ m + 1) * M₂.numWorkSym ^ (S₂ m + 1)
  have hM₂ : M₂.Decides T₂ S₂ L₂ := @clocked_dspace_time_bound M₂ S₂ L₂ hdec₂
  have hS₂_mono : Monotone S₂ := fun a b hab => Nat.mul_le_mul_left c₂
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right (by omega))) k)
  have hT₂_mono : Monotone T₂ := fun a b hab => by
    refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.succ_le_succ (hS₂_mono hab)))
      (Nat.pow_le_pow_right M₂.blankSym.pos (Nat.succ_le_succ (hS₂_mono hab)))
  let T_F := fun n => F.numStates * (n + 2) * (c₁ * (Nat.log 2 (n + 2) + 1) + 1) *
    F.numWorkSym ^ (c₁ * (Nat.log 2 (n + 2) + 1) + 1)
  have hFt : ∀ x, ∃ t ≤ T_F x.length,
      (∀ s ≤ t, (F.runSteps x s F.initCfg).1.workHead ≤ c₁ * (Nat.log 2 (x.length + 2) + 1)) ∧
      (F.runSteps x t F.initCfg).1.state = F.haltState ∧ (F.runSteps x t F.initCfg).2 = f x :=
    @st_trans_space_time_bound F (fun n => c₁ * (Nat.log 2 (n + 2) + 1)) f hF
  obtain ⟨M, hdecM⟩ := composeMT_decides (L_out := fun n => Cf * (n + 2) ^ Df) hF hFt hM₂ hLen hT₂_mono hS₂_mono
  let Klog := Nat.log 2 Cf + 4 + Df
  let C_out := (c₂ * Klog ^ k + 1) + (c₁ + 2) + (Klog + 1)
  refine ⟨C_out, M, fun x => ?_⟩
  rcases hdecM x with ⟨hsp, hhalt, hout⟩
  refine ⟨_, fun s hs => le_trans (hsp s hs) (cmp_polylog_space_bound hk hCf), hhalt, ?_⟩
  dsimp only at hout; rw [hout, ← heq x]

/-- **Closure of `ClockedInL` under `ClockedLogSpaceRed`:**
If `L₁ ≤_m^{log} L₂` and `L₂ ∈ L`, then `L₁ ∈ L`. -/
theorem clocked_logSpaceRed_closed_L {L₁ L₂ : List Bool → Bool}
    (hred : ClockedLogSpaceRed L₁ L₂) (hL₂ : ClockedInL L₂) : ClockedInL L₁ :=
  clocked_logSpaceRed_closed_dspace_polylog le_rfl hred hL₂

/-- **Closure of `ClockedInSC` under `ClockedLogSpaceRed`:**
If `L₁ ≤_m^{log} L₂` and `L₂ ∈ SC`, then `L₁ ∈ SC`. -/
theorem clocked_logSpaceRed_closed_SC {L₁ L₂ : List Bool → Bool}
    (hred : ClockedLogSpaceRed L₁ L₂) (hL₂ : ClockedInSC L₂) : ClockedInSC L₁ := by
  obtain ⟨f, ⟨F, c₁, hF⟩, heq⟩ := hred
  obtain ⟨c₂, k₂, d₂, M₂, hdec₂⟩ := hL₂
  obtain ⟨Cf, Df, hCf, hLen⟩ := clockedLogSpaceFn_poly_length ⟨F, c₁, hF⟩
  let S₂ := fun m => c₂ * (Nat.log 2 (m + 2) + 1) ^ k₂
  let T₂ := fun m => c₂ * (m + 2) ^ d₂
  have hS₂_mono : Monotone S₂ := fun a b hab => Nat.mul_le_mul_left c₂
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right (by omega))) k₂)
  have hT₂_mono : Monotone T₂ := fun a b hab => Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) d₂)
  let T_F := fun n => F.numStates * (n + 2) * (c₁ * (Nat.log 2 (n + 2) + 1) + 1) *
    F.numWorkSym ^ (c₁ * (Nat.log 2 (n + 2) + 1) + 1)
  have hFt : ∀ x, ∃ t ≤ T_F x.length,
      (∀ s ≤ t, (F.runSteps x s F.initCfg).1.workHead ≤ c₁ * (Nat.log 2 (x.length + 2) + 1)) ∧
      (F.runSteps x t F.initCfg).1.state = F.haltState ∧ (F.runSteps x t F.initCfg).2 = f x :=
    @st_trans_space_time_bound F (fun n => c₁ * (Nat.log 2 (n + 2) + 1)) f hF
  have hcomp := composeMT_decides (L_out := fun n => Cf * (n + 2) ^ Df) hF hFt hdec₂ hLen hT₂_mono hS₂_mono
  let k := max 1 k₂; have hk1 : 1 ≤ k := le_max_left 1 k₂; have hk2 : k₂ ≤ k := le_max_right 1 k₂
  let Klog := Nat.log 2 Cf + 4 + Df
  let C_S := (c₂ * Klog ^ k + 1) + (c₁ + 2) + (Klog + 1)
  let CF := max c₁ (F.numStates * F.numWorkSym * 2 ^ (F.numWorkSym * (c₁ + 1)) * (c₁ + 2))
  let DF := F.numWorkSym * c₁ + 2
  let C_T2 := c₂ * (Cf + 2) ^ d₂ + 1
  let C_step := (CF + 1) * (2 * C_S + 4) + 12 * C_S + 10
  let C_out := max C_S (1 + (C_T2 * C_step + 1) * (4 * C_S + 4))
  let D_out := Df * d₂ + DF + 2 * k
  have hS_log : ∀ n, max (S₂ (Cf * (n + 2) ^ Df) + 1) (max (c₁ * (Nat.log 2 (n + 2) + 1) + 2)
      (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 2)) ≤ C_S * (Nat.log 2 (n + 2) + 1) ^ k := fun n => by
    have hp : S₂ (Cf * (n + 2) ^ Df) ≤ c₂ * (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 1) ^ k :=
      Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right (Nat.succ_pos _) hk2)
    exact le_trans (max_le (le_trans (Nat.add_le_add_right hp 1) (le_max_left _ _))
      (le_max_right _ _)) (cmp_polylog_space_bound hk1 hCf)
  dsimp only at hcomp
  have hL₁_eq : (fun x => L₂ (f x)) = L₁ := funext fun x => (heq x).symm
  rw [hL₁_eq] at hcomp
  have hT_bd : ∀ n, 1 + (1 + (T₂ (Cf * (n + 2) ^ Df) + 1) * ((T_F n + 1) *
      (2 * max (S₂ (Cf * (n + 2) ^ Df) + 1) (max (c₁ * (Nat.log 2 (n + 2) + 1) + 2)
        (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 2)) + 4) +
      12 * max (S₂ (Cf * (n + 2) ^ Df) + 1) (max (c₁ * (Nat.log 2 (n + 2) + 1) + 2)
        (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 2)) + n + 10)) *
      (4 * max (S₂ (Cf * (n + 2) ^ Df) + 1) (max (c₁ * (Nat.log 2 (n + 2) + 1) + 2)
        (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 2)) + 4) ≤ C_out * (n + 2) ^ D_out := fun n => by
    set S_n := max (S₂ (Cf * (n + 2) ^ Df) + 1) (max (c₁ * (Nat.log 2 (n + 2) + 1) + 2)
      (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 2))
    have hl_le : Nat.log 2 (n + 2) + 1 ≤ n + 2 := by have := Nat.log_lt_self (b := 2) (x := n + 2) (by omega); omega
    have hSn_poly : S_n ≤ C_S * (n + 2) ^ k :=
      le_trans (hS_log n) (Nat.mul_le_mul_left C_S (Nat.pow_le_pow_left hl_le k))
    have hpow_k : 1 ≤ (n + 2) ^ k := Nat.one_le_pow k _ (by omega)
    have hpow_DF : 1 ≤ (n + 2) ^ DF := Nat.one_le_pow DF _ (by omega)
    have hpow_D2 : 1 ≤ (n + 2) ^ (Df * d₂) := Nat.one_le_pow _ _ (by omega)
    have hpow_out : 1 ≤ (n + 2) ^ D_out := Nat.one_le_pow _ _ (by omega)
    have hTF : T_F n + 1 ≤ (CF + 1) * (n + 2) ^ DF := by
      have h1 := log_transducer_poly_time F.numStates F.numWorkSym c₁ n F.blankSym.pos
      change T_F n ≤ CF * (n + 2) ^ DF at h1
      nlinarith
    have hS24 : 2 * S_n + 4 ≤ (2 * C_S + 4) * (n + 2) ^ k := by nlinarith
    have h_step : (T_F n + 1) * (2 * S_n + 4) + 12 * S_n + n + 10 ≤ C_step * (n + 2) ^ (DF + k) := by
      have hm1 : (T_F n + 1) * (2 * S_n + 4) ≤ (CF + 1) * (2 * C_S + 4) * (n + 2) ^ (DF + k) := by
        rw [Nat.pow_add]; calc _ ≤ ((CF + 1) * (n + 2) ^ DF) * ((2 * C_S + 4) * (n + 2) ^ k) := Nat.mul_le_mul hTF hS24
          _ = _ := by ring
      have hk_le : (n + 2) ^ k ≤ (n + 2) ^ (DF + k) := Nat.pow_le_pow_right (by omega) (by omega)
      have hn_le : n + 10 ≤ 10 * (n + 2) ^ (DF + k) :=
        le_trans (by omega : n + 10 ≤ 10 * (n + 2)) (Nat.mul_le_mul_left 10
          (le_trans (Nat.le_self_pow (by omega : k ≠ 0) (n + 2)) hk_le))
      have hm2 : 12 * S_n ≤ 12 * C_S * (n + 2) ^ (DF + k) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 12 (le_trans hSn_poly (Nat.mul_le_mul_left C_S hk_le))
      dsimp only [C_step]; nlinarith
    have hT2_poly : c₂ * (Cf * (n + 2) ^ Df + 2) ^ d₂ + 1 ≤ C_T2 * (n + 2) ^ (Df * d₂) := by
      have h1 : Cf * (n + 2) ^ Df + 2 ≤ (Cf + 2) * (n + 2) ^ Df := by
        have : 1 ≤ (n + 2) ^ Df := Nat.one_le_pow Df _ (by omega); nlinarith
      have h2 : (Cf * (n + 2) ^ Df + 2) ^ d₂ ≤ (Cf + 2) ^ d₂ * (n + 2) ^ (Df * d₂) := by
        rw [Nat.pow_mul, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h1 d₂
      dsimp only [C_T2]; have := Nat.mul_le_mul_left c₂ h2; nlinarith
    have hS44 : 4 * S_n + 4 ≤ (4 * C_S + 4) * (n + 2) ^ k := by nlinarith
    have h_mid : 1 + (c₂ * (Cf * (n + 2) ^ Df + 2) ^ d₂ + 1) *
        ((T_F n + 1) * (2 * S_n + 4) + 12 * S_n + n + 10) ≤
        (C_T2 * C_step + 1) * (n + 2) ^ (Df * d₂ + (DF + k)) := by
      have hm := Nat.mul_le_mul hT2_poly h_step
      have hexp : C_T2 * (n + 2) ^ (Df * d₂) * (C_step * (n + 2) ^ (DF + k)) =
          C_T2 * C_step * (n + 2) ^ (Df * d₂ + (DF + k)) := by rw [Nat.pow_add]; ring
      have hp1 : 1 ≤ (n + 2) ^ (Df * d₂ + (DF + k)) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h_tot : 1 + (1 + (c₂ * (Cf * (n + 2) ^ Df + 2) ^ d₂ + 1) *
        ((T_F n + 1) * (2 * S_n + 4) + 12 * S_n + n + 10)) * (4 * S_n + 4) ≤
        (1 + (C_T2 * C_step + 1) * (4 * C_S + 4)) * (n + 2) ^ D_out := by
      have hm := Nat.mul_le_mul h_mid hS44
      have hexp : (C_T2 * C_step + 1) * (n + 2) ^ (Df * d₂ + (DF + k)) * ((4 * C_S + 4) * (n + 2) ^ k) =
          (C_T2 * C_step + 1) * (4 * C_S + 4) * (n + 2) ^ D_out := by
        rw [show D_out = Df * d₂ + (DF + k) + k by dsimp only [D_out]; omega, Nat.pow_add]; ring
      nlinarith
    exact le_trans h_tot (Nat.mul_le_mul_right _ (le_max_right _ _))
  exact ⟨C_out, k, D_out, clocked_dtime_space_mono hT_bd
    (fun n => le_trans (hS_log n) (Nat.mul_le_mul_right _ (le_max_left _ _))) hcomp⟩

/-- **Closure of `ClockedInP_SpaceTime` under `ClockedLogSpaceRed`:**
If `L₁ ≤_m^{log} L₂` and `L₂ ∈ DTIME_SPACE(poly, poly)`, then `L₁ ∈ DTIME_SPACE(poly, poly)`. -/
theorem clocked_logSpaceRed_closed_P_SpaceTime {L₁ L₂ : List Bool → Bool}
    (hred : ClockedLogSpaceRed L₁ L₂) (hL₂ : ClockedInP_SpaceTime L₂) :
    ClockedInP_SpaceTime L₁ := by
  obtain ⟨f, ⟨F, c₁, hF⟩, heq⟩ := hred
  obtain ⟨c₂, d₂, M₂, hdec₂⟩ := hL₂
  obtain ⟨Cf, Df, hCf, hLen⟩ := clockedLogSpaceFn_poly_length ⟨F, c₁, hF⟩
  let S₂ := fun m => c₂ * (m + 2) ^ d₂
  let T₂ := fun m => c₂ * (m + 2) ^ d₂
  have hS₂_mono : Monotone S₂ := fun a b hab => Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) d₂)
  let T_F := fun n => F.numStates * (n + 2) * (c₁ * (Nat.log 2 (n + 2) + 1) + 1) *
    F.numWorkSym ^ (c₁ * (Nat.log 2 (n + 2) + 1) + 1)
  have hFt : ∀ x, ∃ t ≤ T_F x.length,
      (∀ s ≤ t, (F.runSteps x s F.initCfg).1.workHead ≤ c₁ * (Nat.log 2 (x.length + 2) + 1)) ∧
      (F.runSteps x t F.initCfg).1.state = F.haltState ∧ (F.runSteps x t F.initCfg).2 = f x :=
    @st_trans_space_time_bound F (fun n => c₁ * (Nat.log 2 (n + 2) + 1)) f hF
  have hcomp := composeMT_decides (L_out := fun n => Cf * (n + 2) ^ Df) hF hFt hdec₂ hLen hS₂_mono hS₂_mono
  let Klog := Nat.log 2 Cf + 4 + Df
  let C_S := c₂ * (Cf + 2) ^ d₂ + 1 + (c₁ + 2) + (Klog + 1)
  let D_S := max 1 (Df * d₂)
  let CF := max c₁ (F.numStates * F.numWorkSym * 2 ^ (F.numWorkSym * (c₁ + 1)) * (c₁ + 2))
  let DF := F.numWorkSym * c₁ + 2
  let C_T2 := c₂ * (Cf + 2) ^ d₂ + 1
  let C_step := (CF + 1) * (2 * C_S + 4) + 12 * C_S + 10
  let C_out := max C_S (1 + (C_T2 * C_step + 1) * (4 * C_S + 4))
  let D_out := Df * d₂ + DF + 2 * D_S
  have hS_bd : ∀ n, max (S₂ (Cf * (n + 2) ^ Df) + 1) (max (c₁ * (Nat.log 2 (n + 2) + 1) + 2)
      (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 2)) ≤ C_S * (n + 2) ^ D_S := fun n => by
    have hpow_DS : 1 ≤ (n + 2) ^ D_S := Nat.one_le_pow _ _ (by omega)
    have hl_le : Nat.log 2 (n + 2) + 1 ≤ (n + 2) ^ D_S :=
      le_trans (by have := Nat.log_lt_self (b := 2) (x := n + 2) (by omega); omega)
        (Nat.le_self_pow (by dsimp only [D_S]; omega) (n + 2))
    have ha : S₂ (Cf * (n + 2) ^ Df) + 1 ≤ (c₂ * (Cf + 2) ^ d₂ + 1) * (n + 2) ^ D_S := by
      have h1 : Cf * (n + 2) ^ Df + 2 ≤ (Cf + 2) * (n + 2) ^ Df := by
        have : 1 ≤ (n + 2) ^ Df := Nat.one_le_pow Df _ (by omega); nlinarith
      have h2 : (Cf * (n + 2) ^ Df + 2) ^ d₂ ≤ (Cf + 2) ^ d₂ * (n + 2) ^ (Df * d₂) := by
        rw [Nat.pow_mul, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h1 d₂
      have h3 : (n + 2) ^ (Df * d₂) ≤ (n + 2) ^ D_S := Nat.pow_le_pow_right (by omega) (le_max_right 1 _)
      have h4 := Nat.mul_le_mul_left (c₂ * (Cf + 2) ^ d₂) h3
      have h5 := Nat.mul_le_mul_left c₂ h2
      dsimp only [S₂]; nlinarith
    have hb : c₁ * (Nat.log 2 (n + 2) + 1) + 2 ≤ (c₁ + 2) * (n + 2) ^ D_S := by
      have := Nat.mul_le_mul_left c₁ hl_le; nlinarith
    have hc : Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 2 ≤ (Klog + 1) * (n + 2) ^ D_S := by
      have := le_trans (log_poly_arg_bound Cf Df n hCf) (Nat.mul_le_mul_left Klog hl_le); nlinarith
    exact max_le (le_trans ha (Nat.mul_le_mul_right _ (by dsimp only [C_S]; omega)))
      (max_le (le_trans hb (Nat.mul_le_mul_right _ (by dsimp only [C_S]; omega)))
        (le_trans hc (Nat.mul_le_mul_right _ (by dsimp only [C_S]; omega))))
  dsimp only at hcomp
  have hL₁_eq : (fun x => L₂ (f x)) = L₁ := funext fun x => (heq x).symm
  rw [hL₁_eq] at hcomp
  have hT_bd : ∀ n, 1 + (1 + (T₂ (Cf * (n + 2) ^ Df) + 1) * ((T_F n + 1) *
      (2 * max (S₂ (Cf * (n + 2) ^ Df) + 1) (max (c₁ * (Nat.log 2 (n + 2) + 1) + 2)
        (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 2)) + 4) +
      12 * max (S₂ (Cf * (n + 2) ^ Df) + 1) (max (c₁ * (Nat.log 2 (n + 2) + 1) + 2)
        (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 2)) + n + 10)) *
      (4 * max (S₂ (Cf * (n + 2) ^ Df) + 1) (max (c₁ * (Nat.log 2 (n + 2) + 1) + 2)
        (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 2)) + 4) ≤ C_out * (n + 2) ^ D_out := fun n => by
    set S_n := max (S₂ (Cf * (n + 2) ^ Df) + 1) (max (c₁ * (Nat.log 2 (n + 2) + 1) + 2)
      (Nat.log 2 (Cf * (n + 2) ^ Df + 2) + 2))
    have hSn_poly : S_n ≤ C_S * (n + 2) ^ D_S := hS_bd n
    have hpow_DS : 1 ≤ (n + 2) ^ D_S := Nat.one_le_pow _ _ (by omega)
    have hpow_DF : 1 ≤ (n + 2) ^ DF := Nat.one_le_pow _ _ (by omega)
    have hpow_D2 : 1 ≤ (n + 2) ^ (Df * d₂) := Nat.one_le_pow _ _ (by omega)
    have hpow_out : 1 ≤ (n + 2) ^ D_out := Nat.one_le_pow _ _ (by omega)
    have hTF : T_F n + 1 ≤ (CF + 1) * (n + 2) ^ DF := by
      have h1 := log_transducer_poly_time F.numStates F.numWorkSym c₁ n F.blankSym.pos
      change T_F n ≤ CF * (n + 2) ^ DF at h1
      nlinarith
    have hS24 : 2 * S_n + 4 ≤ (2 * C_S + 4) * (n + 2) ^ D_S := by nlinarith
    have h_step : (T_F n + 1) * (2 * S_n + 4) + 12 * S_n + n + 10 ≤ C_step * (n + 2) ^ (DF + D_S) := by
      have hm1 : (T_F n + 1) * (2 * S_n + 4) ≤ (CF + 1) * (2 * C_S + 4) * (n + 2) ^ (DF + D_S) := by
        rw [Nat.pow_add]
        calc
          _ ≤ ((CF + 1) * (n + 2) ^ DF) * ((2 * C_S + 4) * (n + 2) ^ D_S) :=
            Nat.mul_le_mul hTF hS24
          _ = _ := by ring
      have hk_le : (n + 2) ^ D_S ≤ (n + 2) ^ (DF + D_S) := Nat.pow_le_pow_right (by omega) (by omega)
      have hn_le : n + 10 ≤ 10 * (n + 2) ^ (DF + D_S) :=
        le_trans (by omega : n + 10 ≤ 10 * (n + 2)) (Nat.mul_le_mul_left 10
          (le_trans (Nat.le_self_pow (by dsimp only [D_S]; omega) (n + 2)) hk_le))
      have hm2 : 12 * S_n ≤ 12 * C_S * (n + 2) ^ (DF + D_S) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 12 (le_trans hSn_poly (Nat.mul_le_mul_left C_S hk_le))
      dsimp only [C_step]; nlinarith
    have hT2_poly : T₂ (Cf * (n + 2) ^ Df) + 1 ≤ C_T2 * (n + 2) ^ (Df * d₂) := by
      have h1 : Cf * (n + 2) ^ Df + 2 ≤ (Cf + 2) * (n + 2) ^ Df := by
        have : 1 ≤ (n + 2) ^ Df := Nat.one_le_pow Df _ (by omega); nlinarith
      have h2 : (Cf * (n + 2) ^ Df + 2) ^ d₂ ≤ (Cf + 2) ^ d₂ * (n + 2) ^ (Df * d₂) := by
        rw [Nat.pow_mul, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h1 d₂
      dsimp only [C_T2, T₂]; have := Nat.mul_le_mul_left c₂ h2; nlinarith
    have hS44 : 4 * S_n + 4 ≤ (4 * C_S + 4) * (n + 2) ^ D_S := by nlinarith
    have h_mid : 1 + (T₂ (Cf * (n + 2) ^ Df) + 1) *
        ((T_F n + 1) * (2 * S_n + 4) + 12 * S_n + n + 10) ≤
        (C_T2 * C_step + 1) * (n + 2) ^ (Df * d₂ + (DF + D_S)) := by
      have hm := Nat.mul_le_mul hT2_poly h_step
      have hexp : C_T2 * (n + 2) ^ (Df * d₂) * (C_step * (n + 2) ^ (DF + D_S)) =
          C_T2 * C_step * (n + 2) ^ (Df * d₂ + (DF + D_S)) := by rw [Nat.pow_add]; ring
      have hp1 : 1 ≤ (n + 2) ^ (Df * d₂ + (DF + D_S)) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h_tot : 1 + (1 + (T₂ (Cf * (n + 2) ^ Df) + 1) *
        ((T_F n + 1) * (2 * S_n + 4) + 12 * S_n + n + 10)) * (4 * S_n + 4) ≤
        (1 + (C_T2 * C_step + 1) * (4 * C_S + 4)) * (n + 2) ^ D_out := by
      have hm := Nat.mul_le_mul h_mid hS44
      have hexp : (C_T2 * C_step + 1) * (n + 2) ^ (Df * d₂ + (DF + D_S)) * ((4 * C_S + 4) * (n + 2) ^ D_S) =
          (C_T2 * C_step + 1) * (4 * C_S + 4) * (n + 2) ^ D_out := by
        rw [show D_out = Df * d₂ + (DF + D_S) + D_S by dsimp only [D_out]; omega, Nat.pow_add]; ring
      nlinarith
    exact le_trans h_tot (Nat.mul_le_mul_right _ (le_max_right _ _))
  exact ⟨C_out, D_out, clocked_dtime_space_mono hT_bd
    (fun n => le_trans (hS_bd n) (Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (by omega) (by dsimp only [D_out]; omega)))) hcomp⟩

end TransducerCompositionClosures

/-! ## Section 2: Bit-Sliced `O(log n)`-Space Reduction & Cook (1974) Flagships -/

section Cook74StToPathSystemBase

/-- Bit width of `bin (n + 1)` (at least `1`). -/
def tsLogLen (n : Nat) : Nat := Nat.log 2 (n + 1) + 1

/-- Uniform `O(log n)` field width `W(c, d, n) = c + (d + 1) * (tsLogLen n + 1) + 4`
dominating both `c * (n + 2) ^ d + 2` and `n + 2`. -/
def tsWidth (c d n : Nat) : Nat := c + (d + 1) * (tsLogLen n + 1) + 4

/-- Constant bit width needed to encode control states of `M`. -/
def tsQBits (M : ClockedSpaceTimeTM) : Nat := Nat.log 2 M.numStates + 1

/-- Constant bit width needed to encode work-tape symbols of `M`. -/
def tsABits (M : ClockedSpaceTimeTM) : Nat := Nat.log 2 M.numWorkSym + 1

/-- Total bit width of a packed node in `stToPathSystem M c d x`. -/
def tsNodeBits (M : ClockedSpaceTimeTM) (c d n : Nat) : Nat :=
  1 + 3 * tsWidth c d n + tsQBits M + tsABits M

/-- Exact power-of-two node count `2 ^ tsNodeBits M c d n` of `stToPathSystem M c d x`. -/
def tsNumNodes (M : ClockedSpaceTimeTM) (c d n : Nat) : Nat :=
  2 ^ tsNodeBits M c d n

/-- Dominance bounds showing `5 ≤ tsWidth c d n` and `c * (n + 2)^d + 2 ≤ 2 ^ tsWidth c d n`. -/
theorem ts_width_bounds (c d n : Nat) :
    5 ≤ tsWidth c d n ∧ n + 2 ≤ 2 ^ tsWidth c d n ∧
      c * (n + 2) ^ d + 2 ≤ 2 ^ tsWidth c d n := by
  have hlog : n + 1 < 2 ^ tsLogLen n := Nat.lt_pow_succ_log_self (by decide) (n + 1)
  have hn2_le : n + 2 ≤ 2 ^ (tsLogLen n + 1) := by
    cases n with
    | zero => dsimp only [tsLogLen]; decide
    | succ k =>
        have h1 : 2 ^ tsLogLen (k + 1) ≤ 2 ^ (tsLogLen (k + 1) + 1) :=
          Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
        omega
  have hc_pow : c + 1 ≤ 2 ^ c := by
    induction c with | zero => decide | succ k ih => rw [Nat.pow_succ]; omega
  have hpow_d : (n + 2) ^ d ≤ 2 ^ (d * (tsLogLen n + 1)) := by
    rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left hn2_le d
  have hmul : c * (n + 2) ^ d ≤ 2 ^ (c + d * (tsLogLen n + 1)) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul (by omega) hpow_d
  have hW_ge1 : c + d * (tsLogLen n + 1) + 2 ≤ tsWidth c d n := by
    dsimp only [tsWidth]; nlinarith
  have hW_ge2 : tsLogLen n + 1 + 2 ≤ tsWidth c d n := by
    have hmul1 : tsLogLen n + 1 ≤ (d + 1) * (tsLogLen n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
    dsimp only [tsWidth]; omega
  have hpow2 : 2 ^ (c + d * (tsLogLen n + 1)) + 2 ≤ 2 ^ tsWidth c d n := by
    have h1 : 1 ≤ 2 ^ (c + d * (tsLogLen n + 1)) := Nat.one_le_two_pow
    have h2 : 2 ^ (c + d * (tsLogLen n + 1) + 2) ≤ 2 ^ tsWidth c d n :=
      Nat.pow_le_pow_right (by decide) hW_ge1
    rw [Nat.pow_succ, Nat.pow_succ] at h2; omega
  have hpowN : 2 ^ (tsLogLen n + 1) ≤ 2 ^ tsWidth c d n :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h1d : 1 ≤ (d + 1) * (tsLogLen n + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  refine ⟨by dsimp only [tsWidth]; omega,
    le_trans hn2_le hpowN, le_trans (Nat.add_le_add_right hmul 2) hpow2⟩

/-- Pack `(kind, f0, f1, f2, q, a)` LSB-first into `tsNumNodes M c d n`. -/
def tsPackNode (M : ClockedSpaceTimeTM) (c d n : Nat)
    (kind : Bool) (f0 f1 f2 q a : Nat) : Nat :=
  let W := tsWidth c d n
  let kQ := tsQBits M
  (if kind then 1 else 0) + 2 * (f0 + 2 ^ W * (f1 + 2 ^ W * (f2 + 2 ^ W * (q + 2 ^ kQ * a))))

private theorem tsPackNode_lt {M : ClockedSpaceTimeTM} {c d n : Nat}
    {kind : Bool} {f0 f1 f2 q a : Nat}
    (hf0 : f0 < 2 ^ tsWidth c d n) (hf1 : f1 < 2 ^ tsWidth c d n)
    (hf2 : f2 < 2 ^ tsWidth c d n) (hq : q < 2 ^ tsQBits M) (ha : a < 2 ^ tsABits M) :
    tsPackNode M c d n kind f0 f1 f2 q a < tsNumNodes M c d n := by
  dsimp only [tsPackNode, tsNumNodes, tsNodeBits]
  set W := tsWidth c d n; set kQ := tsQBits M; set kG := tsABits M
  have hp1 : q + 2 ^ kQ * a < 2 ^ kQ * 2 ^ kG := by
    have : 2 ^ kQ * a + 2 ^ kQ ≤ 2 ^ kQ * 2 ^ kG := by rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ ha
    omega
  have hp2 : f2 + 2 ^ W * (q + 2 ^ kQ * a) < 2 ^ W * (2 ^ kQ * 2 ^ kG) := by
    have : 2 ^ W * (q + 2 ^ kQ * a) + 2 ^ W ≤ 2 ^ W * (2 ^ kQ * 2 ^ kG) := by
      rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ hp1
    omega
  have hp3 : f1 + 2 ^ W * (f2 + 2 ^ W * (q + 2 ^ kQ * a)) < 2 ^ W * (2 ^ W * (2 ^ kQ * 2 ^ kG)) := by
    have : 2 ^ W * (f2 + 2 ^ W * (q + 2 ^ kQ * a)) + 2 ^ W ≤ 2 ^ W * (2 ^ W * (2 ^ kQ * 2 ^ kG)) := by
      rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ hp2
    omega
  have hp4 : f0 + 2 ^ W * (f1 + 2 ^ W * (f2 + 2 ^ W * (q + 2 ^ kQ * a))) <
      2 ^ W * (2 ^ W * (2 ^ W * (2 ^ kQ * 2 ^ kG))) := by
    have : 2 ^ W * (f1 + 2 ^ W * (f2 + 2 ^ W * (q + 2 ^ kQ * a))) + 2 ^ W ≤
        2 ^ W * (2 ^ W * (2 ^ W * (2 ^ kQ * 2 ^ kG))) := by
      rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ hp3
    omega
  have hk : (if kind then 1 else 0) < 2 := by cases kind <;> decide
  have hexp : 2 * (2 ^ W * (2 ^ W * (2 ^ W * (2 ^ kQ * 2 ^ kG)))) = 2 ^ (1 + 3 * W + kQ + kG) := by
    rw [show 1 + 3 * W + kQ + kG = 1 + (W + (W + (W + (kQ + kG)))) by omega]
    simp only [Nat.pow_add, Nat.pow_one]
  omega

/-- Extract `kind` bit (`bit 0`) from node `u`. -/
def tsKind (u : Nat) : Bool := decide (u % 2 = 1)
/-- Extract `[f0]` field (`bits 1 .. W`) from node `u`. -/
def tsF0 (W u : Nat) : Nat := (u / 2) % 2 ^ W
/-- Extract `[f1]` field (`bits W + 1 .. 2W`) from node `u`. -/
def tsF1 (W u : Nat) : Nat := (u / 2 ^ (1 + W)) % 2 ^ W
/-- Extract `[f2]` field (`bits 2W + 1 .. 3W`) from node `u`. -/
def tsF2 (W u : Nat) : Nat := (u / 2 ^ (1 + 2 * W)) % 2 ^ W
/-- Extract `[q]` field from node `u`. -/
def tsQ (M : ClockedSpaceTimeTM) (W u : Nat) : Nat := (u / 2 ^ (1 + 3 * W)) % 2 ^ tsQBits M
/-- Extract `[a]` field from node `u`. -/
def tsA (M : ClockedSpaceTimeTM) (W u : Nat) : Nat :=
  (u / 2 ^ (1 + 3 * W + tsQBits M)) % 2 ^ tsABits M

private theorem tsPackNode_fields {M : ClockedSpaceTimeTM} {c d n : Nat}
    {kind : Bool} {f0 f1 f2 q a : Nat}
    (hf0 : f0 < 2 ^ tsWidth c d n) (hf1 : f1 < 2 ^ tsWidth c d n)
    (hf2 : f2 < 2 ^ tsWidth c d n) (hq : q < 2 ^ tsQBits M) (ha : a < 2 ^ tsABits M) :
    let u := tsPackNode M c d n kind f0 f1 f2 q a
    let W := tsWidth c d n
    tsKind u = kind ∧ tsF0 W u = f0 ∧ tsF1 W u = f1 ∧ tsF2 W u = f2 ∧
      tsQ M W u = q ∧ tsA M W u = a := by
  dsimp only [tsPackNode, tsKind, tsF0, tsF1, tsF2, tsQ, tsA]
  set W := tsWidth c d n; set kQ := tsQBits M; set kG := tsABits M
  set k_v := if kind then 1 else 0
  have hk_lt : k_v < 2 := by dsimp only [k_v]; cases kind <;> decide
  set R3 := q + 2 ^ kQ * a; set R2 := f2 + 2 ^ W * R3; set R1 := f1 + 2 ^ W * R2; set R0 := f0 + 2 ^ W * R1
  have hd0 : (k_v + 2 * R0) / 2 = R0 := by omega
  have hm0 : (k_v + 2 * R0) % 2 = k_v := by omega
  have hkd : decide (k_v = 1) = kind := by dsimp only [k_v]; cases kind <;> decide
  have hd1 : (k_v + 2 * R0) / 2 ^ (1 + W) = R1 := by
    rw [Nat.pow_add, Nat.pow_one, ← Nat.div_div_eq_div_mul, hd0]
    dsimp only [R0]
    rw [Nat.add_comm f0 _, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hf0, Nat.add_zero]
  have hd2 : (k_v + 2 * R0) / 2 ^ (1 + 2 * W) = R2 := by
    rw [show 1 + 2 * W = 1 + W + W by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hd1]
    dsimp only [R1]
    rw [Nat.add_comm f1 _, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hf1, Nat.add_zero]
  have hd3 : (k_v + 2 * R0) / 2 ^ (1 + 3 * W) = R3 := by
    rw [show 1 + 3 * W = 1 + 2 * W + W by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hd2]
    dsimp only [R2]
    rw [Nat.add_comm f2 _, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hf2, Nat.add_zero]
  have hd4 : (k_v + 2 * R0) / 2 ^ (1 + 3 * W + kQ) = a := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hd3]
    dsimp only [R3]; rw [Nat.add_comm q _, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hq, Nat.add_zero]
  refine ⟨by rw [hm0, hkd], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd0]; dsimp only [R0]; rw [Nat.add_comm f0 _, Nat.mul_add_mod, Nat.mod_eq_of_lt hf0]
  · rw [hd1]; dsimp only [R1]; rw [Nat.add_comm f1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt hf1]
  · rw [hd2]; dsimp only [R2]; rw [Nat.add_comm f2 _, Nat.mul_add_mod, Nat.mod_eq_of_lt hf2]
  · rw [hd3]; dsimp only [R3]; rw [Nat.add_comm q _, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  · rw [hd4]; exact Nat.mod_eq_of_lt ha

/-- Boolean test checking whether node `u` is a source (axiom) of `stToPathSystem M c d x`. -/
def tsSourcePred (M : ClockedSpaceTimeTM) (W u : Nat) : Bool :=
  let kind := tsKind u; let f0 := tsF0 W u; let f1 := tsF1 W u; let f2 := tsF2 W u
  let q := tsQ M W u; let a := tsA M W u
  ((!kind) && (f0 == 0) && (f1 == 0) && (q == 0) && (a == M.blankSym.val)) ||
  (kind && (f0 == 0) && (f1 == 0) && (f2 == 0) && (q == M.initState.val) && (a == 0))

/-- Boolean test checking whether node `u` is a target of `stToPathSystem M c d x`. -/
def tsTargetPred (M : ClockedSpaceTimeTM) (W u : Nat) : Bool :=
  tsKind u && (tsF0 W u == 2 ^ W - 1) && (tsQ M W u == M.accState.val) && (tsA M W u == 0)

/-- Boolean admissibility relation `R u v w` computed directly from node bit-fields and
`readInput x (tsF1 W u)`. -/
def tsRelPred (M : ClockedSpaceTimeTM) (W : Nat) (x : List Bool) (u v w : Nat) : Bool :=
  let kindU := tsKind u; let kindV := tsKind v; let kindW := tsKind w
  let f0U := tsF0 W u; let f0V := tsF0 W v; let f0W := tsF0 W w
  let f1U := tsF1 W u; let f1V := tsF1 W v; let f1W := tsF1 W w
  let f2U := tsF2 W u; let f2V := tsF2 W v; let f2W := tsF2 W w
  let qU := tsQ M W u; let qV := tsQ M W v; let qW := tsQ M W w
  let aU := tsA M W u; let aV := tsA M W v; let aW := tsA M W w
  if hqU : qU < M.numStates then
    if haV : aV < M.numWorkSym then
      let baseOK := kindU && (!kindV) && (aU == 0) && (f1V == 0) && (qV == 0) &&
        (f0V == f0U) && (f0W == f0U + 1) && (f0U < 2 ^ W - 1) && (f1U ≤ x.length + 1)
      if baseOK then
        let qF : Fin M.numStates := ⟨qU, hqU⟩
        let aF : Fin M.numWorkSym := ⟨aV, haV⟩
        if M.haltedState qF then
          if kindW then
            (aW == 0) && (qW == qU) && (f1W == f1U) && (f2W == f2U) && (f2V == f2U)
          else
            (f1W == 0) && (qW == 0) && (f2W == f2V) && (aW == aV)
        else
          let res := M.delta qF (readInput x f1U) aF
          if kindW then
            (f2V == f2U) && (aW == 0) && (qW == res.1.val) &&
            (f1W == applyMove x.length f1U res.2.1) && (f2W == applyWorkMove f2U res.2.2.2)
          else
            (f1W == 0) && (qW == 0) && (f2W == f2V) &&
            (if f2V == f2U then aW == res.2.2.1.val else aW == aV)
      else false
    else false
  else false

/-- Cook's (1974) uniform bit-sliced path-system reduction `stToPathSystem M c d x` for a
`ClockedSpaceTimeTM` running in time/space `c * (n + 2) ^ d`. -/
def stToPathSystem (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool) :
    PathSystem (tsNumNodes M c d x.length) where
  S := Finset.univ.filter fun u => tsSourcePred M (tsWidth c d x.length) u.val = true
  T := Finset.univ.filter fun u => tsTargetPred M (tsWidth c d x.length) u.val = true
  R u v w := tsRelPred M (tsWidth c d x.length) x u.val v.val w.val

private theorem ts_q_lt_pow (M : ClockedSpaceTimeTM) (q : Fin M.numStates) : q.val < 2 ^ tsQBits M :=
  lt_trans q.isLt (Nat.lt_pow_succ_log_self (by decide) M.numStates)

private theorem ts_a_lt_pow (M : ClockedSpaceTimeTM) (a : Fin M.numWorkSym) : a.val < 2 ^ tsABits M :=
  lt_trans a.isLt (Nat.lt_pow_succ_log_self (by decide) M.numWorkSym)

private theorem stToPathSystem_sound (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool)
    (_hSp : ∀ t ≤ c * (x.length + 2) ^ d, (M.runSteps x t M.initCfg).workHead ≤ c * (x.length + 2) ^ d)
    (hHalt : M.haltedState (M.runSteps x (c * (x.length + 2) ^ d) M.initCfg).state = true) :
    ∀ u : Fin (tsNumNodes M c d x.length),
      Admissible (stToPathSystem M c d x) u →
        let W := tsWidth c d x.length
        let t := tsF0 W u.val
        let cfg := M.runSteps x t M.initCfg
        (tsKind u.val = true → tsA M W u.val = 0 ∧
          tsF1 W u.val = cfg.inHead ∧ tsF2 W u.val = cfg.workHead ∧ tsQ M W u.val = cfg.state.val) ∧
        (tsKind u.val = false → tsF1 W u.val = 0 ∧ tsQ M W u.val = 0 ∧
          tsA M W u.val = (cfg.workTape (tsF2 W u.val)).val) := by
  have hb := ts_width_bounds c d x.length
  set W := tsWidth c d x.length
  have hStepInv : ∀ t, M.runSteps x t M.initCfg =
      M.runSteps x (min t (c * (x.length + 2) ^ d)) M.initCfg := fun t => by
    by_cases ht : t ≤ c * (x.length + 2) ^ d
    · simp [Nat.min_eq_left ht]
    · simp only [Nat.min_eq_right (by omega : c * (x.length + 2) ^ d ≤ t)]
      exact st_halted_mono (by omega : c * (x.length + 2) ^ d ≤ t) hHalt
  intro u hu; induction hu with
  | source hs =>
      simp only [stToPathSystem, Finset.mem_filter, Finset.mem_univ, true_and, tsSourcePred,
        Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hs
      rcases hs with ⟨⟨⟨⟨hk, hf0⟩, hf1⟩, hq⟩, ha⟩ | ⟨⟨⟨⟨⟨hk, hf0⟩, hf1⟩, hf2⟩, hq⟩, ha⟩
      · refine ⟨(fun h => by rw [hk] at h; cases h), fun _ => ?_⟩
        rw [hf0]; exact ⟨hf1, hq, ha⟩
      · refine ⟨fun _ => ?_, (fun h => by rw [hk] at h; cases h)⟩
        rw [hf0]; exact ⟨ha, hf1, hf2, hq⟩
  | @rule u v w _ _ hR ihu ihv =>
      change tsRelPred M W x u.val v.val w.val = true at hR
      unfold tsRelPred at hR; dsimp only at hR
      by_cases hqU : tsQ M W u.val < M.numStates
      swap; · simp only [hqU, ↓reduceDIte, Bool.false_eq_true] at hR
      by_cases haV : tsA M W v.val < M.numWorkSym
      swap; · simp only [hqU, haV, ↓reduceDIte, Bool.false_eq_true] at hR
      simp only [hqU, haV, ↓reduceDIte] at hR
      by_cases hbase : (tsKind u.val && (!tsKind v.val) && (tsA M W u.val == 0) &&
          (tsF1 W v.val == 0) && (tsQ M W v.val == 0) && (tsF0 W v.val == tsF0 W u.val) &&
          (tsF0 W w.val == tsF0 W u.val + 1) && decide (tsF0 W u.val < 2 ^ W - 1) &&
          decide (tsF1 W u.val ≤ x.length + 1)) = true
      swap; · simp only [hbase, Bool.false_eq_true, ↓reduceIte] at hR
      simp only [hbase, ↓reduceIte] at hR
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbase
      rcases hbase with ⟨⟨⟨⟨⟨⟨⟨⟨hkU, hkV_not⟩, haU⟩, hf1V⟩, hqV⟩, hf0V⟩, hf0W⟩, hltW⟩, _⟩
      have hkV : tsKind v.val = false := by cases hkv : tsKind v.val; rfl; simp [hkv] at hkV_not
      obtain ⟨_, hf1U, hf2U, hqU_eq⟩ := ihu.1 hkU
      obtain ⟨_, _, haV_eq⟩ := ihv.2 hkV
      rw [hf0V] at haV_eq
      set t := tsF0 W u.val; set cfg := M.runSteps x t M.initCfg
      have hqF_eq : (⟨tsQ M W u.val, hqU⟩ : Fin M.numStates) = cfg.state := Fin.ext hqU_eq
      have hsucc : M.runSteps x (tsF0 W w.val) M.initCfg = M.stepCfg x cfg := by
        rw [hf0W, st_runSteps_add M x t 1 M.initCfg]; rfl
      cases hH : M.haltedState (⟨tsQ M W u.val, hqU⟩ : Fin M.numStates)
      · have hHcf : M.haltedState cfg.state = false := by rw [← hqF_eq]; exact hH
        simp only [hH, Bool.false_eq_true, ↓reduceIte] at hR
        by_cases hkW : tsKind w.val = true
        · simp only [hkW, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hR
          rcases hR with ⟨⟨⟨⟨hf2UV, haW⟩, hqW⟩, hf1W⟩, hf2W⟩
          have haF_eq : (⟨tsA M W v.val, haV⟩ : Fin M.numWorkSym) = cfg.workTape cfg.workHead :=
            Fin.ext (haV_eq.trans (by rw [hf2UV, hf2U]))
          have hstep : M.stepCfg x cfg =
              let res := M.delta cfg.state (readInput x cfg.inHead) (cfg.workTape cfg.workHead)
              { state := res.1, inHead := applyMove x.length cfg.inHead res.2.1,
                workHead := applyWorkMove cfg.workHead res.2.2.2,
                workTape := fun i => if i = cfg.workHead then res.2.2.1 else cfg.workTape i } := by
            dsimp only [ClockedSpaceTimeTM.stepCfg]; simp [hHcf]
          refine ⟨fun _ => ?_, (fun h => by rw [hkW] at h; cases h)⟩
          rw [hsucc, hstep]; dsimp only
          rw [← hqF_eq, ← hf1U, ← haF_eq, ← hf2U]
          exact ⟨haW, hf1W, hf2W, hqW⟩
        · have hkWf : tsKind w.val = false := Bool.eq_false_iff.mpr hkW
          simp only [hkWf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hR
          rcases hR with ⟨⟨⟨hf1W, hqW⟩, hf2W⟩, haW⟩
          have hstep : M.stepCfg x cfg =
              let res := M.delta cfg.state (readInput x cfg.inHead) (cfg.workTape cfg.workHead)
              { state := res.1, inHead := applyMove x.length cfg.inHead res.2.1,
                workHead := applyWorkMove cfg.workHead res.2.2.2,
                workTape := fun i => if i = cfg.workHead then res.2.2.1 else cfg.workTape i } := by
            dsimp only [ClockedSpaceTimeTM.stepCfg]; simp [hHcf]
          refine ⟨(fun h => by rw [hkWf] at h; cases h), fun _ => ?_⟩
          rw [hsucc, hstep, hf2W]; dsimp only
          by_cases heq : tsF2 W v.val = tsF2 W u.val
          · have haF_eq : (⟨tsA M W v.val, haV⟩ : Fin M.numWorkSym) = cfg.workTape (tsF2 W v.val) :=
              Fin.ext haV_eq
            simp only [heq, ↓reduceIte, beq_iff_eq] at haW
            rw [← hf2U, ← heq]; simp only [↓reduceIte, haW, ← hqF_eq, ← hf1U, ← haF_eq]
            exact ⟨hf1W, hqW, trivial⟩
          · simp only [heq, ↓reduceIte, beq_iff_eq] at haW
            rw [ite_eq_right_iff.mpr (by rw [← hf2U]; exact fun h => absurd h heq)]
            exact ⟨hf1W, hqW, haW.trans haV_eq⟩
      · have hHc : M.haltedState cfg.state = true := by rw [← hqF_eq]; exact hH
        have hst : M.stepCfg x cfg = cfg := by dsimp only [ClockedSpaceTimeTM.stepCfg]; simp [hHc]
        simp only [hH, ↓reduceIte] at hR
        by_cases hkW : tsKind w.val = true
        · simp only [hkW, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hR
          rcases hR with ⟨⟨⟨⟨haW, hqW⟩, hf1W⟩, hf2W⟩, _⟩
          refine ⟨fun _ => ?_, (fun h => by rw [hkW] at h; cases h)⟩
          rw [hsucc, hst]; exact ⟨haW, hf1W.trans hf1U, hf2W.trans hf2U, hqW.trans hqU_eq⟩
        · have hkWf : tsKind w.val = false := Bool.eq_false_iff.mpr hkW
          simp only [hkWf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hR
          rcases hR with ⟨⟨⟨hf1W, hqW⟩, hf2W⟩, haW⟩
          refine ⟨(fun h => by rw [hkWf] at h; cases h), fun _ => ?_⟩
          rw [hsucc, hst, hf2W]; exact ⟨hf1W, hqW, haW.trans haV_eq⟩

private theorem stToPathSystem_forward (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool)
    (hSp : ∀ t ≤ c * (x.length + 2) ^ d, (M.runSteps x t M.initCfg).workHead ≤ c * (x.length + 2) ^ d)
    (hHalt : M.haltedState (M.runSteps x (c * (x.length + 2) ^ d) M.initCfg).state = true) :
    ∀ t (ht : t ≤ 2 ^ tsWidth c d x.length - 1),
      let cfg := M.runSteps x t M.initCfg
      have htf : t < 2 ^ tsWidth c d x.length := by
        have hpos : 1 ≤ 2 ^ tsWidth c d x.length := Nat.one_le_two_pow; omega
      have hwh : cfg.workHead < 2 ^ tsWidth c d x.length := by
        have hb := ts_width_bounds c d x.length
        by_cases htle : t ≤ c * (x.length + 2) ^ d
        · exact lt_of_le_of_lt (hSp t htle) (by omega)
        · have hmeq : cfg = M.runSteps x (c * (x.length + 2) ^ d) M.initCfg :=
            st_halted_mono (by omega) hHalt
          exact lt_of_le_of_lt (hmeq ▸ hSp _ le_rfl) (by omega)
      have hih : cfg.inHead < 2 ^ tsWidth c d x.length := by
        have hb := ts_width_bounds c d x.length
        have hle := st_runSteps_inHead_le M x t (cfg := M.initCfg)
          (by dsimp only [ClockedSpaceTimeTM.initCfg]; omega)
        dsimp only [cfg]; omega
      Admissible (stToPathSystem M c d x)
        ⟨tsPackNode M c d x.length true t cfg.inHead cfg.workHead cfg.state.val 0,
          tsPackNode_lt htf hih hwh (ts_q_lt_pow M _) (Nat.pow_pos (by decide))⟩ ∧
      ∀ i : Nat, (hi : i < 2 ^ tsWidth c d x.length) →
        Admissible (stToPathSystem M c d x)
          ⟨tsPackNode M c d x.length false t 0 i 0 (cfg.workTape i).val,
            tsPackNode_lt htf (Nat.pow_pos (by decide)) hi (Nat.pow_pos (by decide)) (ts_a_lt_pow M _)⟩ := by
  intro t; induction t with
  | zero =>
      intro _ cfg htf hwh hih
      refine ⟨Admissible.source (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
        fun i hi => Admissible.source (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)⟩
      · dsimp only [cfg, ClockedSpaceTimeTM.runSteps, ClockedSpaceTimeTM.initCfg]
        unfold tsSourcePred
        have hf := tsPackNode_fields (kind := true) htf (Nat.pow_pos (by decide))
          (Nat.pow_pos (by decide)) (ts_q_lt_pow M M.initState)
          (Nat.pow_pos (by decide) : 0 < 2 ^ tsABits M) (c := c) (d := d) (n := x.length)
        simp only [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]; simp
      · dsimp only [cfg, ClockedSpaceTimeTM.runSteps, ClockedSpaceTimeTM.initCfg]
        unfold tsSourcePred
        have hf := tsPackNode_fields (kind := false) htf (Nat.pow_pos (by decide)) hi (Nat.pow_pos (by decide))
          (ts_a_lt_pow M M.blankSym) (c := c) (d := d) (n := x.length)
        simp only [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]; simp
  | succ t ih =>
      intro ht1 cfg1 htf1 hwh1 hih1
      have ht0 : t ≤ 2 ^ tsWidth c d x.length - 1 := by omega
      obtain ⟨hu, hv_all⟩ := ih ht0
      set cfg0 := M.runSteps x t M.initCfg
      have htf0 : t < 2 ^ tsWidth c d x.length := by omega
      have hwh0 : cfg0.workHead < 2 ^ tsWidth c d x.length := by
        have hb := ts_width_bounds c d x.length
        by_cases ht : t ≤ c * (x.length + 2) ^ d
        · exact lt_of_le_of_lt (hSp t ht) (by omega)
        · have hmeq : cfg0 = M.runSteps x (c * (x.length + 2) ^ d) M.initCfg :=
            st_halted_mono (by omega) hHalt
          exact lt_of_le_of_lt (hmeq ▸ hSp _ le_rfl) (by omega)
      have hih0 : cfg0.inHead < 2 ^ tsWidth c d x.length := by
        have hb := ts_width_bounds c d x.length
        have hle := st_runSteps_inHead_le M x t (cfg := M.initCfg)
          (by dsimp only [ClockedSpaceTimeTM.initCfg]; omega); dsimp only [cfg0]; omega
      have hih0_le : cfg0.inHead ≤ x.length + 1 :=
        st_runSteps_inHead_le M x t (cfg := M.initCfg) (by dsimp only [ClockedSpaceTimeTM.initCfg]; omega)
      have hc1 : cfg1 = M.stepCfg x cfg0 := by dsimp only [cfg1, cfg0]; rw [st_runSteps_add M x t 1 M.initCfg]; rfl
      have hfu := tsPackNode_fields (kind := true) htf0 hih0 hwh0 (ts_q_lt_pow M cfg0.state)
        (Nat.pow_pos (by decide) : 0 < 2 ^ tsABits M) (c := c) (d := d) (n := x.length)
      have hv_wh := hv_all cfg0.workHead hwh0
      have hfv_wh := tsPackNode_fields (kind := false) htf0 (Nat.pow_pos (by decide)) hwh0 (Nat.pow_pos (by decide))
        (ts_a_lt_pow M (cfg0.workTape cfg0.workHead)) (c := c) (d := d) (n := x.length)
      have hfw_ctrl := tsPackNode_fields (kind := true) htf1 hih1 hwh1 (ts_q_lt_pow M cfg1.state)
        (Nat.pow_pos (by decide) : 0 < 2 ^ tsABits M) (c := c) (d := d) (n := x.length)
      refine ⟨Admissible.rule hu hv_wh ?_, fun i hi => Admissible.rule hu (hv_all i hi) ?_⟩
      · change tsRelPred M (tsWidth c d x.length) x
            (tsPackNode M c d x.length true t cfg0.inHead cfg0.workHead cfg0.state.val 0)
            (tsPackNode M c d x.length false t 0 cfg0.workHead 0 (cfg0.workTape cfg0.workHead).val)
            (tsPackNode M c d x.length true (t + 1) cfg1.inHead cfg1.workHead cfg1.state.val 0) = true
        unfold tsRelPred; dsimp only
        simp only [hfu.1, hfu.2.1, hfu.2.2.1, hfu.2.2.2.1, hfu.2.2.2.2.1, hfu.2.2.2.2.2,
          hfv_wh.1, hfv_wh.2.1, hfv_wh.2.2.1, hfv_wh.2.2.2.1, hfv_wh.2.2.2.2.1, hfv_wh.2.2.2.2.2,
          hfw_ctrl.1, hfw_ctrl.2.1, hfw_ctrl.2.2.1, hfw_ctrl.2.2.2.1, hfw_ctrl.2.2.2.2.1, hfw_ctrl.2.2.2.2.2]
        simp only [cfg0.state.isLt, (cfg0.workTape cfg0.workHead).isLt, ↓reduceDIte]
        have hltW : t < 2 ^ tsWidth c d x.length - 1 := by omega
        simp only [beq_self_eq_true, decide_true, hltW, hih0_le, Bool.true_and, Bool.not_false, ↓reduceIte]
        cases hH : M.haltedState cfg0.state
        · have hst : cfg1 = let res := M.delta cfg0.state (readInput x cfg0.inHead) (cfg0.workTape cfg0.workHead)
              { state := res.1, inHead := applyMove x.length cfg0.inHead res.2.1,
                workHead := applyWorkMove cfg0.workHead res.2.2.2,
                workTape := fun j => if j = cfg0.workHead then res.2.2.1 else cfg0.workTape j } := by
            rw [hc1]; dsimp only [ClockedSpaceTimeTM.stepCfg]; simp [hH]
          simp only [Bool.false_eq_true, ↓reduceIte, hst]; simp
        · have hst : cfg1 = cfg0 := by rw [hc1]; dsimp only [ClockedSpaceTimeTM.stepCfg]; simp [hH]
          simp only [↓reduceIte, hst, beq_self_eq_true, Bool.true_and]
      · have hfv_i := tsPackNode_fields (kind := false) htf0 (Nat.pow_pos (by decide)) hi (Nat.pow_pos (by decide))
          (ts_a_lt_pow M (cfg0.workTape i)) (c := c) (d := d) (n := x.length)
        have hfw_i := tsPackNode_fields (kind := false) htf1 (Nat.pow_pos (by decide)) hi (Nat.pow_pos (by decide))
          (ts_a_lt_pow M (cfg1.workTape i)) (c := c) (d := d) (n := x.length)
        change tsRelPred M (tsWidth c d x.length) x
            (tsPackNode M c d x.length true t cfg0.inHead cfg0.workHead cfg0.state.val 0)
            (tsPackNode M c d x.length false t 0 i 0 (cfg0.workTape i).val)
            (tsPackNode M c d x.length false (t + 1) 0 i 0 (cfg1.workTape i).val) = true
        unfold tsRelPred; dsimp only
        simp only [hfu.1, hfu.2.1, hfu.2.2.1, hfu.2.2.2.1, hfu.2.2.2.2.1, hfu.2.2.2.2.2,
          hfv_i.1, hfv_i.2.1, hfv_i.2.2.1, hfv_i.2.2.2.1, hfv_i.2.2.2.2.1, hfv_i.2.2.2.2.2,
          hfw_i.1, hfw_i.2.1, hfw_i.2.2.1, hfw_i.2.2.2.1, hfw_i.2.2.2.2.1, hfw_i.2.2.2.2.2]
        simp only [cfg0.state.isLt, (cfg0.workTape i).isLt, ↓reduceDIte]
        have hltW : t < 2 ^ tsWidth c d x.length - 1 := by omega
        simp only [beq_self_eq_true, decide_true, hltW, hih0_le, Bool.true_and, Bool.not_false, ↓reduceIte]
        cases hH : M.haltedState cfg0.state
        · have hst : cfg1 = let res := M.delta cfg0.state (readInput x cfg0.inHead) (cfg0.workTape cfg0.workHead)
              { state := res.1, inHead := applyMove x.length cfg0.inHead res.2.1,
                workHead := applyWorkMove cfg0.workHead res.2.2.2,
                workTape := fun j => if j = cfg0.workHead then res.2.2.1 else cfg0.workTape j } := by
            rw [hc1]; dsimp only [ClockedSpaceTimeTM.stepCfg]; simp [hH]
          simp only [Bool.false_eq_true, ↓reduceIte, hst]
          by_cases hiw : i = cfg0.workHead
          · subst hiw; simp
          · simp [hiw]
        · have hst : cfg1 = cfg0 := by rw [hc1]; dsimp only [ClockedSpaceTimeTM.stepCfg]; simp [hH]
          simp only [Bool.false_eq_true, ↓reduceIte, hst, beq_self_eq_true]

/-- **Exact Solvability Equivalence for `stToPathSystem`:**
Whenever `M` decides `L` in time/space `c * (n + 2) ^ d`, `Solvable (stToPathSystem M c d x) ↔ L x = true`. -/
theorem stToPathSystem_iff {M : ClockedSpaceTimeTM} {c d : Nat} {L : List Bool → Bool}
    (hdec : M.Decides (fun n => c * (n + 2) ^ d) (fun n => c * (n + 2) ^ d) L) (x : List Bool) :
    Solvable (stToPathSystem M c d x) ↔ L x = true := by
  rcases hdec x with ⟨hSp, hHalt, hAcc⟩
  have hb := ts_width_bounds c d x.length
  set T_end := 2 ^ tsWidth c d x.length - 1
  have hT_le : c * (x.length + 2) ^ d ≤ T_end := by omega
  have hmeq : M.runSteps x T_end M.initCfg = M.runSteps x (c * (x.length + 2) ^ d) M.initCfg :=
    st_halted_mono hT_le hHalt
  constructor
  · rintro ⟨u, huT, huA⟩
    simp only [stToPathSystem, Finset.mem_filter, Finset.mem_univ, true_and, tsTargetPred,
      Bool.and_eq_true, beq_iff_eq] at huT
    rcases huT with ⟨⟨⟨hk, hf0⟩, hq⟩, _⟩
    have hs := (stToPathSystem_sound M c d x hSp hHalt u huA).1 hk
    dsimp only [T_end] at hmeq
    rw [hf0, hmeq] at hs
    have hfin : (M.runSteps x (c * (x.length + 2) ^ d) M.initCfg).state = M.accState :=
      Fin.ext (hs.2.2.2.symm.trans hq)
    rw [← hAcc, hfin]; simp
  · intro hL
    have hst : (M.runSteps x T_end M.initCfg).state = M.accState := by
      rw [hmeq]; rw [← hAcc] at hL; exact beq_iff_eq.mp hL
    have hfwd := (stToPathSystem_forward M c d x hSp hHalt T_end le_rfl).1
    let cfg := M.runSteps x T_end M.initCfg
    have hst' : cfg.state = M.accState := hst
    have htf : T_end < 2 ^ tsWidth c d x.length := by dsimp only [T_end]; omega
    have hwh : cfg.workHead < 2 ^ tsWidth c d x.length := by
      dsimp only [cfg]; rw [hmeq]
      have hsp_end : (M.runSteps x (c * (x.length + 2) ^ d) M.initCfg).workHead ≤ c * (x.length + 2) ^ d :=
        hSp _ le_rfl
      omega
    have hih : cfg.inHead < 2 ^ tsWidth c d x.length := by
      have hle := st_runSteps_inHead_le M x T_end (cfg := M.initCfg)
        (by dsimp only [ClockedSpaceTimeTM.initCfg]; omega)
      dsimp only [cfg]; omega
    refine ⟨⟨tsPackNode M c d x.length true T_end cfg.inHead cfg.workHead cfg.state.val 0,
        tsPackNode_lt htf hih hwh (ts_q_lt_pow M _) (Nat.pow_pos (by decide))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfwd⟩
    have hf := tsPackNode_fields (kind := true) htf hih hwh (ts_q_lt_pow M cfg.state)
      (Nat.pow_pos (by decide) : 0 < 2 ^ tsABits M) (c := c) (d := d) (n := x.length)
    unfold tsTargetPred
    simp only [hf.1, hf.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]; simp [T_end, hst']

/-! ### LSB Bit-Slice DFAs for Bounded-Space Path-System Emission -/

/-- Encode a natural number into a fixed-width LSB-first bit list. -/
def tsBitsOfNat : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, x => decide (x % 2 = 1) :: tsBitsOfNat k (x / 2)

/-- Exact length equality `(tsBitsOfNat k x).length = k`. -/
theorem tsBitsOfNat_length : ∀ (k x : Nat), (tsBitsOfNat k x).length = k
  | 0, _ => rfl | k + 1, x => congrArg Nat.succ (tsBitsOfNat_length k (x / 2))

private theorem tsBitsOfNat_add_shift : ∀ (a b x y : Nat), x < 2 ^ a →
    tsBitsOfNat (a + b) (x + 2 ^ a * y) = tsBitsOfNat a x ++ tsBitsOfNat b y
  | 0, b, x, y, hx => by have : x = 0 := by simp at hx; omega
                         subst this; simp [tsBitsOfNat]
  | a + 1, b, x, y, hx => by
      rw [Nat.succ_add]; dsimp only [tsBitsOfNat]
      have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ]; omega
      have hm : (x + 2 ^ (a + 1) * y) % 2 = x % 2 := by rw [hpow, Nat.mul_assoc]; omega
      have hd : (x + 2 ^ (a + 1) * y) / 2 = x / 2 + 2 ^ a * y := by rw [hpow, Nat.mul_assoc]; omega
      rw [hm, hd, tsBitsOfNat_add_shift a b (x / 2) y (by rw [Nat.pow_succ] at hx; omega)]; rfl

/-- Decoding `tsBitsOfNat k x` recovers `x` whenever `x < 2 ^ k`. -/
theorem tsBitsVal_bitsOfNat : ∀ {k x : Nat}, x < 2 ^ k → bitsVal (tsBitsOfNat k x) = x
  | 0, x, hx => by have : x = 0 := by simp at hx; exact hx
                   exact this.symm
  | k + 1, x, hx => by
      have ih := tsBitsVal_bitsOfNat (k := k) (x := x / 2) (by rw [Nat.pow_succ] at hx; omega)
      dsimp only [tsBitsOfNat, bitsVal]; rw [ih]; by_cases h1 : x % 2 = 1 <;> simp [h1] <;> omega

private theorem tsBitsOfNat_add_shift6 (k0 k1 k2 k3 k4 k5 x0 x1 x2 x3 x4 x5 : Nat)
    (hx0 : x0 < 2 ^ k0) (hx1 : x1 < 2 ^ k1) (hx2 : x2 < 2 ^ k2) (hx3 : x3 < 2 ^ k3) (hx4 : x4 < 2 ^ k4) :
    tsBitsOfNat (k0 + (k1 + (k2 + (k3 + (k4 + k5)))))
      (x0 + 2 ^ k0 * (x1 + 2 ^ k1 * (x2 + 2 ^ k2 * (x3 + 2 ^ k3 * (x4 + 2 ^ k4 * x5))))) =
      tsBitsOfNat k0 x0 ++ tsBitsOfNat k1 x1 ++ tsBitsOfNat k2 x2 ++
      tsBitsOfNat k3 x3 ++ tsBitsOfNat k4 x4 ++ tsBitsOfNat k5 x5 := by
  rw [tsBitsOfNat_add_shift k0 _ _ _ hx0, tsBitsOfNat_add_shift k1 _ _ _ hx1,
    tsBitsOfNat_add_shift k2 _ _ _ hx2, tsBitsOfNat_add_shift k3 _ _ _ hx3,
    tsBitsOfNat_add_shift k4 k5 _ _ hx4]
  simp only [List.append_assoc]

/-- Concatenated 6-field LSB bit decomposition of a packed path-system node. -/
theorem tsBitsOfNat_node (M : ClockedSpaceTimeTM) (c d n u : Nat)
    (hu : u < tsNumNodes M c d n) :
    tsBitsOfNat (tsNodeBits M c d n) u =
      [tsKind u] ++ tsBitsOfNat (tsWidth c d n) (tsF0 (tsWidth c d n) u) ++
      tsBitsOfNat (tsWidth c d n) (tsF1 (tsWidth c d n) u) ++
      tsBitsOfNat (tsWidth c d n) (tsF2 (tsWidth c d n) u) ++
      tsBitsOfNat (tsQBits M) (tsQ M (tsWidth c d n) u) ++
      tsBitsOfNat (tsABits M) (tsA M (tsWidth c d n) u) := by
  generalize hW : tsWidth c d n = W
  generalize hkQ : tsQBits M = kQ
  generalize hkG : tsABits M = kG
  have div_mod_symm : ∀ a b : Nat, a = a % b + b * (a / b) := fun a b => by
    have h := (Nat.div_add_mod' a b).symm; rw [Nat.add_comm, Nat.mul_comm] at h; exact h
  have ha : u / 2 ^ (1 + 3 * W + kQ) < 2 ^ kG := by
    dsimp only [tsNumNodes, tsNodeBits] at hu
    rw [hW, hkQ, hkG, show 1 + 3 * W + kQ + kG = (1 + 3 * W + kQ) + kG by omega, Nat.pow_add] at hu
    exact Nat.div_lt_of_lt_mul hu
  have hu_eq : u = (u % 2) + 2 ^ 1 * (tsF0 W u + 2 ^ W * (tsF1 W u + 2 ^ W *
      (tsF2 W u + 2 ^ W * (tsQ M W u + 2 ^ kQ * tsA M W u)))) := by
    have h1 := div_mod_symm u 2
    have h2 := div_mod_symm (u / 2) (2 ^ W)
    have h3 := div_mod_symm (u / 2 ^ (1 + W)) (2 ^ W)
    have h4 := div_mod_symm (u / 2 ^ (1 + 2 * W)) (2 ^ W)
    have h5 := div_mod_symm (u / 2 ^ (1 + 3 * W)) (2 ^ kQ)
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add] at h5
    have h5a : u / 2 ^ (1 + 3 * W + kQ) = tsA M W u := by
      dsimp only [tsA]; rw [hkQ, hkG]; exact (Nat.mod_eq_of_lt ha).symm
    have h5q : u / 2 ^ (1 + 3 * W) % 2 ^ kQ = tsQ M W u := by dsimp only [tsQ]; rw [hkQ]
    rw [h5a, h5q] at h5
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 1 + 2 * W + W = 1 + 3 * W by omega] at h4
    rw [show u / 2 ^ (1 + 2 * W) % 2 ^ W = tsF2 W u from rfl, h5] at h4
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 1 + W + W = 1 + 2 * W by omega] at h3
    rw [show u / 2 ^ (1 + W) % 2 ^ W = tsF1 W u from rfl, h4] at h3
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_one 2, ← Nat.pow_add, Nat.pow_one] at h2
    rw [show u / 2 % 2 ^ W = tsF0 W u from rfl, h3] at h2
    rw [← Nat.pow_one 2] at h1; rwa [Nat.pow_one, h2] at h1
  have hbits : tsBitsOfNat (tsNodeBits M c d n) u =
      tsBitsOfNat (1 + (W + (W + (W + (kQ + kG)))))
        ((u % 2) + 2 ^ 1 * (tsF0 W u + 2 ^ W * (tsF1 W u + 2 ^ W *
          (tsF2 W u + 2 ^ W * (tsQ M W u + 2 ^ kQ * tsA M W u))))) := by
    rw [← hu_eq]; dsimp only [tsNodeBits]; rw [hW, hkQ, hkG]; congr 1; omega
  have hq_lt : tsQ M W u < 2 ^ kQ := by rw [← hkQ]; exact Nat.mod_lt _ (by positivity)
  have hf0_lt : tsF0 W u < 2 ^ W := Nat.mod_lt _ (by positivity)
  have hf1_lt : tsF1 W u < 2 ^ W := Nat.mod_lt _ (by positivity)
  have hf2_lt : tsF2 W u < 2 ^ W := Nat.mod_lt _ (by positivity)
  rw [hbits, tsBitsOfNat_add_shift6 1 W W W kQ kG (u % 2) (tsF0 W u) (tsF1 W u) (tsF2 W u)
    (tsQ M W u) (tsA M W u) (by omega) hf0_lt hf1_lt hf2_lt hq_lt]
  have h1bit : tsBitsOfNat 1 (u % 2) = [tsKind u] := by
    dsimp only [tsBitsOfNat, tsKind]; simp
  rw [h1bit]

/-- Streaming LSB fold testing whether all bits in a slice are `false`. -/
def tsAllFalse : List Bool → Bool | [] => true | b :: bs => (!b) && tsAllFalse bs
/-- Soundness of `tsAllFalse`: agrees with `x = 0` on bounded `k`-bit integers. -/
theorem tsAllFalse_spec : ∀ {k x : Nat}, x < 2 ^ k →
    tsAllFalse (tsBitsOfNat k x) = decide (x = 0)
  | 0, x, hx => by simp at hx; subst hx; rfl
  | k + 1, x, hx => by
      have ih := tsAllFalse_spec (k := k) (x := x / 2) (by rw [Nat.pow_succ] at hx; omega)
      dsimp only [tsBitsOfNat, tsAllFalse]; rw [ih]; by_cases h1 : x % 2 = 1 <;> simp [h1] <;> omega

/-- Streaming LSB fold testing whether all bits in a slice are `true`. -/
def tsAllTrue : List Bool → Bool | [] => true | b :: bs => b && tsAllTrue bs
/-- Soundness of `tsAllTrue`: agrees with `x = 2 ^ k - 1` on bounded `k`-bit integers. -/
theorem tsAllTrue_spec : ∀ {k x : Nat}, x < 2 ^ k →
    tsAllTrue (tsBitsOfNat k x) = decide (x = 2 ^ k - 1)
  | 0, x, hx => by simp at hx; subst hx; rfl
  | k + 1, x, hx => by
      have ih := tsAllTrue_spec (k := k) (x := x / 2) (by rw [Nat.pow_succ] at hx; omega)
      dsimp only [tsBitsOfNat, tsAllTrue]; rw [ih]; rw [Nat.pow_succ]
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      by_cases h1 : x % 2 = 1 <;> simp [h1] <;> omega

/-- Streaming LSB fold testing bit-for-bit equality of two slices. -/
def tsEqBits : List Bool → List Bool → Bool
  | [], [] => true | a :: as, b :: bs => (a == b) && tsEqBits as bs | _, _ => false
/-- Soundness of `tsEqBits`: agrees with `x = y` on bounded `k`-bit integers. -/
theorem tsEqBits_spec : ∀ {k x y : Nat}, x < 2 ^ k → y < 2 ^ k →
    tsEqBits (tsBitsOfNat k x) (tsBitsOfNat k y) = decide (x = y)
  | 0, x, y, hx, hy => by simp at hx hy; subst hx; subst hy; rfl
  | k + 1, x, y, hx, hy => by
      have ih := tsEqBits_spec (k := k) (x := x / 2) (y := y / 2)
        (by rw [Nat.pow_succ] at hx; omega) (by rw [Nat.pow_succ] at hy; omega)
      dsimp only [tsBitsOfNat, tsEqBits]; rw [ih]
      by_cases h1 : x % 2 = 1 <;> by_cases h2 : y % 2 = 1 <;> simp [h1, h2] <;> omega

/-- Streaming LSB carry-ripple fold testing `x + carry = y`. -/
def tsSuccMatch : List Bool → List Bool → Bool → Bool
  | [], [], c => !c | a :: as, b :: bs, c => (b == xor a c) && tsSuccMatch as bs (a && c) | _, _, _ => false
/-- Soundness of `tsSuccMatch` on bounded `k`-bit integers. -/
theorem tsSuccMatch_spec : ∀ {k x y : Nat} (c : Bool), x < 2 ^ k → y < 2 ^ k →
    tsSuccMatch (tsBitsOfNat k x) (tsBitsOfNat k y) c = decide (x + (if c then 1 else 0) = y)
  | 0, x, y, c, hx, hy => by simp at hx hy; subst hx; subst hy; cases c <;> decide
  | k + 1, x, y, c, hx, hy => by
      dsimp only [tsBitsOfNat, tsSuccMatch]
      have ih := tsSuccMatch_spec (k := k) (x := x / 2) (y := y / 2) (decide (x % 2 = 1) && c)
        (by rw [Nat.pow_succ] at hx; omega) (by rw [Nat.pow_succ] at hy; omega)
      rw [ih]; by_cases h1 : x % 2 = 1 <;> by_cases h2 : y % 2 = 1 <;> cases c <;> simp [h1, h2] <;> omega

private def tsLeBits : List Bool → List Bool → Bool → Bool
  | [], [], acc => acc | a :: as, b :: bs, acc => tsLeBits as bs (if a == b then acc else !a) | _, _, _ => false
private theorem tsLeBits_spec : ∀ {k x y : Nat} (acc : Bool), x < 2 ^ k → y < 2 ^ k →
    tsLeBits (tsBitsOfNat k x) (tsBitsOfNat k y) acc = decide (if acc then x ≤ y else x < y)
  | 0, x, y, acc, hx, hy => by simp at hx hy; subst hx; subst hy; cases acc <;> decide
  | k + 1, x, y, acc, hx, hy => by
      dsimp only [tsBitsOfNat, tsLeBits]
      have ih := tsLeBits_spec (k := k) (x := x / 2) (y := y / 2)
        (if decide (x % 2 = 1) == decide (y % 2 = 1) then acc else !decide (x % 2 = 1))
        (by rw [Nat.pow_succ] at hx; omega) (by rw [Nat.pow_succ] at hy; omega)
      rw [ih]; by_cases h1 : x % 2 = 1 <;> by_cases h2 : y % 2 = 1 <;> cases acc <;> simp [h1, h2] <;> omega

/-- Increment an LSB-first bit list with overflow carry flag. -/
def tsIncBits : List Bool → List Bool × Bool
  | [] => ([], true)
  | false :: bs => (true :: bs, false)
  | true :: bs => let r := tsIncBits bs; (false :: r.1, r.2)
/-- Exact specification of `tsIncBits` on `tsBitsOfNat k u`. -/
theorem tsIncBits_spec : ∀ (k u : Nat), u < 2 ^ k →
    tsIncBits (tsBitsOfNat k u) =
      if u + 1 < 2 ^ k then (tsBitsOfNat k (u + 1), false) else (tsBitsOfNat k 0, true)
  | 0, u, hu => by simp at hu; subst hu; rfl
  | k + 1, u, hu => by
      dsimp only [tsBitsOfNat]
      by_cases h1 : u % 2 = 1
      · simp only [h1, decide_true, tsIncBits]
        have hu' : u / 2 < 2 ^ k := by rw [Nat.pow_succ] at hu; omega
        have ih := tsIncBits_spec k (u / 2) hu'
        rw [ih]; rw [Nat.pow_succ] at hu ⊢
        by_cases hlt : u + 1 < 2 ^ k * 2
        · have hlt2 : u / 2 + 1 < 2 ^ k := by omega
          simp only [hlt2, ↓reduceIte]
          have hm : (u + 1) % 2 = 0 := by omega
          have hd : (u + 1) / 2 = u / 2 + 1 := by omega
          have hbit : decide ((u + 1) % 2 = 1) = false := by simp [hm]
          have hsub : tsBitsOfNat (k + 1) (u + 1) = false :: tsBitsOfNat k (u / 2 + 1) := by
            show decide ((u + 1) % 2 = 1) :: tsBitsOfNat k ((u + 1) / 2) = _; rw [hbit, hd]
          simp only [hlt, ↓reduceIte]; exact congrArg (·, false) hsub.symm
        · have hlt2 : ¬ (u / 2 + 1 < 2 ^ k) := by omega
          simp only [hlt2, ↓reduceIte]
          have hm0 : (0 : Nat) % 2 = 0 := rfl
          simp only [hlt, ↓reduceIte]; simp [hm0]
      · simp only [h1, decide_false, tsIncBits]
        have hlt : u + 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ] at hu ⊢; omega
        simp only [hlt, ↓reduceIte]
        have hd : (u + 1) / 2 = u / 2 := by omega
        have hm : (u + 1) % 2 = 1 := by omega
        have hbit : decide ((u + 1) % 2 = 1) = true := by simp [hm]
        have hsub : tsBitsOfNat (k + 1) (u + 1) = true :: tsBitsOfNat k (u / 2) := by
          show decide ((u + 1) % 2 = 1) :: tsBitsOfNat k ((u + 1) / 2) = _; rw [hbit, hd]
        exact congrArg (·, false) hsub.symm

/-- Decrement an LSB-first bit list with borrow flag. -/
def tsDecBits : List Bool → List Bool × Bool
  | [] => ([], true)
  | true :: bs => (false :: bs, false)
  | false :: bs => let r := tsDecBits bs; (true :: r.1, r.2)
/-- Exact specification of `tsDecBits` on `tsBitsOfNat k u`. -/
theorem tsDecBits_spec : ∀ (k u : Nat), u < 2 ^ k →
    tsDecBits (tsBitsOfNat k u) =
      if u = 0 then (tsBitsOfNat k (2 ^ k - 1), true) else (tsBitsOfNat k (u - 1), false)
  | 0, u, hu => by simp at hu; subst hu; rfl
  | k + 1, u, hu => by
      dsimp only [tsBitsOfNat]
      by_cases h1 : u % 2 = 1
      · simp only [h1, decide_true, tsDecBits]
        have hne : u ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        have hd : (u - 1) / 2 = u / 2 := by omega
        have hm : (u - 1) % 2 = 0 := by omega
        have hbit : decide ((u - 1) % 2 = 1) = false := by simp [hm]
        have hsub : tsBitsOfNat (k + 1) (u - 1) = false :: tsBitsOfNat k (u / 2) := by
          show decide ((u - 1) % 2 = 1) :: tsBitsOfNat k ((u - 1) / 2) = _; rw [hbit, hd]
        exact congrArg (·, false) hsub.symm
      · simp only [h1, decide_false, tsDecBits]
        have hu' : u / 2 < 2 ^ k := by rw [Nat.pow_succ] at hu; omega
        have ih := tsDecBits_spec k (u / 2) hu'
        rw [ih]; rw [Nat.pow_succ]
        by_cases h0 : u = 0
        · subst h0; simp only [Nat.zero_div, ↓reduceIte]
          have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have hm : (2 ^ k * 2 - 1) % 2 = 1 := by omega
          have hd : (2 ^ k * 2 - 1) / 2 = 2 ^ k - 1 := by omega
          have hbit : decide ((2 ^ k * 2 - 1) % 2 = 1) = true := by simp [hm]
          simp [hbit, hd]
        · have hne2 : u / 2 ≠ 0 := by omega
          simp only [h0, hne2, ↓reduceIte]
          have hm : (u - 1) % 2 = 1 := by omega
          have hd : (u - 1) / 2 = u / 2 - 1 := by omega
          have hbit : decide ((u - 1) % 2 = 1) = true := by simp [hm]
          have hsub : tsBitsOfNat (k + 1) (u - 1) = true :: tsBitsOfNat k (u / 2 - 1) := by
            show decide ((u - 1) % 2 = 1) :: tsBitsOfNat k ((u - 1) / 2) = _; rw [hbit, hd]
          exact congrArg (·, false) hsub.symm

end Cook74StToPathSystemBase

end PNP.ClockedCook74ReductionBase
