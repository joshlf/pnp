/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FR96PPTruthTableClosureTheorem
import PNP.HeytingFPBinaryBridge
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Clocked Fortnow–Reingold (1996) `PP` Truth-Table Closure Soundness Repair

This module repairs the 12-class unclocked complexity-class collapse in
`PNP.FR96PPTruthTableClosureTheorem` additively without modifying any upstream file,
grounding Fortnow and Reingold (*Information and Computation* 124(1):1–6, 1996,
`doi:10.1006/inco.1996.0001`), Beigel, Reingold, and Spielman (*JCSS* 50(2):191–202,
1995, `doi:10.1006/jcss.1995.1017`), and Toda (*SIAM J. Comput.* 20(5):865–877, 1991,
`doi:10.1137/0220053`) on polynomial-time clocked `BinaryMachine` transducers
(`PNP.HeytingFPBinaryBridge.BMPolyTimeFn` / `CorePolyTimeFn`):

1. **Section 1 — Formal Refutation of All 12 Unclocked FR96 Classes:**
   - Proves `fr96_all_12_classes_universal` certifying that ALL 12 unclocked witness-table
     classes (`InPPFamily`, `InBinaryPPFamily`, `InPTT_PPFamily`, `InBPPTT_PPFamily`,
     `InPPTT_PPFamily`, `InNPFamily`, `InCeqPFamily`, `InCoCeqPFamily`, `InBPPFamily`,
     `InPTT_NPFamily`, `InPTT_CeqPFamily`, and `InPAdaptiveLogPPFamily`) hold unconditionally
     for every `L : LangFamily`.
2. **Section 2 — `CorePolyTimeFn` Unary Arithmetic, Word Slicing, & `WitnessSign` Codec:**
   - Develops `takeU`, `dropU`, `allFalseW`, `unaryMaxW`, `halveW`, `unaryLog2W`, bounded
     `unaryPow2`, and canonical ternary sign encoding `encSign` (`encSignNegW`, `encSignMulW`)
     entirely within pure functional `CorePolyTimeFn`.
3. **Section 3 — All 12 Clocked FR96 Classes, Constructive Inhabitedness, & Anti-Collapse:**
   - Defines `ClockedGapFamily`, `ClockedBinaryPPFamily`, and all 12 clocked complexity
     classes (`ClockedInPPFamily` through `ClockedInPAdaptiveLogPPFamily`).
   - Proves constructive inhabitedness (`constTrueFamily`, `constFalseFamily`, `firstBitFamily`)
     and explicit Cantor diagonalization anti-collapse (`diagNotClockedPP`, failing
     `ClockedInPPFamily` and every clocked subclass/equivalent class while satisfying all 12
     unclocked classes).
4. **Section 4 — Clocked `GapFunc` Combinators & Re-Anchored FR96 Theorems:**
   - Proves `ClockedGapFamily` closure under `padOdd`, `neg`, `double`, `exactZeroPred`,
     `exactNonzeroPred`, `toBinaryPP`, `BinaryPP.toGapFunc`, `newmanVecIndNum`, `boolVecSum`,
     `fr96CompileDet`, `fr96CompileMarginGap`, and `fr96CompileGap`.
   - Re-proves genuine non-vacuous clocked theorems: `clocked_inBinaryPPFamily_iff_inPPFamily`,
     `clocked_fr96_p_pp_tt_eq_pp_family`, `clocked_fr96_pp_pp_tt_eq_pp_family`,
     `clocked_fr96_bpp_pp_tt_eq_pp_family`, Boolean and polynomial-arity symmetric closures
     (`complement`, `and`, `or`, `poly_symmetric`, `poly_maj`, `poly_parity`, `poly_mod`),
     all counting/nondeterministic inclusions (`np`, `bpp`, `ceqp`, `coceqp`, `ptt_np`,
     `ptt_ceqp`), and `clocked_fr96_p_pp_log_adaptive_subset_pp`, reusing the exact finite
     Newman rational-approximation proofs of `PNP.FR96RationalSymPolyClosureCore`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ClockedFR96TruthTableClosureRepairCore

open scoped BigOperators
open PNP.FR96GapPCertificateCore
open PNP.FR96RationalSymPolyClosureCore
open PNP.FR96PPTruthTableClosureTheorem
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice

/-- Binary word alias (`List Bool`). -/
abbrev Word := PNP.HeytingRefutationLattice.Word

/-! ## Section 1: Formal Refutation of All 12 Unclocked FR96 Classes -/

section UnclockedRefutations

/-- The 12th unclocked class `InPAdaptiveLogPPFamily` collapses unconditionally to `True`
for every `L : LangFamily` via the depth-`0` leaf tree `QTree.leaf (L n)`. -/
theorem fr96_inPAdaptiveLogPPFamily_universal (L : LangFamily) :
    InPAdaptiveLogPPFamily L :=
  ⟨0, 0, 0, fun _ => 0, fun n => QTree.leaf (L n),
    fun _ => Nat.zero_le _, fun _ => trivial, fun _ _ => rfl⟩

/-- **12-Class Unclocked Collapse Refutation (`fr96_all_12_classes_universal`):**
Every `L : LangFamily` unconditionally inhabits ALL 12 unclocked FR96 witness-table classes. -/
theorem fr96_all_12_classes_universal (L : LangFamily) :
    InPPFamily L ∧ InBinaryPPFamily L ∧ InPTT_PPFamily L ∧ InBPPTT_PPFamily L ∧
    InPPTT_PPFamily L ∧ InNPFamily L ∧ InCeqPFamily L ∧ InCoCeqPFamily L ∧
    InBPPFamily L ∧ InPTT_NPFamily L ∧ InPTT_CeqPFamily L ∧ InPAdaptiveLogPPFamily L := by
  have hPP : InPPFamily L := ⟨0, fun n => GapFunc.ofBoolSign (L n), fun n => ⟨by simp, fun x => by
    simp only [GapFunc.eval_ofBoolSign]; cases L n x <;> decide⟩⟩
  have hNP : InNPFamily L := ⟨0, fun _ => 0, fun n x _ => L n x, fun _ => by simp,
    fun n x => ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩⟩
  have hCeq : InCeqPFamily L := ⟨0, fun n => GapFunc.ofBool (fun x => !L n x), fun n => ⟨by simp,
    fun x => by simp only [GapFunc.eval_ofBool]; cases L n x <;> decide⟩⟩
  have hCoCeq : InCoCeqPFamily L := ⟨0, fun n => GapFunc.ofBool (L n), fun n => ⟨by simp,
    fun x => by simp only [GapFunc.eval_ofBool]; cases L n x <;> decide⟩⟩
  have hBPP : InBPPFamily L := ⟨0, fun n => GapFunc.ofBoolSign (L n), fun n => ⟨by simp,
    fun x => by simp only [GapFunc.bits_ofBoolSign, GapFunc.eval_ofBoolSign, pow_zero]; cases L n x <;> decide⟩⟩
  have hPTT_NP : InPTT_NPFamily L := ⟨0, 0, fun _ => 0, fun _ => 0, fun _ i => Fin.elim0 i,
    fun n x _ => L n x, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ => rfl⟩
  have hPTT_Ceq : InPTT_CeqPFamily L := ⟨0, 0, fun _ => 0, fun _ i => Fin.elim0 i,
    fun n x _ => L n x, fun _ => Nat.zero_le _, fun _ i => Fin.elim0 i, fun _ _ => rfl⟩
  exact ⟨hPP, (inBinaryPPFamily_iff_inPPFamily L).mpr hPP, (fr96_p_pp_tt_eq_pp_family L).mpr hPP,
    (fr96_bpp_pp_tt_eq_pp_family L).mpr hPP, (fr96_pp_pp_tt_eq_pp_family L).mpr hPP, hNP, hCeq,
    hCoCeq, hBPP, hPTT_NP, hPTT_Ceq, fr96_inPAdaptiveLogPPFamily_universal L⟩

end UnclockedRefutations

/-! ## Section 2: `CorePolyTimeFn` Unary Arithmetic, Slicing, & `WitnessSign` Codec -/

section CorePrimitives

/-- Canonical 2-bit word encoding of a ternary `WitnessSign`. -/
def encSign : WitnessSign → Word
  | .pos => [true, false]
  | .neg => [false, true]
  | .zero => [false, false]

/-- `encSign` is injective on `WitnessSign`. -/
theorem encSign_injective : Function.Injective encSign := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [encSign] at h)

/-- Word-level negation of an encoded `WitnessSign`. -/
def encSignNegW (s : Word) : Word :=
  if s == [true, false] then [false, true]
  else if s == [false, true] then [true, false]
  else [false, false]

/-- `encSignNegW (encSign s) = encSign s.negate`. -/
@[simp] theorem encSignNegW_encSign (s : WitnessSign) :
    encSignNegW (encSign s) = encSign s.negate := by
  cases s <;> rfl

/-- Word-level multiplication of two encoded `WitnessSign`s. -/
def encSignMulW (s₁ s₂ : Word) : Word :=
  if s₁ == [true, false] then s₂
  else if s₁ == [false, true] then encSignNegW s₂
  else [false, false]

/-- `encSignMulW (encSign s₁) (encSign s₂) = encSign (s₁.mul s₂)`. -/
@[simp] theorem encSignMulW_encSign (s₁ s₂ : WitnessSign) :
    encSignMulW (encSign s₁) (encSign s₂) = encSign (s₁.mul s₂) := by
  cases s₁ <;> cases s₂ <;> rfl

/-- `encSignNegW` lies in `CorePolyTimeFn`. -/
theorem core_encSignNegW : CorePolyTimeFn encSignNegW :=
  core_iteBool (core_eq core_id (core_const [true, false])) (core_const [false, true])
    (core_iteBool (core_eq core_id (core_const [false, true])) (core_const [true, false])
      (core_const [false, false]))

/-- `encSignMulW` lies in `CorePolyTimeFn`. -/
theorem core_encSignMulW : CorePolyTimeFn (fun z => encSignMulW (fstWord z) (sndWord z)) :=
  core_iteBool (core_eq core_fst (core_const [true, false])) core_snd
    (core_iteBool (core_eq core_fst (core_const [false, true]))
      (core_comp core_encSignNegW core_snd) (core_const [false, false]))

/-- Convert a binary word `x` to a `Fin x.length → Bool` vector. -/
def wordToFinVec (x : Word) : Fin x.length → Bool :=
  fun i => x[i.val]

/-- Convert a `Fin n → Bool` vector to an `n`-bit binary word. -/
def finVecToWord {n : Nat} (v : Fin n → Bool) : Word :=
  List.ofFn v

/-- Exact length of `finVecToWord v`. -/
@[simp] theorem finVecToWord_length {n : Nat} (v : Fin n → Bool) :
    (finVecToWord v).length = n := List.length_ofFn

/-- Round-trip: `wordToFinVec (finVecToWord v)` recovers `v` up to `Fin` index cast. -/
theorem wordToFinVec_finVecToWord {n : Nat} (v : Fin n → Bool) (i : Fin (finVecToWord v).length) :
    wordToFinVec (finVecToWord v) i = v ⟨i.val, by simpa using i.isLt⟩ := by
  simp [wordToFinVec, finVecToWord]

/-- Round-trip: `finVecToWord (wordToFinVec x) = x`. -/
@[simp] theorem finVecToWord_wordToFinVec (x : Word) :
    finVecToWord (wordToFinVec x) = x := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp [finVecToWord, wordToFinVec]

private theorem core_headBit_of_fr96 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  core_comp core_headBit hf

private theorem core_reverse_fr96 : CorePolyTimeFn (fun x : Word => x.reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_headBit_of_fr96 hrem) (core_consBit_of hout true)
        (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with | nil => rfl | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hl⟩
      | cons b rs =>
          exact ⟨rs, b :: out, by simp [step], by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord [] (rem.reverse ++ out) := by
    intro xs; induction xs with
    | nil =>
        intro rem out u h
        cases rem with | nil => rfl | cons _ _ => simp at h
    | cons a xs ih =>
        intro rem out u h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            have hst : step a (pairWord (b :: rs) out) u = pairWord rs (b :: out) := by
              dsimp only [step]; simp
            rw [List.foldl_cons, hst]
            rw [ih rs (b :: out) u (Nat.succ.inj h)]
            simp [List.reverse_cons, List.append_assoc]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa [List.append_nil] using congrArg sndWord (hfold x x [] x rfl)

/-- Drop `kU.length` leading bits from `w` via `List.foldl`. -/
def dropU (kU w : Word) : Word :=
  kU.foldl (fun rem _ => rem.tail) w

/-- `dropU kU w = w.drop kU.length`. -/
theorem dropU_eq_drop : ∀ (kU w : Word), dropU kU w = w.drop kU.length
  | [], w => by simp [dropU]
  | _ :: ks, w => by
      simp only [dropU, List.foldl_cons, List.length_cons]
      change dropU ks w.tail = w.drop (ks.length + 1)
      rw [dropU_eq_drop ks w.tail]
      cases w <;> simp

/-- `dropU` lies in `CorePolyTimeFn`. -/
theorem core_dropU : CorePolyTimeFn (fun z => dropU (fstWord z) (sndWord z)) :=
  core_loopBits_bounded (stepFn := fun _ acc _ => acc.tail) core_fst core_snd
    (core_tailW_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (sndWord u).length) 1 1
    (fun _ => le_rfl)
    (fun u _ acc hle =>
      ⟨le_trans hle (le_trans (sndWord_length_le u) (by rw [Nat.one_mul, Nat.pow_one]; omega)),
       le_trans (by cases acc <;> simp) hle⟩)

private def takeUStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: out)

/-- Take the first `kU.length` bits of `w` via `List.foldl`. -/
def takeU (kU w : Word) : Word :=
  (sndWord (kU.foldl (fun acc b => takeUStep b acc w) (pairWord w []))).reverse

private theorem takeU_foldl : ∀ (kU rem out u : Word),
    kU.foldl (fun acc b => takeUStep b acc u) (pairWord rem out) =
      pairWord (rem.drop kU.length) ((rem.take kU.length).reverse ++ out)
  | [], rem, out, _ => by simp
  | _ :: ks, [], out, u => by
      have hst : ∀ c, takeUStep c (pairWord [] out) u = pairWord [] out :=
        fun _ => by simp [takeUStep]
      rw [List.foldl_cons, hst]
      simpa using takeU_foldl ks [] out u
  | _ :: ks, b :: rs, out, u => by
      have hst : ∀ c, takeUStep c (pairWord (b :: rs) out) u = pairWord rs (b :: out) :=
        fun _ => by simp [takeUStep]
      rw [List.foldl_cons, hst]
      rw [takeU_foldl ks rs (b :: out) u]
      simp [List.reverse_cons, List.append_assoc]

/-- `takeU kU w = w.take kU.length`. -/
theorem takeU_eq_take (kU w : Word) : takeU kU w = w.take kU.length := by
  unfold takeU
  rw [takeU_foldl kU w [] w, sndWord_pairWord, List.append_nil, List.reverse_reverse]

/-- `takeU` lies in `CorePolyTimeFn`. -/
theorem core_takeU : CorePolyTimeFn (fun z => takeU (fstWord z) (sndWord z)) := by
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun q =>
      takeUStep ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_headBit_of_fr96 hrem) (core_consBit_of hout true)
        (core_consBit_of hout false)))).of_eq fun q => by
      dsimp only [takeUStep]
      cases fstWord (fstWord (sndWord q)) with | nil => rfl | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_fst (core_pair core_snd (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (sndWord u).length)
    3 1
    (fun u => ⟨sndWord u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      have hs := sndWord_length_le u
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [takeUStep], hl⟩
      | cons b rs =>
          exact ⟨rs, b :: out, by simp [takeUStep], by simp only [List.length_cons] at hl ⊢; omega⟩)
  exact core_comp core_reverse_fr96 (core_snd_of hloop)

private theorem length_drop_le_self (n : Nat) (w : Word) : (w.drop n).length ≤ w.length := by
  rw [List.length_drop]; omega

private theorem length_take_le_self (n : Nat) (w : Word) : (w.take n).length ≤ w.length := by
  rw [List.length_take]; omega

private theorem ite_headBool {α : Type} (b : Bool) (t e : α) :
    (if ([b].head? == some true) = true then t else e) = if b = true then t else e := by
  cases b <;> rfl

private theorem bool_ite_eq {α : Type} (b : Bool) (t e : α) (f : Bool → α)
    (h1 : f true = t) (h0 : f false = e) :
    (if b = true then t else e) = f b := by
  cases b <;> [exact h0.symm; exact h1.symm]

private theorem foldl_fixed {α β : Type} (f : α → β → α) (acc : α) (hfix : ∀ b, f acc b = acc) :
    ∀ ys : List β, ys.foldl f acc = acc
  | [] => rfl
  | b :: ys => by rw [List.foldl_cons, hfix b, foldl_fixed f acc hfix ys]

/-- Check whether every bit in `w` is `false`. -/
def allFalseW (w : Word) : Bool :=
  w.all (!·)

/-- `allFalseW (finVecToWord r) = decide (bitsToNat r = 0)`. -/
theorem allFalseW_finVecToWord {k : Nat} (r : Fin k → Bool) :
    allFalseW (finVecToWord r) = decide (bitsToNat r = 0) := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq, bitsToNat_eq_zero_iff]
  unfold allFalseW finVecToWord
  rw [List.all_eq_true]
  constructor
  · intro hall i
    have hmem : r i ∈ List.ofFn r := List.mem_ofFn.mpr ⟨i, rfl⟩
    have := hall (r i) hmem
    cases hri : r i <;> simp [hri] at this ⊢
  · intro hall b hb
    rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
    rw [hall i]; rfl

/-- `allFalseW` lies in `CorePolyTimeFn`. -/
theorem core_allFalseW : CorePolyTimeFn (fun w => [allFalseW w]) := by
  let step : Bool → Word → Word → Word := fun b acc _ =>
    if b then [false] else acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_headBit_of_fr96 core_fst) (core_const [false]) (core_fst_of core_snd)).of_eq
      fun p => by
        dsimp only [step]
        cases fstWord p with | nil => rfl | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_const [true]) hstep
    (fun _ acc => acc = [true] ∨ acc = [false]) 1 0
    (fun _ => Or.inl rfl)
    (fun _ b acc hacc => ⟨by rcases hacc with rfl | rfl <;> simp, by
      dsimp only [step]; cases b <;> [exact hacc; exact Or.inr rfl]⟩)
  have hfold : ∀ (w acc : Word) (u : Word), (acc = [true] ∨ acc = [false]) →
      w.foldl (fun a b => step b a u) acc = [acc.headD false && allFalseW w] := by
    intro w; induction w with
    | nil => intro acc u hacc; rcases hacc with rfl | rfl <;> rfl
    | cons b bs ih =>
        intro acc u hacc
        simp only [List.foldl_cons, allFalseW, List.all_cons]
        cases b
        · rw [show step false acc u = acc from rfl, ih acc u hacc]
          rcases hacc with rfl | rfl <;> rfl
        · rw [show step true acc u = [false] from rfl, ih [false] u (Or.inr rfl)]
          rcases hacc with rfl | rfl <;> simp
  exact hloop.of_eq fun w => by
    simpa using hfold w [true] w (Or.inl rfl)

/-- Unary maximum `a ++ dropU a b` (has length `max a.length b.length`). -/
def unaryMaxW (a b : Word) : Word :=
  a ++ dropU a b

/-- `unaryMaxW (List.replicate m true) (List.replicate n true) = List.replicate (max m n) true`. -/
theorem unaryMaxW_replicate (m n : Nat) :
    unaryMaxW (List.replicate m true) (List.replicate n true) =
      List.replicate (max m n) true := by
  unfold unaryMaxW
  rw [dropU_eq_drop, List.length_replicate, List.drop_replicate, ← List.replicate_add]
  congr 1; omega

/-- `unaryMaxW` lies in `CorePolyTimeFn`. -/
theorem core_unaryMaxW : CorePolyTimeFn (fun z => unaryMaxW (fstWord z) (sndWord z)) :=
  core_append core_fst core_dropU

private def halveStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if rem.tail.isEmpty then acc else pairWord rem.tail.tail (true :: out)

/-- Halve the length of a unary word (`(halveW u).length = u.length / 2`). -/
def halveW (u : Word) : Word :=
  sndWord (u.foldl (fun acc b => halveStep b acc u) (pairWord u []))

private theorem halveW_foldl : ∀ (k : Nat) (xs rem out u : Word),
    rem.length = k → k ≤ xs.length →
    xs.foldl (fun acc b => halveStep b acc u) (pairWord rem out) =
      pairWord (rem.drop (2 * (k / 2))) (List.replicate (k / 2) true ++ out) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro xs rem out u hr hkx
      cases rem with
      | nil =>
          subst hr
          simpa using foldl_fixed (fun acc b => halveStep b acc u) (pairWord [] out)
            (fun _ => by simp [halveStep]) xs
      | cons a rem₁ =>
          cases rem₁ with
          | nil =>
              subst hr
              simpa using foldl_fixed (fun acc b => halveStep b acc u) (pairWord [a] out)
                (fun _ => by simp [halveStep]) xs
          | cons b rem₂ =>
              cases xs with
              | nil => simp at hr hkx; omega
              | cons c xs' =>
                  have hst : halveStep c (pairWord (a :: b :: rem₂) out) u =
                      pairWord rem₂ (true :: out) := by
                    simp [halveStep]
                  rw [List.foldl_cons, hst]
                  have hlt : rem₂.length < k := by simp at hr; omega
                  have hle : rem₂.length ≤ xs'.length := by simp at hr hkx; omega
                  rw [ih rem₂.length hlt xs' rem₂ (true :: out) u rfl hle]
                  have hk2 : k / 2 = rem₂.length / 2 + 1 := by simp at hr; omega
                  rw [hk2]
                  congr 1
                  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

/-- `halveW u = List.replicate (u.length / 2) true`. -/
theorem halveW_eq_replicate (u : Word) : halveW u = List.replicate (u.length / 2) true := by
  unfold halveW
  rw [halveW_foldl u.length u u [] u rfl le_rfl, sndWord_pairWord, List.append_nil]

/-- `halveW` lies in `CorePolyTimeFn`. -/
theorem core_halveW : CorePolyTimeFn halveW := by
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun q =>
      halveStep ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_isNil_of (core_tailW_of hrem)) hacc
      (core_pair (core_tailW_of (core_tailW_of hrem)) (core_consBit_of hout true))).of_eq fun q => by
      dsimp only [halveStep]
      cases (fstWord (fstWord (sndWord q))).tail <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ u.length) 3 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [halveStep], hl⟩
      | cons a rs =>
          cases rs with
          | nil => exact ⟨[a], out, by simp [halveStep], hl⟩
          | cons b rs' =>
              exact ⟨rs', true :: out, by simp [halveStep],
                by simp only [List.length_cons] at hl ⊢; omega⟩)
  exact core_snd_of hloop

private def log2Step (_ : Bool) (acc _ : Word) : Word :=
  let cur := fstWord acc
  let cnt := sndWord acc
  if cur.tail.isEmpty then acc else pairWord (halveW cur) (true :: cnt)

/-- Unary `⌊log₂ |u|⌋` via repeated `halveW`. -/
def unaryLog2W (u : Word) : Word :=
  sndWord (u.foldl (fun acc b => log2Step b acc u) (pairWord u []))

private theorem log2W_foldl : ∀ (k : Nat) (xs cur cnt u : Word),
    cur.length = k → k ≤ xs.length →
    sndWord (xs.foldl (fun acc b => log2Step b acc u) (pairWord cur cnt)) =
      List.replicate (Nat.log 2 k) true ++ cnt := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro xs cur cnt u hr hkx
      by_cases hk2 : k < 2
      · have hlog : Nat.log 2 k = 0 := Nat.log_of_lt hk2
        have htail : cur.tail.isEmpty = true := by
          cases cur with
          | nil => rfl
          | cons _ t => cases t with | nil => rfl | cons _ _ => simp at hr; omega
        have hst := foldl_fixed (fun acc b => log2Step b acc u) (pairWord cur cnt)
          (fun _ => by simp [log2Step, htail]) xs
        rw [hst, sndWord_pairWord, hlog, List.replicate_zero, List.nil_append]
      · have hk_ge2 : 2 ≤ k := by omega
        have htail : cur.tail.isEmpty = false := by
          cases cur with
          | nil => simp at hr; omega
          | cons _ t => cases t with | nil => simp at hr; omega | cons _ _ => rfl
        cases xs with
        | nil => simp at hkx; omega
        | cons c xs' =>
            have h1 : log2Step c (pairWord cur cnt) u = pairWord (halveW cur) (true :: cnt) := by
              simp [log2Step, htail]
            rw [List.foldl_cons, h1]
            have hlen_half : (halveW cur).length = k / 2 := by
              rw [halveW_eq_replicate, List.length_replicate, hr]
            have hlt : k / 2 < k := by omega
            have hle : k / 2 ≤ xs'.length := by simp only [List.length_cons] at hkx; omega
            rw [ih (k / 2) hlt xs' (halveW cur) (true :: cnt) u hlen_half hle]
            have hlog : Nat.log 2 k = Nat.log 2 (k / 2) + 1 :=
              Nat.log_of_one_lt_of_le (by decide) hk_ge2
            rw [hlog, List.replicate_succ', List.append_assoc, List.singleton_append]

/-- `unaryLog2W u = List.replicate (Nat.log 2 u.length) true`. -/
theorem unaryLog2W_eq_replicate (u : Word) :
    unaryLog2W u = List.replicate (Nat.log 2 u.length) true := by
  unfold unaryLog2W
  rw [log2W_foldl u.length u u [] u rfl le_rfl, List.append_nil]

/-- `unaryLog2W` lies in `CorePolyTimeFn`. -/
theorem core_unaryLog2W : CorePolyTimeFn unaryLog2W := by
  have hacc := core_fst_of core_snd
  have hcur := core_fst_of hacc
  have hcnt := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun q =>
      log2Step ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_isNil_of (core_tailW_of hcur)) hacc
      (core_pair (core_comp core_halveW hcur) (core_consBit_of hcnt true))).of_eq fun q => by
      dsimp only [log2Step]
      cases (fstWord (fstWord (sndWord q))).tail <;> rfl
  have hloop := core_loopBits_bounded (stepFn := log2Step) core_id
    (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ cur cnt, acc = pairWord cur cnt ∧ cur.length + cnt.length ≤ u.length) 3 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u _ acc ⟨cur, cnt, hacc, hl⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases cur with
      | nil => exact ⟨[], cnt, by simp [log2Step], hl⟩
      | cons a rs =>
          cases rs with
          | nil => exact ⟨[a], cnt, by simp [log2Step], hl⟩
          | cons b rs' =>
              refine ⟨halveW (a :: b :: rs'), true :: cnt, by simp [log2Step], ?_⟩
              rw [halveW_eq_replicate, List.length_replicate, List.length_cons]
              simp only [List.length_cons] at hl ⊢
              omega)
  exact core_snd_of hloop

/-- Unary strict inequality `a.length < b.length` via `!(dropU a b).isEmpty`. -/
def ltU (a b : Word) : Bool := !(dropU a b).isEmpty

/-- `ltU a b = decide (a.length < b.length)`. -/
theorem ltU_eq_decide (a b : Word) : ltU a b = decide (a.length < b.length) := by
  unfold ltU; rw [dropU_eq_drop]
  cases h : b.drop a.length with
  | nil =>
      have hge : b.length ≤ a.length := List.drop_eq_nil_iff.mp h
      exact (Bool.eq_iff_iff.mpr (by simp; omega)).symm
  | cons _ _ =>
      have hlt : a.length < b.length := by
        by_contra hge; rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)] at h; cases h
      exact (Bool.eq_iff_iff.mpr (by simp [hlt])).symm

/-- `ltU` lies in `CorePolyTimeFn`. -/
theorem core_ltU : CorePolyTimeFn (fun z => [ltU (fstWord z) (sndWord z)]) :=
  (core_iteBool (core_isNil_of core_dropU) (core_const [false]) (core_const [true])).of_eq fun z => by
    unfold ltU; cases (dropU (fstWord z) (sndWord z)).isEmpty <;> rfl

private theorem core_allFalseW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [allFalseW (f x)]) := core_comp core_allFalseW hf

private def pow2UStep (_ : Bool) (acc _ : Word) : Word :=
  if (fstWord acc).isEmpty then acc else pairWord (fstWord acc).tail (sndWord acc ++ sndWord acc)

private theorem pow2UStep_foldl : ∀ (k : Nat) (xs rem cur u : Word),
    rem.length = k → k ≤ xs.length →
    xs.foldl (fun acc b => pow2UStep b acc u) (pairWord rem cur) =
      pairWord [] ((List.replicate (2 ^ k) cur).flatten) := by
  intro k; induction k with
  | zero =>
      intro xs rem cur u hr _
      cases rem with
      | cons _ _ => simp at hr
      | nil =>
          simpa using foldl_fixed (fun acc b => pow2UStep b acc u) (pairWord [] cur)
            (fun _ => by simp [pow2UStep]) xs
  | succ k ih =>
      intro xs rem cur u hr hkx
      cases rem with
      | nil => simp at hr
      | cons a rs =>
          cases xs with
          | nil => simp at hkx
          | cons c xs' =>
              have h1 : pow2UStep c (pairWord (a :: rs) cur) u = pairWord rs (cur ++ cur) := by simp [pow2UStep]
              rw [List.foldl_cons, h1, ih xs' rs (cur ++ cur) u (Nat.succ.inj hr)
                (by simp only [List.length_cons] at hkx; omega)]
              congr 1
              have hflat : ∀ m : Nat, (List.replicate m (cur ++ cur)).flatten =
                  (List.replicate (2 * m) cur).flatten := by
                intro m; induction m with
                | zero => rfl
                | succ m ihm =>
                    rw [List.replicate_succ, List.flatten_cons, ihm, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
                      List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons, List.append_assoc]
              rw [hflat, show 2 ^ (k + 1) = 2 * 2 ^ k by ring]

/-- For any logarithmically bounded unary function `dFn x = List.replicate (D x.length) true`
with `D n ≤ c_d * Nat.log 2 (n + 2) + c_0`, `x ↦ 1^(2^(D |x|))` lies in `CorePolyTimeFn`. -/
theorem core_unaryPow2W_of_log {D : Nat → Nat} (c_d c_0 : Nat)
    (hD : ∀ n, D n ≤ c_d * Nat.log 2 (n + 2) + c_0)
    (hdCore : CorePolyTimeFn (fun x : Word => List.replicate (D x.length) true)) :
    CorePolyTimeFn (fun x : Word => List.replicate (2 ^ D x.length) true) := by
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hcur := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun q =>
      pow2UStep ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_append hcur hcur))).of_eq fun q => by
      dsimp only [pow2UStep]
      cases h : fstWord (fstWord (sndWord q)) with | nil => simp [h] | cons _ _ => simp [h]
  have hpow_le : ∀ n : Nat, 2 ^ D n ≤ (n + 2) ^ (c_d + c_0) := by
    intro n
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (hD n)
    have hsplit : 2 ^ (c_d * Nat.log 2 (n + 2) + c_0) = (2 ^ Nat.log 2 (n + 2)) ^ c_d * 2 ^ c_0 := by
      rw [pow_add, mul_comm c_d, pow_mul]
    have h2 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)) c_d
    have h3 := Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) c_0
    have h4 := Nat.mul_le_mul h2 h3; rw [← pow_add] at h4
    exact le_trans h1 (hsplit ▸ h4)
  let K := c_d + c_0; let C := 3 * 2 ^ K + 1
  have hloop := core_loopBits_bounded (stepFn := pow2UStep) hdCore
    (core_pair hdCore (core_const [true])) hstep
    (fun u acc => ∃ rem cur, acc = pairWord rem cur ∧ 1 ≤ cur.length ∧
      cur.length * 2 ^ rem.length = 2 ^ D u.length) C K
    (fun u => ⟨List.replicate (D u.length) true, [true], rfl, le_rfl, by simp⟩)
    (fun u _ acc ⟨rem, cur, hacc, h1, hprod⟩ => by
      subst hacc
      have h2le : 2 ^ D u.length ≤ 2 ^ K * (u.length + 1) ^ K :=
        le_trans (hpow_le u.length) (by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) K)
      have h1K : 1 ≤ (u.length + 1) ^ K := Nat.one_le_pow K _ (Nat.succ_pos _)
      have hrem_le : rem.length ≤ 2 ^ D u.length := by
        have := Nat.le_of_lt (Nat.lt_two_pow_self (n := rem.length))
        have := Nat.le_mul_of_pos_left (2 ^ rem.length) h1; omega
      have hcur_le : cur.length ≤ 2 ^ D u.length := by
        have := Nat.le_mul_of_pos_right cur.length (Nat.one_le_two_pow (n := rem.length)); omega
      have hlen_bd : (pairWord rem cur).length ≤ C * (u.length + 1) ^ K := by
        rw [pairWord_length]; dsimp only [C]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
      refine ⟨hlen_bd, ?_⟩
      cases rem with
      | nil => exact ⟨[], cur, by simp [pow2UStep], h1, hprod⟩
      | cons _ rs =>
          refine ⟨rs, cur ++ cur, by simp [pow2UStep], by rw [List.length_append]; omega, ?_⟩
          rw [List.length_append]; simp only [List.length_cons, Nat.pow_succ] at hprod; linarith)
  exact (core_snd_of hloop).of_eq fun u => by
    rw [pow2UStep_foldl (D u.length) _ _ [true] u List.length_replicate (by simp), sndWord_pairWord]
    induction (2 ^ D u.length) with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]

private def countTrueStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  match rem with
  | [] => acc
  | b :: rs => pairWord rs (if b then true :: out else out)

/-- Word-level `countTrue`: returns a unary word of `true`s of length equal to the number of `true`
bits in `v`. -/
def countTrueU (v : Word) : Word :=
  sndWord (v.foldl (fun acc b => countTrueStep b acc v) (pairWord v []))

private theorem countTrueStep_foldl : ∀ (rem xs out u : Word), rem.length ≤ xs.length →
    xs.foldl (fun a b => countTrueStep b a u) (pairWord rem out) =
      pairWord [] (List.replicate (rem.count true) true ++ out)
  | [], xs, out, u, _ => by
      simpa using foldl_fixed (fun a b => countTrueStep b a u) (pairWord [] out)
        (fun _ => by simp [countTrueStep]) xs
  | b :: rs, [], out, u, hlen => by simp at hlen
  | b :: rs, c :: xs, out, u, hlen => by
      have h1 : countTrueStep c (pairWord (b :: rs) out) u =
          pairWord rs (if b then true :: out else out) := by
        simp [countTrueStep]
      rw [List.foldl_cons, h1,
        countTrueStep_foldl rs xs _ u (by simp only [List.length_cons] at hlen; omega)]
      cases b
      · simp
      · simp [List.replicate_succ', List.append_assoc]

/-- `countTrueU (finVecToWord v) = List.replicate (countTrue v) true`. -/
theorem countTrueU_finVecToWord {m : Nat} (v : Fin m → Bool) :
    countTrueU (finVecToWord v) = List.replicate (countTrue v) true := by
  unfold countTrueU
  rw [countTrueStep_foldl (finVecToWord v) (finVecToWord v) [] (finVecToWord v) le_rfl,
    sndWord_pairWord, List.append_nil]
  congr 1
  unfold finVecToWord countTrue
  rw [List.count_eq_length_filter]
  have hcard : ∀ (k : Nat) (f : Fin k → Bool),
      ((List.ofFn f).filter (· == true)).length =
        (Finset.univ.filter fun i : Fin k => f i = true).card := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
        intro f
        rw [List.ofFn_succ, List.filter_cons]
        have hsplit : (Finset.univ.filter fun i : Fin (k + 1) => f i = true).card =
            (if f 0 = true then 1 else 0) +
            (Finset.univ.filter fun i : Fin k => f i.succ = true).card := by
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        rw [hsplit, ← ih (fun i => f i.succ)]
        cases h0 : f 0 <;> simp [h0, Nat.add_comm]
  exact hcard m v

/-- `countTrueU` lies in `CorePolyTimeFn`. -/
theorem core_countTrueU : CorePolyTimeFn countTrueU := by
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun q =>
      countTrueStep ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_ite (core_headBit_of_fr96 hrem) (core_consBit_of hout true) hout))).of_eq fun q => by
      dsimp only [countTrueStep]
      cases h : fstWord (fstWord (sndWord q)) with
      | nil => simp [h]
      | cons b rs => cases b <;> simp [h]
  have hloop := core_loopBits_bounded (stepFn := countTrueStep) core_id
    (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ u.length) 3 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc, hle⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [countTrueStep], hle⟩
      | cons b rs =>
          refine ⟨rs, if b then true :: out else out, by simp [countTrueStep], ?_⟩
          cases b <;> (simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] at hle ⊢; omega))
  exact core_snd_of hloop

/-- Polynomial unary budget `(x.length + 2) ^ c` in `CorePolyTimeFn`. -/
theorem core_polyPlusTwo (c : Nat) :
    CorePolyTimeFn (fun x : Word => List.replicate ((x.length + 2) ^ c) true) :=
  (core_polyBudget_of (core_const []) (core_consBit_of core_id true) c).of_eq fun x => by
    simp

/-- Divisibility of a unary word's length by fixed `q` (`u.length % q = 0`) in `CorePolyTimeFn`. -/
theorem core_unaryModEqZero (q : Nat) :
    CorePolyTimeFn (fun u : Word => [decide (u.length % q = 0)]) := by
  cases q with
  | zero => exact core_isNil.of_eq fun u => by cases u <;> simp
  | succ q' =>
      let step : Bool → Word → Word → Word := fun _ acc _ =>
        if acc == List.replicate q' true then [] else true :: acc
      have hstep : CorePolyTimeFn (fun q =>
          step ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
        core_iteBool (core_eq (core_fst_of core_snd) (core_const (List.replicate q' true)))
          (core_const []) (core_consBit_of (core_fst_of core_snd) true)
      have hne_rep : ∀ r, r ≠ q' → (List.replicate r true == List.replicate q' true) = false := by
        intro r hr; rw [beq_eq_false_iff_ne]; intro he
        have := congrArg List.length he; simp only [List.length_replicate] at this; exact hr this
      have hloop := core_loopBits_bounded (stepFn := step) core_id (core_const []) hstep
        (fun _ acc => ∃ r, r < q' + 1 ∧ acc = List.replicate r true) (q' + 1) 0
        (fun _ => ⟨0, Nat.succ_pos _, rfl⟩)
        (fun _ _ acc ⟨r, hr, hacc⟩ => by
          subst hacc; refine ⟨by simp; omega, ?_⟩; dsimp only [step]
          by_cases hq : r = q'
          · subst hq; simp
          · simp only [hne_rep r hq, Bool.false_eq_true, ↓reduceIte]; exact ⟨r + 1, by omega, rfl⟩)
      have hfold : ∀ (w : Word) (r : Nat) (u : Word), r < q' + 1 →
          w.foldl (fun a b => step b a u) (List.replicate r true) =
            List.replicate ((r + w.length) % (q' + 1)) true := by
        intro w; induction w with
        | nil => intro r u hr; simp [Nat.mod_eq_of_lt hr]
        | cons c ws ih =>
            intro r u hr
            have hst : step c (List.replicate r true) u =
                List.replicate ((r + 1) % (q' + 1)) true := by
              dsimp only [step]
              by_cases hq : r = q'
              · subst hq; simp
              · simp only [hne_rep r hq, Bool.false_eq_true, ↓reduceIte,
                  Nat.mod_eq_of_lt (by omega : r + 1 < q' + 1), List.replicate_succ]
            rw [List.foldl_cons, hst, ih _ u (Nat.mod_lt _ (Nat.succ_pos _)), List.length_cons]
            congr 1
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 ws.length]
      exact (core_isNil_of hloop).of_eq fun u => by
        change [List.isEmpty (u.foldl (fun a b => step b a u) (List.replicate 0 true))] = _
        rw [hfold u 0 u (Nat.succ_pos _), Nat.zero_add]
        cases hmod : u.length % (q' + 1) <;> simp

/-- Parity of a unary word's length (`u.length % 2 = 1`) in `CorePolyTimeFn`. -/
theorem core_unaryParity : CorePolyTimeFn (fun u : Word => [decide (u.length % 2 = 1)]) :=
  (core_iteBool (core_unaryModEqZero 2) (core_const [false]) (core_const [true])).of_eq fun u => by
    have hmod : u.length % 2 = 0 ∨ u.length % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h]

/-- Decode a 2-bit word back to `WitnessSign` (left inverse of `encSign`). -/
def decSign (w : Word) : WitnessSign :=
  if w == [true, false] then .pos
  else if w == [false, true] then .neg
  else .zero

/-- `decSign (encSign s) = s`. -/
@[simp] theorem decSign_encSign (s : WitnessSign) : decSign (encSign s) = s := by
  cases s <;> rfl

end CorePrimitives

/-! ## Section 3: All 12 Clocked FR96 Complexity Classes, Inhabitedness, & Anti-Collapse -/

section ClockedFR96Classes

/-- **Clocked `GapFunc` Family (`ClockedGapFamily`):**
A uniform family `g n : GapFunc (Fin n → Bool)` whose witness bit-length `(g n).bits ≤ (n + 2) ^ bitDeg`
is polynomial-time computable in unary and whose per-path ternary sign `(g n).witness x r` is
evaluated by a polynomial-time clocked `BinaryMachine` transducer (`BMPolyTimeFn`). -/
structure ClockedGapFamily where
  -- Underlying `GapFunc` family indexed by input length `n`.
  g : ∀ n : Nat, GapFunc (Fin n → Bool)
  -- Polynomial witness bit-length degree.
  bitDeg : Nat
  -- Uniform polynomial witness bit-length bound.
  bits_le : ∀ n : Nat, (g n).bits ≤ (n + 2) ^ bitDeg
  -- Uniform clocked `BinaryMachine` transducer computing `(g n).bits` in unary from `x`.
  bitsPoly : BMPolyTimeFn (fun x : Word => List.replicate (g x.length).bits true)
  -- Uniform clocked `BinaryMachine` transducer computing `encSign ((g n).witness x r)`.
  witPoly : ∃ Fw : Word → Word, BMPolyTimeFn Fw ∧
    ∀ (n : Nat) (x : Fin n → Bool) (r : Fin (g n).bits → Bool),
      Fw (pairWord (finVecToWord x) (finVecToWord r)) = encSign ((g n).witness x r)

/-- **Clocked Strictly Binary `PP` Family (`ClockedBinaryPPFamily`):**
A uniform family `P n : BinaryPP (Fin n → Bool)` with polynomial-time clocked unary witness length
and per-path accept predicate. -/
structure ClockedBinaryPPFamily where
  -- Underlying `BinaryPP` family indexed by input length `n`.
  P : ∀ n : Nat, BinaryPP (Fin n → Bool)
  -- Polynomial witness bit-length degree.
  bitDeg : Nat
  -- Uniform polynomial witness bit-length bound.
  bits_le : ∀ n : Nat, (P n).bits ≤ (n + 2) ^ bitDeg
  -- Uniform clocked `BinaryMachine` transducer computing `(P n).bits` in unary.
  bitsPoly : BMPolyTimeFn (fun x : Word => List.replicate (P x.length).bits true)
  -- Uniform clocked `BinaryMachine` transducer computing `[(P n).accept x r]`.
  accPoly : ∃ Fa : Word → Word, BMPolyTimeFn Fa ∧
    ∀ (n : Nat) (x : Fin n → Bool) (r : Fin (P n).bits → Bool),
      Fa (pairWord (finVecToWord x) (finVecToWord r)) = [(P n).accept x r]

/-- **Clocked Polynomial-Arity `GapFunc` Query Family (`ClockedGapQueryFamily`):**
A uniform family of `m n ≤ (n + 2) ^ c_m` `GapFunc` queries of bit-length `≤ (n + 2) ^ c_b`,
with polynomial-time clocked `BinaryMachine` transducers for `m n`, each query's bit-length
`(gs n i).bits`, and each query's per-path sign `(gs n i).witness x r`. -/
structure ClockedGapQueryFamily where
  -- Polynomial query-count exponent.
  c_m : Nat
  -- Polynomial per-query witness bit-length exponent.
  c_b : Nat
  -- Number of non-adaptive queries at input length `n`.
  m : Nat → Nat
  -- Uniform polynomial query-count bound.
  m_le : ∀ n : Nat, m n ≤ (n + 2) ^ c_m
  -- Uniform clocked transducer computing `m n` in unary.
  mPoly : BMPolyTimeFn (fun x : Word => List.replicate (m x.length) true)
  -- Non-adaptive `GapFunc` queries at input length `n`.
  gs : ∀ n : Nat, Fin (m n) → GapFunc (Fin n → Bool)
  -- Uniform polynomial witness bit-length bound on every query.
  bits_le : ∀ n : Nat, ∀ i : Fin (m n), (gs n i).bits ≤ (n + 2) ^ c_b
  -- Uniform clocked transducer computing `(gs n i).bits` in unary from `(x, 1^i)`.
  qBitsPoly : ∃ Fqb : Word → Word, BMPolyTimeFn Fqb ∧
    ∀ (n : Nat) (x : Fin n → Bool) (i : Fin (m n)),
      Fqb (pairWord (finVecToWord x) (List.replicate i.val true)) =
        List.replicate (gs n i).bits true
  -- Uniform clocked transducer computing `encSign ((gs n i).witness x r)` from `(x, (1^i, r))`.
  qWitPoly : ∃ Fqw : Word → Word, BMPolyTimeFn Fqw ∧
    ∀ (n : Nat) (x : Fin n → Bool) (i : Fin (m n)) (r : Fin (gs n i).bits → Bool),
      Fqw (pairWord (finVecToWord x) (pairWord (List.replicate i.val true) (finVecToWord r))) =
        encSign ((gs n i).witness x r)

/-- **Clocked Deterministic Truth-Table Evaluator (`ClockedDetEvaluator m`):**
A uniform polynomial-time clocked `BinaryMachine` post-processor `E n x v`. -/
structure ClockedDetEvaluator (m : Nat → Nat) where
  -- Deterministic Boolean post-processor on input `x` and answer vector `v`.
  E : ∀ n : Nat, (Fin n → Bool) → (Fin (m n) → Bool) → Bool
  -- Uniform clocked transducer computing `[E n x v]` from `(x, v)`.
  evalPoly : ∃ Fe : Word → Word, BMPolyTimeFn Fe ∧
    ∀ (n : Nat) (x : Fin n → Bool) (v : Fin (m n) → Bool),
      Fe (pairWord (finVecToWord x) (finVecToWord v)) = [E n x v]

/-- **Clocked `GapFunc` Truth-Table Evaluator (`ClockedGapEvaluator m`):**
A uniform polynomial-time clocked `GapFunc` post-processor `Egap n v` of bit-length `≤ (n + 2) ^ c_E`. -/
structure ClockedGapEvaluator (m : Nat → Nat) where
  -- Polynomial witness bit-length exponent for the post-processor.
  c_E : Nat
  -- `GapFunc` post-processor indexed by input length `n` and answer vector `v`.
  Egap : ∀ n : Nat, (Fin (m n) → Bool) → GapFunc (Fin n → Bool)
  -- Uniform polynomial witness bit-length bound.
  bits_le : ∀ n : Nat, ∀ v : Fin (m n) → Bool, (Egap n v).bits ≤ (n + 2) ^ c_E
  -- Uniform clocked transducer computing `(Egap n v).bits` in unary from `(x, v)`.
  bitsPoly : ∃ Feb : Word → Word, BMPolyTimeFn Feb ∧
    ∀ (n : Nat) (x : Fin n → Bool) (v : Fin (m n) → Bool),
      Feb (pairWord (finVecToWord x) (finVecToWord v)) = List.replicate (Egap n v).bits true
  -- Uniform clocked transducer computing `encSign ((Egap n v).witness x r)` from `(x, (v, r))`.
  witPoly : ∃ Few : Word → Word, BMPolyTimeFn Few ∧
    ∀ (n : Nat) (x : Fin n → Bool) (v : Fin (m n) → Bool) (r : Fin (Egap n v).bits → Bool),
      Few (pairWord (finVecToWord x) (pairWord (finVecToWord v) (finVecToWord r))) =
        encSign ((Egap n v).witness x r)

/-- Build a concrete `QTree α Q d` recursively from path-indexed leaf answers and internal queries. -/
def buildPPQTree {α Q : Type} (leafAns : Word → α → Bool)
    (nodeQ : Word → α → Q) : Word → (d : Nat) → QTree α Q d
  | path, 0 => .leaf (leafAns path)
  | path, d + 1 => .branch (nodeQ path)
      (buildPPQTree leafAns nodeQ (path ++ [false]) d)
      (buildPPQTree leafAns nodeQ (path ++ [true]) d)

/-- **Clocked Adaptive `O(log n)`-Query `PP` Tree Family (`ClockedPPQTreeFamily`):**
Repairs Hidden Co-Defect 2A (`InPAdaptiveLogPPFamily`) by clocking the tree depth `D n = O(log n)`,
every internal node's `PP` query bit-length and witness function (addressed by its adaptive answer
path `path : Word` of length `< D n`), and every leaf's deterministic answer (`path.length = D n`). -/
structure ClockedPPQTreeFamily where
  -- Logarithmic depth slope.
  c_d : Nat
  -- Logarithmic depth additive offset.
  c_0 : Nat
  -- Uniform polynomial witness bit-length exponent for internal queries.
  c_b : Nat
  -- Adaptive query depth `D n`.
  D : Nat → Nat
  -- Logarithmic depth bound `D n ≤ c_d * Nat.log 2 (n + 2) + c_0`.
  D_le : ∀ n : Nat, D n ≤ c_d * Nat.log 2 (n + 2) + c_0
  -- Uniform clocked transducer computing `D n` in unary.
  DPoly : BMPolyTimeFn (fun x : Word => List.replicate (D x.length) true)
  -- Path-indexed leaf decision predicate.
  leafAns : ∀ n : Nat, Word → (Fin n → Bool) → Bool
  -- Path-indexed internal `PP` query `GapFunc`.
  nodeQ : ∀ n : Nat, Word → (Fin n → Bool) → GapFunc (Fin n → Bool)
  -- Uniform polynomial witness bit-length bound on every internal query.
  nodeBits_le : ∀ (n : Nat) (path : Word) (x : Fin n → Bool),
    path.length < D n → (nodeQ n path x).bits ≤ (n + 2) ^ c_b
  -- Uniform clocked transducer computing `[leafAns n path x]` from `(x, path)`.
  leafPoly : ∃ Fl : Word → Word, BMPolyTimeFn Fl ∧
    ∀ (n : Nat) (x : Fin n → Bool) (path : Word),
      path.length = D n → Fl (pairWord (finVecToWord x) path) = [leafAns n path x]
  -- Uniform clocked transducer computing `(nodeQ n path x).bits` in unary from `(x, path)`.
  nodeBitsPoly : ∃ Fnb : Word → Word, BMPolyTimeFn Fnb ∧
    ∀ (n : Nat) (x : Fin n → Bool) (path : Word),
      path.length < D n →
        Fnb (pairWord (finVecToWord x) path) = List.replicate (nodeQ n path x).bits true
  -- Uniform clocked transducer computing `encSign ((nodeQ n path x).witness x r)` from `(x, (path, r))`.
  nodeWitPoly : ∃ Fnw : Word → Word, BMPolyTimeFn Fnw ∧
    ∀ (n : Nat) (x : Fin n → Bool) (path : Word),
      path.length < D n →
      ∀ r : Fin (nodeQ n path x).bits → Bool,
        Fnw (pairWord (finVecToWord x) (pairWord path (finVecToWord r))) =
          encSign ((nodeQ n path x).witness x r)

/-- Concrete `PPQTree` realized by a `ClockedPPQTreeFamily` at input length `n`. -/
def ClockedPPQTreeFamily.tree (T : ClockedPPQTreeFamily) (n : Nat) :
    PPQTree (Fin n → Bool) (T.D n) :=
  buildPPQTree (T.leafAns n) (T.nodeQ n) [] (T.D n)

/-- Every `ClockedPPQTreeFamily.tree n` satisfies `PPQTree.BitsLe ((n + 2) ^ T.c_b)`. -/
theorem ClockedPPQTreeFamily.tree_bitsLe (T : ClockedPPQTreeFamily) (n : Nat) :
    PPQTree.BitsLe ((n + 2) ^ T.c_b) (T.tree n) := by
  have haux : ∀ (d : Nat) (path : Word), path.length + d = T.D n →
      PPQTree.BitsLe ((n + 2) ^ T.c_b) (buildPPQTree (T.leafAns n) (T.nodeQ n) path d) := by
    intro d
    induction d with
    | zero => intro _ _; trivial
    | succ d ih =>
        intro path hlen
        refine ⟨fun x => T.nodeBits_le n path x (by omega),
          ih (path ++ [false]) (by simp; omega),
          ih (path ++ [true]) (by simp; omega)⟩
  exact haux (T.D n) [] (Nat.zero_add _)

/-! ### The 12 Clocked FR96 Complexity Classes -/

/-- **Class 1 (`ClockedInPPFamily`):** clocked `PP` via `ClockedGapFamily`. -/
def ClockedInPPFamily (L : LangFamily) : Prop :=
  ∃ G : ClockedGapFamily, ∀ n x, L n x = decide (0 < (G.g n).eval x)

/-- **Class 2 (`ClockedInBinaryPPFamily`):** clocked strictly binary `PP`. -/
def ClockedInBinaryPPFamily (L : LangFamily) : Prop :=
  ∃ B : ClockedBinaryPPFamily, ∀ n x, L n x = (B.P n).decides x

/-- **Class 3 (`ClockedInPTT_PPFamily`):** clocked `P^{PP}_{tt}`. -/
def ClockedInPTT_PPFamily (L : LangFamily) : Prop :=
  ∃ (Q : ClockedGapQueryFamily) (E : ClockedDetEvaluator Q.m),
    ∀ n x, L n x = E.E n x (fun i => decide (0 < (Q.gs n i).eval x))

/-- **Class 4 (`ClockedInBPPTT_PPFamily`):** clocked `BPP^{PP}_{tt}`. -/
def ClockedInBPPTT_PPFamily (L : LangFamily) : Prop :=
  ∃ (Q : ClockedGapQueryFamily) (E : ClockedGapEvaluator Q.m),
    ∀ n x,
      let vStar : Fin (Q.m n) → Bool := fun i => decide (0 < (Q.gs n i).eval x)
      (2 : ℤ) ^ ((n + 2) ^ E.c_E) ≤ 2 * |(E.Egap n vStar).eval x| ∧
      L n x = decide (0 < (E.Egap n vStar).eval x)

/-- **Class 5 (`ClockedInPPTT_PPFamily`):** clocked `PP^{PP}_{tt}`. -/
def ClockedInPPTT_PPFamily (L : LangFamily) : Prop :=
  ∃ (Q : ClockedGapQueryFamily) (E : ClockedGapEvaluator Q.m),
    ∀ n x, L n x = decide (0 < (E.Egap n (fun i => decide (0 < (Q.gs n i).eval x))).eval x)

/-- **Class 6 (`ClockedInNPFamily`):** clocked `NP`. -/
def ClockedInNPFamily (L : LangFamily) : Prop :=
  ∃ (c : Nat) (b : Nat → Nat) (V : ∀ n : Nat, (Fin n → Bool) → (Fin (b n) → Bool) → Bool),
    (∀ n, b n ≤ (n + 2) ^ c) ∧
    BMPolyTimeFn (fun x : Word => List.replicate (b x.length) true) ∧
    (∃ Fv : Word → Word, BMPolyTimeFn Fv ∧
      ∀ (n : Nat) (x : Fin n → Bool) (r : Fin (b n) → Bool),
        Fv (pairWord (finVecToWord x) (finVecToWord r)) = [V n x r]) ∧
    (∀ n x, L n x = true ↔ ∃ r : Fin (b n) → Bool, V n x r = true)

/-- **Class 7 (`ClockedInCeqPFamily`):** clocked `C_=P`. -/
def ClockedInCeqPFamily (L : LangFamily) : Prop :=
  ∃ G : ClockedGapFamily, ∀ n x, L n x = decide ((G.g n).eval x = 0)

/-- **Class 8 (`ClockedInCoCeqPFamily`):** clocked `coC_=P`. -/
def ClockedInCoCeqPFamily (L : LangFamily) : Prop :=
  ∃ G : ClockedGapFamily, ∀ n x, L n x = decide ((G.g n).eval x ≠ 0)

/-- **Class 9 (`ClockedInBPPFamily`):** clocked `BPP`. -/
def ClockedInBPPFamily (L : LangFamily) : Prop :=
  ∃ G : ClockedGapFamily,
    ∀ n x, (2 : ℤ) ^ (G.g n).bits ≤ 2 * |(G.g n).eval x| ∧ L n x = decide (0 < (G.g n).eval x)

/-- **Class 10 (`ClockedInPTT_NPFamily`):** clocked `P^{NP}_{tt} = Θ_2^P`. -/
def ClockedInPTT_NPFamily (L : LangFamily) : Prop :=
  ∃ (c_m c_b : Nat) (m b : Nat → Nat)
    (V : ∀ n : Nat, Fin (m n) → (Fin n → Bool) → (Fin (b n) → Bool) → Bool)
    (E : ClockedDetEvaluator m),
    (∀ n, m n ≤ (n + 2) ^ c_m) ∧
    (∀ n, b n ≤ (n + 2) ^ c_b) ∧
    BMPolyTimeFn (fun x : Word => List.replicate (m x.length) true) ∧
    BMPolyTimeFn (fun x : Word => List.replicate (b x.length) true) ∧
    (∃ Fv : Word → Word, BMPolyTimeFn Fv ∧
      ∀ (n : Nat) (x : Fin n → Bool) (i : Fin (m n)) (r : Fin (b n) → Bool),
        Fv (pairWord (finVecToWord x) (pairWord (List.replicate i.val true) (finVecToWord r))) =
          [V n i x r]) ∧
    (∀ n x, L n x = E.E n x (fun i => decide (∃ r : Fin (b n) → Bool, V n i x r = true)))

/-- **Class 11 (`ClockedInPTT_CeqPFamily`):** clocked `P^{C_=P}_{tt}`. -/
def ClockedInPTT_CeqPFamily (L : LangFamily) : Prop :=
  ∃ (Q : ClockedGapQueryFamily) (E : ClockedDetEvaluator Q.m),
    ∀ n x, L n x = E.E n x (fun i => decide ((Q.gs n i).eval x = 0))

/-- **Class 12 (`ClockedInPAdaptiveLogPPFamily`):** clocked `P^{PP[O(log n)]}` (Co-Defect 2A repair). -/
def ClockedInPAdaptiveLogPPFamily (L : LangFamily) : Prop :=
  ∃ T : ClockedPPQTreeFamily, ∀ n x, L n x = PPQTree.evalPP x (T.tree n)

/-! ### Constructive Inhabitedness & Unconditional Cantor Anti-Collapse -/

/-- Constant-true language family. -/
def constTrueFamily : LangFamily := fun _ _ => true

/-- Constant-false language family. -/
def constFalseFamily : LangFamily := fun _ _ => false

/-- First-bit language family: accepts `x` iff `n > 0` and `x 0 = true`. -/
def firstBitFamily : LangFamily := fun n x =>
  if h : 0 < n then x ⟨0, h⟩ else false

/-- Any clocked deterministic Boolean language family `f : LangFamily` (with `BMPolyTimeFn`
evaluator on `finVecToWord x`) constructively inhabits `ClockedInPPFamily`, `ClockedInBPPFamily`,
`ClockedInNPFamily`, `ClockedInCeqPFamily`, `ClockedInCoCeqPFamily`, and
`ClockedInPAdaptiveLogPPFamily`. -/
theorem clockedDet_inhabits_core_classes (L : LangFamily)
    (hL : ∃ Fl : Word → Word, BMPolyTimeFn Fl ∧
      ∀ (n : Nat) (x : Fin n → Bool), Fl (finVecToWord x) = [L n x]) :
    ClockedInPPFamily L ∧ ClockedInBPPFamily L ∧ ClockedInNPFamily L ∧
    ClockedInCeqPFamily L ∧ ClockedInCoCeqPFamily L ∧ ClockedInPAdaptiveLogPPFamily L := by
  obtain ⟨Fl, hFl_bm, hFl_eq⟩ := hL
  have hFl_core : CorePolyTimeFn Fl := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFl_bm
  have hSign_core : CorePolyTimeFn (fun z =>
      if (Fl (fstWord z)).head? == some true then encSign .pos else encSign .neg) :=
    core_ite (core_comp hFl_core core_fst) (core_const (encSign .pos)) (core_const (encSign .neg))
  let hG_sign : ClockedGapFamily := {
    g := fun n => GapFunc.ofBoolSign (L n)
    bitDeg := 0
    bits_le := fun _ => by simp
    bitsPoly := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [])
    witPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hSign_core, fun n x r => by
      dsimp only [GapFunc.ofBoolSign]
      simp only [fstWord_pairWord, hFl_eq n x]
      rw [ite_headBool]
      exact bool_ite_eq (L n x) _ _ (fun b => encSign (if b then .pos else .neg)) rfl rfl⟩
  }
  have hZero_core : CorePolyTimeFn (fun z =>
      if (Fl (fstWord z)).head? == some true then encSign .zero else encSign .pos) :=
    core_ite (core_comp hFl_core core_fst) (core_const (encSign .zero)) (core_const (encSign .pos))
  let hG_ceq : ClockedGapFamily := {
    g := fun n => GapFunc.ofBool (fun x => !L n x)
    bitDeg := 0
    bits_le := fun _ => by simp
    bitsPoly := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [])
    witPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hZero_core, fun n x r => by
      dsimp only [GapFunc.ofBool]
      simp only [fstWord_pairWord, hFl_eq n x]
      rw [ite_headBool]
      exact bool_ite_eq (L n x) _ _ (fun b => encSign (if !b then .pos else .zero)) rfl rfl⟩
  }
  have hPos_core : CorePolyTimeFn (fun z =>
      if (Fl (fstWord z)).head? == some true then encSign .pos else encSign .zero) :=
    core_ite (core_comp hFl_core core_fst) (core_const (encSign .pos)) (core_const (encSign .zero))
  let hG_coceq : ClockedGapFamily := {
    g := fun n => GapFunc.ofBool (L n)
    bitDeg := 0
    bits_le := fun _ => by simp
    bitsPoly := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [])
    witPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hPos_core, fun n x r => by
      dsimp only [GapFunc.ofBool]
      simp only [fstWord_pairWord, hFl_eq n x]
      rw [ite_headBool]
      exact bool_ite_eq (L n x) _ _ (fun b => encSign (if b then .pos else .zero)) rfl rfl⟩
  }
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hG_sign, fun n x => ?_⟩
    dsimp only [hG_sign]
    rw [GapFunc.eval_ofBoolSign]; cases L n x <;> decide
  · refine ⟨hG_sign, fun n x => ?_⟩
    dsimp only [hG_sign]
    rw [GapFunc.bits_ofBoolSign, GapFunc.eval_ofBoolSign, pow_zero]
    cases L n x <;> decide
  · refine ⟨0, fun _ => 0, fun n x _ => L n x, fun _ => by simp,
      (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const []),
      ⟨fun z => Fl (fstWord z), (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp hFl_core core_fst),
        fun n x _ => by dsimp only; rw [fstWord_pairWord, hFl_eq n x]⟩,
      fun n x => ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩⟩
  · refine ⟨hG_ceq, fun n x => ?_⟩
    dsimp only [hG_ceq]
    rw [GapFunc.eval_ofBool]; cases L n x <;> decide
  · refine ⟨hG_coceq, fun n x => ?_⟩
    dsimp only [hG_coceq]
    rw [GapFunc.eval_ofBool]; cases L n x <;> decide
  · refine ⟨{
      c_d := 0, c_0 := 0, c_b := 0, D := fun _ => 0
      D_le := fun _ => Nat.zero_le _
      DPoly := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [])
      leafAns := fun n _ x => L n x
      nodeQ := fun _ _ _ => GapFunc.zero
      nodeBits_le := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      leafPoly := ⟨fun z => Fl (fstWord z),
        (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp hFl_core core_fst),
        fun n x _ _ => by dsimp only; rw [fstWord_pairWord, hFl_eq n x]⟩
      nodeBitsPoly := ⟨fun _ => [], (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const []),
        fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
      nodeWitPoly := ⟨fun _ => encSign .zero,
        (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const (encSign .zero)),
        fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩ },
      fun _ _ => rfl⟩

/-- `constTrueFamily`, `constFalseFamily`, and `firstBitFamily` all constructively inhabit the
clocked FR96 classes. -/
theorem fr96_clocked_constructive_inhabitedness :
    (ClockedInPPFamily constTrueFamily ∧ ClockedInPAdaptiveLogPPFamily constTrueFamily) ∧
    (ClockedInPPFamily constFalseFamily ∧ ClockedInPAdaptiveLogPPFamily constFalseFamily) ∧
    (ClockedInPPFamily firstBitFamily ∧ ClockedInPAdaptiveLogPPFamily firstBitFamily) := by
  have hT := clockedDet_inhabits_core_classes constTrueFamily
    ⟨fun _ => [true], (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [true]),
      fun _ _ => rfl⟩
  have hF := clockedDet_inhabits_core_classes constFalseFamily
    ⟨fun _ => [false], (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [false]),
      fun _ _ => rfl⟩
  have hFirst : CorePolyTimeFn (fun x : Word => [x.headD false]) :=
    (core_ite core_headBit (core_const [true]) (core_const [false])).of_eq fun x => by
      cases x with | nil => rfl | cons b _ => cases b <;> rfl
  have hB := clockedDet_inhabits_core_classes firstBitFamily
    ⟨fun x => [x.headD false], (corePolyTimeFn_iff_bmPolyTimeFn _).mp hFirst, fun n x => by
      unfold firstBitFamily finVecToWord
      cases n with
      | zero => rfl
      | succ n' => simp [List.ofFn_succ]⟩
  exact ⟨⟨hT.1, hT.2.2.2.2.2⟩, ⟨hF.1, hF.2.2.2.2.2⟩, ⟨hB.1, hB.2.2.2.2.2⟩⟩

/-- Explicit computable Cantor diagonal language family lying outside `ClockedInPPFamily`:
at length `n`, decodes `n` into a pair of clocked `BinaryMachine` transducer witnesses `(pB, cB, dB)`
and `(pW, cW, dW)`, evaluates the induced `GapFunc` on the all-`false` input of length `n`, and
flips the sign bit. -/
def diagNotClockedPP : LangFamily := fun n _ =>
  match Encodable.decode
      (α := BinaryMachine.Program × Nat × Nat × BinaryMachine.Program × Nat × Nat) n with
  | none => false
  | some (pB, cB, dB, pW, cW, dW) =>
      let x0 : Fin n → Bool := fun _ => false
      let xW : Word := finVecToWord x0
      let b : Nat := ((evalTransducer pB xW (cB * (n + 1) ^ dB)).getD []).length
      let g0 : GapFunc (Fin n → Bool) := {
        bits := b
        witness := fun x r =>
          let inp := pairWord (finVecToWord x) (finVecToWord r)
          decSign ((evalTransducer pW inp (cW * (inp.length + 1) ^ dW)).getD [])
      }
      !decide (0 < g0.eval x0)

/-- **Unconditional Anti-Collapse for `ClockedInPPFamily`:**
`diagNotClockedPP` inhabits unclocked `InPPFamily` yet lies strictly outside `ClockedInPPFamily`. -/
theorem fr96_diagNotClockedPP_not_clockedPP :
    InPPFamily diagNotClockedPP ∧ ¬ ClockedInPPFamily diagNotClockedPP := by
  refine ⟨(fr96_all_12_classes_universal diagNotClockedPP).1, ?_⟩
  rintro ⟨G, hG⟩
  obtain ⟨wB⟩ := G.bitsPoly
  obtain ⟨Fw, ⟨wW⟩, hFw⟩ := G.witPoly
  let code : Nat := Encodable.encode (wB.prog, wB.coeff, wB.deg, wW.prog, wW.coeff, wW.deg)
  let x0 : Fin code → Bool := fun _ => false
  have hdec : Encodable.decode
      (α := BinaryMachine.Program × Nat × Nat × BinaryMachine.Program × Nat × Nat) code =
      some (wB.prog, wB.coeff, wB.deg, wW.prog, wW.coeff, wW.deg) := Encodable.encodek _
  have hb_eq : ((evalTransducer wB.prog (finVecToWord x0)
      (wB.coeff * (code + 1) ^ wB.deg)).getD []).length = (G.g code).bits := by
    have hsp := wB.spec (finVecToWord x0)
    have hxlen : (finVecToWord x0).length = code := finVecToWord_length x0
    rw [hxlen] at hsp
    rw [hsp]
    simp
  have hg_eval :
      ({ bits := ((evalTransducer wB.prog (finVecToWord x0)
            (wB.coeff * (code + 1) ^ wB.deg)).getD []).length
         witness := fun x r =>
           let inp := pairWord (finVecToWord x) (finVecToWord r)
           decSign ((evalTransducer wW.prog inp (wW.coeff * (inp.length + 1) ^ wW.deg)).getD [])
       } : GapFunc (Fin code → Bool)).eval x0 = (G.g code).eval x0 := by
    generalize hb_val : ((evalTransducer wB.prog (finVecToWord x0)
      (wB.coeff * (code + 1) ^ wB.deg)).getD []).length = b0 at hb_eq ⊢
    subst hb_eq
    unfold GapFunc.eval
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only
    rw [wW.spec, hFw code x0 r, Option.getD_some, decSign_encSign]
  have hdiag : diagNotClockedPP code x0 = !decide (0 < (G.g code).eval x0) := by
    unfold diagNotClockedPP
    rw [hdec]
    dsimp only
    rw [hg_eval]
  have hagree := hG code x0
  rw [hdiag] at hagree
  cases h : decide (0 < (G.g code).eval x0) <;> simp [h] at hagree

end ClockedFR96Classes

/-! ## Section 4: Clocked `GapFunc` Combinators & Re-Anchored FR96 Theorems -/

section ReAnchoredFR96

/-! ### Bit-Vector Slicing & `WitnessSign` Algebraic Helpers -/

private theorem witnessSign_mul_assoc (a b c : WitnessSign) :
    (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem witnessSign_mul_pos (a : WitnessSign) : a.mul .pos = a := by
  cases a <;> rfl

private theorem finVecToWord_splitLeft {a b : Nat} (r : Fin (a + b) → Bool) :
    finVecToWord (splitLeft a b r) = (finVecToWord r).take a := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp [finVecToWord, splitLeft]

private theorem finVecToWord_splitRight {a b : Nat} (r : Fin (a + b) → Bool) :
    finVecToWord (splitRight a b r) = (finVecToWord r).drop a := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp [finVecToWord, splitRight]

private theorem finVecToWord_append_split {a b : Nat} (r : Fin (a + b) → Bool) :
    finVecToWord r = finVecToWord (splitLeft a b r) ++ finVecToWord (splitRight a b r) := by
  rw [finVecToWord_splitLeft, finVecToWord_splitRight, List.take_append_drop]

private theorem finVecToWord_cons {b : Nat} (r : Fin (b + 1) → Bool) :
    finVecToWord r = r 0 :: finVecToWord (fun i : Fin b => r i.succ) :=
  List.ofFn_succ

private theorem take_finVec_append {b : Nat} (r : Fin b → Bool) (ys : Word) :
    (finVecToWord r ++ ys).take b = finVecToWord r := by
  have h := List.take_left (l₁ := finVecToWord r) (l₂ := ys)
  rw [finVecToWord_length] at h; exact h

private theorem drop_finVec_append {b : Nat} (r : Fin b → Bool) (ys : Word) :
    (finVecToWord r ++ ys).drop b = ys := by
  have h := List.drop_left (l₁ := finVecToWord r) (l₂ := ys)
  rw [finVecToWord_length] at h; exact h

private theorem finVecToWord_cons_eq {m b : Nat} (r : Fin m → Bool) (hm : m = b + 1) :
    finVecToWord r = r ⟨0, by omega⟩ :: finVecToWord (fun i : Fin b => r ⟨i.val + 1, by omega⟩) := by
  refine List.ext_getElem (by simp [hm]) fun i hi1 hi2 => ?_
  cases i with | zero => simp [finVecToWord] | succ j => simp [finVecToWord]

private theorem finVecToWord_split_eq {m a b : Nat} (r : Fin m → Bool) (hm : m = a + b) :
    finVecToWord r =
      finVecToWord (fun i : Fin a => r ⟨i.val, by omega⟩) ++
      finVecToWord (fun i : Fin b => r ⟨a + i.val, by omega⟩) := by
  subst hm; exact finVecToWord_append_split r

private theorem finVecToWord_take_eq {m a b : Nat} (r : Fin m → Bool) (hm : m = a + b) :
    (finVecToWord r).take a = finVecToWord (fun i : Fin a => r ⟨i.val, by omega⟩) := by
  subst hm; exact (finVecToWord_splitLeft r).symm

private theorem finVecToWord_drop_eq {m a b : Nat} (r : Fin m → Bool) (hm : m = a + b) :
    (finVecToWord r).drop a = finVecToWord (fun i : Fin b => r ⟨a + i.val, by omega⟩) := by
  subst hm; exact (finVecToWord_splitRight r).symm

private theorem padTo_witness_congr {α : Type} {g₁ g₂ : GapFunc α} (hg : g₁ = g₂)
    {B : Nat} (h₁ : g₁.bits ≤ B) (h₂ : g₂.bits ≤ B) (x : α) (r : Fin B → Bool) :
    (g₁.padTo B h₁).witness x r = (g₂.padTo B h₂).witness x r := by
  subst hg; rfl

private theorem padTo_witness_eq {α : Type} (g : GapFunc α) (B : Nat) (h : g.bits ≤ B)
    (x : α) (r : Fin B → Bool) :
    (g.padTo B h).witness x r =
      if allFalseW ((finVecToWord r).drop g.bits) then
        g.witness x (fun i : Fin g.bits => r ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩)
      else .zero := by
  unfold GapFunc.padTo GapFunc.castBits GapFunc.pad
  dsimp only
  have hr'_word : finVecToWord (fun i : Fin (g.bits + (B - g.bits)) =>
      r ⟨i.val, by have := i.isLt; omega⟩) = finVecToWord r := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    simp [finVecToWord]
  have hdrop : (finVecToWord r).drop g.bits =
      finVecToWord (splitRight g.bits (B - g.bits)
        (fun i : Fin (g.bits + (B - g.bits)) => r ⟨i.val, by have := i.isLt; omega⟩)) := by
    rw [finVecToWord_splitRight, hr'_word]
  rw [hdrop, allFalseW_finVecToWord]
  by_cases hz : bitsToNat (splitRight g.bits (B - g.bits)
      (fun i : Fin (g.bits + (B - g.bits)) => r ⟨i.val, by have := i.isLt; omega⟩)) = 0
  · simp only [hz, decide_true, ↓reduceIte]; rfl
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem finVecToWord_take_prefix {gB B : Nat} (h : gB ≤ B) (r : Fin B → Bool) :
    finVecToWord (fun i : Fin gB => r ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩) =
      (finVecToWord r).take gB := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
  simp [finVecToWord]

/-! ### Elementary Clocked Combinators (`BinaryPP ↔ PP`, `padOdd`, `exactZeroPred`, `exactNonzeroPred`) -/

/-- Lift a `ClockedBinaryPPFamily` to a `ClockedGapFamily` via `BinaryPP.toGapFunc`. -/
def ClockedGapFamily.ofBinaryPP (B : ClockedBinaryPPFamily) : ClockedGapFamily where
  g := fun n => (B.P n).toGapFunc
  bitDeg := B.bitDeg
  bits_le := B.bits_le
  bitsPoly := B.bitsPoly
  witPoly := by
    obtain ⟨Fa, hFa_bm, hFa_eq⟩ := B.accPoly
    have hFa_core : CorePolyTimeFn Fa := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFa_bm
    refine ⟨fun z => if (Fa z).head? == some true then encSign .pos else encSign .neg,
      (corePolyTimeFn_iff_bmPolyTimeFn _).mp
        (core_ite hFa_core (core_const (encSign .pos)) (core_const (encSign .neg))),
      fun n x r => ?_⟩
    dsimp only [BinaryPP.toGapFunc]
    simp only [hFa_eq n x r]
    rw [ite_headBool]; cases (B.P n).accept x r <;> rfl

/-- Convert a `ClockedGapFamily` to a `ClockedBinaryPPFamily` via `GapFunc.toBinaryPP`
(`+1` witness bit). -/
def ClockedBinaryPPFamily.ofGapFamily (G : ClockedGapFamily) : ClockedBinaryPPFamily where
  P := fun n => (G.g n).toBinaryPP
  bitDeg := G.bitDeg + 2
  bits_le := fun n => by
    have hb : (G.g n).toBinaryPP.bits = (G.g n).bits + 1 := rfl
    rw [hb]
    exact le_trans (Nat.add_le_add_right (G.bits_le n) 1) (poly_add_const_le n G.bitDeg 1)
  bitsPoly := by
    have hb_core : CorePolyTimeFn (fun x : Word => List.replicate (G.g x.length).bits true) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr G.bitsPoly
    exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      ((core_consBit_of hb_core true).of_eq fun x => by
        change true :: List.replicate (G.g x.length).bits true =
          List.replicate ((G.g x.length).bits + 1) true
        rw [List.replicate_succ])
  accPoly := by
    obtain ⟨Fw, hFw_bm, hFw_eq⟩ := G.witPoly
    have hFw_core : CorePolyTimeFn Fw := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFw_bm
    have hs := core_comp hFw_core (core_pair core_fst (core_tailW_of core_snd))
    have hhead : CorePolyTimeFn (fun z => [(sndWord z).headD false]) :=
      (core_ite (core_headBit_of_fr96 core_snd) (core_const [true]) (core_const [false])).of_eq
        fun z => by cases sndWord z with | nil => rfl | cons b _ => cases b <;> rfl
    refine ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_iteBool (core_eq hs (core_const (encSign .pos))) (core_const [true])
        (core_iteBool (core_eq hs (core_const (encSign .neg))) (core_const [false]) hhead)),
      fun n x r => ?_⟩
    dsimp only [GapFunc.toBinaryPP]
    rw [finVecToWord_cons r]
    simp only [fstWord_pairWord, sndWord_pairWord, List.tail_cons, List.headD_cons, hFw_eq n x]
    cases (G.g n).witness x (fun i => r i.succ) <;> rfl

/-- **Clocked Binary `PP` Equivalence (`clocked_inBinaryPPFamily_iff_inPPFamily`):**
`ClockedInBinaryPPFamily L ↔ ClockedInPPFamily L`. -/
theorem clocked_inBinaryPPFamily_iff_inPPFamily (L : LangFamily) :
    ClockedInBinaryPPFamily L ↔ ClockedInPPFamily L := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨ClockedGapFamily.ofBinaryPP B, fun n x => ?_⟩
    rw [hB n x, Bool.eq_iff_iff, decide_eq_true_eq]
    exact (B.P n).decides_iff_pos_gap x
  · rintro ⟨G, hG⟩
    refine ⟨ClockedBinaryPPFamily.ofGapFamily G, fun n x => ?_⟩
    rw [hG n x, Bool.eq_iff_iff, decide_eq_true_eq]
    exact ((G.g n).toBinaryPP_decides_iff x).symm

/-- Word-level `padOdd` witness evaluation given a per-path witness function `Fw`. -/
def padOddWitW (Fw : Word → Word) (x w : Word) : Word :=
  match w with
  | true :: tl => if allFalseW tl then encSign .neg else encSign .zero
  | false :: _ :: rest => Fw (pairWord x rest)
  | _ => encSign .zero

private theorem padOddWitW_eq {α : Type} (g : GapFunc α) (x : α) (xW : Word)
    (Fw : Word → Word)
    (hFw : ∀ r : Fin g.bits → Bool, Fw (pairWord xW (finVecToWord r)) = encSign (g.witness x r))
    (r : Fin g.padOdd.bits → Bool) :
    padOddWitW Fw xW (finVecToWord r) = encSign (g.padOdd.witness x r) := by
  unfold GapFunc.padOdd GapFunc.sub GapFunc.add GapFunc.double GapFunc.one GapFunc.neg at r ⊢
  dsimp only at r ⊢
  rw [finVecToWord_cons_eq r (b := max (g.bits + 1) 0) rfl]
  cases hr0 : r ⟨0, by simp⟩
  · have hr0' : r 0 = false := hr0
    simp only [hr0', Bool.false_eq_true, ↓reduceIte]
    rw [finVecToWord_cons_eq _ (b := g.bits) (Nat.max_zero (g.bits + 1))]
    dsimp only [padOddWitW]
    rw [padTo_witness_eq]
    have hdrop : (finVecToWord (fun i : Fin (max (g.bits + 1) 0) => r i.succ)).drop (g.bits + 1) = [] := by
      rw [List.drop_eq_nil_iff, finVecToWord_length]; omega
    rw [hdrop]; simp only [allFalseW, List.all_nil, ↓reduceIte]
    rw [hFw _]; congr 2
  · have hr0' : r 0 = true := hr0
    simp only [hr0', ↓reduceIte]
    dsimp only [padOddWitW]
    rw [padTo_witness_eq]; simp only [List.drop_zero]
    change (if allFalseW (finVecToWord (fun i => r i.succ)) = true then encSign .neg else encSign .zero) = _
    cases allFalseW (finVecToWord (fun i => r i.succ)) <;> rfl

private theorem core_padOddWitW {Fw : Word → Word} (hFw : CorePolyTimeFn Fw) :
    CorePolyTimeFn (fun z => padOddWitW Fw (fstWord z) (sndWord z)) := by
  have hx := core_fst
  have hw := core_snd
  have htl := core_tailW_of hw
  have hrest := core_tailW_of htl
  have htrue := core_iteBool (core_allFalseW_of htl)
    (core_const (encSign .neg)) (core_const (encSign .zero))
  have hfalse := core_iteBool (core_isNil_of htl) (core_const (encSign .zero))
    (core_comp hFw (core_pair hx hrest))
  exact (core_iteBool (core_isNil_of hw) (core_const (encSign .zero))
    (core_ite (core_headBit_of_fr96 hw) htrue hfalse)).of_eq fun z => by
    unfold padOddWitW
    cases sndWord z with
    | nil => rfl
    | cons b tl =>
        cases b with
        | false => cases tl with | nil => rfl | cons _ _ => rfl
        | true => cases allFalseW tl <;> rfl

private def exactSqWitW (isZeroPred : Bool) (Fb Fw : Word → Word) (x w : Word) : Word :=
  let bU := Fb x
  match w with
  | [] => encSign .zero
  | b :: tl =>
      if b == isZeroPred then
        let rest := tl.tail
        let s1 := Fw (pairWord x (takeU bU rest))
        let s2 := Fw (pairWord x (dropU bU rest))
        let prod := encSignMulW s1 s2
        if isZeroPred then encSignNegW prod else prod
      else
        if allFalseW tl then encSign (if isZeroPred then .pos else .neg) else encSign .zero

private theorem core_exactSqWitW (isZeroPred : Bool) {Fb Fw : Word → Word}
    (hFb : CorePolyTimeFn Fb) (hFw : CorePolyTimeFn Fw) :
    CorePolyTimeFn (fun z => exactSqWitW isZeroPred Fb Fw (fstWord z) (sndWord z)) := by
  have htl := core_tailW_of core_snd
  have hrest := core_tailW_of htl
  have hgb := core_comp hFb core_fst
  have hs1 := core_comp hFw (core_pair core_fst (core_comp core_takeU (core_pair hgb hrest)))
  have hs2 := core_comp hFw (core_pair core_fst (core_comp core_dropU (core_pair hgb hrest)))
  have hmul := core_comp core_encSignMulW (core_pair hs1 hs2)
  cases isZeroPred with
  | true =>
      have hconst := core_iteBool (core_allFalseW_of htl) (core_const (encSign .pos)) (core_const (encSign .zero))
      exact (core_iteBool (core_isNil_of core_snd) (core_const (encSign .zero))
        (core_ite (core_headBit_of_fr96 core_snd) (core_comp core_encSignNegW hmul) hconst)).of_eq fun z => by
        unfold exactSqWitW
        cases sndWord z with
        | nil => rfl
        | cons b tl =>
            cases b <;> simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              fstWord_pairWord, sndWord_pairWord, List.tail_cons]
            · rw [ite_headBool]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
            · rfl
  | false =>
      have hconst := core_iteBool (core_allFalseW_of htl) (core_const (encSign .neg)) (core_const (encSign .zero))
      exact (core_iteBool (core_isNil_of core_snd) (core_const (encSign .zero))
        (core_ite (core_headBit_of_fr96 core_snd) hconst hmul)).of_eq fun z => by
        unfold exactSqWitW
        cases sndWord z with
        | nil => rfl
        | cons b tl =>
            cases b <;> simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              fstWord_pairWord, sndWord_pairWord, List.tail_cons]
            · rfl
            · rw [ite_headBool]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl

private theorem exactSqWitW_exactZero_eq {α : Type} (g : GapFunc α) (x : α) (xW : Word)
    (Fb Fw : Word → Word) (hFb : Fb xW = List.replicate g.bits true)
    (hFw : ∀ r : Fin g.bits → Bool, Fw (pairWord xW (finVecToWord r)) = encSign (g.witness x r))
    (r : Fin g.exactZeroPred.bits → Bool) :
    exactSqWitW true Fb Fw xW (finVecToWord r) = encSign (g.exactZeroPred.witness x r) := by
  let g₁ : GapFunc α := GapFunc.one
  let g₂ : GapFunc α := (g.pow 2).double.neg
  have hb1 : g₁.bits = 0 := rfl
  have hb2 : g₂.bits = g.bits + (g.bits + 0) + 1 := rfl
  let r' : Fin (max g₁.bits g₂.bits + 1) → Bool := r
  change exactSqWitW true Fb Fw xW (finVecToWord r') = encSign ((g₁.add g₂).witness x r')
  rw [finVecToWord_cons_eq r' (b := max g₁.bits g₂.bits) rfl]
  unfold exactSqWitW GapFunc.add; dsimp only
  have hr0_eq : r' ⟨0, Nat.zero_lt_succ _⟩ = r' 0 := rfl
  rw [hr0_eq]
  cases hr0 : r' 0
  · simp only [Bool.false_eq_true, ↓reduceIte, padTo_witness_eq, hb1, List.drop_zero]
    change (if allFalseW (finVecToWord (fun i => r' i.succ)) = true then encSign .pos else encSign .zero) = _
    cases allFalseW (finVecToWord (fun i => r' i.succ)) <;> rfl
  · simp only [↓reduceIte, hFb, padTo_witness_eq]
    have hmax : max g₁.bits g₂.bits = g.bits + (g.bits + 0) + 1 := by rw [hb1, hb2, Nat.zero_max]
    have hdrop0 : (finVecToWord (fun i : Fin (max g₁.bits g₂.bits) => r' i.succ)).drop g₂.bits = [] := by
      rw [List.drop_eq_nil_iff, finVecToWord_length, hmax, hb2]
    rw [hdrop0]; simp only [allFalseW, List.all_nil, ↓reduceIte]
    rw [finVecToWord_cons_eq _ (b := g.bits + (g.bits + 0)) hmax, List.tail_cons,
      takeU_eq_take, dropU_eq_drop, List.length_replicate]
    let rRest : Fin (g.bits + (g.bits + 0)) → Bool :=
      fun i => r' ⟨i.val + 2, by have := i.isLt; omega⟩
    have ht1 : (finVecToWord rRest).take g.bits = finVecToWord (splitLeft g.bits (g.bits + 0) rRest) :=
      (finVecToWord_splitLeft rRest).symm
    have hd1 : (finVecToWord rRest).drop g.bits =
        finVecToWord (splitLeft g.bits 0 (splitRight g.bits (g.bits + 0) rRest)) := by
      rw [finVecToWord_splitLeft, finVecToWord_splitRight, List.take_of_length_le (by simp)]
    change encSignNegW (encSignMulW (Fw (pairWord xW ((finVecToWord rRest).take g.bits)))
      (Fw (pairWord xW ((finVecToWord rRest).drop g.bits)))) = _
    rw [ht1, hd1, hFw, hFw, encSignMulW_encSign, encSignNegW_encSign]
    dsimp only [g₂, GapFunc.neg, GapFunc.double, GapFunc.pow, GapFunc.mul, GapFunc.one]
    rw [witnessSign_mul_pos]; rfl

private theorem exactSqWitW_exactNonzero_eq {α : Type} (g : GapFunc α) (x : α) (xW : Word)
    (Fb Fw : Word → Word) (hFb : Fb xW = List.replicate g.bits true)
    (hFw : ∀ r : Fin g.bits → Bool, Fw (pairWord xW (finVecToWord r)) = encSign (g.witness x r))
    (r : Fin g.exactNonzeroPred.bits → Bool) :
    exactSqWitW false Fb Fw xW (finVecToWord r) = encSign (g.exactNonzeroPred.witness x r) := by
  let g₁ : GapFunc α := (g.pow 2).double
  let g₂ : GapFunc α := GapFunc.one.neg
  have hb1 : g₁.bits = g.bits + (g.bits + 0) + 1 := rfl
  have hb2 : g₂.bits = 0 := rfl
  let r' : Fin (max g₁.bits g₂.bits + 1) → Bool := r
  change exactSqWitW false Fb Fw xW (finVecToWord r') = encSign ((g₁.add g₂).witness x r')
  rw [finVecToWord_cons_eq r' (b := max g₁.bits g₂.bits) rfl]
  unfold exactSqWitW GapFunc.add; dsimp only
  have hr0_eq : r' ⟨0, Nat.zero_lt_succ _⟩ = r' 0 := rfl
  rw [hr0_eq]
  cases hr0 : r' 0
  · simp only [Bool.false_eq_true, ↓reduceIte, hFb, padTo_witness_eq]
    have hmax : max g₁.bits g₂.bits = g.bits + (g.bits + 0) + 1 := by rw [hb1, hb2, Nat.max_zero]
    have hdrop0 : (finVecToWord (fun i : Fin (max g₁.bits g₂.bits) => r' i.succ)).drop g₁.bits = [] := by
      rw [List.drop_eq_nil_iff, finVecToWord_length, hmax, hb1]
    rw [hdrop0]; simp only [allFalseW, List.all_nil, ↓reduceIte]
    rw [finVecToWord_cons_eq _ (b := g.bits + (g.bits + 0)) hmax, List.tail_cons,
      takeU_eq_take, dropU_eq_drop, List.length_replicate]
    let rRest : Fin (g.bits + (g.bits + 0)) → Bool :=
      fun i => r' ⟨i.val + 2, by have := i.isLt; omega⟩
    have ht1 : (finVecToWord rRest).take g.bits = finVecToWord (splitLeft g.bits (g.bits + 0) rRest) :=
      (finVecToWord_splitLeft rRest).symm
    have hd1 : (finVecToWord rRest).drop g.bits =
        finVecToWord (splitLeft g.bits 0 (splitRight g.bits (g.bits + 0) rRest)) := by
      rw [finVecToWord_splitLeft, finVecToWord_splitRight, List.take_of_length_le (by simp)]
    change encSignMulW (Fw (pairWord xW ((finVecToWord rRest).take g.bits)))
      (Fw (pairWord xW ((finVecToWord rRest).drop g.bits))) = _
    rw [ht1, hd1, hFw, hFw, encSignMulW_encSign]
    dsimp only [g₁, GapFunc.double, GapFunc.pow, GapFunc.mul, GapFunc.one]
    rw [witnessSign_mul_pos]; rfl
  · simp only [↓reduceIte, padTo_witness_eq, hb2, List.drop_zero]
    change (if allFalseW (finVecToWord (fun i => r' i.succ)) = true then encSign .neg else encSign .zero) = _
    cases allFalseW (finVecToWord (fun i => r' i.succ)) <;> rfl

private theorem exactSq_bits_bound (n d b : Nat) (hb : b ≤ (n + 2) ^ d) :
    2 * b + 2 ≤ (n + 2) ^ (d + 4) := by
  have h1 : 2 * b ≤ 2 * (n + 2) ^ d := Nat.mul_le_mul_left 2 hb
  have h2 : 2 * (n + 2) ^ d ≤ (n + 2) ^ (d + 1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
  have h3 : (n + 2) ^ (d + 1) + 2 ≤ (n + 2) ^ (d + 4) := by
    simpa [Nat.add_assoc] using poly_add_const_le n (d + 1) 2
  omega

/-- Closure of `ClockedGapFamily` under `exactZeroPred` (`1 - 2 * g(x)^2`, for `C_=P ⊆ PP`). -/
def ClockedGapFamily.exactZeroPred (G : ClockedGapFamily) : ClockedGapFamily where
  g := fun n => (G.g n).exactZeroPred
  bitDeg := G.bitDeg + 4
  bits_le := fun n => by rw [GapFunc.bits_exactZeroPred]; exact exactSq_bits_bound n G.bitDeg _ (G.bits_le n)
  bitsPoly := by
    have hb_core := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr G.bitsPoly
    exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      ((core_consBit_of (core_consBit_of (core_append hb_core hb_core) true) true).of_eq fun x => by
        rw [GapFunc.bits_exactZeroPred, ← List.replicate_add]; simp only [List.replicate_succ, two_mul])
  witPoly := by
    obtain ⟨Fw, hFw_bm, hFw_eq⟩ := G.witPoly
    have hFb := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr G.bitsPoly
    have hFw := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFw_bm
    refine ⟨fun z => exactSqWitW true (fun x => List.replicate (G.g x.length).bits true) Fw
        (fstWord z) (sndWord z),
      (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_exactSqWitW true hFb hFw),
      fun n x r => by
        simp only [fstWord_pairWord, sndWord_pairWord]
        exact exactSqWitW_exactZero_eq (G.g n) x (finVecToWord x) _ Fw
          (by rw [finVecToWord_length]) (hFw_eq n x) r⟩

/-- Closure of `ClockedGapFamily` under `exactNonzeroPred` (`2 * g(x)^2 - 1`, for `coC_=P ⊆ PP`). -/
def ClockedGapFamily.exactNonzeroPred (G : ClockedGapFamily) : ClockedGapFamily where
  g := fun n => (G.g n).exactNonzeroPred
  bitDeg := G.bitDeg + 4
  bits_le := fun n => by rw [GapFunc.bits_exactNonzeroPred]; exact exactSq_bits_bound n G.bitDeg _ (G.bits_le n)
  bitsPoly := by
    have hb_core := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr G.bitsPoly
    exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      ((core_consBit_of (core_consBit_of (core_append hb_core hb_core) true) true).of_eq fun x => by
        rw [GapFunc.bits_exactNonzeroPred, ← List.replicate_add]; simp only [List.replicate_succ, two_mul])
  witPoly := by
    obtain ⟨Fw, hFw_bm, hFw_eq⟩ := G.witPoly
    have hFb := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr G.bitsPoly
    have hFw := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFw_bm
    refine ⟨fun z => exactSqWitW false (fun x => List.replicate (G.g x.length).bits true) Fw
        (fstWord z) (sndWord z),
      (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_exactSqWitW false hFb hFw),
      fun n x r => by
        simp only [fstWord_pairWord, sndWord_pairWord]
        exact exactSqWitW_exactNonzero_eq (G.g n) x (finVecToWord x) _ Fw
          (by rw [finVecToWord_length]) (hFw_eq n x) r⟩

/-! ### Streaming Newman Vector-Indicator Evaluator in `CorePolyTimeFn` -/

/-- Normalize any word to a valid 2-bit `WitnessSign` encoding (identity on `encSign _`). -/
def normSignW (w : Word) : Word :=
  if w == [true, false] then [true, false]
  else if w == [false, true] then [false, true]
  else [false, false]

@[simp] private theorem normSignW_encSign (s : WitnessSign) : normSignW (encSign s) = encSign s := by
  cases s <;> rfl

private theorem normSignW_length (w : Word) : (normSignW w).length = 2 := by
  unfold normSignW; split_ifs <;> rfl

private theorem core_normSignW : CorePolyTimeFn normSignW :=
  core_iteBool (core_eq core_id (core_const [true, false])) (core_const [true, false])
    (core_iteBool (core_eq core_id (core_const [false, true])) (core_const [false, true])
      (core_const [false, false]))

/-- Single factor `h.add (GapFunc.pow2 j)` word-level witness evaluation for odd-padded query `i`
with sign bit `signPos`. -/
def newmanAddPow2W (Fqb Fqw : Word → Word) (x iU jU : Word) (signPos : Bool) (chunk : Word) : Word :=
  let hBitsU := true :: true :: Fqb (pairWord x iU)
  match chunk with
  | [] => encSign .zero
  | true :: r' => if allFalseW (dropU jU r') then encSign .pos else encSign .zero
  | false :: r' =>
      if allFalseW (dropU hBitsU r') then
        let raw := normSignW (padOddWitW
          (fun z => Fqw (pairWord (fstWord z) (pairWord iU (sndWord z))))
          x (takeU hBitsU r'))
        if signPos then raw else encSignNegW raw
      else encSign .zero

private theorem newmanAddPow2W_length (Fqb Fqw : Word → Word) (x iU jU : Word) (signPos : Bool)
    (chunk : Word) : (newmanAddPow2W Fqb Fqw x iU jU signPos chunk).length = 2 := by
  cases chunk with
  | nil => rfl
  | cons b tl =>
      cases b with
      | true =>
          dsimp only [newmanAddPow2W]
          cases allFalseW (dropU jU tl) <;> rfl
      | false =>
          dsimp only [newmanAddPow2W]
          cases allFalseW (dropU (true :: true :: Fqb (pairWord x iU)) tl) with
          | false => rfl
          | true =>
              cases signPos with
              | true => exact normSignW_length _
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; unfold encSignNegW; split_ifs <;> rfl

private theorem newmanAddPow2W_eq {α : Type} (g : GapFunc α) (x : α) (xW iU : Word)
    (Fqb Fqw : Word → Word)
    (hFqb : Fqb (pairWord xW iU) = List.replicate g.bits true)
    (hFqw : ∀ r : Fin g.bits → Bool,
      Fqw (pairWord xW (pairWord iU (finVecToWord r))) = encSign (g.witness x r))
    (signPos : Bool) (j : Nat)
    (r : Fin ((if signPos then g.padOdd else g.padOdd.neg).add (GapFunc.pow2 j)).bits → Bool) :
    newmanAddPow2W Fqb Fqw xW iU (List.replicate j true) signPos (finVecToWord r) =
      encSign (((if signPos then g.padOdd else g.padOdd.neg).add (GapFunc.pow2 j)).witness x r) := by
  let h : GapFunc α := if signPos then g.padOdd else g.padOdd.neg
  have hbits : h.bits = g.bits + 2 := by cases signPos <;> simp [h]
  have hbitsU : (true :: true :: List.replicate g.bits true) = List.replicate h.bits true := by
    rw [hbits, List.replicate_succ, List.replicate_succ]
  change newmanAddPow2W Fqb Fqw xW iU (List.replicate j true) signPos (finVecToWord r) =
    encSign ((h.add (GapFunc.pow2 j)).witness x r)
  unfold GapFunc.add at r ⊢; dsimp only at r ⊢
  rw [finVecToWord_cons_eq r (b := max h.bits j) rfl]
  unfold newmanAddPow2W; dsimp only
  rw [hFqb, hbitsU]
  cases hr0 : r ⟨0, by simp⟩
  · have hr0' : r 0 = false := hr0
    simp only [hr0', Bool.false_eq_true, ↓reduceIte, dropU_eq_drop, takeU_eq_take,
      List.length_replicate]
    rw [padTo_witness_eq]
    change (if allFalseW ((finVecToWord (fun i => r i.succ)).drop h.bits) = true then
      if signPos = true then normSignW (padOddWitW
        (fun z => Fqw (pairWord (fstWord z) (pairWord iU (sndWord z)))) xW
        ((finVecToWord (fun i => r i.succ)).take h.bits))
      else encSignNegW (normSignW (padOddWitW
        (fun z => Fqw (pairWord (fstWord z) (pairWord iU (sndWord z)))) xW
        ((finVecToWord (fun i => r i.succ)).take h.bits))) else encSign .zero) = _
    cases hall : allFalseW ((finVecToWord (fun i => r i.succ)).drop h.bits)
    · rfl
    · simp only [↓reduceIte]
      let rLeft : Fin h.bits → Bool :=
        fun i => r (⟨i.val, Nat.lt_of_lt_of_le i.isLt (le_max_left _ _)⟩ : Fin (max h.bits j)).succ
      have htake : (finVecToWord (fun i => r i.succ)).take h.bits = finVecToWord rLeft :=
        (finVecToWord_take_prefix (le_max_left h.bits j) (fun i => r i.succ)).symm
      rw [htake]
      have hpad_eq : ∀ (rG : Fin g.padOdd.bits → Bool),
          padOddWitW (fun z => Fqw (pairWord (fstWord z) (pairWord iU (sndWord z)))) xW
            (finVecToWord rG) = encSign (g.padOdd.witness x rG) :=
        fun rG => padOddWitW_eq g x xW
          (fun z => Fqw (pairWord (fstWord z) (pairWord iU (sndWord z))))
          (fun r0 => by simp only [fstWord_pairWord, sndWord_pairWord]; exact hFqw r0) rG
      cases signPos with
      | true =>
          simp only [↓reduceIte]; dsimp only [h] at rLeft ⊢
          rw [hpad_eq rLeft, normSignW_encSign]; rfl
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [h, GapFunc.neg] at rLeft ⊢
          rw [hpad_eq rLeft, normSignW_encSign, encSignNegW_encSign]; rfl
  · have hr0' : r 0 = true := hr0
    simp only [hr0', ↓reduceIte, dropU_eq_drop, List.length_replicate]
    rw [padTo_witness_eq]
    change (if allFalseW ((finVecToWord (fun i => r i.succ)).drop j) = true then encSign .pos else encSign .zero) =
      encSign (if allFalseW ((finVecToWord (fun i => r i.succ)).drop j) = true then .pos else .zero)
    cases allFalseW ((finVecToWord (fun i => r i.succ)).drop j) <;> rfl

private theorem core_newmanAddPow2W {Fqb Fqw : Word → Word}
    (hFqb : CorePolyTimeFn Fqb) (hFqw : CorePolyTimeFn Fqw) :
    CorePolyTimeFn (fun q =>
      let r1 := sndWord q; let r2 := sndWord r1; let r3 := sndWord r2
      newmanAddPow2W Fqb Fqw (fstWord q) (fstWord r1) (fstWord r2) ((fstWord r3).headD false) (sndWord r3)) := by
  have hiU := core_fst_of core_snd; have hr2 := core_snd_of core_snd
  have hjU := core_fst_of hr2; have hr3 := core_snd_of hr2
  have hsp := core_fst_of hr3; have hchunk := core_snd_of hr3
  have hbitsU := core_consBit_of (core_consBit_of (core_comp hFqb (core_pair core_fst hiU)) true) true
  have htl := core_tailW_of hchunk
  have htrue := core_iteBool (core_allFalseW_of (core_comp core_dropU (core_pair hjU htl)))
    (core_const (encSign .pos)) (core_const (encSign .zero))
  have hqw_wrap : CorePolyTimeFn (fun z =>
      Fqw (pairWord (fstWord (fstWord z)) (pairWord (sndWord (fstWord z)) (sndWord z)))) :=
    core_comp hFqw (core_pair (core_fst_of core_fst) (core_pair (core_snd_of core_fst) core_snd))
  have hpad_sub : CorePolyTimeFn (fun z =>
      padOddWitW (fun p => Fqw (pairWord (fstWord p) (pairWord (sndWord (fstWord z)) (sndWord p))))
        (fstWord (fstWord z)) (sndWord z)) := by
    have htl' := core_tailW_of core_snd
    have htr' := core_iteBool (core_allFalseW_of htl') (core_const (encSign .neg)) (core_const (encSign .zero))
    have hfa' := core_iteBool (core_isNil_of htl') (core_const (encSign .zero))
      (core_comp hqw_wrap (core_pair core_fst (core_tailW_of htl')))
    exact (core_iteBool (core_isNil_of core_snd) (core_const (encSign .zero))
      (core_ite (core_headBit_of_fr96 core_snd) htr' hfa')).of_eq fun z => by
      unfold padOddWitW
      cases sndWord z with
      | nil => rfl
      | cons b tl =>
          cases b with
          | false => cases tl with | nil => rfl | cons _ _ => simp
          | true => cases allFalseW tl <;> rfl
  have hraw := core_comp core_normSignW (core_comp hpad_sub (core_pair (core_pair core_fst hiU)
    (core_comp core_takeU (core_pair hbitsU htl))))
  have hsigned := core_ite (core_headBit_of_fr96 hsp) hraw (core_comp core_encSignNegW hraw)
  have hfalse := core_iteBool (core_allFalseW_of (core_comp core_dropU (core_pair hbitsU htl)))
    hsigned (core_const (encSign .zero))
  exact (core_iteBool (core_isNil_of hchunk) (core_const (encSign .zero))
    (core_ite (core_headBit_of_fr96 hchunk) htrue hfalse)).of_eq fun q => by
    dsimp only; unfold newmanAddPow2W
    cases sndWord (sndWord (sndWord (sndWord q))) with
    | nil => rfl
    | cons b tl =>
        cases b with
        | true =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              fstWord_pairWord, sndWord_pairWord, List.tail_cons]
            rw [ite_headBool]; simp only [↓reduceIte]
        | false =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              fstWord_pairWord, sndWord_pairWord, List.tail_cons]
            rw [ite_headBool]; simp only [Bool.false_eq_true, ↓reduceIte]
            cases allFalseW (dropU (true :: true :: Fqb (pairWord (fstWord q) (fstWord (sndWord q)))) tl) with
            | false => rfl
            | true =>
                simp only [↓reduceIte]
                cases fstWord (sndWord (sndWord (sndWord q))) with
                | nil =>
                    simp only [List.head?_nil, List.headD_nil, Bool.false_eq_true, ↓reduceIte]; rfl
                | cons sb _ =>
                    cases sb <;> (rw [ite_headBool]; simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte])

private def newmanFactorStep (Fqb Fqw : Word → Word) (_ : Bool) (acc ctx : Word) : Word :=
  let remD := fstWord acc
  let st := sndWord acc
  let signW := fstWord st
  let rj := sndWord st
  let rem := fstWord rj
  let jU := sndWord rj
  if remD.isEmpty then acc
  else
    let x := fstWord ctx
    let c1 := sndWord ctx
    let iU := fstWord c1
    let c2 := sndWord c1
    let signPosW := fstWord c2
    let hBitsU := true :: true :: Fqb (pairWord x iU)
    let lenU := true :: unaryMaxW hBitsU jU
    let chunk := takeU lenU rem
    let rem' := dropU lenU rem
    let sj := newmanAddPow2W Fqb Fqw x iU jU (signPosW.headD false) chunk
    pairWord remD.tail (pairWord (encSignMulW signW sj) (pairWord rem' (true :: jU)))

/-- Streaming word-level evaluator for `h.newmanFactor d` given packed context
`ctx = pairWord x (pairWord iU (pairWord signPosW dU))`, returning `pairWord signW' rem'`. -/
def evalNewmanFactorStreamW (Fqb Fqw : Word → Word) (ctx signW rem : Word) : Word :=
  let dU := sndWord (sndWord (sndWord ctx))
  let fin := dU.foldl (fun acc b => newmanFactorStep Fqb Fqw b acc ctx)
    (pairWord dU (pairWord signW (pairWord rem [])))
  pairWord (fstWord (sndWord fin)) (fstWord (sndWord (sndWord fin)))

private theorem newmanFactorStep_foldl {α : Type} (Fqb Fqw : Word → Word)
    (g : GapFunc α) (x : α) (xW iU : Word) (signPos : Bool)
    (hFqb : Fqb (pairWord xW iU) = List.replicate g.bits true)
    (hFqw : ∀ r : Fin g.bits → Bool,
      Fqw (pairWord xW (pairWord iU (finVecToWord r))) = encSign (g.witness x r))
    (ctx : Word) (hctx : fstWord ctx = xW ∧ fstWord (sndWord ctx) = iU ∧
      fstWord (sndWord (sndWord ctx)) = [signPos]) :
    ∀ (k : Nat) (f : Nat → Nat), (∀ n, f (n + 1) = f n + 1) → ∀ (accSign : WitnessSign) (tail : Word)
      (r : Fin (GapFunc.finProd fun j : Fin k =>
        (if signPos then g.padOdd else g.padOdd.neg).add (GapFunc.pow2 (f j.val))).bits → Bool),
      (List.replicate k true).foldl (fun acc b => newmanFactorStep Fqb Fqw b acc ctx)
        (pairWord (List.replicate k true)
          (pairWord (encSign accSign) (pairWord (finVecToWord r ++ tail) (List.replicate (f 0) true)))) =
      pairWord []
        (pairWord (encSign (accSign.mul
          ((GapFunc.finProd fun j : Fin k =>
            (if signPos then g.padOdd else g.padOdd.neg).add (GapFunc.pow2 (f j.val))).witness x r)))
          (pairWord tail (List.replicate (f 0 + k) true)))
  | 0, f, _hf, accSign, tail, r => by
      have hr : finVecToWord r = [] := List.eq_nil_of_length_eq_zero (finVecToWord_length r)
      rw [hr]; simp [GapFunc.finProd, GapFunc.one, witnessSign_mul_pos]
  | k + 1, f, hf, accSign, tail, r => by
      let h : GapFunc α := if signPos then g.padOdd else g.padOdd.neg
      let f0 : GapFunc α := h.add (GapFunc.pow2 (f 0))
      let fRest : GapFunc α := GapFunc.finProd fun j : Fin k => h.add (GapFunc.pow2 ((f ∘ Nat.succ) j.val))
      let r0 : Fin f0.bits → Bool := splitLeft f0.bits fRest.bits r
      let rRest : Fin fRest.bits → Bool := splitRight f0.bits fRest.bits r
      have hsplit : finVecToWord r ++ tail = finVecToWord r0 ++ (finVecToWord rRest ++ tail) := by
        rw [finVecToWord_split_eq r (a := f0.bits) (b := fRest.bits) rfl, List.append_assoc]; rfl
      have hbits_h : h.bits = g.bits + 2 := by cases signPos <;> simp [h]
      have hlen0 : (true :: unaryMaxW (true :: true :: Fqb (pairWord xW iU)) (List.replicate (f 0) true)).length =
          f0.bits := by
        rw [hFqb, show true :: true :: List.replicate g.bits true = List.replicate h.bits true by
          rw [hbits_h, List.replicate_succ, List.replicate_succ], unaryMaxW_replicate]
        simp [f0]
      have htake : takeU (true :: unaryMaxW (true :: true :: Fqb (pairWord xW iU)) (List.replicate (f 0) true))
          (finVecToWord r0 ++ (finVecToWord rRest ++ tail)) = finVecToWord r0 := by
        rw [takeU_eq_take, hlen0, take_finVec_append]
      have hdrop : dropU (true :: unaryMaxW (true :: true :: Fqb (pairWord xW iU)) (List.replicate (f 0) true))
          (finVecToWord r0 ++ (finVecToWord rRest ++ tail)) = finVecToWord rRest ++ tail := by
        rw [dropU_eq_drop, hlen0, drop_finVec_append]
      have hst : newmanFactorStep Fqb Fqw true
          (pairWord (true :: List.replicate k true)
            (pairWord (encSign accSign) (pairWord (finVecToWord r ++ tail) (List.replicate (f 0) true))))
          ctx =
        pairWord (List.replicate k true)
          (pairWord (encSign (accSign.mul (f0.witness x r0)))
            (pairWord (finVecToWord rRest ++ tail) (List.replicate ((f ∘ Nat.succ) 0) true))) := by
        unfold newmanFactorStep
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, List.tail_cons, hctx.1, hctx.2.1, hctx.2.2, List.headD_cons]
        rw [hsplit, htake, hdrop, newmanAddPow2W_eq g x xW iU Fqb Fqw hFqb hFqw signPos (f 0) r0,
          encSignMulW_encSign, Function.comp_apply, hf 0, List.replicate_succ]
      rw [List.replicate_succ (n := k), List.foldl_cons, hst]
      have hih := newmanFactorStep_foldl Fqb Fqw g x xW iU signPos hFqb hFqw ctx hctx
        k (f ∘ Nat.succ) (fun n => hf (n + 1)) (accSign.mul (f0.witness x r0)) tail rRest
      rw [hih, witnessSign_mul_assoc, Function.comp_apply, hf 0, show f 0 + 1 + k = f 0 + (k + 1) by omega]
      rfl

private theorem evalNewmanFactorStreamW_eq {α : Type} (Fqb Fqw : Word → Word)
    (g : GapFunc α) (x : α) (xW iU : Word) (signPos : Bool) (d : Nat)
    (hFqb : Fqb (pairWord xW iU) = List.replicate g.bits true)
    (hFqw : ∀ r : Fin g.bits → Bool,
      Fqw (pairWord xW (pairWord iU (finVecToWord r))) = encSign (g.witness x r))
    (accSign : WitnessSign) (tail : Word)
    (r : Fin ((if signPos then g.padOdd else g.padOdd.neg).newmanFactor d).bits → Bool) :
    evalNewmanFactorStreamW Fqb Fqw
      (pairWord xW (pairWord iU (pairWord [signPos] (List.replicate d true))))
      (encSign accSign) (finVecToWord r ++ tail) =
      pairWord (encSign (accSign.mul
        (((if signPos then g.padOdd else g.padOdd.neg).newmanFactor d).witness x r))) tail := by
  unfold GapFunc.newmanFactor at r ⊢
  unfold evalNewmanFactorStreamW; dsimp only; simp only [sndWord_pairWord]
  have h := newmanFactorStep_foldl Fqb Fqw g x xW iU signPos hFqb hFqw
    (pairWord xW (pairWord iU (pairWord [signPos] (List.replicate d true))))
    ⟨by simp, by simp, by simp⟩ d id (fun _ => rfl) accSign tail r
  dsimp only [id, List.replicate] at h
  rw [h]; simp

private theorem core_evalNewmanFactorStreamW {Fqb Fqw : Word → Word}
    (hFqb : CorePolyTimeFn Fqb) (hFqw : CorePolyTimeFn Fqw) :
    CorePolyTimeFn (fun q =>
      evalNewmanFactorStreamW Fqb Fqw (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
  have hacc := core_fst_of core_snd
  have hctx_u := core_fst_of (core_snd_of core_snd)
  have hremD := core_fst_of hacc
  have hst := core_snd_of hacc
  have hsignW := core_fst_of hst
  have hrj := core_snd_of hst
  have hrem := core_fst_of hrj
  have hjU := core_snd_of hrj
  have hx := core_fst_of hctx_u
  have hc1 := core_snd_of hctx_u
  have hiU := core_fst_of hc1
  have hspW := core_fst_of (core_snd_of hc1)
  have hbitsU := core_consBit_of (core_consBit_of (core_comp hFqb (core_pair hx hiU)) true) true
  have hlenU := core_consBit_of (core_comp core_unaryMaxW (core_pair hbitsU hjU)) true
  have hchunk := core_comp core_takeU (core_pair hlenU hrem)
  have hrem' := core_comp core_dropU (core_pair hlenU hrem)
  have hsj := core_comp (core_newmanAddPow2W hFqb hFqw)
    (core_pair hx (core_pair hiU (core_pair hjU (core_pair hspW hchunk))))
  have hmul := core_comp core_encSignMulW (core_pair hsignW hsj)
  let stepF : Bool → Word → Word → Word := fun b acc u =>
    newmanFactorStep Fqb Fqw b acc (fstWord u)
  have hstep : CorePolyTimeFn (fun q =>
      stepF ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_isNil_of hremD) hacc
      (core_pair (core_tailW_of hremD)
        (core_pair hmul (core_pair hrem' (core_consBit_of hjU true))))).of_eq fun q => by
      dsimp only [stepF, newmanFactorStep]
      cases h : fstWord (fstWord (sndWord q)) with
      | nil => simp [h]
      | cons _ _ => simp [h, fstWord_pairWord, sndWord_pairWord]
  have hdU_in := core_snd_of (core_snd_of (core_snd_of core_fst))
  have hinit := core_pair hdU_in
    (core_pair (core_fst_of core_snd) (core_pair (core_snd_of core_snd) (core_const [])))
  have hloop := core_loopBits_bounded (stepFn := stepF) hdU_in hinit hstep
    (fun u acc => ∃ remD signW rem jU,
      acc = pairWord remD (pairWord signW (pairWord rem jU)) ∧
      remD.length + jU.length ≤ u.length ∧
      signW.length ≤ (fstWord (sndWord u)).length + 2 ∧
      rem.length ≤ u.length) 12 1
    (fun u => ⟨sndWord (sndWord (sndWord (fstWord u))), fstWord (sndWord u),
      sndWord (sndWord u), [], rfl,
      by have := sndWord_length_le (sndWord (sndWord (fstWord u)))
         have := sndWord_length_le (sndWord (fstWord u))
         have := sndWord_length_le (fstWord u)
         have := fstWord_length_le u
         simp only [List.length_nil, Nat.add_zero]; omega,
      by omega,
      le_trans (sndWord_length_le (sndWord u)) (sndWord_length_le u)⟩)
    (fun u _ acc ⟨remD, signW, rem, jU, hacc, hdj, hsg, hrm⟩ => by
      subst hacc
      have hsg_u : (fstWord (sndWord u)).length ≤ u.length :=
        le_trans (fstWord_length_le (sndWord u)) (sndWord_length_le u)
      have hlen_bd : (pairWord remD (pairWord signW (pairWord rem jU))).length ≤
          12 * (u.length + 1) ^ 1 := by
        simp only [pairWord_length, Nat.pow_one]; omega
      refine ⟨hlen_bd, ?_⟩
      cases remD with
      | nil => exact ⟨[], signW, rem, jU, by simp [stepF, newmanFactorStep], hdj, hsg, hrm⟩
      | cons _ rs =>
          dsimp only [stepF, newmanFactorStep]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.tail_cons]
          refine ⟨rs, _, _, true :: jU, rfl,
            by simp only [List.length_cons] at hdj ⊢; omega, ?_, ?_⟩
          · have hmul_len : ∀ a b : Word, b.length = 2 → (encSignMulW a b).length = 2 := by
              intro a b hb; unfold encSignMulW encSignNegW; split_ifs <;> simp [hb]
            rw [hmul_len _ _ (newmanAddPow2W_length Fqb Fqw _ _ _ _ _)]; omega
          · rw [dropU_eq_drop]; exact le_trans (length_drop_le_self _ _) hrm)
  exact core_pair (core_fst_of (core_snd_of hloop))
    (core_fst_of (core_snd_of (core_snd_of hloop)))

private theorem evalNewmanFactorStreamW_bounds (Fqb Fqw : Word → Word)
    (ctx signW rem : Word) (hsg : signW.length = 2) :
    (fstWord (evalNewmanFactorStreamW Fqb Fqw ctx signW rem)).length = 2 ∧
    (sndWord (evalNewmanFactorStreamW Fqb Fqw ctx signW rem)).length ≤ rem.length := by
  have hgen : ∀ (ys remD sW rm jU : Word), sW.length = 2 →
      let fin := ys.foldl (fun acc b => newmanFactorStep Fqb Fqw b acc ctx)
        (pairWord remD (pairWord sW (pairWord rm jU)))
      (fstWord (sndWord fin)).length = 2 ∧ (fstWord (sndWord (sndWord fin))).length ≤ rm.length := by
    intro ys
    induction ys with
    | nil => intro remD sW rm jU hs; simp [hs]
    | cons c ys ih =>
        intro remD sW rm jU hs
        cases remD with
        | nil =>
            have h1 : newmanFactorStep Fqb Fqw c (pairWord [] (pairWord sW (pairWord rm jU))) ctx =
                pairWord [] (pairWord sW (pairWord rm jU)) := by simp [newmanFactorStep]
            rw [List.foldl_cons, h1]; exact ih [] sW rm jU hs
        | cons hd rs =>
            have hmul_len : ∀ a b : Word, b.length = 2 → (encSignMulW a b).length = 2 := by
              intro a b hb; unfold encSignMulW encSignNegW; split_ifs <;> simp [hb]
            let lenU := true :: unaryMaxW (true :: true :: Fqb (pairWord (fstWord ctx)
              (fstWord (sndWord ctx)))) jU
            let s1 := encSignMulW sW (newmanAddPow2W Fqb Fqw (fstWord ctx)
              (fstWord (sndWord ctx)) jU ((fstWord (sndWord (sndWord ctx))).headD false)
              (takeU lenU rm))
            let rm1 := dropU lenU rm
            have h1 : newmanFactorStep Fqb Fqw c
                (pairWord (hd :: rs) (pairWord sW (pairWord rm jU))) ctx =
              pairWord rs (pairWord s1 (pairWord rm1 (true :: jU))) := by
              simp [newmanFactorStep, s1, rm1, lenU]
            rw [List.foldl_cons, h1]
            have hres := ih rs s1 rm1 (true :: jU)
              (hmul_len sW _ (newmanAddPow2W_length Fqb Fqw _ _ _ _ _))
            refine ⟨hres.1, le_trans hres.2 ?_⟩
            dsimp only [rm1]; rw [dropU_eq_drop]; exact length_drop_le_self _ _
  unfold evalNewmanFactorStreamW
  simpa using hgen (sndWord (sndWord (sndWord ctx))) (sndWord (sndWord (sndWord ctx))) signW rem [] hsg

/-- Streaming word-level evaluator for `h.newmanSq d t = (h.newmanFactor d).pow (2 * t)` given
packed context `ctx = pairWord x (pairWord iU (pairWord signPosW (pairWord dU t2U)))`. -/
def evalNewmanSqStreamW (Fqb Fqw : Word → Word) (ctx signW rem : Word) : Word :=
  let x := fstWord ctx
  let c1 := sndWord ctx
  let iU := fstWord c1
  let c2 := sndWord c1
  let sp := fstWord c2
  let c3 := sndWord c2
  let dU := fstWord c3
  let t2U := sndWord c3
  let fCtx := pairWord x (pairWord iU (pairWord sp dU))
  t2U.foldl (fun sr _ => evalNewmanFactorStreamW Fqb Fqw fCtx (fstWord sr) (sndWord sr))
    (pairWord (normSignW signW) rem)

private theorem evalNewmanSqStreamW_eq {α : Type} (Fqb Fqw : Word → Word)
    (g : GapFunc α) (x : α) (xW iU : Word) (signPos : Bool) (d : Nat)
    (hFqb : Fqb (pairWord xW iU) = List.replicate g.bits true)
    (hFqw : ∀ r : Fin g.bits → Bool,
      Fqw (pairWord xW (pairWord iU (finVecToWord r))) = encSign (g.witness x r)) :
    ∀ (e : Nat) (accSign : WitnessSign) (tail : Word)
      (r : Fin (((if signPos then g.padOdd else g.padOdd.neg).newmanFactor d).pow e).bits → Bool),
      evalNewmanSqStreamW Fqb Fqw
        (pairWord xW (pairWord iU (pairWord [signPos]
          (pairWord (List.replicate d true) (List.replicate e true)))))
        (encSign accSign) (finVecToWord r ++ tail) =
      pairWord (encSign (accSign.mul
        ((((if signPos then g.padOdd else g.padOdd.neg).newmanFactor d).pow e).witness x r))) tail
  | 0, accSign, tail, r => by
      have hr : finVecToWord r = [] := List.eq_nil_of_length_eq_zero (finVecToWord_length r)
      rw [hr]; simp [evalNewmanSqStreamW, GapFunc.pow, GapFunc.one, witnessSign_mul_pos]
  | e + 1, accSign, tail, r => by
      let h : GapFunc α := (if signPos then g.padOdd else g.padOdd.neg).newmanFactor d
      let r0 : Fin h.bits → Bool := splitLeft h.bits (h.pow e).bits r
      let rRest : Fin (h.pow e).bits → Bool := splitRight h.bits (h.pow e).bits r
      have hsplit : finVecToWord r ++ tail = finVecToWord r0 ++ (finVecToWord rRest ++ tail) := by
        rw [finVecToWord_split_eq r (a := h.bits) (b := (h.pow e).bits) rfl, List.append_assoc]; rfl
      unfold evalNewmanSqStreamW
      simp only [fstWord_pairWord, sndWord_pairWord, normSignW_encSign]
      rw [List.replicate_succ (n := e), List.foldl_cons, fstWord_pairWord, sndWord_pairWord, hsplit,
        evalNewmanFactorStreamW_eq Fqb Fqw g x xW iU signPos d hFqb hFqw accSign _ r0]
      have hih := evalNewmanSqStreamW_eq Fqb Fqw g x xW iU signPos d hFqb hFqw
        e (accSign.mul (h.witness x r0)) tail rRest
      unfold evalNewmanSqStreamW at hih
      simp only [fstWord_pairWord, sndWord_pairWord, normSignW_encSign] at hih
      rw [hih, witnessSign_mul_assoc]
      rfl

private theorem evalNewmanSqStreamW_bounds (Fqb Fqw : Word → Word)
    (ctx signW rem : Word) :
    ∃ s' r', evalNewmanSqStreamW Fqb Fqw ctx signW rem = pairWord s' r' ∧
      s'.length = 2 ∧ r'.length ≤ rem.length := by
  unfold evalNewmanSqStreamW
  dsimp only
  let fCtx := pairWord (fstWord ctx) (pairWord (fstWord (sndWord ctx))
    (pairWord (fstWord (sndWord (sndWord ctx))) (fstWord (sndWord (sndWord (sndWord ctx))))))
  have haux : ∀ (ts sW rm : Word), sW.length = 2 →
      ∃ s' r', ts.foldl (fun sr _ => evalNewmanFactorStreamW Fqb Fqw fCtx (fstWord sr) (sndWord sr))
          (pairWord sW rm) = pairWord s' r' ∧ s'.length = 2 ∧ r'.length ≤ rm.length := by
    intro ts
    induction ts with
    | nil => intro sW rm hs; exact ⟨sW, rm, rfl, hs, le_rfl⟩
    | cons _ ts ih =>
        intro sW rm hs
        rw [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        have hb := evalNewmanFactorStreamW_bounds Fqb Fqw fCtx sW rm hs
        have hp : evalNewmanFactorStreamW Fqb Fqw fCtx sW rm =
            pairWord (fstWord (evalNewmanFactorStreamW Fqb Fqw fCtx sW rm))
              (sndWord (evalNewmanFactorStreamW Fqb Fqw fCtx sW rm)) := by
          unfold evalNewmanFactorStreamW; simp
        rw [hp]
        obtain ⟨s', r', hfold, hs', hr'⟩ := ih _ _ hb.1
        exact ⟨s', r', hfold, hs', le_trans hr' hb.2⟩
  exact haux (sndWord (sndWord (sndWord (sndWord ctx)))) (normSignW signW) rem (normSignW_length _)

private theorem core_evalNewmanSqStreamW {Fqb Fqw : Word → Word}
    (hFqb : CorePolyTimeFn Fqb) (hFqw : CorePolyTimeFn Fqw) :
    CorePolyTimeFn (fun q =>
      evalNewmanSqStreamW Fqb Fqw (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
  have hctx_u := core_fst_of (core_snd_of core_snd)
  have hx := core_fst_of hctx_u
  have hc1 := core_snd_of hctx_u
  have hiU := core_fst_of hc1
  have hc2 := core_snd_of hc1
  have hspW := core_fst_of hc2
  have hdU := core_fst_of (core_snd_of hc2)
  have hfacCtx := core_pair hx (core_pair hiU (core_pair hspW hdU))
  let stepS : Bool → Word → Word → Word := fun _ acc u =>
    let c := fstWord u
    let fCtx := pairWord (fstWord c) (pairWord (fstWord (sndWord c))
      (pairWord (fstWord (sndWord (sndWord c))) (fstWord (sndWord (sndWord (sndWord c))))))
    evalNewmanFactorStreamW Fqb Fqw fCtx (fstWord acc) (sndWord acc)
  have hstep : CorePolyTimeFn (fun q =>
      stepS ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_comp (core_evalNewmanFactorStreamW hFqb hFqw)
      (core_pair hfacCtx (core_fst_of core_snd))).of_eq fun _ => by simp [stepS]
  have ht2U := core_snd_of (core_snd_of (core_snd_of (core_snd_of core_fst)))
  have hinit := core_pair (core_comp core_normSignW (core_fst_of core_snd)) (core_snd_of core_snd)
  exact core_loopBits_bounded (stepFn := stepS) ht2U hinit hstep
    (fun u acc => ∃ sW rm, acc = pairWord sW rm ∧ sW.length = 2 ∧ rm.length ≤ u.length) 5 1
    (fun u => ⟨normSignW (fstWord (sndWord u)), sndWord (sndWord u), rfl, normSignW_length _,
      le_trans (sndWord_length_le (sndWord u)) (sndWord_length_le u)⟩)
    (fun u _ acc ⟨sW, rm, hacc, hs, hr⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      let c := fstWord u
      let fCtx := pairWord (fstWord c) (pairWord (fstWord (sndWord c))
        (pairWord (fstWord (sndWord (sndWord c))) (fstWord (sndWord (sndWord (sndWord c))))))
      have hb := evalNewmanFactorStreamW_bounds Fqb Fqw fCtx sW rm hs
      refine ⟨_, _, ?_, hb.1, le_trans hb.2 hr⟩
      dsimp only [stepS, fCtx, c]; simp only [fstWord_pairWord, sndWord_pairWord]
      unfold evalNewmanFactorStreamW; simp)

private def newmanVecStep (Fqb Fqw : Word → Word) (_ : Bool) (acc ctx : Word) : Word :=
  let vRem := fstWord acc
  let st := sndWord acc
  let iU := fstWord st
  let sr := sndWord st
  let signW := fstWord sr
  let rem := sndWord sr
  if vRem.isEmpty then acc
  else
    let sqCtx := pairWord (fstWord ctx) (pairWord iU (pairWord [vRem.headD false] (sndWord ctx)))
    let nextSR := evalNewmanSqStreamW Fqb Fqw sqCtx signW rem
    pairWord vRem.tail (pairWord (true :: iU) nextSR)

/-- Streaming word-level evaluator for `GapFunc.newmanVecIndNum d t gsOdd v` given packed context
`ctx = pairWord x (pairWord dU t2U)`, returning `pairWord signW' remFinal`. -/
def evalNewmanVecStreamW (Fqb Fqw : Word → Word) (ctx v rem : Word) : Word :=
  let fin := v.foldl (fun acc b => newmanVecStep Fqb Fqw b acc ctx)
    (pairWord v (pairWord [] (pairWord (encSign .pos) rem)))
  sndWord (sndWord fin)

private theorem newmanVecStep_foldl {α : Type} (Fqb Fqw : Word → Word) (x : α) (xW : Word) (d t : Nat)
    (ctx : Word)
    (hctx : fstWord ctx = xW ∧
      sndWord ctx = pairWord (List.replicate d true) (List.replicate (2 * t) true)) :
    ∀ (k : Nat) (gs : Fin k → GapFunc α) (i0 : Nat)
      (_ : ∀ j : Fin k, Fqb (pairWord xW (List.replicate (i0 + j.val) true)) = List.replicate (gs j).bits true)
      (_ : ∀ (j : Fin k) (r : Fin (gs j).bits → Bool),
        Fqw (pairWord xW (pairWord (List.replicate (i0 + j.val) true) (finVecToWord r))) = encSign ((gs j).witness x r))
      (v : Fin k → Bool) (accSign : WitnessSign) (tail : Word)
      (r : Fin (GapFunc.finProd fun j : Fin k => (gs j).padOdd.newmanIndNum d t (v j)).bits → Bool),
      (finVecToWord v).foldl (fun acc b => newmanVecStep Fqb Fqw b acc ctx)
        (pairWord (finVecToWord v)
          (pairWord (List.replicate i0 true) (pairWord (encSign accSign) (finVecToWord r ++ tail)))) =
      pairWord []
        (pairWord (List.replicate (i0 + k) true)
          (pairWord (encSign (accSign.mul
            ((GapFunc.finProd fun j : Fin k => (gs j).padOdd.newmanIndNum d t (v j)).witness x r))) tail))
  | 0, _, i0, _, _, v, accSign, tail, r => by
      have hv : finVecToWord v = [] := List.eq_nil_of_length_eq_zero (finVecToWord_length v)
      have hr : finVecToWord r = [] := List.eq_nil_of_length_eq_zero (finVecToWord_length r)
      rw [hv, hr]; simp [GapFunc.finProd, GapFunc.one, witnessSign_mul_pos]
  | k + 1, gs, i0, hFqb, hFqw, v, accSign, tail, r => by
      let f0 : GapFunc α := (gs 0).padOdd.newmanIndNum d t (v 0)
      let fRest : GapFunc α := GapFunc.finProd fun j : Fin k => (gs j.succ).padOdd.newmanIndNum d t (v j.succ)
      let r0 : Fin f0.bits → Bool := splitLeft f0.bits fRest.bits r
      let rRest : Fin fRest.bits → Bool := splitRight f0.bits fRest.bits r
      have hsplit : finVecToWord r ++ tail = finVecToWord r0 ++ (finVecToWord rRest ++ tail) := by
        rw [finVecToWord_split_eq r (a := f0.bits) (b := fRest.bits) rfl, List.append_assoc]; rfl
      have hst : newmanVecStep Fqb Fqw (v 0)
          (pairWord (v 0 :: finVecToWord (fun j : Fin k => v j.succ))
            (pairWord (List.replicate i0 true) (pairWord (encSign accSign) (finVecToWord r ++ tail))))
          ctx =
        pairWord (finVecToWord (fun j : Fin k => v j.succ))
          (pairWord (List.replicate (i0 + 1) true)
            (pairWord (encSign (accSign.mul (f0.witness x r0))) (finVecToWord rRest ++ tail))) := by
        unfold newmanVecStep
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, List.tail_cons, List.headD_cons, hctx.1, hctx.2, List.replicate_succ]
        rw [hsplit]
        dsimp only [f0, GapFunc.newmanIndNum, GapFunc.newmanSq] at r0 ⊢
        have hsq := evalNewmanSqStreamW_eq Fqb Fqw (gs 0) x xW (List.replicate i0 true)
          (v 0) d (by simpa using hFqb 0) (fun r' => by simpa using hFqw 0 r')
          (2 * t) accSign (finVecToWord rRest ++ tail) r0
        rw [hsq]
      rw [finVecToWord_cons v, List.foldl_cons, hst]
      have hih := newmanVecStep_foldl Fqb Fqw x xW d t ctx hctx
        k (fun j => gs j.succ) (i0 + 1)
        (fun j => by simpa [show i0 + 1 + j.val = i0 + (j.val + 1) by omega] using hFqb j.succ)
        (fun j r' => by simpa [show i0 + 1 + j.val = i0 + (j.val + 1) by omega] using hFqw j.succ r')
        (fun j => v j.succ) (accSign.mul (f0.witness x r0)) tail rRest
      rw [hih, witnessSign_mul_assoc, show i0 + 1 + k = i0 + (k + 1) by omega]
      rfl

private theorem evalNewmanVecStreamW_eq {α : Type} (Fqb Fqw : Word → Word) {m : Nat}
    (gs : Fin m → GapFunc α) (x : α) (xW : Word) (d t : Nat)
    (hFqb : ∀ i : Fin m, Fqb (pairWord xW (List.replicate i.val true)) = List.replicate (gs i).bits true)
    (hFqw : ∀ (i : Fin m) (r : Fin (gs i).bits → Bool),
      Fqw (pairWord xW (pairWord (List.replicate i.val true) (finVecToWord r))) = encSign ((gs i).witness x r))
    (v : Fin m → Bool) (tail : Word)
    (r : Fin (GapFunc.newmanVecIndNum d t (fun i => (gs i).padOdd) v).bits → Bool) :
    evalNewmanVecStreamW Fqb Fqw
      (pairWord xW (pairWord (List.replicate d true) (List.replicate (2 * t) true)))
      (finVecToWord v) (finVecToWord r ++ tail) =
      pairWord (encSign ((GapFunc.newmanVecIndNum d t (fun i => (gs i).padOdd) v).witness x r)) tail := by
  unfold evalNewmanVecStreamW; dsimp only
  dsimp only [GapFunc.newmanVecIndNum] at r ⊢
  have h := newmanVecStep_foldl Fqb Fqw x xW d t
    (pairWord xW (pairWord (List.replicate d true) (List.replicate (2 * t) true)))
    ⟨by simp, by simp⟩ m gs 0
    (fun i => by simpa using hFqb i) (fun i r' => by simpa using hFqw i r') v .pos tail r
  rw [show ([] : Word) = List.replicate 0 true from rfl, h]
  simp [WitnessSign.mul]

private theorem core_evalNewmanVecStreamW {Fqb Fqw : Word → Word}
    (hFqb : CorePolyTimeFn Fqb) (hFqw : CorePolyTimeFn Fqw) :
    CorePolyTimeFn (fun q =>
      evalNewmanVecStreamW Fqb Fqw (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
  have hacc := core_fst_of core_snd
  have hvRem := core_fst_of hacc
  have hst := core_snd_of hacc
  have hiU := core_fst_of hst
  have hsr := core_snd_of hst
  have hctx_u := core_fst_of (core_snd_of core_snd)
  have hx := core_fst_of hctx_u
  have hdt := core_snd_of hctx_u
  have hbit : CorePolyTimeFn (fun q => [(fstWord (fstWord (sndWord q))).headD false]) :=
    (core_ite (core_headBit_of_fr96 hvRem) (core_const [true]) (core_const [false])).of_eq fun q => by
      cases fstWord (fstWord (sndWord q)) with | nil => rfl | cons b _ => cases b <;> rfl
  have hsqCtx := core_pair hx (core_pair hiU (core_pair hbit hdt))
  have hnextSR := core_comp (core_evalNewmanSqStreamW hFqb hFqw) (core_pair hsqCtx hsr)
  let stepV : Bool → Word → Word → Word := fun b acc u =>
    newmanVecStep Fqb Fqw b acc (fstWord u)
  have hstep : CorePolyTimeFn (fun q =>
      stepV ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_isNil_of hvRem) hacc
      (core_pair (core_tailW_of hvRem) (core_pair (core_consBit_of hiU true) hnextSR))).of_eq fun q => by
      dsimp only [stepV, newmanVecStep]
      cases h : fstWord (fstWord (sndWord q)) with
      | nil => simp [h]
      | cons _ _ => simp [h, fstWord_pairWord, sndWord_pairWord]
  have hv_in := core_fst_of core_snd
  have hrem_in := core_snd_of core_snd
  have hinit := core_pair hv_in (core_pair (core_const []) (core_pair (core_const (encSign .pos)) hrem_in))
  have hloop := core_loopBits_bounded (stepFn := stepV) hv_in hinit hstep
    (fun u acc => ∃ vRem iU sW rm,
      acc = pairWord vRem (pairWord iU (pairWord sW rm)) ∧
      vRem.length + iU.length ≤ u.length ∧ sW.length = 2 ∧ rm.length ≤ u.length) 10 1
    (fun u => ⟨fstWord (sndWord u), [], encSign .pos, sndWord (sndWord u), rfl,
      by have := le_trans (fstWord_length_le (sndWord u)) (sndWord_length_le u); simp; omega,
      rfl, le_trans (sndWord_length_le (sndWord u)) (sndWord_length_le u)⟩)
    (fun u _ acc ⟨vRem, iU, sW, rm, hacc, hvi, hs, hr⟩ => by
      subst hacc
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases vRem with
      | nil => exact ⟨[], iU, sW, rm, by simp [stepV, newmanVecStep], hvi, hs, hr⟩
      | cons b rs =>
          obtain ⟨s', r', hsq, hs', hr'⟩ := evalNewmanSqStreamW_bounds Fqb Fqw
            (pairWord (fstWord (fstWord u)) (pairWord iU (pairWord [b] (sndWord (fstWord u))))) sW rm
          refine ⟨rs, true :: iU, s', r', ?_,
            by simp only [List.length_cons] at hvi ⊢; omega, hs', le_trans hr' hr⟩
          dsimp only [stepV, newmanVecStep]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.tail_cons, List.headD_cons, hsq])
  exact core_snd_of (core_snd_of hloop)

/-! ### Clocked Master FR96 Compilers (`P^{PP}_{tt} = BPP^{PP}_{tt} = PP^{PP}_{tt} = PP`) -/

/-- Unary bit-length of `fr96CompileDet ((n+2)^c_b) (Q.gs n) _ (E.E n)` is in `CorePolyTimeFn`. -/
private theorem core_fr96CompileDet_bits (Q : ClockedGapQueryFamily) :
    CorePolyTimeFn (fun x : Word =>
      List.replicate (Q.m x.length +
        2 * Q.m x.length * (Nat.log 2 (Q.m x.length + 1) + 2) *
          ((x.length + 2) ^ Q.c_b + 2) * ((x.length + 2) ^ Q.c_b + 3)) true) := by
  have hm : CorePolyTimeFn (fun x : Word => List.replicate (Q.m x.length) true) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr Q.mPoly
  have hb := core_polyPlusTwo Q.c_b
  have h2m := core_append hm hm
  have ht := core_consBit_of (core_consBit_of (core_comp core_unaryLog2W (core_consBit_of hm true)) true) true
  have hb2 := core_consBit_of (core_consBit_of hb true) true
  have hb3 := core_consBit_of hb2 true
  have hp1 := core_unaryLenMul h2m ht
  have hp2 := core_unaryLenMul hp1 hb2
  have hp3 := core_unaryLenMul hp2 hb3
  exact (core_append hm hp3).of_eq fun x => by
    simp only [unaryLog2W_eq_replicate, List.length_cons, List.length_append,
      List.length_replicate, ← List.replicate_add]
    congr 1; ring

private def fr96GapRawWitW (mFn dFn t2Fn FEb FEw Fqb Fqw : Word → Word) (z : Word) : Word :=
  let x := fstWord z
  let w := sndWord z
  let mU := mFn x
  let dU := dFn x
  let t2U := t2Fn x
  let v := takeU mU w
  let rest := dropU mU w
  let eBits := FEb (pairWord x v)
  let rE := takeU eBits rest
  let rest1 := dropU eBits rest
  let eSign := FEw (pairWord x (pairWord v rE))
  let vecRes := evalNewmanVecStreamW Fqb Fqw (pairWord x (pairWord dU t2U)) v rest1
  if allFalseW (sndWord vecRes) then encSignMulW eSign (fstWord vecRes) else encSign .zero

private theorem core_fr96GapRawWitW {mFn dFn t2Fn FEb FEw Fqb Fqw : Word → Word}
    (hm : CorePolyTimeFn mFn) (hd : CorePolyTimeFn dFn) (ht2 : CorePolyTimeFn t2Fn)
    (hFEb : CorePolyTimeFn FEb) (hFEw : CorePolyTimeFn FEw)
    (hFqb : CorePolyTimeFn Fqb) (hFqw : CorePolyTimeFn Fqw) :
    CorePolyTimeFn (fr96GapRawWitW mFn dFn t2Fn FEb FEw Fqb Fqw) := by
  have hx := core_fst
  have hw := core_snd
  have hmU := core_comp hm hx
  have hdU := core_comp hd hx
  have ht2U := core_comp ht2 hx
  have hv := core_comp core_takeU (core_pair hmU hw)
  have hrest := core_comp core_dropU (core_pair hmU hw)
  have heBits := core_comp hFEb (core_pair hx hv)
  have hrE := core_comp core_takeU (core_pair heBits hrest)
  have hrest1 := core_comp core_dropU (core_pair heBits hrest)
  have heSign := core_comp hFEw (core_pair hx (core_pair hv hrE))
  have hvec := core_comp (core_evalNewmanVecStreamW hFqb hFqw)
    (core_pair (core_pair hx (core_pair hdU ht2U)) (core_pair hv hrest1))
  have hmul := core_comp core_encSignMulW (core_pair heSign (core_fst_of hvec))
  exact (core_iteBool (core_allFalseW_of (core_snd_of hvec)) hmul (core_const (encSign .zero))).of_eq
    fun z => by
      unfold fr96GapRawWitW
      simp only [fstWord_pairWord, sndWord_pairWord]

private theorem boolVecSum_castB {α : Type} {m B₁ B₂ : Nat} (hB : B₁ = B₂)
    (f : (Fin m → Bool) → GapFunc α) (h₁ : ∀ v, (f v).bits ≤ B₁) (h₂ : ∀ v, (f v).bits ≤ B₂)
    (x : α) (r : Fin (GapFunc.boolVecSum m B₁ f h₁).bits → Bool) :
    (GapFunc.boolVecSum m B₁ f h₁).witness x r =
      (GapFunc.boolVecSum m B₂ f h₂).witness x
        (fun i => r ⟨i.val, by simp only [GapFunc.boolVecSum] at i ⊢; omega⟩) := by
  subst hB; rfl

/-- Shared clocked witness compiler for `fr96CompileGapRaw` with arbitrary clocked `t(x)` and
clocked post-processor `(Ebits, Ewit)`. -/
private theorem core_fr96CompileGapRaw_wit (Q : ClockedGapQueryFamily)
    {Ft2 FEb FEw : Word → Word}
    (hFt2 : CorePolyTimeFn Ft2) (hFEb : CorePolyTimeFn FEb) (hFEw : CorePolyTimeFn FEw)
    (tFn : Nat → Nat) (ht2_eq : ∀ x : Word, Ft2 x = List.replicate (2 * tFn x.length) true)
    (bEFn : Nat → Nat) (Egap : ∀ n, (Fin (Q.m n) → Bool) → GapFunc (Fin n → Bool))
    (hbE : ∀ n v, (Egap n v).bits ≤ bEFn n)
    (hFEb_eq : ∀ (n : Nat) (x : Fin n → Bool) (v : Fin (Q.m n) → Bool),
      FEb (pairWord (finVecToWord x) (finVecToWord v)) = List.replicate (Egap n v).bits true)
    (hFEw_eq : ∀ (n : Nat) (x : Fin n → Bool) (v : Fin (Q.m n) → Bool) (r : Fin (Egap n v).bits → Bool),
      FEw (pairWord (finVecToWord x) (pairWord (finVecToWord v) (finVecToWord r))) =
        encSign ((Egap n v).witness x r)) :
    ∃ Fw : Word → Word, BMPolyTimeFn Fw ∧
      ∀ (n : Nat) (x : Fin n → Bool)
        (r : Fin (fr96CompileGapRaw ((n + 2) ^ Q.c_b + 2) (bEFn n) ((n + 2) ^ Q.c_b + 2) (tFn n)
          (fun i => (Q.gs n i).padOdd)
          (fun i => by rw [GapFunc.bits_padOdd]; exact Nat.add_le_add_right (Q.bits_le n i) 2)
          (Egap n) (hbE n)).bits → Bool),
        Fw (pairWord (finVecToWord x) (finVecToWord r)) =
          encSign ((fr96CompileGapRaw ((n + 2) ^ Q.c_b + 2) (bEFn n) ((n + 2) ^ Q.c_b + 2) (tFn n)
            (fun i => (Q.gs n i).padOdd)
            (fun i => by rw [GapFunc.bits_padOdd]; exact Nat.add_le_add_right (Q.bits_le n i) 2)
            (Egap n) (hbE n)).witness x r) := by
  obtain ⟨Fqb, hFqb_bm, hFqb_eq⟩ := Q.qBitsPoly
  obtain ⟨Fqw, hFqw_bm, hFqw_eq⟩ := Q.qWitPoly
  have hFqb := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFqb_bm
  have hFqw := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFqw_bm
  have hm := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr Q.mPoly
  have hd := core_consBit_of (core_consBit_of (core_polyPlusTwo Q.c_b) true) true
  refine ⟨fr96GapRawWitW _ _ Ft2 FEb FEw Fqb Fqw,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_fr96GapRawWitW hm hd hFt2 hFEb hFEw hFqb hFqw),
    fun n x r => ?_⟩
  unfold fr96GapRawWitW fr96CompileGapRaw GapFunc.boolVecSum at r ⊢
  dsimp only at r ⊢
  let b := (n + 2) ^ Q.c_b
  let d := b + 2
  let t := tFn n
  let B := bEFn n + 2 * Q.m n * t * d * (max d d + 1)
  let v : Fin (Q.m n) → Bool := splitLeft (Q.m n) B r
  let rB : Fin B → Bool := splitRight (Q.m n) B r
  have hxlen : (finVecToWord x).length = n := finVecToWord_length x
  have hv_eq : takeU (List.replicate (Q.m n) true) (finVecToWord r) = finVecToWord v := by
    rw [takeU_eq_take, List.length_replicate, finVecToWord_take_eq r (a := Q.m n) (b := B) rfl]; rfl
  have hrest_eq : dropU (List.replicate (Q.m n) true) (finVecToWord r) = finVecToWord rB := by
    rw [dropU_eq_drop, List.length_replicate, finVecToWord_drop_eq r (a := Q.m n) (b := B) rfl]; rfl
  have hd_eq : true :: true :: List.replicate b true = List.replicate d true := by
    simp [d, List.replicate_succ]
  have ht2_x : Ft2 (finVecToWord x) = List.replicate (2 * t) true := by
    simpa [hxlen, t] using ht2_eq (finVecToWord x)
  let gE := Egap n v
  let gVec := GapFunc.newmanVecIndNum d t (fun i => (Q.gs n i).padOdd) v
  let gInner := gE.mul gVec
  have hleB : gInner.bits ≤ B := by
    rw [GapFunc.bits_mul]
    exact Nat.add_le_add (hbE n v) (GapFunc.bits_newmanVecIndNum_le d d t (fun i => (Q.gs n i).padOdd)
      (fun i => by rw [GapFunc.bits_padOdd]; exact Nat.add_le_add_right (Q.bits_le n i) 2) v)
  let rIn : Fin gInner.bits → Bool := fun i => rB ⟨i.val, Nat.lt_of_lt_of_le i.isLt hleB⟩
  let rE : Fin gE.bits → Bool := splitLeft gE.bits gVec.bits rIn
  let rVec : Fin gVec.bits → Bool := splitRight gE.bits gVec.bits rIn
  have hrB_eq : finVecToWord rB =
      finVecToWord rE ++ (finVecToWord rVec ++ (finVecToWord rB).drop gInner.bits) := by
    have htake : (finVecToWord rB).take gInner.bits = finVecToWord rIn :=
      (finVecToWord_take_prefix hleB rB).symm
    have hsp : finVecToWord rIn = finVecToWord rE ++ finVecToWord rVec :=
      finVecToWord_split_eq rIn (a := gE.bits) (b := gVec.bits) rfl
    rw [← List.append_assoc, ← hsp, ← htake, List.take_append_drop]
  have htakeE : takeU (List.replicate gE.bits true) (finVecToWord rB) = finVecToWord rE := by
    rw [takeU_eq_take, List.length_replicate, hrB_eq, take_finVec_append]
  have hdropE : dropU (List.replicate gE.bits true) (finVecToWord rB) =
      finVecToWord rVec ++ (finVecToWord rB).drop gInner.bits := by
    conv_lhs => rw [dropU_eq_drop, List.length_replicate, hrB_eq, drop_finVec_append]
  have hvec_eq := evalNewmanVecStreamW_eq Fqb Fqw (Q.gs n) x (finVecToWord x) d t
    (fun i => hFqb_eq n x i) (fun i r0 => hFqw_eq n x i r0) v ((finVecToWord rB).drop gInner.bits) rVec
  rw [fstWord_pairWord, sndWord_pairWord, hxlen, hv_eq, hrest_eq,
    show true :: true :: List.replicate ((n + 2) ^ Q.c_b) true = List.replicate d true from hd_eq,
    ht2_x, hFEb_eq n x v, htakeE, hdropE, hFEw_eq n x v rE, hvec_eq,
    fstWord_pairWord, sndWord_pairWord, padTo_witness_eq gInner B hleB x rB]
  cases hall : allFalseW ((finVecToWord rB).drop gInner.bits)
  · rfl
  · simp only [↓reduceIte, encSignMulW_encSign]; rfl

private theorem fr96_poly_quad_bound (Q : ClockedGapQueryFamily) (n : Nat) :
    4 * (Q.m n + 2) ^ 2 * ((n + 2) ^ Q.c_b + 3) ^ 2 ≤
      (n + 2) ^ (2 + 2 * (Q.c_m + 3) + 2 * (Q.c_b + 4)) := by
  have hm2 : Q.m n + 2 ≤ (n + 2) ^ (Q.c_m + 3) :=
    le_trans (Nat.add_le_add_right (Q.m_le n) 2) (poly_add_const_le n Q.c_m 2)
  have hb3 : (n + 2) ^ Q.c_b + 3 ≤ (n + 2) ^ (Q.c_b + 4) := poly_add_const_le n Q.c_b 3
  have h4 : 4 ≤ (n + 2) ^ 2 := by simpa using Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul h4 (Nat.pow_le_pow_left hm2 2)) (Nat.pow_le_pow_left hb3 2)
  have hpow_eq : (n + 2) ^ 2 * ((n + 2) ^ (Q.c_m + 3)) ^ 2 * ((n + 2) ^ (Q.c_b + 4)) ^ 2 =
      (n + 2) ^ (2 + 2 * (Q.c_m + 3) + 2 * (Q.c_b + 4)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  exact hpow_eq ▸ hmul

/-- **Clocked Deterministic FR96 Compiler (`clockedFr96CompileDet`):**
Compiles any `(Q : ClockedGapQueryFamily, E : ClockedDetEvaluator Q.m)` into a `ClockedGapFamily`
realizing `fr96CompileDet ((n + 2) ^ Q.c_b) (Q.gs n) (Q.bits_le n) (E.E n)`. -/
def clockedFr96CompileDet (Q : ClockedGapQueryFamily) (E : ClockedDetEvaluator Q.m) :
    ClockedGapFamily where
  g := fun n => fr96CompileDet ((n + 2) ^ Q.c_b) (Q.gs n) (Q.bits_le n) (E.E n)
  bitDeg := 2 + 2 * (Q.c_m + 3) + 2 * (Q.c_b + 4)
  bits_le := fun n =>
    le_trans (fr96CompileDet_bits_poly_bound ((n + 2) ^ Q.c_b) (Q.gs n) (Q.bits_le n) (E.E n)).2
      (fr96_poly_quad_bound Q n)
  bitsPoly := (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    ((core_fr96CompileDet_bits Q).of_eq fun x => by rw [bits_fr96CompileDet])
  witPoly := by
    obtain ⟨Fe, hFe_bm, hFe_eq⟩ := E.evalPoly
    have hFe := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFe_bm
    have hm := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr Q.mPoly
    have ht := core_consBit_of (core_consBit_of (core_comp core_unaryLog2W (core_consBit_of hm true)) true) true
    have hEw : CorePolyTimeFn (fun z =>
        if (Fe (pairWord (fstWord z) (fstWord (sndWord z)))).head? == some true
        then encSign .pos else encSign .neg) :=
      core_ite (core_comp hFe (core_pair core_fst (core_fst_of core_snd)))
        (core_const (encSign .pos)) (core_const (encSign .neg))
    obtain ⟨Fw, hFw_bm, hFw_eq⟩ := core_fr96CompileGapRaw_wit Q (core_append ht ht) (core_const []) hEw
      (fun n => fr96DetAmp (Q.m n))
      (fun x => by
        rw [unaryLog2W_eq_replicate, List.length_cons, List.length_replicate,
          ← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add]
        congr 1; unfold fr96DetAmp; omega)
      (fun _ => 0) (fun n v => GapFunc.ofBoolSign (fun x => E.E n x v)) (fun _ _ => le_rfl)
      (fun _ _ _ => rfl)
      (fun n x v _ => by
        dsimp only [GapFunc.ofBoolSign]; simp only [fstWord_pairWord, sndWord_pairWord, hFe_eq n x v]
        rw [ite_headBool]
        exact bool_ite_eq (E.E n x v) _ _ (fun b => encSign (if b then .pos else .neg)) rfl rfl)
    refine ⟨Fw, hFw_bm, fun n x r => ?_⟩
    let r' : Fin (fr96CompileGapRaw ((n + 2) ^ Q.c_b + 2) 0 ((n + 2) ^ Q.c_b + 2) (fr96DetAmp (Q.m n))
        (fun i => (Q.gs n i).padOdd)
        (fun i => by rw [GapFunc.bits_padOdd]; exact Nat.add_le_add_right (Q.bits_le n i) 2)
        (fun v => GapFunc.ofBoolSign (fun x => E.E n x v)) (fun _ => le_rfl)).bits → Bool :=
      fun i => r ⟨i.val, by
        dsimp only [fr96CompileGapRaw, fr96CompileDet, fr96CompileDetRaw, GapFunc.boolVecSum] at i ⊢; omega⟩
    have hr_eq : finVecToWord r = finVecToWord r' := by
      refine List.ext_getElem (by
        rw [finVecToWord_length, finVecToWord_length]
        dsimp only [fr96CompileGapRaw, fr96CompileDet, fr96CompileDetRaw, GapFunc.boolVecSum]; omega)
        fun i hi1 hi2 => by simp [finVecToWord, r']
    rw [hr_eq, hFw_eq n x r']
    congr 1
    exact (boolVecSum_castB (Nat.zero_add _).symm _ _ _ x r).symm

/-- **Clocked Theorem 1 (`clocked_fr96_p_pp_tt_eq_pp_family`):**
`ClockedInPTT_PPFamily L ↔ ClockedInPPFamily L` (Fortnow–Reingold 1996 Theorem 3.1). -/
theorem clocked_fr96_p_pp_tt_eq_pp_family (L : LangFamily) :
    ClockedInPTT_PPFamily L ↔ ClockedInPPFamily L := by
  constructor
  · rintro ⟨Q, E, hL⟩
    refine ⟨clockedFr96CompileDet Q E, fun n x => ?_⟩
    rw [hL n x]
    exact (Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact (fr96CompileDet_spec ((n + 2) ^ Q.c_b) (Q.gs n) (Q.bits_le n) (E.E n) x).2.1)).symm
  · rintro ⟨G, hG⟩
    obtain ⟨Fw, hFw_bm, hFw_eq⟩ := G.witPoly
    have hFw : CorePolyTimeFn Fw := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFw_bm
    have hb : CorePolyTimeFn (fun x : Word => List.replicate (G.g x.length).bits true) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr G.bitsPoly
    let Q : ClockedGapQueryFamily := {
      c_m := 0, c_b := G.bitDeg, m := fun _ => 1
      m_le := fun _ => by simp
      mPoly := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [true])
      gs := fun n _ => G.g n
      bits_le := fun n _ => G.bits_le n
      qBitsPoly := ⟨fun z => List.replicate (G.g (fstWord z).length).bits true,
        (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp hb core_fst),
        fun n x _ => by dsimp only; rw [fstWord_pairWord, finVecToWord_length]⟩
      qWitPoly := ⟨fun z => Fw (pairWord (fstWord z) (sndWord (sndWord z))),
        (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp hFw (core_pair core_fst (core_snd_of core_snd))),
        fun n x _ r => by simp [hFw_eq n x r]⟩
    }
    let E : ClockedDetEvaluator Q.m := {
      E := fun _ _ v => v ⟨0, Nat.zero_lt_one⟩
      evalPoly := ⟨fun z => [(sndWord z).headD false],
        (corePolyTimeFn_iff_bmPolyTimeFn _).mp
          ((core_ite (core_headBit_of_fr96 core_snd) (core_const [true]) (core_const [false])).of_eq
            fun z => by cases sndWord z with | nil => rfl | cons b _ => cases b <;> rfl),
        fun n x v => by
          dsimp only [Q] at v ⊢
          rw [sndWord_pairWord, finVecToWord_cons v]; rfl⟩
    }
    exact ⟨Q, E, fun n x => hG n x⟩

/-- **Clocked Bounded-Error FR96 Compiler (`clockedFr96CompileMarginGap`):**
Compiles `(Q, E)` into a `ClockedGapFamily` realizing `fr96CompileMarginGap`. -/
def clockedFr96CompileMarginGap (Q : ClockedGapQueryFamily) (E : ClockedGapEvaluator Q.m) :
    ClockedGapFamily where
  g := fun n => fr96CompileMarginGap ((n + 2) ^ Q.c_b) ((n + 2) ^ E.c_E)
    (Q.gs n) (Q.bits_le n) (E.Egap n) (E.bits_le n)
  bitDeg := max E.c_E (2 + 2 * (Q.c_m + 3) + 2 * (Q.c_b + 4)) + 1
  bits_le := fun n => by
    let D := max E.c_E (2 + 2 * (Q.c_m + 3) + 2 * (Q.c_b + 4))
    have hpoly := fr96CompileMarginGap_bits_poly_bound ((n + 2) ^ Q.c_b) ((n + 2) ^ E.c_E)
      (Q.gs n) (Q.bits_le n) (E.Egap n) (E.bits_le n)
    have hmul := fr96_poly_quad_bound Q n
    have hle1 : (n + 2) ^ E.c_E ≤ (n + 2) ^ D := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hle2 : (n + 2) ^ (2 + 2 * (Q.c_m + 3) + 2 * (Q.c_b + 4)) ≤ (n + 2) ^ D :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hsum : (n + 2) ^ D + (n + 2) ^ D ≤ (n + 2) ^ (D + 1) := by
      rw [pow_succ']; have := Nat.mul_le_mul_right ((n + 2) ^ D) (show 2 ≤ n + 2 by omega); omega
    dsimp only [D] at hle1 hle2 hsum; omega
  bitsPoly := by
    have hdet := core_fr96CompileDet_bits Q
    have hbE := core_polyPlusTwo E.c_E
    exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      ((core_append hbE hdet).of_eq fun x => by
        rw [bits_fr96CompileMarginGap, ← List.replicate_add]
        congr 1; ring)
  witPoly := by
    obtain ⟨FEb, hFEb_bm, hFEb_eq⟩ := E.bitsPoly
    obtain ⟨FEw, hFEw_bm, hFEw_eq⟩ := E.witPoly
    have hm : CorePolyTimeFn (fun x : Word => List.replicate (Q.m x.length) true) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr Q.mPoly
    have ht := core_consBit_of (core_consBit_of (core_comp core_unaryLog2W (core_consBit_of hm true)) true) true
    have hFt2 := core_append ht ht
    exact core_fr96CompileGapRaw_wit Q hFt2
      ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFEb_bm)
      ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFEw_bm)
      (fun n => fr96DetAmp (Q.m n))
      (fun x => by
        rw [unaryLog2W_eq_replicate, List.length_cons, List.length_replicate,
          ← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add]
        congr 1; unfold fr96DetAmp; omega)
      (fun n => (n + 2) ^ E.c_E) E.Egap E.bits_le hFEb_eq hFEw_eq

/-- **Clocked Full `PP^{PP}_{tt}` Compiler (`clockedFr96CompileGap`):**
Compiles `(Q, E)` into a `ClockedGapFamily` realizing `fr96CompileGap`. -/
def clockedFr96CompileGap (Q : ClockedGapQueryFamily) (E : ClockedGapEvaluator Q.m) :
    ClockedGapFamily where
  g := fun n => fr96CompileGap ((n + 2) ^ Q.c_b) ((n + 2) ^ E.c_E)
    (Q.gs n) (Q.bits_le n) (E.Egap n) (E.bits_le n)
  bitDeg := 2 + 2 * (Q.c_m + 3) + (E.c_E + 5) + 2 * (Q.c_b + 4)
  bits_le := fun n => by
    have hpoly := fr96CompileGap_bits_poly_bound ((n + 2) ^ Q.c_b) ((n + 2) ^ E.c_E)
      (Q.gs n) (Q.bits_le n) (E.Egap n) (E.bits_le n)
    have hq := fr96_poly_quad_bound Q n
    have hbE4 : (n + 2) ^ E.c_E + 4 ≤ (n + 2) ^ (E.c_E + 5) := poly_add_const_le n E.c_E 4
    have hmul := Nat.mul_le_mul hq hbE4
    have hrearr : 4 * (Q.m n + 2) ^ 2 * ((n + 2) ^ E.c_E + 4) * ((n + 2) ^ Q.c_b + 3) ^ 2 =
        4 * (Q.m n + 2) ^ 2 * ((n + 2) ^ Q.c_b + 3) ^ 2 * ((n + 2) ^ E.c_E + 4) := by ring
    have hpow_eq : (n + 2) ^ (2 + 2 * (Q.c_m + 3) + 2 * (Q.c_b + 4)) * (n + 2) ^ (E.c_E + 5) =
        (n + 2) ^ (2 + 2 * (Q.c_m + 3) + (E.c_E + 5) + 2 * (Q.c_b + 4)) := by
      rw [← pow_add]; congr 1; ring
    rw [hrearr] at hpoly
    exact le_trans hpoly (hpow_eq ▸ hmul)
  bitsPoly := by
    have hm : CorePolyTimeFn (fun x : Word => List.replicate (Q.m x.length) true) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr Q.mPoly
    have hb := core_polyPlusTwo Q.c_b
    have hbE := core_polyPlusTwo E.c_E
    have hbE2 := core_consBit_of (core_consBit_of hbE true) true
    have hlog := core_comp core_unaryLog2W (core_consBit_of hm true)
    have ht := core_consBit_of (core_consBit_of (core_append hbE2 hlog) true) true
    have h2m := core_append hm hm
    have hb2 := core_consBit_of (core_consBit_of hb true) true
    have hb3 := core_consBit_of hb2 true
    have hp1 := core_unaryLenMul h2m ht
    have hp2 := core_unaryLenMul hp1 hb2
    have hp3 := core_unaryLenMul hp2 hb3
    exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      ((core_append hm (core_append hbE2 hp3)).of_eq fun x => by
        rw [bits_fr96CompileGap]
        simp only [unaryLog2W_eq_replicate, List.length_cons, List.length_append,
          List.length_replicate, ← List.replicate_succ, ← List.replicate_add]
        congr 1; ring)
  witPoly := by
    obtain ⟨FEb, hFEb_bm, hFEb_eq⟩ := E.bitsPoly
    obtain ⟨FEw, hFEw_bm, hFEw_eq⟩ := E.witPoly
    have hFEb : CorePolyTimeFn FEb := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFEb_bm
    have hFEw : CorePolyTimeFn FEw := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFEw_bm
    have hm : CorePolyTimeFn (fun x : Word => List.replicate (Q.m x.length) true) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr Q.mPoly
    have hbE2 := core_consBit_of (core_consBit_of (core_polyPlusTwo E.c_E) true) true
    have hlog := core_comp core_unaryLog2W (core_consBit_of hm true)
    have ht := core_consBit_of (core_consBit_of (core_append hbE2 hlog) true) true
    have hFt2 := core_append ht ht
    have hOddEb := core_consBit_of (core_consBit_of hFEb true) true
    have hEw_wrap : CorePolyTimeFn (fun z =>
        FEw (pairWord (fstWord (fstWord z)) (pairWord (sndWord (fstWord z)) (sndWord z)))) :=
      core_comp hFEw (core_pair (core_fst_of core_fst) (core_pair (core_snd_of core_fst) core_snd))
    have hOddEw : CorePolyTimeFn (fun q =>
        padOddWitW (fun z => FEw (pairWord (fstWord (fstWord z))
          (pairWord (sndWord (fstWord z)) (sndWord z))))
          (pairWord (fstWord q) (fstWord (sndWord q))) (sndWord (sndWord q))) :=
      (core_comp (core_padOddWitW hEw_wrap)
        (core_pair (core_pair core_fst (core_fst_of core_snd)) (core_snd_of core_snd))).of_eq
        fun _ => by simp
    exact core_fr96CompileGapRaw_wit Q hFt2 hOddEb hOddEw
      (fun n => fr96GapAmp (Q.m n) ((n + 2) ^ E.c_E))
      (fun x => by
        simp only [unaryLog2W_eq_replicate, List.length_cons, List.length_replicate,
          ← List.replicate_succ, ← List.replicate_add]
        congr 1; unfold fr96GapAmp; omega)
      (fun n => (n + 2) ^ E.c_E + 2)
      (fun n v => (E.Egap n v).padOdd)
      (fun n v => by rw [GapFunc.bits_padOdd]; exact Nat.add_le_add_right (E.bits_le n v) 2)
      (fun n x v => by
        rw [hFEb_eq n x v, GapFunc.bits_padOdd, List.replicate_succ, List.replicate_succ])
      (fun n x v r => by
        simp only [fstWord_pairWord, sndWord_pairWord]
        exact padOddWitW_eq (E.Egap n v) x (pairWord (finVecToWord x) (finVecToWord v))
          (fun z => FEw (pairWord (fstWord (fstWord z)) (pairWord (sndWord (fstWord z)) (sndWord z))))
          (fun r0 => by simp only [fstWord_pairWord, sndWord_pairWord]; exact hFEw_eq n x v r0) r)

private def detEvalToGapEval {m : Nat → Nat} (E : ClockedDetEvaluator m) : ClockedGapEvaluator m where
  c_E := 0
  Egap := fun n v => GapFunc.ofBoolSign (fun x => E.E n x v)
  bits_le := fun _ _ => by simp
  bitsPoly := ⟨fun _ => [], (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const []), fun _ _ _ => rfl⟩
  witPoly := by
    obtain ⟨Fe, hFe_bm, hFe_eq⟩ := E.evalPoly
    have hFe := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFe_bm
    exact ⟨fun z =>
        if (Fe (pairWord (fstWord z) (fstWord (sndWord z)))).head? == some true
        then encSign .pos else encSign .neg,
      (corePolyTimeFn_iff_bmPolyTimeFn _).mp
        (core_ite (core_comp hFe (core_pair core_fst (core_fst_of core_snd)))
          (core_const (encSign .pos)) (core_const (encSign .neg))),
      fun n x v _ => by
        dsimp only [GapFunc.ofBoolSign]
        simp only [fstWord_pairWord, sndWord_pairWord, hFe_eq n x v]
        rw [ite_headBool]
        exact bool_ite_eq (E.E n x v) _ _ (fun b => encSign (if b then .pos else .neg)) rfl rfl⟩

/-- **Clocked Theorem 2a (`clocked_fr96_pp_pp_tt_eq_pp_family`):**
`ClockedInPPTT_PPFamily L ↔ ClockedInPPFamily L`. -/
theorem clocked_fr96_pp_pp_tt_eq_pp_family (L : LangFamily) :
    ClockedInPPTT_PPFamily L ↔ ClockedInPPFamily L := by
  constructor
  · rintro ⟨Q, E, hL⟩
    refine ⟨clockedFr96CompileGap Q E, fun n x => ?_⟩
    rw [hL n x]
    exact (Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact (fr96CompileGap_spec ((n + 2) ^ Q.c_b) ((n + 2) ^ E.c_E)
        (Q.gs n) (Q.bits_le n) (E.Egap n) (E.bits_le n) x).2)).symm
  · rintro hPP
    obtain ⟨Q, E, hL⟩ := (clocked_fr96_p_pp_tt_eq_pp_family L).mpr hPP
    refine ⟨Q, detEvalToGapEval E, fun n x => ?_⟩
    rw [hL n x]
    simp only [detEvalToGapEval, GapFunc.eval_ofBoolSign]
    cases E.E n x (fun i => decide (0 < (Q.gs n i).eval x)) <;> decide

/-- **Clocked Theorem 2b (`clocked_fr96_bpp_pp_tt_eq_pp_family`):**
`ClockedInBPPTT_PPFamily L ↔ ClockedInPPFamily L`. -/
theorem clocked_fr96_bpp_pp_tt_eq_pp_family (L : LangFamily) :
    ClockedInBPPTT_PPFamily L ↔ ClockedInPPFamily L := by
  constructor
  · rintro ⟨Q, E, hL⟩
    refine ⟨clockedFr96CompileMarginGap Q E, fun n x => ?_⟩
    have hspec := fr96CompileMarginGap_spec ((n + 2) ^ Q.c_b) ((n + 2) ^ E.c_E)
      (Q.gs n) (Q.bits_le n) (E.Egap n) (E.bits_le n) x (hL n x).1
    rw [(hL n x).2]
    exact (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hspec.2)).symm
  · rintro hPP
    obtain ⟨Q, E, hL⟩ := (clocked_fr96_p_pp_tt_eq_pp_family L).mpr hPP
    refine ⟨Q, detEvalToGapEval E, fun n x => ?_⟩
    constructor
    · simp only [detEvalToGapEval, GapFunc.eval_ofBoolSign, pow_zero]
      cases E.E n x (fun i => decide (0 < (Q.gs n i).eval x)) <;> decide
    · rw [hL n x]
      simp only [detEvalToGapEval, GapFunc.eval_ofBoolSign]
      cases E.E n x (fun i => decide (0 < (Q.gs n i).eval x)) <;> decide

/-! ### Re-Anchored Boolean, Symmetric, & Counting-Class Closure Theorems -/

/-- Clocked `PP` is closed under complement (`¬L`). -/
theorem clocked_pp_closed_under_complement {L : LangFamily} (hL : ClockedInPPFamily L) :
    ClockedInPPFamily (fun n x => !L n x) := by
  rw [← clocked_fr96_p_pp_tt_eq_pp_family]
  obtain ⟨Q, E, hQE⟩ := (clocked_fr96_p_pp_tt_eq_pp_family L).mpr hL
  obtain ⟨Fe, hFe_bm, hFe_eq⟩ := E.evalPoly
  have hFe : CorePolyTimeFn Fe := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFe_bm
  refine ⟨Q, {
    E := fun n x v => !E.E n x v
    evalPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_ite hFe (core_const [false]) (core_const [true])),
      fun n x v => by simp only [hFe_eq n x v]; rw [ite_headBool]; cases E.E n x v <;> rfl⟩
  }, fun n x => by dsimp only; rw [hQE n x]⟩

/-- Helper: pair two `ClockedGapFamily`s into a 2-query `ClockedGapQueryFamily`. -/
private def pairClockedGapQueries (G₁ G₂ : ClockedGapFamily) : ClockedGapQueryFamily where
  c_m := 1
  c_b := max G₁.bitDeg G₂.bitDeg
  m := fun _ => 2
  m_le := fun _ => by simp
  mPoly := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const [true, true])
  gs := fun n i => if i.val = 0 then G₁.g n else G₂.g n
  bits_le := fun n i => by
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]
      exact le_trans (G₁.bits_le n) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    · simp only [hi, ↓reduceIte]
      exact le_trans (G₂.bits_le n) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  qBitsPoly := by
    have hb1 : CorePolyTimeFn (fun x : Word => List.replicate (G₁.g x.length).bits true) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr G₁.bitsPoly
    have hb2 : CorePolyTimeFn (fun x : Word => List.replicate (G₂.g x.length).bits true) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr G₂.bitsPoly
    refine ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_iteBool (core_isNil_of core_snd) (core_comp hb1 core_fst) (core_comp hb2 core_fst)),
      fun n x i => ?_⟩
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
        dsimp only; rw [sndWord_pairWord, List.replicate_zero, List.isEmpty_nil]
        simp only [↓reduceIte]
        rw [fstWord_pairWord, finVecToWord_length]
    | succ iv' =>
        cases iv' with
        | zero =>
            dsimp only; rw [sndWord_pairWord, List.replicate_one]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rw [fstWord_pairWord, finVecToWord_length]; rfl
        | succ _ => omega
  qWitPoly := by
    obtain ⟨Fw1, hFw1_bm, hFw1_eq⟩ := G₁.witPoly
    obtain ⟨Fw2, hFw2_bm, hFw2_eq⟩ := G₂.witPoly
    have h1 := core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFw1_bm)
      (core_pair core_fst (core_snd_of core_snd))
    have h2 := core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFw2_bm)
      (core_pair core_fst (core_snd_of core_snd))
    refine ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_iteBool (core_isNil_of (core_fst_of core_snd)) h1 h2),
      fun n x i r => ?_⟩
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
        dsimp only at r ⊢
        simp only [fstWord_pairWord, sndWord_pairWord, List.replicate_zero, List.isEmpty_nil,
          ↓reduceIte]
        exact hFw1_eq n x r
    | succ iv' =>
        cases iv' with
        | zero =>
            dsimp only at r ⊢
            simp only [fstWord_pairWord, sndWord_pairWord, List.replicate_one, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte]
            exact hFw2_eq n x r
        | succ _ => omega

/-- Clocked `PP` is closed under binary intersection (`L₁ ∧ L₂`, Beigel–Reingold–Spielman). -/
theorem clocked_pp_closed_under_and {L₁ L₂ : LangFamily}
    (h₁ : ClockedInPPFamily L₁) (h₂ : ClockedInPPFamily L₂) :
    ClockedInPPFamily (fun n x => L₁ n x && L₂ n x) := by
  rw [← clocked_fr96_p_pp_tt_eq_pp_family]
  rcases h₁ with ⟨G₁, hG₁⟩
  rcases h₂ with ⟨G₂, hG₂⟩
  let Q := pairClockedGapQueries G₁ G₂
  have hb0 := core_headBit_of_fr96 core_snd
  have hb1 := core_headBit_of_fr96 (core_tailW_of core_snd)
  let E : ClockedDetEvaluator Q.m := {
    E := fun _ _ v => v ⟨0, Nat.zero_lt_two⟩ && v ⟨1, Nat.one_lt_two⟩
    evalPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_ite hb0 (core_ite hb1 (core_const [true]) (core_const [false])) (core_const [false])),
      fun n x v => by
        dsimp only [Q, pairClockedGapQueries] at v ⊢
        simp only [sndWord_pairWord, finVecToWord_cons v, finVecToWord_cons (fun i => v i.succ)]
        change _ = [v 0 && v (Fin.succ 0)]
        cases v 0 <;> cases v (Fin.succ 0) <;> rfl⟩
  }
  exact ⟨Q, E, fun n x => by simp [Q, E, pairClockedGapQueries, hG₁ n x, hG₂ n x]⟩

/-- Clocked `PP` is closed under binary union (`L₁ ∨ L₂`). -/
theorem clocked_pp_closed_under_or {L₁ L₂ : LangFamily}
    (h₁ : ClockedInPPFamily L₁) (h₂ : ClockedInPPFamily L₂) :
    ClockedInPPFamily (fun n x => L₁ n x || L₂ n x) := by
  rw [← clocked_fr96_p_pp_tt_eq_pp_family]
  rcases h₁ with ⟨G₁, hG₁⟩
  rcases h₂ with ⟨G₂, hG₂⟩
  let Q := pairClockedGapQueries G₁ G₂
  have hb0 := core_headBit_of_fr96 core_snd
  have hb1 := core_headBit_of_fr96 (core_tailW_of core_snd)
  let E : ClockedDetEvaluator Q.m := {
    E := fun _ _ v => v ⟨0, Nat.zero_lt_two⟩ || v ⟨1, Nat.one_lt_two⟩
    evalPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_ite hb0 (core_const [true]) (core_ite hb1 (core_const [true]) (core_const [false]))),
      fun n x v => by
        dsimp only [Q, pairClockedGapQueries] at v ⊢
        simp only [sndWord_pairWord, finVecToWord_cons v, finVecToWord_cons (fun i => v i.succ)]
        change _ = [v 0 || v (Fin.succ 0)]
        cases v 0 <;> cases v (Fin.succ 0) <;> rfl⟩
  }
  exact ⟨Q, E, fun n x => by simp [Q, E, pairClockedGapQueries, hG₁ n x, hG₂ n x]⟩

/-- **Clocked Polynomial-Arity Symmetric Closure (`SYM_m(PP) ⊆ PP`):**
Applying any polynomial-time clocked symmetric combiner `φ n (countTrue v)` (decidable by a
clocked `BinaryMachine` transducer on `(x, 1^k)`) to a `ClockedGapQueryFamily` stays in
`ClockedInPPFamily`. -/
theorem clocked_pp_closed_under_poly_symmetric (Q : ClockedGapQueryFamily)
    (φ : Nat → Nat → Bool)
    (hφ : BMPolyTimeFn (fun z => [φ (fstWord z).length (sndWord z).length])) :
    ClockedInPPFamily (fun n x =>
      φ n (countTrue fun i : Fin (Q.m n) => decide (0 < (Q.gs n i).eval x))) := by
  rw [← clocked_fr96_p_pp_tt_eq_pp_family]
  have hφ_core := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hφ
  let E : ClockedDetEvaluator Q.m := {
    E := fun n _ v => φ n (countTrue v)
    evalPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_comp hφ_core (core_pair core_fst (core_comp core_countTrueU core_snd))),
      fun n x v => by
        simp only [fstWord_pairWord, sndWord_pairWord, finVecToWord_length,
          countTrueU_finVecToWord, List.length_replicate]⟩
  }
  exact ⟨Q, E, fun _ _ => rfl⟩

/-- **Clocked `MAJ_m(PP) ⊆ PP`:** polynomial-arity majority of clocked `PP` queries stays in
`ClockedInPPFamily`. -/
theorem clocked_pp_closed_under_poly_maj (Q : ClockedGapQueryFamily) :
    ClockedInPPFamily (fun n x =>
      decide (Q.m n < 2 * countTrue fun i : Fin (Q.m n) => decide (0 < (Q.gs n i).eval x))) := by
  have hm := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr Q.mPoly
  have hφ : CorePolyTimeFn (fun z => [decide (Q.m (fstWord z).length < 2 * (sndWord z).length)]) :=
    (core_comp core_ltU (core_pair (core_comp hm core_fst) (core_append core_snd core_snd))).of_eq
      fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord, ltU_eq_decide, List.length_replicate,
          List.length_append, two_mul]
  exact clocked_pp_closed_under_poly_symmetric Q (fun n k => decide (Q.m n < 2 * k))
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hφ)

/-- **Clocked `PARITY_m(PP) ⊆ PP`:** polynomial-arity parity of clocked `PP` queries stays in
`ClockedInPPFamily`. -/
theorem clocked_pp_closed_under_poly_parity (Q : ClockedGapQueryFamily) :
    ClockedInPPFamily (fun n x =>
      decide (countTrue (fun i : Fin (Q.m n) => decide (0 < (Q.gs n i).eval x)) % 2 = 1)) :=
  clocked_pp_closed_under_poly_symmetric Q (fun _ k => decide (k % 2 = 1))
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp core_unaryParity core_snd))

/-- **Clocked `MOD_q(PP) ⊆ PP`:** polynomial-arity modular counting of clocked `PP` queries stays
in `ClockedInPPFamily`. -/
theorem clocked_pp_closed_under_poly_mod (q : Nat) (Q : ClockedGapQueryFamily) :
    ClockedInPPFamily (fun n x =>
      decide (countTrue (fun i : Fin (Q.m n) => decide (0 < (Q.gs n i).eval x)) % q = 0)) :=
  clocked_pp_closed_under_poly_symmetric Q (fun _ k => decide (k % q = 0))
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp (core_unaryModEqZero q) core_snd))

/-- Clocked `NP ⊆ PP`. -/
theorem clocked_np_subset_pp {L : LangFamily} (hL : ClockedInNPFamily L) :
    ClockedInPPFamily L := by
  rcases hL with ⟨c, b, V, hb, hbPoly, ⟨Fv, hFv_bm, hFv_eq⟩, hV⟩
  have hFv : CorePolyTimeFn Fv := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFv_bm
  refine ⟨{
    g := fun n => npWitnessToGapFunc (b n) (V n)
    bitDeg := c
    bits_le := hb
    bitsPoly := hbPoly
    witPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_ite hFv (core_const (encSign .pos)) (core_const (encSign .zero))),
      fun n x r => by
        dsimp only [npWitnessToGapFunc]
        simp only [hFv_eq n x r]
        rw [ite_headBool]; cases V n x r <;> rfl⟩
  }, fun n x => ?_⟩
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq, npWitnessToGapFunc_pos_iff]
    exact hV n x)

/-- Clocked `BPP ⊆ PP`. -/
theorem clocked_bpp_subset_pp {L : LangFamily} (hL : ClockedInBPPFamily L) :
    ClockedInPPFamily L := by
  rcases hL with ⟨G, hG⟩
  exact ⟨G, fun n x => (hG n x).2⟩

/-- Clocked `C_=P ⊆ PP` via `ClockedGapFamily.exactZeroPred`. -/
theorem clocked_ceqp_subset_pp {L : LangFamily} (hL : ClockedInCeqPFamily L) :
    ClockedInPPFamily L := by
  rcases hL with ⟨G, hG⟩
  refine ⟨G.exactZeroPred, fun n x => ?_⟩
  rw [hG n x]
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact ((G.g n).exactZeroPred_pos_iff x).symm)

/-- Clocked `coC_=P ⊆ PP` via `ClockedGapFamily.exactNonzeroPred`. -/
theorem clocked_coceqp_subset_pp {L : LangFamily} (hL : ClockedInCoCeqPFamily L) :
    ClockedInPPFamily L := by
  rcases hL with ⟨G, hG⟩
  refine ⟨G.exactNonzeroPred, fun n x => ?_⟩
  rw [hG n x]
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact ((G.g n).exactNonzeroPred_pos_iff x).symm)

/-- Clocked `P^{NP}_{tt} ⊆ PP` (`Θ_2^P ⊆ PP`). -/
theorem clocked_ptt_np_subset_pp {L : LangFamily} (hL : ClockedInPTT_NPFamily L) :
    ClockedInPPFamily L := by
  rw [← clocked_fr96_p_pp_tt_eq_pp_family]
  rcases hL with ⟨c_m, c_b, m, b, V, E, hm, hb, hmPoly, hbPoly, ⟨Fv, hFv_bm, hFv_eq⟩, hE⟩
  have hFv : CorePolyTimeFn Fv := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFv_bm
  have hbCore := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hbPoly
  refine ⟨{
    c_m := c_m, c_b := c_b, m := m, m_le := hm, mPoly := hmPoly
    gs := fun n i => npWitnessToGapFunc (b n) (V n i)
    bits_le := fun n _ => hb n
    qBitsPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp hbCore core_fst),
      fun n x _ => by dsimp only [npWitnessToGapFunc]; simp [fstWord_pairWord, finVecToWord_length]⟩
    qWitPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_ite hFv (core_const (encSign .pos)) (core_const (encSign .zero))),
      fun n x i r => by
        dsimp only [npWitnessToGapFunc]
        simp only [hFv_eq n x i r]
        rw [ite_headBool]; cases V n i x r <;> rfl⟩
  }, E, fun n x => ?_⟩
  rw [hE n x]
  congr 1; funext i
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, npWitnessToGapFunc_pos_iff])

/-- Clocked `P^{C_=P}_{tt} ⊆ PP`. -/
theorem clocked_ptt_ceqp_subset_pp {L : LangFamily} (hL : ClockedInPTT_CeqPFamily L) :
    ClockedInPPFamily L := by
  rw [← clocked_fr96_p_pp_tt_eq_pp_family]
  rcases hL with ⟨Q, E, hE⟩
  obtain ⟨Fqb, hFqb_bm, hFqb_eq⟩ := Q.qBitsPoly
  obtain ⟨Fqw, hFqw_bm, hFqw_eq⟩ := Q.qWitPoly
  have hFqb := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFqb_bm
  have hFqw := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFqw_bm
  have hFw_wrap : CorePolyTimeFn (fun z =>
      Fqw (pairWord (fstWord (fstWord z)) (pairWord (sndWord (fstWord z)) (sndWord z)))) :=
    core_comp hFqw (core_pair (core_fst_of core_fst) (core_pair (core_snd_of core_fst) core_snd))
  have hSq := core_comp (core_exactSqWitW true hFqb hFw_wrap)
    (core_pair (core_pair core_fst (core_fst_of core_snd)) (core_snd_of core_snd))
  let Q' : ClockedGapQueryFamily := {
    c_m := Q.c_m, c_b := Q.c_b + 4, m := Q.m, m_le := Q.m_le, mPoly := Q.mPoly
    gs := fun n i => (Q.gs n i).exactZeroPred
    bits_le := fun n i => by
      rw [GapFunc.bits_exactZeroPred]; exact exactSq_bits_bound n Q.c_b _ (Q.bits_le n i)
    qBitsPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_consBit_of (core_consBit_of (core_append hFqb hFqb) true) true),
      fun n x i => by
        rw [hFqb_eq n x i, GapFunc.bits_exactZeroPred, ← List.replicate_add]
        simp only [List.replicate_succ, two_mul]⟩
    qWitPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hSq, fun n x i r => by
      simp only [fstWord_pairWord, sndWord_pairWord]
      exact exactSqWitW_exactZero_eq (Q.gs n i) x
        (pairWord (finVecToWord x) (List.replicate i.val true)) Fqb
        (fun z => Fqw (pairWord (fstWord (fstWord z)) (pairWord (sndWord (fstWord z)) (sndWord z))))
        (hFqb_eq n x i)
        (fun r0 => by simp only [fstWord_pairWord, sndWord_pairWord]; exact hFqw_eq n x i r0) r⟩
  }
  refine ⟨Q', E, fun n x => ?_⟩
  rw [hE n x]
  congr 1; funext i
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact ((Q.gs n i).exactZeroPred_pos_iff x).symm)

/-! ### Clocked Adaptive `O(log n)`-Query `PP` Tree Compilation (Co-Defect 2A Repair) -/

private def preorderPathStep (_ : Bool) (acc _ : Word) : Word :=
  let sz := fstWord acc
  let ir := sndWord acc
  let remI := fstWord ir
  let pathRev := sndWord ir
  if sz.isEmpty || remI.isEmpty then acc
  else
    let subSz := halveW sz
    let rem1 := remI.tail
    if ltU rem1 subSz then pairWord subSz (pairWord rem1 (false :: pathRev))
    else pairWord subSz (pairWord (dropU subSz rem1) (true :: pathRev))

/-- Pure word-level mapping from `(dU, sizeU, iU)` (with `sizeU = 1^(2^d - 1)`, `iU = 1^i`) to the
root-to-node adaptive path `path : Word` of pre-order index `i` in a full depth-`d` `QTree`. -/
def pathOfPreorderIdxW (dU sizeU iU : Word) : Word :=
  (sndWord (sndWord (dU.foldl (fun acc b => preorderPathStep b acc dU)
    (pairWord sizeU (pairWord iU []))))).reverse

private theorem preorderPathStep_foldl : ∀ (d i : Nat) (pathRev u : Word) (hi : i < qtreeSize d),
    ∃ path : Word,
      path.length < d ∧
      (List.replicate d true).foldl (fun acc b => preorderPathStep b acc u)
        (pairWord (List.replicate (qtreeSize d) true) (pairWord (List.replicate i true) pathRev)) =
      pairWord (List.replicate (qtreeSize (d - path.length)) true)
        (pairWord [] (path.reverse ++ pathRev)) ∧
      ∀ {α Q : Type} (leafAns : Word → α → Bool) (nodeQ : Word → α → Q) (pref : Word),
        (buildPPQTree leafAns nodeQ pref d).queries ⟨i, hi⟩ =
          nodeQ (pref ++ path) := by
  intro d
  induction d with
  | zero => intro i _ _ hi; simp [qtreeSize] at hi
  | succ d ih =>
      intro i pathRev u hi
      have hsz_pos : 0 < qtreeSize (d + 1) := by dsimp only [qtreeSize]; omega
      have hhalf : halveW (List.replicate (qtreeSize (d + 1)) true) =
          List.replicate (qtreeSize d) true := by
        rw [halveW_eq_replicate, List.length_replicate]
        congr 1; dsimp only [qtreeSize]; omega
      cases i with
      | zero =>
          refine ⟨[], Nat.zero_lt_succ d, ?_, ?_⟩
          · simpa using foldl_fixed (fun acc b => preorderPathStep b acc u)
              (pairWord (List.replicate (qtreeSize (d + 1)) true) (pairWord [] pathRev))
              (fun _ => by simp [preorderPathStep]) (List.replicate (d + 1) true)
          · intro α Q leafAns nodeQ pref; simp [buildPPQTree, QTree.queries]
      | succ j =>
          have hsz_ne : (List.replicate (qtreeSize (d + 1)) true).isEmpty = false := by
            cases hq : qtreeSize (d + 1) with | zero => omega | succ _ => rfl
          by_cases hj : j < qtreeSize d
          · have hst : preorderPathStep true
                (pairWord (List.replicate (qtreeSize (d + 1)) true)
                  (pairWord (List.replicate (j + 1) true) pathRev)) u =
              pairWord (List.replicate (qtreeSize d) true)
                (pairWord (List.replicate j true) (false :: pathRev)) := by
              unfold preorderPathStep
              simp only [fstWord_pairWord, sndWord_pairWord, hsz_ne, List.replicate_succ,
                List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                List.tail_cons, hhalf, ltU_eq_decide, List.length_replicate, hj, decide_true]
            obtain ⟨p', hp'lt, hfold', hq'⟩ := ih j (false :: pathRev) u hj
            refine ⟨false :: p', by simp; omega, ?_, ?_⟩
            · rw [List.replicate_succ (n := d), List.foldl_cons, hst, hfold']
              simp [List.reverse_cons, List.append_assoc, Nat.succ_sub_succ]
            · intro α Q leafAns nodeQ pref
              simp only [buildPPQTree, QTree.queries, Nat.succ_ne_zero, ↓reduceDIte,
                Nat.add_sub_cancel, hj]
              have := hq' leafAns nodeQ (pref ++ [false])
              simpa [List.append_assoc] using this
          · have hj_hi : j - qtreeSize d < qtreeSize d := by
              dsimp only [qtreeSize] at hi; omega
            have hst : preorderPathStep true
                (pairWord (List.replicate (qtreeSize (d + 1)) true)
                  (pairWord (List.replicate (j + 1) true) pathRev)) u =
              pairWord (List.replicate (qtreeSize d) true)
                (pairWord (List.replicate (j - qtreeSize d) true) (true :: pathRev)) := by
              unfold preorderPathStep
              simp only [fstWord_pairWord, sndWord_pairWord, hsz_ne, List.replicate_succ,
                List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                List.tail_cons, hhalf, ltU_eq_decide, List.length_replicate, hj, decide_false,
                dropU_eq_drop, List.drop_replicate]
            obtain ⟨p', hp'lt, hfold', hq'⟩ := ih (j - qtreeSize d) (true :: pathRev) u hj_hi
            refine ⟨true :: p', by simp; omega, ?_, ?_⟩
            · rw [List.replicate_succ (n := d), List.foldl_cons, hst, hfold']
              simp [List.reverse_cons, List.append_assoc, Nat.succ_sub_succ]
            · intro α Q leafAns nodeQ pref
              simp only [buildPPQTree, QTree.queries, Nat.succ_ne_zero, ↓reduceDIte,
                Nat.add_sub_cancel, hj]
              have := hq' leafAns nodeQ (pref ++ [true])
              simpa [List.append_assoc] using this

private theorem pathOfPreorderIdxW_spec {α Q : Type}
    (leafAns : Word → α → Bool) (nodeQ : Word → α → Q) (d : Nat) (i : Fin (qtreeSize d)) :
    let path := pathOfPreorderIdxW (List.replicate d true) (List.replicate (qtreeSize d) true)
      (List.replicate i.val true)
    path.length < d ∧ (buildPPQTree leafAns nodeQ [] d).queries i = nodeQ path := by
  obtain ⟨path, hlt, hfold, hq⟩ := preorderPathStep_foldl d i.val [] (List.replicate d true) i.isLt
  have hpeq : pathOfPreorderIdxW (List.replicate d true) (List.replicate (qtreeSize d) true)
      (List.replicate i.val true) = path := by
    unfold pathOfPreorderIdxW
    rw [hfold]
    simp
  rw [hpeq]
  exact ⟨hlt, by simpa using hq leafAns nodeQ []⟩

private theorem core_pathOfPreorderIdxW :
    CorePolyTimeFn (fun q =>
      pathOfPreorderIdxW (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
  have hacc := core_fst_of core_snd
  have hsz := core_fst_of hacc
  have hir := core_snd_of hacc
  have hremI := core_fst_of hir
  have hpath := core_snd_of hir
  have hsubSz := core_comp core_halveW hsz
  have hrem1 := core_tailW_of hremI
  have hlt := core_comp core_ltU (core_pair hrem1 hsubSz)
  have hstep : CorePolyTimeFn (fun q =>
      preorderPathStep ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_iteBool (core_isNil_of hsz) hacc
      (core_iteBool (core_isNil_of hremI) hacc
        (core_iteBool hlt
          (core_pair hsubSz (core_pair hrem1 (core_consBit_of hpath false)))
          (core_pair hsubSz (core_pair (core_comp core_dropU (core_pair hsubSz hrem1))
            (core_consBit_of hpath true)))))).of_eq fun q => by
      dsimp only [preorderPathStep]
      cases h1 : fstWord (fstWord (sndWord q)) with
      | nil => simp [h1]
      | cons _ _ =>
          cases h2 : fstWord (sndWord (fstWord (sndWord q))) with
          | nil => simp [h1, h2]
          | cons _ _ =>
              simp only [h1, h2, List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                List.tail_cons, fstWord_pairWord, sndWord_pairWord]
              rfl
  have hloop := core_loopBits_bounded (stepFn := preorderPathStep) core_fst
    (core_pair (core_fst_of core_snd) (core_pair (core_snd_of core_snd) (core_const []))) hstep
    (fun u acc => ∃ sz remI pathRev,
      acc = pairWord sz (pairWord remI pathRev) ∧
      sz.length + pathRev.length ≤ u.length ∧ remI.length ≤ u.length) 8 1
    (fun u => ⟨fstWord (sndWord u), sndWord (sndWord u), [], rfl,
      by have := le_trans (fstWord_length_le (sndWord u)) (sndWord_length_le u); simp; omega,
      le_trans (sndWord_length_le (sndWord u)) (sndWord_length_le u)⟩)
    (fun u _ acc ⟨sz, remI, pathRev, hacc, hsp, hrm⟩ => by
      subst hacc
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases sz with
      | nil => exact ⟨[], remI, pathRev, by simp [preorderPathStep], hsp, hrm⟩
      | cons a sz' =>
          cases remI with
          | nil => exact ⟨a :: sz', [], pathRev, by simp [preorderPathStep], hsp, hrm⟩
          | cons b rs =>
              have hhalf_lt : (halveW (a :: sz')).length + 1 ≤ sz'.length + 1 := by
                rw [halveW_eq_replicate, List.length_replicate, List.length_cons]; omega
              dsimp only [preorderPathStep]
              simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_or,
                Bool.false_eq_true, ↓reduceIte, List.tail_cons]
              by_cases hlt' : ltU rs (halveW (a :: sz')) = true
              · simp only [hlt', ↓reduceIte]
                exact ⟨halveW (a :: sz'), rs, false :: pathRev, rfl,
                  by simp only [List.length_cons] at hsp ⊢; omega,
                  by simp only [List.length_cons] at hrm; omega⟩
              · simp only [hlt', ↓reduceIte]
                refine ⟨halveW (a :: sz'), dropU (halveW (a :: sz')) rs, true :: pathRev, rfl,
                  by simp only [List.length_cons] at hsp ⊢; omega, ?_⟩
                rw [dropU_eq_drop]
                exact le_trans (length_drop_le_self _ _) (by simp only [List.length_cons] at hrm; omega))
  exact (core_comp core_reverse_fr96 (core_snd_of (core_snd_of hloop))).of_eq fun q => by
    unfold pathOfPreorderIdxW
    have heq : ∀ (ys st : Word),
        ys.foldl (fun acc b => preorderPathStep b acc q) st =
        ys.foldl (fun acc b => preorderPathStep b acc (fstWord q)) st := by
      intro ys; induction ys with
      | nil => intro _; rfl
      | cons c ys ihy => intro st; rw [List.foldl_cons, List.foldl_cons]; exact ihy _
    rw [heq]

private def evalTablePathStep (_ : Bool) (acc _ : Word) : Word :=
  let sz := fstWord acc
  let vp := sndWord acc
  let curV := fstWord vp
  let pathRev := sndWord vp
  if sz.isEmpty then acc
  else
    let subSz := halveW sz
    let b := curV.headD false
    let curV' := if b then dropU subSz curV.tail else takeU subSz curV.tail
    pairWord subSz (pairWord curV' (b :: pathRev))

/-- Pure word-level leaf-path extractor for `QTree.evalFromTable` on `(dU, sizeU, v)`. -/
def evalQTreeLeafPathW (dU sizeU v : Word) : Word :=
  (sndWord (sndWord (dU.foldl (fun acc b => evalTablePathStep b acc dU)
    (pairWord sizeU (pairWord v []))))).reverse

private theorem evalTablePathStep_foldl {α Q : Type}
    (leafAns : Word → α → Bool) (nodeQ : Word → α → Q) (x : α) :
    ∀ (d : Nat) (v : Fin (qtreeSize d) → Bool) (pref pathRev u : Word),
      ∃ path : Word,
        path.length = d ∧
        (List.replicate d true).foldl (fun acc b => evalTablePathStep b acc u)
          (pairWord (List.replicate (qtreeSize d) true) (pairWord (finVecToWord v) pathRev)) =
        pairWord [] (pairWord [] (path.reverse ++ pathRev)) ∧
        (buildPPQTree leafAns nodeQ pref d).evalFromTable x v = leafAns (pref ++ path) x
  | 0, v, pref, pathRev, _ => by
      have hv : finVecToWord v = [] := List.eq_nil_of_length_eq_zero (by rw [finVecToWord_length]; rfl)
      rw [hv]
      exact ⟨[], rfl, by simp [qtreeSize], by simp [buildPPQTree, QTree.evalFromTable]⟩
  | d + 1, v, pref, pathRev, u => by
      have hsz_pos : 0 < qtreeSize (d + 1) := by dsimp only [qtreeSize]; omega
      have hsz_ne : (List.replicate (qtreeSize (d + 1)) true).isEmpty = false := by
        cases hq : qtreeSize (d + 1) with | zero => omega | succ _ => rfl
      have hhalf : halveW (List.replicate (qtreeSize (d + 1)) true) =
          List.replicate (qtreeSize d) true := by
        rw [halveW_eq_replicate, List.length_replicate]
        congr 1; dsimp only [qtreeSize]; omega
      let rootBit : Bool := v ⟨0, hsz_pos⟩
      let vLo : Fin (qtreeSize d) → Bool :=
        fun i => v ⟨1 + i.val, by have := i.isLt; dsimp only [qtreeSize]; omega⟩
      let vHi : Fin (qtreeSize d) → Bool :=
        fun i => v ⟨1 + qtreeSize d + i.val, by have := i.isLt; dsimp only [qtreeSize]; omega⟩
      have hv_split : finVecToWord v = rootBit :: (finVecToWord vLo ++ finVecToWord vHi) := by
        refine List.ext_getElem (by
          simp only [finVecToWord_length, List.length_cons, List.length_append]
          dsimp only [qtreeSize]; omega) fun k hk1 hk2 => ?_
        cases k with
        | zero => simp [finVecToWord, rootBit]
        | succ j =>
            simp only [finVecToWord, List.getElem_ofFn, List.getElem_cons_succ]
            by_cases hj : j < qtreeSize d
            · rw [List.getElem_append_left (by simp; omega)]
              simp [vLo, Nat.add_comm 1 j]
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_ofFn, List.getElem_ofFn, vHi]
              congr 1; apply Fin.ext; dsimp only; omega
      have htakeLo : takeU (List.replicate (qtreeSize d) true)
          (finVecToWord vLo ++ finVecToWord vHi) = finVecToWord vLo := by
        rw [takeU_eq_take, List.length_replicate, take_finVec_append]
      have hdropHi : dropU (List.replicate (qtreeSize d) true)
          (finVecToWord vLo ++ finVecToWord vHi) = finVecToWord vHi := by
        rw [dropU_eq_drop, List.length_replicate, drop_finVec_append]
      have hst : evalTablePathStep true
          (pairWord (List.replicate (qtreeSize (d + 1)) true) (pairWord (finVecToWord v) pathRev)) u =
        pairWord (List.replicate (qtreeSize d) true)
          (pairWord (if rootBit then finVecToWord vHi else finVecToWord vLo) (rootBit :: pathRev)) := by
        unfold evalTablePathStep
        simp only [fstWord_pairWord, sndWord_pairWord, hsz_ne, Bool.false_eq_true, ↓reduceIte,
          hhalf, hv_split, List.headD_cons, List.tail_cons, htakeLo, hdropHi]
      rw [List.replicate_succ (n := d), List.foldl_cons, hst]
      cases hrb : rootBit with
      | false =>
          obtain ⟨p', hp'len, hfold', hev'⟩ :=
            evalTablePathStep_foldl leafAns nodeQ x d vLo (pref ++ [false]) (false :: pathRev) u
          refine ⟨false :: p', by simp [hp'len], ?_, ?_⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, hfold', List.reverse_cons, List.append_assoc,
              List.singleton_append]
          · simp only [buildPPQTree, QTree.evalFromTable]
            have hrb' : v ⟨0, by dsimp only [qtreeSize]; omega⟩ = false := hrb
            simp only [hrb', Bool.false_eq_true, ↓reduceIte]
            simpa [List.append_assoc] using hev'
      | true =>
          obtain ⟨p', hp'len, hfold', hev'⟩ :=
            evalTablePathStep_foldl leafAns nodeQ x d vHi (pref ++ [true]) (true :: pathRev) u
          refine ⟨true :: p', by simp [hp'len], ?_, ?_⟩
          · simp only [↓reduceIte, hfold', List.reverse_cons, List.append_assoc, List.singleton_append]
          · simp only [buildPPQTree, QTree.evalFromTable]
            have hrb' : v ⟨0, by dsimp only [qtreeSize]; omega⟩ = true := hrb
            simp only [hrb', ↓reduceIte]
            simpa [List.append_assoc] using hev'

private theorem evalQTreeLeafPathW_spec {α Q : Type}
    (leafAns : Word → α → Bool) (nodeQ : Word → α → Q) (x : α) (d : Nat)
    (v : Fin (qtreeSize d) → Bool) :
    let path := evalQTreeLeafPathW (List.replicate d true) (List.replicate (qtreeSize d) true)
      (finVecToWord v)
    path.length = d ∧ (buildPPQTree leafAns nodeQ [] d).evalFromTable x v = leafAns path x := by
  obtain ⟨path, hlen, hfold, hev⟩ :=
    evalTablePathStep_foldl leafAns nodeQ x d v [] [] (List.replicate d true)
  have hpeq : evalQTreeLeafPathW (List.replicate d true) (List.replicate (qtreeSize d) true)
      (finVecToWord v) = path := by
    unfold evalQTreeLeafPathW; rw [hfold]; simp
  rw [hpeq]
  exact ⟨hlen, by simpa using hev⟩

private theorem core_evalQTreeLeafPathW :
    CorePolyTimeFn (fun q =>
      evalQTreeLeafPathW (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
  have hacc := core_fst_of core_snd
  have hsz := core_fst_of hacc
  have hvp := core_snd_of hacc
  have hcurV := core_fst_of hvp
  have hpath := core_snd_of hvp
  have hsubSz := core_comp core_halveW hsz
  have hvTail := core_tailW_of hcurV
  have hstep : CorePolyTimeFn (fun q =>
      evalTablePathStep ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_iteBool (core_isNil_of hsz) hacc
      (core_ite (core_headBit_of_fr96 hcurV)
        (core_pair hsubSz (core_pair (core_comp core_dropU (core_pair hsubSz hvTail))
          (core_consBit_of hpath true)))
        (core_pair hsubSz (core_pair (core_comp core_takeU (core_pair hsubSz hvTail))
          (core_consBit_of hpath false))))).of_eq fun q => by
      dsimp only [evalTablePathStep]
      cases h1 : fstWord (fstWord (sndWord q)) with
      | nil => simp [h1]
      | cons _ _ =>
          simp only [h1, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            fstWord_pairWord, sndWord_pairWord]
          cases fstWord (sndWord (fstWord (sndWord q))) with
          | nil => rfl
          | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded (stepFn := evalTablePathStep) core_fst
    (core_pair (core_fst_of core_snd) (core_pair (core_snd_of core_snd) (core_const []))) hstep
    (fun u acc => ∃ sz curV pathRev,
      acc = pairWord sz (pairWord curV pathRev) ∧
      sz.length + pathRev.length ≤ u.length ∧ curV.length ≤ u.length) 8 1
    (fun u => ⟨fstWord (sndWord u), sndWord (sndWord u), [], rfl,
      by have := le_trans (fstWord_length_le (sndWord u)) (sndWord_length_le u); simp; omega,
      le_trans (sndWord_length_le (sndWord u)) (sndWord_length_le u)⟩)
    (fun u _ acc ⟨sz, curV, pathRev, hacc, hsp, hcv⟩ => by
      subst hacc
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases sz with
      | nil => exact ⟨[], curV, pathRev, by simp [evalTablePathStep], hsp, hcv⟩
      | cons a sz' =>
          have hhalf_lt : (halveW (a :: sz')).length + 1 ≤ sz'.length + 1 := by
            rw [halveW_eq_replicate, List.length_replicate, List.length_cons]; omega
          dsimp only [evalTablePathStep]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte]
          cases curV.headD false with
          | false =>
              refine ⟨halveW (a :: sz'), takeU (halveW (a :: sz')) curV.tail, false :: pathRev, rfl,
                by simp only [List.length_cons] at hsp ⊢; omega, ?_⟩
              rw [takeU_eq_take]; exact le_trans (length_take_le_self _ _)
                (le_trans (by cases curV <;> simp) hcv)
          | true =>
              refine ⟨halveW (a :: sz'), dropU (halveW (a :: sz')) curV.tail, true :: pathRev, rfl,
                by simp only [List.length_cons] at hsp ⊢; omega, ?_⟩
              rw [dropU_eq_drop]; exact le_trans (length_drop_le_self _ _)
                (le_trans (by cases curV <;> simp) hcv))
  exact (core_comp core_reverse_fr96 (core_snd_of (core_snd_of hloop))).of_eq fun q => by
    unfold evalQTreeLeafPathW
    have heq : ∀ (ys st : Word),
        ys.foldl (fun acc b => evalTablePathStep b acc q) st =
        ys.foldl (fun acc b => evalTablePathStep b acc (fstWord q)) st := by
      intro ys; induction ys with
      | nil => intro _; rfl
      | cons c ys ihy => intro st; rw [List.foldl_cons, List.foldl_cons]; exact ihy _
    rw [heq]

/-- **Clocked Theorem 3 (`clocked_fr96_p_pp_log_adaptive_subset_pp`, Co-Defect 2A Repair):**
Every clocked adaptive `O(log n)`-query `PP` tree family (`ClockedInPAdaptiveLogPPFamily`) compiles
into a clocked polynomial-arity truth-table reduction (`ClockedInPTT_PPFamily`) and therefore lies
in `ClockedInPPFamily` (`P^{PP[O(log n)]} ⊆ P^{PP}_{tt} = PP`). -/
theorem clocked_fr96_p_pp_log_adaptive_subset_pp {L : LangFamily}
    (hL : ClockedInPAdaptiveLogPPFamily L) :
    ClockedInPTT_PPFamily L ∧ ClockedInPPFamily L := by
  rcases hL with ⟨T, hT⟩
  have hD_core : CorePolyTimeFn (fun x : Word => List.replicate (T.D x.length) true) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr T.DPoly
  have hPow2_core := core_unaryPow2W_of_log T.c_d T.c_0 T.D_le hD_core
  have hSz_core : CorePolyTimeFn (fun x : Word => List.replicate (qtreeSize (T.D x.length)) true) :=
    (core_tailW_of hPow2_core).of_eq fun x => by
      rw [qtreeSize_eq]
      have hpos : 1 ≤ 2 ^ T.D x.length := Nat.one_le_two_pow
      cases h2 : 2 ^ T.D x.length with
      | zero => omega
      | succ k => simp [List.replicate_succ]
  obtain ⟨Fl, hFl_bm, hFl_eq⟩ := T.leafPoly
  obtain ⟨Fnb, hFnb_bm, hFnb_eq⟩ := T.nodeBitsPoly
  obtain ⟨Fnw, hFnw_bm, hFnw_eq⟩ := T.nodeWitPoly
  have hFl := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFl_bm
  have hFnb := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFnb_bm
  have hFnw := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFnw_bm
  have hPath_w : CorePolyTimeFn (fun q =>
      pathOfPreorderIdxW (List.replicate (T.D (fstWord q).length) true)
        (List.replicate (qtreeSize (T.D (fstWord q).length)) true) (fstWord (sndWord q))) :=
    (core_comp core_pathOfPreorderIdxW
      (core_pair (core_comp hD_core core_fst)
        (core_pair (core_comp hSz_core core_fst) (core_fst_of core_snd)))).of_eq fun _ => by simp
  have hPath_e := core_comp core_evalQTreeLeafPathW
    (core_pair (core_comp hD_core core_fst) (core_pair (core_comp hSz_core core_fst) core_snd))
  have hPad_wit : CorePolyTimeFn (fun q =>
      let x := fstWord q
      let r1 := sndWord q
      let iU := fstWord r1
      let rW := sndWord r1
      let path := pathOfPreorderIdxW (List.replicate (T.D x.length) true)
        (List.replicate (qtreeSize (T.D x.length)) true) iU
      let qBits := Fnb (pairWord x path)
      if allFalseW (dropU qBits rW) then Fnw (pairWord x (pairWord path (takeU qBits rW)))
      else encSign .zero) := by
    have hqb := core_comp hFnb (core_pair core_fst hPath_w)
    have hrW := core_snd_of core_snd
    have hdrop : CorePolyTimeFn (fun q =>
        dropU (Fnb (pairWord (fstWord q) (pathOfPreorderIdxW (List.replicate (T.D (fstWord q).length) true)
          (List.replicate (qtreeSize (T.D (fstWord q).length)) true) (fstWord (sndWord q)))))
          (sndWord (sndWord q))) :=
      (core_comp core_dropU (core_pair hqb hrW)).of_eq fun _ => by simp
    have htake : CorePolyTimeFn (fun q =>
        takeU (Fnb (pairWord (fstWord q) (pathOfPreorderIdxW (List.replicate (T.D (fstWord q).length) true)
          (List.replicate (qtreeSize (T.D (fstWord q).length)) true) (fstWord (sndWord q)))))
          (sndWord (sndWord q))) :=
      (core_comp core_takeU (core_pair hqb hrW)).of_eq fun _ => by simp
    exact core_iteBool (core_allFalseW_of hdrop)
      (core_comp hFnw (core_pair core_fst (core_pair hPath_w htake)))
      (core_const (encSign .zero))
  let Q : ClockedGapQueryFamily := {
    c_m := T.c_d + T.c_0
    c_b := T.c_b
    m := fun n => qtreeSize (T.D n)
    m_le := fun n => qtreeSize_log_poly_bound n T.c_d T.c_0 (T.D n) (T.D_le n)
    mPoly := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hSz_core
    gs := fun n i => flattenGapQuery ((n + 2) ^ T.c_b) ((T.tree n).queries i)
      (PPQTree.queries_bits_le ((n + 2) ^ T.c_b) (T.tree n) (T.tree_bitsLe n) i)
    bits_le := fun _ _ => le_rfl
    qBitsPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_comp (core_polyPlusTwo T.c_b) core_fst),
      fun n x _ => by dsimp only [flattenGapQuery]; rw [fstWord_pairWord, finVecToWord_length]⟩
    qWitPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hPad_wit, fun n x i r => by
      dsimp only [flattenGapQuery] at r ⊢
      obtain ⟨hplt, hqeq⟩ := pathOfPreorderIdxW_spec (T.leafAns n) (T.nodeQ n) (T.D n) i
      set path := pathOfPreorderIdxW (List.replicate (T.D n) true)
        (List.replicate (qtreeSize (T.D n)) true) (List.replicate i.val true)
      have hxlen : (finVecToWord x).length = n := finVecToWord_length x
      simp only [fstWord_pairWord, sndWord_pairWord, hxlen]
      have hnb : Fnb (pairWord (finVecToWord x) path) = List.replicate (T.nodeQ n path x).bits true :=
        hFnb_eq n x path hplt
      rw [hnb]
      have hq_node : (T.tree n).queries i x = T.nodeQ n path x := congrFun hqeq x
      have hle_b : (T.nodeQ n path x).bits ≤ (n + 2) ^ T.c_b := T.nodeBits_le n path x hplt
      rw [padTo_witness_congr hq_node _ hle_b x r,
        padTo_witness_eq (T.nodeQ n path x) ((n + 2) ^ T.c_b) hle_b x r,
        dropU_eq_drop, takeU_eq_take, List.length_replicate]
      cases hall : allFalseW ((finVecToWord r).drop (T.nodeQ n path x).bits)
      · rfl
      · simp only [↓reduceIte]
        rw [← finVecToWord_take_prefix hle_b r, hFnw_eq n x path hplt]⟩
  }
  let E : ClockedDetEvaluator Q.m := {
    E := fun n => (T.tree n).evalFromTable
    evalPoly := ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_comp hFl (core_pair core_fst hPath_e)),
      fun n x v => by
        obtain ⟨hplen, hev⟩ := evalQTreeLeafPathW_spec (T.leafAns n) (T.nodeQ n) x (T.D n) v
        have hxlen : (finVecToWord x).length = n := finVecToWord_length x
        simp only [fstWord_pairWord, sndWord_pairWord, hxlen]
        rw [hFl_eq n x _ hplen, ClockedPPQTreeFamily.tree, hev]⟩
  }
  have hptt : ClockedInPTT_PPFamily L := ⟨Q, E, fun n x => by
    rw [hT n x, PPQTree.evalPP_eq_eval x (T.tree n), qtree_adaptive_eq_truthTable]
    dsimp only [Q, E]
    congr 1; funext i; simp⟩
  exact ⟨hptt, (clocked_fr96_p_pp_tt_eq_pp_family L).mp hptt⟩

/-! ### Complete 12-Class Anti-Collapse Separation Theorem -/

/-- **Complete 12-Class Anti-Collapse Theorem (`fr96_diagNotClockedPP_separates_all_12_classes`):**
The explicit computable diagonal family `diagNotClockedPP` simultaneously satisfies ALL 12
unclocked FR96 classes in `PNP.FR96PPTruthTableClosureTheorem` while lying strictly outside ALL 12
clocked FR96 classes defined in this module. -/
theorem fr96_diagNotClockedPP_separates_all_12_classes :
    (InPPFamily diagNotClockedPP ∧ InBinaryPPFamily diagNotClockedPP ∧
     InPTT_PPFamily diagNotClockedPP ∧ InBPPTT_PPFamily diagNotClockedPP ∧
     InPPTT_PPFamily diagNotClockedPP ∧ InNPFamily diagNotClockedPP ∧
     InCeqPFamily diagNotClockedPP ∧ InCoCeqPFamily diagNotClockedPP ∧
     InBPPFamily diagNotClockedPP ∧ InPTT_NPFamily diagNotClockedPP ∧
     InPTT_CeqPFamily diagNotClockedPP ∧ InPAdaptiveLogPPFamily diagNotClockedPP) ∧
    (¬ ClockedInPPFamily diagNotClockedPP ∧ ¬ ClockedInBinaryPPFamily diagNotClockedPP ∧
     ¬ ClockedInPTT_PPFamily diagNotClockedPP ∧ ¬ ClockedInBPPTT_PPFamily diagNotClockedPP ∧
     ¬ ClockedInPPTT_PPFamily diagNotClockedPP ∧ ¬ ClockedInNPFamily diagNotClockedPP ∧
     ¬ ClockedInCeqPFamily diagNotClockedPP ∧ ¬ ClockedInCoCeqPFamily diagNotClockedPP ∧
     ¬ ClockedInBPPFamily diagNotClockedPP ∧ ¬ ClockedInPTT_NPFamily diagNotClockedPP ∧
     ¬ ClockedInPTT_CeqPFamily diagNotClockedPP ∧
     ¬ ClockedInPAdaptiveLogPPFamily diagNotClockedPP) := by
  have hNotPP : ¬ ClockedInPPFamily diagNotClockedPP := fr96_diagNotClockedPP_not_clockedPP.2
  exact ⟨fr96_all_12_classes_universal diagNotClockedPP,
    ⟨hNotPP,
     fun h => hNotPP ((clocked_inBinaryPPFamily_iff_inPPFamily _).mp h),
     fun h => hNotPP ((clocked_fr96_p_pp_tt_eq_pp_family _).mp h),
     fun h => hNotPP ((clocked_fr96_bpp_pp_tt_eq_pp_family _).mp h),
     fun h => hNotPP ((clocked_fr96_pp_pp_tt_eq_pp_family _).mp h),
     fun h => hNotPP (clocked_np_subset_pp h),
     fun h => hNotPP (clocked_ceqp_subset_pp h),
     fun h => hNotPP (clocked_coceqp_subset_pp h),
     fun h => hNotPP (clocked_bpp_subset_pp h),
     fun h => hNotPP (clocked_ptt_np_subset_pp h),
     fun h => hNotPP (clocked_ptt_ceqp_subset_pp h),
     fun h => hNotPP (clocked_fr96_p_pp_log_adaptive_subset_pp h).2⟩⟩

end ReAnchoredFR96

end PNP.ClockedFR96TruthTableClosureRepairCore
