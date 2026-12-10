/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KST92StabilizerTowerAndGapPCore
import PNP.HeytingFPBinaryBridge
import PNP.ClockedAlternationCore
import PNP.ClockedClassRefutationAndKernelCore
import PNP.OptimalProofSystems

/-!
# Clocked KST92 Word Arithmetic and Bounded Loop Base (`CorePolyTimeFn`)

Foundational `CorePolyTimeFn` (`PNP.HeytingFPBinaryBridge.BMPolyTimeFn`) primitives supporting
`PNP.ClockedKST92GapPBasisAndRefutationRepairCore` for the clocked repair of Köbler, Schöning,
and Torán (*Comput. Complex.* 2(4):301–330, 1992, `https://doi.org/10.1007/bf01200427`):

- Unary word slicing and comparisons (`takeU`, `dropU`, `allFalse`, `ltU`, `leU`, `unaryMaxW`,
  `halveW`, `unaryDivModU`, `unarySqrtW`).
- Bounded ascending-index loops (`forRange`, `forAllRange`, `countRangeU`).
- Canonical LSB-first binary arithmetic (`natToBin`, `trimBin`, `binAddW`, `binSubW`, `binLeW`,
  `binLtW`, `binMulW`, `binDivW`, `unaryToBin`) and `LeafSign` word encoding (`encSign`, `decSign`,
  `signMulW`, `signNegW`) plus adaptive `OracleQueryTree` indexing (`nodeAtTree`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ClockedKST92GapPBasisBase

open scoped BigOperators
open PNP.KST92
open PNP.HeytingRefutationLattice hiding Word bitsToNat
open PNP.HeytingFPBinaryBridge

/-- Binary word alias (`List Bool`) shared with `PNP.KST92` and `PNP.HeytingFPBinaryBridge`. -/
abbrev Word : Type := PNP.KST92.Word

/-! ## Section 2: `CorePolyTimeFn` Word Arithmetic, Bounded Loops, & Tree Indexing -/

section CoreArithmeticPrimitives

/-- Two-argument `CorePolyTimeFn` helper via `pairWord`. -/
def CorePolyTimeFn2 (g : Word → Word → Word) : Prop :=
  CorePolyTimeFn (fun z => g (fstWord z) (sndWord z))

/-- Two-argument Boolean `CorePolyTimeFn` predicate via `pairWord`. -/
def CorePolyTimeBool2 (p : Word → Word → Bool) : Prop :=
  CorePolyTimeFn (fun z => [p (fstWord z) (sndWord z)])

/-- Binary composition into `CorePolyTimeFn`. -/
theorem core_comp2 {h : Word → Word → Word} {f g : Word → Word}
    (hh : CorePolyTimeFn2 h) (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => h (f x) (g x)) :=
  (core_comp hh (core_pair hf hg)).of_eq fun x => by simp [fstWord_pairWord, sndWord_pairWord]

/-- Binary Boolean composition into `CorePolyTimeFn`. -/
theorem core_comp2_bool {p : Word → Word → Bool} {f g : Word → Word}
    (hp : CorePolyTimeBool2 p) (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [p (f x) (g x)]) :=
  (core_comp hp (core_pair hf hg)).of_eq fun x => by simp [fstWord_pairWord, sndWord_pairWord]

/-- Extract the leading bit word of `f x` in `CorePolyTimeFn`. -/
theorem core_headBit_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  core_comp core_headBit hf

private theorem foldl_fixed_kst {α β : Type} (f : α → β → α) (acc : α)
    (hfix : ∀ b, f acc b = acc) : ∀ ys : List β, ys.foldl f acc = acc
  | [] => rfl
  | b :: ys => by rw [List.foldl_cons, hfix b, foldl_fixed_kst f acc hfix ys]

private theorem core_reverse_kst : CorePolyTimeFn (fun x : Word => x.reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc := core_fst_of core_snd; have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_headBit_of hrem) (core_consBit_of hout true)
        (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]; cases fstWord (fstWord (sndWord p)) with
      | nil => rfl | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩) (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc; refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hl⟩
      | cons b rs => exact ⟨rs, b :: out, by simp [step], by simp at hl ⊢; omega⟩)
  have hfold : ∀ xs rem out u : Word, rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs; induction xs with
    | nil => intro rem out u h; cases rem with | nil => rfl | cons _ _ => simp at h
    | cons a xs ih =>
        intro rem out u h; cases rem with
        | nil => simp at h
        | cons b rs =>
            have hst : step a (pairWord (b :: rs) out) u = pairWord rs (b :: out) := by
              dsimp only [step]; simp
            rw [List.foldl_cons, hst, ih rs (b :: out) u (Nat.succ.inj h)]
            simp [List.reverse_cons, List.append_assoc]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa [List.append_nil] using congrArg sndWord (hfold x x [] x rfl)

/-- Drop `kU.length` leading bits from `w` via `List.foldl`. -/
def dropU (kU w : Word) : Word := kU.foldl (fun rem _ => rem.tail) w

/-- `dropU kU w = w.drop kU.length`. -/
theorem dropU_eq_drop : ∀ kU w : Word, dropU kU w = w.drop kU.length
  | [], w => by simp [dropU]
  | _ :: ks, w => by
      simp only [dropU, List.foldl_cons, List.length_cons]
      change dropU ks w.tail = w.drop (ks.length + 1)
      rw [dropU_eq_drop ks w.tail]; cases w <;> simp

/-- `dropU` lies in `CorePolyTimeFn2`. -/
theorem core_dropU : CorePolyTimeFn2 dropU :=
  core_loopBits_bounded (stepFn := fun _ acc _ => acc.tail) core_fst core_snd
    (core_tailW_of (core_fst_of core_snd)) (fun u acc => acc.length ≤ (sndWord u).length) 1 1
    (fun _ => le_rfl) (fun u _ acc hle =>
      ⟨le_trans hle (le_trans (sndWord_length_le u) (by rw [Nat.one_mul, Nat.pow_one]; omega)),
       le_trans (by cases acc <;> simp) hle⟩)

private def takeUStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc; let out := sndWord acc
  if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: out)

/-- Take the first `kU.length` bits of `w` via `List.foldl`. -/
def takeU (kU w : Word) : Word :=
  (sndWord (kU.foldl (fun acc b => takeUStep b acc w) (pairWord w []))).reverse

private theorem takeU_foldl : ∀ kU rem out u : Word,
    kU.foldl (fun acc b => takeUStep b acc u) (pairWord rem out) =
      pairWord (rem.drop kU.length) ((rem.take kU.length).reverse ++ out)
  | [], rem, out, _ => by simp
  | _ :: ks, [], out, u => by
      have hst : ∀ c, takeUStep c (pairWord [] out) u = pairWord [] out := fun _ => by simp [takeUStep]
      rw [List.foldl_cons, hst]; simpa using takeU_foldl ks [] out u
  | _ :: ks, b :: rs, out, u => by
      have hst : ∀ c, takeUStep c (pairWord (b :: rs) out) u = pairWord rs (b :: out) :=
        fun _ => by simp [takeUStep]
      rw [List.foldl_cons, hst, takeU_foldl ks rs (b :: out) u]
      simp [List.reverse_cons, List.append_assoc]

/-- `takeU kU w = w.take kU.length`. -/
theorem takeU_eq_take (kU w : Word) : takeU kU w = w.take kU.length := by
  unfold takeU; rw [takeU_foldl kU w [] w, sndWord_pairWord, List.append_nil, List.reverse_reverse]

/-- `takeU` lies in `CorePolyTimeFn2`. -/
theorem core_takeU : CorePolyTimeFn2 takeU := by
  have hacc := core_fst_of core_snd; have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun q =>
      takeUStep ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_headBit_of hrem) (core_consBit_of hout true)
        (core_consBit_of hout false)))).of_eq fun q => by
      dsimp only [takeUStep]; cases fstWord (fstWord (sndWord q)) with
      | nil => rfl | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_fst (core_pair core_snd (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (sndWord u).length)
    3 1 (fun u => ⟨sndWord u, [], rfl, Nat.add_zero _⟩) (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc; have hs := sndWord_length_le u
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [takeUStep], hl⟩
      | cons b rs => exact ⟨rs, b :: out, by simp [takeUStep], by simp at hl ⊢; omega⟩)
  exact core_comp core_reverse_kst (core_snd_of hloop)

/-- Unary strict inequality `a.length < b.length`. -/
def ltU (a b : Word) : Bool := !(dropU a b).isEmpty

/-- Unary non-strict inequality `a.length ≤ b.length`. -/
def leU (a b : Word) : Bool := (dropU b a).isEmpty

/-- `ltU a b = decide (a.length < b.length)`. -/
theorem ltU_eq_decide (a b : Word) : ltU a b = decide (a.length < b.length) := by
  unfold ltU; rw [dropU_eq_drop]
  cases h : b.drop a.length with
  | nil =>
      have hge := List.drop_eq_nil_iff.mp h
      exact (Bool.eq_iff_iff.mpr (by simp; omega)).symm
  | cons _ _ =>
      have hlt : a.length < b.length := by
        by_contra hge; rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)] at h; cases h
      exact (Bool.eq_iff_iff.mpr (by simp [hlt])).symm

/-- `leU a b = decide (a.length ≤ b.length)`. -/
theorem leU_eq_decide (a b : Word) : leU a b = decide (a.length ≤ b.length) := by
  unfold leU; rw [dropU_eq_drop]
  cases h : a.drop b.length with
  | nil => have hle := List.drop_eq_nil_iff.mp h; exact (Bool.eq_iff_iff.mpr (by simp [hle])).symm
  | cons _ _ =>
      have hgt : b.length < a.length := by
        by_contra hle; rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hle)] at h; cases h
      exact (Bool.eq_iff_iff.mpr (by simp; omega)).symm

/-- `ltU` lies in `CorePolyTimeBool2`. -/
theorem core_ltU : CorePolyTimeBool2 ltU :=
  (core_iteBool (core_isNil_of core_dropU) (core_const [false]) (core_const [true])).of_eq fun z => by
    unfold ltU; cases (dropU (fstWord z) (sndWord z)).isEmpty <;> rfl

/-- `leU` lies in `CorePolyTimeBool2`. -/
theorem core_leU : CorePolyTimeBool2 leU :=
  (core_isNil_of ((core_comp core_dropU (core_pair core_snd core_fst)).of_eq fun z => by
    simp [fstWord_pairWord, sndWord_pairWord])).of_eq fun _ => rfl

/-- Unary maximum `a ++ dropU a b` of length `max a.length b.length`. -/
def unaryMaxW (a b : Word) : Word := a ++ dropU a b

/-- `(unaryMaxW a b).length = max a.length b.length`. -/
theorem unaryMaxW_length (a b : Word) : (unaryMaxW a b).length = max a.length b.length := by
  unfold unaryMaxW; rw [List.length_append, dropU_eq_drop, List.length_drop]; omega

/-- `unaryMaxW` lies in `CorePolyTimeFn2`. -/
theorem core_unaryMaxW : CorePolyTimeFn2 unaryMaxW := core_append core_fst core_dropU

/-- Read bit `idxU.length` of `w` as `[w.getD idxU.length false]`. -/
def getBitW (w idxU : Word) : Word :=
  let rem := dropU idxU w
  if rem.isEmpty then [false] else [rem.headD false]

/-- `getBitW w idxU = [w.getD idxU.length false]`. -/
theorem getBitW_eq (w idxU : Word) : getBitW w idxU = [w.getD idxU.length false] := by
  unfold getBitW; rw [dropU_eq_drop, List.getD_eq_getElem?_getD]
  cases h : w.drop idxU.length with
  | nil => rw [List.getElem?_eq_none (List.drop_eq_nil_iff.mp h)]; rfl
  | cons b _ =>
      have hlt : idxU.length < w.length := by
        by_contra hge; rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)] at h; cases h
      have hd := List.drop_eq_getElem_cons hlt; rw [hd] at h; injection h with h1 _
      rw [List.getElem?_eq_getElem hlt, h1]; rfl

/-- `getBitW` lies in `CorePolyTimeFn2`. -/
theorem core_getBitW : CorePolyTimeFn2 getBitW := by
  have hrem : CorePolyTimeFn (fun z => dropU (sndWord z) (fstWord z)) :=
    (core_comp core_dropU (core_pair core_snd core_fst)).of_eq fun z => by
      simp [fstWord_pairWord, sndWord_pairWord]
  exact (core_iteBool (core_isNil_of hrem) (core_const [false]) (core_headBit_of hrem)).of_eq fun z => by
    unfold getBitW; cases dropU (sndWord z) (fstWord z) <;> rfl

/-- Check whether every bit in `w` is `false`. -/
theorem core_allFalse_kst : CorePolyTimeFn (fun w => [allFalse w]) := by
  let step : Bool → Word → Word → Word := fun b acc _ => if b then [false] else acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_headBit_of core_fst) (core_const [false]) (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [step]; cases fstWord p with | nil => rfl | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_const [true]) hstep
    (fun _ acc => acc = [true] ∨ acc = [false]) 1 0 (fun _ => Or.inl rfl)
    (fun _ b acc hacc => ⟨by rcases hacc with rfl | rfl <;> simp, by
      dsimp only [step]; cases b <;> [exact hacc; exact Or.inr rfl]⟩)
  have hfold : ∀ w acc u : Word, (acc = [true] ∨ acc = [false]) →
      w.foldl (fun a b => step b a u) acc = [acc.headD false && allFalse w] := by
    intro w; induction w with
    | nil => intro acc u hacc; rcases hacc with rfl | rfl <;> rfl
    | cons b bs ih =>
        intro acc u hacc; simp only [List.foldl_cons, allFalse]
        cases b
        · rw [show step false acc u = acc from rfl, ih acc u hacc]; rcases hacc with rfl | rfl <;> rfl
        · rw [show step true acc u = [false] from rfl, ih [false] u (Or.inr rfl)]
          rcases hacc with rfl | rfl <;> simp
  exact hloop.of_eq fun w => by simpa using hfold w [true] w (Or.inl rfl)

private def halveStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc; let out := sndWord acc
  if rem.tail.isEmpty then acc else pairWord rem.tail.tail (true :: out)

/-- Halve the length of a word in unary (`halveW u = List.replicate (u.length / 2) true`). -/
def halveW (u : Word) : Word := sndWord (u.foldl (fun acc b => halveStep b acc u) (pairWord u []))

private theorem halveW_foldl : ∀ (k : Nat) (xs rem out u : Word),
    rem.length = k → k ≤ xs.length →
    xs.foldl (fun acc b => halveStep b acc u) (pairWord rem out) =
      pairWord (rem.drop (2 * (k / 2))) (List.replicate (k / 2) true ++ out) := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
      intro xs rem out u hr hkx
      cases rem with
      | nil =>
          subst hr; simpa using foldl_fixed_kst (fun acc b => halveStep b acc u) (pairWord [] out)
            (fun _ => by simp [halveStep]) xs
      | cons a rem₁ =>
          cases rem₁ with
          | nil =>
              subst hr; simpa using foldl_fixed_kst (fun acc b => halveStep b acc u)
                (pairWord [a] out) (fun _ => by simp [halveStep]) xs
          | cons b rem₂ =>
              cases xs with
              | nil => simp at hr hkx; omega
              | cons c xs' =>
                  have hst : halveStep c (pairWord (a :: b :: rem₂) out) u =
                      pairWord rem₂ (true :: out) := by simp [halveStep]
                  rw [List.foldl_cons, hst]
                  rw [ih rem₂.length (by simp at hr; omega) xs' rem₂ (true :: out) u rfl
                    (by simp at hr hkx; omega)]
                  have hk2 : k / 2 = rem₂.length / 2 + 1 := by simp at hr; omega
                  rw [hk2, List.replicate_succ', List.append_assoc, List.singleton_append]
                  have hdrop : (a :: b :: rem₂).drop (2 * (rem₂.length / 2 + 1)) =
                      rem₂.drop (2 * (rem₂.length / 2)) := by
                    rw [show 2 * (rem₂.length / 2 + 1) = (2 * (rem₂.length / 2) + 1) + 1 by omega,
                      List.drop_succ_cons,
                      show 2 * (rem₂.length / 2) + 1 = (2 * (rem₂.length / 2)).succ by rfl,
                      List.drop_succ_cons]
                  rw [hdrop]

/-- `halveW u = List.replicate (u.length / 2) true`. -/
theorem halveW_eq_replicate (u : Word) : halveW u = List.replicate (u.length / 2) true := by
  unfold halveW; rw [halveW_foldl u.length u u [] u rfl le_rfl, sndWord_pairWord, List.append_nil]

/-- `halveW` lies in `CorePolyTimeFn`. -/
theorem core_halveW : CorePolyTimeFn halveW := by
  have hacc := core_fst_of core_snd; have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun q =>
      halveStep ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_isNil_of (core_tailW_of hrem)) hacc
      (core_pair (core_tailW_of (core_tailW_of hrem)) (core_consBit_of hout true))).of_eq fun q => by
      dsimp only [halveStep]; cases (fstWord (fstWord (sndWord q))).tail <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ u.length) 3 1
    (fun u => ⟨u, [], rfl, by simp⟩) (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc; refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [halveStep], hl⟩
      | cons a rs =>
          cases rs with
          | nil => exact ⟨[a], out, by simp [halveStep], hl⟩
          | cons b rs' => exact ⟨rs', true :: out, by simp [halveStep], by simp at hl ⊢; omega⟩)
  exact core_snd_of hloop

/-- Bounded ascending unary loop `forRangeAux n k st body` running `body (replicate i true)` for
`i = k, k + 1, ..., k + n - 1`. -/
def forRangeAux : ℕ → ℕ → Word → (Word → Word → Word) → Word
  | 0, _, st, _ => st
  | r + 1, k, st, body => forRangeAux r (k + 1) (body (List.replicate k true) st) body

/-- Bounded ascending unary loop `0 .. n - 1`. -/
def forRange (n : ℕ) (init : Word) (body : Word → Word → Word) : Word := forRangeAux n 0 init body

private def forRangeStep (body : Word → Word → Word → Word) (_ : Bool) (acc u : Word) : Word :=
  let rem := fstWord acc; let idx := fstWord (sndWord acc); let st := sndWord (sndWord acc)
  if rem.isEmpty then acc else pairWord rem.tail (pairWord (true :: idx) (body u idx st))

private theorem forRangeStep_foldl (body : Word → Word → Word → Word) (u : Word) :
    ∀ xs rem idx st : Word, rem.length = xs.length → idx = List.replicate idx.length true →
      sndWord (sndWord (xs.foldl (fun a b => forRangeStep body b a u)
        (pairWord rem (pairWord idx st)))) = forRangeAux xs.length idx.length st (body u) := by
  intro xs; induction xs with
  | nil =>
      intro rem idx st h _; cases rem with
      | nil => simp [sndWord_pairWord, forRangeAux] | cons _ _ => simp at h
  | cons b xs ih =>
      intro rem idx st h hidx; cases rem with
      | nil => simp at h
      | cons c rs =>
          have hst : forRangeStep body b (pairWord (c :: rs) (pairWord idx st)) u =
              pairWord rs (pairWord (true :: idx) (body u idx st)) := by simp [forRangeStep]
          have hidx' : true :: idx = List.replicate (true :: idx).length true := by
            conv_lhs => rw [hidx]
            simp [List.replicate_succ]
          rw [List.foldl_cons, hst, ih rs (true :: idx) (body u idx st) (Nat.succ.inj h) hidx']
          simp only [List.length_cons]; conv_rhs => rw [forRangeAux.eq_2]; rw [← hidx]

/-- Indexed bounded loop combinator in `CorePolyTimeFn`. -/
theorem core_forRange {nFn initFn : Word → Word} {body : Word → Word → Word → Word}
    (hn : CorePolyTimeFn nFn) (hinit : CorePolyTimeFn initFn)
    (hbody : CorePolyTimeFn (fun p =>
      body (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (Inv : Word → ℕ → Word → Prop) (cB kB : ℕ) (hInit : ∀ u, Inv u 0 (initFn u))
    (hStep : ∀ u k st, Inv u k st → k < (nFn u).length →
      Inv u (k + 1) (body u (List.replicate k true) st))
    (hEnd : ∀ u k st, Inv u k st → k ≤ (nFn u).length → st.length ≤ cB * (u.length + 1) ^ kB) :
    CorePolyTimeFn (fun u => forRange (nFn u).length (initFn u) (body u)) := by
  rcases hn with ⟨wn⟩; have hn' : CorePolyTimeFn nFn := ⟨wn⟩
  have hacc := core_fst_of core_snd; have hrem := core_fst_of hacc
  have hidx := core_fst_of (core_snd_of hacc); have hst := core_snd_of (core_snd_of hacc)
  have hu := core_snd_of core_snd
  have hbody' : CorePolyTimeFn (fun p =>
      body (sndWord (sndWord p)) (fstWord (sndWord (fstWord (sndWord p))))
        (sndWord (sndWord (fstWord (sndWord p))))) :=
    (core_comp hbody (core_pair hu (core_pair hidx hst))).of_eq fun p => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hstep : CorePolyTimeFn (fun p =>
      forRangeStep body ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_pair (core_consBit_of hidx true) hbody'))).of_eq fun p => by
      dsimp only [forRangeStep]; cases fstWord (fstWord (sndWord p)) <;> rfl
  let C := 2 * wn.coeff + cB + 2; let K := max wn.deg kB
  let P : Word → Word → Prop := fun u acc =>
    ∃ rem idx st, rem.length + idx.length = (nFn u).length ∧
      idx = List.replicate idx.length true ∧ acc = pairWord rem (pairWord idx st) ∧
      Inv u idx.length st
  have hloop := core_loopBits_bounded (stepFn := forRangeStep body) hn'
    (core_pair hn' (core_pair (core_const []) hinit)) hstep P C K
    (fun u => ⟨nFn u, [], initFn u, Nat.add_zero _, rfl, rfl, hInit u⟩)
    (fun u _ acc ⟨rem, idx, st, hsum, hidxEq, haccEq, hInv⟩ => by
      subst haccEq
      have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hwn : (nFn u).length ≤ wn.coeff * (u.length + 1) ^ K :=
        (wn.toPolyWitness.len_le u).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left _ _)))
      have hstLe : st.length ≤ cB * (u.length + 1) ^ K :=
        (hEnd u idx.length st hInv (by omega)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_right _ _)))
      have h1K : 1 ≤ (u.length + 1) ^ K := Nat.one_le_pow K _ hn1
      have hlen : (pairWord rem (pairWord idx st)).length ≤ C * (u.length + 1) ^ K := by
        simp only [pairWord_length]; dsimp only [C]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
      refine ⟨hlen, ?_⟩
      cases rem with
      | nil => exact ⟨[], idx, st, hsum, hidxEq, by simp [forRangeStep], hInv⟩
      | cons c rs =>
          have hNext := hStep u idx.length st hInv (by simp at hsum; omega)
          have hidx' : true :: idx = List.replicate (true :: idx).length true := by
            rw [hidxEq]; simp [List.replicate_succ]
          refine ⟨rs, true :: idx, body u idx st, by simp at hsum ⊢; omega, hidx',
            by simp [forRangeStep], ?_⟩
          rw [List.length_cons]
          conv_rhs => rw [hidxEq]
          exact hNext)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun u => by
    simpa [forRange] using forRangeStep_foldl body u (nFn u) (nFn u) [] (initFn u) rfl rfl

/-- Bounded universal quantifier over `i < n` on unary indices `List.replicate i true`. -/
def forAllRange (n : ℕ) (P : Word → Bool) : Bool :=
  (forRange n [true] (fun idx st => if st == [true] then [P idx] else [false])) == [true]

/-- Exact specification of `forAllRange n P`. -/
theorem forAllRange_eq_true_iff (n : ℕ) (P : Word → Bool) :
    forAllRange n P = true ↔ ∀ i : ℕ, i < n → P (List.replicate i true) = true := by
  have haux : ∀ (r k : ℕ) (st : Word), (st = [true] ∨ st = [false]) →
      ((forRangeAux r k st (fun idx s => if s == [true] then [P idx] else [false]) == [true]) = true ↔
        (st = [true] ∧ ∀ i : ℕ, k ≤ i → i < k + r → P (List.replicate i true) = true)) := by
    intro r; induction r with
    | zero => intro k st hst; simp only [forRangeAux, beq_iff_eq]; exact ⟨fun h => ⟨h, fun _ _ _ => by omega⟩, (·.1)⟩
    | succ r ih =>
        intro k st hst; simp only [forRangeAux]; rcases hst with rfl | rfl
        · have hstep : [P (List.replicate k true)] = [true] ∨ [P (List.replicate k true)] = [false] := by
            cases P (List.replicate k true) <;> [exact Or.inr rfl; exact Or.inl rfl]
          have hNext : (if ([true] : Word) == [true] then [P (List.replicate k true)] else [false]) =
              [P (List.replicate k true)] := rfl
          rw [hNext, ih (k + 1) [P (List.replicate k true)] hstep]; constructor
          · rintro ⟨hk, hrest⟩; refine ⟨rfl, fun i hi1 hi2 => ?_⟩
            by_cases hik : i = k
            · subst hik; injection hk
            · exact hrest i (by omega) (by omega)
          · rintro ⟨_, hall⟩
            exact ⟨by rw [hall k (le_refl k) (by omega)], fun i _ _ => hall i (by omega) (by omega)⟩
        · have hNext : (if ([false] : Word) == [true] then [P (List.replicate k true)] else [false]) =
              [false] := rfl
          rw [hNext, ih (k + 1) [false] (Or.inr rfl)]; simp
  simpa [forAllRange, forRange] using haux n 0 [true] (Or.inl rfl)

/-- Bounded universal quantification over `i < (nFn u).length` lies in `CorePolyTimeFn`. -/
theorem core_forAllRange {nFn : Word → Word} {P : Word → Word → Bool}
    (hn : CorePolyTimeFn nFn) (hP : CorePolyTimeFn (fun z => [P (fstWord z) (sndWord z)])) :
    CorePolyTimeFn (fun u => [forAllRange (nFn u).length (P u)]) := by
  let body : Word → Word → Word → Word := fun u idx st => if st == [true] then [P u idx] else [false]
  have hbody : CorePolyTimeFn (fun p => body (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_iteBool (core_eq (core_snd_of core_snd) (core_const [true]))
      (core_comp2_bool hP core_fst (core_fst_of core_snd)) (core_const [false])
  have hloop := core_forRange hn (core_const [true]) hbody
    (fun _ _ st => st = [true] ∨ st = [false]) 1 0 (fun _ => Or.inl rfl)
    (fun u k st hst _ => by
      dsimp only [body]; rcases hst with rfl | rfl
      · cases P u (List.replicate k true) <;> [exact Or.inr rfl; exact Or.inl rfl]
      · exact Or.inr rfl)
    (fun _ _ st hst _ => by rcases hst with rfl | rfl <;> simp)
  exact (core_eq hloop (core_const [true])).of_eq fun _ => rfl

/-- Count in unary how many `i < n` satisfy `P (List.replicate i true) = true`. -/
def countRangeU (n : ℕ) (P : Word → Bool) : Word :=
  forRange n [] (fun idx st => if P idx then true :: st else st)

/-- Exact length specification of `countRangeU`. -/
theorem countRangeU_eq_replicate (n : ℕ) (P : Word → Bool) :
    countRangeU n P =
      List.replicate (Finset.univ.filter fun i : Fin n => P (List.replicate i.val true) = true).card
        true := by
  have haux : ∀ (r k : ℕ) (st : Word), st = List.replicate st.length true →
      forRangeAux r k st (fun idx s => if P idx then true :: s else s) =
        List.replicate
          (st.length + (Finset.univ.filter fun j : Fin r => P (List.replicate (k + j.val) true) = true).card)
          true := by
    intro r; induction r with
    | zero => intro k st hst; simpa [forRangeAux] using hst
    | succ r ih =>
        intro k st hst; simp only [forRangeAux]
        have hst' : (if P (List.replicate k true) then true :: st else st) =
            List.replicate (if P (List.replicate k true) then true :: st else st).length true := by
          cases P (List.replicate k true)
          · exact hst
          · rw [hst]; simp [List.replicate_succ]
        rw [ih (k + 1) _ hst']; congr 1
        have hSplit :
            (Finset.univ.filter fun j : Fin (r + 1) =>
                P (List.replicate (k + j.val) true) = true).card =
              (if P (List.replicate k true) = true then 1 else 0) +
                (Finset.univ.filter fun j : Fin r =>
                  P (List.replicate ((k + 1) + j.val) true) = true).card := by
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]; congr 1
          exact Finset.sum_congr rfl fun j _ => by
            simp only [show k + (j.val + 1) = (k + 1) + j.val by omega]
        (rw [hSplit]; cases hP : P (List.replicate k true) <;> simp [hP]); omega
  simpa [countRangeU, forRange] using haux n 0 [] rfl

/-- `countRangeU` lies in `CorePolyTimeFn`. -/
theorem core_countRangeU {nFn : Word → Word} {P : Word → Word → Bool}
    (hn : CorePolyTimeFn nFn) (hP : CorePolyTimeFn (fun z => [P (fstWord z) (sndWord z)])) :
    CorePolyTimeFn (fun u => countRangeU (nFn u).length (P u)) := by
  let body : Word → Word → Word → Word := fun u idx st => if P u idx then true :: st else st
  have hbody : CorePolyTimeFn (fun p => body (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_iteBool (core_comp2_bool hP core_fst (core_fst_of core_snd))
      (core_consBit_of (core_snd_of core_snd) true) (core_snd_of core_snd)
  rcases hn with ⟨wn⟩
  exact core_forRange ⟨wn⟩ (core_const []) hbody (fun _ k st => st.length ≤ k) wn.coeff wn.deg
    (fun _ => Nat.le_refl _)
    (fun u k st hst _ => by cases hP : P u (List.replicate k true) <;> simp [hP] <;> omega)
    (fun u k st hst hk => le_trans hst (le_trans hk (wn.toPolyWitness.len_le u)))

/-- Unary integer division and remainder `pairWord (1^(a / d)) (1^(a % d))`. -/
def unaryDivModU (aU dU : Word) : Word :=
  if dU.isEmpty then pairWord [] []
  else forRange aU.length (pairWord [] []) fun _ st =>
    let q := fstWord st; let r := sndWord st
    if leU dU (true :: r) then pairWord (true :: q) [] else pairWord q (true :: r)

/-- Exact specification of `unaryDivModU`. -/
theorem unaryDivModU_eq (aU dU : Word) (hd : 0 < dU.length) :
    unaryDivModU aU dU =
      pairWord (List.replicate (aU.length / dU.length) true)
        (List.replicate (aU.length % dU.length) true) := by
  have hne : dU.isEmpty = false := by cases dU with | nil => simp at hd | cons _ _ => rfl
  let divStep : Word → Word → Word := fun _ st =>
    if leU dU (true :: sndWord st) then pairWord (true :: fstWord st) []
    else pairWord (fstWord st) (true :: sndWord st)
  have haux : ∀ r k : ℕ,
      forRangeAux r k (pairWord (List.replicate (k / dU.length) true)
        (List.replicate (k % dU.length) true)) divStep =
      pairWord (List.replicate ((k + r) / dU.length) true)
        (List.replicate ((k + r) % dU.length) true) := by
    intro r; induction r with
    | zero => intro k; simp [forRangeAux]
    | succ r ih =>
        intro k; dsimp only [forRangeAux]; have hlt := Nat.mod_lt k hd
        by_cases heq : dU.length ≤ k % dU.length + 1
        · have hk1 : k + 1 = dU.length * (k / dU.length + 1) := by
            have := Nat.div_add_mod k dU.length; rw [Nat.mul_add, Nat.mul_one]; omega
          have hst : divStep (List.replicate k true) (pairWord (List.replicate (k / dU.length) true)
              (List.replicate (k % dU.length) true)) =
              pairWord (List.replicate ((k + 1) / dU.length) true)
                (List.replicate ((k + 1) % dU.length) true) := by
            dsimp only [divStep]
            simp only [fstWord_pairWord, sndWord_pairWord, leU_eq_decide, List.length_cons,
              List.length_replicate, heq, decide_true, ↓reduceIte, ← List.replicate_succ]
            rw [show (k + 1) / dU.length = k / dU.length + 1 from by
              rw [hk1, Nat.mul_div_cancel_left _ hd],
              show (k + 1) % dU.length = 0 from by rw [hk1, Nat.mul_mod_right],
              List.replicate_zero]
          rw [hst, show k + (r + 1) = (k + 1) + r by omega]; exact ih (k + 1)
        · have hk1 : k + 1 = (k % dU.length + 1) + dU.length * (k / dU.length) := by
            have := Nat.div_add_mod k dU.length; omega
          have hr1 : k % dU.length + 1 < dU.length := by omega
          have hst : divStep (List.replicate k true) (pairWord (List.replicate (k / dU.length) true)
              (List.replicate (k % dU.length) true)) =
              pairWord (List.replicate ((k + 1) / dU.length) true)
                (List.replicate ((k + 1) % dU.length) true) := by
            dsimp only [divStep]
            simp only [fstWord_pairWord, sndWord_pairWord, leU_eq_decide, List.length_cons,
              List.length_replicate, heq, decide_false, Bool.false_eq_true, ↓reduceIte,
              ← List.replicate_succ]
            rw [show (k + 1) / dU.length = k / dU.length from by
              rw [hk1, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr1, Nat.zero_add],
              show (k + 1) % dU.length = k % dU.length + 1 from by
                rw [hk1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]]
          rw [hst, show k + (r + 1) = (k + 1) + r by omega]; exact ih (k + 1)
  unfold unaryDivModU; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  simpa [forRange, divStep] using haux aU.length 0

/-- `unaryDivModU` lies in `CorePolyTimeFn2`. -/
theorem core_unaryDivModU : CorePolyTimeFn2 unaryDivModU := by
  let body : Word → Word → Word → Word := fun u _ st =>
    if leU (sndWord u) (true :: sndWord st) then pairWord (true :: fstWord st) []
    else pairWord (fstWord st) (true :: sndWord st)
  have hst := core_snd_of core_snd; have hq := core_fst_of hst; have hr := core_snd_of hst
  have hbody : CorePolyTimeFn (fun p => body (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_iteBool (core_comp2_bool core_leU (core_snd_of core_fst) (core_consBit_of hr true))
      (core_pair (core_consBit_of hq true) (core_const [])) (core_pair hq (core_consBit_of hr true))
  have hloop := core_forRange core_fst (core_const (pairWord [] [])) hbody
    (fun _ k st => ∃ q r : Word, st = pairWord q r ∧ q.length + r.length ≤ k) 3 1
    (fun _ => ⟨[], [], rfl, Nat.zero_le _⟩)
    (fun _ k st ⟨q, r, hst, hqr⟩ _ => by
      subst hst; dsimp only [body]; simp only [fstWord_pairWord, sndWord_pairWord]
      split_ifs
      · exact ⟨true :: q, [], rfl, by simp; omega⟩
      · exact ⟨q, true :: r, rfl, by simp; omega⟩)
    (fun u k st ⟨q, r, hst, hqr⟩ hk => by
      subst hst; have := fstWord_length_le u; rw [pairWord_length, Nat.pow_one]; omega)
  exact (core_iteBool (core_isNil_of core_snd) (core_const (pairWord [] [])) hloop).of_eq fun z => by
    unfold unaryDivModU; cases (sndWord z).isEmpty <;> rfl

/-- Unary integer square root `unarySqrtW mU = List.replicate (Nat.sqrt mU.length) true`. -/
def unarySqrtW (mU : Word) : Word :=
  fstWord (forRange mU.length (pairWord [] []) fun _ st =>
    let kU := fstWord st; let sqNext := true :: (sndWord st ++ kU ++ kU)
    if leU sqNext mU then pairWord (true :: kU) sqNext else st)

/-- `unarySqrtW mU = List.replicate (Nat.sqrt mU.length) true`. -/
theorem unarySqrtW_eq_replicate (mU : Word) :
    unarySqrtW mU = List.replicate (Nat.sqrt mU.length) true := by
  let stepFn : Word → Word → Word := fun _ st =>
    let kU := fstWord st; let sqNext := true :: (sndWord st ++ kU ++ kU)
    if leU sqNext mU then pairWord (true :: kU) sqNext else st
  have haux : ∀ r t : ℕ,
      forRangeAux r t (pairWord (List.replicate (min t (Nat.sqrt mU.length)) true)
        (List.replicate ((min t (Nat.sqrt mU.length)) * (min t (Nat.sqrt mU.length))) true))
        stepFn =
      pairWord (List.replicate (min (t + r) (Nat.sqrt mU.length)) true)
        (List.replicate ((min (t + r) (Nat.sqrt mU.length)) *
          (min (t + r) (Nat.sqrt mU.length))) true) := by
    intro r; induction r with
    | zero => intro t; simp [forRangeAux]
    | succ r ih =>
        intro t; simp only [forRangeAux]
        have hstep : stepFn (List.replicate t true)
            (pairWord (List.replicate (min t (Nat.sqrt mU.length)) true)
              (List.replicate ((min t (Nat.sqrt mU.length)) * (min t (Nat.sqrt mU.length))) true)) =
            pairWord (List.replicate (min (t + 1) (Nat.sqrt mU.length)) true)
              (List.replicate ((min (t + 1) (Nat.sqrt mU.length)) *
                (min (t + 1) (Nat.sqrt mU.length))) true) := by
          dsimp only [stepFn]; simp only [fstWord_pairWord, sndWord_pairWord, leU_eq_decide,
            List.length_cons, List.length_append, List.length_replicate]
          by_cases hlt : t < Nat.sqrt mU.length
          · have hsq : t * t + t + t + 1 ≤ mU.length := by
              have h1 := Nat.mul_le_mul hlt hlt; have h2 := Nat.sqrt_le mU.length; nlinarith
            rw [Nat.min_eq_left (Nat.le_of_lt hlt), Nat.min_eq_left hlt]
            simp only [hsq, decide_true, ↓reduceIte, ← List.replicate_add]
            rw [← List.replicate_succ (a := true), ← List.replicate_succ (a := true),
              show (t * t + t + t) + 1 = (t + 1) * (t + 1) by ring]
          · have hgt : ¬ (Nat.sqrt mU.length * Nat.sqrt mU.length + Nat.sqrt mU.length +
                Nat.sqrt mU.length + 1 ≤ mU.length) := by have := Nat.lt_succ_sqrt mU.length; nlinarith
            rw [Nat.min_eq_right (Nat.le_of_not_lt hlt), Nat.min_eq_right (by omega)]
            simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hstep, show t + (r + 1) = (t + 1) + r by omega]; exact ih (t + 1)
  have h0 := haux mU.length 0
  simp only [Nat.min_zero, Nat.zero_mul, Nat.zero_add, List.replicate_zero,
    Nat.min_eq_right (Nat.sqrt_le_self mU.length)] at h0
  simpa [unarySqrtW, forRange, stepFn] using congrArg fstWord h0

/-- `unarySqrtW` lies in `CorePolyTimeFn`. -/
theorem core_unarySqrtW : CorePolyTimeFn unarySqrtW := by
  let body : Word → Word → Word → Word := fun u _ st =>
    let kU := fstWord st; let sqNext := true :: (sndWord st ++ kU ++ kU)
    if leU sqNext u then pairWord (true :: kU) sqNext else st
  have hst := core_snd_of core_snd; have hkU := core_fst_of hst
  have hsqNext := core_consBit_of (core_append (core_append (core_snd_of hst) hkU) hkU) true
  have hbody : CorePolyTimeFn (fun p => body (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_iteBool (core_comp2_bool core_leU hsqNext core_fst)
      (core_pair (core_consBit_of hkU true) hsqNext) hst
  have hloop := core_forRange core_id (core_const (pairWord [] [])) hbody
    (fun u _ st => ∃ kU sqU : Word, st = pairWord kU sqU ∧ kU.length ≤ sqU.length ∧
      sqU.length ≤ u.length) 3 1 (fun _ => ⟨[], [], rfl, Nat.le_refl _, Nat.zero_le _⟩)
    (fun u _ st ⟨kU, sqU, hst, hks, hsu⟩ _ => by
      subst hst; dsimp only [body]; simp only [fstWord_pairWord, sndWord_pairWord]
      by_cases hle : leU (true :: (sqU ++ kU ++ kU)) u = true
      · rw [hle]; simp only [↓reduceIte]
        refine ⟨true :: kU, true :: (sqU ++ kU ++ kU), rfl, ?_,
          by rwa [leU_eq_decide, decide_eq_true_eq] at hle⟩
        simp only [List.length_cons, List.length_append]; omega
      · rw [Bool.eq_false_iff.mpr hle]; exact ⟨kU, sqU, rfl, hks, hsu⟩)
    (fun u _ st ⟨kU, sqU, hst, hks, hsu⟩ _ => by
      subst hst; rw [pairWord_length, Nat.pow_one]; omega)
  exact core_fst_of hloop

/-- Canonical minimal LSB-first binary encoding of `ℕ` (`0 ↦ []`). -/
def natToBin : ℕ → Word
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: natToBin ((n + 1) / 2)
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos _) (by decide)

/-- Canonical LSB-first binary encoding of `0` is `[]`. -/
@[simp] theorem natToBin_zero : natToBin 0 = [] := by conv_lhs => unfold natToBin

private theorem natToBin_succ (n : ℕ) :
    natToBin (n + 1) = decide ((n + 1) % 2 = 1) :: natToBin ((n + 1) / 2) := by
  conv_lhs => unfold natToBin

/-- `bitsToNat (natToBin n) = n`. -/
theorem bitsToNat_natToBin : ∀ n : ℕ, bitsToNat (natToBin n) = n := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [bitsToNat]
      | succ k =>
          rw [natToBin_succ, bitsToNat, ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by decide))]
          rcases Nat.mod_two_eq_zero_or_one (k + 1) with hm | hm <;> simp [hm] <;> omega

/-- Recursive canonicalization dropping trailing `false` bits from an LSB-first binary word. -/
def trimBinRec : Word → Word
  | [] => []
  | b :: bs => let t := trimBinRec bs; if t.isEmpty && !b then [] else b :: t

/-- Word-level `trimBin` via MSB-to-LSB `foldl` on `w.reverse`. -/
def trimBin (w : Word) : Word :=
  w.reverse.foldl (fun acc b => if acc.isEmpty && !b then [] else b :: acc) []

/-- `trimBin w = trimBinRec w`. -/
theorem trimBin_eq_trimBinRec (w : Word) : trimBin w = trimBinRec w := by
  unfold trimBin; induction w with
  | nil => rfl
  | cons b bs ih => rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl

/-- `trimBinRec w = natToBin (bitsToNat w)`. -/
theorem trimBinRec_eq_natToBin (w : Word) : trimBinRec w = natToBin (bitsToNat w) := by
  induction w with
  | nil => simp [trimBinRec, bitsToNat]
  | cons b bs ih =>
      rw [trimBinRec, ih, bitsToNat]
      by_cases h0 : bitsToNat bs = 0
      · rw [show natToBin (bitsToNat bs) = [] by rw [h0, natToBin_zero]]
        cases b <;> simp [h0, natToBin_succ]
      · have hne : (natToBin (bitsToNat bs)).isEmpty = false := by
          cases hnt : natToBin (bitsToNat bs) with
          | nil => have := congrArg bitsToNat hnt; rw [bitsToNat_natToBin] at this; exact absurd this h0
          | cons _ _ => rfl
        have hnz : (if b then 1 else 0) + 2 * bitsToNat bs =
            ((if b then 1 else 0) + 2 * bitsToNat bs - 1) + 1 := by omega
        simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        conv_rhs => rw [hnz, natToBin_succ]
        rw [← hnz]; cases b
        · simp [show (0 + 2 * bitsToNat bs) % 2 = 0 by omega, show (0 + 2 * bitsToNat bs) / 2 = bitsToNat bs by omega]
        · simp [show (1 + 2 * bitsToNat bs) % 2 = 1 by omega, show (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs by omega]

/-- `trimBin w = natToBin (bitsToNat w)`. -/
theorem trimBin_eq_natToBin (w : Word) : trimBin w = natToBin (bitsToNat w) :=
  (trimBin_eq_trimBinRec w).trans (trimBinRec_eq_natToBin w)

/-- `trimBin` leaves `natToBin n` invariant. -/
@[simp] theorem trimBin_natToBin (n : ℕ) : trimBin (natToBin n) = natToBin n := by
  rw [trimBin_eq_natToBin, bitsToNat_natToBin]

/-- `(trimBin w).length ≤ w.length`. -/
theorem trimBin_length_le (w : Word) : (trimBin w).length ≤ w.length := by
  rw [trimBin_eq_trimBinRec]; induction w with
  | nil => exact Nat.le_refl _
  | cons b bs ih => simp only [trimBinRec, List.length_cons]; (split_ifs <;> simp); omega

/-- `(natToBin n).length ≤ B + 1` whenever `n ≤ 2 ^ B`. -/
theorem natToBin_length_le_of_le_two_pow {n B : ℕ} (hle : n ≤ 2 ^ B) :
    (natToBin n).length ≤ B + 1 := by
  induction B generalizing n with
  | zero =>
      simp only [pow_zero] at hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl <;> [simp; (rw [natToBin_succ]; simp)]
  | succ B ih =>
      cases n with
      | zero => simp
      | succ k =>
          rw [natToBin_succ, List.length_cons]
          exact Nat.succ_le_succ (ih (by rw [pow_succ'] at hle; omega))

/-- Monotonicity of `(natToBin n).length`. -/
theorem natToBin_length_mono {a b : ℕ} (hab : a ≤ b) : (natToBin a).length ≤ (natToBin b).length := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
      cases a with
      | zero => simp
      | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
              rw [natToBin_succ, natToBin_succ, List.length_cons, List.length_cons]
              exact Nat.succ_le_succ (ih ((a' + 1) / 2) (Nat.div_lt_self (Nat.succ_pos a') (by decide)) (by omega))

private theorem forRange_getBitW_foldl (f : Bool → Word → Word) (w init : Word) :
    forRange w.length init (fun idx st => f ((getBitW w idx).headD false) st) =
      w.foldl (fun acc b => f b acc) init := by
  have haux : ∀ (r k : ℕ) (xs st : Word), xs = w.drop k → r = xs.length →
      forRangeAux r k st (fun idx s => f ((getBitW w idx).headD false) s) = xs.foldl (fun acc b => f b acc) st := by
    intro r; induction r with
    | zero => intro k xs st _ hr; cases xs with | nil => rfl | cons _ _ => simp at hr
    | succ r ih =>
        intro k xs st hdrop hr; cases xs with
        | nil => simp at hr
        | cons b bs =>
            have hk_lt : k < w.length := by
              by_contra hge; rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)] at hdrop; cases hdrop
            have h1 := List.drop_eq_getElem_cons hk_lt; rw [← hdrop] at h1
            have hgb : (getBitW w (List.replicate k true)).headD false = b := by
              rw [getBitW_eq, List.length_replicate, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
              injection h1 with hhead _; simp [hhead]
            dsimp only [forRangeAux]; rw [hgb, List.foldl_cons]
            exact ih (k + 1) bs (f b st) (List.cons.inj h1).2 (by simp at hr; omega)
  exact haux w.length 0 w init (by simp) rfl

/-- `trimBin` lies in `CorePolyTimeFn`. -/
theorem core_trimBin : CorePolyTimeFn trimBin := by
  let body : Word → Word → Word → Word := fun u idx st =>
    let b := (getBitW u.reverse idx).headD false; if st.isEmpty && !b then [] else b :: st
  have hbit : CorePolyTimeFn (fun p => [(getBitW (fstWord p).reverse (fstWord (sndWord p))).headD false]) :=
    (core_eq (core_headBit_of (core_comp2 core_getBitW (core_comp core_reverse_kst core_fst)
      (core_fst_of core_snd))) (core_const [true])).of_eq fun p => by
      cases getBitW (fstWord p).reverse (fstWord (sndWord p)) with | nil => rfl | cons b _ => cases b <;> rfl
  have hbody : CorePolyTimeFn (fun p => body (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst := core_snd_of core_snd
    exact (core_iteBool (core_isNil_of hst) (core_iteBool hbit (core_const [true]) (core_const []))
      (core_iteBool hbit (core_consBit_of hst true) (core_consBit_of hst false))).of_eq fun p => by
      dsimp only [body]; cases (getBitW (fstWord p).reverse (fstWord (sndWord p))).headD false <;>
        cases sndWord (sndWord p) <;> simp
  have hloop := core_forRange core_reverse_kst (core_const []) hbody (fun _ k st => st.length ≤ k) 1 1
    (fun _ => Nat.le_refl _) (fun u k st _ _ => by dsimp only [body]; (split_ifs <;> simp); omega)
    (fun u k st hle hk => by rw [List.length_reverse] at hk; rw [Nat.one_mul, Nat.pow_one]; omega)
  exact hloop.of_eq fun u =>
    forRange_getBitW_foldl (fun b acc => if acc.isEmpty && !b then [] else b :: acc) u.reverse []

/-- Boolean helper reading bit `idx.length` of `w` (`w.getD idx.length false`). -/
def bitB (w idx : Word) : Bool := (getBitW w idx).headD false

/-- `bitB w (List.replicate k true) = w.getD k false`. -/
theorem bitB_replicate (w : Word) (k : ℕ) : bitB w (List.replicate k true) = w.getD k false := by
  unfold bitB; rw [getBitW_eq, List.length_replicate]; rfl

/-- `bitB` lies in `CorePolyTimeBool2`. -/
theorem core_bitB : CorePolyTimeBool2 bitB :=
  (core_eq (core_headBit_of core_getBitW) (core_const [true])).of_eq fun z => by
    unfold bitB; cases getBitW (fstWord z) (sndWord z) with | nil => rfl | cons b _ => cases b <;> rfl

/-- `[false/true]`: `bitsToNat w < 2 ^ w.length`. -/
theorem bitsToNat_lt_two_pow (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih => simp only [bitsToNat, List.length_cons, pow_succ']; cases b <;> simp <;> omega

/-- Concatenation formula for `bitsToNat`. -/
theorem bitsToNat_append (xs ys : Word) :
    bitsToNat (xs ++ ys) = bitsToNat xs + 2 ^ xs.length * bitsToNat ys := by
  induction xs with
  | nil => simp [bitsToNat]
  | cons b bs ih => simp only [List.cons_append, bitsToNat, List.length_cons, ih, pow_succ']; cases b <;> simp <;> ring

/-- Step recurrence for `bitsToNat (w.take (k + 1))`. -/
theorem bitsToNat_take_succ (w : Word) (k : ℕ) :
    bitsToNat (w.take (k + 1)) = bitsToNat (w.take k) + (if w.getD k false then 2 ^ k else 0) := by
  by_cases hk : k < w.length
  · rw [List.take_succ_eq_append_getElem hk, bitsToNat_append, List.length_take_of_le (Nat.le_of_lt hk),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    cases w[k] <;> simp [bitsToNat]
  · have hge : w.length ≤ k := Nat.le_of_not_lt hk
    rw [List.take_of_length_le (by omega), List.take_of_length_le hge,
      show w.getD k false = false from by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl]
    simp

/-- Padding `w.take m` for `m ≥ w.length` leaves `bitsToNat` unchanged. -/
theorem bitsToNat_take_of_le (w : Word) {m : ℕ} (hm : w.length ≤ m) :
    bitsToNat (w.take m) = bitsToNat w := by rw [List.take_of_length_le hm]

/-- Unary equality check `a.length == b.length` in `CorePolyTimeBool2`. -/
def eqLenU (a b : Word) : Bool := leU a b && leU b a

/-- `eqLenU a b = decide (a.length = b.length)`. -/
theorem eqLenU_eq_decide (a b : Word) : eqLenU a b = decide (a.length = b.length) := by
  unfold eqLenU; rw [leU_eq_decide, leU_eq_decide]
  exact Bool.eq_iff_iff.mpr (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)

/-- `eqLenU` lies in `CorePolyTimeBool2`. -/
theorem core_eqLenU : CorePolyTimeBool2 eqLenU :=
  (core_iteBool core_leU (core_comp2_bool core_leU core_snd core_fst) (core_const [false])).of_eq
    fun z => by unfold eqLenU; cases leU (fstWord z) (sndWord z) <;> rfl

/-- Binary strict comparison `bitsToNat a < bitsToNat b` via LSB-to-MSB scan. -/
def binLtW (a b : Word) : Bool :=
  (forRange (unaryMaxW a b).length [false] fun idx st =>
    if bitB a idx == bitB b idx then st else [!bitB a idx]) == [true]

/-- Binary non-strict comparison `bitsToNat a ≤ bitsToNat b`. -/
def binLeW (a b : Word) : Bool := !binLtW b a

/-- Exact specification `binLtW a b = decide (bitsToNat a < bitsToNat b)`. -/
theorem binLtW_eq_decide (a b : Word) : binLtW a b = decide (bitsToNat a < bitsToNat b) := by
  let step : Word → Word → Word := fun idx st =>
    if bitB a idx == bitB b idx then st else [!bitB a idx]
  have haux : ∀ r k : ℕ, forRangeAux r k [decide (bitsToNat (a.take k) < bitsToNat (b.take k))] step =
      [decide (bitsToNat (a.take (k + r)) < bitsToNat (b.take (k + r)))] := by
    intro r; induction r with
    | zero => intro k; simp [forRangeAux]
    | succ r ih =>
        intro k; dsimp only [forRangeAux]
        have hst : step (List.replicate k true) [decide (bitsToNat (a.take k) < bitsToNat (b.take k))] =
            [decide (bitsToNat (a.take (k + 1)) < bitsToNat (b.take (k + 1)))] := by
          dsimp only [step]; rw [bitB_replicate, bitB_replicate, bitsToNat_take_succ, bitsToNat_take_succ]
          have ha : bitsToNat (a.take k) < 2 ^ k := lt_of_lt_of_le (bitsToNat_lt_two_pow _)
            (Nat.pow_le_pow_right (by omega) (List.length_take_le k a))
          have hb : bitsToNat (b.take k) < 2 ^ k := lt_of_lt_of_le (bitsToNat_lt_two_pow _)
            (Nat.pow_le_pow_right (by omega) (List.length_take_le k b))
          cases haBit : a.getD k false <;> cases hbBit : b.getD k false
          · simp only [↓reduceIte, beq_self_eq_true, Bool.false_eq_true, add_zero]
          · simp only [show (false == true) = false by rfl, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            exact congrArg (fun x => [x]) (decide_eq_true (by omega)).symm
          · simp only [show (true == false) = false by rfl, Bool.false_eq_true, ↓reduceIte, Bool.not_true, add_zero]
            exact congrArg (fun x => [x]) (decide_eq_false (by omega)).symm
          · simp only [↓reduceIte, beq_self_eq_true]; congr 2; apply propext; omega
        rw [hst, show k + (r + 1) = (k + 1) + r by omega]; exact ih (k + 1)
  have h0 := haux (unaryMaxW a b).length 0
  simp only [List.take_zero, bitsToNat, lt_self_iff_false, decide_false, Nat.zero_add] at h0
  have hm : max a.length b.length = (unaryMaxW a b).length := (unaryMaxW_length a b).symm
  change (forRangeAux (unaryMaxW a b).length 0 [false] step == [true]) = _
  rw [h0, bitsToNat_take_of_le a (by rw [← hm]; exact le_max_left _ _),
    bitsToNat_take_of_le b (by rw [← hm]; exact le_max_right _ _)]
  cases decide (bitsToNat a < bitsToNat b) <;> rfl

/-- Exact specification `binLeW a b = decide (bitsToNat a ≤ bitsToNat b)`. -/
theorem binLeW_eq_decide (a b : Word) : binLeW a b = decide (bitsToNat a ≤ bitsToNat b) := by
  unfold binLeW; rw [binLtW_eq_decide]
  exact Bool.eq_iff_iff.mpr (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega)

/-- `binLtW` lies in `CorePolyTimeBool2`. -/
theorem core_binLtW : CorePolyTimeBool2 binLtW := by
  let body : Word → Word → Word → Word := fun z idx st =>
    if bitB (fstWord z) idx == bitB (sndWord z) idx then st else [!bitB (fstWord z) idx]
  have hb1 : CorePolyTimeFn (fun p => [bitB (fstWord (fstWord p)) (fstWord (sndWord p))]) :=
    core_comp2_bool core_bitB (core_fst_of core_fst) (core_fst_of core_snd)
  have hb2 : CorePolyTimeFn (fun p => [bitB (sndWord (fstWord p)) (fstWord (sndWord p))]) :=
    core_comp2_bool core_bitB (core_snd_of core_fst) (core_fst_of core_snd)
  have hst := core_snd_of core_snd
  have hbody : CorePolyTimeFn (fun p =>
      body (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_eq hb1 hb2) hst
      (core_iteBool hb1 (core_const [false]) (core_const [true]))).of_eq fun p => by
      dsimp only [body]
      cases bitB (fstWord (fstWord p)) (fstWord (sndWord p)) <;>
        cases bitB (sndWord (fstWord p)) (fstWord (sndWord p)) <;> rfl
  have hloop := core_forRange core_unaryMaxW (core_const [false]) hbody
    (fun _ _ st => st = [true] ∨ st = [false]) 1 0
    (fun _ => Or.inr rfl)
    (fun z k st hst _ => by
      dsimp only [body]
      split_ifs
      · exact hst
      · cases bitB (fstWord z) (List.replicate k true) <;> [exact Or.inl rfl; exact Or.inr rfl])
    (fun _ _ st hst _ => by rcases hst with rfl | rfl <;> simp)
  exact (core_eq hloop (core_const [true])).of_eq fun z => rfl

/-- `binLeW` lies in `CorePolyTimeBool2`. -/
theorem core_binLeW : CorePolyTimeBool2 binLeW :=
  (core_iteBool (core_comp2_bool core_binLtW core_snd core_fst)
    (core_const [false]) (core_const [true])).of_eq fun z => by
    unfold binLeW; cases binLtW (sndWord z) (fstWord z) <;> rfl

/-- Canonical binary addition `binAddW a b = natToBin (bitsToNat a + bitsToNat b)`. -/
def binAddW (a b : Word) : Word :=
  let p := forRange (unaryMaxW a b).length (pairWord [] [false]) fun idx st =>
    let b1 := bitB a idx; let b2 := bitB b idx; let c := sndWord st == [true]
    pairWord (xor b1 (xor b2 c) :: fstWord st) [(b1 && b2) || (c && (b1 || b2))]
  trimBin ((fstWord p).reverse ++ (if sndWord p == [true] then [true] else []))

/-- `binAddW a b = natToBin (bitsToNat a + bitsToNat b)`. -/
theorem binAddW_eq (a b : Word) : binAddW a b = natToBin (bitsToNat a + bitsToNat b) := by
  let step : Word → Word → Word := fun idx st =>
    let b1 := bitB a idx; let b2 := bitB b idx; let c := sndWord st == [true]
    pairWord (xor b1 (xor b2 c) :: fstWord st) [(b1 && b2) || (c && (b1 || b2))]
  have haux : ∀ (r k : ℕ) (outRev : Word) (c : Bool), outRev.length = k →
      bitsToNat outRev.reverse + (if c then 2 ^ k else 0) = bitsToNat (a.take k) + bitsToNat (b.take k) →
      ∃ outRev' c', forRangeAux r k (pairWord outRev [c]) step = pairWord outRev' [c'] ∧
        outRev'.length = k + r ∧
        bitsToNat outRev'.reverse + (if c' then 2 ^ (k + r) else 0) =
          bitsToNat (a.take (k + r)) + bitsToNat (b.take (k + r)) := by
    intro r; induction r with
    | zero => intro k o c hl hs; exact ⟨o, c, rfl, hl, hs⟩
    | succ r ih =>
        intro k outRev c hl hs
        have hstep : step (List.replicate k true) (pairWord outRev [c]) =
            pairWord (xor (a.getD k false) (xor (b.getD k false) c) :: outRev)
              [(a.getD k false && b.getD k false) || (c && (a.getD k false || b.getD k false))] := by
          dsimp only [step]; rw [bitB_replicate, bitB_replicate, fstWord_pairWord, sndWord_pairWord]
          cases c <;> rfl
        dsimp only [forRangeAux]; rw [hstep]
        have hs' :
            bitsToNat (xor (a.getD k false) (xor (b.getD k false) c) :: outRev).reverse +
                (if (a.getD k false && b.getD k false) || (c && (a.getD k false || b.getD k false))
                  then 2 ^ (k + 1) else 0) =
              bitsToNat (a.take (k + 1)) + bitsToNat (b.take (k + 1)) := by
          rw [List.reverse_cons, bitsToNat_append, List.length_reverse, hl,
            bitsToNat_take_succ, bitsToNat_take_succ, Nat.pow_succ, show 2 ^ k * 2 = 2 * 2 ^ k by ring]
          rcases haBit : a.getD k false with _ | _ <;> rcases hbBit : b.getD k false with _ | _ <;>
            rcases hcBit : c with _ | _ <;> simp [bitsToNat, haBit, hbBit, hcBit] at hs ⊢ <;> omega
        obtain ⟨o', c', ho', hl', hs''⟩ := ih (k + 1) _ _ (by simp [hl]) hs'
        rw [show k + (r + 1) = (k + 1) + r by omega]; exact ⟨o', c', ho', hl', hs''⟩
  obtain ⟨outRev', c', hp, hlen, hs⟩ := haux (unaryMaxW a b).length 0 [] false rfl (by simp [bitsToNat])
  unfold binAddW forRange
  change trimBin ((fstWord (forRangeAux (unaryMaxW a b).length 0 (pairWord [] [false]) step)).reverse ++
    if sndWord (forRangeAux (unaryMaxW a b).length 0 (pairWord [] [false]) step) == [true]
    then [true] else []) = _
  rw [hp, fstWord_pairWord, sndWord_pairWord]; rw [zero_add] at hs hlen
  have hm : max a.length b.length = (unaryMaxW a b).length := (unaryMaxW_length a b).symm
  rw [bitsToNat_take_of_le a (by rw [← hm]; exact le_max_left _ _),
    bitsToNat_take_of_le b (by rw [← hm]; exact le_max_right _ _)] at hs
  rw [trimBin_eq_natToBin, bitsToNat_append, List.length_reverse, hlen, ← hs]
  cases c' <;> simp [bitsToNat]

/-- `binAddW` lies in `CorePolyTimeFn2`. -/
theorem core_binAddW : CorePolyTimeFn2 binAddW := by
  let body : Word → Word → Word → Word := fun z idx st =>
    let b1 := bitB (fstWord z) idx; let b2 := bitB (sndWord z) idx; let c := sndWord st == [true]
    pairWord (xor b1 (xor b2 c) :: fstWord st) [(b1 && b2) || (c && (b1 || b2))]
  have hb1 := core_comp2_bool core_bitB (core_fst_of core_fst) (core_fst_of core_snd)
  have hb2 := core_comp2_bool core_bitB (core_snd_of core_fst) (core_fst_of core_snd)
  have hst := core_snd_of core_snd; have hout := core_fst_of hst
  have hc := core_eq (core_snd_of hst) (core_const [true])
  have hsum : CorePolyTimeFn (fun p =>
      [xor (bitB (fstWord (fstWord p)) (fstWord (sndWord p)))
        (xor (bitB (sndWord (fstWord p)) (fstWord (sndWord p)))
          (sndWord (sndWord (sndWord p)) == [true]))]) :=
    (core_iteBool hb1
      (core_iteBool hb2 (core_iteBool hc (core_const [true]) (core_const [false]))
        (core_iteBool hc (core_const [false]) (core_const [true])))
      (core_iteBool hb2 (core_iteBool hc (core_const [false]) (core_const [true]))
        (core_iteBool hc (core_const [true]) (core_const [false])))).of_eq fun p => by
      cases bitB (fstWord (fstWord p)) (fstWord (sndWord p)) <;>
        cases bitB (sndWord (fstWord p)) (fstWord (sndWord p)) <;>
        cases (sndWord (sndWord (sndWord p)) == [true]) <;> rfl
  have hc' : CorePolyTimeFn (fun p =>
      [(bitB (fstWord (fstWord p)) (fstWord (sndWord p)) &&
          bitB (sndWord (fstWord p)) (fstWord (sndWord p))) ||
        ((sndWord (sndWord (sndWord p)) == [true]) &&
          (bitB (fstWord (fstWord p)) (fstWord (sndWord p)) ||
            bitB (sndWord (fstWord p)) (fstWord (sndWord p))))]) :=
    (core_iteBool hb1 (core_iteBool hb2 (core_const [true]) hc)
      (core_iteBool hb2 hc (core_const [false]))).of_eq fun p => by
      cases bitB (fstWord (fstWord p)) (fstWord (sndWord p)) <;>
        cases bitB (sndWord (fstWord p)) (fstWord (sndWord p)) <;>
        cases (sndWord (sndWord (sndWord p)) == [true]) <;> rfl
  have hbody : CorePolyTimeFn (fun p => body (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_iteBool hsum (core_consBit_of hout true) (core_consBit_of hout false)) hc').of_eq fun p => by
      dsimp only [body]; cases xor (bitB (fstWord (fstWord p)) (fstWord (sndWord p)))
          (xor (bitB (sndWord (fstWord p)) (fstWord (sndWord p)))
            (sndWord (sndWord (sndWord p)) == [true])) <;> rfl
  have hloop := core_forRange core_unaryMaxW (core_const (pairWord [] [false])) hbody
    (fun _ k st => ∃ (o : Word) (c : Bool), st = pairWord o [c] ∧ o.length = k) 3 1
    (fun _ => ⟨[], false, rfl, rfl⟩)
    (fun z k st ⟨o, c, hstEq, hol⟩ _ => by subst hstEq; exact ⟨_, _, rfl, by simp [body, hol]⟩)
    (fun z k st ⟨o, c, hstEq, hol⟩ hk => by
      subst hstEq
      have hmx : (unaryMaxW (fstWord z) (sndWord z)).length ≤ z.length := by
        rw [unaryMaxW_length]; have := fstWord_length_le z; have := sndWord_length_le z; omega
      rw [pairWord_length, Nat.pow_one]; simp only [List.length_singleton]; omega)
  exact (core_comp core_trimBin (core_append (core_comp core_reverse_kst (core_fst_of hloop))
    (core_iteBool (core_eq (core_snd_of hloop) (core_const [true])) (core_const [true]) (core_const [])))).of_eq
    fun _ => rfl

/-- Canonical truncated binary subtraction `binSubW a b = natToBin (bitsToNat a - bitsToNat b)`. -/
def binSubW (a b : Word) : Word :=
  if binLtW a b then []
  else
    let p := forRange (unaryMaxW a b).length (pairWord [] [false]) fun idx st =>
      let b1 := bitB a idx; let b2 := bitB b idx; let bw := sndWord st == [true]
      pairWord (xor b1 (xor b2 bw) :: fstWord st) [(!b1 && (b2 || bw)) || (b2 && bw)]
    trimBin (fstWord p).reverse

/-- `binSubW a b = natToBin (bitsToNat a - bitsToNat b)`. -/
theorem binSubW_eq (a b : Word) : binSubW a b = natToBin (bitsToNat a - bitsToNat b) := by
  by_cases hlt : bitsToNat a < bitsToNat b
  · unfold binSubW; rw [show binLtW a b = true by rw [binLtW_eq_decide, decide_eq_true hlt]]
    simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)]
  · have hbf : binLtW a b = false := by rw [binLtW_eq_decide, decide_eq_false hlt]
    let step : Word → Word → Word := fun idx st =>
      let b1 := bitB a idx; let b2 := bitB b idx; let bw := sndWord st == [true]
      pairWord (xor b1 (xor b2 bw) :: fstWord st) [(!b1 && (b2 || bw)) || (b2 && bw)]
    have haux : ∀ (r k : ℕ) (outRev : Word) (bw : Bool), outRev.length = k →
        bitsToNat outRev.reverse + bitsToNat (b.take k) = bitsToNat (a.take k) + (if bw then 2 ^ k else 0) →
        ∃ outRev' bw', forRangeAux r k (pairWord outRev [bw]) step = pairWord outRev' [bw'] ∧
          outRev'.length = k + r ∧
          bitsToNat outRev'.reverse + bitsToNat (b.take (k + r)) =
            bitsToNat (a.take (k + r)) + (if bw' then 2 ^ (k + r) else 0) := by
      intro r; induction r with
      | zero => intro k o bw hl hs; exact ⟨o, bw, rfl, hl, hs⟩
      | succ r ih =>
          intro k outRev bw hl hs
          have hstep : step (List.replicate k true) (pairWord outRev [bw]) =
              pairWord (xor (a.getD k false) (xor (b.getD k false) bw) :: outRev)
                [(!a.getD k false && (b.getD k false || bw)) || (b.getD k false && bw)] := by
            dsimp only [step]; rw [bitB_replicate, bitB_replicate, fstWord_pairWord, sndWord_pairWord]
            cases bw <;> rfl
          dsimp only [forRangeAux]; rw [hstep]
          have hs' :
              bitsToNat (xor (a.getD k false) (xor (b.getD k false) bw) :: outRev).reverse +
                  bitsToNat (b.take (k + 1)) =
                bitsToNat (a.take (k + 1)) +
                  (if (!a.getD k false && (b.getD k false || bw)) || (b.getD k false && bw)
                    then 2 ^ (k + 1) else 0) := by
            rw [List.reverse_cons, bitsToNat_append, List.length_reverse, hl,
              bitsToNat_take_succ, bitsToNat_take_succ, Nat.pow_succ, show 2 ^ k * 2 = 2 * 2 ^ k by ring]
            rcases haBit : a.getD k false with _ | _ <;> rcases hbBit : b.getD k false with _ | _ <;>
              rcases hbwBit : bw with _ | _ <;> simp [bitsToNat, haBit, hbBit, hbwBit] at hs ⊢ <;> omega
          obtain ⟨o', bw', ho', hl', hs''⟩ := ih (k + 1) _ _ (by simp [hl]) hs'
          rw [show k + (r + 1) = (k + 1) + r by omega]; exact ⟨o', bw', ho', hl', hs''⟩
    unfold binSubW forRange; rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨outRev', bw', hp, hlen, hs⟩ := haux (unaryMaxW a b).length 0 [] false rfl (by simp [bitsToNat])
    change trimBin (fstWord (forRangeAux (unaryMaxW a b).length 0 (pairWord [] [false]) step)).reverse = _
    rw [hp, fstWord_pairWord]; rw [zero_add] at hs
    have hm : max a.length b.length = (unaryMaxW a b).length := (unaryMaxW_length a b).symm
    rw [bitsToNat_take_of_le a (by rw [← hm]; exact le_max_left _ _),
      bitsToNat_take_of_le b (by rw [← hm]; exact le_max_right _ _)] at hs
    have ha_lt : bitsToNat a < 2 ^ (unaryMaxW a b).length :=
      lt_of_lt_of_le (bitsToNat_lt_two_pow a) (Nat.pow_le_pow_right (by omega) (by rw [← hm]; exact le_max_left _ _))
    have hrevLt : bitsToNat outRev'.reverse < 2 ^ (unaryMaxW a b).length := by
      have hrl : outRev'.reverse.length = (unaryMaxW a b).length := by simpa [List.length_reverse] using hlen
      simpa [hrl] using bitsToNat_lt_two_pow outRev'.reverse
    have hbw : bw' = false := by cases bw' <;> [rfl; (exfalso; simp only [↓reduceIte] at hs; omega)]
    rw [hbw] at hs; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hs
    rw [trimBin_eq_natToBin, show bitsToNat outRev'.reverse = bitsToNat a - bitsToNat b by omega]

/-- `binSubW` lies in `CorePolyTimeFn2`. -/
theorem core_binSubW : CorePolyTimeFn2 binSubW := by
  let body : Word → Word → Word → Word := fun z idx st =>
    let b1 := bitB (fstWord z) idx; let b2 := bitB (sndWord z) idx; let bw := sndWord st == [true]
    pairWord (xor b1 (xor b2 bw) :: fstWord st) [(!b1 && (b2 || bw)) || (b2 && bw)]
  have hb1 := core_comp2_bool core_bitB (core_fst_of core_fst) (core_fst_of core_snd)
  have hb2 := core_comp2_bool core_bitB (core_snd_of core_fst) (core_fst_of core_snd)
  have hst := core_snd_of core_snd; have hout := core_fst_of hst
  have hbw := core_eq (core_snd_of hst) (core_const [true])
  have hdiff : CorePolyTimeFn (fun p =>
      [xor (bitB (fstWord (fstWord p)) (fstWord (sndWord p)))
        (xor (bitB (sndWord (fstWord p)) (fstWord (sndWord p)))
          (sndWord (sndWord (sndWord p)) == [true]))]) :=
    (core_iteBool hb1
      (core_iteBool hb2 (core_iteBool hbw (core_const [true]) (core_const [false]))
        (core_iteBool hbw (core_const [false]) (core_const [true])))
      (core_iteBool hb2 (core_iteBool hbw (core_const [false]) (core_const [true]))
        (core_iteBool hbw (core_const [true]) (core_const [false])))).of_eq fun p => by
      cases bitB (fstWord (fstWord p)) (fstWord (sndWord p)) <;>
        cases bitB (sndWord (fstWord p)) (fstWord (sndWord p)) <;>
        cases (sndWord (sndWord (sndWord p)) == [true]) <;> rfl
  have hbw' : CorePolyTimeFn (fun p =>
      [(!bitB (fstWord (fstWord p)) (fstWord (sndWord p)) &&
          (bitB (sndWord (fstWord p)) (fstWord (sndWord p)) ||
            (sndWord (sndWord (sndWord p)) == [true]))) ||
        (bitB (sndWord (fstWord p)) (fstWord (sndWord p)) &&
          (sndWord (sndWord (sndWord p)) == [true]))]) :=
    (core_iteBool hb1 (core_iteBool hb2 hbw (core_const [false]))
      (core_iteBool hb2 (core_const [true]) hbw)).of_eq fun p => by
      cases bitB (fstWord (fstWord p)) (fstWord (sndWord p)) <;>
        cases bitB (sndWord (fstWord p)) (fstWord (sndWord p)) <;>
        cases (sndWord (sndWord (sndWord p)) == [true]) <;> rfl
  have hbody : CorePolyTimeFn (fun p => body (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_iteBool hdiff (core_consBit_of hout true) (core_consBit_of hout false)) hbw').of_eq fun p => by
      dsimp only [body]; cases xor (bitB (fstWord (fstWord p)) (fstWord (sndWord p)))
          (xor (bitB (sndWord (fstWord p)) (fstWord (sndWord p)))
            (sndWord (sndWord (sndWord p)) == [true])) <;> rfl
  have hloop := core_forRange core_unaryMaxW (core_const (pairWord [] [false])) hbody
    (fun _ k st => ∃ (o : Word) (c : Bool), st = pairWord o [c] ∧ o.length = k) 3 1
    (fun _ => ⟨[], false, rfl, rfl⟩)
    (fun z k st ⟨o, c, hstEq, hol⟩ _ => by subst hstEq; exact ⟨_, _, rfl, by simp [body, hol]⟩)
    (fun z k st ⟨o, c, hstEq, hol⟩ hk => by
      subst hstEq
      have hmx : (unaryMaxW (fstWord z) (sndWord z)).length ≤ z.length := by
        rw [unaryMaxW_length]; have := fstWord_length_le z; have := sndWord_length_le z; omega
      rw [pairWord_length, Nat.pow_one]; simp only [List.length_singleton]; omega)
  exact (core_iteBool core_binLtW (core_const [])
    (core_comp core_trimBin (core_comp core_reverse_kst (core_fst_of hloop)))).of_eq fun z => by
    unfold binSubW; cases binLtW (fstWord z) (sndWord z) <;> rfl

/-- Left-shift `b` by `idx.length` (`List.replicate idx.length false ++ b`). -/
def shiftLeftU (idx b : Word) : Word := forRange idx.length b (fun _ acc => false :: acc)

/-- `shiftLeftU idx b = List.replicate idx.length false ++ b`. -/
theorem shiftLeftU_eq (idx b : Word) : shiftLeftU idx b = List.replicate idx.length false ++ b := by
  have haux : ∀ (r k : ℕ) (acc : Word), forRangeAux r k acc (fun _ s => false :: s) =
      List.replicate r false ++ acc := by
    intro r; induction r with
    | zero => intro k acc; simp [forRangeAux]
    | succ r ih =>
        intro k acc; dsimp only [forRangeAux]
        rw [ih (k + 1) (false :: acc), List.replicate_succ']; simp [List.append_assoc]
  exact haux idx.length 0 b

/-- `bitsToNat (shiftLeftU idx b) = 2 ^ idx.length * bitsToNat b`. -/
theorem bitsToNat_shiftLeftU (idx b : Word) :
    bitsToNat (shiftLeftU idx b) = 2 ^ idx.length * bitsToNat b := by
  rw [shiftLeftU_eq, bitsToNat_append, List.length_replicate]
  have h0 : bitsToNat (List.replicate idx.length false) = 0 := by
    induction idx.length with | zero => rfl | succ n ih => simp [List.replicate_succ, bitsToNat, ih]
  rw [h0, zero_add]

/-- `shiftLeftU` lies in `CorePolyTimeFn2`. -/
theorem core_shiftLeftU : CorePolyTimeFn2 shiftLeftU :=
  core_forRange core_fst core_snd (core_consBit_of (core_snd_of core_snd) false)
    (fun z k acc => acc.length ≤ (sndWord z).length + k) 2 1 (fun _ => Nat.le_refl _)
    (fun _ k acc _ _ => by simp only [List.length_cons]; omega)
    (fun z k acc hle hk => by
      have := fstWord_length_le z; have := sndWord_length_le z; rw [Nat.pow_one]; omega)

/-- Canonical binary multiplication `binMulW a b = natToBin (bitsToNat a * bitsToNat b)`. -/
def binMulW (a b : Word) : Word :=
  trimBin <| forRange a.length [] fun idx acc => if bitB a idx then binAddW acc (shiftLeftU idx b) else acc

/-- `binMulW a b = natToBin (bitsToNat a * bitsToNat b)`. -/
theorem binMulW_eq (a b : Word) : binMulW a b = natToBin (bitsToNat a * bitsToNat b) := by
  let step : Word → Word → Word := fun idx acc =>
    if bitB a idx then binAddW acc (shiftLeftU idx b) else acc
  have haux : ∀ (r k : ℕ) (acc : Word), bitsToNat acc = bitsToNat (a.take k) * bitsToNat b →
      bitsToNat (forRangeAux r k acc step) = bitsToNat (a.take (k + r)) * bitsToNat b := by
    intro r; induction r with
    | zero => intro k acc hs; exact hs
    | succ r ih =>
        intro k acc hs; dsimp only [forRangeAux]
        have hnext : bitsToNat (step (List.replicate k true) acc) =
            bitsToNat (a.take (k + 1)) * bitsToNat b := by
          dsimp only [step]; rw [bitB_replicate, bitsToNat_take_succ]
          cases hbk : a.getD k false
          · simp [hs]
          · simp only [↓reduceIte, binAddW_eq, bitsToNat_natToBin, bitsToNat_shiftLeftU,
              List.length_replicate, hs]; ring
        rw [show k + (r + 1) = (k + 1) + r by omega]; exact ih (k + 1) _ hnext
  unfold binMulW forRange
  have h0 := haux a.length 0 [] (by simp [bitsToNat])
  simp only [Nat.zero_add, List.take_length] at h0; rw [trimBin_eq_natToBin, h0]

/-- `binMulW` lies in `CorePolyTimeFn2`. -/
theorem core_binMulW : CorePolyTimeFn2 binMulW := by
  let body : Word → Word → Word → Word := fun z idx acc =>
    if bitB (fstWord z) idx then binAddW acc (shiftLeftU idx (sndWord z)) else acc
  have hbody : CorePolyTimeFn (fun p => body (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_iteBool (core_comp2_bool core_bitB (core_fst_of core_fst) (core_fst_of core_snd))
      (core_comp2 core_binAddW (core_snd_of core_snd)
        (core_comp2 core_shiftLeftU (core_fst_of core_snd) (core_snd_of core_fst)))
      (core_snd_of core_snd)
  have hloop := core_forRange core_fst (core_const []) hbody
    (fun z k acc => acc.length ≤ k + (sndWord z).length + 1 ∧
      bitsToNat acc = bitsToNat ((fstWord z).take k) * bitsToNat (sndWord z))
    2 1 (fun _ => ⟨by simp, by simp [bitsToNat]⟩)
    (fun z k acc ⟨hlen, hval⟩ _ => by
      dsimp only [body]
      have hNextVal : bitsToNat (if bitB (fstWord z) (List.replicate k true)
          then binAddW acc (shiftLeftU (List.replicate k true) (sndWord z)) else acc) =
          bitsToNat ((fstWord z).take (k + 1)) * bitsToNat (sndWord z) := by
        rw [bitB_replicate, bitsToNat_take_succ]; cases hbk : (fstWord z).getD k false
        · simp [hval]
        · simp only [↓reduceIte, binAddW_eq, bitsToNat_natToBin, bitsToNat_shiftLeftU,
            List.length_replicate, hval]; ring
      by_cases hbt : bitB (fstWord z) (List.replicate k true) = true
      · simp only [hbt, ↓reduceIte, binAddW_eq] at hNextVal ⊢; refine ⟨?_, hNextVal⟩
        have ha : bitsToNat ((fstWord z).take (k + 1)) < 2 ^ (k + 1) := lt_of_lt_of_le
          (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
        have hprod : bitsToNat acc + bitsToNat (shiftLeftU (List.replicate k true) (sndWord z)) ≤
            2 ^ (k + 1 + (sndWord z).length) := by
          have hEq : bitsToNat acc + bitsToNat (shiftLeftU (List.replicate k true) (sndWord z)) =
              bitsToNat ((fstWord z).take (k + 1)) * bitsToNat (sndWord z) := by
            simpa [hbt, binAddW_eq, bitsToNat_natToBin] using hNextVal
          rw [hEq, pow_add]; exact Nat.mul_le_mul (le_of_lt ha) (le_of_lt (bitsToNat_lt_two_pow _))
        simpa [Nat.add_assoc, Nat.add_comm] using natToBin_length_le_of_le_two_pow hprod
      · simp only [Bool.eq_false_iff.mpr hbt, Bool.false_eq_true, ↓reduceIte] at hNextVal ⊢
        exact ⟨le_trans hlen (by omega), hNextVal⟩)
    (fun z k acc ⟨hlen, _⟩ hk => by
      have := fstWord_length_le z; have := sndWord_length_le z; rw [Nat.pow_one]; omega)
  exact (core_comp core_trimBin hloop).of_eq fun _ => rfl

/-- Canonical binary quotient `binDivW a d = natToBin (bitsToNat a / bitsToNat d)`. -/
def binDivW (a d : Word) : Word :=
  let dT := trimBin d
  if dT.isEmpty then []
  else trimBin <| fstWord <| forRange a.length (pairWord [] []) fun j st =>
    let b := bitB a.reverse j; let q := fstWord st; let r' := trimBin (b :: sndWord st)
    if binLeW dT r' then pairWord (true :: q) (binSubW r' dT) else pairWord (false :: q) r'

/-- `binDivW a d = natToBin (bitsToNat a / bitsToNat d)`. -/
theorem binDivW_eq (a d : Word) : binDivW a d = natToBin (bitsToNat a / bitsToNat d) := by
  by_cases hd0 : bitsToNat d = 0
  · unfold binDivW; simp [show trimBin d = [] by rw [trimBin_eq_natToBin, hd0, natToBin_zero], hd0]
  · have hdPos : 0 < bitsToNat d := Nat.pos_of_ne_zero hd0
    have hdtNe : (trimBin d).isEmpty = false := by
      cases h : trimBin d with
      | nil => have hnil := congrArg bitsToNat h; rw [trimBin_eq_natToBin, bitsToNat_natToBin] at hnil
               simp [bitsToNat] at hnil; exact absurd hnil hd0
      | cons _ _ => rfl
    have hdtBits : bitsToNat (trimBin d) = bitsToNat d := by rw [trimBin_eq_natToBin, bitsToNat_natToBin]
    let step : Word → Word → Word := fun j st =>
      let b := bitB a.reverse j; let q := fstWord st; let r' := trimBin (b :: sndWord st)
      if binLeW (trimBin d) r' then pairWord (true :: q) (binSubW r' (trimBin d)) else pairWord (false :: q) r'
    have haux : ∀ (t j : ℕ) (q r : Word), j + t = a.length → bitsToNat r < bitsToNat d →
        bitsToNat (a.drop (a.length - j)) = bitsToNat q * bitsToNat d + bitsToNat r →
        ∃ q' r', forRangeAux t j (pairWord q r) step = pairWord q' r' ∧
          bitsToNat r' < bitsToNat d ∧
          bitsToNat (a.drop (a.length - (j + t))) = bitsToNat q' * bitsToNat d + bitsToNat r' := by
      intro t; induction t with
      | zero => intro j q r _ hr hs; exact ⟨q, r, rfl, hr, hs⟩
      | succ t ih =>
          intro j q r hjt hr hs
          have hj_lt : j < a.length := by omega
          have hk_lt : a.length - (j + 1) < a.length := by omega
          have hbit : bitB a.reverse (List.replicate j true) = a.getD (a.length - (j + 1)) false := by
            have hidx : a.reverse[j]'(by rw [List.length_reverse]; exact hj_lt) = a[a.length - (j + 1)]'hk_lt := by
              rw [List.getElem_reverse]; congr 1; omega
            rw [bitB_replicate, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hj_lt),
              List.getElem?_eq_getElem hk_lt, hidx]
          have hdrop : a.drop (a.length - (j + 1)) =
              a.getD (a.length - (j + 1)) false :: a.drop (a.length - j) := by
            have h1 := List.drop_eq_getElem_cons hk_lt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
            rw [show a.length - (j + 1) + 1 = a.length - j by omega] at h1
            exact h1
          have hStepVal : bitsToNat (a.drop (a.length - (j + 1))) =
              (if a.getD (a.length - (j + 1)) false then 1 else 0) +
                2 * (bitsToNat q * bitsToNat d + bitsToNat r) := by rw [hdrop, bitsToNat, hs]
          dsimp only [forRangeAux]
          have hstep : step (List.replicate j true) (pairWord q r) =
              if binLeW (trimBin d) (trimBin (a.getD (a.length - (j + 1)) false :: r)) then
                pairWord (true :: q) (binSubW (trimBin (a.getD (a.length - (j + 1)) false :: r)) (trimBin d))
              else pairWord (false :: q) (trimBin (a.getD (a.length - (j + 1)) false :: r)) := by
            dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord, hbit]
          have hr'Bits : bitsToNat (trimBin (a.getD (a.length - (j + 1)) false :: r)) =
              (if a.getD (a.length - (j + 1)) false then 1 else 0) + 2 * bitsToNat r := by
            rw [trimBin_eq_natToBin, bitsToNat_natToBin, bitsToNat]
          rw [hstep, binLeW_eq_decide, hdtBits, hr'Bits]
          by_cases hle : bitsToNat d ≤ (if a.getD (a.length - (j + 1)) false then 1 else 0) + 2 * bitsToNat r
          · simp only [hle, decide_true, ↓reduceIte]
            have hsubLt : bitsToNat (binSubW (trimBin (a.getD (a.length - (j + 1)) false :: r)) (trimBin d)) <
                bitsToNat d := by
              rw [binSubW_eq, bitsToNat_natToBin, hdtBits, hr'Bits]
              cases a.getD (a.length - (j + 1)) false <;> simp at hle ⊢ <;> omega
            have hsubEq : bitsToNat (a.drop (a.length - (j + 1))) =
                bitsToNat (true :: q) * bitsToNat d +
                  bitsToNat (binSubW (trimBin (a.getD (a.length - (j + 1)) false :: r)) (trimBin d)) := by
              rw [binSubW_eq, bitsToNat_natToBin, hdtBits, hr'Bits, bitsToNat, hStepVal]
              simp only [↓reduceIte]
              have h1m : (1 + 2 * bitsToNat q) * bitsToNat d =
                  bitsToNat d + 2 * (bitsToNat q * bitsToNat d) := by ring
              omega
            obtain ⟨q', r', hp', hr', hs'⟩ := ih (j + 1) _ _ (by omega) hsubLt hsubEq
            rw [show j + (t + 1) = (j + 1) + t by omega]; exact ⟨q', r', hp', hr', hs'⟩
          · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hEq' : bitsToNat (a.drop (a.length - (j + 1))) =
                bitsToNat (false :: q) * bitsToNat d +
                  bitsToNat (trimBin (a.getD (a.length - (j + 1)) false :: r)) := by
              rw [hr'Bits, bitsToNat, hStepVal]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
            obtain ⟨q', r', hp', hr', hs'⟩ := ih (j + 1) _ _ (by omega) (by rw [hr'Bits]; omega) hEq'
            rw [show j + (t + 1) = (j + 1) + t by omega]; exact ⟨q', r', hp', hr', hs'⟩
    unfold binDivW forRange; dsimp only; rw [hdtNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨q', r', hp, hrLt, hEq⟩ := haux a.length 0 [] [] (Nat.zero_add _) hdPos (by simp [bitsToNat])
    change trimBin (fstWord (forRangeAux a.length 0 (pairWord [] []) step)) = _
    rw [hp, fstWord_pairWord]; rw [zero_add, Nat.sub_self, List.drop_zero] at hEq
    have hdiv : bitsToNat q' = bitsToNat a / bitsToNat d := by
      rw [hEq, Nat.mul_comm, Nat.mul_add_div hdPos, Nat.div_eq_of_lt hrLt, add_zero]
    rw [trimBin_eq_natToBin, hdiv]

/-- `binDivW` lies in `CorePolyTimeFn2`. -/
theorem core_binDivW : CorePolyTimeFn2 binDivW := by
  let body : Word → Word → Word → Word := fun z j st =>
    let dT := trimBin (sndWord z); let b := bitB (fstWord z).reverse j
    let q := fstWord st; let r' := trimBin (b :: sndWord st)
    if dT.isEmpty then pairWord (false :: q) []
    else if binLeW dT r' then pairWord (true :: q) (binSubW r' dT) else pairWord (false :: q) r'
  have hdT := core_comp core_trimBin core_snd
  have hdTP := core_comp core_trimBin (core_snd_of core_fst)
  have hb : CorePolyTimeFn (fun p => [bitB (fstWord (fstWord p)).reverse (fstWord (sndWord p))]) :=
    core_comp2_bool core_bitB (core_comp core_reverse_kst (core_fst_of core_fst)) (core_fst_of core_snd)
  have hst := core_snd_of core_snd; have hq := core_fst_of hst; have hr := core_snd_of hst
  have hr' : CorePolyTimeFn (fun p =>
      trimBin (bitB (fstWord (fstWord p)).reverse (fstWord (sndWord p)) :: sndWord (sndWord (sndWord p)))) :=
    (core_comp core_trimBin (core_iteBool hb (core_consBit_of hr true) (core_consBit_of hr false))).of_eq
      fun p => by cases bitB (fstWord (fstWord p)).reverse (fstWord (sndWord p)) <;> rfl
  have hbody : CorePolyTimeFn (fun p => body (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hdTP) (core_pair (core_consBit_of hq false) (core_const []))
      (core_iteBool (core_comp2_bool core_binLeW hdTP hr')
        (core_pair (core_consBit_of hq true) (core_comp2 core_binSubW hr' hdTP))
        (core_pair (core_consBit_of hq false) hr'))).of_eq fun _ => rfl
  have hloop := core_forRange core_fst (core_const (pairWord [] [])) hbody
    (fun z j st => ∃ q r : Word, st = pairWord q r ∧ q.length = j ∧
      r = natToBin (bitsToNat r) ∧ bitsToNat r < max 1 (bitsToNat (sndWord z)))
    5 1 (fun _ => ⟨[], [], rfl, rfl, by simp [bitsToNat], by simp [bitsToNat]⟩)
    (fun z j st ⟨q, r, hstEq, hql, _, hrLt⟩ _ => by
      subst hstEq; dsimp only [body]; simp only [fstWord_pairWord, sndWord_pairWord]
      by_cases hdEmpty : (trimBin (sndWord z)).isEmpty = true
      · simp only [hdEmpty, ↓reduceIte]
        exact ⟨false :: q, [], rfl, by simp [hql], by simp [bitsToNat], by simp [bitsToNat]⟩
      · have hdNe := Bool.eq_false_iff.mpr hdEmpty
        have hdPos : 0 < bitsToNat (sndWord z) := Nat.pos_of_ne_zero fun h0 => by
          rw [trimBin_eq_natToBin, h0, natToBin_zero] at hdNe; cases hdNe
        have hmx : max 1 (bitsToNat (sndWord z)) = bitsToNat (sndWord z) := Nat.max_eq_right hdPos
        have hr'Val : bitsToNat (trimBin (bitB (fstWord z).reverse (List.replicate j true) :: r)) =
            (if bitB (fstWord z).reverse (List.replicate j true) then 1 else 0) + 2 * bitsToNat r := by
          rw [trimBin_eq_natToBin, bitsToNat_natToBin, bitsToNat]
        have hdTVal : bitsToNat (trimBin (sndWord z)) = bitsToNat (sndWord z) := by
          rw [trimBin_eq_natToBin, bitsToNat_natToBin]
        simp only [hdNe, Bool.false_eq_true, ↓reduceIte]; split_ifs with hle
        · rw [binLeW_eq_decide, decide_eq_true_eq, hdTVal, hr'Val] at hle
          refine ⟨true :: q, _, rfl, by simp [hql], by rw [binSubW_eq, bitsToNat_natToBin], ?_⟩
          rw [binSubW_eq, bitsToNat_natToBin, hdTVal, hr'Val, hmx]
          cases bitB (fstWord z).reverse (List.replicate j true) <;> simp at hle ⊢ <;> omega
        · rw [binLeW_eq_decide, decide_eq_true_eq, not_le, hdTVal, hr'Val] at hle
          refine ⟨false :: q, _, rfl, by simp [hql], by rw [trimBin_eq_natToBin, bitsToNat_natToBin], ?_⟩
          rw [hr'Val, hmx]; exact hle)
    (fun z j st ⟨q, r, hstEq, hql, hrCan, hrLt⟩ hj => by
      subst hstEq; have := fstWord_length_le z; have := sndWord_length_le z
      have hrLePow : bitsToNat r ≤ 2 ^ (sndWord z).length := by
        have := bitsToNat_lt_two_pow (sndWord z); omega
      have hrLen : r.length ≤ (sndWord z).length + 1 := by
        conv_lhs => rw [hrCan]
        exact natToBin_length_le_of_le_two_pow hrLePow
      rw [pairWord_length, Nat.pow_one]; omega)
  exact (core_iteBool (core_isNil_of hdT) (core_const []) (core_comp core_trimBin (core_fst_of hloop))).of_eq
    fun z => by
    unfold binDivW; by_cases hde : (trimBin (sndWord z)).isEmpty = true
    · simp [hde]
    · have hdf := Bool.eq_false_iff.mpr hde
      simp only [hdf, Bool.false_eq_true, ↓reduceIte]; congr 1
      have hFun : (fun j st => body z j st) = (fun j st =>
          let dT := trimBin (sndWord z); let b := bitB (fstWord z).reverse j
          let q := fstWord st; let r' := trimBin (b :: sndWord st)
          if binLeW dT r' then pairWord (true :: q) (binSubW r' dT) else pairWord (false :: q) r') := by
        funext j st; dsimp only [body]; simp [hdf]
      exact congrArg (fun f => fstWord (forRange (fstWord z).length (pairWord [] []) f)) hFun

/-- Unary-to-canonical-binary conversion `natToBin u.length`. -/
def unaryToBin (u : Word) : Word := forRange u.length [] fun _ acc => binAddW acc [true]

/-- `unaryToBin u = natToBin u.length`. -/
theorem unaryToBin_eq (u : Word) : unaryToBin u = natToBin u.length := by
  have haux : ∀ (r k : ℕ) (acc : Word), acc = natToBin k →
      forRangeAux r k acc (fun _ a => binAddW a [true]) = natToBin (k + r) := by
    intro r; induction r with
    | zero => intro k acc h; simpa [forRangeAux] using h
    | succ r ih =>
        intro k acc h; subst h; dsimp only [forRangeAux]
        rw [binAddW_eq, bitsToNat_natToBin, show bitsToNat [true] = 1 by decide,
          show k + (r + 1) = (k + 1) + r by omega]
        exact ih (k + 1) _ rfl
  simpa [unaryToBin, forRange] using haux u.length 0 [] natToBin_zero.symm

/-- `unaryToBin` lies in `CorePolyTimeFn`. -/
theorem core_unaryToBin : CorePolyTimeFn unaryToBin :=
  core_forRange core_id (core_const []) (core_comp2 core_binAddW (core_snd_of core_snd) (core_const [true]))
    (fun _ k acc => acc.length ≤ k + 1) 2 1 (fun _ => by simp)
    (fun _ k acc hle _ => by
      simp only [binAddW_eq]
      have h1 := lt_of_lt_of_le (bitsToNat_lt_two_pow acc) (Nat.pow_le_pow_right (by omega) hle)
      have : bitsToNat [true] = 1 := by decide
      exact natToBin_length_le_of_le_two_pow (by omega))
    (fun u k acc hle hk => by rw [Nat.pow_one]; omega)

/-- Fixed-2-bit word encoding of `LeafSign`. -/
def encSign : LeafSign → Word
  | .accept => [true, true] | .reject => [true, false] | .neutral => [false, false]

/-- Decode `encSign` back to `LeafSign`. -/
def decSign : Word → LeafSign
  | [true, true] => .accept | [true, false] => .reject | _ => .neutral

/-- `decSign (encSign s) = s`. -/
@[simp] theorem decSign_encSign (s : LeafSign) : decSign (encSign s) = s := by cases s <;> rfl

/-- `(encSign s).length = 2`. -/
@[simp] theorem encSign_length (s : LeafSign) : (encSign s).length = 2 := by cases s <;> rfl

/-- Word-level `LeafSign.mul`. -/
def signMulW (a b : Word) : Word := encSign ((decSign a).mul (decSign b))

/-- `signMulW (encSign a) (encSign b) = encSign (a.mul b)`. -/
@[simp] theorem signMulW_encSign (a b : LeafSign) :
    signMulW (encSign a) (encSign b) = encSign (a.mul b) := by cases a <;> cases b <;> rfl

/-- Word-level `LeafSign.neg`. -/
def signNegW (a : Word) : Word :=
  if a == [true, true] then [true, false] else if a == [true, false] then [true, true] else [false, false]

/-- `signNegW (encSign s) = encSign s.neg`. -/
@[simp] theorem signNegW_encSign (s : LeafSign) : signNegW (encSign s) = encSign s.neg := by cases s <;> rfl

/-- `signNegW` lies in `CorePolyTimeFn`. -/
theorem core_signNegW : CorePolyTimeFn signNegW :=
  core_iteBool (core_eq core_id (core_const [true, true])) (core_const [true, false])
    (core_iteBool (core_eq core_id (core_const [true, false])) (core_const [true, true])
      (core_const [false, false]))

/-- `signMulW` lies in `CorePolyTimeFn2`. -/
theorem core_signMulW : CorePolyTimeFn2 signMulW :=
  (core_iteBool (core_eq core_fst (core_const [true, true]))
    (core_iteBool (core_eq core_snd (core_const [true, true])) (core_const [true, true])
      (core_iteBool (core_eq core_snd (core_const [true, false])) (core_const [true, false])
        (core_const [false, false])))
    (core_iteBool (core_eq core_fst (core_const [true, false]))
      (core_iteBool (core_eq core_snd (core_const [true, true])) (core_const [true, false])
        (core_iteBool (core_eq core_snd (core_const [true, false])) (core_const [true, true])
          (core_const [false, false])))
      (core_const [false, false]))).of_eq fun z => by
    have hdec : ∀ w : Word, decSign w =
        if w == [true, true] then .accept else if w == [true, false] then .reject else .neutral := by
      intro w
      cases w with
      | nil => rfl
      | cons b0 w1 =>
          cases w1 with
          | nil => cases b0 <;> rfl
          | cons b1 w2 =>
              cases w2 with
              | nil => cases b0 <;> cases b1 <;> rfl
              | cons b2 _ => cases b0 <;> cases b1 <;> cases b2 <;> rfl
    unfold signMulW; rw [hdec (fstWord z), hdec (sndWord z)]; split_ifs <;> rfl

/-- Random-access node evaluator on an adaptive `OracleQueryTree k`:
given oracle-answer prefix `pfx : Word`:
- at a `.leaf s`, returns `true :: encSign s` (ignoring any remaining prefix bits);
- at `.branch q onFalse onTrue` with `pfx = []`, returns `false :: q`;
- at `.branch _ onFalse onTrue` with `pfx = b :: bs`, recurses on `(if b then onTrue else onFalse)`. -/
def nodeAtTree : {k : ℕ} → OracleQueryTree k → Word → Word
  | _, .leaf s, _ => true :: encSign s
  | _, .branch q _ _, [] => false :: q
  | _, .branch _ onFalse onTrue, b :: bs => nodeAtTree (if b then onTrue else onFalse) bs

/-- Stepping from `pfx` along one branch answer `b` preserves `nodeAtTree` under suffix `bs`. -/
theorem nodeAtTree_append {k : ℕ} (t : OracleQueryTree k) (pfx suf : Word) :
    nodeAtTree t (pfx ++ suf) =
      match t with
      | .leaf s => true :: encSign s
      | .branch q onFalse onTrue =>
          match pfx with
          | [] => nodeAtTree (.branch q onFalse onTrue) suf
          | b :: bs => nodeAtTree (if b then onTrue else onFalse) (bs ++ suf) := by
  cases t with
  | leaf s => simp [nodeAtTree]
  | branch q onFalse onTrue => cases pfx <;> simp [nodeAtTree]

end CoreArithmeticPrimitives


end PNP.ClockedKST92GapPBasisBase
