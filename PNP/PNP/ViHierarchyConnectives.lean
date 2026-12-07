/-
Copyright (c) 2026 P=NP Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: P=NP Formalization Team
-/
import PNP.ViHierarchyCheckers

/-!
# Structural, Propositional, and Cut Witness Combinators for `V^{lvl+1}`

This module extends `PNP.ViHierarchyCheckers` with:
1. Packed slot slice combinators (`dropSlots`, `packAppend`, `insertAtSlot`, `removeAtSlot`,
   `swapAdjSlots`) and `ViExtractor`.
2. Invariance theorems for `checkWitD`, `AllWitCheck`, and `ExistsWitCheck` under variable
   substitution, renaming, and fresh variable updates (`CheckWitDInvariance`).
3. Structural, comprehension, propositional, and cut witness-extraction combinators for
   `ViProof (lvl + 1)`.
-/

namespace PNP.SecondOrderPHHierarchy

open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

section SlotSliceOps

/-- Drop the first `n` packed slots of `w`. -/
def dropSlots : Nat → Word → Word
  | 0, w => w
  | n + 1, w => dropSlots n (sndWord w)

/-- Prepend the first `n` packed slots of `a` before `b`. -/
def packAppend : Nat → Word → Word → Word
  | 0, _, b => b
  | n + 1, a, b => pairWord (fstWord a) (packAppend n (sndWord a) b)

/-- `dropSlots n` is polynomial-time computable (`CorePolyTimeFn`). -/
theorem core_dropSlots : ∀ n : Nat, CorePolyTimeFn (dropSlots n)
  | 0 => core_id.of_eq fun _ => rfl
  | n + 1 => (core_comp (core_dropSlots n) core_snd).of_eq fun _ => rfl

/-- `dropSlots n` lifts cleanly across `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_dropSlots {lvl : Nat} (n : Nat) {f : Word → Word}
    (hf : InBM_FP_SigmaP lvl f) :
    InBM_FP_SigmaP lvl (fun x => dropSlots n (f x)) :=
  (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_dropSlots n)) hf).of_eq fun _ => rfl

/-- `packAppend n` is polynomial-time computable (`CorePolyTimeFn`). -/
theorem core_packAppend : ∀ (n : Nat) {fa fb : Word → Word},
    CorePolyTimeFn fa → CorePolyTimeFn fb →
    CorePolyTimeFn (fun x => packAppend n (fa x) (fb x))
  | 0, _, _, _, hfb => hfb.of_eq fun _ => rfl
  | n + 1, _, _, hfa, hfb =>
      (core_pair (core_fst_of hfa) (core_packAppend n (core_snd_of hfa) hfb)).of_eq fun _ => rfl

/-- `packAppend n` lifts cleanly across `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_packAppend {lvl : Nat} : ∀ (n : Nat) {fa fb : Word → Word},
    InBM_FP_SigmaP lvl fa → InBM_FP_SigmaP lvl fb →
    InBM_FP_SigmaP lvl (fun x => packAppend n (fa x) (fb x))
  | 0, _, _, _, hfb => hfb.of_eq fun _ => rfl
  | n + 1, _, _, hfa, hfb =>
      (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_fst hfa)
        (inBM_FP_SigmaP_packAppend n (inBM_FP_SigmaP_snd hfa) hfb)).of_eq fun _ => rfl

/-- `getSlot k (dropSlots n w) = getSlot (n + k) w`. -/
@[simp] theorem getSlot_dropSlots : ∀ (n k : Nat) (w : Word),
    getSlot k (dropSlots n w) = getSlot (n + k) w
  | 0, _, _ => by simp [dropSlots]
  | n + 1, k, w => by
      dsimp only [dropSlots]
      rw [getSlot_dropSlots n k (sndWord w), show (n + 1) + k = (n + k) + 1 by omega,
        getSlot_succ_sndWord]

/-- `dropSlots n (packAppend n a b) = b`. -/
@[simp] theorem dropSlots_packAppend : ∀ (n : Nat) (a b : Word),
    dropSlots n (packAppend n a b) = b
  | 0, _, _ => rfl
  | n + 1, a, b => by
      dsimp only [dropSlots, packAppend]
      rw [sndWord_pairWord, dropSlots_packAppend n (sndWord a) b]

/-- For `k < n`, `getSlot k (packAppend n a b) = getSlot k a`. -/
theorem getSlot_packAppend_lt : ∀ (n k : Nat) (a b : Word), k < n →
    getSlot k (packAppend n a b) = getSlot k a
  | 0, _, _, _, hk => by omega
  | _ + 1, 0, a, _, _ => by simp [packAppend]; rfl
  | n + 1, k + 1, a, b, hk => by
      dsimp only [packAppend]
      rw [getSlot_succ_pairWord, getSlot_succ_sndWord,
        getSlot_packAppend_lt n k (sndWord a) b (by omega)]

/-- `allWitCheckFrom` splits cleanly across list append via `dropSlots`. -/
theorem allWitCheckFrom_append (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (k : Nat) (xs ys : List (Bool × SOFormula)) (w : Word),
      allWitCheckFrom lvl ρ σ k (xs ++ ys) w =
        (allWitCheckFrom lvl ρ σ k xs w &&
         allWitCheckFrom lvl ρ σ (k + xs.length) ys w)
  | _, [], ys, _ => by simp [allWitCheckFrom]
  | k, (pol, φ) :: rest, ys, w => by
      simp only [List.cons_append, allWitCheckFrom, List.length_cons,
        allWitCheckFrom_append lvl ρ σ (k + 1) rest ys w, Bool.and_assoc,
        show (k + 1) + rest.length = k + (rest.length + 1) by omega]

/-- `existsWitCheckFrom` splits cleanly across list append via `dropSlots`. -/
theorem existsWitCheckFrom_append (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (k : Nat) (xs ys : List (Bool × SOFormula)) (w : Word),
      existsWitCheckFrom lvl ρ σ k (xs ++ ys) w =
        (existsWitCheckFrom lvl ρ σ k xs w ||
         existsWitCheckFrom lvl ρ σ (k + xs.length) ys w)
  | _, [], ys, _ => by simp [existsWitCheckFrom]
  | k, (pol, φ) :: rest, ys, w => by
      simp only [List.cons_append, existsWitCheckFrom, List.length_cons,
        existsWitCheckFrom_append lvl ρ σ (k + 1) rest ys w, Bool.or_assoc,
        show (k + 1) + rest.length = k + (rest.length + 1) by omega]

/-- `AllWitCheck` splits across list append via `dropSlots xs.length`. -/
theorem allWitCheck_append (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (w : Word) :
    AllWitCheck lvl ρ σ (xs ++ ys) w =
      (AllWitCheck lvl ρ σ xs w && AllWitCheck lvl ρ σ ys (dropSlots xs.length w)) := by
  dsimp only [AllWitCheck]
  rw [allWitCheckFrom_append, Nat.zero_add]
  congr 1
  induction xs.length generalizing w with
  | zero => rfl
  | succ n ih =>
      dsimp only [dropSlots]
      rw [← ih (sndWord w), ← allWitCheckFrom_shift]

/-- `ExistsWitCheck` splits across list append via `dropSlots xs.length`. -/
theorem existsWitCheck_append (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (w : Word) :
    ExistsWitCheck lvl ρ σ (xs ++ ys) w =
      (ExistsWitCheck lvl ρ σ xs w || ExistsWitCheck lvl ρ σ ys (dropSlots xs.length w)) := by
  dsimp only [ExistsWitCheck]
  rw [existsWitCheckFrom_append, Nat.zero_add]
  congr 1
  induction xs.length generalizing w with
  | zero => rfl
  | succ n ih =>
      dsimp only [dropSlots]
      rw [← ih (sndWord w), ← existsWitCheckFrom_shift]

/-- Prefix slots in `packAppend xs.length a b` evaluate solely from `a`. -/
theorem allWitCheck_packAppend_prefix (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (xs : List (Bool × SOFormula)) (a b : Word),
      AllWitCheck lvl ρ σ xs (packAppend xs.length a b) = AllWitCheck lvl ρ σ xs a
  | [], _, _ => rfl
  | (pol, φ) :: rest, a, b => by
      dsimp only [AllWitCheck, allWitCheckFrom, List.length_cons, packAppend]
      rw [allWitCheckFrom_shift, allWitCheckFrom_shift, getSlot_zero_pairWord, sndWord_pairWord]
      have h0 : getSlot 0 a = fstWord a := rfl
      rw [h0]
      exact congrArg (checkWitD lvl pol ρ σ φ (fstWord a) && ·)
        (allWitCheck_packAppend_prefix lvl ρ σ rest (sndWord a) b)

/-- Prefix slots in `packAppend xs.length a b` evaluate `ExistsWitCheck` solely from `a`. -/
theorem existsWitCheck_packAppend_prefix (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (xs : List (Bool × SOFormula)) (a b : Word),
      ExistsWitCheck lvl ρ σ xs (packAppend xs.length a b) = ExistsWitCheck lvl ρ σ xs a
  | [], _, _ => rfl
  | (pol, φ) :: rest, a, b => by
      dsimp only [ExistsWitCheck, existsWitCheckFrom, List.length_cons, packAppend]
      rw [existsWitCheckFrom_shift, existsWitCheckFrom_shift, getSlot_zero_pairWord, sndWord_pairWord]
      have h0 : getSlot 0 a = fstWord a := rfl
      rw [h0]
      exact congrArg (checkWitD lvl pol ρ σ φ (fstWord a) || ·)
        (existsWitCheck_packAppend_prefix lvl ρ σ rest (sndWord a) b)

/-- Convenient decomposition of `AllWitCheck` on `packAppend xs.length a b` for `xs ++ ys`. -/
@[simp] theorem allWitCheck_packAppend (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (a b : Word) :
    AllWitCheck lvl ρ σ (xs ++ ys) (packAppend xs.length a b) =
      (AllWitCheck lvl ρ σ xs a && AllWitCheck lvl ρ σ ys b) := by
  rw [allWitCheck_append, allWitCheck_packAppend_prefix, dropSlots_packAppend]

/-- Convenient decomposition of `ExistsWitCheck` on `packAppend xs.length a b` for `xs ++ ys`. -/
@[simp] theorem existsWitCheck_packAppend (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (a b : Word) :
    ExistsWitCheck lvl ρ σ (xs ++ ys) (packAppend xs.length a b) =
      (ExistsWitCheck lvl ρ σ xs a || ExistsWitCheck lvl ρ σ ys b) := by
  rw [existsWitCheck_append, existsWitCheck_packAppend_prefix, dropSlots_packAppend]

/-- `AllWitCheck` holds vacuously for `inLeftSlotLvl` / `inRightSlotLvl` when `IsSigmaOrPiB lvl φ = true`. -/
theorem filterMap_inLeft_of_low {lvl : Nat} {φ : SOFormula} (h : IsSigmaOrPiB lvl φ = true) :
    inLeftSlotLvl lvl φ = none := by
  simp [inLeftSlotLvl, isStrictSigma, h]

/-- `inRightSlotLvl` returns `none` when `IsSigmaOrPiB lvl φ = true`. -/
theorem filterMap_inRight_of_low {lvl : Nat} {φ : SOFormula} (h : IsSigmaOrPiB lvl φ = true) :
    inRightSlotLvl lvl φ = none := by
  simp [inRightSlotLvl, isStrictPi, h]

/-- Insert `e` at slot position `k` inside packed slot vector `w`. -/
def insertAtSlot (k : Nat) (e w : Word) : Word :=
  packAppend k w (pairWord e (dropSlots k w))

/-- Remove slot `k` from packed slot vector `w`. -/
def removeAtSlot (k : Nat) (w : Word) : Word :=
  packAppend k w (dropSlots (k + 1) w)

/-- `insertAtSlot k` lifts across `CorePolyTimeFn`. -/
theorem core_insertAtSlot (k : Nat) {fe fw : Word → Word}
    (hfe : CorePolyTimeFn fe) (hfw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => insertAtSlot k (fe x) (fw x)) :=
  (core_packAppend k hfw (core_pair hfe (core_comp (core_dropSlots k) hfw))).of_eq fun _ => rfl

/-- `insertAtSlot k` lifts across `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_insertAtSlot {lvl : Nat} (k : Nat) {fe fw : Word → Word}
    (hfe : InBM_FP_SigmaP lvl fe) (hfw : InBM_FP_SigmaP lvl fw) :
    InBM_FP_SigmaP lvl (fun x => insertAtSlot k (fe x) (fw x)) :=
  (inBM_FP_SigmaP_packAppend k hfw
    (inBM_FP_SigmaP_pair hfe (inBM_FP_SigmaP_dropSlots k hfw))).of_eq fun _ => rfl

/-- `removeAtSlot k` lifts across `CorePolyTimeFn`. -/
theorem core_removeAtSlot (k : Nat) {fw : Word → Word} (hfw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => removeAtSlot k (fw x)) :=
  (core_packAppend k hfw (core_comp (core_dropSlots (k + 1)) hfw)).of_eq fun _ => rfl

/-- `removeAtSlot k` lifts across `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_removeAtSlot {lvl : Nat} (k : Nat) {fw : Word → Word}
    (hfw : InBM_FP_SigmaP lvl fw) :
    InBM_FP_SigmaP lvl (fun x => removeAtSlot k (fw x)) :=
  (inBM_FP_SigmaP_packAppend k hfw (inBM_FP_SigmaP_dropSlots (k + 1) hfw)).of_eq fun _ => rfl

/-- Evaluating `AllWitCheck` after inserting `e` at index `xs.length`. -/
@[simp] theorem allWitCheck_insertAtSlot (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (s : Bool × SOFormula) (e w : Word) :
    AllWitCheck lvl ρ σ (xs ++ s :: ys) (insertAtSlot xs.length e w) =
      (checkWitD lvl s.1 ρ σ s.2 e && AllWitCheck lvl ρ σ (xs ++ ys) w) := by
  dsimp only [insertAtSlot]
  rw [allWitCheck_packAppend, allWitCheck_append]
  have hs : AllWitCheck lvl ρ σ (s :: ys) (pairWord e (dropSlots xs.length w)) =
      (checkWitD lvl s.1 ρ σ s.2 e && AllWitCheck lvl ρ σ ys (dropSlots xs.length w)) := by
    dsimp only [AllWitCheck, allWitCheckFrom]
    rw [getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord]
  rw [hs]
  ac_rfl

/-- Evaluating `ExistsWitCheck` after inserting `e` at index `xs.length`. -/
@[simp] theorem existsWitCheck_insertAtSlot (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (s : Bool × SOFormula) (e w : Word) :
    ExistsWitCheck lvl ρ σ (xs ++ s :: ys) (insertAtSlot xs.length e w) =
      (checkWitD lvl s.1 ρ σ s.2 e || ExistsWitCheck lvl ρ σ (xs ++ ys) w) := by
  dsimp only [insertAtSlot]
  rw [existsWitCheck_packAppend, existsWitCheck_append]
  have hs : ExistsWitCheck lvl ρ σ (s :: ys) (pairWord e (dropSlots xs.length w)) =
      (checkWitD lvl s.1 ρ σ s.2 e || ExistsWitCheck lvl ρ σ ys (dropSlots xs.length w)) := by
    dsimp only [ExistsWitCheck, existsWitCheckFrom]
    rw [getSlot_zero_pairWord, existsWitCheckFrom_shift, sndWord_pairWord]
  rw [hs]
  ac_rfl

/-- Helper: `dropSlots (n + 1) w = sndWord (dropSlots n w)`. -/
@[simp] theorem dropSlots_succ_eq_snd (n : Nat) (w : Word) :
    dropSlots (n + 1) w = sndWord (dropSlots n w) := by
  induction n generalizing w with
  | zero => rfl
  | succ m ih => exact ih (sndWord w)

/-- Evaluating `ExistsWitCheck` on `xs ++ s :: ys` decomposes into slot `xs.length` or `removeAtSlot`. -/
theorem existsWitCheck_splitAt (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (s : Bool × SOFormula) (w : Word) :
    ExistsWitCheck lvl ρ σ (xs ++ s :: ys) w =
      (checkWitD lvl s.1 ρ σ s.2 (getSlot xs.length w) ||
       ExistsWitCheck lvl ρ σ (xs ++ ys) (removeAtSlot xs.length w)) := by
  dsimp only [removeAtSlot]
  rw [existsWitCheck_append, existsWitCheck_packAppend]
  have h1 : ExistsWitCheck lvl ρ σ (s :: ys) (dropSlots xs.length w) =
      (checkWitD lvl s.1 ρ σ s.2 (getSlot xs.length w) ||
       ExistsWitCheck lvl ρ σ ys (dropSlots (xs.length + 1) w)) := by
    dsimp only [ExistsWitCheck, existsWitCheckFrom]
    rw [getSlot_dropSlots, Nat.add_zero, existsWitCheckFrom_shift, dropSlots_succ_eq_snd]
  rw [h1]
  ac_rfl

/-- Bundled `FP^{Σ^p_{lvl}}` witness-and-counterexample extractor for `ViProof (lvl + 1) L Γ Δ`. -/
structure ViExtractor (lvl : Nat) (L : List (Nat × NumTerm)) (Γ Δ : List SOFormula) where
  -- Polynomial-time oracle function mapping `(u, rawIn)` to packed output slots `rawOut`.
  fn : Word → Word
  -- Membership of `fn` in `InBM_FP_SigmaP lvl`.
  poly : InBM_FP_SigmaP lvl fn
  -- Soundness: valid environment `u` and input witnesses yield a valid output slot witness.
  sound : ∀ (u rawIn : Word),
    (∀ p ∈ L, (strEnvOf u p.1).length = p.2.eval (numEnvOf u) (strEnvOf u)) →
    AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true →
    ExistsWitCheck lvl (numEnvOf u) (strEnvOf u) (outSlotsD lvl Γ Δ) (fn (pairWord u rawIn)) = true

end SlotSliceOps

section CheckWitDInvariance

/-- `checkWitDVec` is invariant under `FormulaRel`. -/
theorem checkWitDVec_formulaRel {lvl : Nat} {pol : Bool} {φ₁ φ₂ : SOFormula} {x₁ x₂ : Nat}
    (ih : ∀ {ρ₁' ρ₂' σ₁' σ₂' w'}, FormulaRel ρ₁' ρ₂' σ₁' σ₂' φ₁ φ₂ →
      checkWitD lvl pol ρ₁' σ₁' φ₁ w' = checkWitD lvl pol ρ₂' σ₂' φ₂ w') :
    ∀ (idx rem : Nat) {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word} (w : Word),
      (∀ m, idx ≤ m → m < idx + rem →
        FormulaRel (updateEnv ρ₁ x₁ m) (updateEnv ρ₂ x₂ m) σ₁ σ₂ φ₁ φ₂) →
      checkWitDVec x₁ (checkWitD lvl pol · · φ₁) ρ₁ σ₁ idx rem w =
        checkWitDVec x₂ (checkWitD lvl pol · · φ₂) ρ₂ σ₂ idx rem w
  | _, 0, _, _, _, _, _, _ => by simp [checkWitDVec]
  | idx, rem + 1, ρ₁, ρ₂, σ₁, σ₂, w, hrel => by
      dsimp only [checkWitDVec]
      have hhd := ih (w' := fstWord w) (hrel idx (Nat.le_refl _) (by omega))
      have htl := checkWitDVec_formulaRel ih (idx + 1) rem (sndWord w) fun m h1 h2 =>
        hrel m (Nat.le_of_succ_le h1) (by omega)
      rw [hhd, htl]

/-- `FormulaRel`-equivalent formulas accept the exact same canonical witnesses under `checkWitD`. -/
theorem checkWitD_formulaRel {lvl : Nat} :
    ∀ {φ₁ φ₂ : SOFormula} {pol : Bool} {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word} {w : Word},
      FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ →
      checkWitD lvl pol ρ₁ σ₁ φ₁ w = checkWitD lvl pol ρ₂ σ₂ φ₂ w
  | φ₁, φ₂, pol, ρ₁, ρ₂, σ₁, σ₂, w, hrel => by
      rw [checkWitD.eq_def, checkWitD.eq_def]
      have hrL := formulaRel_isRank (lvl + 1) hrel
      have hisd : IsDeltaB (lvl + 1) φ₁ = IsDeltaB (lvl + 1) φ₂ := by
        simp only [IsDeltaB, hrL.1, hrL.2]
      rw [hisd]
      by_cases hlow : IsDeltaB (lvl + 1) φ₂ = true
      · simp only [hlow, ↓reduceIte, formulaRel_evalSOBool hrel]
      · have hlowf : IsDeltaB (lvl + 1) φ₂ = false := Bool.eq_false_iff.mpr hlow
        simp only [hlowf, Bool.false_eq_true, ↓reduceIte]
        cases φ₁ with
        | s0 _ => cases φ₂ with | s0 _ => rfl | _ => exact absurd hrel id
        | neg a₁ =>
            cases φ₂ with
            | neg a₂ => exact checkWitD_formulaRel hrel
            | _ => exact absurd hrel id
        | and a₁ b₁ =>
            cases φ₂ with
            | and a₂ b₂ =>
                have haT := checkWitD_formulaRel (lvl := lvl) (pol := true) (w := fstWord w) hrel.1
                have hbT := checkWitD_formulaRel (lvl := lvl) (pol := true) (w := sndWord w) hrel.2
                have haF := checkWitD_formulaRel (lvl := lvl) (pol := false) (w := sndWord w) hrel.1
                have hbF := checkWitD_formulaRel (lvl := lvl) (pol := false) (w := sndWord w) hrel.2
                cases pol <;> simp only [haT, hbT, haF, hbF]
            | _ => exact absurd hrel id
        | or a₁ b₁ =>
            cases φ₂ with
            | or a₂ b₂ =>
                have haT := checkWitD_formulaRel (lvl := lvl) (pol := true) (w := sndWord w) hrel.1
                have hbT := checkWitD_formulaRel (lvl := lvl) (pol := true) (w := sndWord w) hrel.2
                have haF := checkWitD_formulaRel (lvl := lvl) (pol := false) (w := fstWord w) hrel.1
                have hbF := checkWitD_formulaRel (lvl := lvl) (pol := false) (w := sndWord w) hrel.2
                cases pol <;> simp only [haT, hbT, haF, hbF]
            | _ => exact absurd hrel id
        | imp a₁ b₁ =>
            cases φ₂ with
            | imp a₂ b₂ =>
                have haF := checkWitD_formulaRel (lvl := lvl) (pol := false) (w := sndWord w) hrel.1
                have hbT := checkWitD_formulaRel (lvl := lvl) (pol := true) (w := sndWord w) hrel.2
                have haT := checkWitD_formulaRel (lvl := lvl) (pol := true) (w := fstWord w) hrel.1
                have hbF := checkWitD_formulaRel (lvl := lvl) (pol := false) (w := sndWord w) hrel.2
                cases pol <;> simp only [haF, hbT, haT, hbF]
            | _ => exact absurd hrel id
        | bAll x₁ b₁ a₁ =>
            cases φ₂ with
            | bAll x₂ b₂ a₂ =>
                rcases hrel with ⟨hb, ha⟩
                cases pol
                · simp only [hb]; congr 1; exact checkWitD_formulaRel (ha _)
                · simp only [hb]
                  exact checkWitDVec_formulaRel (fun h => checkWitD_formulaRel h) 0 _ w fun m _ _ => ha m
            | _ => exact absurd hrel id
        | bEx x₁ b₁ a₁ =>
            cases φ₂ with
            | bEx x₂ b₂ a₂ =>
                rcases hrel with ⟨hb, ha⟩
                cases pol
                · simp only [hb]
                  exact checkWitDVec_formulaRel (fun h => checkWitD_formulaRel h) 0 _ w fun m _ _ => ha m
                · simp only [hb]; congr 1; exact checkWitD_formulaRel (ha _)
            | _ => exact absurd hrel id
        | exStr X₁ t₁ a₁ =>
            cases φ₂ with
            | exStr X₂ t₂ a₂ =>
                rcases hrel with ⟨ht, ha⟩
                cases pol
                · rfl
                · simp only [ht]; congr 1; exact checkWitD_formulaRel (ha _)
            | _ => exact absurd hrel id
        | allStr X₁ t₁ a₁ =>
            cases φ₂ with
            | allStr X₂ t₂ a₂ =>
                rcases hrel with ⟨ht, ha⟩
                cases pol
                · simp only [ht]; congr 1; exact checkWitD_formulaRel (ha _)
                · rfl
            | _ => exact absurd hrel id
termination_by φ₁ => sizeOf φ₁

/-- Witness stability of `checkWitD` under updating an unused numeric variable. -/
theorem checkWitD_updateNum_unused {lvl : Nat} (pol : Bool) (u val : Nat)
    {φ : SOFormula} (hφ : soHasFreeNumVar u φ = false) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    checkWitD lvl pol (updateEnv ρ u val) σ φ w = checkWitD lvl pol ρ σ φ w :=
  checkWitD_formulaRel (formulaRel_updateNum_unused_left u val hφ (formulaRel_refl ρ σ φ))

/-- Witness stability of `checkWitD` under updating a fresh numeric variable above `φ.maxNumVar`. -/
theorem checkWitD_updateNum_fresh {lvl : Nat} (pol : Bool) (z val : Nat)
    {φ : SOFormula} (hφ : φ.maxNumVar < z) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    checkWitD lvl pol (updateEnv ρ z val) σ φ w = checkWitD lvl pol ρ σ φ w :=
  checkWitD_updateNum_unused pol z val
    (soHasFreeNumVar_false_of_hasAnyNumVar_false φ (soHasAnyNumVar_of_gt φ hφ)) ρ σ w

/-- Witness stability of `checkWitD` under updating an unused string variable. -/
theorem checkWitD_updateStr_unused {lvl : Nat} (pol : Bool) (W : Nat) (s : Word)
    {φ : SOFormula} (hφ : φ.hasFreeStrVar W = false) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    checkWitD lvl pol ρ (updateEnv σ W s) φ w = checkWitD lvl pol ρ σ φ w :=
  checkWitD_formulaRel (formulaRel_updateStr_unused_left W s hφ (formulaRel_refl ρ σ φ))

/-- Witness invariance of `checkWitD` under numeric substitution `φ.substNum x s`. -/
theorem checkWitD_substNum {lvl : Nat} (pol : Bool) (x : Nat) (s : NumTerm) (φ : SOFormula)
    (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    checkWitD lvl pol ρ σ (φ.substNum x s) w =
      checkWitD lvl pol (updateEnv ρ x (s.eval ρ σ)) σ φ w :=
  checkWitD_formulaRel (formulaRel_substNum_left x s φ ρ σ)

/-- Witness invariance of `checkWitD` under string variable renaming `φ.renameStr Y Z`. -/
theorem checkWitD_renameStr {lvl : Nat} (pol : Bool) (Y Z : Nat) (φ : SOFormula)
    (hZφ : Z = Y ∨ φ.hasBoundStrVar Z = false) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    checkWitD lvl pol ρ σ (φ.renameStr Y Z) w =
      checkWitD lvl pol ρ (updateEnv σ Y (σ Z)) φ w :=
  checkWitD_formulaRel (formulaRel_renameStr_left Y Z φ ρ σ hZφ)

/-- Witness invariance of `checkWitD` under comprehension substitution `φ.substStr Y F`. -/
theorem checkWitD_substStr {lvl : Nat} (pol : Bool) (Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula)
    (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    checkWitD lvl pol ρ σ (φ.substStr Y F) w =
      checkWitD lvl pol ρ (updateEnv σ Y (F.eval ρ σ)) φ w :=
  checkWitD_formulaRel (formulaRel_substStr_left Y F φ ρ σ)

/-- Positive and negative `checkWitD` witnesses cannot simultaneously succeed on the same formula. -/
theorem checkWitD_contra_false {lvl : Nat} {φ : SOFormula} {ρ : Nat → Nat} {σ : Nat → Word}
    {w₁ w₂ : Word} (ht : checkWitD lvl true ρ σ φ w₁ = true) :
    checkWitD lvl false ρ σ φ w₂ = false := by
  by_contra h
  have hf : checkWitD lvl false ρ σ φ w₂ = true := Bool.eq_true_of_not_eq_false h
  exact checkWitD_sound lvl φ false ρ σ w₂ hf (checkWitD_sound lvl φ true ρ σ w₁ ht)

/-- Negative and positive `checkWitD` witnesses cannot simultaneously succeed on the same formula. -/
theorem checkWitD_contra_true {lvl : Nat} {φ : SOFormula} {ρ : Nat → Nat} {σ : Nat → Word}
    {w₁ w₂ : Word} (hf : checkWitD lvl false ρ σ φ w₁ = true) :
    checkWitD lvl true ρ σ φ w₂ = false := by
  by_contra h
  have ht : checkWitD lvl true ρ σ φ w₂ = true := Bool.eq_true_of_not_eq_false h
  exact checkWitD_sound lvl φ false ρ σ w₁ hf (checkWitD_sound lvl φ true ρ σ w₂ ht)

/-- Stability of `allWitCheckFrom` under fresh numeric variable updates. -/
theorem allWitCheckFrom_updateNum_fresh (lvl z val : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (k : Nat) (slots : List (Bool × SOFormula)) (w : Word),
      (∀ s ∈ slots, s.2.maxNumVar < z) →
      allWitCheckFrom lvl (updateEnv ρ z val) σ k slots w = allWitCheckFrom lvl ρ σ k slots w
  | _, [], _, _ => rfl
  | k, (pol, φ) :: rest, w, h => by
      dsimp only [allWitCheckFrom]
      rw [checkWitD_updateNum_fresh pol z val (h (pol, φ) List.mem_cons_self),
        allWitCheckFrom_updateNum_fresh lvl z val ρ σ (k + 1) rest w fun s hs =>
          h s (List.mem_cons_of_mem _ hs)]

/-- Stability of `AllWitCheck` under fresh numeric variable updates. -/
theorem allWitCheck_updateNum_fresh (lvl z val : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (slots : List (Bool × SOFormula)) (w : Word) (h : ∀ s ∈ slots, s.2.maxNumVar < z) :
    AllWitCheck lvl (updateEnv ρ z val) σ slots w = AllWitCheck lvl ρ σ slots w :=
  allWitCheckFrom_updateNum_fresh lvl z val ρ σ 0 slots w h

/-- Stability of `existsWitCheckFrom` under fresh numeric variable updates. -/
theorem existsWitCheckFrom_updateNum_fresh (lvl z val : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (k : Nat) (slots : List (Bool × SOFormula)) (w : Word),
      (∀ s ∈ slots, s.2.maxNumVar < z) →
      existsWitCheckFrom lvl (updateEnv ρ z val) σ k slots w = existsWitCheckFrom lvl ρ σ k slots w
  | _, [], _, _ => rfl
  | k, (pol, φ) :: rest, w, h => by
      dsimp only [existsWitCheckFrom]
      rw [checkWitD_updateNum_fresh pol z val (h (pol, φ) List.mem_cons_self),
        existsWitCheckFrom_updateNum_fresh lvl z val ρ σ (k + 1) rest w fun s hs =>
          h s (List.mem_cons_of_mem _ hs)]

/-- Stability of `ExistsWitCheck` under fresh numeric variable updates. -/
theorem existsWitCheck_updateNum_fresh (lvl z val : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (slots : List (Bool × SOFormula)) (w : Word) (h : ∀ s ∈ slots, s.2.maxNumVar < z) :
    ExistsWitCheck lvl (updateEnv ρ z val) σ slots w = ExistsWitCheck lvl ρ σ slots w :=
  existsWitCheckFrom_updateNum_fresh lvl z val ρ σ 0 slots w h

/-- Stability of `allWitCheckFrom` under unused string variable updates. -/
theorem allWitCheckFrom_updateStr_unused (lvl W : Nat) (s : Word) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (k : Nat) (slots : List (Bool × SOFormula)) (w : Word),
      (∀ e ∈ slots, e.2.hasFreeStrVar W = false) →
      allWitCheckFrom lvl ρ (updateEnv σ W s) k slots w = allWitCheckFrom lvl ρ σ k slots w
  | _, [], _, _ => rfl
  | k, (pol, φ) :: rest, w, h => by
      dsimp only [allWitCheckFrom]
      rw [checkWitD_updateStr_unused pol W s (h (pol, φ) List.mem_cons_self),
        allWitCheckFrom_updateStr_unused lvl W s ρ σ (k + 1) rest w fun e he =>
          h e (List.mem_cons_of_mem _ he)]

/-- Stability of `AllWitCheck` under unused string variable updates. -/
theorem allWitCheck_updateStr_unused (lvl W : Nat) (s : Word) (ρ : Nat → Nat) (σ : Nat → Word)
    (slots : List (Bool × SOFormula)) (w : Word) (h : ∀ e ∈ slots, e.2.hasFreeStrVar W = false) :
    AllWitCheck lvl ρ (updateEnv σ W s) slots w = AllWitCheck lvl ρ σ slots w :=
  allWitCheckFrom_updateStr_unused lvl W s ρ σ 0 slots w h

/-- Stability of `existsWitCheckFrom` under unused string variable updates. -/
theorem existsWitCheckFrom_updateStr_unused (lvl W : Nat) (s : Word) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (k : Nat) (slots : List (Bool × SOFormula)) (w : Word),
      (∀ e ∈ slots, e.2.hasFreeStrVar W = false) →
      existsWitCheckFrom lvl ρ (updateEnv σ W s) k slots w = existsWitCheckFrom lvl ρ σ k slots w
  | _, [], _, _ => rfl
  | k, (pol, φ) :: rest, w, h => by
      dsimp only [existsWitCheckFrom]
      rw [checkWitD_updateStr_unused pol W s (h (pol, φ) List.mem_cons_self),
        existsWitCheckFrom_updateStr_unused lvl W s ρ σ (k + 1) rest w fun e he =>
          h e (List.mem_cons_of_mem _ he)]

/-- Stability of `ExistsWitCheck` under unused string variable updates. -/
theorem existsWitCheck_updateStr_unused (lvl W : Nat) (s : Word) (ρ : Nat → Nat) (σ : Nat → Word)
    (slots : List (Bool × SOFormula)) (w : Word) (h : ∀ e ∈ slots, e.2.hasFreeStrVar W = false) :
    ExistsWitCheck lvl ρ (updateEnv σ W s) slots w = ExistsWitCheck lvl ρ σ slots w :=
  existsWitCheckFrom_updateStr_unused lvl W s ρ σ 0 slots w h

end CheckWitDInvariance

section ViExtractCombinators

/-- Updating a fresh numeric variable preserves `satSOLenCtx`. -/
theorem satSOLenCtx_updNumEnv {L : List (Nat × NumTerm)} {z : Nat} (v u : Word)
    (hLen : satSOLenCtx (numEnvOf u) (strEnvOf u) L) (hz : ∀ p ∈ L, p.2.maxVar < z) :
    satSOLenCtx (numEnvOf (updNumEnv z v u)) (strEnvOf (updNumEnv z v u)) L := by
  intro p hp
  simp only [numEnvOf_updNumEnv, strEnvOf_updNumEnv]
  rw [SecondOrderPSpaceExpArith.eval_update_fresh z v.length _ _ p.2 (hz p hp)]
  exact hLen p hp

/-- Updating a fresh string variable preserves `satSOLenCtx`. -/
theorem satSOLenCtx_updStrEnv {L : List (Nat × NumTerm)} {Z : Nat} (s u : Word)
    (hLen : satSOLenCtx (numEnvOf u) (strEnvOf u) L)
    (hZ : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false) :
    satSOLenCtx (numEnvOf (updStrEnv Z s u)) (strEnvOf (updStrEnv Z s u)) L := by
  intro p hp
  simp only [numEnvOf_updStrEnv, strEnvOf_updStrEnv]
  have ⟨hne, hhas⟩ := hZ p hp
  rw [updateEnv_ne _ s hne, SecondOrderPSpaceExpArith.eval_updateStr_unused Z s _ _ p.2 hhas]
  exact hLen p hp

/-- Shared `CorePolyTimeFn` computing unary `numEnvOf (fstWord p) y`. -/
theorem core_fstNumEnv (y : Nat) :
    CorePolyTimeFn (fun p => List.replicate (numEnvOf (fstWord p) y) true) :=
  core_comp (g := fun u => List.replicate (numEnvOf u y) true) (f := fstWord)
    (core_numEnvOf y) core_fst

/-- Shared `CorePolyTimeFn` computing `strEnvOf (fstWord p) Y`. -/
theorem core_fstStrEnv (Y : Nat) :
    CorePolyTimeFn (fun p => strEnvOf (fstWord p) Y) :=
  core_comp (g := fun u => strEnvOf u Y) (f := fstWord)
    (core_strEnvOf Y) core_fst

/-- Freshness transfer from `Γ` / `Δ` to `inSlotsD lvl Γ Δ`. -/
theorem maxNumVar_lt_of_mem_inSlotsD {lvl z : Nat} {Γ Δ : List SOFormula}
    (hΓ : ∀ γ ∈ Γ, γ.maxNumVar < z) (hΔ : ∀ δ ∈ Δ, δ.maxNumVar < z) :
    ∀ s ∈ inSlotsD lvl Γ Δ, s.2.maxNumVar < z := by
  intro s hs
  dsimp only [inSlotsD] at hs
  rcases List.mem_append.mp hs with h1 | h2
  · obtain ⟨γ, hγ, hopt⟩ := List.mem_filterMap.mp h1
    dsimp only [inLeftSlotD] at hopt
    split_ifs at hopt
    cases hopt; exact hΓ γ hγ
  · obtain ⟨δ, hδ, hopt⟩ := List.mem_filterMap.mp h2
    dsimp only [inRightSlotD] at hopt
    split_ifs at hopt
    cases hopt; exact hΔ δ hδ

/-- Freshness transfer from `Γ` / `Δ` to `outSlotsD lvl Γ Δ`. -/
theorem maxNumVar_lt_of_mem_outSlotsD {lvl z : Nat} {Γ Δ : List SOFormula}
    (hΓ : ∀ γ ∈ Γ, γ.maxNumVar < z) (hΔ : ∀ δ ∈ Δ, δ.maxNumVar < z) :
    ∀ s ∈ outSlotsD lvl Γ Δ, s.2.maxNumVar < z := by
  intro s hs
  dsimp only [outSlotsD] at hs
  rcases List.mem_append.mp hs with h1 | h2
  · obtain ⟨δ, hδ, hopt⟩ := List.mem_filterMap.mp h1
    dsimp only [outRightSlotD] at hopt
    split_ifs at hopt
    cases hopt; exact hΔ δ hδ
  · obtain ⟨γ, hγ, hopt⟩ := List.mem_filterMap.mp h2
    dsimp only [outLeftSlotD] at hopt
    split_ifs at hopt
    cases hopt; exact hΓ γ hγ

/-- Unused string variable transfer from `Γ` / `Δ` to `inSlotsD lvl Γ Δ`. -/
theorem hasFreeStrVar_false_of_mem_inSlotsD {lvl Z : Nat} {Γ Δ : List SOFormula}
    (hΓ : ∀ γ ∈ Γ, γ.hasFreeStrVar Z = false) (hΔ : ∀ δ ∈ Δ, δ.hasFreeStrVar Z = false) :
    ∀ s ∈ inSlotsD lvl Γ Δ, s.2.hasFreeStrVar Z = false := by
  intro s hs
  dsimp only [inSlotsD] at hs
  rcases List.mem_append.mp hs with h1 | h2
  · obtain ⟨γ, hγ, hopt⟩ := List.mem_filterMap.mp h1
    dsimp only [inLeftSlotD] at hopt
    split_ifs at hopt
    cases hopt; exact hΓ γ hγ
  · obtain ⟨δ, hδ, hopt⟩ := List.mem_filterMap.mp h2
    dsimp only [inRightSlotD] at hopt
    split_ifs at hopt
    cases hopt; exact hΔ δ hδ

/-- Unused string variable transfer from `Γ` / `Δ` to `outSlotsD lvl Γ Δ`. -/
theorem hasFreeStrVar_false_of_mem_outSlotsD {lvl Z : Nat} {Γ Δ : List SOFormula}
    (hΓ : ∀ γ ∈ Γ, γ.hasFreeStrVar Z = false) (hΔ : ∀ δ ∈ Δ, δ.hasFreeStrVar Z = false) :
    ∀ s ∈ outSlotsD lvl Γ Δ, s.2.hasFreeStrVar Z = false := by
  intro s hs
  dsimp only [outSlotsD] at hs
  rcases List.mem_append.mp hs with h1 | h2
  · obtain ⟨δ, hδ, hopt⟩ := List.mem_filterMap.mp h1
    dsimp only [outRightSlotD] at hopt
    split_ifs at hopt
    cases hopt; exact hΔ δ hδ
  · obtain ⟨γ, hγ, hopt⟩ := List.mem_filterMap.mp h2
    dsimp only [outLeftSlotD] at hopt
    split_ifs at hopt
    cases hopt; exact hΓ γ hγ

/-- Every `getSlot k []` equals `[]`. -/
@[simp] theorem getSlot_nil (k : Nat) : getSlot k [] = [] := by
  simpa [packWords] using getSlot_packWords k []

private theorem allWitCheckFrom_cons (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (k : Nat) (s : Bool × SOFormula) (rest : List (Bool × SOFormula)) (w : Word) :
    allWitCheckFrom lvl ρ σ k (s :: rest) w =
      (checkWitD lvl s.1 ρ σ s.2 (getSlot k w) && allWitCheckFrom lvl ρ σ (k + 1) rest w) := rfl

private theorem existsWitCheckFrom_cons (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (k : Nat) (s : Bool × SOFormula) (rest : List (Bool × SOFormula)) (w : Word) :
    existsWitCheckFrom lvl ρ σ k (s :: rest) w =
      (checkWitD lvl s.1 ρ σ s.2 (getSlot k w) || existsWitCheckFrom lvl ρ σ (k + 1) rest w) := rfl

/-- Every `.s0 φ` has `inLeftSlotD = none`. -/
@[simp] theorem inLeftSlotD_s0 (lvl : Nat) (φ : SigmaB0Form) :
    inLeftSlotD lvl (.s0 φ) = none := by
  simp [inLeftSlotD, isStrictSigmaD]

/-- Every `.s0 φ` has `inRightSlotD = none`. -/
@[simp] theorem inRightSlotD_s0 (lvl : Nat) (φ : SigmaB0Form) :
    inRightSlotD lvl (.s0 φ) = none := by
  simp [inRightSlotD, isStrictPiD]

/-- Every `.s0 φ` has `outLeftSlotD = some (false, .s0 φ)`. -/
@[simp] theorem outLeftSlotD_s0 (lvl : Nat) (φ : SigmaB0Form) :
    outLeftSlotD lvl (.s0 φ) = some (false, .s0 φ) := by
  simp [outLeftSlotD, isStrictSigmaD]

/-- Every `.s0 φ` has `outRightSlotD = some (true, .s0 φ)`. -/
@[simp] theorem outRightSlotD_s0 (lvl : Nat) (φ : SigmaB0Form) :
    outRightSlotD lvl (.s0 φ) = some (true, .s0 φ) := by
  simp [outRightSlotD, isStrictPiD]

private theorem existsWitCheck_s0_map_nil (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ₀ : List SigmaB0Form),
      (∃ δ ∈ Δ₀, satSigmaB0 ρ σ δ) →
      ExistsWitCheck lvl ρ σ (Δ₀.map fun φ => (true, .s0 φ)) [] = true
  | [], ⟨_, hmem, _⟩ => nomatch hmem
  | δ :: rest, ⟨d, hd, hsat⟩ => by
      simp only [List.map_cons, ExistsWitCheck]
      dsimp only [existsWitCheckFrom]
      rw [existsWitCheckFrom_shift, Bool.or_eq_true]
      rcases List.mem_cons.mp hd with rfl | hrest
      · left
        rw [checkWitD.eq_def]
        simp only [IsDeltaB, isSigmaB_s0, isPiB_s0, Bool.and_self, ↓reduceIte,
          getSlot_nil, decide_true, Bool.true_and]
        exact (evalSOBool_iff_satSO (.s0 d) ρ σ).mpr hsat
      · right
        have hsnd : sndWord [] = [] := by
          simp [sndWord, unpairWord, SATCertificate.parseUnary]
        rw [hsnd]
        exact existsWitCheck_s0_map_nil lvl ρ σ rest ⟨d, hrest, hsat⟩

private theorem existsWitCheck_s0_map_false_nil (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Γ₀ : List SigmaB0Form),
      (∃ γ ∈ Γ₀, ¬ satSigmaB0 ρ σ γ) →
      ExistsWitCheck lvl ρ σ (Γ₀.map fun φ => (false, .s0 φ)) [] = true
  | [], ⟨_, hmem, _⟩ => nomatch hmem
  | γ :: rest, ⟨g, hg, hnsat⟩ => by
      simp only [List.map_cons, ExistsWitCheck]
      dsimp only [existsWitCheckFrom]
      rw [existsWitCheckFrom_shift, Bool.or_eq_true]
      rcases List.mem_cons.mp hg with rfl | hrest
      · left
        rw [checkWitD.eq_def]
        simp only [IsDeltaB, isSigmaB_s0, isPiB_s0, Bool.and_self, ↓reduceIte,
          getSlot_nil, decide_true, Bool.true_and, Bool.false_eq_true, Bool.not_eq_true']
        by_contra h
        have htrue : evalSOBool ρ σ (.s0 g) = true := Bool.eq_true_of_not_eq_false h
        exact hnsat ((evalSOBool_iff_satSO (.s0 g) ρ σ).mp htrue)
      · right
        have hsnd : sndWord [] = [] := by
          simp [sndWord, unpairWord, SATCertificate.parseUnary]
        rw [hsnd]
        exact existsWitCheck_s0_map_false_nil lvl ρ σ rest ⟨g, hrest, hnsat⟩

private theorem filterMap_outRight_s0_map (lvl : Nat) (Δ₀ : List SigmaB0Form) :
    (Δ₀.map SOFormula.s0).filterMap (outRightSlotD lvl) =
      Δ₀.map fun φ => (true, .s0 φ) := by
  induction Δ₀ with
  | nil => rfl
  | cons d ds ih => simp [outRightSlotD_s0, ih]

private theorem filterMap_outLeft_s0_map (lvl : Nat) (Γ₀ : List SigmaB0Form) :
    (Γ₀.map SOFormula.s0).filterMap (outLeftSlotD lvl) =
      Γ₀.map fun φ => (false, .s0 φ) := by
  induction Γ₀ with
  | nil => rfl
  | cons g gs ih => simp [outLeftSlotD_s0, ih]

private theorem extract_ofV0_sound (lvl : Nat) {Γ₀ Δ₀ : List SigmaB0Form} (u : Word)
    (hsound : (∀ γ ∈ Γ₀, satSigmaB0 (numEnvOf u) (strEnvOf u) γ) →
      ∃ δ ∈ Δ₀, satSigmaB0 (numEnvOf u) (strEnvOf u) δ) :
    ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
      (outSlotsD lvl (Γ₀.map .s0) (Δ₀.map .s0)) [] = true := by
  dsimp only [outSlotsD]
  rw [filterMap_outRight_s0_map, filterMap_outLeft_s0_map, existsWitCheck_append, Bool.or_eq_true]
  by_cases hΓ : ∀ γ ∈ Γ₀, satSigmaB0 (numEnvOf u) (strEnvOf u) γ
  · exact Or.inl (existsWitCheck_s0_map_nil lvl (numEnvOf u) (strEnvOf u) Δ₀ (hsound hΓ))
  · right
    have hdrop : ∀ k : Nat, dropSlots k [] = [] := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          dsimp only [dropSlots]
          have hsnd : sndWord [] = [] := by simp [sndWord, unpairWord, SATCertificate.parseUnary]
          rw [hsnd, ih]
    rw [hdrop]
    have hex : ∃ γ ∈ Γ₀, ¬ satSigmaB0 (numEnvOf u) (strEnvOf u) γ := by
      by_contra h
      push Not at h
      exact hΓ h
    exact existsWitCheck_s0_map_false_nil lvl (numEnvOf u) (strEnvOf u) Γ₀ hex

/-- Semantic extractor for `V^0` base derivations (`ofV0`). -/
def extract_ofV0 (lvl : Nat) {L : List (Nat × NumTerm)} {Γ₀ Δ₀ : List SigmaB0Form}
    (π₀ : V0Proof Γ₀ Δ₀) : ViExtractor lvl L (Γ₀.map .s0) (Δ₀.map .s0) where
  fn := fun _ => []
  poly := inBM_FP_SigmaP_const []
  sound := fun u _ _ _ =>
    extract_ofV0_sound lvl u (v0Proof_sound π₀ (numEnvOf u) (strEnvOf u))

/-- Semantic extractor for `V^0 + Ext` derivations (`ofV0Ext`). -/
def extract_ofV0Ext (lvl : Nat) {L : List (Nat × NumTerm)} {Γ₀ Δ₀ : List SigmaB0Form}
    (π₀ : V0ExtProof Γ₀ Δ₀) : ViExtractor lvl L (Γ₀.map .s0) (Δ₀.map .s0) where
  fn := fun _ => []
  poly := inBM_FP_SigmaP_const []
  sound := fun u _ _ _ =>
    extract_ofV0_sound lvl u (v0ExtProof_sound π₀ (numEnvOf u) (strEnvOf u))

/-- Axiom extractor `extract_ax` under rank guarantee `IsSigmaOrPiB (lvl + 1) φ = true`. -/
def extract_ax (lvl : Nat) {L : List (Nat × NumTerm)} (φ : SOFormula)
    (hφ : IsSigmaOrPiB (lvl + 1) φ = true) : ViExtractor lvl L [φ] [φ] where
  fn :=
    if isStrictSigmaD lvl φ || isStrictPiD lvl φ then fun p => pairWord (getSlot 0 (sndWord p)) []
    else fun _ => []
  poly := by
    split_ifs
    · exact corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair (core_getSlot 0 core_snd) (core_const []))
    · exact inBM_FP_SigmaP_const []
  sound := by
    intro u rawIn _ hIn
    by_cases hS : isStrictSigmaD lvl φ = true
    · have hP : isStrictPiD lvl φ = false := isStrictSigmaD_not_isStrictPiD hS
      simp only [hS, Bool.true_or, ↓reduceIte, sndWord_pairWord]
      dsimp only [inSlotsD, outSlotsD] at hIn ⊢
      simp only [List.filterMap, inLeftSlotD, inRightSlotD, outLeftSlotD, outRightSlotD,
        hS, hP, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hIn ⊢
      dsimp only [AllWitCheck, allWitCheckFrom, ExistsWitCheck, existsWitCheckFrom] at hIn ⊢
      simp only [Bool.and_true, Bool.or_false, getSlot_zero_pairWord] at hIn ⊢
      exact hIn
    · have hSf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hS
      by_cases hP : isStrictPiD lvl φ = true
      · simp only [hSf, hP, Bool.false_or, ↓reduceIte, sndWord_pairWord]
        dsimp only [inSlotsD, outSlotsD] at hIn ⊢
        simp only [List.filterMap, inLeftSlotD, inRightSlotD, outLeftSlotD, outRightSlotD,
          hSf, hP, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hIn ⊢
        dsimp only [AllWitCheck, allWitCheckFrom, ExistsWitCheck, existsWitCheckFrom] at hIn ⊢
        simp only [Bool.and_true, Bool.or_false, getSlot_zero_pairWord] at hIn ⊢
        exact hIn
      · have hPf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hP
        have hD : IsDeltaB (lvl + 1) φ = true := isDeltaB_of_not_strict hφ hSf hPf
        simp only [hSf, hPf, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        dsimp only [outSlotsD]
        simp only [List.filterMap, outRightSlotD, outLeftSlotD, hSf, hPf,
          Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        dsimp only [ExistsWitCheck, existsWitCheckFrom]
        rw [getSlot_nil, getSlot_nil, checkWitD.eq_def, checkWitD.eq_def]
        simp only [hD, ↓reduceIte, decide_true, Bool.true_and, Bool.false_eq_true, Bool.or_false,
          Bool.or_eq_true]
        cases evalSOBool (numEnvOf u) (strEnvOf u) φ <;> simp

/-- Length axiom extractor `extract_lenAx`. -/
def extract_lenAx (lvl : Nat) {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (X : Nat) (t : NumTerm) (hL : (X, t) ∈ L) :
    ViExtractor lvl L Γ (.s0 (.eq (.len X) t) :: Δ) where
  fn := fun _ => []
  poly := inBM_FP_SigmaP_const []
  sound := by
    intro u _ hLen _
    dsimp only [outSlotsD, List.filterMap_cons]
    rw [outRightSlotD_s0]
    dsimp only [List.cons_append, ExistsWitCheck, existsWitCheckFrom]
    rw [Bool.or_eq_true]
    left
    rw [checkWitD.eq_def]
    simp only [IsDeltaB, isSigmaB_s0, isPiB_s0, Bool.and_self, ↓reduceIte, getSlot_nil,
      decide_true, Bool.true_and]
    rw [evalSOBool_iff_satSO]
    simp only [satSO, satSigmaB0, NumTerm.eval]
    exact decide_eq_true (hLen (X, t) hL)

/-- Comprehension axiom extractor `extract_comp`. -/
def extract_comp (lvl : Nat) {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form) (x : Nat)
    (_hx : t.maxVar < x) (hYt : t.hasStrVar Y = false) (hYψ : ψ.hasStrVar Y = false) :
    ViExtractor lvl L Γ (.exStr Y t (.s0 (.bAll x t (.iff (.mem (.var x) Y) ψ))) :: Δ) where
  fn :=
    if IsDeltaB (lvl + 1) (.exStr Y t (.s0 (.bAll x t (.iff (.mem (.var x) Y) ψ)))) then fun _ => []
    else fun p =>
      pairWord (pairWord ((⟨t, x, ψ⟩ : SigmaB0StrDef).eval (numEnvOf (fstWord p))
        (strEnvOf (fstWord p))) []) []
  poly := by
    split_ifs
    · exact inBM_FP_SigmaP_const []
    · exact corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair (core_pair (core_strDef_eval ⟨t, x, ψ⟩ core_fstNumEnv core_fstStrEnv)
          (core_const [])) (core_const []))
  sound := by
    intro u _ _ _
    let φ : SOFormula := .exStr Y t (.s0 (.bAll x t (.iff (.mem (.var x) Y) ψ)))
    let F : SigmaB0StrDef := ⟨t, x, ψ⟩
    have hbody : satSO (numEnvOf u) (updateEnv (strEnvOf u) Y (F.eval (numEnvOf u) (strEnvOf u)))
        (.s0 (.bAll x t (.iff (.mem (.var x) Y) ψ))) := by
      dsimp only [satSO, satSigmaB0]
      rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Y _ _ _ t hYt, List.all_eq_true]
      intro k hk
      have hklt : k < t.eval (numEnvOf u) (strEnvOf u) := List.mem_range.mp hk
      rw [satSigmaB0_iff]
      have hlu : satSigmaB0 (updateEnv (numEnvOf u) x k)
          (updateEnv (strEnvOf u) Y (F.eval (numEnvOf u) (strEnvOf u))) (.mem (.var x) Y) =
          satSigmaB0 (updateEnv (numEnvOf u) x k) (strEnvOf u) ψ := by
        dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, F, OracleCircuit.lookup]
        simp only [updateEnv_same, SigmaB0StrDef.eval]
        rw [List.getElem?_eq_getElem (by simpa [NumTerm.eval] using hklt), Option.getD_some,
          List.getElem_map, List.getElem_range]
      rw [hlu, satSigmaB0_updateStr_unused Y _ (strEnvOf u) ψ (updateEnv (numEnvOf u) x k) hYψ,
        beq_self_eq_true]
    have hsat : satSO (numEnvOf u) (strEnvOf u) φ :=
      ⟨F.eval (numEnvOf u) (strEnvOf u), SigmaB0StrDef.eval_length _ _ _, hbody⟩
    have hPi : isStrictPiD lvl φ = false := by
      have h1 : IsSigmaB 1 φ = true := by simp [φ]
      have hsucc : IsSigmaB (lvl + 1) φ = true := isSigmaB_mono (by omega) φ h1
      simp only [isStrictPiD, hsucc, Bool.not_true, Bool.and_false]
    have houtSlot : outRightSlotD lvl φ = some (true, φ) := by
      simp only [outRightSlotD, hPi, Bool.false_eq_true, ↓reduceIte]
    change ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
      (outSlotsD lvl Γ (φ :: Δ)) _ = true
    dsimp only [outSlotsD]
    rw [List.filterMap_cons, houtSlot]
    simp only [List.cons_append, ExistsWitCheck, existsWitCheckFrom, Bool.or_eq_true]
    left
    by_cases hD : IsDeltaB (lvl + 1) φ = true
    · have hD0 : IsDeltaB (lvl + 1) (.exStr Y t (.s0 (.bAll x t (.iff (.mem (.var x) Y) ψ)))) = true :=
        hD
      simp only [hD0, ↓reduceIte]
      rw [checkWitD.eq_def]
      simp only [hD, ↓reduceIte, getSlot_nil, decide_true, Bool.true_and]
      exact (evalSOBool_iff_satSO φ (numEnvOf u) (strEnvOf u)).mpr hsat
    · have hDf : IsDeltaB (lvl + 1) φ = false := Bool.eq_false_iff.mpr hD
      have hDf0 : IsDeltaB (lvl + 1) (.exStr Y t (.s0 (.bAll x t (.iff (.mem (.var x) Y) ψ)))) = false :=
        hDf
      simp only [hDf0, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, getSlot_zero_pairWord]
      dsimp only [φ]
      rw [checkWitD.eq_def]
      simp only [hDf0, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
        SigmaB0StrDef.eval_length, decide_true, Bool.true_and]
      rw [checkWitD.eq_def]
      simp only [IsDeltaB, isSigmaB_s0, isPiB_s0, Bool.and_self, ↓reduceIte, decide_true,
        Bool.true_and]
      rw [evalSOBool_iff_satSO]
      exact hbody

/-- Helper: weakening on `L`. -/
def extract_weakLen {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (p : Nat × NumTerm) (ext : ViExtractor lvl L Γ Δ) : ViExtractor lvl (p :: L) Γ Δ where
  fn := ext.fn
  poly := ext.poly
  sound := fun u rawIn hLen hIn =>
    ext.sound u rawIn (fun q hq => hLen q (List.mem_cons_of_mem _ hq)) hIn

/-- Helper: left weakening (`φ :: Γ ⊢ Δ`). -/
def extract_weakL {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (ext : ViExtractor lvl L Γ Δ) : ViExtractor lvl L (φ :: Γ) Δ where
  fn :=
    if isStrictSigmaD lvl φ then fun p => ext.fn (pairWord (fstWord p) (sndWord (sndWord p)))
    else fun p => insertAtSlot (Δ.filterMap (outRightSlotD lvl)).length [] (ext.fn p)
  poly := by
    split_ifs
    · exact inBM_FP_SigmaP_comp ext.poly
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst (core_snd_of core_snd)))
    · exact inBM_FP_SigmaP_insertAtSlot _ (inBM_FP_SigmaP_const []) ext.poly
  sound := by
    intro u rawIn hLen hIn
    by_cases hS : isStrictSigmaD lvl φ = true
    · simp only [hS, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
      dsimp only [inSlotsD, outSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inLeftSlotD, outLeftSlotD, hS, ↓reduceIte,
        List.cons_append] at hIn ⊢
      dsimp only [AllWitCheck, allWitCheckFrom] at hIn
      rw [allWitCheckFrom_shift, Bool.and_eq_true] at hIn
      exact ext.sound u (sndWord rawIn) hLen hIn.2
    · have hSf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hS
      simp only [hSf, Bool.false_eq_true, ↓reduceIte]
      dsimp only [inSlotsD, outSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inLeftSlotD, outLeftSlotD, hSf, Bool.false_eq_true,
        ↓reduceIte] at hIn ⊢
      rw [existsWitCheck_insertAtSlot, Bool.or_eq_true]
      right
      exact ext.sound u rawIn hLen hIn

/-- Helper: right weakening (`Γ ⊢ φ :: Δ`). -/
def extract_weakR {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (ext : ViExtractor lvl L Γ Δ) : ViExtractor lvl L Γ (φ :: Δ) where
  fn :=
    if isStrictPiD lvl φ then fun p =>
      ext.fn (pairWord (fstWord p) (removeAtSlot (Γ.filterMap (inLeftSlotD lvl)).length (sndWord p)))
    else fun p => pairWord [] (ext.fn p)
  poly := by
    split_ifs
    · exact inBM_FP_SigmaP_comp ext.poly
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair core_fst (core_removeAtSlot _ core_snd)))
    · exact inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const []) ext.poly
  sound := by
    intro u rawIn hLen hIn
    by_cases hP : isStrictPiD lvl φ = true
    · simp only [hP, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
      dsimp only [inSlotsD, outSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inRightSlotD, outRightSlotD, hP, ↓reduceIte] at hIn ⊢
      have hdrop : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (Γ.filterMap (inLeftSlotD lvl) ++ Δ.filterMap (inRightSlotD lvl))
          (removeAtSlot (Γ.filterMap (inLeftSlotD lvl)).length rawIn) = true := by
        dsimp only [removeAtSlot]
        rw [allWitCheck_append] at hIn
        rw [allWitCheck_packAppend]
        simp only [Bool.and_eq_true] at hIn ⊢
        refine ⟨hIn.1, ?_⟩
        have htail := hIn.2
        dsimp only [AllWitCheck, allWitCheckFrom] at htail
        rw [allWitCheckFrom_shift, Bool.and_eq_true] at htail
        rw [dropSlots_succ_eq_snd]
        exact htail.2
      exact ext.sound u _ hLen hdrop
    · have hPf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hP
      simp only [hPf, Bool.false_eq_true, ↓reduceIte]
      dsimp only [inSlotsD, outSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inRightSlotD, outRightSlotD, hPf, Bool.false_eq_true,
        ↓reduceIte, List.cons_append] at hIn ⊢
      dsimp only [ExistsWitCheck, existsWitCheckFrom]
      rw [existsWitCheckFrom_shift, sndWord_pairWord, Bool.or_eq_true]
      right
      exact ext.sound u rawIn hLen hIn

/-- Contracting two identical adjacent output slots `s :: s` in `ExistsWitCheck`. -/
theorem existsWitCheck_contractAt (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (s : Bool × SOFormula) (w : Word) :
    ExistsWitCheck lvl ρ σ (xs ++ s :: ys)
      (if checkWitD lvl s.1 ρ σ s.2 (getSlot xs.length w)
       then removeAtSlot (xs.length + 1) w
       else removeAtSlot xs.length w) =
      ExistsWitCheck lvl ρ σ (xs ++ s :: s :: ys) w := by
  by_cases hc : checkWitD lvl s.1 ρ σ s.2 (getSlot xs.length w) = true
  · simp only [hc, ↓reduceIte]
    rw [existsWitCheck_splitAt, removeAtSlot, getSlot_packAppend_lt _ _ _ _ (by omega), hc]
    symm
    rw [existsWitCheck_splitAt, hc]
    rfl
  · have hcf : checkWitD lvl s.1 ρ σ s.2 (getSlot xs.length w) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    symm
    rw [existsWitCheck_splitAt, hcf, Bool.false_or]

/-- Helper: left contraction (`φ :: φ :: Γ ⊢ Δ → φ :: Γ ⊢ Δ`). -/
def extract_contrL {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (ext : ViExtractor lvl L (φ :: φ :: Γ) Δ) :
    ViExtractor lvl L (φ :: Γ) Δ where
  fn :=
    if isStrictSigmaD lvl φ then
      fun p => ext.fn (pairWord (fstWord p) (pairWord (getSlot 0 (sndWord p)) (sndWord p)))
    else
      let dlen := (Δ.filterMap (outRightSlotD lvl)).length
      fun p =>
        let wp := ext.fn p
        if checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ (getSlot dlen wp)
        then removeAtSlot (dlen + 1) wp
        else removeAtSlot dlen wp
  poly := by
    dsimp only
    split_ifs
    · exact inBM_FP_SigmaP_comp ext.poly
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair core_fst (core_pair (core_getSlot 0 core_snd) core_snd)))
    · let dlen := (Δ.filterMap (outRightSlotD lvl)).length
      have hchk : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ
            (getSlot dlen (ext.fn p))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl φ false)
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot dlen core_id))
              ext.poly))).of_eq fun _ => by simp
      exact inBM_FP_SigmaP_ite hchk
        (inBM_FP_SigmaP_removeAtSlot (dlen + 1) ext.poly)
        (inBM_FP_SigmaP_removeAtSlot dlen ext.poly)
  sound := by
    intro u rawIn hLen hIn
    dsimp only
    by_cases hS : isStrictSigmaD lvl φ = true
    · simp only [hS, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
      have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (inSlotsD lvl (φ :: φ :: Γ) Δ) (pairWord (getSlot 0 rawIn) rawIn) = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn ⊢
        have h0' := hIn
        dsimp only [AllWitCheck] at h0' ⊢
        rw [allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord,
          Bool.and_eq_true]
        rw [allWitCheckFrom_cons, allWitCheckFrom_shift, Bool.and_eq_true] at h0'
        exact ⟨h0'.1, hIn⟩
      have hout := ext.sound u _ hLen hinPrem
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outLeftSlotD, hS, ↓reduceIte] at hout ⊢
      exact hout
    · have hSf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hS
      simp only [hSf, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord]
      have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (inSlotsD lvl (φ :: φ :: Γ) Δ) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hout := ext.sound u rawIn hLen hinPrem
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte] at hout ⊢
      rw [existsWitCheck_contractAt]
      exact hout

/-- Helper: right contraction (`Γ ⊢ φ :: φ :: Δ → Γ ⊢ φ :: Δ`). -/
def extract_contrR {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (ext : ViExtractor lvl L Γ (φ :: φ :: Δ)) :
    ViExtractor lvl L Γ (φ :: Δ) where
  fn :=
    if isStrictPiD lvl φ then
      let glen := (Γ.filterMap (inLeftSlotD lvl)).length
      fun p =>
        ext.fn (pairWord (fstWord p) (insertAtSlot glen (getSlot glen (sndWord p)) (sndWord p)))
    else fun p =>
      let wp := ext.fn p
      if checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ (getSlot 0 wp)
      then removeAtSlot 1 wp
      else removeAtSlot 0 wp
  poly := by
    dsimp only
    split_ifs
    · let glen := (Γ.filterMap (inLeftSlotD lvl)).length
      exact inBM_FP_SigmaP_comp ext.poly
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair core_fst (core_insertAtSlot glen (core_getSlot glen core_snd) core_snd)))
    · have hchk : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ
            (getSlot 0 (ext.fn p))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl φ true)
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 0 core_id))
              ext.poly))).of_eq fun _ => by simp
      exact inBM_FP_SigmaP_ite hchk
        (inBM_FP_SigmaP_removeAtSlot 1 ext.poly)
        (inBM_FP_SigmaP_removeAtSlot 0 ext.poly)
  sound := by
    intro u rawIn hLen hIn
    dsimp only
    by_cases hP : isStrictPiD lvl φ = true
    · simp only [hP, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
      have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (inSlotsD lvl Γ (φ :: φ :: Δ))
          (insertAtSlot (Γ.filterMap (inLeftSlotD lvl)).length
            (getSlot (Γ.filterMap (inLeftSlotD lvl)).length rawIn) rawIn) = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn ⊢
        rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
        refine ⟨?_, hIn⟩
        rw [allWitCheck_append, Bool.and_eq_true] at hIn
        have htail := hIn.2
        dsimp only [AllWitCheck] at htail
        rw [allWitCheckFrom_cons, getSlot_dropSlots, Nat.add_zero, Bool.and_eq_true] at htail
        exact htail.1
      have hout := ext.sound u _ hLen hinPrem
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outRightSlotD, hP, ↓reduceIte] at hout ⊢
      exact hout
    · have hPf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hP
      simp only [hPf, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord]
      have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (inSlotsD lvl Γ (φ :: φ :: Δ)) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hout := ext.sound u rawIn hLen hinPrem
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte,
        List.cons_append] at hout ⊢
      have hc := existsWitCheck_contractAt lvl (numEnvOf u) (strEnvOf u) []
        (Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl))
        (true, φ) (ext.fn (pairWord u rawIn))
      simp only [List.nil_append, List.length_nil] at hc
      rw [hc]
      exact hout

/-- Swap adjacent packed slots `k` and `k + 1` in `w`. -/
def swapAdjSlots (k : Nat) (w : Word) : Word :=
  packAppend k w (pairWord (getSlot (k + 1) w) (pairWord (getSlot k w) (dropSlots (k + 2) w)))

/-- `swapAdjSlots k` lifts across `CorePolyTimeFn`. -/
theorem core_swapAdjSlots (k : Nat) {fw : Word → Word} (hfw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => swapAdjSlots k (fw x)) :=
  (core_packAppend k hfw
    (core_pair (core_getSlot (k + 1) hfw)
      (core_pair (core_getSlot k hfw) (core_comp (core_dropSlots (k + 2)) hfw)))).of_eq
    fun _ => rfl

/-- `swapAdjSlots k` lifts across `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_swapAdjSlots {lvl : Nat} (k : Nat) {fw : Word → Word}
    (hfw : InBM_FP_SigmaP lvl fw) :
    InBM_FP_SigmaP lvl (fun x => swapAdjSlots k (fw x)) :=
  (inBM_FP_SigmaP_packAppend k hfw
    (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_comp
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot (k + 1) core_id)) hfw)
      (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_comp
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot k core_id)) hfw)
        (inBM_FP_SigmaP_dropSlots (k + 2) hfw)))).of_eq fun _ => rfl

/-- Evaluating `AllWitCheck` on `xs ++ b :: a :: ys` at `swapAdjSlots xs.length w`. -/
theorem allWitCheck_swapAdjSlots (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (a b : Bool × SOFormula) (w : Word) :
    AllWitCheck lvl ρ σ (xs ++ b :: a :: ys) (swapAdjSlots xs.length w) =
      AllWitCheck lvl ρ σ (xs ++ a :: b :: ys) w := by
  dsimp only [swapAdjSlots]
  rw [allWitCheck_packAppend, allWitCheck_append]
  have hL : AllWitCheck lvl ρ σ (b :: a :: ys)
      (pairWord (getSlot (xs.length + 1) w) (pairWord (getSlot xs.length w)
        (dropSlots (xs.length + 2) w))) =
      (checkWitD lvl b.1 ρ σ b.2 (getSlot (xs.length + 1) w) &&
       checkWitD lvl a.1 ρ σ a.2 (getSlot xs.length w) &&
       AllWitCheck lvl ρ σ ys (dropSlots (xs.length + 2) w)) := by
    dsimp only [AllWitCheck]
    rw [allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord,
      allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord,
      Bool.and_assoc]
  have hR : AllWitCheck lvl ρ σ (a :: b :: ys) (dropSlots xs.length w) =
      (checkWitD lvl a.1 ρ σ a.2 (getSlot xs.length w) &&
       checkWitD lvl b.1 ρ σ b.2 (getSlot (xs.length + 1) w) &&
       AllWitCheck lvl ρ σ ys (dropSlots (xs.length + 2) w)) := by
    dsimp only [AllWitCheck]
    rw [allWitCheckFrom_cons, getSlot_dropSlots, Nat.add_zero, allWitCheckFrom_shift,
      ← dropSlots_succ_eq_snd, allWitCheckFrom_cons, getSlot_dropSlots,
      show xs.length + 1 + 0 = xs.length + 1 by omega,
      allWitCheckFrom_shift, ← dropSlots_succ_eq_snd,
      show xs.length + 1 + 1 = xs.length + 2 by omega, Bool.and_assoc]
  rw [hL, hR]
  ac_rfl

/-- Evaluating `ExistsWitCheck` on `xs ++ a :: b :: ys` at `swapAdjSlots xs.length w`. -/
theorem existsWitCheck_swapAdjSlots (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (a b : Bool × SOFormula) (w : Word) :
    ExistsWitCheck lvl ρ σ (xs ++ a :: b :: ys) (swapAdjSlots xs.length w) =
      ExistsWitCheck lvl ρ σ (xs ++ b :: a :: ys) w := by
  dsimp only [swapAdjSlots]
  rw [existsWitCheck_packAppend, existsWitCheck_append]
  have hL : ExistsWitCheck lvl ρ σ (a :: b :: ys)
      (pairWord (getSlot (xs.length + 1) w) (pairWord (getSlot xs.length w)
        (dropSlots (xs.length + 2) w))) =
      (checkWitD lvl a.1 ρ σ a.2 (getSlot (xs.length + 1) w) ||
       checkWitD lvl b.1 ρ σ b.2 (getSlot xs.length w) ||
       ExistsWitCheck lvl ρ σ ys (dropSlots (xs.length + 2) w)) := by
    dsimp only [ExistsWitCheck]
    rw [existsWitCheckFrom_cons, getSlot_zero_pairWord, existsWitCheckFrom_shift, sndWord_pairWord,
      existsWitCheckFrom_cons, getSlot_zero_pairWord, existsWitCheckFrom_shift, sndWord_pairWord,
      Bool.or_assoc]
  have hR : ExistsWitCheck lvl ρ σ (b :: a :: ys) (dropSlots xs.length w) =
      (checkWitD lvl b.1 ρ σ b.2 (getSlot xs.length w) ||
       checkWitD lvl a.1 ρ σ a.2 (getSlot (xs.length + 1) w) ||
       ExistsWitCheck lvl ρ σ ys (dropSlots (xs.length + 2) w)) := by
    dsimp only [ExistsWitCheck]
    rw [existsWitCheckFrom_cons, getSlot_dropSlots, Nat.add_zero, existsWitCheckFrom_shift,
      ← dropSlots_succ_eq_snd, existsWitCheckFrom_cons, getSlot_dropSlots,
      show xs.length + 1 + 0 = xs.length + 1 by omega,
      existsWitCheckFrom_shift, ← dropSlots_succ_eq_snd,
      show xs.length + 1 + 1 = xs.length + 2 by omega, Bool.or_assoc]
  rw [hL, hR]
  ac_rfl

/-- Helper: left exchange (`Γ₁ ++ ψ :: φ :: Γ₂ ⊢ Δ` from `Γ₁ ++ φ :: ψ :: Γ₂ ⊢ Δ`). -/
def extract_exchL {lvl : Nat} {L : List (Nat × NumTerm)} {Γ₁ Γ₂ Δ : List SOFormula}
    (φ ψ : SOFormula) (ext : ViExtractor lvl L (Γ₁ ++ φ :: ψ :: Γ₂) Δ) :
    ViExtractor lvl L (Γ₁ ++ ψ :: φ :: Γ₂) Δ where
  fn :=
    let inIdx := (Γ₁.filterMap (inLeftSlotD lvl)).length
    let outIdx := (Δ.filterMap (outRightSlotD lvl)).length + (Γ₁.filterMap (outLeftSlotD lvl)).length
    if isStrictSigmaD lvl φ && isStrictSigmaD lvl ψ then
      fun p => ext.fn (pairWord (fstWord p) (swapAdjSlots inIdx (sndWord p)))
    else if !isStrictSigmaD lvl φ && !isStrictSigmaD lvl ψ then
      fun p => swapAdjSlots outIdx (ext.fn p)
    else ext.fn
  poly := by
    dsimp only
    split_ifs
    · exact inBM_FP_SigmaP_comp ext.poly
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst (core_swapAdjSlots _ core_snd)))
    · exact inBM_FP_SigmaP_swapAdjSlots _ ext.poly
    · exact ext.poly
  sound := by
    intro u rawIn hLen hIn
    dsimp only
    dsimp only [inSlotsD] at hIn
    simp only [List.filterMap_append, List.filterMap_cons] at hIn
    dsimp only [outSlotsD]
    simp only [List.filterMap_append, List.filterMap_cons]
    by_cases hφ : isStrictSigmaD lvl φ = true <;> by_cases hψ : isStrictSigmaD lvl ψ = true
    · simp only [hφ, hψ, Bool.and_self, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
      have hinEq : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (Γ₁ ++ φ :: ψ :: Γ₂) Δ)
          (swapAdjSlots (Γ₁.filterMap (inLeftSlotD lvl)).length rawIn) = true := by
        dsimp only [inSlotsD]
        simp only [List.filterMap_append, List.filterMap_cons, inLeftSlotD, hφ, hψ, ↓reduceIte,
          List.cons_append, List.append_assoc] at hIn ⊢
        rw [allWitCheck_swapAdjSlots]
        exact hIn
      have hout := ext.sound u _ hLen hinEq
      dsimp only [outSlotsD] at hout
      simp only [List.filterMap_append, List.filterMap_cons, outLeftSlotD, hφ, hψ, ↓reduceIte]
        at hout ⊢
      exact hout
    · have hψf : isStrictSigmaD lvl ψ = false := Bool.eq_false_iff.mpr hψ
      simp only [hφ, hψf, Bool.and_false, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hinEq : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (inSlotsD lvl (Γ₁ ++ φ :: ψ :: Γ₂) Δ) rawIn = true := by
        dsimp only [inSlotsD]
        simp only [List.filterMap_append, List.filterMap_cons, inLeftSlotD, hφ, hψf,
          Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hout := ext.sound u rawIn hLen hinEq
      dsimp only [outSlotsD] at hout
      simp only [List.filterMap_append, List.filterMap_cons, outLeftSlotD, hφ, hψf,
        Bool.false_eq_true, ↓reduceIte] at hout ⊢
      exact hout
    · have hφf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hφ
      simp only [hφf, hψ, Bool.false_and, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hinEq : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (inSlotsD lvl (Γ₁ ++ φ :: ψ :: Γ₂) Δ) rawIn = true := by
        dsimp only [inSlotsD]
        simp only [List.filterMap_append, List.filterMap_cons, inLeftSlotD, hφf, hψ,
          Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hout := ext.sound u rawIn hLen hinEq
      dsimp only [outSlotsD] at hout
      simp only [List.filterMap_append, List.filterMap_cons, outLeftSlotD, hφf, hψ,
        Bool.false_eq_true, ↓reduceIte] at hout ⊢
      exact hout
    · have hφf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hφ
      have hψf : isStrictSigmaD lvl ψ = false := Bool.eq_false_iff.mpr hψ
      simp only [hφf, hψf, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have hinEq : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (inSlotsD lvl (Γ₁ ++ φ :: ψ :: Γ₂) Δ) rawIn = true := by
        dsimp only [inSlotsD]
        simp only [List.filterMap_append, List.filterMap_cons, inLeftSlotD, hφf, hψf,
          Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hout := ext.sound u rawIn hLen hinEq
      dsimp only [outSlotsD] at hout
      simp only [List.filterMap_append, List.filterMap_cons, outLeftSlotD, hφf, hψf,
        Bool.false_eq_true, ↓reduceIte] at hout ⊢
      rw [← List.append_assoc, ← List.length_append]
      rw [← List.append_assoc] at hout
      rw [existsWitCheck_swapAdjSlots]
      exact hout

/-- Helper: right exchange (`Γ ⊢ Δ₁ ++ ψ :: φ :: Δ₂` from `Γ ⊢ Δ₁ ++ φ :: ψ :: Δ₂`). -/
def extract_exchR {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ₁ Δ₂ : List SOFormula}
    (φ ψ : SOFormula) (ext : ViExtractor lvl L Γ (Δ₁ ++ φ :: ψ :: Δ₂)) :
    ViExtractor lvl L Γ (Δ₁ ++ ψ :: φ :: Δ₂) where
  fn :=
    let inIdx := (Γ.filterMap (inLeftSlotD lvl)).length + (Δ₁.filterMap (inRightSlotD lvl)).length
    let outIdx := (Δ₁.filterMap (outRightSlotD lvl)).length
    if isStrictPiD lvl φ && isStrictPiD lvl ψ then
      fun p => ext.fn (pairWord (fstWord p) (swapAdjSlots inIdx (sndWord p)))
    else if !isStrictPiD lvl φ && !isStrictPiD lvl ψ then
      fun p => swapAdjSlots outIdx (ext.fn p)
    else ext.fn
  poly := by
    dsimp only
    split_ifs
    · exact inBM_FP_SigmaP_comp ext.poly
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst (core_swapAdjSlots _ core_snd)))
    · exact inBM_FP_SigmaP_swapAdjSlots _ ext.poly
    · exact ext.poly
  sound := by
    intro u rawIn hLen hIn
    dsimp only
    dsimp only [inSlotsD] at hIn
    simp only [List.filterMap_append, List.filterMap_cons] at hIn
    dsimp only [outSlotsD]
    simp only [List.filterMap_append, List.filterMap_cons]
    by_cases hφ : isStrictPiD lvl φ = true <;> by_cases hψ : isStrictPiD lvl ψ = true
    · simp only [hφ, hψ, Bool.and_self, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
      have hinEq : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (Δ₁ ++ φ :: ψ :: Δ₂))
          (swapAdjSlots ((Γ.filterMap (inLeftSlotD lvl)).length +
            (Δ₁.filterMap (inRightSlotD lvl)).length) rawIn) = true := by
        dsimp only [inSlotsD]
        simp only [List.filterMap_append, List.filterMap_cons, inRightSlotD, hφ, hψ, ↓reduceIte]
          at hIn ⊢
        rw [← List.append_assoc, ← List.length_append]
        rw [← List.append_assoc] at hIn
        rw [allWitCheck_swapAdjSlots]
        exact hIn
      have hout := ext.sound u _ hLen hinEq
      dsimp only [outSlotsD] at hout
      simp only [List.filterMap_append, List.filterMap_cons, outRightSlotD, hφ, hψ, ↓reduceIte]
        at hout ⊢
      exact hout
    · have hψf : isStrictPiD lvl ψ = false := Bool.eq_false_iff.mpr hψ
      simp only [hφ, hψf, Bool.and_false, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hinEq : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (inSlotsD lvl Γ (Δ₁ ++ φ :: ψ :: Δ₂)) rawIn = true := by
        dsimp only [inSlotsD]
        simp only [List.filterMap_append, List.filterMap_cons, inRightSlotD, hφ, hψf,
          Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hout := ext.sound u rawIn hLen hinEq
      dsimp only [outSlotsD] at hout
      simp only [List.filterMap_append, List.filterMap_cons, outRightSlotD, hφ, hψf,
        Bool.false_eq_true, ↓reduceIte] at hout ⊢
      exact hout
    · have hφf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hφ
      simp only [hφf, hψ, Bool.false_and, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hinEq : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (inSlotsD lvl Γ (Δ₁ ++ φ :: ψ :: Δ₂)) rawIn = true := by
        dsimp only [inSlotsD]
        simp only [List.filterMap_append, List.filterMap_cons, inRightSlotD, hφf, hψ,
          Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hout := ext.sound u rawIn hLen hinEq
      dsimp only [outSlotsD] at hout
      simp only [List.filterMap_append, List.filterMap_cons, outRightSlotD, hφf, hψ,
        Bool.false_eq_true, ↓reduceIte] at hout ⊢
      exact hout
    · have hφf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hφ
      have hψf : isStrictPiD lvl ψ = false := Bool.eq_false_iff.mpr hψ
      simp only [hφf, hψf, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have hinEq : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
          (inSlotsD lvl Γ (Δ₁ ++ φ :: ψ :: Δ₂)) rawIn = true := by
        dsimp only [inSlotsD]
        simp only [List.filterMap_append, List.filterMap_cons, inRightSlotD, hφf, hψf,
          Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hout := ext.sound u rawIn hLen hinEq
      dsimp only [outSlotsD] at hout
      simp only [List.filterMap_append, List.filterMap_cons, outRightSlotD, hφf, hψf,
        Bool.false_eq_true, ↓reduceIte, List.cons_append, List.append_assoc] at hout ⊢
      rw [existsWitCheck_swapAdjSlots]
      exact hout

private theorem S0Lift.checkWitD_eq {φ : SigmaB0Form} {ψ : SOFormula} (hl : S0Lift φ ψ)
    (lvl : Nat) (pol : Bool) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    checkWitD lvl pol ρ σ (.s0 φ) w = checkWitD lvl pol ρ σ ψ w := by
  have hD0 : IsDeltaB (lvl + 1) (.s0 φ) = true := by simp [IsDeltaB]
  have hD1 : IsDeltaB (lvl + 1) ψ = true :=
    isSigmaOrPiB_to_isDeltaB_succ (hl.isSigmaOrPiB lvl)
  rw [checkWitD.eq_def, checkWitD.eq_def]
  simp only [hD0, hD1, ↓reduceIte]
  have hev : evalSOBool ρ σ (.s0 φ) = evalSOBool ρ σ ψ := by
    by_cases hs : satSO ρ σ (.s0 φ)
    · have hs' := (hl.sat_iff ρ σ).mp hs
      rw [(evalSOBool_iff_satSO _ ρ σ).mpr hs, (evalSOBool_iff_satSO _ ρ σ).mpr hs']
    · have hs' : ¬ satSO ρ σ ψ := fun h => hs ((hl.sat_iff ρ σ).mpr h)
      have h0 : evalSOBool ρ σ (.s0 φ) = false :=
        Bool.eq_false_iff.mpr fun h => hs ((evalSOBool_iff_satSO _ ρ σ).mp h)
      have h1 : evalSOBool ρ σ ψ = false :=
        Bool.eq_false_iff.mpr fun h => hs' ((evalSOBool_iff_satSO _ ρ σ).mp h)
      rw [h0, h1]
  rw [hev]

private theorem S0Lift.slot_eq {φ : SigmaB0Form} {ψ : SOFormula} (hl : S0Lift φ ψ) (lvl : Nat) :
    isStrictSigmaD lvl ψ = false ∧ isStrictPiD lvl ψ = false := by
  have hD := isSigmaOrPiB_to_isDeltaB_succ (lvl := lvl) (hl.isSigmaOrPiB lvl)
  simp only [IsDeltaB, Bool.and_eq_true] at hD
  exact ⟨by simp [isStrictSigmaD, hD.2], by simp [isStrictPiD, hD.1]⟩

/-- Helper: `S0Lift` / `S0Unlift` on left sequent side (`lift = true` for `s0LiftL`). -/
def extract_s0L {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {φ : SigmaB0Form} {ψ : SOFormula} (hl : S0Lift φ ψ) (lift : Bool)
    (ext : ViExtractor lvl L ((if lift then ψ else .s0 φ) :: Γ) Δ) :
    ViExtractor lvl L ((if lift then .s0 φ else ψ) :: Γ) Δ where
  fn := ext.fn
  poly := ext.poly
  sound := by
    intro u rawIn hLen hIn
    obtain ⟨hSψ, _⟩ := hl.slot_eq lvl
    have hIn' : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
        (inSlotsD lvl ((if lift then ψ else .s0 φ) :: Γ) Δ) rawIn = true := by
      have hSs0 : isStrictSigmaD lvl (.s0 φ) = false := by simp [isStrictSigmaD]
      dsimp only [inSlotsD] at hIn ⊢
      cases lift <;> simpa [List.filterMap_cons, inLeftSlotD, hSψ, hSs0] using hIn
    have hout := ext.sound u rawIn hLen hIn'
    have hSs0 : isStrictSigmaD lvl (.s0 φ) = false := by simp [isStrictSigmaD]
    dsimp only [outSlotsD] at hout ⊢
    simp only [List.filterMap_cons] at hout ⊢
    cases lift
    · simp only [Bool.false_eq_true, ↓reduceIte, outLeftSlotD, hSs0, hSψ] at hout ⊢
      rw [existsWitCheck_splitAt] at hout ⊢
      dsimp only at hout ⊢
      rw [hl.checkWitD_eq] at hout
      exact hout
    · simp only [↓reduceIte, outLeftSlotD, hSs0, hSψ, Bool.false_eq_true] at hout ⊢
      rw [existsWitCheck_splitAt] at hout ⊢
      dsimp only at hout ⊢
      rw [← hl.checkWitD_eq] at hout
      exact hout

/-- Helper: `S0Lift` / `S0Unlift` on right sequent side (`lift = true` for `s0LiftR`). -/
def extract_s0R {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {φ : SigmaB0Form} {ψ : SOFormula} (hl : S0Lift φ ψ) (lift : Bool)
    (ext : ViExtractor lvl L Γ ((if lift then ψ else .s0 φ) :: Δ)) :
    ViExtractor lvl L Γ ((if lift then .s0 φ else ψ) :: Δ) where
  fn := ext.fn
  poly := ext.poly
  sound := by
    intro u rawIn hLen hIn
    obtain ⟨_, hPψ⟩ := hl.slot_eq lvl
    have hIn' : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
        (inSlotsD lvl Γ ((if lift then ψ else .s0 φ) :: Δ)) rawIn = true := by
      have hPs0 : isStrictPiD lvl (.s0 φ) = false := by simp [isStrictPiD]
      dsimp only [inSlotsD] at hIn ⊢
      cases lift <;> simpa [List.filterMap_cons, inRightSlotD, hPψ, hPs0] using hIn
    have hout := ext.sound u rawIn hLen hIn'
    have hPs0 : isStrictPiD lvl (.s0 φ) = false := by simp [isStrictPiD]
    dsimp only [outSlotsD] at hout ⊢
    simp only [List.filterMap_cons] at hout ⊢
    cases lift
    · simp only [Bool.false_eq_true, ↓reduceIte, outRightSlotD, hPs0, hPψ,
        List.cons_append] at hout ⊢
      dsimp only [ExistsWitCheck] at hout ⊢
      rw [existsWitCheckFrom_cons] at hout ⊢
      dsimp only at hout ⊢
      rw [hl.checkWitD_eq] at hout
      exact hout
    · simp only [↓reduceIte, outRightSlotD, hPs0, hPψ, Bool.false_eq_true,
        List.cons_append] at hout ⊢
      dsimp only [ExistsWitCheck] at hout ⊢
      rw [existsWitCheckFrom_cons] at hout ⊢
      dsimp only at hout ⊢
      rw [← hl.checkWitD_eq] at hout
      exact hout

@[simp] private theorem isStrictSigmaD_neg (lvl : Nat) (φ : SOFormula) :
    isStrictSigmaD lvl (.neg φ) = isStrictPiD lvl φ := by
  simp [isStrictSigmaD, isStrictPiD, isSigmaB_neg, isPiB_neg]

@[simp] private theorem isStrictPiD_neg (lvl : Nat) (φ : SOFormula) :
    isStrictPiD lvl (.neg φ) = isStrictSigmaD lvl φ := by
  simp [isStrictSigmaD, isStrictPiD, isSigmaB_neg, isPiB_neg]

private theorem checkWitD_neg (lvl : Nat) (pol : Bool) (ρ : Nat → Nat) (σ : Nat → Word)
    (φ : SOFormula) (w : Word) :
    checkWitD lvl pol ρ σ (.neg φ) w = checkWitD lvl (!pol) ρ σ φ w := by
  rw [checkWitD.eq_def, checkWitD.eq_def]
  simp only [isDeltaB_neg]
  by_cases hD : IsDeltaB (lvl + 1) φ = true
  · simp only [hD, ↓reduceIte]
    have hneg : evalSOBool ρ σ (.neg φ) = !(evalSOBool ρ σ φ) := by
      by_cases hs : satSO ρ σ φ
      · have h1 : evalSOBool ρ σ φ = true := (evalSOBool_iff_satSO _ ρ σ).mpr hs
        have h2 : evalSOBool ρ σ (.neg φ) = false :=
          Bool.eq_false_iff.mpr fun h => ((evalSOBool_iff_satSO _ ρ σ).mp h) hs
        rw [h1, h2]; rfl
      · have h1 : evalSOBool ρ σ φ = false :=
          Bool.eq_false_iff.mpr fun h => hs ((evalSOBool_iff_satSO _ ρ σ).mp h)
        have h2 : evalSOBool ρ σ (.neg φ) = true := (evalSOBool_iff_satSO _ ρ σ).mpr hs
        rw [h1, h2]; rfl
    cases pol <;> simp [hneg]
  · have hDf : IsDeltaB (lvl + 1) φ = false := Bool.eq_false_iff.mpr hD
    simp only [hDf, Bool.false_eq_true, ↓reduceIte]
    symm
    rw [checkWitD.eq_def]
    simp only [hDf, Bool.false_eq_true, ↓reduceIte]

/-- Helper: left negation (`neg φ :: Γ ⊢ Δ` from `Γ ⊢ φ :: Δ`). -/
def extract_negL {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (ext : ViExtractor lvl L Γ (φ :: Δ)) :
    ViExtractor lvl L (.neg φ :: Γ) Δ where
  fn :=
    if isStrictPiD lvl φ then
      let glen := (Γ.filterMap (inLeftSlotD lvl)).length
      fun p => ext.fn (pairWord (fstWord p) (insertAtSlot glen (getSlot 0 (sndWord p)) (sndWord (sndWord p))))
    else
      let dlen := (Δ.filterMap (outRightSlotD lvl)).length
      fun p =>
        let wp := ext.fn p
        insertAtSlot dlen (getSlot 0 wp) (removeAtSlot 0 wp)
  poly := by
    dsimp only
    split_ifs
    · exact inBM_FP_SigmaP_comp ext.poly
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair core_fst (core_insertAtSlot _ (core_getSlot 0 core_snd) (core_snd_of core_snd))))
    · exact inBM_FP_SigmaP_insertAtSlot _
        (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 0 core_id)) ext.poly)
        (inBM_FP_SigmaP_removeAtSlot 0 ext.poly)
  sound := by
    intro u rawIn hLen hIn
    dsimp only
    by_cases hP : isStrictPiD lvl φ = true
    · simp only [hP, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
      have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (φ :: Δ))
          (insertAtSlot (Γ.filterMap (inLeftSlotD lvl)).length (getSlot 0 rawIn) (sndWord rawIn)) =
          true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, isStrictSigmaD_neg, inRightSlotD, hP,
          ↓reduceIte, List.cons_append] at hIn ⊢
        have h0 := hIn
        dsimp only [AllWitCheck] at h0
        rw [allWitCheckFrom_cons, allWitCheckFrom_shift, Bool.and_eq_true] at h0
        rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
        dsimp only
        rw [checkWitD_neg] at h0
        exact h0
      have hout := ext.sound u _ hLen hinPrem
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outLeftSlotD, isStrictSigmaD_neg, outRightSlotD, hP,
        ↓reduceIte] at hout ⊢
      exact hout
    · have hPf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hP
      simp only [hPf, Bool.false_eq_true, ↓reduceIte]
      have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (φ :: Δ)) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, isStrictSigmaD_neg, inRightSlotD, hPf,
          Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hout := ext.sound u rawIn hLen hinPrem
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outLeftSlotD, isStrictSigmaD_neg, outRightSlotD, hPf,
        Bool.false_eq_true, ↓reduceIte, List.cons_append] at hout ⊢
      rw [existsWitCheck_insertAtSlot, checkWitD_neg]
      have hsplit := existsWitCheck_splitAt lvl (numEnvOf u) (strEnvOf u) []
        (Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl))
        (true, φ) (ext.fn (pairWord u rawIn))
      simp only [List.nil_append, List.length_nil] at hsplit
      rw [hsplit] at hout
      exact hout

/-- Helper: right negation (`Γ ⊢ neg φ :: Δ` from `φ :: Γ ⊢ Δ`). -/
def extract_negR {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (ext : ViExtractor lvl L (φ :: Γ) Δ) :
    ViExtractor lvl L Γ (.neg φ :: Δ) where
  fn :=
    if isStrictSigmaD lvl φ then
      let glen := (Γ.filterMap (inLeftSlotD lvl)).length
      fun p => ext.fn (pairWord (fstWord p)
        (pairWord (getSlot glen (sndWord p)) (removeAtSlot glen (sndWord p))))
    else
      let dlen := (Δ.filterMap (outRightSlotD lvl)).length
      fun p =>
        let wp := ext.fn p
        pairWord (getSlot dlen wp) (removeAtSlot dlen wp)
  poly := by
    dsimp only
    split_ifs
    · exact inBM_FP_SigmaP_comp ext.poly
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair core_fst (core_pair (core_getSlot _ core_snd) (core_removeAtSlot _ core_snd))))
    · exact inBM_FP_SigmaP_pair
        (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot _ core_id)) ext.poly)
        (inBM_FP_SigmaP_removeAtSlot _ ext.poly)
  sound := by
    intro u rawIn hLen hIn
    dsimp only
    by_cases hS : isStrictSigmaD lvl φ = true
    · simp only [hS, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
      have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (φ :: Γ) Δ)
          (pairWord (getSlot (Γ.filterMap (inLeftSlotD lvl)).length rawIn)
            (removeAtSlot (Γ.filterMap (inLeftSlotD lvl)).length rawIn)) = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inRightSlotD, isStrictPiD_neg, inLeftSlotD, hS,
          ↓reduceIte, List.cons_append] at hIn ⊢
        have hsplit : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
            (Γ.filterMap (inLeftSlotD lvl) ++ (false, .neg φ) :: Δ.filterMap (inRightSlotD lvl))
            rawIn =
            (checkWitD lvl true (numEnvOf u) (strEnvOf u) φ
              (getSlot (Γ.filterMap (inLeftSlotD lvl)).length rawIn) &&
             AllWitCheck lvl (numEnvOf u) (strEnvOf u)
              (Γ.filterMap (inLeftSlotD lvl) ++ Δ.filterMap (inRightSlotD lvl))
              (removeAtSlot (Γ.filterMap (inLeftSlotD lvl)).length rawIn)) := by
          dsimp only [removeAtSlot]
          rw [allWitCheck_append, allWitCheck_append, dropSlots_packAppend]
          have h1 : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
              ((false, .neg φ) :: Δ.filterMap (inRightSlotD lvl))
              (dropSlots (Γ.filterMap (inLeftSlotD lvl)).length rawIn) =
              (checkWitD lvl true (numEnvOf u) (strEnvOf u) φ
                (getSlot (Γ.filterMap (inLeftSlotD lvl)).length rawIn) &&
               AllWitCheck lvl (numEnvOf u) (strEnvOf u) (Δ.filterMap (inRightSlotD lvl))
                (dropSlots ((Γ.filterMap (inLeftSlotD lvl)).length + 1) rawIn)) := by
            dsimp only [AllWitCheck]
            rw [allWitCheckFrom_cons, getSlot_dropSlots, Nat.add_zero, allWitCheckFrom_shift,
              dropSlots_succ_eq_snd, checkWitD_neg]
            rfl
          have h2 : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (Γ.filterMap (inLeftSlotD lvl))
              (packAppend (Γ.filterMap (inLeftSlotD lvl)).length rawIn
                (dropSlots ((Γ.filterMap (inLeftSlotD lvl)).length + 1) rawIn)) =
              AllWitCheck lvl (numEnvOf u) (strEnvOf u) (Γ.filterMap (inLeftSlotD lvl)) rawIn :=
            allWitCheck_packAppend_prefix lvl (numEnvOf u) (strEnvOf u)
              (Γ.filterMap (inLeftSlotD lvl)) rawIn _
          rw [h1, h2]; ac_rfl
        rw [hsplit, Bool.and_eq_true] at hIn
        dsimp only [AllWitCheck]
        rw [allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord,
          Bool.and_eq_true]
        exact hIn
      have hout := ext.sound u _ hLen hinPrem
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outRightSlotD, isStrictPiD_neg, outLeftSlotD, hS,
        ↓reduceIte] at hout ⊢
      exact hout
    · have hSf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hS
      simp only [hSf, Bool.false_eq_true, ↓reduceIte]
      have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (φ :: Γ) Δ) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inRightSlotD, isStrictPiD_neg, inLeftSlotD, hSf,
          Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hout := ext.sound u rawIn hLen hinPrem
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outRightSlotD, isStrictPiD_neg, outLeftSlotD, hSf,
        Bool.false_eq_true, ↓reduceIte, List.cons_append] at hout ⊢
      rw [existsWitCheck_splitAt] at hout
      dsimp only [ExistsWitCheck]
      rw [existsWitCheckFrom_cons, getSlot_zero_pairWord, existsWitCheckFrom_shift, sndWord_pairWord,
        checkWitD_neg]
      exact hout

private theorem strictSigma_and_false_children {lvl : Nat} {a b : SOFormula}
    (h : IsSigmaOrPiB (lvl + 1) (.and a b) = true) (hS : isStrictSigmaD lvl (.and a b) = false) :
    isStrictSigmaD lvl a = false ∧ isStrictSigmaD lvl b = false := by
  simp only [IsSigmaOrPiB, isSigmaB_succ_and, isPiB_succ_and, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [isStrictSigmaD, isSigmaB_succ_and, isPiB_succ_and, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at hS
  have hP : IsPiB (lvl + 1) a = true ∧ IsPiB (lvl + 1) b = true := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases hS with hf | hpi
      · simp [ha, hb] at hf
      · simpa [Bool.and_eq_true] using hpi
    · exact ⟨ha, hb⟩
  exact ⟨by simp [isStrictSigmaD, hP.1], by simp [isStrictSigmaD, hP.2]⟩

private theorem strictPi_or_false_children {lvl : Nat} {a b : SOFormula}
    (h : IsSigmaOrPiB (lvl + 1) (.or a b) = true) (hP : isStrictPiD lvl (.or a b) = false) :
    isStrictPiD lvl a = false ∧ isStrictPiD lvl b = false := by
  simp only [IsSigmaOrPiB, isSigmaB_succ_or, isPiB_succ_or, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [isStrictPiD, isSigmaB_succ_or, isPiB_succ_or, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at hP
  have hS : IsSigmaB (lvl + 1) a = true ∧ IsSigmaB (lvl + 1) b = true := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha, hb⟩
    · rcases hP with hf | hsi
      · simp [ha, hb] at hf
      · simpa [Bool.and_eq_true] using hsi
  exact ⟨by simp [isStrictPiD, hS.1], by simp [isStrictPiD, hS.2]⟩

private theorem strictPi_imp_false_children {lvl : Nat} {a b : SOFormula}
    (h : IsSigmaOrPiB (lvl + 1) (.imp a b) = true) (hP : isStrictPiD lvl (.imp a b) = false) :
    isStrictSigmaD lvl a = false ∧ isStrictPiD lvl b = false := by
  simp only [IsSigmaOrPiB, isSigmaB_succ_imp, isPiB_succ_imp, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [isStrictPiD, isSigmaB_succ_imp, isPiB_succ_imp, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at hP
  have hS : IsPiB (lvl + 1) a = true ∧ IsSigmaB (lvl + 1) b = true := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha, hb⟩
    · rcases hP with hf | hsi
      · simp [ha, hb] at hf
      · simpa [Bool.and_eq_true] using hsi
  exact ⟨by simp [isStrictSigmaD, hS.1], by simp [isStrictPiD, hS.2]⟩

/-- Helper: read slot `k + m` past `packAppend k a b`. -/
@[simp] theorem getSlot_packAppend_add : ∀ (k m : Nat) (a b : Word),
    getSlot (k + m) (packAppend k a b) = getSlot m b
  | 0, _, _, _ => by simp [packAppend]
  | k + 1, m, a, b => by
      dsimp only [packAppend]
      rw [show k + 1 + m = (k + m) + 1 by omega, getSlot_succ_pairWord]
      exact getSlot_packAppend_add k m (sndWord a) b

/-- Helper: read slot `k` past `packAppend k a b` equals `getSlot 0 b`. -/
@[simp] theorem getSlot_packAppend_self (k : Nat) (a b : Word) :
    getSlot k (packAppend k a b) = getSlot 0 b := by
  simpa using getSlot_packAppend_add k 0 a b

/-- Helper: checking `.and a b` (`false`) on tagged left/right counterexample `w`. -/
private theorem checkWitD_and_false_choice {lvl : Nat} {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : SOFormula} {wa wb : Word}
    (hDf : IsDeltaB (lvl + 1) (.and a b) = false)
    (hor : checkWitD lvl false ρ σ a wa = true ∨ checkWitD lvl false ρ σ b wb = true) :
    checkWitD lvl false ρ σ (.and a b)
      (if checkWitD lvl false ρ σ a wa then pairWord [false] wa else pairWord [true] wb) = true := by
  rw [checkWitD.eq_def]
  simp only [hDf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
  by_cases ha : checkWitD lvl false ρ σ a wa = true
  · left
    simp only [ha, ↓reduceIte, sndWord_pairWord, decide_true, true_and]
  · have haf : checkWitD lvl false ρ σ a wa = false := Bool.eq_false_iff.mpr ha
    have hb : checkWitD lvl false ρ σ b wb = true := hor.elim (fun h => absurd h ha) id
    right
    simp only [haf, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord, decide_true, true_and, hb]

/-- Helper: remove slot `k` cleanly when slot `k` fails to match. -/
private theorem existsWitCheck_dropIfInvalid (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (s : Bool × SOFormula) (w : Word)
    (hs : checkWitD lvl s.1 ρ σ s.2 (getSlot xs.length w) = false)
    (h : ExistsWitCheck lvl ρ σ (xs ++ s :: ys) w = true) :
    ExistsWitCheck lvl ρ σ (xs ++ ys) (removeAtSlot xs.length w) = true := by
  rw [existsWitCheck_splitAt, hs, Bool.false_or] at h
  exact h

/-- Helper: left conjunction (`and a b :: Γ ⊢ Δ` from `a :: b :: Γ ⊢ Δ`). -/
def extract_andL {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SOFormula) (hab : IsSigmaOrPiB (lvl + 1) (.and a b) = true)
    (ext : ViExtractor lvl L (a :: b :: Γ) Δ) :
    ViExtractor lvl L (.and a b :: Γ) Δ where
  fn :=
    let dlen := (Δ.filterMap (outRightSlotD lvl)).length
    if isStrictSigmaD lvl (.and a b) then
      fun p =>
        let w0 := getSlot 0 (sndWord p)
        let rem0 := sndWord (sndWord p)
        let rawB := if isStrictSigmaD lvl b then pairWord (sndWord w0) rem0 else rem0
        let rawA := if isStrictSigmaD lvl a then pairWord (fstWord w0) rawB else rawB
        let wp := ext.fn (pairWord (fstWord p) rawA)
        let wp1 := if isStrictSigmaD lvl a then wp else removeAtSlot dlen wp
        if isStrictSigmaD lvl b then wp1 else removeAtSlot dlen wp1
    else
      fun p =>
        let wp := ext.fn p
        let u := fstWord p
        let wa := getSlot dlen wp
        let wb := getSlot (dlen + 1) wp
        let wAnd :=
          if IsDeltaB (lvl + 1) (.and a b) then []
          else if checkWitD lvl false (numEnvOf u) (strEnvOf u) a wa then pairWord [false] wa
          else pairWord [true] wb
        insertAtSlot dlen wAnd (removeAtSlot dlen (removeAtSlot dlen wp))
  poly := by
    dsimp only
    let dlen := (Δ.filterMap (outRightSlotD lvl)).length
    by_cases hS : isStrictSigmaD lvl (.and a b) = true
    · simp only [hS, ↓reduceIte]
      by_cases hA : isStrictSigmaD lvl a = true <;> by_cases hB : isStrictSigmaD lvl b = true <;>
        simp only [hA, hB, Bool.false_eq_true, ↓reduceIte]
      · exact inBM_FP_SigmaP_comp ext.poly (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst
          (core_pair (core_fst_of (core_getSlot 0 core_snd))
            (core_pair (core_snd_of (core_getSlot 0 core_snd)) (core_snd_of core_snd)))))
      · exact inBM_FP_SigmaP_removeAtSlot dlen (inBM_FP_SigmaP_comp ext.poly
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst
            (core_pair (core_fst_of (core_getSlot 0 core_snd)) (core_snd_of core_snd)))))
      · exact inBM_FP_SigmaP_removeAtSlot dlen (inBM_FP_SigmaP_comp ext.poly
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst
            (core_pair (core_snd_of (core_getSlot 0 core_snd)) (core_snd_of core_snd)))))
      · exact inBM_FP_SigmaP_removeAtSlot dlen (inBM_FP_SigmaP_removeAtSlot dlen
          (inBM_FP_SigmaP_comp ext.poly
            (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst (core_snd_of core_snd)))))
    · have hSf : isStrictSigmaD lvl (.and a b) = false := Bool.eq_false_iff.mpr hS
      simp only [hSf, Bool.false_eq_true, ↓reduceIte]
      by_cases hD : IsDeltaB (lvl + 1) (.and a b) = true
      · simp only [hD, ↓reduceIte]
        exact inBM_FP_SigmaP_insertAtSlot dlen (inBM_FP_SigmaP_const [])
          (inBM_FP_SigmaP_removeAtSlot dlen (inBM_FP_SigmaP_removeAtSlot dlen ext.poly))
      · have hDf : IsDeltaB (lvl + 1) (.and a b) = false := Bool.eq_false_iff.mpr hD
        simp only [hDf, Bool.false_eq_true, ↓reduceIte]
        have hchk : InBM_FP_SigmaP lvl (fun p =>
            [checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a
              (getSlot dlen (ext.fn p))]) :=
          (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a false)
            (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
              (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot dlen core_id))
                ext.poly))).of_eq fun _ => by simp
        have hwAnd := inBM_FP_SigmaP_ite hchk
          (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [false])
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot dlen core_id)) ext.poly))
          (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [true])
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot (dlen + 1) core_id)) ext.poly))
        exact inBM_FP_SigmaP_insertAtSlot dlen hwAnd
          (inBM_FP_SigmaP_removeAtSlot dlen (inBM_FP_SigmaP_removeAtSlot dlen ext.poly))
  sound := by
    intro u rawIn hLen hIn
    dsimp only
    by_cases hS : isStrictSigmaD lvl (.and a b) = true
    · simp only [hS, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
      have hDab : IsDeltaB (lvl + 1) (.and a b) = false := by
        simp only [isStrictSigmaD, Bool.and_eq_true, Bool.not_eq_true'] at hS
        simp [IsDeltaB, hS.2]
      dsimp only [inSlotsD] at hIn
      simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn
      have h0 := hIn
      dsimp only [AllWitCheck] at h0
      rw [allWitCheckFrom_cons, allWitCheckFrom_shift, Bool.and_eq_true] at h0
      have hw0 := h0.1
      rw [checkWitD.eq_def] at hw0
      simp only [hDab, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hw0
      have haT : checkWitD lvl true (numEnvOf u) (strEnvOf u) a (fstWord (getSlot 0 rawIn)) = true :=
        hw0.1.2
      have hbT : checkWitD lvl true (numEnvOf u) (strEnvOf u) b (sndWord (getSlot 0 rawIn)) = true :=
        hw0.2
      have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (a :: b :: Γ) Δ)
          (let w0 := getSlot 0 rawIn
           let rem0 := sndWord rawIn
           let rawB := if isStrictSigmaD lvl b then pairWord (sndWord w0) rem0 else rem0
           if isStrictSigmaD lvl a then pairWord (fstWord w0) rawB else rawB) = true := by
        dsimp only [inSlotsD]
        simp only [List.filterMap_cons, inLeftSlotD]
        by_cases hA : isStrictSigmaD lvl a = true <;> by_cases hB : isStrictSigmaD lvl b = true
        · simp only [hA, hB, ↓reduceIte, List.cons_append]
          dsimp only [AllWitCheck]
          rw [allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord,
            allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord,
            Bool.and_eq_true, Bool.and_eq_true]
          exact ⟨haT, hbT, h0.2⟩
        · have hBf : isStrictSigmaD lvl b = false := Bool.eq_false_iff.mpr hB
          simp only [hA, hBf, Bool.false_eq_true, ↓reduceIte, List.cons_append]
          dsimp only [AllWitCheck]
          rw [allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord,
            Bool.and_eq_true]
          exact ⟨haT, h0.2⟩
        · have hAf : isStrictSigmaD lvl a = false := Bool.eq_false_iff.mpr hA
          simp only [hAf, hB, Bool.false_eq_true, ↓reduceIte, List.cons_append]
          dsimp only [AllWitCheck]
          rw [allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord,
            Bool.and_eq_true]
          exact ⟨hbT, h0.2⟩
        · have hAf : isStrictSigmaD lvl a = false := Bool.eq_false_iff.mpr hA
          have hBf : isStrictSigmaD lvl b = false := Bool.eq_false_iff.mpr hB
          simp only [hAf, hBf, Bool.false_eq_true, ↓reduceIte]
          exact h0.2
      have hout := ext.sound u _ hLen hinPrem
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outLeftSlotD, hS, ↓reduceIte] at hout ⊢
      by_cases hA : isStrictSigmaD lvl a = true <;> by_cases hB : isStrictSigmaD lvl b = true
      · simp only [hA, hB, ↓reduceIte] at hout ⊢
        exact hout
      · have hBf : isStrictSigmaD lvl b = false := Bool.eq_false_iff.mpr hB
        simp only [hA, hBf, Bool.false_eq_true, ↓reduceIte] at hout ⊢
        exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
          (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl)) (false, b) _
          (checkWitD_contra_false hbT) hout
      · have hAf : isStrictSigmaD lvl a = false := Bool.eq_false_iff.mpr hA
        simp only [hAf, hB, Bool.false_eq_true, ↓reduceIte] at hout ⊢
        exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
          (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl)) (false, a) _
          (checkWitD_contra_false haT) hout
      · have hAf : isStrictSigmaD lvl a = false := Bool.eq_false_iff.mpr hA
        have hBf : isStrictSigmaD lvl b = false := Bool.eq_false_iff.mpr hB
        simp only [hAf, hBf, Bool.false_eq_true, ↓reduceIte] at hout ⊢
        have hout1 := existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
          (Δ.filterMap (outRightSlotD lvl)) ((false, b) :: Γ.filterMap (outLeftSlotD lvl))
          (false, a) _ (checkWitD_contra_false haT) hout
        exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
          (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
          (false, b) _ (checkWitD_contra_false hbT) hout1
    · have hSf : isStrictSigmaD lvl (.and a b) = false := Bool.eq_false_iff.mpr hS
      obtain ⟨hAf, hBf⟩ := strictSigma_and_false_children hab hSf
      simp only [hSf, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord]
      have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (a :: b :: Γ) Δ) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, hSf, hAf, hBf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hout := ext.sound u rawIn hLen hinPrem
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outLeftSlotD, hSf, hAf, hBf, Bool.false_eq_true, ↓reduceIte] at hout ⊢
      set dlen := (Δ.filterMap (outRightSlotD lvl)).length
      set wp := ext.fn (pairWord u rawIn)
      rw [existsWitCheck_insertAtSlot, Bool.or_eq_true]
      by_cases hca : checkWitD lvl false (numEnvOf u) (strEnvOf u) a (getSlot dlen wp) = true
      · left
        have hnsa : ¬ satSO (numEnvOf u) (strEnvOf u) a := checkWitD_sound lvl a false _ _ _ hca
        by_cases hD : IsDeltaB (lvl + 1) (.and a b) = true
        · simp only [hD, ↓reduceIte]
          rw [checkWitD.eq_def]
          simp only [hD, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and, Bool.not_eq_true']
          exact Bool.eq_false_iff.mpr fun ht => hnsa ((evalSOBool_iff_satSO (.and a b) _ _).mp ht).1
        · have hDf : IsDeltaB (lvl + 1) (.and a b) = false := Bool.eq_false_iff.mpr hD
          simp only [hDf, Bool.false_eq_true, ↓reduceIte]
          exact checkWitD_and_false_choice hDf (Or.inl hca)
      · have hcaf : checkWitD lvl false (numEnvOf u) (strEnvOf u) a (getSlot dlen wp) = false :=
          Bool.eq_false_iff.mpr hca
        have hout1 := existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
          (Δ.filterMap (outRightSlotD lvl)) ((false, b) :: Γ.filterMap (outLeftSlotD lvl))
          (false, a) wp hcaf hout
        by_cases hcb : checkWitD lvl false (numEnvOf u) (strEnvOf u) b (getSlot (dlen + 1) wp) = true
        · left
          have hnsb : ¬ satSO (numEnvOf u) (strEnvOf u) b := checkWitD_sound lvl b false _ _ _ hcb
          by_cases hD : IsDeltaB (lvl + 1) (.and a b) = true
          · simp only [hD, ↓reduceIte]
            rw [checkWitD.eq_def]
            simp only [hD, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and, Bool.not_eq_true']
            exact Bool.eq_false_iff.mpr fun ht => hnsb ((evalSOBool_iff_satSO (.and a b) _ _).mp ht).2
          · have hDf : IsDeltaB (lvl + 1) (.and a b) = false := Bool.eq_false_iff.mpr hD
            simp only [hDf, Bool.false_eq_true, ↓reduceIte]
            exact checkWitD_and_false_choice hDf (Or.inr hcb)
        · have hcbf : checkWitD lvl false (numEnvOf u) (strEnvOf u) b (getSlot (dlen + 1) wp) = false :=
            Bool.eq_false_iff.mpr hcb
          have hcb' : checkWitD lvl false (numEnvOf u) (strEnvOf u) b
              (getSlot dlen (removeAtSlot dlen wp)) = false := by
            dsimp only [removeAtSlot]
            rw [getSlot_packAppend_self, getSlot_dropSlots]
            exact hcbf
          right
          exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
            (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
            (false, b) (removeAtSlot dlen wp) hcb' hout1

/-- Evaluating `AllWitCheck` on `xs ++ s :: ys` decomposes into slot `xs.length` and `removeAtSlot`. -/
theorem allWitCheck_splitAt (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (s : Bool × SOFormula) (w : Word) :
    AllWitCheck lvl ρ σ (xs ++ s :: ys) w =
      (checkWitD lvl s.1 ρ σ s.2 (getSlot xs.length w) &&
       AllWitCheck lvl ρ σ (xs ++ ys) (removeAtSlot xs.length w)) := by
  dsimp only [removeAtSlot]
  rw [allWitCheck_append, allWitCheck_packAppend]
  have h1 : AllWitCheck lvl ρ σ (s :: ys) (dropSlots xs.length w) =
      (checkWitD lvl s.1 ρ σ s.2 (getSlot xs.length w) &&
       AllWitCheck lvl ρ σ ys (dropSlots (xs.length + 1) w)) := by
    dsimp only [AllWitCheck]
    rw [allWitCheckFrom_cons, getSlot_dropSlots, Nat.add_zero, allWitCheckFrom_shift,
      dropSlots_succ_eq_snd]
  rw [h1]; ac_rfl

private theorem checkWitD_or_true_choice {lvl : Nat} {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : SOFormula} {wa wb : Word}
    (hDf : IsDeltaB (lvl + 1) (.or a b) = false)
    (hor : checkWitD lvl true ρ σ a wa = true ∨ checkWitD lvl true ρ σ b wb = true) :
    checkWitD lvl true ρ σ (.or a b)
      (if checkWitD lvl true ρ σ a wa then pairWord [false] wa else pairWord [true] wb) = true := by
  rw [checkWitD.eq_def]
  simp only [hDf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
  by_cases ha : checkWitD lvl true ρ σ a wa = true
  · left
    simp only [ha, ↓reduceIte, sndWord_pairWord, decide_true, true_and]
  · have haf : checkWitD lvl true ρ σ a wa = false := Bool.eq_false_iff.mpr ha
    have hb : checkWitD lvl true ρ σ b wb = true := hor.elim (fun h => absurd h ha) id
    right
    simp only [haf, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord, decide_true, true_and, hb]

private theorem checkWitD_imp_true_choice {lvl : Nat} {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : SOFormula} {wa wb : Word}
    (hDf : IsDeltaB (lvl + 1) (.imp a b) = false)
    (hor : checkWitD lvl false ρ σ a wa = true ∨ checkWitD lvl true ρ σ b wb = true) :
    checkWitD lvl true ρ σ (.imp a b)
      (if checkWitD lvl false ρ σ a wa then pairWord [false] wa else pairWord [true] wb) = true := by
  rw [checkWitD.eq_def]
  simp only [hDf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
  by_cases ha : checkWitD lvl false ρ σ a wa = true
  · left
    simp only [ha, ↓reduceIte, sndWord_pairWord, decide_true, true_and]
  · have haf : checkWitD lvl false ρ σ a wa = false := Bool.eq_false_iff.mpr ha
    have hb : checkWitD lvl true ρ σ b wb = true := hor.elim (fun h => absurd h ha) id
    right
    simp only [haf, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord, decide_true, true_and, hb]

/-- Helper: right disjunction (`Γ ⊢ or a b :: Δ` from `Γ ⊢ a :: b :: Δ`). -/
def extract_orR {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SOFormula) (hab : IsSigmaOrPiB (lvl + 1) (.or a b) = true)
    (ext : ViExtractor lvl L Γ (a :: b :: Δ)) :
    ViExtractor lvl L Γ (.or a b :: Δ) where
  fn :=
    let glen := (Γ.filterMap (inLeftSlotD lvl)).length
    if isStrictPiD lvl (.or a b) then
      fun p =>
        let w0 := getSlot glen (sndWord p)
        let rem0 := removeAtSlot glen (sndWord p)
        let rawB := if isStrictPiD lvl b then insertAtSlot glen (sndWord w0) rem0 else rem0
        let rawA := if isStrictPiD lvl a then insertAtSlot glen (fstWord w0) rawB else rawB
        let wp := ext.fn (pairWord (fstWord p) rawA)
        let wp1 := if isStrictPiD lvl a then wp else removeAtSlot 0 wp
        if isStrictPiD lvl b then wp1 else removeAtSlot 0 wp1
    else
      fun p =>
        let wp := ext.fn p
        let u := fstWord p
        let wa := getSlot 0 wp
        let wb := getSlot 1 wp
        let wOr :=
          if IsDeltaB (lvl + 1) (.or a b) then []
          else if checkWitD lvl true (numEnvOf u) (strEnvOf u) a wa then pairWord [false] wa
          else pairWord [true] wb
        pairWord wOr (removeAtSlot 0 (removeAtSlot 0 wp))
  poly := by
    dsimp only
    let glen := (Γ.filterMap (inLeftSlotD lvl)).length
    by_cases hP : isStrictPiD lvl (.or a b) = true
    · simp only [hP, ↓reduceIte]
      have hw0 : CorePolyTimeFn (fun p => getSlot glen (sndWord p)) := core_getSlot glen core_snd
      have hrem : CorePolyTimeFn (fun p => removeAtSlot glen (sndWord p)) :=
        core_removeAtSlot glen core_snd
      by_cases hA : isStrictPiD lvl a = true <;> by_cases hB : isStrictPiD lvl b = true <;>
        simp only [hA, hB, Bool.false_eq_true, ↓reduceIte]
      · exact inBM_FP_SigmaP_comp ext.poly (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst
          (core_insertAtSlot glen (core_fst_of hw0)
            (core_insertAtSlot glen (core_snd_of hw0) hrem))))
      · exact inBM_FP_SigmaP_removeAtSlot 0 (inBM_FP_SigmaP_comp ext.poly
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst
            (core_insertAtSlot glen (core_fst_of hw0) hrem))))
      · exact inBM_FP_SigmaP_removeAtSlot 0 (inBM_FP_SigmaP_comp ext.poly
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst
            (core_insertAtSlot glen (core_snd_of hw0) hrem))))
      · exact inBM_FP_SigmaP_removeAtSlot 0 (inBM_FP_SigmaP_removeAtSlot 0
          (inBM_FP_SigmaP_comp ext.poly (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst hrem))))
    · have hPf : isStrictPiD lvl (.or a b) = false := Bool.eq_false_iff.mpr hP
      simp only [hPf, Bool.false_eq_true, ↓reduceIte]
      by_cases hD : IsDeltaB (lvl + 1) (.or a b) = true
      · simp only [hD, ↓reduceIte]
        exact inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [])
          (inBM_FP_SigmaP_removeAtSlot 0 (inBM_FP_SigmaP_removeAtSlot 0 ext.poly))
      · have hDf : IsDeltaB (lvl + 1) (.or a b) = false := Bool.eq_false_iff.mpr hD
        simp only [hDf, Bool.false_eq_true, ↓reduceIte]
        have hchk : InBM_FP_SigmaP lvl (fun p =>
            [checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a
              (getSlot 0 (ext.fn p))]) :=
          (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a true)
            (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
              (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 0 core_id))
                ext.poly))).of_eq fun _ => by simp
        have hwOr := inBM_FP_SigmaP_ite hchk
          (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [false])
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 0 core_id)) ext.poly))
          (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [true])
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 1 core_id)) ext.poly))
        exact inBM_FP_SigmaP_pair hwOr
          (inBM_FP_SigmaP_removeAtSlot 0 (inBM_FP_SigmaP_removeAtSlot 0 ext.poly))
  sound := by
    intro u rawIn hLen hIn
    dsimp only
    by_cases hP : isStrictPiD lvl (.or a b) = true
    · simp only [hP, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
      have hDab : IsDeltaB (lvl + 1) (.or a b) = false := by
        simp only [isStrictPiD, Bool.and_eq_true, Bool.not_eq_true'] at hP
        simp [IsDeltaB, hP.2]
      dsimp only [inSlotsD] at hIn
      simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn
      rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
      have hw0 := hIn.1
      rw [checkWitD.eq_def] at hw0
      simp only [hDab, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hw0
      have haF : checkWitD lvl false (numEnvOf u) (strEnvOf u) a
          (fstWord (getSlot (Γ.filterMap (inLeftSlotD lvl)).length rawIn)) = true := hw0.1.2
      have hbF : checkWitD lvl false (numEnvOf u) (strEnvOf u) b
          (sndWord (getSlot (Γ.filterMap (inLeftSlotD lvl)).length rawIn)) = true := hw0.2
      set glen := (Γ.filterMap (inLeftSlotD lvl)).length
      set w0 := getSlot glen rawIn
      set rem0 := removeAtSlot glen rawIn
      have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (a :: b :: Δ))
          (let rawB := if isStrictPiD lvl b then insertAtSlot glen (sndWord w0) rem0 else rem0
           if isStrictPiD lvl a then insertAtSlot glen (fstWord w0) rawB else rawB) = true := by
        dsimp only [inSlotsD]
        simp only [List.filterMap_cons, inRightSlotD]
        by_cases hA : isStrictPiD lvl a = true <;> by_cases hB : isStrictPiD lvl b = true
        · simp only [hA, hB, ↓reduceIte]
          rw [allWitCheck_insertAtSlot, allWitCheck_insertAtSlot, Bool.and_eq_true, Bool.and_eq_true]
          exact ⟨haF, hbF, hIn.2⟩
        · have hBf : isStrictPiD lvl b = false := Bool.eq_false_iff.mpr hB
          simp only [hA, hBf, Bool.false_eq_true, ↓reduceIte]
          rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
          exact ⟨haF, hIn.2⟩
        · have hAf : isStrictPiD lvl a = false := Bool.eq_false_iff.mpr hA
          simp only [hAf, hB, Bool.false_eq_true, ↓reduceIte]
          rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
          exact ⟨hbF, hIn.2⟩
        · have hAf : isStrictPiD lvl a = false := Bool.eq_false_iff.mpr hA
          have hBf : isStrictPiD lvl b = false := Bool.eq_false_iff.mpr hB
          simp only [hAf, hBf, Bool.false_eq_true, ↓reduceIte]
          exact hIn.2
      have hout := ext.sound u _ hLen hinPrem
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outRightSlotD, hP, ↓reduceIte] at hout ⊢
      by_cases hA : isStrictPiD lvl a = true <;> by_cases hB : isStrictPiD lvl b = true
      · simp only [hA, hB, ↓reduceIte] at hout ⊢; exact hout
      · have hBf : isStrictPiD lvl b = false := Bool.eq_false_iff.mpr hB
        simp only [hA, hBf, Bool.false_eq_true, ↓reduceIte, List.cons_append] at hout ⊢
        simpa [List.nil_append] using existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
          (Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl)) (true, b) _
          (checkWitD_contra_true hbF) hout
      · have hAf : isStrictPiD lvl a = false := Bool.eq_false_iff.mpr hA
        simp only [hAf, hB, Bool.false_eq_true, ↓reduceIte, List.cons_append] at hout ⊢
        simpa [List.nil_append] using existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
          (Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl)) (true, a) _
          (checkWitD_contra_true haF) hout
      · have hAf : isStrictPiD lvl a = false := Bool.eq_false_iff.mpr hA
        have hBf : isStrictPiD lvl b = false := Bool.eq_false_iff.mpr hB
        simp only [hAf, hBf, Bool.false_eq_true, ↓reduceIte, List.cons_append] at hout ⊢
        have hout1 := existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
          ((true, b) :: Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl)) (true, a) _
          (checkWitD_contra_true haF) hout
        exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
          (Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl)) (true, b) _
          (checkWitD_contra_true hbF) hout1
    · have hPf : isStrictPiD lvl (.or a b) = false := Bool.eq_false_iff.mpr hP
      obtain ⟨hAf, hBf⟩ := strictPi_or_false_children hab hPf
      simp only [hPf, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord]
      have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (a :: b :: Δ)) rawIn =
          true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inRightSlotD, hPf, hAf, hBf, Bool.false_eq_true, ↓reduceIte]
          at hIn ⊢
        exact hIn
      have hout := ext.sound u rawIn hLen hinPrem
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outRightSlotD, hPf, hAf, hBf, Bool.false_eq_true, ↓reduceIte,
        List.cons_append] at hout ⊢
      set wp := ext.fn (pairWord u rawIn)
      dsimp only [ExistsWitCheck]
      rw [existsWitCheckFrom_cons, getSlot_zero_pairWord, existsWitCheckFrom_shift, sndWord_pairWord,
        Bool.or_eq_true]
      by_cases hca : checkWitD lvl true (numEnvOf u) (strEnvOf u) a (getSlot 0 wp) = true
      · left
        have hsa : satSO (numEnvOf u) (strEnvOf u) a := checkWitD_sound lvl a true _ _ _ hca
        by_cases hD : IsDeltaB (lvl + 1) (.or a b) = true
        · simp only [hD, ↓reduceIte]
          rw [checkWitD.eq_def]
          simp only [hD, ↓reduceIte, decide_true, Bool.true_and]
          exact (evalSOBool_iff_satSO (.or a b) _ _).mpr (Or.inl hsa)
        · have hDf : IsDeltaB (lvl + 1) (.or a b) = false := Bool.eq_false_iff.mpr hD
          simp only [hDf, Bool.false_eq_true, ↓reduceIte]
          exact checkWitD_or_true_choice hDf (Or.inl hca)
      · have hcaf : checkWitD lvl true (numEnvOf u) (strEnvOf u) a (getSlot 0 wp) = false :=
          Bool.eq_false_iff.mpr hca
        have hout1 := existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
          ((true, b) :: Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl))
          (true, a) wp hcaf hout
        by_cases hcb : checkWitD lvl true (numEnvOf u) (strEnvOf u) b (getSlot 1 wp) = true
        · left
          have hsb : satSO (numEnvOf u) (strEnvOf u) b := checkWitD_sound lvl b true _ _ _ hcb
          by_cases hD : IsDeltaB (lvl + 1) (.or a b) = true
          · simp only [hD, ↓reduceIte]
            rw [checkWitD.eq_def]
            simp only [hD, ↓reduceIte, decide_true, Bool.true_and]
            exact (evalSOBool_iff_satSO (.or a b) _ _).mpr (Or.inr hsb)
          · have hDf : IsDeltaB (lvl + 1) (.or a b) = false := Bool.eq_false_iff.mpr hD
            simp only [hDf, Bool.false_eq_true, ↓reduceIte]
            exact checkWitD_or_true_choice hDf (Or.inr hcb)
        · have hcbf : checkWitD lvl true (numEnvOf u) (strEnvOf u) b (getSlot 1 wp) = false :=
            Bool.eq_false_iff.mpr hcb
          have hcb' : checkWitD lvl true (numEnvOf u) (strEnvOf u) b
              (getSlot 0 (removeAtSlot 0 wp)) = false := by
            dsimp only [removeAtSlot]
            rw [getSlot_packAppend_self, getSlot_dropSlots]
            exact hcbf
          right
          exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
            (Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl))
            (true, b) (removeAtSlot 0 wp) hcb' hout1

/-- Helper: right implication (`Γ ⊢ imp a b :: Δ` from `a :: Γ ⊢ b :: Δ`). -/
def extract_impR {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SOFormula) (hab : IsSigmaOrPiB (lvl + 1) (.imp a b) = true)
    (ext : ViExtractor lvl L (a :: Γ) (b :: Δ)) :
    ViExtractor lvl L Γ (.imp a b :: Δ) where
  fn :=
    let glen := (Γ.filterMap (inLeftSlotD lvl)).length
    let dlen := (Δ.filterMap (outRightSlotD lvl)).length
    if isStrictPiD lvl (.imp a b) then
      fun p =>
        let w0 := getSlot glen (sndWord p)
        let rem0 := removeAtSlot glen (sndWord p)
        let rawB := if isStrictPiD lvl b then insertAtSlot glen (sndWord w0) rem0 else rem0
        let rawA := if isStrictSigmaD lvl a then pairWord (fstWord w0) rawB else rawB
        let wp := ext.fn (pairWord (fstWord p) rawA)
        let wp1 := if isStrictPiD lvl b then wp else removeAtSlot 0 wp
        if isStrictSigmaD lvl a then wp1 else removeAtSlot dlen wp1
    else
      fun p =>
        let wp := ext.fn p
        let u := fstWord p
        let wb := getSlot 0 wp
        let wa := getSlot (dlen + 1) wp
        let wImp :=
          if IsDeltaB (lvl + 1) (.imp a b) then []
          else if checkWitD lvl false (numEnvOf u) (strEnvOf u) a wa then pairWord [false] wa
          else pairWord [true] wb
        pairWord wImp (removeAtSlot dlen (removeAtSlot 0 wp))
  poly := by
    dsimp only
    let glen := (Γ.filterMap (inLeftSlotD lvl)).length
    let dlen := (Δ.filterMap (outRightSlotD lvl)).length
    by_cases hP : isStrictPiD lvl (.imp a b) = true
    · simp only [hP, ↓reduceIte]
      have hw0 : CorePolyTimeFn (fun p => getSlot glen (sndWord p)) := core_getSlot glen core_snd
      have hrem : CorePolyTimeFn (fun p => removeAtSlot glen (sndWord p)) :=
        core_removeAtSlot glen core_snd
      by_cases hA : isStrictSigmaD lvl a = true <;> by_cases hB : isStrictPiD lvl b = true <;>
        simp only [hA, hB, Bool.false_eq_true, ↓reduceIte]
      · exact inBM_FP_SigmaP_comp ext.poly (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst
          (core_pair (core_fst_of hw0) (core_insertAtSlot glen (core_snd_of hw0) hrem))))
      · exact inBM_FP_SigmaP_removeAtSlot 0 (inBM_FP_SigmaP_comp ext.poly
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst (core_pair (core_fst_of hw0) hrem))))
      · exact inBM_FP_SigmaP_removeAtSlot dlen (inBM_FP_SigmaP_comp ext.poly
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst
            (core_insertAtSlot glen (core_snd_of hw0) hrem))))
      · exact inBM_FP_SigmaP_removeAtSlot dlen (inBM_FP_SigmaP_removeAtSlot 0
          (inBM_FP_SigmaP_comp ext.poly (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst hrem))))
    · have hPf : isStrictPiD lvl (.imp a b) = false := Bool.eq_false_iff.mpr hP
      simp only [hPf, Bool.false_eq_true, ↓reduceIte]
      by_cases hD : IsDeltaB (lvl + 1) (.imp a b) = true
      · simp only [hD, ↓reduceIte]
        exact inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [])
          (inBM_FP_SigmaP_removeAtSlot dlen (inBM_FP_SigmaP_removeAtSlot 0 ext.poly))
      · have hDf : IsDeltaB (lvl + 1) (.imp a b) = false := Bool.eq_false_iff.mpr hD
        simp only [hDf, Bool.false_eq_true, ↓reduceIte]
        have hchk : InBM_FP_SigmaP lvl (fun p =>
            [checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a
              (getSlot (dlen + 1) (ext.fn p))]) :=
          (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a false)
            (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
              (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot (dlen + 1) core_id))
                ext.poly))).of_eq fun _ => by simp
        have hwImp := inBM_FP_SigmaP_ite hchk
          (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [false])
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot (dlen + 1) core_id))
              ext.poly))
          (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [true])
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 0 core_id)) ext.poly))
        exact inBM_FP_SigmaP_pair hwImp
          (inBM_FP_SigmaP_removeAtSlot dlen (inBM_FP_SigmaP_removeAtSlot 0 ext.poly))
  sound := by
    intro u rawIn hLen hIn
    dsimp only
    by_cases hP : isStrictPiD lvl (.imp a b) = true
    · simp only [hP, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
      have hDab : IsDeltaB (lvl + 1) (.imp a b) = false := by
        simp only [isStrictPiD, Bool.and_eq_true, Bool.not_eq_true'] at hP
        simp [IsDeltaB, hP.2]
      dsimp only [inSlotsD] at hIn
      simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn
      rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
      have hw0 := hIn.1
      rw [checkWitD.eq_def] at hw0
      simp only [hDab, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hw0
      have haT : checkWitD lvl true (numEnvOf u) (strEnvOf u) a
          (fstWord (getSlot (Γ.filterMap (inLeftSlotD lvl)).length rawIn)) = true := hw0.1.2
      have hbF : checkWitD lvl false (numEnvOf u) (strEnvOf u) b
          (sndWord (getSlot (Γ.filterMap (inLeftSlotD lvl)).length rawIn)) = true := hw0.2
      set glen := (Γ.filterMap (inLeftSlotD lvl)).length
      set w0 := getSlot glen rawIn
      set rem0 := removeAtSlot glen rawIn
      have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (a :: Γ) (b :: Δ))
          (let rawB := if isStrictPiD lvl b then insertAtSlot glen (sndWord w0) rem0 else rem0
           if isStrictSigmaD lvl a then pairWord (fstWord w0) rawB else rawB) = true := by
        dsimp only [inSlotsD]
        simp only [List.filterMap_cons, inLeftSlotD, inRightSlotD]
        by_cases hA : isStrictSigmaD lvl a = true <;> by_cases hB : isStrictPiD lvl b = true
        · simp only [hA, hB, ↓reduceIte, List.cons_append]
          dsimp only [AllWitCheck]
          rw [allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord,
            Bool.and_eq_true]
          refine ⟨haT, ?_⟩
          change AllWitCheck lvl (numEnvOf u) (strEnvOf u) _ _ = true
          rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
          exact ⟨hbF, hIn.2⟩
        · have hBf : isStrictPiD lvl b = false := Bool.eq_false_iff.mpr hB
          simp only [hA, hBf, Bool.false_eq_true, ↓reduceIte, List.cons_append]
          dsimp only [AllWitCheck]
          rw [allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord,
            Bool.and_eq_true]
          exact ⟨haT, hIn.2⟩
        · have hAf : isStrictSigmaD lvl a = false := Bool.eq_false_iff.mpr hA
          simp only [hAf, hB, Bool.false_eq_true, ↓reduceIte]
          rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
          exact ⟨hbF, hIn.2⟩
        · have hAf : isStrictSigmaD lvl a = false := Bool.eq_false_iff.mpr hA
          have hBf : isStrictPiD lvl b = false := Bool.eq_false_iff.mpr hB
          simp only [hAf, hBf, Bool.false_eq_true, ↓reduceIte]
          exact hIn.2
      have hout := ext.sound u _ hLen hinPrem
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outRightSlotD, outLeftSlotD, hP, ↓reduceIte] at hout ⊢
      by_cases hA : isStrictSigmaD lvl a = true <;> by_cases hB : isStrictPiD lvl b = true
      · simp only [hA, hB, ↓reduceIte] at hout ⊢; exact hout
      · have hBf : isStrictPiD lvl b = false := Bool.eq_false_iff.mpr hB
        simp only [hA, hBf, Bool.false_eq_true, ↓reduceIte, List.cons_append] at hout ⊢
        exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
          (Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl)) (true, b) _
          (by by_contra hc
              have hct := Bool.eq_true_of_not_eq_false hc
              exact checkWitD_sound lvl b false _ _ _ hbF (checkWitD_sound lvl b true _ _ _ hct))
          hout
      · have hAf : isStrictSigmaD lvl a = false := Bool.eq_false_iff.mpr hA
        simp only [hAf, hB, Bool.false_eq_true, ↓reduceIte] at hout ⊢
        exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
          (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl)) (false, a) _
          (checkWitD_contra_false haT) hout
      · have hAf : isStrictSigmaD lvl a = false := Bool.eq_false_iff.mpr hA
        have hBf : isStrictPiD lvl b = false := Bool.eq_false_iff.mpr hB
        simp only [hAf, hBf, Bool.false_eq_true, ↓reduceIte, List.cons_append] at hout ⊢
        have hout1 := existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
          (Δ.filterMap (outRightSlotD lvl) ++ (false, a) :: Γ.filterMap (outLeftSlotD lvl)) (true, b) _
          (by by_contra hc
              have hct := Bool.eq_true_of_not_eq_false hc
              exact checkWitD_sound lvl b false _ _ _ hbF (checkWitD_sound lvl b true _ _ _ hct))
          hout
        exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
          (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl)) (false, a) _
          (checkWitD_contra_false haT) hout1
    · have hPf : isStrictPiD lvl (.imp a b) = false := Bool.eq_false_iff.mpr hP
      obtain ⟨hAf, hBf⟩ := strictPi_imp_false_children hab hPf
      simp only [hPf, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord]
      have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (a :: Γ) (b :: Δ)) rawIn =
          true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, inRightSlotD, hPf, hAf, hBf,
          Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hout := ext.sound u rawIn hLen hinPrem
      dsimp only [outSlotsD] at hout ⊢
      simp only [List.filterMap_cons, outRightSlotD, outLeftSlotD, hPf, hAf, hBf,
        Bool.false_eq_true, ↓reduceIte, List.cons_append] at hout ⊢
      set wp := ext.fn (pairWord u rawIn)
      set dlen := (Δ.filterMap (outRightSlotD lvl)).length
      dsimp only [ExistsWitCheck]
      rw [existsWitCheckFrom_cons, getSlot_zero_pairWord, existsWitCheckFrom_shift, sndWord_pairWord,
        Bool.or_eq_true]
      by_cases hcb : checkWitD lvl true (numEnvOf u) (strEnvOf u) b (getSlot 0 wp) = true
      · left
        have hsb : satSO (numEnvOf u) (strEnvOf u) b := checkWitD_sound lvl b true _ _ _ hcb
        by_cases hD : IsDeltaB (lvl + 1) (.imp a b) = true
        · simp only [hD, ↓reduceIte]
          rw [checkWitD.eq_def]
          simp only [hD, ↓reduceIte, decide_true, Bool.true_and]
          exact (evalSOBool_iff_satSO (.imp a b) _ _).mpr fun _ => hsb
        · have hDf : IsDeltaB (lvl + 1) (.imp a b) = false := Bool.eq_false_iff.mpr hD
          simp only [hDf, Bool.false_eq_true, ↓reduceIte]
          exact checkWitD_imp_true_choice hDf (Or.inr hcb)
      · have hcbf : checkWitD lvl true (numEnvOf u) (strEnvOf u) b (getSlot 0 wp) = false :=
          Bool.eq_false_iff.mpr hcb
        have hout1 := existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
          (Δ.filterMap (outRightSlotD lvl) ++ (false, a) :: Γ.filterMap (outLeftSlotD lvl))
          (true, b) wp hcbf hout
        by_cases hca : checkWitD lvl false (numEnvOf u) (strEnvOf u) a (getSlot (dlen + 1) wp) = true
        · left
          have hnsa : ¬ satSO (numEnvOf u) (strEnvOf u) a := checkWitD_sound lvl a false _ _ _ hca
          by_cases hD : IsDeltaB (lvl + 1) (.imp a b) = true
          · simp only [hD, ↓reduceIte]
            rw [checkWitD.eq_def]
            simp only [hD, ↓reduceIte, decide_true, Bool.true_and]
            exact (evalSOBool_iff_satSO (.imp a b) _ _).mpr fun ha => absurd ha hnsa
          · have hDf : IsDeltaB (lvl + 1) (.imp a b) = false := Bool.eq_false_iff.mpr hD
            simp only [hDf, Bool.false_eq_true, ↓reduceIte]
            exact checkWitD_imp_true_choice hDf (Or.inl hca)
        · have hcaf : checkWitD lvl false (numEnvOf u) (strEnvOf u) a (getSlot (dlen + 1) wp) = false :=
            Bool.eq_false_iff.mpr hca
          have hca' : checkWitD lvl false (numEnvOf u) (strEnvOf u) a
              (getSlot dlen (removeAtSlot 0 wp)) = false := by
            dsimp only [removeAtSlot]
            rw [show (0 : Nat) = 0 from rfl, packAppend]
            exact hcaf
          right
          exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
            (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl))
            (false, a) (removeAtSlot 0 wp) hca' hout1

private theorem strictPi_and_false_children {lvl : Nat} {a b : SOFormula}
    (h : IsSigmaOrPiB (lvl + 1) (.and a b) = true) (hP : isStrictPiD lvl (.and a b) = false) :
    isStrictPiD lvl a = false ∧ isStrictPiD lvl b = false := by
  simp only [IsSigmaOrPiB, isSigmaB_succ_and, isPiB_succ_and, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [isStrictPiD, isSigmaB_succ_and, isPiB_succ_and, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at hP
  have hS : IsSigmaB (lvl + 1) a = true ∧ IsSigmaB (lvl + 1) b = true := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha, hb⟩
    · rcases hP with hf | hsi
      · simp [ha, hb] at hf
      · simpa [Bool.and_eq_true] using hsi
  exact ⟨by simp [isStrictPiD, hS.1], by simp [isStrictPiD, hS.2]⟩

private theorem strictSigma_or_false_children {lvl : Nat} {a b : SOFormula}
    (h : IsSigmaOrPiB (lvl + 1) (.or a b) = true) (hS : isStrictSigmaD lvl (.or a b) = false) :
    isStrictSigmaD lvl a = false ∧ isStrictSigmaD lvl b = false := by
  simp only [IsSigmaOrPiB, isSigmaB_succ_or, isPiB_succ_or, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [isStrictSigmaD, isSigmaB_succ_or, isPiB_succ_or, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at hS
  have hP : IsPiB (lvl + 1) a = true ∧ IsPiB (lvl + 1) b = true := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases hS with hf | hpi
      · simp [ha, hb] at hf
      · simpa [Bool.and_eq_true] using hpi
    · exact ⟨ha, hb⟩
  exact ⟨by simp [isStrictSigmaD, hP.1], by simp [isStrictSigmaD, hP.2]⟩

private theorem strictSigma_imp_false_children {lvl : Nat} {a b : SOFormula}
    (h : IsSigmaOrPiB (lvl + 1) (.imp a b) = true) (hS : isStrictSigmaD lvl (.imp a b) = false) :
    isStrictPiD lvl a = false ∧ isStrictSigmaD lvl b = false := by
  simp only [IsSigmaOrPiB, isSigmaB_succ_imp, isPiB_succ_imp, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [isStrictSigmaD, isSigmaB_succ_imp, isPiB_succ_imp, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at hS
  have hP : IsSigmaB (lvl + 1) a = true ∧ IsPiB (lvl + 1) b = true := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases hS with hf | hpi
      · simp [ha, hb] at hf
      · simpa [Bool.and_eq_true] using hpi
    · exact ⟨ha, hb⟩
  exact ⟨by simp [isStrictPiD, hP.1], by simp [isStrictSigmaD, hP.2]⟩

private theorem checkWitD_and_false_elim {lvl : Nat} {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : SOFormula} {w : Word} (hDf : IsDeltaB (lvl + 1) (.and a b) = false)
    (hw : checkWitD lvl false ρ σ (.and a b) w = true) :
    (fstWord w = [false] ∧ checkWitD lvl false ρ σ a (sndWord w) = true) ∨
    (fstWord w = [true] ∧ checkWitD lvl false ρ σ b (sndWord w) = true) := by
  rw [checkWitD.eq_def] at hw
  simp only [hDf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hw
  rcases hw with ⟨heq, ha⟩ | ⟨heq, hb⟩
  · left; exact ⟨by rw [heq, fstWord_pairWord], ha⟩
  · right; exact ⟨by rw [heq, fstWord_pairWord], hb⟩

private theorem checkWitD_or_true_elim {lvl : Nat} {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : SOFormula} {w : Word} (hDf : IsDeltaB (lvl + 1) (.or a b) = false)
    (hw : checkWitD lvl true ρ σ (.or a b) w = true) :
    (fstWord w = [false] ∧ checkWitD lvl true ρ σ a (sndWord w) = true) ∨
    (fstWord w = [true] ∧ checkWitD lvl true ρ σ b (sndWord w) = true) := by
  rw [checkWitD.eq_def] at hw
  simp only [hDf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hw
  rcases hw with ⟨heq, ha⟩ | ⟨heq, hb⟩
  · left; exact ⟨by rw [heq, fstWord_pairWord], ha⟩
  · right; exact ⟨by rw [heq, fstWord_pairWord], hb⟩

private theorem checkWitD_imp_true_elim {lvl : Nat} {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : SOFormula} {w : Word} (hDf : IsDeltaB (lvl + 1) (.imp a b) = false)
    (hw : checkWitD lvl true ρ σ (.imp a b) w = true) :
    (fstWord w = [false] ∧ checkWitD lvl false ρ σ a (sndWord w) = true) ∨
    (fstWord w = [true] ∧ checkWitD lvl true ρ σ b (sndWord w) = true) := by
  rw [checkWitD.eq_def] at hw
  simp only [hDf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hw
  rcases hw with ⟨heq, ha⟩ | ⟨heq, hb⟩
  · left; exact ⟨by rw [heq, fstWord_pairWord], ha⟩
  · right; exact ⟨by rw [heq, fstWord_pairWord], hb⟩

/-- Feed a single negative right counterexample `(u, (wit, rawIn))` into `Γ ⊢ φ :: Δ`
(if strict `Π`, into `inSlotsD`; else strip slot `0`). -/
def extract_adaptRightNeg {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (ext : ViExtractor lvl L Γ (φ :: Δ)) :
    { f : Word → Word //
      InBM_FP_SigmaP lvl f ∧
      ∀ u wit rawIn, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
        AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true →
        checkWitD lvl false (numEnvOf u) (strEnvOf u) φ wit = true →
        ExistsWitCheck lvl (numEnvOf u) (strEnvOf u) (outSlotsD lvl Γ Δ)
          (f (pairWord u (pairWord wit rawIn))) = true } := by
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  by_cases hP : isStrictPiD lvl φ = true
  · refine ⟨fun p =>
        ext.fn (pairWord (fstWord p) (insertAtSlot glen (fstWord (sndWord p)) (sndWord (sndWord p)))),
      inBM_FP_SigmaP_comp ext.poly
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair core_fst (core_insertAtSlot glen (core_fst_of core_snd) (core_snd_of core_snd)))),
      ?_⟩
    intro u wit rawIn hLen hIn hφ
    have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (φ :: Δ))
        (insertAtSlot glen wit rawIn) = true := by
      dsimp only [inSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn ⊢
      rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
      exact ⟨hφ, hIn⟩
    have hout := ext.sound u _ hLen hinPrem
    dsimp only [outSlotsD] at hout ⊢
    simp only [List.filterMap_cons, outRightSlotD, hP, ↓reduceIte] at hout ⊢
    simpa [fstWord_pairWord, sndWord_pairWord] using hout
  · have hPf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hP
    refine ⟨fun p => removeAtSlot 0 (ext.fn (pairWord (fstWord p) (sndWord (sndWord p)))),
      inBM_FP_SigmaP_removeAtSlot 0 (inBM_FP_SigmaP_comp ext.poly
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst (core_snd_of core_snd)))),
      ?_⟩
    intro u wit rawIn hLen hIn hφ
    have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (φ :: Δ)) rawIn = true := by
      dsimp only [inSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
      exact hIn
    have hout := ext.sound u rawIn hLen hinPrem
    dsimp only [outSlotsD] at hout ⊢
    simp only [List.filterMap_cons, outRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte,
      List.cons_append] at hout ⊢
    have hdrop := existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
      (Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl)) (true, φ) _
      (checkWitD_contra_true hφ) hout
    simpa [fstWord_pairWord, sndWord_pairWord] using hdrop

/-- Feed a single positive left witness `(u, (wit, rawIn))` into `φ :: Γ ⊢ Δ`
(if strict `Σ`, into `inSlotsD`; else strip slot `dlen`). -/
def extract_adaptLeftPos {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (ext : ViExtractor lvl L (φ :: Γ) Δ) :
    { f : Word → Word //
      InBM_FP_SigmaP lvl f ∧
      ∀ u wit rawIn, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
        AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true →
        checkWitD lvl true (numEnvOf u) (strEnvOf u) φ wit = true →
        ExistsWitCheck lvl (numEnvOf u) (strEnvOf u) (outSlotsD lvl Γ Δ)
          (f (pairWord u (pairWord wit rawIn))) = true } := by
  let dlen := (Δ.filterMap (outRightSlotD lvl)).length
  by_cases hS : isStrictSigmaD lvl φ = true
  · refine ⟨fun p => ext.fn p, ext.poly, ?_⟩
    intro u wit rawIn hLen hIn hφ
    have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (φ :: Γ) Δ)
        (pairWord wit rawIn) = true := by
      dsimp only [inSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn ⊢
      dsimp only [AllWitCheck]
      rw [allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord,
        Bool.and_eq_true]
      exact ⟨hφ, hIn⟩
    have hout := ext.sound u _ hLen hinPrem
    dsimp only [outSlotsD] at hout ⊢
    simp only [List.filterMap_cons, outLeftSlotD, hS, ↓reduceIte] at hout ⊢
    exact hout
  · have hSf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hS
    refine ⟨fun p => removeAtSlot dlen (ext.fn (pairWord (fstWord p) (sndWord (sndWord p)))),
      inBM_FP_SigmaP_removeAtSlot dlen (inBM_FP_SigmaP_comp ext.poly
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst (core_snd_of core_snd)))),
      ?_⟩
    intro u wit rawIn hLen hIn hφ
    have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (φ :: Γ) Δ) rawIn = true := by
      dsimp only [inSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
      exact hIn
    have hout := ext.sound u rawIn hLen hinPrem
    dsimp only [outSlotsD] at hout ⊢
    simp only [List.filterMap_cons, outLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte] at hout ⊢
    have hdrop := existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
      (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl)) (false, φ) _
      (checkWitD_contra_false hφ) hout
    simpa [fstWord_pairWord, sndWord_pairWord] using hdrop

/-- Helper: right conjunction (`Γ ⊢ and a b :: Δ` from `Γ ⊢ a :: Δ` and `Γ ⊢ b :: Δ`). -/
def extract_andR {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SOFormula) (hab : IsSigmaOrPiB (lvl + 1) (.and a b) = true)
    (ext₁ : ViExtractor lvl L Γ (a :: Δ)) (ext₂ : ViExtractor lvl L Γ (b :: Δ)) :
    ViExtractor lvl L Γ (.and a b :: Δ) := by
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  by_cases hP : isStrictPiD lvl (.and a b) = true
  · obtain ⟨f₁, hf₁, hs₁⟩ := extract_adaptRightNeg a ext₁
    obtain ⟨f₂, hf₂, hs₂⟩ := extract_adaptRightNeg b ext₂
    refine ⟨fun p =>
        let w0 := getSlot glen (sndWord p)
        let rem0 := removeAtSlot glen (sndWord p)
        let sub := pairWord (fstWord p) (pairWord (sndWord w0) rem0)
        if (fstWord w0 == [false]) &&
            checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (sndWord w0)
        then f₁ sub else f₂ sub, ?_, ?_⟩
    · have hsub : CorePolyTimeFn (fun p =>
          pairWord (fstWord p) (pairWord (sndWord (getSlot glen (sndWord p)))
            (removeAtSlot glen (sndWord p)))) :=
        core_pair core_fst (core_pair (core_snd_of (core_getSlot glen core_snd))
          (core_removeAtSlot glen core_snd))
      have heqF : InBM_FP_SigmaP lvl (fun p => [fstWord (getSlot glen (sndWord p)) == [false]]) :=
        (inBM_FP_SigmaP_wordEq
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_fst_of (core_getSlot glen core_snd)))
          (inBM_FP_SigmaP_const [false])).of_eq fun p => by
          by_cases hw : fstWord (getSlot glen (sndWord p)) = [false] <;> simp [hw]
      have hchkA : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a
            (sndWord (getSlot glen (sndWord p)))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a false)
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst
            (core_snd_of (core_getSlot glen core_snd))))).of_eq fun _ => by simp
      exact inBM_FP_SigmaP_ite (inBM_FP_SigmaP_andBool heqF hchkA)
        (inBM_FP_SigmaP_comp hf₁ (corePolyTimeFn_to_inBM_FP_SigmaP hsub))
        (inBM_FP_SigmaP_comp hf₂ (corePolyTimeFn_to_inBM_FP_SigmaP hsub))
    · intro u rawIn hLen hIn
      have hDab : IsDeltaB (lvl + 1) (.and a b) = false := by
        simp only [isStrictPiD, Bool.and_eq_true, Bool.not_eq_true'] at hP
        simp [IsDeltaB, hP.2]
      dsimp only [inSlotsD] at hIn
      simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn
      rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
      have hcases := checkWitD_and_false_elim hDab hIn.1
      dsimp only [outSlotsD]
      simp only [List.filterMap_cons, outRightSlotD, hP, ↓reduceIte]
      simp only [fstWord_pairWord, sndWord_pairWord]
      by_cases hcond : ((fstWord (getSlot glen rawIn) == [false]) &&
          checkWitD lvl false (numEnvOf u) (strEnvOf u) a (sndWord (getSlot glen rawIn))) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true] at hcond
        exact hs₁ u (sndWord (getSlot glen rawIn)) (removeAtSlot glen rawIn) hLen hIn.2 hcond.2
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hb : checkWitD lvl false (numEnvOf u) (strEnvOf u) b (sndWord (getSlot glen rawIn)) = true := by
          rcases hcases with ⟨hfst, ha⟩ | ⟨_, hb⟩
          · exfalso
            have htru : ((fstWord (getSlot glen rawIn) == [false]) &&
                checkWitD lvl false (numEnvOf u) (strEnvOf u) a (sndWord (getSlot glen rawIn))) = true := by
              dsimp only [glen] at hfst ha ⊢
              simp [hfst, ha]
            exact hcond htru
          · exact hb
        exact hs₂ u (sndWord (getSlot glen rawIn)) (removeAtSlot glen rawIn) hLen hIn.2 hb
  · have hPf : isStrictPiD lvl (.and a b) = false := Bool.eq_false_iff.mpr hP
    obtain ⟨hAf, hBf⟩ := strictPi_and_false_children hab hPf
    refine ⟨fun p =>
        let o1 := ext₁.fn p
        if checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (getSlot 0 o1) then
          let o2 := ext₂.fn p
          if checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (getSlot 0 o2) then
            pairWord (if IsDeltaB (lvl + 1) (.and a b) then []
              else pairWord (getSlot 0 o1) (getSlot 0 o2)) []
          else pairWord [] (removeAtSlot 0 o2)
        else pairWord [] (removeAtSlot 0 o1), ?_, ?_⟩
    · have hchk₁ : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a
            (getSlot 0 (ext₁.fn p))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a true)
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 0 core_id))
              ext₁.poly))).of_eq fun _ => by simp
      have hchk₂ : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b
            (getSlot 0 (ext₂.fn p))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl b true)
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 0 core_id))
              ext₂.poly))).of_eq fun _ => by simp
      have hboth : InBM_FP_SigmaP lvl (fun p =>
          pairWord (if IsDeltaB (lvl + 1) (.and a b) then []
            else pairWord (getSlot 0 (ext₁.fn p)) (getSlot 0 (ext₂.fn p))) []) := by
        by_cases hD : IsDeltaB (lvl + 1) (.and a b) = true <;>
          simp only [hD, Bool.false_eq_true, ↓reduceIte]
        · exact inBM_FP_SigmaP_const (pairWord [] [])
        · exact inBM_FP_SigmaP_pair
            (inBM_FP_SigmaP_pair
              (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 0 core_id)) ext₁.poly)
              (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 0 core_id)) ext₂.poly))
            (inBM_FP_SigmaP_const [])
      exact inBM_FP_SigmaP_ite hchk₁
        (inBM_FP_SigmaP_ite hchk₂ hboth
          (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const []) (inBM_FP_SigmaP_removeAtSlot 0 ext₂.poly)))
        (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const []) (inBM_FP_SigmaP_removeAtSlot 0 ext₁.poly))
    · intro u rawIn hLen hIn
      have hin₁ : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (a :: Δ)) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inRightSlotD, hPf, hAf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hin₂ : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (b :: Δ)) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inRightSlotD, hPf, hBf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hout₁ := ext₁.sound u rawIn hLen hin₁
      have hout₂ := ext₂.sound u rawIn hLen hin₂
      dsimp only [outSlotsD] at hout₁ hout₂ ⊢
      simp only [List.filterMap_cons, outRightSlotD, hPf, hAf, hBf, Bool.false_eq_true, ↓reduceIte,
        List.cons_append] at hout₁ hout₂ ⊢
      simp only [fstWord_pairWord]
      set o1 := ext₁.fn (pairWord u rawIn)
      set o2 := ext₂.fn (pairWord u rawIn)
      by_cases hc₁ : checkWitD lvl true (numEnvOf u) (strEnvOf u) a (getSlot 0 o1) = true
      · simp only [hc₁, ↓reduceIte]
        by_cases hc₂ : checkWitD lvl true (numEnvOf u) (strEnvOf u) b (getSlot 0 o2) = true
        · simp only [hc₂, ↓reduceIte]
          dsimp only [ExistsWitCheck]
          rw [existsWitCheckFrom_cons, getSlot_zero_pairWord, Bool.or_eq_true]
          left
          by_cases hD : IsDeltaB (lvl + 1) (.and a b) = true
          · simp only [hD, ↓reduceIte]
            rw [checkWitD.eq_def]
            simp only [hD, ↓reduceIte, decide_true, Bool.true_and]
            exact (evalSOBool_iff_satSO (.and a b) _ _).mpr
              ⟨checkWitD_sound lvl a true _ _ _ hc₁, checkWitD_sound lvl b true _ _ _ hc₂⟩
          · have hDf : IsDeltaB (lvl + 1) (.and a b) = false := Bool.eq_false_iff.mpr hD
            simp only [hDf, Bool.false_eq_true, ↓reduceIte]
            rw [checkWitD.eq_def]
            simp only [hDf, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
              decide_true, Bool.true_and, hc₁, hc₂]
        · have hc₂f : checkWitD lvl true (numEnvOf u) (strEnvOf u) b (getSlot 0 o2) = false :=
            Bool.eq_false_iff.mpr hc₂
          simp only [hc₂f, Bool.false_eq_true, ↓reduceIte]
          dsimp only [ExistsWitCheck]
          rw [existsWitCheckFrom_cons, existsWitCheckFrom_shift, sndWord_pairWord, Bool.or_eq_true]
          right
          exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
            (Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl)) (true, b) o2
            hc₂f hout₂
      · have hc₁f : checkWitD lvl true (numEnvOf u) (strEnvOf u) a (getSlot 0 o1) = false :=
          Bool.eq_false_iff.mpr hc₁
        simp only [hc₁f, Bool.false_eq_true, ↓reduceIte]
        dsimp only [ExistsWitCheck]
        rw [existsWitCheckFrom_cons, existsWitCheckFrom_shift, sndWord_pairWord, Bool.or_eq_true]
        right
        exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
          (Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl)) (true, a) o1
          hc₁f hout₁

/-- Helper: left disjunction (`or a b :: Γ ⊢ Δ` from `a :: Γ ⊢ Δ` and `b :: Γ ⊢ Δ`). -/
def extract_orL {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SOFormula) (hab : IsSigmaOrPiB (lvl + 1) (.or a b) = true)
    (ext₁ : ViExtractor lvl L (a :: Γ) Δ) (ext₂ : ViExtractor lvl L (b :: Γ) Δ) :
    ViExtractor lvl L (.or a b :: Γ) Δ := by
  let dlen := (Δ.filterMap (outRightSlotD lvl)).length
  by_cases hS : isStrictSigmaD lvl (.or a b) = true
  · obtain ⟨f₁, hf₁, hs₁⟩ := extract_adaptLeftPos a ext₁
    obtain ⟨f₂, hf₂, hs₂⟩ := extract_adaptLeftPos b ext₂
    refine ⟨fun p =>
        let w0 := getSlot 0 (sndWord p)
        let rem0 := sndWord (sndWord p)
        let sub := pairWord (fstWord p) (pairWord (sndWord w0) rem0)
        if (fstWord w0 == [false]) &&
            checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (sndWord w0)
        then f₁ sub else f₂ sub, ?_, ?_⟩
    · have hsub : CorePolyTimeFn (fun p =>
          pairWord (fstWord p) (pairWord (sndWord (getSlot 0 (sndWord p))) (sndWord (sndWord p)))) :=
        core_pair core_fst (core_pair (core_snd_of (core_getSlot 0 core_snd)) (core_snd_of core_snd))
      have heqF : InBM_FP_SigmaP lvl (fun p => [fstWord (getSlot 0 (sndWord p)) == [false]]) :=
        (inBM_FP_SigmaP_wordEq
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_fst_of (core_getSlot 0 core_snd)))
          (inBM_FP_SigmaP_const [false])).of_eq fun p => by
          cases h : (fstWord (getSlot 0 (sndWord p)) == [false]) <;>
            simp [beq_iff_eq] at h ⊢ <;> simp [h]
      have hchkA : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a
            (sndWord (getSlot 0 (sndWord p)))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a true)
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst
            (core_snd_of (core_getSlot 0 core_snd))))).of_eq fun _ => by simp
      exact inBM_FP_SigmaP_ite (inBM_FP_SigmaP_andBool heqF hchkA)
        (inBM_FP_SigmaP_comp hf₁ (corePolyTimeFn_to_inBM_FP_SigmaP hsub))
        (inBM_FP_SigmaP_comp hf₂ (corePolyTimeFn_to_inBM_FP_SigmaP hsub))
    · intro u rawIn hLen hIn
      have hDab : IsDeltaB (lvl + 1) (.or a b) = false := by
        simp only [isStrictSigmaD, Bool.and_eq_true, Bool.not_eq_true'] at hS
        simp [IsDeltaB, hS.2]
      dsimp only [inSlotsD] at hIn
      simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn
      have h0 := hIn
      dsimp only [AllWitCheck] at h0
      rw [allWitCheckFrom_cons, allWitCheckFrom_shift, Bool.and_eq_true] at h0
      have hcases := checkWitD_or_true_elim hDab h0.1
      dsimp only [outSlotsD]
      simp only [List.filterMap_cons, outLeftSlotD, hS, ↓reduceIte]
      simp only [fstWord_pairWord, sndWord_pairWord]
      by_cases hcond : ((fstWord (getSlot 0 rawIn) == [false]) &&
          checkWitD lvl true (numEnvOf u) (strEnvOf u) a (sndWord (getSlot 0 rawIn))) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true] at hcond
        exact hs₁ u (sndWord (getSlot 0 rawIn)) (sndWord rawIn) hLen h0.2 hcond.2
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hb : checkWitD lvl true (numEnvOf u) (strEnvOf u) b (sndWord (getSlot 0 rawIn)) = true := by
          rcases hcases with ⟨hfst, ha⟩ | ⟨_, hb⟩
          · exfalso; apply hcond; simp [hfst, ha]
          · exact hb
        exact hs₂ u (sndWord (getSlot 0 rawIn)) (sndWord rawIn) hLen h0.2 hb
  · have hSf : isStrictSigmaD lvl (.or a b) = false := Bool.eq_false_iff.mpr hS
    obtain ⟨hAf, hBf⟩ := strictSigma_or_false_children hab hSf
    refine ⟨fun p =>
        let o1 := ext₁.fn p
        if checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (getSlot dlen o1) then
          let o2 := ext₂.fn p
          if checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (getSlot dlen o2) then
            insertAtSlot dlen (if IsDeltaB (lvl + 1) (.or a b) then []
              else pairWord (getSlot dlen o1) (getSlot dlen o2)) (removeAtSlot dlen o1)
          else insertAtSlot dlen [] (removeAtSlot dlen o2)
        else insertAtSlot dlen [] (removeAtSlot dlen o1), ?_, ?_⟩
    · have hchk₁ : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a
            (getSlot dlen (ext₁.fn p))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a false)
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot dlen core_id))
              ext₁.poly))).of_eq fun _ => by simp
      have hchk₂ : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b
            (getSlot dlen (ext₂.fn p))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl b false)
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot dlen core_id))
              ext₂.poly))).of_eq fun _ => by simp
      have hwOr : InBM_FP_SigmaP lvl (fun p =>
          if IsDeltaB (lvl + 1) (.or a b) then []
          else pairWord (getSlot dlen (ext₁.fn p)) (getSlot dlen (ext₂.fn p))) := by
        by_cases hD : IsDeltaB (lvl + 1) (.or a b) = true <;>
          simp only [hD, Bool.false_eq_true, ↓reduceIte]
        · exact inBM_FP_SigmaP_const []
        · exact inBM_FP_SigmaP_pair
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot dlen core_id)) ext₁.poly)
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot dlen core_id)) ext₂.poly)
      exact inBM_FP_SigmaP_ite hchk₁
        (inBM_FP_SigmaP_ite hchk₂
          (inBM_FP_SigmaP_insertAtSlot dlen hwOr (inBM_FP_SigmaP_removeAtSlot dlen ext₁.poly))
          (inBM_FP_SigmaP_insertAtSlot dlen (inBM_FP_SigmaP_const []) (inBM_FP_SigmaP_removeAtSlot dlen ext₂.poly)))
        (inBM_FP_SigmaP_insertAtSlot dlen (inBM_FP_SigmaP_const []) (inBM_FP_SigmaP_removeAtSlot dlen ext₁.poly))
    · intro u rawIn hLen hIn
      have hin₁ : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (a :: Γ) Δ) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, hSf, hAf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hin₂ : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (b :: Γ) Δ) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, hSf, hBf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hout₁ := ext₁.sound u rawIn hLen hin₁
      have hout₂ := ext₂.sound u rawIn hLen hin₂
      dsimp only [outSlotsD] at hout₁ hout₂ ⊢
      simp only [List.filterMap_cons, outLeftSlotD, hSf, hAf, hBf, Bool.false_eq_true, ↓reduceIte]
        at hout₁ hout₂ ⊢
      simp only [fstWord_pairWord]
      set o1 := ext₁.fn (pairWord u rawIn)
      set o2 := ext₂.fn (pairWord u rawIn)
      by_cases hc₁ : checkWitD lvl false (numEnvOf u) (strEnvOf u) a (getSlot dlen o1) = true
      · simp only [hc₁, ↓reduceIte]
        by_cases hc₂ : checkWitD lvl false (numEnvOf u) (strEnvOf u) b (getSlot dlen o2) = true
        · simp only [hc₂, ↓reduceIte]
          rw [existsWitCheck_insertAtSlot, Bool.or_eq_true]
          left
          by_cases hD : IsDeltaB (lvl + 1) (.or a b) = true
          · simp only [hD, ↓reduceIte]
            rw [checkWitD.eq_def]
            simp only [hD, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and, Bool.not_eq_true']
            have hna : ¬ satSO (numEnvOf u) (strEnvOf u) a := checkWitD_sound lvl a false _ _ _ hc₁
            have hnb : ¬ satSO (numEnvOf u) (strEnvOf u) b := checkWitD_sound lvl b false _ _ _ hc₂
            exact Bool.eq_false_iff.mpr fun ht =>
              ((evalSOBool_iff_satSO (.or a b) _ _).mp ht).elim hna hnb
          · have hDf : IsDeltaB (lvl + 1) (.or a b) = false := Bool.eq_false_iff.mpr hD
            simp only [hDf, Bool.false_eq_true, ↓reduceIte]
            rw [checkWitD.eq_def]
            simp only [hDf, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
              decide_true, Bool.true_and, hc₁, hc₂]
        · have hc₂f : checkWitD lvl false (numEnvOf u) (strEnvOf u) b (getSlot dlen o2) = false :=
            Bool.eq_false_iff.mpr hc₂
          simp only [hc₂f, Bool.false_eq_true, ↓reduceIte]
          rw [existsWitCheck_insertAtSlot, Bool.or_eq_true]
          right
          exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
            (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl)) (false, b) o2
            hc₂f hout₂
      · have hc₁f : checkWitD lvl false (numEnvOf u) (strEnvOf u) a (getSlot dlen o1) = false :=
          Bool.eq_false_iff.mpr hc₁
        simp only [hc₁f, Bool.false_eq_true, ↓reduceIte]
        rw [existsWitCheck_insertAtSlot, Bool.or_eq_true]
        right
        exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
          (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl)) (false, a) o1
          hc₁f hout₁

/-- Helper: left implication (`imp a b :: Γ ⊢ Δ` from `Γ ⊢ a :: Δ` and `b :: Γ ⊢ Δ`). -/
def extract_impL {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SOFormula) (hab : IsSigmaOrPiB (lvl + 1) (.imp a b) = true)
    (extL : ViExtractor lvl L Γ (a :: Δ)) (extR : ViExtractor lvl L (b :: Γ) Δ) :
    ViExtractor lvl L (.imp a b :: Γ) Δ := by
  let dlen := (Δ.filterMap (outRightSlotD lvl)).length
  by_cases hS : isStrictSigmaD lvl (.imp a b) = true
  · obtain ⟨fL, hfL, hsL⟩ := extract_adaptRightNeg a extL
    obtain ⟨fR, hfR, hsR⟩ := extract_adaptLeftPos b extR
    refine ⟨fun p =>
        let w0 := getSlot 0 (sndWord p)
        let rem0 := sndWord (sndWord p)
        let sub := pairWord (fstWord p) (pairWord (sndWord w0) rem0)
        if (fstWord w0 == [false]) &&
            checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (sndWord w0)
        then fL sub else fR sub, ?_, ?_⟩
    · have hsub : CorePolyTimeFn (fun p =>
          pairWord (fstWord p) (pairWord (sndWord (getSlot 0 (sndWord p))) (sndWord (sndWord p)))) :=
        core_pair core_fst (core_pair (core_snd_of (core_getSlot 0 core_snd)) (core_snd_of core_snd))
      have heqF : InBM_FP_SigmaP lvl (fun p => [fstWord (getSlot 0 (sndWord p)) == [false]]) :=
        (inBM_FP_SigmaP_wordEq
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_fst_of (core_getSlot 0 core_snd)))
          (inBM_FP_SigmaP_const [false])).of_eq fun p => by
          cases h : (fstWord (getSlot 0 (sndWord p)) == [false]) <;>
            simp [beq_iff_eq] at h ⊢ <;> simp [h]
      have hchkA : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a
            (sndWord (getSlot 0 (sndWord p)))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a false)
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst
            (core_snd_of (core_getSlot 0 core_snd))))).of_eq fun _ => by simp
      exact inBM_FP_SigmaP_ite (inBM_FP_SigmaP_andBool heqF hchkA)
        (inBM_FP_SigmaP_comp hfL (corePolyTimeFn_to_inBM_FP_SigmaP hsub))
        (inBM_FP_SigmaP_comp hfR (corePolyTimeFn_to_inBM_FP_SigmaP hsub))
    · intro u rawIn hLen hIn
      have hDab : IsDeltaB (lvl + 1) (.imp a b) = false := by
        simp only [isStrictSigmaD, Bool.and_eq_true, Bool.not_eq_true'] at hS
        simp [IsDeltaB, hS.2]
      dsimp only [inSlotsD] at hIn
      simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn
      have h0 := hIn
      dsimp only [AllWitCheck] at h0
      rw [allWitCheckFrom_cons, allWitCheckFrom_shift, Bool.and_eq_true] at h0
      have hcases := checkWitD_imp_true_elim hDab h0.1
      dsimp only [outSlotsD]
      simp only [List.filterMap_cons, outLeftSlotD, hS, ↓reduceIte]
      simp only [fstWord_pairWord, sndWord_pairWord]
      by_cases hcond : ((fstWord (getSlot 0 rawIn) == [false]) &&
          checkWitD lvl false (numEnvOf u) (strEnvOf u) a (sndWord (getSlot 0 rawIn))) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true] at hcond
        exact hsL u (sndWord (getSlot 0 rawIn)) (sndWord rawIn) hLen h0.2 hcond.2
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hb : checkWitD lvl true (numEnvOf u) (strEnvOf u) b (sndWord (getSlot 0 rawIn)) = true := by
          rcases hcases with ⟨hfst, ha⟩ | ⟨_, hb⟩
          · exfalso; apply hcond; simp [hfst, ha]
          · exact hb
        exact hsR u (sndWord (getSlot 0 rawIn)) (sndWord rawIn) hLen h0.2 hb
  · have hSf : isStrictSigmaD lvl (.imp a b) = false := Bool.eq_false_iff.mpr hS
    obtain ⟨hAf, hBf⟩ := strictSigma_imp_false_children hab hSf
    refine ⟨fun p =>
        let o1 := extL.fn p
        if checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (getSlot 0 o1) then
          let o2 := extR.fn p
          if checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (getSlot dlen o2) then
            insertAtSlot dlen (if IsDeltaB (lvl + 1) (.imp a b) then []
              else pairWord (getSlot 0 o1) (getSlot dlen o2)) (removeAtSlot dlen o2)
          else insertAtSlot dlen [] (removeAtSlot dlen o2)
        else insertAtSlot dlen [] (removeAtSlot 0 o1), ?_, ?_⟩
    · have hchk₁ : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a
            (getSlot 0 (extL.fn p))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a true)
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 0 core_id))
              extL.poly))).of_eq fun _ => by simp
      have hchk₂ : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b
            (getSlot dlen (extR.fn p))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl b false)
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot dlen core_id))
              extR.poly))).of_eq fun _ => by simp
      have hwImp : InBM_FP_SigmaP lvl (fun p =>
          if IsDeltaB (lvl + 1) (.imp a b) then []
          else pairWord (getSlot 0 (extL.fn p)) (getSlot dlen (extR.fn p))) := by
        by_cases hD : IsDeltaB (lvl + 1) (.imp a b) = true <;>
          simp only [hD, Bool.false_eq_true, ↓reduceIte]
        · exact inBM_FP_SigmaP_const []
        · exact inBM_FP_SigmaP_pair
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 0 core_id)) extL.poly)
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot dlen core_id)) extR.poly)
      exact inBM_FP_SigmaP_ite hchk₁
        (inBM_FP_SigmaP_ite hchk₂
          (inBM_FP_SigmaP_insertAtSlot dlen hwImp (inBM_FP_SigmaP_removeAtSlot dlen extR.poly))
          (inBM_FP_SigmaP_insertAtSlot dlen (inBM_FP_SigmaP_const []) (inBM_FP_SigmaP_removeAtSlot dlen extR.poly)))
        (inBM_FP_SigmaP_insertAtSlot dlen (inBM_FP_SigmaP_const []) (inBM_FP_SigmaP_removeAtSlot 0 extL.poly))
    · intro u rawIn hLen hIn
      have hinL : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (a :: Δ)) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, inRightSlotD, hSf, hAf,
          Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have hinR : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (b :: Γ) Δ) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, hSf, hBf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have houtL := extL.sound u rawIn hLen hinL
      have houtR := extR.sound u rawIn hLen hinR
      dsimp only [outSlotsD] at houtL houtR ⊢
      simp only [List.filterMap_cons, outLeftSlotD, outRightSlotD, hSf, hAf, hBf,
        Bool.false_eq_true, ↓reduceIte, List.cons_append] at houtL houtR ⊢
      simp only [fstWord_pairWord]
      set o1 := extL.fn (pairWord u rawIn)
      set o2 := extR.fn (pairWord u rawIn)
      by_cases hc₁ : checkWitD lvl true (numEnvOf u) (strEnvOf u) a (getSlot 0 o1) = true
      · simp only [hc₁, ↓reduceIte]
        by_cases hc₂ : checkWitD lvl false (numEnvOf u) (strEnvOf u) b (getSlot dlen o2) = true
        · simp only [hc₂, ↓reduceIte]
          rw [existsWitCheck_insertAtSlot, Bool.or_eq_true]
          left
          by_cases hD : IsDeltaB (lvl + 1) (.imp a b) = true
          · simp only [hD, ↓reduceIte]
            rw [checkWitD.eq_def]
            simp only [hD, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_and, Bool.not_eq_true']
            have hsa : satSO (numEnvOf u) (strEnvOf u) a := checkWitD_sound lvl a true _ _ _ hc₁
            have hnb : ¬ satSO (numEnvOf u) (strEnvOf u) b := checkWitD_sound lvl b false _ _ _ hc₂
            exact Bool.eq_false_iff.mpr fun ht =>
              hnb (((evalSOBool_iff_satSO (.imp a b) _ _).mp ht) hsa)
          · have hDf : IsDeltaB (lvl + 1) (.imp a b) = false := Bool.eq_false_iff.mpr hD
            simp only [hDf, Bool.false_eq_true, ↓reduceIte]
            rw [checkWitD.eq_def]
            simp only [hDf, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
              decide_true, Bool.true_and, hc₁, hc₂]
        · have hc₂f : checkWitD lvl false (numEnvOf u) (strEnvOf u) b (getSlot dlen o2) = false :=
            Bool.eq_false_iff.mpr hc₂
          simp only [hc₂f, Bool.false_eq_true, ↓reduceIte]
          rw [existsWitCheck_insertAtSlot, Bool.or_eq_true]
          right
          exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
            (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl)) (false, b) o2
            hc₂f houtR
      · have hc₁f : checkWitD lvl true (numEnvOf u) (strEnvOf u) a (getSlot 0 o1) = false :=
          Bool.eq_false_iff.mpr hc₁
        simp only [hc₁f, Bool.false_eq_true, ↓reduceIte]
        rw [existsWitCheck_insertAtSlot, Bool.or_eq_true]
        right
        exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
          (Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl)) (true, a) o1
          hc₁f houtL

/-- Helper: cut elimination (`Γ ⊢ Δ` from `Γ ⊢ φ :: Δ` and `φ :: Γ ⊢ Δ` at `Σ^B_{lvl+1} ∪ Π^B_{lvl+1}`). -/
def extract_cut {lvl : Nat} {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (hcut : IsSigmaOrPiB (max 1 (lvl + 1)) φ = true)
    (extL : ViExtractor lvl L Γ (φ :: Δ)) (extR : ViExtractor lvl L (φ :: Γ) Δ) :
    ViExtractor lvl L Γ Δ := by
  have hφ : IsSigmaOrPiB (lvl + 1) φ = true := by
    simpa [Nat.max_eq_right (Nat.succ_pos lvl)] using hcut
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  let dlen := (Δ.filterMap (outRightSlotD lvl)).length
  by_cases hS : isStrictSigmaD lvl φ = true
  · have hPf : isStrictPiD lvl φ = false := isStrictSigmaD_not_isStrictPiD hS
    refine ⟨fun p =>
        let oL := extL.fn p
        if checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ (getSlot 0 oL)
        then extR.fn (pairWord (fstWord p) (pairWord (getSlot 0 oL) (sndWord p)))
        else removeAtSlot 0 oL, ?_, ?_⟩
    · have hchk : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ (getSlot 0 (extL.fn p))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl φ true)
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 0 core_id))
              extL.poly))).of_eq fun _ => by simp
      exact inBM_FP_SigmaP_ite hchk
        (inBM_FP_SigmaP_comp extR.poly (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
          (inBM_FP_SigmaP_pair
            (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot 0 core_id)) extL.poly)
            (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))))
        (inBM_FP_SigmaP_removeAtSlot 0 extL.poly)
    · intro u rawIn hLen hIn
      have hinL : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (φ :: Δ)) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
        exact hIn
      have houtL := extL.sound u rawIn hLen hinL
      dsimp only [outSlotsD] at houtL
      simp only [List.filterMap_cons, outRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte,
        List.cons_append] at houtL
      dsimp only
      simp only [fstWord_pairWord, sndWord_pairWord]
      set oL := extL.fn (pairWord u rawIn)
      by_cases hc : checkWitD lvl true (numEnvOf u) (strEnvOf u) φ (getSlot 0 oL) = true
      · simp only [hc, ↓reduceIte]
        have hinR : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (φ :: Γ) Δ)
            (pairWord (getSlot 0 oL) rawIn) = true := by
          dsimp only [inSlotsD] at hIn ⊢
          simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn ⊢
          dsimp only [AllWitCheck]
          rw [allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift, sndWord_pairWord,
            Bool.and_eq_true]
          exact ⟨hc, hIn⟩
        have houtR := extR.sound u _ hLen hinR
        dsimp only [outSlotsD] at houtR ⊢
        simp only [List.filterMap_cons, outLeftSlotD, hS, ↓reduceIte] at houtR ⊢
        exact houtR
      · have hcf : checkWitD lvl true (numEnvOf u) (strEnvOf u) φ (getSlot 0 oL) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
          (Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl)) (true, φ) oL hcf houtL
  · have hSf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hS
    by_cases hP : isStrictPiD lvl φ = true
    · refine ⟨fun p =>
          let oR := extR.fn p
          if checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ (getSlot dlen oR)
          then extL.fn (pairWord (fstWord p) (insertAtSlot glen (getSlot dlen oR) (sndWord p)))
          else removeAtSlot dlen oR, ?_, ?_⟩
      · have hchk : InBM_FP_SigmaP lvl (fun p =>
            [checkWitD lvl false (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ
              (getSlot dlen (extR.fn p))]) :=
          (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl φ false)
            (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
              (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot dlen core_id))
                extR.poly))).of_eq fun _ => by simp
        exact inBM_FP_SigmaP_ite hchk
          (inBM_FP_SigmaP_comp extL.poly (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
            (inBM_FP_SigmaP_insertAtSlot glen
              (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP (core_getSlot dlen core_id)) extR.poly)
              (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))))
          (inBM_FP_SigmaP_removeAtSlot dlen extR.poly)
      · intro u rawIn hLen hIn
        have hinR : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (φ :: Γ) Δ) rawIn = true := by
          dsimp only [inSlotsD] at hIn ⊢
          simp only [List.filterMap_cons, inLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
          exact hIn
        have houtR := extR.sound u rawIn hLen hinR
        dsimp only [outSlotsD] at houtR
        simp only [List.filterMap_cons, outLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte] at houtR
        dsimp only
        simp only [fstWord_pairWord, sndWord_pairWord]
        set oR := extR.fn (pairWord u rawIn)
        by_cases hc : checkWitD lvl false (numEnvOf u) (strEnvOf u) φ (getSlot dlen oR) = true
        · simp only [hc, ↓reduceIte]
          have hinL : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (φ :: Δ))
              (insertAtSlot glen (getSlot dlen oR) rawIn) = true := by
            dsimp only [inSlotsD] at hIn ⊢
            simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn ⊢
            rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
            exact ⟨hc, hIn⟩
          have houtL := extL.sound u _ hLen hinL
          dsimp only [outSlotsD] at houtL ⊢
          simp only [List.filterMap_cons, outRightSlotD, hP, ↓reduceIte] at houtL ⊢
          exact houtL
        · have hcf : checkWitD lvl false (numEnvOf u) (strEnvOf u) φ (getSlot dlen oR) = false :=
            Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
            (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl)) (false, φ) oR
            hcf houtR
    · have hPf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hP
      have hD : IsDeltaB (lvl + 1) φ = true := isDeltaB_of_not_strict hφ hSf hPf
      refine ⟨fun p =>
          if checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ []
          then removeAtSlot dlen (extR.fn p)
          else removeAtSlot 0 (extL.fn p), ?_, ?_⟩
      · have hchk : InBM_FP_SigmaP lvl (fun p =>
            [checkWitD lvl true (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ []]) :=
          (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl φ true)
            (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst (core_const [])))).of_eq
            fun _ => by simp
        exact inBM_FP_SigmaP_ite hchk
          (inBM_FP_SigmaP_removeAtSlot dlen extR.poly)
          (inBM_FP_SigmaP_removeAtSlot 0 extL.poly)
      · intro u rawIn hLen hIn
        simp only [fstWord_pairWord]
        by_cases hc : checkWitD lvl true (numEnvOf u) (strEnvOf u) φ [] = true
        · simp only [hc, ↓reduceIte]
          have hinR : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (φ :: Γ) Δ) rawIn = true := by
            dsimp only [inSlotsD] at hIn ⊢
            simp only [List.filterMap_cons, inLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
            exact hIn
          have houtR := extR.sound u rawIn hLen hinR
          dsimp only [outSlotsD] at houtR ⊢
          simp only [List.filterMap_cons, outLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte] at houtR ⊢
          exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u)
            (Δ.filterMap (outRightSlotD lvl)) (Γ.filterMap (outLeftSlotD lvl)) (false, φ) _
            (checkWitD_contra_false hc) houtR
        · have hcf : checkWitD lvl true (numEnvOf u) (strEnvOf u) φ [] = false :=
            Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          have hnt : ∀ w, checkWitD lvl true (numEnvOf u) (strEnvOf u) φ w = false := by
            intro w
            rw [checkWitD.eq_def]
            rw [checkWitD.eq_def] at hcf
            simp only [hD, ↓reduceIte, decide_true, Bool.true_and] at hcf ⊢
            simp [hcf]
          have hinL : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (φ :: Δ)) rawIn = true := by
            dsimp only [inSlotsD] at hIn ⊢
            simp only [List.filterMap_cons, inRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
            exact hIn
          have houtL := extL.sound u rawIn hLen hinL
          dsimp only [outSlotsD] at houtL ⊢
          simp only [List.filterMap_cons, outRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte,
            List.cons_append] at houtL ⊢
          exact existsWitCheck_dropIfInvalid lvl (numEnvOf u) (strEnvOf u) []
            (Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl)) (true, φ) _
            (hnt _) houtL

end ViExtractCombinators

end PNP.SecondOrderPHHierarchy
