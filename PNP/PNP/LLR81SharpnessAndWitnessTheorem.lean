/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LLR81NPCompleteAndImmuneStructureCore

/-!
# Landweber–Lipton–Robertson (1981): Sharpness Contrasts & Executable Kernel Witnesses

This module establishes the three structural sharpness contrasts and six executable `decide`
witnesses accompanying our formalization of:

> Lawrence H. Landweber, Richard J. Lipton, and Edward L. Robertson,
> *"On the structure of sets in NP and other complexity classes"*,
> *Theoretical Computer Science* **15**(2):181–200 (1981),
> `doi:10.1016/0304-3975(81)90069-4`.

## Main Components

1. **Sharpness Contrast 1 (`P`-Closure Obstruction, `Section 1`):**
   - `llr81_inP_not_psplittable`: For every `A ∈ InP` and every `S ∈ InP`, both `A ∩ S ∈ InP`
     and `A \ S ∈ InP`, so `¬ PSplittable A`. Thus the non-`P` hypothesis `A ∉ InP` in Flagship
     Theorems 1 and 2 is exact.
2. **Sharpness Contrast 2 (`Finite-Variation` Invariance & Failure, `Section 2`):**
   - `finiteSymmDiff_equivalence` and invariance of `PolyTimeLang`, `NPLang`, `IsPImmune`,
     `IsPBiImmune`, and `PSplittable` under `FiniteSymmDiff`.
   - `llr81_finite_variation_obstruction`: Collapsing outside any finite prefix (`FiniteSymmDiff`
     with `emptyLang` or `fullLang`) forces `PolyTimeLang` and destroys `PSplittable`; moreover,
     any finite or co-finite candidate `S` fails to split `A`, so every valid `P`-split must be
     infinite and co-infinite on `A`.
3. **Sharpness Contrast 3 (`Immunity vs. Splittability` & `P`-Bi-Immunity, `Section 3`):**
   - `llr81_p_immune_split_iff_infinite`: For any `P`-immune language `A` and `S ∈ InP`,
     `A ∩ S ∈ InP ↔ IsFinite (A ∩ S)` and `A \ S ∈ InP ↔ IsFinite (A \ S)`.
   - `llr81_immunity_vs_splittability_contrast`: Unconditional constructive separation showing
     that `PSplittable` does NOT forbid infinite `InP` subsets (`cyl diagNonPLang` is
     unconditionally `PSplittable` and `P`-paddable with an infinite `InP` subset, hence
     `¬ IsPImmune`), while `P`-immunity strictly implies `¬ PolyTimeLang` (and `PSplittable` on
     recursive languages).
   - `llr81_p_immune_not_bi_immune_shift`: Embedding any `P`-immune language `A` onto leading-`1`
     words (`tagTrue A`) preserves `P`-immunity while introducing the infinite `InP` complement
     subset `{ false :: w }`, separating `IsPImmune` from `IsPBiImmune`.
4. **Six Executable Kernel-Checked Witnesses (`Section 4`):**
   - Four pure `decide` certificates (`witness_1`–`witness_4`: pairing/capped polynomial budget,
     tally-vs-cylinder `census`, Gödel opcode/ranking/binary decoding, and Boolean split +
     state-packing extraction) plus two kernel-checked operational executions
     (`witness_5`–`witness_6`: `evalProg`/`.sim`/`patchProg`/`logScheduleProg` and live
     `llr81GapState` stage / `llr81ThinState` 3-phase ON/GAP/OFF progression). -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.LLR81SharpnessAndWitnessTheorem

open PNP.LLR81SplittabilityAndDensityCore
open PNP.LLR81NPCompleteAndImmuneStructureCore

/-! ## Section 1: Sharpness Contrast 1 (`P`-Closure Obstruction) -/

/-- **Sharpness Contrast 1 (`llr81_inP_not_psplittable`):**
For any `A ∈ InP`, every `S ∈ InP` keeps both `A ∩ S ∈ InP` and `A \ S ∈ InP`; consequently
`¬ PSplittable A`. This proves the hypothesis `A ∉ InP` in Flagship Theorems 1 and 2 is tight. -/
theorem llr81_inP_not_psplittable {A : Lang} (hA : PolyTimeLang A) :
    (∀ S : Lang, PolyTimeLang S →
      PolyTimeLang (langInter A S) ∧ PolyTimeLang (langDiff A S)) ∧
    ¬ PSplittable A := by
  refine ⟨fun S hS => ⟨polyTimeLang_inter hA hS, polyTimeLang_diff hA hS⟩, ?_⟩
  rintro ⟨S, hS, hInterNotP, _⟩
  exact hInterNotP (polyTimeLang_inter hA hS)

/-- The tally language `1^*` lies in `PolyTimeLang` and is therefore not `P`-splittable. -/
theorem allTrueLang_inP_and_not_psplittable :
    PolyTimeLang (fun w => w.all id) ∧
    IsTally (fun w => w.all id) ∧
    IsSparse (fun w => w.all id) ∧
    ¬ PSplittable (fun w => w.all id) := by
  have hP : PolyTimeLang (fun w => w.all id) :=
    polyTimeLang_of_polyTimeFn (PolyTimeFn.unary .isAllTrue PolyTimeFn.id)
      fun w => by simp [evalUnaryOp]
  have hT : IsTally (fun w => w.all id) := fun x hx =>
    List.eq_replicate_iff.mpr ⟨rfl, fun b hb => List.all_eq_true.mp hx b hb⟩
  exact ⟨hP, hT, isTally_implies_isSparse hT, (llr81_inP_not_psplittable hP).2⟩

/-- Concrete non-splittability of `emptyLang` and `fullLang`. -/
theorem empty_and_full_not_psplittable :
    ¬ PSplittable emptyLang ∧ ¬ PSplittable fullLang :=
  ⟨(llr81_inP_not_psplittable (polyTimeLang_const false)).2,
   (llr81_inP_not_psplittable (polyTimeLang_const true)).2⟩

/-! ## Section 2: Sharpness Contrast 2 (`Finite-Variation` Invariance & Failure) -/

/-- `FiniteSymmDiff` is an equivalence relation on `Lang`. -/
theorem finiteSymmDiff_equivalence : Equivalence FiniteSymmDiff where
  refl _ := ⟨0, fun _ _ => rfl⟩
  symm := fun ⟨N, hN⟩ => ⟨N, fun x hx => (hN x hx).symm⟩
  trans := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ =>
    ⟨max N₁ N₂, fun x hx => (h₁ x (le_trans (Nat.le_max_left _ _) hx)).trans
      (h₂ x (le_trans (Nat.le_max_right _ _) hx))⟩

/-- `FiniteSymmDiff` preserves `PolyTimeLang` in both directions. -/
theorem finiteSymmDiff_preserves_inP {A B : Lang} (h : FiniteSymmDiff A B) :
    PolyTimeLang A ↔ PolyTimeLang B :=
  ⟨polyTimeLang_of_finiteSymmDiff (finiteSymmDiff_equivalence.symm h),
   polyTimeLang_of_finiteSymmDiff h⟩

/-- `FiniteSymmDiff` preserves `NPLang` in both directions. -/
theorem finiteSymmDiff_preserves_inNP {A B : Lang} (h : FiniteSymmDiff A B) :
    NPLang A ↔ NPLang B :=
  ⟨npLang_of_finiteSymmDiff (finiteSymmDiff_equivalence.symm h),
   npLang_of_finiteSymmDiff h⟩

/-- `FiniteSymmDiff` preserves `IsInfinite` in both directions. -/
theorem finiteSymmDiff_preserves_isInfinite {A B : Lang} (h : FiniteSymmDiff A B) :
    IsInfinite A ↔ IsInfinite B := by
  obtain ⟨N, hN⟩ := h
  constructor
  · intro hA n
    obtain ⟨x, hx, hAx⟩ := hA (max n N)
    refine ⟨x, le_trans (Nat.le_max_left _ _) hx, ?_⟩
    rw [← hN x (le_trans (Nat.le_max_right _ _) hx)]
    exact hAx
  · intro hB n
    obtain ⟨x, hx, hBx⟩ := hB (max n N)
    refine ⟨x, le_trans (Nat.le_max_left _ _) hx, ?_⟩
    rw [hN x (le_trans (Nat.le_max_right _ _) hx)]
    exact hBx

/-- `FiniteSymmDiff` preserves `IsPImmune` in both directions. -/
theorem finiteSymmDiff_preserves_isPImmune {A B : Lang} (h : FiniteSymmDiff A B) :
    IsPImmune A ↔ IsPImmune B := by
  have hOneWay : ∀ {X Y : Lang}, FiniteSymmDiff X Y → IsPImmune X → IsPImmune Y := by
    intro X Y ⟨N, hN⟩ hImm
    refine ⟨(finiteSymmDiff_preserves_isInfinite ⟨N, hN⟩).mp hImm.1, fun C hCsub hCP => ?_⟩
    let mask : Lang := fun x => decide (N ≤ x.length)
    have hMask : PolyTimeLang mask :=
      polyTimeLang_of_polyTimeFn
        (PolyTimeFn.bin .lenLe (PolyTimeFn.const (unary N)) PolyTimeFn.id)
        fun x => by simp [evalBinOp, mask]
    let C' := langInter C mask
    have hC'P : PolyTimeLang C' := polyTimeLang_inter hCP hMask
    have hC'sub : LangSubset C' X := by
      intro x hx
      simp only [C', langInter, mask, Bool.and_eq_true, decide_eq_true_eq] at hx
      rw [hN x hx.2]
      exact hCsub x hx.1
    obtain ⟨M, hM⟩ := hImm.2 C' hC'sub hC'P
    refine ⟨max M N, fun x hx => ?_⟩
    have h1 := hM x (le_trans (Nat.le_max_left _ _) hx)
    have h2 : mask x = true := by simp [mask, le_trans (Nat.le_max_right _ _) hx]
    simpa [C', langInter, h2] using h1
  exact ⟨hOneWay h, hOneWay (finiteSymmDiff_equivalence.symm h)⟩

/-- `FiniteSymmDiff` preserves `IsPBiImmune` in both directions. -/
theorem finiteSymmDiff_preserves_isPBiImmune {A B : Lang} (h : FiniteSymmDiff A B) :
    IsPBiImmune A ↔ IsPBiImmune B := by
  have hC : FiniteSymmDiff (langCompl A) (langCompl B) := by
    obtain ⟨N, hN⟩ := h
    exact ⟨N, fun x hx => by simp [langCompl, hN x hx]⟩
  exact and_congr (finiteSymmDiff_preserves_isPImmune h) (finiteSymmDiff_preserves_isPImmune hC)

/-- `FiniteSymmDiff` preserves `PSplittable` in both directions. -/
theorem finiteSymmDiff_preserves_psplittable {A B : Lang} (h : FiniteSymmDiff A B) :
    PSplittable A ↔ PSplittable B := by
  have hOneWay : ∀ {X Y : Lang}, FiniteSymmDiff X Y → PSplittable X → PSplittable Y := by
    rintro X Y ⟨N, hN⟩ ⟨S, hS, hI, hD⟩
    refine ⟨S, hS, ?_, ?_⟩
    · intro hYI
      apply hI
      exact polyTimeLang_of_finiteSymmDiff
        ⟨N, fun x hx => by simp [langInter, hN x hx]⟩ hYI
    · intro hYD
      apply hD
      exact polyTimeLang_of_finiteSymmDiff
        ⟨N, fun x hx => by simp [langDiff, hN x hx]⟩ hYD
  exact ⟨hOneWay h, hOneWay (finiteSymmDiff_equivalence.symm h)⟩

/-- **Sharpness Contrast 2 (`llr81_finite_variation_obstruction`):**
1. Collapsing `A` to a constant (`emptyLang` or `fullLang`) outside a finite prefix forces
   `PolyTimeLang A` and refutes `PSplittable A`.
2. Conversely, any valid `P`-splitting set `S` for `A` must be infinite and co-infinite on `A`
   (and hence itself infinite and co-infinite); finite or co-finite `S` can never `P`-split `A`. -/
theorem llr81_finite_variation_obstruction :
    (∀ A : Lang, (FiniteSymmDiff A emptyLang ∨ FiniteSymmDiff A fullLang) →
      PolyTimeLang A ∧ ¬ PSplittable A) ∧
    (∀ A S : Lang, PolyTimeLang S →
      ¬ PolyTimeLang (langInter A S) → ¬ PolyTimeLang (langDiff A S) →
      IsInfinite (langInter A S) ∧ IsInfinite (langDiff A S) ∧
      IsInfinite S ∧ IsInfinite (langCompl S)) ∧
    (∀ A S : Lang, (IsFinite S ∨ IsFinite (langCompl S)) →
      PolyTimeLang (langInter A S) ∨ PolyTimeLang (langDiff A S)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A h
    have hP : PolyTimeLang A := by
      rcases h with h0 | h1
      · exact polyTimeLang_of_finiteSymmDiff h0 (polyTimeLang_const false)
      · exact polyTimeLang_of_finiteSymmDiff h1 (polyTimeLang_const true)
    exact ⟨hP, (llr81_inP_not_psplittable hP).2⟩
  · intro A S _ hI hD
    have hInfI : IsInfinite (langInter A S) := by
      by_contra hnf
      exact hI (polyTimeLang_of_isFinite ((isFinite_iff_not_isInfinite _).mpr hnf))
    have hInfD : IsInfinite (langDiff A S) := by
      by_contra hnf
      exact hD (polyTimeLang_of_isFinite ((isFinite_iff_not_isInfinite _).mpr hnf))
    refine ⟨hInfI, hInfD, ?_, ?_⟩
    · intro n
      obtain ⟨x, hx, hIx⟩ := hInfI n
      simp only [langInter, Bool.and_eq_true] at hIx
      exact ⟨x, hx, hIx.2⟩
    · intro n
      obtain ⟨x, hx, hDx⟩ := hInfD n
      simp only [langDiff, Bool.and_eq_true] at hDx
      exact ⟨x, hx, hDx.2⟩
  · intro A S h
    rcases h with ⟨N, hN⟩ | ⟨N, hN⟩
    · left
      refine polyTimeLang_of_isFinite ⟨N, fun x hx => ?_⟩
      simp [langInter, hN x hx]
    · right
      refine polyTimeLang_of_isFinite ⟨N, fun x hx => ?_⟩
      have hS : langCompl S x = false := hN x hx
      simp only [langCompl] at hS
      simp [langDiff, hS]

/-! ## Section 3: Sharpness Contrast 3 (`Immunity vs. Splittability` & `P`-Bi-Immunity) -/

/-- On any `P`-immune language `A`, a slice `A ∩ S` (or `A \ S`) lies in `InP` iff it is
finite. Thus a `P`-set `S` splits `A` iff both `A ∩ S` and `A \ S` are infinite. -/
theorem llr81_p_immune_split_iff_infinite {A S : Lang}
    (hImm : IsPImmune A) :
    (PolyTimeLang (langInter A S) ↔ IsFinite (langInter A S)) ∧
    (PolyTimeLang (langDiff A S) ↔ IsFinite (langDiff A S)) ∧
    ((¬ PolyTimeLang (langInter A S) ∧ ¬ PolyTimeLang (langDiff A S)) ↔
      (IsInfinite (langInter A S) ∧ IsInfinite (langDiff A S))) := by
  have h1 : PolyTimeLang (langInter A S) ↔ IsFinite (langInter A S) :=
    ⟨fun hP => hImm.2 (langInter A S)
      (fun x hx => by simp [langInter] at hx; exact hx.1) hP,
     polyTimeLang_of_isFinite⟩
  have h2 : PolyTimeLang (langDiff A S) ↔ IsFinite (langDiff A S) :=
    ⟨fun hP => hImm.2 (langDiff A S)
      (fun x hx => by simp [langDiff] at hx; exact hx.1) hP,
     polyTimeLang_of_isFinite⟩
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, isFinite_iff_not_isInfinite, isFinite_iff_not_isInfinite]
  tauto

/-- **Sharpness Contrast 3a (`llr81_immunity_vs_splittability_contrast`):**
Unconditional constructive separation between `P`-immunity and `P`-splittability:
1. Every recursive `P`-immune language is `P`-splittable (and outside `InP`).
2. Conversely, `PSplittable` does NOT forbid infinite `InP` subsets: `cyl diagNonPLang` is
   unconditionally recursive, `P`-splittable, `P`-paddable, contains an infinite `InP` subset,
   and satisfies `¬ IsPImmune (cyl diagNonPLang)`. -/
theorem llr81_immunity_vs_splittability_contrast :
    (∀ A : Lang, RecursiveLang A → IsPImmune A → ¬ PolyTimeLang A ∧ PSplittable A) ∧
    (∃ C : Lang, RecursiveLang C ∧ PSplittable C ∧ IsPPaddable C ∧
      (∃ B : Lang, PolyTimeLang B ∧ LangSubset B C ∧ IsInfinite B) ∧
      ¬ IsPImmune C) := by
  refine ⟨fun A hRec hImm => ?_, ?_⟩
  · have hNotP := llr81_p_immune_not_inP hImm
    exact ⟨hNotP, (llr81_recursive_nonP_is_psplittable hRec hNotP).1⟩
  · have hCyl := cyl_diagNonPLang_paddable_and_psplittable
    exact ⟨cyl diagNonPLang, hCyl.1, hCyl.2.2.1, hCyl.2.2.2.1, hCyl.2.2.2.2.1, hCyl.2.2.2.2.2.1⟩

/-- Prefix-tagging a language onto leading-`true` words: `tagTrue A (true :: u) = A u`,
rejecting `[]` and all `false :: u`. -/
def tagTrue (A : Lang) : Lang
  | true :: u => A u
  | _ => false

/-- **Sharpness Contrast 3b (`llr81_p_immune_not_bi_immune_shift`):**
`P`-immunity is strictly weaker than `P`-bi-immunity: for every `P`-immune language `A`,
`tagTrue A` remains `P`-immune yet is NEVER `P`-bi-immune because its complement contains the
infinite `PolyTimeLang` `{ false :: w }`. -/
theorem llr81_p_immune_not_bi_immune_shift {A : Lang} (hImm : IsPImmune A) :
    IsPImmune (tagTrue A) ∧ ¬ IsPBiImmune (tagTrue A) := by
  constructor
  · refine ⟨fun n => ?_, fun B hBsub hBP => ?_⟩
    · obtain ⟨x, hx, hAx⟩ := hImm.1 n
      exact ⟨true :: x, by simp; omega, by simpa [tagTrue] using hAx⟩
    · let B' : Lang := fun u => B (true :: u)
      have hB'P : PolyTimeLang B' :=
        polyTimeLang_of_polyTimeFn
          (((polyTimeLang_iff_polyTimeFn_bit B).mp hBP).comp
            (PolyTimeFn.unary (.consBit true) PolyTimeFn.id))
          fun u => by simp [evalUnaryOp, B']
      have hB'sub : LangSubset B' A := fun u hu => by
        have h1 := hBsub (true :: u) hu
        simpa [tagTrue] using h1
      obtain ⟨N, hN⟩ := hImm.2 B' hB'sub hB'P
      refine ⟨N + 1, fun w hw => ?_⟩
      cases w with
      | nil => simp at hw
      | cons b u =>
          cases b with
          | false =>
              cases hBw : B (false :: u)
              · rfl
              · have h1 := hBsub (false :: u) hBw
                simp [tagTrue] at h1
          | true =>
              exact hN u (by simp at hw; omega)
  · intro hBi
    let zeroHead : Lang := fun w => match w with | false :: _ => true | _ => false
    have hZH_inP : PolyTimeLang zeroHead := by
      have hNonNil := PolyTimeFn.ite (PolyTimeFn.unary .isNil PolyTimeFn.id)
        (PolyTimeFn.const [false])
        (PolyTimeFn.ite (PolyTimeFn.unary .headBit PolyTimeFn.id)
          (PolyTimeFn.const [false]) (PolyTimeFn.const [true]))
      refine polyTimeLang_of_polyTimeFn hNonNil fun w => ?_
      cases w with
      | nil => rfl
      | cons b u => cases b <;> rfl
    have hZH_sub : LangSubset zeroHead (langCompl (tagTrue A)) := by
      intro w hw
      cases w with
      | nil => simp [zeroHead] at hw
      | cons b u => cases b <;> simp [zeroHead, langCompl, tagTrue] at hw ⊢
    have hZH_inf : IsInfinite zeroHead := fun n =>
      ⟨false :: List.replicate n false, by simp, rfl⟩
    exact not_isInfinite_of_isFinite (hBi.2.2 zeroHead hZH_sub hZH_inP) hZH_inf

/-! ## Section 4: Six Concrete Executable Kernel-Checked Witnesses -/

/-- **Executable `decide` Witness 1 (`witness_1_pair_unpair_and_cappedPoly_decide`):**
Concrete kernel-checked `decide` verification of self-delimiting pairing/unpairing,
length comparison, unary multiplication, and capped polynomial budget evaluation. -/
theorem witness_1_pair_unpair_and_cappedPoly_decide :
    unpairWord (pairWord [true, false] [false, true, true]) = ([true, false], [false, true, true]) ∧
    fstWord (pairWord [true, false] [false]) = [true, false] ∧
    evalBinOp .lenLe [true, false] [true, true, true] = [true] ∧
    evalBinOp .mulUnary (unary 3) (unary 4) = unary 12 ∧
    evalBinOp .cappedPoly (pairWord (unary 2) (unary 2)) (pairWord (unary 3) (unary 10)) =
      unary 11 ∧
    evalBinOp .cappedPoly (pairWord (unary 1) (unary 2)) (pairWord (unary 2) (unary 15)) =
      unary 9 := by
  decide

/-- **Executable `decide` Witness 2 (`witness_2_census_tally_vs_cyl_decide`):**
Concrete kernel-checked `decide` census comparison over `wordsOfLenLE 3` (15 total words)
contrasting the sparse tally language `1^*` (`census = 4`), `emptyLang` (`census = 0`),
`tagTrue fullLang` (`census = 7`), and the dense cylinder `cyl fullLang` (`census = 15`). -/
theorem witness_2_census_tally_vs_cyl_decide :
    (wordsOfLenLE 3).length = 15 ∧
    census (fun w => w.all id) 3 = 4 ∧
    census emptyLang 3 = 0 ∧
    census (tagTrue fullLang) 3 = 7 ∧
    census (cyl fullLang) 3 = 15 := by
  decide

/-- **Executable `decide` Witness 3 (`witness_3_godel_op_roundtrip_and_rank_decide`):**
Concrete kernel-checked `decide` verification of Gödel opcode round-trips, bijective base-2
word ranking, LSB binary decoding, and `LLRProg` Gödel encoding. -/
theorem witness_3_godel_op_roundtrip_and_rank_decide :
    decodeUnaryOp (encodeUnaryOp .unrankW) = .unrankW ∧
    decodeUnaryOp (encodeUnaryOp .isAllTrue) = .isAllTrue ∧
    decodeBinOp (encodeBinOp .cappedPoly) = .cappedPoly ∧
    rankWord [true, false, true] = 12 ∧
    bitsToNat [true, true] = 3 ∧
    encodeProg (.const [true, false]) = 1 + 8 * rankWord [true, false] := by
  decide

/-- **Executable `decide` Witness 4 (`witness_4_boolean_split_and_state_pack_decide`):**
Concrete kernel-checked `decide` verification of the `langInter`/`langDiff` Boolean partition
over all 15 words of length `≤ 3`, together with `packGapState` and `packThinState` field
extraction via `fstWord`/`sndWord`. -/
theorem witness_4_boolean_split_and_state_pack_decide :
    let A : Lang := fun w => w.length % 2 == 1
    let S : Lang := fun w => toBool w
    (wordsOfLenLE 3).all (fun w =>
      langUnion (langInter A S) (langDiff A S) w == A w &&
      !(langInter (langInter A S) (langDiff A S) w)) = true ∧
    (fstWord (packGapState ⟨2, 1, 3, 4⟩)).length = 2 ∧
    (fstWord (sndWord (packThinState ⟨1, 2, 3, 1, 0, 5⟩))).length = 2 := by
  decide

/-- **Executable Kernel Witness 5 (`witness_5_evalProg_sim_and_patchProg_exec`):**
Concrete kernel-checked execution of `evalProg` on self-delimiting pairing/projection,
Gödel round-trip `decodeProg (encodeProg p) = p`, universal self-simulation `.sim`,
`logScheduleProg`, and finite-table patching `patchProg`. -/
theorem witness_5_evalProg_sim_and_patchProg_exec :
    let p : LLRProg := .unary (.consBit true) (.unary .tailW .id)
    let pPatch := patchProg (.const [false]) [([true], true), ([false, true], true)]
    decodeProg (encodeProg p) = p ∧
    (evalProg 20 (.unary .fstW (.bin .pairW (.const [true, false]) (.const [false]))) []).map
      Prod.fst = some [true, false] ∧
    (evalProg 10 p [false, true]).map Prod.fst = some [true, true] ∧
    (evalProg 15 (.sim (.const (unary 0)) (.const [true, false]) (.const (unary 2))) []).map
      Prod.fst = some [true, true, false] ∧
    (evalProg 20 pPatch [true]).map Prod.fst = some [true] ∧
    (evalProg 20 pPatch [false, true]).map Prod.fst = some [true] ∧
    (evalProg 20 pPatch [false]).map Prod.fst = some [false] ∧
    (evalProg 40 logScheduleProg (unary 6)).map Prod.fst = some (natToBits 3) := by
  dsimp only
  refine ⟨decodeProg_encodeProg _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evalProg, guardSteps, evalUnaryOp, evalBinOp, binOpCost, pairWord, unpairWord, fstWord]
  · simp [evalProg, guardSteps, evalUnaryOp]
  · simp [evalProg, guardSteps, decodeProg, unary]
  · simp [patchProg, evalProg, guardSteps, evalBinOp, binOpCost,
      LLR81SplittabilityAndDensityCore.toBool]
  · simp [patchProg, evalProg, guardSteps, evalBinOp, binOpCost,
      LLR81SplittabilityAndDensityCore.toBool]
  · simp [patchProg, evalProg, guardSteps, evalBinOp, binOpCost,
      LLR81SplittabilityAndDensityCore.toBool]
  · simp [logScheduleProg, evalProg, guardSteps, evalUnaryOp, unary, natToBits]

/-- **Executable Kernel Witness 6 (`witness_6_llr81_gap_and_thin_engine_exec`):**
Concrete kernel-checked execution of the LLR81 lazy delayed-diagonalization engine
(`llr81GapState`/`llr81GapFilter`) and 3-phase gap-thinning engine
(`llr81ThinState`/`llr81ThinFilter`), directly observing stage advancement (`0 → 1`) and
all three thinning phases (`phase = 0` ON → `phase = 1` GAP → `phase = 2` OFF). -/
theorem witness_6_llr81_gap_and_thin_engine_exec :
    let pT : LLRProg := .const [true]
    let pF : LLRProg := .const (unary 4)
    (llr81GapState pT 0).st = 0 ∧
    (llr81GapState pT 3).st = 1 ∧
    llr81GapFilter pT [] = true ∧
    llr81GapFilter pT [false, false, false] = false ∧
    (llr81ThinState pT pF 0).phase = 0 ∧
    (llr81ThinState pT pF 3).phase = 1 ∧
    (llr81ThinState pT pF 3).lastOnEnd = 2 ∧
    (llr81ThinState pT pF 6).phase = 2 ∧
    llr81ThinFilter pT pF [] = true ∧
    llr81ThinFilter pT pF [false, false, false] = false := by
  intro pT pF
  have hu0 : Nat.unpair 0 = (0, 0) := Nat.unpair_zero
  have hu1 : Nat.unpair 1 = (0, 1) := by
    have h : Nat.pair 0 1 = 1 := by decide
    exact (congrArg Nat.unpair h.symm).trans (Nat.unpair_pair 0 1)
  have hu2 : Nat.unpair 2 = (1, 0) := by
    have h : Nat.pair 1 0 = 2 := by decide
    exact (congrArg Nat.unpair h.symm).trans (Nat.unpair_pair 1 0)
  have hdec0 : decodeProg 0 = .id := by rw [decodeProg]; simp
  have hg1 : llr81GapState pT 1 = ⟨0, 0, 1, 1⟩ := by
    change llr81GapStep pT initGapState = _
    simp [initGapState, llr81GapStep, unpackP, hu0, unrankWord, polyBound, evalProg, pT]
  have hg2 : llr81GapState pT 2 = ⟨0, 0, 2, 2⟩ := by
    change llr81GapStep pT (llr81GapState pT 1) = _
    rw [hg1]
    simp [llr81GapStep, unpackP, hu1, unrankWord, polyBound, evalProg, guardSteps, pT]
  have hg3 : llr81GapState pT 3 = ⟨1, 3, 0, 3⟩ := by
    change llr81GapStep pT (llr81GapState pT 2) = _
    rw [hg2]
    simp [llr81GapStep, unpackP, hu2, unrankWord, polyBound, evalProg, guardSteps,
      hdec0, LLR81SplittabilityAndDensityCore.toBool, pT]
  have ht1 : llr81ThinState pT pF 1 = ⟨0, 0, 0, 0, 1, 1⟩ := by
    change llr81ThinStep pT pF initThinState = _
    simp [initThinState, llr81ThinStep, unpackP, hu0, unrankWord, polyBound, evalProg, pT]
  have ht2 : llr81ThinState pT pF 2 = ⟨0, 0, 0, 0, 2, 2⟩ := by
    change llr81ThinStep pT pF (llr81ThinState pT pF 1) = _
    rw [ht1]
    simp [llr81ThinStep, unpackP, hu1, unrankWord, polyBound, evalProg, guardSteps, pT]
  have ht3 : llr81ThinState pT pF 3 = ⟨0, 1, 3, 2, 0, 3⟩ := by
    change llr81ThinStep pT pF (llr81ThinState pT pF 2) = _
    rw [ht2]
    simp [llr81ThinStep, unpackP, hu2, unrankWord, polyBound, evalProg, guardSteps,
      hdec0, LLR81SplittabilityAndDensityCore.toBool, pT]
  have ht4 : llr81ThinState pT pF 4 = ⟨0, 1, 3, 2, 1, 4⟩ := by
    change llr81ThinStep pT pF (llr81ThinState pT pF 3) = _
    rw [ht3]
    simp [llr81ThinStep, unpackP, hu0, unrankWord, polyBound, evalProg, guardSteps, unary, pF]
  have ht5 : llr81ThinState pT pF 5 = ⟨0, 1, 3, 2, 2, 5⟩ := by
    change llr81ThinStep pT pF (llr81ThinState pT pF 4) = _
    rw [ht4]
    simp [llr81ThinStep, unpackP, hu1, unrankWord, polyBound, evalProg, guardSteps, unary, pF]
  have ht6 : llr81ThinState pT pF 6 = ⟨0, 2, 6, 2, 0, 6⟩ := by
    change llr81ThinStep pT pF (llr81ThinState pT pF 5) = _
    rw [ht5]
    simp [llr81ThinStep, unpackP, hu2, unrankWord, polyBound, evalProg, guardSteps, unary, pF]
  refine ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg3]
  · simp [llr81GapFilter, llr81GapState, initGapState]
  · simp [llr81GapFilter, hg3]
  · rw [ht3]
  · rw [ht3]
  · rw [ht6]
  · simp [llr81ThinFilter, llr81ThinState, initThinState]
  · simp [llr81ThinFilter, ht3]

/-- Combined witness bundle of all four pure `decide` certificates. -/
theorem llr81_all_decide_witnesses :
    (unpairWord (pairWord [true, false] [false, true, true]) =
        ([true, false], [false, true, true]) ∧
      evalBinOp .cappedPoly (pairWord (unary 2) (unary 2)) (pairWord (unary 3) (unary 10)) =
        unary 11) ∧
    ((wordsOfLenLE 3).length = 15 ∧
      census (fun w => w.all id) 3 = 4 ∧
      census (cyl fullLang) 3 = 15) ∧
    (decodeUnaryOp (encodeUnaryOp .unrankW) = .unrankW ∧
      decodeBinOp (encodeBinOp .cappedPoly) = .cappedPoly ∧
      bitsToNat [true, true] = 3) ∧
    ((fstWord (packGapState ⟨2, 1, 3, 4⟩)).length = 2 ∧
      (fstWord (sndWord (packThinState ⟨1, 2, 3, 1, 0, 5⟩))).length = 2) :=
  ⟨⟨witness_1_pair_unpair_and_cappedPoly_decide.1,
    witness_1_pair_unpair_and_cappedPoly_decide.2.2.2.2.1⟩,
   ⟨witness_2_census_tally_vs_cyl_decide.1,
    witness_2_census_tally_vs_cyl_decide.2.1,
    witness_2_census_tally_vs_cyl_decide.2.2.2.2⟩,
   ⟨witness_3_godel_op_roundtrip_and_rank_decide.1,
    witness_3_godel_op_roundtrip_and_rank_decide.2.2.1,
    witness_3_godel_op_roundtrip_and_rank_decide.2.2.2.2.1⟩,
   ⟨witness_4_boolean_split_and_state_pack_decide.2.1,
    witness_4_boolean_split_and_state_pack_decide.2.2⟩⟩

end PNP.LLR81SharpnessAndWitnessTheorem
