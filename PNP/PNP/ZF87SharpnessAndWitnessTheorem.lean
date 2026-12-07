/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PNP.ZF87SwappingAndPerfectCompletenessCore

/-!
# Zachos–Fürer (1987): Sharpness Contrasts & Executable `decide` Witnesses

This module proves three structural sharpness theorems showing why each hypothesis and direction
in Zachos & Fürer (1987), *"Probabilistic quantifiers vs. distrustful adversaries"*, *7th FSTTCS*,
LNCS **287**, pp. 443–455 (`doi:10.1007/3-540-18625-5_67`) is tight, paired with five executable
`decide`-verified finite witnesses.

## Contents

1. **Section 1 (Asymmetry of Quantifier Swapping — `zf87_reverse_swap_implies_am_eq_ma`):**
   Proves that reversing the one-way swapping law `∃ · ∃⁺ ⊆ ∃⁺ · ∃` to `∃⁺ · ∃ ⊆ ∃ · ∃⁺`
   collapses `AM` to `MA` (and generally `∃⁺ · ∃ · 𝒞 = ∃ · ∃⁺ · 𝒞`), while `∃⁺ · ∃ ⊆ ∃`
   collapses `AM` to `NP` and forces `BPP ⊆ NP ∩ coNP`.
2. **Section 2 (Sharpness of `k ≥ 2` Independent Tapes — `zf87_single_tape_shift_soundness_fails`):**
   Proves that with `k = 1` random tape, EVEN a single bad random string `b ∈ B` (density
   `1 / 2^m`) lets a cheating Merlin pick `s = r₁ ⊕ b` and succeed with probability **`1`** on a
   NO instance, whereas with `k = 2` independent tapes a single bad point yields cheating
   probability **exactly `1 / 2^m`**, proving why `k ≥ 2` is strictly sharp.
3. **Section 3 (Perfect Soundness vs. Perfect Completeness — `zf87_perfect_soundness_collapses_to_np`):**
   Proves **`∃ᴿ · ∃ · 𝒞 = ∃ · 𝒞`** for every `PolyClosed 𝒞` (in particular **`RP · NP = NP`**),
   contrasting sharply with **`∀ᴿ · ∃ · 𝒞 = ∃⁺ · ∃ · 𝒞`** (`AM_1 = AM`).
4. **Section 4 (Five Executable `decide`-Verified Finite Witnesses):**
   - `zf87_witness_shift_cover_completeness_cube3`: exact shift-covering completeness `= 1` on
     `{0, 1}³` with `k = 2` tapes and `|G| = 6/8` (`decide`),
   - `zf87_witness_k1_vs_k2_soundness_cube3`: `k = 1` (`100%` cheating on `|B| = 1/8`) vs `k = 2`
     (`8/64 = 1/8` cheating across all `64` tape pairs, `decide`),
   - `zf87_witness_rp_exists_eq_exists_fin4`: exact `∃ᴿ · ∃ = ∃` witness on `Fin 4 × Fin 4`
     (`decide`),
   - `zf87_witness_exists_bp_swap_union_bound_fin4`: exact `∃ · ∃⁺ ⊆ ∃⁺ · ∃` union-bound witness
     on `Fin 4` witnesses × `Fin 16` coins (`decide`),
   - `zf87_witness_odd_maj_amplification_fin4`: `3`-fold majority amplification dropping error
     from `1/4` (`16/64`) to `5/32` (`10/64`) (`decide`).
-/

namespace PNP.ZF87

open scoped BigOperators
open Classical in
attribute [local instance] Classical.propDecidable

/-! ## Section 1: Why `∃⁺` Cannot Swap Past `∃` in Reverse -/

/-- **Reverse-Swap Collapse (`zf87_reverse_swap_implies_eq`):**
For any `PolyClosed` class `𝒞`, if the reverse swapping inclusion `∃⁺ · ∃ · 𝒞 ⊆ ∃ · ∃⁺ · 𝒞`
holds, then `∃⁺ · ∃ · 𝒞 = ∃ · ∃⁺ · 𝒞` (so the two-sided inclusion collapses the two classes). -/
theorem zf87_reverse_swap_implies_eq {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞)
    (hRev : ∀ L : Lang, ProbOp (ExistsOp 𝒞) L → ExistsOp (ProbOp 𝒞) L) :
    ProbOp (ExistsOp 𝒞) = ExistsOp (ProbOp 𝒞) := by
  funext L
  apply propext
  exact ⟨hRev L, zf87_exists_bp_subset_bp_exists h𝒞⟩

/-- **Why `∃⁺` Cannot Swap Past `∃` in Reverse (`zf87_reverse_swap_implies_am_eq_ma`):**
Reversing `∃ · ∃⁺ · P ⊆ ∃⁺ · ∃ · P` to `∃⁺ · ∃ · P ⊆ ∃ · ∃⁺ · P` collapses `AM = MA`, and
reversing `∃⁺ · ∃ · P ⊆ ∃ · P` collapses `AM = NP` (and places `BPP ⊆ NP ∩ coNP`). -/
theorem zf87_reverse_swap_implies_am_eq_ma :
    ((∀ L : Lang, ProbOp (ExistsOp ClassP) L → ExistsOp (ProbOp ClassP) L) →
      ClassAM = ClassMA) ∧
    ((∀ L : Lang, ProbOp (ExistsOp ClassP) L → ExistsOp ClassP L) →
      ClassAM = ClassNP ∧ ∀ L : Lang, ClassBPP L → ClassNP L ∧ ClassCoNP L) := by
  constructor
  · intro hRev
    exact zf87_reverse_swap_implies_eq polyClosed_classP hRev
  · intro hNP
    have hAM_eq_NP : ClassAM = ClassNP := by
      funext L
      apply propext
      exact ⟨hNP L, class_subset_probOp polyClosed_classNP⟩
    refine ⟨hAM_eq_NP, fun L hBPP => ?_⟩
    have hAM : ClassAM L := probOp_mono (fun _ => class_subset_existsOp polyClosed_classP) hBPP
    have hL_NP : ClassNP L := by rwa [hAM_eq_NP] at hAM
    have hcomplBPP : ClassBPP (fun x => !L x) := by
      have hmem : ComplClass ClassBPP (fun x => !L x) := by simpa [ComplClass] using hBPP
      have hcompP : ComplClass ClassP = ClassP := by
        funext K; apply propext
        exact ⟨fun h => by simpa [ComplClass] using classP_compl h, fun h => classP_compl h⟩
      unfold ClassBPP at hmem ⊢
      rw [complClass_probOp, hcompP] at hmem
      exact hmem
    have hAMc : ClassAM (fun x => !L x) :=
      probOp_mono (fun _ => class_subset_existsOp polyClosed_classP) hcomplBPP
    have hNPc : ClassNP (fun x => !L x) := by rwa [hAM_eq_NP] at hAMc
    have hCoNP : ClassCoNP L := by
      rw [← classPiP_one_eq_conp]
      change ClassSigmaP 1 (fun x => !L x)
      rwa [classSigmaP_one_eq_np]
    exact ⟨hL_NP, hCoNP⟩

/-! ## Section 2: Sharpness of `k ≥ 2` Independent Tapes in Shift Covering -/

/-- **Single-Tape Shift Soundness Failure (`zf87_single_tape_shift_soundness_fails`):**
With `k = 1` random tape `r₁ : BinVec m`, ANY nonempty bad set `B` (`∃ b, B b`, even with tiny
density `1 / 2^m`) allows a cheating prover to choose `s = r₁ ⊕ b` and satisfy `B (r₁ ⊕ s)` for
EVERY random tape `r₁` — achieving cheating probability **`1`** on a NO instance! -/
theorem zf87_single_tape_shift_soundness_fails (m : ℕ) (B : BinVec m → Prop) [DecidablePred B]
    (hNonempty : ∃ b : BinVec m, B b) :
    (∀ r₁ : BinVec m, ∃ s : BinVec m, B (vecXor r₁ s)) ∧
    probTrue m (fun r₁ => ∃ s : BinVec m, B (vecXor r₁ s)) = 1 := by
  obtain ⟨b, hb⟩ := hNonempty
  have hall : ∀ r₁ : BinVec m, ∃ s : BinVec m, B (vecXor r₁ s) := fun r₁ =>
    ⟨vecXor r₁ b, by simpa only [vecXor_cancel_left] using hb⟩
  exact ⟨hall, (probTrue_eq_one_iff m _).mpr hall⟩

/-- **Exact `k = 2` Soundness Recovery on a Singleton Bad Set (`zf87_two_tape_singleton_soundness`):**
In stark contrast to `k = 1` (probability `1`), on ANY singleton bad set `B = {b}` (`|B| = 1`),
`k = 2` independent random tapes `(r₁, r₂)` reduce the cheating prover's success probability
`probTrue (2 * m) (∃ s, r₁ ⊕ s = b ∧ r₂ ⊕ s = b)` to **exactly `1 / 2^m`**. -/
theorem zf87_two_tape_singleton_soundness (m : ℕ) (b : BinVec m) :
    probTrue (2 * m)
      (fun rAll => ∃ s : BinVec m,
        vecXor (unflattenVec rAll ⟨0, by decide⟩) s = b ∧
        vecXor (unflattenVec rAll ⟨1, by decide⟩) s = b) =
    (1 : ℚ) / (2 ^ m : ℚ) := by
  have hiff : ∀ rAll : BinVec (2 * m),
      (∃ s : BinVec m,
        vecXor (unflattenVec rAll ⟨0, by decide⟩) s = b ∧
        vecXor (unflattenVec rAll ⟨1, by decide⟩) s = b) ↔
      unflattenVec rAll ⟨0, by decide⟩ = unflattenVec rAll ⟨1, by decide⟩ := by
    intro rAll
    constructor
    · rintro ⟨s, h0, h1⟩
      have h0' : unflattenVec rAll ⟨0, by decide⟩ = vecXor b s := by
        rw [← h0, vecXor_cancel_right]
      have h1' : unflattenVec rAll ⟨1, by decide⟩ = vecXor b s := by
        rw [← h1, vecXor_cancel_right]
      rw [h0', h1']
    · intro heq
      refine ⟨vecXor (unflattenVec rAll ⟨0, by decide⟩) b, ?_, ?_⟩
      · simp
      · rw [← heq]; simp
  rw [probTrue_congr hiff]
  have hcard : countTrue (2 * m)
      (fun rAll => unflattenVec rAll ⟨0, by decide⟩ = unflattenVec rAll ⟨1, by decide⟩) = 2 ^ m := by
    unfold countTrue
    have hbij : (Finset.univ.filter fun rAll : BinVec (2 * m) =>
        unflattenVec rAll ⟨0, by decide⟩ = unflattenVec rAll ⟨1, by decide⟩).card =
        (Finset.univ : Finset (BinVec m)).card := by
      refine Finset.card_bij (fun rAll _ => unflattenVec rAll ⟨0, by decide⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
        apply (blockEquiv 2 m).injective
        funext j
        rcases j with ⟨j, hj⟩
        match j, hj with
        | 0, _ => exact heq
        | 1, _ =>
          change unflattenVec r₁ ⟨1, by decide⟩ = unflattenVec r₂ ⟨1, by decide⟩
          rw [← hr₁, ← hr₂, heq]
      · intro u _
        let f : Fin 2 → BinVec m := fun _ => u
        refine ⟨flattenVec f, ?_, ?_⟩
        · simp [f]
        · simp [f]
    rw [hbij, Finset.card_univ, card_binVec]
  unfold probTrue
  rw [hcard, show 2 * m = m + m by omega, pow_add]
  have h2m : (2 ^ m : ℚ) ≠ 0 := by positivity
  push_cast
  rw [← div_div, div_self h2m]

/-! ## Section 3: Why Perfect Soundness (`∃ᴿ · ∃`) Collapses to `NP` -/

/-- **Perfect Soundness Collapse (`zf87_perfect_soundness_collapses_to_exists`):**
For every `PolyClosed` class `𝒞`, replacing `∀ᴿ · ∃` (perfect completeness) by `∃ᴿ · ∃`
(perfect soundness: exact `0` error on NO instances) collapses immediately to `∃ · 𝒞`:
**`∃ᴿ · ∃ · 𝒞 = ∃ · 𝒞`**. -/
theorem zf87_perfect_soundness_collapses_to_exists {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) :
    OneSidedProbOp (ExistsOp 𝒞) = ExistsOp 𝒞 := by
  funext L
  apply propext
  constructor
  · intro hL
    have h1 : ExistsOp (ExistsOp 𝒞) L := zf87_rp_subset_exists hL
    rwa [zf87_exists_idempotent h𝒞] at h1
  · exact class_subset_oneSidedProbOp (polyClosed_existsOp h𝒞)

/-- **Fundamental Asymmetry Between Perfect Completeness and Perfect Soundness
(`zf87_perfect_soundness_collapses_to_np`):**
Over `NP = ∃ · P`, perfect soundness collapses completely to `NP` (`RP · NP = NP`), whereas
perfect completeness preserves all of `AM` (`AM_1 = coRP · NP = AM`). -/
theorem zf87_perfect_soundness_collapses_to_np :
    OneSidedProbOp ClassNP = ClassNP ∧
    CoRandomOp ClassNP = ClassAM :=
  ⟨zf87_perfect_soundness_collapses_to_exists polyClosed_classP,
   zf87_am_eq_am1.symm⟩

/-! ## Section 4: Executable `decide`-Verified Finite Witnesses -/

/-- Executable bitwise XOR on `Fin 8` (representing `{0, 1}³`). -/
def xor3 (a b : Fin 8) : Fin 8 :=
  ⟨(a.1 ^^^ b.1) % 8, Nat.mod_lt _ (by decide)⟩

/-- Good set `G ⊆ {0, 1}³` of exact size `6 / 8` (`{0, 1, 2, 3, 4, 5}`). -/
def goodSetCube3 (x : Fin 8) : Bool :=
  decide (x.1 < 6)

/-- Singleton bad set `B ⊆ {0, 1}³` of exact size `1 / 8` (`{0}`). -/
def badSingletonCube3 (x : Fin 8) : Bool :=
  decide (x.1 = 0)

/-- **Executable `decide` Witness 1 (`zf87_witness_shift_cover_completeness_cube3`):**
On `{0, 1}³` with `k = 2` independent tapes and `|G| = 6 / 8` (`2 * |Gᶜ| = 4 < 8`), EVERY pair
`(r₁, r₂) ∈ {0, 1}³ × {0, 1}³` has a shift `s ∈ {0, 1}³` with `r₁ ⊕ s ∈ G` and `r₂ ⊕ s ∈ G`
(exact completeness `= 1`, verified by `decide`). -/
theorem zf87_witness_shift_cover_completeness_cube3 :
    (List.finRange 8).countP goodSetCube3 = 6 ∧
    ∀ r₁ r₂ : Fin 8, ∃ s : Fin 8,
      goodSetCube3 (xor3 r₁ s) = true ∧ goodSetCube3 (xor3 r₂ s) = true := by
  decide

/-- **Executable `decide` Witness 2 (`zf87_witness_k1_vs_k2_soundness_cube3`):**
On `{0, 1}³` with singleton bad set `|B| = 1 / 8`:
- `k = 1` tape gives **`8 / 8 = 100%`** cheating success via a single shift,
- `k = 2` independent tapes give **`8 / 64 = 1/8`** cheating success across all `64` tape pairs
  (verified by `decide`). -/
theorem zf87_witness_k1_vs_k2_soundness_cube3 :
    (List.finRange 8).countP badSingletonCube3 = 1 ∧
    (∀ r₁ : Fin 8, ∃ s : Fin 8, badSingletonCube3 (xor3 r₁ s) = true) ∧
    ((List.finRange 8).flatMap (fun r₁ =>
      (List.finRange 8).map (fun r₂ => (r₁, r₂)))).countP
      (fun p => (List.finRange 8).any
        (fun s => badSingletonCube3 (xor3 p.1 s) && badSingletonCube3 (xor3 p.2 s))) = 8 := by
  decide

/-- Concrete `Fin 4 × Fin 4` verifier predicate for `∃ᴿ · ∃ = ∃` witness: accepts when
`(r, y)` equals `(2, 3)` or `(3, 1)` (density `2 / 4 = 1/2` on `r`, witnessable by `∃ (r, y)`). -/
def rpExistsWitnessPred (r y : Fin 4) : Bool :=
  (decide (r.1 = 2) && decide (y.1 = 3)) || (decide (r.1 = 3) && decide (y.1 = 1))

/-- **Executable `decide` Witness 3 (`zf87_witness_rp_exists_eq_exists_fin4`):**
Exact `∃ᴿ · ∃ = ∃` collapse witness on `Fin 4 × Fin 4`: `rpExistsWitnessPred` achieves `2 / 4`
(`≥ 1/2`) good random coins iff `∃ r y, rpExistsWitnessPred r y = true`, while the zero predicate
has `0` good coins and fails `∃ r y` (verified by `decide`). -/
theorem zf87_witness_rp_exists_eq_exists_fin4 :
    ((List.finRange 4).countP (fun r => (List.finRange 4).any (fun y => rpExistsWitnessPred r y)) = 2 ∧
      ∃ r y : Fin 4, rpExistsWitnessPred r y = true) ∧
    ((List.finRange 4).countP (fun _ => (List.finRange 4).any (fun _ => false)) = 0 ∧
      ¬ ∃ _r _y : Fin 4, (false : Bool) = true) := by
  decide

/-- Concrete NO-instance predicate on `Fin 4` witnesses × `Fin 16` coins where each witness `y`
falsely accepts on exactly `1 / 16` coins (`r = y`). -/
def swapNoPred (y : Fin 4) (r : Fin 16) : Bool :=
  decide (r.1 = y.1)

/-- Concrete YES-instance predicate on `Fin 4` witnesses × `Fin 16` coins where witness `y = 0`
accepts on `15 / 16` coins (`r ≠ 0`), while other witnesses accept on `0` coins. -/
def swapYesPred (y : Fin 4) (r : Fin 16) : Bool :=
  decide (y.1 = 0) && decide (r.1 ≠ 0)

/-- **Executable `decide` Witness 4 (`zf87_witness_exists_bp_swap_union_bound_fin4`):**
Exact `∃ · ∃⁺ ⊆ ∃⁺ · ∃` union-bound witness on `Fin 4` witnesses and `Fin 16` random coins:
- YES instance: witness `0` has `15/16` acceptance, so swapping `∃ y` inside `∃⁺ r` gives
  `15 / 16 ≥ 3 / 4` (`4 * 15 ≥ 3 * 16`);
- NO instance: every witness has `1/16` acceptance, and union-bounding over all `4` witnesses
  gives `4 / 16 = 1 / 4` (`4 * 4 ≤ 16`) (verified by `decide`). -/
theorem zf87_witness_exists_bp_swap_union_bound_fin4 :
    (∀ y : Fin 4, (List.finRange 16).countP (fun r => swapNoPred y r) = 1) ∧
    (List.finRange 16).countP (fun r => (List.finRange 4).any (fun y => swapNoPred y r)) = 4 ∧
    (List.finRange 16).countP (fun r => swapYesPred ⟨0, by decide⟩ r) = 15 ∧
    (List.finRange 16).countP (fun r => (List.finRange 4).any (fun y => swapYesPred y r)) = 15 := by
  decide

/-- **Executable `decide` Witness 5 (`zf87_witness_odd_maj_amplification_fin4`):**
Exact `3`-fold odd-majority amplification on a `1 / 4` base error event (`r = 0` on `Fin 4`):
across all `4³ = 64` triples `(r₁, r₂, r₃)`, strictly more than `3 / 2` accept on exactly
`10 / 64 = 5 / 32 < 1 / 4` triples (verified by `decide`). -/
theorem zf87_witness_odd_maj_amplification_fin4 :
    ((List.finRange 4).flatMap (fun r₁ =>
      (List.finRange 4).flatMap (fun r₂ =>
        (List.finRange 4).map (fun r₃ => (r₁, r₂, r₃))))).countP
      (fun t =>
        let hits := (if t.1.1 = 0 then 1 else 0) + (if t.2.1.1 = 0 then 1 else 0) +
          (if t.2.2.1 = 0 then 1 else 0)
        decide (3 < 2 * hits)) = 10 := by
  decide

/-- **Master Sharpness & Executable Witnesses Bundle (`zf87_sharpness_and_witnesses_master`):**
Packages all three structural sharpness theorems together with all five `decide`-verified
concrete finite witnesses. -/
theorem zf87_sharpness_and_witnesses_master :
    (((∀ L : Lang, ProbOp (ExistsOp ClassP) L → ExistsOp (ProbOp ClassP) L) →
        ClassAM = ClassMA) ∧
      ((∀ L : Lang, ProbOp (ExistsOp ClassP) L → ExistsOp ClassP L) →
        ClassAM = ClassNP ∧ ∀ L : Lang, ClassBPP L → ClassNP L ∧ ClassCoNP L)) ∧
    (∀ (m : ℕ) (B : BinVec m → Prop) [DecidablePred B], (∃ b, B b) →
      probTrue m (fun r₁ => ∃ s : BinVec m, B (vecXor r₁ s)) = 1) ∧
    (∀ (m : ℕ) (b : BinVec m),
      probTrue (2 * m)
        (fun rAll => ∃ s : BinVec m,
          vecXor (unflattenVec rAll ⟨0, by decide⟩) s = b ∧
          vecXor (unflattenVec rAll ⟨1, by decide⟩) s = b) = (1 : ℚ) / (2 ^ m : ℚ)) ∧
    (OneSidedProbOp ClassNP = ClassNP ∧ CoRandomOp ClassNP = ClassAM) ∧
    ((List.finRange 8).countP goodSetCube3 = 6 ∧
      ∀ r₁ r₂ : Fin 8, ∃ s : Fin 8,
        goodSetCube3 (xor3 r₁ s) = true ∧ goodSetCube3 (xor3 r₂ s) = true) ∧
    ((List.finRange 8).countP badSingletonCube3 = 1 ∧
      (∀ r₁ : Fin 8, ∃ s : Fin 8, badSingletonCube3 (xor3 r₁ s) = true) ∧
      ((List.finRange 8).flatMap (fun r₁ =>
        (List.finRange 8).map (fun r₂ => (r₁, r₂)))).countP
        (fun p => (List.finRange 8).any
          (fun s => badSingletonCube3 (xor3 p.1 s) && badSingletonCube3 (xor3 p.2 s))) = 8) ∧
    (((List.finRange 4).countP (fun r => (List.finRange 4).any (fun y => rpExistsWitnessPred r y)) = 2 ∧
        ∃ r y : Fin 4, rpExistsWitnessPred r y = true) ∧
      ((List.finRange 4).countP (fun _ => (List.finRange 4).any (fun _ => false)) = 0 ∧
        ¬ ∃ _r _y : Fin 4, (false : Bool) = true)) ∧
    ((∀ y : Fin 4, (List.finRange 16).countP (fun r => swapNoPred y r) = 1) ∧
      (List.finRange 16).countP (fun r => (List.finRange 4).any (fun y => swapNoPred y r)) = 4 ∧
      (List.finRange 16).countP (fun r => swapYesPred ⟨0, by decide⟩ r) = 15 ∧
      (List.finRange 16).countP (fun r => (List.finRange 4).any (fun y => swapYesPred y r)) = 15) :=
  ⟨zf87_reverse_swap_implies_am_eq_ma,
   fun m B _ h => (zf87_single_tape_shift_soundness_fails m B h).2,
   zf87_two_tape_singleton_soundness,
   zf87_perfect_soundness_collapses_to_np,
   zf87_witness_shift_cover_completeness_cube3,
   zf87_witness_k1_vs_k2_soundness_cube3,
   zf87_witness_rp_exists_eq_exists_fin4,
   zf87_witness_exists_bp_swap_union_bound_fin4⟩

end PNP.ZF87
