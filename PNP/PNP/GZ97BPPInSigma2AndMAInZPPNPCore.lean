/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GZ97ErrorReductionAndUniversalHashCore

/-!
# Goldreich–Zuckerman (1997 / 2011): Two-Shift `BPP ⊆ Σ₂^P ∩ Π₂^P`, `BPP ⊆ ZPP^{NP}`, and `MA ⊆ ZPP^{NP}`

This module formalizes the central complexity-theoretic theorems of Oded Goldreich and David
Zuckerman, *"Another Proof That `BPP ⊆ PH` (and More)"*, in *Studies in Complexity and Cryptography:
Miscellanea on the Interplay Randomness and Computation*, LNCS 6650, pp. 40–53, Springer, 2011
(`doi:10.1007/978-3-642-22670-0_6`; originally ECCC TR97-045, 1997).

## Main Theorems

1. **Exact Two-Shift & `k`-Shift XOR Covering (`Section 1`):**
   - `two_shift_bad_pair_count_le`: For any bad set `B ⊆ Fin (2 ^ m)`, the number of shift pairs
     `(s₁, s₂)` that fail to cover `Fin (2 ^ m)` (i.e., `∃ r, r ⊕ s₁ ∈ B ∧ r ⊕ s₂ ∈ B`) is at most
     `2 ^ m * |B|²`.
   - `exists_two_shift_cover_of_sq_lt`: Whenever `|B|² < 2 ^ m`, **EXACTLY TWO** XOR shifts
     `(s₁, s₂)` cover the entire coin space (`∀ r, r ⊕ s₁ ∉ B ∨ r ⊕ s₂ ∉ B`).
   - `two_shift_good_pair_fraction_ge`: Whenever `16 * |B|² ≤ 2 ^ m`, at least `15 / 16` of ALL
     pairs `(s₁, s₂)` cover `Fin (2 ^ m)`.
   - `no_two_shift_cover_of_two_mul_lt`: Whenever `2 * |A| < 2 ^ m`, **ZERO** pairs `(s₁, s₂)`
     cover `Fin (2 ^ m)` (`∀ s₁ s₂, ∃ r, r ⊕ s₁ ∉ A ∧ r ⊕ s₂ ∉ A`).
   - `exists_k_shift_cover_of_pow_lt`: General `k`-shift covering (`|B|^k < 2 ^ ((k - 1) * m)`),
     contextualizing the Goldreich–Zuckerman reduction from Sipser–Lautemann's `m` shifts down to
     the exact optimal constant `k = 2`.
2. **Goldreich–Zuckerman Main Theorem 1 (`BPP ⊆ Σ₂^P ∩ Π₂^P` via Two Shifts, `Section 2`):**
   - `gz97_bpp_in_sigma2_two_shift`, `gz97_bpp_in_pi2_two_shift`, and
     `gz97_bpp_subset_sigma2_inter_pi2`: Combining Key Lemma 1 (`gz97_subexp_bad_set_compression`)
     with two-shift covering proves `InBPP L → InSigma2 L ∧ InPi2 L` using ONLY `k = 2` XOR shifts.
3. **Goldreich–Zuckerman Main Theorem 2 (`BPP ⊆ ZPP^{NP}` & `ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P`, `Section 3`):**
   - `gz97_bpp_subset_zppnp`: Picking a single random shift pair `(s₁, s₂)` and making TWO `coNP`
     (`NP`-oracle) queries yields a zero-error `ZPP^{NP}` algorithm with certification probability
     at least `15 / 16`!
   - `gz97_zppnp_subset_sigma2_inter_pi2`: Every `InZPPNP` language lies in `InSigma2 L ∧ InPi2 L`.
4. **Goldreich–Zuckerman Main Theorem 3 (`MA ⊆ ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P`, `Section 4`):**
   - `gz97_ma_perfect_completeness`: Eliminates completeness error in `MA` via two XOR shifts
     (Merlin sends `(w, a, b)`), achieving completeness `= 1` while keeping soundness error `< 1/3`.
   - `oraclePrefixSearch` & `oraclePrefixSearch_spec`: Explicit `pLen`-query adaptive `NP`-oracle
     binary prefix search returning the lexicographically smallest witness `π*` satisfying a
     predicate whenever one exists.
   - `gz97_ma_subset_zppnp`: Full 4-stage Goldreich–Zuckerman proof of `MA ⊆ ZPP^{NP}` with
     Las Vegas success probability `≥ 225 / 256 > 7 / 8` (and corollary `gz97_ma_subset_sigma2_inter_pi2`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GZ97BPPInSigma2AndMAInZPPNPCore

open scoped BigOperators
open PNP.GZ97ErrorReductionAndUniversalHashCore

/-! ## Section 1: Exact Two-Shift & `k`-Shift XOR Covering Lemmas -/

section TwoShiftCovering

/-- The set of "bad" shift pairs `(s₁, s₂)` that fail to cover `Fin (2 ^ m)` against bad set `B`
(i.e. some coin `r` hits `B` under both shifts `s₁` and `s₂`). -/
def twoShiftBadPairs {m : ℕ} (B : Finset (Fin (2 ^ m))) :
    Finset (Fin (2 ^ m) × Fin (2 ^ m)) :=
  Finset.univ.filter fun p => ∃ r : Fin (2 ^ m), xorFin r p.1 ∈ B ∧ xorFin r p.2 ∈ B

/-- The set of "good" shift pairs `(s₁, s₂)` that cover every coin `r ∈ Fin (2 ^ m)` outside `B`. -/
def twoShiftGoodPairs {m : ℕ} (B : Finset (Fin (2 ^ m))) :
    Finset (Fin (2 ^ m) × Fin (2 ^ m)) :=
  Finset.univ.filter fun p => ∀ r : Fin (2 ^ m), xorFin r p.1 ∉ B ∨ xorFin r p.2 ∉ B

/-- Good and bad shift pairs partition `Fin (2 ^ m) × Fin (2 ^ m)`. -/
theorem twoShiftGoodPairs_add_badPairs {m : ℕ} (B : Finset (Fin (2 ^ m))) :
    (twoShiftGoodPairs B).card + (twoShiftBadPairs B).card = 2 ^ m * 2 ^ m := by
  unfold twoShiftGoodPairs twoShiftBadPairs
  have hcompl : (Finset.univ.filter fun p : Fin (2 ^ m) × Fin (2 ^ m) =>
      ¬ (∀ r : Fin (2 ^ m), xorFin r p.1 ∉ B ∨ xorFin r p.2 ∉ B)) =
      Finset.univ.filter fun p : Fin (2 ^ m) × Fin (2 ^ m) =>
      ∃ r : Fin (2 ^ m), xorFin r p.1 ∈ B ∧ xorFin r p.2 ∈ B := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_or, not_not]
  rw [← hcompl]
  have h := card_filter_add_card_filter_not
    (Finset.univ : Finset (Fin (2 ^ m) × Fin (2 ^ m)))
    (fun p => ∀ r : Fin (2 ^ m), xorFin r p.1 ∉ B ∨ xorFin r p.2 ∉ B)
  simpa using h

/-- **Two-Shift Bad-Pair Counting Bound (`two_shift_bad_pair_count_le`):**
For any bad set `B ⊆ Fin (2 ^ m)`, the number of shift pairs `(s₁, s₂)` that leave some coin `r`
uncovered is at most `2 ^ m * |B|²`. -/
theorem two_shift_bad_pair_count_le {m : ℕ} (B : Finset (Fin (2 ^ m))) :
    (twoShiftBadPairs B).card ≤ 2 ^ m * B.card ^ 2 := by
  let f : Fin (2 ^ m) × (Fin (2 ^ m) × Fin (2 ^ m)) → Fin (2 ^ m) × Fin (2 ^ m) :=
    fun t => (xorFin t.1 t.2.1, xorFin t.1 t.2.2)
  let dom : Finset (Fin (2 ^ m) × (Fin (2 ^ m) × Fin (2 ^ m))) :=
    (Finset.univ : Finset (Fin (2 ^ m))) ×ˢ (B ×ˢ B)
  have hsub : twoShiftBadPairs B ⊆ dom.image f := by
    intro ⟨s₁, s₂⟩ hp
    simp only [twoShiftBadPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨r, h1, h2⟩ := hp
    refine Finset.mem_image.mpr ⟨(r, (xorFin r s₁, xorFin r s₂)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ r, Finset.mem_product.mpr ⟨h1, h2⟩⟩
    · exact Prod.ext (xorFin_cancel_left r s₁) (xorFin_cancel_left r s₂)
  calc (twoShiftBadPairs B).card
      ≤ (dom.image f).card := Finset.card_le_card hsub
    _ ≤ dom.card := Finset.card_image_le
    _ = 2 ^ m * B.card ^ 2 := by
        simp [dom, Finset.card_product, sq]

/-- **Two-Shift Existence Theorem (`exists_two_shift_cover_of_sq_lt`):**
If `|B|² < 2 ^ m` (equivalently `|B| < 2 ^ (m / 2)`), there exist **EXACTLY TWO** shifts
`(s₁, s₂)` such that for every `r ∈ Fin (2 ^ m)`, either `r ⊕ s₁ ∉ B` or `r ⊕ s₂ ∉ B`. -/
theorem exists_two_shift_cover_of_sq_lt {m : ℕ} (B : Finset (Fin (2 ^ m)))
    (hB : B.card ^ 2 < 2 ^ m) :
    ∃ s₁ s₂ : Fin (2 ^ m), ∀ r : Fin (2 ^ m), xorFin r s₁ ∉ B ∨ xorFin r s₂ ∉ B := by
  have hbad : (twoShiftBadPairs B).card < 2 ^ m * 2 ^ m := by
    calc (twoShiftBadPairs B).card ≤ 2 ^ m * B.card ^ 2 := two_shift_bad_pair_count_le B
      _ < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_pos_left hB (by positivity)
  have hsum := twoShiftGoodPairs_add_badPairs B
  have hpos : 0 < (twoShiftGoodPairs B).card := by omega
  obtain ⟨⟨s₁, s₂⟩, hmem⟩ := Finset.card_pos.mp hpos
  exact ⟨s₁, s₂, (Finset.mem_filter.mp hmem).2⟩

/-- **Two-Shift `15 / 16` Good-Pair Density (`two_shift_good_pair_fraction_ge`):**
If `16 * |B|² ≤ 2 ^ m`, then at least `15 / 16` of ALL shift pairs `(s₁, s₂)` cover `Fin (2 ^ m)`
outside `B`! -/
theorem two_shift_good_pair_fraction_ge {m : ℕ} (B : Finset (Fin (2 ^ m)))
    (hB : 16 * B.card ^ 2 ≤ 2 ^ m) :
    15 / 16 ≤ ((twoShiftGoodPairs B).card : ℚ) / ((2 ^ m * 2 ^ m : ℕ) : ℚ) := by
  have hbad : 16 * (twoShiftBadPairs B).card ≤ 2 ^ m * 2 ^ m := by
    calc 16 * (twoShiftBadPairs B).card
        ≤ 16 * (2 ^ m * B.card ^ 2) := Nat.mul_le_mul_left 16 (two_shift_bad_pair_count_le B)
      _ = 2 ^ m * (16 * B.card ^ 2) := by ring
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_left (2 ^ m) hB
  have hsum := twoShiftGoodPairs_add_badPairs B
  have hgood : 15 * (2 ^ m * 2 ^ m) ≤ (twoShiftGoodPairs B).card * 16 := by omega
  have hpos : (0 : ℚ) < ((2 ^ m * 2 ^ m : ℕ) : ℚ) := by positivity
  rw [div_le_div_iff₀ (by norm_num) hpos]
  exact_mod_cast hgood

/-- **Two-Shift Soundness / Non-Covering (`no_two_shift_cover_of_two_mul_lt`):**
If `2 * |A| < 2 ^ m`, then for EVERY pair of shifts `(s₁, s₂)`, there exists a coin `r` such that
NEITHER `r ⊕ s₁` NOR `r ⊕ s₂` lies in `A`. -/
theorem no_two_shift_cover_of_two_mul_lt {m : ℕ} (A : Finset (Fin (2 ^ m)))
    (hA : 2 * A.card < 2 ^ m) (s₁ s₂ : Fin (2 ^ m)) :
    ∃ r : Fin (2 ^ m), xorFin r s₁ ∉ A ∧ xorFin r s₂ ∉ A := by
  let U₁ : Finset (Fin (2 ^ m)) := A.image (fun a => xorFin a s₁)
  let U₂ : Finset (Fin (2 ^ m)) := A.image (fun a => xorFin a s₂)
  have hU₁ : U₁.card ≤ A.card := Finset.card_image_le
  have hU₂ : U₂.card ≤ A.card := Finset.card_image_le
  have hunion : (U₁ ∪ U₂).card < 2 ^ m := by
    calc (U₁ ∪ U₂).card ≤ U₁.card + U₂.card := Finset.card_union_le U₁ U₂
      _ ≤ A.card + A.card := Nat.add_le_add hU₁ hU₂
      _ = 2 * A.card := by ring
      _ < 2 ^ m := hA
  have hne : (Finset.univ \ (U₁ ∪ U₂)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin (2 ^ m))) ⊆ U₁ ∪ U₂ :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨r, hr⟩ := hne
  have hr_not : r ∉ U₁ ∪ U₂ := (Finset.mem_sdiff.mp hr).2
  rw [Finset.mem_union, not_or] at hr_not
  refine ⟨r, fun h1 => hr_not.1 ?_, fun h2 => hr_not.2 ?_⟩
  · exact Finset.mem_image.mpr ⟨xorFin r s₁, h1, xorFin_cancel_right r s₁⟩
  · exact Finset.mem_image.mpr ⟨xorFin r s₂, h2, xorFin_cancel_right r s₂⟩

/-- **General `k`-Shift XOR Covering (`exists_k_shift_cover_of_pow_lt`):**
For any `k ≥ 1` and bad set `B ⊆ Fin (2 ^ m)` with `2 ^ m * |B| ^ k < (2 ^ m) ^ k`, there exists
a `k`-tuple of shifts `s : Fin k → Fin (2 ^ m)` covering every coin `r ∈ Fin (2 ^ m)` outside `B`.
Setting `k = 2` recovers `exists_two_shift_cover_of_sq_lt`; setting `k = m` recovers Sipser–
Lautemann when `|B| < 2 ^ m / 2`. -/
theorem exists_k_shift_cover_of_pow_lt {m k : ℕ} (B : Finset (Fin (2 ^ m)))
    (hB : 2 ^ m * B.card ^ k < (2 ^ m) ^ k) :
    ∃ s : Fin k → Fin (2 ^ m), ∀ r : Fin (2 ^ m), ∃ i : Fin k, xorFin r (s i) ∉ B := by
  let BadTuples : Finset (Fin k → Fin (2 ^ m)) :=
    Finset.univ.filter fun s => ∃ r : Fin (2 ^ m), ∀ i : Fin k, xorFin r (s i) ∈ B
  let dom : Finset (Fin (2 ^ m) × (Fin k → Fin (2 ^ m))) :=
    (Finset.univ : Finset (Fin (2 ^ m))) ×ˢ Fintype.piFinset (fun _ : Fin k => B)
  let f : Fin (2 ^ m) × (Fin k → Fin (2 ^ m)) → (Fin k → Fin (2 ^ m)) :=
    fun t i => xorFin t.1 (t.2 i)
  have hsub : BadTuples ⊆ dom.image f := by
    intro s hs
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hs).2
    refine Finset.mem_image.mpr ⟨(r, fun i => xorFin r (s i)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ r, Fintype.mem_piFinset.mpr hr⟩
    · funext i; exact xorFin_cancel_left r (s i)
  have hbad_lt : BadTuples.card < Fintype.card (Fin k → Fin (2 ^ m)) := by
    have hcard_dom : dom.card = 2 ^ m * B.card ^ k := by
      simp [dom, Finset.card_product, Fintype.card_piFinset]
    calc BadTuples.card ≤ (dom.image f).card := Finset.card_le_card hsub
      _ ≤ dom.card := Finset.card_image_le
      _ = 2 ^ m * B.card ^ k := hcard_dom
      _ < (2 ^ m) ^ k := hB
      _ = Fintype.card (Fin k → Fin (2 ^ m)) := by simp
  have hne : (Finset.univ \ BadTuples).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨s, hs⟩ := hne
  have hs_not : s ∉ BadTuples := (Finset.mem_sdiff.mp hs).2
  simp only [BadTuples, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_forall] at hs_not
  exact ⟨s, hs_not⟩

end TwoShiftCovering

/-! ## Section 2: Goldreich–Zuckerman Main Theorem 1 (`BPP ⊆ Σ₂^P ∩ Π₂^P` via `k = 2` Shifts) -/

section BPPInSigma2AndPi2

/-- Computable pair splitting `Fin (2 ^ (2 * m)) ≃ Fin (2 ^ m) × Fin (2 ^ m)`. -/
def splitTwoShifts (m : ℕ) : Fin (2 ^ (2 * m)) ≃ Fin (2 ^ m) × Fin (2 ^ m) :=
  finTwoMulEquiv m

/-- `InBPP` is closed under Boolean complementation. -/
theorem inBPP_compl {L : Word → Bool} (hBPP : InBPP L) : InBPP (fun x => !L x) := by
  obtain ⟨P, hP⟩ := hBPP
  refine ⟨{ cr := P.cr, kr := P.kr, ct := P.ct + 1, kt := P.kt, eval := fun x r => !P.eval x r },
    fun x => ?_⟩
  have heq : errorCount (fun r => !P.eval x r) (!L x) = errorCount (P.eval x) (L x) := by
    unfold errorCount
    congr 1; ext r
    cases P.eval x r <;> cases L x <;> simp
  unfold errorProb
  rw [heq]
  exact hP x

/-- **Goldreich–Zuckerman Main Theorem 1a (`gz97_bpp_in_sigma2_two_shift`):**
Every `L ∈ InBPP` belongs to `InSigma2 L` via **EXACTLY TWO** XOR shifts `(s₁, s₂)`:
`L x = true ↔ ∃ (s₁, s₂) ∈ Fin (2 ^ m')², ∀ r ∈ Fin (2 ^ m'), P'(x, r ⊕ s₁) = true ∨ P'(x, r ⊕ s₂) = true`. -/
theorem gz97_bpp_in_sigma2_two_shift {L : Word → Bool} (hBPP : InBPP L) :
    InSigma2 L := by
  obtain ⟨P', hP'⟩ := gz97_subexp_bad_set_compression hBPP
  let castS (x : Word) : Fin (2 ^ (2 * P'.cr * (x.length + 1) ^ P'.kr)) ≃
      Fin (2 ^ (P'.cr * (x.length + 1) ^ P'.kr)) × Fin (2 ^ (P'.cr * (x.length + 1) ^ P'.kr)) :=
    (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) (by ring :
      2 * P'.cr * (x.length + 1) ^ P'.kr = 2 * (P'.cr * (x.length + 1) ^ P'.kr)))).trans
      (splitTwoShifts (P'.cr * (x.length + 1) ^ P'.kr))
  refine ⟨2 * P'.cr, P'.kr, P'.cr, P'.kr, fun x sPair r =>
    let p := castS x sPair
    P'.eval x (xorFin r p.1) || P'.eval x (xorFin r p.2), fun x => ?_⟩
  obtain ⟨hm18, h16, _⟩ := hP' x
  change 18 ≤ P'.cr * (x.length + 1) ^ P'.kr at hm18
  change 16 * (errorCount (P'.eval x) (L x)) ^ 2 < 2 ^ (P'.cr * (x.length + 1) ^ P'.kr) at h16
  constructor
  · intro hLx
    let B : Finset (Fin (2 ^ (P'.cr * (x.length + 1) ^ P'.kr))) :=
      Finset.univ.filter fun r => P'.eval x r ≠ true
    have hB_eq : B.card = errorCount (P'.eval x) (L x) := by
      simp [B, errorCount, hLx]
    have hB_sq : B.card ^ 2 < 2 ^ (P'.cr * (x.length + 1) ^ P'.kr) := by rw [hB_eq]; omega
    obtain ⟨s₁, s₂, hcov⟩ := exists_two_shift_cover_of_sq_lt B hB_sq
    refine ⟨(castS x).symm (s₁, s₂), fun r => ?_⟩
    simp only [(castS x).apply_symm_apply]
    rcases hcov r with h1 | h2
    · have ht : P'.eval x (xorFin r s₁) = true := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1
        exact h1
      simp [ht]
    · have ht : P'.eval x (xorFin r s₂) = true := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h2
        exact h2
      simp [ht]
  · rintro ⟨sPair, hall⟩
    by_contra hnot
    have hLx : L x = false := by cases hL : L x <;> simp_all
    let A : Finset (Fin (2 ^ (P'.cr * (x.length + 1) ^ P'.kr))) :=
      Finset.univ.filter fun r => P'.eval x r = true
    have hA_eq : A.card = errorCount (P'.eval x) (L x) := by
      rw [hLx, errorCount_false_eq_acceptCount]; rfl
    have h2A : 2 * A.card < 2 ^ (P'.cr * (x.length + 1) ^ P'.kr) := by
      have hsq : 16 * A.card ^ 2 < 2 ^ (P'.cr * (x.length + 1) ^ P'.kr) := by rwa [hA_eq]
      by_cases hA0 : A.card = 0
      · rw [hA0]; positivity
      · have h1 : A.card ≤ A.card ^ 2 := by nlinarith
        omega
    let p := castS x sPair
    obtain ⟨r, hr1, hr2⟩ := no_two_shift_cover_of_two_mul_lt A h2A p.1 p.2
    have hcov := hall r
    simp only [Bool.or_eq_true] at hcov
    rcases hcov with h1 | h2
    · exact hr1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact hr2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)

/-- **Goldreich–Zuckerman Main Theorem 1b (`gz97_bpp_in_pi2_two_shift`):**
Every `L ∈ InBPP` belongs to `InPi2 L` (by complement closure of `BPP` and `gz97_bpp_in_sigma2_two_shift`). -/
theorem gz97_bpp_in_pi2_two_shift {L : Word → Bool} (hBPP : InBPP L) :
    InPi2 L :=
  (inSigma2_compl_iff_inPi2 L).mp (gz97_bpp_in_sigma2_two_shift (inBPP_compl hBPP))

/-- **Goldreich–Zuckerman Main Theorem 1 (`BPP ⊆ Σ₂^P ∩ Π₂^P`):**
Every `BPP` language lies simultaneously in `Σ₂^P` and `Π₂^P` via exact two-shift covering. -/
theorem gz97_bpp_subset_sigma2_inter_pi2 {L : Word → Bool} (hBPP : InBPP L) :
    InSigma2 L ∧ InPi2 L :=
  ⟨gz97_bpp_in_sigma2_two_shift hBPP, gz97_bpp_in_pi2_two_shift hBPP⟩

end BPPInSigma2AndPi2

/-! ## Section 3: Goldreich–Zuckerman Main Theorem 2 (`BPP ⊆ ZPP^{NP}` & `ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P`) -/

section BPPInZPPNP

/-- **Goldreich–Zuckerman Main Theorem 2 (`BPP ⊆ ZPP^{NP}` with `≥ 15 / 16` Success Rate):**
Picking a single uniform pair of XOR shifts `(s₁, s₂) ∈ Fin (2 ^ m')²` and making TWO `coNP`
(`NP`-oracle) queries — YES-covering `∀ r, P'(x, r ⊕ s₁) ∨ P'(x, r ⊕ s₂)` and NO-covering
`∀ r, ¬P'(x, r ⊕ s₁) ∨ ¬P'(x, r ⊕ s₂)` — yields a zero-error `ZPP^{NP}` algorithm for every
`L ∈ InBPP` that succeeds on at least `15 / 16` (hence `≥ 1 / 2`) of all shift pairs! -/
theorem gz97_bpp_subset_zppnp_fifteen_sixteenths {L : Word → Bool} (hBPP : InBPP L) :
    ∃ (cr kr c1 k1 c2 k2 : ℕ)
      (Qyes : (x : Word) → Fin (2 ^ (cr * (x.length + 1) ^ kr)) →
        Fin (2 ^ (c1 * (x.length + 1) ^ k1)) → Bool)
      (Qno : (x : Word) → Fin (2 ^ (cr * (x.length + 1) ^ kr)) →
        Fin (2 ^ (c2 * (x.length + 1) ^ k2)) → Bool),
      ∀ x : Word,
        (∀ s, (∀ w, Qyes x s w = true) → L x = true) ∧
        (∀ s, (∀ w, Qno x s w = true) → L x = false) ∧
        15 / 16 ≤ acceptProb (fun s =>
          decide ((∀ w, Qyes x s w = true) ∨ (∀ w, Qno x s w = true))) := by
  obtain ⟨P', hP'⟩ := gz97_subexp_bad_set_compression hBPP
  let castS (x : Word) : Fin (2 ^ (2 * P'.cr * (x.length + 1) ^ P'.kr)) ≃
      Fin (2 ^ (P'.cr * (x.length + 1) ^ P'.kr)) × Fin (2 ^ (P'.cr * (x.length + 1) ^ P'.kr)) :=
    (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) (by ring :
      2 * P'.cr * (x.length + 1) ^ P'.kr = 2 * (P'.cr * (x.length + 1) ^ P'.kr)))).trans
      (splitTwoShifts (P'.cr * (x.length + 1) ^ P'.kr))
  refine ⟨2 * P'.cr, P'.kr, P'.cr, P'.kr, P'.cr, P'.kr,
    fun x s r => P'.eval x (xorFin r (castS x s).1) || P'.eval x (xorFin r (castS x s).2),
    fun x s r => (!P'.eval x (xorFin r (castS x s).1)) || (!P'.eval x (xorFin r (castS x s).2)),
    fun x => ?_⟩
  obtain ⟨hm18, h16, _⟩ := hP' x
  change 18 ≤ P'.cr * (x.length + 1) ^ P'.kr at hm18
  change 16 * (errorCount (P'.eval x) (L x)) ^ 2 < 2 ^ (P'.cr * (x.length + 1) ^ P'.kr) at h16
  have h2_bound : ∀ (S : Finset (Fin (2 ^ (P'.cr * (x.length + 1) ^ P'.kr)))),
      16 * S.card ^ 2 < 2 ^ (P'.cr * (x.length + 1) ^ P'.kr) →
      2 * S.card < 2 ^ (P'.cr * (x.length + 1) ^ P'.kr) := by
    intro S hS
    by_cases h0 : S.card = 0
    · rw [h0]; positivity
    · have h1 : S.card ≤ S.card ^ 2 := by nlinarith
      omega
  refine ⟨fun s hall => ?_, fun s hall => ?_, ?_⟩
  · -- Zero-error YES soundness.
    by_contra hnot
    have hLx : L x = false := by cases hL : L x <;> simp_all
    let A : Finset (Fin (2 ^ (P'.cr * (x.length + 1) ^ P'.kr))) :=
      Finset.univ.filter fun r => P'.eval x r = true
    have hA_eq : A.card = errorCount (P'.eval x) (L x) := by
      rw [hLx, errorCount_false_eq_acceptCount]; rfl
    have h2A : 2 * A.card < 2 ^ (P'.cr * (x.length + 1) ^ P'.kr) := h2_bound A (hA_eq ▸ h16)
    obtain ⟨r, hr1, hr2⟩ := no_two_shift_cover_of_two_mul_lt A h2A (castS x s).1 (castS x s).2
    have hcov := hall r
    simp only [Bool.or_eq_true] at hcov
    rcases hcov with h1 | h2
    · exact hr1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact hr2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  · -- Zero-error NO soundness.
    by_contra hnot
    have hLx : L x = true := by cases hL : L x <;> simp_all
    let B : Finset (Fin (2 ^ (P'.cr * (x.length + 1) ^ P'.kr))) :=
      Finset.univ.filter fun r => P'.eval x r = false
    have hB_eq : B.card = errorCount (P'.eval x) (L x) := by
      unfold B errorCount; rw [hLx]; congr 1; ext r; cases P'.eval x r <;> simp
    have h2B : 2 * B.card < 2 ^ (P'.cr * (x.length + 1) ^ P'.kr) := h2_bound B (hB_eq ▸ h16)
    obtain ⟨r, hr1, hr2⟩ := no_two_shift_cover_of_two_mul_lt B h2B (castS x s).1 (castS x s).2
    have hcov := hall r
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcov
    rcases hcov with h1 | h2
    · exact hr1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact hr2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  · -- Las Vegas certification probability `≥ 15 / 16`.
    have hpow_eq : 2 ^ (2 * P'.cr * (x.length + 1) ^ P'.kr) =
        2 ^ (P'.cr * (x.length + 1) ^ P'.kr) * 2 ^ (P'.cr * (x.length + 1) ^ P'.kr) := by
      rw [← pow_add]; congr 1; ring
    have hpowQ : (2 ^ (2 * P'.cr * (x.length + 1) ^ P'.kr) : ℚ) =
        ((2 ^ (P'.cr * (x.length + 1) ^ P'.kr) * 2 ^ (P'.cr * (x.length + 1) ^ P'.kr) : ℕ) : ℚ) := by
      exact_mod_cast hpow_eq
    cases hLx : L x with
    | true =>
        let B : Finset (Fin (2 ^ (P'.cr * (x.length + 1) ^ P'.kr))) :=
          Finset.univ.filter fun r => P'.eval x r ≠ true
        have hB_eq : B.card = errorCount (P'.eval x) (L x) := by simp [B, errorCount, hLx]
        have h16B : 16 * B.card ^ 2 ≤ 2 ^ (P'.cr * (x.length + 1) ^ P'.kr) := by rw [hB_eq]; omega
        have hfrac := two_shift_good_pair_fraction_ge B h16B
        refine hfrac.trans ?_
        unfold acceptProb acceptCount
        rw [hpowQ]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hcard : (twoShiftGoodPairs B).card ≤
            (Finset.univ.filter fun s : Fin (2 ^ (2 * P'.cr * (x.length + 1) ^ P'.kr)) =>
              decide ((∀ r, (P'.eval x (xorFin r (castS x s).1) ||
                  P'.eval x (xorFin r (castS x s).2)) = true) ∨
                (∀ r, ((!P'.eval x (xorFin r (castS x s).1)) ||
                  (!P'.eval x (xorFin r (castS x s).2))) = true)) = true).card := by
          refine Finset.card_le_card_of_injOn (fun p => (castS x).symm p) ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              decide_eq_true_eq]
            left
            intro r
            have hgood := (Finset.mem_filter.mp hp).2 r
            rw [(castS x).apply_symm_apply p]
            rcases hgood with h1 | h2
            · have ht : P'.eval x (xorFin r p.1) = true := by
                simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1; exact h1
              simp [ht]
            · have ht : P'.eval x (xorFin r p.2) = true := by
                simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h2; exact h2
              simp [ht]
          · intro p1 _ p2 _ heq; exact (castS x).symm.injective heq
        exact_mod_cast hcard
    | false =>
        let A : Finset (Fin (2 ^ (P'.cr * (x.length + 1) ^ P'.kr))) :=
          Finset.univ.filter fun r => P'.eval x r ≠ false
        have hA_eq : A.card = errorCount (P'.eval x) (L x) := by simp [A, errorCount, hLx]
        have h16A : 16 * A.card ^ 2 ≤ 2 ^ (P'.cr * (x.length + 1) ^ P'.kr) := by rw [hA_eq]; omega
        have hfrac := two_shift_good_pair_fraction_ge A h16A
        refine hfrac.trans ?_
        unfold acceptProb acceptCount
        rw [hpowQ]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hcard : (twoShiftGoodPairs A).card ≤
            (Finset.univ.filter fun s : Fin (2 ^ (2 * P'.cr * (x.length + 1) ^ P'.kr)) =>
              decide ((∀ r, (P'.eval x (xorFin r (castS x s).1) ||
                  P'.eval x (xorFin r (castS x s).2)) = true) ∨
                (∀ r, ((!P'.eval x (xorFin r (castS x s).1)) ||
                  (!P'.eval x (xorFin r (castS x s).2))) = true)) = true).card := by
          refine Finset.card_le_card_of_injOn (fun p => (castS x).symm p) ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              decide_eq_true_eq]
            right
            intro r
            have hgood := (Finset.mem_filter.mp hp).2 r
            rw [(castS x).apply_symm_apply p]
            rcases hgood with h1 | h2
            · have hf : P'.eval x (xorFin r p.1) = false := by
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1; exact h1
              simp [hf]
            · have hf : P'.eval x (xorFin r p.2) = false := by
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h2; exact h2
              simp [hf]
          · intro p1 _ p2 _ heq; exact (castS x).symm.injective heq
        exact_mod_cast hcard

/-- **`BPP ⊆ ZPP^{NP}` (`gz97_bpp_subset_zppnp`).** -/
theorem gz97_bpp_subset_zppnp {L : Word → Bool} (hBPP : InBPP L) : InZPPNP L := by
  obtain ⟨cr, kr, c1, k1, c2, k2, Qyes, Qno, h⟩ := gz97_bpp_subset_zppnp_fifteen_sixteenths hBPP
  exact ⟨cr, kr, c1, k1, c2, k2, Qyes, Qno, fun x =>
    ⟨(h x).1, (h x).2.1, le_trans (by norm_num) (h x).2.2⟩⟩

/-- **`ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P` (`gz97_zppnp_subset_sigma2_inter_pi2`):**
Every zero-error `ZPP^{NP}` language lies in `Σ₂^P ∩ Π₂^P`. -/
theorem gz97_zppnp_subset_sigma2_inter_pi2 {L : Word → Bool} (hZ : InZPPNP L) :
    InSigma2 L ∧ InPi2 L := by
  obtain ⟨cr, kr, c1, k1, c2, k2, Qyes, Qno, h⟩ := hZ
  have hsig : InSigma2 L := by
    refine ⟨cr, kr, c1, k1, Qyes, fun x => ⟨fun hLx => ?_, fun ⟨s, hs⟩ => (h x).1 s hs⟩⟩
    have hprob := (h x).2.2
    have hpos : 0 < acceptCount (fun s =>
        decide ((∀ w, Qyes x s w = true) ∨ (∀ w, Qno x s w = true))) := by
      unfold acceptProb at hprob
      have h2pos : (0 : ℚ) < (2 ^ (cr * (x.length + 1) ^ kr) : ℚ) := by positivity
      have hq : (0 : ℚ) < (acceptCount (fun s =>
          decide ((∀ w, Qyes x s w = true) ∨ (∀ w, Qno x s w = true))) : ℚ) := by
        rw [div_le_div_iff₀ (by norm_num) h2pos] at hprob
        linarith
      exact_mod_cast hq
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hs
    rcases hs with hy | hn
    · exact ⟨s, hy⟩
    · exact absurd ((h x).2.1 s hn) (by simp [hLx])
  have hpi : InPi2 L := by
    rw [← inSigma2_compl_iff_inPi2]
    refine ⟨cr, kr, c2, k2, Qno, fun x => ⟨fun hnotL => ?_, fun ⟨s, hs⟩ => by
      simp [(h x).2.1 s hs]⟩⟩
    have hLx : L x = false := by cases hL : L x <;> simp_all
    have hprob := (h x).2.2
    have hpos : 0 < acceptCount (fun s =>
        decide ((∀ w, Qyes x s w = true) ∨ (∀ w, Qno x s w = true))) := by
      unfold acceptProb at hprob
      have h2pos : (0 : ℚ) < (2 ^ (cr * (x.length + 1) ^ kr) : ℚ) := by positivity
      have hq : (0 : ℚ) < (acceptCount (fun s =>
          decide ((∀ w, Qyes x s w = true) ∨ (∀ w, Qno x s w = true))) : ℚ) := by
        rw [div_le_div_iff₀ (by norm_num) h2pos] at hprob
        linarith
      exact_mod_cast hq
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hs
    rcases hs with hy | hn
    · exact absurd ((h x).1 s hy) (by simp [hLx])
    · exact ⟨s, hn⟩
  exact ⟨hsig, hpi⟩

end BPPInZPPNP

/-! ## Section 4: Goldreich–Zuckerman Main Theorem 3 (`MA ⊆ ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P`) -/

section MAInZPPNP

/-- Explicit `NP`-oracle binary prefix-search interval query: tests whether predicate `P : Fin N → Bool`
has a satisfying witness in the half-open interval `[lo, hi)`. -/
def hasWitnessInRange {N : ℕ} (P : Fin N → Bool) (lo hi : ℕ) : Bool :=
  decide (∃ w : Fin N, lo ≤ w.val ∧ w.val < hi ∧ P w = true)

/-- Explicit `d`-step binary-search adaptive `NP`-oracle algorithm on `[lo, lo + 2 ^ d)`:
each step makes ONE `NP`-oracle query `hasWitnessInRange P lo mid` and halves the interval,
requiring at most `d` adaptive `NP`-oracle queries to locate the lexicographically smallest
witness! -/
def oraclePrefixSearchAux {N : ℕ} (P : Fin N → Bool) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | d + 1, lo =>
      let mid := lo + 2 ^ d
      if hasWitnessInRange P lo mid then
        oraclePrefixSearchAux P d lo
      else
        oraclePrefixSearchAux P d mid

/-- Top-level `pLen`-query adaptive `NP`-oracle prefix search returning a candidate witness in
`Fin (2 ^ pLen)` (exact lexicographically smallest witness whenever `∃ w, P w = true`). -/
def oraclePrefixSearch {pLen : ℕ} (P : Fin (2 ^ pLen) → Bool) : Fin (2 ^ pLen) :=
  let idx := oraclePrefixSearchAux P pLen 0
  if h : idx < 2 ^ pLen then ⟨idx, h⟩ else ⟨0, by positivity⟩

/-- Correctness invariant of `oraclePrefixSearchAux`: whenever `P` has a witness in `[lo, lo + 2 ^ d)`
and no witness strictly below `lo`, `oraclePrefixSearchAux P d lo` returns the exact minimum witness
index in `[lo, lo + 2 ^ d)`. -/
theorem oraclePrefixSearchAux_spec {N : ℕ} (P : Fin N → Bool) :
    ∀ (d lo : ℕ),
      (∃ w : Fin N, lo ≤ w.val ∧ w.val < lo + 2 ^ d ∧ P w = true) →
      (∀ w : Fin N, w.val < lo → P w = false) →
      ∃ hlt : oraclePrefixSearchAux P d lo < N,
        P ⟨oraclePrefixSearchAux P d lo, hlt⟩ = true ∧
        (∀ w : Fin N, w.val < oraclePrefixSearchAux P d lo → P w = false)
  | 0, lo, ⟨w, hlo, hhi, hPw⟩, hbelow => by
      have hw : w.val = lo := by simp at hhi; omega
      refine ⟨hw ▸ w.isLt, ?_, hbelow⟩
      have heq : (⟨lo, hw ▸ w.isLt⟩ : Fin N) = w := Fin.ext hw.symm
      simpa [oraclePrefixSearchAux, heq] using hPw
  | d + 1, lo, hex, hbelow => by
      simp only [oraclePrefixSearchAux]
      split_ifs with hleft
      · simp only [hasWitnessInRange, decide_eq_true_eq] at hleft
        exact oraclePrefixSearchAux_spec P d lo hleft hbelow
      · simp only [hasWitnessInRange, decide_eq_true_eq, not_exists, not_and] at hleft
        have hbelow' : ∀ w : Fin N, w.val < lo + 2 ^ d → P w = false := by
          intro w hw
          by_cases h1 : w.val < lo
          · exact hbelow w h1
          · have hne : P w ≠ true := hleft w (by omega) hw
            cases hPw : P w <;> simp_all
        obtain ⟨w, hlo, hhi, hPw⟩ := hex
        have hw_ge : lo + 2 ^ d ≤ w.val := by
          by_contra hlt
          have := hbelow' w (by omega)
          simp [hPw] at this
        have hw_lt : w.val < (lo + 2 ^ d) + 2 ^ d := by rw [pow_succ'] at hhi; omega
        exact oraclePrefixSearchAux_spec P d (lo + 2 ^ d) ⟨w, hw_ge, hw_lt, hPw⟩ hbelow'

/-- **`pLen`-Query Adaptive `NP`-Oracle Prefix Search Correctness (`oraclePrefixSearch_spec`):**
Whenever `P : Fin (2 ^ pLen) → Bool` is satisfiable, `oraclePrefixSearch P` (which makes exactly
`pLen` adaptive `NP`-oracle queries `hasWitnessInRange`) returns the lexicographically smallest
witness `w*` with `P w* = true`. -/
theorem oraclePrefixSearch_spec {pLen : ℕ} (P : Fin (2 ^ pLen) → Bool)
    (hex : ∃ w : Fin (2 ^ pLen), P w = true) :
    P (oraclePrefixSearch P) = true ∧
      ∀ w : Fin (2 ^ pLen), w.val < (oraclePrefixSearch P).val → P w = false := by
  obtain ⟨w, hw⟩ := hex
  have h1 := oraclePrefixSearchAux_spec P pLen 0
    ⟨w, Nat.zero_le _, by simp [w.isLt], hw⟩ (fun _ h => by omega)
  obtain ⟨hlt, hP, hmin⟩ := h1
  simp only [oraclePrefixSearch, hlt, ↓reduceDIte]
  exact ⟨hP, hmin⟩

/-- Perfect-completeness `MA` (`InMA_Perfect`): Merlin's proof `π` is accepted with probability `1`
on YES instances (`∀ r, V₁ x π r = true`) and every proof has acceptance probability `≤ 1 / 3` on
NO instances. -/
def InMA_Perfect (L : Word → Bool) : Prop :=
  ∃ (cp kp cr kr : ℕ)
    (V₁ : (x : Word) → Fin (2 ^ (cp * (x.length + 1) ^ kp)) →
      Fin (2 ^ (cr * (x.length + 1) ^ kr)) → Bool),
    ∀ x : Word,
      (L x = true → ∃ π, ∀ r, V₁ x π r = true) ∧
      (L x = false → ∀ π, acceptProb (V₁ x π) ≤ 1 / 3)

/-- **Perfect-Completeness `MA` via Two Shifts (`gz97_ma_perfect_completeness`):**
Every `L ∈ InMA` has an amplified verifier `V₁(x, (w, a, b), r) := V'(x, w, r ⊕ a) ∨ V'(x, w, r ⊕ b)`
achieving exact completeness `= 1` while keeping soundness error `≤ 1 / 3` against every proof! -/
theorem gz97_ma_perfect_completeness {L : Word → Bool} (hMA : InMA L) : InMA_Perfect L := by
  obtain ⟨cw, kw, cr, kr, V, hV⟩ := hMA
  let cr1 : ℕ := 2 * cr + 20
  let kr1 : ℕ := kr + 1
  have hdom : ∀ n : ℕ, 2 * (cr * (n + 1) ^ kr) + 16 ≤ 2 * ((cr + 10) * (n + 1) ^ kr1) := by
    intro n
    have hpow : (n + 1) ^ kr1 = (n + 1) ^ kr * (n + 1) := by dsimp only [kr1]; rw [pow_succ]
    have h2 : cr * (n + 1) ^ kr ≤ cr * (n + 1) ^ kr1 := by
      rw [hpow]; exact Nat.mul_le_mul_left cr (Nat.le_mul_of_pos_right _ (by omega))
    have h3 : 1 ≤ (n + 1) ^ kr1 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  let b1 (n : ℕ) : ℕ := (cr + 10) * (n + 1) ^ kr1 - cr * (n + 1) ^ kr - 8
  have hm1_eq : ∀ n : ℕ, cr1 * (n + 1) ^ kr1 = 2 * (cr * (n + 1) ^ kr) + 2 * b1 n + 16 := by
    intro n
    have hge := hdom n
    have hcr : cr1 * (n + 1) ^ kr1 = 2 * ((cr + 10) * (n + 1) ^ kr1) := by dsimp only [cr1]; ring
    rw [hcr]; dsimp only [b1]; omega
  -- Amplified `V'` on `m₁(n) = cr1 * (n + 1) ^ kr1` coins.
  let V' (x : Word) (w : Fin (2 ^ (cw * (x.length + 1) ^ kw))) :
      Fin (2 ^ (cr1 * (x.length + 1) ^ kr1)) → Bool :=
    amplifiedEvalCast (hm1_eq x.length) (V x w)
  -- Pack `(w, (a, b))` into a single polynomial proof length `cp * (n + 1) ^ kp`.
  let kp : ℕ := max kw kr1
  let cp : ℕ := cw + 2 * cr1
  have hp_ge : ∀ n : ℕ, cw * (n + 1) ^ kw + 2 * (cr1 * (n + 1) ^ kr1) ≤ cp * (n + 1) ^ kp := by
    intro n
    have h1 : (n + 1) ^ kw ≤ (n + 1) ^ kp := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : (n + 1) ^ kr1 ≤ (n + 1) ^ kp := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    dsimp only [cp]
    nlinarith
  -- Extract `(w, a, b)` from a packed proof `π : Fin (2 ^ (cp * (n + 1) ^ kp))` by taking low bits.
  let unpackW (x : Word) (π : Fin (2 ^ (cp * (x.length + 1) ^ kp))) :
      Fin (2 ^ (cw * (x.length + 1) ^ kw)) :=
    ⟨π.val % 2 ^ (cw * (x.length + 1) ^ kw), Nat.mod_lt _ (by positivity)⟩
  let unpackA (x : Word) (π : Fin (2 ^ (cp * (x.length + 1) ^ kp))) :
      Fin (2 ^ (cr1 * (x.length + 1) ^ kr1)) :=
    ⟨(π.val / 2 ^ (cw * (x.length + 1) ^ kw)) % 2 ^ (cr1 * (x.length + 1) ^ kr1),
      Nat.mod_lt _ (by positivity)⟩
  let unpackB (x : Word) (π : Fin (2 ^ (cp * (x.length + 1) ^ kp))) :
      Fin (2 ^ (cr1 * (x.length + 1) ^ kr1)) :=
    ⟨(π.val / (2 ^ (cw * (x.length + 1) ^ kw) * 2 ^ (cr1 * (x.length + 1) ^ kr1))) %
        2 ^ (cr1 * (x.length + 1) ^ kr1),
      Nat.mod_lt _ (by positivity)⟩
  let packWAB (x : Word) (w : Fin (2 ^ (cw * (x.length + 1) ^ kw)))
      (a b : Fin (2 ^ (cr1 * (x.length + 1) ^ kr1))) :
      Fin (2 ^ (cp * (x.length + 1) ^ kp)) :=
    ⟨w.val + 2 ^ (cw * (x.length + 1) ^ kw) *
        (a.val + 2 ^ (cr1 * (x.length + 1) ^ kr1) * b.val), by
      let W := 2 ^ (cw * (x.length + 1) ^ kw)
      let M := 2 ^ (cr1 * (x.length + 1) ^ kr1)
      have hwlt : w.val < W := w.isLt
      have halt : a.val < M := a.isLt
      have hblt : b.val < M := b.isLt
      have h1 : a.val + M * b.val < M * M := by nlinarith
      have h2 : w.val + W * (a.val + M * b.val) < W * (M * M) := by nlinarith
      have h3 : W * (M * M) ≤ 2 ^ (cp * (x.length + 1) ^ kp) := by
        have heq : W * (M * M) = 2 ^ (cw * (x.length + 1) ^ kw + 2 * (cr1 * (x.length + 1) ^ kr1)) := by
          dsimp only [W, M]; rw [← pow_add, ← pow_add]; congr 1; ring
        rw [heq]
        exact Nat.pow_le_pow_right (by decide) (hp_ge x.length)
      exact lt_of_lt_of_le h2 h3⟩
  have hunpack : ∀ x w a b,
      unpackW x (packWAB x w a b) = w ∧
      unpackA x (packWAB x w a b) = a ∧
      unpackB x (packWAB x w a b) = b := by
    intro x w a b
    have hWpos : 0 < 2 ^ (cw * (x.length + 1) ^ kw) := by positivity
    have hMpos : 0 < 2 ^ (cr1 * (x.length + 1) ^ kr1) := by positivity
    refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
    · dsimp only [unpackW, packWAB]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]
    · dsimp only [unpackA, packWAB]
      rw [Nat.add_mul_div_left _ _ hWpos, Nat.div_eq_of_lt w.isLt, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
    · dsimp only [unpackB, packWAB]
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hWpos, Nat.div_eq_of_lt w.isLt,
        Nat.zero_add, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt a.isLt, Nat.zero_add,
        Nat.mod_eq_of_lt b.isLt]
  refine ⟨cp, kp, cr1, kr1,
    fun x π r => V' x (unpackW x π) (xorFin r (unpackA x π)) ||
      V' x (unpackW x π) (xorFin r (unpackB x π)), fun x => ?_⟩
  set m1 := cr1 * (x.length + 1) ^ kr1
  have hm1_18 : 18 ≤ m1 := by
    have hpow : 1 ≤ (x.length + 1) ^ kr1 := Nat.one_le_pow _ _ (by omega)
    dsimp only [m1, cr1]; nlinarith
  have herr_V' : ∀ (w : Fin (2 ^ (cw * (x.length + 1) ^ kw))) (target : Bool),
      errorProb (V x w) target ≤ 1 / 3 → 16 * (errorCount (V' x w) target) ^ 2 < 2 ^ m1 := by
    intro w target hErr
    have hlt : errorCount (V' x w) target < 2 ^ (cr * (x.length + 1) ^ kr + 6) :=
      amplifiedEvalCast_errorCount_lt (hm1_eq x.length) (V x w) target hErr
    have hsq : (errorCount (V' x w) target) ^ 2 < (2 ^ (cr * (x.length + 1) ^ kr + 6)) ^ 2 :=
      Nat.pow_lt_pow_left hlt (by decide)
    have hpow1 : 16 * (2 ^ (cr * (x.length + 1) ^ kr + 6)) ^ 2 =
        2 ^ (2 * (cr * (x.length + 1) ^ kr) + 16) := by
      rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; ring
    have hpow2 : 2 ^ (2 * (cr * (x.length + 1) ^ kr) + 16) ≤ 2 ^ m1 := by
      have hm1' : m1 = 2 * (cr * (x.length + 1) ^ kr) + 2 * b1 x.length + 16 := hm1_eq x.length
      rw [hm1']; exact Nat.pow_le_pow_right (by decide) (by omega)
    calc 16 * (errorCount (V' x w) target) ^ 2
        < 16 * (2 ^ (cr * (x.length + 1) ^ kr + 6)) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 2 ^ (2 * (cr * (x.length + 1) ^ kr) + 16) := hpow1
      _ ≤ 2 ^ m1 := hpow2
  refine ⟨fun hLx => ?_, fun hLx π => ?_⟩
  · -- Perfect completeness `= 1`.
    obtain ⟨w₀, hw₀⟩ := (hV x).1 hLx
    have herr : errorProb (V x w₀) true ≤ 1 / 3 := by
      have := acceptProb_add_errorProb_true (V x w₀); linarith
    have h16 := herr_V' w₀ true herr
    let B : Finset (Fin (2 ^ m1)) := Finset.univ.filter fun r => V' x w₀ r ≠ true
    have hB_sq : B.card ^ 2 < 2 ^ m1 := by
      have hBeq : B.card = errorCount (V' x w₀) true := rfl
      rw [hBeq]; omega
    obtain ⟨a, b, hcov⟩ := exists_two_shift_cover_of_sq_lt B hB_sq
    refine ⟨packWAB x w₀ a b, fun r => ?_⟩
    dsimp only
    obtain ⟨huW, huA, huB⟩ := hunpack x w₀ a b
    rw [huW, huA, huB]
    rcases hcov r with h1 | h2
    · have ht : V' x w₀ (xorFin r a) = true := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1; exact h1
      simp [ht]
    · have ht : V' x w₀ (xorFin r b) = true := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h2; exact h2
      simp [ht]
  · -- Soundness error `≤ 1 / 3` against every proof `π`.
    let w := unpackW x π
    let a := unpackA x π
    let b := unpackB x π
    have hsnd : errorProb (V x w) false ≤ 1 / 3 := by
      unfold errorProb; rw [errorCount_false_eq_acceptCount]; exact (hV x).2 hLx w
    have h16 := herr_V' w false hsnd
    rw [errorCount_false_eq_acceptCount] at h16
    -- By union bound over shifts `a` and `b`, `acceptCount (V₁ x π) ≤ 2 * acceptCount (V' x w)`.
    have hacc_le : acceptCount (fun r => V' x w (xorFin r a) || V' x w (xorFin r b)) ≤
        2 * acceptCount (V' x w) := by
      let A : Finset (Fin (2 ^ m1)) := Finset.univ.filter fun r => V' x w r = true
      let U₁ : Finset (Fin (2 ^ m1)) := A.image (fun r => xorFin r a)
      let U₂ : Finset (Fin (2 ^ m1)) := A.image (fun r => xorFin r b)
      have hsub : (Finset.univ.filter fun r : Fin (2 ^ m1) =>
            (V' x w (xorFin r a) || V' x w (xorFin r b)) = true) ⊆ U₁ ∪ U₂ := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true] at hr
        rw [Finset.mem_union]
        rcases hr with h1 | h2
        · left; exact Finset.mem_image.mpr ⟨xorFin r a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
            xorFin_cancel_right r a⟩
        · right; exact Finset.mem_image.mpr ⟨xorFin r b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
            xorFin_cancel_right r b⟩
      calc acceptCount (fun r => V' x w (xorFin r a) || V' x w (xorFin r b))
          ≤ (U₁ ∪ U₂).card := Finset.card_le_card hsub
        _ ≤ U₁.card + U₂.card := Finset.card_union_le U₁ U₂
        _ ≤ A.card + A.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * acceptCount (V' x w) := by
            have hA_eq : A.card = acceptCount (V' x w) := rfl
            rw [hA_eq]; ring
    -- Since `16 * |Acc|² < 2 ^ m1` and `m1 ≥ 18`, `6 * |Acc| ≤ 2 ^ m1`, so `acceptProb ≤ 1 / 3`.
    have h6 : 6 * acceptCount (V' x w) ≤ 2 ^ m1 := by
      have hpow : 16 * 64 ≤ 2 ^ m1 := by
        calc 16 * 64 = 2 ^ 10 := by decide
          _ ≤ 2 ^ m1 := Nat.pow_le_pow_right (by decide) (by omega)
      by_cases hc : acceptCount (V' x w) < 6
      · omega
      · have hsq : 6 * acceptCount (V' x w) ≤ acceptCount (V' x w) ^ 2 := by nlinarith
        omega
    have h3 : 3 * acceptCount (fun r => V' x w (xorFin r a) || V' x w (xorFin r b)) ≤ 2 ^ m1 := by
      omega
    unfold acceptProb
    have hpos : (0 : ℚ) < (2 ^ m1 : ℚ) := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have hq : (3 : ℚ) * (acceptCount (fun r => V' x w (xorFin r a) || V' x w (xorFin r b)) : ℚ) ≤
        (2 ^ m1 : ℚ) := by exact_mod_cast h3
    linarith

/-- Helper: repeating a Boolean test `k` times independently on `Fin k → Fin M` multiplies the
acceptance probability to the `k`-th power. -/
theorem card_all_pass_eq_pow {M k : ℕ} (P : Fin M → Bool) :
    (Finset.univ.filter fun R : Fin k → Fin M => ∀ i : Fin k, P (R i) = true).card =
      (Finset.univ.filter fun r : Fin M => P r = true).card ^ k := by
  have heq : (Finset.univ.filter fun R : Fin k → Fin M => ∀ i : Fin k, P (R i) = true) =
      Fintype.piFinset (fun _ : Fin k => Finset.univ.filter fun r : Fin M => P r = true) := by
    ext R
    simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Goldreich–Zuckerman Main Theorem 3 (`MA ⊆ ZPP^{NP}` — "and More"!)**
Every `L ∈ InMA` belongs to `InZPPNP L` (with Las Vegas success probability `≥ 225 / 256 > 7 / 8`!):
1. Eliminate completeness error via two shifts (`gz97_ma_perfect_completeness`), giving `V₁(x, π, r)`.
2. Filter all low-acceptance proofs (`acceptProb < 2 / 3`) via `k_rep = 2 * (pLen + 4)` independent
   random checks `R`: with prob `≥ 15 / 16` over `R`, NO proof with `acceptProb < 2 / 3` passes.
   - On NO instances, `¬∃ π, ∀ i, V₁(x, π, R i)` holds with prob `≥ 15 / 16` (zero-error NO).
   - On YES instances, `oraclePrefixSearch` (`pLen` adaptive `NP`-oracle queries) finds a witness `π*`
     guaranteed to satisfy `acceptProb (V₁ x π*) ≥ 2 / 3`!
3. Run GZ97's two-shift verifier (`V₂` + independent shift pair `(u₁, u₂)`) on `V₁(x, π*, ·)`:
   - On YES instances, `≥ 15 / 16` of `(u₁, u₂)` certify `∀ r', V₂(x, π*, r' ⊕ u₁) ∨ V₂(x, π*, r' ⊕ u₂)`
     (combined probability `(15 / 16) * (15 / 16) = 225 / 256 ≥ 1 / 2`!).
   - On NO instances, NO `(R, u₁, u₂)` ever satisfies it (zero-error YES!). -/
theorem gz97_ma_subset_zppnp {L : Word → Bool} (hMA : InMA L) : InZPPNP L := by
  obtain ⟨cp, kp, cr1, kr1, V₁, hV₁⟩ := gz97_ma_perfect_completeness hMA
  -- Stage C parameters: `k_rep(n) = 2 * (pLen(n) + 4)` repetitions of `V₁` on `m₁(n)`-bit coins.
  let pLen (n : ℕ) : ℕ := cp * (n + 1) ^ kp
  let m1 (n : ℕ) : ℕ := cr1 * (n + 1) ^ kr1
  let kRep (n : ℕ) : ℕ := 2 * (pLen n + 4)
  -- Stage D parameters: GZ97 sub-exponential amplifier `S₂` for `m1(n)` coins onto `m2(n)` coins.
  let cr2 : ℕ := 2 * cr1 + 20
  let kr2 : ℕ := kr1 + 1
  let m2 (n : ℕ) : ℕ := cr2 * (n + 1) ^ kr2
  have hdom2 : ∀ n : ℕ, 2 * m1 n + 16 ≤ 2 * ((cr1 + 10) * (n + 1) ^ kr2) := by
    intro n
    have hpow : (n + 1) ^ kr2 = (n + 1) ^ kr1 * (n + 1) := by dsimp only [kr2]; rw [pow_succ]
    have h2 : m1 n ≤ cr1 * (n + 1) ^ kr2 := by
      dsimp only [m1]; rw [hpow]; exact Nat.mul_le_mul_left cr1 (Nat.le_mul_of_pos_right _ (by omega))
    have h3 : 1 ≤ (n + 1) ^ kr2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  let b2 (n : ℕ) : ℕ := (cr1 + 10) * (n + 1) ^ kr2 - m1 n - 8
  have hm2_eq : ∀ n : ℕ, m2 n = 2 * m1 n + 2 * b2 n + 16 := by
    intro n
    have hge := hdom2 n
    have hcr : m2 n = 2 * ((cr1 + 10) * (n + 1) ^ kr2) := by dsimp only [m2, cr2]; ring
    rw [hcr]; dsimp only [b2]; omega
  let V₂ (x : Word) (π : Fin (2 ^ pLen x.length)) : Fin (2 ^ m2 x.length) → Bool :=
    amplifiedEvalCast (hm2_eq x.length) (V₁ x π)
  -- Combined random seed length: `kRep(n) * m1(n) + 2 * m2(n)` dominated by `crS * (n + 1) ^ krS`.
  let krS : ℕ := kp + kr1 + kr2
  let crS : ℕ := (2 * cp + 8) * cr1 + 2 * cr2
  have hS_dom : ∀ n : ℕ, kRep n * m1 n + 2 * m2 n ≤ crS * (n + 1) ^ krS := by
    intro n
    have h1 : kRep n ≤ (2 * cp + 8) * (n + 1) ^ kp := by
      have hpow : 1 ≤ (n + 1) ^ kp := Nat.one_le_pow _ _ (by omega)
      dsimp only [kRep, pLen]; nlinarith
    have hkm : kRep n * m1 n ≤ (2 * cp + 8) * cr1 * (n + 1) ^ (kp + kr1) := by
      calc kRep n * m1 n ≤ ((2 * cp + 8) * (n + 1) ^ kp) * (cr1 * (n + 1) ^ kr1) :=
            Nat.mul_le_mul h1 (le_refl _)
        _ = (2 * cp + 8) * cr1 * ((n + 1) ^ kp * (n + 1) ^ kr1) := by ring
        _ = (2 * cp + 8) * cr1 * (n + 1) ^ (kp + kr1) := by rw [pow_add]
    have hpow1 : (n + 1) ^ (kp + kr1) ≤ (n + 1) ^ krS :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [krS]; omega)
    have hpow2 : (n + 1) ^ kr2 ≤ (n + 1) ^ krS :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [krS]; omega)
    have hkm' : kRep n * m1 n ≤ (2 * cp + 8) * cr1 * (n + 1) ^ krS :=
      hkm.trans (Nat.mul_le_mul_left _ hpow1)
    have hm2' : 2 * m2 n ≤ 2 * cr2 * (n + 1) ^ krS := by
      dsimp only [m2]; nlinarith
    dsimp only [crS]; nlinarith
  let padS (n : ℕ) : ℕ := crS * (n + 1) ^ krS - (kRep n * m1 n + 2 * m2 n)
  have hS_split_eq : ∀ n : ℕ,
      2 ^ (crS * (n + 1) ^ krS) =
        ((2 ^ m1 n) ^ kRep n * (2 ^ m2 n * 2 ^ m2 n)) * 2 ^ padS n := by
    intro n
    have hdom := hS_dom n
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    dsimp only [padS]
    have : m1 n * kRep n = kRep n * m1 n := Nat.mul_comm _ _
    omega
  -- Equivalence unpacking seed `s : Fin (2 ^ (crS * (n + 1) ^ krS))` into `((R, (u₁, u₂)), pad)`.
  let finPowEquiv (M k : ℕ) : Fin (M ^ k) ≃ (Fin k → Fin M) :=
    Fintype.equivOfCardEq (by simp : Fintype.card (Fin (M ^ k)) = Fintype.card (Fin k → Fin M))
  let unpackSeed (n : ℕ) :
      Fin (2 ^ (crS * (n + 1) ^ krS)) ≃
        ((Fin (kRep n) → Fin (2 ^ m1 n)) × (Fin (2 ^ m2 n) × Fin (2 ^ m2 n))) × Fin (2 ^ padS n) :=
    (Equiv.cast (by rw [hS_split_eq n])).trans
      (finProdFinEquiv.symm.trans
        (Equiv.prodCongr
          (finProdFinEquiv.symm.trans
            (Equiv.prodCongr (finPowEquiv (2 ^ m1 n) (kRep n)) finProdFinEquiv.symm))
          (Equiv.refl _)))
  -- Helper predicate `Pass x R π := ∀ i, V₁ x π (R i) = true`.
  let passPred (x : Word) (R : Fin (kRep x.length) → Fin (2 ^ m1 x.length))
      (π : Fin (2 ^ pLen x.length)) : Bool :=
    decide (∀ i : Fin (kRep x.length), V₁ x π (R i) = true)
  -- `Qyes` and `Qno` for `InZPPNP`:
  refine ⟨crS, krS, cr2, kr2, cp, kp,
    fun x s r' =>
      let p := (unpackSeed x.length s).1
      let R := p.1
      let u₁ := p.2.1
      let u₂ := p.2.2
      let πStar := oraclePrefixSearch (passPred x R)
      passPred x R πStar && (V₂ x πStar (xorFin r' u₁) || V₂ x πStar (xorFin r' u₂)),
    fun x s π =>
      let R := (unpackSeed x.length s).1.1
      !passPred x R π,
    fun x => ?_⟩
  have hm2_18 : 18 ≤ m2 x.length := by
    have hpow : 1 ≤ (x.length + 1) ^ kr2 := Nat.one_le_pow _ _ (by omega)
    dsimp only [m2, cr2]; nlinarith
  have herr_V₂ : ∀ (π : Fin (2 ^ pLen x.length)) (target : Bool),
      errorProb (V₁ x π) target ≤ 1 / 3 → 16 * (errorCount (V₂ x π) target) ^ 2 < 2 ^ m2 x.length := by
    intro π target hErr
    have hlt : errorCount (V₂ x π) target < 2 ^ (m1 x.length + 6) :=
      amplifiedEvalCast_errorCount_lt (hm2_eq x.length) (V₁ x π) target hErr
    have hsq : (errorCount (V₂ x π) target) ^ 2 < (2 ^ (m1 x.length + 6)) ^ 2 :=
      Nat.pow_lt_pow_left hlt (by decide)
    have hpow1 : 16 * (2 ^ (m1 x.length + 6)) ^ 2 = 2 ^ (2 * m1 x.length + 16) := by
      rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; ring
    have hpow2 : 2 ^ (2 * m1 x.length + 16) ≤ 2 ^ m2 x.length := by
      have hm2' : m2 x.length = 2 * m1 x.length + 2 * b2 x.length + 16 := hm2_eq x.length
      rw [hm2']; exact Nat.pow_le_pow_right (by decide) (by omega)
    calc 16 * (errorCount (V₂ x π) target) ^ 2
        < 16 * (2 ^ (m1 x.length + 6)) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 2 ^ (2 * m1 x.length + 16) := hpow1
      _ ≤ 2 ^ m2 x.length := hpow2
  -- Fraction of "good" repetition tuples `R` (those rejecting ALL proofs with `acceptProb < 2 / 3`)
  -- is at least `15 / 16`.
  let BadProofs : Finset (Fin (2 ^ pLen x.length)) :=
    Finset.univ.filter fun π => acceptProb (V₁ x π) < 2 / 3
  let BadRs : Finset (Fin (kRep x.length) → Fin (2 ^ m1 x.length)) :=
    Finset.univ.filter fun R => ∃ π ∈ BadProofs, passPred x R π = true
  let GoodRs : Finset (Fin (kRep x.length) → Fin (2 ^ m1 x.length)) :=
    Finset.univ.filter fun R => ∀ π ∈ BadProofs, passPred x R π = false
  have hGoodRs_frac : 15 * (2 ^ m1 x.length) ^ kRep x.length ≤ 16 * GoodRs.card := by
    have hpart : GoodRs.card + BadRs.card = (2 ^ m1 x.length) ^ kRep x.length := by
      have hneg : (Finset.univ.filter fun R : Fin (kRep x.length) → Fin (2 ^ m1 x.length) =>
            ¬ ∀ π ∈ BadProofs, passPred x R π = false) = BadRs := by
        ext R
        simp only [BadRs, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
        constructor
        · rintro ⟨π, hπ, hne⟩; exact ⟨π, hπ, by cases hp : passPred x R π <;> simp_all⟩
        · rintro ⟨π, hπ, ht⟩; exact ⟨π, hπ, by simp [ht]⟩
      rw [← hneg]
      have h := card_filter_add_card_filter_not
        (Finset.univ : Finset (Fin (kRep x.length) → Fin (2 ^ m1 x.length)))
        (fun R => ∀ π ∈ BadProofs, passPred x R π = false)
      simpa using h
    have hbad_le : 16 * BadRs.card ≤ (2 ^ m1 x.length) ^ kRep x.length := by
      -- Union bound over `π ∈ BadProofs`: each bad proof passes at most `((2/3)^2)^(pLen + 4) < 2^{-(pLen + 4)}`.
      have hsub : BadRs ⊆ BadProofs.biUnion fun π =>
          Finset.univ.filter fun R : Fin (kRep x.length) → Fin (2 ^ m1 x.length) =>
            ∀ i, V₁ x π (R i) = true := by
        intro R hR
        obtain ⟨π, hπ, hpass⟩ := (Finset.mem_filter.mp hR).2
        simp only [passPred, decide_eq_true_eq] at hpass
        exact Finset.mem_biUnion.mpr ⟨π, hπ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpass⟩⟩
      have hposM : (0 : ℚ) < ((2 ^ m1 x.length) ^ kRep x.length : ℚ) := by positivity
      have hq_bound : (BadRs.card : ℚ) / (((2 ^ m1 x.length) ^ kRep x.length : ℕ) : ℚ) ≤ 1 / 16 := by
        calc (BadRs.card : ℚ) / (((2 ^ m1 x.length) ^ kRep x.length : ℕ) : ℚ)
            ≤ (∑ π ∈ BadProofs,
                ((Finset.univ.filter fun R : Fin (kRep x.length) → Fin (2 ^ m1 x.length) =>
                  ∀ i, V₁ x π (R i) = true).card : ℚ)) /
                (((2 ^ m1 x.length) ^ kRep x.length : ℕ) : ℚ) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ = ∑ π ∈ BadProofs,
                ((Finset.univ.filter fun R : Fin (kRep x.length) → Fin (2 ^ m1 x.length) =>
                  ∀ i, V₁ x π (R i) = true).card : ℚ) /
                (((2 ^ m1 x.length) ^ kRep x.length : ℕ) : ℚ) := by rw [Finset.sum_div]
          _ ≤ ∑ _π ∈ BadProofs, (1 / 2 : ℚ) ^ (pLen x.length + 4) := by
              refine Finset.sum_le_sum fun π hπ => ?_
              have hlt : acceptProb (V₁ x π) < 2 / 3 := (Finset.mem_filter.mp hπ).2
              rw [card_all_pass_eq_pow]
              have heq : (((Finset.univ.filter fun r : Fin (2 ^ m1 x.length) =>
                    V₁ x π r = true).card ^ kRep x.length : ℕ) : ℚ) /
                  (((2 ^ m1 x.length) ^ kRep x.length : ℕ) : ℚ) =
                  acceptProb (V₁ x π) ^ kRep x.length := by
                unfold acceptProb acceptCount
                push_cast
                rw [div_pow]
              rw [heq]
              have h49 : (2 / 3 : ℚ) ^ 2 ≤ 1 / 2 := by norm_num
              have hacc_nn : 0 ≤ acceptProb (V₁ x π) := by unfold acceptProb; positivity
              calc acceptProb (V₁ x π) ^ kRep x.length
                  ≤ (2 / 3 : ℚ) ^ kRep x.length := pow_le_pow_left₀ hacc_nn hlt.le _
                _ = ((2 / 3 : ℚ) ^ 2) ^ (pLen x.length + 4) := by
                    dsimp only [kRep]; rw [pow_mul]
                _ ≤ (1 / 2 : ℚ) ^ (pLen x.length + 4) := pow_le_pow_left₀ (by positivity) h49 _
          _ = (BadProofs.card : ℚ) * (1 / 2 : ℚ) ^ (pLen x.length + 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 ^ pLen x.length : ℚ) * (1 / 2 : ℚ) ^ (pLen x.length + 4) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hle : BadProofs.card ≤ 2 ^ pLen x.length := by
                calc BadProofs.card ≤ (Finset.univ : Finset (Fin (2 ^ pLen x.length))).card :=
                      Finset.card_filter_le _ _
                  _ = 2 ^ pLen x.length := by simp
              exact_mod_cast hle
          _ = 1 / 16 := by
              rw [pow_add, one_div_pow, one_div_pow]
              have hne : (2 ^ pLen x.length : ℚ) ≠ 0 := by positivity
              field_simp [hne]
              norm_num
      have hposNat : (0 : ℚ) < (((2 ^ m1 x.length) ^ kRep x.length : ℕ) : ℚ) := by positivity
      rw [div_le_div_iff₀ hposNat (by norm_num)] at hq_bound
      have hq' : (16 : ℚ) * (BadRs.card : ℚ) ≤ (((2 ^ m1 x.length) ^ kRep x.length : ℕ) : ℚ) := by
        linarith
      exact_mod_cast hq'
    omega
  refine ⟨fun s hall => ?_, fun s hall => ?_, ?_⟩
  · -- Zero-error YES soundness.
    by_contra hnot
    have hLx : L x = false := by cases hL : L x <;> simp_all
    let p := (unpackSeed x.length s).1
    let πStar := oraclePrefixSearch (passPred x p.1)
    have hsnd : errorProb (V₁ x πStar) false ≤ 1 / 3 := by
      unfold errorProb; rw [errorCount_false_eq_acceptCount]; exact (hV₁ x).2 hLx πStar
    have h16 := herr_V₂ πStar false hsnd
    rw [errorCount_false_eq_acceptCount] at h16
    let A : Finset (Fin (2 ^ m2 x.length)) := Finset.univ.filter fun r' => V₂ x πStar r' = true
    have h2A : 2 * A.card < 2 ^ m2 x.length := by
      have hA_eq : A.card = acceptCount (V₂ x πStar) := rfl
      rw [hA_eq]
      by_cases h0 : acceptCount (V₂ x πStar) = 0
      · rw [h0]; positivity
      · have h1 : acceptCount (V₂ x πStar) ≤ acceptCount (V₂ x πStar) ^ 2 := by nlinarith
        omega
    obtain ⟨r', hr1, hr2⟩ := no_two_shift_cover_of_two_mul_lt A h2A p.2.1 p.2.2
    have hcov := hall r'
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hcov
    rcases hcov.2 with h1 | h2
    · exact hr1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact hr2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  · -- Zero-error NO soundness.
    by_contra hnot
    have hLx : L x = true := by cases hL : L x <;> simp_all
    obtain ⟨π₀, hπ₀⟩ := (hV₁ x).1 hLx
    have hno := hall π₀
    have hpass : passPred x (unpackSeed x.length s).1.1 π₀ = true := by
      simp [passPred, hπ₀]
    simp [hpass] at hno
  · -- Las Vegas certification probability `≥ 225 / 256 ≥ 1 / 2`!
    unfold acceptProb acceptCount
    have hpos : (0 : ℚ) < (2 ^ (crS * (x.length + 1) ^ krS) : ℚ) := by positivity
    rw [div_le_div_iff₀ (by norm_num) hpos]
    cases hLx : L x with
    | false =>
        -- Every `R ∈ GoodRs` certifies NO for ALL `(u₁, u₂)` and ALL `pad` (`≥ 15/16 ≥ 1/2`).
        have hbad_all : ∀ π : Fin (2 ^ pLen x.length), π ∈ BadProofs := fun π =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt ((hV₁ x).2 hLx π) (by norm_num)⟩
        let GoodSeeds := (GoodRs ×ˢ (Finset.univ : Finset (Fin (2 ^ m2 x.length) × Fin (2 ^ m2 x.length)))) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ padS x.length)))
        have hcard : GoodSeeds.card ≤
            (Finset.univ.filter fun s : Fin (2 ^ (crS * (x.length + 1) ^ krS)) =>
              decide ((∀ r', (let p := (unpackSeed x.length s).1
                let πStar := oraclePrefixSearch (passPred x p.1)
                passPred x p.1 πStar && (V₂ x πStar (xorFin r' p.2.1) || V₂ x πStar (xorFin r' p.2.2))) = true) ∨
                (∀ π, (!passPred x (unpackSeed x.length s).1.1 π) = true)) = true).card := by
          refine Finset.card_le_card_of_injOn (fun z => (unpackSeed x.length).symm z) ?_ ?_
          · intro ⟨⟨R, u⟩, pad⟩ hz
            have hR : R ∈ GoodRs := (Finset.mem_product.mp (Finset.mem_product.mp hz).1).1
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              decide_eq_true_eq]
            right
            intro π
            rw [(unpackSeed x.length).apply_symm_apply]
            have hf := (Finset.mem_filter.mp hR).2 π (hbad_all π)
            simp [hf]
          · intro z1 _ z2 _ heq; exact (unpackSeed x.length).symm.injective heq
        have hGS_card : GoodSeeds.card =
            GoodRs.card * (2 ^ m2 x.length * 2 ^ m2 x.length) * 2 ^ padS x.length := by
          simp [GoodSeeds, Finset.card_product]
        have hnat : 2 ^ (crS * (x.length + 1) ^ krS) ≤ 2 * GoodSeeds.card := by
          rw [hS_split_eq x.length, hGS_card]
          have h1 : (2 ^ m1 x.length) ^ kRep x.length ≤ 2 * GoodRs.card := by omega
          have h2 := Nat.mul_le_mul_right ((2 ^ m2 x.length * 2 ^ m2 x.length) * 2 ^ padS x.length) h1
          linarith
        have hnat' : 2 ^ (crS * (x.length + 1) ^ krS) ≤
            2 * (Finset.univ.filter fun s : Fin (2 ^ (crS * (x.length + 1) ^ krS)) =>
              decide ((∀ r', (let p := (unpackSeed x.length s).1
                let πStar := oraclePrefixSearch (passPred x p.1)
                passPred x p.1 πStar && (V₂ x πStar (xorFin r' p.2.1) || V₂ x πStar (xorFin r' p.2.2))) = true) ∨
                (∀ π, (!passPred x (unpackSeed x.length s).1.1 π) = true)) = true).card :=
          hnat.trans (Nat.mul_le_mul_left 2 hcard)
        have hq : ((2 ^ (crS * (x.length + 1) ^ krS) : ℕ) : ℚ) ≤
            2 * ((Finset.univ.filter fun s : Fin (2 ^ (crS * (x.length + 1) ^ krS)) =>
              decide ((∀ r', (let p := (unpackSeed x.length s).1
                let πStar := oraclePrefixSearch (passPred x p.1)
                passPred x p.1 πStar && (V₂ x πStar (xorFin r' p.2.1) || V₂ x πStar (xorFin r' p.2.2))) = true) ∨
                (∀ π, (!passPred x (unpackSeed x.length s).1.1 π) = true)) = true).card : ℚ) := by
          exact_mod_cast hnat'
        push_cast at hq ⊢; linarith
    | true =>
        -- For every `R ∈ GoodRs`, `π* = oraclePrefixSearch (passPred x R)` is good (`acceptProb ≥ 2/3`),
        -- so `≥ 15/16` of shift pairs `(u₁, u₂)` certify YES! Combined: `225/256 ≥ 1/2`!
        obtain ⟨π₀, hπ₀⟩ := (hV₁ x).1 hLx
        let Bad2 (R : Fin (kRep x.length) → Fin (2 ^ m1 x.length)) :
            Finset (Fin (2 ^ m2 x.length)) :=
          Finset.univ.filter fun r' => V₂ x (oraclePrefixSearch (passPred x R)) r' ≠ true
        let GoodPairsFor (R : Fin (kRep x.length) → Fin (2 ^ m1 x.length)) :=
          twoShiftGoodPairs (Bad2 R)
        have hGoodPairs_ge : ∀ R ∈ GoodRs,
            15 * (2 ^ m2 x.length * 2 ^ m2 x.length) ≤ 16 * (GoodPairsFor R).card := by
          intro R hR
          have hex : ∃ π, passPred x R π = true := ⟨π₀, by simp [passPred, hπ₀]⟩
          have hpassStar : passPred x R (oraclePrefixSearch (passPred x R)) = true :=
            (oraclePrefixSearch_spec (passPred x R) hex).1
          have hnotBad : oraclePrefixSearch (passPred x R) ∉ BadProofs := by
            intro hmem
            have hf := (Finset.mem_filter.mp hR).2 _ hmem
            simp [hpassStar] at hf
          have hacc_ge : 2 / 3 ≤ acceptProb (V₁ x (oraclePrefixSearch (passPred x R))) := by
            simp only [BadProofs, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotBad
            exact hnotBad
          have herr : errorProb (V₁ x (oraclePrefixSearch (passPred x R))) true ≤ 1 / 3 := by
            have := acceptProb_add_errorProb_true (V₁ x (oraclePrefixSearch (passPred x R)))
            linarith
          have h16 := herr_V₂ (oraclePrefixSearch (passPred x R)) true herr
          have h16B : 16 * (Bad2 R).card ^ 2 ≤ 2 ^ m2 x.length := by
            have heq : (Bad2 R).card = errorCount (V₂ x (oraclePrefixSearch (passPred x R))) true := rfl
            rw [heq]; omega
          have hfrac := two_shift_good_pair_fraction_ge (Bad2 R) h16B
          have hpos2 : (0 : ℚ) < ((2 ^ m2 x.length * 2 ^ m2 x.length : ℕ) : ℚ) := by positivity
          rw [div_le_div_iff₀ (by norm_num) hpos2] at hfrac
          have hnat : 15 * (2 ^ m2 x.length * 2 ^ m2 x.length) ≤
              (GoodPairsFor R).card * 16 := by exact_mod_cast hfrac
          omega
        let GoodTriples :=
          (GoodRs.sigma fun R => GoodPairsFor R) ×ˢ (Finset.univ : Finset (Fin (2 ^ padS x.length)))
        have hcard : GoodTriples.card ≤
            (Finset.univ.filter fun s : Fin (2 ^ (crS * (x.length + 1) ^ krS)) =>
              decide ((∀ r', (let p := (unpackSeed x.length s).1
                let πStar := oraclePrefixSearch (passPred x p.1)
                passPred x p.1 πStar && (V₂ x πStar (xorFin r' p.2.1) || V₂ x πStar (xorFin r' p.2.2))) = true) ∨
                (∀ π, (!passPred x (unpackSeed x.length s).1.1 π) = true)) = true).card := by
          refine Finset.card_le_card_of_injOn
            (fun z => (unpackSeed x.length).symm ((z.1.1, z.1.2), z.2)) ?_ ?_
          · intro ⟨⟨R, u⟩, pad⟩ hz
            have hsig := (Finset.mem_product.mp hz).1
            rcases Finset.mem_sigma.mp hsig with ⟨hR, hu⟩
            have hex : ∃ π, passPred x R π = true := ⟨π₀, by simp [passPred, hπ₀]⟩
            have hpassStar : passPred x R (oraclePrefixSearch (passPred x R)) = true :=
              (oraclePrefixSearch_spec (passPred x R) hex).1
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              decide_eq_true_eq]
            left
            intro r'
            rw [(unpackSeed x.length).apply_symm_apply]
            simp only [hpassStar, Bool.true_and, Bool.or_eq_true]
            rcases (Finset.mem_filter.mp hu).2 r' with h1 | h2
            · left; simp only [Bad2, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1; exact h1
            · right; simp only [Bad2, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h2; exact h2
          · intro ⟨⟨R1, u1⟩, pad1⟩ _ ⟨⟨R2, u2⟩, pad2⟩ _ heq
            have h := (unpackSeed x.length).symm.injective heq
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
            rfl
        have hGT_bound : 225 * 2 ^ (crS * (x.length + 1) ^ krS) ≤ 256 * GoodTriples.card := by
          have hGT_eq : GoodTriples.card =
              (∑ R ∈ GoodRs, (GoodPairsFor R).card) * 2 ^ padS x.length := by
            simp [GoodTriples, Finset.card_product, Finset.card_sigma]
          rw [hS_split_eq x.length, hGT_eq]
          have hsum_ge : 15 * (GoodRs.card * (2 ^ m2 x.length * 2 ^ m2 x.length)) ≤
              16 * ∑ R ∈ GoodRs, (GoodPairsFor R).card := by
            rw [Finset.mul_sum]
            calc 15 * (GoodRs.card * (2 ^ m2 x.length * 2 ^ m2 x.length))
                = ∑ _R ∈ GoodRs, 15 * (2 ^ m2 x.length * 2 ^ m2 x.length) := by
                    rw [Finset.sum_const, smul_eq_mul]; ring
              _ ≤ ∑ R ∈ GoodRs, 16 * (GoodPairsFor R).card := Finset.sum_le_sum hGoodPairs_ge
          have h225 : 225 * ((2 ^ m1 x.length) ^ kRep x.length * (2 ^ m2 x.length * 2 ^ m2 x.length)) ≤
              256 * ∑ R ∈ GoodRs, (GoodPairsFor R).card := by
            have h1 := Nat.mul_le_mul_left 15 hsum_ge
            have h2 := Nat.mul_le_mul_right (15 * (2 ^ m2 x.length * 2 ^ m2 x.length)) hGoodRs_frac
            linarith
          have h3 := Nat.mul_le_mul_right (2 ^ padS x.length) h225
          linarith
        have hnat' : 2 ^ (crS * (x.length + 1) ^ krS) ≤
            2 * (Finset.univ.filter fun s : Fin (2 ^ (crS * (x.length + 1) ^ krS)) =>
              decide ((∀ r', (let p := (unpackSeed x.length s).1
                let πStar := oraclePrefixSearch (passPred x p.1)
                passPred x p.1 πStar && (V₂ x πStar (xorFin r' p.2.1) || V₂ x πStar (xorFin r' p.2.2))) = true) ∨
                (∀ π, (!passPred x (unpackSeed x.length s).1.1 π) = true)) = true).card := by
          omega
        have hq : ((2 ^ (crS * (x.length + 1) ^ krS) : ℕ) : ℚ) ≤
            2 * ((Finset.univ.filter fun s : Fin (2 ^ (crS * (x.length + 1) ^ krS)) =>
              decide ((∀ r', (let p := (unpackSeed x.length s).1
                let πStar := oraclePrefixSearch (passPred x p.1)
                passPred x p.1 πStar && (V₂ x πStar (xorFin r' p.2.1) || V₂ x πStar (xorFin r' p.2.2))) = true) ∨
                (∀ π, (!passPred x (unpackSeed x.length s).1.1 π) = true)) = true).card : ℚ) := by
          exact_mod_cast hnat'
        push_cast at hq ⊢; linarith

/-- **Goldreich–Zuckerman Corollary (`MA ⊆ Σ₂^P ∩ Π₂^P`):**
Immediate from `gz97_ma_subset_zppnp` and `gz97_zppnp_subset_sigma2_inter_pi2`. -/
theorem gz97_ma_subset_sigma2_inter_pi2 {L : Word → Bool} (hMA : InMA L) :
    InSigma2 L ∧ InPi2 L :=
  gz97_zppnp_subset_sigma2_inter_pi2 (gz97_ma_subset_zppnp hMA)

end MAInZPPNP

end PNP.GZ97BPPInSigma2AndMAInZPPNPCore
