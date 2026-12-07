/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PNP.ZF87ProbQuantifierCalculusCore
import Mathlib.Tactic.Ring

/-!
# Zachos–Fürer (1987): Quantifier Swapping, Perfect Completeness (`AM = AM_1`), & `PH` Absorption

This module proves the three flagship complexity-theoretic theorems of Stathis Zachos and Martin
Fürer, *"Probabilistic quantifiers vs. distrustful adversaries"*, *7th Conference on Foundations
of Software Technology and Theoretical Computer Science (FSTTCS '87)*, Lecture Notes in Computer
Science **287**, pp. 443–455, 1987 (`doi:10.1007/3-540-18625-5_67`).

## Contents

1. **Section 1 (Flagship Theorem 1 — Exact Quantifier-Swapping & Alternation Collapse):**
   For every `PolyClosed` class `𝒞`:
   - `zf87_exists_bp_subset_bp_exists`: `∃ · ∃⁺ · 𝒞 ⊆ ∃⁺ · ∃ · 𝒞` (`MA ⊆ AM`),
   - `zf87_forall_bp_subset_bp_forall`: `∀ · ∃⁺ · 𝒞 ⊆ ∃⁺ · ∀ · 𝒞` (`∀ · BPP ⊆ coAM`),
   - `zf87_exists_corp_subset_corp_exists`: `∃ · ∀ᴿ · 𝒞 ⊆ ∀ᴿ · ∃ · 𝒞`,
   - `zf87_exists_bp_exists_subset_bp_exists` (`MAM ⊆ AM`),
     `zf87_bp_exists_bp_exists_subset_bp_exists` (`AMAM ⊆ AM`), and
     `zf87_iter_bp_exists_collapse` collapsing arbitrary finite alternations of `∃⁺` and `∃` down
     to `∃⁺ · ∃ · 𝒞`.
2. **Section 2 (Flagship Theorem 2 — Zachos–Fürer `k`-Tape Shift-Covering & Perfect Completeness):**
   Pure-`ℕ`/`ℚ` `k`-tape shift-covering lemmas (`zf87_exists_covering_shifts`,
   `zf87_shift_cover_soundness`) proving **`zf87_bp_exists_eq_corp_exists`**
   (`∃⁺ · ∃ · 𝒞 = ∀ᴿ · ∃ · 𝒞`), yielding **`AM = ∀ᴿ · NP = AM_1`** (every two-sided Arthur–Merlin
   protocol has an equivalent `2`-round protocol with exact completeness `= 1`).
3. **Section 3 (Flagship Theorem 3 — `BPP ⊆ Σ_2^P ∩ Π_2^P` & `PH` Quantifier Absorption):**
   From `∀ᴿ · 𝒟 ⊆ ∀ · 𝒟` (`zf87_corp_subset_forall`) and perfect completeness, derives
   `zf87_bp_ph_collapse_absorption`: `∃⁺ · Σ_k^P ⊆ Π_{k+1}^P` (for `k ≥ 1`),
   `BPP ⊆ Σ_2^P ∩ Π_2^P`, `AM ⊆ Π_2^P`, and `coNP ⊆ AM ⇒ Π_2^P = Σ_2^P = PH`.
-/

namespace PNP.ZF87

open scoped BigOperators
open Classical in
attribute [local instance] Classical.propDecidable

/-! ## Section 1: Flagship Theorem 1 (Zachos–Fürer Quantifier-Swapping Lemmas) -/

/-- Exact one-sided embedding `∀ᴿ · 𝒟 ⊆ ∀ · 𝒟` (valid for any complexity class `𝒟`). -/
theorem zf87_corp_subset_forall {𝒟 : LangClass} {L : Lang} (hL : CoRandomOp 𝒟 L) :
    ForallOp 𝒟 L := by
  obtain ⟨R, m, hR, hspec⟩ := hL
  refine ⟨R, m, hR, fun x => ?_⟩
  constructor
  · intro hLx
    exact (probTrue_eq_one_iff _ _).mp ((hspec x).1 hLx)
  · intro hall
    have h1 : probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true) = 1 :=
      (probTrue_eq_one_iff _ _).mpr hall
    cases hLx : L x
    · have hle := (hspec x).2 hLx
      linarith
    · rfl

/-- Exact one-sided embedding `∃ᴿ · 𝒟 ⊆ ∃ · 𝒟` (dual to `zf87_corp_subset_forall`). -/
theorem zf87_rp_subset_exists {𝒟 : LangClass} {L : Lang} (hL : OneSidedProbOp 𝒟 L) :
    ExistsOp 𝒟 L := by
  obtain ⟨R, m, hR, hspec⟩ := hL
  refine ⟨R, m, hR, fun x => ?_⟩
  constructor
  · intro hLx
    have hge := (hspec x).1 hLx
    by_contra hno
    push Not at hno
    have h0 : probTrue (m.eval x.length) (fun r => R (pairWord x (vecToWord r)) = true) = 0 :=
      (probTrue_eq_zero_iff _ _).mpr fun r => hno r
    linarith
  · rintro ⟨r, hr⟩
    cases hLx : L x
    · have h0 := (probTrue_eq_zero_iff _ _).mp ((hspec x).2 hLx) r
      exact (h0 hr).elim
    · rfl

/-- Helper: `2^a / 2^(a + c) = 1 / 2^c` in `ℚ`. -/
private theorem rat_pow_div_add (a c : ℕ) :
    (2 ^ a : ℚ) * ((1 : ℚ) / (2 ^ (a + c) : ℚ)) = (1 : ℚ) / (2 ^ c : ℚ) := by
  rw [pow_add]
  have h1 : (2 ^ a : ℚ) ≠ 0 := by positivity
  have h2 : (2 ^ c : ℚ) ≠ 0 := by positivity
  field_simp [h1, h2]

/-- **Flagship Theorem 1a (`zf87_exists_bp_subset_bp_exists` — `∃ · ∃⁺ · 𝒞 ⊆ ∃⁺ · ∃ · 𝒞`):**
For every `PolyClosed` class `𝒞`, existential quantification can be pushed inside the
probabilistic quantifier `∃⁺`: amplifying `∃⁺` to error `≤ 2^{-(p(|x|) + 4)}` allows a union bound
over all `2^{p(|x|)}` witnesses `y` on NO instances while preserving acceptance `≥ 15/16 ≥ 3/4`
on YES instances. -/
theorem zf87_exists_bp_subset_bp_exists {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang}
    (hL : ExistsOp (ProbOp 𝒞) L) : ProbOp (ExistsOp 𝒞) L := by
  obtain ⟨R₁, p, hR₁, hspec₁⟩ := hL
  -- Amplify `R₁ ∈ ProbOp 𝒞` to error `≤ 2^{-(p(|z|) + 4)}`.
  let q : PolyBound := p.add (PolyBound.const 2)
  obtain ⟨R₂, m, hR₂, hspec₂⟩ := zf87_bp_amplification h𝒞 hR₁ q
  let pairLenB : PolyBound := (PolyBound.linear 2 1).add p
  let m' : PolyBound := m.comp pairLenB
  -- Build the swapped verifier program taking `pairWord (pairWord x r) yBig` and feeding
  -- `pairWord (pairWord x (slice yBig 0 (p |x|))) (slice r 0 (m |pairWord x y|))` to `R₂`.
  let xP : WordProg := .fst (.fst .input)
  let rP : WordProg := .snd (.fst .input)
  let yP : WordProg := .prefixSlice (.snd .input) p xP
  let xyP : WordProg := .pair xP yP
  let rSliceP : WordProg := .prefixSlice rP m xyP
  let swapProg : WordProg := .pair xyP rSliceP
  let S : Lang := fun z =>
    decide (∃ yBig : BinVec (p.eval z.length), R₂ (swapProg.eval (pairWord z (vecToWord yBig))) = true)
  have hS_mem : ExistsOp 𝒞 S := by
    refine ⟨fun u => R₂ (swapProg.eval u), p, h𝒞.precomp swapProg hR₂, fun z => ?_⟩
    simp [S]
  refine ⟨S, m', hS_mem, fun x => ?_⟩
  set px := p.eval x.length
  set mx' := m'.eval x.length
  have hm_le : ∀ y : BinVec px, m.eval (pairWord x (vecToWord y)).length ≤ mx' := by
    intro y
    have h1 : (pairWord x (vecToWord y)).length ≤ pairLenB.eval x.length := by
      rw [pairWord_length, vecToWord_length]
      have hlin := PolyBound.le_linear_eval 2 1 x.length
      have hadd := PolyBound.le_add_eval (PolyBound.linear 2 1) p x.length
      dsimp only [pairLenB, px]; omega
    exact (m.eval_mono h1).trans (PolyBound.le_comp_eval m pairLenB x.length)
  have hpx_le : ∀ r : BinVec mx', px ≤ p.eval (pairWord x (vecToWord r)).length := fun r => by
    apply p.eval_mono
    rw [pairWord_length, vecToWord_length]; omega
  -- Exact equivalence of `S (pairWord x (vecToWord r)) = true` with `∃ y : BinVec px, ...`.
  have hS_iff : ∀ r : BinVec mx',
      S (pairWord x (vecToWord r)) = true ↔
        ∃ y : BinVec px,
          R₂ (pairWord (pairWord x (vecToWord y))
            (vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
              r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩))) = true := by
    intro r
    simp only [S, decide_eq_true_eq]
    constructor
    · rintro ⟨yBig, hyBig⟩
      let y : BinVec px := fun i => yBig ⟨i.1, Nat.lt_of_lt_of_le i.2 (hpx_le r)⟩
      refine ⟨y, ?_⟩
      have hsy : sliceWord (vecToWord yBig) 0 px = vecToWord y :=
        sliceWord_zero_vecToWord (hpx_le r) yBig
      have hsr : sliceWord (vecToWord r) 0 (m.eval (pairWord x (vecToWord y)).length) =
          vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
            r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩) :=
        sliceWord_zero_vecToWord (hm_le y) r
      have hev : swapProg.eval (pairWord (pairWord x (vecToWord r)) (vecToWord yBig)) =
          pairWord (pairWord x (vecToWord y))
            (vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
              r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩)) := by
        simp only [swapProg, xyP, yP, rSliceP, xP, rP, WordProg.eval, fstWord_pairWord,
          sndWord_pairWord, px, hsy, hsr]
      rw [← hev]
      exact hyBig
    · rintro ⟨y, hy⟩
      refine ⟨padVec y, ?_⟩
      have hsy : sliceWord (vecToWord (padVec (m := p.eval (pairWord x (vecToWord r)).length) y))
          0 px = vecToWord y := sliceWord_zero_padVec (hpx_le r) y
      have hsr : sliceWord (vecToWord r) 0 (m.eval (pairWord x (vecToWord y)).length) =
          vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
            r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩) :=
        sliceWord_zero_vecToWord (hm_le y) r
      have hev : swapProg.eval
          (pairWord (pairWord x (vecToWord r))
            (vecToWord (padVec (m := p.eval (pairWord x (vecToWord r)).length) y))) =
          pairWord (pairWord x (vecToWord y))
            (vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
              r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩)) := by
        simp only [swapProg, xyP, yP, rSliceP, xP, rP, WordProg.eval, fstWord_pairWord,
          sndWord_pairWord, px, hsy, hsr]
      rw [hev]
      exact hy
  -- Lower bound on `q.eval |pairWord x y|`: at least `px + 4`.
  have hq_ge : ∀ y : BinVec px, px + 4 ≤ q.eval (pairWord x (vecToWord y)).length := by
    intro y
    have hlen : x.length ≤ (pairWord x (vecToWord y)).length := by
      rw [pairWord_length]; omega
    have h1 := q.eval_mono hlen
    have h2 := PolyBound.le_add_eval p (PolyBound.const 2) x.length
    have h3 : (PolyBound.const 2).eval x.length = 4 := by simp [PolyBound.eval, PolyBound.const]
    dsimp only [q, px] at *; omega
  constructor
  · intro hLx
    obtain ⟨y, hy⟩ := (hspec₁ x).mp hLx
    have hdrop :
        probTrue mx' (fun r =>
          R₂ (pairWord (pairWord x (vecToWord y))
            (vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
              r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩))) = true) =
        probTrue (m.eval (pairWord x (vecToWord y)).length)
          (fun r₀ => R₂ (pairWord (pairWord x (vecToWord y)) (vecToWord r₀)) = true) :=
      probTrue_prefix_drop (hm_le y)
        (fun r₀ => R₂ (pairWord (pairWord x (vecToWord y)) (vecToWord r₀)) = true)
    have hmono :
        probTrue mx' (fun r =>
          R₂ (pairWord (pairWord x (vecToWord y))
            (vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
              r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩))) = true) ≤
        probTrue mx' (fun r => S (pairWord x (vecToWord r)) = true) :=
      probTrue_mono fun r hr => (hS_iff r).mpr ⟨y, hr⟩
    have hyes := (hspec₂ (pairWord x (vecToWord y))).1 hy
    have h4 : 4 ≤ q.eval (pairWord x (vecToWord y)).length := by
      have := hq_ge y; omega
    have hpow : (2 ^ 4 : ℚ) ≤ (2 ^ (q.eval (pairWord x (vecToWord y)).length) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) h4
    have hinv : (1 : ℚ) / (2 ^ (q.eval (pairWord x (vecToWord y)).length) : ℚ) ≤ (1 : ℚ) / 16 := by
      have hpos : (0 : ℚ) < (2 ^ 4 : ℚ) := by positivity
      have := one_div_le_one_div_of_le hpos hpow
      norm_num at this ⊢
      exact this
    linarith
  · intro hLx
    rw [probTrue_congr hS_iff]
    have hub := probTrue_exists_le (m := mx') (I := BinVec px)
      (fun y r => R₂ (pairWord (pairWord x (vecToWord y))
        (vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
          r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩))) = true)
    have hterm : ∀ y : BinVec px,
        probTrue mx' (fun r => R₂ (pairWord (pairWord x (vecToWord y))
          (vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
            r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩))) = true) ≤
        (1 : ℚ) / (2 ^ (px + 4) : ℚ) := by
      intro y
      rw [probTrue_prefix_drop (hm_le y)
        (fun r₀ => R₂ (pairWord (pairWord x (vecToWord y)) (vecToWord r₀)) = true)]
      have hfalse : R₁ (pairWord x (vecToWord y)) = false := by
        cases h : R₁ (pairWord x (vecToWord y))
        · rfl
        · have htrue : L x = true := (hspec₁ x).mpr ⟨y, h⟩
          simp [hLx] at htrue
      have hno := (hspec₂ (pairWord x (vecToWord y))).2 hfalse
      have hpow : (2 ^ (px + 4) : ℚ) ≤ (2 ^ (q.eval (pairWord x (vecToWord y)).length) : ℚ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) (hq_ge y)
      have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 ^ (px + 4) : ℚ)) hpow
      exact hno.trans hinv
    have hsum : (∑ y : BinVec px,
        probTrue mx' (fun r => R₂ (pairWord (pairWord x (vecToWord y))
          (vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
            r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩))) = true)) ≤
        (2 ^ px : ℚ) * ((1 : ℚ) / (2 ^ (px + 4) : ℚ)) := by
      calc (∑ y : BinVec px, _)
          ≤ ∑ _y : BinVec px, ((1 : ℚ) / (2 ^ (px + 4) : ℚ)) :=
            Finset.sum_le_sum fun y _ => hterm y
        _ = (2 ^ px : ℚ) * ((1 : ℚ) / (2 ^ (px + 4) : ℚ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    rw [rat_pow_div_add px 4] at hsum
    have h16 : (1 : ℚ) / (2 ^ 4 : ℚ) ≤ (1 : ℚ) / 4 := by norm_num
    exact (hub.trans hsum).trans h16

/-- **Flagship Theorem 1b (`zf87_forall_bp_subset_bp_forall` — `∀ · ∃⁺ · 𝒞 ⊆ ∃⁺ · ∀ · 𝒞`):**
Immediate by De Morgan duality and self-duality of `∃⁺`. -/
theorem zf87_forall_bp_subset_bp_forall {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang}
    (hL : ForallOp (ProbOp 𝒞) L) : ProbOp (ForallOp 𝒞) L := by
  have h1 : ExistsOp (ProbOp (ComplClass 𝒞)) (fun x => !L x) := by
    have hmem : ComplClass (ForallOp (ProbOp 𝒞)) (fun x => !L x) := by
      simpa [ComplClass] using hL
    rw [complClass_forallOp, complClass_probOp] at hmem
    exact hmem
  have h2 : ProbOp (ExistsOp (ComplClass 𝒞)) (fun x => !L x) :=
    zf87_exists_bp_subset_bp_exists (polyClosed_complClass h𝒞) h1
  have h3 : ComplClass (ProbOp (ExistsOp (ComplClass 𝒞))) L := h2
  rw [complClass_probOp, complClass_existsOp, complClass_involutive] at h3
  exact h3

/-- **Flagship Theorem 1c (`zf87_exists_corp_subset_corp_exists` — `∃ · ∀ᴿ · 𝒞 ⊆ ∀ᴿ · ∃ · 𝒞`):**
Exact one-sided swapping preserving completeness `= 1`: amplifying `∀ᴿ` to error `≤ 2^{-(p+2)}`
yields exact completeness `= 1` on YES instances and soundness `≤ 1/4 ≤ 1/2` on NO instances. -/
theorem zf87_exists_corp_subset_corp_exists {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang}
    (hL : ExistsOp (CoRandomOp 𝒞) L) : CoRandomOp (ExistsOp 𝒞) L := by
  obtain ⟨R₁, p, hR₁, hspec₁⟩ := hL
  let q : PolyBound := p.add (PolyBound.const 1)
  obtain ⟨R₂, m, hR₂, hspec₂⟩ := zf87_corp_amplification h𝒞 hR₁ q
  let pairLenB : PolyBound := (PolyBound.linear 2 1).add p
  let m' : PolyBound := m.comp pairLenB
  let xP : WordProg := .fst (.fst .input)
  let rP : WordProg := .snd (.fst .input)
  let yP : WordProg := .prefixSlice (.snd .input) p xP
  let xyP : WordProg := .pair xP yP
  let rSliceP : WordProg := .prefixSlice rP m xyP
  let swapProg : WordProg := .pair xyP rSliceP
  let S : Lang := fun z =>
    decide (∃ yBig : BinVec (p.eval z.length), R₂ (swapProg.eval (pairWord z (vecToWord yBig))) = true)
  have hS_mem : ExistsOp 𝒞 S := by
    refine ⟨fun u => R₂ (swapProg.eval u), p, h𝒞.precomp swapProg hR₂, fun z => ?_⟩
    simp [S]
  refine ⟨S, m', hS_mem, fun x => ?_⟩
  set px := p.eval x.length
  set mx' := m'.eval x.length
  have hm_le : ∀ y : BinVec px, m.eval (pairWord x (vecToWord y)).length ≤ mx' := by
    intro y
    have h1 : (pairWord x (vecToWord y)).length ≤ pairLenB.eval x.length := by
      rw [pairWord_length, vecToWord_length]
      have hlin := PolyBound.le_linear_eval 2 1 x.length
      have hadd := PolyBound.le_add_eval (PolyBound.linear 2 1) p x.length
      dsimp only [pairLenB, px]; omega
    exact (m.eval_mono h1).trans (PolyBound.le_comp_eval m pairLenB x.length)
  have hpx_le : ∀ r : BinVec mx', px ≤ p.eval (pairWord x (vecToWord r)).length := fun r => by
    apply p.eval_mono
    rw [pairWord_length, vecToWord_length]; omega
  have hS_iff : ∀ r : BinVec mx',
      S (pairWord x (vecToWord r)) = true ↔
        ∃ y : BinVec px,
          R₂ (pairWord (pairWord x (vecToWord y))
            (vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
              r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩))) = true := by
    intro r
    simp only [S, decide_eq_true_eq]
    constructor
    · rintro ⟨yBig, hyBig⟩
      let y : BinVec px := fun i => yBig ⟨i.1, Nat.lt_of_lt_of_le i.2 (hpx_le r)⟩
      refine ⟨y, ?_⟩
      have hsy : sliceWord (vecToWord yBig) 0 px = vecToWord y :=
        sliceWord_zero_vecToWord (hpx_le r) yBig
      have hsr : sliceWord (vecToWord r) 0 (m.eval (pairWord x (vecToWord y)).length) =
          vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
            r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩) :=
        sliceWord_zero_vecToWord (hm_le y) r
      have hev : swapProg.eval (pairWord (pairWord x (vecToWord r)) (vecToWord yBig)) =
          pairWord (pairWord x (vecToWord y))
            (vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
              r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩)) := by
        simp only [swapProg, xyP, yP, rSliceP, xP, rP, WordProg.eval, fstWord_pairWord,
          sndWord_pairWord, px, hsy, hsr]
      rw [← hev]
      exact hyBig
    · rintro ⟨y, hy⟩
      refine ⟨padVec y, ?_⟩
      have hsy : sliceWord (vecToWord (padVec (m := p.eval (pairWord x (vecToWord r)).length) y))
          0 px = vecToWord y := sliceWord_zero_padVec (hpx_le r) y
      have hsr : sliceWord (vecToWord r) 0 (m.eval (pairWord x (vecToWord y)).length) =
          vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
            r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩) :=
        sliceWord_zero_vecToWord (hm_le y) r
      have hev : swapProg.eval
          (pairWord (pairWord x (vecToWord r))
            (vecToWord (padVec (m := p.eval (pairWord x (vecToWord r)).length) y))) =
          pairWord (pairWord x (vecToWord y))
            (vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
              r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩)) := by
        simp only [swapProg, xyP, yP, rSliceP, xP, rP, WordProg.eval, fstWord_pairWord,
          sndWord_pairWord, px, hsy, hsr]
      rw [hev]
      exact hy
  have hq_ge : ∀ y : BinVec px, px + 2 ≤ q.eval (pairWord x (vecToWord y)).length := by
    intro y
    have hlen : x.length ≤ (pairWord x (vecToWord y)).length := by
      rw [pairWord_length]; omega
    have h1 := q.eval_mono hlen
    have h2 := PolyBound.le_add_eval p (PolyBound.const 1) x.length
    have h3 : (PolyBound.const 1).eval x.length = 2 := by simp [PolyBound.eval, PolyBound.const]
    dsimp only [q, px] at *; omega
  constructor
  · intro hLx
    obtain ⟨y, hy⟩ := (hspec₁ x).mp hLx
    have hall := (probTrue_eq_one_iff _ _).mp ((hspec₂ (pairWord x (vecToWord y))).1 hy)
    rw [probTrue_eq_one_iff]
    intro r
    exact (hS_iff r).mpr ⟨y, hall _⟩
  · intro hLx
    rw [probTrue_congr hS_iff]
    have hub := probTrue_exists_le (m := mx') (I := BinVec px)
      (fun y r => R₂ (pairWord (pairWord x (vecToWord y))
        (vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
          r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩))) = true)
    have hterm : ∀ y : BinVec px,
        probTrue mx' (fun r => R₂ (pairWord (pairWord x (vecToWord y))
          (vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
            r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩))) = true) ≤
        (1 : ℚ) / (2 ^ (px + 2) : ℚ) := by
      intro y
      rw [probTrue_prefix_drop (hm_le y)
        (fun r₀ => R₂ (pairWord (pairWord x (vecToWord y)) (vecToWord r₀)) = true)]
      have hfalse : R₁ (pairWord x (vecToWord y)) = false := by
        cases h : R₁ (pairWord x (vecToWord y))
        · rfl
        · have htrue : L x = true := (hspec₁ x).mpr ⟨y, h⟩
          simp [hLx] at htrue
      have hno := (hspec₂ (pairWord x (vecToWord y))).2 hfalse
      have hpow : (2 ^ (px + 2) : ℚ) ≤ (2 ^ (q.eval (pairWord x (vecToWord y)).length) : ℚ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) (hq_ge y)
      have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 ^ (px + 2) : ℚ)) hpow
      exact hno.trans hinv
    have hsum : (∑ y : BinVec px,
        probTrue mx' (fun r => R₂ (pairWord (pairWord x (vecToWord y))
          (vecToWord (fun i : Fin (m.eval (pairWord x (vecToWord y)).length) =>
            r ⟨i.1, Nat.lt_of_lt_of_le i.2 (hm_le y)⟩))) = true)) ≤
        (2 ^ px : ℚ) * ((1 : ℚ) / (2 ^ (px + 2) : ℚ)) := by
      calc (∑ y : BinVec px, _)
          ≤ ∑ _y : BinVec px, ((1 : ℚ) / (2 ^ (px + 2) : ℚ)) :=
            Finset.sum_le_sum fun y _ => hterm y
        _ = (2 ^ px : ℚ) * ((1 : ℚ) / (2 ^ (px + 2) : ℚ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    rw [rat_pow_div_add px 2] at hsum
    have h4 : (1 : ℚ) / (2 ^ 2 : ℚ) ≤ (1 : ℚ) / 2 := by norm_num
    exact (hub.trans hsum).trans h4

/-- Specialization: `MA = ∃ · BPP ⊆ BP · NP = AM`. -/
theorem zf87_ma_subset_am {L : Lang} (hL : ClassMA L) : ClassAM L :=
  zf87_exists_bp_subset_bp_exists polyClosed_classP hL

/-- Specialization: `∀ · BPP ⊆ BP · coNP = coAM`. -/
theorem zf87_forall_bpp_subset_coam {L : Lang} (hL : ForallOp ClassBPP L) : ClassCoAM L :=
  zf87_forall_bp_subset_bp_forall polyClosed_classP hL

/-- **Babai–Zachos–Fürer `MAM ⊆ AM` Collapse (`∃ · ∃⁺ · ∃ · 𝒞 ⊆ ∃⁺ · ∃ · 𝒞`):**
Swapping `∃` past `∃⁺` and merging `∃ · ∃ = ∃`. -/
theorem zf87_exists_bp_exists_subset_bp_exists {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang}
    (hL : ExistsOp (ProbOp (ExistsOp 𝒞)) L) : ProbOp (ExistsOp 𝒞) L := by
  have h1 : ProbOp (ExistsOp (ExistsOp 𝒞)) L :=
    zf87_exists_bp_subset_bp_exists (polyClosed_existsOp h𝒞) hL
  rw [zf87_exists_idempotent h𝒞] at h1
  exact h1

/-- **`AMAM ⊆ AM` Collapse (`∃⁺ · ∃ · ∃⁺ · ∃ · 𝒞 ⊆ ∃⁺ · ∃ · 𝒞`):**
Combining `MAM ⊆ AM` with idempotence `∃⁺ · ∃⁺ = ∃⁺`. -/
theorem zf87_bp_exists_bp_exists_subset_bp_exists {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang}
    (hL : ProbOp (ExistsOp (ProbOp (ExistsOp 𝒞))) L) : ProbOp (ExistsOp 𝒞) L := by
  have h1 : ProbOp (ProbOp (ExistsOp 𝒞)) L :=
    probOp_mono (fun _ => zf87_exists_bp_exists_subset_bp_exists h𝒞) hL
  rw [zf87_bp_idempotent (polyClosed_existsOp h𝒞)] at h1
  exact h1

/-- Iterated `k`-round Arthur–Merlin operator `(∃⁺ · ∃)^k · 𝒞`. -/
def IterAMOp (𝒞 : LangClass) : ℕ → LangClass
  | 0 => 𝒞
  | k + 1 => ProbOp (ExistsOp (IterAMOp 𝒞 k))

/-- **Arbitrary Finite Alternation Collapse (`zf87_iter_bp_exists_collapse`):**
For every `k ≥ 1` and `PolyClosed 𝒞`, `(∃⁺ · ∃)^k · 𝒞 = ∃⁺ · ∃ · 𝒞` (every constant-round
Arthur–Merlin hierarchy collapses to 2 rounds `AM`). -/
theorem zf87_iter_bp_exists_collapse {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) :
    ∀ k : ℕ, IterAMOp 𝒞 (k + 1) = ProbOp (ExistsOp 𝒞)
  | 0 => rfl
  | k + 1 => by
    change ProbOp (ExistsOp (IterAMOp 𝒞 (k + 1))) = ProbOp (ExistsOp 𝒞)
    rw [zf87_iter_bp_exists_collapse h𝒞 k]
    funext L
    apply propext
    constructor
    · exact zf87_bp_exists_bp_exists_subset_bp_exists h𝒞
    · exact probOp_mono (fun _ => existsOp_mono (fun _ => class_subset_probOp (polyClosed_existsOp h𝒞))) ∘
        fun h => by
          have h' : ProbOp (ExistsOp (ExistsOp 𝒞)) L := by
            rw [zf87_exists_idempotent h𝒞]; exact h
          exact h'

/-! ## Section 2: Flagship Theorem 2 (Zachos–Fürer `k`-Tape Shift-Covering & `AM = AM_1`) -/

/-- **Zachos–Fürer Exact `k`-Tape Shift-Covering Completeness Lemma (`zf87_exists_covering_shifts`):**
If a good set `G : BinVec m → Prop` has failure count satisfying `k * countTrue m (¬ G) < 2^m`,
then for EVERY `k`-tuple of random tapes `rs : Fin k → BinVec m`, there EXISTS a single shift
`s : BinVec m` such that `∀ j : Fin k, G (vecXor (rs j) s)`. -/
theorem zf87_exists_covering_shifts (k m : ℕ) (G : BinVec m → Prop) [DecidablePred G]
    (hG : k * countTrue m (fun r => ¬ G r) < 2 ^ m) (rs : Fin k → BinVec m) :
    ∃ s : BinVec m, ∀ j : Fin k, G (vecXor (rs j) s) := by
  have hbad_le : countTrue m (fun s => ∃ j : Fin k, ¬ G (vecXor (rs j) s)) ≤
      k * countTrue m (fun r => ¬ G r) := by
    calc countTrue m (fun s => ∃ j : Fin k, ¬ G (vecXor (rs j) s))
        ≤ ∑ j : Fin k, countTrue m (fun s => ¬ G (vecXor (rs j) s)) :=
          countTrue_exists_le (fun j s => ¬ G (vecXor (rs j) s))
      _ = ∑ _j : Fin k, countTrue m (fun r => ¬ G r) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcomm : countTrue m (fun s => ¬ G (vecXor (rs j) s)) =
              countTrue m (fun s => ¬ G (vecXor s (rs j))) :=
            countTrue_congr fun s => by rw [vecXor_comm]
          rw [hcomm, countTrue_xor_shift (rs j) (fun r => ¬ G r)]
      _ = k * countTrue m (fun r => ¬ G r) := by
          simp [Finset.sum_const]
  have hlt : countTrue m (fun s => ∃ j : Fin k, ¬ G (vecXor (rs j) s)) < 2 ^ m :=
    Nat.lt_of_le_of_lt hbad_le hG
  have htot := countTrue_add_not m (fun s => ∃ j : Fin k, ¬ G (vecXor (rs j) s))
  have hpos : 0 < countTrue m (fun s => ¬ ∃ j : Fin k, ¬ G (vecXor (rs j) s)) := by omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hs
  exact ⟨s, hs⟩

/-- **Zachos–Fürer Exact `k`-Tape Shift-Covering Soundness Lemma (`zf87_shift_cover_soundness`):**
Union-bounding over all `2^m` choices of a single shift `s : BinVec m`, the probability over `k`
independent uniform random tapes `r₁, …, r_k ∈ {0, 1}^m` that a cheating prover can find `s` with
`∀ j, B (r_j ⊕ s)` is at most `2^m * (probTrue m B)^k`. -/
theorem zf87_shift_cover_soundness (k m : ℕ) (B : BinVec m → Prop) [DecidablePred B] :
    probTrue (k * m) (fun rAll => ∃ s : BinVec m, ∀ j : Fin k, B (vecXor (unflattenVec rAll j) s)) ≤
      (2 ^ m : ℚ) * (probTrue m B) ^ k := by
  have hub := probTrue_exists_le (m := k * m) (I := BinVec m)
    (fun s rAll => ∀ j : Fin k, B (vecXor (unflattenVec rAll j) s))
  have hterm : ∀ s : BinVec m,
      probTrue (k * m) (fun rAll => ∀ j : Fin k, B (vecXor (unflattenVec rAll j) s)) =
        (probTrue m B) ^ k := by
    intro s
    rw [probTrue_all_blocks (k := k) (m := m) (fun r => B (vecXor r s)), probTrue_xor_shift]
  simp_rw [hterm] at hub
  simpa [Finset.sum_const, nsmul_eq_mul, card_binVec] using hub

/-- Elementary exponential-dominates-quadratic bound: `28 * u^2 < 2^u` for all `u ≥ 14`. -/
private theorem twenty_eight_sq_lt_pow (u : ℕ) (hu : 14 ≤ u) : 28 * u ^ 2 < 2 ^ u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
  induction d with
  | zero => decide
  | succ d ih =>
    have hstep : 28 * (14 + (d + 1)) ^ 2 ≤ 2 * (28 * (14 + d) ^ 2) := by
      have hsq : (14 + d) ^ 2 = 196 + 28 * d + d ^ 2 := by ring
      have hsq1 : (14 + (d + 1)) ^ 2 = 225 + 30 * d + d ^ 2 := by ring
      nlinarith
    have hpow : 2 ^ (14 + (d + 1)) = 2 * 2 ^ (14 + d) := by
      rw [show 14 + (d + 1) = (14 + d) + 1 by omega, pow_succ, Nat.mul_comm]
    omega

/-- **Flagship Theorem 2 (Zachos–Fürer 1987 Perfect Completeness — `zf87_bp_exists_eq_corp_exists`):**
For every `PolyClosed` class `𝒞`, **`∃⁺ · ∃ · 𝒞 = ∀ᴿ · ∃ · 𝒞`**.
In particular (`𝒞 = ClassP`), **`AM = BP · NP = coRP · NP = AM_1`**: every two-sided-error
Arthur–Merlin protocol has an equivalent `2`-round Arthur–Merlin protocol with **exact completeness
`= 1`** (`probTrue = 1` on every YES instance) and soundness error `≤ 1/2` on every NO instance! -/
theorem zf87_bp_exists_eq_corp_exists {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) :
    ProbOp (ExistsOp 𝒞) = CoRandomOp (ExistsOp 𝒞) := by
  funext L
  apply propext
  constructor
  · intro hL
    obtain ⟨R₁, m₀, hR₁, hspec₁⟩ := hL
    -- Amplify with `q := m₀.add (PolyBound.const 10)` (so `q ≥ m₀ + 20` and `m' ≤ 28 * q^2 < 2^q`).
    let q : PolyBound := m₀.add (PolyBound.const 10)
    obtain ⟨R₂, m', hR₂, hm'_ub, hspec₂⟩ :=
      zf87_bp_amplification_bounded (polyClosed_existsOp h𝒞) hR₁ hspec₁ q
    -- Unpack `R₂ ∈ ExistsOp 𝒞` into a deterministic/base predicate `R₀ ∈ 𝒞` with witness length `p`.
    obtain ⟨R₀, p, hR₀, hspec₀⟩ := hR₂
    -- Choose `k = m'` independent random tapes of length `m'` each (total coins `(m'.mul m')`).
    let pairLenB : PolyBound := (PolyBound.linear 2 1).add m'
    let wB : PolyBound := p.comp pairLenB
    let coinTotB : PolyBound := m'.mul m'
    let witTotB : PolyBound := m'.add (m'.mul wB)
    -- Program `stepProg` evaluates on `pairWord (pairWord (pairWord x rAll) wit) (unary j)` and
    -- extracts `pairWord (pairWord x (r_j ⊕ s)) (slice y_j 0 (p |pairWord x (r_j ⊕ s)|))`.
    let zP : WordProg := .fst .input
    let jP : WordProg := .snd .input
    let xP : WordProg := .fst (.fst zP)
    let rAllP : WordProg := .snd (.fst zP)
    let witP : WordProg := .snd zP
    let sP : WordProg := .prefixSlice witP m' xP
    let rjP : WordProg := .blockSlice rAllP jP m' xP
    let xrsP : WordProg := .pair xP (.xorWords rjP sP)
    let yAllP : WordProg := .polySlice witP m' xP (m'.mul wB) xP
    let yjP : WordProg := .prefixSlice (.blockSlice yAllP jP wB xP) p xrsP
    let stepProg : WordProg := .pair xrsP yjP
    let xSizeP : WordProg := .fst (.fst .input)
    have hAll := h𝒞.allLoop m' xSizeP (h𝒞.precomp stepProg hR₀)
    -- Wrap in `ExistsOp 𝒞` over witness length `witTotB` (evaluated on `|pairWord x rAll| ≥ |x|`).
    let S : Lang := fun u =>
      decide (∃ witBig : BinVec (witTotB.eval u.length),
        let k := m'.eval (xSizeP.eval (pairWord u (vecToWord witBig))).length
        (List.finRange k).all (fun j =>
          R₀ (stepProg.eval (pairWord (pairWord u (vecToWord witBig)) (unary j.1)))) = true)
    have hS_mem : ExistsOp 𝒞 S := by
      refine ⟨_, witTotB, hAll, fun u => ?_⟩
      simp only [S, decide_eq_true_eq]
    refine ⟨S, coinTotB, hS_mem, fun x => ?_⟩
    set mx := m'.eval x.length
    set qx := q.eval x.length
    set wx := wB.eval x.length
    have hqx_ge20 : 20 ≤ qx := by
      have h1 := PolyBound.le_add_eval m₀ (PolyBound.const 10) x.length
      have h2 : (PolyBound.const 10).eval x.length = 20 := by simp [PolyBound.eval, PolyBound.const]
      dsimp only [qx, q]; omega
    have hm₀_le_qx : m₀.eval x.length ≤ qx := by
      have h1 := PolyBound.le_add_eval m₀ (PolyBound.const 10) x.length
      dsimp only [qx, q]; omega
    have hmx_pos : 0 < mx := m'.eval_pos x.length
    have hmx_lt_pow : mx < 2 ^ qx := by
      have hub1 : mx ≤ 28 * qx * m₀.eval x.length := hm'_ub x.length
      have hub2 : 28 * qx * m₀.eval x.length ≤ 28 * qx ^ 2 := by nlinarith
      exact Nat.lt_of_le_of_lt (hub1.trans hub2) (twenty_eight_sq_lt_pow qx (by omega))
    have hmx_sq_le : mx * mx ≤ coinTotB.eval x.length := PolyBound.le_mul_eval m' m' x.length
    have hw_ge : ∀ r : BinVec mx, p.eval (pairWord x (vecToWord r)).length ≤ wx := by
      intro r
      have h1 : (pairWord x (vecToWord r)).length ≤ pairLenB.eval x.length := by
        rw [pairWord_length, vecToWord_length]
        have hlin := PolyBound.le_linear_eval 2 1 x.length
        have hadd := PolyBound.le_add_eval (PolyBound.linear 2 1) m' x.length
        dsimp only [pairLenB, mx]; omega
      exact (p.eval_mono h1).trans (PolyBound.le_comp_eval p pairLenB x.length)
    have hwit_le : ∀ rAll : BinVec (coinTotB.eval x.length),
        mx + (m'.mul wB).eval x.length ≤ witTotB.eval (pairWord x (vecToWord rAll)).length := by
      intro rAll
      have h1 := PolyBound.le_add_eval m' (m'.mul wB) x.length
      have h2 : x.length ≤ (pairWord x (vecToWord rAll)).length := by
        rw [pairWord_length]; omega
      exact h1.trans (witTotB.eval_mono h2)
    have hkw_le : mx * wx ≤ (m'.mul wB).eval x.length := PolyBound.le_mul_eval m' wB x.length
    -- Helper evaluating `xSizeP` on `pairWord (pairWord x (vecToWord rAll)) w`.
    have hxP_eq : ∀ (rAll : BinVec (coinTotB.eval x.length)) (w : Word),
        xSizeP.eval (pairWord (pairWord x (vecToWord rAll)) w) = x := fun rAll w => by
      simp [xSizeP, WordProg.eval]
    -- Characterize `S (pairWord x (vecToWord rAll)) = true` cleanly in terms of `∃ s, ∀ j, R₂ (x, r_j ⊕ s)`.
    have hS_iff : ∀ rAll : BinVec (coinTotB.eval x.length),
        S (pairWord x (vecToWord rAll)) = true ↔
          ∃ s : BinVec mx, ∀ j : Fin mx,
            R₂ (pairWord x (vecToWord (vecXor
              (unflattenVec (fun i : Fin (mx * mx) => rAll ⟨i.1, Nat.lt_of_lt_of_le i.2 hmx_sq_le⟩) j) s))) = true := by
      intro rAll
      simp only [S, decide_eq_true_eq]
      let rPrefix : BinVec (mx * mx) := fun i => rAll ⟨i.1, Nat.lt_of_lt_of_le i.2 hmx_sq_le⟩
      have hrj_eq : ∀ j : Fin mx,
          sliceWord (vecToWord rAll) (j.1 * mx) mx = vecToWord (unflattenVec rPrefix j) := by
        intro j
        apply List.ext_getElem
        · simp [sliceWord, vecToWord]
        · intro i h1 h2
          have hi : i < mx := by simpa [vecToWord] using h2
          have hlt : j.1 * mx + i < mx * mx := by
            have hj : j.1 + 1 ≤ mx := j.2
            have hm : (j.1 + 1) * mx ≤ mx * mx := Nat.mul_le_mul_right mx hj
            have hadd : j.1 * mx + mx = (j.1 + 1) * mx := by ring
            omega
          have hlt2 : j.1 * mx + i < coinTotB.eval x.length := Nat.lt_of_lt_of_le hlt hmx_sq_le
          simp [sliceWord, vecToWord, rPrefix, unflattenVec, List.getD_eq_getElem?_getD, hlt2]
      constructor
      · rintro ⟨witBig, hall⟩
        rw [hxP_eq] at hall
        simp only [List.all_eq_true, List.mem_finRange, true_implies] at hall
        have hmx_le_wit : mx ≤ witTotB.eval (pairWord x (vecToWord rAll)).length := by
          have := hwit_le rAll; omega
        let s : BinVec mx := fun i => witBig ⟨i.1, Nat.lt_of_lt_of_le i.2 hmx_le_wit⟩
        refine ⟨s, fun j => ?_⟩
        rw [hspec₀]
        have hj := hall j
        have hs_slice : sliceWord (vecToWord witBig) 0 mx = vecToWord s :=
          sliceWord_zero_vecToWord hmx_le_wit witBig
        have hxrs : xrsP.eval (pairWord (pairWord (pairWord x (vecToWord rAll)) (vecToWord witBig)) (unary j.1)) =
            pairWord x (vecToWord (vecXor (unflattenVec rPrefix j) s)) := by
          simp only [xrsP, xP, rjP, sP, rAllP, witP, zP, jP, WordProg.eval, fstWord_pairWord,
            sndWord_pairWord, unary_length, mx, hrj_eq j, hs_slice, xorWordList_vecToWord]
        set ysl := yjP.eval (pairWord (pairWord (pairWord x (vecToWord rAll)) (vecToWord witBig)) (unary j.1))
        have hysl_len : ysl.length = p.eval (pairWord x (vecToWord (vecXor (unflattenVec rPrefix j) s))).length := by
          simp only [ysl, yjP, WordProg.eval, sliceWord_length, hxrs]
        let yj : BinVec (p.eval (pairWord x (vecToWord (vecXor (unflattenVec rPrefix j) s))).length) :=
          wordToVec _ ysl
        refine ⟨yj, ?_⟩
        have hyj_eq : vecToWord yj = ysl := by
          apply List.ext_getElem
          · simp only [vecToWord_length, hysl_len]
          · intro i h1 h2
            simp [vecToWord, yj, wordToVec, List.getD_eq_getElem?_getD, h2]
        have hstep : stepProg.eval
            (pairWord (pairWord (pairWord x (vecToWord rAll)) (vecToWord witBig)) (unary j.1)) =
            pairWord (pairWord x (vecToWord (vecXor (unflattenVec rPrefix j) s))) (vecToWord yj) := by
          simp only [stepProg, WordProg.eval, hxrs, hyj_eq, ysl]
        rw [hstep] at hj
        exact hj
      · rintro ⟨s, hs⟩
        let ys : Fin mx → BinVec wx := fun j =>
          padVec (Classical.choose ((hspec₀ _).mp (hs j)))
        let yAllPad : BinVec ((m'.mul wB).eval x.length) := padVec (flattenVec ys)
        let witBig : BinVec (witTotB.eval (pairWord x (vecToWord rAll)).length) :=
          padVec (concatVec s yAllPad)
        refine ⟨witBig, ?_⟩
        rw [hxP_eq]
        simp only [List.all_eq_true, List.mem_finRange, true_implies]
        intro j
        have hwit_bound := hwit_le rAll
        have hs_slice : sliceWord (vecToWord witBig) 0 mx = vecToWord s := by
          have h1 : sliceWord (vecToWord witBig) 0 mx =
              sliceWord (vecToWord (concatVec s yAllPad)) 0 mx := by
            apply List.ext_getElem
            · simp [sliceWord]
            · intro i h1 h2
              have hi : i < mx := by simpa [sliceWord] using h2
              have hlt1 : i < mx + (m'.mul wB).eval x.length := by omega
              have hlt2 : i < witTotB.eval (pairWord x (vecToWord rAll)).length :=
                Nat.lt_of_lt_of_le hlt1 hwit_bound
              dsimp only [vecToWord] at hlt2
              simp [sliceWord, vecToWord, witBig, padVec, List.getD_eq_getElem?_getD, hlt1, hlt2]
          rw [h1, sliceWord_splitLeft, splitLeft_concatVec]
        have hyAll_slice : sliceWord (vecToWord witBig) mx ((m'.mul wB).eval x.length) =
            vecToWord yAllPad := by
          apply List.ext_getElem
          · simp [sliceWord, vecToWord]
          · intro i h1 h2
            have hi : i < (m'.mul wB).eval x.length := by simpa [vecToWord] using h2
            have hlt1 : mx + i < mx + (m'.mul wB).eval x.length := by omega
            have hlt2 : mx + i < witTotB.eval (pairWord x (vecToWord rAll)).length :=
              Nat.lt_of_lt_of_le hlt1 hwit_bound
            dsimp only [vecToWord] at hlt2
            simp [sliceWord, vecToWord, witBig, padVec, concatVec, List.getD_eq_getElem?_getD,
              hlt2]
        have hyj_block : sliceWord (vecToWord yAllPad) (j.1 * wx) wx = vecToWord (ys j) := by
          have hsub : sliceWord (vecToWord yAllPad) (j.1 * wx) wx =
              sliceWord (vecToWord (flattenVec ys)) (j.1 * wx) wx := by
            apply List.ext_getElem
            · simp [sliceWord]
            · intro i h1 h2
              have hi : i < wx := by simpa [sliceWord] using h2
              have hlt : j.1 * wx + i < mx * wx := by
                have hj : j.1 + 1 ≤ mx := j.2
                have hm : (j.1 + 1) * wx ≤ mx * wx := Nat.mul_le_mul_right wx hj
                have hadd : j.1 * wx + wx = (j.1 + 1) * wx := by ring
                omega
              have hlt2 : j.1 * wx + i < (m'.mul wB).eval x.length :=
                Nat.lt_of_lt_of_le hlt hkw_le
              simp [sliceWord, vecToWord, yAllPad, padVec, List.getD_eq_getElem?_getD, hlt, hlt2]
          rw [hsub, sliceWord_flattenVec]
        have hxrs : xrsP.eval (pairWord (pairWord (pairWord x (vecToWord rAll)) (vecToWord witBig)) (unary j.1)) =
            pairWord x (vecToWord (vecXor (unflattenVec rPrefix j) s)) := by
          simp only [xrsP, xP, rjP, sP, rAllP, witP, zP, jP, WordProg.eval, fstWord_pairWord,
            sndWord_pairWord, unary_length, mx, hrj_eq j, hs_slice, xorWordList_vecToWord]
        have hyj_ev : yjP.eval (pairWord (pairWord (pairWord x (vecToWord rAll)) (vecToWord witBig)) (unary j.1)) =
            vecToWord (Classical.choose ((hspec₀ _).mp (hs j))) := by
          have h1 : yAllP.eval (pairWord (pairWord (pairWord x (vecToWord rAll)) (vecToWord witBig)) (unary j.1)) =
              vecToWord yAllPad := by
            simp only [yAllP, witP, xP, zP, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
              mx, hyAll_slice]
          simp only [yjP, WordProg.eval, h1, hxrs, xP, zP, jP, fstWord_pairWord, sndWord_pairWord,
            unary_length, wx, hyj_block]
          dsimp only [ys]
          exact sliceWord_zero_padVec (hw_ge (vecXor (unflattenVec rPrefix j) s)) _
        have hstep : stepProg.eval
            (pairWord (pairWord (pairWord x (vecToWord rAll)) (vecToWord witBig)) (unary j.1)) =
            pairWord (pairWord x (vecToWord (vecXor (unflattenVec rPrefix j) s)))
              (vecToWord (Classical.choose ((hspec₀ _).mp (hs j)))) := by
          simp only [stepProg, WordProg.eval, hxrs, hyj_ev]
        rw [hstep]
        exact Classical.choose_spec ((hspec₀ _).mp (hs j))
    constructor
    · -- YES case: exact completeness `= 1` via `zf87_exists_covering_shifts`!
      intro hLx
      rw [probTrue_eq_one_iff]
      intro rAll
      rw [hS_iff rAll]
      let G : BinVec mx → Prop := fun r => R₂ (pairWord x (vecToWord r)) = true
      have hyes := (hspec₂ x).1 hLx
      have hfail_prob : probTrue mx (fun r => ¬ G r) ≤ (1 : ℚ) / (2 ^ qx : ℚ) := by
        rw [probTrue_not]; linarith
      have hfail_cnt : 2 ^ qx * countTrue mx (fun r => ¬ G r) ≤ 2 ^ mx := by
        have := (probTrue_le_rat_iff (m := mx) (a := 1) (b := 2 ^ qx) (by positivity)
          (fun r => ¬ G r)).mp (by simpa using hfail_prob)
        simpa using this
      have hstrict : mx * countTrue mx (fun r => ¬ G r) < 2 ^ mx := by
        rcases Nat.eq_zero_or_pos (countTrue mx (fun r => ¬ G r)) with hz | hpos
        · rw [hz, Nat.mul_zero]; positivity
        · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hmx_lt_pow hpos) hfail_cnt
      exact zf87_exists_covering_shifts mx mx G hstrict
        (unflattenVec (fun i : Fin (mx * mx) => rAll ⟨i.1, Nat.lt_of_lt_of_le i.2 hmx_sq_le⟩))
    · -- NO case: soundness `≤ 2^{mx} * (2^{-qx})^{mx} ≤ 1/2` via `zf87_shift_cover_soundness`!
      intro hLx
      rw [probTrue_congr hS_iff]
      let B : BinVec mx → Prop := fun r => R₂ (pairWord x (vecToWord r)) = true
      rw [probTrue_prefix_drop hmx_sq_le
        (fun r0 => ∃ s : BinVec mx, ∀ j : Fin mx, B (vecXor (unflattenVec r0 j) s))]
      have hsnd := zf87_shift_cover_soundness mx mx B
      have hno := (hspec₂ x).2 hLx
      have hpow : (probTrue mx B) ^ mx ≤ ((1 : ℚ) / (2 ^ qx : ℚ)) ^ mx :=
        pow_le_pow_left₀ (probTrue_nonneg mx B) hno mx
      have hstep : (2 ^ mx : ℚ) * (probTrue mx B) ^ mx ≤
          (2 ^ mx : ℚ) * ((1 : ℚ) / (2 ^ qx : ℚ)) ^ mx :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      have hmul_exp : mx + 1 ≤ qx * mx := by
        have : 2 * mx ≤ qx * mx := Nat.mul_le_mul_right mx (by omega)
        omega
      have hexp_le : (2 ^ mx : ℚ) * ((1 : ℚ) / (2 ^ qx : ℚ)) ^ mx ≤ (1 : ℚ) / 2 := by
        rw [one_div, inv_pow, ← pow_mul]
        have hpos : (0 : ℚ) < (2 ^ (qx * mx) : ℚ) := by positivity
        rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by positivity)]
        have hpow_nat : 2 * 2 ^ mx ≤ 2 ^ (qx * mx) := by
          calc 2 * 2 ^ mx = 2 ^ (mx + 1) := by rw [pow_succ, Nat.mul_comm]
            _ ≤ 2 ^ (qx * mx) := Nat.pow_le_pow_right (by decide) hmul_exp
        have hpowQ : (2 : ℚ) * (2 ^ mx : ℚ) ≤ (2 ^ (qx * mx) : ℚ) := by exact_mod_cast hpow_nat
        linarith
      exact (hsnd.trans hstep).trans hexp_le
  · intro hL
    exact zf87_corp_subset_bp (polyClosed_existsOp h𝒞) hL

/-- **Flagship Corollary (`zf87_am_eq_am1`):** `AM = BP · NP = coRP · NP = AM_1`. -/
theorem zf87_am_eq_am1 : ClassAM = ClassAM1 :=
  zf87_bp_exists_eq_corp_exists polyClosed_classP

/-! ## Section 3: Flagship Theorem 3 (`BPP ⊆ Σ_2^P ∩ Π_2^P` & `PH` Absorption) -/

/-- Exact operator containment `∃⁺ · ∃ · 𝒞 ⊆ ∀ · ∃ · 𝒞` (combining `AM = AM_1` with `∀ᴿ ⊆ ∀`). -/
theorem zf87_bp_exists_subset_forall_exists {𝒞 : LangClass} (h𝒞 : PolyClosed 𝒞) {L : Lang}
    (hL : ProbOp (ExistsOp 𝒞) L) : ForallOp (ExistsOp 𝒞) L := by
  rw [zf87_bp_exists_eq_corp_exists h𝒞] at hL
  exact zf87_corp_subset_forall hL

/-- Exact characterization of `Π_{k+1}^P = ∀ · Σ_k^P`. -/
theorem classPiP_succ_eq_forall_sigmaP (k : ℕ) :
    ClassPiP (k + 1) = ForallOp (ClassSigmaP k) := by
  change ComplClass (ExistsOp (ComplClass (ClassSigmaP k))) = ForallOp (ClassSigmaP k)
  rw [complClass_existsOp, complClass_involutive]

/-- Exact characterization of `Σ_{k+1}^P = ∃ · Π_k^P`. -/
theorem classSigmaP_succ_eq_exists_piP (k : ℕ) :
    ClassSigmaP (k + 1) = ExistsOp (ClassPiP k) := rfl

/-- Exact identification `ClassSigmaP 1 = ClassNP` and `ClassPiP 1 = ClassCoNP`. -/
theorem classSigmaP_one_eq_np : ClassSigmaP 1 = ClassNP := by
  funext L
  apply propext
  have hcompP : ComplClass ClassP = ClassP := by
    funext K
    apply propext
    exact ⟨fun h => by simpa [ComplClass] using classP_compl h, fun h => classP_compl h⟩
  change ExistsOp (ComplClass ClassP) L ↔ ExistsOp ClassP L
  rw [hcompP]

/-- Exact identification `ClassPiP 1 = ClassCoNP`. -/
theorem classPiP_one_eq_conp : ClassPiP 1 = ClassCoNP := by
  unfold ClassPiP
  rw [classSigmaP_one_eq_np, ClassNP, complClass_existsOp]
  have hcompP : ComplClass ClassP = ClassP := by
    funext K
    apply propext
    exact ⟨fun h => by simpa [ComplClass] using classP_compl h, fun h => classP_compl h⟩
  rw [hcompP]
  rfl

/-- **`∃⁺ · Σ_k^P ⊆ Π_{k+1}^P` for every `k ≥ 1`:**
Writing `Σ_k^P = ∃ · Π_{k-1}^P`, Zachos–Fürer perfect completeness gives
`∃⁺ · Σ_k^P = ∀ᴿ · Σ_k^P ⊆ ∀ · Σ_k^P = Π_{k+1}^P`. -/
theorem zf87_bp_sigmaP_subset_piP_succ {k : ℕ} (hk : 1 ≤ k) {L : Lang}
    (hL : ProbOp (ClassSigmaP k) L) : ClassPiP (k + 1) L := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [classPiP_succ_eq_forall_sigmaP]
  exact zf87_bp_exists_subset_forall_exists (polyClosed_classPiP j) hL

/-- **`AM ⊆ Π_2^P`:** Immediate `k = 1` specialization of `zf87_bp_sigmaP_subset_piP_succ`. -/
theorem zf87_am_subset_piP2 {L : Lang} (hL : ClassAM L) : ClassPiP 2 L := by
  have h1 : ProbOp (ClassSigmaP 1) L := by rwa [classSigmaP_one_eq_np]
  exact zf87_bp_sigmaP_subset_piP_succ (by decide) h1

/-- **`BPP ⊆ Σ_2^P ∩ Π_2^P` (Sipser–Gács–Lautemann via Zachos–Fürer operator calculus):**
`BPP = ∃⁺ · P ⊆ ∃⁺ · NP = AM ⊆ Π_2^P`, and by self-duality `ComplClass BPP = BPP`, also
`BPP ⊆ Σ_2^P`. -/
theorem zf87_bpp_subset_sigma2_inter_pi2 {L : Lang} (hL : ClassBPP L) :
    ClassSigmaP 2 L ∧ ClassPiP 2 L := by
  have hBPP_pi2 : ∀ K, ClassBPP K → ClassPiP 2 K := fun K hK =>
    zf87_am_subset_piP2 (probOp_mono (fun _ => class_subset_existsOp polyClosed_classP) hK)
  have hpi : ClassPiP 2 L := hBPP_pi2 L hL
  have hcomplBPP : ClassBPP (fun x => !L x) := by
    have hmem : ComplClass ClassBPP (fun x => !L x) := by simpa [ComplClass] using hL
    have hcompP : ComplClass ClassP = ClassP := by
      funext K; apply propext
      exact ⟨fun h => by simpa [ComplClass] using classP_compl h, fun h => classP_compl h⟩
    unfold ClassBPP at hmem ⊢
    rw [complClass_probOp, hcompP] at hmem
    exact hmem
  have hsig : ClassSigmaP 2 L := by
    have hpiC : ClassPiP 2 (fun x => !L x) := hBPP_pi2 _ hcomplBPP
    simpa [ClassPiP, ComplClass] using hpiC
  exact ⟨hsig, hpi⟩

/-- Monotonicity of Polynomial Hierarchy levels: `Σ_k^P ⊆ Σ_{k+1}^P` and `Π_k^P ⊆ Σ_{k+1}^P`. -/
theorem classPiP_subset_classSigmaP_succ (k : ℕ) {L : Lang} (hL : ClassPiP k L) :
    ClassSigmaP (k + 1) L :=
  class_subset_existsOp (polyClosed_classPiP k) hL

/-- `Σ_k^P ⊆ Π_{k+1}^P`. -/
theorem classSigmaP_subset_classPiP_succ (k : ℕ) {L : Lang} (hL : ClassSigmaP k L) :
    ClassPiP (k + 1) L := by
  rw [classPiP_succ_eq_forall_sigmaP]
  exact class_subset_forallOp (polyClosed_classSigmaP k) hL

/-- `ClassP ⊆ ClassSigmaP 2`. -/
theorem classP_subset_classSigmaP2 {L : Lang} (hL : ClassP L) : ClassSigmaP 2 L :=
  (zf87_bpp_subset_sigma2_inter_pi2 (class_subset_probOp polyClosed_classP hL)).1

/-- `ClassSigmaP 1 ⊆ ClassSigmaP 2`. -/
theorem classSigmaP1_subset_classSigmaP2 {L : Lang} (hL : ClassSigmaP 1 L) : ClassSigmaP 2 L := by
  rw [classSigmaP_one_eq_np] at hL
  refine existsOp_mono (fun K hK => ?_) hL
  change ClassPiP 1 K
  rw [classPiP_one_eq_conp]
  exact class_subset_forallOp polyClosed_classP hK

/-- **`coNP ⊆ AM ⇒ Π_2^P = Σ_2^P = PH` (Boppana–Håstad–Zachos / Zachos–Fürer 1987):**
If `coNP ⊆ AM`, then `Σ_2^P = ∃ · coNP ⊆ ∃ · AM = ∃ · ∃⁺ · NP ⊆ ∃⁺ · NP = AM ⊆ Π_2^P`, forcing
`Σ_2^P = Π_2^P` and collapsing every level of `PH` down to `Σ_2^P`. -/
theorem zf87_conp_in_am_implies_ph_collapse
    (hCoAM : ∀ L : Lang, ClassCoNP L → ClassAM L) :
    (∀ L : Lang, ClassPiP 2 L ↔ ClassSigmaP 2 L) ∧
    (∀ L : Lang, ClassPH L ↔ ClassSigmaP 2 L) := by
  -- Step 1: `Σ_2^P ⊆ Π_2^P`.
  have hsig_sub_pi : ∀ L : Lang, ClassSigmaP 2 L → ClassPiP 2 L := by
    intro L hL
    have h1 : ExistsOp ClassCoNP L := by
      change ExistsOp (ClassPiP 1) L at hL
      rwa [classPiP_one_eq_conp] at hL
    have h2 : ExistsOp ClassAM L := existsOp_mono hCoAM h1
    have h3 : ClassAM L := zf87_exists_bp_exists_subset_bp_exists polyClosed_classP h2
    exact zf87_am_subset_piP2 h3
  -- Step 2: `Π_2^P = Σ_2^P` by complementation.
  have hpi_iff_sig : ∀ L : Lang, ClassPiP 2 L ↔ ClassSigmaP 2 L := by
    intro L
    constructor
    · intro hpi
      have hsigC : ClassSigmaP 2 (fun x => !L x) := hpi
      have hpiC : ClassPiP 2 (fun x => !L x) := hsig_sub_pi _ hsigC
      simpa [ClassPiP, ComplClass] using hpiC
    · exact hsig_sub_pi L
  -- Step 3: By induction on `k`, `Σ_k^P ⊆ Σ_2^P` for every `k : ℕ`.
  have hcollapse : ∀ (k : ℕ) (L : Lang), ClassSigmaP k L → ClassSigmaP 2 L := by
    intro k
    induction k with
    | zero => intro L hL; exact classP_subset_classSigmaP2 hL
    | succ k ih =>
      cases k with
      | zero => intro L hL; exact classSigmaP1_subset_classSigmaP2 hL
      | succ j =>
        intro L hL
        -- `L ∈ Σ_{j+2}^P = ∃ · Π_{j+1}^P`.
        have hpi_sub : ∀ K, ClassPiP (j + 1) K → ClassSigmaP 2 K := by
          intro K hK
          have hsigC : ClassSigmaP (j + 1) (fun x => !K x) := hK
          have hsig2C : ClassSigmaP 2 (fun x => !K x) := ih _ hsigC
          exact (hpi_iff_sig K).mp hsig2C
        have h1 : ExistsOp (ClassSigmaP 2) L := existsOp_mono hpi_sub hL
        change ExistsOp (ExistsOp (ClassPiP 1)) L at h1
        rw [zf87_exists_idempotent (polyClosed_classPiP 1)] at h1
        exact h1
  refine ⟨hpi_iff_sig, fun L => ⟨?_, fun hL => ⟨2, hL⟩⟩⟩
  rintro ⟨k, hk⟩
  exact hcollapse k L hk

/-- **Flagship Theorem 3 (`zf87_bp_ph_collapse_absorption`):**
Unified statement of Zachos–Fürer (1987)'s Polynomial Hierarchy quantifier absorption and collapse
theorems. -/
theorem zf87_bp_ph_collapse_absorption :
    -- (1) `∃⁺ · Σ_k^P ⊆ Π_{k+1}^P` for every `k ≥ 1`:
    (∀ (k : ℕ), 1 ≤ k → ∀ L : Lang, ProbOp (ClassSigmaP k) L → ClassPiP (k + 1) L) ∧
    -- (2) `BPP ⊆ Σ_2^P ∩ Π_2^P`:
    (∀ L : Lang, ClassBPP L → ClassSigmaP 2 L ∧ ClassPiP 2 L) ∧
    -- (3) `AM ⊆ Π_2^P`:
    (∀ L : Lang, ClassAM L → ClassPiP 2 L) ∧
    -- (4) `coNP ⊆ AM ⇒ Π_2^P = Σ_2^P = PH`:
    ((∀ L : Lang, ClassCoNP L → ClassAM L) →
      (∀ L : Lang, ClassPiP 2 L ↔ ClassSigmaP 2 L) ∧
      (∀ L : Lang, ClassPH L ↔ ClassSigmaP 2 L)) :=
  ⟨fun _ hk _ hL => zf87_bp_sigmaP_subset_piP_succ hk hL,
   fun _ hL => zf87_bpp_subset_sigma2_inter_pi2 hL,
   fun _ hL => zf87_am_subset_piP2 hL,
   zf87_conp_in_am_implies_ph_collapse⟩

end PNP.ZF87
