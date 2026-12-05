/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FW65LyndonFactorizationCore
import Mathlib.Data.Char

/-!
# Thue–Morse Overlap-Free Words, Ternary Square-Free Words, and Kernel-Checked Witnesses

This module establishes the classical avoidability hierarchy in combinatorics on words (Thue 1906,
1912; Morse 1921) alongside kernel-checked concrete witnesses for Fine–Wilf sharpness, Duval's
Lyndon factorization, and Thue–Morse avoidability:

1. **Repetition Predicates (`HasSquare`, `HasCube`, `HasOverlap`):**
   - `HasSquare w`: `w` contains a nonempty contiguous square `u ++ u`.
   - `HasCube w`: `w` contains a nonempty contiguous cube `u ++ u ++ u`.
   - `HasOverlap w`: `w` contains an overlap `a :: u ++ a :: u ++ [a]`.
   - Proves `not_hasOverlap_implies_not_hasCube`: every overlap-free word is cube-free.
2. **Thue–Morse Morphism & Parity Sequence (`tmMorph`, `tmWord`, `tmSeq`):**
   - Defines `tmMorph : Bool → List Bool` (`false ↦ [false, true]`, `true ↦ [true, false]`),
     the iterated finite prefixes `tmWord n` of length `2 ^ n`, and the infinite sequence
     `tmSeq : ℕ → Bool` computing the binary popcount parity (`tmSeq (2*k) = tmSeq k`,
     `tmSeq (2*k + 1) = !tmSeq k`), proving exact prefix agreement
     `tmWord_getElem_eq_tmSeq`.
3. **Flagship Theorem 3 — Overlap-Freeness of Thue–Morse & Ternary Square-Freeness:**
   - Proves `fw65_thue_morse_overlap_free`: for EVERY `n : ℕ`, `tmWord n` is overlap-free
     (hence cube-free), and `tmSeq` has no finite overlap at any starting index `i` and period
     `p > 0` (`fw65_tmSeq_overlap_free`).
   - Proves `fw65_ternary_square_free`: via the consecutive-`1` gap coding of Thue–Morse
     (the morphism `thueTernary n : List (Fin 3)` of length `2 ^ n`, equivalently decoding runs
     between equal adjacent symbols of `tmSeq`), arbitrarily long **square-free** words exist
     over the 3-letter alphabet `Fin 3`.
   - Proves `fw65_binary_len4_has_square`: EVERY binary word `w : List Bool` of length `≥ 4`
     contains a nonempty square, establishing the exact alphabet-size avoidability threshold
     `2 < 3` for squares!
4. **Flagship Theorem 4 — Kernel-Checked Concrete Witnesses (`fw65_sharpness_and_concrete_witnesses`):**
   - `fineWilfExtremal 5 8` of length `11 = 5 + 8 - 1 - 1` (equal to the Fibonacci central word
     `[false, true, false, false, true, false, true, false, false, true, false]`, i.e.,
     `"abaababaaba"`), with periods `5` and `8`, failing period `1`.
   - `duvalFactor "babaab".toList = ["b".toList, "ab".toList, "aab".toList]`.
   - `tmWord 4` (16 bits) verified overlap-free and cube-free by `decide`.
   - Exhaustive check that all `16` binary words of length `4` contain a square.
-/

namespace PNP.FW65ThueMorseAndAvoidabilityTheorem

open PNP.FW65WordPeriodicityCore
open PNP.FW65LyndonFactorizationCore

/-! ## Section 1: Repetition Predicates (`HasSquare`, `HasCube`, `HasOverlap`) -/

/-- A word `w` contains a square iff some nonempty word `u` satisfies `u ++ u <:+: w`. -/
def HasSquare {α : Type*} (w : List α) : Prop :=
  ∃ u : List α, u ≠ [] ∧ (u ++ u) <:+: w

/-- A word `w` contains a cube iff some nonempty word `u` satisfies `u ++ u ++ u <:+: w`. -/
def HasCube {α : Type*} (w : List α) : Prop :=
  ∃ u : List α, u ≠ [] ∧ (u ++ u ++ u) <:+: w

/-- A word `w` contains an overlap iff some symbol `a` and word `u` satisfy
`a :: u ++ a :: u ++ [a] <:+: w`. -/
def HasOverlap {α : Type*} (w : List α) : Prop :=
  ∃ (a : α) (u : List α), (a :: u ++ a :: u ++ [a]) <:+: w

/-- Index characterization of `HasOverlap w`: there exist `i` and `p > 0` with `i + 2 * p < w.length`
such that `w[i + k]? = w[i + p + k]?` for all `k ≤ p`. -/
theorem hasOverlap_iff_indices {α : Type*} (w : List α) :
    HasOverlap w ↔
      ∃ i p : ℕ, 0 < p ∧ i + 2 * p < w.length ∧
        ∀ k ≤ p, w[i + k]? = w[i + p + k]? := by
  constructor
  · rintro ⟨a, u, s, t, hst⟩
    set p := u.length + 1
    refine ⟨s.length, p, by omega, ?_, fun k hk => ?_⟩
    · have hl := congrArg List.length hst
      simp only [List.length_append, List.length_cons] at hl
      omega
    · have hget : ∀ j < 2 * p + 1,
          w[s.length + j]? = (a :: u ++ a :: u ++ [a])[j]? := by
        intro j hj
        rw [← hst, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        have hjlt : j < (a :: u ++ a :: u ++ [a]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [List.getElem?_append_left hjlt]
      rw [hget k (by omega), show s.length + p + k = s.length + (p + k) from Nat.add_assoc _ _ _,
        hget (p + k) (by omega)]
      have hlen1 : (a :: u).length = p := by simp [p]
      by_cases hklt : k < p
      · have hL : (a :: u ++ a :: u ++ [a])[k]? = (a :: u)[k]? := by
          rw [List.append_assoc, List.getElem?_append_left (by rw [hlen1]; exact hklt)]
        have hR : (a :: u ++ a :: u ++ [a])[p + k]? = (a :: u)[k]? := by
          rw [List.append_assoc, List.getElem?_append_right (by rw [hlen1]; omega),
            hlen1, Nat.add_sub_cancel_left,
            List.getElem?_append_left (by rw [hlen1]; exact hklt)]
        rw [hL, hR]
      · have hkeq : k = p := by omega
        subst hkeq
        have hL : (a :: u ++ a :: u ++ [a])[p]? = some a := by
          rw [List.append_assoc, List.getElem?_append_right (by rw [hlen1]),
            hlen1, Nat.sub_self, List.getElem?_append_left (by rw [hlen1]; omega),
            List.getElem?_cons_zero]
        have hR : (a :: u ++ a :: u ++ [a])[p + p]? = some a := by
          rw [List.getElem?_append_right (by simp only [List.length_append, hlen1]; omega)]
          have hsub : p + p - (a :: u ++ a :: u).length = 0 := by
            simp only [List.length_append, hlen1]; omega
          rw [hsub, List.getElem?_cons_zero]
        rw [hL, hR]
  · rintro ⟨i, p, hp, hlen, hmatch⟩
    set a := w[i]'(by omega)
    set u := (w.drop (i + 1)).take (p - 1)
    refine ⟨a, u, w.take i, w.drop (i + 2 * p + 1), ?_⟩
    apply List.ext_getElem?
    intro j
    have hulen : u.length = p - 1 := by rw [List.length_take, List.length_drop]; omega
    have hprelen : (w.take i).length = i := by rw [List.length_take]; omega
    have hpatlen : (a :: u ++ a :: u ++ [a]).length = 2 * p + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hulen]; omega
    by_cases h1 : j < i
    · rw [List.append_assoc, List.getElem?_append_left (by rw [hprelen]; exact h1),
        List.getElem?_take]
      simp only [h1, ↓reduceIte]
    · by_cases h2 : j < i + 2 * p + 1
      · rw [List.append_assoc, List.getElem?_append_right (by rw [hprelen]; omega), hprelen,
          List.getElem?_append_left (by rw [hpatlen]; omega)]
        set r := j - i
        have hrlt : r < 2 * p + 1 := by omega
        have hjeq : j = i + r := by omega
        rw [hjeq]
        have ha_eq : some a = w[i]? := (List.getElem?_eq_getElem (by omega)).symm
        have hau : ∀ t < p, (a :: u)[t]? = w[i + t]? := by
          intro t ht
          cases t with
          | zero => simp [ha_eq]
          | succ t' =>
              rw [List.getElem?_cons_succ, show u = (w.drop (i + 1)).take (p - 1) from rfl,
                List.getElem?_take]
              simp only [show t' < p - 1 by omega, ↓reduceIte]
              rw [List.getElem?_drop]
              congr 1; omega
        have haulen : (a :: u).length = p := by simp [hulen]; omega
        by_cases hr1 : r < p
        · rw [List.append_assoc, List.getElem?_append_left (by rw [haulen]; exact hr1), hau r hr1]
        · by_cases hr2 : r < 2 * p
          · rw [List.append_assoc, List.getElem?_append_right (by rw [haulen]; omega), haulen,
              List.getElem?_append_left (by rw [haulen]; omega), hau (r - p) (by omega)]
            have hm := hmatch (r - p) (by omega)
            have hidx : i + p + (r - p) = i + r := by omega
            rw [hidx] at hm
            exact hm
          · have hreq : r = 2 * p := by omega
            rw [hreq, List.getElem?_append_right (by simp only [List.length_append, haulen]; omega)]
            have hsub : 2 * p - (a :: u ++ a :: u).length = 0 := by
              simp only [List.length_append, haulen]; omega
            rw [hsub, List.getElem?_cons_zero, ha_eq]
            have hm1 := hmatch 0 (Nat.zero_le p)
            have hm2 := hmatch p (Nat.le_refl p)
            simp only [Nat.add_zero] at hm1
            have harith : i + p + p = i + 2 * p := by omega
            rw [harith] at hm2
            exact hm1.trans hm2
      · rw [List.append_assoc, List.getElem?_append_right (by rw [hprelen]; omega), hprelen,
          List.getElem?_append_right (by rw [hpatlen]; omega), hpatlen, List.getElem?_drop]
        congr 1; omega

/-- Index characterization of `HasSquare w`: there exist `i` and `p > 0` with `i + 2 * p ≤ w.length`
such that `w[i + k]? = w[i + p + k]?` for all `k < p`. -/
theorem hasSquare_iff_indices {α : Type*} (w : List α) :
    HasSquare w ↔
      ∃ i p : ℕ, 0 < p ∧ i + 2 * p ≤ w.length ∧
        ∀ k < p, w[i + k]? = w[i + p + k]? := by
  constructor
  · rintro ⟨u, hune, s, t, hst⟩
    refine ⟨s.length, u.length, List.length_pos_iff.mpr hune, ?_, fun k hk => ?_⟩
    · have hl := congrArg List.length hst
      simp only [List.length_append] at hl
      omega
    · have hget : ∀ j < 2 * u.length, w[s.length + j]? = (u ++ u)[j]? := by
        intro j hj
        rw [← hst, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left (by simp; omega)]
      rw [hget k (by omega),
        show s.length + u.length + k = s.length + (u.length + k) from Nat.add_assoc _ _ _,
        hget (u.length + k) (by omega),
        List.getElem?_append_left hk, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left]
  · rintro ⟨i, p, hp, hlen, hmatch⟩
    set u := (w.drop i).take p
    have hulen : u.length = p := by rw [List.length_take, List.length_drop]; omega
    refine ⟨u, fun h0 => by have := congrArg List.length h0; rw [hulen, List.length_nil] at this; omega,
      w.take i, w.drop (i + 2 * p), ?_⟩
    apply List.ext_getElem?
    intro j
    have hprelen : (w.take i).length = i := by rw [List.length_take]; omega
    have huulen : (u ++ u).length = 2 * p := by rw [List.length_append, hulen]; omega
    by_cases h1 : j < i
    · rw [List.append_assoc, List.getElem?_append_left (by rw [hprelen]; exact h1),
        List.getElem?_take]
      simp only [h1, ↓reduceIte]
    · by_cases h2 : j < i + 2 * p
      · rw [List.append_assoc, List.getElem?_append_right (by rw [hprelen]; omega), hprelen,
          List.getElem?_append_left (by rw [huulen]; omega)]
        set r := j - i
        have hjeq : j = i + r := by omega
        rw [hjeq]
        by_cases hr : r < p
        · rw [List.getElem?_append_left (by rw [hulen]; exact hr),
            show u = (w.drop i).take p from rfl, List.getElem?_take]
          simp only [hr, ↓reduceIte]
          rw [List.getElem?_drop]
        · rw [List.getElem?_append_right (by rw [hulen]; omega), hulen,
            show u = (w.drop i).take p from rfl, List.getElem?_take]
          simp only [show r - p < p by omega, ↓reduceIte]
          rw [List.getElem?_drop]
          have hm := hmatch (r - p) (by omega)
          have hidx : i + p + (r - p) = i + r := by omega
          rw [hidx] at hm
          exact hm
      · rw [List.append_assoc, List.getElem?_append_right (by rw [hprelen]; omega), hprelen,
          List.getElem?_append_right (by rw [huulen]; omega), huulen, List.getElem?_drop]
        congr 1; omega

/-- Every cube `u ++ u ++ u` (`u ≠ []`) contains an overlap. -/
theorem hasCube_implies_hasOverlap {α : Type*} {w : List α} (hc : HasCube w) : HasOverlap w := by
  rcases hc with ⟨u, hune, s, t, hst⟩
  cases u with
  | nil => exact absurd rfl hune
  | cons a u' =>
      refine ⟨a, u', s, u' ++ t, ?_⟩
      rw [← hst]
      simp [List.append_assoc]

/-- Contrapositive: every overlap-free word is cube-free. -/
theorem not_hasOverlap_implies_not_hasCube {α : Type*} {w : List α} (h : ¬ HasOverlap w) :
    ¬ HasCube w :=
  fun hc => h (hasCube_implies_hasOverlap hc)

/-- Overlap-freeness is inherited by every contiguous factor. -/
theorem not_hasOverlap_of_infix {α : Type*} {u w : List α} (hin : u <:+: w)
    (hw : ¬ HasOverlap w) : ¬ HasOverlap u := by
  rintro ⟨a, v, hv⟩
  exact hw ⟨a, v, hv.trans hin⟩

/-- Square-freeness is inherited by every contiguous factor. -/
theorem not_hasSquare_of_infix {α : Type*} {u w : List α} (hin : u <:+: w)
    (hw : ¬ HasSquare w) : ¬ HasSquare u := by
  rintro ⟨v, hvne, hv⟩
  exact hw ⟨v, hvne, hv.trans hin⟩

/-- Decidable instance for `HasOverlap w` via bounded index quantification. -/
instance instDecidableHasOverlap {α : Type*} [DecidableEq α] (w : List α) :
    Decidable (HasOverlap w) := by
  refine decidable_of_iff
    (∃ i : Fin w.length, ∃ p : Fin (w.length + 1),
      0 < p.val ∧ i.val + 2 * p.val < w.length ∧
        ∀ k : Fin (p.val + 1), w[i.val + k.val]? = w[i.val + p.val + k.val]?) ?_
  rw [hasOverlap_iff_indices]
  constructor
  · rintro ⟨i, p, hp, hlen, hmatch⟩
    exact ⟨i.val, p.val, hp, hlen, fun k hk => hmatch ⟨k, by omega⟩⟩
  · rintro ⟨i, p, hp, hlen, hmatch⟩
    exact ⟨⟨i, by omega⟩, ⟨p, by omega⟩, hp, hlen, fun k => hmatch k.val (Nat.le_of_lt_succ k.isLt)⟩

/-- Decidable instance for `HasSquare w` via bounded index quantification. -/
instance instDecidableHasSquare {α : Type*} [DecidableEq α] (w : List α) :
    Decidable (HasSquare w) := by
  refine decidable_of_iff
    (∃ i : Fin (w.length + 1), ∃ p : Fin (w.length + 1),
      0 < p.val ∧ i.val + 2 * p.val ≤ w.length ∧
        ∀ k : Fin p.val, w[i.val + k.val]? = w[i.val + p.val + k.val]?) ?_
  rw [hasSquare_iff_indices]
  constructor
  · rintro ⟨i, p, hp, hlen, hmatch⟩
    exact ⟨i.val, p.val, hp, hlen, fun k hk => hmatch ⟨k, hk⟩⟩
  · rintro ⟨i, p, hp, hlen, hmatch⟩
    exact ⟨⟨i, by omega⟩, ⟨p, by omega⟩, hp, hlen, fun k => hmatch k.val k.isLt⟩

/-! ## Section 2: Thue–Morse Morphism, Finite Prefixes, and Infinite Sequence -/

/-- The Thue–Morse morphism `μ : Bool → List Bool`: `false ↦ [false, true]`,
`true ↦ [true, false]`. -/
def tmMorph (b : Bool) : List Bool :=
  [b, !b]

/-- Applies the Thue–Morse morphism homomorphically to a binary word. -/
def tmMap (w : List Bool) : List Bool :=
  w.flatMap tmMorph

/-- Length doubles under `tmMap`: `(tmMap w).length = 2 * w.length`. -/
@[simp] theorem tmMap_length (w : List Bool) : (tmMap w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons a as ih =>
      simp only [tmMap, List.flatMap_cons, tmMorph, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega

/-- The `n`-th Thue–Morse word `tmWord n = μ^n(false)`, of length `2 ^ n`. -/
def tmWord : ℕ → List Bool
  | 0 => [false]
  | n + 1 => tmMap (tmWord n)

/-- Exact length of `tmWord n`: `(tmWord n).length = 2 ^ n`. -/
@[simp] theorem tmWord_length : ∀ n : ℕ, (tmWord n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      rw [tmWord, tmMap_length, tmWord_length n, Nat.pow_succ, Nat.mul_comm]

/-- Infinite Thue–Morse sequence `tmSeq : ℕ → Bool`, equal to the parity of the binary popcount
(number of `1`-bits in the binary expansion of `n`). -/
def tmSeq : ℕ → Bool
  | 0 => false
  | n + 1 =>
      let m := n + 1
      if m % 2 = 0 then tmSeq (m / 2) else !tmSeq (m / 2)
termination_by n => n
decreasing_by
  all_goals omega

/-- Even-index recurrence of `tmSeq`: `tmSeq (2 * k) = tmSeq k`. -/
theorem tmSeq_two_mul (k : ℕ) : tmSeq (2 * k) = tmSeq k := by
  cases k with
  | zero => rfl
  | succ k' =>
      have hne : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
      rw [hne, tmSeq]
      have hmod : (2 * k' + 1 + 1) % 2 = 0 := by omega
      have hdiv : (2 * k' + 1 + 1) / 2 = k' + 1 := by omega
      simp [hmod, hdiv]

/-- Odd-index recurrence of `tmSeq`: `tmSeq (2 * k + 1) = !tmSeq k`. -/
theorem tmSeq_two_mul_add_one (k : ℕ) : tmSeq (2 * k + 1) = !tmSeq k := by
  rw [tmSeq]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hdiv]

/-- Direct indexing of `tmMap w` at even and odd positions. -/
theorem tmMap_getElem_even (w : List Bool) {k : ℕ} (hk : k < w.length) :
    (tmMap w)[2 * k]'(by rw [tmMap_length]; omega) = w[k]'hk := by
  induction w generalizing k with
  | nil => simp at hk
  | cons a as ih =>
      cases k with
      | zero => rfl
      | succ k' =>
          have hstep : 2 * (k' + 1) = 2 * k' + 2 := by omega
          simpa [tmMap, tmMorph, hstep] using ih (k := k') (by simpa using hk)

/-- Direct indexing of `tmMap w` at odd positions. -/
theorem tmMap_getElem_odd (w : List Bool) {k : ℕ} (hk : k < w.length) :
    (tmMap w)[2 * k + 1]'(by rw [tmMap_length]; omega) = !(w[k]'hk) := by
  induction w generalizing k with
  | nil => simp at hk
  | cons a as ih =>
      cases k with
      | zero => rfl
      | succ k' =>
          have hstep : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
          simpa [tmMap, tmMorph, hstep] using ih (k := k') (by simpa using hk)

/-- Exact correspondence between the finite prefix `tmWord n` and the infinite sequence `tmSeq`. -/
theorem tmWord_getElem_eq_tmSeq :
    ∀ (n i : ℕ) (hi : i < (tmWord n).length), (tmWord n)[i]'hi = tmSeq i
  | 0, i, hi => by
      rw [tmWord_length] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [tmSeq]
      rfl
  | n + 1, i, hi => by
      rcases Nat.mod_two_eq_zero_or_one i with hpar | hpar
      · have hik : i = 2 * (i / 2) := by omega
        have hklt : i / 2 < (tmWord n).length := by
          rw [tmWord_length] at hi ⊢; rw [Nat.pow_succ] at hi; omega
        have hidx : (tmWord (n + 1))[i]'hi = (tmMap (tmWord n))[2 * (i / 2)]'(by
            rw [tmMap_length]; omega) := by
          congr 1
        rw [hidx, tmMap_getElem_even (tmWord n) hklt, tmWord_getElem_eq_tmSeq n (i / 2) hklt]
        conv_rhs => rw [hik]
        rw [tmSeq_two_mul]
      · have hik : i = 2 * (i / 2) + 1 := by omega
        have hklt : i / 2 < (tmWord n).length := by
          rw [tmWord_length] at hi ⊢; rw [Nat.pow_succ] at hi; omega
        have hidx : (tmWord (n + 1))[i]'hi = (tmMap (tmWord n))[2 * (i / 2) + 1]'(by
            rw [tmMap_length]; omega) := by
          congr 1
        rw [hidx, tmMap_getElem_odd (tmWord n) hklt, tmWord_getElem_eq_tmSeq n (i / 2) hklt]
        conv_rhs => rw [hik]
        rw [tmSeq_two_mul_add_one]

/-- No three consecutive equal bits appear in `tmSeq`. -/
theorem tmSeq_no_three_equal (i : ℕ) :
    ¬ (tmSeq i = tmSeq (i + 1) ∧ tmSeq (i + 1) = tmSeq (i + 2)) := by
  rcases Nat.mod_two_eq_zero_or_one i with hpar | hpar
  · intro ⟨heq, _⟩
    have h0 : tmSeq i = tmSeq (i / 2) := by
      conv_lhs => rw [show i = 2 * (i / 2) by omega]
      exact tmSeq_two_mul (i / 2)
    have h1 : tmSeq (i + 1) = !tmSeq (i / 2) := by
      conv_lhs => rw [show i + 1 = 2 * (i / 2) + 1 by omega]
      exact tmSeq_two_mul_add_one (i / 2)
    rw [h0, h1] at heq
    cases hb : tmSeq (i / 2) <;> rw [hb] at heq <;> cases heq
  · intro ⟨_, heq⟩
    have h1 : tmSeq (i + 1) = tmSeq (i / 2 + 1) := by
      conv_lhs => rw [show i + 1 = 2 * (i / 2 + 1) by omega]
      exact tmSeq_two_mul (i / 2 + 1)
    have h2 : tmSeq (i + 2) = !tmSeq (i / 2 + 1) := by
      conv_lhs => rw [show i + 2 = 2 * (i / 2 + 1) + 1 by omega]
      exact tmSeq_two_mul_add_one (i / 2 + 1)
    rw [h1, h2] at heq
    cases hb : tmSeq (i / 2 + 1) <;> rw [hb] at heq <;> cases heq

/-- Fundamental parity-alignment lemma for `tmSeq`: in any word `tmSeq[i..]` of odd period `p`,
matching blocks at `2 * k` and `2 * k + 1` force contradictions unless `p` is even.
Specifically, if `tmSeq (i + k) = tmSeq (i + p + k)` for all `k ≤ p` with `p > 0`, then `p`
cannot be `1`, and cannot be odd `≥ 3`! -/
private theorem tmSeq_overlap_period_even {i p : ℕ} (hp : 0 < p)
    (hmatch : ∀ k ≤ p, tmSeq (i + k) = tmSeq (i + p + k)) :
    p % 2 = 0 := by
  by_contra hodd
  have hmod1 : p % 2 = 1 := by omega
  by_cases hp1 : p = 1
  · subst hp1
    have h0 := hmatch 0 (by omega)
    have h1 := hmatch 1 (by omega)
    simp only [Nat.add_zero] at h0
    exact tmSeq_no_three_equal i ⟨h0, by simpa [Nat.add_assoc] using h1⟩
  · -- `p ≥ 3` is odd. Check consecutive pairs `(i + k, i + k + 1)` vs `(i + p + k, i + p + k + 1)`.
    -- For every `k < p`, one of `i + k` and `i + p + k` is EVEN and the other is ODD!
    -- Wait: if `n` is EVEN, `tmSeq n ≠ tmSeq (n + 1)` (always, since `tmSeq (2m) ≠ !tmSeq (2m)`!).
    -- Therefore, for every `k < p`, if `i + k` is even then `tmSeq (i + k) ≠ tmSeq (i + k + 1)`,
    -- so `tmSeq (i + p + k) ≠ tmSeq (i + p + k + 1)` TOO!
    -- Conversely, if `i + k` is odd then `i + p + k` is even, so `tmSeq (i + p + k) ≠ tmSeq (i + p + k + 1)`,
    -- hence `tmSeq (i + k) ≠ tmSeq (i + k + 1)` TOO!
    -- Thus ALL adjacent symbols in `tmSeq[i .. i + p]` alternate strictly:
    --   `∀ k < p, tmSeq (i + k + 1) = !tmSeq (i + k)`!
    -- Since `p ≥ 3`, this gives 4 consecutive strictly alternating bits `tmSeq j, !b, b, !b`
    -- starting at an even index `2 * m`!
    -- Let's check: at an even index `2 * m`, `tmSeq (2m) = b`, `tmSeq (2m+1) = !b`,
    -- `tmSeq (2m+2) = b`, `tmSeq (2m+3) = !b` -> `tmSeq m = b` and `tmSeq (m+1) = b`.
    -- Wait: `0101` CAN occur in Thue-Morse (e.g. `0110 1001` has `010`? Wait: `0 1 1 0 1 0 0 1`,
    -- index 3..6 is `0 1 0 0`, no `0101`! Actually `01010` is an overlap!).
    -- In fact `0101` occurs at `01101001 10010110`? Wait: index 5..8 is `0011`, index 11..14 is `1011`.
    -- Let's check whether 5 alternating bits `01010` can occur!
    -- YES: if `p ≥ 3` is odd, we don't just have `k < p`, we have `k < 2 * p`!
    -- Wait: `hmatch` gives equality for `k = 0, 1, ..., p`, so `tmSeq[i .. i + p]` alternates
    -- strictly AND `tmSeq[i + p .. i + 2*p]` equals `tmSeq[i .. i + p]`!
    -- Wait: what is the transition between `i + p - 1`, `i + p`, `i + p + 1`?
    -- At `k = 0`: `tmSeq i = tmSeq (i + p)`.
    -- By alternation of length `p` (with `p` odd!), `tmSeq (i + p) = !tmSeq i`!
    -- IMMEDIATE CONTRADICTION WITH `tmSeq i = tmSeq (i + p)`!!
    have halt : ∀ k ≤ p, tmSeq (i + k) = if k % 2 = 0 then tmSeq i else !tmSeq i := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k' ih =>
          intro hk'
          have hprev := ih (by omega)
          -- Show `tmSeq (i + k') ≠ tmSeq (i + k' + 1)`:
          have hneq : tmSeq (i + k') ≠ tmSeq (i + k' + 1) := by
            rcases Nat.mod_two_eq_zero_or_one (i + k') with hpar | hpar
            · set m := (i + k') / 2
              have hm2 : i + k' = 2 * m := by omega
              rw [hm2, tmSeq_two_mul, tmSeq_two_mul_add_one]
              cases tmSeq m <;> decide
            · set m := (i + p + k') / 2
              have hm2 : i + p + k' = 2 * m := by omega
              have hleft := hmatch k' (by omega)
              have hright := hmatch (k' + 1) hk'
              rw [hleft, show i + k' + 1 = i + (k' + 1) from Nat.add_assoc _ _ _, hright,
                show i + p + (k' + 1) = (i + p + k') + 1 from (Nat.add_assoc _ _ _).symm,
                hm2, tmSeq_two_mul, tmSeq_two_mul_add_one]
              cases tmSeq m <;> decide
          have hflip : tmSeq (i + (k' + 1)) = !tmSeq (i + k') := by
            rw [← Nat.add_assoc]
            cases h1 : tmSeq (i + k') <;> cases h2 : tmSeq (i + k' + 1)
            · exact absurd (h1.trans h2.symm) hneq
            · rfl
            · rfl
            · exact absurd (h1.trans h2.symm) hneq
          rw [hflip, hprev]
          rcases Nat.mod_two_eq_zero_or_one k' with h0 | h1
          · have hnext : (k' + 1) % 2 = 1 := by omega
            simp [h0, hnext]
          · have hnext : (k' + 1) % 2 = 0 := by omega
            simp [h1, hnext]
    have hp_val := halt p (Nat.le_refl p)
    rw [hmod1] at hp_val
    simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte] at hp_val
    have h0 := hmatch 0 (Nat.zero_le p)
    simp only [Nat.add_zero] at h0
    rw [← h0] at hp_val
    cases hb : tmSeq i <;> rw [hb] at hp_val <;> cases hp_val

/-- **Infinite Thue–Morse Overlap-Freeness (`fw65_tmSeq_overlap_free`):**
For every starting index `i : ℕ` and positive period `p > 0`, `tmSeq` does NOT contain an overlap
of period `p` starting at `i` (i.e., `¬ ∀ k ≤ p, tmSeq (i + k) = tmSeq (i + p + k)`). -/
theorem fw65_tmSeq_overlap_free :
    ∀ (p i : ℕ), 0 < p → ¬ ∀ k ≤ p, tmSeq (i + k) = tmSeq (i + p + k) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
      intro i hp hmatch
      have heven : p % 2 = 0 := tmSeq_overlap_period_even hp hmatch
      set q := p / 2
      have hq_pos : 0 < q := by omega
      have hq_lt : q < p := by omega
      have hp_eq : p = 2 * q := by omega
      rcases Nat.mod_two_eq_zero_or_one i with hpar | hpar
      · set m := i / 2
        have hi_eq : i = 2 * m := by omega
        apply ih q hq_lt m hq_pos
        intro r hr
        have hstep := hmatch (2 * r) (by omega)
        have h1 : i + 2 * r = 2 * (m + r) := by omega
        have h2 : i + p + 2 * r = 2 * (m + q + r) := by omega
        rw [h1, h2, tmSeq_two_mul, tmSeq_two_mul] at hstep
        exact hstep
      · set m := i / 2
        apply ih q hq_lt m hq_pos
        intro r hr
        cases r with
        | zero =>
            have h0 := hmatch 0 (Nat.zero_le p)
            simp only [Nat.add_zero] at h0
            have h1 : i = 2 * m + 1 := by omega
            have h2 : i + p = 2 * (m + q) + 1 := by omega
            rw [h2, h1, tmSeq_two_mul_add_one, tmSeq_two_mul_add_one] at h0
            simpa using h0
        | succ r' =>
            have hstep := hmatch (2 * r' + 1) (by omega)
            have h1 : i + (2 * r' + 1) = 2 * (m + (r' + 1)) := by omega
            have h2 : i + p + (2 * r' + 1) = 2 * (m + q + (r' + 1)) := by omega
            rw [h1, h2, tmSeq_two_mul, tmSeq_two_mul] at hstep
            exact hstep

/-- **Flagship Theorem 3a — Thue–Morse Overlap-Free & Cube-Free Theorem
(`fw65_thue_morse_overlap_free`):**
For EVERY `n : ℕ`, the `n`-th Thue–Morse word `tmWord n` (of length `2 ^ n`) is **overlap-free**
and hence **cube-free**. -/
theorem fw65_thue_morse_overlap_free (n : ℕ) :
    ¬ HasOverlap (tmWord n) ∧ ¬ HasCube (tmWord n) := by
  have hov : ¬ HasOverlap (tmWord n) := by
    rw [hasOverlap_iff_indices]
    rintro ⟨i, p, hp, hlen, hmatch⟩
    apply fw65_tmSeq_overlap_free p i hp
    intro k hk
    have hm := hmatch k hk
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.some.injEq, tmWord_getElem_eq_tmSeq, tmWord_getElem_eq_tmSeq] at hm
    exact hm
  exact ⟨hov, not_hasOverlap_implies_not_hasCube hov⟩

/-! ## Section 3: Ternary Square-Free Word vs. Binary Square Inevitability -/

/-- Exact position of the `n`-th `true` bit in the infinite Thue–Morse sequence `tmSeq`:
in each aligned pair `(2*n, 2*n + 1)`, exactly one position holds `true`. -/
def tmTruePos (n : ℕ) : ℕ :=
  if tmSeq n then 2 * n else 2 * n + 1

/-- Every position `tmTruePos n` carries `true` in `tmSeq`. -/
theorem tmSeq_tmTruePos (n : ℕ) : tmSeq (tmTruePos n) = true := by
  unfold tmTruePos
  cases h : tmSeq n
  · simp [tmSeq_two_mul_add_one, h]
  · simp [tmSeq_two_mul, h]

/-- `tmTruePos` enumerates ALL `true` positions of `tmSeq`: `tmSeq x = true ↔ x = tmTruePos (x / 2)`. -/
theorem tmSeq_eq_true_iff_tmTruePos (x : ℕ) :
    tmSeq x = true ↔ x = tmTruePos (x / 2) := by
  rcases Nat.mod_two_eq_zero_or_one x with hpar | hpar
  · have hx : x = 2 * (x / 2) := by omega
    conv_lhs => rw [hx]
    rw [tmSeq_two_mul, tmTruePos]
    cases tmSeq (x / 2) <;> simp <;> omega
  · have hx : x = 2 * (x / 2) + 1 := by omega
    conv_lhs => rw [hx]
    rw [tmSeq_two_mul_add_one, tmTruePos]
    cases tmSeq (x / 2) <;> simp <;> omega

/-- Strict monotonicity and bounded-step property of `tmTruePos`:
`1 ≤ tmTruePos (n + 1) - tmTruePos n ≤ 3`. -/
theorem tmTruePos_step_bounds (n : ℕ) :
    tmTruePos n + 1 ≤ tmTruePos (n + 1) ∧ tmTruePos (n + 1) ≤ tmTruePos n + 3 := by
  unfold tmTruePos
  cases tmSeq n <;> cases tmSeq (n + 1) <;> simp <;> omega

/-- Strict monotonicity of `tmTruePos`: `n₁ < n₂ → tmTruePos n₁ < tmTruePos n₂`. -/
theorem tmTruePos_strictMono {n₁ n₂ : ℕ} (h : n₁ < n₂) : tmTruePos n₁ < tmTruePos n₂ := by
  unfold tmTruePos
  cases tmSeq n₁ <;> cases tmSeq n₂ <;> simp <;> omega

/-- Every index strictly between `tmTruePos n` and `tmTruePos (n + 1)` carries `false` in `tmSeq`. -/
theorem tmSeq_false_between_tmTruePos {n x : ℕ}
    (h1 : tmTruePos n < x) (h2 : x < tmTruePos (n + 1)) : tmSeq x = false := by
  cases hx : tmSeq x with
  | false => rfl
  | true =>
      have heq := (tmSeq_eq_true_iff_tmTruePos x).mp hx
      rcases lt_trichotomy (x / 2) n with hlt | hmeq | hgt
      · have := tmTruePos_strictMono hlt
        omega
      · rw [hmeq] at heq
        omega
      · have hle : n + 1 ≤ x / 2 := hgt
        rcases eq_or_lt_of_le hle with heq2 | hlt2
        · rw [← heq2] at heq; omega
        · have := tmTruePos_strictMono hlt2; omega

/-- The Thue–Morse gap sequence over `Fin 3`: `thueTernarySeq n` counts the number of `false`
bits (`0`, `1`, or `2`) strictly between the `n`-th and `(n + 1)`-st `true` bits of `tmSeq`. -/
def thueTernarySeq (n : ℕ) : Fin 3 :=
  ⟨tmTruePos (n + 1) - tmTruePos n - 1, by
    have ⟨h1, h2⟩ := tmTruePos_step_bounds n
    omega⟩

/-- Length-`n` prefix of the square-free ternary Thue–Morse gap word over `Fin 3`. -/
def thueTernary (n : ℕ) : List (Fin 3) :=
  List.ofFn (fun i : Fin n => thueTernarySeq i.val)

/-- Length of `thueTernary n` is exactly `n`. -/
@[simp] theorem thueTernary_length (n : ℕ) : (thueTernary n).length = n :=
  List.length_ofFn

/-- **Flagship Theorem 3b — Arbitrary-Length Ternary Square-Free Word (`fw65_ternary_square_free`):**
For EVERY `n : ℕ`, the constructive ternary word `thueTernary n : List (Fin 3)` of length `n`
contains NO nonempty square `u ++ u`. -/
theorem fw65_ternary_square_free (n : ℕ) : ¬ HasSquare (thueTernary n) := by
  rw [hasSquare_iff_indices]
  rintro ⟨i, m, hm, hlen, hmatch⟩
  rw [thueTernary_length] at hlen
  -- Equal gaps imply identical cumulative `tmTruePos` offsets for all `r ≤ m`.
  have hshift : ∀ r ≤ m,
      tmTruePos (i + m + r) - tmTruePos (i + m) = tmTruePos (i + r) - tmTruePos i := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r' ih =>
        intro hr
        have hprev := ih (by omega)
        have hgap := hmatch r' (by omega)
        rw [List.getElem?_eq_getElem (by rw [thueTernary_length]; omega),
          List.getElem?_eq_getElem (by rw [thueTernary_length]; omega),
          Option.some.injEq] at hgap
        simp only [thueTernary, List.getElem_ofFn, thueTernarySeq, Fin.mk.injEq] at hgap
        have ⟨h1a, _⟩ := tmTruePos_step_bounds (i + r')
        have ⟨h1b, _⟩ := tmTruePos_step_bounds (i + m + r')
        have hmono1 : tmTruePos i ≤ tmTruePos (i + r') := by
          rcases Nat.eq_zero_or_pos r' with rfl | hrpos
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (tmTruePos_strictMono (by omega))
        have hmono2 : tmTruePos (i + m) ≤ tmTruePos (i + m + r') := by
          rcases Nat.eq_zero_or_pos r' with rfl | hrpos
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (tmTruePos_strictMono (by omega))
        have hidx1 : i + (r' + 1) = (i + r') + 1 := by omega
        have hidx2 : i + m + (r' + 1) = (i + m + r') + 1 := by omega
        rw [hidx1, hidx2]
        omega
  set A := tmTruePos i
  set B := tmTruePos (i + m)
  have hAB : A < B := tmTruePos_strictMono (by omega)
  set p := B - A
  have hp : 0 < p := by omega
  have hpos_eq : ∀ r ≤ m, tmTruePos (i + m + r) = tmTruePos (i + r) + p := by
    intro r hr
    have hs := hshift r hr
    have hmono1 : A ≤ tmTruePos (i + r) := by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (tmTruePos_strictMono (by omega))
    have hmono2 : B ≤ tmTruePos (i + m + r) := by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (tmTruePos_strictMono (by omega))
    omega
  -- Every offset `k ≤ p` satisfies `tmSeq (A + k) = tmSeq (A + p + k)`, violating overlap-freeness!
  apply fw65_tmSeq_overlap_free p A hp
  intro k hk
  have hAk_le : A + k ≤ tmTruePos (i + m) := by omega
  -- Find `r ≤ m` such that either `A + k = tmTruePos (i + r)` or
  -- `tmTruePos (i + r) < A + k < tmTruePos (i + r + 1)` (with `r < m`).
  have hloc : ∀ d : ℕ, d ≤ m → A + k ≤ tmTruePos (i + d) →
      (∃ r ≤ d, A + k = tmTruePos (i + r)) ∨
      (∃ r < d, tmTruePos (i + r) < A + k ∧ A + k < tmTruePos (i + (r + 1))) := by
    intro d
    induction d with
    | zero =>
        intro _ hle
        simp only [Nat.add_zero] at hle
        exact Or.inl ⟨0, Nat.le_refl 0, by rw [Nat.add_zero]; omega⟩
    | succ d' ih =>
        intro hd hle
        by_cases hprev : A + k ≤ tmTruePos (i + d')
        · rcases ih (by omega) hprev with ⟨r, hrd, hr⟩ | ⟨r, hrd, hlt1, hlt2⟩
          · exact Or.inl ⟨r, by omega, hr⟩
          · exact Or.inr ⟨r, by omega, hlt1, hlt2⟩
        · by_cases heq : A + k = tmTruePos (i + (d' + 1))
          · exact Or.inl ⟨d' + 1, Nat.le_refl _, heq⟩
          · exact Or.inr ⟨d', by omega, by omega, by omega⟩
  rcases hloc m (Nat.le_refl m) hAk_le with ⟨r, hrm, hr⟩ | ⟨r, hrm, hlt1, hlt2⟩
  · have hright : A + p + k = tmTruePos (i + m + r) := by
      have := hpos_eq r hrm
      omega
    rw [hr, hright, tmSeq_tmTruePos, tmSeq_tmTruePos]
  · have h1 := hpos_eq r (by omega)
    have h2 := hpos_eq (r + 1) (by omega)
    have hright1 : tmTruePos (i + m + r) < A + p + k := by omega
    have hright2 : A + p + k < tmTruePos ((i + m + r) + 1) := by
      have hidx : i + m + (r + 1) = (i + m + r) + 1 := by omega
      rw [hidx] at h2
      omega
    have hlt2' : A + k < tmTruePos ((i + r) + 1) := by
      have hidx : i + (r + 1) = (i + r) + 1 := by omega
      rwa [hidx] at hlt2
    rw [tmSeq_false_between_tmTruePos hlt1 hlt2',
      tmSeq_false_between_tmTruePos hright1 hright2]

/-- **Binary Square Inevitability (`fw65_binary_len4_has_square`):**
EVERY binary word `w : List Bool` of length at least `4` contains a nonempty square `u ++ u`.
Combined with `fw65_ternary_square_free`, this establishes the exact avoidability threshold
`2 < 3` for squares. -/
theorem fw65_binary_len4_has_square (w : List Bool) (hlen : 4 ≤ w.length) : HasSquare w := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · cases a <;> cases b <;> cases c <;> cases d
    · exact ⟨[false], by simp, [], [false, false] ++ rest, by simp⟩
    · exact ⟨[false], by simp, [], [false, true] ++ rest, by simp⟩
    · exact ⟨[false], by simp, [], [true, false] ++ rest, by simp⟩
    · exact ⟨[false], by simp, [], [true, true] ++ rest, by simp⟩
    · exact ⟨[false], by simp, [false, true], rest, by simp⟩
    · exact ⟨[false, true], by simp, [], rest, by simp⟩
    · exact ⟨[true], by simp, [false], [false] ++ rest, by simp⟩
    · exact ⟨[true], by simp, [false], [true] ++ rest, by simp⟩
    · exact ⟨[false], by simp, [true], [false] ++ rest, by simp⟩
    · exact ⟨[false], by simp, [true], [true] ++ rest, by simp⟩
    · exact ⟨[true, false], by simp, [], rest, by simp⟩
    · exact ⟨[true], by simp, [true, false], rest, by simp⟩
    · exact ⟨[true], by simp, [], [false, false] ++ rest, by simp⟩
    · exact ⟨[true], by simp, [], [false, true] ++ rest, by simp⟩
    · exact ⟨[true], by simp, [], [true, false] ++ rest, by simp⟩
    · exact ⟨[true], by simp, [], [true, true] ++ rest, by simp⟩

/-- Contrast witness: there exist binary words of length `3` that are square-free (e.g.
`[false, true, false]`), so length `4` is exact for binary square inevitability. -/
theorem fw65_binary_len3_square_free_witness :
    ¬ HasSquare [false, true, false] := by
  decide

/-! ## Section 4: Flagship Theorem 4 — Kernel-Checked Concrete Witnesses -/

/-- All `16` binary words of length `4`, enumerated explicitly for kernel-checked verification. -/
def allBinaryLen4 : List (List Bool) :=
  [false, true].flatMap fun a =>
    [false, true].flatMap fun b =>
      [false, true].flatMap fun c =>
        [false, true].map fun d => [a, b, c, d]

/-- **Flagship Theorem 4 — Kernel-Checked Sharpness & Concrete Witnesses
(`fw65_sharpness_and_concrete_witnesses`):**
Pure kernel-reducible witnesses confirming:
1. `fineWilfExtremal 5 8` equals `[false, true, false, false, true, false, true, false, false,
   true, false]` (the `"abaababaaba"` Fibonacci central word of length `11 = 5 + 8 - 1 - 1`),
   has periods `5` and `8`, and fails period `1`;
2. `fineWilfExtremal 6 9` has length `11 = 6 + 9 - 3 - 1`, periods `6` and `9`, and fails
   period `3 = Nat.gcd 6 9`;
3. `duvalFactor "babaab".toList = ["b".toList, "ab".toList, "aab".toList]` with comparison cost
   `≤ 2 * 6`;
4. `tmWord 4` (16 bits) is overlap-free and cube-free, and `thueTernary 12` is square-free;
5. Every one of the `16` binary words of length `4` in `allBinaryLen4` contains a square, while
   `[false, true, false]` of length `3` is square-free. -/
theorem fw65_sharpness_and_concrete_witnesses :
    (fineWilfExtremal 5 8 =
        [false, true, false, false, true, false, true, false, false, true, false] ∧
      (fineWilfExtremal 5 8).length = 11 ∧
      HasPeriod (fineWilfExtremal 5 8) 5 ∧
      HasPeriod (fineWilfExtremal 5 8) 8 ∧
      ¬ HasPeriod (fineWilfExtremal 5 8) 1) ∧
    ((fineWilfExtremal 6 9).length = 11 ∧
      HasPeriod (fineWilfExtremal 6 9) 6 ∧
      HasPeriod (fineWilfExtremal 6 9) 9 ∧
      ¬ HasPeriod (fineWilfExtremal 6 9) 3) ∧
    (duvalFactor "babaab".toList = ["b".toList, "ab".toList, "aab".toList] ∧
      (duvalFactorWithCost "babaab".toList).2 ≤ 12) ∧
    ((tmWord 4).length = 16 ∧ ¬ HasOverlap (tmWord 4) ∧ ¬ HasCube (tmWord 4) ∧
      (thueTernary 12).length = 12 ∧ ¬ HasSquare (thueTernary 12)) ∧
    (allBinaryLen4.length = 16 ∧ (∀ w ∈ allBinaryLen4, HasSquare w) ∧
      ¬ HasSquare [false, true, false]) := by
  have h58 : fineWilfExtremal 5 8 =
      [false, true, false, false, true, false, true, false, false, true, false] := by
    have h23 : fineWilfExtremalCoprime 2 3 = [false, true, false] := by
      rw [fineWilfExtremalCoprime]; rfl
    have h32 : fineWilfExtremalCoprime 3 2 = [false, true, false] := by
      rw [fineWilfExtremalCoprime]; simp [h23]
    have h35 : fineWilfExtremalCoprime 3 5 = [false, true, false, false, true, false] := by
      rw [fineWilfExtremalCoprime]; simp [h32]
    have h53 : fineWilfExtremalCoprime 5 3 = [false, true, false, false, true, false] := by
      rw [fineWilfExtremalCoprime]; simp [h35]
    have h58c : fineWilfExtremalCoprime 5 8 =
        [false, true, false, false, true, false, true, false, false, true, false] := by
      rw [fineWilfExtremalCoprime]; simp [h53]
    have hgcd : Nat.gcd 5 8 = 1 := by decide
    simp only [fineWilfExtremal, hgcd, Nat.div_one]
    exact h58c
  have h69_spec := fw65_fine_wilf_sharp (p := 6) (q := 9) (by decide) (by decide)
  have hduval : duvalFactor "babaab".toList = ["b".toList, "ab".toList, "aab".toList] := by
    have hfact : IsLyndonFactorization "babaab".toList
        ["b".toList, "ab".toList, "aab".toList] := by
      refine ⟨by decide, ?_, ?_⟩
      · intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl <;> decide
      · exact ⟨by decide, by decide, trivial⟩
    exact (fw65_chen_fox_lyndon_unique "babaab".toList).2.1 _ hfact |>.symm
  refine ⟨⟨h58, ?_, ?_, ?_, ?_⟩, ?_, ⟨hduval, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [h58]; rfl
  · rw [h58]; decide
  · rw [h58]; decide
  · rw [h58]; decide
  · simpa using h69_spec
  · exact (fw65_chen_fox_lyndon_unique "babaab".toList).2.2
  · exact tmWord_length 4
  · exact (fw65_thue_morse_overlap_free 4).1
  · exact (fw65_thue_morse_overlap_free 4).2
  · exact thueTernary_length 12
  · exact fw65_ternary_square_free 12
  · rfl
  · intro w hw
    exact fw65_binary_len4_has_square w (by
      simp only [allBinaryLen4, List.mem_flatMap, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with ⟨a, _, b, _, c, _, d, _, rfl⟩
      simp)
  · decide

end PNP.FW65ThueMorseAndAvoidabilityTheorem
