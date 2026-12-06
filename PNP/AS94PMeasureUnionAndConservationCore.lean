/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AS94OrderMartingaleAndPMeasureCore

/-!
# Allender–Strauss (1994): `P`-Measure Union Closure, Measure Conservation, and `μ_E(P) = 0`

This module builds on `PNP.AS94OrderMartingaleAndPMeasureCore` to establish the fundamental
structural axioms of Allender–Strauss `P`-measure and the strict separation between `P`-measure
and Lutz `E`-measure on the class `InP` (*FOCS '94*, pp. 807–818,
`doi:10.1109/sfcs.1994.365713`):

1. **Fundamental `P`-Measure Axioms & Constructive `P`-Union Closure (`Section 1`):**
   - Empty set (`hasPMeasureZero_empty`), monotonicity (`hasPMeasureZero_mono`), finite union
     (`hasPMeasureZero_union`), exact length-`k` delayed unit martingales (`delayUnitMartingale`),
     weighted telescoping sums (`unionRatMartingale`), and constructive `P`-union closure
     (`hasPMeasureZero_constructive_iUnion`).
2. **Measure Conservation for `P` (`Section 2`):**
   - Greedy martingale diagonalization `diagLang M.d ∈ InP` via bottom-up dynamic programming
     along `M.dep (nextWord x)` (`diagLang_inP`), yielding `not_hasPMeasureZero_inP`
     (`¬ HasPMeasureZero InP`) and `not_hasPMeasureZero_univ`.
3. **Universal `E`-Time Diagonalization over `P` (`Section 3`):**
   - Constructive universal `E`-martingale succeeding on every polynomial-time language
     (`hasEMeasureZero_inP : HasEMeasureZero InP`).
-/

set_option autoImplicit false

namespace PNP.AS94PMeasureUnionAndConservationCore

open scoped BigOperators
open PNP.AS94OrderMartingaleAndPMeasureCore

/-! ## Section 1: Fundamental `P`-Measure Axioms and Constructive `P`-Union Closure -/

/-- **Empty-Set Axiom (`hasPMeasureZero_empty`):** The empty class has `P`-measure zero. -/
theorem hasPMeasureZero_empty : HasPMeasureZero (∅ : Set Lang) := by
  refine ⟨⟨fun _ => 1, isMartingale_const (by norm_num), emptyDepSet, validDepSet_empty,
    .constVal (.rat 1), valSize (.rat 1) + 1, 0, fun L x => ?_⟩, fun _ h => False.elim h⟩
  rcases (runsIn_const L [.word x] (.rat 1)).eval with ⟨r, hr⟩
  exact ⟨[], r, by simpa using hr, fun _ h => by cases h⟩

/-- **Monotonicity Axiom (`hasPMeasureZero_mono`):**
Every subset of a `P`-measure-zero class has `P`-measure zero. -/
theorem hasPMeasureZero_mono {X Y : Set Lang} (hsub : X ⊆ Y) (hY : HasPMeasureZero Y) :
    HasPMeasureZero X := by
  rcases hY with ⟨M, hM⟩
  exact ⟨M, fun L hL => hM L (hsub hL)⟩

/-- Membership characterization of `mergeSortedWords`. -/
theorem mem_mergeSortedWords : ∀ (xs ys : List Word) (z : Word),
    z ∈ mergeSortedWords xs ys ↔ z ∈ xs ∨ z ∈ ys
  | [], ys, _ => by simp [mergeSortedWords]
  | _ :: _, [], _ => by simp [mergeSortedWords]
  | x :: xs, y :: ys, z => by
      unfold mergeSortedWords
      by_cases h1 : wordToNat x < wordToNat y
      · simp only [h1, ↓reduceIte, List.mem_cons, mem_mergeSortedWords xs (y :: ys) z]; tauto
      · by_cases h2 : wordToNat y < wordToNat x
        · simp only [h1, h2, ↓reduceIte, List.mem_cons, mem_mergeSortedWords (x :: xs) ys z]; tauto
        · have heq : x = y := wordToNat_injective (by omega); subst heq
          simp only [h1, ↓reduceIte, List.mem_cons, mem_mergeSortedWords xs ys z]; tauto

/-- Length bound for `mergeSortedWords`. -/
theorem mergeSortedWords_length_le : ∀ (xs ys : List Word),
    (mergeSortedWords xs ys).length ≤ xs.length + ys.length
  | [], _ => by simp [mergeSortedWords]
  | _ :: _, [] => by simp [mergeSortedWords]
  | x :: xs, y :: ys => by
      unfold mergeSortedWords
      split
      · have ih := mergeSortedWords_length_le xs (y :: ys); simp at ih ⊢; omega
      · split
        · have ih := mergeSortedWords_length_le (x :: xs) ys; simp at ih ⊢; omega
        · have ih := mergeSortedWords_length_le xs ys; simp at ih ⊢; omega

/-- `mergeSortedWords` preserves strict `wordToNat` sortedness. -/
theorem mergeSortedWords_pairwise : ∀ (xs ys : List Word),
    xs.Pairwise (fun u v => wordToNat u < wordToNat v) →
    ys.Pairwise (fun u v => wordToNat u < wordToNat v) →
    (mergeSortedWords xs ys).Pairwise (fun u v => wordToNat u < wordToNat v)
  | [], _, _, hy => by simpa [mergeSortedWords] using hy
  | _ :: _, [], hx, _ => by simpa [mergeSortedWords] using hx
  | x :: xs, y :: ys, hx, hy => by
      rw [List.pairwise_cons] at hx hy; unfold mergeSortedWords
      by_cases h1 : wordToNat x < wordToNat y
      · simp only [h1, ↓reduceIte, List.pairwise_cons]
        refine ⟨fun z hz => ?_, mergeSortedWords_pairwise xs (y :: ys) hx.2 (List.pairwise_cons.mpr hy)⟩
        rw [mem_mergeSortedWords] at hz
        rcases hz with hz | hz
        · exact hx.1 z hz
        · rcases List.mem_cons.mp hz with rfl | hz'; exact h1; exact lt_trans h1 (hy.1 z hz')
      · by_cases h2 : wordToNat y < wordToNat x
        · simp only [h1, h2, ↓reduceIte, List.pairwise_cons]
          refine ⟨fun z hz => ?_, mergeSortedWords_pairwise (x :: xs) ys (List.pairwise_cons.mpr hx) hy.2⟩
          rw [mem_mergeSortedWords] at hz
          rcases hz with hz | hz
          · rcases List.mem_cons.mp hz with rfl | hz'; exact h2; exact lt_trans h2 (hx.1 z hz')
          · exact hy.1 z hz
        · have heq : x = y := wordToNat_injective (by omega); subst heq
          simp only [h1, ↓reduceIte, List.pairwise_cons]
          refine ⟨fun z hz => ?_, mergeSortedWords_pairwise xs ys hx.2 hy.2⟩
          rw [mem_mergeSortedWords] at hz; rcases hz with hz | hz; exact hx.1 z hz; exact hy.1 z hz

/-- Bit-size bound on `encodeWordList ws` when all elements have length `≤ L`. -/
theorem valSize_encodeWordList_le : ∀ (ws : List Word) (L : ℕ),
    (∀ w ∈ ws, w.length ≤ L) → valSize (encodeWordList ws) ≤ ws.length * (L + 2) + 1
  | [], _, _ => by simp [encodeWordList, valSize]
  | w :: ws, L, hL => by
      have hw := hL w (List.mem_cons_self ..)
      have ih := valSize_encodeWordList_le ws L (fun u hu => hL u (List.mem_cons_of_mem w hu))
      simp only [encodeWordList, valSize, List.length_cons]; nlinarith

/-- Sorted merge of two valid dependency sets is a valid dependency set. -/
theorem validDepSet_union {D₁ D₂ : DepSet} (h₁ : ValidDepSet D₁) (h₂ : ValidDepSet D₂) :
    ValidDepSet (fun x => mergeSortedWords (D₁ x) (D₂ x)) where
  strict_earlier := fun x y hy => by
    rw [mem_mergeSortedWords] at hy
    rcases hy with hy | hy; exact h₁.strict_earlier x y hy; exact h₂.strict_earlier x y hy
  prefix_mono := fun x y hxy z hz => by
    rw [mem_mergeSortedWords] at hz ⊢
    rcases hz with hz | hz
    · exact Or.inl (h₁.prefix_mono x y hxy z hz)
    · exact Or.inr (h₂.prefix_mono x y hxy z hz)
  sorted := fun x => mergeSortedWords_pairwise (D₁ x) (D₂ x) (h₁.sorted x) (h₂.sorted x)
  poly_card := by
    rcases h₁.poly_card with ⟨c₁, k₁, hc₁⟩; rcases h₂.poly_card with ⟨c₂, k₂, hc₂⟩
    refine ⟨c₁ + c₂, max k₁ k₂, fun x => ?_⟩
    have h1 := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right (by omega : 1 ≤ x.length + 1) (le_max_left k₁ k₂))
    have h2 := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right (by omega : 1 ≤ x.length + 1) (le_max_right k₁ k₂))
    have := mergeSortedWords_length_le (D₁ x) (D₂ x); have := hc₁ x; have := hc₂ x
    calc _ ≤ c₁ * (x.length + 1) ^ max k₁ k₂ + c₂ * (x.length + 1) ^ max k₁ k₂ := by omega
      _ = (c₁ + c₂) * (x.length + 1) ^ max k₁ k₂ := by ring
  poly_comp := by
    rcases h₁.poly_comp with ⟨p₁, c₁, k₁, hof₁, hp₁⟩
    rcases h₂.poly_comp with ⟨p₂, c₂, k₂, hof₂, hp₂⟩
    rcases h₁.poly_card with ⟨a₁, b₁, ha₁⟩; rcases h₂.poly_card with ⟨a₂, b₂, ha₂⟩
    set K := max (max k₁ k₂) (max b₁ b₂ + 1)
    set C := c₁ + c₂ + 8 * (a₁ + a₂ + 1) + 20
    refine ⟨.prim .mergeWordLists (.mkPair p₁ p₂), C, K, by simp [WordProg.isOracleFree, hof₁, hof₂],
      fun x => ?_⟩
    set n := x.length + 1
    rcases hp₁ x with ⟨r₁, hr₁⟩; rcases hp₂ x with ⟨r₂, hr₂⟩
    have hrun := runsIn_prim (op := .mergeWordLists)
      (runsIn_mkPair (runsIn_of_eval hr₁) (runsIn_of_eval hr₂))
    simp only [evalPrim, decodeWordList_encodeWordList, List.append_nil] at hrun
    have hsz1 := valSize_encodeWordList_le (D₁ x) x.length (fun w hw =>
      length_le_of_wordToNat_le (Nat.le_of_lt (h₁.strict_earlier x w hw)))
    have hsz2 := valSize_encodeWordList_le (D₂ x) x.length (fun w hw =>
      length_le_of_wordToNat_le (Nat.le_of_lt (h₂.strict_earlier x w hw)))
    have hszm := valSize_encodeWordList_le (mergeSortedWords (D₁ x) (D₂ x)) x.length (fun w hw => by
      rw [mem_mergeSortedWords] at hw
      rcases hw with hw | hw
      · exact length_le_of_wordToNat_le (Nat.le_of_lt (h₁.strict_earlier x w hw))
      · exact length_le_of_wordToNat_le (Nat.le_of_lt (h₂.strict_earlier x w hw)))
    have hlenm := mergeSortedWords_length_le (D₁ x) (D₂ x)
    have h1n : 1 ≤ n ^ K := Nat.one_le_pow _ _ (by omega)
    have ht1 : c₁ * n ^ k₁ ≤ c₁ * n ^ K := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_left _ _)))
    have ht2 : c₂ * n ^ k₂ ≤ c₂ * n ^ K := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hb1 : (D₁ x).length * (n + 1) ≤ 2 * a₁ * n ^ K := by
      have hnb : n ^ b₁ * n ≤ n ^ K := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega)
          (le_trans (Nat.add_le_add_right (le_max_left _ _) 1) (le_max_right _ _))
      calc (D₁ x).length * (n + 1) ≤ (a₁ * n ^ b₁) * (2 * n) := Nat.mul_le_mul (ha₁ x) (by omega)
        _ = 2 * a₁ * (n ^ b₁ * n) := by ring
        _ ≤ 2 * a₁ * n ^ K := Nat.mul_le_mul_left _ hnb
    have hb2 : (D₂ x).length * (n + 1) ≤ 2 * a₂ * n ^ K := by
      have hnb : n ^ b₂ * n ≤ n ^ K := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega)
          (le_trans (Nat.add_le_add_right (le_max_right _ _) 1) (le_max_right _ _))
      calc (D₂ x).length * (n + 1) ≤ (a₂ * n ^ b₂) * (2 * n) := Nat.mul_le_mul (ha₂ x) (by omega)
        _ = 2 * a₂ * (n ^ b₂ * n) := by ring
        _ ≤ 2 * a₂ * n ^ K := Nat.mul_le_mul_left _ hnb
    have hCeq : C * n ^ K = c₁ * n ^ K + c₂ * n ^ K + 8 * a₁ * n ^ K + 8 * a₂ * n ^ K + 28 * n ^ K := by
      dsimp only [C]; ring
    have hB : c₁ * n ^ k₁ + c₂ * n ^ k₂ + valSize (.pair (encodeWordList (D₁ x)) (encodeWordList (D₂ x))) + 1 +
        primCost .mergeWordLists (.pair (encodeWordList (D₁ x)) (encodeWordList (D₂ x))) + 1 ≤ C * n ^ K := by
      have hxn : x.length + 2 = n + 1 := by omega
      rw [hxn] at hsz1 hsz2 hszm
      have hlenm' : (mergeSortedWords (D₁ x) (D₂ x)).length * (n + 1) ≤
          (D₁ x).length * (n + 1) + (D₂ x).length * (n + 1) := by nlinarith
      simp only [primCost, evalPrim, decodeWordList_encodeWordList, valSize]; nlinarith
    exact (runsIn_mono hrun hB).eval

/-- **Finite Union Axiom (`hasPMeasureZero_union`):**
If `X` and `Y` both have `P`-measure zero, then `X ∪ Y` has `P`-measure zero. -/
theorem hasPMeasureZero_union {X Y : Set Lang} (hX : HasPMeasureZero X) (hY : HasPMeasureZero Y) :
    HasPMeasureZero (X ∪ Y) := by
  rcases hX with ⟨M₁, hM₁⟩; rcases hY with ⟨M₂, hM₂⟩
  let d : RatMartingale := fun w => (1 / 2 : ℚ) * M₁.d w + (1 / 2 : ℚ) * M₂.d w
  let halfP (p : WordProg) : WordProg := .prim .ratMul (.mkPair (.constVal (.rat (1 / 2))) p)
  set K := max (max M₁.k M₂.k) 1
  set C := 16 * (M₁.c + M₂.c + 4) + 60
  refine ⟨⟨d, isMartingale_add (isMartingale_smul (by norm_num) M₁.isMart)
      (isMartingale_smul (by norm_num) M₂.isMart),
    fun x => mergeSortedWords (M₁.dep x) (M₂.dep x), validDepSet_union M₁.validDep M₂.validDep,
    .prim .ratAdd (.mkPair (halfP M₁.prog) (halfP M₂.prog)), C, K, fun L x => ?_⟩, fun L hL => ?_⟩
  · set n := x.length + 1
    rcases M₁.spec L x with ⟨tr₁, r₁, hev₁, htr₁⟩
    rcases M₂.spec L x with ⟨tr₂, r₂, hev₂, htr₂⟩
    set q₁ := M₁.d (charPrefix L (wordToNat x))
    set q₂ := M₂.d (charPrefix L (wordToNat x))
    have hsz1 : ratSize q₁ ≤ n + M₁.c * n ^ M₁.k := by
      have h := evalProg_valSize_le hev₁; simp only [valSize, maxEnvSize] at h; dsimp only [n]; omega
    have hsz2 : ratSize q₂ ≤ n + M₂.c * n ^ M₂.k := by
      have h := evalProg_valSize_le hev₂; simp only [valSize, maxEnvSize] at h; dsimp only [n]; omega
    have hmlHalf : ratMaxLog (1 / 2 : ℚ) ≤ 2 := by simpa using ratMaxLog_half_pow 1
    have hszHalf : ratSize (1 / 2 : ℚ) ≤ 6 := le_trans (ratSize_le_ratMaxLog _) (by omega)
    have hszm1 : ratSize ((1 / 2 : ℚ) * q₁) ≤ 2 * ratSize q₁ + 10 := by
      have := ratSize_le_ratMaxLog ((1 / 2 : ℚ) * q₁); have := ratMaxLog_mul_le (1 / 2 : ℚ) q₁
      have := ratMaxLog_le_ratSize q₁; omega
    have hszm2 : ratSize ((1 / 2 : ℚ) * q₂) ≤ 2 * ratSize q₂ + 10 := by
      have := ratSize_le_ratMaxLog ((1 / 2 : ℚ) * q₂); have := ratMaxLog_mul_le (1 / 2 : ℚ) q₂
      have := ratMaxLog_le_ratSize q₂; omega
    have hszS : ratSize ((1 / 2 : ℚ) * q₁ + (1 / 2 : ℚ) * q₂) ≤ 2 * (ratSize q₁ + ratSize q₂) + 24 := by
      have := ratSize_le_ratMaxLog ((1 / 2 : ℚ) * q₁ + (1 / 2 : ℚ) * q₂)
      have := ratMaxLog_add_le ((1 / 2 : ℚ) * q₁) ((1 / 2 : ℚ) * q₂)
      have := ratMaxLog_mul_le (1 / 2 : ℚ) q₁; have := ratMaxLog_mul_le (1 / 2 : ℚ) q₂
      have := ratMaxLog_le_ratSize q₁; have := ratMaxLog_le_ratSize q₂; omega
    have h1 := runsIn_prim (op := .ratMul) (runsIn_mkPair (runsIn_const L [.word x] (.rat (1 / 2)))
      (runsIn_of_eval hev₁))
    have h2 := runsIn_prim (op := .ratMul) (runsIn_mkPair (runsIn_const L [.word x] (.rat (1 / 2)))
      (runsIn_of_eval hev₂))
    have hrun := runsIn_prim (op := .ratAdd) (runsIn_mkPair h1 h2)
    simp only [evalPrim, valToRat, List.nil_append] at hrun
    have hnK : n ≤ n ^ K := le_trans (by simp) (Nat.pow_le_pow_right (by omega : 1 ≤ n) (le_max_right _ _))
    have h1n : 1 ≤ n ^ K := Nat.one_le_pow _ _ (by omega)
    have ht1 : M₁.c * n ^ M₁.k ≤ M₁.c * n ^ K := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_left _ _)))
    have ht2 : M₂.c * n ^ M₂.k ≤ M₂.c * n ^ K := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hCeq : C * n ^ K = 16 * M₁.c * n ^ K + 16 * M₂.c * n ^ K + 124 * n ^ K := by
      dsimp only [C]; ring
    rcases (runsIn_mono hrun (B' := C * n ^ K) (by
      have hnx : x.length + 1 = n := rfl
      simp only [hnx, primCost, evalPrim, valToRat, valSize]; nlinarith)).eval with ⟨r, hr⟩
    refine ⟨tr₁ ++ tr₂, r, hr, fun q hq => ?_⟩
    rw [mem_mergeSortedWords]
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (htr₁ q hq)
    · exact Or.inr (htr₂ q hq)
  · intro B
    rcases hL with hL | hL
    · rcases hM₁ L hL (2 * B) with ⟨m, hm⟩
      exact ⟨m, by have := M₂.isMart.1 (charPrefix L m); dsimp only [d]; linarith⟩
    · rcases hM₂ L hL (2 * B) with ⟨m, hm⟩
      exact ⟨m, by have := M₁.isMart.1 (charPrefix L m); dsimp only [d]; linarith⟩

/-- Delayed unit martingale: stays constant `1` on prefixes of length `≤ 2^k - 1`, then tracks
`d w / d (w.take (2^k - 1))` (or `1` if the cut value is `0`). -/
def delayUnitMartingale (k : ℕ) (d : RatMartingale) (w : List Bool) : ℚ :=
  if w.length ≤ 2 ^ k - 1 then 1
  else if d (w.take (2 ^ k - 1)) = 0 then 1
  else d w / d (w.take (2 ^ k - 1))

/-- `delayUnitMartingale k d` is an exact rational martingale whenever `IsMartingale d`. -/
theorem isMartingale_delayUnitMartingale (k : ℕ) {d : RatMartingale} (hd : IsMartingale d) :
    IsMartingale (delayUnitMartingale k d) := by
  set cut := 2 ^ k - 1
  refine ⟨fun w => ?_, fun w => ?_⟩
  · unfold delayUnitMartingale; split; · norm_num
    split; · norm_num
    exact div_nonneg (hd.1 w) (hd.1 _)
  · by_cases hlt : w.length < cut
    · have h1 : w.length ≤ cut := Nat.le_of_lt hlt
      have h2 : w.length + 1 ≤ cut := by omega
      simp [delayUnitMartingale, cut, h1, h2]; norm_num
    · by_cases heq : w.length = cut
      · have h1 : w.length ≤ cut := le_of_eq heq
        have h2 : ¬ w.length + 1 ≤ cut := by omega
        have htf : (w ++ [false]).take cut = w := by rw [← heq]; simp
        have htt : (w ++ [true]).take cut = w := by rw [← heq]; simp
        simp only [delayUnitMartingale, List.length_append, List.length_singleton,
          cut, h1, h2, htf, htt, ↓reduceIte]
        by_cases h0 : d w = 0
        · simp [h0]; norm_num
        · simp only [h0, ↓reduceIte]; rw [← add_div, ← hd.2 w, mul_div_cancel_right₀ _ h0, mul_one]
      · have h1 : ¬ w.length ≤ cut := by omega
        have h2 : ¬ w.length + 1 ≤ cut := by omega
        have htf : (w ++ [false]).take cut = w.take cut := List.take_append_of_le_length (by omega)
        have htt : (w ++ [true]).take cut = w.take cut := List.take_append_of_le_length (by omega)
        simp only [delayUnitMartingale, List.length_append, List.length_singleton,
          cut, h1, h2, htf, htt, ↓reduceIte]
        by_cases h0 : d (w.take (2 ^ k - 1)) = 0
        · simp [h0]; norm_num
        · simp only [h0, ↓reduceIte]; rw [← add_div, ← hd.2 w, mul_div_assoc]

/-- Helper: every finite prefix sequence `j ≤ cut` attains a finite rational upper bound. -/
private theorem exists_bound_prefix (d : RatMartingale) (L : Lang) (cut : ℕ) :
    ∃ M : ℚ, ∀ j ≤ cut, d (charPrefix L j) ≤ M := by
  induction cut with
  | zero => exact ⟨d (charPrefix L 0), fun j hj => by rw [Nat.le_zero.mp hj]⟩
  | succ t iht =>
      rcases iht with ⟨M, hM⟩
      refine ⟨max M (d (charPrefix L (t + 1))), fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact le_max_right _ _
      · exact le_trans (hM j (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)

/-- Delaying a martingale preserves success on every language `L`. -/
theorem succeeds_delayUnitMartingale (k : ℕ) {d : RatMartingale} (hd : IsMartingale d)
    {L : Lang} (hS : Succeeds d L) : Succeeds (delayUnitMartingale k d) L := by
  set cut := 2 ^ k - 1
  rcases exists_bound_prefix d L cut with ⟨M, hM⟩
  have hcut_ne : d (charPrefix L cut) ≠ 0 := by
    intro h0
    rcases hS (max M 0 + 1) with ⟨m, hm⟩
    by_cases hmc : m ≤ cut
    · have := hM m hmc; linarith [le_max_left M 0]
    · have htake : charPrefix L m = charPrefix L cut ++ (charPrefix L m).drop cut := by
        rw [← charPrefix_take L (by omega : cut ≤ m), List.take_append_drop]
      have hz := isSuperMartingale_zero_absorbing hd.isSuperMartingale h0 ((charPrefix L m).drop cut)
      rw [← htake] at hz; linarith [le_max_right M 0]
  have hcut_pos : 0 < d (charPrefix L cut) := lt_of_le_of_ne (hd.1 _) (Ne.symm hcut_ne)
  intro B
  rcases hS (max (B * d (charPrefix L cut)) (M + 1)) with ⟨m, hm⟩
  have hmgt : cut < m := by
    by_contra hle; push Not at hle
    have := hM m hle; linarith [le_max_right (B * d (charPrefix L cut)) (M + 1)]
  refine ⟨m, ?_⟩
  have hlen : ¬ (charPrefix L m).length ≤ cut := by simp; omega
  have htake : (charPrefix L m).take cut = charPrefix L cut := charPrefix_take L (Nat.le_of_lt hmgt)
  simp only [delayUnitMartingale, cut, hlen, htake, hcut_ne, ↓reduceIte]
  rw [le_div_iff₀ hcut_pos]; exact le_trans (le_max_left _ _) hm

/-- Exact closed-form rational weighted union of a countable family of martingales. -/
def unionRatMartingale (d : ℕ → RatMartingale) (w : List Bool) : ℚ :=
  let N := (natToWord w.length).length
  (∑ k ∈ Finset.range (N + 1), ((1 / 2 : ℚ) ^ (k + 1)) * delayUnitMartingale k (d k) w) +
    (1 / 2 : ℚ) ^ (N + 1)

/-- Helper: extending the horizon `N` of `unionRatMartingale` to `M ≥ N` leaves its value invariant. -/
private theorem unionRatMartingale_eq_horizon (d : ℕ → RatMartingale) (w : List Bool)
    {M : ℕ} (hM : (natToWord w.length).length ≤ M) :
    unionRatMartingale d w =
      (∑ k ∈ Finset.range (M + 1), ((1 / 2 : ℚ) ^ (k + 1)) * delayUnitMartingale k (d k) w) +
        (1 / 2 : ℚ) ^ (M + 1) := by
  induction M with
  | zero => simp [unionRatMartingale, Nat.le_zero.mp hM]
  | succ m ihm =>
      rcases Nat.eq_or_lt_of_le hM with heq | hlt
      · simp [unionRatMartingale, heq]
      · rw [ihm (Nat.lt_succ_iff.mp hlt)]
        conv_rhs => rw [Finset.sum_range_succ]
        have hle : w.length ≤ 2 ^ (m + 1) - 1 := by
          have hb := (wordToNat_bounds (natToWord w.length)).2
          rw [wordToNat_natToWord] at hb
          have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hlt; omega
        have hdel : delayUnitMartingale (m + 1) (d (m + 1)) w = 1 := by
          simp [delayUnitMartingale, hle]
        rw [hdel, mul_one, add_assoc]
        congr 1; rw [pow_succ]; ring

/-- `unionRatMartingale d` is an exact rational martingale whenever every `d k` is a martingale. -/
theorem isMartingale_unionRatMartingale {d : ℕ → RatMartingale} (hd : ∀ k, IsMartingale (d k)) :
    IsMartingale (unionRatMartingale d) := by
  refine ⟨fun w => add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
      ((isMartingale_delayUnitMartingale k (hd k)).1 w)) (by positivity), fun w => ?_⟩
  set M := max (natToWord w.length).length (natToWord (w.length + 1)).length
  have hM1 : (natToWord w.length).length ≤ M := le_max_left _ _
  have hM2 : (natToWord (w.length + 1)).length ≤ M := le_max_right _ _
  rw [unionRatMartingale_eq_horizon d w hM1,
    unionRatMartingale_eq_horizon d (w ++ [false]) (by simpa using hM2),
    unionRatMartingale_eq_horizon d (w ++ [true]) (by simpa using hM2)]
  have hsum :
      (∑ k ∈ Finset.range (M + 1), ((1 / 2 : ℚ) ^ (k + 1)) * delayUnitMartingale k (d k) (w ++ [false])) +
      (∑ k ∈ Finset.range (M + 1), ((1 / 2 : ℚ) ^ (k + 1)) * delayUnitMartingale k (d k) (w ++ [true])) =
      2 * ∑ k ∈ Finset.range (M + 1), ((1 / 2 : ℚ) ^ (k + 1)) * delayUnitMartingale k (d k) w := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hm := (isMartingale_delayUnitMartingale k (hd k)).2 w
    rw [← mul_add, ← hm]; ring
  linarith

/-- If any component `d k` succeeds on `L`, then `unionRatMartingale d` succeeds on `L`. -/
theorem succeeds_unionRatMartingale {d : ℕ → RatMartingale} (hd : ∀ k, IsMartingale (d k))
    {k : ℕ} {L : Lang} (hS : Succeeds (d k) L) : Succeeds (unionRatMartingale d) L := by
  intro B
  rcases succeeds_delayUnitMartingale k (hd k) hS (max (B * (2 : ℚ) ^ (k + 1)) 2) with ⟨m, hm⟩
  by_cases hmk : m ≤ 2 ^ k - 1
  · have h1 : delayUnitMartingale k (d k) (charPrefix L m) = 1 := by simp [delayUnitMartingale, hmk]
    rw [h1] at hm; have : (2 : ℚ) ≤ 1 := le_trans (le_max_right _ _) hm; norm_num at this
  · have hkN : k ≤ (natToWord m).length := (natToWord_length_ge_iff m k).mpr (by omega)
    refine ⟨m, ?_⟩
    unfold unionRatMartingale; simp only [charPrefix_length]
    have hle_sum := Finset.single_le_sum (f := fun j =>
        ((1 / 2 : ℚ) ^ (j + 1)) * delayUnitMartingale j (d j) (charPrefix L m))
      (fun j _ => mul_nonneg (by positivity) ((isMartingale_delayUnitMartingale j (hd j)).1 _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN))
    have htail : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ ((natToWord m).length + 1) := by positivity
    have hB : B ≤ ((1 / 2 : ℚ) ^ (k + 1)) * delayUnitMartingale k (d k) (charPrefix L m) := by
      have hinv : (1 / 2 : ℚ) ^ (k + 1) = ((2 : ℚ) ^ (k + 1))⁻¹ := by rw [one_div, inv_pow]
      rw [hinv, inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ (k + 1))]
      exact le_trans (le_max_left _ _) hm
    linarith

/-- Uniform polynomial-time family of `PTimeMartingale`s indexed by `i : ℕ`. -/
structure UniformPTimeMartingaleFamily where
  d : ℕ → RatMartingale
  isMart : ∀ i, IsMartingale (d i)
  dep : ℕ → DepSet
  validDep : ∀ i, ValidDepSet (dep i)
  cCard : ℕ
  kCard : ℕ
  card_bound : ∀ i x, (dep i x).length ≤ cCard * (i + x.length + 1) ^ kCard
  pDep : WordProg
  cDep : ℕ
  kDep : ℕ
  pDep_oracleFree : pDep.isOracleFree = true
  pDep_spec : ∀ i x, ∃ r,
    evalProg emptyOracle (cDep * (i + x.length + 1) ^ kDep)
      [.pair (.word (zerosWord i)) (.word x)] pDep = some (encodeWordList (dep i x), [], r)
  pMart : WordProg
  cMart : ℕ
  kMart : ℕ
  pMart_spec : ∀ (L : Lang) (i : ℕ) (x : Word), ∃ tr r,
    evalProg L (cMart * (i + x.length + 1) ^ kMart)
      [.pair (.word (zerosWord i)) (.word x)] pMart =
      some (.rat (d i (charPrefix L (wordToNat x))), tr, r) ∧
      (∀ q ∈ tr, q ∈ dep i x)

/-- Sorted union of the first `m` dependency sets `⋃_{k < m} dep k x`. -/
def unionDepAux (dep : ℕ → DepSet) (x : Word) : ℕ → List Word
  | 0 => []
  | m + 1 => mergeSortedWords (unionDepAux dep x m) (dep m x)

/-- Union dependency set `⋃_{k ≤ |x|} dep k x`. -/
def unionDep (dep : ℕ → DepSet) (x : Word) : List Word :=
  unionDepAux dep x (x.length + 1)

/-- Membership characterization of `unionDepAux`. -/
theorem mem_unionDepAux (dep : ℕ → DepSet) (x : Word) :
    ∀ m z, z ∈ unionDepAux dep x m ↔ ∃ k < m, z ∈ dep k x
  | 0, _ => by simp [unionDepAux]
  | m + 1, z => by
      simp only [unionDepAux, mem_mergeSortedWords, mem_unionDepAux dep x m z]
      constructor
      · rintro (⟨k, hk, hz⟩ | hz); exact ⟨k, Nat.lt_succ_of_lt hk, hz⟩; exact ⟨m, Nat.lt_succ_self m, hz⟩
      · rintro ⟨k, hk, hz⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inl ⟨k, hlt, hz⟩
        · exact Or.inr hz

/-- Strict sortedness of `unionDepAux`. -/
theorem unionDepAux_pairwise (dep : ℕ → DepSet) (x : Word)
    (hS : ∀ k, (dep k x).Pairwise (fun u v => wordToNat u < wordToNat v)) :
    ∀ m, (unionDepAux dep x m).Pairwise (fun u v => wordToNat u < wordToNat v)
  | 0 => List.Pairwise.nil
  | m + 1 => mergeSortedWords_pairwise _ _ (unionDepAux_pairwise dep x hS m) (hS m)

/-- Length bound on `unionDepAux`. -/
theorem unionDepAux_length_le (dep : ℕ → DepSet) (x : Word) (B : ℕ) :
    ∀ m, (∀ k < m, (dep k x).length ≤ B) → (unionDepAux dep x m).length ≤ m * B
  | 0, _ => by simp [unionDepAux]
  | m + 1, hB => by
      have ih := unionDepAux_length_le dep x B m (fun k hk => hB k (Nat.lt_succ_of_lt hk))
      have hm := hB m (Nat.lt_succ_self m)
      have hle := mergeSortedWords_length_le (unionDepAux dep x m) (dep m x)
      simp only [unionDepAux]; nlinarith

/-- **Constructive `P`-Union Closure (`hasPMeasureZero_constructive_iUnion`):**
For every `UniformPTimeMartingaleFamily` `F`, the countable union `⋃ i, {L | Succeeds (F.d i) L}`
has `P`-measure zero. -/
theorem hasPMeasureZero_constructive_iUnion (F : UniformPTimeMartingaleFamily) :
    HasPMeasureZero (⋃ i : ℕ, {L : Lang | Succeeds (F.d i) L}) := by
  have hvalidDep : ValidDepSet (unionDep F.dep) := by
    refine ⟨fun x y hy => ?_, fun x y hxy z hz => ?_,
      fun x => unionDepAux_pairwise F.dep x (fun k => (F.validDep k).sorted x) (x.length + 1),
      ?_, ?_⟩
    · rw [unionDep, mem_unionDepAux] at hy; rcases hy with ⟨k, _, hk⟩
      exact (F.validDep k).strict_earlier x y hk
    · rw [unionDep, mem_unionDepAux] at hz ⊢; rcases hz with ⟨k, hk, hkz⟩
      have := length_le_of_wordToNat_le hxy
      exact ⟨k, by omega, (F.validDep k).prefix_mono x y hxy z hkz⟩
    · refine ⟨F.cCard * 2 ^ F.kCard, F.kCard + 1, fun x => ?_⟩
      have hB : ∀ k < x.length + 1, (F.dep k x).length ≤ F.cCard * (2 * (x.length + 1)) ^ F.kCard :=
        fun k hk => le_trans (F.card_bound k x)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hle := unionDepAux_length_le F.dep x _ (x.length + 1) hB
      unfold unionDep
      calc _ ≤ (x.length + 1) * (F.cCard * (2 ^ F.kCard * (x.length + 1) ^ F.kCard)) := by
              simpa [Nat.mul_pow] using hle
        _ = F.cCard * 2 ^ F.kCard * (x.length + 1) ^ (F.kCard + 1) := by rw [pow_succ]; ring
    · let stepD : WordProg :=
        .letIn (.prim .fst (.var 0))
          (.mkPair (.prim .consFalse (.var 0))
            (.prim .mergeWordLists
              (.mkPair (.prim .snd (.var 1)) (.call (.mkPair (.var 0) (.var 2)) F.pDep))))
      let pU : WordProg :=
        .prim .snd (.repeatW (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 0)))
          (.mkPair (.constVal (.word [])) (.constVal .nil))) stepD)
      set K := max F.kDep (F.kCard + 2) + 2
      set C := 40 * (F.cDep * 2 ^ F.kDep + F.cCard * 2 ^ F.kCard + 4) + 120
      refine ⟨pU, C, K, by simp [pU, stepD, WordProg.isOracleFree, F.pDep_oracleFree], fun x => ?_⟩
      set n := x.length + 1
      set Bcard := F.cCard * (2 * n) ^ F.kCard
      set Bstep := F.cDep * (2 * n) ^ F.kDep + 8 * (n * Bcard * (n + 1) + n + 4) + 60
      have hcnt : RunsIn emptyOracle [.word x]
          (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 0)))
            (.mkPair (.constVal (.word [])) (.constVal .nil)))
          (4 * n + 20) (.pair (.word (zerosWord n)) (.pair (.word []) .nil)) [] := by
        have h1 := runsIn_prim (op := .consFalse) (runsIn_prim (op := .wordLenUnary)
          (runsIn_var emptyOracle [.word x] 0))
        have h2 := runsIn_mkPair (runsIn_const emptyOracle [.word x] (.word []))
          (runsIn_const emptyOracle [.word x] .nil)
        have h3 := runsIn_mkPair h1 h2
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          evalPrim, valToWord, List.append_nil] at h3
        have hzw : false :: zerosWord x.length = zerosWord n := rfl
        rw [hzw] at h3
        refine runsIn_mono h3 ?_
        simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_cons,
          List.length_replicate, List.length_nil]; omega
      have hstep : ∀ j acc, j < n →
          acc = .pair (.word (zerosWord j)) (encodeWordList (unionDepAux F.dep x j)) →
          ∃ acc' tr', RunsIn emptyOracle (acc :: [.word x]) stepD Bstep acc' tr' ∧
            acc' = .pair (.word (zerosWord (j + 1))) (encodeWordList (unionDepAux F.dep x (j + 1))) ∧
            ∀ q ∈ tr', False := by
        intro j acc hj hacc; subst hacc
        set ws := unionDepAux F.dep x j; set wk := F.dep j x
        have hsz_ws : valSize (encodeWordList ws) ≤ n * Bcard * (n + 1) + 1 := by
          have h1 := valSize_encodeWordList_le ws x.length (fun w hw => by
            rw [mem_unionDepAux] at hw; rcases hw with ⟨k, _, hkw⟩
            exact length_le_of_wordToNat_le (Nat.le_of_lt ((F.validDep k).strict_earlier x w hkw)))
          have h2 : ws.length ≤ n * Bcard := le_trans (unionDepAux_length_le F.dep x Bcard j
            (fun k hk => le_trans (F.card_bound k x)
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
            (Nat.mul_le_mul_right _ (by omega))
          have hxn : x.length + 2 = n + 1 := by omega
          rw [hxn] at h1; nlinarith
        have hsz_wk : valSize (encodeWordList wk) ≤ Bcard * (n + 1) + 1 := by
          have h1 := valSize_encodeWordList_le wk x.length (fun w hw =>
            length_le_of_wordToNat_le (Nat.le_of_lt ((F.validDep j).strict_earlier x w hw)))
          have h2 : wk.length ≤ Bcard := le_trans (F.card_bound j x)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : j + x.length + 1 ≤ 2 * n) _))
          have hxn : x.length + 2 = n + 1 := by omega
          rw [hxn] at h1; nlinarith
        have hsz_m : valSize (encodeWordList (mergeSortedWords ws wk)) ≤ n * Bcard * (n + 1) + 1 := by
          have hlen : (mergeSortedWords ws wk).length ≤ n * Bcard := by
            have hm := mergeSortedWords_length_le ws wk
            have hws : ws.length ≤ j * Bcard := unionDepAux_length_le F.dep x Bcard j (fun k hk =>
              le_trans (F.card_bound k x)
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : k + x.length + 1 ≤ 2 * n) _)))
            have hwk : wk.length ≤ Bcard := le_trans (F.card_bound j x)
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : j + x.length + 1 ≤ 2 * n) _))
            have hjb : (j + 1) * Bcard ≤ n * Bcard := Nat.mul_le_mul_right _ (by omega)
            have hadd : j * Bcard + Bcard = (j + 1) * Bcard := by ring
            omega
          have h1 := valSize_encodeWordList_le (mergeSortedWords ws wk) x.length (fun w hw => by
            rw [mem_mergeSortedWords] at hw
            rcases hw with hw | hw
            · rw [mem_unionDepAux] at hw; rcases hw with ⟨k, _, hkw⟩
              exact length_le_of_wordToNat_le (Nat.le_of_lt ((F.validDep k).strict_earlier x w hkw))
            · exact length_le_of_wordToNat_le (Nat.le_of_lt ((F.validDep j).strict_earlier x w hw)))
          have hxn : x.length + 2 = n + 1 := by omega
          rw [hxn] at h1; nlinarith
        have hfst := runsIn_prim (op := .fst) (runsIn_var emptyOracle
          [.pair (.word (zerosWord j)) (encodeWordList ws), .word x] 0)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          evalPrim] at hfst
        set env1 : List Val := [.word (zerosWord j),
          .pair (.word (zerosWord j)) (encodeWordList ws), .word x]
        have hcf := runsIn_prim (op := .consFalse) (runsIn_var emptyOracle env1 0)
        have hsnd := runsIn_prim (op := .snd) (runsIn_var emptyOracle env1 1)
        rcases F.pDep_spec j x with ⟨rd, hrd⟩
        have hcall := runsIn_call (runsIn_mkPair (runsIn_var emptyOracle env1 0)
          (runsIn_var emptyOracle env1 2)) (runsIn_of_eval hrd)
        have hmrg := runsIn_prim (op := .mergeWordLists) (runsIn_mkPair hsnd hcall)
        have hbody := runsIn_mkPair hcf hmrg
        have hfull := runsIn_letIn hfst hbody
        simp only [env1, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, evalPrim, valToWord, decodeWordList_encodeWordList, List.append_nil] at hfull
        have hzw : false :: zerosWord j = zerosWord (j + 1) := rfl
        rw [hzw] at hfull
        refine ⟨_, [], runsIn_mono hfull ?_, rfl, fun _ h => by cases h⟩
        have hTd : F.cDep * (j + x.length + 1) ^ F.kDep ≤ F.cDep * (2 * n) ^ F.kDep :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        simp only [primCost, evalPrim, valToWord, decodeWordList_encodeWordList,
          valSize, zerosWord, List.length_cons, List.length_replicate]
        have hbn : Bcard * (n + 1) ≤ n * Bcard * (n + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
        dsimp only [wk, Bstep] at hsz_wk hsz_m ⊢; omega
      rcases runsIn_repeatW (fun j acc => acc = .pair (.word (zerosWord j))
        (encodeWordList (unionDepAux F.dep x j))) (fun _ => False) hcnt rfl
        (by simpa [zerosWord] using hstep) with ⟨acc, tr', hrep, hacc, htrFalse⟩
      have htr : tr' = [] := by
        cases tr' with | nil => rfl | cons q _ => exact False.elim (htrFalse q (List.mem_cons_self ..))
      subst htr; subst hacc
      simp only [zerosWord, List.length_replicate, List.nil_append] at hrep
      have hsnd := runsIn_prim (op := .snd) hrep
      simp only [evalPrim] at hsnd
      have hszU : valSize (encodeWordList (unionDep F.dep x)) ≤ n * Bcard * (n + 1) + 1 := by
        have h1 := valSize_encodeWordList_le (unionDep F.dep x) x.length (fun w hw => by
          rw [unionDep, mem_unionDepAux] at hw; rcases hw with ⟨k, _, hkw⟩
          exact length_le_of_wordToNat_le (Nat.le_of_lt ((F.validDep k).strict_earlier x w hkw)))
        have hlen := unionDepAux_length_le F.dep x Bcard n (fun k hk =>
          le_trans (F.card_bound k x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
        change valSize (encodeWordList (unionDepAux F.dep x n)) ≤ _
        change valSize (encodeWordList (unionDepAux F.dep x n)) ≤
          (unionDepAux F.dep x n).length * (n + 1) + 1 at h1
        nlinarith
      have hB : 4 * n + 20 + n * (Bstep + 1) + 2 +
          primCost .snd (.pair (.word (zerosWord n)) (encodeWordList (unionDepAux F.dep x n))) + 1 ≤
          C * n ^ K := by
        have h1 : (2 * n) ^ F.kDep ≤ 2 ^ F.kDep * n ^ (K - 1) := by
          rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        have h2 : (2 * n) ^ F.kCard * (n * (n + 1)) ≤ 2 ^ (F.kCard + 1) * n ^ (K - 1) := by
          rw [Nat.mul_pow, pow_succ]
          have hn2 : n ^ F.kCard * (n * (n + 1)) ≤ 2 * n ^ (K - 1) := by
            have hp : n ^ F.kCard * (2 * (n * n)) = 2 * n ^ (F.kCard + 2) := by
              rw [pow_succ, pow_succ]; ring
            have hle := Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : F.kCard + 2 ≤ K - 1)
            have hnn : n * (n + 1) ≤ 2 * (n * n) := by nlinarith
            calc n ^ F.kCard * (n * (n + 1)) ≤ n ^ F.kCard * (2 * (n * n)) :=
                  Nat.mul_le_mul_left _ hnn
              _ = 2 * n ^ (F.kCard + 2) := hp
              _ ≤ 2 * n ^ (K - 1) := Nat.mul_le_mul_left _ hle
          have := Nat.mul_le_mul_left (2 ^ F.kCard) hn2; linarith
        have h1n : n ^ (K - 1) * n = n ^ K := by rw [← pow_succ, show K - 1 + 1 = K by omega]
        have hB1 : n * (F.cDep * (2 * n) ^ F.kDep) ≤ F.cDep * 2 ^ F.kDep * n ^ K := by
          calc _ = F.cDep * ((2 * n) ^ F.kDep * n) := by ring
            _ ≤ F.cDep * (2 ^ F.kDep * n ^ (K - 1) * n) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
            _ = F.cDep * 2 ^ F.kDep * (n ^ (K - 1) * n) := by ring
            _ = _ := by rw [h1n]
        have hB2 : n * (n * Bcard * (n + 1)) ≤ 2 * (F.cCard * 2 ^ F.kCard) * n ^ K := by
          calc _ = F.cCard * ((2 * n) ^ F.kCard * (n * (n + 1)) * n) := by dsimp only [Bcard]; ring
            _ ≤ F.cCard * (2 ^ (F.kCard + 1) * n ^ (K - 1) * n) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
            _ = 2 * (F.cCard * 2 ^ F.kCard) * (n ^ (K - 1) * n) := by rw [pow_succ]; ring
            _ = _ := by rw [h1n]
        have hn2 : n * n ≤ n ^ K := by
          rw [show n * n = n ^ 2 by ring]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have hn1 : 1 ≤ n ^ K := Nat.one_le_pow _ _ (by omega)
        have hnle : n ≤ n ^ K := by
          simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : 1 ≤ K)
        have hnb : n * Bcard * (n + 1) ≤ n * (n * Bcard * (n + 1)) := Nat.le_mul_of_pos_left _ (by omega)
        have hCeq : C * n ^ K = 40 * (F.cDep * 2 ^ F.kDep * n ^ K) +
            40 * (F.cCard * 2 ^ F.kCard * n ^ K) + 280 * n ^ K := by dsimp only [C]; ring
        have hB2' : n * (n * Bcard * (n + 1)) ≤ 2 * (F.cCard * 2 ^ F.kCard * n ^ K) := by
          linarith [show 2 * (F.cCard * 2 ^ F.kCard) * n ^ K = 2 * (F.cCard * 2 ^ F.kCard * n ^ K) by ring]
        simp only [primCost, evalPrim, Bstep]
        have hszU' : valSize (encodeWordList (unionDepAux F.dep x n)) ≤ n * Bcard * (n + 1) + 1 := hszU
        have hexp : n * (F.cDep * (2 * n) ^ F.kDep + 8 * (n * Bcard * (n + 1) + n + 4) + 60 + 1) =
            n * (F.cDep * (2 * n) ^ F.kDep) + 8 * (n * (n * Bcard * (n + 1))) + 8 * (n * n) + 93 * n := by
          ring
        rw [hexp, hCeq]; omega
      exact (runsIn_mono hsnd hB).eval
  -- Now construct the polynomial-time martingale program for `unionRatMartingale F.d`
  let stepM : WordProg :=
    .letIn (.prim .fst (.var 0))
      (.letIn (.prim .ratMul (.mkPair (.constVal (.rat (1 / 2))) (.prim .fst (.prim .snd (.var 1)))))
        (.letIn
          (.ite (.prim .ltWord (.mkPair (.var 1) (.var 3)))
            (.letIn (.call (.mkPair (.var 1) (.var 1)) F.pMart)
              (.ite (.prim .eqVal (.mkPair (.var 0) (.constVal (.rat 0))))
                (.constVal (.rat 1))
                (.prim .ratDiv (.mkPair (.call (.mkPair (.var 2) (.var 4)) F.pMart) (.var 0)))))
            (.constVal (.rat 1)))
          (.mkPair (.prim .consFalse (.var 2))
            (.mkPair (.var 1)
              (.prim .ratAdd (.mkPair (.prim .snd (.prim .snd (.var 3)))
                (.prim .ratMul (.mkPair (.var 1) (.var 0)))))))))
  let progU : WordProg :=
    .letIn (.repeatW (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 0)))
        (.mkPair (.constVal (.word [])) (.mkPair (.constVal (.rat 1)) (.constVal (.rat 0))))) stepM)
      (.prim .ratAdd (.mkPair (.prim .snd (.prim .snd (.var 0))) (.prim .fst (.prim .snd (.var 0)))))
  set Km := F.kMart + 3
  set Cm := 100 * (F.cMart * 2 ^ F.kMart + 4) + 2000
  refine ⟨⟨unionRatMartingale F.d, isMartingale_unionRatMartingale F.isMart,
    unionDep F.dep, hvalidDep, progU, Cm, Km, fun L x => ?_⟩, fun L hL => ?_⟩
  · set n := x.length + 1
    set w := charPrefix L (wordToNat x)
    set S : ℕ → ℚ := fun m =>
      ∑ j ∈ Finset.range m, ((1 / 2 : ℚ) ^ (j + 1)) * delayUnitMartingale j (F.d j) w
    set Bm := 3 * n + F.cMart * (2 * n) ^ F.kMart + 4
    have hml_term : ∀ j < n, ratMaxLog (delayUnitMartingale j (F.d j) w) ≤ 2 * Bm + 2 := by
      intro j hj
      unfold delayUnitMartingale
      have hml1 : ratMaxLog (1 : ℚ) = 1 := by simp [ratMaxLog]; decide
      split
      · omega
      · split
        · omega
        · rcases F.pMart_spec L j x with ⟨_, _, hevx, _⟩
          rcases F.pMart_spec L j (zerosWord j) with ⟨_, _, hevc, _⟩
          have hszx := evalProg_valSize_le hevx
          have hszc := evalProg_valSize_le hevc
          have hzj : (zerosWord j).length = j := List.length_replicate
          simp only [valSize, maxEnvSize, hzj] at hszx hszc
          have hTx : F.cMart * (j + x.length + 1) ^ F.kMart ≤ F.cMart * (2 * n) ^ F.kMart :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          have hTc : F.cMart * (j + j + 1) ^ F.kMart ≤ F.cMart * (2 * n) ^ F.kMart :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          have htake : w.take (2 ^ j - 1) = charPrefix L (wordToNat (zerosWord j)) := by
            rw [wordToNat_zerosWord]
            have hle : 2 ^ j - 1 ≤ wordToNat x := by
              have hlen : ¬ w.length ≤ 2 ^ j - 1 := by assumption
              simp only [w, charPrefix_length] at hlen; omega
            exact charPrefix_take L hle
          rw [htake]
          have hm1 := ratMaxLog_div_le (F.d j w) (F.d j (charPrefix L (wordToNat (zerosWord j))))
          have hm2 := ratMaxLog_le_ratSize (F.d j w)
          have hm3 := ratMaxLog_le_ratSize (F.d j (charPrefix L (wordToNat (zerosWord j))))
          have hszx' : ratSize (F.d j w) ≤ Bm := by
            change ratSize (F.d j w) ≤ _ at hszx; dsimp only [Bm]; omega
          have hszc' : ratSize (F.d j (charPrefix L (wordToNat (zerosWord j)))) ≤ Bm := by
            dsimp only [Bm]; omega
          omega
    have hml_S : ∀ m ≤ n, ratMaxLog (S m) ≤ m * (2 * Bm + n + 8) + 1 := by
      intro m hm; induction m with
      | zero => simp [S, ratMaxLog]; decide
      | succ t iht =>
          have ih := iht (by omega)
          rw [show S (t + 1) = S t + ((1 / 2 : ℚ) ^ (t + 1)) * delayUnitMartingale t (F.d t) w by
            simp [S, Finset.sum_range_succ]]
          have h1 := ratMaxLog_add_le (S t) (((1 / 2 : ℚ) ^ (t + 1)) * delayUnitMartingale t (F.d t) w)
          have h2 := ratMaxLog_mul_le ((1 / 2 : ℚ) ^ (t + 1)) (delayUnitMartingale t (F.d t) w)
          have h3 := ratMaxLog_half_pow (t + 1)
          have h4 := hml_term t (by omega)
          have : (t + 1) * (2 * Bm + n + 8) = t * (2 * Bm + n + 8) + (2 * Bm + n + 8) := by ring
          omega
    set Bstep := 2 * F.cMart * (2 * n) ^ F.kMart + 16 * (n * (2 * Bm + n + 8) + 2 * Bm + 2 * n) + 180
    have hcnt : RunsIn L [.word x]
        (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 0)))
          (.mkPair (.constVal (.word [])) (.mkPair (.constVal (.rat 1)) (.constVal (.rat 0)))))
        (4 * n + 80) (.pair (.word (zerosWord n)) (.pair (.word []) (.pair (.rat 1) (.rat 0)))) [] := by
      have h1 := runsIn_prim (op := .consFalse) (runsIn_prim (op := .wordLenUnary) (runsIn_var L [.word x] 0))
      have h2 := runsIn_mkPair (runsIn_const L [.word x] (.word []))
        (runsIn_mkPair (runsIn_const L [.word x] (.rat 1)) (runsIn_const L [.word x] (.rat 0)))
      have h3 := runsIn_mkPair h1 h2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        evalPrim, valToWord, List.append_nil] at h3
      have hzw : false :: zerosWord x.length = zerosWord n := rfl
      rw [hzw] at h3
      refine runsIn_mono h3 ?_
      have hsz1 : ratSize 1 ≤ 4 := le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
      have hsz0 : ratSize 0 ≤ 4 := le_trans (ratSize_le_ratMaxLog 0) (by simp [ratMaxLog]; decide)
      simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_cons,
        List.length_replicate, List.length_nil]; omega
    have hstep : ∀ j acc, j < n →
        acc = .pair (.word (zerosWord j)) (.pair (.rat ((1 / 2 : ℚ) ^ j)) (.rat (S j))) →
        ∃ acc' tr', RunsIn L (acc :: [.word x]) stepM Bstep acc' tr' ∧
          acc' = .pair (.word (zerosWord (j + 1))) (.pair (.rat ((1 / 2 : ℚ) ^ (j + 1))) (.rat (S (j + 1)))) ∧
          ∀ q ∈ tr', q ∈ unionDep F.dep x := by
      intro j acc hj hacc; subst hacc
      have hmlHalf : ratMaxLog (1 / 2 : ℚ) ≤ 2 := by simpa using ratMaxLog_half_pow 1
      have hszHalf : ratSize (1 / 2 : ℚ) ≤ 6 := le_trans (ratSize_le_ratMaxLog _) (by omega)
      have hsz1 : ratSize 1 ≤ 4 := le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
      have hsz0 : ratSize 0 ≤ 4 := le_trans (ratSize_le_ratMaxLog 0) (by simp [ratMaxLog]; decide)
      have hszPj : ratSize ((1 / 2 : ℚ) ^ j) ≤ 2 * n + 4 :=
        le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_half_pow j; omega)
      have hszPj1 : ratSize ((1 / 2 : ℚ) ^ (j + 1)) ≤ 2 * n + 4 :=
        le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_half_pow (j + 1); omega)
      have hszSj : ratSize (S j) ≤ 2 * n * (2 * Bm + n + 8) + 4 :=
        le_trans (ratSize_le_ratMaxLog _) (by have := hml_S j (by omega); nlinarith)
      have hszSj1 : ratSize (S (j + 1)) ≤ 2 * n * (2 * Bm + n + 8) + 4 :=
        le_trans (ratSize_le_ratMaxLog _) (by have := hml_S (j + 1) (by omega); nlinarith)
      have hszT : ratSize (delayUnitMartingale j (F.d j) w) ≤ 4 * Bm + 6 :=
        le_trans (ratSize_le_ratMaxLog _) (by have := hml_term j hj; omega)
      have hszPT : ratSize (((1 / 2 : ℚ) ^ (j + 1)) * delayUnitMartingale j (F.d j) w) ≤
          4 * Bm + 2 * n + 14 := by
        have := ratSize_le_ratMaxLog (((1 / 2 : ℚ) ^ (j + 1)) * delayUnitMartingale j (F.d j) w)
        have := ratMaxLog_mul_le ((1 / 2 : ℚ) ^ (j + 1)) (delayUnitMartingale j (F.d j) w)
        have := ratMaxLog_half_pow (j + 1); have := hml_term j hj; omega
      have hfst := runsIn_prim (op := .fst) (runsIn_var L
        [.pair (.word (zerosWord j)) (.pair (.rat ((1 / 2 : ℚ) ^ j)) (.rat (S j))), .word x] 0)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        evalPrim] at hfst
      set env1 : List Val := [.word (zerosWord j),
        .pair (.word (zerosWord j)) (.pair (.rat ((1 / 2 : ℚ) ^ j)) (.rat (S j))), .word x]
      have hp2 := runsIn_prim (op := .ratMul) (runsIn_mkPair (runsIn_const L env1 (.rat (1 / 2)))
        (runsIn_prim (op := .fst) (runsIn_prim (op := .snd) (runsIn_var L env1 1))))
      have hp2eq : (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ j = (1 / 2 : ℚ) ^ (j + 1) := by rw [pow_succ']
      set env2 : List Val := .rat ((1 / 2 : ℚ) ^ (j + 1)) :: env1
      have hlt' := runsIn_prim (op := .ltWord) (runsIn_mkPair (runsIn_var L env2 1) (runsIn_var L env2 3))
      have hlt : RunsIn L env2 (.prim .ltWord (.mkPair (.var 1) (.var 3)))
          (1 + 1 + valSize (.pair (.word (zerosWord j)) (.word x)) + 1 +
            primCost .ltWord (.pair (.word (zerosWord j)) (.word x)) + 1)
          (boolVal (decide (wordToNat (zerosWord j) < wordToNat x))) [] := by
        simpa only [env2, env1, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, evalPrim, valToWord, List.append_nil] using hlt'
      have hterm : ∃ trT, RunsIn L env2
          (.ite (.prim .ltWord (.mkPair (.var 1) (.var 3)))
            (.letIn (.call (.mkPair (.var 1) (.var 1)) F.pMart)
              (.ite (.prim .eqVal (.mkPair (.var 0) (.constVal (.rat 0))))
                (.constVal (.rat 1))
                (.prim .ratDiv (.mkPair (.call (.mkPair (.var 2) (.var 4)) F.pMart) (.var 0)))))
            (.constVal (.rat 1)))
          (2 * F.cMart * (2 * n) ^ F.kMart + 8 * Bm + 6 * n + 80)
          (.rat (delayUnitMartingale j (F.d j) w)) trT ∧
          ∀ q ∈ trT, q ∈ unionDep F.dep x := by
        by_cases hcmp : wordToNat (zerosWord j) < wordToNat x
        · have hnotle : ¬ w.length ≤ 2 ^ j - 1 := by
            simp only [w, charPrefix_length]; rw [wordToNat_zerosWord] at hcmp; omega
          have htake : w.take (2 ^ j - 1) = charPrefix L (wordToNat (zerosWord j)) := by
            rw [wordToNat_zerosWord]; exact charPrefix_take L (by rw [wordToNat_zerosWord] at hcmp; omega)
          rcases F.pMart_spec L j (zerosWord j) with ⟨trc, rc, hevc, htrc⟩
          rcases F.pMart_spec L j x with ⟨trx, rx, hevx, htrx⟩
          set dc := F.d j (charPrefix L (wordToNat (zerosWord j)))
          set dx := F.d j w
          have hszc : ratSize dc ≤ Bm := by
            have h := evalProg_valSize_le hevc; simp only [valSize, maxEnvSize, zerosWord, List.length_replicate] at h
            have hTc : F.cMart * (j + j + 1) ^ F.kMart ≤ F.cMart * (2 * n) ^ F.kMart :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
            omega
          have hszx : ratSize dx ≤ Bm := by
            have h := evalProg_valSize_le hevx; simp only [valSize, maxEnvSize, zerosWord, List.length_replicate] at h
            have hTx : F.cMart * (j + x.length + 1) ^ F.kMart ≤ F.cMart * (2 * n) ^ F.kMart :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
            omega
          have hcallC' := runsIn_call (runsIn_mkPair (runsIn_var L env2 1) (runsIn_var L env2 1))
            (runsIn_of_eval hevc)
          have hcallC : RunsIn L env2 (.call (.mkPair (.var 1) (.var 1)) F.pMart)
              (1 + 1 + valSize (.pair (.word (zerosWord j)) (.word (zerosWord j))) + 1 +
                F.cMart * (j + (zerosWord j).length + 1) ^ F.kMart + 1) (.rat dc) trc := by
            simpa only [env2, env1, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, List.nil_append, List.append_nil] using hcallC'
          set env3 : List Val := .rat dc :: env2
          have heq0' := runsIn_prim (op := .eqVal) (runsIn_mkPair (runsIn_var L env3 0)
            (runsIn_const L env3 (.rat 0)))
          have heq0 : RunsIn L env3 (.prim .eqVal (.mkPair (.var 0) (.constVal (.rat 0))))
              (1 + (valSize (.rat 0) + 1) + valSize (.pair (.rat dc) (.rat 0)) + 1 +
                primCost .eqVal (.pair (.rat dc) (.rat 0)) + 1)
              (boolVal (decide (Val.rat dc = Val.rat 0))) [] := by
            simpa only [env3, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
              evalPrim, List.append_nil] using heq0'
          have hTc : F.cMart * (j + j + 1) ^ F.kMart ≤ F.cMart * (2 * n) ^ F.kMart :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          have hTx : F.cMart * (j + x.length + 1) ^ F.kMart ≤ F.cMart * (2 * n) ^ F.kMart :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          by_cases hdc0 : dc = 0
          · have hdel : delayUnitMartingale j (F.d j) w = 1 := by
              simp [delayUnitMartingale, hnotle, htake, dc, hdc0]
            have hbr : RunsIn L env3
                (if valIsTrue (boolVal (decide (Val.rat dc = Val.rat 0))) then .constVal (.rat 1)
                 else .prim .ratDiv (.mkPair (.call (.mkPair (.var 2) (.var 4)) F.pMart) (.var 0)))
                (valSize (.rat 1) + 1) (.rat 1) [] := by
              simp only [hdc0, decide_true, valIsTrue_boolVal, ↓reduceIte]
              exact runsIn_const L env3 (.rat 1)
            have hite2 := runsIn_ite heq0 hbr
            have hlet3 := runsIn_letIn hcallC hite2
            have hite1 := runsIn_ite (e := .constVal (.rat 1)) hlt (by
              simp only [hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]; exact hlet3)
            refine ⟨[] ++ (trc ++ ([] ++ [])), runsIn_mono (by rw [hdel]; exact hite1) ?_, fun q hq => ?_⟩
            · simp only [primCost, evalPrim, valToWord, hcmp, hdc0, decide_true, boolVal, ↓reduceIte]
              simp only [valSize, zerosWord, List.length_replicate, List.length_singleton]; omega
            · simp only [List.nil_append, List.append_nil] at hq
              rw [unionDep, mem_unionDepAux]
              exact ⟨j, hj, (F.validDep j).prefix_mono x (zerosWord j) (Nat.le_of_lt hcmp) q (htrc q hq)⟩
          · have hdel : delayUnitMartingale j (F.d j) w = dx / dc := by
              simp [delayUnitMartingale, hnotle, htake, dc, dx, hdc0]
            have hcallX' := runsIn_call (runsIn_mkPair (runsIn_var L env3 2) (runsIn_var L env3 4))
              (runsIn_of_eval hevx)
            have hdiv' := runsIn_prim (op := .ratDiv) (runsIn_mkPair hcallX' (runsIn_var L env3 0))
            have hne : Val.rat dc ≠ Val.rat 0 := fun h => hdc0 (Val.rat.inj h)
            have hdiv : RunsIn L env3
                (.prim .ratDiv (.mkPair (.call (.mkPair (.var 2) (.var 4)) F.pMart) (.var 0)))
                (1 + 1 + valSize (.pair (.word (zerosWord j)) (.word x)) + 1 +
                  F.cMart * (j + x.length + 1) ^ F.kMart + 1 + 1 +
                  valSize (.pair (.rat dx) (.rat dc)) + 1 +
                  primCost .ratDiv (.pair (.rat dx) (.rat dc)) + 1)
                (.rat (dx / dc)) trx := by
              simpa only [env3, env2, env1, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, evalPrim, valToRat, List.nil_append,
                List.append_nil] using hdiv'
            have hbr : RunsIn L env3
                (if valIsTrue (boolVal (decide (Val.rat dc = Val.rat 0))) then .constVal (.rat 1)
                 else .prim .ratDiv (.mkPair (.call (.mkPair (.var 2) (.var 4)) F.pMart) (.var 0)))
                (1 + 1 + valSize (.pair (.word (zerosWord j)) (.word x)) + 1 +
                  F.cMart * (j + x.length + 1) ^ F.kMart + 1 + 1 +
                  valSize (.pair (.rat dx) (.rat dc)) + 1 +
                  primCost .ratDiv (.pair (.rat dx) (.rat dc)) + 1)
                (.rat (dx / dc)) trx := by
              simp only [decide_eq_false hne, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
              exact hdiv
            have hite2 := runsIn_ite heq0 hbr
            have hlet3 := runsIn_letIn hcallC hite2
            have hite1 := runsIn_ite (e := .constVal (.rat 1)) hlt (by
              simp only [hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]; exact hlet3)
            refine ⟨[] ++ (trc ++ ([] ++ trx)), runsIn_mono (by rw [hdel]; exact hite1) ?_, fun q hq => ?_⟩
            · have hpc1 := (primCost_bool_le (.pair (.word (zerosWord j)) (.word x))).1
              have hpc2 := (primCost_bool_le (.pair (.rat dc) (.rat 0))).2.2.1
              have hpc3 : primCost .ratDiv (.pair (.rat dx) (.rat dc)) = ratSize (dx / dc) := by
                simp [primCost, evalPrim, valToRat, valSize]
              have h2c : 2 * F.cMart * (2 * n) ^ F.kMart =
                  F.cMart * (2 * n) ^ F.kMart + F.cMart * (2 * n) ^ F.kMart := by ring
              rw [hpc3]; simp only [valSize, zerosWord, List.length_replicate, hdel] at hpc1 hszT ⊢
              omega
            · simp only [List.nil_append, List.mem_append] at hq
              rw [unionDep, mem_unionDepAux]
              rcases hq with hq | hq
              · exact ⟨j, hj, (F.validDep j).prefix_mono x (zerosWord j) (Nat.le_of_lt hcmp) q (htrc q hq)⟩
              · exact ⟨j, hj, htrx q hq⟩
        · have hle : w.length ≤ 2 ^ j - 1 := by
            simp only [w, charPrefix_length]; rw [wordToNat_zerosWord] at hcmp; omega
          have hdel : delayUnitMartingale j (F.d j) w = 1 := by simp [delayUnitMartingale, hle]
          have hite1 := runsIn_ite
            (t := .letIn (.call (.mkPair (.var 1) (.var 1)) F.pMart)
              (.ite (.prim .eqVal (.mkPair (.var 0) (.constVal (.rat 0))))
                (.constVal (.rat 1))
                (.prim .ratDiv (.mkPair (.call (.mkPair (.var 2) (.var 4)) F.pMart) (.var 0)))))
            hlt (by
              simp only [decide_eq_false hcmp, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
              exact runsIn_const L env2 (.rat 1))
          refine ⟨[] ++ [], runsIn_mono (by rw [hdel]; exact hite1) ?_, fun q h => by simp at h⟩
          have hpc1 := (primCost_bool_le (.pair (.word (zerosWord j)) (.word x))).1
          simp only [valSize, zerosWord, List.length_replicate] at hpc1 ⊢; omega
      rcases hterm with ⟨trT, hrunT, htrT⟩
      set env3 : List Val := .rat (delayUnitMartingale j (F.d j) w) :: env2
      have hcf := runsIn_prim (op := .consFalse) (runsIn_var L env3 2)
      have hmul := runsIn_prim (op := .ratMul) (runsIn_mkPair (runsIn_var L env3 1) (runsIn_var L env3 0))
      have hadd := runsIn_prim (op := .ratAdd) (runsIn_mkPair
        (runsIn_prim (op := .snd) (runsIn_prim (op := .snd) (runsIn_var L env3 3))) hmul)
      have hout' := runsIn_mkPair hcf (runsIn_mkPair (runsIn_var L env3 1) hadd)
      have hzw : false :: zerosWord j = zerosWord (j + 1) := rfl
      have hSsucc : S j + (1 / 2 : ℚ) ^ (j + 1) * delayUnitMartingale j (F.d j) w = S (j + 1) := by
        simp [S, Finset.sum_range_succ]
      have hp2' : RunsIn L env1
          (.prim .ratMul (.mkPair (.constVal (.rat (1 / 2))) (.prim .fst (.prim .snd (.var 1)))))
          (valSize (.rat (1 / 2)) + 1 +
            (1 + primCost .snd (.pair (.word (zerosWord j)) (.pair (.rat ((1 / 2 : ℚ) ^ j)) (.rat (S j)))) + 1 +
              primCost .fst (.pair (.rat ((1 / 2 : ℚ) ^ j)) (.rat (S j))) + 1) +
            valSize (.pair (.rat (1 / 2)) (.rat ((1 / 2 : ℚ) ^ j))) + 1 +
            primCost .ratMul (.pair (.rat (1 / 2)) (.rat ((1 / 2 : ℚ) ^ j))) + 1)
          (.rat ((1 / 2 : ℚ) ^ (j + 1))) [] := by
        simp only [env1, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, evalPrim, valToRat, List.nil_append, hp2eq] at hp2
        exact hp2
      simp only [env3, env2, env1, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, evalPrim, valToWord, valToRat,
        List.append_nil, hzw, hSsucc] at hout'
      have hstepRun := runsIn_letIn hfst (runsIn_letIn hp2' (runsIn_letIn hrunT hout'))
      refine ⟨_, [] ++ ([] ++ (trT ++ [])), runsIn_mono hstepRun ?_, rfl, ?_⟩
      · have h2ns : 2 * n * (2 * Bm + n + 8) = 2 * (n * (2 * Bm + n + 8)) := by ring
        simp only [primCost, evalPrim, valToWord, valToRat, hp2eq, hSsucc, valSize, zerosWord,
          List.length_cons, List.length_replicate, Bstep]
        omega
      · intro q hq; simp only [List.nil_append, List.append_nil] at hq; exact htrT q hq
    rcases runsIn_repeatW
      (fun j acc => acc = .pair (.word (zerosWord j)) (.pair (.rat ((1 / 2 : ℚ) ^ j)) (.rat (S j))))
      (fun q => q ∈ unionDep F.dep x) hcnt (by simp [zerosWord, S]) (by simpa [zerosWord] using hstep)
      with ⟨acc, tr', hrep, hacc, htr'⟩
    subst hacc; simp only [zerosWord, List.length_replicate, List.nil_append] at hrep
    set envF : List Val := [.pair (.word (zerosWord n)) (.pair (.rat ((1 / 2 : ℚ) ^ n)) (.rat (S n))), .word x]
    have hfin := runsIn_prim (op := .ratAdd)
      (runsIn_mkPair (runsIn_prim (op := .snd) (runsIn_prim (op := .snd) (runsIn_var L envF 0)))
        (runsIn_prim (op := .fst) (runsIn_prim (op := .snd) (runsIn_var L envF 0))))
    simp only [envF, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      evalPrim, valToRat] at hfin
    have hprog := runsIn_letIn hrep hfin
    have hUeq : S n + (1 / 2 : ℚ) ^ n = unionRatMartingale F.d w := by
      simp [unionRatMartingale, S, w, charPrefix_length, natToWord_wordToNat, n]
    rw [hUeq] at hprog
    have hszSn : ratSize (S n) ≤ 2 * n * (2 * Bm + n + 8) + 4 :=
      le_trans (ratSize_le_ratMaxLog _) (by have := hml_S n (le_refl n); nlinarith)
    have hszPn : ratSize ((1 / 2 : ℚ) ^ n) ≤ 2 * n + 4 :=
      le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_half_pow n; omega)
    have hszFin : ratSize (unionRatMartingale F.d w) ≤ 2 * n * (2 * Bm + n + 8) + 2 * n + 14 := by
      rw [← hUeq]; have := ratSize_le_ratMaxLog (S n + (1 / 2 : ℚ) ^ n)
      have := ratMaxLog_add_le (S n) ((1 / 2 : ℚ) ^ n)
      have := hml_S n (le_refl n); have := ratMaxLog_half_pow n; nlinarith
    have hB :
        4 * n + 80 + n * (Bstep + 1) + 2 +
          (1 + primCost .snd (.pair (.word (zerosWord n)) (.pair (.rat ((1 / 2 : ℚ) ^ n)) (.rat (S n)))) + 1 +
            primCost .snd (.pair (.rat ((1 / 2 : ℚ) ^ n)) (.rat (S n))) + 1 +
          (1 + primCost .snd (.pair (.word (zerosWord n)) (.pair (.rat ((1 / 2 : ℚ) ^ n)) (.rat (S n)))) + 1 +
            primCost .fst (.pair (.rat ((1 / 2 : ℚ) ^ n)) (.rat (S n))) + 1) +
          valSize (.pair (.rat (S n)) (.rat ((1 / 2 : ℚ) ^ n))) + 1 +
          primCost .ratAdd (.pair (.rat (S n)) (.rat ((1 / 2 : ℚ) ^ n))) + 1) + 1 ≤
        Cm * n ^ Km := by
      have hpow2 : (2 * n) ^ F.kMart ≤ 2 ^ F.kMart * n ^ F.kMart := by rw [Nat.mul_pow]
      have h1 : n ^ F.kMart * n ^ 2 ≤ n ^ Km := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : n ^ 3 ≤ n ^ Km := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : n ^ 2 ≤ n ^ Km := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : n ≤ n ^ Km := by
        simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : 1 ≤ Km)
      have h5 : 1 ≤ n ^ Km := Nat.one_le_pow _ _ (by omega)
      have hMC : n * (n * (F.cMart * (2 * n) ^ F.kMart)) ≤ F.cMart * 2 ^ F.kMart * n ^ Km := by
        calc _ = F.cMart * ((2 * n) ^ F.kMart * n ^ 2) := by ring
          _ ≤ F.cMart * (2 ^ F.kMart * n ^ F.kMart * n ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow2)
          _ = F.cMart * 2 ^ F.kMart * (n ^ F.kMart * n ^ 2) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h1
      have hMC1 : n * (F.cMart * (2 * n) ^ F.kMart) ≤ F.cMart * 2 ^ F.kMart * n ^ Km :=
        le_trans (Nat.le_mul_of_pos_left _ (by omega)) hMC
      have hMC0 : F.cMart * (2 * n) ^ F.kMart ≤ F.cMart * 2 ^ F.kMart * n ^ Km :=
        le_trans (Nat.le_mul_of_pos_left _ (by omega)) hMC1
      have hCeq : Cm * n ^ Km = 100 * (F.cMart * 2 ^ F.kMart * n ^ Km) + 2400 * n ^ Km := by
        dsimp only [Cm]; ring
      have hn3 : n * (n * n) = n ^ 3 := by ring
      have hn2 : n * n = n ^ 2 := by ring
      have hsnExp : 2 * n * (2 * (3 * n + F.cMart * (2 * n) ^ F.kMart + 4) + n + 8) =
          14 * (n * n) + 4 * (n * (F.cMart * (2 * n) ^ F.kMart)) + 32 * n := by ring
      have hstepExp : n * (2 * F.cMart * (2 * n) ^ F.kMart +
          16 * (n * (2 * (3 * n + F.cMart * (2 * n) ^ F.kMart + 4) + n + 8) +
            2 * (3 * n + F.cMart * (2 * n) ^ F.kMart + 4) + 2 * n) + 180 + 1) =
          32 * (n * (n * (F.cMart * (2 * n) ^ F.kMart))) +
            34 * (n * (F.cMart * (2 * n) ^ F.kMart)) +
            112 * (n * (n * n)) + 384 * (n * n) + 309 * n := by ring
      simp only [primCost, evalPrim, valToRat, hUeq, valSize, Bstep, Bm] at hszSn hszFin ⊢
      omega
    rcases (runsIn_mono hprog hB).eval with ⟨r, hr⟩
    exact ⟨tr' ++ [], r, hr, fun q hq => by simp only [List.append_nil] at hq; exact htr' q hq⟩
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hL
    rcases hL with ⟨k, hk⟩
    exact succeeds_unionRatMartingale F.isMart hk

/-! ## Section 6: Measure Conservation (`¬ HasPMeasureZero P`, `¬ HasPMeasureZero Univ`) vs `HasEMeasureZero P` -/

/-- Greedy diagonalization prefix of length `m` against a rational martingale `d`:
at each step chooses the cheaper child bit (`true` iff `d(w ++ [true]) < d(w ++ [false])`). -/
def diagBit (d : RatMartingale) : ℕ → List Bool
  | 0 => []
  | m + 1 => let w := diagBit d m; w ++ [decide (d (w ++ [true]) < d (w ++ [false]))]

/-- `diagBit d m` has exact length `m`. -/
@[simp] theorem diagBit_length (d : RatMartingale) : ∀ m, (diagBit d m).length = m
  | 0 => rfl
  | m + 1 => by simp [diagBit, diagBit_length d m]

/-- Greedy diagonal language `diagLang d` against any rational martingale `d`. -/
def diagLang (d : RatMartingale) : Lang := fun x =>
  let w := diagBit d (wordToNat x)
  decide (d (w ++ [true]) < d (w ++ [false]))

/-- `charPrefix (diagLang d) m` agrees identically with `diagBit d m`. -/
theorem charPrefix_diagLang (d : RatMartingale) : ∀ m, charPrefix (diagLang d) m = diagBit d m
  | 0 => rfl
  | m + 1 => by
      rw [charPrefix_succ, charPrefix_diagLang d m]
      simp [diagBit, diagLang, wordToNat_natToWord]

/-- **Single-Step Capital Non-Increase (`diagLang_martingale_le_init`):**
Along `diagLang d`, any rational martingale `d` never exceeds its initial capital `d []`. -/
theorem diagLang_martingale_le_init {d : RatMartingale} (hd : IsMartingale d) :
    ∀ m, d (charPrefix (diagLang d) m) ≤ d []
  | 0 => le_refl _
  | m + 1 => by
      have ih := diagLang_martingale_le_init hd m
      rw [charPrefix_diagLang] at ih ⊢
      simp only [diagBit]
      have hfair := hd.2 (diagBit d m)
      by_cases hlt : d (diagBit d m ++ [true]) < d (diagBit d m ++ [false])
      · simp only [hlt, decide_true]; linarith
      · simp only [hlt, decide_false]; linarith

/-- **Diagonalization Non-Success (`diagLang_not_succeeds`):**
No rational martingale `d` succeeds on its own diagonal language `diagLang d`. -/
theorem diagLang_not_succeeds {d : RatMartingale} (hd : IsMartingale d) :
    ¬ Succeeds d (diagLang d) := by
  intro hS
  rcases hS (d [] + 1) with ⟨m, hm⟩
  have hle := diagLang_martingale_le_init hd m
  linarith

/-- Helper `WordProg` computing `zerosWord (c * (|x| + 2) ^ k)` from `[.word x]`. -/
def unaryPowProg (c : ℕ) : ℕ → WordProg
  | 0 => .constVal (.word (zerosWord c))
  | k + 1 =>
      .letIn (unaryPowProg c k)
        (.repeatW (.mkPair (.prim .consFalse (.prim .consFalse (.prim .wordLenUnary (.var 1))))
          (.constVal (.word [])))
          (.prim .concatWord (.mkPair (.var 0) (.var 1))))

/-- `unaryPowProg c k` is oracle-free. -/
theorem unaryPowProg_isOracleFree (c : ℕ) : ∀ k, (unaryPowProg c k).isOracleFree = true
  | 0 => rfl
  | k + 1 => by simp [unaryPowProg, WordProg.isOracleFree, unaryPowProg_isOracleFree c k]

/-- Polynomial bit-cost correctness of `unaryPowProg c k` on `[.word x]`. -/
theorem runsIn_unaryPowProg (c : ℕ) : ∀ k (x : Word),
    ∃ B, B ≤ (c + 1) * (40 * (k + 1)) * (x.length + 2) ^ (k + 1) + 20 ∧
      RunsIn emptyOracle [.word x] (unaryPowProg c k) B (.word (zerosWord (c * (x.length + 2) ^ k))) []
  | 0, x => by
      refine ⟨c + 2, ?_, ?_⟩
      · simp only [Nat.zero_add, pow_one, mul_one]; nlinarith
      · simpa [unaryPowProg, valSize, zerosWord] using
          runsIn_const emptyOracle [.word x] (.word (zerosWord c))
  | k + 1, x => by
      rcases runsIn_unaryPowProg c k x with ⟨Bk, hBk, hrunK⟩
      set m := x.length + 2
      set a := c * m ^ k
      set env1 : List Val := [.word (zerosWord a), .word x]
      have hcnt : RunsIn emptyOracle env1
          (.mkPair (.prim .consFalse (.prim .consFalse (.prim .wordLenUnary (.var 1))))
            (.constVal (.word [])))
          (5 * m + 16) (.pair (.word (zerosWord m)) (.word [])) [] := by
        have h1 := runsIn_prim (op := .consFalse) (runsIn_prim (op := .consFalse)
          (runsIn_prim (op := .wordLenUnary) (runsIn_var emptyOracle env1 1)))
        have h2 := runsIn_mkPair h1 (runsIn_const emptyOracle env1 (.word []))
        simp only [env1, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, evalPrim, valToWord, List.append_nil] at h2
        have hzw : false :: false :: zerosWord x.length = zerosWord m := rfl
        rw [hzw] at h2
        refine runsIn_mono h2 ?_
        simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_cons,
          List.length_replicate, List.length_nil]; omega
      have hstep : ∀ j acc, j < m → acc = .word (zerosWord (j * a)) →
          ∃ acc' tr', RunsIn emptyOracle (acc :: env1)
            (.prim .concatWord (.mkPair (.var 0) (.var 1))) (3 * (m * a) + 12) acc' tr' ∧
            acc' = .word (zerosWord ((j + 1) * a)) ∧ ∀ q ∈ tr', False := by
        intro j acc hj hacc; subst hacc
        have h1 := runsIn_prim (op := .concatWord)
          (runsIn_mkPair (runsIn_var emptyOracle (.word (zerosWord (j * a)) :: env1) 0)
            (runsIn_var emptyOracle (.word (zerosWord (j * a)) :: env1) 1))
        simp only [env1, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, evalPrim, valToWord, List.append_nil] at h1
        have happ : zerosWord (j * a) ++ zerosWord a = zerosWord ((j + 1) * a) := by
          simp only [zerosWord, ← List.replicate_add]; congr 1; ring
        rw [happ] at h1
        refine ⟨_, [], runsIn_mono h1 ?_, rfl, fun _ h => by cases h⟩
        have hjle : (j + 1) * a ≤ m * a := Nat.mul_le_mul_right a (by omega)
        have hja : j * a + a = (j + 1) * a := by ring
        simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_append,
          List.length_replicate]
        omega
      rcases runsIn_repeatW (fun j acc => acc = .word (zerosWord (j * a))) (fun _ => False) hcnt
        (by simp [zerosWord]) (fun j acc hj hinv => hstep j acc (by simpa [zerosWord] using hj) hinv)
        with ⟨acc, tr', hrep, hacc, htrF⟩
      have htr : tr' = [] := by
        cases tr' with | nil => rfl | cons q _ => exact False.elim (htrF q (List.mem_cons_self ..))
      subst htr; subst hacc
      have hlenM : (zerosWord m).length = m := List.length_replicate
      rw [hlenM, List.nil_append] at hrep
      have hmul : m * a = c * m ^ (k + 1) := by dsimp only [a]; rw [pow_succ]; ring
      rw [hmul] at hrep
      refine ⟨Bk + (5 * m + 16 + m * (3 * (c * m ^ (k + 1)) + 12 + 1) + 2) + 1, ?_, ?_⟩
      · change Bk + (5 * m + 16 + m * (3 * (c * m ^ (k + 1)) + 12 + 1) + 2) + 1 ≤
          (c + 1) * (40 * (k + 1 + 1)) * m ^ (k + 2) + 20
        have hm1 : 4 ≤ m ^ (k + 2) := by
          have : 2 ^ 2 ≤ m ^ (k + 2) :=
            le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ m) 2) (Nat.pow_le_pow_right (by omega : 1 ≤ m) (by omega))
          simpa using this
        have hmle : m ≤ m ^ (k + 2) := by
          simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ m) (by omega : 1 ≤ k + 2)
        have hma : m * (c * m ^ (k + 1)) = c * m ^ (k + 2) := by rw [pow_succ]; ring
        have hpow : m ^ (k + 1) ≤ m ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have hBk' : Bk ≤ (c + 1) * (40 * (k + 1)) * m ^ (k + 2) + 20 :=
          le_trans hBk (Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow) 20)
        have hrhs : (c + 1) * (40 * (k + 1 + 1)) * m ^ (k + 2) =
            (c + 1) * (40 * (k + 1)) * m ^ (k + 2) + 40 * (c * m ^ (k + 2)) + 40 * m ^ (k + 2) := by
          ring
        have hexp : m * (3 * (c * m ^ (k + 1)) + 12 + 1) = 3 * (m * (c * m ^ (k + 1))) + 13 * m := by ring
        omega
      · rw [unaryPowProg]
        have hlet := runsIn_letIn hrunK hrep
        simp only [List.nil_append] at hlet
        exact hlet

/-- Lookup-table update preserves `lookupTable` equality on the updated key and all other keys. -/
theorem lookupTable_cons (tbl : List (Word × Bool)) (y q : Word) (b : Bool) :
    lookupTable ((y, b) :: tbl) q = if y = q then b else lookupTable tbl q := by
  unfold lookupTable
  by_cases hyq : y = q
  · subst hyq; simp
  · have hbeq : (y == q) = false := beq_false_of_ne hyq
    simp [hyq, hbeq]

/-- Bit-size bound on `encodeTable tbl` when every key has length `≤ L`. -/
theorem valSize_encodeTable_le : ∀ (tbl : List (Word × Bool)) (L : ℕ),
    (∀ p ∈ tbl, p.1.length ≤ L) → valSize (encodeTable tbl) ≤ tbl.length * (L + 5) + 1
  | [], _, _ => by simp [encodeTable, valSize]
  | (w, b) :: rest, L, hL => by
      have hw : w.length ≤ L := hL (w, b) (List.mem_cons_self ..)
      have hbv : valSize (boolVal b) ≤ 2 := by cases b <;> simp [boolVal, valSize]
      have ih := valSize_encodeTable_le rest L (fun p hp => hL p (List.mem_cons_of_mem _ hp))
      simp only [encodeTable, valSize, List.length_cons]; nlinarith

/-- **Polynomial-Time Diagonalization (`diagLang_inP`):**
For every Allender–Strauss `PTimeMartingale M`, its diagonal language `diagLang M.d` belongs
to `InP` via bottom-up dynamic programming along `M.dep (nextWord x)`. -/
theorem diagLang_inP (M : PTimeMartingale) : InP (diagLang M.d) := by
  rcases M.validDep.poly_comp with ⟨pD, cD, kD, hofD, hpD⟩
  rcases M.validDep.poly_card with ⟨cCard, kCard, hCard⟩
  let codeM : Word := natToWord (encodeWordProg M.prog)
  let decideSub : WordProg :=
    .letIn (.prim .fst (.var 0))
      (.letIn (.prim .fst (.prim .snd (.var 1)))
        (.letIn (.prim .snd (.prim .snd (.var 2)))
          (.letIn (.prim .nextW (.var 2))
            (.letIn (.prim .snd (.simProg (.mkPair (.constVal (.word codeM))
                (.mkPair (.var 0) (.mkPair (.mkPair (.mkPair (.var 3) (.constVal .nil)) (.var 2)) (.var 1))))))
              (.letIn (.prim .snd (.simProg (.mkPair (.constVal (.word codeM))
                  (.mkPair (.var 1) (.mkPair (.mkPair (.mkPair (.var 4) (.constVal (.word [true]))) (.var 3))
                    (.var 2))))))
                (.ite (.prim .ratLe (.mkPair (.var 1) (.var 0)))
                  (.constVal .nil) (.constVal (.word [true]))))))))
  let stepClean : WordProg :=
    .letIn (.prim .fst (.var 0))
      (.letIn (.prim .snd (.var 1))
        (.letIn (.prim .fst (.var 1))
          (.ite (.prim .ltWord (.mkPair (.var 0) (.var 6)))
            (.mkPair (.prim .snd (.var 2))
              (.mkPair (.mkPair (.var 0)
                (.call (.mkPair (.var 0) (.mkPair (.var 1) (.var 5))) decideSub)) (.var 1)))
            (.mkPair (.prim .snd (.var 2)) (.var 1)))))
  let diagProg : WordProg :=
    .letIn (unaryPowProg M.c M.k)
      (.letIn (.call (.prim .nextW (.var 1)) pD)
        (.letIn (.prim .snd (.repeatW (.mkPair (.prim .listLenUnary (.var 0))
            (.mkPair (.var 0) (.constVal .nil))) stepClean))
          (.call (.mkPair (.var 3) (.mkPair (.var 0) (.var 2))) decideSub)))
  have hof : diagProg.isOracleFree = true := by
    simp [diagProg, stepClean, decideSub, WordProg.isOracleFree, unaryPowProg_isOracleFree, hofD]
  set K := max (max kD (M.k + kCard + 3)) (2 * kCard + M.k + 4)
  set A := (M.c + 1) * (cCard + 1) ^ 2 * 2 ^ (M.k + 2 * kCard + 4)
  set C := 200 * (cD * 2 ^ kD + (M.c + 1) * (40 * (M.k + 1)) * 2 ^ (M.k + 1) +
    50 * A + (cCard + 1) * 2 ^ kCard * codeM.length + 20) + 800
  refine ⟨diagProg, C, K, hof, fun x => ?_⟩
  set n := x.length + 1
  set nx := nextWord x
  have hnxLen : nx.length ≤ x.length + 1 := nextWord_length_le x
  set depX := M.dep nx
  have hdepLen : depX.length ≤ cCard * (x.length + 2) ^ kCard :=
    le_trans (hCard nx) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hdepWLen : ∀ w ∈ depX, w.length ≤ x.length + 1 := fun w hw =>
    le_trans (length_le_of_wordToNat_le (Nat.le_of_lt (M.validDep.strict_earlier nx w hw))) hnxLen
  set budLen := M.c * (x.length + 2) ^ M.k
  -- Correctness of `decideSub` on `(y, (tbl, zerosWord budLen))` whenever `y ≤ x` and `tbl` agrees
  -- with `diagLang M.d` on every `z ∈ M.dep (nextWord y)` with `z ≠ y`
  have hdecide : ∀ (y : Word) (tbl : List (Word × Bool)),
      wordToNat y ≤ wordToNat x →
      (∀ z ∈ M.dep (nextWord y), z ≠ y → lookupTable tbl z = diagLang M.d z) →
      (∀ p ∈ tbl, p.1.length ≤ x.length + 1) →
      tbl.length ≤ depX.length →
      RunsIn emptyOracle [.pair (.word y) (.pair (encodeTable tbl) (.word (zerosWord budLen)))]
        decideSub
        (4 * (budLen + 1) * (depX.length * (x.length + 6) + x.length + 20) +
          24 * (budLen + depX.length * (x.length + 6) + codeM.length + n) + 120)
        (boolVal (diagLang M.d y)) [] := by
    intro y tbl hyx htbl htblW htblL
    have hyLen : y.length ≤ x.length := length_le_of_wordToNat_le hyx
    have hnyLen : (nextWord y).length ≤ x.length + 1 :=
      le_trans (nextWord_length_le y) (by omega)
    have hbudY : M.c * ((nextWord y).length + 1) ^ M.k ≤ budLen :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have hszTbl : valSize (encodeTable tbl) ≤ depX.length * (x.length + 6) + 1 :=
      le_trans (valSize_encodeTable_le tbl (x.length + 1) htblW) (by nlinarith)
    -- Show simulation of `M.prog` on `nextWord y` under `(y, b) :: tbl` yields `M.d (diagBit ++ [b])`
    have hsimB : ∀ b : Bool, ∃ tr r,
        evalProg (lookupTable (decodeTable (.pair (.pair (.word y) (boolVal b)) (encodeTable tbl))))
          budLen [.word (nextWord y)] (decodeWordProg (wordToNat codeM)) =
          some (.rat (M.d (charPrefix (diagLang M.d) (wordToNat y) ++ [b])), tr, r) := by
      intro b
      set L' := Function.update (diagLang M.d) y b
      rcases M.spec L' (nextWord y) with ⟨tr, r, hev, htr⟩
      have hmono := (evalProg_shift_mutual L' (budLen - M.c * ((nextWord y).length + 1) ^ M.k)
        (M.c * ((nextWord y).length + 1) ^ M.k)).1 [.word (nextWord y)] M.prog _ _ _ hev
      rw [Nat.add_sub_of_le hbudY] at hmono
      have hcp : charPrefix L' (wordToNat (nextWord y)) =
          charPrefix (diagLang M.d) (wordToNat y) ++ [b] := by
        simpa [nextWord, wordToNat_natToWord] using charPrefix_update_next (diagLang M.d) y b
      rw [hcp] at hmono
      have hcode : decodeWordProg (wordToNat codeM) = M.prog := by
        simp [codeM, wordToNat_natToWord, decodeWordProg_encodeWordProg]
      rw [hcode]
      have htblDec : decodeTable (.pair (.pair (.word y) (boolVal b)) (encodeTable tbl)) =
          (y, b) :: tbl := by simp [decodeTable]
      rw [htblDec]
      refine ⟨tr, r + (budLen - M.c * ((nextWord y).length + 1) ^ M.k),
        evalProg_oracle_congr hmono (fun q hq => ?_)⟩
      rw [lookupTable_cons]
      by_cases hyq : y = q
      · subst hyq; simp [L']
      · simp only [hyq, ↓reduceIte, L', Function.update_of_ne (Ne.symm hyq)]
        exact (htbl q (htr q hq) (Ne.symm hyq)).symm
    set qF := M.d (charPrefix (diagLang M.d) (wordToNat y) ++ [false])
    set qT := M.d (charPrefix (diagLang M.d) (wordToNat y) ++ [true])
    have hszF : ratSize qF ≤ n + 1 + budLen := by
      rcases hsimB false with ⟨_, _, hF⟩
      have h := evalProg_valSize_le hF
      simp only [valSize, maxEnvSize] at h
      change ratSize qF ≤ max ((nextWord y).length + 1) 1 + (budLen - _) at h
      omega
    have hszT : ratSize qT ≤ n + 1 + budLen := by
      rcases hsimB true with ⟨_, _, hT⟩
      have h := evalProg_valSize_le hT
      simp only [valSize, maxEnvSize] at h
      change ratSize qT ≤ max ((nextWord y).length + 1) 1 + (budLen - _) at h
      omega
    -- Assemble RunsIn for `decideSub`
    set vIn := Val.pair (.word y) (.pair (encodeTable tbl) (.word (zerosWord budLen)))
    have h0 := runsIn_prim (op := .fst) (runsIn_var emptyOracle [vIn] 0)
    simp only [vIn, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, evalPrim] at h0
    set e1 : List Val := [.word y, vIn]
    have h1 := runsIn_prim (op := .fst) (runsIn_prim (op := .snd) (runsIn_var emptyOracle e1 1))
    simp only [e1, vIn, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, evalPrim] at h1
    set e2 : List Val := encodeTable tbl :: e1
    have h2 := runsIn_prim (op := .snd) (runsIn_prim (op := .snd) (runsIn_var emptyOracle e2 2))
    simp only [e2, e1, vIn, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, evalPrim] at h2
    set e3 : List Val := .word (zerosWord budLen) :: e2
    have h3 := runsIn_prim (op := .nextW) (runsIn_var emptyOracle e3 2)
    simp only [e3, e2, e1, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, evalPrim, valToWord] at h3
    set e4 : List Val := .word (nextWord y) :: e3
    have h4arg := runsIn_mkPair (runsIn_const emptyOracle e4 (.word codeM))
      (runsIn_mkPair (runsIn_var emptyOracle e4 0)
        (runsIn_mkPair (runsIn_mkPair (runsIn_mkPair (runsIn_var emptyOracle e4 3)
          (runsIn_const emptyOracle e4 .nil)) (runsIn_var emptyOracle e4 2))
          (runsIn_var emptyOracle e4 1)))
    simp only [e4, e3, e2, e1, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.append_nil] at h4arg
    have h4sim := runsIn_prim (op := .snd) (runsIn_simProg h4arg)
    have h4len : (zerosWord budLen).length = budLen := List.length_replicate
    rcases hsimB false with ⟨trF, rF, hF⟩
    simp only [boolVal, Bool.false_eq_true, ↓reduceIte] at hF
    rw [h4len, hF] at h4sim
    simp only [evalPrim] at h4sim
    set e5 : List Val := .rat qF :: e4
    have h5arg := runsIn_mkPair (runsIn_const emptyOracle e5 (.word codeM))
      (runsIn_mkPair (runsIn_var emptyOracle e5 1)
        (runsIn_mkPair (runsIn_mkPair (runsIn_mkPair (runsIn_var emptyOracle e5 4)
          (runsIn_const emptyOracle e5 (.word [true]))) (runsIn_var emptyOracle e5 3))
          (runsIn_var emptyOracle e5 2)))
    simp only [e5, e4, e3, e2, e1, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.append_nil] at h5arg
    have h5sim := runsIn_prim (op := .snd) (runsIn_simProg h5arg)
    rcases hsimB true with ⟨trT, rT, hT⟩
    simp only [boolVal, ↓reduceIte] at hT
    rw [h4len, hT] at h5sim
    simp only [evalPrim] at h5sim
    set e6 : List Val := .rat qT :: e5
    have hleTest := runsIn_prim (op := .ratLe)
      (runsIn_mkPair (runsIn_var emptyOracle e6 1) (runsIn_var emptyOracle e6 0))
    simp only [e6, e5, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, evalPrim, valToRat, List.append_nil] at hleTest
    have hite : RunsIn emptyOracle e6
        (.ite (.prim .ratLe (.mkPair (.var 1) (.var 0))) (.constVal .nil) (.constVal (.word [true])))
        (1 + 1 + valSize (.pair (.rat qF) (.rat qT)) + 1 +
          primCost .ratLe (.pair (.rat qF) (.rat qT)) + 1 + 4 + 1)
        (boolVal (diagLang M.d y)) [] := by
      have hdb : diagLang M.d y = decide (qT < qF) := by
        simp [diagLang, qF, qT, charPrefix_diagLang]
      rw [hdb]
      by_cases hle : qF ≤ qT
      · have hnotlt : ¬ qT < qF := not_lt.mpr hle
        have hbr : RunsIn emptyOracle e6
            (if valIsTrue (boolVal (decide (qF ≤ qT))) then .constVal .nil
             else .constVal (.word [true])) 4 (boolVal (decide (qT < qF))) [] := by
          simp only [hle, decide_true, ↓reduceIte, hnotlt, decide_false, boolVal]
          exact runsIn_mono (runsIn_const emptyOracle e6 .nil) (by simp [valSize])
        simpa using runsIn_ite hleTest hbr
      · have hlt : qT < qF := lt_of_not_ge hle
        have hbr : RunsIn emptyOracle e6
            (if valIsTrue (boolVal (decide (qF ≤ qT))) then .constVal .nil
             else .constVal (.word [true])) 4 (boolVal (decide (qT < qF))) [] := by
          simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte,
            hlt, decide_true, boolVal]
          exact runsIn_mono (runsIn_const emptyOracle e6 (.word [true])) (by simp [valSize])
        simpa using runsIn_ite hleTest hbr
    have hfull := runsIn_letIn h0 (runsIn_letIn h1 (runsIn_letIn h2
      (runsIn_letIn h3 (runsIn_letIn h4sim (runsIn_letIn h5sim hite)))))
    simp only [List.append_nil] at hfull
    refine runsIn_mono hfull ?_
    have hpcR := (primCost_bool_le (.pair (.rat qF) (.rat qT))).2.2.2
    have hpcF0 : primCost .fst vIn = valSize (.word y) := rfl
    have hpcS0 : primCost .snd vIn = valSize (.pair (encodeTable tbl) (.word (zerosWord budLen))) := rfl
    have hpcF1 : primCost .fst (.pair (encodeTable tbl) (.word (zerosWord budLen))) = valSize (encodeTable tbl) := rfl
    have hpcS1 : primCost .snd (.pair (encodeTable tbl) (.word (zerosWord budLen))) =
        valSize (.word (zerosWord budLen)) := rfl
    have hpcN : primCost .nextW (.word y) = valSize (.word (nextWord y)) := rfl
    have hpcSF : primCost .snd (.pair (.word [true]) (.rat qF)) = valSize (.rat qF) := rfl
    have hpcST : primCost .snd (.pair (.word [true]) (.rat qT)) = valSize (.rat qT) := rfl
    rw [hpcF0, hpcS0, hpcF1, hpcS1, hpcN, hpcSF, hpcST]
    simp only [valSize, zerosWord, List.length_replicate, List.length_singleton]
    have hmul : budLen * (y.length + 1 + (1 + 1) + 1 + valSize (encodeTable tbl) + 1 + 1) ≤
        budLen * (depX.length * (x.length + 6) + x.length + 20) :=
      Nat.mul_le_mul_left budLen (by omega)
    have hmul0 : budLen * (y.length + 1 + 1 + 1 + valSize (encodeTable tbl) + 1 + 1) ≤
        budLen * (depX.length * (x.length + 6) + x.length + 20) :=
      Nat.mul_le_mul_left budLen (by omega)
    have hbm : budLen * (depX.length * (x.length + 6) + x.length + 20) ≤
        (budLen + 1) * (depX.length * (x.length + 6) + x.length + 20) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4bm : 4 * (budLen + 1) * (depX.length * (x.length + 6) + x.length + 20) =
        4 * ((budLen + 1) * (depX.length * (x.length + 6) + x.length + 20)) := by ring
    have hc1_ge : 20 ≤ (budLen + 1) * (depX.length * (x.length + 6) + x.length + 20) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    omega
  -- Now run bottom-up DP along `depX`
  rcases runsIn_unaryPowProg M.c M.k x with ⟨Bpow, hBpow, hrunPow⟩
  rcases hpD nx with ⟨rD, hrD⟩
  set Bdec := 4 * (budLen + 1) * (depX.length * (x.length + 6) + x.length + 20) +
    24 * (budLen + depX.length * (x.length + 6) + codeM.length + n) + 120
  set Bstep := Bdec + 8 * (depX.length * (x.length + 6) + budLen + n) + 60
  set envB : List Val := [.word (zerosWord budLen), .word x]
  set envD : List Val := [encodeWordList depX, .word (zerosWord budLen), .word x]
  -- Loop invariant at step j: acc = (encodeWordList (depX.drop j), encodeTable tbl_j)
  -- where tbl_j contains `(z, diagLang M.d z)` for every `z ∈ depX.take j` with `z < x`
  let loopInv (j : ℕ) (acc : Val) : Prop :=
    ∃ tbl : List (Word × Bool),
      acc = .pair (encodeWordList (depX.drop j)) (encodeTable tbl) ∧
      tbl.length ≤ j ∧
      (∀ p ∈ tbl, p.1.length ≤ x.length + 1) ∧
      (∀ z ∈ depX.take j, wordToNat z < wordToNat x → lookupTable tbl z = diagLang M.d z)
  have hstepDP : ∀ j acc, j < depX.length → loopInv j acc →
      ∃ acc' tr', RunsIn emptyOracle (acc :: envD) stepClean Bstep acc' tr' ∧
        loopInv (j + 1) acc' ∧ ∀ q ∈ tr', False := by
    intro j acc hj ⟨tbl, hacc, htblL, htblW, htblAgree⟩
    subst hacc
    have hdrop : depX.drop j = depX[j] :: depX.drop (j + 1) := List.drop_eq_getElem_cons hj
    set y := depX[j]
    have hyMem : y ∈ depX := List.getElem_mem hj
    have hyLen : y.length ≤ x.length + 1 := hdepWLen y hyMem
    have hszDrop : valSize (encodeWordList (depX.drop j)) ≤ depX.length * (x.length + 6) + 1 :=
      le_trans (valSize_encodeWordList_le (depX.drop j) (x.length + 1)
        (fun w hw => hdepWLen w (List.mem_of_mem_drop hw))) (by
          simp only [List.length_drop]
          have h1 : (depX.length - j) * (x.length + 1 + 2) ≤ depX.length * (x.length + 6) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega)
    have hszDrop1 : valSize (encodeWordList (depX.drop (j + 1))) ≤ depX.length * (x.length + 6) + 1 :=
      le_trans (valSize_encodeWordList_le (depX.drop (j + 1)) (x.length + 1)
        (fun w hw => hdepWLen w (List.mem_of_mem_drop hw))) (by
          simp only [List.length_drop]
          have h1 : (depX.length - (j + 1)) * (x.length + 1 + 2) ≤ depX.length * (x.length + 6) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega)
    have hszTbl : valSize (encodeTable tbl) ≤ depX.length * (x.length + 6) + 1 :=
      le_trans (valSize_encodeTable_le tbl (x.length + 1) htblW) (by nlinarith)
    set s0 : List Val := .pair (encodeWordList (depX.drop j)) (encodeTable tbl) :: envD
    have h0 : RunsIn emptyOracle s0 (.prim .fst (.var 0))
        (1 + primCost .fst (.pair (encodeWordList (depX.drop j)) (encodeTable tbl)) + 1)
        (encodeWordList (depX.drop j)) [] :=
      runsIn_prim (op := .fst) (runsIn_var_eq (env := s0) (i := 0) rfl)
    set s1 : List Val := encodeWordList (depX.drop j) :: s0
    have h1 : RunsIn emptyOracle s1 (.prim .snd (.var 1))
        (1 + primCost .snd (.pair (encodeWordList (depX.drop j)) (encodeTable tbl)) + 1)
        (encodeTable tbl) [] :=
      runsIn_prim (op := .snd) (runsIn_var_eq (env := s1) (i := 1) rfl)
    set s2 : List Val := encodeTable tbl :: s1
    have h2 : RunsIn emptyOracle s2 (.prim .fst (.var 1))
        (1 + primCost .fst (encodeWordList (depX.drop j)) + 1) (.word y) [] := by
      have h2' := runsIn_prim (op := .fst) (runsIn_var_eq (A := emptyOracle) (env := s2) (i := 1)
        (v := encodeWordList (depX.drop j)) rfl)
      have hev : evalPrim .fst (encodeWordList (depX.drop j)) = .word y := by rw [hdrop]; rfl
      rwa [hev] at h2'
    set s3 : List Val := .word y :: s2
    have hlt : RunsIn emptyOracle s3 (.prim .ltWord (.mkPair (.var 0) (.var 6)))
        (1 + 1 + valSize (.pair (.word y) (.word x)) + 1 +
          primCost .ltWord (.pair (.word y) (.word x)) + 1)
        (evalPrim .ltWord (.pair (.word y) (.word x))) [] := by
      simpa only [List.append_nil] using
        runsIn_prim (op := .ltWord)
          (runsIn_mkPair (runsIn_var_eq (A := emptyOracle) (env := s3) (i := 0) (v := .word y) rfl)
            (runsIn_var_eq (A := emptyOracle) (env := s3) (i := 6) (v := .word x) rfl))
    have hsndRem : RunsIn emptyOracle s3 (.prim .snd (.var 2))
        (1 + primCost .snd (encodeWordList (depX.drop j)) + 1)
        (encodeWordList (depX.drop (j + 1))) [] := by
      have h' := runsIn_prim (op := .snd) (runsIn_var_eq (A := emptyOracle) (env := s3) (i := 2)
        (v := encodeWordList (depX.drop j)) rfl)
      have hev : evalPrim .snd (encodeWordList (depX.drop j)) = encodeWordList (depX.drop (j + 1)) := by
        rw [hdrop]; rfl
      rwa [hev] at h'
    by_cases hyx : wordToNat y < wordToNat x
    · have htblY : ∀ z ∈ M.dep (nextWord y), z ≠ y → lookupTable tbl z = diagLang M.d z := by
        intro z hz hzy
        have hny_le : wordToNat (nextWord y) ≤ wordToNat nx := by
          simp only [nextWord, nx, wordToNat_natToWord]; omega
        have hzDep : z ∈ depX := M.validDep.prefix_mono nx (nextWord y) hny_le z hz
        have hzy_lt : wordToNat z < wordToNat y := by
          have := M.validDep.strict_earlier (nextWord y) z hz
          simp only [nextWord, wordToNat_natToWord] at this
          have hne : wordToNat z ≠ wordToNat y := fun h => hzy (wordToNat_injective h)
          omega
        have hzTake : z ∈ depX.take j := by
          rcases List.getElem_of_mem hzDep with ⟨i, hi, rfl⟩
          have hij : i < j := by
            by_contra hge; push Not at hge
            rcases Nat.eq_or_lt_of_le hge with rfl | hgt
            · exact lt_irrefl _ hzy_lt
            · have := List.pairwise_iff_getElem.mp (M.validDep.sorted nx) j i hj hi hgt
              exact lt_asymm hzy_lt this
          exact List.mem_of_getElem (i := i) (h := by simp; omega) (by simp)
        exact htblAgree z hzTake (lt_trans hzy_lt hyx)
      have hdec := hdecide y tbl (Nat.le_of_lt hyx) htblY htblW (by omega)
      have hcallArg : RunsIn emptyOracle s3
          (.mkPair (.var 0) (.mkPair (.var 1) (.var 5)))
          (1 + (1 + 1 + valSize (.pair (encodeTable tbl) (.word (zerosWord budLen))) + 1) +
            valSize (.pair (.word y) (.pair (encodeTable tbl) (.word (zerosWord budLen)))) + 1)
          (.pair (.word y) (.pair (encodeTable tbl) (.word (zerosWord budLen)))) [] := by
        simpa only [List.append_nil] using
          runsIn_mkPair (runsIn_var_eq (A := emptyOracle) (env := s3) (i := 0) (v := .word y) rfl)
            (runsIn_mkPair (runsIn_var_eq (A := emptyOracle) (env := s3) (i := 1) (v := encodeTable tbl) rfl)
              (runsIn_var_eq (A := emptyOracle) (env := s3) (i := 5) (v := .word (zerosWord budLen)) rfl))
      have hcall := runsIn_call hcallArg hdec
      have hv0 : RunsIn emptyOracle s3 (.var 0) 1 (.word y) [] := runsIn_var_eq (env := s3) (i := 0) rfl
      have hv1 : RunsIn emptyOracle s3 (.var 1) 1 (encodeTable tbl) [] := runsIn_var_eq (env := s3) (i := 1) rfl
      have hthen := runsIn_mkPair hsndRem (runsIn_mkPair (runsIn_mkPair hv0 hcall) hv1)
      have hite := runsIn_ite (e := .mkPair (.prim .snd (.var 2)) (.var 1)) hlt
        (by simp only [evalPrim, valToWord, hyx, decide_true, valIsTrue_boolVal, ↓reduceIte]; exact hthen)
      have hfull := runsIn_letIn h0 (runsIn_letIn h1 (runsIn_letIn h2 hite))
      simp only [List.append_nil] at hfull
      refine ⟨_, [], runsIn_mono hfull ?_, ⟨(y, diagLang M.d y) :: tbl, rfl, by simp; omega, ?_, ?_⟩,
        fun _ h => by cases h⟩
      · have hbv := valSize_boolVal_le (diagLang M.d y)
        have hpcL := (primCost_bool_le (.pair (.word y) (.word x))).1
        have hpc0 : primCost .fst (.pair (encodeWordList (depX.drop j)) (encodeTable tbl)) =
            valSize (encodeWordList (depX.drop j)) := rfl
        have hpc1 : primCost .snd (.pair (encodeWordList (depX.drop j)) (encodeTable tbl)) =
            valSize (encodeTable tbl) := rfl
        have hpcF : primCost .fst (encodeWordList (depX.drop j)) = valSize (.word y) := by
          rw [hdrop]; rfl
        have hpcS : primCost .snd (encodeWordList (depX.drop j)) = valSize (encodeWordList (depX.drop (j + 1))) := by
          rw [hdrop]; rfl
        rw [hpc0, hpc1, hpcF, hpcS]
        simp only [valSize, zerosWord, List.length_replicate, Bstep, Bdec]
        omega
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'; exact hyLen; exact htblW p hp'
      · intro z hz hzx
        rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton] at hz
        rw [lookupTable_cons]
        rcases hz with hz | rfl
        · by_cases hyz : y = z
          · subst hyz; simp
          · simp only [hyz, ↓reduceIte]; exact htblAgree z hz hzx
        · simp [y]
    · have hv1 : RunsIn emptyOracle s3 (.var 1) 1 (encodeTable tbl) [] := runsIn_var_eq (env := s3) (i := 1) rfl
      have helse := runsIn_mkPair hsndRem hv1
      have hite := runsIn_ite
        (t := .mkPair (.prim .snd (.var 2))
          (.mkPair (.mkPair (.var 0)
            (.call (.mkPair (.var 0) (.mkPair (.var 1) (.var 5))) decideSub)) (.var 1)))
        hlt (by simp only [evalPrim, valToWord, hyx, decide_false, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
                exact helse)
      have hfull := runsIn_letIn h0 (runsIn_letIn h1 (runsIn_letIn h2 hite))
      simp only [List.append_nil] at hfull
      refine ⟨_, [], runsIn_mono hfull ?_, ⟨tbl, rfl, by omega, htblW, ?_⟩, fun _ h => by cases h⟩
      · have hpcL := (primCost_bool_le (.pair (.word y) (.word x))).1
        have hpc0 : primCost .fst (.pair (encodeWordList (depX.drop j)) (encodeTable tbl)) =
            valSize (encodeWordList (depX.drop j)) := rfl
        have hpc1 : primCost .snd (.pair (encodeWordList (depX.drop j)) (encodeTable tbl)) =
            valSize (encodeTable tbl) := rfl
        have hpcF : primCost .fst (encodeWordList (depX.drop j)) = valSize (.word y) := by
          rw [hdrop]; rfl
        have hpcS : primCost .snd (encodeWordList (depX.drop j)) = valSize (encodeWordList (depX.drop (j + 1))) := by
          rw [hdrop]; rfl
        rw [hpc0, hpc1, hpcF, hpcS]
        simp only [valSize, Bstep, Bdec]
        omega
      · intro z hz hzx
        rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact htblAgree z hz hzx
        · exact absurd hzx hyx
  -- Assemble `diagProg`
  have hdepCall := runsIn_call (runsIn_prim (op := .nextW) (runsIn_var emptyOracle envB 1))
    (runsIn_of_eval hrD)
  simp only [envB, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.nil_append] at hdepCall
  have hpairLen : pairListLen (encodeWordList depX) = depX.length := by
    induction depX with
    | nil => rfl
    | cons _ _ ih => simp [encodeWordList, pairListLen, ih]
  have hcntDP := runsIn_mkPair (runsIn_prim (op := .listLenUnary) (runsIn_var emptyOracle envD 0))
    (runsIn_mkPair (runsIn_var emptyOracle envD 0) (runsIn_const emptyOracle envD .nil))
  simp only [envD, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
    evalPrim, hpairLen, List.append_nil] at hcntDP
  have hinv0 : loopInv 0 (.pair (encodeWordList depX) .nil) :=
    ⟨[], rfl, le_refl 0, (fun _ h => by cases h), (fun _ h _ => by simp at h)⟩
  rcases runsIn_repeatW loopInv (fun _ => False) hcntDP hinv0
    (fun j acc hj hinv => hstepDP j acc (by simpa [zerosWord] using hj) hinv)
    with ⟨accEnd, trEnd, hrepDP, ⟨tblEnd, haccEnd, htlE, htwE, htaE⟩, htrF⟩
  have htr : trEnd = [] := by
    cases trEnd with | nil => rfl | cons q _ => exact False.elim (htrF q (List.mem_cons_self ..))
  subst htr; subst haccEnd
  simp only [zerosWord, List.length_replicate, List.nil_append] at hrepDP htlE htaE
  have hsndEnd := runsIn_prim (op := .snd) hrepDP
  simp only [evalPrim] at hsndEnd
  have htblX : ∀ z ∈ M.dep (nextWord x), z ≠ x → lookupTable tblEnd z = diagLang M.d z := by
    intro z hz hzx
    have hzlt : wordToNat z < wordToNat x := by
      have := M.validDep.strict_earlier (nextWord x) z hz
      simp only [nextWord, wordToNat_natToWord] at this
      have hne : wordToNat z ≠ wordToNat x := fun h => hzx (wordToNat_injective h)
      omega
    exact htaE z (by simpa [List.take_of_length_le] using hz) hzlt
  set envFin : List Val := encodeTable tblEnd :: envD
  have hfinCall := runsIn_call (runsIn_mkPair (runsIn_var emptyOracle envFin 3)
    (runsIn_mkPair (runsIn_var emptyOracle envFin 0) (runsIn_var emptyOracle envFin 2)))
    (hdecide x tblEnd (le_refl _) htblX htwE htlE)
  simp only [envFin, envD, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.append_nil] at hfinCall
  have hdiagRun := runsIn_letIn hrunPow (runsIn_letIn hdepCall (runsIn_letIn hsndEnd hfinCall))
  simp only [List.append_nil] at hdiagRun
  refine (runsIn_mono hdiagRun (B' := C * n ^ K) ?_).eval
  have hszDep : valSize (encodeWordList depX) ≤ depX.length * (x.length + 3) + 1 :=
    valSize_encodeWordList_le depX (x.length + 1) hdepWLen
  have hszTblE : valSize (encodeTable tblEnd) ≤ depX.length * (x.length + 6) + 1 :=
    le_trans (valSize_encodeTable_le tblEnd (x.length + 1) htwE) (by nlinarith)
  -- Polynomial bound: every term is `≤ const * n ^ K` using `x.length + 2 ≤ 2 * n`
  have h2n : x.length + 2 ≤ 2 * n := by omega
  have hn1 : 1 ≤ n ^ K := Nat.one_le_pow _ _ (by omega)
  have hbud_le : budLen ≤ M.c * 2 ^ M.k * n ^ M.k := by
    calc budLen ≤ M.c * (2 * n) ^ M.k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2n _)
      _ = M.c * (2 ^ M.k * n ^ M.k) := by rw [Nat.mul_pow]
      _ = M.c * 2 ^ M.k * n ^ M.k := by ring
  have hdep_le : depX.length ≤ cCard * 2 ^ kCard * n ^ kCard := by
    calc depX.length ≤ cCard * (2 * n) ^ kCard :=
          le_trans hdepLen (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2n _))
      _ = cCard * (2 ^ kCard * n ^ kCard) := by rw [Nat.mul_pow]
      _ = cCard * 2 ^ kCard * n ^ kCard := by ring
  have hcD_le : cD * (nx.length + 1) ^ kD ≤ cD * 2 ^ kD * n ^ K := by
    calc cD * (nx.length + 1) ^ kD ≤ cD * (2 * n) ^ kD :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = cD * 2 ^ kD * n ^ kD := by rw [Nat.mul_pow]; ring
      _ ≤ cD * 2 ^ kD * n ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hpow_le : Bpow ≤ (M.c + 1) * (40 * (M.k + 1)) * 2 ^ (M.k + 1) * n ^ K + 20 := by
    have : (x.length + 2) ^ (M.k + 1) ≤ 2 ^ (M.k + 1) * n ^ K := by
      calc (x.length + 2) ^ (M.k + 1) ≤ (2 * n) ^ (M.k + 1) := Nat.pow_le_pow_left h2n _
        _ = 2 ^ (M.k + 1) * n ^ (M.k + 1) := Nat.mul_pow _ _ _
        _ ≤ 2 ^ (M.k + 1) * n ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have := Nat.mul_le_mul_left ((M.c + 1) * (40 * (M.k + 1))) this
    linarith
  -- Bound `(depX.length + 1) * Bstep` and remaining terms cleanly against `C * n ^ K`
  have hpowK : n ^ M.k * n ^ kCard * n ^ kCard * n ≤ n ^ K := by
    rw [← pow_add, ← pow_add, ← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hdep1 : depX.length + 1 ≤ (cCard + 1) * 2 ^ kCard * n ^ kCard := by
    have h1p : 1 ≤ 2 ^ kCard * n ^ kCard :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
    calc depX.length + 1 ≤ cCard * 2 ^ kCard * n ^ kCard + 2 ^ kCard * n ^ kCard :=
          Nat.add_le_add hdep_le h1p
      _ = (cCard + 1) * 2 ^ kCard * n ^ kCard := by ring
  have hmain : (depX.length + 1) * ((budLen + 1) * (depX.length * (x.length + 6) + x.length + 20)) ≤
      32 * A * n ^ K := by
    have h2 : budLen + 1 ≤ (M.c + 1) * 2 ^ M.k * n ^ M.k := by
      have h1p : 1 ≤ 2 ^ M.k * n ^ M.k :=
        Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
      calc budLen + 1 ≤ M.c * 2 ^ M.k * n ^ M.k + 2 ^ M.k * n ^ M.k :=
            Nat.add_le_add hbud_le h1p
        _ = (M.c + 1) * 2 ^ M.k * n ^ M.k := by ring
    have h3 : depX.length * (x.length + 6) + x.length + 20 ≤ 26 * (cCard + 1) * 2 ^ kCard * (n ^ kCard * n) := by
      have hnB : n ≤ 2 ^ kCard * (n ^ kCard * n) := by
        rw [← mul_assoc]
        exact Nat.le_mul_of_pos_left n
          (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)))
      have hdm : depX.length * (x.length + 6) ≤ (cCard * 2 ^ kCard * n ^ kCard) * (6 * n) :=
        Nat.mul_le_mul hdep_le (by omega)
      have hdm' : (cCard * 2 ^ kCard * n ^ kCard) * (6 * n) ≤
          6 * (cCard + 1) * 2 ^ kCard * (n ^ kCard * n) := by
        have hle : cCard ≤ cCard + 1 := by omega
        calc (cCard * 2 ^ kCard * n ^ kCard) * (6 * n)
            = cCard * (6 * 2 ^ kCard * (n ^ kCard * n)) := by ring
          _ ≤ (cCard + 1) * (6 * 2 ^ kCard * (n ^ kCard * n)) := Nat.mul_le_mul_right _ hle
          _ = 6 * (cCard + 1) * 2 ^ kCard * (n ^ kCard * n) := by ring
      have h20n : 20 * n ≤ 20 * (cCard + 1) * 2 ^ kCard * (n ^ kCard * n) := by
        have hc1 : 1 ≤ cCard + 1 := by omega
        calc 20 * n ≤ 20 * (2 ^ kCard * (n ^ kCard * n)) := Nat.mul_le_mul_left 20 hnB
          _ = 1 * (20 * 2 ^ kCard * (n ^ kCard * n)) := by ring
          _ ≤ (cCard + 1) * (20 * 2 ^ kCard * (n ^ kCard * n)) := Nat.mul_le_mul_right _ hc1
          _ = 20 * (cCard + 1) * 2 ^ kCard * (n ^ kCard * n) := by ring
      have hsum : 6 * (cCard + 1) * 2 ^ kCard * (n ^ kCard * n) +
          20 * (cCard + 1) * 2 ^ kCard * (n ^ kCard * n) =
          26 * (cCard + 1) * 2 ^ kCard * (n ^ kCard * n) := by ring
      omega
    have hprod := Nat.mul_le_mul hdep1 (Nat.mul_le_mul h2 h3)
    have hrw : ((cCard + 1) * 2 ^ kCard * n ^ kCard) *
        (((M.c + 1) * 2 ^ M.k * n ^ M.k) * (26 * (cCard + 1) * 2 ^ kCard * (n ^ kCard * n))) =
        26 * ((M.c + 1) * (cCard + 1) ^ 2 * 2 ^ (M.k + 2 * kCard)) *
          (n ^ M.k * n ^ kCard * n ^ kCard * n) := by
      rw [show M.k + 2 * kCard = M.k + kCard + kCard by omega, pow_add, pow_add]; ring
    rw [hrw] at hprod
    have h2p : 2 ^ (M.k + 2 * kCard + 4) = 16 * 2 ^ (M.k + 2 * kCard) := by
      rw [pow_add]; norm_num; ring
    have hAle : 26 * ((M.c + 1) * (cCard + 1) ^ 2 * 2 ^ (M.k + 2 * kCard)) ≤ 32 * A := by
      dsimp only [A]; rw [h2p]
      calc 26 * ((M.c + 1) * (cCard + 1) ^ 2 * 2 ^ (M.k + 2 * kCard))
          ≤ 512 * ((M.c + 1) * (cCard + 1) ^ 2 * 2 ^ (M.k + 2 * kCard)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 32 * ((M.c + 1) * (cCard + 1) ^ 2 * (16 * 2 ^ (M.k + 2 * kCard))) := by ring
    calc _ ≤ 26 * ((M.c + 1) * (cCard + 1) ^ 2 * 2 ^ (M.k + 2 * kCard)) *
            (n ^ M.k * n ^ kCard * n ^ kCard * n) := hprod
      _ ≤ (32 * A) * n ^ K := Nat.mul_le_mul hAle hpowK
      _ = 32 * A * n ^ K := by ring
  have hcode_le : (depX.length + 1) * codeM.length ≤ (cCard + 1) * 2 ^ kCard * codeM.length * n ^ K := by
    have hnk : n ^ kCard ≤ n ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    calc (depX.length + 1) * codeM.length
        ≤ ((cCard + 1) * 2 ^ kCard * n ^ kCard) * codeM.length := Nat.mul_le_mul_right _ hdep1
      _ = (cCard + 1) * 2 ^ kCard * codeM.length * n ^ kCard := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hnk
  set P := (budLen + 1) * (depX.length * (x.length + 6) + x.length + 20)
  have h1P : 1 ≤ P := Nat.mul_pos (by omega) (by omega)
  have hbudP : budLen ≤ P := by
    have : budLen ≤ budLen + 1 := by omega
    exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
  have hdepSzP : depX.length * (x.length + 6) + n ≤ P := by
    have : depX.length * (x.length + 6) + n ≤ depX.length * (x.length + 6) + x.length + 20 := by omega
    exact le_trans this (Nat.le_mul_of_pos_left _ (by omega))
  have hP_le : P ≤ 32 * A * n ^ K :=
    le_trans (Nat.le_mul_of_pos_left P (by omega : 0 < depX.length + 1)) hmain
  have hstep_le : depX.length * (Bstep + 1) + Bdec ≤
      250 * (32 * A * n ^ K) + 30 * ((cCard + 1) * 2 ^ kCard * codeM.length * n ^ K) := by
    have h4P : 4 * (budLen + 1) * (depX.length * (x.length + 6) + x.length + 20) = 4 * P := by
      dsimp only [P]; ring
    have hBdec_le : Bdec ≤ 52 * P + 24 * codeM.length + 120 := by dsimp only [Bdec]; rw [h4P]; omega
    have hBstep_le : Bstep + 1 ≤ 68 * P + 24 * codeM.length + 181 := by dsimp only [Bstep]; omega
    have hmulS : (depX.length + 1) * (68 * P + 24 * codeM.length + 181) ≤
        (depX.length + 1) * (249 * P + 24 * codeM.length) :=
      Nat.mul_le_mul_left _ (by omega)
    have h1 : depX.length * (Bstep + 1) + Bdec ≤ (depX.length + 1) * (Bstep + 1) := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_left (by dsimp only [Bstep]; omega) _
    have h2 : (depX.length + 1) * (Bstep + 1) ≤ (depX.length + 1) * (249 * P + 24 * codeM.length) :=
      le_trans (Nat.mul_le_mul_left _ hBstep_le) hmulS
    have hexp : (depX.length + 1) * (249 * P + 24 * codeM.length) =
        249 * ((depX.length + 1) * P) + 24 * ((depX.length + 1) * codeM.length) := by ring
    omega
  have hCeq : C * n ^ K = 200 * (cD * 2 ^ kD * n ^ K) +
      200 * ((M.c + 1) * (40 * (M.k + 1)) * 2 ^ (M.k + 1) * n ^ K) +
      10000 * (A * n ^ K) + 200 * ((cCard + 1) * 2 ^ kCard * codeM.length * n ^ K) +
      4800 * n ^ K := by dsimp only [C]; ring
  have hAeq : 250 * (32 * A * n ^ K) = 8000 * (A * n ^ K) := by ring
  have hdepP : depX.length ≤ P := by
    have h1 : depX.length ≤ depX.length * (x.length + 6) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hszDepP : valSize (encodeWordList depX) ≤ P + 1 := by
    have h1 : depX.length * (x.length + 3) ≤ depX.length * (x.length + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hszTblEP : valSize (encodeTable tblEnd) ≤ P + 1 := by omega
  have hpcList : primCost .listLenUnary (encodeWordList depX) ≤ 2 * P + 2 := by
    simp only [primCost, evalPrim, hpairLen, valSize, zerosWord, List.length_replicate]; omega
  have hpcNext : primCost .nextW (.word x) ≤ n + 1 := by
    change (nextWord x).length + 1 ≤ n + 1; dsimp only [nx] at hnxLen; omega
  have hpcSnd : primCost .snd (.pair (encodeWordList (depX.drop depX.length)) (encodeTable tblEnd)) =
      valSize (encodeTable tblEnd) := rfl
  rw [hpcSnd]
  simp only [valSize, zerosWord, List.length_replicate]
  omega

/-- **Measure Conservation for `P` (`not_hasPMeasureZero_inP`):**
The class `InP` does NOT have `P`-measure zero (Allender–Strauss 1994). -/
theorem not_hasPMeasureZero_inP : ¬ HasPMeasureZero InP := by
  rintro ⟨M, hM⟩
  exact diagLang_not_succeeds M.isMart (hM (diagLang M.d) (diagLang_inP M))

/-- **Global Measure Conservation (`not_hasPMeasureZero_univ`):**
The full class `Set.univ` of all languages does NOT have `P`-measure zero. -/
theorem not_hasPMeasureZero_univ : ¬ HasPMeasureZero (Set.univ : Set Lang) := fun h =>
  not_hasPMeasureZero_inP (hasPMeasureZero_mono (Set.subset_univ InP) h)

/-! ## Section 3: Universal `E`-Time Diagonalization over `P` (`hasEMeasureZero_inP`) -/

/-- Helper: for `1 ≤ k` and `2 * k ≤ m`, `(m + 2) ^ k ≤ 2 * (m + 1) ^ k`. -/
private theorem pow_succ_le_two_mul_pow {k m : ℕ} (hk : 1 ≤ k) (hm : 2 * k ≤ m) :
    (m + 2) ^ k ≤ 2 * (m + 1) ^ k := by
  have haux : ∀ j ≤ k, (m + 2) ^ j * (2 * k - j) ≤ (m + 1) ^ j * (2 * k) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        have hstep : (m + 2) * (2 * k - (j + 1)) ≤ (m + 1) * (2 * k - j) := by
          have hjlt : j + 1 ≤ k := hj
          have h1 : 2 * k - j = (2 * k - (j + 1)) + 1 := by omega
          have h2 : 2 * k - (j + 1) ≤ 2 * k := by omega
          rw [h1]; nlinarith
        calc (m + 2) ^ (j + 1) * (2 * k - (j + 1))
            = (m + 2) ^ j * ((m + 2) * (2 * k - (j + 1))) := by rw [pow_succ]; ring
          _ ≤ (m + 2) ^ j * ((m + 1) * (2 * k - j)) := Nat.mul_le_mul_left _ hstep
          _ = (m + 1) * ((m + 2) ^ j * (2 * k - j)) := by ring
          _ ≤ (m + 1) * ((m + 1) ^ j * (2 * k)) := Nat.mul_le_mul_left _ (ih (by omega))
          _ = (m + 1) ^ (j + 1) * (2 * k) := by rw [pow_succ]; ring
  have hk' := haux k (le_refl k)
  rw [show 2 * k - k = k by omega] at hk'
  have hk'' : (m + 2) ^ k * k ≤ (2 * (m + 1) ^ k) * k := by linarith
  exact Nat.le_of_mul_le_mul_right hk'' (by omega)

/-- Every polynomial `c * (m + 1) ^ k` is eventually dominated by `2 ^ m`. -/
theorem poly_eventually_le_two_pow (c k : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, c * (m + 1) ^ k ≤ 2 ^ m := by
  let a := 4 * (c + 1) * (k + 1) + 4
  let N := 2 * (k + 1) * a
  refine ⟨N, fun m hm => ?_⟩
  have hbase : c * (N + 1) ^ k ≤ 2 ^ N := by
    have ha2 : a ≤ 2 ^ a := nat_le_two_pow a
    have h2a : (c + 1) * (N + 1) ≤ 2 ^ (2 * a) := by
      have haa : (c + 1) * (N + 1) ≤ a * a := by
        dsimp only [N, a]; nlinarith
      calc (c + 1) * (N + 1) ≤ a * a := haa
        _ ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul ha2 ha2
        _ = 2 ^ (2 * a) := by rw [← pow_add, two_mul]
    have hpow : ((c + 1) * (N + 1)) ^ (k + 1) ≤ 2 ^ N := by
      calc ((c + 1) * (N + 1)) ^ (k + 1) ≤ (2 ^ (2 * a)) ^ (k + 1) :=
            Nat.pow_le_pow_left h2a (k + 1)
        _ = 2 ^ (2 * a * (k + 1)) := (pow_mul 2 (2 * a) (k + 1)).symm
        _ = 2 ^ N := by congr 1; dsimp only [N]; ring
    have hle : c * (N + 1) ^ k ≤ ((c + 1) * (N + 1)) ^ (k + 1) := by
      rw [mul_pow]
      have hc1 : c ≤ (c + 1) ^ (k + 1) :=
        le_trans (by omega) (Nat.le_self_pow (by omega : k + 1 ≠ 0) (c + 1))
      have hN1 : (N + 1) ^ k ≤ (N + 1) ^ (k + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.mul_le_mul hc1 hN1
    exact le_trans hle hpow
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction t with
  | zero => simpa using hbase
  | succ t ih =>
      have ha1 : 1 ≤ a := by dsimp only [a]; omega
      have hNge : 2 * k ≤ N + t := by dsimp only [N]; nlinarith
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [pow_zero, mul_one] at ih ⊢
        exact le_trans ih (Nat.pow_le_pow_right (by omega) (by omega))
      · have hstep := pow_succ_le_two_mul_pow hk hNge
        calc c * (N + (t + 1) + 1) ^ k = c * (N + t + 2) ^ k := rfl
          _ ≤ c * (2 * (N + t + 1) ^ k) := Nat.mul_le_mul_left c hstep
          _ = 2 * (c * (N + t + 1) ^ k) := by ring
          _ ≤ 2 * 2 ^ (N + t) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (N + (t + 1)) := by rw [← Nat.add_assoc, pow_succ']

/-- Single-step multiplier of the `e`-th universal `E`-martingale on word `y` and bit `b`:
abstains (`1`) for `|y| < e` or on timeout, and doubles (`2` vs `0`) on the bit predicted by
`decodeWordProg e` within fuel `2 ^ |y|`. -/
def pDiagMult (e : ℕ) (y : Word) (b : Bool) : ℚ :=
  if y.length < e then 1
  else match evalProg emptyOracle (2 ^ y.length) [.word y] (decodeWordProg e) with
    | none => 1
    | some (rv, _, _) => if b = valIsTrue rv then 2 else 0

/-- `pDiagMult` is always non-negative. -/
theorem pDiagMult_nonneg (e : ℕ) (y : Word) (b : Bool) : 0 ≤ pDiagMult e y b := by
  unfold pDiagMult
  by_cases h : y.length < e
  · simp [h]
  · simp only [h, ↓reduceIte]
    cases evalProg emptyOracle (2 ^ y.length) [.word y] (decodeWordProg e) with
    | none => norm_num
    | some r => rcases r with ⟨rv, _, _⟩; dsimp only; split_ifs <;> norm_num

/-- `pDiagMult e y false + pDiagMult e y true = 2`. -/
theorem pDiagMult_sum (e : ℕ) (y : Word) : pDiagMult e y false + pDiagMult e y true = 2 := by
  unfold pDiagMult
  by_cases h : y.length < e
  · simp [h]; norm_num
  · simp only [h, ↓reduceIte]
    cases evalProg emptyOracle (2 ^ y.length) [.word y] (decodeWordProg e) with
    | none => norm_num
    | some r => rcases r with ⟨rv, _, _⟩; dsimp only; cases valIsTrue rv <;> norm_num

/-- Product martingale `pDiagMart e` simulating `decodeWordProg e` at fuel `2 ^ |y|`. -/
def pDiagMart (e : ℕ) (w : List Bool) : ℚ :=
  ∏ i ∈ Finset.range w.length, pDiagMult e (natToWord i) (w.getD i false)

/-- One-bit extension identity for `pDiagMart`. -/
theorem pDiagMart_append_singleton (e : ℕ) (w : List Bool) (b : Bool) :
    pDiagMart e (w ++ [b]) = pDiagMart e w * pDiagMult e (natToWord w.length) b := by
  unfold pDiagMart
  rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hil : i < w.length := Finset.mem_range.mp hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hil]
  · simp [List.getD_eq_getElem?_getD]

/-- Every `pDiagMart e` is an exact rational martingale. -/
theorem isMartingale_pDiagMart (e : ℕ) : IsMartingale (pDiagMart e) := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · induction w using List.reverseRecOn with
    | nil => simp [pDiagMart]
    | append_singleton w b ih =>
        rw [pDiagMart_append_singleton]
        exact mul_nonneg ih (pDiagMult_nonneg e _ _)
  · rw [pDiagMart_append_singleton, pDiagMart_append_singleton, ← mul_add, pDiagMult_sum]; ring

/-- `pDiagMart e w = 1` on all prefixes of length `≤ 2 ^ e - 1`. -/
theorem pDiagMart_eq_one_of_le (e : ℕ) {w : List Bool} (hw : w.length ≤ 2 ^ e - 1) :
    pDiagMart e w = 1 := by
  unfold pDiagMart
  refine Finset.prod_eq_one fun i hi => ?_
  have hil : i < w.length := Finset.mem_range.mp hi
  have hlt : (natToWord i).length < e := by
    have hb := (wordToNat_bounds (natToWord i)).1
    rw [wordToNat_natToWord] at hb
    by_contra hge; push Not at hge
    have hp : 2 ^ e ≤ 2 ^ (natToWord i).length := Nat.pow_le_pow_right (by omega) hge
    omega
  simp [pDiagMult, hlt]

/-- Delaying `pDiagMart e` to horizon `e` is a no-op since `pDiagMart e` abstains before `2 ^ e - 1`. -/
theorem delayUnitMartingale_pDiagMart (e : ℕ) (w : List Bool) :
    delayUnitMartingale e (pDiagMart e) w = pDiagMart e w := by
  unfold delayUnitMartingale
  split_ifs with h1 h2
  · exact (pDiagMart_eq_one_of_le e h1).symm
  · exfalso
    have ht : (w.take (2 ^ e - 1)).length ≤ 2 ^ e - 1 := by simp
    rw [pDiagMart_eq_one_of_le e ht] at h2
    exact one_ne_zero h2
  · have ht : (w.take (2 ^ e - 1)).length ≤ 2 ^ e - 1 := by simp
    rw [pDiagMart_eq_one_of_le e ht, div_one]

/-- Every value `pDiagMart e w` is either `0` or a power `2 ^ t` with `t ≤ w.length`. -/
theorem pDiagMart_zero_or_pow_two (e : ℕ) :
    ∀ w : List Bool, pDiagMart e w = 0 ∨ ∃ t ≤ w.length, pDiagMart e w = (2 : ℚ) ^ t := by
  intro w
  induction w using List.reverseRecOn with
  | nil => right; exact ⟨0, le_refl 0, by simp [pDiagMart]⟩
  | append_singleton w b ih =>
      rw [pDiagMart_append_singleton, List.length_append, List.length_singleton]
      have hmult : pDiagMult e (natToWord w.length) b = 0 ∨
          pDiagMult e (natToWord w.length) b = 1 ∨ pDiagMult e (natToWord w.length) b = 2 := by
        unfold pDiagMult
        by_cases h : (natToWord w.length).length < e
        · simp [h]
        · simp only [h, ↓reduceIte]
          cases evalProg emptyOracle (2 ^ (natToWord w.length).length)
              [.word (natToWord w.length)] (decodeWordProg e) with
          | none => exact Or.inr (Or.inl rfl)
          | some r => rcases r with ⟨rv, _, _⟩; dsimp only; split_ifs <;> simp
      rcases ih with h0 | ⟨t, ht, hpow⟩
      · left; rw [h0, zero_mul]
      · rcases hmult with hm0 | hm1 | hm2
        · left; rw [hm0, mul_zero]
        · right; exact ⟨t, by omega, by rw [hpow, hm1, mul_one]⟩
        · right; exact ⟨t + 1, by omega, by rw [hpow, hm2, pow_succ]⟩

/-- Bit-size bound: `ratMaxLog (pDiagMart e w) ≤ w.length + 2`. -/
theorem ratMaxLog_pDiagMart_le (e : ℕ) (w : List Bool) :
    ratMaxLog (pDiagMart e w) ≤ w.length + 2 := by
  rcases pDiagMart_zero_or_pow_two e w with h0 | ⟨t, ht, hpow⟩
  · rw [h0]; have hlog : Nat.log 2 2 = 1 := by decide
    simp [ratMaxLog, hlog]
  · rw [hpow]
    have hcast : ((2 : ℚ) ^ t) = ((2 ^ t : ℕ) : ℚ) := by norm_cast
    rw [hcast]
    unfold ratMaxLog
    simp only [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
    have h1 : Nat.log 2 (2 ^ t + 1) ≤ t + 1 := by
      apply Nat.le_of_lt_succ
      exact Nat.log_lt_of_lt_pow (by positivity) (by
        have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ, pow_succ]; omega)
    have h2 : Nat.log 2 (1 + 1) = 1 := by decide
    omega

/-- Every `InP` language is succeeded upon by `pDiagMart (encodeWordProg p)` for its decider `p`. -/
theorem succeeds_pDiagMart_of_inP {L : Lang} (hL : InP L) :
    ∃ e : ℕ, Succeeds (pDiagMart e) L := by
  rcases hL with ⟨p, c, k, _, hp⟩
  let e := encodeWordProg p
  have hdec : decodeWordProg e = p := decodeWordProg_encodeWordProg p
  have hge1 : ∀ y : Word, 1 ≤ pDiagMult e y (L y) := by
    intro y
    unfold pDiagMult
    rw [hdec]
    by_cases h : y.length < e
    · simp [h]
    · simp only [h, ↓reduceIte]
      cases hev : evalProg emptyOracle (2 ^ y.length) [.word y] p with
      | none => exact le_refl 1
      | some r =>
          rcases r with ⟨rv, tr, rem⟩
          dsimp only
          rcases hp y with ⟨rP, hrP⟩
          have hrv : rv = boolVal (L y) := by
            rcases le_total (2 ^ y.length) (c * (y.length + 1) ^ k) with hle | hle
            · rcases evalProg_mono hle hev with ⟨_, h1, _⟩
              rw [h1] at hrP; simp only [Option.some.injEq, Prod.mk.injEq] at hrP; exact hrP.1
            · rcases evalProg_mono hle hrP with ⟨_, h1, _⟩
              rw [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev; exact hev.1.symm
          rw [hrv, valIsTrue_boolVal]; simp
  rcases poly_eventually_le_two_pow c k with ⟨N0, hN0⟩
  let N := max e N0
  have heq2 : ∀ y : Word, N ≤ y.length → pDiagMult e y (L y) = 2 := by
    intro y hy
    have hy1 : ¬ y.length < e := by omega
    have hle : c * (y.length + 1) ^ k ≤ 2 ^ y.length := hN0 y.length (by omega)
    rcases hp y with ⟨rP, hrP⟩
    rcases evalProg_mono hle hrP with ⟨r', hr', _⟩
    simp only [pDiagMult, hdec, hy1, ↓reduceIte, hr', valIsTrue_boolVal]
  refine ⟨e, fun B => ?_⟩
  let t : ℕ := B.num.natAbs + 1
  have ht : B ≤ (t : ℚ) := by
    have hden1 : (1 : ℚ) ≤ (B.den : ℚ) := by exact_mod_cast B.den_pos
    have hnum : (B.num : ℚ) ≤ (B.num.natAbs : ℚ) := by
      have hInt : B.num ≤ (B.num.natAbs : ℤ) := Int.le_natAbs
      rw [← Int.cast_natCast]
      exact_mod_cast hInt
    have hB : B = (B.num : ℚ) / (B.den : ℚ) := (Rat.num_div_den B).symm
    rw [hB, div_le_iff₀ (by positivity)]
    have hle1 : (B.num.natAbs : ℚ) ≤ (t : ℚ) := by dsimp only [t]; push_cast; linarith
    have hle2 : (t : ℚ) ≤ (t : ℚ) * (B.den : ℚ) := le_mul_of_one_le_right (by positivity) hden1
    linarith
  refine ⟨2 ^ N + t, ?_⟩
  have hlen : (charPrefix L (2 ^ N + t)).length = 2 ^ N + t := charPrefix_length L _
  unfold pDiagMart
  rw [hlen, Finset.prod_range_add]
  have hfirst : (1 : ℚ) ≤ ∏ i ∈ Finset.range (2 ^ N),
      pDiagMult e (natToWord i) ((charPrefix L (2 ^ N + t)).getD i false) := by
    have hprod_ge1 : ∀ (m : ℕ) (f : ℕ → ℚ), (∀ i < m, (1 : ℚ) ≤ f i) →
        (1 : ℚ) ≤ ∏ i ∈ Finset.range m, f i := by
      intro m f hf
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.prod_range_succ]
          have h1 := ih (fun i hi => hf i (by omega))
          have h2 := hf m (by omega)
          nlinarith
    refine hprod_ge1 (2 ^ N) _ fun i hi' => ?_
    have hbit : (charPrefix L (2 ^ N + t)).getD i false = L (natToWord i) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < (charPrefix L (2 ^ N + t)).length),
        charPrefix_getElem]
    rw [hbit]; exact hge1 (natToWord i)
  have hsecond : ∏ j ∈ Finset.range t,
      pDiagMult e (natToWord (2 ^ N + j)) ((charPrefix L (2 ^ N + t)).getD (2 ^ N + j) false) =
      (2 : ℚ) ^ t := by
    have hterm : ∀ j ∈ Finset.range t,
        pDiagMult e (natToWord (2 ^ N + j)) ((charPrefix L (2 ^ N + t)).getD (2 ^ N + j) false) = 2 := by
      intro j hj
      have hj' : j < t := Finset.mem_range.mp hj
      have hbit : (charPrefix L (2 ^ N + t)).getD (2 ^ N + j) false = L (natToWord (2 ^ N + j)) := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 2 ^ N + j < (charPrefix L (2 ^ N + t)).length),
          charPrefix_getElem]
      rw [hbit]
      apply heq2
      rw [natToWord_length_ge_iff]
      have hpos : 1 ≤ 2 ^ N := Nat.one_le_pow _ _ (by omega)
      omega
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  rw [hsecond]
  have h2t : (t : ℚ) ≤ (2 : ℚ) ^ t := by exact_mod_cast nat_le_two_pow t
  have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ t := by positivity
  nlinarith

/-- Helper `WordProg` computing `zerosWord (2 ^ |y|)` from `[.word y]` by `|y|` doublings. -/
def pow2WordProg : WordProg :=
  .repeatW (.mkPair (.var 0) (.constVal (.word [false])))
    (.prim .concatWord (.mkPair (.var 0) (.var 0)))

/-- Fuel correctness of `pow2WordProg` on `[.word y]`:
runs in `≤ (|y| + 1) * (6 * 2 ^ |y| + 15) + 20` fuel. -/
theorem runsIn_pow2WordProg (A : Oracle) (y : Word) :
    RunsIn A [.word y] pow2WordProg ((y.length + 1) * (6 * 2 ^ y.length + 15) + 20)
      (.word (zerosWord (2 ^ y.length))) [] := by
  have hcnt : RunsIn A [.word y] (.mkPair (.var 0) (.constVal (.word [false])))
      (y.length + 10) (.pair (.word y) (.word (zerosWord (2 ^ 0)))) [] := by
    have h := runsIn_mkPair (runsIn_var_eq (A := A) (env := [.word y]) (i := 0) (v := .word y) rfl)
      (runsIn_const A [.word y] (.word [false]))
    simp only [List.append_nil] at h
    refine runsIn_mono h ?_
    simp only [valSize, List.length_singleton]; omega
  have hstep : ∀ j acc, j < y.length → acc = .word (zerosWord (2 ^ j)) →
      ∃ acc' tr', RunsIn A (acc :: [.word y])
        (.prim .concatWord (.mkPair (.var 0) (.var 0))) (6 * 2 ^ y.length + 12) acc' tr' ∧
        acc' = .word (zerosWord (2 ^ (j + 1))) ∧ ∀ q ∈ tr', False := by
    intro j acc hj hacc; subst hacc
    set env1 : List Val := [.word (zerosWord (2 ^ j)), .word y]
    have h1 := runsIn_prim (op := .concatWord)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := env1) (i := 0) (v := .word (zerosWord (2 ^ j))) rfl)
        (runsIn_var_eq (A := A) (env := env1) (i := 0) (v := .word (zerosWord (2 ^ j))) rfl))
    have happ : zerosWord (2 ^ j) ++ zerosWord (2 ^ j) = zerosWord (2 ^ (j + 1)) := by
      simp only [zerosWord, ← List.replicate_add, pow_succ, mul_two]
    simp only [evalPrim, valToWord, List.append_nil, happ] at h1
    refine ⟨_, [], runsIn_mono h1 ?_, rfl, fun _ h => by cases h⟩
    have hp1 : 2 ^ (j + 1) ≤ 2 ^ y.length := Nat.pow_le_pow_right (by omega) (by omega)
    have hp0 : 2 ^ j ≤ 2 ^ y.length := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_append,
      List.length_replicate]
    omega
  rcases runsIn_repeatW (fun j acc => acc = .word (zerosWord (2 ^ j))) (fun _ => False) hcnt rfl hstep
    with ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := by
    cases tr with | nil => rfl | cons q _ => exact False.elim (htrF q (List.mem_cons_self ..))
  subst htr; subst hacc
  refine runsIn_mono hrep ?_
  have h1 : y.length * (6 * 2 ^ y.length + 12 + 1) ≤ y.length * (6 * 2 ^ y.length + 15) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : y.length ≤ 2 ^ y.length := nat_le_two_pow y.length
  have h3 : (y.length + 1) * (6 * 2 ^ y.length + 15) =
      y.length * (6 * 2 ^ y.length + 15) + (6 * 2 ^ y.length + 15) := by ring
  omega

/-- Helper `WordProg` computing `zerosWord (wordToNat x)` from `[.word x]`. -/
def wordToNatUnaryProg : WordProg :=
  .prim .snd (.repeatW (.mkPair (.var 0) (.mkPair (.var 0) (.constVal (.word []))))
    (.letIn (.prim .fst (.var 0))
      (.letIn (.prim .snd (.var 1))
        (.letIn (.prim .concatWord (.mkPair (.var 0) (.var 0)))
          (.letIn (.prim .headWord (.var 2))
            (.mkPair (.prim .tailWord (.var 3))
              (.ite (.prim .eqVal (.mkPair (.var 0) (.constVal (.word [true]))))
                (.prim .consFalse (.prim .consFalse (.var 1)))
                (.prim .consFalse (.var 1)))))))))

/-- Fuel correctness of `wordToNatUnaryProg` on `[.word x]`:
runs in `≤ (|x| + 1) * (20 * 2 ^ (|x| + 1) + 60) + 40` fuel. -/
theorem runsIn_wordToNatUnaryProg (A : Oracle) (x : Word) :
    RunsIn A [.word x] wordToNatUnaryProg
      ((x.length + 1) * (20 * 2 ^ (x.length + 1) + 60) + 40)
      (.word (zerosWord (wordToNat x))) [] := by
  have hcnt : RunsIn A [.word x] (.mkPair (.var 0) (.mkPair (.var 0) (.constVal (.word []))))
      (4 * x.length + 16) (.pair (.word x) (.pair (.word x) (.word []))) [] := by
    have h := runsIn_mkPair (runsIn_var_eq (A := A) (env := [.word x]) (i := 0) (v := .word x) rfl)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := [.word x]) (i := 0) (v := .word x) rfl)
        (runsIn_const A [.word x] (.word [])))
    simp only [List.append_nil] at h
    refine runsIn_mono h ?_; simp only [valSize, List.length_nil]; omega
  set Bstep := 20 * 2 ^ (x.length + 1) + 50
  have hstep : ∀ j acc, j < x.length →
      acc = .pair (.word (x.drop j)) (.word (zerosWord (wordToNat (x.take j)))) →
      ∃ acc' tr', RunsIn A (acc :: [.word x])
        (.letIn (.prim .fst (.var 0))
          (.letIn (.prim .snd (.var 1))
            (.letIn (.prim .concatWord (.mkPair (.var 0) (.var 0)))
              (.letIn (.prim .headWord (.var 2))
                (.mkPair (.prim .tailWord (.var 3))
                  (.ite (.prim .eqVal (.mkPair (.var 0) (.constVal (.word [true]))))
                    (.prim .consFalse (.prim .consFalse (.var 1)))
                    (.prim .consFalse (.var 1)))))))) Bstep acc' tr' ∧
        acc' = .pair (.word (x.drop (j + 1))) (.word (zerosWord (wordToNat (x.take (j + 1))))) ∧
        ∀ q ∈ tr', False := by
    intro j acc hj hacc; subst hacc
    set a := wordToNat (x.take j)
    have ha_lt : a < 2 ^ (x.length + 1) := by
      have h1 := (wordToNat_bounds (x.take j)).2
      have h2 : (x.take j).length ≤ x.length := by simp
      have h3 : 2 ^ ((x.take j).length + 1) ≤ 2 ^ (x.length + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hdrop : x.drop j = x[j] :: x.drop (j + 1) := List.drop_eq_getElem_cons hj
    have htake : wordToNat (x.take (j + 1)) = 2 * a + if x[j] then 2 else 1 := by
      rw [List.take_succ_eq_append_getElem hj, wordToNat_append_singleton]
    have hxlen : x.length ≤ 2 ^ (x.length + 1) :=
      le_trans (nat_le_two_pow x.length) (Nat.pow_le_pow_right (by omega) (by omega))
    set e0 : List Val := [.pair (.word (x.drop j)) (.word (zerosWord a)), .word x]
    have h0 := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := e0) (i := 0)
      (v := .pair (.word (x.drop j)) (.word (zerosWord a))) rfl)
    simp only [evalPrim] at h0
    set e1 : List Val := .word (x.drop j) :: e0
    have h1 := runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := e1) (i := 1)
      (v := .pair (.word (x.drop j)) (.word (zerosWord a))) rfl)
    simp only [evalPrim] at h1
    set e2 : List Val := .word (zerosWord a) :: e1
    have h2 := runsIn_prim (op := .concatWord)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := e2) (i := 0) (v := .word (zerosWord a)) rfl)
        (runsIn_var_eq (A := A) (env := e2) (i := 0) (v := .word (zerosWord a)) rfl))
    have h2a : zerosWord a ++ zerosWord a = zerosWord (2 * a) := by
      simp only [zerosWord, ← List.replicate_add, two_mul]
    simp only [evalPrim, valToWord, List.append_nil, h2a] at h2
    set e3 : List Val := .word (zerosWord (2 * a)) :: e2
    have h3 := runsIn_prim (op := .headWord) (runsIn_var_eq (A := A) (env := e3) (i := 2)
      (v := .word (x.drop j)) rfl)
    have hhead : evalPrim .headWord (.word (x.drop j)) = .word [x[j]] := by
      rw [evalPrim, valToWord, hdrop]
    rw [hhead] at h3
    set e4 : List Val := .word [x[j]] :: e3
    have htail := runsIn_prim (op := .tailWord) (runsIn_var_eq (A := A) (env := e4) (i := 3)
      (v := .word (x.drop j)) rfl)
    have htailEq : evalPrim .tailWord (.word (x.drop j)) = .word (x.drop (j + 1)) := by
      rw [evalPrim, valToWord, hdrop]; rfl
    rw [htailEq] at htail
    have heq := runsIn_prim (op := .eqVal)
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := e4) (i := 0) (v := .word [x[j]]) rfl)
        (runsIn_const A e4 (.word [true])))
    simp only [List.append_nil] at heq
    have hbr : RunsIn A e4
        (if valIsTrue (evalPrim .eqVal (.pair (.word [x[j]]) (.word [true]))) then
          .prim .consFalse (.prim .consFalse (.var 1)) else .prim .consFalse (.var 1))
        (4 * a + 10) (.word (zerosWord (wordToNat (x.take (j + 1))))) [] := by
      rw [htake]
      cases hxj : x[j] with
      | true =>
          simp only [evalPrim, decide_true, valIsTrue_boolVal, ↓reduceIte]
          have hc := runsIn_prim (op := .consFalse) (runsIn_prim (op := .consFalse)
            (runsIn_var_eq (A := A) (env := e4) (i := 1) (v := .word (zerosWord (2 * a))) rfl))
          have hzw : false :: false :: zerosWord (2 * a) = zerosWord (2 * a + 2) := rfl
          simp only [evalPrim, valToWord, hzw] at hc
          refine runsIn_mono hc ?_
          simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_cons,
            List.length_replicate]; omega
      | false =>
          have hne : Val.word [false] ≠ Val.word [true] := by decide
          simp only [evalPrim, decide_eq_false hne, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
          have hc := runsIn_prim (op := .consFalse)
            (runsIn_var_eq (A := A) (env := e4) (i := 1) (v := .word (zerosWord (2 * a))) rfl)
          have hzw : false :: zerosWord (2 * a) = zerosWord (2 * a + 1) := rfl
          simp only [evalPrim, valToWord, hzw] at hc
          refine runsIn_mono hc ?_
          simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_cons,
            List.length_replicate]; omega
    have hite := runsIn_ite heq hbr
    have hpair := runsIn_mkPair htail hite
    have hfull := runsIn_letIn h0 (runsIn_letIn h1 (runsIn_letIn h2 (runsIn_letIn h3 hpair)))
    simp only [List.append_nil] at hfull
    refine ⟨_, [], runsIn_mono hfull ?_, rfl, fun _ h => by cases h⟩
    have hpcEq := (primCost_bool_le (.pair (.word [x[j]]) (.word [true]))).2.2.1
    have hpcH : primCost .headWord (.word (x.drop j)) = 2 := by
      simp [primCost, hhead, valSize]
    have hpcT : primCost .tailWord (.word (x.drop j)) = (x.drop (j + 1)).length + 1 := by
      simp [primCost, htailEq, valSize]
    have hpcF : primCost .fst (.pair (.word (x.drop j)) (.word (zerosWord a))) = (x.drop j).length + 1 := rfl
    have hpcS : primCost .snd (.pair (.word (x.drop j)) (.word (zerosWord a))) = a + 1 := by
      simp [primCost, evalPrim, valSize, zerosWord]
    have hpcC : primCost .concatWord (.pair (.word (zerosWord a)) (.word (zerosWord a))) = 2 * a + 1 := by
      simp [primCost, evalPrim, valToWord, valSize, zerosWord]; omega
    rw [hpcH, hpcT, hpcF, hpcS, hpcC]
    have hwt : wordToNat (x.take (j + 1)) ≤ 2 * a + 2 := by rw [htake]; cases x[j] <;> simp
    simp only [valSize, zerosWord, List.length_replicate, List.length_drop, List.length_singleton, Bstep]
    omega
  rcases runsIn_repeatW
    (fun j acc => acc = .pair (.word (x.drop j)) (.word (zerosWord (wordToNat (x.take j)))))
    (fun _ => False) hcnt (by simp [zerosWord, wordToNat]) hstep with ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := by
    cases tr with | nil => rfl | cons q _ => exact False.elim (htrF q (List.mem_cons_self ..))
  subst htr; subst hacc
  simp only [List.take_length, List.drop_length, List.nil_append] at hrep
  have hsnd := runsIn_prim (op := .snd) hrep
  simp only [evalPrim] at hsnd
  refine runsIn_mono hsnd ?_
  have hwx : wordToNat x < 2 ^ (x.length + 1) := by have := (wordToNat_bounds x).2; omega
  have hxlen : x.length ≤ 2 ^ (x.length + 1) :=
    le_trans (nat_le_two_pow x.length) (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : x.length * (Bstep + 1) ≤ x.length * (20 * 2 ^ (x.length + 1) + 60) :=
    Nat.mul_le_mul_left _ (by dsimp only [Bstep]; omega)
  have h2 : (x.length + 1) * (20 * 2 ^ (x.length + 1) + 60) =
      x.length * (20 * 2 ^ (x.length + 1) + 60) + (20 * 2 ^ (x.length + 1) + 60) := by ring
  simp only [primCost, evalPrim, valSize, zerosWord, List.length_replicate]
  omega

/-- **Universal `E`-Time Diagonalization over `P` (`hasEMeasureZero_inP`):**
The class `InP` has Lutz `E`-measure zero (`HasEMeasureZero InP`), computed by an explicit
`EMeasureMartingale` running in fuel `2 ^ (16 * (|x| + 1))`. -/
theorem hasEMeasureZero_inP : HasEMeasureZero InP := by
  let stepInner : WordProg :=
    .letIn (.prim .fst (.var 0))
      (.letIn (.prim .snd (.var 1))
        (.letIn
          (.ite (.prim .ltWord (.mkPair (.prim .wordLenUnary (.var 1)) (.var 4)))
            (.constVal (.rat 1))
            (.letIn (.call (.var 1) pow2WordProg)
              (.letIn (.simProg (.mkPair (.var 6) (.mkPair (.var 2) (.mkPair (.constVal .nil) (.var 0)))))
                (.ite (.var 0)
                  (.letIn (.prim .snd (.var 0))
                    (.letIn (.query (.var 4))
                      (.ite (.var 0)
                        (.ite (.var 1) (.constVal (.rat 2)) (.constVal (.rat 0)))
                        (.ite (.var 1) (.constVal (.rat 0)) (.constVal (.rat 2))))))
                  (.constVal (.rat 1))))))
          (.mkPair (.prim .nextW (.var 2)) (.prim .ratMul (.mkPair (.var 1) (.var 0))))))
  let innerProg : WordProg :=
    .letIn (.prim .fst (.var 0))
      (.letIn (.prim .fst (.prim .snd (.var 1)))
        (.letIn (.prim .snd (.prim .snd (.var 2)))
          (.prim .snd (.repeatW (.mkPair (.var 0) (.mkPair (.constVal (.word [])) (.constVal (.rat 1))))
            stepInner))))
  let stepOuter : WordProg :=
    .letIn (.prim .fst (.var 0))
      (.letIn (.prim .fst (.prim .snd (.var 1)))
        (.letIn (.prim .fst (.prim .snd (.prim .snd (.var 2))))
          (.letIn (.prim .snd (.prim .snd (.prim .snd (.var 3))))
            (.letIn (.prim .ratMul (.mkPair (.constVal (.rat (1 / 2))) (.var 1)))
              (.letIn (.call (.mkPair (.var 4) (.mkPair (.var 3) (.var 6))) innerProg)
                (.mkPair (.prim .nextW (.var 5))
                  (.mkPair (.prim .consFalse (.var 4))
                    (.mkPair (.var 1)
                      (.prim .ratAdd (.mkPair (.var 2)
                        (.prim .ratMul (.mkPair (.var 1) (.var 0)))))))))))))
  let progE : WordProg :=
    .letIn wordToNatUnaryProg
      (.letIn
        (.repeatW (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 1)))
          (.mkPair (.constVal (.word []))
            (.mkPair (.constVal (.word []))
              (.mkPair (.constVal (.rat 1)) (.constVal (.rat 0)))))) stepOuter)
        (.prim .ratAdd (.mkPair (.prim .snd (.prim .snd (.prim .snd (.var 0))))
          (.prim .fst (.prim .snd (.prim .snd (.var 0)))))))
  refine ⟨⟨unionRatMartingale pDiagMart, isMartingale_unionRatMartingale isMartingale_pDiagMart,
    progE, 16, fun L x => ?_⟩, fun L hL => ?_⟩
  · set n := x.length + 1
    set N := 2 ^ n
    set w := charPrefix L (wordToNat x)
    have hwx : wordToNat x < N := by have := (wordToNat_bounds x).2; dsimp only [N, n]; omega
    have hnN : n ≤ N := nat_le_two_pow n
    have hN2 : 2 ≤ N := by
      have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hsz0 : ratSize 0 ≤ 4 := le_trans (ratSize_le_ratMaxLog 0) (by simp [ratMaxLog]; decide)
    have hsz1 : ratSize 1 ≤ 4 := le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
    have hsz2 : ratSize 2 ≤ 4 := le_trans (ratSize_le_ratMaxLog 2) (by simp [ratMaxLog]; decide)
    have hszHalf : ratSize (1 / 2 : ℚ) ≤ 6 :=
      le_trans (ratSize_le_ratMaxLog _) (by have h := ratMaxLog_half_pow 1; simp only [pow_one] at h; omega)
    have hlen_le_nat : ∀ k : ℕ, (natToWord k).length ≤ k := by
      intro k
      have hk : ∀ m : ℕ, m ≤ 2 ^ m - 1 := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
            rw [pow_succ]; omega
      have h1 := (wordToNat_bounds (natToWord k)).1
      rw [wordToNat_natToWord] at h1
      exact le_trans (hk _) h1
    -- Step A: `innerProg` computes `pDiagMart e w` in `≤ 40 * n * N * N + 300 * N` fuel
    set BstepIn := 56 * n * N + 320
    set Binner := N * (BstepIn + 1) + 12 * N + 80
    have hinner : ∀ e : ℕ, e ≤ x.length → ∃ trIn,
        RunsIn L [.pair (.word (natToWord e)) (.pair (.word (zerosWord e)) (.word (zerosWord (wordToNat x))))]
          innerProg Binner (.rat (pDiagMart e w)) trIn ∧
        ∀ q ∈ trIn, wordToNat q < wordToNat x := by
      intro e he
      have heLen : (natToWord e).length ≤ e := hlen_le_nat e
      set vArg := Val.pair (.word (natToWord e)) (.pair (.word (zerosWord e)) (.word (zerosWord (wordToNat x))))
      have h0 := runsIn_prim (op := .fst) (runsIn_var_eq (A := L) (env := [vArg]) (i := 0) (v := vArg) rfl)
      simp only [evalPrim] at h0
      set u1 : List Val := [.word (natToWord e), vArg]
      have h1 := runsIn_prim (op := .fst) (runsIn_prim (op := .snd)
        (runsIn_var_eq (A := L) (env := u1) (i := 1) (v := vArg) rfl))
      simp only [evalPrim] at h1
      set u2 : List Val := .word (zerosWord e) :: u1
      have h2 := runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
        (runsIn_var_eq (A := L) (env := u2) (i := 2) (v := vArg) rfl))
      simp only [evalPrim] at h2
      set u3 : List Val := .word (zerosWord (wordToNat x)) :: u2
      have hcntIn : RunsIn L u3 (.mkPair (.var 0) (.mkPair (.constVal (.word [])) (.constVal (.rat 1))))
          (2 * N + 30) (.pair (.word (zerosWord (wordToNat x))) (.pair (.word []) (.rat 1))) [] := by
        have h := runsIn_mkPair (runsIn_var_eq (A := L) (env := u3) (i := 0) (v := .word (zerosWord (wordToNat x))) rfl)
          (runsIn_mkPair (runsIn_const L u3 (.word [])) (runsIn_const L u3 (.rat 1)))
        simp only [List.append_nil] at h
        refine runsIn_mono h ?_; simp only [valSize, zerosWord, List.length_replicate, List.length_nil]; omega
      have hstepIn : ∀ i acc, i < wordToNat x →
          acc = .pair (.word (natToWord i)) (.rat (pDiagMart e (charPrefix L i))) →
          ∃ acc' tr', RunsIn L (acc :: u3) stepInner BstepIn acc' tr' ∧
            acc' = .pair (.word (natToWord (i + 1))) (.rat (pDiagMart e (charPrefix L (i + 1)))) ∧
            ∀ q ∈ tr', wordToNat q < wordToNat x := by
        intro i acc hi hacc; subst hacc
        set y := natToWord i
        have hyx : wordToNat y < wordToNat x := by simp [y, wordToNat_natToWord, hi]
        have hyLen : y.length ≤ x.length := length_le_of_wordToNat_le (Nat.le_of_lt hyx)
        have h2y : 2 ^ y.length ≤ N := Nat.pow_le_pow_right (by omega) (by omega)
        set qi := pDiagMart e (charPrefix L i)
        have hszQi : ratSize qi ≤ 2 * N + 6 :=
          le_trans (ratSize_le_ratMaxLog qi) (by
            have h := ratMaxLog_pDiagMart_le e (charPrefix L i)
            rw [charPrefix_length] at h; dsimp only [qi]; omega)
        set qi1 := pDiagMart e (charPrefix L (i + 1))
        have hszQi1 : ratSize qi1 ≤ 2 * N + 8 :=
          le_trans (ratSize_le_ratMaxLog qi1) (by
            have h := ratMaxLog_pDiagMart_le e (charPrefix L (i + 1))
            rw [charPrefix_length] at h; dsimp only [qi1]; omega)
        have hqEq : qi * pDiagMult e y (L y) = qi1 := by
          dsimp only [qi, qi1, y]
          rw [charPrefix_succ, pDiagMart_append_singleton, charPrefix_length]
        have hnextY : nextWord y = natToWord (i + 1) := by
          simp [nextWord, y, wordToNat_natToWord]
        have hnyLen : (natToWord (i + 1)).length ≤ x.length + 1 := by
          rw [← hnextY]; exact le_trans (nextWord_length_le y) (by omega)
        set s0 : List Val := .pair (.word y) (.rat qi) :: u3
        have hs0 := runsIn_prim (op := .fst) (runsIn_var_eq (A := L) (env := s0) (i := 0)
          (v := .pair (.word y) (.rat qi)) rfl)
        simp only [evalPrim] at hs0
        set s1 : List Val := .word y :: s0
        have hs1 := runsIn_prim (op := .snd) (runsIn_var_eq (A := L) (env := s1) (i := 1)
          (v := .pair (.word y) (.rat qi)) rfl)
        simp only [evalPrim] at hs1
        set s2 : List Val := .rat qi :: s1
        have hlt := runsIn_prim (op := .ltWord) (runsIn_mkPair
          (runsIn_prim (op := .wordLenUnary) (runsIn_var_eq (A := L) (env := s2) (i := 1) (v := .word y) rfl))
          (runsIn_var_eq (A := L) (env := s2) (i := 4) (v := .word (zerosWord e)) rfl))
        simp only [List.append_nil] at hlt
        have hltIff : wordToNat (zerosWord y.length) < wordToNat (zerosWord e) ↔ y.length < e := by
          rw [wordToNat_zerosWord, wordToNat_zerosWord]
          constructor
          · intro hltW; by_contra hge; push Not at hge
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge; omega
          · intro hltL
            have h1 : 2 ^ (y.length + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) hltL
            have h2 : 1 ≤ 2 ^ y.length := Nat.one_le_pow _ _ (by omega)
            rw [pow_succ] at h1; omega
        have hmult : ∃ trM, RunsIn L s2
            (.ite (.prim .ltWord (.mkPair (.prim .wordLenUnary (.var 1)) (.var 4)))
              (.constVal (.rat 1))
              (.letIn (.call (.var 1) pow2WordProg)
                (.letIn (.simProg (.mkPair (.var 6) (.mkPair (.var 2) (.mkPair (.constVal .nil) (.var 0)))))
                  (.ite (.var 0)
                    (.letIn (.prim .snd (.var 0))
                      (.letIn (.query (.var 4))
                        (.ite (.var 0)
                          (.ite (.var 1) (.constVal (.rat 2)) (.constVal (.rat 0)))
                          (.ite (.var 1) (.constVal (.rat 0)) (.constVal (.rat 2))))))
                    (.constVal (.rat 1))))))
            (40 * n * N + 200) (.rat (pDiagMult e y (L y))) trM ∧
            ∀ q ∈ trM, wordToNat q < wordToNat x := by
          by_cases hye : y.length < e
          · have hcmp : wordToNat (zerosWord y.length) < wordToNat (zerosWord e) := hltIff.mpr hye
            have hmEq : pDiagMult e y (L y) = 1 := by simp [pDiagMult, hye]
            refine ⟨[] ++ [], runsIn_mono (by
              rw [hmEq]
              exact runsIn_ite hlt (by
                simp only [evalPrim, valToWord, hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]
                exact runsIn_const L s2 (.rat 1))) ?_, fun _ h => by simp at h⟩
            have hpcL := (primCost_bool_le (.pair (.word (zerosWord y.length)) (.word (zerosWord e)))).1
            have hpcW : primCost .wordLenUnary (.word y) = y.length + 1 := by
              simp [primCost, evalPrim, valToWord, valSize, zerosWord]
            rw [hpcW]; simp only [evalPrim, valToWord, valSize, zerosWord, List.length_replicate] at hpcL ⊢
            have h40 : 40 * n * N = 40 * (n * N) := by ring
            have : n * N ≥ N := Nat.le_mul_of_pos_left N (by omega)
            omega
          · have hcmp : ¬ wordToNat (zerosWord y.length) < wordToNat (zerosWord e) :=
              fun h => hye (hltIff.mp h)
            have hpowCall := runsIn_call (runsIn_var_eq (A := L) (env := s2) (i := 1) (v := .word y) rfl)
              (runsIn_pow2WordProg L y)
            set s3 : List Val := .word (zerosWord (2 ^ y.length)) :: s2
            have hsimArg := runsIn_mkPair
              (runsIn_var_eq (A := L) (env := s3) (i := 6) (v := .word (natToWord e)) rfl)
              (runsIn_mkPair (runsIn_var_eq (A := L) (env := s3) (i := 2) (v := .word y) rfl)
                (runsIn_mkPair (runsIn_const L s3 .nil)
                  (runsIn_var_eq (A := L) (env := s3) (i := 0) (v := .word (zerosWord (2 ^ y.length))) rfl)))
            simp only [List.append_nil] at hsimArg
            have hsim := runsIn_simProg hsimArg
            have hlenBud : (zerosWord (2 ^ y.length)).length = 2 ^ y.length := List.length_replicate
            have heCode : wordToNat (natToWord e) = e := wordToNat_natToWord e
            have hnilOrb : lookupTable (decodeTable .nil) = emptyOracle := rfl
            rw [hlenBud, heCode, hnilOrb] at hsim
            cases hev : evalProg emptyOracle (2 ^ y.length) [.word y] (decodeWordProg e) with
            | none =>
                rw [hev] at hsim
                have hmEq : pDiagMult e y (L y) = 1 := by simp [pDiagMult, hye, hev]
                set s4 : List Val := .nil :: s3
                have hiteS := runsIn_ite
                  (t := .letIn (.prim .snd (.var 0))
                    (.letIn (.query (.var 4))
                      (.ite (.var 0)
                        (.ite (.var 1) (.constVal (.rat 2)) (.constVal (.rat 0)))
                        (.ite (.var 1) (.constVal (.rat 0)) (.constVal (.rat 2))))))
                  (runsIn_var_eq (A := L) (env := s4) (i := 0) (v := .nil) rfl)
                  (by simp only [valIsTrue, Bool.false_eq_true, ↓reduceIte]; exact runsIn_const L s4 (.rat 1))
                have helse := runsIn_letIn hpowCall (runsIn_letIn hsim hiteS)
                have hite := runsIn_ite (t := .constVal (.rat 1)) hlt (by
                  simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal,
                    Bool.false_eq_true, ↓reduceIte]; exact helse)
                simp only [List.append_nil] at hite
                refine ⟨[], runsIn_mono (by rw [hmEq]; exact hite) ?_, fun _ h => by cases h⟩
                have hpcL := (primCost_bool_le (.pair (.word (zerosWord y.length)) (.word (zerosWord e)))).1
                have hpcW : primCost .wordLenUnary (.word y) = y.length + 1 := by
                  simp [primCost, evalPrim, valToWord, valSize, zerosWord]
                rw [hpcW]; simp only [evalPrim, valToWord, valSize, zerosWord, List.length_replicate] at hpcL ⊢
                have hmulY : (y.length + 1) * (6 * 2 ^ y.length + 15) ≤ n * (6 * N + 15) :=
                  Nat.mul_le_mul (by omega) (by omega)
                have hmulExp : n * (6 * N + 15) = 6 * (n * N) + 15 * n := by ring
                have h40 : 40 * n * N = 40 * (n * N) := by ring
                have hN_le : N ≤ n * N := Nat.le_mul_of_pos_left N (by omega)
                have h2y_mul : 2 ^ y.length * (1 + 1) = 2 * 2 ^ y.length := by ring
                omega
            | some rres =>
                rcases rres with ⟨rv, trs, rs⟩
                rw [hev] at hsim
                have hmEq : pDiagMult e y (L y) = if L y = valIsTrue rv then 2 else 0 := by
                  simp [pDiagMult, hye, hev]
                have hszRv : valSize rv ≤ n + 2 ^ y.length := by
                  have h := evalProg_valSize_le hev
                  simp only [valSize, maxEnvSize] at h; omega
                set s4 : List Val := .pair (.word [true]) rv :: s3
                have hpred := runsIn_prim (op := .snd) (runsIn_var_eq (A := L) (env := s4) (i := 0)
                  (v := .pair (.word [true]) rv) rfl)
                simp only [evalPrim] at hpred
                set s5 : List Val := rv :: s4
                have hqry := runsIn_query (runsIn_var_eq (A := L) (env := s5) (i := 4) (v := .word y) rfl)
                simp only [valToWord] at hqry
                set s6 : List Val := boolVal (L y) :: s5
                have hinnerIte : RunsIn L s6
                    (.ite (.var 0)
                      (.ite (.var 1) (.constVal (.rat 2)) (.constVal (.rat 0)))
                      (.ite (.var 1) (.constVal (.rat 0)) (.constVal (.rat 2))))
                    10 (.rat (if L y = valIsTrue rv then 2 else 0)) [] := by
                  have hv0 := runsIn_var_eq (A := L) (env := s6) (i := 0) (v := boolVal (L y)) rfl
                  have hv1 := runsIn_var_eq (A := L) (env := s6) (i := 1) (v := rv) rfl
                  cases hLy : L y <;> cases hrv : valIsTrue rv
                  · have h1 := runsIn_ite (t := .constVal (.rat 0)) hv1
                      (by simp only [hrv, Bool.false_eq_true, ↓reduceIte]; exact runsIn_const L s6 (.rat 2))
                    have h2 := runsIn_ite (t := .ite (.var 1) (.constVal (.rat 2)) (.constVal (.rat 0))) hv0
                      (by simp only [hLy, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]; exact h1)
                    exact runsIn_mono h2 (by simp [valSize]; omega)
                  · have h1 := runsIn_ite (e := .constVal (.rat 2)) hv1
                      (by simp only [hrv, ↓reduceIte]; exact runsIn_const L s6 (.rat 0))
                    have h2 := runsIn_ite (t := .ite (.var 1) (.constVal (.rat 2)) (.constVal (.rat 0))) hv0
                      (by simp only [hLy, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]; exact h1)
                    exact runsIn_mono h2 (by simp [valSize]; omega)
                  · have h1 := runsIn_ite (t := .constVal (.rat 2)) hv1
                      (by simp only [hrv, Bool.false_eq_true, ↓reduceIte]; exact runsIn_const L s6 (.rat 0))
                    have h2 := runsIn_ite (e := .ite (.var 1) (.constVal (.rat 0)) (.constVal (.rat 2))) hv0
                      (by simp only [hLy, valIsTrue_boolVal, ↓reduceIte]; exact h1)
                    exact runsIn_mono h2 (by simp [valSize]; omega)
                  · have h1 := runsIn_ite (e := .constVal (.rat 0)) hv1
                      (by simp only [hrv, ↓reduceIte]; exact runsIn_const L s6 (.rat 2))
                    have h2 := runsIn_ite (e := .ite (.var 1) (.constVal (.rat 0)) (.constVal (.rat 2))) hv0
                      (by simp only [hLy, valIsTrue_boolVal, ↓reduceIte]; exact h1)
                    exact runsIn_mono h2 (by simp [valSize]; omega)
                have hthenS := runsIn_letIn hpred (runsIn_letIn hqry hinnerIte)
                have hiteS := runsIn_ite (e := .constVal (.rat 1))
                  (runsIn_var_eq (A := L) (env := s4) (i := 0) (v := .pair (.word [true]) rv) rfl)
                  (by simp only [valIsTrue, ↓reduceIte]; exact hthenS)
                have helse := runsIn_letIn hpowCall (runsIn_letIn hsim hiteS)
                have hite := runsIn_ite (t := .constVal (.rat 1)) hlt (by
                  simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal,
                    Bool.false_eq_true, ↓reduceIte]; exact helse)
                simp only [List.nil_append, List.append_nil] at hite
                refine ⟨[y], runsIn_mono (by rw [hmEq]; exact hite) ?_,
                  fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact hyx⟩
                have hpcL := (primCost_bool_le (.pair (.word (zerosWord y.length)) (.word (zerosWord e)))).1
                have hpcW : primCost .wordLenUnary (.word y) = y.length + 1 := by
                  simp [primCost, evalPrim, valToWord, valSize, zerosWord]
                have hpcSnd : primCost .snd (.pair (.word [true]) rv) = valSize rv := rfl
                rw [hpcW, hpcSnd]
                simp only [evalPrim, valToWord, valSize, zerosWord, List.length_replicate] at hpcL ⊢
                have hmulY : (y.length + 1) * (6 * 2 ^ y.length + 15) ≤ n * (6 * N + 15) :=
                  Nat.mul_le_mul (by omega) (by omega)
                have hmulExp : n * (6 * N + 15) = 6 * (n * N) + 15 * n := by ring
                have h40 : 40 * n * N = 40 * (n * N) := by ring
                have hN_le : N ≤ n * N := Nat.le_mul_of_pos_left N (by omega)
                have h2y_mul : 2 ^ y.length * (1 + 1) = 2 * 2 ^ y.length := by ring
                omega
        rcases hmult with ⟨trM, hrunM, htrM⟩
        set s3 : List Val := .rat (pDiagMult e y (L y)) :: s2
        have hszMult : ratSize (pDiagMult e y (L y)) ≤ 4 := by
          unfold pDiagMult
          by_cases h : y.length < e
          · simp [h, hsz1]
          · simp only [h, ↓reduceIte]
            cases evalProg emptyOracle (2 ^ y.length) [.word y] (decodeWordProg e) with
            | none => exact hsz1
            | some r => rcases r with ⟨rv, _, _⟩; dsimp only; split_ifs <;> assumption
        have hnx := runsIn_prim (op := .nextW) (runsIn_var_eq (A := L) (env := s3) (i := 2) (v := .word y) rfl)
        have hmul := runsIn_prim (op := .ratMul) (runsIn_mkPair
          (runsIn_var_eq (A := L) (env := s3) (i := 1) (v := .rat qi) rfl)
          (runsIn_var_eq (A := L) (env := s3) (i := 0) (v := .rat (pDiagMult e y (L y))) rfl))
        have hout := runsIn_mkPair hnx hmul
        simp only [evalPrim, valToWord, valToRat, hnextY, hqEq, List.append_nil] at hout
        have hfull := runsIn_letIn hs0 (runsIn_letIn hs1 (runsIn_letIn hrunM hout))
        simp only [List.nil_append, List.append_nil] at hfull
        refine ⟨_, trM, runsIn_mono hfull ?_, rfl, htrM⟩
        have hpcF : primCost .fst (.pair (.word y) (.rat qi)) = y.length + 1 := rfl
        have hpcS : primCost .snd (.pair (.word y) (.rat qi)) = ratSize qi := rfl
        have hpcN : primCost .nextW (.word y) = (natToWord (i + 1)).length + 1 := by
          simp [primCost, evalPrim, valToWord, hnextY, valSize]
        have hpcM : primCost .ratMul (.pair (.rat qi) (.rat (pDiagMult e y (L y)))) = ratSize qi1 := by
          simp [primCost, evalPrim, valToRat, hqEq, valSize]
        rw [hpcF, hpcS, hpcN, hpcM]
        have hN_le : N ≤ n * N := Nat.le_mul_of_pos_left N (by omega)
        have h40 : 40 * n * N = 40 * (n * N) := by ring
        have h56 : 56 * n * N = 56 * (n * N) := by ring
        simp only [valSize, BstepIn]; omega
      rcases runsIn_repeatW
        (fun i acc => acc = .pair (.word (natToWord i)) (.rat (pDiagMart e (charPrefix L i))))
        (fun q => wordToNat q < wordToNat x) hcntIn
        (by
          have h0 : natToWord 0 = [] := natToWord_wordToNat []
          have hp0 : pDiagMart e (charPrefix L 0) = 1 := by simp [pDiagMart]
          rw [h0, hp0])
        (fun i acc hi hinv => hstepIn i acc (by simpa [zerosWord] using hi) hinv)
        with ⟨accE, trIn, hrepIn, haccE, htrIn⟩
      subst haccE
      have hlenW : (zerosWord (wordToNat x)).length = wordToNat x := List.length_replicate
      rw [hlenW, List.nil_append] at hrepIn
      have hsndIn := runsIn_prim (op := .snd) hrepIn
      simp only [evalPrim] at hsndIn
      have hfullIn := runsIn_letIn h0 (runsIn_letIn h1 (runsIn_letIn h2 hsndIn))
      simp only [List.nil_append] at hfullIn
      refine ⟨trIn, runsIn_mono hfullIn ?_, htrIn⟩
      have hszW : ratSize (pDiagMart e w) ≤ 2 * N + 6 :=
        le_trans (ratSize_le_ratMaxLog _) (by
          have h := ratMaxLog_pDiagMart_le e w; rw [charPrefix_length] at h; omega)
      have hmulW : wordToNat x * (BstepIn + 1) ≤ N * (BstepIn + 1) := Nat.mul_le_mul_right _ (by omega)
      have hpcF0 : primCost .fst vArg = (natToWord e).length + 1 := rfl
      have hpcS0 : primCost .snd vArg = valSize (.pair (.word (zerosWord e)) (.word (zerosWord (wordToNat x)))) := rfl
      have hpcF1 : primCost .fst (.pair (.word (zerosWord e)) (.word (zerosWord (wordToNat x)))) = e + 1 := by
        simp [primCost, evalPrim, valSize, zerosWord]
      have hpcS1 : primCost .snd (.pair (.word (zerosWord e)) (.word (zerosWord (wordToNat x)))) = wordToNat x + 1 := by
        simp [primCost, evalPrim, valSize, zerosWord]
      have hpcSE : primCost .snd (.pair (.word (natToWord (wordToNat x))) (.rat (pDiagMart e w))) =
          ratSize (pDiagMart e w) := rfl
      rw [hpcF0, hpcS0, hpcF1, hpcS1, hpcSE]
      simp only [valSize, zerosWord, List.length_replicate, Binner]; omega
    -- Step B: Outer loop over `e = 0 .. x.length` accumulating `unionRatMartingale pDiagMart w`
    set S : ℕ → ℚ := fun m => ∑ j ∈ Finset.range m, ((1 / 2 : ℚ) ^ (j + 1)) * pDiagMart j w
    have hmlS : ∀ m ≤ n, ratMaxLog (S m) ≤ m * (2 * N + 10) + 1 := by
      intro m hm; induction m with
      | zero => simp [S, ratMaxLog]; decide
      | succ t ih =>
          have iht := ih (by omega)
          rw [show S (t + 1) = S t + ((1 / 2 : ℚ) ^ (t + 1)) * pDiagMart t w by
            simp [S, Finset.sum_range_succ]]
          have h1 := ratMaxLog_add_le (S t) (((1 / 2 : ℚ) ^ (t + 1)) * pDiagMart t w)
          have h2 := ratMaxLog_mul_le ((1 / 2 : ℚ) ^ (t + 1)) (pDiagMart t w)
          have h3 := ratMaxLog_half_pow (t + 1)
          have h4 := ratMaxLog_pDiagMart_le t w
          rw [charPrefix_length] at h4
          have hmul : (t + 1) * (2 * N + 10) = t * (2 * N + 10) + (2 * N + 10) := by ring
          omega
    set envW : List Val := [.word (zerosWord (wordToNat x)), .word x]
    have hcntOut : RunsIn L envW
        (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 1)))
          (.mkPair (.constVal (.word []))
            (.mkPair (.constVal (.word []))
              (.mkPair (.constVal (.rat 1)) (.constVal (.rat 0))))))
        (4 * n + 80)
        (.pair (.word (zerosWord n))
          (.pair (.word []) (.pair (.word []) (.pair (.rat 1) (.rat 0))))) [] := by
      have h1 := runsIn_prim (op := .consFalse) (runsIn_prim (op := .wordLenUnary)
        (runsIn_var_eq (A := L) (env := envW) (i := 1) (v := .word x) rfl))
      have h2 := runsIn_mkPair (runsIn_const L envW (.word []))
        (runsIn_mkPair (runsIn_const L envW (.word []))
          (runsIn_mkPair (runsIn_const L envW (.rat 1)) (runsIn_const L envW (.rat 0))))
      have h3 := runsIn_mkPair h1 h2
      have hzw : false :: zerosWord x.length = zerosWord n := rfl
      simp only [evalPrim, valToWord, List.append_nil, hzw] at h3
      refine runsIn_mono h3 ?_
      simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_cons,
        List.length_replicate, List.length_nil]; omega
    set BstepOut := Binner + 80 * n * N + 400 * n + 400
    have hstepOut : ∀ e acc, e < n →
        acc = .pair (.word (natToWord e))
          (.pair (.word (zerosWord e)) (.pair (.rat ((1 / 2 : ℚ) ^ e)) (.rat (S e)))) →
        ∃ acc' tr', RunsIn L (acc :: envW) stepOuter BstepOut acc' tr' ∧
          acc' = .pair (.word (natToWord (e + 1)))
            (.pair (.word (zerosWord (e + 1))) (.pair (.rat ((1 / 2 : ℚ) ^ (e + 1))) (.rat (S (e + 1))))) ∧
          ∀ q ∈ tr', wordToNat q < wordToNat x := by
      intro e acc he hacc; subst hacc
      have heLen : (natToWord e).length ≤ e := hlen_le_nat e
      have hne1 : nextWord (natToWord e) = natToWord (e + 1) := by
        simp [nextWord, wordToNat_natToWord]
      have hne1Len : (natToWord (e + 1)).length ≤ n := by
        rw [← hne1]; exact le_trans (nextWord_length_le _) (by omega)
      have hszPe : ratSize ((1 / 2 : ℚ) ^ e) ≤ 2 * n + 4 :=
        le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_half_pow e; omega)
      have hszPe1 : ratSize ((1 / 2 : ℚ) ^ (e + 1)) ≤ 2 * n + 4 :=
        le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_half_pow (e + 1); omega)
      have hszSe : ratSize (S e) ≤ 4 * (n * N) + 20 * n + 4 :=
        le_trans (ratSize_le_ratMaxLog _) (by
          have h := hmlS e (by omega)
          have h1 : e * (2 * N + 10) ≤ n * (2 * N + 10) := Nat.mul_le_mul_right _ (by omega)
          have h2 : n * (2 * N + 10) = 2 * (n * N) + 10 * n := by ring
          omega)
      have hszSe1 : ratSize (S (e + 1)) ≤ 4 * (n * N) + 20 * n + 4 :=
        le_trans (ratSize_le_ratMaxLog _) (by
          have h := hmlS (e + 1) (by omega)
          have h1 : (e + 1) * (2 * N + 10) ≤ n * (2 * N + 10) := Nat.mul_le_mul_right _ (by omega)
          have h2 : n * (2 * N + 10) = 2 * (n * N) + 10 * n := by ring
          omega)
      have hszDe : ratSize (pDiagMart e w) ≤ 2 * N + 6 :=
        le_trans (ratSize_le_ratMaxLog _) (by
          have h := ratMaxLog_pDiagMart_le e w; rw [charPrefix_length] at h; omega)
      have hszTerm : ratSize (((1 / 2 : ℚ) ^ (e + 1)) * pDiagMart e w) ≤ 2 * N + 2 * n + 14 :=
        le_trans (ratSize_le_ratMaxLog _) (by
          have := ratMaxLog_mul_le ((1 / 2 : ℚ) ^ (e + 1)) (pDiagMart e w)
          have := ratMaxLog_half_pow (e + 1)
          have h4 := ratMaxLog_pDiagMart_le e w; rw [charPrefix_length] at h4; omega)
      set aVal := Val.pair (.word (natToWord e))
        (.pair (.word (zerosWord e)) (.pair (.rat ((1 / 2 : ℚ) ^ e)) (.rat (S e))))
      set o0 : List Val := aVal :: envW
      have ho0 := runsIn_prim (op := .fst) (runsIn_var_eq (A := L) (env := o0) (i := 0) (v := aVal) rfl)
      simp only [evalPrim] at ho0
      set o1 : List Val := .word (natToWord e) :: o0
      have ho1 := runsIn_prim (op := .fst) (runsIn_prim (op := .snd)
        (runsIn_var_eq (A := L) (env := o1) (i := 1) (v := aVal) rfl))
      simp only [evalPrim] at ho1
      set o2 : List Val := .word (zerosWord e) :: o1
      have ho2 := runsIn_prim (op := .fst) (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
        (runsIn_var_eq (A := L) (env := o2) (i := 2) (v := aVal) rfl)))
      simp only [evalPrim] at ho2
      set o3 : List Val := .rat ((1 / 2 : ℚ) ^ e) :: o2
      have ho3 := runsIn_prim (op := .snd) (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
        (runsIn_var_eq (A := L) (env := o3) (i := 3) (v := aVal) rfl)))
      simp only [evalPrim] at ho3
      set o4 : List Val := .rat (S e) :: o3
      have ho4 := runsIn_prim (op := .ratMul) (runsIn_mkPair (runsIn_const L o4 (.rat (1 / 2)))
        (runsIn_var_eq (A := L) (env := o4) (i := 1) (v := .rat ((1 / 2 : ℚ) ^ e)) rfl))
      have hp2eq : (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ e = (1 / 2 : ℚ) ^ (e + 1) := by rw [pow_succ']
      simp only [evalPrim, valToRat, List.append_nil, hp2eq] at ho4
      set o5 : List Val := .rat ((1 / 2 : ℚ) ^ (e + 1)) :: o4
      rcases hinner e (by omega) with ⟨trIn, hrunIn, htrIn⟩
      have ho5arg := runsIn_mkPair (runsIn_var_eq (A := L) (env := o5) (i := 4) (v := .word (natToWord e)) rfl)
        (runsIn_mkPair (runsIn_var_eq (A := L) (env := o5) (i := 3) (v := .word (zerosWord e)) rfl)
          (runsIn_var_eq (A := L) (env := o5) (i := 6) (v := .word (zerosWord (wordToNat x))) rfl))
      simp only [List.append_nil] at ho5arg
      have ho5 := runsIn_call ho5arg hrunIn
      set o6 : List Val := .rat (pDiagMart e w) :: o5
      have hout := runsIn_mkPair
        (runsIn_prim (op := .nextW) (runsIn_var_eq (A := L) (env := o6) (i := 5) (v := .word (natToWord e)) rfl))
        (runsIn_mkPair
          (runsIn_prim (op := .consFalse) (runsIn_var_eq (A := L) (env := o6) (i := 4) (v := .word (zerosWord e)) rfl))
          (runsIn_mkPair
            (runsIn_var_eq (A := L) (env := o6) (i := 1) (v := .rat ((1 / 2 : ℚ) ^ (e + 1))) rfl)
            (runsIn_prim (op := .ratAdd) (runsIn_mkPair
              (runsIn_var_eq (A := L) (env := o6) (i := 2) (v := .rat (S e)) rfl)
              (runsIn_prim (op := .ratMul) (runsIn_mkPair
                (runsIn_var_eq (A := L) (env := o6) (i := 1) (v := .rat ((1 / 2 : ℚ) ^ (e + 1))) rfl)
                (runsIn_var_eq (A := L) (env := o6) (i := 0) (v := .rat (pDiagMart e w)) rfl)))))))
      have hzwE : false :: zerosWord e = zerosWord (e + 1) := rfl
      have hSsucc : S e + (1 / 2 : ℚ) ^ (e + 1) * pDiagMart e w = S (e + 1) := by
        simp [S, Finset.sum_range_succ]
      simp only [evalPrim, valToWord, valToRat, List.append_nil, hne1, hzwE, hSsucc] at hout
      have hfull := runsIn_letIn ho0 (runsIn_letIn ho1 (runsIn_letIn ho2
        (runsIn_letIn ho3 (runsIn_letIn ho4 (runsIn_letIn ho5 hout)))))
      simp only [List.nil_append, List.append_nil] at hfull
      refine ⟨_, trIn, runsIn_mono hfull ?_, rfl, htrIn⟩
      have hN_le : N ≤ n * N := Nat.le_mul_of_pos_left N (by omega)
      have h80 : 80 * n * N = 80 * (n * N) := by ring
      simp only [primCost, evalPrim, valToWord, valToRat, hp2eq, hne1, hSsucc,
        valSize, zerosWord, List.length_cons, List.length_replicate, aVal, BstepOut]
      omega
    rcases runsIn_repeatW
      (fun e acc => acc = .pair (.word (natToWord e))
        (.pair (.word (zerosWord e)) (.pair (.rat ((1 / 2 : ℚ) ^ e)) (.rat (S e)))))
      (fun q => wordToNat q < wordToNat x) hcntOut
      (by
        have h0 : natToWord 0 = [] := natToWord_wordToNat []
        have hs0 : S 0 = 0 := by simp [S]
        rw [h0, hs0, pow_zero]; rfl)
      (fun e acc he hinv => hstepOut e acc (by simpa [zerosWord] using he) hinv)
      with ⟨accF, trAll, hrepOut, haccF, htrAll⟩
    subst haccF
    have hlenN : (zerosWord n).length = n := List.length_replicate
    rw [hlenN, List.nil_append] at hrepOut
    set vF := Val.pair (.word (natToWord n))
      (.pair (.word (zerosWord n)) (.pair (.rat ((1 / 2 : ℚ) ^ n)) (.rat (S n))))
    set oF : List Val := vF :: envW
    have hfin := runsIn_prim (op := .ratAdd) (runsIn_mkPair
      (runsIn_prim (op := .snd) (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
        (runsIn_var_eq (A := L) (env := oF) (i := 0) (v := vF) rfl))))
      (runsIn_prim (op := .fst) (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
        (runsIn_var_eq (A := L) (env := oF) (i := 0) (v := vF) rfl)))))
    have hUeq : S n + (1 / 2 : ℚ) ^ n = unionRatMartingale pDiagMart w := by
      unfold unionRatMartingale S
      have hlen : w.length = wordToNat x := charPrefix_length L _
      rw [hlen, natToWord_wordToNat]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [delayUnitMartingale_pDiagMart]
    simp only [vF, evalPrim, valToRat, hUeq] at hfin
    have hprog := runsIn_letIn (runsIn_wordToNatUnaryProg L x) (runsIn_letIn hrepOut hfin)
    simp only [List.nil_append, List.append_nil] at hprog
    have hprog' : RunsIn L [.word x] progE (2 ^ (16 * n))
        (.rat (unionRatMartingale pDiagMart w)) trAll := by
      refine runsIn_mono hprog ?_
      have hszSn : ratSize (S n) ≤ 4 * (n * N) + 20 * n + 4 :=
        le_trans (ratSize_le_ratMaxLog _) (by
          have h := hmlS n (le_refl n)
          have h2 : n * (2 * N + 10) = 2 * (n * N) + 10 * n := by ring
          omega)
      have hszPn : ratSize ((1 / 2 : ℚ) ^ n) ≤ 2 * n + 4 :=
        le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_half_pow n; omega)
      have hszFin : ratSize (unionRatMartingale pDiagMart w) ≤ 4 * (n * N) + 22 * n + 14 := by
        rw [← hUeq]
        have := ratSize_le_ratMaxLog (S n + (1 / 2 : ℚ) ^ n)
        have := ratMaxLog_add_le (S n) ((1 / 2 : ℚ) ^ n)
        have := hmlS n (le_refl n); have := ratMaxLog_half_pow n
        have h2 : n * (2 * N + 10) = 2 * (n * N) + 10 * n := by ring
        omega
      have hnnLen : (natToWord n).length ≤ n := hlen_le_nat n
      have h4096 : 4096 * N ^ 4 ≤ 2 ^ (16 * n) := by
        have h1 : 4096 ≤ 2 ^ (12 * n) := by
          have : 2 ^ 12 ≤ 2 ^ (12 * n) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        have h2 : 2 ^ (12 * n) * N ^ 4 = 2 ^ (16 * n) := by
          dsimp only [N]; rw [← pow_mul, ← pow_add]; congr 1; ring
        calc 4096 * N ^ 4 ≤ 2 ^ (12 * n) * N ^ 4 := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (16 * n) := h2
      have hN4_ge : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ (by omega)
      have hN1 : N ≤ N ^ 4 := by
        simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ N) (by omega : 1 ≤ 4)
      have hN2p : N * N ≤ N ^ 4 := by
        rw [show N * N = N ^ 2 by ring]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hN3p : N * (N * N) ≤ N ^ 4 := by
        rw [show N * (N * N) = N ^ 3 by ring]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hnN2 : n * N ≤ N * N := Nat.mul_le_mul_right N hnN
      have hn2N : n * (n * N) ≤ N * (N * N) :=
        Nat.mul_le_mul hnN (Nat.mul_le_mul_right N hnN)
      have hn2 : n * n ≤ N * N := Nat.mul_le_mul hnN hnN
      have hnN_sq : n * (N * (n * N)) ≤ N ^ 4 := by
        calc n * (N * (n * N)) = (n * N) * (n * N) := by ring
          _ ≤ (N * N) * (N * N) := Nat.mul_le_mul hnN2 hnN2
          _ = N ^ 4 := by ring
      have hstepExp : n * (BstepOut + 1) =
          56 * (n * (N * (n * N))) + 333 * (n * N) + 80 * (n * (n * N)) + 400 * (n * n) + 481 * n := by
        dsimp only [BstepOut, Binner, BstepIn]; ring
      have hwordExp : (x.length + 1) * (20 * 2 ^ (x.length + 1) + 60) = 20 * (n * N) + 60 * n := by
        change n * (20 * N + 60) = _; ring
      simp only [primCost, evalPrim, valToRat, hUeq, valSize, zerosWord, List.length_replicate]
      omega
    rcases hprog'.eval with ⟨r, hr⟩
    exact ⟨trAll, r, hr, htrAll⟩
  · rcases succeeds_pDiagMart_of_inP hL with ⟨e, he⟩
    exact succeeds_unionRatMartingale isMartingale_pDiagMart he

/-- Loop step of `countTrueProg`. -/
def countTrueStep (evalOut : WordProg) : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .snd (.var 1))
      (.letIn (.call (.mkPair (.var 6) (.prim .concatWord (.mkPair (.var 5) (.var 1)))) evalOut)
        (.mkPair (.prim .nextW (.var 2))
          (.ite (.var 0) (.prim .ratAdd (.mkPair (.var 1) (.constVal (.rat 1)))) (.var 1)))))

/-- Generic `WordProg` enumerating all `2 ^ rem` extensions `v ∈ wordsOfLen rem` and returning
`.rat (((wordsOfLen rem).filter (fun v => out x (u ++ v))).length : ℚ)` on input
`[.pair (.word x) (.pair (.word u) (.word (zerosWord rem)))]`. -/
def countTrueProg (evalOut : WordProg) : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .fst (.prim .snd (.var 1)))
      (.letIn (.prim .snd (.prim .snd (.var 2)))
        (.letIn (.call (.var 0) pow2WordProg)
          (.prim .snd (.repeatW (.mkPair (.var 0) (.mkPair (.var 1) (.constVal (.rat 0))))
            (countTrueStep evalOut))))))

/-- `countTrueProg` is oracle-free whenever `evalOut` is oracle-free. -/
theorem countTrueProg_isOracleFree {evalOut : WordProg} (hof : evalOut.isOracleFree = true) :
    (countTrueProg evalOut).isOracleFree = true := by
  simp [countTrueProg, countTrueStep, WordProg.isOracleFree, pow2WordProg, hof]

/-- `countTrueProg evalOut` counts accepting `rem`-bit extensions `v` in fuel `O(2 ^ rem * (B_out + ...))`. -/
theorem runsIn_countTrueProg (A : Oracle) (evalOut : WordProg) (out : Word → Word → Bool)
    (x u : Word) (rem B_out : ℕ)
    (heval : ∀ v : Word, v.length = rem →
      RunsIn A [.pair (.word x) (.word (u ++ v))] evalOut B_out (boolVal (out x (u ++ v))) []) :
    RunsIn A [.pair (.word x) (.pair (.word u) (.word (zerosWord rem)))] (countTrueProg evalOut)
      (2 ^ rem * (B_out + 24 * (x.length + u.length + rem + 10)) +
        (rem + 1) * (6 * 2 ^ rem + 15) + 20 * (x.length + u.length + rem + 10))
      (.rat (((wordsOfLen rem).filter (fun v => out x (u ++ v))).length : ℚ)) [] := by
  have hsz0 : ratSize 0 ≤ 4 := le_trans (ratSize_le_ratMaxLog 0) (by simp [ratMaxLog]; decide)
  have hsz1 : ratSize 1 ≤ 4 := le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
  set arg := Val.pair (.word x) (.pair (.word u) (.word (zerosWord rem)))
  have hx := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := [arg]) (i := 0) (v := arg) rfl)
  simp only [evalPrim, arg] at hx
  set e1 : List Val := [.word x, arg]
  have hu := runsIn_prim (op := .fst) (runsIn_prim (op := .snd)
    (runsIn_var_eq (A := A) (env := e1) (i := 1) (v := arg) rfl))
  simp only [evalPrim, arg] at hu
  set e2 : List Val := [.word u, .word x, arg]
  have hrem := runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
    (runsIn_var_eq (A := A) (env := e2) (i := 2) (v := arg) rfl))
  simp only [evalPrim, arg] at hrem
  set e3 : List Val := [.word (zerosWord rem), .word u, .word x, arg]
  have hpow := runsIn_call
    (runsIn_var_eq (A := A) (env := e3) (i := 0) (v := .word (zerosWord rem)) rfl)
    (runsIn_pow2WordProg A (zerosWord rem))
  simp only [zerosWord, List.length_replicate, List.append_nil] at hpow
  set e4 : List Val := [.word (zerosWord (2 ^ rem)), .word (zerosWord rem), .word u, .word x, arg]
  have hcnt := runsIn_mkPair
    (runsIn_var_eq (A := A) (env := e4) (i := 0) (v := .word (zerosWord (2 ^ rem))) rfl)
    (runsIn_mkPair
      (runsIn_var_eq (A := A) (env := e4) (i := 1) (v := .word (zerosWord rem)) rfl)
      (runsIn_const A e4 (.rat 0)))
  simp only [List.append_nil] at hcnt
  let cntAt : ℕ → ℕ := fun j =>
    (((List.range j).map (fun i => natToWord (2 ^ rem - 1 + i))).filter (fun v => out x (u ++ v))).length
  have hcnt_le : ∀ j ≤ 2 ^ rem, cntAt j ≤ 2 ^ rem := fun j hj => by
    have h1 := List.length_filter_le (fun v => out x (u ++ v))
      ((List.range j).map (fun i => natToWord (2 ^ rem - 1 + i)))
    simp only [List.length_map, List.length_range] at h1; dsimp only [cntAt]; omega
  have hszCnt : ∀ j ≤ 2 ^ rem, ratSize (cntAt j : ℚ) ≤ 2 * rem + 10 := by
    intro j hj
    have h1 := ratSize_le_ratMaxLog (cntAt j : ℚ)
    have h2 := ratMaxLog_nat_cast_le (cntAt j)
    have h3 : Nat.log 2 (cntAt j + 1) ≤ rem + 1 := by
      have hle := hcnt_le j hj
      have hpos : 1 ≤ 2 ^ rem := Nat.one_le_pow _ _ (by omega)
      have hlt : cntAt j + 1 < 2 ^ (rem + 2) := by rw [pow_succ, pow_succ]; omega
      exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt)
    omega
  set Bstep := B_out + 20 * (x.length + u.length + rem) + 180
  have hstep : ∀ j acc, j < (zerosWord (2 ^ rem)).length →
      acc = .pair (.word (natToWord (2 ^ rem - 1 + j))) (.rat (cntAt j : ℚ)) →
      ∃ acc' tr', RunsIn A (acc :: e4) (countTrueStep evalOut) Bstep acc' tr' ∧
        acc' = .pair (.word (natToWord (2 ^ rem - 1 + (j + 1)))) (.rat (cntAt (j + 1) : ℚ)) ∧
        ∀ q ∈ tr', False := by
    intro j acc hj hacc; subst hacc
    have hj2 : j < 2 ^ rem := by simpa [zerosWord] using hj
    set v := natToWord (2 ^ rem - 1 + j)
    have hv_len : v.length = rem := by
      have hpos : 1 ≤ 2 ^ rem := Nat.one_le_pow _ _ (by omega)
      have h1 := (natToWord_length_ge_iff (2 ^ rem - 1 + j) rem).mpr (by omega)
      have h2 := (natToWord_length_le_iff (2 ^ rem - 1 + j) rem).mpr (by rw [pow_succ]; omega)
      dsimp only [v]; omega
    have hnv_len : (natToWord (2 ^ rem - 1 + (j + 1))).length ≤ rem + 1 := by
      have hpos : 1 ≤ 2 ^ rem := Nat.one_le_pow _ _ (by omega)
      exact (natToWord_length_le_iff (2 ^ rem - 1 + (j + 1)) (rem + 1)).mpr (by
        rw [pow_succ, pow_succ]; omega)
    set s0 : List Val := .pair (.word v) (.rat (cntAt j : ℚ)) :: e4
    have hF := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := s0) (i := 0)
      (v := .pair (.word v) (.rat (cntAt j : ℚ))) rfl)
    simp only [evalPrim] at hF
    set s1 : List Val := .word v :: s0
    have hS := runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := s1) (i := 1)
      (v := .pair (.word v) (.rat (cntAt j : ℚ))) rfl)
    simp only [evalPrim] at hS
    set s2 : List Val := .rat (cntAt j : ℚ) :: s1
    have hout := runsIn_call
      (runsIn_mkPair (runsIn_var_eq (A := A) (env := s2) (i := 6) (v := .word x) rfl)
        (runsIn_prim (op := .concatWord)
          (runsIn_mkPair (runsIn_var_eq (A := A) (env := s2) (i := 5) (v := .word u) rfl)
            (runsIn_var_eq (A := A) (env := s2) (i := 1) (v := .word v) rfl))))
      (by simp only [evalPrim, valToWord]; exact heval v hv_len)
    simp only [evalPrim, valToWord, List.append_nil] at hout
    set s3 : List Val := boolVal (out x (u ++ v)) :: s2
    have hnx := runsIn_prim (op := .nextW)
      (runsIn_var_eq (A := A) (env := s3) (i := 2) (v := .word v) rfl)
    have hnextV : nextWord v = natToWord (2 ^ rem - 1 + (j + 1)) := by
      simp only [nextWord, v, wordToNat_natToWord, Nat.add_assoc]
    simp only [evalPrim, valToWord, hnextV] at hnx
    have hcntNext : cntAt (j + 1) = cntAt j + if out x (u ++ v) then 1 else 0 := by
      simp only [cntAt, List.range_succ, List.map_append, List.filter_append, List.length_append,
        List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
      cases out x (u ++ v) <;> simp
    have hite := runsIn_ite (runsIn_var_eq (A := A) (env := s3) (i := 0)
        (v := boolVal (out x (u ++ v))) rfl) (by
      show RunsIn A s3
        (if valIsTrue (boolVal (out x (u ++ v))) then
          .prim .ratAdd (.mkPair (.var 1) (.constVal (.rat 1))) else .var 1)
        (6 * rem + 40) (.rat (cntAt (j + 1) : ℚ)) []
      have hszJ := hszCnt j (by omega)
      have hszJ1 := hszCnt (j + 1) (by omega)
      cases hb : out x (u ++ v)
      · simp only [valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
        have hEq : cntAt (j + 1) = cntAt j := by rw [hcntNext, hb]; simp
        rw [hEq]
        exact runsIn_mono (runsIn_var_eq (A := A) (env := s3) (i := 1)
          (v := .rat (cntAt j : ℚ)) rfl) (by omega)
      · simp only [valIsTrue_boolVal, ↓reduceIte]
        have hEq : (cntAt j : ℚ) + 1 = (cntAt (j + 1) : ℚ) := by
          rw [hcntNext, hb]; simp
        have hadd := runsIn_prim (op := .ratAdd)
          (runsIn_mkPair (runsIn_var_eq (A := A) (env := s3) (i := 1) (v := .rat (cntAt j : ℚ)) rfl)
            (runsIn_const A s3 (.rat 1)))
        simp only [evalPrim, valToRat, List.append_nil, hEq] at hadd
        refine runsIn_mono hadd ?_
        simp only [primCost, evalPrim, valToRat, valSize, hEq]; omega)
    simp only [List.nil_append] at hite
    have hpair := runsIn_mkPair hnx hite
    have hfull := runsIn_letIn hF (runsIn_letIn hS (runsIn_letIn hout hpair))
    simp only [List.append_nil] at hfull
    refine ⟨_, [], runsIn_mono hfull ?_, rfl, fun _ h => by cases h⟩
    have hszJ := hszCnt j (by omega)
    have hszJ1 := hszCnt (j + 1) (by omega)
    simp only [primCost, evalPrim, valToWord, valSize, List.length_append, hv_len, hnextV, Bstep]
    omega
  have hinit : Val.pair (.word (zerosWord rem)) (.rat 0) =
      Val.pair (.word (natToWord (2 ^ rem - 1 + 0))) (.rat (cntAt 0 : ℚ)) := by
    simp only [Nat.add_zero, cntAt, List.range_zero, List.map_nil, List.filter_nil, List.length_nil,
      Nat.cast_zero, ← wordToNat_zerosWord rem, natToWord_wordToNat]
  rcases runsIn_repeatW
      (fun j acc => acc = .pair (.word (natToWord (2 ^ rem - 1 + j))) (.rat (cntAt j : ℚ)))
      (fun _ => False) hcnt hinit hstep with ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := by
    cases tr with | nil => rfl | cons q _ => exact False.elim (htrF q (List.mem_cons_self ..))
  subst htr; subst hacc
  simp only [List.nil_append, zerosWord, List.length_replicate] at hrep
  have hsnd := runsIn_prim (op := .snd) hrep
  have hcntEnd : cntAt (2 ^ rem) = ((wordsOfLen rem).filter (fun v => out x (u ++ v))).length :=
    (count_wordsOfLen_eq_range rem (fun v => out x (u ++ v))).symm
  simp only [evalPrim, hcntEnd] at hsnd
  have htop := runsIn_letIn hx (runsIn_letIn hu (runsIn_letIn hrem (runsIn_letIn hpow hsnd)))
  simp only [List.append_nil] at htop
  refine runsIn_mono htop ?_
  have hszEnd : ratSize (((wordsOfLen rem).filter (fun v => out x (u ++ v))).length : ℚ) ≤ 2 * rem + 10 := by
    rw [← hcntEnd]; exact hszCnt (2 ^ rem) (le_refl _)
  have h2pos : 1 ≤ 2 ^ rem := Nat.one_le_pow _ _ (by omega)
  have hrem2 : 2 ^ rem * (Bstep + 1) ≤ 2 ^ rem * (B_out + 24 * (x.length + u.length + rem + 10) - 4) := by
    refine Nat.mul_le_mul_left _ ?_
    dsimp only [Bstep]; omega
  have h2mul : 2 ^ rem * (B_out + 24 * (x.length + u.length + rem + 10)) =
      2 ^ rem * (B_out + 24 * (x.length + u.length + rem + 10) - 4) + 4 * 2 ^ rem := by
    have : (B_out + 24 * (x.length + u.length + rem + 10) - 4) + 4 =
        B_out + 24 * (x.length + u.length + rem + 10) := by omega
    calc 2 ^ rem * (B_out + 24 * (x.length + u.length + rem + 10))
        = 2 ^ rem * ((B_out + 24 * (x.length + u.length + rem + 10) - 4) + 4) := by rw [this]
      _ = 2 ^ rem * (B_out + 24 * (x.length + u.length + rem + 10) - 4) + 4 * 2 ^ rem := by ring
  simp only [primCost, evalPrim, valSize, zerosWord, List.length_replicate]
  omega

/-- Loop step of `rootCeilProg`: advances `m` until `|q| < (m + 2) ^ r`, then freezes `(true, zerosWord (m + 2))`. -/
def rootCeilStep (r : ℕ) : WordProg :=
  .ite (.prim .fst (.var 0))
    (.var 0)
    (.letIn (.prim .snd (.var 0))
      (.letIn (.call (.var 0) (unaryPowProg 1 r))
        (.ite (.prim .ltWord (.mkPair (.prim .wordLenUnary (.var 3)) (.var 0)))
          (.mkPair (.constVal (boolVal true)) (.prim .consFalse (.prim .consFalse (.var 1))))
          (.mkPair (.constVal .nil) (.prim .consFalse (.var 1))))))

/-- Oracle-free `WordProg` computing `zerosWord (max 2 (natRootCeil r (|q| + 1)))` from `[.word q]`. -/
def rootCeilProg (r : ℕ) : WordProg :=
  .prim .snd (.repeatW
    (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 0)))
      (.mkPair (.constVal .nil) (.constVal (.word []))))
    (rootCeilStep r))

/-- `rootCeilProg r` computes `zerosWord (max 2 (natRootCeil r (|q| + 1)))` in `E_{1/r}` fuel. -/
theorem runsIn_rootCeilProg (A : Oracle) {r : ℕ} (hr : 1 ≤ r) (q : Word) :
    RunsIn A [.word q] (rootCeilProg r)
      ((q.length + 1) * (100 * (r + 1) * (natRootCeil r (q.length + 1) + 4) ^ (r + 1) + 10 * q.length + 140) + 100)
      (.word (zerosWord (max 2 (natRootCeil r (q.length + 1))))) [] := by
  set rt := natRootCeil r (q.length + 1)
  set rt2 := max 2 rt
  have hrt_le : rt ≤ q.length + 1 := natRootCeil_le r (q.length + 1)
  have hrt2_ge : 2 ≤ rt2 := le_max_left 2 rt
  have hrt2_le : rt2 ≤ rt + 2 := by dsimp only [rt2]; omega
  have hlt_iff : ∀ a b : ℕ, wordToNat (zerosWord a) < wordToNat (zerosWord b) ↔ a < b := by
    intro a b; rw [wordToNat_zerosWord, wordToNat_zerosWord]
    constructor
    · intro h; by_contra hge; push Not at hge
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge; omega
    · intro h
      have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h
      have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ] at h1; omega
  have hcnt := runsIn_mkPair
    (runsIn_prim (op := .consFalse) (runsIn_prim (op := .wordLenUnary)
      (runsIn_var_eq (A := A) (env := [.word q]) (i := 0) (v := .word q) rfl)))
    (runsIn_mkPair (runsIn_const A [.word q] .nil) (runsIn_const A [.word q] (.word [])))
  have hzwQ : false :: zerosWord q.length = zerosWord (q.length + 1) := rfl
  simp only [evalPrim, valToWord, List.append_nil, hzwQ] at hcnt
  set Bstep := 100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 120
  let inv : ℕ → Val → Prop := fun j acc =>
    if j + 2 ≤ rt2 then acc = .pair .nil (.word (zerosWord j))
    else acc = .pair (boolVal true) (.word (zerosWord rt2))
  have hstep : ∀ j acc, j < (zerosWord (q.length + 1)).length → inv j acc →
      ∃ acc' tr', RunsIn A (acc :: [.word q]) (rootCeilStep r) Bstep acc' tr' ∧
        inv (j + 1) acc' ∧ ∀ y ∈ tr', False := by
    intro j acc hj hinv
    have hjq : j < q.length + 1 := by simpa [zerosWord] using hj
    by_cases hjlt : j + 2 ≤ rt2
    · simp only [inv, hjlt, ↓reduceIte] at hinv; subst hinv
      set s0 : List Val := [.pair .nil (.word (zerosWord j)), .word q]
      have hfst := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := s0) (i := 0)
        (v := .pair .nil (.word (zerosWord j))) rfl)
      simp only [evalPrim] at hfst
      have hsnd := runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := s0) (i := 0)
        (v := .pair .nil (.word (zerosWord j))) rfl)
      simp only [evalPrim] at hsnd
      set s1 : List Val := .word (zerosWord j) :: s0
      rcases runsIn_unaryPowProg 1 r (zerosWord j) with ⟨Bu, hBu, hrunU⟩
      have hlenJ : (zerosWord j).length = j := List.length_replicate
      have hrunU' : RunsIn A [.word (zerosWord j)] (unaryPowProg 1 r) Bu
          (.word (zerosWord ((j + 2) ^ r))) [] := fun F hF => by
        rcases hrunU F hF with ⟨rem, hrem, hge⟩
        have hrem' := evalProg_oracleFree_indep (unaryPowProg_isOracleFree 1 r) emptyOracle A F _ hrem
        rw [hlenJ, one_mul] at hrem'
        exact ⟨rem, hrem', hge⟩
      rw [hlenJ] at hBu
      have hcall := runsIn_call (runsIn_var_eq (A := A) (env := s1) (i := 0) (v := .word (zerosWord j)) rfl) hrunU'
      simp only [List.append_nil] at hcall
      set s2 : List Val := .word (zerosWord ((j + 2) ^ r)) :: s1
      have hlt := runsIn_prim (op := .ltWord)
        (runsIn_mkPair
          (runsIn_prim (op := .wordLenUnary) (runsIn_var_eq (A := A) (env := s2) (i := 3) (v := .word q) rfl))
          (runsIn_var_eq (A := A) (env := s2) (i := 0) (v := .word (zerosWord ((j + 2) ^ r))) rfl))
      have hltEq : evalPrim .ltWord (.pair (evalPrim .wordLenUnary (.word q)) (.word (zerosWord ((j + 2) ^ r)))) =
          boolVal (decide (q.length < (j + 2) ^ r)) := by
        simp only [evalPrim, valToWord]; congr 1; exact decide_eq_decide.mpr (hlt_iff _ _)
      simp only [List.append_nil] at hlt
      rw [hltEq] at hlt
      have hcmp_iff : q.length < (j + 2) ^ r ↔ j + 2 = rt2 := by
        constructor
        · intro hgt
          have h1 : rt ≤ j + 2 := natRootCeil_le_of_le_pow (by omega)
          dsimp only [rt2]; omega
        · intro heq
          have h1 : q.length + 1 ≤ rt ^ r := le_pow_natRootCeil hr (q.length + 1)
          have h2 : rt ≤ j + 2 := by dsimp only [rt2] at heq; omega
          have h3 : rt ^ r ≤ (j + 2) ^ r := Nat.pow_le_pow_left h2 r
          omega
      have hpcLt := (primCost_bool_le (.pair (evalPrim .wordLenUnary (.word q)) (.word (zerosWord ((j + 2) ^ r))))).1
      simp only [evalPrim, valToWord, zerosWord] at hpcLt
      have hpcWL : primCost .wordLenUnary (.word q) = q.length + 1 := by
        simp [primCost, evalPrim, valToWord, valSize, zerosWord]
      have hpcF : primCost .fst (.pair .nil (.word (zerosWord j))) = 1 := rfl
      have hpcS : primCost .snd (.pair .nil (.word (zerosWord j))) = j + 1 := by
        simp [primCost, evalPrim, valSize, zerosWord]
      have hpowJ : (j + 2) ^ r ≤ (rt + 4) ^ (r + 1) := by
        calc (j + 2) ^ r ≤ (rt + 4) ^ r := Nat.pow_le_pow_left (by omega) r
          _ ≤ (rt + 4) ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpowJ2 : (j + 2) ^ (r + 1) ≤ (rt + 4) ^ (r + 1) := Nat.pow_le_pow_left (by omega) (r + 1)
      have hrtPow : rt + 4 ≤ (rt + 4) ^ (r + 1) := by
        simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ rt + 4) (by omega : 1 ≤ r + 1)
      have hBu_le : Bu ≤ 80 * ((r + 1) * (rt + 4) ^ (r + 1)) + 20 := by
        have h1 : (1 + 1) * (40 * (r + 1)) * (j + 2) ^ (r + 1) = 80 * ((r + 1) * (j + 2) ^ (r + 1)) := by ring
        have h2 : 80 * ((r + 1) * (j + 2) ^ (r + 1)) ≤ 80 * ((r + 1) * (rt + 4) ^ (r + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpowJ2)
        omega
      have h1r : (rt + 4) ^ (r + 1) ≤ (r + 1) * (rt + 4) ^ (r + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have h100 : 100 * (r + 1) * (rt + 4) ^ (r + 1) = 100 * ((r + 1) * (rt + 4) ^ (r + 1)) :=
        Nat.mul_assoc 100 (r + 1) _
      by_cases hdone : j + 2 = rt2
      · have hcf1 := runsIn_prim (op := .consFalse)
          (runsIn_var_eq (A := A) (env := s2) (i := 1) (v := .word (zerosWord j)) rfl)
        have hzw1 : false :: zerosWord j = zerosWord (j + 1) := rfl
        simp only [evalPrim, valToWord, hzw1] at hcf1
        have hcf2 := runsIn_prim (op := .consFalse) hcf1
        have hzw2 : false :: zerosWord (j + 1) = zerosWord (j + 2) := rfl
        simp only [evalPrim, valToWord, hzw2, hdone] at hcf2
        have hpr := runsIn_mkPair (runsIn_const A s2 (boolVal true)) hcf2
        simp only [List.nil_append] at hpr
        have hite2 := runsIn_ite (e := .mkPair (.constVal .nil) (.prim .consFalse (.var 1))) hlt (by
          rw [valIsTrue_boolVal, decide_eq_true (hcmp_iff.mpr hdone)]; exact hpr)
        have hlet := runsIn_letIn hsnd (runsIn_letIn hcall hite2)
        have hite := runsIn_ite (t := .var 0) hfst
          (by simp only [valIsTrue, Bool.false_eq_true, ↓reduceIte]; exact hlet)
        simp only [List.nil_append] at hite
        refine ⟨_, [], runsIn_mono hite ?_, by simp only [inv, show ¬ j + 1 + 2 ≤ rt2 by omega, ↓reduceIte],
          fun _ h => by cases h⟩
        have hpcCF1 : primCost .consFalse (.word (zerosWord j)) = j + 2 := by
          simp [primCost, evalPrim, valToWord, valSize, zerosWord]
        have hpcCF2 : primCost .consFalse (.word (zerosWord (j + 1))) = j + 3 := by
          simp [primCost, evalPrim, valToWord, valSize, zerosWord]
        rw [hpcWL, hpcF, hpcS, hpcCF1, hpcCF2]
        simp only [evalPrim, valToWord, valSize, boolVal, ↓reduceIte, zerosWord, List.length_replicate,
          List.length_singleton, Bstep]
        omega
      · have hcf1 := runsIn_prim (op := .consFalse)
          (runsIn_var_eq (A := A) (env := s2) (i := 1) (v := .word (zerosWord j)) rfl)
        have hzw1 : false :: zerosWord j = zerosWord (j + 1) := rfl
        simp only [evalPrim, valToWord, hzw1] at hcf1
        have hpr := runsIn_mkPair (runsIn_const A s2 .nil) hcf1
        simp only [List.nil_append] at hpr
        have hnd : ¬ q.length < (j + 2) ^ r := fun h => hdone (hcmp_iff.mp h)
        have hite2 := runsIn_ite
          (t := .mkPair (.constVal (boolVal true)) (.prim .consFalse (.prim .consFalse (.var 1))))
          hlt (by rw [valIsTrue_boolVal, decide_eq_false hnd]; exact hpr)
        have hlet := runsIn_letIn hsnd (runsIn_letIn hcall hite2)
        have hite := runsIn_ite (t := .var 0) hfst
          (by simp only [valIsTrue, Bool.false_eq_true, ↓reduceIte]; exact hlet)
        simp only [List.nil_append] at hite
        refine ⟨_, [], runsIn_mono hite ?_, by simp only [inv, show j + 1 + 2 ≤ rt2 by omega, ↓reduceIte],
          fun _ h => by cases h⟩
        have hpcCF1 : primCost .consFalse (.word (zerosWord j)) = j + 2 := by
          simp [primCost, evalPrim, valToWord, valSize, zerosWord]
        rw [hpcWL, hpcF, hpcS, hpcCF1]
        simp only [evalPrim, valToWord, valSize, zerosWord, List.length_replicate, Bstep]
        omega
    · simp only [inv, hjlt, ↓reduceIte] at hinv; subst hinv
      set s0 : List Val := [.pair (boolVal true) (.word (zerosWord rt2)), .word q]
      have hfst := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := s0) (i := 0)
        (v := .pair (boolVal true) (.word (zerosWord rt2))) rfl)
      simp only [evalPrim] at hfst
      have hite := runsIn_ite (e := .letIn (.prim .snd (.var 0))
          (.letIn (.call (.var 0) (unaryPowProg 1 r))
            (.ite (.prim .ltWord (.mkPair (.prim .wordLenUnary (.var 3)) (.var 0)))
              (.mkPair (.constVal (boolVal true)) (.prim .consFalse (.prim .consFalse (.var 1))))
              (.mkPair (.constVal .nil) (.prim .consFalse (.var 1)))))) hfst (by
        simp only [valIsTrue_boolVal, ↓reduceIte]
        exact runsIn_var_eq (A := A) (env := s0) (i := 0) (v := .pair (boolVal true) (.word (zerosWord rt2))) rfl)
      simp only [List.nil_append] at hite
      refine ⟨_, [], runsIn_mono hite ?_, by simp only [inv, show ¬ j + 1 + 2 ≤ rt2 by omega, ↓reduceIte],
        fun _ h => by cases h⟩
      have hpcF : primCost .fst (.pair (boolVal true) (.word (zerosWord rt2))) = 2 := rfl
      rw [hpcF]; dsimp only [Bstep]; omega
  have hinv0 : inv 0 (.pair .nil (.word [])) := by
    simp only [inv, show 0 + 2 ≤ rt2 by omega, ↓reduceIte, zerosWord, List.replicate_zero]
  rcases runsIn_repeatW inv (fun _ => False) hcnt hinv0 hstep with
    ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := by
    cases tr with | nil => rfl | cons y _ => exact False.elim (htrF y (List.mem_cons_self ..))
  subst htr
  simp only [List.nil_append, zerosWord, List.length_replicate] at hrep hacc
  have hge : ¬ q.length + 1 + 2 ≤ rt2 := by dsimp only [rt2]; omega
  simp only [inv, hge, ↓reduceIte] at hacc; subst hacc
  have hsnd := runsIn_prim (op := .snd) hrep
  simp only [evalPrim] at hsnd
  refine runsIn_mono hsnd ?_
  have h1 : (q.length + 1) * (Bstep + 1) ≤
      (q.length + 1) * (100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140 - 15) :=
    Nat.mul_le_mul_left _ (by dsimp only [Bstep]; omega)
  have h2 : (q.length + 1) * (100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140) =
      (q.length + 1) * (100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140 - 15) + 15 * (q.length + 1) := by
    have : (100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140 - 15) + 15 =
        100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140 := by omega
    calc (q.length + 1) * (100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140)
        = (q.length + 1) * ((100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140 - 15) + 15) := by rw [this]
      _ = _ := by ring
  simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_replicate, List.length_nil,
    List.length_cons]
  omega

/-- Universal oracle-free simulation of `decodeWordProg e` on `(x, r)` with budget `2 ^ |z|`. -/
def simOutUniv (z r : Word) : Bool :=
  let (e, _, _, x) := parseTagWord z
  match evalProg emptyOracle (2 ^ z.length) [.pair (.word x) (.word r)] (decodeWordProg e) with
  | some (rv, _, _) => valIsTrue rv
  | none => false

/-- Oracle-free `WordProg` computing `boolVal (simOutUniv z r)` on `[.pair (.word z) (.word r)]`. -/
def simOutUnivProg : WordProg :=
  .letIn (.call (.prim .fst (.var 0)) parseTagProg)
    (.letIn (.call (.prim .fst (.var 1)) pow2WordProg)
      (.ite (.prim .snd (.simProg (.mkPair (.prim .fst (.var 1))
          (.mkPair (.mkPair (.prim .snd (.prim .snd (.prim .snd (.var 1)))) (.prim .snd (.var 2)))
            (.mkPair (.constVal .nil) (.var 0))))))
        (.constVal (boolVal true)) (.constVal .nil)))

/-- `simOutUnivProg` computes `boolVal (simOutUniv z r)` in fuel `O((|z| + 1) * 2 ^ |z| + |r|)`. -/
theorem runsIn_simOutUnivProg (A : Oracle) (z r : Word) :
    RunsIn A [.pair (.word z) (.word r)] simOutUnivProg
      ((z.length + 1) * (100 * z.length + 700) + (z.length + 1) * (6 * 2 ^ z.length + 15) +
        8 * 2 ^ z.length + 30 * (z.length + r.length) + 800)
      (boolVal (simOutUniv z r)) [] := by
  set arg := Val.pair (.word z) (.word r)
  set e := (parseTagWord z).1; set c := (parseTagWord z).2.1
  set k := (parseTagWord z).2.2.1; set x := (parseTagWord z).2.2.2
  have hb := parseTagWord_bounds z
  have hez : e ≤ z.length := hb.1; have hcz : c ≤ z.length := hb.2.1
  have hkz : k ≤ z.length := hb.2.2.1; have hxz : x.length ≤ z.length := hb.2.2.2
  have hne : (natToWord e).length ≤ z.length := le_trans (natToWord_length_le_self e) hez
  set pt := Val.pair (.word (natToWord e)) (.pair (.word (zerosWord c)) (.pair (.word (zerosWord k)) (.word x)))
  have hp := runsIn_call (runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := [arg]) (i := 0) (v := arg) rfl))
    (by simp only [evalPrim, arg]; exact runsIn_parseTagProg A z)
  simp only [List.append_nil] at hp
  set e1 : List Val := [pt, arg]
  have hpow := runsIn_call (runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := e1) (i := 1) (v := arg) rfl))
    (by simp only [evalPrim, arg]; exact runsIn_pow2WordProg A z)
  simp only [List.append_nil] at hpow
  set e2 : List Val := [.word (zerosWord (2 ^ z.length)), pt, arg]
  have hcode := runsIn_prim (op := .fst) (runsIn_var_eq (A := A) (env := e2) (i := 1) (v := pt) rfl)
  simp only [evalPrim, pt] at hcode
  have hxR := runsIn_prim (op := .snd) (runsIn_prim (op := .snd) (runsIn_prim (op := .snd)
    (runsIn_var_eq (A := A) (env := e2) (i := 1) (v := pt) rfl)))
  simp only [evalPrim, pt] at hxR
  have hrR := runsIn_prim (op := .snd) (runsIn_var_eq (A := A) (env := e2) (i := 2) (v := arg) rfl)
  simp only [evalPrim, arg] at hrR
  have hsimArg := runsIn_mkPair hcode (runsIn_mkPair (runsIn_mkPair hxR hrR)
    (runsIn_mkPair (runsIn_const A e2 .nil)
      (runsIn_var_eq (A := A) (env := e2) (i := 0) (v := .word (zerosWord (2 ^ z.length))) rfl)))
  simp only [List.append_nil] at hsimArg
  have hsim := runsIn_simProg hsimArg
  have htblEq : lookupTable (decodeTable .nil) = emptyOracle := by funext w; rfl
  have hres := runsIn_prim (op := .snd) hsim
  simp only [zerosWord, List.length_replicate, wordToNat_natToWord, htblEq] at hres
  have hite : RunsIn A e2
      (.ite (.prim .snd (.simProg (.mkPair (.prim .fst (.var 1))
          (.mkPair (.mkPair (.prim .snd (.prim .snd (.prim .snd (.var 1)))) (.prim .snd (.var 2)))
            (.mkPair (.constVal .nil) (.var 0))))))
        (.constVal (boolVal true)) (.constVal .nil))
      (8 * 2 ^ z.length + 24 * (z.length + r.length) + 120) (boolVal (simOutUniv z r)) [] := by
    cases hev : evalProg emptyOracle (2 ^ z.length) [.pair (.word x) (.word r)] (decodeWordProg e) with
    | none =>
        rw [hev] at hres; simp only [evalPrim] at hres
        have h1 := runsIn_ite (t := .constVal (boolVal true)) hres (by
          simp only [valIsTrue, Bool.false_eq_true, ↓reduceIte]; exact runsIn_const A e2 .nil)
        simp only [List.nil_append] at h1
        have hsimF : simOutUniv z r = false := by simp [simOutUniv, e, x, hev]
        rw [hsimF]; refine runsIn_mono h1 ?_
        simp only [primCost, evalPrim, valSize, List.length_replicate]; omega
    | some trip =>
        rcases trip with ⟨rv, trv, remv⟩
        rw [hev] at hres; simp only [evalPrim] at hres
        have hrvSz : valSize rv ≤ x.length + r.length + 2 ^ z.length + 4 := by
          have h1 := evalProg_valSize_le hev
          have hremLe : remv ≤ 2 ^ z.length := evalProg_rem_le hev
          have h2 : maxEnvSize [.pair (.word x) (.word r)] = x.length + r.length + 3 := by
            simp only [maxEnvSize, valSize]; omega
          rw [h2] at h1; omega
        have hsimT : simOutUniv z r = valIsTrue rv := by simp [simOutUniv, e, x, hev]
        rw [hsimT]
        have h1 := runsIn_ite (t := .constVal (boolVal true)) (e := .constVal .nil) hres (by
          show RunsIn A e2 (if valIsTrue rv then .constVal (boolVal true) else .constVal .nil)
            4 (boolVal (valIsTrue rv)) []
          cases hv : valIsTrue rv
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact runsIn_mono (runsIn_const A e2 .nil) (by simp [valSize])
          · simp only [↓reduceIte]
            exact runsIn_mono (runsIn_const A e2 (boolVal true)) (by simp [boolVal, valSize]))
        simp only [List.nil_append] at h1
        refine runsIn_mono h1 ?_
        simp only [primCost, evalPrim, valSize, List.length_replicate]; omega
  have htop := runsIn_letIn hp (runsIn_letIn hpow hite)
  simp only [List.append_nil] at htop
  refine runsIn_mono htop ?_
  simp only [primCost, evalPrim, valSize, arg]; omega

end PNP.AS94PMeasureUnionAndConservationCore
