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

private abbrev rv (A : Oracle) (env : List Val) (i : ℕ) {v : Val}
    (hv : env.getD i .nil = v := by rfl) : RunsIn A env (.var i) 1 v [] :=
  runsIn_var_eq hv
private abbrev rvp (A : Oracle) (env : List Val) (i : ℕ) (v : Val)
    (hv : env.getD i .nil = v := by rfl) : RunsIn A env (.var i) 1 v [] :=
  runsIn_var_eq hv
private abbrev rp {A : Oracle} {env : List Val} {e : WordProg} {B : ℕ} {v : Val} {tr : List Word}
    (op : PrimOp) (h : RunsIn A env e B v tr) :
    RunsIn A env (.prim op e) (B + primCost op v + 1) (evalPrim op v) tr :=
  runsIn_prim (op := op) h
private abbrev rp2 {A : Oracle} {env : List Val} {e₁ e₂ : WordProg} {B₁ B₂ : ℕ} {v₁ v₂ : Val}
    {tr₁ tr₂ : List Word} (op : PrimOp) (h₁ : RunsIn A env e₁ B₁ v₁ tr₁) (h₂ : RunsIn A env e₂ B₂ v₂ tr₂) :=
  runsIn_prim (op := op) (runsIn_mkPair h₁ h₂)
private abbrev rvpE (env : List Val) (i : ℕ) (v : Val)
    (hv : env.getD i .nil = v := by rfl) : RunsIn emptyOracle env (.var i) 1 v [] :=
  runsIn_var_eq hv
private abbrev rcE (env : List Val) (v : Val) := runsIn_const emptyOracle env v
private abbrev rF (A : Oracle) (env : List Val) (i : ℕ) (v : Val) (hv : env.getD i .nil = v := by rfl) :=
  rp .fst (rvp A env i v hv)
private abbrev rS (A : Oracle) (env : List Val) (i : ℕ) (v : Val) (hv : env.getD i .nil = v := by rfl) :=
  rp .snd (rvp A env i v hv)
private abbrev rFE (env : List Val) (i : ℕ) (v : Val) (hv : env.getD i .nil = v := by rfl) :=
  rp .fst (rvpE env i v hv)
private abbrev rSE (env : List Val) (i : ℕ) (v : Val) (hv : env.getD i .nil = v := by rfl) :=
  rp .snd (rvpE env i v hv)

private abbrev rC (A : Oracle) (env : List Val) (v : Val) := runsIn_const A env v
private theorem pc_fst (v : Val) : primCost .fst v = valSize (evalPrim .fst v) := rfl
private theorem pc_snd (v : Val) : primCost .snd v = valSize (evalPrim .snd v) := rfl
private theorem pc_nextW (v : Val) : primCost .nextW v = valSize (evalPrim .nextW v) := rfl
private theorem pc_cf (v : Val) : primCost .consFalse v = valSize (evalPrim .consFalse v) := rfl
private theorem pc_wl (v : Val) : primCost .wordLenUnary v = valSize (evalPrim .wordLenUnary v) := rfl

private theorem zerosWord_lt_iff (a b : ℕ) :
    wordToNat (zerosWord a) < wordToNat (zerosWord b) ↔ a < b := by
  rw [wordToNat_zerosWord, wordToNat_zerosWord]
  constructor
  · intro h; by_contra hge; push Not at hge
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge; omega
  · intro h
    have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h
    have h2 := Nat.one_le_pow a 2 (by omega)
    rw [pow_succ] at h1; omega

private lemma two_pos_q : (0 : ℚ) < 2 := by exact_mod_cast (by decide : 0 < 2)
private lemma two_nonneg_q : (0 : ℚ) ≤ 2 := two_pos_q.le
private lemma half_nonneg_q : (0 : ℚ) ≤ 1 / 2 := div_nonneg zero_le_one two_nonneg_q
private lemma half_pos_q : (0 : ℚ) < 1 / 2 := div_pos zero_lt_one two_pos_q
private lemma half_mul_two_left : (1 / 2 : ℚ) * 2 = 1 := by
  rw [one_div, inv_mul_cancel₀ (ne_of_gt two_pos_q)]
private lemma two_mul_half_q : (2 : ℚ) * (1 / 2 : ℚ) = 1 := by
  rw [one_div, mul_inv_cancel₀ (ne_of_gt two_pos_q)]
private lemma not_two_le_one_q : ¬ ((2 : ℚ) ≤ 1) := by exact_mod_cast (by decide : ¬ (2 ≤ 1))
private lemma not_add_one_le_q {a b : ℚ} (h1 : a + 1 ≤ b) (h2 : b ≤ a) : False :=
  not_lt_of_ge (le_trans h1 h2) (lt_add_one a)

private theorem ratSize_zero_le : ratSize 0 ≤ 4 :=
  le_trans (ratSize_le_ratMaxLog 0) (by simp [ratMaxLog]; decide)
private theorem ratSize_one_le : ratSize 1 ≤ 4 :=
  le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
private theorem ratSize_two_le : ratSize 2 ≤ 4 :=
  le_trans (ratSize_le_ratMaxLog 2) (by simp [ratMaxLog]; decide)
private theorem ratMaxLog_half_le : ratMaxLog (1 / 2 : ℚ) ≤ 2 := by
  simpa using ratMaxLog_half_pow 1
private theorem ratSize_half_le : ratSize (1 / 2 : ℚ) ≤ 6 :=
  le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_half_le; omega)

private theorem ratMaxLog_one_eq : ratMaxLog (1 : ℚ) = 1 := by simp [ratMaxLog]; decide
private theorem ratMaxLog_zero_eq : ratMaxLog (0 : ℚ) = 1 := by simp [ratMaxLog]; decide

private theorem ratSize_of_ratMaxLog_mul_le {q : ℚ} {m n K : ℕ}
    (hm : m ≤ n) (hq : ratMaxLog q ≤ m * K + 1) :
    ratSize q ≤ 2 * n * K + 4 := by
  have h1 := ratSize_le_ratMaxLog q
  have h2 : m * K ≤ n * K := Nat.mul_le_mul_right K hm
  have h3 : 2 * (n * K) = 2 * n * K := (Nat.mul_assoc 2 n K).symm
  omega

private theorem list_eq_nil_of_forall_false {α : Type*} {l : List α} (h : ∀ x ∈ l, False) : l = [] := by
  cases l with | nil => rfl | cons q _ => exact False.elim (h q (List.mem_cons_self ..))

private theorem nat_mul_n_add_one_le {len a b K n : ℕ} (hn : 1 ≤ n) (hb : b + 1 ≤ K)
    (hlen : len ≤ a * n ^ b) : len * (n + 1) ≤ 2 * a * n ^ K := by
  have hnb : n ^ b * n ≤ n ^ K := by rw [← pow_succ]; exact Nat.pow_le_pow_right hn hb
  have h1 : len * (n + 1) ≤ (a * n ^ b) * (2 * n) := Nat.mul_le_mul hlen (by omega)
  have h2 : a * n ^ b * (2 * n) = 2 * a * (n ^ b * n) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (n ^ b) 2 n, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
  exact Nat.le_trans h1 (h2 ▸ Nat.mul_le_mul_left (2 * a) hnb)

/-! ## Section 1: Fundamental `P`-Measure Axioms and Constructive `P`-Union Closure -/

/-- **Empty-Set Axiom (`hasPMeasureZero_empty`):** The empty class has `P`-measure zero. -/
theorem hasPMeasureZero_empty : HasPMeasureZero (∅ : Set Lang) := by
  refine ⟨⟨fun _ => 1, isMartingale_const zero_le_one, emptyDepSet, validDepSet_empty,
    .constVal (.rat 1), valSize (.rat 1) + 1, 0, fun L x => ?_⟩, fun _ h => False.elim h⟩
  rcases (rC L [.word x] (.rat 1)).eval with ⟨r, hr⟩
  exact ⟨[], r, hr, fun _ h => by cases h⟩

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
      simp only [encodeWordList, valSize, List.length_cons, Nat.succ_mul]; omega

private theorem valSize_encodeWordList_mul_le {ws : List Word} {xLen lenB m : ℕ}
    (hw : ∀ w ∈ ws, w.length ≤ xLen) (hlen : ws.length ≤ lenB) (hx : xLen + 2 ≤ m) :
    valSize (encodeWordList ws) ≤ lenB * m + 1 :=
  le_trans (valSize_encodeWordList_le ws xLen hw)
    (Nat.add_le_add_right (Nat.mul_le_mul hlen hx) 1)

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
    rw [Nat.add_mul]; omega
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
    have hrun := rp .mergeWordLists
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
    have hb1 : (D₁ x).length * (n + 1) ≤ 2 * a₁ * n ^ K :=
      nat_mul_n_add_one_le (by omega) (le_trans (Nat.add_le_add_right (le_max_left _ _) 1) (le_max_right _ _)) (ha₁ x)
    have hb2 : (D₂ x).length * (n + 1) ≤ 2 * a₂ * n ^ K :=
      nat_mul_n_add_one_le (by omega) (le_trans (Nat.add_le_add_right (le_max_right _ _) 1) (le_max_right _ _)) (ha₂ x)
    have hCeq : C * n ^ K = c₁ * n ^ K + c₂ * n ^ K + 8 * a₁ * n ^ K + 8 * a₂ * n ^ K + 28 * n ^ K := by
      simp only [C, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
    have hB : c₁ * n ^ k₁ + c₂ * n ^ k₂ + valSize (.pair (encodeWordList (D₁ x)) (encodeWordList (D₂ x))) + 1 +
        primCost .mergeWordLists (.pair (encodeWordList (D₁ x)) (encodeWordList (D₂ x))) + 1 ≤ C * n ^ K := by
      have hxn : x.length + 2 = n + 1 := by omega
      rw [hxn] at hsz1 hsz2 hszm
      have hlenm' : (mergeSortedWords (D₁ x) (D₂ x)).length * (n + 1) ≤
          (D₁ x).length * (n + 1) + (D₂ x).length * (n + 1) :=
        Nat.le_trans (Nat.mul_le_mul_right (n + 1) hlenm) (Nat.add_mul _ _ _).le
      have h81 : 4 * ((D₁ x).length * (n + 1)) ≤ 8 * a₁ * n ^ K :=
        Nat.le_trans (Nat.mul_le_mul_left 4 hb1) (by rw [← Nat.mul_assoc, ← Nat.mul_assoc])
      have h82 : 4 * ((D₂ x).length * (n + 1)) ≤ 8 * a₂ * n ^ K :=
        Nat.le_trans (Nat.mul_le_mul_left 4 hb2) (by rw [← Nat.mul_assoc, ← Nat.mul_assoc])
      clear hrun hp₁ hp₂ ha₁ ha₂ hof₁ hof₂ h₁ h₂
      simp only [primCost, evalPrim, decodeWordList_encodeWordList, valSize]; omega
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
  refine ⟨⟨d, isMartingale_add (isMartingale_smul half_nonneg_q M₁.isMart)
      (isMartingale_smul half_nonneg_q M₂.isMart),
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
    have hmlHalf : ratMaxLog (1 / 2 : ℚ) ≤ 2 := ratMaxLog_half_le
    have hszHalf : ratSize (1 / 2 : ℚ) ≤ 6 := ratSize_half_le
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
    have h1 := rp2 .ratMul (rC L [.word x] (.rat (1 / 2)))
      (runsIn_of_eval hev₁)
    have h2 := rp2 .ratMul (rC L [.word x] (.rat (1 / 2)))
      (runsIn_of_eval hev₂)
    have hrun := rp2 .ratAdd h1 h2
    simp only [evalPrim, valToRat, List.nil_append] at hrun
    have hnK : n ≤ n ^ K := le_trans (by simp) (Nat.pow_le_pow_right (by omega : 1 ≤ n) (le_max_right _ _))
    have h1n : 1 ≤ n ^ K := Nat.one_le_pow _ _ (by omega)
    have ht1 : M₁.c * n ^ M₁.k ≤ M₁.c * n ^ K := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_left _ _)))
    have ht2 : M₂.c * n ^ M₂.k ≤ M₂.c * n ^ K := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hCeq : C * n ^ K = 16 * M₁.c * n ^ K + 16 * M₂.c * n ^ K + 124 * n ^ K := by
      simp only [C, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
    rcases (runsIn_mono hrun (B' := C * n ^ K) (by
      have hnx : x.length + 1 = n := rfl
      have h16_1 : 16 * ratSize q₁ ≤ 16 * (M₁.c * n ^ K + n ^ K) :=
        Nat.mul_le_mul_left 16 (by omega)
      have h16_2 : 16 * ratSize q₂ ≤ 16 * (M₂.c * n ^ K + n ^ K) :=
        Nat.mul_le_mul_left 16 (by omega)
      have h16_1' : 16 * (M₁.c * n ^ K + n ^ K) = 16 * M₁.c * n ^ K + 16 * n ^ K := by
        rw [Nat.mul_add, Nat.mul_assoc]
      have h16_2' : 16 * (M₂.c * n ^ K + n ^ K) = 16 * M₂.c * n ^ K + 16 * n ^ K := by
        rw [Nat.mul_add, Nat.mul_assoc]
      clear hrun h1 h2 hev₁ hev₂ hM₁ hM₂
      simp only [hnx, primCost, evalPrim, valToRat, valSize]; omega)).eval with ⟨r, hr⟩
    refine ⟨tr₁ ++ tr₂, r, hr, fun q hq => ?_⟩
    rw [mem_mergeSortedWords]
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (htr₁ q hq)
    · exact Or.inr (htr₂ q hq)
  · intro B
    rcases hL with hL | hL
    · rcases hM₁ L hL (2 * B) with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h1 := mul_le_mul_of_nonneg_left hm half_nonneg_q
      rw [← mul_assoc, half_mul_two_left, one_mul] at h1
      exact le_add_of_le_of_nonneg h1 (mul_nonneg half_nonneg_q (M₂.isMart.1 _))
    · rcases hM₂ L hL (2 * B) with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h2 := mul_le_mul_of_nonneg_left hm half_nonneg_q
      rw [← mul_assoc, half_mul_two_left, one_mul] at h2
      exact le_add_of_nonneg_of_le (mul_nonneg half_nonneg_q (M₁.isMart.1 _)) h2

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
  · unfold delayUnitMartingale; split; · exact zero_le_one
    split; · exact zero_le_one
    exact div_nonneg (hd.1 w) (hd.1 _)
  · by_cases hlt : w.length < cut
    · have h1 : w.length ≤ cut := Nat.le_of_lt hlt
      have h2 : w.length + 1 ≤ cut := by omega
      simp only [delayUnitMartingale, List.length_append, List.length_singleton, cut, h1, h2, ↓reduceIte]
      rw [one_add_one_eq_two, mul_one]
    · by_cases heq : w.length = cut
      · have h1 : w.length ≤ cut := le_of_eq heq
        have h2 : ¬ w.length + 1 ≤ cut := by omega
        have htf : (w ++ [false]).take cut = w := by rw [← heq]; simp
        have htt : (w ++ [true]).take cut = w := by rw [← heq]; simp
        simp only [delayUnitMartingale, List.length_append, List.length_singleton,
          cut, h1, h2, htf, htt, ↓reduceIte]
        by_cases h0 : d w = 0
        · simp only [h0, ↓reduceIte]; rw [one_add_one_eq_two, mul_one]
        · simp only [h0, ↓reduceIte]; rw [← add_div, ← hd.2 w, mul_div_cancel_right₀ _ h0, mul_one]
      · have h1 : ¬ w.length ≤ cut := by omega
        have h2 : ¬ w.length + 1 ≤ cut := by omega
        have htf : (w ++ [false]).take cut = w.take cut := List.take_append_of_le_length (by omega)
        have htt : (w ++ [true]).take cut = w.take cut := List.take_append_of_le_length (by omega)
        simp only [delayUnitMartingale, List.length_append, List.length_singleton,
          cut, h1, h2, htf, htt, ↓reduceIte]
        by_cases h0 : d (w.take (2 ^ k - 1)) = 0
        · simp only [h0, ↓reduceIte]; rw [one_add_one_eq_two, mul_one]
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
    · exact not_add_one_le_q hm (le_trans (hM m hmc) (le_max_left M 0))
    · have htake : charPrefix L m = charPrefix L cut ++ (charPrefix L m).drop cut := by
        rw [← charPrefix_take L (by omega : cut ≤ m), List.take_append_drop]
      have hz := isSuperMartingale_zero_absorbing hd.isSuperMartingale h0 ((charPrefix L m).drop cut)
      rw [← htake] at hz
      exact not_add_one_le_q hm (le_trans hz.le (le_max_right M 0))
  have hcut_pos : 0 < d (charPrefix L cut) := lt_of_le_of_ne (hd.1 _) (Ne.symm hcut_ne)
  intro B
  rcases hS (max (B * d (charPrefix L cut)) (M + 1)) with ⟨m, hm⟩
  have hmgt : cut < m := by
    by_contra hle; push Not at hle
    exact not_add_one_le_q (le_trans (le_max_right _ _) hm) (hM m hle)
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
        congr 1; rw [← two_mul, pow_succ' (1 / 2 : ℚ) (m + 1), ← mul_assoc, two_mul_half_q, one_mul]

/-- `unionRatMartingale d` is an exact rational martingale whenever every `d k` is a martingale. -/
theorem isMartingale_unionRatMartingale {d : ℕ → RatMartingale} (hd : ∀ k, IsMartingale (d k)) :
    IsMartingale (unionRatMartingale d) := by
  refine ⟨fun w => add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg half_nonneg_q _)
      ((isMartingale_delayUnitMartingale k (hd k)).1 w)) (pow_nonneg half_nonneg_q _), fun w => ?_⟩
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
    rw [← mul_add, ← hm, mul_left_comm]
  rw [add_add_add_comm, hsum, ← two_mul, mul_add]

/-- If any component `d k` succeeds on `L`, then `unionRatMartingale d` succeeds on `L`. -/
theorem succeeds_unionRatMartingale {d : ℕ → RatMartingale} (hd : ∀ k, IsMartingale (d k))
    {k : ℕ} {L : Lang} (hS : Succeeds (d k) L) : Succeeds (unionRatMartingale d) L := by
  intro B
  rcases succeeds_delayUnitMartingale k (hd k) hS (max (B * (2 : ℚ) ^ (k + 1)) 2) with ⟨m, hm⟩
  by_cases hmk : m ≤ 2 ^ k - 1
  · have h1 : delayUnitMartingale k (d k) (charPrefix L m) = 1 := by simp [delayUnitMartingale, hmk]
    rw [h1] at hm; exact absurd (le_trans (le_max_right _ _) hm) not_two_le_one_q
  · have hkN : k ≤ (natToWord m).length := (natToWord_length_ge_iff m k).mpr (by omega)
    refine ⟨m, ?_⟩
    unfold unionRatMartingale; simp only [charPrefix_length]
    have hle_sum := Finset.single_le_sum (f := fun j =>
        ((1 / 2 : ℚ) ^ (j + 1)) * delayUnitMartingale j (d j) (charPrefix L m))
      (fun j _ => mul_nonneg (pow_nonneg half_nonneg_q _) ((isMartingale_delayUnitMartingale j (hd j)).1 _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN))
    have htail : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ ((natToWord m).length + 1) := pow_nonneg half_nonneg_q _
    have hB : B ≤ ((1 / 2 : ℚ) ^ (k + 1)) * delayUnitMartingale k (d k) (charPrefix L m) := by
      have hinv : (1 / 2 : ℚ) ^ (k + 1) = ((2 : ℚ) ^ (k + 1))⁻¹ := by rw [one_div, inv_pow]
      rw [hinv, inv_mul_eq_div, le_div_iff₀ (pow_pos two_pos_q (k + 1))]
      exact le_trans (le_max_left _ _) hm
    exact le_trans (le_trans hB hle_sum) (le_add_of_nonneg_right htail)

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
      simp only [unionDepAux, Nat.succ_mul]; omega

private def unionDepStepD (pDep : WordProg) : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.mkPair (.prim .consFalse (.var 0))
      (.prim .mergeWordLists
        (.mkPair (.prim .snd (.var 1)) (.call (.mkPair (.var 0) (.var 2)) pDep))))

private def unionDepProgU (pDep : WordProg) : WordProg :=
  .prim .snd (.repeatW (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 0)))
    (.mkPair (.constVal (.word [])) (.constVal .nil))) (unionDepStepD pDep))

private theorem unionDep_fuel_bound (cDep kDep cCard kCard n Bcard Bstep lenU szU : ℕ)
    (hn : 1 ≤ n)
    (hBcard : Bcard = cCard * (2 * n) ^ kCard)
    (hBstep : Bstep = cDep * (2 * n) ^ kDep + 8 * (n * Bcard * (n + 1) + n + 4) + 60)
    (hlenU : lenU ≤ n * Bcard)
    (hszU : szU ≤ n * Bcard * (n + 1) + 1) :
    4 * n + 20 + n * (Bstep + 1) + 2 + (lenU * (n + 1) + 1 + szU + 1) + 1 ≤
      (40 * (cDep * 2 ^ kDep + cCard * 2 ^ kCard + 4) + 120) * n ^ (max kDep (kCard + 2) + 2) := by
  set K := max kDep (kCard + 2) + 2
  set C := 40 * (cDep * 2 ^ kDep + cCard * 2 ^ kCard + 4) + 120
  have hB1 : n * (cDep * (2 * n) ^ kDep) ≤ cDep * 2 ^ kDep * n ^ K := by
    have h1 := Nat.mul_le_mul_left cDep (Nat.mul_le_mul_right n
      (show (2 * n) ^ kDep ≤ 2 ^ kDep * n ^ kDep by rw [Nat.mul_pow]))
    have h2 := Nat.mul_le_mul_left (cDep * 2 ^ kDep) (Nat.pow_le_pow_right hn (by omega : kDep + 1 ≤ K))
    rw [show cDep * ((2 * n) ^ kDep * n) = n * (cDep * (2 * n) ^ kDep) from by ac_rfl,
      show cDep * (2 ^ kDep * n ^ kDep * n) = cDep * 2 ^ kDep * (n ^ kDep * n) from by ac_rfl, ← pow_succ] at h1
    exact le_trans h1 h2
  have hB2 : n * (n * Bcard * (n + 1)) ≤ 2 * (cCard * 2 ^ kCard * n ^ K) := by
    have hnn : n * (n + 1) ≤ 2 * (n * n) := by
      have := Nat.mul_le_mul_left n (by omega : n + 1 ≤ 2 * n)
      rwa [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc] at this
    have h1 := Nat.mul_le_mul_left (cCard * 2 ^ kCard * n ^ kCard * n) hnn
    have h2 := Nat.mul_le_mul_left (2 * (cCard * 2 ^ kCard))
      (Nat.pow_le_pow_right hn (by omega : kCard + 3 ≤ K))
    rw [show cCard * 2 ^ kCard * n ^ kCard * n * (n * (n + 1)) = n * (n * Bcard * (n + 1)) from by
        rw [hBcard, Nat.mul_pow]; ac_rfl,
      show cCard * 2 ^ kCard * n ^ kCard * n * (2 * (n * n)) =
        2 * (cCard * 2 ^ kCard) * n ^ (kCard + 3) from by
        rw [pow_succ, pow_succ, pow_succ]; ac_rfl] at h1
    rw [Nat.mul_assoc 2 (cCard * 2 ^ kCard) (n ^ K)] at h2; exact le_trans h1 h2
  have hn2 : n * n ≤ n ^ K := by rw [← Nat.pow_two]; exact Nat.pow_le_pow_right hn (by omega)
  have hn1 : 1 ≤ n ^ K := Nat.one_le_pow _ _ hn
  have hnle : n ≤ n ^ K := Nat.le_self_pow (by omega) n
  have hnb : n * Bcard * (n + 1) ≤ n * (n * Bcard * (n + 1)) := Nat.le_mul_of_pos_left _ hn
  have hlenU' : lenU * (n + 1) ≤ n * Bcard * (n + 1) := Nat.mul_le_mul_right _ hlenU
  have hCeq : C * n ^ K = 40 * (cDep * 2 ^ kDep * n ^ K) + 40 * (cCard * 2 ^ kCard * n ^ K) + 280 * n ^ K := by
    dsimp only [C]; simp only [Nat.add_mul, Nat.mul_add]
    rw [show 40 * (cDep * 2 ^ kDep) * n ^ K = 40 * (cDep * 2 ^ kDep * n ^ K) from by ac_rfl,
      show 40 * (cCard * 2 ^ kCard) * n ^ K = 40 * (cCard * 2 ^ kCard * n ^ K) from by ac_rfl]; omega
  have hexp : n * (Bstep + 1) =
      n * (cDep * (2 * n) ^ kDep) + 8 * (n * (n * Bcard * (n + 1))) + 8 * (n * n) + 93 * n := by
    rw [hBstep]; simp only [Nat.mul_add, Nat.mul_one]
    rw [show n * (8 * (n * Bcard * n)) = 8 * (n * (n * Bcard * n)) from by ac_rfl,
      show n * (8 * (n * Bcard)) = 8 * (n * (n * Bcard)) from by ac_rfl,
      show n * (8 * n) = 8 * (n * n) from by ac_rfl,
      show n * (8 * 4) = 32 * n from by rw [show (32 : ℕ) = 8 * 4 from rfl]; ac_rfl,
      show n * 60 = 60 * n from Nat.mul_comm _ _]
    omega
  omega

private theorem unionDep_validDepSet (F : UniformPTimeMartingaleFamily) :
    ValidDepSet (unionDep F.dep) := by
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
      fun k _ => le_trans (F.card_bound k x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hle := unionDepAux_length_le F.dep x _ (x.length + 1) hB
    unfold unionDep; rw [Nat.mul_pow] at hle
    exact le_trans hle (le_of_eq (by rw [pow_succ]; ac_rfl))
  · set K := max F.kDep (F.kCard + 2) + 2
    set C := 40 * (F.cDep * 2 ^ F.kDep + F.cCard * 2 ^ F.kCard + 4) + 120
    refine ⟨unionDepProgU F.pDep, C, K,
      by simp [unionDepProgU, unionDepStepD, WordProg.isOracleFree, F.pDep_oracleFree], fun x => ?_⟩
    set n := x.length + 1
    set Bcard := F.cCard * (2 * n) ^ F.kCard
    set Bstep := F.cDep * (2 * n) ^ F.kDep + 8 * (n * Bcard * (n + 1) + n + 4) + 60
    have hcnt : RunsIn emptyOracle [.word x]
        (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 0)))
          (.mkPair (.constVal (.word [])) (.constVal .nil)))
        (4 * n + 20) (.pair (.word (zerosWord n)) (.pair (.word []) .nil)) [] := by
      have h1 := rp .consFalse (rp .wordLenUnary (rvpE ([.word x]) 0 (.word x)))
      have h3 := runsIn_mkPair h1 (runsIn_mkPair (rcE [.word x] (.word []))
        (rcE [.word x] .nil))
      simp only [evalPrim, valToWord, List.append_nil] at h3
      have hzw : false :: zerosWord x.length = zerosWord n := rfl
      rw [hzw] at h3
      refine runsIn_mono h3 ?_
      simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_cons,
        List.length_replicate, List.length_nil]; omega
    have hstep : ∀ j acc, j < n →
        acc = .pair (.word (zerosWord j)) (encodeWordList (unionDepAux F.dep x j)) →
        ∃ acc' tr', RunsIn emptyOracle (acc :: [.word x]) (unionDepStepD F.pDep) Bstep acc' tr' ∧
          acc' = .pair (.word (zerosWord (j + 1))) (encodeWordList (unionDepAux F.dep x (j + 1))) ∧
          ∀ q ∈ tr', False := by
      intro j acc hj hacc; subst hacc
      set ws := unionDepAux F.dep x j; set wk := F.dep j x
      have hwsLen : ws.length ≤ j * Bcard := unionDepAux_length_le F.dep x Bcard j (fun k hk =>
        le_trans (F.card_bound k x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
      have hwkLen : wk.length ≤ Bcard := le_trans (F.card_bound j x)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : j + x.length + 1 ≤ 2 * n) _))
      have hsz_ws : valSize (encodeWordList ws) ≤ n * Bcard * (n + 1) + 1 :=
        valSize_encodeWordList_mul_le (fun w hw => by
          rw [mem_unionDepAux] at hw; rcases hw with ⟨k, _, hkw⟩
          exact length_le_of_wordToNat_le (Nat.le_of_lt ((F.validDep k).strict_earlier x w hkw)))
          (le_trans hwsLen (Nat.mul_le_mul_right _ (by omega))) (by omega)
      have hsz_wk : valSize (encodeWordList wk) ≤ Bcard * (n + 1) + 1 :=
        valSize_encodeWordList_mul_le (fun w hw =>
          length_le_of_wordToNat_le (Nat.le_of_lt ((F.validDep j).strict_earlier x w hw))) hwkLen (by omega)
      have hsz_m : valSize (encodeWordList (mergeSortedWords ws wk)) ≤ n * Bcard * (n + 1) + 1 := by
        have hlen : (mergeSortedWords ws wk).length ≤ n * Bcard := by
          have hm := mergeSortedWords_length_le ws wk
          have hjb : (j + 1) * Bcard ≤ n * Bcard := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at hjb; omega
        exact valSize_encodeWordList_mul_le (fun w hw => by
          rw [mem_mergeSortedWords] at hw
          rcases hw with hw | hw
          · rw [mem_unionDepAux] at hw; rcases hw with ⟨k, _, hkw⟩
            exact length_le_of_wordToNat_le (Nat.le_of_lt ((F.validDep k).strict_earlier x w hkw))
          · exact length_le_of_wordToNat_le (Nat.le_of_lt ((F.validDep j).strict_earlier x w hw))) hlen (by omega)
      set e0 : List Val := [.pair (.word (zerosWord j)) (encodeWordList ws), .word x]
      have hfst := rFE e0 0 (.pair (.word (zerosWord j)) (encodeWordList ws))
      simp only [evalPrim] at hfst
      set env1 : List Val := [.word (zerosWord j),
        .pair (.word (zerosWord j)) (encodeWordList ws), .word x]
      have hcf := rp .consFalse (rvpE env1 0 (.word (zerosWord j)))
      have hsnd := rSE env1 1 (.pair (.word (zerosWord j)) (encodeWordList ws))
      rcases F.pDep_spec j x with ⟨rd, hrd⟩
      have hcall := runsIn_call (runsIn_mkPair (rvpE env1 0 (.word (zerosWord j)))
        (rvpE env1 2 (.word x))) (runsIn_of_eval hrd)
      have hfull := runsIn_letIn hfst (runsIn_mkPair hcf (rp2 .mergeWordLists hsnd hcall))
      simp only [evalPrim, valToWord, decodeWordList_encodeWordList, List.append_nil] at hfull
      have hzw : false :: zerosWord j = zerosWord (j + 1) := rfl
      rw [hzw] at hfull
      refine ⟨_, [], runsIn_mono hfull ?_, rfl, fun _ h => by cases h⟩
      have hTd : F.cDep * (j + x.length + 1) ^ F.kDep ≤ F.cDep * (2 * n) ^ F.kDep :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have hbn : Bcard * (n + 1) ≤ n * Bcard * (n + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
      simp only [primCost, evalPrim, valToWord, decodeWordList_encodeWordList,
        valSize, zerosWord, List.length_cons, List.length_replicate]
      dsimp only [wk, Bstep] at hsz_wk hsz_m ⊢
      clear hcnt hwsLen hwkLen hfull hfst hcf hsnd hcall hrd; omega
    rcases runsIn_repeatW (fun j acc => acc = .pair (.word (zerosWord j))
      (encodeWordList (unionDepAux F.dep x j))) (fun _ => False) hcnt rfl
      (by simpa [zerosWord] using hstep) with ⟨acc, tr', hrep, hacc, htrFalse⟩
    have htr : tr' = [] := list_eq_nil_of_forall_false htrFalse
    subst htr; subst hacc
    simp only [zerosWord, List.length_replicate, List.nil_append] at hrep
    have hsnd := rp .snd hrep
    simp only [evalPrim] at hsnd
    have hlenU : (unionDepAux F.dep x n).length ≤ n * Bcard := unionDepAux_length_le F.dep x Bcard n
      (fun k hk => le_trans (F.card_bound k x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
    have hszU : valSize (encodeWordList (unionDepAux F.dep x n)) ≤ n * Bcard * (n + 1) + 1 :=
      valSize_encodeWordList_mul_le (fun w hw => by
        rw [mem_unionDepAux] at hw; rcases hw with ⟨k, _, hkw⟩
        exact length_le_of_wordToNat_le (Nat.le_of_lt ((F.validDep k).strict_earlier x w hkw))) hlenU (by omega)
    have hB := unionDep_fuel_bound F.cDep F.kDep F.cCard F.kCard n Bcard Bstep
      (unionDepAux F.dep x n).length (valSize (encodeWordList (unionDepAux F.dep x n)))
      (by omega) rfl rfl (by dsimp only [n] at hlenU ⊢; exact hlenU) hszU
    have hpc : primCost .snd (.pair (.word (List.replicate n false)) (encodeWordList (unionDepAux F.dep x n))) =
        valSize (encodeWordList (unionDepAux F.dep x n)) := rfl
    refine (runsIn_mono hsnd (B' := C * n ^ K) ?_).eval
    rw [hpc]
    dsimp only [C, K, Bstep, Bcard, n] at hB ⊢
    clear hsnd hrep hcnt hstep hlenU hszU; omega

private def unionMartStepM (pMart : WordProg) : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .ratMul (.mkPair (.constVal (.rat (1 / 2))) (.prim .fst (.prim .snd (.var 1)))))
      (.letIn
        (.ite (.prim .ltWord (.mkPair (.var 1) (.var 3)))
          (.letIn (.call (.mkPair (.var 1) (.var 1)) pMart)
            (.ite (.prim .eqVal (.mkPair (.var 0) (.constVal (.rat 0))))
              (.constVal (.rat 1))
              (.prim .ratDiv (.mkPair (.call (.mkPair (.var 2) (.var 4)) pMart) (.var 0)))))
          (.constVal (.rat 1)))
        (.mkPair (.prim .consFalse (.var 2))
          (.mkPair (.var 1)
            (.prim .ratAdd (.mkPair (.prim .snd (.prim .snd (.var 3)))
              (.prim .ratMul (.mkPair (.var 1) (.var 0)))))))))

private def unionMartProgU (pMart : WordProg) : WordProg :=
  .letIn (.repeatW (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 0)))
      (.mkPair (.constVal (.word [])) (.mkPair (.constVal (.rat 1)) (.constVal (.rat 0))))) (unionMartStepM pMart))
    (.prim .ratAdd (.mkPair (.prim .snd (.prim .snd (.var 0))) (.prim .fst (.prim .snd (.var 0)))))

private theorem unionMart_term_ratMaxLog (F : UniformPTimeMartingaleFamily) (L : Lang) (x : Word)
    {j : ℕ} (hj : j < x.length + 1) :
    ratMaxLog (delayUnitMartingale j (F.d j) (charPrefix L (wordToNat x))) ≤
      2 * (3 * (x.length + 1) + F.cMart * (2 * (x.length + 1)) ^ F.kMart + 4) + 2 := by
  set n := x.length + 1
  set w := charPrefix L (wordToNat x)
  set Bm := 3 * n + F.cMart * (2 * n) ^ F.kMart + 4
  unfold delayUnitMartingale
  have hml1 := ratMaxLog_one_eq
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
        change ratSize (F.d j w) ≤ _ at hszx; dsimp only [Bm]; clear hevc hevx hm1 hm2 hm3; omega
      have hszc' : ratSize (F.d j (charPrefix L (wordToNat (zerosWord j)))) ≤ Bm := by
        dsimp only [Bm]; clear hevc hevx hm1 hm2 hm3; omega
      clear hevc hevx hszx hszc hTx hTc; omega

private theorem unionMart_sum_ratMaxLog (F : UniformPTimeMartingaleFamily) (L : Lang) (x : Word) :
    ∀ m ≤ x.length + 1,
      ratMaxLog (∑ j ∈ Finset.range m, ((1 / 2 : ℚ) ^ (j + 1)) *
        delayUnitMartingale j (F.d j) (charPrefix L (wordToNat x))) ≤
        m * (2 * (3 * (x.length + 1) + F.cMart * (2 * (x.length + 1)) ^ F.kMart + 4) + (x.length + 1) + 8) + 1
  | 0, _ => by simp [ratMaxLog_zero_eq]
  | t + 1, hm => by
      have ih := unionMart_sum_ratMaxLog F L x t (by omega)
      rw [Finset.sum_range_succ]
      have h1 := ratMaxLog_add_le
        (∑ j ∈ Finset.range t, ((1 / 2 : ℚ) ^ (j + 1)) * delayUnitMartingale j (F.d j) (charPrefix L (wordToNat x)))
        (((1 / 2 : ℚ) ^ (t + 1)) * delayUnitMartingale t (F.d t) (charPrefix L (wordToNat x)))
      have h2 := ratMaxLog_mul_le ((1 / 2 : ℚ) ^ (t + 1)) (delayUnitMartingale t (F.d t) (charPrefix L (wordToNat x)))
      have h3 := ratMaxLog_half_pow (t + 1)
      have h4 := unionMart_term_ratMaxLog F L x (by omega : t < x.length + 1)
      rw [Nat.succ_mul]; omega

private theorem unionMart_fuel_bound (cMart kMart n Bm Bstep szSn szFin : ℕ)
    (hn : 1 ≤ n)
    (hBm : Bm = 3 * n + cMart * (2 * n) ^ kMart + 4)
    (hBstep : Bstep = 2 * cMart * (2 * n) ^ kMart + 16 * (n * (2 * Bm + n + 8) + 2 * Bm + 2 * n) + 180)
    (hszSn : szSn ≤ 2 * n * (2 * Bm + n + 8) + 4)
    (hszFin : szFin ≤ 2 * n * (2 * Bm + n + 8) + 2 * n + 14) :
    4 * n + 80 + n * (Bstep + 1) + 2 +
      (1 + (n + 1 + 1 + szSn + (2 * n + 4) + 2) + 1 + szSn + 1 +
        (1 + (n + 1 + 1 + szSn + (2 * n + 4) + 2) + 1 + (2 * n + 4) + 1) +
        (szSn + (2 * n + 4) + 1) + 1 + szFin + 1) + 1 ≤
      (100 * (cMart * 2 ^ kMart + 4) + 2000) * n ^ (kMart + 3) := by
  set Km := kMart + 3
  set Cm := 100 * (cMart * 2 ^ kMart + 4) + 2000
  have hpow2 : (2 * n) ^ kMart ≤ 2 ^ kMart * n ^ kMart := by rw [Nat.mul_pow]
  have h1 : n ^ kMart * n ^ 2 ≤ n ^ Km := by
    rw [← pow_add]; exact Nat.pow_le_pow_right hn (by omega)
  have h2 : n ^ 3 ≤ n ^ Km := Nat.pow_le_pow_right hn (by omega)
  have h3 : n ^ 2 ≤ n ^ Km := Nat.pow_le_pow_right hn (by omega)
  have h4 : n ≤ n ^ Km := Nat.le_self_pow (by omega) n
  have h5 : 1 ≤ n ^ Km := Nat.one_le_pow _ _ hn
  set M := cMart * (2 * n) ^ kMart
  have hMC : n * (n * M) ≤ cMart * 2 ^ kMart * n ^ Km := by
    have hle := Nat.mul_le_mul_left cMart (Nat.mul_le_mul_right (n ^ 2) hpow2)
    rw [show cMart * ((2 * n) ^ kMart * n ^ 2) = n * (n * M) from by dsimp only [M]; rw [Nat.pow_two]; ac_rfl,
      show cMart * (2 ^ kMart * n ^ kMart * n ^ 2) = cMart * 2 ^ kMart * (n ^ kMart * n ^ 2) from by ac_rfl] at hle
    exact le_trans hle (Nat.mul_le_mul_left (cMart * 2 ^ kMart) h1)
  have hMC1 : n * M ≤ cMart * 2 ^ kMart * n ^ Km := le_trans (Nat.le_mul_of_pos_left _ hn) hMC
  have hMC0 : M ≤ cMart * 2 ^ kMart * n ^ Km := le_trans (Nat.le_mul_of_pos_left _ hn) hMC1
  have hCeq : Cm * n ^ Km = 100 * (cMart * 2 ^ kMart * n ^ Km) + 2400 * n ^ Km := by
    dsimp only [Cm]; simp only [Nat.add_mul, Nat.mul_add]
    rw [show 100 * (cMart * 2 ^ kMart) * n ^ Km = 100 * (cMart * 2 ^ kMart * n ^ Km) from by ac_rfl]; omega
  have hn3 : n * (n * n) = n ^ 3 := by rw [← Nat.pow_two, Nat.mul_comm n, ← pow_succ]
  have hn2 : n * n = n ^ 2 := (Nat.pow_two n).symm
  have hBm1 : 2 * Bm + n + 8 = 7 * n + 2 * M + 16 := by rw [hBm, Nat.mul_add, Nat.mul_add]; omega
  have hBm2 : 2 * Bm + 2 * n = 8 * n + 2 * M + 8 := by rw [hBm, Nat.mul_add, Nat.mul_add]; omega
  have hsnExp : 2 * n * (2 * Bm + n + 8) = 14 * (n * n) + 4 * (n * M) + 32 * n := by
    rw [hBm1]; simp only [Nat.mul_add]
    rw [show 2 * n * (7 * n) = 14 * (n * n) from by rw [show (14 : ℕ) = 2 * 7 from rfl]; ac_rfl,
      show 2 * n * (2 * M) = 4 * (n * M) from by rw [show (4 : ℕ) = 2 * 2 from rfl]; ac_rfl,
      show 2 * n * 16 = 32 * n from by rw [show (32 : ℕ) = 2 * 16 from rfl]; ac_rfl]
  have hstepExp : n * (Bstep + 1) =
      32 * (n * (n * M)) + 34 * (n * M) + 112 * (n * (n * n)) + 384 * (n * n) + 309 * n := by
    rw [hBstep, Nat.add_assoc (n * (2 * Bm + n + 8)) (2 * Bm) (2 * n), hBm1, hBm2]; simp only [Nat.mul_add]
    rw [show n * (2 * cMart * (2 * n) ^ kMart) = 2 * (n * M) from by dsimp only [M]; ac_rfl,
      show n * (16 * (n * (7 * n))) = 112 * (n * (n * n)) from by rw [show (112 : ℕ) = 16 * 7 from rfl]; ac_rfl,
      show n * (16 * (n * (2 * M))) = 32 * (n * (n * M)) from by rw [show (32 : ℕ) = 16 * 2 from rfl]; ac_rfl,
      show n * (16 * (n * 16)) = 256 * (n * n) from by rw [show (256 : ℕ) = 16 * 16 from rfl]; ac_rfl,
      show n * (16 * (8 * n)) = 128 * (n * n) from by rw [show (128 : ℕ) = 16 * 8 from rfl]; ac_rfl,
      show n * (16 * (2 * M)) = 32 * (n * M) from by rw [show (32 : ℕ) = 16 * 2 from rfl]; ac_rfl,
      show n * (16 * 8) = 128 * n from by rw [show (128 : ℕ) = 16 * 8 from rfl]; ac_rfl,
      show n * 180 = 180 * n from Nat.mul_comm _ _, Nat.mul_one]; omega
  rw [hsnExp] at hszSn hszFin; rw [hstepExp, hCeq]; clear hpow2; omega

/-- **Constructive `P`-Union Closure (`hasPMeasureZero_constructive_iUnion`):**
For every `UniformPTimeMartingaleFamily` `F`, the countable union `⋃ i, {L | Succeeds (F.d i) L}`
has `P`-measure zero. -/
theorem hasPMeasureZero_constructive_iUnion (F : UniformPTimeMartingaleFamily) :
    HasPMeasureZero (⋃ i : ℕ, {L : Lang | Succeeds (F.d i) L}) := by
  set Km := F.kMart + 3
  set Cm := 100 * (F.cMart * 2 ^ F.kMart + 4) + 2000
  refine ⟨⟨unionRatMartingale F.d, isMartingale_unionRatMartingale F.isMart,
    unionDep F.dep, unionDep_validDepSet F, unionMartProgU F.pMart, Cm, Km, fun L x => ?_⟩, fun L hL => ?_⟩
  · set n := x.length + 1
    set w := charPrefix L (wordToNat x)
    set S : ℕ → ℚ := fun m =>
      ∑ j ∈ Finset.range m, ((1 / 2 : ℚ) ^ (j + 1)) * delayUnitMartingale j (F.d j) w
    set Bm := 3 * n + F.cMart * (2 * n) ^ F.kMart + 4
    have hml_term := fun j (hj : j < n) => unionMart_term_ratMaxLog F L x hj
    have hml_S := fun m (hm : m ≤ n) => unionMart_sum_ratMaxLog F L x m hm
    set Bstep := 2 * F.cMart * (2 * n) ^ F.kMart + 16 * (n * (2 * Bm + n + 8) + 2 * Bm + 2 * n) + 180
    have hsz1 := ratSize_one_le; have hsz0 := ratSize_zero_le; have hszHalf := ratSize_half_le
    have hcnt : RunsIn L [.word x]
        (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 0)))
          (.mkPair (.constVal (.word [])) (.mkPair (.constVal (.rat 1)) (.constVal (.rat 0)))))
        (4 * n + 80) (.pair (.word (zerosWord n)) (.pair (.word []) (.pair (.rat 1) (.rat 0)))) [] := by
      have h1 := rp .consFalse (rp .wordLenUnary (rvp L ([.word x]) 0 (.word x)))
      have h3 := runsIn_mkPair h1 (runsIn_mkPair (rC L [.word x] (.word []))
        (runsIn_mkPair (rC L [.word x] (.rat 1)) (rC L [.word x] (.rat 0))))
      simp only [evalPrim, valToWord, List.append_nil] at h3
      have hzw : false :: zerosWord x.length = zerosWord n := rfl
      rw [hzw] at h3
      refine runsIn_mono h3 ?_
      simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_cons,
        List.length_replicate, List.length_nil]; omega
    have hstep : ∀ j acc, j < n →
        acc = .pair (.word (zerosWord j)) (.pair (.rat ((1 / 2 : ℚ) ^ j)) (.rat (S j))) →
        ∃ acc' tr', RunsIn L (acc :: [.word x]) (unionMartStepM F.pMart) Bstep acc' tr' ∧
          acc' = .pair (.word (zerosWord (j + 1))) (.pair (.rat ((1 / 2 : ℚ) ^ (j + 1))) (.rat (S (j + 1)))) ∧
          ∀ q ∈ tr', q ∈ unionDep F.dep x := by
      intro j acc hj hacc; subst hacc
      have hszP : ∀ m ≤ n, ratSize ((1 / 2 : ℚ) ^ m) ≤ 2 * n + 4 := fun m hm =>
        le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_half_pow m; omega)
      have hszPj := hszP j (by omega); have hszPj1 := hszP (j + 1) (by omega)
      have hszS : ∀ m ≤ n, ratSize (S m) ≤ 2 * n * (2 * Bm + n + 8) + 4 := fun m hm =>
        ratSize_of_ratMaxLog_mul_le hm (hml_S m hm)
      have hszSj := hszS j (by omega); have hszSj1 := hszS (j + 1) (by omega)
      set dj := delayUnitMartingale j (F.d j) w
      have hml_dj : ratMaxLog dj ≤ 2 * Bm + 2 := hml_term j hj
      have hszT : ratSize dj ≤ 4 * Bm + 6 := le_trans (ratSize_le_ratMaxLog _) (by omega)
      have hszPT : ratSize ((1 / 2 : ℚ) ^ (j + 1) * dj) ≤ 4 * Bm + 2 * n + 14 := by
        have := ratSize_le_ratMaxLog ((1 / 2 : ℚ) ^ (j + 1) * dj)
        have := ratMaxLog_mul_le ((1 / 2 : ℚ) ^ (j + 1)) dj
        have := ratMaxLog_half_pow (j + 1); omega
      set vAcc := Val.pair (.word (zerosWord j)) (.pair (.rat ((1 / 2 : ℚ) ^ j)) (.rat (S j)))
      set env0 : List Val := [vAcc, .word x]
      have hfst := rF L env0 0 vAcc
      simp only [evalPrim, vAcc] at hfst
      set env1 : List Val := [.word (zerosWord j), vAcc, .word x]
      have hp2 := rp2 .ratMul (rC L env1 (.rat (1 / 2))) (rp .fst (rS L env1 1 vAcc))
      have hp2eq : (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ j = (1 / 2 : ℚ) ^ (j + 1) := (pow_succ' _ _).symm
      simp only [evalPrim, valToRat, List.nil_append, hp2eq, vAcc] at hp2
      set env2 : List Val := .rat ((1 / 2 : ℚ) ^ (j + 1)) :: env1
      have hlt := rp2 .ltWord (rvp L env2 1 (.word (zerosWord j)))
        (rvp L env2 3 (.word x))
      simp only [evalPrim, valToWord, List.append_nil] at hlt
      have hterm : ∃ trT, RunsIn L env2
          (.ite (.prim .ltWord (.mkPair (.var 1) (.var 3)))
            (.letIn (.call (.mkPair (.var 1) (.var 1)) F.pMart)
              (.ite (.prim .eqVal (.mkPair (.var 0) (.constVal (.rat 0))))
                (.constVal (.rat 1))
                (.prim .ratDiv (.mkPair (.call (.mkPair (.var 2) (.var 4)) F.pMart) (.var 0)))))
            (.constVal (.rat 1)))
          (2 * F.cMart * (2 * n) ^ F.kMart + 8 * Bm + 6 * n + 80)
          (.rat dj) trT ∧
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
          have hTc : F.cMart * (j + j + 1) ^ F.kMart ≤ F.cMart * (2 * n) ^ F.kMart :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          have hTx : F.cMart * (j + x.length + 1) ^ F.kMart ≤ F.cMart * (2 * n) ^ F.kMart :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          have hszc : ratSize dc ≤ Bm := by
            have h := evalProg_valSize_le hevc; simp only [valSize, maxEnvSize, zerosWord, List.length_replicate] at h
            dsimp only [Bm]; clear hevc hevx hcnt; omega
          have hszx : ratSize dx ≤ Bm := by
            have h := evalProg_valSize_le hevx; simp only [valSize, maxEnvSize, zerosWord, List.length_replicate] at h
            dsimp only [Bm]; clear hevc hevx hcnt; omega
          have hcallC := runsIn_call (runsIn_mkPair (rvp L env2 1 (.word (zerosWord j)))
            (rvp L env2 1 (.word (zerosWord j)))) (runsIn_of_eval hevc)
          simp only [List.nil_append, List.append_nil, zerosWord, List.length_replicate] at hcallC
          set env3 : List Val := .rat dc :: env2
          have heq0 := rp2 .eqVal (rvp L env3 0 (.rat dc))
            (rC L env3 (.rat 0))
          simp only [evalPrim, List.append_nil] at heq0
          by_cases hdc0 : dc = 0
          · have hdel : dj = 1 := by
              simp [dj, delayUnitMartingale, hnotle, htake, dc, hdc0]
            have hite1 := runsIn_ite (e := .constVal (.rat 1)) hlt (by
              simp only [hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]
              exact runsIn_letIn hcallC (runsIn_ite
                (e := .prim .ratDiv (.mkPair (.call (.mkPair (.var 2) (.var 4)) F.pMart) (.var 0))) heq0 (by
                  simp only [hdc0, decide_true, valIsTrue_boolVal, ↓reduceIte]
                  exact rC L _ (.rat 1))))
            refine ⟨[] ++ (trc ++ ([] ++ [])), runsIn_mono (by rw [hdel]; exact hite1) ?_, fun q hq => ?_⟩
            · have hpc1 := (primCost_bool_le (.pair (.word (zerosWord j)) (.word x))).1
              have hpc2 := (primCost_bool_le (.pair (.rat dc) (.rat 0))).2.2.1
              have h2F : 2 * F.cMart * (2 * n) ^ F.kMart = 2 * (F.cMart * (2 * n) ^ F.kMart) := Nat.mul_assoc 2 _ _
              simp only [valSize, zerosWord, List.length_replicate] at hpc1 ⊢
              clear hite1 hcallC heq0 hevc hevx hcnt; omega
            · simp only [List.nil_append, List.append_nil] at hq
              rw [unionDep, mem_unionDepAux]
              exact ⟨j, hj, (F.validDep j).prefix_mono x (zerosWord j) (Nat.le_of_lt hcmp) q (htrc q hq)⟩
          · have hdel : dj = dx / dc := by
              simp [dj, delayUnitMartingale, hnotle, htake, dc, dx, hdc0]
            have hdiv := rp2 .ratDiv (runsIn_call (runsIn_mkPair
                (rvp L env3 2 (.word (zerosWord j))) (rvp L env3 4 (.word x))) (runsIn_of_eval hevx))
              (rvp L env3 0 (.rat dc))
            have hne : Val.rat dc ≠ Val.rat 0 := fun h => hdc0 (Val.rat.inj h)
            simp only [evalPrim, valToRat, List.nil_append, List.append_nil] at hdiv
            have hite1 := runsIn_ite (e := .constVal (.rat 1)) hlt (by
              simp only [hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]
              exact runsIn_letIn hcallC (runsIn_ite (t := .constVal (.rat 1)) heq0 (by
                simp only [decide_eq_false hne, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
                exact hdiv)))
            refine ⟨[] ++ (trc ++ ([] ++ trx)), runsIn_mono (by rw [hdel]; exact hite1) ?_, fun q hq => ?_⟩
            · have hpc1 := (primCost_bool_le (.pair (.word (zerosWord j)) (.word x))).1
              have hpc2 := (primCost_bool_le (.pair (.rat dc) (.rat 0))).2.2.1
              have hpc3 : primCost .ratDiv (.pair (.rat dx) (.rat dc)) = ratSize (dx / dc) := by
                simp [primCost, evalPrim, valToRat, valSize]
              rw [hpc3]; simp only [valSize, zerosWord, List.length_replicate, hdel] at hpc1 hszT ⊢
              have h2F : 2 * F.cMart * (2 * n) ^ F.kMart = 2 * (F.cMart * (2 * n) ^ F.kMart) := Nat.mul_assoc 2 _ _
              clear hite1 hdiv hcallC heq0 hevc hevx hcnt; omega
            · simp only [List.nil_append, List.mem_append] at hq
              rw [unionDep, mem_unionDepAux]
              rcases hq with hq | hq
              · exact ⟨j, hj, (F.validDep j).prefix_mono x (zerosWord j) (Nat.le_of_lt hcmp) q (htrc q hq)⟩
              · exact ⟨j, hj, htrx q hq⟩
        · have hle : w.length ≤ 2 ^ j - 1 := by
            simp only [w, charPrefix_length]; rw [wordToNat_zerosWord] at hcmp; omega
          have hdel : dj = 1 := by simp [dj, delayUnitMartingale, hle]
          have hite1 := runsIn_ite
            (t := .letIn (.call (.mkPair (.var 1) (.var 1)) F.pMart)
              (.ite (.prim .eqVal (.mkPair (.var 0) (.constVal (.rat 0))))
                (.constVal (.rat 1))
                (.prim .ratDiv (.mkPair (.call (.mkPair (.var 2) (.var 4)) F.pMart) (.var 0)))))
            hlt (by simp only [hcmp, decide_false, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
                    exact rC L env2 (.rat 1))
          refine ⟨[] ++ [], runsIn_mono (by rw [hdel]; exact hite1) ?_, fun q h => by simp at h⟩
          have hpc1 := (primCost_bool_le (.pair (.word (zerosWord j)) (.word x))).1
          have h2F : 2 * F.cMart * (2 * n) ^ F.kMart = 2 * (F.cMart * (2 * n) ^ F.kMart) := Nat.mul_assoc 2 _ _
          simp only [valSize, zerosWord, List.length_replicate] at hpc1 ⊢
          clear hite1 hlt hcnt; omega
      rcases hterm with ⟨trT, hrunT, htrT⟩
      set env3 : List Val := .rat (delayUnitMartingale j (F.d j) w) :: env2
      have hcf := rp .consFalse (rvp L env3 2 (.word (zerosWord j)))
      have hmul := rp2 .ratMul (rvp L env3 1 (.rat ((1 / 2 : ℚ) ^ (j + 1))))
        (rvp L env3 0 (.rat dj))
      have hadd := rp2 .ratAdd (rp .snd (rS L env3 3 vAcc)) hmul
      have hout := runsIn_mkPair hcf (runsIn_mkPair (rvp L env3 1 (.rat ((1 / 2 : ℚ) ^ (j + 1)))) hadd)
      have hzw : false :: zerosWord j = zerosWord (j + 1) := rfl
      have hSsucc : S j + (1 / 2 : ℚ) ^ (j + 1) * dj = S (j + 1) := by
        simp [S, Finset.sum_range_succ, dj]
      simp only [evalPrim, valToWord, valToRat, List.append_nil, hzw, hSsucc, vAcc] at hout
      have hstepRun := runsIn_letIn hfst (runsIn_letIn hp2 (runsIn_letIn hrunT hout))
      refine ⟨_, [] ++ ([] ++ (trT ++ [])), runsIn_mono hstepRun ?_, rfl, ?_⟩
      · have h2ns : 2 * n * (2 * Bm + n + 8) = 2 * (n * (2 * Bm + n + 8)) := Nat.mul_assoc 2 n _
        simp only [primCost, evalPrim, valToWord, valToRat, hp2eq, hSsucc, valSize, zerosWord,
          List.length_cons, List.length_replicate, Bstep]
        clear hstepRun hfst hp2 hrunT hout hadd hmul hcf hlt hcnt; omega
      · intro q hq; simp only [List.nil_append, List.append_nil] at hq; exact htrT q hq
    rcases runsIn_repeatW
      (fun j acc => acc = .pair (.word (zerosWord j)) (.pair (.rat ((1 / 2 : ℚ) ^ j)) (.rat (S j))))
      (fun q => q ∈ unionDep F.dep x) hcnt (by simp [zerosWord, S]) (by simpa [zerosWord] using hstep)
      with ⟨acc, tr', hrep, hacc, htr'⟩
    subst hacc; simp only [zerosWord, List.length_replicate, List.nil_append] at hrep
    set vF := Val.pair (.word (zerosWord n)) (.pair (.rat ((1 / 2 : ℚ) ^ n)) (.rat (S n)))
    set envF : List Val := [vF, .word x]
    have hfin := rp2 .ratAdd (rp .snd (rS L envF 0 vF)) (rp .fst (rS L envF 0 vF))
    simp only [evalPrim, valToRat, vF] at hfin
    have hprog := runsIn_letIn hrep hfin
    have hUeq : S n + (1 / 2 : ℚ) ^ n = unionRatMartingale F.d w := by
      simp [unionRatMartingale, S, w, charPrefix_length, natToWord_wordToNat, n]
    rw [hUeq] at hprog
    have hszSn : ratSize (S n) ≤ 2 * n * (2 * Bm + n + 8) + 4 :=
      ratSize_of_ratMaxLog_mul_le (le_refl n) (hml_S n (le_refl n))
    have hszPn : ratSize ((1 / 2 : ℚ) ^ n) ≤ 2 * n + 4 :=
      le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_half_pow n; omega)
    have hszFin : ratSize (unionRatMartingale F.d w) ≤ 2 * n * (2 * Bm + n + 8) + 2 * n + 14 := by
      rw [← hUeq]; have := ratSize_le_ratMaxLog (S n + (1 / 2 : ℚ) ^ n)
      have := ratMaxLog_add_le (S n) ((1 / 2 : ℚ) ^ n)
      have hml := hml_S n (le_refl n)
      change ratMaxLog (S n) ≤ n * (2 * Bm + n + 8) + 1 at hml
      have := ratMaxLog_half_pow n
      have h2n : 2 * (n * (2 * Bm + n + 8)) = 2 * n * (2 * Bm + n + 8) := (Nat.mul_assoc 2 n _).symm
      omega
    have hB := unionMart_fuel_bound F.cMart F.kMart n Bm Bstep (ratSize (S n))
      (ratSize (unionRatMartingale F.d w)) (by omega) rfl rfl hszSn hszFin
    have hprog' : RunsIn L [.word x] (unionMartProgU F.pMart) (Cm * n ^ Km)
        (.rat (unionRatMartingale F.d w)) (tr' ++ []) := by
      refine runsIn_mono hprog ?_
      unfold primCost at ⊢
      simp only [evalPrim, valToRat, hUeq, valSize] at hB ⊢
      dsimp only [Cm, Km, Bstep, Bm, n] at hB hszPn ⊢
      clear hprog hfin hrep hcnt hstep hszSn hszFin; omega
    rcases hprog'.eval with ⟨r, hr⟩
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

private theorem min_branch_le_of_fair {d : RatMartingale} (hd : IsMartingale d) (w : List Bool) :
    d (w ++ [decide (d (w ++ [true]) < d (w ++ [false]))]) ≤ d w := by
  have hfair := hd.2 w
  by_cases hlt : d (w ++ [true]) < d (w ++ [false])
  · simp only [hlt, decide_true]
    exact le_of_mul_le_mul_left
      (by rw [two_mul, hfair]; exact add_le_add hlt.le le_rfl) two_pos_q
  · simp only [hlt, decide_false]
    exact le_of_mul_le_mul_left
      (by rw [two_mul, hfair]; exact add_le_add le_rfl (le_of_not_gt hlt)) two_pos_q

/-- **Single-Step Capital Non-Increase (`diagLang_martingale_le_init`):**
Along `diagLang d`, any rational martingale `d` never exceeds its initial capital `d []`. -/
theorem diagLang_martingale_le_init {d : RatMartingale} (hd : IsMartingale d) :
    ∀ m, d (charPrefix (diagLang d) m) ≤ d []
  | 0 => le_refl _
  | m + 1 => by
      have ih := diagLang_martingale_le_init hd m
      rw [charPrefix_diagLang] at ih ⊢
      exact le_trans (min_branch_le_of_fair hd (diagBit d m)) ih

/-- **Diagonalization Non-Success (`diagLang_not_succeeds`):**
No rational martingale `d` succeeds on its own diagonal language `diagLang d`. -/
theorem diagLang_not_succeeds {d : RatMartingale} (hd : IsMartingale d) :
    ¬ Succeeds d (diagLang d) := by
  intro hS
  rcases hS (d [] + 1) with ⟨m, hm⟩
  exact not_add_one_le_q hm (diagLang_martingale_le_init hd m)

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

private theorem unaryPowProg_step_bound (c k m Bk : ℕ) (hm2 : 2 ≤ m)
    (hBk : Bk ≤ (c + 1) * (40 * (k + 1)) * m ^ (k + 1) + 20) :
    Bk + (5 * m + 16 + m * (3 * (c * m ^ (k + 1)) + 12 + 1) + 2) + 1 ≤
      (c + 1) * (40 * (k + 1 + 1)) * m ^ (k + 2) + 20 := by
  have hm1 : 4 ≤ m ^ (k + 2) :=
    le_trans (Nat.pow_le_pow_left hm2 2) (Nat.pow_le_pow_right (by omega) (by omega))
  have hmle : m ≤ m ^ (k + 2) := Nat.le_self_pow (by omega) m
  have hma : m * (c * m ^ (k + 1)) = c * m ^ (k + 2) := by rw [Nat.mul_left_comm, ← pow_succ']
  have hpow : m ^ (k + 1) ≤ m ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hBk' : Bk ≤ (c + 1) * (40 * (k + 1)) * m ^ (k + 2) + 20 :=
    le_trans hBk (Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow) 20)
  have hrhs : (c + 1) * (40 * (k + 1 + 1)) * m ^ (k + 2) =
      (c + 1) * (40 * (k + 1)) * m ^ (k + 2) + 40 * (c * m ^ (k + 2)) + 40 * m ^ (k + 2) := by
    rw [Nat.mul_succ 40 (k + 1), Nat.mul_add (c + 1), Nat.add_mul, Nat.add_mul c 1 40,
      Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.mul_comm c 40, Nat.add_mul (40 * c) 40,
      Nat.mul_assoc 40 c]; omega
  have hexp : m * (3 * (c * m ^ (k + 1)) + 12 + 1) = 3 * (m * (c * m ^ (k + 1))) + 13 * m := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm m 3, Nat.mul_comm m 12, Nat.mul_one]; omega
  omega

/-- Polynomial bit-cost correctness of `unaryPowProg c k` on `[.word x]`. -/
theorem runsIn_unaryPowProg (c : ℕ) : ∀ k (x : Word),
    ∃ B, B ≤ (c + 1) * (40 * (k + 1)) * (x.length + 2) ^ (k + 1) + 20 ∧
      RunsIn emptyOracle [.word x] (unaryPowProg c k) B (.word (zerosWord (c * (x.length + 2) ^ k))) []
  | 0, x => by
      refine ⟨c + 2, ?_, ?_⟩
      · simp only [Nat.zero_add, pow_one, mul_one]
        have h1 : c + 1 ≤ (c + 1) * 40 := Nat.le_mul_of_pos_right _ (by omega)
        have h2 : (c + 1) * 40 ≤ (c + 1) * 40 * (x.length + 2) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      · simp only [Nat.pow_zero, Nat.mul_one, unaryPowProg]
        exact runsIn_mono (rcE [.word x] (.word (zerosWord c)))
          (by simp only [valSize, zerosWord, List.length_replicate]; exact le_rfl)
  | k + 1, x => by
      rcases runsIn_unaryPowProg c k x with ⟨Bk, hBk, hrunK⟩
      set m := x.length + 2
      set a := c * m ^ k
      set env1 : List Val := [.word (zerosWord a), .word x]
      have hcnt : RunsIn emptyOracle env1
          (.mkPair (.prim .consFalse (.prim .consFalse (.prim .wordLenUnary (.var 1))))
            (.constVal (.word [])))
          (5 * m + 16) (.pair (.word (zerosWord m)) (.word [])) [] := by
        have h1 := rp .consFalse (rp .consFalse (rp .wordLenUnary (rvpE env1 1 (.word x))))
        have h2 := runsIn_mkPair h1 (rcE env1 (.word []))
        simp only [evalPrim, valToWord, List.append_nil] at h2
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
        have h1 := rp .concatWord
          (runsIn_mkPair (rvpE (.word (zerosWord (j * a)) :: env1) 0 (.word (zerosWord (j * a))))
            (rvpE (.word (zerosWord (j * a)) :: env1) 1 (.word (zerosWord a))))
        simp only [evalPrim, valToWord, List.append_nil] at h1
        have happ : zerosWord (j * a) ++ zerosWord a = zerosWord ((j + 1) * a) := by
          simp only [zerosWord, ← List.replicate_add, Nat.succ_mul]
        rw [happ] at h1
        refine ⟨_, [], runsIn_mono h1 ?_, rfl, fun _ h => by cases h⟩
        have hjle : (j + 1) * a ≤ m * a := Nat.mul_le_mul_right a (by omega)
        have hja : j * a + a = (j + 1) * a := (Nat.succ_mul j a).symm
        simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_append,
          List.length_replicate]
        omega
      rcases runsIn_repeatW (fun j acc => acc = .word (zerosWord (j * a))) (fun _ => False) hcnt
        (by simp [zerosWord]) (fun j acc hj hinv => hstep j acc (by simpa [zerosWord] using hj) hinv)
        with ⟨acc, tr', hrep, hacc, htrF⟩
      have htr : tr' = [] := list_eq_nil_of_forall_false htrF
      subst htr; subst hacc
      have hlenM : (zerosWord m).length = m := List.length_replicate
      rw [hlenM, List.nil_append] at hrep
      have hmul : m * a = c * m ^ (k + 1) := by dsimp only [a]; rw [Nat.mul_left_comm, ← pow_succ']
      rw [hmul] at hrep
      refine ⟨Bk + (5 * m + 16 + m * (3 * (c * m ^ (k + 1)) + 12 + 1) + 2) + 1,
        unaryPowProg_step_bound c k m Bk (by omega) hBk, ?_⟩
      rw [unaryPowProg]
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
      simp only [encodeTable, valSize, List.length_cons, Nat.succ_mul]; omega

private theorem valSize_encodeTable_mul_le {tbl : List (Word × Bool)} {xLen lenB : ℕ}
    (hw : ∀ p ∈ tbl, p.1.length ≤ xLen + 1) (hlen : tbl.length ≤ lenB) :
    valSize (encodeTable tbl) ≤ lenB * (xLen + 6) + 1 :=
  le_trans (valSize_encodeTable_le tbl (xLen + 1) hw)
    (Nat.add_le_add_right (Nat.mul_le_mul_right (xLen + 6) hlen) 1)

private def diagDecideSub (codeM : Word) : WordProg :=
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

private def diagStepClean (codeM : Word) : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .snd (.var 1))
      (.letIn (.prim .fst (.var 1))
        (.ite (.prim .ltWord (.mkPair (.var 0) (.var 6)))
          (.mkPair (.prim .snd (.var 2))
            (.mkPair (.mkPair (.var 0)
              (.call (.mkPair (.var 0) (.mkPair (.var 1) (.var 5))) (diagDecideSub codeM))) (.var 1)))
          (.mkPair (.prim .snd (.var 2)) (.var 1)))))

private def diagMainProg (pD : WordProg) (c k : ℕ) (codeM : Word) : WordProg :=
  .letIn (unaryPowProg c k)
    (.letIn (.call (.prim .nextW (.var 1)) pD)
      (.letIn (.prim .snd (.repeatW (.mkPair (.prim .listLenUnary (.var 0))
          (.mkPair (.var 0) (.constVal .nil))) (diagStepClean codeM)))
        (.call (.mkPair (.var 3) (.mkPair (.var 0) (.var 2))) (diagDecideSub codeM))))

private theorem runsIn_diagDecideSub (M : PTimeMartingale) (x y : Word) (tbl : List (Word × Bool))
    (depLen : ℕ)
    (hyx : wordToNat y ≤ wordToNat x)
    (htbl : ∀ z ∈ M.dep (nextWord y), z ≠ y → lookupTable tbl z = diagLang M.d z)
    (htblW : ∀ p ∈ tbl, p.1.length ≤ x.length + 1)
    (htblL : tbl.length ≤ depLen) :
    RunsIn emptyOracle [.pair (.word y) (.pair (encodeTable tbl) (.word (zerosWord (M.c * (x.length + 2) ^ M.k))))]
      (diagDecideSub (natToWord (encodeWordProg M.prog)))
      (4 * (M.c * (x.length + 2) ^ M.k + 1) * (depLen * (x.length + 6) + x.length + 20) +
        24 * (M.c * (x.length + 2) ^ M.k + depLen * (x.length + 6) + (natToWord (encodeWordProg M.prog)).length +
          (x.length + 1)) + 120)
      (boolVal (diagLang M.d y)) [] := by
  set n := x.length + 1
  set codeM := natToWord (encodeWordProg M.prog)
  set budLen := M.c * (x.length + 2) ^ M.k
  have hyLen : y.length ≤ x.length := length_le_of_wordToNat_le hyx
  have hnyLen : (nextWord y).length ≤ x.length + 1 := le_trans (nextWord_length_le y) (by omega)
  have hbudY : M.c * ((nextWord y).length + 1) ^ M.k ≤ budLen :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hszTbl : valSize (encodeTable tbl) ≤ depLen * (x.length + 6) + 1 :=
    valSize_encodeTable_mul_le htblW htblL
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
    have hcp : charPrefix L' (wordToNat (nextWord y)) = charPrefix (diagLang M.d) (wordToNat y) ++ [b] := by
      simpa [nextWord, wordToNat_natToWord] using charPrefix_update_next (diagLang M.d) y b
    rw [hcp] at hmono
    have hcode : decodeWordProg (wordToNat codeM) = M.prog := by
      simp [codeM, wordToNat_natToWord, decodeWordProg_encodeWordProg]
    rw [hcode, show decodeTable (.pair (.pair (.word y) (boolVal b)) (encodeTable tbl)) = (y, b) :: tbl by
      simp [decodeTable]]
    refine ⟨tr, r + (budLen - M.c * ((nextWord y).length + 1) ^ M.k), evalProg_oracle_congr hmono (fun q hq => ?_)⟩
    rw [lookupTable_cons]
    by_cases hyq : y = q
    · subst hyq; simp [L']
    · simp only [hyq, ↓reduceIte, L', Function.update_of_ne (Ne.symm hyq)]
      exact (htbl q (htr q hq) (Ne.symm hyq)).symm
  set qF := M.d (charPrefix (diagLang M.d) (wordToNat y) ++ [false])
  set qT := M.d (charPrefix (diagLang M.d) (wordToNat y) ++ [true])
  have hszB : ∀ b, ratSize (M.d (charPrefix (diagLang M.d) (wordToNat y) ++ [b])) ≤ n + 1 + budLen := fun b => by
    rcases hsimB b with ⟨_, _, hB⟩; have h := evalProg_valSize_le hB; simp only [valSize, maxEnvSize] at h
    change ratSize _ ≤ max ((nextWord y).length + 1) 1 + (budLen - _) at h; omega
  have hszF : ratSize qF ≤ n + 1 + budLen := hszB false
  have hszT : ratSize qT ≤ n + 1 + budLen := hszB true
  set vIn := Val.pair (.word y) (.pair (encodeTable tbl) (.word (zerosWord budLen)))
  have h0 := rFE [vIn] 0 vIn
  simp only [vIn, evalPrim] at h0
  set e1 : List Val := [.word y, vIn]
  have h1 := rp .fst (rSE e1 1 vIn)
  simp only [vIn, evalPrim] at h1
  set e2 : List Val := encodeTable tbl :: e1
  have h2 := rp .snd (rSE e2 2 vIn)
  simp only [vIn, evalPrim] at h2
  set e3 : List Val := .word (zerosWord budLen) :: e2
  have h3 := rp .nextW (rvpE e3 2 (.word y))
  simp only [evalPrim, valToWord] at h3
  set e4 : List Val := .word (nextWord y) :: e3
  have h4arg := runsIn_mkPair (rcE e4 (.word codeM))
    (runsIn_mkPair (rvpE e4 0 (.word (nextWord y)))
      (runsIn_mkPair (runsIn_mkPair (runsIn_mkPair (rvpE e4 3 (.word y)) (rcE e4 .nil))
        (rvpE e4 2 (encodeTable tbl))) (rvpE e4 1 (.word (zerosWord budLen)))))
  simp only [List.append_nil] at h4arg
  have h4sim := rp .snd (runsIn_simProg h4arg)
  have h4len : (zerosWord budLen).length = budLen := List.length_replicate
  rcases hsimB false with ⟨trF, rF, hF⟩
  simp only [boolVal, Bool.false_eq_true, ↓reduceIte] at hF
  rw [h4len, hF] at h4sim; simp only [evalPrim] at h4sim
  set e5 : List Val := .rat qF :: e4
  have h5arg := runsIn_mkPair (rcE e5 (.word codeM))
    (runsIn_mkPair (rvpE e5 1 (.word (nextWord y)))
      (runsIn_mkPair (runsIn_mkPair (runsIn_mkPair (rvpE e5 4 (.word y)) (rcE e5 (.word [true])))
        (rvpE e5 3 (encodeTable tbl))) (rvpE e5 2 (.word (zerosWord budLen)))))
  simp only [List.append_nil] at h5arg
  have h5sim := rp .snd (runsIn_simProg h5arg)
  rcases hsimB true with ⟨trT, rT, hT⟩
  simp only [boolVal, ↓reduceIte] at hT
  rw [h4len, hT] at h5sim; simp only [evalPrim] at h5sim
  set e6 : List Val := .rat qT :: e5
  have hleTest := rp2 .ratLe (rvpE e6 1 (.rat qF))
    (rvpE e6 0 (.rat qT))
  simp only [evalPrim, valToRat, List.append_nil] at hleTest
  have hite : RunsIn emptyOracle e6
      (.ite (.prim .ratLe (.mkPair (.var 1) (.var 0))) (.constVal .nil) (.constVal (.word [true])))
      (1 + 1 + valSize (.pair (.rat qF) (.rat qT)) + 1 +
        primCost .ratLe (.pair (.rat qF) (.rat qT)) + 1 + 4 + 1)
      (boolVal (diagLang M.d y)) [] := by
    have hdb : diagLang M.d y = decide (qT < qF) := by simp [diagLang, qF, qT, charPrefix_diagLang]
    rw [hdb]
    refine runsIn_mono (runsIn_ite (t := .constVal .nil) (e := .constVal (.word [true])) (B₂ := 4) hleTest ?_)
      (by simp only [Nat.add_assoc]; omega)
    show RunsIn emptyOracle e6
      (if valIsTrue (boolVal (decide (qF ≤ qT))) then .constVal .nil else .constVal (.word [true]))
      4 (boolVal (decide (qT < qF))) []
    by_cases hle : qF ≤ qT
    · simp only [hle, decide_true, not_lt.mpr hle, decide_false, ↓reduceIte, boolVal]
      exact runsIn_mono (rcE e6 .nil) (by simp [valSize])
    · simp only [hle, decide_false, Bool.false_eq_true, lt_of_not_ge hle, decide_true, ↓reduceIte, boolVal]
      exact runsIn_mono (rcE e6 (.word [true])) (by simp [valSize])
  have hfull := runsIn_letIn h0 (runsIn_letIn h1 (runsIn_letIn h2
    (runsIn_letIn h3 (runsIn_letIn h4sim (runsIn_letIn h5sim hite)))))
  simp only [List.append_nil] at hfull
  refine runsIn_mono hfull ?_
  have hpcR := (primCost_bool_le (.pair (.rat qF) (.rat qT))).2.2.2
  dsimp only [qF, qT] at hszF hszT hpcR ⊢
  simp only [pc_fst, pc_snd, pc_nextW, evalPrim, valToWord, valSize, zerosWord,
    List.length_replicate, List.length_singleton]
  have hmul : budLen * (y.length + 1 + (1 + 1) + 1 + valSize (encodeTable tbl) + 1 + 1) ≤
      budLen * (depLen * (x.length + 6) + x.length + 20) := Nat.mul_le_mul_left budLen (by omega)
  have hmul0 : budLen * (y.length + 1 + 1 + 1 + valSize (encodeTable tbl) + 1 + 1) ≤
      budLen * (depLen * (x.length + 6) + x.length + 20) := Nat.mul_le_mul_left budLen (by omega)
  have hbm : budLen * (depLen * (x.length + 6) + x.length + 20) ≤
      (budLen + 1) * (depLen * (x.length + 6) + x.length + 20) := Nat.mul_le_mul_right _ (by omega)
  have h4bm : 4 * (budLen + 1) * (depLen * (x.length + 6) + x.length + 20) =
      4 * ((budLen + 1) * (depLen * (x.length + 6) + x.length + 20)) := Nat.mul_assoc 4 _ _
  have hc1_ge : 20 ≤ (budLen + 1) * (depLen * (x.length + 6) + x.length + 20) :=
    le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  clear hfull h0 h1 h2 h3 h4sim h5sim h4arg h5arg hleTest hite hsimB hF hT hbudY htbl htblW
  omega

private theorem diagProg_fuel_bound (cD kD cCard kCard cM kM codeLen xLen depLen budLen Bpow szDep szTblE nxLen : ℕ)
    (hdepLen : depLen ≤ cCard * (xLen + 2) ^ kCard)
    (hbudLen : budLen = cM * (xLen + 2) ^ kM)
    (hpow : Bpow ≤ (cM + 1) * (40 * (kM + 1)) * (xLen + 2) ^ (kM + 1) + 20)
    (hszDep : szDep ≤ depLen * (xLen + 3) + 1)
    (hszTblE : szTblE ≤ depLen * (xLen + 6) + 1)
    (hnxLen : nxLen ≤ xLen + 1) :
    let n := xLen + 1
    let K := max (max kD (kM + kCard + 3)) (2 * kCard + kM + 4)
    let A := (cM + 1) * (cCard + 1) ^ 2 * 2 ^ (kM + 2 * kCard + 4)
    let C := 200 * (cD * 2 ^ kD + (cM + 1) * (40 * (kM + 1)) * 2 ^ (kM + 1) +
      50 * A + (cCard + 1) * 2 ^ kCard * codeLen + 20) + 800
    let Bdec := 4 * (budLen + 1) * (depLen * (xLen + 6) + xLen + 20) +
      24 * (budLen + depLen * (xLen + 6) + codeLen + n) + 120
    let Bstep := Bdec + 8 * (depLen * (xLen + 6) + budLen + n) + 60
    Bpow + (1 + (1 + (xLen + 1 + 1) + 1) + cD * (nxLen + 1) ^ kD + 1) +
      (1 + (1 + szDep + (depLen + 1) + 1) + (1 + 2 + (szDep + 1 + 1) + 1) +
        (depLen + 1 + (szDep + 1 + 1) + 1) + 1 + depLen * (Bstep + 1) + 2 + szTblE + 1) +
      (1 + (1 + 1 + (1 + szTblE + (budLen + 1) + 1) + (xLen + 1 + (szTblE + (budLen + 1) + 1) + 1) + 1) +
        Bdec + 1) + 1 ≤ C * n ^ K := by
  intro n K A C Bdec Bstep
  set D0 := cD * 2 ^ kD
  set Mpow := (cM + 1) * (40 * (kM + 1)) * 2 ^ (kM + 1)
  set Ccode := (cCard + 1) * 2 ^ kCard * codeLen
  set D2 := (cCard + 1) * 2 ^ kCard * (n ^ kCard * n)
  set A0 := (cM + 1) * (cCard + 1) ^ 2 * 2 ^ (kM + 2 * kCard)
  have hnpos : 0 < n := by dsimp only [n]; omega
  have h2n : xLen + 2 ≤ 2 * n := by dsimp only [n]; omega
  have hn1 : 1 ≤ n ^ K := Nat.one_le_pow _ _ hnpos
  have hbud_le : budLen ≤ cM * 2 ^ kM * n ^ kM := by
    have h1 := Nat.mul_le_mul_left cM (Nat.pow_le_pow_left h2n kM)
    rw [← hbudLen, Nat.mul_pow, ← Nat.mul_assoc] at h1; exact h1
  have hdep_le : depLen ≤ cCard * 2 ^ kCard * n ^ kCard := by
    have h1 := le_trans hdepLen (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2n _))
    rwa [Nat.mul_pow, ← Nat.mul_assoc] at h1
  have hcD_le : cD * (nxLen + 1) ^ kD ≤ D0 * n ^ K := by
    have h1 := Nat.mul_le_mul_left cD (Nat.pow_le_pow_left (by omega : nxLen + 1 ≤ 2 * n) kD)
    rw [Nat.mul_pow, ← Nat.mul_assoc] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hnpos (by dsimp only [K]; omega)))
  have hpow_le : Bpow ≤ Mpow * n ^ K + 20 := by
    have h1 := Nat.pow_le_pow_left h2n (kM + 1); rw [Nat.mul_pow] at h1
    have h2 := le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hnpos (by dsimp only [K]; omega : kM + 1 ≤ K)))
    have h3 := Nat.mul_le_mul_left ((cM + 1) * (40 * (kM + 1))) h2
    rw [← Nat.mul_assoc ((cM + 1) * (40 * (kM + 1)))] at h3; exact le_trans hpow (Nat.add_le_add_right h3 20)
  have hpowK : n ^ kM * n ^ kCard * n ^ kCard * n ≤ n ^ K := by
    rw [← pow_add, ← pow_add, ← pow_succ]; exact Nat.pow_le_pow_right hnpos (by dsimp only [K]; omega)
  have hdep1 : depLen + 1 ≤ (cCard + 1) * 2 ^ kCard * n ^ kCard := by
    have h1p : 1 ≤ 2 ^ kCard * n ^ kCard := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ hnpos)
    rw [Nat.add_mul cCard 1, Nat.one_mul, Nat.add_mul (cCard * 2 ^ kCard)]; exact Nat.add_le_add hdep_le h1p
  have hmain : (depLen + 1) * ((budLen + 1) * (depLen * (xLen + 6) + xLen + 20)) ≤ 32 * A * n ^ K := by
    have h2 : budLen + 1 ≤ (cM + 1) * 2 ^ kM * n ^ kM := by
      have h1p : 1 ≤ 2 ^ kM * n ^ kM := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ hnpos)
      rw [Nat.add_mul cM 1, Nat.one_mul, Nat.add_mul (cM * 2 ^ kM)]; exact Nat.add_le_add hbud_le h1p
    have h3 : depLen * (xLen + 6) + xLen + 20 ≤ 26 * D2 := by
      have hnB : n ≤ 2 ^ kCard * (n ^ kCard * n) := by
        have h := Nat.le_mul_of_pos_left n
          (Nat.mul_pos (Nat.one_le_pow kCard 2 (by omega)) (Nat.one_le_pow kCard n hnpos))
        rwa [Nat.mul_assoc] at h
      have hdm : depLen * (xLen + 6) ≤ 6 * D2 := by
        have h1 := Nat.mul_le_mul hdep_le (by omega : xLen + 6 ≤ 6 * n)
        have h2 := Nat.mul_le_mul_right (6 * 2 ^ kCard * (n ^ kCard * n)) (by omega : cCard ≤ cCard + 1)
        rw [show cCard * (6 * 2 ^ kCard * (n ^ kCard * n)) = (cCard * 2 ^ kCard * n ^ kCard) * (6 * n) from by ac_rfl,
          show (cCard + 1) * (6 * 2 ^ kCard * (n ^ kCard * n)) = 6 * D2 from by dsimp only [D2]; ac_rfl] at h2
        exact le_trans h1 h2
      have h20n : 20 * n ≤ 20 * D2 := by
        have h1 := Nat.mul_le_mul_left 20 hnB
        have h2 := Nat.mul_le_mul_right (20 * 2 ^ kCard * (n ^ kCard * n)) (by omega : 1 ≤ cCard + 1)
        rw [Nat.one_mul, show (cCard + 1) * (20 * 2 ^ kCard * (n ^ kCard * n)) = 20 * D2 from by
          dsimp only [D2]; ac_rfl] at h2
        exact le_trans (by rw [show 20 * (2 ^ kCard * (n ^ kCard * n)) =
          20 * 2 ^ kCard * (n ^ kCard * n) from by ac_rfl] at h1; exact h1) h2
      rw [show (26 : ℕ) = 6 + 20 from rfl, Nat.add_mul]; omega
    have hprod := Nat.mul_le_mul hdep1 (Nat.mul_le_mul h2 h3)
    have hrw : ((cCard + 1) * 2 ^ kCard * n ^ kCard) * (((cM + 1) * 2 ^ kM * n ^ kM) * (26 * D2)) =
        26 * A0 * (n ^ kM * n ^ kCard * n ^ kCard * n) := by
      dsimp only [D2, A0]; rw [show kM + 2 * kCard = kM + kCard + kCard by omega, pow_add, pow_add,
        Nat.pow_two (cCard + 1)]; ac_rfl
    rw [hrw] at hprod
    have hAle : 26 * A0 ≤ 32 * A := by
      dsimp only [A, A0]
      rw [show 2 ^ (kM + 2 * kCard + 4) = 16 * 2 ^ (kM + 2 * kCard) from by rw [pow_add]; exact Nat.mul_comm _ 16]
      have h1 := Nat.mul_le_mul_right A0 (by omega : 26 ≤ 512)
      rw [show 512 * A0 = 32 * ((cM + 1) * (cCard + 1) ^ 2 * (16 * 2 ^ (kM + 2 * kCard))) from by
        dsimp only [A0]; rw [show (512 : ℕ) = 32 * 16 from rfl]; ac_rfl] at h1
      exact h1
    exact le_trans hprod (Nat.mul_le_mul hAle hpowK)
  have hcode_le : (depLen + 1) * codeLen ≤ Ccode * n ^ K := by
    have hnk : n ^ kCard ≤ n ^ K := Nat.pow_le_pow_right hnpos (by dsimp only [K]; omega)
    have h1 := Nat.mul_le_mul_right codeLen hdep1
    rw [Nat.mul_right_comm _ (n ^ kCard) codeLen] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ hnk)
  set P := (budLen + 1) * (depLen * (xLen + 6) + xLen + 20)
  have h1P : 1 ≤ P := Nat.mul_pos (by omega) (by omega)
  have hbudP : budLen ≤ P := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hdepSzP : depLen * (xLen + 6) + n ≤ P :=
    le_trans (by dsimp only [n]; omega) (Nat.le_mul_of_pos_left _ (by omega))
  have hP_le : P ≤ 32 * A * n ^ K := le_trans (Nat.le_mul_of_pos_left P (by omega)) hmain
  have hstep_le : depLen * (Bstep + 1) + Bdec ≤ 250 * (32 * A * n ^ K) + 30 * (Ccode * n ^ K) := by
    have h4P : 4 * (budLen + 1) * (depLen * (xLen + 6) + xLen + 20) = 4 * P := Nat.mul_assoc 4 _ _
    have hBdec_le : Bdec ≤ 52 * P + 24 * codeLen + 120 := by dsimp only [Bdec]; rw [h4P]; omega
    have hBstep_le : Bstep + 1 ≤ 68 * P + 24 * codeLen + 181 := by dsimp only [Bstep]; omega
    have hmulS := Nat.mul_le_mul_left (depLen + 1) (by omega : 68 * P + 24 * codeLen + 181 ≤ 249 * P + 24 * codeLen)
    have h1 : depLen * (Bstep + 1) + Bdec ≤ (depLen + 1) * (Bstep + 1) := by
      rw [Nat.succ_mul]; exact Nat.add_le_add_left (by dsimp only [Bstep]; omega) _
    have h2 := le_trans h1 (le_trans (Nat.mul_le_mul_left _ hBstep_le) hmulS)
    have hexp : (depLen + 1) * (249 * P + 24 * codeLen) =
        249 * ((depLen + 1) * P) + 24 * ((depLen + 1) * codeLen) := by
      rw [Nat.mul_add, Nat.mul_left_comm _ 249, Nat.mul_left_comm _ 24]
    omega
  have hCeq : C * n ^ K = 200 * (D0 * n ^ K) + 200 * (Mpow * n ^ K) + 10000 * (A * n ^ K) +
      200 * (Ccode * n ^ K) + 4800 * n ^ K := by
    dsimp only [C]; repeat rw [Nat.mul_add 200]; repeat rw [Nat.add_mul _ _ (n ^ K)]
    rw [show 200 * D0 * n ^ K = 200 * (D0 * n ^ K) from by ac_rfl,
      show 200 * Mpow * n ^ K = 200 * (Mpow * n ^ K) from by ac_rfl,
      show 200 * (50 * A) * n ^ K = 10000 * (A * n ^ K) from by rw [show (10000 : ℕ) = 200 * 50 from rfl]; ac_rfl,
      show 200 * Ccode * n ^ K = 200 * (Ccode * n ^ K) from by ac_rfl,
      show 200 * 20 * n ^ K = 4000 * n ^ K from rfl]
    omega
  have hAeq : 250 * (32 * A * n ^ K) = 8000 * (A * n ^ K) := by
    rw [show (8000 : ℕ) = 250 * 32 from rfl]; ac_rfl
  have hdepP : depLen ≤ P := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < xLen + 6)) (by omega)
  have hszDepP : szDep ≤ P + 1 := by
    have h1 : depLen * (xLen + 3) ≤ depLen * (xLen + 6) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hszTblEP : szTblE ≤ P + 1 := by omega
  clear hdepLen hbudLen hpow hszDep hszTblE hnxLen h2n hbud_le hdep_le hpowK hdep1 hmain
  omega

/-- **Polynomial-Time Diagonalization (`diagLang_inP`):**
For every Allender–Strauss `PTimeMartingale M`, its diagonal language `diagLang M.d` belongs
to `InP` via bottom-up dynamic programming along `M.dep (nextWord x)`. -/
theorem diagLang_inP (M : PTimeMartingale) : InP (diagLang M.d) := by
  rcases M.validDep.poly_comp with ⟨pD, cD, kD, hofD, hpD⟩
  rcases M.validDep.poly_card with ⟨cCard, kCard, hCard⟩
  let codeM : Word := natToWord (encodeWordProg M.prog)
  have hof : (diagMainProg pD M.c M.k codeM).isOracleFree = true := by
    simp [diagMainProg, diagStepClean, diagDecideSub, WordProg.isOracleFree, unaryPowProg_isOracleFree, hofD]
  set K := max (max kD (M.k + kCard + 3)) (2 * kCard + M.k + 4)
  set A := (M.c + 1) * (cCard + 1) ^ 2 * 2 ^ (M.k + 2 * kCard + 4)
  set C := 200 * (cD * 2 ^ kD + (M.c + 1) * (40 * (M.k + 1)) * 2 ^ (M.k + 1) +
    50 * A + (cCard + 1) * 2 ^ kCard * codeM.length + 20) + 800
  refine ⟨diagMainProg pD M.c M.k codeM, C, K, hof, fun x => ?_⟩
  set n := x.length + 1
  set nx := nextWord x
  have hnxLen : nx.length ≤ x.length + 1 := nextWord_length_le x
  set depX := M.dep nx
  have hdepLen : depX.length ≤ cCard * (x.length + 2) ^ kCard :=
    le_trans (hCard nx) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hdepWLen : ∀ w ∈ depX, w.length ≤ x.length + 1 := fun w hw =>
    le_trans (length_le_of_wordToNat_le (Nat.le_of_lt (M.validDep.strict_earlier nx w hw))) hnxLen
  set budLen := M.c * (x.length + 2) ^ M.k
  rcases runsIn_unaryPowProg M.c M.k x with ⟨Bpow, hBpow, hrunPow⟩
  rcases hpD nx with ⟨rD, hrD⟩
  set Bdec := 4 * (budLen + 1) * (depX.length * (x.length + 6) + x.length + 20) +
    24 * (budLen + depX.length * (x.length + 6) + codeM.length + n) + 120
  set Bstep := Bdec + 8 * (depX.length * (x.length + 6) + budLen + n) + 60
  set envB : List Val := [.word (zerosWord budLen), .word x]
  set envD : List Val := [encodeWordList depX, .word (zerosWord budLen), .word x]
  let loopInv (j : ℕ) (acc : Val) : Prop :=
    ∃ tbl : List (Word × Bool),
      acc = .pair (encodeWordList (depX.drop j)) (encodeTable tbl) ∧
      tbl.length ≤ j ∧ (∀ p ∈ tbl, p.1.length ≤ x.length + 1) ∧
      (∀ z ∈ depX.take j, wordToNat z < wordToNat x → lookupTable tbl z = diagLang M.d z)
  have hstepDP : ∀ j acc, j < depX.length → loopInv j acc →
      ∃ acc' tr', RunsIn emptyOracle (acc :: envD) (diagStepClean codeM) Bstep acc' tr' ∧
        loopInv (j + 1) acc' ∧ ∀ q ∈ tr', False := by
    intro j acc hj ⟨tbl, hacc, htblL, htblW, htblAgree⟩
    subst hacc
    have hdrop : depX.drop j = depX[j] :: depX.drop (j + 1) := List.drop_eq_getElem_cons hj
    set y := depX[j]
    have hyLen : y.length ≤ x.length + 1 := hdepWLen y (List.getElem_mem hj)
    have hszDrop : valSize (encodeWordList (depX.drop j)) ≤ depX.length * (x.length + 6) + 1 :=
      valSize_encodeWordList_mul_le (fun w hw => hdepWLen w (List.mem_of_mem_drop hw))
        (by simp only [List.length_drop]; exact Nat.sub_le _ _) (by omega)
    have hszDrop1 : valSize (encodeWordList (depX.drop (j + 1))) ≤ depX.length * (x.length + 6) + 1 :=
      valSize_encodeWordList_mul_le (fun w hw => hdepWLen w (List.mem_of_mem_drop hw))
        (by simp only [List.length_drop]; exact Nat.sub_le _ _) (by omega)
    have hszTbl : valSize (encodeTable tbl) ≤ depX.length * (x.length + 6) + 1 :=
      valSize_encodeTable_mul_le htblW (by omega)
    set v0 := Val.pair (encodeWordList (depX.drop j)) (encodeTable tbl)
    set s0 : List Val := v0 :: envD
    have h0 : RunsIn emptyOracle s0 (.prim .fst (.var 0)) (1 + primCost .fst v0 + 1)
        (encodeWordList (depX.drop j)) [] := rp .fst (rv emptyOracle s0 0)
    set s1 : List Val := encodeWordList (depX.drop j) :: s0
    have h1 : RunsIn emptyOracle s1 (.prim .snd (.var 1)) (1 + primCost .snd v0 + 1)
        (encodeTable tbl) [] := rp .snd (rv emptyOracle s1 1)
    set s2 : List Val := encodeTable tbl :: s1
    have h2 : RunsIn emptyOracle s2 (.prim .fst (.var 1))
        (1 + primCost .fst (encodeWordList (depX.drop j)) + 1) (.word y) [] := by
      have h2' := rFE s2 1 (encodeWordList (depX.drop j))
      have hev : evalPrim .fst (encodeWordList (depX.drop j)) = .word y := by rw [hdrop]; rfl
      rwa [hev] at h2'
    set s3 : List Val := .word y :: s2
    have hlt := rp2 .ltWord (rvpE s3 0 (.word y))
      (rvpE s3 6 (.word x))
    simp only [List.append_nil] at hlt
    have hsndRem : RunsIn emptyOracle s3 (.prim .snd (.var 2))
        (1 + primCost .snd (encodeWordList (depX.drop j)) + 1)
        (encodeWordList (depX.drop (j + 1))) [] := by
      have h' := rSE s3 2 (encodeWordList (depX.drop j))
      have hev : evalPrim .snd (encodeWordList (depX.drop j)) = encodeWordList (depX.drop (j + 1)) := by
        rw [hdrop]; rfl
      rwa [hev] at h'
    have hpc0 : primCost .fst v0 = valSize (encodeWordList (depX.drop j)) := rfl
    have hpc1 : primCost .snd v0 = valSize (encodeTable tbl) := rfl
    have hpcF : primCost .fst (encodeWordList (depX.drop j)) = valSize (.word y) := by rw [hdrop]; rfl
    have hpcS : primCost .snd (encodeWordList (depX.drop j)) = valSize (encodeWordList (depX.drop (j + 1))) := by
      rw [hdrop]; rfl
    have hv1 : RunsIn emptyOracle s3 (.var 1) 1 (encodeTable tbl) [] :=
      rv emptyOracle s3 1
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
            · exact lt_asymm hzy_lt (List.pairwise_iff_getElem.mp (M.validDep.sorted nx) j i hj hi hgt)
          exact List.mem_of_getElem (i := i) (h := by simp; omega) (by simp)
        exact htblAgree z hzTake (lt_trans hzy_lt hyx)
      have hdec := runsIn_diagDecideSub M x y tbl depX.length (Nat.le_of_lt hyx) htblY htblW (by omega)
      have hcallArg := runsIn_mkPair (rvpE s3 0 (.word y))
        (runsIn_mkPair (rvpE s3 1 (encodeTable tbl)) (rvpE s3 5 (.word (zerosWord budLen))))
      simp only [List.append_nil] at hcallArg
      have hthen := runsIn_mkPair hsndRem (runsIn_mkPair
        (runsIn_mkPair (rvpE s3 0 (.word y)) (runsIn_call hcallArg hdec)) hv1)
      have hfull := runsIn_letIn h0 (runsIn_letIn h1 (runsIn_letIn h2
        (runsIn_ite (e := .mkPair (.prim .snd (.var 2)) (.var 1)) hlt
          (by simp only [evalPrim, valToWord, hyx, decide_true, valIsTrue_boolVal, ↓reduceIte]; exact hthen))))
      simp only [List.append_nil] at hfull
      refine ⟨_, [], runsIn_mono hfull ?_, ⟨(y, diagLang M.d y) :: tbl, rfl, by simp; omega, ?_, ?_⟩,
        fun _ h => by cases h⟩
      · have hbv := valSize_boolVal_le (diagLang M.d y)
        have hpcL := (primCost_bool_le (.pair (.word y) (.word x))).1
        rw [hpc0, hpc1, hpcF, hpcS]
        simp only [valSize, zerosWord, List.length_replicate]
        dsimp only [Bstep, Bdec, budLen, codeM, n] at *
        clear hfull hthen hcallArg hdec hv1 hlt hsndRem h0 h1 h2 htblY htblAgree htblW; omega
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'; exact hyLen; exact htblW p hp'
      · intro z hz hzx
        rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton] at hz
        rw [lookupTable_cons]
        rcases hz with hz | rfl
        · by_cases hyz : y = z
          · subst hyz; simp
          · simp only [hyz, ↓reduceIte]; exact htblAgree z hz hzx
        · simp [y]
    · have hfull := runsIn_letIn h0 (runsIn_letIn h1 (runsIn_letIn h2
        (runsIn_ite
          (t := .mkPair (.prim .snd (.var 2))
            (.mkPair (.mkPair (.var 0)
              (.call (.mkPair (.var 0) (.mkPair (.var 1) (.var 5))) (diagDecideSub codeM))) (.var 1)))
          hlt (by simp only [evalPrim, valToWord, hyx, decide_false, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
                  exact runsIn_mkPair hsndRem hv1))))
      simp only [List.append_nil] at hfull
      refine ⟨_, [], runsIn_mono hfull ?_, ⟨tbl, rfl, by omega, htblW, ?_⟩, fun _ h => by cases h⟩
      · have hpcL := (primCost_bool_le (.pair (.word y) (.word x))).1
        rw [hpc0, hpc1, hpcF, hpcS]; simp only [valSize]
        dsimp only [Bstep, Bdec, budLen, codeM, n] at *
        clear hfull hv1 hlt hsndRem h0 h1 h2 htblAgree htblW; omega
      · intro z hz hzx
        rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl; exact htblAgree z hz hzx; exact absurd hzx hyx
  have hdepCall := runsIn_call (rp .nextW (rvpE envB 1 (.word x))) (runsIn_of_eval hrD)
  simp only [List.nil_append] at hdepCall
  have hpairLen : pairListLen (encodeWordList depX) = depX.length := by
    induction depX with | nil => rfl | cons _ _ ih => simp [encodeWordList, pairListLen, ih]
  have hcntDP := runsIn_mkPair (rp .listLenUnary (rvpE envD 0 (encodeWordList depX)))
    (runsIn_mkPair (rvpE envD 0 (encodeWordList depX))
      (rcE envD .nil))
  simp only [evalPrim, hpairLen, List.append_nil] at hcntDP
  have hinv0 : loopInv 0 (.pair (encodeWordList depX) .nil) :=
    ⟨[], rfl, le_refl 0, (fun _ h => by cases h), (fun _ h _ => by simp at h)⟩
  rcases runsIn_repeatW loopInv (fun _ => False) hcntDP hinv0
    (fun j acc hj hinv => hstepDP j acc (by simpa [zerosWord] using hj) hinv)
    with ⟨accEnd, trEnd, hrepDP, ⟨tblEnd, haccEnd, htlE, htwE, htaE⟩, htrF⟩
  have htr : trEnd = [] := list_eq_nil_of_forall_false htrF
  subst htr; subst haccEnd
  simp only [zerosWord, List.length_replicate, List.nil_append] at hrepDP htlE htaE
  have hsndEnd := rp .snd hrepDP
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
  have hfinCall := runsIn_call (runsIn_mkPair (rvpE envFin 3 (.word x))
    (runsIn_mkPair (rvpE envFin 0 (encodeTable tblEnd))
      (rvpE envFin 2 (.word (zerosWord budLen)))))
    (runsIn_diagDecideSub M x x tblEnd depX.length (le_refl _) htblX htwE htlE)
  simp only [List.append_nil] at hfinCall
  have hdiagRun := runsIn_letIn hrunPow (runsIn_letIn hdepCall (runsIn_letIn hsndEnd hfinCall))
  simp only [List.append_nil] at hdiagRun
  refine (runsIn_mono hdiagRun (B' := C * n ^ K) ?_).eval
  have hszDep : valSize (encodeWordList depX) ≤ depX.length * (x.length + 3) + 1 :=
    valSize_encodeWordList_le depX (x.length + 1) hdepWLen
  have hszTblE : valSize (encodeTable tblEnd) ≤ depX.length * (x.length + 6) + 1 :=
    valSize_encodeTable_mul_le htwE htlE
  have hB := diagProg_fuel_bound cD kD cCard kCard M.c M.k codeM.length x.length depX.length budLen Bpow
    (valSize (encodeWordList depX)) (valSize (encodeTable tblEnd)) nx.length
    hdepLen rfl hBpow hszDep hszTblE hnxLen
  unfold primCost at ⊢
  simp only [evalPrim, valToWord, hpairLen, valSize, zerosWord, List.length_replicate] at hB ⊢
  dsimp only [codeM, budLen, Bdec, Bstep, C, K, A, n, nx] at hB hnxLen ⊢
  clear hdiagRun hfinCall hsndEnd hrepDP hcntDP hdepCall hrunPow hstepDP htblX; omega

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
          rw [h1, Nat.mul_add (m + 1), Nat.mul_one, Nat.add_mul (m + 1) 1 (2 * k - (j + 1)), Nat.one_mul]
          clear hk; omega
        have hA : (m + 2) ^ (j + 1) * (2 * k - (j + 1)) = (m + 2) ^ j * ((m + 2) * (2 * k - (j + 1))) := by
          rw [pow_succ, Nat.mul_assoc]
        have hB : (m + 2) ^ j * ((m + 1) * (2 * k - j)) = (m + 1) * ((m + 2) ^ j * (2 * k - j)) := by
          rw [Nat.mul_left_comm]
        have hC : (m + 1) * ((m + 1) ^ j * (2 * k)) = (m + 1) ^ (j + 1) * (2 * k) := by
          rw [← Nat.mul_assoc, ← pow_succ']
        rw [hA]
        exact le_trans (Nat.mul_le_mul_left _ hstep) (hB ▸ le_trans (Nat.mul_le_mul_left _ (ih (by omega))) hC.le)
  have hk' : (m + 2) ^ k * k ≤ (2 * (m + 1) ^ k) * k := by
    have h0 := haux k (le_refl k)
    rw [show 2 * k - k = k by omega, Nat.mul_left_comm ((m + 1) ^ k) 2 k, ← Nat.mul_assoc] at h0
    exact h0
  exact Nat.le_of_mul_le_mul_right hk' (by omega)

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
        have hN : (c + 1) * (N + 1) = (2 * ((c + 1) * (k + 1))) * a + (c + 1) := by
          dsimp only [N]
          rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_left_comm (c + 1) 2 (k + 1), Nat.mul_assoc 2]
        have h4 : 4 * (c + 1) * (k + 1) = 2 * (2 * ((c + 1) * (k + 1))) := by
          rw [Nat.mul_assoc 4, show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_assoc 2]
        have h1 : 2 * ((c + 1) * (k + 1)) + 1 ≤ a := by
          change 2 * ((c + 1) * (k + 1)) + 1 ≤ 4 * (c + 1) * (k + 1) + 4
          rw [h4]; omega
        have h2 : c + 1 ≤ a := by
          have hck := Nat.le_mul_of_pos_right (c + 1) (by omega : 0 < k + 1)
          change c + 1 ≤ 4 * (c + 1) * (k + 1) + 4
          rw [Nat.mul_assoc 4]; omega
        have h3 : (2 * ((c + 1) * (k + 1))) * a + a ≤ a * a := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right a h1
        clear ha2; omega
      exact le_trans haa (by rw [two_mul, pow_add]; exact Nat.mul_le_mul ha2 ha2)
    have hpow : ((c + 1) * (N + 1)) ^ (k + 1) ≤ 2 ^ N := by
      have hN : 2 * a * (k + 1) = N := Nat.mul_right_comm 2 a (k + 1)
      have h1 := Nat.pow_le_pow_left h2a (k + 1)
      rw [← pow_mul, hN] at h1
      exact h1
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
      have hNge : 2 * k ≤ N + t := by
        have h1 : 2 * k ≤ 2 * (k + 1) := by omega
        have h2 : 2 * (k + 1) ≤ 2 * (k + 1) * a := Nat.le_mul_of_pos_right _ ha1
        dsimp only [N]; omega
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [pow_zero, mul_one] at ih ⊢
        exact le_trans ih (Nat.pow_le_pow_right (by omega) (by omega))
      · have hstep := Nat.mul_le_mul_left c (pow_succ_le_two_mul_pow hk hNge)
        rw [Nat.mul_left_comm] at hstep
        exact le_trans hstep (by rw [← Nat.add_assoc, pow_succ']; exact Nat.mul_le_mul_left 2 ih)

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
    | none => exact zero_le_one
    | some r => rcases r with ⟨rv, _, _⟩; dsimp only; split_ifs; exact two_nonneg_q; exact le_rfl

/-- `pDiagMult e y false + pDiagMult e y true = 2`. -/
theorem pDiagMult_sum (e : ℕ) (y : Word) : pDiagMult e y false + pDiagMult e y true = 2 := by
  unfold pDiagMult
  by_cases h : y.length < e
  · simp only [h, ↓reduceIte, one_add_one_eq_two]
  · simp only [h, ↓reduceIte]
    cases evalProg emptyOracle (2 ^ y.length) [.word y] (decodeWordProg e) with
    | none => exact one_add_one_eq_two
    | some r => rcases r with ⟨rv, _, _⟩; dsimp only; cases valIsTrue rv <;> simp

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
  · rw [pDiagMart_append_singleton, pDiagMart_append_singleton, ← mul_add, pDiagMult_sum, mul_comm]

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
      exact Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) (by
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
    rw [hB, div_le_iff₀ (Nat.cast_pos.mpr B.den_pos)]
    have hle1 : (B.num.natAbs : ℚ) ≤ (t : ℚ) := by
      dsimp only [t]; push_cast; exact le_add_of_nonneg_right zero_le_one
    have hle2 : (t : ℚ) ≤ (t : ℚ) * (B.den : ℚ) := le_mul_of_one_le_right (Nat.cast_nonneg _) hden1
    exact le_trans hnum (le_trans hle1 hle2)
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
          exact one_le_mul_of_one_le_of_one_le h1 h2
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
  have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ t := pow_nonneg two_nonneg_q _
  exact le_trans ht (le_trans h2t (le_mul_of_one_le_left hpos hfirst))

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
    have h := runsIn_mkPair (rvp A ([.word y]) 0 (.word y))
      (rC A [.word y] (.word [false]))
    simp only [List.append_nil] at h
    refine runsIn_mono h ?_
    simp only [valSize, List.length_singleton]; omega
  have hstep : ∀ j acc, j < y.length → acc = .word (zerosWord (2 ^ j)) →
      ∃ acc' tr', RunsIn A (acc :: [.word y])
        (.prim .concatWord (.mkPair (.var 0) (.var 0))) (6 * 2 ^ y.length + 12) acc' tr' ∧
        acc' = .word (zerosWord (2 ^ (j + 1))) ∧ ∀ q ∈ tr', False := by
    intro j acc hj hacc; subst hacc
    set env1 : List Val := [.word (zerosWord (2 ^ j)), .word y]
    have h1 := rp2 .concatWord (rvp A env1 0 (.word (zerosWord (2 ^ j))))
        (rvp A env1 0 (.word (zerosWord (2 ^ j))))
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
  have htr : tr = [] := list_eq_nil_of_forall_false htrF
  subst htr; subst hacc
  refine runsIn_mono hrep ?_
  have h1 : y.length * (6 * 2 ^ y.length + 12 + 1) ≤ y.length * (6 * 2 ^ y.length + 15) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : y.length ≤ 2 ^ y.length := nat_le_two_pow y.length
  have h3 : (y.length + 1) * (6 * 2 ^ y.length + 15) =
      y.length * (6 * 2 ^ y.length + 15) + (6 * 2 ^ y.length + 15) := Nat.succ_mul _ _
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
    have h := runsIn_mkPair (rvp A ([.word x]) 0 (.word x))
      (runsIn_mkPair (rvp A ([.word x]) 0 (.word x))
        (rC A [.word x] (.word [])))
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
    have h0 := rF A e0 0 (.pair (.word (x.drop j)) (.word (zerosWord a)))
    simp only [evalPrim] at h0
    set e1 : List Val := .word (x.drop j) :: e0
    have h1 := rS A e1 1 (.pair (.word (x.drop j)) (.word (zerosWord a)))
    simp only [evalPrim] at h1
    set e2 : List Val := .word (zerosWord a) :: e1
    have h2 := rp2 .concatWord (rvp A e2 0 (.word (zerosWord a)))
        (rvp A e2 0 (.word (zerosWord a)))
    have h2a : zerosWord a ++ zerosWord a = zerosWord (2 * a) := by
      simp only [zerosWord, ← List.replicate_add, two_mul]
    simp only [evalPrim, valToWord, List.append_nil, h2a] at h2
    set e3 : List Val := .word (zerosWord (2 * a)) :: e2
    have h3 := rp .headWord (rvp A e3 2 (.word (x.drop j)))
    have hhead : evalPrim .headWord (.word (x.drop j)) = .word [x[j]] := by
      rw [evalPrim, valToWord, hdrop]
    rw [hhead] at h3
    set e4 : List Val := .word [x[j]] :: e3
    have htail := rp .tailWord (rvp A e4 3 (.word (x.drop j)))
    have htailEq : evalPrim .tailWord (.word (x.drop j)) = .word (x.drop (j + 1)) := by
      rw [evalPrim, valToWord, hdrop]; rfl
    rw [htailEq] at htail
    have heq := rp2 .eqVal (rvp A e4 0 (.word [x[j]]))
        (rC A e4 (.word [true]))
    simp only [List.append_nil] at heq
    have hbr : RunsIn A e4
        (if valIsTrue (evalPrim .eqVal (.pair (.word [x[j]]) (.word [true]))) then
          .prim .consFalse (.prim .consFalse (.var 1)) else .prim .consFalse (.var 1))
        (4 * a + 10) (.word (zerosWord (wordToNat (x.take (j + 1))))) [] := by
      rw [htake]
      cases hxj : x[j] with
      | true =>
          simp only [evalPrim, decide_true, valIsTrue_boolVal, ↓reduceIte]
          have hc := rp .consFalse (rp .consFalse (rvp A e4 1 (.word (zerosWord (2 * a)))))
          have hzw : false :: false :: zerosWord (2 * a) = zerosWord (2 * a + 2) := rfl
          simp only [evalPrim, valToWord, hzw] at hc
          refine runsIn_mono hc ?_
          simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_cons,
            List.length_replicate]; omega
      | false =>
          have hne : Val.word [false] ≠ Val.word [true] := by decide
          simp only [evalPrim, decide_eq_false hne, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
          have hc := rp .consFalse (rvp A e4 1 (.word (zerosWord (2 * a))))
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
    have hpcC : primCost .concatWord (.pair (.word (zerosWord a)) (.word (zerosWord a))) = 2 * a + 1 := by
      simp [primCost, evalPrim, valToWord, valSize, zerosWord]; omega
    rw [hpcH, hpcT, hpcC]
    have hwt : wordToNat (x.take (j + 1)) ≤ 2 * a + 2 := by rw [htake]; cases x[j] <;> simp
    simp only [pc_fst, pc_snd, evalPrim, valSize, zerosWord, List.length_replicate, List.length_drop,
      List.length_singleton, Bstep]
    omega
  rcases runsIn_repeatW
    (fun j acc => acc = .pair (.word (x.drop j)) (.word (zerosWord (wordToNat (x.take j)))))
    (fun _ => False) hcnt (by simp [zerosWord, wordToNat]) hstep with ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := list_eq_nil_of_forall_false htrF
  subst htr; subst hacc
  simp only [List.take_length, List.drop_length, List.nil_append] at hrep
  have hsnd := rp .snd hrep
  simp only [evalPrim] at hsnd
  refine runsIn_mono hsnd ?_
  have hwx : wordToNat x < 2 ^ (x.length + 1) := by have := (wordToNat_bounds x).2; omega
  have hxlen : x.length ≤ 2 ^ (x.length + 1) :=
    le_trans (nat_le_two_pow x.length) (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : x.length * (Bstep + 1) ≤ x.length * (20 * 2 ^ (x.length + 1) + 60) :=
    Nat.mul_le_mul_left _ (by dsimp only [Bstep]; omega)
  have h2 : (x.length + 1) * (20 * 2 ^ (x.length + 1) + 60) =
      x.length * (20 * 2 ^ (x.length + 1) + 60) + (20 * 2 ^ (x.length + 1) + 60) := Nat.succ_mul _ _
  simp only [primCost, evalPrim, valSize, zerosWord, List.length_replicate]
  omega

private def pDiagStepInner : WordProg :=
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

private def pDiagInnerProg : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .fst (.prim .snd (.var 1)))
      (.letIn (.prim .snd (.prim .snd (.var 2)))
        (.prim .snd (.repeatW (.mkPair (.var 0) (.mkPair (.constVal (.word [])) (.constVal (.rat 1))))
          pDiagStepInner))))

private def pDiagStepOuter : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .fst (.prim .snd (.var 1)))
      (.letIn (.prim .fst (.prim .snd (.prim .snd (.var 2))))
        (.letIn (.prim .snd (.prim .snd (.prim .snd (.var 3))))
          (.letIn (.prim .ratMul (.mkPair (.constVal (.rat (1 / 2))) (.var 1)))
            (.letIn (.call (.mkPair (.var 4) (.mkPair (.var 3) (.var 6))) pDiagInnerProg)
              (.mkPair (.prim .nextW (.var 5))
                (.mkPair (.prim .consFalse (.var 4))
                  (.mkPair (.var 1)
                    (.prim .ratAdd (.mkPair (.var 2)
                      (.prim .ratMul (.mkPair (.var 1) (.var 0)))))))))))))

private def pDiagProgE : WordProg :=
  .letIn wordToNatUnaryProg
    (.letIn
      (.repeatW (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 1)))
        (.mkPair (.constVal (.word []))
          (.mkPair (.constVal (.word []))
            (.mkPair (.constVal (.rat 1)) (.constVal (.rat 0)))))) pDiagStepOuter)
      (.prim .ratAdd (.mkPair (.prim .snd (.prim .snd (.prim .snd (.var 0))))
        (.prim .fst (.prim .snd (.prim .snd (.var 0)))))))

private theorem len_natToWord_le (k : ℕ) : (natToWord k).length ≤ k := by
  have hk : ∀ m : ℕ, m ≤ 2 ^ m - 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega); rw [pow_succ]; omega
  have h1 := (wordToNat_bounds (natToWord k)).1
  rw [wordToNat_natToWord] at h1; exact le_trans (hk _) h1

private theorem runsIn_pDiagInnerProg (L : Lang) (x : Word) (e : ℕ) (he : e ≤ x.length) :
    let n := x.length + 1
    let N := 2 ^ n
    let BstepIn := 56 * n * N + 320
    let Binner := N * (BstepIn + 1) + 12 * N + 80
    ∃ trIn,
      RunsIn L [.pair (.word (natToWord e)) (.pair (.word (zerosWord e)) (.word (zerosWord (wordToNat x))))]
        pDiagInnerProg Binner (.rat (pDiagMart e (charPrefix L (wordToNat x)))) trIn ∧
      ∀ q ∈ trIn, wordToNat q < wordToNat x := by
  intro n N BstepIn Binner
  set w := charPrefix L (wordToNat x)
  have hwx : wordToNat x < N := by have := (wordToNat_bounds x).2; dsimp only [N, n]; omega
  have hN2 : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hsz1 := ratSize_one_le
  have heLen : (natToWord e).length ≤ e := len_natToWord_le e
  set vArg := Val.pair (.word (natToWord e)) (.pair (.word (zerosWord e)) (.word (zerosWord (wordToNat x))))
  have h0 := rF L [vArg] 0 vArg
  simp only [evalPrim] at h0
  set u1 : List Val := [.word (natToWord e), vArg]
  have h1 := rp .fst (rS L u1 1 vArg)
  simp only [evalPrim, vArg] at h1
  set u2 : List Val := .word (zerosWord e) :: u1
  have h2 := rp .snd (rS L u2 2 vArg)
  simp only [evalPrim, vArg] at h2
  set u3 : List Val := .word (zerosWord (wordToNat x)) :: u2
  have hcntIn : RunsIn L u3 (.mkPair (.var 0) (.mkPair (.constVal (.word [])) (.constVal (.rat 1))))
      (2 * N + 30) (.pair (.word (zerosWord (wordToNat x))) (.pair (.word []) (.rat 1))) [] := by
    have h := runsIn_mkPair (rvp L u3 0 (.word (zerosWord (wordToNat x))))
      (runsIn_mkPair (rC L u3 (.word [])) (rC L u3 (.rat 1)))
    simp only [List.append_nil] at h
    refine runsIn_mono h ?_; simp only [valSize, zerosWord, List.length_replicate, List.length_nil]; omega
  have hstepIn : ∀ i acc, i < wordToNat x →
      acc = .pair (.word (natToWord i)) (.rat (pDiagMart e (charPrefix L i))) →
      ∃ acc' tr', RunsIn L (acc :: u3) pDiagStepInner BstepIn acc' tr' ∧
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
        have h := ratMaxLog_pDiagMart_le e (charPrefix L i); rw [charPrefix_length] at h; dsimp only [qi]; omega)
    set qi1 := pDiagMart e (charPrefix L (i + 1))
    have hszQi1 : ratSize qi1 ≤ 2 * N + 8 :=
      le_trans (ratSize_le_ratMaxLog qi1) (by
        have h := ratMaxLog_pDiagMart_le e (charPrefix L (i + 1)); rw [charPrefix_length] at h; dsimp only [qi1]; omega)
    have hqEq : qi * pDiagMult e y (L y) = qi1 := by
      dsimp only [qi, qi1, y]; rw [charPrefix_succ, pDiagMart_append_singleton, charPrefix_length]
    have hnextY : nextWord y = natToWord (i + 1) := by simp [nextWord, y, wordToNat_natToWord]
    have hnyLen : (natToWord (i + 1)).length ≤ x.length + 1 := by
      rw [← hnextY]; exact le_trans (nextWord_length_le y) (by omega)
    set vAcc := Val.pair (.word y) (.rat qi)
    set s0 : List Val := vAcc :: u3
    have hs0 := rF L s0 0 vAcc
    simp only [evalPrim, vAcc] at hs0
    set s1 : List Val := .word y :: s0
    have hs1 := rS L s1 1 vAcc
    simp only [evalPrim, vAcc] at hs1
    set s2 : List Val := .rat qi :: s1
    have hlt := rp2 .ltWord (rp .wordLenUnary (rvp L s2 1 (.word y)))
      (rvp L s2 4 (.word (zerosWord e)))
    simp only [List.append_nil] at hlt
    have hltIff := zerosWord_lt_iff y.length e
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
      have h40 : 40 * n * N = 40 * (n * N) := Nat.mul_assoc 40 n N
      have hnN : n ≤ N := nat_le_two_pow n
      have hN_le : N ≤ n * N := Nat.le_mul_of_pos_left N (by omega)
      have hn_le : n ≤ n * N := le_trans hnN hN_le
      by_cases hye : y.length < e
      · have hcmp : wordToNat (zerosWord y.length) < wordToNat (zerosWord e) := hltIff.mpr hye
        have hmEq : pDiagMult e y (L y) = 1 := by simp [pDiagMult, hye]
        refine ⟨[] ++ [], runsIn_mono (by
          rw [hmEq]; exact runsIn_ite hlt (by
            simp only [evalPrim, valToWord, hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]
            exact rC L s2 (.rat 1))) ?_, fun _ h => by simp at h⟩
        have hpcW : primCost .wordLenUnary (.word y) = y.length + 1 := by
          simp [primCost, evalPrim, valToWord, valSize, zerosWord]
        rw [hpcW]
        simp only [primCost, evalPrim, valToWord, hcmp, decide_true, boolVal, ↓reduceIte, valSize,
          List.length_singleton]
        simp only [zerosWord, List.length_replicate]
        dsimp only [n, N] at *; clear hlt hcntIn h0 h1 h2 hs0 hs1; omega
      · have hcmp : ¬ wordToNat (zerosWord y.length) < wordToNat (zerosWord e) := fun h => hye (hltIff.mp h)
        have hpowCall := runsIn_call (rvp L s2 1 (.word y))
          (runsIn_pow2WordProg L y)
        set s3 : List Val := .word (zerosWord (2 ^ y.length)) :: s2
        have hsimArg := runsIn_mkPair (rvp L s3 6 (.word (natToWord e)))
          (runsIn_mkPair (rvp L s3 2 (.word y))
            (runsIn_mkPair (rC L s3 .nil) (rvp L s3 0 (.word (zerosWord (2 ^ y.length))))))
        simp only [List.append_nil] at hsimArg
        have hsim := runsIn_simProg hsimArg
        have hlenBud : (zerosWord (2 ^ y.length)).length = 2 ^ y.length := List.length_replicate
        have heCode : wordToNat (natToWord e) = e := wordToNat_natToWord e
        have hnilOrb : lookupTable (decodeTable .nil) = emptyOracle := rfl
        rw [hlenBud, heCode, hnilOrb] at hsim
        have hpcW : primCost .wordLenUnary (.word y) = y.length + 1 := by
          simp [primCost, evalPrim, valToWord, valSize, zerosWord]
        have hmulExp : (y.length + 1) * (6 * 2 ^ y.length + 15) ≤ 6 * (n * N) + 15 * n := by
          have h1 : (y.length + 1) * (6 * 2 ^ y.length + 15) ≤ n * (6 * N + 15) :=
            Nat.mul_le_mul (by omega) (by omega)
          rwa [Nat.mul_add n (6 * N) 15, Nat.mul_left_comm n 6, Nat.mul_comm n 15] at h1
        have h2y_mul : 2 ^ y.length * (1 + 1) = 2 * 2 ^ y.length := Nat.mul_comm _ 2
        cases hev : evalProg emptyOracle (2 ^ y.length) [.word y] (decodeWordProg e) with
        | none =>
            rw [hev] at hsim
            have hmEq : pDiagMult e y (L y) = 1 := by simp [pDiagMult, hye, hev]
            set s4 : List Val := .nil :: s3
            have hiteS := runsIn_ite
              (t := .letIn (.prim .snd (.var 0)) (.letIn (.query (.var 4))
                (.ite (.var 0) (.ite (.var 1) (.constVal (.rat 2)) (.constVal (.rat 0)))
                  (.ite (.var 1) (.constVal (.rat 0)) (.constVal (.rat 2)))))) (rvp L s4 0 (.nil))
              (by simp only [valIsTrue, Bool.false_eq_true, ↓reduceIte]; exact rC L s4 (.rat 1))
            have hite := runsIn_ite (t := .constVal (.rat 1)) hlt (by
              simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
              exact runsIn_letIn hpowCall (runsIn_letIn hsim hiteS))
            simp only [List.append_nil] at hite
            refine ⟨[], runsIn_mono (by rw [hmEq]; exact hite) ?_, fun _ h => by cases h⟩
            rw [hpcW]
            simp only [primCost, evalPrim, valToWord, hcmp, decide_false, boolVal, Bool.false_eq_true,
              ↓reduceIte, valSize]
            simp only [zerosWord, List.length_replicate]
            dsimp only [n, N] at *; clear hite hiteS hsim hsimArg hpowCall hlt hcntIn h0 h1 h2 hs0 hs1; omega
        | some rres =>
            rcases rres with ⟨rv, trs, rs⟩
            rw [hev] at hsim
            have hmEq : pDiagMult e y (L y) = if L y = valIsTrue rv then 2 else 0 := by
              simp [pDiagMult, hye, hev]
            have hszRv : valSize rv ≤ n + 2 ^ y.length := by
              have h := evalProg_valSize_le hev; simp only [valSize, maxEnvSize] at h; omega
            set s4 : List Val := .pair (.word [true]) rv :: s3
            have hpred := rS L s4 0 (.pair (.word [true]) rv)
            simp only [evalPrim] at hpred
            set s5 : List Val := rv :: s4
            have hqry := runsIn_query (rvp L s5 4 (.word y))
            simp only [valToWord] at hqry
            set s6 : List Val := boolVal (L y) :: s5
            have hinnerIte : RunsIn L s6
                (.ite (.var 0) (.ite (.var 1) (.constVal (.rat 2)) (.constVal (.rat 0)))
                  (.ite (.var 1) (.constVal (.rat 0)) (.constVal (.rat 2))))
                10 (.rat (if L y = valIsTrue rv then 2 else 0)) [] := by
              have hv0 := rvp L s6 0 (boolVal (L y))
              have hv1 := rvp L s6 1 rv
              cases hLy : L y <;> cases hrv : valIsTrue rv
              · have h1 := runsIn_ite (t := .constVal (.rat 0)) hv1
                  (by simp only [hrv, Bool.false_eq_true, ↓reduceIte]; exact rC L s6 (.rat 2))
                exact runsIn_mono (runsIn_ite (t := .ite (.var 1) (.constVal (.rat 2)) (.constVal (.rat 0))) hv0
                  (by simp only [hLy, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]; exact h1))
                  (by simp only [valSize]; have := ratSize_two_le; omega)
              · have h1 := runsIn_ite (e := .constVal (.rat 2)) hv1
                  (by simp only [hrv, ↓reduceIte]; exact rC L s6 (.rat 0))
                exact runsIn_mono (runsIn_ite (t := .ite (.var 1) (.constVal (.rat 2)) (.constVal (.rat 0))) hv0
                  (by simp only [hLy, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]; exact h1))
                  (by simp only [valSize]; have := ratSize_zero_le; omega)
              · have h1 := runsIn_ite (t := .constVal (.rat 2)) hv1
                  (by simp only [hrv, Bool.false_eq_true, ↓reduceIte]; exact rC L s6 (.rat 0))
                exact runsIn_mono (runsIn_ite (e := .ite (.var 1) (.constVal (.rat 0)) (.constVal (.rat 2))) hv0
                  (by simp only [hLy, valIsTrue_boolVal, ↓reduceIte]; exact h1))
                  (by simp only [valSize]; have := ratSize_zero_le; omega)
              · have h1 := runsIn_ite (e := .constVal (.rat 0)) hv1
                  (by simp only [hrv, ↓reduceIte]; exact rC L s6 (.rat 2))
                exact runsIn_mono (runsIn_ite (e := .ite (.var 1) (.constVal (.rat 0)) (.constVal (.rat 2))) hv0
                  (by simp only [hLy, valIsTrue_boolVal, ↓reduceIte]; exact h1))
                  (by simp only [valSize]; have := ratSize_two_le; omega)
            have hiteS := runsIn_ite (e := .constVal (.rat 1)) (rvp L s4 0 (.pair (.word [true]) rv))
              (by simp only [valIsTrue, ↓reduceIte]; exact runsIn_letIn hpred (runsIn_letIn hqry hinnerIte))
            have hite := runsIn_ite (t := .constVal (.rat 1)) hlt (by
              simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
              exact runsIn_letIn hpowCall (runsIn_letIn hsim hiteS))
            simp only [List.nil_append, List.append_nil] at hite
            refine ⟨[y], runsIn_mono (by rw [hmEq]; exact hite) ?_,
              fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact hyx⟩
            have hpcSnd : primCost .snd (.pair (.word [true]) rv) = valSize rv := rfl
            rw [hpcW, hpcSnd]
            simp only [primCost, evalPrim, valToWord, hcmp, decide_false, boolVal, Bool.false_eq_true,
              ↓reduceIte, valSize]
            simp only [zerosWord, List.length_replicate]
            dsimp only [n, N] at *
            clear hite hiteS hinnerIte hqry hpred hsim hsimArg hpowCall hlt hcntIn h0 h1 h2 hs0 hs1; omega
    rcases hmult with ⟨trM, hrunM, htrM⟩
    set s3 : List Val := .rat (pDiagMult e y (L y)) :: s2
    have hszMult : ratSize (pDiagMult e y (L y)) ≤ 4 := by
      unfold pDiagMult
      by_cases h : y.length < e
      · simp [h, hsz1]
      · simp only [h, ↓reduceIte]
        cases evalProg emptyOracle (2 ^ y.length) [.word y] (decodeWordProg e) with
        | none => exact hsz1
        | some r => rcases r with ⟨rv, _, _⟩; dsimp only; split_ifs; exact ratSize_two_le; exact ratSize_zero_le
    have hnx := rp .nextW (rvp L s3 2 (.word y))
    have hmul := rp2 .ratMul (rvp L s3 1 (.rat qi))
      (rvp L s3 0 (.rat (pDiagMult e y (L y))))
    have hout := runsIn_mkPair hnx hmul
    simp only [evalPrim, valToWord, valToRat, hnextY, hqEq, List.append_nil] at hout
    have hfull := runsIn_letIn hs0 (runsIn_letIn hs1 (runsIn_letIn hrunM hout))
    simp only [List.nil_append, List.append_nil] at hfull
    refine ⟨_, trM, runsIn_mono hfull ?_, rfl, htrM⟩
    have hnN : n ≤ N := nat_le_two_pow n
    have hn_le : n ≤ n * N := Nat.le_mul_of_pos_right n (Nat.one_le_pow _ _ (by omega))
    have hN_le : N ≤ n * N := Nat.le_mul_of_pos_left N (by omega)
    have h40 : 40 * n * N = 40 * (n * N) := Nat.mul_assoc 40 n N
    have h56 : 56 * n * N = 56 * (n * N) := Nat.mul_assoc 56 n N
    unfold primCost at ⊢
    simp only [evalPrim, valToWord, valToRat, hnextY, hqEq, valSize, BstepIn]
    dsimp only [n, N] at *; clear hfull hout hmul hnx hrunM hlt hs0 hs1 hcntIn h0 h1 h2; omega
  rcases runsIn_repeatW
    (fun i acc => acc = .pair (.word (natToWord i)) (.rat (pDiagMart e (charPrefix L i))))
    (fun q => wordToNat q < wordToNat x) hcntIn
    (by have h0 : natToWord 0 = [] := natToWord_wordToNat []
        have hp0 : pDiagMart e (charPrefix L 0) = 1 := by simp [pDiagMart]
        rw [h0, hp0])
    (fun i acc hi hinv => hstepIn i acc (by simpa [zerosWord] using hi) hinv)
    with ⟨accE, trIn, hrepIn, haccE, htrIn⟩
  subst haccE
  have hlenW : (zerosWord (wordToNat x)).length = wordToNat x := List.length_replicate
  rw [hlenW, List.nil_append] at hrepIn
  have hsndIn := rp .snd hrepIn
  simp only [evalPrim] at hsndIn
  have hfullIn := runsIn_letIn h0 (runsIn_letIn h1 (runsIn_letIn h2 hsndIn))
  simp only [List.nil_append] at hfullIn
  refine ⟨trIn, runsIn_mono hfullIn ?_, htrIn⟩
  have hszW : ratSize (pDiagMart e w) ≤ 2 * N + 6 :=
    le_trans (ratSize_le_ratMaxLog _) (by
      have h := ratMaxLog_pDiagMart_le e w; rw [charPrefix_length] at h; omega)
  have hnN : n ≤ N := nat_le_two_pow n
  have hmulW : wordToNat x * (BstepIn + 1) + (BstepIn + 1) ≤ N * (BstepIn + 1) := by
    have h := Nat.mul_le_mul_right (BstepIn + 1) (by omega : wordToNat x + 1 ≤ N)
    rwa [Nat.succ_mul] at h
  unfold primCost at ⊢
  simp only [vArg, evalPrim, valSize, zerosWord, List.length_replicate, Binner, BstepIn] at hmulW ⊢
  dsimp only [w] at hszW; dsimp only [n, N] at *; clear hfullIn hsndIn hrepIn hstepIn hcntIn h0 h1 h2; omega

private theorem pDiagProgE_fuel_bound (xLen n N BstepIn Binner BstepOut szSn szFin : ℕ)
    (hn : n = xLen + 1)
    (hN : N = 2 ^ n)
    (hnN : n ≤ N)
    (hBstepIn : BstepIn = 56 * n * N + 320)
    (hBinner : Binner = N * (BstepIn + 1) + 12 * N + 80)
    (hBstepOut : BstepOut = Binner + 80 * n * N + 400 * n + 400)
    (hszSn : szSn ≤ 4 * (n * N) + 20 * n + 4)
    (hszFin : szFin ≤ 4 * (n * N) + 22 * n + 14) :
    (xLen + 1) * (20 * 2 ^ (xLen + 1) + 60) + 40 +
      (4 * n + 80 + n * (BstepOut + 1) + 2 +
        (1 + ((n + 1 + (2 * n + 4 + szSn + 1) + 1) + 1 + (2 * n + 4 + szSn + 1) + 1 + szSn + 1) +
          (1 + ((n + 1 + (2 * n + 4 + szSn + 1) + 1) + 1 + (2 * n + 4 + szSn + 1) + 1 + (2 * n + 4) + 1) +
          (szSn + (2 * n + 4) + 1) + 1 + szFin + 1) + 1) + 1) + 1 ≤ 2 ^ (16 * n) := by
  have h4096 : 4096 * N ^ 4 ≤ 2 ^ (16 * n) := by
    have h1 : 4096 ≤ 2 ^ (12 * n) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by rw [hn]; omega : 12 ≤ 12 * n)
      simpa using this
    have h2 : 2 ^ (12 * n) * N ^ 4 = 2 ^ (16 * n) := by
      rw [hN, ← pow_mul, ← pow_add, show 12 * n + n * 4 = 16 * n by omega]
    exact le_trans (Nat.mul_le_mul_right (N ^ 4) h1) h2.le
  have hn1 : 1 ≤ n := by rw [hn]; omega
  have hN1_pos : 1 ≤ N := by rw [hN]; exact Nat.one_le_pow _ _ (by omega)
  have hN4_ge : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN1_pos
  set N2 := N * N
  have hN1 : N ≤ N ^ 4 := Nat.le_self_pow (by omega) N
  have hN2p : N2 ≤ N ^ 4 := by
    rw [show N2 = N ^ 2 from (Nat.pow_two N).symm]; exact Nat.pow_le_pow_right hN1_pos (by omega)
  have hN3p : N * N2 ≤ N ^ 4 := by
    rw [show N * N2 = N ^ 3 from by rw [show N2 = N ^ 2 from (Nat.pow_two N).symm, Nat.mul_comm N, ← pow_succ]]
    exact Nat.pow_le_pow_right hN1_pos (by omega)
  have hnN2 : n * N ≤ N2 := Nat.mul_le_mul_right N hnN
  have hn2N : n * (n * N) ≤ N * N2 := Nat.mul_le_mul hnN hnN2
  have hn2 : n * n ≤ N2 := Nat.mul_le_mul hnN hnN
  have hnN_sq : n * (N * (n * N)) ≤ N ^ 4 := by
    have h1 := Nat.mul_le_mul hnN2 hnN2
    rw [show (n * N) * (n * N) = n * (N * (n * N)) from by ac_rfl,
      show N2 * N2 = N ^ 4 from by dsimp only [N2]; rw [← Nat.pow_two N, ← pow_add]] at h1
    exact h1
  set nN := n * N
  have hstepExp : n * (BstepOut + 1) =
      56 * (n * (N * nN)) + 333 * nN + 80 * (n * nN) + 400 * (n * n) + 481 * n := by
    rw [hBstepOut, hBinner, hBstepIn]; simp only [Nat.mul_add, Nat.mul_one]
    dsimp only [nN]
    rw [show n * (N * (56 * n * N)) = 56 * (n * (N * (n * N))) from by ac_rfl,
      show n * (N * 320) = 320 * (n * N) from by ac_rfl, show n * (12 * N) = 12 * (n * N) from by ac_rfl,
      show n * 80 = 80 * n from Nat.mul_comm _ _, show n * (80 * n * N) = 80 * (n * (n * N)) from by ac_rfl,
      show n * (400 * n) = 400 * (n * n) from by ac_rfl, show n * 400 = 400 * n from Nat.mul_comm _ _]; omega
  have hwordExp : (xLen + 1) * (20 * 2 ^ (xLen + 1) + 60) = 20 * (n * N) + 60 * n := by
    rw [← hn, ← hN, Nat.mul_add, show n * (20 * N) = 20 * (n * N) from by ac_rfl, Nat.mul_comm n 60]
  rw [hstepExp, hwordExp]; clear hN hBstepIn hBinner hBstepOut; omega

/-- **Universal `E`-Time Diagonalization over `P` (`hasEMeasureZero_inP`):**
The class `InP` has Lutz `E`-measure zero (`HasEMeasureZero InP`), computed by an explicit
`EMeasureMartingale` running in fuel `2 ^ (16 * (|x| + 1))`. -/
theorem hasEMeasureZero_inP : HasEMeasureZero InP := by
  refine ⟨⟨unionRatMartingale pDiagMart, isMartingale_unionRatMartingale isMartingale_pDiagMart,
    pDiagProgE, 16, fun L x => ?_⟩, fun L hL => ?_⟩
  · set n := x.length + 1
    set N := 2 ^ n
    set w := charPrefix L (wordToNat x)
    have hwx : wordToNat x < N := by have := (wordToNat_bounds x).2; dsimp only [N, n]; omega
    have hnN : n ≤ N := nat_le_two_pow n
    have hsz0 := ratSize_zero_le; have hsz1 := ratSize_one_le; have hszHalf := ratSize_half_le
    set BstepIn := 56 * n * N + 320
    set Binner := N * (BstepIn + 1) + 12 * N + 80
    have hinner := fun e (he : e ≤ x.length) => runsIn_pDiagInnerProg L x e he
    set S : ℕ → ℚ := fun m => ∑ j ∈ Finset.range m, ((1 / 2 : ℚ) ^ (j + 1)) * pDiagMart j w
    have hmlS : ∀ m ≤ n, ratMaxLog (S m) ≤ m * (2 * N + 10) + 1 := by
      intro m hm; induction m with
      | zero => simp [S, ratMaxLog_zero_eq]
      | succ t ih =>
          have iht := ih (by omega)
          rw [show S (t + 1) = S t + ((1 / 2 : ℚ) ^ (t + 1)) * pDiagMart t w by simp [S, Finset.sum_range_succ]]
          have h1 := ratMaxLog_add_le (S t) (((1 / 2 : ℚ) ^ (t + 1)) * pDiagMart t w)
          have h2 := ratMaxLog_mul_le ((1 / 2 : ℚ) ^ (t + 1)) (pDiagMart t w)
          have h3 := ratMaxLog_half_pow (t + 1)
          have h4 := ratMaxLog_pDiagMart_le t w
          rw [charPrefix_length] at h4; rw [Nat.succ_mul]; omega
    set envW : List Val := [.word (zerosWord (wordToNat x)), .word x]
    have hcntOut : RunsIn L envW
        (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 1)))
          (.mkPair (.constVal (.word []))
            (.mkPair (.constVal (.word []))
              (.mkPair (.constVal (.rat 1)) (.constVal (.rat 0))))))
        (4 * n + 80)
        (.pair (.word (zerosWord n))
          (.pair (.word []) (.pair (.word []) (.pair (.rat 1) (.rat 0))))) [] := by
      have h1 := rp .consFalse (rp .wordLenUnary (rvp L envW 1 (.word x)))
      have h2 := runsIn_mkPair (rC L envW (.word []))
        (runsIn_mkPair (rC L envW (.word []))
          (runsIn_mkPair (rC L envW (.rat 1)) (rC L envW (.rat 0))))
      have h3 := runsIn_mkPair h1 h2
      have hzw : false :: zerosWord x.length = zerosWord n := rfl
      simp only [evalPrim, valToWord, List.append_nil, hzw] at h3
      refine runsIn_mono h3 ?_
      simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_cons,
        List.length_replicate, List.length_nil]; omega
    set BstepOut := Binner + 80 * n * N + 400 * n + 400
    have hszP : ∀ m ≤ n, ratSize ((1 / 2 : ℚ) ^ m) ≤ 2 * n + 4 := fun m hm =>
      le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_half_pow m; omega)
    have hszS : ∀ m ≤ n, ratSize (S m) ≤ 4 * (n * N) + 20 * n + 4 := fun m hm => by
      have h := ratSize_of_ratMaxLog_mul_le hm (hmlS m hm)
      rw [Nat.mul_add, show 2 * n * (2 * N) = 4 * (n * N) from by rw [show (4 : ℕ) = 2 * 2 from rfl]; ac_rfl,
        show 2 * n * 10 = 20 * n from by rw [show (20 : ℕ) = 2 * 10 from rfl]; ac_rfl] at h
      exact h
    have hstepOut : ∀ e acc, e < n →
        acc = .pair (.word (natToWord e))
          (.pair (.word (zerosWord e)) (.pair (.rat ((1 / 2 : ℚ) ^ e)) (.rat (S e)))) →
        ∃ acc' tr', RunsIn L (acc :: envW) pDiagStepOuter BstepOut acc' tr' ∧
          acc' = .pair (.word (natToWord (e + 1)))
            (.pair (.word (zerosWord (e + 1))) (.pair (.rat ((1 / 2 : ℚ) ^ (e + 1))) (.rat (S (e + 1))))) ∧
          ∀ q ∈ tr', wordToNat q < wordToNat x := by
      intro e acc he hacc; subst hacc
      have heLen : (natToWord e).length ≤ e := len_natToWord_le e
      have hne1 : nextWord (natToWord e) = natToWord (e + 1) := by simp [nextWord, wordToNat_natToWord]
      have hne1Len : (natToWord (e + 1)).length ≤ n := by
        rw [← hne1]; exact le_trans (nextWord_length_le _) (by omega)
      have hszPe := hszP e (by omega); have hszPe1 := hszP (e + 1) (by omega)
      have hszSe := hszS e (by omega); have hszSe1 := hszS (e + 1) (by omega)
      have hszDe : ratSize (pDiagMart e w) ≤ 2 * N + 6 :=
        le_trans (ratSize_le_ratMaxLog _) (by
          have h := ratMaxLog_pDiagMart_le e w; rw [charPrefix_length] at h; omega)
      have hszTerm : ratSize (((1 / 2 : ℚ) ^ (e + 1)) * pDiagMart e w) ≤ 2 * N + 2 * n + 14 := by
        have := ratSize_le_ratMaxLog (((1 / 2 : ℚ) ^ (e + 1)) * pDiagMart e w)
        have := ratMaxLog_mul_le ((1 / 2 : ℚ) ^ (e + 1)) (pDiagMart e w)
        have := ratMaxLog_half_pow (e + 1)
        have h4 := ratMaxLog_pDiagMart_le e w; rw [charPrefix_length] at h4; omega
      set aVal := Val.pair (.word (natToWord e))
        (.pair (.word (zerosWord e)) (.pair (.rat ((1 / 2 : ℚ) ^ e)) (.rat (S e))))
      set o0 : List Val := aVal :: envW
      have ho0 := rF L o0 0 aVal
      simp only [evalPrim] at ho0
      set o1 : List Val := .word (natToWord e) :: o0
      have ho1 := rp .fst (rS L o1 1 aVal)
      simp only [evalPrim] at ho1
      set o2 : List Val := .word (zerosWord e) :: o1
      have ho2 := rp .fst (rp .snd (rS L o2 2 aVal))
      simp only [evalPrim] at ho2
      set o3 : List Val := .rat ((1 / 2 : ℚ) ^ e) :: o2
      have ho3 := rp .snd (rp .snd (rS L o3 3 aVal))
      simp only [evalPrim] at ho3
      set o4 : List Val := .rat (S e) :: o3
      have ho4 := rp2 .ratMul (rC L o4 (.rat (1 / 2))) (rvp L o4 1 (.rat ((1 / 2 : ℚ) ^ e)))
      have hp2eq : (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ e = (1 / 2 : ℚ) ^ (e + 1) := (pow_succ' _ _).symm
      simp only [evalPrim, valToRat, List.append_nil, hp2eq] at ho4
      set o5 : List Val := .rat ((1 / 2 : ℚ) ^ (e + 1)) :: o4
      rcases hinner e (by omega) with ⟨trIn, hrunIn, htrIn⟩
      have ho5 := runsIn_call (runsIn_mkPair (rvp L o5 4 (.word (natToWord e)))
        (runsIn_mkPair (rvp L o5 3 (.word (zerosWord e))) (rvp L o5 6 (.word (zerosWord (wordToNat x)))))) hrunIn
      simp only [List.nil_append, List.append_nil] at ho5
      set o6 : List Val := .rat (pDiagMart e w) :: o5
      have hout := runsIn_mkPair (rp .nextW (rvp L o6 5 (.word (natToWord e))))
        (runsIn_mkPair (rp .consFalse (rvp L o6 4 (.word (zerosWord e))))
          (runsIn_mkPair (rvp L o6 1 (.rat ((1 / 2 : ℚ) ^ (e + 1))))
            (rp2 .ratAdd (rvp L o6 2 (.rat (S e)))
              (rp2 .ratMul (rvp L o6 1 (.rat ((1 / 2 : ℚ) ^ (e + 1)))) (rvp L o6 0 (.rat (pDiagMart e w)))))))
      have hzwE : false :: zerosWord e = zerosWord (e + 1) := rfl
      have hSsucc : S e + (1 / 2 : ℚ) ^ (e + 1) * pDiagMart e w = S (e + 1) := by
        simp [S, Finset.sum_range_succ]
      simp only [evalPrim, valToWord, valToRat, List.append_nil, hne1, hzwE, hSsucc] at hout
      have hfull := runsIn_letIn ho0 (runsIn_letIn ho1 (runsIn_letIn ho2
        (runsIn_letIn ho3 (runsIn_letIn ho4 (runsIn_letIn ho5 hout)))))
      simp only [List.nil_append, List.append_nil] at hfull
      refine ⟨_, trIn, runsIn_mono hfull ?_, rfl, htrIn⟩
      have hN_le : N ≤ n * N := Nat.le_mul_of_pos_left N (by omega)
      have h80 : 80 * n * N = 80 * (n * N) := Nat.mul_assoc 80 n N
      dsimp only [BstepOut, Binner, BstepIn, n, N] at *
      simp only [primCost, evalPrim, valToWord, valToRat, hp2eq, hne1, hSsucc,
        valSize, zerosWord, List.length_cons, List.length_replicate, aVal]
      clear hfull hout ho5 ho4 ho3 ho2 ho1 ho0 hrunIn hcntOut; omega
    rcases runsIn_repeatW
      (fun e acc => acc = .pair (.word (natToWord e))
        (.pair (.word (zerosWord e)) (.pair (.rat ((1 / 2 : ℚ) ^ e)) (.rat (S e)))))
      (fun q => wordToNat q < wordToNat x) hcntOut
      (by have h0 : natToWord 0 = [] := natToWord_wordToNat []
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
    have hfin := rp2 .ratAdd (rp .snd (rp .snd (rS L oF 0 vF)))
      (rp .fst (rp .snd (rS L oF 0 vF)))
    have hUeq : S n + (1 / 2 : ℚ) ^ n = unionRatMartingale pDiagMart w := by
      unfold unionRatMartingale S
      have hlen : w.length = wordToNat x := charPrefix_length L _
      rw [hlen, natToWord_wordToNat]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [delayUnitMartingale_pDiagMart]
    simp only [vF, evalPrim, valToRat, hUeq] at hfin
    have hprog := runsIn_letIn (runsIn_wordToNatUnaryProg L x) (runsIn_letIn hrepOut hfin)
    simp only [List.nil_append, List.append_nil] at hprog
    have hprog' : RunsIn L [.word x] pDiagProgE (2 ^ (16 * n))
        (.rat (unionRatMartingale pDiagMart w)) trAll := by
      refine runsIn_mono hprog ?_
      have hszSn := hszS n (le_refl n)
      have hszPn := hszP n (le_refl n)
      have hszFin : ratSize (unionRatMartingale pDiagMart w) ≤ 4 * (n * N) + 22 * n + 14 := by
        rw [← hUeq]
        have := ratSize_le_ratMaxLog (S n + (1 / 2 : ℚ) ^ n)
        have := ratMaxLog_add_le (S n) ((1 / 2 : ℚ) ^ n)
        have := hmlS n (le_refl n); have := ratMaxLog_half_pow n
        have h2 : n * (2 * N + 10) = 2 * (n * N) + 10 * n := by
          rw [Nat.mul_add, Nat.mul_left_comm n 2, Nat.mul_comm n 10]
        omega
      have hB := pDiagProgE_fuel_bound x.length n N BstepIn Binner BstepOut
        (ratSize (S n)) (ratSize (unionRatMartingale pDiagMart w))
        rfl rfl hnN rfl rfl rfl hszSn hszFin
      unfold primCost at ⊢
      simp only [evalPrim, valToRat, hUeq, valSize, zerosWord, List.length_replicate] at hB ⊢
      dsimp only [BstepOut, Binner, BstepIn, n, N] at hB hszSn hszPn hszFin ⊢
      clear hprog hfin hrepOut hstepOut hcntOut hinner; omega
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
  have hsz0 : ratSize 0 ≤ 4 := ratSize_zero_le
  have hsz1 : ratSize 1 ≤ 4 := ratSize_one_le
  set arg := Val.pair (.word x) (.pair (.word u) (.word (zerosWord rem)))
  have hx := rF A [arg] 0 arg
  simp only [evalPrim, arg] at hx
  set e1 : List Val := [.word x, arg]
  have hu := rp .fst (rS A e1 1 arg)
  simp only [evalPrim, arg] at hu
  set e2 : List Val := [.word u, .word x, arg]
  have hrem := rp .snd (rS A e2 2 arg)
  simp only [evalPrim, arg] at hrem
  set e3 : List Val := [.word (zerosWord rem), .word u, .word x, arg]
  have hpow := runsIn_call (rvp A e3 0 (.word (zerosWord rem)))
    (runsIn_pow2WordProg A (zerosWord rem))
  simp only [zerosWord, List.length_replicate, List.append_nil] at hpow
  set e4 : List Val := [.word (zerosWord (2 ^ rem)), .word (zerosWord rem), .word u, .word x, arg]
  have hcnt := runsIn_mkPair (rvp A e4 0 (.word (zerosWord (2 ^ rem))))
    (runsIn_mkPair (rvp A e4 1 (.word (zerosWord rem)))
      (rC A e4 (.rat 0)))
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
    set vAcc := Val.pair (.word v) (.rat (cntAt j : ℚ))
    set s0 : List Val := vAcc :: e4
    have hF := rF A s0 0 vAcc
    simp only [evalPrim, vAcc] at hF
    set s1 : List Val := .word v :: s0
    have hS := rS A s1 1 vAcc
    simp only [evalPrim, vAcc] at hS
    set s2 : List Val := .rat (cntAt j : ℚ) :: s1
    have hout := runsIn_call (runsIn_mkPair (rvp A s2 6 (.word x))
        (rp2 .concatWord (rvp A s2 5 (.word u))
            (rvp A s2 1 (.word v))))
      (by simp only [evalPrim, valToWord]; exact heval v hv_len)
    simp only [evalPrim, valToWord, List.append_nil] at hout
    set s3 : List Val := boolVal (out x (u ++ v)) :: s2
    have hnx := rp .nextW (rvp A s3 2 (.word v))
    have hnextV : nextWord v = natToWord (2 ^ rem - 1 + (j + 1)) := by
      simp only [nextWord, v, wordToNat_natToWord, Nat.add_assoc]
    simp only [evalPrim, valToWord, hnextV] at hnx
    have hcntNext : cntAt (j + 1) = cntAt j + if out x (u ++ v) then 1 else 0 := by
      simp only [cntAt, List.range_succ, List.map_append, List.filter_append, List.length_append,
        List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
      cases out x (u ++ v) <;> simp
    have hszJ := hszCnt j (by omega); have hszJ1 := hszCnt (j + 1) (by omega)
    have hite := runsIn_ite (rvp A s3 0 (boolVal (out x (u ++ v)))) (by
      show RunsIn A s3
        (if valIsTrue (boolVal (out x (u ++ v))) then
          .prim .ratAdd (.mkPair (.var 1) (.constVal (.rat 1))) else .var 1)
        (6 * rem + 40) (.rat (cntAt (j + 1) : ℚ)) []
      cases hb : out x (u ++ v)
      · simp only [valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
        have hEq : cntAt (j + 1) = cntAt j := by rw [hcntNext, hb]; simp
        rw [hEq]
        exact runsIn_mono (rvp A s3 1 (.rat (cntAt j : ℚ))) (by omega)
      · simp only [valIsTrue_boolVal, ↓reduceIte]
        have hEq : (cntAt j : ℚ) + 1 = (cntAt (j + 1) : ℚ) := by
          rw [hcntNext, hb]; simp
        have hadd := rp2 .ratAdd (rvp A s3 1 (.rat (cntAt j : ℚ)))
            (rC A s3 (.rat 1))
        simp only [evalPrim, valToRat, List.append_nil, hEq] at hadd
        refine runsIn_mono hadd ?_
        simp only [primCost, evalPrim, valToRat, valSize, hEq]; omega)
    simp only [List.nil_append] at hite
    have hpair := runsIn_mkPair hnx hite
    have hfull := runsIn_letIn hF (runsIn_letIn hS (runsIn_letIn hout hpair))
    simp only [List.append_nil] at hfull
    refine ⟨_, [], runsIn_mono hfull ?_, rfl, fun _ h => by cases h⟩
    simp only [primCost, evalPrim, valToWord, valSize, List.length_append, hv_len, hnextV, Bstep]
    clear hfull hpair hout hnx hite hS hF hcnt; omega
  have hinit : Val.pair (.word (zerosWord rem)) (.rat 0) =
      Val.pair (.word (natToWord (2 ^ rem - 1 + 0))) (.rat (cntAt 0 : ℚ)) := by
    simp only [Nat.add_zero, cntAt, List.range_zero, List.map_nil, List.filter_nil, List.length_nil,
      Nat.cast_zero, ← wordToNat_zerosWord rem, natToWord_wordToNat]
  rcases runsIn_repeatW
      (fun j acc => acc = .pair (.word (natToWord (2 ^ rem - 1 + j))) (.rat (cntAt j : ℚ)))
      (fun _ => False) hcnt hinit hstep with ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := list_eq_nil_of_forall_false htrF
  subst htr; subst hacc
  simp only [List.nil_append, zerosWord, List.length_replicate] at hrep
  have hsnd := rp .snd hrep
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
    conv_lhs => rw [← this, Nat.mul_add, Nat.mul_comm (2 ^ rem) 4]
  simp only [primCost, evalPrim, valSize, zerosWord, List.length_replicate]
  clear htop hsnd hrep hcnt hstep hx hu hrem hpow; omega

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
  have hlt_iff := zerosWord_lt_iff
  have hcnt := runsIn_mkPair (rp .consFalse (rp .wordLenUnary
      (rvp A ([.word q]) 0 (.word q))))
    (runsIn_mkPair (rC A [.word q] .nil) (rC A [.word q] (.word [])))
  have hzwQ : false :: zerosWord q.length = zerosWord (q.length + 1) := rfl
  simp only [evalPrim, valToWord, List.append_nil, hzwQ] at hcnt
  set Bstep := 100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 120
  let inv : ℕ → Val → Prop := fun j acc =>
    if j + 2 ≤ rt2 then acc = .pair .nil (.word (zerosWord j))
    else acc = .pair (boolVal true) (.word (zerosWord rt2))
  let rcElse : WordProg := .letIn (.prim .snd (.var 0)) (.letIn (.call (.var 0) (unaryPowProg 1 r))
    (.ite (.prim .ltWord (.mkPair (.prim .wordLenUnary (.var 3)) (.var 0)))
      (.mkPair (.constVal (boolVal true)) (.prim .consFalse (.prim .consFalse (.var 1))))
      (.mkPair (.constVal .nil) (.prim .consFalse (.var 1)))))
  have hstep : ∀ j acc, j < (zerosWord (q.length + 1)).length → inv j acc →
      ∃ acc' tr', RunsIn A (acc :: [.word q]) (rootCeilStep r) Bstep acc' tr' ∧
        inv (j + 1) acc' ∧ ∀ y ∈ tr', False := by
    intro j acc hj hinv
    have hjq : j < q.length + 1 := by simpa [zerosWord] using hj
    by_cases hjlt : j + 2 ≤ rt2
    · simp only [inv, hjlt, ↓reduceIte] at hinv; subst hinv
      set vAcc := Val.pair .nil (.word (zerosWord j))
      set s0 : List Val := [vAcc, .word q]
      have hfst := rF A s0 0 vAcc
      simp only [evalPrim, vAcc] at hfst
      have hsnd := rS A s0 0 vAcc
      simp only [evalPrim, vAcc] at hsnd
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
      have hcall := runsIn_call (rvp A s1 0 (.word (zerosWord j))) hrunU'
      simp only [List.append_nil] at hcall
      set s2 : List Val := .word (zerosWord ((j + 2) ^ r)) :: s1
      have hlt := rp .ltWord
        (runsIn_mkPair (rp .wordLenUnary (rvp A s2 3 (.word q)))
          (rvp A s2 0 (.word (zerosWord ((j + 2) ^ r)))))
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

      have hpowJ : (j + 2) ^ r ≤ (rt + 4) ^ (r + 1) :=
        le_trans (Nat.pow_le_pow_left (by omega) r) (Nat.pow_le_pow_right (by omega) (by omega))
      have hpowJ2 : (j + 2) ^ (r + 1) ≤ (rt + 4) ^ (r + 1) := Nat.pow_le_pow_left (by omega) (r + 1)
      have hrtPow : rt + 4 ≤ (rt + 4) ^ (r + 1) := Nat.le_self_pow (by omega) (rt + 4)
      have hBu_le : Bu ≤ 80 * ((r + 1) * (rt + 4) ^ (r + 1)) + 20 := by
        have h1 : (1 + 1) * (40 * (r + 1)) * (j + 2) ^ (r + 1) = 80 * ((r + 1) * (j + 2) ^ (r + 1)) := by
          rw [show (1 + 1) * (40 * (r + 1)) = 80 * (r + 1) from (Nat.mul_assoc 2 40 (r + 1)).symm, Nat.mul_assoc]
        have h2 : 80 * ((r + 1) * (j + 2) ^ (r + 1)) ≤ 80 * ((r + 1) * (rt + 4) ^ (r + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpowJ2)
        omega
      have h1r : (rt + 4) ^ (r + 1) ≤ (r + 1) * (rt + 4) ^ (r + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have h100 : 100 * (r + 1) * (rt + 4) ^ (r + 1) = 100 * ((r + 1) * (rt + 4) ^ (r + 1)) :=
        Nat.mul_assoc 100 (r + 1) _
      by_cases hdone : j + 2 = rt2
      · have hcf1 := rp .consFalse
          (rvp A s2 1 (.word (zerosWord j)))
        have hzw1 : false :: zerosWord j = zerosWord (j + 1) := rfl
        simp only [evalPrim, valToWord, hzw1] at hcf1
        have hcf2 := rp .consFalse hcf1
        have hzw2 : false :: zerosWord (j + 1) = zerosWord (j + 2) := rfl
        simp only [evalPrim, valToWord, hzw2, hdone] at hcf2
        have hpr := runsIn_mkPair (rC A s2 (boolVal true)) hcf2
        simp only [List.nil_append] at hpr
        have hite2 := runsIn_ite (e := .mkPair (.constVal .nil) (.prim .consFalse (.var 1))) hlt (by
          rw [valIsTrue_boolVal, decide_eq_true (hcmp_iff.mpr hdone)]; exact hpr)
        have hlet := runsIn_letIn hsnd (runsIn_letIn hcall hite2)
        have hite := runsIn_ite (t := .var 0) hfst
          (by simp only [valIsTrue, Bool.false_eq_true, ↓reduceIte]; exact hlet)
        simp only [List.nil_append] at hite
        refine ⟨_, [], runsIn_mono hite ?_, by simp only [inv, show ¬ j + 1 + 2 ≤ rt2 by omega, ↓reduceIte],
          fun _ h => by cases h⟩
        simp only [pc_wl, pc_fst, pc_snd, pc_cf, evalPrim, valToWord, valSize, boolVal, ↓reduceIte, zerosWord,
          List.length_cons, List.length_replicate, List.length_nil, Bstep]
        clear hite hlet hite2 hpr hcf2 hcf1 hlt hcall hsnd hfst hcnt; omega
      · have hcf1 := rp .consFalse
          (rvp A s2 1 (.word (zerosWord j)))
        have hzw1 : false :: zerosWord j = zerosWord (j + 1) := rfl
        simp only [evalPrim, valToWord, hzw1] at hcf1
        have hpr := runsIn_mkPair (rC A s2 .nil) hcf1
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
        simp only [pc_wl, pc_fst, pc_snd, pc_cf, evalPrim, valToWord, valSize, zerosWord,
          List.length_cons, List.length_replicate, Bstep]
        clear hite hlet hite2 hpr hcf1 hlt hcall hsnd hfst hcnt; omega
    · simp only [inv, hjlt, ↓reduceIte] at hinv; subst hinv
      set vDone := Val.pair (boolVal true) (.word (zerosWord rt2))
      set s0 : List Val := [vDone, .word q]
      have hfst := rF A s0 0 vDone
      simp only [evalPrim, vDone] at hfst
      have hite := runsIn_ite (e := rcElse) hfst (by
        simp only [valIsTrue_boolVal, ↓reduceIte]; exact rvp A s0 0 vDone)
      simp only [List.nil_append] at hite
      refine ⟨_, [], runsIn_mono hite ?_, by simp only [vDone, inv, show ¬ j + 1 + 2 ≤ rt2 by omega, ↓reduceIte],
        fun _ h => by cases h⟩
      have hpcF : primCost .fst (.pair (boolVal true) (.word (zerosWord rt2))) = 2 := rfl
      rw [hpcF]; dsimp only [Bstep]; omega
  have hinv0 : inv 0 (.pair .nil (.word [])) := by
    simp only [inv, show 0 + 2 ≤ rt2 by omega, ↓reduceIte, zerosWord, List.replicate_zero]
  rcases runsIn_repeatW inv (fun _ => False) hcnt hinv0 hstep with
    ⟨acc, tr, hrep, hacc, htrF⟩
  have htr : tr = [] := list_eq_nil_of_forall_false htrF
  subst htr
  simp only [List.nil_append, zerosWord, List.length_replicate] at hrep hacc
  have hge : ¬ q.length + 1 + 2 ≤ rt2 := by dsimp only [rt2]; omega
  simp only [inv, hge, ↓reduceIte] at hacc; subst hacc
  have hsnd := rp .snd hrep
  simp only [evalPrim] at hsnd
  refine runsIn_mono hsnd ?_
  have h1 : (q.length + 1) * (Bstep + 1) ≤
      (q.length + 1) * (100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140 - 15) :=
    Nat.mul_le_mul_left _ (by dsimp only [Bstep]; omega)
  have h2 : (q.length + 1) * (100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140) =
      (q.length + 1) * (100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140 - 15) + 15 * (q.length + 1) := by
    have : (100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140 - 15) + 15 =
        100 * (r + 1) * (rt + 4) ^ (r + 1) + 10 * q.length + 140 := by omega
    conv_lhs => rw [← this, Nat.mul_add, Nat.mul_comm (q.length + 1) 15]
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
  have hp := runsIn_call (rF A [arg] 0 arg)
    (by simp only [evalPrim, arg]; exact runsIn_parseTagProg A z)
  simp only [List.append_nil] at hp
  set e1 : List Val := [pt, arg]
  have hpow := runsIn_call (rF A e1 1 arg)
    (by simp only [evalPrim, arg]; exact runsIn_pow2WordProg A z)
  simp only [List.append_nil] at hpow
  set e2 : List Val := [.word (zerosWord (2 ^ z.length)), pt, arg]
  have hcode := rF A e2 1 pt
  simp only [evalPrim, pt] at hcode
  have hxR := rp .snd (rp .snd (rS A e2 1 pt))
  simp only [evalPrim, pt] at hxR
  have hrR := rS A e2 2 arg
  simp only [evalPrim, arg] at hrR
  have hsimArg := runsIn_mkPair hcode (runsIn_mkPair (runsIn_mkPair hxR hrR)
    (runsIn_mkPair (rC A e2 .nil) (rvp A e2 0 (.word (zerosWord (2 ^ z.length))))))
  simp only [List.append_nil] at hsimArg
  have hsim := runsIn_simProg hsimArg
  have htblEq : lookupTable (decodeTable .nil) = emptyOracle := by funext w; rfl
  have hres := rp .snd hsim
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
          simp only [valIsTrue, Bool.false_eq_true, ↓reduceIte]; exact rC A e2 .nil)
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
            exact runsIn_mono (rC A e2 .nil) (by simp [valSize])
          · simp only [↓reduceIte]
            exact runsIn_mono (rC A e2 (boolVal true)) (by simp [boolVal, valSize]))
        simp only [List.nil_append] at h1
        refine runsIn_mono h1 ?_
        simp only [primCost, evalPrim, valSize, List.length_replicate]; omega
  have htop := runsIn_letIn hp (runsIn_letIn hpow hite)
  simp only [List.append_nil] at htop
  refine runsIn_mono htop ?_
  simp only [primCost, evalPrim, valSize, arg]; omega

end PNP.AS94PMeasureUnionAndConservationCore
