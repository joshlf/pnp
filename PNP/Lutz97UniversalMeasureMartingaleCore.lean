/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Lutz97MeasureAndDiagonalizationCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Universal and Advice Block-Mixture Martingales for Lutz (1997)

This file develops the exact-integer finite-tail block-mixture martingale engine and proves
the uniform and nonuniform measure-zero theorems for Jack H. Lutz (1997),
*"Observations on Measure and Lowness for `Δ_2^P`"*, *Theory of Computing Systems*
30(4):429–442 (`doi:10.1007/s002240000060`):

1. **Universal Finite-Tail Block-Mixture Martingales (`P`, `Δ_2^P`):**
   - `lutz97_p_has_p_measure_zero` (`μ_p(P) = 0`),
   - `lutz97_p_has_e_measure_zero` (`μ_E(P) = 0`),
   - `lutz97_delta2p_has_delta2p_measure_zero` (`μ_{Δ_2^P}(Δ_2^P) = 0`).
2. **Advice Block-Mixture Martingales (`P/linear(c)`, `P/log`, `P/aB`, `P/poly`):**
   - `InPPolyBound`, `inPPoly_iff_exists_inPPolyBound`,
   - `lutz97_plinear_has_p_measure_zero` (`μ_p(P/linear(c)) = 0`),
   - `lutz97_plog_has_p_measure_zero` (`μ_p(P/log) = 0`),
   - `lutz97_ppoly_bound_has_p2_measure_zero` (`μ_{p_2}(P/aB) = 0`),
   - `lutz97_ppoly_has_e_measure_zero` (`μ_E(P/poly) = 0`).
-/

namespace PNP.Lutz97

/-! ## Section 1: Finite-Tail Dyadic Mixture and Exact-Integer Block Martingales -/

/-- Exact finite-tail dyadic mixture value over a family of delayed martingales `F`:
at prefix `w`, sums `(F e).val w / 2^{e+1}` over `e < Nat.log2 |w| + 1` and adds the
unspent tail `1 / 2^{Nat.log2 |w| + 1}`. -/
def mixMartVal (F : ℕ → Martingale) (w : Word) : ℚ :=
  let K := Nat.log2 w.length + 1
  ((List.range K).map fun e => (F e).val w / ((2 ^ (e + 1) : ℕ) : ℚ)).sum +
    1 / ((2 ^ K : ℕ) : ℚ)

private lemma tail_sum_eq {g : ℕ → ℚ} {a b : ℕ} (hab : a ≤ b)
    (h1 : ∀ e, a ≤ e → e < b → g e = 1) :
    ((List.range b).map fun e => g e / ((2 ^ (e + 1) : ℕ) : ℚ)).sum +
      1 / ((2 ^ b : ℕ) : ℚ) =
    ((List.range a).map fun e => g e / ((2 ^ (e + 1) : ℕ) : ℚ)).sum +
      1 / ((2 ^ a : ℕ) : ℚ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ k ih =>
    have hstep : a + (k + 1) = (a + k) + 1 := by omega
    rw [hstep, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, h1 (a + k) (by omega) (by omega)]
    have h2 : ((2 ^ (a + k) : ℕ) : ℚ) ≠ 0 := by positivity
    have halg : (1 : ℚ) / ((2 ^ (a + k + 1) : ℕ) : ℚ) + 1 / ((2 ^ (a + k + 1) : ℕ) : ℚ) =
        1 / ((2 ^ (a + k) : ℕ) : ℚ) := by
      simp only [Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [h2]; ring
    rw [add_assoc, halg]
    exact ih (fun e he1 he2 => h1 e he1 (by omega))

private lemma list_sum_map_add_rat (l : List ℕ) (f g : ℕ → ℚ) :
    (l.map f).sum + (l.map g).sum = (l.map fun e => f e + g e).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

private lemma list_sum_map_mul_left_rat (l : List ℕ) (c : ℚ) (f : ℕ → ℚ) :
    (l.map fun e => c * f e).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_nonneg_rat (l : List ℕ) (f : ℕ → ℚ) (hf : ∀ e ∈ l, 0 ≤ f e) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := hf a List.mem_cons_self
    have has := ih (fun e he => hf e (List.mem_cons_of_mem a he))
    linarith

private lemma list_mem_le_sum_rat (l : List ℕ) (f : ℕ → ℚ) (hf : ∀ e ∈ l, 0 ≤ f e)
    {x : ℕ} (hx : x ∈ l) : f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsum := list_sum_nonneg_rat as f (fun e he => hf e (List.mem_cons_of_mem a he))
    have ha := hf a List.mem_cons_self
    rcases List.mem_cons.mp hx with rfl | hmem
    · linarith
    · have := ih (fun e he => hf e (List.mem_cons_of_mem a he)) hmem; linarith

private lemma succ_le_two_pow_log2_succ (n : ℕ) : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := by
  by_cases hn : n = 0
  · subst hn; decide
  · have : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self; omega

/-- Finite-tail dyadic mixture martingale over any family `F` delayed until length `2 ^ e`. -/
def mixMart (F : ℕ → Martingale) (hF : ∀ e w, w.length ≤ 2 ^ e → (F e).val w = 1) : Martingale where
  val := mixMartVal F
  nonneg w := by
    unfold mixMartVal
    have h1 : 0 ≤ ((List.range (Nat.log2 w.length + 1)).map fun e =>
        (F e).val w / ((2 ^ (e + 1) : ℕ) : ℚ)).sum :=
      list_sum_nonneg_rat _ _ (fun e _ => div_nonneg ((F e).nonneg w) (by positivity))
    have h2 : (0 : ℚ) ≤ 1 / ((2 ^ (Nat.log2 w.length + 1) : ℕ) : ℚ) := by positivity
    linarith
  fair w := by
    unfold mixMartVal
    set K := Nat.log2 w.length + 1
    set K' := Nat.log2 (w.length + 1) + 1
    have hKK' : K ≤ K' := Nat.add_le_add_right (log2_le_of_le (Nat.le_succ _)) 1
    have htail : ∀ b : Bool,
        ((List.range K').map fun e => (F e).val (w ++ [b]) / ((2 ^ (e + 1) : ℕ) : ℚ)).sum +
          1 / ((2 ^ K' : ℕ) : ℚ) =
        ((List.range K).map fun e => (F e).val (w ++ [b]) / ((2 ^ (e + 1) : ℕ) : ℚ)).sum +
          1 / ((2 ^ K : ℕ) : ℚ) := by
      intro b
      exact tail_sum_eq hKK' (fun e he _ => hF e (w ++ [b]) (by
        simp only [List.length_append, List.length_singleton]
        exact (succ_le_two_pow_log2_succ w.length).trans (Nat.pow_le_pow_right (by decide) he)))
    simp only [List.length_append, List.length_singleton]
    rw [htail false, htail true]
    have hadd := list_sum_map_add_rat (List.range K)
      (fun e => (F e).val (w ++ [false]) / ((2 ^ (e + 1) : ℕ) : ℚ))
      (fun e => (F e).val (w ++ [true]) / ((2 ^ (e + 1) : ℕ) : ℚ))
    have hterm : (List.range K).map (fun e =>
        (F e).val (w ++ [false]) / ((2 ^ (e + 1) : ℕ) : ℚ) +
        (F e).val (w ++ [true]) / ((2 ^ (e + 1) : ℕ) : ℚ)) =
      (List.range K).map (fun e => 2 * ((F e).val w / ((2 ^ (e + 1) : ℕ) : ℚ))) := by
      apply List.map_congr_left; intro e _
      rw [← add_div, (F e).fair w, mul_div_assoc]
    have hmul := list_sum_map_mul_left_rat (List.range K) 2
      (fun e => (F e).val w / ((2 ^ (e + 1) : ℕ) : ℚ))
    have hsum_eq :
        ((List.range K).map fun e => (F e).val (w ++ [false]) / ((2 ^ (e + 1) : ℕ) : ℚ)).sum +
        ((List.range K).map fun e => (F e).val (w ++ [true]) / ((2 ^ (e + 1) : ℕ) : ℚ)).sum =
        2 * ((List.range K).map fun e => (F e).val w / ((2 ^ (e + 1) : ℕ) : ℚ)).sum := by
      rw [hadd, hterm, hmul]
    linarith

/-- Component lower bound for `mixMart`: whenever `e < Nat.log2 w.length + 1`, the mixture
retains at least `(F e).val w / 2^{e+1}`. -/
theorem mixMart_ge_component (F : ℕ → Martingale)
    (hF : ∀ e w, w.length ≤ 2 ^ e → (F e).val w = 1)
    {e : ℕ} {w : Word} (he : e < Nat.log2 w.length + 1) :
    (F e).val w / ((2 ^ (e + 1) : ℕ) : ℚ) ≤ (mixMart F hF).val w := by
  change _ ≤ mixMartVal F w
  unfold mixMartVal
  have h1 : (F e).val w / ((2 ^ (e + 1) : ℕ) : ℚ) ≤
      ((List.range (Nat.log2 w.length + 1)).map fun j =>
        (F j).val w / ((2 ^ (j + 1) : ℕ) : ℚ)).sum :=
    list_mem_le_sum_rat _ _
      (fun j _ => div_nonneg ((F j).nonneg w) (by positivity))
      (List.mem_range.mpr he)
  have h2 : (0 : ℚ) ≤ 1 / ((2 ^ (Nat.log2 w.length + 1) : ℕ) : ℚ) := by positivity
  linarith

/-- Exact-integer betting factor of a partial bit predictor `pred` across length block `m`
(`i ∈ [2^m, 2^{m+1} - 1)`): multiplies by `2` on every match, `0` on mismatch, `1` on abstain. -/
def blockFac (pred : ℕ → Option Bool) (m : ℕ) (w : Word) : ℕ :=
  (List.range (min w.length (2 ^ (m + 1) - 1) - 2 ^ m)).foldl (fun acc j =>
    match pred (2 ^ m + j) with
    | none => acc
    | some b => if w.getD (2 ^ m + j) false = b then 2 * acc else 0) 1

private lemma blockFac_of_le (pred : ℕ → Option Bool) {m : ℕ} {w : Word}
    (h : w.length ≤ 2 ^ m) : blockFac pred m w = 1 := by
  have hsub : min w.length (2 ^ (m + 1) - 1) - 2 ^ m = 0 := by omega
  simp [blockFac, hsub]

private lemma blockFac_le_two_pow (pred : ℕ → Option Bool) (m : ℕ) (w : Word) :
    blockFac pred m w ≤ 2 ^ w.length := by
  unfold blockFac
  have hgen : ∀ k : ℕ, (List.range k).foldl (fun acc j =>
      match pred (2 ^ m + j) with
      | none => acc
      | some b => if w.getD (2 ^ m + j) false = b then 2 * acc else 0) 1 ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
      cases h : pred (2 ^ m + r) with
      | none => dsimp only; omega
      | some b =>
        dsimp only
        by_cases hb : w.getD (2 ^ m + r) false = b
        · simp only [hb, ↓reduceIte]; omega
        · simp only [hb, ↓reduceIte]; exact Nat.zero_le _
  have hle : min w.length (2 ^ (m + 1) - 1) - 2 ^ m ≤ w.length :=
    (Nat.sub_le _ _).trans (Nat.min_le_left _ _)
  exact (hgen _).trans (Nat.pow_le_pow_right (by decide) hle)

private lemma getD_eq_getElem_local {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma getD_append_lt {w v : Word} {i : ℕ} (hi : i < w.length) :
    (w ++ v).getD i false = w.getD i false := by
  rw [getD_eq_getElem_local _ _ _ (by simp; omega), getD_eq_getElem_local _ _ _ hi,
    List.getElem_append_left hi]

private lemma getD_append_singleton_eq (w : Word) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  rw [getD_eq_getElem_local _ _ _ (by simp)]
  simp

private lemma blockFac_fair (pred : ℕ → Option Bool) (m : ℕ) (w : Word) :
    blockFac pred m (w ++ [false]) + blockFac pred m (w ++ [true]) = 2 * blockFac pred m w := by
  by_cases h1 : w.length < 2 ^ m
  · have hle : (w ++ [false]).length ≤ 2 ^ m := by simp; omega
    have hle' : (w ++ [true]).length ≤ 2 ^ m := by simp; omega
    rw [blockFac_of_le pred (Nat.le_of_lt h1), blockFac_of_le pred hle, blockFac_of_le pred hle']
  · by_cases h2 : 2 ^ (m + 1) - 1 ≤ w.length
    · have heq : ∀ b : Bool, blockFac pred m (w ++ [b]) = blockFac pred m w := by
        intro b
        unfold blockFac
        have hmin1 : min (w ++ [b]).length (2 ^ (m + 1) - 1) = 2 ^ (m + 1) - 1 := by simp; omega
        have hmin2 : min w.length (2 ^ (m + 1) - 1) = 2 ^ (m + 1) - 1 := by omega
        rw [hmin1, hmin2]
        have hfold : ∀ k : ℕ, 2 ^ m + k ≤ 2 ^ (m + 1) - 1 →
            (List.range k).foldl (fun acc j =>
              match pred (2 ^ m + j) with
              | none => acc
              | some b' => if (w ++ [b]).getD (2 ^ m + j) false = b' then 2 * acc else 0) 1 =
            (List.range k).foldl (fun acc j =>
              match pred (2 ^ m + j) with
              | none => acc
              | some b' => if w.getD (2 ^ m + j) false = b' then 2 * acc else 0) 1 := by
          intro k hk
          induction k with
          | zero => rfl
          | succ r ih =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
              getD_append_lt (by omega)]
        exact hfold _ (by omega)
      rw [heq false, heq true]; omega
    · have hlt : w.length < 2 ^ (m + 1) - 1 := by omega
      have hge : 2 ^ m ≤ w.length := by omega
      have hstep : ∀ b : Bool, blockFac pred m (w ++ [b]) =
          match pred w.length with
          | none => blockFac pred m w
          | some b' => if b = b' then 2 * blockFac pred m w else 0 := by
        intro b
        unfold blockFac
        have hmin1 : min (w ++ [b]).length (2 ^ (m + 1) - 1) = w.length + 1 := by simp; omega
        have hmin2 : min w.length (2 ^ (m + 1) - 1) = w.length := by omega
        have hsub : w.length + 1 - 2 ^ m = (w.length - 2 ^ m) + 1 := by omega
        rw [hmin1, hmin2, hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hpref : ∀ k : ℕ, 2 ^ m + k ≤ w.length →
            (List.range k).foldl (fun acc j =>
              match pred (2 ^ m + j) with
              | none => acc
              | some b' => if (w ++ [b]).getD (2 ^ m + j) false = b' then 2 * acc else 0) 1 =
            (List.range k).foldl (fun acc j =>
              match pred (2 ^ m + j) with
              | none => acc
              | some b' => if w.getD (2 ^ m + j) false = b' then 2 * acc else 0) 1 := by
          intro k hk
          induction k with
          | zero => rfl
          | succ r ih =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
              getD_append_lt (by omega)]
        rw [hpref (w.length - 2 ^ m) (by omega)]
        have hidx : 2 ^ m + (w.length - 2 ^ m) = w.length := by omega
        rw [hidx, getD_append_singleton_eq]
      rw [hstep false, hstep true]
      cases pred w.length with
      | none => dsimp only; omega
      | some b => cases b <;> simp

private lemma charPrefix_getD_lt (L : Lang) {i n : ℕ} (hi : i < n) :
    (charPrefix L n).getD i false = L (natToWord i) := by
  induction n with
  | zero => cases hi
  | succ k ih =>
    rw [charPrefix]
    by_cases hik : i < k
    · rw [getD_append_lt (by rw [charPrefix_length]; exact hik)]; exact ih hik
    · have heq : i = k := by omega
      subst heq
      have hlen : (charPrefix L i).length = i := charPrefix_length L i
      simp [hlen]

private lemma blockFac_charPrefix_eq (pred : ℕ → Option Bool) (L : Lang) {m : ℕ} (hm : 1 ≤ m)
    (hmatch : ∀ i, 2 ^ m ≤ i → i < 2 ^ (m + 1) - 1 → pred i = some (L (natToWord i))) :
    blockFac pred m (charPrefix L (2 ^ (m + 1) - 1)) = 2 ^ (2 ^ m - 1) := by
  unfold blockFac
  rw [charPrefix_length, min_self]
  have hlen : 2 ^ (m + 1) - 1 - 2 ^ m = 2 ^ m - 1 := by
    have h2 : 2 ≤ 2 ^ m := by
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm; exact this
    rw [Nat.pow_succ]; omega
  rw [hlen]
  have hgen : ∀ k : ℕ, k ≤ 2 ^ m - 1 →
      (List.range k).foldl (fun acc j =>
        match pred (2 ^ m + j) with
        | none => acc
        | some b => if (charPrefix L (2 ^ (m + 1) - 1)).getD (2 ^ m + j) false = b then 2 * acc else 0) 1 =
      2 ^ k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
      have hlt : 2 ^ m + r < 2 ^ (m + 1) - 1 := by omega
      rw [hmatch (2 ^ m + r) (by omega) hlt, charPrefix_getD_lt L hlt]
      simp [Nat.pow_succ, Nat.mul_comm]
  exact hgen (2 ^ m - 1) le_rfl

private lemma sum_two_pow_rev (m : ℕ) :
    ((List.range m).map fun e => 2 ^ (m - 1 - e)).sum + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hsub : k + 1 - 1 - k = 0 := by omega
    rw [hsub, Nat.pow_zero]
    have hshift : (List.range k).map (fun e => 2 ^ (k + 1 - 1 - e)) =
        (List.range k).map (fun e => 2 * 2 ^ (k - 1 - e)) := by
      apply List.map_congr_left; intro e he
      have hlt := List.mem_range.mp he
      have hexp : k + 1 - 1 - e = (k - 1 - e) + 1 := by omega
      rw [hexp, Nat.pow_succ, Nat.mul_comm]
    rw [hshift]
    have hmul : ∀ l : List ℕ, (l.map fun e => 2 * 2 ^ (k - 1 - e)).sum =
        2 * (l.map fun e => 2 ^ (k - 1 - e)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih' => simp only [List.map_cons, List.sum_cons, ih']; ring
    rw [hmul, Nat.pow_succ]; omega

private lemma list_sum_map_add_nat (l : List ℕ) (f g : ℕ → ℕ) :
    (l.map f).sum + (l.map g).sum = (l.map fun e => f e + g e).sum := by
  induction l with | nil => simp | cons a as ih => simp only [List.map_cons, List.sum_cons, ← ih]; omega

private lemma list_sum_map_mul_right_nat (l : List ℕ) (f : ℕ → ℕ) (c : ℕ) :
    (l.map fun e => f e * c).sum = (l.map f).sum * c := by
  induction l with | nil => simp | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_mul_left_nat (l : List ℕ) (c : ℕ) (f : ℕ → ℕ) :
    (l.map fun e => c * f e).sum = c * (l.map f).sum := by
  induction l with | nil => simp | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_mem_le_sum_nat (l : List ℕ) (f : ℕ → ℕ) {x : ℕ} (hx : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

private lemma wordToNat_lt_two_pow_succ_iff' (w : Word) (m : ℕ) :
    wordToNat w < 2 ^ (m + 1) - 1 ↔ w.length ≤ m := by
  have hge : 2 ^ w.length - 1 ≤ wordToNat w := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton u b ih =>
      rw [wordToNat_append_singleton, List.length_append, List.length_singleton, Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ u.length := Nat.one_le_two_pow
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hlt : wordToNat w < 2 ^ (w.length + 1) - 1 := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton u b ih =>
      rw [wordToNat_append_singleton, List.length_append, List.length_singleton, Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ (u.length + 1) := Nat.one_le_two_pow
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  constructor
  · intro h; by_contra hgt
    have hp : 2 ^ (m + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro hle
    have hp : 2 ^ (w.length + 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private lemma length_natToWord_eq_of_range {m i : ℕ} (hm : 1 ≤ m)
    (h1 : 2 ^ m ≤ i) (h2 : i < 2 ^ (m + 1) - 1) : (natToWord i).length = m := by
  have hle : (natToWord i).length ≤ m := by
    rw [← wordToNat_lt_two_pow_succ_iff', wordToNat_natToWord]; exact h2
  have hge : m ≤ (natToWord i).length := by
    by_contra hlt
    have hle' : (natToWord i).length ≤ m - 1 := by omega
    have hlt2 := (wordToNat_lt_two_pow_succ_iff' (natToWord i) (m - 1)).mpr hle'
    rw [wordToNat_natToWord, Nat.sub_add_cancel hm] at hlt2
    omega
  omega

/-- Exact-integer block numerator for universal oracle prediction at block `m`:
averages `blockFac (oraclePred A e) m` across all machine codes `e < m` with dyadic weights. -/
def predBlockNum (A : Oracle) (m : ℕ) (w : Word) : ℕ :=
  ((List.range m).map fun e =>
    blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m w * 2 ^ (m - 1 - e)).sum + 1

/-- Single-block oracle martingale `predBlockMart A m` delayed until prefix length `2 ^ m`. -/
def predBlockMart (A : Oracle) (m : ℕ) : Martingale where
  val w := (predBlockNum A m w : ℚ) / ((2 ^ m : ℕ) : ℚ)
  nonneg w := by positivity
  fair w := by
    have hnum : predBlockNum A m (w ++ [false]) + predBlockNum A m (w ++ [true]) =
        2 * predBlockNum A m w := by
      unfold predBlockNum
      have hadd := list_sum_map_add_nat (List.range m)
        (fun e => blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m (w ++ [false]) *
          2 ^ (m - 1 - e))
        (fun e => blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m (w ++ [true]) *
          2 ^ (m - 1 - e))
      have hterm : (List.range m).map (fun e =>
          blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m (w ++ [false]) *
            2 ^ (m - 1 - e) +
          blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m (w ++ [true]) *
            2 ^ (m - 1 - e)) =
        (List.range m).map (fun e =>
          2 * (blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m w *
            2 ^ (m - 1 - e))) := by
        apply List.map_congr_left; intro e _
        rw [← Nat.add_mul, blockFac_fair]; ring
      have hsum_eq :
          ((List.range m).map fun e =>
            blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m (w ++ [false]) *
              2 ^ (m - 1 - e)).sum +
          ((List.range m).map fun e =>
            blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m (w ++ [true]) *
              2 ^ (m - 1 - e)).sum =
          2 * ((List.range m).map fun e =>
            blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m w *
              2 ^ (m - 1 - e)).sum := by
        rw [hadd, hterm, list_sum_map_mul_left_nat]
      omega
    have hden : ((2 ^ m : ℕ) : ℚ) ≠ 0 := by positivity
    rw [← add_div]
    have hq : (predBlockNum A m (w ++ [false]) : ℚ) + (predBlockNum A m (w ++ [true]) : ℚ) =
        2 * (predBlockNum A m w : ℚ) := by exact_mod_cast hnum
    rw [hq, mul_div_assoc]

private lemma predBlockMart_eq_one_of_le (A : Oracle) (m : ℕ) (w : Word) (h : w.length ≤ 2 ^ m) :
    (predBlockMart A m).val w = 1 := by
  change (predBlockNum A m w : ℚ) / ((2 ^ m : ℕ) : ℚ) = 1
  have hnum : predBlockNum A m w = 2 ^ m := by
    unfold predBlockNum
    have hm : (List.range m).map (fun e =>
        blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m w * 2 ^ (m - 1 - e)) =
      (List.range m).map (fun e => 2 ^ (m - 1 - e)) := by
      apply List.map_congr_left; intro e _
      rw [blockFac_of_le _ h, Nat.one_mul]
    rw [hm]; exact sum_two_pow_rev m
  rw [hnum, div_self (by positivity)]

/-- Universal dyadic block-mixture martingale defeating every language in `P^A`. -/
def predMixMart (A : Oracle) : Martingale :=
  mixMart (predBlockMart A) (predBlockMart_eq_one_of_le A)

/-- Exact-integer numerator of `predMixMart A` over common denominator `2 ^ (2 * (Nat.log2 |w| + 1))`. -/
def predMixNum (A : Oracle) (w : Word) : ℕ :=
  let K := Nat.log2 w.length + 1
  ((List.range K).map fun m => predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))).sum + 2 ^ K

private lemma predMixMart_val_eq_div (A : Oracle) (w : Word) :
    (predMixMart A).val w =
      (predMixNum A w : ℚ) / ((2 ^ (2 * (Nat.log2 w.length + 1)) : ℕ) : ℚ) := by
  change mixMartVal (predBlockMart A) w = _
  unfold mixMartVal predMixNum predBlockMart; dsimp only
  set K := Nat.log2 w.length + 1
  have h2K : ((2 ^ (2 * K) : ℕ) : ℚ) ≠ 0 := by positivity
  have hsum : ((List.range K).map fun m =>
      ((predBlockNum A m w : ℚ) / ((2 ^ m : ℕ) : ℚ)) / ((2 ^ (m + 1) : ℕ) : ℚ)).sum =
      (((List.range K).map fun m => predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))).sum : ℚ) /
        ((2 ^ (2 * K) : ℕ) : ℚ) := by
    have hgen : ∀ l : List ℕ, (∀ m ∈ l, m < K) →
        (l.map fun m =>
          ((predBlockNum A m w : ℚ) / ((2 ^ m : ℕ) : ℚ)) / ((2 ^ (m + 1) : ℕ) : ℚ)).sum =
        ((l.map fun m => predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))).sum : ℚ) /
          ((2 ^ (2 * K) : ℕ) : ℚ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        have ha : a < K := hl a List.mem_cons_self
        have has := ih (fun m hm => hl m (List.mem_cons_of_mem a hm))
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
        rw [has]
        congr 1
        have hpow : 2 ^ (2 * K) = 2 ^ a * 2 ^ (a + 1) * 2 ^ (2 * K - (2 * a + 1)) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have hpow_q : ((2 ^ (2 * K) : ℕ) : ℚ) =
            ((2 ^ a : ℕ) : ℚ) * ((2 ^ (a + 1) : ℕ) : ℚ) *
              ((2 ^ (2 * K - (2 * a + 1)) : ℕ) : ℚ) := by exact_mod_cast hpow
        have h1 : ((2 ^ a : ℕ) : ℚ) ≠ 0 := by positivity
        have h2 : ((2 ^ (a + 1) : ℕ) : ℚ) ≠ 0 := by positivity
        have h3 : ((2 ^ (2 * K - (2 * a + 1)) : ℕ) : ℚ) ≠ 0 := by positivity
        rw [hpow_q, Nat.cast_mul]; field_simp [h1, h2, h3]
    exact hgen (List.range K) (fun m hm => List.mem_range.mp hm)
  rw [hsum, Nat.cast_add, add_div]
  congr 1
  have hpow : 2 ^ (2 * K) = 2 ^ K * 2 ^ K := by rw [← Nat.pow_add]; congr 1; omega
  have hpow_q : ((2 ^ (2 * K) : ℕ) : ℚ) = ((2 ^ K : ℕ) : ℚ) * ((2 ^ K : ℕ) : ℚ) := by
    exact_mod_cast hpow
  have h1 : ((2 ^ K : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hpow_q]; field_simp [h1]

/-- `predMixMart A` succeeds on every language in `InP A`. -/
theorem predMixMart_succeeds_of_inP {A L : Oracle} (hL : InP A L) :
    (predMixMart A).Succeeds L := by
  rcases hL with ⟨P, tB, hP⟩
  set e := encodeProg P
  obtain ⟨m₀, hm₀⟩ := exists_poly_le_two_pow tB
  intro B
  obtain ⟨K, hK⟩ : ∃ K : ℕ, B ≤ (K : ℚ) := by
    refine ⟨B.num.natAbs, ?_⟩
    have hden_pos : (0 : ℚ) < (B.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero B.den_nz)
    have hden_ge1 : (1 : ℚ) ≤ (B.den : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero B.den_nz
    have hnum_le : (B.num : ℚ) ≤ (B.num.natAbs : ℚ) := by
      rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
    have h0 : (0 : ℚ) ≤ (B.num.natAbs : ℚ) := Nat.cast_nonneg _
    calc B = (B.num : ℚ) / (B.den : ℚ) := (Rat.num_div_den B).symm
      _ ≤ (B.num.natAbs : ℚ) := by rw [div_le_iff₀ hden_pos]; nlinarith
  obtain ⟨m₁, hm₁⟩ := exists_poly_le_two_pow ((PolyBound.linear 4).add (PolyBound.const (K + 10)))
  set m := max (max m₀ m₁) (max (e + 1) 4)
  have hm_ge1 : 1 ≤ m := by omega
  have he_lt : e < m := by omega
  have ht_le : tB.eval m ≤ 2 ^ m := hm₀ m (by omega)
  set N := 2 ^ (m + 1) - 1
  have hmatch : ∀ i, 2 ^ m ≤ i → i < N →
      runBool A i (decodeProg e) (natToWord i) = some (L (natToWord i)) := by
    intro i hi1 hi2
    have hlen : (natToWord i).length = m := length_natToWord_eq_of_range hm_ge1 hi1 hi2
    have hr := hP (natToWord i)
    rw [hlen] at hr
    rw [decodeProg_encodeProg]
    exact runBool_mono (ht_le.trans hi1) hr
  have hfac := blockFac_charPrefix_eq (fun i => runBool A i (decodeProg e) (natToWord i)) L hm_ge1 hmatch
  have hnum_ge : 2 ^ (2 ^ m - 1) ≤ predBlockNum A m (charPrefix L N) := by
    unfold predBlockNum
    have hmem := list_mem_le_sum_nat (List.range m)
      (fun j => blockFac (fun i => runBool A i (decodeProg j) (natToWord i)) m (charPrefix L N) *
        2 ^ (m - 1 - j)) (List.mem_range.mpr he_lt)
    have h1 : 1 ≤ 2 ^ (m - 1 - e) := Nat.one_le_two_pow
    have h2 : blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m (charPrefix L N) ≤
        blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m (charPrefix L N) *
          2 ^ (m - 1 - e) := Nat.le_mul_of_pos_right _ h1
    have h3 : blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m (charPrefix L N) ≤
        ((List.range m).map fun j =>
          blockFac (fun i => runBool A i (decodeProg j) (natToWord i)) m (charPrefix L N) *
            2 ^ (m - 1 - j)).sum := h2.trans hmem
    rw [hfac] at h3; omega
  have hmlt : m < Nat.log2 (charPrefix L N).length + 1 := by
    rw [charPrefix_length]
    have h2m : 2 ^ m ≤ N := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      dsimp only [N]; omega
    have hlog := log2_le_of_le h2m
    rw [Nat.log2_two_pow] at hlog; omega
  have hcomp := mixMart_ge_component (predBlockMart A) (predBlockMart_eq_one_of_le A) hmlt
  have hexp_ge : K + 2 * m + 2 ≤ 2 ^ m - 1 := by
    have hq := hm₁ m (by omega)
    have ha := (PolyBound.linear 4).le_add (PolyBound.const (K + 10)) m
    have hl4 : (PolyBound.linear 4).eval m = 4 * (m + 1) := by simp [PolyBound.linear, PolyBound.eval]
    have hc : (PolyBound.const (K + 10)).eval m = K + 10 := by simp [PolyBound.const, PolyBound.eval]
    omega
  have hK2 : K * 2 ^ (2 * m + 1) ≤ 2 ^ (2 ^ m - 1) := by
    have hK_pow : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
    calc K * 2 ^ (2 * m + 1) ≤ 2 ^ K * 2 ^ (2 * m + 1) := Nat.mul_le_mul_right _ hK_pow
      _ = 2 ^ (K + (2 * m + 1)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 ^ m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨N, hK.trans (le_trans ?_ hcomp)⟩
  change (K : ℚ) ≤ ((predBlockNum A m (charPrefix L N) : ℚ) / ((2 ^ m : ℕ) : ℚ)) /
    ((2 ^ (m + 1) : ℕ) : ℚ)
  rw [div_div, ← Nat.cast_mul, ← Nat.pow_add, le_div_iff₀ (by positivity)]
  have hmul_eq : m + (m + 1) = 2 * m + 1 := by omega
  rw [hmul_eq]
  exact_mod_cast (hK2.trans hnum_ge)

/-! ### Generic Clocked Evaluator for `predMixMart` (`P` and `Δ_2^P`) -/

private def simOutToOptBool (v : LutzVal) : Option Bool :=
  match v with
  | .pair (.nat 1) (.bool b) => some b
  | _ => none

private def predFacNextProg (simProg : LutzProg) : LutzProg :=
  let ctx : LutzProg := .prim .fst
  let st : LutzProg := .prim .snd
  let wP : LutzProg := .comp ctx (.prim .fst)
  let esP : LutzProg := .comp ctx (.prim .snd)
  let eP : LutzProg := .comp esP (.prim .fst)
  let startP : LutzProg := .comp esP (.prim .snd)
  let jP : LutzProg := .comp st (.prim .fst)
  let accP : LutzProg := .comp st (.prim .snd)
  let iP : LutzProg := .comp (.mkPair startP jP) (.prim .natAdd)
  let simOut : LutzProg := .comp (.mkPair eP iP) simProg
  let isT : LutzProg := .comp (.mkPair simOut (.constVal (.list [.pair (.nat 1) (.bool true)])))
    (.prim .listMem)
  let isF : LutzProg := .comp (.mkPair simOut (.constVal (.list [.pair (.nat 1) (.bool false)])))
    (.prim .listMem)
  let wBit : LutzProg := .comp (.mkPair wP iP) (.prim .wordGetBit)
  let acc2 : LutzProg := .comp (.mkPair (.constVal (.nat 2)) accP) (.prim .natMul)
  .ite isT (.ite wBit acc2 (.constVal (.nat 0)))
    (.ite isF (.ite wBit (.constVal (.nat 0)) acc2) accP)

private def predFacStepProg (simProg : LutzProg) : LutzProg :=
  let ctx : LutzProg := .prim .fst
  let st : LutzProg := .prim .snd
  let jP : LutzProg := .comp st (.prim .fst)
  let j1 : LutzProg := .comp (.mkPair jP (.constVal (.nat 1))) (.prim .natAdd)
  .mkPair ctx (.mkPair j1 (predFacNextProg simProg))

private def predFacHiProg : LutzProg :=
  let wP : LutzProg := .prim .fst
  let mP : LutzProg := .comp (.prim .snd) (.prim .snd)
  let m1P : LutzProg := .comp (.mkPair mP (.constVal (.nat 1))) (.prim .natAdd)
  let endP : LutzProg := .comp (.mkPair (.comp m1P (.prim .natPow2)) (.constVal (.nat 1)))
    (.prim .natSub)
  let wLenP : LutzProg := .comp wP (.prim .wordLen)
  .ite (.comp (.mkPair wLenP endP) (.prim .natLe)) wLenP endP

private def predFacProg (simProg : LutzProg) : LutzProg :=
  let wP : LutzProg := .prim .fst
  let emP : LutzProg := .prim .snd
  let eP : LutzProg := .comp emP (.prim .fst)
  let mP : LutzProg := .comp emP (.prim .snd)
  let startP : LutzProg := .comp mP (.prim .natPow2)
  let cntP : LutzProg := .comp (.mkPair predFacHiProg startP) (.prim .natSub)
  let init : LutzProg := .mkPair (.mkPair wP (.mkPair eP startP))
    (.mkPair (.constVal (.nat 0)) (.constVal (.nat 1)))
  let wrappedInit : LutzProg := .mkPair cntP init
  let wrappedStep : LutzProg := .mkPair (.prim .fst) (.comp (.prim .snd) (predFacStepProg simProg))
  let fin : LutzProg := .comp wrappedInit (.iter (.prim .fst) wrappedStep)
  .comp (.comp (.comp fin (.prim .snd)) (.prim .snd)) (.prim .snd)

private def predBlockStepProg (simProg : LutzProg) : LutzProg :=
  -- Input state: `((w, m), (e, sum))`
  let ctx : LutzProg := .prim .fst
  let st : LutzProg := .prim .snd
  let wP : LutzProg := .comp ctx (.prim .fst)
  let mP : LutzProg := .comp ctx (.prim .snd)
  let eP : LutzProg := .comp st (.prim .fst)
  let sumP : LutzProg := .comp st (.prim .snd)
  let facP : LutzProg := .comp (.mkPair wP (.mkPair eP mP)) (predFacProg simProg)
  let expP : LutzProg := .comp (.mkPair (.comp (.mkPair mP (.constVal (.nat 1))) (.prim .natSub)) eP)
    (.prim .natSub)
  let wtP : LutzProg := .comp expP (.prim .natPow2)
  let termP : LutzProg := .comp (.mkPair facP wtP) (.prim .natMul)
  let sumNext : LutzProg := .comp (.mkPair sumP termP) (.prim .natAdd)
  let e1 : LutzProg := .comp (.mkPair eP (.constVal (.nat 1))) (.prim .natAdd)
  .mkPair ctx (.mkPair e1 sumNext)

private def predBlockNumProg (simProg : LutzProg) : LutzProg :=
  -- Input: `(w, m)`
  let init : LutzProg := .mkPair .id (.mkPair (.constVal (.nat 0)) (.constVal (.nat 0)))
  let fin : LutzProg := .comp init (.iter (.comp (.prim .fst) (.prim .snd)) (predBlockStepProg simProg))
  let sumP : LutzProg := .comp (.comp fin (.prim .snd)) (.prim .snd)
  .comp (.mkPair sumP (.constVal (.nat 1))) (.prim .natAdd)

private def predMixStepProg (simProg : LutzProg) : LutzProg :=
  -- Input state: `((w, K), (m, sum))`
  let ctx : LutzProg := .prim .fst
  let st : LutzProg := .prim .snd
  let wP : LutzProg := .comp ctx (.prim .fst)
  let kP : LutzProg := .comp ctx (.prim .snd)
  let mP : LutzProg := .comp st (.prim .fst)
  let sumP : LutzProg := .comp st (.prim .snd)
  let bnP : LutzProg := .comp (.mkPair wP mP) (predBlockNumProg simProg)
  let twoK : LutzProg := .comp (.mkPair (.constVal (.nat 2)) kP) (.prim .natMul)
  let twoM1 : LutzProg := .comp (.mkPair (.comp (.mkPair (.constVal (.nat 2)) mP) (.prim .natMul))
    (.constVal (.nat 1))) (.prim .natAdd)
  let shiftP : LutzProg := .comp (.comp (.mkPair twoK twoM1) (.prim .natSub)) (.prim .natPow2)
  let termP : LutzProg := .comp (.mkPair bnP shiftP) (.prim .natMul)
  let sumNext : LutzProg := .comp (.mkPair sumP termP) (.prim .natAdd)
  let m1 : LutzProg := .comp (.mkPair mP (.constVal (.nat 1))) (.prim .natAdd)
  .mkPair ctx (.mkPair m1 sumNext)

private def predMixProg (simProg : LutzProg) : LutzProg :=
  let kP : LutzProg := .comp (.mkPair (.comp (.prim .wordLen) (.prim .natLog2)) (.constVal (.nat 1)))
    (.prim .natAdd)
  let init : LutzProg := .mkPair (.mkPair .id kP) (.mkPair (.constVal (.nat 0)) (.constVal (.nat 0)))
  let fin : LutzProg := .comp init (.iter (.comp (.prim .fst) (.prim .snd)) (predMixStepProg simProg))
  let sumP : LutzProg := .comp (.comp fin (.prim .snd)) (.prim .snd)
  let tailP : LutzProg := .comp kP (.prim .natPow2)
  let numP : LutzProg := .comp (.mkPair sumP tailP) (.prim .natAdd)
  let denP : LutzProg := .comp (.comp (.mkPair (.constVal (.nat 2)) kP) (.prim .natMul)) (.prim .natPow2)
  .comp (.mkPair numP denP) (.prim .ratMk)

private theorem isOracleFree_predMixProg {simProg : LutzProg}
    (h : isOracleFree simProg = true) : isOracleFree (predMixProg simProg) = true := by
  simp [predMixProg, predMixStepProg, predBlockNumProg, predBlockStepProg,
    predFacProg, predFacHiProg, predFacStepProg, predFacNextProg, isOracleFree, h]

private lemma predBlockNum_le (A : Oracle) (m : ℕ) (w : Word) :
    predBlockNum A m w ≤ 2 ^ (m + w.length) := by
  unfold predBlockNum
  have h1 : ((List.range m).map fun e =>
      blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m w * 2 ^ (m - 1 - e)).sum ≤
      ((List.range m).map fun e => 2 ^ w.length * 2 ^ (m - 1 - e)).sum := by
    have hgen : ∀ l : List ℕ, (l.map fun e =>
        blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m w * 2 ^ (m - 1 - e)).sum ≤
        (l.map fun e => 2 ^ w.length * 2 ^ (m - 1 - e)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (blockFac_le_two_pow _ _ _)) ih
    exact hgen (List.range m)
  rw [list_sum_map_mul_left_nat] at h1
  have h2 := sum_two_pow_rev m
  have h3 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  have h4 : 2 ^ w.length * ((List.range m).map fun e => 2 ^ (m - 1 - e)).sum + 1 ≤
      2 ^ w.length * (((List.range m).map fun e => 2 ^ (m - 1 - e)).sum + 1) := by nlinarith
  rw [h2, ← Nat.pow_add, Nat.add_comm w.length m] at h4
  omega

private theorem eval_predFacStepProg {A : Oracle} {simProg : LutzProg} {simB tagB : ℕ}
    (w : Word) {tag : LutzVal} {m : ℕ} {pred : ℕ → Option Bool}
    (htag : valSize tag ≤ tagB)
    (hsim : ∀ i < w.length, ∃ v r,
      evalProg (totalOracle A) simB simProg (.pair tag (.nat i)) = some (.done v, r) ∧
      valSize v ≤ simB + 2 * w.length + tagB + 10 ∧
      simOutToOptBool v = pred i)
    {j acc : ℕ} (hj : 2 ^ m + j < w.length) (hacc : acc ≤ 2 ^ w.length) :
    let i := 2 ^ m + j
    let acc' := match pred i with
      | none => acc | some b => if w.getD i false = b then 2 * acc else 0
    ∃ r, evalProg (totalOracle A) (4 * simB + 40 * tagB + 100 * w.length + 280)
      (predFacStepProg simProg)
      (.pair (.pair (.word w) (.pair tag (.nat (2 ^ m)))) (.pair (.nat j) (.nat acc))) =
      some (.done (.pair (.pair (.word w) (.pair tag (.nat (2 ^ m))))
        (.pair (.nat (j + 1)) (.nat acc'))), r) := by
  dsimp only
  let O := totalOracle A
  set i := 2 ^ m + j
  set acc' := match pred i with
    | none => acc | some b => if w.getD i false = b then 2 * acc else 0
  set ctx : LutzVal := .pair (.word w) (.pair tag (.nat (2 ^ m)))
  set v0 : LutzVal := .pair ctx (.pair (.nat j) (.nat acc))
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2m_lt : 2 ^ m < w.length := by omega
  have hm_lt_w : m < w.length := lt_trans Nat.lt_two_pow_self h2m_lt
  have hlog_2m : Nat.log2 (2 ^ m) ≤ w.length := by rw [Nat.log2_two_pow]; omega
  have hlog_j : Nat.log2 j ≤ w.length := (Nat.log2_le_self _).trans (by omega)
  have hlog_j1 : Nat.log2 (j + 1) ≤ w.length := (Nat.log2_le_self _).trans (by omega)
  have hlog_i : Nat.log2 i ≤ w.length := (Nat.log2_le_self _).trans (by omega)
  have hlog_acc : Nat.log2 acc ≤ w.length := (log2_le_of_le hacc).trans (by rw [Nat.log2_two_pow])
  have hlog_2acc : Nat.log2 (2 * acc) ≤ w.length + 1 := by
    have h1 : 2 * acc ≤ 2 ^ (w.length + 1) := by rw [Nat.pow_succ]; omega
    exact (log2_le_of_le h1).trans (by rw [Nat.log2_two_pow])
  have hl0 : Nat.log2 0 = 0 := by decide
  have hl1 : Nat.log2 1 = 0 := by decide
  have hl2 : Nat.log2 2 = 1 := by decide
  have hlog_acc' : Nat.log2 acc' ≤ w.length + 1 := by
    dsimp only [acc']
    cases pred i with
    | none => dsimp only; omega
    | some b =>
      dsimp only
      by_cases h : w.getD i false = b
      · simp only [h, ↓reduceIte]; omega
      · simp only [h, ↓reduceIte, hl0]; omega
  have hctx := evalProg_prim_spec O .fst v0
  have hst := evalProg_prim_spec O .snd v0
  simp only [evalPrim, v0] at hctx hst
  obtain ⟨rwP, hwP⟩ := evalProg_unPrim_spec (op := .fst) hctx
  obtain ⟨resP, hesP⟩ := evalProg_unPrim_spec (op := .snd) hctx
  simp only [evalPrim, ctx] at hwP hesP
  obtain ⟨reP, heP⟩ := evalProg_unPrim_spec (op := .fst) hesP
  obtain ⟨rstart, hstart⟩ := evalProg_unPrim_spec (op := .snd) hesP
  simp only [evalPrim] at heP hstart
  obtain ⟨rjP, hjP⟩ := evalProg_unPrim_spec (op := .fst) hst
  obtain ⟨raccP, haccP⟩ := evalProg_unPrim_spec (op := .snd) hst
  simp only [evalPrim] at hjP haccP
  obtain ⟨riP, hiP⟩ := evalProg_binPrim_spec (op := .natAdd) hstart hjP
  simp only [evalPrim] at hiP
  obtain ⟨vsim, rsim0, hsim0, hvsim_sz, hsim_spec⟩ := hsim i hj
  obtain ⟨rei, hei⟩ := evalProg_mkPair_spec heP hiP
  obtain ⟨rso, hso⟩ := evalProg_comp_spec hei hsim0
  have hlt_c := evalProg_constVal_spec O (.list [.pair (.nat 1) (.bool true)]) v0
  have hlf_c := evalProg_constVal_spec O (.list [.pair (.nat 1) (.bool false)]) v0
  obtain ⟨risT, hisT⟩ := evalProg_binPrim_spec (op := .listMem) hso hlt_c
  obtain ⟨risF, hisF⟩ := evalProg_binPrim_spec (op := .listMem) hso hlf_c
  simp only [evalPrim, List.mem_singleton] at hisT hisF
  obtain ⟨rwBit, hwBit⟩ := evalProg_binPrim_spec (op := .wordGetBit) hwP hiP
  simp only [evalPrim] at hwBit
  have hc2 := evalProg_constVal_spec O (.nat 2) v0
  have hc0 := evalProg_constVal_spec O (.nat 0) v0
  have hc1 := evalProg_constVal_spec O (.nat 1) v0
  obtain ⟨racc2, hacc2⟩ := evalProg_binPrim_spec (op := .natMul) hc2 haccP
  obtain ⟨rj1, hj1⟩ := evalProg_binPrim_spec (op := .natAdd) hjP hc1
  simp only [evalPrim] at hacc2 hj1
  have hvl5 : valSize (.list [.pair (.nat 1) (.bool true)]) = 5 := by
    simp [valSize, valSize.valSizeList, hl1]
  have hvl5' : valSize (.list [.pair (.nat 1) (.bool false)]) = 5 := by
    simp [valSize, valSize.valSizeList, hl1]
  have hval_ctx : valSize ctx ≤ 2 * w.length + tagB + 10 := by
    simp only [ctx, valSize]; omega
  let wBitP : LutzProg := .comp (.mkPair (.comp (.prim .fst) (.prim .fst))
    (.comp (.mkPair (.comp (.comp (.prim .fst) (.prim .snd)) (.prim .snd))
      (.comp (.prim .snd) (.prim .fst))) (.prim .natAdd))) (.prim .wordGetBit)
  let acc2P : LutzProg := .comp (.mkPair (.constVal (.nat 2)) (.comp (.prim .snd) (.prim .snd)))
    (.prim .natMul)
  let brT : LutzProg := .ite wBitP acc2P (.constVal (.nat 0))
  let isFP : LutzProg := .comp (.mkPair (.comp (.mkPair (.comp (.comp (.prim .fst) (.prim .snd))
    (.prim .fst)) (.comp (.mkPair (.comp (.comp (.prim .fst) (.prim .snd)) (.prim .snd))
      (.comp (.prim .snd) (.prim .fst))) (.prim .natAdd))) simProg)
    (.constVal (.list [.pair (.nat 1) (.bool false)]))) (.prim .listMem)
  let brF_inner : LutzProg := .ite wBitP (.constVal (.nat 0)) acc2P
  let brF : LutzProg := .ite isFP brF_inner (.comp (.prim .snd) (.prim .snd))
  have hnext : ∃ r, evalProg O (4 * simB + 30 * tagB + 80 * w.length + 220)
      (predFacNextProg simProg) v0 = some (.done (.nat acc'), r) := by
    by_cases hT : vsim = .pair (.nat 1) (.bool true)
    · have hrun : pred i = some true := by
        rw [← hsim_spec, hT]; rfl
      simp only [hT, decide_true] at hisT
      cases hwb : w.getD i false with
      | true =>
        dsimp only [i] at hwb; rw [hwb] at hwBit
        have ha' : acc' = 2 * acc := by dsimp only [acc']; rw [hrun]; dsimp only [i]; rw [hwb]; rfl
        rw [ha']
        obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.nat 0)) hwBit hacc2
        obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := brF) hisT hi1
        exact ⟨_, by
          dsimp only [predFacNextProg]
          exact evalProg_mono (g₂ := 4 * simB + 30 * tagB + 80 * w.length + 220) (by
            dsimp only [i] at hlog_i
            try rw [hvl5]
            simp only [valSize] at hval_ctx ⊢; simp only [hl1, hl2]; omega) hi2⟩
      | false =>
        dsimp only [i] at hwb; rw [hwb] at hwBit
        have ha' : acc' = 0 := by dsimp only [acc']; rw [hrun]; dsimp only [i]; rw [hwb]; rfl
        rw [ha']
        obtain ⟨ri1, hi1⟩ := evalProg_ite_false_spec (T := acc2P) hwBit hc0
        obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := brF) hisT hi1
        exact ⟨_, by
          dsimp only [predFacNextProg]
          exact evalProg_mono (g₂ := 4 * simB + 30 * tagB + 80 * w.length + 220) (by
            dsimp only [i] at hlog_i
            try rw [hvl5]
            simp only [valSize] at hval_ctx ⊢; simp only [hl0, hl1]; omega) hi2⟩
    · simp only [hT, decide_false] at hisT
      by_cases hF : vsim = .pair (.nat 1) (.bool false)
      · have hrun : pred i = some false := by
          rw [← hsim_spec, hF]; rfl
        simp only [hF, decide_true] at hisF
        cases hwb : w.getD i false with
        | true =>
          dsimp only [i] at hwb; rw [hwb] at hwBit
          have ha' : acc' = 0 := by dsimp only [acc']; rw [hrun]; dsimp only [i]; rw [hwb]; rfl
          rw [ha']
          obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := acc2P) hwBit hc0
          obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .comp (.prim .snd) (.prim .snd)) hisF hi1
          obtain ⟨ri3, hi3⟩ := evalProg_ite_false_spec (T := brT) hisT hi2
          exact ⟨_, by
            dsimp only [predFacNextProg]
            exact evalProg_mono (g₂ := 4 * simB + 30 * tagB + 80 * w.length + 220) (by
              dsimp only [i] at hlog_i
              try rw [hvl5]; try rw [hvl5']
              simp only [valSize] at hval_ctx ⊢; simp only [hl0, hl1]; omega) hi3⟩
        | false =>
          dsimp only [i] at hwb; rw [hwb] at hwBit
          have ha' : acc' = 2 * acc := by dsimp only [acc']; rw [hrun]; dsimp only [i]; rw [hwb]; rfl
          rw [ha']
          obtain ⟨ri1, hi1⟩ := evalProg_ite_false_spec (T := .constVal (.nat 0)) hwBit hacc2
          obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .comp (.prim .snd) (.prim .snd)) hisF hi1
          obtain ⟨ri3, hi3⟩ := evalProg_ite_false_spec (T := brT) hisT hi2
          exact ⟨_, by
            dsimp only [predFacNextProg]
            exact evalProg_mono (g₂ := 4 * simB + 30 * tagB + 80 * w.length + 220) (by
              dsimp only [i] at hlog_i
              try rw [hvl5]; try rw [hvl5']
              simp only [valSize] at hval_ctx ⊢; simp only [hl1, hl2]; omega) hi3⟩
      · have hrun : pred i = none := by
          rw [← hsim_spec]; unfold simOutToOptBool
          cases vsim with
          | pair a b =>
            cases a with
            | nat k =>
              cases k with
              | zero => rfl
              | succ k' =>
                cases k' with
                | zero =>
                  cases b with
                  | bool bb => cases bb with | true => exact absurd rfl hT | false => exact absurd rfl hF
                  | _ => rfl
                | succ _ => rfl
            | _ => rfl
          | _ => rfl
        simp only [hF, decide_false] at hisF
        have ha' : acc' = acc := by dsimp only [acc']; rw [hrun]
        rw [ha']
        obtain ⟨ri2, hi2⟩ := evalProg_ite_false_spec (T := brF_inner) hisF haccP
        obtain ⟨ri3, hi3⟩ := evalProg_ite_false_spec (T := brT) hisT hi2
        exact ⟨_, by
          dsimp only [predFacNextProg]
          exact evalProg_mono (g₂ := 4 * simB + 30 * tagB + 80 * w.length + 220) (by
            dsimp only [i] at hlog_i
            try rw [hvl5]; try rw [hvl5']
            simp only [ctx, valSize] at hval_ctx ⊢; omega) hi3⟩
  obtain ⟨rn, hn⟩ := hnext
  obtain ⟨rp1, hp1⟩ := evalProg_mkPair_spec hj1 hn
  obtain ⟨rp2, hp2⟩ := evalProg_mkPair_spec hctx hp1
  exact ⟨_, by
    dsimp only [predFacStepProg]
    exact evalProg_mono (g₂ := 4 * simB + 40 * tagB + 100 * w.length + 280) (by
      simp only [ctx, valSize] at hval_ctx ⊢; simp only [hl1]; omega) hp2⟩

private theorem eval_predFacProg {A : Oracle} {simProg : LutzProg} {simB tagB : ℕ}
    (w : Word) {tag : LutzVal} {m : ℕ} {pred : ℕ → Option Bool}
    (hm : m ≤ Nat.log2 w.length + 1) (htag : valSize tag ≤ tagB)
    (hsim : ∀ i < w.length, ∃ v r,
      evalProg (totalOracle A) simB simProg (.pair tag (.nat i)) = some (.done v, r) ∧
      valSize v ≤ simB + 2 * w.length + tagB + 10 ∧
      simOutToOptBool v = pred i) :
    ∃ r, evalProg (totalOracle A) ((w.length + 1) * (4 * simB + 80 * tagB + 240 * w.length + 520))
      (predFacProg simProg) (.pair (.word w) (.pair tag (.nat m))) =
      some (.done (.nat (blockFac pred m w)), r) := by
  let O := totalOracle A
  set v0 : LutzVal := .pair (.word w) (.pair tag (.nat m))
  set hi := min w.length (2 ^ (m + 1) - 1)
  set cnt := hi - 2 ^ m
  have hhi_le : hi ≤ w.length := Nat.min_le_left _ _
  have hlogw : Nat.log2 w.length ≤ w.length := Nat.log2_le_self _
  have hm_le : m ≤ w.length + 1 := by omega
  have hlogm : Nat.log2 m ≤ w.length + 1 := (Nat.log2_le_self _).trans hm_le
  have hlogm1 : Nat.log2 (m + 1) ≤ w.length + 2 := (Nat.log2_le_self _).trans (by omega)
  have hlog2m : Nat.log2 (2 ^ m) = m := Nat.log2_two_pow
  have hlog2m1 : Nat.log2 (2 ^ (m + 1)) = m + 1 := Nat.log2_two_pow
  have hlogend : Nat.log2 (2 ^ (m + 1) - 1) ≤ m + 1 :=
    (log2_le_of_le (Nat.sub_le _ _)).trans (by rw [Nat.log2_two_pow])
  have hloghi : Nat.log2 hi ≤ w.length := (Nat.log2_le_self _).trans hhi_le
  have hcnt_le : cnt ≤ w.length := (Nat.sub_le hi (2 ^ m)).trans hhi_le
  have hlogcnt : Nat.log2 cnt ≤ w.length := (Nat.log2_le_self _).trans hcnt_le
  have hl0 : Nat.log2 0 = 0 := by decide
  have hl1 : Nat.log2 1 = 0 := by decide
  have hw := evalProg_prim_spec O .fst v0
  have hem := evalProg_prim_spec O .snd v0
  simp only [evalPrim, v0] at hw hem
  obtain ⟨re, heP⟩ := evalProg_unPrim_spec (op := .fst) hem
  obtain ⟨rm, hmP⟩ := evalProg_unPrim_spec (op := .snd) hem
  simp only [evalPrim] at heP hmP
  obtain ⟨rst, hst⟩ := evalProg_unPrim_spec (op := .natPow2) hmP
  simp only [evalPrim] at hst
  have hc1 := evalProg_constVal_spec O (.nat 1) v0
  have hc0 := evalProg_constVal_spec O (.nat 0) v0
  obtain ⟨rm1, hm1⟩ := evalProg_binPrim_spec (op := .natAdd) hmP hc1
  simp only [evalPrim] at hm1
  obtain ⟨r2m1, h2m1⟩ := evalProg_unPrim_spec (op := .natPow2) hm1
  simp only [evalPrim] at h2m1
  obtain ⟨rend, hend⟩ := evalProg_binPrim_spec (op := .natSub) h2m1 hc1
  simp only [evalPrim] at hend
  obtain ⟨rwl, hwl⟩ := evalProg_unPrim_spec (op := .wordLen) hw
  simp only [evalPrim] at hwl
  obtain ⟨rle, hle⟩ := evalProg_binPrim_spec (op := .natLe) hwl hend
  simp only [evalPrim] at hle
  have hhi : ∃ r, evalProg O (60 * w.length + 25 * tagB + 160) predFacHiProg v0 =
      some (.done (.nat hi), r) := by
    let endP : LutzProg := .comp (.mkPair (.comp (.comp (.mkPair (.comp (.prim .snd) (.prim .snd))
      (.constVal (.nat 1))) (.prim .natAdd)) (.prim .natPow2)) (.constVal (.nat 1))) (.prim .natSub)
    let wLenP : LutzProg := .comp (.prim .fst) (.prim .wordLen)
    by_cases h : w.length ≤ 2 ^ (m + 1) - 1
    · simp only [h, decide_true] at hle
      have hmin : hi = w.length := min_eq_left h
      rw [hmin]
      obtain ⟨ri, hi'⟩ := evalProg_ite_true_spec (F := endP) hle hwl
      exact ⟨_, by
        dsimp only [predFacHiProg]
        exact evalProg_mono (g₂ := 60 * w.length + 25 * tagB + 160) (by
          simp only [valSize, hlog2m1, hl1]; omega) hi'⟩
    · simp only [h, decide_false] at hle
      have hmin : hi = 2 ^ (m + 1) - 1 := min_eq_right (by omega)
      rw [hmin]
      obtain ⟨ri, hi'⟩ := evalProg_ite_false_spec (T := wLenP) hle hend
      exact ⟨_, by
        dsimp only [predFacHiProg]
        exact evalProg_mono (g₂ := 60 * w.length + 25 * tagB + 160) (by
          simp only [valSize, hlog2m1, hl1]; omega) hi'⟩
  obtain ⟨rhi, hhi'⟩ := hhi
  obtain ⟨rcnt, hcnt⟩ := evalProg_binPrim_spec (op := .natSub) hhi' hst
  simp only [evalPrim] at hcnt
  obtain ⟨rem', hem'⟩ := evalProg_mkPair_spec heP hst
  obtain ⟨rctx, hctx⟩ := evalProg_mkPair_spec hw hem'
  obtain ⟨r01, h01⟩ := evalProg_mkPair_spec hc0 hc1
  obtain ⟨rinit, hinit⟩ := evalProg_mkPair_spec hctx h01
  obtain ⟨rwi, hwi⟩ := evalProg_mkPair_spec hcnt hinit
  let accAt : ℕ → ℕ := fun k =>
    (List.range k).foldl (fun acc j =>
      match pred (2 ^ m + j) with
      | none => acc | some b => if w.getD (2 ^ m + j) false = b then 2 * acc else 0) 1
  have haccAt_le : ∀ k, accAt k ≤ 2 ^ k := by
    intro k; induction k with
    | zero => simp [accAt]
    | succ r ih =>
      dsimp only [accAt] at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
      cases pred (2 ^ m + r) with
      | none => dsimp only; omega
      | some b =>
        dsimp only
        by_cases h : w.getD (2 ^ m + r) false = b
        · simp only [h, ↓reduceIte]; omega
        · simp only [h, ↓reduceIte]; exact Nat.zero_le _
  let stepW : LutzProg := .mkPair (.prim .fst) (.comp (.prim .snd) (predFacStepProg simProg))
  let stAt : ℕ → LutzVal := fun k =>
    .pair (.nat cnt) (.pair (.pair (.word w) (.pair tag (.nat (2 ^ m))))
      (.pair (.nat k) (.nat (accAt k))))
  have hstep : ∀ k < cnt, ∃ r, evalProg O (4 * simB + 50 * tagB + 120 * w.length + 320) stepW (stAt k) =
      some (.done (stAt (k + 1)), r) := by
    intro k hk
    have hkj : 2 ^ m + k < w.length := by omega
    have hacc_le : accAt k ≤ 2 ^ w.length :=
      (haccAt_le k).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h1 := evalProg_prim_spec O .fst (stAt k)
    have h2 := evalProg_prim_spec O .snd (stAt k)
    simp only [evalPrim, stAt] at h1 h2
    obtain ⟨rs, hs⟩ := eval_predFacStepProg w htag hsim hkj hacc_le
    have hacc_succ : accAt (k + 1) = match pred (2 ^ m + k) with
        | none => accAt k | some b => if w.getD (2 ^ m + k) false = b then 2 * accAt k else 0 := by
      dsimp only [accAt]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← hacc_succ] at hs
    obtain ⟨rc, hc⟩ := evalProg_comp_spec h2 hs
    obtain ⟨rmk, hmk⟩ := evalProg_mkPair_spec h1 hc
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hlogk : Nat.log2 k ≤ w.length := (Nat.log2_le_self _).trans (by omega)
    have hlogk1 : Nat.log2 (k + 1) ≤ w.length := (Nat.log2_le_self _).trans (by omega)
    have hlogak : Nat.log2 (accAt k) ≤ w.length :=
      (log2_le_of_le hacc_le).trans (by rw [Nat.log2_two_pow])
    have hk1_le : k + 1 ≤ w.length := by omega
    have hacc1_le : accAt (k + 1) ≤ 2 ^ w.length :=
      (haccAt_le (k + 1)).trans (Nat.pow_le_pow_right (by decide) hk1_le)
    have hlogak1 : Nat.log2 (accAt (k + 1)) ≤ w.length :=
      (log2_le_of_le hacc1_le).trans (by rw [Nat.log2_two_pow])
    exact ⟨_, evalProg_mono (g₂ := 4 * simB + 50 * tagB + 120 * w.length + 320) (by
      simp only [valSize, hlog2m]; omega) hmk⟩
  obtain ⟨rit, hit⟩ := evalIter_run_of_step stAt cnt hstep
  have hfst0 := evalProg_prim_spec O .fst (stAt 0)
  simp only [evalPrim] at hfst0
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hfst0 hit
  change evalProg O _ _ (.pair (.nat cnt) (.pair (.pair (.word w) (.pair tag (.nat (2 ^ m))))
    (.pair (.nat 0) (.nat 1)))) = _ at hloop
  obtain ⟨rfin, hfin⟩ := evalProg_comp_spec hwi hloop
  obtain ⟨rs1, hs1⟩ := evalProg_unPrim_spec (op := .snd) hfin
  obtain ⟨rs2, hs2⟩ := evalProg_unPrim_spec (op := .snd) hs1
  obtain ⟨rs3, hs3⟩ := evalProg_unPrim_spec (op := .snd) hs2
  simp only [evalPrim, stAt] at hs1 hs2 hs3
  have hmul : cnt * (4 * simB + 50 * tagB + 120 * w.length + 320 + 1) ≤
      w.length * (4 * simB + 50 * tagB + 120 * w.length + 330) := Nat.mul_le_mul hcnt_le (by omega)
  have hlog_res : Nat.log2 (accAt cnt) ≤ w.length :=
    (log2_le_of_le ((haccAt_le cnt).trans (Nat.pow_le_pow_right (by decide) hcnt_le))).trans
      (by rw [Nat.log2_two_pow])
  have htot : w.length * (4 * simB + 50 * tagB + 120 * w.length + 330) +
      200 * w.length + 60 * tagB + 480 ≤
      (w.length + 1) * (4 * simB + 80 * tagB + 240 * w.length + 520) := by nlinarith
  have hv0 : valSize v0 ≤ 2 * w.length + tagB + 10 := by dsimp only [v0, valSize]; omega
  have hlog_sub : Nat.log2 (hi - 2 ^ m) ≤ w.length := hlogcnt
  exact ⟨_, by
    dsimp only [predFacProg]
    exact evalProg_mono (g₂ := (w.length + 1) * (4 * simB + 80 * tagB + 240 * w.length + 520)) (by
      simp only [valSize, hlog2m, hl0, hl1]; omega) hs3⟩

private theorem eval_predBlockNumProg {A : Oracle} {simProg : LutzProg} {simB : ℕ}
    (w : Word) {m : ℕ} (hm : m ≤ Nat.log2 w.length + 1)
    (hsim : ∀ e < m, ∀ i < w.length, ∃ v r,
      evalProg (totalOracle A) simB simProg (.pair (.nat e) (.nat i)) = some (.done v, r) ∧
      valSize v ≤ simB + 2 * w.length + 10 ∧
      simOutToOptBool v = runBool A i (decodeProg e) (natToWord i)) :
    ∃ r, evalProg (totalOracle A)
      ((m + 1) * ((w.length + 1) * (4 * simB + 320 * w.length + 600) + 120 * w.length + 280))
      (predBlockNumProg simProg) (.pair (.word w) (.nat m)) =
      some (.done (.nat (predBlockNum A m w)), r) := by
  let O := totalOracle A
  set v0 : LutzVal := .pair (.word w) (.nat m)
  set facB := (w.length + 1) * (4 * simB + 320 * w.length + 600)
  have hm_le : m ≤ w.length + 1 := by
    have := Nat.log2_le_self w.length; omega
  have hlogm : Nat.log2 m ≤ w.length + 1 := (Nat.log2_le_self _).trans hm_le
  have hl0 : Nat.log2 0 = 0 := by decide
  have hl1 : Nat.log2 1 = 0 := by decide
  let sumAt : ℕ → ℕ := fun k =>
    ((List.range k).map fun e =>
      blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m w * 2 ^ (m - 1 - e)).sum
  have hsumAt_le : ∀ k ≤ m, sumAt k ≤ 2 ^ (m + w.length) := by
    intro k hk
    have h1 : sumAt k ≤ predBlockNum A m w := by
      unfold predBlockNum; dsimp only [sumAt]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      exact Nat.le_add_right_of_le (by
        rw [hd, List.range_add, List.map_append, List.sum_append]; exact Nat.le_add_right _ _)
    exact h1.trans (predBlockNum_le A m w)
  let stAt : ℕ → LutzVal := fun k => .pair (.pair (.word w) (.nat m)) (.pair (.nat k) (.nat (sumAt k)))
  have hstep : ∀ k < m, ∃ r, evalProg O (facB + 100 * w.length + 240)
      (predBlockStepProg simProg) (stAt k) = some (.done (stAt (k + 1)), r) := by
    intro k hk
    have hctx := evalProg_prim_spec O .fst (stAt k)
    have hst := evalProg_prim_spec O .snd (stAt k)
    simp only [evalPrim, stAt] at hctx hst
    obtain ⟨rwP, hwP⟩ := evalProg_unPrim_spec (op := .fst) hctx
    obtain ⟨rmP, hmP⟩ := evalProg_unPrim_spec (op := .snd) hctx
    obtain ⟨rkP, hkP⟩ := evalProg_unPrim_spec (op := .fst) hst
    obtain ⟨rsmP, hsmP⟩ := evalProg_unPrim_spec (op := .snd) hst
    simp only [evalPrim] at hwP hmP hkP hsmP
    obtain ⟨rkm, hkm⟩ := evalProg_mkPair_spec hkP hmP
    obtain ⟨rwkm, hwkm⟩ := evalProg_mkPair_spec hwP hkm
    have htag_k : valSize (.nat k) ≤ w.length + 1 := by
      have : Nat.log2 k ≤ w.length := (Nat.log2_le_self _).trans (by omega)
      simp only [valSize]; omega
    obtain ⟨rfac0, hfac0⟩ := eval_predFacProg w hm htag_k (fun i hi => by
      obtain ⟨v, r, hv1, hv2, hv3⟩ := hsim k hk i hi
      exact ⟨v, r, hv1, by omega, hv3⟩)
    have hfac0' := evalProg_mono (g₂ := facB) (by
      dsimp only [facB]; exact Nat.mul_le_mul_left _ (by omega)) hfac0
    obtain ⟨rfac, hfac⟩ := evalProg_comp_spec hwkm hfac0'
    have hc1 := evalProg_constVal_spec O (.nat 1) (stAt k)
    obtain ⟨rm1, hm1⟩ := evalProg_binPrim_spec (op := .natSub) hmP hc1
    simp only [evalPrim] at hm1
    obtain ⟨rexp, hexp⟩ := evalProg_binPrim_spec (op := .natSub) hm1 hkP
    simp only [evalPrim] at hexp
    obtain ⟨rwt, hwt⟩ := evalProg_unPrim_spec (op := .natPow2) hexp
    simp only [evalPrim] at hwt
    obtain ⟨rterm, hterm⟩ := evalProg_binPrim_spec (op := .natMul) hfac hwt
    simp only [evalPrim] at hterm
    obtain ⟨rsum', hsum'⟩ := evalProg_binPrim_spec (op := .natAdd) hsmP hterm
    simp only [evalPrim] at hsum'
    obtain ⟨rk1, hk1⟩ := evalProg_binPrim_spec (op := .natAdd) hkP hc1
    simp only [evalPrim] at hk1
    obtain ⟨rp1, hp1⟩ := evalProg_mkPair_spec hk1 hsum'
    obtain ⟨rp2, hp2⟩ := evalProg_mkPair_spec hctx hp1
    have hsum_succ : sumAt (k + 1) = sumAt k +
        blockFac (fun i => runBool A i (decodeProg k) (natToWord i)) m w * 2 ^ (m - 1 - k) := by
      dsimp only [sumAt]; rw [List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    rw [← hsum_succ] at hp2
    have hlogk : Nat.log2 k ≤ w.length := (Nat.log2_le_self _).trans (by omega)
    have hlogk1 : Nat.log2 (k + 1) ≤ w.length + 1 := (Nat.log2_le_self _).trans (by omega)
    have hlogm1 : Nat.log2 (m - 1) ≤ w.length + 1 := (Nat.log2_le_self _).trans (by omega)
    have hlogexp : Nat.log2 (m - 1 - k) ≤ w.length + 1 := (Nat.log2_le_self _).trans (by omega)
    have hlogwt : Nat.log2 (2 ^ (m - 1 - k)) = m - 1 - k := Nat.log2_two_pow
    have hlogfac : Nat.log2 (blockFac (fun i => runBool A i (decodeProg k) (natToWord i)) m w) ≤
        w.length := (log2_le_of_le (blockFac_le_two_pow _ _ _)).trans (by rw [Nat.log2_two_pow])
    have hlogterm : Nat.log2 (blockFac (fun i => runBool A i (decodeProg k) (natToWord i)) m w *
        2 ^ (m - 1 - k)) ≤ 2 * w.length + 1 := by
      have h1 : blockFac (fun i => runBool A i (decodeProg k) (natToWord i)) m w * 2 ^ (m - 1 - k) ≤
          2 ^ (w.length + (m - 1 - k)) := by
        rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (blockFac_le_two_pow _ _ _)
      exact (log2_le_of_le h1).trans (by rw [Nat.log2_two_pow]; omega)
    have hlogsk : Nat.log2 (sumAt k) ≤ 2 * w.length + 1 :=
      (log2_le_of_le (hsumAt_le k (by omega))).trans (by rw [Nat.log2_two_pow]; omega)
    have hlogsk1 : Nat.log2 (sumAt (k + 1)) ≤ 2 * w.length + 1 :=
      (log2_le_of_le (hsumAt_le (k + 1) (by omega))).trans (by rw [Nat.log2_two_pow]; omega)
    exact ⟨_, by
      dsimp only [predBlockStepProg]
      exact evalProg_mono (g₂ := facB + 100 * w.length + 240) (by
        simp only [valSize, hlogwt, hl1]; omega) hp2⟩
  have hid := evalProg_id_spec O v0
  have hc0 := evalProg_constVal_spec O (.nat 0) v0
  have hc1 := evalProg_constVal_spec O (.nat 1) v0
  obtain ⟨r00, h00⟩ := evalProg_mkPair_spec hc0 hc0
  obtain ⟨rinit, hinit⟩ := evalProg_mkPair_spec hid h00
  have hfst0 := evalProg_prim_spec O .fst (stAt 0)
  simp only [evalPrim] at hfst0
  obtain ⟨rm0, hm0⟩ := evalProg_unPrim_spec (op := .snd) hfst0
  simp only [evalPrim] at hm0
  obtain ⟨rit, hit⟩ := evalIter_run_of_step stAt m hstep
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hm0 hit
  change evalProg O _ _ (.pair v0 (.pair (.nat 0) (.nat 0))) = _ at hloop
  obtain ⟨rfin, hfin⟩ := evalProg_comp_spec hinit hloop
  obtain ⟨rs1, hs1⟩ := evalProg_unPrim_spec (op := .snd) hfin
  obtain ⟨rs2, hs2⟩ := evalProg_unPrim_spec (op := .snd) hs1
  simp only [evalPrim, stAt] at hs1 hs2
  obtain ⟨radd, hadd⟩ := evalProg_binPrim_spec (op := .natAdd) hs2 hc1
  simp only [evalPrim] at hadd
  have hlogsm : Nat.log2 (sumAt m) ≤ 2 * w.length + 1 :=
    (log2_le_of_le (hsumAt_le m le_rfl)).trans (by rw [Nat.log2_two_pow]; omega)
  have hlogbn : Nat.log2 (sumAt m + 1) ≤ 2 * w.length + 2 := by
    have : sumAt m + 1 ≤ 2 ^ (m + w.length) := predBlockNum_le A m w
    exact (log2_le_of_le this).trans (by rw [Nat.log2_two_pow]; omega)
  have htot : m * (facB + 100 * w.length + 240 + 1) + 80 * w.length + 200 ≤
      (m + 1) * (facB + 120 * w.length + 280) := by nlinarith
  have hv0 : valSize v0 ≤ 2 * w.length + 6 := by dsimp only [v0, valSize]; omega
  exact ⟨_, by
    dsimp only [predBlockNumProg]
    exact evalProg_mono (g₂ := (m + 1) * (facB + 120 * w.length + 280)) (by
      simp only [valSize, hl0, hl1]; omega) hadd⟩

private lemma predMixNum_le (A : Oracle) (w : Word) :
    predMixNum A w ≤ 2 ^ (w.length + 3 * (Nat.log2 w.length + 1) + 2) := by
  unfold predMixNum
  set K := Nat.log2 w.length + 1
  have hterm : ∀ m < K, predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1)) ≤
      2 ^ (w.length + 2 * K) := by
    intro m hm
    calc predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))
        ≤ 2 ^ (m + w.length) * 2 ^ (2 * K - (2 * m + 1)) :=
          Nat.mul_le_mul_right _ (predBlockNum_le A m w)
      _ = 2 ^ (m + w.length + (2 * K - (2 * m + 1))) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (w.length + 2 * K) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : ((List.range K).map fun m => predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))).sum ≤
      K * 2 ^ (w.length + 2 * K) := by
    have hgen : ∀ k ≤ K, ((List.range k).map fun m =>
        predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))).sum ≤ k * 2 ^ (w.length + 2 * K) := by
      intro k hk
      induction k with
      | zero => simp
      | succ r ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        have := hterm r (by omega)
        have := ih (by omega)
        nlinarith
    exact hgen K le_rfl
  have hK2 : K + 1 ≤ 2 ^ (K + 1) := by have := Nat.lt_two_pow_self (n := K + 1); omega
  have h2K_le : 2 ^ K ≤ 2 ^ (w.length + 2 * K) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcomb : K * 2 ^ (w.length + 2 * K) + 2 ^ K ≤ (K + 1) * 2 ^ (w.length + 2 * K) := by nlinarith
  have hcomb2 : (K + 1) * 2 ^ (w.length + 2 * K) ≤ 2 ^ (K + 1) * 2 ^ (w.length + 2 * K) :=
    Nat.mul_le_mul_right _ hK2
  rw [← Nat.pow_add] at hcomb2
  exact (Nat.add_le_add_right hsum (2 ^ K)).trans (hcomb.trans (hcomb2.trans
    (Nat.pow_le_pow_right (by decide) (by omega))))

private theorem eval_predMixProg {A : Oracle} {simProg : LutzProg} {simB : ℕ}
    (w : Word)
    (hsim : ∀ e < Nat.log2 w.length + 1, ∀ i < w.length, ∃ v r,
      evalProg (totalOracle A) simB simProg (.pair (.nat e) (.nat i)) = some (.done v, r) ∧
      valSize v ≤ simB + 2 * w.length + 10 ∧
      simOutToOptBool v = runBool A i (decodeProg e) (natToWord i)) :
    runRat A ((Nat.log2 w.length + 2) ^ 2 *
      ((w.length + 1) * (4 * simB + 320 * w.length + 600) + 320 * w.length + 650))
      (predMixProg simProg) w = some ((predMixMart A).val w) := by
  let O := totalOracle A
  set K := Nat.log2 w.length + 1
  set facB := (w.length + 1) * (4 * simB + 320 * w.length + 600)
  set bnB := (K + 1) * (facB + 120 * w.length + 280)
  have hK_le : K ≤ w.length + 1 := by have := Nat.log2_le_self w.length; omega
  have hlogw : Nat.log2 w.length ≤ w.length := Nat.log2_le_self _
  have hlogK : Nat.log2 K ≤ w.length + 1 := (Nat.log2_le_self _).trans hK_le
  have hlog2K : Nat.log2 (2 * K) ≤ 2 * w.length + 2 := (Nat.log2_le_self _).trans (by omega)
  have hl0 : Nat.log2 0 = 0 := by decide
  have hl1 : Nat.log2 1 = 0 := by decide
  have hl2 : Nat.log2 2 = 1 := by decide
  let sumAt : ℕ → ℕ := fun k =>
    ((List.range k).map fun m => predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))).sum
  have hsumAt_le : ∀ k ≤ K, sumAt k ≤ 2 ^ (w.length + 3 * K + 2) := by
    intro k hk
    have h1 : sumAt k ≤ predMixNum A w := by
      unfold predMixNum; dsimp only [sumAt]
      change ((List.range k).map fun m => predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))).sum ≤
        ((List.range K).map fun m => predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))).sum + 2 ^ K
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      exact Nat.le_add_right_of_le (by
        rw [hd, List.range_add, List.map_append, List.sum_append]; exact Nat.le_add_right _ _)
    exact h1.trans (predMixNum_le A w)
  let stAt : ℕ → LutzVal := fun k => .pair (.pair (.word w) (.nat K)) (.pair (.nat k) (.nat (sumAt k)))
  have hstep : ∀ m < K, ∃ r, evalProg O (bnB + 180 * w.length + 360)
      (predMixStepProg simProg) (stAt m) = some (.done (stAt (m + 1)), r) := by
    intro m hm
    have hctx := evalProg_prim_spec O .fst (stAt m)
    have hst := evalProg_prim_spec O .snd (stAt m)
    simp only [evalPrim, stAt] at hctx hst
    obtain ⟨rwP, hwP⟩ := evalProg_unPrim_spec (op := .fst) hctx
    obtain ⟨rkP, hkP⟩ := evalProg_unPrim_spec (op := .snd) hctx
    obtain ⟨rmP, hmP⟩ := evalProg_unPrim_spec (op := .fst) hst
    obtain ⟨rsmP, hsmP⟩ := evalProg_unPrim_spec (op := .snd) hst
    simp only [evalPrim] at hwP hkP hmP hsmP
    obtain ⟨rwm, hwm⟩ := evalProg_mkPair_spec hwP hmP
    obtain ⟨rbn0, hbn0⟩ := eval_predBlockNumProg (m := m) w (by omega)
      (fun e he i hi => hsim e (by omega) i hi)
    have hbn0' := evalProg_mono (g₂ := bnB) (Nat.mul_le_mul_right _ (by omega)) hbn0
    obtain ⟨rbn, hbn⟩ := evalProg_comp_spec hwm hbn0'
    have hc2 := evalProg_constVal_spec O (.nat 2) (stAt m)
    have hc1 := evalProg_constVal_spec O (.nat 1) (stAt m)
    obtain ⟨r2K, h2K⟩ := evalProg_binPrim_spec (op := .natMul) hc2 hkP
    obtain ⟨r2m, h2m⟩ := evalProg_binPrim_spec (op := .natMul) hc2 hmP
    simp only [evalPrim] at h2K h2m
    obtain ⟨r2m1, h2m1⟩ := evalProg_binPrim_spec (op := .natAdd) h2m hc1
    simp only [evalPrim] at h2m1
    obtain ⟨rexp, hexp⟩ := evalProg_binPrim_spec (op := .natSub) h2K h2m1
    simp only [evalPrim] at hexp
    obtain ⟨rsh, hsh⟩ := evalProg_unPrim_spec (op := .natPow2) hexp
    simp only [evalPrim] at hsh
    obtain ⟨rterm, hterm⟩ := evalProg_binPrim_spec (op := .natMul) hbn hsh
    simp only [evalPrim] at hterm
    obtain ⟨rsum', hsum'⟩ := evalProg_binPrim_spec (op := .natAdd) hsmP hterm
    simp only [evalPrim] at hsum'
    obtain ⟨rm1, hm1⟩ := evalProg_binPrim_spec (op := .natAdd) hmP hc1
    simp only [evalPrim] at hm1
    obtain ⟨rp1, hp1⟩ := evalProg_mkPair_spec hm1 hsum'
    obtain ⟨rp2, hp2⟩ := evalProg_mkPair_spec hctx hp1
    have hsum_succ : sumAt (m + 1) = sumAt m + predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1)) := by
      dsimp only [sumAt]; rw [List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    rw [← hsum_succ] at hp2
    have hlogm : Nat.log2 m ≤ w.length + 1 := (Nat.log2_le_self _).trans (by omega)
    have hlogm1 : Nat.log2 (m + 1) ≤ w.length + 1 := (Nat.log2_le_self _).trans (by omega)
    have hlog2m : Nat.log2 (2 * m) ≤ 2 * w.length + 2 := (Nat.log2_le_self _).trans (by omega)
    have hlog2m1 : Nat.log2 (2 * m + 1) ≤ 2 * w.length + 3 := (Nat.log2_le_self _).trans (by omega)
    have hlogexp : Nat.log2 (2 * K - (2 * m + 1)) ≤ 2 * w.length + 2 := (Nat.log2_le_self _).trans (by omega)
    have hlogsh : Nat.log2 (2 ^ (2 * K - (2 * m + 1))) = 2 * K - (2 * m + 1) := Nat.log2_two_pow
    have hlogbn : Nat.log2 (predBlockNum A m w) ≤ 2 * w.length + 1 :=
      (log2_le_of_le (predBlockNum_le A m w)).trans (by rw [Nat.log2_two_pow]; omega)
    have hlogterm : Nat.log2 (predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))) ≤ 4 * w.length + 3 := by
      have h1 : predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1)) ≤ 2 ^ (w.length + 2 * K) := by
        calc predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))
            ≤ 2 ^ (m + w.length) * 2 ^ (2 * K - (2 * m + 1)) :=
              Nat.mul_le_mul_right _ (predBlockNum_le A m w)
          _ = 2 ^ (m + w.length + (2 * K - (2 * m + 1))) := (Nat.pow_add 2 _ _).symm
          _ ≤ 2 ^ (w.length + 2 * K) := Nat.pow_le_pow_right (by decide) (by omega)
      exact (log2_le_of_le h1).trans (by rw [Nat.log2_two_pow]; omega)
    have hlogsm : Nat.log2 (sumAt m) ≤ 4 * w.length + 5 :=
      (log2_le_of_le (hsumAt_le m (by omega))).trans (by rw [Nat.log2_two_pow]; omega)
    have hlogsm1 : Nat.log2 (sumAt (m + 1)) ≤ 4 * w.length + 5 :=
      (log2_le_of_le (hsumAt_le (m + 1) (by omega))).trans (by rw [Nat.log2_two_pow]; omega)
    exact ⟨_, by
      dsimp only [predMixStepProg]
      exact evalProg_mono (g₂ := bnB + 180 * w.length + 360) (by
        simp only [valSize, hlogsh, hl1, hl2]; omega) hp2⟩
  have hid := evalProg_id_spec O (.word w)
  have hwl := evalProg_prim_spec O .wordLen (.word w)
  simp only [evalPrim] at hwl
  obtain ⟨rlw, hlw⟩ := evalProg_unPrim_spec (op := .natLog2) hwl
  simp only [evalPrim] at hlw
  have hc1 := evalProg_constVal_spec O (.nat 1) (.word w)
  have hc0 := evalProg_constVal_spec O (.nat 0) (.word w)
  have hc2 := evalProg_constVal_spec O (.nat 2) (.word w)
  obtain ⟨rkP, hkP⟩ := evalProg_binPrim_spec (op := .natAdd) hlw hc1
  simp only [evalPrim] at hkP
  obtain ⟨rwK, hwK⟩ := evalProg_mkPair_spec hid hkP
  obtain ⟨r00, h00⟩ := evalProg_mkPair_spec hc0 hc0
  obtain ⟨rinit, hinit⟩ := evalProg_mkPair_spec hwK h00
  have hfst0 := evalProg_prim_spec O .fst (stAt 0)
  simp only [evalPrim] at hfst0
  obtain ⟨rk0, hk0⟩ := evalProg_unPrim_spec (op := .snd) hfst0
  simp only [evalPrim] at hk0
  obtain ⟨rit, hit⟩ := evalIter_run_of_step stAt K hstep
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hk0 hit
  change evalProg O _ _ (.pair (.pair (.word w) (.nat K)) (.pair (.nat 0) (.nat 0))) = _ at hloop
  obtain ⟨rfin, hfin⟩ := evalProg_comp_spec hinit hloop
  obtain ⟨rs1, hs1⟩ := evalProg_unPrim_spec (op := .snd) hfin
  obtain ⟨rs2, hs2⟩ := evalProg_unPrim_spec (op := .snd) hs1
  simp only [evalPrim, stAt] at hs1 hs2
  obtain ⟨rtail, htail⟩ := evalProg_unPrim_spec (op := .natPow2) hkP
  simp only [evalPrim] at htail
  obtain ⟨rnum, hnum⟩ := evalProg_binPrim_spec (op := .natAdd) hs2 htail
  simp only [evalPrim] at hnum
  obtain ⟨r2K, h2K⟩ := evalProg_binPrim_spec (op := .natMul) hc2 hkP
  simp only [evalPrim] at h2K
  obtain ⟨rden, hden⟩ := evalProg_unPrim_spec (op := .natPow2) h2K
  simp only [evalPrim] at hden
  obtain ⟨rrat, hrat⟩ := evalProg_binPrim_spec (op := .ratMk) hnum hden
  simp only [evalPrim] at hrat
  have hlog2_w : Nat.log2 (Nat.log2 w.length) ≤ w.length := (Nat.log2_le_self _).trans hlogw
  have hlogsmK : Nat.log2 (sumAt K) ≤ 4 * w.length + 5 :=
    (log2_le_of_le (hsumAt_le K le_rfl)).trans (by rw [Nat.log2_two_pow]; omega)
  have hlognum : Nat.log2 (sumAt K + 2 ^ K) ≤ 4 * w.length + 5 :=
    (log2_le_of_le (predMixNum_le A w)).trans (by rw [Nat.log2_two_pow]; omega)
  have hlog_powK : Nat.log2 (2 ^ K) = K := Nat.log2_two_pow
  have hlog_pow2K : Nat.log2 (2 ^ (2 * K)) = 2 * K := Nat.log2_two_pow
  have hval_rat : valSize (.rat (((sumAt K + 2 ^ K : ℕ) : ℚ) / ((2 ^ (2 * K) : ℕ) : ℚ))) ≤
      7 * w.length + 15 := by
    have h1 := valSize_rat_div (sumAt K + 2 ^ K) (2 ^ (2 * K))
    rw [hlog_pow2K] at h1; omega
  have htot : K * (bnB + 180 * w.length + 360 + 1) + 120 * w.length + 300 ≤
      (K + 1) ^ 2 * (facB + 320 * w.length + 650) := by
    dsimp only [bnB]
    have hK1 : 1 ≤ K + 1 := by omega
    have hstep1 : (K + 1) * (facB + 120 * w.length + 280) + 180 * w.length + 361 ≤
        (K + 1) * (facB + 320 * w.length + 650) := by nlinarith
    have h1 : K * ((K + 1) * (facB + 120 * w.length + 280) + 180 * w.length + 361) ≤
        K * ((K + 1) * (facB + 320 * w.length + 650)) := Nat.mul_le_mul_left K hstep1
    have h2 : K * (K + 1) + 1 ≤ (K + 1) ^ 2 := by nlinarith
    have h3 : 120 * w.length + 300 ≤ facB + 320 * w.length + 650 := by omega
    nlinarith
  have hK_eq : Nat.log2 w.length + 1 = K := rfl
  have hfinal := evalProg_mono (g₂ := (K + 1) ^ 2 * (facB + 320 * w.length + 650)) (by
    simp only [hK_eq]
    simp only [valSize] at hval_rat
    simp only [valSize, hlog_powK, hlog_pow2K, hl0, hl1, hl2]; omega) hrat
  unfold runRat runVal predMixProg; dsimp only
  rw [predMixMart_val_eq_div]
  change (match match evalProg O _ _ (.word w) with
    | some (.done out, _) => some out | _ => none with
    | some (.rat q) => some q | _ => none) = some ((predMixNum A w : ℚ) / ((2 ^ (2 * K) : ℕ) : ℚ))
  rw [hfinal]; rfl

private def simOracleProg (Q : LutzProg) : LutzProg :=
  -- Input: `(e, i)` → `simWithOracleProg Q (.nil, (e, (natToWord i, i)))`
  let eP : LutzProg := .prim .fst
  let iP : LutzProg := .prim .snd
  let argP : LutzProg := .comp iP (.prim .natToWord)
  .comp (.mkPair (.constVal .nil) (.mkPair eP (.mkPair argP iP))) (simWithOracleProg Q)

private theorem isOracleFree_simOracleProg {Q : LutzProg} (hQ : isOracleFree Q = true) :
    isOracleFree (simOracleProg Q) = true := by
  simp [simOracleProg, isOracleFree, isOracleFree_simWithOracleProg, hQ]

private theorem simOracle_arith {n i le : ℕ} (hi : i < n) (hle : le ≤ n) :
    let V_c := le + 1
    let V_a := i + 1
    let V_b := i + 1
    (i + 2) * ((2 * (V_a + i) + 20) + 12 * i +
      100 * (1 + V_c + V_a + V_b + (i + 1) * (V_a + i + 6)) + 240) + 80 ≤
      300 * (n + 1) ^ 3 + 1800 * (n + 1) ^ 2 + 1500 := by
  intro V_c V_a V_b
  have h1 : (i + 1) * (V_a + i + 6) ≤ 2 * (n + 1) ^ 2 + 6 * (n + 1) := by
    dsimp only [V_a]; nlinarith
  have h2 : (2 * (V_a + i) + 20) + 12 * i +
      100 * (1 + V_c + V_a + V_b + (i + 1) * (V_a + i + 6)) + 240 ≤
      200 * (n + 1) ^ 2 + 1200 * (n + 1) + 1000 := by
    dsimp only [V_c, V_a, V_b] at h1 ⊢; omega
  have h3 := Nat.mul_le_mul (show i + 2 ≤ n + 1 by omega) h2
  nlinarith

private theorem eval_simOracleProg {A : Oracle} {Q : LutzProg} (w : Word) {e i : ℕ}
    (he : e < Nat.log2 w.length + 1) (hi : i < w.length)
    (hQ : ∀ q : Word, q.length < valSize (.word (natToWord i)) + i →
      ∃ r, evalProg (totalOracle A) (2 * (valSize (.word (natToWord i)) + i) + 20) Q
        (.pair .nil (.word q)) = some (.done (.bool (A q)), r)) :
    let simB := 300 * (w.length + 1) ^ 3 + 2000 * (w.length + 1) ^ 2 + 2000
    ∃ v r, evalProg (totalOracle A) simB (simOracleProg Q) (.pair (.nat e) (.nat i)) =
      some (.done v, r) ∧
      valSize v ≤ simB + 2 * w.length + 10 ∧
      simOutToOptBool v = runBool A i (decodeProg e) (natToWord i) := by
  dsimp only
  let O := totalOracle A
  set v0 : LutzVal := .pair (.nat e) (.nat i)
  set simB := 300 * (w.length + 1) ^ 3 + 2000 * (w.length + 1) ^ 2 + 2000
  have hlogw : Nat.log2 w.length ≤ w.length := Nat.log2_le_self _
  have hloge : Nat.log2 e ≤ w.length := (Nat.log2_le_self _).trans (by omega)
  have hlogi : Nat.log2 i ≤ i := Nat.log2_le_self _
  have hlen_i : (natToWord i).length ≤ i := natToWord_length_le i
  have heP := evalProg_prim_spec O .fst v0
  have hiP := evalProg_prim_spec O .snd v0
  simp only [evalPrim, v0] at heP hiP
  obtain ⟨rarg, harg⟩ := evalProg_unPrim_spec (op := .natToWord) hiP
  simp only [evalPrim] at harg
  obtain ⟨rp1, hp1⟩ := evalProg_mkPair_spec harg hiP
  obtain ⟨rp2, hp2⟩ := evalProg_mkPair_spec heP hp1
  have hnil := evalProg_constVal_spec O .nil v0
  obtain ⟨rp3, hp3⟩ := evalProg_mkPair_spec hnil hp2
  have harith := simOracle_arith (n := w.length) (i := i) (le := Nat.log2 e) hi hloge
  have hmono_prod : (i + 2) * ((2 * (valSize (.word (natToWord i)) + i) + 20) + 12 * i +
      100 * (valSize .nil + valSize (.nat e) + valSize (.word (natToWord i)) + valSize (.nat i) +
        (i + 1) * (valSize (.word (natToWord i)) + i + 6)) + 240) ≤
      (i + 2) * ((2 * (i + 1 + i) + 20) + 12 * i +
        100 * (1 + (Nat.log2 e + 1) + (i + 1) + (i + 1) + (i + 1) * (i + 1 + i + 6)) + 240) := by
    apply Nat.mul_le_mul_left
    have hmul : (i + 1) * (valSize (.word (natToWord i)) + i + 6) ≤ (i + 1) * (i + 1 + i + 6) := by
      apply Nat.mul_le_mul_left; simp only [valSize]; omega
    simp only [valSize] at hmul ⊢; omega
  obtain ⟨rsim, hsim⟩ := eval_simWithOracleProg (A := A) (Q := Q)
    (ctx := .nil) (av := .word (natToWord i)) (code := e) (bud := i) hQ
  have hsim_bud : (i + 2) * ((2 * (valSize (.word (natToWord i)) + i) + 20) + 12 * i +
      100 * (valSize .nil + valSize (.nat e) + valSize (.word (natToWord i)) + valSize (.nat i) +
        (i + 1) * (valSize (.word (natToWord i)) + i + 6)) + 240) + 80 ≤
      300 * (w.length + 1) ^ 3 + 1800 * (w.length + 1) ^ 2 + 1500 :=
    (Nat.add_le_add_right hmono_prod 80).trans harith
  have hsim' := evalProg_mono hsim_bud hsim
  obtain ⟨rc, hc⟩ := evalProg_comp_spec hp3 hsim'
  set out := match evalProg (totalOracle A) i (decodeProg e) (.word (natToWord i)) with
    | none => LutzVal.pair (.nat 0) .nil
    | some (.done x, _) => LutzVal.pair (.nat 1) x
    | some (.need q, _) => LutzVal.pair (.nat 2) (.word q)
  have hc_m : ∃ r, evalProg O simB (simOracleProg Q) v0 = some (.done out, r) :=
    ⟨_, by
      dsimp only [simOracleProg]
      exact evalProg_mono (g₂ := simB) (by
        have hN1 : 1 ≤ w.length + 1 := by omega
        have hN2 : w.length + 1 ≤ (w.length + 1) ^ 2 := Nat.le_self_pow (by decide) _
        simp only [valSize]; omega) hc⟩
  obtain ⟨r', hc'⟩ := hc_m
  have hsz : valSize out ≤ simB + 2 * w.length + 10 := by
    have h1 := evalProg_done_size_le hc'
    have hv0 : valSize v0 = Nat.log2 e + 1 + (Nat.log2 i + 1) + 1 := rfl
    have hsub : simB - r' ≤ simB := Nat.sub_le _ _
    linarith only [h1, hv0, hsub, hloge, hlogi, hi]
  have hspec : simOutToOptBool out = runBool A i (decodeProg e) (natToWord i) := by
    dsimp only [out, simOutToOptBool, runBool, runVal]
    cases evalProg (totalOracle A) i (decodeProg e) (.word (natToWord i)) with
    | none => rfl
    | some p =>
      rcases p with ⟨res, _⟩
      cases res with
      | need _ => rfl
      | done val => cases val <;> rfl
  exact ⟨out, r', hc', hsz, hspec⟩

/-- `P` has `p`-measure zero (`μ_p(P) = 0`, Lutz 1992 / 1997): a single oracle-free
polynomial-time universal block-mixture martingale succeeds on every language in `P`. -/
theorem lutz97_p_has_p_measure_zero : HasPMeasureZero {L : Lang | InP emptyOracle L} := by
  let Q : LutzProg := .constVal (.bool false)
  let d : PTimeMartingale :=
    { toMartingale := predMixMart emptyOracle
      prog := predMixProg (simOracleProg Q)
      bound := ⟨80000, 6⟩
      oracleFree := isOracleFree_predMixProg (isOracleFree_simOracleProg rfl)
      computes := fun w => by
        have hsim := fun e (he : e < Nat.log2 w.length + 1) i (hi : i < w.length) =>
          eval_simOracleProg (A := emptyOracle) (Q := Q) w he hi (fun q _ =>
            ⟨_, evalProg_mono (g₂ := 2 * (valSize (.word (natToWord i)) + i) + 20)
              (by simp only [valSize]; omega) (evalProg_constVal_spec _ (.bool false) _)⟩)
        have hrun := eval_predMixProg w hsim
        have hlogw : Nat.log2 w.length ≤ w.length := Nat.log2_le_self _
        set n := w.length
        set N := n + 1
        have hN : N = n + 1 := rfl
        have hN1 : 1 ≤ N := by omega
        have hK2 : (Nat.log2 n + 2) ^ 2 ≤ 4 * N ^ 2 := by nlinarith
        have hN2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
        have hN3 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by decide)
        have hinner : N * (4 * (300 * N ^ 3 + 2000 * N ^ 2 + 2000) + 320 * n + 600) +
            320 * n + 650 ≤ 19500 * N ^ 4 := by
          have h1 : 4 * (300 * N ^ 3 + 2000 * N ^ 2 + 2000) + 320 * n + 600 ≤ 18500 * N ^ 3 := by
            have hN3_1 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN1
            nlinarith
          have h2 : N * (4 * (300 * N ^ 3 + 2000 * N ^ 2 + 2000) + 320 * n + 600) ≤
              N * (18500 * N ^ 3) := Nat.mul_le_mul_left N h1
          have h3 : N * (18500 * N ^ 3) = 18500 * N ^ 4 := by ring
          have h4 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by decide)
          have h5 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
          nlinarith
        have hbud : (Nat.log2 n + 2) ^ 2 *
            (N * (4 * (300 * N ^ 3 + 2000 * N ^ 2 + 2000) + 320 * n + 600) + 320 * n + 650) ≤
            (⟨80000, 6⟩ : PolyBound).eval n := by
          have h1 := Nat.mul_le_mul hK2 hinner
          have h2 : 4 * N ^ 2 * (19500 * N ^ 4) = 78000 * N ^ 6 := by ring
          have h3 : (⟨80000, 6⟩ : PolyBound).eval n = 80000 * N ^ 6 := rfl
          linarith only [h1, h2, h3, Nat.zero_le (N ^ 6)]
        exact runRat_mono hbud hrun }
  exact ⟨d, fun L hL => predMixMart_succeeds_of_inP hL⟩

/-- `P` has `E`-measure zero (`μ_E(P) = 0`), by `HasPMeasureZero → HasEMeasureZero`. -/
theorem lutz97_p_has_e_measure_zero : HasEMeasureZero {L : Lang | InP emptyOracle L} :=
  hasPMeasureZero_imp_hasEMeasureZero lutz97_p_has_p_measure_zero

/-- `Δ_2^P = P^{SAT}` has `Δ_2^P`-measure zero (`μ_{Δ_2^P}(Δ_2^P) = 0`, Lutz 1997): a single
`SAT`-oracle polynomial-time universal block-mixture martingale succeeds on every language
in `Δ_2^P`. -/
theorem lutz97_delta2p_has_delta2p_measure_zero :
    HasDelta2PMeasureZero {L : Lang | InDelta2P emptyOracle L} := by
  let Q : LutzProg := .comp (.prim .snd) .query
  let d : Delta2PMartingale :=
    { toMartingale := predMixMart satOracle
      prog := predMixProg (simOracleProg Q)
      bound := ⟨80000, 6⟩
      computes := fun w => by
        have hsim := fun e (he : e < Nat.log2 w.length + 1) i (hi : i < w.length) =>
          eval_simOracleProg (A := satOracle) (Q := Q) w he hi (fun q hqlt => by
            have h1 := evalProg_prim_spec (totalOracle satOracle) .snd (.pair .nil (.word q))
            simp only [evalPrim] at h1
            have h2 := evalProg_query_spec satOracle q
            obtain ⟨rc, hc⟩ := evalProg_comp_spec h1 h2
            exact ⟨_, evalProg_mono (g₂ := 2 * (valSize (.word (natToWord i)) + i) + 20)
              (by simp only [valSize] at hqlt ⊢; omega) hc⟩)
        have hrun := eval_predMixProg w hsim
        have hlogw : Nat.log2 w.length ≤ w.length := Nat.log2_le_self _
        set n := w.length
        set N := n + 1
        have hN : N = n + 1 := rfl
        have hN1 : 1 ≤ N := by omega
        have hK2 : (Nat.log2 n + 2) ^ 2 ≤ 4 * N ^ 2 := by nlinarith
        have hN2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
        have hN3 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by decide)
        have hinner : N * (4 * (300 * N ^ 3 + 2000 * N ^ 2 + 2000) + 320 * n + 600) +
            320 * n + 650 ≤ 19500 * N ^ 4 := by
          have h1 : 4 * (300 * N ^ 3 + 2000 * N ^ 2 + 2000) + 320 * n + 600 ≤ 18500 * N ^ 3 := by
            have hN3_1 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN1
            nlinarith
          have h2 : N * (4 * (300 * N ^ 3 + 2000 * N ^ 2 + 2000) + 320 * n + 600) ≤
              N * (18500 * N ^ 3) := Nat.mul_le_mul_left N h1
          have h3 : N * (18500 * N ^ 3) = 18500 * N ^ 4 := by ring
          have h4 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by decide)
          have h5 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
          nlinarith
        have hbud : (Nat.log2 n + 2) ^ 2 *
            (N * (4 * (300 * N ^ 3 + 2000 * N ^ 2 + 2000) + 320 * n + 600) + 320 * n + 650) ≤
            (⟨80000, 6⟩ : PolyBound).eval n := by
          have h1 := Nat.mul_le_mul hK2 hinner
          have h2 : 4 * N ^ 2 * (19500 * N ^ 4) = 78000 * N ^ 6 := by ring
          have h3 : (⟨80000, 6⟩ : PolyBound).eval n = 80000 * N ^ 6 := rfl
          linarith only [h1, h2, h3, Nat.zero_le (N ^ 6)]
        exact runRat_mono hbud hrun }
  exact ⟨d, fun L hL =>
    predMixMart_succeeds_of_inP ((inDelta2P_emptyOracle_iff_inP_satOracle L).mp hL)⟩

/-! ### Advice Block-Mixture Martingale Engine (`P/linear`, `P/log`, `P/aB`, `P/poly`) -/

/-- Fixed-polynomial-advice slice `P/aB` of `P/poly` with advice length `≤ aB.eval n`. -/
def InPPolyBound (aB : PolyBound) (L : Lang) : Prop :=
  ∃ (V : LutzProg) (tB : PolyBound),
    isOracleFree V = true ∧
    ∀ n : ℕ, ∃ α : Word, α.length ≤ aB.eval n ∧
      ∀ x : Word, x.length = n → runBool emptyOracle (tB.eval n) V (pairWord x α) = some (L x)

/-- Exact equivalence `InPPoly L ↔ ∃ aB, InPPolyBound aB L`. -/
theorem inPPoly_iff_exists_inPPolyBound (L : Lang) :
    InPPoly L ↔ ∃ aB : PolyBound, InPPolyBound aB L := by
  constructor
  · rintro ⟨V, tB, aB, hfree, hadv⟩; exact ⟨aB, V, tB, hfree, hadv⟩
  · rintro ⟨aB, V, tB, hfree, hadv⟩; exact ⟨V, tB, aB, hfree, hadv⟩

private def simAdvPred (e a i : ℕ) : Option Bool :=
  match evalProg (lookupTable []) i (decodeProg e)
      (.word (pairWord (natToWord i) (natToWord a))) with
  | some (.done (.bool b), _) => some b
  | _ => none

private def advInnerNum (f : ℕ → ℕ) (e m : ℕ) (w : Word) : ℕ :=
  ((List.range (2 ^ (f m + 1))).map fun a => blockFac (simAdvPred e a) m w).sum

private def advBlockNum (f : ℕ → ℕ) (m : ℕ) (w : Word) : ℕ :=
  ((List.range m).map fun e => advInnerNum f e m w * 2 ^ (m - 1 - e)).sum + 2 ^ (f m + 1)

private lemma list_sum_map_const_one (k : ℕ) :
    ((List.range k).map fun _ => (1 : ℕ)).sum = k := by
  induction k with
  | zero => simp
  | succ r ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih]

private lemma advInnerNum_eq_of_le (f : ℕ → ℕ) (e m : ℕ) {w : Word} (hw : w.length ≤ 2 ^ m) :
    advInnerNum f e m w = 2 ^ (f m + 1) := by
  unfold advInnerNum
  have hmap : ((List.range (2 ^ (f m + 1))).map fun a => blockFac (simAdvPred e a) m w) =
      (List.range (2 ^ (f m + 1))).map fun _ => 1 := by
    apply List.map_congr_left; intro a _; exact blockFac_of_le _ hw
  rw [hmap, list_sum_map_const_one]

private lemma advInnerNum_fair (f : ℕ → ℕ) (e m : ℕ) (w : Word) :
    advInnerNum f e m (w ++ [false]) + advInnerNum f e m (w ++ [true]) =
    2 * advInnerNum f e m w := by
  unfold advInnerNum
  have hgen : ∀ l : List ℕ,
      (l.map fun a => blockFac (simAdvPred e a) m (w ++ [false])).sum +
      (l.map fun a => blockFac (simAdvPred e a) m (w ++ [true])).sum =
      2 * (l.map fun a => blockFac (simAdvPred e a) m w).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hf := blockFac_fair (simAdvPred e x) m w
      omega
  exact hgen (List.range (2 ^ (f m + 1)))

private lemma advInnerNum_le (f : ℕ → ℕ) (e m : ℕ) (w : Word) :
    advInnerNum f e m w ≤ 2 ^ (w.length + f m + 1) := by
  unfold advInnerNum
  have hgen : ∀ k, ((List.range k).map fun a => blockFac (simAdvPred e a) m w).sum ≤
      k * 2 ^ w.length := by
    intro k; induction k with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hb := blockFac_le_two_pow (simAdvPred e r) m w
      nlinarith
  have h1 := hgen (2 ^ (f m + 1))
  have h2 : 2 ^ (f m + 1) * 2 ^ w.length = 2 ^ (w.length + f m + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  omega

private lemma advBlockNum_eq_of_le (f : ℕ → ℕ) (m : ℕ) {w : Word} (hw : w.length ≤ 2 ^ m) :
    advBlockNum f m w = 2 ^ (m + f m + 1) := by
  unfold advBlockNum
  have hmap : ((List.range m).map fun e => advInnerNum f e m w * 2 ^ (m - 1 - e)) =
      (List.range m).map fun e => 2 ^ (f m + 1) * 2 ^ (m - 1 - e) := by
    apply List.map_congr_left; intro e _; rw [advInnerNum_eq_of_le f e m hw]
  rw [hmap, list_sum_map_mul_left_nat]
  have hsum := sum_two_pow_rev m
  calc 2 ^ (f m + 1) * ((List.range m).map fun e => 2 ^ (m - 1 - e)).sum + 2 ^ (f m + 1)
      = 2 ^ (f m + 1) * (((List.range m).map fun e => 2 ^ (m - 1 - e)).sum + 1) := by ring
    _ = 2 ^ (f m + 1) * 2 ^ m := by rw [hsum]
    _ = 2 ^ (m + f m + 1) := by rw [← Nat.pow_add]; congr 1; omega

private lemma advBlockNum_fair (f : ℕ → ℕ) (m : ℕ) (w : Word) :
    advBlockNum f m (w ++ [false]) + advBlockNum f m (w ++ [true]) =
    2 * advBlockNum f m w := by
  unfold advBlockNum
  have hgen : ∀ l : List ℕ,
      (l.map fun e => advInnerNum f e m (w ++ [false]) * 2 ^ (m - 1 - e)).sum +
      (l.map fun e => advInnerNum f e m (w ++ [true]) * 2 ^ (m - 1 - e)).sum =
      2 * (l.map fun e => advInnerNum f e m w * 2 ^ (m - 1 - e)).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hf := advInnerNum_fair f x m w
      have hmul : advInnerNum f x m (w ++ [false]) * 2 ^ (m - 1 - x) +
          advInnerNum f x m (w ++ [true]) * 2 ^ (m - 1 - x) =
          2 * (advInnerNum f x m w * 2 ^ (m - 1 - x)) := by
        rw [← Nat.add_mul, hf]; ring
      omega
  have := hgen (List.range m); omega

private lemma advBlockNum_le (f : ℕ → ℕ) (m : ℕ) (w : Word) :
    advBlockNum f m w ≤ 2 ^ (m + w.length + f m + 1) := by
  unfold advBlockNum
  have hgen : ∀ l : List ℕ,
      (l.map fun e => advInnerNum f e m w * 2 ^ (m - 1 - e)).sum ≤
      (l.map fun e => 2 ^ (w.length + f m + 1) * 2 ^ (m - 1 - e)).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (advInnerNum_le f x m w)) ih
  have h1 := hgen (List.range m)
  rw [list_sum_map_mul_left_nat] at h1
  have h2 := sum_two_pow_rev m
  have h3 : 2 ^ (f m + 1) ≤ 2 ^ (w.length + f m + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : 2 ^ (w.length + f m + 1) * ((List.range m).map fun e => 2 ^ (m - 1 - e)).sum +
      2 ^ (f m + 1) ≤
      2 ^ (w.length + f m + 1) * (((List.range m).map fun e => 2 ^ (m - 1 - e)).sum + 1) := by
    nlinarith
  rw [h2, ← Nat.pow_add] at h4
  have h5 : w.length + f m + 1 + m = m + w.length + f m + 1 := by omega
  rw [h5] at h4; omega

private def advBlockMart (f : ℕ → ℕ) (m : ℕ) : Martingale where
  val := fun w => (advBlockNum f m w : ℚ) / ((2 ^ (m + f m + 1) : ℕ) : ℚ)
  nonneg := fun _ => by positivity
  fair := fun w => by
    have hf : ((advBlockNum f m (w ++ [false]) : ℚ) + (advBlockNum f m (w ++ [true]) : ℚ)) =
        2 * (advBlockNum f m w : ℚ) := by exact_mod_cast advBlockNum_fair f m w
    have hpos : ((2 ^ (m + f m + 1) : ℕ) : ℚ) ≠ 0 := by positivity
    rw [← add_div, hf, mul_div_assoc]

private lemma advBlockMart_eq_one_of_le (f : ℕ → ℕ) (m : ℕ) (w : Word) (hw : w.length ≤ 2 ^ m) :
    (advBlockMart f m).val w = 1 := by
  change (advBlockNum f m w : ℚ) / ((2 ^ (m + f m + 1) : ℕ) : ℚ) = 1
  rw [advBlockNum_eq_of_le f m hw, div_self (by positivity)]

private def advMixMart (f : ℕ → ℕ) : Martingale :=
  mixMart (advBlockMart f) (advBlockMart_eq_one_of_le f)

private def advMixNum (f : ℕ → ℕ) (w : Word) : ℕ :=
  let K := Nat.log2 w.length + 1
  ((List.range K).map fun m =>
    advBlockNum f m w * 2 ^ (2 * K + f K + 1 - (2 * m + f m + 2))).sum + 2 ^ (K + f K + 1)

private lemma advMixMart_val_eq_div {f : ℕ → ℕ} (hf : Monotone f) (w : Word) :
    (advMixMart f).val w =
    (advMixNum f w : ℚ) /
      ((2 ^ (2 * (Nat.log2 w.length + 1) + f (Nat.log2 w.length + 1) + 1) : ℕ) : ℚ) := by
  change mixMartVal (advBlockMart f) w = _
  unfold mixMartVal advMixNum advBlockMart; dsimp only
  set K := Nat.log2 w.length + 1
  set D := 2 * K + f K + 1
  have hD : ((2 ^ D : ℕ) : ℚ) ≠ 0 := by positivity
  have hsum : ((List.range K).map fun m =>
      ((advBlockNum f m w : ℚ) / ((2 ^ (m + f m + 1) : ℕ) : ℚ)) / ((2 ^ (m + 1) : ℕ) : ℚ)).sum =
      (((List.range K).map fun m =>
        advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2))).sum : ℚ) / ((2 ^ D : ℕ) : ℚ) := by
    have hgen : ∀ l : List ℕ, (∀ m ∈ l, m < K) →
        (l.map fun m =>
          ((advBlockNum f m w : ℚ) / ((2 ^ (m + f m + 1) : ℕ) : ℚ)) /
            ((2 ^ (m + 1) : ℕ) : ℚ)).sum =
        ((l.map fun m => advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2))).sum : ℚ) /
          ((2 ^ D : ℕ) : ℚ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        have ha : a < K := hl a List.mem_cons_self
        have hfa : f a ≤ f K := hf (by omega)
        have has := ih (fun m hm => hl m (List.mem_cons_of_mem a hm))
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
        rw [has]; congr 1
        have hpow : 2 ^ D = 2 ^ (a + f a + 1) * 2 ^ (a + 1) * 2 ^ (D - (2 * a + f a + 2)) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have hpow_q : ((2 ^ D : ℕ) : ℚ) =
            ((2 ^ (a + f a + 1) : ℕ) : ℚ) * ((2 ^ (a + 1) : ℕ) : ℚ) *
              ((2 ^ (D - (2 * a + f a + 2)) : ℕ) : ℚ) := by exact_mod_cast hpow
        have h1 : ((2 ^ (a + f a + 1) : ℕ) : ℚ) ≠ 0 := by positivity
        have h2 : ((2 ^ (a + 1) : ℕ) : ℚ) ≠ 0 := by positivity
        have h3 : ((2 ^ (D - (2 * a + f a + 2)) : ℕ) : ℚ) ≠ 0 := by positivity
        rw [Nat.cast_mul, hpow_q]; field_simp
    exact hgen (List.range K) (fun _ hm => List.mem_range.mp hm)
  have htail : 1 / ((2 ^ K : ℕ) : ℚ) = ((2 ^ (K + f K + 1) : ℕ) : ℚ) / ((2 ^ D : ℕ) : ℚ) := by
    have hpow : 2 ^ D = 2 ^ (K + f K + 1) * 2 ^ K := by rw [← Nat.pow_add]; congr 1; omega
    have hpow_q : ((2 ^ D : ℕ) : ℚ) = ((2 ^ (K + f K + 1) : ℕ) : ℚ) * ((2 ^ K : ℕ) : ℚ) := by
      exact_mod_cast hpow
    have h1 : ((2 ^ (K + f K + 1) : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((2 ^ K : ℕ) : ℚ) ≠ 0 := by positivity
    rw [hpow_q]; field_simp
  rw [hsum, htail, ← add_div, ← Nat.cast_add]

private lemma advMixNum_le {f : ℕ → ℕ} (hf : Monotone f) (w : Word) :
    advMixNum f w ≤
      2 ^ (w.length + 3 * (Nat.log2 w.length + 1) + f (Nat.log2 w.length + 1) + 3) := by
  unfold advMixNum
  set K := Nat.log2 w.length + 1
  set D := 2 * K + f K + 1
  have hterm : ∀ m < K, advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2)) ≤
      2 ^ (w.length + D) := by
    intro m hm
    have hfm : f m ≤ f K := hf (by omega)
    calc advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2))
        ≤ 2 ^ (m + w.length + f m + 1) * 2 ^ (D - (2 * m + f m + 2)) :=
          Nat.mul_le_mul_right _ (advBlockNum_le f m w)
      _ = 2 ^ (m + w.length + f m + 1 + (D - (2 * m + f m + 2))) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (w.length + D) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : ((List.range K).map fun m =>
      advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2))).sum ≤ K * 2 ^ (w.length + D) := by
    have hgen : ∀ k ≤ K, ((List.range k).map fun m =>
        advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2))).sum ≤ k * 2 ^ (w.length + D) := by
      intro k hk; induction k with
      | zero => simp
      | succ r ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        have := hterm r (by omega)
        have := ih (by omega)
        nlinarith
    exact hgen K le_rfl
  have hK2 : K + 1 ≤ 2 ^ (K + 1) := by have := Nat.lt_two_pow_self (n := K + 1); omega
  have htail_le : 2 ^ (K + f K + 1) ≤ 2 ^ (w.length + D) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hcomb : K * 2 ^ (w.length + D) + 2 ^ (K + f K + 1) ≤ (K + 1) * 2 ^ (w.length + D) := by
    nlinarith
  have hcomb2 : (K + 1) * 2 ^ (w.length + D) ≤ 2 ^ (K + 1) * 2 ^ (w.length + D) :=
    Nat.mul_le_mul_right _ hK2
  rw [← Nat.pow_add] at hcomb2
  exact (Nat.add_le_add_right hsum _).trans (hcomb.trans (hcomb2.trans
    (Nat.pow_le_pow_right (by decide) (by omega))))

private theorem advMixMart_succeeds_of_adv {f : ℕ → ℕ} {L : Lang}
    (hf_grow : ∀ B M₀ : ℕ, ∃ m ≥ M₀, 2 * m + f m + B + 3 ≤ 2 ^ m - 1)
    {V : LutzProg} {tB : PolyBound} (hfree : isOracleFree V = true)
    (hadv : ∃ M₁ : ℕ, ∀ m ≥ M₁, ∃ α : Word, α.length ≤ f m ∧
      ∀ x : Word, x.length = m → runBool emptyOracle (tB.eval m) V (pairWord x α) = some (L x)) :
    (advMixMart f).Succeeds L := by
  obtain ⟨M₁, hM₁⟩ := hadv
  obtain ⟨m₀, hm₀⟩ := exists_poly_le_two_pow tB
  intro B
  let K : ℕ := B.num.natAbs
  have hK : B ≤ (K : ℚ) := by
    have hden : (1 : ℚ) ≤ (B.den : ℚ) := by exact_mod_cast B.den_pos
    have hnum_z : B.num ≤ (B.num.natAbs : ℤ) := Int.le_natAbs
    have hnum : (B.num : ℚ) ≤ (K : ℚ) := by
      dsimp only [K]; rw [← Rat.intCast_natCast]; exact Int.cast_le.mpr hnum_z
    calc B = (B.num : ℚ) / (B.den : ℚ) := (Rat.num_div_den B).symm
      _ ≤ (K : ℚ) / (B.den : ℚ) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (K : ℚ) := div_le_self (by positivity) hden
  let e := encodeProg V
  obtain ⟨m, hm_ge, hgrow⟩ := hf_grow K (max (max M₁ m₀) (max (e + 1) 4))
  obtain ⟨α, hα_len, hα_ok⟩ := hM₁ m (by omega)
  let a := wordToNat α
  have ha_lt : a < 2 ^ (f m + 1) :=
    (wordToNat_lt_two_pow_succ α).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have he_lt : e < m := by omega
  let N := 2 ^ (m + 1) - 1
  have hpred : ∀ i, 2 ^ m ≤ i → i < 2 ^ (m + 1) - 1 →
      simAdvPred e a i = some (L (natToWord i)) := by
    intro i hi1 hi2
    have hlen : (natToWord i).length = m := length_natToWord_eq_of_range (by omega) hi1 hi2
    have hbud : tB.eval m ≤ i := (hm₀ m (by omega)).trans hi1
    have hrun := runBool_mono hbud (hα_ok (natToWord i) hlen)
    unfold simAdvPred
    unfold runBool runVal at hrun
    rw [decodeProg_encodeProg, natToWord_wordToNat]
    rw [evalProg_oracleFree (O₁ := lookupTable []) (O₂ := totalOracle emptyOracle) i hfree]
    cases hev : evalProg (totalOracle emptyOracle) i V (.word (pairWord (natToWord i) α)) with
    | none => rw [hev] at hrun; simp at hrun
    | some p =>
      rcases p with ⟨res, r⟩
      cases res with
      | need q => rw [hev] at hrun; simp at hrun
      | done val =>
        cases val with
        | bool b => rw [hev] at hrun; simpa using hrun
        | _ => rw [hev] at hrun; simp at hrun
  have hfac : blockFac (simAdvPred e a) m (charPrefix L N) = 2 ^ (2 ^ m - 1) :=
    blockFac_charPrefix_eq (simAdvPred e a) L (by omega) hpred
  have hinner_ge : 2 ^ (2 ^ m - 1) ≤ advInnerNum f e m (charPrefix L N) := by
    unfold advInnerNum
    have hmem : a ∈ List.range (2 ^ (f m + 1)) := List.mem_range.mpr ha_lt
    have hle := list_mem_le_sum_nat (List.range (2 ^ (f m + 1)))
      (fun x => blockFac (simAdvPred e x) m (charPrefix L N)) hmem
    rw [hfac] at hle; exact hle
  have hnum_ge : 2 ^ (2 ^ m - 1) ≤ advBlockNum f m (charPrefix L N) := by
    unfold advBlockNum
    have hmem : e ∈ List.range m := List.mem_range.mpr he_lt
    have hle := list_mem_le_sum_nat (List.range m)
      (fun x => advInnerNum f x m (charPrefix L N) * 2 ^ (m - 1 - x)) hmem
    have hpow : 1 ≤ 2 ^ (m - 1 - e) := Nat.one_le_two_pow
    have hmul : advInnerNum f e m (charPrefix L N) ≤
        advInnerNum f e m (charPrefix L N) * 2 ^ (m - 1 - e) :=
      Nat.le_mul_of_pos_right _ hpow
    omega
  have hmlt : m < Nat.log2 (charPrefix L N).length + 1 := by
    rw [charPrefix_length]
    have h2m : 2 ^ m ≤ N := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      dsimp only [N]; omega
    have hlog := log2_le_of_le h2m
    rw [Nat.log2_two_pow] at hlog; omega
  have hcomp := mixMart_ge_component (advBlockMart f) (advBlockMart_eq_one_of_le f) hmlt
  have hK2 : K * 2 ^ (2 * m + f m + 2) ≤ 2 ^ (2 ^ m - 1) := by
    have hK_pow : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
    calc K * 2 ^ (2 * m + f m + 2)
        ≤ 2 ^ K * 2 ^ (2 * m + f m + 2) := Nat.mul_le_mul_right _ hK_pow
      _ = 2 ^ (K + (2 * m + f m + 2)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 ^ m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨N, hK.trans (le_trans ?_ hcomp)⟩
  change (K : ℚ) ≤ ((advBlockNum f m (charPrefix L N) : ℚ) /
      ((2 ^ (m + f m + 1) : ℕ) : ℚ)) / ((2 ^ (m + 1) : ℕ) : ℚ)
  rw [div_div, ← Nat.cast_mul, ← Nat.pow_add, le_div_iff₀ (by positivity)]
  have hmul_eq : m + f m + 1 + (m + 1) = 2 * m + f m + 2 := by omega
  rw [hmul_eq]
  exact_mod_cast (hK2.trans hnum_ge)

/-! ### Clocked Evaluator for `advMixMart` (`P`, `P2`, `E`) -/

private def simAdvProg : LutzProg :=
  -- Input: `((e, a), i)` → `.simTable (e, ([], (pairWord (natToWord i) (natToWord a), i)))`
  let eaP : LutzProg := .prim .fst
  let eP : LutzProg := .comp eaP (.prim .fst)
  let aP : LutzProg := .comp eaP (.prim .snd)
  let iP : LutzProg := .prim .snd
  let xW : LutzProg := .comp iP (.prim .natToWord)
  let aW : LutzProg := .comp aP (.prim .natToWord)
  let inpW : LutzProg := .comp (.mkPair xW aW) (.prim .pairWordOp)
  .comp (.mkPair eP (.mkPair (.constVal (.list [])) (.mkPair inpW iP))) .simTable

private theorem isOracleFree_simAdvProg : isOracleFree simAdvProg = true := by
  simp [simAdvProg, isOracleFree]

private theorem eval_simAdvProg (w : Word) {e a m i F : ℕ}
    (he : e < m) (hm : m ≤ Nat.log2 w.length + 1)
    (ha : a < 2 ^ (F + 1)) (hi : i < w.length) :
    let simB := 20 * w.length + 10 * F + 80
    ∃ v r, evalProg (totalOracle emptyOracle) simB simAdvProg
        (.pair (.pair (.nat e) (.nat a)) (.nat i)) = some (.done v, r) ∧
      valSize v ≤ simB + 2 * w.length + (w.length + F + 6) + 10 ∧
      simOutToOptBool v = simAdvPred e a i := by
  dsimp only
  let O := totalOracle emptyOracle
  set v0 : LutzVal := .pair (.pair (.nat e) (.nat a)) (.nat i)
  set simB := 20 * w.length + 10 * F + 80
  have hlogw : Nat.log2 w.length ≤ w.length := Nat.log2_le_self _
  have hloge : Nat.log2 e ≤ w.length := (Nat.log2_le_self _).trans (by omega)
  have hloga : Nat.log2 a ≤ F + 1 :=
    (log2_le_of_le (Nat.le_of_lt ha)).trans (by rw [Nat.log2_two_pow])
  have hlogi : Nat.log2 i ≤ w.length := (Nat.log2_le_self _).trans (by omega)
  have hlen_i : (natToWord i).length ≤ w.length := (natToWord_length_le i).trans (by omega)
  have hlen_a : (natToWord a).length ≤ F + 1 := by
    have h1 := natToWord_length_le_log2 a
    have h2 : Nat.log2 (a + 1) ≤ F + 1 :=
      (log2_le_of_le ha).trans (by rw [Nat.log2_two_pow])
    omega
  have heaP := evalProg_prim_spec O .fst v0
  have hiP := evalProg_prim_spec O .snd v0
  simp only [evalPrim, v0] at heaP hiP
  obtain ⟨reP, heP⟩ := evalProg_unPrim_spec (op := .fst) heaP
  obtain ⟨raP, haP⟩ := evalProg_unPrim_spec (op := .snd) heaP
  simp only [evalPrim] at heP haP
  obtain ⟨rxW, hxW⟩ := evalProg_unPrim_spec (op := .natToWord) hiP
  obtain ⟨raW, haW⟩ := evalProg_unPrim_spec (op := .natToWord) haP
  simp only [evalPrim] at hxW haW
  obtain ⟨rinp, hinp⟩ := evalProg_binPrim_spec (op := .pairWordOp) hxW haW
  simp only [evalPrim] at hinp
  obtain ⟨rp1, hp1⟩ := evalProg_mkPair_spec hinp hiP
  have hnil := evalProg_constVal_spec O (.list []) v0
  obtain ⟨rp2, hp2⟩ := evalProg_mkPair_spec hnil hp1
  obtain ⟨rp3, hp3⟩ := evalProg_mkPair_spec heP hp2
  have hsim := evalProg_simTable_spec O e [] (.word (pairWord (natToWord i) (natToWord a))) i
  obtain ⟨rc, hc⟩ := evalProg_comp_spec hp3 hsim
  set out := match evalProg (lookupTable []) i (decodeProg e)
      (.word (pairWord (natToWord i) (natToWord a))) with
    | none => LutzVal.pair (.nat 0) .nil
    | some (.done x, _) => LutzVal.pair (.nat 1) x
    | some (.need q, _) => LutzVal.pair (.nat 2) (.word q)
  obtain ⟨r', hc'⟩ : ∃ r, evalProg O simB simAdvProg v0 = some (.done out, r) :=
    ⟨_, by
      dsimp only [simAdvProg]
      exact evalProg_mono (g₂ := simB) (by
        simp only [valSize, valSize.valSizeList, pairWord_length]; omega) hc⟩
  have hsz : valSize out ≤ simB + 2 * w.length + (w.length + F + 6) + 10 := by
    have h1 := evalProg_done_size_le hc'
    have h2 : valSize v0 = Nat.log2 e + 1 + (Nat.log2 a + 1) + 1 + (Nat.log2 i + 1) + 1 := rfl
    have hsub := Nat.sub_le simB r'
    omega
  have hspec : simOutToOptBool out = simAdvPred e a i := by
    dsimp only [out, simOutToOptBool, simAdvPred]
    cases evalProg (lookupTable []) i (decodeProg e)
        (.word (pairWord (natToWord i) (natToWord a))) with
    | none => rfl
    | some p =>
      rcases p with ⟨res, _⟩
      cases res with
      | need _ => rfl
      | done val => cases val <;> rfl
  exact ⟨out, r', hc', hsz, hspec⟩

private def advInnerStepProg : LutzProg :=
  -- Input state: `(((w, e), m), (a, sum))`
  let ctx : LutzProg := .prim .fst
  let st : LutzProg := .prim .snd
  let weP : LutzProg := .comp ctx (.prim .fst)
  let wP : LutzProg := .comp weP (.prim .fst)
  let eP : LutzProg := .comp weP (.prim .snd)
  let mP : LutzProg := .comp ctx (.prim .snd)
  let aP : LutzProg := .comp st (.prim .fst)
  let sumP : LutzProg := .comp st (.prim .snd)
  let facP : LutzProg := .comp (.mkPair wP (.mkPair (.mkPair eP aP) mP)) (predFacProg simAdvProg)
  let sumNext : LutzProg := .comp (.mkPair sumP facP) (.prim .natAdd)
  let a1 : LutzProg := .comp (.mkPair aP (.constVal (.nat 1))) (.prim .natAdd)
  .mkPair ctx (.mkPair a1 sumNext)

private def advInnerProg : LutzProg :=
  -- Input: `(((w, e), m), lim)` where `lim = 2 ^ (f m + 1)`
  let ctx : LutzProg := .prim .fst
  let limP : LutzProg := .prim .snd
  let init : LutzProg := .mkPair limP (.mkPair ctx (.mkPair (.constVal (.nat 0)) (.constVal (.nat 0))))
  let stepW : LutzProg := .mkPair (.prim .fst) (.comp (.prim .snd) advInnerStepProg)
  let fin : LutzProg := .comp init (.iter (.prim .fst) stepW)
  .comp (.comp (.comp fin (.prim .snd)) (.prim .snd)) (.prim .snd)

private def advBlockStepProg : LutzProg :=
  -- Input state: `(((w, m), lim), (e, sum))`
  let ctx : LutzProg := .prim .fst
  let st : LutzProg := .prim .snd
  let wmP : LutzProg := .comp ctx (.prim .fst)
  let wP : LutzProg := .comp wmP (.prim .fst)
  let mP : LutzProg := .comp wmP (.prim .snd)
  let limP : LutzProg := .comp ctx (.prim .snd)
  let eP : LutzProg := .comp st (.prim .fst)
  let sumP : LutzProg := .comp st (.prim .snd)
  let innP : LutzProg := .comp (.mkPair (.mkPair (.mkPair wP eP) mP) limP) advInnerProg
  let expP : LutzProg := .comp (.mkPair (.comp (.mkPair mP (.constVal (.nat 1))) (.prim .natSub)) eP)
    (.prim .natSub)
  let wtP : LutzProg := .comp expP (.prim .natPow2)
  let termP : LutzProg := .comp (.mkPair innP wtP) (.prim .natMul)
  let sumNext : LutzProg := .comp (.mkPair sumP termP) (.prim .natAdd)
  let e1 : LutzProg := .comp (.mkPair eP (.constVal (.nat 1))) (.prim .natAdd)
  .mkPair ctx (.mkPair e1 sumNext)

private def advBlockNumProg : LutzProg :=
  -- Input: `((w, m), lim)`
  let limP : LutzProg := .prim .snd
  let init : LutzProg := .mkPair .id (.mkPair (.constVal (.nat 0)) (.constVal (.nat 0)))
  let fin : LutzProg := .comp init (.iter (.comp (.comp (.prim .fst) (.prim .fst)) (.prim .snd))
    advBlockStepProg)
  let sumP : LutzProg := .comp (.comp fin (.prim .snd)) (.prim .snd)
  .comp (.mkPair sumP limP) (.prim .natAdd)

private def advMixStepProg (fProg : LutzProg) : LutzProg :=
  -- Input state: `(((w, K), fK), (m, sum))`
  let ctx : LutzProg := .prim .fst
  let st : LutzProg := .prim .snd
  let wKP : LutzProg := .comp ctx (.prim .fst)
  let wP : LutzProg := .comp wKP (.prim .fst)
  let kP : LutzProg := .comp wKP (.prim .snd)
  let fKP : LutzProg := .comp ctx (.prim .snd)
  let mP : LutzProg := .comp st (.prim .fst)
  let sumP : LutzProg := .comp st (.prim .snd)
  let fmP : LutzProg := .comp mP fProg
  let limP : LutzProg := .comp (.comp (.mkPair fmP (.constVal (.nat 1))) (.prim .natAdd))
    (.prim .natPow2)
  let bnP : LutzProg := .comp (.mkPair (.mkPair wP mP) limP) advBlockNumProg
  let twoK : LutzProg := .comp (.mkPair (.constVal (.nat 2)) kP) (.prim .natMul)
  let lhsD : LutzProg := .comp (.mkPair (.comp (.mkPair twoK fKP) (.prim .natAdd))
    (.constVal (.nat 1))) (.prim .natAdd)
  let twoM : LutzProg := .comp (.mkPair (.constVal (.nat 2)) mP) (.prim .natMul)
  let rhsD : LutzProg := .comp (.mkPair (.comp (.mkPair twoM fmP) (.prim .natAdd))
    (.constVal (.nat 2))) (.prim .natAdd)
  let shiftP : LutzProg := .comp (.comp (.mkPair lhsD rhsD) (.prim .natSub)) (.prim .natPow2)
  let termP : LutzProg := .comp (.mkPair bnP shiftP) (.prim .natMul)
  let sumNext : LutzProg := .comp (.mkPair sumP termP) (.prim .natAdd)
  let m1 : LutzProg := .comp (.mkPair mP (.constVal (.nat 1))) (.prim .natAdd)
  .mkPair ctx (.mkPair m1 sumNext)

private def advMixProg (fProg : LutzProg) : LutzProg :=
  let kP : LutzProg := .comp (.mkPair (.comp (.prim .wordLen) (.prim .natLog2)) (.constVal (.nat 1)))
    (.prim .natAdd)
  let fKP : LutzProg := .comp kP fProg
  let init : LutzProg := .mkPair (.mkPair (.mkPair .id kP) fKP)
    (.mkPair (.constVal (.nat 0)) (.constVal (.nat 0)))
  let fin : LutzProg := .comp init (.iter (.comp (.comp (.prim .fst) (.prim .fst)) (.prim .snd))
    (advMixStepProg fProg))
  let sumP : LutzProg := .comp (.comp fin (.prim .snd)) (.prim .snd)
  let kfK1 : LutzProg := .comp (.mkPair (.comp (.mkPair kP fKP) (.prim .natAdd))
    (.constVal (.nat 1))) (.prim .natAdd)
  let tailP : LutzProg := .comp kfK1 (.prim .natPow2)
  let numP : LutzProg := .comp (.mkPair sumP tailP) (.prim .natAdd)
  let twoK : LutzProg := .comp (.mkPair (.constVal (.nat 2)) kP) (.prim .natMul)
  let denExp : LutzProg := .comp (.mkPair (.comp (.mkPair twoK fKP) (.prim .natAdd))
    (.constVal (.nat 1))) (.prim .natAdd)
  let denP : LutzProg := .comp denExp (.prim .natPow2)
  .comp (.mkPair numP denP) (.prim .ratMk)

private theorem isOracleFree_advMixProg {fProg : LutzProg} (h : isOracleFree fProg = true) :
    isOracleFree (advMixProg fProg) = true := by
  simp [advMixProg, advMixStepProg, advBlockNumProg, advBlockStepProg, advInnerProg,
    advInnerStepProg, predFacProg, predFacHiProg, predFacStepProg, predFacNextProg,
    isOracleFree_simAdvProg, isOracleFree, h]

private theorem eval_advInnerProg {f : ℕ → ℕ} (w : Word) {e m : ℕ}
    (hm : m ≤ Nat.log2 w.length + 1) (he : e < m) :
    let F := f m
    let facB := (w.length + 1) * (400 * w.length + 120 * F + 1400)
    ∃ r, evalProg (totalOracle emptyOracle)
      ((2 ^ (F + 1) + 1) * (facB + 120 * w.length + 80 * F + 300))
      advInnerProg (.pair (.pair (.pair (.word w) (.nat e)) (.nat m)) (.nat (2 ^ (F + 1)))) =
      some (.done (.nat (advInnerNum f e m w)), r) := by
  dsimp only
  let O := totalOracle emptyOracle
  set F := f m
  set lim := 2 ^ (F + 1)
  set facB := (w.length + 1) * (400 * w.length + 120 * F + 1400)
  set ctx : LutzVal := .pair (.pair (.word w) (.nat e)) (.nat m)
  set v0 : LutzVal := .pair ctx (.nat lim)
  have hlogw : Nat.log2 w.length ≤ w.length := Nat.log2_le_self _
  have hlogm : Nat.log2 m ≤ w.length + 1 := (Nat.log2_le_self _).trans (by omega)
  have hloge : Nat.log2 e ≤ w.length := (Nat.log2_le_self _).trans (by omega)
  have hloglim : Nat.log2 lim = F + 1 := Nat.log2_two_pow
  have hl0 : Nat.log2 0 = 0 := by decide
  have hl1 : Nat.log2 1 = 0 := by decide
  let sumAt : ℕ → ℕ := fun k => ((List.range k).map fun a => blockFac (simAdvPred e a) m w).sum
  have hsumAt_le : ∀ k ≤ lim, sumAt k ≤ 2 ^ (w.length + F + 1) := by
    intro k hk
    have h1 : sumAt k ≤ advInnerNum f e m w := by
      unfold advInnerNum; dsimp only [sumAt]
      change ((List.range k).map fun a => blockFac (simAdvPred e a) m w).sum ≤
        ((List.range lim).map fun a => blockFac (simAdvPred e a) m w).sum
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      rw [hd, List.range_add, List.map_append, List.sum_append]; exact Nat.le_add_right _ _
    exact h1.trans (advInnerNum_le f e m w)
  let stAt : ℕ → LutzVal := fun k => .pair (.nat lim) (.pair ctx (.pair (.nat k) (.nat (sumAt k))))
  let stepW : LutzProg := .mkPair (.prim .fst) (.comp (.prim .snd) advInnerStepProg)
  have hstep : ∀ k < lim, ∃ r, evalProg O (facB + 100 * w.length + 60 * F + 240)
      stepW (stAt k) = some (.done (stAt (k + 1)), r) := by
    intro k hk
    have h1 := evalProg_prim_spec O .fst (stAt k)
    have h2 := evalProg_prim_spec O .snd (stAt k)
    simp only [evalPrim, stAt] at h1 h2
    set innerSt : LutzVal := .pair ctx (.pair (.nat k) (.nat (sumAt k)))
    have hctx := evalProg_prim_spec O .fst innerSt
    have hst := evalProg_prim_spec O .snd innerSt
    simp only [evalPrim, innerSt] at hctx hst
    obtain ⟨rwe, hwe⟩ := evalProg_unPrim_spec (op := .fst) hctx
    obtain ⟨rmP, hmP⟩ := evalProg_unPrim_spec (op := .snd) hctx
    simp only [evalPrim, ctx] at hwe hmP
    obtain ⟨rwP, hwP⟩ := evalProg_unPrim_spec (op := .fst) hwe
    obtain ⟨reP, heP⟩ := evalProg_unPrim_spec (op := .snd) hwe
    obtain ⟨raP, haP⟩ := evalProg_unPrim_spec (op := .fst) hst
    obtain ⟨rsmP, hsmP⟩ := evalProg_unPrim_spec (op := .snd) hst
    simp only [evalPrim] at hwP heP haP hsmP
    obtain ⟨rea, hea⟩ := evalProg_mkPair_spec heP haP
    obtain ⟨ream, heam⟩ := evalProg_mkPair_spec hea hmP
    obtain ⟨rarg, harg⟩ := evalProg_mkPair_spec hwP heam
    have hlogk : Nat.log2 k ≤ F + 1 :=
      (log2_le_of_le (Nat.le_of_lt hk)).trans (by rw [Nat.log2_two_pow])
    have hlogk1 : Nat.log2 (k + 1) ≤ F + 1 :=
      (log2_le_of_le hk).trans (by rw [Nat.log2_two_pow])
    have htag : valSize (.pair (.nat e) (.nat k)) ≤ w.length + F + 6 := by
      simp only [valSize]; omega
    obtain ⟨rfac0, hfac0⟩ := eval_predFacProg (A := emptyOracle) (simProg := simAdvProg)
      (simB := 20 * w.length + 10 * F + 80) (tagB := w.length + F + 6)
      (tag := .pair (.nat e) (.nat k)) (pred := simAdvPred e k)
      w hm htag (fun i hi => eval_simAdvProg w he hm hk hi)
    have hfac0' := evalProg_mono (g₂ := facB) (by
      dsimp only [facB]; exact Nat.mul_le_mul_left _ (by omega)) hfac0
    obtain ⟨rfac, hfac⟩ := evalProg_comp_spec harg hfac0'
    obtain ⟨rsum', hsum'⟩ := evalProg_binPrim_spec (op := .natAdd) hsmP hfac
    have hc1 := evalProg_constVal_spec O (.nat 1) innerSt
    obtain ⟨rk1, hk1⟩ := evalProg_binPrim_spec (op := .natAdd) haP hc1
    simp only [evalPrim] at hsum' hk1
    obtain ⟨rp1, hp1⟩ := evalProg_mkPair_spec hk1 hsum'
    obtain ⟨rp2, hp2⟩ := evalProg_mkPair_spec hctx hp1
    have hsum_succ : sumAt (k + 1) = sumAt k + blockFac (simAdvPred e k) m w := by
      dsimp only [sumAt]; rw [List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    rw [← hsum_succ] at hp2
    obtain ⟨rc, hc⟩ := evalProg_comp_spec h2 hp2
    obtain ⟨rmk, hmk⟩ := evalProg_mkPair_spec h1 hc
    have hlogfac : Nat.log2 (blockFac (simAdvPred e k) m w) ≤ w.length :=
      (log2_le_of_le (blockFac_le_two_pow _ _ _)).trans (by rw [Nat.log2_two_pow])
    have hlogsk : Nat.log2 (sumAt k) ≤ w.length + F + 1 :=
      (log2_le_of_le (hsumAt_le k (by omega))).trans (by rw [Nat.log2_two_pow])
    have hlogsk1 : Nat.log2 (sumAt (k + 1)) ≤ w.length + F + 1 :=
      (log2_le_of_le (hsumAt_le (k + 1) (by omega))).trans (by rw [Nat.log2_two_pow])
    have hval_ctx : valSize ctx ≤ 3 * w.length + 10 := by dsimp only [ctx, valSize]; omega
    have hval_ist : valSize innerSt ≤ 4 * w.length + 2 * F + 20 := by
      dsimp only [innerSt, valSize]; omega
    exact ⟨_, by
      dsimp only [stepW, advInnerStepProg]
      exact evalProg_mono (g₂ := facB + 100 * w.length + 60 * F + 240) (by
        simp only [valSize, hloglim, hl1] at hval_ctx hval_ist ⊢; omega) hmk⟩
  have hctx0 := evalProg_prim_spec O .fst v0
  have hlim0 := evalProg_prim_spec O .snd v0
  simp only [evalPrim, v0] at hctx0 hlim0
  have hc0 := evalProg_constVal_spec O (.nat 0) v0
  obtain ⟨r00, h00⟩ := evalProg_mkPair_spec hc0 hc0
  obtain ⟨rinit1, hinit1⟩ := evalProg_mkPair_spec hctx0 h00
  obtain ⟨rinit, hinit⟩ := evalProg_mkPair_spec hlim0 hinit1
  have hfst0 := evalProg_prim_spec O .fst (stAt 0)
  simp only [evalPrim] at hfst0
  obtain ⟨rit, hit⟩ := evalIter_run_of_step stAt lim hstep
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hfst0 hit
  change evalProg O _ _ (.pair (.nat lim) (.pair ctx (.pair (.nat 0) (.nat 0)))) = _ at hloop
  obtain ⟨rfin, hfin⟩ := evalProg_comp_spec hinit hloop
  obtain ⟨rs1, hs1⟩ := evalProg_unPrim_spec (op := .snd) hfin
  obtain ⟨rs2, hs2⟩ := evalProg_unPrim_spec (op := .snd) hs1
  obtain ⟨rs3, hs3⟩ := evalProg_unPrim_spec (op := .snd) hs2
  simp only [evalPrim, stAt] at hs1 hs2 hs3
  have hlogsm : Nat.log2 (sumAt lim) ≤ w.length + F + 1 :=
    (log2_le_of_le (hsumAt_le lim le_rfl)).trans (by rw [Nat.log2_two_pow])
  have hval_ctx : valSize ctx ≤ 3 * w.length + 10 := by dsimp only [ctx, valSize]; omega
  have hval_v0 : valSize v0 ≤ 3 * w.length + F + 15 := by dsimp only [v0, valSize]; omega
  have htot : lim * (facB + 100 * w.length + 60 * F + 240 + 1) + 80 * w.length + 40 * F + 200 ≤
      (lim + 1) * (facB + 120 * w.length + 80 * F + 300) := by nlinarith
  exact ⟨_, by
    dsimp only [advInnerProg]
    exact evalProg_mono (g₂ := (lim + 1) * (facB + 120 * w.length + 80 * F + 300)) (by
      simp only [valSize, hloglim, hl0] at hval_ctx hval_v0 ⊢; omega) hs3⟩

private theorem eval_advBlockNumProg {f : ℕ → ℕ} (w : Word) {m : ℕ}
    (hm : m ≤ Nat.log2 w.length + 1) :
    let F := f m
    let facB := (w.length + 1) * (400 * w.length + 120 * F + 1400)
    let innB := (2 ^ (F + 1) + 1) * (facB + 120 * w.length + 80 * F + 300)
    ∃ r, evalProg (totalOracle emptyOracle)
      ((m + 1) * (innB + 160 * w.length + 100 * F + 400))
      advBlockNumProg (.pair (.pair (.word w) (.nat m)) (.nat (2 ^ (F + 1)))) =
      some (.done (.nat (advBlockNum f m w)), r) := by
  dsimp only
  let O := totalOracle emptyOracle
  set F := f m
  set lim := 2 ^ (F + 1)
  set facB := (w.length + 1) * (400 * w.length + 120 * F + 1400)
  set innB := (lim + 1) * (facB + 120 * w.length + 80 * F + 300)
  set v0 : LutzVal := .pair (.pair (.word w) (.nat m)) (.nat lim)
  have hlogw : Nat.log2 w.length ≤ w.length := Nat.log2_le_self _
  have hm_le : m ≤ w.length + 1 := by omega
  have hlogm : Nat.log2 m ≤ w.length + 1 := (Nat.log2_le_self _).trans hm_le
  have hloglim : Nat.log2 lim = F + 1 := Nat.log2_two_pow
  have hl0 : Nat.log2 0 = 0 := by decide
  have hl1 : Nat.log2 1 = 0 := by decide
  let sumAt : ℕ → ℕ := fun k =>
    ((List.range k).map fun e => advInnerNum f e m w * 2 ^ (m - 1 - e)).sum
  have hsumAt_le : ∀ k ≤ m, sumAt k ≤ 2 ^ (m + w.length + F + 1) := by
    intro k hk
    have h1 : sumAt k ≤ advBlockNum f m w := by
      unfold advBlockNum; dsimp only [sumAt]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      exact Nat.le_add_right_of_le (by
        rw [hd, List.range_add, List.map_append, List.sum_append]; exact Nat.le_add_right _ _)
    exact h1.trans (advBlockNum_le f m w)
  let stAt : ℕ → LutzVal := fun k => .pair v0 (.pair (.nat k) (.nat (sumAt k)))
  have hstep : ∀ k < m, ∃ r, evalProg O (innB + 140 * w.length + 80 * F + 320)
      advBlockStepProg (stAt k) = some (.done (stAt (k + 1)), r) := by
    intro k hk
    have hctx := evalProg_prim_spec O .fst (stAt k)
    have hst := evalProg_prim_spec O .snd (stAt k)
    simp only [evalPrim, stAt] at hctx hst
    obtain ⟨rwm, hwm⟩ := evalProg_unPrim_spec (op := .fst) hctx
    obtain ⟨rlim, hlim⟩ := evalProg_unPrim_spec (op := .snd) hctx
    simp only [evalPrim, v0] at hwm hlim
    obtain ⟨rwP, hwP⟩ := evalProg_unPrim_spec (op := .fst) hwm
    obtain ⟨rmP, hmP⟩ := evalProg_unPrim_spec (op := .snd) hwm
    obtain ⟨reP, heP⟩ := evalProg_unPrim_spec (op := .fst) hst
    obtain ⟨rsmP, hsmP⟩ := evalProg_unPrim_spec (op := .snd) hst
    simp only [evalPrim] at hwP hmP heP hsmP
    obtain ⟨rwe, hwe⟩ := evalProg_mkPair_spec hwP heP
    obtain ⟨rwem, hwem⟩ := evalProg_mkPair_spec hwe hmP
    obtain ⟨rarg, harg⟩ := evalProg_mkPair_spec hwem hlim
    obtain ⟨rinn0, hinn0⟩ := eval_advInnerProg (f := f) w hm hk
    change evalProg O innB advInnerProg _ = _ at hinn0
    obtain ⟨rinn, hinn⟩ := evalProg_comp_spec harg hinn0
    have hc1 := evalProg_constVal_spec O (.nat 1) (stAt k)
    obtain ⟨rm1, hm1⟩ := evalProg_binPrim_spec (op := .natSub) hmP hc1
    simp only [evalPrim] at hm1
    obtain ⟨rexp, hexp⟩ := evalProg_binPrim_spec (op := .natSub) hm1 heP
    simp only [evalPrim] at hexp
    obtain ⟨rwt, hwt⟩ := evalProg_unPrim_spec (op := .natPow2) hexp
    simp only [evalPrim] at hwt
    obtain ⟨rterm, hterm⟩ := evalProg_binPrim_spec (op := .natMul) hinn hwt
    simp only [evalPrim] at hterm
    obtain ⟨rsum', hsum'⟩ := evalProg_binPrim_spec (op := .natAdd) hsmP hterm
    simp only [evalPrim] at hsum'
    obtain ⟨rk1, hk1⟩ := evalProg_binPrim_spec (op := .natAdd) heP hc1
    simp only [evalPrim] at hk1
    obtain ⟨rp1, hp1⟩ := evalProg_mkPair_spec hk1 hsum'
    obtain ⟨rp2, hp2⟩ := evalProg_mkPair_spec hctx hp1
    have hsum_succ : sumAt (k + 1) = sumAt k + advInnerNum f k m w * 2 ^ (m - 1 - k) := by
      dsimp only [sumAt]; rw [List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    rw [← hsum_succ] at hp2
    have hlogk : Nat.log2 k ≤ w.length := (Nat.log2_le_self _).trans (by omega)
    have hlogk1 : Nat.log2 (k + 1) ≤ w.length + 1 := (Nat.log2_le_self _).trans (by omega)
    have hlogm1 : Nat.log2 (m - 1) ≤ w.length + 1 := (Nat.log2_le_self _).trans (by omega)
    have hlogexp : Nat.log2 (m - 1 - k) ≤ w.length + 1 := (Nat.log2_le_self _).trans (by omega)
    have hlogwt : Nat.log2 (2 ^ (m - 1 - k)) = m - 1 - k := Nat.log2_two_pow
    have hloginn : Nat.log2 (advInnerNum f k m w) ≤ w.length + F + 1 :=
      (log2_le_of_le (advInnerNum_le f k m w)).trans (by rw [Nat.log2_two_pow])
    have hlogterm : Nat.log2 (advInnerNum f k m w * 2 ^ (m - 1 - k)) ≤ 2 * w.length + F + 2 := by
      have h1 : advInnerNum f k m w * 2 ^ (m - 1 - k) ≤ 2 ^ (w.length + F + 1 + (m - 1 - k)) := by
        rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (advInnerNum_le f k m w)
      exact (log2_le_of_le h1).trans (by rw [Nat.log2_two_pow]; omega)
    have hlogsk : Nat.log2 (sumAt k) ≤ 2 * w.length + F + 2 :=
      (log2_le_of_le (hsumAt_le k (by omega))).trans (by rw [Nat.log2_two_pow]; omega)
    have hlogsk1 : Nat.log2 (sumAt (k + 1)) ≤ 2 * w.length + F + 2 :=
      (log2_le_of_le (hsumAt_le (k + 1) (by omega))).trans (by rw [Nat.log2_two_pow]; omega)
    have hv0 : valSize v0 ≤ 2 * w.length + F + 10 := by dsimp only [v0, valSize]; omega
    exact ⟨_, by
      dsimp only [advBlockStepProg]
      exact evalProg_mono (g₂ := innB + 140 * w.length + 80 * F + 320) (by
        simp only [valSize, hloglim, hlogwt, hl1] at hv0 ⊢; omega) hp2⟩
  have hid := evalProg_id_spec O v0
  have hc0 := evalProg_constVal_spec O (.nat 0) v0
  have hlimP := evalProg_prim_spec O .snd v0
  simp only [evalPrim, v0] at hlimP
  obtain ⟨r00, h00⟩ := evalProg_mkPair_spec hc0 hc0
  obtain ⟨rinit, hinit⟩ := evalProg_mkPair_spec hid h00
  have hfst0 := evalProg_prim_spec O .fst (stAt 0)
  simp only [evalPrim, stAt] at hfst0
  obtain ⟨rwm0, hwm0⟩ := evalProg_unPrim_spec (op := .fst) hfst0
  simp only [evalPrim, v0] at hwm0
  obtain ⟨rm0, hm0⟩ := evalProg_unPrim_spec (op := .snd) hwm0
  simp only [evalPrim] at hm0
  obtain ⟨rit, hit⟩ := evalIter_run_of_step stAt m hstep
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hm0 hit
  change evalProg O _ _ (.pair v0 (.pair (.nat 0) (.nat 0))) = _ at hloop
  obtain ⟨rfin, hfin⟩ := evalProg_comp_spec hinit hloop
  obtain ⟨rs1, hs1⟩ := evalProg_unPrim_spec (op := .snd) hfin
  obtain ⟨rs2, hs2⟩ := evalProg_unPrim_spec (op := .snd) hs1
  simp only [evalPrim, stAt] at hs1 hs2
  obtain ⟨radd, hadd⟩ := evalProg_binPrim_spec (op := .natAdd) hs2 hlimP
  simp only [evalPrim] at hadd
  have hlogsm : Nat.log2 (sumAt m) ≤ 2 * w.length + F + 2 :=
    (log2_le_of_le (hsumAt_le m le_rfl)).trans (by rw [Nat.log2_two_pow]; omega)
  have hlogbn : Nat.log2 (sumAt m + lim) ≤ 2 * w.length + F + 2 := by
    have : sumAt m + lim ≤ 2 ^ (m + w.length + F + 1) := advBlockNum_le f m w
    exact (log2_le_of_le this).trans (by rw [Nat.log2_two_pow]; omega)
  have hv0 : valSize v0 ≤ 2 * w.length + F + 10 := by dsimp only [v0, valSize]; omega
  have htot : m * (innB + 140 * w.length + 80 * F + 320 + 1) + 80 * w.length + 40 * F + 200 ≤
      (m + 1) * (innB + 160 * w.length + 100 * F + 400) := by nlinarith
  exact ⟨_, by
    dsimp only [advBlockNumProg]
    exact evalProg_mono (g₂ := (m + 1) * (innB + 160 * w.length + 100 * F + 400)) (by
      simp only [valSize, hloglim, hl0] at hv0 ⊢; omega) hadd⟩

private theorem eval_advMixProg {f : ℕ → ℕ} (hf : Monotone f) {fProg : LutzProg} {fB : ℕ}
    (w : Word)
    (hfProg : ∀ m ≤ Nat.log2 w.length + 1, ∃ r,
      evalProg (totalOracle emptyOracle) fB fProg (.nat m) = some (.done (.nat (f m)), r)) :
    let K := Nat.log2 w.length + 1
    let FK := f K
    let facB := (w.length + 1) * (400 * w.length + 120 * FK + 1400)
    let innB := (2 ^ (FK + 1) + 1) * (facB + 120 * w.length + 80 * FK + 300)
    let bnB := (K + 1) * (innB + 160 * w.length + 100 * FK + 400)
    runRat emptyOracle ((K + 1) * (bnB + 3 * fB + 500 * w.length + 300 * FK + 1000))
      (advMixProg fProg) w = some ((advMixMart f).val w) := by
  dsimp only
  let O := totalOracle emptyOracle
  set K := Nat.log2 w.length + 1
  set FK := f K
  set facB := (w.length + 1) * (400 * w.length + 120 * FK + 1400)
  set innB := (2 ^ (FK + 1) + 1) * (facB + 120 * w.length + 80 * FK + 300)
  set bnB := (K + 1) * (innB + 160 * w.length + 100 * FK + 400)
  set D := 2 * K + FK + 1
  have hlogw : Nat.log2 w.length ≤ w.length := Nat.log2_le_self _
  have hK_le : K ≤ w.length + 1 := by omega
  have hlogK : Nat.log2 K ≤ w.length + 1 := (Nat.log2_le_self _).trans hK_le
  have hlog2K : Nat.log2 (2 * K) ≤ 2 * w.length + 2 := (Nat.log2_le_self _).trans (by omega)
  have hlogFK : Nat.log2 FK ≤ FK := Nat.log2_le_self _
  have hlogD : Nat.log2 D ≤ 2 * w.length + FK + 3 := (Nat.log2_le_self _).trans (by omega)
  have hl0 : Nat.log2 0 = 0 := by decide
  have hl1 : Nat.log2 1 = 0 := by decide
  have hl2 : Nat.log2 2 = 1 := by decide
  let sumAt : ℕ → ℕ := fun k =>
    ((List.range k).map fun m => advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2))).sum
  have hsumAt_le : ∀ k ≤ K, sumAt k ≤ 2 ^ (w.length + 3 * K + FK + 3) := by
    intro k hk
    have h1 : sumAt k ≤ advMixNum f w := by
      unfold advMixNum; dsimp only [sumAt]
      change ((List.range k).map fun m => advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2))).sum ≤
        ((List.range K).map fun m => advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2))).sum +
        2 ^ (K + FK + 1)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      exact Nat.le_add_right_of_le (by
        rw [hd, List.range_add, List.map_append, List.sum_append]; exact Nat.le_add_right _ _)
    exact h1.trans (advMixNum_le hf w)
  let stAt : ℕ → LutzVal := fun k =>
    .pair (.pair (.pair (.word w) (.nat K)) (.nat FK)) (.pair (.nat k) (.nat (sumAt k)))
  have hstep : ∀ m < K, ∃ r, evalProg O (bnB + 2 * fB + 400 * w.length + 240 * FK + 800)
      (advMixStepProg fProg) (stAt m) = some (.done (stAt (m + 1)), r) := by
    intro m hm
    have hfm_le : f m ≤ FK := hf (by omega)
    have hctx := evalProg_prim_spec O .fst (stAt m)
    have hst := evalProg_prim_spec O .snd (stAt m)
    simp only [evalPrim, stAt] at hctx hst
    obtain ⟨rwK, hwK⟩ := evalProg_unPrim_spec (op := .fst) hctx
    obtain ⟨rfKP, hfKP⟩ := evalProg_unPrim_spec (op := .snd) hctx
    simp only [evalPrim] at hwK hfKP
    obtain ⟨rwP, hwP⟩ := evalProg_unPrim_spec (op := .fst) hwK
    obtain ⟨rkP, hkP⟩ := evalProg_unPrim_spec (op := .snd) hwK
    obtain ⟨rmP, hmP⟩ := evalProg_unPrim_spec (op := .fst) hst
    obtain ⟨rsmP, hsmP⟩ := evalProg_unPrim_spec (op := .snd) hst
    simp only [evalPrim] at hwP hkP hmP hsmP
    obtain ⟨rfm0, hfm0⟩ := hfProg m (by omega)
    obtain ⟨rfm, hfm⟩ := evalProg_comp_spec hmP hfm0
    have hc1 := evalProg_constVal_spec O (.nat 1) (stAt m)
    have hc2 := evalProg_constVal_spec O (.nat 2) (stAt m)
    obtain ⟨rfm1, hfm1⟩ := evalProg_binPrim_spec (op := .natAdd) hfm hc1
    simp only [evalPrim] at hfm1
    obtain ⟨rlim, hlim⟩ := evalProg_unPrim_spec (op := .natPow2) hfm1
    simp only [evalPrim] at hlim
    obtain ⟨rwm, hwm⟩ := evalProg_mkPair_spec hwP hmP
    obtain ⟨rarg, harg⟩ := evalProg_mkPair_spec hwm hlim
    obtain ⟨rbn0, hbn0⟩ := eval_advBlockNumProg (f := f) w (m := m) (by omega)
    have hbn0_le : (m + 1) *
        ((2 ^ (f m + 1) + 1) *
          ((w.length + 1) * (400 * w.length + 120 * f m + 1400) + 120 * w.length + 80 * f m + 300) +
          160 * w.length + 100 * f m + 400) ≤ bnB := by
      dsimp only [bnB, innB, facB]
      apply Nat.mul_le_mul (by omega)
      have hfac_m : (w.length + 1) * (400 * w.length + 120 * f m + 1400) ≤
          (w.length + 1) * (400 * w.length + 120 * FK + 1400) :=
        Nat.mul_le_mul_left _ (by omega)
      have hpow_m : 2 ^ (f m + 1) + 1 ≤ 2 ^ (FK + 1) + 1 :=
        Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
      have hinn_m : (2 ^ (f m + 1) + 1) *
          ((w.length + 1) * (400 * w.length + 120 * f m + 1400) + 120 * w.length + 80 * f m + 300) ≤
          (2 ^ (FK + 1) + 1) *
          ((w.length + 1) * (400 * w.length + 120 * FK + 1400) + 120 * w.length + 80 * FK + 300) :=
        Nat.mul_le_mul hpow_m (by omega)
      omega
    have hbn0' := evalProg_mono hbn0_le hbn0
    obtain ⟨rbn, hbn⟩ := evalProg_comp_spec harg hbn0'
    obtain ⟨r2K, h2K⟩ := evalProg_binPrim_spec (op := .natMul) hc2 hkP
    simp only [evalPrim] at h2K
    obtain ⟨r2Kf, h2Kf⟩ := evalProg_binPrim_spec (op := .natAdd) h2K hfKP
    simp only [evalPrim] at h2Kf
    obtain ⟨rlhs, hlhs⟩ := evalProg_binPrim_spec (op := .natAdd) h2Kf hc1
    simp only [evalPrim] at hlhs
    obtain ⟨r2m, h2m⟩ := evalProg_binPrim_spec (op := .natMul) hc2 hmP
    simp only [evalPrim] at h2m
    obtain ⟨r2mf, h2mf⟩ := evalProg_binPrim_spec (op := .natAdd) h2m hfm
    simp only [evalPrim] at h2mf
    obtain ⟨rrhs, hrhs⟩ := evalProg_binPrim_spec (op := .natAdd) h2mf hc2
    simp only [evalPrim] at hrhs
    obtain ⟨rexp, hexp⟩ := evalProg_binPrim_spec (op := .natSub) hlhs hrhs
    simp only [evalPrim] at hexp
    obtain ⟨rsh, hsh⟩ := evalProg_unPrim_spec (op := .natPow2) hexp
    simp only [evalPrim] at hsh
    obtain ⟨rterm, hterm⟩ := evalProg_binPrim_spec (op := .natMul) hbn hsh
    simp only [evalPrim] at hterm
    obtain ⟨rsum', hsum'⟩ := evalProg_binPrim_spec (op := .natAdd) hsmP hterm
    simp only [evalPrim] at hsum'
    obtain ⟨rm1, hm1⟩ := evalProg_binPrim_spec (op := .natAdd) hmP hc1
    simp only [evalPrim] at hm1
    obtain ⟨rp1, hp1⟩ := evalProg_mkPair_spec hm1 hsum'
    obtain ⟨rp2, hp2⟩ := evalProg_mkPair_spec hctx hp1
    have hsum_succ : sumAt (m + 1) = sumAt m + advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2)) := by
      dsimp only [sumAt]; rw [List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    rw [← hsum_succ] at hp2
    have hlogm : Nat.log2 m ≤ w.length + 1 := (Nat.log2_le_self _).trans (by omega)
    have hlogm1 : Nat.log2 (m + 1) ≤ w.length + 1 := (Nat.log2_le_self _).trans (by omega)
    have hlogfm : Nat.log2 (f m) ≤ FK := (Nat.log2_le_self _).trans hfm_le
    have hlogfm1 : Nat.log2 (f m + 1) ≤ FK + 1 := (Nat.log2_le_self _).trans (by omega)
    have hloglim : Nat.log2 (2 ^ (f m + 1)) = f m + 1 := Nat.log2_two_pow
    have hlog2m : Nat.log2 (2 * m) ≤ 2 * w.length + 2 := (Nat.log2_le_self _).trans (by omega)
    have hlog2mf : Nat.log2 (2 * m + f m) ≤ 2 * w.length + FK + 2 :=
      (Nat.log2_le_self _).trans (by omega)
    have hlog2mf2 : Nat.log2 (2 * m + f m + 2) ≤ 2 * w.length + FK + 4 :=
      (Nat.log2_le_self _).trans (by omega)
    have hlog2Kf : Nat.log2 (2 * K + FK) ≤ 2 * w.length + FK + 2 :=
      (Nat.log2_le_self _).trans (by omega)
    have hlogexp : Nat.log2 (D - (2 * m + f m + 2)) ≤ 2 * w.length + FK + 3 :=
      (Nat.log2_le_self _).trans (by omega)
    have hlogsh : Nat.log2 (2 ^ (D - (2 * m + f m + 2))) = D - (2 * m + f m + 2) := Nat.log2_two_pow
    have hlogbn : Nat.log2 (advBlockNum f m w) ≤ 2 * w.length + FK + 2 :=
      (log2_le_of_le (advBlockNum_le f m w)).trans (by rw [Nat.log2_two_pow]; omega)
    have hlogterm : Nat.log2 (advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2))) ≤
        3 * w.length + FK + 4 := by
      have h1 : advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2)) ≤ 2 ^ (w.length + D) := by
        calc advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2))
            ≤ 2 ^ (m + w.length + f m + 1) * 2 ^ (D - (2 * m + f m + 2)) :=
              Nat.mul_le_mul_right _ (advBlockNum_le f m w)
          _ = 2 ^ (m + w.length + f m + 1 + (D - (2 * m + f m + 2))) := (Nat.pow_add 2 _ _).symm
          _ ≤ 2 ^ (w.length + D) := Nat.pow_le_pow_right (by decide) (by omega)
      exact (log2_le_of_le h1).trans (by rw [Nat.log2_two_pow]; omega)
    have hlogsm : Nat.log2 (sumAt m) ≤ 4 * w.length + FK + 6 :=
      (log2_le_of_le (hsumAt_le m (by omega))).trans (by rw [Nat.log2_two_pow]; omega)
    have hlogsm1 : Nat.log2 (sumAt (m + 1)) ≤ 4 * w.length + FK + 6 :=
      (log2_le_of_le (hsumAt_le (m + 1) (by omega))).trans (by rw [Nat.log2_two_pow]; omega)
    have hD_eq : 2 * K + FK + 1 = D := rfl
    exact ⟨_, by
      dsimp only [advMixStepProg]
      exact evalProg_mono (g₂ := bnB + 2 * fB + 400 * w.length + 240 * FK + 800) (by
        simp only [hD_eq, valSize, hloglim, hlogsh, hl1, hl2]; omega) hp2⟩
  have hid := evalProg_id_spec O (.word w)
  have hwl := evalProg_prim_spec O .wordLen (.word w)
  simp only [evalPrim] at hwl
  obtain ⟨rlw, hlw⟩ := evalProg_unPrim_spec (op := .natLog2) hwl
  simp only [evalPrim] at hlw
  have hc0 := evalProg_constVal_spec O (.nat 0) (.word w)
  have hc1 := evalProg_constVal_spec O (.nat 1) (.word w)
  have hc2 := evalProg_constVal_spec O (.nat 2) (.word w)
  obtain ⟨rkP, hkP⟩ := evalProg_binPrim_spec (op := .natAdd) hlw hc1
  simp only [evalPrim] at hkP
  obtain ⟨rfK0, hfK0⟩ := hfProg K le_rfl
  obtain ⟨rfKP, hfKP⟩ := evalProg_comp_spec hkP hfK0
  obtain ⟨rwK, hwK⟩ := evalProg_mkPair_spec hid hkP
  obtain ⟨rctx, hctx⟩ := evalProg_mkPair_spec hwK hfKP
  obtain ⟨r00, h00⟩ := evalProg_mkPair_spec hc0 hc0
  obtain ⟨rinit, hinit⟩ := evalProg_mkPair_spec hctx h00
  have hfst0 := evalProg_prim_spec O .fst (stAt 0)
  simp only [evalPrim, stAt] at hfst0
  obtain ⟨rwK0, hwK0⟩ := evalProg_unPrim_spec (op := .fst) hfst0
  simp only [evalPrim] at hwK0
  obtain ⟨rk0, hk0⟩ := evalProg_unPrim_spec (op := .snd) hwK0
  simp only [evalPrim] at hk0
  obtain ⟨rit, hit⟩ := evalIter_run_of_step stAt K hstep
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hk0 hit
  change evalProg O _ _
    (.pair (.pair (.pair (.word w) (.nat K)) (.nat FK)) (.pair (.nat 0) (.nat 0))) = _ at hloop
  obtain ⟨rfin, hfin⟩ := evalProg_comp_spec hinit hloop
  obtain ⟨rs1, hs1⟩ := evalProg_unPrim_spec (op := .snd) hfin
  obtain ⟨rs2, hs2⟩ := evalProg_unPrim_spec (op := .snd) hs1
  simp only [evalPrim, stAt] at hs1 hs2
  obtain ⟨rkf, hkf⟩ := evalProg_binPrim_spec (op := .natAdd) hkP hfKP
  simp only [evalPrim] at hkf
  obtain ⟨rkf1, hkf1⟩ := evalProg_binPrim_spec (op := .natAdd) hkf hc1
  simp only [evalPrim] at hkf1
  obtain ⟨rtail, htail⟩ := evalProg_unPrim_spec (op := .natPow2) hkf1
  simp only [evalPrim] at htail
  obtain ⟨rnum, hnum⟩ := evalProg_binPrim_spec (op := .natAdd) hs2 htail
  simp only [evalPrim] at hnum
  obtain ⟨r2K, h2K⟩ := evalProg_binPrim_spec (op := .natMul) hc2 hkP
  simp only [evalPrim] at h2K
  obtain ⟨r2Kf, h2Kf⟩ := evalProg_binPrim_spec (op := .natAdd) h2K hfKP
  simp only [evalPrim] at h2Kf
  obtain ⟨rD, hD⟩ := evalProg_binPrim_spec (op := .natAdd) h2Kf hc1
  simp only [evalPrim] at hD
  obtain ⟨rden, hden⟩ := evalProg_unPrim_spec (op := .natPow2) hD
  simp only [evalPrim] at hden
  obtain ⟨rrat, hrat⟩ := evalProg_binPrim_spec (op := .ratMk) hnum hden
  simp only [evalPrim] at hrat
  have hlog2_w : Nat.log2 (Nat.log2 w.length) ≤ w.length := (Nat.log2_le_self _).trans hlogw
  have hlogkf : Nat.log2 (K + FK) ≤ w.length + FK + 1 := (Nat.log2_le_self _).trans (by omega)
  have hlogkf1 : Nat.log2 (K + FK + 1) ≤ w.length + FK + 2 := (Nat.log2_le_self _).trans (by omega)
  have hlog2Kf : Nat.log2 (2 * K + FK) ≤ 2 * w.length + FK + 2 :=
    (Nat.log2_le_self _).trans (by omega)
  have hlogsmK : Nat.log2 (sumAt K) ≤ 4 * w.length + FK + 6 :=
    (log2_le_of_le (hsumAt_le K le_rfl)).trans (by rw [Nat.log2_two_pow]; omega)
  have hlognum : Nat.log2 (sumAt K + 2 ^ (K + FK + 1)) ≤ 4 * w.length + FK + 6 := by
    have h1 : sumAt K + 2 ^ (K + FK + 1) ≤ 2 ^ (w.length + 3 * K + FK + 3) := advMixNum_le hf w
    exact (log2_le_of_le h1).trans (by rw [Nat.log2_two_pow]; omega)
  have hlog_tail : Nat.log2 (2 ^ (K + FK + 1)) = K + FK + 1 := Nat.log2_two_pow
  have hlog_den : Nat.log2 (2 ^ D) = D := Nat.log2_two_pow
  have hval_rat : valSize (.rat (((sumAt K + 2 ^ (K + FK + 1) : ℕ) : ℚ) /
      ((2 ^ D : ℕ) : ℚ))) ≤ 7 * w.length + 2 * FK + 18 := by
    have h1 := valSize_rat_div (sumAt K + 2 ^ (K + FK + 1)) (2 ^ D)
    rw [hlog_den] at h1; omega
  have htot : K * (bnB + 2 * fB + 400 * w.length + 240 * FK + 800 + 1) +
      3 * fB + 260 * w.length + 160 * FK + 600 ≤
      (K + 1) * (bnB + 3 * fB + 500 * w.length + 300 * FK + 1000) := by
    have hK1 : 1 ≤ K := by omega
    nlinarith
  have hK_eq : Nat.log2 w.length + 1 = K := rfl
  have hFK_eq : f K = FK := rfl
  have hD_eq : 2 * K + FK + 1 = D := rfl
  have hfinal := evalProg_mono (g₂ := (K + 1) * (bnB + 3 * fB + 500 * w.length + 300 * FK + 1000)) (by
    simp only [hK_eq, hFK_eq, hD_eq]
    simp only [valSize] at hval_rat
    simp only [valSize, hlog_tail, hlog_den, hl0, hl1, hl2]; omega) hrat
  unfold runRat runVal advMixProg; dsimp only
  rw [advMixMart_val_eq_div hf]
  change (match match evalProg O _ _ (.word w) with
    | some (.done out, _) => some out | _ => none with
    | some (.rat q) => some q | _ => none) =
    some ((advMixNum f w : ℚ) / ((2 ^ D : ℕ) : ℚ))
  rw [hfinal]; rfl

private lemma advMixBud_le_simple (n fK fB : ℕ) :
    let K := Nat.log2 n + 1
    let facB := (n + 1) * (400 * n + 120 * fK + 1400)
    let innB := (2 ^ (fK + 1) + 1) * (facB + 120 * n + 80 * fK + 300)
    let bnB := (K + 1) * (innB + 160 * n + 100 * fK + 400)
    (K + 1) * (bnB + 3 * fB + 500 * n + 300 * fK + 1000) ≤
    (n + 2) ^ 2 * (2 ^ (fK + 1) + 1) * (3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1000) := by
  dsimp only
  set K := Nat.log2 n + 1
  set facB := (n + 1) * (400 * n + 120 * fK + 1400)
  set innB := (2 ^ (fK + 1) + 1) * (facB + 120 * n + 80 * fK + 300)
  set bnB := (K + 1) * (innB + 160 * n + 100 * fK + 400)
  have hlog : Nat.log2 n ≤ n := Nat.log2_le_self _
  have hK : K + 1 ≤ n + 2 := by omega
  have hKpos : 1 ≤ K + 1 := by omega
  have hpow : 1 ≤ 2 ^ (fK + 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hA : facB + 120 * n + 80 * fK + 300 + (160 * n + 100 * fK + 400) +
      (500 * n + 300 * fK) ≤ (n + 1) * (1200 * n + 600 * fK + 4000) := by
    dsimp only [facB]; nlinarith
  have hB : innB + (160 * n + 100 * fK + 400) + (500 * n + 300 * fK) ≤
      (2 ^ (fK + 1) + 1) * ((n + 1) * (1200 * n + 600 * fK + 4000)) := by
    have hmul := Nat.mul_le_mul_left (2 ^ (fK + 1) + 1) hA
    have hexp : (2 ^ (fK + 1) + 1) * (facB + 120 * n + 80 * fK + 300 + (160 * n + 100 * fK + 400) +
        (500 * n + 300 * fK)) = innB + (2 ^ (fK + 1) + 1) * ((160 * n + 100 * fK + 400) +
        (500 * n + 300 * fK)) := by dsimp only [innB]; ring
    have hge := Nat.le_mul_of_pos_left ((160 * n + 100 * fK + 400) + (500 * n + 300 * fK)) hpow
    linarith only [hmul, hexp, hge]
  have hC : 3 * fB + 1000 ≤ (K + 1) * ((2 ^ (fK + 1) + 1) * (3 * fB + 1000)) :=
    (Nat.le_mul_of_pos_left _ hpow).trans (Nat.le_mul_of_pos_left _ hKpos)
  have h3 : bnB + 3 * fB + 500 * n + 300 * fK + 1000 ≤
      (K + 1) * ((2 ^ (fK + 1) + 1) * (3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1000)) := by
    have hbn_le : bnB + (500 * n + 300 * fK) ≤
        (K + 1) * (innB + (160 * n + 100 * fK + 400) + (500 * n + 300 * fK)) := by
      dsimp only [bnB]
      have hge := Nat.le_mul_of_pos_left (500 * n + 300 * fK) hKpos
      have hexp : (K + 1) * (innB + (160 * n + 100 * fK + 400) + (500 * n + 300 * fK)) =
          (K + 1) * (innB + 160 * n + 100 * fK + 400) + (K + 1) * (500 * n + 300 * fK) := by ring
      linarith only [hge, hexp]
    have hbn_le2 := hbn_le.trans (Nat.mul_le_mul_left (K + 1) hB)
    have hdist : (K + 1) * ((2 ^ (fK + 1) + 1) *
        (3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1000)) =
        (K + 1) * ((2 ^ (fK + 1) + 1) * ((n + 1) * (1200 * n + 600 * fK + 4000))) +
        (K + 1) * ((2 ^ (fK + 1) + 1) * (3 * fB + 1000)) := by ring
    linarith only [hbn_le2, hC, hdist]
  have h4 := Nat.mul_le_mul_left (K + 1) h3
  have h5 : (K + 1) * ((K + 1) *
      ((2 ^ (fK + 1) + 1) * (3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1000))) =
      (K + 1) ^ 2 * (2 ^ (fK + 1) + 1) *
        (3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1000) := by ring
  rw [h5] at h4
  have hK2 : (K + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left hK 2
  exact h4.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK2))

private def mulConstProg (c : ℕ) : LutzProg :=
  .comp (.mkPair (.constVal (.nat c)) .id) (.prim .natMul)

private theorem isOracleFree_mulConstProg (c : ℕ) : isOracleFree (mulConstProg c) = true := by
  simp [mulConstProg, isOracleFree]

private theorem eval_mulConstProg (c n : ℕ) :
    ∃ r, evalProg (totalOracle emptyOracle) (4 * Nat.log2 c + 4 * Nat.log2 n + 20)
      (mulConstProg c) (.nat n) = some (.done (.nat (c * n)), r) := by
  let O := totalOracle emptyOracle
  have hc := evalProg_constVal_spec O (.nat c) (.nat n)
  have hi := evalProg_id_spec O (.nat n)
  obtain ⟨r, hr⟩ := evalProg_binPrim_spec (op := .natMul) hc hi
  simp only [evalPrim] at hr
  have hlog : Nat.log2 (c * n) ≤ Nat.log2 c + Nat.log2 n + 1 := log2_mul_le_sum c n
  exact ⟨_, by
    dsimp only [mulConstProg]
    exact evalProg_mono (g₂ := 4 * Nat.log2 c + 4 * Nat.log2 n + 20)
      (by simp only [valSize]; omega) hr⟩

/-- `P/linear(c)` has `p`-measure zero (`μ_p(P/linear(c)) = 0`, Lutz 1997): for every fixed
linear advice slope `c`, a single polynomial-time advice block-mixture martingale succeeds
on all languages in `P/linear(c)`. -/
theorem lutz97_plinear_has_p_measure_zero (c : ℕ) :
    HasPMeasureZero {L : Lang | InPLinear c L} := by
  have hf_mono : Monotone (fun m => c * m) := fun _ _ h => Nat.mul_le_mul_left c h
  let Cbud : ℕ := 2 ^ (c + 1) * (10000 * c + 200000)
  let d : PTimeMartingale :=
    { toMartingale := advMixMart (fun m => c * m)
      prog := advMixProg (mulConstProg c)
      bound := ⟨Cbud, c + 5⟩
      oracleFree := isOracleFree_advMixProg (isOracleFree_mulConstProg c)
      computes := fun w => by
        set n := w.length
        set N := n + 1
        set K := Nat.log2 n + 1
        set fB := 4 * Nat.log2 c + 4 * (n + 1) + 20
        have hfP : ∀ m ≤ K, ∃ r, evalProg (totalOracle emptyOracle) fB
            (mulConstProg c) (.nat m) = some (.done (.nat (c * m)), r) := fun m hm => by
          obtain ⟨r, hr⟩ := eval_mulConstProg c m
          have hlogw : Nat.log2 n ≤ n := Nat.log2_le_self _
          have hlogm : Nat.log2 m ≤ n + 1 := (Nat.log2_le_self _).trans (by omega)
          exact ⟨_, evalProg_mono (g₂ := fB) (by dsimp only [fB]; omega) hr⟩
        have hrun := eval_advMixProg hf_mono w hfP
        have hsimp := advMixBud_le_simple n (c * K) fB
        have hN1 : 1 ≤ N := by omega
        have hlogw : Nat.log2 n ≤ n := Nat.log2_le_self _
        have hlogc : Nat.log2 c ≤ c := Nat.log2_le_self _
        have hK_le : K ≤ N := by omega
        have h2logn : 2 ^ Nat.log2 n ≤ N := by
          cases hn : n with
          | zero => simp [N]
          | succ k =>
            have h := Nat.log2_self_le (show k + 1 ≠ 0 by omega)
            dsimp only [N]; omega
        have hpow_le : 2 ^ (c * K + 1) + 1 ≤ 2 ^ (c + 2) * N ^ c := by
          have heq : c * K + 1 = (c + 1) + Nat.log2 n * c := by dsimp only [K]; ring
          rw [heq, Nat.pow_add, Nat.pow_mul]
          have h1 : (2 ^ Nat.log2 n) ^ c ≤ N ^ c := Nat.pow_le_pow_left h2logn c
          have h2 : 2 ^ (c + 1) * (2 ^ Nat.log2 n) ^ c ≤ 2 ^ (c + 1) * N ^ c :=
            Nat.mul_le_mul_left _ h1
          have h3 : 1 ≤ 2 ^ (c + 1) * N ^ c :=
            Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow c N hN1)
          have h4 : 2 ^ (c + 2) * N ^ c = 2 * (2 ^ (c + 1) * N ^ c) := by rw [Nat.pow_succ]; ring
          linarith only [h2, h3, h4]
        have hN2_le : (n + 2) ^ 2 ≤ 4 * N ^ 2 := by dsimp only [N]; nlinarith
        have hN1_pow2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
        have hN1_pow3 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by decide)
        have hN3_1 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN1
        have hfk_le : c * K ≤ c * N := Nat.mul_le_mul_left c hK_le
        have hmid : 3 * fB + N * (1200 * n + 600 * (c * K) + 4000) + 1000 ≤
            (700 * c + 10000) * N ^ 3 := by
          have h1 : 1200 * n + 600 * (c * K) + 4000 ≤ (600 * c + 5200) * N := by nlinarith
          have h2 : N * (1200 * n + 600 * (c * K) + 4000) ≤ (600 * c + 5200) * N ^ 2 := by
            have := Nat.mul_le_mul_left N h1; nlinarith
          have h3 : 3 * fB + 1000 ≤ (100 * c + 2000) * N ^ 3 := by
            dsimp only [fB]; nlinarith
          nlinarith
        have hprod1 := Nat.mul_le_mul hN2_le hpow_le
        have hprod2 := Nat.mul_le_mul hprod1 hmid
        have hfinal_le : (n + 2) ^ 2 * (2 ^ (c * K + 1) + 1) *
            (3 * fB + N * (1200 * n + 600 * (c * K) + 4000) + 1000) ≤
            (⟨Cbud, c + 5⟩ : PolyBound).eval n := by
          have h4eq : 4 * N ^ 2 * (2 ^ (c + 2) * N ^ c) * ((700 * c + 10000) * N ^ 3) =
              2 ^ (c + 1) * (5600 * c + 80000) * N ^ (c + 5) := by
            have hc2 : 2 ^ (c + 2) = 2 * 2 ^ (c + 1) := by rw [Nat.pow_succ]; ring
            have hpow5 : N ^ (c + 5) = N ^ 2 * N ^ c * N ^ 3 := by
              rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
            rw [hc2, hpow5]; ring
          rw [h4eq] at hprod2
          have hC : 2 ^ (c + 1) * (5600 * c + 80000) ≤ Cbud := by
            dsimp only [Cbud]; exact Nat.mul_le_mul_left _ (by omega)
          exact hprod2.trans (Nat.mul_le_mul_right _ hC)
        exact runRat_mono (hsimp.trans hfinal_le) hrun }
  refine ⟨d, fun L ⟨V, tB, hfree, hadv⟩ =>
    advMixMart_succeeds_of_adv (tB := tB) ?_ hfree ⟨0, fun m _ => hadv m⟩⟩
  intro B M₀
  obtain ⟨m₁, hm₁⟩ := exists_poly_le_two_pow ⟨c + B + 6, 1⟩
  refine ⟨max M₀ (max m₁ 2), le_max_left _ _, ?_⟩
  have h1 := hm₁ (max M₀ (max m₁ 2)) (le_trans (le_max_left _ _) (le_max_right _ _))
  simp only [PolyBound.eval, pow_one] at h1
  have hge2 : 2 ≤ max M₀ (max m₁ 2) := le_trans (le_max_right _ _) (le_max_right _ _)
  have h2pos : 1 ≤ 2 ^ max M₀ (max m₁ 2) := Nat.one_le_two_pow
  have hlin : 2 * max M₀ (max m₁ 2) + c * max M₀ (max m₁ 2) + B + 4 ≤
      (c + B + 6) * (max M₀ (max m₁ 2) + 1) := by nlinarith
  omega

private lemma nat_sq_le_two_pow : ∀ l ≥ 4, l ^ 2 ≤ 2 ^ l := by
  intro l hl
  induction l with
  | zero => omega
  | succ r ih =>
    by_cases hr : r < 4
    · have : r = 3 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; ring
      nlinarith

/-- `P/log` has `p`-measure zero (`μ_p(P/log) = 0`, Lutz 1997): the single linear-slope-`1`
polynomial-time advice block-mixture martingale succeeds on every language in `P/log`. -/
theorem lutz97_plog_has_p_measure_zero : HasPMeasureZero {L : Lang | InPLog L} := by
  have hf_mono : Monotone (fun m => 1 * m) := fun _ _ h => Nat.mul_le_mul_left 1 h
  let d1 : PTimeMartingale :=
    { toMartingale := advMixMart (fun m => 1 * m)
      prog := advMixProg (mulConstProg 1)
      bound := ⟨2 ^ 2 * (10000 + 200000), 6⟩
      oracleFree := isOracleFree_advMixProg (isOracleFree_mulConstProg 1)
      computes := fun w => by
        set n := w.length
        set N := n + 1
        set K := Nat.log2 n + 1
        set fB := 4 * Nat.log2 1 + 4 * (n + 1) + 20
        have hfP : ∀ m ≤ K, ∃ r, evalProg (totalOracle emptyOracle) fB
            (mulConstProg 1) (.nat m) = some (.done (.nat (1 * m)), r) := fun m hm => by
          obtain ⟨r, hr⟩ := eval_mulConstProg 1 m
          have hlogw : Nat.log2 n ≤ n := Nat.log2_le_self _
          have hlogm : Nat.log2 m ≤ n + 1 := (Nat.log2_le_self _).trans (by omega)
          exact ⟨_, evalProg_mono (g₂ := fB) (by dsimp only [fB]; omega) hr⟩
        have hrun := eval_advMixProg hf_mono w hfP
        have hsimp := advMixBud_le_simple n (1 * K) fB
        have hN1 : 1 ≤ N := by omega
        have hlogw : Nat.log2 n ≤ n := Nat.log2_le_self _
        have hl1 : Nat.log2 1 = 0 := by decide
        have hK_le : K ≤ N := by omega
        have h2logn : 2 ^ Nat.log2 n ≤ N := by
          cases hn : n with
          | zero => simp [N]
          | succ k =>
            have h := Nat.log2_self_le (show k + 1 ≠ 0 by omega)
            dsimp only [N]; omega
        have hpow_le : 2 ^ (1 * K + 1) + 1 ≤ 8 * N := by
          have heq : 1 * K + 1 = 2 + Nat.log2 n := by dsimp only [K]; omega
          rw [heq, Nat.pow_add]; omega
        have hN2_le : (n + 2) ^ 2 ≤ 4 * N ^ 2 := by dsimp only [N]; nlinarith
        have hN1_pow2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
        have hN1_pow3 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by decide)
        have hN3_1 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN1
        have hmid : 3 * fB + N * (1200 * n + 600 * (1 * K) + 4000) + 1000 ≤ 12000 * N ^ 3 := by
          have h1 : 1200 * n + 600 * (1 * K) + 4000 ≤ 5800 * N := by omega
          have h2 : N * (1200 * n + 600 * (1 * K) + 4000) ≤ 5800 * N ^ 2 := by
            have := Nat.mul_le_mul_left N h1; nlinarith
          have h3 : 3 * fB + 1000 ≤ 2100 * N ^ 3 := by dsimp only [fB]; rw [hl1]; nlinarith
          nlinarith
        have hprod1 := Nat.mul_le_mul hN2_le hpow_le
        have hprod2 := Nat.mul_le_mul hprod1 hmid
        have h4eq : 4 * N ^ 2 * (8 * N) * (12000 * N ^ 3) = 384000 * N ^ 6 := by ring
        rw [h4eq] at hprod2
        have hC : 384000 * N ^ 6 ≤ (⟨2 ^ 2 * (10000 + 200000), 6⟩ : PolyBound).eval n := by
          show 384000 * N ^ 6 ≤ 2 ^ 2 * (10000 + 200000) * N ^ 6
          exact Nat.mul_le_mul_right _ (by decide)
        exact runRat_mono (hsimp.trans (hprod2.trans hC)) hrun }
  refine ⟨d1, fun L ⟨c, V, tB, hfree, hadv⟩ =>
    advMixMart_succeeds_of_adv (tB := tB) ?_ hfree ?_⟩
  · intro B M₀
    obtain ⟨m₁, hm₁⟩ := exists_poly_le_two_pow ⟨B + 8, 1⟩
    refine ⟨max M₀ (max m₁ 2), le_max_left _ _, ?_⟩
    have h1 := hm₁ (max M₀ (max m₁ 2)) (le_trans (le_max_left _ _) (le_max_right _ _))
    simp only [PolyBound.eval, pow_one] at h1
    have hge2 : 2 ≤ max M₀ (max m₁ 2) := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2pos : 1 ≤ 2 ^ max M₀ (max m₁ 2) := Nat.one_le_two_pow
    have hlin : 2 * max M₀ (max m₁ 2) + 1 * max M₀ (max m₁ 2) + B + 4 ≤
        (B + 8) * (max M₀ (max m₁ 2) + 1) := by nlinarith
    omega
  · refine ⟨2 ^ (2 * c + 4), fun m hm => ?_⟩
    obtain ⟨α, hα_len, hα_ok⟩ := hadv m
    refine ⟨α, hα_len.trans ?_, hα_ok⟩
    have hl_ge : 2 * c + 4 ≤ Nat.log2 m := by
      have := log2_le_of_le hm; rwa [Nat.log2_two_pow] at this
    have hsq := nat_sq_le_two_pow (Nat.log2 m) (by omega)
    have hm_ge : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le (by
      have : 1 ≤ 2 ^ (2 * c + 4) := Nat.one_le_two_pow; omega)
    nlinarith

private lemma p2_bud_arith {n L K fK fB c k : ℕ}
    (hN_le : n + 1 ≤ 2 ^ (L + 1)) (hK_le : K ≤ L + 1)
    (hfK : fK ≤ c * 2 ^ k * (L + 1) ^ max k 1)
    (hfB : fB = (k + 2) ^ 2 * (Nat.log2 (K + 1) + 10) + 4 * (Nat.log2 c + 4)) :
    (n + 2) ^ 2 * (2 ^ (fK + 1) + 1) *
      (3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1000) ≤
    2 ^ ((2 * (c * 2 ^ k) + 2 * (k + 2) ^ 2 + Nat.log2 c + 60) * (L + 1) ^ max k 1) := by
  have hpow_le : ∀ x : ℕ, x ≤ 2 ^ x := fun x => Nat.le_of_lt Nat.lt_two_pow_self
  have hL1_pos : 1 ≤ L + 1 := by omega
  have hL1_le_k : L + 1 ≤ (L + 1) ^ max k 1 := Nat.le_self_pow (by omega) _
  have h1_le_k : 1 ≤ (L + 1) ^ max k 1 := Nat.one_le_pow (max k 1) (L + 1) hL1_pos
  have hF1 : (n + 2) ^ 2 ≤ 2 ^ (2 * L + 4) := by
    have : n + 2 ≤ 2 ^ (L + 2) := by
      have h1 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ]; ring
      have h2 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
      omega
    calc (n + 2) ^ 2 ≤ (2 ^ (L + 2)) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 2 ^ (2 * L + 4) := by rw [← Nat.pow_mul]; congr 1; omega
  have hF2 : 2 ^ (fK + 1) + 1 ≤ 2 ^ (fK + 2) := by
    have h1 : 1 ≤ 2 ^ (fK + 1) := Nat.one_le_two_pow
    have h2 : 2 ^ (fK + 2) = 2 * 2 ^ (fK + 1) := by rw [Nat.pow_succ]; ring
    omega
  set E := 14 * (L + 1) + fK + 2 * (k + 2) ^ 2 + Nat.log2 c + 30
  have hF3 : 3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1000 ≤ 2 ^ E := by
    have hfB_lin : fB ≤ 12 * (k + 2) ^ 2 * (L + 1) + 4 * Nat.log2 c + 16 := by
      rw [hfB]
      have : Nat.log2 (K + 1) ≤ L + 2 := (Nat.log2_le_self _).trans (by omega)
      have hmul := Nat.mul_le_mul_left ((k + 2) ^ 2) (show Nat.log2 (K + 1) + 10 ≤
        12 * (L + 1) by omega)
      have hcomm : (k + 2) ^ 2 * (12 * (L + 1)) = 12 * (k + 2) ^ 2 * (L + 1) := by ring
      omega
    have h3fB : 3 * fB ≤ 2 ^ (E - 2) := by
      have h1 : 3 * fB ≤ 36 * (k + 2) ^ 2 * (L + 1) + 12 * Nat.log2 c + 48 := by
        have h3mul : 3 * (12 * (k + 2) ^ 2 * (L + 1)) = 36 * (k + 2) ^ 2 * (L + 1) := by ring
        omega
      have h2 : 36 * (k + 2) ^ 2 ≤ 2 ^ (2 * (k + 2) ^ 2 + 6) := by
        have := hpow_le ((k + 2) ^ 2)
        have h6 : 2 ^ ((k + 2) ^ 2 + 6) = 64 * 2 ^ ((k + 2) ^ 2) := by rw [Nat.pow_add]; ring
        have hmono : 2 ^ ((k + 2) ^ 2 + 6) ≤ 2 ^ (2 * (k + 2) ^ 2 + 6) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h3 : L + 1 ≤ 2 ^ (L + 1) := hpow_le (L + 1)
      have h4 : 36 * (k + 2) ^ 2 * (L + 1) ≤ 2 ^ (2 * (k + 2) ^ 2 + 6 + (L + 1)) := by
        rw [Nat.pow_add]; exact Nat.mul_le_mul h2 h3
      have h5 : 12 * Nat.log2 c + 48 ≤ 2 ^ (Nat.log2 c + 7) := by
        have := hpow_le (Nat.log2 c)
        have h7 : 2 ^ (Nat.log2 c + 7) = 128 * 2 ^ Nat.log2 c := by rw [Nat.pow_add]; ring
        have h1p : 1 ≤ 2 ^ Nat.log2 c := Nat.one_le_two_pow
        omega
      have hA := h4.trans (Nat.pow_le_pow_right (by decide) (show _ ≤ E - 3 by dsimp only [E]; omega))
      have hB := h5.trans (Nat.pow_le_pow_right (by decide) (show _ ≤ E - 3 by dsimp only [E]; omega))
      have hsucc : 2 ^ (E - 2) = 2 * 2 ^ (E - 3) := by
        have : E - 2 = (E - 3) + 1 := by dsimp only [E]; omega
        conv_lhs => rw [this, Nat.pow_succ]
        ring
      linarith only [h1, hA, hB, hsucc]
    have hNterm : (n + 1) * (1200 * n + 600 * fK + 4000) + 1000 ≤ 2 ^ (E - 1) := by
      have h1 : 1200 * n + 600 * fK + 4000 ≤ 2 ^ (L + 14 + fK) := by
        have hA : 1200 * n + 4000 ≤ 2 ^ (L + 13) := by
          have h213 : 2 ^ (L + 13) = 4096 * 2 ^ (L + 1) := by
            have : L + 13 = (L + 1) + 12 := by omega
            rw [this, Nat.pow_add]; ring
          have : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
          omega
        have hB : 600 * fK ≤ 2 ^ (fK + 10) := by
          have := hpow_le fK
          have h10 : 2 ^ (fK + 10) = 1024 * 2 ^ fK := by rw [Nat.pow_add]; ring
          omega
        have hA' := hA.trans (Nat.pow_le_pow_right (by decide) (show L + 13 ≤ L + 13 + fK by omega))
        have hB' := hB.trans (Nat.pow_le_pow_right (by decide) (show fK + 10 ≤ L + 13 + fK by omega))
        have hsucc : 2 ^ (L + 14 + fK) = 2 * 2 ^ (L + 13 + fK) := by
          have : L + 14 + fK = (L + 13 + fK) + 1 := by omega
          conv_lhs => rw [this, Nat.pow_succ]
          ring
        linarith only [hA', hB', hsucc]
      have h2 : (n + 1) * (1200 * n + 600 * fK + 4000) ≤ 2 ^ (L + 1 + (L + 14 + fK)) := by
        rw [Nat.pow_add]; exact Nat.mul_le_mul hN_le h1
      have h3 := h2.trans (Nat.pow_le_pow_right (by decide) (show _ ≤ E - 2 by dsimp only [E]; omega))
      have h1000 : 1000 ≤ 2 ^ (E - 2) :=
        (by decide : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega))
      have hsucc : 2 ^ (E - 1) = 2 * 2 ^ (E - 2) := by
        have : E - 1 = (E - 2) + 1 := by dsimp only [E]; omega
        conv_lhs => rw [this, Nat.pow_succ]
        ring
      linarith only [h3, h1000, hsucc]
    have h3fB' := h3fB.trans (Nat.pow_le_pow_right (by decide) (show E - 2 ≤ E - 1 by omega))
    have hsucc : 2 ^ E = 2 * 2 ^ (E - 1) := by
      have : E = (E - 1) + 1 := by dsimp only [E]; omega
      conv_lhs => rw [this, Nat.pow_succ]
      ring
    linarith only [h3fB', hNterm, hsucc]
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul hF1 hF2) hF3
  rw [← Nat.pow_add, ← Nat.pow_add] at hprod
  refine hprod.trans (Nat.pow_le_pow_right (by decide) ?_)
  dsimp only [E]
  have hA : 2 * fK ≤ 2 * (c * 2 ^ k) * (L + 1) ^ max k 1 := by nlinarith
  have hB : 2 * L + 14 * (L + 1) + 36 ≤ 60 * (L + 1) ^ max k 1 := by nlinarith
  have hC : 2 * (k + 2) ^ 2 ≤ 2 * (k + 2) ^ 2 * (L + 1) ^ max k 1 :=
    Nat.le_mul_of_pos_right _ h1_le_k
  have hD : Nat.log2 c ≤ Nat.log2 c * (L + 1) ^ max k 1 :=
    Nat.le_mul_of_pos_right _ h1_le_k
  nlinarith

/-- Every fixed-polynomial-advice slice `P/aB` has `p_2`-measure zero
(`μ_{p_2}(P/aB) = 0`, Lutz 1997): a single quasipolynomial-time (`2^{(log n)^{O(1)}}`)
advice block-mixture martingale succeeds on all languages in `P/aB`. -/
theorem lutz97_ppoly_bound_has_p2_measure_zero (aB : PolyBound) :
    HasP2MeasureZero {L : Lang | InPPolyBound aB L} := by
  have hf_mono : Monotone aB.eval := fun _ _ h =>
    Nat.mul_le_mul_left aB.c (Nat.pow_le_pow_left (by omega) aB.k)
  let kExp : ℕ := max aB.k 1
  let cExp : ℕ := 2 * (aB.c * 2 ^ aB.k) + 2 * (aB.k + 2) ^ 2 + Nat.log2 aB.c + 60
  let d : P2TimeMartingale :=
    { toMartingale := advMixMart aB.eval
      prog := advMixProg (polyEvalProg aB)
      bound := ⟨cExp, kExp⟩
      oracleFree := isOracleFree_advMixProg (isOracleFree_polyEvalProg aB)
      computes := fun w => by
        set n := w.length
        set N := n + 1
        set L := Nat.log2 N
        set K := Nat.log2 n + 1
        set fK := aB.eval K
        set fB := (aB.k + 2) ^ 2 * (Nat.log2 (K + 1) + 10) + 4 * (Nat.log2 aB.c + 4)
        have hfP : ∀ m ≤ K, ∃ r, evalProg (totalOracle emptyOracle) fB
            (polyEvalProg aB) (.nat m) = some (.done (.nat (aB.eval m)), r) := fun m hm => by
          obtain ⟨r, hr⟩ := eval_polyEvalProg (totalOracle emptyOracle) aB m
          have hlm : Nat.log2 (m + 1) ≤ Nat.log2 (K + 1) := log2_le_of_le (by omega)
          have hmul := Nat.mul_le_mul_left ((aB.k + 2) ^ 2) (show Nat.log2 (m + 1) + 10 ≤
            Nat.log2 (K + 1) + 10 by omega)
          exact ⟨_, evalProg_mono (g₂ := fB) (by dsimp only [fB]; omega) hr⟩
        have hrun := eval_advMixProg hf_mono w hfP
        have hsimp := advMixBud_le_simple n fK fB
        have hN_le_pow : n + 1 ≤ 2 ^ (L + 1) := by
          have := Nat.lt_log2_self (n := N)
          dsimp only [N, L] at this ⊢; omega
        have hL1_pos : 1 ≤ L + 1 := by omega
        have hK_le_L1 : K ≤ L + 1 := by
          have : Nat.log2 n ≤ Nat.log2 N := log2_le_of_le (by omega)
          dsimp only [K, L]; omega
        have hpow_mono : (L + 1) ^ aB.k ≤ (L + 1) ^ kExp :=
          Nat.pow_le_pow_right hL1_pos (le_max_left _ _)
        have hfK_le : fK ≤ aB.c * 2 ^ aB.k * (L + 1) ^ kExp := by
          dsimp only [fK, PolyBound.eval]
          have h1 : K + 1 ≤ 2 * (L + 1) := by omega
          have h2 : (K + 1) ^ aB.k ≤ (2 * (L + 1)) ^ aB.k := Nat.pow_le_pow_left h1 _
          rw [Nat.mul_pow] at h2
          calc aB.c * (K + 1) ^ aB.k
              ≤ aB.c * (2 ^ aB.k * (L + 1) ^ aB.k) := Nat.mul_le_mul_left _ h2
            _ = aB.c * 2 ^ aB.k * (L + 1) ^ aB.k := by ring
            _ ≤ aB.c * 2 ^ aB.k * (L + 1) ^ kExp := Nat.mul_le_mul_left _ hpow_mono
        have htot : (n + 2) ^ 2 * (2 ^ (fK + 1) + 1) *
            (3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1000) ≤
            (⟨cExp, kExp⟩ : ExpBound).eval L :=
          p2_bud_arith hN_le_pow hK_le_L1 hfK_le rfl
        exact runRat_mono (hsimp.trans htot) hrun }
  refine ⟨d, fun L ⟨V, tB, hfree, hadv⟩ =>
    advMixMart_succeeds_of_adv (tB := tB) ?_ hfree ⟨0, fun m _ => hadv m⟩⟩
  intro B M₀
  let pGrow : PolyBound := (aB.add (PolyBound.linear 2)).add (PolyBound.const (B + 4))
  obtain ⟨m₁, hm₁⟩ := exists_poly_le_two_pow pGrow
  refine ⟨max M₀ (max m₁ 2), le_max_left _ _, ?_⟩
  have h1 := hm₁ (max M₀ (max m₁ 2)) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hsum_le : aB.eval (max M₀ (max m₁ 2)) + 2 * (max M₀ (max m₁ 2)) + B + 4 ≤
      2 ^ (max M₀ (max m₁ 2)) := by
    dsimp only [pGrow, PolyBound.add, PolyBound.linear, PolyBound.const, PolyBound.eval] at h1
    have hpow := Nat.pow_le_pow_right (show 1 ≤ max M₀ (max m₁ 2) + 1 by omega) (le_max_left aB.k 1)
    have hpow1 := Nat.pow_le_pow_right (show 1 ≤ max M₀ (max m₁ 2) + 1 by omega) (le_max_right aB.k 1)
    have hpow0 : 1 ≤ (max M₀ (max m₁ 2) + 1) ^ max (max aB.k 1) 0 :=
      Nat.one_le_pow _ _ (by omega)
    have hpow_l : (max M₀ (max m₁ 2) + 1) ^ max aB.k 1 ≤
        (max M₀ (max m₁ 2) + 1) ^ max (max aB.k 1) 0 :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    simp only [pow_one] at hpow1
    have hA : aB.eval (max M₀ (max m₁ 2)) ≤ aB.c * (max M₀ (max m₁ 2) + 1) ^ max (max aB.k 1) 0 :=
      Nat.mul_le_mul_left _ (hpow.trans hpow_l)
    have hB : 2 * (max M₀ (max m₁ 2) + 1) ≤ 2 * (max M₀ (max m₁ 2) + 1) ^ max (max aB.k 1) 0 :=
      Nat.mul_le_mul_left _ (hpow1.trans hpow_l)
    nlinarith
  omega

private def pow2Sub1Prog : LutzProg :=
  .comp (.comp (.mkPair .id (.constVal (.nat 1))) (.prim .natSub)) (.prim .natPow2)

private theorem isOracleFree_pow2Sub1Prog : isOracleFree pow2Sub1Prog = true := by
  simp [pow2Sub1Prog, isOracleFree]

private theorem eval_pow2Sub1Prog (m : ℕ) :
    ∃ r, evalProg (totalOracle emptyOracle) (4 * m + 20)
      pow2Sub1Prog (.nat m) = some (.done (.nat (2 ^ (m - 1))), r) := by
  let O := totalOracle emptyOracle
  have hi := evalProg_id_spec O (.nat m)
  have hc1 := evalProg_constVal_spec O (.nat 1) (.nat m)
  obtain ⟨r1, h1⟩ := evalProg_binPrim_spec (op := .natSub) hi hc1
  simp only [evalPrim] at h1
  obtain ⟨r2, h2⟩ := evalProg_unPrim_spec (op := .natPow2) h1
  simp only [evalPrim] at h2
  have hlogm : Nat.log2 m ≤ m := Nat.log2_le_self _
  have hlogm1 : Nat.log2 (m - 1) ≤ m := (Nat.log2_le_self _).trans (Nat.sub_le _ _)
  have hlogp : Nat.log2 (2 ^ (m - 1)) = m - 1 := Nat.log2_two_pow
  have hl1 : Nat.log2 1 = 0 := by decide
  exact ⟨_, by
    dsimp only [pow2Sub1Prog]
    exact evalProg_mono (g₂ := 4 * m + 20) (by simp only [valSize, hlogp, hl1]; omega) h2⟩

/-- `P/poly` has `E`-measure zero (`μ_E(P/poly) = 0`, Lutz 1997): a single exponential-time
(`2^{O(n)}`) advice block-mixture martingale with advice schedule `f(m) = 2^{m-1}` succeeds
on every language in `P/poly`. -/
theorem lutz97_ppoly_has_e_measure_zero : HasEMeasureZero {L : Lang | InPPoly L} := by
  have hf_mono : Monotone (fun m => 2 ^ (m - 1)) :=
    fun _ _ h => Nat.pow_le_pow_right (by decide) (by omega)
  let d : ETimeMartingale :=
    { toMartingale := advMixMart (fun m => 2 ^ (m - 1))
      prog := advMixProg pow2Sub1Prog
      c := 24
      oracleFree := isOracleFree_advMixProg isOracleFree_pow2Sub1Prog
      computes := fun w => by
        set n := w.length
        set N := n + 1
        set K := Nat.log2 n + 1
        set fK := 2 ^ (K - 1)
        set fB := 4 * K + 20
        have hfP : ∀ m ≤ K, ∃ r, evalProg (totalOracle emptyOracle) fB
            pow2Sub1Prog (.nat m) = some (.done (.nat (2 ^ (m - 1))), r) := fun m hm => by
          obtain ⟨r, hr⟩ := eval_pow2Sub1Prog m
          exact ⟨_, evalProg_mono (g₂ := fB) (by dsimp only [fB]; omega) hr⟩
        have hrun := eval_advMixProg hf_mono w hfP
        have hsimp := advMixBud_le_simple n fK fB
        have hlogw : Nat.log2 n ≤ n := Nat.log2_le_self _
        have hK_le : K ≤ N := by dsimp only [K, N]; omega
        have hfK_le : fK ≤ N := by
          have heq : K - 1 = Nat.log2 n := by dsimp only [K]; omega
          dsimp only [fK]; rw [heq]
          cases hn : n with
          | zero => simp [N]
          | succ k =>
            have := Nat.log2_self_le (show k + 1 ≠ 0 by omega)
            dsimp only [N]; omega
        have hpow_le : ∀ x : ℕ, x ≤ 2 ^ x := fun x => Nat.le_of_lt Nat.lt_two_pow_self
        have hF1 : (n + 2) ^ 2 ≤ 2 ^ (2 * N + 2) := by
          have : n + 2 ≤ 2 ^ (N + 1) := by have := hpow_le (N + 1); dsimp only [N]; omega
          calc (n + 2) ^ 2 ≤ (2 ^ (N + 1)) ^ 2 := Nat.pow_le_pow_left this 2
            _ = 2 ^ (2 * N + 2) := by rw [← Nat.pow_mul]; congr 1; omega
        have hF2 : 2 ^ (fK + 1) + 1 ≤ 2 ^ (N + 2) := by
          have h1 : 2 ^ (fK + 1) ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow
          have h3 : 2 ^ (N + 2) = 2 * 2 ^ (N + 1) := by rw [Nat.pow_succ]; ring
          omega
        have hF3 : 3 * fB + N * (1200 * n + 600 * fK + 4000) + 1000 ≤ 2 ^ (15 * N) := by
          have h1 : 3 * fB + N * (1200 * n + 600 * fK + 4000) + 1000 ≤ 7000 * N ^ 2 := by
            have hN1 : 1 ≤ N := by omega
            have hn_le : n ≤ N := by dsimp only [N]; omega
            have hN2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
            have h1N2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
            dsimp only [fB]; nlinarith
          have h2 : N ^ 2 ≤ 2 ^ (2 * N) := by
            have := hpow_le N
            calc N ^ 2 ≤ (2 ^ N) ^ 2 := Nat.pow_le_pow_left this 2
              _ = 2 ^ (2 * N) := by rw [← Nat.pow_mul]; congr 1; omega
          have h7000 : 7000 ≤ 2 ^ 13 := by decide
          have h3 : 7000 * N ^ 2 ≤ 2 ^ (13 + 2 * N) := by
            rw [Nat.pow_add]; exact Nat.mul_le_mul h7000 h2
          exact h1.trans (h3.trans (Nat.pow_le_pow_right (by decide) (by omega)))
        have hprod := Nat.mul_le_mul (Nat.mul_le_mul hF1 hF2) hF3
        rw [← Nat.pow_add, ← Nat.pow_add] at hprod
        have hexp : 2 * N + 2 + (N + 2) + 15 * N ≤ 24 * N := by omega
        exact runRat_mono (hsimp.trans (hprod.trans (Nat.pow_le_pow_right (by decide) hexp))) hrun }
  refine ⟨d, fun L ⟨V, tB, aB, hfree, hadv⟩ =>
    advMixMart_succeeds_of_adv (tB := tB) ?_ hfree ?_⟩
  · intro B M₀
    obtain ⟨m₁, hm₁⟩ := exists_poly_le_two_pow ⟨2 * B + 12, 1⟩
    refine ⟨max M₀ (max (m₁ + 1) 4), le_max_left _ _, ?_⟩
    set m := max M₀ (max (m₁ + 1) 4)
    have hm_ge : m - 1 ≥ m₁ := by omega
    have h1 := hm₁ (m - 1) hm_ge
    simp only [PolyBound.eval, pow_one] at h1
    have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, Nat.pow_succ]
      ring
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq] at h1
    have h2m_pos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    have hlin : 2 * m + B + 4 ≤ (2 * B + 12) * m := by nlinarith
    omega
  · obtain ⟨m₁, hm₁⟩ := exists_poly_le_two_pow ⟨2 * aB.c, aB.k⟩
    refine ⟨max m₁ 1, fun m hm => ?_⟩
    obtain ⟨α, hα_len, hα_ok⟩ := hadv m
    refine ⟨α, hα_len.trans ?_, hα_ok⟩
    have h1 := hm₁ m (le_trans (le_max_left _ _) hm)
    have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, Nat.pow_succ]
      ring
    dsimp only [PolyBound.eval] at h1 ⊢
    rw [Nat.mul_assoc] at h1
    omega

end PNP.Lutz97
