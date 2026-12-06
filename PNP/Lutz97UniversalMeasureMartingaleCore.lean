/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Lutz97MeasureAndDiagonalizationCore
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
      rw [← add_div, one_add_one_eq_two, mul_comm _ (2 : ℚ), div_mul_cancel_left₀ two_ne_zero, one_div]
    rw [add_assoc, halg]
    exact ih (fun e he1 he2 => h1 e he1 (by omega))

private lemma list_sum_map_add_rat (l : List ℕ) (f g : ℕ → ℚ) :
    (l.map f).sum + (l.map g).sum = (l.map fun e => f e + g e).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, add_zero]
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ← ih, add_add_add_comm]

private lemma list_sum_map_mul_left_rat (l : List ℕ) (c : ℚ) (f : ℕ → ℚ) :
    (l.map fun e => c * f e).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private lemma list_sum_nonneg_rat (l : List ℕ) (f : ℕ → ℚ) (hf : ∀ e ∈ l, 0 ≤ f e) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, le_refl]
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf a List.mem_cons_self) (ih (fun e he => hf e (List.mem_cons_of_mem a he)))

private lemma list_mem_le_sum_rat (l : List ℕ) (f : ℕ → ℚ) (hf : ∀ e ∈ l, 0 ≤ f e)
    {x : ℕ} (hx : x ∈ l) : f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsum := list_sum_nonneg_rat as f (fun e he => hf e (List.mem_cons_of_mem a he))
    have ha := hf a List.mem_cons_self
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_add_of_nonneg_right hsum
    · exact le_add_of_nonneg_left ha |>.trans' (ih (fun e he => hf e (List.mem_cons_of_mem a he)) hmem)
      |> fun _ => le_trans (ih (fun e he => hf e (List.mem_cons_of_mem a he)) hmem) (le_add_of_nonneg_left ha)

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
    exact add_nonneg h1 (by positivity)
  fair w := by
    unfold mixMartVal
    set K := Nat.log2 w.length + 1
    set K' := Nat.log2 (w.length + 1) + 1
    have hKK' : K ≤ K' := Nat.add_le_add_right (log2_le_of_le (Nat.le_succ _)) 1
    have htail : ∀ b : Bool,
        ((List.range K').map fun e => (F e).val (w ++ [b]) / ((2 ^ (e + 1) : ℕ) : ℚ)).sum +
          1 / ((2 ^ K' : ℕ) : ℚ) =
        ((List.range K).map fun e => (F e).val (w ++ [b]) / ((2 ^ (e + 1) : ℕ) : ℚ)).sum +
          1 / ((2 ^ K : ℕ) : ℚ) := fun b =>
      tail_sum_eq hKK' (fun e he _ => hF e (w ++ [b]) (by
        simp only [List.length_append, List.length_singleton]
        exact (succ_le_two_pow_log2_succ w.length).trans (Nat.pow_le_pow_right (by decide) he)))
    simp only [List.length_append, List.length_singleton]
    rw [htail false, htail true, add_add_add_comm]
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
    rw [hadd, hterm, hmul, ← two_mul, ← mul_add]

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
  exact le_add_of_le_of_nonneg h1 (by positivity)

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

private lemma blockFac_foldl_le (pred : ℕ → Option Bool) (m : ℕ) (w : Word) (k : ℕ) :
    (List.range k).foldl (fun acc j =>
      match pred (2 ^ m + j) with
      | none => acc
      | some b => if w.getD (2 ^ m + j) false = b then 2 * acc else 0) 1 ≤ 2 ^ k := by
  induction k with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
    cases pred (2 ^ m + r) with
    | none => dsimp only; omega
    | some b =>
      dsimp only
      by_cases hb : w.getD (2 ^ m + r) false = b
      · simp only [hb, ↓reduceIte]; omega
      · simp only [hb, ↓reduceIte]; exact Nat.zero_le _

private lemma blockFac_le_two_pow (pred : ℕ → Option Bool) (m : ℕ) (w : Word) :
    blockFac pred m w ≤ 2 ^ w.length :=
  (blockFac_foldl_le pred m w _).trans
    (Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans (Nat.min_le_left _ _)))

private lemma getD_eq_getElem_local {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma getD_append_lt {w v : Word} {i : ℕ} (hi : i < w.length) :
    (w ++ v).getD i false = w.getD i false := by
  rw [getD_eq_getElem_local _ _ _ (by simp only [List.length_append]; omega),
    getD_eq_getElem_local _ _ _ hi, List.getElem_append_left hi]

private lemma getD_append_singleton_eq (w : Word) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  rw [getD_eq_getElem_local _ _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]

private lemma blockFac_foldl_append_eq (pred : ℕ → Option Bool) (m : ℕ) (w : Word) (b : Bool)
    (k : ℕ) (hk : 2 ^ m + k ≤ w.length) :
    (List.range k).foldl (fun acc j =>
      match pred (2 ^ m + j) with
      | none => acc
      | some b' => if (w ++ [b]).getD (2 ^ m + j) false = b' then 2 * acc else 0) 1 =
    (List.range k).foldl (fun acc j =>
      match pred (2 ^ m + j) with
      | none => acc
      | some b' => if w.getD (2 ^ m + j) false = b' then 2 * acc else 0) 1 := by
  induction k with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      getD_append_lt (by omega)]

private lemma blockFac_fair (pred : ℕ → Option Bool) (m : ℕ) (w : Word) :
    blockFac pred m (w ++ [false]) + blockFac pred m (w ++ [true]) = 2 * blockFac pred m w := by
  by_cases h1 : w.length < 2 ^ m
  · have hle : (w ++ [false]).length ≤ 2 ^ m := by
      simp only [List.length_append, List.length_singleton]; omega
    have hle' : (w ++ [true]).length ≤ 2 ^ m := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [blockFac_of_le pred (Nat.le_of_lt h1), blockFac_of_le pred hle, blockFac_of_le pred hle']
  · by_cases h2 : 2 ^ (m + 1) - 1 ≤ w.length
    · have heq : ∀ b : Bool, blockFac pred m (w ++ [b]) = blockFac pred m w := fun b => by
        unfold blockFac
        have hmin1 : min (w ++ [b]).length (2 ^ (m + 1) - 1) = 2 ^ (m + 1) - 1 := by
          simp only [List.length_append, List.length_singleton]; omega
        rw [hmin1, min_eq_right h2]
        exact blockFac_foldl_append_eq pred m w b _ (by omega)
      rw [heq false, heq true]; omega
    · have hlt : w.length < 2 ^ (m + 1) - 1 := by omega
      have hge : 2 ^ m ≤ w.length := by omega
      have hstep : ∀ b : Bool, blockFac pred m (w ++ [b]) =
          match pred w.length with
          | none => blockFac pred m w
          | some b' => if b = b' then 2 * blockFac pred m w else 0 := fun b => by
        unfold blockFac
        have hmin1 : min (w ++ [b]).length (2 ^ (m + 1) - 1) = w.length + 1 := by
          simp only [List.length_append, List.length_singleton]; omega
        have hsub : w.length + 1 - 2 ^ m = (w.length - 2 ^ m) + 1 := by omega
        rw [hmin1, min_eq_left (Nat.le_of_lt hlt), hsub, List.range_succ,
          List.foldl_append, List.foldl_cons, List.foldl_nil,
          blockFac_foldl_append_eq pred m w b (w.length - 2 ^ m) (by omega)]
        have hidx : 2 ^ m + (w.length - 2 ^ m) = w.length := by omega
        rw [hidx, getD_append_singleton_eq]
      rw [hstep false, hstep true]
      cases pred w.length with
      | none => dsimp only; omega
      | some b => cases b <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add, Nat.add_zero, Nat.two_mul]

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
      have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hlt : 2 ^ m + r < 2 ^ (m + 1) - 1 := by omega
      rw [hmatch (2 ^ m + r) (by omega) hlt, charPrefix_getD_lt L hlt]
      simp only [↓reduceIte, Nat.pow_succ, Nat.mul_comm]
  exact hgen (2 ^ m - 1) le_rfl

private lemma sum_two_pow_rev (m : ℕ) :
    ((List.range m).map fun e => 2 ^ (m - 1 - e)).sum + 1 = 2 ^ m := by
  induction m with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, zero_add, Nat.pow_zero]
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
      | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
      | cons a as ih' => simp only [List.map_cons, List.sum_cons, ih', Nat.mul_add]
    rw [hmul, Nat.pow_succ]; omega

private lemma list_sum_map_add_nat (l : List ℕ) (f g : ℕ → ℕ) :
    (l.map f).sum + (l.map g).sum = (l.map fun e => f e + g e).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, add_zero]
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ← ih]; omega

private lemma list_sum_map_mul_left_nat (l : List ℕ) (c : ℕ) (f : ℕ → ℕ) :
    (l.map fun e => c * f e).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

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
        rw [← Nat.add_mul, blockFac_fair, Nat.mul_assoc]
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
      | nil => simp only [List.map_nil, List.sum_nil, Nat.cast_zero, zero_div]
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

private lemma rat_le_natAbs (B : ℚ) : B ≤ (B.num.natAbs : ℚ) := by
  have hden_pos : (0 : ℚ) < (B.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero B.den_nz)
  have hden_ge1 : (1 : ℚ) ≤ (B.den : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero B.den_nz
  have hnum_le : (B.num : ℚ) ≤ (B.num.natAbs : ℚ) := by
    rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
  calc B = (B.num : ℚ) / (B.den : ℚ) := (Rat.num_div_den B).symm
    _ ≤ (B.num.natAbs : ℚ) :=
      (div_le_iff₀ hden_pos).mpr (hnum_le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hden_ge1))

private lemma mlt_charPrefix (L : Lang) (m : ℕ) :
    m < Nat.log2 (charPrefix L (2 ^ (m + 1) - 1)).length + 1 := by
  rw [charPrefix_length]
  have h2m : 2 ^ m ≤ 2 ^ (m + 1) - 1 := by
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have hlog := log2_le_of_le h2m
  rw [Nat.log2_two_pow] at hlog; omega

private lemma nat_step_mul_le {a b c d : ℕ} (hb : b ≤ d) (hc : c ≤ d) :
    a * b + c ≤ (a + 1) * d := by
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left a hb) hc

/-- `predMixMart A` succeeds on every language in `InP A`. -/
theorem predMixMart_succeeds_of_inP {A L : Oracle} (hL : InP A L) :
    (predMixMart A).Succeeds L := by
  rcases hL with ⟨P, tB, hP⟩
  set e := encodeProg P
  obtain ⟨m₀, hm₀⟩ := exists_poly_le_two_pow tB
  intro B
  set K : ℕ := B.num.natAbs
  have hK : B ≤ (K : ℚ) := rat_le_natAbs B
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
    have h2 : blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m (charPrefix L N) ≤
        blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m (charPrefix L N) *
          2 ^ (m - 1 - e) := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
    have h3 := h2.trans hmem
    rw [hfac] at h3; omega
  have hcomp := mixMart_ge_component (predBlockMart A) (predBlockMart_eq_one_of_le A) (mlt_charPrefix L m)
  have hexp_ge : K + 2 * m + 2 ≤ 2 ^ m - 1 := by
    have hq := hm₁ m (by omega)
    have ha := (PolyBound.linear 4).le_add (PolyBound.const (K + 10)) m
    have hl4 : (PolyBound.linear 4).eval m = 4 * (m + 1) := by
      simp only [PolyBound.linear, PolyBound.eval, Nat.pow_one]
    have hc : (PolyBound.const (K + 10)).eval m = K + 10 := by
      simp only [PolyBound.const, PolyBound.eval, Nat.pow_zero, Nat.mul_one]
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

/-! ### Compact `EP` Combinators for Clocked `LutzProg` Evaluators -/

private abbrev EP (O : Word → Option Bool) (b : ℕ) (P : LutzProg) (v out : LutzVal) : Prop :=
  ∃ r, evalProg O b P v = some (.done out, r)

private lemma epWk {O b₁ b₂ P v out} (h : EP O b₁ P v out) (hle : b₁ ≤ b₂) :
    EP O b₂ P v out :=
  let ⟨_, hr⟩ := h; ⟨_, evalProg_mono hle hr⟩

private lemma epId (O v) : EP O 1 .id v v := ⟨0, evalProg_id_spec O v⟩

private lemma epConst (O c v) : EP O (valSize c + 1) (.constVal c) v c :=
  ⟨0, evalProg_constVal_spec O c v⟩

private lemma epConst0 (O v) : EP O 2 (.constVal (.nat 0)) v (.nat 0) :=
  epWk (epConst O (.nat 0) v) (by decide)

private lemma epConst1 (O v) : EP O 2 (.constVal (.nat 1)) v (.nat 1) :=
  epWk (epConst O (.nat 1) v) (by decide)

private lemma epConst2 (O v) : EP O 3 (.constVal (.nat 2)) v (.nat 2) :=
  epWk (epConst O (.nat 2) v) (by decide)

private lemma epPrimFst (O a b) : EP O (valSize a + 1) (.prim .fst) (.pair a b) a :=
  ⟨0, evalProg_prim_spec O .fst (.pair a b)⟩

private lemma epPrimSnd (O a b) : EP O (valSize b + 1) (.prim .snd) (.pair a b) b :=
  ⟨0, evalProg_prim_spec O .snd (.pair a b)⟩

private lemma epPrimWordLen (O w) :
    EP O (Nat.log2 w.length + 2) (.prim .wordLen) (.word w) (.nat w.length) :=
  ⟨0, evalProg_prim_spec O .wordLen (.word w)⟩

private lemma epComp {O b₁ b₂ P Q v w z} (h₁ : EP O b₁ P v w) (h₂ : EP O b₂ Q w z) :
    EP O (b₁ + b₂ + 1) (.comp P Q) v z :=
  let ⟨_, hr₁⟩ := h₁; let ⟨_, hr₂⟩ := h₂; evalProg_comp_spec hr₁ hr₂

private lemma epPair {O b₁ b₂ P Q v a b} (h₁ : EP O b₁ P v a) (h₂ : EP O b₂ Q v b) :
    EP O (b₁ + b₂ + valSize a + valSize b + 2) (.mkPair P Q) v (.pair a b) :=
  let ⟨_, hr₁⟩ := h₁; let ⟨_, hr₂⟩ := h₂; evalProg_mkPair_spec hr₁ hr₂

private lemma epFst {O b P v a c} (h : EP O b P v (.pair a c)) :
    EP O (b + valSize a + 2) (.comp P (.prim .fst)) v a :=
  let ⟨_, hr⟩ := h; evalProg_unPrim_spec (op := .fst) hr

private lemma epSnd {O b P v a c} (h : EP O b P v (.pair a c)) :
    EP O (b + valSize c + 2) (.comp P (.prim .snd)) v c :=
  let ⟨_, hr⟩ := h; evalProg_unPrim_spec (op := .snd) hr

private lemma log2_zero_eq : Nat.log2 0 = 0 := by decide
private lemma log2_one_eq : Nat.log2 1 = 0 := by decide
private lemma log2_two_eq : Nat.log2 2 = 1 := by decide

private lemma epPow2 {O b P v n} (h : EP O b P v (.nat n)) :
    EP O (b + n + 3) (.comp P (.prim .natPow2)) v (.nat (2 ^ n)) := by
  let ⟨_, hr⟩ := h
  obtain ⟨_, hr'⟩ := evalProg_unPrim_spec (op := .natPow2) hr
  dsimp only [evalPrim] at hr'
  exact ⟨_, evalProg_mono (g₂ := b + n + 3)
    (by simp only [valSize, Nat.log2_two_pow]; omega) hr'⟩

private lemma epLog2 {O b P v n} (h : EP O b P v (.nat n)) :
    EP O (b + Nat.log2 (Nat.log2 n) + 3) (.comp P (.prim .natLog2)) v (.nat (Nat.log2 n)) :=
  let ⟨_, hr⟩ := h; evalProg_unPrim_spec (op := .natLog2) hr

private lemma epWordLen {O b P v w} (h : EP O b P v (.word w)) :
    EP O (b + Nat.log2 w.length + 3) (.comp P (.prim .wordLen)) v (.nat w.length) :=
  let ⟨_, hr⟩ := h; evalProg_unPrim_spec (op := .wordLen) hr

private lemma epNatToWord {O b P v n} (h : EP O b P v (.nat n)) :
    EP O (b + (natToWord n).length + 3) (.comp P (.prim .natToWord)) v (.word (natToWord n)) :=
  let ⟨_, hr⟩ := h; evalProg_unPrim_spec (op := .natToWord) hr

private lemma epAdd {O b₁ b₂ P Q v x y} (h₁ : EP O b₁ P v (.nat x)) (h₂ : EP O b₂ Q v (.nat y)) :
    EP O (b₁ + b₂ + Nat.log2 x + Nat.log2 y + Nat.log2 (x + y) + 7)
      (.comp (.mkPair P Q) (.prim .natAdd)) v (.nat (x + y)) := by
  let ⟨_, hr₁⟩ := h₁; let ⟨_, hr₂⟩ := h₂
  obtain ⟨_, hr⟩ := evalProg_binPrim_spec (op := .natAdd) hr₁ hr₂
  dsimp only [evalPrim] at hr
  exact ⟨_, evalProg_mono (g₂ := b₁ + b₂ + Nat.log2 x + Nat.log2 y + Nat.log2 (x + y) + 7)
    (by simp only [valSize]; omega) hr⟩

private lemma epSub {O b₁ b₂ P Q v x y} (h₁ : EP O b₁ P v (.nat x)) (h₂ : EP O b₂ Q v (.nat y)) :
    EP O (b₁ + b₂ + Nat.log2 x + Nat.log2 y + Nat.log2 (x - y) + 7)
      (.comp (.mkPair P Q) (.prim .natSub)) v (.nat (x - y)) := by
  let ⟨_, hr₁⟩ := h₁; let ⟨_, hr₂⟩ := h₂
  obtain ⟨_, hr⟩ := evalProg_binPrim_spec (op := .natSub) hr₁ hr₂
  dsimp only [evalPrim] at hr
  exact ⟨_, evalProg_mono (g₂ := b₁ + b₂ + Nat.log2 x + Nat.log2 y + Nat.log2 (x - y) + 7)
    (by simp only [valSize]; omega) hr⟩

private lemma epMul {O b₁ b₂ P Q v x y} (h₁ : EP O b₁ P v (.nat x)) (h₂ : EP O b₂ Q v (.nat y)) :
    EP O (b₁ + b₂ + Nat.log2 x + Nat.log2 y + Nat.log2 (x * y) + 7)
      (.comp (.mkPair P Q) (.prim .natMul)) v (.nat (x * y)) := by
  let ⟨_, hr₁⟩ := h₁; let ⟨_, hr₂⟩ := h₂
  obtain ⟨_, hr⟩ := evalProg_binPrim_spec (op := .natMul) hr₁ hr₂
  dsimp only [evalPrim] at hr
  exact ⟨_, evalProg_mono (g₂ := b₁ + b₂ + Nat.log2 x + Nat.log2 y + Nat.log2 (x * y) + 7)
    (by simp only [valSize]; omega) hr⟩

private lemma epLe {O b₁ b₂ P Q v x y} (h₁ : EP O b₁ P v (.nat x)) (h₂ : EP O b₂ Q v (.nat y)) :
    EP O (b₁ + b₂ + Nat.log2 x + Nat.log2 y + 7)
      (.comp (.mkPair P Q) (.prim .natLe)) v (.bool (decide (x ≤ y))) := by
  let ⟨_, hr₁⟩ := h₁; let ⟨_, hr₂⟩ := h₂
  obtain ⟨_, hr⟩ := evalProg_binPrim_spec (op := .natLe) hr₁ hr₂
  dsimp only [evalPrim] at hr
  exact ⟨_, evalProg_mono (g₂ := b₁ + b₂ + Nat.log2 x + Nat.log2 y + 7)
    (by simp only [valSize]; omega) hr⟩

private lemma epGetBit {O b₁ b₂ P Q v w i} (h₁ : EP O b₁ P v (.word w)) (h₂ : EP O b₂ Q v (.nat i)) :
    EP O (b₁ + b₂ + w.length + Nat.log2 i + 7)
      (.comp (.mkPair P Q) (.prim .wordGetBit)) v (.bool (w.getD i false)) := by
  let ⟨_, hr₁⟩ := h₁; let ⟨_, hr₂⟩ := h₂
  obtain ⟨_, hr⟩ := evalProg_binPrim_spec (op := .wordGetBit) hr₁ hr₂
  dsimp only [evalPrim] at hr
  exact ⟨_, evalProg_mono (g₂ := b₁ + b₂ + w.length + Nat.log2 i + 7)
    (by simp only [valSize]; omega) hr⟩

private lemma epListMem {O b₁ b₂ P Q v x ys} (h₁ : EP O b₁ P v x) (h₂ : EP O b₂ Q v (.list ys)) :
    EP O (b₁ + b₂ + valSize x + valSize (.list ys) + 5)
      (.comp (.mkPair P Q) (.prim .listMem)) v (.bool (decide (x ∈ ys))) :=
  let ⟨_, hr₁⟩ := h₁; let ⟨_, hr₂⟩ := h₂; evalProg_binPrim_spec (op := .listMem) hr₁ hr₂

private lemma epListMemTag {O b₁ P v x} (b : Bool) (h₁ : EP O b₁ P v x) :
    EP O (b₁ + valSize x + 18)
      (.comp (.mkPair P (.constVal (.list [.pair (.nat 1) (.bool b)]))) (.prim .listMem))
      v (.bool (decide (x ∈ [.pair (.nat 1) (.bool b)]))) := by
  have hc : EP O 7 (.constVal (.list [.pair (.nat 1) (.bool b)])) v
      (.list [.pair (.nat 1) (.bool b)]) :=
    epWk (epConst O _ v) (by cases b <;> decide)
  have hmem := epListMem h₁ hc
  have hsz : valSize (.list [.pair (.nat 1) (.bool b)]) ≤ 6 := by cases b <;> decide
  exact epWk hmem (by omega)

private lemma epPairWord {O b₁ b₂ P Q v x y}
    (h₁ : EP O b₁ P v (.word x)) (h₂ : EP O b₂ Q v (.word y)) :
    EP O (b₁ + b₂ + x.length + y.length + (pairWord x y).length + 7)
      (.comp (.mkPair P Q) (.prim .pairWordOp)) v (.word (pairWord x y)) := by
  let ⟨_, hr₁⟩ := h₁; let ⟨_, hr₂⟩ := h₂
  obtain ⟨_, hr⟩ := evalProg_binPrim_spec (op := .pairWordOp) hr₁ hr₂
  dsimp only [evalPrim] at hr
  exact ⟨_, evalProg_mono (g₂ := b₁ + b₂ + x.length + y.length + (pairWord x y).length + 7)
    (by simp only [valSize]; omega) hr⟩

private lemma epRatMk {O b₁ b₂ P Q v x y} (h₁ : EP O b₁ P v (.nat x)) (h₂ : EP O b₂ Q v (.nat y)) :
    EP O (b₁ + b₂ + Nat.log2 x + Nat.log2 y +
        valSize (.rat ((x : ℚ) / (y : ℚ))) + 6)
      (.comp (.mkPair P Q) (.prim .ratMk)) v (.rat ((x : ℚ) / (y : ℚ))) := by
  let ⟨_, hr₁⟩ := h₁; let ⟨_, hr₂⟩ := h₂
  obtain ⟨_, hr⟩ := evalProg_binPrim_spec (op := .ratMk) hr₁ hr₂
  dsimp only [evalPrim] at hr
  exact ⟨_, evalProg_mono
    (g₂ := b₁ + b₂ + Nat.log2 x + Nat.log2 y + valSize (.rat ((x : ℚ) / (y : ℚ))) + 6)
    (by simp only [valSize]; omega) hr⟩

private lemma epIteT {O b₁ b₂ C T F v z} (h₁ : EP O b₁ C v (.bool true)) (h₂ : EP O b₂ T v z) :
    EP O (b₁ + b₂ + 1) (.ite C T F) v z :=
  let ⟨_, hr₁⟩ := h₁; let ⟨_, hr₂⟩ := h₂; evalProg_ite_true_spec hr₁ hr₂

private lemma epIteF {O b₁ b₂ C T F v z} (h₁ : EP O b₁ C v (.bool false)) (h₂ : EP O b₂ F v z) :
    EP O (b₁ + b₂ + 1) (.ite C T F) v z :=
  let ⟨_, hr₁⟩ := h₁; let ⟨_, hr₂⟩ := h₂; evalProg_ite_false_spec hr₁ hr₂

private lemma epIter {O b₁ stepB n C S} (stAt : ℕ → LutzVal)
    (hc : EP O b₁ C (stAt 0) (.nat n))
    (hstep : ∀ k < n, EP O stepB S (stAt k) (stAt (k + 1))) :
    EP O (b₁ + n * (stepB + 1) + 1) (.iter C S) (stAt 0) (stAt n) :=
  let ⟨_, h1⟩ := hc
  let ⟨_, h2⟩ := evalIter_run_of_step stAt n hstep
  evalProg_iter_spec h1 h2

private lemma valSize_tag1 (b : Bool) : valSize (.list [.pair (.nat 1) (.bool b)]) = 5 := by
  cases b <;> decide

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
  have hN : isOracleFree (predFacNextProg simProg) = true := by
    simp only [predFacNextProg, isOracleFree, Bool.and_self, h]
  have hS : isOracleFree (predFacStepProg simProg) = true := by
    simp only [predFacStepProg, isOracleFree, Bool.and_self, hN]
  have hHi : isOracleFree predFacHiProg = true := by decide
  have hF : isOracleFree (predFacProg simProg) = true := by
    simp only [predFacProg, isOracleFree, Bool.and_self, hHi, hS]
  have hBS : isOracleFree (predBlockStepProg simProg) = true := by
    simp only [predBlockStepProg, isOracleFree, Bool.and_self, hF]
  have hBN : isOracleFree (predBlockNumProg simProg) = true := by
    simp only [predBlockNumProg, isOracleFree, Bool.and_self, hBS]
  have hMS : isOracleFree (predMixStepProg simProg) = true := by
    simp only [predMixStepProg, isOracleFree, Bool.and_self, hBN]
  simp only [predMixProg, isOracleFree, Bool.and_self, hMS]

private lemma predBlockNum_le (A : Oracle) (m : ℕ) (w : Word) :
    predBlockNum A m w ≤ 2 ^ (m + w.length) := by
  unfold predBlockNum
  have hgen : ∀ l : List ℕ, (l.map fun e =>
      blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m w * 2 ^ (m - 1 - e)).sum ≤
      (l.map fun e => 2 ^ w.length * 2 ^ (m - 1 - e)).sum := by
    intro l; induction l with
    | nil => simp only [List.map_nil, List.sum_nil, le_refl]
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (blockFac_le_two_pow _ _ _)) ih
  have h1 := hgen (List.range m)
  rw [list_sum_map_mul_left_nat] at h1
  have h2 := sum_two_pow_rev m
  have h3 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  have h4 := Nat.add_le_add_right h1 1
  have h5 : 2 ^ w.length * ((List.range m).map fun e => 2 ^ (m - 1 - e)).sum + 1 ≤
      2 ^ w.length * (((List.range m).map fun e => 2 ^ (m - 1 - e)).sum + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [h2, ← Nat.pow_add, Nat.add_comm w.length m] at h5
  exact h4.trans h5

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
    ∃ r, evalProg (totalOracle A) (4 * simB + 40 * tagB + 120 * w.length + 680)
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
  have hj_lt : j < w.length := Nat.lt_of_le_of_lt (Nat.le_add_left j (2 ^ m)) hj
  have hlog_2m : Nat.log2 (2 ^ m) ≤ w.length := by rw [Nat.log2_two_pow]; exact (Nat.lt_two_pow_self.trans h2m_lt).le
  have := Nat.log2_le_self j
  have := Nat.log2_le_self (j + 1)
  have := Nat.log2_le_self i
  have hlog_acc : Nat.log2 acc ≤ w.length := (log2_le_of_le hacc).trans (by rw [Nat.log2_two_pow])
  have hlog_2acc : Nat.log2 (2 * acc) ≤ w.length + 1 :=
    (log2_le_of_le (by rw [Nat.pow_succ]; omega : 2 * acc ≤ 2 ^ (w.length + 1))).trans (by rw [Nat.log2_two_pow])
  have hl0 : Nat.log2 0 = 0 := by decide
  have hlog_acc' : Nat.log2 acc' ≤ w.length + 1 := by
    dsimp only [acc']
    cases pred i with
    | none => dsimp only; omega
    | some b =>
      dsimp only; by_cases h : w.getD i false = b <;> simp only [h, ↓reduceIte]
      · exact hlog_2acc
      · rw [hl0]; omega
  have hval_ctx : valSize ctx ≤ 2 * w.length + tagB + 10 := by
    simp only [ctx, valSize]; omega
  have hval_v0 : valSize v0 ≤ 4 * w.length + tagB + 16 := by
    simp only [v0, valSize] at hval_ctx ⊢; omega
  have hctx := epPrimFst O ctx (.pair (.nat j) (.nat acc))
  have hst := epPrimSnd O ctx (.pair (.nat j) (.nat acc))
  have hwP := epFst hctx
  have hesP := epSnd hctx
  have heP := epFst hesP
  have hstart := epSnd hesP
  have hjP := epFst hst
  have haccP := epSnd hst
  have hiP := epAdd hstart hjP
  obtain ⟨vsim, rsim0, hsim0, hvsim_sz, hsim_spec⟩ := hsim i hj
  have hso := epComp (epPair heP hiP) ⟨rsim0, hsim0⟩
  have hisT := epListMemTag true hso
  have hisF := epListMemTag false hso
  have hwBit := epGetBit hwP hiP
  have hi_eq : 2 ^ m + j = i := rfl
  have hacc2 := epMul (epConst2 O v0) haccP
  have hj1 := epAdd hjP (epConst1 O v0)
  have hnext : EP O (4 * simB + 30 * tagB + 80 * w.length + 400)
      (predFacNextProg simProg) v0 (.nat acc') := by
    by_cases hT : vsim = .pair (.nat 1) (.bool true)
    · have hrun : pred i = some true := by rw [← hsim_spec, hT]; rfl
      simp only [List.mem_singleton, hT, decide_true] at hisT
      cases hwb : w.getD i false with
      | true =>
        have ha' : acc' = 2 * acc := by dsimp only [acc']; rw [hrun]; dsimp only [i]; rw [hwb]; rfl
        rw [ha']
        have hwBit' := hwBit; rw [hwb] at hwBit'
        exact epWk (by dsimp only [predFacNextProg]; exact epIteT hisT (epIteT hwBit' hacc2))
          (by simp only [hi_eq, valSize, log2_one_eq, log2_two_eq] at hval_ctx hval_v0 ⊢; omega)
      | false =>
        have ha' : acc' = 0 := by dsimp only [acc']; rw [hrun]; dsimp only [i]; rw [hwb]; rfl
        rw [ha']
        have hwBit' := hwBit; rw [hwb] at hwBit'
        exact epWk (by dsimp only [predFacNextProg]; exact epIteT hisT (epIteF hwBit' (epConst0 O v0)))
          (by simp only [hi_eq, valSize, log2_one_eq] at hval_ctx hval_v0 ⊢; omega)
    · simp only [List.mem_singleton, hT, decide_false] at hisT
      by_cases hF : vsim = .pair (.nat 1) (.bool false)
      · have hrun : pred i = some false := by rw [← hsim_spec, hF]; rfl
        simp only [List.mem_singleton, hF, decide_true] at hisF
        cases hwb : w.getD i false with
        | true =>
          have ha' : acc' = 0 := by dsimp only [acc']; rw [hrun]; dsimp only [i]; rw [hwb]; rfl
          rw [ha']
          have hwBit' := hwBit; rw [hwb] at hwBit'
          exact epWk (by dsimp only [predFacNextProg]; exact epIteF hisT (epIteT hisF (epIteT hwBit' (epConst0 O v0))))
            (by simp only [hi_eq, valSize, log2_one_eq] at hval_ctx hval_v0 ⊢; omega)
        | false =>
          have ha' : acc' = 2 * acc := by dsimp only [acc']; rw [hrun]; dsimp only [i]; rw [hwb]; rfl
          rw [ha']
          have hwBit' := hwBit; rw [hwb] at hwBit'
          exact epWk (by dsimp only [predFacNextProg]; exact epIteF hisT (epIteT hisF (epIteF hwBit' hacc2)))
            (by simp only [hi_eq, valSize, log2_one_eq, log2_two_eq] at hval_ctx hval_v0 ⊢; omega)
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
        simp only [List.mem_singleton, hF, decide_false] at hisF
        have ha' : acc' = acc := by dsimp only [acc']; rw [hrun]
        rw [ha']
        exact epWk (by dsimp only [predFacNextProg]; exact epIteF hisT (epIteF hisF haccP))
          (by simp only [hi_eq, valSize] at hval_ctx hval_v0 ⊢; omega)
  exact epWk (by dsimp only [predFacStepProg]; exact epPair hctx (epPair hj1 hnext))
    (by simp only [valSize, log2_one_eq] at hval_ctx hval_v0 ⊢; omega)

private theorem eval_predFacProg {A : Oracle} {simProg : LutzProg} {simB tagB : ℕ}
    (w : Word) {tag : LutzVal} {m : ℕ} {pred : ℕ → Option Bool}
    (hm : m ≤ Nat.log2 w.length + 1) (htag : valSize tag ≤ tagB)
    (hsim : ∀ i < w.length, ∃ v r,
      evalProg (totalOracle A) simB simProg (.pair tag (.nat i)) = some (.done v, r) ∧
      valSize v ≤ simB + 2 * w.length + tagB + 10 ∧
      simOutToOptBool v = pred i) :
    ∃ r, evalProg (totalOracle A) ((w.length + 1) * (4 * simB + 80 * tagB + 240 * w.length + 800))
      (predFacProg simProg) (.pair (.word w) (.pair tag (.nat m))) =
      some (.done (.nat (blockFac pred m w)), r) := by
  let O := totalOracle A
  set v0 : LutzVal := .pair (.word w) (.pair tag (.nat m))
  set hi := min w.length (2 ^ (m + 1) - 1)
  set cnt := hi - 2 ^ m
  have hhi_le : hi ≤ w.length := Nat.min_le_left _ _
  have hcnt_le : cnt ≤ w.length := (Nat.sub_le hi (2 ^ m)).trans hhi_le
  have := Nat.log2_le_self w.length
  have := Nat.log2_le_self m
  have := Nat.log2_le_self (m + 1)
  have := Nat.log2_le_self hi
  have := Nat.log2_le_self cnt
  have hlogend : Nat.log2 (2 ^ (m + 1) - 1) ≤ m + 1 :=
    (log2_le_of_le (Nat.sub_le _ _)).trans (by rw [Nat.log2_two_pow])
  have hval_v0 : valSize v0 ≤ 2 * w.length + tagB + 8 := by simp only [v0, valSize] at htag ⊢; omega
  have hw := epPrimFst O (.word w) (.pair tag (.nat m))
  have hem := epPrimSnd O (.word w) (.pair tag (.nat m))
  have heP := epFst hem
  have hmP := epSnd hem
  have hst := epPow2 hmP
  have hend := epSub (epPow2 (epAdd hmP (epConst1 O v0))) (epConst1 O v0)
  have hwl := epWordLen hw
  have hle := epLe hwl hend
  have hhi : EP O (60 * w.length + 25 * tagB + 260) predFacHiProg v0 (.nat hi) := by
    by_cases h : w.length ≤ 2 ^ (m + 1) - 1
    · simp only [h, decide_true] at hle
      have hmin : hi = w.length := min_eq_left h
      rw [hmin]
      exact epWk (by dsimp only [predFacHiProg]; exact epIteT hle hwl)
        (by simp only [valSize, Nat.log2_two_pow, log2_one_eq] at htag hval_v0 ⊢; omega)
    · simp only [h, decide_false] at hle
      have hmin : hi = 2 ^ (m + 1) - 1 := min_eq_right (by omega)
      rw [hmin]
      exact epWk (by dsimp only [predFacHiProg]; exact epIteF hle hend)
        (by simp only [valSize, Nat.log2_two_pow, log2_one_eq] at htag hval_v0 ⊢; omega)
  have hcnt := epSub hhi hst
  have hwi := epPair hcnt (epPair (epPair hw (epPair heP hst)) (epPair (epConst0 O v0) (epConst1 O v0)))
  let accAt : ℕ → ℕ := fun k =>
    (List.range k).foldl (fun acc j =>
      match pred (2 ^ m + j) with
      | none => acc | some b => if w.getD (2 ^ m + j) false = b then 2 * acc else 0) 1
  have haccAt_le : ∀ k, accAt k ≤ 2 ^ k := blockFac_foldl_le pred m w
  let stepW : LutzProg := .mkPair (.prim .fst) (.comp (.prim .snd) (predFacStepProg simProg))
  let stAt : ℕ → LutzVal := fun k =>
    .pair (.nat cnt) (.pair (.pair (.word w) (.pair tag (.nat (2 ^ m))))
      (.pair (.nat k) (.nat (accAt k))))
  have hstep : ∀ k < cnt, EP O (4 * simB + 50 * tagB + 160 * w.length + 740) stepW (stAt k) (stAt (k + 1)) := by
    intro k hk
    have hkj : 2 ^ m + k < w.length := by omega
    have hacc_le : accAt k ≤ 2 ^ w.length :=
      (haccAt_le k).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h1 := epPrimFst O (.nat cnt)
      (.pair (.pair (.word w) (.pair tag (.nat (2 ^ m)))) (.pair (.nat k) (.nat (accAt k))))
    have h2 := epPrimSnd O (.nat cnt)
      (.pair (.pair (.word w) (.pair tag (.nat (2 ^ m)))) (.pair (.nat k) (.nat (accAt k))))
    have hs := eval_predFacStepProg w htag hsim hkj hacc_le
    dsimp only at hs
    have hacc_succ : accAt (k + 1) = match pred (2 ^ m + k) with
        | none => accAt k | some b => if w.getD (2 ^ m + k) false = b then 2 * accAt k else 0 := by
      dsimp only [accAt]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← hacc_succ] at hs
    have hlogk : Nat.log2 k ≤ w.length := (Nat.log2_le_self _).trans (by omega)
    have hlogk1 : Nat.log2 (k + 1) ≤ w.length := (Nat.log2_le_self _).trans (by omega)
    have hlogak : Nat.log2 (accAt k) ≤ w.length :=
      (log2_le_of_le hacc_le).trans (by rw [Nat.log2_two_pow])
    have hacc1_le : accAt (k + 1) ≤ 2 ^ w.length :=
      (haccAt_le (k + 1)).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hlogak1 : Nat.log2 (accAt (k + 1)) ≤ w.length :=
      (log2_le_of_le hacc1_le).trans (by rw [Nat.log2_two_pow])
    exact epWk (epPair h1 (epComp h2 hs)) (by simp only [valSize, Nat.log2_two_pow] at htag ⊢; omega)
  have hcnt_eq : hi - 2 ^ m = cnt := rfl
  have hloop := epIter stAt (epPrimFst O (.nat cnt)
    (.pair (.pair (.word w) (.pair tag (.nat (2 ^ m)))) (.pair (.nat 0) (.nat (accAt 0))))) hstep
  have hfin := epSnd (epSnd (epSnd (epComp hwi hloop)))
  have hmul : cnt * (4 * simB + 50 * tagB + 160 * w.length + 740 + 1) ≤
      w.length * (4 * simB + 50 * tagB + 160 * w.length + 750) := Nat.mul_le_mul hcnt_le (by omega)
  have hlog_res : Nat.log2 (accAt cnt) ≤ w.length :=
    (log2_le_of_le ((haccAt_le cnt).trans (Nat.pow_le_pow_right (by decide) hcnt_le))).trans
      (by rw [Nat.log2_two_pow])
  have htot : w.length * (4 * simB + 50 * tagB + 160 * w.length + 750) +
      (200 * w.length + 60 * tagB + 800) ≤
      (w.length + 1) * (4 * simB + 80 * tagB + 240 * w.length + 800) :=
    nat_step_mul_le (by omega) (by omega)
  have htot2 := (Nat.add_le_add_right hmul (200 * w.length + 60 * tagB + 800)).trans htot
  exact epWk (by dsimp only [predFacProg]; exact hfin)
    (by simp only [hcnt_eq, valSize, Nat.log2_two_pow, log2_zero_eq, log2_one_eq]
          at htag hval_v0 htot2 ⊢; omega)

private theorem eval_predBlockNumProg {A : Oracle} {simProg : LutzProg} {simB : ℕ}
    (w : Word) {m : ℕ} (hm : m ≤ Nat.log2 w.length + 1)
    (hsim : ∀ e < m, ∀ i < w.length, ∃ v r,
      evalProg (totalOracle A) simB simProg (.pair (.nat e) (.nat i)) = some (.done v, r) ∧
      valSize v ≤ simB + 2 * w.length + 10 ∧
      simOutToOptBool v = runBool A i (decodeProg e) (natToWord i)) :
    ∃ r, evalProg (totalOracle A)
      ((m + 1) * ((w.length + 1) * (4 * simB + 320 * w.length + 880) + 120 * w.length + 400))
      (predBlockNumProg simProg) (.pair (.word w) (.nat m)) =
      some (.done (.nat (predBlockNum A m w)), r) := by
  let O := totalOracle A
  set v0 : LutzVal := .pair (.word w) (.nat m)
  set facB := (w.length + 1) * (4 * simB + 320 * w.length + 880)
  have hm_le : m ≤ w.length + 1 := by have := Nat.log2_le_self w.length; omega
  have hlogm : Nat.log2 m ≤ w.length + 1 := (Nat.log2_le_self _).trans hm_le
  let sumAt : ℕ → ℕ := fun k =>
    ((List.range k).map fun e =>
      blockFac (fun i => runBool A i (decodeProg e) (natToWord i)) m w * 2 ^ (m - 1 - e)).sum
  have hsumAt_le : ∀ k ≤ m, sumAt k ≤ 2 ^ (m + w.length) := fun k hk => by
    have h1 : sumAt k ≤ predBlockNum A m w := by
      unfold predBlockNum; dsimp only [sumAt]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      exact Nat.le_add_right_of_le (by
        rw [hd, List.range_add, List.map_append, List.sum_append]; exact Nat.le_add_right _ _)
    exact h1.trans (predBlockNum_le A m w)
  let stAt : ℕ → LutzVal := fun k => .pair (.pair (.word w) (.nat m)) (.pair (.nat k) (.nat (sumAt k)))
  have hstep : ∀ k < m, EP O (facB + 100 * w.length + 240) (predBlockStepProg simProg) (stAt k) (stAt (k + 1)) := by
    intro k hk
    have hctx := epPrimFst O v0 (.pair (.nat k) (.nat (sumAt k)))
    have hst := epPrimSnd O v0 (.pair (.nat k) (.nat (sumAt k)))
    have hwP := epFst hctx
    have hmP := epSnd hctx
    have hkP := epFst hst
    have hsmP := epSnd hst
    have htag_k : valSize (.nat k) ≤ w.length + 1 := by
      have : Nat.log2 k ≤ w.length := (Nat.log2_le_self _).trans (by omega)
      simp only [valSize]; omega
    obtain ⟨rfac0, hfac0⟩ := eval_predFacProg w hm htag_k (fun i hi => by
      obtain ⟨v, r, hv1, hv2, hv3⟩ := hsim k hk i hi
      exact ⟨v, r, hv1, by omega, hv3⟩)
    have hfac' : EP O facB (predFacProg simProg) (.pair (.word w) (.pair (.nat k) (.nat m)))
        (.nat (blockFac (fun i => runBool A i (decodeProg k) (natToWord i)) m w)) :=
      epWk ⟨rfac0, hfac0⟩ (Nat.mul_le_mul_left _ (by omega))
    have hfac := epComp (epPair hwP (epPair hkP hmP)) hfac'
    have hwt := epPow2 (epSub (epSub hmP (epConst1 O (stAt k))) hkP)
    have hsum' := epAdd hsmP (epMul hfac hwt)
    have hk1 := epAdd hkP (epConst1 O (stAt k))
    have hp2 := epPair hctx (epPair hk1 hsum')
    have hsum_succ : sumAt (k + 1) = sumAt k +
        blockFac (fun i => runBool A i (decodeProg k) (natToWord i)) m w * 2 ^ (m - 1 - k) := by
      dsimp only [sumAt]; rw [List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    rw [← hsum_succ] at hp2
    have := Nat.log2_le_self k
    have := Nat.log2_le_self (k + 1)
    have := Nat.log2_le_self (m - 1)
    have := Nat.log2_le_self (m - 1 - k)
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
    have hv0 : valSize v0 ≤ 2 * w.length + 6 := by simp only [v0, valSize]; omega
    exact epWk (by dsimp only [predBlockStepProg]; exact hp2)
      (by simp only [valSize, Nat.log2_two_pow, log2_one_eq] at hv0 ⊢; omega)
  have hinit := epPair (epId O v0) (epPair (epConst0 O v0) (epConst0 O v0))
  have hloop := epIter stAt (epSnd (epPrimFst O v0 (.pair (.nat 0) (.nat 0)))) hstep
  have hadd := epAdd (epSnd (epSnd (epComp hinit hloop))) (epConst1 O v0)
  have hlogsm : Nat.log2 (sumAt m) ≤ 2 * w.length + 1 :=
    (log2_le_of_le (hsumAt_le m le_rfl)).trans (by rw [Nat.log2_two_pow]; omega)
  have hlogbn : Nat.log2 (sumAt m + 1) ≤ 2 * w.length + 2 :=
    (log2_le_of_le (predBlockNum_le A m w)).trans (by rw [Nat.log2_two_pow]; omega)
  have htot : m * (facB + 100 * w.length + 240 + 1) + (80 * w.length + 240) ≤
      (m + 1) * (facB + 120 * w.length + 400) :=
    nat_step_mul_le (by omega) (by omega)
  have hv0 : valSize v0 ≤ 2 * w.length + 6 := by simp only [v0, valSize]; omega
  exact epWk (by dsimp only [predBlockNumProg]; exact hadd)
    (by simp only [valSize, log2_zero_eq, log2_one_eq] at hv0 htot ⊢; omega)

private lemma predMixNum_le (A : Oracle) (w : Word) :
    predMixNum A w ≤ 2 ^ (w.length + 3 * (Nat.log2 w.length + 1) + 2) := by
  unfold predMixNum
  set K := Nat.log2 w.length + 1
  have hterm : ∀ m < K, predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1)) ≤
      2 ^ (w.length + 2 * K) := fun m hm => by
    calc predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))
        ≤ 2 ^ (m + w.length) * 2 ^ (2 * K - (2 * m + 1)) :=
          Nat.mul_le_mul_right _ (predBlockNum_le A m w)
      _ = 2 ^ (m + w.length + (2 * K - (2 * m + 1))) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (w.length + 2 * K) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : ((List.range K).map fun m => predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))).sum ≤
      K * 2 ^ (w.length + 2 * K) := by
    have hgen : ∀ k ≤ K, ((List.range k).map fun m =>
        predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))).sum ≤ k * 2 ^ (w.length + 2 * K) := by
      intro k hk; induction k with
      | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, zero_mul, le_refl]
      | succ r ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add (ih (by omega)) (hterm r (by omega))
    exact hgen K le_rfl
  have hK2 : K + 1 ≤ 2 ^ (K + 1) := by have := Nat.lt_two_pow_self (n := K + 1); omega
  have h2K_le : 2 ^ K ≤ 2 ^ (w.length + 2 * K) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcomb : K * 2 ^ (w.length + 2 * K) + 2 ^ K ≤ (K + 1) * 2 ^ (w.length + 2 * K) := by
    rw [Nat.add_mul K 1 _, Nat.one_mul]; exact Nat.add_le_add_left h2K_le _
  have hcomb2 : (K + 1) * 2 ^ (w.length + 2 * K) ≤ 2 ^ (K + 1) * 2 ^ (w.length + 2 * K) :=
    Nat.mul_le_mul_right _ hK2
  rw [← Nat.pow_add] at hcomb2
  exact (Nat.add_le_add_right hsum (2 ^ K)).trans (hcomb.trans (hcomb2.trans
    (Nat.pow_le_pow_right (by decide) (by omega))))

private lemma predMix_step1_arith (K w f : ℕ) :
    (K + 1) * (f + 120 * w + 400) + 180 * w + 361 ≤
      (K + 1) * (f + 320 * w + 880) := by
  have hsp : f + 320 * w + 880 = (f + 120 * w + 400) + (200 * w + 480) := by omega
  have hle : 180 * w + 361 ≤ (K + 1) * (200 * w + 480) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (200 * w + 480) (Nat.succ_pos K))
  calc (K + 1) * (f + 120 * w + 400) + 180 * w + 361
      = (K + 1) * (f + 120 * w + 400) + (180 * w + 361) := Nat.add_assoc _ _ _
    _ ≤ (K + 1) * (f + 120 * w + 400) + (K + 1) * (200 * w + 480) :=
        Nat.add_le_add_left hle _
    _ = (K + 1) * (f + 320 * w + 880) := by rw [← Nat.mul_add (K + 1), ← hsp]

private theorem eval_predMixProg {A : Oracle} {simProg : LutzProg} {simB : ℕ}
    (w : Word)
    (hsim : ∀ e < Nat.log2 w.length + 1, ∀ i < w.length, ∃ v r,
      evalProg (totalOracle A) simB simProg (.pair (.nat e) (.nat i)) = some (.done v, r) ∧
      valSize v ≤ simB + 2 * w.length + 10 ∧
      simOutToOptBool v = runBool A i (decodeProg e) (natToWord i)) :
    runRat A ((Nat.log2 w.length + 2) ^ 2 *
      ((w.length + 1) * (4 * simB + 320 * w.length + 880) + 320 * w.length + 880))
      (predMixProg simProg) w = some ((predMixMart A).val w) := by
  let O := totalOracle A
  set K := Nat.log2 w.length + 1
  set facB := (w.length + 1) * (4 * simB + 320 * w.length + 880)
  set bnB := (K + 1) * (facB + 120 * w.length + 400)
  have := Nat.log2_le_self w.length
  have := Nat.log2_le_self K
  have := Nat.log2_le_self (2 * K)
  let sumAt : ℕ → ℕ := fun k =>
    ((List.range k).map fun m => predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))).sum
  have hsumAt_le : ∀ k ≤ K, sumAt k ≤ 2 ^ (w.length + 3 * K + 2) := fun k hk => by
    have h1 : sumAt k ≤ predMixNum A w := by
      unfold predMixNum; dsimp only [sumAt]
      change ((List.range k).map fun m => predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))).sum ≤
        ((List.range K).map fun m => predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1))).sum + 2 ^ K
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      exact Nat.le_add_right_of_le (by
        rw [hd, List.range_add, List.map_append, List.sum_append]; exact Nat.le_add_right _ _)
    exact h1.trans (predMixNum_le A w)
  let stAt : ℕ → LutzVal := fun k => .pair (.pair (.word w) (.nat K)) (.pair (.nat k) (.nat (sumAt k)))
  have hstep : ∀ m < K, EP O (bnB + 180 * w.length + 360) (predMixStepProg simProg) (stAt m) (stAt (m + 1)) := by
    intro m hm
    have hctx := epPrimFst O (.pair (.word w) (.nat K)) (.pair (.nat m) (.nat (sumAt m)))
    have hst := epPrimSnd O (.pair (.word w) (.nat K)) (.pair (.nat m) (.nat (sumAt m)))
    have hwP := epFst hctx
    have hkP := epSnd hctx
    have hmP := epFst hst
    have hsmP := epSnd hst
    obtain ⟨rbn0, hbn0⟩ := eval_predBlockNumProg (m := m) w (by omega)
      (fun e he i hi => hsim e (by omega) i hi)
    have hbn' : EP O bnB (predBlockNumProg simProg) (.pair (.word w) (.nat m)) (.nat (predBlockNum A m w)) :=
      epWk ⟨rbn0, hbn0⟩ (Nat.mul_le_mul_right _ (by omega))
    have hbn := epComp (epPair hwP hmP) hbn'
    have h2K := epMul (epConst2 O (stAt m)) hkP
    have h2m1 := epAdd (epMul (epConst2 O (stAt m)) hmP) (epConst1 O (stAt m))
    have hsh := epPow2 (epSub h2K h2m1)
    have hsum' := epAdd hsmP (epMul hbn hsh)
    have hm1 := epAdd hmP (epConst1 O (stAt m))
    have hp2 := epPair hctx (epPair hm1 hsum')
    have hsum_succ : sumAt (m + 1) = sumAt m + predBlockNum A m w * 2 ^ (2 * K - (2 * m + 1)) := by
      dsimp only [sumAt]; rw [List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    rw [← hsum_succ] at hp2
    have := Nat.log2_le_self m
    have := Nat.log2_le_self (m + 1)
    have := Nat.log2_le_self (2 * m)
    have := Nat.log2_le_self (2 * m + 1)
    have := Nat.log2_le_self (2 * K - (2 * m + 1))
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
    exact epWk (by dsimp only [predMixStepProg]; exact hp2)
      (by simp only [valSize, Nat.log2_two_pow, log2_one_eq, log2_two_eq]; omega)
  have hkP := epAdd (epLog2 (epPrimWordLen O w)) (epConst1 O (.word w))
  have hinit := epPair (epPair (epId O (.word w)) hkP) (epPair (epConst0 O (.word w)) (epConst0 O (.word w)))
  have hloop := epIter stAt (epSnd (epPrimFst O (.pair (.word w) (.nat K)) (.pair (.nat 0) (.nat 0)))) hstep
  have hs2 := epSnd (epSnd (epComp hinit hloop))
  have hrat := epRatMk (epAdd hs2 (epPow2 hkP)) (epPow2 (epMul (epConst2 O (.word w)) hkP))
  have := Nat.log2_le_self (Nat.log2 w.length)
  have hlogsmK : Nat.log2 (sumAt K) ≤ 4 * w.length + 5 :=
    (log2_le_of_le (hsumAt_le K le_rfl)).trans (by rw [Nat.log2_two_pow]; omega)
  have hlognum : Nat.log2 (sumAt K + 2 ^ K) ≤ 4 * w.length + 5 :=
    (log2_le_of_le (predMixNum_le A w)).trans (by rw [Nat.log2_two_pow]; omega)
  have hval_rat : valSize (.rat (((sumAt K + 2 ^ K : ℕ) : ℚ) / ((2 ^ (2 * K) : ℕ) : ℚ))) ≤
      7 * w.length + 15 := by
    have h1 := valSize_rat_div (sumAt K + 2 ^ K) (2 ^ (2 * K))
    rw [Nat.log2_two_pow] at h1; omega
  have htot : K * (bnB + 180 * w.length + 360 + 1) + (150 * w.length + 380) ≤
      (K + 1) ^ 2 * (facB + 320 * w.length + 880) := by
    dsimp only [bnB]
    have hstep1 := predMix_step1_arith K w.length facB
    have h1 := Nat.mul_le_mul_left K hstep1
    have h2 : K * (K + 1) + 1 ≤ (K + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.add_mul K 1 (K + 1), Nat.one_mul]; omega
    have h3 : 150 * w.length + 380 ≤ facB + 320 * w.length + 880 := by omega
    calc K * ((K + 1) * (facB + 120 * w.length + 400) + 180 * w.length + 361) +
          (150 * w.length + 380)
        ≤ K * ((K + 1) * (facB + 320 * w.length + 880)) + (facB + 320 * w.length + 880) :=
          Nat.add_le_add h1 h3
      _ = (K * (K + 1) + 1) * (facB + 320 * w.length + 880) := by
          rw [Nat.add_mul (K * (K + 1)) 1, Nat.one_mul, Nat.mul_assoc]
      _ ≤ (K + 1) ^ 2 * (facB + 320 * w.length + 880) := Nat.mul_le_mul_right _ h2
  have hK_eq : Nat.log2 w.length + 1 = K := rfl
  have hfinal : EP O ((K + 1) ^ 2 * (facB + 320 * w.length + 880)) (predMixProg simProg) (.word w)
      (.rat (((sumAt K + 2 ^ K : ℕ) : ℚ) / ((2 ^ (2 * K) : ℕ) : ℚ))) :=
    epWk (by dsimp only [predMixProg]; exact hrat)
      (by simp only [hK_eq, valSize, Nat.log2_two_pow, log2_zero_eq, log2_one_eq,
            log2_two_eq] at hval_rat htot ⊢; omega)
  obtain ⟨rf, hfinal'⟩ := hfinal
  unfold runRat runVal
  rw [predMixMart_val_eq_div]
  change (match match evalProg O _ _ (.word w) with
    | some (.done out, _) => some out | _ => none with
    | some (.rat q) => some q | _ => none) = some ((predMixNum A w : ℚ) / ((2 ^ (2 * K) : ℕ) : ℚ))
  rw [← hK_eq] at hfinal'
  rw [hfinal']; rfl

private def simOracleProg (Q : LutzProg) : LutzProg :=
  -- Input: `(e, i)` → `simWithOracleProg Q (.nil, (e, (natToWord i, i)))`
  let eP : LutzProg := .prim .fst
  let iP : LutzProg := .prim .snd
  let argP : LutzProg := .comp iP (.prim .natToWord)
  .comp (.mkPair (.constVal .nil) (.mkPair eP (.mkPair argP iP))) (simWithOracleProg Q)

private theorem isOracleFree_simOracleProg {Q : LutzProg} (hQ : isOracleFree Q = true) :
    isOracleFree (simOracleProg Q) = true := by
  simp only [simOracleProg, isOracleFree, Bool.and_self, isOracleFree_simWithOracleProg hQ]

private lemma simOracle_arith {n i le : ℕ} (hi : i < n) (hle : le ≤ n) :
    let V_c := le + 1
    let V_a := i + 1
    let V_b := i + 1
    (i + 2) * ((2 * (V_a + i) + 20) + 12 * i +
      100 * (1 + V_c + V_a + V_b + (i + 1) * (V_a + i + 6)) + 240) + 80 ≤
      300 * (n + 1) ^ 3 + 1800 * (n + 1) ^ 2 + 1500 := by
  intro V_c V_a V_b
  set N := n + 1
  have h1 : (i + 1) * (i + 1 + i + 6) ≤ 2 * N ^ 2 + 6 * N :=
    (Nat.mul_le_mul (by omega : i + 1 ≤ N) (by omega : i + 1 + i + 6 ≤ 2 * N + 6)).trans_eq
      (by rw [Nat.mul_add N, Nat.mul_left_comm N 2 N, ← Nat.pow_two, Nat.mul_comm N 6])
  have h2 : (2 * (V_a + i) + 20) + 12 * i +
      100 * (1 + V_c + V_a + V_b + (i + 1) * (V_a + i + 6)) + 240 ≤ 200 * N ^ 2 + 1200 * N + 1000 := by
    dsimp only [V_c, V_a, V_b]; have := h1; omega
  have h3 := (Nat.mul_le_mul (by omega : i + 2 ≤ N) h2).trans_eq (by
    rw [Nat.mul_add N, Nat.mul_add N, Nat.mul_left_comm N 200, ← Nat.pow_succ',
      Nat.mul_left_comm N 1200, ← Nat.pow_two, Nat.mul_comm N 1000])
  have hN1 : 2 ≤ N := by omega
  have h1000 : 1000 * N ≤ 600 * N ^ 2 := by
    rw [Nat.mul_comm 1000 N]
    exact (Nat.mul_le_mul_left N (by omega : 1000 ≤ 600 * N)).trans_eq
      (by rw [Nat.mul_left_comm N 600 N, ← Nat.pow_two])
  have h80 : 80 ≤ 100 * N ^ 3 :=
    Nat.le_trans (by decide) (Nat.mul_le_mul_left 100 (Nat.one_le_pow 3 N (by omega)))
  have h4 := Nat.add_le_add (Nat.add_le_add_left h1000 (200 * N ^ 3 + 1200 * N ^ 2)) h80
  clear h1 h2 h1000 h80
  have : 200 * N ^ 3 + 1200 * N ^ 2 + 600 * N ^ 2 + 100 * N ^ 3 = 300 * N ^ 3 + 1800 * N ^ 2 := by
    omega
  exact ((Nat.add_le_add_right h3 80).trans h4).trans (by rw [this]; exact Nat.le_add_right _ 1500)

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
  have heP := epPrimFst O (.nat e) (.nat i)
  have hiP := epPrimSnd O (.nat e) (.nat i)
  have hp3 := epPair (epConst O .nil v0) (epPair heP (epPair (epNatToWord hiP) hiP))
  have harith := simOracle_arith (n := w.length) (i := i) (le := Nat.log2 e) hi hloge
  have hmono_prod : (i + 2) * ((2 * (valSize (.word (natToWord i)) + i) + 20) + 12 * i +
      100 * (valSize .nil + valSize (.nat e) + valSize (.word (natToWord i)) + valSize (.nat i) +
        (i + 1) * (valSize (.word (natToWord i)) + i + 6)) + 240) ≤
      (i + 2) * ((2 * (i + 1 + i) + 20) + 12 * i +
        100 * (1 + (Nat.log2 e + 1) + (i + 1) + (i + 1) + (i + 1) * (i + 1 + i + 6)) + 240) := by
    apply Nat.mul_le_mul_left
    have hmul : (i + 1) * (valSize (.word (natToWord i)) + i + 6) ≤ (i + 1) * (i + 1 + i + 6) :=
      Nat.mul_le_mul_left _ (by simp only [valSize]; omega)
    simp only [valSize] at hmul ⊢; omega
  obtain ⟨rsim, hsim⟩ := eval_simWithOracleProg (A := A) (Q := Q)
    (ctx := .nil) (av := .word (natToWord i)) (code := e) (bud := i) hQ
  have hsim_bud : (i + 2) * ((2 * (valSize (.word (natToWord i)) + i) + 20) + 12 * i +
      100 * (valSize .nil + valSize (.nat e) + valSize (.word (natToWord i)) + valSize (.nat i) +
        (i + 1) * (valSize (.word (natToWord i)) + i + 6)) + 240) + 80 ≤
      300 * (w.length + 1) ^ 3 + 1800 * (w.length + 1) ^ 2 + 1500 :=
    (Nat.add_le_add_right hmono_prod 80).trans harith
  have hc := epComp hp3 (epWk ⟨rsim, hsim⟩ hsim_bud)
  set out := match evalProg (totalOracle A) i (decodeProg e) (.word (natToWord i)) with
    | none => LutzVal.pair (.nat 0) .nil
    | some (.done x, _) => LutzVal.pair (.nat 1) x
    | some (.need q, _) => LutzVal.pair (.nat 2) (.word q)
  have hN2 : w.length + 1 ≤ (w.length + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have hc_m : EP O simB (simOracleProg Q) v0 out :=
    epWk (by dsimp only [simOracleProg]; exact hc) (by simp only [valSize]; omega)
  obtain ⟨r', hc'⟩ := hc_m
  have hsz : valSize out ≤ simB + 2 * w.length + 10 := by
    have h1 := evalProg_done_size_le hc'
    have hv0 : valSize v0 = Nat.log2 e + 1 + (Nat.log2 i + 1) + 1 := rfl
    have hsub : simB - r' ≤ simB := Nat.sub_le _ _
    omega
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

private lemma pMix_bud_le (n : ℕ) :
    (Nat.log2 n + 2) ^ 2 *
      ((n + 1) * (4 * (300 * (n + 1) ^ 3 + 2000 * (n + 1) ^ 2 + 2000) + 320 * n + 880) +
        320 * n + 880) ≤
    (⟨80000, 6⟩ : PolyBound).eval n := by
  set N := n + 1
  have hlogw := Nat.log2_le_self n
  have hN1 : 1 ≤ N := Nat.succ_pos n
  have hK2 : (Nat.log2 n + 2) ^ 2 ≤ 4 * N ^ 2 :=
    (Nat.pow_le_pow_left (by omega) 2).trans_eq (Nat.mul_pow 2 N 2)
  have hN3 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by decide)
  have hN4 : N ≤ N ^ 4 := Nat.le_self_pow (by decide) N
  have hN_3 : N ≤ N ^ 3 := Nat.le_self_pow (by decide) N
  have h1N3 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN1
  have h1N4 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
  have h1 : 4 * (300 * N ^ 3 + 2000 * N ^ 2 + 2000) + 320 * n + 880 ≤ 18500 * N ^ 3 := by
    have := Nat.mul_le_mul_left 8000 hN3
    have := Nat.mul_le_mul_left 320 ((Nat.le_succ n).trans hN_3)
    have := Nat.le_mul_of_pos_right 8880 h1N3
    have : 4 * (300 * N ^ 3 + 2000 * N ^ 2 + 2000) = 1200 * N ^ 3 + 8000 * N ^ 2 + 8000 := by
      rw [Nat.mul_add 4, Nat.mul_add 4, ← Nat.mul_assoc 4, ← Nat.mul_assoc 4]
    omega
  have h2 : N * (4 * (300 * N ^ 3 + 2000 * N ^ 2 + 2000) + 320 * n + 880) ≤ 18500 * N ^ 4 :=
    (Nat.mul_le_mul_left N h1).trans_eq (by rw [Nat.mul_left_comm, ← Nat.pow_succ'])
  have hinner : N * (4 * (300 * N ^ 3 + 2000 * N ^ 2 + 2000) + 320 * n + 880) +
      320 * n + 880 ≤ 19800 * N ^ 4 := by
    have ha := Nat.mul_le_mul_left 320 ((Nat.le_succ n).trans hN4)
    have hb := Nat.le_mul_of_pos_right 880 h1N4
    clear h1 hK2 hN3 hN_3 h1N3 hlogw hN1 hN4 h1N4
    omega
  have hprod := (Nat.mul_le_mul hK2 hinner).trans_eq
    (by rw [Nat.mul_assoc, Nat.mul_left_comm (N ^ 2), ← Nat.mul_assoc, ← Nat.pow_add])
  exact hprod.trans (Nat.mul_le_mul_right _ (by decide))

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
        exact runRat_mono (pMix_bud_le w.length) (eval_predMixProg w hsim) }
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
            obtain ⟨rc, hc⟩ := evalProg_comp_spec h1 (evalProg_query_spec satOracle q)
            exact ⟨_, evalProg_mono (g₂ := 2 * (valSize (.word (natToWord i)) + i) + 20)
              (by simp only [valSize] at hqlt ⊢; omega) hc⟩)
        exact runRat_mono (pMix_bud_le w.length) (eval_predMixProg w hsim) }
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
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil]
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
    | nil => simp only [List.map_nil, List.sum_nil, add_zero, mul_zero]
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
    | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, zero_mul, le_refl]
    | succ r ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ih (blockFac_le_two_pow (simAdvPred e r) m w)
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
      = 2 ^ (f m + 1) * (((List.range m).map fun e => 2 ^ (m - 1 - e)).sum + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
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
    | nil => simp only [List.map_nil, List.sum_nil, add_zero, mul_zero]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hf := advInnerNum_fair f x m w
      have hmul : advInnerNum f x m (w ++ [false]) * 2 ^ (m - 1 - x) +
          advInnerNum f x m (w ++ [true]) * 2 ^ (m - 1 - x) =
          2 * (advInnerNum f x m w * 2 ^ (m - 1 - x)) := by
        rw [← Nat.add_mul, hf, Nat.mul_assoc]
      omega
  have := hgen (List.range m); omega

private lemma advBlockNum_le (f : ℕ → ℕ) (m : ℕ) (w : Word) :
    advBlockNum f m w ≤ 2 ^ (m + w.length + f m + 1) := by
  unfold advBlockNum
  have hgen : ∀ l : List ℕ,
      (l.map fun e => advInnerNum f e m w * 2 ^ (m - 1 - e)).sum ≤
      (l.map fun e => 2 ^ (w.length + f m + 1) * 2 ^ (m - 1 - e)).sum := by
    intro l; induction l with
    | nil => simp only [List.map_nil, List.sum_nil, le_refl]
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
    rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_le_add_left h3 _
  rw [h2, ← Nat.pow_add] at h4
  have h5 : w.length + f m + 1 + m = m + w.length + f m + 1 := by omega
  rw [h5] at h4
  exact (Nat.add_le_add_right h1 _).trans h4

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
      | nil => simp only [List.map_nil, List.sum_nil, Nat.cast_zero, zero_div]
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
      2 ^ (w.length + D) := fun m hm => by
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
      | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, zero_mul, le_refl]
      | succ r ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add (ih (by omega)) (hterm r (by omega))
    exact hgen K le_rfl
  have hK2 : K + 1 ≤ 2 ^ (K + 1) := by have := Nat.lt_two_pow_self (n := K + 1); omega
  have htail_le : 2 ^ (K + f K + 1) ≤ 2 ^ (w.length + D) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hcomb : K * 2 ^ (w.length + D) + 2 ^ (K + f K + 1) ≤ (K + 1) * 2 ^ (w.length + D) := by
    rw [Nat.add_mul K 1 _, Nat.one_mul]; exact Nat.add_le_add_left htail_le (K * 2 ^ (w.length + D))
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
  set K : ℕ := B.num.natAbs
  have hK : B ≤ (K : ℚ) := rat_le_natAbs B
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
    rw [decodeProg_encodeProg, natToWord_wordToNat,
      evalProg_oracleFree (O₁ := lookupTable []) (O₂ := totalOracle emptyOracle) i hfree]
    cases hev : evalProg (totalOracle emptyOracle) i V (.word (pairWord (natToWord i) α)) with
    | none => rw [hev] at hrun; dsimp only [Option.bind] at hrun; cases hrun
    | some p =>
      rcases p with ⟨res, r⟩
      cases res with
      | need q => rw [hev] at hrun; dsimp only [Option.bind] at hrun; cases hrun
      | done val =>
        cases val with
        | bool b =>
          rw [hev] at hrun
          dsimp only [Option.bind] at hrun; exact hrun
        | _ => rw [hev] at hrun; dsimp only [Option.bind] at hrun; cases hrun
  have hfac := blockFac_charPrefix_eq (simAdvPred e a) L (by omega) hpred
  have hinner_ge : 2 ^ (2 ^ m - 1) ≤ advInnerNum f e m (charPrefix L N) := by
    unfold advInnerNum
    have hle := list_mem_le_sum_nat (List.range (2 ^ (f m + 1)))
      (fun x => blockFac (simAdvPred e x) m (charPrefix L N)) (List.mem_range.mpr ha_lt)
    rw [hfac] at hle; exact hle
  have hnum_ge : 2 ^ (2 ^ m - 1) ≤ advBlockNum f m (charPrefix L N) := by
    unfold advBlockNum
    have hle := list_mem_le_sum_nat (List.range m)
      (fun x => advInnerNum f x m (charPrefix L N) * 2 ^ (m - 1 - x)) (List.mem_range.mpr he_lt)
    have hmul : advInnerNum f e m (charPrefix L N) ≤
        advInnerNum f e m (charPrefix L N) * 2 ^ (m - 1 - e) :=
      Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
    omega
  have hcomp := mixMart_ge_component (advBlockMart f) (advBlockMart_eq_one_of_le f) (mlt_charPrefix L m)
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
  decide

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
  have heaP := epPrimFst O (.pair (.nat e) (.nat a)) (.nat i)
  have hiP := epPrimSnd O (.pair (.nat e) (.nat a)) (.nat i)
  have hp3 := epPair (epFst heaP)
    (epPair (epConst O (.list []) v0) (epPair (epPairWord (epNatToWord hiP) (epNatToWord (epSnd heaP))) hiP))
  have hc := epComp hp3 ⟨0, evalProg_simTable_spec O e [] (.word (pairWord (natToWord i) (natToWord a))) i⟩
  set out := match evalProg (lookupTable []) i (decodeProg e)
      (.word (pairWord (natToWord i) (natToWord a))) with
    | none => LutzVal.pair (.nat 0) .nil
    | some (.done x, _) => LutzVal.pair (.nat 1) x
    | some (.need q, _) => LutzVal.pair (.nat 2) (.word q)
  have hc' : EP O simB simAdvProg v0 out :=
    epWk (by dsimp only [simAdvProg]; exact hc)
      (by simp only [valSize, valSize.valSizeList, pairWord_length]; omega)
  obtain ⟨r', hr'⟩ := hc'
  have hsz : valSize out ≤ simB + 2 * w.length + (w.length + F + 6) + 10 := by
    have h1 := evalProg_done_size_le hr'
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
  exact ⟨out, r', hr', hsz, hspec⟩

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
  have hP := isOracleFree_predMixProg isOracleFree_simAdvProg
  have hAIS : isOracleFree advInnerStepProg = true := by
    have hPF : isOracleFree (predFacProg simAdvProg) = true := by
      have hN : isOracleFree (predFacNextProg simAdvProg) = true := by
        simp only [predFacNextProg, isOracleFree, Bool.and_self, isOracleFree_simAdvProg]
      have hS : isOracleFree (predFacStepProg simAdvProg) = true := by
        simp only [predFacStepProg, isOracleFree, Bool.and_self, hN]
      have hHi : isOracleFree predFacHiProg = true := by decide
      simp only [predFacProg, isOracleFree, Bool.and_self, hHi, hS]
    simp only [advInnerStepProg, isOracleFree, Bool.and_self, hPF]
  have hAI : isOracleFree advInnerProg = true := by
    simp only [advInnerProg, isOracleFree, Bool.and_self, hAIS]
  have hABS : isOracleFree advBlockStepProg = true := by
    simp only [advBlockStepProg, isOracleFree, Bool.and_self, hAI]
  have hABN : isOracleFree advBlockNumProg = true := by
    simp only [advBlockNumProg, isOracleFree, Bool.and_self, hABS]
  have hAMS : isOracleFree (advMixStepProg fProg) = true := by
    simp only [advMixStepProg, isOracleFree, Bool.and_self, hABN, h]
  simp only [advMixProg, isOracleFree, Bool.and_self, hAMS, h]

private theorem eval_advInnerProg {f : ℕ → ℕ} (w : Word) {e m : ℕ}
    (hm : m ≤ Nat.log2 w.length + 1) (he : e < m) :
    let F := f m
    let facB := (w.length + 1) * (400 * w.length + 120 * F + 1660)
    ∃ r, evalProg (totalOracle emptyOracle)
      ((2 ^ (F + 1) + 1) * (facB + 120 * w.length + 80 * F + 440))
      advInnerProg (.pair (.pair (.pair (.word w) (.nat e)) (.nat m)) (.nat (2 ^ (F + 1)))) =
      some (.done (.nat (advInnerNum f e m w)), r) := by
  dsimp only
  let O := totalOracle emptyOracle
  set F := f m
  set lim := 2 ^ (F + 1)
  set facB := (w.length + 1) * (400 * w.length + 120 * F + 1660)
  set ctx : LutzVal := .pair (.pair (.word w) (.nat e)) (.nat m)
  set v0 : LutzVal := .pair ctx (.nat lim)
  have hlogw : Nat.log2 w.length ≤ w.length := Nat.log2_le_self _
  have hlogm : Nat.log2 m ≤ w.length + 1 := (Nat.log2_le_self _).trans (by omega)
  have hloge : Nat.log2 e ≤ w.length := (Nat.log2_le_self _).trans (by omega)
  have hloglim : Nat.log2 lim = F + 1 := Nat.log2_two_pow
  let sumAt : ℕ → ℕ := fun k => ((List.range k).map fun a => blockFac (simAdvPred e a) m w).sum
  have hsumAt_le : ∀ k ≤ lim, sumAt k ≤ 2 ^ (w.length + F + 1) := fun k hk => by
    have h1 : sumAt k ≤ advInnerNum f e m w := by
      unfold advInnerNum; dsimp only [sumAt]
      change ((List.range k).map fun a => blockFac (simAdvPred e a) m w).sum ≤
        ((List.range lim).map fun a => blockFac (simAdvPred e a) m w).sum
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      rw [hd, List.range_add, List.map_append, List.sum_append]; exact Nat.le_add_right _ _
    exact h1.trans (advInnerNum_le f e m w)
  let stAt : ℕ → LutzVal := fun k => .pair (.nat lim) (.pair ctx (.pair (.nat k) (.nat (sumAt k))))
  let stepW : LutzProg := .mkPair (.prim .fst) (.comp (.prim .snd) advInnerStepProg)
  have hstep : ∀ k < lim, EP O (facB + 100 * w.length + 60 * F + 380) stepW (stAt k) (stAt (k + 1)) := by
    intro k hk
    have h1 := epPrimFst O (.nat lim) (.pair ctx (.pair (.nat k) (.nat (sumAt k))))
    have h2 := epPrimSnd O (.nat lim) (.pair ctx (.pair (.nat k) (.nat (sumAt k))))
    set innerSt : LutzVal := .pair ctx (.pair (.nat k) (.nat (sumAt k)))
    have hctx := epPrimFst O ctx (.pair (.nat k) (.nat (sumAt k)))
    have hst := epPrimSnd O ctx (.pair (.nat k) (.nat (sumAt k)))
    have hwe := epFst hctx
    have hmP := epSnd hctx
    have hwP := epFst hwe
    have heP := epSnd hwe
    have haP := epFst hst
    have hsmP := epSnd hst
    have harg := epPair hwP (epPair (epPair heP haP) hmP)
    have hlogk : Nat.log2 k ≤ F + 1 := (log2_le_of_le (Nat.le_of_lt hk)).trans (by rw [Nat.log2_two_pow])
    have hlogk1 : Nat.log2 (k + 1) ≤ F + 1 := (log2_le_of_le hk).trans (by rw [Nat.log2_two_pow])
    have htag : valSize (.pair (.nat e) (.nat k)) ≤ w.length + F + 6 := by simp only [valSize]; omega
    obtain ⟨rfac0, hfac0⟩ := eval_predFacProg (A := emptyOracle) (simProg := simAdvProg)
      (simB := 20 * w.length + 10 * F + 80) (tagB := w.length + F + 6)
      (tag := .pair (.nat e) (.nat k)) (pred := simAdvPred e k)
      w hm htag (fun i hi => eval_simAdvProg w he hm hk hi)
    have hfac' : EP O facB (predFacProg simAdvProg)
        (.pair (.word w) (.pair (.pair (.nat e) (.nat k)) (.nat m)))
        (.nat (blockFac (simAdvPred e k) m w)) :=
      epWk ⟨rfac0, hfac0⟩ (Nat.mul_le_mul_left _ (by omega))
    have hfac := epComp harg hfac'
    have hsum' := epAdd hsmP hfac
    have hk1 := epAdd haP (epConst1 O innerSt)
    have hp2 := epPair hctx (epPair hk1 hsum')
    have hsum_succ : sumAt (k + 1) = sumAt k + blockFac (simAdvPred e k) m w := by
      dsimp only [sumAt]; rw [List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    rw [← hsum_succ] at hp2
    have hlogfac : Nat.log2 (blockFac (simAdvPred e k) m w) ≤ w.length :=
      (log2_le_of_le (blockFac_le_two_pow _ _ _)).trans (by rw [Nat.log2_two_pow])
    have hlogsk : Nat.log2 (sumAt k) ≤ w.length + F + 1 :=
      (log2_le_of_le (hsumAt_le k (by omega))).trans (by rw [Nat.log2_two_pow])
    have hlogsk1 : Nat.log2 (sumAt (k + 1)) ≤ w.length + F + 1 :=
      (log2_le_of_le (hsumAt_le (k + 1) (by omega))).trans (by rw [Nat.log2_two_pow])
    have hval_ctx : valSize ctx ≤ 3 * w.length + 10 := by simp only [ctx, valSize]; omega
    have hval_ist : valSize innerSt ≤ 4 * w.length + 2 * F + 20 := by
      simp only [innerSt, valSize] at hval_ctx ⊢; omega
    exact epWk (by dsimp only [stepW, advInnerStepProg]; exact epPair h1 (epComp h2 hp2))
      (by simp only [valSize, hloglim, log2_one_eq] at hval_ctx hval_ist ⊢; omega)
  have hinit := epPair (epPrimSnd O ctx (.nat lim))
    (epPair (epPrimFst O ctx (.nat lim)) (epPair (epConst0 O v0) (epConst0 O v0)))
  have hloop := epIter stAt (epPrimFst O (.nat lim) _) hstep
  have hs3 := epSnd (epSnd (epSnd (epComp hinit hloop)))
  have hlogsm : Nat.log2 (sumAt lim) ≤ w.length + F + 1 :=
    (log2_le_of_le (hsumAt_le lim le_rfl)).trans (by rw [Nat.log2_two_pow])
  have hval_ctx : valSize ctx ≤ 3 * w.length + 10 := by simp only [ctx, valSize]; omega
  have hval_v0 : valSize v0 ≤ 3 * w.length + F + 15 := by simp only [v0, valSize] at hval_ctx ⊢; omega
  have htot : lim * (facB + 100 * w.length + 60 * F + 380 + 1) + (80 * w.length + 40 * F + 240) ≤
      (lim + 1) * (facB + 120 * w.length + 80 * F + 440) :=
    nat_step_mul_le (by omega) (by omega)
  exact epWk (by dsimp only [advInnerProg]; exact hs3)
    (by simp only [valSize, hloglim, log2_zero_eq] at hval_ctx hval_v0 htot ⊢; omega)

private theorem eval_advBlockNumProg {f : ℕ → ℕ} (w : Word) {m : ℕ}
    (hm : m ≤ Nat.log2 w.length + 1) :
    let F := f m
    let facB := (w.length + 1) * (400 * w.length + 120 * F + 1660)
    let innB := (2 ^ (F + 1) + 1) * (facB + 120 * w.length + 80 * F + 440)
    ∃ r, evalProg (totalOracle emptyOracle)
      ((m + 1) * (innB + 160 * w.length + 100 * F + 540))
      advBlockNumProg (.pair (.pair (.word w) (.nat m)) (.nat (2 ^ (F + 1)))) =
      some (.done (.nat (advBlockNum f m w)), r) := by
  dsimp only
  let O := totalOracle emptyOracle
  set F := f m
  set lim := 2 ^ (F + 1)
  set facB := (w.length + 1) * (400 * w.length + 120 * F + 1660)
  set innB := (lim + 1) * (facB + 120 * w.length + 80 * F + 440)
  set v0 : LutzVal := .pair (.pair (.word w) (.nat m)) (.nat lim)
  have := Nat.log2_le_self w.length
  have := Nat.log2_le_self m
  have hloglim : Nat.log2 lim = F + 1 := Nat.log2_two_pow
  let sumAt : ℕ → ℕ := fun k =>
    ((List.range k).map fun e => advInnerNum f e m w * 2 ^ (m - 1 - e)).sum
  have hsumAt_le : ∀ k ≤ m, sumAt k ≤ 2 ^ (m + w.length + F + 1) := fun k hk => by
    have h1 : sumAt k ≤ advBlockNum f m w := by
      unfold advBlockNum; dsimp only [sumAt]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      exact Nat.le_add_right_of_le (by
        rw [hd, List.range_add, List.map_append, List.sum_append]; exact Nat.le_add_right _ _)
    exact h1.trans (advBlockNum_le f m w)
  let stAt : ℕ → LutzVal := fun k => .pair v0 (.pair (.nat k) (.nat (sumAt k)))
  have hstep : ∀ k < m, EP O (innB + 140 * w.length + 80 * F + 460) advBlockStepProg (stAt k) (stAt (k + 1)) := by
    intro k hk
    have hctx := epPrimFst O v0 (.pair (.nat k) (.nat (sumAt k)))
    have hst := epPrimSnd O v0 (.pair (.nat k) (.nat (sumAt k)))
    have hwm := epFst hctx
    have hlim := epSnd hctx
    have hwP := epFst hwm
    have hmP := epSnd hwm
    have heP := epFst hst
    have hsmP := epSnd hst
    have harg := epPair (epPair (epPair hwP heP) hmP) hlim
    obtain ⟨rinn0, hinn0⟩ := eval_advInnerProg (f := f) w hm hk
    have hinn0' : EP O innB advInnerProg
        (.pair (.pair (.pair (.word w) (.nat k)) (.nat m)) (.nat lim))
        (.nat (advInnerNum f k m w)) := ⟨rinn0, hinn0⟩
    have hinn := epComp harg hinn0'
    have hwt := epPow2 (epSub (epSub hmP (epConst1 O (stAt k))) heP)
    have hsum' := epAdd hsmP (epMul hinn hwt)
    have hk1 := epAdd heP (epConst1 O (stAt k))
    have hp2 := epPair hctx (epPair hk1 hsum')
    have hsum_succ : sumAt (k + 1) = sumAt k + advInnerNum f k m w * 2 ^ (m - 1 - k) := by
      dsimp only [sumAt]; rw [List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    rw [← hsum_succ] at hp2
    have := Nat.log2_le_self k
    have := Nat.log2_le_self (k + 1)
    have := Nat.log2_le_self (m - 1)
    have := Nat.log2_le_self (m - 1 - k)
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
    have hv0 : valSize v0 ≤ 2 * w.length + F + 10 := by simp only [v0, valSize]; omega
    exact epWk (by dsimp only [advBlockStepProg]; exact hp2)
      (by simp only [valSize, hloglim, Nat.log2_two_pow, log2_one_eq] at hv0 ⊢; omega)
  have hinit := epPair (epId O v0) (epPair (epConst0 O v0) (epConst0 O v0))
  have hloop := epIter stAt (epSnd (epFst (epPrimFst O v0 (.pair (.nat 0) (.nat 0))))) hstep
  have hadd := epAdd (epSnd (epSnd (epComp hinit hloop))) (epPrimSnd O (.pair (.word w) (.nat m)) (.nat lim))
  have hlogsm : Nat.log2 (sumAt m) ≤ 2 * w.length + F + 2 :=
    (log2_le_of_le (hsumAt_le m le_rfl)).trans (by rw [Nat.log2_two_pow]; omega)
  have hlogbn : Nat.log2 (sumAt m + lim) ≤ 2 * w.length + F + 2 :=
    (log2_le_of_le (advBlockNum_le f m w)).trans (by rw [Nat.log2_two_pow]; omega)
  have hv0 : valSize v0 ≤ 2 * w.length + F + 10 := by simp only [v0, valSize]; omega
  have htot : m * (innB + 140 * w.length + 80 * F + 460 + 1) + (80 * w.length + 40 * F + 340) ≤
      (m + 1) * (innB + 160 * w.length + 100 * F + 540) :=
    nat_step_mul_le (by omega) (by omega)
  exact epWk (by dsimp only [advBlockNumProg]; exact hadd)
    (by simp only [valSize, hloglim, log2_zero_eq] at hv0 htot ⊢; omega)

private theorem eval_advMixProg {f : ℕ → ℕ} (hf : Monotone f) {fProg : LutzProg} {fB : ℕ}
    (w : Word)
    (hfProg : ∀ m ≤ Nat.log2 w.length + 1, ∃ r,
      evalProg (totalOracle emptyOracle) fB fProg (.nat m) = some (.done (.nat (f m)), r)) :
    let K := Nat.log2 w.length + 1
    let FK := f K
    let facB := (w.length + 1) * (400 * w.length + 120 * FK + 1660)
    let innB := (2 ^ (FK + 1) + 1) * (facB + 120 * w.length + 80 * FK + 440)
    let bnB := (K + 1) * (innB + 160 * w.length + 100 * FK + 540)
    runRat emptyOracle ((K + 1) * (bnB + 3 * fB + 500 * w.length + 300 * FK + 1600))
      (advMixProg fProg) w = some ((advMixMart f).val w) := by
  dsimp only
  let O := totalOracle emptyOracle
  set K := Nat.log2 w.length + 1
  set FK := f K
  set facB := (w.length + 1) * (400 * w.length + 120 * FK + 1660)
  set innB := (2 ^ (FK + 1) + 1) * (facB + 120 * w.length + 80 * FK + 440)
  set bnB := (K + 1) * (innB + 160 * w.length + 100 * FK + 540)
  set D := 2 * K + FK + 1
  have hlogw : Nat.log2 w.length ≤ w.length := Nat.log2_le_self _
  have hK_le : K ≤ w.length + 1 := by omega
  have hlogK : Nat.log2 K ≤ w.length + 1 := (Nat.log2_le_self _).trans hK_le
  have hlog2K : Nat.log2 (2 * K) ≤ 2 * w.length + 2 := (Nat.log2_le_self _).trans (by omega)
  have hlogFK : Nat.log2 FK ≤ FK := Nat.log2_le_self _
  have hlogD : Nat.log2 D ≤ 2 * w.length + FK + 3 := (Nat.log2_le_self _).trans (by omega)
  let sumAt : ℕ → ℕ := fun k =>
    ((List.range k).map fun m => advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2))).sum
  have hsumAt_le : ∀ k ≤ K, sumAt k ≤ 2 ^ (w.length + 3 * K + FK + 3) := fun k hk => by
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
  have hstep : ∀ m < K, EP O (bnB + 2 * fB + 400 * w.length + 240 * FK + 1400)
      (advMixStepProg fProg) (stAt m) (stAt (m + 1)) := by
    intro m hm
    have hfm_le : f m ≤ FK := hf (by omega)
    have hctx := epPrimFst O (.pair (.pair (.word w) (.nat K)) (.nat FK)) (.pair (.nat m) (.nat (sumAt m)))
    have hst := epPrimSnd O (.pair (.pair (.word w) (.nat K)) (.nat FK)) (.pair (.nat m) (.nat (sumAt m)))
    have hwK := epFst hctx
    have hfKP := epSnd hctx
    have hwP := epFst hwK
    have hkP := epSnd hwK
    have hmP := epFst hst
    have hsmP := epSnd hst
    obtain ⟨rfm0, hfm0⟩ := hfProg m (by omega)
    have hfm := epComp hmP ⟨rfm0, hfm0⟩
    have hlim := epPow2 (epAdd hfm (epConst1 O (stAt m)))
    have harg := epPair (epPair hwP hmP) hlim
    obtain ⟨rbn0, hbn0⟩ := eval_advBlockNumProg (f := f) w (m := m) (by omega)
    have hbn0_le : (m + 1) *
        ((2 ^ (f m + 1) + 1) *
          ((w.length + 1) * (400 * w.length + 120 * f m + 1660) + 120 * w.length + 80 * f m + 440) +
          160 * w.length + 100 * f m + 540) ≤ bnB := by
      dsimp only [bnB, innB, facB]
      apply Nat.mul_le_mul (by omega)
      have hfac_m := Nat.mul_le_mul_left (w.length + 1) (show 400 * w.length + 120 * f m + 1660 ≤
        400 * w.length + 120 * FK + 1660 by omega)
      have hpow_m : 2 ^ (f m + 1) + 1 ≤ 2 ^ (FK + 1) + 1 :=
        Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) 1
      have hinn_m := Nat.mul_le_mul hpow_m (by omega :
        (w.length + 1) * (400 * w.length + 120 * f m + 1660) + 120 * w.length + 80 * f m + 440 ≤
        (w.length + 1) * (400 * w.length + 120 * FK + 1660) + 120 * w.length + 80 * FK + 440)
      omega
    have hbn := epComp harg (epWk ⟨rbn0, hbn0⟩ hbn0_le)
    have hlhs := epAdd (epAdd (epMul (epConst2 O (stAt m)) hkP) hfKP) (epConst1 O (stAt m))
    have hrhs := epAdd (epAdd (epMul (epConst2 O (stAt m)) hmP) hfm) (epConst2 O (stAt m))
    have hsh := epPow2 (epSub hlhs hrhs)
    have hsum' := epAdd hsmP (epMul hbn hsh)
    have hm1 := epAdd hmP (epConst1 O (stAt m))
    have hp2 := epPair hctx (epPair hm1 hsum')
    have hsum_succ : sumAt (m + 1) = sumAt m + advBlockNum f m w * 2 ^ (D - (2 * m + f m + 2)) := by
      dsimp only [sumAt]; rw [List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    rw [← hsum_succ] at hp2
    have := Nat.log2_le_self m
    have := Nat.log2_le_self (m + 1)
    have := Nat.log2_le_self (f m)
    have := Nat.log2_le_self (f m + 1)
    have := Nat.log2_le_self (2 * m)
    have := Nat.log2_le_self (2 * m + f m)
    have := Nat.log2_le_self (2 * m + f m + 2)
    have := Nat.log2_le_self (2 * K + FK)
    have := Nat.log2_le_self (D - (2 * m + f m + 2))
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
    exact epWk (by dsimp only [advMixStepProg]; exact hp2)
      (by simp only [hD_eq, valSize, Nat.log2_two_pow, log2_one_eq, log2_two_eq]; omega)
  have hkP := epAdd (epLog2 (epPrimWordLen O w)) (epConst1 O (.word w))
  obtain ⟨rfK0, hfK0⟩ := hfProg K le_rfl
  have hfKP := epComp hkP ⟨rfK0, hfK0⟩
  have hinit := epPair (epPair (epPair (epId O (.word w)) hkP) hfKP)
    (epPair (epConst0 O (.word w)) (epConst0 O (.word w)))
  have hloop := epIter stAt (epSnd (epFst (epPrimFst O (.pair (.pair (.word w) (.nat K)) (.nat FK))
    (.pair (.nat 0) (.nat 0))))) hstep
  have hs2 := epSnd (epSnd (epComp hinit hloop))
  have htail := epPow2 (epAdd (epAdd hkP hfKP) (epConst1 O (.word w)))
  have hden := epPow2 (epAdd (epAdd (epMul (epConst2 O (.word w)) hkP) hfKP) (epConst1 O (.word w)))
  have hrat := epRatMk (epAdd hs2 htail) hden
  have := Nat.log2_le_self (Nat.log2 w.length)
  have := Nat.log2_le_self (K + FK)
  have := Nat.log2_le_self (K + FK + 1)
  have := Nat.log2_le_self (2 * K + FK)
  have hlogsmK : Nat.log2 (sumAt K) ≤ 4 * w.length + FK + 6 :=
    (log2_le_of_le (hsumAt_le K le_rfl)).trans (by rw [Nat.log2_two_pow]; omega)
  have hlognum : Nat.log2 (sumAt K + 2 ^ (K + FK + 1)) ≤ 4 * w.length + FK + 6 := by
    have h1 : sumAt K + 2 ^ (K + FK + 1) ≤ 2 ^ (w.length + 3 * K + FK + 3) := advMixNum_le hf w
    exact (log2_le_of_le h1).trans (by rw [Nat.log2_two_pow]; omega)
  have hval_rat : valSize (.rat (((sumAt K + 2 ^ (K + FK + 1) : ℕ) : ℚ) /
      ((2 ^ D : ℕ) : ℚ))) ≤ 7 * w.length + 2 * FK + 18 := by
    have h1 := valSize_rat_div (sumAt K + 2 ^ (K + FK + 1)) (2 ^ D)
    rw [Nat.log2_two_pow] at h1; omega
  have htot : K * (bnB + 2 * fB + 400 * w.length + 240 * FK + 1400 + 1) +
      (3 * fB + 260 * w.length + 160 * FK + 600) ≤
      (K + 1) * (bnB + 3 * fB + 500 * w.length + 300 * FK + 1600) :=
    nat_step_mul_le (by omega) (by omega)
  have hK_eq : Nat.log2 w.length + 1 = K := rfl
  have hFK_eq : f K = FK := rfl
  have hD_eq : 2 * K + FK + 1 = D := rfl
  have hfinal' : EP O ((K + 1) * (bnB + 3 * fB + 500 * w.length + 300 * FK + 1600))
      (advMixProg fProg) (.word w)
      (.rat (((sumAt K + 2 ^ (K + FK + 1) : ℕ) : ℚ) / ((2 ^ D : ℕ) : ℚ))) :=
    epWk (by dsimp only [advMixProg]; exact hrat)
      (by simp only [hK_eq, hFK_eq, hD_eq, valSize, Nat.log2_two_pow, log2_zero_eq, log2_one_eq,
          log2_two_eq] at hval_rat htot ⊢; omega)
  rw [← hK_eq, ← hFK_eq, ← hD_eq] at hfinal'
  obtain ⟨rf, hfinal⟩ := hfinal'
  unfold runRat runVal
  rw [advMixMart_val_eq_div hf]
  change (match match evalProg O _ _ (.word w) with
    | some (.done out, _) => some out | _ => none with
    | some (.rat q) => some q | _ => none) =
    some ((advMixNum f w : ℚ) / ((2 ^ D : ℕ) : ℚ))
  rw [hfinal]; rfl

private lemma two_pow_succ_eq {a b : ℕ} (h : a = b + 1) : 2 ^ a = 2 * 2 ^ b := by
  rw [h, Nat.pow_succ, Nat.mul_comm]

private lemma add_le_two_pow_of {a b A B E : ℕ} (hA : A + 1 ≤ E) (hB : B + 1 ≤ E)
    (ha : a ≤ 2 ^ A) (hb : b ≤ 2 ^ B) : a + b ≤ 2 ^ E := by
  rw [two_pow_succ_eq (show E = (E - 1) + 1 by omega), Nat.two_mul]
  exact Nat.add_le_add
    (ha.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (hb.trans (Nat.pow_le_pow_right (by decide) (by omega)))

private lemma mul_self_le_two_pow {c x k E : ℕ} (hc : c ≤ 2 ^ k) (hE : x + k ≤ E) :
    c * x ≤ 2 ^ E :=
  ((Nat.mul_le_mul hc (Nat.le_of_lt Nat.lt_two_pow_self)).trans
    (by rw [← Nat.pow_add, Nat.add_comm k x])).trans (Nat.pow_le_pow_right (by decide) hE)

private lemma two_pow_log2_le_succ (n : ℕ) : 2 ^ Nat.log2 n ≤ n + 1 := by
  cases n with
  | zero => decide
  | succ k => exact (Nat.log2_self_le (Nat.succ_ne_zero k)).trans (Nat.le_succ _)

private lemma add_two_sq_le (n : ℕ) : (n + 2) ^ 2 ≤ 4 * (n + 1) ^ 2 :=
  (Nat.pow_le_pow_left (by omega : n + 2 ≤ 2 * (n + 1)) 2).trans_eq (Nat.mul_pow 2 (n + 1) 2)

private lemma mul_add_le_mul {a b c : ℕ} (ha : 1 ≤ a) : a * b + c ≤ a * (b + c) := by
  rw [Nat.mul_add]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left c ha) (a * b)

private lemma advMixBud_core {n fK fB K facB innB bnB : ℕ}
    (hK : K + 1 ≤ n + 2)
    (hfac : facB = (n + 1) * (400 * n + 120 * fK + 1660))
    (hinn : innB = (2 ^ (fK + 1) + 1) * (facB + 120 * n + 80 * fK + 440))
    (hbn : bnB = (K + 1) * (innB + 160 * n + 100 * fK + 540)) :
    (K + 1) * (bnB + 3 * fB + 500 * n + 300 * fK + 1600) ≤
    (n + 2) ^ 2 * (2 ^ (fK + 1) + 1) * (3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1600) := by
  have hKpos : 1 ≤ K + 1 := Nat.succ_pos K
  have hpow : 1 ≤ 2 ^ (fK + 1) + 1 := Nat.succ_pos _
  have hA : facB + 120 * n + 80 * fK + 440 + (160 * n + 100 * fK + 540) +
      (500 * n + 300 * fK) ≤ (n + 1) * (1200 * n + 600 * fK + 4000) := by
    have hre : facB + 120 * n + 80 * fK + 440 + (160 * n + 100 * fK + 540) + (500 * n + 300 * fK) =
        facB + (780 * n + 480 * fK + 980) := by
      clear hK hfac hinn hbn hKpos hpow; omega
    rw [hre, hfac]
    exact (mul_add_le_mul (Nat.succ_pos n)).trans
      (Nat.mul_le_mul_left _ (by clear hK hfac hinn hbn hKpos hpow hre; omega))
  have hB : innB + (160 * n + 100 * fK + 540) + (500 * n + 300 * fK) ≤
      (2 ^ (fK + 1) + 1) * ((n + 1) * (1200 * n + 600 * fK + 4000)) := by
    rw [Nat.add_assoc innB, hinn]
    have hA' : facB + 120 * n + 80 * fK + 440 + (160 * n + 100 * fK + 540 + (500 * n + 300 * fK)) ≤
        (n + 1) * (1200 * n + 600 * fK + 4000) := by
      rw [← Nat.add_assoc (facB + 120 * n + 80 * fK + 440)]; exact hA
    exact (mul_add_le_mul hpow).trans (Nat.mul_le_mul_left _ hA')
  have hC : 3 * fB + 1600 ≤ (K + 1) * ((2 ^ (fK + 1) + 1) * (3 * fB + 1600)) :=
    (Nat.le_mul_of_pos_left _ hpow).trans (Nat.le_mul_of_pos_left _ hKpos)
  have h3 : bnB + 3 * fB + 500 * n + 300 * fK + 1600 ≤
      (K + 1) * ((2 ^ (fK + 1) + 1) * (3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1600)) := by
    have hbn2 : bnB + (500 * n + 300 * fK) ≤
        (K + 1) * ((2 ^ (fK + 1) + 1) * ((n + 1) * (1200 * n + 600 * fK + 4000))) := by
      have hB' : innB + (160 * n + 100 * fK + 540) + (500 * n + 300 * fK) =
          innB + 160 * n + 100 * fK + 540 + (500 * n + 300 * fK) := by
        clear hK hfac hinn hbn hKpos hpow hA hB hC; omega
      rw [hbn]
      exact (mul_add_le_mul hKpos).trans
        (Nat.mul_le_mul_left (K + 1) (by rw [← hB']; exact hB))
    have h_in : 3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1600 =
        (n + 1) * (1200 * n + 600 * fK + 4000) + (3 * fB + 1600) := by ac_rfl
    rw [h_in, Nat.mul_add (2 ^ (fK + 1) + 1), Nat.mul_add (K + 1)]
    have hsum := Nat.add_le_add hbn2 hC
    have hre : bnB + 3 * fB + 500 * n + 300 * fK + 1600 =
        bnB + (500 * n + 300 * fK) + (3 * fB + 1600) := by ac_rfl
    rwa [← hre] at hsum
  have h4 := (Nat.mul_le_mul_left (K + 1) h3).trans_eq
    (by rw [← Nat.mul_assoc, ← Nat.pow_two, ← Nat.mul_assoc])
  exact h4.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK 2)))

private lemma advMixBud_le_simple (n fK fB : ℕ) :
    let K := Nat.log2 n + 1
    let facB := (n + 1) * (400 * n + 120 * fK + 1660)
    let innB := (2 ^ (fK + 1) + 1) * (facB + 120 * n + 80 * fK + 440)
    let bnB := (K + 1) * (innB + 160 * n + 100 * fK + 540)
    (K + 1) * (bnB + 3 * fB + 500 * n + 300 * fK + 1600) ≤
    (n + 2) ^ 2 * (2 ^ (fK + 1) + 1) * (3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1600) := by
  have hlog : Nat.log2 n ≤ n := Nat.log2_le_self _
  exact advMixBud_core (by omega) rfl rfl rfl

private def mulConstProg (c : ℕ) : LutzProg :=
  .comp (.mkPair (.constVal (.nat c)) .id) (.prim .natMul)

private theorem isOracleFree_mulConstProg (c : ℕ) : isOracleFree (mulConstProg c) = true := by
  simp only [mulConstProg, isOracleFree, Bool.and_self]

private theorem eval_mulConstProg (c n : ℕ) :
    ∃ r, evalProg (totalOracle emptyOracle) (4 * Nat.log2 c + 4 * Nat.log2 n + 20)
      (mulConstProg c) (.nat n) = some (.done (.nat (c * n)), r) := by
  let O := totalOracle emptyOracle
  have hlog := log2_mul_le_sum c n
  exact epWk (by dsimp only [mulConstProg]; exact epMul (epConst O (.nat c) (.nat n)) (epId O (.nat n)))
    (by simp only [valSize]; omega)

private lemma plinear_arith_h1 {n c K N : ℕ} (hN : N = n + 1) (hK : K ≤ N) :
    1200 * n + 600 * (c * K) + 4000 ≤ (600 * c + 5200) * N := by
  have h600 : 600 * (c * K) ≤ (600 * c) * N := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.mul_le_mul_left c hK)
  have h5200 : 1200 * n + 4000 ≤ 5200 * N := by omega
  rw [Nat.add_mul]
  calc 1200 * n + 600 * (c * K) + 4000
      = 600 * (c * K) + (1200 * n + 4000) := by ac_rfl
    _ ≤ 600 * c * N + 5200 * N := Nat.add_le_add h600 h5200

private lemma plinear_arith_h3 {n c cL N : ℕ} (hc : cL ≤ c) (hN : N = n + 1) :
    3 * (4 * cL + 4 * (n + 1) + 20) + 1600 ≤ 100 * c + 2000 * N := by
  omega

private lemma plinear_grow_lin (c B m : ℕ) :
    2 * m + c * m + B + 3 + 1 ≤ (c + B + 6) * (m + 1) := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have hcm : c * m ≤ c * m + c := Nat.le_add_right _ _
  have hBm : B ≤ B * m + B := Nat.le_add_left _ _
  omega

private lemma plinear_sum_coeff (c : ℕ) : (100 * c + 2000) + (600 * c + 5200) ≤ 700 * c + 10000 := by
  omega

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
        have hN1 : 1 ≤ N := Nat.succ_pos n
        have hlogw : Nat.log2 n ≤ n := Nat.log2_le_self _
        have hlogc : Nat.log2 c ≤ c := Nat.log2_le_self _
        have hK_le : K ≤ N := by omega
        have h2logn : 2 ^ Nat.log2 n ≤ N := two_pow_log2_le_succ n
        have hpow_le : 2 ^ (c * K + 1) + 1 ≤ 2 ^ (c + 2) * N ^ c := by
          have heq : c * K + 1 = (c + 1) + Nat.log2 n * c := by
            dsimp only [K]; rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm c]; omega
          rw [heq, Nat.pow_add, Nat.pow_mul]
          have h2 : 2 ^ (c + 1) * (2 ^ Nat.log2 n) ^ c ≤ 2 ^ (c + 1) * N ^ c :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2logn c)
          have h3 : 1 ≤ 2 ^ (c + 1) * N ^ c :=
            Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow c N hN1)
          have h4 : 2 ^ (c + 2) * N ^ c = 2 * (2 ^ (c + 1) * N ^ c) := by
            rw [two_pow_succ_eq rfl, Nat.mul_assoc]
          rw [h4, Nat.two_mul]
          exact Nat.add_le_add h2 h3
        have hN2_le : (n + 2) ^ 2 ≤ 4 * N ^ 2 := add_two_sq_le n
        have hN1_pow2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
        have hN1_pow3 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by decide)
        have hN3_1 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN1
        have hmid : 3 * fB + N * (1200 * n + 600 * (c * K) + 4000) + 1600 ≤
            (700 * c + 10000) * N ^ 3 := by
          have h1 := plinear_arith_h1 (n := n) (c := c) (K := K) (N := N) rfl hK_le
          have h2 : N * (1200 * n + 600 * (c * K) + 4000) ≤ (600 * c + 5200) * N ^ 2 := by
            have hm := Nat.mul_le_mul_left N h1
            rwa [Nat.mul_left_comm N _ N, ← Nat.pow_two] at hm
          have h2' : N * (1200 * n + 600 * (c * K) + 4000) ≤ (600 * c + 5200) * N ^ 3 :=
            h2.trans (Nat.mul_le_mul_left _ hN1_pow3)
          have h3 : 3 * fB + 1600 ≤ (100 * c + 2000) * N ^ 3 := by
            have hlin := plinear_arith_h3 (n := n) (c := c) (cL := Nat.log2 c) (N := N) hlogc rfl
            have hc1 : 100 * c ≤ 100 * c * N ^ 3 := Nat.le_mul_of_pos_right _ hN3_1
            have hn3 : 2000 * N ≤ 2000 * N ^ 3 := Nat.mul_le_mul_left _ (hN1_pow2.trans hN1_pow3)
            rw [Nat.add_mul]
            exact hlin.trans (Nat.add_le_add hc1 hn3)
          calc 3 * fB + N * (1200 * n + 600 * (c * K) + 4000) + 1600
              = (3 * fB + 1600) + N * (1200 * n + 600 * (c * K) + 4000) := by ac_rfl
            _ ≤ (100 * c + 2000) * N ^ 3 + (600 * c + 5200) * N ^ 3 := Nat.add_le_add h3 h2'
            _ ≤ (700 * c + 10000) * N ^ 3 := by
                rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (plinear_sum_coeff c)
        have hprod2 := Nat.mul_le_mul (Nat.mul_le_mul hN2_le hpow_le) hmid
        have hfinal_le : (n + 2) ^ 2 * (2 ^ (c * K + 1) + 1) *
            (3 * fB + N * (1200 * n + 600 * (c * K) + 4000) + 1600) ≤
            (⟨Cbud, c + 5⟩ : PolyBound).eval n := by
          have h4eq : 4 * N ^ 2 * (2 ^ (c + 2) * N ^ c) * ((700 * c + 10000) * N ^ 3) =
              2 ^ (c + 1) * (5600 * c + 80000) * N ^ (c + 5) := by
            have hc2 : 2 ^ (c + 2) = 2 * 2 ^ (c + 1) := two_pow_succ_eq rfl
            have hpow5 : N ^ (c + 5) = N ^ 2 * N ^ c * N ^ 3 := by
              rw [← Nat.pow_add, ← Nat.pow_add]; apply congr_arg (N ^ ·); omega
            rw [hc2, hpow5]
            calc 4 * N ^ 2 * (2 * 2 ^ (c + 1) * N ^ c) * ((700 * c + 10000) * N ^ 3)
                = (4 * 2 * (700 * c + 10000)) * 2 ^ (c + 1) * (N ^ 2 * N ^ c * N ^ 3) := by ac_rfl
              _ = 2 ^ (c + 1) * (5600 * c + 80000) * (N ^ 2 * N ^ c * N ^ 3) := by
                  have h8 : 4 * 2 * (700 * c + 10000) = 5600 * c + 80000 := by
                    clear hrun hsimp hpow_le hN2_le hN1_pow2 hN1_pow3 hN3_1 hmid hprod2 hc2 hpow5
                    omega
                  rw [h8, Nat.mul_comm (5600 * c + 80000)]
          rw [h4eq] at hprod2
          have hC1 : 5600 * c + 80000 ≤ 10000 * c + 200000 :=
            Nat.add_le_add (Nat.mul_le_mul_right c (by decide)) (by decide)
          have hC : 2 ^ (c + 1) * (5600 * c + 80000) ≤ Cbud :=
            Nat.mul_le_mul_left _ hC1
          exact hprod2.trans (Nat.mul_le_mul_right _ hC)
        exact runRat_mono (hsimp.trans hfinal_le) hrun }
  refine ⟨d, fun L ⟨V, tB, hfree, hadv⟩ =>
    advMixMart_succeeds_of_adv (tB := tB) ?_ hfree ⟨0, fun m _ => hadv m⟩⟩
  intro B M₀
  obtain ⟨m₁, hm₁⟩ := exists_poly_le_two_pow ⟨c + B + 6, 1⟩
  refine ⟨max M₀ (max m₁ 2), le_max_left _ _, ?_⟩
  set m := max M₀ (max m₁ 2)
  have h1 := hm₁ m (le_trans (le_max_left _ _) (le_max_right _ _))
  simp only [PolyBound.eval, pow_one] at h1
  exact Nat.le_sub_of_add_le ((plinear_grow_lin c B m).trans h1)

private lemma nat_sq_le_two_pow : ∀ l ≥ 4, l ^ 2 ≤ 2 ^ l := by
  intro l hl
  induction l with
  | zero => omega
  | succ r ih =>
    by_cases hr : r < 4
    · have : r = 3 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := two_pow_succ_eq rfl
      have hsq : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have hr4 : 4 ≤ r := by omega
        have h2r : 2 * r + 1 ≤ r * r := by
          calc 2 * r + 1 ≤ 3 * r := by omega
            _ ≤ r * r := Nat.mul_le_mul_right r (by omega)
        rw [Nat.two_mul]
        calc r * r + r + (r + 1) = r * r + (2 * r + 1) := by omega
          _ ≤ r * r + r * r := Nat.add_le_add_left h2r _
      exact hsq.trans (by rw [hpow]; exact Nat.mul_le_mul_left 2 hih)

private lemma plog_arith_h1 {n K N : ℕ} (hN : N = n + 1) (hK : K ≤ N) :
    1200 * n + 600 * (1 * K) + 4000 ≤ 5800 * N := by
  omega

private lemma plog_arith_h3 {n N : ℕ} (hN : N = n + 1) :
    3 * (4 * 0 + 4 * (n + 1) + 20) + 1600 ≤ 2100 * N := by
  omega

private lemma plog_grow_lin (B m : ℕ) :
    2 * m + 1 * m + B + 3 + 1 ≤ (B + 8) * (m + 1) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  have hBm : B ≤ B * m + B := Nat.le_add_left _ _
  omega

private lemma plog_adv_exp {c l : ℕ} (hl : 1 ≤ l) :
    c * (l + 1) + 4 ≤ (2 * c + 4) * l := by
  rw [Nat.mul_add c l 1, Nat.mul_one, Nat.add_mul (2 * c) 4 l, Nat.two_mul c, Nat.add_mul c c l]
  have hc : c ≤ c * l := Nat.le_mul_of_pos_right c hl
  have h4 : 4 ≤ 4 * l := Nat.mul_le_mul_left 4 hl
  omega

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
        have hN1 : 1 ≤ N := Nat.succ_pos n
        have hlogw : Nat.log2 n ≤ n := Nat.log2_le_self _
        have hl1 : Nat.log2 1 = 0 := by decide
        have hK_le : K ≤ N := by omega
        have h2logn : 2 ^ Nat.log2 n ≤ N := two_pow_log2_le_succ n
        have hpow_le : 2 ^ (1 * K + 1) + 1 ≤ 8 * N := by
          have heq : 1 * K + 1 = 2 + Nat.log2 n := by dsimp only [K]; omega
          rw [heq, Nat.pow_add]
          have h4n : 2 ^ 2 * 2 ^ Nat.log2 n ≤ 4 * N := Nat.mul_le_mul_left 4 h2logn
          have h1n : 1 ≤ 4 * N := Nat.mul_pos (by decide) hN1
          calc 2 ^ 2 * 2 ^ Nat.log2 n + 1 ≤ 4 * N + 4 * N := Nat.add_le_add h4n h1n
            _ = 8 * N := by rw [← Nat.add_mul]
        have hN2_le : (n + 2) ^ 2 ≤ 4 * N ^ 2 := add_two_sq_le n
        have hN1_pow2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
        have hN1_pow3 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by decide)
        have hmid : 3 * fB + N * (1200 * n + 600 * (1 * K) + 4000) + 1600 ≤ 12000 * N ^ 3 := by
          have h1 := plog_arith_h1 (n := n) (K := K) (N := N) rfl hK_le
          have h2 : N * (1200 * n + 600 * (1 * K) + 4000) ≤ 5800 * N ^ 2 := by
            have hm := Nat.mul_le_mul_left N h1
            rwa [Nat.mul_left_comm N 5800 N, ← Nat.pow_two] at hm
          have h2' : N * (1200 * n + 600 * (1 * K) + 4000) ≤ 5800 * N ^ 3 :=
            h2.trans (Nat.mul_le_mul_left _ hN1_pow3)
          have h3 : 3 * fB + 1600 ≤ 2100 * N ^ 3 := by
            have hlin : 3 * fB + 1600 ≤ 2100 * N := by
              dsimp only [fB]; rw [hl1]; exact plog_arith_h3 rfl
            exact hlin.trans (Nat.mul_le_mul_left _ (hN1_pow2.trans hN1_pow3))
          calc 3 * fB + N * (1200 * n + 600 * (1 * K) + 4000) + 1600
              = (3 * fB + 1600) + N * (1200 * n + 600 * (1 * K) + 4000) := by ac_rfl
            _ ≤ 2100 * N ^ 3 + 5800 * N ^ 3 := Nat.add_le_add h3 h2'
            _ ≤ 12000 * N ^ 3 := by
              rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
        have hprod2 := Nat.mul_le_mul (Nat.mul_le_mul hN2_le hpow_le) hmid
        have h4eq : 4 * N ^ 2 * (8 * N) * (12000 * N ^ 3) = 384000 * N ^ 6 := by
          have hN6 : N ^ 2 * N * N ^ 3 = N ^ 6 := by
            rw [← Nat.pow_succ, ← Nat.pow_add]
          calc 4 * N ^ 2 * (8 * N) * (12000 * N ^ 3)
              = (4 * 8 * 12000) * (N ^ 2 * N * N ^ 3) := by ac_rfl
            _ = 384000 * N ^ 6 := by rw [hN6]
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
    set m := max M₀ (max m₁ 2)
    have h1 := hm₁ m (le_trans (le_max_left _ _) (le_max_right _ _))
    simp only [PolyBound.eval, pow_one] at h1
    exact Nat.le_sub_of_add_le ((plog_grow_lin B m).trans h1)
  · refine ⟨2 ^ (2 * c + 4), fun m hm => ?_⟩
    obtain ⟨α, hα_len, hα_ok⟩ := hadv m
    refine ⟨α, hα_len.trans ?_, hα_ok⟩
    have hl_ge : 2 * c + 4 ≤ Nat.log2 m := by
      have := log2_le_of_le hm; rwa [Nat.log2_two_pow] at this
    have hsq := nat_sq_le_two_pow (Nat.log2 m) (by omega)
    have hm_ge : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le (by
      have : 1 ≤ 2 ^ (2 * c + 4) := Nat.one_le_two_pow; omega)
    have hc_le : (2 * c + 4) * (Nat.log2 m) ≤ (Nat.log2 m) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hl_ge
    calc c * (Nat.log2 m + 1) ≤ c * (Nat.log2 m + 1) + 4 := Nat.le_add_right _ 4
      _ ≤ (2 * c + 4) * Nat.log2 m := plog_adv_exp (by omega : 1 ≤ Nat.log2 m)
      _ ≤ (Nat.log2 m) ^ 2 := hc_le
      _ ≤ 2 ^ Nat.log2 m := hsq
      _ ≤ m := hm_ge
      _ = 1 * m := (Nat.one_mul m).symm

private lemma p2_bud_arith {n L K fK fB c k : ℕ}
    (hN_le : n + 1 ≤ 2 ^ (L + 1)) (hK_le : K ≤ L + 1)
    (hfK : fK ≤ c * 2 ^ k * (L + 1) ^ max k 1)
    (hfB : fB = (k + 2) ^ 2 * (Nat.log2 (K + 1) + 10) + 4 * (Nat.log2 c + 4)) :
    (n + 2) ^ 2 * (2 ^ (fK + 1) + 1) *
      (3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1600) ≤
    2 ^ ((2 * (c * 2 ^ k) + 2 * (k + 2) ^ 2 + Nat.log2 c + 60) * (L + 1) ^ max k 1) := by
  have hL1_pos : 1 ≤ L + 1 := Nat.succ_pos L
  have hL1_le_k : L + 1 ≤ (L + 1) ^ max k 1 := Nat.le_self_pow (by omega) _
  have h1_le_k : 1 ≤ (L + 1) ^ max k 1 := Nat.one_le_pow (max k 1) (L + 1) hL1_pos
  have hF1 : (n + 2) ^ 2 ≤ 2 ^ (2 * L + 4) := by
    have h12 : n + 2 ≤ 2 ^ (L + 2) := by
      change (n + 1) + 1 ≤ 2 ^ (L + 2)
      exact add_le_two_pow_of (A := L + 1) (B := 0) le_rfl (by omega) hN_le (by decide : 1 ≤ 2 ^ 0)
    exact (Nat.pow_le_pow_left h12 2).trans_eq (by rw [← Nat.pow_mul]; apply congr_arg (2 ^ ·); omega)
  have hF2 : 2 ^ (fK + 1) + 1 ≤ 2 ^ (fK + 2) :=
    add_le_two_pow_of (A := fK + 1) (B := 0) le_rfl (by omega) le_rfl (by decide : 1 ≤ 2 ^ 0)
  set E := 14 * (L + 1) + fK + 2 * (k + 2) ^ 2 + Nat.log2 c + 30
  have hF3 : 3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1600 ≤ 2 ^ E := by
    have h3fB : 3 * fB ≤ 2 ^ (E - 2) := by
      have hlg : Nat.log2 (K + 1) ≤ L + 2 := (Nat.log2_le_self _).trans (by omega)
      have hmul := Nat.mul_le_mul_left ((k + 2) ^ 2) (show Nat.log2 (K + 1) + 10 ≤ 12 * (L + 1) by omega)
      rw [Nat.mul_left_comm, ← Nat.mul_assoc] at hmul
      have h36 : 3 * ((k + 2) ^ 2 * (Nat.log2 (K + 1) + 10)) ≤ 36 * (k + 2) ^ 2 * (L + 1) :=
        (Nat.mul_le_mul_left 3 hmul).trans_eq (by rw [← Nat.mul_assoc, ← Nat.mul_assoc])
      have h1 : 3 * fB ≤ 36 * (k + 2) ^ 2 * (L + 1) + (12 * Nat.log2 c + 48) := by
        rw [hfB, Nat.mul_add 3]
        exact Nat.add_le_add h36 (by clear hN_le hK_le hfK hfB hlg hmul h36; omega)
      have h4 : 36 * (k + 2) ^ 2 * (L + 1) ≤ 2 ^ (2 * (k + 2) ^ 2 + 6 + (L + 1)) :=
        mul_self_le_two_pow
          (mul_self_le_two_pow (by decide : 36 ≤ 2 ^ 6) (by omega)) (Nat.add_comm _ _).le
      have h5 : 12 * Nat.log2 c + 48 ≤ 2 ^ (Nat.log2 c + 7) :=
        add_le_two_pow_of (A := Nat.log2 c + 4) (B := 6) (by omega) (by omega)
          (mul_self_le_two_pow (by decide : 12 ≤ 2 ^ 4) le_rfl) (by decide : 48 ≤ 2 ^ 6)
      exact h1.trans (add_le_two_pow_of (by dsimp only [E]; omega) (by dsimp only [E]; omega) h4 h5)
    have hNterm : (n + 1) * (1200 * n + 600 * fK + 4000) + 1600 ≤ 2 ^ (E - 1) := by
      have hA : 1200 * n + 4000 ≤ 2 ^ (L + 13) :=
        (by omega : 1200 * n + 4000 ≤ 2 ^ 12 * (n + 1)).trans
          ((Nat.mul_le_mul_left (2 ^ 12) hN_le).trans_eq
            (by rw [← Nat.pow_add]; apply congr_arg (2 ^ ·); omega))
      have hB : 600 * fK ≤ 2 ^ (fK + 10) :=
        mul_self_le_two_pow (by decide : 600 ≤ 2 ^ 10) le_rfl
      have h1 : 1200 * n + 600 * fK + 4000 ≤ 2 ^ (L + 14 + fK) := by
        rw [Nat.add_right_comm]
        exact add_le_two_pow_of (by omega) (by omega) hA hB
      have h2 : (n + 1) * (1200 * n + 600 * fK + 4000) ≤ 2 ^ (L + 1 + (L + 14 + fK)) :=
        (Nat.mul_le_mul hN_le h1).trans_eq (Nat.pow_add 2 _ _).symm
      exact add_le_two_pow_of (by dsimp only [E]; omega) (by dsimp only [E]; omega) h2 (by decide : 1600 ≤ 2 ^ 11)
    rw [Nat.add_assoc (3 * fB)]
    exact add_le_two_pow_of (by omega) le_rfl h3fB hNterm
  have hprod := (Nat.mul_le_mul (Nat.mul_le_mul hF1 hF2) hF3).trans_eq
    (by rw [← Nat.pow_add, ← Nat.pow_add])
  refine hprod.trans (Nat.pow_le_pow_right (by decide) ?_)
  dsimp only [E]
  have hA : 2 * fK ≤ 2 * (c * 2 ^ k) * (L + 1) ^ max k 1 := by
    rw [Nat.mul_assoc 2]; exact Nat.mul_le_mul_left 2 hfK
  have hB : 2 * L + 14 * (L + 1) + 36 ≤ 60 * (L + 1) ^ max k 1 := by
    have := Nat.mul_le_mul_left 16 hL1_le_k
    have := Nat.mul_le_mul_left 44 h1_le_k
    clear hN_le hK_le hfK hfB hF1 hF2 hF3 hprod hA hL1_le_k h1_le_k hL1_pos
    omega
  have hC : 2 * (k + 2) ^ 2 ≤ 2 * (k + 2) ^ 2 * (L + 1) ^ max k 1 := Nat.le_mul_of_pos_right _ h1_le_k
  have hD : Nat.log2 c ≤ Nat.log2 c * (L + 1) ^ max k 1 := Nat.le_mul_of_pos_right _ h1_le_k
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have h_re : 2 * L + 4 + (fK + 2) + (14 * (L + 1) + fK + 2 * (k + 2) ^ 2 + Nat.log2 c + 30) =
      2 * fK + 2 * (k + 2) ^ 2 + Nat.log2 c + (2 * L + 14 * (L + 1) + 36) := by
    clear hN_le hfK hF1 hF2 hF3 hprod hA hB hC hD; omega
  rw [h_re]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hC) hD) hB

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
            _ = aB.c * 2 ^ aB.k * (L + 1) ^ aB.k := (Nat.mul_assoc _ _ _).symm
            _ ≤ aB.c * 2 ^ aB.k * (L + 1) ^ kExp := Nat.mul_le_mul_left _ hpow_mono
        have htot : (n + 2) ^ 2 * (2 ^ (fK + 1) + 1) *
            (3 * fB + (n + 1) * (1200 * n + 600 * fK + 4000) + 1600) ≤
            (⟨cExp, kExp⟩ : ExpBound).eval L :=
          p2_bud_arith hN_le_pow hK_le_L1 hfK_le rfl
        exact runRat_mono (hsimp.trans htot) hrun }
  refine ⟨d, fun L ⟨V, tB, hfree, hadv⟩ =>
    advMixMart_succeeds_of_adv (tB := tB) ?_ hfree ⟨0, fun m _ => hadv m⟩⟩
  intro B M₀
  let pGrow : PolyBound := (aB.add (PolyBound.linear 2)).add (PolyBound.const (B + 4))
  obtain ⟨m₁, hm₁⟩ := exists_poly_le_two_pow pGrow
  refine ⟨max M₀ (max m₁ 2), le_max_left _ _, ?_⟩
  set m := max M₀ (max m₁ 2)
  have h1 := hm₁ m (le_trans (le_max_left _ _) (le_max_right _ _))
  have hsum_le : 2 * m + aB.eval m + B + 3 + 1 ≤ 2 ^ m := by
    dsimp only [pGrow, PolyBound.add, PolyBound.linear, PolyBound.const, PolyBound.eval] at h1
    have hpow := Nat.pow_le_pow_right (show 1 ≤ m + 1 by omega) (le_max_left aB.k 1)
    have hpow1 := Nat.pow_le_pow_right (show 1 ≤ m + 1 by omega) (le_max_right aB.k 1)
    have hpow0 : 1 ≤ (m + 1) ^ max (max aB.k 1) 0 := Nat.one_le_pow _ _ (by omega)
    have hpow_l : (m + 1) ^ max aB.k 1 ≤ (m + 1) ^ max (max aB.k 1) 0 :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    simp only [pow_one] at hpow1
    have hA : aB.eval m ≤ aB.c * (m + 1) ^ max (max aB.k 1) 0 :=
      Nat.mul_le_mul_left _ (hpow.trans hpow_l)
    have hB : 2 * (m + 1) ≤ 2 * (m + 1) ^ max (max aB.k 1) 0 :=
      Nat.mul_le_mul_left _ (hpow1.trans hpow_l)
    have hC : B + 4 ≤ (B + 4) * (m + 1) ^ max (max aB.k 1) 0 := Nat.le_mul_of_pos_right _ hpow0
    rw [Nat.add_mul, Nat.add_mul] at h1
    have hm_sub : 2 * m + B + 3 + 1 ≤ 2 * (m + 1) + (B + 4) := by omega
    calc 2 * m + aB.eval m + B + 3 + 1
        = aB.eval m + (2 * m + B + 3 + 1) := by ac_rfl
      _ ≤ aB.eval m + (2 * (m + 1) + (B + 4)) := Nat.add_le_add_left hm_sub _
      _ ≤ aB.c * (m + 1) ^ max (max aB.k 1) 0 +
          (2 * (m + 1) ^ max (max aB.k 1) 0 + (B + 4) * (m + 1) ^ max (max aB.k 1) 0) :=
          Nat.add_le_add hA (Nat.add_le_add hB hC)
      _ = _ := by ac_rfl
      _ ≤ 2 ^ m := h1
  exact Nat.le_sub_of_add_le hsum_le

private def pow2Sub1Prog : LutzProg :=
  .comp (.comp (.mkPair .id (.constVal (.nat 1))) (.prim .natSub)) (.prim .natPow2)

private theorem isOracleFree_pow2Sub1Prog : isOracleFree pow2Sub1Prog = true := by
  decide

private theorem eval_pow2Sub1Prog (m : ℕ) :
    ∃ r, evalProg (totalOracle emptyOracle) (6 * m + 20)
      pow2Sub1Prog (.nat m) = some (.done (.nat (2 ^ (m - 1))), r) := by
  let O := totalOracle emptyOracle
  have hlogm : Nat.log2 m ≤ m := Nat.log2_le_self _
  have hlogm1 : Nat.log2 (m - 1) ≤ m := (Nat.log2_le_self _).trans (Nat.sub_le _ _)
  exact epWk (by dsimp only [pow2Sub1Prog]; exact epPow2 (epSub (epId O (.nat m)) (epConst1 O (.nat m))))
    (by simp only [log2_one_eq]; omega)

private lemma ppoly_arith_lin {n fK K N : ℕ} (hN : N = n + 1) (hfK : fK ≤ N) (hK : K ≤ N) :
    (1200 * n + 600 * fK + 4000 ≤ 5800 * N) ∧ (3 * (6 * K + 20) + 1600 ≤ 2200 * N) := by
  omega

private lemma ppoly_grow_lin {B m : ℕ} (hm : 4 ≤ m) :
    2 * m + B + 3 + 1 ≤ (2 * B + 12) * m := by
  rw [Nat.add_mul]
  have hBm : B ≤ 2 * B * m :=
    (Nat.le_mul_of_pos_right B (by omega : 0 < m)).trans (Nat.mul_le_mul_right m (by omega))
  omega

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
        set fB := 6 * K + 20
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
          dsimp only [fK]; rw [heq]; exact two_pow_log2_le_succ n
        have hpow_le : ∀ x : ℕ, x ≤ 2 ^ x := fun x => Nat.le_of_lt Nat.lt_two_pow_self
        have hF1 : (n + 2) ^ 2 ≤ 2 ^ (2 * N + 2) := by
          have hlin : n + 2 ≤ N + 1 := by dsimp only [N]; omega
          have h1 : n + 2 ≤ 2 ^ (N + 1) := hlin.trans (hpow_le (N + 1))
          calc (n + 2) ^ 2 ≤ (2 ^ (N + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
            _ = 2 ^ (2 * N + 2) := by rw [← Nat.pow_mul]; apply congr_arg (2 ^ ·); omega
        have hF2 : 2 ^ (fK + 1) + 1 ≤ 2 ^ (N + 2) := by
          have h1 : 2 ^ (fK + 1) ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow
          have h3 : 2 ^ (N + 2) = 2 * 2 ^ (N + 1) := two_pow_succ_eq rfl
          rw [h3, Nat.two_mul]; exact Nat.add_le_add h1 h2
        have hF3 : 3 * fB + N * (1200 * n + 600 * fK + 4000) + 1600 ≤ 2 ^ (15 * N) := by
          have h1 : 3 * fB + N * (1200 * n + 600 * fK + 4000) + 1600 ≤ 8000 * N ^ 2 := by
            have hN2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
            have hp := ppoly_arith_lin (n := n) (fK := fK) (K := K) (N := N) rfl hfK_le hK_le
            have hmul : N * (1200 * n + 600 * fK + 4000) ≤ 5800 * N ^ 2 := by
              have hm := Nat.mul_le_mul_left N hp.1
              rwa [Nat.mul_left_comm N 5800 N, ← Nat.pow_two] at hm
            have h3fB : 3 * fB + 1600 ≤ 2200 * N ^ 2 :=
              hp.2.trans (Nat.mul_le_mul_left 2200 hN2)
            calc 3 * fB + N * (1200 * n + 600 * fK + 4000) + 1600
                = (3 * fB + 1600) + N * (1200 * n + 600 * fK + 4000) := by ac_rfl
              _ ≤ 2200 * N ^ 2 + 5800 * N ^ 2 := Nat.add_le_add h3fB hmul
              _ = 8000 * N ^ 2 := by rw [← Nat.add_mul]
          have h2 : N ^ 2 ≤ 2 ^ (2 * N) := by
            calc N ^ 2 ≤ (2 ^ N) ^ 2 := Nat.pow_le_pow_left (hpow_le N) 2
              _ = 2 ^ (2 * N) := by rw [← Nat.pow_mul]; apply congr_arg (2 ^ ·); omega
          have h8000 : 8000 ≤ 2 ^ 13 := by decide
          have h3 : 8000 * N ^ 2 ≤ 2 ^ (13 + 2 * N) := by
            rw [Nat.pow_add]; exact Nat.mul_le_mul h8000 h2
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
    have h1 := hm₁ (m - 1) (by omega)
    simp only [PolyBound.eval, pow_one] at h1
    have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := two_pow_succ_eq (by omega)
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq] at h1
    have hsum2 : 2 * m + 2 ^ (m - 1) + B + 3 + 1 ≤ 2 ^ m := by
      calc 2 * m + 2 ^ (m - 1) + B + 3 + 1
          = (2 * m + B + 3 + 1) + 2 ^ (m - 1) := by ac_rfl
        _ ≤ (2 * B + 12) * m + 2 ^ (m - 1) :=
            Nat.add_le_add_right (ppoly_grow_lin (le_trans (le_max_right _ _) (le_max_right _ _))) _
        _ ≤ 2 ^ (m - 1) + 2 ^ (m - 1) := Nat.add_le_add_right h1 _
        _ = 2 ^ m := by rw [h2m, Nat.two_mul]
    exact Nat.le_sub_of_add_le hsum2
  · obtain ⟨m₁, hm₁⟩ := exists_poly_le_two_pow ⟨2 * aB.c, aB.k⟩
    refine ⟨max m₁ 1, fun m hm => ?_⟩
    obtain ⟨α, hα_len, hα_ok⟩ := hadv m
    refine ⟨α, hα_len.trans ?_, hα_ok⟩
    have h1 := hm₁ m (le_trans (le_max_left _ _) hm)
    have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := two_pow_succ_eq (by omega)
    dsimp only [PolyBound.eval] at h1 ⊢
    rw [Nat.mul_assoc] at h1
    have h2_le : 2 * aB.eval m ≤ 2 * 2 ^ (m - 1) := by
      calc 2 * aB.eval m = 2 * (aB.c * (m + 1) ^ aB.k) := rfl
        _ ≤ 2 ^ m := h1
        _ = 2 * 2 ^ (m - 1) := h2m
    exact Nat.le_of_mul_le_mul_left h2_le (by decide)

end PNP.Lutz97
